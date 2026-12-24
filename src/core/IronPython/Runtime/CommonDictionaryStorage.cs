// Licensed to the .NET Foundation under one or more agreements.
// The .NET Foundation licenses this file to you under the Apache 2.0 License.
// See the LICENSE file in the project root for more information.

using System;
using System.Collections;
using System.Collections.Generic;
using System.Diagnostics;
using System.Runtime.CompilerServices;
using System.Runtime.Serialization;
using System.Threading;

using Microsoft.Scripting.Generation;
using Microsoft.Scripting.Runtime;
using Microsoft.Scripting.Utils;

using IronPython.Runtime.Operations;
using IronPython.Runtime.Types;

namespace IronPython.Runtime {
    /// <summary>
    /// General purpose storage used for most PythonDictionarys.
    ///
    /// This dictionary storage is thread safe for multiple readers or writers.
    ///
    /// Mutations to the dictionary involves a simple locking strategy of
    /// locking on the DictionaryStorage object to ensure that only one
    /// mutation happens at a time.
    ///
    /// Reads against the dictionary happen lock free.  When the dictionary is mutated
    /// it is either adding or removing buckets in a thread-safe manner so that the readers
    /// will either see a consistent picture as if the read occured before or after the mutation.
    ///
    /// When resizing the dictionary the buckets are replaced atomically so that the reader
    /// sees the new buckets or the old buckets.  When reading the reader first reads
    /// the buckets and then calls a static helper function to do the read from the bucket
    /// array to ensure that readers are not seeing multiple bucket arrays.
    /// </summary>
    [Serializable]
    internal class CommonDictionaryStorage : DictionaryStorage, ISerializable, IDeserializationCallback {
        private Bucket[] _buckets;
        private int _head = -1;
        private int _tail = -1;
        private int _count;
        private int _used;
        private int _version;

        private Func<object, int> _hashFunc;
        private Func<object, object, bool> _eqFunc;
        private Type _keyType;

        private const int InitialBucketSize = 7;
        private const int ResizeMultiplier = 3;
        private const double Load = .7;
        private const int MaxRestarts = 6;

        // pre-created delegate instances shared by all homogeneous dictionaries for primitive types.
        private static readonly Func<object, int> _primitiveHash = PrimitiveHash, _doubleHash = DoubleHash, _intHash = IntHash, _tupleHash = TupleHash, _genericHash = GenericHash;
        private static readonly Func<object, object, bool> _intEquals = IntEquals, _doubleEquals = DoubleEquals, _stringEquals = StringEquals, _tupleEquals = TupleEquals, _genericEquals = GenericEquals, _objectEq = System.Object.ReferenceEquals;

        // marker type used to indicate we've gone megamorphic
        private static readonly Type HeterogeneousType = typeof(CommonDictionaryStorage);   // a type we can never see here.

        // Marker object used to indicate we have a removed value
        private static readonly object _removed = new object();

        private static readonly object _nullKey = new object();
        private const int NullHash = -1;

        /// <summary>
        /// Creates a new dictionary storage with no buckets
        /// </summary>
        public CommonDictionaryStorage() { }

        /// <summary>
        /// Creates a new dictionary storage with buckets
        /// </summary>
        public CommonDictionaryStorage(int count) {
            AllocateBuckets((int)(count / Load + 2));
        }

        /// <summary>
        /// Creates a new dictionary getting keys/values from the
        /// items array
        /// </summary>
        public CommonDictionaryStorage(object[] items, bool isHomogeneous)
            : this(Math.Max(items.Length / 2, InitialBucketSize)) {
            // always called w/ items, and items should be even (key/value pairs)
            Debug.Assert(items.Length > 0 && (items.Length & 0x01) == 0);

            PythonType t = DynamicHelpers.GetPythonType(items[0]);

            if (!isHomogeneous) {
                for (int i = 1; i < items.Length / 2; i++) {
                    if (DynamicHelpers.GetPythonType(items[i * 2]) != t) {
                        SetHeterogeneousSites();
                        t = null;
                        break;
                    }
                }
            }

            if (t != null) {
                // homogeneous collection
                UpdateHelperFunctions(t, items[0]);
            }

            for (int i = 0; i < items.Length / 2; i++) {
                object key = items[i * 2];
                if (key != null) {
                    AddOne(key, items[i * 2 + 1]);
                } else {
                    AddNull(items[i * 2 + 1]);
                }
            }
        }

        public int Version {
            get {
                return _version;
            }
        }

#if FEATURE_SERIALIZATION
        private SerializationInfo _serializationInfo;

        private CommonDictionaryStorage(SerializationInfo info, StreamingContext context) {
            // remember the serialization info, we'll deserialize when we get the callback.  This
            // enables special types like DBNull.Value to successfully be deserialized inside of us.
            _serializationInfo = info;
        }
#endif

        public override void Add(ref DictionaryStorage storage, object key, object value) {
            Add(key, value);
        }

        /// <summary>
        /// Adds a new item to the dictionary, replacing an existing one if it already exists.
        /// </summary>
        public void Add(object key, object value) {
            lock (this) {
                AddNoLock(key, value);
            }
        }

        private void AddNull(object value) {
            AddWorker(_nullKey, value, NullHash);
        }

        public override void AddNoLock(ref DictionaryStorage storage, object key, object value) {
            AddNoLock(key, value);
        }

        public void AddNoLock(object key, object value) {
            if (_buckets == null) {
                Initialize();
            }

            if (key != null) {
                if (key.GetType() != _keyType && _keyType != HeterogeneousType) {
                    UpdateHelperFunctions(key.GetType(), key);
                }

                AddOne(key, value);
            } else {
                AddNull(value);
            }
        }

        private void AddOne(object key, object value) {
            AddWorker(key, value, Hash(key));
        }

        private void UpdateHelperFunctions(Type t, object key) {
            if (_keyType == null) {
                // first time through, get the sites for this specific type...
                if (t == typeof(int)) {
                    _hashFunc = _intHash;
                    _eqFunc = _intEquals;
                } else if (t == typeof(string)) {
                    _hashFunc = _primitiveHash;
                    _eqFunc = _stringEquals;
                } else if (t == typeof(double)) {
                    _hashFunc = _doubleHash;
                    _eqFunc = _doubleEquals;
                } else if (t == typeof(PythonTuple)) {
                    _hashFunc = _tupleHash;
                    _eqFunc = _tupleEquals;
                } else if (t == typeof(Type).GetType()) {    // this odd check checks for RuntimeType.
                    _hashFunc = _primitiveHash;
                    _eqFunc = _objectEq;
                } else {
                    // random type, but still homogeneous... get a shared site for this type.
                    PythonType pt = DynamicHelpers.GetPythonType(key);
                    var hashSite = PythonContext.GetHashSite(pt);
                    var equalSite = DefaultContext.DefaultPythonContext.GetEqualSite(pt);

                    AssignSiteDelegates(hashSite, equalSite);
                }

                _keyType = t;
            } else if (_keyType != HeterogeneousType) {
                // 2nd time through, we're adding a new type so we have mutliple types now,
                // make a new site for this storage

                SetHeterogeneousSites();

                // we need to clone the buckets so any lock-free readers will only see
                // the old buckets which are homogeneous
                _buckets = (Bucket[])_buckets.Clone();
            }
            // else we have already created a new site this dictionary
        }

        private void SetHeterogeneousSites() {
            var hashSite = DefaultContext.DefaultPythonContext.MakeHashSite();
            var equalSite = DefaultContext.DefaultPythonContext.MakeEqualSite();

            AssignSiteDelegates(hashSite, equalSite);

            _keyType = HeterogeneousType;
        }

        private void AssignSiteDelegates(CallSite<Func<CallSite, object, int>> hashSite, CallSite<Func<CallSite, object, object, bool>> equalSite) {
            _hashFunc = (o) => hashSite.Target(hashSite, o);
            _eqFunc = (o1, o2) => equalSite.Target(equalSite, o1, o2);
        }

        private void EnsureSize(int newSize) {
            if (_buckets.Length >= newSize) {
                return;
            }

            Rebuild(newSize);
        }

        private void Rebuild(int newSize) {
            Bucket[] oldBuckets = _buckets;
            Bucket[] newBuckets = new Bucket[newSize];
            int head = -1;
            int tail = -1;

            for (int i = _head; i != -1; i = NextLive(oldBuckets, i)) {
                int index = StartIndex(newBuckets, oldBuckets[i].HashCode);
                while (newBuckets[index].Key != null) {
                    index = ProbeNext(newBuckets, index);
                }

                newBuckets[index] = oldBuckets[i];
                Append(newBuckets, index, ref head, ref tail);
            }

            _head = head;
            _tail = tail;
            _used = _count;
            _buckets = newBuckets;
        }

        public override void EnsureCapacityNoLock(int size) {
            if (_buckets == null) {
                AllocateBuckets((int)(size / Load) + 1);
            } else {
                EnsureSize((int)(size / Load));
            }
        }

        /// <summary>
        /// Initializes the buckets to their initial capacity, the caller
        /// must check if the buckets are empty first.
        /// </summary>
        private void Initialize() {
            AllocateBuckets(InitialBucketSize);
        }

        private void AllocateBuckets(int size) {
            _head = -1;
            _tail = -1;
            _used = 0;
            _buckets = new Bucket[size];
        }

        private static void Append(Bucket[] buckets, int index, ref int head, ref int tail) {
            buckets[index].Next = -1;
            if (tail == -1) {
                head = index;
            } else {
                buckets[tail].Next = index;
            }
            tail = index;
        }

        /// <summary>
        /// Add helper which adds the given key/value (where a null key is passed as _nullKey) with
        /// a pre-computed hash code.
        /// </summary>
        private void AddWorker(object/*!*/ key, object value, int hc) {
            Debug.Assert(key != null);
            int restarts = 0;

        restart:
            Bucket[] buckets = _buckets;
            Debug.Assert(_count < buckets.Length);

            // scan forward for matching key first
            int index = StartIndex(buckets, hc);
            for (; ; ) {
                Bucket cur = buckets[index];
                if (cur.Key == null) {
                    // no entry was ever here, nothing more to probe
                    break;
                } else if (cur.Key != _removed) {
                    bool isMatch = Object.ReferenceEquals(key, cur.Key);
                    if (!isMatch && cur.HashCode == hc) {
                        isMatch = _eqFunc(key, cur.Key);
                        if (buckets != _buckets) {
                            PrepareRestart(ref restarts);
                            goto restart;
                        }
                        isMatch = isMatch && buckets[index].Key == cur.Key;
                    }

                    if (isMatch) {
                        // this bucket is a key match
                        _version++;
                        buckets[index].Value = value;
                        return;
                    }
                }

                // keep walking
                index = ProbeNext(buckets, index);
            }

            // the key wasn't found, but we did find a fresh (unused) bucket
            _version++;
            buckets[index].HashCode = hc;
            buckets[index].Value = value;
            Volatile.Write(ref buckets[index].Key, key);
            Append(buckets, index, ref _head, ref _tail);
            _count++;
            _used++;

            RebuildIfFull();
        }

        private void RebuildIfFull() {
            if (_used < _buckets.Length * Load) {
                return;
            }

            // grow the hash table, or just drop the removed buckets if there are enough of them
            Rebuild(_used == _count
                ? (int)(_buckets.Length / Load) * ResizeMultiplier
                : Math.Max(_buckets.Length, (int)(_count / Load) * 2));
        }

        /// <summary>
        /// Called when a key comparison has caused the buckets to be replaced, so the search needs to
        /// start over. Changes to the buckets in place don't need that, as removed buckets are not
        /// reused and so any added key is still ahead of the search.
        ///
        /// Grows the hash table if this happens repeatedly, to make room for the changes made by the
        /// comparisons of a whole search, and gives up if that doesn't help.
        /// </summary>
        private void PrepareRestart(ref int restarts) {
            if (++restarts > MaxRestarts) {
                Rebuild(Math.Max(InitialBucketSize, (int)(_count / Load) * 2));
                throw PythonOps.RuntimeError("dictionary changed during key comparison");
            }
            if (restarts > 1) {
                EnsureSize(_buckets.Length * 2);
            }
        }

        private static int NextLive(Bucket[] buckets, int index) {
            do {
                index = buckets[index].Next;
            } while (index != -1 && buckets[index].Key == _removed);
            return index;
        }

        private static int StartIndex(Bucket[] buckets, int hc) => (hc & Int32.MaxValue) % buckets.Length;

        private static int ProbeNext(Bucket[] buckets, int index) {
            // probe to next bucket
            index++;
            if (index == buckets.Length) {
                index = 0;
            }
            return index;
        }

        /// <summary>
        /// Removes an entry from the dictionary and returns true if the
        /// entry was removed or false.
        /// </summary>
        public override bool Remove(ref DictionaryStorage storage, object key) {
            return Remove(key);
        }

        public bool Remove(object key) {
            return TryRemoveValue(key, out _);
        }

        /// <summary>
        /// Removes an entry from the dictionary and returns true if the
        /// entry was removed or false.  The key will always be hashed
        /// so if it is unhashable an exception will be thrown - even
        /// if the dictionary has no buckets.
        /// </summary>
        internal bool RemoveAlwaysHash(object key) {
            lock (this) {
                if (key == null) {
                    return TryRemoveNull(out _);
                }

                return TryRemoveNoLock(key, out _);
            }
        }

        public override bool TryRemoveValue(ref DictionaryStorage storage, object key, out object value) {
            return TryRemoveValue(key, out value);
        }

        public bool TryRemoveValue(object key, out object value) {
            lock (this) {
                if (key == null) {
                    return TryRemoveNull(out value);
                }

                if (_count == 0) {
                    value = null;
                    return false;
                }

                return TryRemoveNoLock(key, out value);
            }
        }

        private bool TryRemoveNull(out object value) {
            return TryRemoveNoLock(_nullKey, _genericEquals, NullHash, out value);
        }

        private bool TryRemoveNoLock(object/*!*/ key, out object value) {
            Debug.Assert(key != null);

            Func<object, int> hashFunc;
            Func<object, object, bool> eqFunc;
            if (key.GetType() == _keyType || _keyType == HeterogeneousType) {
                hashFunc = _hashFunc;
                eqFunc = _eqFunc;
            } else {
                hashFunc = _genericHash;
                eqFunc = _genericEquals;
            }

            int hc = hashFunc(key) & Int32.MaxValue;

            return TryRemoveNoLock(key, eqFunc, hc, out value);
        }

        private bool TryRemoveNoLock(object/*!*/ key, Func<object, object, bool> eqFunc, int hc, out object value) {
            Debug.Assert(key != null);

            if (_buckets == null) {
                value = null;
                return false;
            }

            int restarts = 0;

        restart:
            Bucket[] buckets = _buckets;
            int index = StartIndex(buckets, hc);
            int startIndex = index;
            do {
                Bucket bucket = buckets[index];
                if (bucket.Key == null) {
                    break;
                }

                bool isMatch = Object.ReferenceEquals(key, bucket.Key);
                if (!isMatch && bucket.Key != _removed && bucket.HashCode == hc) {
                    isMatch = eqFunc(key, bucket.Key);
                    if (buckets != _buckets) {
                        PrepareRestart(ref restarts);
                        goto restart;
                    }
                    isMatch = isMatch && buckets[index].Key == bucket.Key;
                }

                if (isMatch) {
                    value = buckets[index].Value;
                    _version++;
                    buckets[index].Key = _removed;
                    Thread.MemoryBarrier();
                    buckets[index].Value = null;
                    if (index == _head) {
                        _head = NextLive(buckets, index);
                        if (_head == -1) {
                            _tail = -1;
                        }
                    }
                    _count--;

                    return true;
                }

                index = ProbeNext(buckets, index);
            } while (index != startIndex);
            value = null;
            return false;
        }

        /// <summary>
        /// Since <see cref="CommonDictionaryStorage"/> is always mutable, this is a no-op.
        /// </summary>
        /// <param name="storage">Ignored.</param>
        /// <returns><c>this</c></returns>
        public override DictionaryStorage AsMutable(ref DictionaryStorage storage) => this;

        /// <summary>
        /// Checks to see if the key exists in the dictionary.
        /// </summary>
        public override bool Contains(object key) {
            if (!PythonContext.IsHashable(key))
                throw PythonOps.TypeErrorForUnhashableObject(key);
            return TryGetValue(key, out _);
        }

        /// <summary>
        /// Trys to get the value associated with the given key and returns true
        /// if it's found or false if it's not present.
        /// </summary>
        public override bool TryGetValue(object key, out object value) {
            if (key != null) {
                return TryGetValue(_buckets, key, out value);
            }

            Bucket[] buckets = _buckets;
            if (_count > 0 && buckets != null) {
                return TryGetValue(buckets, _nullKey, NullHash, _genericEquals, out value);
            }

            value = null;
            return false;
        }

        /// <summary>
        /// Static helper to try and get the value from the dictionary.
        ///
        /// Used so the value lookup can run against a buckets while a writer
        /// replaces the buckets.
        /// </summary>
        private bool TryGetValue(Bucket[] buckets, object/*!*/ key, out object value) {
            Debug.Assert(key != null);

            if (_count > 0 && buckets != null) {
                int hc;
                Func<object, object, bool> eqFunc;
                if (key.GetType() == _keyType || _keyType == HeterogeneousType) {
                    hc = _hashFunc(key) & Int32.MaxValue;
                    eqFunc = _eqFunc;
                } else {
                    hc = _genericHash(key) & Int32.MaxValue;
                    eqFunc = _genericEquals;
                }

                return TryGetValue(buckets, key, hc, eqFunc, out value);
            }

            value = null;
            return false;
        }

        private static bool TryGetValue(Bucket[] buckets, object key, int hc, Func<object, object, bool> eqFunc, out object value) {
            int index = StartIndex(buckets, hc);
            int startIndex = index;
            do {
                ref Bucket bucket = ref buckets[index];
                object bucketKey = Volatile.Read(ref bucket.Key);
                if (bucketKey == null) {
                    break;
                }

                bool isSame = Object.ReferenceEquals(key, bucketKey);
                if (isSame || (bucketKey != _removed && bucket.HashCode == hc)) {
                    object bucketValue = Volatile.Read(ref bucket.Value);
                    if (bucket.Key == bucketKey && (isSame || eqFunc(key, bucketKey))) {
                        value = bucketValue;
                        return true;
                    }
                }

                index = ProbeNext(buckets, index);
            } while (startIndex != index);

            value = null;
            return false;
        }

        /// <summary>
        /// Returns the number of key/value pairs currently in the dictionary.
        /// </summary>
        public override int Count {
            get {
                return _count;
            }
        }

        /// <summary>
        /// Clears the contents of the dictionary.
        /// </summary>
        public override void Clear(ref DictionaryStorage storage) {
            Clear();
        }

        public void Clear() {
            lock (this) {
                if (_buckets != null) {
                    _version++;
                    AllocateBuckets(8);
                    _count = 0;
                }
            }
        }

        public override List<KeyValuePair<object, object>> GetItems() {
            lock (this) {
                List<KeyValuePair<object, object>> res = new List<KeyValuePair<object, object>>(_count);
                for (int i = _head; i != -1; i = NextLive(_buckets, i)) {
                    res.Add(new KeyValuePair<object, object>(ToKey(_buckets[i].Key), _buckets[i].Value));
                }
                return res;
            }
        }

        private static object ToKey(object/*!*/ bucketKey) => bucketKey == _nullKey ? null : bucketKey;

        public override IEnumerable<object>/*!*/ GetKeys() {
            lock (this) {
                object[] res = new object[_count];
                int index = 0;
                for (int i = _head; i != -1; i = NextLive(_buckets, i)) {
                    res[index++] = ToKey(_buckets[i].Key);
                }
                return res;
            }
        }

        public override bool HasNonStringAttributes() {
            lock (this) {
                if (TryGetValue(null, out _)) {
                    return true;
                }
                if (_keyType != typeof(string) && _keyType != null && _keyType != typeof(Extensible<string>) && !_keyType.IsSubclassOf(typeof(Extensible<string>))) {
                    for (int i = _head; i != -1; i = NextLive(_buckets, i)) {
                        object key = _buckets[i].Key;
                        if (!(key is string) && !(key is Extensible<string>)) {
                            return true;
                        }
                    }
                }
            }

            return false;
        }

        /// <summary>
        /// Clones the storage returning a new DictionaryStorage object.
        /// </summary>
        public override DictionaryStorage Clone() {
            lock (this) {
                if (_buckets == null) {
                    return new CommonDictionaryStorage();
                }

                return new CommonDictionaryStorage {
                    _buckets = CloneBuckets(),
                    _head = _head,
                    _tail = _tail,
                    _count = _count,
                    _used = _used,
                    _hashFunc = _hashFunc,
                    _eqFunc = _eqFunc,
                    _keyType = _keyType
                };
            }
        }

        /// <summary>
        /// Copies the buckets, for a snapshot which can't be changed by the comparisons of
        /// arbitrary keys.
        /// </summary>
        private Bucket[] CloneBuckets() {
            var buckets = new Bucket[_buckets.Length];
            Array.Copy(_buckets, buckets, buckets.Length);
            return buckets;
        }

        public override void CopyTo(ref DictionaryStorage/*!*/ into) {
            into = CopyTo(into);
        }

        public DictionaryStorage CopyTo(DictionaryStorage into) {
            Debug.Assert(into != null);

            if (_buckets != null) {
                using (new OrderedLocker(this, into)) {
                    if (@into is CommonDictionaryStorage commonInto) {
                        CommonCopyTo(commonInto);
                    } else {
                        UncommonCopyTo(ref into);
                    }
                }
            }

            return into;
        }

        private void CommonCopyTo(CommonDictionaryStorage into) {
            if (into._buckets == null) {
                into.AllocateBuckets(_buckets.Length);
            } else {
                int curSize = into._buckets.Length;
                int newSize = (int)((_count + into._count) / Load) + 2;
                while (curSize < newSize) {
                    curSize *= ResizeMultiplier;
                }
                into.EnsureSize(curSize);
            }

            if (into._keyType == null) {
                into._hashFunc = _hashFunc;
                into._eqFunc = _eqFunc;
                Volatile.Write(ref into._keyType, _keyType);
            } else if (_keyType != null && into._keyType != _keyType) {
                into.SetHeterogeneousSites();
            }

            Bucket[] buckets = into._keyType == typeof(string) ? _buckets : CloneBuckets();
            for (int i = _head; i != -1; i = NextLive(buckets, i)) {
                into.AddWorker(buckets[i].Key, buckets[i].Value, buckets[i].HashCode);
            }
        }

        private void UncommonCopyTo(ref DictionaryStorage into) {
            Bucket[] buckets = _keyType == typeof(string) && into is EmptyDictionaryStorage ? _buckets : CloneBuckets();
            for (int i = _head; i != -1; i = NextLive(buckets, i)) {
                into.AddNoLock(ref into, ToKey(buckets[i].Key), buckets[i].Value);
            }
        }

        /// <summary>
        /// Helper to hash the given key w/ support for null.
        /// </summary>
        private int Hash(object key) {
            if (key is string) return key.GetHashCode() & Int32.MaxValue;

            return _hashFunc(key) & Int32.MaxValue;
        }

        /// <summary>
        /// Used to store a single hashed key/value.
        ///
        /// Bucket is not serializable because it stores the computed hash
        /// code which could change between serialization and deserialization.
        /// </summary>
        private struct Bucket {
            public object Key;          // the key to be hashed
            public object Value;        // the value associated with the key
            public int HashCode;        // the hash code of the contained key.
            public int Next;
        }

        #region Hash/Equality Delegates

        private static int PrimitiveHash(object o) {
            return o.GetHashCode();
        }

        private static int IntHash(object o) {
            return (int)o;
        }

        private static int DoubleHash(object o) {
            return DoubleOps.__hash__((double)o);
        }

        private static int GenericHash(object o) {
            return PythonOps.Hash(DefaultContext.Default, o);
        }

        private static int TupleHash(object o) {
            return ((IStructuralEquatable)o).GetHashCode(
                DefaultContext.DefaultPythonContext.EqualityComparerNonGeneric
            );
        }

        private static bool StringEquals(object o1, object o2) {
            return (string)o1 == (string)o2;
        }

        private static bool IntEquals(object o1, object o2) {
            Debug.Assert(o1 is int && o2 is int);
            return (int)o1 == (int)o2;
        }

        private static bool DoubleEquals(object o1, object o2) {
            return (double)o1 == (double)o2;
        }

        private static bool TupleEquals(object o1, object o2) {
            return ((IStructuralEquatable)o1).Equals(
                o2, DefaultContext.DefaultPythonContext.EqualityComparerNonGeneric
            );
        }

        private static bool GenericEquals(object o1, object o2) {
            return PythonOps.EqualRetBool(o1, o2);
        }

        #endregion

#if FEATURE_SERIALIZATION
        #region ISerializable Members

        public void GetObjectData(SerializationInfo info, StreamingContext context) {
            info.AddValue("buckets", GetItems());
        }

        #endregion

        #region IDeserializationCallback Members

        void IDeserializationCallback.OnDeserialization(object sender) {
            SerializationInfo info = _serializationInfo;
            if (info == null) {
                // we've received multiple OnDeserialization callbacks, only
                // deserialize after the 1st one
                return;
            }

            _serializationInfo = null;

            var buckets = (List<KeyValuePair<object, object>>)info.GetValue("buckets", typeof(List<KeyValuePair<object, object>>));

            foreach (KeyValuePair<object, object> kvp in buckets) {
                Add(kvp.Key, kvp.Value);
            }
        }

        #endregion
#endif
    }

}
