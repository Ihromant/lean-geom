import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
# Fixed-Size Bitsets (`FixBS`)

Core definition of `FixBS n` (a fixed-capacity bitset backed by `Array UInt64`), its
abstraction map `toFinset : FixBS n → Finset (Fin n)`, and basic bitwise, single-bit,
and list-construction operations.
-/

/-- Number of 64-bit words needed to store `n` bits (matches `FixBS.len`). -/
def FixBS.wordLen (n : Nat) : Nat :=
  if n = 0 then 0 else (n - 1) / 64 + 1

lemma FixBS.wordIndex_lt {n i : Nat} (hi : i < n) : i / 64 < FixBS.wordLen n := by
  unfold FixBS.wordLen
  split_ifs <;> omega

/-- Fixed-size bitset of logical capacity `n`. -/
structure FixBS (n : Nat) where
  words : Array UInt64
  h_size : words.size = FixBS.wordLen n
  /-- Bits at indices `≥ n` in the last word are always `0`. -/
  h_unused : ∀ i : Nat, n ≤ i → (hi : i / 64 < FixBS.wordLen n) →
    (words[i / 64]'(h_size ▸ hi) &&& ((1 : UInt64) <<< UInt64.ofNat (i % 64))) = 0
  deriving DecidableEq

namespace FixBS

def empty (n : Nat) : FixBS n where
  words := Array.replicate (wordLen n) 0
  h_size := by simp
  h_unused := by
    intro i _ hi
    simp

def get {n : Nat} (bs : FixBS n) (i : Fin n) : Bool :=
  (bs.words[i.val / 64]'(bs.h_size ▸ wordIndex_lt i.isLt) &&&
    ((1 : UInt64) <<< UInt64.ofNat (i.val % 64))) != 0

/-- Abstraction map to Mathlib's `Finset (Fin n)`. -/
def toFinset {n : Nat} (bs : FixBS n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => bs.get i)

@[simp]
lemma mem_toFinset {n : Nat} (bs : FixBS n) (i : Fin n) :
    i ∈ bs.toFinset ↔ bs.get i = true := by
  simp [toFinset]

@[simp]
lemma toFinset_empty (n : Nat) : (empty n).toFinset = ∅ := by
  ext i
  simp [empty, get]

lemma uint64_or_and_eq_zero {a b m : UInt64}
    (ha : a &&& m = 0) (hb : b &&& m = 0) : (a ||| b) &&& m = 0 := by
  apply UInt64.toBitVec_inj.mp
  have ha' := congrArg UInt64.toBitVec ha
  have hb' := congrArg UInt64.toBitVec hb
  clear ha hb
  ext i hi
  have ha_i := congrArg (·[i]) ha'
  have hb_i := congrArg (·[i]) hb'
  clear ha' hb'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_ofNat,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at ha_i hb_i ⊢
  cases h1 : a.toBitVec[i] <;> cases h2 : b.toBitVec[i] <;> cases h3 : m.toBitVec[i] <;> simp_all

lemma uint64_and_and_eq_zero {a b m : UInt64}
    (ha : a &&& m = 0) : (a &&& b) &&& m = 0 := by
  apply UInt64.toBitVec_inj.mp
  have ha' := congrArg UInt64.toBitVec ha
  clear ha
  ext i hi
  have ha_i := congrArg (·[i]) ha'
  clear ha'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_ofNat,
    BitVec.getElem_and, BitVec.getElem_zero] at ha_i ⊢
  cases h1 : a.toBitVec[i] <;> cases h2 : b.toBitVec[i] <;> cases h3 : m.toBitVec[i] <;> simp_all

lemma uint64_xor_and_eq_zero {a b m : UInt64}
    (ha : a &&& m = 0) (hb : b &&& m = 0) : (a ^^^ b) &&& m = 0 := by
  apply UInt64.toBitVec_inj.mp
  have ha' := congrArg UInt64.toBitVec ha
  have hb' := congrArg UInt64.toBitVec hb
  clear ha hb
  ext i hi
  have ha_i := congrArg (·[i]) ha'
  have hb_i := congrArg (·[i]) hb'
  clear ha' hb'
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_xor, UInt64.toBitVec_ofNat,
    BitVec.getElem_and, BitVec.getElem_xor, BitVec.getElem_zero] at ha_i hb_i ⊢
  cases h1 : a.toBitVec[i] <;> cases h2 : b.toBitVec[i] <;> cases h3 : m.toBitVec[i] <;> simp_all

lemma toBitVec_mask_getElem (k j : Nat) (hk : k < 64) (hj : j < 64) :
    (((1 : UInt64) <<< UInt64.ofNat k).toBitVec)[j] = decide (j = k) := by
  have hshift : ((1 : UInt64) <<< UInt64.ofNat k).toBitVec = (1#64 : BitVec 64) <<< k := by
    rw [UInt64.toBitVec_shiftLeft]
    change (1#64 : BitVec 64) <<< ((UInt64.ofNat k).toBitVec % 64#64).toNat = _
    have hk' : ((UInt64.ofNat k).toBitVec % 64#64).toNat = k := by
      simp [BitVec.toNat_umod]
      omega
    rw [hk']
  rw [hshift, BitVec.getElem_shiftLeft]
  by_cases h : j < k
  · have hne : j ≠ k := by omega
    simp [h, hne]
  · by_cases hjk : j = k
    · subst hjk; simp
    · simp [h, hjk]
      omega

lemma uint64_and_mask_ne_zero (w : UInt64) (k : Nat) (hk : k < 64) :
    ((w &&& ((1 : UInt64) <<< UInt64.ofNat k)) != 0) = w.toBitVec[k] := by
  by_cases hw : w.toBitVec[k] = true
  · rw [hw, bne_iff_ne]
    intro hzero
    have h := congrArg (fun x => x.toBitVec[k]) hzero
    simp [hw] at h
    omega
  · have hwf : w.toBitVec[k] = false := Bool.eq_false_iff.mpr hw
    rw [hwf, bne_eq_false_iff_eq]
    apply UInt64.toBitVec_inj.mp
    ext j hj
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_ofNat, BitVec.getElem_and,
      BitVec.getElem_zero, toBitVec_mask_getElem k j hk hj]
    by_cases hjk : j = k
    · subst hjk; simp [hwf]
    · simp [hjk]

lemma get_eq_toBitVec {n : Nat} (bs : FixBS n) (i : Fin n) :
    bs.get i =
      (bs.words[i.val / 64]'(by rw [bs.h_size]; exact wordIndex_lt i.isLt)).toBitVec[
        i.val % 64]'(Nat.mod_lt _ (by omega)) := by
  unfold get
  exact uint64_and_mask_ne_zero _ (i.val % 64) (Nat.mod_lt _ (by omega))

lemma testBit_eq_false_of_lt {m k : Nat} (h : m < 2 ^ k) : m.testBit k = false := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

def union {n : Nat} (a b : FixBS n) : FixBS n where
  words := Array.ofFn (n := wordLen n) fun i =>
    a.words[i.val]'(by rw [a.h_size]; exact i.isLt) |||
      b.words[i.val]'(by rw [b.h_size]; exact i.isLt)
  h_size := by simp
  h_unused := by
    intro i hni hi
    simp only [Array.getElem_ofFn]
    exact uint64_or_and_eq_zero (a.h_unused i hni hi) (b.h_unused i hni hi)

def intersection {n : Nat} (a b : FixBS n) : FixBS n where
  words := Array.ofFn (n := wordLen n) fun i =>
    a.words[i.val]'(by rw [a.h_size]; exact i.isLt) &&&
      b.words[i.val]'(by rw [b.h_size]; exact i.isLt)
  h_size := by simp
  h_unused := by
    intro i hni hi
    simp only [Array.getElem_ofFn]
    exact uint64_and_and_eq_zero (a.h_unused i hni hi)

def diff {n : Nat} (a b : FixBS n) : FixBS n where
  words := Array.ofFn (n := wordLen n) fun i =>
    a.words[i.val]'(by rw [a.h_size]; exact i.isLt) &&&
      ~~~(b.words[i.val]'(by rw [b.h_size]; exact i.isLt))
  h_size := by simp
  h_unused := by
    intro i hni hi
    simp only [Array.getElem_ofFn]
    exact uint64_and_and_eq_zero (a.h_unused i hni hi)

def symDiff {n : Nat} (a b : FixBS n) : FixBS n where
  words := Array.ofFn (n := wordLen n) fun i =>
    a.words[i.val]'(by rw [a.h_size]; exact i.isLt) ^^^
      b.words[i.val]'(by rw [b.h_size]; exact i.isLt)
  h_size := by simp
  h_unused := by
    intro i hni hi
    simp only [Array.getElem_ofFn]
    exact uint64_xor_and_eq_zero (a.h_unused i hni hi) (b.h_unused i hni hi)

@[simp]
lemma get_union {n : Nat} (a b : FixBS n) (i : Fin n) :
    (a.union b).get i = (a.get i || b.get i) := by
  simp [get_eq_toBitVec, union]

@[simp]
lemma get_intersection {n : Nat} (a b : FixBS n) (i : Fin n) :
    (a.intersection b).get i = (a.get i && b.get i) := by
  simp [get_eq_toBitVec, intersection]

@[simp]
lemma get_diff {n : Nat} (a b : FixBS n) (i : Fin n) :
    (a.diff b).get i = (a.get i && !b.get i) := by
  simp [get_eq_toBitVec, diff]

@[simp]
lemma get_symDiff {n : Nat} (a b : FixBS n) (i : Fin n) :
    (a.symDiff b).get i = xor (a.get i) (b.get i) := by
  simp [get_eq_toBitVec, symDiff]

@[simp]
lemma toFinset_union {n : Nat} (a b : FixBS n) :
    (a.union b).toFinset = a.toFinset ∪ b.toFinset := by
  ext i
  simp

@[simp]
lemma toFinset_intersection {n : Nat} (a b : FixBS n) :
    (a.intersection b).toFinset = a.toFinset ∩ b.toFinset := by
  ext i
  simp

@[simp]
lemma toFinset_diff {n : Nat} (a b : FixBS n) :
    (a.diff b).toFinset = a.toFinset \ b.toFinset := by
  ext i
  simp

@[simp]
lemma toFinset_symDiff {n : Nat} (a b : FixBS n) :
    (a.symDiff b).toFinset = symmDiff a.toFinset b.toFinset := by
  ext i
  simp only [mem_toFinset, get_symDiff, Finset.mem_symmDiff]
  cases a.get i <;> cases b.get i <;> decide

private lemma uint64_mask_and_mask_eq_zero {k j : Nat} (hk : k < 64) (hj : j < 64) (hne : k ≠ j) :
    ((1 : UInt64) <<< UInt64.ofNat k) &&& ((1 : UInt64) <<< UInt64.ofNat j) = 0 := by
  apply UInt64.toBitVec_inj.mp
  ext b hb
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_ofNat, BitVec.getElem_and,
    BitVec.getElem_zero, toBitVec_mask_getElem k b hk hb, toBitVec_mask_getElem j b hj hb]
  by_cases hbk : b = k
  · subst hbk; simp [hne]
  · simp [hbk]

@[ext]
lemma ext {n : Nat} {a b : FixBS n} (h : ∀ i : Fin n, a.get i = b.get i) : a = b := by
  cases a with | mk wa ha_sz ha_un =>
  cases b with | mk wb hb_sz hb_un =>
  simp only [mk.injEq]
  apply Array.ext
  · rw [ha_sz, hb_sz]
  · intro w hwa hwb
    apply UInt64.toBitVec_inj.mp
    ext bit hbit
    let idx := w * 64 + bit
    have hdiv : idx / 64 = w := by omega
    have hmod : idx % 64 = bit := by omega
    by_cases hlt : idx < n
    · have hi := h ⟨idx, hlt⟩
      simp only [get_eq_toBitVec, hdiv, hmod] at hi
      exact hi
    · have hw_lt : w < wordLen n := ha_sz ▸ hwa
      have ha0 := ha_un idx (by omega) (by rw [hdiv]; exact hw_lt)
      have hb0 := hb_un idx (by omega) (by rw [hdiv]; exact hw_lt)
      simp only [hdiv, hmod] at ha0 hb0
      have ha_f : (wa[w]'hwa).toBitVec[bit] = false := by
        rw [← uint64_and_mask_ne_zero _ bit hbit, ha0]; rfl
      have hb_f : (wb[w]'hwb).toBitVec[bit] = false := by
        rw [← uint64_and_mask_ne_zero _ bit hbit, hb0]; rfl
      rw [ha_f, hb_f]

lemma toFinset_inj {n : Nat} {a b : FixBS n} : a.toFinset = b.toFinset ↔ a = b := by
  constructor
  · intro h
    ext i
    have hi := Finset.ext_iff.mp h i
    simp only [mem_toFinset] at hi
    cases ha : a.get i <;> cases hb : b.get i <;> simp_all
  · intro h; rw [h]

def set {n : Nat} (bs : FixBS n) (i : Fin n) : FixBS n where
  words := bs.words.set (i.val / 64)
    (bs.words[i.val / 64]'(by rw [bs.h_size]; exact wordIndex_lt i.isLt) |||
      ((1 : UInt64) <<< UInt64.ofNat (i.val % 64)))
    (by rw [bs.h_size]; exact wordIndex_lt i.isLt)
  h_size := by simp [bs.h_size]
  h_unused := by
    intro j hnj hj
    by_cases heq : j / 64 = i.val / 64
    · simp only [Array.getElem_set, heq, ↓reduceIte]
      have hne : i.val % 64 ≠ j % 64 := by omega
      exact uint64_or_and_eq_zero
        (by simpa [heq] using bs.h_unused j hnj hj)
        (uint64_mask_and_mask_eq_zero (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hne)
    · simp only [Array.getElem_set, Ne.symm heq, ↓reduceIte]
      exact bs.h_unused j hnj hj

def clear {n : Nat} (bs : FixBS n) (i : Fin n) : FixBS n where
  words := bs.words.set (i.val / 64)
    (bs.words[i.val / 64]'(by rw [bs.h_size]; exact wordIndex_lt i.isLt) &&&
      ~~~((1 : UInt64) <<< UInt64.ofNat (i.val % 64)))
    (by rw [bs.h_size]; exact wordIndex_lt i.isLt)
  h_size := by simp [bs.h_size]
  h_unused := by
    intro j hnj hj
    by_cases heq : j / 64 = i.val / 64
    · simp only [Array.getElem_set, heq, ↓reduceIte]
      exact uint64_and_and_eq_zero (by simpa [heq] using bs.h_unused j hnj hj)
    · simp only [Array.getElem_set, Ne.symm heq, ↓reduceIte]
      exact bs.h_unused j hnj hj

def flip {n : Nat} (bs : FixBS n) (i : Fin n) : FixBS n where
  words := bs.words.set (i.val / 64)
    (bs.words[i.val / 64]'(by rw [bs.h_size]; exact wordIndex_lt i.isLt) ^^^
      ((1 : UInt64) <<< UInt64.ofNat (i.val % 64)))
    (by rw [bs.h_size]; exact wordIndex_lt i.isLt)
  h_size := by simp [bs.h_size]
  h_unused := by
    intro j hnj hj
    by_cases heq : j / 64 = i.val / 64
    · simp only [Array.getElem_set, heq, ↓reduceIte]
      have hne : i.val % 64 ≠ j % 64 := by omega
      exact uint64_xor_and_eq_zero
        (by simpa [heq] using bs.h_unused j hnj hj)
        (uint64_mask_and_mask_eq_zero (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hne)
    · simp only [Array.getElem_set, Ne.symm heq, ↓reduceIte]
      exact bs.h_unused j hnj hj

@[simp]
lemma get_set {n : Nat} (bs : FixBS n) (i j : Fin n) :
    (bs.set i).get j = (j == i || bs.get j) := by
  simp only [get_eq_toBitVec, set, Array.getElem_set]
  by_cases heq : i.val / 64 = j.val / 64
  · simp only [heq, ↓reduceIte, UInt64.toBitVec_or, BitVec.getElem_or,
      toBitVec_mask_getElem _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    by_cases hij : j = i
    · subst hij; simp
    · have hmod : j.val % 64 ≠ i.val % 64 := by
        intro h; apply hij; exact Fin.ext (by omega)
      simp [hij, hmod]
  · have hij : j ≠ i := by intro h; subst h; exact heq rfl
    simp [heq, hij]

@[simp]
lemma get_clear {n : Nat} (bs : FixBS n) (i j : Fin n) :
    (bs.clear i).get j = (j != i && bs.get j) := by
  simp only [get_eq_toBitVec, clear, Array.getElem_set]
  by_cases heq : i.val / 64 = j.val / 64
  · simp only [heq, ↓reduceIte, UInt64.toBitVec_and, UInt64.toBitVec_not,
      BitVec.getElem_and, BitVec.getElem_not,
      toBitVec_mask_getElem _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    by_cases hij : j = i
    · subst hij; simp
    · have hmod : j.val % 64 ≠ i.val % 64 := by
        intro h; apply hij; exact Fin.ext (by omega)
      simp [hij, hmod]
  · have hij : j ≠ i := by intro h; subst h; exact heq rfl
    simp [heq, hij]

@[simp]
lemma get_flip {n : Nat} (bs : FixBS n) (i j : Fin n) :
    (bs.flip i).get j = (if j = i then !bs.get j else bs.get j) := by
  simp only [get_eq_toBitVec, flip, Array.getElem_set]
  by_cases heq : i.val / 64 = j.val / 64
  · simp only [heq, ↓reduceIte, UInt64.toBitVec_xor, BitVec.getElem_xor,
      toBitVec_mask_getElem _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    by_cases hij : j = i
    · subst hij; simp
    · have hmod : j.val % 64 ≠ i.val % 64 := by
        intro h; apply hij; exact Fin.ext (by omega)
      simp [hij, hmod]
  · have hij : j ≠ i := by intro h; subst h; exact heq rfl
    simp [heq, hij]

@[simp]
lemma toFinset_set {n : Nat} (bs : FixBS n) (i : Fin n) :
    (bs.set i).toFinset = insert i bs.toFinset := by
  ext j
  simp

@[simp]
lemma toFinset_clear {n : Nat} (bs : FixBS n) (i : Fin n) :
    (bs.clear i).toFinset = bs.toFinset.erase i := by
  ext j
  simp

def isEmpty {n : Nat} (bs : FixBS n) : Bool :=
  bs.words.all (· == 0)

@[simp]
lemma isEmpty_iff {n : Nat} (bs : FixBS n) :
    bs.isEmpty = true ↔ bs.toFinset = ∅ := by
  rw [← toFinset_empty n, toFinset_inj]
  unfold isEmpty empty
  constructor
  · intro h
    cases bs with | mk words h_size h_unused =>
    simp only [mk.injEq]
    apply Array.ext
    · simp [h_size]
    · intro i hi1 hi2
      have hall := Array.all_eq_true.mp h i hi1
      simp only [beq_iff_eq] at hall
      simp [hall]
  · intro h
    subst h
    rw [Array.all_eq_true]
    intro i hi
    simp

def intersects {n : Nat} (a b : FixBS n) : Bool :=
  !(a.intersection b).isEmpty

@[simp]
lemma intersects_iff {n : Nat} (a b : FixBS n) :
    a.intersects b = true ↔ (a.toFinset ∩ b.toFinset).Nonempty := by
  simp [intersects, Bool.eq_false_iff, Finset.nonempty_iff_ne_empty]

def swap {n : Nat} (bs : FixBS n) (a b : Fin n) : FixBS n :=
  let va := bs.get a
  let vb := bs.get b
  let bs1 := if vb then bs.set a else bs.clear a
  if va then bs1.set b else bs1.clear b

@[simp]
lemma get_swap {n : Nat} (bs : FixBS n) (a b i : Fin n) :
    (bs.swap a b).get i =
      if i = b then bs.get a else if i = a then bs.get b else bs.get i := by
  unfold swap
  by_cases hib : i = b
  · subst hib
    cases ha : bs.get a <;> cases hb : bs.get i <;> simp
  · by_cases hia : i = a
    · subst hia
      cases ha : bs.get i <;> cases hb : bs.get b <;> simp [hib]
    · cases ha : bs.get a <;> cases hb : bs.get b <;>
      simp [bne, hib, hia, beq_eq_false_iff_ne.mpr hib, beq_eq_false_iff_ne.mpr hia]

def ofList {n : Nat} (xs : List (Fin n)) : FixBS n :=
  xs.foldl FixBS.set (empty n)

private lemma toFinset_foldl_set {n : Nat} (bs : FixBS n) (xs : List (Fin n)) :
    (xs.foldl FixBS.set bs).toFinset = bs.toFinset ∪ xs.toFinset := by
  induction xs generalizing bs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, toFinset_set, List.toFinset_cons]
    ext i
    simp

@[simp]
lemma toFinset_ofList {n : Nat} (xs : List (Fin n)) :
    (ofList xs).toFinset = xs.toFinset := by
  simp [ofList, toFinset_foldl_set]

end FixBS
