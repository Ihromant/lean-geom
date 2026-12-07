import LeanGeom.Data.FixBS.Basic

/-!
# Bitmasks, Ranges, Complement, and Resizing for `FixBS`

Word-level bitmasks (`wordMask`, `rangeMask`), bitwise complement (`complement`, `full`),
range updates (`setRange`, `clearRange`, `flipRange`), `resize`, and `fixedFirst`.
-/

namespace FixBS

def wordMask (n i : Nat) : UInt64 :=
  if (i + 1) * 64 ≤ n then
    ~~~ (0 : UInt64)
  else if i * 64 < n then
    ((1 : UInt64) <<< (n - i * 64).toUInt64) - 1
  else
    0

lemma wordMask_toBitVec (n i k : Nat) (hk : k < 64) :
    (wordMask n i).toBitVec[k] = decide (i * 64 + k < n) := by
  unfold wordMask
  split_ifs with h1 h2
  · have hlt : i * 64 + k < n := by omega
    simp only [UInt64.toBitVec_not, BitVec.getElem_not]
    simp [hlt]
  · set r := n - i * 64
    have hr : r < 64 := by omega
    have hpow : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
    have hpow_lt : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hr
    have hshift : ((1 : UInt64) <<< r.toUInt64).toNat = 2 ^ r := by
      have hr64 : r < 2 ^ 64 := by omega
      have hru : r.toUInt64.toNat = r := by
        simp only [Nat.toUInt64]
        exact Nat.mod_eq_of_lt hr64
      rw [UInt64.toNat_shiftLeft, hru, Nat.mod_eq_of_lt hr]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      rw [h1, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hpow_lt]
    have hsub : (((1 : UInt64) <<< r.toUInt64) - 1).toNat = 2 ^ r - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · rw [hshift]; rfl
      · change (1 : UInt64).toNat ≤ ((1 : UInt64) <<< r.toUInt64).toNat
        rw [hshift]; exact hpow
    rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec, hsub, Nat.testBit_two_pow_sub_one]
    have hiff : k < r ↔ i * 64 + k < n := by omega
    simp [hiff]
  · have hge : ¬ (i * 64 + k < n) := by omega
    simp [hge]

lemma wordMask_unused {n : Nat} (w : UInt64) (idx : Nat) (hge : n ≤ idx) :
    ((w &&& wordMask n (idx / 64)) &&& ((1 : UInt64) <<< UInt64.ofNat (idx % 64))) = 0 := by
  have hbit :
      ((w &&& wordMask n (idx / 64)).toBitVec[idx % 64]'(Nat.mod_lt _ (by omega))) = false := by
    simp only [UInt64.toBitVec_and, BitVec.getElem_and,
      wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
    have hnot : ¬ (idx / 64 * 64 + idx % 64 < n) := by omega
    simp [hnot]
  rw [← uint64_and_mask_ne_zero _ (idx % 64) (Nat.mod_lt _ (by omega))] at hbit
  simpa using hbit

def complement {n : Nat} (bs : FixBS n) : FixBS n where
  words := bs.words.mapIdx (fun i w => (~~~ w) &&& wordMask n i)
  h_size := by simp [bs.h_size]
  h_unused := by
    intro idx hge hlt
    have hlt' : idx / 64 < bs.words.size := by rw [bs.h_size]; exact hlt
    have hbit :
        (((~~~ bs.words[idx / 64]'hlt') &&& wordMask n (idx / 64)).toBitVec[
          idx % 64]'(Nat.mod_lt _ (by omega))) = false := by
      simp only [UInt64.toBitVec_and, BitVec.getElem_and,
        wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
      have hnot : ¬ (idx / 64 * 64 + idx % 64 < n) := by omega
      simp [hnot]
    rw [← uint64_and_mask_ne_zero _ (idx % 64) (Nat.mod_lt _ (by omega))] at hbit
    simpa [Array.getElem_mapIdx] using hbit

@[simp]
lemma toFinset_complement {n : Nat} (bs : FixBS n) :
    bs.complement.toFinset = Finset.univ \ bs.toFinset := by
  ext x
  simp only [mem_toFinset, get_eq_toBitVec, Finset.mem_sdiff, Finset.mem_univ, true_and,
    complement, Array.getElem_mapIdx, UInt64.toBitVec_and, UInt64.toBitVec_not,
    BitVec.getElem_and, BitVec.getElem_not,
    wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
  have hlt : x.val / 64 * 64 + x.val % 64 < n := by omega
  simp [hlt]

def full (n : Nat) : FixBS n :=
  (empty (n := n)).complement

@[simp]
lemma toFinset_full (n : Nat) :
    (full n).toFinset = Finset.univ := by
  simp [full]

def rangeMask (fromIdx toIdx i : Nat) : UInt64 :=
  wordMask toIdx i &&& ~~~ (wordMask fromIdx i)

lemma rangeMask_toBitVec (fromIdx toIdx i k : Nat) (hk : k < 64) :
    (rangeMask fromIdx toIdx i).toBitVec[k] =
      decide (fromIdx ≤ i * 64 + k ∧ i * 64 + k < toIdx) := by
  simp only [rangeMask, UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getElem_and,
    BitVec.getElem_not, wordMask_toBitVec _ _ _ hk]
  by_cases h1 : i * 64 + k < toIdx <;> by_cases h2 : i * 64 + k < fromIdx
  · have h : ¬ (fromIdx ≤ i * 64 + k ∧ i * 64 + k < toIdx) := by omega
    simp [h1, h2]
  · have h : fromIdx ≤ i * 64 + k ∧ i * 64 + k < toIdx := by omega
    simp [h1, h2, h]
  · have h : ¬ (fromIdx ≤ i * 64 + k ∧ i * 64 + k < toIdx) := by omega
    simp [h1, h2]
  · have h : ¬ (fromIdx ≤ i * 64 + k ∧ i * 64 + k < toIdx) := by omega
    simp [h1, h2]

lemma rangeMask_unused {n : Nat} (fromIdx toIdx idx : Nat) (hge : n ≤ idx) :
    (rangeMask fromIdx (min toIdx n) (idx / 64) &&&
      ((1 : UInt64) <<< UInt64.ofNat (idx % 64))) = 0 := by
  have hbit :
      (rangeMask fromIdx (min toIdx n) (idx / 64)).toBitVec[
        idx % 64]'(Nat.mod_lt _ (by omega)) = false := by
    rw [rangeMask_toBitVec _ _ _ _ (Nat.mod_lt _ (by omega))]
    have hnot :
        ¬ (fromIdx ≤ idx / 64 * 64 + idx % 64 ∧ idx / 64 * 64 + idx % 64 < min toIdx n) := by
      omega
    simp only [hnot, decide_false]
  rw [← uint64_and_mask_ne_zero _ (idx % 64) (Nat.mod_lt _ (by omega))] at hbit
  simpa using hbit

def setRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) : FixBS n where
  words := bs.words.mapIdx (fun i w => w ||| rangeMask fromIdx (min toIdx n) i)
  h_size := by simp [bs.h_size]
  h_unused := by
    intro idx hge hlt
    simpa [Array.getElem_mapIdx] using
      uint64_or_and_eq_zero (bs.h_unused idx hge hlt) (rangeMask_unused fromIdx toIdx idx hge)

def clearRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) : FixBS n where
  words := bs.words.mapIdx (fun i w => w &&& ~~~ (rangeMask fromIdx (min toIdx n) i))
  h_size := by simp [bs.h_size]
  h_unused := by
    intro idx hge hlt
    simpa [Array.getElem_mapIdx] using uint64_and_and_eq_zero (bs.h_unused idx hge hlt)

def flipRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) : FixBS n where
  words := bs.words.mapIdx (fun i w => w ^^^ rangeMask fromIdx (min toIdx n) i)
  h_size := by simp [bs.h_size]
  h_unused := by
    intro idx hge hlt
    simpa [Array.getElem_mapIdx] using
      uint64_xor_and_eq_zero (bs.h_unused idx hge hlt) (rangeMask_unused fromIdx toIdx idx hge)

@[simp]
lemma get_setRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) (i : Fin n) :
    (bs.setRange fromIdx toIdx).get i =
      (bs.get i || decide (fromIdx ≤ i.val ∧ i.val < toIdx)) := by
  simp only [get_eq_toBitVec, setRange, Array.getElem_mapIdx, UInt64.toBitVec_or,
    BitVec.getElem_or, rangeMask_toBitVec _ _ _ _ (Nat.mod_lt _ (by omega))]
  have hiff :
      (fromIdx ≤ i.val / 64 * 64 + i.val % 64 ∧ i.val / 64 * 64 + i.val % 64 < min toIdx n) ↔
        (fromIdx ≤ i.val ∧ i.val < toIdx) := by
    omega
  simp only [hiff]

@[simp]
lemma get_clearRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) (i : Fin n) :
    (bs.clearRange fromIdx toIdx).get i =
      (bs.get i && !decide (fromIdx ≤ i.val ∧ i.val < toIdx)) := by
  simp only [get_eq_toBitVec, clearRange, Array.getElem_mapIdx, UInt64.toBitVec_and,
    UInt64.toBitVec_not, BitVec.getElem_and, BitVec.getElem_not,
    rangeMask_toBitVec _ _ _ _ (Nat.mod_lt _ (by omega))]
  have hdec :
      decide (fromIdx ≤ i.val / 64 * 64 + i.val % 64 ∧
        i.val / 64 * 64 + i.val % 64 < min toIdx n) =
        decide (fromIdx ≤ i.val ∧ i.val < toIdx) := by
    rw [decide_eq_decide]
    omega
  rw [hdec]

@[simp]
lemma get_flipRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) (i : Fin n) :
    (bs.flipRange fromIdx toIdx).get i =
      xor (bs.get i) (decide (fromIdx ≤ i.val ∧ i.val < toIdx)) := by
  simp only [get_eq_toBitVec, flipRange, Array.getElem_mapIdx, UInt64.toBitVec_xor,
    BitVec.getElem_xor, rangeMask_toBitVec _ _ _ _ (Nat.mod_lt _ (by omega))]
  have hdec :
      decide (fromIdx ≤ i.val / 64 * 64 + i.val % 64 ∧
        i.val / 64 * 64 + i.val % 64 < min toIdx n) =
        decide (fromIdx ≤ i.val ∧ i.val < toIdx) := by
    rw [decide_eq_decide]
    omega
  rw [hdec]

@[simp]
lemma toFinset_setRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) :
    (bs.setRange fromIdx toIdx).toFinset =
      bs.toFinset ∪ Finset.univ.filter (fun i : Fin n => fromIdx ≤ i.val ∧ i.val < toIdx) := by
  ext i
  simp

@[simp]
lemma toFinset_clearRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) :
    (bs.clearRange fromIdx toIdx).toFinset =
      bs.toFinset \ Finset.univ.filter (fun i : Fin n => fromIdx ≤ i.val ∧ i.val < toIdx) := by
  ext i
  simp only [mem_toFinset, get_clearRange, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp]
lemma toFinset_flipRange {n : Nat} (bs : FixBS n) (fromIdx toIdx : Nat) :
    (bs.flipRange fromIdx toIdx).toFinset =
      symmDiff bs.toFinset
        (Finset.univ.filter (fun i : Fin n => fromIdx ≤ i.val ∧ i.val < toIdx)) := by
  ext i
  simp only [mem_toFinset, get_flipRange, Finset.mem_symmDiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases bs.get i <;> by_cases h : fromIdx ≤ i.val ∧ i.val < toIdx <;> simp [h]

def resize {n : Nat} (bs : FixBS n) (m : Nat) : FixBS m where
  words := Array.ofFn (n := wordLen m) fun i =>
    if h : i.val < bs.words.size then
      bs.words[i.val] &&& wordMask m i.val
    else
      0
  h_size := by simp
  h_unused := by
    intro idx hge hlt
    simp only [Array.getElem_ofFn]
    split_ifs with h
    · have hbit :
          ((bs.words[idx / 64]'h &&& wordMask m (idx / 64)).toBitVec[
            idx % 64]'(Nat.mod_lt _ (by omega))) = false := by
        simp only [UInt64.toBitVec_and, BitVec.getElem_and,
          wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
        have hnot : ¬ (idx / 64 * 64 + idx % 64 < m) := by omega
        simp [hnot]
      rw [← uint64_and_mask_ne_zero _ (idx % 64) (Nat.mod_lt _ (by omega))] at hbit
      simpa using hbit
    · simp

@[simp]
lemma get_resize {n : Nat} (bs : FixBS n) (m : Nat) (i : Fin m) :
    (bs.resize m).get i = if h : i.val < n then bs.get ⟨i.val, h⟩ else false := by
  simp only [get_eq_toBitVec, resize, Array.getElem_ofFn]
  by_cases hn : i.val < n
  · have hw : i.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt hn
    simp only [hn, hw, ↓reduceDIte, UInt64.toBitVec_and, BitVec.getElem_and,
      wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
    have hlt : i.val / 64 * 64 + i.val % 64 < m := by omega
    simp [hlt]
  · simp only [hn, ↓reduceDIte]
    by_cases hw : i.val / 64 < bs.words.size
    · simp only [hw, ↓reduceDIte, UInt64.toBitVec_and, BitVec.getElem_and,
        wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
      have hun := bs.h_unused i.val (by omega) (by rw [← bs.h_size]; exact hw)
      have hbit :
          (bs.words[i.val / 64]'hw).toBitVec[i.val % 64]'(Nat.mod_lt _ (by omega)) = false := by
        rw [← uint64_and_mask_ne_zero _ (i.val % 64) (Nat.mod_lt _ (by omega)), hun]; rfl
      simp [hbit]
    · simp [hw]

def fixedFirst (n k : Nat) : FixBS n :=
  (empty n).setRange 0 k

@[simp]
lemma toFinset_fixedFirst (n k : Nat) :
    (fixedFirst n k).toFinset = Finset.univ.filter (fun x : Fin n => x.val < k) := by
  ext x
  simp [fixedFirst]

end FixBS
