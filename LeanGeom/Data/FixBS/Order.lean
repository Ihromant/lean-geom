import LeanGeom.Data.FixBS.Scan

/-!
# Subset, Fullness, and Lexicographic Order for `FixBS`

Subset testing (`isSubset`), prefix fullness testing (`isFull`), and lexicographic
ordering (`compare`, `Ord (FixBS n)`) for fixed-size bitsets.
-/

namespace FixBS

private def isSubsetAux (wa wb : Array UInt64) (idx : Nat) : Bool :=
  if h : idx < wa.size ∧ idx < wb.size then
    if (wa[idx]'h.1 &&& wb[idx]'h.2) == wa[idx]'h.1 then
      isSubsetAux wa wb (idx + 1)
    else
      false
  else
    true
termination_by wa.size - idx

private lemma isSubsetAux_iff (wa wb : Array UInt64) (hsize : wa.size = wb.size) (idx : Nat) :
    isSubsetAux wa wb idx = true ↔
      ∀ (j : Nat) (hja : j < wa.size) (hjb : j < wb.size), idx ≤ j →
        (wa[j]'hja &&& wb[j]'hjb) = wa[j]'hja := by
  unfold isSubsetAux
  by_cases h : idx < wa.size ∧ idx < wb.size
  · simp only [h, and_self, ↓reduceDIte]
    by_cases heq : (wa[idx]'h.1 &&& wb[idx]'h.2) = wa[idx]'h.1
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      rw [isSubsetAux_iff wa wb hsize (idx + 1)]
      constructor
      · intro hall j hja hjb hle
        by_cases hj : j = idx
        · subst hj; exact heq
        · exact hall j hja hjb (by omega)
      · intro hall j hja hjb hle
        exact hall j hja hjb (by omega)
    · have hne : ((wa[idx]'h.1 &&& wb[idx]'h.2) == wa[idx]'h.1) = false :=
        beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact heq (hall idx h.1 h.2 (Nat.le_refl _))
  · simp only [h, ↓reduceDIte, true_iff]
    intro j hja hjb hle
    omega
termination_by wa.size - idx

def isSubset {n : Nat} (a b : FixBS n) : Bool :=
  isSubsetAux a.words b.words 0

@[simp]
lemma isSubset_iff {n : Nat} (a b : FixBS n) :
    a.isSubset b = true ↔ a.toFinset ⊆ b.toFinset := by
  rw [isSubset, isSubsetAux_iff a.words b.words (by rw [a.h_size, b.h_size])]
  constructor
  · intro hall x hx
    simp only [mem_toFinset, get_eq_toBitVec] at hx ⊢
    have hwa : x.val / 64 < a.words.size := by rw [a.h_size]; exact wordIndex_lt x.isLt
    have hwb : x.val / 64 < b.words.size := by rw [b.h_size]; exact wordIndex_lt x.isLt
    have heq := hall (x.val / 64) hwa hwb (Nat.zero_le _)
    have hbv := congrArg (fun w => w.toBitVec[x.val % 64]'(Nat.mod_lt _ (by omega))) heq
    simp only [UInt64.toBitVec_and, BitVec.getElem_and, hx, Bool.true_and] at hbv
    exact hbv
  · intro hsub j hja hjb _
    apply UInt64.toBitVec_inj.mp
    ext k hk
    simp only [UInt64.toBitVec_and, BitVec.getElem_and]
    cases ha : (a.words[j]'hja).toBitVec[k] with
    | false => simp
    | true =>
      simp only [Bool.true_and]
      have hlt : j * 64 + k < n := by
        by_contra hge
        have hdiv : (j * 64 + k) / 64 = j := by omega
        have hmod : (j * 64 + k) % 64 = k := by omega
        have hun := a.h_unused (j * 64 + k) (by omega) (by rw [hdiv, ← a.h_size]; exact hja)
        simp only [hdiv, hmod] at hun
        rw [← uint64_and_mask_ne_zero _ k hk, hun] at ha
        simp at ha
      have hdiv : (j * 64 + k) / 64 = j := by omega
      have hmod : (j * 64 + k) % 64 = k := by omega
      have hmem : (⟨j * 64 + k, hlt⟩ : Fin n) ∈ a.toFinset := by
        simp only [mem_toFinset, get_eq_toBitVec]
        simpa [hdiv, hmod] using ha
      have hbmem := hsub hmem
      simp only [mem_toFinset, get_eq_toBitVec] at hbmem
      simpa [hdiv, hmod] using hbmem

private def isFullAux (words : Array UInt64) (desired idx : Nat) : Bool :=
  if h : idx < words.size then
    let m := wordMask desired idx
    if (words[idx] &&& m) == m then
      isFullAux words desired (idx + 1)
    else
      false
  else
    true
termination_by words.size - idx

private lemma isFullAux_iff (words : Array UInt64) (desired idx : Nat) :
    isFullAux words desired idx = true ↔
      ∀ (j : Nat) (hj : j < words.size), idx ≤ j →
        (words[j] &&& wordMask desired j) = wordMask desired j := by
  unfold isFullAux
  by_cases h : idx < words.size
  · simp only [h, ↓reduceDIte]
    by_cases heq : (words[idx] &&& wordMask desired idx) = wordMask desired idx
    · simp only [heq, beq_self_eq_true, ↓reduceIte]
      rw [isFullAux_iff words desired (idx + 1)]
      constructor
      · intro hall j hj hle
        by_cases hj_eq : j = idx
        · subst hj_eq; exact heq
        · exact hall j hj (by omega)
      · intro hall j hj hle
        exact hall j hj (by omega)
    · have hne : ((words[idx] &&& wordMask desired idx) == wordMask desired idx) = false :=
        beq_eq_false_iff_ne.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact heq (hall idx h (Nat.le_refl _))
  · simp only [h, ↓reduceDIte, true_iff]
    intro j hj hle
    omega
termination_by words.size - idx

def isFull {n : Nat} (bs : FixBS n) (desired : Nat) : Bool :=
  if desired ≤ n then
    isFullAux bs.words desired 0
  else
    false

@[simp]
lemma isFull_iff {n : Nat} (bs : FixBS n) (desired : Nat) :
    bs.isFull desired = true ↔
      desired ≤ n ∧ ∀ i : Fin n, i.val < desired → i ∈ bs.toFinset := by
  unfold isFull
  by_cases hle : desired ≤ n
  · simp only [hle, ↓reduceIte, true_and, isFullAux_iff]
    constructor
    · intro hall i hi
      simp only [mem_toFinset, get_eq_toBitVec]
      have hwi : i.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt i.isLt
      have heq := hall (i.val / 64) hwi (Nat.zero_le _)
      have hbv := congrArg (fun w => w.toBitVec[i.val % 64]'(Nat.mod_lt _ (by omega))) heq
      simp only [UInt64.toBitVec_and, BitVec.getElem_and,
        wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))] at hbv
      have hlt : i.val / 64 * 64 + i.val % 64 < desired := by omega
      simp only [hlt, decide_true, Bool.and_true] at hbv
      exact hbv
    · intro hall j hj _
      apply UInt64.toBitVec_inj.mp
      ext k hk
      simp only [UInt64.toBitVec_and, BitVec.getElem_and, wordMask_toBitVec _ _ _ hk]
      by_cases hlt : j * 64 + k < desired
      · have hlt_n : j * 64 + k < n := by omega
        have hmem := hall ⟨j * 64 + k, hlt_n⟩ hlt
        simp only [mem_toFinset, get_eq_toBitVec] at hmem
        have hdiv : (j * 64 + k) / 64 = j := by omega
        have hmod : (j * 64 + k) % 64 = k := by omega
        have hbit : (bs.words[j]'hj).toBitVec[k] = true := by simpa [hdiv, hmod] using hmem
        simp [hlt, hbit]
      · simp [hlt]
  · simp [hle]

private lemma uint64_xor_comm (x y : UInt64) : x ^^^ y = y ^^^ x := by
  apply UInt64.toBitVec_inj.mp
  ext k hk
  simp [Bool.xor_comm]

private lemma uint64_xor_eq_zero_iff (x y : UInt64) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    apply UInt64.toBitVec_inj.mp
    ext k hk
    have hk' := congrArg (fun w => w.toBitVec[k]) h
    simp only [UInt64.toBitVec_xor, UInt64.toBitVec_ofNat, BitVec.getElem_xor,
      BitVec.getElem_zero] at hk'
    cases hx : x.toBitVec[k] <;> cases hy : y.toBitVec[k] <;> simp_all
  · intro h
    subst h
    apply UInt64.toBitVec_inj.mp
    ext k hk
    simp

private def compareAux (wa wb : Array UInt64) (idx : Nat) : Ordering :=
  if h : idx < wa.size ∧ idx < wb.size then
    let diff := wa[idx]'h.1 ^^^ wb[idx]'h.2
    if diff == 0 then
      compareAux wa wb (idx + 1)
    else
      match firstBit64 diff 0 with
      | some b =>
        if hb : b < 64 then
          if (wa[idx]'h.1).toBitVec[b] then Ordering.lt else Ordering.gt
        else
          Ordering.eq
      | none => Ordering.eq
  else
    Ordering.eq
termination_by wa.size - idx

private lemma compareAux_swap (wa wb : Array UInt64) (hsize : wa.size = wb.size) (idx : Nat) :
    compareAux wa wb idx = (compareAux wb wa idx).swap := by
  unfold compareAux
  by_cases h : idx < wa.size ∧ idx < wb.size
  · have h' : idx < wb.size ∧ idx < wa.size := ⟨h.2, h.1⟩
    simp only [h, and_self, ↓reduceDIte]
    have hcomm : wa[idx]'h.1 ^^^ wb[idx]'h.2 = wb[idx]'h.2 ^^^ wa[idx]'h.1 :=
      uint64_xor_comm _ _
    rw [hcomm]
    by_cases h0 : wb[idx]'h.2 ^^^ wa[idx]'h.1 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      exact compareAux_swap wa wb hsize (idx + 1)
    · have hne : (wb[idx]'h.2 ^^^ wa[idx]'h.1 == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : firstBit64 (wb[idx]'h.2 ^^^ wa[idx]'h.1) 0 with
      | none => rfl
      | some b =>
        rw [firstBit64_eq_some] at hf
        rcases hf with ⟨_, hb, hbit, _⟩
        simp only [hb, ↓reduceDIte, UInt64.toBitVec_xor, BitVec.getElem_xor] at hbit ⊢
        cases ha : (wa[idx]'h.1).toBitVec[b] <;> cases hb' : (wb[idx]'h.2).toBitVec[b] <;>
          simp_all [Ordering.swap]
  · have h' : ¬ (idx < wb.size ∧ idx < wa.size) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
    simp [h, h', Ordering.swap]
termination_by wa.size - idx

private lemma compareAux_eq_eq (wa wb : Array UInt64) (hsize : wa.size = wb.size) (idx : Nat) :
    compareAux wa wb idx = .eq ↔
      ∀ (j : Nat) (hja : j < wa.size) (hjb : j < wb.size), idx ≤ j → wa[j]'hja = wb[j]'hjb := by
  unfold compareAux
  by_cases h : idx < wa.size ∧ idx < wb.size
  · simp only [h, and_self, ↓reduceDIte]
    by_cases h0 : wa[idx]'h.1 ^^^ wb[idx]'h.2 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [uint64_xor_eq_zero_iff] at h0
      rw [compareAux_eq_eq wa wb hsize (idx + 1)]
      constructor
      · intro hall j hja hjb hle
        by_cases hj : j = idx
        · subst hj; exact h0
        · exact hall j hja hjb (by omega)
      · intro hall j hja hjb hle
        exact hall j hja hjb (by omega)
    · have hne : (wa[idx]'h.1 ^^^ wb[idx]'h.2 == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : firstBit64 (wa[idx]'h.1 ^^^ wb[idx]'h.2) 0 with
      | none =>
        exfalso
        rw [firstBit64_eq_none] at hf
        apply h0
        apply UInt64.toBitVec_inj.mp
        ext k hk
        simpa using hf k hk (Nat.zero_le _)
      | some b =>
        rw [firstBit64_eq_some] at hf
        rcases hf with ⟨_, hb, _, _⟩
        simp only [hb, ↓reduceDIte]
        have hfalse : (if (wa[idx]'h.1).toBitVec[b] then Ordering.lt else Ordering.gt) ≠ .eq := by
          cases (wa[idx]'h.1).toBitVec[b] <;> decide
        simp only [hfalse, false_iff]
        intro hall
        exact h0 ((uint64_xor_eq_zero_iff _ _).mpr (hall idx h.1 h.2 (Nat.le_refl _)))
  · simp only [h, ↓reduceDIte, true_iff]
    intro j hja hjb hle
    omega
termination_by wa.size - idx

private lemma compareAux_eq_lt {n : Nat} (a b : FixBS n) (idx : Nat) :
    compareAux a.words b.words idx = .lt ↔
      ∃ x : Fin n, idx ≤ x.val / 64 ∧ a.get x = true ∧ b.get x = false ∧
        ∀ y : Fin n, idx ≤ y.val / 64 → y.val < x.val → a.get y = b.get y := by
  unfold compareAux
  by_cases h : idx < a.words.size ∧ idx < b.words.size
  · simp only [h, and_self, ↓reduceDIte]
    by_cases h0 : a.words[idx]'h.1 ^^^ b.words[idx]'h.2 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [uint64_xor_eq_zero_iff] at h0
      rw [compareAux_eq_lt a b (idx + 1)]
      have heq_idx : ∀ y : Fin n, y.val / 64 = idx → a.get y = b.get y := by
        intro y hy
        simp only [get_eq_toBitVec, hy, h0]
      constructor
      · rintro ⟨x, hxle, hxa, hxb, hmin⟩
        refine ⟨x, by omega, hxa, hxb, fun y hyle hylt => ?_⟩
        by_cases hy : y.val / 64 = idx
        · exact heq_idx y hy
        · exact hmin y (by omega) hylt
      · rintro ⟨x, hxle, hxa, hxb, hmin⟩
        have hxne : x.val / 64 ≠ idx := by
          intro hx; have := heq_idx x hx; rw [hxa, hxb] at this; cases this
        exact ⟨x, by omega, hxa, hxb, fun y hyle hylt => hmin y (by omega) hylt⟩
    · have hne : (a.words[idx]'h.1 ^^^ b.words[idx]'h.2 == 0) = false :=
        beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : firstBit64 (a.words[idx]'h.1 ^^^ b.words[idx]'h.2) 0 with
      | none =>
        exfalso
        rw [firstBit64_eq_none] at hf
        apply h0
        apply UInt64.toBitVec_inj.mp
        ext k hk
        simpa using hf k hk (Nat.zero_le _)
      | some k =>
        rw [firstBit64_eq_some] at hf
        rcases hf with ⟨_, hk, hbit, hmink⟩
        simp only [hk, ↓reduceDIte]
        simp only [UInt64.toBitVec_xor, BitVec.getElem_xor] at hbit
        have hlt_n : idx * 64 + k < n := by
          by_contra hge
          have hdiv : (idx * 64 + k) / 64 = idx := by omega
          have hmod : (idx * 64 + k) % 64 = k := by omega
          have huna := a.h_unused (idx * 64 + k) (by omega) (by rw [hdiv, ← a.h_size]; exact h.1)
          have hunb := b.h_unused (idx * 64 + k) (by omega) (by rw [hdiv, ← b.h_size]; exact h.2)
          simp only [hdiv, hmod] at huna hunb
          have ha : (a.words[idx]'h.1).toBitVec[k] = false := by
            rw [← uint64_and_mask_ne_zero _ k hk, huna]; rfl
          have hb : (b.words[idx]'h.2).toBitVec[k] = false := by
            rw [← uint64_and_mask_ne_zero _ k hk, hunb]; rfl
          simp [ha, hb] at hbit
        let x0 : Fin n := ⟨idx * 64 + k, hlt_n⟩
        have hdiv0 : x0.val / 64 = idx := by dsimp [x0]; omega
        have hmod0 : x0.val % 64 = k := by dsimp [x0]; omega
        have hprev : ∀ y : Fin n, idx ≤ y.val / 64 → y.val < x0.val → a.get y = b.get y := by
          intro y hyle hylt
          have hyd : y.val / 64 = idx := by dsimp [x0] at hylt; omega
          have hym : y.val % 64 < k := by dsimp [x0] at hylt; omega
          have hbf := hmink (y.val % 64) (Nat.mod_lt _ (by omega)) (Nat.zero_le _) hym
          simp only [UInt64.toBitVec_xor, BitVec.getElem_xor] at hbf
          simp only [get_eq_toBitVec, hyd]
          cases ha : (a.words[idx]'h.1).toBitVec[y.val % 64]'(Nat.mod_lt _ (by omega)) <;>
            cases hb : (b.words[idx]'h.2).toBitVec[y.val % 64]'(Nat.mod_lt _ (by omega)) <;>
            simp_all
        cases ha : (a.words[idx]'h.1).toBitVec[k] with
        | true =>
          have hb : (b.words[idx]'h.2).toBitVec[k] = false := by
            cases hb' : (b.words[idx]'h.2).toBitVec[k] <;> simp_all
          simp only [↓reduceIte, true_iff]
          refine ⟨x0, by omega, ?_, ?_, hprev⟩
          · simp only [get_eq_toBitVec, hdiv0, hmod0]; exact ha
          · simp only [get_eq_toBitVec, hdiv0, hmod0]; exact hb
        | false =>
          have hb : (b.words[idx]'h.2).toBitVec[k] = true := by
            cases hb' : (b.words[idx]'h.2).toBitVec[k] <;> simp_all
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
          intro x hxle hxa hxb hminx
          rcases lt_trichotomy x.val x0.val with hlt | heq | hgt
          · have heq' := hprev x hxle hlt
            rw [hxa, hxb] at heq'; cases heq'
          · have hx0 : x = x0 := Fin.ext heq
            subst hx0
            simp only [get_eq_toBitVec, hdiv0, hmod0, ha] at hxa
            exact Bool.false_ne_true hxa
          · have heq' := hminx x0 (by omega) hgt
            simp only [get_eq_toBitVec, hdiv0, hmod0, ha, hb] at heq'
            exact Bool.false_ne_true heq'
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_exists, not_and]
    intro x hxle _ _ _
    have h1 : x.val / 64 < a.words.size := by rw [a.h_size]; exact wordIndex_lt x.isLt
    have h2 : x.val / 64 < b.words.size := by rw [b.h_size]; exact wordIndex_lt x.isLt
    omega
termination_by a.words.size - idx

def compare {n : Nat} (a b : FixBS n) : Ordering :=
  compareAux a.words b.words 0

instance {n : Nat} : Ord (FixBS n) where
  compare := FixBS.compare

lemma compare_swap {n : Nat} (a b : FixBS n) :
    a.compare b = (b.compare a).swap :=
  compareAux_swap a.words b.words (by rw [a.h_size, b.h_size]) 0

@[simp]
lemma compare_eq_eq {n : Nat} (a b : FixBS n) :
    a.compare b = .eq ↔ a = b := by
  rw [compare, compareAux_eq_eq a.words b.words (by rw [a.h_size, b.h_size]) 0]
  constructor
  · intro hall
    ext i
    simp only [get_eq_toBitVec]
    have h1 : i.val / 64 < a.words.size := by rw [a.h_size]; exact wordIndex_lt i.isLt
    have h2 : i.val / 64 < b.words.size := by rw [b.h_size]; exact wordIndex_lt i.isLt
    rw [hall (i.val / 64) h1 h2 (Nat.zero_le _)]
  · intro h; subst h; intro j _ _ _; rfl

lemma compare_eq_lt {n : Nat} (a b : FixBS n) :
    a.compare b = .lt ↔
      ∃ x : Fin n, x ∈ a.toFinset ∧ x ∉ b.toFinset ∧
        ∀ y : Fin n, y.val < x.val → (y ∈ a.toFinset ↔ y ∈ b.toFinset) := by
  rw [compare, compareAux_eq_lt]
  constructor
  · rintro ⟨x, _, hxa, hxb, hmin⟩
    refine ⟨x, by simp [hxa], by simp [hxb], fun y hylt => ?_⟩
    simp [mem_toFinset, hmin y (Nat.zero_le _) hylt]
  · rintro ⟨x, hxa, hxb, hmin⟩
    simp only [mem_toFinset] at hxa hxb
    refine ⟨x, Nat.zero_le _, hxa, Bool.eq_false_iff.mpr hxb, fun y _ hylt => ?_⟩
    exact Bool.eq_iff_iff.mpr (by simpa [mem_toFinset] using hmin y hylt)

lemma compare_eq_gt {n : Nat} (a b : FixBS n) :
    a.compare b = .gt ↔
      ∃ x : Fin n, x ∉ a.toFinset ∧ x ∈ b.toFinset ∧
        ∀ y : Fin n, y.val < x.val → (y ∈ a.toFinset ↔ y ∈ b.toFinset) := by
  rw [compare_swap]
  have hswap : (b.compare a).swap = .gt ↔ b.compare a = .lt := by
    cases b.compare a <;> decide
  rw [hswap, compare_eq_lt]
  constructor
  · rintro ⟨x, hxb, hxa, hmin⟩
    exact ⟨x, hxa, hxb, fun y hylt => (hmin y hylt).symm⟩
  · rintro ⟨x, hxa, hxb, hmin⟩
    exact ⟨x, hxb, hxa, fun y hylt => (hmin y hylt).symm⟩

end FixBS
