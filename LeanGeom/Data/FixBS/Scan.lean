import LeanGeom.Data.FixBS.Mask
import LeanGeom.Data.FixBS.Card

/-!
# Bit Scanning, Singleton Checks, and List Conversion for `FixBS`

Bit-scanning operations (`nextSetBit`, `firstSetBit`, `nextClearBit`, `previousSetBit`,
`lastSetBit`, `length`), singleton detection (`isSingleton`, `singleIntersection`),
and sorted list conversion (`toList`).
-/

namespace FixBS

private def isPowerOfTwo (w : UInt64) : Bool :=
  w != 0 && (w &&& (w - 1)) == 0

private lemma isPowerOfTwo_iff (w : UInt64) :
    isPowerOfTwo w = true ↔
      ∃ k < 64, ∀ j (hj : j < 64), w.toBitVec[j] = decide (j = k) := by
  unfold isPowerOfTwo
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨hne, hand⟩
    have hpos : 0 < w.toNat := by
      rcases Nat.eq_zero_or_pos w.toNat with h0 | hpos
      · exfalso; apply hne
        apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simpa using h0
      · exact hpos
    have hex : ∃ k, w.toNat.testBit k = true := by
      by_contra h
      push Not at h
      have h0 : w.toNat = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp [Bool.eq_false_iff.mpr (h k)]
      omega
    classical
    let k := Nat.find hex
    have hk_bit : w.toNat.testBit k = true := Nat.find_spec hex
    have hk_min : ∀ j < k, w.toNat.testBit j = false := fun j hj =>
      Bool.eq_false_iff.mpr (Nat.find_min hex hj)
    have hk_lt : k < 64 := by
      by_contra hge
      have hlt : w.toNat < 2 ^ k :=
        lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [testBit_eq_false_of_lt hlt] at hk_bit
      exact Bool.false_ne_true hk_bit
    refine ⟨k, hk_lt, fun j hj => ?_⟩
    rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]
    by_cases hjk : j = k
    · subst hjk; simpa using hk_bit
    · simp only [hjk, decide_false]
      by_cases hlt : j < k
      · exact hk_min j hlt
      · have hgt : k < j := by omega
        have hsub : (w - 1).toNat = w.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le _ _
            (by rw [UInt64.le_iff_toNat_le]; change 1 ≤ w.toNat; omega)]
          rfl
        have hand_j : (w.toNat.testBit j && (w.toNat - 1).testBit j) = false := by
          have h := congrArg (fun x => x.toBitVec[j]) hand
          simp only [UInt64.toBitVec_and, UInt64.toBitVec_ofNat, BitVec.getElem_and,
            BitVec.getElem_zero] at h
          simp only [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec, hsub] at h
          exact h
        have hdiv : 2 ^ k ∣ w.toNat := by
          rw [Nat.dvd_iff_mod_eq_zero]
          apply Nat.eq_of_testBit_eq
          intro m
          rw [Nat.testBit_mod_two_pow]
          by_cases hm : m < k
          · simp [hm, hk_min m hm]
          · simp [hm]
        rcases hdiv with ⟨q, hq⟩
        have hq_pos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hq_pos
          · simp at hq; omega
          · exact hq_pos
        have hsub_eq : w.toNat - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
          have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          calc w.toNat - 1 = 2 ^ k * q - 1 := by rw [hq]
            _ = 2 ^ k * (q - 1 + 1) - 1 := by rw [Nat.sub_add_cancel hq_pos]
            _ = 2 ^ k * (q - 1) + 2 ^ k - 1 := by rw [Nat.mul_add, Nat.mul_one]
            _ = 2 ^ k * (q - 1) + (2 ^ k - 1) := by omega
        have hq_odd : q % 2 = 1 := by
          have : (2 ^ k * q).testBit k = true := hq ▸ hk_bit
          rw [Nat.mul_comm, Nat.testBit_mul_two_pow] at this
          simpa [Nat.testBit_zero] using this
        have hq_bit : (q - 1).testBit (j - k) = q.testBit (j - k) := by
          obtain ⟨d, hd⟩ : ∃ d, j - k = d + 1 := ⟨j - k - 1, by omega⟩
          rw [hd, Nat.testBit_succ, Nat.testBit_succ]
          have : (q - 1) / 2 = q / 2 := by omega
          rw [this]
        have hsame : (w.toNat - 1).testBit j = w.toNat.testBit j := by
          have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
          have hdiv1 : (w.toNat - 1) / 2 ^ k = q - 1 := by
            rw [hsub_eq, Nat.mul_add_div hpos2k,
              Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k), Nat.add_zero]
          have hdiv2 : w.toNat / 2 ^ k = q := by
            rw [hq, Nat.mul_div_cancel_left q hpos2k]
          have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
            rw [← Nat.pow_add]; congr 1; omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at hq_bit ⊢
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1, hdiv2]
          exact hq_bit
        rw [hsame] at hand_j
        cases hb : w.toNat.testBit j <;> simp_all
  · rintro ⟨k, hk, hbits⟩
    have hval : w.toNat = 2 ^ k := by
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases hj : j < 64
      · have := hbits j hj
        rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec] at this
        rw [this, Nat.testBit_two_pow]
        by_cases hjk : j = k
        · simp [hjk]
        · have hkj : k ≠ j := Ne.symm hjk
          simp [hjk, hkj]
      · have hlt1 : w.toNat < 2 ^ j :=
          lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
        have hlt2 : 2 ^ k < 2 ^ j := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [testBit_eq_false_of_lt hlt1, testBit_eq_false_of_lt hlt2]
    refine ⟨?_, ?_⟩
    · intro h0
      have : w.toNat = 0 := by rw [h0]; rfl
      have : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    · apply UInt64.toBitVec_inj.mp
      ext j hj
      have hpos : 0 < w.toNat := by rw [hval]; exact Nat.two_pow_pos k
      have hsub : (w - 1).toNat = 2 ^ k - 1 := by
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; change 1 ≤ w.toNat; omega),
          hval]
        rfl
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_ofNat, BitVec.getElem_and,
        BitVec.getElem_zero, hbits j hj]
      by_cases hjk : j = k
      · subst hjk
        rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec, hsub]
        have hlt : 2 ^ j - 1 < 2 ^ j := Nat.sub_lt (Nat.two_pow_pos j) (by omega)
        simp [testBit_eq_false_of_lt hlt]
      · simp [hjk]

private def isSingletonAux (words : Array UInt64) (idx : Nat) (found : Bool) : Bool :=
  if h : idx < words.size then
    let w := words[idx]
    if w == 0 then
      isSingletonAux words (idx + 1) found
    else if !found && isPowerOfTwo w then
      isSingletonAux words (idx + 1) true
    else
      false
  else
    found
termination_by words.size - idx

private lemma isSingletonAux_true (words : Array UInt64) (idx : Nat) :
    isSingletonAux words idx true = true ↔
      ∀ j (hj : j < words.size), idx ≤ j → words[j] = 0 := by
  unfold isSingletonAux
  by_cases h : idx < words.size
  · simp only [h, ↓reduceDIte, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : words[idx] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [isSingletonAux_true words (idx + 1)]
      constructor
      · intro hall j hj hle
        by_cases heq : j = idx
        · subst heq; exact h0
        · exact hall j hj (by omega)
      · intro hall j hj hle
        exact hall j hj (by omega)
    · have hne : (words[idx] == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hall
      exact h0 (hall idx h (Nat.le_refl _))
  · simp only [h, ↓reduceDIte, true_iff]
    intro j hj hle
    omega
termination_by words.size - idx

private lemma isSingletonAux_false (words : Array UInt64) (idx : Nat) :
    isSingletonAux words idx false = true ↔
      ∃ (w : Nat) (hw : w < words.size), idx ≤ w ∧ isPowerOfTwo words[w] = true ∧
        ∀ j (hj : j < words.size), idx ≤ j → j ≠ w → words[j] = 0 := by
  unfold isSingletonAux
  by_cases h : idx < words.size
  · simp only [h, ↓reduceDIte, Bool.not_false, Bool.true_and]
    by_cases h0 : words[idx] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [isSingletonAux_false words (idx + 1)]
      constructor
      · rintro ⟨w, hw, hle, hpow, hall⟩
        refine ⟨w, hw, by omega, hpow, fun j hj hjle hjne => ?_⟩
        by_cases heq : j = idx
        · subst heq; exact h0
        · exact hall j hj (by omega) hjne
      · rintro ⟨w, hw, hle, hpow, hall⟩
        have hne : w ≠ idx := by
          intro heq; subst heq
          simp [isPowerOfTwo, h0] at hpow
        refine ⟨w, hw, by omega, hpow, fun j hj hjle hjne => hall j hj (by omega) hjne⟩
    · have hne : (words[idx] == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hpow : isPowerOfTwo words[idx] = true
      · simp only [hpow, ↓reduceIte]
        rw [isSingletonAux_true words (idx + 1)]
        constructor
        · intro hall
          refine ⟨idx, h, Nat.le_refl _, hpow, fun j hj hjle hjne => hall j hj (by omega)⟩
        · rintro ⟨w, hw, hle, _, hall⟩ j hj hjle
          have hw_eq : w = idx := by
            by_contra hne_w
            exact h0 (hall idx h (Nat.le_refl _) (Ne.symm hne_w))
          subst hw_eq
          exact hall j hj (by omega) (by omega)
      · simp only [hpow, Bool.false_eq_true, ↓reduceIte, false_iff]
        rintro ⟨w, hw, hle, hw_pow, hall⟩
        by_cases hw_eq : w = idx
        · subst hw_eq; exact hpow hw_pow
        · exact h0 (hall idx h (Nat.le_refl _) (Ne.symm hw_eq))
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨w, hw, hle, _, _⟩
    omega
termination_by words.size - idx

def isSingleton {n : Nat} (bs : FixBS n) : Bool :=
  isSingletonAux bs.words 0 false

@[simp]
lemma isSingleton_iff {n : Nat} (bs : FixBS n) :
    bs.isSingleton = true ↔ bs.toFinset.card = 1 := by
  rw [isSingleton, isSingletonAux_false, Finset.card_eq_one]
  constructor
  · rintro ⟨w, hw, _, hpow, hall⟩
    rw [isPowerOfTwo_iff] at hpow
    rcases hpow with ⟨k, hk, hbits⟩
    have hlt : w * 64 + k < n := by
      by_contra hge
      have hdiv : (w * 64 + k) / 64 = w := by omega
      have hmod : (w * 64 + k) % 64 = k := by omega
      have hun := bs.h_unused (w * 64 + k) (by omega) (by rw [hdiv, ← bs.h_size]; exact hw)
      simp only [hdiv, hmod] at hun
      have hbit := hbits k hk
      rw [← uint64_and_mask_ne_zero _ k hk, hun] at hbit
      simp at hbit
    refine ⟨⟨w * 64 + k, hlt⟩, ?_⟩
    ext i
    simp only [mem_toFinset, Finset.mem_singleton, get_eq_toBitVec]
    by_cases hwi : i.val / 64 = w
    · simp only [hwi, hbits (i.val % 64) (Nat.mod_lt _ (by omega)), decide_eq_true_eq]
      constructor
      · intro hmod; exact Fin.ext (by dsimp; omega)
      · intro hi; subst hi; dsimp; omega
    · have hzero :=
        hall (i.val / 64) (by rw [bs.h_size]; exact wordIndex_lt i.isLt) (Nat.zero_le _) hwi
      simp only [hzero, UInt64.toBitVec_ofNat, BitVec.getElem_zero, Bool.false_eq_true, false_iff]
      intro hi; subst hi; dsimp at hwi; omega
  · rintro ⟨a, ha⟩
    have ha_mem : a ∈ bs.toFinset := by rw [ha]; exact Finset.mem_singleton_self a
    have hwa : a.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt a.isLt
    refine ⟨a.val / 64, hwa, Nat.zero_le _, ?_, ?_⟩
    · rw [isPowerOfTwo_iff]
      refine ⟨a.val % 64, Nat.mod_lt _ (by omega), fun j hj => ?_⟩
      let idx := (a.val / 64) * 64 + j
      have hdiv : idx / 64 = a.val / 64 := by omega
      have hmod : idx % 64 = j := by omega
      by_cases hlt : idx < n
      · have hmem : (⟨idx, hlt⟩ : Fin n) ∈ bs.toFinset ↔ (⟨idx, hlt⟩ : Fin n) = a := by
          rw [ha, Finset.mem_singleton]
        simp only [mem_toFinset, get_eq_toBitVec, hdiv, hmod] at hmem
        by_cases hja : j = a.val % 64
        · subst hja
          have heq : (⟨idx, hlt⟩ : Fin n) = a := Fin.ext (by dsimp [idx]; omega)
          simp [hmem.mpr heq]
        · have hne : (⟨idx, hlt⟩ : Fin n) ≠ a := by
            intro heq; apply hja; have := congrArg Fin.val heq; dsimp [idx] at this; omega
          have hf : (bs.words[a.val / 64]'hwa).toBitVec[j] = false :=
            Bool.eq_false_iff.mpr (fun ht => hne (hmem.mp ht))
          simp [hja, hf]
      · have hne : j ≠ a.val % 64 := by intro heq; omega
        have hun := bs.h_unused idx (by omega) (by rw [hdiv]; exact wordIndex_lt a.isLt)
        simp only [hdiv, hmod] at hun
        have hf : (bs.words[a.val / 64]'hwa).toBitVec[j] = false := by
          rw [← uint64_and_mask_ne_zero _ j hj, hun]; rfl
        simp [hne, hf]
    · intro j hj _ hjne
      apply UInt64.toBitVec_inj.mp
      ext b hb
      simp only [UInt64.toBitVec_ofNat, BitVec.getElem_zero]
      let idx := j * 64 + b
      have hdiv : idx / 64 = j := by omega
      have hmod : idx % 64 = b := by omega
      by_cases hlt : idx < n
      · have hmem : (⟨idx, hlt⟩ : Fin n) ∈ bs.toFinset ↔ (⟨idx, hlt⟩ : Fin n) = a := by
          rw [ha, Finset.mem_singleton]
        simp only [mem_toFinset, get_eq_toBitVec, hdiv, hmod] at hmem
        have hne : (⟨idx, hlt⟩ : Fin n) ≠ a := by
          intro heq; apply hjne; have := congrArg Fin.val heq; dsimp [idx] at this; omega
        exact Bool.eq_false_iff.mpr (fun ht => hne (hmem.mp ht))
      · have hun := bs.h_unused idx (by omega) (by rw [hdiv, ← bs.h_size]; exact hj)
        simp only [hdiv, hmod] at hun
        rw [← uint64_and_mask_ne_zero _ b hb, hun]; rfl

def singleIntersection {n : Nat} (a b : FixBS n) : Bool :=
  (a.intersection b).isSingleton

@[simp]
lemma singleIntersection_iff {n : Nat} (a b : FixBS n) :
    a.singleIntersection b = true ↔ (a.toFinset ∩ b.toFinset).card = 1 := by
  simp [singleIntersection]

def firstBit64 (w : UInt64) (bit : Nat) : Option Nat :=
  if h : bit < 64 then
    if w.toBitVec[bit] then some bit
    else firstBit64 w (bit + 1)
  else
    none
termination_by 64 - bit

lemma firstBit64_eq_none (w : UInt64) (bit : Nat) :
    firstBit64 w bit = none ↔
      ∀ (j : Nat) (hj : j < 64), bit ≤ j → w.toBitVec[j] = false := by
  unfold firstBit64
  by_cases h : bit < 64
  · simp only [h, ↓reduceDIte]
    cases hb : w.toBitVec[bit] with
    | true =>
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
      refine ⟨bit, h, Nat.le_refl _, ?_⟩
      simp [hb]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firstBit64_eq_none w (bit + 1)]
      constructor
      · intro hall j hj hle
        by_cases heq : j = bit
        · subst heq; exact hb
        · exact hall j hj (by omega)
      · intro hall j hj hle
        exact hall j hj (by omega)
  · simp only [h, ↓reduceDIte, true_iff]
    intro j hj hle
    omega
termination_by 64 - bit

lemma firstBit64_eq_some (w : UInt64) (bit k : Nat) :
    firstBit64 w bit = some k ↔
      bit ≤ k ∧ ∃ (hk : k < 64), w.toBitVec[k] = true ∧
        ∀ (j : Nat) (hj : j < 64), bit ≤ j → j < k → w.toBitVec[j] = false := by
  unfold firstBit64
  by_cases h : bit < 64
  · simp only [h, ↓reduceDIte]
    cases hb : w.toBitVec[bit] with
    | true =>
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro heq; subst heq
        exact ⟨Nat.le_refl _, h, hb, fun j _ hle hlt => by omega⟩
      · rintro ⟨hle, hk, _, hmin⟩
        by_contra hne
        have hfalse := hmin bit h (Nat.le_refl _) (by omega)
        rw [hb] at hfalse
        simp at hfalse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [firstBit64_eq_some w (bit + 1) k]
      constructor
      · rintro ⟨hle, hk, htk, hmin⟩
        refine ⟨by omega, hk, htk, fun j hj hjle hjlt => ?_⟩
        by_cases heq : j = bit
        · subst heq; exact hb
        · exact hmin j hj (by omega) hjlt
      · rintro ⟨hle, hk, htk, hmin⟩
        have hne : k ≠ bit := by
          intro heq; subst heq; rw [hb] at htk; exact Bool.false_ne_true htk
        exact ⟨by omega, hk, htk, fun j hj hjle hjlt => hmin j hj (by omega) hjlt⟩
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hle, hk, _, _⟩
    omega
termination_by 64 - bit

private def nextSetBitAux {n : Nat} (bs : FixBS n) (wordIdx : Nat) (startBit : Nat) :
    Option (Fin n) :=
  if h : wordIdx < bs.words.size then
    let w := bs.words[wordIdx]
    if w == 0 then
      nextSetBitAux bs (wordIdx + 1) 0
    else
      match firstBit64 w startBit with
      | some b =>
        if hlt : wordIdx * 64 + b < n then
          some ⟨wordIdx * 64 + b, hlt⟩
        else
          none
      | none =>
        nextSetBitAux bs (wordIdx + 1) 0
  else
    none
termination_by bs.words.size - wordIdx

private lemma nextSetBitAux_eq_none {n : Nat} (bs : FixBS n) (wordIdx startBit : Nat)
    (hstart : startBit < 64) :
    nextSetBitAux bs wordIdx startBit = none ↔
      ∀ y ∈ bs.toFinset, y.val < wordIdx * 64 + startBit := by
  unfold nextSetBitAux
  by_cases h : wordIdx < bs.words.size
  · simp only [h, ↓reduceDIte]
    by_cases h0 : bs.words[wordIdx] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [nextSetBitAux_eq_none bs (wordIdx + 1) 0 (by omega)]
      constructor
      · intro hall y hy
        have hlt := hall y hy
        by_contra hge
        have hdiv : y.val / 64 = wordIdx := by omega
        simp only [mem_toFinset, get_eq_toBitVec, hdiv, h0, UInt64.toBitVec_ofNat,
          BitVec.getElem_zero, Bool.false_eq_true] at hy
      · intro hall y hy
        have hlt := hall y hy
        omega
    · have hne : (bs.words[wordIdx] == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : firstBit64 bs.words[wordIdx] startBit with
      | some b =>
        rw [firstBit64_eq_some] at hf
        rcases hf with ⟨hble, hb, hbit, _⟩
        have hlt : wordIdx * 64 + b < n := by
          by_contra hge
          have hdiv : (wordIdx * 64 + b) / 64 = wordIdx := by omega
          have hmod : (wordIdx * 64 + b) % 64 = b := by omega
          have hun :=
            bs.h_unused (wordIdx * 64 + b) (by omega) (by rw [hdiv, ← bs.h_size]; exact h)
          simp only [hdiv, hmod] at hun
          rw [← uint64_and_mask_ne_zero _ b hb, hun] at hbit
          simp at hbit
        simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff, not_forall]
        refine ⟨⟨wordIdx * 64 + b, hlt⟩, ?_, by dsimp; omega⟩
        simp only [mem_toFinset, get_eq_toBitVec]
        have hdiv : (wordIdx * 64 + b) / 64 = wordIdx := by omega
        have hmod : (wordIdx * 64 + b) % 64 = b := by omega
        simpa [hdiv, hmod] using hbit
      | none =>
        rw [firstBit64_eq_none] at hf
        rw [nextSetBitAux_eq_none bs (wordIdx + 1) 0 (by omega)]
        constructor
        · intro hall y hy
          have hlt := hall y hy
          by_contra hge
          have hdiv : y.val / 64 = wordIdx := by omega
          have hmod_ge : startBit ≤ y.val % 64 := by omega
          have hfalse := hf (y.val % 64) (Nat.mod_lt _ (by omega)) hmod_ge
          simp only [mem_toFinset, get_eq_toBitVec, hdiv, hfalse, Bool.false_eq_true] at hy
        · intro hall y hy
          have hlt := hall y hy
          omega
  · simp only [h, ↓reduceDIte, true_iff]
    intro y _
    have hlt : y.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt y.isLt
    omega
termination_by bs.words.size - wordIdx

private lemma nextSetBitAux_eq_some {n : Nat} (bs : FixBS n) (wordIdx startBit : Nat)
    (hstart : startBit < 64) (x : Fin n) :
    nextSetBitAux bs wordIdx startBit = some x ↔
      wordIdx * 64 + startBit ≤ x.val ∧ x ∈ bs.toFinset ∧
        ∀ y ∈ bs.toFinset, wordIdx * 64 + startBit ≤ y.val → x.val ≤ y.val := by
  unfold nextSetBitAux
  by_cases h : wordIdx < bs.words.size
  · simp only [h, ↓reduceDIte]
    by_cases h0 : bs.words[wordIdx] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [nextSetBitAux_eq_some bs (wordIdx + 1) 0 (by omega) x]
      have hge_iff : ∀ y ∈ bs.toFinset,
          wordIdx * 64 + startBit ≤ y.val ↔ (wordIdx + 1) * 64 + 0 ≤ y.val := by
        intro y hy
        constructor
        · intro hle
          by_contra hlt
          have hdiv : y.val / 64 = wordIdx := by omega
          simp only [mem_toFinset, get_eq_toBitVec, hdiv, h0, UInt64.toBitVec_ofNat,
            BitVec.getElem_zero, Bool.false_eq_true] at hy
        · intro hle; omega
      constructor
      · rintro ⟨hxle, hxmem, hmin⟩
        exact ⟨(hge_iff x hxmem).mpr hxle, hxmem,
          fun y hy hyle => hmin y hy ((hge_iff y hy).mp hyle)⟩
      · rintro ⟨hxle, hxmem, hmin⟩
        exact ⟨(hge_iff x hxmem).mp hxle, hxmem,
          fun y hy hyle => hmin y hy ((hge_iff y hy).mpr hyle)⟩
    · have hne : (bs.words[wordIdx] == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : firstBit64 bs.words[wordIdx] startBit with
      | some b =>
        rw [firstBit64_eq_some] at hf
        rcases hf with ⟨hble, hb, hbit, hbmin⟩
        have hlt : wordIdx * 64 + b < n := by
          by_contra hge
          have hdiv : (wordIdx * 64 + b) / 64 = wordIdx := by omega
          have hmod : (wordIdx * 64 + b) % 64 = b := by omega
          have hun :=
            bs.h_unused (wordIdx * 64 + b) (by omega) (by rw [hdiv, ← bs.h_size]; exact h)
          simp only [hdiv, hmod] at hun
          rw [← uint64_and_mask_ne_zero _ b hb, hun] at hbit
          simp at hbit
        have hcand_mem : (⟨wordIdx * 64 + b, hlt⟩ : Fin n) ∈ bs.toFinset := by
          simp only [mem_toFinset, get_eq_toBitVec]
          have hdiv : (wordIdx * 64 + b) / 64 = wordIdx := by omega
          have hmod : (wordIdx * 64 + b) % 64 = b := by omega
          simpa [hdiv, hmod] using hbit
        have hcand_min : ∀ y ∈ bs.toFinset,
            wordIdx * 64 + startBit ≤ y.val → wordIdx * 64 + b ≤ y.val := by
          intro y hy hyle
          by_contra hylt
          have hdiv : y.val / 64 = wordIdx := by omega
          have hfalse := hbmin (y.val % 64) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
          simp only [mem_toFinset, get_eq_toBitVec, hdiv, hfalse, Bool.false_eq_true] at hy
        simp only [hlt, ↓reduceDIte, Option.some.injEq]
        constructor
        · intro heq; subst heq
          exact ⟨by dsimp; omega, hcand_mem, fun y hy hyle => by dsimp; exact hcand_min y hy hyle⟩
        · rintro ⟨hxle, hxmem, hxmin⟩
          have h1 : x.val ≤ wordIdx * 64 + b :=
            hxmin ⟨wordIdx * 64 + b, hlt⟩ hcand_mem (by dsimp; omega)
          have h2 : wordIdx * 64 + b ≤ x.val := hcand_min x hxmem hxle
          exact Fin.ext (by dsimp; omega)
      | none =>
        rw [firstBit64_eq_none] at hf
        rw [nextSetBitAux_eq_some bs (wordIdx + 1) 0 (by omega) x]
        have hge_iff : ∀ y ∈ bs.toFinset,
            wordIdx * 64 + startBit ≤ y.val ↔ (wordIdx + 1) * 64 + 0 ≤ y.val := by
          intro y hy
          constructor
          · intro hle
            by_contra hlt
            have hdiv : y.val / 64 = wordIdx := by omega
            have hfalse := hf (y.val % 64) (Nat.mod_lt _ (by omega)) (by omega)
            simp only [mem_toFinset, get_eq_toBitVec, hdiv, hfalse, Bool.false_eq_true] at hy
          · intro hle; omega
        constructor
        · rintro ⟨hxle, hxmem, hmin⟩
          exact ⟨(hge_iff x hxmem).mpr hxle, hxmem,
            fun y hy hyle => hmin y hy ((hge_iff y hy).mp hyle)⟩
        · rintro ⟨hxle, hxmem, hmin⟩
          exact ⟨(hge_iff x hxmem).mp hxle, hxmem,
            fun y hy hyle => hmin y hy ((hge_iff y hy).mpr hyle)⟩
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hxle, _, _⟩
    have hlt : x.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt x.isLt
    omega
termination_by bs.words.size - wordIdx

def nextSetBit {n : Nat} (bs : FixBS n) (fromIdx : Nat) : Option (Fin n) :=
  nextSetBitAux bs (fromIdx / 64) (fromIdx % 64)

lemma nextSetBit_eq_none {n : Nat} (bs : FixBS n) (fromIdx : Nat) :
    bs.nextSetBit fromIdx = none ↔ ∀ y ∈ bs.toFinset, y.val < fromIdx := by
  rw [nextSetBit,
    nextSetBitAux_eq_none bs (fromIdx / 64) (fromIdx % 64) (Nat.mod_lt _ (by omega))]
  have hdivmod : fromIdx / 64 * 64 + fromIdx % 64 = fromIdx := by omega
  simp [hdivmod]

lemma nextSetBit_eq_some {n : Nat} (bs : FixBS n) (fromIdx : Nat) (x : Fin n) :
    bs.nextSetBit fromIdx = some x ↔
      fromIdx ≤ x.val ∧ x ∈ bs.toFinset ∧ ∀ y ∈ bs.toFinset, fromIdx ≤ y.val → x.val ≤ y.val := by
  rw [nextSetBit,
    nextSetBitAux_eq_some bs (fromIdx / 64) (fromIdx % 64) (Nat.mod_lt _ (by omega)) x]
  have hdivmod : fromIdx / 64 * 64 + fromIdx % 64 = fromIdx := by omega
  simp [hdivmod]

def firstSetBit {n : Nat} (bs : FixBS n) : Option (Fin n) :=
  bs.nextSetBit 0

lemma firstSetBit_eq_none {n : Nat} (bs : FixBS n) :
    bs.firstSetBit = none ↔ bs.toFinset = ∅ := by
  rw [firstSetBit, nextSetBit_eq_none, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy; exact Nat.not_lt_zero y.val (h y hy)
  · intro h y hy; exact (h y hy).elim

lemma firstSetBit_eq_some {n : Nat} (bs : FixBS n) (x : Fin n) :
    bs.firstSetBit = some x ↔ x ∈ bs.toFinset ∧ ∀ y ∈ bs.toFinset, x.val ≤ y.val := by
  rw [firstSetBit, nextSetBit_eq_some]
  simp

def nextClearBit {n : Nat} (bs : FixBS n) (fromIdx : Nat) : Option (Fin n) :=
  bs.complement.nextSetBit fromIdx

lemma nextClearBit_eq_none {n : Nat} (bs : FixBS n) (fromIdx : Nat) :
    bs.nextClearBit fromIdx = none ↔ ∀ y : Fin n, fromIdx ≤ y.val → y ∈ bs.toFinset := by
  rw [nextClearBit, nextSetBit_eq_none, toFinset_complement]
  constructor
  · intro h y hle
    by_contra hnot
    have hlt := h y (by simp [hnot])
    omega
  · intro h y hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hy
    by_contra hge
    exact hy (h y (by omega))

lemma nextClearBit_eq_some {n : Nat} (bs : FixBS n) (fromIdx : Nat) (x : Fin n) :
    bs.nextClearBit fromIdx = some x ↔
      fromIdx ≤ x.val ∧ x ∉ bs.toFinset ∧
        ∀ y : Fin n, y ∉ bs.toFinset → fromIdx ≤ y.val → x.val ≤ y.val := by
  rw [nextClearBit, nextSetBit_eq_some, toFinset_complement]
  simp

private def lastBit64 (w : UInt64) (limit : Nat) : Option Nat :=
  match limit with
  | 0 => none
  | k + 1 =>
    if h : k < 64 then
      if w.toBitVec[k] then some k
      else lastBit64 w k
    else
      lastBit64 w k

private lemma lastBit64_eq_none (w : UInt64) (limit : Nat) (hlim : limit ≤ 64) :
    lastBit64 w limit = none ↔
      ∀ (j : Nat) (hj : j < 64), j < limit → w.toBitVec[j] = false := by
  induction limit with
  | zero => simp [lastBit64]
  | succ k ih =>
    have hk : k < 64 := by omega
    simp only [lastBit64, hk, ↓reduceDIte]
    cases hb : w.toBitVec[k] with
    | true =>
      simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
      refine ⟨k, hk, by omega, ?_⟩
      simp [hb]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega)]
      constructor
      · intro hall j hj hlt
        by_cases heq : j = k
        · subst heq; exact hb
        · exact hall j hj (by omega)
      · intro hall j hj hlt
        exact hall j hj (by omega)

private lemma lastBit64_eq_some (w : UInt64) (limit m : Nat) (hlim : limit ≤ 64) :
    lastBit64 w limit = some m ↔
      m < limit ∧ ∃ (hm : m < 64), w.toBitVec[m] = true ∧
        ∀ (j : Nat) (hj : j < 64), m < j → j < limit → w.toBitVec[j] = false := by
  induction limit with
  | zero => simp [lastBit64]
  | succ k ih =>
    have hk : k < 64 := by omega
    simp only [lastBit64, hk, ↓reduceDIte]
    cases hb : w.toBitVec[k] with
    | true =>
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro heq; subst heq
        exact ⟨by omega, hk, hb, fun j _ hgt hlt => by omega⟩
      · rintro ⟨hlt, hm, _, hmax⟩
        by_contra hne
        have hfalse := hmax k hk (by omega) (by omega)
        rw [hb] at hfalse
        simp at hfalse
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (by omega)]
      constructor
      · rintro ⟨hlt, hm, htm, hmax⟩
        refine ⟨by omega, hm, htm, fun j hj hjgt hjlt => ?_⟩
        by_cases heq : j = k
        · subst heq; exact hb
        · exact hmax j hj hjgt (by omega)
      · rintro ⟨hlt, hm, htm, hmax⟩
        have hne : m ≠ k := by
          intro heq; subst heq; rw [hb] at htm; exact Bool.false_ne_true htm
        exact ⟨by omega, hm, htm, fun j hj hjgt hjlt => hmax j hj hjgt (by omega)⟩

private def prevBound (wordLimit bitLimit : Nat) : Nat :=
  if wordLimit = 0 then 0 else (wordLimit - 1) * 64 + bitLimit

private lemma prevBound_64 (w : Nat) : prevBound w 64 = w * 64 := by
  unfold prevBound
  cases w with
  | zero => rfl
  | succ w => simp [Nat.add_mul]

private def prevSetBitAux {n : Nat} (bs : FixBS n) (wordLimit bitLimit : Nat) :
    Option (Fin n) :=
  match wordLimit with
  | 0 => none
  | wIdx + 1 =>
    if h : wIdx < bs.words.size then
      let w := bs.words[wIdx]
      if w == 0 then
        prevSetBitAux bs wIdx 64
      else
        match lastBit64 w bitLimit with
        | some b =>
          if hlt : wIdx * 64 + b < n then
            some ⟨wIdx * 64 + b, hlt⟩
          else
            none
        | none =>
          prevSetBitAux bs wIdx 64
    else
      prevSetBitAux bs wIdx 64

private lemma prevSetBitAux_eq_none {n : Nat} (bs : FixBS n) (wordLimit : Nat)
    (hw : wordLimit ≤ bs.words.size) (bitLimit : Nat) (hb : bitLimit ≤ 64) :
    prevSetBitAux bs wordLimit bitLimit = none ↔
      ∀ y ∈ bs.toFinset, prevBound wordLimit bitLimit ≤ y.val := by
  induction wordLimit generalizing bitLimit with
  | zero => simp [prevSetBitAux, prevBound]
  | succ wIdx ih =>
    have hlt_w : wIdx < bs.words.size := by omega
    simp only [prevSetBitAux, hlt_w, ↓reduceDIte]
    have hpb : prevBound (wIdx + 1) bitLimit = wIdx * 64 + bitLimit := by simp [prevBound]
    rw [hpb]
    by_cases h0 : bs.words[wIdx] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [ih (by omega) 64 (Nat.le_refl _), prevBound_64]
      constructor
      · intro hall y hy
        have hge := hall y hy
        by_contra hlt
        have hdiv : y.val / 64 = wIdx := by omega
        simp only [mem_toFinset, get_eq_toBitVec, hdiv, h0, UInt64.toBitVec_ofNat,
          BitVec.getElem_zero, Bool.false_eq_true] at hy
      · intro hall y hy
        have hge := hall y hy
        omega
    · have hne : (bs.words[wIdx] == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : lastBit64 bs.words[wIdx] bitLimit with
      | some b =>
        rw [lastBit64_eq_some _ _ _ hb] at hf
        rcases hf with ⟨hblt, hb64, hbit, _⟩
        have hlt : wIdx * 64 + b < n := by
          by_contra hge
          have hdiv : (wIdx * 64 + b) / 64 = wIdx := by omega
          have hmod : (wIdx * 64 + b) % 64 = b := by omega
          have hun :=
            bs.h_unused (wIdx * 64 + b) (by omega) (by rw [hdiv, ← bs.h_size]; exact hlt_w)
          simp only [hdiv, hmod] at hun
          rw [← uint64_and_mask_ne_zero _ b hb64, hun] at hbit
          simp at hbit
        simp only [hlt, ↓reduceDIte, reduceCtorEq, false_iff, not_forall]
        refine ⟨⟨wIdx * 64 + b, hlt⟩, ?_, by dsimp; omega⟩
        simp only [mem_toFinset, get_eq_toBitVec]
        have hdiv : (wIdx * 64 + b) / 64 = wIdx := by omega
        have hmod : (wIdx * 64 + b) % 64 = b := by omega
        simpa [hdiv, hmod] using hbit
      | none =>
        rw [lastBit64_eq_none _ _ hb] at hf
        rw [ih (by omega) 64 (Nat.le_refl _), prevBound_64]
        constructor
        · intro hall y hy
          have hge := hall y hy
          by_contra hlt
          have hdiv : y.val / 64 = wIdx := by omega
          have hfalse := hf (y.val % 64) (Nat.mod_lt _ (by omega)) (by omega)
          simp only [mem_toFinset, get_eq_toBitVec, hdiv, hfalse, Bool.false_eq_true] at hy
        · intro hall y hy
          have hge := hall y hy
          omega

private lemma prevSetBitAux_eq_some {n : Nat} (bs : FixBS n) (wordLimit : Nat)
    (hw : wordLimit ≤ bs.words.size) (bitLimit : Nat) (hb : bitLimit ≤ 64) (x : Fin n) :
    prevSetBitAux bs wordLimit bitLimit = some x ↔
      x.val < prevBound wordLimit bitLimit ∧ x ∈ bs.toFinset ∧
        ∀ y ∈ bs.toFinset, y.val < prevBound wordLimit bitLimit → y.val ≤ x.val := by
  induction wordLimit generalizing bitLimit with
  | zero => simp [prevSetBitAux, prevBound]
  | succ wIdx ih =>
    have hlt_w : wIdx < bs.words.size := by omega
    simp only [prevSetBitAux, hlt_w, ↓reduceDIte]
    have hpb : prevBound (wIdx + 1) bitLimit = wIdx * 64 + bitLimit := by simp [prevBound]
    rw [hpb]
    by_cases h0 : bs.words[wIdx] = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      rw [ih (by omega) 64 (Nat.le_refl _), prevBound_64]
      have hlt_iff : ∀ y ∈ bs.toFinset, y.val < wIdx * 64 + bitLimit ↔ y.val < wIdx * 64 := by
        intro y hy
        constructor
        · intro hlt
          by_contra hge
          have hdiv : y.val / 64 = wIdx := by omega
          simp only [mem_toFinset, get_eq_toBitVec, hdiv, h0, UInt64.toBitVec_ofNat,
            BitVec.getElem_zero, Bool.false_eq_true] at hy
        · intro hlt; omega
      constructor
      · rintro ⟨hxlt, hxmem, hmax⟩
        exact ⟨(hlt_iff x hxmem).mpr hxlt, hxmem,
          fun y hy hylt => hmax y hy ((hlt_iff y hy).mp hylt)⟩
      · rintro ⟨hxlt, hxmem, hmax⟩
        exact ⟨(hlt_iff x hxmem).mp hxlt, hxmem,
          fun y hy hylt => hmax y hy ((hlt_iff y hy).mpr hylt)⟩
    · have hne : (bs.words[wIdx] == 0) = false := beq_eq_false_iff_ne.mpr h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      cases hf : lastBit64 bs.words[wIdx] bitLimit with
      | some b =>
        rw [lastBit64_eq_some _ _ _ hb] at hf
        rcases hf with ⟨hblt, hb64, hbit, hbmax⟩
        have hlt : wIdx * 64 + b < n := by
          by_contra hge
          have hdiv : (wIdx * 64 + b) / 64 = wIdx := by omega
          have hmod : (wIdx * 64 + b) % 64 = b := by omega
          have hun :=
            bs.h_unused (wIdx * 64 + b) (by omega) (by rw [hdiv, ← bs.h_size]; exact hlt_w)
          simp only [hdiv, hmod] at hun
          rw [← uint64_and_mask_ne_zero _ b hb64, hun] at hbit
          simp at hbit
        have hcand_mem : (⟨wIdx * 64 + b, hlt⟩ : Fin n) ∈ bs.toFinset := by
          simp only [mem_toFinset, get_eq_toBitVec]
          have hdiv : (wIdx * 64 + b) / 64 = wIdx := by omega
          have hmod : (wIdx * 64 + b) % 64 = b := by omega
          simpa [hdiv, hmod] using hbit
        have hcand_max : ∀ y ∈ bs.toFinset,
            y.val < wIdx * 64 + bitLimit → y.val ≤ wIdx * 64 + b := by
          intro y hy hylt
          by_contra hygt
          have hdiv : y.val / 64 = wIdx := by omega
          have hfalse := hbmax (y.val % 64) (Nat.mod_lt _ (by omega)) (by omega) (by omega)
          simp only [mem_toFinset, get_eq_toBitVec, hdiv, hfalse, Bool.false_eq_true] at hy
        simp only [hlt, ↓reduceDIte, Option.some.injEq]
        constructor
        · intro heq; subst heq
          exact ⟨by dsimp; omega, hcand_mem, fun y hy hylt => by dsimp; exact hcand_max y hy hylt⟩
        · rintro ⟨hxlt, hxmem, hxmax⟩
          have h1 : wIdx * 64 + b ≤ x.val :=
            hxmax ⟨wIdx * 64 + b, hlt⟩ hcand_mem (by dsimp; omega)
          have h2 : x.val ≤ wIdx * 64 + b := hcand_max x hxmem hxlt
          exact Fin.ext (by dsimp; omega)
      | none =>
        rw [lastBit64_eq_none _ _ hb] at hf
        rw [ih (by omega) 64 (Nat.le_refl _), prevBound_64]
        have hlt_iff : ∀ y ∈ bs.toFinset, y.val < wIdx * 64 + bitLimit ↔ y.val < wIdx * 64 := by
          intro y hy
          constructor
          · intro hlt
            by_contra hge
            have hdiv : y.val / 64 = wIdx := by omega
            have hfalse := hf (y.val % 64) (Nat.mod_lt _ (by omega)) (by omega)
            simp only [mem_toFinset, get_eq_toBitVec, hdiv, hfalse, Bool.false_eq_true] at hy
          · intro hlt; omega
        constructor
        · rintro ⟨hxlt, hxmem, hmax⟩
          exact ⟨(hlt_iff x hxmem).mpr hxlt, hxmem,
            fun y hy hylt => hmax y hy ((hlt_iff y hy).mp hylt)⟩
        · rintro ⟨hxlt, hxmem, hmax⟩
          exact ⟨(hlt_iff x hxmem).mp hxlt, hxmem,
            fun y hy hylt => hmax y hy ((hlt_iff y hy).mpr hylt)⟩

def previousSetBit {n : Nat} (bs : FixBS n) (fromIdx : Nat) : Option (Fin n) :=
  if fromIdx / 64 < bs.words.size then
    prevSetBitAux bs (fromIdx / 64 + 1) (fromIdx % 64 + 1)
  else
    prevSetBitAux bs bs.words.size 64

lemma previousSetBit_eq_none {n : Nat} (bs : FixBS n) (fromIdx : Nat) :
    bs.previousSetBit fromIdx = none ↔ ∀ y ∈ bs.toFinset, fromIdx < y.val := by
  unfold previousSetBit
  by_cases h : fromIdx / 64 < bs.words.size
  · simp only [h, ↓reduceIte]
    rw [prevSetBitAux_eq_none bs (fromIdx / 64 + 1) (by omega) (fromIdx % 64 + 1) (by omega)]
    have hpb : prevBound (fromIdx / 64 + 1) (fromIdx % 64 + 1) = fromIdx + 1 := by
      unfold prevBound
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
    simp [hpb, Nat.add_one_le_iff]
  · simp only [h, ↓reduceIte]
    rw [prevSetBitAux_eq_none bs bs.words.size (Nat.le_refl _) 64 (Nat.le_refl _), prevBound_64]
    constructor
    · intro hall y hy
      have hge := hall y hy
      have hlt : y.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt y.isLt
      omega
    · intro hall y hy
      have hgt := hall y hy
      have hlt : y.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt y.isLt
      omega

lemma previousSetBit_eq_some {n : Nat} (bs : FixBS n) (fromIdx : Nat) (x : Fin n) :
    bs.previousSetBit fromIdx = some x ↔
      x.val ≤ fromIdx ∧ x ∈ bs.toFinset ∧ ∀ y ∈ bs.toFinset, y.val ≤ fromIdx → y.val ≤ x.val := by
  unfold previousSetBit
  by_cases h : fromIdx / 64 < bs.words.size
  · simp only [h, ↓reduceIte]
    rw [prevSetBitAux_eq_some bs (fromIdx / 64 + 1) (by omega) (fromIdx % 64 + 1) (by omega) x]
    have hpb : prevBound (fromIdx / 64 + 1) (fromIdx % 64 + 1) = fromIdx + 1 := by
      unfold prevBound
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      omega
    simp [hpb, Nat.lt_add_one_iff]
  · simp only [h, ↓reduceIte]
    rw [prevSetBitAux_eq_some bs bs.words.size (Nat.le_refl _) 64 (Nat.le_refl _) x, prevBound_64]
    have hlt_all : ∀ y : Fin n, y.val < bs.words.size * 64 ∧ y.val ≤ fromIdx := by
      intro y
      have hlt : y.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt y.isLt
      omega
    constructor
    · rintro ⟨_, hxmem, hmax⟩
      exact ⟨(hlt_all x).2, hxmem, fun y hy _ => hmax y hy (hlt_all y).1⟩
    · rintro ⟨_, hxmem, hmax⟩
      exact ⟨(hlt_all x).1, hxmem, fun y hy _ => hmax y hy (hlt_all y).2⟩

def lastSetBit {n : Nat} (bs : FixBS n) : Option (Fin n) :=
  prevSetBitAux bs bs.words.size 64

lemma lastSetBit_eq_none {n : Nat} (bs : FixBS n) :
    bs.lastSetBit = none ↔ bs.toFinset = ∅ := by
  rw [lastSetBit, prevSetBitAux_eq_none bs bs.words.size (Nat.le_refl _) 64 (Nat.le_refl _),
    prevBound_64, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h y hy
    have hge := h y hy
    have hlt : y.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt y.isLt
    omega
  · intro h y hy
    exact (h y hy).elim

lemma lastSetBit_eq_some {n : Nat} (bs : FixBS n) (x : Fin n) :
    bs.lastSetBit = some x ↔ x ∈ bs.toFinset ∧ ∀ y ∈ bs.toFinset, y.val ≤ x.val := by
  rw [lastSetBit, prevSetBitAux_eq_some bs bs.words.size (Nat.le_refl _) 64 (Nat.le_refl _) x,
    prevBound_64]
  have hlt_all : ∀ y : Fin n, y.val < bs.words.size * 64 := by
    intro y
    have hlt : y.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt y.isLt
    omega
  constructor
  · rintro ⟨_, hxmem, hmax⟩; exact ⟨hxmem, fun y hy => hmax y hy (hlt_all y)⟩
  · rintro ⟨hxmem, hmax⟩; exact ⟨hlt_all x, hxmem, fun y hy _ => hmax y hy⟩

def length {n : Nat} (bs : FixBS n) : Nat :=
  match bs.lastSetBit with
  | none => 0
  | some x => x.val + 1

@[simp]
lemma length_eq_zero {n : Nat} (bs : FixBS n) :
    bs.length = 0 ↔ bs.toFinset = ∅ := by
  unfold length
  cases h : bs.lastSetBit with
  | none =>
    simp only [true_iff]
    exact (lastSetBit_eq_none bs).mp h
  | some x =>
    have hne : bs.toFinset ≠ ∅ := by
      intro hempty
      have hmem := (lastSetBit_eq_some bs x).mp h |>.1
      simp [hempty] at hmem
    simp [hne]

lemma length_le_iff {n : Nat} (bs : FixBS n) (k : Nat) :
    bs.length ≤ k ↔ ∀ x ∈ bs.toFinset, x.val < k := by
  cases h : bs.lastSetBit with
  | none =>
    have hempty := (lastSetBit_eq_none bs).mp h
    simp [length, h, hempty]
  | some x =>
    have hlen : bs.length = x.val + 1 := by simp [length, h]
    have hx := (lastSetBit_eq_some bs x).mp h
    rw [hlen]
    constructor
    · intro hle y hy
      have hyl := hx.2 y hy
      omega
    · intro hall
      have hxlt := hall x hx.1
      omega

lemma lt_length_of_mem {n : Nat} (bs : FixBS n) {x : Fin n} (hx : x ∈ bs.toFinset) :
    x.val < bs.length :=
  (bs.length_le_iff bs.length).mp (Nat.le_refl _) x hx

private def toListAux {n : Nat} (bs : FixBS n) (fromIdx : Nat) : List (Fin n) :=
  match h : bs.nextSetBit fromIdx with
  | none => []
  | some x => x :: toListAux bs (x.val + 1)
termination_by n - fromIdx
decreasing_by
  have hx := (bs.nextSetBit_eq_some fromIdx x).mp h
  omega

private lemma mem_toListAux {n : Nat} (bs : FixBS n) (fromIdx : Nat) (y : Fin n) :
    y ∈ toListAux bs fromIdx ↔ fromIdx ≤ y.val ∧ y ∈ bs.toFinset := by
  unfold toListAux
  split
  · rename_i h
    rw [bs.nextSetBit_eq_none] at h
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hle hy
    have hlt := h y hy
    omega
  · rename_i x h
    have hx := (bs.nextSetBit_eq_some fromIdx x).mp h
    rw [List.mem_cons, mem_toListAux bs (x.val + 1) y]
    constructor
    · rintro (rfl | ⟨hgt, hy⟩)
      · exact ⟨hx.1, hx.2.1⟩
      · exact ⟨by omega, hy⟩
    · rintro ⟨hle, hy⟩
      have hmin := hx.2.2 y hy hle
      by_cases heq : y = x
      · exact Or.inl heq
      · have hne : y.val ≠ x.val := fun hv => heq (Fin.ext hv)
        exact Or.inr ⟨by omega, hy⟩
termination_by n - fromIdx
decreasing_by
  omega

private lemma pairwise_toListAux {n : Nat} (bs : FixBS n) (fromIdx : Nat) :
    (toListAux bs fromIdx).Pairwise (· < ·) := by
  unfold toListAux
  split
  · exact List.Pairwise.nil
  · rename_i x h
    have hx := (bs.nextSetBit_eq_some fromIdx x).mp h
    rw [List.pairwise_cons]
    refine ⟨fun y hy => ?_, pairwise_toListAux bs (x.val + 1)⟩
    rw [mem_toListAux] at hy
    change x.val < y.val
    omega
termination_by n - fromIdx
decreasing_by
  omega

def toList {n : Nat} (bs : FixBS n) : List (Fin n) :=
  toListAux bs 0

@[simp]
lemma mem_toList {n : Nat} (bs : FixBS n) (y : Fin n) :
    y ∈ bs.toList ↔ y ∈ bs.toFinset := by
  simp [toList, mem_toListAux]

lemma toList_pairwise {n : Nat} (bs : FixBS n) :
    bs.toList.Pairwise (· < ·) :=
  pairwise_toListAux bs 0

lemma toList_nodup {n : Nat} (bs : FixBS n) :
    bs.toList.Nodup :=
  bs.toList_pairwise.imp (fun h => ne_of_lt h)

@[simp]
lemma toFinset_toList {n : Nat} (bs : FixBS n) :
    bs.toList.toFinset = bs.toFinset := by
  ext y
  simp

@[simp]
lemma length_toList {n : Nat} (bs : FixBS n) :
    bs.toList.length = bs.card := by
  rw [card_eq, ← toFinset_toList, List.toFinset_card_of_nodup bs.toList_nodup]

end FixBS
