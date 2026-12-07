import LeanGeom.Data.FixBS.Mask

/-!
# Shifts and Rotations for `FixBS`

Bitwise left/right shifts (`shiftLeft`, `shiftRight`), shifted unions (`orShifted`),
and cyclic rotations (`rotateRight`, `orModuleShifted`, `diffModuleShifted`).
-/

namespace FixBS

private lemma toBitVec_shiftLeft_getElem (w : UInt64) (off k : Nat)
    (hoff : off < 64) (hk : k < 64) :
    (w <<< UInt64.ofNat off).toBitVec[k] =
      if h : off ≤ k then w.toBitVec[k - off]'(by omega) else false := by
  have hshift : (w <<< UInt64.ofNat off).toBitVec = w.toBitVec <<< off := by
    rw [UInt64.toBitVec_shiftLeft]
    change w.toBitVec <<< ((UInt64.ofNat off).toBitVec % 64#64).toNat = _
    have hoff' : ((UInt64.ofNat off).toBitVec % 64#64).toNat = off := by
          simpa [BitVec.toNat_umod] using (by omega : off % 2 ^ 64 % 64 = off)
    rw [hoff']
  rw [hshift, BitVec.getElem_shiftLeft]
  by_cases h : off ≤ k
  · have hnot : ¬ (k < off) := by omega
    simp [h, hnot]
  · have hlt : k < off := by omega
    simp [h, hlt]

private lemma toBitVec_shiftRight_getElem (w : UInt64) (off k : Nat)
    (hoff : off < 64) (hk : k < 64) :
    (w >>> UInt64.ofNat off).toBitVec[k] =
      if h : off + k < 64 then w.toBitVec[off + k] else false := by
  rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec, UInt64.toNat_shiftRight]
  have hmod : (UInt64.ofNat off).toNat % 64 = off := by
    simpa using (by omega : off % 2 ^ 64 % 64 = off)
  rw [hmod, Nat.testBit_shiftRight]
  split_ifs with h
  · rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]
  · have hlt : w.toNat < 2 ^ (off + k) :=
      lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    exact testBit_eq_false_of_lt hlt

def shiftLeft {n : Nat} (bs : FixBS n) (shift : Nat) : FixBS n where
  words := Array.ofFn (n := wordLen n) fun i =>
    let di := shift / 64
    let off := shift % 64
    if h : di ≤ i.val then
      let w0 := bs.words[i.val - di]'(by rw [bs.h_size]; have := i.isLt; omega)
      let val :=
        if off == 0 then
          w0
        else
          let hi := w0 <<< UInt64.ofNat off
          let lo :=
            if hgt : di < i.val then
              bs.words[i.val - di - 1]'(by rw [bs.h_size]; have := i.isLt; omega) >>>
                UInt64.ofNat (64 - off)
            else
              0
          hi ||| lo
      val &&& wordMask n i.val
    else
      0
  h_size := by simp
  h_unused := by
    intro idx hge hlt
    simp only [Array.getElem_ofFn]
    by_cases h : shift / 64 ≤ idx / 64
    · simp only [h, ↓reduceDIte]
      exact wordMask_unused _ idx hge
    · simp [h]

@[simp]
lemma get_shiftLeft {n : Nat} (bs : FixBS n) (shift : Nat) (i : Fin n) :
    (bs.shiftLeft shift).get i =
      if h : shift ≤ i.val then bs.get ⟨i.val - shift, by omega⟩ else false := by
  simp only [get_eq_toBitVec, shiftLeft, Array.getElem_ofFn]
  by_cases hdi : shift / 64 ≤ i.val / 64
  · simp only [hdi, ↓reduceDIte, UInt64.toBitVec_and, BitVec.getElem_and,
      wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
    have hlt_n : i.val / 64 * 64 + i.val % 64 < n := by omega
    simp only [hlt_n, decide_true, Bool.and_true]
    by_cases hoff : shift % 64 = 0
    · simp only [hoff, beq_self_eq_true, ↓reduceIte]
      have hle : shift ≤ i.val := by omega
      simp only [hle, ↓reduceDIte]
      have hdiv : (i.val - shift) / 64 = i.val / 64 - shift / 64 := by omega
      have hmod : (i.val - shift) % 64 = i.val % 64 := by omega
      simp [hdiv, hmod]
    · have hne : (shift % 64 == 0) = false := beq_eq_false_iff_ne.mpr hoff
      simp only [hne, Bool.false_eq_true, ↓reduceIte, UInt64.toBitVec_or, BitVec.getElem_or,
        toBitVec_shiftLeft_getElem _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
      by_cases hmod_le : shift % 64 ≤ i.val % 64
      · have hle : shift ≤ i.val := by omega
        simp only [hmod_le, hle, ↓reduceDIte]
        have hlo : (if hgt : shift / 64 < i.val / 64 then
            bs.words[i.val / 64 - shift / 64 - 1]'(by
              rw [bs.h_size]; have := wordIndex_lt i.isLt; omega) >>>
              UInt64.ofNat (64 - shift % 64)
            else 0).toBitVec[i.val % 64]'(Nat.mod_lt _ (by omega)) = false := by
          split_ifs with hgt
          · rw [toBitVec_shiftRight_getElem _ _ _ (by omega) (Nat.mod_lt _ (by omega))]
            have hge64 : ¬ (64 - shift % 64 + i.val % 64 < 64) := by omega
            simp [hge64]
          · simp
        rw [hlo, Bool.or_false]
        have hdiv : (i.val - shift) / 64 = i.val / 64 - shift / 64 := by omega
        have hmod : (i.val - shift) % 64 = i.val % 64 - shift % 64 := by omega
        simp [hdiv, hmod]
      · simp only [hmod_le, ↓reduceDIte, Bool.false_or]
        by_cases hgt : shift / 64 < i.val / 64
        · have hle : shift ≤ i.val := by omega
          simp only [hgt, hle, ↓reduceDIte,
            toBitVec_shiftRight_getElem _ (64 - shift % 64) (i.val % 64)
              (by omega) (Nat.mod_lt _ (by omega))]
          have hlt64 : 64 - shift % 64 + i.val % 64 < 64 := by omega
          simp only [hlt64, ↓reduceDIte]
          have hdiv : (i.val - shift) / 64 = i.val / 64 - shift / 64 - 1 := by omega
          have hmod : (i.val - shift) % 64 = 64 - shift % 64 + i.val % 64 := by omega
          simp [hdiv, hmod]
        · have hnot : ¬ (shift ≤ i.val) := by omega
          simp [hgt, hnot]
  · have hnot : ¬ (shift ≤ i.val) := by omega
    simp [hdi, hnot]

def shiftRight {n : Nat} (bs : FixBS n) (shift : Nat) : FixBS n where
  words := Array.ofFn (n := wordLen n) fun i =>
    let di := shift / 64
    let off := shift % 64
    let lo :=
      if h : i.val + di < bs.words.size then
        bs.words[i.val + di] >>> UInt64.ofNat off
      else
        0
    let hi :=
      if h : off ≠ 0 ∧ i.val + di + 1 < bs.words.size then
        bs.words[i.val + di + 1]'(h.2) <<< UInt64.ofNat (64 - off)
      else
        0
    (lo ||| hi) &&& wordMask n i.val
  h_size := by simp
  h_unused := by
    intro idx hge hlt
    simp only [Array.getElem_ofFn]
    exact wordMask_unused _ idx hge

@[simp]
lemma get_shiftRight {n : Nat} (bs : FixBS n) (shift : Nat) (i : Fin n) :
    (bs.shiftRight shift).get i =
      if h : i.val + shift < n then bs.get ⟨i.val + shift, h⟩ else false := by
  simp only [get_eq_toBitVec, shiftRight, Array.getElem_ofFn, UInt64.toBitVec_and,
    UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or,
    wordMask_toBitVec _ _ _ (Nat.mod_lt _ (by omega))]
  have hlt_n : i.val / 64 * 64 + i.val % 64 < n := by omega
  simp only [hlt_n, decide_true, Bool.and_true]
  by_cases hsum : shift % 64 + i.val % 64 < 64
  · have hhi : (if h : shift % 64 ≠ 0 ∧ i.val / 64 + shift / 64 + 1 < bs.words.size then
        bs.words[i.val / 64 + shift / 64 + 1]'(h.2) <<< UInt64.ofNat (64 - shift % 64)
      else 0).toBitVec[i.val % 64]'(Nat.mod_lt _ (by omega)) = false := by
      split_ifs with h
      · rw [toBitVec_shiftLeft_getElem _ _ _ (by omega) (Nat.mod_lt _ (by omega))]
        have hnot : ¬ (64 - shift % 64 ≤ i.val % 64) := by omega
        simp [hnot]
      · simp
    rw [hhi, Bool.or_false]
    by_cases hlt : i.val + shift < n
    · have hw : i.val / 64 + shift / 64 < bs.words.size := by
        rw [bs.h_size]
        have hdiv : (i.val + shift) / 64 = i.val / 64 + shift / 64 := by omega
        rw [← hdiv]
        exact wordIndex_lt hlt
      simp only [hw, hlt, ↓reduceDIte,
        toBitVec_shiftRight_getElem _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), hsum]
      have hdiv : (i.val + shift) / 64 = i.val / 64 + shift / 64 := by omega
      have hmod : (i.val + shift) % 64 = shift % 64 + i.val % 64 := by omega
      simp [hdiv, hmod]
    · simp only [hlt, ↓reduceDIte]
      split_ifs with hw
      · rw [toBitVec_shiftRight_getElem _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
        simp only [hsum, ↓reduceDIte]
        have hdiv : (i.val + shift) / 64 = i.val / 64 + shift / 64 := by omega
        have hmod : (i.val + shift) % 64 = shift % 64 + i.val % 64 := by omega
        have hun := bs.h_unused (i.val + shift) (by omega) (by rw [hdiv, ← bs.h_size]; exact hw)
        simp only [hdiv, hmod] at hun
        rw [← uint64_and_mask_ne_zero _ (shift % 64 + i.val % 64) hsum, hun]; rfl
      · simp
  · have hlo : (if h : i.val / 64 + shift / 64 < bs.words.size then
        bs.words[i.val / 64 + shift / 64] >>> UInt64.ofNat (shift % 64)
      else 0).toBitVec[i.val % 64]'(Nat.mod_lt _ (by omega)) = false := by
      split_ifs with h
      · rw [toBitVec_shiftRight_getElem _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
        simp [hsum]
      · simp
    rw [hlo, Bool.false_or]
    have hoff : shift % 64 ≠ 0 := by omega
    by_cases hlt : i.val + shift < n
    · have hw : i.val / 64 + shift / 64 + 1 < bs.words.size := by
        rw [bs.h_size]
        have hdiv : (i.val + shift) / 64 = i.val / 64 + shift / 64 + 1 := by omega
        rw [← hdiv]
        exact wordIndex_lt hlt
      have hcond : shift % 64 ≠ 0 ∧ i.val / 64 + shift / 64 + 1 < bs.words.size := ⟨hoff, hw⟩
      split_ifs
      rw [toBitVec_shiftLeft_getElem _ (64 - shift % 64) (i.val % 64)
        (by omega) (Nat.mod_lt _ (by omega))]
      have hge : 64 - shift % 64 ≤ i.val % 64 := by omega
      rw [dite_eq_left hge]
      have hdiv : (i.val + shift) / 64 = i.val / 64 + shift / 64 + 1 := by omega
      have hmod : (i.val + shift) % 64 = i.val % 64 - (64 - shift % 64) := by omega
      simp [hdiv, hmod]
    · simp only [hlt, ↓reduceDIte]
      split_ifs with hcond
      · rw [toBitVec_shiftLeft_getElem _ _ _ (by omega) (Nat.mod_lt _ (by omega))]
        have hge : 64 - shift % 64 ≤ i.val % 64 := by omega
        simp only [hge, ↓reduceDIte]
        have hdiv : (i.val + shift) / 64 = i.val / 64 + shift / 64 + 1 := by omega
        have hmod : (i.val + shift) % 64 = i.val % 64 - (64 - shift % 64) := by omega
        have hun :=
          bs.h_unused (i.val + shift) (by omega) (by rw [hdiv, ← bs.h_size]; exact hcond.2)
        simp only [hdiv, hmod] at hun
        rw [← uint64_and_mask_ne_zero _ (i.val % 64 - (64 - shift % 64)) (by omega), hun]; rfl
      · simp

def orShifted {n : Nat} (a b : FixBS n) (shift : Nat) : FixBS n :=
  a.union (b.shiftLeft shift)

@[simp]
lemma get_orShifted {n : Nat} (a b : FixBS n) (shift : Nat) (i : Fin n) :
    (a.orShifted b shift).get i =
      (a.get i || if h : shift ≤ i.val then b.get ⟨i.val - shift, by omega⟩ else false) := by
  simp [orShifted]

def rotateRight {n : Nat} (bs : FixBS n) (cut : Nat) : FixBS n :=
  if n = 0 then bs
  else
    let c := cut % n
    if c = 0 then bs
    else (bs.shiftRight c).union (bs.shiftLeft (n - c))

@[simp]
lemma get_rotateRight {n : Nat} (bs : FixBS n) (cut : Nat) (i : Fin n) :
    (bs.rotateRight cut).get i =
      bs.get ⟨(i.val + cut) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := by
  have hi := i.isLt
  have hn : n ≠ 0 := by omega
  unfold rotateRight
  simp only [hn, ↓reduceIte]
  by_cases hc : cut % n = 0
  · simp only [hc, ↓reduceIte]
    congr 1
    apply Fin.ext
    dsimp
    rw [Nat.add_mod, hc, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hi]
  · simp only [hc, ↓reduceIte, get_union, get_shiftRight, get_shiftLeft]
    have hlt_c : cut % n < n := Nat.mod_lt _ (by omega)
    by_cases hsum : i.val + cut % n < n
    · have hnot : ¬ (n - cut % n ≤ i.val) := by omega
      simp only [hsum, hnot, ↓reduceDIte, Bool.or_false]
      congr 1
      apply Fin.ext
      dsimp
      rw [Nat.add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hsum]
    · have hle : n - cut % n ≤ i.val := by omega
      simp only [hsum, hle, ↓reduceDIte, Bool.false_or]
      congr 1
      apply Fin.ext
      dsimp
      have heq : (i.val + cut) % n = (i.val + cut % n) % n := by
        simp [Nat.add_mod]
      have hsub : i.val + cut % n = (i.val - (n - cut % n)) + n := by omega
      rw [heq, hsub, Nat.add_mod_right]
      symm
      exact Nat.mod_eq_of_lt (by omega)

def orModuleShifted {n : Nat} (a b : FixBS n) (cut : Nat) : FixBS n :=
  a.union (b.rotateRight cut)

def diffModuleShifted {n : Nat} (a b : FixBS n) (cut : Nat) : FixBS n :=
  a.diff (b.rotateRight cut)

@[simp]
lemma get_orModuleShifted {n : Nat} (a b : FixBS n) (cut : Nat) (i : Fin n) :
    (a.orModuleShifted b cut).get i =
      (a.get i || b.get ⟨(i.val + cut) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  simp [orModuleShifted]

@[simp]
lemma get_diffModuleShifted {n : Nat} (a b : FixBS n) (cut : Nat) (i : Fin n) :
    (a.diffModuleShifted b cut).get i =
      (a.get i && !b.get ⟨(i.val + cut) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  simp [diffModuleShifted]

end FixBS
