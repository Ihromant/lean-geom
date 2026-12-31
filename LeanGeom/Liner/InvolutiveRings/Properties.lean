import LeanGeom.Liner.InvolutiveRings.CayleyDickson

/-!
# Properties of Cayley-Dickson Extensions (§31.4)

This file formalizes Theorem 31.4.1 (items 1–10 and 12; item 11 depends on Corollary 31.5.7
and is proved in §31.5), Theorem 31.4.8 (norm-multiplicativity of Cayley-Dickson extensions),
and Corollary 31.4.12 (characterization of alternative/inversive/reversive/norm-multiplicative
division Cayley-Dickson extensions).

## Main Results
- `Liner.InvolutiveRing.cd_isFlexible_iff` (Thm 31.4.1 (1))
- `Liner.InvolutiveRing.cd_isAlt_iff` (Thm 31.4.1 (2))
- `Liner.InvolutiveRing.cd_isAssoc_iff` (Thm 31.4.1 (3))
- `Liner.InvolutiveRing.cd_isComm_iff` (Thm 31.4.1 (4))
- `Liner.InvolutiveRing.cd_isAnisotropic_iff` (Thm 31.4.1 (5))
- `Liner.InvolutiveRing.cd_isInvolutiveAlgebra_iff` (Thm 31.4.1 (6))
- `Liner.InvolutiveRing.cd_isInvertible_and_isIntAssoc` (Thm 31.4.1 (7))
- `Liner.InvolutiveRing.cd_isAlt_and_isDivision_iff` (Thm 31.4.1 (8))
- `Liner.InvolutiveRing.cd_hasNoZeroDivisors` (Thm 31.4.1 (9))
- `Liner.InvolutiveRing.cd_isDivision_of_isFiniteDim` (Thm 31.4.1 (10))
- `Liner.InvolutiveRing.isDivision_of_cd_isDivision` (Thm 31.4.1 (12))
- `Liner.InvolutiveRing.cd_isNormMult_of`, `Liner.InvolutiveRing.cd_isNormMult_iff_of_isDivision`
  (Thm 31.4.8)
- `Liner.InvolutiveRing.cd_division_tfae` (Cor 31.4.12)
-/

namespace Liner

universe u

namespace InvolutiveRing

variable {R : Type u}

/-! ### Theorem 31.4.1 (1): Flexibility -/

/-- Claim 31.4.2: `((a, α) · (b, 0)) · (a, α) = (a, α) · ((b, 0) · (a, α))` when `R` is
flexible. -/
lemma cd_flexible_fst (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) {z : R}
    (a α b : R) :
    (I.cdNARing z).mul ((I.cdNARing z).mul (a, α) (b, I.zero)) (a, α) =
    (I.cdNARing z).mul (a, α) ((I.cdNARing z).mul (b, I.zero) (a, α)) := by
  apply Prod.ext
  · change I.add (I.mul (I.add (I.mul a b) (I.mul z (I.mul I.zero (I.inv α)))) a)
        (I.mul z (I.mul α (I.inv (I.add (I.mul (I.inv a) I.zero) (I.mul b α))))) =
      I.add (I.mul a (I.add (I.mul b a) (I.mul z (I.mul α (I.inv I.zero)))))
        (I.mul z (I.mul (I.add (I.mul (I.inv b) α) (I.mul a I.zero)) (I.inv α)))
    simp only [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero, I.zero_add,
      I.inv_mul]
    rw [hF a b, I.flexible_mul_inv hF α (I.inv b)]
  · change I.add (I.mul (I.inv (I.add (I.mul a b) (I.mul z (I.mul I.zero (I.inv α))))) α)
        (I.mul a (I.add (I.mul (I.inv a) I.zero) (I.mul b α))) =
      I.add (I.mul (I.inv a) (I.add (I.mul (I.inv b) α) (I.mul a I.zero)))
        (I.mul (I.add (I.mul b a) (I.mul z (I.mul α (I.inv I.zero)))) α)
    simp only [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero, I.zero_add,
      I.inv_mul]
    have hcor := I.cor_31_1_7 a (I.inv b) α
    simp only [I.inv_inv] at hcor
    rw [I.toNARing.add_comm (I.mul (I.mul (I.inv b) (I.inv a)) α), hcor]

/-- Claim 31.4.3: `((a, α) · (0, β)) · (a, α) = (a, α) · ((0, β) · (a, α))` when `R` is
flexible. -/
lemma cd_flexible_snd (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) {z : R}
    (hz : z ∈ I.realAxis) (a α β : R) :
    (I.cdNARing z).mul ((I.cdNARing z).mul (a, α) (I.zero, β)) (a, α) =
    (I.cdNARing z).mul (a, α) ((I.cdNARing z).mul (I.zero, β) (a, α)) := by
  apply Prod.ext
  · change I.add (I.mul (I.add (I.mul a I.zero) (I.mul z (I.mul β (I.inv α)))) a)
        (I.mul z (I.mul α (I.inv (I.add (I.mul (I.inv a) β) (I.mul I.zero α))))) =
      I.add (I.mul a (I.add (I.mul I.zero a) (I.mul z (I.mul α (I.inv β)))))
        (I.mul z (I.mul (I.add (I.mul (I.inv I.zero) α) (I.mul a β)) (I.inv α)))
    simp only [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero, I.zero_add,
      I.inv_mul, I.inv_inv]
    rw [centre_mul_assoc_left I.toNARing hz.1,
      ← centre_mul_assoc_mid I.toNARing hz.1 a (I.mul α (I.inv β)),
      ← centre_mul_comm I.toNARing hz.1 a,
      centre_mul_assoc_left I.toNARing hz.1,
      ← I.left_distrib, ← I.left_distrib]
    have h5 := I.flexible_five hF a β α
    rw [I.toNARing.add_comm (I.mul a (I.mul α (I.inv β))), h5]
  · change I.add (I.mul (I.inv (I.add (I.mul a I.zero) (I.mul z (I.mul β (I.inv α))))) α)
        (I.mul a (I.add (I.mul (I.inv a) β) (I.mul I.zero α))) =
      I.add (I.mul (I.inv a) (I.add (I.mul (I.inv I.zero) α) (I.mul a β)))
        (I.mul (I.add (I.mul I.zero a) (I.mul z (I.mul α (I.inv β)))) α)
    simp only [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero, I.zero_add,
      I.inv_mul, I.inv_inv, hz.2]
    rw [← centre_mul_comm I.toNARing hz.1 (I.mul α (I.inv β))]
    have hmul : I.mul a (I.mul (I.inv a) β) = I.mul (I.inv a) (I.mul a β) := by
      have h := I.flexible_mul_inv hF a β
      have h2 : I.mul (I.inv a) (I.mul a β) = I.mul a (I.mul (I.inv a) β) := by
        let := I.toNARing.toAddCommGroup
        rw [I.inv_eq_sub_trace a]
        simp only [I.toNARing.sub_mul, I.toNARing.mul_sub]
        rw [← centre_mul_assoc_mid I.toNARing (I.trace_mem_realAxis a).1 a β,
          ← centre_mul_comm I.toNARing (I.trace_mem_realAxis a).1 a,
          centre_mul_assoc_left I.toNARing (I.trace_mem_realAxis a).1 a β]
      exact h2.symm
    rw [hmul, I.toNARing.add_comm]

/-- Theorem 31.4.1 (1): `CD(R, z)` is flexible iff `R` is flexible. -/
theorem cd_isFlexible_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).toNARing.IsFlexible ↔ I.toNARing.IsFlexible := by
  constructor
  · intro hF a b
    have h := congrArg Prod.fst (hF (a, I.zero) (b, I.zero))
    simpa [cd, cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
      I.add_zero] using h
  · intro hF p q
    have hq : q = (I.cdNARing z).add (q.1, I.zero) (I.zero, q.2) :=
      Prod.ext (I.add_zero q.1).symm (I.zero_add q.2).symm
    change (I.cdNARing z).mul ((I.cdNARing z).mul p q) p =
      (I.cdNARing z).mul p ((I.cdNARing z).mul q p)
    rw [hq, (I.cdNARing z).left_distrib, (I.cdNARing z).right_distrib,
      (I.cdNARing z).right_distrib, (I.cdNARing z).left_distrib,
      I.cd_flexible_fst hF p.1 p.2 q.1, I.cd_flexible_snd hF hz p.1 p.2 q.2]

/-! ### Theorem 31.4.1 (2): Alternativity -/

/-- Theorem 31.4.1 (2): `CD(R, z)` is alternative iff `R` is associative. -/
theorem cd_isAlt_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).toNARing.IsAlt ↔ I.toNARing.IsAssoc := by
  constructor
  · intro hA a b α
    have h := congrArg Prod.snd (hA.1 (a, α) (b, I.zero))
    simp only [cd, cdNARing, I.toNARing.zero_mul, I.toNARing.mul_zero,
      I.add_zero, I.zero_add] at h
    have htr : I.add (I.mul (I.inv a) α) (I.mul a α) = I.mul (I.trace a) α := by
      rw [← I.right_distrib, trace, I.toNARing.add_comm]
    rw [htr, ← centre_mul_assoc_mid I.toNARing (I.trace_mem_realAxis a).1 b α,
      ← centre_mul_comm I.toNARing (I.trace_mem_realAxis a).1 b,
      centre_mul_assoc_left I.toNARing (I.trace_mem_realAxis a).1 b α,
      trace, I.right_distrib, I.toNARing.add_comm (I.mul a (I.mul b α))] at h
    exact (I.toNARing.add_left_cancel h).symm
  · intro hAss
    have hLA : IsLeftAltOp (I.cd z hz).mul := by
      intro p q
      let := I.toNARing.toAddCommGroup
      have htr : I.add (I.mul (I.inv p.1) p.2) (I.mul p.1 p.2) = I.mul (I.trace p.1) p.2 := by
        rw [← I.right_distrib, trace, I.toNARing.add_comm]
      apply Prod.ext
      · change I.add (I.mul (I.add (I.mul p.1 p.1) (I.mul z (I.mul p.2 (I.inv p.2)))) q.1)
            (I.mul z (I.mul q.2 (I.inv (I.add (I.mul (I.inv p.1) p.2) (I.mul p.1 p.2))))) =
          I.add (I.mul p.1 (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))))
            (I.mul z (I.mul (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)) (I.inv p.2)))
        rw [htr, I.right_distrib, I.left_distrib, I.right_distrib, I.left_distrib,
          I.inv_mul, I.inv_trace, hAss p.1 p.1 q.1]
        have h1 : I.mul (I.mul z (I.mul p.2 (I.inv p.2))) q.1 =
            I.mul z (I.mul (I.mul q.1 p.2) (I.inv p.2)) := by
          rw [hAss z (I.mul p.2 (I.inv p.2)) q.1, hAss q.1 p.2 (I.inv p.2),
            centre_mul_comm I.toNARing (I.norm_mem_centre p.2) q.1]
        have h2 : I.mul z (I.mul q.2 (I.mul (I.inv p.2) (I.trace p.1))) =
            I.add (I.mul p.1 (I.mul z (I.mul q.2 (I.inv p.2))))
              (I.mul z (I.mul (I.mul (I.inv p.1) q.2) (I.inv p.2))) := by
          rw [← hAss q.2 (I.inv p.2) (I.trace p.1),
            ← centre_mul_comm I.toNARing (I.trace_mem_realAxis p.1).1 (I.mul q.2 (I.inv p.2)),
            trace, I.right_distrib, I.left_distrib,
            ← centre_mul_assoc_mid I.toNARing hz.1 p.1 (I.mul q.2 (I.inv p.2)),
            ← centre_mul_comm I.toNARing hz.1 p.1,
            centre_mul_assoc_left I.toNARing hz.1, hAss (I.inv p.1) q.2 (I.inv p.2)]
        rw [h1, h2]
        change (I.mul p.1 (I.mul p.1 q.1) + I.mul z (I.mul (I.mul q.1 p.2) (I.inv p.2))) +
            (I.mul p.1 (I.mul z (I.mul q.2 (I.inv p.2))) +
              I.mul z (I.mul (I.mul (I.inv p.1) q.2) (I.inv p.2))) =
          (I.mul p.1 (I.mul p.1 q.1) + I.mul p.1 (I.mul z (I.mul q.2 (I.inv p.2)))) +
            (I.mul z (I.mul (I.mul (I.inv p.1) q.2) (I.inv p.2)) +
              I.mul z (I.mul (I.mul q.1 p.2) (I.inv p.2)))
        abel
      · change I.add (I.mul (I.inv (I.add (I.mul p.1 p.1) (I.mul z (I.mul p.2 (I.inv p.2))))) q.2)
            (I.mul q.1 (I.add (I.mul (I.inv p.1) p.2) (I.mul p.1 p.2))) =
          I.add (I.mul (I.inv p.1) (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)))
            (I.mul (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))) p.2)
        rw [htr, I.inv_add, I.inv_mul, I.inv_mul, I.inv_mul, I.inv_inv, hz.2,
          I.right_distrib, I.left_distrib, I.right_distrib, hAss (I.inv p.1) (I.inv p.1) q.2]
        have h1 : I.mul (I.mul (I.mul p.2 (I.inv p.2)) z) q.2 =
            I.mul (I.mul z (I.mul q.2 (I.inv p.2))) p.2 := by
          rw [centre_mul_comm I.toNARing (I.norm_mem_centre p.2) z,
            hAss z (I.mul p.2 (I.inv p.2)) q.2,
            centre_mul_comm I.toNARing (I.norm_mem_centre p.2) q.2,
            hAss z (I.mul q.2 (I.inv p.2)) p.2, hAss q.2 (I.inv p.2) p.2]
          have hni : I.mul (I.inv p.2) p.2 = I.mul p.2 (I.inv p.2) := by
            simpa only [norm, I.inv_inv] using I.norm_inv p.2
          rw [hni]
        have h2 : I.mul q.1 (I.mul (I.trace p.1) p.2) =
            I.add (I.mul (I.inv p.1) (I.mul q.1 p.2)) (I.mul (I.mul p.1 q.1) p.2) := by
          rw [← hAss q.1 (I.trace p.1) p.2,
            ← centre_mul_comm I.toNARing (I.trace_mem_realAxis p.1).1 q.1,
            trace, I.right_distrib, I.right_distrib, hAss (I.inv p.1) q.1 p.2,
            I.toNARing.add_comm]
        rw [h1, h2]
        change (I.mul (I.inv p.1) (I.mul (I.inv p.1) q.2) +
              I.mul (I.mul z (I.mul q.2 (I.inv p.2))) p.2) +
            (I.mul (I.inv p.1) (I.mul q.1 p.2) + I.mul (I.mul p.1 q.1) p.2) =
          (I.mul (I.inv p.1) (I.mul (I.inv p.1) q.2) + I.mul (I.inv p.1) (I.mul q.1 p.2)) +
            (I.mul (I.mul p.1 q.1) p.2 + I.mul (I.mul z (I.mul q.2 (I.inv p.2))) p.2)
        abel
    refine ⟨hLA, fun p q => ?_⟩
    have h := congrArg (I.cd z hz).inv (hLA ((I.cd z hz).inv q) ((I.cd z hz).inv p))
    simp only [(I.cd z hz).inv_mul, (I.cd z hz).inv_inv] at h
    exact h

/-! ### Theorem 31.4.1 (3): Associativity -/

/-- Theorem 31.4.1 (3): `CD(R, z)` is associative iff `R` is associative and commutative. -/
theorem cd_isAssoc_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).toNARing.IsAssoc ↔ I.toNARing.IsAssoc ∧ I.toNARing.IsComm := by
  constructor
  · intro hAss
    have hRAss : I.toNARing.IsAssoc := (I.cd_isAlt_iff hz).mp hAss.isAltOp
    refine ⟨hRAss, fun b c => ?_⟩
    have h := congrArg Prod.snd (hAss (I.zero, I.one) (b, I.zero) (c, I.zero))
    simp only [cd, cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
      I.add_zero, I.zero_add, I.mul_one] at h
    exact h.symm
  · rintro ⟨hAss, hComm⟩ p q r
    let := I.toNARing.toAddCommGroup
    apply Prod.ext
    · change I.add (I.mul (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))) r.1)
          (I.mul z (I.mul r.2 (I.inv (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2))))) =
        I.add (I.mul p.1 (I.add (I.mul q.1 r.1) (I.mul z (I.mul r.2 (I.inv q.2)))))
          (I.mul z (I.mul (I.add (I.mul (I.inv q.1) r.2) (I.mul r.1 q.2)) (I.inv p.2)))
      simp only [I.inv_add, I.inv_mul, I.inv_inv, I.left_distrib, I.right_distrib]
      have e1 : I.mul (I.mul p.1 q.1) r.1 = I.mul p.1 (I.mul q.1 r.1) := hAss p.1 q.1 r.1
      have e2 : I.mul (I.mul z (I.mul q.2 (I.inv p.2))) r.1 =
          I.mul z (I.mul (I.mul r.1 q.2) (I.inv p.2)) := by
        rw [hAss z, hAss q.2 (I.inv p.2) r.1, hComm (I.inv p.2) r.1,
          ← hAss q.2 r.1 (I.inv p.2), hComm q.2 r.1]
      have e3 : I.mul z (I.mul r.2 (I.mul (I.inv q.2) p.1)) =
          I.mul p.1 (I.mul z (I.mul r.2 (I.inv q.2))) := by
        rw [hComm p.1 (I.mul z (I.mul r.2 (I.inv q.2))), hAss z, hAss r.2 (I.inv q.2) p.1]
      have e4 : I.mul z (I.mul r.2 (I.mul (I.inv p.2) (I.inv q.1))) =
          I.mul z (I.mul (I.mul (I.inv q.1) r.2) (I.inv p.2)) := by
        rw [hComm (I.inv p.2) (I.inv q.1), ← hAss r.2 (I.inv q.1) (I.inv p.2),
          hComm r.2 (I.inv q.1)]
      rw [e1, e2, e3, e4]
      change (I.mul p.1 (I.mul q.1 r.1) + I.mul z (I.mul (I.mul r.1 q.2) (I.inv p.2))) +
          (I.mul p.1 (I.mul z (I.mul r.2 (I.inv q.2))) +
            I.mul z (I.mul (I.mul (I.inv q.1) r.2) (I.inv p.2))) =
        (I.mul p.1 (I.mul q.1 r.1) + I.mul p.1 (I.mul z (I.mul r.2 (I.inv q.2)))) +
          (I.mul z (I.mul (I.mul (I.inv q.1) r.2) (I.inv p.2)) +
            I.mul z (I.mul (I.mul r.1 q.2) (I.inv p.2)))
      abel
    · change I.add (I.mul (I.inv (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2))))) r.2)
          (I.mul r.1 (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2))) =
        I.add (I.mul (I.inv p.1) (I.add (I.mul (I.inv q.1) r.2) (I.mul r.1 q.2)))
          (I.mul (I.add (I.mul q.1 r.1) (I.mul z (I.mul r.2 (I.inv q.2)))) p.2)
      simp only [I.inv_add, I.inv_mul, I.inv_inv, hz.2, I.left_distrib, I.right_distrib]
      have e1 : I.mul (I.mul (I.inv q.1) (I.inv p.1)) r.2 =
          I.mul (I.inv p.1) (I.mul (I.inv q.1) r.2) := by
        rw [hComm (I.inv q.1) (I.inv p.1), hAss]
      have e2 : I.mul (I.mul (I.mul p.2 (I.inv q.2)) z) r.2 =
          I.mul (I.mul z (I.mul r.2 (I.inv q.2))) p.2 := by
        rw [hAss (I.mul p.2 (I.inv q.2)) z r.2, hComm z r.2, ← hAss (I.mul p.2 (I.inv q.2)) r.2 z,
          hComm _ z, hAss p.2 (I.inv q.2) r.2,
          hComm p.2 (I.mul (I.inv q.2) r.2), hComm (I.inv q.2) r.2, ← hAss z]
      have e3 : I.mul r.1 (I.mul (I.inv p.1) q.2) = I.mul (I.inv p.1) (I.mul r.1 q.2) := by
        rw [← hAss, hComm r.1 (I.inv p.1), hAss]
      have e4 : I.mul r.1 (I.mul q.1 p.2) = I.mul (I.mul q.1 r.1) p.2 := by
        rw [← hAss, hComm r.1 q.1]
      rw [e1, e2, e3, e4]
      change (I.mul (I.inv p.1) (I.mul (I.inv q.1) r.2) +
            I.mul (I.mul z (I.mul r.2 (I.inv q.2))) p.2) +
          (I.mul (I.inv p.1) (I.mul r.1 q.2) + I.mul (I.mul q.1 r.1) p.2) =
        (I.mul (I.inv p.1) (I.mul (I.inv q.1) r.2) + I.mul (I.inv p.1) (I.mul r.1 q.2)) +
          (I.mul (I.mul q.1 r.1) p.2 + I.mul (I.mul z (I.mul r.2 (I.inv q.2))) p.2)
      abel

/-! ### Theorem 31.4.1 (4): Commutativity -/

/-- Theorem 31.4.1 (4): `CD(R, z)` is commutative iff the involution on `R` is trivial. -/
theorem cd_isComm_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).toNARing.IsComm ↔ I.HasTrivialInv := by
  constructor
  · intro hC a
    have h := congrArg Prod.snd (hC (a, I.zero) (I.zero, I.one))
    simpa [cd, cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
      I.add_zero, I.zero_add, I.mul_one, I.one_mul] using h
  · intro hTriv p q
    have hC : I.toNARing.IsComm := by
      intro x y
      calc I.mul x y = I.inv (I.mul x y) := (hTriv _).symm
        _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
        _ = I.mul y x := by rw [hTriv, hTriv]
    apply Prod.ext
    · change I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2))) =
        I.add (I.mul q.1 p.1) (I.mul z (I.mul p.2 (I.inv q.2)))
      rw [hTriv, hTriv, hC p.1 q.1, hC q.2 p.2]
    · change I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2) =
        I.add (I.mul (I.inv q.1) p.2) (I.mul p.1 q.2)
      rw [hTriv, hTriv, I.toNARing.add_comm]

/-! ### Theorem 31.4.1 (5): Anisotropy -/

/-- Theorem 31.4.1 (5): `CD(R, z)` is anisotropic iff `R` is anisotropic and `z ∉ n_÷[R]`. -/
theorem cd_isAnisotropic_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).IsAnisotropic ↔ I.IsAnisotropic ∧ z ∉ I.normDivImage := by
  constructor
  · intro hA
    refine ⟨fun x hx hnx => ?_, fun hzdiv => ?_⟩
    · have hne : (x, I.zero) ≠ (I.cd z hz).zero := fun h => hx (congrArg Prod.fst h)
      apply hA (x, I.zero) hne
      rw [I.cd_norm hz]
      exact Prod.ext (by simp [hnx, I.norm_zero, I.toNARing.mul_zero,
        I.toNARing.sub_eq_zero, cd, cdNARing]) rfl
    · rcases hzdiv with ⟨_, ⟨y, rfl⟩, hny, ⟨x, hxy⟩⟩
      have hy : y ≠ I.zero := fun h => hny (by rw [h, I.norm_zero])
      have hne : (x, y) ≠ (I.cd z hz).zero := fun h => hy (congrArg Prod.snd h)
      apply hA (x, y) hne
      rw [I.cd_norm hz]
      exact Prod.ext (I.toNARing.sub_eq_zero.mpr
        (by rw [centre_mul_comm I.toNARing hz.1 (I.norm y), hxy])) rfl
  · rintro ⟨hA, hzdiv⟩ ⟨x, y⟩ hxy hnorm
    rw [I.cd_norm hz] at hnorm
    have hfst : I.norm x = I.mul z (I.norm y) :=
      I.toNARing.sub_eq_zero.mp (congrArg Prod.fst hnorm)
    by_cases hy : y = I.zero
    · have hx : x ≠ I.zero := fun h => hxy (Prod.ext h hy)
      rw [hy, I.norm_zero, I.toNARing.mul_zero] at hfst
      exact hA x hx hfst
    · apply hzdiv
      refine ⟨I.norm y, ⟨y, rfl⟩, hA y hy, ⟨x, ?_⟩⟩
      rw [centre_mul_comm I.toNARing (I.norm_mem_realAxis y).1 z, hfst]

/-! ### Theorem 31.4.1 (6): Involutive algebra -/

/-- Helper: `c · y ∈ S(R)` for any `c ∈ ℝ(R)` and `y ∈ S(R)`. -/
lemma realAxis_mul_mem_cdRealSecond (I : InvolutiveRing R) {z c y : R}
    (hc : c ∈ I.realAxis) (hy : y ∈ I.cdRealSecond z) :
    I.mul c y ∈ I.cdRealSecond z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← I.left_distrib, hy.1, I.toNARing.mul_zero]
  · intro a
    rw [← centre_mul_assoc_mid I.toNARing hc.1, ← centre_mul_comm I.toNARing hc.1 (I.inv a),
      centre_mul_assoc_left I.toNARing hc.1, hy.2.1 a,
      ← centre_mul_assoc_left I.toNARing hc.1, centre_mul_comm I.toNARing hc.1 a,
      centre_mul_assoc_mid I.toNARing hc.1]
  · intro a b
    rw [← centre_mul_assoc_mid I.toNARing hc.1 b y, ← centre_mul_comm I.toNARing hc.1 b,
      centre_mul_assoc_left I.toNARing hc.1,
      ← centre_mul_assoc_mid I.toNARing hc.1 a (I.mul b y),
      ← centre_mul_comm I.toNARing hc.1 a, centre_mul_assoc_left I.toNARing hc.1,
      hy.2.2.1 a b,
      ← centre_mul_assoc_left I.toNARing hc.1 (I.mul a b) y,
      centre_mul_comm I.toNARing hc.1 (I.mul a b),
      centre_mul_assoc_mid I.toNARing hc.1]
  · intro a
    rw [← centre_mul_assoc_mid I.toNARing hc.1 a y, ← centre_mul_comm I.toNARing hc.1 a,
      centre_mul_assoc_left I.toNARing hc.1,
      ← centre_mul_assoc_mid I.toNARing hc.1 z (I.mul a y),
      ← centre_mul_comm I.toNARing hc.1 z, centre_mul_assoc_left I.toNARing hc.1,
      hy.2.2.2 a, I.inv_mul, hc.2,
      ← centre_mul_assoc_left I.toNARing hc.1 z (I.mul (I.inv y) a),
      centre_mul_comm I.toNARing hc.1 z, centre_mul_assoc_mid I.toNARing hc.1,
      ← centre_mul_assoc_left I.toNARing hc.1 (I.inv y) a,
      centre_mul_comm I.toNARing hc.1 (I.inv y)]

/-- Helper: in an involutive algebra, no nonzero element of `ℝ(R)` is a zero divisor. -/
lemma realAxis_not_isZeroDivisor (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    {c : R} (hc : c ∈ I.realAxis) (hc0 : c ≠ I.zero) :
    ¬ I.toNARing.IsZeroDivisor c := by
  have hcR : (⟨c, hc⟩ : I.realAxis) ≠
      (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
    fun h => hc0 (congrArg Subtype.val h)
  obtain ⟨u, hu, _⟩ := (hAlg ⟨c, hc⟩ hcR
    (I.toNARing.subringNARing I.realAxis_isSubring).one).1
  have hcu : I.mul c u.1 = I.one := congrArg Subtype.val hu
  have huc : I.mul u.1 c = I.one := by rw [centre_mul_comm I.toNARing u.2.1 c, hcu]
  rintro ⟨a, ha0, ha | ha⟩
  · apply ha0
    calc a = I.mul a I.one := (I.mul_one a).symm
      _ = I.mul a (I.mul c u.1) := by rw [hcu]
      _ = I.mul (I.mul a c) u.1 := (centre_mul_assoc_mid I.toNARing hc.1 a u.1).symm
      _ = I.zero := by rw [ha, I.toNARing.zero_mul]
  · apply ha0
    calc a = I.mul I.one a := (I.one_mul a).symm
      _ = I.mul (I.mul u.1 c) a := by rw [huc]
      _ = I.mul u.1 (I.mul c a) := centre_mul_assoc_left I.toNARing u.2.1 c a
      _ = I.zero := by rw [ha, I.toNARing.mul_zero]

/-- Theorem 31.4.1 (6) (Claims 31.4.4 & 31.4.5): `CD(R, z)` is an involutive algebra iff `R`
is an involutive algebra and `0, 1 ∉ {z · n(y) : 0 ≠ y ∈ S(R)}`. -/
theorem cd_isInvolutiveAlgebra_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).IsInvolutiveAlgebra ↔
    I.IsInvolutiveAlgebra ∧
      (∀ y ∈ I.cdRealSecond z, y ≠ I.zero →
        I.mul z (I.norm y) ≠ I.zero ∧ I.mul z (I.norm y) ≠ I.one) := by
  let S' := (I.cd z hz).toNARing.subringNARing (I.cd z hz).realAxis_isSubring
  constructor
  · intro hAlg'
    have hNZD' := hAlg'.hasNoZeroDivisors
    have hAlg : I.IsInvolutiveAlgebra := by
      let S := I.toNARing.subringNARing I.realAxis_isSubring
      intro a ha b
      have ha0 : a.1 ≠ I.zero := fun h => ha (Subtype.ext h)
      have ha' : (⟨(a.1, I.zero), I.realAxis_fst_mem_cd_centre a.2,
          Prod.ext a.2.2 (I.toNARing.neg_unique (I.add_zero I.zero)).symm⟩ :
          (I.cd z hz).realAxis) ≠ S'.zero :=
        fun h => ha0 (congrArg (fun p : (I.cd z hz).realAxis => p.1.1) h)
      obtain ⟨u, hu, _⟩ := (hAlg' _ ha' S'.one).1
      have h1 : I.mul a.1 u.1.1 = I.one := by
        have h : I.add (I.mul a.1 u.1.1) (I.mul z (I.mul u.1.2 (I.inv I.zero))) = I.one :=
          congrArg (fun p : (I.cd z hz).realAxis => p.1.1) hu
        simpa [I.inv_zero, I.toNARing.mul_zero, I.add_zero] using h
      have hu1 : u.1.1 ∈ I.realAxis := ((I.cd_realAxis_subset hz) u.2).1
      let uR : I.realAxis := ⟨u.1.1, hu1⟩
      have hau : S.mul a uR = S.one := Subtype.ext h1
      have hua : S.mul uR a = S.one := by rw [I.realAxis_isComm]; exact hau
      refine ⟨⟨S.mul uR b, ?_, ?_⟩, ⟨S.mul b uR, ?_, ?_⟩⟩
      · change S.mul a (S.mul uR b) = b
        rw [← I.realAxis_isAssoc, hau, S.one_mul]
      · intro x hx
        calc x = S.mul S.one x := (S.one_mul x).symm
          _ = S.mul (S.mul uR a) x := by rw [hua]
          _ = S.mul uR (S.mul a x) := I.realAxis_isAssoc uR a x
          _ = S.mul uR b := by rw [hx]
      · change S.mul (S.mul b uR) a = b
        rw [I.realAxis_isAssoc, hua, S.mul_one]
      · intro x hx
        calc x = S.mul x S.one := (S.mul_one x).symm
          _ = S.mul x (S.mul a uR) := by rw [hau]
          _ = S.mul (S.mul x a) uR := (I.realAxis_isAssoc x a uR).symm
          _ = S.mul b uR := by rw [hx]
    refine ⟨hAlg, fun y hy hy0 => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
    · have h0y : (I.zero, y) ∈ (I.cd z hz).realAxis :=
        I.subset_cd_realAxis hz ⟨I.realAxis_isSubring.1, hy⟩
      have hne : (⟨(I.zero, y), h0y⟩ : (I.cd z hz).realAxis) ≠ S'.zero :=
        fun h => hy0 (congrArg (fun p : (I.cd z hz).realAxis => p.1.2) h)
      have hsq : S'.mul ⟨(I.zero, y), h0y⟩ ⟨(I.zero, y), h0y⟩ = S'.zero := by
        apply Subtype.ext
        apply Prod.ext
        · change I.add (I.mul I.zero I.zero) (I.mul z (I.mul y (I.inv y))) = I.zero
          rw [I.toNARing.zero_mul, I.zero_add]; exact h0
        · change I.add (I.mul (I.inv I.zero) y) (I.mul I.zero y) = I.zero
          simp [I.inv_zero, I.toNARing.zero_mul, I.add_zero]
      rcases (S'.hasNoZeroDivisors_iff.mp hNZD') _ _ hsq with h | h <;> exact hne h
    · have h1y : (I.one, y) ∈ (I.cd z hz).realAxis :=
        I.subset_cd_realAxis hz ⟨I.realAxis_isSubring.2.1, hy⟩
      have hne : (⟨(I.one, y), h1y⟩ : (I.cd z hz).realAxis) ≠ S'.zero :=
        fun h => hy0 (congrArg (fun p : (I.cd z hz).realAxis => p.1.2) h)
      have hsq : S'.mul ⟨(I.one, y), h1y⟩ ⟨(I.one, y), h1y⟩ = S'.zero := by
        apply Subtype.ext
        have hneg_y : I.toNARing.neg y = y := (I.toNARing.neg_unique hy.1).symm
        have hinv : (I.cd z hz).inv (I.one, y) = (I.one, y) := Prod.ext I.inv_one hneg_y
        have hnm : (I.cd z hz).mul (I.one, y) (I.one, y) = (I.cd z hz).norm (I.one, y) := by
          simp only [norm, hinv]
        change (I.cd z hz).mul (I.one, y) (I.one, y) = (I.zero, I.zero)
        rw [hnm, I.cd_norm hz, I.norm_one, h1]
        exact Prod.ext (I.toNARing.sub_eq_zero.mpr rfl) rfl
      rcases (S'.hasNoZeroDivisors_iff.mp hNZD') _ _ hsq with h | h <;> exact hne h
  · rintro ⟨hAlg, h01⟩
    have hinv_exists : ∀ p : (I.cd z hz).realAxis, p ≠ S'.zero →
        ∃ q : (I.cd z hz).realAxis, S'.mul p q = S'.one := by
      rintro ⟨⟨x, y⟩, hxy⟩ hne
      have hxyS := (I.cd_realAxis_subset hz) hxy
      have hxR : x ∈ I.realAxis := hxyS.1
      have hyS : y ∈ I.cdRealSecond z := hxyS.2
      by_cases hx0 : x = I.zero
      · have hy0 : y ≠ I.zero := fun h => hne (Subtype.ext (Prod.ext hx0 h))
        have hc0 : I.mul z (I.norm y) ≠ I.zero := (h01 y hyS hy0).1
        have hz0 : z ≠ I.zero := fun h => hc0 (by rw [h, I.toNARing.zero_mul])
        have hz_nzd : ¬ I.toNARing.IsZeroDivisor z := I.realAxis_not_isZeroDivisor hAlg hz hz0
        have hyR : y ∈ I.realAxis := I.cdRealSecond_subset_realAxis hz_nzd hyS
        have hcR : I.mul z (I.norm y) ∈ I.realAxis :=
          I.realAxis_isSubring.2.2.2.2 _ hz _ (I.norm_mem_realAxis y)
        have hcR_ne : (⟨I.mul z (I.norm y), hcR⟩ : I.realAxis) ≠
            (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
          fun h => hc0 (congrArg Subtype.val h)
        obtain ⟨cinv, hcinv, _⟩ := (hAlg ⟨_, hcR⟩ hcR_ne
          (I.toNARing.subringNARing I.realAxis_isSubring).one).2
        have hcinv_eq : I.mul cinv.1 (I.mul z (I.norm y)) = I.one := congrArg Subtype.val hcinv
        have hq_mem : (I.zero, I.mul cinv.1 y) ∈ (I.cd z hz).realAxis :=
          I.subset_cd_realAxis hz ⟨I.realAxis_isSubring.1,
            I.realAxis_mul_mem_cdRealSecond cinv.2 hyS⟩
        refine ⟨⟨(I.zero, I.mul cinv.1 y), hq_mem⟩, Subtype.ext ?_⟩
        apply Prod.ext
        · change I.add (I.mul x I.zero) (I.mul z (I.mul (I.mul cinv.1 y) (I.inv y))) = I.one
          rw [I.toNARing.mul_zero, I.zero_add,
            centre_mul_assoc_left I.toNARing cinv.2.1 y (I.inv y),
            ← centre_mul_assoc_mid I.toNARing cinv.2.1 z (I.mul y (I.inv y)),
            ← centre_mul_comm I.toNARing cinv.2.1 z,
            centre_mul_assoc_left I.toNARing cinv.2.1 z (I.mul y (I.inv y))]
          exact hcinv_eq
        · change I.add (I.mul (I.inv x) (I.mul cinv.1 y)) (I.mul I.zero y) = I.zero
          simp [hx0, I.inv_zero, I.toNARing.zero_mul, I.add_zero]
      · have hxR_ne : (⟨x, hxR⟩ : I.realAxis) ≠
            (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
          fun h => hx0 (congrArg Subtype.val h)
        obtain ⟨xinv, hxinv, _⟩ := (hAlg ⟨x, hxR⟩ hxR_ne
          (I.toNARing.subringNARing I.realAxis_isSubring).one).2
        have hxinv_eq : I.mul xinv.1 x = I.one := congrArg Subtype.val hxinv
        have hxxinv : I.mul x xinv.1 = I.one := by
          rw [centre_mul_comm I.toNARing hxR.1 xinv.1, hxinv_eq]
        have hc_ne : I.toNARing.sub (I.norm x) (I.mul z (I.norm y)) ≠ I.zero := by
          intro h0
          have hnx : I.norm x = I.mul z (I.norm y) := I.toNARing.sub_eq_zero.mp h0
          by_cases hy0 : y = I.zero
          · rw [hy0, I.norm_zero, I.toNARing.mul_zero, norm, hxR.2] at hnx
            have h1 : I.mul xinv.1 (I.mul x x) = I.zero := by rw [hnx, I.toNARing.mul_zero]
            rw [← centre_mul_assoc_left I.toNARing xinv.2.1 x x, hxinv_eq, I.one_mul] at h1
            exact hx0 h1
          · have hxy_S : I.mul xinv.1 y ∈ I.cdRealSecond z :=
              I.realAxis_mul_mem_cdRealSecond xinv.2 hyS
            have hxy_ne : I.mul xinv.1 y ≠ I.zero := by
              intro h
              have h1 : I.mul x (I.mul xinv.1 y) = I.zero := by rw [h, I.toNARing.mul_zero]
              rw [← centre_mul_assoc_left I.toNARing hxR.1 xinv.1 y, hxxinv, I.one_mul] at h1
              exact hy0 h1
            apply (h01 _ hxy_S hxy_ne).2
            have hnxy : I.norm (I.mul xinv.1 y) = I.mul (I.mul xinv.1 xinv.1) (I.norm y) := by
              simp only [norm, I.inv_mul, xinv.2.2]
              rw [centre_mul_assoc_left I.toNARing xinv.2.1 y,
                ← centre_mul_assoc_right I.toNARing xinv.2.1 y (I.inv y),
                ← centre_mul_comm I.toNARing xinv.2.1 (I.mul y (I.inv y)),
                ← centre_mul_assoc_left I.toNARing xinv.2.1 xinv.1]
            rw [hnxy, ← centre_mul_assoc_mid I.toNARing
                (I.realAxis_isSubring.2.2.2.2 _ xinv.2 _ xinv.2).1 z (I.norm y),
              ← centre_mul_comm I.toNARing
                (I.realAxis_isSubring.2.2.2.2 _ xinv.2 _ xinv.2).1 z,
              centre_mul_assoc_left I.toNARing
                (I.realAxis_isSubring.2.2.2.2 _ xinv.2 _ xinv.2).1 z (I.norm y),
              ← hnx, norm, hxR.2,
              centre_mul_assoc_left I.toNARing xinv.2.1 xinv.1 (I.mul x x),
              ← centre_mul_assoc_left I.toNARing xinv.2.1 x x, hxinv_eq, I.one_mul, hxinv_eq]
        have hcR : I.toNARing.sub (I.norm x) (I.mul z (I.norm y)) ∈ I.realAxis :=
          I.realAxis_isSubring.2.2.2.1 _ (I.norm_mem_realAxis x) _
            (I.realAxis_isSubring.2.2.1 _
              (I.realAxis_isSubring.2.2.2.2 _ hz _ (I.norm_mem_realAxis y)))
        have hcR_ne : (⟨_, hcR⟩ : I.realAxis) ≠
            (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
          fun h => hc_ne (congrArg Subtype.val h)
        obtain ⟨cinv, hcinv, _⟩ := (hAlg ⟨_, hcR⟩ hcR_ne
          (I.toNARing.subringNARing I.realAxis_isSubring).one).2
        have hcinv_eq : I.mul cinv.1 (I.toNARing.sub (I.norm x) (I.mul z (I.norm y))) = I.one :=
          congrArg Subtype.val hcinv
        have hq_mem : (I.mul cinv.1 x, I.mul cinv.1 y) ∈ (I.cd z hz).realAxis :=
          I.subset_cd_realAxis hz ⟨I.realAxis_isSubring.2.2.2.2 _ cinv.2 _ hxR,
            I.realAxis_mul_mem_cdRealSecond cinv.2 hyS⟩
        refine ⟨⟨(I.mul cinv.1 x, I.mul cinv.1 y), hq_mem⟩, Subtype.ext ?_⟩
        have hneg_y : I.toNARing.neg y = y := (I.toNARing.neg_unique hyS.1).symm
        apply Prod.ext
        · change I.add (I.mul x (I.mul cinv.1 x))
              (I.mul z (I.mul (I.mul cinv.1 y) (I.inv y))) = I.one
          have h1 : I.mul x (I.mul cinv.1 x) = I.mul cinv.1 (I.norm x) := by
            rw [← centre_mul_assoc_mid I.toNARing cinv.2.1 x x,
              ← centre_mul_comm I.toNARing cinv.2.1 x,
              centre_mul_assoc_left I.toNARing cinv.2.1 x x, norm, hxR.2]
          have h2 : I.mul z (I.mul (I.mul cinv.1 y) (I.inv y)) =
              I.mul cinv.1 (I.toNARing.neg (I.mul z (I.norm y))) := by
            rw [centre_mul_assoc_left I.toNARing cinv.2.1 y (I.inv y),
              ← centre_mul_assoc_mid I.toNARing cinv.2.1 z (I.mul y (I.inv y)),
              ← centre_mul_comm I.toNARing cinv.2.1 z,
              centre_mul_assoc_left I.toNARing cinv.2.1 z (I.mul y (I.inv y))]
            have hny_neg : I.toNARing.neg (I.norm y) = I.norm y := by
              rw [norm, ← I.toNARing.neg_mul, hneg_y]
            rw [← I.toNARing.mul_neg, hny_neg]
            rfl
          rw [h1, h2, ← I.left_distrib]
          exact hcinv_eq
        · change I.add (I.mul (I.inv x) (I.mul cinv.1 y))
              (I.mul (I.mul cinv.1 x) y) = I.zero
          rw [hxR.2, ← centre_mul_assoc_mid I.toNARing cinv.2.1 x y,
            ← centre_mul_comm I.toNARing cinv.2.1 x,
            centre_mul_assoc_left I.toNARing cinv.2.1 x y,
            ← I.left_distrib, ← I.left_distrib, hyS.1,
            I.toNARing.mul_zero, I.toNARing.mul_zero]
    intro a ha b
    obtain ⟨ainv, haainv⟩ := hinv_exists a ha
    have hainva : S'.mul ainv a = S'.one := by
      rw [(I.cd z hz).realAxis_isComm]; exact haainv
    refine ⟨⟨S'.mul ainv b, ?_, ?_⟩, ⟨S'.mul b ainv, ?_, ?_⟩⟩
    · change S'.mul a (S'.mul ainv b) = b
      rw [← (I.cd z hz).realAxis_isAssoc, haainv, S'.one_mul]
    · intro w hw
      calc w = S'.mul S'.one w := (S'.one_mul w).symm
        _ = S'.mul (S'.mul ainv a) w := by rw [hainva]
        _ = S'.mul ainv (S'.mul a w) := (I.cd z hz).realAxis_isAssoc ainv a w
        _ = S'.mul ainv b := by rw [hw]
    · change S'.mul (S'.mul b ainv) a = b
      rw [(I.cd z hz).realAxis_isAssoc, hainva, S'.mul_one]
    · intro w hw
      calc w = S'.mul w S'.one := (S'.mul_one w).symm
        _ = S'.mul w (S'.mul a ainv) := by rw [haainv]
        _ = S'.mul (S'.mul w a) ainv := ((I.cd z hz).realAxis_isAssoc w a ainv).symm
        _ = S'.mul b ainv := by rw [hw]

/-- Claim 31.4.6: If `R` is an involutive algebra and `z ∉ n[ℝ(R)]`, then `CD(R, z)` is an
involutive algebra. -/
lemma cd_isInvolutiveAlgebra_of_not_mem_realAxis_norm (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) {z : R} (hz : z ∈ I.realAxis)
    (hzR : ¬ ∃ x ∈ I.realAxis, I.norm x = z) :
    (I.cd z hz).IsInvolutiveAlgebra := by
  rw [I.cd_isInvolutiveAlgebra_iff hz]
  refine ⟨hAlg, fun y hy hy0 => ?_⟩
  have hz0 : z ≠ I.zero := fun h => hzR ⟨I.zero, I.realAxis_isSubring.1, by rw [I.norm_zero, h]⟩
  have hz_nzd : ¬ I.toNARing.IsZeroDivisor z := I.realAxis_not_isZeroDivisor hAlg hz hz0
  have hyR : y ∈ I.realAxis := I.cdRealSecond_subset_realAxis hz_nzd hy
  have hy_nzd : ¬ I.toNARing.IsZeroDivisor y := I.realAxis_not_isZeroDivisor hAlg hyR hy0
  have hny0 : I.norm y ≠ I.zero := by
    intro h
    rw [norm, hyR.2] at h
    exact hy_nzd ⟨y, hy0, Or.inl h⟩
  refine ⟨fun h0 => hz_nzd ⟨I.norm y, hny0, Or.inr h0⟩, fun h1 => ?_⟩
  have hyR_ne : (⟨y, hyR⟩ : I.realAxis) ≠
      (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
    fun h => hy0 (congrArg Subtype.val h)
  obtain ⟨yinv, hyinv, _⟩ := (hAlg ⟨y, hyR⟩ hyR_ne
    (I.toNARing.subringNARing I.realAxis_isSubring).one).2
  have hyinv_eq : I.mul yinv.1 y = I.one := congrArg Subtype.val hyinv
  apply hzR
  refine ⟨yinv.1, yinv.2, ?_⟩
  calc I.norm yinv.1 = I.mul (I.mul yinv.1 yinv.1) I.one := by
        rw [I.mul_one, norm, yinv.2.2]
    _ = I.mul (I.mul yinv.1 yinv.1) (I.mul z (I.mul y y)) := by
        rw [← h1, norm, hyR.2]
    _ = I.mul z (I.mul (I.mul yinv.1 yinv.1) (I.mul y y)) := by
        rw [← centre_mul_assoc_mid I.toNARing hz.1, ← centre_mul_comm I.toNARing hz.1,
          centre_mul_assoc_left I.toNARing hz.1]
    _ = I.mul z (I.mul yinv.1 (I.mul (I.mul yinv.1 y) y)) := by
        rw [centre_mul_assoc_left I.toNARing yinv.2.1,
          ← centre_mul_assoc_left I.toNARing yinv.2.1 y y]
    _ = z := by rw [hyinv_eq, I.one_mul, hyinv_eq, I.mul_one]

/-! ### Theorem 31.4.1 (7): Invertibility and ℤ-associativity -/

/-- Theorem 31.4.1 (7): If `R` is an anisotropic involutive algebra and `z ∉ n_÷[R]`, then
`CD(R, z)` is an anisotropic involutive algebra, hence invertible and `ℤ`-associative. -/
theorem cd_isInvertible_and_isIntAssoc (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) (hAniso : I.IsAnisotropic) {z : R} (hz : z ∈ I.realAxis)
    (hzdiv : z ∉ I.normDivImage) :
    (I.cd z hz).IsInvolutiveAlgebra ∧ (I.cd z hz).IsAnisotropic ∧
    (I.cd z hz).toNARing.IsInvertible ∧ (I.cd z hz).toNARing.IsIntAssoc := by
  have hAniso' : (I.cd z hz).IsAnisotropic := (I.cd_isAnisotropic_iff hz).mpr ⟨hAniso, hzdiv⟩
  have hzR : ¬ ∃ x ∈ I.realAxis, I.norm x = z := fun ⟨x, _, hx⟩ =>
    hzdiv (I.normImage_subset_normDivImage ⟨x, hx⟩)
  have hAlg' : (I.cd z hz).IsInvolutiveAlgebra :=
    I.cd_isInvolutiveAlgebra_of_not_mem_realAxis_norm hAlg hz hzR
  have hII := (I.cd z hz).isInvertible_and_isIntAssoc_of_isAnisotropic hAlg' hAniso'
  exact ⟨hAlg', hAniso', hII.1, hII.2⟩

/-! ### Theorem 31.4.1 (8): Alternative division ring -/

/-- Theorem 31.4.1 (8): `CD(R, z)` is an alternative division ring iff `R` is an associative
division ring and `z ∉ n[R]`. -/
theorem cd_isAlt_and_isDivision_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    ((I.cd z hz).toNARing.IsAlt ∧ (I.cd z hz).toNARing.IsDivision) ↔
    (I.toNARing.IsAssoc ∧ I.toNARing.IsDivision ∧ z ∉ I.normImage) := by
  constructor
  · rintro ⟨hAlt', hDiv'⟩
    have hAssoc : I.toNARing.IsAssoc := (I.cd_isAlt_iff hz).mp hAlt'
    have hAniso' : (I.cd z hz).IsAnisotropic :=
      (I.cd z hz).isAnisotropic_of_hasNoZeroDivisors hDiv'.hasNoZeroDivisors
    have hzdiv : z ∉ I.normDivImage := ((I.cd_isAnisotropic_iff hz).mp hAniso').2
    have hDiv : I.toNARing.IsDivision := by
      have hNZD : I.toNARing.HasNoZeroDivisors := by
        rw [I.toNARing.hasNoZeroDivisors_iff]
        intro a b hab
        have h0 : (I.cdNARing z).mul (a, I.zero) (b, I.zero) = (I.cdNARing z).zero := by
          apply Prod.ext
          · change I.add (I.mul a b) (I.mul z (I.mul I.zero (I.inv I.zero))) = I.zero
            simp [hab, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero]
          · change I.add (I.mul (I.inv a) I.zero) (I.mul b I.zero) = I.zero
            simp [I.toNARing.mul_zero, I.add_zero]
        rcases ((I.cd z hz).toNARing.hasNoZeroDivisors_iff.mp hDiv'.hasNoZeroDivisors) _ _ h0
          with h | h
        · exact Or.inl (congrArg Prod.fst h)
        · exact Or.inr (congrArg Prod.fst h)
      intro a ha b
      have ha' : (a, I.zero) ≠ (I.cd z hz).zero := fun h => ha (congrArg Prod.fst h)
      obtain ⟨x, hx, _⟩ := (hDiv' (a, I.zero) ha' (b, I.zero)).1
      obtain ⟨y, hy, _⟩ := (hDiv' (a, I.zero) ha' (b, I.zero)).2
      have hax : I.mul a x.1 = b := by
        have := congrArg Prod.fst hx
        simpa [cd, cdNARing, I.inv_zero, I.toNARing.mul_zero, I.add_zero] using this
      have hya : I.mul y.1 a = b := by
        have := congrArg Prod.fst hy
        simpa [cd, cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
          I.add_zero] using this
      refine ⟨⟨x.1, hax, fun x' hx' => ?_⟩, ⟨y.1, hya, fun y' hy' => ?_⟩⟩
      · have h0 : I.mul a (I.toNARing.sub x' x.1) = I.zero := by
          rw [I.toNARing.mul_sub, hx', hax, I.toNARing.sub_eq_zero]
        rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) a _ h0 with h | h
        · exact absurd h ha
        · exact I.toNARing.sub_eq_zero.mp h
      · have h0 : I.mul (I.toNARing.sub y' y.1) a = I.zero := by
          rw [I.toNARing.sub_mul, hy', hya, I.toNARing.sub_eq_zero]
        rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ a h0 with h | h
        · exact I.toNARing.sub_eq_zero.mp h
        · exact absurd h ha
    exact ⟨hAssoc, hDiv, fun h => hzdiv (I.normImage_subset_normDivImage h)⟩
  · rintro ⟨hAssoc, hDiv, hzN⟩
    have hAlt : I.toNARing.IsAlt := hAssoc.isAltOp
    have hAlg : I.IsInvolutiveAlgebra := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv
    have hAniso : I.IsAnisotropic := I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors
    have hInv : I.toNARing.IsInvertible :=
      (I.isInvertible_and_isIntAssoc_of_isAnisotropic hAlg hAniso).1
    have hNM : I.IsNormMult := I.isNormMult_of_isAlt hAlt
    have hzdiv : z ∉ I.normDivImage := by rwa [← I.normImage_eq_normDivImage hInv hNM]
    have hAlt' : (I.cd z hz).toNARing.IsAlt := (I.cd_isAlt_iff hz).mpr hAssoc
    have hInv' : (I.cd z hz).toNARing.IsInvertible :=
      (I.cd_isInvertible_and_isIntAssoc hAlg hAniso hz hzdiv).2.2.1
    exact ⟨hAlt', (hAlt'.division_tfae.out 3 1).mp hInv'⟩

/-! ### Theorem 31.4.1 (9): Absence of zero divisors -/

/-- Theorem 31.4.1 (9): If `R` is an anisotropic norm-multiplicative involutive algebra and
`z ∉ ±n[R]`, then `CD(R, z)` has no zero divisors. -/
theorem cd_hasNoZeroDivisors (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) (hAniso : I.IsAnisotropic) (hNM : I.IsNormMult)
    {z : R} (hz : z ∈ I.realAxis) (hzpm : z ∉ I.pmNormImage) :
    (I.cd z hz).toNARing.HasNoZeroDivisors := by
  have hz0 : z ≠ I.zero := fun h => hzpm ⟨I.zero, Or.inl (by rw [h, I.norm_zero])⟩
  have hNZD : I.toNARing.HasNoZeroDivisors := by
    rw [I.toNARing.hasNoZeroDivisors_iff]
    intro a b hab
    by_contra h
    push Not at h
    have hna : I.norm a ≠ I.zero := hAniso a h.1
    have hnb : I.norm b ≠ I.zero := hAniso b h.2
    have h0 : I.mul (I.norm a) (I.norm b) = I.zero := by
      rw [← hNM a b, hab, I.norm_zero]
    exact (I.realAxis_not_isZeroDivisor hAlg (I.norm_mem_realAxis a) hna)
      ⟨I.norm b, hnb, Or.inr h0⟩
  have hInv : I.toNARing.IsInvertible :=
    (I.isInvertible_and_isIntAssoc_of_isAnisotropic hAlg hAniso).1
  rw [(I.cd z hz).toNARing.hasNoZeroDivisors_iff]
  rintro ⟨a, α⟩ ⟨b, β⟩ hab
  by_contra hne
  push Not at hne
  have h1 : I.mul a b = I.toNARing.neg (I.mul z (I.mul β (I.inv α))) :=
    I.toNARing.neg_unique ((I.toNARing.add_comm _ _).trans (congrArg Prod.fst hab))
  have h2 : I.mul (I.inv a) β = I.toNARing.neg (I.mul b α) :=
    I.toNARing.neg_unique ((I.toNARing.add_comm _ _).trans (congrArg Prod.snd hab))
  have hn1 : I.mul (I.norm a) (I.norm b) =
      I.mul (I.mul z z) (I.mul (I.norm β) (I.norm α)) := by
    have := congrArg I.norm h1
    rw [hNM, I.norm_neg, hNM, hNM, I.norm_inv] at this
    simpa only [norm, hz.2] using this
  have hn2 : I.mul (I.norm a) (I.norm β) = I.mul (I.norm b) (I.norm α) := by
    have := congrArg I.norm h2
    rw [hNM, I.norm_inv, I.norm_neg, hNM] at this
    exact this
  have hmul_nz : ∀ u v : R, u ≠ I.zero → v ≠ I.zero → I.mul u v ≠ I.zero :=
    fun u v hu hv h0 => (I.toNARing.hasNoZeroDivisors_iff.mp hNZD u v h0).elim hu hv
  have ha0 : a ≠ I.zero := by
    intro ha
    have hα : α ≠ I.zero := fun h => hne.1 (Prod.ext ha h)
    rw [ha, I.norm_zero, I.toNARing.zero_mul] at hn1 hn2
    have hβ0 : I.norm β = I.zero := by
      by_contra hβ
      exact hmul_nz _ _ (hmul_nz z z hz0 hz0) (hmul_nz _ _ hβ (hAniso α hα)) hn1.symm
    have hβ : β = I.zero := by
      by_contra h; exact hAniso β h hβ0
    have hb : b ≠ I.zero := fun h => hne.2 (Prod.ext h hβ)
    exact hmul_nz _ _ (hAniso b hb) (hAniso α hα) hn2.symm
  have hα0 : α ≠ I.zero := by
    intro hα
    simp only [hα, I.norm_zero, I.toNARing.mul_zero] at hn1 hn2
    have hb0 : I.norm b = I.zero := by
      by_contra hb
      exact hmul_nz _ _ (hAniso a ha0) hb hn1
    have hb : b = I.zero := by by_contra h; exact hAniso b h hb0
    have hβ : β ≠ I.zero := fun h => hne.2 (Prod.ext hb h)
    exact hmul_nz _ _ (hAniso a ha0) (hAniso β hβ) hn2
  have hb0 : b ≠ I.zero := by
    intro hb
    have hβ : β ≠ I.zero := fun h => hne.2 (Prod.ext hb h)
    rw [hb, I.norm_zero, I.toNARing.zero_mul] at hn2
    exact hmul_nz _ _ (hAniso a ha0) (hAniso β hβ) hn2
  have hsq : I.mul (I.norm a) (I.norm a) = I.mul (I.mul z z) (I.mul (I.norm α) (I.norm α)) := by
    have hcalc : I.mul (I.mul (I.norm a) (I.norm a)) (I.norm b) =
        I.mul (I.mul (I.mul z z) (I.mul (I.norm α) (I.norm α))) (I.norm b) := by
      calc I.mul (I.mul (I.norm a) (I.norm a)) (I.norm b)
          = I.mul (I.norm a) (I.mul (I.norm a) (I.norm b)) :=
            centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis a).1 _ _
        _ = I.mul (I.norm a) (I.mul (I.mul z z) (I.mul (I.norm β) (I.norm α))) := by rw [hn1]
        _ = I.mul (I.mul z z) (I.mul (I.norm a) (I.mul (I.norm β) (I.norm α))) := by
            rw [← centre_mul_assoc_mid I.toNARing
                (I.realAxis_isSubring.2.2.2.2 _ hz _ hz).1,
              ← centre_mul_comm I.toNARing
                (I.realAxis_isSubring.2.2.2.2 _ hz _ hz).1 (I.norm a),
              centre_mul_assoc_left I.toNARing
                (I.realAxis_isSubring.2.2.2.2 _ hz _ hz).1]
        _ = I.mul (I.mul z z) (I.mul (I.mul (I.norm a) (I.norm β)) (I.norm α)) := by
            rw [← centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis a).1]
        _ = I.mul (I.mul z z) (I.mul (I.mul (I.norm b) (I.norm α)) (I.norm α)) := by rw [hn2]
        _ = I.mul (I.mul z z) (I.mul (I.norm b) (I.mul (I.norm α) (I.norm α))) := by
            rw [centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis b).1]
        _ = I.mul (I.mul z z) (I.mul (I.mul (I.norm α) (I.norm α)) (I.norm b)) := by
            rw [centre_mul_comm I.toNARing (I.norm_mem_realAxis b).1]
        _ = I.mul (I.mul (I.mul z z) (I.mul (I.norm α) (I.norm α))) (I.norm b) :=
            (centre_mul_assoc_left I.toNARing
              (I.realAxis_isSubring.2.2.2.2 _ hz _ hz).1 _ _).symm
    have h0 : I.mul (I.toNARing.sub (I.mul (I.norm a) (I.norm a))
        (I.mul (I.mul z z) (I.mul (I.norm α) (I.norm α)))) (I.norm b) = I.zero := by
      rw [I.toNARing.sub_mul, I.toNARing.sub_eq_zero]; exact hcalc
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h0 with h | h
    · exact I.toNARing.sub_eq_zero.mp h
    · exact absurd h (hAniso b hb0)
  obtain ⟨αinv, hααinv, _⟩ := hInv α hα0
  have hprod_sq : I.mul (I.norm (I.mul a αinv)) (I.norm (I.mul a αinv)) = I.mul z z := by
    rw [hNM a αinv,
      centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis a).1,
      ← centre_mul_assoc_mid I.toNARing (I.norm_mem_realAxis a).1 (I.norm αinv),
      ← centre_mul_comm I.toNARing (I.norm_mem_realAxis a).1 (I.norm αinv),
      centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis a).1,
      ← centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis a).1,
      hsq,
      centre_mul_assoc_left I.toNARing (I.realAxis_isSubring.2.2.2.2 _ hz _ hz).1,
      centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis α).1,
      ← centre_mul_assoc_mid I.toNARing (I.norm_mem_realAxis αinv).1 (I.norm α),
      ← hNM α αinv, hααinv, I.norm_one, I.one_mul, ← hNM α αinv, hααinv, I.norm_one, I.mul_one]
  have hfact : I.mul (I.toNARing.sub (I.norm (I.mul a αinv)) z)
      (I.add (I.norm (I.mul a αinv)) z) = I.zero := by
    let := I.toNARing.toAddCommGroup
    rw [I.toNARing.sub_mul, I.left_distrib, I.left_distrib, hprod_sq,
      centre_mul_comm I.toNARing hz.1 (I.norm (I.mul a αinv))]
    change (I.mul z z + I.mul (I.norm (I.mul a αinv)) z) -
      (I.mul (I.norm (I.mul a αinv)) z + I.mul z z) = 0
    abel
  rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ hfact with h | h
  · exact hzpm ⟨I.mul a αinv, Or.inl (I.toNARing.sub_eq_zero.mp h).symm⟩
  · exact hzpm ⟨I.mul a αinv, Or.inr (I.toNARing.neg_unique h)⟩

/-! ### Theorem 31.4.1 (10) and (12): Finite-dimensional division and converse -/

/-- Theorem 31.4.1 (10): If `R` is a finite-dimensional anisotropic norm-multiplicative
involutive algebra and `z ∉ ±n[R]`, then `CD(R, z)` is a division involutive algebra. -/
theorem cd_isDivision_of_isFiniteDim (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) (hFD : I.IsFiniteDim hAlg)
    (hAniso : I.IsAnisotropic) (hNM : I.IsNormMult)
    {z : R} (hz : z ∈ I.realAxis) (hzpm : z ∉ I.pmNormImage) :
    ∃ hAlg' : (I.cd z hz).IsInvolutiveAlgebra,
      (I.cd z hz).IsFiniteDim hAlg' ∧ (I.cd z hz).toNARing.IsDivision := by
  have hzR : ¬ ∃ x ∈ I.realAxis, I.norm x = z := fun ⟨x, _, hx⟩ =>
    hzpm ⟨x, Or.inl hx.symm⟩
  have hAlg' : (I.cd z hz).IsInvolutiveAlgebra :=
    I.cd_isInvolutiveAlgebra_of_not_mem_realAxis_norm hAlg hz hzR
  have hNZD' : (I.cd z hz).toNARing.HasNoZeroDivisors :=
    I.cd_hasNoZeroDivisors hAlg hAniso hNM hz hzpm
  have hFD' : (I.cd z hz).IsFiniteDim hAlg' := by
    classical
    obtain ⟨s, hs⟩ : ∃ s : Finset R,
        @Submodule.span I.realAxis R (I.realAxisField hAlg).toSemiring
          I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) (s : Set R) = ⊤ := by
      let := I.realAxisField hAlg
      let := I.toNARing.toAddCommGroup
      let := I.realAxisModule hAlg
      have : Module.Finite I.realAxis R := hFD
      exact Module.Finite.fg_top (R := I.realAxis) (M := R)
    let : Field (I.cd z hz).realAxis := (I.cd z hz).realAxisField hAlg'
    let : AddCommGroup (R × R) := (I.cd z hz).toNARing.toAddCommGroup
    let : Module (I.cd z hz).realAxis (R × R) := (I.cd z hz).realAxisModule hAlg'
    refine ⟨⟨s.image (fun x => (x, I.zero)) ∪ s.image (fun x => (I.zero, x)), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨a, b⟩ _
    have hspan : ∀ x : R, (x, I.zero) ∈ Submodule.span (I.cd z hz).realAxis
          (↑(s.image (fun x => (x, I.zero)) ∪ s.image (fun x => (I.zero, x))) : Set (R × R)) ∧
        (I.zero, x) ∈ Submodule.span (I.cd z hz).realAxis
          (↑(s.image (fun x => (x, I.zero)) ∪ s.image (fun x => (I.zero, x))) : Set (R × R)) := by
      intro x
      have hx : x ∈ @Submodule.span I.realAxis R (I.realAxisField hAlg).toSemiring
          I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) (s : Set R) := by
        rw [hs]; trivial
      refine @Submodule.span_induction I.realAxis R (I.realAxisField hAlg).toSemiring
        I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) (s : Set R)
        (p := fun x _ => (x, I.zero) ∈ Submodule.span (I.cd z hz).realAxis
            (↑(s.image (fun x => (x, I.zero)) ∪ s.image (fun x => (I.zero, x))) : Set (R × R)) ∧
          (I.zero, x) ∈ Submodule.span (I.cd z hz).realAxis
            (↑(s.image (fun x => (x, I.zero)) ∪ s.image (fun x => (I.zero, x))) : Set (R × R)))
        ?_ ?_ ?_ ?_ x hx
      · intro y hy
        exact ⟨Submodule.subset_span (by simp [Finset.mem_coe.mp hy]),
          Submodule.subset_span (by simp [Finset.mem_coe.mp hy])⟩
      · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        have h1 : (I.add u v, I.zero) =
            (I.cd z hz).add (u, I.zero) (v, I.zero) := Prod.ext rfl (I.add_zero I.zero).symm
        have h2 : (I.zero, I.add u v) =
            (I.cd z hz).add (I.zero, u) (I.zero, v) := Prod.ext (I.add_zero I.zero).symm rfl
        exact ⟨h1 ▸ Submodule.add_mem _ hu1 hv1, h2 ▸ Submodule.add_mem _ hu2 hv2⟩
      · rintro r u _ ⟨hu1, hu2⟩
        let r' : (I.cd z hz).realAxis :=
          ⟨(r.1, I.zero), I.subset_cd_realAxis hz
            ⟨r.2, I.add_zero I.zero, fun _ => by simp [I.toNARing.mul_zero],
              fun _ _ => by simp [I.toNARing.mul_zero],
              fun _ => by simp [I.inv_zero, I.toNARing.mul_zero, I.toNARing.zero_mul]⟩⟩
        have h1 : (I.mul r.1 u, I.zero) = r' • (u, I.zero) := by
          apply Prod.ext
          · change I.mul r.1 u = I.add (I.mul r.1 u) (I.mul z (I.mul I.zero (I.inv I.zero)))
            simp [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero]
          · change I.zero = I.add (I.mul (I.inv r.1) I.zero) (I.mul u I.zero)
            simp [I.toNARing.mul_zero, I.add_zero]
        have h2 : (I.zero, I.mul r.1 u) = r' • (I.zero, u) := by
          apply Prod.ext
          · change I.zero = I.add (I.mul r.1 I.zero) (I.mul z (I.mul u (I.inv I.zero)))
            simp [I.inv_zero, I.toNARing.mul_zero, I.add_zero]
          · change I.mul r.1 u = I.add (I.mul (I.inv r.1) u) (I.mul I.zero I.zero)
            simp [r.2.2, I.toNARing.zero_mul, I.add_zero]
        exact ⟨h1 ▸ Submodule.smul_mem _ r' hu1, h2 ▸ Submodule.smul_mem _ r' hu2⟩
    have hab : (a, b) = (I.cd z hz).add (a, I.zero) (I.zero, b) :=
      Prod.ext (I.add_zero a).symm (I.zero_add b).symm
    exact hab ▸ Submodule.add_mem _ (hspan a).1 (hspan b).2
  exact ⟨hAlg', hFD',
    ((I.cd z hz).isDivision_iff_hasNoZeroDivisors_of_isFiniteDim hAlg' hFD').mpr hNZD'⟩

/-- Theorem 31.4.1 (12): If `CD(R, z)` is a division ring, then `R` is a division ring. -/
theorem isDivision_of_cd_isDivision (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)
    (hDiv' : (I.cd z hz).toNARing.IsDivision) : I.toNARing.IsDivision := by
  have hNZD : I.toNARing.HasNoZeroDivisors := by
    rw [I.toNARing.hasNoZeroDivisors_iff]
    intro a b hab
    have h0 : (I.cdNARing z).mul (a, I.zero) (b, I.zero) = (I.cdNARing z).zero := by
      apply Prod.ext
      · change I.add (I.mul a b) (I.mul z (I.mul I.zero (I.inv I.zero))) = I.zero
        simp [hab, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero]
      · change I.add (I.mul (I.inv a) I.zero) (I.mul b I.zero) = I.zero
        simp [I.toNARing.mul_zero, I.add_zero]
    rcases ((I.cd z hz).toNARing.hasNoZeroDivisors_iff.mp hDiv'.hasNoZeroDivisors) _ _ h0
      with h | h
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
  intro a ha b
  have ha' : (a, I.zero) ≠ (I.cd z hz).zero := fun h => ha (congrArg Prod.fst h)
  obtain ⟨x, hx, _⟩ := (hDiv' (a, I.zero) ha' (b, I.zero)).1
  obtain ⟨y, hy, _⟩ := (hDiv' (a, I.zero) ha' (b, I.zero)).2
  have hax : I.mul a x.1 = b := by
    have := congrArg Prod.fst hx
    simpa [cd, cdNARing, I.inv_zero, I.toNARing.mul_zero, I.add_zero] using this
  have hya : I.mul y.1 a = b := by
    have := congrArg Prod.fst hy
    simpa [cd, cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
      I.add_zero] using this
  refine ⟨⟨x.1, hax, fun x' hx' => ?_⟩, ⟨y.1, hya, fun y' hy' => ?_⟩⟩
  · have h0 : I.mul a (I.toNARing.sub x' x.1) = I.zero := by
      rw [I.toNARing.mul_sub, hx', hax, I.toNARing.sub_eq_zero]
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) a _ h0 with h | h
    · exact absurd h ha
    · exact I.toNARing.sub_eq_zero.mp h
  · have h0 : I.mul (I.toNARing.sub y' y.1) a = I.zero := by
      rw [I.toNARing.sub_mul, hy', hya, I.toNARing.sub_eq_zero]
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ a h0 with h | h
    · exact I.toNARing.sub_eq_zero.mp h
    · exact absurd h ha

/-! ### Theorem 31.4.8: Norm-multiplicativity of `CD(R, z)` -/

/-- Claim 31.4.9: When `n` or `n'` is multiplicative, `n` is multiplicative and
`n'((a, α) · (b, β)) - n'(a, α) · n'(b, β) =
(z · t((a · b) · (α · β̄) - (β̄ · a) · (b · α)), 0)`. -/
lemma cd_norm_mul_sub (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)
    (hNM : I.IsNormMult ∨ (I.cd z hz).IsNormMult) :
    I.IsNormMult ∧
    ∀ (a α b β : R),
      (I.cd z hz).toNARing.sub ((I.cd z hz).norm ((I.cd z hz).mul (a, α) (b, β)))
        ((I.cd z hz).mul ((I.cd z hz).norm (a, α)) ((I.cd z hz).norm (b, β))) =
      (I.mul z (I.trace (I.toNARing.sub
        (I.mul (I.mul a b) (I.mul α (I.inv β)))
        (I.mul (I.mul (I.inv β) a) (I.mul b α)))), I.zero) := by
  have hnm : I.IsNormMult := by
    rcases hNM with h | h
    · exact h
    · intro a b
      have h1 := h (a, I.zero) (b, I.zero)
      rw [I.cd_norm hz, I.cd_norm hz, I.cd_norm hz] at h1
      have h2 := congrArg Prod.fst h1
      simpa [cd, cdNARing, I.inv_zero, I.norm_zero, I.toNARing.zero_mul,
        I.toNARing.mul_zero, I.add_zero, NARing.sub,
        (I.toNARing.neg_unique (I.add_zero I.zero)).symm] using h2
  refine ⟨hnm, fun a α b β => ?_⟩
  let := I.toNARing.toAddCommGroup
  rw [I.cd_norm hz, I.cd_norm hz, I.cd_norm hz]
  have hneg0 : I.toNARing.neg I.zero = I.zero := (I.toNARing.neg_unique (I.add_zero I.zero)).symm
  have hcd_neg : ∀ p : R × R,
      (I.cd z hz).toNARing.neg p = (I.toNARing.neg p.1, I.toNARing.neg p.2) := by
    intro p
    symm
    apply (I.cd z hz).toNARing.neg_unique
    exact Prod.ext (I.toNARing.add_neg_cancel p.1) (I.toNARing.add_neg_cancel p.2)
  rw [NARing.sub, hcd_neg]
  apply Prod.ext
  · change I.toNARing.sub
        (I.toNARing.sub (I.norm (I.add (I.mul a b) (I.mul z (I.mul β (I.inv α)))))
          (I.mul z (I.norm (I.add (I.mul (I.inv a) β) (I.mul b α)))))
        (I.add (I.mul (I.toNARing.sub (I.norm a) (I.mul z (I.norm α)))
          (I.toNARing.sub (I.norm b) (I.mul z (I.norm β))))
          (I.mul z (I.mul I.zero (I.inv I.zero)))) =
      I.mul z (I.trace (I.toNARing.sub
        (I.mul (I.mul a b) (I.mul α (I.inv β)))
        (I.mul (I.mul (I.inv β) a) (I.mul b α))))
    have hnorm_add : ∀ u v : R,
        I.norm (I.add u v) = I.add (I.add (I.norm u) (I.trace (I.mul u (I.inv v)))) (I.norm v) := by
      intro u v
      simp only [norm, trace, I.inv_add, I.left_distrib, I.right_distrib, I.inv_mul, I.inv_inv]
      change (I.mul u (I.inv u) + I.mul v (I.inv u)) + (I.mul u (I.inv v) + I.mul v (I.inv v)) =
        (I.mul u (I.inv u) + (I.mul u (I.inv v) + I.mul v (I.inv u))) + I.mul v (I.inv v)
      abel
    rw [hnorm_add, hnorm_add, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero]
    rw [I.inv_mul, I.inv_mul, I.inv_inv, hz.2,
      ← centre_mul_comm I.toNARing hz.1 (I.mul α (I.inv β)),
      ← centre_mul_assoc_mid I.toNARing hz.1 (I.mul a b) (I.mul α (I.inv β)),
      ← centre_mul_comm I.toNARing hz.1 (I.mul a b),
      centre_mul_assoc_left I.toNARing hz.1]
    have htz : ∀ w : R, I.trace (I.mul z w) = I.mul z (I.trace w) := by
      intro w
      simp only [trace, I.inv_mul, hz.2, ← centre_mul_comm I.toNARing hz.1 (I.inv w),
        I.left_distrib]
    rw [htz, hnm a b, hnm z (I.mul β (I.inv α)), hnm β (I.inv α), I.norm_inv,
      hnm (I.inv a) β, I.norm_inv, hnm b α, I.inv_mul,
      I.trace_mul_comm (I.mul (I.inv a) β) (I.mul (I.inv α) (I.inv b))]
    have htr2 : I.trace (I.mul (I.mul (I.inv α) (I.inv b)) (I.mul (I.inv a) β)) =
        I.trace (I.mul (I.mul (I.inv β) a) (I.mul b α)) := by
      rw [← I.trace_inv, I.inv_mul, I.inv_mul, I.inv_mul, I.inv_inv, I.inv_inv, I.inv_inv]
    rw [htr2, I.trace_sub, I.toNARing.mul_sub]
    simp only [I.left_distrib, I.toNARing.sub_mul, I.toNARing.mul_sub,
      norm, hz.2]
    have hm1 : I.mul (I.mul z (I.norm α)) (I.norm b) =
        I.mul z (I.mul (I.norm b) (I.norm α)) := by
      rw [centre_mul_assoc_left I.toNARing hz.1,
        centre_mul_comm I.toNARing (I.norm_mem_realAxis α).1 (I.norm b)]
    have hm2 : I.mul (I.norm a) (I.mul z (I.norm β)) =
        I.mul z (I.mul (I.norm a) (I.norm β)) := by
      rw [← centre_mul_assoc_mid I.toNARing hz.1, ← centre_mul_comm I.toNARing hz.1,
        centre_mul_assoc_left I.toNARing hz.1]
    have hm3 : I.mul (I.mul z (I.norm α)) (I.mul z (I.norm β)) =
        I.mul (I.mul z z) (I.mul (I.norm β) (I.norm α)) := by
      rw [centre_mul_assoc_left I.toNARing hz.1,
        ← centre_mul_assoc_mid I.toNARing hz.1 (I.norm α) (I.norm β),
        ← centre_mul_comm I.toNARing hz.1 (I.norm α),
        centre_mul_assoc_left I.toNARing hz.1,
        ← centre_mul_assoc_left I.toNARing hz.1 z,
        centre_mul_comm I.toNARing (I.norm_mem_realAxis α).1 (I.norm β)]
    change ((I.mul (I.norm a) (I.norm b) +
      I.mul z (I.trace (I.mul (I.mul a b) (I.mul α (I.inv β)))) +
        I.mul (I.mul z z) (I.mul (I.norm β) (I.norm α))) -
      (I.mul z (I.mul (I.norm a) (I.norm β)) +
        I.mul z (I.trace (I.mul (I.mul (I.inv β) a) (I.mul b α))) +
        I.mul z (I.mul (I.norm b) (I.norm α)))) -
      ((I.mul (I.norm a) (I.norm b) - I.mul (I.mul z (I.norm α)) (I.norm b)) -
        (I.mul (I.norm a) (I.mul z (I.norm β)) -
          I.mul (I.mul z (I.norm α)) (I.mul z (I.norm β)))) =
      I.mul z (I.trace (I.mul (I.mul a b) (I.mul α (I.inv β)))) -
        I.mul z (I.trace (I.mul (I.mul (I.inv β) a) (I.mul b α)))
    rw [hm1, hm2, hm3]
    abel
  · change I.toNARing.sub I.zero (I.add (I.mul (I.inv _) I.zero) (I.mul _ I.zero)) = I.zero
    simp [I.toNARing.mul_zero, I.add_zero, NARing.sub, hneg0]

/-- Theorem 31.4.8 ("if" part): `CD(R, z)` is norm-multiplicative if `R` is norm-multiplicative
and either `R` is associative, `R` is Boolean with trivial involution, or `z = 0`. -/
theorem cd_isNormMult_of (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)
    (hNM : I.IsNormMult)
    (hcond : I.toNARing.IsAssoc ∨ (I.IsBoolean ∧ I.HasTrivialInv) ∨ z = I.zero) :
    (I.cd z hz).IsNormMult := by
  intro p q
  rw [← (I.cd z hz).toNARing.sub_eq_zero, (I.cd_norm_mul_sub hz (Or.inl hNM)).2 p.1 p.2 q.1 q.2]
  refine Prod.ext ?_ rfl
  change I.mul z (I.trace (I.toNARing.sub
    (I.mul (I.mul p.1 q.1) (I.mul p.2 (I.inv q.2)))
    (I.mul (I.mul (I.inv q.2) p.1) (I.mul q.1 p.2)))) = I.zero
  rcases hcond with hAss | ⟨hBool, hTriv⟩ | rfl
  · rw [I.trace_sub, ← hAss (I.mul p.1 q.1) p.2 (I.inv q.2),
      I.trace_mul_comm (I.mul (I.mul p.1 q.1) p.2) (I.inv q.2),
      ← hAss (I.inv q.2) (I.mul p.1 q.1) p.2, ← hAss (I.inv q.2) p.1 q.1,
      hAss (I.mul (I.inv q.2) p.1) q.1 p.2, I.toNARing.sub_eq_zero.mpr rfl,
      I.toNARing.mul_zero]
  · have ht0 : ∀ x : R, I.trace x = I.zero := fun x => by
      rw [trace, hTriv x, hBool x]
    rw [ht0, I.toNARing.mul_zero]
  · exact I.toNARing.zero_mul _

/-- Theorem 31.4.8 ("iff" for division rings): For an involutive division ring `R`, `CD(R, z)`
is norm-multiplicative iff `R` is norm-multiplicative and either `R` is associative, `R` is
Boolean with trivial involution, or `z = 0`. -/
theorem cd_isNormMult_iff_of_isDivision (I : InvolutiveRing R) (hDiv : I.toNARing.IsDivision)
    {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).IsNormMult ↔
    I.IsNormMult ∧ (I.toNARing.IsAssoc ∨ (I.IsBoolean ∧ I.HasTrivialInv) ∨ z = I.zero) := by
  constructor
  · intro hNM'
    have hsub := I.cd_norm_mul_sub hz (Or.inr hNM')
    refine ⟨hsub.1, ?_⟩
    by_cases hz0 : z = I.zero
    · exact Or.inr (Or.inr hz0)
    by_cases hBT : I.IsBoolean ∧ I.HasTrivialInv
    · exact Or.inr (Or.inl hBT)
    left
    -- Claim 31.4.10
    have hclaim10 : ∀ a b α β : R, I.trace (I.mul (I.inv β) (I.toNARing.assoc a b α)) = I.zero := by
      have htr_eq : ∀ a b α β : R,
          I.trace (I.mul (I.mul a b) (I.mul α (I.inv β))) =
          I.trace (I.mul (I.mul (I.inv β) a) (I.mul b α)) := by
        intro a b α β
        have h0 := congrArg Prod.fst (hsub.2 a α b β)
        rw [hNM' (a, α) (b, β), (I.cd z hz).toNARing.sub_eq_zero.mpr rfl] at h0
        rcases (I.toNARing.hasNoZeroDivisors_iff.mp hDiv.hasNoZeroDivisors) z _ h0.symm
          with h | h
        · exact absurd h hz0
        · rw [I.trace_sub, I.toNARing.sub_eq_zero] at h; exact h
      have htr_ass : ∀ a b α : R, I.trace (I.mul (I.mul a b) α) =
        I.trace (I.mul a (I.mul b α)) := by
        intro a b α
        simpa [I.inv_one, I.mul_one, I.one_mul] using htr_eq a b α I.one
      intro a b α β
      have h1 := htr_eq a b α β
      rw [← htr_ass (I.mul a b) α (I.inv β), I.trace_mul_comm (I.mul (I.mul a b) α) (I.inv β),
        htr_ass (I.inv β) a (I.mul b α)] at h1
      rw [NARing.assoc, I.toNARing.mul_sub, I.trace_sub, I.toNARing.sub_eq_zero]
      exact h1
    -- Claim 31.4.11
    have hclaim11 : ∃ y : R, I.trace y ≠ I.zero := by
      by_contra hall
      push Not at hall
      have hBool : I.IsBoolean := (I.isBoolean_iff_one_add_one).mpr (by
        simpa [trace, I.inv_one] using hall I.one)
      have hTriv : I.HasTrivialInv := fun x => by
        have h1 : I.add x (I.inv x) = I.zero := hall x
        have h2 : I.add x x = I.zero := hBool x
        exact I.toNARing.add_left_cancel (h1.trans h2.symm)
      exact hBT ⟨hBool, hTriv⟩
    obtain ⟨y, hy⟩ := hclaim11
    intro a b α
    by_contra hass
    have hne : I.toNARing.assoc a b α ≠ I.zero := fun h =>
      hass ((I.toNARing.assoc_eq_zero_iff a b α).mp h)
    obtain ⟨γ, hγ, _⟩ := (hDiv (I.toNARing.assoc a b α) hne y).2
    have h0 := hclaim10 a b α (I.inv γ)
    rw [I.inv_inv, hγ] at h0
    exact hy h0
  · rintro ⟨hNM, hcond⟩
    exact I.cd_isNormMult_of hz hNM hcond

/-! ### Corollary 31.4.12 -/

/-- Corollary 31.4.12: If `R` is an involutive algebra that is not Boolean with trivial
involution, then for `R' = CD(R, z)` the following are equivalent:
1. `R` is an associative division ring and `z ∉ n[R]`;
2. `R'` is an alternative division ring;
3. `R'` is an inversive ring;
4. `R'` is a reversive division ring;
5. `R'` is a norm-multiplicative division ring. -/
theorem cd_division_tfae (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    (hNotBT : ¬ (I.IsBoolean ∧ I.HasTrivialInv)) {z : R} (hz : z ∈ I.realAxis) :
    List.TFAE [
      I.toNARing.IsAssoc ∧ I.toNARing.IsDivision ∧ z ∉ I.normImage,
      (I.cd z hz).toNARing.IsAlt ∧ (I.cd z hz).toNARing.IsDivision,
      (I.cd z hz).toNARing.IsInversive,
      (I.cd z hz).toNARing.IsReversive ∧ (I.cd z hz).toNARing.IsDivision,
      (I.cd z hz).IsNormMult ∧ (I.cd z hz).toNARing.IsDivision] := by
  tfae_have 1 ↔ 2 := (I.cd_isAlt_and_isDivision_iff hz).symm
  tfae_have 2 → 3 := by
    rintro ⟨hAlt', hDiv'⟩
    have hInv' : (I.cd z hz).toNARing.IsInvertible :=
      (hAlt'.division_tfae.out 1 3).mp hDiv'
    have hBol' : (I.cd z hz).toNARing.IsBol :=
      ((I.cd z hz).toNARing.isAlt_iff_isBol).mp hAlt'
    have hL := NARing.IsLeftBol.hasNoZeroDivisors_and_isLeftInversive hInv' hBol'.1
    have hR := NARing.IsRightBol.hasNoZeroDivisors_and_isRightInversive hInv' hBol'.2
    intro x hx
    obtain ⟨y, hxy, hyx⟩ := hInv' x hx
    exact ⟨y, fun a => ⟨hL.2 x y hxy hyx a, hR.2 x y hxy hyx a⟩⟩
  tfae_have 3 → 4 := fun hInv' =>
    ⟨hInv'.isDivision_and_isReversive.2, hInv'.isDivision_and_isReversive.1⟩
  tfae_have 4 → 5 := by
    rintro ⟨hRev', hDiv'⟩
    have hzN : z ∉ I.normImage := by
      rintro ⟨x, rfl⟩
      have hne : (x, I.one) ≠ (I.cd _ hz).zero := fun h =>
        I.zero_ne_one (congrArg Prod.snd h).symm
      have h0 : (I.cd _ hz).norm (x, I.one) = (I.cd _ hz).zero := by
        rw [I.cd_norm hz, I.norm_one, I.mul_one]
        exact Prod.ext (I.toNARing.sub_eq_zero.mpr rfl) rfl
      exact (I.cd _ hz).isAnisotropic_of_hasNoZeroDivisors hDiv'.hasNoZeroDivisors (x, I.one) hne h0
    have hAlg' : (I.cd z hz).IsInvolutiveAlgebra :=
      I.cd_isInvolutiveAlgebra_of_not_mem_realAxis_norm hAlg hz
        (fun ⟨x, _, hx⟩ => hzN ⟨x, hx⟩)
    exact ⟨((I.cd z hz).isNormMult_iff_isReversive hAlg' hDiv'.hasNoZeroDivisors).mpr hRev', hDiv'⟩
  tfae_have 5 → 1 := by
    rintro ⟨hNM', hDiv'⟩
    have hDiv : I.toNARing.IsDivision := I.isDivision_of_cd_isDivision hz hDiv'
    have hz0 : z ≠ I.zero := by
      intro h0
      have hne : (I.zero, I.one) ≠ (I.cd z hz).zero := fun h =>
        I.zero_ne_one (congrArg Prod.snd h).symm
      have hsq : (I.cd z hz).mul (I.zero, I.one) (I.zero, I.one) = (I.cd z hz).zero := by
        apply Prod.ext
        · change I.add (I.mul I.zero I.zero) (I.mul z (I.mul I.one (I.inv I.one))) = I.zero
          simp [h0, I.toNARing.zero_mul, I.add_zero]
        · change I.add (I.mul (I.inv I.zero) I.one) (I.mul I.zero I.one) = I.zero
          simp [I.inv_zero, I.toNARing.zero_mul, I.add_zero]
      rcases ((I.cd z hz).toNARing.hasNoZeroDivisors_iff.mp hDiv'.hasNoZeroDivisors) _ _ hsq
        with h | h <;> exact hne h
    have hcond := ((I.cd_isNormMult_iff_of_isDivision hDiv hz).mp hNM').2
    have hAssoc : I.toNARing.IsAssoc := by
      rcases hcond with h | h | h
      · exact h
      · exact absurd h hNotBT
      · exact absurd h hz0
    have hAniso' : (I.cd z hz).IsAnisotropic :=
      (I.cd z hz).isAnisotropic_of_hasNoZeroDivisors hDiv'.hasNoZeroDivisors
    have hzdiv : z ∉ I.normDivImage := ((I.cd_isAnisotropic_iff hz).mp hAniso').2
    exact ⟨hAssoc, hDiv, fun h => hzdiv (I.normImage_subset_normDivImage h)⟩
  tfae_finish

end InvolutiveRing

end Liner
