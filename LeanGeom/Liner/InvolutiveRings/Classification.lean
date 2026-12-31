import LeanGeom.Liner.InvolutiveRings.Properties

/-!
# Complex Fields, Quaternion Corps, and Octonion Algebras (§31.5)

This file formalizes Definition 31.5.1, Exercise 31.5.2, Lemma 31.5.5 (orthogonal complement
construction), Theorem 31.5.6 (Cayley-Dickson decomposition of involutive alternative division
rings), Corollary 31.5.7 (dimensions 1, 2, 4, 8), Theorem 31.4.1 (11), and Example 31.5.3.

## Main Definitions
- `Liner.InvolutiveRing.IsRealField` (Def 31.5.1)
- `Liner.InvolutiveRing.IsComplexField` (Def 31.5.1)
- `Liner.InvolutiveRing.IsQuaternionCorps` (Def 31.5.1)
- `Liner.InvolutiveRing.IsOctonionAlgebra` (Def 31.5.1)
- `Liner.InvolutiveRing.subringInvolutiveRing`

## Main Results
- `Liner.InvolutiveRing.IsRealField.isComm` (Ex 31.5.2)
- `Liner.InvolutiveRing.IsOctonionAlgebra.isInvolutiveAlgebra` (Ex 31.5.2)
- `Liner.InvolutiveRing.exists_orth_elem` (Lem 31.5.5)
- `Liner.InvolutiveRing.classification_complex`, `classification_quaternion`,
  `classification_octonion` (Thm 31.5.6)
- `Liner.InvolutiveRing.finrank_classification` (Cor 31.5.7)
- `Liner.InvolutiveRing.cd_isDivision_of_isAlt_isDivision` (Thm 31.4.1 (11))
- `Liner.InvolutiveRing.cd_example_31_5_3` (Ex 31.5.3)
-/

namespace Liner

universe u

namespace InvolutiveRing

variable {R : Type u}

/-! ### Definition 31.5.1 and Exercise 31.5.2 -/

/-- Definition 31.5.1: An involutive division ring is a real field if it is associative with
trivial involution. -/
def IsRealField (I : InvolutiveRing R) : Prop :=
  I.toNARing.IsDivision ∧ I.toNARing.IsAssoc ∧ I.HasTrivialInv

/-- Definition 31.5.1: An involutive division ring is a complex field if it is commutative,
associative, and has non-trivial involution. -/
def IsComplexField (I : InvolutiveRing R) : Prop :=
  I.toNARing.IsDivision ∧ I.toNARing.IsComm ∧ I.toNARing.IsAssoc ∧ ¬ I.HasTrivialInv

/-- Definition 31.5.1: An involutive division ring is a quaternion corps if it is
non-commutative and associative. -/
def IsQuaternionCorps (I : InvolutiveRing R) : Prop :=
  I.toNARing.IsDivision ∧ ¬ I.toNARing.IsComm ∧ I.toNARing.IsAssoc

/-- Definition 31.5.1: An involutive division ring is an octonion algebra if it is
non-associative and alternative. -/
def IsOctonionAlgebra (I : InvolutiveRing R) : Prop :=
  I.toNARing.IsDivision ∧ ¬ I.toNARing.IsAssoc ∧ I.toNARing.IsAlt

/-- Exercise 31.5.2 (part 1): Every real field is commutative. -/
lemma IsRealField.isComm {I : InvolutiveRing R} (h : I.IsRealField) : I.toNARing.IsComm := by
  intro x y
  calc I.mul x y = I.inv (I.mul x y) := (h.2.2 _).symm
    _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
    _ = I.mul y x := by rw [h.2.2, h.2.2]

/-- Exercise 31.5.2 (part 2): Every octonion algebra is an involutive algebra. -/
lemma IsOctonionAlgebra.isInvolutiveAlgebra {I : InvolutiveRing R} (h : I.IsOctonionAlgebra) :
    I.IsInvolutiveAlgebra :=
  I.isInvolutiveAlgebra_of_isAlt_isDivision h.2.2 h.1

/-- An involutive subring `S ⊆ R` (closed under `inv`) inherits an `InvolutiveRing` structure. -/
def subringInvolutiveRing (I : InvolutiveRing R) {S : Set R} (hS : I.toNARing.IsSubring S)
    (hSinv : ∀ x ∈ S, I.inv x ∈ S) : InvolutiveRing S where
  toNARing := I.toNARing.subringNARing hS
  inv x := ⟨I.inv x.1, hSinv x.1 x.2⟩
  inv_add x y := Subtype.ext (I.inv_add x.1 y.1)
  inv_mul x y := Subtype.ext (I.inv_mul x.1 y.1)
  inv_inv x := Subtype.ext (I.inv_inv x.1)
  norm_mem_centre x := by
    let S' := I.toNARing.subringNARing hS
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · refine ⟨(S'.assoc_eq_zero_iff _ _ _).mpr
          (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp
          ((I.norm_mem_centre x.1).1 a.1 b.1).1)),
        (S'.assoc_eq_zero_iff _ _ _).mpr
          (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp
          ((I.norm_mem_centre x.1).1 a.1 b.1).2.1)),
        (S'.assoc_eq_zero_iff _ _ _).mpr
          (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp
          ((I.norm_mem_centre x.1).1 a.1 b.1).2.2))⟩
    · exact (S'.comm_eq_zero_iff _ _).mpr
        (Subtype.ext ((I.toNARing.comm_eq_zero_iff _ _).mp ((I.norm_mem_centre x.1).2 a.1)))
  trace_mem_centre x := by
    let S' := I.toNARing.subringNARing hS
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · refine ⟨(S'.assoc_eq_zero_iff _ _ _).mpr
          (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp
          ((I.trace_mem_centre x.1).1 a.1 b.1).1)),
        (S'.assoc_eq_zero_iff _ _ _).mpr
          (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp
          ((I.trace_mem_centre x.1).1 a.1 b.1).2.1)),
        (S'.assoc_eq_zero_iff _ _ _).mpr
          (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp
          ((I.trace_mem_centre x.1).1 a.1 b.1).2.2))⟩
    · exact (S'.comm_eq_zero_iff _ _).mpr
        (Subtype.ext ((I.toNARing.comm_eq_zero_iff _ _).mp ((I.trace_mem_centre x.1).2 a.1)))

/-- The `ℝ(D)`-submodule corresponding to a subring `A` containing `ℝ(D)`. -/
noncomputable def subringSubmodule (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    {A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A) :
    @Submodule I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) :=
  letI := I.realAxisField hAlg
  letI := I.toNARing.toAddCommGroup
  letI := I.realAxisModule hAlg
  { carrier := A
    add_mem' := fun hx hy => hA.2.2.2.1 _ hx _ hy
    zero_mem' := hA.1
    smul_mem' := fun r _ hx => hA.2.2.2.2 _ (hRA r.2) _ hx }

noncomputable def IsSubringFiniteDim (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    {A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A) : Prop :=
  letI := I.realAxisField hAlg
  letI := I.toNARing.toAddCommGroup
  letI := I.realAxisModule hAlg
  Module.Finite I.realAxis (I.subringSubmodule hAlg hA hRA)

noncomputable def subringFinrank (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    {A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A) : ℕ :=
  letI := I.realAxisField hAlg
  letI := I.toNARing.toAddCommGroup
  letI := I.realAxisModule hAlg
  Module.finrank I.realAxis (I.subringSubmodule hAlg hA hRA)

/-! ### Lemma 31.5.5: Orthogonal complement construction -/

/-- Helper: in an involutive algebra without zero divisors, if `A` is a finite-dimensional
subring containing `ℝ(D)` and `b ∉ A`, then `A ∩ b · A = {0}`. -/
lemma subring_inter_mul_eq_zero (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    (hNZD : I.toNARing.HasNoZeroDivisors) {A : Set R} (hA : I.toNARing.IsSubring A)
    (hRA : I.realAxis ⊆ A) (hAFD : I.IsSubringFiniteDim hAlg hA hRA)
    {b : R} (hb : b ∉ A) {x y : R} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : I.add x (I.mul b y) = I.zero) : x = I.zero ∧ y = I.zero := by
  let := I.realAxisField hAlg
  let := I.toNARing.toAddCommGroup
  let := I.realAxisModule hAlg
  let Asub := I.subringSubmodule hAlg hA hRA
  have : Module.Finite I.realAxis Asub := hAFD
  by_cases hy0 : y = I.zero
  · rw [hy0, I.toNARing.mul_zero, I.add_zero] at hxy
    exact ⟨hxy, hy0⟩
  · exfalso
    let ρ : Asub →ₗ[I.realAxis] Asub :=
      { toFun := fun a => ⟨I.mul a.1 y, hA.2.2.2.2 _ a.2 _ hy⟩
        map_add' := fun a₁ a₂ => Subtype.ext (I.right_distrib a₁.1 a₂.1 y)
        map_smul' := fun r a => Subtype.ext (centre_mul_assoc_left I.toNARing r.2.1 a.1 y) }
    have hρ_inj : Function.Injective ρ := by
      intro a₁ a₂ ha
      have h0 : I.mul (I.toNARing.sub a₁.1 a₂.1) y = I.zero := by
        rw [I.toNARing.sub_mul, I.toNARing.sub_eq_zero]
        exact congrArg Subtype.val ha
      rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h0 with h | h
      · exact Subtype.ext (I.toNARing.sub_eq_zero.mp h)
      · exact absurd h hy0
    have hρ_surj : Function.Surjective ρ := LinearMap.injective_iff_surjective.mp hρ_inj
    obtain ⟨β, hβ⟩ := hρ_surj ⟨I.toNARing.neg x, hA.2.2.1 _ hx⟩
    have hby : I.mul b y = I.toNARing.neg x := I.toNARing.neg_unique hxy
    have hβy : I.mul β.1 y = I.toNARing.neg x := congrArg Subtype.val hβ
    have h0 : I.mul (I.toNARing.sub b β.1) y = I.zero := by
      rw [I.toNARing.sub_mul, hby, hβy, I.toNARing.sub_eq_zero]
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h0 with h | h
    · exact hb (I.toNARing.sub_eq_zero.mp h ▸ β.2)
    · exact hy0 h

/-- Lemma 31.5.5: Let `D` be an involutive algebra without zero divisors, `R = ℝ(D)`, and `A`
be a proper finite-dimensional involutive subring of `D` containing `R`. If `D` is not Boolean
or `A` contains an element `a ≠ ā`, then there exists `d ∈ D \ A` with `d² ∈ R`, `d̄ = -d`,
`x · d̄ + d · x̄ = 0`, and `x · d = d · x̄` for all `x ∈ A`. -/
theorem exists_orth_elem (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    (hNZD : I.toNARing.HasNoZeroDivisors) {A : Set R} (hA : I.toNARing.IsSubring A)
    (hRA : I.realAxis ⊆ A) (hAne : A ≠ Set.univ) (hAFD : I.IsSubringFiniteDim hAlg hA hRA)
    (hcond : ¬ I.IsBoolean ∨ ∃ a ∈ A, I.inv a ≠ a) :
    ∃ d : R, d ∉ A ∧ I.mul d d ∈ I.realAxis ∧ I.inv d = I.toNARing.neg d ∧
      (∀ x ∈ A, I.add (I.mul x (I.inv d)) (I.mul d (I.inv x)) = I.zero) ∧
      (∀ x ∈ A, I.mul x d = I.mul d (I.inv x)) := by
  let := I.realAxisField hAlg
  let := I.toNARing.toAddCommGroup
  let := I.realAxisModule hAlg
  let Asub := I.subringSubmodule hAlg hA hRA
  have : Module.Finite I.realAxis Asub := hAFD
  obtain ⟨b, hb⟩ : ∃ b : R, b ∉ A := by
    by_contra hall
    push Not at hall
    exact hAne (Set.eq_univ_of_forall hall)
  let Lb : Asub →ₗ[I.realAxis] R :=
    { toFun := fun a => I.mul b a.1
      map_add' := fun a₁ a₂ => I.left_distrib b a₁.1 a₂.1
      map_smul' := fun r a => by
        change I.mul b (I.mul r.1 a.1) = I.mul r.1 (I.mul b a.1)
        rw [← centre_mul_assoc_mid I.toNARing r.2.1 b a.1,
          ← centre_mul_comm I.toNARing r.2.1 b,
          centre_mul_assoc_left I.toNARing r.2.1 b a.1] }
  have hLb_inj : Function.Injective Lb := by
    intro a₁ a₂ ha
    have h0 : I.mul b (I.toNARing.sub a₁.1 a₂.1) = I.zero := by
      rw [I.toNARing.mul_sub, I.toNARing.sub_eq_zero]; exact ha
    have hb0 : b ≠ I.zero := fun h => hb (h ▸ hA.1)
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h0 with h | h
    · exact absurd h hb0
    · exact Subtype.ext (I.toNARing.sub_eq_zero.mp h)
  let bA : Submodule I.realAxis R := LinearMap.range Lb
  have hdisj : Asub ⊓ bA = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxA, ⟨y, rfl⟩⟩
    have h0 : I.add (I.toNARing.neg (I.mul b y.1)) (I.mul b y.1) = I.zero :=
      I.toNARing.neg_add_cancel _
    have hnegA : I.toNARing.neg (I.mul b y.1) ∈ A := hA.2.2.1 _ hxA
    have hy0 := (I.subring_inter_mul_eq_zero hAlg hNZD hA hRA hAFD hb hnegA y.2 h0).2
    change I.mul b y.1 = I.zero
    rw [hy0, I.toNARing.mul_zero]
  let W : Submodule I.realAxis R := Asub ⊔ bA
  have : Module.Finite I.realAxis bA := Module.Finite.range Lb
  have : Module.Finite I.realAxis W := Submodule.finite_sup Asub bA
  let k := Module.finrank I.realAxis Asub
  have hfinW : Module.finrank I.realAxis W = k + k := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Asub bA
    rw [hdisj, finrank_bot, add_zero] at hsup
    have hbA : Module.finrank I.realAxis bA = k :=
      LinearMap.finrank_range_of_inj hLb_inj
    rw [show Module.finrank I.realAxis W =
      Module.finrank I.realAxis ↥(Asub ⊔ bA) from rfl, hsup, hbA]
  have hpair_mem : ∀ x y : R, I.add (I.mul x (I.inv y)) (I.mul y (I.inv x)) ∈ I.realAxis := by
    intro x y
    have h : I.add (I.mul x (I.inv y)) (I.mul y (I.inv x)) =
        I.trace (I.mul x (I.inv y)) := by
      simp only [trace, I.inv_mul, I.inv_inv]
    rw [h]
    exact I.trace_mem_realAxis _
  let e := Module.finBasis I.realAxis Asub
  let Φ : W →ₗ[I.realAxis] (Fin k → I.realAxis) :=
    { toFun := fun w i => ⟨I.add (I.mul (e i).1 (I.inv w.1)) (I.mul w.1 (I.inv (e i).1)),
        hpair_mem (e i).1 w.1⟩
      map_add' := fun w₁ w₂ => by
        ext i
        change I.add (I.mul (e i).1 (I.inv (I.add w₁.1 w₂.1)))
            (I.mul (I.add w₁.1 w₂.1) (I.inv (e i).1)) =
          I.add (I.add (I.mul (e i).1 (I.inv w₁.1)) (I.mul w₁.1 (I.inv (e i).1)))
            (I.add (I.mul (e i).1 (I.inv w₂.1)) (I.mul w₂.1 (I.inv (e i).1)))
        simp only [I.inv_add, I.left_distrib, I.right_distrib]
        change (I.mul (e i).1 (I.inv w₁.1) + I.mul (e i).1 (I.inv w₂.1)) +
            (I.mul w₁.1 (I.inv (e i).1) + I.mul w₂.1 (I.inv (e i).1)) =
          (I.mul (e i).1 (I.inv w₁.1) + I.mul w₁.1 (I.inv (e i).1)) +
            (I.mul (e i).1 (I.inv w₂.1) + I.mul w₂.1 (I.inv (e i).1))
        abel
      map_smul' := fun r w => by
        ext i
        change I.add (I.mul (e i).1 (I.inv (I.mul r.1 w.1)))
            (I.mul (I.mul r.1 w.1) (I.inv (e i).1)) =
          I.mul r.1 (I.add (I.mul (e i).1 (I.inv w.1)) (I.mul w.1 (I.inv (e i).1)))
        rw [I.inv_mul, r.2.2, I.left_distrib,
          ← centre_mul_assoc_right I.toNARing r.2.1 (e i).1 (I.inv w.1),
          ← centre_mul_comm I.toNARing r.2.1 (I.mul (e i).1 (I.inv w.1)),
          centre_mul_assoc_left I.toNARing r.2.1 w.1 (I.inv (e i).1)] }
  have hker_ge : k ≤ Module.finrank I.realAxis (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hrle : Module.finrank I.realAxis (LinearMap.range Φ) ≤ k := by
      calc Module.finrank I.realAxis (LinearMap.range Φ)
          ≤ Module.finrank I.realAxis (Fin k → I.realAxis) := Submodule.finrank_le _
        _ = k := Module.finrank_fin_fun I.realAxis
    omega
  let AsubW : Submodule I.realAxis W := Asub.comap W.subtype
  have hAsubW_fin : Module.finrank I.realAxis AsubW = k := by
    have heq : LinearMap.range (Asub.inclusion (le_sup_left : Asub ≤ W)) = AsubW := by
      ext ⟨x, hx⟩
      exact ⟨by rintro ⟨⟨a, ha⟩, h⟩; have hax : a = x :=
        congrArg Subtype.val h; subst hax; exact ha, fun hxA => ⟨⟨x, hxA⟩, rfl⟩⟩
    rw [← heq]
    exact LinearMap.finrank_range_of_inj (Submodule.inclusion_injective _)
  have hker_not_le : ¬ LinearMap.ker Φ ≤ AsubW := by
    intro hle
    have hkeq : LinearMap.ker Φ = AsubW :=
      Submodule.eq_of_le_of_finrank_le hle (by omega)
    have h1W : (⟨I.one, Submodule.mem_sup_left hA.2.1⟩ : W) ∈ LinearMap.ker Φ := by
      rw [hkeq]; exact hA.2.1
    have h1_orth : ∀ x : Asub,
        I.add (I.mul x.1 (I.inv I.one)) (I.mul I.one (I.inv x.1)) = I.zero := by
      intro x
      have hx : x ∈ Submodule.span I.realAxis (Set.range e) := by
        rw [e.span_eq]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        exact congrArg (fun f : Fin k → I.realAxis => (f i).1) h1W
      · change I.add (I.mul I.zero (I.inv I.one)) (I.mul I.one (I.inv I.zero)) = I.zero
        simp [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero]
      · intro u v _ _ hu hv
        change I.add (I.mul (I.add u.1 v.1) (I.inv I.one))
            (I.mul I.one (I.inv (I.add u.1 v.1))) = I.zero
        simp only [I.inv_add, I.left_distrib, I.right_distrib]
        calc (I.mul u.1 (I.inv I.one) + I.mul v.1 (I.inv I.one)) +
              (I.mul I.one (I.inv u.1) + I.mul I.one (I.inv v.1))
            = (I.mul u.1 (I.inv I.one) + I.mul I.one (I.inv u.1)) +
              (I.mul v.1 (I.inv I.one) + I.mul I.one (I.inv v.1)) := by abel
          _ = I.zero := by
              change I.add (I.add (I.mul u.1 (I.inv I.one)) (I.mul I.one (I.inv u.1)))
                (I.add (I.mul v.1 (I.inv I.one)) (I.mul I.one (I.inv v.1))) = I.zero
              rw [hu, hv, I.add_zero]
      · intro r u _ hu
        change I.add (I.mul (I.mul r.1 u.1) (I.inv I.one))
            (I.mul I.one (I.inv (I.mul r.1 u.1))) = I.zero
        rw [I.inv_mul, r.2.2, centre_mul_assoc_left I.toNARing r.2.1 u.1 (I.inv I.one),
          ← centre_mul_comm I.toNARing r.2.1 (I.inv u.1),
          ← centre_mul_assoc_mid I.toNARing r.2.1 I.one (I.inv u.1),
          ← centre_mul_comm I.toNARing r.2.1 I.one,
          centre_mul_assoc_left I.toNARing r.2.1 I.one (I.inv u.1),
          ← I.left_distrib, hu, I.toNARing.mul_zero]
    have hBool : I.IsBoolean := by
      rw [I.isBoolean_iff_one_add_one]
      have := h1_orth ⟨I.one, hA.2.1⟩
      simpa [I.inv_one, I.mul_one, I.one_mul] using this
    rcases hcond with hNB | ⟨a, haA, ha_inv⟩
    · exact hNB hBool
    · have := h1_orth ⟨a, haA⟩
      simp only [I.inv_one, I.mul_one, I.one_mul] at this
      exact ha_inv (I.toNARing.add_left_cancel (this.trans (hBool a).symm))
  obtain ⟨⟨d, hdW⟩, hdker, hdnotA⟩ : ∃ w : W, w ∈ LinearMap.ker Φ ∧ w ∉ AsubW :=
    IsConcreteLE.not_le_iff_exists.mp hker_not_le
  have hd_orth : ∀ x : Asub, I.add (I.mul x.1 (I.inv d)) (I.mul d (I.inv x.1)) = I.zero := by
    intro x
    have hx : x ∈ Submodule.span I.realAxis (Set.range e) := by
      rw [e.span_eq]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact congrArg (fun f : Fin k → I.realAxis => (f i).1) hdker
    · change I.add (I.mul I.zero (I.inv d)) (I.mul d (I.inv I.zero)) = I.zero
      simp [I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero]
    · intro u v _ _ hu hv
      change I.add (I.mul (I.add u.1 v.1) (I.inv d))
          (I.mul d (I.inv (I.add u.1 v.1))) = I.zero
      simp only [I.inv_add, I.left_distrib, I.right_distrib]
      calc (I.mul u.1 (I.inv d) + I.mul v.1 (I.inv d)) +
            (I.mul d (I.inv u.1) + I.mul d (I.inv v.1))
          = (I.mul u.1 (I.inv d) + I.mul d (I.inv u.1)) +
            (I.mul v.1 (I.inv d) + I.mul d (I.inv v.1)) := by abel
        _ = I.zero := by
            change I.add (I.add (I.mul u.1 (I.inv d)) (I.mul d (I.inv u.1)))
              (I.add (I.mul v.1 (I.inv d)) (I.mul d (I.inv v.1))) = I.zero
            rw [hu, hv, I.add_zero]
    · intro r u _ hu
      change I.add (I.mul (I.mul r.1 u.1) (I.inv d))
          (I.mul d (I.inv (I.mul r.1 u.1))) = I.zero
      rw [I.inv_mul, r.2.2, centre_mul_assoc_left I.toNARing r.2.1 u.1 (I.inv d),
        ← centre_mul_comm I.toNARing r.2.1 (I.inv u.1),
        ← centre_mul_assoc_mid I.toNARing r.2.1 d (I.inv u.1),
        ← centre_mul_comm I.toNARing r.2.1 d,
        centre_mul_assoc_left I.toNARing r.2.1 d (I.inv u.1),
        ← I.left_distrib, hu, I.toNARing.mul_zero]
  have hd_inv : I.inv d = I.toNARing.neg d := by
    have h1 := hd_orth ⟨I.one, hA.2.1⟩
    simp only [I.one_mul, I.inv_one, I.mul_one] at h1
    exact I.toNARing.neg_unique ((I.toNARing.add_comm _ _).trans h1)
  have hd_sq : I.mul d d ∈ I.realAxis := by
    have h : I.mul d d = I.toNARing.neg (I.norm d) := by
      rw [norm, hd_inv, I.toNARing.mul_neg]
      exact (neg_neg (I.mul d d)).symm
    rw [h]
    exact I.realAxis_isSubring.2.2.1 _ (I.norm_mem_realAxis d)
  refine ⟨d, hdnotA, hd_sq, hd_inv, fun x hx => hd_orth ⟨x, hx⟩, fun x hx => ?_⟩
  have h1 := hd_orth ⟨x, hx⟩
  rw [hd_inv, I.toNARing.mul_neg] at h1
  have h2 : I.toNARing.neg (I.mul x d) = I.toNARing.neg (I.mul d (I.inv x)) :=
    I.toNARing.neg_unique ((I.toNARing.add_comm _ _).trans h1)
  exact neg_injective h2

/-! ### Helper: Cayley-Dickson doubling inside an alternative division ring -/

/-- Helper: `A + d · A` inside an alternative division ring `D` is an involutive subring of
dimension `2 · dim(A)`, isomorphic as an involutive ring to `CD(A, d²)`. -/
lemma cd_doubling_subring (I : InvolutiveRing R) (hAlt : I.toNARing.IsAlt)
    (hDiv : I.toNARing.IsDivision) {A : Set R} (hA : I.toNARing.IsSubring A)
    (hAinv : ∀ x ∈ A, I.inv x ∈ A) (hRA : I.realAxis ⊆ A)
    (hAFD : I.IsSubringFiniteDim (I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv) hA hRA)
    {d : R} (hdA : d ∉ A) (hd_sq : I.mul d d ∈ I.realAxis) (hd_inv : I.inv d = I.toNARing.neg d)
    (hconj : ∀ x ∈ A, I.mul x d = I.mul d (I.inv x)) :
    let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv
    let IA := I.subringInvolutiveRing hA hAinv
    let z : A := ⟨I.mul d d, hRA hd_sq⟩
    let AdA : Set R := {w | ∃ x y : A, w = I.add x.1 (I.mul d y.1)}
    ∃ (hz : z ∈ IA.realAxis) (hAdA : I.toNARing.IsSubring AdA)
      (hAdA_inv : ∀ w ∈ AdA, I.inv w ∈ AdA) (hRAdA : I.realAxis ⊆ AdA),
      (IA.cd z hz).IsIso (I.subringInvolutiveRing hAdA hAdA_inv) ∧
      I.IsSubringFiniteDim hAlg hAdA hRAdA ∧
      I.subringFinrank hAlg hAdA hRAdA = 2 * I.subringFinrank hAlg hA hRA := by
  intro hAlg IA z AdA
  let := I.realAxisField hAlg
  let := I.toNARing.toAddCommGroup
  let := I.realAxisModule hAlg
  have hd0 : d ≠ I.zero := fun h => hdA (h ▸ hA.1)
  have hInv : I.toNARing.IsInvertible := (hAlt.division_tfae.out 1 3).mp hDiv
  have hzN : z ∈ IA.toNARing.nucleus := fun a b =>
    ⟨(IA.toNARing.assoc_eq_zero_iff _ _ _).mpr
        (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp (hd_sq.1.1 a.1 b.1).1)),
     (IA.toNARing.assoc_eq_zero_iff _ _ _).mpr
        (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp (hd_sq.1.1 a.1 b.1).2.1)),
     (IA.toNARing.assoc_eq_zero_iff _ _ _).mpr
        (Subtype.ext ((I.toNARing.assoc_eq_zero_iff _ _ _).mp (hd_sq.1.1 a.1 b.1).2.2))⟩
  have hdisj : ∀ x y : A, I.add x.1 (I.mul d y.1) = I.zero → x.1 = I.zero ∧ y.1 = I.zero :=
    fun x y hxy => I.subring_inter_mul_eq_zero hAlg hDiv.hasNoZeroDivisors hA hRA hAFD hdA
      x.2 y.2 hxy
  obtain ⟨hz, hid1, hid2, hid3, hAdA, _, _, _⟩ :=
    cd_embed_in_alt I.toNARing hAlt hA IA rfl (hInv d hd0) (hRA hd_sq) hzN
      (fun x => hconj x.1 x.2) hdisj
  have hAdA_inv : ∀ w ∈ AdA, I.inv w ∈ AdA := by
    rintro _ ⟨x, y, rfl⟩
    refine ⟨⟨I.inv x.1, hAinv x.1 x.2⟩, ⟨I.toNARing.neg y.1, hA.2.2.1 y.1 y.2⟩, ?_⟩
    rw [I.inv_add, I.inv_mul, hd_inv, I.toNARing.mul_neg, hconj (I.inv y.1) (hAinv y.1 y.2),
      I.inv_inv, I.toNARing.mul_neg]
  have hRAdA : I.realAxis ⊆ AdA := fun r hr =>
    ⟨⟨r, hRA hr⟩, ⟨I.zero, hA.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
  -- Build the involutive-ring isomorphism F : CD(A, z) ≃ AdA
  let fFun : A × A → AdA := fun p => ⟨I.add p.1.1 (I.mul d p.2.1), ⟨p.1, p.2, rfl⟩⟩
  have hf_inj : Function.Injective fFun := by
    intro p q hpq
    have hval : I.add p.1.1 (I.mul d p.2.1) = I.add q.1.1 (I.mul d q.2.1) :=
      congrArg Subtype.val hpq
    have hsub : I.add (I.toNARing.sub p.1.1 q.1.1) (I.mul d (I.toNARing.sub p.2.1 q.2.1)) =
        I.zero := by
      rw [I.toNARing.mul_sub]
      change (p.1.1 - q.1.1) + (I.mul d p.2.1 - I.mul d q.2.1) = 0
      have h0 : (p.1.1 + I.mul d p.2.1) - (q.1.1 + I.mul d q.2.1) = 0 := sub_eq_zero.mpr hval
      calc (p.1.1 - q.1.1) + (I.mul d p.2.1 - I.mul d q.2.1)
          = (p.1.1 + I.mul d p.2.1) - (q.1.1 + I.mul d q.2.1) := by abel
        _ = 0 := h0
    obtain ⟨h1, h2⟩ := hdisj ⟨_, hA.2.2.2.1 _ p.1.2 _ (hA.2.2.1 _ q.1.2)⟩
      ⟨_, hA.2.2.2.1 _ p.2.2 _ (hA.2.2.1 _ q.2.2)⟩ hsub
    exact Prod.ext (Subtype.ext (I.toNARing.sub_eq_zero.mp h1))
      (Subtype.ext (I.toNARing.sub_eq_zero.mp h2))
  have hf_surj : Function.Surjective fFun := by
    rintro ⟨w, x, y, rfl⟩; exact ⟨(x, y), rfl⟩
  let F : (A × A) ≃ AdA := Equiv.ofBijective fFun ⟨hf_inj, hf_surj⟩
  have hIso : (IA.cd z hz).IsIso (I.subringInvolutiveRing hAdA hAdA_inv) := by
    refine ⟨F, ?_, ?_, ?_⟩
    · intro p q
      apply Subtype.ext
      change I.add (I.add p.1.1 q.1.1) (I.mul d (I.add p.2.1 q.2.1)) =
        I.add (I.add p.1.1 (I.mul d p.2.1)) (I.add q.1.1 (I.mul d q.2.1))
      rw [I.left_distrib]
      change (p.1.1 + q.1.1) + (I.mul d p.2.1 + I.mul d q.2.1) =
        (p.1.1 + I.mul d p.2.1) + (q.1.1 + I.mul d q.2.1)
      abel
    · intro p q
      apply Subtype.ext
      change I.add (I.add (I.mul p.1.1 q.1.1) (I.mul (I.mul d d) (I.mul q.2.1 (I.inv p.2.1))))
          (I.mul d (I.add (I.mul (I.inv p.1.1) q.2.1) (I.mul q.1.1 p.2.1))) =
        I.mul (I.add p.1.1 (I.mul d p.2.1)) (I.add q.1.1 (I.mul d q.2.1))
      rw [I.left_distrib, I.right_distrib, I.left_distrib, I.left_distrib, hid1, hid2, hid3]
      change (I.mul p.1.1 q.1.1 + I.mul (I.mul d d) (I.mul q.2.1 (I.inv p.2.1))) +
          (I.mul d (I.mul (I.inv p.1.1) q.2.1) + I.mul d (I.mul q.1.1 p.2.1)) =
        (I.mul p.1.1 q.1.1 + I.mul d (I.mul (I.inv p.1.1) q.2.1)) +
          (I.mul d (I.mul q.1.1 p.2.1) + I.mul (I.mul d d) (I.mul q.2.1 (I.inv p.2.1)))
      abel
    · intro p
      apply Subtype.ext
      have hneg_sub : (IA.toNARing.neg p.2).1 = I.toNARing.neg p.2.1 :=
        I.toNARing.neg_unique (congrArg Subtype.val (IA.toNARing.add_neg_cancel p.2))
      change I.add (I.inv p.1.1) (I.mul d (IA.toNARing.neg p.2).1) =
        I.inv (I.add p.1.1 (I.mul d p.2.1))
      rw [hneg_sub, I.inv_add, I.inv_mul, hd_inv, I.toNARing.mul_neg, I.toNARing.mul_neg,
        hconj (I.inv p.2.1) (hAinv p.2.1 p.2.2), I.inv_inv]
  -- Dimension of AdA = 2 * dim(A)
  let Asub := I.subringSubmodule hAlg hA hRA
  let AdAsub := I.subringSubmodule hAlg hAdA hRAdA
  have : Module.Finite I.realAxis Asub := hAFD
  let Ld : Asub →ₗ[I.realAxis] R :=
    { toFun := fun a => I.mul d a.1
      map_add' := fun a₁ a₂ => I.left_distrib d a₁.1 a₂.1
      map_smul' := fun r a => by
        change I.mul d (I.mul r.1 a.1) = I.mul r.1 (I.mul d a.1)
        rw [← centre_mul_assoc_mid I.toNARing r.2.1 d a.1,
          ← centre_mul_comm I.toNARing r.2.1 d,
          centre_mul_assoc_left I.toNARing r.2.1 d a.1] }
  have hLd_inj : Function.Injective Ld := by
    intro a₁ a₂ ha
    have h0 : I.mul d (I.toNARing.sub a₁.1 a₂.1) = I.zero := by
      rw [I.toNARing.mul_sub, I.toNARing.sub_eq_zero]; exact ha
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hDiv.hasNoZeroDivisors) _ _ h0 with h | h
    · exact absurd h hd0
    · exact Subtype.ext (I.toNARing.sub_eq_zero.mp h)
  have hAdA_eq : AdAsub = Asub ⊔ LinearMap.range Ld := by
    ext w
    simp only [Submodule.mem_sup, LinearMap.mem_range]
    constructor
    · rintro ⟨x, y, rfl⟩
      exact ⟨x.1, x.2, I.mul d y.1, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨x, hx, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨⟨x, hx⟩, y, rfl⟩
  have hdisj_sub : Asub ⊓ LinearMap.range Ld = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxA, ⟨y, rfl⟩⟩
    have h0 : I.add (I.toNARing.neg (I.mul d y.1)) (I.mul d y.1) = I.zero :=
      I.toNARing.neg_add_cancel _
    have hy0 := (hdisj ⟨_, hA.2.2.1 _ hxA⟩ y h0).2
    change I.mul d y.1 = I.zero
    rw [hy0, I.toNARing.mul_zero]
  have : Module.Finite I.realAxis (LinearMap.range Ld) := Module.Finite.range Ld
  have hFD_AdA : Module.Finite I.realAxis AdAsub := by
    rw [hAdA_eq]; exact Submodule.finite_sup Asub (LinearMap.range Ld)
  have hfin_AdA : Module.finrank I.realAxis AdAsub = 2 * Module.finrank I.realAxis Asub := by
    rw [hAdA_eq]
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq Asub (LinearMap.range Ld)
    rw [hdisj_sub, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hLd_inj] at hsup
    omega
  exact ⟨hz, hAdA, hAdA_inv, hRAdA, hIso, hFD_AdA, hfin_AdA⟩

/-! ### Helper: `ℝ(D) + c · ℝ(D)` as a 2-dimensional complex subfield -/

/-- Helper: for any `c ∈ D \ ℝ(D)` in an involutive alternative division ring `D`,
`C = ℝ(D) + c · ℝ(D)` is a 2-dimensional commutative associative involutive division subring
with non-trivial involution if `c̄ ≠ c`. -/
lemma adjSubring_realAxis_props (I : InvolutiveRing R) (hAlt : I.toNARing.IsAlt)
    (hDiv : I.toNARing.IsDivision) {c : R} (hc : c ∉ I.realAxis) :
    let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv
    let C := I.adjSubring I.realAxis c
    ∃ (hC : I.toNARing.IsSubring C) (hCinv : ∀ x ∈ C, I.inv x ∈ C) (hRC : I.realAxis ⊆ C),
      (I.subringInvolutiveRing hC hCinv).toNARing.IsDivision ∧
      (I.subringInvolutiveRing hC hCinv).toNARing.IsComm ∧
      (I.subringInvolutiveRing hC hCinv).toNARing.IsAssoc ∧
      I.IsSubringFiniteDim hAlg hC hRC ∧
      I.subringFinrank hAlg hC hRC = 2 := by
  intro hAlg C
  let := I.realAxisField hAlg
  let := I.toNARing.toAddCommGroup
  let := I.realAxisModule hAlg
  have hC : I.toNARing.IsSubring C :=
    I.adjSubring_isSubring I.realAxis_isSubring (fun _ h => h.1) subset_rfl c
  have hCinv : ∀ x ∈ C, I.inv x ∈ C := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨I.add a (I.mul b (I.trace c)),
      I.realAxis_isSubring.2.2.2.1 _ ha _
        (I.realAxis_isSubring.2.2.2.2 _ hb _ (I.trace_mem_realAxis c)),
      I.toNARing.neg b, I.realAxis_isSubring.2.2.1 _ hb, ?_⟩
    rw [I.inv_add, I.inv_mul, ha.2, hb.2, I.inv_eq_sub_trace c, I.toNARing.mul_sub,
      centre_mul_comm I.toNARing hb.1 c, I.toNARing.mul_neg]
    change a + (I.mul b (I.trace c) - I.mul c b) = (a + I.mul b (I.trace c)) + -I.mul c b
    abel
  have hRC : I.realAxis ⊆ C := fun r hr =>
    ⟨r, hr, I.zero, I.realAxis_isSubring.1, by rw [I.toNARing.mul_zero, I.add_zero]⟩
  have hNinv : ∀ y : R, y ≠ I.zero → ∃ u ∈ I.realAxis, I.mul u (I.norm y) = I.one := by
    intro y hy
    have hny : I.norm y ≠ I.zero :=
      I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors y hy
    have hnyR : (⟨I.norm y, I.norm_mem_realAxis y⟩ : I.realAxis) ≠
        (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
      fun h => hny (congrArg Subtype.val h)
    obtain ⟨u, hu, _⟩ := (hAlg ⟨I.norm y, I.norm_mem_realAxis y⟩ hnyR
      (I.toNARing.subringNARing I.realAxis_isSubring).one).2
    exact ⟨u.1, u.2, congrArg Subtype.val hu⟩
  have hCdiv : (I.subringInvolutiveRing hC hCinv).toNARing.IsDivision :=
    (I.adjSubring_isDivision_and_isIntAssoc I.realAxis_isSubring
      (fun _ h => h.1) subset_rfl hNinv).1 c
  have hCcomm : (I.subringInvolutiveRing hC hCinv).toNARing.IsComm :=
    I.adjSubring_isComm I.realAxis_isSubring (fun _ h => h.1) subset_rfl c
  have hCassoc : (I.subringInvolutiveRing hC hCinv).toNARing.IsAssoc :=
    I.adjSubring_isAssoc I.realAxis_isSubring (fun _ h => h.1) subset_rfl c
  -- Basis {1, c} for C over ℝ(D)
  let Csub := I.subringSubmodule hAlg hC hRC
  let f : (Fin 2 → I.realAxis) →ₗ[I.realAxis] Csub :=
    { toFun := fun v => ⟨I.add (v 0).1 (I.mul c (v 1).1), ⟨(v 0).1, (v 0).2, (v 1).1, (v 1).2, rfl⟩⟩
      map_add' := fun v w => by
        apply Subtype.ext
        change I.add (I.add (v 0).1 (w 0).1) (I.mul c (I.add (v 1).1 (w 1).1)) =
          I.add (I.add (v 0).1 (I.mul c (v 1).1)) (I.add (w 0).1 (I.mul c (w 1).1))
        rw [I.left_distrib]
        change ((v 0).1 + (w 0).1) + (I.mul c (v 1).1 + I.mul c (w 1).1) =
          ((v 0).1 + I.mul c (v 1).1) + ((w 0).1 + I.mul c (w 1).1)
        abel
      map_smul' := fun r v => by
        apply Subtype.ext
        change I.add (I.mul r.1 (v 0).1) (I.mul c (I.mul r.1 (v 1).1)) =
          I.mul r.1 (I.add (v 0).1 (I.mul c (v 1).1))
        rw [I.left_distrib, ← centre_mul_assoc_mid I.toNARing r.2.1 c (v 1).1,
          ← centre_mul_comm I.toNARing r.2.1 c, centre_mul_assoc_left I.toNARing r.2.1 c (v 1).1] }
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro v w hvw
      have hval : I.add (v 0).1 (I.mul c (v 1).1) = I.add (w 0).1 (I.mul c (w 1).1) :=
        congrArg Subtype.val hvw
      have h0 : I.add (I.toNARing.sub (v 0).1 (w 0).1)
          (I.mul c (I.toNARing.sub (v 1).1 (w 1).1)) = I.zero := by
        rw [I.toNARing.mul_sub]
        change ((v 0).1 - (w 0).1) + (I.mul c (v 1).1 - I.mul c (w 1).1) = 0
        have h' : ((v 0).1 + I.mul c (v 1).1) - ((w 0).1 + I.mul c (w 1).1) = 0 :=
          sub_eq_zero.mpr hval
        calc ((v 0).1 - (w 0).1) + (I.mul c (v 1).1 - I.mul c (w 1).1)
            = ((v 0).1 + I.mul c (v 1).1) - ((w 0).1 + I.mul c (w 1).1) := by abel
          _ = 0 := h'
      have h1 : I.toNARing.sub (v 1).1 (w 1).1 = I.zero := by
        by_contra hne
        have hR : I.toNARing.sub (v 1).1 (w 1).1 ∈ I.realAxis :=
          I.realAxis_isSubring.2.2.2.1 _ (v 1).2 _ (I.realAxis_isSubring.2.2.1 _ (w 1).2)
        have hR_ne : (⟨_, hR⟩ : I.realAxis) ≠
            (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
          fun h => hne (congrArg Subtype.val h)
        obtain ⟨u, hu, _⟩ := (hAlg ⟨_, hR⟩ hR_ne
          (I.toNARing.subringNARing I.realAxis_isSubring).one).1
        have hu_eq : I.mul (I.toNARing.sub (v 1).1 (w 1).1) u.1 = I.one := congrArg Subtype.val hu
        have hc_eq : c = I.mul (I.toNARing.neg (I.toNARing.sub (v 0).1 (w 0).1)) u.1 := by
          have hcm : I.mul c (I.toNARing.sub (v 1).1 (w 1).1) =
              I.toNARing.neg (I.toNARing.sub (v 0).1 (w 0).1) := I.toNARing.neg_unique h0
          calc c = I.mul c I.one := (I.mul_one c).symm
            _ = I.mul c (I.mul (I.toNARing.sub (v 1).1 (w 1).1) u.1) := by rw [hu_eq]
            _ = I.mul (I.mul c (I.toNARing.sub (v 1).1 (w 1).1)) u.1 :=
                (centre_mul_assoc_right I.toNARing u.2.1 c _).symm
            _ = I.mul (I.toNARing.neg (I.toNARing.sub (v 0).1 (w 0).1)) u.1 := by rw [hcm]
        apply hc
        rw [hc_eq]
        exact I.realAxis_isSubring.2.2.2.2 _
          (I.realAxis_isSubring.2.2.1 _
            (I.realAxis_isSubring.2.2.2.1 _ (v 0).2 _ (I.realAxis_isSubring.2.2.1 _ (w 0).2))) _ u.2
      rw [h1, I.toNARing.mul_zero, I.add_zero] at h0
      ext i
      fin_cases i
      · exact I.toNARing.sub_eq_zero.mp h0
      · exact I.toNARing.sub_eq_zero.mp h1
    · rintro ⟨_, a, ha, b, hb, rfl⟩
      exact ⟨fun i => if i = 0 then ⟨a, ha⟩ else ⟨b, hb⟩, Subtype.ext rfl⟩
  let eC : (Fin 2 → I.realAxis) ≃ₗ[I.realAxis] Csub := LinearEquiv.ofBijective f hf_bij
  have hCFD : Module.Finite I.realAxis Csub := Module.Finite.equiv eC
  have hCfin : Module.finrank I.realAxis Csub = 2 := by
    rw [← eC.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hC, hCinv, hRC, hCdiv, hCcomm, hCassoc, hCFD, hCfin⟩

/-! ### Theorem 31.5.6: Cayley-Dickson classification -/

/-- Helper: `ℝ(D)` has `ℝ(D)`-dimension 1 as a submodule of `D`. -/
lemma realAxisSubmodule_finrank (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) :
    I.IsSubringFiniteDim hAlg I.realAxis_isSubring subset_rfl ∧
    I.subringFinrank hAlg I.realAxis_isSubring subset_rfl = 1 := by
  let := I.realAxisField hAlg
  let := I.toNARing.toAddCommGroup
  let := I.realAxisModule hAlg
  let Rsub := I.subringSubmodule hAlg I.realAxis_isSubring subset_rfl
  let eR : I.realAxis ≃ₗ[I.realAxis] Rsub :=
    { toFun := fun r => ⟨r.1, r.2⟩
      invFun := fun r => ⟨r.1, r.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨Module.Finite.equiv eR, by
    change Module.finrank I.realAxis Rsub = 1
    rw [← eR.finrank_eq, Module.finrank_self]⟩

/-- Helper: if a submodule `Asub` equals `⊤`, then `R` is finite-dimensional with the same
`finrank`. -/
lemma finrank_eq_of_subring_eq_univ (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)
    {A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A)
    (hAFD : I.IsSubringFiniteDim hAlg hA hRA)
    (hAuniv : A = Set.univ) :
    I.IsFiniteDim hAlg ∧
    @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) =
    I.subringFinrank hAlg hA hRA := by
  let := I.realAxisField hAlg
  let := I.toNARing.toAddCommGroup
  let := I.realAxisModule hAlg
  let Asub := I.subringSubmodule hAlg hA hRA
  have : Module.Finite I.realAxis Asub := hAFD
  have htop : Asub = ⊤ := by ext x; simp [Asub, subringSubmodule, hAuniv]
  let e : Asub ≃ₗ[I.realAxis] R := (LinearEquiv.ofEq Asub ⊤ htop).trans Submodule.topEquiv
  exact ⟨Module.Finite.equiv e, e.finrank_eq.symm⟩

/-- Helper: if `S = Set.univ`, `I.subringInvolutiveRing hS hSinv` is isomorphic to `I`. -/
lemma subringInvolutiveRing_iso_self (I : InvolutiveRing R) {S : Set R}
    (hS : I.toNARing.IsSubring S) (hSinv : ∀ x ∈ S, I.inv x ∈ S) (hSuniv : S = Set.univ) :
    (I.subringInvolutiveRing hS hSinv).IsIso I := by
  let F : S ≃ R :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hSuniv ▸ Set.mem_univ x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨F, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Helper: `IsIso` is transitive. -/
lemma IsIso.trans {S T : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}
    {K : InvolutiveRing T} (h1 : I.IsIso J) (h2 : J.IsIso K) : I.IsIso K := by
  obtain ⟨F, hFa, hFm, hFi⟩ := h1
  obtain ⟨G, hGa, hGm, hGi⟩ := h2
  exact ⟨F.trans G, fun x y => by simp [hFa, hGa], fun x y => by simp [hFm, hGm],
    fun x => by simp [hFi, hGi]⟩

/-- Helper: `IsIso` preserves commutativity, associativity, and alternativity. -/
lemma IsIso.isComm_iff {S : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}
    (h : I.IsIso J) : I.toNARing.IsComm ↔ J.toNARing.IsComm := by
  obtain ⟨F, _, hFm, _⟩ := h
  constructor
  · intro hC x y
    have := hC (F.symm x) (F.symm y)
    have h1 := congrArg F this
    simpa [hFm] using h1
  · intro hC x y
    exact F.injective (by rw [hFm, hFm, hC])

lemma IsIso.isAssoc_iff {S : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}
    (h : I.IsIso J) : I.toNARing.IsAssoc ↔ J.toNARing.IsAssoc := by
  obtain ⟨F, _, hFm, _⟩ := h
  constructor
  · intro hA x y z
    have := hA (F.symm x) (F.symm y) (F.symm z)
    have h1 := congrArg F this
    simpa [hFm] using h1
  · intro hA x y z
    exact F.injective (by rw [hFm, hFm, hFm, hFm, hA])

lemma IsIso.isAlt_iff {S : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}
    (h : I.IsIso J) : I.toNARing.IsAlt ↔ J.toNARing.IsAlt := by
  obtain ⟨F, _, hFm, _⟩ := h
  constructor
  · intro hA
    refine ⟨fun x y => ?_, fun x y => ?_⟩
    · have h1 := congrArg F (hA.1 (F.symm x) (F.symm y))
      simpa [hFm] using h1
    · have h1 := congrArg F (hA.2 (F.symm x) (F.symm y))
      simpa [hFm] using h1
  · intro hA
    refine ⟨fun x y => F.injective (by rw [hFm, hFm, hFm, hFm, hA.1]),
      fun x y => F.injective (by rw [hFm, hFm, hFm, hFm, hA.2])⟩

/-- Theorem 31.5.6 (1): If `D` is a complex field, then `dim_R(D) = 2`, and if `D` is not
Boolean, `D` is isomorphic to a Cayley-Dickson extension of its real axis `ℝ(D)`. -/
theorem classification_complex (I : InvolutiveRing R) (hC : I.IsComplexField) :
    let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hC.2.2.1.isAltOp hC.1
    I.IsFiniteDim hAlg ∧
    @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 2 ∧
    (¬ I.IsBoolean →
      let IR := I.subringInvolutiveRing I.realAxis_isSubring (fun _ h => h.2.symm ▸ h)
      ∃ (z : I.realAxis) (hz : z ∈ IR.realAxis), (IR.cd z hz).IsIso I) := by
  intro hAlg
  have hAlt : I.toNARing.IsAlt := hC.2.2.1.isAltOp
  obtain ⟨c, hc_inv⟩ : ∃ c : R, I.inv c ≠ c := by
    by_contra hall; push Not at hall; exact hC.2.2.2 hall
  have hc_notR : c ∉ I.realAxis := fun h => hc_inv h.2
  obtain ⟨hCsub, hCinv, hRC, _, _, _, hCFD, hCfin⟩ :=
    I.adjSubring_realAxis_props hAlt hC.1 hc_notR
  have hc_mem : c ∈ I.adjSubring I.realAxis c :=
    ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
      by rw [I.mul_one, I.zero_add]⟩
  have hC_univ : I.adjSubring I.realAxis c = Set.univ := by
    by_contra hne
    obtain ⟨q, hqC, hq_sq, hq_inv, _, hq_conj⟩ :=
      I.exists_orth_elem hAlg hC.1.hasNoZeroDivisors hCsub hRC hne hCFD
        (Or.inr ⟨c, hc_mem, hc_inv⟩)
    obtain ⟨hz, hCqC, hCqC_inv, _, hIso, _, _⟩ :=
      I.cd_doubling_subring hAlt hC.1 hCsub hCinv hRC hCFD hqC hq_sq hq_inv hq_conj
    have hCqC_comm : (I.subringInvolutiveRing hCqC hCqC_inv).toNARing.IsComm :=
      fun x y => Subtype.ext (hC.2.1 x.1 y.1)
    have hCD_comm := (hIso.isComm_iff).mpr hCqC_comm
    have hTriv := (I.subringInvolutiveRing hCsub hCinv).cd_isComm_iff hz |>.mp hCD_comm
    exact hc_inv (congrArg Subtype.val (hTriv ⟨c, hc_mem⟩))
  obtain ⟨hFD, hfin⟩ := I.finrank_eq_of_subring_eq_univ hAlg hCsub hRC hCFD hC_univ
  refine ⟨hFD, hfin.trans hCfin, fun hNB => ?_⟩
  have hR_ne : I.realAxis ≠ Set.univ := fun h => hc_notR (h ▸ Set.mem_univ c)
  have hRFD := (I.realAxisSubmodule_finrank hAlg).1
  have hRfin := (I.realAxisSubmodule_finrank hAlg).2
  obtain ⟨d, hdR, hd_sq, hd_inv, _, hd_conj⟩ :=
    I.exists_orth_elem hAlg hC.1.hasNoZeroDivisors I.realAxis_isSubring subset_rfl hR_ne hRFD
      (Or.inl hNB)
  obtain ⟨hz, hRdR, hRdR_inv, hRRdR, hIso, hFD_RdR, hfin_RdR⟩ :=
    I.cd_doubling_subring hAlt hC.1 I.realAxis_isSubring (fun _ h => h.2.symm ▸ h) subset_rfl
      hRFD hdR hd_sq hd_inv hd_conj
  have hRdR_univ : {w | ∃ x y : I.realAxis, w = I.add x.1 (I.mul d y.1)} = Set.univ := by
    let := I.realAxisField hAlg
    let := I.toNARing.toAddCommGroup
    let := I.realAxisModule hAlg
    have : Module.Finite I.realAxis R := hFD
    have htop : I.subringSubmodule hAlg hRdR hRRdR = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change I.subringFinrank hAlg hRdR hRRdR = Module.finrank I.realAxis R
        rw [hfin_RdR, hRfin, hfin, hCfin])
    ext w
    simp only [Set.mem_univ, iff_true]
    have : w ∈ I.subringSubmodule hAlg hRdR hRRdR := by rw [htop]; trivial
    exact this
  exact ⟨⟨I.mul d d, hd_sq⟩, hz,
    hIso.trans (I.subringInvolutiveRing_iso_self hRdR hRdR_inv hRdR_univ)⟩

/-- Theorem 31.5.6 (2): If `D` is a quaternion corps, then `dim_R(D) = 4` and `D` is isomorphic
to a Cayley-Dickson extension of some complex subfield `C`. -/
theorem classification_quaternion (I : InvolutiveRing R) (hQ : I.IsQuaternionCorps) :
    let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hQ.2.2.isAltOp hQ.1
    I.IsFiniteDim hAlg ∧
    @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 4 ∧
    ∃ (C : Set R) (hC : I.toNARing.IsSubring C) (hCinv : ∀ x ∈ C, I.inv x ∈ C),
      (I.subringInvolutiveRing hC hCinv).IsComplexField ∧
      ∃ (z : C) (hz : z ∈ (I.subringInvolutiveRing hC hCinv).realAxis),
        ((I.subringInvolutiveRing hC hCinv).cd z hz).IsIso I := by
  intro hAlg
  have hAlt : I.toNARing.IsAlt := hQ.2.2.isAltOp
  have hNotTriv : ¬ I.HasTrivialInv := fun hTriv =>
    hQ.2.1 (IsRealField.isComm ⟨hQ.1, hQ.2.2, hTriv⟩)
  obtain ⟨c, hc_inv⟩ : ∃ c : R, I.inv c ≠ c := by
    by_contra hall; push Not at hall; exact hNotTriv hall
  have hc_notR : c ∉ I.realAxis := fun h => hc_inv h.2
  obtain ⟨hCsub, hCinv, hRC, hCdiv, hCcomm, hCassoc, hCFD, hCfin⟩ :=
    I.adjSubring_realAxis_props hAlt hQ.1 hc_notR
  have hc_mem : c ∈ I.adjSubring I.realAxis c :=
    ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
      by rw [I.mul_one, I.zero_add]⟩
  have hC_complex : (I.subringInvolutiveRing hCsub hCinv).IsComplexField :=
    ⟨hCdiv, hCcomm, hCassoc, fun hT => hc_inv (congrArg Subtype.val (hT ⟨c, hc_mem⟩))⟩
  have hC_ne : I.adjSubring I.realAxis c ≠ Set.univ := by
    intro huniv
    apply hQ.2.1
    intro x y
    exact congrArg Subtype.val
      (hCcomm ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩)
  obtain ⟨q, hqC, hq_sq, hq_inv, _, hq_conj⟩ :=
    I.exists_orth_elem hAlg hQ.1.hasNoZeroDivisors hCsub hRC hC_ne hCFD
      (Or.inr ⟨c, hc_mem, hc_inv⟩)
  obtain ⟨hz, hQsub, hQinv, hRQ, hIsoQ, hQFD, hQfin⟩ :=
    I.cd_doubling_subring hAlt hQ.1 hCsub hCinv hRC hCFD hqC hq_sq hq_inv hq_conj
  have hQ_notComm : ¬ (I.subringInvolutiveRing hQsub hQinv).toNARing.IsComm := by
    intro hComm
    have hCD_comm := (hIsoQ.isComm_iff).mpr hComm
    have hTriv := ((I.subringInvolutiveRing hCsub hCinv).cd_isComm_iff hz).mp hCD_comm
    exact hc_inv (congrArg Subtype.val (hTriv ⟨c, hc_mem⟩))
  have hQ_univ : {w | ∃ x y : I.adjSubring I.realAxis c, w = I.add x.1 (I.mul q y.1)} =
      Set.univ := by
    by_contra hne
    have hc_in_Q : c ∈ {w | ∃ x y : I.adjSubring I.realAxis c, w = I.add x.1 (I.mul q y.1)} :=
      ⟨⟨c, hc_mem⟩, ⟨I.zero, hCsub.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
    obtain ⟨p, hpQ, hp_sq, hp_inv, _, hp_conj⟩ :=
      I.exists_orth_elem hAlg hQ.1.hasNoZeroDivisors hQsub hRQ hne hQFD
        (Or.inr ⟨c, hc_in_Q, hc_inv⟩)
    obtain ⟨hzp, hQpQ, hQpQ_inv, _, hIsoP, _, _⟩ :=
      I.cd_doubling_subring hAlt hQ.1 hQsub hQinv hRQ hQFD hpQ hp_sq hp_inv hp_conj
    have hQpQ_assoc : (I.subringInvolutiveRing hQpQ hQpQ_inv).toNARing.IsAssoc :=
      fun x y z => Subtype.ext (hQ.2.2 x.1 y.1 z.1)
    have hCD_assoc := (hIsoP.isAssoc_iff).mpr hQpQ_assoc
    exact hQ_notComm (((I.subringInvolutiveRing hQsub hQinv).cd_isAssoc_iff hzp).mp hCD_assoc).2
  obtain ⟨hFD, hfin⟩ := I.finrank_eq_of_subring_eq_univ hAlg hQsub hRQ hQFD hQ_univ
  refine ⟨hFD, by rw [hfin, hQfin, hCfin], I.adjSubring I.realAxis c, hCsub, hCinv, hC_complex,
    ⟨I.mul q q, hRC hq_sq⟩, hz, hIsoQ.trans (I.subringInvolutiveRing_iso_self hQsub hQinv hQ_univ)⟩

/-- Theorem 31.5.6 (3): If `D` is an octonion algebra, then `dim_R(D) = 8` and `D` is isomorphic
to a Cayley-Dickson extension of some quaternion subcorps `Q`. -/
theorem classification_octonion (I : InvolutiveRing R) (hO : I.IsOctonionAlgebra) :
    let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hO.2.2 hO.1
    I.IsFiniteDim hAlg ∧
    @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 8 ∧
    ∃ (Q : Set R) (hQ : I.toNARing.IsSubring Q) (hQinv : ∀ x ∈ Q, I.inv x ∈ Q),
      (I.subringInvolutiveRing hQ hQinv).IsQuaternionCorps ∧
      ∃ (z : Q) (hz : z ∈ (I.subringInvolutiveRing hQ hQinv).realAxis),
        ((I.subringInvolutiveRing hQ hQinv).cd z hz).IsIso I := by
  intro hAlg
  have hNotComm : ¬ I.toNARing.IsComm := fun hC =>
    hO.2.1 (hC.isAssoc_of_isDivision hO.2.2 hO.1)
  have hNotTriv : ¬ I.HasTrivialInv := fun hTriv => by
    apply hNotComm
    intro x y
    calc I.mul x y = I.inv (I.mul x y) := (hTriv _).symm
      _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
      _ = I.mul y x := by rw [hTriv, hTriv]
  obtain ⟨c, hc_inv⟩ : ∃ c : R, I.inv c ≠ c := by
    by_contra hall; push Not at hall; exact hNotTriv hall
  have hc_notR : c ∉ I.realAxis := fun h => hc_inv h.2
  obtain ⟨hCsub, hCinv, hRC, hCdiv, hCcomm, hCassoc, hCFD, hCfin⟩ :=
    I.adjSubring_realAxis_props hO.2.2 hO.1 hc_notR
  have hc_mem : c ∈ I.adjSubring I.realAxis c :=
    ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
      by rw [I.mul_one, I.zero_add]⟩
  have hC_ne : I.adjSubring I.realAxis c ≠ Set.univ := fun huniv =>
    hNotComm (fun x y => congrArg Subtype.val
      (hCcomm ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩))
  obtain ⟨q, hqC, hq_sq, hq_inv, _, hq_conj⟩ :=
    I.exists_orth_elem hAlg hO.1.hasNoZeroDivisors hCsub hRC hC_ne hCFD
      (Or.inr ⟨c, hc_mem, hc_inv⟩)
  obtain ⟨hzq, hQsub, hQinv, hRQ, hIsoQ, hQFD, hQfin⟩ :=
    I.cd_doubling_subring hO.2.2 hO.1 hCsub hCinv hRC hCFD hqC hq_sq hq_inv hq_conj
  have hQ_assoc : (I.subringInvolutiveRing hQsub hQinv).toNARing.IsAssoc :=
    (hIsoQ.isAssoc_iff).mp
      (((I.subringInvolutiveRing hCsub hCinv).cd_isAssoc_iff hzq).mpr ⟨hCassoc, hCcomm⟩)
  have hQ_notComm : ¬ (I.subringInvolutiveRing hQsub hQinv).toNARing.IsComm := by
    intro hComm
    have hCD_comm := (hIsoQ.isComm_iff).mpr hComm
    have hTriv := ((I.subringInvolutiveRing hCsub hCinv).cd_isComm_iff hzq).mp hCD_comm
    exact hc_inv (congrArg Subtype.val (hTriv ⟨c, hc_mem⟩))
  have hQ_div : (I.subringInvolutiveRing hQsub hQinv).toNARing.IsDivision := by
    have hQ_nzd : (I.subringInvolutiveRing hQsub hQinv).toNARing.HasNoZeroDivisors := by
      rw [NARing.hasNoZeroDivisors_iff]
      intro a b hab
      rcases (I.toNARing.hasNoZeroDivisors_iff.mp hO.1.hasNoZeroDivisors) a.1 b.1
        (congrArg Subtype.val hab) with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    -- Finite-dimensional over ℝ(D), hence over ℝ(Q) (or use cd_isAlt_and_isDivision_iff)
    have hQ_alt : (I.subringInvolutiveRing hQsub hQinv).toNARing.IsAlt := hQ_assoc.isAltOp
    have hQ_inv : (I.subringInvolutiveRing hQsub hQinv).toNARing.IsInvertible := by
      intro x hx
      have hx0 : x.1 ≠ I.zero := fun h => hx (Subtype.ext h)
      have hnx : I.norm x.1 ≠ I.zero :=
        I.isAnisotropic_of_hasNoZeroDivisors hO.1.hasNoZeroDivisors x.1 hx0
      have hnxR : (⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ : I.realAxis) ≠
          (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
        fun h => hnx (congrArg Subtype.val h)
      obtain ⟨u, hu, _⟩ := (hAlg ⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ hnxR
        (I.toNARing.subringNARing I.realAxis_isSubring).one).2
      have hun : I.mul u.1 (I.norm x.1) = I.one := congrArg Subtype.val hu
      refine ⟨⟨I.mul u.1 (I.inv x.1), hQsub.2.2.2.2 _ (hRQ u.2) _ (hQinv x.1 x.2)⟩,
        Subtype.ext ?_, Subtype.ext ?_⟩
      · change I.mul x.1 (I.mul u.1 (I.inv x.1)) = I.one
        rw [← centre_mul_assoc_mid I.toNARing u.2.1 x.1 (I.inv x.1),
          ← centre_mul_comm I.toNARing u.2.1 x.1,
          centre_mul_assoc_left I.toNARing u.2.1 x.1 (I.inv x.1)]
        exact hun
      · change I.mul (I.mul u.1 (I.inv x.1)) x.1 = I.one
        have hni : I.mul (I.inv x.1) x.1 = I.norm x.1 := by
          simpa only [norm, I.inv_inv] using I.norm_inv x.1
        rw [centre_mul_assoc_left I.toNARing u.2.1 (I.inv x.1) x.1, hni, hun]
    exact (hQ_alt.division_tfae.out 3 1).mp hQ_inv
  have hQ_quat : (I.subringInvolutiveRing hQsub hQinv).IsQuaternionCorps :=
    ⟨hQ_div, hQ_notComm, hQ_assoc⟩
  have hQ_ne : {w | ∃ x y : I.adjSubring I.realAxis c, w = I.add x.1 (I.mul q y.1)} ≠
      Set.univ := fun huniv =>
    hO.2.1 (fun x y z => congrArg Subtype.val
      (hQ_assoc ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩
        ⟨z, huniv ▸ Set.mem_univ z⟩))
  have hc_in_Q : c ∈ {w | ∃ x y : I.adjSubring I.realAxis c, w = I.add x.1 (I.mul q y.1)} :=
    ⟨⟨c, hc_mem⟩, ⟨I.zero, hCsub.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
  obtain ⟨p, hpQ, hp_sq, hp_inv, _, hp_conj⟩ :=
    I.exists_orth_elem hAlg hO.1.hasNoZeroDivisors hQsub hRQ hQ_ne hQFD
      (Or.inr ⟨c, hc_in_Q, hc_inv⟩)
  obtain ⟨hzp, hAsub, hAinv, hRA, hIsoA, hAFD, hAfin⟩ :=
    I.cd_doubling_subring hO.2.2 hO.1 hQsub hQinv hRQ hQFD hpQ hp_sq hp_inv hp_conj
  have hA_notAssoc : ¬ (I.subringInvolutiveRing hAsub hAinv).toNARing.IsAssoc := by
    intro hAssoc
    have hCD_assoc := (hIsoA.isAssoc_iff).mpr hAssoc
    exact hQ_notComm (((I.subringInvolutiveRing hQsub hQinv).cd_isAssoc_iff hzp).mp hCD_assoc).2
  have hA_univ : {w | ∃ x y : {w | ∃ x y : I.adjSubring I.realAxis c,
      w = I.add x.1 (I.mul q y.1)}, w = I.add x.1 (I.mul p y.1)} = Set.univ := by
    by_contra hne
    have hc_in_A : c ∈ {w | ∃ x y : {w | ∃ x y : I.adjSubring I.realAxis c,
        w = I.add x.1 (I.mul q y.1)}, w = I.add x.1 (I.mul p y.1)} :=
      ⟨⟨c, hc_in_Q⟩, ⟨I.zero, hQsub.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
    obtain ⟨b, hbA, hb_sq, hb_inv, _, hb_conj⟩ :=
      I.exists_orth_elem hAlg hO.1.hasNoZeroDivisors hAsub hRA hne hAFD
        (Or.inr ⟨c, hc_in_A, hc_inv⟩)
    obtain ⟨hzb, hAbA, hAbA_inv, _, hIsoB, _, _⟩ :=
      I.cd_doubling_subring hO.2.2 hO.1 hAsub hAinv hRA hAFD hbA hb_sq hb_inv hb_conj
    have hAbA_alt : (I.subringInvolutiveRing hAbA hAbA_inv).toNARing.IsAlt :=
      ⟨fun x y => Subtype.ext (hO.2.2.1 x.1 y.1), fun x y => Subtype.ext (hO.2.2.2 x.1 y.1)⟩
    have hCD_alt := (hIsoB.isAlt_iff).mpr hAbA_alt
    exact hA_notAssoc (((I.subringInvolutiveRing hAsub hAinv).cd_isAlt_iff hzb).mp hCD_alt)
  obtain ⟨hFD, hfin⟩ := I.finrank_eq_of_subring_eq_univ hAlg hAsub hRA hAFD hA_univ
  refine ⟨hFD, by rw [hfin, hAfin, hQfin, hCfin], _, hQsub, hQinv, hQ_quat,
    ⟨I.mul p p, hRQ hp_sq⟩, hzp, hIsoA.trans (I.subringInvolutiveRing_iso_self hAsub hAinv hA_univ)⟩

/-! ### Corollary 31.5.7: Dimension trichotomy/quadrichotomy (1, 2, 4, 8) -/

/-- Corollary 31.5.7: Every involutive alternative division ring `D` is finite-dimensional over
its real axis `R = ℝ(D)` of dimension 1, 2, 4, or 8, corresponding respectively to real fields,
complex fields, quaternion corps, and octonion algebras. -/
theorem finrank_classification (I : InvolutiveRing R) (hAlt : I.toNARing.IsAlt)
    (hDiv : I.toNARing.IsDivision) :
    let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv
    let d := @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg)
    I.IsFiniteDim hAlg ∧ (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧
    (d = 1 ↔ I.IsRealField) ∧
    (d = 2 ↔ I.IsComplexField) ∧
    (d = 4 ↔ I.IsQuaternionCorps) ∧
    (d = 8 ↔ I.IsOctonionAlgebra) := by
  intro hAlg d
  have h1 : I.IsRealField → I.IsFiniteDim hAlg ∧ d = 1 := by
    intro hR
    have hRuniv : I.realAxis = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      refine ⟨⟨fun a b => ⟨(I.toNARing.assoc_eq_zero_iff x a b).mpr (hR.2.1 x a b),
          (I.toNARing.assoc_eq_zero_iff a x b).mpr (hR.2.1 a x b),
          (I.toNARing.assoc_eq_zero_iff a b x).mpr (hR.2.1 a b x)⟩,
        fun a => (I.toNARing.comm_eq_zero_iff x a).mpr (hR.isComm x a)⟩, hR.2.2 x⟩
    obtain ⟨hFD, hfin⟩ := I.finrank_eq_of_subring_eq_univ hAlg I.realAxis_isSubring subset_rfl
      (I.realAxisSubmodule_finrank hAlg).1 hRuniv
    exact ⟨hFD, hfin.trans (I.realAxisSubmodule_finrank hAlg).2⟩
  have h2 : I.IsComplexField → I.IsFiniteDim hAlg ∧ d = 2 :=
    fun hC => ⟨(I.classification_complex hC).1, (I.classification_complex hC).2.1⟩
  have h4 : I.IsQuaternionCorps → I.IsFiniteDim hAlg ∧ d = 4 :=
    fun hQ => ⟨(I.classification_quaternion hQ).1, (I.classification_quaternion hQ).2.1⟩
  have h8 : I.IsOctonionAlgebra → I.IsFiniteDim hAlg ∧ d = 8 :=
    fun hO => ⟨(I.classification_octonion hO).1, (I.classification_octonion hO).2.1⟩
  have hcases : I.IsRealField ∨ I.IsComplexField ∨ I.IsQuaternionCorps ∨ I.IsOctonionAlgebra := by
    by_cases hAss : I.toNARing.IsAssoc
    · by_cases hComm : I.toNARing.IsComm
      · by_cases hTriv : I.HasTrivialInv
        · exact Or.inl ⟨hDiv, hAss, hTriv⟩
        · exact Or.inr (Or.inl ⟨hDiv, hComm, hAss, hTriv⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hDiv, hComm, hAss⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hDiv, hAss, hAlt⟩))
  have hFD : I.IsFiniteDim hAlg := by
    rcases hcases with h | h | h | h
    · exact (h1 h).1
    · exact (h2 h).1
    · exact (h4 h).1
    · exact (h8 h).1
  have hd_mem : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 := by
    rcases hcases with h | h | h | h
    · exact Or.inl (h1 h).2
    · exact Or.inr (Or.inl (h2 h).2)
    · exact Or.inr (Or.inr (Or.inl (h4 h).2))
    · exact Or.inr (Or.inr (Or.inr (h8 h).2))
  refine ⟨hFD, hd_mem, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun hd => ?_, fun h => (h1 h).2⟩
    rcases hcases with h | h | h | h
    · exact h
    · exact absurd ((h2 h).2.symm.trans hd) (by decide)
    · exact absurd ((h4 h).2.symm.trans hd) (by decide)
    · exact absurd ((h8 h).2.symm.trans hd) (by decide)
  · refine ⟨fun hd => ?_, fun h => (h2 h).2⟩
    rcases hcases with h | h | h | h
    · exact absurd ((h1 h).2.symm.trans hd) (by decide)
    · exact h
    · exact absurd ((h4 h).2.symm.trans hd) (by decide)
    · exact absurd ((h8 h).2.symm.trans hd) (by decide)
  · refine ⟨fun hd => ?_, fun h => (h4 h).2⟩
    rcases hcases with h | h | h | h
    · exact absurd ((h1 h).2.symm.trans hd) (by decide)
    · exact absurd ((h2 h).2.symm.trans hd) (by decide)
    · exact h
    · exact absurd ((h8 h).2.symm.trans hd) (by decide)
  · refine ⟨fun hd => ?_, fun h => (h8 h).2⟩
    rcases hcases with h | h | h | h
    · exact absurd ((h1 h).2.symm.trans hd) (by decide)
    · exact absurd ((h2 h).2.symm.trans hd) (by decide)
    · exact absurd ((h4 h).2.symm.trans hd) (by decide)
    · exact h

/-! ### Theorem 31.4.1 (11) and Example 31.5.3 -/

/-- Theorem 31.4.1 (11): If `R` is an alternative division involutive ring and `z ∉ ±n[R]`,
then `CD(R, z)` is a division involutive algebra. -/
theorem cd_isDivision_of_isAlt_isDivision (I : InvolutiveRing R)
    (hAlt : I.toNARing.IsAlt) (hDiv : I.toNARing.IsDivision)
    {z : R} (hz : z ∈ I.realAxis) (hzpm : z ∉ I.pmNormImage) :
    ∃ hAlg' : (I.cd z hz).IsInvolutiveAlgebra,
      (I.cd z hz).IsFiniteDim hAlg' ∧ (I.cd z hz).toNARing.IsDivision := by
  have hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv
  have hFD := (I.finrank_classification hAlt hDiv).1
  have hAniso := I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors
  have hNM := I.isNormMult_of_isAlt hAlt
  exact I.cd_isDivision_of_isFiniteDim hAlg hFD hAniso hNM hz hzpm

/-- Example 31.5.3: Classification of `CD(X, z)` for `z ∈ ℝ(X) \ n[X]` according to the type
of the involutive division ring `X`. -/
theorem cd_example_31_5_3 (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)
    (hzN : z ∉ I.normImage) :
    (I.IsRealField ∧ I.IsBoolean → (I.cd z hz).IsRealField ∧ (I.cd z hz).IsBoolean) ∧
    (I.IsRealField ∧ ¬ I.IsBoolean → (I.cd z hz).IsComplexField) ∧
    (I.IsComplexField → (I.cd z hz).IsQuaternionCorps) ∧
    (I.IsQuaternionCorps → (I.cd z hz).IsOctonionAlgebra) ∧
    (I.IsOctonionAlgebra ∧ z ∉ I.pmNormImage →
      (I.cd z hz).toNARing.IsIntAssoc ∧ (I.cd z hz).toNARing.IsFlexible ∧
      (I.cd z hz).toNARing.IsDivision ∧ (I.cd z hz).IsInvolutiveAlgebra ∧
      ¬ (I.cd z hz).toNARing.IsAlt ∧ ¬ (I.cd z hz).toNARing.IsInversive ∧
      ¬ (I.cd z hz).toNARing.IsReversive ∧ ¬ (I.cd z hz).IsNormMult) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hR, hBool⟩
    have hAD := (I.cd_isAlt_and_isDivision_iff hz).mpr ⟨hR.2.1, hR.1, hzN⟩
    have hAss := (I.cd_isAssoc_iff hz).mpr ⟨hR.2.1, hR.isComm⟩
    have hBool' : (I.cd z hz).IsBoolean := fun p => Prod.ext (hBool p.1) (hBool p.2)
    have hTriv' : (I.cd z hz).HasTrivialInv := fun p =>
      Prod.ext (hR.2.2 p.1) (I.toNARing.neg_unique (hBool p.2)).symm
    exact ⟨⟨hAD.2, hAss, hTriv'⟩, hBool'⟩
  · rintro ⟨hR, hNB⟩
    have hAD := (I.cd_isAlt_and_isDivision_iff hz).mpr ⟨hR.2.1, hR.1, hzN⟩
    have hAss := (I.cd_isAssoc_iff hz).mpr ⟨hR.2.1, hR.isComm⟩
    have hComm := (I.cd_isComm_iff hz).mpr hR.2.2
    have hNT' : ¬ (I.cd z hz).HasTrivialInv := by
      intro hT
      have h1 : I.toNARing.neg I.one = I.one := congrArg Prod.snd (hT (I.zero, I.one))
      apply hNB
      rw [I.isBoolean_iff_one_add_one]
      simpa [h1] using I.toNARing.neg_add_cancel I.one
    exact ⟨hAD.2, hComm, hAss, hNT'⟩
  · intro hC
    have hAD := (I.cd_isAlt_and_isDivision_iff hz).mpr ⟨hC.2.2.1, hC.1, hzN⟩
    have hAss := (I.cd_isAssoc_iff hz).mpr ⟨hC.2.2.1, hC.2.1⟩
    have hNC : ¬ (I.cd z hz).toNARing.IsComm := fun h => hC.2.2.2 ((I.cd_isComm_iff hz).mp h)
    exact ⟨hAD.2, hNC, hAss⟩
  · intro hQ
    have hAD := (I.cd_isAlt_and_isDivision_iff hz).mpr ⟨hQ.2.2, hQ.1, hzN⟩
    have hNA : ¬ (I.cd z hz).toNARing.IsAssoc := fun h => hQ.2.1 ((I.cd_isAssoc_iff hz).mp h).2
    exact ⟨hAD.2, hNA, hAD.1⟩
  · rintro ⟨hO, hzpm⟩
    have hAlg := hO.isInvolutiveAlgebra
    have hAniso := I.isAnisotropic_of_hasNoZeroDivisors hO.1.hasNoZeroDivisors
    have hInv := (I.isInvertible_and_isIntAssoc_of_isAnisotropic hAlg hAniso).1
    have hNM := I.isNormMult_of_isAlt hO.2.2
    have hzdiv : z ∉ I.normDivImage := by rwa [← I.normImage_eq_normDivImage hInv hNM]
    have hII := I.cd_isInvertible_and_isIntAssoc hAlg hAniso hz hzdiv
    have hFlex := (I.cd_isFlexible_iff hz).mpr hO.2.2.isFlexible
    obtain ⟨hAlg', _, hDiv'⟩ := I.cd_isDivision_of_isAlt_isDivision hO.2.2 hO.1 hz hzpm
    have hNotAlt : ¬ (I.cd z hz).toNARing.IsAlt := fun h => hO.2.1 ((I.cd_isAlt_iff hz).mp h)
    have hNotBT : ¬ (I.IsBoolean ∧ I.HasTrivialInv) := by
      rintro ⟨_, hTriv⟩
      have hComm : I.toNARing.IsComm := fun x y => by
        calc I.mul x y = I.inv (I.mul x y) := (hTriv _).symm
          _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
          _ = I.mul y x := by rw [hTriv, hTriv]
      exact hO.2.1 (hComm.isAssoc_of_isDivision hO.2.2 hO.1)
    have hTFAE := I.cd_division_tfae hAlg hNotBT hz
    refine ⟨hII.2.2.2, hFlex, hDiv', hAlg', hNotAlt, ?_, ?_, ?_⟩
    · intro hInv'
      have h32 := hTFAE.out 3 2
      exact hNotAlt (h32.mp hInv').1
    · intro hRev'
      have h42 := hTFAE.out 4 2
      exact hNotAlt (h42.mp ⟨hRev', hDiv'⟩).1
    · intro hNM'
      have h52 := hTFAE.out 5 2
      exact hNotAlt (h52.mp ⟨hNM', hDiv'⟩).1

end InvolutiveRing

end Liner
