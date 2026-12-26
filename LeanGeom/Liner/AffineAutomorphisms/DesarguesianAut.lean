import Mathlib.GroupTheory.SemidirectProduct
import LeanGeom.Liner.AffineAutomorphisms.Charts
import LeanGeom.Liner.AffineAutomorphisms.Affinities

/-!
# Affine Automorphisms of Desarguesian Affine Spaces (Chapter 19, §19.3)

This file formalizes §19.3 of *Liner Geometry*:
- Corollary 19.3.1 (`exists_affine_linerEquiv_iff_of_isDesarguesian`)
- Corollary 19.3.2 (`existsUnique_affine_linerEquiv_of_maximalIndependent_equiv`)
- Theorem 19.3.3 (`autFixSubgroup`, `autFixSubgroup_inf_affSubgroup`,
  `aut_eq_affSubgroup_mul_autFixSubgroup`, `autFixSubgroupEquivScalarAut`)
- Corollary 19.3.4 (`autEquivSemidirectProduct`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Helper: in a Desarguesian affine space, `A` is an affinity iff `A.mapScalar` is the identity. -/
lemma isAffinity_iff_mapScalar_eq_refl (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    (A : LinerEquiv X X) :
    IsAffinity A ↔ A.mapScalar = Equiv.refl (Scalar X) := by
  have h13 := (isAffinity_tfae_of_isDesarguesian hAffSp hDes A).out 1 3
  rw [h13]
  have hker : A ∈ affSSubgroup hAffSp ↔ A ∈ (scalarAutHom hAffSp).ker := by
    rw [scalarAutHom_ker]
  change A ∈ affSSubgroup hAffSp ↔ A.mapScalar = Equiv.refl (Scalar X)
  rw [hker, MonoidHom.mem_ker]
  let := scalarDivisionRing hAffSp
  constructor
  · intro hA
    refine Equiv.ext fun s => Subtype.ext ?_
    have hs : (scalarAutHom hAffSp A s).1 = s.1 := congrArg (fun f => (f s).1) hA
    rwa [show (scalarAutHom hAffSp A s).1 = tripleConj A s.1 from
      LinerEquiv.mapScalarRingAut_apply hAffSp A s] at hs
  · intro hEq
    refine RingEquiv.ext fun s => Subtype.ext ?_
    rw [show (scalarAutHom hAffSp A s).1 = tripleConj A s.1 from
      LinerEquiv.mapScalarRingAut_apply hAffSp A s]
    exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe hEq) s)

/-- Helper: in a Desarguesian affine space, `A` is an affinity iff
`A.mapScalarRingEquiv hAffSp hAffSp hTh = RingEquiv.refl (Scalar X)`. -/
lemma isAffinity_iff_mapScalarRingEquiv_eq_refl (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) (A : LinerEquiv X X) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    IsAffinity A ↔ A.mapScalarRingEquiv hAffSp hAffSp hTh = RingEquiv.refl (Scalar X) := by
  have hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  rw [isAffinity_iff_mapScalar_eq_refl hAffSp hDes A]
  constructor
  · intro h
    refine RingEquiv.ext fun s => ?_
    exact congrFun (congrArg DFunLike.coe h) s
  · intro h
    refine Equiv.ext fun s => ?_
    exact congrFun (congrArg DFunLike.coe h) s

/-- Corollary 19.3.1: Characterization of affine automorphisms of a Desarguesian affine space
in terms of linear bijections on the vector space `FunVector X`. -/
theorem exists_affine_linerEquiv_iff_of_isDesarguesian (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) (F : X → X) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    (∃ A : LinerEquiv X X, IsAffinity A ∧ (A : X → X) = F) ↔
      ∃ Fvec : FunVector X ≃ FunVector X,
        (∀ u v : FunVector X, Fvec (u + v) = Fvec u + Fvec v) ∧
        (∀ (s : Scalar X) (v : FunVector X), Fvec (s • v) = s • Fvec v) ∧
        ∃ o : X, ∀ v : FunVector X, F (funVecApply v.2 o) = funVecApply (Fvec v).2 (F o) := by
  have hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  constructor
  · rintro ⟨A, hAff, rfl⟩
    have hprops := linerEquiv_map_props hAffSp hAffSp hTh A
    have hmap : A.mapScalar = Equiv.refl (Scalar X) :=
      (isAffinity_iff_mapScalar_eq_refl hAffSp hDes A).mp hAff
    obtain ⟨o⟩ := hAffSp.nonempty
    refine ⟨A.mapFunVector, hprops.2.2.1, ?_, o, hprops.2.2.2.2 o⟩
    intro s v
    rw [hprops.2.2.2.1 s v, hmap]
    rfl
  · rintro ⟨Fvec, hadd, hsmul, o, ho⟩
    have hex : ∃ A : LinerEquiv X X, (A : X → X) = F :=
      (exists_linerEquiv_iff_of_isDesarguesian hAffSp hAffSp hDes hDes F).mpr
        ⟨Fvec, Equiv.refl (Scalar X), fun _ _ => rfl, fun _ _ => rfl, hadd, hsmul, o, ho⟩
    obtain ⟨A, hAF⟩ := hex
    refine ⟨A, ?_, hAF⟩
    rw [isAffinity_iff_mapScalar_eq_refl hAffSp hDes A]
    have hprops := linerEquiv_map_props hAffSp hAffSp hTh A
    have hFvec_eq : A.mapFunVector = Fvec := by
      refine Equiv.ext fun v => Subtype.ext ?_
      have h1 : A (funVecApply v.2 o) = funVecApply (A.mapFunVector v).2 (A o) :=
        hprops.2.2.2.2 o v
      have h2 : A (funVecApply v.2 o) = funVecApply (Fvec v).2 (A o) := by
        rw [hAF]; exact ho v
      have hmem1 : (A o, A (funVecApply v.2 o)) ∈ (A.mapFunVector v).1 := by
        rw [h1]; exact funVecApply_mem (A.mapFunVector v).2 (A o)
      have hmem2 : (A o, A (funVecApply v.2 o)) ∈ (Fvec v).1 := by
        rw [h2]; exact funVecApply_mem (Fvec v).2 (A o)
      exact funVector_eval_injective hAffSp (A o) (A.mapFunVector v).2 (Fvec v).2 hmem1 hmem2
    obtain ⟨a, b, hab⟩ := hAffSp.exists_two_ne
    have hfun_ab : IsFunVector (vec a b) :=
      (isFunVector_vec_iff a b).mpr ((isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh a b)
    let v : FunVector X := ⟨vec a b, hfun_ab⟩
    have hv0 : Fvec v ≠ 0 := by
      intro h0
      have hFv0 : Fvec 0 = 0 := by
        have := hadd 0 0
        rw [add_zero] at this
        exact add_left_cancel (this.symm.trans (add_zero (Fvec 0)).symm)
      have hv_eq : v = 0 := Fvec.injective (h0.trans hFv0.symm)
      have hmem : (a, b) ∈ zeroVec X := by
        rw [show zeroVec X = (0 : FunVector X).1 from rfl, ← hv_eq]
        exact mem_vec_self hAffSp a b
      exact hab hmem
    refine Equiv.ext fun s => ?_
    have h1 : A.mapScalar s • Fvec v = s • Fvec v := by
      have h2 := hprops.2.2.2.1 s v
      rw [hFvec_eq] at h2
      exact h2.symm.trans (hsmul s v)
    have hsub : (A.mapScalar s - s) • Fvec v = 0 := by
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp hsub with hs0 | hfv0
    · exact sub_eq_zero.mp hs0
    · exact absurd hfv0 hv0

/-- Corollary 19.3.2: Every bijection between two maximal independent sets in a Desarguesian
affine space extends uniquely to an affine automorphism. -/
theorem existsUnique_affine_linerEquiv_of_maximalIndependent_equiv (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) {M M' : Set X}
    (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)
    (hM' : IsMaximalRelIndependent ∅ (Set.univ : Set X) M') (B : M ≃ M') :
    ∃! F : LinerEquiv X X, IsAffinity F ∧ ∀ x : M, F x.1 = (B x).1 := by
  have hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  obtain ⟨F, ⟨hFB, hFI⟩, huniq⟩ := existsUnique_linerEquiv_of_maximalIndependent_equiv
    hAffSp hAffSp hDes hDes hM hM' B (RingEquiv.refl (Scalar X))
  refine ⟨F, ⟨(isAffinity_iff_mapScalarRingEquiv_eq_refl hAffSp hDes F).mpr hFI, hFB⟩, ?_⟩
  rintro G ⟨hGAff, hGB⟩
  exact huniq G ⟨hGB, (isAffinity_iff_mapScalarRingEquiv_eq_refl hAffSp hDes G).mp hGAff⟩

/-- Theorem 19.3.3: The subgroup `Aut_M(X)` of automorphisms fixing a set `M` pointwise. -/
def autFixSubgroup (M : Set X) : Subgroup (LinerEquiv X X) where
  carrier := {A | ∀ x ∈ M, A x = x}
  one_mem' _ _ := rfl
  mul_mem' {A B} hA hB x hx := by rw [LinerEquiv.mul_apply, hB x hx, hA x hx]
  inv_mem' {A} hA x hx := by
    rw [LinerEquiv.inv_apply]
    exact A.injective (by rw [A.apply_symm_apply, hA x hx])

/-- Theorem 19.3.3: `Aut_M(X) ∩ Aff(X) = {1_X}` for any maximal independent set `M`. -/
theorem autFixSubgroup_inf_affSubgroup (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :
    autFixSubgroup M ⊓ affSubgroup hAffSp = ⊥ := by
  ext A
  simp only [Subgroup.mem_inf, Subgroup.mem_bot]
  constructor
  · rintro ⟨hfix, hAff⟩
    have huniq := existsUnique_affine_linerEquiv_of_maximalIndependent_equiv
      hAffSp hDes hM hM (Equiv.refl M)
    exact huniq.unique ⟨hAff, fun x => hfix x.1 x.2⟩
      ⟨(affSubgroup hAffSp).one_mem, fun _ => rfl⟩
  · rintro rfl
    exact ⟨(autFixSubgroup M).one_mem, (affSubgroup hAffSp).one_mem⟩

/-- Theorem 19.3.3: `Aut(X) = Aff(X) · Aut_M(X)` for any maximal independent set `M`. -/
theorem aut_eq_affSubgroup_mul_autFixSubgroup (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) (A : LinerEquiv X X) :
    ∃ B ∈ affSubgroup hAffSp, ∃ C ∈ autFixSubgroup M, A = B * C := by
  have hAM : IsMaximalRelIndependent ∅ (Set.univ : Set X) (A '' M) := by
    refine ⟨Set.subset_univ _, ?_, ?_⟩
    · rintro _ ⟨a, haM, rfl⟩ hmem
      have h1 : A '' (M \ {a}) = (A '' M) \ {A a} := by
        ext y
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, ⟨hxM, hxa⟩, rfl⟩
          exact ⟨⟨x, hxM, rfl⟩, fun h => hxa (A.injective h)⟩
        · rintro ⟨⟨x, hxM, rfl⟩, hxa⟩
          exact ⟨x, ⟨hxM, fun h => hxa (congrArg A h)⟩, rfl⟩
      rw [Set.empty_union, ← h1, ← image_flatHull A] at hmem
      obtain ⟨x, hx, hAx⟩ := hmem
      exact hM.2.1 a haM (by rw [Set.empty_union]; exact A.injective hAx ▸ hx)
    · intro J hAMJ _ hJ
      have hsub : M ⊆ A.symm '' J := by
        intro x hxM
        exact ⟨A x, hAMJ ⟨x, hxM, rfl⟩, A.symm_apply_apply x⟩
      have hJ' : IsRelIndependent ∅ (A.symm '' J) := by
        rintro _ ⟨y, hyJ, rfl⟩ hmem
        have h1 : A.symm '' (J \ {y}) = (A.symm '' J) \ {A.symm y} := by
          ext x
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨z, ⟨hzJ, hzy⟩, rfl⟩
            exact ⟨⟨z, hzJ, rfl⟩, fun h => hzy (A.symm.injective h)⟩
          · rintro ⟨⟨z, hzJ, rfl⟩, hzy⟩
            exact ⟨z, ⟨hzJ, fun h => hzy (congrArg A.symm h)⟩, rfl⟩
        rw [Set.empty_union, ← h1, ← image_flatHull A.symm] at hmem
        obtain ⟨z, hz, hAz⟩ := hmem
        exact hJ y hyJ (by rw [Set.empty_union]; exact A.symm.injective hAz ▸ hz)
      have hEq := hM.2.2 (A.symm '' J) hsub (Set.subset_univ _) hJ'
      rw [hEq, A.image_symm_image]
  let f : M ≃ (A '' M : Set X) :=
    Equiv.ofBijective (fun x : M => ⟨A x.1, x.1, x.2, rfl⟩)
      ⟨fun x y h => Subtype.ext (A.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hxM, rfl⟩ => ⟨⟨x, hxM⟩, rfl⟩⟩
  obtain ⟨B, ⟨hBAff, hBf⟩, _⟩ :=
    existsUnique_affine_linerEquiv_of_maximalIndependent_equiv hAffSp hDes hM hAM f
  refine ⟨B, hBAff, B⁻¹ * A, ?_, by exact (mul_inv_cancel_left B A).symm⟩
  intro x hxM
  rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
  have hBx : B x = A x := hBf ⟨x, hxM⟩
  rw [← hBx, B.symm_apply_apply]

/-- Theorem 19.3.3: The restriction of `scalarAutHom` to `Aut_M(X)` is a group isomorphism
`Aut_M(X) ≃* Aut(ℝ_X)`. -/
noncomputable def autFixSubgroupEquivScalarAut (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :
    letI := scalarDivisionRing hAffSp
    autFixSubgroup M ≃* RingAut (Scalar X) := by
  letI instS : DivisionRing (Scalar X) := scalarDivisionRing hAffSp
  have hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  have hring : instS = thalesianScalarDivisionRing hAffSp hTh := by
    simp [instS, scalarDivisionRing, hTh]
  refine MulEquiv.ofBijective ((scalarAutHom hAffSp).comp (autFixSubgroup M).subtype) ⟨?_, ?_⟩
  · intro A B hAB
    have hker : A.1⁻¹ * B.1 ∈ (scalarAutHom hAffSp).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      change scalarAutHom hAffSp A.1 = scalarAutHom hAffSp B.1 at hAB
      rw [hAB, inv_mul_cancel]
    rw [scalarAutHom_ker] at hker
    have hAff : A.1⁻¹ * B.1 ∈ affSubgroup hAffSp := by
      have heq := (affSubgroup_le_and_eq hAffSp).2.2 hDes
      rw [heq.1, heq.2]
      exact hker
    have hfix : A.1⁻¹ * B.1 ∈ autFixSubgroup M :=
      (autFixSubgroup M).mul_mem ((autFixSubgroup M).inv_mem A.2) B.2
    have hbot : A.1⁻¹ * B.1 ∈ autFixSubgroup M ⊓ affSubgroup hAffSp := ⟨hfix, hAff⟩
    rw [autFixSubgroup_inf_affSubgroup hAffSp hDes hM, Subgroup.mem_bot] at hbot
    exact Subtype.ext (eq_of_inv_mul_eq_one hbot)
  · intro σ
    let f : Scalar X ≃ Scalar X := σ.toEquiv
    have hfmul : ∀ a b : Scalar X, f (a * b) = f a * f b := σ.map_mul'
    have hfadd : ∀ a b : Scalar X, f (a + b) = f a + f b := σ.map_add'
    let σ' : (letI := thalesianScalarDivisionRing hAffSp hTh; RingAut (Scalar X)) := by
      letI := thalesianScalarDivisionRing hAffSp hTh
      exact
        { f with
          map_mul' := fun a b => by
            have hm := hfmul a b
            rwa [hring] at hm
          map_add' := fun a b => by
            have ha := hfadd a b
            rwa [hring] at ha }
    obtain ⟨A, ⟨hAfix, hAmap⟩, _⟩ := existsUnique_linerEquiv_of_maximalIndependent_equiv
      hAffSp hAffSp hDes hDes hM hM (Equiv.refl M) σ'
    refine ⟨⟨A, fun x hxM => hAfix ⟨x, hxM⟩⟩, ?_⟩
    refine RingEquiv.ext fun s => Subtype.ext ?_
    have h1 : (scalarAutHom hAffSp A s).1 = (A.mapScalar s).1 :=
      LinerEquiv.mapScalarRingAut_apply hAffSp A s
    have h2 : (A.mapScalar s).1 = (σ' s).1 :=
      congrArg (fun f => (f s).1) hAmap
    exact h1.trans h2

/-- Conjugation action of `RingAut (Scalar X)` on `Aff(X)` via `Aut_M(X)`. -/
noncomputable def autConjAction (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :
    letI := scalarDivisionRing hAffSp
    RingAut (Scalar X) →* MulAut (affSubgroup hAffSp) := by
  letI := scalarDivisionRing hAffSp
  let e := autFixSubgroupEquivScalarAut hAffSp hDes hM
  exact
    { toFun := fun σ =>
        { toFun := fun a =>
            ⟨(e.symm σ).1 * a.1 * (e.symm σ).1⁻¹,
              (affSubgroup_normal hAffSp).conj_mem a.1 a.2 (e.symm σ).1⟩
          invFun := fun a =>
            ⟨(e.symm σ).1⁻¹ * a.1 * (e.symm σ).1, by
              have h := (affSubgroup_normal hAffSp).conj_mem a.1 a.2 (e.symm σ).1⁻¹
              rwa [inv_inv] at h⟩
          left_inv := fun a => Subtype.ext <| by
            dsimp only
            rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
          right_inv := fun a => Subtype.ext <| by
            dsimp only
            rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
          map_mul' := fun a b => Subtype.ext <| by
            change (e.symm σ).1 * (a.1 * b.1) * (e.symm σ).1⁻¹ =
              (e.symm σ).1 * a.1 * (e.symm σ).1⁻¹ * ((e.symm σ).1 * b.1 * (e.symm σ).1⁻¹)
            rw [mul_assoc ((e.symm σ).1 * a.1), mul_assoc (e.symm σ).1 b.1,
              inv_mul_cancel_left]
            simp only [mul_assoc] }
      map_one' := MulEquiv.ext fun a => Subtype.ext <| by
        change (e.symm 1).1 * a.1 * (e.symm 1).1⁻¹ = a.1
        rw [map_one, Subgroup.coe_one, one_mul, inv_one, mul_one]
      map_mul' := fun σ τ => MulEquiv.ext fun a => Subtype.ext <| by
        change (e.symm (σ * τ)).1 * a.1 * (e.symm (σ * τ)).1⁻¹ =
          (e.symm σ).1 * ((e.symm τ).1 * a.1 * (e.symm τ).1⁻¹) * (e.symm σ).1⁻¹
        rw [map_mul, Subgroup.coe_mul, mul_inv_rev]
        simp only [mul_assoc] }

/-- Corollary 19.3.4: The automorphism group `Aut(X)` of a Desarguesian affine space `X` is a
semidirect product `Aff(X) ⋊ Aut(ℝ_X)`. -/
noncomputable def autEquivSemidirectProduct (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :
    letI := scalarDivisionRing hAffSp
    SemidirectProduct (affSubgroup hAffSp) (RingAut (Scalar X))
      (autConjAction hAffSp hDes hM) ≃* LinerEquiv X X := by
  letI := scalarDivisionRing hAffSp
  let e := autFixSubgroupEquivScalarAut hAffSp hDes hM
  let toHom : SemidirectProduct (affSubgroup hAffSp) (RingAut (Scalar X))
      (autConjAction hAffSp hDes hM) →* LinerEquiv X X :=
    SemidirectProduct.lift (affSubgroup hAffSp).subtype
      ((autFixSubgroup M).subtype.comp e.symm.toMonoidHom)
      (fun σ => MonoidHom.ext fun a => rfl)
  refine MulEquiv.ofBijective toHom ⟨?_, ?_⟩
  · intro x y hxy
    have hxy' : x.left.1 * (e.symm x.right).1 = y.left.1 * (e.symm y.right).1 := hxy
    have hinv : y.left.1⁻¹ * x.left.1 = (e.symm y.right).1 * (e.symm x.right).1⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hxy', mul_inv_cancel_right]
    have hmem_aff : (e.symm y.right).1 * (e.symm x.right).1⁻¹ ∈ affSubgroup hAffSp :=
      hinv ▸ (affSubgroup hAffSp).mul_mem ((affSubgroup hAffSp).inv_mem y.left.2) x.left.2
    have hmem_fix : (e.symm y.right).1 * (e.symm x.right).1⁻¹ ∈ autFixSubgroup M :=
      (autFixSubgroup M).mul_mem (e.symm y.right).2 ((autFixSubgroup M).inv_mem (e.symm x.right).2)
    have h1 : (e.symm y.right).1 * (e.symm x.right).1⁻¹ = 1 := by
      have hbot : (e.symm y.right).1 * (e.symm x.right).1⁻¹ ∈
          autFixSubgroup M ⊓ affSubgroup hAffSp := ⟨hmem_fix, hmem_aff⟩
      rwa [autFixSubgroup_inf_affSubgroup hAffSp hDes hM, Subgroup.mem_bot] at hbot
    have hright : x.right = y.right :=
      e.symm.injective (Subtype.ext (mul_inv_eq_one.mp h1).symm)
    rw [hright] at hxy'
    have hleft : x.left = y.left := Subtype.ext (mul_right_cancel hxy')
    exact SemidirectProduct.ext hleft hright
  · intro A
    obtain ⟨B, hB, C, hC, rfl⟩ := aut_eq_affSubgroup_mul_autFixSubgroup hAffSp hDes hM A
    refine ⟨⟨⟨B, hB⟩, e ⟨C, hC⟩⟩, ?_⟩
    change B * (e.symm (e ⟨C, hC⟩)).1 = B * C
    rw [e.symm_apply_apply]

end Liner
