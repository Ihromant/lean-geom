import Mathlib.Algebra.Module.Defs
import LeanGeom.Liner.Scalars

/-!
# The Vector Space of a Thalesian Affine Space (Chapter 17, §17.1)

Formalization of §17.1 of *Liner Geometry*:
- `scalarVecMul_vecAdd`: left distributivity `σ · (u + v) = σ · u + σ · v` for functional
  vectors in any affine space (simplifying Claims 17.1.4 and 17.1.5 via conjugation by
  `scalarHomothety`).
- `thalesianScalarAdd_scalarVecMul`: right distributivity `(α + β) · v = α · v + β · v`
  in a Thalesian affine space.
- `funVectorAddCommGroup`: the additive commutative group structure on `FunVector X`.
- `funVectorModule` (**Theorem 17.1.3**): the `Module (Scalar X) (FunVector X)` structure
  over `thalesianScalarDivisionRing hAffSp hTh`.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Left distributivity of scalar multiplication over vector addition for functional vectors.
Simplifies Claims 17.1.4–17.1.5 using conjugation of translations by `scalarHomothety`. -/
theorem scalarVecMul_vecAdd (hAffSp : IsAffineSpace X)
    {σ : Set (X × X × X)} (hσ : IsScalar σ)
    {u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v) :
    scalarVecMul σ (vecAdd u v) = vecAdd (scalarVecMul σ u) (scalarVecMul σ v) := by
  by_cases hσ0 : σ = zeroScalar X
  · subst hσ0
    rw [zeroScalar_scalarVecMul hAffSp (hu.vecAdd hAffSp hv).1,
      zeroScalar_scalarVecMul hAffSp hu.1, zeroScalar_scalarVecMul hAffSp hv.1, vecAdd_zero]
  · obtain ⟨o⟩ := hAffSp.nonempty
    let H := scalarHomothety hAffSp hσ hσ0 o
    have hHo : H o = o := (scalarHomothety_isHomothety hAffSp hσ hσ0 o).2
    have hHinv_o : H⁻¹ o = o := by
      apply H.injective
      rw [LinerEquiv.inv_apply, H.apply_symm_apply, hHo]
    have h_conj : ∀ T : LinerEquiv X X, IsTranslation T →
        scalarVecMul σ (funGraph T) = funGraph (H * T * H⁻¹) := by
      intro T hT
      have hconjT : IsTranslation (H * T * H⁻¹) :=
        (traSubgroup_normal hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).conj_mem
          T hT H
      rw [hT.funGraph_eq_vec hAffSp o, hconjT.funGraph_eq_vec hAffSp o]
      have h_app : (H * T * H⁻¹) o = H (T o) := by
        simp only [LinerEquiv.mul_apply, hHinv_o]
      rw [h_app]
      apply scalarVecMul_vec hAffSp hσ
      by_cases hTo : o = T o
      · left
        exact ⟨by rw [← hTo, hHo], hTo⟩
      · right
        exact scalarHomothetyFun_mem hσ hTo
    obtain ⟨T₁, hT₁, rfl⟩ := hu.exists_isTranslation hAffSp
    obtain ⟨T₂, hT₂, rfl⟩ := hv.exists_isTranslation hAffSp
    have hT₂₁ : IsTranslation (T₂ * T₁) :=
      (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hT₂ hT₁
    have h_mul : vecAdd (funGraph T₁) (funGraph T₂) = funGraph (T₂ * T₁) := by
      rw [vecAdd, funGraph_mul]
    rw [h_mul, h_conj (T₂ * T₁) hT₂₁, h_conj T₁ hT₁, h_conj T₂ hT₂]
    have h_eq : H * (T₂ * T₁) * H⁻¹ = (H * T₂ * H⁻¹) * (H * T₁ * H⁻¹) := by group
    rw [h_eq, funGraph_mul, vecAdd]

/-- Right distributivity of scalar multiplication over scalar addition in a Thalesian affine
space (Theorem 17.1.3, axiom 5). -/
theorem thalesianScalarAdd_scalarVecMul (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β)
    {v : Set (X × X)} (hv : IsFunVector v) :
    scalarVecMul (thalesianScalarAdd α β) v =
      vecAdd (scalarVecMul α v) (scalarVecMul β v) := by
  by_cases hv0 : v = zeroVec X
  · subst hv0
    rw [scalarVecMul_zeroVec hAffSp (hα.thalesianAdd hAffSp hTh hβ),
      scalarVecMul_zeroVec hAffSp hα, scalarVecMul_zeroVec hAffSp hβ, vecAdd_zero]
  · obtain ⟨o⟩ := hAffSp.nonempty
    let e := funVecApply hv o
    have hv_eq : vec o e = v := vec_funVecApply hAffSp hv o
    have hoe : o ≠ e := by
      intro h
      apply hv0
      rw [← hv_eq, ← h, zeroVec_eq_vec hAffSp o]
    obtain ⟨a, ha, _⟩ := hα.existsUnique_mem hoe
    obtain ⟨b, hb, _⟩ := hβ.existsUnique_mem hoe
    have h_all_fun := (isThalesian_vectors_tfae hAffSp).out 1 2 |>.mp hTh
    have hoa : IsFunVector (vec o a) := h_all_fun (vec o a) ⟨o, a, rfl⟩
    have hob : IsFunVector (vec o b) := h_all_fun (vec o b) ⟨o, b, rfl⟩
    have hsum_fun : IsFunVector (vecAdd (vec o a) (vec o b)) := hoa.vecAdd hAffSp hob
    let s := funVecApply hsum_fun o
    have hs_eq : vec o s = vecAdd (vec o a) (vec o b) := vec_funVecApply hAffSp hsum_fun o
    have hs_mem : s ∈ line o e :=
      mem_flat_of_vecAdd_eq hAffSp (isFlat_line o e) (refl_left o e)
        (hα.isPortion.isLineTriple_of_mem ha).2 (hβ.isPortion.isLineTriple_of_mem hb).2
        hoa hob hs_eq.symm
    have hadd_eq : thalesianScalarAdd α β = portion o s e :=
      (thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hoe ha hb hs_eq.symm).1
    have hose : (o, s, e) ∈ thalesianScalarAdd α β := by
      rw [hadd_eq]
      exact mem_portion_self hAffSp ⟨hoe, hs_mem⟩
    rw [← hv_eq,
      scalarVecMul_vec hAffSp (hα.thalesianAdd hAffSp hTh hβ) (Or.inr hose),
      scalarVecMul_vec hAffSp hα (Or.inr ha),
      scalarVecMul_vec hAffSp hβ (Or.inr hb), hs_eq]

/-- Additive commutative group structure on `FunVector X` in a Thalesian affine space. -/
@[instance_reducible]
noncomputable def funVectorAddCommGroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    AddCommGroup (FunVector X) := by
  letI : Zero (FunVector X) := ⟨⟨zeroVec X, zeroVec_isFunVector hAffSp⟩⟩
  letI : Add (FunVector X) := ⟨fun u v => ⟨vecAdd u.1 v.1, u.2.vecAdd hAffSp v.2⟩⟩
  letI : Neg (FunVector X) := ⟨fun u => ⟨relInv u.1, u.2.relInv hAffSp⟩⟩
  exact
    { add_assoc := fun u v w => Subtype.ext (vecAdd_assoc u.1 v.1 w.1)
      zero_add := fun u => Subtype.ext (zero_vecAdd u.1)
      add_zero := fun u => Subtype.ext (vecAdd_zero u.1)
      neg_add_cancel := fun u => Subtype.ext (neg_vecAdd hAffSp u.2)
      add_comm := fun u v => Subtype.ext (vecAdd_comm_of_isThalesian hAffSp hTh u.2.1 v.2.1)
      nsmul := nsmulRec
      zsmul := zsmulRec }

/-- **Theorem 17.1.3**: For every Thalesian affine space `X`, the set of vectors `FunVector X`
endowed with vector addition and scalar multiplication is a module over the scalar corps
`Scalar X`. -/
@[instance_reducible]
noncomputable def funVectorModule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    Module (Scalar X) (FunVector X) := by
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  exact
    { smul := fun s v => ⟨scalarVecMul s.1 v.1, v.2.scalarVecMul hAffSp s.2⟩
      one_smul := fun v => Subtype.ext (oneScalar_scalarVecMul hAffSp v.2.1)
      mul_smul := fun α β v => Subtype.ext (scalarVecMul_mul hAffSp α.2 β.2 v.2.1).symm
      smul_zero := fun s => Subtype.ext (scalarVecMul_zeroVec hAffSp s.2)
      smul_add := fun s u v => Subtype.ext (scalarVecMul_vecAdd hAffSp s.2 u.2 v.2)
      add_smul := fun α β v =>
        Subtype.ext (thalesianScalarAdd_scalarVecMul hAffSp hTh α.2 β.2 v.2)
      zero_smul := fun v => Subtype.ext (zeroScalar_scalarVecMul hAffSp v.2.1) }

end Liner
