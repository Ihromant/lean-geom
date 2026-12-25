import LeanGeom.Liner.VectorAlgebra

/-!
# Exercises on Vector Algebra in Affine Spaces (Chapter 17)

Formalization of standalone exercises from Chapter 17 of *Liner Geometry*:
- `flatHull_triple_eq_scalarVecMul` (**Exercise 17.2.4**): in a Desarguesian affine space `X`,
  `flatHull {o, u, v} = {x | ∃ α β, IsScalar α ∧ IsScalar β ∧ vec o x = α · vec o u + β · vec o v}`.
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-- **Exercise 17.2.4**: For any points `o, u, v` in a Desarguesian affine space `X`,
`flatHull {o, u, v}` equals the set of all `x` with `vec o x = α · vec o u + β · vec o v`
for some scalars `α, β`. -/
theorem flatHull_triple_eq_scalarVecMul (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    (o u v : X) :
    flatHull ({o, u, v} : Set X) =
      {x : X | ∃ α β : Set (X × X × X), IsScalar α ∧ IsScalar β ∧
        vec o x = vecAdd (scalarVecMul α (vec o u)) (scalarVecMul β (vec o v))} := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have h_all_fun := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  let S : Set X :=
    {x : X | ∃ α β : Set (X × X × X), IsScalar α ∧ IsScalar β ∧
      vec o x = vecAdd (scalarVecMul α (vec o u)) (scalarVecMul β (vec o v))}
  let vu : FunVector X := ⟨vec o u, h_all_fun _ ⟨o, u, rfl⟩⟩
  let vv : FunVector X := ⟨vec o v, h_all_fun _ ⟨o, v, rfl⟩⟩
  have hoS : o ∈ S :=
    ⟨zeroScalar X, zeroScalar X, zeroScalar_isScalar hAffSp, zeroScalar_isScalar hAffSp, by
      rw [zeroScalar_scalarVecMul hAffSp ⟨o, u, rfl⟩, zeroScalar_scalarVecMul hAffSp ⟨o, v, rfl⟩,
        vecAdd_zero, zeroVec_eq_vec hAffSp o]⟩
  have huS : u ∈ S :=
    ⟨oneScalar X, zeroScalar X, oneScalar_isScalar hAffSp, zeroScalar_isScalar hAffSp, by
      rw [oneScalar_scalarVecMul hAffSp ⟨o, u, rfl⟩, zeroScalar_scalarVecMul hAffSp ⟨o, v, rfl⟩,
        vecAdd_zero]⟩
  have hvS : v ∈ S :=
    ⟨zeroScalar X, oneScalar X, zeroScalar_isScalar hAffSp, oneScalar_isScalar hAffSp, by
      rw [zeroScalar_scalarVecMul hAffSp ⟨o, u, rfl⟩, oneScalar_scalarVecMul hAffSp ⟨o, v, rfl⟩,
        zero_vecAdd]⟩
  let M : Submodule (Scalar X) (FunVector X) :=
    { carrier := {w : FunVector X | ∃ a b : Scalar X, w = a • vu + b • vv}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        rw [add_smul, add_smul]
        abel
      smul_mem' := by
        rintro c _ ⟨a, b, rfl⟩
        exact ⟨c * a, c * b, by rw [smul_add, mul_smul, mul_smul]⟩ }
  have hM_eq : (M : Set (FunVector X)) = {w : FunVector X | ∃ x ∈ S, w.1 = vec o x} := by
    ext w
    constructor
    · rintro ⟨a, b, rfl⟩
      let x := funVecApply (a • vu + b • vv).2 o
      have hx_eq : vec o x = (a • vu + b • vv).1 := vec_funVecApply hAffSp (a • vu + b • vv).2 o
      exact ⟨x, ⟨a.1, b.1, a.2, b.2, hx_eq⟩, hx_eq.symm⟩
    · rintro ⟨x, ⟨α, β, hα, hβ, hx_eq⟩, hw_eq⟩
      exact ⟨⟨α, hα⟩, ⟨β, hβ⟩, Subtype.ext (hw_eq.trans hx_eq)⟩
  have hS_flat : IsFlat S :=
    (isFlat_iff_radiusVec_isSubmodule hAffSp hDes hoS).mpr ⟨M, hM_eq⟩
  apply Set.Subset.antisymm
  · refine flatHull_minimal hS_flat ?_
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact hoS
    · exact huS
    · exact hvS
  · intro x ⟨α, β, hα, hβ, hx_eq⟩
    let F := flatHull ({o, u, v} : Set X)
    have hF : IsFlat F := isFlat_flatHull _
    have hoF : o ∈ F := subset_flatHull _ (by simp)
    have huF : u ∈ F := subset_flatHull _ (by simp)
    have hvF : v ∈ F := subset_flatHull _ (by simp)
    let MF := flatSubmodule hAffSp hTh hF
    have hvuF : vu ∈ MF := by
      change vu ∈ {w : FunVector X | VecSubparallelFlat w.1 F}
      rw [flatSubmodule_eq_radiusVec hAffSp hF hoF]
      exact ⟨u, huF, rfl⟩
    have hvvF : vv ∈ MF := by
      change vv ∈ {w : FunVector X | VecSubparallelFlat w.1 F}
      rw [flatSubmodule_eq_radiusVec hAffSp hF hoF]
      exact ⟨v, hvF, rfl⟩
    let vx : FunVector X := ⟨vec o x, h_all_fun _ ⟨o, x, rfl⟩⟩
    have hvx_eq : vx = (⟨α, hα⟩ : Scalar X) • vu + (⟨β, hβ⟩ : Scalar X) • vv :=
      Subtype.ext hx_eq
    have hvxF : vx ∈ MF := hvx_eq ▸ MF.add_mem (MF.smul_mem _ hvuF) (MF.smul_mem _ hvvF)
    have hvx_rad : vx ∈ {w : FunVector X | ∃ y ∈ F, w.1 = vec o y} := by
      rw [← flatSubmodule_eq_radiusVec hAffSp hF hoF]
      exact hvxF
    obtain ⟨y, hyF, hvy⟩ := hvx_rad
    have hxy : x = y :=
      (vx.2.2 o).unique (mem_vec_self hAffSp o x) (hvy ▸ mem_vec_self hAffSp o y)
    exact hxy ▸ hyF

end Liner
