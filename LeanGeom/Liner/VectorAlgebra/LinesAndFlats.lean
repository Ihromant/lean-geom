import Mathlib.Algebra.Module.Submodule.Defs
import LeanGeom.Liner.VectorAlgebra.VectorSpace

/-!
# Algebraic Structure of Lines and Flats in Affine Spaces (Chapter 17, §17.2)

Formalization of §17.2 of *Liner Geometry*:
- `L_of_eq_scalarVecMul` (**Proposition 17.2.1**): `vec x y = scalarVecMul α (vec x z) → L x y z`.
- `isDesarguesian_iff_L_eq_scalarVecMul` (**Theorem 17.2.2**): characterization of Desarguesian
  Thalesian affine spaces via scalar multiples of vectors.
- `line_eq_scalarVecMul` (**Exercise 17.2.3**): `line o e = {x | ∃ α, vec o x = α · vec o e}`.
- `flatSubmodule` (**Proposition 17.2.7**): `{v : FunVector X | VecSubparallelFlat v.1 A}` is
  a `Scalar X`-submodule of `FunVector X` for every flat `A`.
- `isFlat_iff_radiusVec_isSubmodule` (**Theorem 17.2.8**, corrected): a subset `A` containing `o`
  is flat iff `{v : FunVector X | ∃ x ∈ A, v.1 = vec o x}` is a `Scalar X`-submodule.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- **Proposition 17.2.1**: In any affine space `X`, if `vec x y = α · vec x z` for some scalar
`α`, then `L x y z`. -/
theorem L_of_eq_scalarVecMul (hAffSp : IsAffineSpace X)
    {x y z : X} {α : Set (X × X × X)} (hα : IsScalar α)
    (heq : vec x y = scalarVecMul α (vec x z)) : L x y z := by
  by_cases hxz : x = z
  · subst hxz
    rw [← zeroVec_eq_vec hAffSp x, scalarVecMul_zeroVec hAffSp hα] at heq
    have hxy : (x, y) ∈ zeroVec X := heq ▸ mem_vec_self hAffSp x y
    change x = y at hxy
    subst hxy
    exact refl_left x x
  · by_cases hα0 : α = zeroScalar X
    · subst hα0
      rw [zeroScalar_scalarVecMul hAffSp ⟨x, z, rfl⟩] at heq
      have hxy : (x, y) ∈ zeroVec X := heq ▸ mem_vec_self hAffSp x y
      change x = y at hxy
      subst hxy
      exact refl_left x z
    · obtain ⟨u, hu, _⟩ := hα.existsUnique_mem hxz
      rw [scalarVecMul_vec hAffSp hα (Or.inr hu)] at heq
      have hpar : IsParallel (line x y) (line x u) := vec_eq_imp_isParallel hAffSp heq
      have hline_eq : line x y = line x u :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y) (isFlat_line x u)
          ⟨x, refl_left x y, refl_left x u⟩).mp hpar
      have hu_mem : u ∈ line x z := (hα.isPortion.isLineTriple_of_mem hu).2
      have hsub : line x u ⊆ line x z := isFlat_line x z x (refl_left x z) u hu_mem
      exact hsub (hline_eq ▸ refl_right x y)

/-- **Theorem 17.2.2**: A Thalesian affine space `X` is Desarguesian if and only if
`L x y z ↔ ∃ α, IsScalar α ∧ vec x y = scalarVecMul α (vec x z)` for all `x y z : X`. -/
theorem isDesarguesian_iff_L_eq_scalarVecMul (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    IsDesarguesian X ↔
      ∀ x y z : X, L x y z ↔
        ∃ α : Set (X × X × X), IsScalar α ∧ vec x y = scalarVecMul α (vec x z) := by
  constructor
  · intro hDes x y z
    constructor
    · intro hL
      by_cases hxz : x = z
      · subst hxz
        have hxy : x = y := Liner.identity hL
        subst hxy
        refine ⟨zeroScalar X, zeroScalar_isScalar hAffSp, ?_⟩
        rw [zeroScalar_scalarVecMul hAffSp ⟨x, x, rfl⟩, zeroVec_eq_vec hAffSp x]
      · have hDesT : IsDesarguesianTriple x y z :=
          (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes x y z ⟨hxz, hL⟩
        refine ⟨portion x y z, ⟨x, y, z, hDesT, rfl⟩, ?_⟩
        exact (scalarVecMul_vec hAffSp ⟨x, y, z, hDesT, rfl⟩
          (Or.inr (mem_portion_self hAffSp ⟨hxz, hL⟩))).symm
    · rintro ⟨α, hα, heq⟩
      exact L_of_eq_scalarVecMul hAffSp hα heq
  · intro hchar
    rw [isDesarguesian_iff_forall_isDesarguesianTriple hAffSp]
    intro x y z hlt
    obtain ⟨α, hα, heq⟩ := (hchar x y z).mp hlt.2
    obtain ⟨u, hu, _⟩ := hα.existsUnique_mem hlt.1
    rw [scalarVecMul_vec hAffSp hα (Or.inr hu)] at heq
    have h_all_fun := (isThalesian_vectors_tfae hAffSp).out 1 2 |>.mp hTh
    have hfun : IsFunVector (vec x y) := h_all_fun (vec x y) ⟨x, y, rfl⟩
    have hyu : y = u :=
      (hfun.2 x).unique (mem_vec_self hAffSp x y) (heq ▸ mem_vec_self hAffSp x u)
    subst hyu
    exact hα.isDesarguesianTriple_of_mem hAffSp hu

/-- **Exercise 17.2.3**: For distinct points `o, e` in a Desarguesian affine space `X`,
`line o e = {x | ∃ α, IsScalar α ∧ vec o x = scalarVecMul α (vec o e)}`. -/
theorem line_eq_scalarVecMul (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {o e : X} :
    line o e = {x : X | ∃ α : Set (X × X × X), IsScalar α ∧
      vec o x = scalarVecMul α (vec o e)} := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  ext x
  exact (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes o x e

/-- **Proposition 17.2.7**: For every flat `A` in a Thalesian affine space `X`, the set of
vectors subparallel to `A` is a `Scalar X`-submodule of `FunVector X`. -/
noncomputable def flatSubmodule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {A : Set X} (hA : IsFlat A) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    Submodule (Scalar X) (FunVector X) := by
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  letI := funVectorModule hAffSp hTh
  refine
    { carrier := {v : FunVector X | VecSubparallelFlat v.1 A}
      add_mem' := fun {u v} hu hv =>
        VecSubparallelFlat.vecAdd hAffSp hA v.2 u.2 hv hu
      zero_mem' := fun p hp => by
        change p.1 = p.2 at hp
        rw [hp, line_self]
        intro a ha b hb
        rw [Set.mem_singleton_iff] at ha hb
        subst ha hb
        exact subset_flatHull _ (Set.mem_insert _ _)
      smul_mem' := fun s {v} hv => by
        change VecSubparallelFlat (scalarVecMul s.1 v.1) A
        obtain ⟨x, z, hxz_eq⟩ := v.2.1
        change VecSubparallelFlat v.1 A at hv
        rw [hxz_eq] at hv ⊢
        by_cases hxz : x = z
        · subst hxz
          rw [← zeroVec_eq_vec hAffSp x, scalarVecMul_zeroVec hAffSp s.2]
          intro p hp
          change p.1 = p.2 at hp
          rw [hp, line_self]
          intro a ha b hb
          rw [Set.mem_singleton_iff] at ha hb
          subst ha hb
          exact subset_flatHull _ (Set.mem_insert _ _)
        · obtain ⟨y, hy, _⟩ := s.2.existsUnique_mem hxz
          rw [scalarVecMul_vec hAffSp s.2 (Or.inr hy)]
          have hxzA : IsSubparallel (line x z) A := hv (x, z) (mem_vec_self hAffSp x z)
          have hsub : line x y ⊆ line x z :=
            isFlat_line x z x (refl_left x z) y (s.2.isPortion.isLineTriple_of_mem hy).2
          have hxyA : IsSubparallel (line x y) A :=
            isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              (isFlat_line x y) (isFlat_line x z) hA (isSubparallel_of_subset hsub) hxzA
          exact (vecSubparallelFlat_iff_exists hAffSp ⟨x, y, rfl⟩ hA).mpr
            ⟨(x, y), mem_vec_self hAffSp x y, hxyA⟩ }

/-- For a flat `A` containing `o`, the carrier of `flatSubmodule` coincides with the set of
radius vectors `{v : FunVector X | ∃ x ∈ A, v.1 = vec o x}`. -/
lemma flatSubmodule_eq_radiusVec (hAffSp : IsAffineSpace X)
    {A : Set X} (hA : IsFlat A) {o : X} (ho : o ∈ A) :
    {v : FunVector X | VecSubparallelFlat v.1 A} =
      {v : FunVector X | ∃ x ∈ A, v.1 = vec o x} := by
  ext v
  constructor
  · intro hv
    let x := funVecApply v.2 o
    have hv_eq : vec o x = v.1 := vec_funVecApply hAffSp v.2 o
    have hoxA : IsSubparallel (line o x) A := hv (o, x) (hv_eq ▸ mem_vec_self hAffSp o x)
    have hsub : line o x ⊆ A :=
      (isSubparallel_iff_subset_of_inter_nonempty hA ⟨o, refl_left o x, ho⟩).mp hoxA
    exact ⟨x, hsub (refl_right o x), hv_eq.symm⟩
  · rintro ⟨x, hxA, hv_eq⟩
    change VecSubparallelFlat v.1 A
    rw [hv_eq]
    refine (vecSubparallelFlat_iff_exists hAffSp ⟨o, x, rfl⟩ hA).mpr
      ⟨(o, x), mem_vec_self hAffSp o x, isSubparallel_of_subset (hA o ho x hxA)⟩

/-- **Theorem 17.2.8** (corrected): A subset `A` containing `o` in a Desarguesian affine space `X`
is flat if and only if the set of radius vectors `{v : FunVector X | ∃ x ∈ A, v.1 = vec o x}` is
the carrier of a `Scalar X`-submodule of `FunVector X`. -/
theorem isFlat_iff_radiusVec_isSubmodule (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {A : Set X} {o : X} (ho : o ∈ A) :
    let hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    IsFlat A ↔
      ∃ M : Submodule (Scalar X) (FunVector X),
        (M : Set (FunVector X)) = {v : FunVector X | ∃ x ∈ A, v.1 = vec o x} := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  constructor
  · intro hA
    refine ⟨flatSubmodule hAffSp hTh hA, ?_⟩
    exact flatSubmodule_eq_radiusVec hAffSp hA ho
  · rintro ⟨M, hM⟩ x hx z hz y hy
    by_cases hxz : x = z
    · subst hxz
      rw [line_self, Set.mem_singleton_iff] at hy
      exact hy ▸ hx
    · have h_all_fun := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
      let vx : FunVector X := ⟨vec o x, h_all_fun _ ⟨o, x, rfl⟩⟩
      let vz : FunVector X := ⟨vec o z, h_all_fun _ ⟨o, z, rfl⟩⟩
      let vy : FunVector X := ⟨vec o y, h_all_fun _ ⟨o, y, rfl⟩⟩
      let vxz : FunVector X := ⟨vec x z, h_all_fun _ ⟨x, z, rfl⟩⟩
      let vxy : FunVector X := ⟨vec x y, h_all_fun _ ⟨x, y, rfl⟩⟩
      have hvxM : vx ∈ M := by
        change vx ∈ (M : Set (FunVector X))
        rw [hM]; exact ⟨x, hx, rfl⟩
      have hvzM : vz ∈ M := by
        change vz ∈ (M : Set (FunVector X))
        rw [hM]; exact ⟨z, hz, rfl⟩
      have hDesT : IsDesarguesianTriple x y z :=
        (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes x y z ⟨hxz, hy⟩
      let α : Scalar X := ⟨portion x y z, ⟨x, y, z, hDesT, rfl⟩⟩
      have hvxy_eq : vxy = α • vxz := Subtype.ext <|
        (scalarVecMul_vec hAffSp α.2 (Or.inr (mem_portion_self hAffSp ⟨hxz, hy⟩))).symm
      have hvy_eq : vy = vx + vxy := Subtype.ext (vecAdd_vec hAffSp vx.2 vxy.2).symm
      have hvxz_eq : vxz = vz - vx := by
        apply eq_sub_of_add_eq
        exact Subtype.ext (by
          change vecAdd (vec x z) (vec o x) = vec o z
          rw [vecAdd_comm_of_isThalesian hAffSp hTh ⟨x, z, rfl⟩ ⟨o, x, rfl⟩]
          exact vecAdd_vec hAffSp vx.2 vxz.2)
      have hvyM : vy ∈ M := by
        rw [hvy_eq, hvxy_eq, hvxz_eq]
        exact M.add_mem hvxM (M.smul_mem α (M.sub_mem hvzM hvxM))
      have hvy_set : vy ∈ {v : FunVector X | ∃ w ∈ A, v.1 = vec o w} := hM ▸ hvyM
      obtain ⟨w, hwA, hvw⟩ := hvy_set
      have hyw : y = w :=
        (vy.2.2 o).unique (mem_vec_self hAffSp o y) (hvw ▸ mem_vec_self hAffSp o w)
      exact hyw ▸ hwA

end Liner
