import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.LineAffinities
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.VectorAlgebra
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Groups of Line Affinities in Thalesian Affine Spaces (Chapter 20, §20.1)

Formalization of Section 20.1 of *Liner Geometry*:
- Proposition 20.1.1 & Corollary 20.1.2: induced `Scalar X`-linear isomorphism `vecMap` for
  line projections and line affinities in a Thalesian affine space.
- `symStar`, `affSubgroup`, `glPointSubgroup`, `symStarPointSubgroup`.
- Theorem 20.1.3: structure of `Sym_X^#(L)`, `Sym_X^*(L)`, and `Aff_{R_X}(L)`.
- Theorem 20.1.6: characterization of Thalesian affine spaces via commutativity of `Sym_X^#(L)`.
-/

universe u

namespace Liner

section Section20_1

variable {X : Type u} [Liner X]

private lemma isFunVector_vec_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (x y : X) : IsFunVector (vec x y) := by
  have h := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  exact h (vec x y) ⟨x, y, rfl⟩

private lemma funVecApply_mem_line_of_mem_flatSubmodule (hAffSp : IsAffineSpace X)
    (hTh : IsThalesian X) {L : Set X} (hL : IsLine L)
    (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) (x : L) :
    funVecApply v.1.2 x.1 ∈ L := by
  have hmem : v.1 ∈ {w : FunVector X | ∃ y ∈ L, w.1 = vec x.1 y} := by
    rw [← flatSubmodule_eq_radiusVec hAffSp (isFlat_of_isLine hL) x.2]
    exact v.2
  rcases hmem with ⟨y, hyL, hvy⟩
  have hxy : (x.1, y) ∈ v.1.1 := by
    rw [hvy]
    exact mem_vec_self hAffSp x.1 y
  have heq : y = funVecApply v.1.2 x.1 := (mem_funVector_iff v.1.2).mp hxy
  rwa [← heq]

private lemma vec_mem_flatSubmodule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (x y : L) :
    (⟨vec x.1 y.1, isFunVector_vec_of_isThalesian hAffSp hTh x.1 y.1⟩ : FunVector X) ∈
      flatSubmodule hAffSp hTh (isFlat_of_isLine hL) := by
  change (⟨vec x.1 y.1, isFunVector_vec_of_isThalesian hAffSp hTh x.1 y.1⟩ : FunVector X) ∈
    {w : FunVector X | VecSubparallelFlat w.1 L}
  rw [flatSubmodule_eq_radiusVec hAffSp (isFlat_of_isLine hL) x.2]
  exact ⟨y.1, y.2, rfl⟩

private lemma vecAdd_left_cancel (hAffSp : IsAffineSpace X) {u v w : Set (X × X)}
    (hu : IsFunVector u) (h : vecAdd u v = vecAdd u w) : v = w := by
  have h1 := congrArg (vecAdd (relInv u)) h
  rw [← vecAdd_assoc, ← vecAdd_assoc, neg_vecAdd hAffSp hu, zero_vecAdd, zero_vecAdd] at h1
  exact h1

/-- Key well-definedness lemma for Proposition 20.1.1 and Corollary 20.1.2:
any line affinity `A : L ≃ Λ` in a Thalesian affine space respects vector equality. -/
lemma IsLineAffinity.map_vec_eq (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} {A : L ≃ Λ} (hA : IsLineAffinity (equivGraph A))
    {x y u v : L} (h : vec x.1 y.1 = vec u.1 v.1) :
    vec (A x).1 (A y).1 = vec (A u).1 (A v).1 := by
  have hsum : vecAdd (vec x.1 u.1) (vec x.1 y.1) = vec x.1 v.1 := by
    rw [h]
    exact vecAdd_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh x.1 u.1)
      (isFunVector_vec_of_isThalesian hAffSp hTh u.1 v.1)
  have hmap : vecAdd (vec (A x).1 (A u).1) (vec (A x).1 (A y).1) = vec (A x).1 (A v).1 :=
    hA.map_vecAdd hAffSp hTh ⟨x, rfl⟩ ⟨u, rfl⟩ ⟨y, rfl⟩ ⟨v, rfl⟩ hsum
  have htri : vecAdd (vec (A x).1 (A u).1) (vec (A u).1 (A v).1) = vec (A x).1 (A v).1 :=
    vecAdd_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh (A x).1 (A u).1)
      (isFunVector_vec_of_isThalesian hAffSp hTh (A u).1 (A v).1)
  exact vecAdd_left_cancel hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh (A x).1 (A u).1)
    (hmap.trans htri.symm)

/-- The induced `Scalar X`-linear isomorphism `vec L ≃ₗ[Scalar X] vec Λ` for any line affinity
`A : L ≃ Λ` in a Thalesian affine space (Proposition 20.1.1 / Corollary 20.1.2). -/
noncomputable def lineAffinityLinearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineAffinity (equivGraph A)) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
      flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ) := by
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  letI := funVectorModule hAffSp hTh
  have hLne : ∃ o : X, o ∈ L := by
    rcases hL.exists_two_ne with ⟨a, ha, _, _, _⟩
    exact ⟨a, ha⟩
  let o : L := ⟨Classical.choose hLne, Classical.choose_spec hLne⟩
  have hAinv : IsLineAffinity (equivGraph A.symm) := by
    rw [equivGraph_symm]
    exact hA.relInv hAffSp
  let toFun : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) →
      flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ) := fun v =>
    let y : L :=
      ⟨funVecApply v.1.2 o.1, funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v o⟩
    ⟨⟨vec (A o).1 (A y).1, isFunVector_vec_of_isThalesian hAffSp hTh (A o).1 (A y).1⟩,
      vec_mem_flatSubmodule hAffSp hTh hΛ (A o) (A y)⟩
  have htoFun_vec : ∀ (x y : L)
      (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
      v.1.1 = vec x.1 y.1 → (toFun v).1.1 = vec (A x).1 (A y).1 := by
    intro x y v hv
    let y₀ : L := ⟨funVecApply v.1.2 o.1,
      funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v o⟩
    have hv₀ : vec o.1 y₀.1 = vec x.1 y.1 := by
      rw [← hv]
      exact vec_funVecApply hAffSp v.1.2 o.1
    exact hA.map_vec_eq hAffSp hTh hv₀
  let invFun : flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ) →
      flatSubmodule hAffSp hTh (isFlat_of_isLine hL) := fun w =>
    let y : Λ := ⟨funVecApply w.1.2 (A o).1,
      funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hΛ w (A o)⟩
    ⟨⟨vec o.1 (A.symm y).1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 (A.symm y).1⟩,
      vec_mem_flatSubmodule hAffSp hTh hL o (A.symm y)⟩
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun u v => by
        let y : L := ⟨funVecApply u.1.2 o.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL u o⟩
        let z : L := ⟨funVecApply v.1.2 y.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v y⟩
        have hu : u.1.1 = vec o.1 y.1 := (vec_funVecApply hAffSp u.1.2 o.1).symm
        have hv : v.1.1 = vec y.1 z.1 := (vec_funVecApply hAffSp v.1.2 y.1).symm
        have huv : (u + v).1.1 = vec o.1 z.1 := by
          change vecAdd u.1.1 v.1.1 = vec o.1 z.1
          rw [hu, hv]
          exact vecAdd_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 y.1)
            (isFunVector_vec_of_isThalesian hAffSp hTh y.1 z.1)
        apply Subtype.ext; apply Subtype.ext
        change (toFun (u + v)).1.1 = vecAdd (toFun u).1.1 (toFun v).1.1
        rw [htoFun_vec o z (u + v) huv, htoFun_vec o y u hu, htoFun_vec y z v hv]
        exact (vecAdd_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh (A o).1 (A y).1)
          (isFunVector_vec_of_isThalesian hAffSp hTh (A y).1 (A z).1)).symm
      map_smul' := fun s u => by
        let y : L := ⟨funVecApply u.1.2 o.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL u o⟩
        have hu : u.1.1 = vec o.1 y.1 := (vec_funVecApply hAffSp u.1.2 o.1).symm
        apply Subtype.ext; apply Subtype.ext
        change (toFun (s • u)).1.1 = scalarVecMul s.1 (toFun u).1.1
        rw [htoFun_vec o y u hu]
        by_cases hoy : o = y
        · have hu0 : u.1.1 = zeroVec X := by
            rw [hu, hoy]
            exact (zeroVec_eq_vec hAffSp y.1).symm
          have hsu0 : (s • u).1.1 = vec o.1 o.1 := by
            change scalarVecMul s.1 u.1.1 = vec o.1 o.1
            rw [hu0, scalarVecMul_zeroVec hAffSp s.2, zeroVec_eq_vec hAffSp o.1]
          rw [htoFun_vec o o (s • u) hsu0, hoy, ← zeroVec_eq_vec hAffSp (A y).1,
            scalarVecMul_zeroVec hAffSp s.2]
        · have hoy' : o.1 ≠ y.1 := fun h => hoy (Subtype.ext h)
          rcases s.2.existsUnique_mem hoy' with ⟨lam, hlam_mem, _⟩
          have hlamL : lam ∈ L := by
            have htri := s.2.isPortion.isLineTriple_of_mem hlam_mem
            rw [← hL.line_eq o.2 y.2 hoy']
            exact htri.2
          let l : L := ⟨lam, hlamL⟩
          have hsu : (s • u).1.1 = vec o.1 l.1 := by
            change scalarVecMul s.1 u.1.1 = vec o.1 l.1
            rw [hu]
            exact scalarVecMul_vec hAffSp s.2 (Or.inr hlam_mem)
          have haff : AffEquiv (A o).1 (A l).1 (A y).1 o.1 l.1 y.1 := by
            refine ⟨relInv (equivGraph A), hA.relInv hAffSp, ?_, ?_, ?_⟩
            · exact ⟨o, rfl⟩
            · exact ⟨l, rfl⟩
            · exact ⟨y, rfl⟩
          have hmem' : ((A o).1, (A l).1, (A y).1) ∈ s.1 := by
            have hs_eq := s.2.isPortion.portion_eq_of_mem hAffSp hlam_mem
            rw [← hs_eq]
            refine ⟨?_, haff⟩
            have htri := s.2.isPortion.isLineTriple_of_mem hlam_mem
            exact haff.symm hAffSp |>.isLineTriple_right htri
          rw [htoFun_vec o l (s • u) hsu]
          exact (scalarVecMul_vec hAffSp s.2 (Or.inr hmem')).symm
      left_inv := fun v => by
        let y : L := ⟨funVecApply v.1.2 o.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v o⟩
        have hv : v.1.1 = vec o.1 y.1 := (vec_funVecApply hAffSp v.1.2 o.1).symm
        apply Subtype.ext; apply Subtype.ext
        change vec o.1 (A.symm ⟨funVecApply (toFun v).1.2 (A o).1, _⟩).1 = v.1.1
        have happly : funVecApply (toFun v).1.2 (A o).1 = (A y).1 := by
          have hmem : ((A o).1, (A y).1) ∈ (toFun v).1.1 := by
            change ((A o).1, (A y).1) ∈ vec (A o).1 (A y).1
            exact mem_vec_self hAffSp (A o).1 (A y).1
          exact ((mem_funVector_iff (toFun v).1.2).mp hmem).symm
        have hsub : (⟨funVecApply (toFun v).1.2 (A o).1,
            funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hΛ (toFun v) (A o)⟩ : Λ) = A y :=
          Subtype.ext happly
        rw [hsub, Equiv.symm_apply_apply, hv]
      right_inv := fun w => by
        let y : Λ := ⟨funVecApply w.1.2 (A o).1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hΛ w (A o)⟩
        have hw : w.1.1 = vec (A o).1 y.1 := (vec_funVecApply hAffSp w.1.2 (A o).1).symm
        apply Subtype.ext; apply Subtype.ext
        change (toFun (invFun w)).1.1 = w.1.1
        rw [htoFun_vec o (A.symm y) (invFun w) rfl, Equiv.apply_symm_apply, hw] }

lemma lineAffinityLinearEquiv_apply_vec (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineAffinity (equivGraph A))
    (x y : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) (hv : v.1.1 = vec x.1 y.1) :
    (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hA v).1.1 = vec (A x).1 (A y).1 := by
  have hLne : ∃ o : X, o ∈ L := by
    rcases hL.exists_two_ne with ⟨a, ha, _, _, _⟩
    exact ⟨a, ha⟩
  let o : L := ⟨Classical.choose hLne, Classical.choose_spec hLne⟩
  let y₀ : L := ⟨funVecApply v.1.2 o.1,
    funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v o⟩
  have hv₀ : vec o.1 y₀.1 = vec x.1 y.1 := by
    rw [← hv]
    exact vec_funVecApply hAffSp v.1.2 o.1
  exact hA.map_vec_eq hAffSp hTh hv₀

lemma lineAffinityLinearEquiv_spec (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineAffinity (equivGraph A))
    (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) :
    (A ⟨funVecApply v.1.2 x.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
      funVecApply (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hA v).1.2 (A x).1 := by
  let y : L := ⟨funVecApply v.1.2 x.1,
    funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩
  have hv : v.1.1 = vec x.1 y.1 := (vec_funVecApply hAffSp v.1.2 x.1).symm
  have hvec := lineAffinityLinearEquiv_apply_vec hAffSp hTh hL hΛ A hA x y v hv
  have hmem : ((A x).1, (A y).1) ∈
      (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hA v).1.1 := by
    rw [hvec]
    exact mem_vec_self hAffSp (A x).1 (A y).1
  exact (mem_funVector_iff (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hA v).1.2).mp hmem

lemma lineAffinityLinearEquiv_unique (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ)
    (f g : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) →
      flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ))
    (hf : ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
      (A ⟨funVecApply v.1.2 x.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
        funVecApply (f v).1.2 (A x).1)
    (hg : ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
      (A ⟨funVecApply v.1.2 x.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
        funVecApply (g v).1.2 (A x).1) :
    f = g := by
  rcases hL.exists_two_ne with ⟨a, ha, _, _, _⟩
  let x : L := ⟨a, ha⟩
  funext v
  apply Subtype.ext; apply Subtype.ext
  have heq : funVecApply (f v).1.2 (A x).1 = funVecApply (g v).1.2 (A x).1 :=
    (hf x v).symm.trans (hg x v)
  rw [← vec_funVecApply hAffSp (f v).1.2 (A x).1, ← vec_funVecApply hAffSp (g v).1.2 (A x).1, heq]

/-- **Proposition 20.1.1**: For every line projection `A : L ≃ Λ` in a Thalesian affine space `X`,
there exists a unique `Scalar X`-linear isomorphism `f : vec L ≃ₗ[Scalar X] vec Λ` such that
`A (x + v) = A x + f v` for all `x ∈ L` and `v ∈ vec L`. -/
theorem lineProj_existsUnique_linearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineProj (equivGraph A)) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    ∃! f : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ),
      ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
        (A ⟨funVecApply v.1.2 x.1,
            funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
          funVecApply (f v).1.2 (A x).1 := by
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have hAff : IsLineAffinity (equivGraph A) :=
    ⟨hA.isPartialInj hAffSp, hA.2.1, hA.2.2, .of_lineProj hA⟩
  refine ⟨lineAffinityLinearEquiv hAffSp hTh hL hΛ A hAff,
    lineAffinityLinearEquiv_spec hAffSp hTh hL hΛ A hAff, ?_⟩
  intro g hg
  have hfun := lineAffinityLinearEquiv_unique hAffSp hTh hL hΛ A g
    (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hAff) hg
    (lineAffinityLinearEquiv_spec hAffSp hTh hL hΛ A hAff)
  exact LinearEquiv.ext (congrFun hfun)

/-- **Corollary 20.1.2**: For any line affinity `A : L ≃ L` on a line `L` in a Thalesian affine
space `X`, there exists a unique `Scalar X`-linear automorphism `f` of `vec L` such that
`A (x + v) = A x + f v` for all `x ∈ L` and `v ∈ vec L`. -/
theorem lineAffinity_existsUnique_linearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (A : Equiv.Perm L) (hA : IsLineAffinity (equivGraph A)) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    ∃! f : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL),
      ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
        (A ⟨funVecApply v.1.2 x.1,
            funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
          funVecApply (f v).1.2 (A x).1 := by
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  refine ⟨lineAffinityLinearEquiv hAffSp hTh hL hL A hA,
    lineAffinityLinearEquiv_spec hAffSp hTh hL hL A hA, ?_⟩
  intro g hg
  have hfun := lineAffinityLinearEquiv_unique hAffSp hTh hL hL A g
    (lineAffinityLinearEquiv hAffSp hTh hL hL A hA) hg
    (lineAffinityLinearEquiv_spec hAffSp hTh hL hL A hA)
  exact LinearEquiv.ext (congrFun hfun)

/-- The permutation group `Sym_X^*(L)` of all line affinities of a line `L` in an affine space. -/
def symStar (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) : Subgroup (Equiv.Perm L) where
  carrier := {f : Equiv.Perm L | IsLineAffinity (equivGraph f)}
  mul_mem' {f g} hf hg := by
    change IsLineAffinity (equivGraph (f * g))
    rw [equivGraph_mul]
    exact IsLineAffinity.comp hg hf (by rw [equivGraph_snd_image, equivGraph_fst_image])
  one_mem' := by
    change IsLineAffinity (equivGraph (Equiv.refl L))
    rw [equivGraph_refl]
    exact idRel_isLineAffinity hAffSp hL
  inv_mem' {f} hf := by
    change IsLineAffinity (equivGraph f.symm)
    rw [equivGraph_symm]
    exact hf.relInv hAffSp

/-- The group `Aff_{R_X}(L)` of all `Scalar X`-affine permutations of a line `L` in a Thalesian
affine space `X`. -/
def lineAffSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) : Subgroup (Equiv.Perm L) where
  carrier :=
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    {A : Equiv.Perm L |
      ∃ f : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
          flatSubmodule hAffSp hTh (isFlat_of_isLine hL),
        ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
          (A ⟨funVecApply v.1.2 x.1,
              funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
            funVecApply (f v).1.2 (A x).1}
  mul_mem' {A B} hA hB := by
    let := thalesianScalarDivisionRing hAffSp hTh
    let := funVectorAddCommGroup hAffSp hTh
    let := funVectorModule hAffSp hTh
    rcases hA with ⟨f, hf⟩
    rcases hB with ⟨g, hg⟩
    refine ⟨g.trans f, fun x v => ?_⟩
    have hsub : (B ⟨funVecApply v.1.2 x.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩ : L) =
        ⟨funVecApply (g v).1.2 (B x).1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL (g v) (B x)⟩ :=
      Subtype.ext (hg x v)
    change (A (B ⟨funVecApply v.1.2 x.1, _⟩)).1 = funVecApply (f (g v)).1.2 (A (B x)).1
    rw [hsub]
    exact hf (B x) (g v)
  one_mem' := by
    let := thalesianScalarDivisionRing hAffSp hTh
    let := funVectorAddCommGroup hAffSp hTh
    let := funVectorModule hAffSp hTh
    exact ⟨LinearEquiv.refl (Scalar X) _, fun _ _ => rfl⟩
  inv_mem' {A} hA := by
    let := thalesianScalarDivisionRing hAffSp hTh
    let := funVectorAddCommGroup hAffSp hTh
    let := funVectorModule hAffSp hTh
    rcases hA with ⟨f, hf⟩
    refine ⟨f.symm, fun x v => ?_⟩
    let y : L := ⟨funVecApply (f.symm v).1.2 (A⁻¹ x).1,
      funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL (f.symm v) (A⁻¹ x)⟩
    have hAy : (A y).1 = funVecApply v.1.2 x.1 := by
      have h1 := hf (A⁻¹ x) (f.symm v)
      simp only [LinearEquiv.apply_symm_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
      exact h1
    have hsub : y = A⁻¹ ⟨funVecApply v.1.2 x.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩ := by
      apply A.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact Subtype.ext hAy
    exact (congrArg Subtype.val hsub).symm

lemma symSharp_le_symStar (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    symSharp hAffSp hL ≤ symStar hAffSp hL := fun _ hf =>
  ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.inLineAffMonoid⟩

lemma symStar_le_affSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) :
    symStar hAffSp hL ≤ lineAffSubgroup hAffSp hTh hL := fun A hA =>
  ⟨lineAffinityLinearEquiv hAffSp hTh hL hL A hA,
    lineAffinityLinearEquiv_spec hAffSp hTh hL hL A hA⟩

/-- The stabilizer `GL_o(L) = {A ∈ Aff_{R_X}(L) : A o = o}` of a point `o ∈ L`. -/
def glPointSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) : Subgroup (Equiv.Perm L) where
  carrier := {A : Equiv.Perm L | A ∈ lineAffSubgroup hAffSp hTh hL ∧ A o = o}
  mul_mem' {A B} hA hB := ⟨(lineAffSubgroup hAffSp hTh hL).mul_mem hA.1 hB.1, by
    change A (B o) = o; rw [hB.2, hA.2]⟩
  one_mem' := ⟨(lineAffSubgroup hAffSp hTh hL).one_mem, rfl⟩
  inv_mem' {A} hA := ⟨(lineAffSubgroup hAffSp hTh hL).inv_mem hA.1, by
    apply A.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hA.2]⟩

/-- The stabilizer `Sym_o^*(L) = {A ∈ Sym_X^*(L) : A o = o}` of a point `o ∈ L`. -/
def symStarPointSubgroup (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) (o : L) : Subgroup (Equiv.Perm L) where
  carrier := {A : Equiv.Perm L | A ∈ symStar hAffSp hL ∧ A o = o}
  mul_mem' {A B} hA hB := ⟨(symStar hAffSp hL).mul_mem hA.1 hB.1, by
    change A (B o) = o; rw [hB.2, hA.2]⟩
  one_mem' := ⟨(symStar hAffSp hL).one_mem, rfl⟩
  inv_mem' {A} hA := ⟨(symStar hAffSp hL).inv_mem hA.1, by
    apply A.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hA.2]⟩

/-- Restricting a vector `v ∈ vec L` to a permutation of `L`. -/
noncomputable def flatSubmoduleToPerm (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L)
    (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) : Equiv.Perm L :=
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  letI := funVectorModule hAffSp hTh
  { toFun := fun x => ⟨funVecApply v.1.2 x.1,
      funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩
    invFun := fun x => ⟨funVecApply (-v).1.2 x.1,
      funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL (-v) x⟩
    left_inv := fun x => by
      apply Subtype.ext
      change funVecApply (v.1.2.relInv hAffSp) (funVecApply v.1.2 x.1) = x.1
      rw [← funVecApply_vecAdd hAffSp v.1.2 (v.1.2.relInv hAffSp) x.1]
      have hmem : (x.1, x.1) ∈ vecAdd v.1.1 (relInv v.1.1) := by
        rw [vecAdd_neg hAffSp v.1.2]
        exact rfl
      exact ((mem_funVector_iff (v.1.2.vecAdd hAffSp (v.1.2.relInv hAffSp))).mp hmem).symm
    right_inv := fun x => by
      apply Subtype.ext
      change funVecApply v.1.2 (funVecApply (v.1.2.relInv hAffSp) x.1) = x.1
      rw [← funVecApply_vecAdd hAffSp (v.1.2.relInv hAffSp) v.1.2 x.1]
      have hmem : (x.1, x.1) ∈ vecAdd (relInv v.1.1) v.1.1 := by
        rw [neg_vecAdd hAffSp v.1.2]
        exact rfl
      exact ((mem_funVector_iff ((v.1.2.relInv hAffSp).vecAdd hAffSp v.1.2)).mp hmem).symm }

private lemma flatSubmoduleToPerm_mem_symSharp (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L)
    (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) :
    flatSubmoduleToPerm hAffSp hTh hL v ∈ symSharp hAffSp hL := by
  rcases v.1.2.exists_isTranslation hAffSp with ⟨T, hT, hTgraph⟩
  have hTdom : equivGraph (flatSubmoduleToPerm hAffSp hTh hL v) = equivRestrict T L := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨x, hx⟩
      have ha : a = x.1 := congrArg Prod.fst hx
      have hb : b = funVecApply v.1.2 x.1 := congrArg Prod.snd hx
      have hmem : (x.1, b) ∈ funGraph T := by
        rw [hTgraph, hb]
        exact funVecApply_mem v.1.2 x.1
      exact ⟨ha ▸ x.2, ha ▸ hmem⟩
    · rintro ⟨haL, hba⟩
      refine ⟨⟨a, haL⟩, Prod.ext rfl ?_⟩
      have hmem : (a, b) ∈ v.1.1 := by
        rw [← hTgraph]
        exact hba
      exact (mem_funVector_iff v.1.2).mp hmem
  change IsLineTranslation (equivGraph (flatSubmoduleToPerm hAffSp hTh hL v))
  rw [hTdom]
  rcases hL.exists_two_ne with ⟨o, _, _, _, _⟩
  have hrk : rank {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x} ≠ 2 := by
    have huniv : {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact translationSpace_of_isThalesian hAffSp hTh o x
    rw [huniv]
    have h3 := hAffSp.three_le_rank
    intro h2
    rw [h2] at h3
    norm_num at h3
  exact hT.equivRestrict_isLineTranslation hAffSp hrk hL

/-- **Theorem 20.1.3 (1)**: The group `Sym_X^#(L)` of line translations of `L` in a Thalesian
affine space `X` is isomorphic to the additive group `(vec L, +)` of `flatSubmodule`. -/
noncomputable def symSharpEquivFlatSubmodule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃+ Additive (symSharp hAffSp hL) := by
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  letI := funVectorModule hAffSp hTh
  have hLne : ∃ o : X, o ∈ L := by
    rcases hL.exists_two_ne with ⟨a, ha, _, _, _⟩
    exact ⟨a, ha⟩
  let o : L := ⟨Classical.choose hLne, Classical.choose_spec hLne⟩
  let φ : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) →+ Additive (symSharp hAffSp hL) :=
    { toFun := fun v => Additive.ofMul
        ⟨flatSubmoduleToPerm hAffSp hTh hL v,
          flatSubmoduleToPerm_mem_symSharp hAffSp hTh hL v⟩
      map_zero' := by
        apply Additive.toMul.injective
        apply Subtype.ext
        ext x
        exact funVecApply_zeroVec hAffSp x.1
      map_add' := fun u v => by
        apply Additive.toMul.injective
        apply Subtype.ext
        ext x
        change funVecApply (u.1.2.vecAdd hAffSp v.1.2) x.1 =
          funVecApply u.1.2 (funVecApply v.1.2 x.1)
        have hcomm : vecAdd u.1.1 v.1.1 = vecAdd v.1.1 u.1.1 :=
          vecAdd_comm_of_isThalesian hAffSp hTh u.1.2.1 v.1.2.1
        have h1 := funVecApply_vecAdd hAffSp v.1.2 u.1.2 x.1
        have hmem : (x.1, funVecApply (u.1.2.vecAdd hAffSp v.1.2) x.1) ∈ vecAdd v.1.1 u.1.1 := by
          rw [← hcomm]
          exact funVecApply_mem (u.1.2.vecAdd hAffSp v.1.2) x.1
        rw [(mem_funVector_iff (v.1.2.vecAdd hAffSp u.1.2)).mp hmem, h1] }
  refine AddEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro u v huv
    have hperm : flatSubmoduleToPerm hAffSp hTh hL u = flatSubmoduleToPerm hAffSp hTh hL v :=
      congrArg (fun z => (Additive.toMul z).1) huv
    have ho : funVecApply u.1.2 o.1 = funVecApply v.1.2 o.1 :=
      congrArg (fun f => (f o).1) hperm
    apply Subtype.ext; apply Subtype.ext
    rw [← vec_funVecApply hAffSp u.1.2 o.1, ← vec_funVecApply hAffSp v.1.2 o.1, ho]
  · intro T
    let f : Equiv.Perm L := (Additive.toMul T).1
    have hf : IsLineTranslation (equivGraph f) := (Additive.toMul T).2
    let v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
      ⟨⟨vec o.1 (f o).1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 (f o).1⟩,
        vec_mem_flatSubmodule hAffSp hTh hL o (f o)⟩
    refine ⟨v, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    have hT1 : IsLineTranslation (equivGraph (flatSubmoduleToPerm hAffSp hTh hL v)) :=
      flatSubmoduleToPerm_mem_symSharp hAffSp hTh hL v
    have huniq := (isThalesian_iff_existsUnique_lineTranslation hAffSp).mp hTh L hL o.1 o.2 (f o).1
    have hmem1 : (o.1, (f o).1) ∈ equivGraph (flatSubmoduleToPerm hAffSp hTh hL v) := by
      refine ⟨o, Prod.ext rfl ?_⟩
      change (f o).1 = funVecApply v.1.2 o.1
      exact (funVecApply_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 (f o).1)).symm
    have heq : equivGraph (flatSubmoduleToPerm hAffSp hTh hL v) = equivGraph f :=
      huniq.unique ⟨hT1, equivGraph_fst_image _, hmem1⟩ ⟨hf, equivGraph_fst_image _, ⟨o, rfl⟩⟩
    exact equivGraph_injective heq

/-- **Theorem 20.1.3 (2a)**: In a Thalesian affine space, `Sym_X^#(L)` is Abelian. -/
theorem symSharp_mul_comm (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (f g : symSharp hAffSp hL) : f * g = g * f := by
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  let e := symSharpEquivFlatSubmodule hAffSp hTh hL
  have h : Additive.ofMul (f * g) = Additive.ofMul (g * f) := by
    apply e.symm.injective
    rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]
  exact Additive.ofMul.injective h

/-- **Theorem 20.1.3 (2b)**: In a Thalesian affine space, `Sym_X^#(L)` is normal in
`Aff_{R_X}(L)` (and hence in `Sym_X^*(L)`). -/
theorem symSharp_normal_in_affSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) {A T : Equiv.Perm L}
    (hA : A ∈ lineAffSubgroup hAffSp hTh hL) (hT : T ∈ symSharp hAffSp hL) :
    A * T * A⁻¹ ∈ symSharp hAffSp hL := by
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  rcases hA with ⟨f, hf⟩
  let e := symSharpEquivFlatSubmodule hAffSp hTh hL
  let v := e.symm (Additive.ofMul ⟨T, hT⟩)
  have hTv : flatSubmoduleToPerm hAffSp hTh hL v = T := by
    have h1 := e.apply_symm_apply (Additive.ofMul ⟨T, hT⟩)
    exact congrArg (fun z => (Additive.toMul z).1) h1
  have hS : A * T * A⁻¹ = flatSubmoduleToPerm hAffSp hTh hL (f v) := by
    ext x
    change (A (T (A⁻¹ x))).1 = funVecApply (f v).1.2 x.1
    rw [← hTv]
    have h1 := hf (A⁻¹ x) v
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1
  rw [hS]
  exact flatSubmoduleToPerm_mem_symSharp hAffSp hTh hL (f v)

/-- **Theorem 20.1.3 (3)**: The stabilizer `GL_o(L)` is isomorphic to the automorphism group
`Aut_{R_X}(vec L)` of the `Scalar X`-module `vec L`. -/
noncomputable def glPointSubgroupEquivLinearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) :
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    glPointSubgroup hAffSp hTh hL o ≃*
      (flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) := by
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  letI := funVectorModule hAffSp hTh
  let toFun : glPointSubgroup hAffSp hTh hL o →
      (flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) :=
    fun A => Classical.choose A.2.1
  have htoFun : ∀ (A : glPointSubgroup hAffSp hTh hL o) (x : L)
      (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
      (A.1 ⟨funVecApply v.1.2 x.1,
          funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
        funVecApply (toFun A v).1.2 (A.1 x).1 :=
    fun A => Classical.choose_spec A.2.1
  let φ : glPointSubgroup hAffSp hTh hL o →*
      (flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) :=
    { toFun := toFun
      map_one' := by
        have hfun := lineAffinityLinearEquiv_unique hAffSp hTh hL hL (1 : Equiv.Perm L)
          (toFun 1) (LinearEquiv.refl (Scalar X) _) (htoFun 1) (fun _ _ => rfl)
        exact LinearEquiv.ext (congrFun hfun)
      map_mul' := fun A B => by
        have hcomp : ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
            ((A * B).1 ⟨funVecApply v.1.2 x.1,
                funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
              funVecApply ((toFun A * toFun B) v).1.2 ((A * B).1 x).1 := by
          intro x v
          have hsub : (B.1 ⟨funVecApply v.1.2 x.1,
              funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩ : L) =
              ⟨funVecApply (toFun B v).1.2 (B.1 x).1,
                funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL (toFun B v) (B.1 x)⟩ :=
            Subtype.ext (htoFun B x v)
          change (A.1 (B.1 ⟨funVecApply v.1.2 x.1, _⟩)).1 =
            funVecApply (toFun A (toFun B v)).1.2 (A.1 (B.1 x)).1
          rw [hsub]
          exact htoFun A (B.1 x) (toFun B v)
        have hfun := lineAffinityLinearEquiv_unique hAffSp hTh hL hL (A * B).1
          (toFun (A * B)) (toFun A * toFun B) (htoFun (A * B)) hcomp
        exact LinearEquiv.ext (congrFun hfun) }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · intro A B hAB
    apply Subtype.ext
    ext x
    let v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
      ⟨⟨vec o.1 x.1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1⟩,
        vec_mem_flatSubmodule hAffSp hTh hL o x⟩
    have hx : (⟨funVecApply v.1.2 o.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v o⟩ : L) = x :=
      Subtype.ext (funVecApply_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1))
    have hA := htoFun A o v
    have hB := htoFun B o v
    rw [hx, A.2.2] at hA
    rw [hx, B.2.2] at hB
    change toFun A = toFun B at hAB
    rw [hA, hB, hAB]
  · intro f
    let mkPerm : (flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) → L → L := fun g x =>
      let v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
        ⟨⟨vec o.1 x.1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1⟩,
          vec_mem_flatSubmodule hAffSp hTh hL o x⟩
      ⟨funVecApply (g v).1.2 o.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL (g v) o⟩
    have hmk_comp : ∀ (g h : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) (x : L),
        mkPerm g (mkPerm h x) = mkPerm (h.trans g) x := by
      intro g h x
      apply Subtype.ext
      let v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
        ⟨⟨vec o.1 x.1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1⟩,
          vec_mem_flatSubmodule hAffSp hTh hL o x⟩
      have hvec : (⟨⟨vec o.1 (mkPerm h x).1,
          isFunVector_vec_of_isThalesian hAffSp hTh o.1 (mkPerm h x).1⟩,
          vec_mem_flatSubmodule hAffSp hTh hL o (mkPerm h x)⟩ :
            flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) = h v := by
        apply Subtype.ext; apply Subtype.ext
        exact vec_funVecApply hAffSp (h v).1.2 o.1
      change funVecApply (g _).1.2 o.1 = funVecApply (g (h v)).1.2 o.1
      rw [hvec]
    let A : Equiv.Perm L :=
      { toFun := mkPerm f
        invFun := mkPerm f.symm
        left_inv := fun x => by
          rw [hmk_comp, LinearEquiv.self_trans_symm]
          apply Subtype.ext
          exact funVecApply_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1)
        right_inv := fun x => by
          rw [hmk_comp, LinearEquiv.symm_trans_self]
          apply Subtype.ext
          exact funVecApply_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1) }
    have hAo : A o = o := by
      apply Subtype.ext
      let v0 : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
        ⟨⟨vec o.1 o.1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 o.1⟩,
          vec_mem_flatSubmodule hAffSp hTh hL o o⟩
      have hv0 : v0 = 0 := by
        apply Subtype.ext; apply Subtype.ext
        exact (zeroVec_eq_vec hAffSp o.1).symm
      change funVecApply (f v0).1.2 o.1 = o.1
      rw [hv0, map_zero]
      exact funVecApply_zeroVec hAffSp o.1
    have hAaff : ∀ (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)),
        (A ⟨funVecApply v.1.2 x.1,
            funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
          funVecApply (f v).1.2 (A x).1 := by
      intro x v
      let y : L := ⟨funVecApply v.1.2 x.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩
      let vx : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
        ⟨⟨vec o.1 x.1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1⟩,
          vec_mem_flatSubmodule hAffSp hTh hL o x⟩
      let vy : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
        ⟨⟨vec o.1 y.1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 y.1⟩,
          vec_mem_flatSubmodule hAffSp hTh hL o y⟩
      have hvy : vy = vx + v := by
        apply Subtype.ext; apply Subtype.ext
        change vec o.1 y.1 = vecAdd (vec o.1 x.1) v.1.1
        rw [← vec_funVecApply hAffSp v.1.2 x.1]
        exact (vecAdd_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 x.1)
          (isFunVector_vec_of_isThalesian hAffSp hTh x.1 y.1)).symm
      change funVecApply (f vy).1.2 o.1 = funVecApply (f v).1.2 (funVecApply (f vx).1.2 o.1)
      rw [hvy, map_add]
      exact funVecApply_vecAdd hAffSp (f vx).1.2 (f v).1.2 o.1
    refine ⟨⟨A, ⟨f, hAaff⟩, hAo⟩, ?_⟩
    have hfun := lineAffinityLinearEquiv_unique hAffSp hTh hL hL A
      (toFun ⟨A, ⟨f, hAaff⟩, hAo⟩) f (htoFun ⟨A, ⟨f, hAaff⟩, hAo⟩) hAaff
    exact LinearEquiv.ext (congrFun hfun)

/-- **Theorem 20.1.3 (4)**: `Aff_{R_X}(L)` is the internal semidirect product of `Sym_X^#(L)`
and `GL_o(L)`. -/
theorem affSubgroup_semidirect (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) :
    symSharp hAffSp hL ⊓ glPointSubgroup hAffSp hTh hL o = ⊥ ∧
    ∀ A ∈ lineAffSubgroup hAffSp hTh hL,
      ∃ T ∈ symSharp hAffSp hL, ∃ G ∈ glPointSubgroup hAffSp hTh hL o, A = T * G := by
  constructor
  · rw [eq_bot_iff]
    intro T ⟨hTsharp, _, hTo⟩
    have huniq := (isThalesian_iff_existsUnique_lineTranslation hAffSp).mp hTh L hL o.1 o.2 o.1
    have heq : equivGraph T = equivGraph (1 : Equiv.Perm L) := by
      refine huniq.unique ⟨hTsharp, equivGraph_fst_image _,
        ⟨o, Prod.ext rfl (congrArg Subtype.val hTo.symm)⟩⟩ ?_
      exact ⟨(symSharp hAffSp hL).one_mem, equivGraph_fst_image _, ⟨o, rfl⟩⟩
    exact Subgroup.mem_bot.mpr (equivGraph_injective heq)
  · intro A hA
    let v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
      ⟨⟨vec o.1 (A o).1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 (A o).1⟩,
        vec_mem_flatSubmodule hAffSp hTh hL o (A o)⟩
    let T := flatSubmoduleToPerm hAffSp hTh hL v
    have hT : T ∈ symSharp hAffSp hL := flatSubmoduleToPerm_mem_symSharp hAffSp hTh hL v
    have hTo : T o = A o := Subtype.ext
      (funVecApply_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 (A o).1))
    refine ⟨T, hT, T⁻¹ * A, ⟨?_, ?_⟩, by simp⟩
    · exact (lineAffSubgroup hAffSp hTh hL).mul_mem
        ((lineAffSubgroup hAffSp hTh hL).inv_mem
          (symStar_le_affSubgroup hAffSp hTh hL (symSharp_le_symStar hAffSp hL hT))) hA
    · change T⁻¹ (A o) = o
      rw [← hTo, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- **Theorem 20.1.3 (5)**: `Sym_X^*(L)` is the internal semidirect product of `Sym_X^#(L)`
and `Sym_o^*(L)`. -/
theorem symStar_semidirect (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) :
    symSharp hAffSp hL ⊓ symStarPointSubgroup hAffSp hL o = ⊥ ∧
    ∀ A ∈ symStar hAffSp hL,
      ∃ T ∈ symSharp hAffSp hL, ∃ G ∈ symStarPointSubgroup hAffSp hL o, A = T * G := by
  constructor
  · rw [eq_bot_iff]
    intro T ⟨hTsharp, hTstar, hTo⟩
    have hmem : T ∈ symSharp hAffSp hL ⊓ glPointSubgroup hAffSp hTh hL o :=
      ⟨hTsharp, symStar_le_affSubgroup hAffSp hTh hL hTstar, hTo⟩
    rw [(affSubgroup_semidirect hAffSp hTh hL o).1] at hmem
    exact hmem
  · intro A hA
    let v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) :=
      ⟨⟨vec o.1 (A o).1, isFunVector_vec_of_isThalesian hAffSp hTh o.1 (A o).1⟩,
        vec_mem_flatSubmodule hAffSp hTh hL o (A o)⟩
    let T := flatSubmoduleToPerm hAffSp hTh hL v
    have hT : T ∈ symSharp hAffSp hL := flatSubmoduleToPerm_mem_symSharp hAffSp hTh hL v
    have hTo : T o = A o := Subtype.ext
      (funVecApply_vec hAffSp (isFunVector_vec_of_isThalesian hAffSp hTh o.1 (A o).1))
    refine ⟨T, hT, T⁻¹ * A, ⟨?_, ?_⟩, by simp⟩
    · exact (symStar hAffSp hL).mul_mem
        ((symStar hAffSp hL).inv_mem (symSharp_le_symStar hAffSp hL hT)) hA
    · change T⁻¹ (A o) = o
      rw [← hTo, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

private lemma symSharp_comm_iff_relComp_comm (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) :
    (∀ f g : symSharp hAffSp hL, f * g = g * f) ↔
      ∀ S₁ S₂ : Set (X × X), IsLineTranslation S₁ → IsLineTranslation S₂ →
        Prod.fst '' S₁ = L → Prod.snd '' S₁ = L →
        Prod.fst '' S₂ = L → Prod.snd '' S₂ = L →
        relComp S₁ S₂ = relComp S₂ S₁ := by
  constructor
  · intro hcomm S₁ S₂ hS₁ hS₂ h₁d h₁r h₂d h₂r
    rcases exists_equiv_of_isLineTranslation hS₁ h₁d h₁r with ⟨f₁, rfl⟩
    rcases exists_equiv_of_isLineTranslation hS₂ h₂d h₂r with ⟨f₂, rfl⟩
    rw [← equivGraph_mul, ← equivGraph_mul]
    exact congrArg equivGraph (congrArg Subtype.val (hcomm ⟨f₁, hS₁⟩ ⟨f₂, hS₂⟩))
  · intro hcomm f g
    apply Subtype.ext
    apply equivGraph_injective
    rw [Subgroup.coe_mul, Subgroup.coe_mul, equivGraph_mul, equivGraph_mul]
    exact hcomm (equivGraph f.1) (equivGraph g.1) f.2 g.2
      (equivGraph_fst_image _) (equivGraph_snd_image _)
      (equivGraph_fst_image _) (equivGraph_snd_image _)

/-- **Theorem 20.1.6**: For an affine space `X`, the following are equivalent:
1. `X` is Thalesian;
2. for every line `L` in `X`, `Sym_X^#(L)` is Abelian;
3. for some concurrent lines `L, Λ` in `X`, `Sym_X^#(L)` and `Sym_X^#(Λ)` are Abelian. -/
theorem thalesian_symSharp_comm_tfae (hAffSp : IsAffineSpace X) :
    List.TFAE
      [ IsThalesian X
      , ∀ (L : Set X) (hL : IsLine L), ∀ f g : symSharp hAffSp hL, f * g = g * f
      , ∃ (L Λ : Set X) (hL : IsLine L) (hΛ : IsLine Λ), Concurrent L Λ ∧
          (∀ f g : symSharp hAffSp hL, f * g = g * f) ∧
          (∀ f g : symSharp hAffSp hΛ, f * g = g * f) ] := by
  tfae_have 1 → 2 := fun hTh L hL => symSharp_mul_comm hAffSp hTh hL
  tfae_have 2 → 3 := by
    intro h2
    rcases ((thalesian_tfae hAffSp).out 2 3).mp
      (fun L hL => (symSharp_comm_iff_relComp_comm hAffSp hL).mp (h2 L hL)) with
      ⟨L, Λ, hL, hΛ, hinter, hne, _, _⟩
    exact ⟨L, Λ, hL, hΛ, Concurrent.of_inter_nonempty_ne hL hΛ hne hinter, h2 L hL, h2 Λ hΛ⟩
  tfae_have 3 → 1 := by
    rintro ⟨L, Λ, hL, hΛ, hconc, hLcomm, hΛcomm⟩
    refine ((thalesian_tfae hAffSp).out 3 1).mp ?_
    rcases hconc.2.2 with ⟨o, ho, _⟩
    exact ⟨L, Λ, hL, hΛ, ⟨o, ho⟩, hconc.ne,
      (symSharp_comm_iff_relComp_comm hAffSp hL).mp hLcomm,
      (symSharp_comm_iff_relComp_comm hAffSp hΛ).mp hΛcomm⟩
  tfae_finish

end Section20_1

end Liner
