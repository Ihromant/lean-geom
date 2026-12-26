import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Span.Basic
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Thales
import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.VectorAlgebra
import LeanGeom.Liner.Isomorphisms.ModuleGeometry

/-!
# Isomorphisms of Desarguesian Affine Spaces (Chapter 18, §18.2)

This file formalizes §18.2 of *Liner Geometry*:
- Induced bijections on vectors and scalars (`LinerEquiv.mapFunVector`, `LinerEquiv.mapScalar`,
  `LinerEquiv.mapScalarRingEquiv`) and **Proposition 18.2.1** (Exercise 18.2.2).
- **Theorem 18.2.3** (Claims 18.2.4–18.2.8): characterization of liner isomorphisms between
  Desarguesian affine spaces via vector/scalar bijections.
- **Proposition 18.2.9** and **Theorem 18.2.10** (Corollary 18.2.11): coordinate isomorphism
  `X ≃ (B →₀ Scalar X)` from a maximal independent set.
- **Theorem 18.2.12**: an affine space is Desarguesian iff it is isomorphic to an `R`-module
  over a division ring `R ≠ {0, 1}`.
- **Theorem 18.2.13** and **Corollary 18.2.14**: extension of bijections between maximal
  independent sets and isomorphic classification of Desarguesian affine spaces.
-/

namespace Liner

universe u

open scoped Cardinal

section InducedMaps

variable {X Y : Type u} [Liner X] [Liner Y]

lemma LinerEquiv.symm_apply_apply (e : LinerEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.left_inv x

lemma LinerEquiv.isPartialInj_relConj (e : LinerEquiv X Y) {R : Set (X × X)}
    (hR : IsPartialInj R) : IsPartialInj (relConj e R) := by
  refine ⟨fun x y₁ y₂ h₁ h₂ => ?_, fun x₁ x₂ y h₁ h₂ => ?_⟩
  · exact e.symm.injective (hR.1 _ _ _ h₁ h₂)
  · exact e.symm.injective (hR.2 _ _ _ h₁ h₂)

lemma LinerEquiv.isLineAffinity_relConj (e : LinerEquiv X Y) {A : Set (X × X)}
    (hA : IsLineAffinity A) : IsLineAffinity (relConj e A) :=
  ⟨e.isPartialInj_relConj hA.1,
    by rw [relConj_fst_image]; exact (e.isLine_image_iff _).mpr hA.2.1,
    by rw [relConj_snd_image]; exact (e.isLine_image_iff _).mpr hA.2.2.1,
    e.inLineAffMonoid_relConj hA.2.2.2⟩

lemma LinerEquiv.affEquiv_iff (e : LinerEquiv X Y) (a b c x y z : X) :
    AffEquiv (e a) (e b) (e c) (e x) (e y) (e z) ↔ AffEquiv a b c x y z := by
  constructor
  · rintro ⟨A, hA, ha, hb, hc⟩
    exact ⟨relConj e.symm A, e.symm.isLineAffinity_relConj hA, ha, hb, hc⟩
  · rintro ⟨A, hA, ha, hb, hc⟩
    have hinv : ∀ u : X, e.symm (e u) = u := e.left_inv
    refine ⟨relConj e A, e.isLineAffinity_relConj hA, ?_, ?_, ?_⟩
    · change (e.symm (e a), e.symm (e x)) ∈ A; rw [hinv, hinv]; exact ha
    · change (e.symm (e b), e.symm (e y)) ∈ A; rw [hinv, hinv]; exact hb
    · change (e.symm (e c), e.symm (e z)) ∈ A; rw [hinv, hinv]; exact hc

lemma LinerEquiv.isLineTriple_iff (e : LinerEquiv X Y) (a b c : X) :
    IsLineTriple (e a) (e b) (e c) ↔ IsLineTriple a b c := by
  constructor
  · rintro ⟨hne, hmem⟩
    exact ⟨fun h => hne (congrArg e h), e.mem_line_iff.mp hmem⟩
  · rintro ⟨hne, hmem⟩
    exact ⟨fun h => hne (e.injective h), e.mem_line_iff.mpr hmem⟩

lemma LinerEquiv.isDesarguesianTriple_iff (e : LinerEquiv X Y) (a b c : X) :
    IsDesarguesianTriple (e a) (e b) (e c) ↔ IsDesarguesianTriple a b c := by
  constructor
  · rintro ⟨hlt, huniq⟩
    refine ⟨(e.isLineTriple_iff a b c).mp hlt, fun x z hxz => ?_⟩
    rcases huniq (e x) (e z) (fun h => hxz (e.injective h)) with ⟨y', ⟨hy'mem, hy'aff⟩, hy'u⟩
    refine ⟨e.symm y', ⟨?_, ?_⟩, fun y ⟨hymem, hyaff⟩ => ?_⟩
    · rw [← e.mem_line_iff, e.apply_symm_apply]
      exact hy'mem
    · rw [← e.affEquiv_iff, e.apply_symm_apply]
      exact hy'aff
    · have := hy'u (e y) ⟨e.mem_line_iff.mpr hymem, (e.affEquiv_iff x y z a b c).mpr hyaff⟩
      exact e.injective (by rw [this, e.apply_symm_apply])
  · rintro ⟨hlt, huniq⟩
    refine ⟨(e.isLineTriple_iff a b c).mpr hlt, fun x' z' hxz' => ?_⟩
    rcases huniq (e.symm x') (e.symm z') (fun h => hxz' (e.symm.injective h)) with
      ⟨y, ⟨hymem, hyaff⟩, hyu⟩
    refine ⟨e y, ⟨?_, ?_⟩, fun y' ⟨hy'mem, hy'aff⟩ => ?_⟩
    · have := e.mem_line_iff.mpr hymem
      simpa only [e.apply_symm_apply] using this
    · have := (e.affEquiv_iff (e.symm x') y (e.symm z') a b c).mpr hyaff
      simpa only [e.apply_symm_apply] using this
    · have h1 : e.symm y' ∈ line (e.symm x') (e.symm z') := by
        rw [← e.mem_line_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact hy'mem
      have h2 : AffEquiv (e.symm x') (e.symm y') (e.symm z') a b c := by
        rw [← e.affEquiv_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
        exact hy'aff
      have := hyu (e.symm y') ⟨h1, h2⟩
      exact e.symm.injective (this.trans (e.left_inv y).symm)

/-- Image of a triple-set under a liner isomorphism. -/
def tripleConj (e : LinerEquiv X Y) (s : Set (X × X × X)) : Set (Y × Y × Y) :=
  {t : Y × Y × Y | (e.symm t.1, e.symm t.2.1, e.symm t.2.2) ∈ s}

lemma relConj_vec (e : LinerEquiv X Y) (x y : X) :
    relConj e (vec x y) = vec (e x) (e y) := by
  ext ⟨u, v⟩
  simp only [relConj, vec, Set.mem_ofPred_eq]
  rw [← e.traEquiv_iff (e.symm u) (e.symm v) x y, e.apply_symm_apply, e.apply_symm_apply]

lemma tripleConj_portion (e : LinerEquiv X Y) (z v u : X) :
    tripleConj e (portion z v u) = portion (e z) (e v) (e u) := by
  ext ⟨a, b, c⟩
  simp only [tripleConj, portion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlt, haff⟩
    have h1 := (e.isLineTriple_iff (e.symm a) (e.symm b) (e.symm c)).mpr hlt
    have h2 := (e.affEquiv_iff (e.symm a) (e.symm b) (e.symm c) z v u).mpr haff
    simpa only [e.apply_symm_apply] using And.intro h1 h2
  · rintro ⟨hlt, haff⟩
    have h1 : IsLineTriple (e.symm a) (e.symm b) (e.symm c) := by
      rw [← e.isLineTriple_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      exact hlt
    have h2 : AffEquiv (e.symm a) (e.symm b) (e.symm c) z v u := by
      rw [← e.affEquiv_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      exact haff
    exact ⟨h1, h2⟩

lemma LinerEquiv.isFunVector_relConj (e : LinerEquiv X Y) {v : Set (X × X)}
    (hv : IsFunVector v) : IsFunVector (relConj e v) := by
  rcases hv with ⟨⟨x, y, rfl⟩, hfun⟩
  refine ⟨⟨e x, e y, relConj_vec e x y⟩, fun u => ?_⟩
  rcases hfun (e.symm u) with ⟨w, hw, hwu⟩
  refine ⟨e w, ?_, fun w' hw' => ?_⟩
  · change (e.symm u, e.symm (e w)) ∈ vec x y
    rw [e.symm_apply_apply]
    exact hw
  · have := hwu (e.symm w') hw'
    exact e.symm.injective (this.trans (e.left_inv w).symm)

lemma LinerEquiv.isScalar_tripleConj (e : LinerEquiv X Y) {s : Set (X × X × X)}
    (hs : IsScalar s) : IsScalar (tripleConj e s) := by
  rcases hs with ⟨z, v, u, hDes, rfl⟩
  exact ⟨e z, e v, e u, (e.isDesarguesianTriple_iff z v u).mpr hDes, tripleConj_portion e z v u⟩

/-- Induced bijection `FunVector X ≃ FunVector Y` for a liner isomorphism `e : LinerEquiv X Y`. -/
def LinerEquiv.mapFunVector (e : LinerEquiv X Y) : FunVector X ≃ FunVector Y where
  toFun v := ⟨relConj e v.1, e.isFunVector_relConj v.2⟩
  invFun w := ⟨relConj e.symm w.1, e.symm.isFunVector_relConj w.2⟩
  left_inv v := Subtype.ext (by
    ext ⟨a, b⟩
    change (e.symm (e.symm.symm a), e.symm (e.symm.symm b)) ∈ v.1 ↔ (a, b) ∈ v.1
    rw [e.symm.apply_symm_apply, e.symm.apply_symm_apply])
  right_inv w := Subtype.ext (by
    ext ⟨a, b⟩
    change (e (e.symm a), e (e.symm b)) ∈ w.1 ↔ (a, b) ∈ w.1
    rw [e.apply_symm_apply, e.apply_symm_apply])

/-- Induced bijection `Scalar X ≃ Scalar Y` for a liner isomorphism `e : LinerEquiv X Y`. -/
def LinerEquiv.mapScalar (e : LinerEquiv X Y) : Scalar X ≃ Scalar Y where
  toFun s := ⟨tripleConj e s.1, e.isScalar_tripleConj s.2⟩
  invFun t := ⟨tripleConj e.symm t.1, e.symm.isScalar_tripleConj t.2⟩
  left_inv s := Subtype.ext (by
    ext ⟨a, b, c⟩
    change (e.symm (e.symm.symm a), e.symm (e.symm.symm b), e.symm (e.symm.symm c)) ∈ s.1 ↔
      (a, b, c) ∈ s.1
    rw [e.symm.apply_symm_apply, e.symm.apply_symm_apply, e.symm.apply_symm_apply])
  right_inv t := Subtype.ext (by
    ext ⟨a, b, c⟩
    change (e (e.symm a), e (e.symm b), e (e.symm c)) ∈ t.1 ↔ (a, b, c) ∈ t.1
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply])

lemma tripleConj_zeroScalar (e : LinerEquiv X Y) :
    tripleConj e (zeroScalar X) = zeroScalar Y := by
  ext ⟨a, b, c⟩
  simp only [tripleConj, zeroScalar, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨e.symm.injective h1, fun h => h2 (congrArg e.symm h)⟩,
    fun ⟨h1, h2⟩ => ⟨congrArg e.symm h1, fun h => h2 (e.symm.injective h)⟩⟩

lemma tripleConj_portionMul (e : LinerEquiv X Y) (α β : Set (X × X × X)) :
    tripleConj e (portionMul α β) = portionMul (tripleConj e α) (tripleConj e β) := by
  by_cases hβ : β = zeroScalar X
  · subst hβ
    rw [portionMul_zeroScalar, tripleConj_zeroScalar, portionMul_zeroScalar]
  · have hβ' : tripleConj e β ≠ zeroScalar Y := by
      intro h
      apply hβ
      ext ⟨a, b, c⟩
      have hmem : (e a, e b, e c) ∈ tripleConj e β ↔ (e a, e b, e c) ∈ zeroScalar Y := by
        rw [h]
      simp only [tripleConj, zeroScalar, Set.mem_ofPred_eq] at hmem
      simpa only [zeroScalar, Set.mem_ofPred_eq, e.symm_apply_apply, ne_eq,
        e.injective.eq_iff] using hmem
    ext ⟨a, b, c⟩
    simp only [portionMul, ite_eq_right hβ, ite_eq_right hβ']
    simp only [tripleConj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, h1, h2⟩
      refine ⟨e y, ?_, ?_⟩
      · simpa only [e.symm_apply_apply] using h1
      · simpa only [e.symm_apply_apply] using h2
    · rintro ⟨y', h1, h2⟩
      exact ⟨e.symm y', h1, h2⟩

lemma relConj_vecAdd (e : LinerEquiv X Y) (u v : Set (X × X)) :
    relConj e (vecAdd u v) = vecAdd (relConj e u) (relConj e v) := by
  unfold vecAdd
  exact relConj_relComp e v u

lemma relConj_scalarVecMul (e : LinerEquiv X Y) (s : Set (X × X × X)) (v : Set (X × X)) :
    relConj e (scalarVecMul s v) = scalarVecMul (tripleConj e s) (relConj e v) := by
  ext ⟨a, b⟩
  simp only [relConj, scalarVecMul, tripleConj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hzv, ⟨h1, h2⟩ | hmem⟩
    · exact ⟨e z, by simpa only [e.symm_apply_apply] using hzv,
        Or.inl ⟨e.symm.injective h1,
          e.symm.injective (by simpa only [e.symm_apply_apply] using h2)⟩⟩
    · exact ⟨e z, by simpa only [e.symm_apply_apply] using hzv,
        Or.inr (by simpa only [e.symm_apply_apply] using hmem)⟩
  · rintro ⟨z', hzv, ⟨h1, h2⟩ | hmem⟩
    · exact ⟨e.symm z', hzv, Or.inl ⟨congrArg e.symm h1, congrArg e.symm h2⟩⟩
    · exact ⟨e.symm z', hzv, Or.inr hmem⟩

lemma tripleConj_thalesianScalarAdd (e : LinerEquiv X Y) (α β : Set (X × X × X)) :
    tripleConj e (thalesianScalarAdd α β) =
      thalesianScalarAdd (tripleConj e α) (tripleConj e β) := by
  ext ⟨a, b, c⟩
  simp only [tripleConj, thalesianScalarAdd, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hlt, x, y, hx, hy, hsum⟩
    refine ⟨?_, e x, e y, ?_, ?_, ?_⟩
    · have := (e.isLineTriple_iff (e.symm a) (e.symm b) (e.symm c)).mpr hlt
      simpa only [e.apply_symm_apply] using this
    · simpa only [e.symm_apply_apply] using hx
    · simpa only [e.symm_apply_apply] using hy
    · have h := congrArg (relConj e) hsum
      rw [relConj_vecAdd, relConj_vec, relConj_vec, relConj_vec,
        e.apply_symm_apply, e.apply_symm_apply] at h
      exact h
  · rintro ⟨hlt, x', y', hx', hy', hsum⟩
    refine ⟨?_, e.symm x', e.symm y', hx', hy', ?_⟩
    · rw [← e.isLineTriple_iff, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      exact hlt
    · have h := congrArg (relConj e.symm) hsum
      rw [relConj_vecAdd, relConj_vec, relConj_vec, relConj_vec] at h
      exact h

/-- **Proposition 18.2.1** (and **Exercise 18.2.2**). For every liner isomorphism
`e : LinerEquiv X Y` between Thalesian affine spaces, the induced bijections
`e.mapFunVector` and `e.mapScalar` preserve scalar multiplication, scalar addition,
vector addition, scalar-vector multiplication, and point-vector translation. -/
theorem linerEquiv_map_props (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)
    (hThX : IsThalesian X) (e : LinerEquiv X Y) :
    have hThY : IsThalesian Y := e.isThalesian_iff.mp hThX
    letI := thalesianScalarDivisionRing hAffX hThX
    letI := thalesianScalarDivisionRing hAffY hThY
    letI := funVectorAddCommGroup hAffX hThX
    letI := funVectorAddCommGroup hAffY hThY
    letI := funVectorModule hAffX hThX
    letI := funVectorModule hAffY hThY
    (∀ s t : Scalar X, e.mapScalar (s * t) = e.mapScalar s * e.mapScalar t) ∧
    (∀ s t : Scalar X, e.mapScalar (s + t) = e.mapScalar s + e.mapScalar t) ∧
    (∀ u v : FunVector X, e.mapFunVector (u + v) = e.mapFunVector u + e.mapFunVector v) ∧
    (∀ (s : Scalar X) (v : FunVector X),
      e.mapFunVector (s • v) = e.mapScalar s • e.mapFunVector v) ∧
    (∀ (o : X) (v : FunVector X),
      e (funVecApply v.2 o) = funVecApply (e.mapFunVector v).2 (e o)) := by
  have hThY : IsThalesian Y := e.isThalesian_iff.mp hThX
  let := thalesianScalarDivisionRing hAffX hThX
  let := thalesianScalarDivisionRing hAffY hThY
  let := funVectorAddCommGroup hAffX hThX
  let := funVectorAddCommGroup hAffY hThY
  let := funVectorModule hAffX hThX
  let := funVectorModule hAffY hThY
  refine ⟨fun s t => Subtype.ext (tripleConj_portionMul e s.1 t.1),
    fun s t => Subtype.ext (tripleConj_thalesianScalarAdd e s.1 t.1),
    fun u v => Subtype.ext (relConj_vecAdd e u.1 v.1),
    fun s v => Subtype.ext (relConj_scalarVecMul e s.1 v.1),
    fun o v => ?_⟩
  have hmem : (e o, e (funVecApply v.2 o)) ∈ (e.mapFunVector v).1 := by
    change (e.symm (e o), e.symm (e (funVecApply v.2 o))) ∈ v.1
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact funVecApply_mem v.2 o
  exact (mem_funVector_iff (e.mapFunVector v).2).mp hmem

/-- Induced ring isomorphism `Scalar X ≃+* Scalar Y` for a liner isomorphism between
Thalesian affine spaces. -/
noncomputable def LinerEquiv.mapScalarRingEquiv (hAffX : IsAffineSpace X)
    (hAffY : IsAffineSpace Y) (hThX : IsThalesian X) (e : LinerEquiv X Y) :
    have hThY : IsThalesian Y := e.isThalesian_iff.mp hThX
    letI := thalesianScalarDivisionRing hAffX hThX
    letI := thalesianScalarDivisionRing hAffY hThY
    Scalar X ≃+* Scalar Y := by
  have hThY : IsThalesian Y := e.isThalesian_iff.mp hThX
  letI := thalesianScalarDivisionRing hAffX hThX
  letI := thalesianScalarDivisionRing hAffY hThY
  have hprops := linerEquiv_map_props hAffX hAffY hThX e
  exact RingEquiv.mk e.mapScalar hprops.1 hprops.2.1

end InducedMaps

section Characterization

variable {X Y : Type u} [Liner X] [Liner Y]

/-- **Theorem 18.2.3** (with **Claims 18.2.4–18.2.8**). A function `F : X → Y` between two
Desarguesian affine spaces is a liner isomorphism if and only if there exist bijections
`Fvec : FunVector X ≃ FunVector Y` and `Fsc : Scalar X ≃ Scalar Y` preserving scalar
multiplication, scalar addition, vector addition, scalar-vector multiplication, and
translation from some base point `o ∈ X`. -/
theorem exists_linerEquiv_iff_of_isDesarguesian
    (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)
    (hDesX : IsDesarguesian X) (hDesY : IsDesarguesian Y) (F : X → Y) :
    have hThX : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDesX (isProclus_of_isPlayfair hAffX.isPlayfair)
    have hThY : IsThalesian Y :=
      isThalesian_of_isDesarguesian_isProclus hDesY (isProclus_of_isPlayfair hAffY.isPlayfair)
    letI := thalesianScalarDivisionRing hAffX hThX
    letI := thalesianScalarDivisionRing hAffY hThY
    letI := funVectorAddCommGroup hAffX hThX
    letI := funVectorAddCommGroup hAffY hThY
    letI := funVectorModule hAffX hThX
    letI := funVectorModule hAffY hThY
    (∃ e : LinerEquiv X Y, (e : X → Y) = F) ↔
      ∃ (Fvec : FunVector X ≃ FunVector Y) (Fsc : Scalar X ≃ Scalar Y),
        (∀ s t : Scalar X, Fsc (s * t) = Fsc s * Fsc t) ∧
        (∀ s t : Scalar X, Fsc (s + t) = Fsc s + Fsc t) ∧
        (∀ u v : FunVector X, Fvec (u + v) = Fvec u + Fvec v) ∧
        (∀ (s : Scalar X) (v : FunVector X), Fvec (s • v) = Fsc s • Fvec v) ∧
        ∃ o : X, ∀ v : FunVector X, F (funVecApply v.2 o) = funVecApply (Fvec v).2 (F o) := by
  have hThX : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDesX (isProclus_of_isPlayfair hAffX.isPlayfair)
  have hThY : IsThalesian Y :=
    isThalesian_of_isDesarguesian_isProclus hDesY (isProclus_of_isPlayfair hAffY.isPlayfair)
  let := thalesianScalarDivisionRing hAffX hThX
  let := thalesianScalarDivisionRing hAffY hThY
  let := funVectorAddCommGroup hAffX hThX
  let := funVectorAddCommGroup hAffY hThY
  let := funVectorModule hAffX hThX
  let := funVectorModule hAffY hThY
  have hallX := ((isThalesian_vectors_tfae hAffX).out 1 2).mp hThX
  have hallY := ((isThalesian_vectors_tfae hAffY).out 1 2).mp hThY
  constructor
  · rintro ⟨e, rfl⟩
    have hprops := linerEquiv_map_props hAffX hAffY hThX e
    rcases hAffX.nonempty with ⟨o⟩
    exact ⟨e.mapFunVector, e.mapScalar, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
      o, fun v => hprops.2.2.2.2 o v⟩
  · rintro ⟨Fvec, Fsc, _, _, hadd, hsmul, o, ho⟩
    -- Claim 18.2.4
    have hclaim4 : ∀ x : X,
        (⟨vec (F o) (F x), hallY _ ⟨F o, F x, rfl⟩⟩ : FunVector Y) =
          Fvec ⟨vec o x, hallX _ ⟨o, x, rfl⟩⟩ := by
      intro x
      set vx : FunVector X := ⟨vec o x, hallX _ ⟨o, x, rfl⟩⟩
      have h1 : F x = funVecApply (Fvec vx).2 (F o) := by
        have hox : funVecApply vx.2 o = x := funVecApply_vec hAffX vx.2
        rw [← hox, ho vx]
      apply Subtype.ext
      rw [h1]
      exact vec_funVecApply hAffY (Fvec vx).2 (F o)
    -- Claim 18.2.5
    have hclaim5 : ∀ x y : X,
        (⟨vec (F x) (F y), hallY _ ⟨F x, F y, rfl⟩⟩ : FunVector Y) =
          Fvec ⟨vec x y, hallX _ ⟨x, y, rfl⟩⟩ := by
      intro x y
      set vox : FunVector X := ⟨vec o x, hallX _ ⟨o, x, rfl⟩⟩
      set voy : FunVector X := ⟨vec o y, hallX _ ⟨o, y, rfl⟩⟩
      set vxy : FunVector X := ⟨vec x y, hallX _ ⟨x, y, rfl⟩⟩
      set wox : FunVector Y := ⟨vec (F o) (F x), hallY _ ⟨F o, F x, rfl⟩⟩
      set woy : FunVector Y := ⟨vec (F o) (F y), hallY _ ⟨F o, F y, rfl⟩⟩
      set wxy : FunVector Y := ⟨vec (F x) (F y), hallY _ ⟨F x, F y, rfl⟩⟩
      have hsumX : vox + vxy = voy := Subtype.ext (vecAdd_vec hAffX vox.2 vxy.2)
      have hsumY : wox + wxy = woy := Subtype.ext (vecAdd_vec hAffY wox.2 wxy.2)
      have hwx : wox = Fvec vox := hclaim4 x
      have hwy : woy = Fvec voy := hclaim4 y
      have hEq : wox + wxy = wox + Fvec vxy := by
        rw [hsumY, hwy, ← hsumX, hadd, ← hwx]
      exact add_left_cancel hEq
    -- Claim 18.2.6
    have hFinj : Function.Injective F := by
      intro x y hxy
      have h1 : Fvec ⟨vec o x, hallX _ ⟨o, x, rfl⟩⟩ = Fvec ⟨vec o y, hallX _ ⟨o, y, rfl⟩⟩ := by
        rw [← hclaim4 x, ← hclaim4 y, hxy]
      have h2 : vec o x = vec o y := congrArg Subtype.val (Fvec.injective h1)
      have hmem : (o, x) ∈ vec o y := h2 ▸ mem_vec_self hAffX o x
      exact ((hallX _ ⟨o, y, rfl⟩).2 o).unique hmem (mem_vec_self hAffX o y)
    -- Claim 18.2.7
    have hFsurj : Function.Surjective F := by
      intro y
      set w : FunVector Y := ⟨vec (F o) y, hallY _ ⟨F o, y, rfl⟩⟩
      set v : FunVector X := Fvec.symm w
      refine ⟨funVecApply v.2 o, ?_⟩
      rw [ho v, Equiv.apply_symm_apply]
      exact funVecApply_vec hAffY w.2
    -- Claim 18.2.8
    have hmapL : ∀ x y z : X, L (F x) (F y) (F z) ↔ L x y z := by
      intro x y z
      rw [(isDesarguesian_iff_L_eq_scalarVecMul hAffX hThX).mp hDesX,
        (isDesarguesian_iff_L_eq_scalarVecMul hAffY hThY).mp hDesY]
      constructor
      · rintro ⟨t, ht, heq⟩
        set s : Scalar X := Fsc.symm ⟨t, ht⟩
        refine ⟨s.1, s.2, ?_⟩
        have h1 : Fvec ⟨vec x y, hallX _ ⟨x, y, rfl⟩⟩ =
            Fvec (s • ⟨vec x z, hallX _ ⟨x, z, rfl⟩⟩) := by
          rw [hsmul, ← hclaim5 x y, ← hclaim5 x z]
          apply Subtype.ext
          change vec (F x) (F y) = scalarVecMul (Fsc s).1 (vec (F x) (F z))
          rw [Equiv.apply_symm_apply]
          exact heq
        exact congrArg Subtype.val (Fvec.injective h1)
      · rintro ⟨s, hs, heq⟩
        refine ⟨(Fsc ⟨s, hs⟩).1, (Fsc ⟨s, hs⟩).2, ?_⟩
        have h1 : (⟨vec x y, hallX _ ⟨x, y, rfl⟩⟩ : FunVector X) =
            (⟨s, hs⟩ : Scalar X) • ⟨vec x z, hallX _ ⟨x, z, rfl⟩⟩ := Subtype.ext heq
        have h2 := congrArg Fvec h1
        rw [hsmul, ← hclaim5 x y, ← hclaim5 x z] at h2
        exact congrArg Subtype.val h2
    exact ⟨⟨Equiv.ofBijective F ⟨hFinj, hFsurj⟩, fun {x y z} => hmapL x y z⟩, rfl⟩

end Characterization

section Coordinates

variable {X : Type u} [Liner X]

/-- **Proposition 18.2.9.** For a subset `M ⊆ X` of a Desarguesian affine space, `o ∈ M`,
and `B = M \ {o}`, the flat hull of `M` consists of all `x ∈ X` whose radius vector `vec o x`
is a finite `Scalar X`-linear combination of `{vec o b | b ∈ B}`. -/
theorem flatHull_eq_linearComb_of_isDesarguesian
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} {o : X} (ho : o ∈ M) :
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    have hall : ∀ v : Set (X × X), IsVector v → IsFunVector v :=
      ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
    flatHull M = {x : X | ∃ c : (M \ {o} : Set X) →₀ Scalar X,
      (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
        c.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))} := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have hall := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  let B : Set X := M \ {o}
  let rad : X → FunVector X := fun x => ⟨vec o x, hall _ ⟨o, x, rfl⟩⟩
  have hrad_inj : Function.Injective rad := by
    intro x y hxy
    have hveq : vec o x = vec o y := congrArg Subtype.val hxy
    have hmem : (o, x) ∈ vec o y := hveq ▸ mem_vec_self hAffSp o x
    exact ((hall _ ⟨o, y, rfl⟩).2 o).unique hmem (mem_vec_self hAffSp o y)
  let N : Submodule (Scalar X) (FunVector X) := Submodule.span (Scalar X) (rad '' B)
  let S : Set X := {x : X | ∃ c : B →₀ Scalar X, rad x = c.sum (fun b r => r • rad b.1)}
  have hS_eq : rad '' S = (N : Set (FunVector X)) := by
    ext v
    constructor
    · rintro ⟨x, ⟨c, hx⟩, rfl⟩
      rw [hx]
      exact Submodule.sum_mem N fun b _ =>
        Submodule.smul_mem N _ (Submodule.subset_span ⟨b.1, b.2, rfl⟩)
    · intro hv
      refine Submodule.span_induction (p := fun v _ => v ∈ rad '' S) ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, hb, rfl⟩
        exact ⟨b, ⟨Finsupp.single ⟨b, hb⟩ 1, by simp [Finsupp.sum_single_index]⟩, rfl⟩
      · refine ⟨o, ⟨0, ?_⟩, ?_⟩
        · rw [Finsupp.sum_zero_index]
          exact Subtype.ext (zeroVec_eq_vec hAffSp o).symm
        · exact Subtype.ext (zeroVec_eq_vec hAffSp o).symm
      · rintro _ _ _ _ ⟨x, ⟨c, hx⟩, rfl⟩ ⟨y, ⟨d, hy⟩, rfl⟩
        set z := funVecApply (rad x + rad y).2 o
        have hrz : rad z = rad x + rad y := Subtype.ext (vec_funVecApply hAffSp (rad x + rad y).2 o)
        refine ⟨z, ⟨c + d, ?_⟩, hrz⟩
        rw [hrz, hx, hy, Finsupp.sum_add_index'
          (fun b => zero_smul (Scalar X) (rad b.1))
          (fun b r s => add_smul r s (rad b.1))]
      · rintro s _ _ ⟨x, ⟨c, hx⟩, rfl⟩
        set z := funVecApply (s • rad x).2 o
        have hrz : rad z = s • rad x := Subtype.ext (vec_funVecApply hAffSp (s • rad x).2 o)
        refine ⟨z, ⟨c.mapRange (s * ·) (mul_zero s), ?_⟩, hrz⟩
        rw [hrz, hx, Finsupp.sum_mapRange_index (fun b => zero_smul (Scalar X) (rad b.1))]
        simp only [Finsupp.sum, Finset.smul_sum, mul_smul]
  have hoS : o ∈ S :=
    ⟨0, by rw [Finsupp.sum_zero_index]; exact Subtype.ext (zeroVec_eq_vec hAffSp o).symm⟩
  have hMS : M ⊆ S := by
    intro x hx
    by_cases hxo : x = o
    · subst hxo; exact hoS
    · exact ⟨Finsupp.single ⟨x, ⟨hx, hxo⟩⟩ 1, by simp [Finsupp.sum_single_index]⟩
  have hS_flat : IsFlat S :=
    (isFlat_iff_radiusVec_isSubmodule hAffSp hDes hoS).mpr ⟨N, by
      rw [← hS_eq]
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hv⟩; exact ⟨x, hx, Subtype.ext hv.symm⟩⟩
  apply Set.Subset.antisymm (flatHull_minimal hS_flat hMS)
  have hoF : o ∈ flatHull M := subset_flatHull M ho
  have hF_sub := (isFlat_iff_radiusVec_isSubmodule hAffSp hDes hoF).mp (isFlat_flatHull M)
  rcases hF_sub with ⟨K, hK⟩
  have hNK : N ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hK]
    exact ⟨b, subset_flatHull M hb.1, rfl⟩
  intro x hx
  have hrx : rad x ∈ (K : Set (FunVector X)) :=
    hNK (by rw [← SetLike.mem_coe, ← hS_eq]; exact ⟨x, hx, rfl⟩)
  rw [hK] at hrx
  rcases hrx with ⟨y, hy, hyx⟩
  have hxy : x = y := hrad_inj (Subtype.ext hyx)
  exact hxy ▸ hy

/-- **Theorem 18.2.10.** Let `M` be a maximal independent set in a Desarguesian affine space `X`,
`o ∈ M`, and `B = M \ {o}`. Then every `x ∈ X` has a unique coordinate representation
`c_x : B →₀ Scalar X` with `vec o x = ∑ b ∈ B, c_x b • vec o b`, and `x ↦ c_x` is a
liner isomorphism `X ≃ (B →₀ Scalar X)`. -/
theorem existsUnique_coords_of_isMaximalIndependent
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)
    {o : X} (ho : o ∈ M) (x : X) :
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := funVectorAddCommGroup hAffSp hTh
    letI := funVectorModule hAffSp hTh
    have hall : ∀ v : Set (X × X), IsVector v → IsFunVector v :=
      ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
    ∃! c : (M \ {o} : Set X) →₀ Scalar X,
      (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
        c.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have hall := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  have hEx : HasExchange X := (isRanked_iff_hasExchange).mp hAffSp.isRanked
  have hspan : flatHull M = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM
    simpa only [Set.empty_union] using this
  have hex : ∃ c : (M \ {o} : Set X) →₀ Scalar X,
      (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
        c.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) := by
    have hx : x ∈ flatHull M := hspan ▸ Set.mem_univ x
    rw [flatHull_eq_linearComb_of_isDesarguesian hAffSp hDes ho] at hx
    exact hx
  rcases hex with ⟨c, hc⟩
  refine ⟨c, hc, fun c' hc' => ?_⟩
  by_contra hne
  have hdiff_ne : c' - c ≠ 0 := sub_ne_zero.mpr hne
  rcases Finsupp.support_nonempty_iff.mpr hdiff_ne with ⟨p, hp⟩
  have hp_ne : (c' - c) p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hzero : (c' - c).sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ :
    FunVector X)) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), ← hc', ← hc, sub_self]
  let d : (M \ {o} : Set X) →₀ Scalar X :=
    (c' - c).mapRange (fun r => -((c' - c) p)⁻¹ * r) (mul_zero _)
  have hdp : d p = -1 := by
    dsimp only [d]
    rw [Finsupp.mapRange_apply, neg_mul, inv_mul_cancel₀ hp_ne]
  have hd_sum : d.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) = 0 := by
    dsimp only [d]
    rw [Finsupp.sum_mapRange_index
      (fun b => zero_smul (Scalar X) (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))]
    simp only [Finsupp.sum, mul_smul, ← Finset.smul_sum]
    change (-((c' - c) p)⁻¹) •
      (c' - c).sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) = 0
    rw [hzero, smul_zero]
  have hpo : p.1 ≠ o := p.2.2
  have ho_Mp : o ∈ M \ {p.1} := ⟨ho, hpo.symm⟩
  let f : ((M \ {p.1}) \ {o} : Set X) →₀ Scalar X :=
    d.comapDomain (fun b => ⟨b.1, b.2.1.1, b.2.2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (fun z : (M \ {o} : Set X) => z.1) h))
  have hp_mem : p.1 ∈ flatHull (M \ {p.1}) := by
    rw [flatHull_eq_linearComb_of_isDesarguesian hAffSp hDes ho_Mp]
    refine ⟨f, ?_⟩
    have hsplit : (⟨vec o p.1, hall _ ⟨o, p.1, rfl⟩⟩ : FunVector X) =
        (d.erase p).sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) := by
      have h1 := Finsupp.sum_add_index' (f := d.erase p) (g := Finsupp.single p (d p))
        (h := fun (b : (M \ {o} : Set X)) (r : Scalar X) =>
          r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
      rw [Finsupp.erase_add_single, hd_sum,
        Finsupp.sum_single_index (h := fun (b : (M \ {o} : Set X)) (r : Scalar X) =>
          r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))
          (zero_smul (Scalar X) _),
        hdp, neg_one_smul] at h1
      exact (eq_of_sub_eq_zero (by rw [← sub_eq_add_neg] at h1; exact h1.symm)).symm
    rw [hsplit]
    dsimp only [f]
    simp only [Finsupp.sum]
    refine Finset.sum_bij
      (fun b hb => ⟨b.1, ⟨b.2.1, fun h => (Finsupp.mem_support_iff.mp hb) (by
        have : b = p := Subtype.ext h
        rw [this, Finsupp.erase_same])⟩, b.2.2⟩)
      ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finsupp.mem_support_iff] at hb ⊢
      have hbp : b ≠ p := fun h => hb (by rw [h, Finsupp.erase_same])
      rw [Finsupp.erase_ne hbp] at hb
      exact hb
    · intro a _ b _ h
      exact Subtype.ext (congrArg (fun z : ((M \ {p.1}) \ {o} : Set X) => z.1) h)
    · intro b hb
      rw [Finsupp.mem_support_iff] at hb
      refine ⟨⟨b.1, b.2.1.1, b.2.2⟩, ?_, rfl⟩
      have hne : (⟨b.1, b.2.1.1, b.2.2⟩ : (M \ {o} : Set X)) ≠ p :=
        fun h => b.2.1.2 (congrArg Subtype.val h)
      rw [Finsupp.mem_support_iff, Finsupp.erase_ne hne]
      exact hb
    · intro b hb
      have hbp : b ≠ p := fun h => (Finsupp.mem_support_iff.mp hb) (by rw [h, Finsupp.erase_same])
      exact congrArg (· • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) (Finsupp.erase_ne hbp)
  have hind : IsIndependent M := (isIndependent_iff_relIndependent_empty M).mpr hM.2.1
  exact hind p.1 p.2.1 hp_mem

/-- **Theorem 18.2.10** (liner isomorphism). The coordinate map `X ≃ ((M \ {o}) →₀ Scalar X)`
associated to a maximal independent set `M` with origin `o ∈ M`. -/
noncomputable def coordLinerEquiv (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)
    {o : X} (ho : o ∈ M) :
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := thalesianScalarDivisionRing hAffSp hTh
    letI := moduleLiner (Scalar X) ((M \ {o} : Set X) →₀ Scalar X)
    LinerEquiv X ((M \ {o} : Set X) →₀ Scalar X) := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  letI := thalesianScalarDivisionRing hAffSp hTh
  letI := funVectorAddCommGroup hAffSp hTh
  letI := funVectorModule hAffSp hTh
  letI := moduleLiner (Scalar X) ((M \ {o} : Set X) →₀ Scalar X)
  have hall := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  let c : X → ((M \ {o} : Set X) →₀ Scalar X) :=
    fun x => Classical.choose (existsUnique_coords_of_isMaximalIndependent hAffSp hDes hM ho x)
  have hc_spec : ∀ x : X,
      (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
        (c x).sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) :=
    fun x => (Classical.choose_spec
      (existsUnique_coords_of_isMaximalIndependent hAffSp hDes hM ho x)).1
  have hc_uniq : ∀ (x : X) (d : (M \ {o} : Set X) →₀ Scalar X),
      (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
        d.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) →
      d = c x :=
    fun x d hd => (Classical.choose_spec
      (existsUnique_coords_of_isMaximalIndependent hAffSp hDes hM ho x)).2 d hd
  have hcinj : Function.Injective c := by
    intro x y hxy
    have hveq : vec o x = vec o y := by
      have hfun : (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
          ⟨vec o y, hall _ ⟨o, y, rfl⟩⟩ := by
        rw [hc_spec x, hxy, ← hc_spec y]
      exact congrArg Subtype.val hfun
    have hmem : (o, x) ∈ vec o y := hveq ▸ mem_vec_self hAffSp o x
    exact ((hall _ ⟨o, y, rfl⟩).2 o).unique hmem (mem_vec_self hAffSp o y)
  have hcsurj : Function.Surjective c := by
    intro d
    set v : FunVector X :=
      d.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))
    set x := funVecApply v.2 o
    refine ⟨x, (hc_uniq x d (Subtype.ext (vec_funVecApply hAffSp v.2 o))).symm⟩
  have hmapL : ∀ x y z : X, L (c x) (c y) (c z) ↔ L x y z := by
    intro x y z
    rw [(isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s.1, s.2, ?_⟩
      have hcy : c y = c x + s • (c z - c x) := by rw [← hs, add_sub_cancel]
      have hsum : (⟨vec o y, hall _ ⟨o, y, rfl⟩⟩ : FunVector X) =
          (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) +
            s • ((⟨vec o z, hall _ ⟨o, z, rfl⟩⟩ : FunVector X) -
              (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X)) := by
        rw [hc_spec y, hcy,
          Finsupp.sum_add_index'
            (fun b => zero_smul (Scalar X) (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))
            (fun b r t => add_smul r t (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)),
          ← hc_spec x]
        congr 1
        rw [hc_spec z, hc_spec x, ← Finsupp.sum_sub_index
          (fun b r t => sub_smul r t (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))]
        simp only [Finsupp.sum, Finset.smul_sum]
        trans ∑ b ∈ (c z - c x).support,
          (s • (c z - c x)) b • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)
        · refine Finset.sum_subset (Finsupp.support_smul (b := s) (g := c z - c x)) fun b _ hb => ?_
          rw [Finsupp.notMem_support_iff] at hb
          rw [hb, zero_smul]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
      have hox_xy : (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) +
          (⟨vec x y, hall _ ⟨x, y, rfl⟩⟩ : FunVector X) =
          (⟨vec o y, hall _ ⟨o, y, rfl⟩⟩ : FunVector X) :=
        Subtype.ext (vecAdd_vec hAffSp (hall _ ⟨o, x, rfl⟩) (hall _ ⟨x, y, rfl⟩))
      have hox_xz : (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) +
          (⟨vec x z, hall _ ⟨x, z, rfl⟩⟩ : FunVector X) =
          (⟨vec o z, hall _ ⟨o, z, rfl⟩⟩ : FunVector X) :=
        Subtype.ext (vecAdd_vec hAffSp (hall _ ⟨o, x, rfl⟩) (hall _ ⟨x, z, rfl⟩))
      have hxz : (⟨vec o z, hall _ ⟨o, z, rfl⟩⟩ : FunVector X) -
          (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =
          (⟨vec x z, hall _ ⟨x, z, rfl⟩⟩ : FunVector X) :=
        (eq_sub_of_add_eq' hox_xz).symm
      have hxy : (⟨vec x y, hall _ ⟨x, y, rfl⟩⟩ : FunVector X) =
          s • (⟨vec x z, hall _ ⟨x, z, rfl⟩⟩ : FunVector X) := by
        apply add_left_cancel (a := (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X))
        rw [hox_xy, hsum, hxz]
      exact congrArg Subtype.val hxy
    · rintro ⟨s, hs, hvec⟩
      refine ⟨⟨s, hs⟩, ?_⟩
      have hox_xy : (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) +
          (⟨vec x y, hall _ ⟨x, y, rfl⟩⟩ : FunVector X) =
          (⟨vec o y, hall _ ⟨o, y, rfl⟩⟩ : FunVector X) :=
        Subtype.ext (vecAdd_vec hAffSp (hall _ ⟨o, x, rfl⟩) (hall _ ⟨x, y, rfl⟩))
      have hox_xz : (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) +
          (⟨vec x z, hall _ ⟨x, z, rfl⟩⟩ : FunVector X) =
          (⟨vec o z, hall _ ⟨o, z, rfl⟩⟩ : FunVector X) :=
        Subtype.ext (vecAdd_vec hAffSp (hall _ ⟨o, x, rfl⟩) (hall _ ⟨x, z, rfl⟩))
      have hxz : (⟨vec x z, hall _ ⟨x, z, rfl⟩⟩ : FunVector X) =
          (⟨vec o z, hall _ ⟨o, z, rfl⟩⟩ : FunVector X) -
            (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) :=
        eq_sub_of_add_eq' hox_xz
      have hxy : (⟨vec x y, hall _ ⟨x, y, rfl⟩⟩ : FunVector X) =
          (⟨s, hs⟩ : Scalar X) • (⟨vec x z, hall _ ⟨x, z, rfl⟩⟩ : FunVector X) :=
        Subtype.ext hvec
      have hcy : c x + (⟨s, hs⟩ : Scalar X) • (c z - c x) = c y := by
        apply hc_uniq y
        rw [Finsupp.sum_add_index'
            (fun b => zero_smul (Scalar X) (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))
            (fun b r t => add_smul r t (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X)),
          ← hc_spec x, ← hox_xy, hxy, hxz]
        congr 1
        rw [hc_spec z, hc_spec x, ← Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)]
        simp only [Finsupp.sum, Finset.smul_sum]
        symm
        trans (∑ b ∈ (c z - c x).support,
          ((⟨s, hs⟩ : Scalar X) • (c z - c x)) b •
            (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X) : FunVector X)
        · refine Finset.sum_subset
            (Finsupp.support_smul (b := (⟨s, hs⟩ : Scalar X)) (g := c z - c x))
            fun b _ hb => ?_
          rw [Finsupp.notMem_support_iff] at hb
          rw [hb, zero_smul]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
      rw [← hcy, add_sub_cancel_left]
  exact ⟨Equiv.ofBijective c ⟨hcinj, hcsurj⟩, fun {x y z} => hmapL x y z⟩

/-- **Corollary 18.2.11.** Every Desarguesian affine space `X` is isomorphic to
`B →₀ Scalar X` for a type `B` of cardinality `cardSubOne (rank Set.univ)`. -/
theorem exists_coordLinerEquiv_of_isDesarguesian
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) :
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := thalesianScalarDivisionRing hAffSp hTh
    ∃ B : Type u, #B = cardSubOne (rank (Set.univ : Set X)) ∧
      letI := moduleLiner (Scalar X) (B →₀ Scalar X)
      Nonempty (LinerEquiv X (B →₀ Scalar X)) := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  let := thalesianScalarDivisionRing hAffSp hTh
  rcases hAffSp.nonempty with ⟨o⟩
  have hind : IsRelIndependent (∅ : Set X) ({o} : Set X) := by
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    simp [flatHull_empty]
  rcases exists_maximal_relIndependent ∅ (Set.univ : Set X) (Set.subset_univ _) hind with
    ⟨M, hoM, hM⟩
  have ho : o ∈ M := hoM (Set.mem_singleton o)
  have hEx : HasExchange X := (isRanked_iff_hasExchange).mp hAffSp.isRanked
  have hmkM : #M = rank (Set.univ : Set X) :=
    mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hM
  refine ⟨(M \ {o} : Set X), ?_, ⟨coordLinerEquiv hAffSp hDes hM ho⟩⟩
  rw [mk_sdiff_singleton_eq_sub_one ho, hmkM]

/-- **Theorem 18.2.12.** An affine space `X` is Desarguesian if and only if `X` is isomorphic
to an `R`-module over a division ring `R ≠ {0, 1}`. -/
theorem isDesarguesian_iff_exists_moduleLiner (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔
      ∃ (R : Type u) (_ : DivisionRing R) (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
        (∃ r : R, r ≠ 0 ∧ r ≠ 1) ∧
        letI := moduleLiner R M
        Nonempty (LinerEquiv X M) := by
  constructor
  · intro hDes
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    let := thalesianScalarDivisionRing hAffSp hTh
    rcases exists_coordLinerEquiv_of_isDesarguesian hAffSp hDes with ⟨B, _, ⟨e⟩⟩
    refine ⟨Scalar X, inferInstance, B →₀ Scalar X, inferInstance, inferInstance, ?_, ⟨e⟩⟩
    rcases hAffSp.exists_two_ne with ⟨a, b, hab⟩
    rcases hAffSp.isLong_three.exists_third_point hab with ⟨c, hc, hca, hcb⟩
    have hsc : IsScalar (portion a c b) :=
      ⟨a, c, b, (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes a c b ⟨hab, hc⟩,
        rfl⟩
    refine ⟨⟨portion a c b, hsc⟩, ?_, ?_⟩
    · intro h0
      exact hca ((portion_eq_zeroScalar_iff hAffSp ⟨hab, hc⟩).mp (congrArg Subtype.val h0))
    · intro h1
      exact hcb ((portion_eq_oneScalar_iff hAffSp ⟨hab, hc⟩).mp (congrArg Subtype.val h1))
  · rintro ⟨R, _, M, _, _, _, ⟨e⟩⟩
    let := moduleLiner R M
    exact e.isDesarguesian_iff.mpr (moduleLiner_isDesarguesian R M)

/-- **Theorem 18.2.13.** Let `X, Y` be Desarguesian affine spaces, `I : Scalar X ≃+* Scalar Y`,
and `M_X, M_Y` maximal independent sets in `X, Y`. Every bijection `f : M_X ≃ M_Y` extends
to a unique liner isomorphism `F : LinerEquiv X Y` inducing `I` on scalars. -/
theorem existsUnique_linerEquiv_of_maximalIndependent_equiv
    {Y : Type u} [Liner Y]
    (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)
    (hDesX : IsDesarguesian X) (hDesY : IsDesarguesian Y)
    {MX : Set X} {MY : Set Y}
    (hMX : IsMaximalRelIndependent ∅ (Set.univ : Set X) MX)
    (hMY : IsMaximalRelIndependent ∅ (Set.univ : Set Y) MY)
    (f : MX ≃ MY)
    (I : let hThX := isThalesian_of_isDesarguesian_isProclus hDesX
           (isProclus_of_isPlayfair hAffX.isPlayfair)
         let hThY := isThalesian_of_isDesarguesian_isProclus hDesY
           (isProclus_of_isPlayfair hAffY.isPlayfair)
         letI := thalesianScalarDivisionRing hAffX hThX
         letI := thalesianScalarDivisionRing hAffY hThY
         Scalar X ≃+* Scalar Y) :
    have hThX : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDesX (isProclus_of_isPlayfair hAffX.isPlayfair)
    have hThY : IsThalesian Y :=
      isThalesian_of_isDesarguesian_isProclus hDesY (isProclus_of_isPlayfair hAffY.isPlayfair)
    letI := thalesianScalarDivisionRing hAffX hThX
    letI := thalesianScalarDivisionRing hAffY hThY
    ∃! F : LinerEquiv X Y,
      (∀ x : MX, F x.1 = (f x).1) ∧
      F.mapScalarRingEquiv hAffX hAffY hThX = I := by
  have hThX : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDesX (isProclus_of_isPlayfair hAffX.isPlayfair)
  have hThY : IsThalesian Y :=
    isThalesian_of_isDesarguesian_isProclus hDesY (isProclus_of_isPlayfair hAffY.isPlayfair)
  let := thalesianScalarDivisionRing hAffX hThX
  let := thalesianScalarDivisionRing hAffY hThY
  let := funVectorAddCommGroup hAffX hThX
  let := funVectorAddCommGroup hAffY hThY
  let := funVectorModule hAffX hThX
  let := funVectorModule hAffY hThY
  have hallX := ((isThalesian_vectors_tfae hAffX).out 1 2).mp hThX
  have hallY := ((isThalesian_vectors_tfae hAffY).out 1 2).mp hThY
  have hMX_ne : MX.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hEx : HasExchange X := (isRanked_iff_hasExchange).mp hAffX.isRanked
    have hmk := mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hMX
    rw [h, Cardinal.mk_eq_zero] at hmk
    have := hAffX.three_le_rank
    rw [← hmk] at this
    norm_num at this
  rcases hMX_ne with ⟨o, ho⟩
  let o' : Y := (f ⟨o, ho⟩).1
  have ho' : o' ∈ MY := (f ⟨o, ho⟩).2
  let eX := coordLinerEquiv hAffX hDesX hMX ho
  let eY := coordLinerEquiv hAffY hDesY hMY ho'
  let fB : (MX \ {o} : Set X) ≃ (MY \ {o'} : Set Y) :=
    { toFun := fun b => ⟨(f ⟨b.1, b.2.1⟩).1, (f ⟨b.1, b.2.1⟩).2, fun h =>
        b.2.2 (congrArg Subtype.val (f.injective (Subtype.ext h)))⟩
      invFun := fun b' => ⟨(f.symm ⟨b'.1, b'.2.1⟩).1, (f.symm ⟨b'.1, b'.2.1⟩).2, fun h =>
        b'.2.2 (by
          have : (⟨b'.1, b'.2.1⟩ : MY) = f ⟨o, ho⟩ := by
            rw [← f.apply_symm_apply ⟨b'.1, b'.2.1⟩]
            congr 1
            exact Subtype.ext h
          exact congrArg Subtype.val this)⟩
      left_inv := fun b => Subtype.ext (by simp)
      right_inv := fun b' => Subtype.ext (by simp) }
  let gEquiv : ((MX \ {o} : Set X) →₀ Scalar X) ≃ ((MY \ {o'} : Set Y) →₀ Scalar Y) :=
    { toFun := fun c => (c.mapRange I I.map_zero).equivMapDomain fB
      invFun := fun d => (d.equivMapDomain fB.symm).mapRange I.symm I.symm.map_zero
      left_inv := fun c => by
        ext b
        simp [Finsupp.equivMapDomain_apply]
      right_inv := fun d => by
        ext b'
        simp [Finsupp.equivMapDomain_apply] }
  let := moduleLiner (Scalar X) ((MX \ {o} : Set X) →₀ Scalar X)
  let := moduleLiner (Scalar Y) ((MY \ {o'} : Set Y) →₀ Scalar Y)
  have hg_add : ∀ c₁ c₂, gEquiv (c₁ + c₂) = gEquiv c₁ + gEquiv c₂ := by
    intro c₁ c₂; ext b'; simp [gEquiv, Finsupp.equivMapDomain_apply]
  have hg_sub : ∀ c₁ c₂, gEquiv (c₁ - c₂) = gEquiv c₁ - gEquiv c₂ := by
    intro c₁ c₂; ext b'; simp [gEquiv, Finsupp.equivMapDomain_apply]
  have hg_smul : ∀ (s : Scalar X) c, gEquiv (s • c) = I s • gEquiv c := by
    intro s c; ext b'; simp [gEquiv, Finsupp.equivMapDomain_apply]
  let gLiner : LinerEquiv ((MX \ {o} : Set X) →₀ Scalar X) ((MY \ {o'} : Set Y) →₀ Scalar Y) :=
    { toEquiv := gEquiv
      map_L_iff := fun {x y z} => by
        constructor
        · rintro ⟨t, ht⟩
          refine ⟨I.symm t, ?_⟩
          apply gEquiv.injective
          rw [hg_sub, hg_smul, I.apply_symm_apply, hg_sub]
          exact ht
        · rintro ⟨s, hs⟩
          refine ⟨I s, ?_⟩
          change gEquiv y - gEquiv x = I s • (gEquiv z - gEquiv x)
          rw [← hg_sub, hs, hg_smul, hg_sub] }
  let F : LinerEquiv X Y :=
    { toEquiv := (eX.toEquiv.trans gLiner.toEquiv).trans eY.toEquiv.symm
      map_L_iff := fun {x y z} => by
        change L (eY.symm (gLiner (eX x))) (eY.symm (gLiner (eX y))) (eY.symm (gLiner (eX z))) ↔
          L x y z
        rw [eY.symm.map_L_iff, gLiner.map_L_iff, eX.map_L_iff] }
  have hF_ext : ∀ x : MX, F x.1 = (f x).1 := by
    intro x
    have heX_val : ∀ (a : X) (d : (MX \ {o} : Set X) →₀ Scalar X),
        (⟨vec o a, hallX _ ⟨o, a, rfl⟩⟩ : FunVector X) =
          d.sum (fun b r => r • (⟨vec o b.1, hallX _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) →
        eX a = d := fun a d hd =>
      ((Classical.choose_spec
        (existsUnique_coords_of_isMaximalIndependent hAffX hDesX hMX ho a)).2 d hd).symm
    have heY_val : ∀ (a : Y) (d : (MY \ {o'} : Set Y) →₀ Scalar Y),
        (⟨vec o' a, hallY _ ⟨o', a, rfl⟩⟩ : FunVector Y) =
          d.sum (fun b r => r • (⟨vec o' b.1, hallY _ ⟨o', b.1, rfl⟩⟩ : FunVector Y)) →
        eY a = d := fun a d hd =>
      ((Classical.choose_spec
        (existsUnique_coords_of_isMaximalIndependent hAffY hDesY hMY ho' a)).2 d hd).symm
    by_cases hxo : x.1 = o
    · have hx : x = ⟨o, ho⟩ := Subtype.ext hxo
      subst hx
      have heXo : eX o = 0 := heX_val o 0 (by
        rw [Finsupp.sum_zero_index]; exact Subtype.ext (zeroVec_eq_vec hAffX o).symm)
      have heYo' : eY o' = 0 := heY_val o' 0 (by
        rw [Finsupp.sum_zero_index]; exact Subtype.ext (zeroVec_eq_vec hAffY o').symm)
      change eY.symm (gLiner (eX o)) = o'
      rw [heXo]
      have hg0 : gLiner 0 = 0 := by ext b'; simp [gLiner, gEquiv]
      rw [hg0, ← heYo', eY.symm_apply_apply]
    · set b : (MX \ {o} : Set X) := ⟨x.1, x.2, hxo⟩
      have heXb : eX x.1 = Finsupp.single b 1 := heX_val x.1 (Finsupp.single b 1) (by
        simp [Finsupp.sum_single_index]; rfl)
      have heYfb : eY (f x).1 = Finsupp.single (fB b) 1 := heY_val (f x).1 (Finsupp.single (fB b) 1)
        (by simp [Finsupp.sum_single_index, fB]; rfl)
      change eY.symm (gLiner (eX x.1)) = (f x).1
      rw [heXb]
      have hgb : gLiner (Finsupp.single b 1) = Finsupp.single (fB b) 1 := by
        ext b'
        simp only [gLiner, gEquiv, Finsupp.equivMapDomain_apply, Finsupp.mapRange_apply]
        by_cases h : fB b = b'
        · subst h; simp
        · have h' : b ≠ fB.symm b' := fun heq => h (by rw [heq, fB.apply_symm_apply])
          simp [h, h']
      rw [hgb, ← heYfb, eY.symm_apply_apply]
  have hF_sc : F.mapScalarRingEquiv hAffX hAffY hThX = I := by
    ext s
    have hB_ne : (MX \ {o} : Set X).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hMX_sub : MX ⊆ {o} := fun a ha => by
        by_contra hao
        exact (Set.eq_empty_iff_forall_notMem.mp h a) ⟨ha, hao⟩
      have hEx : HasExchange X := (isRanked_iff_hasExchange).mp hAffX.isRanked
      have hmk := mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hMX
      have hle : #MX ≤ 1 := (Cardinal.mk_le_mk_of_subset hMX_sub).trans (by simp)
      rw [hmk] at hle
      have := hAffX.three_le_rank.trans hle
      norm_num at this
    rcases hB_ne with ⟨b, hb⟩
    have hbo : b ≠ o := hb.2
    have hbo' : (f ⟨b, hb.1⟩).1 ≠ o' := fun h =>
      hbo (congrArg Subtype.val (f.injective (Subtype.ext h)))
    set x := funVecApply (s • (⟨vec o b, hallX _ ⟨o, b, rfl⟩⟩ : FunVector X)).2 o
    have hox : (⟨vec o x, hallX _ ⟨o, x, rfl⟩⟩ : FunVector X) =
        s • (⟨vec o b, hallX _ ⟨o, b, rfl⟩⟩ : FunVector X) :=
      Subtype.ext (vec_funVecApply hAffX _ o)
    have hmem_s : (o, x, b) ∈ s.1 := by
      have h1 : vec o x = scalarVecMul s.1 (vec o b) := congrArg Subtype.val hox
      rcases (s.2.existsUnique_mem hbo.symm).exists with ⟨y, hy⟩
      have h2 : scalarVecMul s.1 (vec o b) = vec o y := scalarVecMul_vec hAffX s.2 (Or.inr hy)
      rw [h2] at h1
      have hxy : x = y := ((hallX _ ⟨o, y, rfl⟩).2 o).unique
        (h1 ▸ mem_vec_self hAffX o x) (mem_vec_self hAffX o y)
      exact hxy ▸ hy
    have hmem_Fs : (F o, F x, F b) ∈ (F.mapScalar s).1 := by
      change (F.symm (F o), F.symm (F x), F.symm (F b)) ∈ s.1
      rw [F.symm_apply_apply, F.symm_apply_apply, F.symm_apply_apply]
      exact hmem_s
    have heXx : eX x = Finsupp.single ⟨b, hb⟩ s := by
      apply ((Classical.choose_spec
        (existsUnique_coords_of_isMaximalIndependent hAffX hDesX hMX ho x)).2 _ _).symm
      rw [hox, Finsupp.sum_single_index
        (h := fun (b : (MX \ {o} : Set X)) (r : Scalar X) =>
          r • (⟨vec o b.1, hallX _ ⟨o, b.1, rfl⟩⟩ : FunVector X))
        (zero_smul (Scalar X) _)]
    have heYFx : eY (F x) = Finsupp.single (fB ⟨b, hb⟩) (I s) := by
      change eY (eY.symm (gLiner (eX x))) = _
      rw [eY.apply_symm_apply, heXx]
      ext b'
      simp only [gLiner, gEquiv, Finsupp.equivMapDomain_apply, Finsupp.mapRange_apply]
      by_cases h : fB ⟨b, hb⟩ = b'
      · subst h; simp
      · have h' : (⟨b, hb⟩ : (MX \ {o} : Set X)) ≠ fB.symm b' := fun heq =>
          h (by rw [heq, fB.apply_symm_apply])
        simp [h, h']
    have hvecFx : (⟨vec o' (F x), hallY _ ⟨o', F x, rfl⟩⟩ : FunVector Y) =
        I s • (⟨vec o' (f ⟨b, hb.1⟩).1, hallY _ ⟨o', (f ⟨b, hb.1⟩).1, rfl⟩⟩ : FunVector Y) := by
      have hspec := (Classical.choose_spec
        (existsUnique_coords_of_isMaximalIndependent hAffY hDesY hMY ho' (F x))).1
      change (⟨vec o' (F x), hallY _ ⟨o', F x, rfl⟩⟩ : FunVector Y) =
        (eY (F x)).sum (fun b' r => r • (⟨vec o' b'.1, hallY _ ⟨o', b'.1, rfl⟩⟩ : FunVector Y))
        at hspec
      rw [heYFx, Finsupp.sum_single_index
        (h := fun (b : (MY \ {o'} : Set Y)) (r : Scalar Y) =>
          r • (⟨vec o' b.1, hallY _ ⟨o', b.1, rfl⟩⟩ : FunVector Y))
        (zero_smul (Scalar Y) _)] at hspec
      exact hspec
    have hmem_Is : (o', F x, (f ⟨b, hb.1⟩).1) ∈ (I s).1 := by
      have h1 : vec o' (F x) = scalarVecMul (I s).1 (vec o' (f ⟨b, hb.1⟩).1) :=
        congrArg Subtype.val hvecFx
      rcases ((I s).2.existsUnique_mem hbo'.symm).exists with ⟨y, hy⟩
      have h2 : scalarVecMul (I s).1 (vec o' (f ⟨b, hb.1⟩).1) = vec o' y :=
        scalarVecMul_vec hAffY (I s).2 (Or.inr hy)
      rw [h2] at h1
      have hxy : F x = y := ((hallY _ ⟨o', y, rfl⟩).2 o').unique
        (h1 ▸ mem_vec_self hAffY o' (F x)) (mem_vec_self hAffY o' y)
      exact hxy ▸ hy
    have hFo : F o = o' := hF_ext ⟨o, ho⟩
    have hFb : F b = (f ⟨b, hb.1⟩).1 := hF_ext ⟨b, hb.1⟩
    rw [hFo, hFb] at hmem_Fs
    have hpeq : (F.mapScalar s).1 = (I s).1 := by
      rw [← (F.mapScalar s).2.isPortion.portion_eq_of_mem hAffY hmem_Fs,
        (I s).2.isPortion.portion_eq_of_mem hAffY hmem_Is]
    exact (Set.ext_iff.mp hpeq) _
  refine ⟨F, ⟨hF_ext, hF_sc⟩, fun F' ⟨hF'_ext, hF'_sc⟩ => ?_⟩
  ext x
  have hprops := linerEquiv_map_props hAffX hAffY hThX F
  have hprops' := linerEquiv_map_props hAffX hAffY hThX F'
  have hFo : F o = o' := hF_ext ⟨o, ho⟩
  have hF'o : F' o = o' := hF'_ext ⟨o, ho⟩
  have hvec_eq : ∀ v : FunVector X, F.mapFunVector v = F'.mapFunVector v := by
    intro v
    set a := funVecApply v.2 o
    have hv : v = ⟨vec o a, hallX _ ⟨o, a, rfl⟩⟩ := Subtype.ext (vec_funVecApply hAffX v.2 o).symm
    have hspec := hv.trans (Classical.choose_spec
      (existsUnique_coords_of_isMaximalIndependent hAffX hDesX hMX ho a)).1
    rw [hspec]
    have hmap_sum : ∀ (G : LinerEquiv X Y)
        (d : (MX \ {o} : Set X) →₀ Scalar X),
        G.mapFunVector (d.sum (fun b r => r • (⟨vec o b.1, hallX _ ⟨o, b.1, rfl⟩⟩ : FunVector X))) =
          d.sum (fun b r => G.mapScalar r •
            G.mapFunVector (⟨vec o b.1, hallX _ ⟨o, b.1, rfl⟩⟩ : FunVector X)) := by
      intro G d
      have hpG := linerEquiv_map_props hAffX hAffY hThX G
      let fAdd : FunVector X →+ FunVector Y :=
        { toFun := G.mapFunVector
          map_zero' := Subtype.ext (by
            change relConj G (zeroVec X) = zeroVec Y
            ext ⟨u, w⟩; simp [relConj, zeroVec])
          map_add' := hpG.2.2.1 }
      change fAdd (d.sum _) = _
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun b _ => hpG.2.2.2.1 _ _
    rw [hmap_sum F, hmap_sum F']
    refine Finsupp.sum_congr fun b _ => ?_
    have hsc_eq : F.mapScalar (eX a b) = F'.mapScalar (eX a b) := by
      have : F.mapScalarRingEquiv hAffX hAffY hThX (eX a b) =
          F'.mapScalarRingEquiv hAffX hAffY hThX (eX a b) := by
        rw [hF_sc, hF'_sc]
      exact this
    have hvb_eq : F.mapFunVector ⟨vec o b.1, hallX _ ⟨o, b.1, rfl⟩⟩ =
        F'.mapFunVector ⟨vec o b.1, hallX _ ⟨o, b.1, rfl⟩⟩ := by
      apply Subtype.ext
      change relConj F (vec o b.1) = relConj F' (vec o b.1)
      rw [relConj_vec, relConj_vec, hFo, hF'o, hF_ext ⟨b.1, b.2.1⟩, hF'_ext ⟨b.1, b.2.1⟩]
    exact congrArg₂ (· • ·) hsc_eq hvb_eq
  set vx : FunVector X := ⟨vec o x, hallX _ ⟨o, x, rfl⟩⟩
  have hx : funVecApply vx.2 o = x := funVecApply_vec hAffX vx.2
  rw [← hx, hprops.2.2.2.2 o vx, hprops'.2.2.2.2 o vx, hFo, hF'o, hvec_eq vx]

/-- **Corollary 18.2.14.** Two Desarguesian affine spaces `X, Y` are isomorphic if and only if
they have the same rank and isomorphic scalar division rings. -/
theorem nonempty_linerEquiv_iff_of_isDesarguesian
    {Y : Type u} [Liner Y]
    (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)
    (hDesX : IsDesarguesian X) (hDesY : IsDesarguesian Y) :
    have hThX : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDesX (isProclus_of_isPlayfair hAffX.isPlayfair)
    have hThY : IsThalesian Y :=
      isThalesian_of_isDesarguesian_isProclus hDesY (isProclus_of_isPlayfair hAffY.isPlayfair)
    letI := thalesianScalarDivisionRing hAffX hThX
    letI := thalesianScalarDivisionRing hAffY hThY
    Nonempty (LinerEquiv X Y) ↔
      rank (Set.univ : Set X) = rank (Set.univ : Set Y) ∧
      Nonempty (Scalar X ≃+* Scalar Y) := by
  have hThX : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDesX (isProclus_of_isPlayfair hAffX.isPlayfair)
  have hThY : IsThalesian Y :=
    isThalesian_of_isDesarguesian_isProclus hDesY (isProclus_of_isPlayfair hAffY.isPlayfair)
  let := thalesianScalarDivisionRing hAffX hThX
  let := thalesianScalarDivisionRing hAffY hThY
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, ⟨e.mapScalarRingEquiv hAffX hAffY hThX⟩⟩
    have := e.rank_image (Set.univ : Set X)
    simpa only [Set.image_univ, e.surjective.range_eq] using this.symm
  · rintro ⟨hrk, ⟨I⟩⟩
    have hExX : HasExchange X := (isRanked_iff_hasExchange).mp hAffX.isRanked
    have hExY : HasExchange Y := (isRanked_iff_hasExchange).mp hAffY.isRanked
    rcases exists_maximal_relIndependent ∅ (Set.univ : Set X) (Set.empty_subset _)
      (fun _ h => False.elim h) with ⟨MX, _, hMX⟩
    rcases exists_maximal_relIndependent ∅ (Set.univ : Set Y) (Set.empty_subset _)
      (fun _ h => False.elim h) with ⟨MY, _, hMY⟩
    have hmkX : #MX = rank (Set.univ : Set X) :=
      mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExX _) hMX
    have hmkY : #MY = rank (Set.univ : Set Y) :=
      mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExY _) hMY
    rcases Cardinal.eq.mp (hmkX.trans (hrk.trans hmkY.symm)) with ⟨f⟩
    rcases (existsUnique_linerEquiv_of_maximalIndependent_equiv
      hAffX hAffY hDesX hDesY hMX hMY f I).exists with ⟨F, _⟩
    exact ⟨F⟩

end Coordinates

end Liner
