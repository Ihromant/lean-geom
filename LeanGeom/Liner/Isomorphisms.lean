import LeanGeom.Liner.Isomorphisms.ModuleGeometry
import LeanGeom.Liner.Isomorphisms.AffineIsomorphisms
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces
import LeanGeom.Liner.Isomorphisms.ProjectiveAutomorphisms
import LeanGeom.Liner.Isomorphisms.ProaffineClassification
import LeanGeom.Liner.Isomorphisms.FiniteClassification
import LeanGeom.Liner.Isomorphisms.ProjectiveRepers
import LeanGeom.Liner.Isomorphisms.ProaffineHomogeneity

/-!
# Isomorphisms of Desarguesian Proaffine Spaces (Chapter 18, §18.1–§18.9)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/Isomorphisms/`.

## API Index

All declarations live in `namespace Liner` with `{X Y : Type u} [Liner X] [Liner Y]`
unless noted.

---
### §18.1 Geometry of Modules over Corps (`Isomorphisms/ModuleGeometry.lean`)

With `{R X : Type u} [DivisionRing R] [AddCommGroup X] [Module R X]`:

* `@[instance_reducible] def moduleLiner (R X : Type u) [DivisionRing R] [AddCommGroup X]`
  `[Module R X] : Liner X` (`L x y z := ∃ r : R, y - x = r • (z - x)`) (Lem 18.1.2)
* `lemma mem_line_module_iff_sub {x y z : X} :`
  `letI := moduleLiner R X; y ∈ line x z ↔ ∃ r : R, y - x = r • (z - x)`
* `lemma mem_line_module_iff {x y z : X} :`
  `letI := moduleLiner R X; y ∈ line x z ↔ ∃ r : R, y = x + r • (z - x)`
* `lemma moduleLiner_inter_line_eq_empty_iff {a o b : X}`
  `(ho : letI := moduleLiner R X; o ∉ line a b) {r s : R} (hr1 : r ≠ 1) (hs1 : s ≠ 1) :`
  `letI := moduleLiner R X; line (o + r • (a - o)) (o + s • (b - o)) ∩ line a b = ∅ ↔ r = s`
  (Lem 18.1.3)
* `lemma moduleLiner_isFlat_tfae (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1) {A : Set X} (hA : A.Nonempty) :`
  `letI := moduleLiner R X; List.TFAE [...]` (Lem 18.1.4, 1-based):
  1. `IsFlat A`
  2. `∀ o ∈ A, ∃ M : Submodule R X, (M : Set X) = (· - o) '' A`
  3. `∃ o ∈ A, ∃ M : Submodule R X, (M : Set X) = (· - o) '' A`
* `theorem moduleLiner_flatHull_eq (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1) (B : Set X) :`
  `letI := moduleLiner R X;`
  `flatHull B = {x : X | ∃ f : B →₀ R, f.sum (fun _ r => r) = 1 ∧`
  `  x = f.sum (fun b r => r • (b : X))}` (Prop 18.1.5)
* `lemma moduleLiner_flatHull_insert (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)`
  `{A : Set X} (hA : letI := moduleLiner R X; IsFlat A) {o b : X} (ho : o ∈ A) :`
  `letI := moduleLiner R X;`
  `flatHull (insert b A) = {z : X | ∃ a ∈ A, ∃ r : R, z = a + r • (b - o)}` (Lem 18.1.6)
* `theorem moduleLiner_isRegular (R X : Type u) [DivisionRing R] [AddCommGroup X] [Module R X] :`
  `letI := moduleLiner R X; IsRegular X` (Lem 18.1.9)
* `theorem moduleLiner_isAffine (R X : Type u) [DivisionRing R] [AddCommGroup X] [Module R X] :`
  `letI := moduleLiner R X; IsAffine X` (Lem 18.1.10)
* `theorem moduleLiner_isDesarguesian (R X : Type u) [DivisionRing R] [AddCommGroup X]`
  `[Module R X] : letI := moduleLiner R X; IsDesarguesian X` (Lem 18.1.11)
* `theorem moduleLiner_isDesarguesian_affine_regular (R X : Type u) [DivisionRing R]`
  `[AddCommGroup X] [Module R X] :`
  `letI := moduleLiner R X; IsDesarguesian X ∧ IsAffine X ∧ IsRegular X` (Thm 18.1.8)
* `lemma moduleLiner_isLong_three (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1) :`
  `letI := moduleLiner R X; IsLong X 3`
* `lemma moduleLiner_isAffineSpace (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)`
  `(hrk : letI := moduleLiner R X; (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :`
  `letI := moduleLiner R X; IsAffineSpace X`
* `lemma moduleLiner_isParallel_translate (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)`
  `{a b : X} (hab : a ≠ b) (v : X) :`
  `letI := moduleLiner R X; IsParallel (line a b) (line (a + v) (b + v))`
* `noncomputable def moduleLiner_scalarRingEquiv (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)`
  `(hrk : letI := moduleLiner R X; (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :`
  `letI := moduleLiner R X; ...; R ≃+* Scalar X` (Prop 18.1.12, Claims 18.1.13–18.1.14)

---
### §18.2 Isomorphisms of Desarguesian Affine Spaces (`Isomorphisms/AffineIsomorphisms.lean`)

* `lemma LinerEquiv.symm_apply_apply (e : LinerEquiv X Y) (x : X) : e.symm (e x) = x`
* `lemma LinerEquiv.isPartialInj_relConj (e : LinerEquiv X Y) {R : Set (X × X)}`
  `(hR : IsPartialInj R) : IsPartialInj (relConj e R)`
* `lemma LinerEquiv.isLineAffinity_relConj (e : LinerEquiv X Y) {A : Set (X × X)}`
  `(hA : IsLineAffinity A) : IsLineAffinity (relConj e A)`
* `lemma LinerEquiv.affEquiv_iff (e : LinerEquiv X Y) (a b c x y z : X) :`
  `AffEquiv (e a) (e b) (e c) (e x) (e y) (e z) ↔ AffEquiv a b c x y z`
* `lemma LinerEquiv.isLineTriple_iff (e : LinerEquiv X Y) (a b c : X) :`
  `IsLineTriple (e a) (e b) (e c) ↔ IsLineTriple a b c`
* `lemma LinerEquiv.isDesarguesianTriple_iff (e : LinerEquiv X Y) (a b c : X) :`
  `IsDesarguesianTriple (e a) (e b) (e c) ↔ IsDesarguesianTriple a b c`
* `def tripleConj (e : LinerEquiv X Y) (s : Set (X × X × X)) : Set (Y × Y × Y) :=`
  `{t : Y × Y × Y | (e.symm t.1, e.symm t.2.1, e.symm t.2.2) ∈ s}`
* `lemma relConj_vec (e : LinerEquiv X Y) (x y : X) : relConj e (vec x y) = vec (e x) (e y)`
* `lemma tripleConj_portion (e : LinerEquiv X Y) (z v u : X) :`
  `tripleConj e (portion z v u) = portion (e z) (e v) (e u)`
* `lemma LinerEquiv.isFunVector_relConj (e : LinerEquiv X Y) {v : Set (X × X)}`
  `(hv : IsFunVector v) : IsFunVector (relConj e v)`
* `lemma LinerEquiv.isScalar_tripleConj (e : LinerEquiv X Y) {s : Set (X × X × X)}`
  `(hs : IsScalar s) : IsScalar (tripleConj e s)`
* `def LinerEquiv.mapFunVector (e : LinerEquiv X Y) : FunVector X ≃ FunVector Y`
* `def LinerEquiv.mapScalar (e : LinerEquiv X Y) : Scalar X ≃ Scalar Y`
* `lemma tripleConj_zeroScalar (e : LinerEquiv X Y) : tripleConj e (zeroScalar X) = zeroScalar Y`
* `lemma tripleConj_portionMul (e : LinerEquiv X Y) (α β : Set (X × X × X)) :`
  `tripleConj e (portionMul α β) = portionMul (tripleConj e α) (tripleConj e β)`
* `lemma relConj_vecAdd (e : LinerEquiv X Y) (u v : Set (X × X)) :`
  `relConj e (vecAdd u v) = vecAdd (relConj e u) (relConj e v)`
* `lemma relConj_scalarVecMul (e : LinerEquiv X Y) (s : Set (X × X × X)) (v : Set (X × X)) :`
  `relConj e (scalarVecMul s v) = scalarVecMul (tripleConj e s) (relConj e v)`
* `lemma tripleConj_thalesianScalarAdd (e : LinerEquiv X Y) (α β : Set (X × X × X)) :`
  `tripleConj e (thalesianScalarAdd α β) = thalesianScalarAdd (tripleConj e α) (tripleConj e β)`
* `theorem linerEquiv_map_props (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)`
  `(hThX : IsThalesian X) (e : LinerEquiv X Y) :` (Prop 18.2.1, Ex 18.2.2)
  `(∀ s t : Scalar X, e.mapScalar (s * t) = e.mapScalar s * e.mapScalar t) ∧`
  `(∀ s t : Scalar X, e.mapScalar (s + t) = e.mapScalar s + e.mapScalar t) ∧`
  `(∀ u v : FunVector X, e.mapFunVector (u + v) = e.mapFunVector u + e.mapFunVector v) ∧`
  `(∀ (s : Scalar X) (v : FunVector X), e.mapFunVector (s • v) = e.mapScalar s • e.mapFunVector v)`
  `∧ (∀ (o : X) (v : FunVector X), e (funVecApply v.2 o) = funVecApply (e.mapFunVector v).2 (e o))`
* `noncomputable def LinerEquiv.mapScalarRingEquiv (hAffX : IsAffineSpace X)`
  `(hAffY : IsAffineSpace Y) (hThX : IsThalesian X) (e : LinerEquiv X Y) : Scalar X ≃+* Scalar Y`
* `theorem exists_linerEquiv_iff_of_isDesarguesian (hAffX : IsAffineSpace X)`
  `(hAffY : IsAffineSpace Y) (hDesX : IsDesarguesian X) (hDesY : IsDesarguesian Y) (F : X → Y) :`
  `(∃ e : LinerEquiv X Y, (e : X → Y) = F) ↔`
  `  ∃ (Fvec : FunVector X ≃ FunVector Y) (Fsc : Scalar X ≃ Scalar Y),`
  `    (∀ s t : Scalar X, Fsc (s * t) = Fsc s * Fsc t) ∧`
  `    (∀ s t : Scalar X, Fsc (s + t) = Fsc s + Fsc t) ∧`
  `    (∀ u v : FunVector X, Fvec (u + v) = Fvec u + Fvec v) ∧`
  `    (∀ (s : Scalar X) (v : FunVector X), Fvec (s • v) = Fsc s • Fvec v) ∧`
  `    ∃ o : X, ∀ v : FunVector X, F (funVecApply v.2 o) = funVecApply (Fvec v).2 (F o)`
  (Thm 18.2.3, Claims 18.2.4–18.2.8)
* `theorem flatHull_eq_linearComb_of_isDesarguesian (hAffSp : IsAffineSpace X)`
  `(hDes : IsDesarguesian X) {M : Set X} {o : X} (ho : o ∈ M) :`
  `flatHull M = {x : X | ∃ c : (M \ {o} : Set X) →₀ Scalar X,`
  `  (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =`
  `    c.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))}` (Prop 18.2.9)
* `theorem existsUnique_coords_of_isMaximalIndependent (hAffSp : IsAffineSpace X)`
  `(hDes : IsDesarguesian X) {M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)`
  `{o : X} (ho : o ∈ M) (x : X) :`
  `∃! c : (M \ {o} : Set X) →₀ Scalar X,`
  `  (⟨vec o x, hall _ ⟨o, x, rfl⟩⟩ : FunVector X) =`
  `    c.sum (fun b r => r • (⟨vec o b.1, hall _ ⟨o, b.1, rfl⟩⟩ : FunVector X))` (Thm 18.2.10)
* `noncomputable def coordLinerEquiv (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{M : Set X} (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) {o : X} (ho : o ∈ M) :`
  `LinerEquiv X ((M \ {o} : Set X) →₀ Scalar X)` (Thm 18.2.10)
* `theorem exists_coordLinerEquiv_of_isDesarguesian (hAffSp : IsAffineSpace X)`
  `(hDes : IsDesarguesian X) :`
  `∃ B : Type u, #B = cardSubOne (rank (Set.univ : Set X)) ∧`
  `  letI := moduleLiner (Scalar X) (B →₀ Scalar X); Nonempty (LinerEquiv X (B →₀ Scalar X))`
  (Cor 18.2.11)
* `theorem isDesarguesian_iff_exists_moduleLiner (hAffSp : IsAffineSpace X) :`
  `IsDesarguesian X ↔`
  `  ∃ (R : Type u) (_ : DivisionRing R) (M : Type u) (_ : AddCommGroup M) (_ : Module R M),`
  `    (∃ r : R, r ≠ 0 ∧ r ≠ 1) ∧ letI := moduleLiner R M; Nonempty (LinerEquiv X M)` (Thm 18.2.12)
* `theorem existsUnique_linerEquiv_of_maximalIndependent_equiv`
  `(hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)`
  `(hDesX : IsDesarguesian X) (hDesY : IsDesarguesian Y)`
  `{MX : Set X} {MY : Set Y}`
  `(hMX : IsMaximalRelIndependent ∅ (Set.univ : Set X) MX)`
  `(hMY : IsMaximalRelIndependent ∅ (Set.univ : Set Y) MY)`
  `(f : MX ≃ MY) (I : Scalar X ≃+* Scalar Y) :`
  `∃! F : LinerEquiv X Y, (∀ x : MX, F x.1 = (f x).1) ∧`
  `  F.mapScalarRingEquiv hAffX hAffY hThX = I` (Thm 18.2.13)
* `theorem nonempty_linerEquiv_iff_of_isDesarguesian`
  `(hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)`
  `(hDesX : IsDesarguesian X) (hDesY : IsDesarguesian Y) :`
  `Nonempty (LinerEquiv X Y) ↔`
  `  rank (Set.univ : Set X) = rank (Set.univ : Set Y) ∧ Nonempty (Scalar X ≃+* Scalar Y)`
  (Cor 18.2.14)

---
### §18.3 Projective Spaces of Modules over Corps (`Isomorphisms/ProjectiveSpaces.lean`)

With `{R X : Type u} [DivisionRing R] [AddCommGroup X] [Module R X]`:

* `abbrev ProjSpace (R X : Type u) [DivisionRing R] [AddCommGroup X] [Module R X] : Type u :=`
  `{L : Submodule R X // ∃ b : X, b ≠ 0 ∧ L = Submodule.span R {b}}`
* `def projLine (b : X) (hb : b ≠ 0) : ProjSpace R X := ⟨Submodule.span R {b}, ⟨b, hb, rfl⟩⟩`
* `lemma projLine_eq_span (b : X) (hb : b ≠ 0) : (projLine (R := R) b hb).1 = Submodule.span R {b}`
* `lemma mem_projLine_iff {b x : X} (hb : b ≠ 0) :`
  `x ∈ (projLine (R := R) b hb).1 ↔ ∃ r : R, r • b = x`
* `lemma projLine_eq_of_mem {A : ProjSpace R X} {a : X} (ha : a ∈ A.1) (ha0 : a ≠ 0) :`
  `A = projLine (R := R) a ha0`
* `lemma projLine_eq_iff {a b : X} (ha : a ≠ 0) (hb : b ≠ 0) :`
  `projLine (R := R) a ha = projLine (R := R) b hb ↔ ∃ r : R, r • b = a`
* `@[instance_reducible] def projSpaceLiner (R X : Type u) [DivisionRing R] [AddCommGroup X]`
  `[Module R X] : Liner (ProjSpace R X)` (`L A B C := B.1 ≤ A.1 ⊔ C.1`) (Lem 18.3.1)
* `lemma mem_line_projSpace_iff {A B C : ProjSpace R X} :`
  `letI := projSpaceLiner R X; B ∈ line A C ↔ B.1 ≤ A.1 ⊔ C.1`
* `theorem projSpaceLiner_isLong_three (R X : Type u) [DivisionRing R] [AddCommGroup X]`
  `[Module R X] : letI := projSpaceLiner R X; IsLong (ProjSpace R X) 3` (Lem 18.3.2)
* `theorem projSpaceLiner_isProjective (R X : Type u) [DivisionRing R] [AddCommGroup X]`
  `[Module R X] : letI := projSpaceLiner R X; IsProjective (ProjSpace R X)` (Prop 18.3.4)
* `theorem projSpaceLiner_isSteiner_of_two_elem (hR : ∀ r : R, r = 0 ∨ r = 1) :`
  `letI := projSpaceLiner R X; IsSteiner (ProjSpace R X) ∧ IsProjective (ProjSpace R X)`
  (Prop 18.3.3)
* `def projSubmodule (M : Submodule R X) : Set (ProjSpace R X) := {L : ProjSpace R X | L.1 ≤ M}`
* `lemma projSpace_isFlat_iff (𝒜 : Set (ProjSpace R X)) :`
  `letI := projSpaceLiner R X; IsFlat 𝒜 ↔ ∃ M : Submodule R X, 𝒜 = projSubmodule M` (Lem 18.3.6)
* `theorem projSubmodule_isFlat_and_completion (M : Submodule R X) :`
  `letI := projSpaceLiner R X; IsFlat (projSubmodule M) ∧`
  `(M ≠ ⊤ → IsProclus (Set.univ \ projSubmodule M : Set (ProjSpace R X)) ∧`
  `  (M ≠ ⊥ → IsProjectiveCompletion (Set.univ \ projSubmodule M : Set (ProjSpace R X))))`
  (Prop 18.3.5)
* `theorem linearIndependent_iff_projSpace_isIndependent (B : Set X) :`
  `letI := projSpaceLiner R X;`
  `LinearIndependent R (Subtype.val : B → X) ↔`
  `  (0 : X) ∉ B ∧ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Submodule.span R {a} ≠ Submodule.span R {b}) ∧`
  `  IsIndependent {L : ProjSpace R X | ∃ b ∈ B, L.1 = Submodule.span R {b}}` (Lem 18.3.8)
* `def IsRBase (B : Set X) : Prop := ∀ x : X, ∃! f : B →₀ R, f.sum (fun b r => r • (b : X)) = x`
  (Def 18.3.9)
* `theorem isRBase_tfae (B : Set X) : letI := projSpaceLiner R X; List.TFAE [...]`
  (Prop 18.3.10, 1-based):
  1. `IsRBase (R := R) B`
  2. `LinearIndependent R (Subtype.val : B → X) ∧`
     `∀ B' : Set X, B ⊆ B' → LinearIndependent R (Subtype.val : B' → X) → B = B'`
  3. `(0 : X) ∉ B ∧ (∀ a ∈ B, ∀ b ∈ B, a ≠ b → Submodule.span R {a} ≠ Submodule.span R {b}) ∧`
     `IsMaximalRelIndependent ∅ (Set.univ : Set (ProjSpace R X))`
     `  {L : ProjSpace R X | ∃ b ∈ B, L.1 = Submodule.span R {b}}`
* `theorem mk_eq_rank_projSpace_of_isRBase {B : Set X} (hB : IsRBase (R := R) B) :`
  `letI := projSpaceLiner R X; #B = rank (Set.univ : Set (ProjSpace R X))` (Cor 18.3.11)
* `def IsRHyperplane (H : Submodule R X) : Prop :=`
  `H ≠ ⊤ ∧ ∀ x : X, x ∉ H → H ⊔ Submodule.span R {x} = ⊤` (Def 18.3.13)
* `theorem projSpace_isHyperplane_iff (ℋ : Set (ProjSpace R X)) :`
  `letI := projSpaceLiner R X;`
  `IsHyperplane ℋ Set.univ ↔ ∃ H : Submodule R X, IsRHyperplane H ∧ ℋ = projSubmodule H`
  (Lem 18.3.14)
* `noncomputable def hyperplaneLinerEquiv {H : Submodule R X} (hH : IsRHyperplane H) :`
  `letI := moduleLiner R H; letI := projSpaceLiner R X;`
  `LinerEquiv H (Set.univ \ projSubmodule H : Set (ProjSpace R X))` (Prop 18.3.15)
* `theorem hyperplane_spreadCompletion_equiv (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)`
  `{H : Submodule R X} (hH : IsRHyperplane H) :`
  `letI := moduleLiner R H; letI := projSpaceLiner R X;`
  `letI := spreadCompletionLiner (isCompletelyRegular_of_isAffine_of_isRegular ...).1;`
  `Nonempty (LinerEquiv (ProjSpace R X) (SpreadCompletion H))` (Prop 18.3.15)
* `theorem projSpaceLiner_exists_rBase_and_rank (R : Type u) [DivisionRing R] (X : Type u)`
  `[AddCommGroup X] [Module R X] :`
  `letI := projSpaceLiner R X;`
  `∃ B : Set X, IsRBase (R := R) B ∧ rank (Set.univ : Set (ProjSpace R X)) = #B` (Thm 18.3.16)
* `theorem projSpaceLiner_isDesarguesian (R : Type u) [DivisionRing R] (X : Type u)`
  `[AddCommGroup X] [Module R X] :`
  `letI := projSpaceLiner R X; IsDesarguesian (ProjSpace R X)` (Thm 18.3.16)
* `def F2 : Type u := ULift.{u} (ZMod 2)` (with `noncomputable instance : Field F2`)
* `lemma f2_eq_zero_or_one (r : F2) : r = 0 ∨ r = 1`
* `lemma midpoint_assoc_of_ne (hS : IsSteiner Y) (hProj : IsProjective Y)`
  `{u y v : Y} (huy : u ≠ y) (hyv : y ≠ v) (hne : midpoint hS u y ≠ v) :`
  `midpoint hS (midpoint hS u y) v = midpoint hS u (midpoint hS y v)`
* `lemma midpoint_mem_hyperplane_of_not_mem (hS : IsSteiner Y) (hProj : IsProjective Y)`
  `{H : Set Y} (hH : IsHyperplane H Set.univ) {x y : Y}`
  `(hx : x ∉ H) (hy : y ∉ H) (hxy : x ≠ y) : midpoint hS x y ∈ H`
* `lemma midpoint_not_mem_hyperplane (hS : IsSteiner Y) {H : Set Y} (hH : IsHyperplane H Set.univ)`
  `{x h : Y} (hx : x ∉ H) (hh : h ∈ H) : midpoint hS x h ∉ H`
* `lemma midpoint_assoc_compl (hS : IsSteiner Y) (hProj : IsProjective Y)`
  `{H : Set Y} (hH : IsHyperplane H Set.univ) {x y z : Y}`
  `(hx : x ∉ H) (hy : y ∉ H) (hz : z ∉ H) (hxy : x ≠ y) (hyz : y ≠ z) :`
  `midpoint hS x (midpoint hS y z) = midpoint hS (midpoint hS x y) z ∧`
  `midpoint hS x (midpoint hS y z) ∉ H` (Claim 18.3.18)
* `noncomputable def steinerAdd (hS : IsSteiner Y) (hProj : IsProjective Y)`
  `{H : Set Y} (hH : IsHyperplane H Set.univ) (o x y : (Set.univ \ H : Set Y)) :`
  `(Set.univ \ H : Set Y)` (Claim 18.3.19)
* `lemma steinerAdd_zero_left`, `steinerAdd_zero_right`, `steinerAdd_val_of_ne`
* `lemma steinerAdd_comm`, `steinerAdd_eq_zero_iff`, `steinerAdd_assoc` (Claim 18.3.19)
* `theorem steinerProjSpaceEquiv (hS : IsSteiner Y) (hProj : IsProjective Y)`
  `{H : Set Y} (hH : IsHyperplane H Set.univ) (o : (Set.univ \ H : Set Y)) :`
  `∃ (X : Type u) (_ : AddCommGroup X) (_ : Module F2.{u} X),`
  `  letI := projSpaceLiner F2.{u} X; Nonempty (LinerEquiv Y (ProjSpace F2.{u} X))` (Ex 18.3.20)
* `theorem isDesarguesian_iff_equiv_projSpace {Y : Type u} [Liner Y]`
  `(h3 : IsLong Y 3) (hProj : IsProjective Y) (hrk : 3 ≤ rank (Set.univ : Set Y)) :`
  `IsDesarguesian Y ↔`
  `  ∃ (R : Type u) (_ : DivisionRing R) (X : Type u) (_ : AddCommGroup X) (_ : Module R X),`
  `    letI := projSpaceLiner R X; Nonempty (LinerEquiv Y (ProjSpace R X))` (Thm 18.3.17)

---
### §18.4 Automorphisms of Desarguesian Projective Spaces
(`Isomorphisms/ProjectiveAutomorphisms.lean`)

* `theorem exists_projSpace_aut_of_maximalIndependent_equiv`
  `{R X : Type u} [DivisionRing R] [AddCommGroup X] [Module R X]`
  `{ℬ ℬ' : Set (ProjSpace R X)}`
  `(hℬ : letI := projSpaceLiner R X; IsMaximalRelIndependent ∅ Set.univ ℬ)`
  `(hℬ' : letI := projSpaceLiner R X; IsMaximalRelIndependent ∅ Set.univ ℬ')`
  `(F : ℬ ≃ ℬ') :`
  `letI := projSpaceLiner R X;`
  `∃ Φ : LinerEquiv (ProjSpace R X) (ProjSpace R X), ∀ L : ℬ, Φ L.1 = (F L).1` (Thm 18.4.1)
* `theorem exists_aut_of_maximalIndependent_equiv (h3 : IsLong X 3) (hProj : IsProjective X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) {M M' : Set X}`
  `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)`
  `(hM' : IsMaximalRelIndependent ∅ (Set.univ : Set X) M') (φ : M ≃ M') :`
  `∃ Φ : LinerEquiv X X, ∀ x : M, Φ x.1 = (φ x).1` (Thm 18.4.2)
* `theorem exists_aut_fix_flat_map_hyperplane (h3 : IsLong X 3) (hProj : IsProjective X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X)`
  `{H H' P : Set X} (hH : IsHyperplane H Set.univ) (hH' : IsHyperplane H' Set.univ)`
  `(hP : IsFlat P) (hPH : P ⊆ H) (hPH' : P ⊆ H') :`
  `∃ Φ : LinerEquiv X X, Φ '' P = P ∧ Φ '' H = H'` (Cor 18.4.3)
* `theorem nonempty_linerEquiv_sdiff_hyperplanes (h3 : IsLong X 3) (hProj : IsProjective X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X)`
  `{H H' : Set X} (hH : IsHyperplane H Set.univ) (hH' : IsHyperplane H' Set.univ) :`
  `Nonempty (LinerEquiv (Set.univ \ H : Set X) (Set.univ \ H' : Set X))` (Cor 18.4.4)
* `theorem nonempty_linerEquiv_iff_spreadCompletion_of_isDesarguesian`
  `(hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y) (hDesY : IsDesarguesian Y) :`
  `Nonempty (LinerEquiv X Y) ↔ Nonempty (LinerEquiv (SpreadCompletion X) (SpreadCompletion Y))`
  (Cor 18.4.5, strengthened)
* `theorem nonempty_linerEquiv_iff_spreadCompletion_of_isThalesian`
  `(hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)`
  `(hThX : IsThalesian X) (hThY : IsThalesian Y) :`
  `Nonempty (LinerEquiv X Y) ↔ Nonempty (LinerEquiv (SpreadCompletion X) (SpreadCompletion Y))`
  (Thm 18.4.6)
* `def HasThalesianComplement (X : Type u) [Liner X] : Prop :=`
  `∃ H : Set X, IsHyperplane H Set.univ ∧`
  `  IsAffineSpace (Set.univ \ H : Set X) ∧ IsThalesian (Set.univ \ H : Set X)`
* `noncomputable def ProjScalar (X : Type u) [Liner X] : Type u`
* `@[instance_reducible] noncomputable def projScalarDivisionRing (X : Type u) [Liner X] :`
  `DivisionRing (ProjScalar X)`
* `noncomputable def projScalarEquivPos (h : HasThalesianComplement X) :`
  `letI := projScalarDivisionRing X; ...;`
  `ProjScalar X ≃+* Scalar (Set.univ \ Classical.choose h : Set X)`
* `noncomputable def projScalarEquivNeg (h : ¬ HasThalesianComplement X) :`
  `letI := projScalarDivisionRing X; ProjScalar X ≃+* F2.{u}`
* `theorem projScalar_equiv_of_isHyperplane (h3 : IsLong X 3) (hProj : IsProjective X)`
  `{H : Set X} (hH : IsHyperplane H Set.univ)`
  `(hAffH : IsAffineSpace (Set.univ \ H : Set X)) (hThH : IsThalesian (Set.univ \ H : Set X)) :`
  `letI := projScalarDivisionRing X; letI := thalesianScalarDivisionRing hAffH hThH;`
  `Nonempty (ProjScalar X ≃+* Scalar (Set.univ \ H : Set X))`
* `theorem projSpace_projScalar_equiv {R V : Type u} [DivisionRing R] [AddCommGroup V]`
  `[Module R V] (hrk : letI := projSpaceLiner R V; (3 : Cardinal.{u}) ≤ rank Set.univ) :`
  `letI := projSpaceLiner R V; letI := projScalarDivisionRing (ProjSpace R V);`
  `Nonempty (ProjScalar (ProjSpace R V) ≃+* R)` (Prop 18.4.7)

---
### §18.5 Isomorphic Classification of Desarguesian Proaffine Spaces
(`Isomorphisms/ProaffineClassification.lean`)

* `noncomputable def projSpaceFinsuppEquiv {R S B C : Type u} [DivisionRing R] [DivisionRing S]`
  `(I : R ≃+* S) (f : B ≃ C) :`
  `letI := projSpaceLiner R (B →₀ R); letI := projSpaceLiner S (C →₀ S);`
  `LinerEquiv (ProjSpace R (B →₀ R)) (ProjSpace S (C →₀ S))`
* `noncomputable def projSpaceEquivFinsuppOfIsRBase {R V : Type u}`
  `[DivisionRing R] [AddCommGroup V] [Module R V] {B : Set V} (hB : IsRBase (R := R) B) :`
  `letI := projSpaceLiner R V; letI := projSpaceLiner R (B →₀ R);`
  `LinerEquiv (ProjSpace R V) (ProjSpace R (B →₀ R))`
* `theorem LinerEquiv.projScalarEquiv (h3X : IsLong X 3) (hProjX : IsProjective X)`
  `(e : LinerEquiv X Y) :`
  `letI := projScalarDivisionRing X; letI := projScalarDivisionRing Y;`
  `Nonempty (ProjScalar X ≃+* ProjScalar Y)`
* `theorem exists_equiv_projSpace_finsupp_of_isDesarguesian`
  `(h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))`
  `(hDes : IsDesarguesian X) :`
  `letI := projScalarDivisionRing X;`
  `∃ B : Type u, #B = rank (Set.univ : Set X) ∧`
  `  letI := projSpaceLiner (ProjScalar X) (B →₀ ProjScalar X);`
  `  Nonempty (LinerEquiv X (ProjSpace (ProjScalar X) (B →₀ ProjScalar X)))` (Thm 18.5.1)
* `theorem nonempty_linerEquiv_iff_of_isDesarguesian_projective`
  `(h3X : IsLong X 3) (hProjX : IsProjective X) (hrkX : 3 ≤ rank (Set.univ : Set X))`
  `(hDesX : IsDesarguesian X) (h3Y : IsLong Y 3) (hProjY : IsProjective Y)`
  `(hrkY : 3 ≤ rank (Set.univ : Set Y)) (hDesY : IsDesarguesian Y) :`
  `letI := projScalarDivisionRing X; letI := projScalarDivisionRing Y;`
  `Nonempty (LinerEquiv X Y) ↔`
  `  rank (Set.univ : Set X) = rank (Set.univ : Set Y) ∧`
  `  Nonempty (ProjScalar X ≃+* ProjScalar Y)` (Cor 18.5.2)
* `lemma LinerEquiv.relRank_image (e : LinerEquiv X Y) (B A : Set X) :`
  `relRank (e '' B) (e '' A) = relRank B A`
* `theorem nonempty_linerEquiv_iff_of_isDesarguesian_proaffine`
  `(h3X : IsLong X 3) (hPAX : IsProaffine X) (hRegX : IsRegular X)`
  `(hrkX : 3 ≤ rank (Set.univ : Set X)) (hDesX : IsDesarguesian X)`
  `(h3Y : IsLong Y 3) (hPAY : IsProaffine Y) (hRegY : IsRegular Y)`
  `(hrkY : 3 ≤ rank (Set.univ : Set Y)) (hDesY : IsDesarguesian Y) :`
  `Nonempty (LinerEquiv X Y) ↔`
  `  rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) =`
  `    rank (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)) ∧`
  `  relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) Set.univ =`
  `    relRank (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)) Set.univ ∧`
  `  Nonempty (ProjScalar (SpreadCompletion X) ≃+* ProjScalar (SpreadCompletion Y))` (Thm 18.5.3)

---
### §18.6–§18.7 Finite Corps & Finite Desarguesian Proaffine Spaces
(`Isomorphisms/FiniteClassification.lean`)

* `theorem finite_divisionRing_mul_comm {R : Type u} [DivisionRing R] [Finite R] (a b : R) :`
  `a * b = b * a` (Thm 18.6.1, Wedderburn)
* `theorem finite_divisionRing_nonempty_ringEquiv_iff {R S : Type u}`
  `[DivisionRing R] [DivisionRing S] [Finite R] [Finite S] :`
  `Nonempty (R ≃+* S) ↔ Nat.card R = Nat.card S` (Thm 18.6.6, Moore + Wedderburn)
* `lemma projSpace_mk_line {R V : Type u} [DivisionRing R] [AddCommGroup V] [Module R V]`
  `{A B : ProjSpace R V} (hAB : A ≠ B) :`
  `letI := projSpaceLiner R V; #(line A B) = #R + 1`
* `theorem finite_completelyRegular_card [Finite X] (h3 : IsLong X 3)`
  `(hCR : IsCompletelyRegular X) (hrk : 3 ≤ rank (Set.univ : Set X)) :`
  `letI := spreadCompletionLiner hCR.1;`
  `∃ l r h : ℕ, 2 ≤ l ∧ h < r ∧ HasProjectiveOrder (SpreadCompletion X) l ∧`
  `  rank (Set.univ : Set X) = (r : Cardinal.{u}) ∧`
  `  rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) = (h : Cardinal.{u}) ∧`
  `  (l - 1) * Nat.card X = l ^ r - l ^ h` (Prop 18.7.1)
* `theorem finite_desarguesian_proaffine_card [Finite X]`
  `(h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) :`
  `Finite (ProjScalar (SpreadCompletion X)) ∧ ∃ r h : ℕ, h < r ∧`
  `  rank (Set.univ : Set X) = (r : Cardinal.{u}) ∧`
  `  rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) = (h : Cardinal.{u}) ∧`
  `  2 ≤ Nat.card (ProjScalar (SpreadCompletion X)) ∧`
  `  (Nat.card (ProjScalar (SpreadCompletion X)) - 1) * Nat.card X =`
  `    (Nat.card (ProjScalar (SpreadCompletion X))) ^ r -`
  `      (Nat.card (ProjScalar (SpreadCompletion X))) ^ h` (Prop 18.7.2)
* `theorem nonempty_linerEquiv_iff_card_rank_of_finite_desarguesian_proaffine`
  `[Finite X] [Finite Y]`
  `(h3X : IsLong X 3) (hPAX : IsProaffine X) (hRegX : IsRegular X) (hDesX : IsDesarguesian X)`
  `(h3Y : IsLong Y 3) (hPAY : IsProaffine Y) (hRegY : IsRegular Y) (hDesY : IsDesarguesian Y) :`
  `Nonempty (LinerEquiv X Y) ↔`
  `  Nat.card X = Nat.card Y ∧ rank (Set.univ : Set X) = rank (Set.univ : Set Y)` (Thm 18.7.3)

---
### §18.8 Projective Repers and Frames (`Isomorphisms/ProjectiveRepers.lean`)

* `structure ProjectiveReper (X : Type u) [Liner X]` (Def 18.8.1):
  `dom : Set X`, `hdom : IsMaximalRelIndependent ∅ (Set.univ : Set X) dom`,
  `origin : X`, `horigin : origin ∈ dom`, `toFun : dom → X`,
  `map_origin : toFun ⟨origin, horigin⟩ = origin`,
  `map_mem : ∀ x : dom, x.1 ≠ origin → toFun x ∈ line origin x.1 ∧ toFun x ≠ origin ∧ toFun x ≠ x.1`
* `def ProjectiveReper.rng (r : ProjectiveReper X) : Set X := Set.range r.toFun`
* `def ProjectiveReper.map (r : ProjectiveReper X) (e : LinerEquiv X Y) : ProjectiveReper Y`
  (Ex 18.8.2)
* `lemma ProjectiveReper.injective (r : ProjectiveReper X) : Function.Injective r.toFun`
  (Prop 18.8.3 (1))
* `lemma ProjectiveReper.dom_inter_rng (r : ProjectiveReper X) : r.dom ∩ r.rng = {r.origin}`
  (Prop 18.8.3 (2))
* `lemma ProjectiveReper.rng_isMaximalIndependent (hProj : IsProjective X)`
  `(r : ProjectiveReper X) : IsMaximalRelIndependent ∅ (Set.univ : Set X) r.rng`
  (Prop 18.8.3 (3))
* `noncomputable def ProjectiveReper.inv (hProj : IsProjective X) (r : ProjectiveReper X) :`
  `ProjectiveReper X` (Prop 18.8.3 (4))
* `lemma ProjectiveReper.inv_toFun (hProj : IsProjective X) (r : ProjectiveReper X) (x : r.dom) :`
  `(r.inv hProj).toFun ⟨r.toFun x, x, rfl⟩ = x.1`
* `lemma ProjectiveReper.inv_rng (hProj : IsProjective X) (r : ProjectiveReper X) :`
  `(r.inv hProj).rng = r.dom`
* `lemma ProjectiveReper.hyperplane_dom_sdiff_rng (hProj : IsProjective X)`
  `(r : ProjectiveReper X) :`
  `IsHyperplane (flatHull (r.dom \ r.rng)) Set.univ ∧`
  `IsAffine (Set.univ \ flatHull (r.dom \ r.rng) : Set X) ∧`
  `IsRegular (Set.univ \ flatHull (r.dom \ r.rng) : Set X)` (Prop 18.8.3 (5))
* `theorem existsUnique_linerEquiv_of_reper_equiv_steiner`
  `(hSX : IsSteiner X) (hProjX : IsProjective X) (hrkX : 3 ≤ rank (Set.univ : Set X))`
  `(hSY : IsSteiner Y) (hProjY : IsProjective Y)`
  `(r : ProjectiveReper X) (r' : ProjectiveReper Y)`
  `(ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))`
  `(hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)`
  `(hψ_comm : ∀ x : r.dom,`
  `  (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :`
  `∃! Φ : LinerEquiv X Y, ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1` (Thm 18.8.4, Steiner)
* `theorem existsUnique_linerEquiv_of_reper_equiv_fourLong`
  `(h4X : IsLong X 4) (hProjX : IsProjective X) (hDesX : IsDesarguesian X)`
  `(h4Y : IsLong Y 4) (hProjY : IsProjective Y) (hDesY : IsDesarguesian Y)`
  `(r : ProjectiveReper X) (r' : ProjectiveReper Y)`
  `(hAffA : IsAffineSpace (Set.univ \ flatHull (r.rng \ r.dom) : Set X))`
  `(hAffB : IsAffineSpace (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y))`
  `(hThA : IsThalesian (Set.univ \ flatHull (r.rng \ r.dom) : Set X))`
  `(hThB : IsThalesian (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y))`
  `(I : Scalar (Set.univ \ flatHull (r.rng \ r.dom) : Set X) ≃+*`
  `  Scalar (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y))`
  `(ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))`
  `(hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)`
  `(hψ_comm : ∀ x : r.dom,`
  `  (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :`
  `∃! Φ : LinerEquiv X Y, (∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1) ∧`
  `  ∃ φ : LinerEquiv (Set.univ \ flatHull (r.rng \ r.dom) : Set X)`
  `      (Set.univ \ flatHull (r'.rng \ r'.dom) : Set Y),`
  `    (∀ a, (φ a).1 = Φ a.1) ∧ φ.mapScalarRingEquiv hAffA hAffB hThA = I` (Thm 18.8.4, 4-long)
* `theorem exists_aut_of_reper_equiv (h3 : IsLong X 3) (hProj : IsProjective X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) (r r' : ProjectiveReper X)`
  `(ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))`
  `(hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)`
  `(hψ_comm : ∀ x : r.dom,`
  `  (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :`
  `∃ Φ : LinerEquiv X X, ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1` (Cor 18.8.5)
* `def IsProjectiveFrame (M : Set X) : Prop :=`
  `rank (Set.univ : Set X) < ℵ₀ ∧ #M = rank (Set.univ : Set X) + 1 ∧`
  `∀ x ∈ M, IsIndependent (M \ {x})` (Def 18.8.6)
* `theorem exists_reper_of_isProjectiveFrame (hProj : IsProjective X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) {M : Set X} (hM : IsProjectiveFrame M)`
  `{o u : X} (ho : o ∈ M) (hu : u ∈ M) (hou : o ≠ u) :`
  `∃ r : ProjectiveReper X, r.dom = M \ {u} ∧ r.origin = o ∧`
  `  (∀ e : r.dom, e.1 ≠ o →`
  `    line o e.1 ∩ flatHull (M \ {o, e.1}) = {r.toFun e} ∧`
  `    flatHull (M \ {o, e.1}) = flatHull (insert (r.toFun e) (M \ {o, u, e.1}))) ∧`
  `  ({u} : Set X) = ⋂ e : {e : r.dom // e.1 ≠ o},`
  `    flatHull (insert (r.toFun e.1) (M \ {o, u, e.1.1}))` (Prop 18.8.7)
* `theorem exists_aut_of_projectiveFrame_equiv (h3 : IsLong X 3) (hProj : IsProjective X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X)`
  `{M M' : Set X} (hM : IsProjectiveFrame M) (hM' : IsProjectiveFrame M') (φ : M ≃ M') :`
  `∃ Φ : LinerEquiv X X, ∀ x : M, Φ x.1 = (φ x).1` (Thm 18.8.8)

---
### §18.9 Homogeneity of Desarguesian Proaffine Spaces (`Isomorphisms/ProaffineHomogeneity.lean`)

* `def IsPointHomogeneous (X : Type u) [Liner X] : Prop :=`
  `∀ x y : X, ∃ A : LinerEquiv X X, A x = y` (Def 18.9.2 (1))
* `def IsLineHomogeneous (X : Type u) [Liner X] : Prop :=`
  `∀ L Λ : Set X, IsLine L → IsLine Λ → ∃ A : LinerEquiv X X, A '' L = Λ` (Def 18.9.2 (2))
* `theorem isPointHomogeneous_of_isDesarguesian_proaffine`
  `(h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) :`
  `IsPointHomogeneous X` (Thm 18.9.1, Cor 18.9.3)
* `theorem exists_aut_map_pair_of_spreading_iff`
  `(h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X)`
  `{L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)`
  `(hsp : IsSpreadingLine L ↔ IsSpreadingLine Λ)`
  `{o e o' e' : X} (ho : o ∈ L) (he : e ∈ L) (hoe : o ≠ e)`
  `(ho' : o' ∈ Λ) (he' : e' ∈ Λ) (hoe' : o' ≠ e') :`
  `∃ A : LinerEquiv X X, A o = o' ∧ A e = e' ∧ A '' L = Λ` (Prop 18.9.5)
* `theorem isLineHomogeneous_iff_isAffine_or_isProjective`
  `(h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) :`
  `IsLineHomogeneous X ↔ IsAffine X ∨ IsProjective X` (Cor 18.9.6)
-/
