import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Morphisms
import LeanGeom.Liner.Ternar.Operations
import LeanGeom.Liner.Ternar.Transfinite
import LeanGeom.Liner.Ternar.InfinitePlanar
import LeanGeom.Liner.Ternar.InfiniteLoops
import LeanGeom.Liner.Ternar.PermGroup
import LeanGeom.Liner.Ternar.Subternar
import LeanGeom.Liner.Ternar.Characteristic
import LeanGeom.Liner.Ternar.TriangleChar
import LeanGeom.Liner.Ternar.CharRange

/-!
# Based Affine Planes, Ternars, and Their Characteristics (Chapters 27–28) — Topic Barrel

Re-exports all Chapter 27 (`§27.1–27.8`) and Chapter 28 (`§28.1–28.5`) submodules.
All declarations live in `namespace Liner` (with universe `u`).

> **EXTERNAL / UNFORMALIZED DEPENDENCY NOTICE**:
> - Chapter 27: The converse direction `(4) → (1)` of Theorem 27.8.2 (that `Alt(Δ) ≰ Sym(Δ, T)`
>   implies `IsThalesian X` for finite affine planes of order `∉ {3, 4, 24}`) depends on the
>   unformalized `[EXT]` Theorem 20.8.1 (Grundhöfer, 2015, via CFSG) in
>   `LeanGeom.Liner.LineAffGroups`. Equivalences `(1) ↔ (2) ↔ (3)` and `(1) → (4)` (for all
>   finite orders `∉ {3, 4}`) are proved unconditionally.
> - Chapter 28: Proposition 28.3.3 (1) (`p ≤ 10 → p ∈ {2, 3, 5, 7, 9}`) and Corollary 28.5.3
>   depend on external/future-chapter results (Lam–Thiel–Swiercz, Corollary 38.6.2,
>   Remark 28.5.11), and Proposition 28.5.4 depends on `IsInvertibleAdd` (a later chapter), so
>   they are omitted.
> - **BOOK CORRECTION (Theorem 28.4.10):**
>   `IsPlayfairTriangle.minSubplane_subset_of_isPlayfair_isClosed`
>   requires the Playfair subliner `Q` to be *closed* (`IsClosed Q`); see
>   `LeanGeom/Examples/Theorem_28_4_10_Counterexample.lean`.

---

## 1. `LeanGeom.Liner.Ternar.Basic` (§27.1–27.2)

### Affine planes & parallel lines
- `def IsAffinePlane (X : Type u) [Liner X] : Prop := IsPlayfair X ∧ IsPlaneLiner X`
  (Def 27.1.1)
- `lemma IsAffinePlane.isPlayfair {X : Type u} [Liner X] (hAP : IsAffinePlane X) : IsPlayfair X`
- `lemma IsAffinePlane.isPlaneLiner {X : Type u} [Liner X] (hAP : IsAffinePlane X) :`
  `IsPlaneLiner X`
- `lemma IsAffinePlane.isProclus {X : Type u} [Liner X] (hAP : IsAffinePlane X) : IsProclus X`
- `lemma IsAffinePlane.two_lt_mk {X : Type u} [Liner X] (hAP : IsAffinePlane X) :`
  `(2 : Cardinal.{u}) < #X`
- `lemma IsAffinePlane.playfair_cond2 {X : Type u} [Liner X] (hAP : IsAffinePlane X) :`
  `IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3`
- `lemma IsAffinePlane.isAffine {X : Type u} [Liner X] (hAP : IsAffinePlane X) : IsAffine X`
- `lemma IsAffinePlane.isKRegular_three {X : Type u} [Liner X] (hAP : IsAffinePlane X) :`
  `IsKRegular X 3`
- `lemma IsAffinePlane.isRegular {X : Type u} [Liner X] (hAP : IsAffinePlane X) : IsRegular X`
- `lemma IsAffinePlane.isLong_three {X : Type u} [Liner X] (hAP : IsAffinePlane X) : IsLong X 3`
- `lemma IsAffinePlane.isKRanked_three {X : Type u} [Liner X] (hAP : IsAffinePlane X) :`
  `IsKRanked X 3`
- `theorem isAffinePlane_iff {X : Type u} [Liner X] :`
  `IsAffinePlane X ↔ IsLong X 3 ∧ IsAffine X ∧ IsRegular X ∧ rank (Set.univ : Set X) = 3`
  (Def 27.1.1)
- `lemma IsAffinePlane.isParallel_trans {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `{A B C : Set X} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)`
  `(hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C`
- `lemma IsAffinePlane.isParallel_iff {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `{L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) :`
  `IsParallel L₁ L₂ ↔ L₁ = L₂ ∨ L₁ ∩ L₂ = ∅`
- `lemma IsAffinePlane.existsUnique_inter_of_not_isParallel {X : Type u} [Liner X]`
  `(hAP : IsAffinePlane X) {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)`
  `(hnot : ¬ IsParallel L₁ L₂) : ∃! p : X, p ∈ L₁ ∩ L₂`
- `lemma IsAffinePlane.existsUnique_parallel_line {X : Type u} [Liner X]`
  `(hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) (p : X) :`
  `∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ IsParallel Λ L`
- `noncomputable def parallelThrough {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `{L : Set X} (hL : IsLine L) (p : X) : Set X :=`
  `Classical.choose (hAP.existsUnique_parallel_line hL p).exists`
- `lemma parallelThrough_spec {X : Type u} [Liner X] (hAP : IsAffinePlane X) {L : Set X}`
  `(hL : IsLine L) (p : X) :`
  `IsLine (parallelThrough hAP hL p) ∧ p ∈ parallelThrough hAP hL p ∧`
  `IsParallel (parallelThrough hAP hL p) L`
- `lemma parallelThrough_unique {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `{L Λ : Set X} (hL : IsLine L) {p : X} (hΛ : IsLine Λ) (hp : p ∈ Λ)`
  `(hpar : IsParallel Λ L) : Λ = parallelThrough hAP hL p`
- `lemma parallelThrough_eq_self {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `{L : Set X} (hL : IsLine L) {p : X} (hp : p ∈ L) : parallelThrough hAP hL p = L`

### Affine bases, coordinates, and `T_{uow}`
- `structure AffineBase (X : Type u) [Liner X]` (Def 27.1.2):
  - `u : X`
  - `o : X`
  - `w : X`
  - `isTriangle : IsTriangle u o w`
- `lemma AffineBase.isLine_horizAxis {X : Type u} [Liner X] (B : AffineBase X) :`
  `IsLine (line B.o B.u)`
- `lemma AffineBase.isLine_vertAxis {X : Type u} [Liner X] (B : AffineBase X) :`
  `IsLine (line B.o B.w)`
- `lemma AffineBase.horizAxis_ne_vertAxis {X : Type u} [Liner X] (B : AffineBase X) :`
  `line B.o B.u ≠ line B.o B.w`
- `lemma AffineBase.not_isParallel_horizAxis_vertAxis {X : Type u} [Liner X]`
  `(B : AffineBase X) : ¬ IsParallel (line B.o B.u) (line B.o B.w)`
- `lemma AffineBase.existsUnique_diunit {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : ∃! e : X, IsParallelogram B.u B.o B.w e`
- `noncomputable def AffineBase.diunit {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : X := Classical.choose (B.existsUnique_diunit hAP).exists`
- `lemma AffineBase.isParallelogram_diunit {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : IsParallelogram B.u B.o B.w (B.diunit hAP)`
- `lemma AffineBase.o_ne_diunit {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.o ≠ B.diunit hAP`
- `noncomputable def AffineBase.diag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : Set X := line B.o (B.diunit hAP)`
- `lemma AffineBase.isLine_diag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : IsLine (B.diag hAP)`
- `lemma AffineBase.o_mem_diag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.o ∈ B.diag hAP`
- `lemma AffineBase.diunit_mem_diag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.diunit hAP ∈ B.diag hAP`
- `lemma AffineBase.not_isParallel_diag_horizAxis {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : ¬ IsParallel (B.diag hAP) (line B.o B.u)`
- `lemma AffineBase.not_isParallel_diag_vertAxis {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : ¬ IsParallel (B.diag hAP) (line B.o B.w)`
- `noncomputable def AffineBase.horizLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : Set X := parallelThrough hAP B.isLine_horizAxis p`
- `noncomputable def AffineBase.vertLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : Set X := parallelThrough hAP B.isLine_vertAxis p`
- `lemma AffineBase.horizLine_spec {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) :`
  `IsLine (B.horizLine hAP p) ∧ p ∈ B.horizLine hAP p ∧`
  `IsParallel (B.horizLine hAP p) (line B.o B.u)`
- `lemma AffineBase.vertLine_spec {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) :`
  `IsLine (B.vertLine hAP p) ∧ p ∈ B.vertLine hAP p ∧`
  `IsParallel (B.vertLine hAP p) (line B.o B.w)`
- `lemma AffineBase.not_isParallel_diag_vertLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : ¬ IsParallel (B.diag hAP) (B.vertLine hAP p)`
- `lemma AffineBase.not_isParallel_diag_horizLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : ¬ IsParallel (B.diag hAP) (B.horizLine hAP p)`
- `lemma AffineBase.not_isParallel_vertLine_horizLine {X : Type u} [Liner X]`
  `(B : AffineBase X) (hAP : IsAffinePlane X) (p q : X) :`
  `¬ IsParallel (B.vertLine hAP p) (B.horizLine hAP q)`
- `noncomputable def AffineBase.coordX {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : B.diag hAP`
  (unique point in `B.diag hAP ∩ B.vertLine hAP p`)
- `noncomputable def AffineBase.coordY {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : B.diag hAP`
  (unique point in `B.diag hAP ∩ B.horizLine hAP p`)
- `lemma AffineBase.coordX_mem_vertLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : (B.coordX hAP p).1 ∈ B.vertLine hAP p`
- `lemma AffineBase.coordY_mem_horizLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) : (B.coordY hAP p).1 ∈ B.horizLine hAP p`
- `lemma AffineBase.coordX_eq_iff {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) (x : B.diag hAP) :`
  `B.coordX hAP p = x ↔ x.1 ∈ B.vertLine hAP p`
- `lemma AffineBase.coordY_eq_iff {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (p : X) (y : B.diag hAP) :`
  `B.coordY hAP p = y ↔ y.1 ∈ B.horizLine hAP p`
- `lemma AffineBase.vertLine_eq_of_mem {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) {p q : X} (hq : q ∈ B.vertLine hAP p) :`
  `B.vertLine hAP q = B.vertLine hAP p`
- `lemma AffineBase.horizLine_eq_of_mem {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) {p q : X} (hq : q ∈ B.horizLine hAP p) :`
  `B.horizLine hAP q = B.horizLine hAP p`
- `noncomputable def AffineBase.fromCoord {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (xy : B.diag hAP × B.diag hAP) : X`
  (unique point in `B.vertLine hAP xy.1.1 ∩ B.horizLine hAP xy.2.1`)
- `lemma AffineBase.fromCoord_spec {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (xy : B.diag hAP × B.diag hAP) :`
  `B.fromCoord hAP xy ∈ B.vertLine hAP xy.1.1 ∧ B.fromCoord hAP xy ∈ B.horizLine hAP xy.2.1`
- `noncomputable def AffineBase.coordChart {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : X ≃ B.diag hAP × B.diag hAP`
  (`toFun p := (B.coordX hAP p, B.coordY hAP p)`, `invFun := B.fromCoord hAP`)
- `noncomputable def AffineBase.oDiag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.diag hAP := ⟨B.o, B.o_mem_diag hAP⟩`
- `noncomputable def AffineBase.eDiag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.diag hAP := ⟨B.diunit hAP, B.diunit_mem_diag hAP⟩`
- `lemma AffineBase.oDiag_ne_eDiag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.oDiag hAP ≠ B.eDiag hAP`
- `lemma AffineBase.coordChart_diag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (x : B.diag hAP) : B.coordChart hAP x.1 = (x, x)`
- `lemma AffineBase.coordChart_image_horizAxis {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.coordChart hAP '' line B.o B.u = {xy | xy.2 = B.oDiag hAP}`
  (Ex 27.1.4 (1))
- `lemma AffineBase.coordChart_image_vertAxis {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.coordChart hAP '' line B.o B.w = {xy | xy.1 = B.oDiag hAP}`
  (Ex 27.1.4 (2))
- `lemma AffineBase.coordChart_image_diag {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.coordChart hAP '' B.diag hAP = {xy | xy.1 = xy.2}`
  (Ex 27.1.4 (3))
- `lemma AffineBase.horizLine_eq_setOf_snd {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (y : B.diag hAP) :`
  `B.horizLine hAP y.1 = {p | B.coordY hAP p = y}` (Ex 27.1.5 (1))
- `lemma AffineBase.vertLine_eq_setOf_fst {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (x : B.diag hAP) :`
  `B.vertLine hAP x.1 = {p | B.coordX hAP p = x}` (Ex 27.1.5 (2))
- `lemma AffineBase.coordChart_u {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.coordChart hAP B.u = (B.eDiag hAP, B.oDiag hAP)`
- `lemma AffineBase.coordChart_o {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.coordChart hAP B.o = (B.oDiag hAP, B.oDiag hAP)`
- `lemma AffineBase.coordChart_w {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.coordChart hAP B.w = (B.oDiag hAP, B.eDiag hAP)`
- `noncomputable def AffineBase.slopeLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (a : B.diag hAP) : Set X :=`
  `line B.o ((B.coordChart hAP).symm (B.eDiag hAP, a))`
- `lemma AffineBase.o_ne_fromCoord_e {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (a : B.diag hAP) :`
  `B.o ≠ (B.coordChart hAP).symm (B.eDiag hAP, a)`
- `lemma AffineBase.isLine_slopeLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (a : B.diag hAP) : IsLine (B.slopeLine hAP a)`
- `lemma AffineBase.not_isParallel_slopeLine_vertAxis {X : Type u} [Liner X]`
  `(B : AffineBase X) (hAP : IsAffinePlane X) (a : B.diag hAP) :`
  `¬ IsParallel (B.slopeLine hAP a) (line B.o B.w)`
- `noncomputable def AffineBase.affineLine {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (a b : B.diag hAP) : Set X :=`
  `parallelThrough hAP (B.isLine_slopeLine hAP a) ((B.coordChart hAP).symm (B.oDiag hAP, b))`
- `lemma AffineBase.affineLine_spec {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (a b : B.diag hAP) :`
  `IsLine (B.affineLine hAP a b) ∧`
  `(B.coordChart hAP).symm (B.oDiag hAP, b) ∈ B.affineLine hAP a b ∧`
  `IsParallel (B.affineLine hAP a b) (B.slopeLine hAP a)`
- `lemma AffineBase.not_isParallel_affineLine_vertLine {X : Type u} [Liner X]`
  `(B : AffineBase X) (hAP : IsAffinePlane X) (a b x : B.diag hAP) :`
  `¬ IsParallel (B.affineLine hAP a b) (B.vertLine hAP x.1)`
- `noncomputable def AffineBase.baseTernarOp {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (x a b : B.diag hAP) : B.diag hAP`
  (`B.coordY hAP` of unique point in `B.affineLine hAP a b ∩ B.vertLine hAP x.1`)
- `lemma AffineBase.fromCoord_mem_affineLine_iff {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (x a b y : B.diag hAP) :`
  `(B.coordChart hAP).symm (x, y) ∈ B.affineLine hAP a b ↔ y = B.baseTernarOp hAP x a b`
- `lemma AffineBase.mem_affineLine_iff {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (a b : B.diag hAP) (p : X) :`
  `p ∈ B.affineLine hAP a b ↔ B.coordY hAP p = B.baseTernarOp hAP (B.coordX hAP p) a b`
- `lemma AffineBase.slopeLine_o {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.slopeLine hAP (B.oDiag hAP) = line B.o B.u`
- `lemma AffineBase.slopeLine_e {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.slopeLine hAP (B.eDiag hAP) = B.diag hAP`
- `lemma AffineBase.affineLine_o {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) (b : B.diag hAP) :`
  `B.affineLine hAP (B.oDiag hAP) b = B.horizLine hAP b.1`
- `lemma AffineBase.affineLine_e_o {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.affineLine hAP (B.eDiag hAP) (B.oDiag hAP) = B.diag hAP`
- `lemma AffineBase.not_isParallel_affineLine_of_ne {X : Type u} [Liner X]`
  `(B : AffineBase X) (hAP : IsAffinePlane X) {a c : B.diag hAP} (hac : a ≠ c)`
  `(b d : B.diag hAP) : ¬ IsParallel (B.affineLine hAP a b) (B.affineLine hAP c d)`
- `theorem AffineBase.baseTernarOp_axioms {X : Type u} [Liner X] (B : AffineBase X)`
  `(hAP : IsAffinePlane X) :`
  `(∀ x b : B.diag hAP,`
    `B.baseTernarOp hAP x (B.oDiag hAP) b = b ∧`
    `B.baseTernarOp hAP (B.oDiag hAP) x b = b ∧`
    `B.baseTernarOp hAP x (B.eDiag hAP) (B.oDiag hAP) = x ∧`
    `B.baseTernarOp hAP (B.eDiag hAP) x (B.oDiag hAP) = x) ∧`
  `(∀ a x y : B.diag hAP, ∃! b : B.diag hAP, B.baseTernarOp hAP x a b = y) ∧`
  `(∀ a b c d : B.diag hAP, a ≠ c →`
    `∃! x : B.diag hAP, B.baseTernarOp hAP x a b = B.baseTernarOp hAP x c d) ∧`
  `(∀ x₁ y₁ x₂ y₂ : B.diag hAP, x₁ ≠ x₂ →`
    `∃! ab : B.diag hAP × B.diag hAP,`
      `B.baseTernarOp hAP x₁ ab.1 ab.2 = y₁ ∧ B.baseTernarOp hAP x₂ ab.1 ab.2 = y₂)`
  (Thm 27.1.6)

### Abstract ternars & coordinate planes (§27.2)
- `structure Ternar (R : Type u)` (Def 27.2.1):
  - `T : R → R → R → R`
  - `zero : R`
  - `one : R`
  - `zero_ne_one : zero ≠ one`
  - `t1_zero_right : ∀ x b : R, T x zero b = b`
  - `t1_zero_left : ∀ x b : R, T zero x b = b`
  - `t1_one_right : ∀ x : R, T x one zero = x`
  - `t1_one_left : ∀ x : R, T one x zero = x`
  - `t2 : ∀ a x y : R, ∃! b : R, T x a b = y`
  - `t3 : ∀ a b c d : R, a ≠ c → ∃! x : R, T x a b = T x c d`
  - `t4 : ∀ x₁ y₁ x₂ y₂ : R, x₁ ≠ x₂ → ∃! ab : R × R, T x₁ ab.1 ab.2 = y₁ ∧ T x₂ ab.1 ab.2 = y₂`
- `noncomputable def AffineBase.toTernar {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `(B : AffineBase X) : Ternar (B.diag hAP)`
  (`T := B.baseTernarOp hAP`, `zero := B.oDiag hAP`, `one := B.eDiag hAP`) (Thm 27.1.6)
- `theorem Ternar.zero_one_unique {R : Type u} (M : Ternar R) {zero' one' : R}`
  `(hzr : ∀ x b : R, M.T x zero' b = b) (hor : ∀ x : R, M.T x one' zero' = x) :`
  `zero' = M.zero ∧ one' = M.one` (Prop 27.2.2)
- `def Ternar.ofFinite {R : Type u} [Finite R] (T : R → R → R → R) (zero one : R)`
  `(h01 : zero ≠ one) (ht1_zr : ∀ x b : R, T x zero b = b)`
  `(ht1_zl : ∀ x b : R, T zero x b = b) (ht1_or : ∀ x : R, T x one zero = x)`
  `(ht1_ol : ∀ x : R, T one x zero = x) (ht2 : ∀ a x y : R, ∃! b : R, T x a b = y)`
  `(ht3 : ∀ a b c d : R, a ≠ c → ∃! x : R, T x a b = T x c d) : Ternar R` (Prop 27.2.4)
- `def TernarPlane {R : Type u} (_M : Ternar R) : Type u := R × R`
- `def TernarPlane.vertLine {R : Type u} (M : Ternar R) (c : R) : Set (TernarPlane M) :=`
  `{p | p.1 = c}`
- `def TernarPlane.nonVertLine {R : Type u} (M : Ternar R) (a b : R) : Set (TernarPlane M) :=`
  `{p | p.2 = M.T p.1 a b}`
- `def TernarPlane.lineFamily {R : Type u} (M : Ternar R) : Set (Set (TernarPlane M)) :=`
  `{S | (∃ c : R, S = vertLine M c) ∨ (∃ a b : R, S = nonVertLine M a b)}`
- `lemma TernarPlane.lineFamily_hL1 {R : Type u} (M : Ternar R) (p q : TernarPlane M)`
  `(hpq : p ≠ q) : ∃! S : Set (TernarPlane M), S ∈ lineFamily M ∧ p ∈ S ∧ q ∈ S`
- `lemma TernarPlane.lineFamily_hL2 {R : Type u} (M : Ternar R) (S : Set (TernarPlane M))`
  `(hS : S ∈ lineFamily M) : ∃ p q : TernarPlane M, p ≠ q ∧ p ∈ S ∧ q ∈ S`
- `instance TernarPlane.instLinerTernarPlane {R : Type u} (M : Ternar R) : Liner (TernarPlane M)`
  (`ofLineFamily (lineFamily M) (lineFamily_hL1 M) (lineFamily_hL2 M)`)
- `lemma TernarPlane.isLine_iff {R : Type u} (M : Ternar R) (S : Set (TernarPlane M)) :`
  `IsLine S ↔ S ∈ lineFamily M`
- `lemma TernarPlane.isLine_vertLine {R : Type u} (M : Ternar R) (c : R) :`
  `IsLine (vertLine M c)`
- `lemma TernarPlane.isLine_nonVertLine {R : Type u} (M : Ternar R) (a b : R) :`
  `IsLine (nonVertLine M a b)`
- `lemma TernarPlane.line_eq_vertLine {R : Type u} (M : Ternar R) {c y₁ y₂ : R} (hy : y₁ ≠ y₂) :`
  `line (X := TernarPlane M) (c, y₁) (c, y₂) = vertLine M c`
- `lemma TernarPlane.line_eq_nonVertLine {R : Type u} (M : Ternar R) {a b x₁ x₂ : R}`
  `(hx : x₁ ≠ x₂) : line (X := TernarPlane M) (x₁, M.T x₁ a b) (x₂, M.T x₂ a b) =`
  `nonVertLine M a b`
- `def TernarPlane.canonU {R : Type u} (M : Ternar R) : TernarPlane M := (M.one, M.zero)`
- `def TernarPlane.canonO {R : Type u} (M : Ternar R) : TernarPlane M := (M.zero, M.zero)`
- `def TernarPlane.canonW {R : Type u} (M : Ternar R) : TernarPlane M := (M.zero, M.one)`
- `lemma TernarPlane.flatHull_canonBase_eq_univ {R : Type u} (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :`
  `flatHull ({canonU M, canonO M, canonW M} : Set (TernarPlane M)) = Set.univ`
- `theorem TernarPlane.ternarPlane_isAffinePlane {R : Type u} (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :`
  `IsAffinePlane (TernarPlane M) ∧ IsTriangle (canonU M) (canonO M) (canonW M)` (Thm 27.2.5)
- `noncomputable def AffineBase.coordChartEquiv {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `(B : AffineBase X) : LinerEquiv X (TernarPlane (B.toTernar hAP))`
  (`toEquiv := B.coordChart hAP`) (Prop 27.2.6)

---

## 2. `LeanGeom.Liner.Ternar.Morphisms` (§27.3)

- `structure TernarEquiv {R R' : Type u} (M : Ternar R) (M' : Ternar R') extends R ≃ R'`
  (Def 27.3.1):
  - `map_T : ∀ x a b : R, toFun (M.T x a b) = M'.T (toFun x) (toFun a) (toFun b)`
- `instance {R R' : Type u} {M : Ternar R} {M' : Ternar R'} :`
  `CoeFun (TernarEquiv M M') (fun _ => R → R')`
- `def TernarEquiv.refl {R : Type u} (M : Ternar R) : TernarEquiv M M`
- `def TernarEquiv.symm {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') : TernarEquiv M' M`
- `def TernarEquiv.trans {R R' R'' : Type u} {M : Ternar R} {M' : Ternar R'} {M'' : Ternar R''}`
  `(e₁ : TernarEquiv M M') (e₂ : TernarEquiv M' M'') : TernarEquiv M M''`
- `lemma TernarEquiv.map_zero_one {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') : e M.zero = M'.zero ∧ e M.one = M'.one`
- `lemma TernarEquiv.map_zero {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') : e M.zero = M'.zero`
- `lemma TernarEquiv.map_one {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') : e M.one = M'.one`
- `structure BasedAffinePlaneEquiv {X Y : Type u} [Liner X] [Liner Y]`
  `(B : AffineBase X) (B' : AffineBase Y) extends LinerEquiv X Y` (Def 27.3.3):
  - `map_u : toFun B.u = B'.u`
  - `map_o : toFun B.o = B'.o`
  - `map_w : toFun B.w = B'.w`
- `def BasedAffinePlaneEquiv.symm {X Y : Type u} [Liner X] [Liner Y]`
  `{B : AffineBase X} {B' : AffineBase Y} (I : BasedAffinePlaneEquiv B B') :`
  `BasedAffinePlaneEquiv B' B`
- `def BasedAffinePlaneEquiv.trans {X Y Z : Type u} [Liner X] [Liner Y] [Liner Z]`
  `{B : AffineBase X} {B' : AffineBase Y} {B'' : AffineBase Z}`
  `(I₁ : BasedAffinePlaneEquiv B B') (I₂ : BasedAffinePlaneEquiv B' B'') :`
  `BasedAffinePlaneEquiv B B''`
- `lemma BasedAffinePlaneEquiv.isFlatFun {X Y : Type u} [Liner X] [Liner Y]`
  `(I : LinerEquiv X Y) : IsFlatFun I.toEquiv`
- `lemma BasedAffinePlaneEquiv.isParallel_image {X Y : Type u} [Liner X] [Liner Y]`
  `(I : LinerEquiv X Y) {A C : Set X} (h : IsParallel A C) :`
  `IsParallel (I.toEquiv '' A) (I.toEquiv '' C)`
- `lemma BasedAffinePlaneEquiv.map_parallelThrough {X Y : Type u} [Liner X] [Liner Y]`
  `(I : LinerEquiv X Y) (hAP : IsAffinePlane X) (hAP' : IsAffinePlane Y) {S : Set X}`
  `(hS : IsLine S) (p : X) :`
  `I.toEquiv '' parallelThrough hAP hS p =`
  `parallelThrough hAP' ((I.isLine_image_iff S).mpr hS) (I.toEquiv p)`
- `lemma BasedAffinePlaneEquiv.map_diunit {X Y : Type u} [Liner X] [Liner Y]`
  `{B : AffineBase X} {B' : AffineBase Y} (I : BasedAffinePlaneEquiv B B')`
  `(hAP : IsAffinePlane X) (hAP' : IsAffinePlane Y) :`
  `I.toLinerEquiv (B.diunit hAP) = B'.diunit hAP'`
- `lemma BasedAffinePlaneEquiv.map_diag {X Y : Type u} [Liner X] [Liner Y]`
  `{B : AffineBase X} {B' : AffineBase Y} (I : BasedAffinePlaneEquiv B B')`
  `(hAP : IsAffinePlane X) (hAP' : IsAffinePlane Y) :`
  `I.toLinerEquiv.toEquiv '' B.diag hAP = B'.diag hAP'`
- `noncomputable def BasedAffinePlaneEquiv.toTernarEquiv {X Y : Type u} [Liner X] [Liner Y]`
  `{B : AffineBase X} {B' : AffineBase Y} (I : BasedAffinePlaneEquiv B B')`
  `(hAP : IsAffinePlane X) (hAP' : IsAffinePlane Y) :`
  `TernarEquiv (B.toTernar hAP) (B'.toTernar hAP')`
- `def TernarPlane.canonBase {R : Type u} (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) : AffineBase (TernarPlane M)`
  (`u := canonU M`, `o := canonO M`, `w := canonW M`)
- `lemma TernarPlane.canonBase_diunit {R : Type u} (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :`
  `(canonBase M h3).diunit (ternarPlane_isAffinePlane M h3).1 = ((M.one, M.one) : TernarPlane M)`
- `lemma TernarPlane.canonBase_diag {R : Type u} (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :`
  `(canonBase M h3).diag (ternarPlane_isAffinePlane M h3).1 = nonVertLine M M.one M.zero`
- `noncomputable def TernarPlane.baseTernarEquiv {R : Type u} (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :`
  `TernarEquiv M ((canonBase M h3).toTernar (ternarPlane_isAffinePlane M h3).1)` (Prop 27.3.2)
- `def TernarEquiv.toBasedAffinePlaneEquiv {R₁ R₂ : Type u} {M₁ : Ternar R₁} {M₂ : Ternar R₂}`
  `(h3₁ : ∃ c : R₁, c ≠ M₁.zero ∧ c ≠ M₁.one) (h3₂ : ∃ c : R₂, c ≠ M₂.zero ∧ c ≠ M₂.one)`
  `(F : TernarEquiv M₁ M₂) :`
  `BasedAffinePlaneEquiv (TernarPlane.canonBase M₁ h3₁) (TernarPlane.canonBase M₂ h3₂)`
- `theorem ternarEquiv_iff_basedAffinePlaneEquiv {R₁ R₂ : Type u} {M₁ : Ternar R₁}`
  `{M₂ : Ternar R₂} (h3₁ : ∃ c : R₁, c ≠ M₁.zero ∧ c ≠ M₁.one)`
  `(h3₂ : ∃ c : R₂, c ≠ M₂.zero ∧ c ≠ M₂.one) :`
  `Nonempty (TernarEquiv M₁ M₂) ↔`
  `Nonempty (BasedAffinePlaneEquiv (TernarPlane.canonBase M₁ h3₁) (TernarPlane.canonBase M₂ h3₂))`
  (Thm 27.3.4)
- `theorem basedAffinePlaneEquiv_iff_ternarEquiv {X Y : Type u} [Liner X] [Liner Y]`
  `(hAP₁ : IsAffinePlane X) (hAP₂ : IsAffinePlane Y) (B₁ : AffineBase X) (B₂ : AffineBase Y) :`
  `Nonempty (BasedAffinePlaneEquiv B₁ B₂) ↔`
  `Nonempty (TernarEquiv (B₁.toTernar hAP₁) (B₂.toTernar hAP₂))` (Cor 27.3.5)
- `structure TernarIsotopism {R R' : Type u} (M : Ternar R) (M' : Ternar R')` (Def 27.3.6):
  - `F : R ≃ R'`
  - `G : R ≃ R'`
  - `H : R ≃ R'`
  - `map_T : ∀ x a b : R, H (M.T x a b) = M'.T (F x) (G a) (H b)`
- `theorem TernarIsotopism.map_zero {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(iso : TernarIsotopism M M') : iso.F M.zero = M'.zero ∧ iso.G M.zero = M'.zero` (Prop 27.3.8)
- `def TernarIsotopism.toLinerEquiv {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(iso : TernarIsotopism M M') : LinerEquiv (TernarPlane M) (TernarPlane M')`
  (`toEquiv := Equiv.prodCongr iso.F iso.H`) (Prop 27.3.9)
- `theorem TernarIsotopism.ofLinerEquiv {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(F H : R ≃ R') (hF0 : F M.zero = M'.zero)`
  `(Ψ : LinerEquiv (TernarPlane M) (TernarPlane M'))`
  `(hΨ : ∀ p : TernarPlane M, Ψ p = (F p.1, H p.2)) :`
  `∃! G : R ≃ R', ∀ x a b : R, H (M.T x a b) = M'.T (F x) (G a) (H b)` (Prop 27.3.10)
- `theorem AffineBase.isotopism_of_same_axes {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `(B B' : AffineBase X) (hH : line B.o B.u = line B'.o B'.u)`
  `(hV : line B.o B.w = line B'.o B'.w) :`
  `Nonempty (TernarIsotopism (B.toTernar hAP) (B'.toTernar hAP))` (Prop 27.3.11)

---

## 3. `LeanGeom.Liner.Ternar.Operations` (§27.4–27.6)

### Plus, puls, dot, loops, and 0-loops (§27.4)
- `def Ternar.plus {R : Type u} (M : Ternar R) (x b : R) : R := M.T x M.one b`
- `def Ternar.puls {R : Type u} (M : Ternar R) (x b : R) : R := M.T M.one x b`
- `def Ternar.dot {R : Type u} (M : Ternar R) (x a : R) : R := M.T x a M.zero`
- `def Ternar.IsPlusEqPuls {R : Type u} (M : Ternar R) : Prop :=`
  `∀ x b : R, M.plus x b = M.puls x b` (Def 27.4.1)
- `def Ternar.IsLinear {R : Type u} (M : Ternar R) : Prop :=`
  `∀ x a b : R, M.T x a b = M.plus (M.dot x a) b ∧ M.T x a b = M.puls (M.dot x a) b`
  (Def 27.4.2)
- `theorem Ternar.isLinear_tfae {R : Type u} (M : Ternar R) : List.TFAE` (Prop 27.4.3, 1-based):
  1. `M.IsLinear`
  2. `∀ x a b : R, M.T x a b = M.plus (M.dot x a) b`
  3. `∀ x a b : R, M.T x a b = M.puls (M.dot x a) b`
  4. `M.IsPlusEqPuls ∧ ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b`
- `def Ternar.ofDivisionRing {K : Type u} [DivisionRing K] : Ternar K`
  (`T x a b := x * a + b`, `zero := 0`, `one := 1`) (Ex 27.4.4)
- `lemma Ternar.ofDivisionRing_isLinear {K : Type u} [DivisionRing K] :`
  `(ofDivisionRing (K := K)).IsLinear` (Ex 27.4.4)
- `def IsLoop {M : Type u} (op : M → M → M) (e : M) : Prop :=`
  `(∀ x : M, op e x = x ∧ op x e = x) ∧ (∀ a b : M, ∃! x : M, op x a = b) ∧`
  `(∀ a b : M, ∃! y : M, op a y = b)`
- `def IsZeroLoop {M : Type u} (op : M → M → M) (z e : M) : Prop :=`
  `(∀ x : M, op e x = x ∧ op x e = x) ∧ (∀ x : M, op x z = z ∧ op z x = z) ∧`
  `(∀ a : M, a ≠ z → ∀ b : M, (∃! x : M, op x a = b) ∧ (∃! y : M, op a y = b))`
- `theorem isLoop_units_of_isZeroLoop {M : Type u} {op : M → M → M} {z e : M}`
  `(hze : z ≠ e) (h : IsZeroLoop op z e) :`
  `IsLoop (M := {x : M // x ≠ z}) (fun x y => ⟨op x.1 y.1, _⟩) ⟨e, hze.symm⟩` (Ex 27.4.6)
- `theorem Ternar.operations_properties {R : Type u} (M : Ternar R) :`
  `IsLoop M.plus M.zero ∧ IsLoop M.puls M.zero ∧ IsZeroLoop M.dot M.zero M.one ∧`
  `(∀ x : R, M.plus M.one x = M.puls M.one x) ∧`
  `(∀ a : R, a ≠ M.one → ∀ b : R, ∃! x : R, M.dot x a = M.plus x b)` (Thm 27.4.7)
- `lemma AffineBase.plus_self_eq_zero_iff {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `(B : AffineBase X) (x : B.diag hAP) :`
  `(B.toTernar hAP).plus x x = B.oDiag hAP ↔`
  `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
    `((B.coordChart hAP).symm (x, B.oDiag hAP))) (line B.o x.1)` (Lem 27.4.8)

### Triloops (§27.5)
- `structure Triloop (R : Type u)` (Def 27.5.1):
  - `add : R → R → R`
  - `puls : R → R → R`
  - `mul : R → R → R`
  - `zero : R`
  - `one : R`
  - `zero_ne_one : zero ≠ one`
  - `tl0 : ∀ x : R, add x zero = x ∧ add zero x = x`
  - `tl1 : ∀ a b : R, (∃! x : R, add x a = b) ∧ (∃! y : R, add a y = b)`
  - `tl2 : ∀ x : R, puls x zero = x ∧ puls zero x = x`
  - `tl3 : ∀ a b : R, (∃! x : R, puls x a = b) ∧ (∃! y : R, puls a y = b)`
  - `tl4 : ∀ x : R, mul x zero = zero ∧ mul zero x = zero ∧ mul x one = x ∧ mul one x = x`
  - `tl5 : ∀ a : R, a ≠ zero → ∀ b : R, (∃! x : R, mul x a = b) ∧ (∃! y : R, mul a y = b)`
- `def Ternar.toTriloop {R : Type u} (M : Ternar R) : Triloop R`
  (`add := M.plus`, `puls := M.puls`, `mul := M.dot`, `zero := M.zero`, `one := M.one`)
- `def Triloop.IsPlusEqPuls {R : Type u} (L : Triloop R) : Prop :=`
  `∀ x y : R, L.add x y = L.puls x y` (Def 27.5.3 (1))
- `def Triloop.IsPlusOnePuls {R : Type u} (L : Triloop R) : Prop :=`
  `∀ y : R, L.add L.one y = L.puls L.one y` (Def 27.5.3 (2))
- `def Triloop.IsPlanar {R : Type u} (L : Triloop R) : Prop :=`
  `∃ M : Ternar R, M.toTriloop = L` (Def 27.5.3 (3))
- `def Triloop.IsConcurrent {R : Type u} (L : Triloop R) : Prop :=`
  `∀ a : R, a ≠ L.one → ∀ b : R, ∃! x : R, L.mul x a = L.add x b` (Def 27.5.3 (4))
- `lemma Triloop.IsPlusEqPuls.isPlusOnePuls {R : Type u} (L : Triloop R)`
  `(h : L.IsPlusEqPuls) : L.IsPlusOnePuls`
- `theorem Triloop.IsPlanar.isPlusOnePuls_and_isConcurrent {R : Type u} (L : Triloop R)`
  `(h : L.IsPlanar) : L.IsPlusOnePuls ∧ L.IsConcurrent` (Prop 27.5.4)

### Biloops (§27.6)
- `structure Biloop (R : Type u)` (Def 27.6.1):
  - `add : R → R → R`
  - `mul : R → R → R`
  - `zero : R`
  - `one : R`
  - `zero_ne_one : zero ≠ one`
  - `bl0 : ∀ x : R, add x zero = x ∧ add zero x = x`
  - `bl1 : ∀ a b : R, (∃! x : R, add x a = b) ∧ (∃! y : R, add a y = b)`
  - `bl2 : ∀ x : R, mul x zero = zero ∧ mul zero x = zero ∧ mul x one = x ∧ mul one x = x`
  - `bl3 : ∀ a : R, a ≠ zero → ∀ b : R, (∃! x : R, mul x a = b) ∧ (∃! y : R, mul a y = b)`
- `def Triloop.toBiloop {R : Type u} (L : Triloop R) : Biloop R`
  (`add := L.add`, `mul := L.mul`, `zero := L.zero`, `one := L.one`) (Def 27.6.5 (1))
- `def Biloop.toTriloop {R : Type u} (B : Biloop R) : Triloop R`
  (`add := B.add`, `puls := B.add`, `mul := B.mul`, `zero := B.zero`, `one := B.one`)
  (Def 27.6.5 (2))
- `def Ternar.toBiloop {R : Type u} (M : Ternar R) : Biloop R := M.toTriloop.toBiloop`
- `def Biloop.IsPlanar {R : Type u} (B : Biloop R) : Prop :=`
  `∃ M : Ternar R, M.toBiloop = B` (Def 27.6.6 (1))
- `def Biloop.IsLinear {R : Type u} (B : Biloop R) : Prop :=`
  `∃ M : Ternar R, M.T = (fun x a b => B.add (B.mul x a) b) ∧ M.zero = B.zero ∧ M.one = B.one`
  (Def 27.6.6 (2))
- `def Biloop.IsConcurrent {R : Type u} (B : Biloop R) : Prop :=`
  `∀ a : R, a ≠ B.one → ∀ b : R, ∃! x : R, B.mul x a = B.add x b` (Def 27.6.6 (3))
- `lemma Biloop.IsLinear.isPlanar {R : Type u} (B : Biloop R) (h : B.IsLinear) : B.IsPlanar`
- `lemma Biloop.IsPlanar.isConcurrent {R : Type u} (B : Biloop R) (h : B.IsPlanar) :`
  `B.IsConcurrent`
- `theorem Biloop.isLinear_iff {R : Type u} (B : Biloop R) :`
  `B.IsLinear ↔`
  `(∀ a b c d : R, a ≠ c → ∃! x : R, B.add (B.mul x a) b = B.add (B.mul x c) d) ∧`
  `(∀ x₁ y₁ x₂ y₂ : R, x₁ ≠ x₂ →`
    `∃! ab : R × R, B.add (B.mul x₁ ab.1) ab.2 = y₁ ∧ B.add (B.mul x₂ ab.1) ab.2 = y₂)`
  (Prop 27.6.12)
- `theorem Triloop.IsPlanar.toBiloop {R : Type u} {L : Triloop R} (h : L.IsPlanar) :`
  `L.toBiloop.IsPlanar` (Prop 27.6.7)
- `theorem Triloop.isConcurrent_iff_toBiloop {R : Type u} (L : Triloop R) :`
  `L.IsConcurrent ↔ L.toBiloop.IsConcurrent` (Prop 27.6.8)
- `structure BiloopIsotopism {R R' : Type u} (B : Biloop R) (B' : Biloop R')` (Def 27.6.13):
  - `F : R ≃ R'`
  - `G : R ≃ R'`
  - `H : R ≃ R'`
  - `map_op : ∀ x y z : R, H (B.add (B.mul x y) z) = B'.add (B'.mul (F x) (G y)) (H z)`
- `theorem Ternar.isotopic_iff_biloopIsotopism_of_isLinear {R R' : Type u}`
  `{M : Ternar R} {M' : Ternar R'} (hM : M.IsLinear) (hM' : M'.IsLinear) :`
  `Nonempty (TernarIsotopism M M') ↔ Nonempty (BiloopIsotopism M.toBiloop M'.toBiloop)`
  (Prop 27.6.14)

---

## 4. `LeanGeom.Liner.Ternar.Transfinite` (§27.7)

- `def FamParallel {X : Type u} (𝒜 ℬ : Set (X ≃ X)) : Prop :=`
  `∀ f ∈ 𝒜, ∀ g ∈ ℬ, f ≠ g → ∀ x : X, f x ≠ g x`
- `def FamTransversal {X : Type u} (𝒜 ℬ : Set (X ≃ X)) : Prop :=`
  `∀ f ∈ 𝒜, ∀ g ∈ ℬ, f ≠ g → ∃! x : X, f x = g x`
- `def FamSubtransversal {X : Type u} (𝒜 ℬ : Set (X ≃ X)) : Prop :=`
  `∀ f ∈ 𝒜, ∀ g ∈ ℬ, f ≠ g → ∀ x₁ x₂ : X, f x₁ = g x₁ → f x₂ = g x₂ → x₁ = x₂`
- `def PartSubtransversal {X : Type u} (φ : Set (X × X)) (𝒜 : Set (X ≃ X)) : Prop :=`
  `∀ f ∈ 𝒜, ∀ p₁ ∈ φ, ∀ p₂ ∈ φ, p₁.2 = f p₁.1 → p₂.2 = f p₂.1 → p₁ = p₂`
- `lemma FamParallel.subtransversal {X : Type u} {𝒜 ℬ : Set (X ≃ X)}`
  `(h : FamParallel 𝒜 ℬ) : FamSubtransversal 𝒜 ℬ`
- `lemma FamTransversal.subtransversal {X : Type u} {𝒜 ℬ : Set (X ≃ X)}`
  `(h : FamTransversal 𝒜 ℬ) : FamSubtransversal 𝒜 ℬ`
- `lemma mk_initSeg_lt {I : Type u} {r : I → I → Prop} [IsWellOrder I r]`
  `(hord : Ordinal.type r = (#I).ord) (i : I) : #{j : I | r j i} < #I`
- `lemma exists_wellOrder_ord (I : Type u) :`
  `∃ (r : I → I → Prop) (_ : IsWellOrder I r), Ordinal.type r = (#I).ord`
- `theorem exists_bijection_extending {X : Type u} [Infinite X]`
  `{𝒜₀ 𝒜₁ : Set (X ≃ X)} (hsub : 𝒜₀ ⊆ 𝒜₁) (hsubtr : FamSubtransversal 𝒜₁ 𝒜₁)`
  `(h𝒜₀_lt : #𝒜₀ < #X)`
  `(hsup : ∃ μ : Cardinal.{u}, μ < #X ∧`
    `∀ p : X × X, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) → #{f : 𝒜₁ | f.1 p.1 = p.2} ≤ μ)`
  `{φ : Set (X × X)} (hφ_inj : IsPartialInj φ) (hφ_lt : #φ < #X)`
  `(hφ_disj : ∀ p ∈ φ, ∀ f ∈ 𝒜₀, f p.1 ≠ p.2) (hφ_subtr : PartSubtransversal φ 𝒜₁) :`
  `∃ Φ : X ≃ X,`
    `(∀ p ∈ φ, Φ p.1 = p.2) ∧ (∀ f ∈ 𝒜₀, ∀ x : X, Φ x ≠ f x) ∧`
    `(∀ f ∈ 𝒜₁ \ 𝒜₀, ∃! x : X, Φ x = f x)` (Lem 27.7.3)
- `theorem exists_partition_bijections {X : Type u} [Infinite X]`
  `(puls : X → X → X) (zero one a : X) (hloop : IsLoop puls zero)`
  `(h01 : zero ≠ one) (ha0 : a ≠ zero) {𝒜₀ 𝒜₁ : Set (X ≃ X)}`
  `(h𝒜₀_par : FamParallel 𝒜₀ 𝒜₀) (h𝒜₁_subtr : FamSubtransversal 𝒜₁ 𝒜₁)`
  `(h𝒜₀_tr : FamTransversal 𝒜₀ (𝒜₁ \ 𝒜₀)) (h𝒜₀_lt : #𝒜₀ < #X)`
  `(hsup : ∃ μ : Cardinal.{u}, μ < #X ∧`
    `∀ p : X × X, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) → #{f : 𝒜₁ | f.1 p.1 = p.2} ≤ μ)`
  `(h𝒜₀_eq : ∀ f ∈ 𝒜₀, f one = puls a (f zero))`
  `(h𝒜₁_ne : ∀ f ∈ 𝒜₁ \ 𝒜₀, ∃ b : X, b ≠ a ∧ f one = puls b (f zero)) :`
  `∃ ℱ : Set (X ≃ X),`
    `𝒜₀ ⊆ ℱ ∧ FamParallel ℱ ℱ ∧ FamTransversal ℱ (𝒜₁ \ 𝒜₀) ∧`
    `(∀ p : X × X, ∃ f ∈ ℱ, f p.1 = p.2) ∧ (∀ f ∈ ℱ, f one = puls a (f zero))`
  (Lem 27.7.4, Claim 27.7.5)

---

## 5. `LeanGeom.Liner.Ternar.InfinitePlanar` (§27.7)

- `theorem Triloop.isPlanar_iff_of_infinite {R : Type u} (L : Triloop R) [Infinite R] :`
  `L.IsPlanar ↔ L.IsPlusOnePuls ∧ L.IsConcurrent` (Thm 27.7.2)
- `theorem Biloop.isPlanar_iff_of_infinite {R : Type u} [Infinite R] (B : Biloop R) :`
  `B.IsPlanar ↔ B.IsConcurrent` (Thm 27.7.1, Hughes–Wilker)

---

## 6. `LeanGeom.Liner.Ternar.InfiniteLoops` (§27.7)

- `theorem exists_concurrent_biloop_of_isLoop {R : Type u} [Infinite R]`
  `(add : R → R → R) (zero one : R) (hloop : IsLoop add zero) (h01 : zero ≠ one) :`
  `∃ B : Biloop R, B.add = add ∧ B.zero = zero ∧ B.one = one ∧ B.IsConcurrent` (Prop 27.7.11)
- `theorem exists_ternar_plus_of_isLoop {R : Type u} [Infinite R]`
  `(add : R → R → R) (zero one : R) (hloop : IsLoop add zero) (h01 : zero ≠ one) :`
  `∃ M : Ternar R, M.zero = zero ∧ M.one = one ∧ M.plus = add` (Cor 27.7.13, Wilker)
- `theorem exists_ternar_plus_puls_of_isLoop {R : Type u} [Infinite R]`
  `(add puls : R → R → R) (zero one : R)`
  `(hadd : IsLoop add zero) (hpuls : IsLoop puls zero) (h01 : zero ≠ one)`
  `(hp1p : ∀ x : R, add one x = puls one x) :`
  `∃ M : Ternar R, M.zero = zero ∧ M.one = one ∧ M.plus = add ∧ M.puls = puls` (Cor 27.7.14)
- `theorem exists_concurrent_biloop_of_isZeroLoop {R : Type u} [Infinite R]`
  `(mul : R → R → R) (zero one : R) (hzloop : IsZeroLoop mul zero one) (h01 : zero ≠ one) :`
  `∃ B : Biloop R, B.mul = mul ∧ B.zero = zero ∧ B.one = one ∧ B.IsConcurrent` (Prop 27.7.15)
- `theorem exists_ternar_dot_of_isZeroLoop {R : Type u} [Infinite R]`
  `(mul : R → R → R) (zero one : R) (hzloop : IsZeroLoop mul zero one) (h01 : zero ≠ one) :`
  `∃ M : Ternar R, M.zero = zero ∧ M.one = one ∧ M.dot = mul` (Cor 27.7.16, Wilker)

---

## 7. `LeanGeom.Liner.Ternar.PermGroup` (§27.8)

- `noncomputable def Ternar.perm {R : Type u} (M : Ternar R) (a : R) (ha : a ≠ M.zero)`
  `(b : R) : Equiv.Perm R` (`toFun x := M.T x a b`) (Def 27.8.1)
- `@[simp] lemma Ternar.perm_apply {R : Type u} (M : Ternar R) (a : R) (ha : a ≠ M.zero)`
  `(b x : R) : M.perm a ha b x = M.T x a b`
- `def Ternar.symSet {R : Type u} (M : Ternar R) : Set (Equiv.Perm R) :=`
  `{f | ∃ (a : R) (ha : a ≠ M.zero) (b : R), f = M.perm a ha b}` (Def 27.8.1)
- `def Ternar.symGroup {R : Type u} (M : Ternar R) : Subgroup (Equiv.Perm R) :=`
  `Subgroup.closure M.symSet` (Def 27.8.1)
- `def Ternar.symPlusSet {R : Type u} (M : Ternar R) : Set (Equiv.Perm R) :=`
  `{f | ∃ b : R, f = M.perm M.one M.zero_ne_one.symm b}` (Def 27.8.1)
- `def Ternar.symPlusGroup {R : Type u} (M : Ternar R) : Subgroup (Equiv.Perm R) :=`
  `Subgroup.closure M.symPlusSet` (Def 27.8.1)
- `lemma Ternar.symPlusSet_subset_symSet {R : Type u} (M : Ternar R) :`
  `M.symPlusSet ⊆ M.symSet`
- `lemma Ternar.symPlusGroup_le_symGroup {R : Type u} (M : Ternar R) :`
  `M.symPlusGroup ≤ M.symGroup`
- `theorem Ternar.symSet_isSharplyTwoTransitive {R : Type u} (M : Ternar R) :`
  `IsSharplyNTransitive M.symSet 2` (§27.8)
- `theorem Ternar.symPlusSet_isSharplyTransitive {R : Type u} (M : Ternar R) :`
  `IsSharplyTransitivePerm M.symPlusSet` (§27.8)
- `theorem AffineBase.thalesian_symGroup_tfae {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `(B : AffineBase X) : List.TFAE` (Thm 27.8.2 (1)–(3), 1-based):
  1. `IsThalesian X`
  2. `IsAffineType (B.toTernar hAP).symGroup`
  3. `∃ N : Subgroup (Equiv.Perm (B.diag hAP)),`
     `(N : Set (Equiv.Perm (B.diag hAP))) = (B.toTernar hAP).symPlusSet ∧`
     `N ≤ (B.toTernar hAP).symGroup ∧`
     `(∀ g ∈ (B.toTernar hAP).symGroup, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧`
     `(∀ a b : N, a * b = b * a)`
- `theorem AffineBase.not_alternatingGroup_le_symGroup_of_isThalesian {X : Type u} [Liner X]`
  `(hAP : IsAffinePlane X) (B : AffineBase X)`
  `[Fintype (B.diag hAP)] [DecidableEq (B.diag hAP)] (hTh : IsThalesian X)`
  `(hne3 : Fintype.card (B.diag hAP) ≠ 3) (hne4 : Fintype.card (B.diag hAP) ≠ 4) :`
  `¬ alternatingGroup (B.diag hAP) ≤ (B.toTernar hAP).symGroup` (Thm 27.8.2 (1) → (4))

---

## 8. `LeanGeom.Liner.Ternar.Subternar` (§28.1–28.2)

### Auxiliary operations (§28.1, Rem 27.2.3)
- `noncomputable def Ternar.T2 {R : Type u} (M : Ternar R) (x a y : R) : R`
  (unique `b` with `M.T x a b = y`)
- `lemma Ternar.T_T2 {R : Type u} (M : Ternar R) (x a y : R) : M.T x a (M.T2 x a y) = y`
- `lemma Ternar.T2_unique {R : Type u} (M : Ternar R) {x a y b : R} (h : M.T x a b = y) :`
  `b = M.T2 x a y`
- `noncomputable def Ternar.T3 {R : Type u} (M : Ternar R) (a b c d : R) (hac : a ≠ c) : R`
  (unique `x` with `M.T x a b = M.T x c d`)
- `lemma Ternar.T_T3 {R : Type u} (M : Ternar R) (a b c d : R) (hac : a ≠ c) :`
  `M.T (M.T3 a b c d hac) a b = M.T (M.T3 a b c d hac) c d`
- `lemma Ternar.T3_unique {R : Type u} (M : Ternar R) {a b c d x : R} (hac : a ≠ c)`
  `(h : M.T x a b = M.T x c d) : x = M.T3 a b c d hac`
- `noncomputable def Ternar.T4' {R : Type u} (M : Ternar R) (x y x' y' : R) (hxx' : x ≠ x') : R`
  (unique `a` with `M.T x a b = y ∧ M.T x' a b = y'`)
- `noncomputable def Ternar.T4'' {R : Type u} (M : Ternar R) (x y x' y' : R) (hxx' : x ≠ x') : R`
  (unique `b` with `M.T x a b = y ∧ M.T x' a b = y'`)
- `lemma Ternar.T_T4_left {R : Type u} (M : Ternar R) (x y x' y' : R) (hxx' : x ≠ x') :`
  `M.T x (M.T4' x y x' y' hxx') (M.T4'' x y x' y' hxx') = y`
- `lemma Ternar.T_T4_right {R : Type u} (M : Ternar R) (x y x' y' : R) (hxx' : x ≠ x') :`
  `M.T x' (M.T4' x y x' y' hxx') (M.T4'' x y x' y' hxx') = y'`
- `lemma Ternar.T4_unique {R : Type u} (M : Ternar R) {x y x' y' a b : R} (hxx' : x ≠ x')`
  `(h₁ : M.T x a b = y) (h₂ : M.T x' a b = y') :`
  `a = M.T4' x y x' y' hxx' ∧ b = M.T4'' x y x' y' hxx'`

### Subternars (§28.1)
- `def Ternar.IsSubternar {R : Type u} (M : Ternar R) (S : Set R) : Prop :=`
  `∃ M' : Ternar S, ∀ x a b : S, (M'.T x a b).1 = M.T x.1 a.1 b.1` (Def 28.1.1)
- `noncomputable def Ternar.IsSubternar.toTernar {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) : Ternar S`
- `lemma Ternar.IsSubternar.toTernar_T {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) (x a b : S) : (hS.toTernar.T x a b).1 = M.T x.1 a.1 b.1`
- `theorem Ternar.isSubternar_iff {R : Type u} (M : Ternar R) (S : Set R) :`
  `M.IsSubternar S ↔`
  `M.zero ∈ S ∧ M.one ∈ S ∧`
  `(∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, M.T x a b ∈ S) ∧`
  `(∀ x ∈ S, ∀ a ∈ S, ∀ y ∈ S, M.T2 x a y ∈ S) ∧`
  `(∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ hac : a ≠ c, M.T3 a b c d hac ∈ S) ∧`
  `(∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, ∀ hxx' : x ≠ x',`
    `M.T4' x y x' y' hxx' ∈ S ∧ M.T4'' x y x' y' hxx' ∈ S)` (Prop 28.1.2)
- `lemma Ternar.IsSubternar.zero_mem {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) : M.zero ∈ S`
- `lemma Ternar.IsSubternar.one_mem {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) : M.one ∈ S`
- `lemma Ternar.IsSubternar.T_mem {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) {x a b : R} (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) : M.T x a b ∈ S`
- `lemma Ternar.IsSubternar.toTernar_zero {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) : hS.toTernar.zero.1 = M.zero`
- `lemma Ternar.IsSubternar.toTernar_one {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) : hS.toTernar.one.1 = M.one`
- `theorem Ternar.isSubternar_iff_of_finite {R : Type u} (M : Ternar R) {S : Set R}`
  `(hfin : S.Finite) :`
  `M.IsSubternar S ↔ ¬ S ⊆ {M.zero} ∧ ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, M.T x a b ∈ S` (Thm 28.1.3)
- `theorem Ternar.isSubternar_pair_zero_one_iff {R : Type u} (M : Ternar R) :`
  `M.IsSubternar ({M.zero, M.one} : Set R) ↔ M.plus M.one M.one = M.zero` (Cor 28.1.4)

### Minimal ternars (§28.2)
- `theorem Ternar.isSubternar_sInter {R : Type u} (M : Ternar R) {𝒮 : Set (Set R)}`
  `(h𝒮 : ∀ S ∈ 𝒮, M.IsSubternar S) : M.IsSubternar (⋂₀ 𝒮)` (Cor 28.2.1)
- `def Ternar.IsMinimal {R : Type u} (M : Ternar R) : Prop :=`
  `∀ S : Set R, M.IsSubternar S → S = Set.univ` (Def 28.2.2)
- `lemma Ternar.isSubternar_univ {R : Type u} (M : Ternar R) : M.IsSubternar (Set.univ : Set R)`
- `def Ternar.minSubternar {R : Type u} (M : Ternar R) : Set R :=`
  `⋂₀ {S : Set R | M.IsSubternar S}` (Thm 28.2.3)
- `theorem Ternar.isSubternar_minSubternar {R : Type u} (M : Ternar R) :`
  `M.IsSubternar M.minSubternar`
- `lemma Ternar.minSubternar_subset {R : Type u} (M : Ternar R) {S : Set R}`
  `(hS : M.IsSubternar S) : M.minSubternar ⊆ S`
- `theorem Ternar.isMinimal_minSubternar {R : Type u} (M : Ternar R) :`
  `M.isSubternar_minSubternar.toTernar.IsMinimal`
- `noncomputable def Ternar.subternarIter {R : Type u} (M : Ternar R) : ℕ → Set R`
  (recursive sequence `(S_n)` starting at `{M.zero, M.one}`, Thm 28.2.3)
- `lemma Ternar.zero_one_mem_subternarIter {R : Type u} (M : Ternar R) (n : ℕ) :`
  `M.zero ∈ M.subternarIter n ∧ M.one ∈ M.subternarIter n`
- `lemma Ternar.subternarIter_subset_succ {R : Type u} (M : Ternar R) (n : ℕ) :`
  `M.subternarIter n ⊆ M.subternarIter (n + 1)`
- `lemma Ternar.subternarIter_mono {R : Type u} (M : Ternar R) {m n : ℕ} (h : m ≤ n) :`
  `M.subternarIter m ⊆ M.subternarIter n`
- `theorem Ternar.minSubternar_eq_iUnion_subternarIter {R : Type u} (M : Ternar R) :`
  `M.minSubternar = ⋃ n : ℕ, M.subternarIter n` (Thm 28.2.3)
- `def Ternar.finiteIter {R : Type u} (M : Ternar R) : ℕ → Set R`
  (recursive sequence `(F_n)` starting at `{M.zero, M.one}` under `M.T`, Thm 28.2.3)
- `lemma Ternar.zero_one_mem_finiteIter {R : Type u} (M : Ternar R) (n : ℕ) :`
  `M.zero ∈ M.finiteIter n ∧ M.one ∈ M.finiteIter n`
- `lemma Ternar.finiteIter_subset_succ {R : Type u} (M : Ternar R) (n : ℕ) :`
  `M.finiteIter n ⊆ M.finiteIter (n + 1)`
- `lemma Ternar.finiteIter_mono {R : Type u} (M : Ternar R) {m n : ℕ} (h : m ≤ n) :`
  `M.finiteIter m ⊆ M.finiteIter n`
- `theorem Ternar.minSubternar_eq_iUnion_finiteIter {R : Type u} (M : Ternar R) [Finite R] :`
  `M.minSubternar = ⋃ n : ℕ, M.finiteIter n` (Thm 28.2.3)
- `lemma Ternar.isSubternar_fixedPoints {R : Type u} (M : Ternar R) (A : TernarEquiv M M) :`
  `M.IsSubternar {x : R | A x = x}`
- `theorem Ternar.IsMinimal.aut_eq_id {R : Type u} {M : Ternar R} (hmin : M.IsMinimal)`
  `(A : TernarEquiv M M) (x : R) : A x = x` (Thm 28.2.4)
- `theorem Ternar.IsMinimal.subsingleton_equiv {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(hmin : M.IsMinimal) : Subsingleton (TernarEquiv M M')` (Rem 28.2.5)

---

## 9. `LeanGeom.Liner.Ternar.Characteristic` (§28.1, §28.3)

- `theorem Ternar.IsSubternar.card_sq_eq_or_le {R : Type u} {M : Ternar R} {S : Set R}`
  `(hS : M.IsSubternar S) (hlt : #S < #R) : #S ^ 2 = #R ∨ #S ^ 2 + #S ≤ #R` (Prop 28.1.6)
- `def Ternar.char {R : Type u} (M : Ternar R) : Cardinal.{u} := #M.minSubternar` (Def 28.3.1)
- `theorem Ternar.isMinimal_iff_char_eq_mk {R : Type u} (M : Ternar R) [Finite R] :`
  `M.IsMinimal ↔ M.char = #R` (Rem 28.3.2)
- `theorem Ternar.char_eq_or_sq_eq_or_le {R : Type u} (M : Ternar R) :`
  `M.char = #R ∨ M.char ^ 2 = #R ∨ M.char ^ 2 + M.char ≤ #R` (Prop 28.3.3 (2))

---

## 10. `LeanGeom.Liner.Ternar.TriangleChar` (§28.4)

- `def IsPlayfairTriangle {X : Type u} [Liner X] (u o w : X) : Prop :=`
  `IsTriangle u o w ∧ IsAffinePlane (flatHull ({u, o, w} : Set X))` (Def 28.4.1)
- `lemma IsPlayfairTriangle.isTriangle {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : IsTriangle u o w`
- `lemma IsPlayfairTriangle.isAffinePlane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : IsAffinePlane (flatHull ({u, o, w} : Set X))`
- `theorem IsPlayfairTriangle.isLong_three {X : Type u} [Liner X] (hAff : IsAffine X)`
  `{u o w : X} (h : IsPlayfairTriangle u o w) : IsLong X 3` (Rem 28.4.2)
- `lemma isPlayfairTriangle_of_isPlayfair {X : Type u} [Liner X] (hPf : IsPlayfair X)`
  `{u o w : X} (ht : IsTriangle u o w) : IsPlayfairTriangle u o w`
- `theorem isPlayfairTriangle_of_isLong_four_isAffine {X : Type u} [Liner X]`
  `(h4 : IsLong X 4) (hAff : IsAffine X) {u o w : X} (ht : IsTriangle u o w) :`
  `IsPlayfairTriangle u o w` (Prop 28.4.3)
- `def IsPlayfairTriangle.toAffineBase {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : AffineBase (flatHull ({u, o, w} : Set X))`
- `noncomputable def IsPlayfairTriangle.toTernar {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) := h.toAffineBase.toTernar h.isAffinePlane` (Def 28.4.5)
- `noncomputable def affineLineOrder (X : Type u) [Liner X] (hAff : IsAffine X) : Cardinal.{u}`
  (`Classical.choose (isKBalanced_two_of_isAffine hAff)`)
- `lemma isKBalancedWith_two_affineLineOrder {X : Type u} [Liner X] (hAff : IsAffine X) :`
  `IsKBalancedWith X 2 (affineLineOrder X hAff)`
- `lemma IsPlayfairTriangle.mk_diag_eq_affineLineOrder {X : Type u} [Liner X]`
  `(hAff : IsAffine X) {u o w : X} (h : IsPlayfairTriangle u o w) :`
  `#(h.toAffineBase.diag h.isAffinePlane) = affineLineOrder X hAff`
- `noncomputable def triangleChar {X : Type u} [Liner X] (hAff : IsAffine X)`
  `(u o w : X) (_ht : IsTriangle u o w) : Cardinal.{u} :=`
  `if h : IsPlayfairTriangle u o w then h.toTernar.char else affineLineOrder X hAff` (Def 28.4.6)
- `lemma triangleChar_of_isPlayfairTriangle {X : Type u} [Liner X] (hAff : IsAffine X)`
  `{u o w : X} (h : IsPlayfairTriangle u o w) :`
  `triangleChar hAff u o w h.isTriangle = h.toTernar.char`
- `def IsMinimalTriangle {X : Type u} [Liner X] (_hAff : IsAffine X)`
  `(u o w : X) (_ht : IsTriangle u o w) : Prop :=`
  `∀ h : IsPlayfairTriangle u o w, h.toTernar.IsMinimal` (Def 28.4.6)
- `theorem isMinimalTriangle_iff_triangleChar_eq_order {X : Type u} [Liner X] [Finite X]`
  `(hAff : IsAffine X) {u o w : X} (ht : IsTriangle u o w) :`
  `IsMinimalTriangle hAff u o w ht ↔ triangleChar hAff u o w ht = affineLineOrder X hAff`
  (Rem 28.4.7)
- `def IsBooleanTriangle {X : Type u} [Liner X] (u o w : X) : Prop :=`
  `∃ e : X, IsBooleanParallelogram u o w e` (Def 28.4.8)
- `theorem isBooleanTriangle_iff_triangleChar_eq_two {X : Type u} [Liner X]`
  `(hPf : IsPlayfair X) {u o w : X} (ht : IsTriangle u o w) :`
  `IsBooleanTriangle u o w ↔ triangleChar (isAffine_of_isKParallel_one`
    `(isPlayfair_iff_isKParallel_one.mp hPf)) u o w ht = 2` (Prop 28.4.9)
- `noncomputable def IsPlayfairTriangle.minSubplane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : Set X :=`
  `{x | ∃ hx : x ∈ flatHull ({u, o, w} : Set X),`
    `(h.toAffineBase.coordX h.isAffinePlane ⟨x, hx⟩) ∈ h.toTernar.minSubternar ∧`
    `(h.toAffineBase.coordY h.isAffinePlane ⟨x, hx⟩) ∈ h.toTernar.minSubternar}` (Thm 28.4.10)
- `lemma IsPlayfairTriangle.u_mem_minSubplane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : u ∈ h.minSubplane`
- `lemma IsPlayfairTriangle.o_mem_minSubplane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : o ∈ h.minSubplane`
- `lemma IsPlayfairTriangle.w_mem_minSubplane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : w ∈ h.minSubplane`
- `lemma IsPlayfairTriangle.diunit_mem_minSubplane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : (h.toAffineBase.diunit h.isAffinePlane).1 ∈ h.minSubplane`
- `noncomputable def IsPlayfairTriangle.minSubplaneEquiv {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) :`
  `LinerEquiv h.minSubplane (TernarPlane h.toTernar.isSubternar_minSubternar.toTernar)`
- `theorem IsPlayfairTriangle.minSubplane_isAffinePlane {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) (hgt2 : (2 : Cardinal.{u}) < h.toTernar.char) :`
  `IsAffinePlane h.minSubplane` (Thm 28.4.10)
- `theorem IsPlayfairTriangle.minSubplane_isClosed {X : Type u} [Liner X] {u o w : X}`
  `(h : IsPlayfairTriangle u o w) : IsClosed h.minSubplane`
- `theorem IsPlayfairTriangle.minSubplane_subset_of_isPlayfair_isClosed {X : Type u} [Liner X]`
  `{u o w : X} (h : IsPlayfairTriangle u o w) {Q : Set X} (hQ : IsPlayfair Q)`
  `(hQ_closed : IsClosed Q) (huQ : u ∈ Q) (hoQ : o ∈ Q) (hwQ : w ∈ Q) :`
  `h.minSubplane ⊆ Q` (Thm 28.4.10, corrected with `IsClosed Q`)

---

## 11. `LeanGeom.Liner.Ternar.CharRange` (§28.5)

- `def charRange {X : Type u} [Liner X] (hAff : IsAffine X) : Set Cardinal.{u} :=`
  `{p | ∃ u o w : X, ∃ ht : IsTriangle u o w, triangleChar hAff u o w ht = p}` (Def 28.5.1)
- `noncomputable def charLevel {X : Type u} [Liner X] (hAff : IsAffine X)`
  `(p : Cardinal.{u}) : Cardinal.{u} :=`
  `#{t : X × X × X | ∃ ht : IsTriangle t.1 t.2.1 t.2.2,`
    `triangleChar hAff t.1 t.2.1 t.2.2 ht = p}` (Def 28.5.1)
- `lemma two_le_ternar_char {R : Type u} (M : Ternar R) : (2 : Cardinal.{u}) ≤ M.char`
- `theorem mem_charRange_spec {X : Type u} [Liner X] (hAff : IsAffine X)`
  `{p : Cardinal.{u}} (hp : p ∈ charRange hAff) :`
  `p = affineLineOrder X hAff ∨ p ^ 2 = affineLineOrder X hAff ∨`
  `((6 : Cardinal.{u}) ≤ p ^ 2 + p ∧ p ^ 2 + p ≤ affineLineOrder X hAff)` (Cor 28.5.2)
- `theorem exists_booleanParallelogram_iff_two_mem_charRange {X : Type u} [Liner X]`
  `(hPf : IsPlayfair X) :`
  `(∃ a b c d : X, IsBooleanParallelogram a b c d) ↔`
  `(2 : Cardinal.{u}) ∈`
    `charRange (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf))` (Cor 28.5.5)
- `theorem isBoolean_iff_charRange_eq_singleton_two {X : Type u} [Liner X]`
  `(hPf : IsPlayfair X) (htri : ∃ u o w : X, IsTriangle u o w) :`
  `IsBoolean X ↔`
  `charRange (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)) = {2}`
  (Cor 28.5.6)
- `def IsUnicharacteristic {X : Type u} [Liner X] (hAff : IsAffine X) : Prop :=`
  `∃ p : Cardinal.{u}, charRange hAff = {p}` (Def 28.5.8)
- `theorem IsPlayfairTriangle.minSubplane_eq_of_rank_inter_gt_two {X : Type u} [Liner X]`
  `(hPf : IsPlayfair X) {p : ℕ}`
  `(huni : charRange (isAffine_of_isKParallel_one`
    `(isPlayfair_iff_isKParallel_one.mp hPf)) = {(p : Cardinal.{u})})`
  `{a b c u o w : X} (h₁ : IsPlayfairTriangle a b c) (h₂ : IsPlayfairTriangle u o w)`
  `(hrk : (2 : Cardinal.{u}) < rank (h₁.minSubplane ∩ h₂.minSubplane)) :`
  `h₁.minSubplane = h₂.minSubplane` (Claim 28.5.10)
- `theorem IsUnicharacteristic.char_dvd_order_and_sub_one_dvd {X : Type u} [Liner X]`
  `(hAff : IsAffine X) {n p : ℕ} (hord : affineLineOrder X hAff = (n : Cardinal.{u}))`
  `(huni : charRange hAff = {(p : Cardinal.{u})}) : p ∣ n ∧ (p - 1) ∣ (n - 1)` (Prop 28.5.9)
- `def IsMinimalAffineLiner {X : Type u} [Liner X] (hAff : IsAffine X) : Prop :=`
  `∃ u o w : X, ∃ ht : IsTriangle u o w, IsMinimalTriangle hAff u o w ht` (Def 28.5.13)
- `theorem isMinimalAffineLiner_iff_order_mem_charRange {X : Type u} [Liner X] [Finite X]`
  `(hAff : IsAffine X) :`
  `IsMinimalAffineLiner hAff ↔ affineLineOrder X hAff ∈ charRange hAff` (Rem 28.5.14)
- `def IsPrimeAffineLiner {X : Type u} [Liner X] (hAff : IsAffine X) : Prop :=`
  `∃ q : ℕ, Nat.Prime q ∧ affineLineOrder X hAff = (q : Cardinal.{u})` (§28.5)
- `theorem IsUnicharacteristic.isMinimal_of_isPrime {X : Type u} [Liner X]`
  `(hPf : IsPlayfair X)`
  `(huni : IsUnicharacteristic`
    `(isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)))`
  `(hprime : IsPrimeAffineLiner`
    `(isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf))) :`
  `let hAff := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)`
  `IsMinimalAffineLiner hAff ∧`
    `∀ u o w : X, ∀ ht : IsTriangle u o w, IsMinimalTriangle hAff u o w ht` (Cor 28.5.16)
-/
