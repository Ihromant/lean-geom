import LeanGeom.Liner.ParallelProjections.AffineSpace
import LeanGeom.Liner.ParallelProjections.ParallelProj
import LeanGeom.Liner.ParallelProjections.LineProj
import LeanGeom.Liner.ParallelProjections.Thalesian
import LeanGeom.Liner.ParallelProjections.Translations
import LeanGeom.Liner.ParallelProjections.DirTranslation
import LeanGeom.Liner.ParallelProjections.LineTraGroup

/-!
# Parallel Projections in Affine Spaces (Chapter 13)

Topic barrel re-exporting all Chapter 13 submodules. All declarations live in `namespace Liner`.

## §13.1 Affine Spaces and Direction Projections (`AffineSpace.lean`)

* `def IsAffineSpace (X : Type u) [Liner X] : Prop :=` (Def 13.1.1)
  `IsLong X 3 ∧ IsAffine X ∧ IsRegular X ∧ (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)`
* `lemma IsAffineSpace.isLong_three {X : Type u} [Liner X] (h : IsAffineSpace X) : IsLong X 3`
* `lemma IsAffineSpace.isAffine {X : Type u} [Liner X] (h : IsAffineSpace X) : IsAffine X`
* `lemma IsAffineSpace.isRegular {X : Type u} [Liner X] (h : IsAffineSpace X) : IsRegular X`
* `lemma IsAffineSpace.three_le_rank {X : Type u} [Liner X] (h : IsAffineSpace X) :`
  `(3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)`
* `lemma IsAffineSpace.isProaffine {X : Type u} [Liner X] (h : IsAffineSpace X) : IsProaffine X`
* `lemma IsAffineSpace.isRanked {X : Type u} [Liner X] (h : IsAffineSpace X) : IsRanked X`
* `lemma IsAffineSpace.isKRanked_three {X : Type u} [Liner X] (h : IsAffineSpace X) :`
  `IsKRanked X 3`
* `lemma IsAffineSpace.isPlayfair {X : Type u} [Liner X] (h : IsAffineSpace X) : IsPlayfair X`
* `lemma IsAffineSpace.isSpreadingLine {X : Type u} [Liner X] (h : IsAffineSpace X)`
  `{L : Set X} (hL : IsLine L) : IsSpreadingLine L`
* `theorem exists_affineSpace_iff {Y : Type u} (R : Y → Y → Y → Prop) :` (Thm 13.1.2)
  `(∃ inst : Liner Y, inst.L = R ∧ @IsAffineSpace Y inst) ↔`
  `(∀ x y : Y, R x y x → x = y) ∧ (∀ x y : Y, R x x y ∧ R x y y) ∧`
  `(∀ a b x y : Y, R a x b → R a y b → x ≠ y → R x a y ∧ R x b y) ∧`
  `(∀ o a b u v x y z : Y, R o v u → R a x v → R b y u → R x z y →`
  `  ∃ s t c w : Y, R a s o ∧ R b t o ∧ R s c t ∧ R o w u ∧ R c z w) ∧`
  `(∀ o x y p : Y, R x p y → ¬ R o p x →`
  `  ∃ u : Y, R o u y ∧ ∀ v : Y, R o v y → (u ≠ v ↔ ∃ a : Y, R v a p ∧ R o a x)) ∧`
  `(∃ x y u v : Y, x ≠ u ∧ u ≠ y ∧ R x u y ∧ ¬ R x v y)`
* `theorem isAffineSpace_of_isLong_four {X : Type u} [Liner X] (h4 : IsLong X 4)` (Rem 13.1.3)
  `(hAff : IsAffine X) (hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : IsAffineSpace X`
* `theorem exists_parallel_line_disjoint_union {X : Type u} [Liner X]` (Prop 13.1.4)
  `(hAffSp : IsAffineSpace X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L')`
  `(hpar : IsParallel L L') :`
  `∃ L'' : Set X, IsLine L'' ∧ IsParallel L'' L ∧ L'' ∩ (L ∪ L') = ∅`
* `noncomputable def dirLine {X : Type u} [Liner X] (x : X) (d : Boundary X) : Set X :=`
  `Classical.choose (d.existsUnique_line x)`
* `lemma dirLine_mem {X : Type u} [Liner X] (x : X) (d : Boundary X) : dirLine x d ∈ d.1`
* `lemma mem_dirLine {X : Type u} [Liner X] (x : X) (d : Boundary X) : x ∈ dirLine x d`
* `lemma dirLine_isLine {X : Type u} [Liner X] (x : X) (d : Boundary X) : IsLine (dirLine x d)`
* `lemma dirLine_eq_of_mem {X : Type u} [Liner X] {x : X} {d : Boundary X} {L : Set X}`
  `(hLd : L ∈ d.1) (hxL : x ∈ L) : dirLine x d = L`
* `lemma dirLine_eq_iff {X : Type u} [Liner X] {x y : X} {d : Boundary X} :`
  `dirLine x d = dirLine y d ↔ y ∈ dirLine x d`
* `lemma dirLine_isParallel {X : Type u} [Liner X] (x y : X) (d : Boundary X) :`
  `IsParallel (dirLine x d) (dirLine y d)`
* `def IsDirSubparallel {X : Type u} [Liner X] (d : Boundary X) (A : Set X) : Prop :=`
  `∀ L ∈ d.1, IsSubparallel L A`
* `lemma isDirSubparallel_iff_exists_isSubparallel {X : Type u} [Liner X]`
  `(hPA : IsProaffine X) (hReg : IsRegular X) {d : Boundary X} {A : Set X} (hA : IsFlat A) :`
  `IsDirSubparallel d A ↔ ∃ L ∈ d.1, IsSubparallel L A`
* `lemma isDirSubparallel_iff_exists_subset {X : Type u} [Liner X]`
  `(hPA : IsProaffine X) (hReg : IsRegular X) {d : Boundary X} {A : Set X}`
  `(hA : IsFlat A) (hAne : A.Nonempty) : IsDirSubparallel d A ↔ ∃ L ∈ d.1, L ⊆ A`
* `def dirProjRel {X : Type u} [Liner X] (A B : Set X) (d : Boundary X) : Set (X × X) :=`
  `{p : X × X | p.1 ∈ A ∧ p.2 ∈ B ∧ dirLine p.1 d = dirLine p.2 d}`
* `lemma relInv_dirProjRel {X : Type u} [Liner X] (A B : Set X) (d : Boundary X) :`
  `relInv (dirProjRel A B d) = dirProjRel B A d`
* `lemma claim_13_1_6 {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) {d : Boundary X}`
  `{a b x y z : X} (hax : dirLine a d = dirLine x d) (hby : dirLine b d = dirLine y d)`
  `(hz : z ∈ line x y) : (dirLine z d ∩ line a b).Nonempty` (Claim 13.1.6)
* `theorem dirProjRel_isFlatRel {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Prop 13.1.5(0))
  `{A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (d : Boundary X) : IsFlatRel (dirProjRel A B d)`
* `theorem dirProjRel_isPartialFun {X : Type u} [Liner X]` (Prop 13.1.5(1))
  `(hAffSp : IsAffineSpace X) {A B : Set X} (hB : IsFlat B) {d : Boundary X}`
  `(hnot : ¬ IsDirSubparallel d B) : IsPartialFun (dirProjRel A B d)`
* `theorem not_isDirSubparallel_of_dirProjRel_isPartialFun {X : Type u} [Liner X]` (Prop 13.1.5(2))
  `{A B : Set X} (hB : IsFlat B) {d : Boundary X} (hne : (dirProjRel A B d).Nonempty)`
  `(hfun : IsPartialFun (dirProjRel A B d)) : ¬ IsDirSubparallel d B`
* `theorem dirProjRel_inv_isPartialFun {X : Type u} [Liner X]` (Prop 13.1.5(3))
  `(hAffSp : IsAffineSpace X) {A B : Set X} (hA : IsFlat A) {d : Boundary X}`
  `(hnot : ¬ IsDirSubparallel d A) : IsPartialFun (relInv (dirProjRel A B d))`
* `theorem not_isDirSubparallel_of_dirProjRel_inv_isPartialFun {X : Type u} [Liner X]`
  `{A B : Set X} (hA : IsFlat A) {d : Boundary X} (hne : (relInv (dirProjRel A B d)).Nonempty)`
  `(hfun : IsPartialFun (relInv (dirProjRel A B d))) : ¬ IsDirSubparallel d A` (Prop 13.1.5(4))
* `theorem dirProjRel_disjoint_props {X : Type u} [Liner X]` (Prop 13.1.5(5))
  `(hAffSp : IsAffineSpace X) {A B : Set X} (hA : IsFlat A) (hB : IsFlat B)`
  `(hdisj : A ∩ B = ∅) (d : Boundary X) :`
  `IsPartialInj (dirProjRel A B d) ∧ IsFlat (Prod.fst '' dirProjRel A B d) ∧`
  `IsFlat (Prod.snd '' dirProjRel A B d) ∧`
  `(Prod.fst '' dirProjRel A B d) ∩ (Prod.snd '' dirProjRel A B d) = ∅ ∧`
  `IsParallel (Prod.fst '' dirProjRel A B d) (Prod.snd '' dirProjRel A B d)`

## §13.2 Parallel Projections, Shifts, and Translations (`ParallelProj.lean`)

* `def idRel {X : Type u} (A : Set X) : Set (X × X) := {p : X × X | p.1 ∈ A ∧ p.2 = p.1}`
* `def IsParallelProjIn {X : Type u} [Liner X] (F : Set (X × X)) (d : Boundary X) : Prop :=`
  `IsPartialFun F ∧ F = dirProjRel (Prod.fst '' F) (Prod.snd '' F) d` (Def 13.2.1(1))
* `def IsParallelProj {X : Type u} [Liner X] (F : Set (X × X)) : Prop :=` (Def 13.2.1(2))
  `∃ d : Boundary X, IsParallelProjIn F d`
* `def IsLineProj {X : Type u} [Liner X] (F : Set (X × X)) : Prop :=` (Def 13.2.1(3), 13.3.1)
  `IsParallelProj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F)`
* `lemma IsParallelProjIn.isPartialFun {X : Type u} [Liner X] {F : Set (X × X)} {d : Boundary X}`
  `(h : IsParallelProjIn F d) : IsPartialFun F`
* `lemma IsParallelProj.isPartialFun {X : Type u} [Liner X] {F : Set (X × X)}`
  `(h : IsParallelProj F) : IsPartialFun F`
* `theorem dirProjRel_isParallelProjIn {X : Type u} [Liner X]` (Ex 13.2.2)
  `(hAffSp : IsAffineSpace X) {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) {d : Boundary X}`
  `(hnot : ¬ IsDirSubparallel d B) :`
  `IsFlatRel (dirProjRel A B d) ∧ IsParallelProjIn (dirProjRel A B d) d`
* `theorem idRel_isParallelProj {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Ex 13.2.3)
  `{A : Set X} (hA : IsFlat A) (hne : A ≠ Set.univ) : IsParallelProj (idRel A)`
* `theorem isParallelProjIn_iff_exists_line {X : Type u} [Liner X]` (Prop 13.2.4)
  `(hAffSp : IsAffineSpace X) {F : Set (X × X)} (hfun : IsPartialFun F) (d : Boundary X) :`
  `IsParallelProjIn F d ↔ ∃ L ∈ d.1, F = {p : X × X | p.1 ∈ Prod.fst '' F ∧`
  `  p.2 ∈ Prod.snd '' F ∧ IsSubparallel (line p.1 p.2) L}`
* `theorem IsParallelProjIn.self_mem_of_mem_inter {X : Type u} [Liner X]` (Prop 13.2.5(1))
  `{F : Set (X × X)} {d : Boundary X} (hF : IsParallelProjIn F d) {x : X}`
  `(hx_dom : x ∈ Prod.fst '' F) (hx_rng : x ∈ Prod.snd '' F) : (x, x) ∈ F`
* `theorem IsParallelProjIn.eq_idRel_of_dom_eq_rng {X : Type u} [Liner X]` (Prop 13.2.5(2))
  `{F : Set (X × X)} {d : Boundary X} (hF : IsParallelProjIn F d)`
  `(heq : Prod.fst '' F = Prod.snd '' F) : F = idRel (Prod.fst '' F)`
* `theorem IsParallelProjIn.isFlatRel_iff {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{F : Set (X × X)} {d : Boundary X} (hF : IsParallelProjIn F d) :` (Prop 13.2.5(3))
  `IsFlatRel F ↔ IsFlat (Prod.fst '' F) ∧ IsFlat (Prod.snd '' F)`
* `theorem IsParallelProjIn.disjoint_flats_props {X : Type u} [Liner X]` (Prop 13.2.5(4))
  `(hAffSp : IsAffineSpace X) {F : Set (X × X)} {d : Boundary X} (hF : IsParallelProjIn F d)`
  `(hdom : IsFlat (Prod.fst '' F)) (hrng : IsFlat (Prod.snd '' F))`
  `(hdisj : (Prod.fst '' F) ∩ (Prod.snd '' F) = ∅) :`
  `IsPartialInj F ∧ IsParallel (Prod.fst '' F) (Prod.snd '' F)`
* `theorem IsParallelProjIn.isPartialInj_of_isLine {X : Type u} [Liner X]` (Prop 13.2.5(5))
  `(hAffSp : IsAffineSpace X) {F : Set (X × X)} {d : Boundary X} (hF : IsParallelProjIn F d)`
  `(hdom : IsLine (Prod.fst '' F)) (hrng : IsLine (Prod.snd '' F)) : IsPartialInj F`
* `def IsParallelShift {X : Type u} [Liner X] (P : Set (X × X)) : Prop :=` (Def 13.2.6(1))
  `IsParallelProj P ∧ IsFlat (Prod.fst '' P) ∧ IsFlat (Prod.snd '' P) ∧`
  `IsParallel (Prod.fst '' P) (Prod.snd '' P)`
* `inductive IsParallelTranslation {X : Type u} [Liner X] : Set (X × X) → Prop` (Def 13.2.6(2))
  `| of_shift {P : Set (X × X)} (hP : IsParallelShift P) : IsParallelTranslation P`
  `| comp {T₁ T₂ : Set (X × X)} (h₁ : IsParallelTranslation T₁) (h₂ : IsParallelTranslation T₂) :`
  `    IsParallelTranslation (relComp T₁ T₂)`
* `lemma IsParallelShift.isFlatRel {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsParallelShift P) : IsFlatRel P`
* `lemma IsParallelShift.isPartialInj {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsParallelShift P) : IsPartialInj P`
* `lemma isFlatRel_relComp {X : Type u} [Liner X] {F G : Set (X × X)}`
  `(hF : IsFlatRel F) (hG : IsFlatRel G) : IsFlatRel (relComp F G)`
* `lemma isPartialInj_relComp {X : Type u} {F G : Set (X × X)}`
  `(hF : IsPartialInj F) (hG : IsPartialInj G) : IsPartialInj (relComp F G)`
* `lemma IsParallelTranslation.isFlatRel {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{T : Set (X × X)} (hT : IsParallelTranslation T) : IsFlatRel T`
* `lemma IsParallelTranslation.isPartialInj {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{T : Set (X × X)} (hT : IsParallelTranslation T) : IsPartialInj T`
* `lemma IsParallelShift.isParallel_relImage {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsParallelShift P) {A : Set X} (hA : IsFlat A) :`
  `IsParallel (A ∩ Prod.fst '' P) (relImage P A)`
* `lemma IsParallelTranslation.isParallel_relImage {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) {T : Set (X × X)} (hT : IsParallelTranslation T)`
  `{A : Set X} (hA : IsFlat A) : IsParallel (A ∩ Prod.fst '' T) (relImage T A)`
* `theorem IsParallelTranslation.isParallel_dom_rng {X : Type u} [Liner X]` (Prop 13.2.7)
  `(hAffSp : IsAffineSpace X) {T : Set (X × X)} (hT : IsParallelTranslation T) :`
  `IsParallel (Prod.fst '' T) (Prod.snd '' T)`
* `def relConj {X Y : Type u} [Liner X] [Liner Y] (e : LinerEquiv X Y) (R : Set (X × X)) :`
  `Set (Y × Y) := {q : Y × Y | (e.symm q.1, e.symm q.2) ∈ R}`
* `lemma LinerEquiv.isSpreadingLine_image {X Y : Type u} [Liner X] [Liner Y]`
  `(e : LinerEquiv X Y) {L : Set X} (hL : IsSpreadingLine L) : IsSpreadingLine (e '' L)`
* `def LinerEquiv.mapBoundary {X Y : Type u} [Liner X] [Liner Y]`
  `(e : LinerEquiv X Y) (d : Boundary X) : Boundary Y :=`
  `⟨(fun L => e '' L) '' d.1, ...⟩`
* `lemma LinerEquiv.dirLine_mapBoundary {X Y : Type u} [Liner X] [Liner Y]`
  `(e : LinerEquiv X Y) (x : X) (d : Boundary X) : dirLine (e x) (e.mapBoundary d) =`
  `e '' dirLine x d`
* `lemma relConj_fst_image {X Y : Type u} [Liner X] [Liner Y] (e : LinerEquiv X Y)`
  `(R : Set (X × X)) : Prod.fst '' relConj e R = e '' (Prod.fst '' R)`
* `lemma relConj_snd_image {X Y : Type u} [Liner X] [Liner Y] (e : LinerEquiv X Y)`
  `(R : Set (X × X)) : Prod.snd '' relConj e R = e '' (Prod.snd '' R)`
* `theorem LinerEquiv.isParallelProj_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.2.8)
  `(e : LinerEquiv X Y) {P : Set (X × X)} (hP : IsParallelProj P) : IsParallelProj (relConj e P)`
* `theorem LinerEquiv.isFlatRel_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.2.8)
  `(e : LinerEquiv X Y) {P : Set (X × X)} (hflat : IsFlatRel P) : IsFlatRel (relConj e P)`

## §13.3 Line Projections, Shifts, and Shears (`LineProj.lean`)

* `lemma relInv_fst_image {X : Type u} (R : Set (X × X)) : Prod.fst '' relInv R = Prod.snd '' R`
* `lemma relInv_snd_image {X : Type u} (R : Set (X × X)) : Prod.snd '' relInv R = Prod.fst '' R`
* `lemma relInv_relComp {X : Type u} (F G : Set (X × X)) :`
  `relInv (relComp F G) = relComp (relInv G) (relInv F)`
* `lemma relInv_idRel {X : Type u} (A : Set X) : relInv (idRel A) = idRel A`
* `lemma IsParallelProjIn.relInv {X : Type u} [Liner X] {P : Set (X × X)} {d : Boundary X}`
  `(hP : IsParallelProjIn P d) (hInj : IsPartialInj P) : IsParallelProjIn (relInv P) d`
* `lemma IsLineProj.isPartialInj {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsLineProj P) : IsPartialInj P`
* `lemma IsLineProj.relInv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsLineProj P) : IsLineProj (relInv P)`
* `inductive InLineAffMonoid {X : Type u} [Liner X] : Set (X × X) → Prop` (Def 13.3.3)
  `| id : InLineAffMonoid (idRel Set.univ)`
  `| of_lineProj {P : Set (X × X)} (hP : IsLineProj P) : InLineAffMonoid P`
  `| comp {F G : Set (X × X)} (hF : InLineAffMonoid F) (hG : InLineAffMonoid G) :`
  `    InLineAffMonoid (relComp F G)`
* `def IsLineAffinity {X : Type u} [Liner X] (F : Set (X × X)) : Prop :=` (Def 13.3.3)
  `IsPartialInj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F) ∧ InLineAffMonoid F`
* `theorem InLineAffMonoid.relInv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Ex 13.3.5)
  `{F : Set (X × X)} (hF : InLineAffMonoid F) : InLineAffMonoid (relInv F)`
* `theorem IsLineProj.concurrent_or_isParallel {X : Type u} [Liner X]` (Prop 13.3.6)
  `(hAffSp : IsAffineSpace X) {P : Set (X × X)} (hP : IsLineProj P) :`
  `Concurrent (Prod.fst '' P) (Prod.snd '' P) ∨ IsParallel (Prod.fst '' P) (Prod.snd '' P)`
* `def IsLineShift {X : Type u} [Liner X] (P : Set (X × X)) : Prop :=` (Def 13.3.7(1))
  `IsLineProj P ∧ IsParallel (Prod.fst '' P) (Prod.snd '' P)`
* `def IsLineShear {X : Type u} [Liner X] (P : Set (X × X)) : Prop :=` (Def 13.3.7(2))
  `IsLineProj P ∧ ∃! o : X, o ∈ (Prod.fst '' P) ∩ (Prod.snd '' P)`
* `lemma IsLineShift.isParallelShift {X : Type u} [Liner X] {P : Set (X × X)}`
  `(hP : IsLineShift P) : IsParallelShift P`
* `lemma IsLineShift.relInv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsLineShift P) : IsLineShift (relInv P)`
* `lemma IsLineShear.relInv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{P : Set (X × X)} (hP : IsLineShear P) : IsLineShear (relInv P)`
* `lemma IsLineProj.isLineShift_or_isLineShear {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) {P : Set (X × X)} (hP : IsLineProj P) :`
  `IsLineShift P ∨ IsLineShear P`
* `inductive InLineTraMonoid {X : Type u} [Liner X] : Set (X × X) → Prop` (Def 13.3.9)
  `| id : InLineTraMonoid (idRel Set.univ)`
  `| of_lineShift {P : Set (X × X)} (hP : IsLineShift P) : InLineTraMonoid P`
  `| comp {F G : Set (X × X)} (hF : InLineTraMonoid F) (hG : InLineTraMonoid G) :`
  `    InLineTraMonoid (relComp F G)`
* `def IsLineTranslation {X : Type u} [Liner X] (F : Set (X × X)) : Prop :=` (Def 13.3.9)
  `IsPartialInj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F) ∧ InLineTraMonoid F`
* `lemma InLineTraMonoid.inLineAffMonoid {X : Type u} [Liner X] {F : Set (X × X)}`
  `(hF : InLineTraMonoid F) : InLineAffMonoid F`
* `theorem InLineTraMonoid.relInv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Ex 13.3.11)
  `{F : Set (X × X)} (hF : InLineTraMonoid F) : InLineTraMonoid (relInv F)`
* `lemma relConj_idRel {X Y : Type u} [Liner X] [Liner Y] (e : LinerEquiv X Y) (A : Set X) :`
  `relConj e (idRel A) = idRel (e '' A)`
* `lemma relConj_relComp {X Y : Type u} [Liner X] [Liner Y] (e : LinerEquiv X Y)`
  `(F G : Set (X × X)) : relConj e (relComp F G) = relComp (relConj e F) (relConj e G)`
* `theorem LinerEquiv.isLineProj_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.3.2)
  `(e : LinerEquiv X Y) {P : Set (X × X)} (hP : IsLineProj P) : IsLineProj (relConj e P)`
* `theorem LinerEquiv.inLineAffMonoid_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.3.4)
  `(e : LinerEquiv X Y) {F : Set (X × X)} (hF : InLineAffMonoid F) : InLineAffMonoid (relConj e F)`
* `theorem LinerEquiv.isLineShift_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.3.8(1))
  `(e : LinerEquiv X Y) {P : Set (X × X)} (hP : IsLineShift P) : IsLineShift (relConj e P)`
* `theorem LinerEquiv.isLineShear_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.3.8(2))
  `(e : LinerEquiv X Y) {P : Set (X × X)} (hP : IsLineShear P) : IsLineShear (relConj e P)`
* `theorem LinerEquiv.inLineTraMonoid_relConj {X Y : Type u} [Liner X] [Liner Y]` (Ex 13.3.10)
  `(e : LinerEquiv X Y) {F : Set (X × X)} (hF : InLineTraMonoid F) : InLineTraMonoid (relConj e F)`
* `theorem existsUnique_lineProj_of_paraconcurrent {X : Type u} [Liner X]` (Thm 13.3.12)
  `(hAffSp : IsAffineSpace X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L')`
  `(hpara : Concurrent L L' ∨ IsParallel L L') {a a' : X}`
  `(haL : a ∈ L) (haL' : a ∉ L') (ha'L' : a' ∈ L') (ha'L : a' ∉ L) :`
  `∃! P : Set (X × X), IsLineProj P ∧ Prod.fst '' P = L ∧ Prod.snd '' P = L' ∧ (a, a') ∈ P`
* `theorem existsUnique_lineShear_of_concurrent {X : Type u} [Liner X]` (Cor 13.3.13)
  `(hAffSp : IsAffineSpace X) {L L' : Set X} (hconc : Concurrent L L') {o a a' : X}`
  `(ho : o ∈ L ∩ L') (haL : a ∈ L) (haL' : a ∉ L') (ha'L' : a' ∈ L') (ha'L : a' ∉ L) :`
  `∃! R : Set (X × X), IsLineShear R ∧ Prod.fst '' R = L ∧ Prod.snd '' R = L' ∧`
  `  (o, o) ∈ R ∧ (a, a') ∈ R`
* `theorem existsUnique_lineShift_of_not_mem {X : Type u} [Liner X]` (Cor 13.3.14)
  `(hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) {x x' : X}`
  `(hxL : x ∈ L) (hx'L : x' ∉ L) :`
  `∃! S : Set (X × X), IsLineShift S ∧ Prod.fst '' S = L ∧ (x, x') ∈ S`
* `theorem exists_lineTranslation_two_shifts {X : Type u} [Liner X]` (Cor 13.3.15)
  `(hAffSp : IsAffineSpace X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L')`
  `(hpar : IsParallel L L') {x x' : X} (hxL : x ∈ L) (hx'L' : x' ∈ L') :`
  `∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧`
  `  IsLineTranslation (relComp S₂ S₁) ∧ Prod.fst '' (relComp S₂ S₁) = L ∧`
  `  Prod.snd '' (relComp S₂ S₁) = L' ∧ (x, x') ∈ relComp S₂ S₁`
* `theorem existsUnique_lineShift_eq_comp_shears {X : Type u} [Liner X]` (Prop 13.3.16)
  `(hAffSp : IsAffineSpace X) {S : Set (X × X)} (hS : IsLineShift S)`
  `(hne_dr : Prod.fst '' S ≠ Prod.snd '' S) {a a' b' : X} (haa' : (a, a') ∈ S)`
  `(hb' : b' ∈ Prod.snd '' S) (hb'ne : b' ≠ a') :`
  `∃! p : Set (X × X) × Set (X × X), IsLineShear p.1 ∧ IsLineShear p.2 ∧`
  `  Prod.fst '' p.1 = Prod.fst '' S ∧ Prod.snd '' p.1 = line a b' ∧`
  `  Prod.fst '' p.2 = line a b' ∧ Prod.snd '' p.2 = Prod.snd '' S ∧ S = relComp p.2 p.1`
* `theorem empty_eq_comp_lineProj {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) :`
  `(∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = ∅) ∧`
  `(∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = ∅) ∧`
  `(∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = ∅) ∧`
  `(∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = ∅)` (Thm 13.3.17)
* `theorem singleton_self_eq_comp_lineProj {X : Type u} [Liner X]` (Thm 13.3.17)
  `(hAffSp : IsAffineSpace X) (a : X) :`
  `(∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = {(a, a)}) ∧`
  `(∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = {(a, a)}) ∧`
  `(∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = {(a, a)}) ∧`
  `(∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = {(a, a)})`
* `theorem singleton_ne_eq_comp_lineProj {X : Type u} [Liner X]` (Thm 13.3.17)
  `(hAffSp : IsAffineSpace X) {a b : X} (hab : a ≠ b) :`
  `(∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = {(a, b)}) ∧`
  `(∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = {(a, b)}) ∧`
  `(∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = {(a, b)}) ∧`
  `(∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = {(a, b)})`
* `theorem subsingleton_eq_comp_lineProj {X : Type u} [Liner X]` (Thm 13.3.17)
  `(hAffSp : IsAffineSpace X) {F : Set (X × X)} (hsub : F.Subsingleton) :`
  `(∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = F) ∧`
  `(∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = F) ∧`
  `(∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = F) ∧`
  `(∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = F)`
* `theorem inLineTraMonoid_of_subsingleton {X : Type u} [Liner X]` (Cor 13.3.18)
  `(hAffSp : IsAffineSpace X) {F : Set (X × X)} (hsub : F.Subsingleton) : InLineTraMonoid F`
* `theorem exists_lineAffinity_two_points {X : Type u} [Liner X]` (Thm 13.3.19)
  `(hAffSp : IsAffineSpace X) {a b a' b' : X} (hab : a ≠ b) (ha'b' : a' ≠ b') :`
  `∃ P₁ P₂ : Set (X × X),`
  `  ((IsLineShear P₁ ∧ IsLineShear P₂) ∨ (IsLineShift P₁ ∧ IsLineShift P₂)) ∧`
  `  IsLineAffinity (relComp P₂ P₁) ∧ Prod.fst '' relComp P₂ P₁ = line a b ∧`
  `  Prod.snd '' relComp P₂ P₁ = line a' b' ∧ (a, a') ∈ relComp P₂ P₁ ∧ (b, b') ∈ relComp P₂ P₁`

## §13.4 Line Translations in Thalesian Affine Spaces (`Thalesian.lean`)

* `lemma relComp_assoc {X : Type u} (F G H : Set (X × X)) :`
  `relComp (relComp F G) H = relComp F (relComp G H)`
* `lemma relComp_idRel_univ_left {X : Type u} (F : Set (X × X)) : relComp (idRel Set.univ) F = F`
* `lemma relComp_idRel_univ_right {X : Type u} (F : Set (X × X)) : relComp F (idRel Set.univ) = F`
* `lemma relComp_idRel_left {X : Type u} {F : Set (X × X)} {A : Set X}`
  `(hsub : Prod.snd '' F ⊆ A) : relComp (idRel A) F = F`
* `lemma relComp_idRel_right {X : Type u} {F : Set (X × X)} {A : Set X}`
  `(hsub : Prod.fst '' F ⊆ A) : relComp F (idRel A) = F`
* `lemma relComp_relInv_self {X : Type u} {F : Set (X × X)} (hInj : IsPartialInj F) :`
  `relComp (relInv F) F = idRel (Prod.fst '' F)`
* `lemma relComp_dom_rng_of_eq {X : Type u} {F G : Set (X × X)}`
  `(hmid : Prod.snd '' G = Prod.fst '' F) :`
  `Prod.fst '' relComp F G = Prod.fst '' G ∧ Prod.snd '' relComp F G = Prod.snd '' F`
* `theorem isThalesian_iff_comp_lineShift {X : Type u} [Liner X]` (Thm 13.4.1)
  `(hAffSp : IsAffineSpace X) :`
  `IsThalesian X ↔ ∀ (F G : Set (X × X)), IsLineShift F → IsLineShift G →`
  `  Prod.snd '' F = Prod.fst '' G → Prod.fst '' F ≠ Prod.snd '' G → IsLineShift (relComp G F)`
* `lemma exists_lineShift_comp_eq {X : Type u} [Liner X]` (Lem 13.4.2)
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) {S S₁ : Set (X × X)}`
  `(hS : IsLineShift S) (hS₁ : IsLineShift S₁) (hdom : Prod.fst '' S₁ = Prod.fst '' S)`
  `(hrng_ne : Prod.snd '' S₁ ≠ Prod.snd '' S) :`
  `∃ S₂ : Set (X × X), IsLineShift S₂ ∧ Prod.fst '' S₂ = Prod.snd '' S₁ ∧`
  `  Prod.snd '' S₂ = Prod.snd '' S ∧ S = relComp S₂ S₁`
* `lemma comp_three_lineShifts_eq_comp_two {X : Type u} [Liner X]` (Lem 13.4.3)
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) {P₁ P₂ P₃ : Set (X × X)}`
  `(hP₁ : IsLineShift P₁) (hP₂ : IsLineShift P₂) (hP₃ : IsLineShift P₃) :`
  `∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧`
  `  relComp P₃ (relComp P₂ P₁) = relComp S₂ S₁`
* `lemma inLineTraMonoid_eq_id_or_comp_two {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) {F : Set (X × X)} (hF : InLineTraMonoid F) :`
  `F = idRel Set.univ ∨ ∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ F = relComp S₂ S₁`
* `theorem IsLineTranslation.eq_comp_two_lineShifts {X : Type u} [Liner X]` (Cor 13.4.4)
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) {T : Set (X × X)} (hT : IsLineTranslation T) :`
  `∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ T = relComp S₂ S₁`
* `theorem isThalesian_iff_existsUnique_lineTranslation {X : Type u} [Liner X]` (Thm 13.4.5)
  `(hAffSp : IsAffineSpace X) :`
  `IsThalesian X ↔ ∀ (L : Set X), IsLine L → ∀ x ∈ L, ∀ x' : X,`
  `  ∃! T : Set (X × X), IsLineTranslation T ∧ Prod.fst '' T = L ∧ (x, x') ∈ T`

## §13.5 Translations versus Line Translations (`Translations.lean`)

* `def equivRestrict {X : Type u} [Liner X] (T : LinerEquiv X X) (A : Set X) : Set (X × X) :=`
  `{p : X × X | p.1 ∈ A ∧ p.2 = T p.1}`
* `lemma equivRestrict_fst_image {X : Type u} [Liner X] (T : LinerEquiv X X) (A : Set X) :`
  `Prod.fst '' equivRestrict T A = A`
* `lemma equivRestrict_snd_image {X : Type u} [Liner X] (T : LinerEquiv X X) (A : Set X) :`
  `Prod.snd '' equivRestrict T A = T '' A`
* `lemma equivRestrict_isPartialInj {X : Type u} [Liner X] (T : LinerEquiv X X) (A : Set X) :`
  `IsPartialInj (equivRestrict T A)`
* `lemma equivRestrict_one {X : Type u} [Liner X] (A : Set X) :`
  `equivRestrict (1 : LinerEquiv X X) A = idRel A`
* `lemma equivRestrict_mul {X : Type u} [Liner X] (T₁ T₂ : LinerEquiv X X) (A : Set X) :`
  `equivRestrict (T₁ * T₂) A = relComp (equivRestrict T₁ (T₂ '' A)) (equivRestrict T₂ A)`
* `lemma idRel_isLineShift {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{L : Set X} (hL : IsLine L) : IsLineShift (idRel L)`
* `theorem IsTranslation.equivRestrict_isLineShift {X : Type u} [Liner X]` (Prop 13.5.1)
  `(hAffSp : IsAffineSpace X) {T : LinerEquiv X X} (hT : IsTranslation T)`
  `{L : Set X} (hL : IsLine L) (hne : T '' L ≠ L) : IsLineShift (equivRestrict T L)`
* `theorem IsTranslation.equivRestrict_isLineTranslation {X : Type u} [Liner X]` (Prop 13.5.2)
  `(hAffSp : IsAffineSpace X) {o : X}`
  `(hrk : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2)`
  `{T : LinerEquiv X X} (hT : IsTranslation T) {L : Set X} (hL : IsLine L) :`
  `IsLineTranslation (equivRestrict T L)`
* `lemma IsTranslation.image_eq_of_isParallel {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{T : LinerEquiv X X} (hT : IsTranslation T) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)`
  `(hTL : T '' L = L) (hpar : IsParallel Λ L) : T '' Λ = Λ`
* `lemma IsLineShift.comm_translation {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`(Lem 13.5.4)
  `{S : Set (X × X)} (hS : IsLineShift S) {T : LinerEquiv X X} (hT : IsTranslation T)`
  `(hTL : T '' (Prod.fst '' S) = Prod.fst '' S) : relComp (funGraph T) S = relComp S (funGraph T)`
* `theorem IsLineTranslation.comm_translation {X : Type u} [Liner X]` (Thm 13.5.5)
  `(hAffSp : IsAffineSpace X) {S : Set (X × X)} (hS : IsLineTranslation S)`
  `{T : LinerEquiv X X} (hT : IsTranslation T) (hTL : T '' (Prod.fst '' S) = Prod.fst '' S) :`
  `relComp (funGraph T) S = relComp S (funGraph T)`
* `theorem gleason_tfae {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Thm 13.5.6)
  `{L : Set X} (hL : IsLine L) {P : Set (X × X)} (hPinj : IsPartialInj P)`
  `(hPdom : Prod.fst '' P = L) (hPrng : Prod.snd '' P = L) : List.TFAE`
  1. `∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T L = P`
  2. `∀ S : Set (X × X), IsLineTranslation S → Prod.fst '' S = L → Prod.snd '' S = L →`
     `relComp S P = relComp P S`
  3. `∀ (Λ : Set X), IsLine Λ → ∀ (A B : Set (X × X)), IsLineShift A → IsLineShift B →`
     `Prod.fst '' A = L → Prod.snd '' A = Λ → Prod.fst '' B = Λ → Prod.snd '' B = L →`
     `relComp (relComp B A) P = relComp P (relComp B A)`
  4. `∀ (Λ : Set X), IsLine Λ → ∀ (A B : Set (X × X)), IsLineShift A → IsLineShift B →`
     `Prod.fst '' A = Λ → Prod.snd '' A = L → Prod.fst '' B = Λ → Prod.snd '' B = L →`
     `relComp (relInv A) (relComp P A) = relComp (relInv B) (relComp P B)`
* `theorem translation_space_tfae {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) :` (Thm 13.5.10)
  `List.TFAE`
  1. `∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y`
  2. `∀ S : Set (X × X), IsLineShift S →`
     `∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T (Prod.fst '' S) = S`
  3. `∀ S : Set (X × X), IsLineTranslation S →`
     `∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T (Prod.fst '' S) = S`
  4. `∀ (L : Set X), IsLine L → ∀ S : Set (X × X), IsLineTranslation S →`
     `Prod.fst '' S = L → Prod.snd '' S = L →`
     `∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T L = S`
* `def traRestrictSet (X : Type u) [Liner X] : Set (Set (X × X)) :=`
  `{idRel Set.univ} ∪ {R : Set (X × X) | ∃ (T : LinerEquiv X X) (L : Set X),`
  `  IsTranslation T ∧ IsFlat L ∧ rank L ≤ 2 ∧ R = equivRestrict T L}`
* `theorem translation_space_monoid_tfae {X : Type u} [Liner X]` (Thm 13.5.11)
  `(hAffSp : IsAffineSpace X) : List.TFAE`
  1. `∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y`
  2. `{R : Set (X × X) | InLineTraMonoid R} = traRestrictSet X`
  3. `∀ (G : Set (Set (X × X))) (e : Set (X × X)), (∀ g ∈ G, InLineTraMonoid g) →`
     `e ∈ G → relComp e e = e → (∀ g ∈ G, relComp e g = g ∧ relComp g e = g) →`
     `(∀ g ∈ G, ∀ h ∈ G, relComp g h ∈ G) →`
     `(∀ g ∈ G, ∃ g' ∈ G, relComp g g' = e ∧ relComp g' g = e) →`
     `∀ g ∈ G, ∀ h ∈ G, relComp g h = relComp h g`
  4. `∀ (A B C D : Set (X × X)), IsLineShift A → IsLineShift B → IsLineShift C → IsLineShift D →`
     `Prod.fst '' A = Prod.snd '' B → Prod.fst '' A = Prod.fst '' C →`
     `Prod.fst '' A = Prod.snd '' D →`
     `relComp (relComp D C) (relComp B A) = relComp (relComp B A) (relComp D C)`
* `theorem isThalesian_of_translationSpace {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(htra : ∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y) : IsThalesian X`
* `theorem translationSpace_of_isThalesian {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hTh : IsThalesian X) : ∀ a b : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T a = b`
* `theorem thalesian_tfae {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) :` (Thm 13.5.12)
  `List.TFAE`
  1. `IsThalesian X`
  2. `∀ L : Set X, IsLine L → ∀ S₁ S₂ : Set (X × X), IsLineTranslation S₁ → IsLineTranslation S₂ →`
     `Prod.fst '' S₁ = L → Prod.snd '' S₁ = L → Prod.fst '' S₂ = L → Prod.snd '' S₂ = L →`
     `relComp S₁ S₂ = relComp S₂ S₁`
  3. `∃ L Λ : Set X, IsLine L ∧ IsLine Λ ∧ (L ∩ Λ).Nonempty ∧ L ≠ Λ ∧`
     `(∀ S₁ S₂ : Set (X × X), IsLineTranslation S₁ → IsLineTranslation S₂ →`
     `  Prod.fst '' S₁ = L → Prod.snd '' S₁ = L → Prod.fst '' S₂ = L → Prod.snd '' S₂ = L →`
     `  relComp S₁ S₂ = relComp S₂ S₁) ∧`
     `(∀ S₁ S₂ : Set (X × X), IsLineTranslation S₁ → IsLineTranslation S₂ →`
     `  Prod.fst '' S₁ = Λ → Prod.snd '' S₁ = Λ → Prod.fst '' S₂ = Λ → Prod.snd '' S₂ = Λ →`
     `  relComp S₁ S₂ = relComp S₂ S₁)`

## §13.6 ∂-Translation Affine Spaces (`DirTranslation.lean`)

* `def IsDirTranslation (X : Type u) [Liner X] : Prop :=` (Def 13.6.1)
  `∀ d : Boundary X, ∃ T : LinerEquiv X X, IsTranslation T ∧ orbitLines T = d.1`
* `lemma IsTranslation.ne_one_of_orbitLines_eq {X : Type u} [Liner X] {T : LinerEquiv X X}`
  `(_ : IsTranslation T) {d : Boundary X} (horb : orbitLines T = d.1) : T ≠ 1`
* `lemma IsTranslation.orbitLines_eq_parallelClass {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) {T : LinerEquiv X X} (hT : IsTranslation T) (hTne : T ≠ 1)`
  `{L : Set X} (hL : L ∈ orbitLines T) : orbitLines T = parallelClass L`
* `lemma isDirTranslation_of_isTranslationLiner {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) (hTr : IsTranslationLiner X) : IsDirTranslation X`
* `theorem isTranslationLiner_iff_isDirTranslation_of_prime_order {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)` (Thm 13.6.2)
  `(h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) : IsTranslationLiner X ↔ IsDirTranslation X`
* `lemma rank_traOrbit_ge_three_of_isDirTranslation {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) (hDir : IsDirTranslation X) (o : X) :`
  `(3 : Cardinal.{u}) ≤ rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x}`
* `theorem isDirTranslation_props {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Prop 13.6.4)
  `(hDir : IsDirTranslation X) {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) :`
  `(∀ A B : LinerEquiv X X, IsTranslation A → IsTranslation B → A * B = B * A) ∧`
  `(2 + μ ≤ #{T : LinerEquiv X X | IsTranslation T}) ∧`
  `((∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ T ^ n = 1) →`
  `  ∃ p : ℕ, Nat.Prime p ∧ ∀ A : LinerEquiv X X, IsTranslation A → A ^ p = 1)`
* `theorem isTranslationLiner_iff_forall_lineTranslation_comm {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) :` (Cor 13.6.5(1))
  `IsTranslationLiner X ↔ ∀ L : Set X, IsLine L → ∀ S₁ S₂ : Set (X × X),`
  `  IsLineTranslation S₁ → IsLineTranslation S₂ → Prod.fst '' S₁ = L → Prod.snd '' S₁ = L →`
  `  Prod.fst '' S₂ = L → Prod.snd '' S₂ = L → relComp S₁ S₂ = relComp S₂ S₁`
* `theorem isDirTranslation_iff_forall_lineTranslation_center_nontrivial {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) :` (Cor 13.6.5(2))
  `IsDirTranslation X ↔ ∀ L : Set X, IsLine L →`
  `  ∃ P : Set (X × X), IsLineTranslation P ∧ Prod.fst '' P = L ∧ Prod.snd '' P = L ∧`
  `    P ≠ idRel L ∧ ∀ S : Set (X × X), IsLineTranslation S →`
  `      Prod.fst '' S = L → Prod.snd '' S = L → relComp S P = relComp P S`
* `theorem burnside_center_nontrivial {G : Type u} [Group G] [Fintype G]` (Thm 13.6.6)
  `{p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) (hcard : Fintype.card G = p ^ n) :`
  `Nontrivial (Subgroup.center G)`

## §13.7 The Group of Line Translations (`LineTraGroup.lean`)

* `lemma isAffineSpace_of_isPlayfair_isPlaneLiner {X : Type u} [Liner X]`
  `(hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) : IsAffineSpace X`
* `lemma existsUnique_inter_dirLine_of_isPlaneLiner {X : Type u} [Liner X]`
  `(hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X) {B : Set X} (hB : IsLine B)`
  `{d : Boundary X} (hdB : B ∉ d.1) (x : X) : ∃! y : X, y ∈ B ∧ dirLine x d = dirLine y d`
* `noncomputable def dirProjEquiv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}`
  `(hdA : A ∉ d.1) (hdB : B ∉ d.1) : A ≃ B` (unique `y ∈ B` with `dirLine a d = dirLine y d`)
* `lemma dirProjEquiv_dirLine {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}`
  `(hdA : A ∉ d.1) (hdB : B ∉ d.1) (a : A) :`
  `dirLine a.1 d = dirLine (dirProjEquiv hAffSp hPlane hA hB hdA hdB a).1 d`
* `lemma dirProjEquiv_eq_iff {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}`
  `(hdA : A ∉ d.1) (hdB : B ∉ d.1) (a : A) (b : B) :`
  `dirProjEquiv hAffSp hPlane hA hB hdA hdB a = b ↔ dirLine a.1 d = dirLine b.1 d`
* `lemma dirProjEquiv_symm {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}`
  `(hdA : A ∉ d.1) (hdB : B ∉ d.1) :`
  `(dirProjEquiv hAffSp hPlane hA hB hdA hdB).symm = dirProjEquiv hAffSp hPlane hB hA hdB hdA`
* `lemma dirProjEquiv_refl {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A : Set X} (hA : IsLine A) {d : Boundary X} (hdA : A ∉ d.1) :`
  `dirProjEquiv hAffSp hPlane hA hA hdA hdA = Equiv.refl A`
* `lemma dirProjEquiv_trans {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B C : Set X} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)`
  `{d : Boundary X} (hdA : A ∉ d.1) (hdB : B ∉ d.1) (hdC : C ∉ d.1) :`
  `(dirProjEquiv hAffSp hPlane hA hB hdA hdB).trans (dirProjEquiv hAffSp hPlane hB hC hdB hdC) =`
  `  dirProjEquiv hAffSp hPlane hA hC hdA hdC`
* `def equivGraph {X : Type u} {A B : Set X} (e : A ≃ B) : Set (X × X) :=`
  `{p : X × X | ∃ a : A, p = (a.1, (e a).1)}`
* `lemma equivGraph_fst_image {X : Type u} {A B : Set X} (e : A ≃ B) : Prod.fst '' equivGraph e = A`
* `lemma equivGraph_snd_image {X : Type u} {A B : Set X} (e : A ≃ B) : Prod.snd '' equivGraph e = B`
* `lemma equivGraph_refl {X : Type u} (A : Set X) : equivGraph (Equiv.refl A) = idRel A`
* `lemma equivGraph_symm {X : Type u} {A B : Set X} (e : A ≃ B) :`
  `equivGraph e.symm = relInv (equivGraph e)`
* `lemma equivGraph_trans {X : Type u} {A B C : Set X} (e₁ : A ≃ B) (e₂ : B ≃ C) :`
  `equivGraph (e₁.trans e₂) = relComp (equivGraph e₂) (equivGraph e₁)`
* `lemma equivGraph_mul {X : Type u} {L : Set X} (f g : Equiv.Perm L) :`
  `equivGraph (f * g) = relComp (equivGraph f) (equivGraph g)`
* `lemma equivGraph_injective {X : Type u} {A B : Set X} : Function.Injective (@equivGraph X A B)`
* `lemma equivGraph_dirProjEquiv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}`
  `(hdA : A ∉ d.1) (hdB : B ∉ d.1) :`
  `equivGraph (dirProjEquiv hAffSp hPlane hA hB hdA hdB) = dirProjRel A B d`
* `lemma isLineShift_equivGraph_dirProjEquiv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {A B : Set X} (hA : IsLine A) (hB : IsLine B)`
  `(hpar : IsParallel A B) {d : Boundary X} (hdA : A ∉ d.1) (hdB : B ∉ d.1) :`
  `IsLineShift (equivGraph (dirProjEquiv hAffSp hPlane hA hB hdA hdB))`
* `def symSharp {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :`
  `Subgroup (Equiv.Perm L)` with `carrier := {f : Equiv.Perm L | IsLineTranslation (equivGraph f)}`
* `lemma exists_equiv_of_isLineTranslation {X : Type u} [Liner X] {L : Set X} {S : Set (X × X)}`
  `(hS : IsLineTranslation S) (hdom : Prod.fst '' S = L) (hrng : Prod.snd '' S = L) :`
  `∃ f : Equiv.Perm L, equivGraph f = S`
* `lemma nontrivial_center_symSharp_iff {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `{L : Set X} (hL : IsLine L) :`
  `Nontrivial (Subgroup.center (symSharp hAffSp hL)) ↔`
  `  ∃ P : Set (X × X), IsLineTranslation P ∧ Prod.fst '' P = L ∧ Prod.snd '' P = L ∧`
  `    P ≠ idRel L ∧ ∀ S : Set (X × X), IsLineTranslation S →`
  `      Prod.fst '' S = L → Prod.snd '' S = L → relComp S P = relComp P S`
* `def symSharpUV {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)`
  `{L : Set X} (hL : IsLine L) {u v : Boundary X} (hu : L ∉ u.1) (hv : L ∉ v.1) :`
  `Set (Equiv.Perm L) := {T | ∃ (Λ : Set X) (hΛ : Λ ∈ parallelClass L),`
  `  T = (dirProjEquiv hAffSp hPlane hL hΛ.1 hv _).trans (dirProjEquiv hAffSp hPlane hΛ.1 hL _ hu)}`
* `lemma symSharpUV_subset_symSharp {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u v : Boundary X}`
  `(hu : L ∉ u.1) (hv : L ∉ v.1) :`
  `symSharpUV hAffSp hPlane hL hu hv ⊆ (symSharp hAffSp hL : Set (Equiv.Perm L))`
* `lemma symSharpUV_self {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u : Boundary X} (hu : L ∉ u.1) :`
  `symSharpUV hAffSp hPlane hL hu hu = {1}`
* `theorem symSharpUV_inv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Ex 13.7.1)
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u v : Boundary X}`
  `(hu : L ∉ u.1) (hv : L ∉ v.1) :`
  `(symSharpUV hAffSp hPlane hL hu hv)⁻¹ = symSharpUV hAffSp hPlane hL hv hu`
* `theorem symSharpUV_eval_bijective {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`(Prop 13.7.2)
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u v : Boundary X}`
  `(hu : L ∉ u.1) (hv : L ∉ v.1) (huv : u ≠ v) (o : L) :`
  `Function.Bijective (fun T : symSharpUV hAffSp hPlane hL hu hv => T.1 o) ∧`
  `  #(symSharpUV hAffSp hPlane hL hu hv) = #L`
* `theorem symSharp_eq_closure_symSharpUV {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) :` (Lem 13.7.3)
  `symSharp hAffSp hL = Subgroup.closure {T : Equiv.Perm L | ∃ (u v : Boundary X)`
  `  (hu : L ∉ u.1) (hv : L ∉ v.1), T ∈ symSharpUV hAffSp hPlane hL hu hv}`
* `theorem symSharpUV_subset_mul {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Lem 13.7.4)
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u v δ : Boundary X}`
  `(hu : L ∉ u.1) (hv : L ∉ v.1) (hδ : L ∉ δ.1) :`
  `symSharpUV hAffSp hPlane hL hu hv ⊆`
  `  symSharpUV hAffSp hPlane hL hu hδ * symSharpUV hAffSp hPlane hL hδ hv`
* `theorem symSharp_eq_closure_symSharpUV_dir {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {δ : Boundary X} (hδ : L ∉ δ.1) :`
  `symSharp hAffSp hL = Subgroup.closure {T : Equiv.Perm L | ∃ (u : Boundary X) (hu : L ∉ u.1),`
  `  T ∈ symSharpUV hAffSp hPlane hL hu hδ ∨ T ∈ symSharpUV hAffSp hPlane hL hδ hu}` (Cor 13.7.5)
* `theorem symSharpUV_mul_comm {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Lem 13.7.6)
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {u v δ : Boundary X}`
  `(hu : L ∉ u.1) (hv : L ∉ v.1) (hδ : L ∉ δ.1) {Hvδ Hδu Hvu : Subgroup (Equiv.Perm L)}`
  `(hHvδ : (Hvδ : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hv hδ)`
  `(hHδu : (Hδu : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hδ hu)`
  `(hHvu : (Hvu : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hv hu) :`
  `symSharpUV hAffSp hPlane hL hu hδ * symSharpUV hAffSp hPlane hL hδ hv =`
  `  symSharpUV hAffSp hPlane hL hδ hv * symSharpUV hAffSp hPlane hL hu hδ`
* `lemma card_sup_dvd_mul_of_comm {G : Type u} [Group G] [Finite G] (H K : Subgroup G)`
  `(hcomm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :`
  `(↑(H ⊔ K) : Set G) = (H : Set G) * (K : Set G) ∧`
  `  Nat.card (H ⊔ K : Subgroup G) ∣ Nat.card H * Nat.card K`
* `lemma card_list_sup_dvd_pow {G : Type u} [Group G] [Finite G] (n : ℕ) (l : List (Subgroup G))`
  `(hcomm : ∀ H ∈ l, ∀ K ∈ l, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G))`
  `(hcard : ∀ H ∈ l, Nat.card H ∣ n) :`
  `Nat.card (l.foldr (· ⊔ ·) ⊥ : Subgroup G) ∣ n ^ l.length ∧`
  `  ∀ K : Subgroup G, (∀ H ∈ l, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) →`
  `    (↑(l.foldr (· ⊔ ·) ⊥) : Set G) * (K : Set G) = (K : Set G) * (↑(l.foldr (· ⊔ ·) ⊥) : Set G)`
* `lemma mk_boundary_of_isPlaneLiner {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) :`
  `#(Boundary X) = 1 + μ`
* `theorem card_symSharp_dvd_pow {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Prop 13.7.7)
  `(hPlane : IsPlaneLiner X) {n : ℕ} (h2 : IsKBalancedWith X 2 (n : Cardinal.{u}))`
  `{L : Set X} (hL : IsLine L)`
  `(hsub : ∀ (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),`
  `  ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hu hv) :`
  `Nat.card (symSharp hAffSp hL) ∣ n ^ (n - 1)`
* `theorem nontrivial_center_symSharp_of_prime_pow {X : Type u} [Liner X]` (Cor 13.7.8)
  `(hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X) {p k : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u})) {L : Set X} (hL : IsLine L)`
  `(hsub : ∀ (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),`
  `  ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) = symSharpUV hAffSp hPlane hL hu hv) :`
  `Nontrivial (Subgroup.center (symSharp hAffSp hL))`
* `theorem isDirTranslation_of_symSharpUV_subgroup {X : Type u} [Liner X]` (Thm 13.7.9)
  `(hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) {p k : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u}))`
  `(hsub : ∀ (L : Set X) (hL : IsLine L) (u v : Boundary X) (hu : L ∉ u.1) (hv : L ∉ v.1),`
  `  ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) =`
  `    symSharpUV (isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane) hPlane hL hu hv) :`
  `IsDirTranslation X`
* `def symSharpHL {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)`
  `{L Λ : Set X} (hL : IsLine L) (hΛ : Λ ∈ parallelClass L) {h : Boundary X} (hh : L ∉ h.1) :`
  `Set (Equiv.Perm L) := {T | ∃ (u : Boundary X) (hu : L ∉ u.1),`
  `  T = (dirProjEquiv hAffSp hPlane hL hΛ.1 hh _).trans (dirProjEquiv hAffSp hPlane hΛ.1 hL _ hu)}`
* `lemma symSharpHL_subset_symSharp {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L Λ : Set X} (hL : IsLine L) (hΛ : Λ ∈ parallelClass L)`
  `{h : Boundary X} (hh : L ∉ h.1) :`
  `symSharpHL hAffSp hPlane hL hΛ hh ⊆ (symSharp hAffSp hL : Set (Equiv.Perm L))`
* `lemma symSharpHL_self {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {h : Boundary X} (hh : L ∉ h.1) :`
  `symSharpHL hAffSp hPlane hL (mem_parallelClass_self hL) hh = {1}`
* `theorem symSharpHL_eval_bijective {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L Λ : Set X} (hL : IsLine L) (hΛ : Λ ∈ parallelClass L)`
  `(hne : L ≠ Λ) {h : Boundary X} (hh : L ∉ h.1) (o : L) :` (Prop 13.7.10)
  `Function.Bijective (fun T : symSharpHL hAffSp hPlane hL hΛ hh => T.1 o) ∧`
  `  #(symSharpHL hAffSp hPlane hL hΛ hh) = #L`
* `theorem symSharpUV_subset_iUnion_symSharpHL_mul_inv {X : Type u} [Liner X]` (Lem 13.7.11)
  `(hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L)`
  `{u v h : Boundary X} (hu : L ∉ u.1) (hv : L ∉ v.1) (hh : L ∉ h.1) :`
  `symSharpUV hAffSp hPlane hL hu hv ⊆ ⋃ (Λ : Set X) (hΛ : Λ ∈ parallelClass L),`
  `  symSharpHL hAffSp hPlane hL hΛ hh * (symSharpHL hAffSp hPlane hL hΛ hh)⁻¹`
* `theorem symSharp_eq_closure_symSharpHL {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {L : Set X} (hL : IsLine L) {h : Boundary X} (hh : L ∉ h.1) :`
  `symSharp hAffSp hL = Subgroup.closure {T : Equiv.Perm L | ∃ (Λ : Set X)` (Cor 13.7.12)
  `  (hΛ : Λ ∈ parallelClass L), T ∈ symSharpHL hAffSp hPlane hL hΛ hh}`
* `theorem symSharpHL_mul_comm {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Lem 13.7.13)
  `(hPlane : IsPlaneLiner X) {L A B : Set X} (hL : IsLine L) (hA : A ∈ parallelClass L)`
  `(hB : B ∈ parallelClass L) {h : Boundary X} (hh : L ∉ h.1) (hBA : A ∈ parallelClass B)`
  `(hhB : B ∉ h.1) {HLA HLB : Subgroup (Equiv.Perm L)} {HBA_B : Subgroup (Equiv.Perm B)}`
  `(hHLA : (HLA : Set (Equiv.Perm L)) = symSharpHL hAffSp hPlane hL hA hh)`
  `(hHLB : (HLB : Set (Equiv.Perm L)) = symSharpHL hAffSp hPlane hL hB hh)`
  `(hHBA : (HBA_B : Set (Equiv.Perm B)) = symSharpHL hAffSp hPlane hB.1 hBA hhB) :`
  `symSharpHL hAffSp hPlane hL hA hh * symSharpHL hAffSp hPlane hL hB hh =`
  `  symSharpHL hAffSp hPlane hL hB hh * symSharpHL hAffSp hPlane hL hA hh`
* `lemma mk_parallelClass_of_isPlaneLiner {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ)`
  `{L : Set X} (hL : IsLine L) {h : Boundary X} (hh : L ∉ h.1) : #(parallelClass L) = μ`
* `lemma boundary_isLine_of_mem {X : Type u} [Liner X] {v : Boundary X} {L : Set X}`
  `(hL : L ∈ v.1) : IsLine L`
* `theorem card_symSharp_dvd_pow_of_symSharpHL {X : Type u} [Liner X]` (Prop 13.7.14)
  `(hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X) {n : ℕ}`
  `(h2 : IsKBalancedWith X 2 (n : Cardinal.{u})) {h v : Boundary X} (hhv : h ≠ v)`
  `(hsub : ∀ (L : Set X) (hL : L ∈ v.1) (Λ : Set X) (hΛ : Λ ∈ parallelClass L),`
  `  ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) =`
  `    symSharpHL hAffSp hPlane (boundary_isLine_of_mem hL) hΛ`
  `      (fun hm => hhv (Boundary.eq_of_mem_mem hm hL)))`
  `{L : Set X} (hLv : L ∈ v.1) :`
  `Nat.card (symSharp hAffSp (boundary_isLine_of_mem hLv)) ∣ n ^ (n - 1)`
* `theorem nontrivial_center_symSharp_of_symSharpHL {X : Type u} [Liner X]` (Cor 13.7.15)
  `(hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X) {p k : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u})) {h v : Boundary X} (hhv : h ≠ v)`
  `(hsub : ∀ (L : Set X) (hL : L ∈ v.1) (Λ : Set X) (hΛ : Λ ∈ parallelClass L),`
  `  ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) =`
  `    symSharpHL hAffSp hPlane (boundary_isLine_of_mem hL) hΛ`
  `      (fun hm => hhv (Boundary.eq_of_mem_mem hm hL)))`
  `{L : Set X} (hLv : L ∈ v.1) :`
  `Nontrivial (Subgroup.center (symSharp hAffSp (boundary_isLine_of_mem hLv)))`
* `theorem isDirTranslation_of_symSharpHL_subgroup {X : Type u} [Liner X]` (Thm 13.7.16)
  `(hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) {p k : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 ((p ^ k : ℕ) : Cardinal.{u}))`
  `(hsub : ∀ (h v : Boundary X) (hhv : h ≠ v) (L : Set X) (hL : L ∈ v.1)`
  `    (Λ : Set X) (hΛ : Λ ∈ parallelClass L),`
  `  ∃ H : Subgroup (Equiv.Perm L), (H : Set (Equiv.Perm L)) =`
  `    symSharpHL (isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane) hPlane`
  `      (boundary_isLine_of_mem hL) hΛ (fun hm => hhv (Boundary.eq_of_mem_mem hm hL))) :`
  `IsDirTranslation X`
* `def symDelta {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)`
  `{h v : Boundary X} (hhv : h ≠ v) {Δ U V : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)`
  `(hU : U ∈ v.1) (hV : V ∈ v.1) : Set (Equiv.Perm Δ) :=`
  `{f | ∃ (x : Boundary X) (hx : x ≠ v),`
  `  f = ((dirProjEquiv hAffSp hPlane hΔ (boundary_isLine_of_mem hV) hΔh _).trans`
  `       (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hV) (boundary_isLine_of_mem hU) _ _))`
  `      .trans (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ _ hΔh)}`
* `def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β`
  (`toFun f := (e.symm.trans f).trans e`, `invFun g := (e.trans g).trans e.symm`)
* `lemma symDelta_eq_permCongr_symSharpHL {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {h v : Boundary X} (hhv : h ≠ v) {Δ U V : Set X}`
  `(hΔ : IsLine Δ) (hΔh : Δ ∉ h.1) (hU : U ∈ v.1) (hV : V ∈ v.1) :`
  `let hUh : U ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hU)`
  `let hVU : V ∈ parallelClass U := v.parallelClass_eq hU ▸ hV`
  `symDelta hAffSp hPlane hhv hΔ hΔh hU hV =`
  `  (permCongrMulEquiv (dirProjEquiv hAffSp hPlane (boundary_isLine_of_mem hU) hΔ hUh hΔh)) ''`
  `    symSharpHL hAffSp hPlane (boundary_isLine_of_mem hU) hVU hUh`
* `lemma symDelta_inv {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)`
  `{h v : Boundary X} (hhv : h ≠ v) {Δ U V : Set X} (hΔ : IsLine Δ) (hΔh : Δ ∉ h.1)`
  `(hU : U ∈ v.1) (hV : V ∈ v.1) :`
  `(symDelta hAffSp hPlane hhv hΔ hΔh hU hV)⁻¹ = symDelta hAffSp hPlane hhv hΔ hΔh hV hU`
* `theorem symDelta_subset_mul {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)` (Prop 13.7.17)
  `(hPlane : IsPlaneLiner X) {h v : Boundary X} (hhv : h ≠ v) {Δ U V W : Set X}`
  `(hΔ : IsLine Δ) (hΔh : Δ ∉ h.1) (hU : U ∈ v.1) (hV : V ∈ v.1) (hW : W ∈ v.1) :`
  `symDelta hAffSp hPlane hhv hΔ hΔh hU hV ⊆`
  `  symDelta hAffSp hPlane hhv hΔ hΔh hU hW * symDelta hAffSp hPlane hhv hΔ hΔh hW hV`
* `theorem symDelta_mul_comm_and_eq {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)`
  `(hPlane : IsPlaneLiner X) {h v : Boundary X} (hhv : h ≠ v) {Δ U V W : Set X}` (Prop 13.7.17)
  `(hΔ : IsLine Δ) (hΔh : Δ ∉ h.1) (hU : U ∈ v.1) (hV : V ∈ v.1) (hW : W ∈ v.1)`
  `{HUV HUW HVW : Subgroup (Equiv.Perm Δ)}`
  `(hHUV : (HUV : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hU hV)`
  `(hHUW : (HUW : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hU hW)`
  `(hHVW : (HVW : Set (Equiv.Perm Δ)) = symDelta hAffSp hPlane hhv hΔ hΔh hV hW) :`
  `symDelta hAffSp hPlane hhv hΔ hΔh hU hW * symDelta hAffSp hPlane hhv hΔ hΔh hU hV =`
  `  symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW ∧`
  `symDelta hAffSp hPlane hhv hΔ hΔh hU hV * symDelta hAffSp hPlane hhv hΔ hΔh hU hW =`
  `  symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW ∧`
  `symDelta hAffSp hPlane hhv hΔ hΔh hV hU * symDelta hAffSp hPlane hhv hΔ hΔh hV hW =`
  `  symDelta hAffSp hPlane hhv hΔ hΔh hW hV * symDelta hAffSp hPlane hhv hΔ hΔh hW hU`
-/
