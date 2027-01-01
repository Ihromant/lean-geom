import LeanGeom.Liner.AffineClassifications.Basic
import LeanGeom.Liner.AffineClassifications.ShearCentral
import LeanGeom.Liner.AffineClassifications.Combined
import LeanGeom.Liner.AffineClassifications.Hyperscale
import LeanGeom.Liner.AffineClassifications.HyperscaleFigure
import LeanGeom.Liner.AffineClassifications.HyperscaleTrace
import LeanGeom.Liner.AffineClassifications.DiagScale
import LeanGeom.Liner.AffineClassifications.DiagScalePowers
import LeanGeom.Liner.AffineClassifications.DiagScaleLoop

/-!
# Classification Schemes for Affine Planes (Chapter 33)

Topic barrel re-exporting all submodules in `LeanGeom/Liner/AffineClassifications/`.
All declarations live in `namespace Liner` (with `universe u`, `{X : Type u} [Liner X]`,
and `{R : Type u}`).

> **Deferred Result (§33.8 — Theorem 33.8.2):**
> Theorem 33.8.2 (classification / characterization in §33.8) depends on results from
> Chapter 34 and will be formalized there.

> **External / Book-Gap Hypotheses Isolated in Signatures:**
> - Corollaries 38.6.2 / 38.6.3 (small-order Desarguesian planes) appear as explicit
>   hypotheses `hSmall7 : ¬ IsLong X 7 → IsDesarguesian X` and
>   `hSmall5 : ¬ IsLong X 5 → IsDesarguesian X`.
> - Proposition 33.5.4 formalizes the Artin–Zorn part (`inxRank X ≠ (2, 3, 0)`); the
>   `020`/`021` exclusions depend on the external Hering–Kantor theorem (Rem 33.4.3).
> - Proposition 33.7.9 (and downstream results in §33.7) isolate torsion-freeness
>   `hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one` as an explicit
>   hypothesis (see `LeanGeom/Examples/Prop_33_7_9_Counterexample.lean`).

---

## 1. Preliminaries & Translation Classification (`Basic.lean`, Ch 33 intro & §33.1)

### Definitions
- `IsCoordinatizedBy (hAP : IsAffinePlane X) {R : Type u} (M : Ternar R) : Prop :=`
  `∃ B : AffineBase X, Nonempty (TernarEquiv (B.toTernar hAP) M)` (Ch 33 intro)
- `linePencil (p : X) : Set (Set X) := {L : Set X | IsLine L ∧ p ∈ L}` (Ch 33 intro, §33.2)
- `IsAffinePlane.direction (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) : Boundary X :=`
  `Boundary.ofSpreading (hAP.isSpreadingLine hL)` (Ch 33 intro)
- `pointSetRank (A : Set X) : ℕ :=`
  `open Classical in`
  `if A = ∅ then 0 else if ∃ p : X, A = {p} then 1`
  `else if ∃! L : Set X, IsLine L ∧ A ⊆ L then 2 else 3` (Ch 33 intro)
- `lineFamilyRank (ℬ : Set (Set X)) : ℕ :=`
  `open Classical in`
  `if ℬ = ∅ then 0 else if ∃ L : Set X, IsLine L ∧ ℬ = {L} then 1`
  `else if IsParaconcurrentFamily ℬ ∧ ∃ L₁ ∈ ℬ, ∃ L₂ ∈ ℬ, L₁ ≠ L₂ then 2 else 3`
  (Ch 33 intro)
- `dirFamilyRank (𝒟 : Set (Boundary X)) : ℕ :=`
  `open Classical in if 𝒟 = ∅ then 0 else if ∃ d : Boundary X, 𝒟 = {d} then 1 else 2`
  (Ch 33 intro)
- `IsTranslationDir (d : Boundary X) : Prop :=`
  `∀ x y : X, line x y ∈ d.1 → ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y` (Def 33.1.1)
- `translationTrace (X : Type u) [Liner X] : Set (Boundary X) :=`
  `{d : Boundary X | IsTranslationDir d}` (Def 33.1.1)
- `translationRank (X : Type u) [Liner X] : ℕ := dirFamilyRank (translationTrace X)`
  (Def 33.1.1)

### Lemmas & Theorems
- `mem_linePencil_iff {p : X} {L : Set X} : L ∈ linePencil p ↔ IsLine L ∧ p ∈ L`
- `IsAffinePlane.isSpreadingLine (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) :`
  `IsSpreadingLine L`
- `IsAffinePlane.mem_direction_self (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) :`
  `L ∈ (hAP.direction hL).1`
- `IsAffinePlane.mem_direction_iff (hAP : IsAffinePlane X) {L Λ : Set X} (hL : IsLine L) :`
  `Λ ∈ (hAP.direction hL).1 ↔ IsLine Λ ∧ IsParallel Λ L`
- `IsAffinePlane.direction_eq_iff (hAP : IsAffinePlane X) {L₁ L₂ : Set X}`
  `(hL₁ : IsLine L₁) (hL₂ : IsLine L₂) : hAP.direction hL₁ = hAP.direction hL₂ ↔ IsParallel L₁ L₂`
- `IsAffinePlane.direction_eq_of_mem (hAP : IsAffinePlane X) {d : Boundary X} {L : Set X}`
  `(hL : L ∈ d.1) : hAP.direction (d.isSpread.1 L hL) = d`
- `IsAffinePlane.exists_base_with_directions {h v : Boundary X} (hhv : h ≠ v) :`
  `∃ B : AffineBase X, line B.o B.u ∈ h.1 ∧ line B.o B.w ∈ v.1`
- `IsAffinePlane.exists_base_with_vert_dir (hAP : IsAffinePlane X) (v : Boundary X) :`
  `∃ B : AffineBase X, line B.o B.w ∈ v.1`
- `dirFamilyRank_eq_zero_iff (𝒟 : Set (Boundary X)) : dirFamilyRank 𝒟 = 0 ↔ 𝒟 = ∅`
- `dirFamilyRank_eq_one_iff (𝒟 : Set (Boundary X)) :`
  `dirFamilyRank 𝒟 = 1 ↔ ∃ d : Boundary X, 𝒟 = {d}`
- `dirFamilyRank_eq_two_iff (𝒟 : Set (Boundary X)) :`
  `dirFamilyRank 𝒟 = 2 ↔ ∃ d₁ ∈ 𝒟, ∃ d₂ ∈ 𝒟, d₁ ≠ d₂`
- `one_le_dirFamilyRank_iff (𝒟 : Set (Boundary X)) : 1 ≤ dirFamilyRank 𝒟 ↔ 𝒟.Nonempty`
- `AffineBase.isVertTranslation_iff_mem_translationTrace (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.IsVertTranslation ↔ hAP.direction B.isLine_vertAxis ∈`
  `translationTrace X` (Ex 33.1.2 (1))
- `AffineBase.isHorizTranslation_iff_mem_translationTrace (B : AffineBase X)`
  `(hAP : IsAffinePlane X) : B.IsHorizTranslation ↔ hAP.direction B.isLine_horizAxis ∈`
  `translationTrace X` (Ex 33.1.2 (2))
- `isTranslationLiner_iff_translationTrace_eq_univ (hAP : IsAffinePlane X) :`
  `IsTranslationLiner X ↔ translationTrace X = Set.univ` (Ex 33.1.2 (3))
- `translationTrace_cases (hAP : IsAffinePlane X) :`
  `(translationRank X = 0 ∧ translationTrace X = ∅) ∨`
  `(translationRank X = 1 ∧ ∃ d : Boundary X, translationTrace X = {d}) ∨`
  `(translationRank X = 2 ∧ translationTrace X = Set.univ)` (Thm 33.1.3)
- `coordinatized_linear_assocPlus_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `1 ≤ translationRank X` (Thm 33.1.4 (1))
- `coordinatized_linear_rightDistrib_assocPlus_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `translationRank X = 2` (Thm 33.1.4 (2))
- `isTranslationDir_iff_thales (hAP : IsAffinePlane X) (hAffSp : IsAffineSpace X)`
  `(d : Boundary X) : IsTranslationDir d ↔`
  `∀ A ∈ d.1, ∀ B ∈ d.1, ∀ C ∈ d.1, A ≠ B → A ≠ C → B ≠ C →`
  `∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →`
  `∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →`
  `line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ → line a c ∩ line a' c' = ∅`
  (Prop 33.1.5)

---

## 2. Shear & Central Classifications (`ShearCentral.lean`, §33.2–§33.3)

### Definitions
- `AffineBase.swap (B : AffineBase X) : AffineBase X` with fields
  `u := B.w`, `o := B.o`, `w := B.u` (same triangle)
- `IsShearLine (L : Set X) : Prop :=`
  `IsLine L ∧ ∀ x y : X, line x y ∩ L = ∅ → ∃ A : LinerEquiv X X, A x = y ∧ L ⊆ fixSet A`
  (Def 33.2.1)
- `shearTrace (X : Type u) [Liner X] : Set (Set X) := {L : Set X | IsShearLine L}` (Def 33.2.1)
- `shearRank (X : Type u) [Liner X] : ℕ := lineFamilyRank (shearTrace X)` (Def 33.2.1)
- `centralTrace (X : Type u) [Liner X] : Set X := {o : X | IsCentralPoint o}` (Def 33.3.1)
- `centralRank (X : Type u) [Liner X] : ℕ := pointSetRank (centralTrace X)` (Def 33.3.1)

### Lemmas & Theorems
- `IsAffinePlane.isHyperplane_iff_isLine (hAP : IsAffinePlane X) (L : Set X) :`
  `IsHyperplane L Set.univ ↔ IsLine L`
- `AffineBase.swap_diunit (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.swap.diunit hAP = B.diunit hAP`
- `AffineBase.isHorizShear_iff_swap_isVertShear (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHorizShear hAP ↔ B.swap.IsVertShear hAP`
- `lineFamilyRank_eq_zero_iff (ℬ : Set (Set X)) : lineFamilyRank ℬ = 0 ↔ ℬ = ∅`
- `lineFamilyRank_eq_one_iff (ℬ : Set (Set X)) :`
  `lineFamilyRank ℬ = 1 ↔ ∃ L : Set X, IsLine L ∧ ℬ = {L}`
- `pointSetRank_eq_zero_iff (A : Set X) : pointSetRank A = 0 ↔ A = ∅`
- `pointSetRank_eq_one_iff (A : Set X) : pointSetRank A = 1 ↔ ∃ p : X, A = {p}`
- `pointSetRank_line {L : Set X} (hL : IsLine L) : pointSetRank L = 2`
- `pointSetRank_univ (hAP : IsAffinePlane X) : pointSetRank (Set.univ : Set X) = 3`
- `one_le_pointSetRank_iff (A : Set X) : 1 ≤ pointSetRank A ↔ A.Nonempty`
- `IsShearLine.image {L : Set X} (hL : IsShearLine L) (Φ : LinerEquiv X X) :`
  `IsShearLine (Φ '' L)`
- `AffineBase.isVertShear_iff_mem_shearTrace (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsVertShear hAP ↔ line B.o B.w ∈ shearTrace X` (Ex 33.2.2 (1))
- `AffineBase.isHorizShear_iff_mem_shearTrace (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHorizShear hAP ↔ line B.o B.u ∈ shearTrace X` (Ex 33.2.2 (2))
- `isShearLiner_iff_shearTrace_eq_allLines (hAP : IsAffinePlane X) :`
  `IsShearLiner X ↔ shearTrace X = allLines X` (Ex 33.2.2 (3))
- `shearTrace_cases (hAP : IsAffinePlane X) :`
  `(shearRank X = 0 ∧ shearTrace X = ∅) ∨`
  `(shearRank X = 1 ∧ ∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∨`
  `(shearRank X = 2 ∧ ∃ p : X, shearTrace X = linePencil p) ∨`
  `(shearRank X = 2 ∧ ∃ d : Boundary X, shearTrace X = d.1) ∨`
  `(shearRank X = 3 ∧ shearTrace X = allLines X)` (Thm 33.2.3)
- `AffineBase.isHomocentral_iff_mem_centralTrace (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHomocentral hAP ↔ B.o ∈ centralTrace X` (Ex 33.3.3)
- `isDilationLiner_iff_centralTrace_eq_univ : IsDilationLiner X ↔ centralTrace X = Set.univ`
  (Ex 33.3.4)
- `centralTrace_cases (hAP : IsAffinePlane X) :`
  `(centralRank X = 0 ∧ centralTrace X = ∅) ∨`
  `(centralRank X = 1 ∧ ∃ p : X, centralTrace X = {p}) ∨`
  `(centralRank X = 2 ∧ ∃ L : Set X, IsLine L ∧ centralTrace X = L) ∨`
  `(centralRank X = 3 ∧ centralTrace X = Set.univ)` (Thm 33.3.5)
- `coordinatized_homocentral_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsHomocentral ∧ IsCoordinatizedBy hAP M) ↔`
  `1 ≤ centralRank X` (Thm 33.3.6 (1))
- `coordinatized_linear_leftDistrib_assoc_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔ 2 ≤ centralRank X`
  (Thm 33.3.6 (2))
- `coordinatized_linear_distrib_assoc_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔ centralRank X = 3`
  (Thm 33.3.6 (3))

---

## 3. Combined Classifications (`Combined.lean`, §33.4–§33.5)

### Definitions
- `translationShearRank (X : Type u) [Liner X] : ℕ × ℕ := (translationRank X, shearRank X)`
  (Def 33.4.1)
- `TSRankLe (a b : ℕ × ℕ) : Prop :=`
  `a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ ¬(a.1 = 0 ∧ 0 < b.1 ∧ a.2 = 2 ∧ b.2 = 2)` (§33.4)
- `inxRank (X : Type u) [Liner X] : ℕ × ℕ × ℕ :=`
  `(translationRank X, shearRank X, centralRank X)` (Def 33.5.1)
- `INXRankLe (a b : ℕ × ℕ × ℕ) : Prop :=`
  `a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 ∧ ¬(a.1 = 0 ∧ 0 < b.1 ∧ a.2.1 = 2 ∧ b.2.1 = 2)`
  (§33.5)

### Helpers & Ternar Transport
- `IsAffinePlane.exists_base_with_o_vertAxis (hAP : IsAffinePlane X) {L : Set X}`
  `(hL : IsLine L) {o : X} (ho : o ∈ L) : ∃ B : AffineBase X, B.o = o ∧ line B.o B.w = L`
- `IsAffinePlane.exists_base_with_vertAxis (hAP : IsAffinePlane X) {L : Set X}`
  `(hL : IsLine L) : ∃ B : AffineBase X, line B.o B.w = L`
- `IsAffinePlane.exists_base_with_o_vert_dir (hAP : IsAffinePlane X) (o : X) (d : Boundary X) :`
  `∃ B : AffineBase X, B.o = o ∧ line B.o B.w ∈ d.1`
- `IsAffinePlane.exists_base (hAP : IsAffinePlane X) : Nonempty (AffineBase X)`
- `IsCentralPoint.image {o : X} (ho : IsCentralPoint o) (Φ : LinerEquiv X X) :`
  `IsCentralPoint (Φ o)`
- `mem_translationTrace_of_dir_subset_shearTrace (hAP : IsAffinePlane X) {d : Boundary X}`
  `(hd : d.1 ⊆ shearTrace X) : d ∈ translationTrace X`
- `translationTrace_eq_univ_of_shearTrace_eq_allLines (hAP : IsAffinePlane X)`
  `(hSh : shearTrace X = allLines X) : translationTrace X = Set.univ`
- `dir_subset_shearTrace_of_mem_translationTrace (hAP : IsAffinePlane X) {L : Set X}`
  `(hL : L ∈ shearTrace X) {d : Boundary X} (hd : d ∈ translationTrace X) (hL_not : L ∉ d.1) :`
  `(hAP.direction hL.1).1 ⊆ shearTrace X`
- `dir_subset_shearTrace_of_mem_translationTrace_of_mem_dir (hAP : IsAffinePlane X)`
  `{d : Boundary X} (hd : d ∈ translationTrace X) {L : Set X} (hLd : L ∈ d.1)`
  `(hL : L ∈ shearTrace X) : d.1 ⊆ shearTrace X`
- `translationTrace_eq_empty_of_shearTrace_eq_linePencil (hAP : IsAffinePlane X) {p : X}`
  `(hp : shearTrace X = linePencil p) : translationTrace X = ∅`
- `ternarEquiv_isLinear {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') (h : M'.IsLinear) : M.IsLinear`
- `ternarEquiv_isAssocPlus {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') (h : M'.IsAssocPlus) : M.IsAssocPlus`
- `ternarEquiv_isAssocDot {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') (h : M'.IsAssocDot) : M.IsAssocDot`
- `ternarEquiv_isLeftDistrib {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') (h : M'.IsLeftDistrib) : M.IsLeftDistrib`
- `ternarEquiv_isRightDistrib {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') (h : M'.IsRightDistrib) : M.IsRightDistrib`
- `line_subset_centralTrace_of_mem_translationTrace {o : X} (ho : o ∈ centralTrace X)`
  `{d : Boundary X} (hd : d ∈ translationTrace X) {L : Set X} (hLd : L ∈ d.1) (hoL : o ∈ L) :`
  `L ⊆ centralTrace X`
- `dir_subset_shearTrace_of_centralPoint_not_mem (hAP : IsAffinePlane X)`
  `{o : X} (ho : o ∈ centralTrace X) {L : Set X} (hL : L ∈ shearTrace X) (hoL : o ∉ L) :`
  `(hAP.direction hL.1).1 ⊆ shearTrace X`
- `centralTrace_singleton_imp (hAP : IsAffinePlane X) {p : X} (hC : centralTrace X = {p}) :`
  `translationTrace X = ∅ ∧ shearTrace X ⊆ linePencil p`
- `centralTrace_line_imp (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L)`
  `(hC : centralTrace X = L) :`
  `translationTrace X = {hAP.direction hL} ∧ shearTrace X = (hAP.direction hL).1`
- `centralTrace_univ_imp (hAP : IsAffinePlane X) (hC : centralTrace X = Set.univ) :`
  `translationTrace X = Set.univ ∧ shearTrace X = allLines X`

### Classification & Coordinatization Theorems (§33.4–§33.5)
- `translation_shear_cases (hAP : IsAffinePlane X) :`
  `(translationShearRank X = (0, 0) ∧ translationTrace X = ∅ ∧ shearTrace X = ∅) ∨`
  `(translationShearRank X = (0, 1) ∧ translationTrace X = ∅ ∧`
  `  ∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∨`
  `(translationShearRank X = (0, 2) ∧ translationTrace X = ∅ ∧`
  `  ∃ p : X, shearTrace X = linePencil p) ∨`
  `(translationShearRank X = (1, 0) ∧`
  `  ∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = ∅) ∨`
  `(translationShearRank X = (1, 2) ∧`
  `  ∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = d.1) ∨`
  `(translationShearRank X = (2, 0) ∧ translationTrace X = Set.univ ∧ shearTrace X = ∅) ∨`
  `(translationShearRank X = (2, 2) ∧`
  `  translationTrace X = Set.univ ∧ ∃ d : Boundary X, shearTrace X = d.1) ∨`
  `(translationShearRank X = (2, 3) ∧`
  `  translationTrace X = Set.univ ∧ shearTrace X = allLines X)` (Thm 33.4.2)
- `coordinatized_tsRank_01_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsVertShear ∧ IsCoordinatizedBy hAP M) ↔`
  `TSRankLe (0, 1) (translationShearRank X)` (Thm 33.4.4 (01))
- `coordinatized_tsRank_10_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `TSRankLe (1, 0) (translationShearRank X)` (Thm 33.4.4 (10))
- `coordinatized_tsRank_12_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `TSRankLe (1, 2) (translationShearRank X)` (Thm 33.4.4 (12))
- `coordinatized_tsRank_20_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `TSRankLe (2, 0) (translationShearRank X)` (Thm 33.4.4 (20))
- `coordinatized_tsRank_22_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `TSRankLe (2, 2) (translationShearRank X)` (Thm 33.4.4 (22))
- `coordinatized_tsRank_23_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot ∧ IsCoordinatizedBy hAP M) ↔`
  `translationShearRank X = (2, 3)` (Thm 33.4.4 (23))
- `translation_shear_central_cases (hAP : IsAffinePlane X) :`
  `(inxRank X = (0, 0, 0) ∧ translationTrace X = ∅ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅) ∨`
  `(inxRank X = (0, 0, 1) ∧ translationTrace X = ∅ ∧ shearTrace X = ∅ ∧`
  `  ∃ p : X, centralTrace X = {p}) ∨`
  `(inxRank X = (0, 1, 0) ∧ translationTrace X = ∅ ∧`
  `  (∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∧ centralTrace X = ∅) ∨`
  `(inxRank X = (0, 1, 1) ∧ translationTrace X = ∅ ∧`
  `  ∃ (L : Set X) (p : X), IsLine L ∧ p ∈ L ∧ shearTrace X = {L} ∧ centralTrace X = {p}) ∨`
  `(inxRank X = (0, 2, 0) ∧ translationTrace X = ∅ ∧`
  `  (∃ p : X, shearTrace X = linePencil p) ∧ centralTrace X = ∅) ∨`
  `(inxRank X = (0, 2, 1) ∧ translationTrace X = ∅ ∧`
  `  ∃ p : X, shearTrace X = linePencil p ∧ centralTrace X = {p}) ∨`
  `(inxRank X = (1, 0, 0) ∧ (∃ d : Boundary X, translationTrace X = {d}) ∧`
  `  shearTrace X = ∅ ∧ centralTrace X = ∅) ∨`
  `(inxRank X = (1, 2, 0) ∧`
  `  (∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = d.1) ∧ centralTrace X = ∅) ∨`
  `(inxRank X = (1, 2, 2) ∧ ∃ (d : Boundary X) (L : Set X), L ∈ d.1 ∧`
  `  translationTrace X = {d} ∧ shearTrace X = d.1 ∧ centralTrace X = L) ∨`
  `(inxRank X = (2, 0, 0) ∧ translationTrace X = Set.univ ∧ shearTrace X = ∅ ∧`
  `  centralTrace X = ∅) ∨`
  `(inxRank X = (2, 2, 0) ∧ translationTrace X = Set.univ ∧`
  `  (∃ d : Boundary X, shearTrace X = d.1) ∧ centralTrace X = ∅) ∨`
  `(inxRank X = (2, 3, 0) ∧ translationTrace X = Set.univ ∧ shearTrace X = allLines X ∧`
  `  centralTrace X = ∅) ∨`
  `(inxRank X = (2, 3, 3) ∧ translationTrace X = Set.univ ∧ shearTrace X = allLines X ∧`
  `  centralTrace X = Set.univ)` (Thm 33.5.2)
- `coordinatized_inxRank_001_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsHomocentral ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (0, 0, 1) (inxRank X)` (Thm 33.5.3 (001))
- `coordinatized_inxRank_010_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsVertShear ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (0, 1, 0) (inxRank X)` (Thm 33.5.3 (010))
- `coordinatized_inxRank_011_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsVertShear ∧ M.IsHomocentral ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (0, 1, 1) (inxRank X)` (Thm 33.5.3 (011))
- `coordinatized_inxRank_100_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (1, 0, 0) (inxRank X)` (Thm 33.5.3 (100))
- `coordinatized_inxRank_120_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (1, 2, 0) (inxRank X)` (Thm 33.5.3 (120))
- `coordinatized_inxRank_122_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (1, 2, 2) (inxRank X)` (Thm 33.5.3 (122))
- `coordinatized_inxRank_200_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (2, 0, 0) (inxRank X)` (Thm 33.5.3 (200))
- `coordinatized_inxRank_220_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (2, 2, 0) (inxRank X)` (Thm 33.5.3 (220))
- `coordinatized_inxRank_230_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot ∧ IsCoordinatizedBy hAP M) ↔`
  `INXRankLe (2, 3, 0) (inxRank X)` (Thm 33.5.3 (230))
- `coordinatized_inxRank_233_iff (hAP : IsAffinePlane X) :`
  `(∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔ inxRank X = (2, 3, 3)`
  (Thm 33.5.3 (233))
- `inxRank_ne_230_of_finite [Finite X] (hAP : IsAffinePlane X) : inxRank X ≠ (2, 3, 0)`
  (Prop 33.5.4, Artin–Zorn part)

---

## 4. Hyperscale Classification — Lemmas (`Hyperscale.lean`, §33.6)

### Definitions
- `IsHyperscalePair (d : Boundary X) (L : Set X) : Prop :=`
  `IsLine L ∧ L ∉ d.1 ∧`
  `∀ D ∈ d.1, ∀ x ∈ D, ∀ y ∈ D, x ∉ L → y ∉ L → ∃ A : LinerEquiv X X, A x = y ∧ L ⊆ fixSet A`
  (Def 33.6.1)
- `hyperscaleTrace (X : Type u) [Liner X] : Set (Boundary X × Set X) :=`
  `{p | IsHyperscalePair p.1 p.2}` (Def 33.6.2)
- `hyperscaleTraceRank (X : Type u) [Liner X] : ℕ × ℕ :=`
  `(dirFamilyRank (Prod.fst '' hyperscaleTrace X),`
  `lineFamilyRank (Prod.snd '' hyperscaleTrace X))` (Def 33.6.3)
- `hyperscaleFigure (X : Type u) [Liner X] : Set (Boundary X × Boundary X) :=`
  `{p | ∃ L ∈ p.2.1, (p.1, L) ∈ hyperscaleTrace X}` (Def 33.6.4)
- `hyperscaleFigureRank (X : Type u) [Liner X] : ℕ × ℕ :=`
  `(dirFamilyRank (Prod.fst '' hyperscaleFigure X),`
  `dirFamilyRank (Prod.snd '' hyperscaleFigure X))` (Def 33.6.4)
- `IsRelFun {α β : Type u} (F : Set (α × β)) : Prop :=`
  `∀ x y₁ y₂, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂`
- `IsRelInvolution {α : Type u} (F : Set (α × α)) : Prop :=`
  `IsRelFun F ∧ ∀ x y, (x, y) ∈ F ↔ (y, x) ∈ F`

### Boundary & Hyperscale Lemmas
- `hyperscaleFigure_irrefl {d : Boundary X} : (d, d) ∉ hyperscaleFigure X`
- `LinerEquiv.mem_mapBoundary_iff (Φ : LinerEquiv X X) {d : Boundary X} {M : Set X} :`
  `M ∈ (Φ.mapBoundary d).1 ↔ ∃ L ∈ d.1, Φ '' L = M`
- `LinerEquiv.image_mem_mapBoundary (Φ : LinerEquiv X X) {d : Boundary X} {L : Set X}`
  `(hL : L ∈ d.1) : Φ '' L ∈ (Φ.mapBoundary d).1`
- `LinerEquiv.mapBoundary_direction (hAP : IsAffinePlane X) (Φ : LinerEquiv X X)`
  `{L : Set X} (hL : IsLine L) :`
  `Φ.mapBoundary (hAP.direction hL) = hAP.direction ((Φ.isLine_image_iff L).mpr hL)`
- `LinerEquiv.mapBoundary_one (d : Boundary X) : (1 : LinerEquiv X X).mapBoundary d = d`
- `LinerEquiv.mapBoundary_mul (Φ Ψ : LinerEquiv X X) (d : Boundary X) :`
  `(Φ * Ψ).mapBoundary d = Φ.mapBoundary (Ψ.mapBoundary d)`
- `LinerEquiv.mapBoundary_inv_apply (Φ : LinerEquiv X X) (d : Boundary X) :`
  `Φ.mapBoundary (Φ⁻¹.mapBoundary d) = d`
- `LinerEquiv.mapBoundary_apply_inv (Φ : LinerEquiv X X) (d : Boundary X) :`
  `Φ⁻¹.mapBoundary (Φ.mapBoundary d) = d`
- `LinerEquiv.mapBoundary_injective (Φ : LinerEquiv X X) : Function.Injective Φ.mapBoundary`
- `IsTranslation.mapBoundary_eq {T : LinerEquiv X X} (hT : IsTranslation T)`
  `(hAP : IsAffinePlane X) (d : Boundary X) : T.mapBoundary d = d`
- `AffineBase.isHorizScale_iff_mem_hyperscaleTrace (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHorizScale ↔ (hAP.direction B.isLine_horizAxis, line B.o B.w) ∈ hyperscaleTrace X`
- `AffineBase.isVertScale_iff_mem_hyperscaleTrace (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsVertScale ↔ (hAP.direction B.isLine_vertAxis, line B.o B.u) ∈ hyperscaleTrace X`
- `IsHyperscalePair.image (Φ : LinerEquiv X X) {d : Boundary X} {L : Set X}`
  `(h : IsHyperscalePair d L) : IsHyperscalePair (Φ.mapBoundary d) (Φ '' L)` (Lem 33.6.6 (1))
- `mem_hyperscaleFigure_image (Φ : LinerEquiv X X) {d d' : Boundary X}`
  `(h : (d, d') ∈ hyperscaleFigure X) : (Φ.mapBoundary d, Φ.mapBoundary d') ∈ hyperscaleFigure X`
  (Lem 33.6.6 (2))
- `hyperscale_pencil_of_two_dirs (hAP : IsAffinePlane X) {d h v : Boundary X} (hhv : h ≠ v)`
  `(hdh : (d, h) ∈ hyperscaleFigure X) (hdv : (d, v) ∈ hyperscaleFigure X) :`
  `∃ p : X, (∀ L ∈ linePencil p, L ∉ d.1 → (d, L) ∈ hyperscaleTrace X) ∧`
  `∀ d' : Boundary X, d' ≠ d → (d, d') ∈ hyperscaleFigure X` (Lem 33.6.7)
- `hyperscale_dir_of_two_parallel (hAP : IsAffinePlane X) {d : Boundary X} {V Λ : Set X}`
  `(hV : (d, V) ∈ hyperscaleTrace X) (hΛ : (d, Λ) ∈ hyperscaleTrace X) (hdisj : V ∩ Λ = ∅) :`
  `∀ L ∈ (hAP.direction hV.1).1, (d, L) ∈ hyperscaleTrace X` (Lem 33.6.8)
- `mem_translationTrace_of_dir_prod_subset_hyperscaleTrace (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) {v h : Boundary X} (hvh : v ≠ h)`
  `(hsub : ∀ H ∈ h.1, (v, H) ∈ hyperscaleTrace X) : v ∈ translationTrace X` (Lem 33.6.9)
- `isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) {v h : Boundary X} (hvh : v ≠ h)`
  `(hsub : ∀ H ∈ h.1, (v, H) ∈ hyperscaleTrace X) :`
  `IsTranslationLiner X ∧ ∀ V ∈ v.1, (h, V) ∈ hyperscaleTrace X` (Lem 33.6.14)
- `isTranslationLiner_of_two_parallel_hyperscale (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) {d : Boundary X} {L Λ : Set X}`
  `(hL : (d, L) ∈ hyperscaleTrace X) (hΛ : (d, Λ) ∈ hyperscaleTrace X) (hdisj : L ∩ Λ = ∅) :`
  `IsTranslationLiner X` (Lem 33.6.15)
- `mem_shearTrace_of_two_hyperscale_dirs (hAP : IsAffinePlane X) {v v' : Boundary X}`
  `{L : Set X} (hvv' : v ≠ v') (hv : (v, L) ∈ hyperscaleTrace X)`
  `(hv' : (v', L) ∈ hyperscaleTrace X) : L ∈ shearTrace X` (Lem 33.6.16)
- `isDesarguesian_of_hyperscale_pencil_and_other (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) {v h : Boundary X} (hvh : v ≠ h)`
  `{L : Set X} {o : X} (hL : (h, L) ∈ hyperscaleTrace X)`
  `(hpencil : ∀ M ∈ linePencil o, M ∉ v.1 → (v, M) ∈ hyperscaleTrace X) : IsDesarguesian X`
  (Lem 33.6.17)
- `hyperscaleFigure_of_not_isRelFun (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) (hND : ¬ IsDesarguesian X)`
  `(hnot : ¬ IsRelFun (hyperscaleFigure X)) :`
  `∃ d : Boundary X, hyperscaleFigure X = {p | p.1 = d ∧ p.2 ≠ d}` (Lem 33.6.18)
- `hyperscaleFigure_col_of_two_rows (hAP : IsAffinePlane X) {v h d : Boundary X} (hvh : v ≠ h)`
  `(hvd : (v, d) ∈ hyperscaleFigure X) (hhd : (h, d) ∈ hyperscaleFigure X) :`
  `∀ a : Boundary X, a ≠ d → (a, d) ∈ hyperscaleFigure X` (Lem 33.6.19)
- `isDesarguesian_of_hyperscale_col_and_other {X : Type u} [Liner X] (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) {a b d : Boundary X} (hbd : d ≠ b)`
  `(hab : (a, b) ∈ hyperscaleFigure X)`
  `(hcol : ∀ x : Boundary X, x ≠ d → (x, d) ∈ hyperscaleFigure X) : IsDesarguesian X`
- `hyperscaleFigure_of_not_inv_isRelFun (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) (hND : ¬ IsDesarguesian X)`
  `(hnot : ¬ IsRelFun (relInv (hyperscaleFigure X))) :`
  `∃ d : Boundary X, hyperscaleFigure X = {p | p.1 ≠ d ∧ p.2 = d}` (Lem 33.6.20)
- `mem_dir_of_injective_hyperscaleFigure (hAP : IsAffinePlane X)`
  `(hinj : IsRelFun (relInv (hyperscaleFigure X))) {d d' : Boundary X} {L L' : Set X}`
  `(h1 : (d, L) ∈ hyperscaleTrace X) (h2 : (d', L') ∈ hyperscaleTrace X) (hL'd : L' ∈ d.1) :`
  `L ∈ d'.1` (Lem 33.6.21)
- `pair_eq_of_injective_hyperscaleFigure (hAP : IsAffinePlane X)`
  `(hfun : IsRelFun (hyperscaleFigure X)) (hinj : IsRelFun (relInv (hyperscaleFigure X)))`
  `{v h v' h' : Boundary X} (h1 : (v, h) ∈ hyperscaleFigure X)`
  `(h2 : (v', h') ∈ hyperscaleFigure X) (hshare : v = v' ∨ v = h' ∨ h = v' ∨ h = h') :`
  `(v = v' ∧ h = h') ∨ (v = h' ∧ h = v')` (Lem 33.6.22)
- `isRelInvolution_of_injective_dom_eq_rng (hAP : IsAffinePlane X)`
  `(hfun : IsRelFun (hyperscaleFigure X)) (hinj : IsRelFun (relInv (hyperscaleFigure X)))`
  `(heq : Prod.fst '' hyperscaleFigure X = Prod.snd '' hyperscaleFigure X) :`
  `IsRelInvolution (hyperscaleFigure X)` (Lem 33.6.23)
- `full_dom_rng_of_injective_gt_two (hAP : IsAffinePlane X) {v h v' h' : Boundary X}`
  `(h1 : (v, h) ∈ hyperscaleFigure X) (h2 : (v', h') ∈ hyperscaleFigure X)`
  `(hdisj : v ≠ v' ∧ v ≠ h' ∧ h ≠ v' ∧ h ≠ h') :`
  `∃ p : X, (∀ d : Boundary X, ∃ L ∈ linePencil p, (d, L) ∈ hyperscaleTrace X) ∧`
  `(∀ L ∈ linePencil p, ∃ d : Boundary X, (d, L) ∈ hyperscaleTrace X) ∧`
  `Prod.fst '' hyperscaleFigure X = Set.univ ∧ Prod.snd '' hyperscaleFigure X = Set.univ`
  (Lem 33.6.24)
- `hyperscaleTrace_and_figure_of_isDesarguesian (hAP : IsAffinePlane X)`
  `(hDes : IsDesarguesian X) :`
  `hyperscaleTrace X = {p | IsLine p.2 ∧ p.2 ∉ p.1.1} ∧ hyperscaleFigure X = {p | p.1 ≠ p.2}`
  (Lem 33.6.25)
- `hyperscale_image_pencil_of_one (hAP : IsAffinePlane X) {o : X} {H V A : Set X}`
  `(hHp : H ∈ linePencil o) (hVp : V ∈ linePencil o) (hHV : H ≠ V)`
  `(hH_V : (hAP.direction hHp.1, V) ∈ hyperscaleTrace X) (Φ : LinerEquiv X X)`
  `(hΦH : H ⊆ fixSet Φ) (hΦV : Φ '' V = V) (hAp : A ∈ linePencil o) (hAH : A ≠ H)`
  `(hAV : A ≠ V) (hA_pair : (hAP.direction hAp.1, Φ '' A) ∈ hyperscaleTrace X) :`
  `∀ (B : Set X) (hBp : B ∈ linePencil o), B ≠ H → B ≠ V →`
  `(hAP.direction hBp.1, Φ '' B) ∈ hyperscaleTrace X` (Lem 33.6.27)

---

## 5. Hyperscale Figure Classification (`HyperscaleFigure.lean`, §33.6)

- `four_le_mk_boundary (hAP : IsAffinePlane X) : (4 : Cardinal.{u}) ≤ #(Boundary X)`
- `exists_three_boundary_ne (hAP : IsAffinePlane X) (d : Boundary X) :`
  `∃ d₁ d₂ d₃ : Boundary X, d₁ ≠ d ∧ d₂ ≠ d ∧ d₃ ≠ d ∧ d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃`
- `hyperscaleFigure_of_mk_eq_two (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) (h2 : #(hyperscaleFigure X) = 2) :`
  `∃ d d' : Boundary X, d ≠ d' ∧ hyperscaleFigure X = {(d, d'), (d', d)}` (Lem 33.6.26)
- `linePencil_subset_rng_hyperscaleTrace_of_involution (hAP : IsAffinePlane X)`
  `(hSmall : ¬ IsLong X 5 → IsDesarguesian X) (hinv : IsRelInvolution (hyperscaleFigure X))`
  `(hdom : Prod.fst '' hyperscaleFigure X = Set.univ) {v h : Boundary X} {V H : Set X} {o : X}`
  `(hVv : V ∈ v.1) (hHh : H ∈ h.1) (hoV : o ∈ V) (hoH : o ∈ H)`
  `(h1 : (v, H) ∈ hyperscaleTrace X) (h2 : (h, V) ∈ hyperscaleTrace X) :`
  `∀ D ∈ linePencil o, ∃ d : Boundary X, (d, D) ∈ hyperscaleTrace X` (Claim 33.6.29)
- `ostrom_involution_order_nine (hAP : IsAffinePlane X)`
  `(hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) (hinv : IsRelInvolution (hyperscaleFigure X))`
  `(hdom : Prod.fst '' hyperscaleFigure X = Set.univ) :`
  `IsKBalancedWith X 2 9 ∧ #(Boundary X) = 10 ∧ #(hyperscaleFigure X) = 10`
  (Lem 33.6.28, Ostrom 1957)
- `hyperscaleFigure_cases (hAP : IsAffinePlane X) (hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) :`
  `(hyperscaleFigureRank X = (0, 0) ∧ hyperscaleFigure X = ∅) ∨`
  `(hyperscaleFigureRank X = (1, 1) ∧`
  `  ∃ h v : Boundary X, h ≠ v ∧ hyperscaleFigure X = {(h, v)}) ∨`
  `(hyperscaleFigureRank X = (1, 2) ∧`
  `  ∃ d : Boundary X, hyperscaleFigure X = {p | p.1 = d ∧ p.2 ≠ d}) ∨`
  `(hyperscaleFigureRank X = (2, 1) ∧`
  `  ∃ d : Boundary X, hyperscaleFigure X = {p | p.1 ≠ d ∧ p.2 = d}) ∨`
  `(hyperscaleFigureRank X = (2, 2) ∧`
  `  ∃ d d' : Boundary X, d ≠ d' ∧ hyperscaleFigure X = {(d, d'), (d', d)}) ∨`
  `(hyperscaleFigureRank X = (2, 2) ∧ IsRelInvolution (hyperscaleFigure X) ∧`
  `  #(hyperscaleFigure X) = 10 ∧ #(Boundary X) = 10) ∨`
  `(hyperscaleFigureRank X = (2, 2) ∧ hyperscaleFigure X = {p | p.1 ≠ p.2})` (Thm 33.6.5)

---

## 6. Hyperscale Trace Classification & Coordinatization (`HyperscaleTrace.lean`, §33.6)

### Definitions
- `IsRelInj {α β : Type u} (F : Set (α × β)) : Prop :=`
  `∀ x₁ x₂ y, (x₁, y) ∈ F → (x₂, y) ∈ F → x₁ = x₂`
- `inductive ScaleType : Type` (`deriving DecidableEq`) with constructors:
  `empty` `(∘)`, `point` `(•)`, `vert` `(|)`, `horiz` `(-)`, `diag` `(\)`,
  `twoPoints` `(·.·)`, `grid` `(#)`, `invPencil` `(··/··)`, `invFull` `(//)`, `desarg` `(⧄)`
  (Def 33.6.38)
- `HasScaleTypeAtLeast (X : Type u) [Liner X] : ScaleType → Prop` (Def 33.6.38):
  - `.empty => True`
  - `.point => ∃ (d : Boundary X) (L : Set X), (d, L) ∈ hyperscaleTrace X`
  - `.vert => ∃ (d : Boundary X) (p : X), ∀ L ∈ linePencil p, L ∉ d.1 → (d, L) ∈ hyperscaleTrace X`
  - `.horiz => ∃ (d : Boundary X) (L : Set X), L ∈ d.1 ∧ ∀ a : Boundary X, a ≠ d →`
    `(a, L) ∈ hyperscaleTrace X`
  - `.diag => ∃ (d : Boundary X) (F : Set (Boundary X × Set X)), F ⊆ hyperscaleTrace X ∧`
    `IsRelFun F ∧ IsRelInj F ∧ Prod.fst '' F = {a | a ≠ d} ∧ Prod.snd '' F = d.1`
  - `.twoPoints => ∃ (L Λ : Set X), Concurrent L Λ ∧ ∃ (dL dΛ : Boundary X),`
    `L ∈ dL.1 ∧ Λ ∈ dΛ.1 ∧ (dL, Λ) ∈ hyperscaleTrace X ∧ (dΛ, L) ∈ hyperscaleTrace X`
  - `.grid => ∃ v h : Boundary X, v ≠ h ∧`
    `(∀ V ∈ v.1, (h, V) ∈ hyperscaleTrace X) ∧ (∀ H ∈ h.1, (v, H) ∈ hyperscaleTrace X)`
  - `.invPencil => ∃ (F : Set (Boundary X × Boundary X)) (p : X), IsRelInvolution F ∧`
    `Prod.fst '' F = Set.univ ∧ ∀ (d d' : Boundary X) (L : Set X), L ∈ linePencil p →`
    `L ∈ d'.1 → (d, d') ∈ F → (d, L) ∈ hyperscaleTrace X`
  - `.invFull => ∃ F : Set (Boundary X × Boundary X), IsRelInvolution F ∧`
    `Prod.fst '' F = Set.univ ∧ ∀ (d d' : Boundary X) (L : Set X), L ∈ d'.1 →`
    `(d, d') ∈ F → (d, L) ∈ hyperscaleTrace X`
  - `.desarg => ∀ (d : Boundary X) (L : Set X), IsLine L → L ∉ d.1 → (d, L) ∈ hyperscaleTrace X`

### Helpers, Classification & Coordinatization Theorems
- `lineFamilyRank_linePencil_sdiff_dir (hAP : IsAffinePlane X) (p : X) (d : Boundary X) :`
  `lineFamilyRank (linePencil p \ d.1) = 2`
- `lineFamilyRank_dir (hAP : IsAffinePlane X) (d : Boundary X) : lineFamilyRank d.1 = 2`
- `lineFamilyRank_linePencil (hAP : IsAffinePlane X) (p : X) : lineFamilyRank (linePencil p) = 2`
- `lineFamilyRank_pair_concurrent {L Λ : Set X} (hconc : Concurrent L Λ) :`
  `lineFamilyRank ({L, Λ} : Set (Set X)) = 2`
- `lineFamilyRank_union_dirs (hAP : IsAffinePlane X) {v h : Boundary X} (hvh : v ≠ h) :`
  `lineFamilyRank (v.1 ∪ h.1) = 3`
- `lineFamilyRank_allLines (hAP : IsAffinePlane X) : lineFamilyRank (allLines X) = 3`
- `ternarEquiv_isDiagScale {R R' : Type u} {M : Ternar R} {M' : Ternar R'}`
  `(e : TernarEquiv M M') (h : M'.IsDiagScale) : M.IsDiagScale`
- `AffineBase.isDiagScale_iff_mem_hyperscaleTrace (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsDiagScale hAP ↔ (hAP.direction (B.isLine_diag hAP), line B.u (B.diunit hAP)) ∈`
  `hyperscaleTrace X`
- `hyperscaleTrace_cases (hAP : IsAffinePlane X) (hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) :`
  `(hyperscaleTraceRank X = (0, 0) ∧ hyperscaleTrace X = ∅) ∨`
  `(hyperscaleTraceRank X = (1, 1) ∧`
  `  ∃ (d : Boundary X) (L : Set X), IsLine L ∧ L ∉ d.1 ∧ hyperscaleTrace X = {(d, L)}) ∨`
  `(hyperscaleTraceRank X = (1, 2) ∧`
  `  ∃ (d : Boundary X) (p : X),`
  `    hyperscaleTrace X = {q | q.1 = d ∧ q.2 ∈ linePencil p ∧ q.2 ∉ d.1}) ∨`
  `(hyperscaleTraceRank X = (2, 1) ∧`
  `  ∃ (d : Boundary X) (L : Set X), L ∈ d.1 ∧ hyperscaleTrace X = {q | q.1 ≠ d ∧ q.2 = L}) ∨`
  `(hyperscaleTraceRank X = (2, 2) ∧ ∃ d : Boundary X, IsRelFun (hyperscaleTrace X) ∧`
  `  IsRelInj (hyperscaleTrace X) ∧ Prod.fst '' hyperscaleTrace X = {a | a ≠ d} ∧`
  `  Prod.snd '' hyperscaleTrace X = d.1) ∨`
  `(hyperscaleTraceRank X = (2, 2) ∧ ∃ (L Λ : Set X) (hL : IsLine L) (hΛ : IsLine Λ),`
  `  Concurrent L Λ ∧ hyperscaleTrace X = {(hAP.direction hL, Λ), (hAP.direction hΛ, L)}) ∨`
  `(hyperscaleTraceRank X = (2, 3) ∧ ∃ v h : Boundary X, v ≠ h ∧`
  `  hyperscaleTrace X = {q | (q.1 = h ∧ q.2 ∈ v.1) ∨ (q.1 = v ∧ q.2 ∈ h.1)}) ∨`
  `(hyperscaleTraceRank X = (2, 2) ∧ IsRelInvolution (hyperscaleFigure X) ∧`
  `  #(hyperscaleFigure X) = 10 ∧ #(Boundary X) = 10 ∧ ∃ p : X, hyperscaleTrace X =`
  `    {q | q.2 ∈ linePencil p ∧ ∃ d' : Boundary X, q.2 ∈ d'.1 ∧`
  `      (q.1, d') ∈ hyperscaleFigure X}) ∨`
  `(hyperscaleTraceRank X = (2, 3) ∧ IsRelInvolution (hyperscaleFigure X) ∧`
  `  #(hyperscaleFigure X) = 10 ∧ #(Boundary X) = 10 ∧ hyperscaleTrace X =`
  `    {q | ∃ d' : Boundary X, q.2 ∈ d'.1 ∧ (q.1, d') ∈ hyperscaleFigure X}) ∨`
  `(hyperscaleTraceRank X = (2, 3) ∧ hyperscaleTrace X = {q | IsLine q.2 ∧ q.2 ∉ q.1.1})`
  (Thm 33.6.36)
- `hasScaleTypeAtLeast_point_iff (hAP : IsAffinePlane X) :`
  `HasScaleTypeAtLeast X .point ↔`
  `∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocDot ∧ IsCoordinatizedBy hAP M`
  (Thm 33.6.39 `(•)`)
- `hasScaleTypeAtLeast_horiz_iff (hAP : IsAffinePlane X) :`
  `HasScaleTypeAtLeast X .horiz ↔`
  `∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M` (Thm 33.6.39 `(-)`)
- `hasScaleTypeAtLeast_diag_iff (hAP : IsAffinePlane X) :`
  `HasScaleTypeAtLeast X .diag ↔`
  `∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsAssocDot ∧ M.IsDiagScale ∧ IsCoordinatizedBy hAP M` (Thm 33.6.39 `(\)`)
- `hasScaleTypeAtLeast_twoPoints_iff (hAP : IsAffinePlane X) :`
  `HasScaleTypeAtLeast X .twoPoints ↔`
  `∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocDot ∧ IsCoordinatizedBy hAP M`
  (Thm 33.6.39 `(·.·)`)
- `hasScaleTypeAtLeast_grid_iff (hAP : IsAffinePlane X)`
  `(hSmall5 : ¬ IsLong X 5 → IsDesarguesian X) :`
  `HasScaleTypeAtLeast X .grid ↔`
  `∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M` (Thm 33.6.39 `(#)`)
- `hasScaleTypeAtLeast_desarg_iff (hAP : IsAffinePlane X) :`
  `HasScaleTypeAtLeast X .desarg ↔`
  `∃ (R : Type u) (M : Ternar R),`
  `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M` (Thm 33.6.39 `(⧄)`)

---

## 7. Affine Planes of Scale Type `(\)` — Part 1 (`DiagScale.lean`, §33.7: Def 33.7.1 – Prop 33.7.7)

### Definitions
- `Ternar.IsBackslashTernar (M : Ternar R) : Prop :=`
  `M.IsHorizScale ∧ M.IsDiagScale ∧ ¬ M.IsCorps` (Def 33.7.1)
- `Ternar.dotInv (M : Ternar R) (x : R) : R :=`
  `open Classical in if hx : x = M.zero then M.zero`
  `else Classical.choose (M.operations_properties.2.2.1.2.2 x hx M.one).2.exists` (§33.7)
- `Ternar.rSub (M : Ternar R) (x y : R) : R :=`
  `Classical.choose (M.operations_properties.1.2.1 y x).exists` (§33.7)
- `Ternar.backslashAlpha (M : Ternar R) (c x : R) : R :=`
  `M.dot (M.dit c (M.dot (M.dotInv c) (M.dotInv x))) (M.dotInv c)` (Prop 33.7.6)
- `Ternar.conjExp (M : Ternar R) (x c : R) : R :=`
  `M.plus c (M.lSub (M.dotInv x) (M.dotInv c))` (§33.7)

### Helpers & Propositions
- `Ternar.IsHorizScale.isLinear {M : Ternar R} (hHS : M.IsHorizScale) : M.IsLinear`
- `Ternar.IsHorizScale.isAssocDot {M : Ternar R} (hHS : M.IsHorizScale) : M.IsAssocDot`
- `Ternar.exists_third_of_isHorizScale_not_isCorps {M : Ternar R}`
  `(hHS : M.IsHorizScale) (hNC : ¬ M.IsCorps) : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one`
- `Ternar.IsBackslashTernar.isLinear {M : Ternar R} (h : M.IsBackslashTernar) : M.IsLinear`
- `Ternar.IsBackslashTernar.isAssocDot {M : Ternar R} (h : M.IsBackslashTernar) : M.IsAssocDot`
- `Ternar.IsBackslashTernar.isAssocDit {M : Ternar R} (h : M.IsBackslashTernar) : M.IsAssocDit`
- `Ternar.IsBackslashTernar.exists_third {M : Ternar R} (h : M.IsBackslashTernar) :`
  `∃ c : R, c ≠ M.zero ∧ c ≠ M.one`
- `Ternar.dotInv_zero (M : Ternar R) : M.dotInv M.zero = M.zero`
- `Ternar.dot_dotInv (M : Ternar R) {x : R} (hx : x ≠ M.zero) : M.dot x (M.dotInv x) = M.one`
- `Ternar.dotInv_ne_zero (M : Ternar R) {x : R} (hx : x ≠ M.zero) : M.dotInv x ≠ M.zero`
- `Ternar.IsAssocDot.dot_assoc {M : Ternar R} (hAD : M.IsAssocDot) (x y z : R) :`
  `M.dot (M.dot x y) z = M.dot x (M.dot y z)`
- `Ternar.dotInv_dot (M : Ternar R) (hAD : M.IsAssocDot) {x : R} (hx : x ≠ M.zero) :`
  `M.dot (M.dotInv x) x = M.one`
- `Ternar.dotInv_unique (M : Ternar R) {x y : R} (hx : x ≠ M.zero) (h : M.dot x y = M.one) :`
  `y = M.dotInv x`
- `Ternar.dotInv_one (M : Ternar R) : M.dotInv M.one = M.one`
- `Ternar.dotInv_dotInv (M : Ternar R) (hAD : M.IsAssocDot) (x : R) : M.dotInv (M.dotInv x) = x`
- `Ternar.dotInv_ne_one (M : Ternar R) (hAD : M.IsAssocDot) {x : R} (hx : x ≠ M.one) :`
  `M.dotInv x ≠ M.one`
- `Ternar.dot_ne_zero (M : Ternar R) {x y : R} (hx : x ≠ M.zero) (hy : y ≠ M.zero) :`
  `M.dot x y ≠ M.zero`
- `Ternar.dotInv_dot_mul (M : Ternar R) (hAD : M.IsAssocDot) (x y : R) :`
  `M.dotInv (M.dot x y) = M.dot (M.dotInv y) (M.dotInv x)`
- `Ternar.dot_left_cancel (M : Ternar R) {a x y : R} (ha : a ≠ M.zero)`
  `(h : M.dot a x = M.dot a y) : x = y`
- `Ternar.dot_right_cancel (M : Ternar R) {a x y : R} (ha : a ≠ M.zero)`
  `(h : M.dot x a = M.dot y a) : x = y`
- `Ternar.plus_left_cancel (M : Ternar R) {a x y : R} (h : M.plus a x = M.plus a y) : x = y`
- `Ternar.plus_right_cancel (M : Ternar R) {a x y : R} (h : M.plus x a = M.plus y a) : x = y`
- `Ternar.rSub_plus (M : Ternar R) (x y : R) : M.plus (M.rSub x y) y = x`
- `Ternar.rSub_unique (M : Ternar R) {x y z : R} (h : M.plus z y = x) : z = M.rSub x y`
- `Ternar.plus_rSub (M : Ternar R) (x y : R) : M.rSub (M.plus x y) y = x`
- `hasExactScaleType_diag_iff (hAP : IsAffinePlane X)`
  `(hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) :`
  `(∃ d : Boundary X, IsRelFun (hyperscaleTrace X) ∧ IsRelInj (hyperscaleTrace X) ∧`
  `  Prod.fst '' hyperscaleTrace X = {a | a ≠ d} ∧ Prod.snd '' hyperscaleTrace X = d.1) ↔`
  `∃ (R : Type u) (M : Ternar R), M.IsBackslashTernar ∧ IsCoordinatizedBy hAP M` (Prop 33.7.2)
- `hyperscaleTrace_ternarPlane_of_isBackslash {R : Type u} {M : Ternar R}`
  `(hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :`
  `let hAP := (TernarPlane.ternarPlane_isAffinePlane M hB.exists_third).1`
  `hyperscaleTrace (TernarPlane M) =`
  `{q | ∃ x : R, q = (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv x) M.zero),`
  `  TernarPlane.vertLine M x)}` (Prop 33.7.3)
- `isBackslash_identities {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :`
  `(∀ a b c x : R, M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x (M.dit a c)) b)) =`
  `  M.plus (M.dot (M.dit c x) a) (M.lSub (M.dot c a) (M.plus c b))) ∧`
  `(∀ c b x : R, M.plus c (M.lSub (M.dot x c) (M.plus x b)) = M.plus (M.dit c x) b) ∧`
  `(∀ c : R, c ≠ M.zero → c ≠ M.one → M.plus c (M.dotInv c) = M.one ∧ M.dit c (M.dotInv c) =`
  `  M.zero) ∧`
  `(∀ c : R, M.dit (M.dit c (M.dotInv c)) c = c ∧`
  `  M.dit (M.dit (M.dotInv c) c) (M.dotInv c) = M.dotInv c) ∧`
  `(∀ a b : R, M.plus M.one a = M.plus a M.one ∧`
  `  M.plus (M.plus a b) M.one = M.plus a (M.plus b M.one)) ∧`
  `(∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ b : R, M.plus c (M.plus (M.dotInv c) b) =`
  `  M.plus M.one b) ∧`
  `(∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ α b x : R,`
  `  M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x α) b)) =`
  `  M.plus (M.dot (M.dit c x) (M.dit α (M.dotInv c)))`
  `    (M.lSub (M.dotInv c) (M.plus (M.dot (M.dotInv c) α) b))) ∧`
  `(∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ p : R,`
  `  M.dot c (M.dit (M.dot c p) (M.dotInv c)) = M.plus c (M.lSub p (M.dotInv c)))` (Prop 33.7.4)
- `Ternar.backslashAlpha_spec {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :`
  `Function.Bijective (M.backslashAlpha c) ∧`
  `M.backslashAlpha c M.zero = M.one ∧`
  `(∀ x y : R, M.backslashAlpha c (M.dot x y) =`
  `  M.dit (M.backslashAlpha c x) (M.backslashAlpha c y)) ∧`
  `(∀ x : R, M.backslashAlpha c x = M.dit (M.dot (M.dit c (M.dotInv x)) (M.dotInv c)) c) ∧`
  `(∀ x : R, M.backslashAlpha c x = M.dot c (M.dit (M.dot (M.dotInv x) c) (M.dotInv c))) ∧`
  `(∀ x : R, M.backslashAlpha c x =`
  `  M.dit (M.dotInv c) (M.dot c (M.dit (M.dotInv x) (M.dotInv c))))` (Prop 33.7.6)
- `Ternar.conjExp_spec {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :`
  `(∀ x : R, M.conjExp x c = M.dot c (M.dit (M.dot c (M.dotInv x)) (M.dotInv c))) ∧`
  `(∀ x y : R, M.conjExp (M.dot x y) c = M.dit (M.conjExp x c) (M.conjExp y c) ∧`
  `  M.conjExp (M.dit x y) c = M.dot (M.conjExp x c) (M.conjExp y c)) ∧`
  `(∀ x : R, M.conjExp (M.conjExp x c) (M.dotInv c) = x ∧`
  `  M.dotInv (M.conjExp x c) = M.conjExp (M.dotInv x) c) ∧`
  `(∀ x : R, x ≠ M.zero → x ≠ M.one → M.plus x c = M.plus c (M.conjExp x (M.dotInv c))) ∧`
  `(∀ x : R, x ≠ M.zero → x ≠ M.one →`
  `  M.plus (M.conjExp x c) c = M.plus c x ∧ M.conjExp x c = M.rSub (M.plus c x) c) ∧`
  `(M.conjExp c c = c ∧ M.conjExp c (M.dotInv c) = c)` (Prop 33.7.7)

---

## 8. Affine Planes of Scale Type `(\)` — Part 2
(`DiagScalePowers.lean`, §33.7: Prop 33.7.8 – 33.7.13)

### Definitions
- `Ternar.dotPow (M : Ternar R) (x : R) : ℕ → R` (`0 => M.one`, `n + 1 => M.dot (M.dotPow x n) x`)
- `Ternar.ditPow (M : Ternar R) (x : R) : ℕ → R` (`0 => M.zero`, `n + 1 => M.dit (M.ditPow x n) x`)

### Lemmas & Theorems
- `Ternar.dotPow_zero (M : Ternar R) (x : R) : M.dotPow x 0 = M.one`
- `Ternar.dotPow_succ (M : Ternar R) (x : R) (n : ℕ) : M.dotPow x (n + 1) = M.dot (M.dotPow x n) x`
- `Ternar.dotPow_one (M : Ternar R) (x : R) : M.dotPow x 1 = x`
- `Ternar.dotPow_one_base (M : Ternar R) : ∀ n : ℕ, M.dotPow M.one n = M.one`
- `Ternar.dotPow_zero_base (M : Ternar R) : ∀ {n : ℕ}, 0 < n → M.dotPow M.zero n = M.zero`
- `Ternar.dotPow_add (M : Ternar R) (hAD : M.IsAssocDot) (x : R) (m : ℕ) :`
  `∀ n : ℕ, M.dotPow x (m + n) = M.dot (M.dotPow x m) (M.dotPow x n)`
- `Ternar.dotPow_comm_base (M : Ternar R) (hAD : M.IsAssocDot) (x : R) (n : ℕ) :`
  `M.dot x (M.dotPow x n) = M.dot (M.dotPow x n) x`
- `Ternar.dotPow_mul (M : Ternar R) (hAD : M.IsAssocDot) (x : R) (m : ℕ) :`
  `∀ n : ℕ, M.dotPow (M.dotPow x m) n = M.dotPow x (m * n)`
- `Ternar.dotPow_ne_zero (M : Ternar R) {x : R} (hx : x ≠ M.zero) : ∀ n : ℕ, M.dotPow x n ≠ M.zero`
- `Ternar.dotPow_dot_comm (M : Ternar R) (hAD : M.IsAssocDot) {x y : R}`
  `(hxy : M.dot x y = M.dot y x) :`
  `∀ n : ℕ, M.dotPow (M.dot x y) n = M.dot (M.dotPow x n) (M.dotPow y n)`
- `Ternar.dotInv_dotPow (M : Ternar R) (hAD : M.IsAssocDot) (x : R) :`
  `∀ n : ℕ, M.dotInv (M.dotPow x n) = M.dotPow (M.dotInv x) n`
- `Ternar.ditPow_zero (M : Ternar R) (x : R) : M.ditPow x 0 = M.zero`
- `Ternar.ditPow_succ (M : Ternar R) (x : R) (n : ℕ) : M.ditPow x (n + 1) = M.dit (M.ditPow x n) x`
- `Ternar.ditPow_one (M : Ternar R) (x : R) : M.ditPow x 1 = x`
- `Ternar.ditPow_zero_base (M : Ternar R) : ∀ n : ℕ, M.ditPow M.zero n = M.zero`
- `Ternar.ditPow_one_base (M : Ternar R) : ∀ {n : ℕ}, 0 < n → M.ditPow M.one n = M.one`
- `Ternar.ditPow_add (M : Ternar R) (hADit : M.IsAssocDit) (x : R) (m : ℕ) :`
  `∀ n : ℕ, M.ditPow x (m + n) = M.dit (M.ditPow x m) (M.ditPow x n)`
- `Ternar.ditPow_mul (M : Ternar R) (hADit : M.IsAssocDit) (x : R) (m : ℕ) :`
  `∀ n : ℕ, M.ditPow (M.ditPow x m) n = M.ditPow x (m * n)`
- `Ternar.conjExp_zero {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) : M.conjExp M.zero c = M.one`
- `Ternar.conjExp_one {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) : M.conjExp M.one c = M.zero`
- `Ternar.conjExp_dotPow {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) (x : R) :`
  `∀ n : ℕ, M.conjExp (M.dotPow x n) c = M.ditPow (M.conjExp x c) n`
- `Ternar.conjExp_ditPow {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) (x : R) :`
  `∀ n : ℕ, M.conjExp (M.ditPow x n) c = M.dotPow (M.conjExp x c) n`
- `Ternar.dotPow_succ_eq_dit {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) (n : ℕ) :`
  `M.dotPow c (n + 1) =`
  `M.dit c (M.dot (M.dit (M.dot (M.dit (M.dotInv c) (M.dotPow c n)) c) (M.dotInv c))`
  `  (M.dotInv c))` (Prop 33.7.8)
- `Ternar.dotPow_ditPow_cancel {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `(hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :`
  `∀ n : ℕ, 0 < n → ∀ c : R, M.dotPow (M.ditPow c n) n = c ∧ M.ditPow (M.dotPow c n) n = c`
  (Prop 33.7.9)
- `Ternar.IsBackslashTernar.infinite {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) : Infinite R`
  (Cor 33.7.10)
- `Ternar.isCorps_and_commDot_of_finite_isHorizScale_isDiagScale [Finite R] {M : Ternar R}`
  `(hHS : M.IsHorizScale) (hDS : M.IsDiagScale)`
  `(hTF : ¬ M.IsCorps → ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :`
  `M.IsCorps ∧ IsCommOp M.dot` (Cor 33.7.11)
- `Ternar.conjExp_frac_and_sq_ne {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `(hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one)`
  `{c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :`
  `(∀ n m : ℕ, 0 < n → 0 < m → n ≠ m →`
  `  let cnm := M.ditPow (M.dotPow c n) m`
  `  let cmn := M.ditPow (M.dotPow c m) n`
  `  M.conjExp cnm (M.dotInv c) = cmn ∧ M.conjExp cnm c = cmn ∧ cmn ≠ cnm ∧`
  `  M.plus cnm c = M.plus c cmn) ∧ M.dot c c ≠ M.dit c c` (Prop 33.7.13)

---

## 9. Affine Planes of Scale Type `(\)` — Part 3
(`DiagScaleLoop.lean`, §33.7: Prop 33.7.14 – Thm 33.7.19)

- `isBackslash_negOne_props {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :`
  `let n1 := M.lSub M.one M.zero`
  `(M.plus n1 M.one = M.zero ∧ M.plus M.one n1 = M.zero) ∧`
  `(∀ x y : R, M.plus (M.plus x y) n1 = M.plus x (M.plus y n1)) ∧`
  `(∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ x : R,`
  `  M.lSub c x = M.plus (M.plus (M.dotInv c) x) n1 ∧`
  `  M.lSub c x = M.plus (M.dotInv c) (M.plus x n1)) ∧`
  `(∀ c : R, c ≠ M.zero → c ≠ M.one → M.plus c n1 = M.lSub (M.dotInv c) M.zero) ∧`
  `(∀ a c : R, a ≠ M.zero → a ≠ M.one → c ≠ M.zero → c ≠ M.one →`
  `  M.conjExp a c = M.plus c (M.plus a (M.lSub c M.zero))) ∧`
  `(∀ x : R, M.lSub M.one x = M.plus x n1)` (Prop 33.7.14)
- `isBackslash_plus_lcc_and_aut {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :`
  `(∀ a b c : R, M.plus c (M.plus a b) =`
  `  M.plus (M.plus c (M.plus a (M.lSub c M.zero))) (M.plus c b)) ∧`
  `(∀ a c : R, a ≠ M.zero → a ≠ M.one → c ≠ M.zero → c ≠ M.one → ∀ b : R,`
  `  M.plus c (M.plus a b) = M.plus (M.conjExp a c) (M.plus c b)) ∧`
  `(∀ a b : R, a ≠ M.zero → a ≠ M.one → b ≠ M.zero → b ≠ M.one → ∀ x : R,`
  `  M.conjExp (M.conjExp x a) b = M.rSub (M.plus b (M.plus a x)) (M.plus b a)) ∧`
  `(∀ a b : R, a ≠ M.zero → a ≠ M.one → b ≠ M.zero → b ≠ M.one →`
  `  ∃ ψ : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `    ∀ p : TernarPlane M,`
  `      ψ p = (M.rSub (M.plus b (M.plus a p.1)) (M.plus b a), M.plus b (M.plus a p.2)))`
  (Prop 33.7.15)
- `isBackslash_plus_loop_props {M : Ternar R} (hB : M.IsBackslashTernar)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `(hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :`
  `IsLCCOp M.plus ∧`
  `{x : R | ∀ a : R, M.plus x a = M.plus a x} = {M.zero, M.one} ∧`
  `(leftNucleus M.plus = middleNucleus M.plus ∧`
  `  leftNucleus M.plus ⊆ rightNucleus M.plus ∧ rightNucleus M.plus = {M.zero, M.one}) ∧`
  `M.plus M.one M.one = M.zero ∧`
  `(IsLeftInversiveOp M.plus ↔ M.one ∈ leftNucleus M.plus) ∧`
  `(¬ IsRCCOp M.plus ∧ ¬ IsReversiveOp M.plus M.zero ∧ ¬ IsInversiveOp M.plus)` (Prop 33.7.16)
- `isCorps_tfae_of_isHorizScale_isDiagScale {M : Ternar R}`
  `(hHS : M.IsHorizScale) (hDS : M.IsDiagScale)`
  `(hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))`
  `(hTF : ¬ M.IsCorps → ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :`
  `List.TFAE` (1-based) (Thm 33.7.19):
  1. `M.IsCorps`
  2. `IsCommOp M.plus`
  3. `M.IsAssocPlus`
  4. `IsInversiveOp M.plus`
  5. `IsReversiveOp M.plus M.zero`
  6. `IsRCCOp M.plus`
-/
