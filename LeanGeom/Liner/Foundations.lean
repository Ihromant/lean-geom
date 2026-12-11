import LeanGeom.Liner.Foundations.Basic
import LeanGeom.Liner.Foundations.Flat
import LeanGeom.Liner.Foundations.Morphisms
import LeanGeom.Liner.Foundations.Exchange
import LeanGeom.Liner.Foundations.Rank
import LeanGeom.Liner.Foundations.RelRank
import LeanGeom.Liner.Foundations.Independence
import LeanGeom.Liner.Foundations.FlatFunRank

/-!
# Foundations of Liner Geometry (Chapters 1–2, §1.1–2.6)

Barrel module re-exporting `LeanGeom.Liner.Foundations.*`.
`Liner` is at root level; all other declarations live in `namespace Liner`
with `{X : Type u} [Liner X]` unless noted otherwise.

## `Basic` (§1.1–1.2)
- `class Liner (X : Type u)` (Def 1.1.1):
  `L : X → X → X → Prop`, `identity : L x y x → x = y`,
  `refl : L x x y ∧ L x y y`,
  `exchange : L a x b → L a y b → x ≠ y → L x a y ∧ L x b y`
- `refl_left (x y : X) : L x x y`, `refl_right (x y : X) : L x y y`
- `perm_of_distinct {x y z} (hxy hxz hyz) (h : L x y z) :`
  `L x z y ∧ L y x z ∧ L y z x ∧ L z x y ∧ L z y x` (Prop 1.1.3)
- `ofWeakExchange {Y} (L) (hIL) (hRL) (hEL') : Liner Y` (Ex 1.1.4)
- `symm_iff (x y z : X) : L x y z ↔ L z y x` (Cor 1.1.5)
- `instSubliner (Y : Set X) : Liner Y` (Ex 1.1.6, Def 1.1.8)
- `line (a b : X) : Set X := {x | L a x b}` (Def 1.2.1)
- `line_self (x) : line x x = {x}` (Thm 1.2.2 (1))
- `pair_subset_line (x y) : ({x, y} : Set X) ⊆ line x y` (Thm 1.2.2 (2a))
- `line_comm (x y) : line x y = line y x` (Thm 1.2.2 (2b))
- `line_subset_of_mem {x y u v} (hu : u ∈ line x y) (hv : v ∈ line x y) (huv : u ≠ v) :`
  `line x y ⊆ line u v`
- `line_eq_of_mem {x y u v} (hu : u ∈ line x y) (hv : v ∈ line x y) (huv : u ≠ v) :`
  `line u v = line x y` (Thm 1.2.2 (3))
- `IsLine (S : Set X) : Prop := ∃ x y, x ≠ y ∧ S = line x y` (Def 1.2.3)
- `LineFinite (X) : Prop := ∀ S, IsLine S → S.Finite` (Def 1.2.4)
- `IsLong (X) (κ : Cardinal.{u}) : Prop := ∀ S, IsLine S → κ ≤ #S` (Def 1.2.6)
- `Concurrent (S T : Set X) : Prop := IsLine S ∧ IsLine T ∧ ∃! x, x ∈ S ∩ T` (Def 1.2.8)
- `Collinear (s : Set X) : Prop := ∃ S, IsLine S ∧ s ⊆ S` (Def 1.2.9)
- `lines_axioms` (Thm 1.2.10, forward):
  `(∀ x y, x ≠ y → ∃! S, IsLine S ∧ x ∈ S ∧ y ∈ S) ∧`
  `(∀ S, IsLine S → ∃ x y, x ≠ y ∧ x ∈ S ∧ y ∈ S) ∧`
  `(∀ x y z, L x y z ↔ (x = z → y = x) ∧ (x ≠ z → ∃ S, IsLine S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S))`
- `ofLineFamily {Y} (ℒ : Set (Set Y)) (hL1) (hL2) : Liner Y` (Thm 1.2.10, converse)
- `ofLineFamily_line_eq (ℒ) (hL1) (hL2) {S} (hS : S ∈ ℒ) {a b} (ha hb hab) :`
  `@line Y (ofLineFamily ℒ hL1 hL2) a b = S` (Lem 1.2.11)
- `ofLineFamily_isLine_iff (ℒ) (hL1) (hL2) (S : Set Y) :`
  `@IsLine Y (ofLineFamily ℒ hL1 hL2) S ↔ S ∈ ℒ` (Thm 1.2.10, converse)

## `Flat` (§1.3–1.5)
- `IsClosed (A : Set X) : Prop :=`
  `∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d →`
  `line a b ≠ line c d → line a b ∩ line c d ⊆ A` (Def 1.3.1)
- `isClosed_of_mk_le_three {A} (hA : #A ≤ 3) : IsClosed A` (Ex 1.3.2)
- `isClosed_sInter {𝒞} (h : ∀ C ∈ 𝒞, IsClosed C) : IsClosed (⋂₀ 𝒞)` (Ex 1.3.3)
- `closure (A : Set X) : Set X := ⋂₀ {C | IsClosed C ∧ A ⊆ C}` (Def 1.3.4)
- `IsDense (D : Set X) : Prop := closure D = Set.univ` (Def 1.3.6)
- `density (X) : Cardinal.{u} := sInf {κ | ∃ D, IsDense D ∧ #D = κ}` (Def 1.3.8)
- `IsFlat (A : Set X) : Prop := ∀ x ∈ A, ∀ y ∈ A, line x y ⊆ A` (Def 1.4.1)
- `isFlat_of_isLine {S} (hS : IsLine S) : IsFlat S` (Prop 1.4.2)
- `isClosed_of_isFlat {F} (hF : IsFlat F) : IsClosed F`
- `exists_subset_of_subset_biUnion_flats {A} (hA : IsFlat A) {ℱ : Finset (Set X)}`
  `(hℱne : ℱ.Nonempty) (hℱ : ∀ F ∈ ℱ, IsFlat F) (hcov : A ⊆ ⋃ F ∈ ℱ, F)`
  `(hLong : IsLong X ((ℱ.card + 1 : ℕ) : Cardinal.{u})) : ∃ F ∈ ℱ, A ⊆ F` (Prop 1.4.3)
- `IsHyperplane (A B : Set X) : Prop :=`
  `IsFlat A ∧ IsFlat B ∧ A ⊂ B ∧ ∀ C, IsFlat C → A ⊆ C → C ⊆ B → C = A ∨ C = B` (Def 1.4.4)
- `isFlat_sInter {ℱ} (h : ∀ F ∈ ℱ, IsFlat F) : IsFlat (⋂₀ ℱ)`
- `flatHull (A : Set X) : Set X := ⋂₀ {F | IsFlat F ∧ A ⊆ F}` (§1.5)
- `subset_flatHull (A) : A ⊆ flatHull A`, `isFlat_flatHull (A) : IsFlat (flatHull A)`
- `flatHull_minimal {A F} (hF : IsFlat F) (hAF : A ⊆ F) : flatHull A ⊆ F`
- `flatHull_mono {A B} (h : A ⊆ B) : flatHull A ⊆ flatHull B`
- `flatHull_eq_self {A} (hA : IsFlat A) : flatHull A = A`
- `flatHull_flatHull (A) : flatHull (flatHull A) = flatHull A`
- `flatHull_union_flatHull_left (A B) : flatHull (flatHull A ∪ B) = flatHull (A ∪ B)`
- `flatHull_union_flatHull_right (A B) : flatHull (A ∪ flatHull B) = flatHull (A ∪ B)`
- `flatHull_insert_flatHull (A) (x) : flatHull (insert x (flatHull A)) = flatHull (insert x A)`
- `isFlat_empty : IsFlat (∅ : Set X)`, `flatHull_empty : flatHull (∅ : Set X) = ∅`
- `isFlat_singleton (x) : IsFlat ({x} : Set X)`, `flatHull_singleton (x) : flatHull {x} = {x}`
- `flatHull_pair (x y) : flatHull ({x, y} : Set X) = line x y`
- `closure_subset_flatHull_subset {A B} (hAB : A ⊆ B) :`
  `closure A ⊆ flatHull A ∧ flatHull A ⊆ flatHull B` (Ex 1.5.1)
- `mem_flatHull_iff_exists_finset {A} {x} :`
  `x ∈ flatHull A ↔ ∃ F : Finset X, (F : Set X) ⊆ A ∧ x ∈ flatHull (F : Set X)` (Prop 1.5.2)
- `lineUnion (S T : Set X) : Set X := ⋃ s ∈ S, ⋃ t ∈ T, line s t`
- `flatIter (A : Set X) : ℕ → Set X` (`0 ↦ A`, `n + 1 ↦ lineUnion (flatIter A n) (flatIter A n)`)
- `flatIter_subset_succ (A) (n) : flatIter A n ⊆ flatIter A (n + 1)`
- `flatIter_mono (A) {m n} (h : m ≤ n) : flatIter A m ⊆ flatIter A n`
- `flatHull_eq_iUnion_flatIter (A) : flatHull A = ⋃ n : ℕ, flatIter A n` (Ex 1.5.3)

## `Morphisms` (§1.6–1.7, `{Y : Type v} [Liner Y]`)
- `IsFlatRel (R : Set (X × Y)) : Prop :=`
  `(∀ A, IsFlat A → IsFlat {y | ∃ x ∈ A, (x, y) ∈ R}) ∧`
  `(∀ B, IsFlat B → IsFlat {x | ∃ y ∈ B, (x, y) ∈ R})` (Def 1.6.1)
- `IsFlatFun (f : X → Y) : Prop :=`
  `(∀ A, IsFlat A → IsFlat (f '' A)) ∧ (∀ B, IsFlat B → IsFlat (f ⁻¹' B))`
- `isFlatRel_iff_of_injective_rel {F : Set (X × Y)} (hfun) (hinj) :`
  `IsFlatRel F ↔ IsFlat (Prod.fst '' F) ∧`
  `∀ L, IsLine L → L ⊆ Prod.fst '' F → IsLine {y | ∃ x ∈ L, (x, y) ∈ F}` (Prop 1.6.2)
- `isFlatRel_of_line_bijection {F : Set (X × Y)} (hfun) (hinj)`
  `(hdom : IsLine (Prod.fst '' F)) (hrng : IsLine (Prod.snd '' F)) : IsFlatRel F` (Cor 1.6.3)
- `isFlatFun_tfae_of_bijective {f : X → Y} (hf : Function.Bijective f) : List.TFAE` (Thm 1.6.4):
  1. `IsFlatFun f`
  2. `∀ x y z, L (f x) (f y) (f z) ↔ L x y z`
  3. `∀ S, IsLine S → IsLine (f '' S)`
  4. `∀ T, IsLine T → IsLine (f ⁻¹' T)`
- `structure LinerHom X Y`: `toFun : X → Y`, `map_L : L x y z → L (toFun x) (toFun y) (toFun z)`
- `structure LinerEquiv X Y extends X ≃ Y`: `map_L_iff : L (toFun x) (toFun y) (toFun z) ↔ L x y z`
  - `LinerEquiv.symm`, `injective`, `surjective`, `apply_symm_apply`, `image_symm_image`,
    `forall_pt`, `exists_pt`, `forall_set`, `exists_set`, `mem_line_iff`, `image_line`,
    `image_lineUnion`, `isFlat_image_iff`, `isLine_image_iff`,
    `inter_line_eq_empty_iff`, `inter_line_nonempty_iff`
- `image_flatHull (e : LinerEquiv X Y) (A : Set X) : e '' flatHull A = flatHull (e '' A)`
  (Prop 1.6.5)
- `IsLineBijection (R : Set (X × X)) : Prop` (Def 1.6.6),
  `IsTrivialBijection (R : Set (X × X)) : Prop` (Def 1.6.7)
- `InLineBijectionMonoid (R : Set (X × X)) : Prop :=`
  `IsLineBijection R ∨ IsTrivialBijection R ∨ R = {p | p.1 = p.2}`
- `inLineBijectionMonoid_inv {R} (hR : InLineBijectionMonoid R) :`
  `InLineBijectionMonoid {p | (p.2, p.1) ∈ R}` (Ex 1.6.8)
- `structure LinerObj`, `instCategoryLinerObj : CategoryTheory.Category LinerObj.{u}` (§1.7)
- `IsRigid (X) : Prop := Subsingleton (LinerEquiv X X)` (Def 1.7.1)

## `Exchange` (§2.1)
- `HasExchange (X) : Prop :=`
  `∀ A, IsFlat A → ∀ x ∉ A, ∀ y ∈ flatHull (insert x A), y ∉ A → x ∈ flatHull (insert y A)`
  (Def 2.1.1)
- `flatHull_insert_eq_of_exchange (hX : HasExchange X) (A) (x y)`
  `(hy : y ∈ flatHull (insert x A)) (hyA : y ∉ flatHull A) :`
  `flatHull (insert x A) = flatHull (insert y A)` (Ex 2.1.3)
- `HasKExchange (X) (κ : Cardinal.{u}) : Prop :=`
  `∀ A, #A < κ → ∀ x y, y ∈ flatHull (insert x A) → y ∉ flatHull A → x ∈ flatHull (insert y A)`
  (Def 2.1.4)
- `hasKExchange_mono {κ₁ κ₂} (h : κ₁ ≤ κ₂) (hX : HasKExchange X κ₂) : HasKExchange X κ₁`
- `hasKExchange_of_hasExchange (hX : HasExchange X) (κ) : HasKExchange X κ`
- `hasKExchange_two : HasKExchange X 2` (Ex 2.1.5)
- `hasExchange_iff_forall_nat_kExchange :`
  `HasExchange X ↔ ∀ n : ℕ, HasKExchange X (n : Cardinal.{u})` (Prop 2.1.6)
- `hasKExchange_iff_of_equiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (κ) :`
  `HasKExchange X κ ↔ HasKExchange Y κ` (Ex 2.1.8)

## `Rank` (§2.2–2.3)
- `rank (A : Set X) : Cardinal.{u} := sInf {κ | ∃ B, A ⊆ flatHull B ∧ #B = κ}` (Def 2.2.1)
- `rank_le_mk_of_subset_flatHull {A B} (h : A ⊆ flatHull B) : rank A ≤ #B`
- `rank_le_mk (A) : rank A ≤ #A`
- `exists_set_mk_eq_rank (A) : ∃ B, A ⊆ flatHull B ∧ #B = rank A`
- `rank_mono {A B} (h : A ⊆ B) : rank A ≤ rank B`, `rank_flatHull (A) : rank (flatHull A) = rank A`
- `rank_empty : rank (∅ : Set X) = 0`, `rank_singleton (x) : rank ({x} : Set X) = 1`
- `rank_ne_zero_of_nonempty {A} (hA : A.Nonempty) : rank A ≠ 0`
- `mk_diff_singleton_lt {S} {x} (hx : x ∈ S) (hfin : S.Finite) : #(S \ {x} : Set X) < #S`
- `mk_sdiff_singleton_eq {S} {x} {n : ℕ} (hx : x ∈ S) (hS : #S = n + 1) : #(S \ {x} : Set X) = n`
- `cardPred (κ : Cardinal.{u}) : WithBot Cardinal.{u}`, `cardPred_nat_succ`,
  `cardPred_of_aleph0_le`, `cardPred_add`, `dimAdd`, `cardPred_add_eq_dimAdd`
- `dim (A : Set X) : WithBot Cardinal.{u} := cardPred (rank A)` (Def 2.2.2)
  - `dim_empty : dim (∅ : Set X) = ⊥`, `dim_singleton (x) : dim ({x} : Set X) = (0 : Cardinal.{u})`
- `exists_subset_mk_eq_rank_of_lt_aleph0 {κ} (hX : HasKExchange X κ) {A} (hA : rank A ≤ κ)`
  `(hfin : rank A < ℵ₀) : ∃ A' ⊆ A, #A' = rank A ∧ A ⊆ flatHull A'` (Claim 2.2.4)
- `exists_subset_mk_eq_rank {κ} (hX : HasKExchange X κ) {A} (hA : rank A ≤ κ) :`
  `∃ A' ⊆ A, #A' = rank A ∧ A ⊆ flatHull A'` (Prop 2.2.3)
- `exists_subsets_mk_eq_rank_union_of_lt_aleph0 {κ} (hX : HasKExchange X κ) {A B}`
  `(hAB : rank (A ∪ B) ≤ κ) (hfin : rank (A ∪ B) < ℵ₀) :`
  `∃ A' B', A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧ A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧`
  `#(A' ∪ B' : Set X) = rank (A ∪ B)` (Claim 2.2.8)
- `exists_subsets_mk_eq_rank_union {κ} (hX : HasKExchange X κ) {A B} (hAB : rank (A ∪ B) ≤ κ) :`
  `∃ A' B', A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧ A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧`
  `#(A' ∪ B' : Set X) = rank (A ∪ B)` (Prop 2.2.7)
- `isLine_iff_isFlat_and_rank_eq_two (S) : IsLine S ↔ IsFlat S ∧ rank S = 2` (Prop 2.2.10)
- `IsPlane (P : Set X) : Prop := IsFlat P ∧ rank P = 3` (Def 2.2.11)
- `IsPlaneLiner (X) : Prop := rank (Set.univ : Set X) = 3` (Def 2.2.11)
- `isPlane_flatHull_insert {S} (hS : IsLine S) {x} (hx : x ∉ S) : IsPlane (flatHull (insert x S))`
  (Prop 2.2.12)
- `Coplanar (S T : Set X) : Prop := IsLine S ∧ IsLine T ∧ rank (S ∪ T) ≤ 3` (Def 2.2.13)
- `Skew (S T : Set X) : Prop := IsLine S ∧ IsLine T ∧ rank (S ∪ T) = 4` (Def 2.2.13)
- `disjoint_of_skew {S T} (h : Skew S T) : Disjoint S T` (Ex 2.2.14)
- `IsRanked (X) : Prop :=`
  `∀ A B, IsFlat A → IsFlat B → A ⊆ B → rank A = rank B → rank A < ℵ₀ → A = B` (Def 2.3.1)
- `IsKRanked (X) (κ : Cardinal.{u}) : Prop :=`
  `∀ A B, IsFlat A → IsFlat B → A ⊆ B → rank A = rank B → rank A < ℵ₀ → rank A ≤ κ → A = B`
  (Def 2.3.3)
- `isKRanked_mono {κ₁ κ₂} (h : κ₁ ≤ κ₂) (hX : IsKRanked X κ₂) : IsKRanked X κ₁`
- `cardinal_le_nat_of_lt_succ {c} {k : ℕ} (h : c < k + 1) : c ≤ k`
- `cardinal_add_one_le_of_lt {a b} (hfin : a < ℵ₀) (h : a < b) : a + 1 ≤ b`
- `isKRanked_iff_hasKExchange_nat (n : ℕ) : IsKRanked X n ↔ HasKExchange X n`
- `isKRanked_iff_hasKExchange (κ) : IsKRanked X κ ↔ HasKExchange X κ` (Thm 2.3.5)
- `isKRanked_two : IsKRanked X 2` (Ex 2.3.4)
- `isRanked_iff_hasExchange : IsRanked X ↔ HasExchange X` (Cor 2.3.6)
- `isPlane_iff_exists_triple (h3 : IsKRanked X 3) (P) :`
  `IsPlane P ↔ ∃ x y z, x ≠ y ∧ z ∉ line x y ∧ P = flatHull ({x, y, z} : Set X)` (Prop 2.3.7 (1))
- `plane_eq_flatHull_triple (h3 : IsKRanked X 3) {P} (hP : IsPlane P) {x y z}`
  `(hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hz : z ∈ P) (hzxy : z ∉ line x y) :`
  `P = flatHull ({x, y, z} : Set X)` (Prop 2.3.7 (2))
- `isKRanked_three_iff_planes :`
  `IsKRanked X 3 ↔ ∀ P, IsPlane P → ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z ∈ P, z ∉ line x y →`
  `P = flatHull ({x, y, z} : Set X)` (Ex 2.3.8)
- `LinerEquiv.rank_image {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (A) : rank (e '' A) = rank A`
- `LinerEquiv.isPlane_image_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (P) :`
  `IsPlane (e '' P) ↔ IsPlane P`

## `RelRank` (§2.4)
- `relRank (B A : Set X) : Cardinal.{u} := sInf {κ | ∃ C, A ⊆ flatHull (B ∪ C) ∧ #C = κ}`
  (Def 2.4.1)
- `codim (B A : Set X) : Cardinal.{u} := relRank B A` (Def 2.4.1, `abbrev`)
- `relRank_empty_eq_rank (A) : relRank ∅ A = rank A`
- `relRank_le_mk_of_subset {B A C} (h : A ⊆ flatHull (B ∪ C)) : relRank B A ≤ #C`
- `exists_set_mk_eq_relRank (B A) : ∃ C, A ⊆ flatHull (B ∪ C) ∧ #C = relRank B A`
- `relRank_mono {A B C D} (hAB : A ⊆ B) (hDC : D ⊆ C) : relRank C A ≤ relRank D B` (Ex 2.4.2)
- `relRank_flatHull_left (B A) : relRank (flatHull B) A = relRank B A`
- `relRank_flatHull_right (B A) : relRank B (flatHull A) = relRank B A`
- `exists_set_mk_eq_relRank_disjoint (B A) :`
  `∃ C, C ⊆ (flatHull B)ᶜ ∧ A ⊆ flatHull (B ∪ C) ∧ #C = relRank B A`
- `exists_subsets_mk_eq_rank_and_relRank_of_lt_aleph0 {κ} (hX : HasKExchange X κ) {A B}`
  `(hAB : rank (A ∪ B) ≤ κ) (hfin : relRank A B < ℵ₀) :`
  `∃ A' B', A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧ A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧`
  `#(A' ∪ B' : Set X) = rank (A ∪ B) ∧ #B' = relRank A B` (Claim 2.4.4)
- `exists_subsets_mk_eq_rank_and_relRank {κ} (hX : HasKExchange X κ) {A B}`
  `(hAB : rank (A ∪ B) ≤ κ) :`
  `∃ A' B', A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧ A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧`
  `#(A' ∪ B' : Set X) = rank (A ∪ B) ∧ #B' = relRank A B` (Prop 2.4.3)

## `Independence` (§2.5)
- `IsIndependent (A : Set X) : Prop := ∀ a ∈ A, a ∉ flatHull (A \ {a})` (Def 2.5.1)
- `IsRelIndependent (B A : Set X) : Prop := ∀ a ∈ A, a ∉ flatHull (B ∪ (A \ {a}))` (Def 2.5.6)
- `isIndependent_iff_relIndependent_empty (A) : IsIndependent A ↔ IsRelIndependent ∅ A`
- `isRelIndependent_subset {B A₁ A₂} (h : IsRelIndependent B A₂) (hsub : A₁ ⊆ A₂) :`
  `IsRelIndependent B A₁` (Ex 2.5.2)
- `isIndependent_subliner {Y : Set X} {A : Set Y} (hA : IsIndependent (Subtype.val '' A)) :`
  `IsIndependent A` (Ex 2.5.4)
- `disjoint_flatHull_of_isRelIndependent {A I} (hI : IsRelIndependent A I) :`
  `Disjoint I (flatHull A)` (Ex 2.5.12)
- `flatHull_sdiff_eq_biInter (hX : HasExchange X) {A} (hA : IsIndependent A) {F : Finset X}`
  `(hFne : F.Nonempty) (hFA : (F : Set X) ⊆ A) :`
  `flatHull (A \ (F : Set X)) = ⋂ a ∈ F, flatHull (A \ {a})` (Prop 2.5.5)
- `exists_relIndependent_mk_eq_relRank {B A} (hfin : relRank B A < ℵ₀) :`
  `∃ C, C ⊆ (flatHull B)ᶜ ∧ IsRelIndependent B C ∧ #C = relRank B A ∧ A ⊆ flatHull (B ∪ C)`
  (Ex 2.5.7)
- `IsMaximalRelIndependent (B A I : Set X) : Prop :=`
  `I ⊆ A ∧ IsRelIndependent B I ∧ ∀ J, I ⊆ J → J ⊆ A → IsRelIndependent B J → I = J` (Def 2.5.11)
- `exists_maximal_relIndependent (B A) {I} (hIA : I ⊆ A) (hI : IsRelIndependent B I) :`
  `∃ J, I ⊆ J ∧ IsMaximalRelIndependent B A J` (Lem 2.5.13)
- `isRelIndependent_of_flatHull_eq {B₁ B₂ I} (h : flatHull B₁ = flatHull B₂) :`
  `IsRelIndependent B₁ I ↔ IsRelIndependent B₂ I`
- `isRelIndependent_union {A I J} (hI : IsRelIndependent A I) (hJ : IsRelIndependent (A ∪ I) J)`
  `(hX : HasKExchange X (rank (A ∪ I ∪ J))) : IsRelIndependent A (I ∪ J)` (Prop 2.5.8)
- `isRelIndependent_insert {A I} (hI : IsRelIndependent A I) (hX : IsKRanked X (rank (A ∪ I)))`
  `{x} (hx : x ∉ flatHull (A ∪ I)) : IsRelIndependent A (insert x I)` (Prop 2.5.9)
- `subset_flatHull_union_of_isMaximalRelIndependent {A B M} (hX : HasKExchange X (rank (A ∪ B)))`
  `(hM : IsMaximalRelIndependent A B M) : B ⊆ flatHull (A ∪ M)`
- `mk_eq_relRank_of_isMaximalRelIndependent {A B M} (hX : HasKExchange X (rank (A ∪ B)))`
  `(hM : IsMaximalRelIndependent A B M) : #M = relRank A B` (Thm 2.5.14)
- `mk_eq_rank_of_isMaximalIndependent {A M} (hX : HasKExchange X (rank A))`
  `(hM : IsMaximalRelIndependent ∅ A M) : #M = rank A` (Cor 2.5.15)
- `relRank_le_add (A B C) : relRank A C ≤ relRank A B + relRank B C` (Prop 2.5.16)
- `rank_le_add_relRank (A B) : rank B ≤ rank A + relRank A B` (Cor 2.5.17)
- `relRank_eq_add {A B C} (hAB : flatHull A ⊆ flatHull B) (hBC : flatHull B ⊆ flatHull C)`
  `(hX : HasKExchange X (rank C)) : relRank A C = relRank A B + relRank B C` (Prop 2.5.16)
- `rank_eq_add_relRank {A B} (hAB : flatHull A ⊆ flatHull B) (hX : HasKExchange X (rank B)) :`
  `rank B = rank A + relRank A B` (Cor 2.5.17)
- `dim_eq_add_codim {A B} (hAB : flatHull A ⊆ flatHull B) (hX : HasKExchange X (rank B)) :`
  `dim B = dimAdd (dim A) (codim A B)` (Cor 2.5.17)
- `relRank_eq_one_of_isHyperplane {A B} (h : IsHyperplane B A) : relRank B A = 1` (Prop 2.5.19)
- `isHyperplane_of_relRank_eq_one {A B} (hA : IsFlat A) (hB : IsFlat B) (hBA : B ⊆ A)`
  `(hX : IsKRanked X (rank A)) (h1 : relRank B A = 1) : IsHyperplane B A` (Prop 2.5.19)
- `isHyperplane_iff_relRank_eq_one {A B} (hA : IsFlat A) (hB : IsFlat B) (hBA : B ⊆ A)`
  `(hX : IsKRanked X (rank A)) : IsHyperplane B A ↔ relRank B A = 1` (Prop 2.5.19)

## `FlatFunRank` (§2.6)
- `rankRel (R : Set (X × X)) : Cardinal.{u} := max (rank (Prod.fst '' R)) (rank (Prod.snd '' R))`
- `relImage (R) (A) : Set X := {y | ∃ x ∈ A, (x, y) ∈ R}`
- `relPreimage (R) (B) : Set X := {x | ∃ y ∈ B, (x, y) ∈ R}`
- `relInv (R) : Set (X × X) := {p | (p.2, p.1) ∈ R}`
- `relComp (F G) : Set (X × X) := {p | ∃ z, (p.1, z) ∈ G ∧ (z, p.2) ∈ F}`
- `IsPartialFun (F : Set (X × X)) : Prop := ∀ x y₁ y₂, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂`
- `IsPartialInj (F : Set (X × X)) : Prop :=`
  `IsPartialFun F ∧ ∀ x₁ x₂ y, (x₁, y) ∈ F → (x₂, y) ∈ F → x₁ = x₂`
- `rankRel_inv (R) : rankRel (relInv R) = rankRel R`
- `rankRel_comp_le (F G) : rankRel (relComp F G) ≤ max (rankRel F) (rankRel G)`
- `isFlatRel_inv {R} (hR : IsFlatRel R) : IsFlatRel (relInv R)`
- `rank_relImage_le_of_isFlatPartialFun (hX : IsRanked X) {F} (hFlat : IsFlatRel F)`
  `(hFun : IsPartialFun F) (A) : rank (relImage F A) ≤ rank A` (Prop 2.6.1)
- `rank_relImage_eq_of_isFlatPartialInj (hX : IsRanked X) {F} (hFlat : IsFlatRel F)`
  `(hInj : IsPartialInj F) {A} (hA : A ⊆ Prod.fst '' F) : rank (relImage F A) = rank A` (Cor 2.6.2)
- `rankRel_eq_of_isFlatPartialInj (hX : IsRanked X) {F} (hFlat : IsFlatRel F)`
  `(hInj : IsPartialInj F) : rankRel F = rank (Prod.fst '' F) ∧ rankRel F = rank (Prod.snd '' F)`
  (Cor 2.6.3)
- `funGraph (f : X → X) : Set (X × X) := {p | p.2 = f p.1}`,
  `relImage_funGraph (f) (A) : relImage (funGraph f) A = f '' A`,
  `isFlatRel_funGraph {f} (hf : IsFlatFun f) : IsFlatRel (funGraph f)`
- `rank_image_le_of_isFlatFun (hX : IsRanked X) {f : X → X} (hf : IsFlatFun f) (A) :`
  `rank (f '' A) ≤ rank A` (Prop 2.6.1)
- `rank_image_eq_of_isFlatFun_injective (hX : IsRanked X) {f : X → X} (hf : IsFlatFun f)`
  `(hinj : Function.Injective f) (A) : rank (f '' A) = rank A` (Cor 2.6.2)
-/
