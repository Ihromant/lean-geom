import LeanGeom.Liner.Foundations.Basic
import LeanGeom.Liner.Foundations.Flat
import LeanGeom.Liner.Foundations.Morphisms
import LeanGeom.Liner.Foundations.Exchange
import LeanGeom.Liner.Foundations.Rank
import LeanGeom.Liner.Foundations.RelRank
import LeanGeom.Liner.Foundations.Independence
import LeanGeom.Liner.Foundations.FlatFunRank

/-!
# Liner Foundations (Chapters 1–2)

Barrel module re-exporting `LeanGeom.Liner.Foundations.*`.
Except for `class Liner`, all declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.

## `Basic` (§1.1–1.2)
- `class Liner (X : Type u)` (Def 1.1.1):
  - `L : X → X → X → Prop`
  - `identity : ∀ {x y : X}, L x y x → x = y`
  - `refl : ∀ x y : X, L x x y ∧ L x y y`
  - `exchange : ∀ {a b x y : X}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y`
- Line relation helpers:
  - `refl_left (x y : X) : L x x y`; `refl_right (x y : X) : L x y y`
  - `perm_of_distinct {x y z : X} (hxy hxz hyz) (h : L x y z) :`
    `L x z y ∧ L y x z ∧ L y z x ∧ L z x y ∧ L z y x` (Prop 1.1.3)
  - `symm_iff (x y z : X) : L x y z ↔ L z y x` (Cor 1.1.5)
  - `ofWeakExchange {Y} (L) (hIL) (hRL) (hEL') : Liner Y` (Ex 1.1.4)
  - `instSubliner (Y : Set X) : Liner Y` (Def 1.1.8)
- Lines & properties:
  - `line (a b : X) : Set X := {x : X | L a x b}` (Def 1.2.1)
  - `line_self (x : X) : line x x = {x}` (Thm 1.2.2 (1))
  - `pair_subset_line (x y : X) : ({x, y} : Set X) ⊆ line x y` (Thm 1.2.2 (2a))
  - `line_comm (x y : X) : line x y = line y x` (Thm 1.2.2 (2b))
  - `line_subset_of_mem {x y u v : X} (hu : u ∈ line x y) (hv : v ∈ line x y) (huv : u ≠ v) :`
    `line x y ⊆ line u v`
  - `line_eq_of_mem {x y u v : X} (hu : u ∈ line x y) (hv : v ∈ line x y) (huv : u ≠ v) :`
    `line u v = line x y` (Thm 1.2.2 (3))
  - `IsLine (S : Set X) := ∃ x y : X, x ≠ y ∧ S = line x y` (Def 1.2.3)
  - `LineFinite X := ∀ S, IsLine S → S.Finite` (Def 1.2.4)
  - `IsLong X κ := ∀ S, IsLine S → κ ≤ #S` (Def 1.2.6)
  - `Concurrent S T := IsLine S ∧ IsLine T ∧ ∃! x, x ∈ S ∩ T` (Def 1.2.8)
  - `Collinear s := ∃ S, IsLine S ∧ s ⊆ S` (Def 1.2.9)
  - `lines_axioms` (Thm 1.2.10 →); `ofLineFamily {Y} (ℒ) (hL1) (_hL2) : Liner Y` (Thm 1.2.10 ←)

## `Flat` (§1.3–1.5)
- Closed sets:
  - `IsClosed A := ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d →`
    `line a b ≠ line c d → line a b ∩ line c d ⊆ A` (Def 1.3.1)
  - `isClosed_of_mk_le_three {A} (hA : #A ≤ 3) : IsClosed A` (Ex 1.3.2)
  - `isClosed_sInter {𝒞} (h) : IsClosed (⋂₀ 𝒞)` (Ex 1.3.3)
  - `closure (A : Set X) : Set X` (Def 1.3.4); `IsDense D` (Def 1.3.6); `density X` (Def 1.3.8)
- Flats & hyperplanes:
  - `IsFlat A := ∀ x ∈ A, ∀ y ∈ A, line x y ⊆ A` (Def 1.4.1)
  - `isFlat_of_isLine {S} (hS) : IsFlat S` (Prop 1.4.2)
  - `isClosed_of_isFlat {F} (hF) : IsClosed F`; `isFlat_sInter {ℱ} (h) : IsFlat (⋂₀ ℱ)`
  - `IsHyperplane A B := IsFlat A ∧ IsFlat B ∧ A ⊂ B ∧`
    `∀ C, IsFlat C → A ⊆ C → C ⊆ B → C = A ∨ C = B` (Def 1.4.4)
- Flat hull:
  - `flatHull (A : Set X) : Set X := ⋂₀ {F : Set X | IsFlat F ∧ A ⊆ F}`
  - `subset_flatHull (A)`, `isFlat_flatHull (A)`, `flatHull_minimal {A F} (hF) (hAF)`,
    `flatHull_mono {A B} (h)`, `flatHull_eq_self {A} (hA)`, `flatHull_flatHull (A)`,
    `flatHull_union_flatHull_left (A B)`, `flatHull_union_flatHull_right (A B)`,
    `flatHull_insert_flatHull (A) (x)`, `isFlat_empty`, `flatHull_empty`, `isFlat_singleton`,
    `flatHull_singleton`, `flatHull_pair (x y : X) : flatHull {x, y} = line x y`
  - `closure_subset_flatHull_subset {A B} (hAB)` (Ex 1.5.1)
  - `mem_flatHull_iff_exists_finset {A} {x} :`
    `x ∈ flatHull A ↔ ∃ F : Finset X, (F : Set X) ⊆ A ∧ x ∈ flatHull (F : Set X)` (Prop 1.5.2)
  - `lineUnion (S T : Set X) := ⋃ s ∈ S, ⋃ t ∈ T, line s t`
  - `flatIter (A) : ℕ → Set X`, `flatIter_subset_succ`, `flatIter_mono`,
    `flatHull_eq_iUnion_flatIter (A) : flatHull A = ⋃ n : ℕ, flatIter A n` (Ex 1.5.3)

## `Morphisms` (§1.6–1.7)
- `IsFlatRel {X} {Y} (R : Set (X × Y))` (Def 1.6.1); `IsFlatFun {X} {Y} (f : X → Y)`
- `structure LinerHom (X) (Y)` (`toFun`, `map_L`)
- `structure LinerEquiv (X) (Y) extends X ≃ Y` (`map_L_iff`); `CoeFun`
  - `symm`, `injective`, `surjective`, `apply_symm_apply`, `image_symm_image`, `forall_pt`,
    `exists_pt`, `forall_set`, `exists_set`, `mem_line_iff`, `image_line`, `image_lineUnion`,
    `isFlat_image_iff`, `isLine_image_iff`, `inter_line_eq_empty_iff`, `inter_line_nonempty_iff`
  - `image_flatHull (e : LinerEquiv X Y) (A) : e '' flatHull A = flatHull (e '' A)` (Prop 1.6.5)
- `IsLineBijection` (Def 1.6.6), `IsTrivialBijection` (Def 1.6.7), `InLineBijectionMonoid`,
  `inLineBijectionMonoid_inv` (Ex 1.6.8)
- `structure LinerObj` (`carrier`, `[str : Liner carrier]`); `instCategoryLinerObj`
- `IsRigid X := Subsingleton (LinerEquiv X X)` (Def 1.7.1)

## `Exchange` (§2.1)
- `HasExchange X := ∀ A, IsFlat A → ∀ x ∉ A, ∀ y ∈ flatHull (insert x A), y ∉ A →`
  `x ∈ flatHull (insert y A)` (Def 2.1.1)
- `flatHull_insert_eq_of_exchange (hX) (A) (x y) (hy) (hyA) :`
  `flatHull (insert x A) = flatHull (insert y A)` (Ex 2.1.3)
- `HasKExchange X κ := ∀ A, #A < κ → ∀ x y, y ∈ flatHull (insert x A) → y ∉ flatHull A →`
  `x ∈ flatHull (insert y A)` (Def 2.1.4)
- `hasKExchange_mono {κ₁ κ₂} (h : κ₁ ≤ κ₂) (hX)`, `hasKExchange_of_hasExchange (hX) (κ)`
- `hasKExchange_two : HasKExchange X 2` (Ex 2.1.5)
- `hasExchange_iff_forall_nat_kExchange : HasExchange X ↔ ∀ n : ℕ, HasKExchange X n` (Prop 2.1.6)
- `hasKExchange_iff_of_equiv {Y} (e : LinerEquiv X Y) (κ)` (Ex 2.1.8)

## `Rank` (§2.2–2.3)
- Rank (Def 2.2.1):
  - `rank (A : Set X) : Cardinal.{u} := sInf {κ | ∃ B, A ⊆ flatHull B ∧ #B = κ}`
  - `rank_le_mk_of_subset_flatHull {A B} (h : A ⊆ flatHull B) : rank A ≤ #B`
  - `rank_le_mk (A) : rank A ≤ #A`; `exists_set_mk_eq_rank (A) : ∃ B, A ⊆ flatHull B ∧ #B = rank A`
  - `rank_mono {A B} (h : A ⊆ B) : rank A ≤ rank B`; `rank_flatHull (A): rank (flatHull A) = rank A`
  - `rank_empty`, `rank_singleton (x)`, `rank_ne_zero_of_nonempty {A} (hA)`
  - `mk_diff_singleton_lt {S} {x} (hx) (hfin)`, `mk_sdiff_singleton_eq {S} {x} {n} (hx) (hS)`
  - `exists_subset_mk_eq_rank_of_lt_aleph0 {κ} (hX) {A} (hA) (hfin)`
  - `exists_subset_mk_eq_rank {κ} (hX : HasKExchange X κ) {A} (hA : rank A ≤ κ) :`
    `∃ A', A' ⊆ A ∧ #A' = rank A ∧ A ⊆ flatHull A'` (Prop 2.2.3)
  - `exists_subsets_mk_eq_rank_union_of_lt_aleph0 {κ} (hX) {A B} (hAB) (hfin)`
  - `exists_subsets_mk_eq_rank_union {κ} (hX : HasKExchange X κ) {A B} (hAB : rank (A ∪ B) ≤ κ)`
    (Prop 2.2.7)
- Dimension (Def 2.2.2):
  - `cardPred (κ) : WithBot Cardinal.{u}` (`cardPred_nat_succ`, `cardPred_of_aleph0_le`,
    `cardPred_add`)
  - `dimAdd (d) (κ) : WithBot Cardinal.{u}` (`cardPred_add_eq_dimAdd`)
  - `dim (A) := cardPred (rank A)` (`dim_empty`, `dim_singleton`)
- Lines, planes, and rankedness:
  - `isLine_iff_isFlat_and_rank_eq_two (S) : IsLine S ↔ IsFlat S ∧ rank S = 2` (Prop 2.2.10)
  - `IsPlane P:= IsFlat P ∧ rank P = 3`; `IsPlaneLiner X:= rank (Set.univ : Set X) = 3` (Def 2.2.11)
  - `isPlane_flatHull_insert {S} (hS : IsLine S) {x} (hx : x ∉ S) :`
    `IsPlane (flatHull (insert x S))` (Prop 2.2.12)
  - `Coplanar S T`, `Skew S T` (Def 2.2.13), `disjoint_of_skew` (Ex 2.2.14)
  - `IsRanked X := ∀ A B, IsFlat A → IsFlat B → A ⊆ B → rank A = rank B → rank A < ℵ₀ → A = B`
    (Def 2.3.1)
  - `IsKRanked X κ := ∀ A B, IsFlat A → IsFlat B → A ⊆ B → rank A = rank B → rank A < ℵ₀ →`
    `rank A ≤ κ → A = B` (Def 2.3.3); `isKRanked_mono {κ₁ κ₂} (h) (hX)`
  - `cardinal_le_nat_of_lt_succ {c} {k : ℕ} (h)`, `cardinal_add_one_le_of_lt {a b} (hfin) (h)`
  - `isKRanked_iff_hasKExchange_nat (n : ℕ)`, `isKRanked_iff_hasKExchange (κ)` (Thm 2.3.5)
  - `isKRanked_two : IsKRanked X 2` (Ex 2.3.4); `isRanked_iff_hasExchange` (Cor 2.3.6)
  - `isPlane_iff_exists_triple (h3 : IsKRanked X 3) (P)` (Prop 2.3.7 (1))
  - `plane_eq_flatHull_triple (h3 : IsKRanked X 3) {P} (hP) {x y z} (hx hy hxy hz hzxy) :`
    `P = flatHull {x, y, z}` (Prop 2.3.7 (2))
  - `isKRanked_three_iff_planes` (Ex 2.3.8)
  - `LinerEquiv.rank_image`, `LinerEquiv.isPlane_image_iff`

## `RelRank` (§2.4)
- `relRank (B A : Set X) := sInf {κ | ∃ C, A ⊆ flatHull (B ∪ C) ∧ #C = κ}` (Def 2.4.1)
- `abbrev codim := relRank`
- `relRank_empty_eq_rank (A)`, `relRank_le_mk_of_subset {B A C} (h : A ⊆ flatHull (B ∪ C))`,
  `exists_set_mk_eq_relRank (B A)`, `relRank_mono {A B C D} (hAB : A ⊆ B) (hDC : D ⊆ C)` (Ex 2.4.2),
  `relRank_flatHull_left (B A)`, `relRank_flatHull_right (B A)`,
  `exists_set_mk_eq_relRank_disjoint (B A)`
- `exists_subsets_mk_eq_rank_and_relRank_of_lt_aleph0 {κ} (hX) {A B} (hAB) (hfin)`,
  `exists_subsets_mk_eq_rank_and_relRank {κ} (hX : HasKExchange X κ) {A B} (hAB : rank (A ∪ B) ≤ κ)`
  (Prop 2.4.3)

## `Independence` (§2.5)
- `IsIndependent A := ∀ a ∈ A, a ∉ flatHull (A \ {a})` (Def 2.5.1)
- `IsRelIndependent B A := ∀ a ∈ A, a ∉ flatHull (B ∪ (A \ {a}))` (Def 2.5.6)
- `isIndependent_iff_relIndependent_empty (A)`, `isRelIndependent_subset {B A₁ A₂} (h) (hsub)`,
  `isIndependent_subliner {Y} {A} (hA)` (Ex 2.5.4),
  `disjoint_flatHull_of_isRelIndependent {A I} (hI)`
- `flatHull_sdiff_eq_biInter (hX : HasExchange X) {A} (hA) {F : Finset X} (hFne) (hFA)` (Prop 2.5.5)
- `exists_relIndependent_mk_eq_relRank {B A} (hfin : relRank B A < ℵ₀)` (Ex 2.5.7)
- `IsMaximalRelIndependent B A I := I ⊆ A ∧ IsRelIndependent B I ∧`
  `∀ J, I ⊆ J → J ⊆ A → IsRelIndependent B J → I = J` (Def 2.5.11)
- `exists_maximal_relIndependent (B A) {I} (hIA) (hI)` (Lem 2.5.13)
- `isRelIndependent_of_flatHull_eq {B₁ B₂ I} (h)`
- `isRelIndependent_union {A I J} (hI) (hJ) (hX : HasKExchange X (rank (A ∪ I ∪ J)))` (Prop 2.5.8)
- `isRelIndependent_insert {A I} (hI) (hX : IsKRanked X (rank (A ∪ I))) {x} (hx)` (Prop 2.5.9)
- `subset_flatHull_union_of_isMaximalRelIndependent {A B M} (hX) (hM)`
- `mk_eq_relRank_of_isMaximalRelIndependent {A B M} (hX : HasKExchange X (rank (A ∪ B))) (hM)`
  (Thm 2.5.14)
- `mk_eq_rank_of_isMaximalIndependent {A M} (hX : HasKExchange X (rank A)) (hM)` (Cor 2.5.15)
- `relRank_le_add (A B C)`, `rank_le_add_relRank (A B)`,
  `relRank_eq_add {A B C} (hAB) (hBC) (hX : HasKExchange X (rank C))` (Prop 2.5.16)
- `rank_eq_add_relRank {A B} (hAB) (hX : HasKExchange X (rank B))`,
  `dim_eq_add_codim {A B} (hAB) (hX)` (Cor 2.5.17)
- `relRank_eq_one_of_isHyperplane {A B} (h)`, `isHyperplane_of_relRank_eq_one`,
  `isHyperplane_iff_relRank_eq_one {A B} (hA) (hB) (hBA) (hX : IsKRanked X (rank A))` (Prop 2.5.19)

## `FlatFunRank` (§2.6)
- `rankRel (R : Set (X × X)) : Cardinal.{u}`
- `relImage`, `relPreimage`, `relInv`, `relComp`, `IsPartialFun`, `IsPartialInj`
- `rankRel_inv`, `rankRel_comp_le`, `isFlatRel_inv`
- `rank_relImage_le_of_isFlatPartialFun (hX : IsRanked X) {F} (hFlat) (hFun) (A)` (Prop 2.6.1)
- `rank_relImage_eq_of_isFlatPartialInj (hX : IsRanked X) {F} (hFlat) (hInj) {A} (hA)` (Cor 2.6.2)
- `rankRel_eq_of_isFlatPartialInj (hX : IsRanked X) {F} (hFlat) (hInj)` (Cor 2.6.3)
- `funGraph`, `relImage_funGraph`, `isFlatRel_funGraph`
- `rank_image_le_of_isFlatFun (hX) {f} (hf) (A)`,
  `rank_image_eq_of_isFlatFun_injective (hX) {f} (hf) (hinj) (A)`
-/
