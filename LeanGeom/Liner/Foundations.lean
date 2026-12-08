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
- `class Liner (X : Type u)` (`L : X → X → X → Prop`, `identity`, `refl`, `exchange`)
- `refl_left (x y : X) : L x x y`; `refl_right (x y : X) : L x y y`
- `perm_of_distinct {x y z} (hxy hxz hyz) (h : L x y z) : L x z y ∧ ... ∧ L z y x` (Prop 1.1.3)
- `symm_iff (x y z : X) : L x y z ↔ L z y x` (Cor 1.1.5)
- `ofWeakExchange {Y} (L) (hIL) (hRL) (hEL') : Liner Y` (Ex 1.1.4)
- `instSubliner (Y : Set X) : Liner Y` (Def 1.1.8)
- `line (a b : X) : Set X`; `line_self`, `pair_subset_line`, `line_comm` (Thm 1.2.2)
- `line_subset_of_mem {x y u v}`, `line_eq_of_mem {x y u v}` (Thm 1.2.2 (3))
- `IsLine (S : Set X) : Prop`; `LineFinite (X)`; `IsLong (X) (κ : Cardinal.{u})`
- `Concurrent (S T : Set X)`; `Collinear (s : Set X)`
- `lines_axioms` (Thm 1.2.10 →); `ofLineFamily {Y} (ℒ) (hL1) (_hL2) : Liner Y` (Thm 1.2.10 ←)

## `Flat` (§1.3–1.5)
- `IsClosed (A : Set X)`; `isClosed_of_mk_le_three {A} (hA : #A ≤ 3)` (Ex 1.3.2)
- `isClosed_sInter {𝒞}`; `closure (A : Set X)`; `IsDense (D)`; `density (X) : Cardinal.{u}`
- `IsFlat (A : Set X)`; `isFlat_of_isLine {S}` (Prop 1.4.2); `isClosed_of_isFlat {F}`
- `IsHyperplane (A B : Set X)` (Def 1.4.4); `isFlat_sInter {ℱ}`
- `flatHull (A : Set X) : Set X`
  - `subset_flatHull`, `isFlat_flatHull`, `flatHull_minimal {A F}`, `flatHull_mono {A B}`
  - `flatHull_eq_self {A} (hA)`, `flatHull_flatHull`, `flatHull_union_flatHull_left/right`
  - `flatHull_insert_flatHull`, `isFlat_empty`, `flatHull_empty`, `isFlat_singleton`
  - `flatHull_singleton`, `flatHull_pair (x y : X) : flatHull {x, y} = line x y`
- `closure_subset_flatHull_subset {A B}` (Ex 1.5.1)
- `mem_flatHull_iff_exists_finset {A} {x}` (Prop 1.5.2)
- `lineUnion (S T)`, `flatIter (A) : ℕ → Set X`, `flatIter_subset_succ`, `flatIter_mono`
- `flatHull_eq_iUnion_flatIter (A)` (Ex 1.5.3)

## `Morphisms` (§1.6–1.7)
- `IsFlatRel {X} {Y} (R : Set (X × Y))`; `IsFlatFun {X} {Y} (f : X → Y)`
- `structure LinerHom (X) (Y)` (`toFun`, `map_L`)
- `structure LinerEquiv (X) (Y) extends X ≃ Y` (`map_L_iff`); `CoeFun`
- `image_flatHull (e : LinerEquiv X Y) (A) : e '' flatHull A = flatHull (e '' A)` (Prop 1.6.5)
- `IsLineBijection`, `IsTrivialBijection`, `InLineBijectionMonoid`, `inLineBijectionMonoid_inv`
- `structure LinerObj` (`carrier`, `[str : Liner carrier]`); `instCategoryLinerObj`
- `IsRigid (X) : Prop` (Def 1.7.1)
- `LinerEquiv.symm`, `injective`, `surjective`, `apply_symm_apply`, `image_symm_image`,
  `forall_pt`, `exists_pt`, `forall_set`, `exists_set`, `mem_line_iff`, `image_line`,
  `image_lineUnion`, `isFlat_image_iff`, `isLine_image_iff`, `inter_line_eq_empty_iff`,
  `inter_line_nonempty_iff`

## `Exchange` (§2.1)
- `HasExchange (X) : Prop`; `flatHull_insert_eq_of_exchange (hX) (A) (x y) (hy) (hyA)` (Ex 2.1.3)
- `HasKExchange (X) (κ : Cardinal.{u}) : Prop`; `hasKExchange_mono`, `hasKExchange_of_hasExchange`
- `hasKExchange_two : HasKExchange X 2` (Ex 2.1.5)
- `hasExchange_iff_forall_nat_kExchange : HasExchange X ↔ ∀ n : ℕ, HasKExchange X n` (Prop 2.1.6)
- `hasKExchange_iff_of_equiv {Y} (e : LinerEquiv X Y) (κ)` (Ex 2.1.8)

## `Rank` (§2.2–2.3)
- `rank (A : Set X) : Cardinal.{u}`
  - `rank_le_mk_of_subset_flatHull`, `rank_le_mk`, `exists_set_mk_eq_rank`, `rank_mono`
  - `rank_flatHull`, `rank_empty`, `rank_singleton`, `rank_ne_zero_of_nonempty`
- `mk_diff_singleton_lt`, `mk_sdiff_singleton_eq` (cardinal helpers)
- `exists_subset_mk_eq_rank_of_lt_aleph0`, `exists_subset_mk_eq_rank` (Prop 2.2.3)
- `exists_subsets_mk_eq_rank_union_of_lt_aleph0`, `exists_subsets_mk_eq_rank_union` (Prop 2.2.7)
- `cardPred (κ) : WithBot Cardinal.{u}` (`cardPred_nat_succ`, `cardPred_of_aleph0_le`,
  `cardPred_add`); `dimAdd (d) (κ)` (`cardPred_add_eq_dimAdd`)
- `dim (A : Set X) : WithBot Cardinal.{u}`; `dim_empty`, `dim_singleton`
- `isLine_iff_isFlat_and_rank_eq_two (S)` (Prop 2.2.10)
- `IsPlane (P)`, `IsPlaneLiner (X)`, `isPlane_flatHull_insert` (Prop 2.2.12)
- `Coplanar (S T)`, `Skew (S T)`, `disjoint_of_skew` (Ex 2.2.14)
- `IsRanked (X)`, `IsKRanked (X) (κ)`, `isKRanked_mono`
- `cardinal_le_nat_of_lt_succ`, `cardinal_add_one_le_of_lt`
- `isKRanked_iff_hasKExchange_nat (n)`, `isKRanked_iff_hasKExchange (κ)` (Thm 2.3.5)
- `isKRanked_two` (Ex 2.3.4); `isRanked_iff_hasExchange` (Cor 2.3.6)
- `isPlane_iff_exists_triple (h3) (P)`, `plane_eq_flatHull_triple (h3)` (Prop 2.3.7)
- `isKRanked_three_iff_planes` (Ex 2.3.8)
- `LinerEquiv.rank_image`, `LinerEquiv.isPlane_image_iff`

## `RelRank` (§2.4)
- `relRank (B A : Set X) : Cardinal.{u}`; `abbrev codim := relRank`
- `relRank_empty_eq_rank`, `relRank_le_mk_of_subset`, `exists_set_mk_eq_relRank`
- `relRank_mono {A B C D} (hAB : A ⊆ B) (hDC : D ⊆ C) : relRank C A ≤ relRank D B` (Ex 2.4.2)
- `relRank_flatHull_left`, `relRank_flatHull_right`, `exists_set_mk_eq_relRank_disjoint`
- `exists_subsets_mk_eq_rank_and_relRank_of_lt_aleph0`,
  `exists_subsets_mk_eq_rank_and_relRank` (Prop 2.4.3)

## `Independence` (§2.5)
- `IsIndependent (A)`, `IsRelIndependent (B A)`, `isIndependent_iff_relIndependent_empty`
- `isRelIndependent_subset`, `isIndependent_subliner`, `disjoint_flatHull_of_isRelIndependent`
- `flatHull_sdiff_eq_biInter (hX) {A} (hA) {F} (hFne) (hFA)` (Prop 2.5.5)
- `exists_relIndependent_mk_eq_relRank {B A} (hfin)` (Ex 2.5.7)
- `IsMaximalRelIndependent (B A I)`, `exists_maximal_relIndependent (B A)` (Lem 2.5.13)
- `isRelIndependent_of_flatHull_eq`, `isRelIndependent_union` (Prop 2.5.8)
- `isRelIndependent_insert` (Prop 2.5.9), `subset_flatHull_union_of_isMaximalRelIndependent`
- `mk_eq_relRank_of_isMaximalRelIndependent` (Thm 2.5.14)
- `mk_eq_rank_of_isMaximalIndependent` (Cor 2.5.15)
- `relRank_le_add`, `rank_le_add_relRank`, `relRank_eq_add` (Prop 2.5.16)
- `rank_eq_add_relRank`, `dim_eq_add_codim` (Cor 2.5.17)
- `relRank_eq_one_of_isHyperplane`, `isHyperplane_of_relRank_eq_one`,
  `isHyperplane_iff_relRank_eq_one` (Prop 2.5.19)

## `FlatFunRank` (§2.6)
- `rankRel (R : Set (X × X)) : Cardinal.{u}`
- `relImage`, `relPreimage`, `relInv`, `relComp`, `IsPartialFun`, `IsPartialInj`
- `rankRel_inv`, `rankRel_comp_le`, `isFlatRel_inv`
- `rank_relImage_le_of_isFlatPartialFun` (Prop 2.6.1), `rank_relImage_eq_of_isFlatPartialInj`
  (Cor 2.6.2), `rankRel_eq_of_isFlatPartialInj` (Cor 2.6.3)
- `funGraph`, `relImage_funGraph`, `isFlatRel_funGraph`
- `rank_image_le_of_isFlatFun`, `rank_image_eq_of_isFlatFun_injective`
-/
