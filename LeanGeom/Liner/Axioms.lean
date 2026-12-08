import LeanGeom.Liner.Axioms.Helpers
import LeanGeom.Liner.Axioms.Regularity
import LeanGeom.Liner.Axioms.Parallelity
import LeanGeom.Liner.Axioms.Balanced
import LeanGeom.Liner.Axioms.Projective
import LeanGeom.Liner.Axioms.Proclus
import LeanGeom.Liner.Axioms.Affine
import LeanGeom.Liner.Axioms.Injective

/-!
# Regularity and Parallelity Axioms (Chapter 3, §3.1–3.8)

Barrel module re-exporting `LeanGeom.Liner.Axioms.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.

## `Helpers`
- Cardinal helpers: `mk_pair_le_two`, `mk_pair_eq_two`, `mk_triple_le_three`,
  `mk_triple_eq_three`, `mk_quad_le_four`, `mk_quad_eq_four`,
  `cardinal_eq_nat_of_le_of_lt`, `cardinal_eq_succ_of_lt_of_le`,
  `exists_pair_ne_of_two_le_mk`, `exists_third_ne_of_two_lt_mk`,
  `exists_pair_eq_of_two_le_mk_lt_three`, `not_mem_of_inter_eq_empty`,
  `mk_eq_of_rel_bijection`
- Line & plane helpers: `IsLine.line_eq`, `IsLine.eq_of_mem_two`, `IsLine.exists_ne`,
  `IsLine.exists_two_ne`, `IsLine.exists_mem_not_mem_of_ne`, `IsLine.two_le_mk`,
  `mem_line_right_of_mem`, `mem_line_left_of_mem`, `mem_line_left_of_mem'`,
  `isFlat_univ`, `isFlat_line`, `exists_third_point_of_three_le_mk`,
  `IsLong.exists_third_point`, `exists_third_point_of_line_ne_pair`,
  `line_self_inter_eq_empty`, `isFlat_insert_of_line_eq_pair`, `mem_lineUnion`,
  `lineUnion_line_subset_flatHull_insert`, `Concurrent.of_inter_nonempty_ne`,
  `exists_line_and_point_not_mem_of_three_le_rank`,
  `exists_line_and_point_not_mem_of_isPlane`, `IsRanked.isKRanked`,
  `plane_eq_flatHull_insert_of_isKRanked_three`
- Constructors: `ofThirdPoint`, `ofStrictCollinear`, `ofThirdPoint_mk_line`

## `Regularity` (§3.1)
- `IsStronglyRegular (X)`, `IsRegular (X)`, `IsProregular (X)`, `IsWeaklyRegular (X)` (Def 3.1.1)
- `isRegular_of_isStronglyRegular`, `isProregular_and_isWeaklyRegular_of_isRegular` (Prop 3.1.2)
- `IsKRegular (X) (κ)`, `IsKProregular (X) (κ)` (Def 3.1.3), `isKRegular_mono`,
  `isKProregular_of_isKRegular`, `isRegular_iff_forall_isKRegular`,
  `isProregular_iff_forall_isKProregular`
- `isKRegular_iff_isKProregular_of_isLong_three` (Ex 3.1.4); `isKRegular_two` (Ex 3.1.5)
- `isKRanked_and_hasKExchange_of_isKProregular` (Prop 3.1.6);
  `isRanked_and_hasExchange_of_isProregular` (Cor 3.1.8)
- `hasExchange_iff_hasKExchange_three_of_isWeaklyRegular` (Prop 3.1.9)
- `isRegular_iff_isWeaklyRegular_and_isKRegular_three` (Prop 3.1.10)
- `AxiomOfRegularity (X)`, `isRegular_iff_isKRegular_four_and_AR` (Thm 3.1.11)
- `isRegular_iff_isKRegular_rank_univ` (Cor 3.1.12)
- `isRegular_iff_lineUnion_three_lines_isFlat` (Ex 3.1.13)
- `Axiom3Proregular (X)`, `isKProregular_three_iff_axiom3Proregular` (Prop 3.1.14)
- `isWeaklyRegular_iff` (Ex 3.1.15); `regularity_invariance` (Ex 3.1.16)

## `Parallelity` (§3.2)
- `parallelLines (P L : Set X) (x : X)`, `line_mem_parallelLines`,
  `parallelLines.inter_eq_empty`
- `IsProclus (X)`, `IsPlayfair (X)`, `IsBolyai (X)`, `IsLobachevsky (X)` (Def 3.2.1)
- `IsKHypoparallel (X) (κ)`, `IsKParallel (X) (κ)`, `IsKHyperparallel (X) (κ)` (Def 3.2.2)
  - `isKParallel_iff_hypo_and_hyper`, `isProclus_iff_isKHypoparallel_one`,
    `isPlayfair_iff_isKParallel_one`, `isBolyai_iff_isKHyperparallel_one`,
    `isLobachevsky_iff_isKHyperparallel_two`
- `IsProjective (X)`, `IsProaffine (X)`, `IsAffine (X)`, `IsHyperaffine (X)`,
  `IsHyperbolic (X)`, `IsInjective (X)` (Def 3.2.3)
- `isHyperaffine_of_isLong_three_and_isInjective`,
  `isHyperbolic_of_isLong_four_and_isInjective` (Ex 3.2.6)
- Implications (Ex 3.2.7): `isKHypoparallel_zero_iff_isKParallel_zero`,
  `isProclus_of_isKHypoparallel_zero`, `isProclus_of_isPlayfair`, `isBolyai_of_isPlayfair`,
  `isBolyai_of_isLobachevsky`, `isProaffine_of_isProjective`, `isProaffine_of_isAffine`,
  `isHyperaffine_of_isAffine`, `isHyperaffine_of_isHyperbolic`,
  `isStronglyRegular_of_isProjective`, `isKHypoparallel_zero_of_isStronglyRegular`,
  `isKParallel_zero_iff_isProjective`, `IsProjective.inter_nonempty_of_subset_plane`,
  `isProaffine_of_isKHypoparallel_one`, `isAffine_of_isProaffine_and_isHyperaffine`,
  `isHyperaffine_of_isProclus_and_exists_parallel`, `isAffine_of_isKParallel_one`,
  `isBolyai_of_isLong_three_and_isHyperaffine`, `isLobachevsky_of_isLong_three_and_isHyperbolic`
- `isKRanked_three_of_isKParallel_finite` (Prop 3.2.8)
- `isInjective_iff_no_four_pairwise_concurrent` (Prop 3.2.9)
- `LinerEquiv.mk_parallelLines_image`, `parallelity_invariance` (Ex 3.2.16)

## `Balanced` (§3.3)
- `IsKBalancedWith (X) (κ μ : Cardinal.{u})`, `IsKBalanced (X) (κ)`, `IsBalanced (X)` (Def 3.3.1)
- `isKBalancedWith_one`, `isKBalancedWith_two_iff` (Rem 3.3.2), `IsKBalancedWith.mk_line`,
  `IsKBalancedWith.mk_line_pair`, `two_le_of_isKBalancedWith_two_of_isLine`,
  `line_eq_pair_of_isKBalancedWith_two_lt_three`,
  `line_eq_pair_of_isKBalanced_two_of_not_isLong_three`, `isFlat_of_forall_line_eq_pair`
- `allLines (X)`, `linesInThrough (F : Set X) (x : X)`, `Concurrent.symm`, `Concurrent.ne`,
  `Concurrent.exists_mem_not_mem`, `Concurrent.isPlane_flatHull_union`,
  `mk_eq_of_concurrent_eq`, `isKBalanced_two_of_concurrent_eq`
- Subliner transfer: `val_image_line_of_isFlat`, `mk_line_subliner_of_isFlat`,
  `IsKBalancedWith.subliner_two`, `IsProjective.subliner`, `allLinesSublinerEquiv`,
  `mk_allLines_subliner_of_isFlat`, `mk_linesInThrough_subliner_of_isFlat`,
  `rank_univ_subliner_of_isFlat`
- Cardinal arithmetic: `cardSubOne`, `cardSubOne_nat`, `cardSubOne_of_aleph0_le`,
  `cardSubOne_add_one`, `cardSubOne_le`, `one_le_cardSubOne`, `cardinal_add_right_cancel`,
  `cardinal_add_left_cancel`, `mk_sdiff_singleton_eq_sub_one`, `cardinal_mul_right_cancel`,
  `cardinal_one_add_mul_right_cancel`, `cardinal_one_add_mul_left_cancel`
- Partition lemmas: `mk_flat_eq_one_add_mul_linesInThrough`, `mk_linesInThrough_plane`,
  `exists_plane_of_three_le_rank_univ`
- `balanced2_incidence_equations`, `balanced2_finite_dvd` (Thm 3.3.3); `IsAdmissible` (Rem 3.3.4)
- `isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel` (Thm 3.3.7)
- `balanced2_balanced3_structure` (Prop 3.3.8)
- `exists_point_outside_concurrent_lines` (Claim 3.3.10),
  `isKBalanced_two_and_three_of_isKParallel_finite` (Thm 3.3.9)
- `finite_threeLong_parallel_iff_balanced23` (Cor 3.3.11)
- `exists_line_disjoint_of_concurrent_of_isKParallel_ge_two` (Prop 3.3.13)
- `isKBalancedWith_infinite_of_isKBalancedWith_two` (Prop 3.3.14)
- `isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel` (Thm 3.3.15)
- `Question_3_3_16`; `isRanked_and_isPlaneLiner_of_isKBalancedWith_two_lt` (Prop 3.3.17)
- `isKBalanced_two_of_isAffine` (Thm 3.3.18); `affineOrder` (Rem 3.3.19)
- `mk_line_of_inter_of_isProaffine_or_isProjective` (Prop 3.3.23)
- `flatHull_union_ne_union_of_isLong_three` (Prop 3.3.24)
- `isKBalanced_two_of_isLong_three_and_isProjective` (Cor 3.3.25)
- `mk_line_le_add_two_of_isLong_three_and_isProaffine` (Cor 3.3.27)
- `isKBalanced_two_of_isLong_aleph0_and_isProaffine` (Cor 3.3.28)
- `isProaffine_of_mk_line_le_three` (Ex 3.3.29); `HasProjectiveOrder (X) (n : ℕ)` (Rem 3.3.32)

## `Projective` (§3.4–3.5)
- `projective_tfae` (Thm 3.4.1); `isRanked_and_hasExchange_of_isProjective` (Cor 3.4.2)
- `isProjective_iff_isKBalancedWith_three_of_isKBalancedWith_two` (Cor 3.4.3)
- `mk_eq_geom_sum_of_hasProjectiveOrder` (Cor 3.4.4)
- `IsLongFlat (B) (κ)`, `IsMaximalLongFlat (B) (κ)` (Def 3.4.5), `isLongFlat_of_subsingleton`,
  `exists_maximalLongFlat_superset`, `exists_maximalLongFlat_mem` (Rem 3.4.6)
- `line_eq_pair_of_isMaximalLongFlat_three` (Lem 3.4.7)
- `maximalLongFlat_three_disjoint_and_L_eq` (Thm 3.4.11)
- `IsNearPencil (X)` (Def 3.4.12),
  `isNearPencil_iff_isProjective_and_isPlaneLiner_and_not_isLong_three` (Thm 3.4.13)
- `inter_nonempty_of_relRank_lt_rank` (Prop 3.4.14), `relRank_eq_rank_of_disjoint` (Cor 3.4.15),
  `line_inter_hyperplane_nonempty` (Cor 3.4.16), `exists_projective_liner_iff` (Thm 3.4.17)
- `bruck_subplane_order` (Thm 3.5.1); `Problem_3_5_2`, `Problem_3_5_2_order12`

## `Proclus` (§3.6)
- `isProaffine_of_isProclus` (Claim 3.6.2), `isKProregular_three_of_isProclus` (Claim 3.6.3),
  `isProaffine_of_proclus_cond3` (Claim 3.6.4),
  `hasKExchange_and_isKRanked_three_of_proclus_cond3` (Claim 3.6.5),
  `claim_3_6_6`, `claim_3_6_7`, `proclus_tfae` (Thm 3.6.1)
- `isProclus_iff_firstOrder` (Prop 3.6.8)
- `proclus_postulate` (Prop 3.6.11), `mk_eq_of_disjoint_of_rank_union_le_three` (Cor 3.6.12)

## `Affine` (§3.7)
- `flatHull_insert_eq_insert_of_cond4`, `hasKExchange_three_of_cond4`,
  `affine_regular_tfae` (Thm 3.7.1)
- `playfair_tfae` (Thm 3.7.2)
- `isKBalanced_two_and_mk_eq_pow_dim_of_isLong_three_isAffine_isRegular` (Cor 3.7.3)
- `mk_eq_pow_dim_of_isAffine_isRegular` (Ex 3.3.20)
- `isPlayfair_iff_balanced23` (Cor 3.7.4)
- `isPlayfair_and_isPlaneLiner_iff` (Prop 3.7.5)
- `Axiom3Regular (X)`, `isKRegular_three_iff_axiom3Regular`,
  `isPlayfair_iff_firstOrder` (Prop 3.7.6)

## `Injective` (§3.8)
- `exists_not_mem_finset_lines`, `exists_point_on_line_avoiding_finset`
- `exists_injective_subliner_of_isLong_aleph0_plane` (Thm 3.8.11)
- `Question_3_8_16`, `Question_3_8_17`
-/
