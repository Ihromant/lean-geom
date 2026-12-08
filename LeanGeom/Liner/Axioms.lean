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
- Cardinal helpers:
  - `mk_pair_le_two (a b : X) : #({a, b} : Set X) ≤ 2`
  - `mk_pair_eq_two {a b : X} (hab : a ≠ b) : #({a, b} : Set X) = 2`
  - `mk_triple_le_three (a b c : X) : #({a, b, c} : Set X) ≤ 3`
  - `mk_triple_eq_three {a b c : X} (hab hac hbc) : #({a, b, c} : Set X) = 3`
  - `mk_quad_le_four (a b c d : X) : #({a, b, c, d} : Set X) ≤ 4`
  - `mk_quad_eq_four {a b c d : X} (hab hac had hbc hbd hcd) : #({a, b, c, d} : Set X) = 4`
  - `cardinal_eq_nat_of_le_of_lt {c} {n : ℕ} (hle : n ≤ c) (hlt : c < n + 1) : c = n`
  - `cardinal_eq_succ_of_lt_of_le {c} {n : ℕ} (hlt : n < c) (hle : c ≤ n + 1) : c = n + 1`
  - `exists_pair_ne_of_two_le_mk {S : Set X} (h2 : 2 ≤ #S) : ∃ a ∈ S, ∃ b ∈ S, a ≠ b`
  - `exists_third_ne_of_two_lt_mk {S : Set X} (h2 : 2 < #S) (a b : X) : ∃ c ∈ S, c ≠ a ∧ c ≠ b`
  - `exists_pair_eq_of_two_le_mk_lt_three {A : Set X} (h2 : 2 ≤ #A) (h3 : #A < 3) :`
    `∃ a₁ a₂, a₁ ≠ a₂ ∧ A = {a₁, a₂}`
  - `not_mem_of_inter_eq_empty {A B : Set X} (h : A ∩ B = ∅) {x} (hxA : x ∈ A) (hxB : x ∈ B) :`
    `False`
  - `mk_eq_of_rel_bijection {A B : Set X} (R : X → X → Prop) (hAB) (hBA) : #A = #B`
- Line & plane helpers:
  - `IsLine.line_eq {L} (hL) {a b} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : line a b = L`
  - `IsLine.eq_of_mem_two {L₁ L₂} (hL₁ hL₂) {a b} (ha₁ hb₁ ha₂ hb₂ hab) : L₁ = L₂`
  - `mem_line_right_of_mem {a b c} (hc : c ∈ line a b) (hac : a ≠ c) : b ∈ line a c`
  - `mem_line_left_of_mem {a b c} (hc : c ∈ line a b) (hbc : b ≠ c) : a ∈ line b c`
  - `mem_line_left_of_mem' {a b c} (hc : c ∈ line a b) (hcb : c ≠ b) : a ∈ line c b`
  - `IsLine.exists_ne {L} (hL) (x : X) : ∃ y ∈ L, y ≠ x`
  - `IsLine.exists_two_ne {L} (hL) : ∃ a ∈ L, ∃ b ∈ L, a ≠ b`
  - `IsLine.exists_mem_not_mem_of_ne {L Λ} (hL hΛ) (hne : L ≠ Λ) : ∃ x ∈ L, x ∉ Λ`
  - `IsLine.two_le_mk {L} (hL) : 2 ≤ #L`
  - `isFlat_univ : IsFlat (Set.univ : Set X)`
  - `isFlat_line (a b : X) : IsFlat (line a b)`
  - `exists_third_point_of_three_le_mk {a b} (h3 : 3 ≤ #(line a b)) :`
    `∃ c ∈ line a b, c ≠ a ∧ c ≠ b`
  - `IsLong.exists_third_point (h3 : IsLong X 3) {a b} (hab : a ≠ b) :`
    `∃ c ∈ line a b, c ≠ a ∧ c ≠ b`
  - `exists_third_point_of_line_ne_pair {o p} (hne : line o p ≠ {o, p}) :`
    `∃ q ∈ line o p, q ≠ o ∧ q ≠ p`
  - `line_self_inter_eq_empty {p} {S} (hp : p ∉ S) : line p p ∩ S = ∅`
  - `isFlat_insert_of_line_eq_pair {F} (hF) {x} (hall : ∀ a ∈ F, line a x = {a, x}) :`
    `IsFlat (insert x F)`
  - `mem_lineUnion {S T} {z} : z ∈ lineUnion S T ↔ ∃ s ∈ S, ∃ t ∈ T, z ∈ line s t`
  - `lineUnion_line_subset_flatHull_insert {A} {a b} (ha : a ∈ A) :`
    `lineUnion A (line a b) ⊆ flatHull (insert b A)`
  - `Concurrent.of_inter_nonempty_ne {L₁ L₂} (hL₁ hL₂) (hne) (hinter) : Concurrent L₁ L₂`
  - `exists_line_and_point_not_mem_of_three_le_rank {F} (hF) (h3 : 3 ≤ rank F) :`
    `∃ Λ, IsLine Λ ∧ Λ ⊆ F ∧ ∃ x ∈ F, x ∉ Λ`
  - `exists_line_and_point_not_mem_of_isPlane {P} (hP : IsPlane P)`
  - `IsRanked.isKRanked (h : IsRanked X) (κ) : IsKRanked X κ`
  - `plane_eq_flatHull_insert_of_isKRanked_three (h3rk) {P L} (hP hL hLP) {p} (hpP hpL) :`
    `P = flatHull (insert p L)`
- Constructors: `ofThirdPoint`, `ofStrictCollinear`, `ofThirdPoint_mk_line`

## `Regularity` (§3.1)
- Definitions (Def 3.1.1, 3.1.3):
  - `IsStronglyRegular X : ∀ A, IsFlat A → A.Nonempty →`
     `∀ b ∉ A, flatHull (insert b A) = lineUnion A {b}`
  - `IsRegular X : ∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, flatHull (insert b A) = lineUnion A (line a b)`
  - `IsProregular X : ∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, line a b ≠ {a, b} →`
    `flatHull (insert b A) = lineUnion A (line a b)`
  - `IsWeaklyRegular X : ∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A,`
    `flatHull (insert b A) = ⋃ x ∈ A, flatHull {a, b, x}`
  - `IsKRegular X κ : ∀ A, #A < κ → ∀ o ∈ flatHull A, ∀ p ∉ flatHull A,`
    `flatHull (insert p A) = lineUnion (flatHull A) (line o p)`
  - `IsKProregular X κ : ∀ A, #A < κ → ∀ o ∈ flatHull A, ∀ p ∉ flatHull A, line o p ≠ {o, p} →`
    `flatHull (insert p A) = lineUnion (flatHull A) (line o p)`
- Results:
  - `isRegular_of_isStronglyRegular`, `isProregular_and_isWeaklyRegular_of_isRegular` (Prop 3.1.2)
  - `isKRegular_mono {κ₁ κ₂} (h : κ₁ ≤ κ₂)`, `isKProregular_of_isKRegular`
  - `isRegular_iff_forall_isKRegular`, `isProregular_iff_forall_isKProregular`
  - `isKRegular_iff_isKProregular_of_isLong_three (h3) (κ)` (Ex 3.1.4); `isKRegular_two` (Ex 3.1.5)
  - `isKRanked_and_hasKExchange_of_isKProregular {κ} (hX) :`
    `IsKRanked X κ ∧ HasKExchange X κ` (Prop 3.1.6)
  - `isRanked_and_hasExchange_of_isProregular (hX) : IsRanked X ∧ HasExchange X` (Cor 3.1.8)
  - `hasExchange_iff_hasKExchange_three_of_isWeaklyRegular (hW)` (Prop 3.1.9)
  - `isRegular_iff_isWeaklyRegular_and_isKRegular_three` (Prop 3.1.10)
  - `AxiomOfRegularity X`, `isRegular_iff_isKRegular_four_and_AR` (Thm 3.1.11)
  - `isRegular_iff_isKRegular_rank_univ` (Cor 3.1.12)
  - `isRegular_iff_lineUnion_three_lines_isFlat` (Ex 3.1.13)
  - `Axiom3Proregular X`, `isKProregular_three_iff_axiom3Proregular` (Prop 3.1.14)
  - `isWeaklyRegular_iff` (Ex 3.1.15); `regularity_invariance (e) (κ)` (Ex 3.1.16)

## `Parallelity` (§3.2)
- `parallelLines (P L : Set X) (x : X) := {Λ : Set X | IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ P \ L}`
  - `line_mem_parallelLines {P L} (hP) {v p} (hvP hpP hvp) (hdisj : line v p ∩ L = ∅)`
  - `parallelLines.inter_eq_empty {P L Λ} {p} (hΛ) : Λ ∩ L = ∅`
- Postulates (Def 3.2.1–3.2.2) — all quantify `∀ P L, IsPlane P → IsLine L → L ⊆ P → ∀ x ∈ P \ L`:
  - `IsProclus X` (`.Subsingleton`), `IsPlayfair X` (`∃! Λ, Λ ∈ ...`), `IsBolyai X` (`.Nonempty`),
    `IsLobachevsky X` (`∃ Λ₁ Λ₂, ... ∧ Λ₁ ≠ Λ₂`)
  - `IsKHypoparallel X κ` (`#... ≤ κ`), `IsKParallel X κ` (`#... = κ`),
    `IsKHyperparallel X κ` (`κ ≤ #...`)
  - `isKParallel_iff_hypo_and_hyper`, `isProclus_iff_isKHypoparallel_one`,
    `isPlayfair_iff_isKParallel_one`, `isBolyai_iff_isKHyperparallel_one`,
    `isLobachevsky_iff_isKHyperparallel_two`
- First-order axioms (Def 3.2.3):
  - `IsProjective X : ∀ o x y, ∀ p ∈ line x y, ∀ v ∈ line o y \ {p}, (line v p ∩ line o x).Nonempty`
  - `IsProaffine X : ∀ o x y, ∀ p ∈ line x y \ line o x,`
    `∃ u ∈ line o y, ∀ v ∈ line o y \ {u}, (line v p ∩ line o x).Nonempty`
  - `IsAffine X : ∀ o x y, ∀ p ∈ line x y \ line o x,`
    `∃ u ∈ line o y, ∀ v ∈ line o y, u = v ↔ line v p ∩ line o x = ∅`
  - `IsHyperaffine X : ∀ o x y, ∀ p ∈ line x y \ line o x, ∃ u ∈ line o y, line u p ∩ line o x = ∅`
  - `IsHyperbolic X : ∀ o x y, ∀ p ∈ line x y \ (line o x ∪ line o y),`
    `∃ u ∈ line o y, ∃ v ∈ line o y, u ≠ v ∧ line u p ∩ line o x = ∅ ∧ line v p ∩ line o x = ∅`
  - `IsInjective X : ∀ o x y, ∀ p ∈ line x y \ (line o x ∪ line o y),`
    `∀ u ∈ line o y \ {o, y}, line u p ∩ line o x = ∅`
- Implications (Ex 3.2.6–3.2.7):
  - `isHyperaffine_of_isLong_three_and_isInjective`, `isHyperbolic_of_isLong_four_and_isInjective`
  - `isKHypoparallel_zero_iff_isKParallel_zero`, `isProclus_of_isKHypoparallel_zero`,
    `isProclus_of_isPlayfair`, `isBolyai_of_isPlayfair`, `isBolyai_of_isLobachevsky`
  - `isProaffine_of_isProjective`, `isProaffine_of_isAffine`, `isHyperaffine_of_isAffine`,
    `isHyperaffine_of_isHyperbolic`, `isStronglyRegular_of_isProjective`,
    `isKHypoparallel_zero_of_isStronglyRegular`, `isKParallel_zero_iff_isProjective`,
    `IsProjective.inter_nonempty_of_subset_plane`, `isProaffine_of_isKHypoparallel_one`,
    `isAffine_of_isProaffine_and_isHyperaffine`,
    `isHyperaffine_of_isProclus_and_exists_parallel`, `isAffine_of_isKParallel_one`,
    `isBolyai_of_isLong_three_and_isHyperaffine`, `isLobachevsky_of_isLong_three_and_isHyperbolic`
- `isKRanked_three_of_isKParallel_finite {κ} (hPar) (hfin : κ < ℵ₀) : IsKRanked X 3` (Prop 3.2.8)
- `isInjective_iff_no_four_pairwise_concurrent` (Prop 3.2.9)
- `LinerEquiv.mk_parallelLines_image`, `parallelity_invariance (e) (κ)` (Ex 3.2.16)

## `Balanced` (§3.3)
- Definitions (Def 3.3.1):
  - `IsKBalancedWith X κ μ : ∀ A, IsFlat A → rank A = κ → #A = μ`
  - `IsKBalanced X κ : ∃ μ, IsKBalancedWith X κ μ`; `IsBalanced X : ∀ κ, IsKBalanced X κ`
  - `allLines X := {L | IsLine L}`; `linesInThrough F x := {L | IsLine L ∧ x ∈ L ∧ L ⊆ F}`
  - `cardSubOne κ`, `IsAdmissible k v`, `affineOrder X hAff`, `HasProjectiveOrder X n`
- Basic balanced & line lemmas:
  - `isKBalancedWith_one`, `isKBalancedWith_two_iff (μ)`, `IsKBalancedWith.mk_line`,
    `IsKBalancedWith.mk_line_pair`, `two_le_of_isKBalancedWith_two_of_isLine`,
    `line_eq_pair_of_isKBalancedWith_two_lt_three`,
    `line_eq_pair_of_isKBalanced_two_of_not_isLong_three`, `isFlat_of_forall_line_eq_pair`
  - `Concurrent.symm`, `Concurrent.ne`, `Concurrent.exists_mem_not_mem`,
    `Concurrent.isPlane_flatHull_union`, `mk_eq_of_concurrent_eq`,
    `isKBalanced_two_of_concurrent_eq`
  - Subliner transfer: `val_image_line_of_isFlat`, `mk_line_subliner_of_isFlat`,
    `IsKBalancedWith.subliner_two`, `IsProjective.subliner`, `allLinesSublinerEquiv`,
    `mk_allLines_subliner_of_isFlat`, `mk_linesInThrough_subliner_of_isFlat`,
    `rank_univ_subliner_of_isFlat`
  - Cardinal arithmetic: `cardSubOne_nat`, `cardSubOne_of_aleph0_le`, `cardSubOne_add_one`,
    `cardSubOne_le`, `one_le_cardSubOne`, `cardinal_add_right_cancel`, `cardinal_add_left_cancel`,
    `mk_sdiff_singleton_eq_sub_one`, `cardinal_mul_right_cancel`,
    `cardinal_one_add_mul_right_cancel`, `cardinal_one_add_mul_left_cancel`
  - Partitions: `mk_flat_eq_one_add_mul_linesInThrough`, `mk_linesInThrough_plane`,
    `exists_plane_of_three_le_rank_univ`
- Main theorems:
  - `balanced2_incidence_equations {μ} (h2) (hlt : μ < #X)`, `balanced2_finite_dvd` (Thm 3.3.3)
  - `isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel {μ κ} (h2) (hPar)` (Thm 3.3.7)
  - `balanced2_balanced3_structure {μ ν} (hrank3) (h2) (h3)` (Prop 3.3.8)
  - `exists_point_outside_concurrent_lines` (Claim 3.3.10),
    `isKBalanced_two_and_three_of_isKParallel_finite` (Thm 3.3.9)
  - `finite_threeLong_parallel_iff_balanced23` (Cor 3.3.11)
  - `exists_line_disjoint_of_concurrent_of_isKParallel_ge_two` (Prop 3.3.13)
  - `isKBalancedWith_infinite_of_isKBalancedWith_two` (Prop 3.3.14)
  - `isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel` (Thm 3.3.15)
  - `Question_3_3_16`; `isRanked_and_isPlaneLiner_of_isKBalancedWith_two_lt` (Prop 3.3.17)
  - `isKBalanced_two_of_isAffine (hAff : IsAffine X) : IsKBalanced X 2` (Thm 3.3.18)
  - `mk_line_of_inter_of_isProaffine_or_isProjective` (Prop 3.3.23)
  - `flatHull_union_ne_union_of_isLong_three` (Prop 3.3.24)
  - `isKBalanced_two_of_isLong_three_and_isProjective` (Cor 3.3.25)
  - `mk_line_le_add_two_of_isLong_three_and_isProaffine` (Cor 3.3.27)
  - `isKBalanced_two_of_isLong_aleph0_and_isProaffine` (Cor 3.3.28)
  - `isProaffine_of_mk_line_le_three` (Ex 3.3.29)

## `Projective` (§3.4–3.5)
- `projective_tfae` (Thm 3.4.1); `isRanked_and_hasExchange_of_isProjective` (Cor 3.4.2)
- `isProjective_iff_isKBalancedWith_three_of_isKBalancedWith_two {k : ℕ} (h2)` (Cor 3.4.3)
- `mk_eq_geom_sum_of_hasProjectiveOrder {l r : ℕ} (hOrd) (hrank)` (Cor 3.4.4)
- `IsLongFlat B κ`, `IsMaximalLongFlat B κ` (Def 3.4.5), `isLongFlat_of_subsingleton`,
  `exists_maximalLongFlat_superset`, `exists_maximalLongFlat_mem` (Rem 3.4.6)
- `line_eq_pair_of_isMaximalLongFlat_three` (Lem 3.4.7)
- `maximalLongFlat_three_disjoint_and_L_eq` (Thm 3.4.11)
- `IsNearPencil X` (Def 3.4.12),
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
- `flatHull_insert_eq_insert_of_cond4`, `hasKExchange_three_of_cond4`
- `affine_regular_tfae` (Thm 3.7.1)
- `playfair_tfae (hcard : 2 < #X)` (Thm 3.7.2):
  `[IsPlayfair X, IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3, ∀ L, IsLine L → ∀ x ∉ L, ∃! Λ, ...]`
- `isKBalanced_two_and_mk_eq_pow_dim_of_isLong_three_isAffine_isRegular` (Cor 3.7.3)
- `mk_eq_pow_dim_of_isAffine_isRegular` (Ex 3.3.20)
- `isPlayfair_iff_balanced23` (Cor 3.7.4); `isPlayfair_and_isPlaneLiner_iff` (Prop 3.7.5)
- `Axiom3Regular X : ∀ o a b u v x y z, (L o v u ∧ L a x u ∧ L o b a ∧ L b y v ∧ L x z y) →`
  `∃ s w, L o s a ∧ L o w u ∧ L s z w`
- `isKRegular_three_iff_axiom3Regular : IsKRegular X 3 ↔ Axiom3Regular X`
- `isPlayfair_iff_firstOrder` (Prop 3.7.6)

## `Injective` (§3.8)
- `exists_not_mem_finset_lines (hInf) (hPlane) (S : Finset X)`
- `exists_point_on_line_avoiding_finset (hInf) {a b} (hab) (Z : Finset X)`
- `exists_injective_subliner_of_isLong_aleph0_plane (hInf) (hPlane) {lam} (h3) (hle)` (Thm 3.8.11)
- `Question_3_8_16`, `Question_3_8_17`
-/
