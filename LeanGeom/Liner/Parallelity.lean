import LeanGeom.Liner.Parallelity.Subparallel
import LeanGeom.Liner.Parallelity.Parallel
import LeanGeom.Liner.Parallelity.Modular
import LeanGeom.Liner.Parallelity.Proaffine
import LeanGeom.Liner.Parallelity.Affine
import LeanGeom.Liner.Parallelity.Parallelograms
import LeanGeom.Liner.Parallelity.Boolean
import LeanGeom.Liner.Parallelity.HyperBolyai

/-!
# Parallelity in Liners (Chapter 6, §6.1–6.9)

Barrel module re-exporting `LeanGeom.Liner.Parallelity.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.

## `Subparallel` (§6.1)
- `IsSubparallel (A B : Set X) := ∀ a ∈ A, A ⊆ flatHull (insert a B)` (Def 6.1.1)
- `isSubparallel_of_subset {A B} (hAB : A ⊆ B) : IsSubparallel A B`
- `isSubparallel_iff_subset_of_inter_nonempty {A B} (hB) (hAB) : IsSubparallel A B ↔ A ⊆ B`
  (Lem 6.1.2)
- `isSubparallel_iff_forall_line {A B} (hA) :`
  `IsSubparallel A B ↔ ∀ a ∈ A, ∀ b ∈ A, IsSubparallel (line a b) B` (Ex 6.1.3)
- `isSubparallel_tfae {κ} (hX : IsKRanked X κ) {A B} (hB) (hBrk : rank B < κ)` (Thm 6.1.4 (1)–(3))
- `isSubparallel_cond3_imp_cond4 {κ} (hX) {A B} (hBrk) (h3)` (Thm 6.1.4 (3) → (4))
- `isSubparallel_tfae_finite {κ} (hX) {A B} (hB) (hBrk) (hBfin : rank B < ℵ₀)` (Thm 6.1.4 (1)–(4))
- `isSubparallel_comm_of_rank_eq {κ} (hX) (hκ : κ < ℵ₀) {A B} (hA) (hB) (hrk) (hBrk) :`
  `IsSubparallel A B ↔ IsSubparallel B A` (Cor 6.1.5)
- `eq_of_isSubparallel_of_rank_eq_of_inter_nonempty {A B} (hX) (hA) (hB) (hsub) (hrk) (hfin)`
  `(hinter) : A = B` (Cor 6.1.7)
- `rank_le_of_isSubparallel {κ} (hX) {A B} (hA) (hB) (hBrk) (hsub) (hBne) : rank A ≤ rank B`
  (Prop 6.1.8)
- `IsFlatFun.isSubparallel_image {Y} [Liner Y] {f : X → Y} (hf) {A B} (hsub) :`
  `IsSubparallel (f '' A) (f '' B)` (Prop 6.1.9)

## `Parallel` (§6.2)
- `IsParallel (A B : Set X) := IsSubparallel A B ∧ IsSubparallel B A` (Def 6.2.1)
- `isParallel_refl (A)`, `isParallel_symm {A B} (h)`
- `isParallel_tfae {κ} (hX) {A B} (hA) (hB) (hAne) (hBne) (hmax)` (Thm 6.2.2 (1)–(3))
- `isParallel_tfae_finite {κ} (hX) {A B} (hA) (hB) (hAne) (hBne) (hmax) (hmin)` (Thm 6.2.2 (1)–(4))
- `isParallel_singleton (a b : X) : IsParallel {a} {b}` (Cor 6.2.3)
- `rank_eq_of_isParallel {κ} (hX) {A B} (hA) (hB) (hpos) (hlt) (hpar) : rank A = rank B`
  (Cor 6.2.4)
- `isParallel_iff_eq_of_inter_nonempty {A B} (hA) (hB) (hAB) : IsParallel A B ↔ A = B` (Prop 6.2.5)
- `isParallel_lines_iff (h3 : IsKRanked X 3) {L Λ} (hL) (hΛ) :`
  `IsParallel L Λ ↔ rank (L ∪ Λ) ≤ 3 ∧ (L = Λ ∨ L ∩ Λ = ∅)` (Cor 6.2.6)
- `isParallel_trans_lines_of_isProclus (hP : IsProclus X) {A B C} (hA) (hB) (hC) (hAB) (hBC)`
  `(hAC : rank (A ∪ C) ≤ 3) : IsParallel A C` (Cor 6.2.7)
- `isLong_three_of_isKBalanced_two_of_disjoint_isSubparallel (h2) {A B} (hA) (hdisj) (hsub) :`
  `IsLong X 3` (Prop 6.2.8)
- `IsFlatFun.isParallel_image {Y} [Liner Y] {f : X → Y} (hf) {A B} (hpar) :`
  `IsParallel (f '' A) (f '' B)` (Cor 6.2.9)

## `Modular` (§6.3–6.4)
- `isSubparallel_tfae_of_isModular (hM : IsModular X) {A B} (hA) (hB)` (Prop 6.3.1)
- `isParallel_tfae_of_isModular (hM : IsModular X) {A B} (hA) (hB)` (Cor 6.3.2)
- `isSubparallel_inter_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B C} (hB) (hC) (hBC)`
  `(hsub) : IsSubparallel (A ∩ C) (B ∩ C)` (Prop 6.4.1)
- `isParallel_inter_of_isWeaklyModular (hWM) {A B C} (hA) (hB) (hC) (hAC) (hBC) (hpar) :`
  `IsParallel (A ∩ C) (B ∩ C)` (Cor 6.4.2)
- `isSubparallel_disjoint_tfae_of_isWeaklyModular (hWM) {A B} (hA) (hB) (hdisj) (hBne)`
  (Prop 6.4.3)

## `Proaffine` (§6.5)
- `isProaffine_tfae_of_isRegular (hReg : IsRegular X)` (Thm 6.5.1)
- `isParallel_trans_lines_of_isProaffine_of_isRegular (hPA) (hReg) {A B C} (hA) (hB) (hC)`
  `(hAB) (hBC) : IsParallel A C` (Thm 6.5.2)
- `isSubparallel_trans_of_isProaffine_of_isRegular (hPA) (hReg) {A B C} (hA) (hB) (hC)`
  `(hAB) (hBC) : IsSubparallel A C` (Cor 6.5.4)
- `isParallel_trans_of_isProaffine_of_isRegular (hPA) (hReg) {A B C} (hA) (hB) (hC)`
  `(hAB) (hBC) : IsParallel A C` (Cor 6.5.6)
- `exists_unique_inter_of_isParallel_of_isProaffine_of_isRegular (hPA) (hReg) {A B L} (hA) (hB)`
  `(hL) (hpar) (hLsub) (hLA) : ∃! b, b ∈ L ∩ B` (Thm 6.5.8)
- `isSubparallel_union_line_of_rank_lt_aleph0 (hPA) (hReg) {A B L} (hA) (hB) (hL) (hAfin)`
  `(hAB) (hLB) (hLA) : IsSubparallel (flatHull (A ∪ L)) B` (Lem 6.5.10)
- `isSubparallel_union_line (hPA) (hReg) {A B L} (hA) (hB) (hL) (hAB) (hLB) (hAL) :`
  `IsSubparallel (flatHull (A ∪ L)) B` (Lem 6.5.11)
- `isSubparallel_iff_exists_generating_lines (hPA) (hReg) {A B} (hA) (hB) (hAne)` (Thm 6.5.9)

## `Affine` (§6.6)
- `isAffine_tfae_of_isRegular (hReg : IsRegular X)` (Thm 6.6.1)
- `existsUnique_parallel_line_of_isPlayfair (hPf : IsPlayfair X) {L} (hL) {x} (hx) :`
  `∃! Λ, IsLine Λ ∧ x ∈ Λ ∧ IsParallel Λ L` (Thm 6.6.2)
- `existsUnique_parallel_flat_of_isPlayfair_of_isRegular (hPf) (hReg) {A} (hA) (x : X) :`
  `∃! B, IsFlat B ∧ x ∈ B ∧ IsParallel B A` (Cor 6.6.3)
- `isPlayfair_and_isRegular_iff (X : Type u) [Liner X]` (Thm 6.6.4)
- `isRegular_flatHull_union_three_parallel_lines (hPf) {A B C} (hA) (hB) (hC) (hAB) (hBC) (hAC) :`
  `IsRegular (flatHull (A ∪ B ∪ C))` (Prop 6.6.5)

## `Parallelograms` (§6.7)
- `IsTriangle (a b c : X) := rank ({a, b, c} : Set X) = 3` (Def 6.7.1)
  - `IsTriangle.mk_eq_three` (Ex 6.7.2), `ne_ab`, `ne_bc`, `ne_ac`,
    `not_mem_line_ab`, `not_mem_line_bc`, `not_mem_line_ac`
- `IsParallelogram (a b c d : X)` (Def 6.7.3)
  - `IsParallelogram.inter_ab_cd`, `inter_bc_ad`, `rank_le_three`
  - `isParallelogram_iff_of_isKRanked_three (h3 : IsKRanked X 3) (a b c d : X)` (Prop 6.7.4)
  - Symmetries (Ex 6.7.5): `adcb`, `badc`, `bcda`, `cbad`, `cdab`, `dabc`, `dcba`
  - Subtriangles (Ex 6.7.6): `isTriangle_abc`, `isTriangle_abd`, `isTriangle_acd`, `isTriangle_bcd`
- `exists_parallelogram_of_isKParallel_finite {κ} (hPar) (hpos) (hfin) {a b c} (ht) :`
  `∃ d, IsParallelogram a b c d` (Prop 6.7.7)
- `isPlayfair_iff_unique_parallelogram :`
  `IsPlayfair X ↔ IsAffine X ∧ IsKRanked X 3 ∧ ∀ a b c, IsTriangle a b c → ∃! d, ...` (Thm 6.7.8)

## `Boolean` (§6.8)
- `IsBooleanParallelogram (a b c d : X) :=`
  `IsParallelogram a b c d ∧ IsParallel (line a c) (line b d)` (Def 6.8.1)
- `exists_unique_nonBoolean_parallelogram_of_isSteiner (hS) (hAff) (h3rk) {a b c} (ht)` (Prop 6.8.2)
- `exists_parallelogram_of_isLong_three_isKRanked_three_isAffine (h3long)`
  `(h3rk) (hAff) {a b c} (ht)` (Cor 6.8.3)
- `isPlayfair_iff_no_booleanParallelogram_of_isSteiner (hS)` (Cor 6.8.4)
- `exists_booleanParallelogram_of_mk_plane_gt {m₂ : ℕ} {μ₃} (h2) (h3) (h3rk) (hgt) {a b c} (ht)`
  (Prop 6.8.5)
- `exists_parallelogram_of_mk_plane_ge_sq {m₂ : ℕ} {μ₃} (h2) (h3) (h3rk) (hge) {a b c} (ht)`
  (Prop 6.8.5)
- `exists_booleanParallelogram_of_isSteiner_plane (hS) (h3rk) (hPl) (hgt : 9 < #X) {a b c} (ht)`
  (Cor 6.8.6)
- `IsBoolean (X : Type u) [Liner X]` (Def 6.8.7)
- `isBoolean_iff_forall_parallelogram_boolean (h3rk : IsKRanked X 3)` (Thm 6.8.8)

## `HyperBolyai` (§6.9)
- `IsHyperBolyai (X : Type u) [Liner X]` (Def 6.9.1)
- `isBolyai_of_isHyperBolyai (hHB) : IsBolyai X` (Prop 6.9.2 (1))
- `isHyperaffine_of_isHyperBolyai (hHB) : IsHyperaffine X` (Prop 6.9.2 (2))
- `isPlayfair_iff_isProclus_and_isHyperBolyai : IsPlayfair X ↔ IsProclus X ∧ IsHyperBolyai X`
  (Prop 6.9.2 (4))
- `isHyperaffine_iff_concurrent` (Prop 6.9.4)
- `isHyperBolyai_iff_isLong_three_and_isHyperaffine_and_isKRanked_three (hcard : 2 < #X)`
  (Thm 6.9.5)
- `exists_parallelogram_of_isHyperBolyai (hHB) {a b c} (ht) : ∃ d, IsParallelogram a b c d`
  (Prop 6.9.6)
-/
