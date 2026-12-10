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
- `IsSubparallel (A B : Set X) : Prop := ∀ a ∈ A, A ⊆ flatHull (insert a B)` (Def 6.1.1)
- `isSubparallel_of_subset {A B} (hAB : A ⊆ B) : IsSubparallel A B`
- `isSubparallel_iff_subset_of_inter_nonempty {A B} (hB : IsFlat B) (hAB : (A ∩ B).Nonempty) :`
  `IsSubparallel A B ↔ A ⊆ B` (Lem 6.1.2)
- `isSubparallel_iff_forall_line {A B} (hA : IsFlat A) :`
  `IsSubparallel A B ↔ ∀ a ∈ A, ∀ b ∈ A, IsSubparallel (line a b) B` (Ex 6.1.3)
- `isSubparallel_tfae {κ} (hX : IsKRanked X κ) {A B} (hB : IsFlat B) (hBrk : rank B < κ) :`
  `List.TFAE` (Thm 6.1.4 (1)–(3)):
  1. `IsSubparallel A B`
  2. `A ⊆ B ∨ ∃ a ∈ A, A ⊆ flatHull (insert a B) \ B`
  3. `A ⊆ B ∨ (A ∩ B = ∅ ∧ relRank B A = 1)`
- `isSubparallel_cond3_imp_cond4 {κ} (hX : IsKRanked X κ) {A B} (hBrk : rank B < κ)`
  `(h3 : A ⊆ B ∨ (A ∩ B = ∅ ∧ relRank B A = 1)) :`
  `A ⊆ B ∨ (A ∩ B = ∅ ∧ rank (A ∪ B) = rank B + 1)` (Thm 6.1.4 (3) → (4))
- `isSubparallel_tfae_finite {κ} (hX : IsKRanked X κ) {A B} (hB : IsFlat B)`
  `(hBrk : rank B < κ) (hBfin : rank B < ℵ₀) : List.TFAE` (Thm 6.1.4 (1)–(4)):
  1–3. same as `isSubparallel_tfae`
  4. `A ⊆ B ∨ (A ∩ B = ∅ ∧ rank (A ∪ B) = rank B + 1)`
- `isSubparallel_comm_of_rank_eq {κ} (hX : IsKRanked X κ) (hκ : κ < ℵ₀)`
  `{A B} (hA : IsFlat A) (hB : IsFlat B) (hrk : rank A = rank B) (hBrk : rank B < κ) :`
  `IsSubparallel A B ↔ IsSubparallel B A` (Cor 6.1.5)
- `eq_of_isSubparallel_of_rank_eq_of_inter_nonempty {A B} (hX : IsKRanked X (rank B))`
  `(hA : IsFlat A) (hB : IsFlat B) (hsub : IsSubparallel A B) (hrk : rank A = rank B)`
  `(hfin : rank B < ℵ₀) (hinter : (A ∩ B).Nonempty) : A = B` (Cor 6.1.7)
- `rank_le_of_isSubparallel {κ} (hX : IsKRanked X κ) {A B} (hA : IsFlat A) (hB : IsFlat B)`
  `(hBrk : rank B < κ) (hsub : IsSubparallel A B) (hBne : B.Nonempty) : rank A ≤ rank B`
  (Prop 6.1.8)
- `IsFlatFun.isSubparallel_image {Y : Type u} [Liner Y] {f : X → Y} (hf : IsFlatFun f)`
  `{A B} (hsub : IsSubparallel A B) : IsSubparallel (f '' A) (f '' B)` (Prop 6.1.9)

## `Parallel` (§6.2)
- `IsParallel (A B : Set X) : Prop := IsSubparallel A B ∧ IsSubparallel B A` (Def 6.2.1)
- `isParallel_refl (A : Set X) : IsParallel A A`
- `isParallel_symm {A B} (h : IsParallel A B) : IsParallel B A`
- `isParallel_tfae {κ} (hX : IsKRanked X κ) {A B} (hA : IsFlat A) (hB : IsFlat B)`
  `(hAne : A.Nonempty) (hBne : B.Nonempty) (hmax : max (rank A) (rank B) < κ) :`
  `List.TFAE` (Thm 6.2.2 (1)–(3)):
  1. `IsParallel A B`
  2. `A = B ∨ (∃ a ∈ A, A ⊆ flatHull (insert a B) \ B) ∧`
     `(∃ b ∈ B, B ⊆ flatHull (insert b A) \ A)`
  3. `A = B ∨ (A ∩ B = ∅ ∧ relRank B A = 1 ∧ relRank A B = 1)`
- `isParallel_tfae_finite {κ} (hX : IsKRanked X κ) {A B} (hA : IsFlat A) (hB : IsFlat B)`
  `(hAne : A.Nonempty) (hBne : B.Nonempty) (hmax : max (rank A) (rank B) < κ)`
  `(hmin : min (rank A) (rank B) < ℵ₀) : List.TFAE` (Thm 6.2.2 (1)–(4)):
  1–3. same as `isParallel_tfae`
  4. `A = B ∨ (A ∩ B = ∅ ∧ rank A + 1 = rank (A ∪ B) ∧ rank (A ∪ B) = rank B + 1)`
- `isParallel_singleton (a b : X) : IsParallel ({a} : Set X) {b}` (Cor 6.2.3)
- `rank_eq_of_isParallel {κ} (hX : IsKRanked X κ) {A B} (hA : IsFlat A) (hB : IsFlat B)`
  `(hpos : 0 < min (rank A) (rank B)) (hlt : min (rank A) (rank B) < κ)`
  `(hpar : IsParallel A B) : rank A = rank B` (Cor 6.2.4)
- `isParallel_iff_eq_of_inter_nonempty {A B} (hA : IsFlat A) (hB : IsFlat B)`
  `(hAB : (A ∩ B).Nonempty) : IsParallel A B ↔ A = B` (Prop 6.2.5)
- `isParallel_lines_iff (h3 : IsKRanked X 3) {L Λ} (hL : IsLine L) (hΛ : IsLine Λ) :`
  `IsParallel L Λ ↔ rank (L ∪ Λ) ≤ 3 ∧ (L = Λ ∨ L ∩ Λ = ∅)` (Cor 6.2.6)
- `isParallel_trans_lines_of_isProclus (hP : IsProclus X) {A B C}`
  `(hA : IsLine A) (hB : IsLine B) (hC : IsLine C)`
  `(hAB : IsParallel A B) (hBC : IsParallel B C) (hAC : rank (A ∪ C) ≤ 3) :`
  `IsParallel A C` (Cor 6.2.7)
- `isLong_three_of_isKBalanced_two_of_disjoint_isSubparallel (h2 : IsKBalanced X 2)`
  `{A B} (hA : 2 ≤ #A) (hdisj : A ∩ B = ∅) (hsub : IsSubparallel A B) : IsLong X 3`
  (Prop 6.2.8, strengthened)
- `IsFlatFun.isParallel_image {Y : Type u} [Liner Y] {f : X → Y} (hf : IsFlatFun f)`
  `{A B} (hpar : IsParallel A B) : IsParallel (f '' A) (f '' B)` (Cor 6.2.9)

## `Modular` (§6.3–6.4)
- `isSubparallel_tfae_of_isModular (hM : IsModular X) {A B} (hA : IsFlat A) (hB : IsFlat B) :`
  `List.TFAE [IsSubparallel A B, A ⊆ B ∨ rank A = 1, A ⊆ B ∨ rank A ≤ 1]` (Prop 6.3.1)
- `isParallel_tfae_of_isModular (hM : IsModular X) {A B} (hA : IsFlat A) (hB : IsFlat B) :`
  `List.TFAE [IsParallel A B, A = B ∨ max (rank A) (rank B) = 1,`
  `A = B ∨ max (rank A) (rank B) ≤ 1]` (Cor 6.3.2)
- `isSubparallel_inter_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B C}`
  `(hB : IsFlat B) (hC : IsFlat C) (hBC : (B ∩ C).Nonempty) (hsub : IsSubparallel A B) :`
  `IsSubparallel (A ∩ C) (B ∩ C)` (Prop 6.4.1)
- `isParallel_inter_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B C}`
  `(hA : IsFlat A) (hB : IsFlat B) (hC : IsFlat C)`
  `(hAC : (A ∩ C).Nonempty) (hBC : (B ∩ C).Nonempty) (hpar : IsParallel A B) :`
  `IsParallel (A ∩ C) (B ∩ C)` (Cor 6.4.2)
- `isSubparallel_disjoint_tfae_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B}`
  `(hA : IsFlat A) (hB : IsFlat B) (hdisj : A ∩ B = ∅) (hBne : B.Nonempty) :`
  `List.TFAE` (Prop 6.4.3):
  1. `IsSubparallel A B`
  2. `∀ b ∈ B, IsParallel A (B ∩ flatHull (insert b A))`
  3. `∃ C, IsFlat C ∧ C ⊆ B ∧ IsParallel A C`
  4. `∀ a ∈ A, ∀ x ∈ A, ∀ b ∈ B, ∃ y ∈ B, IsParallel (line a x) (line b y)`

## `Proaffine` (§6.5)
- `isProaffine_tfae_of_isRegular (hReg : IsRegular X) : List.TFAE` (Thm 6.5.1):
  1. `IsProaffine X`
  2. `∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, ∀ p ∈ flatHull (insert b A) \ A,`
     `∃ u ∈ line a b, ∀ v ∈ line a b, v ≠ u → (line v p ∩ A).Nonempty`
  3. `∀ A, IsFlat A → ∀ b ∉ A, ∀ B B', IsFlat B → IsFlat B' → b ∈ B → b ∈ B' →`
     `IsParallel B A → IsParallel B' A → B = B'`
- `isParallel_trans_lines_of_isProaffine_of_isRegular (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)`
  `(hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C` (Thm 6.5.2)
- `isSubparallel_trans_of_isProaffine_of_isRegular (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C} (hA : IsFlat A) (hB : IsFlat B) (hC : IsFlat C)`
  `(hAB : IsSubparallel A B) (hBC : IsSubparallel B C) : IsSubparallel A C` (Cor 6.5.4)
- `isParallel_trans_of_isProaffine_of_isRegular (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C} (hA : IsFlat A) (hB : IsFlat B) (hC : IsFlat C)`
  `(hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C` (Cor 6.5.6)
- `exists_unique_inter_of_isParallel_of_isProaffine_of_isRegular`
  `(hPA : IsProaffine X) (hReg : IsRegular X) {A B L} (hA : IsFlat A) (hB : IsFlat B)`
  `(hL : IsLine L) (hpar : IsParallel A B) (hLsub : L ⊆ flatHull (A ∪ B))`
  `(hLA : ∃! a, a ∈ L ∩ A) : ∃! b, b ∈ L ∩ B` (Thm 6.5.8)
- `isSubparallel_union_line_of_rank_lt_aleph0 (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B L} (hA : IsFlat A) (hB : IsFlat B) (hL : IsLine L) (hAfin : rank A < ℵ₀)`
  `(hAB : IsSubparallel A B) (hLB : IsSubparallel L B) (hLA : (L ∩ A).Nonempty) :`
  `IsSubparallel (flatHull (A ∪ L)) B` (Lem 6.5.10)
- `isSubparallel_union_line (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B L} (hA : IsFlat A) (hB : IsFlat B) (hL : IsLine L)`
  `(hAB : IsSubparallel A B) (hLB : IsSubparallel L B) (hAL : (A ∩ L).Nonempty) :`
  `IsSubparallel (flatHull (A ∪ L)) B` (Lem 6.5.11)
- `isSubparallel_iff_exists_generating_lines (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B} (hA : IsFlat A) (hB : IsFlat B) (hAne : A.Nonempty) :`
  `IsSubparallel A B ↔ ∃ a ∈ A, ∃ Λ ⊆ A, A = flatHull Λ ∧ ∀ x ∈ Λ, IsSubparallel (line a x) B`
  (Thm 6.5.9)

## `Affine` (§6.6)
- `isAffine_tfae_of_isRegular (hReg : IsRegular X) : List.TFAE` (Thm 6.6.1):
  1. `IsAffine X`
  2. `∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, ∀ p ∈ flatHull (insert b A) \ A,`
     `∃! u, u ∈ line a b ∧ line u p ∩ A = ∅`
  3. `∀ A, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, line a b ≠ {a, b} →`
     `∃! B, IsFlat B ∧ b ∈ B ∧ IsParallel B A`
- `existsUnique_parallel_line_of_isPlayfair (hPf : IsPlayfair X) {L} (hL : IsLine L)`
  `{x} (hx : x ∉ L) : ∃! Λ, IsLine Λ ∧ x ∈ Λ ∧ IsParallel Λ L` (Thm 6.6.2)
- `existsUnique_parallel_flat_of_isPlayfair_of_isRegular (hPf : IsPlayfair X)`
  `(hReg : IsRegular X) {A} (hA : IsFlat A) (x : X) :`
  `∃! B, IsFlat B ∧ x ∈ B ∧ IsParallel B A` (Cor 6.6.3)
- `isPlayfair_and_isRegular_iff (X : Type u) [Liner X] :`
  `(IsPlayfair X ∧ IsRegular X) ↔ (IsBolyai X ∧ IsKRanked X 3 ∧`
  `∀ A B C, IsLine A → IsLine B → IsLine C → IsParallel A B → IsParallel B C → IsParallel A C)`
  (Thm 6.6.4)
- `isRegular_flatHull_union_three_parallel_lines (hPf : IsPlayfair X) {A B C}`
  `(hA : IsLine A) (hB : IsLine B) (hC : IsLine C)`
  `(hAB : IsParallel A B) (hBC : IsParallel B C) (hAC : IsParallel A C) :`
  `IsRegular (flatHull (A ∪ B ∪ C))` (Prop 6.6.5)

## `Parallelograms` (§6.7)
- `IsTriangle (a b c : X) : Prop := rank ({a, b, c} : Set X) = 3` (Def 6.7.1)
  - `IsTriangle.mk_eq_three {a b c} (h) : #({a, b, c} : Set X) = 3` (Ex 6.7.2)
  - `IsTriangle.ne_ab : a ≠ b`, `ne_bc : b ≠ c`, `ne_ac : a ≠ c`
  - `IsTriangle.not_mem_line_ab : c ∉ line a b`, `not_mem_line_bc : a ∉ line b c`,
    `not_mem_line_ac : b ∉ line a c`
- `IsParallelogram (a b c d : X) : Prop :=`
  `IsParallel (line a b) (line c d) ∧ line a b ≠ line c d ∧`
  `IsParallel (line b c) (line a d) ∧ line b c ≠ line a d` (Def 6.7.3)
  - `IsParallelogram.inter_ab_cd : line a b ∩ line c d = ∅`
  - `IsParallelogram.inter_bc_ad : line b c ∩ line a d = ∅`
  - `IsParallelogram.rank_le_three : rank ({a, b, c, d} : Set X) ≤ 3`
  - `isParallelogram_iff_of_isKRanked_three (h3 : IsKRanked X 3) (a b c d : X) :`
    `IsParallelogram a b c d ↔`
    `line a b ∩ line c d = ∅ ∧ line b c ∩ line a d = ∅ ∧ rank ({a, b, c, d} : Set X) ≤ 3`
    (Prop 6.7.4)
  - Symmetries (Ex 6.7.5): `adcb`, `badc`, `bcda`, `cbad`, `cdab`, `dabc`, `dcba`
  - Subtriangles (Ex 6.7.6): `isTriangle_abc`, `isTriangle_abd`, `isTriangle_acd`, `isTriangle_bcd`
- `exists_parallelogram_of_isKParallel_finite {κ} (hPar : IsKParallel X κ)`
  `(hpos : 0 < κ) (hfin : κ < ℵ₀) {a b c} (ht : IsTriangle a b c) :`
  `∃ d : X, IsParallelogram a b c d` (Prop 6.7.7)
- `isPlayfair_iff_unique_parallelogram :`
  `IsPlayfair X ↔ IsAffine X ∧ IsKRanked X 3 ∧`
  `∀ a b c : X, IsTriangle a b c → ∃! d, IsParallelogram a b c d` (Thm 6.7.8)

## `Boolean` (§6.8)
- `IsBooleanParallelogram (a b c d : X) : Prop :=`
  `IsParallelogram a b c d ∧ IsParallel (line a c) (line b d)` (Def 6.8.1)
- `exists_unique_nonBoolean_parallelogram_of_isSteiner (hS : IsSteiner X)`
  `(hAff : IsAffine X) (h3rk : IsKRanked X 3) {a b c} (ht : IsTriangle a b c) :`
  `∃! d : X, IsParallelogram a b c d ∧ ¬ IsBooleanParallelogram a b c d` (Prop 6.8.2)
- `exists_parallelogram_of_isLong_three_isKRanked_three_isAffine (h3long : IsLong X 3)`
  `(h3rk : IsKRanked X 3) (hAff : IsAffine X) {a b c} (ht : IsTriangle a b c) :`
  `∃ d : X, IsParallelogram a b c d` (Cor 6.8.3)
- `isPlayfair_iff_no_booleanParallelogram_of_isSteiner (hS : IsSteiner X) :`
  `IsPlayfair X ↔ IsAffine X ∧ IsKRanked X 3 ∧ ∀ a b c d : X, ¬ IsBooleanParallelogram a b c d`
  (Cor 6.8.4)
- `exists_booleanParallelogram_of_mk_plane_gt {m₂ : ℕ} {μ₃ : Cardinal.{u}}`
  `(h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 μ₃) (h3rk : IsKRanked X 3)`
  `(hgt : ((3 + 3 * (m₂ - 2) + 3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) < μ₃)`
  `{a b c} (ht : IsTriangle a b c) : ∃ d : X, IsBooleanParallelogram a b c d`
  (Prop 6.8.5, Boolean case)
- `exists_parallelogram_of_mk_plane_ge_sq {m₂ : ℕ} {μ₃ : Cardinal.{u}}`
  `(h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 μ₃) (h3rk : IsKRanked X 3)`
  `(hge : ((m₂ ^ 2 : ℕ) : Cardinal.{u}) ≤ μ₃)`
  `{a b c} (ht : IsTriangle a b c) : ∃ d : X, IsParallelogram a b c d`
  (Prop 6.8.5, general case)
- `exists_booleanParallelogram_of_isSteiner_plane (hS : IsSteiner X) (h3rk : IsKRanked X 3)`
  `(hPl : IsPlaneLiner X) (hgt : 9 < #X) {a b c} (ht : IsTriangle a b c) :`
  `∃ d : X, IsBooleanParallelogram a b c d` (Cor 6.8.6)
- `IsBoolean (X : Type u) [Liner X] : Prop :=`
  `∀ a b c d : X, line a b ∩ line c d = ∅ → line b c ∩ line a d = ∅ → line a c ∩ line b d = ∅`
  (Def 6.8.7)
- `isBoolean_iff_forall_parallelogram_boolean (h3rk : IsKRanked X 3) :`
  `IsBoolean X ↔ ∀ a b c d : X, IsParallelogram a b c d → IsBooleanParallelogram a b c d`
  (Thm 6.8.8)

## `HyperBolyai` (§6.9)
- `IsHyperBolyai (X : Type u) [Liner X] : Prop :=`
  `∀ P A B, IsPlane P → Concurrent A B → A ⊆ P → B ⊆ P →`
  `∀ p ∈ P \ B, ∃ Λ, IsLine Λ ∧ p ∈ Λ ∧ (∃! a, a ∈ Λ ∩ A) ∧ IsParallel Λ B` (Def 6.9.1)
- `isBolyai_of_isHyperBolyai (hHB : IsHyperBolyai X) : IsBolyai X` (Prop 6.9.2 (1))
- `isHyperaffine_of_isHyperBolyai (hHB : IsHyperBolyai X) : IsHyperaffine X` (Prop 6.9.2 (2))
- `isPlayfair_iff_isProclus_and_isHyperBolyai : IsPlayfair X ↔ IsProclus X ∧ IsHyperBolyai X`
  (Prop 6.9.2 (4))
- `isHyperaffine_iff_concurrent :`
  `IsHyperaffine X ↔ ∀ A B, Concurrent A B → ∀ p ∈ flatHull (A ∪ B) \ (A ∪ B),`
  `∃ a ∈ A, line a p ∩ B = ∅` (Prop 6.9.4)
- `isHyperBolyai_iff_isLong_three_and_isHyperaffine_and_isKRanked_three (hcard : 2 < #X) :`
  `IsHyperBolyai X ↔ IsLong X 3 ∧ IsHyperaffine X ∧ IsKRanked X 3` (Thm 6.9.5)
- `exists_parallelogram_of_isHyperBolyai (hHB : IsHyperBolyai X)`
  `{a b c} (ht : IsTriangle a b c) : ∃ d : X, IsParallelogram a b c d` (Prop 6.9.6)
-/
