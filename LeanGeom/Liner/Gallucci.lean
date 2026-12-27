import LeanGeom.Liner.Gallucci.Reguli
import LeanGeom.Liner.Gallucci.GallucciLiners
import LeanGeom.Liner.Gallucci.Pappian

/-!
# Gallucci Liners (Chapter 22, §22.1–22.3)

Barrel module re-exporting `LeanGeom.Liner.Gallucci.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted otherwise.

## `Reguli` (§22.1)
- `IsSkewFamily (ℱ : Set (Set X)) : Prop :=`
  `(∀ L ∈ ℱ, IsLine L) ∧ ∀ L ∈ ℱ, ∀ Λ ∈ ℱ, L ≠ Λ → Skew L Λ` (§22.1)
- `coplanarLines (ℱ : Set (Set X)) : Set (Set X) :=`
  `{L : Set X | IsLine L ∧ ∀ F ∈ ℱ, rank (F ∪ L) ≤ 3}` (§22.1)
- `rank_union_lines_le_four {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) : rank (L ∪ Λ) ≤ 4`
- `isPlane_flatHull_union_of_ne_of_rank_le_three {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)`
  `(hne : L ≠ Λ) (hrk : rank (L ∪ Λ) ≤ 3) : IsPlane (flatHull (L ∪ Λ))`
- `rank_union_le_three_of_inter_nonempty {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)`
  `(hinter : (L ∩ Λ).Nonempty) : rank (L ∪ Λ) ≤ 3`
- `subset_flatHull_insert_of_coplanar (h3rk : IsKRanked X 3) {L Λ : Set X} (hL : IsLine L)`
  `(hrk : rank (L ∪ Λ) ≤ 3) {x : X} (hxΛ : x ∈ Λ) (hxL : x ∉ L) : Λ ⊆ flatHull (insert x L)`
- `exists_coplanar_line_of_skew (hWM : IsWeaklyModular X) {A B : Set X} (hAB : Skew A B)`
  `{x : X} (hx : x ∈ flatHull (A ∪ B)) : ∃ L ∈ coplanarLines ({A, B} : Set (Set X)), x ∈ L`
  (Lem 22.1.1)
- `coplanarLines_pairwiseDisjoint_of_isKRanked_three (h3rk : IsKRanked X 3) {A B C : Set X}`
  `(hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :`
  `(coplanarLines ({A, B, C} : Set (Set X))).PairwiseDisjoint id` (Prop 22.1.2 (1))
- `sUnion_coplanarLines_subset_of_isKRanked_four (h4rk : IsKRanked X 4) {A B C : Set X}`
  `(hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :`
  `⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ⊆`
  `flatHull (A ∪ B) ∩ flatHull (B ∪ C) ∩ flatHull (A ∪ C)` (Prop 22.1.2 (2))
- `inter_flatHull_subset_sUnion_coplanarLines_of_isWeaklyModular (hWM : IsWeaklyModular X)`
  `{A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :`
  `(A ∩ flatHull (B ∪ C)) ∪ (B ∩ flatHull (A ∪ C)) ∪ (C ∩ flatHull (A ∪ B)) ⊆`
  `⋃₀ coplanarLines ({A, B, C} : Set (Set X))` (Prop 22.1.2 (3))
- `coplanarLines_of_isWeaklyModular_rank_four (hWM : IsWeaklyModular X) {A B C : Set X}`
  `(hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) (hrk : rank (A ∪ B ∪ C) = 4) :`
  `A ∪ B ∪ C ⊆ ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ∧`
  `⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ⊆ flatHull (A ∪ B) ∧`
  `flatHull (A ∪ B) = flatHull (B ∪ C) ∧ flatHull (B ∪ C) = flatHull (A ∪ C) ∧`
  `flatHull (A ∪ C) = flatHull (A ∪ B ∪ C)` (Prop 22.1.2 (4))
- `isSkewFamily_coplanarLines_of_isProaffine_of_isRegular (hPA : IsProaffine X)`
  `(hReg : IsRegular X) {A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :`
  `IsSkewFamily (coplanarLines ({A, B, C} : Set (Set X)))` (Prop 22.1.2 (5))
- `rank_union_three_eq_four_of_two_le_mk_coplanarLines (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C)`
  `(h2 : (2 : Cardinal.{u}) ≤ #(coplanarLines ({A, B, C} : Set (Set X)))) :`
  `rank (A ∪ B ∪ C) = 4` (Prop 22.1.2 (6))
- `IsRegulus (ℛ : Set (Set X)) : Prop :=`
  `(3 : Cardinal.{u}) ≤ #ℛ ∧ ∃ A B C : Set X, Skew A B ∧ Skew B C ∧ Skew A C ∧`
  `ℛ = coplanarLines ({A, B, C} : Set (Set X))` (Def 22.1.3)

## `GallucciLiners` (§22.2)
- `IsGallucciConfig (L : Fin 8 → Set X) : Prop :=`
  `(∀ i, IsLine (L i)) ∧ Function.Injective L ∧`
  `∀ i j : Fin 8, i ≠ j → i.val - j.val < 7 → j.val - i.val < 7 →`
  `(i.val % 2 = j.val % 2 → rank (L i ∪ L j) = 4) ∧`
  `(i.val % 2 ≠ j.val % 2 → rank (L i ∪ L j) = 3)` (Def 22.2.1 (1))
- `IsGallucci (X : Type u) [Liner X] : Prop :=`
  `∀ L : Fin 8 → Set X, IsGallucciConfig L → Coplanar (L 0) (L 7)` (Def 22.2.1 (2))
- `isGallucci_of_rank_le_three (hrk : rank (Set.univ : Set X) ≤ 3) : IsGallucci X` (Ex 22.2.2)
- `gallucci_regulus_dual (hG : IsGallucci X) (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{ℛ : Set (Set X)} (hℛ : IsRegulus ℛ) :`
  `IsRegulus (coplanarLines ℛ) ∧`
  `(∀ A ∈ ℛ, ∀ B ∈ ℛ, ∀ C ∈ ℛ, A ≠ B → A ≠ C → B ≠ C →`
  `coplanarLines ℛ = coplanarLines ({A, B, C} : Set (Set X))) ∧`
  `coplanarLines (coplanarLines ℛ) = ℛ ∧ ⋃₀ ℛ = ⋃₀ (coplanarLines ℛ)` (Thm 22.2.3)

## `Pappian` (§22.3)
- `isGallucci_of_isPappian_of_isProjective (hPap : IsPappian X) (hProj : IsProjective X) :`
  `IsGallucci X` (Thm 22.3.1)
- `isGallucci_of_isPappian_of_isProaffine_of_isRegular (hPap : IsPappian X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) : IsGallucci X` (Thm 22.3.2)
- `isGallucci_iff_isPappian_of_isLong_three_isProaffine_isRegular (h3 : IsLong X 3)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) (hrk_ne3 : rank (Set.univ : Set X) ≠ 3) :`
  `IsGallucci X ↔ IsPappian X` (Thm 22.3.3)
-/
