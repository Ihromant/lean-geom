import LeanGeom.Liner.Modularity.Submodularity
import LeanGeom.Liner.Modularity.Modular
import LeanGeom.Liner.Modularity.Partitions
import LeanGeom.Liner.Modularity.DoyenHubaut
import LeanGeom.Liner.Modularity.Regularity

/-!
# Modularity in Liners (Chapter 5, §5.1–5.6)

Barrel module re-exporting `LeanGeom.Liner.Modularity.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.

## `Submodularity` (§5.1–5.2)
- `rank_submodular (hX : IsRanked X) (A B : Set X) :`
  `rank (A ∩ B) + rank (A ∪ B) ≤ rank A + rank B` (Thm 5.1.1 (1))
- `rank_submodular_of_infinite (hX : IsRanked X) {A B : Set X} (hInf : ℵ₀ ≤ rank (A ∪ B)) :`
  `rank (A ∩ B) + rank (A ∪ B) = rank A + rank B` (Thm 5.1.1 (2))
- `IsModularPair (A B : Set X) := rank (A ∪ B) + rank (A ∩ B) = rank A + rank B` (Def 5.2.1)
- `isModularPair_of_flatHull_inter (hX : IsRanked X) {A B : Set X}`
  `(hAC : ∀ C ⊆ A, A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C))`
  `(hBD : ∀ D ⊆ B, flatHull (D ∪ A) ∩ B = flatHull (D ∪ (A ∩ B))) : IsModularPair A B` (Lem 5.2.2)
- `flatHull_union_inter_subset_of_finite (hW : IsWeaklyRegular X) (hEx : HasExchange X)`
  `{A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAB : (A ∩ B).Nonempty)`
  `(F : Finset X) (hFB : (F : Set X) ⊆ B) :`
  `flatHull ((F : Set X) ∪ A) ∩ B ⊆ flatHull ((F : Set X) ∪ (A ∩ B))` (Lem 5.2.3)
- `flatHull_union_inter_eq_of_isWeaklyRegular (hW : IsWeaklyRegular X) (hEx : HasExchange X)`
  `{A B E : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAB : (A ∩ B).Nonempty) (hEB : E ⊆ B) :`
  `flatHull (E ∪ A) ∩ B = flatHull (E ∪ (A ∩ B))`
- `isModularPair_of_isWeaklyRegular_of_isRanked (hW : IsWeaklyRegular X) (hR : IsRanked X)`
  `{A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAB : (A ∩ B).Nonempty) : IsModularPair A B`
  (Prop 5.2.4)

## `Modular` (§5.3–5.5)
- `IsModular X := ∀ A B : Set X, IsFlat A → IsFlat B → IsModularPair A B` (Def 5.3.1 (1))
- `IsWeaklyModular X := ∀ A B : Set X, IsFlat A → IsFlat B → (A ∩ B).Nonempty → IsModularPair A B`
  (Def 5.3.1 (2))
- `isWeaklyModular_of_isModular (h : IsModular X) : IsWeaklyModular X`
- `modular_tfae (hR : IsRanked X) :` (Thm 5.3.2)
  `[IsModular X,`
  ` ∀ A B C, IsFlat A → IsFlat B → C ⊆ A → A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C),`
  ` ∀ A B C, IsFlat A → IsFlat B → C ⊆ A → rank (A ∪ B) < ℵ₀ →`
  `   A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C)]`
- `weaklyModular_tfae (hR : IsRanked X) :` (Thm 5.3.2)
  `[IsWeaklyModular X,`
  ` ∀ A B C, IsFlat A → IsFlat B → (A ∩ B).Nonempty → C ⊆ A →`
  `   A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C),`
  ` ∀ A B C, IsFlat A → IsFlat B → (A ∩ B).Nonempty → C ⊆ A → rank (A ∪ B) < ℵ₀ →`
  `   A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C)]`
- `LinerEquiv.isModular_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsModular X ↔ IsModular Y` (Ex 5.3.3 (1))
- `LinerEquiv.isWeaklyModular_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsWeaklyModular X ↔ IsWeaklyModular Y` (Ex 5.3.3 (2))
- `weaklyModular_char_tfae :` (Thm 5.4.1)
  `[IsWeaklyModular X,`
  ` IsRanked X ∧ ∀ P Q, IsPlane P → IsPlane Q → rank (P ∪ Q) = 4 → ∀ x, P ∩ Q ≠ {x},`
  ` IsRanked X ∧ IsWeaklyRegular X]`
- `playfair_weaklyModular_tfae (hPlay : IsPlayfair X) :` (Cor 5.4.2)
  `[IsWeaklyModular X, IsRegular X, IsWeaklyRegular X, IsRanked X, IsBalanced X,`
  ` IsKRanked X 4 ∨ IsKBalanced X 4, ¬ ∃ F, IsFlat F ∧ rank F = 4 ∧ #F = 81]`
- `isBalanced_iff_isKBalanced_two_and_three_of_isWeaklyModular [Finite X]`
  `(hWM : IsWeaklyModular X) : IsBalanced X ↔ IsKBalanced X 2 ∧ IsKBalanced X 3` (Cor 5.4.3)
- `modular_char_tfae : [IsModular X, IsStronglyRegular X, IsProjective X]` (Thm 5.5.1)

## `Partitions` (§5.6, Part 1)
- `flatHull_insert_inter_plane_eq_line (hR : IsRanked X) {P Λ : Set X}`
  `(hP : IsPlane P) (hΛ : IsLine Λ) (hΛP : Λ ⊆ P) {o : X} (ho : o ∉ P) :`
  `flatHull (insert o Λ) ∩ P = Λ` (Claim 5.6.2)
- `exists_disjoint_lines_covering_plane (hWM : IsWeaklyModular X)`
  `(hrk4 : 4 ≤ rank (Set.univ : Set X)) {P L L' : Set X} (hP : IsPlane P) (hL : IsLine L)`
  `(hL' : IsLine L') (hLP : L ⊆ P) (hL'P : L' ⊆ P) (hdisj : Disjoint L L') :`
  `∃ ℱ : Set (Set X), (∀ M ∈ ℱ, IsLine M) ∧ ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = P` (Lem 5.6.1)
- `mk_plane_eq_mul_of_not_isProjective (hWM : IsWeaklyModular X)`
  `(hrk4 : 4 ≤ rank (Set.univ : Set X)) (hNotProj : ¬ IsProjective X)`
  `{μ ν : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (h3 : IsKBalancedWith X 3 ν) :`
  `∃ κ : Cardinal.{u}, μ ≤ κ ∧ ν = μ * κ` (Cor 5.6.3)
- `exists_parallel_nat_of_balanced2_balanced3 (h3rk : 3 ≤ rank (Set.univ : Set X))`
  `{m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :`
  `2 ≤ m₂ ∧ m₂ < m₃ ∧ ∃ p : ℕ, IsKParallel X p ∧ m₃ = 1 + (m₂ - 1) * (m₂ + p)`
- `mk_rank_four_eq_of_isWeaklyRegular (hR : IsRanked X) (hW : IsWeaklyRegular X)`
  `{m₂ p : ℕ} (h2 : IsKBalancedWith X 2 m₂) (hPar : IsKParallel X p)`
  `{Y : Set X} (hY_flat : IsFlat Y) (hY_rk : rank Y = 4) :`
  `#Y = ((1 + (m₂ - 1) * (1 + (m₂ + p - 1) + (m₂ + p - 1) ^ 2) : ℕ) : Cardinal.{u})`
- `mk_planes_in_rank_four_through (hR : IsRanked X) (hW : IsWeaklyRegular X)`
  `{m₂ m₃ p : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃)`
  `(hPar : IsKParallel X p) (hm₃_eq : m₃ = 1 + (m₂ - 1) * (m₂ + p))`
  `{Y : Set X} (hY_flat : IsFlat Y) (hY_rk : rank Y = 4) {y : X} (hyY : y ∈ Y) :`
  `#({Q : Set X | IsPlane Q ∧ Q ⊆ Y ∧ y ∈ Q} : Set (Set X)) =`
  `  ((1 + (m₂ + p - 1) + (m₂ + p - 1) ^ 2 : ℕ) : Cardinal.{u})`
- `exists_disjoint_plane_in_rank_four (hWM : IsWeaklyModular X) (hNotProj : ¬ IsProjective X)`
  `{m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃)`
  `{Y P : Set X} (hY_flat : IsFlat Y) (hY_rk : rank Y = 4) (hP : IsPlane P) (hPY : P ⊆ Y)`
  `{y : X} (hyY : y ∈ Y) (hyP : y ∉ P) :`
  `∃ Q : Set X, IsPlane Q ∧ Q ⊆ Y ∧ y ∈ Q ∧ Disjoint Q P` (Lem 5.6.4)
- `flatHull_insert_inter_rank_four_eq_plane (hR : IsRanked X) {Y Q : Set X}`
  `(hY_flat : IsFlat Y) (hQ : IsPlane Q) (hQY : Q ⊆ Y) {o : X} (ho : o ∉ Y) :`
  `flatHull (insert o Q) ∩ Y = Q` (Claim 5.6.6)
- `exists_disjoint_planes_covering_rank_four (hWM : IsWeaklyModular X)`
  `(hrk5 : 5 ≤ rank (Set.univ : Set X)) {Y P P' : Set X} (hY_flat : IsFlat Y) (hY_rk : rank Y = 4)`
  `(hP : IsPlane P) (hP' : IsPlane P') (hPY : P ⊆ Y) (hP'Y : P' ⊆ Y) (hdisj : Disjoint P P') :`
  `∃ ℱ : Set (Set X), (∀ Q ∈ ℱ, IsPlane Q) ∧ ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Y` (Lem 5.6.5)
- `mk_rank_four_eq_mul_of_not_isProjective (hWM : IsWeaklyModular X)`
  `(hrk5 : 5 ≤ rank (Set.univ : Set X)) (hNotProj : ¬ IsProjective X)`
  `{μ ν ξ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (h3 : IsKBalancedWith X 3 ν)`
  `(h4 : IsKBalancedWith X 4 ξ) : ∃ κ : Cardinal.{u}, μ ≤ κ ∧ ξ = ν * κ` (Cor 5.6.7)

## `DoyenHubaut` (§5.6, Part 2)
- `doyen_hubaut_rank_ge_five (hWM : IsWeaklyModular X) (hrk5 : 5 ≤ rank (Set.univ : Set X))`
  `{m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :`
  `IsKParallel X 0 ∨ IsKParallel X 1` (Thm 5.6.8)
- `doyen_hubaut_rank_four (hWM : IsWeaklyModular X) (hrk4 : rank (Set.univ : Set X) = 4)`
  `{m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :`
  `IsKParallel X 0 ∨ IsKParallel X 1 ∨`
  `IsKParallel X ((m₂ ^ 2 - m₂ + 1 : ℕ) : Cardinal.{u}) ∨`
  `IsKParallel X ((m₂ ^ 3 + 1 : ℕ) : Cardinal.{u})` (Thm 5.6.10)

## `Regularity` (§5.6, Part 3)
- `isRegular_and_parallel_zero_or_one_of_isWeaklyRegular (hW : IsWeaklyRegular X)`
  `(hrk5 : 5 ≤ rank (Set.univ : Set X)) {m₂ m₃ : ℕ}`
  `(h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :`
  `IsRegular X ∧ (IsKParallel X 0 ∨ IsKParallel X 1)` (Cor 5.6.9)
- `mk_plane_le_of_isRegular (hReg : IsRegular X) {m₂ : ℕ} (h2 : IsKBalancedWith X 2 m₂)`
  `{P : Set X} (hP : IsPlane P) :`
  `#P ≤ (((2 * m₂ - 1) + (m₂ - 1) * (m₂ - 1) * (m₂ - 2) : ℕ) : Cardinal.{u})`
- `balanced_regular_tfae_rank_ge_four (hBal : IsBalanced X) (hrk4 : 4 ≤ rank (Set.univ : Set X))`
  `{m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :` (Thm 5.6.12)
  `[IsRegular X, IsKParallel X 0 ∨ IsKParallel X 1, IsProjective X ∨ IsPlayfair X,`
  ` IsProclus X, IsKProregular X 3 ∧ IsProaffine X]`
- `balanced_regular_tfae_rank_ge_five (hBal : IsBalanced X) (hrk5 : 5 ≤ rank (Set.univ : Set X))`
  `{m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :` (Thm 5.6.12)
  `[IsRegular X, IsKParallel X 0 ∨ IsKParallel X 1, IsProjective X ∨ IsPlayfair X,`
  ` IsProclus X, IsKProregular X 3 ∧ IsProaffine X, IsWeaklyRegular X, IsWeaklyModular X]`
- `finite_rank_ge_five_playfair_tfae [Finite X] (hrk5 : 5 ≤ rank (Set.univ : Set X)) :` (Cor 5.6.13)
  `[IsRegular X ∧ IsPlayfair X,`
  ` IsBalanced X ∧ IsWeaklyRegular X ∧ ¬ IsStronglyRegular X,`
  ` IsBalanced X ∧ IsWeaklyModular X ∧ ¬ IsModular X]`
-/
