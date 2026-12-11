import LeanGeom.Liner.Modularity.Regularity
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Axioms.Balanced
import LeanGeom.Liner.Axioms.Parallelity
import Mathlib.Data.ZMod.Basic
import LeanGeom.Examples.Playfair

/-!
# Modularity Exercises (Chapter 5)

- **Exercise 5.4.3** (`exercise_5_4_3`):
  Hall's 81-point liner (`Hall81` from Example 4.1.11) is affine and not weakly modular.
- **Exercise 5.6.15** (`isProaffine_of_isBalanced_isRegular_mk_line_le_four`):
  Every balanced regular liner with `|X|₂ ≤ 4` is proaffine (using Spence's classification of
  `S(2, 4, 25)` as an isolated axiom `not_exists_regular_S2425`).
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

/-- **Exercise 5.4.3**: There exists an affine liner (Hall's 81-point liner from Example 4.1.11)
that is not weakly modular. -/
theorem exercise_5_4_3 :
    ∃ inst : Liner Examples.Hall81,
      @IsAffine Examples.Hall81 inst ∧ ¬ @IsWeaklyModular Examples.Hall81 inst := by
  obtain ⟨inst, _, hPlay, _, hNotReg, _⟩ := Examples.example_4_1_11
  let : Liner Examples.Hall81 := inst
  refine ⟨inst, isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay),
    fun hWM => ?_⟩
  exact hNotReg (((playfair_weaklyModular_tfae hPlay).out 1 2 rfl rfl).mp hWM)

/-- **Spence's classification of `S(2, 4, 25)`** (computer-assisted, 1995):
No regular liner with line size `4` and `25` points exists.

**WARNING**: This axiom is included solely to complete Exercise 5.6.15 and must **never** be used
in any other proof. -/
axiom not_exists_regular_S2425 (X : Type u) [Liner X] :
  IsRegular X → IsKBalancedWith X 2 4 → #(Set.univ : Set X) = 25 → False

/-- **Exercise 5.6.15 (Hetman)**: Every balanced regular liner `X` with `|X|₂ ≤ 4` is proaffine.
(Uses `not_exists_regular_S2425` for the rank-3 `S(2, 4, 25)` case.) -/
theorem isProaffine_of_isBalanced_isRegular_mk_line_le_four
    (hBal : IsBalanced X) (hReg : IsRegular X)
    {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (hμ : μ ≤ 4) :
    IsProaffine X := by
  have hR : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  by_cases hrk3 : 3 ≤ rank (Set.univ : Set X)
  · have hμ_fin : μ < ℵ₀ := lt_of_le_of_lt hμ (Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩)
    obtain ⟨m₂, rfl⟩ := Cardinal.lt_aleph0.mp hμ_fin
    have hm₂_le4 : m₂ ≤ 4 := by exact_mod_cast hμ
    by_cases hm₂_le3 : m₂ ≤ 3
    · refine isProaffine_of_mk_line_le_three fun L hL => ?_
      rw [h2.mk_line hL]
      exact_mod_cast hm₂_le3
    · have hm₂_eq4 : m₂ = 4 := by omega
      subst hm₂_eq4
      obtain ⟨ν, h3⟩ := hBal 3
      obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
      have hν_le25 : ν ≤ 25 := by
        rw [← h3 P hP.1 hP.2]
        simpa using mk_plane_le_of_isRegular hReg h2 hP
      have hν_fin : ν < ℵ₀ := lt_of_le_of_lt hν_le25 (Cardinal.lt_aleph0.mpr ⟨25, by norm_cast⟩)
      obtain ⟨m₃, rfl⟩ := Cardinal.lt_aleph0.mp hν_fin
      have hm₃_le25 : m₃ ≤ 25 := by exact_mod_cast hν_le25
      by_cases hrk4 : 4 ≤ rank (Set.univ : Set X)
      · exact (((balanced_regular_tfae_rank_ge_four hBal hrk4 h2 h3).out 1 5 rfl rfl).mp hReg).2
      · have hrk3_eq : rank (Set.univ : Set X) = 3 :=
          cardinal_eq_nat_of_le_of_lt hrk3 (lt_of_not_ge hrk4)
        obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
        have hm₃_gt4 : (4 : Cardinal.{u}) < (m₃ : Cardinal.{u}) := by
          have hle : ((4 : ℕ) : Cardinal.{u}) + 1 ≤ (m₃ : Cardinal.{u}) := by
            rw [← h2.mk_line hL, ← Cardinal.mk_insert hxL, ← h3 P hP.1 hP.2]
            exact Cardinal.mk_le_mk_of_subset (Set.insert_subset hxP hLP)
          have hnat : 5 ≤ m₃ := by exact_mod_cast hle
          exact_mod_cast (show 4 < m₃ by omega)
        obtain ⟨_, hpar_imp, hdvd_imp⟩ := balanced2_balanced3_structure hrk3 h2 h3
        obtain ⟨κ, ⟨hPar, hm₃_card⟩, _⟩ := hpar_imp hm₃_gt4
        have hκ_fin : κ < ℵ₀ := by
          by_contra hInf
          rw [not_lt] at hInf
          have hm₃_inf : ℵ₀ ≤ (m₃ : Cardinal.{u}) := by
            rw [hm₃_card, cardSubOne_nat]
            have hle : κ ≤ (κ + 4) * (3 : Cardinal.{u}) := by
              calc κ = κ * 1 := (mul_one _).symm
                _ ≤ (κ + 4) * 3 := mul_le_mul' le_self_add (by norm_num)
            exact hInf.trans (hle.trans le_add_self)
          exact not_lt_of_ge hm₃_inf (Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩)
        obtain ⟨p, rfl⟩ := Cardinal.lt_aleph0.mp hκ_fin
        have hm₃_eq : m₃ = 1 + (p + 4) * 3 := by
          rw [cardSubOne_nat] at hm₃_card
          exact_mod_cast hm₃_card
        have hdvd : 4 ∣ (p - 1) * p :=
          (hdvd_imp (Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩) 4 m₃ rfl rfl (p + 4) p
            (by omega) (by omega)).2
        have hp_le4 : p ≤ 4 := by omega
        have hp_cases : p = 0 ∨ p = 1 ∨ p = 4 := by
          have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · norm_num at hdvd
          · norm_num at hdvd
          · exact Or.inr (Or.inr rfl)
        rcases hp_cases with rfl | rfl | rfl
        · exact isProaffine_of_isProjective (isKParallel_zero_iff_isProjective.mp hPar)
        · exact isProaffine_of_isAffine (isAffine_of_isKParallel_one (by simpa using hPar))
        · exfalso
          have hm₃_25 : m₃ = 25 := by omega
          have huniv : #(Set.univ : Set X) = 25 := by
            rw [h3 Set.univ isFlat_univ hrk3_eq, hm₃_25]
            norm_cast
          exact not_exists_regular_S2425 X hReg h2 huniv
  · -- `rank Set.univ ≤ 2`: `IsProaffine X` holds trivially.
    intro o x y p ⟨hpxy, hpox⟩
    by_cases hox : o = x
    · subst hox
      refine ⟨p, ?_, fun v ⟨hv, hvp⟩ => ⟨o, ?_, pair_subset_line o o (Or.inl rfl)⟩⟩
      · exact hpxy
      · have hop : o ≠ p := fun h => hpox (h ▸ pair_subset_line o o (Or.inl rfl))
        have hline_eq : line v p = line o y :=
          line_eq_of_mem hv hpxy hvp
        rw [hline_eq]
        exact pair_subset_line o y (Or.inl rfl)
    · exfalso
      have hL : IsLine (line o x) := ⟨o, x, hox, rfl⟩
      have hL_rk : rank (line o x) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have huniv_rk : rank (Set.univ : Set X) = 2 :=
        le_antisymm
          (le_of_not_gt fun h => hrk3 <| by
            have h3 := cardinal_add_one_le_of_lt (Cardinal.lt_aleph0.mpr ⟨2, by norm_cast⟩) h
            simpa [show (2 : Cardinal.{u}) + 1 = 3 by norm_num] using h3)
          (hL_rk ▸ rank_mono (Set.subset_univ _))
      have hEq := hR (line o x) Set.univ (isFlat_line o x) isFlat_univ (Set.subset_univ _)
        (hL_rk.trans huniv_rk.symm) (by rw [hL_rk]; exact Cardinal.lt_aleph0.mpr ⟨2, by norm_cast⟩)
      exact hpox (hEq ▸ Set.mem_univ p)
end Liner
