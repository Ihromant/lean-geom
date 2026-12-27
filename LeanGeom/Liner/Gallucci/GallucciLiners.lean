import LeanGeom.Liner.Gallucci.Reguli
import Mathlib.Tactic.FinCases

/-!
# Gallucci Liners and Dual Reguli (Chapter 22, §22.2)

This file defines Gallucci configurations (`IsGallucciConfig`) and Gallucci liners (`IsGallucci`),
proves Exercise 22.2.2, and proves Theorem 22.2.3 on dual reguli in Gallucci proaffine regular
liners.
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- **Definition 22.2.1 (1)**: A family of eight distinct lines `(L_i)_{i ∈ Fin 8}` in `X` forms
a *Gallucci configuration* if for all `i ≠ j` with `|i - j| < 7`, `rank (L_i ∪ L_j)` is `4` when
`i` and `j` have the same parity and `3` when they have opposite parity. -/
def IsGallucciConfig (L : Fin 8 → Set X) : Prop :=
  (∀ i, IsLine (L i)) ∧ Function.Injective L ∧
  ∀ i j : Fin 8, i ≠ j → i.val - j.val < 7 → j.val - i.val < 7 →
    (i.val % 2 = j.val % 2 → rank (L i ∪ L j) = 4) ∧
    (i.val % 2 ≠ j.val % 2 → rank (L i ∪ L j) = 3)

/-- **Definition 22.2.1 (2)**: A liner `X` is *Gallucci* if for every Gallucci configuration
`(L_i)_{i ∈ Fin 8}` in `X`, the lines `L 0` and `L 7` are coplanar. -/
def IsGallucci (X : Type u) [Liner X] : Prop :=
  ∀ L : Fin 8 → Set X, IsGallucciConfig L → Coplanar (L 0) (L 7)

/-- **Exercise 22.2.2**: Every liner `X` of rank at most `3` is Gallucci. -/
lemma isGallucci_of_rank_le_three (hrk : rank (Set.univ : Set X) ≤ 3) : IsGallucci X := by
  intro L hL
  have h4 : rank (L 0 ∪ L 2) = 4 :=
    (hL.2.2 0 2 (by decide) (by decide) (by decide)).1 (by decide)
  have hle : (4 : Cardinal.{u}) ≤ 3 := by
    calc (4 : Cardinal.{u}) = rank (L 0 ∪ L 2) := h4.symm
      _ ≤ rank (Set.univ : Set X) := rank_mono (Set.subset_univ _)
      _ ≤ 3 := hrk
  norm_num at hle

/-- Helper: skew lines are distinct. -/
private lemma ne_of_skew {A B : Set X} (h : Skew A B) : A ≠ B := by
  rintro rfl
  have h2 : rank (A ∪ A) = 2 := by
    rw [Set.union_self]
    exact ((isLine_iff_isFlat_and_rank_eq_two A).mp h.1).2
  rw [h.2.2] at h2
  norm_num at h2

/-- Helper: two distinct lines with `rank (L ∪ Λ) ≤ 3` have `rank (L ∪ Λ) = 3`. -/
private lemma rank_union_eq_three_of_ne_of_le_three {L Λ : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) (hne : L ≠ Λ) (hrk : rank (L ∪ Λ) ≤ 3) :
    rank (L ∪ Λ) = 3 := by
  have hP := isPlane_flatHull_union_of_ne_of_rank_le_three hL hΛ hne hrk
  rw [← rank_flatHull, hP.2]

omit[Liner X] in
/-- Helper: from `3 ≤ #ℛ`, extract two distinct elements `B, C ∈ ℛ` different from `A`. -/
private lemma exists_two_other_of_three_le_mk {ℛ : Set (Set X)}
    (h3 : (3 : Cardinal.{u}) ≤ #ℛ) (A : Set X) :
    ∃ B ∈ ℛ, ∃ C ∈ ℛ, A ≠ B ∧ A ≠ C ∧ B ≠ C := by
  have h2 : (2 : Cardinal.{u}) < #ℛ := lt_of_lt_of_le (by norm_num) h3
  obtain ⟨B, hB, hBA, _⟩ := exists_third_ne_of_two_lt_mk h2 A A
  obtain ⟨C, hC, hCA, hCB⟩ := exists_third_ne_of_two_lt_mk h2 A B
  exact ⟨B, hB, C, hC, hBA.symm, hCA.symm, hCB.symm⟩

/-- Helper: core equality `coplanarLines ℛ = coplanarLines {A, B, C}` in Theorem 22.2.3. -/
private lemma coplanarLines_regulus_eq (hG : IsGallucci X) (hPA : IsProaffine X)
    (hReg : IsRegular X) {A' B' C' A B C : Set X}
    (hA'B' : Skew A' B') (hB'C' : Skew B' C') (hA'C' : Skew A' C')
    (hA : A ∈ coplanarLines ({A', B', C'} : Set (Set X)))
    (hB : B ∈ coplanarLines ({A', B', C'} : Set (Set X)))
    (hC : C ∈ coplanarLines ({A', B', C'} : Set (Set X)))
    (hAB_ne : A ≠ B) (hAC_ne : A ≠ C) (hBC_ne : B ≠ C) :
    coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) =
      coplanarLines ({A, B, C} : Set (Set X)) := by
  set ℛ := coplanarLines ({A', B', C'} : Set (Set X))
  have hSkewℛ : IsSkewFamily ℛ :=
    isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hA'B' hB'C' hA'C'
  have hAB : Skew A B := hSkewℛ.2 A hA B hB hAB_ne
  have hBC : Skew B C := hSkewℛ.2 B hB C hC hBC_ne
  have hAC : Skew A C := hSkewℛ.2 A hA C hC hAC_ne
  have hSkew' : IsSkewFamily (coplanarLines ({A, B, C} : Set (Set X))) :=
    isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hAB hBC hAC
  have hA'_mem : A' ∈ coplanarLines ({A, B, C} : Set (Set X)) := by
    refine ⟨hA'B'.1, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · rw [Set.union_comm]; exact hA.2 A' (by simp)
    · rw [Set.union_comm]; exact hB.2 A' (by simp)
    · rw [Set.union_comm]; exact hC.2 A' (by simp)
  have hB'_mem : B' ∈ coplanarLines ({A, B, C} : Set (Set X)) := by
    refine ⟨hB'C'.1, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · rw [Set.union_comm]; exact hA.2 B' (by simp)
    · rw [Set.union_comm]; exact hB.2 B' (by simp)
    · rw [Set.union_comm]; exact hC.2 B' (by simp)
  have hC'_mem : C' ∈ coplanarLines ({A, B, C} : Set (Set X)) := by
    refine ⟨hA'C'.2.1, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · rw [Set.union_comm]; exact hA.2 C' (by simp)
    · rw [Set.union_comm]; exact hB.2 C' (by simp)
    · rw [Set.union_comm]; exact hC.2 C' (by simp)
  apply Set.Subset.antisymm
  · intro D' hD'
    refine ⟨hD'.1, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · exact hD'.2 F hA
    · exact hD'.2 F hB
    · exact hD'.2 F hC
  · intro D' hD'
    refine ⟨hD'.1, fun D hD => ?_⟩
    by_cases hD'_in : D' = A' ∨ D' = B' ∨ D' = C'
    · rcases hD'_in with rfl | rfl | rfl
      · rw [Set.union_comm]; exact hD.2 D' (by simp)
      · rw [Set.union_comm]; exact hD.2 D' (by simp)
      · rw [Set.union_comm]; exact hD.2 D' (by simp)
    · by_cases hD_in : D = A ∨ D = B ∨ D = C
      · rcases hD_in with rfl | rfl | rfl
        · exact hD'.2 D (by simp)
        · exact hD'.2 D (by simp)
        · exact hD'.2 D (by simp)
      · push Not at hD'_in hD_in
        let L : Fin 8 → Set X := fun i => match i with
          | 0 => D | 1 => A' | 2 => A | 3 => B'
          | 4 => B | 5 => C' | 6 => C | 7 => D'
        have hEven_mem : ∀ i : Fin 8, i.val % 2 = 0 → L i ∈ ℛ := by
          intro i hi
          fin_cases i
          · exact hD
          · simp at hi
          · exact hA
          · simp at hi
          · exact hB
          · simp at hi
          · exact hC
          · simp at hi
        have hOdd_mem : ∀ i : Fin 8, i.val % 2 = 1 →
            L i ∈ coplanarLines ({A, B, C} : Set (Set X)) := by
          intro i hi
          fin_cases i
          · simp at hi
          · exact hA'_mem
          · simp at hi
          · exact hB'_mem
          · simp at hi
          · exact hC'_mem
          · simp at hi
          · exact hD'
        have hEven_ne_Odd : ∀ E ∈ ℛ, ∀ O ∈ coplanarLines ({A, B, C} : Set (Set X)), E ≠ O := by
          intro E hE O hO hEO
          subst hEO
          have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
            by_cases hEA : E = A
            · subst hEA
              rw [← hAB.2.2, Set.union_comm]
              exact hO.2 B (by simp)
            · rw [← (hSkewℛ.2 E hE A hA hEA).2.2, Set.union_comm]
              exact hO.2 A (by simp)
          norm_num at h4le3
        have hInj : Function.Injective L := by
          intro i j hij
          by_cases hpar : i.val % 2 = j.val % 2
          · by_contra hne
            rcases hD_in with ⟨hDA, hDB, hDC⟩
            rcases hD'_in with ⟨hD'A', hD'B', hD'C'⟩
            have hA'B'_ne : A' ≠ B' := ne_of_skew hA'B'
            have hA'C'_ne : A' ≠ C' := ne_of_skew hA'C'
            have hB'C'_ne : B' ≠ C' := ne_of_skew hB'C'
            fin_cases i <;> fin_cases j <;>
              first
              | exact absurd rfl hne
              | exact absurd hpar (by decide)
              | exact absurd hij ‹_›
              | exact absurd hij.symm ‹_›
          · exfalso
            by_cases hi : i.val % 2 = 0
            · have hj : j.val % 2 = 1 := by omega
              exact hEven_ne_Odd (L i) (hEven_mem i hi) (L j) (hOdd_mem j hj) hij
            · have hi1 : i.val % 2 = 1 := by omega
              have hj0 : j.val % 2 = 0 := by omega
              exact hEven_ne_Odd (L j) (hEven_mem j hj0) (L i) (hOdd_mem i hi1) hij.symm
        have hCfg : IsGallucciConfig L := by
          refine ⟨fun i => ?_, hInj, fun i j hij hd₁ hd₂ => ⟨fun hpar => ?_, fun hpar => ?_⟩⟩
          · by_cases hi : i.val % 2 = 0
            · exact (hEven_mem i hi).1
            · exact (hOdd_mem i (by omega)).1
          · by_cases hi : i.val % 2 = 0
            · have hj : j.val % 2 = 0 := hpar.symm.trans hi
              exact (hSkewℛ.2 _ (hEven_mem i hi) _ (hEven_mem j hj) (hInj.ne hij)).2.2
            · have hi1 : i.val % 2 = 1 := by omega
              have hj1 : j.val % 2 = 1 := hpar.symm.trans hi1
              exact (hSkew'.2 _ (hOdd_mem i hi1) _ (hOdd_mem j hj1) (hInj.ne hij)).2.2
          · have hle3_eo : ∀ a b : Fin 8, a.val % 2 = 0 → b.val % 2 = 1 →
                b.val - a.val < 7 → rank (L a ∪ L b) ≤ 3 := by
              intro a b ha hb hba
              by_cases hb7 : b = 7
              · subst hb7
                have ha0 : a ≠ 0 := by intro h; subst h; simp at hba
                have ha_mem : L a ∈ ({A, B, C} : Set (Set X)) := by
                  fin_cases a <;> simp_all [L]
                exact hD'.2 (L a) ha_mem
              · have hb_mem : L b ∈ ({A', B', C'} : Set (Set X)) := by
                  fin_cases b <;> simp_all [L]
                rw [Set.union_comm]
                exact (hEven_mem a ha).2 (L b) hb_mem
            have hle3 : rank (L i ∪ L j) ≤ 3 := by
              by_cases hi : i.val % 2 = 0
              · exact hle3_eo i j hi (by omega) hd₂
              · rw [Set.union_comm]
                exact hle3_eo j i (by omega) (by omega) hd₁
            have hLi : IsLine (L i) := by
              by_cases hi : i.val % 2 = 0
              · exact (hEven_mem i hi).1
              · exact (hOdd_mem i (by omega)).1
            have hLj : IsLine (L j) := by
              by_cases hj : j.val % 2 = 0
              · exact (hEven_mem j hj).1
              · exact (hOdd_mem j (by omega)).1
            exact rank_union_eq_three_of_ne_of_le_three hLi hLj (hInj.ne hij) hle3
        exact (hG L hCfg).2.2

/-- **Theorem 22.2.3**: Let `X` be a Gallucci proaffine regular liner. For every regulus `ℛ`
in `X`:
1. `coplanarLines ℛ` is a regulus in `X`,
2. for every distinct lines `A, B, C ∈ ℛ`, `coplanarLines ℛ = coplanarLines {A, B, C}`,
3. `coplanarLines (coplanarLines ℛ) = ℛ`, and
4. `⋃₀ ℛ = ⋃₀ (coplanarLines ℛ)`. -/
theorem gallucci_regulus_dual (hG : IsGallucci X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {ℛ : Set (Set X)} (hℛ : IsRegulus ℛ) :
    IsRegulus (coplanarLines ℛ) ∧
    (∀ A ∈ ℛ, ∀ B ∈ ℛ, ∀ C ∈ ℛ, A ≠ B → A ≠ C → B ≠ C →
      coplanarLines ℛ = coplanarLines ({A, B, C} : Set (Set X))) ∧
    coplanarLines (coplanarLines ℛ) = ℛ ∧
    ⋃₀ ℛ = ⋃₀ (coplanarLines ℛ) := by
  rcases hℛ with ⟨h3ℛ, A', B', C', hA'B', hB'C', hA'C', rfl⟩
  have hSkewℛ : IsSkewFamily (coplanarLines ({A', B', C'} : Set (Set X))) :=
    isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hA'B' hB'C' hA'C'
  have hEq : ∀ A ∈ coplanarLines ({A', B', C'} : Set (Set X)),
      ∀ B ∈ coplanarLines ({A', B', C'} : Set (Set X)),
      ∀ C ∈ coplanarLines ({A', B', C'} : Set (Set X)),
      A ≠ B → A ≠ C → B ≠ C →
      coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) =
        coplanarLines ({A, B, C} : Set (Set X)) :=
    fun A hA B hB C hC hAB hAC hBC =>
      coplanarLines_regulus_eq hG hPA hReg hA'B' hB'C' hA'C' hA hB hC hAB hAC hBC
  have hA'_ne_B' : A' ≠ B' := ne_of_skew hA'B'
  have hA'_ne_C' : A' ≠ C' := ne_of_skew hA'C'
  have hB'_ne_C' : B' ≠ C' := ne_of_skew hB'C'
  have hA'_in : A' ∈ coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) :=
    ⟨hA'B'.1, fun D hD => by rw [Set.union_comm]; exact hD.2 A' (by simp)⟩
  have hB'_in : B' ∈ coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) :=
    ⟨hB'C'.1, fun D hD => by rw [Set.union_comm]; exact hD.2 B' (by simp)⟩
  have hC'_in : C' ∈ coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) :=
    ⟨hA'C'.2.1, fun D hD => by rw [Set.union_comm]; exact hD.2 C' (by simp)⟩
  have h3_dual : (3 : Cardinal.{u}) ≤
      #(coplanarLines (coplanarLines ({A', B', C'} : Set (Set X)))) := by
    calc (3 : Cardinal.{u}) = #({A', B', C'} : Set (Set X)) :=
          (mk_triple_eq_three hA'_ne_B' hA'_ne_C' hB'_ne_C').symm
      _ ≤ #(coplanarLines (coplanarLines ({A', B', C'} : Set (Set X)))) :=
          Cardinal.mk_le_mk_of_subset (by intro F hF; rcases hF with rfl | rfl | rfl <;> assumption)
  obtain ⟨A₀, hA₀, B₀, hB₀, hA₀B₀⟩ :=
    exists_pair_ne_of_two_le_mk (le_trans (by norm_num) h3ℛ)
  obtain ⟨C₀, hC₀, hC₀A₀, hC₀B₀⟩ :=
    exists_third_ne_of_two_lt_mk (lt_of_lt_of_le (by norm_num) h3ℛ) A₀ B₀
  have hDual_eq : coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) =
      coplanarLines ({A₀, B₀, C₀} : Set (Set X)) :=
    hEq A₀ hA₀ B₀ hB₀ C₀ hC₀ hA₀B₀ hC₀A₀.symm hC₀B₀.symm
  have hDual_reg : IsRegulus (coplanarLines (coplanarLines ({A', B', C'} : Set (Set X)))) :=
    ⟨h3_dual, A₀, B₀, C₀, hSkewℛ.2 _ hA₀ _ hB₀ hA₀B₀, hSkewℛ.2 _ hB₀ _ hC₀ hC₀B₀.symm,
      hSkewℛ.2 _ hA₀ _ hC₀ hC₀A₀.symm, hDual_eq⟩
  have hBidual : coplanarLines (coplanarLines (coplanarLines ({A', B', C'} : Set (Set X)))) =
      coplanarLines ({A', B', C'} : Set (Set X)) := by
    rw [hDual_eq]
    have hA'0 : A' ∈ coplanarLines ({A₀, B₀, C₀} : Set (Set X)) := hDual_eq ▸ hA'_in
    have hB'0 : B' ∈ coplanarLines ({A₀, B₀, C₀} : Set (Set X)) := hDual_eq ▸ hB'_in
    have hC'0 : C' ∈ coplanarLines ({A₀, B₀, C₀} : Set (Set X)) := hDual_eq ▸ hC'_in
    exact coplanarLines_regulus_eq hG hPA hReg
      (hSkewℛ.2 _ hA₀ _ hB₀ hA₀B₀) (hSkewℛ.2 _ hB₀ _ hC₀ hC₀B₀.symm)
      (hSkewℛ.2 _ hA₀ _ hC₀ hC₀A₀.symm) hA'0 hB'0 hC'0 hA'_ne_B' hA'_ne_C' hB'_ne_C'
  have hWM : IsWeaklyModular X := by
    have hR : IsRanked X :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
    have hW : IsWeaklyRegular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).2
    exact (weaklyModular_char_tfae.out 3 1).mp (And.intro hR hW)
  have hSub : ∀ {𝒮 : Set (Set X)}, IsRegulus 𝒮 → ⋃₀ 𝒮 ⊆ ⋃₀ (coplanarLines 𝒮) := by
    intro 𝒮 h𝒮 x hx
    rcases h𝒮 with ⟨h3𝒮, U', V', W', hU'V', hV'W', hU'W', rfl⟩
    rcases hx with ⟨U, hU, hxU⟩
    obtain ⟨V, hV, W, hW, hUV, hUW, hVW⟩ := exists_two_other_of_three_le_mk h3𝒮 U
    have hSk := isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hU'V' hV'W' hU'W'
    have hSkewUV := hSk.2 _ hU _ hV hUV
    have hSkewVW := hSk.2 _ hV _ hW hVW
    have hSkewUW := hSk.2 _ hU _ hW hUW
    have hEq𝒮 : coplanarLines (coplanarLines ({U', V', W'} : Set (Set X))) =
        coplanarLines ({U, V, W} : Set (Set X)) :=
      coplanarLines_regulus_eq hG hPA hReg hU'V' hV'W' hU'W' hU hV hW hUV hUW hVW
    have h2_dual : (2 : Cardinal.{u}) ≤ #(coplanarLines ({U, V, W} : Set (Set X))) := by
      calc (2 : Cardinal.{u}) = #({U', V'} : Set (Set X)) :=
            (mk_pair_eq_two (ne_of_skew hU'V')).symm
        _ ≤ #(coplanarLines ({U, V, W} : Set (Set X))) := by
            apply Cardinal.mk_le_mk_of_subset
            intro F hF
            rcases hF with rfl | rfl
            · refine ⟨hU'V'.1, fun G hG => ?_⟩
              rcases hG with rfl | rfl | rfl
              · rw [Set.union_comm]; exact hU.2 F (by simp)
              · rw [Set.union_comm]; exact hV.2 F (by simp)
              · rw [Set.union_comm]; exact hW.2 F (by simp)
            · refine ⟨hV'W'.1, fun G hG => ?_⟩
              rcases hG with rfl | rfl | rfl
              · rw [Set.union_comm]; exact hU.2 F (by simp)
              · rw [Set.union_comm]; exact hV.2 F (by simp)
              · rw [Set.union_comm]; exact hW.2 F (by simp)
    have hrk4 := rank_union_three_eq_four_of_two_le_mk_coplanarLines hPA hReg
      hSkewUV hSkewVW hSkewUW h2_dual
    rw [hEq𝒮]
    exact (coplanarLines_of_isWeaklyModular_rank_four hWM hSkewUV hSkewVW hSkewUW hrk4).1
      (Or.inl (Or.inl hxU))
  have hUnion : ⋃₀ coplanarLines ({A', B', C'} : Set (Set X)) =
      ⋃₀ coplanarLines (coplanarLines ({A', B', C'} : Set (Set X))) := by
    apply Set.Subset.antisymm
    · exact hSub ⟨h3ℛ, A', B', C', hA'B', hB'C', hA'C', rfl⟩
    · have h := hSub hDual_reg
      rwa [hBidual] at h
  exact ⟨hDual_reg, hEq, hBidual, hUnion⟩

end Liner
