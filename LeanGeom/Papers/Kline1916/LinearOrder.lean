import Mathlib.Data.Set.Finite.Basic
import LeanGeom.Papers.Kline1916.Axioms

/-!
# Kline (1916): Linear Order and Line Determination (Sections 3–4)

Formalization of Sections 3 and 4 (Theorems 1–20) of:
J. R. Kline, *Double Elliptic Geometry in Terms of Point and Order Alone*,
Annals of Mathematics, Vol. 18, No. 1 (Sep., 1916), pp. 31–44.

## Main Results
- Section 3 (`[KlineOrder P]`):
  - `exists_betw_of_ne_of_not_isOpposite` (Theorem 1)
  - `IsOpposite.symm` (Theorem 2), `IsOpposite.unique` (Theorem 7)
  - `opp`: the unique opposite of a point, with involutive/order API
  - `betw_ne_of_left`, `betw_not_isOpposite_left`, `betw_ne_right`,
    `betw_not_isOpposite_right` (Theorem 3)
  - `not_betw_cyc` (Theorem 4), `not_betw_cyc'` (Theorem 9)
  - `exists_ne_not_isOpposite` (Theorem 6), `betw_ne_left` (Theorem 8)
  - `exists_betw_mid` (Theorem 10), `not_betw_opp_mid` (Theorem 11)
  - `betw_trans_right` (Theorem 12), `infinite_points` (Theorem 13)
  - `line_comm`, `line_opp_left`, `line_opp_right`, `line_opp_opp` (Theorem 14)
  - `opp_mem_line` (Theorem 15), `mem_line_swap` (Theorem 16)
- Section 4 (`[KlinePasch P]`):
  - `mem_line_of_betw_betw` (Theorem 17)
  - `mem_line_of_mem_line_of_mem_line` (Theorem 18)
  - `line_eq_of_mem_of_mem` (Theorem 19)
  - `eq_or_eq_opp_of_mem_inter_line` (Theorem 20)
-/

namespace LeanGeom.Papers.Kline1916

/-! ## Section 3: Consequences of Axioms I–V -/

section Section3

variable {P : Type*} [KlineOrder P]

/-- Theorem 1: If `A ≠ B` and `B` is not an opposite of `A`, then `∃ C, Betw A B C`. -/
theorem exists_betw_of_ne_of_not_isOpposite {A B : P}
    (hne : A ≠ B) (hnopp : ¬ IsOpposite A B) : ∃ C : P, Betw A B C := by
  by_contra h
  push Not at h
  exact hnopp ⟨hne, h⟩

/-- Theorem 2: The opposite relation is symmetric. -/
theorem IsOpposite.symm {A A₁ : P} (h : IsOpposite A A₁) : IsOpposite A₁ A := by
  refine ⟨h.1.symm, fun C hC => ?_⟩
  obtain ⟨C', hC'⟩ := KlineOrder.axiomI C
  have h1 : Betw C A A₁ := KlineOrder.axiomIII hC
  have h2 : Betw C' A₁ A := KlineOrder.axiomIV h1 hC'
  exact h.2 C' (KlineOrder.axiomIII h2)

/-- Theorem 3 (Case I): If `Betw A B C`, then `C ≠ A`. -/
theorem betw_ne_of_left {A B C : P} (h : Betw A B C) : C ≠ A := by
  rintro rfl
  obtain ⟨C', hC'⟩ := KlineOrder.axiomI C
  obtain ⟨B', hB'⟩ := KlineOrder.axiomI B
  have h1 : Betw C' C B := KlineOrder.axiomIV h hC'
  have h2 : Betw B C C' := KlineOrder.axiomIII h1
  have h3 : Betw B' C' C := KlineOrder.axiomIV h2 hB'
  exact hC'.2 B' (KlineOrder.axiomIII h3)

/-- Theorem 3 (Case II): If `Betw A B C`, then `C` is not an opposite of `A`. -/
theorem betw_not_isOpposite_left {A B C : P} (h : Betw A B C) : ¬ IsOpposite A C := by
  intro hAC
  have h1 : Betw C C B := KlineOrder.axiomIV h hAC
  have h2 : Betw C B A := KlineOrder.axiomIII h
  have h3 : Betw C C A := KlineOrder.axiomV h1 h2
  exact hAC.2 C (KlineOrder.axiomIII h3)

/-- Theorem 3 (Case III): If `Betw A B C`, then `C ≠ B`. -/
theorem betw_ne_right {A B C : P} (h : Betw A B C) : C ≠ B := by
  rintro rfl
  obtain ⟨C', hC'⟩ := KlineOrder.axiomI C
  have h1 : Betw C C A := KlineOrder.axiomIII h
  have h2 : Betw C' A C := KlineOrder.axiomIV h1 hC'
  exact betw_not_isOpposite_left (KlineOrder.axiomIII h2) hC'

/-- Theorem 3 (Case IV): If `Betw A B C`, then `C` is not an opposite of `B`. -/
theorem betw_not_isOpposite_right {A B C : P} (h : Betw A B C) : ¬ IsOpposite B C := by
  intro hBC
  obtain ⟨A', hA'⟩ := KlineOrder.axiomI A
  have h1 : Betw A' C B := KlineOrder.axiomIV h hA'
  exact hBC.2 A' (KlineOrder.axiomIII h1)

/-- Theorem 4: If `Betw A B C`, then `¬ Betw B C A`. -/
theorem not_betw_cyc {A B C : P} (h : Betw A B C) : ¬ Betw B C A := by
  intro h'
  have h1 : Betw A C B := KlineOrder.axiomIII h'
  exact betw_ne_right (KlineOrder.axiomV h h1) rfl

/-- Theorem 5: Two distinct opposites of the same point are opposites of each other. -/
theorem isOpposite_of_isOpposite_of_isOpposite {A A₁ A₂ : P}
    (hne : A₁ ≠ A₂) (h1 : IsOpposite A A₁) (h2 : IsOpposite A A₂) : IsOpposite A₁ A₂ := by
  by_contra hnopp
  obtain ⟨C, hC⟩ := exists_betw_of_ne_of_not_isOpposite hne hnopp
  have h3 : Betw A C A₂ := KlineOrder.axiomIV hC h1.symm
  have h4 : Betw A₂ C A := KlineOrder.axiomIII h3
  have h5 : Betw A A C := KlineOrder.axiomIV h4 h2.symm
  exact betw_ne_right (KlineOrder.axiomIII h5) rfl

/-- Theorem 6: For every point `X`, there exists `Y` distinct from `X` and not opposite to `X`. -/
theorem exists_ne_not_isOpposite (X : P) : ∃ Y : P, Y ≠ X ∧ ¬ IsOpposite X Y := by
  obtain ⟨A, B, hAB, hnopp⟩ := KlineOrder.axiomII (P := P)
  by_cases hA : A ≠ X ∧ ¬ IsOpposite X A
  · exact ⟨A, hA⟩
  by_cases hB : B ≠ X ∧ ¬ IsOpposite X B
  · exact ⟨B, hB⟩
  rw [not_and_or, not_not, not_not] at hA hB
  rcases hA with rfl | hXA <;> rcases hB with rfl | hXB
  · exact (hAB rfl).elim
  · exact (hnopp hXB).elim
  · exact (hnopp hXA.symm).elim
  · exact (hnopp (isOpposite_of_isOpposite_of_isOpposite hAB hXA hXB)).elim

/-- Theorem 7: No point has more than one opposite. -/
theorem IsOpposite.unique {C C₁ C₂ : P} (h1 : IsOpposite C C₁) (h2 : IsOpposite C C₂) :
    C₁ = C₂ := by
  by_contra hne
  obtain ⟨B, hBC, hnopp⟩ := exists_ne_not_isOpposite C
  obtain ⟨D, hCBD⟩ := exists_betw_of_ne_of_not_isOpposite hBC.symm hnopp
  have hC1 : Betw C₁ D B := KlineOrder.axiomIV hCBD h1
  have hC2 : Betw C₂ D B := KlineOrder.axiomIV hCBD h2
  have h12 : IsOpposite C₁ C₂ := isOpposite_of_isOpposite_of_isOpposite hne h1 h2
  have hC2' : Betw C₂ B D := KlineOrder.axiomIV hC1 h12
  exact not_betw_cyc hC2 (KlineOrder.axiomIII hC2')

/-- The unique opposite of a point `A` (well-defined by Axiom I and Theorem 7). -/
noncomputable def opp (A : P) : P :=
  Classical.choose (KlineOrder.axiomI A)

theorem isOpposite_opp (A : P) : IsOpposite A (opp A) :=
  Classical.choose_spec (KlineOrder.axiomI A)

theorem opp_eq_of_isOpposite {A B : P} (h : IsOpposite A B) : opp A = B :=
  (isOpposite_opp A).unique h

theorem isOpposite_iff_eq_opp {A B : P} : IsOpposite A B ↔ B = opp A :=
  ⟨fun h => (opp_eq_of_isOpposite h).symm, fun h => h ▸ isOpposite_opp A⟩

@[simp]
theorem opp_opp (A : P) : opp (opp A) = A :=
  opp_eq_of_isOpposite (isOpposite_opp A).symm

theorem opp_ne (A : P) : opp A ≠ A :=
  (isOpposite_opp A).1.symm

theorem ne_opp (A : P) : A ≠ opp A :=
  (isOpposite_opp A).1

@[simp]
theorem opp_inj {A B : P} : opp A = opp B ↔ A = B :=
  ⟨fun h => by rw [← opp_opp A, h, opp_opp], fun h => h ▸ rfl⟩

theorem eq_opp_iff_opp_eq {A B : P} : A = opp B ↔ opp A = B := by
  constructor <;> rintro rfl <;> simp

theorem not_betw_opp (A C : P) : ¬ Betw A (opp A) C :=
  (isOpposite_opp A).2 C

theorem betw_opp_left {A B C : P} (h : Betw A B C) : Betw (opp A) C B :=
  KlineOrder.axiomIV h (isOpposite_opp A)

theorem betw_opp_right {A B C : P} (h : Betw A B C) : Betw B A (opp C) :=
  KlineOrder.axiomIII (betw_opp_left (KlineOrder.axiomIII h))

theorem betw_opp_all {A B C : P} (h : Betw A B C) : Betw (opp A) (opp B) (opp C) :=
  KlineOrder.axiomIII (betw_opp_left (betw_opp_right (betw_opp_left h)))

theorem betw_opp_mid_swap {A B C : P} (h : Betw A (opp B) C) : Betw A (opp C) B := by
  have h1 : Betw (opp C) A (opp B) := betw_opp_left (KlineOrder.axiomIII h)
  have h2 : Betw B (opp C) A := by
    have := betw_opp_left (KlineOrder.axiomIII h1)
    rwa [opp_opp] at this
  exact KlineOrder.axiomIII h2

/-- Theorem 8: If `Betw A B C`, then `B ≠ A`. -/
theorem betw_ne_left {A B C : P} (h : Betw A B C) : B ≠ A := by
  rintro rfl
  exact betw_ne_right (KlineOrder.axiomIII h) rfl

theorem betw_ne_opp_left {A B C : P} (h : Betw A B C) : C ≠ opp A :=
  fun hc => betw_not_isOpposite_left h (isOpposite_iff_eq_opp.mpr hc)

theorem betw_ne_opp_right {A B C : P} (h : Betw A B C) : C ≠ opp B :=
  fun hc => betw_not_isOpposite_right h (isOpposite_iff_eq_opp.mpr hc)

theorem betw_ne_opp_mid_left {A B C : P} (h : Betw A B C) : B ≠ opp A :=
  fun hb => not_betw_opp A C (hb ▸ h)

/-- Theorem 9: If `Betw A B C`, then `¬ Betw C A B`. -/
theorem not_betw_cyc' {A B C : P} (h : Betw A B C) : ¬ Betw C A B :=
  fun h' => not_betw_cyc (KlineOrder.axiomIII h) (KlineOrder.axiomIII h')

/-- Theorem 10: Between any two distinct, non-opposite points there is a third point. -/
theorem exists_betw_mid {A B : P} (hne : A ≠ B) (hnopp : B ≠ opp A) : ∃ C : P, Betw A C B := by
  have h1 : opp A ≠ B := hnopp.symm
  have h2 : ¬ IsOpposite (opp A) B := by
    rw [isOpposite_iff_eq_opp, opp_opp]
    exact hne.symm
  obtain ⟨C, hC⟩ := exists_betw_of_ne_of_not_isOpposite h1 h2
  exact ⟨C, by simpa using betw_opp_left hC⟩

/-- Theorem 11: If `Betw A B C`, then `¬ Betw A (opp B) C`. -/
theorem not_betw_opp_mid {A B C : P} (h : Betw A B C) : ¬ Betw A (opp B) C := by
  intro h'
  have h1 : Betw A (opp C) B := betw_opp_mid_swap h'
  have h2 : Betw A (opp C) C := KlineOrder.axiomV h1 h
  exact not_betw_opp C A (KlineOrder.axiomIII h2)

/-- Theorem 12: If `Betw A B C` and `Betw A C D`, then `Betw B C D`. -/
theorem betw_trans_right {A B C D : P} (h1 : Betw A B C) (h2 : Betw A C D) : Betw B C D := by
  have h3 : Betw C B A := KlineOrder.axiomIII h1
  have h4 : Betw C A (opp D) := betw_opp_right h2
  have h5 : Betw C B (opp D) := KlineOrder.axiomV h3 h4
  have h6 : Betw D C B := by
    have := betw_opp_left (KlineOrder.axiomIII h5)
    rwa [opp_opp] at this
  exact KlineOrder.axiomIII h6

/-- Theorem 13: There exist infinitely many points. -/
theorem infinite_points : Infinite P := by
  obtain ⟨A, B, hAB, hnopp⟩ := KlineOrder.axiomII (P := P)
  have step : ∀ X : P, X ≠ A ∧ X ≠ opp A → ∃ Y : P, Betw A X Y ∧ Y ≠ A ∧ Y ≠ opp A := by
    intro X ⟨hXA, hXoppA⟩
    have hAX : ¬ IsOpposite A X := by rwa [isOpposite_iff_eq_opp]
    obtain ⟨Y, hY⟩ := exists_betw_of_ne_of_not_isOpposite hXA.symm hAX
    exact ⟨Y, hY, betw_ne_of_left hY, betw_ne_opp_left hY⟩
  let f : ℕ → {X : P // X ≠ A ∧ X ≠ opp A} :=
    Nat.rec ⟨B, hAB.symm, fun h => hnopp (isOpposite_iff_eq_opp.mpr h)⟩
      fun _ prev =>
        ⟨Classical.choose (step prev.1 prev.2),
         (Classical.choose_spec (step prev.1 prev.2)).2⟩
  have hstep : ∀ n : ℕ, Betw A (f n).1 (f (n + 1)).1 :=
    fun n => (Classical.choose_spec (step (f n).1 (f n).2)).1
  have hmono : ∀ i j : ℕ, i < j → Betw A (f i).1 (f j).1 := by
    intro i j hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero i)
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact KlineOrder.axiomV (ih hlt) (hstep k)
      · exact hstep i
  refine Infinite.of_injective (fun n => (f n).1) fun i j hij => ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij.symm (betw_ne_right (hmono i j hlt))
  · rfl
  · exact absurd hij (betw_ne_right (hmono j i hgt))

/-- Explicit characterization of membership in `line A B` using `opp`. -/
theorem mem_line_iff {A B X : P} :
    X ∈ line A B ↔
      X = A ∨ X = opp A ∨ X = B ∨ X = opp B ∨
      Betw X A B ∨ Betw A X B ∨ Betw A B X ∨ Betw A (opp X) B := by
  simp only [line, Set.mem_ofPred_eq, isOpposite_iff_eq_opp]
  constructor
  · rintro (h | h | h | h | h | h | h | ⟨X', rfl, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · rintro (h | h | h | h | h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨opp X, rfl, h⟩))))))

theorem left_mem_line (A B : P) : A ∈ line A B :=
  mem_line_iff.mpr (Or.inl rfl)

theorem right_mem_line (A B : P) : B ∈ line A B :=
  mem_line_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))

/-- Theorem 14 (part 1): `line A B = line B A`. -/
theorem line_comm (A B : P) : line A B = line B A := by
  ext X
  simp only [mem_line_iff]
  constructor
  · rintro (rfl | rfl | rfl | rfl | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (KlineOrder.axiomIII h)))))))
  · rintro (rfl | rfl | rfl | rfl | h | h | h | h)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (KlineOrder.axiomIII h)))))))

private theorem line_opp_left_subset (A B : P) : line A B ⊆ line (opp A) B := by
  intro X hX
  rw [mem_line_iff] at hX ⊢
  rcases hX with rfl | rfl | rfl | rfl | h | h | h | h
  · exact Or.inr (Or.inl (opp_opp X).symm)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (betw_opp_left (KlineOrder.axiomIII (betw_opp_left h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (betw_opp_left h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (betw_opp_left h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by simpa [opp_opp] using KlineOrder.axiomIII (betw_opp_right (betw_opp_left h)))))))

/-- Theorem 14 (part 2): `line A B = line (opp A) B`. -/
theorem line_opp_left (A B : P) : line A B = line (opp A) B := by
  refine Set.Subset.antisymm (line_opp_left_subset A B) ?_
  simpa [opp_opp] using line_opp_left_subset (opp A) B

/-- Theorem 14 (part 3): `line A B = line A (opp B)`. -/
theorem line_opp_right (A B : P) : line A B = line A (opp B) := by
  rw [line_comm A B, line_opp_left B A, line_comm]

/-- Theorem 14 (part 4): `line A B = line (opp A) (opp B)`. -/
theorem line_opp_opp (A B : P) : line A B = line (opp A) (opp B) := by
  rw [line_opp_left, line_opp_right]

/-- Theorem 15: If `C ∈ line A B`, then `opp C ∈ line A B`. -/
theorem opp_mem_line {A B C : P} (h : C ∈ line A B) : opp C ∈ line A B := by
  rw [mem_line_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | h | h | h | h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (opp_opp A)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (opp_opp B)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (KlineOrder.axiomIII (betw_opp_left h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [opp_opp] using h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (betw_opp_left (KlineOrder.axiomIII h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- Theorem 16: If `C ∈ line A B` with `C ≠ A` and `C ≠ opp A`, then `B ∈ line A C`. -/
theorem mem_line_swap {A B C : P} (hC : C ∈ line A B)
    (hCA : C ≠ A) (hCA' : C ≠ opp A) : B ∈ line A C := by
  rw [mem_line_iff] at hC ⊢
  rcases hC with rfl | rfl | rfl | rfl | h | h | h | h
  · exact (hCA rfl).elim
  · exact (hCA' rfl).elim
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (opp_opp B).symm)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomIII h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (betw_opp_mid_swap h)))))))

end Section3

/-! ## Section 4: Consequences of Axioms I–V and VII -/

section Section4

variable {P : Type*} [KlinePasch P]

/-- Theorem 17: If `Betw A B C` and `Betw B C D`, then `D ∈ line A B`. -/
theorem mem_line_of_betw_betw {A B C D : P} (h1 : Betw A B C) (h2 : Betw B C D) :
    D ∈ line A B := by
  by_contra hD
  have hDA : D ≠ A := fun h => hD (h ▸ left_mem_line A B)
  have hDA' : D ≠ opp A := fun h => hD (h ▸ opp_mem_line (left_mem_line A B))
  obtain ⟨F, hF⟩ := exists_betw_mid hDA (fun h => hDA' (eq_opp_iff_opp_eq.mp h).symm)
  obtain ⟨H, hCCH, _⟩ := KlinePasch.axiomVII hD h1 h2 ⟨F, hF⟩
  exact betw_ne_left hCCH rfl

private theorem mem_line_of_betw_left_left {A B C D : P}
    (hC : Betw C A B) (hD : Betw D A B) (hCD : C ≠ D) (hCD' : D ≠ opp C) :
    A ∈ line C D := by
  have hD' : Betw A B (opp D) := KlineOrder.axiomIII (betw_opp_left hD)
  have hD'_on : opp D ∈ line C A := mem_line_of_betw_betw hC hD'
  have hD_on : D ∈ line C A := by simpa [opp_opp] using opp_mem_line hD'_on
  exact mem_line_swap hD_on hCD.symm hCD'

private theorem mem_line_of_betw_mid_mid {A B C D : P}
    (hC : Betw A C B) (hD : Betw A D B) (hCD : C ≠ D) (hCD' : D ≠ opp C) :
    A ∈ line C D := by
  have hC' : Betw C A (opp B) := betw_opp_right hC
  have hD' : Betw A (opp B) (opp D) :=
    betw_opp_right (KlineOrder.axiomIII (betw_opp_right hD))
  have hD'_on : opp D ∈ line C A := mem_line_of_betw_betw hC' hD'
  have hD_on : D ∈ line C A := by simpa [opp_opp] using opp_mem_line hD'_on
  exact mem_line_swap hD_on hCD.symm hCD'

private theorem mem_line_of_betw_left_mid {A B C D : P}
    (hC : Betw C A B) (hD : Betw A D B) : A ∈ line C D := by
  have h1 : Betw B D A := KlineOrder.axiomIII hD
  have h2 : Betw B A C := KlineOrder.axiomIII hC
  have h3 : Betw D A C := betw_trans_right h1 h2
  exact mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    (KlineOrder.axiomIII h3)))))))

private theorem mem_line_of_betw_left_right {A B C D : P}
    (hC : Betw C A B) (hD : Betw A B D) (hCD : C ≠ D) (hCD' : D ≠ opp C) :
    A ∈ line C D := by
  have hD_on : D ∈ line C A := mem_line_of_betw_betw hC hD
  exact mem_line_swap hD_on hCD.symm hCD'

private theorem mem_line_of_betw_three {A B C D : P}
    (hC : Betw C A B ∨ Betw A C B ∨ Betw A B C)
    (hD : Betw D A B ∨ Betw A D B ∨ Betw A B D)
    (hCD : C ≠ D) (hCD' : D ≠ opp C) : A ∈ line C D := by
  rcases hC with hC | hC | hC <;> rcases hD with hD | hD | hD
  · exact mem_line_of_betw_left_left hC hD hCD hCD'
  · exact mem_line_of_betw_left_mid hC hD
  · exact mem_line_of_betw_left_right hC hD hCD hCD'
  · rw [line_comm]
    exact mem_line_of_betw_left_mid hD hC
  · exact mem_line_of_betw_mid_mid hC hD hCD hCD'
  · exact mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomV hC hD))))))
  · rw [line_comm]
    exact mem_line_of_betw_left_right hD hC hCD.symm (fun h => hCD' (eq_opp_iff_opp_eq.mpr h.symm))
  · rw [line_comm]
    exact mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (KlineOrder.axiomV hD hC))))))
  · rw [line_opp_opp]
    exact mem_line_of_betw_left_left
      (betw_opp_left (KlineOrder.axiomIII hC))
      (betw_opp_left (KlineOrder.axiomIII hD))
      (fun h => hCD (opp_inj.mp h))
      (fun h => hCD' (by simpa [opp_opp] using congrArg opp h))

/-- Theorem 18: If `C, D ∈ line A B` with `C ≠ D` and `D ≠ opp C`, then `A ∈ line C D`. -/
theorem mem_line_of_mem_line_of_mem_line {A B C D : P}
    (hC : C ∈ line A B) (hD : D ∈ line A B) (hCD : C ≠ D) (hCD' : D ≠ opp C) :
    A ∈ line C D := by
  rw [mem_line_iff] at hC hD
  rcases hC with rfl | rfl | rfl | rfl | hC
  · exact left_mem_line C D
  · simpa [opp_opp] using opp_mem_line (left_mem_line (opp A) D)
  · have hD_CA : D ∈ line C A := line_comm A C ▸ mem_line_iff.mpr hD
    exact mem_line_swap hD_CA hCD.symm hCD'
  · rw [line_opp_left, opp_opp]
    have hD_BA : D ∈ line B A := line_comm A B ▸ mem_line_iff.mpr hD
    exact mem_line_swap hD_BA (fun h => hCD' (h ▸ (opp_opp B).symm)) (fun h => hCD h.symm)
  rcases hD with rfl | rfl | rfl | rfl | hD
  · exact right_mem_line C D
  · simpa [opp_opp] using opp_mem_line (right_mem_line C (opp A))
  · rw [line_comm]
    have hC_DA : C ∈ line D A :=
      line_comm A D ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr hC))))
    exact mem_line_swap hC_DA hCD (fun h => hCD' (eq_opp_iff_opp_eq.mpr h.symm))
  · rw [line_comm, line_opp_left, opp_opp]
    have hC_BA : C ∈ line B A :=
      line_comm A B ▸ mem_line_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr hC))))
    exact mem_line_swap hC_BA (fun h => hCD' (h ▸ rfl)) (fun h => hCD h)
  rcases hC with hC1 | hC2 | hC3 | hC4 <;> rcases hD with hD1 | hD2 | hD3 | hD4
  · exact mem_line_of_betw_three (Or.inl hC1) (Or.inl hD1) hCD hCD'
  · exact mem_line_of_betw_three (Or.inl hC1) (Or.inr (Or.inl hD2)) hCD hCD'
  · exact mem_line_of_betw_three (Or.inl hC1) (Or.inr (Or.inr hD3)) hCD hCD'
  · rw [line_opp_right]
    exact mem_line_of_betw_three (Or.inl hC1) (Or.inr (Or.inl hD4))
      (fun h => hCD' (eq_opp_iff_opp_eq.mp h).symm) (fun h => hCD (opp_inj.mp h).symm)
  · exact mem_line_of_betw_three (Or.inr (Or.inl hC2)) (Or.inl hD1) hCD hCD'
  · exact mem_line_of_betw_three (Or.inr (Or.inl hC2)) (Or.inr (Or.inl hD2)) hCD hCD'
  · exact mem_line_of_betw_three (Or.inr (Or.inl hC2)) (Or.inr (Or.inr hD3)) hCD hCD'
  · rw [line_opp_right]
    exact mem_line_of_betw_three (Or.inr (Or.inl hC2)) (Or.inr (Or.inl hD4))
      (fun h => hCD' (eq_opp_iff_opp_eq.mp h).symm) (fun h => hCD (opp_inj.mp h).symm)
  · exact mem_line_of_betw_three (Or.inr (Or.inr hC3)) (Or.inl hD1) hCD hCD'
  · exact mem_line_of_betw_three (Or.inr (Or.inr hC3)) (Or.inr (Or.inl hD2)) hCD hCD'
  · exact mem_line_of_betw_three (Or.inr (Or.inr hC3)) (Or.inr (Or.inr hD3)) hCD hCD'
  · rw [line_opp_right]
    exact mem_line_of_betw_three (Or.inr (Or.inr hC3)) (Or.inr (Or.inl hD4))
      (fun h => hCD' (eq_opp_iff_opp_eq.mp h).symm) (fun h => hCD (opp_inj.mp h).symm)
  · rw [line_opp_left]
    exact mem_line_of_betw_three (Or.inr (Or.inl hC4)) (Or.inl hD1)
      (fun h => hCD' h.symm) (fun h => hCD (by simpa [opp_opp] using h.symm))
  · rw [line_opp_left]
    exact mem_line_of_betw_three (Or.inr (Or.inl hC4)) (Or.inr (Or.inl hD2))
      (fun h => hCD' h.symm) (fun h => hCD (by simpa [opp_opp] using h.symm))
  · rw [line_opp_left]
    exact mem_line_of_betw_three (Or.inr (Or.inl hC4)) (Or.inr (Or.inr hD3))
      (fun h => hCD' h.symm) (fun h => hCD (by simpa [opp_opp] using h.symm))
  · rw [line_opp_opp]
    exact mem_line_of_betw_three (Or.inr (Or.inl hC4)) (Or.inr (Or.inl hD4))
      (fun h => hCD (opp_inj.mp h))
      (fun h => hCD' (by simpa [opp_opp] using congrArg opp h))

private theorem line_subset_of_mem_left {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∈ line A B) (hCA : C ≠ A) (hCA' : C ≠ opp A) : line A C ⊆ line A B := by
  intro X hX
  have hB : B ∈ line A C := mem_line_swap hC hCA hCA'
  by_cases hXB : X = B
  · exact hXB ▸ right_mem_line A B
  by_cases hXB' : X = opp B
  · exact hXB' ▸ opp_mem_line (right_mem_line A B)
  have hA : A ∈ line X B := mem_line_of_mem_line_of_mem_line hX hB hXB
    (fun h => hXB' (eq_opp_iff_opp_eq.mpr h.symm))
  rw [line_comm] at hA ⊢
  exact mem_line_swap hA hAB (fun h => hAB' (eq_opp_iff_opp_eq.mpr h.symm))

private theorem line_eq_of_mem_left {A B C : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∈ line A B) (hCA : C ≠ A) (hCA' : C ≠ opp A) : line A C = line A B := by
  refine Set.Subset.antisymm (line_subset_of_mem_left hAB hAB' hC hCA hCA') ?_
  exact line_subset_of_mem_left hCA.symm hCA' (mem_line_swap hC hCA hCA') hAB.symm hAB'

/-- Theorem 19: Any two distinct, non-opposite points of `line A B` determine the same line. -/
theorem line_eq_of_mem_of_mem {A B C D : P} (hAB : A ≠ B) (hAB' : B ≠ opp A)
    (hC : C ∈ line A B) (hD : D ∈ line A B) (hCD : C ≠ D) (hCD' : D ≠ opp C) :
    line C D = line A B := by
  by_cases hCA : C = A
  · subst hCA
    exact line_eq_of_mem_left hAB hAB' hD hCD.symm hCD'
  by_cases hCA' : C = opp A
  · subst hCA'
    rw [line_opp_left, opp_opp]
    exact line_eq_of_mem_left hAB hAB' hD
      (fun h => hCD' (h ▸ (opp_opp A).symm)) (fun h => hCD h.symm)
  have hAC : line A C = line A B := line_eq_of_mem_left hAB hAB' hC hCA hCA'
  rw [← hAC, line_comm A C] at hD ⊢
  exact line_eq_of_mem_left hCA (fun h => hCA' (eq_opp_iff_opp_eq.mpr h.symm)) hD hCD.symm hCD'

/-- Theorem 20: Two distinct lines can have at most a point and its opposite in common. -/
theorem eq_or_eq_opp_of_mem_inter_line {l₁ l₂ : Set P} (hl₁ : IsLine l₁) (hl₂ : IsLine l₂)
    (hne : l₁ ≠ l₂) {X Y : P} (hX1 : X ∈ l₁) (hX2 : X ∈ l₂) (hY1 : Y ∈ l₁) (hY2 : Y ∈ l₂) :
    Y = X ∨ Y = opp X := by
  by_contra h
  push Not at h
  rcases hl₁ with ⟨A, B, hAB, hAB', rfl⟩
  rcases hl₂ with ⟨C, D, hCD, hCD', rfl⟩
  have h1 := line_eq_of_mem_of_mem hAB (fun h => hAB' (isOpposite_iff_eq_opp.mpr h))
    hX1 hY1 h.1.symm h.2
  have h2 := line_eq_of_mem_of_mem hCD (fun h => hCD' (isOpposite_iff_eq_opp.mpr h))
    hX2 hY2 h.1.symm h.2
  exact hne (h1.symm.trans h2)

end Section4

end LeanGeom.Papers.Kline1916
