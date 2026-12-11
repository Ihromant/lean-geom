import LeanGeom.Liner.Parallelity
import LeanGeom.Examples.Playfair
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Module.Basic

/-!
# Chapter 6 Exercises

Formalization of standalone and concrete exercises from Chapter 6:
- **Exercise 6.1.6** (`exercise_6_1_6`): A 6-point liner containing two lines `L, Λ` such that
  `IsSubparallel L Λ` but `¬ IsSubparallel Λ L`.
- **Exercise 6.5.7** (`exercise_6_5_7`): An affine 3-regular liner (`Hall81` from Example 4.1.11)
  containing lines `L₁, L₂, L₃` with `IsParallel L₁ L₂`, `IsParallel L₂ L₃`, and
  `¬ IsParallel L₁ L₃`.
- **Exercise 6.8.9** (`vectorSpaceLiner`, `exercise_6_8_9`): Every vector space `V` over a field
  `F` of characteristic `2` endowed with its canonical line relation is a Boolean liner.
-/

open Set Cardinal

namespace Liner.Exercises

/-! ## Exercise 6.1.6 -/

section Ex616

/-- Strict collinearity on `Fin 6` with three 3-point lines `{2, 3, 4}`, `{0, 3, 5}`, `{1, 4, 5}`
    and all other lines of size 2. -/
private def ex616P (x y z : Fin 6) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ((x ∈ ({2, 3, 4} : Finset (Fin 6)) ∧ y ∈ ({2, 3, 4} : Finset (Fin 6)) ∧
        z ∈ ({2, 3, 4} : Finset (Fin 6))) ∨
     (x ∈ ({0, 3, 5} : Finset (Fin 6)) ∧ y ∈ ({0, 3, 5} : Finset (Fin 6)) ∧
        z ∈ ({0, 3, 5} : Finset (Fin 6))) ∨
     (x ∈ ({1, 4, 5} : Finset (Fin 6)) ∧ y ∈ ({1, 4, 5} : Finset (Fin 6)) ∧
        z ∈ ({1, 4, 5} : Finset (Fin 6))))

private instance (x y z : Fin 6) : Decidable (ex616P x y z) :=
  inferInstanceAs (Decidable (_ ∧ _))

private lemma ex616P_perm : ∀ {x y z : Fin 6}, ex616P x y z → ex616P x z y ∧ ex616P y x z := by
  decide

private lemma ex616P_trans :
    ∀ {a b x y : Fin 6}, a ≠ b → x ≠ y → ex616P a x b → ex616P a y b →
      ex616P x a y ∧ ex616P x b y := by
  decide

@[instance_reducible]
private def ex616Liner : Liner (Fin 6) :=
  ofStrictCollinear ex616P ex616P_perm ex616P_trans

/-- **Exercise 6.1.6**: There exists a liner containing two lines `L, Λ` such that
    `IsSubparallel L Λ` holds but `IsSubparallel Λ L` does not. -/
theorem exercise_6_1_6 :
    ∃ (X : Type) (inst : Liner X) (L Λ : Set X),
      @IsLine X inst L ∧ @IsLine X inst Λ ∧
      @IsSubparallel X inst L Λ ∧ ¬ @IsSubparallel X inst Λ L := by
  let : Liner (Fin 6) := ex616Liner
  let L : Set (Fin 6) := line (0 : Fin 6) 1
  let Λ : Set (Fin 6) := line (2 : Fin 6) 3
  have hL : IsLine L := ⟨0, 1, by decide, rfl⟩
  have hΛ : IsLine Λ := ⟨2, 3, by decide, rfl⟩
  have hL_eq : L = {0, 1} := by
    ext z; change (z = 0 ∨ z = 1 ∨ ((0 : Fin 6) ≠ 1 ∧ ex616P 0 z 1)) ↔ z ∈ ({0, 1} : Set (Fin 6))
    fin_cases z <;> decide
  have hΛ_eq : Λ = {2, 3, 4} := by
    ext z
    change (z = 2 ∨ z = 3 ∨ ((2 : Fin 6) ≠ 3 ∧ ex616P 2 z 3)) ↔ z ∈ ({2, 3, 4} : Set (Fin 6))
    fin_cases z <;> decide
  have h5_03 : (5 : Fin 6) ∈ line (0 : Fin 6) 3 := by
    change (5 : Fin 6) = 0 ∨ (5 : Fin 6) = 3 ∨ ((0 : Fin 6) ≠ 3 ∧ ex616P 0 5 3); decide
  have h1_45 : (1 : Fin 6) ∈ line (4 : Fin 6) 5 := by
    change (1 : Fin 6) = 4 ∨ (1 : Fin 6) = 5 ∨ ((4 : Fin 6) ≠ 5 ∧ ex616P 4 1 5); decide
  have h5_14 : (5 : Fin 6) ∈ line (1 : Fin 6) 4 := by
    change (5 : Fin 6) = 1 ∨ (5 : Fin 6) = 4 ∨ ((1 : Fin 6) ≠ 4 ∧ ex616P 1 5 4); decide
  have h0_35 : (0 : Fin 6) ∈ line (3 : Fin 6) 5 := by
    change (0 : Fin 6) = 3 ∨ (0 : Fin 6) = 5 ∨ ((3 : Fin 6) ≠ 5 ∧ ex616P 3 0 5); decide
  have hsub : IsSubparallel L Λ := by
    intro a ha x hx
    rw [hL_eq] at ha hx
    have h3Λ : (3 : Fin 6) ∈ Λ := hΛ_eq ▸ by simp
    have h4Λ : (4 : Fin 6) ∈ Λ := hΛ_eq ▸ by simp
    rcases ha with rfl | rfl
    · have h0 : (0 : Fin 6) ∈ flatHull (insert 0 Λ) := subset_flatHull _ (Or.inl rfl)
      have h3 : (3 : Fin 6) ∈ flatHull (insert 0 Λ) := subset_flatHull _ (Or.inr h3Λ)
      have h4 : (4 : Fin 6) ∈ flatHull (insert 0 Λ) := subset_flatHull _ (Or.inr h4Λ)
      have h5 : (5 : Fin 6) ∈ flatHull (insert 0 Λ) := isFlat_flatHull _ 0 h0 3 h3 h5_03
      have h1 : (1 : Fin 6) ∈ flatHull (insert 0 Λ) := isFlat_flatHull _ 4 h4 5 h5 h1_45
      rcases hx with rfl | rfl <;> assumption
    · have h1 : (1 : Fin 6) ∈ flatHull (insert 1 Λ) := subset_flatHull _ (Or.inl rfl)
      have h3 : (3 : Fin 6) ∈ flatHull (insert 1 Λ) := subset_flatHull _ (Or.inr h3Λ)
      have h4 : (4 : Fin 6) ∈ flatHull (insert 1 Λ) := subset_flatHull _ (Or.inr h4Λ)
      have h5 : (5 : Fin 6) ∈ flatHull (insert 1 Λ) := isFlat_flatHull _ 1 h1 4 h4 h5_14
      have h0 : (0 : Fin 6) ∈ flatHull (insert 1 Λ) := isFlat_flatHull _ 3 h3 5 h5 h0_35
      rcases hx with rfl | rfl <;> assumption
  have hnot_sub : ¬ IsSubparallel Λ L := by
    intro h
    have h2Λ : (2 : Fin 6) ∈ Λ := hΛ_eq ▸ by simp
    have h3Λ : (3 : Fin 6) ∈ Λ := hΛ_eq ▸ by simp
    have h012_flat : IsFlat ({0, 1, 2} : Set (Fin 6)) := by
      intro u hu v hv z hz
      change z = u ∨ z = v ∨ (u ≠ v ∧ ex616P u z v) at hz
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        fin_cases z <;> simp_all [ex616P]
    have hins_eq : insert (2 : Fin 6) L = ({0, 1, 2} : Set (Fin 6)) := by
      rw [hL_eq]; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    have h3in : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := by
      have := h 2 h2Λ h3Λ
      rwa [hins_eq, flatHull_eq_self h012_flat] at this
    simp at h3in
  exact ⟨Fin 6, ex616Liner, L, Λ, hL, hΛ, hsub, hnot_sub⟩

end Ex616

/-! ## Exercise 6.5.7 -/

/-- **Exercise 6.5.7**: There exists an affine 3-regular liner (`Hall81` from Example 4.1.11)
    containing lines `L₁, L₂, L₃` such that `IsParallel L₁ L₂`, `IsParallel L₂ L₃`,
    and `¬ IsParallel L₁ L₃`. -/
theorem exercise_6_5_7 :
    ∃ (X : Type) (inst : Liner X),
      @IsAffine X inst ∧ @IsKRegular X inst 3 ∧
      ∃ L₁ L₂ L₃ : Set X,
        @IsLine X inst L₁ ∧ @IsLine X inst L₂ ∧ @IsLine X inst L₃ ∧
        @IsParallel X inst L₁ L₂ ∧ @IsParallel X inst L₂ L₃ ∧ ¬ @IsParallel X inst L₁ L₃ := by
  rcases Liner.Examples.example_4_1_11 with ⟨inst, _, hPlay, _, hNotReg, hCard⟩
  let : Liner Liner.Examples.Hall81 := inst
  have hcard2 : (2 : Cardinal) < #Liner.Examples.Hall81 := by rw [hCard]; norm_num
  have h12 : IsPlayfair Liner.Examples.Hall81 ↔
      IsAffine Liner.Examples.Hall81 ∧ IsKRegular Liner.Examples.Hall81 3 ∧
      IsLong Liner.Examples.Hall81 3 :=
    (playfair_tfae (X := Liner.Examples.Hall81) hcard2).out 1 2
  rcases h12.mp hPlay with ⟨hAff, h3Reg, _⟩
  have h3Rk : IsKRanked Liner.Examples.Hall81 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  refine ⟨Liner.Examples.Hall81, inst, hAff, h3Reg, ?_⟩
  by_contra hno
  push Not at hno
  have hReg : IsRegular Liner.Examples.Hall81 :=
    ((isPlayfair_and_isRegular_iff Liner.Examples.Hall81).mpr
      ⟨isBolyai_of_isPlayfair hPlay, h3Rk, hno⟩).2
  exact hNotReg hReg

/-! ## Exercise 6.8.9 -/

section Ex689

/-- Canonical liner structure on a vector space `V` over a field `F`:
    `L x y z ↔ ∃ t : F, y = x + t • (z - x)`. -/
@[instance_reducible]
def vectorSpaceLiner (F : Type*) (V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Liner V where
  L x y z := ∃ t : F, y = x + t • (z - x)
  identity {x y} h := by
    rcases h with ⟨t, ht⟩
    rw [sub_self, smul_zero, add_zero] at ht
    exact ht.symm
  refl x y :=
    ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  exchange {a b x y} h1 h2 hxy := by
    rcases h1 with ⟨t₁, rfl⟩
    rcases h2 with ⟨t₂, rfl⟩
    have hdiff : (a + t₂ • (b - a)) - (a + t₁ • (b - a)) = (t₂ - t₁) • (b - a) := by
      rw [sub_smul, add_sub_add_left_eq_sub]
    have htne : t₂ - t₁ ≠ 0 := by
      intro h0
      apply hxy.symm
      rw [← sub_eq_zero, hdiff, h0, zero_smul]
    refine ⟨⟨-t₁ * (t₂ - t₁)⁻¹, ?_⟩, ⟨(1 - t₁) * (t₂ - t₁)⁻¹, ?_⟩⟩
    · rw [hdiff, smul_smul, mul_assoc, inv_mul_cancel₀ htne, mul_one, neg_smul,
        add_neg_cancel_right]
    · rw [hdiff, smul_smul, mul_assoc, inv_mul_cancel₀ htne, mul_one, sub_smul, one_smul]
      abel

/-- **Exercise 6.8.9**: Every vector space `V` over a field `F` of characteristic `2`,
    endowed with its canonical line relation, is a Boolean liner. -/
theorem exercise_6_8_9 (F : Type*) (V : Type*) [Field F] [AddCommGroup V] [Module F V]
    [CharP F 2] :
    @IsBoolean V (vectorSpaceLiner F V) := by
  let : Liner V := vectorSpaceLiner F V
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have haddF : ∀ c : F, c + c = 0 := fun c => by
    have : c + c = (2 : F) * c := by rw [two_mul]
    rw [this, h2F, zero_mul]
  have hnegF : ∀ c : F, -c = c := fun c => add_eq_zero_iff_neg_eq.mp (haddF c)
  have haddV : ∀ v : V, v + v = 0 := fun v => by
    have : v + v = (2 : F) • v := by rw [two_smul]
    rw [this, h2F, zero_smul]
  have hnegV : ∀ v : V, -v = v := fun v => add_eq_zero_iff_neg_eq.mp (haddV v)
  have hsubV : ∀ u v : V, u - v = u + v := fun u v => by rw [sub_eq_add_neg, hnegV]
  have hline_add : ∀ (x y : V) (t : F),
      x + t • (y - x) = (1 + t) • x + t • y := fun x y t => by
    rw [hsubV, smul_add, add_smul, one_smul, add_assoc, add_comm (t • y)]
  intro a b c d hab_cd hbc_ad
  by_contra hne
  rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨p, ⟨s, hps⟩, ⟨t, hpt⟩⟩
  have hp_eq : (1 + s) • a + s • c = (1 + t) • b + t • d := by
    rw [← hline_add a c s, ← hline_add b d t, ← hps, hpt]
  by_cases hst : s + t = 0
  · have hts : t = s := by
      have := add_eq_zero_iff_eq_neg.mp hst
      rw [hnegF] at this
      exact this.symm
    subst t
    have hq_eq : b + s • (c - b) = a + s • (d - a) := by
      rw [hline_add b c s, hline_add a d s]
      have h1 : ((1 + s) • a + s • c) + ((1 + s) • a + (1 + s) • b) =
          ((1 + s) • b + s • d) + ((1 + s) • a + (1 + s) • b) := congrArg (· + _) hp_eq
      have hl : ((1 + s) • a + s • c) + ((1 + s) • a + (1 + s) • b) =
          (1 + s) • b + s • c := by
        calc ((1 + s) • a + s • c) + ((1 + s) • a + (1 + s) • b)
            = ((1 + s) • a + (1 + s) • a) + ((1 + s) • b + s • c) := by abel
          _ = (1 + s) • b + s • c := by rw [haddV, zero_add]
      have hr : ((1 + s) • b + s • d) + ((1 + s) • a + (1 + s) • b) =
          (1 + s) • a + s • d := by
        calc ((1 + s) • b + s • d) + ((1 + s) • a + (1 + s) • b)
            = ((1 + s) • b + (1 + s) • b) + ((1 + s) • a + s • d) := by abel
          _ = (1 + s) • a + s • d := by rw [haddV, zero_add]
      rw [hl, hr] at h1
      exact h1
    exact Set.notMem_empty (b + s • (c - b)) (hbc_ad ▸ ⟨⟨s, rfl⟩, ⟨s, hq_eq⟩⟩)
  · set u := s + t
    have h1s_eq : 1 + (1 + t) * u⁻¹ = (1 + s) * u⁻¹ := by
      have h1 : u + (1 + t) = 1 + s := by
        dsimp only [u]
        calc s + t + (1 + t) = 1 + s + (t + t) := by abel
          _ = 1 + s := by rw [haddF, add_zero]
      rw [← h1, add_mul u (1 + t) u⁻¹, mul_inv_cancel₀ hst]
    have h1t_eq : 1 + t * u⁻¹ = s * u⁻¹ := by
      have h1 : u + t = s := by
        dsimp only [u]
        rw [add_assoc, haddF, add_zero]
      rw [← h1, add_mul, mul_inv_cancel₀ hst]
    have hscaled : (1 + s) • a + (1 + t) • b = s • c + t • d := by
      have h1 : ((1 + s) • a + s • c) + (s • c + (1 + t) • b) =
          ((1 + t) • b + t • d) + (s • c + (1 + t) • b) := congrArg (· + _) hp_eq
      have hl : ((1 + s) • a + s • c) + (s • c + (1 + t) • b) =
          (1 + s) • a + (1 + t) • b := by
        calc ((1 + s) • a + s • c) + (s • c + (1 + t) • b)
            = (s • c + s • c) + ((1 + s) • a + (1 + t) • b) := by abel
          _ = (1 + s) • a + (1 + t) • b := by rw [haddV, zero_add]
      have hr : ((1 + t) • b + t • d) + (s • c + (1 + t) • b) =
          s • c + t • d := by
        calc ((1 + t) • b + t • d) + (s • c + (1 + t) • b)
            = ((1 + t) • b + (1 + t) • b) + (s • c + t • d) := by abel
          _ = s • c + t • d := by rw [haddV, zero_add]
      rw [hl, hr] at h1
      exact h1
    have hq_eq : a + ((1 + t) * u⁻¹) • (b - a) = c + (t * u⁻¹) • (d - c) := by
      rw [hline_add a b, hline_add c d, h1s_eq, h1t_eq]
      have h := congrArg (u⁻¹ • ·) hscaled
      simp only [smul_add, smul_smul, mul_comm u⁻¹] at h
      exact h
    exact Set.notMem_empty (a + ((1 + t) * u⁻¹) • (b - a))
      (hab_cd ▸ ⟨⟨(1 + t) * u⁻¹, rfl⟩, ⟨t * u⁻¹, hq_eq⟩⟩)

end Ex689

end Liner.Exercises
