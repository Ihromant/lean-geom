import LeanGeom.Liner.Modularity.Partitions

/-!
# Doyen–Hubaut Theorems (Chapter 5, §5.6, Part 2)

This file formalizes the Doyen–Hubaut classification of parallelism parameters in finite
balanced weakly modular liners:
- **Theorem 5.6.8** (`doyen_hubaut_rank_ge_five`): If `rank X ≥ 5` and `|X|₃ < ℵ₀`, then `X` is
  `0`-parallel or `1`-parallel.
- **Theorem 5.6.10** (`doyen_hubaut_rank_four`): If `rank X = 4` and `|X|₃ < ℵ₀`, then `X` is
  `p`-parallel for `p ∈ {0, 1, |X|₂² - |X|₂ + 1, |X|₂³ + 1}`.
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

private lemma isKParallel_unique_of_three_le_rank (h3rk : 3 ≤ rank (Set.univ : Set X))
    {κ₁ κ₂ : Cardinal.{u}} (h₁ : IsKParallel X κ₁) (h₂ : IsKParallel X κ₂) : κ₁ = κ₂ := by
  obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ h3rk
  obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
  rw [← h₁ P L hP hL hLP x ⟨hxP, hxL⟩, h₂ P L hP hL hLP x ⟨hxP, hxL⟩]

private lemma dvd_of_cardinal_eq_mul_nat {a b : ℕ} (ha : 0 < a) {κ : Cardinal.{u}}
    (h : (b : Cardinal.{u}) = (a : Cardinal.{u}) * κ) : a ∣ b := by
  have hκ_fin : κ < ℵ₀ := by
    have hle : κ ≤ (a : Cardinal.{u}) * κ := by
      calc κ = 1 * κ := (one_mul _).symm
        _ ≤ (a : Cardinal.{u}) * κ := mul_le_mul' (by exact_mod_cast ha) le_rfl
    exact lt_of_le_of_lt (hle.trans_eq h.symm) (Cardinal.lt_aleph0.mpr ⟨b, by norm_cast⟩)
  obtain ⟨k, rfl⟩ := Cardinal.lt_aleph0.mp hκ_fin
  exact ⟨k, by exact_mod_cast h⟩

/-- **Theorem 5.6.8 (Doyen–Hubaut, 1971)**: Let `X` be a 2- and 3-balanced weakly modular liner of
rank `≥ 5` with finite plane size. Then `X` is `0`-parallel or `1`-parallel. -/
theorem doyen_hubaut_rank_ge_five (hWM : IsWeaklyModular X)
    (hrk5 : 5 ≤ rank (Set.univ : Set X))
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :
    IsKParallel X 0 ∨ IsKParallel X 1 := by
  have ⟨hR, hW⟩ : IsRanked X ∧ IsWeaklyRegular X :=
    ((weaklyModular_char_tfae (X := X)).out 1 3 rfl rfl).mp hWM
  have hrk4 : 4 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk5
  have hrk3 : 3 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk4
  obtain ⟨hm₂_ge2, _, p, hPar, hm₃_eq⟩ :=
    exists_parallel_nat_of_balanced2_balanced3 hrk3 h2 h3
  by_cases hp0 : p = 0
  · exact Or.inl (by simpa [hp0] using hPar)
  by_cases hp1 : p = 1
  · exact Or.inr (by simpa [hp1] using hPar)
  exfalso
  have hNotProj : ¬ IsProjective X := by
    intro hProj
    have h0 : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hProj
    have heq : ((p : ℕ) : Cardinal.{u}) = 0 := isKParallel_unique_of_three_le_rank hrk3 hPar h0
    exact hp0 (by exact_mod_cast heq)
  set l : ℕ := m₂ + p - 1
  set m₄ : ℕ := 1 + (m₂ - 1) * (1 + l + l ^ 2)
  have h4 : IsKBalancedWith X 4 m₄ := fun Y hY_flat hY_rk =>
    mk_rank_four_eq_of_isWeaklyRegular hR hW h2 hPar hY_flat hY_rk
  obtain ⟨κ₁, _, hκ₁⟩ := mk_plane_eq_mul_of_not_isProjective hWM hrk4 hNotProj h2 h3
  obtain ⟨κ₂, _, hκ₂⟩ := mk_rank_four_eq_mul_of_not_isProjective hWM hrk5 hNotProj h2 h3 h4
  have hdvd₂₃ : m₂ ∣ m₃ := dvd_of_cardinal_eq_mul_nat (by omega) hκ₁
  have hm₃_pos : 0 < m₃ := by omega
  have hdvd₃₄ : m₃ ∣ m₄ := dvd_of_cardinal_eq_mul_nat hm₃_pos hκ₂
  have hl_z : (l : ℤ) = (m₂ : ℤ) + (p : ℤ) - 1 := by
    dsimp only [l]; zify [show 1 ≤ m₂ + p by omega]
  have hm₃_z : (m₃ : ℤ) = (m₂ : ℤ) * (1 + (l : ℤ)) - (l : ℤ) := by
    zify [show 1 ≤ m₂ by omega] at hm₃_eq
    rw [hm₃_eq, hl_z]; ring
  have hm₄_z : (m₄ : ℤ) = (m₂ : ℤ) * (1 + (l : ℤ) + (l : ℤ) ^ 2) - (l : ℤ) * (1 + (l : ℤ)) := by
    dsimp only [m₄]; zify [show 1 ≤ m₂ by omega]; ring
  have hdvd_l : m₂ ∣ l := by
    have hdvd_z : (m₂ : ℤ) ∣ (l : ℤ) := by
      have h1 : (m₂ : ℤ) ∣ (m₃ : ℤ) := Int.ofNat_dvd.mpr hdvd₂₃
      have h2' : (m₂ : ℤ) ∣ (m₂ : ℤ) * (1 + (l : ℤ)) := dvd_mul_right _ _
      have h3' := dvd_sub h2' h1
      rwa [hm₃_z, sub_sub_cancel] at h3'
    exact Int.ofNat_dvd.mp hdvd_z
  obtain ⟨a, ha⟩ := hdvd_l
  have ha_ge2 : 2 ≤ a := by
    have hl_gt : m₂ < l := by omega
    by_contra hlt
    have ha_le : a ≤ 1 := by omega
    nlinarith
  have hm₃_fac : (m₃ : ℤ) = (m₂ : ℤ) * (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) := by
    rw [hm₃_z, ha]; push_cast; ring
  have hm₄_fac : (m₄ : ℤ) =
      (m₂ : ℤ) * ((1 + (a : ℤ) * ((m₂ : ℤ) - 1)) * (1 + (l : ℤ)) - (l : ℤ)) := by
    rw [hm₄_z, ha]; push_cast; ring
  have hdvd_step : (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) ∣ (l : ℤ) := by
    have h1 : (m₃ : ℤ) ∣ (m₄ : ℤ) := Int.ofNat_dvd.mpr hdvd₃₄
    rw [hm₃_fac, hm₄_fac] at h1
    have hm₂_ne0 : (m₂ : ℤ) ≠ 0 := by omega
    have h2' : (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) ∣
        ((1 + (a : ℤ) * ((m₂ : ℤ) - 1)) * (1 + (l : ℤ)) - (l : ℤ)) :=
      (mul_dvd_mul_iff_left hm₂_ne0).mp h1
    have h3' := dvd_sub (dvd_mul_right (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) (1 + (l : ℤ))) h2'
    rwa [sub_sub_cancel] at h3'
  obtain ⟨b, hb⟩ := hdvd_step
  have hq_pos : (0 : ℤ) < 1 + (a : ℤ) * ((m₂ : ℤ) - 1) := by nlinarith
  have hb_pos : (0 : ℤ) < b := by
    have hl_pos : (0 : ℤ) < (l : ℤ) := by omega
    nlinarith
  have hb_eq : (a : ℤ) * (m₂ : ℤ) = (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) * b := by
    rw [← hb, ha]; push_cast; ring
  by_cases hb1 : b = 1
  · subst hb1; nlinarith
  · have hb_ge2 : 2 ≤ b := by omega
    nlinarith

/-- **Theorem 5.6.10 (Doyen–Hubaut, 1971)**: Let `X` be a 2- and 3-balanced weakly modular liner of
rank `4` with finite plane size. Then `X` is `p`-parallel for some
`p ∈ {0, 1, |X|₂² - |X|₂ + 1, |X|₂³ + 1}`. -/
theorem doyen_hubaut_rank_four (hWM : IsWeaklyModular X)
    (hrk4 : rank (Set.univ : Set X) = 4)
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :
    IsKParallel X 0 ∨ IsKParallel X 1 ∨
      IsKParallel X ((m₂ ^ 2 - m₂ + 1 : ℕ) : Cardinal.{u}) ∨
      IsKParallel X ((m₂ ^ 3 + 1 : ℕ) : Cardinal.{u}) := by
  classical
  have ⟨hR, hW⟩ : IsRanked X ∧ IsWeaklyRegular X :=
    ((weaklyModular_char_tfae (X := X)).out 1 3 rfl rfl).mp hWM
  have hrk3 : 3 ≤ rank (Set.univ : Set X) := by rw [hrk4]; norm_num
  obtain ⟨hm₂_ge2, hm₂_lt_m₃, p, hPar, hm₃_eq⟩ :=
    exists_parallel_nat_of_balanced2_balanced3 hrk3 h2 h3
  by_cases hp0 : p = 0
  · exact Or.inl (by simpa [hp0] using hPar)
  have hNotProj : ¬ IsProjective X := by
    intro hProj
    have h0 : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hProj
    have heq : ((p : ℕ) : Cardinal.{u}) = 0 := isKParallel_unique_of_three_le_rank hrk3 hPar h0
    exact hp0 (by exact_mod_cast heq)
  set l : ℕ := m₂ + p - 1
  set m₄ : ℕ := 1 + (m₂ - 1) * (1 + l + l ^ 2)
  have huniv_card : #(Set.univ : Set X) = (m₄ : Cardinal.{u}) :=
    mk_rank_four_eq_of_isWeaklyRegular hR hW h2 hPar isFlat_univ hrk4
  obtain ⟨κ₁, _, hκ₁⟩ := mk_plane_eq_mul_of_not_isProjective hWM (by rw [hrk4]) hNotProj h2 h3
  have hdvd₂₃ : m₂ ∣ m₃ := dvd_of_cardinal_eq_mul_nat (by omega) hκ₁
  have hl_z : (l : ℤ) = (m₂ : ℤ) + (p : ℤ) - 1 := by
    dsimp only [l]; zify [show 1 ≤ m₂ + p by omega]
  have hm₃_z : (m₃ : ℤ) = (m₂ : ℤ) * (1 + (l : ℤ)) - (l : ℤ) := by
    zify [show 1 ≤ m₂ by omega] at hm₃_eq
    rw [hm₃_eq, hl_z]; ring
  have hm₄_z : (m₄ : ℤ) = (m₂ : ℤ) * (1 + (l : ℤ) + (l : ℤ) ^ 2) - (l : ℤ) * (1 + (l : ℤ)) := by
    dsimp only [m₄]; zify [show 1 ≤ m₂ by omega]; ring
  have hdvd_l : m₂ ∣ l := by
    have hdvd_z : (m₂ : ℤ) ∣ (l : ℤ) := by
      have h1 : (m₂ : ℤ) ∣ (m₃ : ℤ) := Int.ofNat_dvd.mpr hdvd₂₃
      have h3' := dvd_sub (dvd_mul_right (m₂ : ℤ) (1 + (l : ℤ))) h1
      rwa [hm₃_z, sub_sub_cancel] at h3'
    exact Int.ofNat_dvd.mp hdvd_z
  obtain ⟨a, ha⟩ := hdvd_l
  have ha_pos : 1 ≤ a := by
    have hl_pos : 0 < l := by omega
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    rw [this, mul_zero] at ha; omega
  -- Double-count point-plane incidences to show `m₃ ∣ m₄ * (1 + l + l ^ 2)`:
  let Pl : Set (Set X) := {P | IsPlane P}
  have hplanes_through : ∀ y : X,
      #({P : Set X | IsPlane P ∧ y ∈ P} : Set (Set X)) =
        ((1 + l + l ^ 2 : ℕ) : Cardinal.{u}) := by
    intro y
    have hset : ({P : Set X | IsPlane P ∧ y ∈ P} : Set (Set X)) =
        {Q : Set X | IsPlane Q ∧ Q ⊆ Set.univ ∧ y ∈ Q} := by
      ext Q; simp
    rw [hset]
    exact mk_planes_in_rank_four_through hR hW h2 h3 hPar hm₃_eq isFlat_univ hrk4 (Set.mem_univ y)
  have hdvd_tot : m₃ ∣ m₄ * (1 + l + l ^ 2) := by
    let Inc : Set (X × Set X) := {yP | IsPlane yP.2 ∧ yP.1 ∈ yP.2}
    have hInc₁ : #Inc = ((m₄ * (1 + l + l ^ 2) : ℕ) : Cardinal.{u}) := by
      have heq : Inc ≃ Σ y : X, {P : Set X | IsPlane P ∧ y ∈ P} :=
        { toFun := fun ⟨⟨y, P⟩, hP, hyP⟩ => ⟨y, ⟨P, hP, hyP⟩⟩
          invFun := fun ⟨y, ⟨P, hP, hyP⟩⟩ => ⟨⟨y, P⟩, hP, hyP⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Cardinal.mk_congr heq, Cardinal.mk_sigma]
      simp only [hplanes_through, Cardinal.sum_const, Cardinal.lift_id]
      have hX : #X = (m₄ : Cardinal.{u}) := by rw [← Cardinal.mk_univ, huniv_card]
      rw [hX]; norm_cast
    have hInc₂ : #Inc = (m₃ : Cardinal.{u}) * #Pl := by
      have heq : Inc ≃ Σ P : Pl, (P.1 : Set X) :=
        { toFun := fun ⟨⟨y, P⟩, hP, hyP⟩ => ⟨⟨P, hP⟩, ⟨y, hyP⟩⟩
          invFun := fun ⟨⟨P, hP⟩, ⟨y, hyP⟩⟩ => ⟨⟨y, P⟩, hP, hyP⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Cardinal.mk_congr heq, Cardinal.mk_sigma]
      have hconst : ∀ P : Pl, #(P.1 : Set X) = (m₃ : Cardinal.{u}) := fun P => h3 P.1 P.2.1 P.2.2
      simp only [hconst, Cardinal.sum_const, Cardinal.lift_id]
      exact mul_comm #Pl _
    exact dvd_of_cardinal_eq_mul_nat (by omega) (hInc₁.symm.trans hInc₂)
  -- Pure integer divisibility reduction to `(a, b) ∈ {(1, m₂), (m₂, 1), (m₂² + 1, 0)}`:
  have hm₃_fac : (m₃ : ℤ) = (m₂ : ℤ) * (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) := by
    rw [hm₃_z, ha]; push_cast; ring
  have hdvd_key : (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) ∣
      (((m₂ : ℤ) - 1) * ((m₂ : ℤ) ^ 2 + 1) + 1) := by
    have h1 : (m₃ : ℤ) ∣ (m₄ : ℤ) * (1 + (l : ℤ) + (l : ℤ) ^ 2) := by
      exact_mod_cast hdvd_tot
    have h2' : (m₃ : ℤ) ∣ ((m₄ : ℤ) - (m₃ : ℤ)) * (1 + (l : ℤ) + (l : ℤ) ^ 2) := by
      rw [sub_mul]
      exact dvd_sub h1 (dvd_mul_right _ _)
    have h3' : (m₃ : ℤ) ∣
        ((m₂ : ℤ) - 1) ^ 3 * (((m₄ : ℤ) - (m₃ : ℤ)) * (1 + (l : ℤ) + (l : ℤ) ^ 2)) :=
      dvd_mul_of_dvd_right h2' _
    have h4' : ((m₂ : ℤ) - 1) ^ 3 * (((m₄ : ℤ) - (m₃ : ℤ)) * (1 + (l : ℤ) + (l : ℤ) ^ 2)) =
        ((m₃ : ℤ) - (m₂ : ℤ)) ^ 2 *
          (((m₂ : ℤ) - 1) ^ 2 + ((m₃ : ℤ) - (m₂ : ℤ)) * ((m₂ : ℤ) - 1) +
            ((m₃ : ℤ) - (m₂ : ℤ)) ^ 2) := by
      rw [hm₃_z, hm₄_z]; ring
    rw [h4'] at h3'
    have h5' : (m₃ : ℤ) ∣ (m₂ : ℤ) ^ 2 * ((m₂ : ℤ) ^ 2 - (m₂ : ℤ) + 1) := by
      have hmod : (m₃ : ℤ) ∣
          (((m₃ : ℤ) - (m₂ : ℤ)) ^ 2 *
            (((m₂ : ℤ) - 1) ^ 2 + ((m₃ : ℤ) - (m₂ : ℤ)) * ((m₂ : ℤ) - 1) +
              ((m₃ : ℤ) - (m₂ : ℤ)) ^ 2) -
            (m₂ : ℤ) ^ 2 * ((m₂ : ℤ) ^ 2 - (m₂ : ℤ) + 1)) := by
        refine ⟨(m₃ : ℤ) ^ 3 - 3 * (m₃ : ℤ) ^ 2 * (m₂ : ℤ) - (m₃ : ℤ) ^ 2 +
            4 * (m₃ : ℤ) * (m₂ : ℤ) ^ 2 + (m₃ : ℤ) * (m₂ : ℤ) + (m₃ : ℤ) -
            3 * (m₂ : ℤ) ^ 3 + (m₂ : ℤ) ^ 2 - 2 * (m₂ : ℤ), ?_⟩
        ring
      have hsub := dvd_sub h3' hmod
      rwa [sub_sub_cancel] at hsub
    rw [hm₃_fac] at h5'
    have hm₂_ne0 : (m₂ : ℤ) ≠ 0 := by omega
    have h6' : (1 + (a : ℤ) * ((m₂ : ℤ) - 1)) ∣ (m₂ : ℤ) * ((m₂ : ℤ) ^ 2 - (m₂ : ℤ) + 1) := by
      refine (mul_dvd_mul_iff_left hm₂_ne0).mp ?_
      convert h5' using 1; ring
    convert h6' using 1; ring
  obtain ⟨q, hq⟩ := hdvd_key
  have hq_pos : 0 < q := by
    have h1 : (0 : ℤ) < 1 + (a : ℤ) * ((m₂ : ℤ) - 1) := by nlinarith
    have h2' : (0 : ℤ) < ((m₂ : ℤ) - 1) * ((m₂ : ℤ) ^ 2 + 1) + 1 := by nlinarith
    nlinarith
  have hq_mod : ((m₂ : ℤ) - 1) ∣ (q - 1) := by
    refine ⟨((m₂ : ℤ) ^ 2 + 1) - (a : ℤ) * q, ?_⟩
    linarith
  obtain ⟨b, hb⟩ := hq_mod
  have hb_nonneg : 0 ≤ b := by
    have : 0 ≤ q - 1 := by omega
    have : (0 : ℤ) < (m₂ : ℤ) - 1 := by omega
    nlinarith
  have hq_eq : q = b * ((m₂ : ℤ) - 1) + 1 := by linarith
  have hab_eq : (a : ℤ) + b + (a : ℤ) * b * ((m₂ : ℤ) - 1) =
      2 + ((m₂ : ℤ) + 1) * ((m₂ : ℤ) - 1) := by
    have hm₂_sub_ne : ((m₂ : ℤ) - 1) ≠ 0 := by omega
    apply mul_right_cancel₀ hm₂_sub_ne
    rw [hq_eq] at hq
    linarith
  have hc_dvd : ((m₂ : ℤ) - 1) ∣ ((a : ℤ) + b - 2) := by
    refine ⟨((m₂ : ℤ) + 1) - (a : ℤ) * b, ?_⟩
    linarith
  obtain ⟨c, hc⟩ := hc_dvd
  have hc_eq : (a : ℤ) + b = 2 + ((m₂ : ℤ) - 1) * c := by linarith
  have hcab : c + (a : ℤ) * b = (m₂ : ℤ) + 1 := by
    have hm₂_sub_ne : ((m₂ : ℤ) - 1) ≠ 0 := by omega
    apply mul_right_cancel₀ hm₂_sub_ne
    linarith
  by_cases hb0 : b = 0
  · have hc_val : c = (m₂ : ℤ) + 1 := by rw [hb0, mul_zero, add_zero] at hcab; exact hcab
    have ha_val : (a : ℤ) = (m₂ : ℤ) ^ 2 + 1 := by nlinarith
    have hp_val : p = m₂ ^ 3 + 1 := by
      have hp_z : (p : ℤ) = (m₂ : ℤ) ^ 3 + 1 := by
        have hl_val : (l : ℤ) = (m₂ : ℤ) * (a : ℤ) := by exact_mod_cast ha
        rw [ha_val] at hl_val
        linarith
      exact_mod_cast hp_z
    exact Or.inr (Or.inr (Or.inr (by simpa [hp_val] using hPar)))
  · have hb_pos : 1 ≤ b := by omega
    have hab_ge : 1 + ((m₂ : ℤ) - 1) * c ≤ (a : ℤ) * b := by
      have hnn : 0 ≤ ((a : ℤ) - 1) * (b - 1) := mul_nonneg (by omega) (by omega)
      linarith only [hnn, hc_eq]
    have hm₂_z2 : (2 : ℤ) ≤ (m₂ : ℤ) := by exact_mod_cast hm₂_ge2
    have hc_le1 : c ≤ 1 := by nlinarith only [hab_ge, hcab, hm₂_z2]
    have hc_ge1 : 1 ≤ c := by
      by_contra hlt
      have hc_le0 : c ≤ 0 := by omega
      have hab_le2 : (a : ℤ) + b ≤ 2 := by nlinarith only [hc_eq, hc_le0, hm₂_z2]
      have ha1 : (a : ℤ) = 1 := by omega
      have hb1 : b = 1 := by omega
      rw [ha1, hb1] at hcab
      omega
    have hc1 : c = 1 := by omega
    have hquad : ((a : ℤ) - 1) * ((a : ℤ) - (m₂ : ℤ)) = 0 := by
      rw [hc1] at hc_eq hcab
      nlinarith only [hc_eq, hcab]
    rcases mul_eq_zero.mp hquad with ha1 | ham₂
    · have hp_val : p = 1 := by
        have hl_val : (l : ℤ) = (m₂ : ℤ) * (a : ℤ) := by exact_mod_cast ha
        have : (p : ℤ) = 1 := by nlinarith only [hl_val, hl_z, ha1]
        exact_mod_cast this
      exact Or.inr (Or.inl (by simpa [hp_val] using hPar))
    · have hp_val : p = m₂ ^ 2 - m₂ + 1 := by
        have hl_val : (l : ℤ) = (m₂ : ℤ) * (a : ℤ) := by exact_mod_cast ha
        have hp_z : (p : ℤ) = (m₂ : ℤ) ^ 2 - (m₂ : ℤ) + 1 := by
          nlinarith only [hl_val, hl_z, ham₂]
        have hle : m₂ ≤ m₂ ^ 2 := by nlinarith only [hm₂_ge2]
        zify [hle]
        exact hp_z
      exact Or.inr (Or.inr (Or.inl (by simpa [hp_val] using hPar)))

end Liner
