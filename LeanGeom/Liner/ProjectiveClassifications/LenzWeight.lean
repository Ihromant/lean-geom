import Mathlib.Data.Rat.Cast.Order
import LeanGeom.Liner.ProjectiveClassifications.Gleason

/-!
# Lenz Weight, Lenz–Barlotti Weight, and Lenz Norm (Chapter 34, §34.10, Part 3)

Formalizes the Lenz weight and Lenz–Barlotti weight (Definition 34.10.15), their values on finite
Pappian projective planes (Proposition 34.10.17), the zero-weight characterization
(Exercise 34.10.18), the Lenz norm and Lenz–Barlotti norm (Definition 34.10.20), the norm-1
characterization of Pappian planes (Exercise 34.10.22), Lemma 34.10.24, the Lenz-type bounds on
the Lenz norm (Proposition 34.10.23), and the upper bound `L_σ(P) < 1 / p` for finite
non-Desarguesian projective planes (Corollary 34.10.25).
-/

namespace Liner

open scoped Cardinal

universe u

section WeightDefs

variable {P : Type u} [Liner P] [Fintype P] [Fintype (DualPlane P)]

open Classical in
/-- Definition 34.10.15 (1): The Lenz weight `L_Σ(P) = ∑_{p ∈ L} (|Aut_{p, L}(P)| - 1)`. -/
noncomputable def lenzWeight (P : Type u) [Liner P] [Fintype P] [Fintype (DualPlane P)] : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
    (Nat.card (autCentralAxial P x.1 x.2.1) - 1)

/-- Definition 34.10.15 (2): The Lenz–Barlotti weight
`LB_Σ(P) = ∑_{(p, L)} (|Aut_{p, L}(P)| - 1)`. -/
noncomputable def lenzBarlottiWeight (P : Type u) [Liner P] [Fintype P]
    [Fintype (DualPlane P)] : ℕ :=
  ∑ x : P × DualPlane P, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)

/-- Definition 34.10.20 (1): The Lenz norm `L_σ(P) = L_Σ(P) / ((n + 1)(n^3 - 1))`. -/
noncomputable def lenzNorm (P : Type u) [Liner P] [Fintype P] [Fintype (DualPlane P)]
    (n : ℕ) : ℚ :=
  (lenzWeight P : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1))

/-- Definition 34.10.20 (2): The Lenz–Barlotti norm
`LB_σ(P) = LB_Σ(P) / ((n^2 + n + 1)(n^3 - n^2 - 1))`. -/
noncomputable def lenzBarlottiNorm (P : Type u) [Liner P] [Fintype P] [Fintype (DualPlane P)]
    (n : ℕ) : ℚ :=
  (lenzBarlottiWeight P : ℚ) /
    (((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) ^ 3 - (n : ℚ) ^ 2 - 1))

omit [Fintype P] [Fintype (DualPlane P)] in
lemma one_le_natCard_autCentralAxial [Finite P] (p : P) (L : Set P) :
    1 ≤ Nat.card (autCentralAxial P p L) := by
  classical
  have := Fintype.ofFinite P
  have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
    (fun A B h => LinerEquiv.ext (congrFun h))
  have : Fintype (autCentralAxial P p L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_pos_iff.mpr ⟨1⟩

/-- Exercise 34.10.18 (1): `L_Σ(P) = 0` iff `|Aut_{p, L}(P)| = 1` for all `p ∈ L`. -/
theorem lenzWeight_eq_zero_iff :
    lenzWeight P = 0 ↔
      ∀ (p : P) (L : DualPlane P), p ∈ L.1 → Nat.card (autCentralAxial P p L.1) = 1 := by
  classical
  unfold lenzWeight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h p L hpL
    have h1 := h (p, L) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpL⟩)
    dsimp only at h1
    have hge := one_le_natCard_autCentralAxial p L.1
    omega
  · intro h ⟨p, L⟩ hx
    have hpL : p ∈ L.1 := (Finset.mem_filter.mp hx).2
    simp [h p L hpL]

/-- Exercise 34.10.18 (2): `LB_Σ(P) = 0` iff `|Aut_{p, L}(P)| = 1` for all `(p, L)`. -/
theorem lenzBarlottiWeight_eq_zero_iff :
    lenzBarlottiWeight P = 0 ↔
      ∀ (p : P) (L : DualPlane P), Nat.card (autCentralAxial P p L.1) = 1 := by
  unfold lenzBarlottiWeight
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h p L
    have h1 := h (p, L) (Finset.mem_univ _)
    dsimp only at h1
    have hge := one_le_natCard_autCentralAxial p L.1
    omega
  · intro h ⟨p, L⟩ _
    simp [h p L]

/-- Duality preserves `lenzWeight`. -/
lemma lenzWeight_dual (hPP : IsProjectivePlane P)
    [Fintype (letI := dualLiner hPP; DualPlane (DualPlane P))] :
    letI := dualLiner hPP
    lenzWeight (DualPlane P) = lenzWeight P := by
  classical
  let := dualLiner hPP
  let := dualLiner (dualLiner_isProjectivePlane hPP)
  unfold lenzWeight
  let e := doubleDualEquiv hPP
  let g : P × DualPlane P ≃ DualPlane P × DualPlane (DualPlane P) :=
    { toFun := fun x => (x.2, e x.1)
      invFun := fun y => (e.symm y.2, y.1)
      left_inv := fun ⟨p, L⟩ => Prod.ext (e.symm_apply_apply p) rfl
      right_inv := fun ⟨L, S⟩ => Prod.ext rfl (e.apply_symm_apply S) }
  symm
  refine Finset.sum_bij (fun x _ => g x) ?_ ?_ ?_ ?_
  · intro ⟨p, L⟩ hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x _ y _ hxy; exact g.injective hxy
  · intro ⟨L, S⟩ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨(e.symm S, L), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hS : S = ⟨dualPencil (e.symm S), dualLiner_isLine_dualPencil hPP (e.symm S)⟩ :=
        (e.apply_symm_apply S).symm
      rw [hS] at hy; exact hy
    · exact Prod.ext rfl (e.apply_symm_apply S)
  · intro ⟨p, L⟩ _
    change Nat.card (autCentralAxial P p L.1) - 1 =
      Nat.card (autCentralAxial (DualPlane P) L (dualPencil p)) - 1
    rw [natCard_autCentralAxial_dual hPP p L]

lemma lenzNorm_dual (hPP : IsProjectivePlane P)
    [Fintype (letI := dualLiner hPP; DualPlane (DualPlane P))] (n : ℕ) :
    letI := dualLiner hPP
    lenzNorm (DualPlane P) n = lenzNorm P n := by
  let := dualLiner hPP
  unfold lenzNorm
  rw [lenzWeight_dual hPP]

/-- Proposition 34.10.17: Every Pappian projective plane `P` of finite order `n` has
`L_Σ(P) = (n + 1)(n^3 - 1)` and `LB_Σ(P) = (n^2 + n + 1)(n^3 - n^2 - 1)`. -/
theorem lenzWeight_and_lenzBarlottiWeight_of_isPappian (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hPap : IsPappian P) :
    lenzWeight P = (n + 1) * (n ^ 3 - 1) ∧
    lenzBarlottiWeight P = (n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 - 1) := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have htr_all : ∀ (p : P) (L : DualPlane P), IsPointLineTransitive P p L.1 := by
    by_cases h4 : IsLong P 4
    · have hDes : IsDesarguesian P := by
        obtain ⟨p₀⟩ := hPP.nonempty
        obtain ⟨H, hH_line, -⟩ := hPP.exists_line_not_mem p₀
        have hH_hyp : IsHyperplane H Set.univ := (hPP.isHyperplane_iff_isLine H).mpr hH_line
        have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective hH_hyp
        have hPapH : IsPappian (Set.univ \ H : Set P) :=
          isPappian_sdiff_of_isProjective hPP.isProjective hPap (isFlat_of_isLine hH_line)
        have hDesH : IsDesarguesian (Set.univ \ H : Set P) :=
          isDesarguesian_of_isAffine_hasAffinePappus hAffReg.1 (hasAffinePappus_of_isPappian hPapH)
        have : Nonempty P := ⟨p₀⟩
        exact ((isDesarguesian_projective_threeLong_tfae hPP.isProjective hPP.isLong_three).out 4
          1).mp (Exists.intro H (And.intro hH_hyp hDesH))
      have hfull := lenzBarlottiFigure_eq_univ_of_isDesarguesian hPP h4 hDes
      exact fun p L => show (p, L) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ (p, L)
    · exact fun p L => isPointLineTransitive_of_not_isLong_four hPP h4 L.2
  have hcard_all : ∀ (p : P) (L : DualPlane P),
      Nat.card (autCentralAxial P p L.1) = if p ∈ L.1 then n else n - 1 := fun p L =>
    (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd L.2).mp (htr_all p L)
  have hLW : lenzWeight P = (n + 1) * (n ^ 3 - 1) := by
    unfold lenzWeight
    calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        = ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1), (n - 1) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hcard_all x.1 x.2, ite_eq_left (Finset.mem_filter.mp hx).2]
      _ = (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1)).card * (n - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (n ^ 2 + n + 1) * (n + 1) * (n - 1) := by rw [card_incident_pairs_of_order hPP hOrd]
      _ = (n + 1) * (n ^ 3 - 1) := by
          zify [show 1 ≤ n by omega, Nat.one_le_pow 3 n (by omega)]; ring
  refine ⟨hLW, ?_⟩
  unfold lenzBarlottiWeight
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : P × DualPlane P => x.1 ∈ x.2.1)]
  change lenzWeight P + ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
      (Nat.card (autCentralAxial P x.1 x.2.1) - 1) =
    (n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 - 1)
  have hnoninc : ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
      (Nat.card (autCentralAxial P x.1 x.2.1) - 1) = (n ^ 2 + n + 1) * n ^ 2 * (n - 2) := by
    calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        = ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1), (n - 2) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hcard_all x.1 x.2, ite_eq_right (Finset.mem_filter.mp hx).2]
          omega
      _ = (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1)).card * (n - 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (n ^ 2 + n + 1) * n ^ 2 * (n - 2) := by rw [card_nonincident_pairs_of_order hPP hOrd]
  rw [hLW, hnoninc, Nat.sub_sub]
  have hcub : n ^ 3 = n * n ^ 2 := by ring
  zify [Nat.one_le_pow 3 n (by omega), show 2 ≤ n by omega,
    show n ^ 2 + 1 ≤ n ^ 3 by nlinarith]
  ring

/-- Exercise 34.10.22: A finite projective plane `P` of order `n` is Pappian iff `L_σ(P) = 1`
iff `LB_σ(P) = 1`. -/
theorem isPappian_iff_lenzNorm_eq_one_and_lenzBarlottiNorm_eq_one (hPP : IsProjectivePlane P)
    {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    (IsPappian P ↔ lenzNorm P n = 1) ∧ (IsPappian P ↔ lenzBarlottiNorm P n = 1) := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
  have hden1 : (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ≠ 0 :=
    ne_of_gt (mul_pos (by linarith) (by nlinarith))
  have hden2 : (((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) ^ 3 - (n : ℚ) ^ 2 - 1)) ≠ 0 :=
    ne_of_gt (mul_pos (by nlinarith) (by nlinarith))
  have hmax_inc : ∀ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
      Nat.card (autCentralAxial P x.1 x.2.1) - 1 ≤ n - 1 := by
    intro x hx
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := x.1) x.2.2
    rw [ite_eq_left (Finset.mem_filter.mp hx).2] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmax_noninc : ∀ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
      Nat.card (autCentralAxial P x.1 x.2.1) - 1 ≤ n - 2 := by
    intro x hx
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := x.1) x.2.2
    rw [ite_eq_right (Finset.mem_filter.mp hx).2] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hLW_le : lenzWeight P ≤ (n + 1) * (n ^ 3 - 1) := by
    unfold lenzWeight
    calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1), (n - 1) :=
          Finset.sum_le_sum hmax_inc
      _ = (n ^ 2 + n + 1) * (n + 1) * (n - 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_incident_pairs_of_order hPP hOrd]
      _ = (n + 1) * (n ^ 3 - 1) := by
          zify [show 1 ≤ n by omega, Nat.one_le_pow 3 n (by omega)]; ring
  have hPap_of_LW : lenzWeight P = (n + 1) * (n ^ 3 - 1) → IsPappian P := by
    intro hEq
    by_cases hn3 : 3 ≤ n
    · have hsum_eq : ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
          (Nat.card (autCentralAxial P x.1 x.2.1) - 1) =
          ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1), (n - 1) := by
        rw [Finset.sum_const, smul_eq_mul, card_incident_pairs_of_order hPP hOrd]
        change lenzWeight P = _
        rw [hEq]
        zify [show 1 ≤ n by omega, Nat.one_le_pow 3 n (by omega)]; ring
      have hall_eq : ∀ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
          Nat.card (autCentralAxial P x.1 x.2.1) - 1 = n - 1 :=
        (Finset.sum_eq_sum_iff_of_le hmax_inc).mp hsum_eq
      apply ((gleason_centralMatrix_tfae hPP hn3 hOrd).out 9 1).mp
      intro L x hxL
      have h1 := hall_eq (x, L) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)
      dsimp only at h1
      omega
    · have hnot4 : ¬ IsLong P 4 := by
        intro h4
        obtain ⟨p₀⟩ := hPP.nonempty
        obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
        have h4L := h4 L₀ hL₀
        rw [hOrd.mk_line hL₀] at h4L
        have : 4 ≤ n + 1 := by exact_mod_cast h4L
        omega
      exact isPappian_of_finite_isDesarguesian_isProaffine_isRegular
        (isDesarguesian_of_not_isLong_four hPP hnot4)
        (isProaffine_of_isProjective hPP.isProjective)
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPP.isProjective))
  have h1le3 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
  have hcub : n ^ 3 = n * n ^ 2 := by ring
  have h2le3 : n ^ 2 + 1 ≤ n ^ 3 := by nlinarith
  constructor
  · constructor
    · intro hPap
      unfold lenzNorm
      rw [(lenzWeight_and_lenzBarlottiWeight_of_isPappian hPP hOrd hPap).1,
        div_eq_one_iff_eq hden1]
      push_cast [Nat.cast_sub h1le3]; ring
    · intro h1
      unfold lenzNorm at h1
      rw [div_eq_one_iff_eq hden1] at h1
      have hEq : lenzWeight P = (n + 1) * (n ^ 3 - 1) := by
        have hQ : (lenzWeight P : ℚ) = (((n + 1) * (n ^ 3 - 1) : ℕ) : ℚ) := by
          rw [h1]; push_cast [Nat.cast_sub h1le3]; ring
        exact_mod_cast hQ
      exact hPap_of_LW hEq
  · constructor
    · intro hPap
      unfold lenzBarlottiNorm
      rw [(lenzWeight_and_lenzBarlottiWeight_of_isPappian hPP hOrd hPap).2,
        div_eq_one_iff_eq hden2, Nat.sub_sub]
      push_cast [Nat.cast_sub h2le3]; ring
    · intro h1
      unfold lenzBarlottiNorm at h1
      rw [div_eq_one_iff_eq hden2] at h1
      have hEq : lenzBarlottiWeight P = (n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 - 1) := by
        have hQ : (lenzBarlottiWeight P : ℚ) =
            (((n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 - 1) : ℕ) : ℚ) := by
          rw [h1, Nat.sub_sub]; push_cast [Nat.cast_sub h2le3]; ring
        exact_mod_cast hQ
      have hnoninc_le : ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
          (Nat.card (autCentralAxial P x.1 x.2.1) - 1) ≤ (n ^ 2 + n + 1) * n ^ 2 * (n - 2) := by
        calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
                (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
            ≤ ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1), (n - 2) :=
              Finset.sum_le_sum hmax_noninc
          _ = (n ^ 2 + n + 1) * n ^ 2 * (n - 2) := by
              rw [Finset.sum_const, smul_eq_mul, card_nonincident_pairs_of_order hPP hOrd]
      have hsplit : lenzBarlottiWeight P = lenzWeight P +
          ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1) := by
        unfold lenzBarlottiWeight lenzWeight
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : P × DualPlane P => x.1 ∈ x.2.1) _).symm
      have hsum_id : (n + 1) * (n ^ 3 - 1) + (n ^ 2 + n + 1) * n ^ 2 * (n - 2) =
          (n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 - 1) := by
        rw [Nat.sub_sub]
        zify [h1le3, hn2, h2le3]
        ring
      have hLW_eq : lenzWeight P = (n + 1) * (n ^ 3 - 1) := by omega
      exact hPap_of_LW hLW_eq

end WeightDefs

section LenzNormBounds

variable {P : Type u} [Liner P] [Fintype P] [Fintype (DualPlane P)]

/-- Helper: if `k ∣ n` and `k < n` (with `2 ≤ n`), then `k ≤ n / n.minFac`. -/
private lemma le_div_minFac_of_dvd_of_lt {k n : ℕ} (hn : 2 ≤ n) (hdvd : k ∣ n) (hlt : k < n) :
    k ≤ n / n.minFac := by
  obtain ⟨m, hm⟩ := hdvd
  have hm2 : 2 ≤ m := by
    by_contra h; push Not at h; interval_cases m <;> omega
  have hp_le : n.minFac ≤ m :=
    Nat.minFac_le_of_dvd hm2 ⟨k, by rw [hm, mul_comm]⟩
  have hk_mul : k * n.minFac ≤ n :=
    (Nat.mul_le_mul_left k hp_le).trans hm.ge
  exact (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mpr hk_mul

omit [Fintype P] [Fintype (DualPlane P)] in
private lemma exists_ne_one_of_one_lt_natCard {p : P} {L : Set P}
    (hgt : 1 < Nat.card (autCentralAxial P p L)) :
    ∃ Φ ∈ autCentralAxial P p L, Φ ≠ 1 := by
  by_contra hall; push Not at hall
  have : Unique (autCentralAxial P p L) := ⟨⟨1⟩, fun a => Subtype.ext (hall a.1 a.2)⟩
  have h1 : Nat.card (autCentralAxial P p L) = 1 := Nat.card_unique
  omega

omit [Fintype (DualPlane P)] in
private lemma card_line_eq_order_add_one {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {L : Set P} (hL : IsLine L) :
    letI := Classical.decPred (fun p : P => p ∈ L)
    (Finset.univ.filter (fun p : P => p ∈ L)).card = n + 1 := by
  classical
  have h1 := hOrd.mk_line hL
  have h2 : #L = ((Finset.univ.filter (fun p : P => p ∈ L)).card : Cardinal.{u}) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr
      (Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]))
  rw [h2] at h1; exact_mod_cast h1

omit [Fintype P] in
private lemma card_pencil_eq_order_add_one (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (q : P) :
    letI := Classical.decPred (fun L : DualPlane P => q ∈ L.1)
    (Finset.univ.filter (fun L : DualPlane P => q ∈ L.1)).card = n + 1 := by
  classical
  obtain ⟨M, hM, hqM⟩ := hPP.exists_line_not_mem q
  let f : {x : P // x ∈ M} → {L : DualPlane P // q ∈ L.1} := fun x =>
    ⟨⟨line q x.1, ⟨q, x.1, fun e => hqM (e ▸ x.2), rfl⟩⟩, refl_left q x.1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext ?_, fun K => ?_⟩
    · have hline : line q x.1 = line q y.1 := congrArg (fun z => z.1.1) hxy
      have hne : line q x.1 ≠ M := fun e => hqM (e ▸ refl_left q x.1)
      exact (hPP.existsUnique_inter ⟨q, x.1, fun e => hqM (e ▸ x.2), rfl⟩ hM hne).unique
        ⟨refl_right q x.1, x.2⟩ ⟨hline ▸ refl_right q y.1, y.2⟩
    · have hne : K.1.1 ≠ M := fun e => hqM (e ▸ K.2)
      obtain ⟨x, ⟨hxK, hxM⟩, -⟩ := hPP.existsUnique_inter K.1.2 hM hne
      exact ⟨⟨x, hxM⟩,
        Subtype.ext (Subtype.ext (K.1.2.line_eq K.2 hxK (fun e => hqM (e ▸ hxM))))⟩
  have hmk : #({L : DualPlane P | q ∈ L.1}) = ((n + 1 : ℕ) : Cardinal.{u}) :=
    (Cardinal.mk_congr (Equiv.ofBijective f hf_bij)).symm.trans (hOrd.mk_line hM)
  have h2 : #({L : DualPlane P | q ∈ L.1}) =
      ((Finset.univ.filter (fun L : DualPlane P => q ∈ L.1)).card : Cardinal.{u}) := by
    rw [← Cardinal.mk_coe_finset]
    exact Cardinal.mk_congr
      (Equiv.subtypeEquivRight (fun L => by simp only [Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq]))
  rw [h2] at hmk; exact_mod_cast hmk

omit [Fintype P] [Fintype (DualPlane P)] in
/-- Lemma 34.10.24: If `|Aut_L(P)| > n(d - 1) > 0` for a line `L` (where `d = n / n.minFac`),
then either `|Aut_{x, L}(P)| = n` for some `x ∈ L`, or `|Aut_{x, L}(P)| > 1` for all `x ∈ L`. -/
lemma exists_card_eq_order_or_forall_gt_one_of_autAxis_gt [Finite P]
    (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {L : Set P} (hL : IsLine L)
    (hpos : 0 < n * (n / n.minFac - 1))
    (hgt : n * (n / n.minFac - 1) < Nat.card (autAxis P hPP hL)) :
    (∃ x ∈ L, Nat.card (autCentralAxial P x L) = n) ∨
      ∀ x ∈ L, 1 < Nat.card (autCentralAxial P x L) := by
  classical
  have := Fintype.ofFinite P
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  by_contra hnot
  push Not at hnot
  obtain ⟨hlt_all, x₀, hx₀L, hx₀_le⟩ := hnot
  have hx₀_eq : Nat.card (autCentralAxial P x₀ L) = 1 :=
    le_antisymm hx₀_le (one_le_natCard_autCentralAxial x₀ L)
  have hle_d : ∀ x ∈ L, Nat.card (autCentralAxial P x L) ≤ n / n.minFac := by
    intro x hxL
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := x) hL
    rw [ite_eq_left hxL] at hdvd
    exact le_div_minFac_of_dvd_of_lt hn2 hdvd (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd)
      (hlt_all x hxL))
  have hLcard := card_line_eq_order_add_one hOrd hL
  have hx₀_in : x₀ ∈ Finset.univ.filter (fun p : P => p ∈ L) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀L⟩
  have hsum_le : Nat.card (autAxis P hPP hL) ≤ 1 + n * (n / n.minFac - 1) := by
    rw [natCard_autAxis_eq_one_add_sum hPP hL]
    have hsplit := Finset.add_sum_erase (Finset.univ.filter (fun p : P => p ∈ L))
      (fun x => Nat.card (autCentralAxial P x L) - 1) hx₀_in
    rw [hx₀_eq, Nat.sub_self, zero_add] at hsplit
    rw [← hsplit]
    have hle : ∑ x ∈ (Finset.univ.filter (fun p : P => p ∈ L)).erase x₀,
        (Nat.card (autCentralAxial P x L) - 1) ≤
        ∑ _x ∈ (Finset.univ.filter (fun p : P => p ∈ L)).erase x₀, (n / n.minFac - 1) :=
      Finset.sum_le_sum (fun x hx => Nat.sub_le_sub_right (hle_d x
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2) 1)
    rw [Finset.sum_const, Finset.card_erase_of_mem hx₀_in, hLcard, Nat.add_sub_cancel,
      smul_eq_mul] at hle
    omega
  have hEq : Nat.card (autAxis P hPP hL) = 1 + n * (n / n.minFac - 1) := by omega
  have hdvd := natCard_autAxis_dvd hPP hOrd hL
  rw [hEq] at hdvd
  have hcop : Nat.Coprime (1 + n * (n / n.minFac - 1)) n := by
    rw [Nat.coprime_comm, add_comm, mul_comm]
    exact (Nat.coprime_mul_right_add_right n 1 (n / n.minFac - 1)).mpr (Nat.coprime_one_right n)
  have hcop2 : Nat.Coprime (1 + n * (n / n.minFac - 1)) (n ^ 2) := hcop.pow_right 2
  have h1 : 1 + n * (n / n.minFac - 1) = 1 :=
    Nat.eq_one_of_dvd_one (hcop2.dvd_of_dvd_mul_left (by simpa using hdvd))
  omega

/-- Proposition 34.10.23, case `(∘)`: If `P` has Lenz type `(∘)`, then `L_σ(P) < 1 / p`
where `p = n.minFac` is the smallest prime divisor of `n`. (Simplified proof: since every
`|Aut_{x, L}(P)| ≤ d = n / p`, we immediately get `L_σ(P) ≤ (d - 1) / (n - 1) < 1 / p`.) -/
theorem lenzNorm_lt_of_lenz_empty (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .empty) :
    lenzNorm P n < 1 / (n.minFac : ℚ) := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hp_pos : (0 : ℚ) < n.minFac := by exact_mod_cast hp.pos
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
  have hden_pos : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1) :=
    mul_pos (by linarith) (by nlinarith)
  let d := n / n.minFac
  have hpd : n.minFac * d = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hle_d : ∀ (p : P) (L : DualPlane P), p ∈ L.1 →
      Nat.card (autCentralAxial P p L.1) ≤ d := by
    intro p L hpL
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
    rw [ite_eq_left hpL] at hdvd
    refine le_div_minFac_of_dvd_of_lt hn2 hdvd
      (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun hEq => ?_))
    have htr := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd (p := p) L.2).mpr
      (by rw [ite_eq_left hpL]; exact hEq)
    have hm : (p, L) ∈ lenzFigure P := ⟨hpL, htr⟩
    rw [hLenz] at hm; exact hm
  have hLW_le : lenzWeight P ≤ (n ^ 2 + n + 1) * (n + 1) * (d - 1) := by
    unfold lenzWeight
    calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        ≤ ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1), (d - 1) :=
          Finset.sum_le_sum (fun x hx => Nat.sub_le_sub_right
            (hle_d x.1 x.2 (Finset.mem_filter.mp hx).2) 1)
      _ = (n ^ 2 + n + 1) * (n + 1) * (d - 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_incident_pairs_of_order hPP hOrd]
  unfold lenzNorm
  rw [div_lt_iff₀ hden_pos, div_mul_eq_mul_div, lt_div_iff₀ hp_pos]
  have hd_pos : 1 ≤ d := by
    by_contra h; push Not at h
    have hd0 : d = 0 := Nat.lt_one_iff.mp h
    rw [hd0, mul_zero] at hpd; omega
  have hLW_leQ : (lenzWeight P : ℚ) ≤
    ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * ((d : ℚ) - 1) := by
    have := (Nat.cast_le (α := ℚ)).mpr hLW_le
    push_cast [hd_pos] at this
    exact this
  have hpdQ : (n.minFac : ℚ) * (d : ℚ) = (n : ℚ) := by exact_mod_cast hpd
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hpQ : (2 : ℚ) ≤ n.minFac := by exact_mod_cast hp.two_le
  have hfac : ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * ((d : ℚ) - 1) * (n.minFac : ℚ) =
      ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * ((n : ℚ) - (n.minFac : ℚ)) := by
    linear_combination ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * hpdQ
  have hpos_f : (0 : ℚ) < ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) := by nlinarith
  calc (lenzWeight P : ℚ) * (n.minFac : ℚ)
      ≤ ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * ((d : ℚ) - 1) * (n.minFac : ℚ) :=
        mul_le_mul_of_nonneg_right hLW_leQ hp_pos.le
    _ = ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * ((n : ℚ) - (n.minFac : ℚ)) := hfac
    _ < ((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) + 1) * ((n : ℚ) - 1) :=
        mul_lt_mul_of_pos_left (by linarith) hpos_f
    _ = 1 * (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) := by ring

/-- Proposition 34.10.23, case `(•)`. -/
theorem lenzNorm_bounds_of_lenz_pointLine (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .pointLine) :
    let d := n / n.minFac
    ((n : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ≤ lenzNorm P n ∧
    lenzNorm P n ≤ (2 * (n : ℚ) * (d : ℚ) - (n : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ∧
    (2 * (n : ℚ) * (d : ℚ) - (n : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) <
      2 / ((n : ℚ) * ((n : ℚ) + 1) * (n.minFac : ℚ)) := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  let d := n / n.minFac
  have hpd : n.minFac * d = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  obtain ⟨q, Λ, hqΛ, hfig⟩ := hLenz
  have hqΛ_card : Nat.card (autCentralAxial P q Λ.1) = n := by
    have hm : (q, Λ) ∈ lenzFigure P := by rw [hfig]; exact rfl
    have := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd Λ.2).mp hm.2
    rwa [ite_eq_left hqΛ] at this
  have hne_le_d : ∀ (x : P) (L : DualPlane P), x ∈ L.1 → (x, L) ≠ (q, Λ) →
      Nat.card (autCentralAxial P x L.1) ≤ d := by
    intro x L hxL hne
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := x) L.2
    rw [ite_eq_left hxL] at hdvd
    refine le_div_minFac_of_dvd_of_lt hn2 hdvd
      (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun hEq => ?_))
    have htr := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd (p := x) L.2).mpr
      (by rw [ite_eq_left hxL]; exact hEq)
    have hm : (x, L) ∈ lenzFigure P := ⟨hxL, htr⟩
    rw [hfig] at hm; exact hne hm
  -- Every incident `(x, L)` with `|Aut_{x, L}| > 1` has `x = q` or `L = Λ`.
  have hsupp : ∀ (x : P) (L : DualPlane P), x ∈ L.1 →
      1 < Nat.card (autCentralAxial P x L.1) → x = q ∨ L = Λ := by
    intro x L hxL hgt
    by_contra hnot; push Not at hnot
    obtain ⟨Φ, hΦ, hΦne⟩ := exists_ne_one_of_one_lt_natCard hgt
    have hfix : fixSet Φ = insert x L.1 := autCentralAxial_fixSet hPP L.2 hΦ hΦne
    have hqΛ_in : (q, Λ) ∈ lenzFigure P := by rw [hfig]; exact rfl
    have himg : (Φ q, ⟨Φ '' Λ.1, (Φ.isLine_image_iff Λ.1).mpr Λ.2⟩) ∈ lenzFigure P :=
      ⟨⟨q, hqΛ, rfl⟩, hqΛ_in.2.map_equiv Φ⟩
    rw [hfig] at himg
    have hΦq : Φ q = q := congrArg Prod.fst himg
    have hΦΛ : Φ '' Λ.1 = Λ.1 := congrArg (fun z => z.2.1) himg
    have hqL : q ∈ L.1 := by
      have hm : q ∈ insert x L.1 := hfix ▸ (show q ∈ fixSet Φ from hΦq)
      exact hm.resolve_left (Ne.symm hnot.1)
    have hxΛ : x ∉ Λ.1 := fun hxΛ => hnot.2 (Subtype.ext
      (L.2.eq_of_mem_two Λ.2 hxL hqL hxΛ hqΛ hnot.1))
    obtain ⟨a, haΛ, haq⟩ := Λ.2.exists_ne q
    have haL : a ∉ L.1 := fun haL => haq ((hPP.existsUnique_inter Λ.2 L.2
      (fun e => hnot.2 (Subtype.ext e.symm))).unique ⟨haΛ, haL⟩ ⟨hqΛ, hqL⟩)
    have hΦa_ne : Φ a ≠ a := fun h => by
      have hm : a ∈ insert x L.1 := hfix ▸ (show a ∈ fixSet Φ from h)
      rcases hm with rfl | h1
      · exact hxΛ haΛ
      · exact haL h1
    have hΦa_Λ : Φ a ∈ Λ.1 := hΦΛ ▸ ⟨a, haΛ, rfl⟩
    have hΦa_ax : Φ a ∈ line a x := by
      have : Φ a ∈ Φ '' line a x := ⟨a, refl_left a x, rfl⟩
      rwa [hΦ.1 a] at this
    have hline : line a x = Λ.1 :=
      (line_eq_of_mem (refl_left a x) hΦa_ax hΦa_ne.symm).symm.trans
        (Λ.2.line_eq haΛ hΦa_Λ hΦa_ne.symm)
    exact hxΛ (hline ▸ refl_right a x)
  -- Lower bound: `n - 1 ≤ lenzWeight P`
  have hLW_ge : n - 1 ≤ lenzWeight P := by
    unfold lenzWeight
    rw [← hqΛ_card]
    exact Finset.single_le_sum
      (f := fun x : P × DualPlane P => Nat.card (autCentralAxial P x.1 x.2.1) - 1)
      (a := (q, Λ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqΛ⟩)
  -- Upper bound: `lenzWeight P ≤ 2 * n * d - n - 1`
  have hLW_le : lenzWeight P ≤ (n - 1) + n * (d - 1) + n * (d - 1) := by
    let S₁ : Finset (P × DualPlane P) :=
      (Finset.univ.filter (fun p : P => p ∈ Λ.1)).erase q |>.image (fun x => (x, Λ))
    let S₂ : Finset (P × DualPlane P) :=
      (Finset.univ.filter (fun L : DualPlane P => q ∈ L.1)).erase Λ |>.image (fun L => (q, L))
    have hLW_sub : lenzWeight P ≤
        (Nat.card (autCentralAxial P q Λ.1) - 1) +
        (∑ x ∈ S₁, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)) +
        (∑ x ∈ S₂, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)) := by
      unfold lenzWeight
      have hfilt : ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
          (Nat.card (autCentralAxial P x.1 x.2.1) - 1) =
          ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P =>
            x.1 ∈ x.2.1 ∧ (x = (q, Λ) ∨ x ∈ S₁ ∨ x ∈ S₂)),
          (Nat.card (autCentralAxial P x.1 x.2.1) - 1) := by
        symm
        apply Finset.sum_subset
        · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
        · intro x hx hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hx hnot
          by_contra hnz
          have hgt : 1 < Nat.card (autCentralAxial P x.1 x.2.1) := by omega
          apply hnot hx
          by_cases heq : x = (q, Λ)
          · exact Or.inl heq
          · rcases hsupp x.1 x.2 hx hgt with hxq | hxΛ
            · right; right
              refine Finset.mem_image.mpr ⟨x.2, Finset.mem_erase.mpr
                ⟨fun e => heq (Prod.ext hxq e),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxq ▸ hx⟩⟩,
                Prod.ext hxq.symm rfl⟩
            · right; left
              refine Finset.mem_image.mpr ⟨x.1, Finset.mem_erase.mpr
                ⟨fun e => heq (Prod.ext e hxΛ),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxΛ ▸ hx⟩⟩,
                Prod.ext rfl hxΛ.symm⟩
      rw [hfilt]
      have hsub : Finset.univ.filter (fun x : P × DualPlane P =>
          x.1 ∈ x.2.1 ∧ (x = (q, Λ) ∨ x ∈ S₁ ∨ x ∈ S₂)) ⊆ insert (q, Λ) (S₁ ∪ S₂) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_insert, Finset.mem_union]; exact hx.2
      have hq_not : (q, Λ) ∉ S₁ ∪ S₂ := by
        simp only [S₁, S₂, Finset.mem_union, Finset.mem_image, Finset.mem_erase, not_or]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, hEq⟩; exact hx.1 (congrArg Prod.fst hEq)
        · rintro ⟨M, hM, hEq⟩; exact hM.1 (congrArg Prod.snd hEq)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨M, _, hEq⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_erase.mp hy).1 (congrArg Prod.fst hEq).symm
      calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P =>
              x.1 ∈ x.2.1 ∧ (x = (q, Λ) ∨ x ∈ S₁ ∨ x ∈ S₂)),
              (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
          ≤ ∑ x ∈ insert (q, Λ) (S₁ ∪ S₂), (Nat.card (autCentralAxial P x.1 x.2.1) - 1) :=
            Finset.sum_le_sum_of_subset hsub
        _ = (Nat.card (autCentralAxial P q Λ.1) - 1) +
              ((∑ x ∈ S₁, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)) +
               (∑ x ∈ S₂, (Nat.card (autCentralAxial P x.1 x.2.1) - 1))) := by
            rw [Finset.sum_insert hq_not, Finset.sum_union hdisj]
        _ = _ := by omega
    have hS₁_le : ∑ x ∈ S₁, (Nat.card (autCentralAxial P x.1 x.2.1) - 1) ≤ n * (d - 1) := by
      calc ∑ x ∈ S₁, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
          ≤ ∑ _x ∈ S₁, (d - 1) := Finset.sum_le_sum (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_erase] at hy
            exact Nat.sub_le_sub_right
              (hne_le_d y Λ (Finset.mem_filter.mp hy.2).2 (fun e => hy.1 (congrArg Prod.fst e))) 1)
        _ = S₁.card * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n * (d - 1) := by
            have hcard : S₁.card ≤ n := by
              calc S₁.card ≤ ((Finset.univ.filter (fun p : P => p ∈ Λ.1)).erase q).card :=
                    Finset.card_image_le
                _ = n := by
                    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqΛ⟩),
                      card_line_eq_order_add_one hOrd Λ.2, Nat.add_sub_cancel]
            exact Nat.mul_le_mul_right _ hcard
    have hS₂_le : ∑ x ∈ S₂, (Nat.card (autCentralAxial P x.1 x.2.1) - 1) ≤ n * (d - 1) := by
      calc ∑ x ∈ S₂, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
          ≤ ∑ _x ∈ S₂, (d - 1) := Finset.sum_le_sum (fun x hx => by
            obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hx
            rw [Finset.mem_erase] at hM
            exact Nat.sub_le_sub_right
              (hne_le_d q M (Finset.mem_filter.mp hM.2).2 (fun e => hM.1 (congrArg Prod.snd e))) 1)
        _ = S₂.card * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ n * (d - 1) := by
            have hcard : S₂.card ≤ n := by
              calc S₂.card ≤ ((Finset.univ.filter (fun L : DualPlane P => q ∈ L.1)).erase Λ).card :=
                    Finset.card_image_le
                _ = n := by
                    have hΛ_mem : Λ ∈ Finset.univ.filter (fun L : DualPlane P => q ∈ L.1) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqΛ⟩
                    rw [Finset.card_erase_of_mem hΛ_mem,
                      card_pencil_eq_order_add_one hPP hOrd q, Nat.add_sub_cancel]
            exact Nat.mul_le_mul_right _ hcard
    rw [hqΛ_card] at hLW_sub
    omega
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
  have hden_pos : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1) :=
    mul_pos (by linarith) (by nlinarith)
  have hd_pos : 1 ≤ d := by
    by_contra h; push Not at h
    have hd0 : d = 0 := Nat.lt_one_iff.mp h
    rw [hd0, mul_zero] at hpd; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold lenzNorm
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have := (Nat.cast_le (α := ℚ)).mpr hLW_ge
    push_cast [show 1 ≤ n by omega] at this
    exact this
  · unfold lenzNorm
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have := (Nat.cast_le (α := ℚ)).mpr hLW_le
    push_cast [show 1 ≤ n by omega, hd_pos] at this
    linarith
  · have hden2_pos : (0 : ℚ) < (n : ℚ) * ((n : ℚ) + 1) * (n.minFac : ℚ) := by
      have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
      have hpQ : (2 : ℚ) ≤ n.minFac := by exact_mod_cast hp.two_le
      nlinarith
    rw [div_lt_div_iff₀ hden_pos hden2_pos]
    have hpdQ : (n.minFac : ℚ) * (d : ℚ) = (n : ℚ) := by exact_mod_cast hpd
    have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    have hpQ : (2 : ℚ) ≤ n.minFac := by exact_mod_cast hp.two_le
    nlinarith

/-- Proposition 34.10.23, case `(-)`. -/
theorem lenzNorm_bounds_of_lenz_line (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .line) :
    let d := n / n.minFac
    1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) ≤ lenzNorm P n ∧
    lenzNorm P n ≤ ((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) ∧
    ((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) < 1 / ((n : ℚ) * (n.minFac : ℚ)) := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  let d := n / n.minFac
  have hpd : n.minFac * d = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  obtain ⟨Λ, hfig⟩ := hLenz
  have hΛ_card : ∀ x ∈ Λ.1, Nat.card (autCentralAxial P x Λ.1) = n := by
    intro x hx
    have hm : (x, Λ) ∈ lenzFigure P := by rw [hfig]; exact ⟨hx, rfl⟩
    have := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd Λ.2).mp hm.2
    rwa [ite_eq_left hx] at this
  have hne_le_d : ∀ (x : P) (L : DualPlane P), x ∈ L.1 → L ≠ Λ →
      Nat.card (autCentralAxial P x L.1) ≤ d := by
    intro x L hxL hne
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := x) L.2
    rw [ite_eq_left hxL] at hdvd
    refine le_div_minFac_of_dvd_of_lt hn2 hdvd
      (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) (fun hEq => ?_))
    have htr := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd (p := x) L.2).mpr
      (by rw [ite_eq_left hxL]; exact hEq)
    have hm : (x, L) ∈ lenzFigure P := ⟨hxL, htr⟩
    rw [hfig] at hm; exact hne hm.2
  -- Every incident `(x, L)` with `|Aut_{x, L}| > 1` has `x ∈ Λ.1`.
  have hsupp : ∀ (x : P) (L : DualPlane P), x ∈ L.1 →
      1 < Nat.card (autCentralAxial P x L.1) → x ∈ Λ.1 := by
    intro x L hxL hgt
    by_contra hxΛ
    obtain ⟨Φ, hΦ, hΦne⟩ := exists_ne_one_of_one_lt_natCard hgt
    have hfix : fixSet Φ = insert x L.1 := autCentralAxial_fixSet hPP L.2 hΦ hΦne
    have hΦΛ : Φ '' Λ.1 = Λ.1 := aut_fixes_of_lenz_line hfig Φ
    have hLΛ : L.1 ≠ Λ.1 := fun e => hxΛ (e ▸ hxL)
    obtain ⟨o, ⟨hoL, hoΛ⟩, -⟩ := hPP.existsUnique_inter L.2 Λ.2 hLΛ
    obtain ⟨a, haΛ, hao⟩ := Λ.2.exists_ne o
    have haL : a ∉ L.1 := fun haL => hao ((hPP.existsUnique_inter L.2 Λ.2 hLΛ).unique
      ⟨haL, haΛ⟩ ⟨hoL, hoΛ⟩)
    have hΦa_ne : Φ a ≠ a := fun h => by
      have hm : a ∈ insert x L.1 := hfix ▸ (show a ∈ fixSet Φ from h)
      rcases hm with rfl | h1
      · exact hxΛ haΛ
      · exact haL h1
    have hΦa_Λ : Φ a ∈ Λ.1 := hΦΛ ▸ ⟨a, haΛ, rfl⟩
    have hΦa_ax : Φ a ∈ line a x := by
      have : Φ a ∈ Φ '' line a x := ⟨a, refl_left a x, rfl⟩
      rwa [hΦ.1 a] at this
    have hline : line a x = Λ.1 :=
      (line_eq_of_mem (refl_left a x) hΦa_ax hΦa_ne.symm).symm.trans
        (Λ.2.line_eq haΛ hΦa_Λ hΦa_ne.symm)
    exact hxΛ (hline ▸ refl_right a x)
  have hLW_ge : (n + 1) * (n - 1) ≤ lenzWeight P := by
    unfold lenzWeight
    let S₁ : Finset (P × DualPlane P) :=
      (Finset.univ.filter (fun p : P => p ∈ Λ.1)).image (fun x => (x, Λ))
    have hsub : S₁ ⊆ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
    have hcard : S₁.card = n + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        card_line_eq_order_add_one hOrd Λ.2]
    calc (n + 1) * (n - 1)
        = ∑ _x ∈ S₁, (n - 1) := by rw [Finset.sum_const, hcard, smul_eq_mul]
      _ = ∑ x ∈ S₁, (Nat.card (autCentralAxial P x.1 x.2.1) - 1) :=
          Finset.sum_congr rfl (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            rw [hΛ_card y (Finset.mem_filter.mp hy).2])
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1) :=
          Finset.sum_le_sum_of_subset hsub
  have hLW_le : lenzWeight P ≤ (n + 1) * (n - 1) + (n + 1) * n * (d - 1) := by
    have hLW_sum : lenzWeight P = ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ Λ.1),
        ∑ L ∈ Finset.univ.filter (fun L : DualPlane P => x ∈ L.1),
          (Nat.card (autCentralAxial P x L.1) - 1) := by
      unfold lenzWeight
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      symm
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hxΛ : x ∈ Λ.1
      · rw [ite_eq_left hxΛ, Finset.sum_filter]
      · rw [ite_eq_right hxΛ]
        symm
        apply Finset.sum_eq_zero
        intro L _
        by_cases hxL : x ∈ L.1
        · rw [ite_eq_left hxL]
          by_contra hnz
          dsimp only at hnz
          exact hxΛ (hsupp x L hxL (by omega))
        · rw [ite_eq_right hxL]
    rw [hLW_sum]
    have hpt : ∀ x ∈ Finset.univ.filter (fun p : P => p ∈ Λ.1),
        ∑ L ∈ Finset.univ.filter (fun L : DualPlane P => x ∈ L.1),
          (Nat.card (autCentralAxial P x L.1) - 1) ≤ (n - 1) + n * (d - 1) := by
      intro x hx
      have hxΛ : x ∈ Λ.1 := (Finset.mem_filter.mp hx).2
      have hΛ_in : Λ ∈ Finset.univ.filter (fun L : DualPlane P => x ∈ L.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxΛ⟩
      rw [← Finset.add_sum_erase _ _ hΛ_in, hΛ_card x hxΛ]
      refine Nat.add_le_add_left ?_ _
      calc ∑ L ∈ (Finset.univ.filter (fun L : DualPlane P => x ∈ L.1)).erase Λ,
              (Nat.card (autCentralAxial P x L.1) - 1)
          ≤ ∑ _L ∈ (Finset.univ.filter (fun L : DualPlane P => x ∈ L.1)).erase Λ, (d - 1) :=
            Finset.sum_le_sum (fun L hL => by
              rw [Finset.mem_erase] at hL
              exact Nat.sub_le_sub_right (hne_le_d x L (Finset.mem_filter.mp hL.2).2 hL.1) 1)
        _ = n * (d - 1) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hΛ_in,
              card_pencil_eq_order_add_one hPP hOrd x, Nat.add_sub_cancel, smul_eq_mul]
    calc ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ Λ.1),
            ∑ L ∈ Finset.univ.filter (fun L : DualPlane P => x ∈ L.1),
              (Nat.card (autCentralAxial P x L.1) - 1)
        ≤ ∑ _x ∈ Finset.univ.filter (fun p : P => p ∈ Λ.1), ((n - 1) + n * (d - 1)) :=
          Finset.sum_le_sum hpt
      _ = (n + 1) * ((n - 1) + n * (d - 1)) := by
          rw [Finset.sum_const, card_line_eq_order_add_one hOrd Λ.2, smul_eq_mul]
      _ = (n + 1) * (n - 1) + (n + 1) * n * (d - 1) := by ring
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hpQ : (2 : ℚ) ≤ n.minFac := by exact_mod_cast hp.two_le
  have hpdQ : (n.minFac : ℚ) * (d : ℚ) = (n : ℚ) := by exact_mod_cast hpd
  have hd_pos : 1 ≤ d := by
    by_contra h; push Not at h
    have hd0 : d = 0 := Nat.lt_one_iff.mp h
    rw [hd0, mul_zero] at hpd; omega
  have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
  have hden_pos : (0 : ℚ) < ((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1) :=
    mul_pos (by linarith) (by nlinarith)
  have hden1_pos : (0 : ℚ) < (n : ℚ) ^ 2 + (n : ℚ) + 1 := by nlinarith
  have hden2_pos : (0 : ℚ) < (n : ℚ) ^ 3 - 1 := by nlinarith
  have hden3_pos : (0 : ℚ) < (n : ℚ) * (n.minFac : ℚ) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold lenzNorm
    rw [div_le_div_iff₀ hden1_pos hden_pos]
    have := (Nat.cast_le (α := ℚ)).mpr hLW_ge
    push_cast [show 1 ≤ n by omega] at this
    nlinarith
  · unfold lenzNorm
    rw [div_le_div_iff₀ hden_pos hden2_pos]
    have := (Nat.cast_le (α := ℚ)).mpr hLW_le
    push_cast [show 1 ≤ n by omega, hd_pos] at this
    nlinarith
  · rw [div_lt_div_iff₀ hden2_pos hden3_pos]
    nlinarith

/-- Proposition 34.10.23, case `(|)` (by duality from `(-)`). -/
theorem lenzNorm_bounds_of_lenz_point (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .point) :
    let d := n / n.minFac
    1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) ≤ lenzNorm P n ∧
    lenzNorm P n ≤ ((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) ∧
    ((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) < 1 / ((n : ℚ) * (n.minFac : ℚ)) := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  let : Liner (DualPlane (DualPlane P)) := dualLiner hPP'
  have : Finite (DualPlane (DualPlane P)) := Finite.of_equiv P (doubleDualEquiv hPP).toEquiv
  have : Fintype (DualPlane (DualPlane P)) := Fintype.ofFinite _
  have hOrd' : IsKBalancedWith (DualPlane P) 2 (n + 1 : ℕ) := by
    rw [isKBalancedWith_two_iff]
    intro S hS
    obtain ⟨p, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
    obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
    let f : M → dualPencil p := fun x =>
      ⟨⟨line p x.1, ⟨p, x.1, fun e => hpM (e ▸ x.2), rfl⟩⟩, refl_left p x.1⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun x y hxy => Subtype.ext ?_, fun K => ?_⟩
      · have hline : line p x.1 = line p y.1 := congrArg (fun z => z.1.1) hxy
        have hne : line p x.1 ≠ M := fun e => hpM (e ▸ refl_left p x.1)
        exact (hPP.existsUnique_inter ⟨p, x.1, fun e => hpM (e ▸ x.2), rfl⟩ hM hne).unique
          ⟨refl_right p x.1, x.2⟩ ⟨hline ▸ refl_right p y.1, y.2⟩
      · have hne : K.1.1 ≠ M := fun e => hpM (e ▸ K.2)
        obtain ⟨x, ⟨hxK, hxM⟩, -⟩ := hPP.existsUnique_inter K.1.2 hM hne
        exact ⟨⟨x, hxM⟩,
          Subtype.ext (Subtype.ext (K.1.2.line_eq K.2 hxK (fun e => hpM (e ▸ hxM))))⟩
    rw [← Cardinal.mk_congr (Equiv.ofBijective f hf_bij), hOrd.mk_line hM]
  obtain ⟨p, hfig⟩ := hLenz
  have hLenz' : HasLenzFigure (DualPlane P) .line := by
    refine ⟨⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩, ?_⟩
    ext ⟨M, S⟩; simp only [mem_lenzFigure_iff, Set.mem_ofPred_eq]
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
    have hS_eq : S = ⟨dualPencil q, dualLiner_isLine_dualPencil hPP q⟩ := Subtype.ext hq
    rw [hS_eq]
    change (q ∈ M.1 ∧ IsPointLineTransitive (DualPlane P) M (dualPencil q)) ↔
      p ∈ M.1 ∧ (⟨dualPencil q, _⟩ : DualPlane (DualPlane P)) = ⟨dualPencil p, _⟩
    rw [← isPointLineTransitive_iff_dual hPP M.2]
    have h1 : (q, M) ∈ lenzFigure P ↔ q = p ∧ p ∈ M.1 := by rw [hfig]; rfl
    change (q, M) ∈ lenzFigure P ↔ _
    rw [h1]
    exact ⟨fun ⟨hqp, hpM⟩ => ⟨hpM, by subst hqp; rfl⟩,
      fun ⟨hpM, heq⟩ => ⟨dualPencil_injective hPP (congrArg Subtype.val heq), hpM⟩⟩
  rw [← lenzNorm_dual hPP]
  exact lenzNorm_bounds_of_lenz_line hPP' hOrd' hLenz'

/-- Proposition 34.10.23, case `(✳)`. -/
theorem lenzNorm_eq_of_lenz_star (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .star) :
    lenzNorm P n = 1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) ∧
    lenzNorm P n < 1 / (n : ℚ) ^ 2 := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  obtain ⟨o, Λ, hoΛ, hfig⟩ := hLenz
  have hsupp : ∀ (q : P) (L : DualPlane P), q ∈ L.1 →
      1 < Nat.card (autCentralAxial P q L.1) → (q, L) ∈ lenzFigure P := by
    intro q L hqL hgt
    obtain ⟨Φ, hΦ, hΦne⟩ := exists_ne_one_of_one_lt_natCard hgt
    have hfix : fixSet Φ = insert q L.1 := autCentralAxial_fixSet hPP L.2 hΦ hΦne
    -- Every `x ∈ Λ` has `(x, line x o) ∈ L_P`, so `(Φ x, line (Φ x) (Φ o)) ∈ L_P`
    have hΦ_map : ∀ x ∈ Λ.1, Φ x ∈ Λ.1 ∧ line (Φ x) (Φ o) = line (Φ x) o := by
      intro x hxΛ
      have hxo : x ≠ o := fun e => hoΛ (e ▸ hxΛ)
      have hx_in : (x, ⟨line x o, ⟨x, o, hxo, rfl⟩⟩) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hxΛ, rfl⟩
      have himg : (Φ x, ⟨line (Φ x) (Φ o),
          ⟨Φ x, Φ o, fun e => hxo (Φ.injective e), rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left _ _, by
          have h1 := hx_in.2.map_equiv Φ; rwa [Φ.image_line] at h1⟩
      rw [hfig] at himg
      exact himg
    have hΦo : Φ o = o := by
      obtain ⟨a, haΛ, b, hbΛ, hab⟩ := Λ.2.exists_two_ne
      have h1 := hΦ_map a haΛ
      have h2 := hΦ_map b hbΛ
      have hne : line (Φ a) o ≠ line (Φ b) o := fun e => hoΛ (by
        have hΦb_in : Φ b ∈ line (Φ a) o := e ▸ refl_left (Φ b) o
        have hline : line (Φ a) o = Λ.1 :=
          (line_eq_of_mem (refl_left (Φ a) o) hΦb_in (fun e1 => hab (Φ.injective e1))).symm.trans
            (Λ.2.line_eq h1.1 h2.1 (fun e1 => hab (Φ.injective e1)))
        exact hline ▸ refl_right (Φ a) o)
      have hao : Φ a ≠ o := fun e => hoΛ (e ▸ h1.1)
      have hbo : Φ b ≠ o := fun e => hoΛ (e ▸ h2.1)
      exact (hPP.existsUnique_inter ⟨Φ a, o, hao, rfl⟩ ⟨Φ b, o, hbo, rfl⟩ hne).unique
        ⟨h1.2 ▸ refl_right (Φ a) (Φ o), h2.2 ▸ refl_right (Φ b) (Φ o)⟩
        ⟨refl_right (Φ a) o, refl_right (Φ b) o⟩
    have hoL : o ∈ L.1 := by
      have hm : o ∈ insert q L.1 := hfix ▸ (show o ∈ fixSet Φ from hΦo)
      rcases hm with rfl | h
      · exact hqL
      · exact h
    have hΦΛ : Φ '' Λ.1 = Λ.1 := by
      obtain ⟨a, haΛ, b, hbΛ, hab⟩ := Λ.2.exists_two_ne
      rw [← Λ.2.line_eq haΛ hbΛ hab, Φ.image_line]
      exact (Λ.2.line_eq (hΦ_map a haΛ).1 (hΦ_map b hbΛ).1
        (fun e => hab (Φ.injective e))).trans (Λ.2.line_eq haΛ hbΛ hab).symm
    have hqΛ : q ∈ Λ.1 := by
      by_contra hqΛ
      have hLΛ : L.1 ≠ Λ.1 := fun e => hoΛ (e ▸ hoL)
      obtain ⟨s, ⟨hsL, hsΛ⟩, -⟩ := hPP.existsUnique_inter L.2 Λ.2 hLΛ
      obtain ⟨a, haΛ, has⟩ := Λ.2.exists_ne s
      have haL : a ∉ L.1 := fun haL => has ((hPP.existsUnique_inter L.2 Λ.2 hLΛ).unique
        ⟨haL, haΛ⟩ ⟨hsL, hsΛ⟩)
      have hΦa_ne : Φ a ≠ a := fun h => by
        have hm : a ∈ insert q L.1 := hfix ▸ (show a ∈ fixSet Φ from h)
        rcases hm with rfl | h1
        · exact hqΛ haΛ
        · exact haL h1
      have hΦa_Λ : Φ a ∈ Λ.1 := hΦΛ ▸ ⟨a, haΛ, rfl⟩
      have hΦa_aq : Φ a ∈ line a q := by
        have : Φ a ∈ Φ '' line a q := ⟨a, refl_left a q, rfl⟩
        rwa [hΦ.1 a] at this
      have hline : line a q = Λ.1 :=
        (line_eq_of_mem (refl_left a q) hΦa_aq hΦa_ne.symm).symm.trans
          (Λ.2.line_eq haΛ hΦa_Λ hΦa_ne.symm)
      exact hqΛ (hline ▸ refl_right a q)
    rw [hfig]
    refine ⟨hqΛ, ?_⟩
    have hqo : q ≠ o := fun e => hoΛ (e ▸ hqΛ)
    exact (L.2.line_eq hqL hoL hqo).symm
  have hLW : lenzWeight P = (n + 1) * (n - 1) := by
    let F : Finset (P × DualPlane P) :=
      Finset.univ.filter (fun x : P × DualPlane P => x ∈ lenzFigure P)
    have hLW_eq : lenzWeight P = ∑ x ∈ F, (Nat.card (autCentralAxial P x.1 x.2.1) - 1) := by
      unfold lenzWeight
      symm
      apply Finset.sum_subset
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      · intro x hx hnot
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        by_contra hnz
        exact hnot (hsupp x.1 x.2 hx (by omega))
    have hF_card : F.card = n + 1 := by
      rw [← card_line_eq_order_add_one hOrd Λ.2]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x hx
        have hm : x ∈ lenzFigure P := (Finset.mem_filter.mp hx).2
        rw [hfig] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩
      · intro x hx y hy hxy
        have hmx : x ∈ lenzFigure P := (Finset.mem_filter.mp hx).2
        have hmy : y ∈ lenzFigure P := (Finset.mem_filter.mp hy).2
        rw [hfig] at hmx hmy
        exact Prod.ext hxy (Subtype.ext (hmx.2.trans (hxy ▸ hmy.2.symm)))
      · intro p hp
        have hpΛ : p ∈ Λ.1 := (Finset.mem_filter.mp hp).2
        have hpo : p ≠ o := fun e => hoΛ (e ▸ hpΛ)
        refine ⟨(p, ⟨line p o, ⟨p, o, hpo, rfl⟩⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hfig]; exact ⟨hpΛ, rfl⟩
    rw [hLW_eq]
    calc ∑ x ∈ F, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        = ∑ _x ∈ F, (n - 1) := Finset.sum_congr rfl (fun x hx => by
            have hm : x ∈ lenzFigure P := (Finset.mem_filter.mp hx).2
            have h1 := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd x.2.2).mp hm.2
            rw [ite_eq_left hm.1] at h1; rw [h1])
      _ = (n + 1) * (n - 1) := by rw [Finset.sum_const, hF_card, smul_eq_mul]
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hnorm : lenzNorm P n = 1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) := by
    unfold lenzNorm
    rw [hLW]
    push_cast [show 1 ≤ n by omega]
    have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
    have h1 : (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ≠ 0 :=
      (mul_pos (by linarith) (by nlinarith)).ne'
    have h2 : ((n : ℚ) ^ 2 + (n : ℚ) + 1) ≠ 0 := by nlinarith
    rw [div_eq_div_iff h1 h2]; ring
  refine ⟨hnorm, ?_⟩
  rw [hnorm, div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

/-- Proposition 34.10.23, case `(+)`. -/
theorem lenzNorm_eq_of_lenz_pointAndLine (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .pointAndLine) :
    lenzNorm P n = (2 * (n : ℚ) + 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 2 + (n : ℚ) + 1)) ∧
    lenzNorm P n < 2 / (n : ℚ) ^ 2 := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  obtain ⟨q, Λ, hqΛ, hfig⟩ := hLenz
  have hsupp : ∀ (x : P) (L : DualPlane P), x ∈ L.1 →
      1 < Nat.card (autCentralAxial P x L.1) → (x, L) ∈ lenzFigure P := by
    intro x L hxL hgt
    obtain ⟨Φ, hΦ, hΦne⟩ := exists_ne_one_of_one_lt_natCard hgt
    have hfix : fixSet Φ = insert x L.1 := autCentralAxial_fixSet hPP L.2 hΦ hΦne
    obtain ⟨hΦq, hΦΛ⟩ := aut_fixes_of_lenz_pointAndLine hPP hqΛ hfig Φ
    have hqL : q ∈ L.1 := by
      have hm : q ∈ insert x L.1 := hfix ▸ (show q ∈ fixSet Φ from hΦq)
      rcases hm with rfl | h
      · exact hxL
      · exact h
    by_cases hLΛ : L = Λ
    · rw [hfig]; exact Or.inl ⟨hLΛ ▸ hxL, hLΛ⟩
    · by_cases hxq : x = q
      · rw [hfig]; exact Or.inr ⟨hxq, hqL⟩
      · exfalso
        have hxΛ : x ∉ Λ.1 := fun hxΛ => hLΛ (Subtype.ext
          (L.2.eq_of_mem_two Λ.2 hxL hqL hxΛ hqΛ hxq))
        obtain ⟨a, haΛ, haq⟩ := Λ.2.exists_ne q
        have haL : a ∉ L.1 := fun haL => haq ((hPP.existsUnique_inter Λ.2 L.2
          (fun e => hLΛ (Subtype.ext e.symm))).unique ⟨haΛ, haL⟩ ⟨hqΛ, hqL⟩)
        have hΦa_ne : Φ a ≠ a := fun h => by
          have hm : a ∈ insert x L.1 := hfix ▸ (show a ∈ fixSet Φ from h)
          rcases hm with rfl | h1
          · exact hxΛ haΛ
          · exact haL h1
        have hΦa_Λ : Φ a ∈ Λ.1 := hΦΛ ▸ ⟨a, haΛ, rfl⟩
        have hΦa_ax : Φ a ∈ line a x := by
          have : Φ a ∈ Φ '' line a x := ⟨a, refl_left a x, rfl⟩
          rwa [hΦ.1 a] at this
        have hline : line a x = Λ.1 :=
          (line_eq_of_mem (refl_left a x) hΦa_ax hΦa_ne.symm).symm.trans
            (Λ.2.line_eq haΛ hΦa_Λ hΦa_ne.symm)
        exact hxΛ (hline ▸ refl_right a x)
  have hLW : lenzWeight P = (2 * n + 1) * (n - 1) := by
    let F : Finset (P × DualPlane P) :=
      Finset.univ.filter (fun x : P × DualPlane P => x ∈ lenzFigure P)
    have hLW_eq : lenzWeight P = ∑ x ∈ F, (Nat.card (autCentralAxial P x.1 x.2.1) - 1) := by
      unfold lenzWeight
      symm
      apply Finset.sum_subset
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
      · intro x hx hnot
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx hnot
        by_contra hnz
        exact hnot (hsupp x.1 x.2 hx (by omega))
    have hF_card : F.card = 2 * n + 1 := by
      let S₁ : Finset (P × DualPlane P) :=
        (Finset.univ.filter (fun p : P => p ∈ Λ.1)).image (fun x => (x, Λ))
      let S₂ : Finset (P × DualPlane P) :=
        ((Finset.univ.filter (fun L : DualPlane P => q ∈ L.1)).erase Λ).image (fun L => (q, L))
      have hFeq : F = S₁ ∪ S₂ := by
        ext ⟨x, L⟩
        simp only [F, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Finset.mem_erase, hfig, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨hxΛ, rfl⟩ | ⟨rfl, hqL⟩)
          · exact Or.inl ⟨x, hxΛ, rfl⟩
          · by_cases hLΛ : L = Λ
            · exact Or.inl ⟨x, hqΛ, Prod.ext rfl hLΛ.symm⟩
            · exact Or.inr ⟨L, ⟨hLΛ, hqL⟩, rfl⟩
        · rintro (⟨y, hyΛ, hxy⟩ | ⟨M, ⟨-, hqM⟩, hxM⟩)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact Or.inl ⟨hyΛ, rfl⟩
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxM; exact Or.inr ⟨rfl, hqM⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨M, hM, hEq⟩ := Finset.mem_image.mp h2
        exact (Finset.mem_erase.mp hM).1 (congrArg Prod.snd hEq)
      have hΛ_mem : Λ ∈ Finset.univ.filter (fun L : DualPlane P => q ∈ L.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqΛ⟩
      rw [hFeq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h),
        Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h),
        card_line_eq_order_add_one hOrd Λ.2,
        Finset.card_erase_of_mem hΛ_mem,
        card_pencil_eq_order_add_one hPP hOrd q]
      omega
    rw [hLW_eq]
    calc ∑ x ∈ F, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        = ∑ _x ∈ F, (n - 1) := Finset.sum_congr rfl (fun x hx => by
            have hm : x ∈ lenzFigure P := (Finset.mem_filter.mp hx).2
            have h1 := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd x.2.2).mp hm.2
            rw [ite_eq_left hm.1] at h1; rw [h1])
      _ = (2 * n + 1) * (n - 1) := by rw [Finset.sum_const, hF_card, smul_eq_mul]
  have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
  have hnorm : lenzNorm P n =
    (2 * (n : ℚ) + 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 2 + (n : ℚ) + 1)) := by
    unfold lenzNorm
    rw [hLW]
    push_cast [show 1 ≤ n by omega]
    have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
    have h1 : (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ≠ 0 :=
      (mul_pos (by linarith) (by nlinarith)).ne'
    have h2 : (((n : ℚ) + 1) * ((n : ℚ) ^ 2 + (n : ℚ) + 1)) ≠ 0 := by nlinarith
    rw [div_eq_div_iff h1 h2]; ring
  refine ⟨hnorm, ?_⟩
  rw [hnorm, div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

/-- Proposition 34.10.23, case `(□)`. -/
theorem lenzNorm_eq_one_of_lenz_full (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .full) :
    lenzNorm P n = 1 := by
  classical
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hLW : lenzWeight P = (n + 1) * (n ^ 3 - 1) := by
    unfold lenzWeight
    calc ∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),
            (Nat.card (autCentralAxial P x.1 x.2.1) - 1)
        = ∑ _x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1), (n - 1) :=
          Finset.sum_congr rfl (fun x hx => by
            have hxL : x.1 ∈ x.2.1 := (Finset.mem_filter.mp hx).2
            have hm : x ∈ lenzFigure P := by rw [hLenz]; exact hxL
            have h1 := (isPointLineTransitive_iff_card_autCentralAxial hPP hOrd x.2.2).mp hm.2
            rw [ite_eq_left hxL] at h1; rw [h1])
      _ = (n ^ 2 + n + 1) * (n + 1) * (n - 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_incident_pairs_of_order hPP hOrd]
      _ = (n + 1) * (n ^ 3 - 1) := by
          zify [show 1 ≤ n by omega, Nat.one_le_pow 3 n (by omega)]; ring
  unfold lenzNorm
  have hden : (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ≠ 0 := by
    have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    have hcubQ : (n : ℚ) ^ 3 = (n : ℚ) * (n : ℚ) ^ 2 := by ring
    exact (mul_pos (by linarith) (by nlinarith)).ne'
  rw [hLW, div_eq_one_iff_eq hden]
  push_cast [Nat.one_le_pow 3 n (by omega)]; ring

/-- Corollary 34.10.25: Every finite non-Desarguesian projective plane `P` of order `n` has
`L_σ(P) < 1 / p`, where `p = n.minFac` is the smallest prime divisor of `n`. -/
theorem lenzNorm_lt_inv_minFac_of_not_isDesarguesian (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hNotDes : ¬ IsDesarguesian P) :
    lenzNorm P n < 1 / (n.minFac : ℚ) := by
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hn3 : 3 ≤ n := by
    by_contra hlt; push Not at hlt
    have hn_eq : n = 2 := by omega
    have hnot4 : ¬ IsLong P 4 := by
      intro h4
      obtain ⟨p₀⟩ := hPP.nonempty
      obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
      have h4L := h4 L₀ hL₀
      rw [hOrd.mk_line hL₀, hn_eq] at h4L
      have : 4 ≤ 3 := by exact_mod_cast h4L
      omega
    exact hNotDes (isDesarguesian_of_not_isLong_four hPP hnot4)
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hnQ : (3 : ℚ) ≤ n := by exact_mod_cast hn3
  have hpQ : (2 : ℚ) ≤ n.minFac := by exact_mod_cast hp.two_le
  have hp_le_n : (n.minFac : ℚ) ≤ n := by exact_mod_cast Nat.minFac_le (by omega)
  obtain ⟨t, ht⟩ := lenz_classification hPP
  cases t with
  | empty => exact lenzNorm_lt_of_lenz_empty hPP hOrd ht
  | pointLine =>
    obtain ⟨-, h1, h2⟩ := lenzNorm_bounds_of_lenz_pointLine hPP hOrd ht
    refine lt_of_le_of_lt h1 (lt_trans h2 ?_)
    rw [div_lt_div_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith)]
    have hnn : (2 : ℚ) < (n : ℚ) * ((n : ℚ) + 1) := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hnn (show (0 : ℚ) < n.minFac by linarith)]
  | line =>
    obtain ⟨-, h1, h2⟩ := lenzNorm_bounds_of_lenz_line hPP hOrd ht
    refine lt_of_le_of_lt h1 (lt_trans h2 ?_)
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  | point =>
    obtain ⟨-, h1, h2⟩ := lenzNorm_bounds_of_lenz_point hPP hOrd ht
    refine lt_of_le_of_lt h1 (lt_trans h2 ?_)
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  | star =>
    obtain ⟨-, h2⟩ := lenzNorm_eq_of_lenz_star hPP hOrd ht
    refine lt_trans h2 ?_
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  | pointAndLine =>
    obtain ⟨-, h2⟩ := lenzNorm_eq_of_lenz_pointAndLine hPP hOrd ht
    refine lt_trans h2 ?_
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  | full =>
    exfalso
    have h1 := lenzNorm_eq_one_of_lenz_full hPP hOrd ht
    have hPap := (isPappian_iff_lenzNorm_eq_one_and_lenzBarlottiNorm_eq_one hPP hOrd).1.mpr h1
    exact hNotDes (((gleason_centralMatrix_tfae hPP hn3 hOrd).out 1 2).mp hPap)

end LenzNormBounds

end Liner
