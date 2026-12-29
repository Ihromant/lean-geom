import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sums of Two and Four Squares (Chapter 26, §26.1–26.3)

Formalization of Euler's two-square identity (§26.1), Corollary 26.1.3
(rational vs. integer sums of two squares), Euler's four-square identity
and its matrix form (§26.2), and Lagrange's four-square theorem (§26.3).
-/

namespace Liner

/-! ## §26.1 Euler's two-square theorem -/

/-- **Theorem 26.1.1 (Euler's two-square identity, 1749).**
Stated over any commutative ring `R` (applying to `ℤ`, `ℚ`, and `ℝ`). -/
theorem euler_two_square_identity {R : Type*} [CommRing R] (x₀ x₁ y₀ y₁ : R) :
    (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) =
        (x₀ * y₀ + x₁ * y₁) ^ 2 + (x₀ * y₁ - x₁ * y₀) ^ 2 ∧
      (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) =
        (x₀ * y₀ - x₁ * y₁) ^ 2 + (x₀ * y₁ + x₁ * y₀) ^ 2 :=
  ⟨by ring, by ring⟩

/-- A number `n` is a sum of two integer squares. -/
def IsSumTwoSq (n : ℕ) : Prop :=
  ∃ a b : ℤ, (n : ℤ) = a ^ 2 + b ^ 2

/-- Every integer `x` has a representative `y ≡ x (mod m)` in `(-m/2, m/2]`. -/
lemma exists_centered_rep {m : ℕ} (hm : 0 < m) (x : ℤ) :
    ∃ y : ℤ, (m : ℤ) ∣ (x - y) ∧ -(m : ℤ) < 2 * y ∧ 2 * y ≤ m := by
  have hm' : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  set r : ℤ := x % m
  have hr0 : 0 ≤ r := Int.emod_nonneg x (ne_of_gt hm')
  have hrm : r < m := Int.emod_lt_of_pos x hm'
  have hdvd : (m : ℤ) ∣ (x - r) := by
    refine ⟨x / m, ?_⟩
    have hdiv := Int.emod_add_mul_ediv x m
    linarith
  by_cases hle : 2 * r ≤ m
  · exact ⟨r, hdvd, by linarith, hle⟩
  · refine ⟨r - m, ?_, by linarith, by linarith⟩
    rcases hdvd with ⟨q, hq⟩
    exact ⟨q + 1, by linarith⟩

/-- **Corollary 26.1.3.** A natural number `n` is a sum of two integer squares
if and only if it is a sum of two rational squares.

(Proved directly by Aubry / Davenport–Cassels descent on the minimal positive
denominator `c`, avoiding the false intermediate Theorem 26.1.2.) -/
theorem isSumTwoSq_iff_rat (n : ℕ) :
    IsSumTwoSq n ↔ ∃ a b : ℚ, (n : ℚ) = a ^ 2 + b ^ 2 := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨(a : ℚ), (b : ℚ), ?_⟩
    exact_mod_cast h
  · rintro ⟨a, b, hab⟩
    have hex : ∃ c : ℕ, 0 < c ∧ ∃ x₀ x₁ : ℤ, (n : ℤ) * (c : ℤ) ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
      refine ⟨a.den * b.den, Nat.mul_pos a.pos b.pos,
        a.num * (b.den : ℤ), b.num * (a.den : ℤ), ?_⟩
      have ha : (a : ℚ) * (a.den : ℚ) = (a.num : ℚ) := Rat.mul_den_eq_num a
      have hb : (b : ℚ) * (b.den : ℚ) = (b.num : ℚ) := Rat.mul_den_eq_num b
      have hq : ((n : ℤ) * ((a.den * b.den : ℕ) : ℤ) ^ 2 : ℚ) =
          ((a.num * (b.den : ℤ)) ^ 2 + (b.num * (a.den : ℤ)) ^ 2 : ℚ) := by
        push_cast
        calc (n : ℚ) * ((a.den : ℚ) * (b.den : ℚ)) ^ 2
            = (a ^ 2 + b ^ 2) * ((a.den : ℚ) * (b.den : ℚ)) ^ 2 := by rw [hab]
          _ = (a * (a.den : ℚ) * (b.den : ℚ)) ^ 2 + (b * (b.den : ℚ) * (a.den : ℚ)) ^ 2 := by
              ring
          _ = ((a.num : ℚ) * (b.den : ℚ)) ^ 2 + ((b.num : ℚ) * (a.den : ℚ)) ^ 2 := by
              rw [ha, hb]
      exact_mod_cast hq
    classical
    set c := Nat.find hex
    have hc_spec : 0 < c ∧ ∃ x₀ x₁ : ℤ, (n : ℤ) * (c : ℤ) ^ 2 = x₀ ^ 2 + x₁ ^ 2 :=
      Nat.find_spec hex
    have hc_pos : 0 < c := hc_spec.1
    rcases hc_spec.2 with ⟨x₀, x₁, hx⟩
    by_cases hc1 : c = 1
    · rw [hc1] at hx
      exact ⟨x₀, x₁, by simpa using hx⟩
    · exfalso
      have hc_gt1 : 1 < c := by omega
      have hc_zpos : (0 : ℤ) < c := Int.natCast_pos.mpr hc_pos
      rcases exists_centered_rep hc_pos x₀ with ⟨r₀, ⟨u₀, hu₀⟩, hr₀_lo, hr₀_hi⟩
      rcases exists_centered_rep hc_pos x₁ with ⟨r₁, ⟨u₁, hu₁⟩, hr₁_lo, hr₁_hi⟩
      have hx₀ : x₀ = r₀ + c * u₀ := by linarith
      have hx₁ : x₁ = r₁ + c * u₁ := by linarith
      by_cases hr0 : r₀ = 0 ∧ r₁ = 0
      · rcases hr0 with ⟨hr₀0, hr₁0⟩
        rw [hr₀0, zero_add] at hx₀
        rw [hr₁0, zero_add] at hx₁
        have h1 : (n : ℤ) * (c : ℤ) ^ 2 = (c : ℤ) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by
          rw [hx, hx₀, hx₁]; ring
        have hc2_ne : (c : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc_zpos)
        have hn : (n : ℤ) = u₀ ^ 2 + u₁ ^ 2 := mul_right_cancel₀ hc2_ne (by linarith)
        have hmin := Nat.find_min hex hc_gt1
        exact hmin ⟨Nat.zero_lt_one, u₀, u₁, by simpa using hn⟩
      · have hr_pos : 0 < r₀ ^ 2 + r₁ ^ 2 := by
          by_contra hle
          push Not at hle
          have h0 : r₀ ^ 2 = 0 := by nlinarith
          have h1 : r₁ ^ 2 = 0 := by nlinarith
          exact hr0 ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1⟩
        have hr_le : 4 * (r₀ ^ 2 + r₁ ^ 2) ≤ 2 * (c : ℤ) ^ 2 := by
          have h0 : (2 * r₀) ^ 2 ≤ (c : ℤ) ^ 2 := by nlinarith
          have h1 : (2 * r₁) ^ 2 ≤ (c : ℤ) ^ 2 := by nlinarith
          linarith
        set c' : ℤ := (c : ℤ) * (n : ℤ) - 2 * (x₀ * u₀ + x₁ * u₁) +
          (c : ℤ) * (u₀ ^ 2 + u₁ ^ 2)
        have hcc' : (c : ℤ) * c' = r₀ ^ 2 + r₁ ^ 2 := by
          have hsub : r₀ = x₀ - c * u₀ := by linarith
          have hsub1 : r₁ = x₁ - c * u₁ := by linarith
          calc (c : ℤ) * c'
              = (n : ℤ) * (c : ℤ) ^ 2 - 2 * (c : ℤ) * (x₀ * u₀ + x₁ * u₁) +
                  (c : ℤ) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by ring
            _ = (x₀ ^ 2 + x₁ ^ 2) - 2 * (c : ℤ) * (x₀ * u₀ + x₁ * u₁) +
                  (c : ℤ) ^ 2 * (u₀ ^ 2 + u₁ ^ 2) := by rw [hx]
            _ = (x₀ - c * u₀) ^ 2 + (x₁ - c * u₁) ^ 2 := by ring
            _ = r₀ ^ 2 + r₁ ^ 2 := by rw [← hsub, ← hsub1]
        have hc'_pos : 0 < c' := by nlinarith
        have hc'_lt : c' < c := by nlinarith
        set d : ℤ := (n : ℤ) - u₀ ^ 2 - u₁ ^ 2
        have h2ru : 2 * (r₀ * u₀ + r₁ * u₁) = (c : ℤ) * d - c' := by
          dsimp only [c', d]
          rw [hx₀, hx₁]
          ring
        set x₀' : ℤ := c' * u₀ - d * r₀
        set x₁' : ℤ := c' * u₁ - d * r₁
        have hx' : (n : ℤ) * c' ^ 2 = x₀' ^ 2 + x₁' ^ 2 := by
          symm
          calc x₀' ^ 2 + x₁' ^ 2
              = c' ^ 2 * (u₀ ^ 2 + u₁ ^ 2) - c' * d * (2 * (r₀ * u₀ + r₁ * u₁)) +
                  d ^ 2 * (r₀ ^ 2 + r₁ ^ 2) := by dsimp only [x₀', x₁']; ring
            _ = c' ^ 2 * (u₀ ^ 2 + u₁ ^ 2) - c' * d * ((c : ℤ) * d - c') +
                  d ^ 2 * ((c : ℤ) * c') := by rw [h2ru, hcc']
            _ = c' ^ 2 * (u₀ ^ 2 + u₁ ^ 2 + d) := by ring
            _ = (n : ℤ) * c' ^ 2 := by dsimp only [d]; ring
        have hlt_nat : c'.toNat < c := by omega
        have hpos_nat : 0 < c'.toNat := by omega
        have hcast : (c'.toNat : ℤ) = c' := Int.toNat_of_nonneg (le_of_lt hc'_pos)
        exact Nat.find_min hex hlt_nat ⟨hpos_nat, x₀', x₁', by rw [hcast]; exact hx'⟩

/-! ## §26.2 Euler's four-square identity -/

/-- **Theorem 26.2.1 (Euler's four-square identity, 1749).**
Stated over any commutative ring `R`. -/
theorem euler_four_square_identity {R : Type*} [CommRing R]
    (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : R) :
    (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) =
      (x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃) ^ 2 +
      (x₀ * y₁ - x₁ * y₀ + x₂ * y₃ - x₃ * y₂) ^ 2 +
      (x₀ * y₂ - x₁ * y₃ - x₂ * y₀ + x₃ * y₁) ^ 2 +
      (x₀ * y₃ + x₁ * y₂ - x₂ * y₁ - x₃ * y₀) ^ 2 := by
  ring

/-- The 4×4 matrix `B₄` from **Remark 26.2.2** (and §26.5) associated to `b : Fin 4 → R`. -/
def eulerFourMatrix {R : Type*} [CommRing R] (b : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 =>  b 0 | 0, 1 =>  b 1 | 0, 2 =>  b 2 | 0, 3 =>  b 3
    | 1, 0 =>  b 1 | 1, 1 => -b 0 | 1, 2 => -b 3 | 1, 3 =>  b 2
    | 2, 0 =>  b 2 | 2, 1 =>  b 3 | 2, 2 => -b 0 | 2, 3 => -b 1
    | 3, 0 =>  b 3 | 3, 1 => -b 2 | 3, 2 =>  b 1 | 3, 3 => -b 0

/-- **Remark 26.2.2.** Matrix form of Euler's four-square identity:
`∑ k, (x ᵥ* eulerFourMatrix y) k ^ 2 = (∑ i, x i ^ 2) * (∑ j, y j ^ 2)`. -/
theorem eulerFourMatrix_norm_sq {R : Type*} [CommRing R] (x y : Fin 4 → R) :
    ∑ k : Fin 4, (Matrix.vecMul x (eulerFourMatrix y) k) ^ 2 =
      (∑ i : Fin 4, x i ^ 2) * (∑ j : Fin 4, y j ^ 2) := by
  simp only [Fin.sum_univ_four, Matrix.vecMul, dotProduct, eulerFourMatrix, Matrix.of_apply]
  ring

/-! ## §26.3 The Lagrange four-square theorem -/

/-- A natural number `n` is a sum of four integer squares. -/
def IsSumFourSq (n : ℕ) : Prop :=
  ∃ a b c d : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2

lemma isSumFourSq_mul {m n : ℕ} (hm : IsSumFourSq m) (hn : IsSumFourSq n) :
    IsSumFourSq (m * n) := by
  rcases hm with ⟨x₀, x₁, x₂, x₃, hx⟩
  rcases hn with ⟨y₀, y₁, y₂, y₃, hy⟩
  refine ⟨x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃,
          x₀ * y₁ - x₁ * y₀ + x₂ * y₃ - x₃ * y₂,
          x₀ * y₂ - x₁ * y₃ - x₂ * y₀ + x₃ * y₁,
          x₀ * y₃ + x₁ * y₂ - x₂ * y₁ - x₃ * y₀, ?_⟩
  push_cast
  rw [hx, hy]
  exact euler_four_square_identity x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃

/-- For any odd prime `p`, there exist `a, b` with `0 < a^2 + b^2 + 1 < p^2`
and `p ∣ (a^2 + b^2 + 1)`. -/
private lemma exists_sq_add_sq_add_one_dvd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ IsSumFourSq (p * k) := by
  have : Fact p.Prime := ⟨hp⟩
  set h : ℕ := (p - 1) / 2
  have h2 : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    omega
  let f : Fin (h + 1) → ZMod p := fun i => ((i.1 : ℕ) : ZMod p) ^ 2
  let g : Fin (h + 1) → ZMod p := fun j => -((j.1 : ℕ) : ZMod p) ^ 2 - 1
  have hf_inj : Function.Injective f := by
    intro i j hij
    have haux : ∀ a b : Fin (h + 1), a.1 ≤ b.1 → f a = f b → a = b := by
      intro a b hab hfab
      have hcast : (((b.1 - a.1) * (b.1 + a.1) : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_mul, Nat.cast_sub hab, Nat.cast_add]
        have hsub : ((b.1 : ℕ) : ZMod p) ^ 2 - ((a.1 : ℕ) : ZMod p) ^ 2 = 0 :=
          sub_eq_zero.mpr hfab.symm
        rw [← hsub]; ring
      have hdvd : p ∣ (b.1 - a.1) * (b.1 + a.1) :=
        (ZMod.natCast_eq_zero_iff _ p).mp hcast
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have : b.1 - a.1 = 0 := Nat.eq_zero_of_dvd_of_lt h1 (by omega)
        exact Fin.ext (by omega)
      · have : b.1 + a.1 = 0 := Nat.eq_zero_of_dvd_of_lt h2 (by omega)
        exact Fin.ext (by omega)
    rcases le_total i.1 j.1 with hle | hle
    · exact haux i j hle hij
    · exact (haux j i hle hij.symm).symm
  have hg_inj : Function.Injective g := by
    intro i j hij
    apply hf_inj
    dsimp only [f, g] at hij ⊢
    exact neg_inj.mp (sub_left_inj.mp hij)
  let A : Finset (ZMod p) := Finset.univ.image f
  let B : Finset (ZMod p) := Finset.univ.image g
  have hA : A.card = h + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hB : B.card = h + 1 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hinter : (A ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard : (A ∪ B).card = p + 1 := by
      rw [Finset.card_union_of_disjoint hdisj, hA, hB]; omega
    have hle : (A ∪ B).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card p] at hle
    omega
  rcases hinter with ⟨z, hz⟩
  rw [Finset.mem_inter] at hz
  rcases Finset.mem_image.mp hz.1 with ⟨i, -, hi⟩
  rcases Finset.mem_image.mp hz.2 with ⟨j, -, hj⟩
  have hsum0 : ((i.1 ^ 2 + j.1 ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    have hfg : ((i.1 : ℕ) : ZMod p) ^ 2 = -((j.1 : ℕ) : ZMod p) ^ 2 - 1 := hi.trans hj.symm
    rw [hfg]; ring
  rcases (ZMod.natCast_eq_zero_iff (i.1 ^ 2 + j.1 ^ 2 + 1) p).mp hsum0 with ⟨k, hk⟩
  refine ⟨k, ?_, ?_, (i.1 : ℤ), (j.1 : ℤ), 1, 0, ?_⟩
  · by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  · have hlt : i.1 ^ 2 + j.1 ^ 2 + 1 < p * p := by
      have hi' : i.1 ≤ h := by omega
      have hj' : j.1 ≤ h := by omega
      have hsq : i.1 ^ 2 + j.1 ^ 2 ≤ 2 * h ^ 2 := by nlinarith
      nlinarith
    nlinarith
  · exact_mod_cast hk.symm

/-- **Theorem 26.3.1 (Lagrange's four-square theorem, 1770).**
Every natural number is a sum of four integer squares. -/
theorem lagrange_four_squares (n : ℕ) : IsSumFourSq n := by
  induction n using Nat.strongRecOn with
  | ind p ih =>
    by_cases hp5 : p < 5
    · match p with
      | 0 => exact ⟨0, 0, 0, 0, by norm_num⟩
      | 1 => exact ⟨1, 0, 0, 0, by norm_num⟩
      | 2 => exact ⟨1, 1, 0, 0, by norm_num⟩
      | 3 => exact ⟨1, 1, 1, 0, by norm_num⟩
      | 4 => exact ⟨2, 0, 0, 0, by norm_num⟩
      | _ + 5 => omega
    · by_cases hprime : p.Prime
      · have hex : ∃ m : ℕ, 0 < m ∧ m < p ∧ IsSumFourSq (p * m) :=
          exists_sq_add_sq_add_one_dvd hprime (by omega)
        classical
        set m := Nat.find hex
        have hm_spec : 0 < m ∧ m < p ∧ IsSumFourSq (p * m) := Nat.find_spec hex
        have hm_pos : 0 < m := hm_spec.1
        have hm_lt : m < p := hm_spec.2.1
        rcases hm_spec.2.2 with ⟨x₀, x₁, x₂, x₃, hx⟩
        by_cases hm1 : m = 1
        · rw [hm1, mul_one] at hx
          exact ⟨x₀, x₁, x₂, x₃, hx⟩
        · exfalso
          have hm_gt1 : 1 < m := by omega
          have hm_zpos : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
          rcases exists_centered_rep hm_pos x₀ with ⟨y₀, ⟨q₀, hq₀⟩, hy₀_lo, hy₀_hi⟩
          rcases exists_centered_rep hm_pos x₁ with ⟨y₁, ⟨q₁, hq₁⟩, hy₁_lo, hy₁_hi⟩
          rcases exists_centered_rep hm_pos x₂ with ⟨y₂, ⟨q₂, hq₂⟩, hy₂_lo, hy₂_hi⟩
          rcases exists_centered_rep hm_pos x₃ with ⟨y₃, ⟨q₃, hq₃⟩, hy₃_lo, hy₃_hi⟩
          have hx₀ : x₀ = y₀ + m * q₀ := by linarith
          have hx₁ : x₁ = y₁ + m * q₁ := by linarith
          have hx₂ : x₂ = y₂ + m * q₂ := by linarith
          have hx₃ : x₃ = y₃ + m * q₃ := by linarith
          have hdvd_y : (m : ℤ) ∣ (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) := by
            have hdiff : (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) -
                (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) =
                (m : ℤ) * (2 * (y₀ * q₀ + y₁ * q₁ + y₂ * q₂ + y₃ * q₃) +
                  (m : ℤ) * (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2)) := by
              rw [hx₀, hx₁, hx₂, hx₃]; ring
            have hpm : (m : ℤ) ∣ (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) :=
              ⟨p, by rw [← hx]; push_cast; ring⟩
            rcases hpm with ⟨a, ha⟩
            exact ⟨a - (2 * (y₀ * q₀ + y₁ * q₁ + y₂ * q₂ + y₃ * q₃) +
              (m : ℤ) * (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2)), by linarith⟩
          rcases hdvd_y with ⟨r, hr⟩
          have hy_le : y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 ≤ (m : ℤ) ^ 2 := by
            have h0 : 4 * y₀ ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
            have h1 : 4 * y₁ ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
            have h2 : 4 * y₂ ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
            have h3 : 4 * y₃ ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
            linarith
          have hr_nonneg : 0 ≤ r := by nlinarith
          have hr_ne0 : r ≠ 0 := by
            intro hr0
            rw [hr0, mul_zero] at hr
            have h0 : 0 ≤ y₀ ^ 2 := sq_nonneg y₀
            have h1 : 0 ≤ y₁ ^ 2 := sq_nonneg y₁
            have h2 : 0 ≤ y₂ ^ 2 := sq_nonneg y₂
            have h3 : 0 ≤ y₃ ^ 2 := sq_nonneg y₃
            have hy0 : y₀ = 0 := sq_eq_zero_iff.mp (by linarith)
            have hy1 : y₁ = 0 := sq_eq_zero_iff.mp (by linarith)
            have hy2 : y₂ = 0 := sq_eq_zero_iff.mp (by linarith)
            have hy3 : y₃ = 0 := sq_eq_zero_iff.mp (by linarith)
            rw [hy0, zero_add] at hx₀
            rw [hy1, zero_add] at hx₁
            rw [hy2, zero_add] at hx₂
            rw [hy3, zero_add] at hx₃
            have hpm : (p : ℤ) * m = (m : ℤ) * ((m : ℤ) * (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2)) := by
              have : ((p * m : ℕ) : ℤ) = (p : ℤ) * m := by push_cast; rfl
              rw [← this, hx, hx₀, hx₁, hx₂, hx₃]; ring
            have hp_dvd : (m : ℤ) ∣ (p : ℤ) :=
              ⟨q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2, mul_left_cancel₀ (ne_of_gt hm_zpos) (by linarith)⟩
            have hdvd_nat : m ∣ p := Int.natCast_dvd_natCast.mp hp_dvd
            rcases hprime.eq_one_or_self_of_dvd m hdvd_nat with h | h <;> omega
          have hr_lt : r < m := by
            by_contra hge
            push Not at hge
            have hle_sq : ∀ y : ℤ, -(m : ℤ) < 2 * y → 2 * y ≤ m → 4 * y ^ 2 ≤ (m : ℤ) ^ 2 := by
              intro y hlo hhi
              have hprod : 0 ≤ ((m : ℤ) - 2 * y) * ((m : ℤ) + 2 * y) :=
                mul_nonneg (by linarith) (by linarith)
              have hid : ((m : ℤ) - 2 * y) * ((m : ℤ) + 2 * y) = (m : ℤ) ^ 2 - 4 * y ^ 2 := by ring
              linarith
            have heq_two : ∀ y : ℤ, -(m : ℤ) < 2 * y → 4 * y ^ 2 = (m : ℤ) ^ 2 → 2 * y = m := by
              intro y hlo hsq
              have hprod : ((m : ℤ) - 2 * y) * ((m : ℤ) + 2 * y) = 0 := by
                have hid : ((m : ℤ) - 2 * y) * ((m : ℤ) + 2 * y) = (m : ℤ) ^ 2 - 4 * y ^ 2 := by
                  ring
                linarith
              rcases mul_eq_zero.mp hprod with h | h <;> linarith
            have hm2_le : (m : ℤ) ^ 2 ≤ (m : ℤ) * r := by
              rw [sq]
              exact mul_le_mul_of_nonneg_left hge (le_of_lt hm_zpos)
            have hsum_eq : y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = (m : ℤ) ^ 2 := by linarith
            have hle0 := hle_sq y₀ hy₀_lo hy₀_hi
            have hle1 := hle_sq y₁ hy₁_lo hy₁_hi
            have hle2 := hle_sq y₂ hy₂_lo hy₂_hi
            have hle3 := hle_sq y₃ hy₃_lo hy₃_hi
            have hy0 : 2 * y₀ = m := heq_two y₀ hy₀_lo (by linarith)
            have hy1 : 2 * y₁ = m := heq_two y₁ hy₁_lo (by linarith)
            have hy2 : 2 * y₂ = m := heq_two y₂ hy₂_lo (by linarith)
            have hy3 : 2 * y₃ = m := heq_two y₃ hy₃_lo (by linarith)
            have h4pm : 4 * ((p : ℤ) * m) =
                4 * (m : ℤ) * ((m : ℤ) * (1 + (q₀ + q₀ ^ 2) + (q₁ + q₁ ^ 2) +
                  (q₂ + q₂ ^ 2) + (q₃ + q₃ ^ 2))) := by
              have hpm' : ((p * m : ℕ) : ℤ) = (p : ℤ) * m := by push_cast; rfl
              have h2x0 : 2 * x₀ = (m : ℤ) * (1 + 2 * q₀) := by linarith
              have h2x1 : 2 * x₁ = (m : ℤ) * (1 + 2 * q₁) := by linarith
              have h2x2 : 2 * x₂ = (m : ℤ) * (1 + 2 * q₂) := by linarith
              have h2x3 : 2 * x₃ = (m : ℤ) * (1 + 2 * q₃) := by linarith
              calc 4 * ((p : ℤ) * m)
                  = (2 * x₀) ^ 2 + (2 * x₁) ^ 2 + (2 * x₂) ^ 2 + (2 * x₃) ^ 2 := by
                      rw [← hpm', hx]; ring
                _ = ((m : ℤ) * (1 + 2 * q₀)) ^ 2 + ((m : ℤ) * (1 + 2 * q₁)) ^ 2 +
                    ((m : ℤ) * (1 + 2 * q₂)) ^ 2 + ((m : ℤ) * (1 + 2 * q₃)) ^ 2 := by
                      rw [h2x0, h2x1, h2x2, h2x3]
                _ = 4 * (m : ℤ) * ((m : ℤ) * (1 + (q₀ + q₀ ^ 2) + (q₁ + q₁ ^ 2) +
                      (q₂ + q₂ ^ 2) + (q₃ + q₃ ^ 2))) := by ring
            have hp_eq : (p : ℤ) = (m : ℤ) * (1 + (q₀ + q₀ ^ 2) + (q₁ + q₁ ^ 2) +
                (q₂ + q₂ ^ 2) + (q₃ + q₃ ^ 2)) :=
              mul_left_cancel₀ (by positivity : (4 * (m : ℤ)) ≠ 0) (by linarith)
            have hdvd_nat : m ∣ p := Int.natCast_dvd_natCast.mp ⟨_, hp_eq⟩
            rcases hprime.eq_one_or_self_of_dvd m hdvd_nat with h | h <;> omega
          set z₀ : ℤ := x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃
          set z₁ : ℤ := x₀ * y₁ - x₁ * y₀ + x₂ * y₃ - x₃ * y₂
          set z₂ : ℤ := x₀ * y₂ - x₁ * y₃ - x₂ * y₀ + x₃ * y₁
          set z₃ : ℤ := x₀ * y₃ + x₁ * y₂ - x₂ * y₁ - x₃ * y₀
          have hz₀_dvd : (m : ℤ) ∣ z₀ := by
            have : z₀ = (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) -
                (m : ℤ) * (x₀ * q₀ + x₁ * q₁ + x₂ * q₂ + x₃ * q₃) := by
              dsimp only [z₀]
              rw [hx₀, hx₁, hx₂, hx₃]
              ring
            rw [this, ← hx]
            exact ⟨(p : ℤ) - (x₀ * q₀ + x₁ * q₁ + x₂ * q₂ + x₃ * q₃), by push_cast; ring⟩
          have hz₁_dvd : (m : ℤ) ∣ z₁ := by
            refine ⟨q₀ * y₁ - q₁ * y₀ + q₂ * y₃ - q₃ * y₂, ?_⟩
            dsimp only [z₁]; rw [hx₀, hx₁, hx₂, hx₃]; ring
          have hz₂_dvd : (m : ℤ) ∣ z₂ := by
            refine ⟨q₀ * y₂ - q₁ * y₃ - q₂ * y₀ + q₃ * y₁, ?_⟩
            dsimp only [z₂]; rw [hx₀, hx₁, hx₂, hx₃]; ring
          have hz₃_dvd : (m : ℤ) ∣ z₃ := by
            refine ⟨q₀ * y₃ + q₁ * y₂ - q₂ * y₁ - q₃ * y₀, ?_⟩
            dsimp only [z₃]; rw [hx₀, hx₁, hx₂, hx₃]; ring
          rcases hz₀_dvd with ⟨w₀, hw₀⟩
          rcases hz₁_dvd with ⟨w₁, hw₁⟩
          rcases hz₂_dvd with ⟨w₂, hw₂⟩
          rcases hz₃_dvd with ⟨w₃, hw₃⟩
          have heuler := euler_four_square_identity x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃
          have hpmmr : (m : ℤ) ^ 2 * ((p : ℤ) * r) =
              (m : ℤ) ^ 2 * (w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) := by
            have h1 : ((p * m : ℕ) : ℤ) * ((m : ℤ) * r) =
                z₀ ^ 2 + z₁ ^ 2 + z₂ ^ 2 + z₃ ^ 2 := by
              rw [hx, ← hr]; exact heuler
            push_cast at h1
            rw [hw₀, hw₁, hw₂, hw₃] at h1
            linarith
          have hpr : (p : ℤ) * r = w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2 :=
            mul_left_cancel₀ (pow_ne_zero 2 (ne_of_gt hm_zpos)) hpmmr
          have hr_nat_pos : 0 < r.toNat := by omega
          have hr_nat_lt : r.toNat < m := by omega
          have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
          exact Nat.find_min hex hr_nat_lt
            ⟨hr_nat_pos, lt_trans hr_nat_lt hm_lt, w₀, w₁, w₂, w₃, by
              push_cast; rw [hr_cast]; exact hpr⟩
      · have hex : ∃ a, 1 < a ∧ a < p ∧ a ∣ p := by
          have h1 : p ≠ 1 := by omega
          rcases Nat.exists_dvd_of_not_prime2 (by omega) hprime with ⟨a, ha_dvd, ha1, hap⟩
          exact ⟨a, by omega, hap, ha_dvd⟩
        rcases hex with ⟨a, ha1, hap, ⟨b, rfl⟩⟩
        have hb : b < a * b := by nlinarith
        exact isSumFourSq_mul (ih a hap) (ih b hb)

end Liner
