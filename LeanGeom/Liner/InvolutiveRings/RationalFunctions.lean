import LeanGeom.Liner.InvolutiveRings.Classification
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Cayley-Dickson Process over Fields of Rational Functions (§31.6)

This file formalizes Lemmas 31.6.1–31.6.3, Claim 31.6.5, and the constructions of a complex
field `C`, a quaternion corps `Q`, an octonion algebra `O`, and a non-alternative flexible
division involutive algebra (sedenion algebra) `S` over the rational function field
`F(x₁, x₂, x₃, x₄)` of an arbitrary field `F`.

We model `F[x₁, x₂, x₃, x₄]` as the iterated univariate polynomial ring
`Poly4 F = Polynomial (Polynomial (Polynomial (Polynomial F)))` and `F(x₁, x₂, x₃, x₄)` as
`RatFunc4 F = FractionRing (Poly4 F)`.

## Main Definitions
- `Liner.RatFunc.Poly1`, `Poly2`, `Poly3`, `Poly4`, `RatFunc4`
- `Liner.RatFunc.complexField` (§31.6.1)
- `Liner.RatFunc.quaternionCorps` (§31.6.2)
- `Liner.RatFunc.octonionAlgebra` (§31.6.3)
- `Liner.RatFunc.sedenionAlgebra` (§31.6.4)

## Main Results
- `Liner.RatFunc.pfister1_eq_zero`, `pfister2_eq_zero`, `pfister3_eq_zero` (Lem 31.6.1)
- `Liner.RatFunc.pfister1_sub_x2_ne_zero`, `pfister2_sub_x3_ne_zero`,
  `pfister3_sub_x4_ne_zero` (Lem 31.6.2)
- `Liner.RatFunc.x2_ne_pfister1`, `x3_ne_pfister2`, `eps_x4_ne_pfister3` (Lem 31.6.3)
- `Liner.RatFunc.complexField_isComplexField` (§31.6.1, Claim 31.6.5)
- `Liner.RatFunc.quaternionCorps_isQuaternionCorps` (§31.6.2)
- `Liner.RatFunc.octonionAlgebra_isOctonionAlgebra` (§31.6.3)
- `Liner.RatFunc.sedenionAlgebra_props` (§31.6.4)
-/

namespace Liner

namespace RatFunc

universe u

open Polynomial

/-! ### Univariate polynomial coefficient helpers -/

section PolyHelpers

variable {D : Type u} [CommRing D]

private lemma coeff_mul_two_mul_add_one {p q : D[X]} {l : ℕ}
    (hp : p.natDegree ≤ l) (hq : q.natDegree ≤ l) :
    (p * q).coeff (2 * l + 1) = 0 := by
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  exact lt_of_le_of_lt (Polynomial.natDegree_mul_le) (by omega)

private lemma coeff_mul_two_mul {p q : D[X]} {l : ℕ}
    (hp : p.natDegree ≤ l) (hq : q.natDegree ≤ l) :
    (p * q).coeff (2 * l) = p.coeff l * q.coeff l := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (l, l)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hlt : l < i ∨ l < j := by
      by_contra h
      push Not at h
      have hi : i = l := by omega
      have hj : j = l := by omega
      exact hne (Prod.ext hi hj)
    rcases hlt with hi | hj
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]
  · intro h
    exfalso
    exact h (Finset.mem_antidiagonal.mpr (by omega))

private lemma coeff_X_mul_sq_two_mul_add_one {p : D[X]} {l : ℕ} (hp : p.natDegree ≤ l) :
    (X * (p * p)).coeff (2 * l + 1) = p.coeff l * p.coeff l := by
  rw [Polynomial.coeff_X_mul, coeff_mul_two_mul hp hp]

private lemma coeff_X_mul_mul_two_mul_of_coeff_zero {p q : D[X]} {l : ℕ}
    (hp : p.natDegree ≤ l) (hq : q.natDegree ≤ l)
    (hp0 : p.coeff l = 0) (hq0 : q.coeff l = 0) :
    (X * (p * q)).coeff (2 * l) = 0 := by
  cases l with
  | zero => exact Polynomial.coeff_X_mul_zero (p * q)
  | succ k =>
    have hpk : p.natDegree ≤ k := by
      by_contra h
      push Not at h
      have heq : p.natDegree = k + 1 := by omega
      have h0 : p.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq]; exact hp0
      have hpz : p = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      rw [hpz, Polynomial.natDegree_zero] at heq
      omega
    have hqk : q.natDegree ≤ k := by
      by_contra h
      push Not at h
      have heq : q.natDegree = k + 1 := by omega
      have h0 : q.leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq]; exact hq0
      have hqz : q = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
      rw [hqz, Polynomial.natDegree_zero] at heq
      omega
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by omega, Polynomial.coeff_X_mul]
    exact coeff_mul_two_mul_add_one hpk hqk

private lemma coeff_natDegree_ne_zero {p : D[X]} (hp : p ≠ 0) :
    p.coeff p.natDegree ≠ 0 :=
  fun h => hp (Polynomial.leadingCoeff_eq_zero.mp h)

end PolyHelpers

/-! ### Iterated polynomial rings `F[x₁, x₂, x₃, x₄]` and rational functions `F(x₁, x₂, x₃, x₄)` -/

noncomputable section Rings

variable (F : Type u) [Field F]

abbrev Poly1 := F[X]
abbrev Poly2 := (Poly1 F)[X]
abbrev Poly3 := (Poly2 F)[X]
abbrev Poly4 := (Poly3 F)[X]
abbrev RatFunc4 := FractionRing (Poly4 F)

/-- Embedding `F → Poly1 F`. -/
abbrev emb01 (c : F) : Poly1 F := C c
/-- Embedding `Poly1 F → Poly2 F`. -/
abbrev emb12 (p : Poly1 F) : Poly2 F := C p
/-- Embedding `Poly2 F → Poly3 F`. -/
abbrev emb23 (p : Poly2 F) : Poly3 F := C p
/-- Embedding `Poly3 F → Poly4 F`. -/
abbrev emb34 (p : Poly3 F) : Poly4 F := C p

/-- Indeterminate `x₁` in `Poly1 F`, `Poly2 F`, `Poly3 F`, `Poly4 F`. -/
def x1_1 : Poly1 F := X
def x1_2 : Poly2 F := C (x1_1 F)
def x1_3 : Poly3 F := C (x1_2 F)
def x1_4 : Poly4 F := C (x1_3 F)

/-- Indeterminate `x₂` in `Poly2 F`, `Poly3 F`, `Poly4 F`. -/
def x2_2 : Poly2 F := X
def x2_3 : Poly3 F := C (x2_2 F)
def x2_4 : Poly4 F := C (x2_3 F)

/-- Indeterminate `x₃` in `Poly3 F`, `Poly4 F`. -/
def x3_3 : Poly3 F := X
def x3_4 : Poly4 F := C (x3_3 F)

/-- Indeterminate `x₄` in `Poly4 F`. -/
def x4_4 : Poly4 F := X

/-- Indeterminates `x₁, x₂, x₃, x₄` in `RatFunc4 F`. -/
noncomputable def rx1 : RatFunc4 F := algebraMap (Poly4 F) (RatFunc4 F) (x1_4 F)
noncomputable def rx2 : RatFunc4 F := algebraMap (Poly4 F) (RatFunc4 F) (x2_4 F)
noncomputable def rx3 : RatFunc4 F := algebraMap (Poly4 F) (RatFunc4 F) (x3_4 F)
noncomputable def rx4 : RatFunc4 F := algebraMap (Poly4 F) (RatFunc4 F) (x4_4 F)

/-- Embedding `F → RatFunc4 F`. -/
noncomputable def rC (c : F) : RatFunc4 F :=
  algebraMap (Poly4 F) (RatFunc4 F) (C (C (C (C c))))

end Rings

/-! ### Lemma 31.6.1: Anisotropy of Pfister forms over `Poly1`, `Poly2`, `Poly3`, `Poly4` -/

section Lemma3161

variable {F : Type u} [Field F]

/-- Lemma 31.6.1 (1) over `F[x₁]`: `a² + τab - x₁b² = 0 → a = b = 0`. -/
lemma pfister1_poly1_eq_zero (τ : F) {a b : Poly1 F}
    (h : a * a + C τ * a * b - X * (b * b) = 0) : a = 0 ∧ b = 0 := by
  by_contra hne
  let l := max a.natDegree b.natDegree
  have ha : a.natDegree ≤ l := le_max_left _ _
  have hb : b.natDegree ≤ l := le_max_right _ _
  have h1 := congrArg (fun p : Poly1 F => p.coeff (2 * l + 1)) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h1
  rw [coeff_mul_two_mul_add_one ha ha, coeff_mul_two_mul_add_one ha hb, mul_zero, add_zero,
    zero_sub, neg_eq_zero, coeff_X_mul_sq_two_mul_add_one hb] at h1
  have hbl : b.coeff l = 0 := mul_self_eq_zero.mp h1
  have h2 := congrArg (fun p : Poly1 F => p.coeff (2 * l)) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, hbl, mul_zero, mul_zero, add_zero,
    coeff_X_mul_mul_two_mul_of_coeff_zero hb hb hbl hbl, sub_zero] at h2
  have hal : a.coeff l = 0 := mul_self_eq_zero.mp h2
  rcases le_total a.natDegree b.natDegree with hab | hba
  · have hl : l = b.natDegree := max_eq_right hab
    have hb0 : b = 0 :=
      Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, ← hl]; exact hbl)
    have ha0 : a = 0 := by
      have : a.natDegree = 0 := by rw [hb0, Polynomial.natDegree_zero] at hab; omega
      have h0 : l = 0 := by rw [hl, hb0, Polynomial.natDegree_zero]
      exact Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, this, ← h0]; exact hal)
    exact hne ⟨ha0, hb0⟩
  · have hl : l = a.natDegree := max_eq_left hba
    have ha0 : a = 0 :=
      Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, ← hl]; exact hal)
    have hb0 : b = 0 := by
      have : b.natDegree = 0 := by rw [ha0, Polynomial.natDegree_zero] at hba; omega
      have h0 : l = 0 := by rw [hl, ha0, Polynomial.natDegree_zero]
      exact Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, this, ← h0]; exact hbl)
    exact hne ⟨ha0, hb0⟩

/-- Lifting `a² + τab - x₁b² = 0 → a = b = 0` to `D[X]` for any `D` where it holds. -/
private lemma pfister1_lift {D : Type u} [CommRing D] [IsDomain D] (τ x1 : D)
    (hD : ∀ a b : D, a * a + τ * a * b - x1 * (b * b) = 0 → a = 0 ∧ b = 0)
    {a b : D[X]} (h : a * a + C τ * a * b - C x1 * (b * b) = 0) : a = 0 ∧ b = 0 := by
  by_contra hne
  let l := max a.natDegree b.natDegree
  have ha : a.natDegree ≤ l := le_max_left _ _
  have hb : b.natDegree ≤ l := le_max_right _ _
  have h2 := congrArg (fun p : D[X] => p.coeff (2 * l)) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, coeff_mul_two_mul hb hb] at h2
  have hcoeff : a.coeff l * a.coeff l + τ * (a.coeff l * b.coeff l) -
      x1 * (b.coeff l * b.coeff l) = 0 := h2
  rw [← mul_assoc] at hcoeff
  obtain ⟨hal, hbl⟩ := hD (a.coeff l) (b.coeff l) hcoeff
  rcases le_total a.natDegree b.natDegree with hab | hba
  · have hl : l = b.natDegree := max_eq_right hab
    have hb0 : b = 0 :=
      Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, ← hl]; exact hbl)
    have ha0 : a = 0 := by
      have : a.natDegree = 0 := by rw [hb0, Polynomial.natDegree_zero] at hab; omega
      have h0 : l = 0 := by rw [hl, hb0, Polynomial.natDegree_zero]
      exact Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, this, ← h0]; exact hal)
    exact hne ⟨ha0, hb0⟩
  · have hl : l = a.natDegree := max_eq_left hba
    have ha0 : a = 0 :=
      Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, ← hl]; exact hal)
    have hb0 : b = 0 := by
      have : b.natDegree = 0 := by rw [ha0, Polynomial.natDegree_zero] at hba; omega
      have h0 : l = 0 := by rw [hl, ha0, Polynomial.natDegree_zero]
      exact Polynomial.leadingCoeff_eq_zero.mp
        (by rw [Polynomial.leadingCoeff, this, ← h0]; exact hbl)
    exact hne ⟨ha0, hb0⟩

lemma pfister1_poly2_eq_zero (τ : F) {a b : Poly2 F}
    (h : a * a + C (C τ) * a * b - x1_2 F * (b * b) = 0) : a = 0 ∧ b = 0 :=
  pfister1_lift (C τ) (x1_1 F) (fun _ _ h0 => pfister1_poly1_eq_zero τ h0) h

lemma pfister1_poly3_eq_zero (τ : F) {a b : Poly3 F}
    (h : a * a + C (C (C τ)) * a * b - x1_3 F * (b * b) = 0) : a = 0 ∧ b = 0 :=
  pfister1_lift (C (C τ)) (x1_2 F) (fun _ _ h0 => pfister1_poly2_eq_zero τ h0) h

/-- Lemma 31.6.1 (1) over `Poly4 F`. -/
lemma pfister1_eq_zero (τ : F) {a b : Poly4 F}
    (h : a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b) = 0) : a = 0 ∧ b = 0 :=
  pfister1_lift (C (C (C τ))) (x1_3 F) (fun _ _ h0 => pfister1_poly3_eq_zero τ h0) h

/-- Generic doubling step: if a 2-variable form `Q` is anisotropic over `D`, then
`Q(a, b) - X * Q(c, d)` is anisotropic over `D[X]`. -/
private lemma pfister_double_aniso {D : Type u} [CommRing D] [IsDomain D] (τ x1 : D)
    (hD : ∀ a b : D, a * a + τ * a * b - x1 * (b * b) = 0 → a = 0 ∧ b = 0)
    {a b c d : D[X]}
    (h : (a * a + C τ * a * b - C x1 * (b * b)) -
      X * (c * c + C τ * c * d - C x1 * (d * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_contra hne
  let l := max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree)
  have ha : a.natDegree ≤ l := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.natDegree ≤ l := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.natDegree ≤ l := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : d.natDegree ≤ l := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 := congrArg (fun p : D[X] => p.coeff (2 * l + 1)) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at h1
  rw [coeff_mul_two_mul_add_one ha ha, coeff_mul_two_mul_add_one ha hb,
    coeff_mul_two_mul_add_one hb hb, mul_zero, mul_zero, add_zero, sub_zero, zero_sub,
    neg_eq_zero, coeff_mul_two_mul hc hc, coeff_mul_two_mul hc hd,
    coeff_mul_two_mul hd hd, ← mul_assoc] at h1
  obtain ⟨hcl, hdl⟩ := hD (c.coeff l) (d.coeff l) h1
  have h2 := congrArg (fun p : D[X] => p.coeff (2 * l)) h
  have hXcd : (X * (c * c + C τ * c * d - C x1 * (d * d))).coeff (2 * l) = 0 := by
    have hsplit : X * (c * c + C τ * c * d - C x1 * (d * d)) =
        X * (c * c) + C τ * (X * (c * d)) - C x1 * (X * (d * d)) := by ring
    rw [hsplit]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [coeff_X_mul_mul_two_mul_of_coeff_zero hc hc hcl hcl,
      coeff_X_mul_mul_two_mul_of_coeff_zero hc hd hcl hdl,
      coeff_X_mul_mul_two_mul_of_coeff_zero hd hd hdl hdl, mul_zero, mul_zero, add_zero, sub_zero]
  rw [Polynomial.coeff_sub, hXcd, sub_zero] at h2
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, coeff_mul_two_mul hb hb, ← mul_assoc] at h2
  obtain ⟨hal, hbl⟩ := hD (a.coeff l) (b.coeff l) h2
  have hzero : ∀ p : D[X], p.natDegree ≤ l → p.coeff l = 0 → l = p.natDegree → p = 0 :=
    fun p _ hpl hl => Polynomial.leadingCoeff_eq_zero.mp
      (by rw [Polynomial.leadingCoeff, ← hl]; exact hpl)
  have hall : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    have h0 : l = 0 := by
      by_contra hl0
      have hmax : l = a.natDegree ∨ l = b.natDegree ∨ l = c.natDegree ∨ l = d.natDegree := by
        simp only [l]; omega
      rcases hmax with h | h | h | h
      · have := hzero a ha hal h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
      · have := hzero b hb hbl h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
      · have := hzero c hc hcl h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
      · have := hzero d hd hdl h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hzero a ha hal (by omega)
    · exact hzero b hb hbl (by omega)
    · exact hzero c hc hcl (by omega)
    · exact hzero d hd hdl (by omega)
  exact hne hall

lemma pfister2_poly2_eq_zero (τ : F) {a b c d : Poly2 F}
    (h : (a * a + C (C τ) * a * b - x1_2 F * (b * b)) -
      x2_2 F * (c * c + C (C τ) * c * d - x1_2 F * (d * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  pfister_double_aniso (C τ) (x1_1 F) (fun _ _ h0 => pfister1_poly1_eq_zero τ h0) h

private lemma pfister2_lift {D : Type u} [CommRing D] [IsDomain D] (τ x1 x2 : D)
    (hD : ∀ a b c d : D,
      (a * a + τ * a * b - x1 * (b * b)) - x2 * (c * c + τ * c * d - x1 * (d * d)) = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
    {a b c d : D[X]}
    (h : (a * a + C τ * a * b - C x1 * (b * b)) -
      C x2 * (c * c + C τ * c * d - C x1 * (d * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  by_contra hne
  let l := max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree)
  have ha : a.natDegree ≤ l := le_trans (le_max_left _ _) (le_max_left _ _)
  have hb : b.natDegree ≤ l := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc : c.natDegree ≤ l := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd : d.natDegree ≤ l := le_trans (le_max_right _ _) (le_max_right _ _)
  have h2 := congrArg (fun p : D[X] => p.coeff (2 * l)) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, coeff_mul_two_mul hb hb,
    coeff_mul_two_mul hc hc, coeff_mul_two_mul hc hd, coeff_mul_two_mul hd hd,
    ← mul_assoc τ (a.coeff l), ← mul_assoc τ (c.coeff l)] at h2
  obtain ⟨hal, hbl, hcl, hdl⟩ := hD (a.coeff l) (b.coeff l) (c.coeff l) (d.coeff l) h2
  have hzero : ∀ p : D[X], p.natDegree ≤ l → p.coeff l = 0 → l = p.natDegree → p = 0 :=
    fun p _ hpl hl => Polynomial.leadingCoeff_eq_zero.mp
      (by rw [Polynomial.leadingCoeff, ← hl]; exact hpl)
  have h0 : l = 0 := by
    by_contra hl0
    have hmax : l = a.natDegree ∨ l = b.natDegree ∨ l = c.natDegree ∨ l = d.natDegree := by
      simp only [l]; omega
    rcases hmax with h | h | h | h
    · have := hzero a ha hal h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
    · have := hzero b hb hbl h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
    · have := hzero c hc hcl h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
    · have := hzero d hd hdl h; rw [this, Polynomial.natDegree_zero] at h; exact hl0 h
  exact hne ⟨hzero a ha hal (by omega), hzero b hb hbl (by omega),
    hzero c hc hcl (by omega), hzero d hd hdl (by omega)⟩

lemma pfister2_poly3_eq_zero (τ : F) {a b c d : Poly3 F}
    (h : (a * a + C (C (C τ)) * a * b - x1_3 F * (b * b)) -
      x2_3 F * (c * c + C (C (C τ)) * c * d - x1_3 F * (d * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  pfister2_lift (C (C τ)) (x1_2 F) (x2_2 F) (fun _ _ _ _ h0 => pfister2_poly2_eq_zero τ h0) h

/-- Lemma 31.6.1 (2) over `Poly4 F`. -/
lemma pfister2_eq_zero (τ : F) {a b c d : Poly4 F}
    (h : (a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) -
      x2_4 F * (c * c + C (C (C (C τ))) * c * d - x1_4 F * (d * d)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  pfister2_lift (C (C (C τ))) (x1_3 F) (x2_3 F) (fun _ _ _ _ h0 => pfister2_poly3_eq_zero τ h0) h

lemma pfister3_poly3_eq_zero (τ : F) {a b c d e f g h : Poly3 F}
    (h0 : ((a * a + C (C (C τ)) * a * b - x1_3 F * (b * b)) -
        x2_3 F * (c * c + C (C (C τ)) * c * d - x1_3 F * (d * d))) -
      x3_3 F * ((e * e + C (C (C τ)) * e * f - x1_3 F * (f * f)) -
        x2_3 F * (g * g + C (C (C τ)) * g * h - x1_3 F * (h * h))) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  by_contra hne
  let l1 := max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree)
  let l2 := max (max e.natDegree f.natDegree) (max g.natDegree h.natDegree)
  let l := max l1 l2
  have ha : a.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hb : b.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hc : c.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hd : d.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have he : e.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hf : f.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hg : g.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hh : h.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have h1 := congrArg (fun p : Poly3 F => p.coeff (2 * l + 1)) h0
  simp only [x3_3, x2_3, x1_3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul] at h1
  rw [coeff_mul_two_mul_add_one ha ha, coeff_mul_two_mul_add_one ha hb,
    coeff_mul_two_mul_add_one hb hb, coeff_mul_two_mul_add_one hc hc,
    coeff_mul_two_mul_add_one hc hd, coeff_mul_two_mul_add_one hd hd,
    coeff_mul_two_mul he he, coeff_mul_two_mul he hf, coeff_mul_two_mul hf hf,
    coeff_mul_two_mul hg hg, coeff_mul_two_mul hg hh, coeff_mul_two_mul hh hh,
    ← mul_assoc (C (C τ)) (e.coeff l), ← mul_assoc (C (C τ)) (g.coeff l)] at h1
  simp only [mul_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at h1
  obtain ⟨hel, hfl, hgl, hhl⟩ := pfister2_poly2_eq_zero τ h1
  have h2 := congrArg (fun p : Poly3 F => p.coeff (2 * l)) h0
  have hXef : (x3_3 F * ((e * e + C (C (C τ)) * e * f - x1_3 F * (f * f)) -
      x2_3 F * (g * g + C (C (C τ)) * g * h - x1_3 F * (h * h)))).coeff (2 * l) = 0 := by
    have hsplit : x3_3 F * ((e * e + C (C (C τ)) * e * f - x1_3 F * (f * f)) -
        x2_3 F * (g * g + C (C (C τ)) * g * h - x1_3 F * (h * h))) =
        X * (e * e) + C (C (C τ)) * (X * (e * f)) - C (x1_2 F) * (X * (f * f)) -
        C (x2_2 F) * (X * (g * g) + C (C (C τ)) * (X * (g * h)) - C (x1_2 F) * (X * (h * h))) := by
      simp only [x3_3, x2_3, x1_3]; ring
    rw [hsplit]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [coeff_X_mul_mul_two_mul_of_coeff_zero he he hel hel,
      coeff_X_mul_mul_two_mul_of_coeff_zero he hf hel hfl,
      coeff_X_mul_mul_two_mul_of_coeff_zero hf hf hfl hfl,
      coeff_X_mul_mul_two_mul_of_coeff_zero hg hg hgl hgl,
      coeff_X_mul_mul_two_mul_of_coeff_zero hg hh hgl hhl,
      coeff_X_mul_mul_two_mul_of_coeff_zero hh hh hhl hhl]
    simp
  rw [Polynomial.coeff_sub, hXef, sub_zero] at h2
  simp only [x2_3, x1_3, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, coeff_mul_two_mul hb hb,
    coeff_mul_two_mul hc hc, coeff_mul_two_mul hc hd, coeff_mul_two_mul hd hd,
    ← mul_assoc (C (C τ)) (a.coeff l), ← mul_assoc (C (C τ)) (c.coeff l)] at h2
  obtain ⟨hal, hbl, hcl, hdl⟩ := pfister2_poly2_eq_zero τ h2
  have hzero : ∀ p : Poly3 F, p.natDegree ≤ l → p.coeff l = 0 → l = p.natDegree → p = 0 :=
    fun p _ hpl hl => Polynomial.leadingCoeff_eq_zero.mp
    (by rw [Polynomial.leadingCoeff, ← hl]; exact hpl)
  have h0l : l = 0 := by
    by_contra hl0
    have hmax : l = a.natDegree ∨ l = b.natDegree ∨ l = c.natDegree ∨ l = d.natDegree ∨
        l = e.natDegree ∨ l = f.natDegree ∨ l = g.natDegree ∨ l = h.natDegree := by
      simp only [l, l1, l2]; omega
    rcases hmax with h' | h' | h' | h' | h' | h' | h' | h'
    · have := hzero a ha hal h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero b hb hbl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero c hc hcl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero d hd hdl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero e he hel h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero f hf hfl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero g hg hgl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero h hh hhl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
  exact hne ⟨hzero a ha hal (by omega), hzero b hb hbl (by omega),
    hzero c hc hcl (by omega), hzero d hd hdl (by omega),
    hzero e he hel (by omega), hzero f hf hfl (by omega),
    hzero g hg hgl (by omega), hzero h hh hhl (by omega)⟩

/-- Lemma 31.6.1 (3) over `Poly4 F`. -/
lemma pfister3_eq_zero (τ : F) {a b c d e f g h : Poly4 F}
    (h0 : ((a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) -
        x2_4 F * (c * c + C (C (C (C τ))) * c * d - x1_4 F * (d * d))) -
      x3_4 F * ((e * e + C (C (C (C τ))) * e * f - x1_4 F * (f * f)) -
        x2_4 F * (g * g + C (C (C (C τ))) * g * h - x1_4 F * (h * h))) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 := by
  by_contra hne
  let l1 := max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree)
  let l2 := max (max e.natDegree f.natDegree) (max g.natDegree h.natDegree)
  let l := max l1 l2
  have ha : a.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hb : b.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hc : c.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hd : d.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have he : e.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hf : f.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hg : g.natDegree ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hh : h.natDegree ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have h2 := congrArg (fun p : Poly4 F => p.coeff (2 * l)) h0
  simp only [x3_4, x2_4, x1_4, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, coeff_mul_two_mul hb hb,
    coeff_mul_two_mul hc hc, coeff_mul_two_mul hc hd, coeff_mul_two_mul hd hd,
    coeff_mul_two_mul he he, coeff_mul_two_mul he hf, coeff_mul_two_mul hf hf,
    coeff_mul_two_mul hg hg, coeff_mul_two_mul hg hh, coeff_mul_two_mul hh hh,
    ← mul_assoc (C (C (C τ))) (a.coeff l), ← mul_assoc (C (C (C τ))) (c.coeff l),
    ← mul_assoc (C (C (C τ))) (e.coeff l), ← mul_assoc (C (C (C τ))) (g.coeff l)] at h2
  obtain ⟨hal, hbl, hcl, hdl, hel, hfl, hgl, hhl⟩ := pfister3_poly3_eq_zero τ h2
  have hzero : ∀ p : Poly4 F, p.natDegree ≤ l → p.coeff l = 0 → l = p.natDegree → p = 0 :=
    fun p _ hpl hl => Polynomial.leadingCoeff_eq_zero.mp
    (by rw [Polynomial.leadingCoeff, ← hl]; exact hpl)
  have h0l : l = 0 := by
    by_contra hl0
    have hmax : l = a.natDegree ∨ l = b.natDegree ∨ l = c.natDegree ∨ l = d.natDegree ∨
        l = e.natDegree ∨ l = f.natDegree ∨ l = g.natDegree ∨ l = h.natDegree := by
      simp only [l, l1, l2]; omega
    rcases hmax with h' | h' | h' | h' | h' | h' | h' | h'
    · have := hzero a ha hal h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero b hb hbl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero c hc hcl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero d hd hdl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero e he hel h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero f hf hfl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero g hg hgl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero h hh hhl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
  exact hne ⟨hzero a ha hal (by omega), hzero b hb hbl (by omega),
    hzero c hc hcl (by omega), hzero d hd hdl (by omega),
    hzero e he hel (by omega), hzero f hf hfl (by omega),
    hzero g hg hgl (by omega), hzero h hh hhl (by omega)⟩

end Lemma3161

/-! ### Lemma 31.6.2: Non-vanishing of Pfister forms minus `x₂q²`, `x₃q²`, `εx₄q²` -/

section Lemma3162

variable {F : Type u} [Field F]

/-- Lemma 31.6.2 (1): `a² + τab - x₁b² - x₂q² ≠ 0` when `q ≠ 0`. -/
lemma pfister1_sub_x2_ne_zero (τ : F) {a b q : Poly4 F} (hq : q ≠ 0) :
    (a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) - x2_4 F * (q * q) ≠ 0 := by
  intro h
  have h' : (a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) -
      x2_4 F * (q * q + C (C (C (C τ))) * q * 0 - x1_4 F * (0 * 0)) = 0 := by
    simpa only [mul_zero, add_zero, sub_zero] using h
  exact hq (pfister2_eq_zero τ h').2.2.1

/-- Lemma 31.6.2 (2): `P₂(a, b, c, d) - x₃q² ≠ 0` when `q ≠ 0`. -/
lemma pfister2_sub_x3_ne_zero (τ : F) {a b c d q : Poly4 F} (hq : q ≠ 0) :
    ((a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) -
      x2_4 F * (c * c + C (C (C (C τ))) * c * d - x1_4 F * (d * d))) -
    x3_4 F * (q * q) ≠ 0 := by
  intro h
  have h' : ((a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) -
        x2_4 F * (c * c + C (C (C (C τ))) * c * d - x1_4 F * (d * d))) -
      x3_4 F * ((q * q + C (C (C (C τ))) * q * 0 - x1_4 F * (0 * 0)) -
        x2_4 F * (0 * 0 + C (C (C (C τ))) * 0 * 0 - x1_4 F * (0 * 0))) = 0 := by
    simpa only [mul_zero, zero_mul, add_zero, sub_zero] using h
  exact hq (pfister3_eq_zero τ h').2.2.2.2.1

/-- Lemma 31.6.2 (3): `P₃(a..h) - εx₄q² ≠ 0` when `q ≠ 0` and `ε ∈ {-1, 1}`. -/
lemma pfister3_sub_x4_ne_zero (τ : F) {ε : F} (hε : ε = 1 ∨ ε = -1)
    {a b c d e f g h q : Poly4 F} (hq : q ≠ 0) :
    (((a * a + C (C (C (C τ))) * a * b - x1_4 F * (b * b)) -
        x2_4 F * (c * c + C (C (C (C τ))) * c * d - x1_4 F * (d * d))) -
      x3_4 F * ((e * e + C (C (C (C τ))) * e * f - x1_4 F * (f * f)) -
        x2_4 F * (g * g + C (C (C (C τ))) * g * h - x1_4 F * (h * h)))) -
    C (C (C (C ε))) * x4_4 F * (q * q) ≠ 0 := by
  intro h0
  let l1 := max (max a.natDegree b.natDegree) (max c.natDegree d.natDegree)
  let l2 := max (max e.natDegree f.natDegree) (max g.natDegree h.natDegree)
  let l := max (max l1 l2) q.natDegree
  have ha : a.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
    (le_max_left _ _)
  have hb : b.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
    (le_max_left _ _)
  have hc : c.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
    (le_max_left _ _)
  have hd : d.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
    (le_max_left _ _)
  have he : e.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
    (le_max_left _ _)
  have hf : f.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    (le_max_left _ _)
  have hg : g.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
    (le_max_left _ _)
  have hh : h.natDegree ≤ l :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
    (le_max_left _ _)
  have hql_le : q.natDegree ≤ l := le_max_right _ _
  have h1 := congrArg (fun p : Poly4 F => p.coeff (2 * l + 1)) h0
  simp only [x4_4, x3_4, x2_4, x1_4, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_zero, mul_assoc, Polynomial.coeff_C_mul] at h1
  rw [coeff_mul_two_mul_add_one ha ha, coeff_mul_two_mul_add_one ha hb,
    coeff_mul_two_mul_add_one hb hb, coeff_mul_two_mul_add_one hc hc,
    coeff_mul_two_mul_add_one hc hd, coeff_mul_two_mul_add_one hd hd,
    coeff_mul_two_mul_add_one he he, coeff_mul_two_mul_add_one he hf,
    coeff_mul_two_mul_add_one hf hf, coeff_mul_two_mul_add_one hg hg,
    coeff_mul_two_mul_add_one hg hh, coeff_mul_two_mul_add_one hh hh,
    coeff_X_mul_sq_two_mul_add_one hql_le] at h1
  simp only [mul_zero, add_zero, sub_zero, zero_sub, neg_eq_zero] at h1
  have hε0 : (C (C (C ε)) : Poly3 F) ≠ 0 := by
    rcases hε with rfl | rfl <;> simp
  have hql : q.coeff l = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hε0)
  have h2 := congrArg (fun p : Poly4 F => p.coeff (2 * l)) h0
  have hXq : (C (C (C (C ε))) * x4_4 F * (q * q)).coeff (2 * l) = 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, x4_4,
      coeff_X_mul_mul_two_mul_of_coeff_zero hql_le hql_le hql hql, mul_zero]
  rw [Polynomial.coeff_sub, hXq, sub_zero] at h2
  simp only [x3_4, x2_4, x1_4, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_zero,
    mul_assoc, Polynomial.coeff_C_mul] at h2
  rw [coeff_mul_two_mul ha ha, coeff_mul_two_mul ha hb, coeff_mul_two_mul hb hb,
    coeff_mul_two_mul hc hc, coeff_mul_two_mul hc hd, coeff_mul_two_mul hd hd,
    coeff_mul_two_mul he he, coeff_mul_two_mul he hf, coeff_mul_two_mul hf hf,
    coeff_mul_two_mul hg hg, coeff_mul_two_mul hg hh, coeff_mul_two_mul hh hh,
    ← mul_assoc (C (C (C τ))) (a.coeff l), ← mul_assoc (C (C (C τ))) (c.coeff l),
    ← mul_assoc (C (C (C τ))) (e.coeff l), ← mul_assoc (C (C (C τ))) (g.coeff l)] at h2
  obtain ⟨hal, hbl, hcl, hdl, hel, hfl, hgl, hhl⟩ := pfister3_poly3_eq_zero τ h2
  have hzero : ∀ p : Poly4 F, p.natDegree ≤ l → p.coeff l = 0 → l = p.natDegree → p = 0 :=
    fun p _ hpl hl => Polynomial.leadingCoeff_eq_zero.mp
    (by rw [Polynomial.leadingCoeff, ← hl]; exact hpl)
  have h0l : l = 0 := by
    by_contra hl0
    have hmax : l = a.natDegree ∨ l = b.natDegree ∨ l = c.natDegree ∨ l = d.natDegree ∨
        l = e.natDegree ∨ l = f.natDegree ∨ l = g.natDegree ∨ l = h.natDegree ∨
        l = q.natDegree := by
      simp only [l, l1, l2]; omega
    rcases hmax with h' | h' | h' | h' | h' | h' | h' | h' | h'
    · have := hzero a ha hal h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero b hb hbl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero c hc hcl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero d hd hdl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero e he hel h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero f hf hfl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero g hg hgl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero h hh hhl h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
    · have := hzero q hql_le hql h'; rw [this, Polynomial.natDegree_zero] at h'; exact hl0 h'
  exact hq (hzero q hql_le hql (by omega))

end Lemma3162

/-! ### Lemma 31.6.3: Non-representability in `F(x₁, x₂, x₃, x₄)` -/

section Lemma3163

variable {F : Type u} [Field F]

/-- Helper: represent a finite tuple of elements of `RatFunc4 F` with a common nonzero
denominator in `Poly4 F`. -/
private lemma common_denom {n : ℕ} (v : Fin n → RatFunc4 F) :
    ∃ (Q : Poly4 F) (A : Fin n → Poly4 F), Q ≠ 0 ∧
      ∀ i : Fin n, v i * algebraMap (Poly4 F) (RatFunc4 F) Q =
        algebraMap (Poly4 F) (RatFunc4 F) (A i) := by
  induction n with
  | zero => exact ⟨1, Fin.elim0, one_ne_zero, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨Q, A, hQ, hQA⟩ := ih (fun i => v i.castSucc)
    obtain ⟨⟨num, ⟨den, hden⟩⟩, hden_eq⟩ :=
      IsLocalization.surj (nonZeroDivisors (Poly4 F)) (v (Fin.last n))
    have hden0 : den ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hden
    refine ⟨Q * den, Fin.snoc (fun i => A i * den) (num * Q), mul_ne_zero hQ hden0, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, map_mul]
      calc v (Fin.last n) * (algebraMap (Poly4 F) (RatFunc4 F) Q *
            algebraMap (Poly4 F) (RatFunc4 F) den)
          = (v (Fin.last n) * algebraMap (Poly4 F) (RatFunc4 F) den) *
            algebraMap (Poly4 F) (RatFunc4 F) Q := by ring
        _ = algebraMap (Poly4 F) (RatFunc4 F) num * algebraMap (Poly4 F) (RatFunc4 F) Q := by
            rw [hden_eq]
    · intro j
      simp only [Fin.snoc_castSucc, map_mul]
      calc v j.castSucc * (algebraMap (Poly4 F) (RatFunc4 F) Q *
            algebraMap (Poly4 F) (RatFunc4 F) den)
          = (v j.castSucc * algebraMap (Poly4 F) (RatFunc4 F) Q) *
            algebraMap (Poly4 F) (RatFunc4 F) den := by ring
        _ = algebraMap (Poly4 F) (RatFunc4 F) (A j) * algebraMap (Poly4 F) (RatFunc4 F) den := by
            rw [hQA j]

/-- Claim 31.6.5 (rational function form): `a² + τab - x₁b² = 0 → a = b = 0` in `RatFunc4 F`. -/
lemma pfister1_rat_eq_zero (τ : F) {a b : RatFunc4 F}
    (h : a * a + rC F τ * a * b - rx1 F * (b * b) = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨Q, A, hQ, hQA⟩ := common_denom ![a, b]
  have h0 := hQA 0
  have h1 := hQA 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  set ι := algebraMap (Poly4 F) (RatFunc4 F)
  have hQ_ne : ι Q ≠ 0 :=
    fun hz => hQ (IsFractionRing.injective (Poly4 F) (RatFunc4 F) (hz.trans (map_zero ι).symm))
  have hmul : (a * a + rC F τ * a * b - rx1 F * (b * b)) * (ι Q * ι Q) = 0 := by rw [h, zero_mul]
  have heq : ι (A 0 * A 0 + C (C (C (C τ))) * A 0 * A 1 - x1_4 F * (A 1 * A 1)) = 0 := by
    simp only [map_sub, map_add, map_mul]
    rw [← h0, ← h1]
    change (a * ι Q) * (a * ι Q) + rC F τ * (a * ι Q) * (b * ι Q) -
      rx1 F * ((b * ι Q) * (b * ι Q)) = 0
    linear_combination hmul
  have hpoly : A 0 * A 0 + C (C (C (C τ))) * A 0 * A 1 - x1_4 F * (A 1 * A 1) = 0 :=
    IsFractionRing.injective (Poly4 F) (RatFunc4 F) (heq.trans (map_zero ι).symm)
  obtain ⟨hA0, hA1⟩ := pfister1_eq_zero τ hpoly
  rw [hA0, map_zero] at h0
  rw [hA1, map_zero] at h1
  exact ⟨(mul_eq_zero.mp h0).resolve_right hQ_ne, (mul_eq_zero.mp h1).resolve_right hQ_ne⟩

/-- Lemma 31.6.3 (1): `x₂ ≠ a² + τab - x₁b²` in `F(x₁, x₂, x₃, x₄)`. -/
lemma x2_ne_pfister1 (τ : F) (a b : RatFunc4 F) :
    rx2 F ≠ a * a + rC F τ * a * b - rx1 F * (b * b) := by
  intro heq
  obtain ⟨Q, A, hQ, hQA⟩ := common_denom ![a, b]
  have h0 := hQA 0
  have h1 := hQA 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  set ι := algebraMap (Poly4 F) (RatFunc4 F)
  have hmul : (a * a + rC F τ * a * b - rx1 F * (b * b) - rx2 F) * (ι Q * ι Q) = 0 := by
    rw [← heq, sub_self, zero_mul]
  have hpoly_img : ι ((A 0 * A 0 + C (C (C (C τ))) * A 0 * A 1 - x1_4 F * (A 1 * A 1)) -
      x2_4 F * (Q * Q)) = 0 := by
    simp only [map_sub, map_add, map_mul]
    rw [← h0, ← h1]
    change (a * ι Q) * (a * ι Q) + rC F τ * (a * ι Q) * (b * ι Q) -
      rx1 F * ((b * ι Q) * (b * ι Q)) - rx2 F * (ι Q * ι Q) = 0
    linear_combination hmul
  have hpoly := IsFractionRing.injective (Poly4 F) (RatFunc4 F) (hpoly_img.trans (map_zero ι).symm)
  exact pfister1_sub_x2_ne_zero τ hQ hpoly

/-- Lemma 31.6.3 (2): `x₃ ≠ P₂(a, b, c, d)` in `F(x₁, x₂, x₃, x₄)`. -/
lemma x3_ne_pfister2 (τ : F) (a b c d : RatFunc4 F) :
    rx3 F ≠ (a * a + rC F τ * a * b - rx1 F * (b * b)) -
      rx2 F * (c * c + rC F τ * c * d - rx1 F * (d * d)) := by
  intro heq
  obtain ⟨Q, A, hQ, hQA⟩ := common_denom ![a, b, c, d]
  have h0 := hQA 0; have h1 := hQA 1; have h2 := hQA 2; have h3 := hQA 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at h0 h1 h2 h3
  set ι := algebraMap (Poly4 F) (RatFunc4 F)
  have hmul : ((a * a + rC F τ * a * b - rx1 F * (b * b)) -
      rx2 F * (c * c + rC F τ * c * d - rx1 F * (d * d)) - rx3 F) * (ι Q * ι Q) = 0 := by
    rw [← heq, sub_self, zero_mul]
  have hpoly_img : ι (((A 0 * A 0 + C (C (C (C τ))) * A 0 * A 1 - x1_4 F * (A 1 * A 1)) -
        x2_4 F * (A 2 * A 2 + C (C (C (C τ))) * A 2 * A 3 - x1_4 F * (A 3 * A 3))) -
      x3_4 F * (Q * Q)) = 0 := by
    simp only [map_sub, map_add, map_mul]
    rw [← h0, ← h1, ← h2, ← h3]
    change ((a * ι Q) * (a * ι Q) + rC F τ * (a * ι Q) * (b * ι Q) -
        rx1 F * ((b * ι Q) * (b * ι Q))) -
      rx2 F * ((c * ι Q) * (c * ι Q) + rC F τ * (c * ι Q) * (d * ι Q) -
        rx1 F * ((d * ι Q) * (d * ι Q))) - rx3 F * (ι Q * ι Q) = 0
    linear_combination hmul
  have hpoly := IsFractionRing.injective (Poly4 F) (RatFunc4 F) (hpoly_img.trans (map_zero ι).symm)
  exact pfister2_sub_x3_ne_zero τ hQ hpoly

/-- Lemma 31.6.3 (3): `ε x₄ ≠ P₃(a, b, c, d, e, f, g, h)` in `F(x₁, x₂, x₃, x₄)` for
`ε ∈ {-1, 1}`. -/
lemma eps_x4_ne_pfister3 (τ : F) {ε : F} (hε : ε = 1 ∨ ε = -1)
    (a b c d e f g h : RatFunc4 F) :
    rC F ε * rx4 F ≠
      ((a * a + rC F τ * a * b - rx1 F * (b * b)) -
        rx2 F * (c * c + rC F τ * c * d - rx1 F * (d * d))) -
      rx3 F * ((e * e + rC F τ * e * f - rx1 F * (f * f)) -
        rx2 F * (g * g + rC F τ * g * h - rx1 F * (h * h))) := by
  intro heq
  obtain ⟨Q, A, hQ, hQA⟩ := common_denom ![a, b, c, d, e, f, g, h]
  set ι := algebraMap (Poly4 F) (RatFunc4 F)
  have h0 : a * ι Q = ι (A 0) := hQA 0
  have h1 : b * ι Q = ι (A 1) := hQA 1
  have h2 : c * ι Q = ι (A 2) := hQA 2
  have h3 : d * ι Q = ι (A 3) := hQA 3
  have h4 : e * ι Q = ι (A 4) := hQA 4
  have h5 : f * ι Q = ι (A 5) := hQA 5
  have h6 : g * ι Q = ι (A 6) := hQA 6
  have h7 : h * ι Q = ι (A 7) := hQA 7
  have hmul : (((a * a + rC F τ * a * b - rx1 F * (b * b)) -
        rx2 F * (c * c + rC F τ * c * d - rx1 F * (d * d))) -
      rx3 F * ((e * e + rC F τ * e * f - rx1 F * (f * f)) -
        rx2 F * (g * g + rC F τ * g * h - rx1 F * (h * h))) -
      rC F ε * rx4 F) * (ι Q * ι Q) = 0 := by
    rw [← heq, sub_self, zero_mul]
  have hpoly_img : ι ((((A 0 * A 0 + C (C (C (C τ))) * A 0 * A 1 - x1_4 F * (A 1 * A 1)) -
        x2_4 F * (A 2 * A 2 + C (C (C (C τ))) * A 2 * A 3 - x1_4 F * (A 3 * A 3))) -
      x3_4 F * ((A 4 * A 4 + C (C (C (C τ))) * A 4 * A 5 - x1_4 F * (A 5 * A 5)) -
        x2_4 F * (A 6 * A 6 + C (C (C (C τ))) * A 6 * A 7 - x1_4 F * (A 7 * A 7)))) -
      C (C (C (C ε))) * x4_4 F * (Q * Q)) = 0 := by
    simp only [map_sub, map_add, map_mul]
    rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
    change (((a * ι Q) * (a * ι Q) + rC F τ * (a * ι Q) * (b * ι Q) -
        rx1 F * ((b * ι Q) * (b * ι Q))) -
      rx2 F * ((c * ι Q) * (c * ι Q) + rC F τ * (c * ι Q) * (d * ι Q) -
        rx1 F * ((d * ι Q) * (d * ι Q)))) -
      rx3 F * (((e * ι Q) * (e * ι Q) + rC F τ * (e * ι Q) * (f * ι Q) -
        rx1 F * ((f * ι Q) * (f * ι Q))) -
      rx2 F * ((g * ι Q) * (g * ι Q) + rC F τ * (g * ι Q) * (h * ι Q) -
        rx1 F * ((h * ι Q) * (h * ι Q)))) -
      rC F ε * rx4 F * (ι Q * ι Q) = 0
    linear_combination hmul
  have hpoly := IsFractionRing.injective (Poly4 F) (RatFunc4 F) (hpoly_img.trans (map_zero ι).symm)
  exact pfister3_sub_x4_ne_zero τ hε hQ hpoly

end Lemma3163

/-! ### §31.6.1–31.6.4: Construction of `C`, `Q`, `O`, and `S` over `F(x₁, x₂, x₃, x₄)` -/

section Models

variable (F : Type u) [Field F]

/-- §31.6.1: The complex field `C = R + i · R` over `R = F(x₁, x₂, x₃, x₄)` with parameter
`τ ∈ F` (`τ ≠ 1 + 1`). -/
noncomputable def complexField (τ : F) : InvolutiveRing (RatFunc4 F × RatFunc4 F) where
  add p q := (p.1 + q.1, p.2 + q.2)
  mul p q := (p.1 * q.1 + rx1 F * p.2 * q.2, rC F τ * p.2 * q.2 + p.1 * q.2 + q.1 * p.2)
  zero := (0, 0)
  one := (1, 0)
  zero_ne_one h := zero_ne_one (congrArg Prod.fst h)
  add_assoc p q r := Prod.ext (add_assoc p.1 q.1 r.1).symm (add_assoc p.2 q.2 r.2).symm
  add_zero p := Prod.ext (add_zero p.1) (add_zero p.2)
  zero_add p := Prod.ext (zero_add p.1) (zero_add p.2)
  exists_add_inv p := ⟨(-p.1, -p.2), Prod.ext (add_neg_cancel p.1) (add_neg_cancel p.2),
    Prod.ext (neg_add_cancel p.1) (neg_add_cancel p.2)⟩
  mul_one p := Prod.ext (by simp) (by simp)
  one_mul p := Prod.ext (by simp) (by simp)
  left_distrib a p q := Prod.ext (by ring) (by ring)
  right_distrib p q b := Prod.ext (by ring) (by ring)
  inv p := (p.1 + rC F τ * p.2, -p.2)
  inv_add p q := Prod.ext (by ring) (by ring)
  inv_mul p q := Prod.ext (by ring) (by ring)
  inv_inv p := Prod.ext (by ring) (by ring)
  norm_mem_centre p := by
    have hcomm : ∀ u v : RatFunc4 F × RatFunc4 F,
        (u.1 * v.1 + rx1 F * u.2 * v.2, rC F τ * u.2 * v.2 + u.1 * v.2 + v.1 * u.2) =
        (v.1 * u.1 + rx1 F * v.2 * u.2, rC F τ * v.2 * u.2 + v.1 * u.2 + u.1 * v.2) :=
      fun u v => Prod.ext (by ring) (by ring)
    have hassoc : ∀ u v w : RatFunc4 F × RatFunc4 F,
        let m (x y : RatFunc4 F × RatFunc4 F) :=
          (x.1 * y.1 + rx1 F * x.2 * y.2, rC F τ * x.2 * y.2 + x.1 * y.2 + y.1 * x.2)
        m (m u v) w = m u (m v w) :=
      fun u v w => Prod.ext (by ring) (by ring)
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [NARing.assoc_eq_zero_iff]; exact hassoc _ _ _
    · rw [NARing.comm_eq_zero_iff]; exact hcomm _ _
  trace_mem_centre p := by
    have hcomm : ∀ u v : RatFunc4 F × RatFunc4 F,
        (u.1 * v.1 + rx1 F * u.2 * v.2, rC F τ * u.2 * v.2 + u.1 * v.2 + v.1 * u.2) =
        (v.1 * u.1 + rx1 F * v.2 * u.2, rC F τ * v.2 * u.2 + v.1 * u.2 + u.1 * v.2) :=
      fun u v => Prod.ext (by ring) (by ring)
    have hassoc : ∀ u v w : RatFunc4 F × RatFunc4 F,
        let m (x y : RatFunc4 F × RatFunc4 F) :=
          (x.1 * y.1 + rx1 F * x.2 * y.2, rC F τ * x.2 * y.2 + x.1 * y.2 + y.1 * x.2)
        m (m u v) w = m u (m v w) :=
      fun u v w => Prod.ext (by ring) (by ring)
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
      · rw [NARing.assoc_eq_zero_iff]; exact hassoc _ _ _
    · rw [NARing.comm_eq_zero_iff]; exact hcomm _ _

lemma complexField_norm (τ : F) (p : RatFunc4 F × RatFunc4 F) :
    (complexField F τ).norm p = (p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2), 0) :=
  Prod.ext (by change p.1 * (p.1 + rC F τ * p.2) + rx1 F * p.2 * (-p.2) = _; ring)
    (by change rC F τ * p.2 * (-p.2) + p.1 * (-p.2) + (p.1 + rC F τ * p.2) * p.2 = 0; ring)

lemma complexField_isComm (τ : F) : (complexField F τ).toNARing.IsComm :=
  fun u v => Prod.ext (by dsimp only [complexField]; ring) (by dsimp only [complexField]; ring)

lemma complexField_isAssoc (τ : F) : (complexField F τ).toNARing.IsAssoc :=
  fun u v w => Prod.ext (by dsimp only [complexField]; ring) (by dsimp only [complexField]; ring)

/-- Claim 31.6.5 & §31.6.1: `complexField F τ` is a complex field whenever `τ ≠ 1 + 1`. -/
theorem complexField_isComplexField {τ : F} (hτ : τ ≠ 1 + 1) :
    (complexField F τ).IsComplexField := by
  have hComm := complexField_isComm F τ
  have hAssoc := complexField_isAssoc F τ
  have hInv : (complexField F τ).toNARing.IsInvertible := by
    intro p hp
    have hnp : p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2) ≠ 0 := by
      intro h0
      obtain ⟨h1, h2⟩ := pfister1_rat_eq_zero τ h0
      exact hp (Prod.ext h1 h2)
    let n := p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2)
    let q : RatFunc4 F × RatFunc4 F := (n⁻¹ * (p.1 + rC F τ * p.2), n⁻¹ * (-p.2))
    have hpq : (complexField F τ).mul p q = (complexField F τ).one := by
      apply Prod.ext
      · change p.1 * (n⁻¹ * (p.1 + rC F τ * p.2)) + rx1 F * p.2 * (n⁻¹ * (-p.2)) = 1
        have : p.1 * (n⁻¹ * (p.1 + rC F τ * p.2)) + rx1 F * p.2 * (n⁻¹ * (-p.2)) =
            n⁻¹ * n := by simp only [n]; ring
        rw [this, inv_mul_cancel₀ hnp]
      · change rC F τ * p.2 * (n⁻¹ * (-p.2)) + p.1 * (n⁻¹ * (-p.2)) +
            (n⁻¹ * (p.1 + rC F τ * p.2)) * p.2 = 0
        ring
    exact ⟨q, hpq, (hComm p q).symm.trans hpq⟩
  have hDiv : (complexField F τ).toNARing.IsDivision :=
    ((NARing.IsAlt.division_tfae hAssoc.isAltOp).out 3 1).mp hInv
  have hNotTriv : ¬ (complexField F τ).HasTrivialInv := by
    intro hT
    have h1 := hT (0, 1)
    have hfst : rC F τ = 0 := by simpa [complexField] using congrArg Prod.fst h1
    have hsnd : (-1 : RatFunc4 F) = 1 := congrArg Prod.snd h1
    have h2 : (1 : RatFunc4 F) + 1 = 0 := by
      have := congrArg (fun x : RatFunc4 F => x + 1) hsnd
      simpa using this.symm
    have hτ0 : τ = 0 := by
      have hpoly : (C (C (C (C τ))) : Poly4 F) = 0 :=
        IsFractionRing.injective (Poly4 F) (RatFunc4 F) (hfst.trans (map_zero _).symm)
      simpa using hpoly
    have h11 : (1 : F) + 1 = 0 := by
      have himg : rC F (1 + 1) = 0 := by simp only [rC, map_add, map_one]; exact h2
      have hpoly : (C (C (C (C (1 + 1 : F)))) : Poly4 F) = 0 :=
        IsFractionRing.injective (Poly4 F) (RatFunc4 F) (himg.trans (map_zero _).symm)
      simpa only [Polynomial.C_eq_zero] using hpoly
    exact hτ (hτ0.trans h11.symm)
  exact ⟨hDiv, hComm, hAssoc, hNotTriv⟩

lemma fst_mem_complexField_realAxis (τ : F) (r : RatFunc4 F) :
    (r, 0) ∈ (complexField F τ).realAxis := by
  refine ⟨⟨fun a b => ?_, fun a => ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
    · rw [NARing.assoc_eq_zero_iff]; exact complexField_isAssoc F τ _ _ _
  · rw [NARing.comm_eq_zero_iff]; exact complexField_isComm F τ _ _
  · exact Prod.ext (by change r + rC F τ * 0 = r; ring) (by change -(0 : RatFunc4 F) = 0; ring)

/-- §31.6.2: The quaternion corps `Q = CD(C, x₂)` over `F(x₁, x₂, x₃, x₄)`. -/
noncomputable def quaternionCorps (τ : F) :=
  (complexField F τ).cd (rx2 F, 0) (fst_mem_complexField_realAxis F τ (rx2 F))

theorem quaternionCorps_isQuaternionCorps {τ : F} (hτ : τ ≠ 1 + 1) :
    (quaternionCorps F τ).IsQuaternionCorps := by
  have hC := complexField_isComplexField F hτ
  have hx2 : (rx2 F, (0 : RatFunc4 F)) ∉ (complexField F τ).normImage := by
    rintro ⟨p, hp⟩
    rw [complexField_norm] at hp
    exact x2_ne_pfister1 τ p.1 p.2 (congrArg Prod.fst hp).symm
  exact ((complexField F τ).cd_example_31_5_3
    (fst_mem_complexField_realAxis F τ (rx2 F)) hx2).2.2.1 hC

private lemma zero_mem_cdRealSecond {R : Type u} (I : InvolutiveRing R) (z : R) :
    I.zero ∈ I.cdRealSecond z :=
  ⟨I.add_zero I.zero,
    fun a => by simp [I.toNARing.mul_zero],
    fun a b => by simp [I.toNARing.mul_zero],
    fun a => by simp [I.inv_zero, I.toNARing.mul_zero, I.toNARing.zero_mul]⟩

/-- §31.6.3: The octonion algebra `O = CD(Q, x₃)` over `F(x₁, x₂, x₃, x₄)`. -/
lemma x3_mem_quaternionCorps_realAxis (τ : F) :
    ((rx3 F, 0), (0, 0)) ∈ (quaternionCorps F τ).realAxis :=
  (complexField F τ).subset_cd_realAxis (fst_mem_complexField_realAxis F τ (rx2 F))
    ⟨fst_mem_complexField_realAxis F τ (rx3 F), zero_mem_cdRealSecond (complexField F τ) _⟩

noncomputable def octonionAlgebra (τ : F) :=
  (quaternionCorps F τ).cd ((rx3 F, 0), (0, 0)) (x3_mem_quaternionCorps_realAxis F τ)

theorem octonionAlgebra_isOctonionAlgebra {τ : F} (hτ : τ ≠ 1 + 1) :
    (octonionAlgebra F τ).IsOctonionAlgebra := by
  have hQ := quaternionCorps_isQuaternionCorps F hτ
  have hx3 : ((rx3 F, (0 : RatFunc4 F)), (0, 0)) ∉ (quaternionCorps F τ).normImage := by
    rintro ⟨⟨p, q⟩, hpq⟩
    rw [quaternionCorps, InvolutiveRing.cd_norm] at hpq
    have hfst := congrArg (fun u => u.1.1) hpq
    rw [complexField_norm, complexField_norm] at hfst
    have hval : (p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2)) -
        rx2 F * (q.1 * q.1 + rC F τ * q.1 * q.2 - rx1 F * (q.2 * q.2)) = rx3 F := by
      have hsub : ∀ u v : RatFunc4 F × RatFunc4 F,
          ((complexField F τ).toNARing.sub u v).1 = u.1 - v.1 := by
        intro u v
        have hneg : ((complexField F τ).toNARing.neg v).1 = -v.1 := by
          have := congrArg Prod.fst ((complexField F τ).toNARing.add_neg_cancel v)
          change v.1 + ((complexField F τ).toNARing.neg v).1 = 0 at this
          linear_combination this
        change u.1 + ((complexField F τ).toNARing.neg v).1 = u.1 - v.1
        rw [hneg]; ring
      rw [hsub] at hfst
      simpa [complexField] using hfst
    exact x3_ne_pfister2 τ p.1 p.2 q.1 q.2 hval.symm
  exact ((quaternionCorps F τ).cd_example_31_5_3
    (x3_mem_quaternionCorps_realAxis F τ) hx3).2.2.2.1 hQ

/-- §31.6.4: The sedenion division algebra `S = CD(O, x₄)` over `F(x₁, x₂, x₃, x₄)`. -/
lemma x4_mem_octonionAlgebra_realAxis (τ : F) :
    (((rx4 F, 0), (0, 0)), ((0, 0), (0, 0))) ∈ (octonionAlgebra F τ).realAxis :=
  (quaternionCorps F τ).subset_cd_realAxis (x3_mem_quaternionCorps_realAxis F τ)
    ⟨(complexField F τ).subset_cd_realAxis (fst_mem_complexField_realAxis F τ (rx2 F))
      ⟨fst_mem_complexField_realAxis F τ (rx4 F), zero_mem_cdRealSecond (complexField F τ) _⟩,
      zero_mem_cdRealSecond (quaternionCorps F τ) _⟩

noncomputable def sedenionAlgebra (τ : F) :=
  (octonionAlgebra F τ).cd (((rx4 F, 0), (0, 0)), ((0, 0), (0, 0)))
    (x4_mem_octonionAlgebra_realAxis F τ)

theorem sedenionAlgebra_props {τ : F} (hτ : τ ≠ 1 + 1) :
    (sedenionAlgebra F τ).toNARing.IsIntAssoc ∧
    (sedenionAlgebra F τ).toNARing.IsFlexible ∧
    (sedenionAlgebra F τ).toNARing.IsDivision ∧
    (sedenionAlgebra F τ).IsInvolutiveAlgebra ∧
    ¬ (sedenionAlgebra F τ).toNARing.IsAlt ∧
    ¬ (sedenionAlgebra F τ).toNARing.IsInversive ∧
    ¬ (sedenionAlgebra F τ).toNARing.IsReversive ∧
    ¬ (sedenionAlgebra F τ).IsNormMult := by
  have hO := octonionAlgebra_isOctonionAlgebra F hτ
  have hsubC : ∀ u v : RatFunc4 F × RatFunc4 F,
      ((complexField F τ).toNARing.sub u v).1 = u.1 - v.1 := by
    intro u v
    have hneg : ((complexField F τ).toNARing.neg v).1 = -v.1 := by
      have := congrArg Prod.fst ((complexField F τ).toNARing.add_neg_cancel v)
      change v.1 + ((complexField F τ).toNARing.neg v).1 = 0 at this
      linear_combination this
    change u.1 + ((complexField F τ).toNARing.neg v).1 = u.1 - v.1
    rw [hneg]; ring
  have haddC : ∀ u v : RatFunc4 F × RatFunc4 F,
      ((complexField F τ).add u v).1 = u.1 + v.1 := fun _ _ => rfl
  have hmulC : ∀ (a : RatFunc4 F) (v : RatFunc4 F × RatFunc4 F),
      ((complexField F τ).mul (a, 0) v).1 = a * v.1 := fun a v => by
    change a * v.1 + rx1 F * 0 * v.2 = a * v.1; ring
  have hzeroC : ((complexField F τ).zero).1 = 0 := rfl
  have hsubQ : ∀ u v : (RatFunc4 F × RatFunc4 F) × (RatFunc4 F × RatFunc4 F),
      ((quaternionCorps F τ).toNARing.sub u v).1.1 = u.1.1 - v.1.1 := by
    intro u v
    have hneg : ((quaternionCorps F τ).toNARing.neg v).1.1 = -v.1.1 := by
      have := congrArg (fun w => w.1.1) ((quaternionCorps F τ).toNARing.add_neg_cancel v)
      change v.1.1 + ((quaternionCorps F τ).toNARing.neg v).1.1 = 0 at this
      linear_combination this
    change u.1.1 + ((quaternionCorps F τ).toNARing.neg v).1.1 = u.1.1 - v.1.1
    rw [hneg]; ring
  have hnegO : ∀ v : ((RatFunc4 F × RatFunc4 F) × (RatFunc4 F × RatFunc4 F)) ×
      ((RatFunc4 F × RatFunc4 F) × (RatFunc4 F × RatFunc4 F)),
      ((octonionAlgebra F τ).toNARing.neg v).1.1.1 = -v.1.1.1 := by
    intro v
    have := congrArg (fun w => w.1.1.1) ((octonionAlgebra F τ).toNARing.add_neg_cancel v)
    change v.1.1.1 + ((octonionAlgebra F τ).toNARing.neg v).1.1.1 = 0 at this
    linear_combination this
  have hx4pm : (((rx4 F, (0 : RatFunc4 F)), (0, 0)), ((0, 0), (0, 0))) ∉
      (octonionAlgebra F τ).pmNormImage := by
    rintro ⟨⟨⟨p, q⟩, ⟨r, s⟩⟩, h | h⟩
    · rw [octonionAlgebra, InvolutiveRing.cd_norm] at h
      have hfst := congrArg (fun u => u.1.1.1) h
      rw [hsubQ, quaternionCorps, InvolutiveRing.cd_norm, InvolutiveRing.cd_norm] at hfst
      have hval : ((p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2)) -
            rx2 F * (q.1 * q.1 + rC F τ * q.1 * q.2 - rx1 F * (q.2 * q.2))) -
          rx3 F * ((r.1 * r.1 + rC F τ * r.1 * r.2 - rx1 F * (r.2 * r.2)) -
            rx2 F * (s.1 * s.1 + rC F τ * s.1 * s.2 - rx1 F * (s.2 * s.2))) = rx4 F := by
        simpa only [InvolutiveRing.cd, InvolutiveRing.cdNARing, haddC, hmulC, hsubC,
          complexField_norm, (complexField F τ).toNARing.zero_mul, hzeroC,
          zero_mul, add_zero, mul_zero] using hfst.symm
      exact eps_x4_ne_pfister3 τ (Or.inl rfl) p.1 p.2 q.1 q.2 r.1 r.2 s.1 s.2
        (by simpa [rC] using hval.symm)
    · have hfst := congrArg (fun u => u.1.1.1) h
      rw [hnegO, octonionAlgebra, InvolutiveRing.cd_norm, hsubQ, quaternionCorps,
        InvolutiveRing.cd_norm, InvolutiveRing.cd_norm] at hfst
      have hval : ((p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2)) -
            rx2 F * (q.1 * q.1 + rC F τ * q.1 * q.2 - rx1 F * (q.2 * q.2))) -
          rx3 F * ((r.1 * r.1 + rC F τ * r.1 * r.2 - rx1 F * (r.2 * r.2)) -
            rx2 F * (s.1 * s.1 + rC F τ * s.1 * s.2 - rx1 F * (s.2 * s.2))) = -rx4 F := by
        have h1 : rx4 F = -(((p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2)) -
            rx2 F * (q.1 * q.1 + rC F τ * q.1 * q.2 - rx1 F * (q.2 * q.2))) -
          rx3 F * ((r.1 * r.1 + rC F τ * r.1 * r.2 - rx1 F * (r.2 * r.2)) -
            rx2 F * (s.1 * s.1 + rC F τ * s.1 * s.2 - rx1 F * (s.2 * s.2)))) := by
          simpa only [InvolutiveRing.cd, InvolutiveRing.cdNARing, haddC, hmulC, hsubC,
            complexField_norm, (complexField F τ).toNARing.zero_mul, hzeroC,
            zero_mul, add_zero, mul_zero] using hfst
        linear_combination h1
      exact eps_x4_ne_pfister3 τ (Or.inr rfl) p.1 p.2 q.1 q.2 r.1 r.2 s.1 s.2
        (by simpa [rC] using hval.symm)
  have hx4 : (((rx4 F, (0 : RatFunc4 F)), (0, 0)), ((0, 0), (0, 0))) ∉
      (octonionAlgebra F τ).normImage :=
    fun ⟨x, hx⟩ => hx4pm ⟨x, Or.inl hx.symm⟩
  exact ((octonionAlgebra F τ).cd_example_31_5_3
    (x4_mem_octonionAlgebra_realAxis F τ) hx4).2.2.2.2 ⟨hO, hx4pm⟩

end Models

end RatFunc

end Liner
