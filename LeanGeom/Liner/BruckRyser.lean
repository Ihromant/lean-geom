import LeanGeom.Liner.BruckRyser.Squares
import LeanGeom.Liner.BruckRyser.MatrixPerturb
import LeanGeom.Liner.BruckRyser.BruckRyser

/-!
# The Bruck–Ryser Theorem (Chapter 26, §26.1–§26.5)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/BruckRyser/`.

## API Index

All declarations live in `namespace Liner`.

---
### §26.1–§26.3 Sums of Two and Four Squares (`BruckRyser/Squares.lean`)

* `euler_two_square_identity {R : Type*} [CommRing R] (x₀ x₁ y₀ y₁ : R) :` (Thm 26.1.1)
  `(x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) =`
  `    (x₀ * y₀ + x₁ * y₁) ^ 2 + (x₀ * y₁ - x₁ * y₀) ^ 2 ∧`
  `  (x₀ ^ 2 + x₁ ^ 2) * (y₀ ^ 2 + y₁ ^ 2) =`
  `    (x₀ * y₀ - x₁ * y₁) ^ 2 + (x₀ * y₁ + x₁ * y₀) ^ 2`
* `IsSumTwoSq (n : ℕ) : Prop := ∃ a b : ℤ, (n : ℤ) = a ^ 2 + b ^ 2`
* `exists_centered_rep {m : ℕ} (hm : 0 < m) (x : ℤ) :`
  `∃ y : ℤ, (m : ℤ) ∣ (x - y) ∧ -(m : ℤ) < 2 * y ∧ 2 * y ≤ m`
* `isSumTwoSq_iff_rat (n : ℕ) :` (Cor 26.1.3)
  `IsSumTwoSq n ↔ ∃ a b : ℚ, (n : ℚ) = a ^ 2 + b ^ 2`
* `euler_four_square_identity {R : Type*} [CommRing R] (x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : R) :`
  (Thm 26.2.1)
  `(x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) * (y₀ ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2) =`
  `  (x₀ * y₀ + x₁ * y₁ + x₂ * y₂ + x₃ * y₃) ^ 2 +`
  `  (x₀ * y₁ - x₁ * y₀ + x₂ * y₃ - x₃ * y₂) ^ 2 +`
  `  (x₀ * y₂ - x₁ * y₃ - x₂ * y₀ + x₃ * y₁) ^ 2 +`
  `  (x₀ * y₃ + x₁ * y₂ - x₂ * y₁ - x₃ * y₀) ^ 2`
* `eulerFourMatrix {R : Type*} [CommRing R] (b : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=`
  (Rem 26.2.2)
  `Matrix.of fun i j => match i, j with`
  `  | 0, 0 =>  b 0 | 0, 1 =>  b 1 | 0, 2 =>  b 2 | 0, 3 =>  b 3`
  `  | 1, 0 =>  b 1 | 1, 1 => -b 0 | 1, 2 => -b 3 | 1, 3 =>  b 2`
  `  | 2, 0 =>  b 2 | 2, 1 =>  b 3 | 2, 2 => -b 0 | 2, 3 => -b 1`
  `  | 3, 0 =>  b 3 | 3, 1 => -b 2 | 3, 2 =>  b 1 | 3, 3 => -b 0`
* `eulerFourMatrix_norm_sq {R : Type*} [CommRing R] (x y : Fin 4 → R) :` (Rem 26.2.2)
  `∑ k : Fin 4, (Matrix.vecMul x (eulerFourMatrix y) k) ^ 2 =`
  `  (∑ i : Fin 4, x i ^ 2) * (∑ j : Fin 4, y j ^ 2)`
* `IsSumFourSq (n : ℕ) : Prop := ∃ a b c d : ℤ, (n : ℤ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2`
* `isSumFourSq_mul {m n : ℕ} (hm : IsSumFourSq m) (hn : IsSumFourSq n) : IsSumFourSq (m * n)`
* `lagrange_four_squares (n : ℕ) : IsSumFourSq n` (Thm 26.3.1)

---
### §26.4 Perturbations of Invertible Matrices (`BruckRyser/MatrixPerturb.lean`)

* `exists_sign_vec_multilinear_ne_zero {K : Type*} [Field K] [CharZero K] {v : ℕ}`
  `(c : Finset (Fin v) → K) (hc0 : c ∅ ≠ 0) :` (Lem 26.4.1)
  `∃ x : Fin v → K, (∀ i, x i = 1 ∨ x i = -1) ∧`
  `  ∑ S : Finset (Fin v), c S * ∏ i ∈ S, x i ≠ 0`
* `exists_sign_vec_det_sub_mul_ne_zero {K : Type*} [Field K] [CharZero K] {v : ℕ}`
  `(A B : Matrix (Fin v) (Fin v) K) (hA : A.det ≠ 0) :` (Thm 26.4.2)
  `∃ x : Fin v → K, (∀ i, x i = 1 ∨ x i = -1) ∧`
  `  (Matrix.of fun i j => A i j - x j * B i j).det ≠ 0`

---
### §26.5 The Bruck–Ryser Theorem (`BruckRyser/BruckRyser.lean`)

* `bruck_ryser {X : Type u} [Liner X] {n : ℕ} (hPlane : IsPlaneLiner X)`
  `(hOrd : HasProjectiveOrder X n) (hmod : n % 4 = 1 ∨ n % 4 = 2) : IsSumTwoSq n`
  (Thm 26.5.1)
* `bruck_ryser_affine {X : Type u} [Liner X] {n : ℕ} (hAff : IsAffine X)`
  `(hrank : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `(hOrd : IsKBalancedWith X 2 (n : Cardinal.{u}))`
  `(hmod : n % 4 = 1 ∨ n % 4 = 2) : IsSumTwoSq n` (Cor 26.5.2)
* `not_isSumTwoSq_six : ¬ IsSumTwoSq 6`
* `no_plane_of_order_six {X : Type u} [Liner X] :` (Cor 26.5.3)
  `¬ (IsPlaneLiner X ∧ HasProjectiveOrder X 6) ∧`
  `  ¬ (IsAffine X ∧ (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) ∧`
  `    IsKBalancedWith X 2 (6 : Cardinal.{u}))`
-/
