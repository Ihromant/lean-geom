import Mathlib.Analysis.Quaternion

/-!
# Exercise 16.9.8

Formalization of Exercise 16.9.8 from *Liner Geometry* (Chapter 16, §16.9):

> Find an example of a corps which is not a field.
> Hint: The corps `ℍ` of quaternions.
-/

/-- **Exercise 16.9.8.** The division ring (corps) of real quaternions `ℍ` is not commutative,
hence not a field. -/
theorem exercise_16_9_8 :
    ∃ (R : Type) (_ : DivisionRing R), ¬ ∀ x y : R, x * y = y * x := by
  refine ⟨Quaternion ℝ, inferInstance, fun hcomm => ?_⟩
  let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hij : (i * j).imK = (j * i).imK := congr_arg QuaternionAlgebra.imK (hcomm i j)
  simp [i, j] at hij
  norm_num at hij
