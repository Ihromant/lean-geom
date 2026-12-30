import LeanGeom.Liner.AlternativeRings.LeftBol

/-!
# Associativity of Commutative Alternative Rings (§30.6)

Formalization of Chapter 30, Section 30.6:
- Lemma 30.6.1: `[a, b] · c - [a, b · c] + b · [a, c] = [a, b, c] - [b, a, c] + [b, c, a]`
- Theorem 30.6.2: `3 · [a, b, c] = 0` and `[a, b, c]² = 0` in every commutative alternative ring
- Corollary 30.6.3: every reduced commutative alternative ring is associative
- Corollary 30.6.4: every division commutative alternative ring is associative
-/

universe u

namespace Liner

namespace NARing

variable {R : Type u} (A : NARing R)

/-- **Lemma 30.6.1.** For any elements `a, b, c` of a ring `A`,
`[a, b] · c - [a, b · c] + b · [a, c] = [a, b, c] - [b, a, c] + [b, c, a]`. -/
lemma comm_assoc_identity (a b c : R) :
    A.add (A.sub (A.mul (A.comm a b) c) (A.comm a (A.mul b c))) (A.mul b (A.comm a c)) =
      A.add (A.sub (A.assoc a b c) (A.assoc b a c)) (A.assoc b c a) := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [comm, comm, comm, assoc, assoc, assoc, A.sub_mul, A.mul_sub]
  change ((A.mul (A.mul a b) c - A.mul (A.mul b a) c) -
      (A.mul a (A.mul b c) - A.mul (A.mul b c) a)) +
      (A.mul b (A.mul a c) - A.mul b (A.mul c a)) =
      ((A.mul (A.mul a b) c - A.mul a (A.mul b c)) -
      (A.mul (A.mul b a) c - A.mul b (A.mul a c))) +
      (A.mul (A.mul b c) a - A.mul b (A.mul c a))
  abel

/-- **Theorem 30.6.2.** In a commutative alternative ring `A`, every `a, b, c` satisfy
`3 · [a, b, c] = 0` and `[a, b, c]² = 0`. -/
theorem IsComm.three_mul_assoc_and_assoc_sq_eq_zero {A : NARing R}
    (hC : A.IsComm) (hA : A.IsAlt) (a b c : R) :
    A.add (A.add (A.assoc a b c) (A.assoc a b c)) (A.assoc a b c) = A.zero ∧
    A.mul (A.assoc a b c) (A.assoc a b c) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  have hcomm : ∀ x y : R, A.comm x y = A.zero := fun x y => (A.comm_eq_zero_iff x y).mpr (hC x y)
  have h1 := A.comm_assoc_identity a b c
  rw [hcomm a b, hcomm a (A.mul b c), hcomm a c, A.zero_mul, A.mul_zero] at h1
  have hba : A.assoc b a c = A.neg (A.assoc a b c) := hA.assoc_swap_left b a c
  have hbca : A.assoc b c a = A.assoc a b c := by
    rw [hA.assoc_swap_right b c a, hA.assoc_swap_left b a c]
    exact neg_neg _
  rw [hba, hbca] at h1
  change (0 - 0) + 0 = (A.assoc a b c - -(A.assoc a b c)) + A.assoc a b c at h1
  have h3 : A.add (A.add (A.assoc a b c) (A.assoc a b c)) (A.assoc a b c) = A.zero := by
    change (A.assoc a b c + A.assoc a b c) + A.assoc a b c = 0
    have h1' : (A.assoc a b c + A.assoc a b c) + A.assoc a b c =
        (A.assoc a b c - -(A.assoc a b c)) + A.assoc a b c := by abel
    rw [h1', ← h1]
    abel
  let D : R → R := fun x => A.assoc a b x
  have hD_mul : ∀ x y : R, D (A.mul x y) = A.add (A.mul (D x) y) (A.mul x (D y)) := by
    intro x y
    have h5 := IsLeftBol.assoc_mul_right hA.isLeftBol a b x y
    rw [hcomm a b, (A.zero_mem_nucleus x y).1] at h5
    change ((D (A.mul x y) - A.mul (D x) y) - A.mul x (D y)) + 0 = 0 at h5
    change D (A.mul x y) = A.mul (D x) y + A.mul x (D y)
    have hgoal : D (A.mul x y) - (A.mul (D x) y + A.mul x (D y)) =
        ((D (A.mul x y) - A.mul (D x) y) - A.mul x (D y)) + 0 := by abel
    exact _root_.sub_eq_zero.mp (hgoal.trans h5)
  have hD_sq : ∀ x : R, D (D x) = A.zero := by
    intro x
    have hM := (IsLeftBol.mikheev hA.isLeftBol a b x).1
    rw [hcomm a b, A.zero_mul] at hM
    exact hM
  have hD_add : ∀ x y : R, D (A.add x y) = A.add (D x) (D y) := A.assoc_add_right a b
  have h2sq : A.add (A.mul (D c) (D c)) (A.mul (D c) (D c)) = A.zero := by
    have h0 : D (D (A.mul c c)) = A.zero := hD_sq (A.mul c c)
    rw [hD_mul c c, hC (D c) c, hD_add, hD_mul c (D c), hD_sq c, A.mul_zero, A.add_zero] at h0
    exact h0
  have h3sq : A.add (A.add (A.mul (D c) (D c)) (A.mul (D c) (D c)))
      (A.mul (D c) (D c)) = A.zero := by
    have h := congrArg (fun x => A.mul x (D c)) h3
    rw [A.right_distrib, A.right_distrib, A.zero_mul] at h
    exact h
  rw [h2sq, A.zero_add] at h3sq
  exact ⟨h3, h3sq⟩

/-- **Corollary 30.6.3.** Every reduced commutative alternative ring is associative. -/
theorem IsComm.isAssoc_of_isReduced {A : NARing R}
    (hC : A.IsComm) (hA : A.IsAlt) (hRed : A.IsReduced) : A.IsAssoc :=
  fun a b c =>
    (A.assoc_eq_zero_iff a b c).mp
      ((hRed (A.assoc a b c)).mpr (hC.three_mul_assoc_and_assoc_sq_eq_zero hA a b c).2)

/-- **Corollary 30.6.4.** Every division commutative alternative ring is associative. -/
theorem IsComm.isAssoc_of_isDivision {A : NARing R}
    (hC : A.IsComm) (hA : A.IsAlt) (hD : A.IsDivision) : A.IsAssoc :=
  hC.isAssoc_of_isReduced hA hD.hasNoZeroDivisors.isReduced

end NARing

end Liner
