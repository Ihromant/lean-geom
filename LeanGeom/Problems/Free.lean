import LeanGeom.Liner.Free
import Mathlib.Order.Lattice.Nat

/-!
# Open Problems from Chapter 9 (§9.2)

Formalizes the open problems from Chapter 9 (Free Closures and Free Projectivizations):
- Problem 9.2.10: What is the smallest cardinality of a 3-wide rigid liner?
- Problem 9.2.12: Is there a rigid finite projective plane?
- Problem 9.2.14: Is every finite liner a subliner of a finite projective plane?
-/

namespace Liner

open scoped Cardinal

/-- Problem 9.2.10: What is the smallest cardinality of a 3-wide rigid liner? -/
noncomputable def Problem_9_2_10 : ℕ :=
  sInf {n : ℕ | ∃ (X : Type) (_ : Liner X),
    #X = (n : Cardinal) ∧ IsThreeWide X ∧ IsRigid X}

/-- Problem 9.2.12: Is there a rigid finite projective plane? -/
def Problem_9_2_12 : Prop :=
  ∃ (X : Type) (_ : Liner X),
    Finite X ∧ IsProjective X ∧ IsPlaneLiner X ∧ IsRigid X

/-- Problem 9.2.14: Is every finite liner a subliner of a finite projective plane? -/
def Problem_9_2_14 : Prop :=
  ∀ (X : Type) [Liner X], Finite X →
    ∃ (Y : Type) (_ : Liner Y) (S : Set Y),
      Finite Y ∧ IsProjective Y ∧ IsPlaneLiner Y ∧ Nonempty (LinerEquiv X S)

end Liner
