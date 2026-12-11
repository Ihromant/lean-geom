import LeanGeom.Liner.Playfair

/-!
# Chapter 4 Open Questions and Problems

Formalization of the open questions from Chapter 4 (§4.1–4.5):
- `Question_4_1_9`: Is every 4-long proaffine liner Proclus?
- `Question_4_1_10`: Is every `κ`-parallel `(3 + κ)`-long liner (for finite `κ`) 3-regular?
- `Question_4_2_11`: For which magmas `(X, op)` is `L x y z ↔ y ∈ {x, z, (x * z)²}` a line relation?
- `Question_4_5_6`: Is every finite balanced affine liner of rank 4 regular?
-/

open Set Cardinal

namespace Liner.Problems

/-- **Question 4.1.9**: Is every 4-long proaffine liner Proclus? -/
def Question_4_1_9 : Prop :=
  ∀ (X : Type) [Liner X], IsLong X 4 → IsProaffine X → IsProclus X

/-- **Question 4.1.10**: Assume that a liner `X` is `κ`-parallel and `(3 + κ)`-long for some
    finite cardinal `κ`. Is `X` 3-regular? -/
def Question_4_1_10 : Prop :=
  ∀ (X : Type) [Liner X] (k : ℕ),
    IsKParallel X (k : Cardinal) → IsLong X ((3 + k : ℕ) : Cardinal) → IsKRegular X 3

/-- **Question 4.2.11**: Predicate characterizing magmas `(X, op)` for which
    `R x y z ↔ y ∈ {x, z, (x * z) * (x * z)}` is the line relation of a liner on `X`. -/
def IsMagmaSquareLiner {X : Type*} (op : X → X → X) : Prop :=
  ∃ inst : Liner X, ∀ x y z : X,
    inst.L x y z ↔ y ∈ ({x, z, op (op x z) (op x z)} : Set X)

/-- **Question 4.5.6**: Is every finite balanced affine liner of rank `4` regular? -/
def Question_4_5_6 : Prop :=
  ∀ (X : Type) [Liner X] [Finite X],
    IsBalanced X → IsAffine X → rank (Set.univ : Set X) = 4 → IsRegular X

end Liner.Problems
