import LeanGeom.Liner.Axioms

/-!
# Open Questions and Problems (Chapter 3)

Formalized open questions and problems from Chapter 3 of *Liner Geometry*:
- `Question_3_3_17` (Question 3.3.17)
- `Question_3_3_31` (Question 3.3.31)
- `Problem_3_5_2`, `Problem_3_5_2_order12` (Problem 3.5.2)
- `Question_3_8_7` (Question 3.8.7)
- `Question_3_8_8` (Question 3.8.8)
-/

open Set Cardinal

universe u

namespace Liner

/-- Question 3.3.17: For which cardinals `κ` do there exist weakly regular, `3`-long,
    `κ`-balanced ranked liners of rank `‖X‖ > 3`? -/
def Question_3_3_17 (κ : Cardinal.{u}) : Prop :=
  ∃ (Y : Type u) (_ : Liner Y),
    IsWeaklyRegular Y ∧ IsLong Y 3 ∧ IsKBalanced Y κ ∧ IsRanked Y ∧
    (3 : Cardinal.{u}) < rank (Set.univ : Set Y)

/-- Question 3.3.31: For every `3`-long proaffine liner `X` and any lines `L, Λ` in `X`,
    does `#L ≤ #Λ + 1` hold? -/
def Question_3_3_31 : Prop :=
  ∀ (X : Type u) [Liner X], IsLong X 3 → IsProaffine X →
    ∀ L Λ : Set X, IsLine L → IsLine Λ → #L ≤ #Λ + 1

/-- Problem 3.5.2: Does there exist a projective plane of composite order `p ^ 2 + p`
    for some `p ≥ 2`? -/
def Problem_3_5_2 : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ ∃ (Y : Type) (_ : Liner Y),
    IsPlaneLiner Y ∧ HasProjectiveOrder Y (p ^ 2 + p)

/-- Particular case of Problem 3.5.2: existence of a projective plane of order `12 = 3 ^ 2 + 3`. -/
def Problem_3_5_2_order12 : Prop :=
  ∃ (Y : Type) (_ : Liner Y), IsPlaneLiner Y ∧ HasProjectiveOrder Y 12

/-- Question 3.8.7: Is a regular liner `X` hyperaffine if for every line `L ⊆ X` and
    point `p ∈ X \ L`, there exists a line `Λ` with `p ∈ Λ ⊆ flatHull (insert p L) \ L`? -/
def Question_3_8_7 : Prop :=
  ∀ (X : Type u) [Liner X], IsRegular X →
    (∀ L : Set X, IsLine L → ∀ p : X, p ∉ L →
      ∃ Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L) →
    IsHyperaffine X

/-- Question 3.8.8: Is a regular liner `X` hyperbolic if for every line `L ⊆ X` and
    point `p ∈ X \ L`, there exist two distinct lines `Λ₁, Λ₂` with
    `p ∈ Λᵢ ⊆ flatHull (insert p L) \ L`? -/
def Question_3_8_8 : Prop :=
  ∀ (X : Type u) [Liner X], IsRegular X →
    (∀ L : Set X, IsLine L → ∀ p : X, p ∉ L →
      ∃ Λ₁ Λ₂ : Set X, IsLine Λ₁ ∧ IsLine Λ₂ ∧ Λ₁ ≠ Λ₂ ∧
        p ∈ Λ₁ ∧ Λ₁ ⊆ flatHull (insert p L) \ L ∧
        p ∈ Λ₂ ∧ Λ₂ ⊆ flatHull (insert p L) \ L) →
    IsHyperbolic X

end Liner
