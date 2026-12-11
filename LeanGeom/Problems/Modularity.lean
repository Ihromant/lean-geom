import LeanGeom.Liner.Modularity

/-!
# Chapter 5 Open Questions and Problems

Formalization of the open questions and problems from Chapter 5 (§5.4, §5.6):
- `Question_5_4_5`: Is every affine ranked liner weakly modular?
- `Problem_5_6_11`: Is every finite balanced weakly regular liner of rank `≥ 4` proaffine?
- `Problem_5_6_14`: Is every finite balanced affine liner of rank `4` regular?
-/

universe u

namespace Liner.Problems

/-- **Question 5.4.5**: Is every affine ranked liner weakly modular? -/
def Question_5_4_5 : Prop :=
  ∀ (X : Type u) [Liner X], IsAffine X → IsRanked X → IsWeaklyModular X

/-- **Problem 5.6.11**: Is every finite balanced weakly regular liner of rank `≥ 4` proaffine? -/
def Problem_5_6_11 : Prop :=
  ∀ (X : Type u) [Liner X], Finite X → IsBalanced X → IsWeaklyRegular X →
    4 ≤ rank (Set.univ : Set X) → IsProaffine X

/-- **Problem 5.6.14**: Is every finite balanced affine liner of rank `4` regular? -/
def Problem_5_6_14 : Prop :=
  ∀ (X : Type u) [Liner X], Finite X → IsBalanced X → IsAffine X →
    rank (Set.univ : Set X) = 4 → IsRegular X

end Liner.Problems
