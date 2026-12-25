import LeanGeom.Liner.Scalars

/-!
# Problem 16.8.7

Formalization of Open Problem 16.8.7 from *Liner Geometry* (Chapter 16, §16.8):

> Is a finite affine space `X` Thalesian if for every `x, y ∈ X` there exists an automorphism
> `A : X → X` such that `A(x) = y` (and `Dil(X) ≠ {1_X}`)?
-/

namespace Liner

universe u

/-- **Problem 16.8.7 (unconditional version).** Is every finite point-transitive affine space
Thalesian? -/
def Problem_16_8_7 : Prop :=
  ∀ (X : Type u) [Liner X] [Finite X],
    IsAffineSpace X →
    (∀ x y : X, ∃ A : LinerEquiv X X, A x = y) →
    IsThalesian X

/-- **Problem 16.8.7 (with non-trivial dilations).** Is every finite point-transitive affine space
with `Dil(X) ≠ {1_X}` Thalesian? -/
def Problem_16_8_7_nontrivialDil : Prop :=
  ∀ (X : Type u) [Liner X] [Finite X],
    IsAffineSpace X →
    (∀ x y : X, ∃ A : LinerEquiv X X, A x = y) →
    (∃ D : LinerEquiv X X, IsDilation D ∧ D ≠ 1) →
    IsThalesian X

end Liner
