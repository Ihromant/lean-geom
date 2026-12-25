import LeanGeom.Liner.Vectors.FunVectorsTranslations

/-!
# Question 14.5.5 (*Liner Geometry*, Chapter 14, §14.5)

Let `v` be a functional vector in an affine space `X`, and let `ab`, `xy` be translation
equivalent pairs in `X`. Setting `b' := v(b)` and `y' := v(y)`, are the pairs `ab'` and `xy'`
translation equivalent?
-/

namespace Liner

universe u

/-- Question 14.5.5: Does the group of functional vectors act on the set of all vectors
by translating the second endpoint? -/
def Question_14_5_5 : Prop :=
  ∀ {X : Type u} [Liner X], IsAffineSpace X →
    ∀ {v : Set (X × X)} (hv : IsFunVector v) {a b x y : X},
      TraEquiv a b x y → TraEquiv a (funVecApply hv b) x (funVecApply hv y)

end Liner
