import LeanGeom.Liner.VectorAlgebra

/-!
# Open Problems (Chapter 17)

Formalized open problems from Chapter 17 of *Liner Geometry*:
- `Problem_17_3_4` (**Problem 17.3.4**): Is every prime affine space Desarguesian?
- `Problem_17_3_6` (**Problem 17.3.6**): Is every finite affine space prime-power?
- `Problem_17_3_7` (**Problem 17.3.7**): Does there exist an affine space `X` with
  `rank (funVecOrbit X o) ≥ 3` whose functional vector group is torsion-free and non-divisible?
-/

open scoped Cardinal

universe u

namespace Liner

/-- **Problem 17.3.4**: Is every prime affine space Desarguesian? -/
def Problem_17_3_4 : Prop :=
  ∀ (X : Type u) [Liner X], IsAffineSpace X → IsPrimeLiner X → IsDesarguesian X

/-- **Problem 17.3.6**: Is every finite affine space prime-power? -/
def Problem_17_3_6 : Prop :=
  ∀ (X : Type u) [Liner X] [Finite X], IsAffineSpace X → IsPrimePowerLiner X

/-- **Problem 17.3.7**: Is there a (necessarily infinite) affine space `X` such that
`rank (funVecOrbit X o) ≥ 3` and the group `(FunVector X, +)` is torsion-free and
non-divisible? -/
def Problem_17_3_7 : Prop :=
  ∃ (X : Type u) (_ : Liner X) (hAffSp : IsAffineSpace X) (o : X),
    (3 : Cardinal.{u}) ≤ rank (funVecOrbit X o) ∧
    letI := funVectorGroup hAffSp
    (∀ (v : FunVector X) (n : ℕ), 0 < n → v ^ n = 1 → v = 1) ∧
    ¬ (∀ (v : FunVector X) (n : ℕ), 0 < n → ∃ w : FunVector X, w ^ n = v)

end Liner
