import LeanGeom.Liner.Automorphisms.Hypersymmetric

/-!
# Open Problems on Special Automorphisms of Liners (Chapter 12)

Formalizes the open problems from Chapter 12:
- `Problem_12_2_12`: Divisibility of `Tra(X)` when `‖{T(o) : T ∈ Tra(X)}‖ ≥ 3` and every
  non-identity translation has infinite order.
- `Problem_12_2_18` / `Problem_12_2_18_finite`: Realizing an arbitrary finite group `G` as
  `Tra(X)` of a (finite) Playfair plane `X`.
- `Problem_12_2_19`: Realizing an arbitrary group `G` as `Aut(X) = Tra(X)` of a Playfair
  plane `X`.
- `Problem_12_3_9`: Existence of an affine plane `X` with `Dil(X) ≠ Tra(X) · Dil_o(X)` for
  every `o ∈ X`.
-/

universe u

open scoped Cardinal

namespace Liner

/-- Problem 12.2.12: Let `X` be a proaffine regular liner such that
`‖{T(o) : T ∈ Tra(X)}‖ ≥ 3` for some `o ∈ X` and every non-identity translation of `X` has
infinite order in `Tra(X)`. Is `Tra(X)` divisible? -/
def Problem_12_2_12 : Prop :=
  ∀ (X : Type u) [Liner X], IsProaffine X → IsRegular X →
    (∃ o : X, (3 : Cardinal.{u}) ≤
      rank {y : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = y}) →
    (∀ T : LinerEquiv X X, IsTranslation T → T ≠ 1 → ∀ n : ℕ, 0 < n → T ^ n ≠ 1) →
    ∀ T : LinerEquiv X X, IsTranslation T → ∀ n : ℕ, 0 < n →
      ∃ S : LinerEquiv X X, IsTranslation S ∧ S ^ n = T

/-- Problem 12.2.18: For every finite group `G`, does there exist a Playfair plane `X` whose
translation group `Tra(X)` is isomorphic to `G`? -/
def Problem_12_2_18 : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    ∃ (X : Type u) (_ : Liner X), IsPlayfair X ∧ IsPlaneLiner X ∧
      ∃ φ : G → LinerEquiv X X, Function.Injective φ ∧
        (∀ g h : G, φ (g * h) = φ g * φ h) ∧
        Set.range φ = {T : LinerEquiv X X | IsTranslation T}

/-- Problem 12.2.18 (finite plane variant): For every finite group `G`, does there exist a
finite Playfair plane `X` whose translation group `Tra(X)` is isomorphic to `G`? -/
def Problem_12_2_18_finite : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    ∃ (X : Type u) (_ : Liner X), Finite X ∧ IsPlayfair X ∧ IsPlaneLiner X ∧
      ∃ φ : G → LinerEquiv X X, Function.Injective φ ∧
        (∀ g h : G, φ (g * h) = φ g * φ h) ∧
        Set.range φ = {T : LinerEquiv X X | IsTranslation T}

/-- Problem 12.2.19: For every group `G`, does there exist a Playfair plane `X` such that
`Aut(X) = Tra(X)` and `Aut(X) ≅ G`? -/
def Problem_12_2_19 : Prop :=
  ∀ (G : Type u) [Group G],
    ∃ (X : Type u) (_ : Liner X), IsPlayfair X ∧ IsPlaneLiner X ∧
      (∀ A : LinerEquiv X X, IsTranslation A) ∧
      ∃ φ : G → LinerEquiv X X, Function.Bijective φ ∧
        (∀ g h : G, φ (g * h) = φ g * φ h)

/-- Problem 12.3.9: Does there exist an affine plane `X` such that
`Dil(X) ≠ Tra(X) · Dil_o(X)` for every point `o ∈ X`? -/
def Problem_12_3_9 : Prop :=
  ∃ (X : Type u) (_ : Liner X), IsAffine X ∧ IsPlaneLiner X ∧
    ∀ o : X, ∃ D : LinerEquiv X X, IsDilation D ∧
      ∀ T H : LinerEquiv X X, IsTranslation T → IsDilation H → H o = o → D ≠ T * H

end Liner
