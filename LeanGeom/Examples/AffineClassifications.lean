import Mathlib.Data.ZMod.Basic
import LeanGeom.Liner.AffineClassifications.DiagScalePowers

/-!
# Counterexamples Showing `𝔽₃` and `𝔽₄` Must Be Ruled Out in Proposition 33.7.9

The book's inductive proof of Proposition 33.7.9 deduces `(c^{n+1})^{\circ(n+1)} = c` from
`c^{n+1} = c ∘ (c^{-(n+1)})^{\circ n}`, which silently assumes `c^{n+1} ≠ 1`.

This file verifies that both `𝔽₃` (`ZMod 3`) and `𝔽₄` satisfy:
- `IsHorizScale` and `IsDiagScale`,
- `c + c⁻¹ = 1` and `c ∘ c⁻¹ = 0` for all `c ∉ {0, 1}` (Prop 33.7.4 (3)),
- and yet fail Proposition 33.7.9:
  - `𝔽₃` has `c = 2 ∉ {0, 1}` with `c² = 1` and `(c²)^{\circ 2} = 1 ≠ c`;
  - `𝔽₄` has `c = a ∉ {0, 1}` with `c³ = 1` and `(c³)^{\circ 3} = 1 ≠ c`.

Consequently, any valid proof of Proposition 33.7.9 must use `¬ M.IsCorps` or `|R| > 4`.
-/

namespace Liner

section DivisionRingHelpers

variable {K : Type} [Field K]

private lemma ofDivisionRing_plus (x y : K) :
    (Ternar.ofDivisionRing (K := K)).plus x y = x + y := by
  change x * 1 + y = x + y; rw [mul_one]

private lemma ofDivisionRing_dot (x y : K) :
    (Ternar.ofDivisionRing (K := K)).dot x y = x * y := by
  change x * y + 0 = x * y; rw [add_zero]

private lemma ofDivisionRing_lSub (a b : K) :
    (Ternar.ofDivisionRing (K := K)).lSub a b = b - a := by
  symm
  apply (Ternar.ofDivisionRing (K := K)).lSub_unique
  rw [ofDivisionRing_plus, add_sub_cancel]

private lemma ofDivisionRing_dit (x y : K) :
    (Ternar.ofDivisionRing (K := K)).dit x y = x + (y - y * x) := by
  rw [Ternar.dit, ofDivisionRing_plus, ofDivisionRing_lSub, ofDivisionRing_dot]

private lemma ofDivisionRing_dotInv (x : K) :
    (Ternar.ofDivisionRing (K := K)).dotInv x = x⁻¹ := by
  by_cases hx : x = 0
  · subst hx; rw [inv_zero]; exact (Ternar.ofDivisionRing (K := K)).dotInv_zero
  · symm
    apply (Ternar.ofDivisionRing (K := K)).dotInv_unique hx
    rw [ofDivisionRing_dot, mul_inv_cancel₀ hx]
    rfl

private lemma ofDivisionRing_isHorizScale :
    (Ternar.ofDivisionRing (K := K)).IsHorizScale := by
  intro x a b c
  change x * (c * a + 0) + b = (x * c + 0) * a + b
  rw [add_zero, add_zero, mul_assoc]

private lemma ofDivisionRing_isDiagScale :
    (Ternar.ofDivisionRing (K := K)).IsDiagScale := by
  intro a b c x
  simp only [ofDivisionRing_plus, ofDivisionRing_dot, ofDivisionRing_lSub]
  ring

end DivisionRingHelpers

/-! ### Counterexample 1: `𝔽₃ = ZMod 3` (fails Prop 33.7.9 at `n = 2`) -/

section GF3

private abbrev M3 : Ternar (ZMod 3) := Ternar.ofDivisionRing

theorem gf3_satisfies_33_7_4_to_8_and_fails_33_7_9 :
    M3.IsHorizScale ∧ M3.IsDiagScale ∧
    (∀ c : ZMod 3, c ≠ M3.zero → c ≠ M3.one →
      M3.plus c (M3.dotInv c) = M3.one ∧ M3.dit c (M3.dotInv c) = M3.zero) ∧
    ∃ c : ZMod 3, c ≠ M3.zero ∧ c ≠ M3.one ∧
      M3.dotPow c 2 = M3.one ∧ M3.ditPow (M3.dotPow c 2) 2 ≠ c := by
  refine ⟨ofDivisionRing_isHorizScale, ofDivisionRing_isDiagScale, ?_, 2, by decide, by decide,
    ?_, ?_⟩
  · intro c hc0 hc1
    rw [ofDivisionRing_plus, ofDivisionRing_dit, ofDivisionRing_dotInv]
    fin_cases c
    · exact (hc0 rfl).elim
    · exact (hc1 rfl).elim
    · have hinv : (2 : ZMod 3)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
      change (2 : ZMod 3) + (2 : ZMod 3)⁻¹ = 1 ∧
        (2 : ZMod 3) + ((2 : ZMod 3)⁻¹ - (2 : ZMod 3)⁻¹ * 2) = 0
      rw [hinv]
      decide
  · change (((1 : ZMod 3) * 2 + 0) * 2 + 0) = 1
    decide
  · have hpow2 : M3.dotPow (2 : ZMod 3) 2 = M3.one := by
      change (((1 : ZMod 3) * 2 + 0) * 2 + 0) = 1
      decide
    rw [hpow2, M3.ditPow_one_base (by omega)]
    decide

end GF3

/-! ### Counterexample 2: `𝔽₄` (fails Prop 33.7.9 at `n = 3`) -/

section GF4

/-- The 4-element field `𝔽₄ = {0, 1, a, b}` with `a² = b`, `a + 1 = b`, `a · b = 1`. -/
inductive F4 : Type
  | z | o | a | b
  deriving DecidableEq

instance : Zero F4 := ⟨.z⟩
instance : One F4 := ⟨.o⟩

private def F4.add : F4 → F4 → F4
  | .z, y => y
  | x, .z => x
  | .o, .o => .z
  | .o, .a => .b
  | .o, .b => .a
  | .a, .o => .b
  | .a, .a => .z
  | .a, .b => .o
  | .b, .o => .a
  | .b, .a => .o
  | .b, .b => .z

private def F4.mul : F4 → F4 → F4
  | .z, _ => .z
  | _, .z => .z
  | .o, y => y
  | x, .o => x
  | .a, .a => .b
  | .a, .b => .o
  | .b, .a => .o
  | .b, .b => .a

private def F4.inv : F4 → F4
  | .z => .z
  | .o => .o
  | .a => .b
  | .b => .a

instance : Add F4 := ⟨F4.add⟩
instance : Mul F4 := ⟨F4.mul⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨F4.add⟩
instance : Inv F4 := ⟨F4.inv⟩

instance : Field F4 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl
  add_assoc := by intro u v w; cases u <;> cases v <;> cases w <;> rfl
  zero_add := by intro u; cases u <;> rfl
  add_zero := by intro u; cases u <;> rfl
  add_comm := by intro u v; cases u <;> cases v <;> rfl
  neg_add_cancel := by intro u; cases u <;> rfl
  sub_eq_add_neg := by intro u v; cases u <;> cases v <;> rfl
  mul_assoc := by intro u v w; cases u <;> cases v <;> cases w <;> rfl
  one_mul := by intro u; cases u <;> rfl
  mul_one := by intro u; cases u <;> rfl
  mul_comm := by intro u v; cases u <;> cases v <;> rfl
  left_distrib := by intro u v w; cases u <;> cases v <;> cases w <;> rfl
  right_distrib := by intro u v w; cases u <;> cases v <;> cases w <;> rfl
  zero_mul := by intro u; cases u <;> rfl
  mul_zero := by intro u; cases u <;> rfl
  exists_pair_ne := ⟨.z, .o, by decide⟩
  mul_inv_cancel := by intro u hu; cases u <;> first | exact (hu rfl).elim | rfl
  inv_zero := rfl

private abbrev M4 : Ternar F4 := Ternar.ofDivisionRing

theorem gf4_satisfies_33_7_4_to_8_and_fails_33_7_9 :
    M4.IsHorizScale ∧ M4.IsDiagScale ∧
    (∀ c : F4, c ≠ M4.zero → c ≠ M4.one →
      M4.plus c (M4.dotInv c) = M4.one ∧ M4.dit c (M4.dotInv c) = M4.zero) ∧
    ∃ c : F4, c ≠ M4.zero ∧ c ≠ M4.one ∧
      M4.dotPow c 3 = M4.one ∧ M4.ditPow (M4.dotPow c 3) 3 ≠ c := by
  refine ⟨ofDivisionRing_isHorizScale, ofDivisionRing_isDiagScale, ?_, F4.a, by decide, by decide,
    ?_, ?_⟩
  · intro c hc0 hc1
    rw [ofDivisionRing_plus, ofDivisionRing_dit, ofDivisionRing_dotInv]
    cases c
    · exact (hc0 rfl).elim
    · exact (hc1 rfl).elim
    · decide
    · decide
  · change (((((1 : F4) * F4.a + 0) * F4.a + 0) * F4.a + 0)) = 1
    decide
  · have hpow3 : M4.dotPow F4.a 3 = M4.one := by
      change (((((1 : F4) * F4.a + 0) * F4.a + 0) * F4.a + 0)) = 1
      decide
    rw [hpow3, M4.ditPow_one_base (by omega)]
    decide

end GF4

end Liner
