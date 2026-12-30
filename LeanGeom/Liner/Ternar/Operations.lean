import Mathlib.Algebra.Field.Defs
import LeanGeom.Liner.Ternar.Morphisms

/-!
# Operations, Triloops, and Biloops of Ternars (Chapter 27, §27.4–27.6)

Formalizes the plus, puls, and dot operations on ternars, linear ternars,
abstract loops and 0-loops, triloops, and biloops.

## Main definitions
- `Liner.Ternar.plus`, `Liner.Ternar.puls`, `Liner.Ternar.dot` (§27.4)
- `Liner.Ternar.IsPlusEqPuls` (Def 27.4.1), `Liner.Ternar.IsLinear` (Def 27.4.2)
- `Liner.IsLoop`, `Liner.IsZeroLoop` (§27.4)
- `Liner.Triloop` (Def 27.5.1), `Liner.Triloop.IsPlanar`, `Liner.Triloop.IsConcurrent` (Def 27.5.3)
- `Liner.Biloop` (Def 27.6.1), `Liner.Biloop.IsPlanar`, `Liner.Biloop.IsLinear`,
  `Liner.Biloop.IsConcurrent` (Def 27.6.6)
- `Liner.BiloopIsotopism` (Def 27.6.13)

## Main results
- `Liner.Ternar.isLinear_tfae` (Prop 27.4.3)
- `Liner.Ternar.ofDivisionRing`, `Liner.Ternar.ofDivisionRing_isLinear` (Ex 27.4.4)
- `Liner.isLoop_units_of_isZeroLoop` (Ex 27.4.6)
- `Liner.Ternar.operations_properties` (Thm 27.4.7)
- `Liner.AffineBase.plus_self_eq_zero_iff` (Lem 27.4.8)
- `Liner.Triloop.IsPlanar.isPlusOnePuls_and_isConcurrent` (Prop 27.5.4)
- `Liner.Triloop.IsPlanar.toBiloop` (Prop 27.6.7)
- `Liner.Triloop.isConcurrent_iff_toBiloop` (Prop 27.6.8)
- `Liner.Biloop.isLinear_iff` (Prop 27.6.12)
- `Liner.Ternar.isotopic_iff_biloopIsotopism_of_isLinear` (Prop 27.6.14)
-/

universe u

namespace Liner

/-! ### §27.4. The plus, puls, and dot operations in ternars -/

namespace Ternar

variable {R : Type u} (M : Ternar R)

/-- The plus operation `x + b := T(x, 1, b)`. -/
def plus (x b : R) : R := M.T x M.one b

/-- The puls operation `x ∇ b := T(1, x, b)`. -/
def puls (x b : R) : R := M.T M.one x b

/-- The dot operation `x · a := T(x, a, 0)`. -/
def dot (x a : R) : R := M.T x a M.zero

/-- Definition 27.4.1: A ternar is `plus=puls` if `plus` and `puls` coincide. -/
def IsPlusEqPuls : Prop :=
  ∀ x b : R, M.plus x b = M.puls x b

/-- Definition 27.4.2: A ternar is linear if `T(x, a, b) = (x · a) + b = (x · a) ∇ b`. -/
def IsLinear : Prop :=
  ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b ∧ M.T x a b = M.puls (M.dot x a) b

/-- Proposition 27.4.3: Equivalent characterizations of linear ternars. -/
theorem isLinear_tfae :
    List.TFAE
      [ M.IsLinear,
        ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b,
        ∀ x a b : R, M.T x a b = M.puls (M.dot x a) b,
        M.IsPlusEqPuls ∧ ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b ] := by
  tfae_have 1 → 4 := by
    intro h
    refine ⟨?_, fun x a b => (h x a b).1⟩
    intro x b
    have h1 := h x M.one b
    have h2 := h M.one x b
    have hdot1 : M.dot x M.one = x := M.t1_one_right x
    have hdot2 : M.dot M.one x = x := M.t1_one_left x
    rw [hdot1] at h1
    rw [hdot2] at h2
    exact h1.2.trans h2.2.symm
  tfae_have 4 → 1 := by
    rintro ⟨hpp, hlin⟩ x a b
    exact ⟨hlin x a b, (hlin x a b).trans (hpp (M.dot x a) b)⟩
  tfae_have 4 → 2 := fun h => h.2
  tfae_have 4 → 3 := fun ⟨hpp, hlin⟩ x a b => (hlin x a b).trans (hpp (M.dot x a) b)
  tfae_have 2 → 4 := by
    intro h
    refine ⟨?_, h⟩
    intro x b
    calc M.plus x b = M.T x M.one b := rfl
      _ = M.plus (M.dot x M.one) b := h x M.one b
      _ = M.plus x b := by rw [dot, M.t1_one_right]
      _ = M.plus (M.dot M.one x) b := by rw [dot, M.t1_one_left]
      _ = M.T M.one x b := (h M.one x b).symm
      _ = M.puls x b := rfl
  tfae_have 3 → 4 := by
    intro h
    have hpp : M.IsPlusEqPuls := by
      intro x b
      calc M.plus x b = M.T x M.one b := rfl
        _ = M.puls (M.dot x M.one) b := h x M.one b
        _ = M.puls x b := by rw [dot, M.t1_one_right]
    refine ⟨hpp, fun x a b => (h x a b).trans (hpp (M.dot x a) b).symm⟩
  tfae_finish

/-- Example 27.4.4: Every division ring (corps) is a linear ternar under
`T(x, a, b) = x * a + b`. -/
def ofDivisionRing {K : Type u} [DivisionRing K] : Ternar K where
  T x a b := x * a + b
  zero := 0
  one := 1
  zero_ne_one := _root_.zero_ne_one
  t1_zero_right x b := by simp
  t1_zero_left x b := by simp
  t1_one_right x := by simp
  t1_one_left x := by simp
  t2 a x y := by
    refine ⟨y - x * a, by simp, ?_⟩
    intro b hb
    rw [← hb]
    simp
  t3 a b c d hac := by
    have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
    refine ⟨(d - b) * (a - c)⁻¹, ?_, ?_⟩
    · have h1 : (d - b) * (a - c)⁻¹ * (a - c) = d - b := by
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      have h2 : (d - b) * (a - c)⁻¹ * a - (d - b) * (a - c)⁻¹ * c = d - b := by
        rw [← mul_sub, h1]
      dsimp only
      rw [add_comm ((d - b) * (a - c)⁻¹ * c) d]
      exact sub_eq_sub_iff_add_eq_add.mp h2
    · intro x hx
      have h1 : x * (a - c) = d - b := by
        rw [mul_sub, sub_eq_sub_iff_add_eq_add, add_comm d (x * c)]
        exact hx
      calc x = x * ((a - c) * (a - c)⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
        _ = (x * (a - c)) * (a - c)⁻¹ := by rw [mul_assoc]
        _ = (d - b) * (a - c)⁻¹ := by rw [h1]
  t4 x₁ y₁ x₂ y₂ hne := by
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    let a := (x₁ - x₂)⁻¹ * (y₁ - y₂)
    let b := y₁ - x₁ * a
    refine ⟨(a, b), ⟨by simp [b], ?_⟩, ?_⟩
    · have h1 : (x₁ - x₂) * a = y₁ - y₂ := by
        dsimp only [a]
        rw [← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      have h2 : x₁ * a - x₂ * a = y₁ - y₂ := by
        rwa [sub_mul] at h1
      dsimp only [b]
      rw [← add_sub_assoc, add_comm (x₂ * a) y₁, ← sub_eq_sub_iff_add_eq_add.mp h2,
        add_sub_cancel_left]
    · rintro ⟨a', b'⟩ ⟨h1, h2⟩
      have ha' : a' = a := by
        have h3 : (x₁ - x₂) * a' = y₁ - y₂ := by
          rw [sub_mul, ← h1, ← h2, add_sub_add_right_eq_sub]
        dsimp only [a]
        calc a' = (x₁ - x₂)⁻¹ * ((x₁ - x₂) * a') := by
              rw [← mul_assoc, inv_mul_cancel₀ hsub, one_mul]
          _ = (x₁ - x₂)⁻¹ * (y₁ - y₂) := by rw [h3]
      subst ha'
      have hb' : b' = b := by
        dsimp only [b]
        rw [← h1]
        simp
      exact Prod.ext rfl hb'

lemma ofDivisionRing_isLinear {K : Type u} [DivisionRing K] :
    (ofDivisionRing (K := K)).IsLinear := by
  intro x a b
  simp [ofDivisionRing, plus, puls, dot]

end Ternar

/-- A loop is a unital magma in which left and right equations have unique solutions (§27.4). -/
def IsLoop {M : Type u} (op : M → M → M) (e : M) : Prop :=
  (∀ x : M, op e x = x ∧ op x e = x) ∧
  (∀ a b : M, ∃! x : M, op x a = b) ∧
  (∀ a b : M, ∃! y : M, op a y = b)

/-- A 0-loop is a unital 0-magma in which non-zero left and right equations have unique solutions
(§27.4). -/
def IsZeroLoop {M : Type u} (op : M → M → M) (z e : M) : Prop :=
  (∀ x : M, op e x = x ∧ op x e = x) ∧
  (∀ x : M, op x z = z ∧ op z x = z) ∧
  (∀ a : M, a ≠ z → ∀ b : M, (∃! x : M, op x a = b) ∧ (∃! y : M, op a y = b))

/-- Exercise 27.4.6: For every 0-loop `(M, op, z, e)` with `z ≠ e`, `M \ {z}` is a loop. -/
theorem isLoop_units_of_isZeroLoop {M : Type u} {op : M → M → M} {z e : M}
    (hze : z ≠ e) (h : IsZeroLoop op z e) :
    IsLoop (M := {x : M // x ≠ z})
      (fun x y => ⟨op x.1 y.1, by
        intro h0
        have huniq := (h.2.2 y.1 y.2 z).1
        exact x.2 (huniq.unique h0 (h.2.1 y.1).2)⟩)
      ⟨e, hze.symm⟩ := by
  refine ⟨fun x => ⟨Subtype.ext (h.1 x.1).1, Subtype.ext (h.1 x.1).2⟩, ?_, ?_⟩
  · intro a b
    obtain ⟨x, hx, huniq⟩ := (h.2.2 a.1 a.2 b.1).1
    have hxne : x ≠ z := by
      intro hxz
      subst hxz
      exact b.2 ((h.2.1 a.1).2.symm.trans hx).symm
    refine ⟨⟨x, hxne⟩, Subtype.ext hx, ?_⟩
    intro x' hx'
    exact Subtype.ext (huniq x'.1 (congrArg Subtype.val hx'))
  · intro a b
    obtain ⟨y, hy, huniq⟩ := (h.2.2 a.1 a.2 b.1).2
    have hyne : y ≠ z := by
      intro hyz
      subst hyz
      exact b.2 ((h.2.1 a.1).1.symm.trans hy).symm
    refine ⟨⟨y, hyne⟩, Subtype.ext hy, ?_⟩
    intro y' hy'
    exact Subtype.ext (huniq y'.1 (congrArg Subtype.val hy'))

/-- Theorem 27.4.7: In any ternar `M`, `(R, +)` and `(R, ∇)` are loops with neutral element `0`,
`(R, ·)` is a 0-loop with zero `0` and identity `1`, `1 + x = 1 ∇ x`, and `x · a = x + b` has a
unique solution for every `a ≠ 1` and `b`. -/
theorem Ternar.operations_properties {R : Type u} (M : Ternar R) :
    IsLoop M.plus M.zero ∧
    IsLoop M.puls M.zero ∧
    IsZeroLoop M.dot M.zero M.one ∧
    (∀ x : R, M.plus M.one x = M.puls M.one x) ∧
    (∀ a : R, a ≠ M.one → ∀ b : R, ∃! x : R, M.dot x a = M.plus x b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x => ⟨M.t1_zero_left M.one x, M.t1_one_right x⟩, ?_, fun a b => M.t2 M.one a b⟩
    intro a b
    obtain ⟨x, hx, huniq⟩ := M.t3 M.one a M.zero b M.zero_ne_one.symm
    rw [M.t1_zero_right] at hx
    refine ⟨x, hx, fun x' hx' => huniq x' (by dsimp only; rw [M.t1_zero_right]; exact hx')⟩
  · refine ⟨fun x => ⟨M.t1_zero_right M.one x, M.t1_one_left x⟩, ?_, fun a b => M.t2 a M.one b⟩
    intro a b
    obtain ⟨⟨x, c⟩, ⟨h1, h2⟩, huniq⟩ := M.t4 M.one b M.zero a M.zero_ne_one.symm
    rw [M.t1_zero_left] at h2
    subst h2
    refine ⟨x, h1, ?_⟩
    intro x' hx'
    have hpair : (x', c) = (x, c) := huniq (x', c) ⟨hx', M.t1_zero_left x' c⟩
    exact (Prod.mk.inj hpair).1
  · refine ⟨fun x => ⟨M.t1_one_left x, M.t1_one_right x⟩,
      fun x => ⟨M.t1_zero_right x M.zero, M.t1_zero_left x M.zero⟩, ?_⟩
    intro a ha b
    constructor
    · obtain ⟨x, hx, huniq⟩ := M.t3 a M.zero M.zero b ha
      rw [M.t1_zero_right] at hx
      exact ⟨x, hx, fun x' hx' => huniq x' (by dsimp only; rw [M.t1_zero_right]; exact hx')⟩
    · obtain ⟨⟨y, c⟩, ⟨h1, h2⟩, huniq⟩ := M.t4 a b M.zero M.zero ha
      rw [M.t1_zero_left] at h2
      subst h2
      refine ⟨y, h1, ?_⟩
      intro y' hy'
      have hpair : (y', M.zero) = (y, M.zero) := huniq (y', M.zero) ⟨hy', M.t1_zero_left y' M.zero⟩
      exact (Prod.mk.inj hpair).1
  · intro x
    rfl
  · intro a ha b
    exact M.t3 a M.zero M.one b ha

/-- Lemma 27.4.8: In a based affine plane `(X, B)`, for any `x ∈ Δ`,
`x + x = o` iff `line (o, x) (x, o) ∥ line (o, o) (x, x)`. -/
lemma AffineBase.plus_self_eq_zero_iff {X : Type u} [Liner X] (hAP : IsAffinePlane X)
    (B : AffineBase X) (x : B.diag hAP) :
    (B.toTernar hAP).plus x x = B.oDiag hAP ↔
      IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
              ((B.coordChart hAP).symm (x, B.oDiag hAP)))
        (line B.o x.1) := by
  by_cases hx : x = B.oDiag hAP
  · subst hx
    have ho : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
      rw [← B.coordChart_o hAP, (B.coordChart hAP).symm_apply_apply]
    rw [ho]
    exact ⟨fun _ => isParallel_refl _, fun _ => (B.toTernar hAP).t1_zero_left _ _⟩
  · have hxo : B.o ≠ x.1 := fun h => hx (Subtype.ext h.symm)
    have hdiag_eq : line B.o x.1 = B.diag hAP :=
      (B.isLine_diag hAP).line_eq (B.o_mem_diag hAP) x.2 hxo
    set y := (B.toTernar hAP).plus x x
    set p₁ := (B.coordChart hAP).symm (B.oDiag hAP, x)
    set p₂ := (B.coordChart hAP).symm (x, y)
    have hp12 : p₁ ≠ p₂ := by
      intro h
      have h1 := congrArg (B.coordChart hAP) h
      rw [(B.coordChart hAP).apply_symm_apply, (B.coordChart hAP).apply_symm_apply] at h1
      exact hx (Prod.mk.inj h1).1.symm
    have hL : line p₁ p₂ = B.affineLine hAP (B.eDiag hAP) x :=
      (B.affineLine_spec hAP (B.eDiag hAP) x).1.line_eq
        (B.affineLine_spec hAP (B.eDiag hAP) x).2.1
        ((B.fromCoord_mem_affineLine_iff hAP x (B.eDiag hAP) x y).mpr rfl) hp12
    have hpar_y : IsParallel (line p₁ p₂) (line B.o x.1) := by
      rw [hL, hdiag_eq, ← B.slopeLine_e hAP]
      exact (B.affineLine_spec hAP (B.eDiag hAP) x).2.2
    constructor
    · intro hy
      rw [← hy]
      exact hpar_y
    · intro hpar
      set q₂ := (B.coordChart hAP).symm (x, B.oDiag hAP)
      have hpq : p₁ ≠ q₂ := by
        intro h
        have h1 := congrArg (B.coordChart hAP) h
        rw [(B.coordChart hAP).apply_symm_apply, (B.coordChart hAP).apply_symm_apply] at h1
        exact hx (Prod.mk.inj h1).1.symm
      have hpar' : IsParallel (line p₁ q₂) (B.slopeLine hAP (B.eDiag hAP)) := by
        rw [B.slopeLine_e hAP, ← hdiag_eq]
        exact hpar
      have heq : line p₁ q₂ = B.affineLine hAP (B.eDiag hAP) x :=
        parallelThrough_unique hAP (B.isLine_slopeLine hAP (B.eDiag hAP))
          ⟨p₁, q₂, hpq, rfl⟩ (refl_left p₁ q₂) hpar'
      have hq2 : q₂ ∈ B.affineLine hAP (B.eDiag hAP) x := heq ▸ refl_right p₁ q₂
      exact ((B.fromCoord_mem_affineLine_iff hAP x (B.eDiag hAP) x (B.oDiag hAP)).mp hq2).symm

/-! ### §27.5. Triloops -/

/-- Definition 27.5.1: A triloop `(R, +, ∇, ·, 0, 1)`. -/
structure Triloop (R : Type u) where
  add : R → R → R
  puls : R → R → R
  mul : R → R → R
  zero : R
  one : R
  zero_ne_one : zero ≠ one
  tl0 : ∀ x : R, add x zero = x ∧ add zero x = x
  tl1 : ∀ a b : R, (∃! x : R, add x a = b) ∧ (∃! y : R, add a y = b)
  tl2 : ∀ x : R, puls x zero = x ∧ puls zero x = x
  tl3 : ∀ a b : R, (∃! x : R, puls x a = b) ∧ (∃! y : R, puls a y = b)
  tl4 : ∀ x : R, mul x zero = zero ∧ mul zero x = zero ∧ mul x one = x ∧ mul one x = x
  tl5 : ∀ a : R, a ≠ zero → ∀ b : R, (∃! x : R, mul x a = b) ∧ (∃! y : R, mul a y = b)

/-- The triloop of a ternar (Theorem 27.4.7). -/
def Ternar.toTriloop {R : Type u} (M : Ternar R) : Triloop R :=
  let h := M.operations_properties
  { add := M.plus
    puls := M.puls
    mul := M.dot
    zero := M.zero
    one := M.one
    zero_ne_one := M.zero_ne_one
    tl0 := fun x => ⟨(h.1.1 x).2, (h.1.1 x).1⟩
    tl1 := fun a b => ⟨h.1.2.1 a b, h.1.2.2 a b⟩
    tl2 := fun x => ⟨(h.2.1.1 x).2, (h.2.1.1 x).1⟩
    tl3 := fun a b => ⟨h.2.1.2.1 a b, h.2.1.2.2 a b⟩
    tl4 := fun x => ⟨(h.2.2.1.2.1 x).1, (h.2.2.1.2.1 x).2,
      (h.2.2.1.1 x).2, (h.2.2.1.1 x).1⟩
    tl5 := h.2.2.1.2.2 }

namespace Triloop

variable {R : Type u} (L : Triloop R)

/-- Definition 27.5.3 (1): A triloop is `plus=puls` if `add = puls`. -/
def IsPlusEqPuls : Prop :=
  ∀ x y : R, L.add x y = L.puls x y

/-- Definition 27.5.3 (2): A triloop is `plus-1-puls` if `1 + y = 1 ∇ y` for all `y`. -/
def IsPlusOnePuls : Prop :=
  ∀ y : R, L.add L.one y = L.puls L.one y

/-- Definition 27.5.3 (3): A triloop is planar if it is the triloop of some ternar. -/
def IsPlanar : Prop :=
  ∃ M : Ternar R, M.toTriloop = L

/-- Definition 27.5.3 (4): A triloop is concurrent if `x · a = x + b` has a unique solution
for all `a ≠ 1` and `b`. -/
def IsConcurrent : Prop :=
  ∀ a : R, a ≠ L.one → ∀ b : R, ∃! x : R, L.mul x a = L.add x b

lemma IsPlusEqPuls.isPlusOnePuls (h : L.IsPlusEqPuls) : L.IsPlusOnePuls :=
  fun y => h L.one y

/-- Proposition 27.5.4: Every planar triloop is plus-1-puls and concurrent. -/
theorem IsPlanar.isPlusOnePuls_and_isConcurrent (h : L.IsPlanar) :
    L.IsPlusOnePuls ∧ L.IsConcurrent := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨M.operations_properties.2.2.2.1, M.operations_properties.2.2.2.2⟩

end Triloop

/-! ### §27.6. Biloops -/

/-- Definition 27.6.1: A biloop `(R, +, ·, 0, 1)`. -/
structure Biloop (R : Type u) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  zero_ne_one : zero ≠ one
  bl0 : ∀ x : R, add x zero = x ∧ add zero x = x
  bl1 : ∀ a b : R, (∃! x : R, add x a = b) ∧ (∃! y : R, add a y = b)
  bl2 : ∀ x : R, mul x zero = zero ∧ mul zero x = zero ∧ mul x one = x ∧ mul one x = x
  bl3 : ∀ a : R, a ≠ zero → ∀ b : R, (∃! x : R, mul x a = b) ∧ (∃! y : R, mul a y = b)

/-- Definition 27.6.5 (1): The biloop `(R, +, ·)` of a triloop `(R, +, ∇, ·)`. -/
def Triloop.toBiloop {R : Type u} (L : Triloop R) : Biloop R where
  add := L.add
  mul := L.mul
  zero := L.zero
  one := L.one
  zero_ne_one := L.zero_ne_one
  bl0 := L.tl0
  bl1 := L.tl1
  bl2 := L.tl4
  bl3 := L.tl5

/-- Definition 27.6.5 (2): The `plus=puls` triloop `(R, +, +, ·)` of a biloop `(R, +, ·)`. -/
def Biloop.toTriloop {R : Type u} (B : Biloop R) : Triloop R where
  add := B.add
  puls := B.add
  mul := B.mul
  zero := B.zero
  one := B.one
  zero_ne_one := B.zero_ne_one
  tl0 := B.bl0
  tl1 := B.bl1
  tl2 := B.bl0
  tl3 := B.bl1
  tl4 := B.bl2
  tl5 := B.bl3

/-- The biloop `(R, +, ·)` of a ternar `M`. -/
def Ternar.toBiloop {R : Type u} (M : Ternar R) : Biloop R :=
  M.toTriloop.toBiloop

namespace Biloop

variable {R : Type u} (B : Biloop R)

/-- Definition 27.6.6 (1): A biloop is planar if it is the biloop of some ternar. -/
def IsPlanar : Prop :=
  ∃ M : Ternar R, M.toBiloop = B

/-- Definition 27.6.6 (2): A biloop is linear if `(x, a, b) ↦ (x · a) + b` turns it into a
ternar. -/
def IsLinear : Prop :=
  ∃ M : Ternar R, M.T = (fun x a b => B.add (B.mul x a) b) ∧
    M.zero = B.zero ∧ M.one = B.one

/-- Definition 27.6.6 (3): A biloop is concurrent if `x · a = x + b` has a unique solution
for all `a ≠ 1` and `b`. -/
def IsConcurrent : Prop :=
  ∀ a : R, a ≠ B.one → ∀ b : R, ∃! x : R, B.mul x a = B.add x b

/-- Every linear biloop is planar. -/
lemma IsLinear.isPlanar (h : B.IsLinear) : B.IsPlanar := by
  obtain ⟨M, hT, hz, ho⟩ := h
  refine ⟨M, ?_⟩
  rcases B with ⟨badd, bmul, bzero, bone, h01, hbl0, hbl1, hbl2, hbl3⟩
  dsimp only at hT hz ho
  subst hz ho
  have hadd : M.plus = badd := by
    funext x b
    change M.T x M.one b = badd x b
    rw [hT]
    dsimp only
    rw [(hbl2 x).2.2.1]
  have hmul : M.dot = bmul := by
    funext x a
    change M.T x a M.zero = bmul x a
    rw [hT]
    dsimp only
    rw [(hbl0 (bmul x a)).1]
  change Biloop.mk M.plus M.dot M.zero M.one _ _ _ _ _ =
    Biloop.mk badd bmul M.zero M.one _ _ _ _ _
  congr 1

/-- Every planar biloop is concurrent (Theorem 27.4.7). -/
lemma IsPlanar.isConcurrent (h : B.IsPlanar) : B.IsConcurrent := by
  obtain ⟨M, rfl⟩ := h
  exact M.operations_properties.2.2.2.2

/-- Proposition 27.6.12: A biloop is linear iff it satisfies the (T3) and (T4) equations for
`(x · a) + b`. -/
theorem isLinear_iff :
    B.IsLinear ↔
      (∀ a b c d : R, a ≠ c → ∃! x : R, B.add (B.mul x a) b = B.add (B.mul x c) d) ∧
      (∀ x₁ y₁ x₂ y₂ : R, x₁ ≠ x₂ →
        ∃! ab : R × R, B.add (B.mul x₁ ab.1) ab.2 = y₁ ∧ B.add (B.mul x₂ ab.1) ab.2 = y₂) := by
  constructor
  · rintro ⟨M, hT, _, _⟩
    refine ⟨?_, ?_⟩
    · intro a b c d hac
      simpa [hT] using M.t3 a b c d hac
    · intro x₁ y₁ x₂ y₂ hne
      simpa [hT] using M.t4 x₁ y₁ x₂ y₂ hne
  · rintro ⟨ht3, ht4⟩
    refine ⟨{
      T := fun x a b => B.add (B.mul x a) b
      zero := B.zero
      one := B.one
      zero_ne_one := B.zero_ne_one
      t1_zero_right := fun x b => by rw [(B.bl2 x).1, (B.bl0 b).2]
      t1_zero_left := fun x b => by rw [(B.bl2 x).2.1, (B.bl0 b).2]
      t1_one_right := fun x => by rw [(B.bl2 x).2.2.1, (B.bl0 x).1]
      t1_one_left := fun x => by rw [(B.bl2 x).2.2.2, (B.bl0 x).1]
      t2 := fun a x y => (B.bl1 (B.mul x a) y).2
      t3 := ht3
      t4 := ht4 }, rfl, rfl, rfl⟩

end Biloop

/-- Proposition 27.6.7: If a triloop is planar, then its biloop is planar. -/
theorem Triloop.IsPlanar.toBiloop {R : Type u} {L : Triloop R} (h : L.IsPlanar) :
    L.toBiloop.IsPlanar := by
  obtain ⟨M, rfl⟩ := h
  exact ⟨M, rfl⟩

/-- Proposition 27.6.8: A triloop is concurrent iff its biloop is concurrent. -/
theorem Triloop.isConcurrent_iff_toBiloop {R : Type u} (L : Triloop R) :
    L.IsConcurrent ↔ L.toBiloop.IsConcurrent :=
  Iff.rfl

/-- Definition 27.6.13: An isotopism `(F, G, H)` of biloops `B` and `B'`. -/
structure BiloopIsotopism {R R' : Type u} (B : Biloop R) (B' : Biloop R') where
  F : R ≃ R'
  G : R ≃ R'
  H : R ≃ R'
  map_op : ∀ x y z : R, H (B.add (B.mul x y) z) = B'.add (B'.mul (F x) (G y)) (H z)

/-- Proposition 27.6.14: Two linear ternars are isotopic iff their biloops are isotopic. -/
theorem Ternar.isotopic_iff_biloopIsotopism_of_isLinear {R R' : Type u}
    {M : Ternar R} {M' : Ternar R'} (hM : M.IsLinear) (hM' : M'.IsLinear) :
    Nonempty (TernarIsotopism M M') ↔ Nonempty (BiloopIsotopism M.toBiloop M'.toBiloop) := by
  constructor
  · rintro ⟨⟨F, G, H, hT⟩⟩
    refine ⟨⟨F, G, H, fun x y z => ?_⟩⟩
    change H (M.plus (M.dot x y) z) = M'.plus (M'.dot (F x) (G y)) (H z)
    rw [← (hM x y z).1, ← (hM' (F x) (G y) (H z)).1]
    exact hT x y z
  · rintro ⟨⟨F, G, H, hop⟩⟩
    refine ⟨⟨F, G, H, fun x y z => ?_⟩⟩
    rw [(hM x y z).1, (hM' (F x) (G y) (H z)).1]
    exact hop x y z

end Liner
