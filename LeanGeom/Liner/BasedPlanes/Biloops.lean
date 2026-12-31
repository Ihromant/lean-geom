import LeanGeom.Liner.Ternar.Operations
import LeanGeom.Liner.Playfair.Steiner
import LeanGeom.Liner.Playfair.CommMoufang
import LeanGeom.Liner.Loops.Alternative
import LeanGeom.Liner.Loops.Inversive
import LeanGeom.Liner.Loops.Bol
import LeanGeom.Liner.Loops.Moufang
import LeanGeom.Liner.Loops.MoufangTheorem
import LeanGeom.Liner.Loops.NormalSubloop
import LeanGeom.Liner.AlternativeRings.Basic
import LeanGeom.Liner.AlternativeRings.Artin

/-!
# Algebraic Properties of Biloops (Section 32.1)

Formalizes Definitions 32.1.1–32.1.2, 32.1.11, 32.1.14, Propositions 32.1.3, 32.1.5, 32.1.8–32.1.10,
and Corollary 32.1.6.

Note: Bruck–Slaby Theorem 29.10.2 (used for infinitude in Proposition 32.1.5 and Corollary 32.1.6)
is not yet formalized, so the infinitude part of Proposition 32.1.5 and Corollary 32.1.6 take it
as an explicit hypothesis `hBS`.
-/

namespace Liner

universe u

namespace Biloop

variable {R : Type u}

/-- The additive operation of a biloop is a loop with identity `B.zero`. -/
lemma isLoopOp_add (B : Biloop R) : IsLoopOp B.add B.zero :=
  ⟨B.bl0, fun a b => ⟨(B.bl1 a b).2, (B.bl1 a b).1⟩⟩

/-- Product of two nonzero elements in a biloop is nonzero. -/
lemma mul_ne_zero (B : Biloop R) {x y : R} (hx : x ≠ B.zero) (hy : y ≠ B.zero) :
    B.mul x y ≠ B.zero := by
  intro h
  have h1 : B.mul x B.zero = B.zero := (B.bl2 x).1
  exact hy ((B.bl3 x hx B.zero).2.unique h h1)

/-- The multiplicative operation restricted to `R* = {x // x ≠ B.zero}`. -/
def mulUnits (B : Biloop R) (x y : {z : R // z ≠ B.zero}) : {z : R // z ≠ B.zero} :=
  ⟨B.mul x.1 y.1, B.mul_ne_zero x.2 y.2⟩

/-- The multiplicative identity in `R*`. -/
def oneUnit (B : Biloop R) : {z : R // z ≠ B.zero} :=
  ⟨B.one, B.zero_ne_one.symm⟩

/-- The multiplicative operation on `R*` is a loop with identity `B.oneUnit`. -/
lemma isLoopOp_mulUnits (B : Biloop R) : IsLoopOp B.mulUnits B.oneUnit := by
  refine ⟨fun x => ⟨Subtype.ext (B.bl2 x.1).2.2.1, Subtype.ext (B.bl2 x.1).2.2.2⟩,
    fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨x, hx, hxu⟩ := (B.bl3 a.1 a.2 b.1).2
    have hx0 : x ≠ B.zero := by
      intro h0; rw [h0, (B.bl2 a.1).1] at hx; exact b.2 hx.symm
    refine ⟨⟨x, hx0⟩, Subtype.ext hx, fun y hy => Subtype.ext (hxu y.1 (congrArg Subtype.val hy))⟩
  · obtain ⟨y, hy, hyu⟩ := (B.bl3 a.1 a.2 b.1).1
    have hy0 : y ≠ B.zero := by
      intro h0; rw [h0, (B.bl2 a.1).2.1] at hy; exact b.2 hy.symm
    refine ⟨⟨y, hy0⟩, Subtype.ext hy, fun x hx => Subtype.ext (hyu x.1 (congrArg Subtype.val hx))⟩

/-- Definition 32.1.1 / 32.1.2: algebraic properties of a biloop `B`. -/
def IsCommPlus (B : Biloop R) : Prop := IsCommOp B.add
def IsCommDot (B : Biloop R) : Prop := IsCommOp B.mul
def IsComm (B : Biloop R) : Prop := B.IsCommPlus ∧ B.IsCommDot

def IsAssocPlus (B : Biloop R) : Prop := IsAssocOp B.add
def IsAssocDot (B : Biloop R) : Prop := IsAssocOp B.mul
def IsAssoc (B : Biloop R) : Prop := B.IsAssocPlus ∧ B.IsAssocDot

def IsMoufangPlus (B : Biloop R) : Prop := IsMoufangOp B.add
def IsMoufangDot (B : Biloop R) : Prop := IsMoufangOp B.mul
def IsMoufang (B : Biloop R) : Prop := B.IsMoufangPlus ∧ B.IsMoufangDot

def IsAltPlus (B : Biloop R) : Prop := IsAltOp B.add
def IsAltDot (B : Biloop R) : Prop := IsAltOp B.mul
def IsAlt (B : Biloop R) : Prop := B.IsAltPlus ∧ B.IsAltDot

def IsInversivePlus (B : Biloop R) : Prop := IsInversiveOp B.add
def IsInversiveDot (B : Biloop R) : Prop :=
  ∀ x : R, x ≠ B.zero → ∃ y : R, y ≠ B.zero ∧
    ∀ z : R, B.mul y (B.mul x z) = z ∧ B.mul (B.mul z x) y = z
def IsInversive (B : Biloop R) : Prop := B.IsInversivePlus ∧ B.IsInversiveDot

def IsInvertiblePlus (B : Biloop R) : Prop := IsInvertibleOp B.add B.zero
def IsInvertibleDot (B : Biloop R) : Prop :=
  ∀ x : R, x ≠ B.zero → ∃ y : R, y ≠ B.zero ∧ B.mul x y = B.one ∧ B.mul y x = B.one
def IsInvertible (B : Biloop R) : Prop := B.IsInvertiblePlus ∧ B.IsInvertibleDot

def IsLeftDistrib (B : Biloop R) : Prop :=
  ∀ a x y : R, B.mul a (B.add x y) = B.add (B.mul a x) (B.mul a y)
def IsRightDistrib (B : Biloop R) : Prop :=
  ∀ x y b : R, B.mul (B.add x y) b = B.add (B.mul x b) (B.mul y b)
def IsDistrib (B : Biloop R) : Prop := B.IsLeftDistrib ∧ B.IsRightDistrib

def IsCorps (B : Biloop R) : Prop := B.IsDistrib ∧ B.IsAssoc
def IsField (B : Biloop R) : Prop := B.IsComm ∧ B.IsCorps

/-- Proposition 32.1.3: Every distributive Moufang-plus biloop is commutative-plus. -/
theorem isCommPlus_of_isDistrib_isMoufangPlus (B : Biloop R)
    (hD : B.IsDistrib) (hM : B.IsMoufangPlus) : B.IsCommPlus := by
  intro x y
  have hL := B.isLoopOp_add
  have hDi := IsMoufangOp.isDiassocOp hL hM
  obtain ⟨H, hH, hxH, hyH⟩ := hDi x y
  have hxyH : B.add x y ∈ H := hH.1.1 x hxH y hyH
  have hyxH : B.add y x ∈ H := hH.1.1 y hyH x hxH
  have h1 : B.mul (B.add B.one B.one) (B.add x y) = B.add (B.add x x) (B.add y y) := by
    rw [hD.1, hD.2, hD.2, (B.bl2 x).2.2.2, (B.bl2 y).2.2.2]
  have h2 : B.mul (B.add B.one B.one) (B.add x y) = B.add (B.add x y) (B.add x y) := by
    rw [hD.2, (B.bl2 (B.add x y)).2.2.2]
  have h3 : B.add (B.add x (B.add x y)) y = B.add (B.add x x) (B.add y y) := by
    rw [← hH.2.2 x hxH x hxH y hyH, hH.2.2 (B.add x x) (hH.1.1 x hxH x hxH) y hyH y hyH]
  have h4 : B.add (B.add x (B.add y x)) y = B.add (B.add x y) (B.add x y) := by
    rw [← hH.2.2 x hxH y hyH x hxH, hH.2.2 (B.add x y) hxyH x hxH y hyH]
  have h5 : B.add (B.add x (B.add x y)) y = B.add (B.add x (B.add y x)) y := by
    rw [h3, ← h1, h2, ← h4]
  have h6 : B.add x (B.add x y) = B.add x (B.add y x) := hL.2.right_cancel h5
  exact hL.2.left_cancel h6

/-- Proposition 32.1.5 (unconditional part): If a distributive Moufang-plus biloop `B` is not
associative-plus, then `(R, +)` is a commutative Moufang loop of exponent 3 with trivial centre. -/
theorem comm_exp3_trivialCentre_of_not_isAssocPlus (B : Biloop R)
    (hD : B.IsDistrib) (hM : B.IsMoufangPlus) (hNA : ¬ B.IsAssocPlus) :
    B.IsCommPlus ∧ loopCentre B.add = {B.zero} ∧ HasExpThreeOp B.add B.zero := by
  have hC : B.IsCommPlus := B.isCommPlus_of_isDistrib_isMoufangPlus hD hM
  have hL := B.isLoopOp_add
  have hCentre : loopCentre B.add = {B.zero} := by
    ext c
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hc
      by_contra hc0
      apply hNA
      intro x y z
      by_cases hz : z = B.zero
      · subst hz
        rw [(B.bl0 (B.add x y)).1, (B.bl0 y).1]
      · obtain ⟨a, ha, _⟩ := (B.bl3 c hc0 z).1
        have ha0 : a ≠ B.zero := by
          intro h0; rw [h0, (B.bl2 c).2.1] at ha; exact hz ha.symm
        obtain ⟨x', hx', _⟩ := (B.bl3 a ha0 x).2
        obtain ⟨y', hy', _⟩ := (B.bl3 a ha0 y).2
        rw [← hx', ← hy', ← ha, ← hD.1, ← hD.1, (hc x' y').1, hD.1, hD.1]
    · intro hc
      subst hc
      intro x y
      exact ⟨by rw [(B.bl0 (B.add x y)).1, (B.bl0 y).1],
        by rw [(B.bl0 x).1, (B.bl0 x).2]⟩
  have hExp3 : HasExpThreeOp B.add B.zero := by
    intro a
    have hmem : B.add (B.add a a) a ∈ loopCentre B.add :=
      cube_mem_loopCentre_of_commMoufang hC hL hM a
    rw [hCentre, Set.mem_singleton_iff] at hmem
    exact ⟨hmem, by rw [hC a (B.add a a), hmem]⟩
  exact ⟨hC, hCentre, hExp3⟩

/-- A distributive associative-plus biloop yields a non-associative ring `NARing R`. -/
def toNARing (B : Biloop R) (hD : B.IsDistrib) (hA : B.IsAssocPlus) : NARing R where
  add := B.add
  mul := B.mul
  zero := B.zero
  one := B.one
  zero_ne_one := B.zero_ne_one
  add_assoc := fun x y z => (hA x y z).symm
  add_zero := fun x => (B.bl0 x).1
  zero_add := fun x => (B.bl0 x).2
  exists_add_inv := fun x => by
    obtain ⟨y, hy, _⟩ := (B.bl1 x B.zero).2
    refine ⟨y, hy, ?_⟩
    have h1 : B.add (B.add y x) y = B.add B.zero y := by
      rw [hA y x y, hy, (B.bl0 y).1, (B.bl0 y).2]
    exact B.isLoopOp_add.2.right_cancel h1
  mul_one := fun x => (B.bl2 x).2.2.1
  one_mul := fun x => (B.bl2 x).2.2.2
  left_distrib := hD.1
  right_distrib := hD.2

lemma toNARing_isDivision (B : Biloop R) (hD : B.IsDistrib) (hA : B.IsAssocPlus) :
    (B.toNARing hD hA).IsDivision :=
  fun a ha b => ⟨(B.bl3 a ha b).2, (B.bl3 a ha b).1⟩

/-- Every Moufang-dot biloop is alternative-dot. -/
lemma isAltDot_of_isMoufangDot (B : Biloop R) (hM : B.IsMoufangDot) : B.IsAltDot := by
  have hMu : IsMoufangOp B.mulUnits := fun x y z => Subtype.ext (hM x.1 y.1 z.1)
  have hLu := B.isLoopOp_mulUnits
  have hBu : IsBolOp B.mulUnits := ((moufang_loop_tfae hLu).out 1 8).mp hMu
  have hAu : IsAltOp B.mulUnits := hBu.isAltOp hLu.1
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · by_cases hx : x = B.zero
    · subst hx; simp only [(B.bl2 _).2.1]
    · by_cases hy : y = B.zero
      · subst hy; simp only [(B.bl2 _).1]
      · exact congrArg Subtype.val (hAu.1 ⟨x, hx⟩ ⟨y, hy⟩)
  · by_cases hx : x = B.zero
    · subst hx; simp only [(B.bl2 _).2.1]
    · by_cases hy : y = B.zero
      · subst hy; simp only [(B.bl2 _).1]
      · exact congrArg Subtype.val (hAu.2 ⟨x, hx⟩ ⟨y, hy⟩)

/-- Corollary 32.1.6: Every finite distributive Moufang biloop is a field (given Bruck–Slaby
Theorem 29.10.2 for finite commutative Moufang loops of exponent 3 with trivial centre). -/
theorem isField_of_finite_isDistrib_isMoufang [Finite R] (B : Biloop R)
    (hD : B.IsDistrib) (hM : B.IsMoufang)
    (hBS : B.IsCommPlus → B.IsMoufangPlus → HasExpThreeOp B.add B.zero →
      loopCentre B.add = {B.zero} → False) :
    B.IsField := by
  have hAP : B.IsAssocPlus := by
    by_contra hNA
    obtain ⟨hC, hZ, hE⟩ := B.comm_exp3_trivialCentre_of_not_isAssocPlus hD hM.1 hNA
    exact hBS hC hM.1 hE hZ
  have hCP : B.IsCommPlus := B.isCommPlus_of_isDistrib_isMoufangPlus hD hM.1
  have hAlt : (B.toNARing hD hAP).IsAlt := B.isAltDot_of_isMoufangDot hM.2
  have hDiv : (B.toNARing hD hAP).IsDivision := B.toNARing_isDivision hD hAP
  obtain ⟨hAD, hCD⟩ := hAlt.isAssoc_and_isComm_of_finite_isDivision hDiv
  exact ⟨⟨hCP, hCD⟩, hD, hAP, hAD⟩

/-- Helper: additive inverse in an associative-plus biloop. -/
private lemma exists_add_neg (B : Biloop R) (hA : B.IsAssocPlus) (x : R) :
    ∃ y : R, B.add x y = B.zero ∧ B.add y x = B.zero := by
  obtain ⟨y, hy, _⟩ := (B.bl1 x B.zero).2
  refine ⟨y, hy, ?_⟩
  have h1 : B.add (B.add y x) y = B.add B.zero y := by
    rw [hA y x y, hy, (B.bl0 y).1, (B.bl0 y).2]
  exact B.isLoopOp_add.2.right_cancel h1

/-- Proposition 32.1.8: A right-distributive associative-plus biloop `B` is linear iff for any
`a b c : R` with `a ≠ c`, the equation `x · a = (x · c) + b` has a unique solution `x`. -/
theorem isLinear_iff_of_isRightDistrib_isAssocPlus (B : Biloop R)
    (hRD : B.IsRightDistrib) (hA : B.IsAssocPlus) :
    B.IsLinear ↔ ∀ a b c : R, a ≠ c → ∃! x : R, B.mul x a = B.add (B.mul x c) b := by
  rw [B.isLinear_iff]
  constructor
  · intro ⟨h1, _⟩ a b c hac
    simpa only [(B.bl0 _).1] using h1 a B.zero c b hac
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b c d hac
      obtain ⟨b', hbb', hb'b⟩ := B.exists_add_neg hA b
      have heq : ∀ x : R, B.add (B.mul x a) b = B.add (B.mul x c) d ↔
          B.mul x a = B.add (B.mul x c) (B.add d b') := by
        intro x
        constructor
        · intro hx
          have := congrArg (fun z => B.add z b') hx
          rwa [hA, hA, hbb', (B.bl0 _).1] at this
        · intro hx
          have := congrArg (fun z => B.add z b) hx
          rwa [hA, hA, hb'b, (B.bl0 d).1] at this
      simpa only [heq] using h a (B.add d b') c hac
    · intro x₁ y₁ x₂ y₂ hxne
      obtain ⟨nx₁, hx₁n, hnx₁⟩ := B.exists_add_neg hA x₁
      obtain ⟨ny₁, hy₁n, hny₁⟩ := B.exists_add_neg hA y₁
      have hdx : B.add x₂ nx₁ ≠ B.zero := by
        intro h0
        apply hxne
        calc x₁ = B.add B.zero x₁ := (B.bl0 x₁).2.symm
          _ = B.add (B.add x₂ nx₁) x₁ := by rw [h0]
          _ = B.add x₂ (B.add nx₁ x₁) := hA x₂ nx₁ x₁
          _ = x₂ := by rw [hnx₁, (B.bl0 x₂).1]
      obtain ⟨a, ha, hau⟩ := (B.bl3 (B.add x₂ nx₁) hdx (B.add y₂ ny₁)).2
      obtain ⟨b, hb, hbu⟩ := (B.bl1 (B.mul x₁ a) y₁).2
      refine ⟨(a, b), ⟨hb, ?_⟩, ?_⟩
      · have hbnx : B.add (B.mul nx₁ a) y₁ = b := by
          rw [← hb, ← hA, ← hRD, hnx₁, (B.bl2 a).2.1, (B.bl0 b).2]
        have hstep : B.add (B.add (B.mul x₂ a) b) ny₁ = B.add y₂ ny₁ := by
          rw [← hbnx, ← hA (B.mul x₂ a) (B.mul nx₁ a) y₁, ← hRD,
            hA _ y₁ ny₁, hy₁n, (B.bl0 _).1, ha]
        exact B.isLoopOp_add.2.right_cancel hstep
      · rintro ⟨a', b'⟩ ⟨h1', h2'⟩
        have hb' : B.add (B.mul nx₁ a') y₁ = b' := by
          rw [← h1', ← hA, ← hRD, hnx₁, (B.bl2 a').2.1, (B.bl0 b').2]
        have ha' : B.mul (B.add x₂ nx₁) a' = B.add y₂ ny₁ := by
          rw [← h2', ← hb', ← hA (B.mul x₂ a') (B.mul nx₁ a') y₁, ← hRD,
            hA _ y₁ ny₁, hy₁n, (B.bl0 _).1]
        have haeq : a' = a := hau a' ha'
        subst haeq
        exact Prod.ext rfl (hbu b' h1')

/-- Proposition 32.1.9: Every distributive associative-plus biloop is linear. -/
theorem isLinear_of_isDistrib_isAssocPlus (B : Biloop R)
    (hD : B.IsDistrib) (hA : B.IsAssocPlus) : B.IsLinear := by
  rw [B.isLinear_iff_of_isRightDistrib_isAssocPlus hD.2 hA]
  intro a b c hac
  obtain ⟨nc, hcn, hnc⟩ := B.exists_add_neg hA c
  have hnca : B.add nc a ≠ B.zero := by
    intro h0
    apply hac
    calc a = B.add B.zero a := (B.bl0 a).2.symm
      _ = B.add (B.add c nc) a := by rw [hcn]
      _ = B.add c (B.add nc a) := hA c nc a
      _ = c := by rw [h0, (B.bl0 c).1]
  have heq : ∀ x : R, B.mul x a = B.add (B.mul x c) b ↔ B.mul x (B.add nc a) = b := by
    intro x
    have hmul_nc : B.add (B.mul x nc) (B.mul x c) = B.zero := by
      rw [← hD.1, hnc, (B.bl2 x).1]
    have hmul_cn : B.add (B.mul x c) (B.mul x nc) = B.zero := by
      rw [← hD.1, hcn, (B.bl2 x).1]
    constructor
    · intro hx
      rw [hD.1, hx, ← hA, hmul_nc, (B.bl0 b).2]
    · intro hx
      rw [hD.1] at hx
      have := congrArg (fun z => B.add (B.mul x c) z) hx
      rwa [← hA, hmul_cn, (B.bl0 _).2] at this
  simpa only [heq] using (B.bl3 (B.add nc a) hnca b).1

/-- Proposition 32.1.10: Every finite right-distributive associative-plus biloop is linear. -/
theorem isLinear_of_finite_isRightDistrib_isAssocPlus [Finite R] (B : Biloop R)
    (hRD : B.IsRightDistrib) (hA : B.IsAssocPlus) : B.IsLinear := by
  rw [B.isLinear_iff_of_isRightDistrib_isAssocPlus hRD hA]
  intro a b c hac
  let neg : R → R := fun y => Classical.choose (B.exists_add_neg hA y)
  have hneg_r : ∀ y : R, B.add y (neg y) = B.zero :=
    fun y => (Classical.choose_spec (B.exists_add_neg hA y)).1
  have hneg_l : ∀ y : R, B.add (neg y) y = B.zero :=
    fun y => (Classical.choose_spec (B.exists_add_neg hA y)).2
  let F : R → R := fun x => B.add (B.mul (neg x) c) (B.mul x a)
  have hFinj : Function.Injective F := by
    intro x y hxy
    have h1 : B.add (B.mul y c) (F x) = B.add (B.mul y c) (F y) := congrArg _ hxy
    have hmul_yc : B.add (B.mul y c) (B.mul (neg y) c) = B.zero := by
      rw [← hRD, hneg_r y, (B.bl2 c).2.1]
    have h2 : B.add (B.mul (B.add y (neg x)) c) (B.mul x a) = B.mul y a := by
      have := h1
      dsimp only [F] at this
      rw [← hA, ← hRD, ← hA, hmul_yc, (B.bl0 _).2] at this
      exact this
    have h3 : B.mul (B.add y (neg x)) c = B.mul (B.add y (neg x)) a := by
      have := congrArg (fun z => B.add z (B.mul (neg x) a)) h2
      have hmul_xa : B.add (B.mul x a) (B.mul (neg x) a) = B.zero := by
        rw [← hRD, hneg_r x, (B.bl2 a).2.1]
      rw [hA, hmul_xa, (B.bl0 _).1, ← hRD] at this
      exact this
    have hyx : B.add y (neg x) = B.zero := by
      by_contra hne
      exact hac ((B.bl3 _ hne _).2.unique h3.symm rfl)
    calc x = B.add B.zero x := (B.bl0 x).2.symm
      _ = B.add (B.add y (neg x)) x := by rw [hyx]
      _ = B.add y (B.add (neg x) x) := hA y (neg x) x
      _ = y := by rw [hneg_l x, (B.bl0 y).1]
  have hFbij : Function.Bijective F := Finite.injective_iff_bijective.mp hFinj
  have heq : ∀ x : R, B.mul x a = B.add (B.mul x c) b ↔ F x = b := by
    intro x
    have hmul_xc_l : B.add (B.mul (neg x) c) (B.mul x c) = B.zero := by
      rw [← hRD, hneg_l x, (B.bl2 c).2.1]
    have hmul_xc_r : B.add (B.mul x c) (B.mul (neg x) c) = B.zero := by
      rw [← hRD, hneg_r x, (B.bl2 c).2.1]
    constructor
    · intro hx
      dsimp only [F]
      rw [hx, ← hA, hmul_xc_l, (B.bl0 b).2]
    · intro hx
      have := congrArg (fun z => B.add (B.mul x c) z) hx
      dsimp only [F] at this
      rwa [← hA, hmul_xc_r, (B.bl0 _).2] at this
  obtain ⟨x, hx⟩ := hFbij.2 b
  exact ⟨x, (heq x).mpr hx, fun y hy => hFbij.1 (((heq y).mp hy).trans hx.symm)⟩

/-- Definition 32.1.11: Special classes of biloops. -/
def IsCartesianGroup (B : Biloop R) : Prop := B.IsLinear ∧ B.IsAssocPlus
def IsQuasiField (B : Biloop R) : Prop := B.IsLinear ∧ B.IsRightDistrib ∧ B.IsAssocPlus
def IsSemiField (B : Biloop R) : Prop := B.IsDistrib ∧ B.IsAssocPlus
def IsNearField (B : Biloop R) : Prop := B.IsRightDistrib ∧ B.IsAssoc

lemma IsSemiField.isQuasiField {B : Biloop R} (h : B.IsSemiField) : B.IsQuasiField :=
  ⟨B.isLinear_of_isDistrib_isAssocPlus h.1 h.2, h.1.2, h.2⟩

lemma IsNearField.isQuasiField_of_finite [Finite R] {B : Biloop R} (h : B.IsNearField) :
    B.IsQuasiField :=
  ⟨B.isLinear_of_finite_isRightDistrib_isAssocPlus h.1 h.2.1, h.1, h.2.1⟩

end Biloop

/-! ### Definition 32.1.14: Biloop properties lifted to ternars -/

namespace Ternar

variable {R : Type u}

abbrev IsCommPlus (M : Ternar R) : Prop := M.toBiloop.IsCommPlus
abbrev IsCommDot (M : Ternar R) : Prop := M.toBiloop.IsCommDot
abbrev IsComm (M : Ternar R) : Prop := M.toBiloop.IsComm
abbrev IsAssocPlus (M : Ternar R) : Prop := M.toBiloop.IsAssocPlus
abbrev IsAssocDot (M : Ternar R) : Prop := M.toBiloop.IsAssocDot
abbrev IsAssoc (M : Ternar R) : Prop := M.toBiloop.IsAssoc
abbrev IsAltDot (M : Ternar R) : Prop := M.toBiloop.IsAltDot
abbrev IsLeftDistrib (M : Ternar R) : Prop := M.toBiloop.IsLeftDistrib
abbrev IsRightDistrib (M : Ternar R) : Prop := M.toBiloop.IsRightDistrib
abbrev IsDistrib (M : Ternar R) : Prop := M.toBiloop.IsDistrib
abbrev IsCorps (M : Ternar R) : Prop := M.toBiloop.IsCorps
abbrev IsField (M : Ternar R) : Prop := M.toBiloop.IsField
abbrev IsQuasiField (M : Ternar R) : Prop := M.toBiloop.IsQuasiField
abbrev IsSemiField (M : Ternar R) : Prop := M.toBiloop.IsSemiField
abbrev IsNearField (M : Ternar R) : Prop := M.toBiloop.IsNearField

end Ternar

end Liner
