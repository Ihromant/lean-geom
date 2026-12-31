import LeanGeom.Liner.AlternativeRings
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Involutive Rings (§31.1–31.2)

This file formalizes involutive rings, their real axis, norm, trace, and basic classes
(Boolean, trivial involution, anisotropic, involutive algebras, finite-dimensional,
norm-multiplicative, and flexible involutive rings) from Chapter 31, §§31.1–31.2.

## Main Definitions
- `Liner.InvolutiveRing` (Def 31.1.1–31.1.3)
- `Liner.InvolutiveRing.norm`, `Liner.InvolutiveRing.trace` (Def 31.1.2)
- `Liner.InvolutiveRing.realAxis` (Def 31.1.4)
- `Liner.InvolutiveRing.IsIso` (Def 31.1.10)
- `Liner.InvolutiveRing.IsBoolean`, `Liner.InvolutiveRing.HasTrivialInv` (Def 31.2.1)
- `Liner.InvolutiveRing.IsAnisotropic` (Def 31.2.3)
- `Liner.InvolutiveRing.IsInvolutiveAlgebra` (Def 31.2.5)
- `Liner.InvolutiveRing.IsFiniteDim` (Def 31.2.8)
- `Liner.InvolutiveRing.IsNormMult` (Def 31.2.10)
- `Liner.InvolutiveRing.normImage`, `pmNormImage`, `normDivImage` (§31.2)
-/

namespace Liner

universe u v

/-! ### §31.1 Involutive rings -/

/-- An involutive ring: a ring endowed with a central involution (Def 31.1.1–31.1.3). -/
structure InvolutiveRing (R : Type u) extends NARing R where
  inv : R → R
  inv_add : ∀ x y : R, inv (add x y) = add (inv x) (inv y)
  inv_mul : ∀ x y : R, inv (mul x y) = mul (inv y) (inv x)
  inv_inv : ∀ x : R, inv (inv x) = x
  norm_mem_centre : ∀ x : R, mul x (inv x) ∈ toNARing.centre
  trace_mem_centre : ∀ x : R, add x (inv x) ∈ toNARing.centre

namespace InvolutiveRing

variable {R : Type u}

/-- The norm `n(x) = x · x̄` of an element in an involutive ring (Def 31.1.2). -/
def norm (I : InvolutiveRing R) (x : R) : R := I.mul x (I.inv x)

/-- The trace `t(x) = x + x̄` of an element in an involutive ring (Def 31.1.2). -/
def trace (I : InvolutiveRing R) (x : R) : R := I.add x (I.inv x)

/-- The real axis `ℝ(R) = {x ∈ Z(R) : x̄ = x}` of an involutive ring (Def 31.1.4). -/
def realAxis (I : InvolutiveRing R) : Set R :=
  {x | x ∈ I.toNARing.centre ∧ I.inv x = x}

/-! #### Basic helper lemmas -/

lemma centre_mul_comm (A : NARing R) {z : R} (hz : z ∈ A.centre) (x : R) :
    A.mul z x = A.mul x z :=
  (A.comm_eq_zero_iff z x).mp (hz.2 x)

lemma centre_mul_assoc_left (A : NARing R) {z : R} (hz : z ∈ A.centre) (x y : R) :
    A.mul (A.mul z x) y = A.mul z (A.mul x y) :=
  (A.assoc_eq_zero_iff z x y).mp (hz.1 x y).1

lemma centre_mul_assoc_mid (A : NARing R) {z : R} (hz : z ∈ A.centre) (x y : R) :
    A.mul (A.mul x z) y = A.mul x (A.mul z y) :=
  (A.assoc_eq_zero_iff x z y).mp (hz.1 x y).2.1

lemma centre_mul_assoc_right (A : NARing R) {z : R} (hz : z ∈ A.centre) (x y : R) :
    A.mul (A.mul x y) z = A.mul x (A.mul y z) :=
  (A.assoc_eq_zero_iff x y z).mp (hz.1 x y).2.2

lemma inv_zero (I : InvolutiveRing R) : I.inv I.zero = I.zero := by
  have h : I.add (I.inv I.zero) (I.inv I.zero) = I.add (I.inv I.zero) I.zero := by
    rw [← I.inv_add, I.add_zero, I.add_zero]
  exact I.toNARing.add_left_cancel h

lemma inv_one (I : InvolutiveRing R) : I.inv I.one = I.one := by
  calc I.inv I.one = I.mul (I.inv I.one) I.one := (I.mul_one _).symm
    _ = I.mul (I.inv I.one) (I.inv (I.inv I.one)) := by rw [I.inv_inv]
    _ = I.inv (I.mul (I.inv I.one) I.one) := (I.inv_mul _ _).symm
    _ = I.inv (I.inv I.one) := by rw [I.mul_one]
    _ = I.one := I.inv_inv I.one

lemma inv_neg (I : InvolutiveRing R) (x : R) :
    I.inv (I.toNARing.neg x) = I.toNARing.neg (I.inv x) := by
  apply I.toNARing.neg_unique
  rw [← I.inv_add, I.toNARing.add_neg_cancel, I.inv_zero]

lemma inv_sub (I : InvolutiveRing R) (x y : R) :
    I.inv (I.toNARing.sub x y) = I.toNARing.sub (I.inv x) (I.inv y) := by
  simp only [NARing.sub, I.inv_add, I.inv_neg]

lemma inv_eq_sub_trace (I : InvolutiveRing R) (x : R) :
    I.inv x = I.toNARing.sub (I.trace x) x := by
  let := I.toNARing.toAddCommGroup
  change I.inv x = (x + I.inv x) + -x
  abel

lemma trace_add (I : InvolutiveRing R) (x y : R) :
    I.trace (I.add x y) = I.add (I.trace x) (I.trace y) := by
  simp only [trace, I.inv_add]
  let := I.toNARing.toAddCommGroup
  change (x + y) + (I.inv x + I.inv y) = (x + I.inv x) + (y + I.inv y)
  abel

lemma trace_zero (I : InvolutiveRing R) : I.trace I.zero = I.zero := by
  simp only [trace, I.inv_zero, I.add_zero]

lemma trace_neg (I : InvolutiveRing R) (x : R) :
    I.trace (I.toNARing.neg x) = I.toNARing.neg (I.trace x) := by
  apply I.toNARing.neg_unique
  rw [← I.trace_add, I.toNARing.add_neg_cancel, I.trace_zero]

lemma trace_sub (I : InvolutiveRing R) (x y : R) :
    I.trace (I.toNARing.sub x y) = I.toNARing.sub (I.trace x) (I.trace y) := by
  simp only [NARing.sub, I.trace_add, I.trace_neg]

lemma norm_zero (I : InvolutiveRing R) : I.norm I.zero = I.zero := by
  simp only [norm, I.toNARing.zero_mul]

lemma norm_one (I : InvolutiveRing R) : I.norm I.one = I.one := by
  simp only [norm, I.inv_one, I.one_mul]

lemma norm_neg (I : InvolutiveRing R) (x : R) : I.norm (I.toNARing.neg x) = I.norm x := by
  let := I.toNARing.toAddCommGroup
  simp only [norm, I.inv_neg, I.toNARing.neg_mul, I.toNARing.mul_neg]
  exact neg_neg (I.mul x (I.inv x))

/-- Proposition 31.1.5 (part 1): The real axis is a commutative associative subring of `R`. -/
lemma realAxis_isSubring (I : InvolutiveRing R) : I.toNARing.IsSubring I.realAxis := by
  refine ⟨⟨I.toNARing.centre_isSubring.1, I.inv_zero⟩,
    ⟨I.toNARing.centre_isSubring.2.1, I.inv_one⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨I.toNARing.centre_isSubring.2.2.1 x hx.1, by rw [I.inv_neg, hx.2]⟩
  · intro x hx y hy
    exact ⟨I.toNARing.centre_isSubring.2.2.2.1 x hx.1 y hy.1,
      by rw [I.inv_add, hx.2, hy.2]⟩
  · intro x hx y hy
    refine ⟨I.toNARing.centre_isSubring.2.2.2.2 x hx.1 y hy.1, ?_⟩
    rw [I.inv_mul, hx.2, hy.2, centre_mul_comm I.toNARing hy.1 x]

lemma realAxis_isComm (I : InvolutiveRing R) :
    (I.toNARing.subringNARing I.realAxis_isSubring).IsComm := by
  intro x y
  exact Subtype.ext (centre_mul_comm I.toNARing x.2.1 y.1)

lemma realAxis_isAssoc (I : InvolutiveRing R) :
    (I.toNARing.subringNARing I.realAxis_isSubring).IsAssoc := by
  intro x y z
  exact Subtype.ext (centre_mul_assoc_left I.toNARing x.2.1 y.1 z.1)

/-- Proposition 31.1.5 (part 2): If `R` is an alternative division ring, its real axis is a
field (i.e. commutative associative division ring). -/
theorem realAxis_isDivision (I : InvolutiveRing R)
    (hA : I.toNARing.IsAlt) (hD : I.toNARing.IsDivision) :
    (I.toNARing.subringNARing I.realAxis_isSubring).IsDivision := by
  have hCD := (hA.nucleus_and_centre_division hD).2
  intro a ha b
  have ha0 : a.1 ≠ I.zero := fun h => ha (Subtype.ext h)
  have haC : (⟨a.1, a.2.1⟩ : I.toNARing.centre) ≠ (I.toNARing.subringNARing
      I.toNARing.centre_isSubring).zero := fun h => ha0 (congrArg Subtype.val h)
  obtain ⟨y, hy, hyu⟩ := (hCD ⟨a.1, a.2.1⟩ haC ⟨I.one, I.toNARing.centre_isSubring.2.1⟩).1
  have hay : I.mul a.1 y.1 = I.one := congrArg Subtype.val hy
  have hy_inv : I.inv y.1 = y.1 := by
    have h1 : I.mul (I.inv y.1) a.1 = I.one := by
      rw [← a.2.2, ← I.inv_mul, hay, I.inv_one]
    have h2 : I.mul a.1 (I.inv y.1) = I.one := by
      rw [centre_mul_comm I.toNARing a.2.1, h1]
    have hinv_mem : I.inv y.1 ∈ I.toNARing.centre := by
      refine ⟨fun u v => ?_, fun u => ?_⟩
      · have h1u := (y.2.1 (I.inv v) (I.inv u))
        have hL : I.mul (I.mul (I.inv y.1) u) v = I.mul (I.inv y.1) (I.mul u v) := by
          have := (I.toNARing.assoc_eq_zero_iff (I.inv v) (I.inv u) y.1).mp h1u.2.2
          have h := congrArg I.inv this
          simp only [I.inv_mul, I.inv_inv] at h
          exact h.symm
        have hM : I.mul (I.mul u (I.inv y.1)) v = I.mul u (I.mul (I.inv y.1) v) := by
          have := (I.toNARing.assoc_eq_zero_iff (I.inv v) y.1 (I.inv u)).mp h1u.2.1
          have h := congrArg I.inv this
          simp only [I.inv_mul, I.inv_inv] at h
          exact h.symm
        have hR : I.mul (I.mul u v) (I.inv y.1) = I.mul u (I.mul v (I.inv y.1)) := by
          have := (I.toNARing.assoc_eq_zero_iff y.1 (I.inv v) (I.inv u)).mp h1u.1
          have h := congrArg I.inv this
          simp only [I.inv_mul, I.inv_inv] at h
          exact h.symm
        exact ⟨(I.toNARing.assoc_eq_zero_iff _ _ _).mpr hL,
          (I.toNARing.assoc_eq_zero_iff _ _ _).mpr hM,
          (I.toNARing.assoc_eq_zero_iff _ _ _).mpr hR⟩
      · rw [I.toNARing.comm_eq_zero_iff]
        have := centre_mul_comm I.toNARing y.2 (I.inv u)
        have h := congrArg I.inv this
        simp only [I.inv_mul, I.inv_inv] at h
        exact h.symm
    have hsub : (⟨I.inv y.1, hinv_mem⟩ : I.toNARing.centre) = y :=
      hyu ⟨I.inv y.1, hinv_mem⟩ (Subtype.ext h2)
    exact congrArg Subtype.val hsub
  let yR : I.realAxis := ⟨y.1, y.2, hy_inv⟩
  let S := I.toNARing.subringNARing I.realAxis_isSubring
  have hayR : S.mul a yR = S.one := Subtype.ext hay
  have hyaR : S.mul yR a = S.one := by
    rw [I.realAxis_isComm]; exact hayR
  refine ⟨⟨S.mul yR b, ?_, ?_⟩, ⟨S.mul b yR, ?_, ?_⟩⟩
  · change S.mul a (S.mul yR b) = b
    rw [← I.realAxis_isAssoc, hayR, S.one_mul]
  · intro x hx
    calc x = S.mul S.one x := (S.one_mul x).symm
      _ = S.mul (S.mul yR a) x := by rw [hyaR]
      _ = S.mul yR (S.mul a x) := I.realAxis_isAssoc yR a x
      _ = S.mul yR b := by rw [hx]
  · change S.mul (S.mul b yR) a = b
    rw [I.realAxis_isAssoc, hyaR, S.mul_one]
  · intro x hx
    calc x = S.mul x S.one := (S.mul_one x).symm
      _ = S.mul x (S.mul a yR) := by rw [hayR]
      _ = S.mul (S.mul x a) yR := (I.realAxis_isAssoc x a yR).symm
      _ = S.mul b yR := by rw [hx]

/-- Proposition 31.1.6: Trace and norm are fixed by the involution and lie in the real axis. -/
lemma inv_trace (I : InvolutiveRing R) (x : R) : I.inv (I.trace x) = I.trace x := by
  simp only [trace, I.inv_add, I.inv_inv, I.toNARing.add_comm]

lemma trace_inv (I : InvolutiveRing R) (x : R) : I.trace (I.inv x) = I.trace x := by
  simp only [trace, I.inv_inv, I.toNARing.add_comm]

lemma trace_mem_realAxis (I : InvolutiveRing R) (x : R) : I.trace x ∈ I.realAxis :=
  ⟨I.trace_mem_centre x, I.inv_trace x⟩

lemma norm_inv (I : InvolutiveRing R) (x : R) : I.norm (I.inv x) = I.norm x := by
  have h : I.mul x (I.trace x) = I.mul (I.trace x) x :=
    (centre_mul_comm I.toNARing (I.trace_mem_centre x) x).symm
  simp only [trace, I.left_distrib, I.right_distrib] at h
  simp only [norm, I.inv_inv]
  exact (I.toNARing.add_left_cancel h).symm

lemma inv_norm (I : InvolutiveRing R) (x : R) : I.inv (I.norm x) = I.norm x := by
  simp only [norm, I.inv_mul, I.inv_inv]

lemma norm_mem_realAxis (I : InvolutiveRing R) (x : R) : I.norm x ∈ I.realAxis :=
  ⟨I.norm_mem_centre x, I.inv_norm x⟩

/-- Corollary 31.1.7: `a(b̄c) + (bā)c = ā(bc) + (b̄a)c`. -/
theorem cor_31_1_7 (I : InvolutiveRing R) (a b c : R) :
    I.add (I.mul a (I.mul (I.inv b) c)) (I.mul (I.mul b (I.inv a)) c) =
    I.add (I.mul (I.inv a) (I.mul b c)) (I.mul (I.mul (I.inv b) a) c) := by
  let := I.toNARing.toAddCommGroup
  have hta : I.trace a ∈ I.toNARing.centre := I.trace_mem_centre a
  have htb : I.trace b ∈ I.toNARing.centre := I.trace_mem_centre b
  have h1 : I.mul a (I.mul (I.trace b) c) = I.mul (I.mul (I.trace b) a) c := by
    rw [← centre_mul_assoc_mid I.toNARing htb, centre_mul_comm I.toNARing htb]
  have h2 : I.mul (I.mul b (I.trace a)) c = I.mul (I.trace a) (I.mul b c) := by
    rw [← centre_mul_comm I.toNARing hta b, centre_mul_assoc_left I.toNARing hta]
  rw [I.inv_eq_sub_trace a, I.inv_eq_sub_trace b]
  simp only [I.toNARing.mul_sub, I.toNARing.sub_mul, h1, h2]
  change (I.mul (I.mul (I.trace b) a) c - I.mul a (I.mul b c)) +
      (I.mul (I.trace a) (I.mul b c) - I.mul (I.mul b a) c) =
    (I.mul (I.trace a) (I.mul b c) - I.mul a (I.mul b c)) +
      (I.mul (I.mul (I.trace b) a) c - I.mul (I.mul b a) c)
  abel

/-- Proposition 31.1.8: `t(x · y) = t(y · x)`. -/
theorem trace_mul_comm (I : InvolutiveRing R) (x y : R) :
    I.trace (I.mul x y) = I.trace (I.mul y x) := by
  let := I.toNARing.toAddCommGroup
  have hcomm : I.inv (I.toNARing.comm x y) = I.toNARing.neg (I.toNARing.comm x y) := by
    have h1 : I.inv (I.toNARing.comm x y) = I.toNARing.comm (I.inv y) (I.inv x) := by
      simp only [NARing.comm, I.inv_sub, I.inv_mul]
    rw [h1, I.inv_eq_sub_trace y, I.inv_eq_sub_trace x]
    have htx := I.trace_mem_centre x
    have hty := I.trace_mem_centre y
    have hc1 : I.toNARing.comm (I.trace y) (I.trace x) = I.zero := hty.2 (I.trace x)
    have hc2 : I.toNARing.comm (I.trace y) x = I.zero := hty.2 x
    have hc3 : I.toNARing.comm y (I.trace x) = I.zero := by
      rw [I.toNARing.comm_eq_zero_iff]; exact (centre_mul_comm I.toNARing htx y).symm
    have hsub : I.toNARing.comm (I.toNARing.sub (I.trace y) y) (I.toNARing.sub (I.trace x) x) =
        I.toNARing.comm y x := by
      simp only [NARing.comm, I.toNARing.sub_mul, I.toNARing.mul_sub]
      have e1 : I.mul (I.trace y) (I.trace x) = I.mul (I.trace x) (I.trace y) :=
        centre_mul_comm I.toNARing hty (I.trace x)
      have e2 : I.mul (I.trace y) x = I.mul x (I.trace y) := centre_mul_comm I.toNARing hty x
      have e3 : I.mul y (I.trace x) = I.mul (I.trace x) y :=
        (centre_mul_comm I.toNARing htx y).symm
      rw [e1, e2, e3]
      change ((I.mul (I.trace x) (I.trace y) - I.mul x (I.trace y)) -
          (I.mul (I.trace x) y - I.mul y x)) -
        ((I.mul (I.trace x) (I.trace y) - I.mul (I.trace x) y) -
          (I.mul x (I.trace y) - I.mul x y)) = I.mul y x - I.mul x y
      abel
    rw [hsub]
    exact I.toNARing.neg_unique (I.toNARing.comm_add_comm x y)
  have ht0 : I.trace (I.toNARing.comm x y) = I.zero := by
    simp only [trace, hcomm, I.toNARing.add_neg_cancel]
  rw [NARing.comm, I.trace_sub, I.toNARing.sub_eq_zero] at ht0
  exact ht0

/-- The quadratic identity `x² = x · t(x) - n(x)`. -/
lemma mul_self_eq (I : InvolutiveRing R) (x : R) :
    I.mul x x = I.toNARing.sub (I.mul x (I.trace x)) (I.norm x) := by
  let := I.toNARing.toAddCommGroup
  simp only [trace, norm, I.left_distrib]
  change I.mul x x = (I.mul x x + I.mul x (I.inv x)) - I.mul x (I.inv x)
  abel

/-- The subset `Z + x · Z` used in Proposition 31.1.9. -/
def adjSubring (I : InvolutiveRing R) (Z : Set R) (x : R) : Set R :=
  {r | ∃ a ∈ Z, ∃ b ∈ Z, r = I.add a (I.mul x b)}

/-- Proposition 31.1.9 (part 1): `Z + x · Z` is a commutative associative subring of `R`. -/
lemma adjSubring_isSubring (I : InvolutiveRing R) {Z : Set R}
    (hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre) (hRZ : I.realAxis ⊆ Z) (x : R) :
    I.toNARing.IsSubring (I.adjSubring Z x) := by
  let := I.toNARing.toAddCommGroup
  refine ⟨⟨I.zero, hZ.1, I.zero, hZ.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩,
    ⟨I.one, hZ.2.1, I.zero, hZ.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    refine ⟨I.toNARing.neg a, hZ.2.2.1 a ha, I.toNARing.neg b, hZ.2.2.1 b hb, ?_⟩
    rw [I.toNARing.mul_neg]
    exact neg_add a (I.mul x b)
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    refine ⟨I.add a c, hZ.2.2.2.1 a ha c hc, I.add b d, hZ.2.2.2.1 b hb d hd, ?_⟩
    rw [I.left_distrib]
    change (a + I.mul x b) + (c + I.mul x d) = (a + c) + (I.mul x b + I.mul x d)
    abel
  · rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
    have htxZ : I.trace x ∈ Z := hRZ (I.trace_mem_realAxis x)
    have hnxZ : I.norm x ∈ Z := hRZ (I.norm_mem_realAxis x)
    have h1 : I.mul (I.mul x b) (I.mul x d) =
        I.mul (I.mul x x) (I.mul b d) := by
      rw [← centre_mul_assoc_right I.toNARing (hZC hd),
        centre_mul_assoc_mid I.toNARing (hZC hb),
        centre_mul_comm I.toNARing (hZC hb) x,
        ← centre_mul_assoc_right I.toNARing (hZC hb),
        centre_mul_assoc_right I.toNARing (hZC hd)]
    have h2 : I.mul (I.mul x x) (I.mul b d) =
        I.add (I.toNARing.neg (I.mul (I.norm x) (I.mul b d)))
          (I.mul x (I.mul (I.trace x) (I.mul b d))) := by
      rw [I.mul_self_eq, I.toNARing.sub_mul,
        centre_mul_assoc_mid I.toNARing (I.trace_mem_realAxis x).1]
      change I.mul x (I.mul (I.trace x) (I.mul b d)) - I.mul (I.norm x) (I.mul b d) =
        -I.mul (I.norm x) (I.mul b d) + I.mul x (I.mul (I.trace x) (I.mul b d))
      abel
    have h3 : I.mul a (I.mul x d) = I.mul x (I.mul a d) := by
      rw [← centre_mul_assoc_left I.toNARing (hZC ha),
        centre_mul_comm I.toNARing (hZC ha) x,
        centre_mul_assoc_mid I.toNARing (hZC ha)]
    have h4 : I.mul (I.mul x b) c = I.mul x (I.mul b c) :=
      centre_mul_assoc_right I.toNARing (hZC hc) x b
    refine ⟨I.toNARing.sub (I.mul a c) (I.mul (I.norm x) (I.mul b d)),
      hZ.2.2.2.1 _ (hZ.2.2.2.2 _ ha _ hc) _
        (hZ.2.2.1 _ (hZ.2.2.2.2 _ hnxZ _ (hZ.2.2.2.2 _ hb _ hd))),
      I.add (I.add (I.mul a d) (I.mul b c)) (I.mul (I.trace x) (I.mul b d)),
      hZ.2.2.2.1 _ (hZ.2.2.2.1 _ (hZ.2.2.2.2 _ ha _ hd) _ (hZ.2.2.2.2 _ hb _ hc)) _
        (hZ.2.2.2.2 _ htxZ _ (hZ.2.2.2.2 _ hb _ hd)), ?_⟩
    rw [I.left_distrib, I.right_distrib, I.right_distrib, h1, h2, h3, h4]
    simp only [I.left_distrib]
    change (I.mul a c + I.mul x (I.mul b c)) +
        (I.mul x (I.mul a d) + (-I.mul (I.norm x) (I.mul b d) +
          I.mul x (I.mul (I.trace x) (I.mul b d)))) =
      (I.mul a c - I.mul (I.norm x) (I.mul b d)) +
        ((I.mul x (I.mul a d) + I.mul x (I.mul b c)) +
          I.mul x (I.mul (I.trace x) (I.mul b d)))
    abel

lemma adjSubring_isComm (I : InvolutiveRing R) {Z : Set R}
    (hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre) (hRZ : I.realAxis ⊆ Z) (x : R) :
    (I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsComm := by
  rintro ⟨u, a, ha, b, hb, rfl⟩ ⟨v, c, hc, d, hd, rfl⟩
  apply Subtype.ext
  change I.mul (I.add a (I.mul x b)) (I.add c (I.mul x d)) =
    I.mul (I.add c (I.mul x d)) (I.add a (I.mul x b))
  let := I.toNARing.toAddCommGroup
  have h1 : I.mul a c = I.mul c a := centre_mul_comm I.toNARing (hZC ha) c
  have h2 : I.mul a (I.mul x d) = I.mul (I.mul x d) a :=
    centre_mul_comm I.toNARing (hZC ha) (I.mul x d)
  have h3 : I.mul (I.mul x b) c = I.mul c (I.mul x b) :=
    (centre_mul_comm I.toNARing (hZC hc) (I.mul x b)).symm
  have h4 : I.mul (I.mul x b) (I.mul x d) = I.mul (I.mul x d) (I.mul x b) := by
    have hpull : ∀ u ∈ Z, ∀ v ∈ Z,
        I.mul (I.mul x u) (I.mul x v) = I.mul (I.mul x x) (I.mul u v) := by
      intro u hu v hv
      rw [← centre_mul_assoc_right I.toNARing (hZC hv),
        centre_mul_assoc_mid I.toNARing (hZC hu),
        centre_mul_comm I.toNARing (hZC hu) x,
        ← centre_mul_assoc_right I.toNARing (hZC hu),
        centre_mul_assoc_right I.toNARing (hZC hv)]
    rw [hpull b hb d hd, hpull d hd b hb, centre_mul_comm I.toNARing (hZC hb) d]
  simp only [I.left_distrib, I.right_distrib, h1, h2, h3, h4]
  change (I.mul c a + I.mul c (I.mul x b)) + (I.mul (I.mul x d) a + I.mul (I.mul x d) (I.mul x b)) =
    (I.mul c a + I.mul (I.mul x d) a) + (I.mul c (I.mul x b) + I.mul (I.mul x d) (I.mul x b))
  abel

lemma mul_self_mul_eq (I : InvolutiveRing R) (x : R) :
    I.mul (I.mul x x) x = I.mul x (I.mul x x) := by
  rw [I.mul_self_eq, I.toNARing.sub_mul, I.toNARing.mul_sub,
    centre_mul_assoc_mid I.toNARing (I.trace_mem_realAxis x).1,
    centre_mul_comm I.toNARing (I.trace_mem_realAxis x).1 x,
    centre_mul_comm I.toNARing (I.norm_mem_realAxis x).1 x]

lemma adjSubring_isAssoc (I : InvolutiveRing R) {Z : Set R}
    (hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre) (hRZ : I.realAxis ⊆ Z) (x : R) :
    (I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsAssoc := by
  rintro ⟨u, a, ha, b, hb, rfl⟩ ⟨v, c, hc, d, hd, rfl⟩ ⟨w, e, he, f, hf, rfl⟩
  apply Subtype.ext
  change I.mul (I.mul (I.add a (I.mul x b)) (I.add c (I.mul x d))) (I.add e (I.mul x f)) =
    I.mul (I.add a (I.mul x b)) (I.mul (I.add c (I.mul x d)) (I.add e (I.mul x f)))
  rw [← I.toNARing.assoc_eq_zero_iff]
  simp only [I.toNARing.assoc_add_left, I.toNARing.assoc_add_mid, I.toNARing.assoc_add_right]
  have hz1 : ∀ p q : R, I.toNARing.assoc a p q = I.zero := fun p q => ((hZC ha).1 p q).1
  have hz2 : ∀ p q : R, I.toNARing.assoc p c q = I.zero := fun p q => ((hZC hc).1 p q).2.1
  have hz3 : ∀ p q : R, I.toNARing.assoc p q e = I.zero := fun p q => ((hZC he).1 p q).2.2
  have hxxx : I.toNARing.assoc (I.mul x b) (I.mul x d) (I.mul x f) = I.zero := by
    rw [I.toNARing.assoc_eq_zero_iff]
    have hL : I.mul (I.mul (I.mul x b) (I.mul x d)) (I.mul x f) =
        I.mul (I.mul (I.mul x x) x) (I.mul (I.mul b d) f) := by
      rw [← centre_mul_assoc_right I.toNARing (hZC hd) (I.mul x b) x,
        centre_mul_assoc_mid I.toNARing (hZC hb) x x,
        centre_mul_comm I.toNARing (hZC hb) x,
        ← centre_mul_assoc_right I.toNARing (hZC hb) x x,
        centre_mul_assoc_right I.toNARing (hZC hd) (I.mul x x) b,
        ← centre_mul_assoc_right I.toNARing (hZC hf),
        centre_mul_assoc_mid I.toNARing (hZC (hZ.2.2.2.2 b hb d hd)) (I.mul x x) x,
        centre_mul_comm I.toNARing (hZC (hZ.2.2.2.2 b hb d hd)) x,
        ← centre_mul_assoc_right I.toNARing (hZC (hZ.2.2.2.2 b hb d hd)) (I.mul x x) x,
        centre_mul_assoc_right I.toNARing (hZC hf)]
    have hR : I.mul (I.mul x b) (I.mul (I.mul x d) (I.mul x f)) =
        I.mul (I.mul x (I.mul x x)) (I.mul b (I.mul d f)) := by
      rw [← centre_mul_assoc_right I.toNARing (hZC hf) (I.mul x d) x,
        centre_mul_assoc_mid I.toNARing (hZC hd) x x,
        centre_mul_comm I.toNARing (hZC hd) x,
        ← centre_mul_assoc_right I.toNARing (hZC hd) x x,
        centre_mul_assoc_right I.toNARing (hZC hf) (I.mul x x) d,
        ← centre_mul_assoc_right I.toNARing (hZC (hZ.2.2.2.2 d hd f hf)) (I.mul x b) (I.mul x x),
        centre_mul_assoc_mid I.toNARing (hZC hb) x (I.mul x x),
        centre_mul_comm I.toNARing (hZC hb) (I.mul x x),
        ← centre_mul_assoc_right I.toNARing (hZC hb) x (I.mul x x),
        centre_mul_assoc_right I.toNARing (hZC (hZ.2.2.2.2 d hd f hf))]
    rw [hL, hR, I.mul_self_mul_eq, centre_mul_assoc_left I.toNARing (hZC hb)]
  simp only [hz1, hz2, hz3, hxxx, I.add_zero]

/-- Proposition 31.1.9 (part 2): Every involutive ring is `ℕ`-associative. -/
theorem isNatAssoc (I : InvolutiveRing R) : I.toNARing.IsNatAssoc := by
  intro x
  let S := I.toNARing.subringNARing (I.adjSubring_isSubring I.realAxis_isSubring
    (fun _ h => h.1) subset_rfl x)
  have hSassoc := I.adjSubring_isAssoc I.realAxis_isSubring (fun _ h => h.1) subset_rfl x
  let xS : I.adjSubring I.realAxis x :=
    ⟨x, I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
      by rw [I.mul_one, I.zero_add]⟩
  let powS : ℕ → I.adjSubring I.realAxis x :=
    fun n => Nat.rec S.one (fun _ acc => S.mul acc xS) n
  refine ⟨fun n => (powS n).1, ?_, ?_⟩
  · change (S.mul S.one xS).1 = x
    rw [S.one_mul]
  · intro n m _ _
    have hpow : ∀ k : ℕ, S.mul (powS n) (powS k) = powS (n + k) := by
      intro k
      induction k with
      | zero => exact S.mul_one (powS n)
      | succ k ih =>
        calc S.mul (powS n) (S.mul (powS k) xS)
            = S.mul (S.mul (powS n) (powS k)) xS := (hSassoc _ _ _).symm
          _ = S.mul (powS (n + k)) xS := by rw [ih]
          _ = powS (n + (k + 1)) := rfl
    exact congrArg Subtype.val (hpow m)

/-- Proposition 31.1.9 (part 3): If every nonzero element has norm invertible in `Z`, then
`Z + x · Z` is a field and `R` is invertible and `ℤ`-associative, with
`x⁻¹ = n(x)⁻¹ · x̄`. -/
theorem adjSubring_isDivision_and_isIntAssoc (I : InvolutiveRing R) {Z : Set R}
    (hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre) (hRZ : I.realAxis ⊆ Z)
    (hNinv : ∀ y : R, y ≠ I.zero → ∃ u ∈ Z, I.mul u (I.norm y) = I.one) :
    (∀ x : R, (I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsDivision) ∧
    I.toNARing.IsInvertible ∧ I.toNARing.IsIntAssoc ∧
    (∀ x u : R, u ∈ Z → I.mul u (I.norm x) = I.one →
      I.mul (I.mul u (I.inv x)) x = I.one ∧ I.mul x (I.mul u (I.inv x)) = I.one) := by
  have hinv_formula : ∀ x u : R, u ∈ Z → I.mul u (I.norm x) = I.one →
      I.mul (I.mul u (I.inv x)) x = I.one ∧ I.mul x (I.mul u (I.inv x)) = I.one := by
    intro x u hu hun
    have h1 : I.mul (I.mul u (I.inv x)) x = I.one := by
      have hni : I.mul (I.inv x) x = I.norm x := by
        simpa only [norm, I.inv_inv] using I.norm_inv x
      rw [centre_mul_assoc_left I.toNARing (hZC hu), hni, hun]
    have h2 : I.mul x (I.mul u (I.inv x)) = I.one := by
      rw [← centre_mul_assoc_mid I.toNARing (hZC hu),
        ← centre_mul_comm I.toNARing (hZC hu) x,
        centre_mul_assoc_left I.toNARing (hZC hu)]
      exact hun
    exact ⟨h1, h2⟩
  have hdiv : ∀ x : R,
      (I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsDivision := by
    intro x
    let S := I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)
    have hScomm := I.adjSubring_isComm hZ hZC hRZ x
    have hSassoc := I.adjSubring_isAssoc hZ hZC hRZ x
    intro y hy z
    have hy0 : y.1 ≠ I.zero := fun h => hy (Subtype.ext h)
    obtain ⟨u, huZ, hun⟩ := hNinv y.1 hy0
    have hyinv_mem : I.inv y.1 ∈ I.adjSubring Z x := by
      rcases y.2 with ⟨a, ha, b, hb, hy_eq⟩
      rw [hy_eq, I.inv_add, I.inv_mul, I.inv_eq_sub_trace x]
      have ha_inv : I.inv a ∈ Z := by
        have hta : I.trace a ∈ Z := hRZ (I.trace_mem_realAxis a)
        rw [I.inv_eq_sub_trace a]
        exact hZ.2.2.2.1 _ hta _ (hZ.2.2.1 _ ha)
      have hb_inv : I.inv b ∈ Z := by
        have htb : I.trace b ∈ Z := hRZ (I.trace_mem_realAxis b)
        rw [I.inv_eq_sub_trace b]
        exact hZ.2.2.2.1 _ htb _ (hZ.2.2.1 _ hb)
      have htxZ : I.trace x ∈ Z := hRZ (I.trace_mem_realAxis x)
      refine ⟨I.add (I.inv a) (I.mul (I.inv b) (I.trace x)),
        hZ.2.2.2.1 _ ha_inv _ (hZ.2.2.2.2 _ hb_inv _ htxZ),
        I.toNARing.neg (I.inv b), hZ.2.2.1 _ hb_inv, ?_⟩
      let := I.toNARing.toAddCommGroup
      rw [I.toNARing.mul_sub, I.toNARing.mul_neg,
        centre_mul_comm I.toNARing (hZC hb_inv) x]
      change I.inv a + (I.mul (I.inv b) (I.trace x) - I.mul x (I.inv b)) =
        (I.inv a + I.mul (I.inv b) (I.trace x)) + -I.mul x (I.inv b)
      abel
    have hu_mem : u ∈ I.adjSubring Z x :=
      ⟨u, huZ, I.zero, hZ.1, by rw [I.toNARing.mul_zero, I.add_zero]⟩
    let yinv : I.adjSubring Z x := S.mul ⟨u, hu_mem⟩ ⟨I.inv y.1, hyinv_mem⟩
    have hyyinv : S.mul y yinv = S.one := Subtype.ext (hinv_formula y.1 u huZ hun).2
    have hyinvy : S.mul yinv y = S.one := Subtype.ext (hinv_formula y.1 u huZ hun).1
    refine ⟨⟨S.mul yinv z, ?_, ?_⟩, ⟨S.mul z yinv, ?_, ?_⟩⟩
    · change S.mul y (S.mul yinv z) = z
      rw [← hSassoc, hyyinv, S.one_mul]
    · intro w hw
      calc w = S.mul S.one w := (S.one_mul w).symm
        _ = S.mul (S.mul yinv y) w := by rw [hyinvy]
        _ = S.mul yinv (S.mul y w) := hSassoc yinv y w
        _ = S.mul yinv z := by rw [hw]
    · change S.mul (S.mul z yinv) y = z
      rw [hSassoc, hyinvy, S.mul_one]
    · intro w hw
      calc w = S.mul w S.one := (S.mul_one w).symm
        _ = S.mul w (S.mul y yinv) := by rw [hyyinv]
        _ = S.mul (S.mul w y) yinv := (hSassoc w y yinv).symm
        _ = S.mul z yinv := by rw [hw]
  have hInv : I.toNARing.IsInvertible := by
    intro a ha
    obtain ⟨u, huZ, hun⟩ := hNinv a ha
    exact ⟨I.mul u (I.inv a), (hinv_formula a u huZ hun).2, (hinv_formula a u huZ hun).1⟩
  have hZassoc : I.toNARing.IsIntAssoc := by
    intro x
    by_cases hx : x = I.zero
    · refine ⟨fun _ => I.zero, hx.symm, ?_⟩
      intro n m; exact I.toNARing.zero_mul I.zero
    · let S := I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)
      let : DivisionRing (I.adjSubring Z x) :=
        S.toDivisionRing (I.adjSubring_isAssoc hZ hZC hRZ x) (hdiv x)
      let xS : I.adjSubring Z x :=
        ⟨x, I.zero, hZ.1, I.one, hZ.2.1, by rw [I.mul_one, I.zero_add]⟩
      have hxS : xS ≠ 0 := fun h => hx (congrArg Subtype.val h)
      refine ⟨fun n => (xS ^ n).1, ?_, ?_⟩
      · change (xS ^ (1 : ℤ)).1 = x; simp [xS]
      · intro n m
        change (xS ^ n * xS ^ m).1 = (xS ^ (n + m)).1
        rw [zpow_add₀ hxS]
  exact ⟨hdiv, hInv, hZassoc, hinv_formula⟩

/-- Definition 31.1.10: Isomorphism of involutive rings. -/
def IsIso {S : Type v} (I : InvolutiveRing R) (J : InvolutiveRing S) : Prop :=
  ∃ F : R ≃ S,
    (∀ x y : R, F (I.add x y) = J.add (F x) (F y)) ∧
    (∀ x y : R, F (I.mul x y) = J.mul (F x) (F y)) ∧
    (∀ x : R, F (I.inv x) = J.inv (F x))

/-! ### §31.2 Some classes of involutive rings -/

/-- Definition 31.2.1: An involutive ring is Boolean if `x + x = 0` for all `x`. -/
def IsBoolean (I : InvolutiveRing R) : Prop :=
  ∀ x : R, I.add x x = I.zero

/-- Definition 31.2.1: An involutive ring has trivial involution if `x̄ = x` for all `x`. -/
def HasTrivialInv (I : InvolutiveRing R) : Prop :=
  ∀ x : R, I.inv x = x

/-- Exercise 31.2.2: A ring is Boolean iff `1 + 1 = 0`. -/
lemma isBoolean_iff_one_add_one (I : InvolutiveRing R) :
    I.IsBoolean ↔ I.add I.one I.one = I.zero := by
  constructor
  · intro h; exact h I.one
  · intro h x
    calc I.add x x = I.add (I.mul x I.one) (I.mul x I.one) := by rw [I.mul_one]
      _ = I.mul x (I.add I.one I.one) := (I.left_distrib x I.one I.one).symm
      _ = I.zero := by rw [h, I.toNARing.mul_zero]

/-- Definition 31.2.3: An involutive ring is anisotropic if `x ≠ 0 → n(x) ≠ 0`. -/
def IsAnisotropic (I : InvolutiveRing R) : Prop :=
  ∀ x : R, x ≠ I.zero → I.norm x ≠ I.zero

/-- Proposition 31.2.4: An involutive ring with no zero divisors is anisotropic. -/
lemma isAnisotropic_of_hasNoZeroDivisors (I : InvolutiveRing R)
    (hNZD : I.toNARing.HasNoZeroDivisors) : I.IsAnisotropic := by
  intro x hx hnx
  rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) x (I.inv x) hnx with h | h
  · exact hx h
  · exact hx (by rw [← I.inv_inv x, h, I.inv_zero])

/-- Definition 31.2.5: An involutive ring is an involutive algebra if its real axis is a field. -/
def IsInvolutiveAlgebra (I : InvolutiveRing R) : Prop :=
  (I.toNARing.subringNARing I.realAxis_isSubring).IsDivision

/-- Corollary 31.2.6: Every alternative division involutive ring is an involutive algebra. -/
lemma isInvolutiveAlgebra_of_isAlt_isDivision (I : InvolutiveRing R)
    (hA : I.toNARing.IsAlt) (hD : I.toNARing.IsDivision) : I.IsInvolutiveAlgebra :=
  I.realAxis_isDivision hA hD

/-- Proposition 31.2.7: Every anisotropic involutive algebra is invertible and `ℤ`-associative. -/
theorem isInvertible_and_isIntAssoc_of_isAnisotropic (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) (hAniso : I.IsAnisotropic) :
    I.toNARing.IsInvertible ∧ I.toNARing.IsIntAssoc := by
  have hNinv : ∀ y : R, y ≠ I.zero → ∃ u ∈ I.realAxis, I.mul u (I.norm y) = I.one := by
    intro y hy
    have hny : I.norm y ≠ I.zero := hAniso y hy
    have hnyR : (⟨I.norm y, I.norm_mem_realAxis y⟩ : I.realAxis) ≠
        (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
      fun h => hny (congrArg Subtype.val h)
    obtain ⟨u, hu, _⟩ := (hAlg ⟨I.norm y, I.norm_mem_realAxis y⟩ hnyR
      (I.toNARing.subringNARing I.realAxis_isSubring).one).2
    exact ⟨u.1, u.2, congrArg Subtype.val hu⟩
  have h := I.adjSubring_isDivision_and_isIntAssoc I.realAxis_isSubring
    (fun _ h => h.1) subset_rfl hNinv
  exact ⟨h.2.1, h.2.2.1⟩

/-- The `Field` structure on the real axis of an involutive algebra. -/
@[instance_reducible]
noncomputable def realAxisField (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) :
    Field I.realAxis :=
  letI : DivisionRing I.realAxis :=
    (I.toNARing.subringNARing I.realAxis_isSubring).toDivisionRing I.realAxis_isAssoc hAlg
  { ‹DivisionRing I.realAxis› with
    mul_comm := fun a b => I.realAxis_isComm a b }

/-- The vector space (`Module`) structure of an involutive algebra `R` over its real axis. -/
@[instance_reducible]
noncomputable def realAxisModule (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) :
    @Module I.realAxis R (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid :=
  letI := I.realAxisField hAlg
  letI := I.toNARing.toAddCommGroup
  { smul := fun r x => I.mul r.1 x
    one_smul := fun x => I.one_mul x
    mul_smul := fun r s x => centre_mul_assoc_left I.toNARing r.2.1 s.1 x
    smul_zero := fun r => I.toNARing.mul_zero r.1
    smul_add := fun r x y => I.left_distrib r.1 x y
    add_smul := fun r s x => I.right_distrib r.1 s.1 x
    zero_smul := fun x => I.toNARing.zero_mul x }

/-- Definition 31.2.8: An involutive algebra is finite-dimensional if `R` is finite-dimensional
over `ℝ(R)`. -/
def IsFiniteDim (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) : Prop :=
  @Module.Finite I.realAxis R (I.realAxisField hAlg).toSemiring
    I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg)

/-- Proposition 31.2.9: A finite-dimensional involutive algebra is division iff it has no
zero divisors. -/
theorem isDivision_iff_hasNoZeroDivisors_of_isFiniteDim (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) (hFD : I.IsFiniteDim hAlg) :
    I.toNARing.IsDivision ↔ I.toNARing.HasNoZeroDivisors := by
  constructor
  · exact fun hD => hD.hasNoZeroDivisors
  · intro hNZD a ha b
    let := I.realAxisField hAlg
    let := I.toNARing.toAddCommGroup
    let := I.realAxisModule hAlg
    have : Module.Finite I.realAxis R := hFD
    let La : R →ₗ[I.realAxis] R :=
      { toFun := fun x => I.mul a x
        map_add' := fun x y => I.left_distrib a x y
        map_smul' := fun r x => by
          change I.mul a (I.mul r.1 x) = I.mul r.1 (I.mul a x)
          rw [← centre_mul_assoc_mid I.toNARing r.2.1 a x,
            ← centre_mul_comm I.toNARing r.2.1 a,
            centre_mul_assoc_left I.toNARing r.2.1 a x] }
    let Ra : R →ₗ[I.realAxis] R :=
      { toFun := fun x => I.mul x a
        map_add' := fun x y => I.right_distrib x y a
        map_smul' := fun r x => by
          change I.mul (I.mul r.1 x) a = I.mul r.1 (I.mul x a)
          exact centre_mul_assoc_left I.toNARing r.2.1 x a }
    have hLa_inj : Function.Injective La := by
      intro x y hxy
      have h0 : I.mul a (I.toNARing.sub x y) = I.zero := by
        rw [I.toNARing.mul_sub, I.toNARing.sub_eq_zero]; exact hxy
      rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) a _ h0 with h | h
      · exact absurd h ha
      · exact I.toNARing.sub_eq_zero.mp h
    have hRa_inj : Function.Injective Ra := by
      intro x y hxy
      have h0 : I.mul (I.toNARing.sub x y) a = I.zero := by
        rw [I.toNARing.sub_mul, I.toNARing.sub_eq_zero]; exact hxy
      rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ a h0 with h | h
      · exact I.toNARing.sub_eq_zero.mp h
      · exact absurd h ha
    have hLa_surj : Function.Surjective La := LinearMap.injective_iff_surjective.mp hLa_inj
    have hRa_surj : Function.Surjective Ra := LinearMap.injective_iff_surjective.mp hRa_inj
    obtain ⟨x, hx⟩ := hLa_surj b
    obtain ⟨y, hy⟩ := hRa_surj b
    exact ⟨⟨x, hx, fun x' hx' => hLa_inj (hx'.trans hx.symm)⟩,
      ⟨y, hy, fun y' hy' => hRa_inj (hy'.trans hy.symm)⟩⟩

/-- Definition 31.2.10: An involutive ring is norm-multiplicative if `n(x · y) = n(x) · n(y)`. -/
def IsNormMult (I : InvolutiveRing R) : Prop :=
  ∀ x y : R, I.norm (I.mul x y) = I.mul (I.norm x) (I.norm y)

/-- Proposition 31.2.11: Every alternative involutive ring is norm-multiplicative. -/
theorem isNormMult_of_isAlt (I : InvolutiveRing R) (hA : I.toNARing.IsAlt) : I.IsNormMult := by
  intro x y
  let G := I.toNARing.nucleus ∪ {x, y}
  let S := I.toNARing.subringClosure G
  have hS := I.toNARing.subringClosure_isSubring G
  have hAssoc := hA.subringClosure_nucleus_pair_assoc x y
  have hxS : x ∈ S := I.toNARing.subset_subringClosure G (Or.inr (Or.inl rfl))
  have hyS : y ∈ S := I.toNARing.subset_subringClosure G (Or.inr (Or.inr rfl))
  have htxS : I.trace x ∈ S :=
    I.toNARing.subset_subringClosure G (Or.inl (I.trace_mem_centre x).1)
  have htyS : I.trace y ∈ S :=
    I.toNARing.subset_subringClosure G (Or.inl (I.trace_mem_centre y).1)
  have hxbarS : I.inv x ∈ S := by
    rw [I.inv_eq_sub_trace x]; exact hS.2.2.2.1 _ htxS _ (hS.2.2.1 _ hxS)
  have hybarS : I.inv y ∈ S := by
    rw [I.inv_eq_sub_trace y]; exact hS.2.2.2.1 _ htyS _ (hS.2.2.1 _ hyS)
  have hnyS : I.norm y ∈ S := hS.2.2.2.2 _ hyS _ hybarS
  have hass : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, I.mul (I.mul a b) c = I.mul a (I.mul b c) :=
    fun a ha b hb c hc => (I.toNARing.assoc_eq_zero_iff a b c).mp (hAssoc a ha b hb c hc)
  calc I.norm (I.mul x y) = I.mul (I.mul x y) (I.mul (I.inv y) (I.inv x)) := by
        simp only [norm, I.inv_mul]
    _ = I.mul x (I.mul y (I.mul (I.inv y) (I.inv x))) :=
        hass x hxS y hyS _ (hS.2.2.2.2 _ hybarS _ hxbarS)
    _ = I.mul x (I.mul (I.norm y) (I.inv x)) := by
        rw [← hass y hyS (I.inv y) hybarS (I.inv x) hxbarS]; rfl
    _ = I.mul (I.mul x (I.norm y)) (I.inv x) := (hass x hxS _ hnyS _ hxbarS).symm
    _ = I.mul (I.mul (I.norm y) x) (I.inv x) := by
        rw [← centre_mul_comm I.toNARing (I.norm_mem_realAxis y).1 x]
    _ = I.mul (I.norm y) (I.norm x) := hass _ hnyS x hxS _ hxbarS
    _ = I.mul (I.norm x) (I.norm y) :=
        centre_mul_comm I.toNARing (I.norm_mem_realAxis y).1 (I.norm x)

/-- Proposition 31.2.12 (with Claim 31.2.13): An involutive algebra without zero divisors is
norm-multiplicative iff it is reversive. -/
theorem isNormMult_iff_isReversive (I : InvolutiveRing R)
    (hAlg : I.IsInvolutiveAlgebra) (hNZD : I.toNARing.HasNoZeroDivisors) :
    I.IsNormMult ↔ I.toNARing.IsReversive := by
  have hAniso : I.IsAnisotropic := I.isAnisotropic_of_hasNoZeroDivisors hNZD
  have hInv : I.toNARing.IsInvertible :=
    (I.isInvertible_and_isIntAssoc_of_isAnisotropic hAlg hAniso).1
  have hUI : I.toNARing.IsUniquelyInvertible := by
    intro a ha
    obtain ⟨b, hb1, hb2⟩ := hInv a ha
    refine ⟨b, ⟨hb1, hb2⟩, fun c ⟨hc1, _⟩ => ?_⟩
    have h0 : I.mul a (I.toNARing.sub c b) = I.zero := by
      rw [I.toNARing.mul_sub, hc1, hb1, I.toNARing.sub_eq_zero]
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) a _ h0 with h | h
    · exact absurd h ha
    · exact I.toNARing.sub_eq_zero.mp h
  have hnorm_inv : ∀ x : R, (hx : x ≠ I.zero) →
      I.inv x = I.mul (I.norm x) (I.toNARing.mulInv hUI hx) := by
    intro x hx
    have hnx : I.norm x ≠ I.zero := hAniso x hx
    have hnxR : (⟨I.norm x, I.norm_mem_realAxis x⟩ : I.realAxis) ≠
        (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
      fun h => hnx (congrArg Subtype.val h)
    obtain ⟨u, hu, _⟩ := (hAlg ⟨I.norm x, I.norm_mem_realAxis x⟩ hnxR
      (I.toNARing.subringNARing I.realAxis_isSubring).one).2
    have hun : I.mul u.1 (I.norm x) = I.one := congrArg Subtype.val hu
    have hinv_eq : I.mul u.1 (I.inv x) = I.toNARing.mulInv hUI hx := by
      apply I.toNARing.mulInv_unique hUI hx
      · rw [← centre_mul_assoc_mid I.toNARing u.2.1,
          ← centre_mul_comm I.toNARing u.2.1 x,
          centre_mul_assoc_left I.toNARing u.2.1]
        exact hun
      · have hni : I.mul (I.inv x) x = I.norm x := by
          simpa only [norm, I.inv_inv] using I.norm_inv x
        rw [centre_mul_assoc_left I.toNARing u.2.1, hni, hun]
    rw [← hinv_eq, ← centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis x).1,
      centre_mul_comm I.toNARing (I.norm_mem_realAxis x).1 u.1, hun, I.one_mul]
  -- Claim 31.2.13
  have hclaim : ∀ x y : R, (hx : x ≠ I.zero) → (hy : y ≠ I.zero) →
      (hxy : I.mul x y ≠ I.zero) →
      I.mul (I.norm (I.mul x y)) (I.toNARing.mulInv hUI hxy) =
      I.mul (I.mul (I.norm x) (I.norm y))
        (I.mul (I.toNARing.mulInv hUI hy) (I.toNARing.mulInv hUI hx)) := by
    intro x y hx hy hxy
    rw [← hnorm_inv (I.mul x y) hxy, I.inv_mul, hnorm_inv y hy, hnorm_inv x hx,
      centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis y).1,
      ← centre_mul_assoc_mid I.toNARing (I.norm_mem_realAxis x).1,
      ← centre_mul_comm I.toNARing (I.norm_mem_realAxis x).1 (I.toNARing.mulInv hUI hy),
      centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis x).1,
      ← centre_mul_assoc_left I.toNARing (I.norm_mem_realAxis y).1,
      centre_mul_comm I.toNARing (I.norm_mem_realAxis y).1 (I.norm x)]
  constructor
  · intro hNM
    refine ⟨hUI, fun x y hxy => ?_⟩
    have hx : x ≠ I.zero := fun h => hxy (by rw [h, I.toNARing.zero_mul])
    have hy : y ≠ I.zero := fun h => hxy (by rw [h, I.toNARing.mul_zero])
    have hcl := hclaim x y hx hy hxy
    rw [hNM x y] at hcl
    have h0 : I.mul (I.mul (I.norm x) (I.norm y))
        (I.toNARing.sub (I.toNARing.mulInv hUI hxy)
          (I.mul (I.toNARing.mulInv hUI hy) (I.toNARing.mulInv hUI hx))) = I.zero := by
      rw [I.toNARing.mul_sub, I.toNARing.sub_eq_zero]; exact hcl
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h0 with h | h
    · exfalso
      rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h with h1 | h2
      · exact hAniso x hx h1
      · exact hAniso y hy h2
    · exact I.toNARing.sub_eq_zero.mp h
  · rintro ⟨hUI', hRev⟩ x y
    by_cases hx : x = I.zero
    · simp [hx, I.toNARing.zero_mul, I.norm_zero]
    by_cases hy : y = I.zero
    · simp [hy, I.toNARing.mul_zero, I.norm_zero]
    have hxy : I.mul x y ≠ I.zero := fun h =>
      (I.toNARing.hasNoZeroDivisors_iff.mp hNZD x y h).elim hx hy
    have hcl := hclaim x y hx hy hxy
    have hrev' : I.toNARing.mulInv hUI hxy =
        I.mul (I.toNARing.mulInv hUI hy) (I.toNARing.mulInv hUI hx) := by
      have heq : ∀ z (hz : z ≠ I.zero), I.toNARing.mulInv hUI hz = I.toNARing.mulInv hUI' hz :=
        fun z hz => I.toNARing.mulInv_unique hUI' hz
          (I.toNARing.mul_mulInv hUI hz) (I.toNARing.mulInv_mul hUI hz)
      rw [heq _ hxy, heq _ hy, heq _ hx]
      exact hRev x y hxy
    rw [hrev'] at hcl
    have h0 : I.mul (I.toNARing.sub (I.norm (I.mul x y)) (I.mul (I.norm x) (I.norm y)))
        (I.mul (I.toNARing.mulInv hUI hy) (I.toNARing.mulInv hUI hx)) = I.zero := by
      rw [I.toNARing.sub_mul, I.toNARing.sub_eq_zero]; exact hcl
    rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h0 with h | h
    · exact I.toNARing.sub_eq_zero.mp h
    · exfalso
      rcases (I.toNARing.hasNoZeroDivisors_iff.mp hNZD) _ _ h with h1 | h2
      · have := I.toNARing.mul_mulInv hUI hy
        rw [h1, I.toNARing.mul_zero] at this
        exact I.zero_ne_one this
      · have := I.toNARing.mul_mulInv hUI hx
        rw [h2, I.toNARing.mul_zero] at this
        exact I.zero_ne_one this

/-- The image of the norm `n[R] = {n(x) : x ∈ R}` (§31.2). -/
def normImage (I : InvolutiveRing R) : Set R :=
  {r | ∃ x : R, I.norm x = r}

/-- The signed norm image `±n[R] = {n(x), -n(x) : x ∈ R}` (§31.2). -/
def pmNormImage (I : InvolutiveRing R) : Set R :=
  {r | ∃ x : R, r = I.norm x ∨ r = I.toNARing.neg (I.norm x)}

/-- The norm-quotient set `n_÷[R] = ⋃_{0 ≠ a ∈ n[R]} {x : a · x ∈ n[R]}` (§31.2). -/
def normDivImage (I : InvolutiveRing R) : Set R :=
  {z | ∃ a ∈ I.normImage, a ≠ I.zero ∧ I.mul a z ∈ I.normImage}

lemma normImage_subset_normDivImage (I : InvolutiveRing R) :
    I.normImage ⊆ I.normDivImage := by
  intro z hz
  exact ⟨I.one, ⟨I.one, I.norm_one⟩, I.zero_ne_one.symm, by rwa [I.one_mul]⟩

/-- Lemma 31.2.14: For any invertible norm-multiplicative involutive ring `R`,
`n[R] = n_÷[R]`. -/
lemma normImage_eq_normDivImage (I : InvolutiveRing R)
    (hInv : I.toNARing.IsInvertible) (hNM : I.IsNormMult) :
    I.normImage = I.normDivImage := by
  refine Set.Subset.antisymm I.normImage_subset_normDivImage ?_
  rintro z ⟨_, ⟨x, rfl⟩, hnx, ⟨y, hy⟩⟩
  have hx : x ≠ I.zero := fun h => hnx (by rw [h, I.norm_zero])
  obtain ⟨xinv, hxxinv, _⟩ := hInv x hx
  refine ⟨I.mul y xinv, ?_⟩
  rw [hNM y xinv, hy, centre_mul_comm I.toNARing (I.norm_mem_realAxis x).1 z,
    centre_mul_assoc_right I.toNARing (I.norm_mem_realAxis xinv).1,
    ← hNM x xinv, hxxinv, I.norm_one, I.mul_one]

/-- Proposition 31.2.15 (1): `[x, y, z] + [z, y, x] = 0` in a flexible involutive ring. -/
lemma flexible_assoc_add_swap (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y z : R) :
    I.add (I.toNARing.assoc x y z) (I.toNARing.assoc z y x) = I.zero :=
  hF.assoc_add_swap x y z

/-- Proposition 31.2.15 (2): `t([x, y, z]) = 0` in a flexible involutive ring. -/
lemma flexible_trace_assoc (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y z : R) :
    I.trace (I.toNARing.assoc x y z) = I.zero := by
  let := I.toNARing.toAddCommGroup
  have h1 : I.inv (I.toNARing.assoc x y z) =
      I.toNARing.neg (I.toNARing.assoc (I.inv z) (I.inv y) (I.inv x)) := by
    simp only [NARing.assoc, I.inv_sub, I.inv_mul]
    change I.mul (I.inv z) (I.mul (I.inv y) (I.inv x)) -
        I.mul (I.mul (I.inv z) (I.inv y)) (I.inv x) =
      -(I.mul (I.mul (I.inv z) (I.inv y)) (I.inv x) -
        I.mul (I.inv z) (I.mul (I.inv y) (I.inv x)))
    abel
  have h2 : I.toNARing.assoc (I.inv z) (I.inv y) (I.inv x) =
      I.toNARing.neg (I.toNARing.assoc z y x) := by
    rw [I.inv_eq_sub_trace z, I.inv_eq_sub_trace y, I.inv_eq_sub_trace x]
    have hsub : ∀ a b c : R,
        I.toNARing.assoc (I.toNARing.sub (I.trace a) a) b c =
          I.toNARing.neg (I.toNARing.assoc a b c) := by
      intro a b c
      rw [NARing.sub, I.toNARing.assoc_add_left, ((I.trace_mem_realAxis a).1.1 b c).1, I.zero_add]
      apply I.toNARing.neg_unique
      rw [← I.toNARing.assoc_add_left, I.toNARing.add_neg_cancel]
      simp [NARing.assoc, I.toNARing.zero_mul, I.toNARing.sub_eq_zero]
    have hsub2 : ∀ a b c : R,
        I.toNARing.assoc a (I.toNARing.sub (I.trace b) b) c =
          I.toNARing.neg (I.toNARing.assoc a b c) := by
      intro a b c
      rw [NARing.sub, I.toNARing.assoc_add_mid, ((I.trace_mem_realAxis b).1.1 a c).2.1, I.zero_add]
      apply I.toNARing.neg_unique
      rw [← I.toNARing.assoc_add_mid, I.toNARing.add_neg_cancel]
      simp [NARing.assoc, I.toNARing.mul_zero, I.toNARing.zero_mul, I.toNARing.sub_eq_zero]
    have hsub3 : ∀ a b c : R,
        I.toNARing.assoc a b (I.toNARing.sub (I.trace c) c) =
          I.toNARing.neg (I.toNARing.assoc a b c) := by
      intro a b c
      rw [NARing.sub, I.toNARing.assoc_add_right,
        ((I.trace_mem_realAxis c).1.1 a b).2.2, I.zero_add]
      apply I.toNARing.neg_unique
      rw [← I.toNARing.assoc_add_right, I.toNARing.add_neg_cancel]
      simp [NARing.assoc, I.toNARing.mul_zero, I.toNARing.sub_eq_zero]
    rw [hsub, hsub2, hsub3]
    change -(-(-(I.toNARing.assoc z y x))) = -(I.toNARing.assoc z y x)
    abel
  have h3 : I.toNARing.assoc z y x = I.toNARing.neg (I.toNARing.assoc x y z) :=
    I.toNARing.neg_unique (hF.assoc_add_swap x y z)
  rw [trace, h1, h2, h3]
  change I.toNARing.assoc x y z + -(-(-(I.toNARing.assoc x y z))) = 0
  abel

/-- Proposition 31.2.15 (3): `x · (x · y) - (y · x) · x = t(x) · [x, y]` in a flexible
involutive ring. -/
lemma flexible_sq_comm (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y : R) :
    I.toNARing.sub (I.mul x (I.mul x y)) (I.mul (I.mul y x) x) =
    I.mul (I.trace x) (I.toNARing.comm x y) := by
  let := I.toNARing.toAddCommGroup
  have hswap := hF.assoc_add_swap x x y
  have hstep : I.toNARing.sub (I.mul x (I.mul x y)) (I.mul (I.mul y x) x) =
      I.toNARing.sub (I.toNARing.comm (I.mul x x) y)
        (I.add (I.toNARing.assoc x x y) (I.toNARing.assoc y x x)) := by
    simp only [NARing.assoc, NARing.comm]
    change I.mul x (I.mul x y) - I.mul (I.mul y x) x =
      (I.mul (I.mul x x) y - I.mul y (I.mul x x)) -
        ((I.mul (I.mul x x) y - I.mul x (I.mul x y)) +
          (I.mul (I.mul y x) x - I.mul y (I.mul x x)))
    abel
  rw [hstep, hswap, I.mul_self_eq]
  have hnx : I.mul (I.norm x) y = I.mul y (I.norm x) :=
    centre_mul_comm I.toNARing (I.norm_mem_centre x) y
  have htx1 : I.mul (I.mul x (I.trace x)) y = I.mul (I.trace x) (I.mul x y) := by
    rw [← centre_mul_comm I.toNARing (I.trace_mem_realAxis x).1 x,
      centre_mul_assoc_left I.toNARing (I.trace_mem_realAxis x).1]
  have htx2 : I.mul y (I.mul x (I.trace x)) = I.mul (I.trace x) (I.mul y x) := by
    rw [← centre_mul_assoc_right I.toNARing (I.trace_mem_realAxis x).1,
      ← centre_mul_comm I.toNARing (I.trace_mem_realAxis x).1]
  simp only [NARing.comm, I.toNARing.sub_mul, I.toNARing.mul_sub, hnx, htx1, htx2]
  change ((I.mul (I.trace x) (I.mul x y) - I.mul y (I.norm x)) -
      (I.mul (I.trace x) (I.mul y x) - I.mul y (I.norm x))) - 0 =
    I.mul (I.trace x) (I.mul x y) - I.mul (I.trace x) (I.mul y x)
  abel

/-- Proposition 31.2.15 (4): `(y · x) · x̄ = x · (x̄ · y)` in a flexible involutive ring. -/
lemma flexible_mul_inv (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y : R) :
    I.mul (I.mul y x) (I.inv x) = I.mul x (I.mul (I.inv x) y) := by
  let := I.toNARing.toAddCommGroup
  have h3 := I.flexible_sq_comm hF x y
  have htx1 : I.mul x (I.mul (I.trace x) y) = I.mul (I.trace x) (I.mul x y) := by
    rw [← centre_mul_assoc_mid I.toNARing (I.trace_mem_realAxis x).1,
      ← centre_mul_comm I.toNARing (I.trace_mem_realAxis x).1 x,
      centre_mul_assoc_left I.toNARing (I.trace_mem_realAxis x).1]
  have htx2 : I.mul (I.mul y x) (I.trace x) = I.mul (I.trace x) (I.mul y x) :=
    (centre_mul_comm I.toNARing (I.trace_mem_realAxis x).1 (I.mul y x)).symm
  rw [I.inv_eq_sub_trace x]
  simp only [I.toNARing.mul_sub, I.toNARing.sub_mul, htx1, htx2]
  rw [NARing.comm, I.toNARing.mul_sub] at h3
  change I.mul (I.trace x) (I.mul y x) - I.mul (I.mul y x) x =
    I.mul (I.trace x) (I.mul x y) - I.mul x (I.mul x y)
  have h3' : I.mul x (I.mul x y) - I.mul (I.mul y x) x =
      I.mul (I.trace x) (I.mul x y) - I.mul (I.trace x) (I.mul y x) := h3
  calc I.mul (I.trace x) (I.mul y x) - I.mul (I.mul y x) x
      = I.mul (I.trace x) (I.mul y x) + (I.mul x (I.mul x y) - I.mul (I.mul y x) x) -
          I.mul x (I.mul x y) := by abel
    _ = I.mul (I.trace x) (I.mul y x) +
          (I.mul (I.trace x) (I.mul x y) - I.mul (I.trace x) (I.mul y x)) -
          I.mul x (I.mul x y) := by rw [h3']
    _ = I.mul (I.trace x) (I.mul x y) - I.mul x (I.mul x y) := by abel

/-- Proposition 31.2.15 (5): `(x · y) · z̄ + x · (z · ȳ) = (y · z̄) · x + z · (ȳ · x)` in a
flexible involutive ring. -/
lemma flexible_five (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y z : R) :
    I.add (I.mul (I.mul x y) (I.inv z)) (I.mul x (I.mul z (I.inv y))) =
    I.add (I.mul (I.mul y (I.inv z)) x) (I.mul z (I.mul (I.inv y) x)) := by
  let := I.toNARing.toAddCommGroup
  have hswap := hF.assoc_add_swap x y (I.inv z)
  have h1 : I.mul (I.mul x y) (I.inv z) =
      I.sub (I.add (I.mul x (I.mul y (I.inv z))) (I.mul (I.inv z) (I.mul y x)))
        (I.mul (I.mul (I.inv z) y) x) := by
    simp only [NARing.assoc] at hswap
    have h0 : (I.mul (I.mul x y) (I.inv z) - I.mul x (I.mul y (I.inv z))) +
        (I.mul (I.mul (I.inv z) y) x - I.mul (I.inv z) (I.mul y x)) = 0 := hswap
    calc I.mul (I.mul x y) (I.inv z)
        = (I.mul (I.mul x y) (I.inv z) - I.mul x (I.mul y (I.inv z)) +
            (I.mul (I.mul (I.inv z) y) x - I.mul (I.inv z) (I.mul y x))) +
          (I.mul x (I.mul y (I.inv z)) + I.mul (I.inv z) (I.mul y x) -
            I.mul (I.mul (I.inv z) y) x) := by abel
      _ = I.mul x (I.mul y (I.inv z)) + I.mul (I.inv z) (I.mul y x) -
            I.mul (I.mul (I.inv z) y) x := by rw [h0, zero_add]
  have h2 : I.toNARing.sub (I.mul (I.inv z) (I.mul y x)) (I.mul z (I.mul (I.inv y) x)) =
      I.mul (I.toNARing.sub (I.mul y (I.trace z)) (I.mul (I.trace y) z)) x := by
    rw [I.inv_eq_sub_trace z, I.inv_eq_sub_trace y]
    simp only [I.toNARing.sub_mul, I.toNARing.mul_sub]
    rw [← centre_mul_assoc_left I.toNARing (I.trace_mem_realAxis z).1,
      centre_mul_comm I.toNARing (I.trace_mem_realAxis z).1 y,
      ← centre_mul_assoc_mid I.toNARing (I.trace_mem_realAxis y).1,
      ← centre_mul_comm I.toNARing (I.trace_mem_realAxis y).1 z]
    change (I.mul (I.mul y (I.trace z)) x - I.mul z (I.mul y x)) -
        (I.mul (I.mul (I.trace y) z) x - I.mul z (I.mul y x)) =
      I.mul (I.mul y (I.trace z)) x - I.mul (I.mul (I.trace y) z) x
    abel
  have h3 : I.add (I.mul y (I.inv z)) (I.mul z (I.inv y)) = I.trace (I.mul y (I.inv z)) := by
    simp only [trace, I.inv_mul, I.inv_inv]
  have h4 : I.mul x (I.trace (I.mul y (I.inv z))) = I.mul (I.trace (I.mul y (I.inv z))) x :=
    (centre_mul_comm I.toNARing (I.trace_mem_realAxis _).1 x).symm
  have h5 : I.toNARing.sub (I.mul y (I.trace z)) (I.mul (I.trace y) z) =
      I.toNARing.sub (I.mul y (I.inv z)) (I.mul (I.inv y) z) := by
    simp only [trace, I.left_distrib, I.right_distrib]
    change (I.mul y z + I.mul y (I.inv z)) - (I.mul y z + I.mul (I.inv y) z) =
      I.mul y (I.inv z) - I.mul (I.inv y) z
    abel
  have h6 : I.trace (I.mul y (I.inv z)) =
      I.add (I.mul (I.inv z) y) (I.mul (I.inv y) z) := by
    rw [I.trace_mul_comm y (I.inv z)]
    simp only [trace, I.inv_mul, I.inv_inv]
  rw [h1]
  have hcomb : I.mul x (I.mul y (I.inv z)) + I.mul x (I.mul z (I.inv y)) =
      I.mul (I.trace (I.mul y (I.inv z))) x := by
    change I.add (I.mul x (I.mul y (I.inv z))) (I.mul x (I.mul z (I.inv y))) = _
    rw [← I.left_distrib, h3, h4]
  have hcomb2 : I.mul (I.trace (I.mul y (I.inv z))) x - I.mul (I.mul (I.inv z) y) x -
      I.mul (I.mul y (I.inv z)) x +
      (I.mul (I.inv z) (I.mul y x) - I.mul z (I.mul (I.inv y) x)) = 0 := by
    change I.mul (I.trace (I.mul y (I.inv z))) x - I.mul (I.mul (I.inv z) y) x -
      I.mul (I.mul y (I.inv z)) x +
      I.toNARing.sub (I.mul (I.inv z) (I.mul y x)) (I.mul z (I.mul (I.inv y) x)) = 0
    rw [h2, h5, h6, I.right_distrib, I.toNARing.sub_mul]
    change (I.mul (I.mul (I.inv z) y) x + I.mul (I.mul (I.inv y) z) x) -
      I.mul (I.mul (I.inv z) y) x - I.mul (I.mul y (I.inv z)) x +
      (I.mul (I.mul y (I.inv z)) x - I.mul (I.mul (I.inv y) z) x) = 0
    abel
  calc (I.mul x (I.mul y (I.inv z)) + I.mul (I.inv z) (I.mul y x) -
          I.mul (I.mul (I.inv z) y) x) + I.mul x (I.mul z (I.inv y))
      = (I.mul x (I.mul y (I.inv z)) + I.mul x (I.mul z (I.inv y))) -
          I.mul (I.mul (I.inv z) y) x - I.mul (I.mul y (I.inv z)) x +
          (I.mul (I.inv z) (I.mul y x) - I.mul z (I.mul (I.inv y) x)) +
          (I.mul (I.mul y (I.inv z)) x + I.mul z (I.mul (I.inv y) x)) := by abel
    _ = I.mul (I.mul y (I.inv z)) x + I.mul z (I.mul (I.inv y) x) := by
          rw [hcomb, hcomb2, zero_add]

end InvolutiveRing

end Liner
