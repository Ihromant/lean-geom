import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel
import LeanGeom.Liner.Loops

/-!
# Non-Associative and Alternative Rings (§30.1–30.2)

Formalization of Chapter 30, Sections 30.1 and 30.2:
- `NARing`: unital non-associative rings with `0 ≠ 1` (Def 30.1.1)
- Hankel's theorem: commutativity of addition (Thm 30.1.2)
- Ring properties: commutative, associative, alternative, flexible, monoassociative,
  division, inversive, invertible, uniquely invertible, reversive (Def 30.1.3)
- Zero divisors and Proposition 30.1.6
- `ℕ`-associativity and `ℤ`-associativity (Def 30.1.7)
- Commutator, associator, Teichmüller identity (Def 30.2.1–Lem 30.2.5)
- Identities in flexible, alternative, and left-Bol rings (Prop 30.2.6–Prop 30.2.11)
-/

universe u

namespace Liner

/-! ## §30.1 Rings -/

/-- A (non-associative, unital, nontrivial) ring (Def 30.1.1). -/
structure NARing (R : Type u) where
  add : R → R → R
  mul : R → R → R
  zero : R
  one : R
  zero_ne_one : zero ≠ one
  add_assoc : ∀ x y z : R, add x (add y z) = add (add x y) z
  add_zero : ∀ x : R, add x zero = x
  zero_add : ∀ x : R, add zero x = x
  exists_add_inv : ∀ x : R, ∃ y : R, add x y = zero ∧ add y x = zero
  mul_one : ∀ x : R, mul x one = x
  one_mul : ∀ x : R, mul one x = x
  left_distrib : ∀ a x y : R, mul a (add x y) = add (mul a x) (mul a y)
  right_distrib : ∀ x y b : R, mul (add x y) b = add (mul x b) (mul y b)

namespace NARing

variable {R : Type u} (A : NARing R)

/-- Additive inverse in a ring `A`. -/
noncomputable def neg (x : R) : R :=
  Classical.choose (A.exists_add_inv x)

lemma add_neg_cancel (x : R) : A.add x (A.neg x) = A.zero :=
  (Classical.choose_spec (A.exists_add_inv x)).1

lemma neg_add_cancel (x : R) : A.add (A.neg x) x = A.zero :=
  (Classical.choose_spec (A.exists_add_inv x)).2

/-- Subtraction in a ring `A`. -/
noncomputable def sub (x y : R) : R :=
  A.add x (A.neg y)

lemma add_left_cancel {a x y : R} (h : A.add a x = A.add a y) : x = y := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [A.add_assoc, A.add_assoc, A.neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

lemma add_right_cancel {a x y : R} (h : A.add x a = A.add y a) : x = y := by
  have h1 := congrArg (fun t => A.add t (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_neg_cancel, A.add_zero, A.add_zero] at h1
  exact h1

/-- **Theorem 30.1.2 (Hankel, 1867).** For every ring `A`, the additive group `(R, +)` is
commutative. -/
theorem add_comm (x y : R) : A.add x y = A.add y x := by
  have h1 : A.mul (A.add A.one A.one) (A.add x y) =
      A.add (A.add x y) (A.add x y) := by
    rw [A.right_distrib, A.one_mul]
  have h2 : A.mul (A.add A.one A.one) (A.add x y) =
      A.add (A.add x x) (A.add y y) := by
    rw [A.left_distrib, A.right_distrib, A.right_distrib, A.one_mul, A.one_mul]
  have h3 : A.add x (A.add (A.add y x) y) = A.add x (A.add (A.add x y) y) := by
    have h4 : A.add (A.add x y) (A.add x y) = A.add (A.add x x) (A.add y y) := h1.symm.trans h2
    simpa only [A.add_assoc] using h4
  exact (A.add_right_cancel (A.add_left_cancel h3)).symm

/-- The additive commutative group structure on a ring `A`. -/
@[instance_reducible]
noncomputable def toAddCommGroup : AddCommGroup R :=
  letI : Zero R := ⟨A.zero⟩
  letI : Add R := ⟨A.add⟩
  letI : Neg R := ⟨A.neg⟩
  { add := A.add
    add_assoc := fun a b c => (A.add_assoc a b c).symm
    zero := A.zero
    zero_add := A.zero_add
    add_zero := A.add_zero
    nsmul := nsmulRec
    neg := A.neg
    sub := A.sub
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := zsmulRec
    neg_add_cancel := A.neg_add_cancel
    add_comm := A.add_comm }

lemma mul_zero (x : R) : A.mul x A.zero = A.zero := by
  have h : A.add (A.mul x A.zero) (A.mul x A.zero) = A.add (A.mul x A.zero) A.zero := by
    rw [← A.left_distrib, A.add_zero, A.add_zero]
  exact A.add_left_cancel h

lemma zero_mul (x : R) : A.mul A.zero x = A.zero := by
  have h : A.add (A.mul A.zero x) (A.mul A.zero x) = A.add (A.mul A.zero x) A.zero := by
    rw [← A.right_distrib, A.add_zero, A.add_zero]
  exact A.add_left_cancel h

lemma neg_unique {x y : R} (h : A.add x y = A.zero) : y = A.neg x :=
  A.add_left_cancel (h.trans (A.add_neg_cancel x).symm)

lemma mul_neg (x y : R) : A.mul x (A.neg y) = A.neg (A.mul x y) :=
  A.neg_unique (by rw [← A.left_distrib, A.add_neg_cancel, A.mul_zero])

lemma neg_mul (x y : R) : A.mul (A.neg x) y = A.neg (A.mul x y) :=
  A.neg_unique (by rw [← A.right_distrib, A.add_neg_cancel, A.zero_mul])

lemma mul_sub (a x y : R) : A.mul a (A.sub x y) = A.sub (A.mul a x) (A.mul a y) := by
  rw [sub, sub, A.left_distrib, A.mul_neg]

lemma sub_mul (x y b : R) : A.mul (A.sub x y) b = A.sub (A.mul x b) (A.mul y b) := by
  rw [sub, sub, A.right_distrib, A.neg_mul]

lemma sub_eq_zero {x y : R} : A.sub x y = A.zero ↔ x = y := by
  let : AddCommGroup R := A.toAddCommGroup
  exact _root_.sub_eq_zero

/-- The opposite ring `A^{op}` with multiplication `x * y := y · x`. -/
def op : NARing R where
  add := A.add
  mul x y := A.mul y x
  zero := A.zero
  one := A.one
  zero_ne_one := A.zero_ne_one
  add_assoc := A.add_assoc
  add_zero := A.add_zero
  zero_add := A.zero_add
  exists_add_inv := A.exists_add_inv
  mul_one := A.one_mul
  one_mul := A.mul_one
  left_distrib a x y := A.right_distrib x y a
  right_distrib x y b := A.left_distrib b x y

/-! ### Ring properties (Def 30.1.3) -/

/-- A ring is commutative if `x · y = y · x` for all `x, y` (Def 30.1.3). -/
def IsComm : Prop := IsCommOp A.mul

/-- A ring is associative if `(x · y) · z = x · (y · z)` for all `x, y, z` (Def 30.1.3). -/
def IsAssoc : Prop := IsAssocOp A.mul

/-- A ring is alternative if `(x · x) · z = x · (x · z)` and `(x · z) · z = x · (z · z)`
for all `x, z` (Def 30.1.3). -/
def IsAlt : Prop := IsAltOp A.mul

/-- A ring is flexible if `(x · y) · x = x · (y · x)` for all `x, y` (Def 30.1.3). -/
def IsFlexible : Prop := IsFlexibleOp A.mul

/-- A ring is monoassociative if `(x · x) · x = x · (x · x)` for all `x` (Def 30.1.3). -/
def IsMonoAssoc : Prop := IsMonoAssocOp A.mul

/-- A ring is a division ring if for every `a ≠ 0` and `b`, `a · x = b` and `y · a = b` have
unique solutions (Def 30.1.3, Prop 30.1.6). -/
def IsDivision : Prop :=
  ∀ a : R, a ≠ A.zero → ∀ b : R, (∃! x : R, A.mul a x = b) ∧ (∃! y : R, A.mul y a = b)

/-- A ring is inversive if every `x ≠ 0` has `y` with `y · (x · a) = a = (a · x) · y`
for all `a` (Def 30.1.3). -/
def IsInversive : Prop :=
  ∀ x : R, x ≠ A.zero → ∃ y : R, ∀ a : R, A.mul y (A.mul x a) = a ∧ A.mul (A.mul a x) y = a

/-- A ring is invertible if every `a ≠ 0` has a two-sided multiplicative inverse (Def 30.1.3). -/
def IsInvertible : Prop :=
  ∀ a : R, a ≠ A.zero → ∃ b : R, A.mul a b = A.one ∧ A.mul b a = A.one

/-- A ring is uniquely invertible if every `a ≠ 0` has a unique two-sided multiplicative
inverse (Def 30.1.3). -/
def IsUniquelyInvertible : Prop :=
  ∀ a : R, a ≠ A.zero → ∃! b : R, A.mul a b = A.one ∧ A.mul b a = A.one

/-- The unique multiplicative inverse of a nonzero element in a uniquely invertible ring. -/
noncomputable def mulInv (hUI : A.IsUniquelyInvertible) {a : R} (ha : a ≠ A.zero) : R :=
  Classical.choose (hUI a ha).exists

lemma mul_mulInv (hUI : A.IsUniquelyInvertible) {a : R} (ha : a ≠ A.zero) :
    A.mul a (A.mulInv hUI ha) = A.one :=
  (Classical.choose_spec (hUI a ha).exists).1

lemma mulInv_mul (hUI : A.IsUniquelyInvertible) {a : R} (ha : a ≠ A.zero) :
    A.mul (A.mulInv hUI ha) a = A.one :=
  (Classical.choose_spec (hUI a ha).exists).2

lemma mulInv_unique (hUI : A.IsUniquelyInvertible) {a b : R} (ha : a ≠ A.zero)
    (h1 : A.mul a b = A.one) (h2 : A.mul b a = A.one) : b = A.mulInv hUI ha :=
  (hUI a ha).unique ⟨h1, h2⟩ ⟨A.mul_mulInv hUI ha, A.mulInv_mul hUI ha⟩

/-- A ring is reversive if it is uniquely invertible and `(x · y)⁻¹ = y⁻¹ · x⁻¹` whenever
`x · y ≠ 0` (Def 30.1.3). -/
def IsReversive : Prop :=
  ∃ hUI : A.IsUniquelyInvertible, ∀ x y : R, (hxy : A.mul x y ≠ A.zero) →
    A.mulInv hUI hxy =
      A.mul (A.mulInv hUI (a := y) (fun hy => hxy (by rw [hy, A.mul_zero])))
            (A.mulInv hUI (a := x) (fun hx => hxy (by rw [hx, A.zero_mul])))

/-- An element `z` is a zero divisor if `a · z = 0` or `z · a = 0` for some `a ≠ 0` (§30.1). -/
def IsZeroDivisor (z : R) : Prop :=
  ∃ a : R, a ≠ A.zero ∧ (A.mul a z = A.zero ∨ A.mul z a = A.zero)

/-- A ring has no zero divisors if `0` is its only zero divisor (§30.1). -/
def HasNoZeroDivisors : Prop :=
  ∀ z : R, A.IsZeroDivisor z → z = A.zero

lemma hasNoZeroDivisors_iff :
    A.HasNoZeroDivisors ↔ ∀ a b : R, A.mul a b = A.zero → a = A.zero ∨ b = A.zero := by
  constructor
  · intro h a b hab
    by_cases ha : a = A.zero
    · exact Or.inl ha
    · exact Or.inr (h b ⟨a, ha, Or.inl hab⟩)
  · intro h z ⟨a, ha, hmul⟩
    rcases hmul with hmul | hmul
    · exact (h a z hmul).resolve_left ha
    · exact (h z a hmul).resolve_right ha

/-- **Proposition 30.1.6 (1).** Every division ring has no zero divisors. -/
theorem IsDivision.hasNoZeroDivisors {A : NARing R} (hD : A.IsDivision) :
    A.HasNoZeroDivisors := by
  rw [A.hasNoZeroDivisors_iff]
  intro a b hab
  by_cases ha : a = A.zero
  · exact Or.inl ha
  · exact Or.inr ((hD a ha A.zero).1.unique hab (A.mul_zero a))

/-- **Proposition 30.1.6 (2).** Every inversive ring is a division ring and is reversive. -/
theorem IsInversive.isDivision_and_isReversive {A : NARing R} (hInv : A.IsInversive) :
    A.IsDivision ∧ A.IsReversive := by
  have hNZD : A.HasNoZeroDivisors := by
    rw [A.hasNoZeroDivisors_iff]
    intro a b hab
    by_cases ha : a = A.zero
    · exact Or.inl ha
    · obtain ⟨a', ha'⟩ := hInv a ha
      have h1 := (ha' b).1
      rw [hab, A.mul_zero] at h1
      exact Or.inr h1.symm
  have hmul_ne : ∀ x y : {u : R // u ≠ A.zero}, A.mul x.1 y.1 ≠ A.zero := by
    intro x y h
    rcases (A.hasNoZeroDivisors_iff.mp hNZD) x.1 y.1 h with hx | hy
    · exact x.2 hx
    · exact y.2 hy
  let opNZ : {u : R // u ≠ A.zero} → {u : R // u ≠ A.zero} → {u : R // u ≠ A.zero} :=
    fun x y => ⟨A.mul x.1 y.1, hmul_ne x y⟩
  let eNZ : {u : R // u ≠ A.zero} := ⟨A.one, A.zero_ne_one.symm⟩
  have hU : IsUnitalOp opNZ eNZ := fun x =>
    ⟨Subtype.ext (A.mul_one x.1), Subtype.ext (A.one_mul x.1)⟩
  have hInvNZ : IsInversiveOp opNZ := by
    intro x
    obtain ⟨y, hy⟩ := hInv x.1 x.2
    have hy0 : y ≠ A.zero := by
      intro hy0
      have h1 := (hy A.one).1
      rw [hy0, A.zero_mul] at h1
      exact A.zero_ne_one h1
    exact ⟨⟨y, hy0⟩, fun a => ⟨Subtype.ext (hy a.1).1, Subtype.ext (hy a.1).2⟩⟩
  have hL : IsLoopOp opNZ eNZ := isLoopOp_of_isInversiveOp hU hInvNZ
  have hDiv : A.IsDivision := by
    intro a ha b
    by_cases hb : b = A.zero
    · subst hb
      refine ⟨⟨A.zero, A.mul_zero a, ?_⟩, ⟨A.zero, A.zero_mul a, ?_⟩⟩
      · intro x hx
        exact ((A.hasNoZeroDivisors_iff.mp hNZD) a x hx).resolve_left ha
      · intro y hy
        exact ((A.hasNoZeroDivisors_iff.mp hNZD) y a hy).resolve_right ha
    · obtain ⟨⟨x, hx, hx_u⟩, ⟨y, hy, hy_u⟩⟩ := hL.2 ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨⟨x.1, congrArg Subtype.val hx, ?_⟩, ⟨y.1, congrArg Subtype.val hy, ?_⟩⟩
      · intro x' hx'
        have hx'0 : x' ≠ A.zero := fun h0 => hb (by rw [← hx', h0, A.mul_zero])
        exact congrArg Subtype.val (hx_u ⟨x', hx'0⟩ (Subtype.ext hx'))
      · intro y' hy'
        have hy'0 : y' ≠ A.zero := fun h0 => hb (by rw [← hy', h0, A.zero_mul])
        exact congrArg Subtype.val (hy_u ⟨y', hy'0⟩ (Subtype.ext hy'))
  have hRevNZ : IsReversiveOp opNZ eNZ := IsInversiveOp.isReversiveOp hL hInvNZ
  obtain ⟨hUINZ, hRevEq⟩ := hRevNZ
  have hUI : A.IsUniquelyInvertible := by
    intro a ha
    obtain ⟨b, ⟨hb1, hb2⟩, hb_u⟩ := hUINZ ⟨a, ha⟩
    refine ⟨b.1, ⟨congrArg Subtype.val hb2, congrArg Subtype.val hb1⟩, ?_⟩
    intro c ⟨hc1, hc2⟩
    have hc0 : c ≠ A.zero := fun h0 => A.zero_ne_one (by rw [← hc1, h0, A.mul_zero])
    exact congrArg Subtype.val (hb_u ⟨c, hc0⟩ ⟨Subtype.ext hc2, Subtype.ext hc1⟩)
  refine ⟨hDiv, hUI, ?_⟩
  intro x y hxy
  have hx : x ≠ A.zero := fun h => hxy (by rw [h, A.zero_mul])
  have hy : y ≠ A.zero := fun h => hxy (by rw [h, A.mul_zero])
  have hEq : ∀ (u : R) (hu : u ≠ A.zero),
      A.mulInv hUI hu = (twoSidedInv hUINZ ⟨u, hu⟩).1 := fun u hu => by
    symm
    exact A.mulInv_unique hUI hu
      (congrArg Subtype.val (mul_twoSidedInv hUINZ ⟨u, hu⟩))
      (congrArg Subtype.val (twoSidedInv_mul hUINZ ⟨u, hu⟩))
  rw [hEq (A.mul x y) hxy, hEq y hy, hEq x hx]
  exact congrArg Subtype.val (hRevEq ⟨x, hx⟩ ⟨y, hy⟩)

/-- A ring is `ℕ`-associative if its multiplicative magma is `ℕ`-associative (Def 30.1.7). -/
def IsNatAssoc : Prop := IsNatAssocOp A.mul

/-- A ring is `ℤ`-associative if its multiplicative magma is `ℤ`-associative (Def 30.1.7). -/
def IsIntAssoc : Prop := IsIntAssocOp A.mul

/-! ## §30.2 Some identities in alternative rings -/

/-- The commutator `[x, y] := x · y - y · x` (Def 30.2.1). -/
noncomputable def comm (x y : R) : R :=
  A.sub (A.mul x y) (A.mul y x)

/-- **Proposition 30.2.2 (1).** `[x, y] = 0 ↔ x · y = y · x`. -/
lemma comm_eq_zero_iff (x y : R) : A.comm x y = A.zero ↔ A.mul x y = A.mul y x :=
  A.sub_eq_zero

/-- **Proposition 30.2.2 (2).** `[x, y] + [y, x] = 0`. -/
lemma comm_add_comm (x y : R) : A.add (A.comm x y) (A.comm y x) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  change (A.mul x y - A.mul y x) + (A.mul y x - A.mul x y) = 0
  abel

/-- **Proposition 30.2.2 (3a).** `[x + y, z] = [x, z] + [y, z]`. -/
lemma comm_add_left (x y z : R) : A.comm (A.add x y) z = A.add (A.comm x z) (A.comm y z) := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [comm, comm, comm, A.right_distrib, A.left_distrib]
  change (A.mul x z + A.mul y z) - (A.mul z x + A.mul z y) =
    (A.mul x z - A.mul z x) + (A.mul y z - A.mul z y)
  abel

/-- **Proposition 30.2.2 (3b).** `[x, y + z] = [x, y] + [x, z]`. -/
lemma comm_add_right (x y z : R) : A.comm x (A.add y z) = A.add (A.comm x y) (A.comm x z) := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [comm, comm, comm, A.left_distrib, A.right_distrib]
  change (A.mul x y + A.mul x z) - (A.mul y x + A.mul z x) =
    (A.mul x y - A.mul y x) + (A.mul x z - A.mul z x)
  abel

/-- The associator `[x, y, z] := (x · y) · z - x · (y · z)` (Def 30.2.3). -/
noncomputable def assoc (x y z : R) : R :=
  A.sub (A.mul (A.mul x y) z) (A.mul x (A.mul y z))

lemma assoc_eq_zero_iff (x y z : R) :
    A.assoc x y z = A.zero ↔ A.mul (A.mul x y) z = A.mul x (A.mul y z) :=
  A.sub_eq_zero

/-- **Lemma 30.2.4 (1).** `[x + y, a, b] = [x, a, b] + [y, a, b]`. -/
lemma assoc_add_left (x y a b : R) :
    A.assoc (A.add x y) a b = A.add (A.assoc x a b) (A.assoc y a b) := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [assoc, assoc, assoc, A.right_distrib, A.right_distrib, A.right_distrib]
  change (A.mul (A.mul x a) b + A.mul (A.mul y a) b) -
    (A.mul x (A.mul a b) + A.mul y (A.mul a b)) =
    (A.mul (A.mul x a) b - A.mul x (A.mul a b)) + (A.mul (A.mul y a) b - A.mul y (A.mul a b))
  abel

/-- **Lemma 30.2.4 (2).** `[a, x + y, b] = [a, x, b] + [a, y, b]`. -/
lemma assoc_add_mid (a x y b : R) :
    A.assoc a (A.add x y) b = A.add (A.assoc a x b) (A.assoc a y b) := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [assoc, assoc, assoc, A.left_distrib, A.right_distrib, A.right_distrib, A.left_distrib]
  change (A.mul (A.mul a x) b + A.mul (A.mul a y) b) -
    (A.mul a (A.mul x b) + A.mul a (A.mul y b)) =
    (A.mul (A.mul a x) b - A.mul a (A.mul x b)) + (A.mul (A.mul a y) b - A.mul a (A.mul y b))
  abel

/-- **Lemma 30.2.4 (3).** `[a, b, x + y] = [a, b, x] + [a, b, y]`. -/
lemma assoc_add_right (a b x y : R) :
    A.assoc a b (A.add x y) = A.add (A.assoc a b x) (A.assoc a b y) := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [assoc, assoc, assoc, A.left_distrib, A.left_distrib, A.left_distrib]
  change (A.mul (A.mul a b) x + A.mul (A.mul a b) y) -
    (A.mul a (A.mul b x) + A.mul a (A.mul b y)) =
    (A.mul (A.mul a b) x - A.mul a (A.mul b x)) + (A.mul (A.mul a b) y - A.mul a (A.mul b y))
  abel

/-- **Lemma 30.2.5 (Teichmüller identity).**
`a · [b, c, d] - [a · b, c, d] + [a, b · c, d] - [a, b, c · d] + [a, b, c] · d = 0`. -/
lemma teichmuller (a b c d : R) :
    A.add (A.sub (A.add (A.sub (A.mul a (A.assoc b c d)) (A.assoc (A.mul a b) c d))
      (A.assoc a (A.mul b c) d)) (A.assoc a b (A.mul c d))) (A.mul (A.assoc a b c) d) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [assoc, assoc, assoc, assoc, assoc, A.mul_sub, A.sub_mul]
  change ((((A.mul a (A.mul (A.mul b c) d) - A.mul a (A.mul b (A.mul c d))) -
      (A.mul (A.mul (A.mul a b) c) d - A.mul (A.mul a b) (A.mul c d))) +
      (A.mul (A.mul a (A.mul b c)) d - A.mul a (A.mul (A.mul b c) d))) -
      (A.mul (A.mul a b) (A.mul c d) - A.mul a (A.mul b (A.mul c d)))) +
      (A.mul (A.mul (A.mul a b) c) d - A.mul (A.mul a (A.mul b c)) d) = 0
  abel

/-- **Proposition 30.2.6 (1).** In a flexible ring, `[x, y, x] = 0`. -/
lemma IsFlexible.assoc_self {A : NARing R} (hF : A.IsFlexible) (x y : R) :
    A.assoc x y x = A.zero :=
  (A.assoc_eq_zero_iff x y x).mpr (hF x y)

/-- **Proposition 30.2.6 (2).** In a flexible ring, `[x, y, z] + [z, y, x] = 0`. -/
lemma IsFlexible.assoc_add_swap {A : NARing R} (hF : A.IsFlexible) (x y z : R) :
    A.add (A.assoc x y z) (A.assoc z y x) = A.zero := by
  have h := hF.assoc_self (A.add x z) y
  rw [A.assoc_add_left, A.assoc_add_right, A.assoc_add_right,
      hF.assoc_self x y, hF.assoc_self z y, A.zero_add, A.add_zero] at h
  exact h

/-- **Proposition 30.2.7 (1a).** In an alternative ring, `[x, y, z] = -[y, x, z]`. -/
lemma IsAlt.assoc_swap_left {A : NARing R} (hA : A.IsAlt) (x y z : R) :
    A.assoc x y z = A.neg (A.assoc y x z) := by
  have h : A.assoc (A.add x y) (A.add x y) z = A.zero :=
    (A.assoc_eq_zero_iff _ _ _).mpr (hA.1 (A.add x y) z)
  rw [A.assoc_add_left, A.assoc_add_mid, A.assoc_add_mid,
      (A.assoc_eq_zero_iff x x z).mpr (hA.1 x z),
      (A.assoc_eq_zero_iff y y z).mpr (hA.1 y z), A.zero_add, A.add_zero] at h
  exact A.neg_unique (by rw [A.add_comm]; exact h)

/-- **Proposition 30.2.7 (1b).** In an alternative ring, `[x, y, z] = -[x, z, y]`. -/
lemma IsAlt.assoc_swap_right {A : NARing R} (hA : A.IsAlt) (x y z : R) :
    A.assoc x y z = A.neg (A.assoc x z y) := by
  have h : A.assoc x (A.add y z) (A.add y z) = A.zero :=
    (A.assoc_eq_zero_iff _ _ _).mpr (hA.2 x (A.add y z)).symm
  rw [A.assoc_add_mid, A.assoc_add_right, A.assoc_add_right,
      (A.assoc_eq_zero_iff x y y).mpr (hA.2 x y).symm,
      (A.assoc_eq_zero_iff x z z).mpr (hA.2 x z).symm, A.zero_add, A.add_zero] at h
  exact A.neg_unique (by rw [A.add_comm]; exact h)

/-- **Proposition 30.2.7 (2).** In an alternative ring, `[x, y, x] = 0`. -/
lemma IsAlt.assoc_self {A : NARing R} (hA : A.IsAlt) (x y : R) :
    A.assoc x y x = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [hA.assoc_swap_left x y x, (A.assoc_eq_zero_iff y x x).mpr (hA.2 y x).symm]
  exact neg_zero

lemma IsAlt.isFlexible {A : NARing R} (hA : A.IsAlt) : A.IsFlexible :=
  fun x y => (A.assoc_eq_zero_iff x y x).mp (hA.assoc_self x y)

/-- **Proposition 30.2.7 (3).** In an alternative ring, `[x, x · y, y] = 0`. -/
lemma IsAlt.assoc_mul_self {A : NARing R} (hA : A.IsAlt) (x y : R) :
    A.assoc x (A.mul x y) y = A.zero := by
  rw [A.assoc_eq_zero_iff, ← hA.1 x y, ← hA.2 (A.mul x x) y, ← hA.2 x y, ← hA.1 x (A.mul y y)]

/-- **Proposition 30.2.7 (4).** In an alternative ring, `[x, x · y, z] + [x, x · z, y] = 0`. -/
lemma IsAlt.assoc_mul_left_add {A : NARing R} (hA : A.IsAlt) (x y z : R) :
    A.add (A.assoc x (A.mul x y) z) (A.assoc x (A.mul x z) y) = A.zero := by
  have h := hA.assoc_mul_self x (A.add y z)
  rw [A.left_distrib, A.assoc_add_mid, A.assoc_add_right, A.assoc_add_right,
      hA.assoc_mul_self x y, hA.assoc_mul_self x z, A.zero_add, A.add_zero] at h
  exact h

/-- **Proposition 30.2.7 (5).** In an alternative ring, `[x, y · z, z] + [y, x · z, z] = 0`. -/
lemma IsAlt.assoc_mul_right_add {A : NARing R} (hA : A.IsAlt) (x y z : R) :
    A.add (A.assoc x (A.mul y z) z) (A.assoc y (A.mul x z) z) = A.zero := by
  have h := hA.assoc_mul_self (A.add x y) z
  rw [A.right_distrib, A.assoc_add_left, A.assoc_add_mid, A.assoc_add_mid,
      hA.assoc_mul_self x z, hA.assoc_mul_self y z, A.zero_add, A.add_zero] at h
  exact h

/-- **Proposition 30.2.7 (6).** Every alternative ring satisfies the left-Bol identity
`x · (y · (x · z)) = (x · (y · x)) · z`. -/
lemma IsAlt.isLeftBol {A : NARing R} (hA : A.IsAlt) : IsLeftBolOp A.mul := by
  intro x y z
  let : AddCommGroup R := A.toAddCommGroup
  have h := hA.assoc_mul_left_add x y z
  rw [hA.assoc_swap_left x (A.mul x y) z, hA.assoc_swap_right x (A.mul x z) y] at h
  change -A.assoc (A.mul x y) x z + -A.assoc x y (A.mul x z) = 0 at h
  rw [assoc, assoc] at h
  change -(A.mul (A.mul (A.mul x y) x) z - A.mul (A.mul x y) (A.mul x z)) +
    -(A.mul (A.mul x y) (A.mul x z) - A.mul x (A.mul y (A.mul x z))) = 0 at h
  have h2 : A.mul x (A.mul y (A.mul x z)) = A.mul (A.mul (A.mul x y) x) z := by
    apply _root_.sub_eq_zero.mp
    have h3 : A.mul x (A.mul y (A.mul x z)) - A.mul (A.mul (A.mul x y) x) z =
        -(A.mul (A.mul (A.mul x y) x) z - A.mul (A.mul x y) (A.mul x z)) +
        -(A.mul (A.mul x y) (A.mul x z) - A.mul x (A.mul y (A.mul x z))) := by abel
    rw [h3, h]
  rw [h2, hA.isFlexible x y]

/-- **Proposition 30.2.7 (7).** Every alternative ring satisfies the right-Bol identity
`((x · y) · z) · y = x · ((y · z) · y)`. -/
lemma IsAlt.isRightBol {A : NARing R} (hA : A.IsAlt) : IsRightBolOp A.mul := by
  intro x y z
  have hAop : A.op.IsAlt := ⟨fun a b => hA.2 b a, fun a b => hA.1 b a⟩
  exact hAop.isLeftBol y z x

/-- **Proposition 30.2.7 (8).** Every alternative ring satisfies the Moufang identity
`(x · y) · (z · x) = (x · (y · z)) · x`. -/
lemma IsAlt.isMoufang {A : NARing R} (hA : A.IsAlt) : IsMoufangOp A.mul := by
  intro x y z
  let : AddCommGroup R := A.toAddCommGroup
  apply _root_.sub_eq_zero.mp
  have h1 : A.mul (A.mul x y) (A.mul z x) - A.mul (A.mul x (A.mul y z)) x =
      -A.assoc (A.mul x y) z x + A.mul (A.assoc x y z) x := by
    rw [assoc, assoc, A.sub_mul]
    change _ = -(A.mul (A.mul (A.mul x y) z) x - A.mul (A.mul x y) (A.mul z x)) +
      (A.mul (A.mul (A.mul x y) z) x - A.mul (A.mul x (A.mul y z)) x)
    abel
  rw [h1, hA.assoc_swap_left (A.mul x y) z x, hA.assoc_swap_left x y z]
  have h2 : A.assoc y x z = A.neg (A.assoc y z x) := hA.assoc_swap_right y x z
  have h3 : A.assoc y z x = A.neg (A.assoc z y x) := hA.assoc_swap_left y z x
  have h4 : A.assoc z y x = A.neg (A.assoc z x y) := hA.assoc_swap_right z y x
  rw [h2, h3, h4]
  change -(-(A.assoc z (A.mul x y) x)) + A.mul (-(-(-(-(A.assoc z x y))))) x = 0
  rw [neg_neg, neg_neg, neg_neg, assoc, assoc, A.sub_mul]
  change (A.mul (A.mul z (A.mul x y)) x - A.mul z (A.mul (A.mul x y) x)) +
    (A.mul (A.mul (A.mul z x) y) x - A.mul (A.mul z (A.mul x y)) x) = 0
  have hrb := hA.isRightBol z x y
  rw [hrb]
  abel

/-! ### Bol rings (Def 30.2.8–Prop 30.2.11) -/

/-- A ring is left-Bol if `a · (b · (a · x)) = (a · (b · a)) · x` (Def 30.2.8). -/
def IsLeftBol : Prop := IsLeftBolOp A.mul

/-- A ring is right-Bol if `((x · a) · b) · a = x · ((a · b) · a)` (Def 30.2.8). -/
def IsRightBol : Prop := IsRightBolOp A.mul

/-- A ring is Bol if it is both left-Bol and right-Bol (Def 30.2.8). -/
def IsBol : Prop := IsBolOp A.mul

/-- **Proposition 30.2.10.** A ring is alternative if and only if it is Bol. -/
theorem isAlt_iff_isBol : A.IsAlt ↔ A.IsBol := by
  constructor
  · intro hA
    exact ⟨hA.isLeftBol, hA.isRightBol⟩
  · intro hB
    have hU : IsUnitalOp A.mul A.one := fun x => ⟨A.mul_one x, A.one_mul x⟩
    exact hB.isAltOp hU

/-- **Proposition 30.2.11 (1).** In a left-Bol ring, `[a, a, b] = 0`. -/
lemma IsLeftBol.assoc_self_left {A : NARing R} (hLB : A.IsLeftBol) (a b : R) :
    A.assoc a a b = A.zero := by
  have hU : IsUnitalOp A.mul A.one := fun x => ⟨A.mul_one x, A.one_mul x⟩
  exact (A.assoc_eq_zero_iff a a b).mpr (hLB.isLeftAltOp hU a b)

/-- **Proposition 30.2.11 (2).** In a left-Bol ring, `[a, b, c] + [b, a, c] = 0`. -/
lemma IsLeftBol.assoc_add_swap_left {A : NARing R} (hLB : A.IsLeftBol) (a b c : R) :
    A.add (A.assoc a b c) (A.assoc b a c) = A.zero := by
  have h := hLB.assoc_self_left (A.add a b) c
  rw [A.assoc_add_left, A.assoc_add_mid, A.assoc_add_mid,
      hLB.assoc_self_left a c, hLB.assoc_self_left b c, A.zero_add, A.add_zero] at h
  exact h

/-- **Proposition 30.2.11 (3).** In a left-Bol ring, `a · [b, a, d] + [a, b · a, d] = 0`. -/
lemma IsLeftBol.mul_assoc_add {A : NARing R} (hLB : A.IsLeftBol) (a b d : R) :
    A.add (A.mul a (A.assoc b a d)) (A.assoc a (A.mul b a) d) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  rw [assoc, assoc, A.mul_sub]
  change (A.mul a (A.mul (A.mul b a) d) - A.mul a (A.mul b (A.mul a d))) +
    (A.mul (A.mul a (A.mul b a)) d - A.mul a (A.mul (A.mul b a) d)) = 0
  rw [hLB a b d]
  abel

/-- **Proposition 30.2.11 (4).** In a left-Bol ring,
`a · [b, c, d] + c · [b, a, d] + [a, b · c, d] + [c, b · a, d] = 0`. -/
lemma IsLeftBol.mul_assoc_add_symm {A : NARing R} (hLB : A.IsLeftBol) (a b c d : R) :
    A.add (A.add (A.add (A.mul a (A.assoc b c d)) (A.mul c (A.assoc b a d)))
      (A.assoc a (A.mul b c) d)) (A.assoc c (A.mul b a) d) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  have h := hLB.mul_assoc_add (A.add a c) b d
  rw [A.assoc_add_mid, A.left_distrib, A.right_distrib, A.right_distrib, A.left_distrib,
      A.assoc_add_left, A.assoc_add_mid, A.assoc_add_mid] at h
  have ha := hLB.mul_assoc_add a b d
  have hc := hLB.mul_assoc_add c b d
  change A.mul a (A.assoc b a d) + A.assoc a (A.mul b a) d = 0 at ha
  change A.mul c (A.assoc b c d) + A.assoc c (A.mul b c) d = 0 at hc
  change ((A.mul a (A.assoc b a d) + A.mul c (A.assoc b a d)) +
      (A.mul a (A.assoc b c d) + A.mul c (A.assoc b c d))) +
      ((A.assoc a (A.mul b a) d + A.assoc a (A.mul b c) d) +
      (A.assoc c (A.mul b a) d + A.assoc c (A.mul b c) d)) = 0 at h
  change ((A.mul a (A.assoc b c d) + A.mul c (A.assoc b a d)) +
      A.assoc a (A.mul b c) d) + A.assoc c (A.mul b a) d = 0
  have hgoal :
      (((A.mul a (A.assoc b c d) + A.mul c (A.assoc b a d)) +
        A.assoc a (A.mul b c) d) + A.assoc c (A.mul b a) d) =
      (((A.mul a (A.assoc b a d) + A.mul c (A.assoc b a d)) +
        (A.mul a (A.assoc b c d) + A.mul c (A.assoc b c d))) +
        ((A.assoc a (A.mul b a) d + A.assoc a (A.mul b c) d) +
        (A.assoc c (A.mul b a) d + A.assoc c (A.mul b c) d))) -
      (A.mul a (A.assoc b a d) + A.assoc a (A.mul b a) d) -
      (A.mul c (A.assoc b c d) + A.assoc c (A.mul b c) d) := by abel
  rw [hgoal, h, ha, hc]
  abel

/-- **Proposition 30.2.11 (5).** In a left-Bol ring,
`[a, b, c · d] - [a, b, c] · d - c · [a, b, d] + [[a, b], c, d] = 0`. -/
lemma IsLeftBol.assoc_mul_right {A : NARing R} (hLB : A.IsLeftBol) (a b c d : R) :
    A.add (A.sub (A.sub (A.assoc a b (A.mul c d)) (A.mul (A.assoc a b c) d))
      (A.mul c (A.assoc a b d))) (A.assoc (A.comm a b) c d) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  have h4 := hLB.mul_assoc_add_symm a b c d
  have hT := A.teichmuller a b c d
  have hba : A.assoc b a d = -(A.assoc a b d) :=
    eq_neg_of_add_eq_zero_right (hLB.assoc_add_swap_left a b d)
  have hca : A.assoc c (A.mul b a) d = -(A.assoc (A.mul b a) c d) :=
    eq_neg_of_add_eq_zero_left (hLB.assoc_add_swap_left c (A.mul b a) d)
  have hcomm : A.assoc (A.comm a b) c d =
      A.assoc (A.mul a b) c d - A.assoc (A.mul b a) c d := by
    have hadd := A.assoc_add_left (A.comm a b) (A.mul b a) c d
    have hsub : A.add (A.comm a b) (A.mul b a) = A.mul a b := by
      change (A.mul a b - A.mul b a) + A.mul b a = A.mul a b
      abel
    rw [hsub] at hadd
    exact eq_sub_of_add_eq hadd.symm
  change ((A.mul a (A.assoc b c d) + A.mul c (A.assoc b a d)) +
      A.assoc a (A.mul b c) d) + A.assoc c (A.mul b a) d = 0 at h4
  change (((A.mul a (A.assoc b c d) - A.assoc (A.mul a b) c d) +
      A.assoc a (A.mul b c) d) - A.assoc a b (A.mul c d)) +
      A.mul (A.assoc a b c) d = 0 at hT
  change ((A.assoc a b (A.mul c d) - A.mul (A.assoc a b c) d) -
      A.mul c (A.assoc a b d)) + A.assoc (A.comm a b) c d = 0
  have hmul_neg : A.mul c (-A.assoc a b d) = -A.mul c (A.assoc a b d) :=
    A.mul_neg c (A.assoc a b d)
  rw [hba, hmul_neg, hca] at h4
  rw [hcomm]
  have hgoal :
      ((A.assoc a b (A.mul c d) - A.mul (A.assoc a b c) d) -
        A.mul c (A.assoc a b d)) + (A.assoc (A.mul a b) c d - A.assoc (A.mul b a) c d) =
      (((A.mul a (A.assoc b c d) + -(A.mul c (A.assoc a b d))) +
        A.assoc a (A.mul b c) d) + -(A.assoc (A.mul b a) c d)) -
      ((((A.mul a (A.assoc b c d) - A.assoc (A.mul a b) c d) +
        A.assoc a (A.mul b c) d) - A.assoc a b (A.mul c d)) +
        A.mul (A.assoc a b c) d) := by abel
  rw [hgoal, h4, hT]
  abel

end NARing

end Liner
