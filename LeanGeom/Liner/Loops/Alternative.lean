import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import LeanGeom.Liner.Playfair.Steiner

/-!
# Alternative, Flexible, Power-Associative, and Cancellative Magmas (Chapter 29, §29.1–29.2)

Formalization of Chapter 29, Sections 29.1 and 29.2:
- Def 29.1.1: left-alternative, right-alternative, alternative, flexible magmas;
  left and right shifts `leftShift`, `rightShift`.
- Prop 29.1.2: shift characterizations of commutativity, alternativity, flexibility, associativity.
- Prop 29.1.3: `x · (y · z) = y · (x · z)` characterizes commutative associative unital magmas.
- Prop 29.1.4: finite left- or right-alternative loop with an element of order 2 has even order.
- Def 29.1.5, Ex 29.1.6: mono-associative, `ℕ`-associative, `ℤ`-associative magmas and implications.
- Ex 29.1.7, Prop 29.1.8: `d`-divisible and locally cyclic loops.
- Def 29.2.1, Ex 29.2.2: cancellative and semi-cancellative magmas; finite quasigroups.
- Prop 29.2.3, Cor 29.2.4: `ℕ`-associativity ↔ `ℤ`-associativity for finite semi-cancellative
  magmas and finite quasigroups.
-/

namespace Liner

section Alternative

variable {M : Type u}

/-- Left shift `L_a : x ↦ a · x` (Def 29.1.1). -/
def leftShift (op : M → M → M) (a : M) : M → M := fun x => op a x

/-- Right shift `R_a : x ↦ x · a` (Def 29.1.1). -/
def rightShift (op : M → M → M) (a : M) : M → M := fun x => op x a

/-- A magma `(M, op)` is left-alternative if `(x · x) · y = x · (x · y)` (Def 29.1.1). -/
def IsLeftAltOp (op : M → M → M) : Prop :=
  ∀ x y : M, op (op x x) y = op x (op x y)

/-- A magma `(M, op)` is right-alternative if `x · (y · y) = (x · y) · y` (Def 29.1.1). -/
def IsRightAltOp (op : M → M → M) : Prop :=
  ∀ x y : M, op x (op y y) = op (op x y) y

/-- A magma `(M, op)` is alternative if it is left- and right-alternative (Def 29.1.1). -/
def IsAltOp (op : M → M → M) : Prop :=
  IsLeftAltOp op ∧ IsRightAltOp op

/-- A magma `(M, op)` is flexible if `(x · y) · x = x · (y · x)` (Def 29.1.1). -/
def IsFlexibleOp (op : M → M → M) : Prop :=
  ∀ x y : M, op (op x y) x = op x (op y x)

/-- Proposition 29.1.2 (1): commutativity via shifts. -/
theorem isCommOp_iff_leftShift_eq_rightShift (op : M → M → M) :
    IsCommOp op ↔ ∀ x : M, leftShift op x = rightShift op x := by
  constructor
  · intro h x; funext y; exact h x y
  · intro h x y; exact congrFun (h x) y

/-- Proposition 29.1.2 (2): left-alternativity via shifts. -/
theorem isLeftAltOp_iff_leftShift_comp (op : M → M → M) :
    IsLeftAltOp op ↔ ∀ x : M, leftShift op x ∘ leftShift op x = leftShift op (op x x) := by
  constructor
  · intro h x; funext y; exact (h x y).symm
  · intro h x y; exact (congrFun (h x) y).symm

/-- Proposition 29.1.2 (3): right-alternativity via shifts. -/
theorem isRightAltOp_iff_rightShift_comp (op : M → M → M) :
    IsRightAltOp op ↔ ∀ x : M, rightShift op x ∘ rightShift op x = rightShift op (op x x) := by
  constructor
  · intro h x; funext y; exact (h y x).symm
  · intro h x y; exact (congrFun (h y) x).symm

/-- Proposition 29.1.2 (4): alternativity via shifts. -/
theorem isAltOp_iff_shift_comp (op : M → M → M) :
    IsAltOp op ↔
      ∀ x : M, leftShift op x ∘ leftShift op x = leftShift op (op x x) ∧
        rightShift op x ∘ rightShift op x = rightShift op (op x x) := by
  rw [IsAltOp, isLeftAltOp_iff_leftShift_comp, isRightAltOp_iff_rightShift_comp, forall_and]

/-- Proposition 29.1.2 (5): flexibility via shifts. -/
theorem isFlexibleOp_iff_shift_comm (op : M → M → M) :
    IsFlexibleOp op ↔ ∀ x : M, rightShift op x ∘ leftShift op x =
    leftShift op x ∘ rightShift op x :=
  ⟨fun h x => funext (fun y => h x y), fun h x y => congrFun (h x) y⟩

/-- Proposition 29.1.2 (6): associativity via shifts. -/
theorem isAssocOp_iff_shift_comp (op : M → M → M) :
    IsAssocOp op ↔
      ∀ x y : M, leftShift op x ∘ leftShift op y = leftShift op (op x y) ∧
        rightShift op x ∘ rightShift op y = rightShift op (op y x) := by
  constructor
  · intro h x y
    exact ⟨funext (fun z => (h x y z).symm), funext (fun z => h z y x)⟩
  · intro h x y z
    exact (congrFun (h x y).1 z).symm

/-- Proposition 29.1.3 (only if): commutative and associative implies `x·(y·z) = y·(x·z)`. -/
theorem left_comm_of_isCommOp_isAssocOp {op : M → M → M}
    (hC : IsCommOp op) (hA : IsAssocOp op) (x y z : M) :
    op x (op y z) = op y (op x z) := by
  rw [← hA x y z, hC x y, hA y x z]

/-- Proposition 29.1.3 (iff for unital magmas). -/
theorem isCommOp_and_isAssocOp_iff_left_comm {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    (IsCommOp op ∧ IsAssocOp op) ↔ ∀ x y z : M, op x (op y z) = op y (op x z) := by
  constructor
  · rintro ⟨hC, hA⟩; exact left_comm_of_isCommOp_isAssocOp hC hA
  · intro h
    have hC : IsCommOp op := fun x y => by
      calc op x y = op x (op y e) := by rw [(hU y).1]
        _ = op y (op x e) := h x y e
        _ = op y x := by rw [(hU x).1]
    refine ⟨hC, fun x y z => ?_⟩
    calc op (op x y) z = op (op y x) z := by rw [hC x y]
      _ = op z (op y x) := hC (op y x) z
      _ = op y (op z x) := (h y z x).symm
      _ = op y (op x z) := by rw [hC z x]
      _ = op x (op y z) := (h x y z).symm

/-- An element `a` of a unital magma `(M, op, e)` has order 2 if `a ≠ e` and `a · a = e`. -/
def HasOrderTwo (op : M → M → M) (e a : M) : Prop :=
  a ≠ e ∧ op a a = e

/-- Helper: a `Finset` closed under a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fixedPointFree_invol {f : M → M}
    (hinv : ∀ x, f (f x) = x) (hfp : ∀ x, f x ≠ x) :
    ∀ s : Finset M, (∀ x ∈ s, f x ∈ s) → Even s.card := by
  classical
  intro s
  induction h : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← h]; exact ⟨0, rfl⟩
    · have hfx : f x ∈ s := hclosed x hx
      have hne : f x ≠ x := hfp x
      let s' := (s.erase x).erase (f x)
      have hfx_mem : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hfx⟩
      have hcard : s'.card + 2 = s.card := by
        have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hfx_mem
        have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
        omega
      have hclosed' : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        rw [Finset.mem_erase, Finset.mem_erase] at hy ⊢
        refine ⟨fun h1 => hy.2.1 (by rw [← hinv y, h1, hinv x]),
          fun h2 => hy.1 (by rw [← hinv y, h2]), hclosed y hy.2.2⟩
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl hclosed'
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- Proposition 29.1.4: a finite left- or right-alternative loop with an element of order 2
has even cardinality. -/
theorem even_card_of_hasOrderTwo_of_alt [Finite M] {op : M → M → M} {e a : M}
    (hL : IsLoopOp op e) (hAlt : IsLeftAltOp op ∨ IsRightAltOp op) (ha : HasOrderTwo op e a) :
    Even (Nat.card M) := by
  classical
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  rcases hAlt with hLA | hRA
  · have hinv : ∀ x, leftShift op a (leftShift op a x) = x := fun x => by
      change op a (op a x) = x
      rw [← hLA a x, ha.2, (hL.1 x).2]
    have hfp : ∀ x, leftShift op a x ≠ x := fun x h =>
      ha.1 ((hL.2 x x).2.unique h (hL.1 x).2)
    exact even_card_of_fixedPointFree_invol hinv hfp Finset.univ (fun _ _ => Finset.mem_univ _)
  · have hinv : ∀ x, rightShift op a (rightShift op a x) = x := fun x => by
      change op (op x a) a = x
      rw [← hRA x a, ha.2, (hL.1 x).1]
    have hfp : ∀ x, rightShift op a x ≠ x := fun x h =>
      ha.1 ((hL.2 x x).1.unique h (hL.1 x).1)
    exact even_card_of_fixedPointFree_invol hinv hfp Finset.univ (fun _ _ => Finset.mem_univ _)

/-- A magma `(M, op)` is mono-associative if `(x · x) · x = x · (x · x)` (Def 29.1.5). -/
def IsMonoAssocOp (op : M → M → M) : Prop :=
  ∀ x : M, op (op x x) x = op x (op x x)

/-- A magma `(M, op)` is `ℕ`-associative (power-associative) if every `x` extends to a sequence
`p : ℕ → M` with `p 1 = x` and `p n · p m = p (n + m)` for all `n, m > 0` (Def 29.1.5). -/
def IsNatAssocOp (op : M → M → M) : Prop :=
  ∀ x : M, ∃ p : ℕ → M, p 1 = x ∧ ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)

/-- A magma `(M, op)` is `ℤ`-associative if every `x` extends to a sequence `p : ℤ → M`
with `p 1 = x` and `p n · p m = p (n + m)` for all `n, m ∈ ℤ` (Def 29.1.5). -/
def IsIntAssocOp (op : M → M → M) : Prop :=
  ∀ x : M, ∃ p : ℤ → M, p 1 = x ∧ ∀ n m : ℤ, op (p n) (p m) = p (n + m)

/-! ### Exercise 29.1.6: implications between associativity-type properties -/

theorem IsAssocOp.isAltOp {op : M → M → M} (h : IsAssocOp op) : IsAltOp op :=
  ⟨fun x y => h x x y, fun x y => (h x y y).symm⟩

theorem IsAltOp.isLeftAltOp {op : M → M → M} (h : IsAltOp op) : IsLeftAltOp op := h.1

theorem IsAltOp.isRightAltOp {op : M → M → M} (h : IsAltOp op) : IsRightAltOp op := h.2

theorem IsLeftAltOp.isMonoAssocOp {op : M → M → M} (h : IsLeftAltOp op) : IsMonoAssocOp op :=
  fun x => h x x

theorem IsRightAltOp.isMonoAssocOp {op : M → M → M} (h : IsRightAltOp op) : IsMonoAssocOp op :=
  fun x => (h x x).symm

theorem IsFlexibleOp.isMonoAssocOp {op : M → M → M} (h : IsFlexibleOp op) : IsMonoAssocOp op :=
  fun x => h x x

theorem IsNatAssocOp.isMonoAssocOp {op : M → M → M} (h : IsNatAssocOp op) : IsMonoAssocOp op := by
  intro x
  rcases h x with ⟨p, hp1, hpm⟩
  have h2 : op x x = p 2 := by rw [← hp1]; exact hpm 1 1 Nat.one_pos Nat.one_pos
  rw [h2, ← hp1, hpm 2 1 (by omega) Nat.one_pos, hpm 1 2 Nat.one_pos (by omega)]

theorem IsIntAssocOp.isNatAssocOp {op : M → M → M} (h : IsIntAssocOp op) : IsNatAssocOp op := by
  intro x
  rcases h x with ⟨p, hp1, hpm⟩
  refine ⟨fun n => p (n : ℤ), hp1, fun n m _ _ => ?_⟩
  rw [hpm (n : ℤ) (m : ℤ), ← Int.natCast_add]

/-! ### Divisible and locally cyclic loops (§29.1, Ex 29.1.7, Prop 29.1.8) -/

/-- A subset `H` of a loop `(M, op, e)` is a subgroup if it is an associative subloop
containing `e`. -/
def IsSubgroupOp (op : M → M → M) (e : M) (H : Set M) : Prop :=
  IsSubloop op H ∧ e ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, op (op x y) z = op x (op y z)

/-- A subset `H` of a loop `(M, op, e)` is a cyclic subgroup if it is a subgroup of the form
`{p m | m ∈ ℤ}` for a `ℤ`-power sequence `p`. -/
def IsCyclicSubgroupOp (op : M → M → M) (e : M) (H : Set M) : Prop :=
  IsSubgroupOp op e H ∧
    ∃ p : ℤ → M, (∀ m n : ℤ, op (p m) (p n) = p (m + n)) ∧ H = Set.range p

/-- An `ℕ`-associative loop `(M, op)` is `d`-divisible (`d > 0`) if every `x` is a `d`-th power. -/
def IsDivisibleOp (op : M → M → M) (d : ℕ) : Prop :=
  0 < d ∧ ∀ x : M, ∃ p : ℕ → M,
    (∀ m n : ℕ, 0 < m → 0 < n → op (p m) (p n) = p (m + n)) ∧ p d = x

/-- A loop `(M, op, e)` is locally cyclic if every finite subset is contained in a cyclic
subgroup. -/
def IsLocallyCyclicOp (op : M → M → M) (e : M) : Prop :=
  ∀ F : Finset M, ∃ H : Set M, IsCyclicSubgroupOp op e H ∧ (F : Set M) ⊆ H

/-- Exercise 29.1.7: every locally cyclic loop is a commutative group. -/
theorem isCommOp_and_isAssocOp_of_isLocallyCyclicOp {op : M → M → M} {e : M}
    (hLC : IsLocallyCyclicOp op e) : IsCommOp op ∧ IsAssocOp op := by
  classical
  constructor
  · intro x y
    rcases hLC {x, y} with ⟨H, ⟨_, p, hpm, rfl⟩, hsub⟩
    have hx : x ∈ Set.range p := hsub (by simp)
    have hy : y ∈ Set.range p := hsub (by simp)
    rcases hx with ⟨m, rfl⟩; rcases hy with ⟨n, rfl⟩
    rw [hpm m n, hpm n m, Int.add_comm]
  · intro x y z
    rcases hLC {x, y, z} with ⟨H, ⟨⟨_, _, hassoc⟩, _⟩, hsub⟩
    exact hassoc x (hsub (by simp)) y (hsub (by simp)) z (hsub (by simp))

/-- In a `ℤ`-power sequence in a loop, `p 0 = e`. -/
lemma intPower_zero_eq_e {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {p : ℤ → M} (hpm : ∀ m n : ℤ, op (p m) (p n) = p (m + n)) : p 0 = e := by
  have h1 : op (p 0) (p 0) = p 0 := by simpa using hpm 0 0
  have h2 : op e (p 0) = p 0 := (hL.1 (p 0)).2
  exact (hL.2 (p 0) (p 0)).2.unique h1 h2

/-- Any two `ℕ`-power sequences with the same generator agree on all positive integers. -/
lemma natPower_unique {op : M → M → M} {p q : ℕ → M}
    (hp : ∀ m n : ℕ, 0 < m → 0 < n → op (p m) (p n) = p (m + n))
    (hq : ∀ m n : ℕ, 0 < m → 0 < n → op (q m) (q n) = q (m + n))
    (h1 : p 1 = q 1) : ∀ n : ℕ, 0 < n → p n = q n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · exact h1
    · rw [← hp (k + 1) 1 (by omega) Nat.one_pos, ← hq (k + 1) 1 (by omega) Nat.one_pos,
        ih (by omega), h1]

/-- The range of a `ℤ`-power sequence in a loop is a cyclic subgroup. -/
lemma isCyclicSubgroupOp_range {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {p : ℤ → M} (hpm : ∀ m n : ℤ, op (p m) (p n) = p (m + n)) :
    IsCyclicSubgroupOp op e (Set.range p) := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨0, intPower_zero_eq_e hL hpm⟩, ?_⟩, p, hpm, rfl⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; exact ⟨m + n, (hpm m n).symm⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨⟨p (n - m), ⟨n - m, rfl⟩, ?_⟩, ⟨p (n - m), ⟨n - m, rfl⟩, ?_⟩⟩
    · rw [hpm]; congr 1; omega
    · rw [hpm, Int.sub_add_cancel]
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ _ ⟨k, rfl⟩
    rw [hpm, hpm, hpm, hpm, Int.add_assoc]

/-- Proposition 29.1.8: any element `x` of a `d`-divisible `ℤ`-associative loop is contained
in a `d`-divisible locally cyclic subgroup `C`. -/
theorem exists_divisible_locallyCyclic_subgroup {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hZ : IsIntAssocOp op) {d : ℕ} (hD : IsDivisibleOp op d) (x : M) :
    ∃ C : Set M, x ∈ C ∧ IsSubgroupOp op e C ∧
      (∀ y ∈ C, ∃ p : ℕ → M, (∀ n, 0 < n → p n ∈ C) ∧
        (∀ m n : ℕ, 0 < m → 0 < n → op (p m) (p n) = p (m + n)) ∧ p d = y) ∧
      (∀ F : Finset M, (F : Set M) ⊆ C → ∃ H : Set M, H ⊆ C ∧ IsCyclicSubgroupOp op e H ∧
        (F : Set M) ⊆ H) := by
  -- For any `y`, pick a `ℤ`-power sequence `q` with `q d = y`.
  have hstep : ∀ y : M, ∃ z : M, ∃ p : ℤ → M,
      p 1 = z ∧ (∀ m n : ℤ, op (p m) (p n) = p (m + n)) ∧ p (d : ℤ) = y := by
    intro y
    rcases hD.2 y with ⟨q, hqm, hqd⟩
    rcases hZ (q 1) with ⟨p, hp1, hpm⟩
    have hagree : p (d : ℤ) = q d :=
      natPower_unique (p := fun n : ℕ => p (n : ℤ))
        (fun m n _ _ => by rw [hpm, ← Int.natCast_add]) hqm hp1 d hD.1
    exact ⟨q 1, p, hp1, hpm, hagree.trans hqd⟩
  -- Recursively choose `x_0 = x` and `x_{n+1}` with `x_{n+1}^d = x_n`.
  let next : M → M := fun y => Classical.choose (hstep y)
  let seq : ℕ → M := Nat.rec x (fun _ y => next y)
  let pow : ℕ → ℤ → M := fun n => Classical.choose (hZ (seq n))
  have hpow_one : ∀ n, pow n 1 = seq n := fun n => (Classical.choose_spec (hZ (seq n))).1
  have hpow_add : ∀ n a b, op (pow n a) (pow n b) = pow n (a + b) :=
    fun n => (Classical.choose_spec (hZ (seq n))).2
  have hpow_d : ∀ n, pow (n + 1) (d : ℤ) = seq n := by
    intro n
    have hspec := Classical.choose_spec (hstep (seq n))
    rcases hspec with ⟨p, hp1, hpm, hpd⟩
    have hagree : pow (n + 1) (d : ℤ) = p (d : ℤ) :=
      natPower_unique (op := op) (p := fun k : ℕ => pow (n + 1) (k : ℤ))
        (q := fun k : ℕ => p (k : ℤ))
        (fun a b _ _ => (hpow_add (n + 1) a b).trans (congrArg (pow (n + 1))
        (Int.natCast_add a b).symm))
        (fun a b _ _ => (hpm a b).trans (congrArg p (Int.natCast_add a b).symm))
        ((hpow_one (n + 1)).trans hp1.symm) d hD.1
    exact hagree.trans hpd
  have hpow_step : ∀ n (m : ℤ), pow n m = pow (n + 1) (m * (d : ℤ)) := by
    intro n m
    have hnat : ∀ k : ℕ, pow n (k : ℤ) = pow (n + 1) ((k : ℤ) * (d : ℤ)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        rw [intPower_zero_eq_e hL (hpow_add n), intPower_zero_eq_e hL (hpow_add (n + 1))]
      | succ k ih =>
        rw [Nat.cast_succ, ← hpow_add n (k : ℤ) 1, ih, hpow_one n, ← hpow_d n,
          hpow_add (n + 1), add_mul, one_mul]
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hnat k
    · have h1 : op (pow n (-(k : ℤ))) (pow n (k : ℤ)) = e := by
        rw [hpow_add n, neg_add_cancel, intPower_zero_eq_e hL (hpow_add n)]
      have h2 : op (pow (n + 1) (-(k : ℤ) * (d : ℤ))) (pow n (k : ℤ)) = e := by
        rw [hnat k, hpow_add (n + 1), neg_mul, neg_add_cancel,
          intPower_zero_eq_e hL (hpow_add (n + 1))]
      exact (hL.2 (pow n (k : ℤ)) e).2.unique h1 h2
  have hrange_mono : ∀ {a b : ℕ}, a ≤ b → Set.range (pow a) ⊆ Set.range (pow b) := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih =>
      rintro y hy
      rcases ih hy with ⟨m, rfl⟩
      exact ⟨m * (d : ℤ), (hpow_step _ m).symm⟩
  let C : Set M := ⋃ n : ℕ, Set.range (pow n)
  have hfin_sub : ∀ F : Finset M, (F : Set M) ⊆ C → ∃ N : ℕ, (F : Set M) ⊆ Set.range (pow N) := by
    intro F hFC
    classical
    induction F using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert a s _ ih =>
      have ha : a ∈ C := hFC (by simp)
      have hs : (s : Set M) ⊆ C := fun y hy => hFC (by simp [hy])
      rcases Set.mem_iUnion.mp ha with ⟨n₁, ha₁⟩
      rcases ih hs with ⟨n₂, hs₂⟩
      refine ⟨max n₁ n₂, fun y hy => ?_⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff] at hy
      rcases hy with rfl | hys
      · exact hrange_mono (le_max_left n₁ n₂) ha₁
      · exact hrange_mono (le_max_right n₁ n₂) (hs₂ hys)
  refine ⟨C, Set.mem_iUnion.mpr ⟨0, ⟨1, hpow_one 0⟩⟩, ?_, ?_, ?_⟩
  · -- `IsSubgroupOp op e C`
    refine ⟨⟨?_, ?_⟩, Set.mem_iUnion.mpr ⟨0, ⟨0, intPower_zero_eq_e hL (hpow_add 0)⟩⟩, ?_⟩
    · intro a ha b hb
      rcases Set.mem_iUnion.mp ha with ⟨n₁, ha₁⟩
      rcases Set.mem_iUnion.mp hb with ⟨n₂, hb₂⟩
      have h1 := hrange_mono (le_max_left n₁ n₂) ha₁
      have h2 := hrange_mono (le_max_right n₁ n₂) hb₂
      exact Set.mem_iUnion.mpr ⟨max n₁ n₂,
        (isCyclicSubgroupOp_range hL (hpow_add _)).1.1.1 _ h1 _ h2⟩
    · intro a ha b hb
      rcases Set.mem_iUnion.mp ha with ⟨n₁, ha₁⟩
      rcases Set.mem_iUnion.mp hb with ⟨n₂, hb₂⟩
      have h1 := hrange_mono (le_max_left n₁ n₂) ha₁
      have h2 := hrange_mono (le_max_right n₁ n₂) hb₂
      rcases (isCyclicSubgroupOp_range hL (hpow_add (max n₁ n₂))).1.1.2 _ h1 _ h2 with
        ⟨⟨u, hu, huv⟩, ⟨v, hv, hvu⟩⟩
      exact ⟨⟨u, Set.mem_iUnion.mpr ⟨_, hu⟩, huv⟩, ⟨v, Set.mem_iUnion.mpr ⟨_, hv⟩, hvu⟩⟩
    · intro a ha b hb c hc
      rcases Set.mem_iUnion.mp ha with ⟨n₁, ha₁⟩
      rcases Set.mem_iUnion.mp hb with ⟨n₂, hb₂⟩
      rcases Set.mem_iUnion.mp hc with ⟨n₃, hc₃⟩
      let N := max (max n₁ n₂) n₃
      have h1 := hrange_mono (le_trans (le_max_left n₁ n₂) (le_max_left _ n₃)) ha₁
      have h2 := hrange_mono (le_trans (le_max_right n₁ n₂) (le_max_left _ n₃)) hb₂
      have h3 := hrange_mono (le_max_right (max n₁ n₂) n₃) hc₃
      exact (isCyclicSubgroupOp_range hL (hpow_add N)).1.2.2 _ h1 _ h2 _ h3
  · -- `d`-divisible in `C`
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨n, m, rfl⟩
    refine ⟨fun k => pow (n + 1) ((k : ℤ) * m), ?_, ?_, ?_⟩
    · intro k _; exact Set.mem_iUnion.mpr ⟨n + 1, ⟨(k : ℤ) * m, rfl⟩⟩
    · intro a b _ _
      dsimp only
      rw [hpow_add (n + 1) ((a : ℤ) * m) ((b : ℤ) * m), ← add_mul, ← Int.natCast_add]
    · dsimp only
      rw [mul_comm, ← hpow_step n m]
  · -- locally cyclic in `C`
    intro F hFC
    rcases hfin_sub F hFC with ⟨N, hFN⟩
    exact ⟨Set.range (pow N), Set.subset_iUnion (fun n => Set.range (pow n)) N,
      isCyclicSubgroupOp_range hL (hpow_add N), hFN⟩

end Alternative

section Cancellative

variable {M : Type u}

/-- A magma `(M, op)` is left-cancellative if every left shift `L_a` is injective (Def 29.2.1). -/
def IsLeftCancelOp (op : M → M → M) : Prop :=
  ∀ a : M, Function.Injective (leftShift op a)

/-- A magma `(M, op)` is right-cancellative if every right shift `R_a` is injective (Def 29.2.1). -/
def IsRightCancelOp (op : M → M → M) : Prop :=
  ∀ a : M, Function.Injective (rightShift op a)

/-- A magma `(M, op)` is cancellative if it is left- and right-cancellative (Def 29.2.1). -/
def IsCancelOp (op : M → M → M) : Prop :=
  IsLeftCancelOp op ∧ IsRightCancelOp op

/-- A magma `(M, op)` is semi-cancellative if for every `a`, `L_a` or `R_a` is injective
(Def 29.2.1). -/
def IsSemiCancelOp (op : M → M → M) : Prop :=
  ∀ a : M, Function.Injective (leftShift op a) ∨ Function.Injective (rightShift op a)

/-- Every quasigroup is cancellative. -/
theorem IsQuasigroupOp.isCancelOp {op : M → M → M} (hQ : IsQuasigroupOp op) : IsCancelOp op :=
  ⟨fun a _ _ h => (hQ a _).1.unique h rfl, fun a _ _ h => (hQ a _).2.unique h rfl⟩

/-- Every cancellative magma is semi-cancellative. -/
theorem IsCancelOp.isSemiCancelOp {op : M → M → M} (hC : IsCancelOp op) : IsSemiCancelOp op :=
  fun a => Or.inl (hC.1 a)

/-- Exercise 29.2.2: a finite magma is a quasigroup iff it is cancellative. -/
theorem isQuasigroupOp_iff_isCancelOp_of_finite [Finite M] (op : M → M → M) :
    IsQuasigroupOp op ↔ IsCancelOp op := by
  constructor
  · exact IsQuasigroupOp.isCancelOp
  · rintro ⟨hL, hR⟩ a b
    refine ⟨?_, ?_⟩
    · rcases Finite.surjective_of_injective (hL a) b with ⟨x, hx⟩
      exact ⟨x, hx, fun y hy => hL a (hy.trans hx.symm)⟩
    · rcases Finite.surjective_of_injective (hR a) b with ⟨y, hy⟩
      exact ⟨y, hy, fun z hz => hR a (hz.trans hy.symm)⟩

/-- Proposition 29.2.3: a finite semi-cancellative magma is `ℕ`-associative iff it is
`ℤ`-associative. -/
theorem isNatAssocOp_iff_isIntAssocOp_of_finite_semiCancel [Finite M] {op : M → M → M}
    (hSC : IsSemiCancelOp op) : IsNatAssocOp op ↔ IsIntAssocOp op := by
  refine ⟨fun hN x => ?_, IsIntAssocOp.isNatAssocOp⟩
  rcases hN x with ⟨q, hq1, hqm⟩
  -- Since `M` is finite, `q` has a repeat `q b = q (b + p)` with `b > 0, p > 0`.
  have hrep : ∃ b : ℕ, 0 < b ∧ ∃ p : ℕ, 0 < p ∧ q b = q (b + p) := by
    rcases Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => q (n + 1)) with ⟨i, j, hne, hij⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨i + 1, Nat.succ_pos i, j - i, by omega,
        by rwa [show i + 1 + (j - i) = j + 1 by omega]⟩
    · exact ⟨j + 1, Nat.succ_pos j, i - j, by omega,
        by rw [show j + 1 + (i - j) = i + 1 by omega]; exact hij.symm⟩
  classical
  let b := Nat.find hrep
  have hb_spec : 0 < b ∧ ∃ p : ℕ, 0 < p ∧ q b = q (b + p) := Nat.find_spec hrep
  rcases hb_spec with ⟨hb_pos, p, hp_pos, hbp⟩
  -- By minimality of `b` and semi-cancellativity, `b = 1`.
  have hb1 : b = 1 := by
    by_contra hne1
    have hb2 : 2 ≤ b := by omega
    have hpred : q (b - 1) = q (b - 1 + p) := by
      rcases hSC x with hLx | hRx
      · apply hLx
        change op x (q (b - 1)) = op x (q (b - 1 + p))
        rw [← hq1, hqm 1 (b - 1) Nat.one_pos (by omega),
          hqm 1 (b - 1 + p) Nat.one_pos (by omega),
          show 1 + (b - 1) = b by omega, show 1 + (b - 1 + p) = b + p by omega]
        exact hbp
      · apply hRx
        change op (q (b - 1)) x = op (q (b - 1 + p)) x
        rw [← hq1, hqm (b - 1) 1 (by omega) Nat.one_pos,
          hqm (b - 1 + p) 1 (by omega) Nat.one_pos,
          show b - 1 + 1 = b by omega, show b - 1 + p + 1 = b + p by omega]
        exact hbp
    exact Nat.find_min hrep (show b - 1 < b by omega) ⟨by omega, p, hp_pos, hpred⟩
  rw [hb1] at hbp
  -- Periodicity: `q n = q (n + p)` for all `n > 0`.
  have hper : ∀ n : ℕ, 0 < n → q n = q (n + p) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · exact hbp
      · rw [← hqm (k + 1) 1 (by omega) Nat.one_pos, hbp, hqm (k + 1) (1 + p) (by omega) (by omega),
          show k + 1 + (1 + p) = k + 1 + 1 + p by omega]
  have hper_mul : ∀ (n k : ℕ), 0 < n → q n = q (n + k * p) := by
    intro n k hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, hper (n + k * p) (by omega), Nat.succ_mul, Nat.add_assoc]
  -- Define `f : ℤ → M` by shifting any `z ∈ ℤ` into `ℕ_{>0}` by a multiple of `p`.
  have hshift : ∀ z : ℤ, ∃ k : ℕ, 0 < z + (k : ℤ) * (p : ℤ) := fun z =>
    ⟨z.natAbs + 1, by
      have hp1 : (1 : ℤ) ≤ (p : ℤ) := by omega
      have h1 : ((z.natAbs + 1 : ℕ) : ℤ) ≤ ((z.natAbs + 1 : ℕ) : ℤ) * (p : ℤ) :=
        le_mul_of_one_le_right (by positivity) hp1
      have h2 : -z ≤ (z.natAbs : ℤ) := by omega
      have h3 : ((z.natAbs + 1 : ℕ) : ℤ) = (z.natAbs : ℤ) + 1 := Nat.cast_succ _
      linarith⟩
  let shiftK : ℤ → ℕ := fun z => Classical.choose (hshift z)
  have hshiftK : ∀ z : ℤ, 0 < z + (shiftK z : ℤ) * (p : ℤ) := fun z =>
    Classical.choose_spec (hshift z)
  let f : ℤ → M := fun z => q (z + (shiftK z : ℤ) * (p : ℤ)).toNat
  have hf_eq : ∀ (z : ℤ) (k : ℕ), 0 < z + (k : ℤ) * (p : ℤ) →
      f z = q (z + (k : ℤ) * (p : ℤ)).toNat := by
    intro z k hk
    change q (z + (shiftK z : ℤ) * (p : ℤ)).toNat = q (z + (k : ℤ) * (p : ℤ)).toNat
    have h1 := hshiftK z
    rcases le_total (shiftK z) k with hle | hle
    · have heq : (z + (k : ℤ) * (p : ℤ)).toNat =
          (z + (shiftK z : ℤ) * (p : ℤ)).toNat + (k - shiftK z) * p := by
        zify [hle]
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        ring
      rw [heq]
      exact hper_mul _ (k - shiftK z) (by omega)
    · have heq : (z + (shiftK z : ℤ) * (p : ℤ)).toNat =
          (z + (k : ℤ) * (p : ℤ)).toNat + (shiftK z - k) * p := by
        zify [hle]
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
        ring
      rw [heq]
      exact (hper_mul _ (shiftK z - k) (by omega)).symm
  refine ⟨f, ?_, ?_⟩
  · rw [hf_eq 1 0 (by simp)]
    simpa using hq1
  · intro m n
    have hm := hshiftK m
    have hn := hshiftK n
    have hmn : 0 < (m + n) + ((shiftK m + shiftK n : ℕ) : ℤ) * (p : ℤ) := by
      push_cast; linarith
    rw [hf_eq (m + n) (shiftK m + shiftK n) hmn]
    change op (q (m + (shiftK m : ℤ) * (p : ℤ)).toNat) (q (n + (shiftK n : ℤ) * (p : ℤ)).toNat) = _
    rw [hqm _ _ (by omega) (by omega)]
    congr 1
    zify
    rw [Int.toNat_of_nonneg (le_of_lt hm), Int.toNat_of_nonneg (le_of_lt hn),
      Int.toNat_of_nonneg (by linarith)]
    ring

/-- Corollary 29.2.4: a finite quasigroup is `ℤ`-associative iff it is `ℕ`-associative. -/
theorem isIntAssocOp_iff_isNatAssocOp_of_finite_quasigroup [Finite M] {op : M → M → M}
    (hQ : IsQuasigroupOp op) : IsIntAssocOp op ↔ IsNatAssocOp op :=
  (isNatAssocOp_iff_isIntAssocOp_of_finite_semiCancel hQ.isCancelOp.isSemiCancelOp).symm

end Cancellative

end Liner
