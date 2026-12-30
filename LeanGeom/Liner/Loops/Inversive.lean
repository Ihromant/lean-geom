import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Finite
import LeanGeom.Liner.Loops.Alternative

/-!
# Inversive, Invertible, Boolean, and Reversive Magmas (Chapter 29, §29.3)

Formalization of Chapter 29, Section 29.3:
- Def 29.3.1: left-inversive, right-inversive, inversive magmas.
- Prop 29.3.2: a unital magma is inversive iff left-inversive and right-inversive.
- Prop 29.3.3: shift characterizations of inversivity in quasigroups.
- Def 29.3.4: Boolean, invertible, uniquely invertible unital magmas.
- Prop 29.3.5: every flexible loop is invertible.
- Prop 29.3.6: every left- or right-inversive unital magma is invertible.
- Prop 29.3.7 (Yarosh, 2025): every inversive unital magma is a loop.
- Def 29.3.8: reversive unital magmas.
- Prop 29.3.9: every inversive loop is reversive.
- Prop 29.3.10, Cor 29.3.11: Boolean reversive unital magmas and inversive Boolean loops are
  commutative.
- Prop 29.3.12, Prop 29.3.13, Cor 29.3.14 (Ali–Slaney, 2008): elements of order 2 and parity of
  finite invertible / (left or right) inversive loops and their subloops.
-/

namespace Liner

section Inversive

variable {M : Type u}

/-- A magma `(M, op)` is left-inversive if `∀ a, ∃ b, ∀ x, b · (a · x) = x` (Def 29.3.1). -/
def IsLeftInversiveOp (op : M → M → M) : Prop :=
  ∀ a : M, ∃ b : M, ∀ x : M, op b (op a x) = x

/-- A magma `(M, op)` is right-inversive if `∀ a, ∃ b, ∀ x, (x · a) · b = x` (Def 29.3.1). -/
def IsRightInversiveOp (op : M → M → M) : Prop :=
  ∀ a : M, ∃ b : M, ∀ x : M, op (op x a) b = x

/-- A magma `(M, op)` is inversive if `∀ a, ∃ b, ∀ x, b · (a · x) = x ∧ (x · a) · b = x`
(Def 29.3.1). -/
def IsInversiveOp (op : M → M → M) : Prop :=
  ∀ a : M, ∃ b : M, ∀ x : M, op b (op a x) = x ∧ op (op x a) b = x

/-- Proposition 29.3.2: a unital magma is inversive iff it is left- and right-inversive. -/
theorem isInversiveOp_iff_left_and_right {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    IsInversiveOp op ↔ IsLeftInversiveOp op ∧ IsRightInversiveOp op := by
  constructor
  · intro h
    exact ⟨fun a => let ⟨b, hb⟩ := h a; ⟨b, fun x => (hb x).1⟩,
      fun a => let ⟨b, hb⟩ := h a; ⟨b, fun x => (hb x).2⟩⟩
  · rintro ⟨hL, hR⟩ a
    rcases hL a with ⟨b, hb⟩
    rcases hR a with ⟨c, hc⟩
    have hba : op b a = e := by simpa [(hU a).1] using hb e
    have hbc : c = b := by
      calc c = op e c := ((hU c).2).symm
        _ = op (op b a) c := by rw [hba]
        _ = b := hc b
    exact ⟨b, fun x => ⟨hb x, hbc ▸ hc x⟩⟩

/-- Left shift as a permutation in a quasigroup. -/
noncomputable def leftShiftEquiv {op : M → M → M} (hQ : IsQuasigroupOp op) (a : M) : M ≃ M :=
  Equiv.ofBijective (leftShift op a)
    ⟨fun _ _ h => (hQ a _).1.unique h rfl, fun b => (hQ a b).1.exists⟩

/-- Right shift as a permutation in a quasigroup. -/
noncomputable def rightShiftEquiv {op : M → M → M} (hQ : IsQuasigroupOp op) (a : M) : M ≃ M :=
  Equiv.ofBijective (rightShift op a)
    ⟨fun _ _ h => (hQ a _).2.unique h rfl, fun b => (hQ a b).2.exists⟩

/-- Proposition 29.3.3 (1): shift characterization of left-inversive quasigroups. -/
theorem isLeftInversiveOp_iff_leftShiftEquiv_symm {op : M → M → M} (hQ : IsQuasigroupOp op) :
    IsLeftInversiveOp op ↔ ∀ a : M, ∃ b : M, (leftShiftEquiv hQ a).symm = leftShiftEquiv hQ b := by
  constructor
  · intro h a
    rcases h a with ⟨b, hb⟩
    refine ⟨b, Equiv.ext fun x => ?_⟩
    apply (leftShiftEquiv hQ a).injective
    rw [Equiv.apply_symm_apply]
    have hbij : Function.Bijective (leftShift op a) := (leftShiftEquiv hQ a).bijective
    rcases hbij.2 x with ⟨y, rfl⟩
    change op a y = op a (op b (op a y))
    rw [hb y]
  · intro h a
    rcases h a with ⟨b, hb⟩
    refine ⟨b, fun x => ?_⟩
    have h1 := congrArg (fun f : M ≃ M => f (leftShiftEquiv hQ a x)) hb
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm

/-- Proposition 29.3.3 (2): shift characterization of right-inversive quasigroups. -/
theorem isRightInversiveOp_iff_rightShiftEquiv_symm {op : M → M → M} (hQ : IsQuasigroupOp op) :
    IsRightInversiveOp op ↔
      ∀ a : M, ∃ b : M, (rightShiftEquiv hQ a).symm = rightShiftEquiv hQ b := by
  constructor
  · intro h a
    rcases h a with ⟨b, hb⟩
    refine ⟨b, Equiv.ext fun x => ?_⟩
    apply (rightShiftEquiv hQ a).injective
    rw [Equiv.apply_symm_apply]
    rcases (rightShiftEquiv hQ a).bijective.2 x with ⟨y, rfl⟩
    change op y a = op (op (op y a) b) a
    rw [hb y]
  · intro h a
    rcases h a with ⟨b, hb⟩
    refine ⟨b, fun x => ?_⟩
    have h1 := congrArg (fun f : M ≃ M => f (rightShiftEquiv hQ a x)) hb
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm

/-- Proposition 29.3.3 (3): shift characterization of inversive quasigroups. -/
theorem isInversiveOp_iff_shiftEquiv_symm {op : M → M → M} (hQ : IsQuasigroupOp op) :
    IsInversiveOp op ↔
      ∀ a : M, ∃ b : M, (leftShiftEquiv hQ a).symm = leftShiftEquiv hQ b ∧
        (rightShiftEquiv hQ a).symm = rightShiftEquiv hQ b := by
  constructor
  · intro h a
    rcases h a with ⟨b, hb⟩
    refine ⟨b, Equiv.ext fun x => ?_, Equiv.ext fun x => ?_⟩
    · apply (leftShiftEquiv hQ a).injective
      rw [Equiv.apply_symm_apply]
      rcases (leftShiftEquiv hQ a).bijective.2 x with ⟨y, rfl⟩
      change op a y = op a (op b (op a y))
      rw [(hb y).1]
    · apply (rightShiftEquiv hQ a).injective
      rw [Equiv.apply_symm_apply]
      rcases (rightShiftEquiv hQ a).bijective.2 x with ⟨y, rfl⟩
      change op y a = op (op (op y a) b) a
      rw [(hb y).2]
  · intro h a
    rcases h a with ⟨b, hbL, hbR⟩
    refine ⟨b, fun x => ⟨?_, ?_⟩⟩
    · have h1 := congrArg (fun f : M ≃ M => f (leftShiftEquiv hQ a x)) hbL
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm
    · have h1 := congrArg (fun f : M ≃ M => f (rightShiftEquiv hQ a x)) hbR
      rw [Equiv.symm_apply_apply] at h1
      exact h1.symm

/-- A unital magma `(M, op, e)` is Boolean if `x · x = e` for all `x` (Def 29.3.4). -/
def IsBooleanOp (op : M → M → M) (e : M) : Prop :=
  ∀ x : M, op x x = e

/-- A unital magma `(M, op, e)` is invertible if every `a` has a two-sided inverse (Def 29.3.4). -/
def IsInvertibleOp (op : M → M → M) (e : M) : Prop :=
  ∀ a : M, ∃ b : M, op a b = e ∧ op b a = e

/-- A unital magma `(M, op, e)` is uniquely invertible if every `a` has a unique two-sided
inverse (Def 29.3.4). -/
def IsUniquelyInvertibleOp (op : M → M → M) (e : M) : Prop :=
  ∀ a : M, ∃! b : M, op b a = e ∧ op a b = e

/-- Every Boolean unital magma is invertible. -/
theorem IsBooleanOp.isInvertibleOp {op : M → M → M} {e : M} (hB : IsBooleanOp op e) :
    IsInvertibleOp op e :=
  fun a => ⟨a, hB a, hB a⟩

/-- A loop is invertible iff it is uniquely invertible. -/
theorem isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) : IsInvertibleOp op e ↔ IsUniquelyInvertibleOp op e := by
  constructor
  · intro h a
    rcases h a with ⟨b, hab, hba⟩
    exact ⟨b, ⟨hba, hab⟩, fun c hc => (hL.2 a e).1.unique hc.2 hab⟩
  · intro h a
    rcases h a with ⟨b, ⟨hba, hab⟩, _⟩
    exact ⟨b, hab, hba⟩

/-- Proposition 29.3.5: every flexible loop is invertible (hence uniquely invertible). -/
theorem IsFlexibleOp.isInvertibleOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hF : IsFlexibleOp op) : IsInvertibleOp op e := by
  intro x
  rcases (hL.2 x e).1.exists with ⟨y, hxy⟩
  have h1 : op x (op y x) = op x e := by
    rw [← hF x y, hxy, (hL.1 x).2, (hL.1 x).1]
  have hyx : op y x = e := (hL.2 x (op x e)).1.unique h1 rfl
  exact ⟨y, hxy, hyx⟩

/-- Proposition 29.3.6: a unital magma is invertible if it is left-inversive or right-inversive. -/
theorem isInvertibleOp_of_left_or_right_inversive {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hInv : IsLeftInversiveOp op ∨ IsRightInversiveOp op) :
    IsInvertibleOp op e := by
  rcases hInv with hLI | hRI
  · intro a
    rcases hLI a with ⟨b, hb⟩
    rcases hLI b with ⟨c, hc⟩
    have hba : op b a = e := by simpa [(hU a).1] using hb e
    have hcb : op c b = e := by simpa [(hU b).1] using hc e
    have hab : op a b = e := by
      calc op a b = op c (op b (op a b)) := (hc (op a b)).symm
        _ = op c b := by rw [hb b]
        _ = e := hcb
    exact ⟨b, hab, hba⟩
  · intro a
    rcases hRI a with ⟨b, hb⟩
    rcases hRI b with ⟨c, hc⟩
    have hab : op a b = e := by simpa [(hU a).2] using hb e
    have hbc : op b c = e := by simpa [(hU b).2] using hc e
    have hba : op b a = e := by
      calc op b a = op (op (op b a) b) c := (hc (op b a)).symm
        _ = op b c := by rw [hb b]
        _ = e := hbc
    exact ⟨b, hab, hba⟩

/-- Proposition 29.3.7 (Yurii Yarosh, 2025): every inversive unital magma is a loop. -/
theorem isLoopOp_of_isInversiveOp {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hInv : IsInversiveOp op) : IsLoopOp op e := by
  refine ⟨hU, fun a y => ⟨?_, ?_⟩⟩
  · rcases hInv a with ⟨b, hb⟩
    rcases hInv b with ⟨c, hc⟩
    have hba : op b a = e := by simpa [(hU a).1] using (hb e).1
    have hca : a = c := by
      calc a = op c (op b a) := ((hc a).1).symm
        _ = op c e := by rw [hba]
        _ = c := (hU c).1
    refine ⟨op b y, ?_, fun x hx => ?_⟩
    · rw [hca]; exact (hc y).1
    · rw [← (hb x).1, hx]
  · rcases hInv a with ⟨b, hb⟩
    rcases hInv b with ⟨c, hc⟩
    have hab : op a b = e := by simpa [(hU a).2] using (hb e).2
    have hca : a = c := by
      calc a = op (op a b) c := ((hc a).2).symm
        _ = op e c := by rw [hab]
        _ = c := (hU c).2
    refine ⟨op y b, ?_, fun x hx => ?_⟩
    · rw [hca]; exact (hc y).2
    · rw [← (hb x).2, hx]

/-- The unique two-sided inverse in a uniquely invertible unital magma. -/
noncomputable def twoSidedInv {op : M → M → M} {e : M}
    (hUI : IsUniquelyInvertibleOp op e) (x : M) : M :=
  Classical.choose (hUI x).exists

lemma twoSidedInv_mul {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) (x : M) :
    op (twoSidedInv hUI x) x = e :=
  (Classical.choose_spec (hUI x).exists).1

lemma mul_twoSidedInv {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) (x : M) :
    op x (twoSidedInv hUI x) = e :=
  (Classical.choose_spec (hUI x).exists).2

lemma twoSidedInv_unique {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e)
    {x y : M} (h1 : op y x = e) (h2 : op x y = e) : y = twoSidedInv hUI x :=
  (hUI x).unique ⟨h1, h2⟩ ⟨twoSidedInv_mul hUI x, mul_twoSidedInv hUI x⟩

lemma twoSidedInv_twoSidedInv {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e)
    (x : M) : twoSidedInv hUI (twoSidedInv hUI x) = x :=
  (twoSidedInv_unique hUI (mul_twoSidedInv hUI x) (twoSidedInv_mul hUI x)).symm

lemma twoSidedInv_e {op : M → M → M} {e : M} (hU : IsUnitalOp op e)
    (hUI : IsUniquelyInvertibleOp op e) : twoSidedInv hUI e = e :=
  (twoSidedInv_unique hUI (hU e).1 (hU e).1).symm

/-- A unital magma `(M, op, e)` is reversive if it is uniquely invertible and
`(x · y)⁻¹ = y⁻¹ · x⁻¹` for all `x, y` (Def 29.3.8). -/
def IsReversiveOp (op : M → M → M) (e : M) : Prop :=
  ∃ hUI : IsUniquelyInvertibleOp op e,
    ∀ x y : M, twoSidedInv hUI (op x y) = op (twoSidedInv hUI y) (twoSidedInv hUI x)

/-- In a left-inversive loop, the left-inverse witness is `twoSidedInv`. -/
lemma leftInversive_twoSidedInv {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLI : IsLeftInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) (a x : M) :
    op (twoSidedInv hUI a) (op a x) = x := by
  rcases hLI a with ⟨b, hb⟩
  have hba : op b a = e := by simpa [(hL.1 a).1] using hb e
  have hbeq : b = twoSidedInv hUI a := (hL.2 a e).2.unique hba (twoSidedInv_mul hUI a)
  rw [← hbeq]; exact hb x

/-- In a right-inversive loop, the right-inverse witness is `twoSidedInv`. -/
lemma rightInversive_twoSidedInv {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hRI : IsRightInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) (a x : M) :
    op (op x a) (twoSidedInv hUI a) = x := by
  rcases hRI a with ⟨b, hb⟩
  have hab : op a b = e := by simpa [(hL.1 a).2] using hb e
  have hbeq : b = twoSidedInv hUI a := (hL.2 a e).1.unique hab (mul_twoSidedInv hUI a)
  rw [← hbeq]; exact hb x

/-- Proposition 29.3.9: every inversive loop is a reversive unital magma. -/
theorem IsInversiveOp.isReversiveOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hInv : IsInversiveOp op) : IsReversiveOp op e := by
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hUI : IsUniquelyInvertibleOp op e :=
    (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
      (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLR.1))
  refine ⟨hUI, fun x y => ?_⟩
  have h1 : op y (twoSidedInv hUI (op x y)) = twoSidedInv hUI x := by
    calc op y (twoSidedInv hUI (op x y))
        = op (op (twoSidedInv hUI x) (op x y)) (twoSidedInv hUI (op x y)) := by
            rw [leftInversive_twoSidedInv hL hLR.1 hUI x y]
      _ = twoSidedInv hUI x := rightInversive_twoSidedInv hL hLR.2 hUI (op x y) _
  calc twoSidedInv hUI (op x y)
      = op (twoSidedInv hUI y) (op y (twoSidedInv hUI (op x y))) :=
          (leftInversive_twoSidedInv hL hLR.1 hUI y _).symm
    _ = op (twoSidedInv hUI y) (twoSidedInv hUI x) := by rw [h1]

/-- Proposition 29.3.10: every Boolean reversive unital magma is commutative. -/
theorem isCommOp_of_isBooleanOp_isReversiveOp {op : M → M → M} {e : M}
    (hB : IsBooleanOp op e) (hR : IsReversiveOp op e) : IsCommOp op := by
  rcases hR with ⟨hUI, hrev⟩
  have hinv_self : ∀ x : M, twoSidedInv hUI x = x := fun x =>
    (twoSidedInv_unique hUI (hB x) (hB x)).symm
  intro x y
  calc op x y = twoSidedInv hUI (op x y) := (hinv_self (op x y)).symm
    _ = op (twoSidedInv hUI y) (twoSidedInv hUI x) := hrev x y
    _ = op y x := by rw [hinv_self y, hinv_self x]

/-- Corollary 29.3.11: every inversive Boolean loop is commutative. -/
theorem isCommOp_of_isInversiveOp_isBooleanOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hInv : IsInversiveOp op) (hB : IsBooleanOp op e) : IsCommOp op :=
  isCommOp_of_isBooleanOp_isReversiveOp hB (hInv.isReversiveOp hL)

/-- Helper: a `Finset` closed under a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fixedPointFree_invol' {f : M → M}
    (hinv : ∀ x, f (f x) = x) :
    ∀ s : Finset M, (∀ x ∈ s, f x ≠ x) → (∀ x ∈ s, f x ∈ s) → Even s.card := by
  classical
  intro s
  induction h : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    intro hfp' hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← h]; exact ⟨0, rfl⟩
    · have hfx : f x ∈ s := hclosed x hx
      have hne : f x ≠ x := hfp' x hx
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
      have hfp'' : ∀ y ∈ s', f y ≠ y := fun y hy =>
        hfp' y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have heven' : Even s'.card := ih s'.card (by omega) s' rfl hfp'' hclosed'
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-- Proposition 29.3.12 (Ali–Slaney): any finite invertible loop of even order contains
an element of order 2. -/
theorem exists_hasOrderTwo_of_even_card [Finite M] {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hInv : IsInvertibleOp op e) (heven : Even (Nat.card M)) :
    ∃ a : M, HasOrderTwo op e a := by
  classical
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card] at heven
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp hInv
  by_contra hno
  push Not at hno
  let s : Finset M := Finset.univ.erase e
  have hfp : ∀ x ∈ s, twoSidedInv hUI x ≠ x := by
    intro x hx heq
    have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
    have hxx : op x x = e := by
      have := mul_twoSidedInv hUI x
      rwa [heq] at this
    exact hno x ⟨hxe, hxx⟩
  have hclosed : ∀ x ∈ s, twoSidedInv hUI x ∈ s := by
    intro x hx
    have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
    refine Finset.mem_erase.mpr ⟨fun heq => hxe ?_, Finset.mem_univ _⟩
    rw [← twoSidedInv_twoSidedInv hUI x, heq, twoSidedInv_e hL.1 hUI]
  have hs_even : Even s.card :=
    even_card_of_fixedPointFree_invol' (twoSidedInv_twoSidedInv hUI) s hfp hclosed
  have hcard : s.card + 1 = Fintype.card M := Finset.card_erase_add_one (Finset.mem_univ e)
  rcases hs_even with ⟨k, hk⟩
  rcases heven with ⟨m, hm⟩
  omega

/-- Proposition 29.3.13: a finite left-inversive or right-inversive loop contains an element of
order 2 iff its cardinality is even. -/
theorem exists_hasOrderTwo_iff_even_card [Finite M] {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hInv : IsLeftInversiveOp op ∨ IsRightInversiveOp op) :
    (∃ a : M, HasOrderTwo op e a) ↔ Even (Nat.card M) := by
  constructor
  · rintro ⟨a, hae, haa⟩
    classical
    have : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card]
    have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
      (isInvertibleOp_of_left_or_right_inversive hL.1 hInv)
    have ha_inv : twoSidedInv hUI a = a := (twoSidedInv_unique hUI haa haa).symm
    rcases hInv with hLI | hRI
    · have hinv : ∀ x, leftShift op a (leftShift op a x) = x := fun x => by
        simpa [leftShift, ha_inv] using leftInversive_twoSidedInv hL hLI hUI a x
      have hfp : ∀ x ∈ (Finset.univ : Finset M), leftShift op a x ≠ x := fun x _ h =>
        hae ((hL.2 x x).2.unique h (hL.1 x).2)
      exact even_card_of_fixedPointFree_invol' hinv Finset.univ hfp
        (fun _ _ => Finset.mem_univ _)
    · have hinv : ∀ x, rightShift op a (rightShift op a x) = x := fun x => by
        simpa [rightShift, ha_inv] using rightInversive_twoSidedInv hL hRI hUI a x
      have hfp : ∀ x ∈ (Finset.univ : Finset M), rightShift op a x ≠ x := fun x _ h =>
        hae ((hL.2 x x).1.unique h (hL.1 x).1)
      exact even_card_of_fixedPointFree_invol' hinv Finset.univ hfp
        (fun _ _ => Finset.mem_univ _)
  · intro heven
    exact exists_hasOrderTwo_of_even_card hL
      (isInvertibleOp_of_left_or_right_inversive hL.1 hInv) heven

/-- Corollary 29.3.14 (Ali–Slaney, 2008): a finite (left or right) inversive loop of odd order
cannot contain a subloop of even order. -/
theorem not_even_subloop_of_odd_card [Finite M] {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hInv : IsLeftInversiveOp op ∨ IsRightInversiveOp op)
    (hodd : Odd (Nat.card M)) {S : Set M} (hS : IsSubloop op S) (heS : e ∈ S) :
    ¬ Even (Nat.card S) := by
  intro hSeven
  let opS : S → S → S := fun x y => ⟨op x.1 y.1, hS.1 x.1 x.2 y.1 y.2⟩
  have hLS : IsLoopOp opS ⟨e, heS⟩ := by
    refine ⟨fun x => ⟨Subtype.ext (hL.1 x.1).1, Subtype.ext (hL.1 x.1).2⟩, fun a b => ⟨?_, ?_⟩⟩
    · rcases (hS.2 a.1 a.2 b.1 b.2).1 with ⟨x, hxS, hax⟩
      exact ⟨⟨x, hxS⟩, Subtype.ext hax, fun y hy =>
        Subtype.ext ((hL.2 a.1 b.1).1.unique (congrArg Subtype.val hy) hax)⟩
    · rcases (hS.2 a.1 a.2 b.1 b.2).2 with ⟨y, hyS, hya⟩
      exact ⟨⟨y, hyS⟩, Subtype.ext hya, fun z hz =>
        Subtype.ext ((hL.2 a.1 b.1).2.unique (congrArg Subtype.val hz) hya)⟩
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 hInv)
  have hInvS : IsLeftInversiveOp opS ∨ IsRightInversiveOp opS := by
    rcases hInv with hLI | hRI
    · left
      intro a
      rcases (hS.2 a.1 a.2 e heS).2 with ⟨b, hbS, hba⟩
      have hbeq : b = twoSidedInv hUI a.1 := (hL.2 a.1 e).2.unique hba (twoSidedInv_mul hUI a.1)
      refine ⟨⟨b, hbS⟩, fun x => Subtype.ext ?_⟩
      change op b (op a.1 x.1) = x.1
      rw [hbeq]
      exact leftInversive_twoSidedInv hL hLI hUI a.1 x.1
    · right
      intro a
      rcases (hS.2 a.1 a.2 e heS).1 with ⟨b, hbS, hab⟩
      have hbeq : b = twoSidedInv hUI a.1 := (hL.2 a.1 e).1.unique hab (mul_twoSidedInv hUI a.1)
      refine ⟨⟨b, hbS⟩, fun x => Subtype.ext ?_⟩
      change op (op x.1 a.1) b = x.1
      rw [hbeq]
      exact rightInversive_twoSidedInv hL hRI hUI a.1 x.1
  rcases (exists_hasOrderTwo_iff_even_card hLS hInvS).mpr hSeven with ⟨a, hae, haa⟩
  have haM : HasOrderTwo op e a.1 :=
    ⟨fun h => hae (Subtype.ext h), congrArg Subtype.val haa⟩
  have hMeven : Even (Nat.card M) := (exists_hasOrderTwo_iff_even_card hL hInv).mp ⟨a.1, haM⟩
  exact Nat.not_even_iff_odd.mpr hodd hMeven

end Inversive

end Liner
