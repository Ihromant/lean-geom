import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.TFAE
import LeanGeom.Liner.Loops.Moufang

/-!
# Autotopisms and Pseudo-Automorphisms of Loops (Chapter 29, §29.7)

Formalization of Chapter 29, Section 29.7:
- Def 29.7.1, Rem 29.7.2, Lem 29.7.3, Cor 29.7.4: autotopisms of a magma and their group
  structure `autotopismSubgroup`.
- Thm 29.7.5 (Claims 29.7.6–29.7.8): derived autotopisms in left/right/two-sided inversive
  unital magmas.
- Def 29.7.9: multiplication group `multGroup` and inner mapping subgroup `innerMappingSubgroup`.
- Prop 29.7.10: autotopism characterization of Moufang quasigroups.
- Lem 29.7.11, Prop 29.7.12, Def 29.7.13, Cor 29.7.14, Cor 29.7.15: pseudo-automorphisms,
  companions, and `pseudoAutSubgroup`.
- Def 29.7.17, Ex 29.7.18, Prop 29.7.19: semi-endomorphisms and semi-automorphisms.
- Thm 29.7.20, Thm 29.7.21, Thm 29.7.22, Cor 29.7.23: pseudo-automorphisms, inner mappings,
  and conjugations in Moufang loops.
- Lem 29.7.24, Prop 29.7.25, Thm 29.7.26 (Lem 29.7.27–29.7.30), Cor 29.7.31: associativity
  on `{x, y, z, x⁻¹, y⁻¹, z⁻¹}` in Moufang loops.
-/

namespace Liner

section Autotopism

variable {M : Type u}

/-- A triple `(α, β, γ)` of permutations of `M` is an autotopism of `(M, op)` if
`α(x) · β(y) = γ(x · y)` for all `x, y ∈ M` (Def 29.7.1). -/
def IsAutotopism (op : M → M → M) (α β γ : Equiv.Perm M) : Prop :=
  ∀ x y : M, op (α x) (β y) = γ (op x y)

/-- Remark 29.7.2: `α` is an automorphism of `(M, op)` iff `(α, α, α)` is an autotopism. -/
theorem isAut_iff_isAutotopism (op : M → M → M) (α : Equiv.Perm M) :
    (∀ x y : M, op (α x) (α y) = α (op x y)) ↔ IsAutotopism op α α α :=
  Iff.rfl

/-- Lemma 29.7.3 (composition): the composition of two autotopisms is an autotopism. -/
theorem IsAutotopism.mul {op : M → M → M} {α β γ α' β' γ' : Equiv.Perm M}
    (h1 : IsAutotopism op α β γ) (h2 : IsAutotopism op α' β' γ') :
    IsAutotopism op (α * α') (β * β') (γ * γ') := by
  intro x y
  change op (α (α' x)) (β (β' y)) = γ (γ' (op x y))
  rw [h1 (α' x) (β' y), h2 x y]

/-- Lemma 29.7.3 (inverse): the inverse of an autotopism is an autotopism. -/
theorem IsAutotopism.inv {op : M → M → M} {α β γ : Equiv.Perm M}
    (h : IsAutotopism op α β γ) : IsAutotopism op α⁻¹ β⁻¹ γ⁻¹ := by
  intro x y
  apply γ.injective
  have h1 := h (α⁻¹ x) (β⁻¹ y)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1 ⊢
  exact h1.symm

/-- Corollary 29.7.4: the set of autotopisms of `(M, op)` forms a subgroup of
`Equiv.Perm M × Equiv.Perm M × Equiv.Perm M`. -/
def autotopismSubgroup (op : M → M → M) :
    Subgroup (Equiv.Perm M × Equiv.Perm M × Equiv.Perm M) where
  carrier := {t | IsAutotopism op t.1 t.2.1 t.2.2}
  mul_mem' h1 h2 := h1.mul h2
  one_mem' _ _ := rfl
  inv_mem' h := h.inv

/-- The two-sided inversion permutation `i : x ↦ x⁻¹` of a uniquely invertible unital magma. -/
noncomputable def twoSidedInvEquiv {op : M → M → M} {e : M}
    (hUI : IsUniquelyInvertibleOp op e) : Equiv.Perm M where
  toFun := twoSidedInv hUI
  invFun := twoSidedInv hUI
  left_inv := twoSidedInv_twoSidedInv hUI
  right_inv := twoSidedInv_twoSidedInv hUI

/-- In a left-inversive uniquely invertible unital magma, `a⁻¹ · (a · x) = x`. -/
lemma leftInversive_twoSidedInv_unital {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hLI : IsLeftInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) (a x : M) :
    op (twoSidedInv hUI a) (op a x) = x := by
  rcases hLI a with ⟨b, hb⟩
  have hbeq : b = twoSidedInv hUI a := by
    calc b = op b e := ((hU b).1).symm
      _ = op b (op a (twoSidedInv hUI a)) := by rw [mul_twoSidedInv hUI a]
      _ = twoSidedInv hUI a := hb (twoSidedInv hUI a)
  rw [← hbeq]; exact hb x

/-- In a right-inversive uniquely invertible unital magma, `(x · a) · a⁻¹ = x`. -/
lemma rightInversive_twoSidedInv_unital {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hRI : IsRightInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) (a x : M) :
    op (op x a) (twoSidedInv hUI a) = x := by
  rcases hRI a with ⟨b, hb⟩
  have hbeq : b = twoSidedInv hUI a := by
    calc b = op e b := ((hU b).2).symm
      _ = op (op (twoSidedInv hUI a) a) b := by rw [twoSidedInv_mul hUI a]
      _ = twoSidedInv hUI a := hb (twoSidedInv hUI a)
  rw [← hbeq]; exact hb x

/-- Theorem 29.7.5 (1) / Claim 29.7.6: in a right-inversive uniquely invertible unital magma,
`(α, β, γ)` autotopism ⇒ `(γ, i β i, α)` autotopism. -/
theorem IsAutotopism.rightInversive_derived {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hRI : IsRightInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) {α β γ : Equiv.Perm M}
    (h : IsAutotopism op α β γ) :
    IsAutotopism op γ (twoSidedInvEquiv hUI * β * twoSidedInvEquiv hUI) α := by
  intro x y
  let inv := twoSidedInv hUI
  have hri : ∀ u v, op (op v u) (inv u) = v := rightInversive_twoSidedInv_unital hU hRI hUI
  have h1 : op (α (op x y)) (β (inv y)) = γ x := by
    rw [h (op x y) (inv y), hri y x]
  change op (γ x) (inv (β (inv y))) = α (op x y)
  rw [← h1, hri (β (inv y)) (α (op x y))]

/-- Theorem 29.7.5 (2) / Claim 29.7.7: in a left-inversive uniquely invertible unital magma,
`(α, β, γ)` autotopism ⇒ `(i α i, γ, β)` autotopism. -/
theorem IsAutotopism.leftInversive_derived {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hLI : IsLeftInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) {α β γ : Equiv.Perm M}
    (h : IsAutotopism op α β γ) :
    IsAutotopism op (twoSidedInvEquiv hUI * α * twoSidedInvEquiv hUI) γ β := by
  intro x y
  let inv := twoSidedInv hUI
  have hli : ∀ u v, op (inv u) (op u v) = v := leftInversive_twoSidedInv_unital hU hLI hUI
  have h1 : op (α (inv x)) (β (op x y)) = γ y := by
    rw [h (inv x) (op x y), hli x y]
  change op (inv (α (inv x))) (γ y) = β (op x y)
  rw [← h1, hli (α (inv x)) (β (op x y))]

/-- Theorem 29.7.5 (3) / Claim 29.7.8: in an inversive uniquely invertible unital magma,
`(α, β, γ)` autotopism ⇒ `(β, i γ i, i α i)` autotopism. -/
theorem IsAutotopism.inversive_derived {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hInv : IsInversiveOp op)
    (hUI : IsUniquelyInvertibleOp op e) {α β γ : Equiv.Perm M}
    (h : IsAutotopism op α β γ) :
    IsAutotopism op β (twoSidedInvEquiv hUI * γ * twoSidedInvEquiv hUI)
      (twoSidedInvEquiv hUI * α * twoSidedInvEquiv hUI) := by
  have hLR := (isInversiveOp_iff_left_and_right hU).mp hInv
  have h1 := h.leftInversive_derived hU hLR.1 hUI
  have h2 := h1.rightInversive_derived hU hLR.2 hUI
  have h3 := h2.leftInversive_derived hU hLR.1 hUI
  -- Wait: `h1` is `(i α i, γ, β)`, so `h1.rightInversive_derived` is `(β, i γ i, i α i)` directly!
  exact h2

/-- Multiplication group of a quasigroup `(M, op)`: subgroup of `Equiv.Perm M` generated by
all left and right shifts (Def 29.7.9). -/
noncomputable def multGroup {op : M → M → M} (hQ : IsQuasigroupOp op) :
    Subgroup (Equiv.Perm M) :=
  Subgroup.closure
    (Set.range (leftShiftEquiv hQ) ∪ Set.range (rightShiftEquiv hQ))

/-- Inner mapping subgroup of a loop `(M, op, e)`: translations fixing `e` (Def 29.7.9). -/
noncomputable def innerMappingSubgroup {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    Subgroup (Equiv.Perm M) where
  carrier := {t | t ∈ multGroup hL.2 ∧ t e = e}
  mul_mem' h1 h2 := ⟨Subgroup.mul_mem _ h1.1 h2.1, by simp [h2.2, h1.2]⟩
  one_mem' := ⟨Subgroup.one_mem _, rfl⟩
  inv_mem' h := ⟨Subgroup.inv_mem _ h.1, (Equiv.Perm.eq_inv_iff_eq.mpr h.2).symm⟩

/-- Proposition 29.7.10: a quasigroup `M` is Moufang iff for every `a`, `(L_a, R_a, R_a L_a)`
and `(L_a, R_a, L_a R_a)` are autotopisms. -/
theorem isMoufangMagmaOp_iff_shift_autotopism {op : M → M → M} (hQ : IsQuasigroupOp op) :
    IsMoufangMagmaOp op ↔
      ∀ a : M, IsAutotopism op (leftShiftEquiv hQ a) (rightShiftEquiv hQ a)
          (rightShiftEquiv hQ a * leftShiftEquiv hQ a) ∧
        IsAutotopism op (leftShiftEquiv hQ a) (rightShiftEquiv hQ a)
          (leftShiftEquiv hQ a * rightShiftEquiv hQ a) := by
  constructor
  · rintro ⟨hM1, hM2⟩ a
    exact ⟨fun x y => hM1 a x y, fun x y => hM2 a x y⟩
  · intro h
    exact ⟨fun a x y => (h a).1 x y, fun a x y => (h a).2 x y⟩

/-- Lemma 29.7.11: if `(α, β, γ)` is an autotopism of a unital magma with `α e = e`,
then `β = γ` and `∀ x, β x = op (α x) (β e)`. -/
lemma autotopism_fix_e {op : M → M → M} {e : M} (hU : IsUnitalOp op e)
    {α β γ : Equiv.Perm M} (h : IsAutotopism op α β γ) (hαe : α e = e) :
    β = γ ∧ ∀ x : M, γ x = op (α x) (β e) := by
  have hβγ : β = γ := Equiv.ext fun x => by
    calc β x = op e (β x) := ((hU (β x)).2).symm
      _ = op (α e) (β x) := by rw [hαe]
      _ = γ (op e x) := h e x
      _ = γ x := by rw [(hU x).2]
  refine ⟨hβγ, fun x => ?_⟩
  calc γ x = γ (op x e) := by rw [(hU x).1]
    _ = op (α x) (β e) := (h x e).symm

/-- Proposition 29.7.12: characterizations of pseudo-automorphisms of a loop. -/
theorem pseudoAut_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    (α : Equiv.Perm M) (hαe : α e = e) :
    List.TFAE [
      ∃ β γ : Equiv.Perm M, IsAutotopism op α β γ,
      ∃ β : Equiv.Perm M, IsAutotopism op α β β,
      ∃ c : M, IsAutotopism op α (rightShiftEquiv hL.2 c * α) (rightShiftEquiv hL.2 c * α)
    ] := by
  tfae_have 1 → 3 := by
    rintro ⟨β, γ, h⟩
    obtain ⟨rfl, hγ⟩ := autotopism_fix_e hL.1 h hαe
    refine ⟨β e, ?_⟩
    have hβeq : β = rightShiftEquiv hL.2 (β e) * α := Equiv.ext hγ
    rwa [← hβeq]
  tfae_have 3 → 2 := fun ⟨c, hc⟩ => ⟨rightShiftEquiv hL.2 c * α, hc⟩
  tfae_have 2 → 1 := fun ⟨β, hβ⟩ => ⟨β, β, hβ⟩
  tfae_finish

/-- A permutation `α` of a unital magma `(M, op, e)` is a pseudo-automorphism if `α e = e`
and `(α, β, γ)` is an autotopism for some `β, γ` (Def 29.7.13). -/
def IsPseudoAut (op : M → M → M) (e : M) (α : Equiv.Perm M) : Prop :=
  α e = e ∧ ∃ β γ : Equiv.Perm M, IsAutotopism op α β γ

/-- A permutation `α` of a loop `(M, op, e)` is a pseudo-automorphism with companion `c` if
`α e = e` and `(α, R_c α, R_c α)` is an autotopism (Def 29.7.13). -/
def IsPseudoAutWithCompanion {op : M → M → M} (e : M) (hQ : IsQuasigroupOp op)
    (α : Equiv.Perm M) (c : M) : Prop :=
  α e = e ∧ IsAutotopism op α (rightShiftEquiv hQ c * α) (rightShiftEquiv hQ c * α)

/-- Corollary 29.7.14: a permutation of a loop is a pseudo-automorphism iff it is a
pseudo-automorphism with some companion `c`. -/
theorem isPseudoAut_iff_exists_companion {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    (α : Equiv.Perm M) :
    IsPseudoAut op e α ↔ ∃ c : M, IsPseudoAutWithCompanion e hL.2 α c := by
  constructor
  · rintro ⟨hαe, h⟩
    rcases ((pseudoAut_tfae hL α hαe).out 1 3).mp h with ⟨c, hc⟩
    exact ⟨c, hαe, hc⟩
  · rintro ⟨c, hαe, hc⟩
    exact ⟨hαe, rightShiftEquiv hL.2 c * α, rightShiftEquiv hL.2 c * α, hc⟩

/-- Corollary 29.7.15: the set of pseudo-automorphisms of a loop is a subgroup of
`Equiv.Perm M`. -/
def pseudoAutSubgroup (op : M → M → M) (e : M) : Subgroup (Equiv.Perm M) where
  carrier := {α | IsPseudoAut op e α}
  mul_mem' := by
    rintro α₁ α₂ ⟨h1e, β₁, γ₁, h1⟩ ⟨h2e, β₂, γ₂, h2⟩
    exact ⟨by simp [h2e, h1e], β₁ * β₂, γ₁ * γ₂, h1.mul h2⟩
  one_mem' := ⟨rfl, 1, 1, fun _ _ => rfl⟩
  inv_mem' := by
    rintro α ⟨hαe, β, γ, h⟩
    exact ⟨(Equiv.Perm.eq_inv_iff_eq.mpr hαe).symm, β⁻¹, γ⁻¹, h.inv⟩

/-- A function `α : M → M` is a semi-endomorphism of `(M, op, e)` if `α e = e` and
`α(x · (y · x)) = α(x) · (α(y) · α(x))` for all `x, y` (Def 29.7.17). -/
def IsSemiEndo (op : M → M → M) (e : M) (α : M → M) : Prop :=
  α e = e ∧ ∀ x y : M, α (op x (op y x)) = op (α x) (op (α y) (α x))

/-- A permutation `α` is a semi-automorphism if it is a semi-endomorphism (Def 29.7.17). -/
def IsSemiAut (op : M → M → M) (e : M) (α : Equiv.Perm M) : Prop :=
  IsSemiEndo op e α

/-- Example 29.7.18: in a flexible inversive loop, the inversion `x ↦ x⁻¹` is a
semi-automorphism. -/
theorem twoSidedInvEquiv_isSemiAut {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    (hF : IsFlexibleOp op) (hInv : IsInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) :
    IsSemiAut op e (twoSidedInvEquiv hUI) := by
  rcases hInv.isReversiveOp hL with ⟨hUI', hrev⟩
  have heq : ∀ x, twoSidedInv hUI x = twoSidedInv hUI' x := fun x =>
    twoSidedInv_unique hUI' (twoSidedInv_mul hUI x) (mul_twoSidedInv hUI x)
  refine ⟨twoSidedInv_e hL.1 hUI, fun x y => ?_⟩
  change twoSidedInv hUI (op x (op y x)) =
    op (twoSidedInv hUI x) (op (twoSidedInv hUI y) (twoSidedInv hUI x))
  simp only [heq]
  rw [hrev x (op y x), hrev y x, hF]

/-- Proposition 29.7.19 (ℕ-part): a semi-endomorphism of a unital magma preserves
`ℕ`-power sequences. -/
theorem IsSemiEndo.map_natPower {op : M → M → M} {e : M} (hU : IsUnitalOp op e)
    {α : M → M} (hα : IsSemiEndo op e α) {p q : ℕ → M}
    (hp : ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m))
    (hq : ∀ n m : ℕ, 0 < n → 0 < m → op (q n) (q m) = q (n + m))
    (h1 : α (p 1) = q 1) : ∀ n : ℕ, 0 < n → α (p n) = q n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · exact h1
    · rcases k with _ | k
      · calc α (p 2) = α (op (p 1) (op e (p 1))) := by
              rw [(hU (p 1)).2, hp 1 1 Nat.one_pos Nat.one_pos]
          _ = op (α (p 1)) (op (α e) (α (p 1))) := hα.2 (p 1) e
          _ = op (q 1) (q 1) := by rw [hα.1, (hU _).2, h1]
          _ = q 2 := hq 1 1 Nat.one_pos Nat.one_pos
      · have hstep : p (k + 3) = op (p 1) (op (p (k + 1)) (p 1)) := by
          rw [hp (k + 1) 1 (by omega) Nat.one_pos, hp 1 (k + 1 + 1) Nat.one_pos (by omega)]
          congr 1; omega
        calc α (p (k + 3)) = α (op (p 1) (op (p (k + 1)) (p 1))) := by rw [hstep]
          _ = op (α (p 1)) (op (α (p (k + 1))) (α (p 1))) := hα.2 (p 1) (p (k + 1))
          _ = op (q 1) (op (q (k + 1)) (q 1)) := by
              rw [h1, ih (k + 1) (by omega) (by omega)]
          _ = q (k + 3) := by
              rw [hq (k + 1) 1 (by omega) Nat.one_pos, hq 1 (k + 1 + 1) Nat.one_pos (by omega)]
              congr 1; omega

/-- Proposition 29.7.19 (ℤ-part): a semi-endomorphism of a loop preserves `ℤ`-power sequences. -/
theorem IsSemiEndo.map_intPower {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {α : M → M} (hα : IsSemiEndo op e α) {p q : ℤ → M}
    (hp : ∀ n m : ℤ, op (p n) (p m) = p (n + m))
    (hq : ∀ n m : ℤ, op (q n) (q m) = q (n + m))
    (h1 : α (p 1) = q 1) : ∀ n : ℤ, α (p n) = q n := by
  have hnat : ∀ k : ℕ, 0 < k → α (p (k : ℤ)) = q (k : ℤ) :=
    hα.map_natPower hL.1 (p := fun k : ℕ => p (k : ℤ)) (q := fun k : ℕ => q (k : ℤ))
      (fun a b _ _ => by rw [hp, ← Int.natCast_add])
      (fun a b _ _ => by rw [hq, ← Int.natCast_add]) h1
  have hneg1 : α (p (-1)) = q (-1) := by
    have hmul : op (α (p 1)) (op (α (p (-1))) (α (p 1))) = op (α (p 1)) e := by
      rw [← hα.2 (p 1) (p (-1)), hp (-1) 1, neg_add_cancel, hp 1 0, add_zero, (hL.1 _).1]
    have hmul' : op (α (p (-1))) (α (p 1)) = e := (hL.2 (α (p 1)) _).1.unique hmul rfl
    have hqmul : op (q (-1)) (q 1) = e := by
      rw [hq, neg_add_cancel, intPower_zero_eq_e hL hq]
    rw [h1] at hmul'
    exact (hL.2 (q 1) e).2.unique hmul' hqmul
  have hneg : ∀ k : ℕ, 0 < k → α (p (-(k : ℤ))) = q (-(k : ℤ)) :=
    hα.map_natPower hL.1 (p := fun k : ℕ => p (-(k : ℤ))) (q := fun k : ℕ => q (-(k : ℤ)))
      (fun a b _ _ => by rw [hp]; congr 1; omega)
      (fun a b _ _ => by rw [hq]; congr 1; omega) hneg1
  intro n
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rcases k with _ | k
    · simp only [Nat.cast_zero]
      rw [intPower_zero_eq_e hL hp, intPower_zero_eq_e hL hq, hα.1]
    · exact hnat (k + 1) (Nat.succ_pos k)
  · rcases k with _ | k
    · simp only [Nat.cast_zero, neg_zero]
      rw [intPower_zero_eq_e hL hp, intPower_zero_eq_e hL hq, hα.1]
    · exact hneg (k + 1) (Nat.succ_pos k)

/-- Theorem 29.7.20: every pseudo-automorphism of a Moufang loop is a semi-automorphism. -/
theorem IsPseudoAut.isSemiAut_of_isMoufangOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) {α : Equiv.Perm M}
    (hPA : IsPseudoAut op e α) : IsSemiAut op e α := by
  have hB : IsBolOp op := ((moufang_loop_tfae hL).out 1 8).mp hM
  rcases (isPseudoAut_iff_exists_companion hL α).mp hPA with ⟨c, hαe, hauto⟩
  refine ⟨hαe, fun x y => ?_⟩
  have h1 : op (α (op x (op y x))) c = op (op (α x) (op (α y) (α x))) c := by
    calc op (α (op x (op y x))) c
        = (rightShiftEquiv hL.2 c * α) (op x (op y x)) := rfl
      _ = op (α x) ((rightShiftEquiv hL.2 c * α) (op y x)) := (hauto x (op y x)).symm
      _ = op (α x) (op (α y) ((rightShiftEquiv hL.2 c * α) x)) := by rw [← hauto y x]
      _ = op (α x) (op (α y) (op (α x) c)) := rfl
      _ = op (op (α x) (op (α y) (α x))) c := hB.1 (α x) (α y) c
  exact (hL.2 c _).2.unique h1 rfl

/-- Theorem 29.7.21: every inner mapping of a Moufang loop is a pseudo-automorphism and a
semi-automorphism. -/
theorem innerMapping_isPseudoAut_and_isSemiAut {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) {α : Equiv.Perm M}
    (hα : α ∈ innerMappingSubgroup hL) :
    IsPseudoAut op e α ∧ IsSemiAut op e α := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1
      (Or.inl ((isInversiveOp_iff_left_and_right hL.1).mp hInv).1))
  have hM2 : IsMoufangOp2 op := (isMoufangOp_iff_isMoufangOp2 hL.1).mp hM
  -- Every element of `multGroup hL.2` is the first component of some autotopism.
  have hfirst : ∀ t ∈ multGroup hL.2, ∃ β γ : Equiv.Perm M, IsAutotopism op t β γ := by
    intro t ht
    induction ht using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨rightShiftEquiv hL.2 a, rightShiftEquiv hL.2 a * leftShiftEquiv hL.2 a,
          ((isMoufangMagmaOp_iff_shift_autotopism hL.2).mp ⟨hM, hM2⟩ a).1⟩
      · have hauto := ((isMoufangMagmaOp_iff_shift_autotopism hL.2).mp ⟨hM, hM2⟩ a).1
        exact ⟨_, _, hauto.inversive_derived hL.1 hInv hUI⟩
    | one => exact ⟨1, 1, fun _ _ => rfl⟩
    | mul _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨β₁, γ₁, h1⟩; rcases ih2 with ⟨β₂, γ₂, h2⟩
      exact ⟨β₁ * β₂, γ₁ * γ₂, h1.mul h2⟩
    | inv _ _ ih =>
      rcases ih with ⟨β, γ, h⟩
      exact ⟨β⁻¹, γ⁻¹, h.inv⟩
  have hPA : IsPseudoAut op e α := ⟨hα.2, hfirst α hα.1⟩
  exact ⟨hPA, hPA.isSemiAut_of_isMoufangOp hL hM⟩

/-- Conjugation `T_a : x ↦ a⁻¹ · (x · a)` in a Moufang (or uniquely invertible) loop. -/
noncomputable def loopConj {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    (hUI : IsUniquelyInvertibleOp op e) (a : M) : Equiv.Perm M :=
  leftShiftEquiv hL.2 (twoSidedInv hUI a) * rightShiftEquiv hL.2 a

/-- Theorem 29.7.22: for every element `a` of a Moufang loop, conjugation `T_a` is a
pseudo-automorphism with companion `c = (a⁻¹ · a⁻¹) · a⁻¹`. -/
theorem loopConj_isPseudoAutWithCompanion {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e) (a : M) :
    IsPseudoAutWithCompanion e hL.2 (loopConj hL hUI a)
      (op (op (twoSidedInv hUI a) (twoSidedInv hUI a)) (twoSidedInv hUI a)) := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hM2 : IsMoufangOp2 op := (isMoufangOp_iff_isMoufangOp2 hL.1).mp hM
  let a' := twoSidedInv hUI a
  have hauto1 := ((isMoufangMagmaOp_iff_shift_autotopism hL.2).mp ⟨hM, hM2⟩ a').1
  have hauto2 := (((isMoufangMagmaOp_iff_shift_autotopism hL.2).mp ⟨hM, hM2⟩ a).1).inversive_derived
    hL.1 hInv hUI
  have hcomp := hauto1.mul hauto2
  have hTe : loopConj hL hUI a e = e := by
    change op a' (op e a) = e
    rw [(hL.1 a).2, twoSidedInv_mul hUI a]
  obtain ⟨hβγ, hγ⟩ := autotopism_fix_e hL.1 hcomp hTe
  have hc : (rightShiftEquiv hL.2 a' * (twoSidedInvEquiv hUI *
      (rightShiftEquiv hL.2 a * leftShiftEquiv hL.2 a) * twoSidedInvEquiv hUI)) e =
      op (op a' a') a' := by
    change op (twoSidedInv hUI (op (op a (twoSidedInv hUI e)) a)) a' = op (op a' a') a'
    rw [twoSidedInv_e hL.1 hUI, (hL.1 a).1]
    rcases hInv.isReversiveOp hL with ⟨hUI', hrev⟩
    have heq : ∀ x, twoSidedInv hUI x = twoSidedInv hUI' x := fun x =>
      twoSidedInv_unique hUI' (twoSidedInv_mul hUI x) (mul_twoSidedInv hUI x)
    congr 1
    rw [heq (op a a), hrev a a, ← heq a]
  refine ⟨hTe, ?_⟩
  have hβeq : rightShiftEquiv hL.2 a' * (twoSidedInvEquiv hUI *
      (rightShiftEquiv hL.2 a * leftShiftEquiv hL.2 a) * twoSidedInvEquiv hUI) =
      rightShiftEquiv hL.2 (op (op a' a') a') * loopConj hL hUI a := by
    rw [← hc]
    exact Equiv.ext (fun x => (congrArg (fun f : Equiv.Perm M => f x) hβγ).trans (hγ x))
  rw [← hβγ, hβeq] at hcomp
  exact hcomp

/-- Corollary 29.7.23: if `a` has cube `e` (e.g. order 3) in a Moufang loop, then conjugation
`T_a` is an automorphism. -/
theorem loopConj_isAut_of_cube_eq_e {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e) {a : M}
    (ha3 : op (op a a) a = e) :
    ∀ x y : M, op (loopConj hL hUI a x) (loopConj hL hUI a y) =
      loopConj hL hUI a (op x y) := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  rcases hInv.isReversiveOp hL with ⟨hUI', hrev⟩
  have heq : ∀ x, twoSidedInv hUI x = twoSidedInv hUI' x := fun x =>
    twoSidedInv_unique hUI' (twoSidedInv_mul hUI x) (mul_twoSidedInv hUI x)
  have hc : op (op (twoSidedInv hUI a) (twoSidedInv hUI a)) (twoSidedInv hUI a) = e := by
    have h1 : twoSidedInv hUI (op (op a a) a) =
        op (twoSidedInv hUI a) (op (twoSidedInv hUI a) (twoSidedInv hUI a)) := by
      simp only [heq]; rw [hrev (op a a) a, hrev a a]
    have hF : IsFlexibleOp op := isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hL.1 (Or.inl hM)
    rw [hF.isMonoAssocOp (twoSidedInv hUI a), ← h1, ha3, twoSidedInv_e hL.1 hUI]
  have hauto := (loopConj_isPseudoAutWithCompanion hL hM hUI a).2
  rw [hc] at hauto
  intro x y
  have := hauto x y
  change op (loopConj hL hUI a x) (op (loopConj hL hUI a y) e) =
    op (loopConj hL hUI a (op x y)) e at this
  simpa [(hL.1 _).1] using this

/-- Lemma 29.7.24: if `α` is a semi-endomorphism of an invertible loop and `α x = x`,
then `α x⁻¹ = x⁻¹`. -/
lemma IsSemiEndo.map_inv_of_fix {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hUI : IsUniquelyInvertibleOp op e) {α : M → M}
    (hα : IsSemiEndo op e α) {x : M} (hx : α x = x) :
    α (twoSidedInv hUI x) = twoSidedInv hUI x := by
  have h1 : op x (op (α (twoSidedInv hUI x)) x) = op x e := by
    calc op x (op (α (twoSidedInv hUI x)) x)
        = op (α x) (op (α (twoSidedInv hUI x)) (α x)) := by rw [hx]
      _ = α (op x (op (twoSidedInv hUI x) x)) := (hα.2 x (twoSidedInv hUI x)).symm
      _ = α x := by rw [twoSidedInv_mul hUI x, (hL.1 x).1]
      _ = x := hx
      _ = op x e := ((hL.1 x).1).symm
  have h2 : op (α (twoSidedInv hUI x)) x = e := (hL.2 x _).1.unique h1 rfl
  exact (hL.2 x e).2.unique h2 (twoSidedInv_mul hUI x)

/-- Proposition 29.7.25: shift commutator identities in a Moufang loop. -/
theorem moufang_shift_commutator {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e) (x y : M) :
    (leftShiftEquiv hL.2 (op x y))⁻¹ * leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 y =
      rightShiftEquiv hL.2 x * (leftShiftEquiv hL.2 y)⁻¹ * (rightShiftEquiv hL.2 x)⁻¹ *
        leftShiftEquiv hL.2 y ∧
    (rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y =
      leftShiftEquiv hL.2 x * (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹ *
        rightShiftEquiv hL.2 y ∧
    (rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y =
      leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 (op (twoSidedInv hUI x) y) *
        (leftShiftEquiv hL.2 y)⁻¹ := by
  have hM2 : IsMoufangOp2 op := (isMoufangOp_iff_isMoufangOp2 hL.1).mp hM
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have h1 : ∀ u v : M,
      (leftShiftEquiv hL.2 (op u v))⁻¹ * leftShiftEquiv hL.2 u * leftShiftEquiv hL.2 v =
        rightShiftEquiv hL.2 u * (leftShiftEquiv hL.2 v)⁻¹ * (rightShiftEquiv hL.2 u)⁻¹ *
          leftShiftEquiv hL.2 v := by
    intro u v
    have hmul : leftShiftEquiv hL.2 (op u v) * rightShiftEquiv hL.2 u =
        leftShiftEquiv hL.2 u * rightShiftEquiv hL.2 u * leftShiftEquiv hL.2 v :=
      Equiv.ext fun z => hM2 u v z
    calc (leftShiftEquiv hL.2 (op u v))⁻¹ * leftShiftEquiv hL.2 u * leftShiftEquiv hL.2 v
        = (leftShiftEquiv hL.2 (op u v))⁻¹ *
            ((leftShiftEquiv hL.2 u * rightShiftEquiv hL.2 u * leftShiftEquiv hL.2 v) *
              (leftShiftEquiv hL.2 v)⁻¹ * (rightShiftEquiv hL.2 u)⁻¹) *
            leftShiftEquiv hL.2 v := by group
      _ = (leftShiftEquiv hL.2 (op u v))⁻¹ *
            (leftShiftEquiv hL.2 (op u v) * rightShiftEquiv hL.2 u *
              (leftShiftEquiv hL.2 v)⁻¹ * (rightShiftEquiv hL.2 u)⁻¹) *
            leftShiftEquiv hL.2 v := by rw [← hmul]
      _ = rightShiftEquiv hL.2 u * (leftShiftEquiv hL.2 v)⁻¹ * (rightShiftEquiv hL.2 u)⁻¹ *
            leftShiftEquiv hL.2 v := by group
  have h2 : (rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y =
      leftShiftEquiv hL.2 x * (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹ *
        rightShiftEquiv hL.2 y := by
    have hmul : rightShiftEquiv hL.2 (op y x) * leftShiftEquiv hL.2 x =
        rightShiftEquiv hL.2 x * leftShiftEquiv hL.2 x * rightShiftEquiv hL.2 y :=
      Equiv.ext fun z => hM x z y
    calc (rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y
        = (rightShiftEquiv hL.2 (op y x))⁻¹ *
            ((rightShiftEquiv hL.2 x * leftShiftEquiv hL.2 x * rightShiftEquiv hL.2 y) *
              (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹) *
            rightShiftEquiv hL.2 y := by group
      _ = (rightShiftEquiv hL.2 (op y x))⁻¹ *
            (rightShiftEquiv hL.2 (op y x) * leftShiftEquiv hL.2 x *
              (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹) *
            rightShiftEquiv hL.2 y := by rw [← hmul]
      _ = leftShiftEquiv hL.2 x * (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹ *
            rightShiftEquiv hL.2 y := by group
  have hL_inv : ∀ u, (leftShiftEquiv hL.2 u)⁻¹ = leftShiftEquiv hL.2 (twoSidedInv hUI u) := by
    intro u
    apply Equiv.ext; intro z
    apply (leftShiftEquiv hL.2 u).injective
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have h := leftInversive_twoSidedInv hL hLR.1 hUI (twoSidedInv hUI u) z
    rw [twoSidedInv_twoSidedInv hUI u] at h
    exact h.symm
  have hR_inv : ∀ u, (rightShiftEquiv hL.2 u)⁻¹ = rightShiftEquiv hL.2 (twoSidedInv hUI u) := by
    intro u
    apply Equiv.ext; intro z
    apply (rightShiftEquiv hL.2 u).injective
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have h := rightInversive_twoSidedInv hL hLR.2 hUI (twoSidedInv hUI u) z
    rw [twoSidedInv_twoSidedInv hUI u] at h
    exact h.symm
  have h3 : (rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y =
      leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 (op (twoSidedInv hUI x) y) *
        (leftShiftEquiv hL.2 y)⁻¹ := by
    rcases hInv.isReversiveOp hL with ⟨hUI', hrev⟩
    have heq : ∀ u, twoSidedInv hUI u = twoSidedInv hUI' u := fun u =>
      twoSidedInv_unique hUI' (twoSidedInv_mul hUI u) (mul_twoSidedInv hUI u)
    have hinv_yx : twoSidedInv hUI (op (twoSidedInv hUI y) x) = op (twoSidedInv hUI x) y := by
      rw [heq, hrev, ← heq, ← heq, twoSidedInv_twoSidedInv hUI y]
    have hsub := h1 (twoSidedInv hUI y) x
    have hRy_inv : (rightShiftEquiv hL.2 (twoSidedInv hUI y))⁻¹ = rightShiftEquiv hL.2 y := by
      rw [hR_inv, twoSidedInv_twoSidedInv hUI y]
    calc (rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y
        = leftShiftEquiv hL.2 x * (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹ *
            rightShiftEquiv hL.2 y := h2
      _ = leftShiftEquiv hL.2 x *
            (rightShiftEquiv hL.2 (twoSidedInv hUI y) * (leftShiftEquiv hL.2 x)⁻¹ *
              (rightShiftEquiv hL.2 (twoSidedInv hUI y))⁻¹ * leftShiftEquiv hL.2 x) *
            (leftShiftEquiv hL.2 x)⁻¹ := by
            rw [hR_inv y, hRy_inv]; group
      _ = leftShiftEquiv hL.2 x *
            ((leftShiftEquiv hL.2 (op (twoSidedInv hUI y) x))⁻¹ *
              leftShiftEquiv hL.2 (twoSidedInv hUI y) * leftShiftEquiv hL.2 x) *
            (leftShiftEquiv hL.2 x)⁻¹ := by rw [← hsub]
      _ = leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 (op (twoSidedInv hUI x) y) *
            (leftShiftEquiv hL.2 y)⁻¹ := by
            rw [hL_inv (op (twoSidedInv hUI y) x), hinv_yx, ← hL_inv y]; group
  exact ⟨h1 x y, h2, h3⟩

/-- Lemma 29.7.27: in a Moufang loop, `(x · y) · z = x · (y · z)` implies
`(x · y) · z⁻¹ = x · (y · z⁻¹)`. -/
lemma moufang_assoc_inv_right {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e)
    {x y z : M} (h : op (op x y) z = op x (op y z)) :
    op (op x y) (twoSidedInv hUI z) = op x (op y (twoSidedInv hUI z)) := by
  let α : Equiv.Perm M :=
    (leftShiftEquiv hL.2 (op x y))⁻¹ * leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 y
  have hα_mem : α ∈ innerMappingSubgroup hL := by
    refine ⟨?_, ?_⟩
    · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ ?_) ?_) ?_
      · exact Subgroup.subset_closure (Or.inl ⟨op x y, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
      · exact Subgroup.subset_closure (Or.inl ⟨y, rfl⟩)
    · apply (leftShiftEquiv hL.2 (op x y)).injective
      simp only [α, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      change op x (op y e) = op (op x y) e
      rw [(hL.1 y).1, (hL.1 _).1]
  have hsemi : IsSemiAut op e α := (innerMapping_isPseudoAut_and_isSemiAut hL hM hα_mem).2
  have hfix : α z = z := by
    apply (leftShiftEquiv hL.2 (op x y)).injective
    simp only [α, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact h.symm
  have hfix' : α (twoSidedInv hUI z) = twoSidedInv hUI z :=
    hsemi.map_inv_of_fix hL hUI hfix
  have h2 := congrArg (leftShiftEquiv hL.2 (op x y)) hfix'
  simp only [α, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h2
  exact h2.symm

/-- Lemma 29.7.28: in a Moufang loop, `(x · y) · z = x · (y · z)` implies
`(y · z) · x⁻¹ = y · (z · x⁻¹)`. -/
lemma moufang_assoc_cycle_inv {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e)
    {x y z : M} (h : op (op x y) z = op x (op y z)) :
    op (op y z) (twoSidedInv hUI x) = op y (op z (twoSidedInv hUI x)) := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hcomm := (moufang_shift_commutator hL hM hUI x y).1
  have hz : ((leftShiftEquiv hL.2 (op x y))⁻¹ * leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 y) z =
      z := by
    apply (leftShiftEquiv hL.2 (op x y)).injective
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    exact h.symm
  rw [hcomm] at hz
  have hL_inv : ∀ u, (leftShiftEquiv hL.2 u)⁻¹ = leftShiftEquiv hL.2 (twoSidedInv hUI u) := by
    intro u; apply Equiv.ext; intro w; apply (leftShiftEquiv hL.2 u).injective
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have h := leftInversive_twoSidedInv hL hLR.1 hUI (twoSidedInv hUI u) w
    rw [twoSidedInv_twoSidedInv hUI u] at h
    exact h.symm
  have hR_inv : ∀ u, (rightShiftEquiv hL.2 u)⁻¹ = rightShiftEquiv hL.2 (twoSidedInv hUI u) := by
    intro u; apply Equiv.ext; intro w; apply (rightShiftEquiv hL.2 u).injective
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have h := rightInversive_twoSidedInv hL hLR.2 hUI (twoSidedInv hUI u) w
    rw [twoSidedInv_twoSidedInv hUI u] at h
    exact h.symm
  rw [hL_inv y, hR_inv x] at hz
  change op (op (twoSidedInv hUI y) (op (op y z) (twoSidedInv hUI x))) x = z at hz
  have h1 : op (twoSidedInv hUI y) (op (op y z) (twoSidedInv hUI x)) =
      op z (twoSidedInv hUI x) := by
    calc op (twoSidedInv hUI y) (op (op y z) (twoSidedInv hUI x))
        = op (op (op (twoSidedInv hUI y) (op (op y z) (twoSidedInv hUI x))) x)
            (twoSidedInv hUI x) := (rightInversive_twoSidedInv hL hLR.2 hUI x _).symm
      _ = op z (twoSidedInv hUI x) := by rw [hz]
  calc op (op y z) (twoSidedInv hUI x)
      = op y (op (twoSidedInv hUI y) (op (op y z) (twoSidedInv hUI x))) := by
          simpa [twoSidedInv_twoSidedInv hUI y] using
            (leftInversive_twoSidedInv hL hLR.1 hUI (twoSidedInv hUI y) _).symm
    _ = op y (op z (twoSidedInv hUI x)) := by rw [h1]

/-- Lemma 29.7.29: in a Moufang loop, `(x · y) · z = x · (y · z)` implies all 5 other
permutations of `(x, y, z)` also associate. -/
lemma moufang_assoc_perms {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) {x y z : M}
    (h : op (op x y) z = op x (op y z)) :
    op (op y z) x = op y (op z x) ∧
    op (op z x) y = op z (op x y) ∧
    op (op y x) z = op y (op x z) ∧
    op (op z y) x = op z (op y x) ∧
    op (op x z) y = op x (op z y) := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  rcases hInv.isReversiveOp hL with ⟨hUI, hrev⟩
  have hcycle : ∀ a b c : M, op (op a b) c = op a (op b c) → op (op b c) a = op b (op c a) := by
    intro a b c habc
    have h1 := moufang_assoc_cycle_inv hL hM hUI habc
    have h2 := moufang_assoc_inv_right hL hM hUI h1
    rwa [twoSidedInv_twoSidedInv hUI a] at h2
  have hswap : ∀ a b c : M, op (op a b) c = op a (op b c) → op (op b a) c = op b (op a c) := by
    intro a b c habc
    have h1 := moufang_assoc_cycle_inv hL hM hUI habc
    have h2 := moufang_assoc_cycle_inv hL hM hUI h1
    have h3 : op (op b a) (twoSidedInv hUI c) = op b (op a (twoSidedInv hUI c)) := by
      have h4 := congrArg (twoSidedInv hUI) h2
      rw [hrev, hrev, hrev, hrev, twoSidedInv_twoSidedInv hUI a,
        twoSidedInv_twoSidedInv hUI b] at h4
      exact h4.symm
    have h5 := moufang_assoc_inv_right hL hM hUI h3
    rwa [twoSidedInv_twoSidedInv hUI c] at h5
  have hyzx := hcycle x y z h
  have hzxy := hcycle y z x hyzx
  exact ⟨hyzx, hzxy, hswap x y z h, hswap y z x hyzx, hswap z x y hzxy⟩

/-- Lemma 29.7.30: if `(x · y) · z = x · (y · z)` in a Moufang loop, then
`(a · b) · c = a · (b · c)` for all `a, b, c ∈ {x, y, z}`. -/
lemma moufang_assoc_triple_set {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) {x y z : M}
    (h : op (op x y) z = op x (op y z)) {a b c : M}
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z) :
    op (op a b) c = op a (op b c) := by
  have hB : IsBolOp op := ((moufang_loop_tfae hL).out 1 8).mp hM
  have hAlt : IsAltOp op := hB.isAltOp hL.1
  have hF : IsFlexibleOp op := isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hL.1 (Or.inl hM)
  by_cases hab : a = b
  · subst hab; exact hAlt.1 a c
  · by_cases hbc : b = c
    · subst hbc; exact (hAlt.2 a b).symm
    · by_cases hac : a = c
      · subst hac; exact hF a b
      · have hp := moufang_assoc_perms hL hM h
        rcases ha with rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | exact (hab rfl).elim | exact (hbc rfl).elim | exact (hac rfl).elim
                | exact h | exact hp.1 | exact hp.2.1 | exact hp.2.2.1
                | exact hp.2.2.2.1 | exact hp.2.2.2.2

/-- Theorem 29.7.26: if `(x · y) · z = x · (y · z)` in a Moufang loop, then
`(a · b) · c = a · (b · c)` for all `a, b, c ∈ {x, y, z, x⁻¹, y⁻¹, z⁻¹}`. -/
theorem moufang_assoc_pm_triple {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e)
    {x y z : M} (h : op (op x y) z = op x (op y z)) {a b c : M}
    (ha : a = x ∨ a = y ∨ a = z ∨ a = twoSidedInv hUI x ∨ a = twoSidedInv hUI y ∨
      a = twoSidedInv hUI z)
    (hb : b = x ∨ b = y ∨ b = z ∨ b = twoSidedInv hUI x ∨ b = twoSidedInv hUI y ∨
      b = twoSidedInv hUI z)
    (hc : c = x ∨ c = y ∨ c = z ∨ c = twoSidedInv hUI x ∨ c = twoSidedInv hUI y ∨
      c = twoSidedInv hUI z) :
    op (op a b) c = op a (op b c) := by
  have hinv_r : ∀ u v w : M, op (op u v) w = op u (op v w) →
      op (op u v) (twoSidedInv hUI w) = op u (op v (twoSidedInv hUI w)) :=
    fun _ _ _ hu => moufang_assoc_inv_right hL hM hUI hu
  have hinv_m : ∀ u v w : M, op (op u v) w = op u (op v w) →
      op (op u (twoSidedInv hUI v)) w = op u (op (twoSidedInv hUI v) w) := by
    intro u v w hu
    have h1 := (moufang_assoc_perms hL hM hu).2.2.2.2
    have h2 := hinv_r u w v h1
    exact (moufang_assoc_perms hL hM h2).2.2.2.2
  have hinv_l : ∀ u v w : M, op (op u v) w = op u (op v w) →
      op (op (twoSidedInv hUI u) v) w = op (twoSidedInv hUI u) (op v w) := by
    intro u v w hu
    have h1 := (moufang_assoc_perms hL hM hu).1
    have h2 := hinv_r v w u h1
    exact (moufang_assoc_perms hL hM h2).2.1
  -- Reduce each of `a, b, c` to `{x, y, z}` by stripping `twoSidedInv` when present.
  have strip : ∀ u : M,
      (u = x ∨ u = y ∨ u = z ∨ u = twoSidedInv hUI x ∨ u = twoSidedInv hUI y ∨
        u = twoSidedInv hUI z) →
      ∃ u₀ : M, (u₀ = x ∨ u₀ = y ∨ u₀ = z) ∧ (u = u₀ ∨ u = twoSidedInv hUI u₀) := by
    rintro u (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨u, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨u, Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨u, Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨x, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨y, Or.inr (Or.inl rfl), Or.inr rfl⟩
    · exact ⟨z, Or.inr (Or.inr rfl), Or.inr rfl⟩
  rcases strip a ha with ⟨a₀, ha₀, rfl | rfl⟩ <;>
    rcases strip b hb with ⟨b₀, hb₀, rfl | rfl⟩ <;>
    rcases strip c hc with ⟨c₀, hc₀, rfl | rfl⟩
  · exact moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀
  · exact hinv_r _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀)
  · exact hinv_m _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀)
  · exact hinv_r _ _ _ (hinv_m _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀))
  · exact hinv_l _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀)
  · exact hinv_r _ _ _ (hinv_l _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀))
  · exact hinv_m _ _ _ (hinv_l _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀))
  · exact hinv_r _ _ _ (hinv_m _ _ _ (hinv_l _ _ _ (moufang_assoc_triple_set hL hM h ha₀ hb₀ hc₀)))

/-- Corollary 29.7.31: in a Moufang loop, `(a · b) · c = a · (b · c)` for all
`a, b, c ∈ {x, y, x⁻¹, y⁻¹}`. -/
theorem moufang_assoc_pm_pair {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e)
    (x y : M) {a b c : M}
    (ha : a = x ∨ a = y ∨ a = twoSidedInv hUI x ∨ a = twoSidedInv hUI y)
    (hb : b = x ∨ b = y ∨ b = twoSidedInv hUI x ∨ b = twoSidedInv hUI y)
    (hc : c = x ∨ c = y ∨ c = twoSidedInv hUI x ∨ c = twoSidedInv hUI y) :
    op (op a b) c = op a (op b c) := by
  have hF : IsFlexibleOp op := isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hL.1 (Or.inl hM)
  have lift : ∀ u : M, (u = x ∨ u = y ∨ u = twoSidedInv hUI x ∨ u = twoSidedInv hUI y) →
      (u = x ∨ u = y ∨ u = x ∨ u = twoSidedInv hUI x ∨ u = twoSidedInv hUI y ∨
        u = twoSidedInv hUI x) := by
    rintro u (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  exact moufang_assoc_pm_triple hL hM hUI (hF x y) (lift a ha) (lift b hb) (lift c hc)

end Autotopism

end Liner
