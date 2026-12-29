import LeanGeom.Liner.ProjectiveAutomorphisms.Profields
import Mathlib.GroupTheory.Perm.Basic

/-!
# Möbius Transformations of Profields (§25.2)

Formalization of Chapter 25, Section 25.2:
- `Procorps.mulInv`, `Procorps.addInv`, and Exercise 25.2.2 (`Procorps.mulInv_mul_eq`)
- `mobiusFun` and `IsMobius` (Def 25.2.1)
- `mobiusSubgroup` (Prop 25.2.3)
- `isMobius_eq_of_eq_zero_one_infty` (Thm 25.2.4)
- `existsUnique_isMobius_zero_one_infty` (Thm 25.2.5)
-/

namespace Liner

namespace Procorps

variable {F : Type u} [Procorps F]

lemma mul_left_cancel {a x y : F} (ha0 : a ≠ 0) (hai : a ≠ infty) (h : a * x = a * y) : x = y := by
  obtain ⟨b, _, hba⟩ := exists_mul_inv a
  calc x = 1 * x := (one_mul x).symm
    _ = (b * a) * x := by rw [hba]
    _ = b * (a * x) := (mul_assoc' b a x ha0 hai).symm
    _ = b * (a * y) := by rw [h]
    _ = (b * a) * y := mul_assoc' b a y ha0 hai
    _ = 1 * y := by rw [hba]
    _ = y := one_mul y

lemma mul_right_cancel {b x y : F} (hb0 : b ≠ 0) (hbi : b ≠ infty) (h : x * b = y * b) :
    x = y := by
  obtain ⟨a, hba, _⟩ := exists_mul_inv b
  calc x = x * 1 := (mul_one x).symm
    _ = x * (b * a) := by rw [hba]
    _ = (x * b) * a := mul_assoc' x b a hb0 hbi
    _ = (y * b) * a := by rw [h]
    _ = y * (b * a) := (mul_assoc' y b a hb0 hbi).symm
    _ = y * 1 := by rw [hba]
    _ = y := mul_one y

/-- The unique multiplicative inverse `x⁻¹` in a procorps. -/
noncomputable def mulInv (x : F) : F := Classical.choose (exists_mul_inv x)

lemma mul_mulInv (x : F) : x * mulInv x = 1 := (Classical.choose_spec (exists_mul_inv x)).1

lemma mulInv_mul (x : F) : mulInv x * x = 1 := (Classical.choose_spec (exists_mul_inv x)).2

lemma mulInv_unique {x y : F} (h1 : x * y = 1) (h2 : y * x = 1) : y = mulInv x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hyi : y = infty := by
      by_contra h
      exact zero_ne_one ((zero_mul h).symm.trans h1)
    have hmi : mulInv (0 : F) = infty := by
      by_contra h
      exact zero_ne_one ((zero_mul h).symm.trans (mul_mulInv 0))
    rw [hyi, hmi]
  · by_cases hxi : x = infty
    · subst hxi
      have hy0 : y = 0 := eq_zero_iff_mul_infty_eq_one.mpr (Or.inr h1)
      have hm0 : mulInv (infty : F) = 0 := eq_zero_iff_mul_infty_eq_one.mpr (Or.inr (mul_mulInv _))
      rw [hy0, hm0]
    · exact mul_left_cancel hx0 hxi (h1.trans (mul_mulInv x).symm)

lemma mulInv_zero : mulInv (0 : F) = infty :=
  (mulInv_unique zero_mul_infty infty_mul_zero).symm

lemma mulInv_infty : mulInv (infty : F) = 0 :=
  (mulInv_unique infty_mul_zero zero_mul_infty).symm

lemma mulInv_one : mulInv (1 : F) = 1 :=
  (mulInv_unique (mul_one 1) (mul_one 1)).symm

lemma mulInv_mulInv (x : F) : mulInv (mulInv x) = x :=
  (mulInv_unique (mulInv_mul x) (mul_mulInv x)).symm

lemma mulInv_ne_zero {x : F} (hx : x ≠ infty) : mulInv x ≠ 0 := by
  intro h
  have := mul_mulInv x
  rw [h, mul_zero hx] at this
  exact zero_ne_one this

lemma mulInv_ne_infty {x : F} (hx : x ≠ 0) : mulInv x ≠ infty := by
  intro h
  have := mul_mulInv x
  rw [h] at this
  exact hx (eq_zero_iff_mul_infty_eq_one.mpr (Or.inl this))

/-- Exercise 25.2.2: `(x * y)⁻¹ = y⁻¹ * x⁻¹` for all `x, y` in a procorps. -/
theorem mulInv_mul_eq (x y : F) : mulInv (x * y) = mulInv y * mulInv x := by
  symm
  by_cases hx0 : x = 0
  · subst hx0
    rw [mulInv_zero]
    by_cases hyi : y = infty
    · subst hyi; rw [zero_mul_infty, mulInv_infty, mulInv_one, zero_mul_infty]
    · rw [zero_mul hyi, mulInv_zero]
      by_cases hy0 : y = 0
      · subst hy0; rw [mulInv_zero, infty_mul_infty]
      · exact mul_infty (mulInv_ne_zero hyi) (mulInv_ne_infty hy0)
  · by_cases hxi : x = infty
    · subst hxi
      rw [mulInv_infty]
      by_cases hy0 : y = 0
      · subst hy0; rw [infty_mul_zero, mulInv_zero, mulInv_one, infty_mul_zero]
      · by_cases hyi : y = infty
        · subst hyi; rw [infty_mul_infty, mulInv_infty, zero_mul_zero]
        · rw [infty_mul hy0 hyi, mulInv_infty, mul_zero (mulInv_ne_infty hy0)]
    · by_cases hy0 : y = 0
      · subst hy0; rw [mul_zero hxi, mulInv_zero, infty_mul (mulInv_ne_zero hxi)
        (mulInv_ne_infty hx0)]
      · by_cases hyi : y = infty
        · subst hyi; rw [mul_infty hx0 hxi, mulInv_infty, zero_mul (mulInv_ne_infty hx0)]
        · apply mulInv_unique
          · calc (x * y) * (mulInv y * mulInv x)
                = ((x * y) * mulInv y) * mulInv x :=
                    mul_assoc' (x * y) (mulInv y) (mulInv x) (mulInv_ne_zero hyi)
                    (mulInv_ne_infty hy0)
              _ = (x * (y * mulInv y)) * mulInv x := by rw [← mul_assoc' x y (mulInv y) hy0 hyi]
              _ = (x * 1) * mulInv x := by rw [mul_mulInv]
              _ = x * mulInv x := by rw [mul_one]
              _ = 1 := mul_mulInv x
          · calc (mulInv y * mulInv x) * (x * y)
                = mulInv y * (mulInv x * (x * y)) :=
                    (mul_assoc' (mulInv y) (mulInv x) (x * y) (mulInv_ne_zero hxi)
                    (mulInv_ne_infty hx0)).symm
              _ = mulInv y * ((mulInv x * x) * y) := by rw [mul_assoc' (mulInv x) x y hx0 hxi]
              _ = mulInv y * (1 * y) := by rw [mulInv_mul]
              _ = mulInv y * y := by rw [one_mul]
              _ = 1 := mulInv_mul y

/-- The unique additive inverse `-x` in a procorps. -/
noncomputable def addInv (x : F) : F := Classical.choose (exists_add_inv x)

lemma add_addInv (x : F) : x + addInv x = 0 := (Classical.choose_spec (exists_add_inv x)).1

lemma addInv_add (x : F) : addInv x + x = 0 := (Classical.choose_spec (exists_add_inv x)).2

lemma addInv_unique {x y : F} (h : x + y = 0) : y = addInv x := by
  by_cases hxi : x = infty
  · subst hxi
    have hyi : y = infty := by
      by_contra hy
      exact zero_ne_infty (h.symm.trans (infty_add hy))
    have hmi : addInv (infty : F) = infty := by
      by_contra hm
      exact zero_ne_infty ((add_addInv infty).symm.trans (infty_add hm))
    rw [hyi, hmi]
  · exact add_left_cancel hxi (h.trans (add_addInv x).symm)

lemma addInv_zero : addInv (0 : F) = 0 := (addInv_unique (add_zero 0)).symm

lemma addInv_infty : addInv (infty : F) = infty := (addInv_unique infty_add_infty).symm

lemma addInv_addInv (x : F) : addInv (addInv x) = x := (addInv_unique (addInv_add x)).symm

lemma addInv_ne_infty {x : F} (hx : x ≠ infty) : addInv x ≠ infty := by
  intro h
  have := add_addInv x
  rw [h, add_infty hx] at this
  exact zero_ne_infty this.symm

lemma addInv_ne_zero {x : F} (hx0 : x ≠ 0) : addInv x ≠ 0 := by
  intro h
  have := add_addInv x
  rw [h, add_zero] at this
  exact hx0 this

lemma mul_addInv {a x : F} (ha0 : a ≠ 0) (hai : a ≠ infty) :
    a * addInv x = addInv (a * x) := by
  apply addInv_unique
  rw [← left_distrib' a x (addInv x) ha0 hai, add_addInv, mul_zero hai]

lemma addInv_mul {a x : F} (ha0 : a ≠ 0) (hai : a ≠ infty) :
    addInv x * a = addInv (x * a) := by
  apply addInv_unique
  rw [← right_distrib' x (addInv x) a ha0 hai, add_addInv, zero_mul hai]

end Procorps

section Mobius

variable {F : Type u} [Profield F]

/-- The Möbius formula `x ↦ a * (x + b) ^ (±1) + c` (Def 25.2.1), where `inv = false` is `+1`
and `inv = true` is `-1`. -/
noncomputable def mobiusFun (a b c : F) (inv : Bool) (x : F) : F :=
  a * (if inv then Procorps.mulInv (x + b) else x + b) + c

/-- A function `μ : F → F` on a profield is a Möbius transformation (Def 25.2.1) if it is
given by `mobiusFun a b c inv` for some `a ∈ F \ {0, ∞}`, `b, c ∈ F \ {∞}`, `inv : Bool`. -/
def IsMobius (μ : F → F) : Prop :=
  ∃ (a b c : F) (inv : Bool),
    a ≠ 0 ∧ a ≠ Procorps.infty ∧ b ≠ Procorps.infty ∧ c ≠ Procorps.infty ∧
    ∀ x : F, μ x = mobiusFun a b c inv x

lemma isMobius_id : IsMobius (id : F → F) := by
  refine ⟨1, 0, 0, false, Procorps.zero_ne_one.symm, Procorps.one_ne_infty,
    Procorps.zero_ne_infty, Procorps.zero_ne_infty, fun x => ?_⟩
  simp [mobiusFun, Procorps.add_zero, Procorps.one_mul]

/-- Explicit inverse of `mobiusFun a b c inv` (Prop 25.2.3, part 1). -/
lemma mobiusFun_left_inv {a b c : F} (ha0 : a ≠ 0) (hai : a ≠ Procorps.infty)
    (hb : b ≠ Procorps.infty) (hc : c ≠ Procorps.infty) (inv : Bool) (x : F) :
    mobiusFun (if inv then a else Procorps.mulInv a) (Procorps.addInv c) (Procorps.addInv b) inv
      (mobiusFun a b c inv x) = x := by
  have hmc : Procorps.addInv c ≠ Procorps.infty := Procorps.addInv_ne_infty hc
  have hmb : Procorps.addInv b ≠ Procorps.infty := Procorps.addInv_ne_infty hb
  have hainv0 : Procorps.mulInv a ≠ 0 := Procorps.mulInv_ne_zero hai
  have hainvi : Procorps.mulInv a ≠ Procorps.infty := Procorps.mulInv_ne_infty ha0
  cases inv with
  | false =>
    simp only [mobiusFun, Bool.false_eq_true, ↓reduceIte]
    rw [← Procorps.add_assoc' _ c (Procorps.addInv c) hc, Procorps.add_addInv, Procorps.add_zero,
      Procorps.mul_assoc' (Procorps.mulInv a) a (x + b) ha0 hai, Procorps.mulInv_mul,
      Procorps.one_mul, ← Procorps.add_assoc' x b (Procorps.addInv b) hb, Procorps.add_addInv,
      Procorps.add_zero]
  | true =>
    simp only [mobiusFun, ↓reduceIte]
    rw [← Procorps.add_assoc' _ c (Procorps.addInv c) hc, Procorps.add_addInv, Procorps.add_zero,
      Procorps.mulInv_mul_eq, Procorps.mulInv_mulInv,
      Profield.mul_comm (x + b) (Procorps.mulInv a),
      Procorps.mul_assoc' a (Procorps.mulInv a) (x + b) hainv0 hainvi, Procorps.mul_mulInv,
      Procorps.one_mul, ← Procorps.add_assoc' x b (Procorps.addInv b) hb, Procorps.add_addInv,
      Procorps.add_zero]

lemma mobiusFun_right_inv {a b c : F} (ha0 : a ≠ 0) (hai : a ≠ Procorps.infty)
    (hb : b ≠ Procorps.infty) (hc : c ≠ Procorps.infty) (inv : Bool) (y : F) :
    mobiusFun a b c inv
      (mobiusFun (if inv then a else Procorps.mulInv a) (Procorps.addInv c)
      (Procorps.addInv b) inv y) = y := by
  have hainv0 : Procorps.mulInv a ≠ 0 := Procorps.mulInv_ne_zero hai
  have hainvi : Procorps.mulInv a ≠ Procorps.infty := Procorps.mulInv_ne_infty ha0
  have h1 := mobiusFun_left_inv
    (a := if inv then a else Procorps.mulInv a)
    (b := Procorps.addInv c) (c := Procorps.addInv b)
    (by cases inv <;> assumption) (by cases inv <;> assumption)
    (Procorps.addInv_ne_infty hc) (Procorps.addInv_ne_infty hb) inv y
  cases inv with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Procorps.mulInv_mulInv,
      Procorps.addInv_addInv] at h1
    exact h1
  | true =>
    simp only [↓reduceIte, Procorps.addInv_addInv] at h1
    exact h1

/-- Every Möbius transformation is a bijection, packaged as an `Equiv.Perm F`. -/
noncomputable def IsMobius.toPerm {μ : F → F} (hμ : IsMobius μ) : Equiv.Perm F :=
  let a := Classical.choose hμ
  let b := Classical.choose (Classical.choose_spec hμ)
  let c := Classical.choose (Classical.choose_spec (Classical.choose_spec hμ))
  let inv :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hμ)))
  have hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hμ)))
  { toFun := μ
    invFun := mobiusFun (if inv then a else Procorps.mulInv a) (Procorps.addInv c)
      (Procorps.addInv b) inv
    left_inv := fun x => by
      rw [hspec.2.2.2.2 x]
      exact mobiusFun_left_inv hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 inv x
    right_inv := fun y => by
      rw [hspec.2.2.2.2]
      exact mobiusFun_right_inv hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 inv y }

lemma IsMobius.bijective {μ : F → F} (hμ : IsMobius μ) : Function.Bijective μ :=
  hμ.toPerm.bijective

lemma IsMobius.inv_perm {μ : Equiv.Perm F} (hμ : IsMobius (μ : F → F)) :
    IsMobius ((μ⁻¹ : Equiv.Perm F) : F → F) := by
  obtain ⟨a, b, c, inv, ha0, hai, hb, hc, hfun⟩ := hμ
  refine ⟨if inv then a else Procorps.mulInv a, Procorps.addInv c, Procorps.addInv b, inv,
    by cases inv <;> simp [ha0, Procorps.mulInv_ne_zero hai],
    by cases inv <;> simp [hai, Procorps.mulInv_ne_infty ha0],
    Procorps.addInv_ne_infty hc, Procorps.addInv_ne_infty hb, fun y => ?_⟩
  apply μ.injective
  change μ (μ.symm y) = _
  rw [μ.apply_symm_apply, hfun]
  exact (mobiusFun_right_inv ha0 hai hb hc inv y).symm

/-- Proposition 25.2.3 (composition): Composition of two Möbius transformations is Möbius. -/
lemma IsMobius.comp {μ η : F → F} (hμ : IsMobius μ) (hη : IsMobius η) :
    IsMobius (μ ∘ η) := by
  obtain ⟨a, b, c, s, ha0, hai, hb, hc, hμf⟩ := hμ
  obtain ⟨α, β, γ, σ, hα0, hαi, hβ, hγ, hηf⟩ := hη
  cases s with
  | false =>
    -- `s = +1`: `a * (α * (x + β)^σ + γ + b) + c = (a * α) * (x + β)^σ + (a * (γ + b) + c)`
    have hγb : γ + b ≠ Procorps.infty := Procorps.add_ne_infty hγ hb
    refine ⟨a * α, β, a * (γ + b) + c, σ,
      fun h => by
        have := congrArg (Procorps.mulInv a * ·) h
        rw [Procorps.mul_assoc' (Procorps.mulInv a) a α ha0 hai, Procorps.mulInv_mul,
          Procorps.one_mul, Procorps.mul_zero (Procorps.mulInv_ne_infty ha0)] at this
        exact hα0 this,
      Procorps.mul_ne_infty hai hαi, hβ,
      Procorps.add_ne_infty (Procorps.mul_ne_infty hai hγb) hc, fun x => ?_⟩
    simp only [Function.comp_apply, hμf, hηf, mobiusFun, Bool.false_eq_true, ↓reduceIte]
    rw [← Procorps.add_assoc' _ γ b hγ, Procorps.left_distrib' a _ (γ + b) ha0 hai,
      Procorps.mul_assoc' a α _ hα0 hαi,
      ← Procorps.add_assoc' _ (a * (γ + b)) c (Procorps.mul_ne_infty hai hγb)]
  | true =>
    cases σ with
    | false =>
      -- `s = -1, σ = +1`:
      -- `a * (α * (x + β) + γ + b)⁻¹ + c = (a * α⁻¹) * (x + (β + α⁻¹ * (γ + b)))⁻¹ + c`
      have hαinv0 : Procorps.mulInv α ≠ 0 := Procorps.mulInv_ne_zero hαi
      have hαinvi : Procorps.mulInv α ≠ Procorps.infty := Procorps.mulInv_ne_infty hα0
      have hγb : γ + b ≠ Procorps.infty := Procorps.add_ne_infty hγ hb
      have hαinvγb : Procorps.mulInv α * (γ + b) ≠ Procorps.infty :=
        Procorps.mul_ne_infty hαinvi hγb
      refine ⟨a * Procorps.mulInv α, β + Procorps.mulInv α * (γ + b), c, true,
        fun h => by
          have := congrArg (· * α) h
          rw [← Procorps.mul_assoc' a (Procorps.mulInv α) α hαinv0 hαinvi, Procorps.mulInv_mul,
            Procorps.mul_one, Procorps.zero_mul hαi] at this
          exact ha0 this,
        Procorps.mul_ne_infty hai hαinvi, Procorps.add_ne_infty hβ hαinvγb, hc, fun x => ?_⟩
      simp only [Function.comp_apply, hμf, hηf, mobiusFun, Bool.false_eq_true, ↓reduceIte]
      have hinner : α * (x + β) + γ + b = α * (x + (β + Procorps.mulInv α * (γ + b))) := by
        rw [← Procorps.add_assoc' (α * (x + β)) γ b hγ,
          Procorps.add_assoc' x β (Procorps.mulInv α * (γ + b)) hβ,
          Procorps.left_distrib' α (x + β) (Procorps.mulInv α * (γ + b)) hα0 hαi,
          Procorps.mul_assoc' α (Procorps.mulInv α) (γ + b) hαinv0 hαinvi,
          Procorps.mul_mulInv, Procorps.one_mul]
      rw [hinner, Procorps.mulInv_mul_eq, Profield.mul_comm _ (Procorps.mulInv α),
        Procorps.mul_assoc' a (Procorps.mulInv α) _ hαinv0 hαinvi]
    | true =>
      -- `s = -1, σ = -1`
      by_cases hγb0 : γ + b = 0
      · -- `γ + b = 0`: `a * (α * (x + β)⁻¹)⁻¹ + c = (a * α⁻¹) * (x + β) + c`
        have hαinv0 : Procorps.mulInv α ≠ 0 := Procorps.mulInv_ne_zero hαi
        have hαinvi : Procorps.mulInv α ≠ Procorps.infty := Procorps.mulInv_ne_infty hα0
        refine ⟨a * Procorps.mulInv α, β, c, false,
          fun h => by
            have := congrArg (· * α) h
            rw [← Procorps.mul_assoc' a (Procorps.mulInv α) α hαinv0 hαinvi, Procorps.mulInv_mul,
              Procorps.mul_one, Procorps.zero_mul hαi] at this
            exact ha0 this,
          Procorps.mul_ne_infty hai hαinvi, hβ, hc, fun x => ?_⟩
        simp only [Function.comp_apply, hμf, hηf, mobiusFun, Bool.false_eq_true, ↓reduceIte]
        rw [← Procorps.add_assoc' _ γ b hγ, hγb0, Procorps.add_zero,
          Procorps.mulInv_mul_eq, Procorps.mulInv_mulInv,
          Profield.mul_comm (x + β) (Procorps.mulInv α),
          Procorps.mul_assoc' a (Procorps.mulInv α) (x + β) hαinv0 hαinvi]
      · -- `d := γ + b ≠ 0, ∞`
        set d := γ + b
        have hdi : d ≠ Procorps.infty := Procorps.add_ne_infty hγ hb
        have hdinv0 : Procorps.mulInv d ≠ 0 := Procorps.mulInv_ne_zero hdi
        have hdinvi : Procorps.mulInv d ≠ Procorps.infty := Procorps.mulInv_ne_infty hγb0
        set δ := Procorps.mulInv d * α
        have hδ0 : δ ≠ 0 := fun h => by
          have := congrArg (d * ·) h
          rw [Procorps.mul_assoc' d (Procorps.mulInv d) α hdinv0 hdinvi, Procorps.mul_mulInv,
            Procorps.one_mul, Procorps.mul_zero hdi] at this
          exact hα0 this
        have hδi : δ ≠ Procorps.infty := Procorps.mul_ne_infty hdinvi hαi
        set a' := Procorps.addInv (a * Procorps.mulInv d * δ)
        have ha'0 : a' ≠ 0 := Procorps.addInv_ne_zero fun h => by
          have h1 : a * Procorps.mulInv d = 0 := by
            have := congrArg (· * Procorps.mulInv δ) h
            rw [← Procorps.mul_assoc' (a * Procorps.mulInv d) δ (Procorps.mulInv δ) hδ0 hδi,
              Procorps.mul_mulInv, Procorps.mul_one,
              Procorps.zero_mul (Procorps.mulInv_ne_infty hδ0)] at this
            exact this
          have := congrArg (· * d) h1
          rw [← Procorps.mul_assoc' a (Procorps.mulInv d) d hdinv0 hdinvi, Procorps.mulInv_mul,
            Procorps.mul_one, Procorps.zero_mul hdi] at this
          exact ha0 this
        have ha'i : a' ≠ Procorps.infty :=
          Procorps.addInv_ne_infty (Procorps.mul_ne_infty (Procorps.mul_ne_infty hai hdinvi) hδi)
        set b' := β + δ
        have hb'i : b' ≠ Procorps.infty := Procorps.add_ne_infty hβ hδi
        set c' := a * Procorps.mulInv d + c
        have hc'i : c' ≠ Procorps.infty :=
          Procorps.add_ne_infty (Procorps.mul_ne_infty hai hdinvi) hc
        refine ⟨a', b', c', true, ha'0, ha'i, hb'i, hc'i, fun x => ?_⟩
        simp only [Function.comp_apply, hμf, hηf, mobiusFun, ↓reduceIte]
        rw [← Procorps.add_assoc' _ γ b hγ]
        change a * Procorps.mulInv (α * Procorps.mulInv (x + β) + d) + c =
          a' * Procorps.mulInv (x + b') + c'
        -- Split on `x = ∞`, `x + β = 0`, `x + b' = 0`, or generic finite case
        by_cases hxi : x = Procorps.infty
        · subst hxi
          rw [Procorps.infty_add hβ, Procorps.mulInv_infty, Procorps.mul_zero hαi,
            Procorps.zero_add, Procorps.infty_add hb'i, Procorps.mulInv_infty,
            Procorps.mul_zero ha'i, Procorps.zero_add]
        · have hxβi : x + β ≠ Procorps.infty := Procorps.add_ne_infty hxi hβ
          by_cases hxβ0 : x + β = 0
          · rw [hxβ0, Procorps.mulInv_zero, Procorps.mul_infty hα0 hαi, Procorps.infty_add hdi,
              Procorps.mulInv_infty, Procorps.mul_zero hai, Procorps.zero_add]
            have hxb' : x + b' = δ := by
              rw [Procorps.add_assoc' x β δ hβ, hxβ0, Procorps.zero_add]
            rw [hxb']
            have hprod : a' * Procorps.mulInv δ = Procorps.addInv (a * Procorps.mulInv d) := by
              change Procorps.addInv (a * Procorps.mulInv d * δ) * Procorps.mulInv δ = _
              rw [Procorps.addInv_mul (Procorps.mulInv_ne_zero hδi) (Procorps.mulInv_ne_infty hδ0),
                ← Procorps.mul_assoc' (a * Procorps.mulInv d) δ (Procorps.mulInv δ) hδ0 hδi,
                Procorps.mul_mulInv, Procorps.mul_one]
            rw [hprod, Procorps.add_assoc' _ (a * Procorps.mulInv d) c
              (Procorps.mul_ne_infty hai hdinvi), Procorps.addInv_add, Procorps.zero_add]
          · by_cases hxb'0 : x + b' = 0
            · have hxβ_eq : x + β = Procorps.addInv δ := by
                apply Procorps.addInv_unique
                rw [Procorps.add_comm, ← Procorps.add_assoc' x β δ hβ]
                exact hxb'0
              have hdenom0 : α * Procorps.mulInv (x + β) + d = 0 := by
                have hinv_eq : Procorps.mulInv (x + β) = Procorps.addInv (Procorps.mulInv δ) := by
                  rw [hxβ_eq]
                  symm
                  apply Procorps.mulInv_unique
                  · rw [Procorps.mul_addInv (Procorps.addInv_ne_zero hδ0)
                      (Procorps.addInv_ne_infty hδi),
                      Procorps.addInv_mul (Procorps.mulInv_ne_zero hδi)
                      (Procorps.mulInv_ne_infty hδ0),
                      Procorps.mul_mulInv, Procorps.addInv_addInv]
                  · rw [Procorps.addInv_mul (Procorps.addInv_ne_zero hδ0)
                      (Procorps.addInv_ne_infty hδi),
                      Procorps.mul_addInv (Procorps.mulInv_ne_zero hδi)
                      (Procorps.mulInv_ne_infty hδ0),
                      Procorps.mulInv_mul, Procorps.addInv_addInv]
                rw [hinv_eq, Procorps.mul_addInv hα0 hαi]
                have hαδ : α * Procorps.mulInv δ = d := by
                  have hδ_inv : Procorps.mulInv δ = Procorps.mulInv α * d := by
                    rw [Procorps.mulInv_mul_eq, Procorps.mulInv_mulInv]
                  rw [hδ_inv, Procorps.mul_assoc' α (Procorps.mulInv α) d
                    (Procorps.mulInv_ne_zero hαi) (Procorps.mulInv_ne_infty hα0),
                    Procorps.mul_mulInv, Procorps.one_mul]
                rw [hαδ, Procorps.addInv_add]
              rw [hdenom0, Procorps.mulInv_zero, Procorps.mul_infty ha0 hai,
                Procorps.infty_add hc, hxb'0, Procorps.mulInv_zero,
                Procorps.mul_infty ha'0 ha'i, Procorps.infty_add hc'i]
            · -- Generic finite case: compute in `Field (Procorps.FinitePart F)`
              let := Procorps.field F
              have hxb'i : x + b' ≠ Procorps.infty := Procorps.add_ne_infty hxi hb'i
              have hfin_inv : ∀ (u : Procorps.FinitePart F), u.1 ≠ 0 →
                  (u⁻¹).1 = Procorps.mulInv u.1 := fun u hu0 => by
                have hu : u ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
                exact Procorps.mulInv_unique
                  (congrArg Subtype.val (mul_inv_cancel₀ hu))
                  (congrArg Subtype.val (inv_mul_cancel₀ hu))
              have hfin_neg : ∀ (u : Procorps.FinitePart F), (-u).1 = Procorps.addInv u.1 :=
                fun u => Procorps.addInv_unique (congrArg Subtype.val (add_neg_cancel u))
              let fx : Procorps.FinitePart F := ⟨x, hxi⟩
              let fa : Procorps.FinitePart F := ⟨a, hai⟩
              let fα : Procorps.FinitePart F := ⟨α, hαi⟩
              let fβ : Procorps.FinitePart F := ⟨β, hβ⟩
              let fc : Procorps.FinitePart F := ⟨c, hc⟩
              let fd : Procorps.FinitePart F := ⟨d, hdi⟩
              have hfd0 : fd ≠ 0 := fun h => hγb0 (congrArg Subtype.val h)
              have hfxβ0 : fx + fβ ≠ 0 := fun h => hxβ0 (congrArg Subtype.val h)
              have hfxβδ0 : fx + fβ + fd⁻¹ * fα ≠ 0 := by
                intro h; apply hxb'0
                have hval := congrArg Subtype.val h
                change x + β + (fd⁻¹).1 * α = 0 at hval
                rw [hfin_inv fd hγb0, ← Procorps.add_assoc' x β δ hβ] at hval
                exact hval
              have hdenom_ne : fα * (fx + fβ)⁻¹ + fd ≠ 0 := by
                intro h
                have : fd * (fx + fβ + fd⁻¹ * fα) = 0 := by
                  have h1 : (fα * (fx + fβ)⁻¹ + fd) * (fx + fβ) = 0 := by rw [h, zero_mul]
                  calc fd * (fx + fβ + fd⁻¹ * fα)
                      = fd * (fx + fβ) + (fd * fd⁻¹) * fα := by ring
                    _ = fd * (fx + fβ) + 1 * fα := by rw [mul_inv_cancel₀ hfd0]
                    _ = fα * ((fx + fβ)⁻¹ * (fx + fβ)) + fd * (fx + fβ) := by
                        rw [inv_mul_cancel₀ hfxβ0]; ring
                    _ = (fα * (fx + fβ)⁻¹ + fd) * (fx + fβ) := by ring
                    _ = 0 := h1
                rcases mul_eq_zero.mp this with h1 | h2
                · exact hfd0 h1
                · exact hfxβδ0 h2
              have hfield : fa * (fα * (fx + fβ)⁻¹ + fd)⁻¹ + fc =
                  -(fa * fd⁻¹ * (fd⁻¹ * fα)) * (fx + (fβ + fd⁻¹ * fα))⁻¹ + (fa * fd⁻¹ + fc) := by
                have hden2 : fx + (fβ + fd⁻¹ * fα) ≠ 0 := by rwa [← add_assoc]
                have hfactor : fα * (fx + fβ)⁻¹ + fd =
                    fd * (fx + (fβ + fd⁻¹ * fα)) * (fx + fβ)⁻¹ := by
                  apply mul_right_cancel₀ hfxβ0
                  rw [add_mul, mul_assoc, inv_mul_cancel₀ hfxβ0, mul_one,
                    mul_assoc, inv_mul_cancel₀ hfxβ0, mul_one]
                  have : fd * (fx + (fβ + fd⁻¹ * fα)) =
                      fd * (fx + fβ) + (fd * fd⁻¹) * fα := by ring
                  rw [this, mul_inv_cancel₀ hfd0]
                  ring
                rw [hfactor, mul_inv, mul_inv, inv_inv]
                have hsplit : fx + fβ = (fx + (fβ + fd⁻¹ * fα)) - fd⁻¹ * fα := by ring
                rw [hsplit]
                calc fa * ((fd⁻¹ * (fx + (fβ + fd⁻¹ * fα))⁻¹) *
                      ((fx + (fβ + fd⁻¹ * fα)) - fd⁻¹ * fα)) + fc
                    = fa * fd⁻¹ * ((fx + (fβ + fd⁻¹ * fα))⁻¹ * (fx + (fβ + fd⁻¹ * fα))) -
                      fa * fd⁻¹ * (fd⁻¹ * fα) * (fx + (fβ + fd⁻¹ * fα))⁻¹ + fc := by ring
                  _ = fa * fd⁻¹ * 1 -
                      fa * fd⁻¹ * (fd⁻¹ * fα) * (fx + (fβ + fd⁻¹ * fα))⁻¹ + fc := by
                        rw [inv_mul_cancel₀ hden2]
                  _ = -(fa * fd⁻¹ * (fd⁻¹ * fα)) * (fx + (fβ + fd⁻¹ * fα))⁻¹ +
                      (fa * fd⁻¹ + fc) := by ring
              have hval := congrArg Subtype.val hfield
              change a * ((fα * (fx + fβ)⁻¹ + fd)⁻¹).1 + c =
                (-(fa * fd⁻¹ * (fd⁻¹ * fα))).1 * ((fx + (fβ + fd⁻¹ * fα))⁻¹).1 +
                (a * (fd⁻¹).1 + c) at hval
              rw [hfin_inv (fα * (fx + fβ)⁻¹ + fd) (fun h => hdenom_ne (Subtype.ext h)),
                hfin_neg, hfin_inv (fx + (fβ + fd⁻¹ * fα)) (fun h => hxb'0 (by
                  change x + (β + (fd⁻¹).1 * α) = 0 at h
                  rwa [hfin_inv fd hγb0] at h))] at hval
              change a * Procorps.mulInv (α * ((fx + fβ)⁻¹).1 + d) + c =
                Procorps.addInv (a * (fd⁻¹).1 * ((fd⁻¹).1 * α)) *
                  Procorps.mulInv (x + (β + (fd⁻¹).1 * α)) + (a * (fd⁻¹).1 + c) at hval
              rw [hfin_inv (fx + fβ) hxβ0, hfin_inv fd hγb0] at hval
              exact hval

/-- Proposition 25.2.3: The Möbius transformations of a profield `F` form a subgroup of
`Equiv.Perm F`. -/
def mobiusSubgroup (F : Type u) [Profield F] : Subgroup (Equiv.Perm F) where
  carrier := {μ | IsMobius (μ : F → F)}
  one_mem' := isMobius_id
  mul_mem' hμ hη := hμ.comp hη
  inv_mem' hμ := hμ.inv_perm

/-- Theorem 25.2.4: Two Möbius transformations of a profield coincide iff they agree on
`{0, 1, ∞}`. -/
theorem isMobius_eq_of_eq_zero_one_infty {μ η : F → F} (hμ : IsMobius μ) (hη : IsMobius η)
    (h0 : μ 0 = η 0) (h1 : μ 1 = η 1) (hi : μ Procorps.infty = η Procorps.infty) :
    μ = η := by
  -- Use the group structure: `μ⁻¹ ∘ η` is Möbius and fixes `0, 1, ∞`, so it suffices to show
  -- any Möbius transformation fixing `0, 1, ∞` is `id`!
  suffices hfix : ∀ f : F → F, IsMobius f → f 0 = 0 → f 1 = 1 → f Procorps.infty = Procorps.infty →
      f = id by
    have hf : IsMobius (((hμ.toPerm⁻¹ : Equiv.Perm F) : F → F) ∘ η) :=
      (IsMobius.inv_perm (μ := hμ.toPerm) hμ).comp hη
    have hcomp : (((hμ.toPerm⁻¹ : Equiv.Perm F) : F → F) ∘ η) = id := hfix _ hf
      (by simp only [Function.comp_apply, ← h0]; exact hμ.toPerm.symm_apply_apply 0)
      (by simp only [Function.comp_apply, ← h1]; exact hμ.toPerm.symm_apply_apply 1)
      (by simp only [Function.comp_apply, ← hi]; exact hμ.toPerm.symm_apply_apply Procorps.infty)
    funext x
    have hx := congrFun hcomp x
    simp only [Function.comp_apply, id_eq] at hx
    have := congrArg hμ.toPerm hx
    change hμ.toPerm (hμ.toPerm.symm (η x)) = _ at this
    rw [hμ.toPerm.apply_symm_apply] at this
    exact this.symm
  intro f hf hf0 hf1 hfi
  obtain ⟨a, b, c, inv, ha0, hai, hb, hc, hfun⟩ := hf
  cases inv with
  | true =>
    exfalso
    rw [hfun Procorps.infty] at hfi
    simp only [mobiusFun, ↓reduceIte, Procorps.infty_add hb, Procorps.mulInv_infty,
      Procorps.mul_zero hai, Procorps.zero_add] at hfi
    exact hc hfi
  | false =>
    rw [hfun 0] at hf0
    rw [hfun 1] at hf1
    simp only [mobiusFun, Bool.false_eq_true, ↓reduceIte, Procorps.zero_add] at hf0
    simp only [mobiusFun, Bool.false_eq_true, ↓reduceIte] at hf1
    have ha1 : a = 1 := by
      have : a + (a * b + c) = 1 + 0 := by
        rw [Procorps.add_zero, ← hf1,
          Procorps.add_assoc' a (a * b) c (Procorps.mul_ne_infty hai hb),
          Procorps.left_distrib' a 1 b ha0 hai, Procorps.mul_one]
      rw [hf0, Procorps.add_zero, Procorps.add_zero] at this
      exact this
    funext x
    rw [hfun x]
    simp only [mobiusFun, Bool.false_eq_true, ↓reduceIte, id_eq]
    rw [Procorps.left_distrib' a x b ha0 hai,
      ← Procorps.add_assoc' (a * x) (a * b) c (Procorps.mul_ne_infty hai hb),
      hf0, Procorps.add_zero, ha1, Procorps.one_mul]

/-- Theorem 25.2.5: For any distinct `z, u, i ∈ F`, there exists a unique Möbius transformation
`μ : F → F` with `μ 0 = z`, `μ 1 = u`, and `μ ∞ = i`. -/
theorem existsUnique_isMobius_zero_one_infty {z u i : F}
    (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :
    ∃! μ : F → F, IsMobius μ ∧ μ 0 = z ∧ μ 1 = u ∧ μ Procorps.infty = i := by
  suffices hex : ∃ μ : F → F, IsMobius μ ∧ μ 0 = z ∧ μ 1 = u ∧ μ Procorps.infty = i by
    obtain ⟨μ, hμ, h0, h1, hi⟩ := hex
    exact ⟨μ, ⟨hμ, h0, h1, hi⟩, fun η ⟨hη, hη0, hη1, hηi⟩ =>
      isMobius_eq_of_eq_zero_one_infty hη hμ (hη0.trans h0.symm) (hη1.trans h1.symm)
        (hηi.trans hi.symm)⟩
  by_cases hii : i = Procorps.infty
  · subst hii
    have hzi' : z ≠ Procorps.infty := hzi
    have hui' : u ≠ Procorps.infty := hui
    have hmz : Procorps.addInv z ≠ Procorps.infty := Procorps.addInv_ne_infty hzi'
    have huz0 : u + Procorps.addInv z ≠ 0 := by
      intro h
      have := Procorps.addInv_unique (Procorps.add_comm u (Procorps.addInv z) ▸ h)
      rw [Procorps.addInv_addInv] at this
      exact hzu this.symm
    have huzi : u + Procorps.addInv z ≠ Procorps.infty := Procorps.add_ne_infty hui' hmz
    refine ⟨mobiusFun (u + Procorps.addInv z) 0 z false,
      ⟨u + Procorps.addInv z, 0, z, false, huz0, huzi, Procorps.zero_ne_infty, hzi', fun _ => rfl⟩,
      ?_, ?_, ?_⟩
    · simp [mobiusFun, Procorps.add_zero, Procorps.mul_zero huzi, Procorps.zero_add]
    · simp only [mobiusFun, Bool.false_eq_true, ↓reduceIte, Procorps.add_zero, Procorps.mul_one]
      rw [← Procorps.add_assoc' u (Procorps.addInv z) z hmz, Procorps.addInv_add, Procorps.add_zero]
    · simp [mobiusFun, Procorps.add_zero, Procorps.mul_infty huz0 huzi, Procorps.infty_add hzi']
  · by_cases hzi_inf : z = Procorps.infty
    · subst hzi_inf
      have hui' : u ≠ Procorps.infty := hzu.symm
      have hmi : Procorps.addInv i ≠ Procorps.infty := Procorps.addInv_ne_infty hii
      have hui0 : u + Procorps.addInv i ≠ 0 := by
        intro h
        have := Procorps.addInv_unique (Procorps.add_comm u (Procorps.addInv i) ▸ h)
        rw [Procorps.addInv_addInv] at this
        exact hui this
      have hui_inf : u + Procorps.addInv i ≠ Procorps.infty := Procorps.add_ne_infty hui' hmi
      refine ⟨mobiusFun (u + Procorps.addInv i) 0 i true,
        ⟨u + Procorps.addInv i, 0, i, true, hui0, hui_inf,
        Procorps.zero_ne_infty, hii, fun _ => rfl⟩,
        ?_, ?_, ?_⟩
      · simp [mobiusFun, Procorps.add_zero, Procorps.mulInv_zero,
          Procorps.mul_infty hui0 hui_inf, Procorps.infty_add hii]
      · simp only [mobiusFun, ↓reduceIte, Procorps.add_zero, Procorps.mulInv_one, Procorps.mul_one]
        rw [← Procorps.add_assoc' u (Procorps.addInv i) i hmi, Procorps.addInv_add,
          Procorps.add_zero]
      · simp [mobiusFun, Procorps.add_zero, Procorps.mulInv_infty,
          Procorps.mul_zero hui_inf, Procorps.zero_add]
    · by_cases hui_inf : u = Procorps.infty
      · subst hui_inf
        have hmz : Procorps.addInv z ≠ Procorps.infty := Procorps.addInv_ne_infty hzi_inf
        have hiz0 : i + Procorps.addInv z ≠ 0 := by
          intro h
          have := Procorps.addInv_unique (Procorps.add_comm i (Procorps.addInv z) ▸ h)
          rw [Procorps.addInv_addInv] at this
          exact hzi this.symm
        have hizi : i + Procorps.addInv z ≠ Procorps.infty := Procorps.add_ne_infty hii hmz
        have hm1 : Procorps.addInv (1 : F) ≠ Procorps.infty :=
          Procorps.addInv_ne_infty Procorps.one_ne_infty
        have hm1_inv : Procorps.mulInv (Procorps.addInv (1 : F)) = Procorps.addInv 1 := by
          symm; apply Procorps.mulInv_unique
          · rw [Procorps.mul_addInv (Procorps.addInv_ne_zero Procorps.zero_ne_one.symm) hm1,
            Procorps.mul_one, Procorps.addInv_addInv]
          · rw [Procorps.mul_addInv (Procorps.addInv_ne_zero Procorps.zero_ne_one.symm) hm1,
            Procorps.mul_one, Procorps.addInv_addInv]
        refine ⟨mobiusFun (i + Procorps.addInv z) (Procorps.addInv 1) i true,
          ⟨i + Procorps.addInv z, Procorps.addInv 1, i, true, hiz0, hizi, hm1, hii, fun _ => rfl⟩,
          ?_, ?_, ?_⟩
        · simp only [mobiusFun, ↓reduceIte, Procorps.zero_add, hm1_inv]
          rw [Procorps.mul_addInv hiz0 hizi, Procorps.mul_one]
          -- `-(i + (-z)) + i = z`
          have hneg : Procorps.addInv (i + Procorps.addInv z) = z + Procorps.addInv i := by
            symm; apply Procorps.addInv_unique
            rw [← Procorps.add_assoc' i (Procorps.addInv z) (z + Procorps.addInv i) hmz,
              Procorps.add_assoc' (Procorps.addInv z) z (Procorps.addInv i) hzi_inf,
              Procorps.addInv_add, Procorps.zero_add, Procorps.add_addInv]
          rw [hneg, ← Procorps.add_assoc' z (Procorps.addInv i) i (Procorps.addInv_ne_infty hii),
            Procorps.addInv_add, Procorps.add_zero]
        · simp [mobiusFun, Procorps.add_addInv, Procorps.mulInv_zero,
            Procorps.mul_infty hiz0 hizi, Procorps.infty_add hii]
        · simp [mobiusFun, Procorps.infty_add hm1, Procorps.mulInv_infty,
            Procorps.mul_zero hizi, Procorps.zero_add]
      · -- All three `z, u, i` are finite: work in `Field (Procorps.FinitePart F)`
        let := Procorps.field F
        let fz : Procorps.FinitePart F := ⟨z, hzi_inf⟩
        let fu : Procorps.FinitePart F := ⟨u, hui_inf⟩
        let fi : Procorps.FinitePart F := ⟨i, hii⟩
        have hfzu : fz - fu ≠ 0 := sub_ne_zero.mpr (fun h => hzu (congrArg Subtype.val h))
        have hfzi : fz - fi ≠ 0 := sub_ne_zero.mpr (fun h => hzi (congrArg Subtype.val h))
        have hfui : fu - fi ≠ 0 := sub_ne_zero.mpr (fun h => hui (congrArg Subtype.val h))
        let fa : Procorps.FinitePart F := (fz - fi) * (fz - fu)⁻¹ * (fu - fi)
        let fb : Procorps.FinitePart F := (fz - fu)⁻¹ * (fu - fi)
        have hfa0 : fa ≠ 0 := mul_ne_zero (mul_ne_zero hfzi (inv_ne_zero hfzu)) hfui
        have hfb0 : fb ≠ 0 := mul_ne_zero (inv_ne_zero hfzu) hfui
        have h1b0 : (1 : Procorps.FinitePart F) + fb ≠ 0 := by
          have : (1 : Procorps.FinitePart F) + fb = (fz - fu)⁻¹ * (fz - fi) := by
            dsimp only [fb]; field_simp [hfzu]; ring
          rw [this]; exact mul_ne_zero (inv_ne_zero hfzu) hfzi
        have hfin_inv : ∀ (w : Procorps.FinitePart F), w.1 ≠ 0 →
            (w⁻¹).1 = Procorps.mulInv w.1 := fun w hw0 => by
          have hw : w ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
          exact Procorps.mulInv_unique
            (congrArg Subtype.val (mul_inv_cancel₀ hw))
            (congrArg Subtype.val (inv_mul_cancel₀ hw))
        refine ⟨mobiusFun fa.1 fb.1 i true,
          ⟨fa.1, fb.1, i, true, fun h => hfa0 (Subtype.ext h), fa.2, fb.2, hii, fun _ => rfl⟩,
          ?_, ?_, ?_⟩
        · simp only [mobiusFun, ↓reduceIte, Procorps.zero_add]
          rw [← hfin_inv fb (fun h => hfb0 (Subtype.ext h))]
          have : fa * fb⁻¹ + fi = fz := by
            dsimp only [fa, fb]
            field_simp [hfzu, hfui]
            ring
          exact congrArg Subtype.val this
        · simp only [mobiusFun, ↓reduceIte]
          change fa.1 * Procorps.mulInv ((1 + fb : Procorps.FinitePart F).1) + i = u
          rw [← hfin_inv (1 + fb) (fun h => h1b0 (Subtype.ext h))]
          have : fa * (1 + fb)⁻¹ + fi = fu := by
            dsimp only [fa, fb]
            have h1b : (1 : Procorps.FinitePart F) + (fz - fu)⁻¹ * (fu - fi) =
                (fz - fu)⁻¹ * (fz - fi) := by field_simp [hfzu]; ring
            rw [h1b]
            field_simp [hfzu, hfzi]
            ring
          exact congrArg Subtype.val this
        · simp [mobiusFun, Procorps.infty_add fb.2, Procorps.mulInv_infty,
            Procorps.mul_zero fa.2, Procorps.zero_add]

end Mobius

end Liner
