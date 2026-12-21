import LeanGeom.Liner.Thales.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Moulton Plane (Chapter 11, §11.3)

This file formalizes the generalized `(f, g)`-Moulton plane and the standard Moulton plane:
- Exercise 11.3.3: `(ℝ × ℝ, ℒ_{f,g})` is a Playfair plane for any strictly increasing
  bijections `f, g : ℝ → ℝ`.
- Exercise 11.3.1: The standard Moulton plane is an affine regular liner of rank `3`.
- Exercise 11.3.2: The standard Moulton plane is not Thalesian.
-/

open scoped Cardinal

namespace Liner

section GenMoulton

/-- Point type of the `(f, g)`-Moulton plane, parameterized by strictly increasing
bijections `f, g : ℝ → ℝ`. -/
@[ext]
structure GenMoultonPt (_f _g : ℝ ≃o ℝ) where
  fst : ℝ
  snd : ℝ

variable (f g : ℝ ≃o ℝ)

/-- Non-vertical line `L_{a,b}` in the `(f, g)`-Moulton plane. -/
noncomputable def moultonNonVertLine (a b : ℝ) : Set (GenMoultonPt f g) :=
  if 0 ≤ a then {p | p.2 = a * p.1 + b}
  else {p | ∃ t : ℝ, p = ⟨f t, g (a * t + b)⟩}

/-- Vertical line `L_c` in the `(f, g)`-Moulton plane. -/
def moultonVertLine (c : ℝ) : Set (GenMoultonPt f g) :=
  {p | p.1 = c}

/-- The family of lines `ℒ_{f,g}` of the `(f, g)`-Moulton plane. -/
def moultonLines : Set (Set (GenMoultonPt f g)) :=
  {L | (∃ a b : ℝ, L = moultonNonVertLine f g a b) ∨ (∃ c : ℝ, L = moultonVertLine f g c)}

private lemma mem_moultonNonVertLine_nonneg {a b : ℝ} (ha : 0 ≤ a) {p : GenMoultonPt f g} :
    p ∈ moultonNonVertLine f g a b ↔ p.2 = a * p.1 + b := by
  simp [moultonNonVertLine, ha]

private lemma mem_moultonNonVertLine_neg {a b : ℝ} (ha : a < 0) {p : GenMoultonPt f g} :
    p ∈ moultonNonVertLine f g a b ↔ g.symm p.2 = a * f.symm p.1 + b := by
  simp only [moultonNonVertLine, not_le.mpr ha, ↓reduceIte, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, hp⟩
    have h1 : p.1 = f t := congrArg GenMoultonPt.fst hp
    have h2 : p.2 = g (a * t + b) := congrArg GenMoultonPt.snd hp
    rw [h1, h2, f.symm_apply_apply, g.symm_apply_apply]
  · intro h
    refine ⟨f.symm p.1, GenMoultonPt.ext (f.apply_symm_apply p.1).symm ?_⟩
    rw [← h, g.apply_symm_apply]

/-- Helper: every line in `ℒ_{f,g}` is uniquely determined by any two distinct points on it. -/
private lemma moulton_line_unique {L₁ L₂ : Set (GenMoultonPt f g)}
    (hL₁ : L₁ ∈ moultonLines f g) (hL₂ : L₂ ∈ moultonLines f g)
    {p q : GenMoultonPt f g} (hpq : p ≠ q)
    (hp₁ : p ∈ L₁) (hq₁ : q ∈ L₁) (hp₂ : p ∈ L₂) (hq₂ : q ∈ L₂) : L₁ = L₂ := by
  rcases hL₁ with ⟨a₁, b₁, rfl⟩ | ⟨c₁, rfl⟩ <;> rcases hL₂ with ⟨a₂, b₂, rfl⟩ | ⟨c₂, rfl⟩
  · -- Both non-vertical
    have hx : p.1 ≠ q.1 := by
      intro hxeq
      by_cases ha₁ : 0 ≤ a₁
      · rw [mem_moultonNonVertLine_nonneg f g ha₁] at hp₁ hq₁
        exact hpq (GenMoultonPt.ext hxeq (by rw [hp₁, hq₁, hxeq]))
      · push Not at ha₁
        rw [mem_moultonNonVertLine_neg f g ha₁] at hp₁ hq₁
        exact hpq (GenMoultonPt.ext hxeq (g.symm.injective (by rw [hp₁, hq₁, hxeq])))
    by_cases ha₁ : 0 ≤ a₁ <;> by_cases ha₂ : 0 ≤ a₂
    · rw [mem_moultonNonVertLine_nonneg f g ha₁] at hp₁ hq₁
      rw [mem_moultonNonVertLine_nonneg f g ha₂] at hp₂ hq₂
      have ha : a₁ = a₂ := by
        have h : (a₁ - a₂) * (p.1 - q.1) = 0 := by linarith
        rcases mul_eq_zero.mp h with h1 | h2
        · linarith
        · exact absurd (sub_eq_zero.mp h2) hx
      subst ha
      have hb : b₁ = b₂ := by linarith
      rw [hb]
    · exfalso
      push Not at ha₂
      rw [mem_moultonNonVertLine_nonneg f g ha₁] at hp₁ hq₁
      rw [mem_moultonNonVertLine_neg f g ha₂] at hp₂ hq₂
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hy : p.2 ≤ q.2 := by nlinarith
        have hft : f.symm p.1 < f.symm q.1 := f.symm.strictMono hlt
        have hgt' : g.symm q.2 < g.symm p.2 := by nlinarith
        exact not_lt_of_ge (g.symm.monotone hy) hgt'
      · have hy : q.2 ≤ p.2 := by nlinarith
        have hft : f.symm q.1 < f.symm p.1 := f.symm.strictMono hgt
        have hgt' : g.symm p.2 < g.symm q.2 := by nlinarith
        exact not_lt_of_ge (g.symm.monotone hy) hgt'
    · exfalso
      push Not at ha₁
      rw [mem_moultonNonVertLine_neg f g ha₁] at hp₁ hq₁
      rw [mem_moultonNonVertLine_nonneg f g ha₂] at hp₂ hq₂
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hy : p.2 ≤ q.2 := by nlinarith
        have hft : f.symm p.1 < f.symm q.1 := f.symm.strictMono hlt
        have hgt' : g.symm q.2 < g.symm p.2 := by nlinarith
        exact not_lt_of_ge (g.symm.monotone hy) hgt'
      · have hy : q.2 ≤ p.2 := by nlinarith
        have hft : f.symm q.1 < f.symm p.1 := f.symm.strictMono hgt
        have hgt' : g.symm p.2 < g.symm q.2 := by nlinarith
        exact not_lt_of_ge (g.symm.monotone hy) hgt'
    · push Not at ha₁ ha₂
      rw [mem_moultonNonVertLine_neg f g ha₁] at hp₁ hq₁
      rw [mem_moultonNonVertLine_neg f g ha₂] at hp₂ hq₂
      have hfx : f.symm p.1 ≠ f.symm q.1 := fun h => hx (f.symm.injective h)
      have ha : a₁ = a₂ := by
        have h : (a₁ - a₂) * (f.symm p.1 - f.symm q.1) = 0 := by linarith
        rcases mul_eq_zero.mp h with h1 | h2
        · linarith
        · exact absurd (sub_eq_zero.mp h2) hfx
      subst ha
      have hb : b₁ = b₂ := by linarith
      rw [hb]
  · -- Non-vertical and vertical: impossible
    exfalso
    have hxeq : p.1 = q.1 := hp₂.trans hq₂.symm
    by_cases ha₁ : 0 ≤ a₁
    · rw [mem_moultonNonVertLine_nonneg f g ha₁] at hp₁ hq₁
      exact hpq (GenMoultonPt.ext hxeq (by rw [hp₁, hq₁, hxeq]))
    · push Not at ha₁
      rw [mem_moultonNonVertLine_neg f g ha₁] at hp₁ hq₁
      exact hpq (GenMoultonPt.ext hxeq (g.symm.injective (by rw [hp₁, hq₁, hxeq])))
  · -- Vertical and non-vertical: impossible
    exfalso
    have hxeq : p.1 = q.1 := hp₁.trans hq₁.symm
    by_cases ha₂ : 0 ≤ a₂
    · rw [mem_moultonNonVertLine_nonneg f g ha₂] at hp₂ hq₂
      exact hpq (GenMoultonPt.ext hxeq (by rw [hp₂, hq₂, hxeq]))
    · push Not at ha₂
      rw [mem_moultonNonVertLine_neg f g ha₂] at hp₂ hq₂
      exact hpq (GenMoultonPt.ext hxeq (g.symm.injective (by rw [hp₂, hq₂, hxeq])))
  · -- Both vertical
    have : c₁ = c₂ := hp₁.symm.trans hp₂
    rw [this]

private lemma moulton_L1 :
    ∀ p q : GenMoultonPt f g, p ≠ q →
      ∃! L, L ∈ moultonLines f g ∧ p ∈ L ∧ q ∈ L := by
  intro p q hpq
  suffices h : ∃ L, L ∈ moultonLines f g ∧ p ∈ L ∧ q ∈ L by
    obtain ⟨L, hL, hpL, hqL⟩ := h
    exact ⟨L, ⟨hL, hpL, hqL⟩, fun L' ⟨hL', hpL', hqL'⟩ =>
      moulton_line_unique f g hL' hL hpq hpL' hqL' hpL hqL⟩
  by_cases hxeq : p.1 = q.1
  · exact ⟨moultonVertLine f g p.1, Or.inr ⟨p.1, rfl⟩, rfl, hxeq.symm⟩
  · by_cases hslope : (q.2 - p.2) / (q.1 - p.1) ≥ 0
    · set a := (q.2 - p.2) / (q.1 - p.1)
      set b := p.2 - a * p.1
      refine ⟨moultonNonVertLine f g a b, Or.inl ⟨a, b, rfl⟩, ?_, ?_⟩
      · rw [mem_moultonNonVertLine_nonneg f g hslope]; ring
      · rw [mem_moultonNonVertLine_nonneg f g hslope]
        have hne : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hxeq)
        dsimp only [a, b]; field_simp; ring
    · push Not at hslope
      have hneg : (g.symm q.2 - g.symm p.2) / (f.symm q.1 - f.symm p.1) < 0 := by
        rcases lt_or_gt_of_ne hxeq with hlt | hgt
        · have hdx : 0 < q.1 - p.1 := sub_pos.mpr hlt
          have hdy : q.2 - p.2 < 0 := by
            rcases div_neg_iff.mp hslope with ⟨_, h⟩ | ⟨h, _⟩
            · linarith
            · exact h
          have hfdx : 0 < f.symm q.1 - f.symm p.1 := sub_pos.mpr (f.symm.strictMono hlt)
          have hgdy : g.symm q.2 - g.symm p.2 < 0 :=
            sub_neg.mpr (g.symm.strictMono (sub_neg.mp hdy))
          exact div_neg_of_neg_of_pos hgdy hfdx
        · have hdx : q.1 - p.1 < 0 := sub_neg.mpr hgt
          have hdy : 0 < q.2 - p.2 := by
            rcases div_neg_iff.mp hslope with ⟨h, _⟩ | ⟨_, h⟩
            · exact h
            · linarith
          have hfdx : f.symm q.1 - f.symm p.1 < 0 := sub_neg.mpr (f.symm.strictMono hgt)
          have hgdy : 0 < g.symm q.2 - g.symm p.2 :=
            sub_pos.mpr (g.symm.strictMono (sub_pos.mp hdy))
          exact div_neg_of_pos_of_neg hgdy hfdx
      set a := (g.symm q.2 - g.symm p.2) / (f.symm q.1 - f.symm p.1)
      set b := g.symm p.2 - a * f.symm p.1
      refine ⟨moultonNonVertLine f g a b, Or.inl ⟨a, b, rfl⟩, ?_, ?_⟩
      · rw [mem_moultonNonVertLine_neg f g hneg]; ring
      · rw [mem_moultonNonVertLine_neg f g hneg]
        have hne : f.symm q.1 - f.symm p.1 ≠ 0 :=
          sub_ne_zero.mpr (fun h => hxeq (f.symm.injective h).symm)
        dsimp only [a, b]; field_simp; ring

private lemma moulton_L2 :
    ∀ L ∈ moultonLines f g, ∃ p q : GenMoultonPt f g, p ≠ q ∧ p ∈ L ∧ q ∈ L := by
  rintro L (⟨a, b, rfl⟩ | ⟨c, rfl⟩)
  · by_cases ha : 0 ≤ a
    · refine ⟨⟨0, b⟩, ⟨1, a + b⟩, by simp, ?_, ?_⟩
      · rw [mem_moultonNonVertLine_nonneg f g ha]; simp
      · rw [mem_moultonNonVertLine_nonneg f g ha]; simp
    · push Not at ha
      refine ⟨⟨f 0, g b⟩, ⟨f 1, g (a + b)⟩, ?_, ?_, ?_⟩
      · intro h
        have h1 : f 0 = f 1 := congrArg GenMoultonPt.fst h
        exact zero_ne_one (f.injective h1)
      · rw [mem_moultonNonVertLine_neg f g ha]; simp
      · rw [mem_moultonNonVertLine_neg f g ha]; simp
  · exact ⟨⟨c, 0⟩, ⟨c, 1⟩, by simp, rfl, rfl⟩

/-- The `Liner` instance on the `(f, g)`-Moulton plane. -/
noncomputable instance instLinerGenMoulton : Liner (GenMoultonPt f g) :=
  ofLineFamily (moultonLines f g) (moulton_L1 f g) (moulton_L2 f g)

private lemma genMoulton_isLine_iff (L : Set (GenMoultonPt f g)) :
    IsLine L ↔ L ∈ moultonLines f g :=
  ofLineFamily_isLine_iff (moultonLines f g) (moulton_L1 f g) (moulton_L2 f g) L

/-- Helper: every non-negative-slope line meets every negative-slope line in `GenMoultonPt f g`. -/
private lemma moulton_inter_nonneg_neg {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : a₂ < 0) :
    (moultonNonVertLine f g a₁ b₁ ∩ moultonNonVertLine f g a₂ b₂).Nonempty := by
  let φ : ℝ → ℝ := fun x => a₁ * x + b₁ - g (a₂ * f.symm x + b₂)
  have hcont : Continuous φ := by
    have h1 : Continuous (fun x : ℝ => a₁ * x + b₁) := by fun_prop
    have h2 : Continuous (fun x : ℝ => g (a₂ * f.symm x + b₂)) :=
      g.continuous.comp ((continuous_const.mul f.symm.continuous).add continuous_const)
    exact h1.sub h2
  -- Find `x₁` with `φ x₁ ≤ 0` and `x₂` with `0 ≤ φ x₂`.
  have hle : ∃ x₁ : ℝ, φ x₁ ≤ 0 := by
    let t := min (f.symm 0) ((g.symm b₁ - b₂) / a₂)
    refine ⟨f t, ?_⟩
    have hft : f t ≤ 0 := by
      have h1 : t ≤ f.symm 0 := min_le_left _ _
      calc f t ≤ f (f.symm 0) := f.monotone h1
        _ = 0 := f.apply_symm_apply 0
    have ha1ft : a₁ * f t + b₁ ≤ b₁ := by nlinarith
    have h2 : t ≤ (g.symm b₁ - b₂) / a₂ := min_le_right _ _
    have h3 : g.symm b₁ ≤ a₂ * t + b₂ := by
      have := mul_le_mul_of_nonpos_left h2 ha₂.le
      rw [mul_div_cancel₀ _ ha₂.ne] at this
      linarith
    have h4 : b₁ ≤ g (a₂ * t + b₂) := by
      calc b₁ = g (g.symm b₁) := (g.apply_symm_apply b₁).symm
        _ ≤ g (a₂ * t + b₂) := g.monotone h3
    change a₁ * f t + b₁ - g (a₂ * f.symm (f t) + b₂) ≤ 0
    rw [f.symm_apply_apply]
    linarith
  have hge : ∃ x₂ : ℝ, 0 ≤ φ x₂ := by
    let t := max (f.symm 0) ((g.symm b₁ - b₂) / a₂)
    refine ⟨f t, ?_⟩
    have hft : 0 ≤ f t := by
      have h1 : f.symm 0 ≤ t := le_max_left _ _
      calc 0 = f (f.symm 0) := (f.apply_symm_apply 0).symm
        _ ≤ f t := f.monotone h1
    have ha1ft : b₁ ≤ a₁ * f t + b₁ := by nlinarith
    have h2 : (g.symm b₁ - b₂) / a₂ ≤ t := le_max_right _ _
    have h3 : a₂ * t + b₂ ≤ g.symm b₁ := by
      have := mul_le_mul_of_nonpos_left h2 ha₂.le
      rw [mul_div_cancel₀ _ ha₂.ne] at this
      linarith
    have h4 : g (a₂ * t + b₂) ≤ b₁ := by
      calc g (a₂ * t + b₂) ≤ g (g.symm b₁) := g.monotone h3
        _ = b₁ := g.apply_symm_apply b₁
    change 0 ≤ a₁ * f t + b₁ - g (a₂ * f.symm (f t) + b₂)
    rw [f.symm_apply_apply]
    linarith
  obtain ⟨x₁, hx₁⟩ := hle
  obtain ⟨x₂, hx₂⟩ := hge
  have h0 : (0 : ℝ) ∈ Set.Icc (φ x₁) (φ x₂) := ⟨hx₁, hx₂⟩
  obtain ⟨x, hx⟩ := intermediate_value_univ x₁ x₂ hcont h0
  refine ⟨⟨x, a₁ * x + b₁⟩, ?_, ?_⟩
  · rw [mem_moultonNonVertLine_nonneg f g ha₁]
  · rw [mem_moultonNonVertLine_neg f g ha₂]
    have heq : a₁ * x + b₁ = g (a₂ * f.symm x + b₂) := sub_eq_zero.mp hx
    rw [heq, g.symm_apply_apply]

/-- Exercise 11.3.3: The `(f, g)`-Moulton plane is a Playfair plane. -/
theorem genMoulton_isPlayfair_and_isPlaneLiner :
    IsPlayfair (GenMoultonPt f g) ∧ IsPlaneLiner (GenMoultonPt f g) := by
  rw [isPlayfair_and_isPlaneLiner_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- `IsLong (GenMoultonPt f g) 3`
    intro L hL
    rw [genMoulton_isLine_iff] at hL
    rcases hL with ⟨a, b, rfl⟩ | ⟨c, rfl⟩
    · by_cases ha : 0 ≤ a
      · have hsub : ({⟨0, b⟩, ⟨1, a + b⟩, ⟨2, a * 2 + b⟩} : Set (GenMoultonPt f g)) ⊆
            moultonNonVertLine f g a b := by
          intro p hp
          rcases hp with rfl | rfl | rfl <;>
            rw [mem_moultonNonVertLine_nonneg f g ha] <;> ring
        have hmk : #({⟨0, b⟩, ⟨1, a + b⟩, ⟨2, a * 2 + b⟩} : Set (GenMoultonPt f g)) = 3 :=
          mk_triple_eq_three (by simp) (by simp) (by simp)
        exact hmk ▸ Cardinal.mk_le_mk_of_subset hsub
      · push Not at ha
        have hsub : ({⟨f 0, g b⟩, ⟨f 1, g (a + b)⟩, ⟨f 2, g (a * 2 + b)⟩} :
            Set (GenMoultonPt f g)) ⊆ moultonNonVertLine f g a b := by
          intro p hp
          rcases hp with rfl | rfl | rfl <;>
            rw [mem_moultonNonVertLine_neg f g ha] <;> simp
        have hmk : #({⟨f 0, g b⟩, ⟨f 1, g (a + b)⟩, ⟨f 2, g (a * 2 + b)⟩} :
            Set (GenMoultonPt f g)) = 3 :=
          mk_triple_eq_three
            (fun h => zero_ne_one (f.injective (congrArg GenMoultonPt.fst h)))
            (fun h => by norm_num at h)
            (fun h => by exact absurd (f.injective (congrArg GenMoultonPt.fst h)) (by norm_num))
        exact hmk ▸ Cardinal.mk_le_mk_of_subset hsub
    · have hsub : ({⟨c, 0⟩, ⟨c, 1⟩, ⟨c, 2⟩} : Set (GenMoultonPt f g)) ⊆
          moultonVertLine f g c := by
        intro p hp; rcases hp with rfl | rfl | rfl <;> rfl
      have hmk : #({⟨c, 0⟩, ⟨c, 1⟩, ⟨c, 2⟩} : Set (GenMoultonPt f g)) = 3 :=
        mk_triple_eq_three (by simp) (by simp) (by simp)
      exact hmk ▸ Cardinal.mk_le_mk_of_subset hsub
  · -- `2 < rank Set.univ`
    have hL : IsLine (moultonVertLine f g 0) :=
      (genMoulton_isLine_iff f g _).mpr (Or.inr ⟨0, rfl⟩)
    have hnot : ⟨(1 : ℝ), (0 : ℝ)⟩ ∉ moultonVertLine f g 0 := by
      change (1 : ℝ) ≠ 0; exact one_ne_zero
    have hP : IsPlane (flatHull (insert ⟨(1 : ℝ), (0 : ℝ)⟩ (moultonVertLine f g 0))) :=
      isPlane_flatHull_insert hL hnot
    calc (2 : Cardinal.{0}) < 3 := by norm_num
      _ = rank (flatHull (insert ⟨(1 : ℝ), (0 : ℝ)⟩ (moultonVertLine f g 0))) := hP.2.symm
      _ ≤ rank (Set.univ : Set (GenMoultonPt f g)) := rank_mono (Set.subset_univ _)
  · -- Unique parallel through `p ∉ L`
    intro L hL p hpL
    rw [genMoulton_isLine_iff] at hL
    rcases hL with ⟨a, b, rfl⟩ | ⟨c, rfl⟩
    · by_cases ha : 0 ≤ a
      · -- `L = L_{a,b}` with `a ≥ 0`: unique parallel is `L_{a, p.2 - a * p.1}`.
        set b' := p.2 - a * p.1
        refine ⟨moultonNonVertLine f g a b',
          ⟨(genMoulton_isLine_iff f g _).mpr (Or.inl ⟨a, b', rfl⟩),
           (mem_moultonNonVertLine_nonneg f g ha).mpr (by dsimp only [b']; ring), ?_⟩, ?_⟩
        · intro q hq
          refine ⟨trivial, fun hqL => ?_⟩
          rw [mem_moultonNonVertLine_nonneg f g ha] at hq hqL
          have hbb' : b = b' := by linarith
          exact hpL ((mem_moultonNonVertLine_nonneg f g ha).mpr
            (by dsimp only [b'] at hbb'; linarith))
        · rintro Λ ⟨hΛ, hpΛ, hΛsub⟩
          rw [genMoulton_isLine_iff] at hΛ
          rcases hΛ with ⟨a', b'', rfl⟩ | ⟨c', rfl⟩
          · by_cases ha' : 0 ≤ a'
            · have ha_eq : a' = a := by
                by_contra hne
                let x := (b - b'') / (a' - a)
                let q : GenMoultonPt f g := ⟨x, a * x + b⟩
                have hq1 : q ∈ moultonNonVertLine f g a' b'' := by
                  rw [mem_moultonNonVertLine_nonneg f g ha']
                  have hsub : a' - a ≠ 0 := sub_ne_zero.mpr hne
                  dsimp only [q, x]; field_simp; ring
                have hq2 : q ∈ moultonNonVertLine f g a b :=
                  (mem_moultonNonVertLine_nonneg f g ha).mpr rfl
                exact (hΛsub hq1).2 hq2
              subst ha_eq
              rw [mem_moultonNonVertLine_nonneg f g ha] at hpΛ
              have hb_eq : b'' = b' := by dsimp only [b']; linarith
              rw [hb_eq]
            · push Not at ha'
              obtain ⟨q, hqL, hqΛ⟩ := moulton_inter_nonneg_neg f g ha ha'
              exact absurd hqL (hΛsub hqΛ).2
          · exfalso
            have hq1 : ⟨c', a * c' + b⟩ ∈ moultonVertLine f g c' := rfl
            have hq2 : ⟨c', a * c' + b⟩ ∈ moultonNonVertLine f g a b :=
              (mem_moultonNonVertLine_nonneg f g ha).mpr rfl
            exact (hΛsub hq1).2 hq2
      · -- `L = L_{a,b}` with `a < 0`: unique parallel is `L_{a, g.symm p.2 - a * f.symm p.1}`.
        push Not at ha
        set b' := g.symm p.2 - a * f.symm p.1
        refine ⟨moultonNonVertLine f g a b',
          ⟨(genMoulton_isLine_iff f g _).mpr (Or.inl ⟨a, b', rfl⟩),
           (mem_moultonNonVertLine_neg f g ha).mpr (by dsimp only [b']; ring), ?_⟩, ?_⟩
        · intro q hq
          refine ⟨trivial, fun hqL => ?_⟩
          rw [mem_moultonNonVertLine_neg f g ha] at hq hqL
          have hbb' : b = b' := by linarith
          exact hpL ((mem_moultonNonVertLine_neg f g ha).mpr (by dsimp only [b'] at hbb'; linarith))
        · rintro Λ ⟨hΛ, hpΛ, hΛsub⟩
          rw [genMoulton_isLine_iff] at hΛ
          rcases hΛ with ⟨a', b'', rfl⟩ | ⟨c', rfl⟩
          · by_cases ha' : 0 ≤ a'
            · obtain ⟨q, hqΛ, hqL⟩ := moulton_inter_nonneg_neg f g ha' ha
              exact absurd hqL (hΛsub hqΛ).2
            · push Not at ha'
              have ha_eq : a' = a := by
                by_contra hne
                let t := (b - b'') / (a' - a)
                let q : GenMoultonPt f g := ⟨f t, g (a * t + b)⟩
                have hq1 : q ∈ moultonNonVertLine f g a' b'' := by
                  rw [mem_moultonNonVertLine_neg f g ha']
                  simp only [q, f.symm_apply_apply, g.symm_apply_apply]
                  have hsub : a' - a ≠ 0 := sub_ne_zero.mpr hne
                  dsimp only [t]; field_simp; ring
                have hq2 : q ∈ moultonNonVertLine f g a b :=
                  (mem_moultonNonVertLine_neg f g ha).mpr (by simp [q])
                exact (hΛsub hq1).2 hq2
              subst ha_eq
              rw [mem_moultonNonVertLine_neg f g ha] at hpΛ
              have hb_eq : b'' = b' := by dsimp only [b']; linarith
              rw [hb_eq]
          · exfalso
            let q : GenMoultonPt f g := ⟨c', g (a * f.symm c' + b)⟩
            have hq1 : q ∈ moultonVertLine f g c' := rfl
            have hq2 : q ∈ moultonNonVertLine f g a b :=
              (mem_moultonNonVertLine_neg f g ha).mpr (by simp [q])
            exact (hΛsub hq1).2 hq2
    · -- `L = L_c` (vertical): unique parallel is `L_{p.1}`.
      refine ⟨moultonVertLine f g p.1,
        ⟨(genMoulton_isLine_iff f g _).mpr (Or.inr ⟨p.1, rfl⟩), rfl, ?_⟩, ?_⟩
      · intro q hq
        exact ⟨trivial, fun hqc => hpL (hq.symm.trans hqc)⟩
      · rintro Λ ⟨hΛ, hpΛ, hΛsub⟩
        rw [genMoulton_isLine_iff] at hΛ
        rcases hΛ with ⟨a', b', rfl⟩ | ⟨c', rfl⟩
        · exfalso
          by_cases ha' : 0 ≤ a'
          · exact (hΛsub ((mem_moultonNonVertLine_nonneg f g ha'
            (p := ⟨c, a' * c + b'⟩)).mpr rfl)).2 rfl
          · push Not at ha'
            exact (hΛsub ((mem_moultonNonVertLine_neg f g ha'
              (p := ⟨c, g (a' * f.symm c + b')⟩)).mpr (by simp))).2 rfl
        · exact congrArg (moultonVertLine f g) hpΛ.symm

end GenMoulton

section StandardMoulton

/-- The piecewise-linear order isomorphism `f(x) = 2x` for `x ≤ 0` and `f(x) = x` for `x ≥ 0`,
which yields the standard Moulton plane `(f, id)`. -/
noncomputable def moultonF : ℝ ≃o ℝ where
  toFun x := if x ≤ 0 then 2 * x else x
  invFun y := if y ≤ 0 then y / 2 else y
  left_inv x := by
    dsimp only
    split_ifs with h1 h2
    · ring
    · linarith
    · linarith
  right_inv y := by
    dsimp only
    split_ifs with h1 h2
    · ring
    · linarith
    · linarith
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk]
    split_ifs with hx hy hy <;> constructor <;> intro h <;> linarith

/-- The standard Moulton plane. -/
abbrev MoultonPt : Type := GenMoultonPt moultonF (OrderIso.refl ℝ)

/-- Exercise 11.3.1: The Moulton plane is an affine regular liner of rank `3`. -/
theorem moulton_isAffine_isRegular_rank_three :
    IsAffine MoultonPt ∧ IsRegular MoultonPt ∧ rank (Set.univ : Set MoultonPt) = 3 := by
  have ⟨hPf, hPl⟩ := genMoulton_isPlayfair_and_isPlaneLiner moultonF (OrderIso.refl ℝ)
  have hcard : (2 : Cardinal.{0}) < #MoultonPt := by
    calc (2 : Cardinal.{0}) < 3 := by norm_num
      _ = rank (Set.univ : Set MoultonPt) := hPl.symm
      _ ≤ #(Set.univ : Set MoultonPt) := rank_le_mk Set.univ
      _ = #MoultonPt := Cardinal.mk_univ
  obtain ⟨hAff, h3reg, _⟩ := ((playfair_tfae hcard).out 1 2).mp hPf
  have hReg : IsRegular MoultonPt :=
    isRegular_iff_isKRegular_rank_univ.mpr (hPl ▸ h3reg)
  exact ⟨hAff, hReg, hPl⟩

/-- Exercise 11.3.2: The Moulton plane is not Thalesian. -/
theorem moulton_not_isThalesian : ¬ IsThalesian MoultonPt := by
  intro hTh
  have ⟨_, _, hRk3⟩ := moulton_isAffine_isRegular_rank_three
  have hP : IsPlane (Set.univ : Set MoultonPt) := ⟨isFlat_univ, hRk3⟩
  let A := moultonNonVertLine moultonF (OrderIso.refl ℝ) 0 2
  let B := moultonNonVertLine moultonF (OrderIso.refl ℝ) 0 0
  let C := moultonNonVertLine moultonF (OrderIso.refl ℝ) 0 1
  have hA : IsLine A := (genMoulton_isLine_iff _ _ _).mpr (Or.inl ⟨0, 2, rfl⟩)
  have hB : IsLine B := (genMoulton_isLine_iff _ _ _).mpr (Or.inl ⟨0, 0, rfl⟩)
  have hC : IsLine C := (genMoulton_isLine_iff _ _ _).mpr (Or.inl ⟨0, 1, rfl⟩)
  have hAB : A ∩ B = ∅ := by
    ext p; simp only [A, B, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rw [mem_moultonNonVertLine_nonneg _ _ le_rfl, mem_moultonNonVertLine_nonneg _ _ le_rfl]
    rintro ⟨h1, h2⟩; linarith
  have hAC : A ∩ C = ∅ := by
    ext p; simp only [A, C, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rw [mem_moultonNonVertLine_nonneg _ _ le_rfl, mem_moultonNonVertLine_nonneg _ _ le_rfl]
    rintro ⟨h1, h2⟩; linarith
  have hBC : B ∩ C = ∅ := by
    ext p; simp only [B, C, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rw [mem_moultonNonVertLine_nonneg _ _ le_rfl, mem_moultonNonVertLine_nonneg _ _ le_rfl]
    rintro ⟨h1, h2⟩; linarith
  let a : MoultonPt := ⟨-1, 2⟩
  let a' : MoultonPt := ⟨0, 2⟩
  let b : MoultonPt := ⟨-1, 0⟩
  let b' : MoultonPt := ⟨0, 0⟩
  let c : MoultonPt := ⟨0, 1⟩
  let c' : MoultonPt := ⟨1, 1⟩
  have ha : a ∈ A := (mem_moultonNonVertLine_nonneg _ _ le_rfl).mpr (by norm_num)
  have ha' : a' ∈ A := (mem_moultonNonVertLine_nonneg _ _ le_rfl).mpr (by norm_num)
  have hb : b ∈ B := (mem_moultonNonVertLine_nonneg _ _ le_rfl).mpr (by norm_num)
  have hb' : b' ∈ B := (mem_moultonNonVertLine_nonneg _ _ le_rfl).mpr (by norm_num)
  have hc : c ∈ C := (mem_moultonNonVertLine_nonneg _ _ le_rfl).mpr (by norm_num)
  have hc' : c' ∈ C := (mem_moultonNonVertLine_nonneg _ _ le_rfl).mpr (by norm_num)
  have hLab : line a b = moultonVertLine moultonF (OrderIso.refl ℝ) (-1) :=
    ofLineFamily_line_eq _ _ _ (Or.inr ⟨-1, rfl⟩) rfl rfl (by simp [a, b])
  have hLa'b' : line a' b' = moultonVertLine moultonF (OrderIso.refl ℝ) 0 :=
    ofLineFamily_line_eq _ _ _ (Or.inr ⟨0, rfl⟩) rfl rfl (by simp [a', b'])
  have hab_disj : line a b ∩ line a' b' = ∅ := by
    rw [hLab, hLa'b']
    ext p; simp only [moultonVertLine, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2⟩; linarith
  have hLbc : line b c = moultonNonVertLine moultonF (OrderIso.refl ℝ) 1 1 :=
    ofLineFamily_line_eq _ _ _ (Or.inl ⟨1, 1, rfl⟩)
      ((mem_moultonNonVertLine_nonneg _ _ (by norm_num)).mpr (by norm_num))
      ((mem_moultonNonVertLine_nonneg _ _ (by norm_num)).mpr (by norm_num))
      (by simp [b, c])
  have hLb'c' : line b' c' = moultonNonVertLine moultonF (OrderIso.refl ℝ) 1 0 :=
    ofLineFamily_line_eq _ _ _ (Or.inl ⟨1, 0, rfl⟩)
      ((mem_moultonNonVertLine_nonneg _ _ (by norm_num)).mpr (by norm_num))
      ((mem_moultonNonVertLine_nonneg _ _ (by norm_num)).mpr (by norm_num))
      (by simp [b', c'])
  have hbc_disj : line b c ∩ line b' c' = ∅ := by
    rw [hLbc, hLb'c']
    ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rw [mem_moultonNonVertLine_nonneg _ _ (by norm_num),
        mem_moultonNonVertLine_nonneg _ _ (by norm_num)]
    rintro ⟨h1, h2⟩; linarith
  have hac_disj := hTh Set.univ A B C hP hA hB hC
    (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
    hAB hAC hBC a ha a' ha' b hb b' hb' c hc c' hc' hab_disj hbc_disj
  -- Show `(-2, 3) ∈ line a c ∩ line a' c'`.
  have hLac : line a c = moultonNonVertLine moultonF (OrderIso.refl ℝ) (-2) 1 :=
    ofLineFamily_line_eq _ _ _ (Or.inl ⟨-2, 1, rfl⟩)
      ((mem_moultonNonVertLine_neg _ _ (by norm_num)).mpr (by
        simp [a, moultonF]; norm_num))
      ((mem_moultonNonVertLine_neg _ _ (by norm_num)).mpr (by
        simp [c, moultonF]))
      (by simp [a, c])
  have hLa'c' : line a' c' = moultonNonVertLine moultonF (OrderIso.refl ℝ) (-1) 2 :=
    ofLineFamily_line_eq _ _ _ (Or.inl ⟨-1, 2, rfl⟩)
      ((mem_moultonNonVertLine_neg _ _ (by norm_num)).mpr (by
        simp [a', moultonF]))
      ((mem_moultonNonVertLine_neg _ _ (by norm_num)).mpr (by
        simp [c', moultonF]; norm_num))
      (by simp [a', c'])
  have hp1 : ⟨(-2 : ℝ), (3 : ℝ)⟩ ∈ line a c := by
    rw [hLac, mem_moultonNonVertLine_neg _ _ (by norm_num)]
    simp [moultonF]; norm_num
  have hp2 : ⟨(-2 : ℝ), (3 : ℝ)⟩ ∈ line a' c' := by
    rw [hLa'c', mem_moultonNonVertLine_neg _ _ (by norm_num)]
    simp [moultonF]; norm_num
  exact Set.eq_empty_iff_forall_notMem.mp hac_disj ⟨(-2 : ℝ), (3 : ℝ)⟩ ⟨hp1, hp2⟩

end StandardMoulton

end Liner
