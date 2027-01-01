import LeanGeom.Liner.AffineClassifications.HyperscaleTrace

/-!
# Affine Planes of Scale Type `(\)` — Part 1 (§33.7: Def 33.7.1 – Prop 33.7.7)

This file formalizes the first half of Section 33.7:
- Definition 33.7.1 (`Ternar.IsBackslashTernar`)
- Proposition 33.7.2 (`hasExactScaleType_diag_iff`)
- Proposition 33.7.3 (`hyperscaleTrace_ternarPlane_of_isBackslash`)
- Proposition 33.7.4 (`isBackslash_identities`, items (1)–(8))
- Proposition 33.7.6 (`backslashAlpha`, semigroup isomorphism `(R, ·) → (R, ∘)`)
- Proposition 33.7.7 (`Ternar.conjExp`, items (1)–(6))
-/

namespace Liner

open scoped Cardinal

universe u

section BasicHelpers

variable {R : Type u}

/-- Every horizontal-scale ternar is linear. -/
lemma Ternar.IsHorizScale.isLinear {M : Ternar R} (hHS : M.IsHorizScale) : M.IsLinear :=
  (M.isLinear_tfae.out 2 1).mp fun x a b => by
    have h := hHS x M.one b a
    rw [(M.operations_properties.2.2.1.1 a).2] at h
    exact h

/-- Every horizontal-scale ternar is associative-dot. -/
lemma Ternar.IsHorizScale.isAssocDot {M : Ternar R} (hHS : M.IsHorizScale) : M.IsAssocDot :=
  fun x y z => (hHS x z M.zero y).symm

/-- A horizontal-scale ternar that is not a corps has at least 3 elements. -/
lemma Ternar.exists_third_of_isHorizScale_not_isCorps {M : Ternar R}
    (hHS : M.IsHorizScale) (hNC : ¬ M.IsCorps) :
    ∃ c : R, c ≠ M.zero ∧ c ≠ M.one := by
  by_contra h
  push Not at h
  have h2 : ∀ x : R, x = M.zero ∨ x = M.one := fun x => by
    by_cases hx : x = M.zero
    · exact Or.inl hx
    · exact Or.inr (h x hx)
  have h11 : M.plus M.one M.one = M.zero := by
    rcases h2 (M.plus M.one M.one) with h0 | h1
    · exact h0
    · exfalso
      have heq := (M.operations_properties.1.2.2 M.one M.one).unique h1
        (M.operations_properties.1.1 M.one).2
      exact M.zero_ne_one heq.symm
  have hadd0l : ∀ x, M.plus M.zero x = x := fun x => (M.operations_properties.1.1 x).1
  have hadd0r : ∀ x, M.plus x M.zero = x := fun x => (M.operations_properties.1.1 x).2
  have hmul0r : ∀ x, M.dot x M.zero = M.zero := fun x => (M.operations_properties.2.2.1.2.1 x).1
  have hmul0l : ∀ x, M.dot M.zero x = M.zero := fun x => (M.operations_properties.2.2.1.2.1 x).2
  have hmul1l : ∀ x, M.dot M.one x = x := fun x => (M.operations_properties.2.2.1.1 x).1
  have hmul1r : ∀ x, M.dot x M.one = x := fun x => (M.operations_properties.2.2.1.1 x).2
  apply hNC
  refine ⟨⟨?_, ?_⟩, ?_, hHS.isAssocDot⟩
  · intro a x y
    change M.dot a (M.plus x y) = M.plus (M.dot a x) (M.dot a y)
    rcases h2 a with rfl | rfl
    · simp only [hmul0l, hadd0l]
    · simp only [hmul1l]
  · intro x y b
    change M.dot (M.plus x y) b = M.plus (M.dot x b) (M.dot y b)
    rcases h2 b with rfl | rfl
    · simp only [hmul0r, hadd0l]
    · simp only [hmul1r]
  · intro x y z
    change M.plus (M.plus x y) z = M.plus x (M.plus y z)
    rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> rcases h2 z with rfl | rfl <;>
      simp [hadd0l, hadd0r, h11]

/-- Definition 33.7.1: A ternar `M` is a `(\)`-ternar if it is horizontal-scale and
diagonal-scale, but is not a corps. -/
def Ternar.IsBackslashTernar (M : Ternar R) : Prop :=
  M.IsHorizScale ∧ M.IsDiagScale ∧ ¬ M.IsCorps

lemma Ternar.IsBackslashTernar.isLinear {M : Ternar R} (h : M.IsBackslashTernar) : M.IsLinear :=
  h.1.isLinear

lemma Ternar.IsBackslashTernar.isAssocDot {M : Ternar R} (h : M.IsBackslashTernar) :
    M.IsAssocDot :=
  h.1.isAssocDot

lemma Ternar.IsBackslashTernar.isAssocDit {M : Ternar R} (h : M.IsBackslashTernar) :
    M.IsAssocDit :=
  h.2.1.isAssocDit h.isLinear

lemma Ternar.IsBackslashTernar.exists_third {M : Ternar R} (h : M.IsBackslashTernar) :
    ∃ c : R, c ≠ M.zero ∧ c ≠ M.one :=
  M.exists_third_of_isHorizScale_not_isCorps h.1 h.2.2

/-- The multiplicative inverse `x⁻¹` in an associative-dot ternar, with `0⁻¹ = 0` (§33.7). -/
noncomputable def Ternar.dotInv (M : Ternar R) (x : R) : R :=
  open Classical in
  if hx : x = M.zero then M.zero
  else Classical.choose (M.operations_properties.2.2.1.2.2 x hx M.one).2.exists

lemma Ternar.dotInv_zero (M : Ternar R) : M.dotInv M.zero = M.zero := by
  simp [Ternar.dotInv]

lemma Ternar.dot_dotInv (M : Ternar R) {x : R} (hx : x ≠ M.zero) :
    M.dot x (M.dotInv x) = M.one := by
  simp only [Ternar.dotInv, dite_eq_right hx]
  exact Classical.choose_spec (M.operations_properties.2.2.1.2.2 x hx M.one).2.exists

lemma Ternar.dotInv_ne_zero (M : Ternar R) {x : R} (hx : x ≠ M.zero) :
    M.dotInv x ≠ M.zero := by
  intro h0
  have h1 := M.dot_dotInv hx
  rw [h0, (M.operations_properties.2.2.1.2.1 x).1] at h1
  exact M.zero_ne_one h1

lemma Ternar.IsAssocDot.dot_assoc {M : Ternar R} (hAD : M.IsAssocDot) (x y z : R) :
    M.dot (M.dot x y) z = M.dot x (M.dot y z) :=
  hAD x y z

lemma Ternar.dotInv_dot (M : Ternar R) (hAD : M.IsAssocDot) {x : R} (hx : x ≠ M.zero) :
    M.dot (M.dotInv x) x = M.one := by
  have h1 : M.dot (M.dot (M.dotInv x) x) (M.dotInv x) = M.dot M.one (M.dotInv x) := by
    rw [hAD.dot_assoc (M.dotInv x) x (M.dotInv x), M.dot_dotInv hx,
      (M.operations_properties.2.2.1.1 _).2, (M.operations_properties.2.2.1.1 _).1]
  exact (M.operations_properties.2.2.1.2.2 (M.dotInv x) (M.dotInv_ne_zero hx) _).1.unique h1 rfl

lemma Ternar.dotInv_unique (M : Ternar R) {x y : R} (hx : x ≠ M.zero)
    (h : M.dot x y = M.one) : y = M.dotInv x :=
  (M.operations_properties.2.2.1.2.2 x hx M.one).2.unique h (M.dot_dotInv hx)

lemma Ternar.dotInv_one (M : Ternar R) : M.dotInv M.one = M.one :=
  (M.dotInv_unique M.zero_ne_one.symm (M.operations_properties.2.2.1.1 M.one).1).symm

lemma Ternar.dotInv_dotInv (M : Ternar R) (hAD : M.IsAssocDot) (x : R) :
    M.dotInv (M.dotInv x) = x := by
  by_cases hx : x = M.zero
  · subst hx; simp [M.dotInv_zero]
  · exact (M.dotInv_unique (M.dotInv_ne_zero hx) (M.dotInv_dot hAD hx)).symm

lemma Ternar.dotInv_ne_one (M : Ternar R) (hAD : M.IsAssocDot) {x : R} (hx : x ≠ M.one) :
    M.dotInv x ≠ M.one := by
  intro h1
  have := congrArg M.dotInv h1
  rw [M.dotInv_dotInv hAD x, M.dotInv_one] at this
  exact hx this

lemma Ternar.dot_ne_zero (M : Ternar R) {x y : R} (hx : x ≠ M.zero) (hy : y ≠ M.zero) :
    M.dot x y ≠ M.zero := by
  intro h0
  exact hy ((M.operations_properties.2.2.1.2.2 x hx M.zero).2.unique h0
    (M.operations_properties.2.2.1.2.1 x).1)

lemma Ternar.dotInv_dot_mul (M : Ternar R) (hAD : M.IsAssocDot) (x y : R) :
    M.dotInv (M.dot x y) = M.dot (M.dotInv y) (M.dotInv x) := by
  by_cases hx : x = M.zero
  · subst hx
    rw [(M.operations_properties.2.2.1.2.1 y).2, M.dotInv_zero,
      (M.operations_properties.2.2.1.2.1 (M.dotInv y)).1]
  · by_cases hy : y = M.zero
    · subst hy
      rw [(M.operations_properties.2.2.1.2.1 x).1, M.dotInv_zero,
        (M.operations_properties.2.2.1.2.1 (M.dotInv x)).2]
    · symm
      apply M.dotInv_unique (M.dot_ne_zero hx hy)
      rw [hAD.dot_assoc x y, ← hAD.dot_assoc y (M.dotInv y) (M.dotInv x), M.dot_dotInv hy,
        (M.operations_properties.2.2.1.1 _).1, M.dot_dotInv hx]

lemma Ternar.dot_left_cancel (M : Ternar R) {a x y : R} (ha : a ≠ M.zero)
    (h : M.dot a x = M.dot a y) : x = y :=
  (M.operations_properties.2.2.1.2.2 a ha (M.dot a y)).2.unique h rfl

lemma Ternar.dot_right_cancel (M : Ternar R) {a x y : R} (ha : a ≠ M.zero)
    (h : M.dot x a = M.dot y a) : x = y :=
  (M.operations_properties.2.2.1.2.2 a ha (M.dot y a)).1.unique h rfl

lemma Ternar.plus_left_cancel (M : Ternar R) {a x y : R} (h : M.plus a x = M.plus a y) : x = y :=
  (M.operations_properties.1.2.2 a (M.plus a y)).unique h rfl

lemma Ternar.plus_right_cancel (M : Ternar R) {a x y : R} (h : M.plus x a = M.plus y a) : x = y :=
  (M.operations_properties.1.2.1 a (M.plus y a)).unique h rfl

/-- Right subtraction `rSub x y` is the unique `z` with `z + y = x`. -/
noncomputable def Ternar.rSub (M : Ternar R) (x y : R) : R :=
  Classical.choose (M.operations_properties.1.2.1 y x).exists

lemma Ternar.rSub_plus (M : Ternar R) (x y : R) : M.plus (M.rSub x y) y = x :=
  Classical.choose_spec (M.operations_properties.1.2.1 y x).exists

lemma Ternar.rSub_unique (M : Ternar R) {x y z : R} (h : M.plus z y = x) : z = M.rSub x y :=
  (M.operations_properties.1.2.1 y x).unique h (M.rSub_plus x y)

lemma Ternar.plus_rSub (M : Ternar R) (x y : R) : M.rSub (M.plus x y) y = x :=
  (M.rSub_unique rfl).symm

end BasicHelpers

section Prop33_7_2_and_3

variable {X : Type u} [Liner X]

/-- Proposition 33.7.2: An affine plane `X` has exact scale type `(\)` iff some ternar of `X`
is a `(\)`-ternar (assuming Corollary 38.6.2 as `hSmall7`). -/
theorem hasExactScaleType_diag_iff (hAP : IsAffinePlane X)
    (hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) :
    (∃ d : Boundary X,
      IsRelFun (hyperscaleTrace X) ∧ IsRelInj (hyperscaleTrace X) ∧
      Prod.fst '' hyperscaleTrace X = {a | a ≠ d} ∧
      Prod.snd '' hyperscaleTrace X = d.1) ↔
    ∃ (R : Type u) (M : Ternar R), M.IsBackslashTernar ∧ IsCoordinatizedBy hAP M := by
  constructor
  · rintro ⟨d, hfun, hinj, hdom, hrng⟩
    have hdiag : HasScaleTypeAtLeast X .diag :=
      ⟨d, hyperscaleTrace X, Set.Subset.rfl, hfun, hinj, hdom, hrng⟩
    obtain ⟨R, M, hLin, hAD, hDS, B, ⟨e⟩⟩ := (hasScaleTypeAtLeast_diag_iff hAP).mp hdiag
    have hHS_B : (B.toTernar hAP).IsHorizScale :=
      ((B.isHorizScale_tfae hAP).out 3 2).mp
        (And.intro (ternarEquiv_isLinear e hLin) (ternarEquiv_isAssocDot e hAD))
    have hDS_B : (B.toTernar hAP).IsDiagScale := ternarEquiv_isDiagScale e hDS
    have hNC_B : ¬ (B.toTernar hAP).IsCorps := by
      intro hC
      have hDes : IsDesarguesian X :=
        ((B.isDesarguesian_ternar_tfae hAP).out 6 1).mp
          (And.intro (ternarEquiv_isLinear e hLin) (And.intro hC.1 hC.2))
      have hT := (hyperscaleTrace_and_figure_of_isDesarguesian hAP hDes).1
      obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP d
      obtain ⟨L₁, hL₁, _⟩ := (d₁.isSpread.2 d₁.nonempty_carrier.some).exists
      have hmem1 : (d₂, L₁) ∈ hyperscaleTrace X := by
        rw [hT]; exact ⟨d₁.isSpread.1 L₁ hL₁, fun hm => h12 (Boundary.eq_of_mem_mem hL₁ hm)⟩
      have hL₁_d : L₁ ∈ d.1 := hrng ▸ ⟨(d₂, L₁), hmem1, rfl⟩
      exact hd₁ (Boundary.eq_of_mem_mem hL₁ hL₁_d)
    exact ⟨B.diag hAP, B.toTernar hAP, ⟨hHS_B, hDS_B, hNC_B⟩, B, ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, ⟨hHS, hDS, hNC⟩, B, ⟨e⟩⟩
    have hLin : M.IsLinear := hHS.isLinear
    have hAD : M.IsAssocDot := hHS.isAssocDot
    have hdiag : HasScaleTypeAtLeast X .diag :=
      (hasScaleTypeAtLeast_diag_iff hAP).mpr ⟨R, M, hLin, hAD, hDS, B, ⟨e⟩⟩
    obtain ⟨v, F, hFsub, _, hFinj, hFdom, hFrng⟩ := hdiag
    have hND : ¬ IsDesarguesian X := by
      intro hDes
      have hM_B := ((B.isDesarguesian_ternar_tfae hAP).out 1 6).mp hDes
      have hC_M : M.IsCorps :=
        ⟨⟨ternarEquiv_isLeftDistrib e.symm hM_B.2.1.1,
          ternarEquiv_isRightDistrib e.symm hM_B.2.1.2⟩,
          ⟨ternarEquiv_isAssocPlus e.symm hM_B.2.2.1,
           ternarEquiv_isAssocDot e.symm hM_B.2.2.2⟩⟩
      exact hNC hC_M
    -- F contains two pairs (d₁, L₁), (d₂, L₂) with d₁ ≠ d₂ and L₁ ≠ L₂ both in v.1
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP v
    rcases (hFdom ▸ hd₁ : d₁ ∈ Prod.fst '' F) with ⟨⟨a₁, L₁⟩, hL₁F, ha₁⟩
    dsimp only at ha₁; subst a₁
    rcases (hFdom ▸ hd₂ : d₂ ∈ Prod.fst '' F) with ⟨⟨a₂, L₂⟩, hL₂F, ha₂⟩
    dsimp only at ha₂; subst a₂
    have hL₁T : (d₁, L₁) ∈ hyperscaleTrace X := hFsub hL₁F
    have hL₂T : (d₂, L₂) ∈ hyperscaleTrace X := hFsub hL₂F
    have hL₁v : L₁ ∈ v.1 := hFrng ▸ ⟨(d₁, L₁), hL₁F, rfl⟩
    have hL₂v : L₂ ∈ v.1 := hFrng ▸ ⟨(d₂, L₂), hL₂F, rfl⟩
    have hL₁₂ : L₁ ≠ L₂ := fun heq => h12 (hFinj d₁ d₂ L₁ hL₁F (heq ▸ hL₂F))
    rcases hyperscaleTrace_cases hAP hSmall7 with
      ⟨_, hT0⟩ | ⟨_, a, L, _, _, hT1⟩ | ⟨_, a, p, hT12⟩ | ⟨_, a, L, _, hT21⟩ |
      ⟨_, d, hfun, hinj, hdom, hrng⟩ | ⟨_, L, Λ, hL, hΛ, hconc, hT22⟩ |
      ⟨_, a, b, hab, hT23⟩ | ⟨_, hinv, _, _, p, hTinv1⟩ | ⟨_, hinv, _, _, hTinv2⟩ | ⟨_, hTall⟩
    · rw [hT0] at hL₁T; exact hL₁T.elim
    · rw [hT1] at hL₁T hL₂T
      exact (h12 ((Prod.mk.inj hL₁T).1.trans (Prod.mk.inj hL₂T).1.symm)).elim
    · rw [hT12] at hL₁T hL₂T
      exact (h12 (hL₁T.1.trans hL₂T.1.symm)).elim
    · rw [hT21] at hL₁T hL₂T
      exact (hL₁₂ (hL₁T.2.trans hL₂T.2.symm)).elim
    · exact ⟨d, hfun, hinj, hdom, hrng⟩
    · exfalso
      rw [hT22] at hL₁T hL₂T
      have hdisj : L₁ ∩ L₂ = ∅ := by
        have hpar := (hAP.direction_eq_iff (v.isSpread.1 L₁ hL₁v) (v.isSpread.1 L₂ hL₂v)).mp
          ((hAP.direction_eq_of_mem hL₁v).trans (hAP.direction_eq_of_mem hL₂v).symm)
        rcases (hAP.isParallel_iff (v.isSpread.1 L₁ hL₁v) (v.isSpread.1 L₂ hL₂v)).mp hpar with
          heq | hd
        · exact (hL₁₂ heq).elim
        · exact hd
      rcases hL₁T with h1 | h1 <;> rcases hL₂T with h2 | h2
      · exact h12 ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
      · obtain ⟨o, hoL, hoΛ⟩ := hconc.2.2.exists
        exact not_mem_of_inter_eq_empty hdisj ((Prod.mk.inj h1).2.symm ▸ hoΛ)
          ((Prod.mk.inj h2).2.symm ▸ hoL)
      · obtain ⟨o, hoL, hoΛ⟩ := hconc.2.2.exists
        exact not_mem_of_inter_eq_empty hdisj ((Prod.mk.inj h1).2.symm ▸ hoL)
          ((Prod.mk.inj h2).2.symm ▸ hoΛ)
      · exact h12 ((Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm)
    · exfalso
      rw [hT23] at hL₁T hL₂T
      rcases hL₁T with ⟨rfl, hL₁a⟩ | ⟨rfl, hL₁b⟩ <;> rcases hL₂T with ⟨rfl, hL₂a⟩ | ⟨rfl, hL₂b⟩
      · exact h12 rfl
      · exact hab ((Boundary.eq_of_mem_mem hL₁a hL₁v).trans (Boundary.eq_of_mem_mem hL₂b hL₂v).symm)
      · exact hab ((Boundary.eq_of_mem_mem hL₂a hL₂v).trans (Boundary.eq_of_mem_mem hL₁b hL₁v).symm)
      · exact h12 rfl
    · exfalso
      have hf1 : (d₁, v) ∈ hyperscaleFigure X := ⟨L₁, hL₁v, hL₁T⟩
      have hf2 : (d₂, v) ∈ hyperscaleFigure X := ⟨L₂, hL₂v, hL₂T⟩
      exact h12 (hinv.1 v d₁ d₂ ((hinv.2 _ _).mp hf1) ((hinv.2 _ _).mp hf2))
    · exfalso
      have hf1 : (d₁, v) ∈ hyperscaleFigure X := ⟨L₁, hL₁v, hL₁T⟩
      have hf2 : (d₂, v) ∈ hyperscaleFigure X := ⟨L₂, hL₂v, hL₂T⟩
      exact h12 (hinv.1 v d₁ d₂ ((hinv.2 _ _).mp hf1) ((hinv.2 _ _).mp hf2))
    · exfalso
      apply hND
      have hall : HasScaleTypeAtLeast X .desarg := fun d L hL hLd => by
        rw [hTall]; exact ⟨hL, hLd⟩
      obtain ⟨R', M', hL', hD', hA', B', ⟨e'⟩⟩ := (hasScaleTypeAtLeast_desarg_iff hAP).mp hall
      exact ((B'.isDesarguesian_ternar_tfae hAP).out 6 1).mp
        (And.intro (ternarEquiv_isLinear e' hL')
          (And.intro (And.intro (ternarEquiv_isLeftDistrib e' hD'.1)
            (ternarEquiv_isRightDistrib e' hD'.2))
            (And.intro (ternarEquiv_isAssocPlus e' hA'.1) (ternarEquiv_isAssocDot e' hA'.2))))

/-- Proposition 33.7.3: If `M` is a `(\)`-ternar, then the hyperscale trace of `TernarPlane M`
is `{(dir(L_{x⁻¹, 0}), V_x) | x ∈ R}` (assuming Corollary 38.6.2 as `hSmall7`). -/
theorem hyperscaleTrace_ternarPlane_of_isBackslash {R : Type u} {M : Ternar R}
    (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :
    let hAP := (TernarPlane.ternarPlane_isAffinePlane M hB.exists_third).1
    hyperscaleTrace (TernarPlane M) =
      {q | ∃ x : R,
        q = (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv x) M.zero),
          TernarPlane.vertLine M x)} := by
  intro hAP
  have hLin : M.IsLinear := hB.isLinear
  have hAD : M.IsAssocDot := hB.isAssocDot
  have h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one := hB.exists_third
  have hdot1l : ∀ a, M.dot M.one a = a := fun a => (M.operations_properties.2.2.1.1 a).1
  have hdot0l : ∀ a, M.dot M.zero a = M.zero := fun a => (M.operations_properties.2.2.1.2.1 a).2
  have hplus0r : ∀ a, M.plus a M.zero = a := fun a => (M.operations_properties.1.1 a).2
  -- First show {(x⁻¹_‖, V_x) | x : R} ⊆ hyperscaleTrace (TernarPlane M)
  have hsub : {q | ∃ x : R,
      q = (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv x) M.zero),
        TernarPlane.vertLine M x)} ⊆ hyperscaleTrace (TernarPlane M) := by
    let B := TernarPlane.canonBase M h3
    have e := TernarPlane.baseTernarEquiv M h3
    have hHS_B : B.IsHorizScale :=
      ((B.isHorizScale_tfae hAP).out 3 1).mp
        (And.intro (ternarEquiv_isLinear e.symm hLin) (ternarEquiv_isAssocDot e.symm hAD))
    obtain ⟨_, hDS_B⟩ : B.IsHorizScale ∧ B.IsDiagScale hAP :=
      ((B.isHorizScale_and_isDiagScale_tfae hAP).out 3 1).mp
        (And.intro (ternarEquiv_isLinear e.symm hLin)
          (And.intro (ternarEquiv_isAssocDot e.symm hAD)
            (ternarEquiv_isDiagScale e.symm hB.2.1)))
    have h0_line : line B.o B.u = TernarPlane.nonVertLine M M.zero M.zero := by
      have h1 := TernarPlane.line_eq_nonVertLine M (a := M.zero) (b := M.zero)
        (x₁ := M.zero) (x₂ := M.one) M.zero_ne_one
      simpa [B, TernarPlane.canonBase, TernarPlane.canonO, TernarPlane.canonU,
        M.t1_zero_right] using h1
    have hV0_line : line B.o B.w = TernarPlane.vertLine M M.zero := by
      have h1 := TernarPlane.line_eq_vertLine M (c := M.zero) (y₁ := M.zero) (y₂ := M.one)
        M.zero_ne_one
      simpa [B, TernarPlane.canonBase, TernarPlane.canonO, TernarPlane.canonW] using h1
    have hpair0 : (hAP.direction (TernarPlane.isLine_nonVertLine M M.zero M.zero),
        TernarPlane.vertLine M M.zero) ∈ hyperscaleTrace (TernarPlane M) := by
      have hp := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS_B
      simpa [h0_line, hV0_line] using hp
    have h1_line : B.diag hAP = TernarPlane.nonVertLine M M.one M.zero :=
      TernarPlane.canonBase_diag M h3
    have hV1_line : line B.u (B.diunit hAP) = TernarPlane.vertLine M M.one := by
      rw [TernarPlane.canonBase_diunit M h3]
      exact TernarPlane.line_eq_vertLine M M.zero_ne_one
    have hpair1 : (hAP.direction (TernarPlane.isLine_nonVertLine M M.one M.zero),
        TernarPlane.vertLine M M.one) ∈ hyperscaleTrace (TernarPlane M) := by
      have hp := (B.isDiagScale_iff_mem_hyperscaleTrace hAP).mp hDS_B
      simpa [h1_line, hV1_line] using hp
    rintro q ⟨c, rfl⟩
    by_cases hc : c = M.zero
    · subst hc; rwa [M.dotInv_zero]
    · obtain ⟨Φ, hΦ⟩ := ((M.horizScale_tfae h3 hc).out 3 2).mp (fun u a b => hB.1 u a b c)
      have hΦ_V1 : Φ '' TernarPlane.vertLine M M.one = TernarPlane.vertLine M c := by
        ext p
        simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq, rfl⟩
          rw [hΦ q, hq, hdot1l]
        · intro hp
          refine ⟨((M.one, p.2) : TernarPlane M), rfl, ?_⟩
          exact (hΦ ((M.one, p.2) : TernarPlane M)).trans (Prod.ext (by rw [hdot1l, hp]) rfl)
      have hΦ_L1 : Φ '' TernarPlane.nonVertLine M M.one M.zero =
          TernarPlane.nonVertLine M (M.dotInv c) M.zero := by
        have h11 : ((M.one, M.one) : TernarPlane M) ∈ TernarPlane.nonVertLine M M.one M.zero := by
          change M.one = M.T M.one M.one M.zero; exact (M.t1_one_right M.one).symm
        have h00 : ((M.zero, M.zero) : TernarPlane M) ∈ TernarPlane.nonVertLine M M.one M.zero := by
          change M.zero = M.T M.zero M.one M.zero; exact (M.t1_zero_left M.one M.zero).symm
        have hΦ00 : Φ (M.zero, M.zero) = (M.zero, M.zero) :=
          (hΦ (M.zero, M.zero)).trans (Prod.ext (hdot0l c) rfl)
        have hΦ11 : Φ (M.one, M.one) = (c, M.one) :=
          (hΦ (M.one, M.one)).trans (Prod.ext (hdot1l c) rfl)
        let p0 : TernarPlane M := (M.zero, M.zero)
        let p1 : TernarPlane M := (M.one, M.one)
        let pc : TernarPlane M := (c, M.one)
        have hne : p0 ≠ p1 := fun h => M.zero_ne_one (congrArg Prod.fst h)
        have hne' : p0 ≠ pc := fun h => hc (congrArg Prod.fst h).symm
        have hmem0 : p0 ∈ TernarPlane.nonVertLine M (M.dotInv c) M.zero := by
          change M.zero = M.T M.zero (M.dotInv c) M.zero; exact (M.t1_zero_left _ _).symm
        have hmem1 : pc ∈ TernarPlane.nonVertLine M (M.dotInv c) M.zero := by
          change M.one = M.T c (M.dotInv c) M.zero; exact (M.dot_dotInv hc).symm
        rw [← (TernarPlane.isLine_nonVertLine M M.one M.zero).line_eq h00 h11 hne,
          Φ.image_line p0 p1, hΦ00, hΦ11,
          (TernarPlane.isLine_nonVertLine M (M.dotInv c) M.zero).line_eq hmem0 hmem1 hne']
      have himg := hpair1.image Φ
      have hdir : Φ.mapBoundary (hAP.direction (TernarPlane.isLine_nonVertLine M M.one M.zero)) =
          hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv c) M.zero) := by
        rw [Φ.mapBoundary_direction hAP (TernarPlane.isLine_nonVertLine M M.one M.zero)]
        simp only [hΦ_L1]
      rwa [hdir, hΦ_V1] at himg
  -- By Proposition 33.7.2, hyperscaleTrace (TernarPlane M) is a function with dom = ∂X \ {v}
  have hex : ∃ (R' : Type u) (M' : Ternar R'),
      M'.IsBackslashTernar ∧ IsCoordinatizedBy hAP M' :=
    ⟨R, M, hB, TernarPlane.canonBase M h3, ⟨(TernarPlane.baseTernarEquiv M h3).symm⟩⟩
  obtain ⟨v, hfun, hinj, hdom, hrng⟩ := (hasExactScaleType_diag_iff hAP hSmall7).mpr hex
  have hv_eq : v = hAP.direction (TernarPlane.isLine_vertLine M M.zero) := by
    have hV0_mem : TernarPlane.vertLine M M.zero ∈ v.1 :=
      hrng ▸ ⟨(_, TernarPlane.vertLine M M.zero), hsub ⟨M.zero, rfl⟩, rfl⟩
    exact (hAP.direction_eq_of_mem hV0_mem).symm
  refine Set.Subset.antisymm ?_ hsub
  rintro ⟨d, L⟩ hpair
  have hdv : d ≠ v := by
    have hm : d ∈ Prod.fst '' hyperscaleTrace (TernarPlane M) := ⟨(d, L), hpair, rfl⟩
    rwa [hdom] at hm
  -- Every direction ≠ v is dir(L_{a, 0}) for some a : R
  obtain ⟨L₀, hL₀d, h00⟩ := (d.isSpread.2 (M.zero, M.zero)).exists
  have hL₀_line : IsLine L₀ := d.isSpread.1 L₀ hL₀d
  have hL₀_nonVert : ∃ a : R, L₀ = TernarPlane.nonVertLine M a M.zero := by
    rw [TernarPlane.isLine_iff] at hL₀_line
    rcases hL₀_line with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
    · exfalso
      have hc0 : c = M.zero := (h00 : M.zero = c).symm
      subst hc0
      exact hdv (Boundary.eq_of_mem_mem hL₀d (hv_eq ▸ hAP.mem_direction_self _))
    · have hb0 : b = M.zero := by
        have h : M.zero = M.T M.zero a b := h00
        rw [M.t1_zero_left] at h
        exact h.symm
      subst hb0
      exact ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := hL₀_nonVert
  have hd_eq : d = hAP.direction (TernarPlane.isLine_nonVertLine M a M.zero) :=
    (hAP.direction_eq_of_mem hL₀d).symm
  have hpair' : (d, TernarPlane.vertLine M (M.dotInv a)) ∈ hyperscaleTrace (TernarPlane M) := by
    have h1 := hsub ⟨M.dotInv a, rfl⟩
    rwa [M.dotInv_dotInv hAD a, ← hd_eq] at h1
  have hL_eq : L = TernarPlane.vertLine M (M.dotInv a) := hfun d L _ hpair hpair'
  exact ⟨M.dotInv a, Prod.ext (by rw [M.dotInv_dotInv hAD a, hd_eq]) hL_eq⟩

end Prop33_7_2_and_3

section Prop33_7_4

variable {R : Type u}

/-- Proposition 33.7.4 (1)–(8) for a `(\)`-ternar `M` (assuming Corollary 38.6.2 on
`TernarPlane M` as `hSmall7`). -/
theorem isBackslash_identities {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :
    (∀ a b c x : R,
      M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x (M.dit a c)) b)) =
      M.plus (M.dot (M.dit c x) a) (M.lSub (M.dot c a) (M.plus c b))) ∧
    (∀ c b x : R,
      M.plus c (M.lSub (M.dot x c) (M.plus x b)) = M.plus (M.dit c x) b) ∧
    (∀ c : R, c ≠ M.zero → c ≠ M.one →
      M.plus c (M.dotInv c) = M.one ∧ M.dit c (M.dotInv c) = M.zero) ∧
    (∀ c : R,
      M.dit (M.dit c (M.dotInv c)) c = c ∧ M.dit (M.dit (M.dotInv c) c) (M.dotInv c) = M.dotInv c) ∧
    (∀ a b : R,
      M.plus M.one a = M.plus a M.one ∧ M.plus (M.plus a b) M.one = M.plus a (M.plus b M.one)) ∧
    (∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ b : R,
      M.plus c (M.plus (M.dotInv c) b) = M.plus M.one b) ∧
    (∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ α b x : R,
      M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x α) b)) =
      M.plus (M.dot (M.dit c x) (M.dit α (M.dotInv c)))
        (M.lSub (M.dotInv c) (M.plus (M.dot (M.dotInv c) α) b))) ∧
    (∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ p : R,
      M.dot c (M.dit (M.dot c p) (M.dotInv c)) = M.plus c (M.lSub p (M.dotInv c))) := by
  have hLin : M.IsLinear := hB.isLinear
  have hAD : M.IsAssocDot := hB.isAssocDot
  have h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one := hB.exists_third
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  have hT := hyperscaleTrace_ternarPlane_of_isBackslash hB hSmall7
  have hadd0l : ∀ x, M.plus M.zero x = x := fun x => (M.operations_properties.1.1 x).1
  have hadd0r : ∀ x, M.plus x M.zero = x := fun x => (M.operations_properties.1.1 x).2
  have hmul0r : ∀ x, M.dot x M.zero = M.zero := fun x => (M.operations_properties.2.2.1.2.1 x).1
  have hmul0l : ∀ x, M.dot M.zero x = M.zero := fun x => (M.operations_properties.2.2.1.2.1 x).2
  have hmul1l : ∀ x, M.dot M.one x = x := fun x => (M.operations_properties.2.2.1.1 x).1
  have hmul1r : ∀ x, M.dot x M.one = x := fun x => (M.operations_properties.2.2.1.1 x).2
  -- (1) directly from M.IsDiagScale
  have h1 : ∀ a b c x : R,
      M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x (M.dit a c)) b)) =
      M.plus (M.dot (M.dit c x) a) (M.lSub (M.dot c a) (M.plus c b)) := hB.2.1
  -- (2) set a = 1 in (1)
  have h2 : ∀ c b x : R,
      M.plus c (M.lSub (M.dot x c) (M.plus x b)) = M.plus (M.dit c x) b := by
    intro c b x
    have := h1 M.one b c x
    rw [M.dit_one_left, hmul1r, hmul1r, hmul1r, M.lSub_plus] at this
    exact this
  -- (3) a + a⁻¹ = 1 and c ∘ c⁻¹ = 0
  have h3_add : ∀ a : R, a ≠ M.zero → a ≠ M.one → M.plus a (M.dotInv a) = M.one := by
    intro a ha0 ha1
    set L1 := TernarPlane.nonVertLine M M.one (M.lSub a M.one)
    have ha1_mem : (a, M.one) ∈ L1 := by
      change M.one = M.T a M.one (M.lSub a M.one)
      exact (M.plus_lSub a M.one).symm
    -- Find unique x with (x, a⁻¹) ∈ L1
    obtain ⟨x, hx, _⟩ := M.operations_properties.1.2.1 (M.lSub a M.one) (M.dotInv a)
    have hx_mem : (x, M.dotInv a) ∈ L1 := by
      change M.dotInv a = M.T x M.one (M.lSub a M.one)
      exact hx.symm
    have hx_ne_one : x ≠ M.one := by
      intro hx1; subst hx1
      have h1a : M.plus M.one (M.lSub a M.one) = M.dotInv a := hx
      have hmem1 : (M.one, M.dotInv a) ∈ TernarPlane.nonVertLine M (M.dotInv a) M.zero := by
        change M.dotInv a = M.T M.one (M.dotInv a) M.zero
        exact (hmul1l (M.dotInv a)).symm
      have hmem2 : (a, M.one) ∈ TernarPlane.nonVertLine M (M.dotInv a) M.zero := by
        change M.one = M.T a (M.dotInv a) M.zero
        exact (M.dot_dotInv ha0).symm
      have hEq : L1 = TernarPlane.nonVertLine M (M.dotInv a) M.zero :=
        (TernarPlane.isLine_nonVertLine M M.one (M.lSub a M.one)).eq_of_mem_two
          (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero) ha1_mem hx_mem hmem2 hmem1
          (fun heq => ha1 (congrArg Prod.fst heq))
      have h0_mem : ((M.zero, M.zero) : TernarPlane M) ∈ L1 := by
        rw [hEq]
        change M.zero = M.T M.zero (M.dotInv a) M.zero
        exact (M.t1_zero_left (M.dotInv a) M.zero).symm
      have h0_eq : M.zero = M.lSub a M.one := by
        have h : M.zero = M.T M.zero M.one (M.lSub a M.one) := h0_mem
        rwa [M.t1_zero_left] at h
      have ha_eq : a = M.one := by
        have := M.plus_lSub a M.one
        rw [← h0_eq, hadd0r] at this
        exact this
      exact ha1 ha_eq
    have hx0 : x = M.zero := by
      by_contra hx0
      have hpair1 : (hAP.direction (TernarPlane.isLine_nonVertLine M M.one M.zero),
          TernarPlane.vertLine M M.one) ∈ hyperscaleTrace (TernarPlane M) := by
        rw [hT]; exact ⟨M.one, by rw [M.dotInv_one]⟩
      have hL1_dir : L1 ∈ (hAP.direction (TernarPlane.isLine_nonVertLine M M.one M.zero)).1 := by
        refine ⟨TernarPlane.isLine_nonVertLine M M.one (M.lSub a M.one), ?_⟩
        rw [hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M M.one (M.lSub a M.one))
          (TernarPlane.isLine_nonVertLine M M.one M.zero)]
        by_cases hb : M.lSub a M.one = M.zero
        · left; simp [hb]
        · right
          ext p
          simp only [Set.mem_inter_iff, TernarPlane.nonVertLine, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro h1' h2'
          rw [h1'] at h2'
          exact hb ((M.operations_properties.1.2.2 p.1 _).unique h2' rfl)
      obtain ⟨Φ, hΦ_ax, hΦ_V1⟩ := hpair1.2.2 L1 hL1_dir (a, M.one) ha1_mem (x, M.dotInv a) hx_mem
        (fun h => ha1 h) (fun h => hx_ne_one h)
      have hpair0 : (hAP.direction (TernarPlane.isLine_nonVertLine M M.zero M.zero),
          TernarPlane.vertLine M M.zero) ∈ hyperscaleTrace (TernarPlane M) := by
        rw [hT]; exact ⟨M.zero, by rw [M.dotInv_zero]⟩
      have hH_dir : TernarPlane.nonVertLine M M.zero (M.dotInv a) ∈
          (hAP.direction (TernarPlane.isLine_nonVertLine M M.zero M.zero)).1 := by
        refine ⟨TernarPlane.isLine_nonVertLine M M.zero (M.dotInv a), ?_⟩
        rw [hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M M.zero (M.dotInv a))
          (TernarPlane.isLine_nonVertLine M M.zero M.zero)]
        right
        ext p
        simp only [Set.mem_inter_iff, TernarPlane.nonVertLine, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro h1' h2'
        rw [M.t1_zero_right] at h1' h2'
        exact M.dotInv_ne_zero ha0 (h1'.symm.trans h2')
      obtain ⟨Ψ, hΨ_xa, hΨ_V0⟩ := hpair0.2.2 (TernarPlane.nonVertLine M M.zero (M.dotInv a))
        hH_dir (x, M.dotInv a) (by change M.dotInv a = M.T x M.zero (M.dotInv a)
                                   exact (M.t1_zero_right x (M.dotInv a)).symm)
        (a, M.dotInv a) (by change M.dotInv a = M.T a M.zero (M.dotInv a)
                            exact (M.t1_zero_right a (M.dotInv a)).symm)
        (fun h => hx0 h) (fun h => ha0 h)
      have hpar_vert : ∀ c₁ c₂ : R,
          IsParallel (TernarPlane.vertLine M c₁) (TernarPlane.vertLine M c₂) := fun c₁ c₂ => by
        rw [hAP.isParallel_iff (TernarPlane.isLine_vertLine M c₁)
          (TernarPlane.isLine_vertLine M c₂)]
        by_cases h : c₁ = c₂
        · exact Or.inl (by subst h; rfl)
        · right
          ext p
          simp only [Set.mem_inter_iff, TernarPlane.vertLine, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          exact fun h1' h2' => h (h1'.symm.trans h2')
      have hΦ_Va : Φ '' TernarPlane.vertLine M a = TernarPlane.vertLine M x := by
        have hpar := hpar_vert a M.one
        have hΦ_V1_eq : Φ '' TernarPlane.vertLine M M.one = TernarPlane.vertLine M M.one := by
          ext z; constructor
          · rintro ⟨w, hw, rfl⟩; rwa [hΦ_V1 hw]
          · intro hz; exact ⟨z, hz, hΦ_V1 hz⟩
        have hpar' : IsParallel (Φ '' TernarPlane.vertLine M a) (TernarPlane.vertLine M x) :=
          hAP.isParallel_trans ((Φ.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M a))
            (TernarPlane.isLine_vertLine M M.one) (TernarPlane.isLine_vertLine M x)
            (hΦ_V1_eq ▸ Φ.isParallel_image hpar) (hpar_vert M.one x)
        exact (isParallel_iff_eq_of_inter_nonempty
          (isFlat_of_isLine ((Φ.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M a)))
          (isFlat_of_isLine (TernarPlane.isLine_vertLine M x))
          ⟨(x, M.dotInv a), ⟨(a, M.one), rfl, hΦ_ax⟩, rfl⟩).mp hpar'
      have hΨ_Vx : Ψ '' TernarPlane.vertLine M x = TernarPlane.vertLine M a := by
        have hpar := hpar_vert x M.zero
        have hΨ_V0_eq : Ψ '' TernarPlane.vertLine M M.zero = TernarPlane.vertLine M M.zero := by
          ext z; constructor
          · rintro ⟨w, hw, rfl⟩; rwa [hΨ_V0 hw]
          · intro hz; exact ⟨z, hz, hΨ_V0 hz⟩
        have hpar' : IsParallel (Ψ '' TernarPlane.vertLine M x) (TernarPlane.vertLine M a) :=
          hAP.isParallel_trans ((Ψ.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x))
            (TernarPlane.isLine_vertLine M M.zero) (TernarPlane.isLine_vertLine M a)
            (hΨ_V0_eq ▸ Ψ.isParallel_image hpar) (hpar_vert M.zero a)
        exact (isParallel_iff_eq_of_inter_nonempty
          (isFlat_of_isLine ((Ψ.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)))
          (isFlat_of_isLine (TernarPlane.isLine_vertLine M a))
          ⟨(a, M.dotInv a), ⟨(x, M.dotInv a), rfl, hΨ_xa⟩, rfl⟩).mp hpar'
      -- Now (Ψ * Φ) '' V_a = V_a, so (Ψ * Φ) fixes dir(L_{a⁻¹, 0})
      have hpair_a : (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero),
          TernarPlane.vertLine M a) ∈ hyperscaleTrace (TernarPlane M) := by
        rw [hT]; exact ⟨a, rfl⟩
      have himg : ((Ψ * Φ).mapBoundary
          (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero)),
          TernarPlane.vertLine M a) ∈ hyperscaleTrace (TernarPlane M) := by
        have h := hpair_a.image (Ψ * Φ)
        rw [LinerEquiv.mul_image, hΦ_Va, hΨ_Vx] at h
        exact h
      rw [hT] at himg
      rcases himg with ⟨c, hc_eq⟩
      have hca : c = a := by
        have hVeq := (Prod.mk.inj hc_eq).2
        have hmem : (a, M.zero) ∈ TernarPlane.vertLine M c := hVeq ▸ (rfl : a = a)
        exact hmem.symm
      subst c
      have hdir_fix : (Ψ * Φ).mapBoundary
          (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero)) =
          hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero) :=
        (Prod.mk.inj hc_eq).1
      -- On the other hand, Φ maps L_{a⁻¹, 0} to the horizontal line y = a⁻¹
      have hΦ_La : Φ '' TernarPlane.nonVertLine M (M.dotInv a) M.zero =
          TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
        let p1 : TernarPlane M := (M.one, M.dotInv a)
        let pa : TernarPlane M := (a, M.one)
        let px : TernarPlane M := (x, M.dotInv a)
        have h1mem : p1 ∈ TernarPlane.nonVertLine M (M.dotInv a) M.zero := by
          change M.dotInv a = M.T M.one (M.dotInv a) M.zero; exact (hmul1l _).symm
        have hamem : pa ∈ TernarPlane.nonVertLine M (M.dotInv a) M.zero := by
          change M.one = M.T a (M.dotInv a) M.zero; exact (M.dot_dotInv ha0).symm
        have hΦ1 : Φ p1 = p1 := hΦ_V1 rfl
        have hne1 : p1 ≠ pa := fun h => ha1 (congrArg Prod.fst h).symm
        have hne2 : p1 ≠ px := fun h => hx_ne_one (congrArg Prod.fst h).symm
        have h1H : p1 ∈ TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
          change M.dotInv a = M.T M.one M.zero (M.dotInv a)
          exact (M.t1_zero_right M.one (M.dotInv a)).symm
        have hxH : px ∈ TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
          change M.dotInv a = M.T x M.zero (M.dotInv a)
          exact (M.t1_zero_right x (M.dotInv a)).symm
        rw [← (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero).line_eq h1mem hamem hne1,
          Φ.image_line p1 pa, hΦ1, hΦ_ax,
          (TernarPlane.isLine_nonVertLine M M.zero (M.dotInv a)).line_eq h1H hxH hne2]
      have hΨ_H : Ψ '' TernarPlane.nonVertLine M M.zero (M.dotInv a) =
          TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
        let p0 : TernarPlane M := (M.zero, M.dotInv a)
        let px : TernarPlane M := (x, M.dotInv a)
        let pa' : TernarPlane M := (a, M.dotInv a)
        have h0mem : p0 ∈ TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
          change M.dotInv a = M.T M.zero M.zero (M.dotInv a)
          exact (M.t1_zero_right M.zero (M.dotInv a)).symm
        have hxmem : px ∈ TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
          change M.dotInv a = M.T x M.zero (M.dotInv a)
          exact (M.t1_zero_right x (M.dotInv a)).symm
        have hamem' : pa' ∈ TernarPlane.nonVertLine M M.zero (M.dotInv a) := by
          change M.dotInv a = M.T a M.zero (M.dotInv a)
          exact (M.t1_zero_right a (M.dotInv a)).symm
        have hΨ0 : Ψ p0 = p0 := hΨ_V0 rfl
        have hne1 : p0 ≠ px := fun h => hx0 (congrArg Prod.fst h).symm
        have hne2 : p0 ≠ pa' := fun h => ha0 (congrArg Prod.fst h).symm
        calc Ψ '' TernarPlane.nonVertLine M M.zero (M.dotInv a)
            = Ψ '' line p0 px := by
              rw [(TernarPlane.isLine_nonVertLine M M.zero (M.dotInv a)).line_eq h0mem hxmem hne1]
          _ = line (Ψ p0) (Ψ px) := Ψ.image_line p0 px
          _ = line p0 pa' := by rw [hΨ0, hΨ_xa]
          _ = TernarPlane.nonVertLine M M.zero (M.dotInv a) :=
              (TernarPlane.isLine_nonVertLine M M.zero (M.dotInv a)).line_eq h0mem hamem' hne2
      have hdir_H : (Ψ * Φ).mapBoundary
          (hAP.direction (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero)) =
          hAP.direction (TernarPlane.isLine_nonVertLine M M.zero M.zero) := by
        rw [(Ψ * Φ).mapBoundary_direction hAP
          (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero)]
        simp only [LinerEquiv.mul_image, hΦ_La, hΨ_H]
        exact (hAP.direction_eq_iff _ _).mpr hH_dir.2
      have hpar_eq := (hAP.direction_eq_iff _ _).mp (hdir_fix.symm.trans hdir_H)
      have heq_lines := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine (TernarPlane.isLine_nonVertLine M (M.dotInv a) M.zero))
        (isFlat_of_isLine (TernarPlane.isLine_nonVertLine M M.zero M.zero))
        ⟨(M.zero, M.zero),
          by change M.zero = M.T M.zero (M.dotInv a) M.zero; exact (M.t1_zero_left _ _).symm,
          by change M.zero = M.T M.zero M.zero M.zero; exact (M.t1_zero_left _ _).symm⟩).mp hpar_eq
      have hmem : (M.one, M.dotInv a) ∈ TernarPlane.nonVertLine M M.zero M.zero :=
        heq_lines ▸ (by change M.dotInv a = M.T M.one (M.dotInv a) M.zero; exact (hmul1l _).symm)
      have h0' : M.dotInv a = M.zero := by
        have h : M.dotInv a = M.T M.one M.zero M.zero := hmem
        rwa [M.t1_zero_right] at h
      exact M.dotInv_ne_zero ha0 h0'
    subst hx0
    rw [hadd0l] at hx
    rw [← hx, M.plus_lSub]
  have h3_dit : ∀ c : R, c ≠ M.zero → c ≠ M.one → M.dit c (M.dotInv c) = M.zero := by
    intro c hc0 hc1
    have h := h2 c c (M.dotInv c)
    have hci_add : M.plus (M.dotInv c) c = M.one := by
      have h' := h3_add (M.dotInv c) (M.dotInv_ne_zero hc0) (M.dotInv_ne_one hAD hc1)
      rwa [M.dotInv_dotInv hAD c] at h'
    rw [M.dotInv_dot hAD hc0, hci_add, M.lSub_self, hadd0r] at h
    exact M.plus_right_cancel (h.symm.trans (hadd0l c).symm)
  -- (4) c ∘ c⁻¹ ∘ c = c and c⁻¹ ∘ c ∘ c⁻¹ = c⁻¹
  have h4 : ∀ c : R,
      M.dit (M.dit c (M.dotInv c)) c = c ∧
      M.dit (M.dit (M.dotInv c) c) (M.dotInv c) = M.dotInv c := by
    intro c
    by_cases hc0 : c = M.zero
    · subst hc0; simp [M.dotInv_zero, M.dit_zero_left]
    · by_cases hc1 : c = M.one
      · subst hc1; simp [M.dotInv_one, M.dit_one_left]
      · constructor
        · rw [h3_dit c hc0 hc1, M.dit_zero_left]
        · have h := h3_dit (M.dotInv c) (M.dotInv_ne_zero hc0) (M.dotInv_ne_one hAD hc1)
          rw [M.dotInv_dotInv hAD c] at h
          rw [h, M.dit_zero_left]
  -- (5) 1 + a = a + 1 and (a + b) + 1 = a + (b + 1)
  have h5_left : ∀ c d : R, M.plus c (M.plus M.one d) = M.plus M.one (M.plus c d) := by
    intro c d
    by_cases hc0 : c = M.zero
    · subst hc0; simp [hadd0l]
    · by_cases hc1 : c = M.one
      · subst hc1; rfl
      · have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
        have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
        have hdit0 : M.dit (M.dotInv c) c = M.zero := by
          have h := h3_dit (M.dotInv c) hci0 hci1
          rwa [M.dotInv_dotInv hAD c] at h
        have h := h1 (M.dotInv c) (M.plus M.one d) c (M.dotInv c)
        rw [hdit0, hmul0r, hadd0l, M.dotInv_dot hAD hc0, M.lSub_plus,
          h3_dit c hc0 hc1, hmul0l, hadd0l, M.dot_dotInv hc0] at h
        exact (M.plus_lSub M.one (M.plus c (M.plus M.one d))).symm.trans
          (congrArg (M.plus M.one) h.symm)
  have h5 : ∀ a b : R,
      M.plus M.one a = M.plus a M.one ∧ M.plus (M.plus a b) M.one = M.plus a (M.plus b M.one) := by
    have hcomm1 : ∀ a : R, M.plus M.one a = M.plus a M.one := fun a => by
      have h := h5_left a M.zero
      rw [hadd0r, hadd0r] at h
      exact h.symm
    intro a b
    refine ⟨hcomm1 a, ?_⟩
    rw [← hcomm1 (M.plus a b), ← h5_left a b, hcomm1 b]
  -- (6) c + (c⁻¹ + b) = 1 + b
  have h6 : ∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ b : R,
      M.plus c (M.plus (M.dotInv c) b) = M.plus M.one b := by
    intro c hc0 hc1 b
    have h := h2 c b (M.dotInv c)
    rw [M.dotInv_dot hAD hc0, h3_dit c hc0 hc1, hadd0l] at h
    calc M.plus c (M.plus (M.dotInv c) b)
        = M.plus c (M.plus M.one (M.lSub M.one (M.plus (M.dotInv c) b))) := by rw [M.plus_lSub]
      _ = M.plus M.one (M.plus c (M.lSub M.one (M.plus (M.dotInv c) b))) := h5_left c _
      _ = M.plus M.one b := by rw [h]
  -- (7) c + x·c ∓ (x·α + b) = (c ∘ x)·(α ∘ c⁻¹) + c⁻¹ ∓ (c⁻¹·α + b)
  have h7 : ∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ α b x : R,
      M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x α) b)) =
      M.plus (M.dot (M.dit c x) (M.dit α (M.dotInv c)))
        (M.lSub (M.dotInv c) (M.plus (M.dot (M.dotInv c) α) b)) := by
    intro c hc0 hc1 α b x
    set a := M.dit α (M.dotInv c)
    have hα : M.dit a c = α := by
      have h := hB.isAssocDit α (M.dotInv c) c
      rw [h]
      have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
      have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
      have hdit0 : M.dit (M.dotInv c) c = M.zero := by
        have h' := h3_dit (M.dotInv c) hci0 hci1
        rwa [M.dotInv_dotInv hAD c] at h'
      rw [hdit0, M.dit_zero_right]
    have h_x := h1 a b c (M.dotInv c)
    rw [hα, M.dotInv_dot hAD hc0, h3_dit c hc0 hc1, hmul0l, hadd0l] at h_x
    have hsub_eq : M.lSub (M.dot c a) (M.plus c b) =
        M.lSub (M.dotInv c) (M.plus (M.dot (M.dotInv c) α) b) := by
      apply M.lSub_unique
      have h6' := h6 (M.dotInv c) (M.dotInv_ne_zero hc0) (M.dotInv_ne_one hAD hc1)
        (M.lSub M.one (M.plus (M.dot (M.dotInv c) α) b))
      rw [M.dotInv_dotInv hAD c] at h6'
      rw [← h_x, h6']
      exact M.plus_lSub M.one _
    have h_main := h1 a b c x
    rw [hα, hsub_eq] at h_main
    exact h_main
  -- (8) c · ((c · p) ∘ c⁻¹) = c + p ∓ c⁻¹
  have h8 : ∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ p : R,
      M.dot c (M.dit (M.dot c p) (M.dotInv c)) = M.plus c (M.lSub p (M.dotInv c)) := by
    intro c hc0 hc1 p
    have h := h7 c hc0 hc1 (M.dot c p) (M.lSub p (M.dotInv c)) M.zero
    rw [hmul0l, hmul0l, hadd0l, M.lSub_zero_left, M.dit_zero_right,
      ← hAD.dot_assoc (M.dotInv c) c p, M.dotInv_dot hAD hc0, hmul1l, M.plus_lSub, M.lSub_self,
      hadd0r] at h
    exact h.symm
  exact ⟨h1, h2, fun c hc0 hc1 => ⟨h3_add c hc0 hc1, h3_dit c hc0 hc1⟩, h4, h5, h6, h7, h8⟩

end Prop33_7_4

section Prop33_7_6_and_7

variable {R : Type u}

/-- Proposition 33.7.6: The map `α_c(x) := (c ∘ (c⁻¹ · x⁻¹)) · c⁻¹` for `c ∉ {0, 1}`. -/
noncomputable def Ternar.backslashAlpha (M : Ternar R) (c x : R) : R :=
  M.dot (M.dit c (M.dot (M.dotInv c) (M.dotInv x))) (M.dotInv c)

/-- Proposition 33.7.6: For `c ∉ {0, 1}`, `α_c` is a semigroup isomorphism `(R, ·) → (R, ∘)`
satisfying the explicit identities in Proposition 33.7.6. -/
theorem Ternar.backslashAlpha_spec {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :
    Function.Bijective (M.backslashAlpha c) ∧
    M.backslashAlpha c M.zero = M.one ∧
    (∀ x y : R, M.backslashAlpha c (M.dot x y) =
      M.dit (M.backslashAlpha c x) (M.backslashAlpha c y)) ∧
    (∀ x : R, M.backslashAlpha c x =
      M.dit (M.dot (M.dit c (M.dotInv x)) (M.dotInv c)) c) ∧
    (∀ x : R, M.backslashAlpha c x =
      M.dot c (M.dit (M.dot (M.dotInv x) c) (M.dotInv c))) ∧
    (∀ x : R, M.backslashAlpha c x =
      M.dit (M.dotInv c) (M.dot c (M.dit (M.dotInv x) (M.dotInv c)))) := by
  have hLin : M.IsLinear := hB.isLinear
  have hAD : M.IsAssocDot := hB.isAssocDot
  have hADit : M.IsAssocDit := hB.isAssocDit
  have h3 : ∃ z : R, z ≠ M.zero ∧ z ≠ M.one := hB.exists_third
  have hids := isBackslash_identities hB hSmall7
  have hdit_inv : ∀ z : R, z ≠ M.zero → z ≠ M.one →
      M.dit z (M.dotInv z) = M.zero ∧ M.dit (M.dotInv z) z = M.zero := by
    intro z hz0 hz1
    refine ⟨(hids.2.2.1 z hz0 hz1).2, ?_⟩
    have h := (hids.2.2.1 (M.dotInv z) (M.dotInv_ne_zero hz0) (M.dotInv_ne_one hAD hz1)).2
    rwa [M.dotInv_dotInv hAD z] at h
  have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
  have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
  have hmul1l : ∀ a, M.dot M.one a = a := fun a => (M.operations_properties.2.2.1.1 a).1
  have hmul1r : ∀ a, M.dot a M.one = a := fun a => (M.operations_properties.2.2.1.1 a).2
  have hmul0l : ∀ a, M.dot M.zero a = M.zero := fun a => (M.operations_properties.2.2.1.2.1 a).2
  have hmul0r : ∀ a, M.dot a M.zero = M.zero := fun a => (M.operations_properties.2.2.1.2.1 a).1
  -- Automorphisms φ_a(x, y) = (x · a, y) and ψ_a(x, y) = (a ∘ x, a + x·a ∓ y)
  have hφ : ∀ a : R, a ≠ M.zero →
      ∃ φ : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M, φ p = (M.dot p.1 a, p.2) := fun a ha =>
    ((M.horizScale_tfae h3 ha).out 3 2).mp (fun u v w => hB.1 u v w a)
  have hψ : ∀ a : R, a ≠ M.one →
      ∃ ψ : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M,
          ψ p = (M.dit a p.1, M.plus a (M.lSub (M.dot p.1 a) p.2)) := fun a ha =>
    ((M.diagScale_tfae h3 hLin ha).out 3 2).mp (fun u v w => hB.2.1 u v a w)
  obtain ⟨φc, hφc⟩ := hφ c hc0
  obtain ⟨φci, hφci⟩ := hφ (M.dotInv c) hci0
  obtain ⟨ψc, hψc⟩ := hψ c hc1
  obtain ⟨ψci, hψci⟩ := hψ (M.dotInv c) hci1
  have hφc_inv : φc⁻¹ = φci := by
    ext p; apply φc.injective
    rw [LinerEquiv.inv_apply, φc.apply_symm_apply, hφc, hφci]
    exact Prod.ext (by rw [hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1r]) rfl
  have hψc_inv : ψc⁻¹ = ψci := by
    ext p; apply ψc.injective
    rw [LinerEquiv.inv_apply, ψc.apply_symm_apply, hψc, hψci]
    apply Prod.ext
    · rw [← hADit, (hdit_inv c hc0 hc1).1, M.dit_zero_left]
    · -- Second coord: c + (c⁻¹ ∘ p.1)·c ∓ (c⁻¹ + p.1·c⁻¹ ∓ p.2) = p.2
      have h1 := hids.2.2.2.2.2.2.1 c hc0 hc1 M.zero p.2 (M.dit (M.dotInv c) p.1)
      -- Simpler: use ψc (ψci p) = p via unique line/point? No, just use (hψc ∘ hψci) on V_x!
      -- Actually we only need ψc_inv on vertical lines, or let's prove it via hids.2.1!
      have := hids.2.2.2.2.2.2.1 c hc0 hc1 M.zero
        (M.plus (M.dotInv c) (M.lSub (M.dot p.1 (M.dotInv c)) p.2))
        (M.dit (M.dotInv c) p.1)
      rw [hmul0r, (M.operations_properties.1.1 _).1, M.dit_zero_left, hmul0r,
        (M.operations_properties.1.1 _).1, M.lSub_plus] at this
      rw [← hADit, (hdit_inv c hc0 hc1).1, M.dit_zero_left] at this
      -- Now RHS is M.plus (M.dot p.1 (M.dotInv c)) (M.lSub (M.dot p.1 (M.dotInv c)) p.2) = p.2!
      rw [M.plus_lSub] at this
      exact this.symm
  have hconj : ∀ x : R, x ≠ M.zero →
      ∃ y : R, y ≠ M.one ∧
        ∀ z : R, M.dot (M.dit y z) c = M.dit c (M.dot (M.dit (M.dotInv c) (M.dot z c))
        (M.dotInv x)) := by
    intro x hx0
    obtain ⟨φxi, hφxi⟩ := hφ (M.dotInv x) (M.dotInv_ne_zero hx0)
    set A := φc⁻¹ * (ψc * φxi * ψc⁻¹) * φc
    have hA_V1 : TernarPlane.vertLine M M.one ⊆ fixSet A := by
      intro p hp
      have hp1 : p.1 = M.one := hp
      rw [mem_fixSet]
      simp only [A, hφc_inv, hψc_inv, LinerEquiv.mul_apply]
      have h1 : (φc p).1 = c := by rw [hφc, hp1, hmul1l]
      have h2 : (ψci (φc p)).1 = M.zero := by
        rw [hψci, h1, (hdit_inv c hc0 hc1).2]
      have h3' : φxi (ψci (φc p)) = ψci (φc p) := by
        rw [hφxi, h2, hmul0l]
        exact Prod.ext h2.symm rfl
      rw [h3']
      have h4' : ψc (ψci (φc p)) = φc p := by
        rw [← hψc_inv, LinerEquiv.inv_apply, ψc.apply_symm_apply]
      rw [h4', ← hφc_inv, LinerEquiv.inv_apply]
      exact φc.toEquiv.symm_apply_apply p
    have hA_00 : (A (M.zero, M.zero)).1 = (A (M.zero, M.zero)).2 := by
      -- A maps (0,0) to (y, y) since A fixes V_1 and preserves 1_‖?
      -- Let's compute A (0, 0) directly!
      let p0 : TernarPlane M := (M.zero, M.zero)
      change (A p0).1 = (A p0).2
      simp only [A, hφc_inv, hψc_inv, LinerEquiv.mul_apply]
      rw [hφci, hψc, hφxi, hψci, hφc]
      simp only [p0, hmul0l, M.dit_zero_right, M.lSub_zero_left,
        (M.operations_properties.1.1 _).2]
      have h7' := hids.2.2.2.2.2.2.1 c hc0 hc1 M.zero (M.dotInv c) (M.dot (M.dotInv c) (M.dotInv x))
      rw [hmul0r, hmul0r, (M.operations_properties.1.1 _).1,
        M.dit_zero_left, M.lSub_self, (M.operations_properties.1.1 _).2] at h7'
      exact h7'.symm
    set y := (A (M.zero, M.zero)).1
    have hy1 : y ≠ M.one := by
      intro hy1
      have hA0 : A (M.zero, M.zero) = (M.one, M.one) := Prod.ext hy1 (hA_00.symm.trans hy1)
      have hA1 : A (M.one, M.one) = (M.one, M.one) := hA_V1 rfl
      exact M.zero_ne_one (congrArg Prod.fst (A.toEquiv.injective (hA0.trans hA1.symm)))
    obtain ⟨ψy, hψy⟩ := hψ y hy1
    -- Both A and ψy fix V_1 and map (0, 0) to (y, y), so A = ψy!
    have hA_eq_ψy : A = ψy := by
      have hfix_V1 : ∀ p ∈ TernarPlane.vertLine M M.one, (A⁻¹ * ψy) p = p := by
        intro p hp
        rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
        have hψp : ψy p = p := by
          rw [hψy]
          have hp1 : p.1 = M.one := hp
          rw [hp1, M.dit_one_right, hmul1l, M.plus_lSub]
          exact Prod.ext hp1.symm rfl
        rw [hψp]
        exact A.toEquiv.symm_apply_eq.mpr (hA_V1 hp).symm
      have hfix_00 : (A⁻¹ * ψy) ((M.zero, M.zero) : TernarPlane M) = (M.zero, M.zero) := by
        let p0 : TernarPlane M := (M.zero, M.zero)
        let py : TernarPlane M := (y, y)
        change (A⁻¹ * ψy) p0 = p0
        rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
        have hψ0 : ψy p0 = py := by
          rw [hψy]
          exact Prod.ext (M.dit_zero_right y)
            (by simp only [p0, py, hmul0l, M.lSub_zero_left, (M.operations_properties.1.1 _).2])
        rw [hψ0]
        exact A.toEquiv.symm_apply_eq.mpr (Prod.ext rfl hA_00)
      have hfix_all : A⁻¹ * ψy = 1 := by
        have hAP : IsAffinePlane (TernarPlane M) :=
          (TernarPlane.ternarPlane_isAffinePlane M h3).1
        by_contra hne
        have hH : IsHyperplane (TernarPlane.vertLine M M.one) Set.univ :=
          (hAP.isHyperplane_iff_isLine _).mpr (TernarPlane.isLine_vertLine M M.one)
        have hfixH : IsHyperplane (fixSet (A⁻¹ * ψy)) Set.univ :=
          IsHyperfixed.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
            hAP.isPlaneLiner.ge ⟨_, hH, hfix_V1⟩ hne
        have heq := IsHyperfixed.hyperplane_unique hAP.isLong_three
          (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hAP.isPlaneLiner.ge hne
          hfixH Set.Subset.rfl hH hfix_V1
        have h00_mem : (M.zero, M.zero) ∈ TernarPlane.vertLine M M.one := heq ▸ hfix_00
        exact M.zero_ne_one h00_mem
      calc A = A * 1 := (mul_one A).symm
        _ = A * (A⁻¹ * ψy) := by rw [hfix_all]
        _ = ψy := by rw [← mul_assoc, mul_inv_cancel, one_mul]
    refine ⟨y, hy1, fun z => ?_⟩
    let pz : TernarPlane M := (z, M.zero)
    have heq : (φc (A pz)).1 = (φc (ψy pz)).1 := by rw [hA_eq_ψy]
    simp only [hφc,  pz] at heq
    have hR : (φc (ψy pz)).1 = M.dot (M.dit y z) c := by
      rw [hφc, hψy]
    have hL : (φc (A pz)).1 =
        M.dit c (M.dot (M.dit (M.dotInv c) (M.dot z c)) (M.dotInv x)) := by
      change (φc (φc⁻¹ ((ψc * φxi * ψc⁻¹) (φc pz)))).1 = _
      rw [LinerEquiv.inv_apply, φc.apply_symm_apply]
      change (ψc (φxi (ψc⁻¹ (φc pz)))).1 = _
      rw [hψc_inv, hψc, hφxi, hψci, hφc]
    exact hR.symm.trans (by rw [← hA_eq_ψy]; exact hL)
  -- Now extract the exact formula for α_c(x) from hconj
  have hα_eq : ∀ x : R, x ≠ M.zero →
      M.backslashAlpha c x ≠ M.one ∧
      ∀ z : R, M.dot (M.dit (M.backslashAlpha c x) z) c =
        M.dit c (M.dot (M.dit (M.dotInv c) (M.dot z c)) (M.dotInv x)) := by
    intro x hx0
    obtain ⟨y, hy1, hyz⟩ := hconj x hx0
    have hy_eq : y = M.backslashAlpha c x := by
      have h0 := hyz M.zero
      rw [M.dit_zero_right, hmul0l, M.dit_zero_right] at h0
      exact M.dot_right_cancel hc0 (h0.trans (by
        rw [Ternar.backslashAlpha, hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1r]))
    subst hy_eq
    exact ⟨hy1, hyz⟩
  -- α_c(0) = 1
  have hα0 : M.backslashAlpha c M.zero = M.one := by
    rw [Ternar.backslashAlpha, M.dotInv_zero, hmul0r, M.dit_zero_right, M.dot_dotInv hc0]
  -- Multiplicativity: α_c(x · y) = α_c(x) ∘ α_c(y)
  have hα_mul : ∀ x y : R, M.backslashAlpha c (M.dot x y) =
      M.dit (M.backslashAlpha c x) (M.backslashAlpha c y) := by
    intro x y
    by_cases hx0 : x = M.zero
    · subst hx0; rw [hmul0l, hα0, M.dit_one_left]
    · by_cases hy0 : y = M.zero
      · subst hy0; rw [hmul0r, hα0, M.dit_one_right]
      · have hxy0 : M.dot x y ≠ M.zero := M.dot_ne_zero hx0 hy0
        apply M.dot_right_cancel hc0
        have h1 := (hα_eq (M.dot x y) hxy0).2 M.zero
        rw [M.dit_zero_right, hmul0l, M.dit_zero_right, M.dotInv_dot_mul hAD x y,
          ← hAD.dot_assoc] at h1
        have h2 := (hα_eq x hx0).2 (M.backslashAlpha c y)
        have h3' := (hα_eq y hy0).2 M.zero
        rw [M.dit_zero_right, hmul0l, M.dit_zero_right] at h3'
        rw [h3', ← hADit, (hdit_inv c hc0 hc1).2, M.dit_zero_left] at h2
        rw [h1, ← h2]
  -- Bijectivity of α_c
  have hα_bij : Function.Bijective (M.backslashAlpha c) := by
    constructor
    · intro x₁ x₂ heq
      by_cases h1 : x₁ = M.zero
      · subst h1
        by_contra h2
        exact (hα_eq x₂ (Ne.symm h2)).1 (heq.symm.trans hα0)
      · by_cases h2 : x₂ = M.zero
        · subst h2
          exact ((hα_eq x₁ h1).1 (heq.trans hα0)).elim
        · have hz1 := (hα_eq x₁ h1).2 M.zero
          have hz2 := (hα_eq x₂ h2).2 M.zero
          rw [heq] at hz1
          have hdit_eq := hz1.symm.trans hz2
          rw [hmul0l, M.dit_zero_right] at hdit_eq
          have hci_eq : M.dot (M.dotInv c) (M.dotInv x₁) = M.dot (M.dotInv c) (M.dotInv x₂) := by
            have h := congrArg (M.dit (M.dotInv c)) hdit_eq
            rw [← hADit, ← hADit, (hdit_inv c hc0 hc1).2, M.dit_zero_left, M.dit_zero_left] at h
            exact h
          have hinv_eq := M.dot_left_cancel hci0 hci_eq
          rw [← M.dotInv_dotInv hAD x₁, ← M.dotInv_dotInv hAD x₂, hinv_eq]
    · intro y
      by_cases hy1 : y = M.one
      · exact ⟨M.zero, hα0.trans hy1.symm⟩
      · -- Solve (c ∘ (c⁻¹ · x⁻¹)) · c⁻¹ = y
        set u := M.dot c (M.dit (M.dotInv c) (M.dot y c))
        have hu0 : u ≠ M.zero := by
          intro h0
          have h1 : M.dit (M.dotInv c) (M.dot y c) = M.zero :=
            M.dot_left_cancel hc0 (h0.trans (hmul0r c).symm)
          have h2 : M.dot y c = c := by
            have h := congrArg (M.dit c) h1
            rw [← hADit, (hdit_inv c hc0 hc1).1, M.dit_zero_left, M.dit_zero_right] at h
            exact h
          exact hy1 (M.dot_right_cancel hc0 (h2.trans (hmul1l c).symm))
        refine ⟨M.dotInv u, ?_⟩
        rw [Ternar.backslashAlpha, M.dotInv_dotInv hAD u]
        dsimp only [u]
        rw [← hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1l, ← hADit, (hdit_inv c hc0 hc1).1,
          M.dit_zero_left, hAD.dot_assoc, M.dot_dotInv hc0, hmul1r]
  -- Formula 2: α_c(x) = ((c ∘ x⁻¹) · c⁻¹) ∘ c
  have hform2 : ∀ x : R, M.backslashAlpha c x =
      M.dit (M.dot (M.dit c (M.dotInv x)) (M.dotInv c)) c := by
    intro x
    by_cases hx0 : x = M.zero
    · subst hx0
      rw [hα0, M.dotInv_zero, M.dit_zero_right, M.dot_dotInv hc0, M.dit_one_left]
    · have hz := (hα_eq x hx0).2 (M.dotInv c)
      rw [M.dotInv_dot hAD hc0, M.dit_one_right, hmul1l] at hz
      have h1 : M.dit (M.backslashAlpha c x) (M.dotInv c) = M.dot (M.dit c (M.dotInv x))
        (M.dotInv c) := by
        apply M.dot_right_cancel hc0
        rw [hz, hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1r]
      have h2 := congrArg (fun u => M.dit u c) h1
      rw [hADit, (hdit_inv c hc0 hc1).2, M.dit_zero_right] at h2
      exact h2
  -- Since α_c is an isomorphism of inverse semigroups, α_c(x⁻¹) = (α_c(x))⁻¹
  have hα_inv : ∀ x : R, M.dotInv (M.backslashAlpha c x) = M.backslashAlpha c (M.dotInv x) := by
    intro x
    by_cases hx0 : x = M.zero
    · subst hx0; rw [M.dotInv_zero, hα0, M.dotInv_one]
    · have h1 := hα_mul x (M.dotInv x)
      rw [M.dot_dotInv hx0] at h1
      have hα1 : M.backslashAlpha c M.one = M.zero := by
        rw [Ternar.backslashAlpha, M.dotInv_one, hmul1r, (hdit_inv c hc0 hc1).1, hmul0l]
      rw [hα1] at h1
      by_cases hx1 : x = M.one
      · subst hx1; rw [M.dotInv_one, hα1, M.dotInv_zero]
      · have hax0' : M.backslashAlpha c x ≠ M.zero := fun h0 => hx1 (hα_bij.1 (h0.trans hα1.symm))
        have hax1' : M.backslashAlpha c x ≠ M.one := (hα_eq x hx0).1
        have h2 := congrArg (M.dit (M.dotInv (M.backslashAlpha c x))) h1.symm
        rw [← hADit, (hdit_inv _ hax0' hax1').2, M.dit_zero_left, M.dit_zero_right] at h2
        exact h2.symm
  -- Formula 3: α_c(x) = c · ((x⁻¹ · c) ∘ c⁻¹)
  have hform3 : ∀ x : R, M.backslashAlpha c x =
      M.dot c (M.dit (M.dot (M.dotInv x) c) (M.dotInv c)) := by
    intro x
    have h1 := hα_inv (M.dotInv x)
    rw [M.dotInv_dotInv hAD x] at h1
    rw [← h1, Ternar.backslashAlpha, M.dotInv_dotInv hAD x, M.dotInv_dot_mul hAD,
      M.dotInv_dotInv hAD c]
    congr 1
    -- (c ∘ (c⁻¹ · x))⁻¹ = (x⁻¹ · c) ∘ c⁻¹
    have hdit_inv_mul : ∀ u v : R, M.dotInv (M.dit u v) = M.dit (M.dotInv v) (M.dotInv u) := by
      intro u v
      obtain ⟨a, rfl⟩ := hα_bij.2 u
      obtain ⟨b, rfl⟩ := hα_bij.2 v
      rw [← hα_mul, hα_inv, hα_inv, hα_inv, M.dotInv_dot_mul hAD, hα_mul]
    rw [hdit_inv_mul, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c]
  -- Formula 4: α_c(x) = c⁻¹ ∘ (c · (x⁻¹ ∘ c⁻¹))
  have hform4 : ∀ x : R, M.backslashAlpha c x =
      M.dit (M.dotInv c) (M.dot c (M.dit (M.dotInv x) (M.dotInv c))) := by
    intro x
    have hdit_inv_mul : ∀ u v : R, M.dotInv (M.dit u v) = M.dit (M.dotInv v) (M.dotInv u) := by
      intro u v
      obtain ⟨a, rfl⟩ := hα_bij.2 u
      obtain ⟨b, rfl⟩ := hα_bij.2 v
      rw [← hα_mul, hα_inv, hα_inv, hα_inv, M.dotInv_dot_mul hAD, hα_mul]
    have h1 := hα_inv (M.dotInv x)
    rw [M.dotInv_dotInv hAD x] at h1
    rw [← h1, hform2 (M.dotInv x), M.dotInv_dotInv hAD x, hdit_inv_mul,
      M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c, hdit_inv_mul]
  exact ⟨hα_bij, hα0, hα_mul, hform2, hform3, hform4⟩

/-- Definition before Proposition 33.7.7: `x^c := c + x⁻¹ ∓ c⁻¹`. -/
noncomputable def Ternar.conjExp (M : Ternar R) (x c : R) : R :=
  M.plus c (M.lSub (M.dotInv x) (M.dotInv c))

/-- Proposition 33.7.7 (1)–(6) for a `(\)`-ternar `M`. -/
theorem Ternar.conjExp_spec {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :
    (∀ x : R, M.conjExp x c = M.dot c (M.dit (M.dot c (M.dotInv x)) (M.dotInv c))) ∧
    (∀ x y : R, M.conjExp (M.dot x y) c = M.dit (M.conjExp x c) (M.conjExp y c) ∧
      M.conjExp (M.dit x y) c = M.dot (M.conjExp x c) (M.conjExp y c)) ∧
    (∀ x : R, M.conjExp (M.conjExp x c) (M.dotInv c) = x ∧
      M.dotInv (M.conjExp x c) = M.conjExp (M.dotInv x) c) ∧
    (∀ x : R, x ≠ M.zero → x ≠ M.one → M.plus x c = M.plus c (M.conjExp x (M.dotInv c))) ∧
    (∀ x : R, x ≠ M.zero → x ≠ M.one →
      M.plus (M.conjExp x c) c = M.plus c x ∧ M.conjExp x c = M.rSub (M.plus c x) c) ∧
    (M.conjExp c c = c ∧ M.conjExp c (M.dotInv c) = c) := by
  have hAD : M.IsAssocDot := hB.isAssocDot
  have hids := isBackslash_identities hB hSmall7
  have hα := M.backslashAlpha_spec hB hSmall7 hc0 hc1
  have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
  have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
  have hmul1l : ∀ a, M.dot M.one a = a := fun a => (M.operations_properties.2.2.1.1 a).1
  have hmul1r : ∀ a, M.dot a M.one = a := fun a => (M.operations_properties.2.2.1.1 a).2
  -- (1) x^c = c · ((c · x⁻¹) ∘ c⁻¹) = α_c(c · x · c⁻¹)
  have h1 : ∀ x : R, M.conjExp x c = M.dot c (M.dit (M.dot c (M.dotInv x)) (M.dotInv c)) :=
    fun x => (hids.2.2.2.2.2.2.2 c hc0 hc1 (M.dotInv x)).symm
  have hγ : ∀ x : R, M.conjExp x c = M.backslashAlpha c (M.dot (M.dot c x) (M.dotInv c)) := by
    intro x
    rw [h1 x, hα.2.2.2.2.1, M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c,
      hAD.dot_assoc c (M.dot (M.dotInv x) (M.dotInv c)) c,
      hAD.dot_assoc (M.dotInv x) (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1r]
  -- (2a) (x · y)^c = x^c ∘ y^c
  have h2a : ∀ x y : R, M.conjExp (M.dot x y) c = M.dit (M.conjExp x c) (M.conjExp y c) := by
    intro x y
    rw [hγ, hγ, hγ, ← hα.2.2.1]
    congr 1
    simp only [hAD.dot_assoc]
    rw [← hAD.dot_assoc (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1l]
  -- (3a) (x^c)^(c⁻¹) = x
  have h3a : ∀ x : R, M.conjExp (M.conjExp x c) (M.dotInv c) = x := by
    intro x
    have hαi := M.backslashAlpha_spec hB hSmall7 hci0 hci1
    have h1i : ∀ y : R, M.conjExp y (M.dotInv c) =
        M.dot (M.dotInv c) (M.dit (M.dot (M.dotInv c) (M.dotInv y)) c) := by
      intro y
      have h := (hids.2.2.2.2.2.2.2 (M.dotInv c) hci0 hci1 (M.dotInv y)).symm
      rw [Ternar.conjExp, M.dotInv_dotInv hAD c]
      rwa [M.dotInv_dotInv hAD c] at h
    have hγi : ∀ y : R, M.conjExp y (M.dotInv c) =
        M.backslashAlpha (M.dotInv c) (M.dot (M.dot (M.dotInv c) y) c) := by
      intro y
      rw [h1i y, hαi.2.2.2.2.1, M.dotInv_dotInv hAD c, M.dotInv_dot_mul hAD,
        M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c,
        hAD.dot_assoc (M.dotInv c) (M.dot (M.dotInv y) c),
        hAD.dot_assoc (M.dotInv y) c (M.dotInv c), M.dot_dotInv hc0, hmul1r]
    -- Show conjExp (·) c⁻¹ is the inverse of conjExp (·) c
    -- Actually, compute directly: (x^c)^c⁻¹ = α_{c⁻¹}(c⁻¹ · x^c · c)
    -- Use α_c's formula 1: α_c(u) = (c ∘ (c⁻¹ · u⁻¹)) · c⁻¹, so α_{c⁻¹}(v) = (c⁻¹ ∘ (c · v⁻¹)) · c
    rw [h1i, h1 x, M.dotInv_dot_mul hAD]
    -- (c · ((c · x⁻¹) ∘ c⁻¹))⁻¹ = ((c · x⁻¹) ∘ c⁻¹)⁻¹ · c⁻¹
    -- Wait: let's use hα.2.2.2.1 or invert h1 directly via M.dit_inv!
    have hdit_inv : ∀ u v : R, M.dotInv (M.dit u v) = M.dit (M.dotInv v) (M.dotInv u) := by
      intro u v
      have hα_inv : ∀ w : R, M.dotInv (M.backslashAlpha c w) = M.backslashAlpha c (M.dotInv w) := by
        intro w
        by_cases hw0 : w = M.zero
        · subst hw0; rw [M.dotInv_zero, hα.2.1, M.dotInv_one]
        · have hα1 : M.backslashAlpha c M.one = M.zero := by
            rw [Ternar.backslashAlpha, M.dotInv_one, hmul1r, (hids.2.2.1 c hc0 hc1).2,
              (M.operations_properties.2.2.1.2.1 _).2]
          by_cases hw1 : w = M.one
          · subst hw1; rw [M.dotInv_one, hα1, M.dotInv_zero]
          · have hmul := hα.2.2.1 w (M.dotInv w)
            rw [M.dot_dotInv hw0, hα1] at hmul
            have haw0 : M.backslashAlpha c w ≠ M.zero := fun h0 => hw1 (hα.1.1 (h0.trans hα1.symm))
            have haw1 : M.backslashAlpha c w ≠ M.one :=
              fun h1' => hw0 (hα.1.1 (h1'.trans hα.2.1.symm))
            have hci_dit := (hids.2.2.1 (M.dotInv (M.backslashAlpha c w))
              (M.dotInv_ne_zero haw0) (M.dotInv_ne_one hAD haw1)).2
            rw [M.dotInv_dotInv hAD] at hci_dit
            have h' := congrArg (M.dit (M.dotInv (M.backslashAlpha c w))) hmul.symm
            rw [← hB.isAssocDit, hci_dit, M.dit_zero_left, M.dit_zero_right] at h'
            exact h'.symm
      obtain ⟨a, rfl⟩ := hα.1.2 u
      obtain ⟨b, rfl⟩ := hα.1.2 v
      rw [← hα.2.2.1, hα_inv, hα_inv, hα_inv, M.dotInv_dot_mul hAD, hα.2.2.1]
    rw [hdit_inv, M.dotInv_dotInv hAD c, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD x]
    have hy_alt : M.conjExp x c = M.dot (M.dit c (M.dot (M.dotInv x) (M.dotInv c)))
      (M.dotInv c) := by
      rw [hγ x, Ternar.backslashAlpha, M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD,
        M.dotInv_dotInv hAD c, ← hAD.dot_assoc (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1l]
    have hy_inv : M.dotInv (M.conjExp x c) = M.dot c (M.dit (M.dot c x) (M.dotInv c)) := by
      rw [hy_alt, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c, hdit_inv,
        M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c, M.dotInv_dotInv hAD x]
    have hmid : M.dot (M.dit c (M.dot x (M.dotInv c))) (M.dotInv c) =
        M.dot c (M.dit (M.dot c x) (M.dotInv c)) := by
      have h := hy_inv
      rw [h1 x, M.dotInv_dot_mul hAD, hdit_inv, M.dotInv_dot_mul hAD,
        M.dotInv_dotInv hAD c, M.dotInv_dotInv hAD x] at h
      exact h
    have hdit_ci_c : M.dit (M.dotInv c) c = M.zero := by
      have h := (hids.2.2.1 (M.dotInv c) hci0 hci1).2
      rwa [M.dotInv_dotInv hAD c] at h
    rw [hmid, ← hAD.dot_assoc (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1l,
      hB.isAssocDit, hdit_ci_c, M.dit_zero_right,
      ← hAD.dot_assoc (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1l]
  -- (2b) (x ∘ y)^c = x^c · y^c
  have h2b : ∀ x y : R, M.conjExp (M.dit x y) c = M.dot (M.conjExp x c) (M.conjExp y c) := by
    intro x y
    have hbij_c : Function.Bijective (fun u => M.conjExp u c) := by
      have hβ_bij : Function.Bijective (fun u => M.dot (M.dot c u) (M.dotInv c)) := by
        refine ⟨fun u₁ u₂ h => M.dot_left_cancel hc0 (M.dot_right_cancel hci0 h),
          fun v => ⟨M.dot (M.dot (M.dotInv c) v) c, ?_⟩⟩
        simp only [hAD.dot_assoc]
        rw [← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0, hmul1l, hmul1r]
      have : (fun u => M.conjExp u c) = M.backslashAlpha c ∘ (fun u => M.dot (M.dot c u)
        (M.dotInv c)) :=
        funext hγ
      rw [this]
      exact hα.1.comp hβ_bij
    apply hbij_c.1
    -- No, we want (x ∘ y)^c = x^c · y^c; apply (·)^(c⁻¹) to both sides!
    -- Actually, apply conjExp (·) c to both sides of (a · b)^(c⁻¹) = a^(c⁻¹) ∘ b^(c⁻¹)!
    -- Wait: let a = x^c, b = y^c. Then by h3a, a^(c⁻¹) = x and b^(c⁻¹) = y!
    -- And by h2a for c⁻¹, (a · b)^(c⁻¹) = a^(c⁻¹) ∘ b^(c⁻¹) = x ∘ y!
    -- Wait: we don't have h2a for c⁻¹ in scope unless we apply it, which is just 3 lines!
    have h2a_i : ∀ a b : R, M.conjExp (M.dot a b) (M.dotInv c) =
        M.dit (M.conjExp a (M.dotInv c)) (M.conjExp b (M.dotInv c)) := by
      intro a b
      have hαi := M.backslashAlpha_spec hB hSmall7 hci0 hci1
      have hγi : ∀ u : R, M.conjExp u (M.dotInv c) =
          M.backslashAlpha (M.dotInv c) (M.dot (M.dot (M.dotInv c) u) c) := by
        intro u
        have h1i := (hids.2.2.2.2.2.2.2 (M.dotInv c) hci0 hci1 (M.dotInv u)).symm
        rw [M.dotInv_dotInv hAD c] at h1i
        rw [Ternar.conjExp, M.dotInv_dotInv hAD c, h1i, hαi.2.2.2.2.1, M.dotInv_dotInv hAD c,
          M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c,
          hAD.dot_assoc (M.dotInv c) (M.dot (M.dotInv u) c),
          hAD.dot_assoc (M.dotInv u) c (M.dotInv c), M.dot_dotInv hc0, hmul1r]
      rw [hγi, hγi, hγi, ← hαi.2.2.1]
      congr 1
      simp only [hAD.dot_assoc]
      rw [← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0, hmul1l]
    have h := h2a_i (M.conjExp x c) (M.conjExp y c)
    rw [h3a x, h3a y] at h
    -- Now (x^c · y^c)^(c⁻¹) = x ∘ y.
    -- Since (·)^(c⁻¹) is left-inverse to (·)^c, and (·)^c is bijective,
    -- (·)^(c⁻¹) is also injective!
    have hinj_i : Function.Injective (fun u => M.conjExp u (M.dotInv c)) := by
      intro u₁ u₂ hu
      obtain ⟨v₁, rfl⟩ := hbij_c.2 u₁
      obtain ⟨v₂, rfl⟩ := hbij_c.2 u₂
      dsimp only at hu
      rw [h3a v₁, h3a v₂] at hu
      rw [hu]
    apply hinj_i
    dsimp only
    rw [h3a, h3a]
    exact hinj_i ((h3a (M.dit x y)).trans h.symm)
  -- (3b) (x^c)⁻¹ = (x⁻¹)^c
  have h3b : ∀ x : R, M.dotInv (M.conjExp x c) = M.conjExp (M.dotInv x) c := by
    intro x
    have hα_inv : ∀ w : R, M.dotInv (M.backslashAlpha c w) = M.backslashAlpha c (M.dotInv w) := by
      intro w
      by_cases hw0 : w = M.zero
      · subst hw0; rw [M.dotInv_zero, hα.2.1, M.dotInv_one]
      · have hα1 : M.backslashAlpha c M.one = M.zero := by
          rw [Ternar.backslashAlpha, M.dotInv_one, hmul1r, (hids.2.2.1 c hc0 hc1).2,
            (M.operations_properties.2.2.1.2.1 _).2]
        by_cases hw1 : w = M.one
        · subst hw1; rw [M.dotInv_one, hα1, M.dotInv_zero]
        · have hmul := hα.2.2.1 w (M.dotInv w)
          rw [M.dot_dotInv hw0, hα1] at hmul
          have haw0 : M.backslashAlpha c w ≠ M.zero := fun h0 => hw1 (hα.1.1 (h0.trans hα1.symm))
          have haw1 : M.backslashAlpha c w ≠ M.one :=
            fun h1' => hw0 (hα.1.1 (h1'.trans hα.2.1.symm))
          have hci_dit := (hids.2.2.1 (M.dotInv (M.backslashAlpha c w))
            (M.dotInv_ne_zero haw0) (M.dotInv_ne_one hAD haw1)).2
          rw [M.dotInv_dotInv hAD] at hci_dit
          have h' := congrArg (M.dit (M.dotInv (M.backslashAlpha c w))) hmul.symm
          rw [← hB.isAssocDit, hci_dit, M.dit_zero_left, M.dit_zero_right] at h'
          exact h'.symm
    rw [hγ x, hγ (M.dotInv x), hα_inv, M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD,
      M.dotInv_dotInv hAD c, hAD.dot_assoc]
  -- (4) x + c = c + x^(c⁻¹) for x ∉ {0, 1}
  have h4 : ∀ x : R, x ≠ M.zero → x ≠ M.one → M.plus x c = M.plus c (M.conjExp x (M.dotInv c)) := by
    intro x hx0 hx1
    rw [Ternar.conjExp, M.dotInv_dotInv hAD c, hids.2.2.2.2.2.1 c hc0 hc1,
      ← hids.2.2.2.2.2.1 x hx0 hx1, M.plus_lSub]
  -- (5) x^c + c = c + x and x^c = (c + x) - c for x ∉ {0, 1}
  have h5 : ∀ x : R, x ≠ M.zero → x ≠ M.one →
      M.plus (M.conjExp x c) c = M.plus c x ∧ M.conjExp x c = M.rSub (M.plus c x) c := by
    intro x hx0 hx1
    have hxc0 : M.conjExp x c ≠ M.zero := by
      intro h0
      have h := h3a x
      have hplus_ci_c : M.plus (M.dotInv c) c = M.one := by
        have h' := (hids.2.2.1 (M.dotInv c) hci0 hci1).1
        rwa [M.dotInv_dotInv hAD c] at h'
      rw [h0, Ternar.conjExp, M.dotInv_zero, M.dotInv_dotInv hAD c, M.lSub_zero_left,
        hplus_ci_c] at h
      exact hx1 h.symm
    have hxc1 : M.conjExp x c ≠ M.one := by
      intro h1'
      have h := h3a x
      rw [h1', Ternar.conjExp, M.dotInv_one, M.dotInv_dotInv hAD c] at h
      -- Easier: M.conjExp M.zero c = M.one, so by injectivity x = 0!
      have h0c : M.conjExp M.zero c = M.one := by
        rw [Ternar.conjExp, M.dotInv_zero, M.lSub_zero_left, (hids.2.2.1 c hc0 hc1).1]
      have h0' := h3a M.zero
      rw [h0c] at h0'
      have hx := h3a x
      rw [h1', h0'] at hx
      exact hx0 hx.symm
    have hplus : M.plus (M.conjExp x c) c = M.plus c x := by
      have h := h4 (M.conjExp x c) hxc0 hxc1
      rwa [h3a x] at h
    exact ⟨hplus, M.rSub_unique hplus⟩
  -- (6) c^c = c^(c⁻¹) = c
  have h6 : M.conjExp c c = c ∧ M.conjExp c (M.dotInv c) = c := by
    have hcc : M.conjExp c c = c := M.plus_right_cancel (h5 c hc0 hc1).1
    have hcci : M.conjExp c (M.dotInv c) = c := M.plus_left_cancel (h4 c hc0 hc1).symm
    exact ⟨hcc, hcci⟩
  exact ⟨h1, fun x y => ⟨h2a x y, h2b x y⟩, fun x => ⟨h3a x, h3b x⟩, h4, h5, h6⟩

end Prop33_7_6_and_7

end Liner
