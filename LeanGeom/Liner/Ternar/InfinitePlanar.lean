import LeanGeom.Liner.Ternar.Transfinite

/-!
# Characterization of Infinite Planar Triloops and Biloops (Chapter 27, §27.7)

Formalizes the Hughes–Wilker characterization of infinite planar triloops and biloops:
- Theorem 27.7.2: An infinite triloop is planar iff it is plus-1-puls and concurrent.
- Theorem 27.7.1 (Hughes–Wilker): An infinite biloop is planar iff it is concurrent.

## Main results
- `Liner.Triloop.isPlanar_iff_of_infinite` (Thm 27.7.2)
- `Liner.Biloop.isPlanar_iff_of_infinite` (Thm 27.7.1)
-/

universe u

namespace Liner

open Cardinal

namespace Triloop

section InfinitePlanar

variable {R : Type u} (L : Triloop R)

/-- The bijection `x ↦ x · a` for `a ≠ 0` in a triloop. -/
private noncomputable def mulEquiv (a : R) (ha : a ≠ L.zero) : R ≃ R where
  toFun x := L.mul x a
  invFun y := Classical.choose (L.tl5 a ha y).1.exists
  left_inv x := (L.tl5 a ha (L.mul x a)).1.unique
    (Classical.choose_spec (L.tl5 a ha (L.mul x a)).1.exists) rfl
  right_inv y := Classical.choose_spec (L.tl5 a ha y).1.exists

/-- The bijection `x ↦ x + b` in a triloop. -/
private noncomputable def addEquiv (b : R) : R ≃ R where
  toFun x := L.add x b
  invFun y := Classical.choose (L.tl1 b y).1.exists
  left_inv x := (L.tl1 b (L.add x b)).1.unique
    (Classical.choose_spec (L.tl1 b (L.add x b)).1.exists) rfl
  right_inv y := Classical.choose_spec (L.tl1 b y).1.exists

private lemma mulEquiv_apply (a : R) (ha : a ≠ L.zero) (x : R) :
    L.mulEquiv a ha x = L.mul x a := rfl

private lemma addEquiv_apply (b x : R) :
    L.addEquiv b x = L.add x b := rfl

private lemma mulEquiv_zero (a : R) (ha : a ≠ L.zero) :
    L.mulEquiv a ha L.zero = L.zero := (L.tl4 a).2.1

private lemma mulEquiv_one (a : R) (ha : a ≠ L.zero) :
    L.mulEquiv a ha L.one = a := (L.tl4 a).2.2.2

private lemma addEquiv_zero (b : R) :
    L.addEquiv b L.zero = b := (L.tl0 b).2

private lemma mulEquiv_one_eq_addEquiv_zero :
    L.mulEquiv L.one L.zero_ne_one.symm = L.addEquiv L.zero := by
  ext x
  exact (L.tl4 x).2.2.1.trans (L.tl0 x).1.symm

/-- Ordered pairs of points in `R × R` forming a 2-element partial injection avoiding `(0, 0)`. -/
private abbrev Pair2 (L : Triloop R) : Type u :=
  {q : (R × R) × (R × R) //
    q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.1 ≠ (L.zero, L.zero) ∧ q.2 ≠ (L.zero, L.zero)}

/-- Claim 27.7.7: Extending a 2-element partial injection `q : Pair2 L` not covered by `𝒜₁`
to a partial injection `φ` of size `≤ 4` with `(0, y₀), (1, a ∇ y₀) ∈ φ`, `a ∉ U`,
disjoint from `mulEquiv a`, and subtransversal to `𝒜₁`. -/
private lemma claim_27_7_7 [Infinite R]
    {U : Set R} (h0U : L.zero ∈ U) (hU_lt : #U < #R)
    {𝒜₁ : Set (R ≃ R)}
    (h𝒜₁_slope : ∀ f ∈ 𝒜₁, f L.zero = L.zero ∨ ∃ b ∈ U, f L.one = L.puls b (f L.zero))
    (hU_cov : ∀ b ∈ U, b ≠ L.zero → ∀ y : R, ∃ f ∈ 𝒜₁, f L.zero = y ∧ f L.one = L.puls b y)
    (hsup : ∃ μ : Cardinal.{u}, μ < #R ∧
      ∀ p : R × R, p ≠ (L.zero, L.zero) → #{f : 𝒜₁ | f.1 p.1 = p.2} ≤ μ)
    (q : Pair2 L)
    (hq_uncov : ∀ f ∈ 𝒜₁, ¬ (f q.1.1.1 = q.1.1.2 ∧ f q.1.2.1 = q.1.2.2)) :
    ∃ (a : R) (ha0 : a ≠ L.zero) (φ : Set (R × R)) (y₀ : R),
      a ∉ U ∧
      IsPartialInj φ ∧ #φ < #R ∧
      q.1.1 ∈ φ ∧ q.1.2 ∈ φ ∧
      (L.zero, y₀) ∈ φ ∧ (L.one, L.puls a y₀) ∈ φ ∧
      (∀ p ∈ φ, L.mulEquiv a ha0 p.1 ≠ p.2) ∧
      PartSubtransversal φ 𝒜₁ := by
  classical
  obtain ⟨μ, hμ_lt, hμ⟩ := hsup
  have hinf : ℵ₀ ≤ #R := Cardinal.aleph0_le_mk R
  let p₁ := q.1.1
  let p₂ := q.1.2
  have hx12 : p₁.1 ≠ p₂.1 := q.2.1
  have hy12 : p₁.2 ≠ p₂.2 := q.2.2.1
  have hp1_0 : p₁ ≠ (L.zero, L.zero) := q.2.2.2.1
  have hp2_0 : p₂ ≠ (L.zero, L.zero) := q.2.2.2.2
  let 𝒜' : Set (R ≃ R) := {f ∈ 𝒜₁ | f p₁.1 = p₁.2 ∨ f p₂.1 = p₂.2}
  have h𝒜'_lt : #𝒜' < #R := by
    have hsub : 𝒜' ⊆ {f ∈ 𝒜₁ | f p₁.1 = p₁.2} ∪ {f ∈ 𝒜₁ | f p₂.1 = p₂.2} := by
      rintro f ⟨hf1, h | h⟩
      · exact Or.inl ⟨hf1, h⟩
      · exact Or.inr ⟨hf1, h⟩
    have h1 : #{f ∈ 𝒜₁ | f p₁.1 = p₁.2} < #R := by
      have heq : #{f ∈ 𝒜₁ | f p₁.1 = p₁.2} = #{f : 𝒜₁ | f.1 p₁.1 = p₁.2} :=
        Cardinal.mk_congr
          { toFun := fun ⟨f, hf1, hfp⟩ => ⟨⟨f, hf1⟩, hfp⟩
            invFun := fun ⟨⟨f, hf1⟩, hfp⟩ => ⟨f, hf1, hfp⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      exact lt_of_le_of_lt (heq.le.trans (hμ p₁ hp1_0)) hμ_lt
    have h2 : #{f ∈ 𝒜₁ | f p₂.1 = p₂.2} < #R := by
      have heq : #{f ∈ 𝒜₁ | f p₂.1 = p₂.2} = #{f : 𝒜₁ | f.1 p₂.1 = p₂.2} :=
        Cardinal.mk_congr
          { toFun := fun ⟨f, hf1, hfp⟩ => ⟨⟨f, hf1⟩, hfp⟩
            invFun := fun ⟨⟨f, hf1⟩, hfp⟩ => ⟨f, hf1, hfp⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      exact lt_of_le_of_lt (heq.le.trans (hμ p₂ hp2_0)) hμ_lt
    exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub)
      (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h1 h2))
  have havoid_01 : ∀ (a : R) (ha0 : a ≠ L.zero) (y₀ : R), y₀ ≠ L.zero →
      L.mulEquiv a ha0 L.zero ≠ y₀ ∧ L.mulEquiv a ha0 L.one ≠ L.puls a y₀ := by
    intro a ha0 y₀ hy₀
    refine ⟨by rw [mulEquiv_zero]; exact hy₀.symm, ?_⟩
    rw [mulEquiv_one]
    intro h
    exact hy₀ ((L.tl3 a a).2.unique h.symm (L.tl2 a).1)
  have hno_01 : ∀ (a y₀ : R), a ∉ U → y₀ ≠ L.zero →
      ∀ f ∈ 𝒜₁, ¬ (f L.zero = y₀ ∧ f L.one = L.puls a y₀) := by
    intro a y₀ haU hy₀ f hf ⟨h0, h1⟩
    rcases h𝒜₁_slope f hf with hf0 | ⟨b, hbU, hfb⟩
    · exact hy₀ (h0.symm.trans hf0)
    · have hba : b = a := (L.tl3 y₀ (f L.one)).1.unique (h0 ▸ hfb.symm) h1.symm
      exact haU (hba ▸ hbU)
  -- Helper to pick an element outside a small set `S : Set R`.
  have hex_not_mem : ∀ S : Set R, #S < #R → ∃ x : R, x ∉ S := fun S hS => by
    by_contra h
    push Not at h
    have hXle : #R ≤ #S := by
      rw [← Cardinal.mk_univ]
      exact Cardinal.mk_le_mk_of_subset (fun x _ => h x)
    exact not_lt_of_ge hXle hS
  -- Helper: `{a : R | L.mul x a = y}` has cardinality ≤ 1 when `x ≠ 0`.
  have hmul_sub : ∀ (x y : R), x ≠ L.zero → #{a : R | L.mul x a = y} ≤ 1 := by
    intro x y hx0
    rw [Cardinal.mk_le_one_iff_set_subsingleton]
    intro a₁ ha₁ a₂ ha₂
    exact (L.tl5 x hx0 y).2.unique ha₁ ha₂
  -- Helper: build `IsPartialInj` on a finite set given pairwise distinctness.
  have hmk_sing_lt : ∀ x : R, #({x} : Set R) < #R := fun x => by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le hinf
  -- Case 1: `{p₁.1, p₂.1} = {0, 1}`.
  by_cases h01_case : (p₁.1 = L.zero ∧ p₂.1 = L.one) ∨ (p₂.1 = L.zero ∧ p₁.1 = L.one)
  · have hstep01 : ∀ (y₀ y₁ : R),
        ({p₁, p₂} : Set (R × R)) = {(L.zero, y₀), (L.one, y₁)} →
        y₀ ≠ L.zero → y₀ ≠ y₁ →
        ∃ (a : R) (ha0 : a ≠ L.zero) (φ : Set (R × R)) (y₀' : R),
          a ∉ U ∧ IsPartialInj φ ∧ #φ < #R ∧
          p₁ ∈ φ ∧ p₂ ∈ φ ∧ (L.zero, y₀') ∈ φ ∧ (L.one, L.puls a y₀') ∈ φ ∧
          (∀ p ∈ φ, L.mulEquiv a ha0 p.1 ≠ p.2) ∧ PartSubtransversal φ 𝒜₁ := by
      intro y₀ y₁ hset hy₀ hne01
      obtain ⟨a, ha, _⟩ := (L.tl3 y₀ y₁).1
      have ha0 : a ≠ L.zero := fun h => hne01 ((h ▸ ha).symm.trans (L.tl2 y₀).2).symm
      have haU : a ∉ U := by
        intro haU
        obtain ⟨f, hf, hf0, hf1⟩ := hU_cov a haU ha0 y₀
        rw [ha] at hf1
        have hcov : ∀ p ∈ ({p₁, p₂} : Set (R × R)), f p.1 = p.2 := by
          intro p hp
          rw [hset] at hp
          rcases hp with rfl | rfl
          · exact hf0
          · exact hf1
        exact hq_uncov f hf ⟨hcov p₁ (Or.inl rfl), hcov p₂ (Or.inr rfl)⟩
      let φ : Set (R × R) := {p₁, p₂}
      have hinj : IsPartialInj φ := by
        refine ⟨?_, ?_⟩
        · intro x y y' h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hx12
          · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hx12
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · intro x x' y h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hy12
          · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hy12
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      refine ⟨a, ha0, φ, y₀, haU, hinj,
        lt_of_le_of_lt (mk_pair_le_two _ _) (lt_of_lt_of_le (by norm_num) hinf),
        Or.inl rfl, Or.inr rfl, ?_, ?_, ?_, ?_⟩
      · change (L.zero, y₀) ∈ ({p₁, p₂} : Set (R × R))
        rw [hset]; exact Or.inl rfl
      · change (L.one, L.puls a y₀) ∈ ({p₁, p₂} : Set (R × R))
        rw [hset, ha]; exact Or.inr rfl
      · intro p hp
        change p ∈ ({p₁, p₂} : Set (R × R)) at hp
        rw [hset] at hp
        rcases hp with rfl | rfl
        · exact (havoid_01 a ha0 y₀ hy₀).1
        · rw [← ha]; exact (havoid_01 a ha0 y₀ hy₀).2
      · intro f hf q₁ hq₁ q₂ hq₂ h1 h2
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
        · rfl
        · exact absurd ⟨h1.symm, h2.symm⟩ (hq_uncov f hf)
        · exact absurd ⟨h2.symm, h1.symm⟩ (hq_uncov f hf)
        · rfl
    rcases h01_case with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hy₀ : p₁.2 ≠ L.zero := fun h => hp1_0 (Prod.ext h1 h)
      have hp1_eq : p₁ = (L.zero, p₁.2) := Prod.ext h1 rfl
      have hp2_eq : p₂ = (L.one, p₂.2) := Prod.ext h2 rfl
      exact hstep01 p₁.2 p₂.2 (by rw [hp1_eq, hp2_eq]) hy₀ hy12
    · have hy₀ : p₂.2 ≠ L.zero := fun h => hp2_0 (Prod.ext h1 h)
      have hp2_eq : p₂ = (L.zero, p₂.2) := Prod.ext h1 rfl
      have hp1_eq : p₁ = (L.one, p₁.2) := Prod.ext h2 rfl
      exact hstep01 p₂.2 p₁.2 (by rw [hp1_eq, hp2_eq, Set.pair_comm]) hy₀ hy12.symm
  · -- Not `{p₁.1, p₂.1} = {0, 1}`. Split on `0 ∈ {p₁.1, p₂.1}` and `1 ∈ {p₁.1, p₂.1}`.
    by_cases h0 : p₁.1 = L.zero ∨ p₂.1 = L.zero
    · -- Case 2: `0 ∈ {p₁.1, p₂.1}`, `1 ∉ {p₁.1, p₂.1}`.
      have h1_not : p₁.1 ≠ L.one ∧ p₂.1 ≠ L.one := by
        rcases h0 with h0 | h0
        · exact ⟨h0 ▸ L.zero_ne_one, fun h => h01_case (Or.inl ⟨h0, h⟩)⟩
        · exact ⟨fun h => h01_case (Or.inr ⟨h0, h⟩), h0 ▸ L.zero_ne_one⟩
      have hstep0 : ∀ (y₀ : R) (p_other : R × R),
          ({p₁, p₂} : Set (R × R)) = {(L.zero, y₀), p_other} →
          y₀ ≠ L.zero → p_other.1 ≠ L.zero → p_other.1 ≠ L.one → y₀ ≠ p_other.2 →
          ∃ (a : R) (ha0 : a ≠ L.zero) (φ : Set (R × R)) (y₀' : R),
            a ∉ U ∧ IsPartialInj φ ∧ #φ < #R ∧
            p₁ ∈ φ ∧ p₂ ∈ φ ∧ (L.zero, y₀') ∈ φ ∧ (L.one, L.puls a y₀') ∈ φ ∧
            (∀ p ∈ φ, L.mulEquiv a ha0 p.1 ≠ p.2) ∧ PartSubtransversal φ 𝒜₁ := by
        intro y₀ p_other hset hy₀ hpo0 hpo1 hney
        let badY : Set R := {y₀, p_other.2} ∪ (fun f : 𝒜' => f.1 L.one) '' Set.univ
        have hbadY_lt : #badY < #R := by
          have h1 : #({y₀, p_other.2} : Set R) < #R :=
            lt_of_le_of_lt (mk_pair_le_two _ _) (lt_of_lt_of_le (by norm_num) hinf)
          have h2 : #((fun f : 𝒜' => f.1 L.one) '' Set.univ) < #R :=
            lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
          exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h1 h2)
        let preBad : Set R := {a : R | L.puls a y₀ ∈ badY}
        have hpre_lt : #preBad < #R := by
          have hinj : Function.Injective (fun a : preBad => (⟨L.puls a.1 y₀, a.2⟩ : badY)) := by
            intro a₁ a₂ h
            exact Subtype.ext ((L.tl3 y₀ (L.puls a₁.1 y₀)).1.unique rfl
              (congrArg Subtype.val h).symm)
          exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) hbadY_lt
        let badMul : Set R := {a : R | L.mul p_other.1 a = p_other.2}
        have hbadMul_lt : #badMul < #R :=
          lt_of_le_of_lt (hmul_sub p_other.1 p_other.2 hpo0)
            (Cardinal.one_lt_aleph0.trans_le hinf)
        let forb : Set R := U ∪ preBad ∪ badMul
        have hforb_lt : #forb < #R :=
          lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt hinf
              (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf hU_lt hpre_lt))
              hbadMul_lt)
        obtain ⟨a, ha_not⟩ := hex_not_mem forb hforb_lt
        have haU : a ∉ U := fun h => ha_not (Or.inl (Or.inl h))
        have ha0 : a ≠ L.zero := fun h => haU (h ▸ h0U)
        have hay_not : L.puls a y₀ ∉ badY := fun h => ha_not (Or.inl (Or.inr h))
        have hamul_not : L.mul p_other.1 a ≠ p_other.2 := fun h => ha_not (Or.inr h)
        let φ : Set (R × R) := {(L.zero, y₀), p_other, (L.one, L.puls a y₀)}
        have hsub_p : ({p₁, p₂} : Set (R × R)) ⊆ φ := by
          rw [hset]
          rintro p (rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        have hne_y1 : y₀ ≠ L.puls a y₀ := fun h => hay_not (Or.inl (Or.inl h.symm))
        have hne_y2 : p_other.2 ≠ L.puls a y₀ := fun h => hay_not (Or.inl (Or.inr h.symm))
        have hinj : IsPartialInj φ := by
          refine ⟨?_, ?_⟩
          · intro x y y' h1 h2
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
            · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hpo0.symm
            · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) L.zero_ne_one
            · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hpo0.symm
            · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
            · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hpo1
            · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) L.zero_ne_one
            · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hpo1
            · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · intro x x' y h1 h2
            rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
            · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
            · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hney
            · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hne_y1
            · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hney
            · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
            · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hne_y2
            · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hne_y1
            · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hne_y2
            · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
        refine ⟨a, ha0, φ, y₀, haU, hinj,
          lt_of_le_of_lt (mk_triple_le_three _ _ _) (lt_of_lt_of_le (by norm_num) hinf),
          hsub_p (Or.inl rfl), hsub_p (Or.inr rfl), Or.inl rfl, Or.inr (Or.inr rfl), ?_, ?_⟩
        · intro p hp
          rcases hp with rfl | rfl | rfl
          · exact (havoid_01 a ha0 y₀ hy₀).1
          · exact hamul_not
          · exact (havoid_01 a ha0 y₀ hy₀).2
        · intro f hf q₁ hq₁ q₂ hq₂ h1 h2
          have hmem_𝒜' : ∀ p ∈ ({(L.zero, y₀), p_other} : Set (R × R)), f p.1 = p.2 → f ∈ 𝒜' := by
            intro p hp hfp
            rw [← hset] at hp
            rcases hp with rfl | rfl
            · exact ⟨hf, Or.inl hfp⟩
            · exact ⟨hf, Or.inr hfp⟩
          have hnot_both : ¬ (f L.zero = y₀ ∧ f p_other.1 = p_other.2) := by
            rintro ⟨hf0, hfo⟩
            have hall : ∀ p ∈ ({p₁, p₂} : Set (R × R)), f p.1 = p.2 := by
              intro p hp
              rw [hset] at hp
              rcases hp with rfl | rfl
              · exact hf0
              · exact hfo
            exact hq_uncov f hf ⟨hall p₁ (Or.inl rfl), hall p₂ (Or.inr rfl)⟩
          rcases hq₁ with rfl | hq₁ | rfl <;> rcases hq₂ with rfl | hq₂ | rfl
          · rfl
          · rw [hq₂] at h2; exact absurd ⟨h1.symm, h2.symm⟩ hnot_both
          · exact absurd ⟨h1.symm, h2.symm⟩ (hno_01 a y₀ haU hy₀ f hf)
          · rw [hq₁] at h1; exact absurd ⟨h2.symm, h1.symm⟩ hnot_both
          · exact hq₁.trans hq₂.symm
          · rw [hq₁] at h1
            exact absurd h2.symm (fun h =>
              hay_not (Or.inr ⟨⟨f, hmem_𝒜' p_other (Or.inr rfl) h1.symm⟩, Set.mem_univ _, h⟩))
          · exact absurd ⟨h2.symm, h1.symm⟩ (hno_01 a y₀ haU hy₀ f hf)
          · rw [hq₂] at h2
            exact absurd h1.symm (fun h =>
              hay_not (Or.inr ⟨⟨f, hmem_𝒜' p_other (Or.inr rfl) h2.symm⟩, Set.mem_univ _, h⟩))
          · rfl
      rcases h0 with h0 | h0
      · have hy₀ : p₁.2 ≠ L.zero := fun h => hp1_0 (Prod.ext h0 h)
        have hp1_eq : p₁ = (L.zero, p₁.2) := Prod.ext h0 rfl
        exact hstep0 p₁.2 p₂ (by rw [hp1_eq]) hy₀ (h0 ▸ hx12.symm) h1_not.2 hy12
      · have hy₀ : p₂.2 ≠ L.zero := fun h => hp2_0 (Prod.ext h0 h)
        have hp2_eq : p₂ = (L.zero, p₂.2) := Prod.ext h0 rfl
        exact hstep0 p₂.2 p₁ (by rw [hp2_eq, Set.pair_comm]) hy₀
          (h0 ▸ hx12) h1_not.1 hy12.symm
    · -- `0 ∉ {p₁.1, p₂.1}`. Split on `1 ∈ {p₁.1, p₂.1}`.
      push Not at h0
      by_cases h1 : p₁.1 = L.one ∨ p₂.1 = L.one
      · -- Case 3: `1 ∈ {p₁.1, p₂.1}`, `0 ∉ {p₁.1, p₂.1}`.
        have hstep1 : ∀ (y₁ : R) (p_other : R × R),
            ({p₁, p₂} : Set (R × R)) = {(L.one, y₁), p_other} →
            p_other.1 ≠ L.zero → p_other.1 ≠ L.one → y₁ ≠ p_other.2 →
            ∃ (a : R) (ha0 : a ≠ L.zero) (φ : Set (R × R)) (y₀' : R),
              a ∉ U ∧ IsPartialInj φ ∧ #φ < #R ∧
              p₁ ∈ φ ∧ p₂ ∈ φ ∧ (L.zero, y₀') ∈ φ ∧ (L.one, L.puls a y₀') ∈ φ ∧
              (∀ p ∈ φ, L.mulEquiv a ha0 p.1 ≠ p.2) ∧ PartSubtransversal φ 𝒜₁ := by
          intro y₁ p_other hset hpo0 hpo1 hney
          -- Forbidden `y₀`: `0`, `y₁`, `p_other.2`, `f 0` for `f ∈ 𝒜'`,
          -- `y₀` with `b ∇ y₀ = y₁` for `b ∈ U`, and `y₀` with `a ∇ y₀ = y₁`
          -- where `p_other.1 · a = p_other.2`.
          let badU : Set R := {y₀ : R | ∃ b ∈ U, L.puls b y₀ = y₁}
          have hbadU_lt : #badU < #R := by
            let g : U → R := fun b => Classical.choose (L.tl3 b.1 y₁).2.exists
            have hsub : badU ⊆ g '' Set.univ := by
              rintro y₀ ⟨b, hbU, hby⟩
              refine ⟨⟨b, hbU⟩, Set.mem_univ _, ?_⟩
              exact (L.tl3 b y₁).2.unique (Classical.choose_spec (L.tl3 b y₁).2.exists) hby
            exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub)
              (lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ]))
          let badMulY : Set R :=
            {y₀ : R | ∃ a : R, L.mul p_other.1 a = p_other.2 ∧ L.puls a y₀ = y₁}
          have hbadMulY_lt : #badMulY < #R := by
            have hle : #badMulY ≤ 1 := by
              rw [Cardinal.mk_le_one_iff_set_subsingleton]
              rintro y₀ ⟨a₁, hm₁, hp₁⟩ y₀' ⟨a₂, hm₂, hp₂⟩
              have ha : a₁ = a₂ := (L.tl5 p_other.1 hpo0 p_other.2).2.unique hm₁ hm₂
              subst ha
              exact (L.tl3 a₁ y₁).2.unique hp₁ hp₂
            exact lt_of_le_of_lt hle (Cardinal.one_lt_aleph0.trans_le hinf)
          let forb : Set R := {L.zero, y₁, p_other.2} ∪
            ((fun f : 𝒜' => f.1 L.zero) '' Set.univ) ∪ badU ∪ badMulY
          have hforb_lt : #forb < #R := by
            have h_1 : #({L.zero, y₁, p_other.2} : Set R) < #R :=
              lt_of_le_of_lt (mk_triple_le_three _ _ _) (lt_of_lt_of_le (by norm_num) hinf)
            have h_2 : #((fun f : 𝒜' => f.1 L.zero) '' Set.univ) < #R :=
              lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
            exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
              (Cardinal.add_lt_of_lt hinf
                (lt_of_le_of_lt (Cardinal.mk_union_le _ _)
                  (Cardinal.add_lt_of_lt hinf
                    (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h_1 h_2))
                    hbadU_lt))
                hbadMulY_lt)
          obtain ⟨y₀, hy₀_not⟩ := hex_not_mem forb hforb_lt
          have hy₀0 : y₀ ≠ L.zero := fun h => hy₀_not (Or.inl (Or.inl (Or.inl (Or.inl h))))
          have hy₀1 : y₀ ≠ y₁ := fun h => hy₀_not (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))
          have hy₀o : y₀ ≠ p_other.2 := fun h =>
            hy₀_not (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr h)))))
          obtain ⟨a, ha, _⟩ := (L.tl3 y₀ y₁).1
          have haU : a ∉ U := fun h => hy₀_not (Or.inl (Or.inr ⟨a, h, ha⟩))
          have ha0 : a ≠ L.zero := fun h => haU (h ▸ h0U)
          have hamul_not : L.mul p_other.1 a ≠ p_other.2 := fun h =>
            hy₀_not (Or.inr ⟨a, h, ha⟩)
          let φ : Set (R × R) := {(L.zero, y₀), (L.one, y₁), p_other}
          have hsub_p : ({p₁, p₂} : Set (R × R)) ⊆ φ := by
            rw [hset]
            rintro p (rfl | rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          have hinj : IsPartialInj φ := by
            refine ⟨?_, ?_⟩
            · intro x y y' h1 h2
              rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
              · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
              · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) L.zero_ne_one
              · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hpo0.symm
              · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) L.zero_ne_one
              · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
              · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hpo1.symm
              · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hpo0.symm
              · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hpo1.symm
              · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
            · intro x x' y h1 h2
              rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
              · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
              · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hy₀1
              · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hy₀o
              · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hy₀1
              · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
              · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hney
              · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hy₀o
              · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hney
              · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          refine ⟨a, ha0, φ, y₀, haU, hinj,
            lt_of_le_of_lt (mk_triple_le_three _ _ _) (lt_of_lt_of_le (by norm_num) hinf),
            hsub_p (Or.inl rfl), hsub_p (Or.inr rfl), Or.inl rfl,
            Or.inr (Or.inl (by rw [ha])), ?_, ?_⟩
          · intro p hp
            rcases hp with rfl | rfl | rfl
            · exact (havoid_01 a ha0 y₀ hy₀0).1
            · rw [← ha]; exact (havoid_01 a ha0 y₀ hy₀0).2
            · exact hamul_not
          · intro f hf q₁ hq₁ q₂ hq₂ h1 h2
            have hmem_𝒜' : ∀ p ∈ ({(L.one, y₁), p_other} : Set (R × R)), f p.1 = p.2 → f ∈ 𝒜' := by
              intro p hp hfp
              rw [← hset] at hp
              rcases hp with rfl | rfl
              · exact ⟨hf, Or.inl hfp⟩
              · exact ⟨hf, Or.inr hfp⟩
            have hnot_both : ¬ (f L.one = y₁ ∧ f p_other.1 = p_other.2) := by
              rintro ⟨hf1, hfo⟩
              have hall : ∀ p ∈ ({p₁, p₂} : Set (R × R)), f p.1 = p.2 := by
                intro p hp
                rw [hset] at hp
                rcases hp with rfl | rfl
                · exact hf1
                · exact hfo
              exact hq_uncov f hf ⟨hall p₁ (Or.inl rfl), hall p₂ (Or.inr rfl)⟩
            rcases hq₁ with rfl | rfl | hq₁ <;> rcases hq₂ with rfl | rfl | hq₂
            · rfl
            · exact absurd ⟨h1.symm, h2.symm.trans ha.symm⟩ (hno_01 a y₀ haU hy₀0 f hf)
            · rw [hq₂] at h2
              exact absurd h1.symm (fun h =>
                hy₀_not (Or.inl (Or.inl (Or.inr
                  ⟨⟨f, hmem_𝒜' p_other (Or.inr rfl) h2.symm⟩, Set.mem_univ _, h⟩))))
            · exact absurd ⟨h2.symm, h1.symm.trans ha.symm⟩ (hno_01 a y₀ haU hy₀0 f hf)
            · rfl
            · rw [hq₂] at h2; exact absurd ⟨h1.symm, h2.symm⟩ hnot_both
            · rw [hq₁] at h1
              exact absurd h2.symm (fun h =>
                hy₀_not (Or.inl (Or.inl (Or.inr
                  ⟨⟨f, hmem_𝒜' p_other (Or.inr rfl) h1.symm⟩, Set.mem_univ _, h⟩))))
            · rw [hq₁] at h1; exact absurd ⟨h2.symm, h1.symm⟩ hnot_both
            · exact hq₁.trans hq₂.symm
        rcases h1 with h1 | h1
        · have hp1_eq : p₁ = (L.one, p₁.2) := Prod.ext h1 rfl
          exact hstep1 p₁.2 p₂ (by rw [hp1_eq]) h0.2 (h1 ▸ hx12.symm) hy12
        · have hp2_eq : p₂ = (L.one, p₂.2) := Prod.ext h1 rfl
          exact hstep1 p₂.2 p₁ (by rw [hp2_eq, Set.pair_comm]) h0.1 (h1 ▸ hx12) hy12.symm
      · -- Case 4: `0, 1 ∉ {p₁.1, p₂.1}`.
        push Not at h1
        -- Pick `a ∉ U` such that `p₁.1 · a ≠ p₁.2` and `p₂.1 · a ≠ p₂.2`.
        let badA : Set R := U ∪ {a : R | L.mul p₁.1 a = p₁.2} ∪ {a : R | L.mul p₂.1 a = p₂.2}
        have hbadA_lt : #badA < #R :=
          lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt hinf
              (lt_of_le_of_lt (Cardinal.mk_union_le _ _)
                (Cardinal.add_lt_of_lt hinf hU_lt
                  (lt_of_le_of_lt (hmul_sub p₁.1 p₁.2 h0.1)
                    (Cardinal.one_lt_aleph0.trans_le hinf))))
              (lt_of_le_of_lt (hmul_sub p₂.1 p₂.2 h0.2)
                (Cardinal.one_lt_aleph0.trans_le hinf)))
        obtain ⟨a, ha_not⟩ := hex_not_mem badA hbadA_lt
        have haU : a ∉ U := fun h => ha_not (Or.inl (Or.inl h))
        have ha0 : a ≠ L.zero := fun h => haU (h ▸ h0U)
        have ham1 : L.mul p₁.1 a ≠ p₁.2 := fun h => ha_not (Or.inl (Or.inr h))
        have ham2 : L.mul p₂.1 a ≠ p₂.2 := fun h => ha_not (Or.inr h)
        -- Pick `y₀` so that `y₀` and `a ∇ y₀` avoid `{0, p₁.2, p₂.2} ∪ {f 0, f 1 | f ∈ 𝒜'}`.
        let badY : Set R := {L.zero, p₁.2, p₂.2} ∪
          ((fun f : 𝒜' => f.1 L.zero) '' Set.univ) ∪
          ((fun f : 𝒜' => f.1 L.one) '' Set.univ)
        have hbadY_lt : #badY < #R := by
          have h_0 : #({L.zero, p₁.2, p₂.2} : Set R) < #R :=
            lt_of_le_of_lt (mk_triple_le_three _ _ _) (lt_of_lt_of_le (by norm_num) hinf)
          have h_1 : #((fun f : 𝒜' => f.1 L.zero) '' Set.univ) < #R :=
            lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
          have h_2 : #((fun f : 𝒜' => f.1 L.one) '' Set.univ) < #R :=
            lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
          exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt hinf
              (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h_0 h_1)) h_2)
        let preBad : Set R := {y₀ : R | L.puls a y₀ ∈ badY}
        have hpre_lt : #preBad < #R := by
          have hinj : Function.Injective (fun y : preBad => (⟨L.puls a y.1, y.2⟩ : badY)) := by
            intro y₁ y₂ h
            exact Subtype.ext ((L.tl3 a (L.puls a y₁.1)).2.unique rfl
              (congrArg Subtype.val h).symm)
          exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) hbadY_lt
        obtain ⟨y₀, hy₀_not⟩ := hex_not_mem (badY ∪ preBad)
          (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf hbadY_lt hpre_lt))
        have hy₀_bad : y₀ ∉ badY := fun h => hy₀_not (Or.inl h)
        have hay₀_bad : L.puls a y₀ ∉ badY := fun h => hy₀_not (Or.inr h)
        have hy₀0 : y₀ ≠ L.zero := fun h => hy₀_bad (Or.inl (Or.inl (Or.inl h)))
        have hy₀_ne_ay₀ : y₀ ≠ L.puls a y₀ := fun h =>
          ha0 ((L.tl3 y₀ y₀).1.unique h.symm (L.tl2 y₀).2)
        let φ : Set (R × R) := {p₁, p₂, (L.zero, y₀), (L.one, L.puls a y₀)}
        have hinj : IsPartialInj φ := by
          refine ⟨?_, ?_⟩
          · intro x y y' hp hp'
            rcases hp with hp | hp | hp | hp <;> rcases hp' with hp' | hp' | hp' | hp'
            · exact (Prod.mk.inj hp).2.trans (Prod.mk.inj hp').2.symm
            · exact absurd ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp').1) hx12
            · exact absurd ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp').1) h0.1
            · exact absurd ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp').1) h1.1
            · exact absurd ((Prod.mk.inj hp').1.symm.trans (Prod.mk.inj hp).1) hx12
            · exact (Prod.mk.inj hp).2.trans (Prod.mk.inj hp').2.symm
            · exact absurd ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp').1) h0.2
            · exact absurd ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp').1) h1.2
            · exact absurd ((Prod.mk.inj hp').1.symm.trans (Prod.mk.inj hp).1) h0.1
            · exact absurd ((Prod.mk.inj hp').1.symm.trans (Prod.mk.inj hp).1) h0.2
            · exact (Prod.mk.inj hp).2.trans (Prod.mk.inj hp').2.symm
            · exact absurd ((Prod.mk.inj hp).1.symm.trans (Prod.mk.inj hp').1) L.zero_ne_one
            · exact absurd ((Prod.mk.inj hp').1.symm.trans (Prod.mk.inj hp).1) h1.1
            · exact absurd ((Prod.mk.inj hp').1.symm.trans (Prod.mk.inj hp).1) h1.2
            · exact absurd ((Prod.mk.inj hp').1.symm.trans (Prod.mk.inj hp).1) L.zero_ne_one
            · exact (Prod.mk.inj hp).2.trans (Prod.mk.inj hp').2.symm
          · intro x x' y hp hp'
            rcases hp with hp | hp | hp | hp <;> rcases hp' with hp' | hp' | hp' | hp'
            · exact (Prod.mk.inj hp).1.trans (Prod.mk.inj hp').1.symm
            · exact absurd ((Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hp').2) hy12
            · exact absurd ((Prod.mk.inj hp').2.symm.trans (Prod.mk.inj hp).2)
                (fun h => hy₀_bad (Or.inl (Or.inl (Or.inr (Or.inl h)))))
            · exact absurd ((Prod.mk.inj hp').2.symm.trans (Prod.mk.inj hp).2)
                (fun h => hay₀_bad (Or.inl (Or.inl (Or.inr (Or.inl h)))))
            · exact absurd ((Prod.mk.inj hp').2.symm.trans (Prod.mk.inj hp).2) hy12
            · exact (Prod.mk.inj hp).1.trans (Prod.mk.inj hp').1.symm
            · exact absurd ((Prod.mk.inj hp').2.symm.trans (Prod.mk.inj hp).2)
                (fun h => hy₀_bad (Or.inl (Or.inl (Or.inr (Or.inr h)))))
            · exact absurd ((Prod.mk.inj hp').2.symm.trans (Prod.mk.inj hp).2)
                (fun h => hay₀_bad (Or.inl (Or.inl (Or.inr (Or.inr h)))))
            · exact absurd ((Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hp').2)
                (fun h => hy₀_bad (Or.inl (Or.inl (Or.inr (Or.inl h)))))
            · exact absurd ((Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hp').2)
                (fun h => hy₀_bad (Or.inl (Or.inl (Or.inr (Or.inr h)))))
            · exact (Prod.mk.inj hp).1.trans (Prod.mk.inj hp').1.symm
            · exact absurd ((Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hp').2) hy₀_ne_ay₀
            · exact absurd ((Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hp').2)
                (fun h => hay₀_bad (Or.inl (Or.inl (Or.inr (Or.inl h)))))
            · exact absurd ((Prod.mk.inj hp).2.symm.trans (Prod.mk.inj hp').2)
                (fun h => hay₀_bad (Or.inl (Or.inl (Or.inr (Or.inr h)))))
            · exact absurd ((Prod.mk.inj hp').2.symm.trans (Prod.mk.inj hp).2) hy₀_ne_ay₀
            · exact (Prod.mk.inj hp).1.trans (Prod.mk.inj hp').1.symm
        refine ⟨a, ha0, φ, y₀, haU, hinj,
          lt_of_le_of_lt (mk_quad_le_four _ _ _ _) (lt_of_lt_of_le (by norm_num) hinf),
          Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
          Or.inr (Or.inr (Or.inr rfl)), ?_, ?_⟩
        · intro p hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ham1
          · exact ham2
          · exact (havoid_01 a ha0 y₀ hy₀0).1
          · exact (havoid_01 a ha0 y₀ hy₀0).2
        · intro f hf q₁ hq₁ q₂ hq₂ h_1 h_2
          rcases hq₁ with rfl | rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd ⟨h_1.symm, h_2.symm⟩ (hq_uncov f hf)
          · exact absurd h_2.symm (fun h =>
              hy₀_bad (Or.inl (Or.inr ⟨⟨f, hf, Or.inl h_1.symm⟩, Set.mem_univ _, h⟩)))
          · exact absurd h_2.symm (fun h =>
              hay₀_bad (Or.inr ⟨⟨f, hf, Or.inl h_1.symm⟩, Set.mem_univ _, h⟩))
          · exact absurd ⟨h_2.symm, h_1.symm⟩ (hq_uncov f hf)
          · rfl
          · exact absurd h_2.symm (fun h =>
              hy₀_bad (Or.inl (Or.inr ⟨⟨f, hf, Or.inr h_1.symm⟩, Set.mem_univ _, h⟩)))
          · exact absurd h_2.symm (fun h =>
              hay₀_bad (Or.inr ⟨⟨f, hf, Or.inr h_1.symm⟩, Set.mem_univ _, h⟩))
          · exact absurd h_1.symm (fun h =>
              hy₀_bad (Or.inl (Or.inr ⟨⟨f, hf, Or.inl h_2.symm⟩, Set.mem_univ _, h⟩)))
          · exact absurd h_1.symm (fun h =>
              hy₀_bad (Or.inl (Or.inr ⟨⟨f, hf, Or.inr h_2.symm⟩, Set.mem_univ _, h⟩)))
          · rfl
          · exact absurd ⟨h_1.symm, h_2.symm⟩ (hno_01 a y₀ haU hy₀0 f hf)
          · exact absurd h_1.symm (fun h =>
              hay₀_bad (Or.inr ⟨⟨f, hf, Or.inl h_2.symm⟩, Set.mem_univ _, h⟩))
          · exact absurd h_1.symm (fun h =>
              hay₀_bad (Or.inr ⟨⟨f, hf, Or.inr h_2.symm⟩, Set.mem_univ _, h⟩))
          · exact absurd ⟨h_2.symm, h_1.symm⟩ (hno_01 a y₀ haU hy₀0 f hf)
          · rfl

/-- Theorem 27.7.2: An infinite triloop is planar if and only if it is plus-1-puls and
concurrent. -/
theorem isPlanar_iff_of_infinite [Infinite R] :
    L.IsPlanar ↔ L.IsPlusOnePuls ∧ L.IsConcurrent := by
  constructor
  · exact fun h => h.isPlusOnePuls_and_isConcurrent
  rintro ⟨hp1p, hconc⟩
  classical
  have hinf : ℵ₀ ≤ #R := Cardinal.aleph0_le_mk R
  have hpuls_loop : IsLoop L.puls L.zero :=
    ⟨fun x => ⟨(L.tl2 x).2, (L.tl2 x).1⟩, fun a b => (L.tl3 a b).1, fun a b => (L.tl3 a b).2⟩
  -- Base families: `baseLines = {mulEquiv a | a ≠ 0}` and `plusLines = {addEquiv b | b ∈ R}`.
  let baseLines : Set (R ≃ R) := {f | ∃ (a : R) (ha : a ≠ L.zero), f = L.mulEquiv a ha}
  let plusLines : Set (R ≃ R) := {f | ∃ b : R, f = L.addEquiv b}
  let initFam : Set (R ≃ R) := baseLines ∪ plusLines
  have hbase_subtr : FamSubtransversal baseLines baseLines := by
    rintro f ⟨a, ha, rfl⟩ g ⟨c, hc, rfl⟩ hne x₁ x₂ h1 h2
    have hac : a ≠ c := fun h => hne (by subst h; rfl)
    have hzero : ∀ x : R, L.mul x a = L.mul x c → x = L.zero := fun x hx => by
      by_contra hx0
      exact hac ((L.tl5 x hx0 (L.mul x a)).2.unique rfl hx.symm)
    exact (hzero x₁ h1).trans (hzero x₂ h2).symm
  have hplus_par : FamParallel plusLines plusLines := by
    rintro f ⟨b, rfl⟩ g ⟨d, rfl⟩ hne x hx
    have hbd : b = d := (L.tl1 x (L.add x b)).2.unique rfl hx.symm
    exact hne (by subst hbd; rfl)
  have hplus_base_tr : ∀ (b a : R) (ha : a ≠ L.zero), a ≠ L.one →
      ∃! x : R, L.addEquiv b x = L.mulEquiv a ha x := by
    intro b a ha ha1
    obtain ⟨x, hx, huniq⟩ := hconc a ha1 b
    exact ⟨x, hx.symm, fun x' hx' => huniq x' hx'.symm⟩
  have hinit_subtr : FamSubtransversal initFam initFam := by
    intro f hf g hg hne x₁ x₂ h1 h2
    rcases hf with ⟨a, ha, rfl⟩ | ⟨b, rfl⟩ <;> rcases hg with ⟨c, hc, rfl⟩ | ⟨d, rfl⟩
    · exact hbase_subtr _ ⟨a, ha, rfl⟩ _ ⟨c, hc, rfl⟩ hne x₁ x₂ h1 h2
    · by_cases ha1 : a = L.one
      · subst ha1
        rw [mulEquiv_one_eq_addEquiv_zero] at hne h1
        exact absurd h1 (hplus_par _ ⟨L.zero, rfl⟩ _ ⟨d, rfl⟩ hne x₁)
      · exact (hplus_base_tr d a ha ha1).unique h1.symm h2.symm
    · by_cases hc1 : c = L.one
      · subst hc1
        rw [mulEquiv_one_eq_addEquiv_zero] at hne h1
        exact absurd h1 (hplus_par _ ⟨b, rfl⟩ _ ⟨L.zero, rfl⟩ hne x₁)
      · exact (hplus_base_tr b c hc hc1).unique h1 h2
    · exact absurd h1 (hplus_par _ ⟨b, rfl⟩ _ ⟨d, rfl⟩ hne x₁)
  -- Index set `I := R ⊕ Pair2 L` with `#I = #R`.
  let I := R ⊕ Pair2 L
  have hI_mk : #I = #R := by
    apply le_antisymm
    · simp only [I, Cardinal.mk_sum, Cardinal.lift_id]
      have hP2_le : #(Pair2 L) ≤ #R := by
        have hinj : Function.Injective (Subtype.val : Pair2 L → (R × R) × (R × R)) :=
          Subtype.val_injective
        calc #(Pair2 L) ≤ #((R × R) × (R × R)) := Cardinal.mk_le_of_injective hinj
          _ = (#R * #R) * (#R * #R) := by simp [Cardinal.mk_prod]
          _ = #R := by rw [Cardinal.mul_eq_self hinf, Cardinal.mul_eq_self hinf]
      exact (add_le_add le_rfl hP2_le).trans (by rw [Cardinal.add_eq_self hinf])
    · exact Cardinal.mk_le_of_injective Sum.inl_injective
  obtain ⟨r, hr_wo, hr_ord⟩ := exists_wellOrder_ord I
  -- State of the recursion at each `i : I`: `Option (R × Set (R ≃ R))`
  -- (`some (a, ℱ)` means we constructed parallel partition `ℱ` for slope `a ∉ {0, 1}`).
  -- Invariant on the accumulated family of spreads `S : Set (R × Set (R ≃ R))`:
  let AllFams (S : Set (R × Set (R ≃ R))) : Set (R ≃ R) :=
    initFam ∪ ⋃ x : S, x.1.2
  let UsedSlopes (S : Set (R × Set (R ≃ R))) : Set R :=
    {L.zero, L.one} ∪ (Prod.fst '' S)
  let GoodState (S : Set (R × Set (R ≃ R))) : Prop :=
    #S < #R ∧
    (∀ x ∈ S, x.1 ≠ L.zero ∧ x.1 ≠ L.one) ∧
    (∀ x ∈ S, ∀ y ∈ S, x.1 = y.1 → x = y) ∧
    (∀ x ∈ S, (∃ ha : x.1 ≠ L.zero, L.mulEquiv x.1 ha ∈ x.2) ∧
      FamParallel x.2 x.2 ∧
      (∀ p : R × R, ∃ f ∈ x.2, f p.1 = p.2) ∧
      (∀ f ∈ x.2, f L.one = L.puls x.1 (f L.zero))) ∧
    FamSubtransversal (AllFams S) (AllFams S) ∧
    (∀ x ∈ S, FamTransversal x.2 (AllFams S \ x.2))
  -- Helper: bound on `# {f ∈ AllFams S | f p.1 = p.2}` for `p ≠ (0, 0)`.
  have hsup_of_good : ∀ S : Set (R × Set (R ≃ R)), GoodState S →
      ∃ μ : Cardinal.{u}, μ < #R ∧
        ∀ p : R × R, p ≠ (L.zero, L.zero) → #{f : AllFams S | f.1 p.1 = p.2} ≤ μ := by
    intro S ⟨hS_lt, _, _, hS_prop, _, _⟩
    refine ⟨2 + #S, ?_, fun p hp0 => ?_⟩
    · exact Cardinal.add_lt_of_lt hinf (lt_of_lt_of_le (by norm_num) hinf) hS_lt
    · let S₁ : Set (AllFams S) := {f : AllFams S | f.1 ∈ baseLines ∧ f.1 p.1 = p.2}
      let S₂ : Set (AllFams S) := {f : AllFams S | f.1 ∈ plusLines ∧ f.1 p.1 = p.2}
      let S₃ : Set (AllFams S) := ⋃ x : S, {f : AllFams S | f.1 ∈ x.1.2 ∧ f.1 p.1 = p.2}
      have hcov : ({f : AllFams S | f.1 p.1 = p.2} : Set (AllFams S)) ⊆ S₁ ∪ S₂ ∪ S₃ := by
        intro f hf
        rcases f.2 with (hb | hp') | hU
        · exact Or.inl (Or.inl ⟨hb, hf⟩)
        · exact Or.inl (Or.inr ⟨hp', hf⟩)
        · obtain ⟨x, hfx⟩ := Set.mem_iUnion.mp hU
          exact Or.inr (Set.mem_iUnion.mpr ⟨x, hfx, hf⟩)
      have hb_le : #S₁ ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        rintro ⟨f, _⟩ ⟨⟨a₁, ha₁, rfl⟩, h1⟩ ⟨g, _⟩ ⟨⟨a₂, ha₂, rfl⟩, h2⟩
        apply Subtype.ext
        have hp1 : p.1 ≠ L.zero := by
          intro h0
          rw [h0, mulEquiv_zero] at h1
          exact hp0 (Prod.ext h0 h1.symm)
        have ha : a₁ = a₂ := (L.tl5 p.1 hp1 p.2).2.unique h1 h2
        subst ha; rfl
      have hp_le : #S₂ ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        rintro ⟨f, _⟩ ⟨⟨b₁, rfl⟩, h1⟩ ⟨g, _⟩ ⟨⟨b₂, rfl⟩, h2⟩
        apply Subtype.ext
        have hb : b₁ = b₂ := (L.tl1 p.1 p.2).2.unique h1 h2
        subst hb; rfl
      have hx_le : ∀ x : S, #{f : AllFams S | f.1 ∈ x.1.2 ∧ f.1 p.1 = p.2} ≤ 1 := by
        intro x
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        rintro ⟨f, _⟩ ⟨hf, h1⟩ ⟨g, _⟩ ⟨hg, h2⟩
        apply Subtype.ext
        by_contra hne
        exact (hS_prop x.1 x.2).2.1 f hf g hg hne p.1 (h1.trans h2.symm)
      have hu_le : #S₃ ≤ #S := by
        simpa [S₃] using Cardinal.mk_iUnion_le_sum_mk.trans (Cardinal.sum_le_sum _ _ hx_le)
      calc #{f : AllFams S | f.1 p.1 = p.2}
          ≤ #(S₁ ∪ S₂ ∪ S₃ : Set (AllFams S)) := Cardinal.mk_le_mk_of_subset hcov
        _ ≤ #(S₁ ∪ S₂ : Set (AllFams S)) + #S₃ := Cardinal.mk_union_le _ _
        _ ≤ (1 + 1) + #S :=
            add_le_add ((Cardinal.mk_union_le _ _).trans (add_le_add hb_le hp_le)) hu_le
        _ = 2 + #S := by norm_num
  -- Helper: every `f ∈ AllFams S` either fixes `0` or has `f 1 = b ∇ f 0` for `b ∈ UsedSlopes S`.
  have hslope_of_good : ∀ S : Set (R × Set (R ≃ R)), GoodState S →
      ∀ f ∈ AllFams S, f L.zero = L.zero ∨ ∃ b ∈ UsedSlopes S, f L.one = L.puls b (f L.zero) := by
    intro S ⟨_, _, _, hS_prop, _, _⟩ f hf
    rcases hf with (⟨a, ha, rfl⟩ | ⟨b, rfl⟩) | hU
    · exact Or.inl (L.mulEquiv_zero a ha)
    · right
      refine ⟨L.one, Or.inl (Or.inr rfl), ?_⟩
      rw [addEquiv_zero, addEquiv_apply, hp1p]
    · obtain ⟨x, hfx⟩ := Set.mem_iUnion.mp hU
      exact Or.inr ⟨x.1.1, Or.inr ⟨x.1, x.2, rfl⟩, (hS_prop x.1 x.2).2.2.2 f hfx⟩
  -- Helper: inserting a new spread `(a, ℱ)` preserves `GoodState`.
  have hinsert_good : ∀ (S : Set (R × Set (R ≃ R))) (a : R) (ha0 : a ≠ L.zero) (ℱ : Set (R ≃ R)),
      GoodState S → a ∉ UsedSlopes S →
      L.mulEquiv a ha0 ∈ ℱ →
      FamParallel ℱ ℱ →
      FamTransversal ℱ (AllFams S \ {L.mulEquiv a ha0}) →
      (∀ p : R × R, ∃ f ∈ ℱ, f p.1 = p.2) →
      (∀ f ∈ ℱ, f L.one = L.puls a (f L.zero)) →
      GoodState (insert (a, ℱ) S) := by
    intro S a ha0 ℱ ⟨hS_lt, hS_ne, hS_uniq, hS_prop, hS_subtr, hS_tr⟩ haU hLa hℱ_par hℱ_tr
      hℱ_cov hℱ_eq
    have ha1 : a ≠ L.one := fun h => haU (Or.inl (Or.inr h))
    have hℱ_disj_other : ∀ f ∈ ℱ, f ∈ AllFams S → f = L.mulEquiv a ha0 := by
      intro f hf hfS
      rcases hslope_of_good S ⟨hS_lt, hS_ne, hS_uniq, hS_prop, hS_subtr, hS_tr⟩ f hfS with
        hf0 | ⟨b, hbU, hfb⟩
      · have h0 : f L.zero = L.mulEquiv a ha0 L.zero := hf0.trans (L.mulEquiv_zero a ha0).symm
        by_contra hne
        exact hℱ_par f hf (L.mulEquiv a ha0) hLa hne L.zero h0
      · have hba : b = a := (L.tl3 (f L.zero) (f L.one)).1.unique hfb.symm (hℱ_eq f hf).symm
        exact absurd (hba ▸ hbU) haU
    have hall_eq : AllFams (insert (a, ℱ) S) = AllFams S ∪ ℱ := by
      ext f
      simp only [AllFams, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (h | ⟨⟨x, rfl | hx⟩, hfx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr hfx
        · exact Or.inl (Or.inr ⟨⟨x, hx⟩, hfx⟩)
      · rintro ((h | ⟨x, hfx⟩) | hfx)
        · exact Or.inl h
        · exact Or.inr ⟨⟨x.1, Or.inr x.2⟩, hfx⟩
        · exact Or.inr ⟨⟨(a, ℱ), Or.inl rfl⟩, hfx⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt Cardinal.mk_insert_le
        (Cardinal.add_lt_of_lt hinf hS_lt (lt_of_lt_of_le (by norm_num) hinf))
    · rintro x (rfl | hx)
      · exact ⟨ha0, ha1⟩
      · exact hS_ne x hx
    · rintro x (rfl | hx) y (rfl | hy) heq
      · rfl
      · exact absurd (Or.inr ⟨y, hy, heq.symm⟩) haU
      · exact absurd (Or.inr ⟨x, hx, heq⟩) haU
      · exact hS_uniq x hx y hy heq
    · rintro x (rfl | hx)
      · exact ⟨⟨ha0, hLa⟩, hℱ_par, hℱ_cov, hℱ_eq⟩
      · exact hS_prop x hx
    · rw [hall_eq]
      intro f hf g hg hne x₁ x₂ h1 h2
      rcases hf with hf | hf <;> rcases hg with hg | hg
      · exact hS_subtr f hf g hg hne x₁ x₂ h1 h2
      · by_cases hfL : f = L.mulEquiv a ha0
        · exact absurd h1 (hℱ_par f (hfL ▸ hLa) g hg hne x₁)
        · exact (hℱ_tr g hg f ⟨hf, hfL⟩ hne.symm).unique h1.symm h2.symm
      · by_cases hgL : g = L.mulEquiv a ha0
        · exact absurd h1 (hℱ_par f hf g (hgL ▸ hLa) hne x₁)
        · exact (hℱ_tr f hf g ⟨hg, hgL⟩ hne).unique h1 h2
      · exact absurd h1 (hℱ_par f hf g hg hne x₁)
    · rintro x (rfl | hx) f hf g hg hne
      · rw [hall_eq] at hg
        rcases hg.1 with hgS | hgℱ
        · have hgL : g ≠ L.mulEquiv a ha0 := fun h => hg.2 (h ▸ hLa)
          exact hℱ_tr f hf g ⟨hgS, hgL⟩ hne
        · exact absurd hgℱ hg.2
      · rw [hall_eq] at hg
        rcases hg.1 with hgS | hgℱ
        · exact hS_tr x hx f hf g ⟨hgS, hg.2⟩ hne
        · have hfL : f ≠ L.mulEquiv a ha0 := by
            intro h
            have hfS : f ∈ AllFams S := Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hf⟩)
            have h1 := (hS_prop x hx).2.2.2 f hf
            rw [h, mulEquiv_zero, mulEquiv_one, (L.tl2 x.1).1] at h1
            exact haU (Or.inr ⟨x, hx, h1.symm⟩)
          have hfS : f ∈ AllFams S := Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hf⟩)
          obtain ⟨z, hz, huniq⟩ := hℱ_tr g hgℱ f ⟨hfS, hfL⟩ hne.symm
          exact ⟨z, hz.symm, fun z' hz' => huniq z' hz'.symm⟩
  -- One step of the transfinite recursion for `i : I`.
  have hstep : ∀ (i : I) (S : Set (R × Set (R ≃ R))), GoodState S →
      ∃ S' : Set (R × Set (R ≃ R)), S ⊆ S' ∧ #(S' \ S : Set (R × Set (R ≃ R))) ≤ 1 ∧
        GoodState S' ∧
        (match i with
         | Sum.inl a => a ∈ UsedSlopes S'
         | Sum.inr q => ∃ f ∈ AllFams S', f q.1.1.1 = q.1.1.2 ∧ f q.1.2.1 = q.1.2.2) := by
    intro i S hGS
    have hGS_copy := hGS
    rcases hGS with ⟨hS_lt, hS_ne, hS_uniq, hS_prop, hS_subtr, hS_tr⟩
    have hdiff_ins : ∀ x : R × Set (R ≃ R), #(insert x S \ S : Set (R × Set (R ≃ R))) ≤ 1 := by
      intro x
      have hsub : (insert x S \ S : Set (R × Set (R ≃ R))) ⊆ {x} := by
        rintro y ⟨rfl | hy, hny⟩
        · rfl
        · exact absurd hy hny
      exact (Cardinal.mk_le_mk_of_subset hsub).trans (by simp)
    rcases i with a | q
    · -- Case 1: cover slope `a : R`.
      by_cases haU : a ∈ UsedSlopes S
      · exact ⟨S, Set.Subset.rfl, by simp, hGS_copy, haU⟩
      · have ha0 : a ≠ L.zero := fun h => haU (Or.inl (Or.inl h))
        have ha1 : a ≠ L.one := fun h => haU (Or.inl (Or.inr h))
        let 𝒜₀ : Set (R ≃ R) := {L.mulEquiv a ha0}
        have h𝒜₀_sub : 𝒜₀ ⊆ AllFams S := by
          rintro _ rfl
          exact Or.inl (Or.inl ⟨a, ha0, rfl⟩)
        have h𝒜₀_par : FamParallel 𝒜₀ 𝒜₀ := by
          rintro _ rfl _ rfl hne; exact absurd rfl hne
        have h𝒜₀_tr : FamTransversal 𝒜₀ (AllFams S \ 𝒜₀) := by
          rintro _ rfl g ⟨hgS, hg0⟩ hne
          rcases hgS with (⟨c, hc, rfl⟩ | ⟨b, rfl⟩) | hU
          · refine ⟨L.zero, (L.mulEquiv_zero a ha0).trans (L.mulEquiv_zero c hc).symm, ?_⟩
            intro x hx
            exact hbase_subtr _ ⟨a, ha0, rfl⟩ _ ⟨c, hc, rfl⟩ hne x L.zero hx
              ((L.mulEquiv_zero a ha0).trans (L.mulEquiv_zero c hc).symm)
          · obtain ⟨x, hx, huniq⟩ := hplus_base_tr b a ha0 ha1
            exact ⟨x, hx.symm, fun x' hx' => huniq x' hx'.symm⟩
          · obtain ⟨x, hgx⟩ := Set.mem_iUnion.mp hU
            have hLa_not : L.mulEquiv a ha0 ∉ x.1.2 := by
              intro hmem
              have h1 := (hS_prop x.1 x.2).2.2.2 _ hmem
              rw [mulEquiv_zero, mulEquiv_one, (L.tl2 x.1.1).1] at h1
              exact haU (Or.inr ⟨x.1, x.2, h1.symm⟩)
            obtain ⟨z, hz, huniq⟩ := hS_tr x.1 x.2 g hgx (L.mulEquiv a ha0)
              ⟨Or.inl (Or.inl ⟨a, ha0, rfl⟩), hLa_not⟩ hne.symm
            exact ⟨z, hz.symm, fun z' hz' => huniq z' hz'.symm⟩
        have h𝒜₀_lt : #𝒜₀ < #R := by
          rw [Cardinal.mk_singleton]
          exact Cardinal.one_lt_aleph0.trans_le hinf
        obtain ⟨μ, hμ_lt, hμ⟩ := hsup_of_good S hGS_copy
        have hsup' : ∃ μ' : Cardinal.{u}, μ' < #R ∧
            ∀ p : R × R, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) → #{f : AllFams S | f.1 p.1 = p.2} ≤ μ' :=
          ⟨μ, hμ_lt, fun p hp => hμ p (fun h0 => hp _ rfl (by rw [h0, mulEquiv_zero]))⟩
        have h𝒜₀_eq : ∀ f ∈ 𝒜₀, f L.one = L.puls a (f L.zero) := by
          rintro _ rfl
          rw [mulEquiv_one, mulEquiv_zero, (L.tl2 a).1]
        have h𝒜₁_ne : ∀ f ∈ AllFams S \ 𝒜₀, ∃ b : R, b ≠ a ∧ f L.one = L.puls b (f L.zero) := by
          rintro f ⟨hfS, hf0⟩
          rcases hslope_of_good S hGS_copy f hfS with hfz | ⟨b, hbU, hfb⟩
          · -- `f 0 = 0`, so `f = mulEquiv c` for some `c ≠ a`
            -- (or `f ∈ x.2` with `f 0 = 0` → `f = mulEquiv x.1`).
            refine ⟨f L.one, ?_, by rw [hfz, (L.tl2 (f L.one)).1]⟩
            intro hfa
            have hne : f ≠ L.mulEquiv a ha0 := fun h => hf0 h
            have h0 : f L.zero = L.mulEquiv a ha0 L.zero := hfz.trans (L.mulEquiv_zero a ha0).symm
            have h1 : f L.one = L.mulEquiv a ha0 L.one := hfa.trans (L.mulEquiv_one a ha0).symm
            exact L.zero_ne_one (hS_subtr f hfS (L.mulEquiv a ha0) (h𝒜₀_sub rfl) hne
              L.zero L.one h0 h1)
          · exact ⟨b, fun h => haU (h ▸ hbU), hfb⟩
        obtain ⟨ℱ, h𝒜₀ℱ, hℱ_par, hℱ_tr, hℱ_cov, hℱ_eq⟩ :=
          exists_partition_bijections L.puls L.zero L.one a hpuls_loop L.zero_ne_one ha0
            h𝒜₀_par hS_subtr h𝒜₀_tr h𝒜₀_lt hsup' h𝒜₀_eq h𝒜₁_ne
        exact ⟨insert (a, ℱ) S, Set.subset_insert _ _, hdiff_ins (a, ℱ),
          hinsert_good S a ha0 ℱ hGS_copy haU (h𝒜₀ℱ rfl) hℱ_par hℱ_tr hℱ_cov hℱ_eq,
          Or.inr ⟨(a, ℱ), Or.inl rfl, rfl⟩⟩
    · -- Case 2: cover pair `q : Pair2 L`.
      by_cases hcov : ∃ f ∈ AllFams S, f q.1.1.1 = q.1.1.2 ∧ f q.1.2.1 = q.1.2.2
      · exact ⟨S, Set.Subset.rfl, by simp, hGS_copy, hcov⟩
      · push Not at hcov
        have hU_lt : #(UsedSlopes S) < #R :=
          lt_of_le_of_lt (Cardinal.mk_union_le _ _)
            (Cardinal.add_lt_of_lt hinf
              (lt_of_le_of_lt (mk_pair_le_two _ _) (lt_of_lt_of_le (by norm_num) hinf))
              (lt_of_le_of_lt Cardinal.mk_image_le hS_lt))
        have hU_cov : ∀ b ∈ UsedSlopes S, b ≠ L.zero → ∀ y : R,
            ∃ f ∈ AllFams S, f L.zero = y ∧ f L.one = L.puls b y := by
          intro b hbU hb0 y
          rcases hbU with (rfl | rfl) | ⟨x, hxS, rfl⟩
          · exact absurd rfl hb0
          · refine ⟨L.addEquiv y, Or.inl (Or.inr ⟨y, rfl⟩), L.addEquiv_zero y, ?_⟩
            rw [addEquiv_apply, hp1p]
          · obtain ⟨f, hf, hfy⟩ := (hS_prop x hxS).2.2.1 (L.zero, y)
            exact ⟨f, Or.inr (Set.mem_iUnion.mpr ⟨⟨x, hxS⟩, hf⟩), hfy,
              (hS_prop x hxS).2.2.2 f hf ▸ hfy ▸ rfl⟩
        obtain ⟨a, ha0, φ, y₀, haU, hφ_inj, hφ_lt, hp1φ, hp2φ, h0φ, h1φ, hφ_disj, hφ_subtr⟩ :=
          claim_27_7_7 L (Or.inl (Or.inl rfl)) hU_lt (hslope_of_good S hGS_copy) hU_cov
            (hsup_of_good S hGS_copy) q (fun f hf ⟨h1, h2⟩ => hcov f hf h1 h2)
        let 𝒜₀_1 : Set (R ≃ R) := {L.mulEquiv a ha0}
        have h𝒜₀1_sub : 𝒜₀_1 ⊆ AllFams S := by
          rintro _ rfl; exact Or.inl (Or.inl ⟨a, ha0, rfl⟩)
        have h𝒜₀1_lt : #𝒜₀_1 < #R := by
          rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hinf
        obtain ⟨μ, hμ_lt, hμ⟩ := hsup_of_good S hGS_copy
        have hsup1 : ∃ μ' : Cardinal.{u}, μ' < #R ∧
            ∀ p : R × R, (∀ f ∈ 𝒜₀_1, f p.1 ≠ p.2) → #{f : AllFams S | f.1 p.1 = p.2} ≤ μ' :=
          ⟨μ, hμ_lt, fun p hp => hμ p (fun h0 => hp _ rfl (by rw [h0, mulEquiv_zero]))⟩
        obtain ⟨Φ, hΦ_ext, hΦ_disj, hΦ_tr⟩ :=
          exists_bijection_extending h𝒜₀1_sub hS_subtr h𝒜₀1_lt hsup1
            hφ_inj hφ_lt (fun p hp _ hf => hf ▸ hφ_disj p hp) hφ_subtr
        -- Now apply Lemma 27.7.4 to `𝒜₀ := {L_a, Φ}` and `𝒜₁ := {Φ} ∪ AllFams S`.
        let 𝒜₀ : Set (R ≃ R) := {L.mulEquiv a ha0, Φ}
        let 𝒜₁ : Set (R ≃ R) := insert Φ (AllFams S)
        have hΦ_not_S : Φ ∉ AllFams S := by
          intro hΦS
          rcases hslope_of_good S hGS_copy Φ hΦS with h0 | ⟨b, hbU, hfb⟩
          · exact hΦ_disj (L.mulEquiv a ha0) rfl L.zero (h0.trans (L.mulEquiv_zero a ha0).symm)
          · have hba : b = a := (L.tl3 (Φ L.zero) (Φ L.one)).1.unique hfb.symm
              (by rw [hΦ_ext _ h0φ, hΦ_ext _ h1φ])
            exact haU (hba ▸ hbU)
        have h𝒜₀_par : FamParallel 𝒜₀ 𝒜₀ := by
          rintro f (rfl | rfl) g (rfl | rfl) hne x
          · exact absurd rfl hne
          · exact (hΦ_disj _ rfl x).symm
          · exact hΦ_disj _ rfl x
          · exact absurd rfl hne
        have h𝒜₁_subtr : FamSubtransversal 𝒜₁ 𝒜₁ := by
          rintro f (rfl | hf) g (rfl | hg) hne x₁ x₂ h1 h2
          · exact absurd rfl hne
          · by_cases hgL : g = L.mulEquiv a ha0
            · exact absurd h1 (hΦ_disj g hgL x₁)
            · exact (hΦ_tr g ⟨hg, hgL⟩).unique h1 h2
          · by_cases hfL : f = L.mulEquiv a ha0
            · exact absurd h1.symm (hΦ_disj f hfL x₁)
            · exact (hΦ_tr f ⟨hf, hfL⟩).unique h1.symm h2.symm
          · exact hS_subtr f hf g hg hne x₁ x₂ h1 h2
        have h𝒜₀_tr : FamTransversal 𝒜₀ (𝒜₁ \ 𝒜₀) := by
          rintro f (rfl | rfl) g ⟨hg1, hg0⟩ hne
          · have hgS : g ∈ AllFams S := hg1.elim (fun h => absurd (Or.inr h) hg0) id
            have hgL : g ≠ L.mulEquiv a ha0 := fun h => hg0 (Or.inl h)
            rcases hgS with (⟨c, hc, rfl⟩ | ⟨b, rfl⟩) | hU
            · refine ⟨L.zero, (L.mulEquiv_zero a ha0).trans (L.mulEquiv_zero c hc).symm, ?_⟩
              intro x hx
              exact hbase_subtr _ ⟨a, ha0, rfl⟩ _ ⟨c, hc, rfl⟩ hne x L.zero hx
                ((L.mulEquiv_zero a ha0).trans (L.mulEquiv_zero c hc).symm)
            · have ha1 : a ≠ L.one := fun h => haU (Or.inl (Or.inr h))
              obtain ⟨x, hx, huniq⟩ := hplus_base_tr b a ha0 ha1
              exact ⟨x, hx.symm, fun x' hx' => huniq x' hx'.symm⟩
            · obtain ⟨x, hgx⟩ := Set.mem_iUnion.mp hU
              have hLa_not : L.mulEquiv a ha0 ∉ x.1.2 := by
                intro hmem
                have h1 := (hS_prop x.1 x.2).2.2.2 _ hmem
                rw [mulEquiv_zero, mulEquiv_one, (L.tl2 x.1.1).1] at h1
                exact haU (Or.inr ⟨x.1, x.2, h1.symm⟩)
              obtain ⟨z, hz, huniq⟩ := hS_tr x.1 x.2 g hgx (L.mulEquiv a ha0)
                ⟨Or.inl (Or.inl ⟨a, ha0, rfl⟩), hLa_not⟩ hne.symm
              exact ⟨z, hz.symm, fun z' hz' => huniq z' hz'.symm⟩
          · have hgS : g ∈ AllFams S := hg1.elim (fun h => absurd (Or.inr h) hg0) id
            have hgL : g ≠ L.mulEquiv a ha0 := fun h => hg0 (Or.inl h)
            exact hΦ_tr g ⟨hgS, hgL⟩
        have h𝒜₀_lt : #𝒜₀ < #R :=
          lt_of_le_of_lt (mk_pair_le_two _ _) (lt_of_lt_of_le (by norm_num) hinf)
        have hsup2 : ∃ μ' : Cardinal.{u}, μ' < #R ∧
            ∀ p : R × R, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) → #{f : 𝒜₁ | f.1 p.1 = p.2} ≤ μ' := by
          refine ⟨μ, hμ_lt, fun p hp => ?_⟩
          have hle := hμ p (fun h0 => hp _ (Or.inl rfl) (by rw [h0, mulEquiv_zero]))
          let emb : {f : 𝒜₁ | f.1 p.1 = p.2} → {f : AllFams S | f.1 p.1 = p.2} :=
            fun ⟨⟨f, hf⟩, hfp⟩ =>
              ⟨⟨f, hf.elim (fun h => absurd (h ▸ hfp) (hp Φ (Or.inr rfl))) id⟩, hfp⟩
          have hinj : Function.Injective emb := by
            rintro ⟨⟨f₁, _⟩, _⟩ ⟨⟨f₂, _⟩, _⟩ h
            exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
          exact (Cardinal.mk_le_of_injective hinj).trans hle
        have h𝒜₀_eq : ∀ f ∈ 𝒜₀, f L.one = L.puls a (f L.zero) := by
          rintro f (rfl | rfl)
          · rw [mulEquiv_one, mulEquiv_zero, (L.tl2 a).1]
          · rw [hΦ_ext _ h0φ, hΦ_ext _ h1φ]
        have h𝒜₁_ne : ∀ f ∈ 𝒜₁ \ 𝒜₀, ∃ b : R, b ≠ a ∧ f L.one = L.puls b (f L.zero) := by
          rintro f ⟨hf1, hf0⟩
          have hfS : f ∈ AllFams S := hf1.elim (fun h => absurd (Or.inr h) hf0) id
          rcases hslope_of_good S hGS_copy f hfS with hfz | ⟨b, hbU, hfb⟩
          · refine ⟨f L.one, ?_, by rw [hfz, (L.tl2 (f L.one)).1]⟩
            intro hfa
            have hne : f ≠ L.mulEquiv a ha0 := fun h => hf0 (Or.inl h)
            have h0 : f L.zero = L.mulEquiv a ha0 L.zero := hfz.trans (L.mulEquiv_zero a ha0).symm
            have h1 : f L.one = L.mulEquiv a ha0 L.one := hfa.trans (L.mulEquiv_one a ha0).symm
            exact L.zero_ne_one (hS_subtr f hfS (L.mulEquiv a ha0) (h𝒜₀1_sub rfl) hne
              L.zero L.one h0 h1)
          · exact ⟨b, fun h => haU (h ▸ hbU), hfb⟩
        obtain ⟨ℱ, h𝒜₀ℱ, hℱ_par, hℱ_tr, hℱ_cov, hℱ_eq⟩ :=
          exists_partition_bijections L.puls L.zero L.one a hpuls_loop L.zero_ne_one ha0
            h𝒜₀_par h𝒜₁_subtr h𝒜₀_tr h𝒜₀_lt hsup2 h𝒜₀_eq h𝒜₁_ne
        have hℱ_tr' : FamTransversal ℱ (AllFams S \ {L.mulEquiv a ha0}) := by
          intro f hf g ⟨hgS, hgL⟩ hne
          exact hℱ_tr f hf g ⟨Or.inr hgS, fun h => h.elim hgL (fun h' => hΦ_not_S (h' ▸ hgS))⟩ hne
        refine ⟨insert (a, ℱ) S, Set.subset_insert _ _, hdiff_ins (a, ℱ),
          hinsert_good S a ha0 ℱ hGS_copy haU (h𝒜₀ℱ (Or.inl rfl)) hℱ_par hℱ_tr' hℱ_cov hℱ_eq,
          ⟨Φ, Or.inr (Set.mem_iUnion.mpr ⟨⟨(a, ℱ), Or.inl rfl⟩, h𝒜₀ℱ (Or.inr rfl)⟩),
            hΦ_ext _ hp1φ, hΦ_ext _ hp2φ⟩⟩
  -- Transfinite recursion along `(I, r)`.
  let recF : ∀ i : I, (∀ j : I, r j i → Set (R × Set (R ≃ R))) → Set (R × Set (R ≃ R)) :=
    fun i prev =>
      let S_lt : Set (R × Set (R ≃ R)) := ⋃ j : {j : I | r j i}, prev j.1 j.2
      if h : GoodState S_lt then Classical.choose (hstep i S_lt h) else S_lt
  let seq : I → Set (R × Set (R ≃ R)) := WellFounded.fix (IsWellOrder.wf (r := r)) recF
  have hseq_eq : ∀ i : I, seq i = recF i (fun j _ => seq j) :=
    fun i => WellFounded.fix_eq (IsWellOrder.wf (r := r)) recF i
  let seqLt (i : I) : Set (R × Set (R ≃ R)) := ⋃ j : {j : I | r j i}, seq j.1
  have hind : ∀ i : I,
      GoodState (seqLt i) ∧
      seqLt i ⊆ seq i ∧
      #(seq i \ seqLt i : Set (R × Set (R ≃ R))) ≤ 1 ∧
      GoodState (seq i) ∧
      (match i with
       | Sum.inl a => a ∈ UsedSlopes (seq i)
       | Sum.inr q => ∃ f ∈ AllFams (seq i), f q.1.1.1 = q.1.1.2 ∧ f q.1.2.1 = q.1.2.2) := by
    intro i
    induction i using (IsWellOrder.wf (r := r)).induction with
    | h i ih =>
    have hmono_lt : ∀ {j k : I}, r j k → r k i → seq j ⊆ seq k := fun {j k} hjk hki =>
      Set.Subset.trans
        (fun x hx => Set.mem_iUnion.mpr ⟨(⟨j, hjk⟩ : {j : I | r j k}), hx⟩)
        (ih k hki).2.1
    have hgood_lt : GoodState (seqLt i) := by
      have hpair_S : ∀ x ∈ seqLt i, ∀ y ∈ seqLt i, ∃ j : I, r j i ∧ x ∈ seq j ∧ y ∈ seq j := by
        intro x hx y hy
        obtain ⟨⟨j₁, hj₁⟩, hxj⟩ := Set.mem_iUnion.mp hx
        obtain ⟨⟨j₂, hj₂⟩, hyj⟩ := Set.mem_iUnion.mp hy
        rcases trichotomous_of r j₁ j₂ with hlt | rfl | hgt
        · exact ⟨j₂, hj₂, hmono_lt hlt hj₂ hxj, hyj⟩
        · exact ⟨j₁, hj₁, hxj, hyj⟩
        · exact ⟨j₁, hj₁, hxj, hmono_lt hgt hj₁ hyj⟩
      have hpair_F : ∀ f ∈ AllFams (seqLt i), ∀ g ∈ AllFams (seqLt i),
          (f ∈ initFam ∧ g ∈ initFam) ∨
          ∃ j : I, r j i ∧ f ∈ AllFams (seq j) ∧ g ∈ AllFams (seq j) := by
        intro f hf g hg
        rcases hf with hf | hf <;> rcases hg with hg | hg
        · exact Or.inl ⟨hf, hg⟩
        · obtain ⟨x, hgx⟩ := Set.mem_iUnion.mp hg
          obtain ⟨⟨j, hji⟩, hxj⟩ := Set.mem_iUnion.mp x.2
          exact Or.inr ⟨j, hji, Or.inl hf, Or.inr (Set.mem_iUnion.mpr ⟨⟨x.1, hxj⟩, hgx⟩)⟩
        · obtain ⟨x, hfx⟩ := Set.mem_iUnion.mp hf
          obtain ⟨⟨j, hji⟩, hxj⟩ := Set.mem_iUnion.mp x.2
          exact Or.inr ⟨j, hji, Or.inr (Set.mem_iUnion.mpr ⟨⟨x.1, hxj⟩, hfx⟩), Or.inl hg⟩
        · obtain ⟨x, hfx⟩ := Set.mem_iUnion.mp hf
          obtain ⟨y, hgy⟩ := Set.mem_iUnion.mp hg
          obtain ⟨j, hji, hxj, hyj⟩ := hpair_S x.1 x.2 y.1 y.2
          exact Or.inr ⟨j, hji,
            Or.inr (Set.mem_iUnion.mpr ⟨⟨x.1, hxj⟩, hfx⟩),
            Or.inr (Set.mem_iUnion.mpr ⟨⟨y.1, hyj⟩, hgy⟩)⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hcov : seqLt i ⊆ ⋃ j : {j : I | r j i}, (seq j.1 \ seqLt j.1) := by
          intro x hx
          obtain ⟨⟨j, hji⟩, hxj⟩ := Set.mem_iUnion.mp hx
          have hex : ∃ j : I, r j i ∧ x ∈ seq j := ⟨j, hji, hxj⟩
          let j₀ := (IsWellOrder.wf (r := r)).min {j : I | r j i ∧ x ∈ seq j} hex
          have hj₀ := (IsWellOrder.wf (r := r)).min_mem {j : I | r j i ∧ x ∈ seq j} hex
          refine Set.mem_iUnion.mpr ⟨⟨j₀, hj₀.1⟩, hj₀.2, ?_⟩
          intro hlt
          obtain ⟨⟨k, hkj₀⟩, hxk⟩ := Set.mem_iUnion.mp hlt
          exact (IsWellOrder.wf (r := r)).not_lt_min {j : I | r j i ∧ x ∈ seq j}
            ⟨IsTrans.trans k j₀ i hkj₀ hj₀.1, hxk⟩ hkj₀
        have hinit_lt : #{j : I | r j i} < #R := by
          rw [← hI_mk]; exact mk_initSeg_lt hr_ord i
        have hu_le : #(⋃ j : {j : I | r j i}, (seq j.1 \ seqLt j.1)) ≤ #{j : I | r j i} := by
          simpa using Cardinal.mk_iUnion_le_sum_mk.trans
            (Cardinal.sum_le_sum _ _ fun (j : {j : I | r j i}) => (ih j.1 j.2).2.2.1)
        exact lt_of_le_of_lt ((Cardinal.mk_le_mk_of_subset hcov).trans hu_le) hinit_lt
      · intro x hx
        obtain ⟨⟨j, hji⟩, hxj⟩ := Set.mem_iUnion.mp hx
        exact (ih j hji).2.2.2.1.2.1 x hxj
      · intro x hx y hy heq
        obtain ⟨j, hji, hxj, hyj⟩ := hpair_S x hx y hy
        exact (ih j hji).2.2.2.1.2.2.1 x hxj y hyj heq
      · intro x hx
        obtain ⟨⟨j, hji⟩, hxj⟩ := Set.mem_iUnion.mp hx
        exact (ih j hji).2.2.2.1.2.2.2.1 x hxj
      · intro f hf g hg hne x₁ x₂ h1 h2
        rcases hpair_F f hf g hg with ⟨h1', h2'⟩ | ⟨j, hji, h1', h2'⟩
        · exact hinit_subtr f h1' g h2' hne x₁ x₂ h1 h2
        · exact (ih j hji).2.2.2.1.2.2.2.2.1 f h1' g h2' hne x₁ x₂ h1 h2
      · intro x hx f hf g hg hne
        obtain ⟨⟨j₁, hj₁⟩, hxj⟩ := Set.mem_iUnion.mp hx
        rcases hg.1 with hgI | hgU
        · exact (ih j₁ hj₁).2.2.2.1.2.2.2.2.2 x hxj f hf g ⟨Or.inl hgI, hg.2⟩ hne
        · obtain ⟨y, hgy⟩ := Set.mem_iUnion.mp hgU
          obtain ⟨j, hji, hxj', hyj'⟩ := hpair_S x hx y.1 y.2
          exact (ih j hji).2.2.2.1.2.2.2.2.2 x hxj' f hf g
            ⟨Or.inr (Set.mem_iUnion.mpr ⟨⟨y.1, hyj'⟩, hgy⟩), hg.2⟩ hne
    have hseq_i : seq i = Classical.choose (hstep i (seqLt i) hgood_lt) := by
      rw [hseq_eq i]
      exact dite_eq_left hgood_lt
    have hspec := Classical.choose_spec (hstep i (seqLt i) hgood_lt)
    rw [← hseq_i] at hspec
    exact ⟨hgood_lt, hspec⟩
  -- Collect all spreads `S_all := ⋃ i : I, seq i`.
  let S_all : Set (R × Set (R ≃ R)) := ⋃ i : I, seq i
  have hmono : ∀ {j k : I}, r j k → seq j ⊆ seq k := fun hjk =>
    Set.Subset.trans
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨_, hjk⟩, hx⟩)
      (hind _).2.1
  have hpair_all : ∀ x ∈ S_all, ∀ y ∈ S_all, ∃ i : I, x ∈ seq i ∧ y ∈ seq i := by
    intro x hx y hy
    obtain ⟨i₁, hxi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨i₂, hyi⟩ := Set.mem_iUnion.mp hy
    rcases trichotomous_of r i₁ i₂ with hlt | rfl | hgt
    · exact ⟨i₂, hmono hlt hxi, hyi⟩
    · exact ⟨i₁, hxi, hyi⟩
    · exact ⟨i₁, hxi, hmono hgt hyi⟩
  -- For every `a ≠ 0`, define the spread `spread a : Set (R ≃ R)`.
  have hex_spread : ∀ a : R, a ≠ L.zero →
      ∃ ℱ : Set (R ≃ R),
        (∀ ha : a ≠ L.zero, L.mulEquiv a ha ∈ ℱ) ∧
        FamParallel ℱ ℱ ∧
        (∀ p : R × R, ∃ f ∈ ℱ, f p.1 = p.2) ∧
        (∀ f ∈ ℱ, f L.one = L.puls a (f L.zero)) ∧
        (a = L.one → ℱ = plusLines) ∧
        (a ≠ L.one → (a, ℱ) ∈ S_all) := by
    intro a ha0
    by_cases ha1 : a = L.one
    · subst ha1
      refine ⟨plusLines, ?_, hplus_par, ?_, ?_, fun _ => rfl, fun h => absurd rfl h⟩
      · intro ha; rw [mulEquiv_one_eq_addEquiv_zero]; exact ⟨L.zero, rfl⟩
      · intro p
        obtain ⟨b, hb, _⟩ := (L.tl1 p.1 p.2).2
        exact ⟨L.addEquiv b, ⟨b, rfl⟩, hb⟩
      · rintro f ⟨b, rfl⟩
        rw [addEquiv_zero, addEquiv_apply, hp1p]
    · have haU := (hind (Sum.inl a)).2.2.2.2
      dsimp only at haU
      rcases haU with (rfl | rfl) | ⟨x, hx, rfl⟩
      · exact absurd rfl ha0
      · exact absurd rfl ha1
      · have hp := (hind (Sum.inl x.1)).2.2.2.1.2.2.2.1 x hx
        refine ⟨x.2, fun ha => ?_, hp.2.1, hp.2.2.1, hp.2.2.2,
          fun h => absurd h ha1, fun _ => Set.mem_iUnion.mpr ⟨Sum.inl x.1, hx⟩⟩
        obtain ⟨ha', hmem⟩ := hp.1
        exact hmem
  let spread (a : R) (ha0 : a ≠ L.zero) : Set (R ≃ R) := Classical.choose (hex_spread a ha0)
  have hspread_spec : ∀ (a : R) (ha0 : a ≠ L.zero),
      (L.mulEquiv a ha0 ∈ spread a ha0) ∧
      FamParallel (spread a ha0) (spread a ha0) ∧
      (∀ p : R × R, ∃ f ∈ spread a ha0, f p.1 = p.2) ∧
      (∀ f ∈ spread a ha0, f L.one = L.puls a (f L.zero)) ∧
      (a = L.one → spread a ha0 = plusLines) ∧
      (a ≠ L.one → (a, spread a ha0) ∈ S_all) := fun a ha0 =>
    let h := Classical.choose_spec (hex_spread a ha0)
    ⟨h.1 ha0, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  -- Distinct nonzero spreads are mutually transversal.
  have hspread_tr : ∀ (a : R) (ha0 : a ≠ L.zero) (c : R) (hc0 : c ≠ L.zero),
      a ≠ c → FamTransversal (spread a ha0) (spread c hc0) := by
    intro a ha0 c hc0 hac f hf g hg hne
    by_cases ha1 : a = L.one
    · have hsp_a : spread a ha0 = plusLines := (hspread_spec a ha0).2.2.2.2.1 ha1
      have hc1 : c ≠ L.one := fun h => hac (ha1.trans h.symm)
      have hc_in : (c, spread c hc0) ∈ S_all := (hspread_spec c hc0).2.2.2.2.2 hc1
      obtain ⟨i, hci⟩ := Set.mem_iUnion.mp hc_in
      have hf_not : f ∉ spread c hc0 := by
        intro hfc
        have h1 := (hspread_spec a ha0).2.2.2.1 f hf
        have h2 := (hspread_spec c hc0).2.2.2.1 f hfc
        exact hac ((L.tl3 (f L.zero) (f L.one)).1.unique h1.symm h2.symm)
      obtain ⟨x, hx, huniq⟩ := (hind i).2.2.2.1.2.2.2.2.2 (c, spread c hc0) hci g hg f
        ⟨Or.inl (Or.inr (hsp_a ▸ hf)), hf_not⟩ hne.symm
      exact ⟨x, hx.symm, fun x' hx' => huniq x' hx'.symm⟩
    · have ha_in : (a, spread a ha0) ∈ S_all := (hspread_spec a ha0).2.2.2.2.2 ha1
      have hg_not : g ∉ spread a ha0 := by
        intro hga
        have h1 := (hspread_spec a ha0).2.2.2.1 g hga
        have h2 := (hspread_spec c hc0).2.2.2.1 g hg
        exact hac ((L.tl3 (g L.zero) (g L.one)).1.unique h1.symm h2.symm)
      by_cases hc1 : c = L.one
      · have hsp_c : spread c hc0 = plusLines := (hspread_spec c hc0).2.2.2.2.1 hc1
        obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha_in
        exact (hind i).2.2.2.1.2.2.2.2.2 (a, spread a ha0) hai f hf g
          ⟨Or.inl (Or.inr (hsp_c ▸ hg)), hg_not⟩ hne
      · have hc_in : (c, spread c hc0) ∈ S_all := (hspread_spec c hc0).2.2.2.2.2 hc1
        obtain ⟨i, hai, hci⟩ := hpair_all _ ha_in _ hc_in
        exact (hind i).2.2.2.1.2.2.2.2.2 (a, spread a ha0) hai f hf g
          ⟨Or.inr (Set.mem_iUnion.mpr ⟨⟨(c, spread c hc0), hci⟩, hg⟩), hg_not⟩ hne
  -- Define `lineFn a ha0 b` = unique `f ∈ spread a ha0` with `f 0 = b`.
  have huniq_line : ∀ (a : R) (ha0 : a ≠ L.zero) (b : R),
      ∃! f : R ≃ R, f ∈ spread a ha0 ∧ f L.zero = b := by
    intro a ha0 b
    obtain ⟨f, hf, hfb⟩ := (hspread_spec a ha0).2.2.1 (L.zero, b)
    refine ⟨f, ⟨hf, hfb⟩, ?_⟩
    rintro g ⟨hg, hgb⟩
    by_contra hne
    exact (hspread_spec a ha0).2.1 g hg f hf hne L.zero (hgb.trans hfb.symm)
  let lineFn (a : R) (ha0 : a ≠ L.zero) (b : R) : R ≃ R :=
    Classical.choose (huniq_line a ha0 b).exists
  have hlineFn_mem : ∀ a ha0 b, lineFn a ha0 b ∈ spread a ha0 := fun a ha0 b =>
    (Classical.choose_spec (huniq_line a ha0 b).exists).1
  have hlineFn_zero : ∀ a ha0 b, lineFn a ha0 b L.zero = b := fun a ha0 b =>
    (Classical.choose_spec (huniq_line a ha0 b).exists).2
  have hlineFn_eq : ∀ a ha0 b f, f ∈ spread a ha0 → f L.zero = b → lineFn a ha0 b = f :=
    fun a ha0 b f hf hfb =>
      (huniq_line a ha0 b).unique ⟨hlineFn_mem a ha0 b, hlineFn_zero a ha0 b⟩ ⟨hf, hfb⟩
  -- Define the ternar `M : Ternar R` directly!
  let T : R → R → R → R := fun x a b =>
    if ha : a = L.zero then b else lineFn a ha b x
  have hT_zero : ∀ x b, T x L.zero b = b := fun x b => dite_eq_left rfl
  have hT_ne : ∀ x a (ha : a ≠ L.zero) b, T x a b = lineFn a ha b x :=
    fun x a ha b => dite_eq_right ha
  have hT_t2 : ∀ a x y : R, ∃! b : R, T x a b = y := by
    intro a x y
    by_cases ha : a = L.zero
    · subst ha
      exact ⟨y, hT_zero x y, fun b hb => (hT_zero x b).symm.trans hb⟩
    · obtain ⟨f, hf, hfx⟩ := (hspread_spec a ha).2.2.1 (x, y)
      refine ⟨f L.zero, ?_, ?_⟩
      · dsimp only
        rw [hT_ne x a ha, hlineFn_eq a ha (f L.zero) f hf rfl]
        exact hfx
      · intro b hb
        rw [hT_ne x a ha] at hb
        have heq : lineFn a ha b = f := by
          by_contra hne
          exact (hspread_spec a ha).2.1 _ (hlineFn_mem a ha b) f hf hne x (hb.trans hfx.symm)
        rw [← hlineFn_zero a ha b, heq]
  have hT_t3 : ∀ a b c d : R, a ≠ c → ∃! x : R, T x a b = T x c d := by
    intro a b c d hac
    by_cases ha : a = L.zero
    · subst ha
      have hc : c ≠ L.zero := hac.symm
      refine ⟨(lineFn c hc d).symm b, ?_, ?_⟩
      · dsimp only; rw [hT_zero, hT_ne _ c hc, Equiv.apply_symm_apply]
      · intro x hx
        rw [hT_zero, hT_ne _ c hc] at hx
        exact (lineFn c hc d).injective (hx.symm.trans ((lineFn c hc d).apply_symm_apply b).symm)
    · by_cases hc : c = L.zero
      · subst hc
        refine ⟨(lineFn a ha b).symm d, ?_, ?_⟩
        · dsimp only; rw [hT_ne _ a ha, hT_zero, Equiv.apply_symm_apply]
        · intro x hx
          rw [hT_ne _ a ha, hT_zero] at hx
          exact (lineFn a ha b).injective (hx.trans ((lineFn a ha b).apply_symm_apply d).symm)
      · have hne_fn : lineFn a ha b ≠ lineFn c hc d := by
          intro h
          have h1 := (hspread_spec a ha).2.2.2.1 _ (hlineFn_mem a ha b)
          have h2 := (hspread_spec c hc).2.2.2.1 _ (hlineFn_mem c hc d)
          rw [h] at h1
          exact hac ((L.tl3 (lineFn c hc d L.zero) (lineFn c hc d L.one)).1.unique h1.symm h2.symm)
        obtain ⟨x, hx, huniq⟩ := hspread_tr a ha c hc hac
          (lineFn a ha b) (hlineFn_mem a ha b) (lineFn c hc d) (hlineFn_mem c hc d) hne_fn
        refine ⟨x, ?_, ?_⟩
        · dsimp only; rw [hT_ne _ a ha, hT_ne _ c hc]; exact hx
        · intro x' hx'
          rw [hT_ne _ a ha, hT_ne _ c hc] at hx'
          exact huniq x' hx'
  let M : Ternar R :=
    { T := T
      zero := L.zero
      one := L.one
      zero_ne_one := L.zero_ne_one
      t1_zero_right := hT_zero
      t1_zero_left := fun a b => by
        by_cases ha : a = L.zero
        · subst ha; exact hT_zero L.zero b
        · rw [hT_ne L.zero a ha b, hlineFn_zero a ha b]
      t1_one_right := fun x => by
        rw [hT_ne x L.one L.zero_ne_one.symm L.zero]
        have heq := hlineFn_eq L.one L.zero_ne_one.symm L.zero (L.mulEquiv L.one L.zero_ne_one.symm)
          (hspread_spec L.one L.zero_ne_one.symm).1 (L.mulEquiv_zero L.one L.zero_ne_one.symm)
        rw [heq, mulEquiv_apply, (L.tl4 x).2.2.1]
      t1_one_left := fun a => by
        by_cases ha : a = L.zero
        · subst ha; exact hT_zero L.one L.zero
        · rw [hT_ne L.one a ha L.zero]
          have heq := hlineFn_eq a ha L.zero (L.mulEquiv a ha)
            (hspread_spec a ha).1 (L.mulEquiv_zero a ha)
          rw [heq, mulEquiv_one]
      t2 := hT_t2
      t3 := hT_t3
      t4 := fun x₁ y₁ x₂ y₂ hx12 => by
        have huniq : ∀ ab₁ ab₂ : R × R,
            (T x₁ ab₁.1 ab₁.2 = y₁ ∧ T x₂ ab₁.1 ab₁.2 = y₂) →
            (T x₁ ab₂.1 ab₂.2 = y₁ ∧ T x₂ ab₂.1 ab₂.2 = y₂) → ab₁ = ab₂ := by
          rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨h11, h12⟩ ⟨h21, h22⟩
          have ha : a₁ = a₂ := by
            by_contra hne
            exact hx12 ((hT_t3 a₁ b₁ a₂ b₂ hne).unique (h11.trans h21.symm) (h12.trans h22.symm))
          subst ha
          exact Prod.ext rfl ((hT_t2 a₁ x₁ y₁).unique h11 h21)
        suffices hex : ∃ ab : R × R, T x₁ ab.1 ab.2 = y₁ ∧ T x₂ ab.1 ab.2 = y₂ by
          obtain ⟨ab, hab⟩ := hex
          exact ⟨ab, hab, fun ab' hab' => huniq ab' ab hab' hab⟩
        by_cases hy12 : y₁ = y₂
        · subst hy12
          exact ⟨(L.zero, y₁), hT_zero x₁ y₁, hT_zero x₂ y₁⟩
        · by_cases hp1 : (x₁, y₁) = (L.zero, L.zero)
          · rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
            have hx20 : x₂ ≠ L.zero := hx12.symm
            obtain ⟨a, ha, _⟩ := (L.tl5 x₂ hx20 y₂).2
            have ha0 : a ≠ L.zero := fun h =>
              hy12 (ha.symm.trans (h ▸ (L.tl4 x₂).1)).symm
            refine ⟨(a, L.zero), ?_, ?_⟩
            · rw [hT_ne L.zero a ha0 L.zero, hlineFn_zero a ha0 L.zero]
            · rw [hT_ne x₂ a ha0 L.zero,
                hlineFn_eq a ha0 L.zero (L.mulEquiv a ha0)
                  (hspread_spec a ha0).1 (L.mulEquiv_zero a ha0), mulEquiv_apply, ha]
          · by_cases hp2 : (x₂, y₂) = (L.zero, L.zero)
            · rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              have hx10 : x₁ ≠ L.zero := hx12
              obtain ⟨a, ha, _⟩ := (L.tl5 x₁ hx10 y₁).2
              have ha0 : a ≠ L.zero := fun h =>
                hy12 (ha.symm.trans (h ▸ (L.tl4 x₁).1))
              refine ⟨(a, L.zero), ?_, ?_⟩
              · rw [hT_ne x₁ a ha0 L.zero,
                  hlineFn_eq a ha0 L.zero (L.mulEquiv a ha0)
                    (hspread_spec a ha0).1 (L.mulEquiv_zero a ha0), mulEquiv_apply, ha]
              · rw [hT_ne L.zero a ha0 L.zero, hlineFn_zero a ha0 L.zero]
            · let q : Pair2 L := ⟨((x₁, y₁), (x₂, y₂)), hx12, hy12, hp1, hp2⟩
              obtain ⟨f, hfS, hf1, hf2⟩ := (hind (Sum.inr q)).2.2.2.2
              rcases hfS with (⟨a, ha0, rfl⟩ | ⟨b, rfl⟩) | hU
              · refine ⟨(a, L.zero), ?_, ?_⟩
                · rw [hT_ne x₁ a ha0 L.zero,
                    hlineFn_eq a ha0 L.zero (L.mulEquiv a ha0)
                      (hspread_spec a ha0).1 (L.mulEquiv_zero a ha0)]; exact hf1
                · rw [hT_ne x₂ a ha0 L.zero,
                    hlineFn_eq a ha0 L.zero (L.mulEquiv a ha0)
                      (hspread_spec a ha0).1 (L.mulEquiv_zero a ha0)]; exact hf2
              · refine ⟨(L.one, b), ?_, ?_⟩
                · rw [hT_ne x₁ L.one L.zero_ne_one.symm b,
                    hlineFn_eq L.one L.zero_ne_one.symm b (L.addEquiv b)
                      ((hspread_spec L.one L.zero_ne_one.symm).2.2.2.2.1 rfl ▸ ⟨b, rfl⟩)
                      (L.addEquiv_zero b)]
                  exact hf1
                · rw [hT_ne x₂ L.one L.zero_ne_one.symm b,
                    hlineFn_eq L.one L.zero_ne_one.symm b (L.addEquiv b)
                      ((hspread_spec L.one L.zero_ne_one.symm).2.2.2.2.1 rfl ▸ ⟨b, rfl⟩)
                      (L.addEquiv_zero b)]
                  exact hf2
              · obtain ⟨⟨⟨a, ℱ⟩, hmem⟩, hfℱ⟩ := Set.mem_iUnion.mp hU
                have ha0 : a ≠ L.zero := ((hind (Sum.inr q)).2.2.2.1.2.1 (a, ℱ) hmem).1
                have ha1 : a ≠ L.one := ((hind (Sum.inr q)).2.2.2.1.2.1 (a, ℱ) hmem).2
                have hℱ_eq_sp : ℱ = spread a ha0 := by
                  have h1 : (a, ℱ) ∈ S_all := Set.mem_iUnion.mpr ⟨Sum.inr q, hmem⟩
                  have h2 : (a, spread a ha0) ∈ S_all := (hspread_spec a ha0).2.2.2.2.2 ha1
                  obtain ⟨j, hj1, hj2⟩ := hpair_all _ h1 _ h2
                  exact congrArg Prod.snd ((hind j).2.2.2.1.2.2.1 _ hj1 _ hj2 rfl)
                subst hℱ_eq_sp
                refine ⟨(a, f L.zero), ?_, ?_⟩
                · rw [hT_ne x₁ a ha0 (f L.zero), hlineFn_eq a ha0 (f L.zero) f hfℱ rfl]
                  exact hf1
                · rw [hT_ne x₂ a ha0 (f L.zero), hlineFn_eq a ha0 (f L.zero) f hfℱ rfl]
                  exact hf2 }
  -- Verify `M.toTriloop = L`.
  refine ⟨M, ?_⟩
  have hplus : M.plus = L.add := by
    funext x b
    change T x L.one b = L.add x b
    rw [hT_ne x L.one L.zero_ne_one.symm b,
      hlineFn_eq L.one L.zero_ne_one.symm b (L.addEquiv b)
        ((hspread_spec L.one L.zero_ne_one.symm).2.2.2.2.1 rfl ▸ ⟨b, rfl⟩)
        (L.addEquiv_zero b)]
    rfl
  have hpuls : M.puls = L.puls := by
    funext a b
    change T L.one a b = L.puls a b
    by_cases ha : a = L.zero
    · subst ha
      rw [hT_zero, (L.tl2 b).2]
    · rw [hT_ne L.one a ha b, (hspread_spec a ha).2.2.2.1 _ (hlineFn_mem a ha b),
        hlineFn_zero a ha b]
  have hdot : M.dot = L.mul := by
    funext x a
    change T x a L.zero = L.mul x a
    by_cases ha : a = L.zero
    · subst ha
      rw [hT_zero, (L.tl4 x).1]
    · rw [hT_ne x a ha L.zero,
        hlineFn_eq a ha L.zero (L.mulEquiv a ha) (hspread_spec a ha).1 (L.mulEquiv_zero a ha)]
      rfl
  have htr_eq : ∀ {L₁ L₂ : Triloop R},
      L₁.add = L₂.add → L₁.puls = L₂.puls → L₁.mul = L₂.mul →
      L₁.zero = L₂.zero → L₁.one = L₂.one → L₁ = L₂ := by
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
      rfl rfl rfl rfl rfl
    rfl
  exact htr_eq hplus hpuls hdot rfl rfl

end InfinitePlanar

end Triloop

/-- Theorem 27.7.1 (Hughes–Wilker, 1955–1964): An infinite biloop is planar if and only if it is
concurrent. -/
theorem Biloop.isPlanar_iff_of_infinite {R : Type u} [Infinite R] (B : Biloop R) :
    B.IsPlanar ↔ B.IsConcurrent := by
  refine ⟨fun h => h.isConcurrent, fun hconc => ?_⟩
  have htr : B.toTriloop.IsPlanar :=
    (B.toTriloop.isPlanar_iff_of_infinite).mpr ⟨fun _ => rfl, hconc⟩
  exact htr.toBiloop

end Liner
