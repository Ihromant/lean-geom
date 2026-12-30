import Mathlib.SetTheory.Cardinal.Ordinal
import LeanGeom.Liner.Ternar.Operations

/-!
# Transfinite Extension Lemmas for Infinite Ternars (Chapter 27, §27.7)

Formalizes the set-theoretic extension lemmas used in the Hughes–Wilker
characterization of infinite planar triloops and biloops:
- Lemma 27.7.3: extending a small partial injection to a bijection transversal
  to a family of bijections.
- Lemma 27.7.4 (with Claim 27.7.5): extending a small parallel family of bijections
  to a partition of `X × X` preserving `F(1) = a ∇ F(0)`.

## Main definitions
- `Liner.FamParallel`, `Liner.FamTransversal`, `Liner.FamSubtransversal`
- `Liner.PartSubtransversal`

## Main results
- `Liner.exists_bijection_extending` (Lem 27.7.3)
- `Liner.exists_partition_bijections` (Lem 27.7.4, Claim 27.7.5)
-/

universe u

namespace Liner

open Cardinal

/-! ### Family relations on bijections -/

/-- Two families of bijections are parallel (`𝒜 ∥ ℬ`) if distinct members have disjoint graphs. -/
def FamParallel {X : Type u} (𝒜 ℬ : Set (X ≃ X)) : Prop :=
  ∀ f ∈ 𝒜, ∀ g ∈ ℬ, f ≠ g → ∀ x : X, f x ≠ g x

/-- Two families of bijections are transversal (`𝒜 ⊥ ℬ`) if distinct members agree at a unique
point. -/
def FamTransversal {X : Type u} (𝒜 ℬ : Set (X ≃ X)) : Prop :=
  ∀ f ∈ 𝒜, ∀ g ∈ ℬ, f ≠ g → ∃! x : X, f x = g x

/-- Two families of bijections are subtransversal (`𝒜 ⊥≤ ℬ`) if distinct members agree at most
once. -/
def FamSubtransversal {X : Type u} (𝒜 ℬ : Set (X ≃ X)) : Prop :=
  ∀ f ∈ 𝒜, ∀ g ∈ ℬ, f ≠ g → ∀ x₁ x₂ : X, f x₁ = g x₁ → f x₂ = g x₂ → x₁ = x₂

/-- A partial injection `φ ⊆ X × X` is subtransversal to `𝒜` if `|φ ∩ graph f| ≤ 1` for all
`f ∈ 𝒜`. -/
def PartSubtransversal {X : Type u} (φ : Set (X × X)) (𝒜 : Set (X ≃ X)) : Prop :=
  ∀ f ∈ 𝒜, ∀ p₁ ∈ φ, ∀ p₂ ∈ φ, p₁.2 = f p₁.1 → p₂.2 = f p₂.1 → p₁ = p₂

lemma FamParallel.subtransversal {X : Type u} {𝒜 ℬ : Set (X ≃ X)} (h : FamParallel 𝒜 ℬ) :
    FamSubtransversal 𝒜 ℬ :=
  fun f hf g hg hne x₁ _ hx₁ => absurd hx₁ (h f hf g hg hne x₁)

lemma FamTransversal.subtransversal {X : Type u} {𝒜 ℬ : Set (X ≃ X)} (h : FamTransversal 𝒜 ℬ) :
    FamSubtransversal 𝒜 ℬ :=
  fun f hf g hg hne _ _ hx₁ hx₂ => (h f hf g hg hne).unique hx₁ hx₂

lemma mk_initSeg_lt {I : Type u} {r : I → I → Prop} [IsWellOrder I r]
    (hord : Ordinal.type r = (#I).ord) (i : I) :
    #{j : I | r j i} < #I := by
  have hlt : Ordinal.typein r i < (#I).ord := by
    rw [← hord]
    exact Ordinal.typein_lt_type r i
  rw [Cardinal.lt_ord] at hlt
  have hcard : #{j : I | r j i} = (Ordinal.typein r i).card := by
    rw [Ordinal.card_typein]
    rfl
  rwa [hcard]

lemma exists_wellOrder_ord (I : Type u) :
    ∃ (r : I → I → Prop) (_ : IsWellOrder I r), Ordinal.type r = (#I).ord := by
  let o : Ordinal.{u} := (#I).ord
  have htype : Ordinal.type o.out.r = o := Quotient.out_eq o
  have heq : #I = #o.out.α := by
    rw [← Ordinal.card_type o.out.r, htype, Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp heq
  let r : I → I → Prop := fun a b => o.out.r (e a) (e b)
  have : Std.Trichotomous r :=
    ⟨fun a b h1 h2 => by
      rcases trichotomous_of o.out.r (e a) (e b) with h | h | h
      · exact absurd h h1
      · exact e.injective h
      · exact absurd h h2⟩
  have : IsTrans I r := ⟨fun a b c h1 h2 => IsTrans.trans (e a) (e b) (e c) h1 h2⟩
  have : Std.Irrefl r := ⟨fun a h => irrefl_of o.out.r (e a) h⟩
  have : IsWellOrder I r := { wf := InvImage.wf e o.out.wo.wf }
  refine ⟨r, inferInstance, ?_⟩
  exact (Ordinal.type_eq.mpr ⟨⟨e, Iff.rfl⟩⟩).trans htype

/-! ### Lemma 27.7.3 -/

/-- Lemma 27.7.3: Let `X` be an infinite set, `𝒜₀ ⊆ 𝒜₁` families of bijections of `X` with
`𝒜₀ ∥ 𝒜₀`, `𝒜₁ ⊥≤ 𝒜₁`, `#𝒜₀ < #X`, and `sup_{p ∉ ⋃ 𝒜₀} #{f ∈ 𝒜₁ | f p.1 = p.2} < #X`.
Any partial injection `φ ⊆ X × X` with `#φ < #X`, disjoint from `⋃ 𝒜₀`, and subtransversal
to `𝒜₁` extends to a bijection `Φ : X ≃ X` disjoint from `⋃ 𝒜₀` and transversal to `𝒜₁ \ 𝒜₀`. -/
theorem exists_bijection_extending {X : Type u} [Infinite X]
    {𝒜₀ 𝒜₁ : Set (X ≃ X)} (hsub : 𝒜₀ ⊆ 𝒜₁)
    (hsubtr : FamSubtransversal 𝒜₁ 𝒜₁)
    (h𝒜₀_lt : #𝒜₀ < #X)
    (hsup : ∃ μ : Cardinal.{u}, μ < #X ∧
      ∀ p : X × X, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) → #{f : 𝒜₁ | f.1 p.1 = p.2} ≤ μ)
    {φ : Set (X × X)} (hφ_inj : IsPartialInj φ) (hφ_lt : #φ < #X)
    (hφ_disj : ∀ p ∈ φ, ∀ f ∈ 𝒜₀, f p.1 ≠ p.2)
    (hφ_subtr : PartSubtransversal φ 𝒜₁) :
    ∃ Φ : X ≃ X,
      (∀ p ∈ φ, Φ p.1 = p.2) ∧
      (∀ f ∈ 𝒜₀, ∀ x : X, Φ x ≠ f x) ∧
      (∀ f ∈ 𝒜₁ \ 𝒜₀, ∃! x : X, Φ x = f x) := by
  classical
  obtain ⟨μ, hμ_lt, hμ⟩ := hsup
  have hinf : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  -- Step 1: Show `#(𝒜₁ \ 𝒜₀) ≤ #X`, so we can index `𝒜₁ \ 𝒜₀` by `X` (via `Option`).
  have hdiff_le : #(𝒜₁ \ 𝒜₀ : Set (X ≃ X)) ≤ #X := by
    -- Every `f ∈ 𝒜₁ \ 𝒜₀` has a point `x_f` where `(x_f, f x_f) ∉ ⋃ 𝒜₀`.
    have hex_pt : ∀ f : ↥(𝒜₁ \ 𝒜₀), ∃ x : X, ∀ g ∈ 𝒜₀, g x ≠ f.1 x := by
      intro ⟨f, hf1, hf0⟩
      by_contra hall
      push Not at hall
      let bad : Set X := ⋃ g : 𝒜₀, {x : X | g.1 x = f x}
      have hcov : Set.univ ⊆ bad := fun x _ => by
        obtain ⟨g, hg, hgx⟩ := hall x
        exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hgx⟩
      have hle : #bad ≤ #𝒜₀ := by
        have h1 : ∀ g : 𝒜₀, #{x : X | g.1 x = f x} ≤ 1 := by
          intro g
          rw [Cardinal.mk_le_one_iff_set_subsingleton]
          intro x₁ hx₁ x₂ hx₂
          exact hsubtr g.1 (hsub g.2) f hf1 (fun h => hf0 (h ▸ g.2)) x₁ x₂ hx₁ hx₂
        simpa [bad] using Cardinal.mk_iUnion_le_sum_mk.trans (Cardinal.sum_le_sum _ _ h1)
      have hXle : #X ≤ #𝒜₀ := by
        calc #X = #(Set.univ : Set X) := (Cardinal.mk_univ).symm
          _ ≤ #bad := Cardinal.mk_le_mk_of_subset hcov
          _ ≤ #𝒜₀ := hle
      exact not_lt_of_ge hXle h𝒜₀_lt
    let pt : ↥(𝒜₁ \ 𝒜₀) → X × X :=
      fun f => (Classical.choose (hex_pt f), f.1 (Classical.choose (hex_pt f)))
    have hpt_spec : ∀ f : ↥(𝒜₁ \ 𝒜₀), ∀ g ∈ 𝒜₀, g (pt f).1 ≠ (pt f).2 :=
      fun f => Classical.choose_spec (hex_pt f)
    have hle_sum : #(𝒜₁ \ 𝒜₀ : Set (X ≃ X)) ≤ Cardinal.sum
      (fun p : X × X => #{f : ↥(𝒜₁ \ 𝒜₀) | pt f = p}) := by
      have hcov : (Set.univ : Set ↥(𝒜₁ \ 𝒜₀)) ⊆ ⋃ p : X × X, {f | pt f = p} :=
        fun f _ => Set.mem_iUnion.mpr ⟨pt f, rfl⟩
      calc #(𝒜₁ \ 𝒜₀ : Set (X ≃ X))
          = #(Set.univ : Set ↥(𝒜₁ \ 𝒜₀)) := (Cardinal.mk_univ).symm
        _ ≤ #(⋃ p : X × X, {f : ↥(𝒜₁ \ 𝒜₀) | pt f = p}) := Cardinal.mk_le_mk_of_subset hcov
        _ ≤ _ := Cardinal.mk_iUnion_le_sum_mk
    have hfiber : ∀ p : X × X, #{f : ↥(𝒜₁ \ 𝒜₀) | pt f = p} ≤ μ := by
      intro p
      by_cases hp : ∀ g ∈ 𝒜₀, g p.1 ≠ p.2
      · let emb : {f : ↥(𝒜₁ \ 𝒜₀) | pt f = p} → {f : 𝒜₁ | f.1 p.1 = p.2} :=
          fun ⟨⟨f, hf1, hf0⟩, hfp⟩ =>
            ⟨⟨f, hf1⟩, by
              have h1 : (pt ⟨f, hf1, hf0⟩).1 = p.1 := congrArg Prod.fst hfp
              have h2 : (pt ⟨f, hf1, hf0⟩).2 = p.2 := congrArg Prod.snd hfp
              rw [← h1, ← h2]; rfl⟩
        have hemb_inj : Function.Injective emb := by
          rintro ⟨⟨f₁, _, _⟩, _⟩ ⟨⟨f₂, _, _⟩, _⟩ h
          exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
        exact (Cardinal.mk_le_of_injective hemb_inj).trans (hμ p hp)
      · have hempty : {f : ↥(𝒜₁ \ 𝒜₀) | pt f = p} = ∅ := by
          ext f
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hfp
          exact hp (hfp ▸ hpt_spec f)
        simp [hempty]
    calc #(𝒜₁ \ 𝒜₀ : Set (X ≃ X))
        ≤ Cardinal.sum (fun p : X × X => #{f : ↥(𝒜₁ \ 𝒜₀) | pt f = p}) := hle_sum
      _ ≤ Cardinal.sum (fun _ : X × X => μ) := Cardinal.sum_le_sum _ _ hfiber
      _ = #(X × X) * μ := by simp
      _ = (#X * #X) * μ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ = #X * μ := by rw [Cardinal.mul_eq_self hinf]
      _ ≤ #X * #X := mul_le_mul_of_nonneg_left hμ_lt.le zero_le
      _ = #X := Cardinal.mul_eq_self hinf
  -- Surjection `enumA : X → Option ↥(𝒜₁ \ 𝒜₀)` hitting every element of `𝒜₁ \ 𝒜₀`.
  have hex_enumA : ∃ enumA : X → Option ↥(𝒜₁ \ 𝒜₀),
      ∀ f : ↥(𝒜₁ \ 𝒜₀), ∃ z : X, enumA z = some f := by
    obtain ⟨emb⟩ : Nonempty (↥(𝒜₁ \ 𝒜₀) ↪ X) := hdiff_le
    refine ⟨fun z => if h : ∃ f, emb f = z then some (Classical.choose h) else none, fun f => ?_⟩
    refine ⟨emb f, ?_⟩
    have hex : ∃ f', emb f' = emb f := ⟨f, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    exact congrArg some (emb.injective (Classical.choose_spec hex))
  obtain ⟨enumA, henumA⟩ := hex_enumA
  -- Step 2: Well-order the index set `I := X ⊕ X ⊕ X` with order type `(#I).ord`.
  let I := X ⊕ X ⊕ X
  have hI_mk : #I = #X := by
    simp only [I, Cardinal.mk_sum, Cardinal.lift_id]
    rw [Cardinal.add_eq_self hinf, Cardinal.add_eq_self hinf]
  obtain ⟨r, hr_wo, hr_ord⟩ := exists_wellOrder_ord I
  -- Helper: given a small valid partial injection `ψ` and a task `i : I`, extend `ψ` by ≤ 1 point.
  let Good (ψ : Set (X × X)) : Prop :=
    IsPartialInj ψ ∧ #ψ < #X ∧
    (∀ p ∈ ψ, ∀ f ∈ 𝒜₀, f p.1 ≠ p.2) ∧
    PartSubtransversal ψ 𝒜₁
  have hstep : ∀ (i : I) (ψ : Set (X × X)), Good ψ →
      ∃ ψ' : Set (X × X), ψ ⊆ ψ' ∧ #(ψ' \ ψ : Set (X × X)) ≤ 1 ∧ Good ψ' ∧
        (match i with
         | Sum.inl x => ∃ y : X, (x, y) ∈ ψ'
         | Sum.inr (Sum.inl y) => ∃ x : X, (x, y) ∈ ψ'
         | Sum.inr (Sum.inr z) =>
             match enumA z with
             | none => True
             | some f => ∃ x : X, (x, f.1 x) ∈ ψ') := by
    intro i ψ ⟨hψ_inj, hψ_lt, hψ_disj, hψ_subtr⟩
    -- The set `ℬ` of functions in `𝒜₁` that are in `𝒜₀` or already meet `ψ`.
    let ℬ : Set (X ≃ X) := 𝒜₀ ∪ {f ∈ 𝒜₁ | ∃ p ∈ ψ, f p.1 = p.2}
    have hℬ_lt : #ℬ < #X := by
      have hmeet_le : #{f ∈ 𝒜₁ | ∃ p ∈ ψ, f p.1 = p.2} ≤ #ψ * μ := by
        have hsub' : {f ∈ 𝒜₁ | ∃ p ∈ ψ, f p.1 = p.2} ⊆
            ⋃ p : ψ, {f ∈ 𝒜₁ | f p.1.1 = p.1.2} := by
          rintro f ⟨hf1, p, hp, hfp⟩
          exact Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hf1, hfp⟩
        calc #{f ∈ 𝒜₁ | ∃ p ∈ ψ, f p.1 = p.2}
            ≤ #(⋃ p : ψ, {f ∈ 𝒜₁ | f p.1.1 = p.1.2}) := Cardinal.mk_le_mk_of_subset hsub'
          _ ≤ Cardinal.sum (fun p : ψ => #{f ∈ 𝒜₁ | f p.1.1 = p.1.2}) :=
            Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : ψ => μ) := by
              refine Cardinal.sum_le_sum _ _ fun p => ?_
              have hle' := hμ p.1 (hψ_disj p.1 p.2)
              have heq : #{f ∈ 𝒜₁ | f p.1.1 = p.1.2} = #{f : 𝒜₁ | f.1 p.1.1 = p.1.2} :=
                Cardinal.mk_congr
                  { toFun := fun ⟨f, hf1, hfp⟩ => ⟨⟨f, hf1⟩, hfp⟩
                    invFun := fun ⟨⟨f, hf1⟩, hfp⟩ => ⟨f, hf1, hfp⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              rwa [heq]
          _ = #ψ * μ := by simp
      have hmeet_lt : #{f ∈ 𝒜₁ | ∃ p ∈ ψ, f p.1 = p.2} < #X :=
        lt_of_le_of_lt hmeet_le (Cardinal.mul_lt_of_lt hinf hψ_lt hμ_lt)
      exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h𝒜₀_lt hmeet_lt)
    have hinsert_good : ∀ (x y : X),
        (∀ y', (x, y') ∉ ψ) → (∀ x', (x', y) ∉ ψ) → (∀ f ∈ ℬ, f x ≠ y) →
        Good (insert (x, y) ψ) := by
      intro x y hx hy hℬ
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro a b₁ b₂ h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · exact absurd ((Prod.mk.inj h1).1 ▸ h2) (hx b₂)
        · exact absurd ((Prod.mk.inj h2).1 ▸ h1) (hx b₁)
        · exact hψ_inj.1 a b₁ b₂ h1 h2
      · intro a₁ a₂ b h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
        · exact absurd ((Prod.mk.inj h1).2 ▸ h2) (hy a₂)
        · exact absurd ((Prod.mk.inj h2).2 ▸ h1) (hy a₁)
        · exact hψ_inj.2 a₁ a₂ b h1 h2
      · exact lt_of_le_of_lt (Cardinal.mk_insert_le)
          (Cardinal.add_lt_of_lt hinf hψ_lt (lt_of_lt_of_le (by norm_num) hinf))
      · intro p hp f hf0
        rcases hp with rfl | hp
        · exact hℬ f (Or.inl hf0)
        · exact hψ_disj p hp f hf0
      · intro f hf1 p₁ hp₁ p₂ hp₂ h1 h2
        rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
        · rfl
        · exact absurd h1.symm (hℬ f (Or.inr ⟨hf1, p₂, hp₂, h2.symm⟩))
        · exact absurd h2.symm (hℬ f (Or.inr ⟨hf1, p₁, hp₁, h1.symm⟩))
        · exact hψ_subtr f hf1 p₁ hp₁ p₂ hp₂ h1 h2
    have hdiff_insert : ∀ p : X × X, #(insert p ψ \ ψ : Set (X × X)) ≤ 1 := fun p => by
      have hsub' : (insert p ψ \ ψ : Set (X × X)) ⊆ {p} := by
        rintro q ⟨rfl | hq, hnq⟩
        · rfl
        · exact absurd hq hnq
      exact (Cardinal.mk_le_mk_of_subset hsub').trans (by simp)
    rcases i with x | y | z
    · -- Case 1: cover `x` in domain.
      by_cases hx : ∃ y : X, (x, y) ∈ ψ
      · exact ⟨ψ, Set.Subset.rfl, by simp, ⟨hψ_inj, hψ_lt, hψ_disj, hψ_subtr⟩, hx⟩
      · push Not at hx
        let forb : Set X := (Prod.snd '' ψ) ∪ (fun f : ℬ => f.1 x) '' Set.univ
        have hforb_lt : #forb < #X := by
          have h1 : #(Prod.snd '' ψ) < #X := lt_of_le_of_lt Cardinal.mk_image_le hψ_lt
          have h2 : #((fun f : ℬ => f.1 x) '' Set.univ) < #X :=
            lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
          exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h1 h2)
        have hne : (Set.univ \ forb).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          have hXle : #X ≤ #forb := by
            rw [← Cardinal.mk_univ]
            exact Cardinal.mk_le_mk_of_subset hempty
          exact not_lt_of_ge hXle hforb_lt
        obtain ⟨y, _, hy_not⟩ := hne
        have hy : ∀ x', (x', y) ∉ ψ := fun x' h => hy_not (Or.inl ⟨(x', y), h, rfl⟩)
        have hℬy : ∀ f ∈ ℬ, f x ≠ y := fun f hf hfx =>
          hy_not (Or.inr ⟨⟨f, hf⟩, Set.mem_univ _, hfx⟩)
        exact ⟨insert (x, y) ψ, Set.subset_insert _ _, hdiff_insert (x, y),
          hinsert_good x y hx hy hℬy, ⟨y, Set.mem_insert _ _⟩⟩
    · -- Case 2: cover `y` in range.
      by_cases hy : ∃ x : X, (x, y) ∈ ψ
      · exact ⟨ψ, Set.Subset.rfl, by simp, ⟨hψ_inj, hψ_lt, hψ_disj, hψ_subtr⟩, hy⟩
      · push Not at hy
        let forb : Set X := (Prod.fst '' ψ) ∪ (fun f : ℬ => f.1.symm y) '' Set.univ
        have hforb_lt : #forb < #X := by
          have h1 : #(Prod.fst '' ψ) < #X := lt_of_le_of_lt Cardinal.mk_image_le hψ_lt
          have h2 : #((fun f : ℬ => f.1.symm y) '' Set.univ) < #X :=
            lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
          exact lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h1 h2)
        have hne : (Set.univ \ forb).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
          have hXle : #X ≤ #forb := by
            rw [← Cardinal.mk_univ]
            exact Cardinal.mk_le_mk_of_subset hempty
          exact not_lt_of_ge hXle hforb_lt
        obtain ⟨x, _, hx_not⟩ := hne
        have hx : ∀ y', (x, y') ∉ ψ := fun y' h => hx_not (Or.inl ⟨(x, y'), h, rfl⟩)
        have hℬx : ∀ f ∈ ℬ, f x ≠ y := fun f hf hfx =>
          hx_not (Or.inr ⟨⟨f, hf⟩, Set.mem_univ _, by dsimp only; rw [← hfx, f.symm_apply_apply]⟩)
        exact ⟨insert (x, y) ψ, Set.subset_insert _ _, hdiff_insert (x, y),
          hinsert_good x y hx hy hℬx, ⟨x, Set.mem_insert _ _⟩⟩
    · -- Case 3: meet `f = enumA z` if `enumA z = some f`.
      cases hz : enumA z with
      | none =>
        exact ⟨ψ, Set.Subset.rfl, by simp, ⟨hψ_inj, hψ_lt, hψ_disj, hψ_subtr⟩,
          by dsimp only; rw [hz]; trivial⟩
      | some f =>
        by_cases hmeet : ∃ x : X, (x, f.1 x) ∈ ψ
        · exact ⟨ψ, Set.Subset.rfl, by simp, ⟨hψ_inj, hψ_lt, hψ_disj, hψ_subtr⟩,
            by dsimp only; rw [hz]; exact hmeet⟩
        · have hf_not_ℬ : f.1 ∉ ℬ := by
            rintro (hf0 | ⟨_, p, hp, hfp⟩)
            · exact f.2.2 hf0
            · exact hmeet ⟨p.1, hfp ▸ hp⟩
          let forb : Set X :=
            (Prod.fst '' ψ) ∪ (f.1.symm '' (Prod.snd '' ψ)) ∪
              ⋃ g : ℬ, {x : X | g.1 x = f.1 x}
          have hforb_lt : #forb < #X := by
            have h1 : #(Prod.fst '' ψ) < #X := lt_of_le_of_lt Cardinal.mk_image_le hψ_lt
            have h2 : #(f.1.symm '' (Prod.snd '' ψ)) < #X :=
              lt_of_le_of_lt Cardinal.mk_image_le (lt_of_le_of_lt Cardinal.mk_image_le hψ_lt)
            have h3 : #(⋃ g : ℬ, {x : X | g.1 x = f.1 x}) < #X := by
              have hle : #(⋃ g : ℬ, {x : X | g.1 x = f.1 x}) ≤ #ℬ := by
                have hle1 : ∀ g : ℬ, #{x : X | g.1 x = f.1 x} ≤ 1 := by
                  intro g
                  rw [Cardinal.mk_le_one_iff_set_subsingleton]
                  intro x₁ hx₁ x₂ hx₂
                  have hg1 : g.1 ∈ 𝒜₁ := by
                    rcases g.2 with h0 | h1'
                    · exact hsub h0
                    · exact h1'.1
                  exact hsubtr g.1 hg1 f.1 f.2.1 (fun h => hf_not_ℬ (h ▸ g.2)) x₁ x₂ hx₁ hx₂
                simpa using Cardinal.mk_iUnion_le_sum_mk.trans (Cardinal.sum_le_sum _ _ hle1)
              exact lt_of_le_of_lt hle hℬ_lt
            exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
              (Cardinal.add_lt_of_lt hinf
                (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h1 h2)) h3)
          have hne : (Set.univ \ forb).Nonempty := by
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
            have hXle : #X ≤ #forb := by
              rw [← Cardinal.mk_univ]
              exact Cardinal.mk_le_mk_of_subset hempty
            exact not_lt_of_ge hXle hforb_lt
          obtain ⟨x, _, hx_not⟩ := hne
          have hx : ∀ y', (x, y') ∉ ψ := fun y' h =>
            hx_not (Or.inl (Or.inl ⟨(x, y'), h, rfl⟩))
          have hy : ∀ x', (x', f.1 x) ∉ ψ := fun x' h =>
            hx_not (Or.inl (Or.inr ⟨f.1 x, ⟨(x', f.1 x), h, rfl⟩, f.1.symm_apply_apply x⟩))
          have hℬx : ∀ g ∈ ℬ, g x ≠ f.1 x := fun g hg hgx =>
            hx_not (Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hg⟩, hgx⟩))
          exact ⟨insert (x, f.1 x) ψ, Set.subset_insert _ _, hdiff_insert (x, f.1 x),
            hinsert_good x (f.1 x) hx hy hℬx,
            by dsimp only; rw [hz]; exact ⟨x, Set.mem_insert _ _⟩⟩
  -- Step 3: Transfinite recursion along `(I, r)`.
  let StepData (i : I) :=
    { ψ : Set (X × X) //
      φ ⊆ ψ ∧ Good ψ ∧
      (match i with
       | Sum.inl x => ∃ y : X, (x, y) ∈ ψ
       | Sum.inr (Sum.inl y) => ∃ x : X, (x, y) ∈ ψ
       | Sum.inr (Sum.inr z) =>
           match enumA z with
           | none => True
           | some f => ∃ x : X, (x, f.1 x) ∈ ψ) }
  -- To keep monotonicity simple, we define the sequence `seq : I → Set (X × X)` via
  -- `WellFounded.fix` storing `ψ_i` along with its proof of monotonicity and `#(ψ_i \ ψ_{<i}) ≤ 1`.
  let recF : ∀ i : I, (∀ j : I, r j i → Set (X × X)) → Set (X × X) := fun i prev =>
    let ψ_lt : Set (X × X) := φ ∪ ⋃ j : {j : I | r j i}, prev j.1 j.2
    if h : Good ψ_lt then
      Classical.choose (hstep i ψ_lt h)
    else
      ψ_lt
  let seq : I → Set (X × X) := WellFounded.fix (IsWellOrder.wf (r := r)) recF
  have hseq_eq : ∀ i : I, seq i = recF i (fun j _ => seq j) :=
    fun i => WellFounded.fix_eq (IsWellOrder.wf (r := r)) recF i
  let seqLt (i : I) : Set (X × X) := φ ∪ ⋃ j : {j : I | r j i}, seq j.1
  -- Prove by well-founded induction that every `seqLt i` is `Good` and `seq` is monotone.
  have hind : ∀ i : I,
      Good (seqLt i) ∧
      seqLt i ⊆ seq i ∧
      #(seq i \ seqLt i : Set (X × X)) ≤ 1 ∧
      Good (seq i) ∧
      (match i with
       | Sum.inl x => ∃ y : X, (x, y) ∈ seq i
       | Sum.inr (Sum.inl y) => ∃ x : X, (x, y) ∈ seq i
       | Sum.inr (Sum.inr z) =>
           match enumA z with
           | none => True
           | some f => ∃ x : X, (x, f.1 x) ∈ seq i) := by
    intro i
    induction i using (IsWellOrder.wf (r := r)).induction with
    | h i ih =>
    have hmono_lt : ∀ {j k : I}, r j k → r k i → seq j ⊆ seq k := fun {j k} hjk hki =>
      Set.Subset.trans
        (fun p hp => Or.inr (Set.mem_iUnion.mpr ⟨(⟨j, hjk⟩ : {j : I | r j k}), hp⟩))
        (ih k hki).2.1
    have hgood_lt : Good (seqLt i) := by
      -- Every element of `seqLt i` lies in `φ` or some `seq j` with `r j i`.
      have hpair_in : ∀ p₁ ∈ seqLt i, ∀ p₂ ∈ seqLt i,
          (p₁ ∈ φ ∧ p₂ ∈ φ) ∨ ∃ j : I, r j i ∧ p₁ ∈ seq j ∧ p₂ ∈ seq j := by
        intro p₁ hp₁ p₂ hp₂
        rcases hp₁ with hp₁ | hp₁ <;> rcases hp₂ with hp₂ | hp₂
        · exact Or.inl ⟨hp₁, hp₂⟩
        · obtain ⟨⟨j, hji⟩, hp₂j⟩ := Set.mem_iUnion.mp hp₂
          exact Or.inr ⟨j, hji, (ih j hji).2.1 (Or.inl hp₁), hp₂j⟩
        · obtain ⟨⟨j, hji⟩, hp₁j⟩ := Set.mem_iUnion.mp hp₁
          exact Or.inr ⟨j, hji, hp₁j, (ih j hji).2.1 (Or.inl hp₂)⟩
        · obtain ⟨⟨j₁, hj₁⟩, hp₁j⟩ := Set.mem_iUnion.mp hp₁
          obtain ⟨⟨j₂, hj₂⟩, hp₂j⟩ := Set.mem_iUnion.mp hp₂
          rcases trichotomous_of r j₁ j₂ with hlt | rfl | hgt
          · exact Or.inr ⟨j₂, hj₂, hmono_lt hlt hj₂ hp₁j, hp₂j⟩
          · exact Or.inr ⟨j₁, hj₁, hp₁j, hp₂j⟩
          · exact Or.inr ⟨j₁, hj₁, hp₁j, hmono_lt hgt hj₁ hp₂j⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro x y₁ y₂ h1 h2
        rcases hpair_in (x, y₁) h1 (x, y₂) h2 with ⟨h1', h2'⟩ | ⟨j, hji, h1', h2'⟩
        · exact hφ_inj.1 x y₁ y₂ h1' h2'
        · exact (ih j hji).2.2.2.1.1.1 x y₁ y₂ h1' h2'
      · intro x₁ x₂ y h1 h2
        rcases hpair_in (x₁, y) h1 (x₂, y) h2 with ⟨h1', h2'⟩ | ⟨j, hji, h1', h2'⟩
        · exact hφ_inj.2 x₁ x₂ y h1' h2'
        · exact (ih j hji).2.2.2.1.1.2 x₁ x₂ y h1' h2'
      · -- Cardinality bound: `seqLt i ⊆ φ ∪ ⋃_{j < i} (seq j \ seqLt j)`.
        have hcov : seqLt i ⊆ φ ∪ ⋃ j : {j : I | r j i}, (seq j.1 \ seqLt j.1) := by
          intro p hp
          by_cases hpφ : p ∈ φ
          · exact Or.inl hpφ
          · right
            have hex : ∃ j : I, r j i ∧ p ∈ seq j := by
              rcases hp with h | h
              · exact absurd h hpφ
              · obtain ⟨⟨j, hji⟩, hpj⟩ := Set.mem_iUnion.mp h
                exact ⟨j, hji, hpj⟩
            let j₀ := (IsWellOrder.wf (r := r)).min {j : I | r j i ∧ p ∈ seq j} hex
            have hj₀ : r j₀ i ∧ p ∈ seq j₀ :=
              (IsWellOrder.wf (r := r)).min_mem {j : I | r j i ∧ p ∈ seq j} hex
            refine Set.mem_iUnion.mpr ⟨⟨j₀, hj₀.1⟩, hj₀.2, ?_⟩
            rintro (hp' | hp')
            · exact hpφ hp'
            · obtain ⟨⟨k, hkj₀⟩, hpk⟩ := Set.mem_iUnion.mp hp'
              exact (IsWellOrder.wf (r := r)).not_lt_min {j : I | r j i ∧ p ∈ seq j}
                ⟨IsTrans.trans k j₀ i hkj₀ hj₀.1, hpk⟩ hkj₀
        have hinit_lt : #{j : I | r j i} < #X := by
          rw [← hI_mk]
          exact mk_initSeg_lt hr_ord i
        have hu_le : #(⋃ j : {j : I | r j i}, (seq j.1 \ seqLt j.1)) ≤ #{j : I | r j i} := by
          simpa using Cardinal.mk_iUnion_le_sum_mk.trans
            (Cardinal.sum_le_sum _ _ fun (j : {j : I | r j i}) => (ih j.1 j.2).2.2.1)
        have hu_lt : #(⋃ j : {j : I | r j i}, (seq j.1 \ seqLt j.1)) < #X :=
          lt_of_le_of_lt (hu_le.trans (by simp)) hinit_lt
        exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hcov)
          (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf hφ_lt hu_lt))
      · intro p hp f hf0
        rcases hp with hp | hp
        · exact hφ_disj p hp f hf0
        · obtain ⟨⟨j, hji⟩, hpj⟩ := Set.mem_iUnion.mp hp
          exact (ih j hji).2.2.2.1.2.2.1 p hpj f hf0
      · intro f hf1 p₁ hp₁ p₂ hp₂ h1 h2
        rcases hpair_in p₁ hp₁ p₂ hp₂ with ⟨h1', h2'⟩ | ⟨j, hji, h1', h2'⟩
        · exact hφ_subtr f hf1 p₁ h1' p₂ h2' h1 h2
        · exact (ih j hji).2.2.2.1.2.2.2 f hf1 p₁ h1' p₂ h2' h1 h2
    have hseq_i : seq i = Classical.choose (hstep i (seqLt i) hgood_lt) := by
      rw [hseq_eq i]
      exact dite_eq_left hgood_lt
    have hspec := Classical.choose_spec (hstep i (seqLt i) hgood_lt)
    rw [← hseq_i] at hspec
    exact ⟨hgood_lt, hspec⟩
  -- Step 4: Take `Φ_graph := ⋃ i : I, seq i` and build `Φ : X ≃ X`.
  let G : Set (X × X) := ⋃ i : I, seq i
  have hmono : ∀ {j k : I}, r j k → seq j ⊆ seq k := fun hjk =>
    Set.Subset.trans
      (fun p hp => Or.inr (Set.mem_iUnion.mpr ⟨⟨_, hjk⟩, hp⟩))
      (hind _).2.1
  have hpair_G : ∀ p₁ ∈ G, ∀ p₂ ∈ G, ∃ i : I, p₁ ∈ seq i ∧ p₂ ∈ seq i := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨i₁, hp₁⟩ := Set.mem_iUnion.mp hp₁
    obtain ⟨i₂, hp₂⟩ := Set.mem_iUnion.mp hp₂
    rcases trichotomous_of r i₁ i₂ with hlt | rfl | hgt
    · exact ⟨i₂, hmono hlt hp₁, hp₂⟩
    · exact ⟨i₁, hp₁, hp₂⟩
    · exact ⟨i₁, hp₁, hmono hgt hp₂⟩
  have hG_fun : ∀ x : X, ∃! y : X, (x, y) ∈ G := by
    intro x
    obtain ⟨y, hy⟩ := (hind (Sum.inl x)).2.2.2.2
    refine ⟨y, Set.mem_iUnion.mpr ⟨Sum.inl x, hy⟩, ?_⟩
    intro y' hy'
    obtain ⟨i, h1, h2⟩ := hpair_G (x, y') hy' (x, y) (Set.mem_iUnion.mpr ⟨Sum.inl x, hy⟩)
    exact (hind i).2.2.2.1.1.1 x y' y h1 h2
  have hG_inv : ∀ y : X, ∃! x : X, (x, y) ∈ G := by
    intro y
    obtain ⟨x, hx⟩ := (hind (Sum.inr (Sum.inl y))).2.2.2.2
    refine ⟨x, Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl y), hx⟩, ?_⟩
    intro x' hx'
    obtain ⟨i, h1, h2⟩ := hpair_G (x', y) hx' (x, y)
      (Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl y), hx⟩)
    exact (hind i).2.2.2.1.1.2 x' x y h1 h2
  let Φ : X ≃ X :=
    { toFun := fun x => Classical.choose (hG_fun x).exists
      invFun := fun y => Classical.choose (hG_inv y).exists
      left_inv := fun x => (hG_inv _).unique (Classical.choose_spec (hG_inv _).exists)
        (Classical.choose_spec (hG_fun x).exists)
      right_inv := fun y => (hG_fun _).unique (Classical.choose_spec (hG_fun _).exists)
        (Classical.choose_spec (hG_inv y).exists) }
  have hΦ_iff : ∀ x y : X, Φ x = y ↔ (x, y) ∈ G := fun x y =>
    ⟨fun h => h ▸ Classical.choose_spec (hG_fun x).exists,
     fun h => (hG_fun x).unique (Classical.choose_spec (hG_fun x).exists) h⟩
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro p hp
    rw [hΦ_iff]
    obtain ⟨i⟩ : Nonempty I := ⟨Sum.inl p.1⟩
    exact Set.mem_iUnion.mpr ⟨i, (hind i).2.1 (Or.inl hp)⟩
  · intro f hf0 x hfx
    have hxG : (x, f x) ∈ G := (hΦ_iff x (f x)).mp hfx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxG
    exact (hind i).2.2.2.1.2.2.1 (x, f x) hxi f hf0 rfl
  · intro f hf
    obtain ⟨z, hz⟩ := henumA ⟨f, hf⟩
    have hstep_z := (hind (Sum.inr (Sum.inr z))).2.2.2.2
    dsimp only at hstep_z
    rw [hz] at hstep_z
    obtain ⟨x, hx⟩ := hstep_z
    refine ⟨x, (hΦ_iff x (f x)).mpr (Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr z), hx⟩), ?_⟩
    intro x' hx'
    have hx'G : (x', f x') ∈ G := (hΦ_iff x' (f x')).mp hx'
    have hxG : (x, f x) ∈ G := Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr z), hx⟩
    obtain ⟨i, h1, h2⟩ := hpair_G (x', f x') hx'G (x, f x) hxG
    exact congrArg Prod.fst ((hind i).2.2.2.1.2.2.2 f hf.1 (x', f x') h1 (x, f x) h2 rfl rfl)

/-! ### Lemma 27.7.4 (with Claim 27.7.5) -/

/-- Lemma 27.7.4 (strengthened): Let `(X, puls)` be an infinite loop with neutral element `zero`,
`zero ≠ one`, `a ≠ zero`, and `𝒜₀, 𝒜₁` families of bijections of `X` such that `𝒜₀` is parallel
with `#𝒜₀ < #X`, `𝒜₁` is subtransversal, `𝒜₀` is transversal to `𝒜₁ \ 𝒜₀`, every uncovered pair
is hit by at most `μ < #X` bijections in `𝒜₁`, every `f ∈ 𝒜₀` satisfies `f one = puls a (f zero)`,
and every `f ∈ 𝒜₁ \ 𝒜₀` satisfies `f one = puls b (f zero)` for some `b ≠ a`. Then `𝒜₀` extends
to a parallel partition `ℱ` of `X × X` transversal to `𝒜₁ \ 𝒜₀` with `f one = puls a (f zero)`
for all `f ∈ ℱ`. -/
theorem exists_partition_bijections {X : Type u} [Infinite X]
    (puls : X → X → X) (zero one a : X) (hloop : IsLoop puls zero)
    (h01 : zero ≠ one) (ha0 : a ≠ zero)
    {𝒜₀ 𝒜₁ : Set (X ≃ X)}
    (h𝒜₀_par : FamParallel 𝒜₀ 𝒜₀)
    (h𝒜₁_subtr : FamSubtransversal 𝒜₁ 𝒜₁)
    (h𝒜₀_tr : FamTransversal 𝒜₀ (𝒜₁ \ 𝒜₀))
    (h𝒜₀_lt : #𝒜₀ < #X)
    (hsup : ∃ μ : Cardinal.{u}, μ < #X ∧
      ∀ p : X × X, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) → #{f : 𝒜₁ | f.1 p.1 = p.2} ≤ μ)
    (h𝒜₀_eq : ∀ f ∈ 𝒜₀, f one = puls a (f zero))
    (h𝒜₁_ne : ∀ f ∈ 𝒜₁ \ 𝒜₀, ∃ b : X, b ≠ a ∧ f one = puls b (f zero)) :
    ∃ ℱ : Set (X ≃ X),
      𝒜₀ ⊆ ℱ ∧
      FamParallel ℱ ℱ ∧
      FamTransversal ℱ (𝒜₁ \ 𝒜₀) ∧
      (∀ p : X × X, ∃ f ∈ ℱ, f p.1 = p.2) ∧
      (∀ f ∈ ℱ, f one = puls a (f zero)) := by
  classical
  obtain ⟨μ, hμ_lt, hμ⟩ := hsup
  have hinf : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  let P := X × X
  have hP_mk : #P = #X := by
    simp only [P, Cardinal.mk_prod, Cardinal.lift_id]
    exact Cardinal.mul_eq_self hinf
  obtain ⟨r, hr_wo, hr_ord⟩ := exists_wellOrder_ord P
  let GoodFam (ℱ : Set (X ≃ X)) : Prop :=
    𝒜₀ ⊆ ℱ ∧ #ℱ < #X ∧ FamParallel ℱ ℱ ∧ FamTransversal ℱ (𝒜₁ \ 𝒜₀) ∧
    (∀ f ∈ ℱ, f one = puls a (f zero))
  -- Claim 27.7.5 + Lemma 27.7.3: one extension step for a point `p : X × X`.
  have hstep : ∀ (p : P) (ℱ : Set (X ≃ X)), GoodFam ℱ →
      ∃ ℱ' : Set (X ≃ X), ℱ ⊆ ℱ' ∧ #(ℱ' \ ℱ : Set (X ≃ X)) ≤ 1 ∧ GoodFam ℱ' ∧
        (∃ f ∈ ℱ', f p.1 = p.2) := by
    intro p ℱ ⟨h𝒜₀ℱ, hℱ_lt, hℱ_par, hℱ_tr, hℱ_eq⟩
    by_cases hp : ∃ f ∈ ℱ, f p.1 = p.2
    · exact ⟨ℱ, Set.Subset.rfl, by simp, ⟨h𝒜₀ℱ, hℱ_lt, hℱ_par, hℱ_tr, hℱ_eq⟩, hp⟩
    · push Not at hp
      -- Construct `φ` satisfying Claim 27.7.5 (i)–(v).
      have hclaim : ∃ φ : Set (X × X),
          IsPartialInj φ ∧ #φ < #X ∧ p ∈ φ ∧
          (∃ y₀ : X, (zero, y₀) ∈ φ ∧ (one, puls a y₀) ∈ φ) ∧
          (∀ q ∈ φ, ∀ f ∈ ℱ, f q.1 ≠ q.2) ∧
          PartSubtransversal φ (ℱ ∪ 𝒜₁) := by
        -- Helper: if `φ ⊆ {p, (0, y₀), (1, a ∇ y₀)}` is disjoint from `⋃ ℱ` and
        -- `p ∉ {(0, _), (1, _)}` with `y₀, a ∇ y₀`
        -- avoiding `f 0, f 1` for `f ∈ 𝒜₁` through `p`, then `PartSubtransversal`.
        by_cases hp0 : p.1 = zero
        · let φ : Set (X × X) := {(zero, p.2), (one, puls a p.2)}
          have hdisj : ∀ q ∈ φ, ∀ f ∈ ℱ, f q.1 ≠ q.2 := by
            intro q hq f hf
            rcases hq with rfl | rfl
            · exact hp0 ▸ hp f hf
            · intro h1
              have h0 : f zero = p.2 := (hloop.2.2 a (puls a p.2)).unique
                ((hℱ_eq f hf).symm.trans h1) rfl
              exact hp f hf (hp0.symm ▸ h0)
          have hinj : IsPartialInj φ := by
            have hne_y : p.2 ≠ puls a p.2 := fun h =>
              ha0 ((hloop.2.1 p.2 p.2).unique h.symm (hloop.1 p.2).1)
            refine ⟨?_, ?_⟩
            · intro x y₁ y₂ h1 h2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
              · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) h01
              · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) h01
              · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
            · intro x₁ x₂ y h1 h2
              rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
              · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hne_y
              · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hne_y
              · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          refine ⟨φ, hinj, lt_of_le_of_lt (mk_pair_le_two _ _)
            (lt_of_lt_of_le (by norm_num) hinf),
            Or.inl (Prod.ext hp0 rfl), ⟨p.2, Or.inl rfl, Or.inr rfl⟩, hdisj, ?_⟩
          intro f hf q₁ hq₁ q₂ hq₂ h1 h2
          rcases hf with hfℱ | hf𝒜₁
          · exact absurd h1.symm (hdisj q₁ hq₁ f hfℱ)
          · by_cases hf0 : f ∈ 𝒜₀
            · exact absurd h1.symm (hdisj q₁ hq₁ f (h𝒜₀ℱ hf0))
            · rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
              · rfl
              · obtain ⟨b, hba, hfb⟩ := h𝒜₁_ne f ⟨hf𝒜₁, hf0⟩
                have hba' : b = a := (hloop.2.1 p.2 (f one)).unique
                  (h1 ▸ hfb.symm) h2
                exact absurd hba' hba
              · obtain ⟨b, hba, hfb⟩ := h𝒜₁_ne f ⟨hf𝒜₁, hf0⟩
                have hba' : b = a := (hloop.2.1 p.2 (f one)).unique
                  (h2 ▸ hfb.symm) h1
                exact absurd hba' hba
              · rfl
        · by_cases hp1 : p.1 = one
          · obtain ⟨x, hx, _⟩ := hloop.2.2 a p.2
            let φ : Set (X × X) := {(zero, x), (one, p.2)}
            have hdisj : ∀ q ∈ φ, ∀ f ∈ ℱ, f q.1 ≠ q.2 := by
              intro q hq f hf
              rcases hq with rfl | rfl
              · intro h0
                have h1 : f one = p.2 := (hℱ_eq f hf).trans (h0 ▸ hx)
                exact hp f hf (hp1.symm ▸ h1)
              · exact hp1 ▸ hp f hf
            have hne_y : x ≠ p.2 := fun h =>
              ha0 ((hloop.2.1 x x).unique (hx.trans h.symm) (hloop.1 x).1)
            have hinj : IsPartialInj φ := by
              refine ⟨?_, ?_⟩
              · intro u y₁ y₂ h1 h2
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
                · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) h01
                · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) h01
                · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
              · intro x₁ x₂ y h1 h2
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
                · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hne_y
                · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hne_y
                · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
            refine ⟨φ, hinj, lt_of_le_of_lt (mk_pair_le_two _ _)
              (lt_of_lt_of_le (by norm_num) hinf),
              Or.inr (Prod.ext hp1 rfl), ⟨x, Or.inl rfl, Or.inr (by rw [hx]; rfl)⟩, hdisj, ?_⟩
            intro f hf q₁ hq₁ q₂ hq₂ h1 h2
            rcases hf with hfℱ | hf𝒜₁
            · exact absurd h1.symm (hdisj q₁ hq₁ f hfℱ)
            · by_cases hf0 : f ∈ 𝒜₀
              · exact absurd h1.symm (hdisj q₁ hq₁ f (h𝒜₀ℱ hf0))
              · rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
                · rfl
                · obtain ⟨b, hba, hfb⟩ := h𝒜₁_ne f ⟨hf𝒜₁, hf0⟩
                  have hba' : b = a := (hloop.2.1 x (f one)).unique
                    (by dsimp at h1; rw [h1, ← hfb]) (by dsimp at h2; rw [← h2, hx])
                  exact absurd hba' hba
                · obtain ⟨b, hba, hfb⟩ := h𝒜₁_ne f ⟨hf𝒜₁, hf0⟩
                  have hba' : b = a := (hloop.2.1 x (f one)).unique
                    (by dsimp at h2; rw [h2, ← hfb]) (by dsimp at h1; rw [← h1, hx])
                  exact absurd hba' hba
                · rfl
          · -- Case 3: `p.1 ∉ {zero, one}`.
            let 𝒜₁' : Set (X ≃ X) := {f ∈ 𝒜₁ | f p.1 = p.2}
            have h𝒜₁'_lt : #𝒜₁' < #X := by
              have hle := hμ p (fun f hf0 => hp f (h𝒜₀ℱ hf0))
              have heq : #𝒜₁' = #{f : 𝒜₁ | f.1 p.1 = p.2} :=
                Cardinal.mk_congr
                  { toFun := fun ⟨f, hf1, hfp⟩ => ⟨⟨f, hf1⟩, hfp⟩
                    invFun := fun ⟨⟨f, hf1⟩, hfp⟩ => ⟨f, hf1, hfp⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl }
              exact lt_of_le_of_lt (heq.le.trans hle) hμ_lt
            let ℬ' : Set (X ≃ X) := 𝒜₁' ∪ ℱ
            have hℬ'_lt : #ℬ' < #X :=
              lt_of_le_of_lt (Cardinal.mk_union_le _ _)
                (Cardinal.add_lt_of_lt hinf h𝒜₁'_lt hℱ_lt)
            -- Forbidden values for `x` (so `x` and `puls a x` avoid `{p.2} ∪ {f 0, f 1 | f ∈ ℬ'}`).
            let badY : Set X := {p.2} ∪ ((fun f : ℬ' => f.1 zero) '' Set.univ) ∪
              ((fun f : ℬ' => f.1 one) '' Set.univ)
            have hbadY_lt : #badY < #X := by
              have h0 : #({p.2} : Set X) < #X := by
                rw [Cardinal.mk_singleton]
                exact Cardinal.one_lt_aleph0.trans_le hinf
              have h1 : #((fun f : ℬ' => f.1 zero) '' Set.univ) < #X :=
                lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
              have h2 : #((fun f : ℬ' => f.1 one) '' Set.univ) < #X :=
                lt_of_le_of_lt Cardinal.mk_image_le (by rwa [Cardinal.mk_univ])
              exact lt_of_le_of_lt (Cardinal.mk_union_le _ _)
                (Cardinal.add_lt_of_lt hinf
                  (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h0 h1)) h2)
            let preBad : Set X := {x : X | puls a x ∈ badY}
            have hpre_lt : #preBad < #X := by
              have hinj : Function.Injective (fun x : preBad => (⟨puls a x.1, x.2⟩ : badY)) := by
                intro x₁ x₂ h
                exact Subtype.ext ((hloop.2.2 a (puls a x₁.1)).unique rfl
                  (congrArg Subtype.val h).symm)
              exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) hbadY_lt
            let forb : Set X := badY ∪ preBad
            have hforb_lt : #forb < #X :=
              lt_of_le_of_lt (Cardinal.mk_union_le _ _)
              (Cardinal.add_lt_of_lt hinf hbadY_lt hpre_lt)
            have hne : (Set.univ \ forb).Nonempty := by
              by_contra hempty
              rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
              have hXle : #X ≤ #forb := by
                rw [← Cardinal.mk_univ]
                exact Cardinal.mk_le_mk_of_subset hempty
              exact not_lt_of_ge hXle hforb_lt
            obtain ⟨x, _, hx_not⟩ := hne
            have hx_not_badY : x ∉ badY := fun h => hx_not (Or.inl h)
            have hax_not_badY : puls a x ∉ badY := fun h => hx_not (Or.inr h)
            let φ : Set (X × X) := {p, (zero, x), (one, puls a x)}
            have hdisj : ∀ q ∈ φ, ∀ f ∈ ℱ, f q.1 ≠ q.2 := by
              intro q hq f hf
              rcases hq with rfl | rfl | rfl
              · exact hp f hf
              · intro h0
                exact hx_not_badY (Or.inl (Or.inr ⟨⟨f, Or.inr hf⟩, Set.mem_univ _, h0⟩))
              · intro h1
                exact hax_not_badY (Or.inr ⟨⟨f, Or.inr hf⟩, Set.mem_univ _, h1⟩)
            have hne_y : x ≠ puls a x := fun h =>
              ha0 ((hloop.2.1 x x).unique h.symm (hloop.1 x).1)
            have hinj : IsPartialInj φ := by
              refine ⟨?_, ?_⟩
              · intro u y₁ y₂ h1 h2
                rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
                · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
                · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hp0
                · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hp1
                · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hp0
                · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
                · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) h01
                · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hp1
                · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) h01
                · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
              · intro x₁ x₂ y h1 h2
                rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
                · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
                · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2)
                    (fun h => hx_not_badY (Or.inl (Or.inl h)))
                · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2)
                    (fun h => hax_not_badY (Or.inl (Or.inl h)))
                · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2)
                    (fun h => hx_not_badY (Or.inl (Or.inl h)))
                · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
                · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hne_y
                · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2)
                    (fun h => hax_not_badY (Or.inl (Or.inl h)))
                · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hne_y
                · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
            refine ⟨φ, hinj, lt_of_le_of_lt (mk_triple_le_three _ _ _)
              (lt_of_lt_of_le (by norm_num) hinf),
              Or.inl rfl, ⟨x, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩, hdisj, ?_⟩
            intro f hf q₁ hq₁ q₂ hq₂ h1 h2
            rcases hf with hfℱ | hf𝒜₁
            · exact absurd h1.symm (hdisj q₁ hq₁ f hfℱ)
            · by_cases hf0 : f ∈ 𝒜₀
              · exact absurd h1.symm (hdisj q₁ hq₁ f (h𝒜₀ℱ hf0))
              · rcases hq₁ with rfl | rfl | rfl <;> rcases hq₂ with rfl | rfl | rfl
                · rfl
                · exact absurd h2.symm (fun h =>
                    hx_not_badY (Or.inl (Or.inr ⟨⟨f, Or.inl ⟨hf𝒜₁, h1.symm⟩⟩, Set.mem_univ _, h⟩)))
                · exact absurd h2.symm (fun h =>
                    hax_not_badY (Or.inr ⟨⟨f, Or.inl ⟨hf𝒜₁, h1.symm⟩⟩, Set.mem_univ _, h⟩))
                · exact absurd h1.symm (fun h =>
                    hx_not_badY (Or.inl (Or.inr ⟨⟨f, Or.inl ⟨hf𝒜₁, h2.symm⟩⟩, Set.mem_univ _, h⟩)))
                · rfl
                · obtain ⟨b, hba, hfb⟩ := h𝒜₁_ne f ⟨hf𝒜₁, hf0⟩
                  exact absurd ((hloop.2.1 x (f one)).unique
                    (by dsimp at h1; rw [h1, ← hfb]) h2) hba
                · exact absurd h1.symm (fun h =>
                    hax_not_badY (Or.inr ⟨⟨f, Or.inl ⟨hf𝒜₁, h2.symm⟩⟩, Set.mem_univ _, h⟩))
                · obtain ⟨b, hba, hfb⟩ := h𝒜₁_ne f ⟨hf𝒜₁, hf0⟩
                  exact absurd ((hloop.2.1 x (f one)).unique
                    (by dsimp at h2; rw [h2, ← hfb]) h1) hba
                · rfl
      obtain ⟨φ, hφ_inj, hφ_lt, hpφ, ⟨y₀, h0φ, h1φ⟩, hφ_disj, hφ_subtr⟩ := hclaim
      -- Apply Lemma 27.7.3 to `ℱ ⊆ ℱ ∪ 𝒜₁`.
      have hℱ𝒜₁_subtr : FamSubtransversal (ℱ ∪ 𝒜₁) (ℱ ∪ 𝒜₁) := by
        intro f hf g hg hne x₁ x₂ h1 h2
        rcases hf with hf | hf <;> rcases hg with hg | hg
        · exact absurd h1 (hℱ_par f hf g hg hne x₁)
        · by_cases hg0 : g ∈ 𝒜₀
          · exact absurd h1 (hℱ_par f hf g (h𝒜₀ℱ hg0) hne x₁)
          · exact (hℱ_tr f hf g ⟨hg, hg0⟩ hne).unique h1 h2
        · by_cases hf0 : f ∈ 𝒜₀
          · exact absurd h1 (hℱ_par f (h𝒜₀ℱ hf0) g hg hne x₁)
          · exact (hℱ_tr g hg f ⟨hf, hf0⟩ hne.symm).unique h1.symm h2.symm
        · exact h𝒜₁_subtr f hf g hg hne x₁ x₂ h1 h2
      have hsup' : ∃ μ' : Cardinal.{u}, μ' < #X ∧
          ∀ q : X × X, (∀ f ∈ ℱ, f q.1 ≠ q.2) → #{f : ↥(ℱ ∪ 𝒜₁) | f.1 q.1 = q.2} ≤ μ' := by
        refine ⟨μ, hμ_lt, fun q hq => ?_⟩
        have hle := hμ q (fun f hf0 => hq f (h𝒜₀ℱ hf0))
        let emb : {f : ↥(ℱ ∪ 𝒜₁) | f.1 q.1 = q.2} → {f : 𝒜₁ | f.1 q.1 = q.2} :=
          fun ⟨⟨f, hf⟩, hfq⟩ =>
            ⟨⟨f, hf.elim (fun hfℱ => absurd hfq (hq f hfℱ)) id⟩, hfq⟩
        have hemb_inj : Function.Injective emb := by
          rintro ⟨⟨f₁, _⟩, _⟩ ⟨⟨f₂, _⟩, _⟩ h
          exact Subtype.ext (Subtype.ext (congrArg (fun x => x.1.1) h))
        exact (Cardinal.mk_le_of_injective hemb_inj).trans hle
      obtain ⟨Φ, hΦ_ext, hΦ_disj, hΦ_tr⟩ :=
        exists_bijection_extending Set.subset_union_left hℱ𝒜₁_subtr hℱ_lt hsup'
          hφ_inj hφ_lt hφ_disj hφ_subtr
      refine ⟨insert Φ ℱ, Set.subset_insert _ _, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩,
        ⟨Φ, Set.mem_insert _ _, hΦ_ext p hpφ⟩⟩
      · have hsub' : (insert Φ ℱ \ ℱ : Set (X ≃ X)) ⊆ {Φ} := by
          rintro f ⟨rfl | hf, hnf⟩
          · rfl
          · exact absurd hf hnf
        exact (Cardinal.mk_le_mk_of_subset hsub').trans (by simp)
      · exact h𝒜₀ℱ.trans (Set.subset_insert _ _)
      · exact lt_of_le_of_lt Cardinal.mk_insert_le
          (Cardinal.add_lt_of_lt hinf hℱ_lt (lt_of_lt_of_le (by norm_num) hinf))
      · intro f hf g hg hne x
        rcases hf with rfl | hf <;> rcases hg with rfl | hg
        · exact absurd rfl hne
        · exact hΦ_disj g hg x
        · exact (hΦ_disj f hf x).symm
        · exact hℱ_par f hf g hg hne x
      · intro f hf g hg hne
        rcases hf with rfl | hf
        · have hg_not_ℱ : g ∉ ℱ := by
            intro hgℱ
            have h1 := hℱ_tr g hgℱ g hg
            -- `g ∈ 𝒜₁ \ 𝒜₀` and `g ∈ ℱ`: impossible because `g one = puls a (g zero)` vs `b ≠ a`.
            obtain ⟨b, hba, hgb⟩ := h𝒜₁_ne g hg
            exact hba ((hloop.2.1 (g zero) (g one)).unique hgb.symm (hℱ_eq g hgℱ).symm)
          exact hΦ_tr g ⟨Or.inr hg.1, hg_not_ℱ⟩
        · exact hℱ_tr f hf g hg hne
      · intro f hf
        rcases hf with rfl | hf
        · rw [hΦ_ext (zero, y₀) h0φ, hΦ_ext (one, puls a y₀) h1φ]
        · exact hℱ_eq f hf
  -- Transfinite recursion along `(P, r)`.
  let recF : ∀ p : P, (∀ q : P, r q p → Set (X ≃ X)) → Set (X ≃ X) := fun p prev =>
    let ℱ_lt : Set (X ≃ X) := 𝒜₀ ∪ ⋃ q : {q : P | r q p}, prev q.1 q.2
    if h : GoodFam ℱ_lt then
      Classical.choose (hstep p ℱ_lt h)
    else
      ℱ_lt
  let seq : P → Set (X ≃ X) := WellFounded.fix (IsWellOrder.wf (r := r)) recF
  have hseq_eq : ∀ p : P, seq p = recF p (fun q _ => seq q) :=
    fun p => WellFounded.fix_eq (IsWellOrder.wf (r := r)) recF p
  let seqLt (p : P) : Set (X ≃ X) := 𝒜₀ ∪ ⋃ q : {q : P | r q p}, seq q.1
  have hind : ∀ p : P,
      GoodFam (seqLt p) ∧
      seqLt p ⊆ seq p ∧
      #(seq p \ seqLt p : Set (X ≃ X)) ≤ 1 ∧
      GoodFam (seq p) ∧
      (∃ f ∈ seq p, f p.1 = p.2) := by
    intro p
    induction p using (IsWellOrder.wf (r := r)).induction with
    | h p ih =>
    have hmono_lt : ∀ {q₁ q₂ : P}, r q₁ q₂ → r q₂ p → seq q₁ ⊆ seq q₂ := fun {q₁ q₂} h12 h2p =>
      Set.Subset.trans
        (fun f hf => Or.inr (Set.mem_iUnion.mpr ⟨(⟨q₁, h12⟩ : {q : P | r q q₂}), hf⟩))
        (ih q₂ h2p).2.1
    have hgood_lt : GoodFam (seqLt p) := by
      have hpair_in : ∀ f₁ ∈ seqLt p, ∀ f₂ ∈ seqLt p,
          (f₁ ∈ 𝒜₀ ∧ f₂ ∈ 𝒜₀) ∨ ∃ q : P, r q p ∧ f₁ ∈ seq q ∧ f₂ ∈ seq q := by
        intro f₁ hf₁ f₂ hf₂
        rcases hf₁ with hf₁ | hf₁ <;> rcases hf₂ with hf₂ | hf₂
        · exact Or.inl ⟨hf₁, hf₂⟩
        · obtain ⟨⟨q, hqp⟩, hf₂q⟩ := Set.mem_iUnion.mp hf₂
          exact Or.inr ⟨q, hqp, (ih q hqp).2.1 (Or.inl hf₁), hf₂q⟩
        · obtain ⟨⟨q, hqp⟩, hf₁q⟩ := Set.mem_iUnion.mp hf₁
          exact Or.inr ⟨q, hqp, hf₁q, (ih q hqp).2.1 (Or.inl hf₂)⟩
        · obtain ⟨⟨q₁, hq₁⟩, hf₁q⟩ := Set.mem_iUnion.mp hf₁
          obtain ⟨⟨q₂, hq₂⟩, hf₂q⟩ := Set.mem_iUnion.mp hf₂
          rcases trichotomous_of r q₁ q₂ with hlt | rfl | hgt
          · exact Or.inr ⟨q₂, hq₂, hmono_lt hlt hq₂ hf₁q, hf₂q⟩
          · exact Or.inr ⟨q₁, hq₁, hf₁q, hf₂q⟩
          · exact Or.inr ⟨q₁, hq₁, hf₁q, hmono_lt hgt hq₁ hf₂q⟩
      refine ⟨Set.subset_union_left, ?_, ?_, ?_, ?_⟩
      · have hcov : seqLt p ⊆ 𝒜₀ ∪ ⋃ q : {q : P | r q p}, (seq q.1 \ seqLt q.1) := by
          intro f hf
          by_cases hf0 : f ∈ 𝒜₀
          · exact Or.inl hf0
          · right
            have hex : ∃ q : P, r q p ∧ f ∈ seq q := by
              rcases hf with h | h
              · exact absurd h hf0
              · obtain ⟨⟨q, hqp⟩, hfq⟩ := Set.mem_iUnion.mp h
                exact ⟨q, hqp, hfq⟩
            let q₀ := (IsWellOrder.wf (r := r)).min {q : P | r q p ∧ f ∈ seq q} hex
            have hq₀ : r q₀ p ∧ f ∈ seq q₀ :=
              (IsWellOrder.wf (r := r)).min_mem {q : P | r q p ∧ f ∈ seq q} hex
            refine Set.mem_iUnion.mpr ⟨⟨q₀, hq₀.1⟩, hq₀.2, ?_⟩
            rintro (hf' | hf')
            · exact hf0 hf'
            · obtain ⟨⟨k, hkq₀⟩, hfk⟩ := Set.mem_iUnion.mp hf'
              exact (IsWellOrder.wf (r := r)).not_lt_min {q : P | r q p ∧ f ∈ seq q}
                ⟨IsTrans.trans k q₀ p hkq₀ hq₀.1, hfk⟩ hkq₀
        have hinit_lt : #{q : P | r q p} < #X := by
          rw [← hP_mk]
          exact mk_initSeg_lt hr_ord p
        have hu_le : #(⋃ q : {q : P | r q p}, (seq q.1 \ seqLt q.1)) ≤ #{q : P | r q p} := by
          simpa using Cardinal.mk_iUnion_le_sum_mk.trans
            (Cardinal.sum_le_sum _ _ fun (q : {q : P | r q p}) => (ih q.1 q.2).2.2.1)
        have hu_lt : #(⋃ q : {q : P | r q p}, (seq q.1 \ seqLt q.1)) < #X :=
          lt_of_le_of_lt (hu_le.trans (by simp)) hinit_lt
        exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hcov)
          (lt_of_le_of_lt (Cardinal.mk_union_le _ _) (Cardinal.add_lt_of_lt hinf h𝒜₀_lt hu_lt))
      · intro f₁ hf₁ f₂ hf₂ hne x
        rcases hpair_in f₁ hf₁ f₂ hf₂ with ⟨h1, h2⟩ | ⟨q, hqp, h1, h2⟩
        · exact h𝒜₀_par f₁ h1 f₂ h2 hne x
        · exact (ih q hqp).2.2.2.1.2.2.1 f₁ h1 f₂ h2 hne x
      · intro f hf g hg hne
        rcases hf with hf | hf
        · exact h𝒜₀_tr f hf g hg hne
        · obtain ⟨⟨q, hqp⟩, hfq⟩ := Set.mem_iUnion.mp hf
          exact (ih q hqp).2.2.2.1.2.2.2.1 f hfq g hg hne
      · intro f hf
        rcases hf with hf | hf
        · exact h𝒜₀_eq f hf
        · obtain ⟨⟨q, hqp⟩, hfq⟩ := Set.mem_iUnion.mp hf
          exact (ih q hqp).2.2.2.1.2.2.2.2 f hfq
    have hseq_p : seq p = Classical.choose (hstep p (seqLt p) hgood_lt) := by
      rw [hseq_eq p]
      exact dite_eq_left hgood_lt
    have hspec := Classical.choose_spec (hstep p (seqLt p) hgood_lt)
    rw [← hseq_p] at hspec
    exact ⟨hgood_lt, hspec⟩
  let ℱ : Set (X ≃ X) := ⋃ p : P, seq p
  have hmono : ∀ {q₁ q₂ : P}, r q₁ q₂ → seq q₁ ⊆ seq q₂ := fun h12 =>
    Set.Subset.trans
      (fun f hf => Or.inr (Set.mem_iUnion.mpr ⟨⟨_, h12⟩, hf⟩))
      (hind _).2.1
  refine ⟨ℱ, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf0
    exact Set.mem_iUnion.mpr ⟨(zero, zero), (hind (zero, zero)).2.1 (Or.inl hf0)⟩
  · intro f₁ hf₁ f₂ hf₂ hne x
    obtain ⟨p₁, hp₁⟩ := Set.mem_iUnion.mp hf₁
    obtain ⟨p₂, hp₂⟩ := Set.mem_iUnion.mp hf₂
    rcases trichotomous_of r p₁ p₂ with hlt | rfl | hgt
    · exact (hind p₂).2.2.2.1.2.2.1 f₁ (hmono hlt hp₁) f₂ hp₂ hne x
    · exact (hind p₁).2.2.2.1.2.2.1 f₁ hp₁ f₂ hp₂ hne x
    · exact (hind p₁).2.2.2.1.2.2.1 f₁ hp₁ f₂ (hmono hgt hp₂) hne x
  · intro f hf g hg hne
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hf
    exact (hind p).2.2.2.1.2.2.2.1 f hp g hg hne
  · intro p
    obtain ⟨f, hf, hfp⟩ := (hind p).2.2.2.2
    exact ⟨f, Set.mem_iUnion.mpr ⟨p, hf⟩, hfp⟩
  · intro f hf
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hf
    exact (hind p).2.2.2.1.2.2.2.2 f hp

end Liner
