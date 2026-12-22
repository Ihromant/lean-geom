import Mathlib.SetTheory.Cardinal.Ordinal
import LeanGeom.Liner.Automorphisms.Translations

/-!
# Realizing Infinite Groups as Dilation/Translation Groups (Theorem 12.2.13)

Formalizes Theorem 12.2.13 (Krauz) and its helper lemmas (12.2.14–12.2.16):
for every infinite group `G`, there exists a Playfair plane `X` of cardinality `#G`
such that `Dil(X) = Tra(X) ≃* G`.
-/

universe u

open scoped Cardinal

namespace Liner

section KrauzSetup

variable {G : Type u} [Group G] [Infinite G]
variable {K : Type u} [LinearOrder K] [WellFoundedLT K]

/-- A family `ℱ` of bijections `K ≃ G` is `G`-transversal if for all distinct `F, F' ∈ ℱ`
and `g : G`, they agree at a unique point of `K`. -/
def GTransversal (ℱ : Set (K ≃ G)) : Prop :=
  ∀ F ∈ ℱ, ∀ F' ∈ ℱ, F ≠ F' → ∀ g : G, ∃! x : K, F x = g * F' x

/-- Helper: there exists a well-ordered type `K : Type u` of cardinality `#G` whose
proper initial segments all have cardinality `< #G`. -/
lemma exists_initial_wellOrder (G : Type u) [Infinite G] :
    ∃ (K : Type u) (_ : LinearOrder K) (_ : WellFoundedLT K),
      #K = #G ∧ ∀ a : K, #{b : K | b < a} < #G := by
  classical
  let w := Quot.out (#G).ord
  let K : Type u := w.α
  have : IsWellOrder K w.r := w.wo
  let : LinearOrder K := linearOrderOfSTO w.r
  have : WellFoundedLT K := w.wo.wf
  have htype : Ordinal.type w.r = (#G).ord := Quot.out_eq (#G).ord
  refine ⟨K, inferInstance, inferInstance, ?_, fun a => ?_⟩
  · rw [← Ordinal.card_type w.r, htype, Cardinal.card_ord]
  · have hlt : Ordinal.typein w.r a < (#G).ord := by
      rw [← htype]
      exact Ordinal.typein_lt_type w.r a
    have hcard : #{b : K | w.r b a} = (Ordinal.typein w.r a).card := by
      change #{b : K | w.r b a} = (Ordinal.type (Subrel w.r fun x => w.r x a)).card
      rw [Ordinal.card_type]
      rfl
    change #{b : K | w.r b a} < #G
    rw [hcard]
    exact Cardinal.lt_ord.mp hlt

/-- Helper: if `S : Set α` has `#S < #α`, then `Sᶜ` is nonempty. -/
private lemma exists_not_mem_of_mk_lt {α : Type u} {S : Set α} (h : #S < #α) :
    ∃ x : α, x ∉ S := by
  by_contra hall
  push Not at hall
  have : S = Set.univ := Set.eq_univ_iff_forall.mpr hall
  rw [this, Cardinal.mk_univ] at h
  exact lt_irrefl _ h

/-- Helper: for an infinite cardinal `κ`, if `#A < κ` and `#B < κ`, then `#(A ∪ B) < κ`. -/
private lemma mk_union_lt_of_lt {α : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {A B : Set α} (hA : #A < κ) (hB : #B < κ) : #(A ∪ B : Set α) < κ :=
  (Cardinal.mk_union_le A B).trans_lt (Cardinal.add_lt_of_lt hκ hA hB)

/-- Helper: for an infinite cardinal `κ`, if `#I < κ` and each `f i` is a subsingleton,
then `#(⋃ i ∈ I, f i) < κ`. -/
private lemma mk_biUnion_subsingleton_lt {α β : Type u} {κ : Cardinal.{u}}
    {I : Set α} (hI : #I < κ) {f : α → Set β} (hf : ∀ i ∈ I, (f i).Subsingleton) :
    #(⋃ i ∈ I, f i) < κ := by
  calc #(⋃ i ∈ I, f i)
      = #(⋃ i : I, f i.1) := by rw [Set.biUnion_eq_iUnion]
    _ ≤ Cardinal.sum (fun i : I => #(f i.1)) := Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : I => (1 : Cardinal.{u})) :=
        Cardinal.sum_le_sum _ _ (fun i =>
          Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b => Subtype.ext (hf i.1 i.2 a.2 b.2)⟩)
    _ = #I * 1 := by rw [Cardinal.sum_const, Cardinal.lift_one, Cardinal.lift_id]
    _ = #I := mul_one _
    _ < κ := hI

/-- Lemma 12.2.14: Given a nonempty `G`-transversal family `ℱ` of bijections `K ≃ G` with
`#ℱ < #G`, and a partial injective function `φ ⊆ K × G` with `#φ < #G` meeting every
`g • F` (`F ∈ ℱ`, `g : G`) in at most one point, there exists `Φ : K ≃ G` extending `φ`
such that `insert Φ ℱ` is `G`-transversal. -/
theorem exists_transversal_extension
    (hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G)
    {ℱ : Set (K ≃ G)} (hℱ_ne : ℱ.Nonempty) (hℱ_tr : GTransversal ℱ) (hℱ_card : #ℱ < #G)
    {φ : Set (K × G)} (hφ_fun : ∀ p ∈ φ, ∀ q ∈ φ, p.1 = q.1 → p.2 = q.2)
    (hφ_inj : ∀ p ∈ φ, ∀ q ∈ φ, p.2 = q.2 → p.1 = q.1)
    (hφ_card : #φ < #G)
    (hφ_inter : ∀ F ∈ ℱ, ∀ g : G, {p ∈ φ | p.2 = g * F p.1}.Subsingleton) :
    ∃ Φ : K ≃ G, (∀ p ∈ φ, Φ p.1 = p.2) ∧ GTransversal (insert Φ ℱ) := by
  classical
  have hκ_inf : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk G
  -- Partition `K` into three sets of size `#G` via `K ≃ Fin 3 × K`.
  have h3K : #(Fin 3 × K) = #K := by
    rw [Cardinal.mk_prod, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
      Cardinal.lift_uzero, hKG]
    exact Cardinal.mul_eq_right hκ_inf (le_trans (by norm_num) hκ_inf) (by norm_num)
  obtain ⟨e3⟩ := Cardinal.eq.mp h3K.symm
  let Ω' : Set K := {α | (e3 α).1 = 0}
  let Ω'' : Set K := {α | (e3 α).1 = 1}
  let Ω : Set K := {α | (e3 α).1 = 2}
  have hΩ'_card : #Ω' = #G := by
    let eqv : Ω' ≃ K :=
      { toFun := fun ⟨α, _⟩ => (e3 α).2
        invFun := fun k => ⟨e3.symm (0, k), by simp [Ω']⟩
        left_inv := fun ⟨α, hα⟩ => by
          ext; change e3.symm (0, (e3 α).2) = α
          rw [← hα]; exact e3.symm_apply_apply α
        right_inv := fun k => by simp }
    rw [Cardinal.mk_congr eqv, hKG]
  have hΩ''_card : #Ω'' = #G := by
    let eqv : Ω'' ≃ K :=
      { toFun := fun ⟨α, _⟩ => (e3 α).2
        invFun := fun k => ⟨e3.symm (1, k), by simp [Ω'']⟩
        left_inv := fun ⟨α, hα⟩ => by
          ext; change e3.symm (1, (e3 α).2) = α
          rw [← hα]; exact e3.symm_apply_apply α
        right_inv := fun k => by simp }
    rw [Cardinal.mk_congr eqv, hKG]
  have hΩ_card : #Ω = #G := by
    let eqv : Ω ≃ K :=
      { toFun := fun ⟨α, _⟩ => (e3 α).2
        invFun := fun k => ⟨e3.symm (2, k), by simp [Ω]⟩
        left_inv := fun ⟨α, hα⟩ => by
          ext; change e3.symm (2, (e3 α).2) = α
          rw [← hα]; exact e3.symm_apply_apply α
        right_inv := fun k => by simp }
    rw [Cardinal.mk_congr eqv, hKG]
  -- Surjection `ξ : Ω → G × ℱ` (extended to `K → G × ℱ`).
  have hGℱ_card : #(G × ℱ) = #G := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_left hκ_inf hℱ_card.le (Cardinal.mk_ne_zero_iff.mpr hℱ_ne.to_subtype)
  obtain ⟨eξ⟩ := Cardinal.eq.mp (hΩ_card.trans hGℱ_card.symm)
  obtain ⟨F₀, hF₀⟩ := hℱ_ne
  let ξ : K → G × ℱ := fun α => if h : α ∈ Ω then eξ ⟨α, h⟩ else (1, ⟨F₀, hF₀⟩)
  have hξ_surj : ∀ (g : G) (F : ℱ), ∃ α ∈ Ω, ξ α = (g, F) := by
    intro g F
    refine ⟨(eξ.symm (g, F)).1, (eξ.symm (g, F)).2, ?_⟩
    simp [ξ, (eξ.symm (g, F)).2]
  obtain ⟨eKG⟩ := Cardinal.eq.mp hKG
  have hP_card : ∀ (α : K) (prev : ∀ β < α, K × G),
      #((φ ∪ Set.range (fun b : {β : K // β < α} => prev b.1 b.2) : Set (K × G))) < #G := by
    intro α prev
    apply mk_union_lt_of_lt hκ_inf hφ_card
    calc #(Set.range (fun b : {β : K // β < α} => prev b.1 b.2))
        ≤ #{β : K // β < α} := Cardinal.mk_range_le
      _ < #G := hinit α
  -- Step function for transfinite recursion `WellFounded.fix`.
  let step : ∀ (α : K), (∀ β < α, K × G) → K × G := fun α prev =>
    let P : Set (K × G) := φ ∪ Set.range (fun b : {β : K // β < α} => prev b.1 b.2)
    have hPc : #P < #G := hP_card α prev
    if h1 : α ∈ Ω' then
      have hne : (Prod.fst '' P)ᶜ.Nonempty := by
        obtain ⟨x, hx⟩ := exists_not_mem_of_mk_lt (hKG.symm ▸ (Cardinal.mk_image_le.trans_lt hPc))
        exact ⟨x, hx⟩
      let xα : K := wellFounded_lt.min _ hne
      let badY : Set G :=
        (Prod.snd '' P) ∪
          Set.range (fun q : P × ℱ => q.1.1.2 * (q.2.1 q.1.1.1)⁻¹ * q.2.1 xα)
      have hbadY : #badY < #G := by
        apply mk_union_lt_of_lt hκ_inf (Cardinal.mk_image_le.trans_lt hPc)
        calc #(Set.range (fun q : P × ℱ => q.1.1.2 * (q.2.1 q.1.1.1)⁻¹ * q.2.1 xα))
            ≤ #(P × ℱ) := Cardinal.mk_range_le
          _ = #P * #ℱ := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          _ < #G := Cardinal.mul_lt_of_lt hκ_inf hPc hℱ_card
      let yα : G := Classical.choose (exists_not_mem_of_mk_lt hbadY)
      (xα, yα)
    else if h2 : α ∈ Ω'' then
      have hne : (eKG.symm '' (Prod.snd '' P))ᶜ.Nonempty := by
        have hlt : #(eKG.symm '' (Prod.snd '' P)) < #K := by
          rw [hKG]
          exact Cardinal.mk_image_le.trans_lt (Cardinal.mk_image_le.trans_lt hPc)
        obtain ⟨k, hk⟩ := exists_not_mem_of_mk_lt hlt
        exact ⟨k, hk⟩
      let yα : G := eKG (wellFounded_lt.min _ hne)
      let badX : Set K :=
        (Prod.fst '' P) ∪
          Set.range (fun q : P × ℱ => q.2.1.symm (q.2.1 q.1.1.1 * q.1.1.2⁻¹ * yα))
      have hbadX : #badX < #K := by
        rw [hKG]
        apply mk_union_lt_of_lt hκ_inf (Cardinal.mk_image_le.trans_lt hPc)
        calc #(Set.range (fun q : P × ℱ => q.2.1.symm (q.2.1 q.1.1.1 * q.1.1.2⁻¹ * yα)))
            ≤ #(P × ℱ) := Cardinal.mk_range_le
          _ = #P * #ℱ := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          _ < #G := Cardinal.mul_lt_of_lt hκ_inf hPc hℱ_card
      let xα : K := Classical.choose (exists_not_mem_of_mk_lt hbadX)
      (xα, yα)
    else
      let gα : G := (ξ α).1
      let Fα : ℱ := (ξ α).2
      if hC : ∃ p ∈ P, p.2 = gα * Fα.1 p.1 then
        Classical.choose hC
      else
        let X_set : Set K :=
          ⋃ q ∈ (Set.univ : Set (P × ℱ)),
            {x : K | gα * Fα.1 x = q.1.1.2 * (q.2.1 q.1.1.1)⁻¹ * q.2.1 x}
        have hX_sub : ∀ q ∈ (Set.univ : Set (P × ℱ)),
            {x : K | gα * Fα.1 x = q.1.1.2 * (q.2.1 q.1.1.1)⁻¹ * q.2.1 x}.Subsingleton := by
          intro ⟨⟨p, hp⟩, ⟨F, hF⟩⟩ _
          by_cases hFF : F = Fα.1
          · intro x₁ hx₁ _ _
            exfalso; apply hC; refine ⟨p, hp, ?_⟩
            subst hFF
            have h1 : gα = p.2 * (Fα.1 p.1)⁻¹ := mul_right_cancel hx₁
            rw [h1, inv_mul_cancel_right]
          · obtain ⟨x₀, _, huniq⟩ := hℱ_tr Fα.1 Fα.2 F hF (Ne.symm hFF) (gα⁻¹ * (p.2 * (F p.1)⁻¹))
            intro x₁ hx₁ x₂ hx₂
            have heq1 : x₁ = x₀ := huniq x₁ (by
              have := congrArg (gα⁻¹ * ·) hx₁
              simpa only [mul_assoc, inv_mul_cancel_left] using this)
            have heq2 : x₂ = x₀ := huniq x₂ (by
              have := congrArg (gα⁻¹ * ·) hx₂
              simpa only [mul_assoc, inv_mul_cancel_left] using this)
            exact heq1.trans heq2.symm
        have hX_card : #X_set < #G := by
          apply mk_biUnion_subsingleton_lt _ hX_sub
          rw [Cardinal.mk_univ, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
          exact Cardinal.mul_lt_of_lt hκ_inf hPc hℱ_card
        let X'_set : Set K := Set.range (fun p : P => Fα.1.symm (gα⁻¹ * p.1.2))
        have hX'_card : #X'_set < #G :=
          Cardinal.mk_range_le.trans_lt hPc
        let badX : Set K := (Prod.fst '' P) ∪ (X_set ∪ X'_set)
        have hbadX : #badX < #K := by
          rw [hKG]
          exact mk_union_lt_of_lt hκ_inf (Cardinal.mk_image_le.trans_lt hPc)
            (mk_union_lt_of_lt hκ_inf hX_card hX'_card)
        let xα : K := Classical.choose (exists_not_mem_of_mk_lt hbadX)
        (xα, gα * Fα.1 xα)
  let seq : K → K × G := wellFounded_lt.fix step
  let P_at : K → Set (K × G) := fun α =>
    φ ∪ Set.range (fun b : {β : K // β < α} => seq b.1)
  have hseq_eq : ∀ α : K, seq α = step α (fun β _ => seq β) :=
    fun α => wellFounded_lt.fix_eq step α
  have hstep_fresh : ∀ α : K,
      seq α ∈ P_at α ∨
        ((seq α).1 ∉ Prod.fst '' P_at α ∧
         (seq α).2 ∉ Prod.snd '' P_at α ∧
         ∀ p ∈ P_at α, ∀ F ∈ ℱ, (seq α).2 ≠ p.2 * (F p.1)⁻¹ * F (seq α).1) := by
    intro α
    rw [hseq_eq α]
    dsimp only [step]
    by_cases h1 : α ∈ Ω'
    · rw [dite_eq_left h1]
      right
      generalize_proofs _ hne hY
      have hy := Classical.choose_spec hY
      refine ⟨wellFounded_lt.min_mem _ hne, fun h => hy (Or.inl h),
        fun p hp F hF heq => hy (Or.inr ⟨(⟨p, hp⟩, ⟨F, hF⟩), heq.symm⟩)⟩
    · rw [dite_eq_right h1]
      by_cases h2 : α ∈ Ω''
      · rw [dite_eq_left h2]
        right
        generalize_proofs _ hne hX
        have hx := Classical.choose_spec hX
        refine ⟨fun h => hx (Or.inl h),
          fun hmem => wellFounded_lt.min_mem _ hne ⟨_, hmem, eKG.symm_apply_apply _⟩,
          fun p hp F hF heq => ?_⟩
        apply hx
        right
        refine ⟨(⟨p, hp⟩, ⟨F, hF⟩), ?_⟩
        apply F.injective
        dsimp only at heq ⊢
        rw [Equiv.apply_symm_apply]
        have h := congrArg (F p.1 * p.2⁻¹ * ·) heq
        simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left] using h
      · rw [dite_eq_right h2]
        by_cases hC : ∃ p ∈ P_at α, p.2 = (ξ α).1 * (ξ α).2.1 p.1
        · rw [dite_eq_left hC]
          left
          exact (Classical.choose_spec hC).1
        · rw [dite_eq_right hC]
          right
          generalize_proofs _ hX
          have hx := Classical.choose_spec hX
          refine ⟨fun h => hx (Or.inl h), ?_, ?_⟩
          · rintro ⟨p, hp, hpeq⟩
            apply hx
            right; right
            refine ⟨⟨p, hp⟩, ?_⟩
            apply (ξ α).2.1.injective
            dsimp only at hpeq ⊢
            rw [Equiv.apply_symm_apply, hpeq]
            simp only [inv_mul_cancel_left]
          · intro p hp F hF heq
            apply hx
            right; left
            exact Set.mem_biUnion (Set.mem_univ (⟨p, hp⟩, ⟨F, hF⟩)) heq
  let Γ : Set (K × G) := φ ∪ Set.range seq
  have hmin_conflict : ∀ (R : K × G → K × G → Prop),
      (∀ p, ¬ R p p) →
      (∀ p q, R p q → R q p) →
      (∀ p ∈ φ, ∀ q ∈ φ, ¬ R p q) →
      (∀ α, ∀ p ∈ P_at α, seq α ∉ P_at α → ¬ R (seq α) p) →
      ∀ p ∈ Γ, ∀ q ∈ Γ, ¬ R p q := by
    intro R hirr hsym hφR hstepR p hp q hq hR
    have hex : {α : K | ∃ r ∈ P_at α, R (seq α) r}.Nonempty := by
      rcases hp with hp | ⟨α, rfl⟩
      · rcases hq with hq | ⟨β, rfl⟩
        · exact absurd hR (hφR p hp q hq)
        · exact ⟨β, p, Or.inl hp, hsym _ _ hR⟩
      · rcases hq with hq | ⟨β, rfl⟩
        · exact ⟨α, q, Or.inl hq, hR⟩
        · rcases lt_trichotomy α β with hlt | rfl | hgt
          · exact ⟨β, seq α, Or.inr ⟨⟨α, hlt⟩, rfl⟩, hsym _ _ hR⟩
          · exact absurd hR (hirr _)
          · exact ⟨α, seq β, Or.inr ⟨⟨β, hgt⟩, rfl⟩, hR⟩
    let α := wellFounded_lt.min _ hex
    obtain ⟨r, hr, hRα⟩ := wellFounded_lt.min_mem _ hex
    have hmem : seq α ∈ P_at α := by
      by_contra hnot
      exact hstepR α r hr hnot hRα
    let S := {γ | ∃ r ∈ P_at γ, R (seq γ) r}
    rcases hmem with h1 | ⟨⟨β₁, hβ₁⟩, heq₁⟩
    · rcases hr with h2 | ⟨⟨β₂, hβ₂⟩, heq₂⟩
      · exact hφR _ h1 _ h2 hRα
      · dsimp only at heq₂
        exact wellFounded_lt.not_lt_min S ⟨seq α, Or.inl h1, heq₂ ▸ hsym _ _ hRα⟩ hβ₂
    · rcases hr with h2 | ⟨⟨β₂, hβ₂⟩, heq₂⟩
      · dsimp only at heq₁
        exact wellFounded_lt.not_lt_min S ⟨r, Or.inl h2, heq₁ ▸ hRα⟩ hβ₁
      · dsimp only at heq₁ heq₂
        rcases lt_trichotomy β₁ β₂ with hlt | rfl | hgt
        · exact wellFounded_lt.not_lt_min S
            ⟨seq β₁, Or.inr ⟨⟨β₁, hlt⟩, rfl⟩, heq₁ ▸ heq₂ ▸ hsym _ _ hRα⟩ hβ₂
        · exact hirr _ (heq₁ ▸ heq₂ ▸ hRα)
        · exact wellFounded_lt.not_lt_min S
            ⟨seq β₂, Or.inr ⟨⟨β₂, hgt⟩, rfl⟩, heq₁ ▸ heq₂ ▸ hRα⟩ hβ₁
  have hΓ_fun : ∀ p ∈ Γ, ∀ q ∈ Γ, p.1 = q.1 → p.2 = q.2 := by
    intro p hp q hq h1
    by_contra h2
    refine hmin_conflict (fun a b => a.1 = b.1 ∧ a.2 ≠ b.2)
      (fun _ h => h.2 rfl) (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)
      (fun a ha b hb h => h.2 (hφ_fun a ha b hb h.1))
      (fun α r hr hfresh h => ?_) p hp q hq ⟨h1, h2⟩
    exact ((hstep_fresh α).resolve_left hfresh).1 ⟨r, hr, h.1.symm⟩
  have hΓ_inj : ∀ p ∈ Γ, ∀ q ∈ Γ, p.2 = q.2 → p.1 = q.1 := by
    intro p hp q hq h2
    by_contra h1
    refine hmin_conflict (fun a b => a.2 = b.2 ∧ a.1 ≠ b.1)
      (fun _ h => h.2 rfl) (fun _ _ h => ⟨h.1.symm, h.2.symm⟩)
      (fun a ha b hb h => h.2 (hφ_inj a ha b hb h.1))
      (fun α r hr hfresh h => ?_) p hp q hq ⟨h2, h1⟩
    exact ((hstep_fresh α).resolve_left hfresh).2.1 ⟨r, hr, h.1.symm⟩
  have hΓ_dom : ∀ x : K, ∃ y : G, (x, y) ∈ Γ := by
    intro x
    by_contra hx
    push Not at hx
    have hnot : ∀ α : K, x ∉ Prod.fst '' P_at α := by
      rintro α ⟨p, hp, rfl⟩
      have hpΓ : p ∈ Γ := by
        rcases hp with h | ⟨⟨β, _⟩, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨β, rfl⟩
      exact hx p.2 hpΓ
    have hle : ∀ α ∈ Ω', (seq α).1 ≤ x := by
      intro α hα
      rw [hseq_eq α]
      dsimp only [step]
      rw [dite_eq_left hα]
      exact WellFoundedLT.min_le (hnot α)
    have hinj : Set.InjOn (fun α => (seq α).1) Ω' := by
      intro α hα β hβ heq
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · exfalso
        have hfresh : (seq β).1 ∉ Prod.fst '' P_at β := by
          rw [hseq_eq β]; dsimp only [step]; rw [dite_eq_left hβ]; dsimp only [P_at]
          exact (wellFounded_lt (α := K)).min_mem (Prod.fst '' P_at β)ᶜ _
        exact hfresh ⟨seq α, Or.inr ⟨⟨α, hlt⟩, rfl⟩, heq⟩
      · rfl
      · exfalso
        have hfresh : (seq α).1 ∉ Prod.fst '' P_at α := by
          rw [hseq_eq α]; dsimp only [step]; rw [dite_eq_left hα]; dsimp only [P_at]
          exact (wellFounded_lt (α := K)).min_mem (Prod.fst '' P_at α)ᶜ _
        exact hfresh ⟨seq β, Or.inr ⟨⟨β, hgt⟩, rfl⟩, heq.symm⟩
    have hcard_le : #Ω' ≤ #{z : K | z ≤ x} := by
      have : (fun α => (seq α).1) '' Ω' ⊆ {z : K | z ≤ x} := by
        rintro _ ⟨α, hα, rfl⟩; exact hle α hα
      calc #Ω' = #((fun α => (seq α).1) '' Ω') := (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm
        _ ≤ #{z : K | z ≤ x} := Cardinal.mk_le_mk_of_subset this
    have hlt : #{z : K | z ≤ x} < #G := by
      have hsub : {z : K | z ≤ x} = insert x {z : K | z < x} := by
        ext z; simp [le_iff_eq_or_lt]
      rw [hsub]
      exact (Cardinal.mk_insert_le).trans_lt
        (Cardinal.add_lt_of_lt hκ_inf (hinit x) (lt_of_lt_of_le (by norm_num) hκ_inf))
    rw [hΩ'_card] at hcard_le
    exact not_lt_of_ge hcard_le hlt
  have hΓ_ran : ∀ y : G, ∃ x : K, (x, y) ∈ Γ := by
    intro y
    by_contra hy
    push Not at hy
    have hnot : ∀ α : K, eKG.symm y ∉ eKG.symm '' (Prod.snd '' P_at α) := by
      rintro α ⟨y', ⟨p, hp, rfl⟩, heq⟩
      have hpy : p.2 = y := eKG.symm.injective heq
      have hpΓ : p ∈ Γ := by
        rcases hp with h | ⟨⟨β, _⟩, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨β, rfl⟩
      exact hy p.1 (hpy ▸ hpΓ)
    have hΩ''_not_Ω' : ∀ α ∈ Ω'', α ∉ Ω' := fun α h2 h1 => by
      have : (0 : Fin 3) = 1 := h1.symm.trans h2
      exact absurd this (by decide)
    have hle : ∀ α ∈ Ω'', eKG.symm (seq α).2 ≤ eKG.symm y := by
      intro α hα
      rw [hseq_eq α]; dsimp only [step]
      rw [dite_eq_right (hΩ''_not_Ω' α hα), dite_eq_left hα]
      simp only [Equiv.symm_apply_apply]
      exact WellFoundedLT.min_le (hnot α)
    have hinj : Set.InjOn (fun α => eKG.symm (seq α).2) Ω'' := by
      intro α hα β hβ heq
      rcases lt_trichotomy α β with hlt | rfl | hgt
      · exfalso
        have hfresh : eKG.symm (seq β).2 ∉ eKG.symm '' (Prod.snd '' P_at β) := by
          rw [hseq_eq β]; dsimp only [step]
          rw [dite_eq_right (hΩ''_not_Ω' β hβ), dite_eq_left hβ]; dsimp only [P_at]
          simp only [Equiv.symm_apply_apply]
          exact (wellFounded_lt (α := K)).min_mem (eKG.symm '' (Prod.snd '' P_at β))ᶜ _
        exact hfresh ⟨(seq α).2, ⟨seq α, Or.inr ⟨⟨α, hlt⟩, rfl⟩, rfl⟩, heq⟩
      · rfl
      · exfalso
        have hfresh : eKG.symm (seq α).2 ∉ eKG.symm '' (Prod.snd '' P_at α) := by
          rw [hseq_eq α]; dsimp only [step]
          rw [dite_eq_right (hΩ''_not_Ω' α hα), dite_eq_left hα]; dsimp only [P_at]
          simp only [Equiv.symm_apply_apply]
          exact (wellFounded_lt (α := K)).min_mem (eKG.symm '' (Prod.snd '' P_at α))ᶜ _
        exact hfresh ⟨(seq β).2, ⟨seq β, Or.inr ⟨⟨β, hgt⟩, rfl⟩, rfl⟩, heq.symm⟩
    have hcard_le : #Ω'' ≤ #{z : K | z ≤ eKG.symm y} := by
      have : (fun α => eKG.symm (seq α).2) '' Ω'' ⊆ {z : K | z ≤ eKG.symm y} := by
        rintro _ ⟨α, hα, rfl⟩; exact hle α hα
      calc #Ω'' = #((fun α => eKG.symm (seq α).2) '' Ω'') :=
            (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm
        _ ≤ #{z : K | z ≤ eKG.symm y} := Cardinal.mk_le_mk_of_subset this
    have hlt : #{z : K | z ≤ eKG.symm y} < #G := by
      have hsub : {z : K | z ≤ eKG.symm y} = insert (eKG.symm y) {z : K | z < eKG.symm y} := by
        ext z; simp [le_iff_eq_or_lt]
      rw [hsub]
      exact (Cardinal.mk_insert_le).trans_lt
        (Cardinal.add_lt_of_lt hκ_inf (hinit _) (lt_of_lt_of_le (by norm_num) hκ_inf))
    rw [hΩ''_card] at hcard_le
    exact not_lt_of_ge hcard_le hlt
  let Φ : K ≃ G :=
    Equiv.ofBijective (fun x => Classical.choose (hΓ_dom x))
      ⟨fun x₁ x₂ heq => hΓ_inj _ (Classical.choose_spec (hΓ_dom x₁))
        _ (Classical.choose_spec (hΓ_dom x₂)) heq,
       fun y => by
        obtain ⟨x, hx⟩ := hΓ_ran y
        exact ⟨x, hΓ_fun _ (Classical.choose_spec (hΓ_dom x)) _ hx rfl⟩⟩
  have hΦ_mem : ∀ x : K, (x, Φ x) ∈ Γ := fun x => Classical.choose_spec (hΓ_dom x)
  have hΦ_eq : ∀ p ∈ Γ, Φ p.1 = p.2 := fun p hp => hΓ_fun _ (hΦ_mem p.1) p hp rfl
  refine ⟨Φ, fun p hp => hΦ_eq p (Or.inl hp), ?_⟩
  have hΦ_trans : ∀ F ∈ ℱ, ∀ g : G, ∃! x : K, Φ x = g * F x := by
    intro F hF g
    obtain ⟨α, hαΩ, hξα⟩ := hξ_surj g ⟨F, hF⟩
    have hnot1 : α ∉ Ω' := fun h1 => by
      have : (0 : Fin 3) = 2 := h1.symm.trans hαΩ
      exact absurd this (by decide)
    have hnot2 : α ∉ Ω'' := fun h2 => by
      have : (1 : Fin 3) = 2 := h2.symm.trans hαΩ
      exact absurd this (by decide)
    have hseq_eq_gF : (seq α).2 = g * F (seq α).1 := by
      rw [hseq_eq α]; dsimp only [step]
      rw [dite_eq_right hnot1, dite_eq_right hnot2]
      by_cases hC : ∃ p ∈ P_at α, p.2 = (ξ α).1 * (ξ α).2.1 p.1
      · rw [dite_eq_left hC]
        exact (Classical.choose_spec hC).2.trans
          (congrArg (fun q : G × ℱ => q.1 * q.2.1 (Classical.choose hC).1) hξα)
      · rw [dite_eq_right hC]
        dsimp only
        exact congrArg (fun q : G × ℱ => q.1 * q.2.1 _) hξα
    refine ⟨(seq α).1, ?_, ?_⟩
    · dsimp only
      rw [hΦ_eq (seq α) (Or.inr ⟨α, rfl⟩)]
      exact hseq_eq_gF
    · intro x hx
      by_contra hne
      refine hmin_conflict (fun a b => a.1 ≠ b.1 ∧ a.2 = g * F a.1 ∧ b.2 = g * F b.1)
        (fun _ h => h.1 rfl) (fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩)
        (fun a ha b hb h => h.1 (congrArg Prod.fst (hφ_inter F hF g ⟨ha, h.2.1⟩ ⟨hb, h.2.2⟩)))
        (fun β r hr hfresh h => ?_)
        (x, Φ x) (hΦ_mem x) (seq α) (Or.inr ⟨α, rfl⟩) ⟨hne, hx, hseq_eq_gF⟩
      apply ((hstep_fresh β).resolve_left hfresh).2.2 r hr F hF
      rw [h.2.1, h.2.2]
      simp only [mul_inv_cancel_right]
  intro F₁ hF₁ F₂ hF₂ hne g
  rcases hF₁ with rfl | hF₁
  · rcases hF₂ with rfl | hF₂
    · exact absurd rfl hne
    · exact hΦ_trans F₂ hF₂ g
  · rcases hF₂ with rfl | hF₂
    · obtain ⟨x, hx, huniq⟩ := hΦ_trans F₁ hF₁ g⁻¹
      refine ⟨x, ?_, fun y hy => huniq y ?_⟩
      · have := congrArg (g * ·) hx
        simpa only [mul_assoc, mul_inv_cancel_left] using this.symm
      · have := congrArg (g⁻¹ * ·) hy
        simpa only [mul_assoc, inv_mul_cancel_left] using this.symm
    · exact hℱ_tr F₁ hF₁ F₂ hF₂ hne g

private lemma mk_prod_eq_of_eq {α β γ : Type u} [Infinite γ] (hα : #α = #γ) (hβ : #β = #γ) :
    #(α × β) = #γ := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hα, hβ]
  exact Cardinal.mul_eq_self (Cardinal.aleph0_le_mk γ)

private lemma krauz_branch2
    (hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G)
    {F_prev : Set (K ≃ G)} (hne : F_prev.Nonempty)
    (htr : GTransversal F_prev) (hcard : #F_prev < #G)
    {x₁ x₂ : K} (hx : x₁ ≠ x₂) {y₁ y₂ : G} (hy : y₁ ≠ y₂)
    (hnot : ¬ ∃ F ∈ F_prev, ∃ g : G, g * F x₁ = y₁ ∧ g * F x₂ = y₂) :
    ∃ Φ : K ≃ G, Φ x₁ = y₁ ∧ Φ x₂ = y₂ ∧ GTransversal (insert Φ F_prev) := by
  have hκ_inf : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk G
  let φ : Set (K × G) := {(x₁, y₁), (x₂, y₂)}
  have hφ_fun : ∀ p ∈ φ, ∀ q ∈ φ, p.1 = q.1 → p.2 = q.2 := by
    rintro p (rfl | rfl) q (rfl | rfl) h <;>
      first | rfl | exact absurd h hx | exact absurd h.symm hx
  have hφ_inj : ∀ p ∈ φ, ∀ q ∈ φ, p.2 = q.2 → p.1 = q.1 := by
    rintro p (rfl | rfl) q (rfl | rfl) h <;>
      first | rfl | exact absurd h hy | exact absurd h.symm hy
  have hφ_card : #φ < #G :=
    (Set.Finite.lt_aleph0 (by simp [φ])).trans_le hκ_inf
  have hφ_inter : ∀ F ∈ F_prev, ∀ g : G, {p ∈ φ | p.2 = g * F p.1}.Subsingleton := by
    intro F hF g p ⟨hp, hp_eq⟩ q ⟨hq, hq_eq⟩
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact absurd ⟨F, hF, g, hp_eq.symm, hq_eq.symm⟩ hnot
    · exact absurd ⟨F, hF, g, hq_eq.symm, hp_eq.symm⟩ hnot
    · rfl
  obtain ⟨Φ, hΦ_ext, hΦ_tr⟩ := exists_transversal_extension hKG hinit hne htr hcard
    hφ_fun hφ_inj hφ_card hφ_inter
  exact ⟨Φ, hΦ_ext (x₁, y₁) (Or.inl rfl), hΦ_ext (x₂, y₂) (Or.inr rfl), hΦ_tr⟩

private lemma krauz_branch3
    (hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G)
    {F_prev : Set (K ≃ G)} (hne : F_prev.Nonempty)
    (htr : GTransversal F_prev) (hcard : #F_prev < #G)
    {k₀ x₁ x₂ x₃ : K} (h01 : k₀ ≠ x₁) (h02 : k₀ ≠ x₂) (h03 : k₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (y₁ y₂ y₃ : G) :
    ∃ Φ : K ≃ G, Φ k₀ = 1 ∧ Φ x₃ ≠ Φ x₂ * y₂⁻¹ * Φ x₁ * y₁⁻¹ * y₃ ∧
      GTransversal (insert Φ F_prev) := by
  classical
  have hκ_inf : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk G
  let bad1 : Set G :=
    {1} ∪ Set.range (fun F : F_prev => (1 : G) * (F.1 k₀)⁻¹ * F.1 x₁)
  have hbad1 : #bad1 < #G :=
    mk_union_lt_of_lt hκ_inf ((Set.finite_singleton _).lt_aleph0.trans_le hκ_inf)
      (Cardinal.mk_range_le.trans_lt hcard)
  let y₁' : G := Classical.choose (exists_not_mem_of_mk_lt hbad1)
  have hy1 : y₁' ∉ bad1 := Classical.choose_spec (exists_not_mem_of_mk_lt hbad1)
  let bad2 : Set G :=
    ({1, y₁'} : Set G) ∪
      (Set.range (fun F : F_prev => (1 : G) * (F.1 k₀)⁻¹ * F.1 x₂) ∪
       Set.range (fun F : F_prev => y₁' * (F.1 x₁)⁻¹ * F.1 x₂))
  have hbad2 : #bad2 < #G :=
    mk_union_lt_of_lt hκ_inf
      ((Set.Finite.lt_aleph0 (by simp)).trans_le hκ_inf)
      (mk_union_lt_of_lt hκ_inf (Cardinal.mk_range_le.trans_lt hcard)
        (Cardinal.mk_range_le.trans_lt hcard))
  let y₂' : G := Classical.choose (exists_not_mem_of_mk_lt hbad2)
  have hy2 : y₂' ∉ bad2 := Classical.choose_spec (exists_not_mem_of_mk_lt hbad2)
  let bad3 : Set G :=
    ({1, y₁', y₂', y₂' * y₂⁻¹ * y₁' * y₁⁻¹ * y₃} : Set G) ∪
      (Set.range (fun F : F_prev => (1 : G) * (F.1 k₀)⁻¹ * F.1 x₃) ∪
       (Set.range (fun F : F_prev => y₁' * (F.1 x₁)⁻¹ * F.1 x₃) ∪
        Set.range (fun F : F_prev => y₂' * (F.1 x₂)⁻¹ * F.1 x₃)))
  have hbad3 : #bad3 < #G :=
    mk_union_lt_of_lt hκ_inf
      ((Set.Finite.lt_aleph0 (by simp)).trans_le hκ_inf)
      (mk_union_lt_of_lt hκ_inf (Cardinal.mk_range_le.trans_lt hcard)
        (mk_union_lt_of_lt hκ_inf (Cardinal.mk_range_le.trans_lt hcard)
          (Cardinal.mk_range_le.trans_lt hcard)))
  let y₃' : G := Classical.choose (exists_not_mem_of_mk_lt hbad3)
  have hy3 : y₃' ∉ bad3 := Classical.choose_spec (exists_not_mem_of_mk_lt hbad3)
  let φ : Set (K × G) := {(k₀, 1), (x₁, y₁'), (x₂, y₂'), (x₃, y₃')}
  have hφ_fun : ∀ p ∈ φ, ∀ q ∈ φ, p.1 = q.1 → p.2 = q.2 := by
    rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) h <;>
      first | rfl | exact absurd h h01 | exact absurd h.symm h01
            | exact absurd h h02 | exact absurd h.symm h02
            | exact absurd h h03 | exact absurd h.symm h03
            | exact absurd h h12 | exact absurd h.symm h12
            | exact absurd h h13 | exact absurd h.symm h13
            | exact absurd h h23 | exact absurd h.symm h23
  have hφ_inj : ∀ p ∈ φ, ∀ q ∈ φ, p.2 = q.2 → p.1 = q.1 := by
    rintro p (rfl | rfl | rfl | rfl) q (rfl | rfl | rfl | rfl) h
    all_goals try rfl
    · exact absurd (Or.inl h.symm) hy1
    · exact absurd (Or.inl (Or.inl h.symm)) hy2
    · exact absurd (Or.inl (Or.inl h.symm)) hy3
    · exact absurd (Or.inl h) hy1
    · exact absurd (Or.inl (Or.inr h.symm)) hy2
    · exact absurd (Or.inl (Or.inr (Or.inl h.symm))) hy3
    · exact absurd (Or.inl (Or.inl h)) hy2
    · exact absurd (Or.inl (Or.inr h)) hy2
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl h.symm)))) hy3
    · exact absurd (Or.inl (Or.inl h)) hy3
    · exact absurd (Or.inl (Or.inr (Or.inl h))) hy3
    · exact absurd (Or.inl (Or.inr (Or.inr (Or.inl h)))) hy3
  have hφ_card : #φ < #G :=
    (Set.Finite.lt_aleph0 (by simp [φ])).trans_le hκ_inf
  have hφ_inter : ∀ F ∈ F_prev, ∀ g : G, {p ∈ φ | p.2 = g * F p.1}.Subsingleton := by
    intro F hF g p ⟨hp, hp_eq⟩ q ⟨hq, hq_eq⟩
    have hrel : ∀ {a b : K} {u v : G}, u = g * F a → v = g * F b →
        v = u * (F a)⁻¹ * F b := by
      intro a b u v hu hv
      rw [hu, hv]; simp only [mul_inv_cancel_right]
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
    all_goals try rfl
    · exact absurd (Or.inr ⟨⟨F, hF⟩, (hrel hp_eq hq_eq).symm⟩) hy1
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrel hp_eq hq_eq).symm⟩)) hy2
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrel hp_eq hq_eq).symm⟩)) hy3
    · exact absurd (Or.inr ⟨⟨F, hF⟩, (hrel hq_eq hp_eq).symm⟩) hy1
    · exact absurd (Or.inr (Or.inr ⟨⟨F, hF⟩, (hrel hp_eq hq_eq).symm⟩)) hy2
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrel hp_eq hq_eq).symm⟩))) hy3
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrel hq_eq hp_eq).symm⟩)) hy2
    · exact absurd (Or.inr (Or.inr ⟨⟨F, hF⟩, (hrel hq_eq hp_eq).symm⟩)) hy2
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨⟨F, hF⟩, (hrel hp_eq hq_eq).symm⟩))) hy3
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrel hq_eq hp_eq).symm⟩)) hy3
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrel hq_eq hp_eq).symm⟩))) hy3
    · exact absurd (Or.inr (Or.inr (Or.inr ⟨⟨F, hF⟩, (hrel hq_eq hp_eq).symm⟩))) hy3
  obtain ⟨Φ, hΦ_ext, hΦ_tr⟩ := exists_transversal_extension hKG hinit hne htr hcard
    hφ_fun hφ_inj hφ_card hφ_inter
  refine ⟨Φ, hΦ_ext (k₀, 1) (Or.inl rfl), ?_, hΦ_tr⟩
  rw [hΦ_ext (x₁, y₁') (Or.inr (Or.inl rfl)),
      hΦ_ext (x₂, y₂') (Or.inr (Or.inr (Or.inl rfl))),
      hΦ_ext (x₃, y₃') (Or.inr (Or.inr (Or.inr rfl)))]
  intro heq
  exact hy3 (Or.inl (Or.inr (Or.inr (Or.inr heq))))

private lemma krauz_branch4
    (hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G)
    {F_prev : Set (K ≃ G)} (hne : F_prev.Nonempty)
    (htr : GTransversal F_prev) (hcard : #F_prev < #G)
    (x₀ : K) {y₀ y₁ y₂ y₃ : G}
    (h01 : y₀ ≠ y₁) (h02 : y₀ ≠ y₂) (_h03 : y₀ ≠ y₃) (h12 : y₁ ≠ y₂) :
    ∃ Φ₁ Φ₂ : K ≃ G,
      (∃ x₁ x₂ : K, x₁ ≠ x₂ ∧
        Φ₁ x₀ = y₀ ∧ Φ₁ x₁ = y₁ ∧ Φ₁ x₂ = y₂ ∧
        Φ₂ x₀ = y₀ ∧ Φ₂ x₁ = y₂ ∧ Φ₂ x₂ ≠ y₃) ∧
      GTransversal (insert Φ₂ (insert Φ₁ F_prev)) := by
  classical
  have hκ_inf : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk G
  let badX1 : Set K :=
    {x₀} ∪ (Set.range (fun F : F_prev => F.1.symm (F.1 x₀ * y₀⁻¹ * y₁)) ∪
            Set.range (fun F : F_prev => F.1.symm (F.1 x₀ * y₀⁻¹ * y₂)))
  have hbadX1 : #badX1 < #K := by
    rw [hKG]
    exact mk_union_lt_of_lt hκ_inf ((Set.finite_singleton _).lt_aleph0.trans_le hκ_inf)
      (mk_union_lt_of_lt hκ_inf (Cardinal.mk_range_le.trans_lt hcard)
        (Cardinal.mk_range_le.trans_lt hcard))
  let x₁ : K := Classical.choose (exists_not_mem_of_mk_lt hbadX1)
  have hx1 : x₁ ∉ badX1 := Classical.choose_spec (exists_not_mem_of_mk_lt hbadX1)
  let badX2 : Set K :=
    ({x₀, x₁} : Set K) ∪
      (Set.range (fun F : F_prev => F.1.symm (F.1 x₀ * y₀⁻¹ * y₂)) ∪
       Set.range (fun F : F_prev => F.1.symm (F.1 x₁ * y₁⁻¹ * y₂)))
  have hbadX2 : #badX2 < #K := by
    rw [hKG]
    exact mk_union_lt_of_lt hκ_inf
      ((Set.Finite.lt_aleph0 (by simp)).trans_le hκ_inf)
      (mk_union_lt_of_lt hκ_inf (Cardinal.mk_range_le.trans_lt hcard)
        (Cardinal.mk_range_le.trans_lt hcard))
  let x₂ : K := Classical.choose (exists_not_mem_of_mk_lt hbadX2)
  have hx2 : x₂ ∉ badX2 := Classical.choose_spec (exists_not_mem_of_mk_lt hbadX2)
  let φ₁ : Set (K × G) := {(x₀, y₀), (x₁, y₁), (x₂, y₂)}
  have hφ₁_fun : ∀ p ∈ φ₁, ∀ q ∈ φ₁, p.1 = q.1 → p.2 = q.2 := by
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h
    all_goals try rfl
    · exact absurd (Or.inl h.symm) hx1
    · exact absurd (Or.inl (Or.inl h.symm)) hx2
    · exact absurd (Or.inl h) hx1
    · exact absurd (Or.inl (Or.inr h.symm)) hx2
    · exact absurd (Or.inl (Or.inl h)) hx2
    · exact absurd (Or.inl (Or.inr h)) hx2
  have hφ₁_inj : ∀ p ∈ φ₁, ∀ q ∈ φ₁, p.2 = q.2 → p.1 = q.1 := by
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h <;>
      first | rfl | exact absurd h h01 | exact absurd h.symm h01
            | exact absurd h h02 | exact absurd h.symm h02
            | exact absurd h h12 | exact absurd h.symm h12
  have hφ₁_card : #φ₁ < #G := (Set.Finite.lt_aleph0 (by simp [φ₁])).trans_le hκ_inf
  have hφ₁_inter : ∀ F ∈ F_prev, ∀ g : G, {p ∈ φ₁ | p.2 = g * F p.1}.Subsingleton := by
    intro F hF g p ⟨hp, hp_eq⟩ q ⟨hq, hq_eq⟩
    have hrel : ∀ {a b : K} {u v : G}, u = g * F a → v = g * F b →
        F.symm (F a * u⁻¹ * v) = b := by
      intro a b u v hu hv
      apply F.injective
      rw [Equiv.apply_symm_apply, hu, hv]
      simp only [mul_inv_rev, inv_mul_cancel_left, mul_inv_cancel_left]
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals try rfl
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, hrel hp_eq hq_eq⟩)) hx1
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, hrel hp_eq hq_eq⟩)) hx2
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, hrel hq_eq hp_eq⟩)) hx1
    · exact absurd (Or.inr (Or.inr ⟨⟨F, hF⟩, hrel hp_eq hq_eq⟩)) hx2
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, hrel hq_eq hp_eq⟩)) hx2
    · exact absurd (Or.inr (Or.inr ⟨⟨F, hF⟩, hrel hq_eq hp_eq⟩)) hx2
  obtain ⟨Φ₁, hΦ₁_ext, hΦ₁_tr⟩ := exists_transversal_extension hKG hinit hne htr hcard
    hφ₁_fun hφ₁_inj hφ₁_card hφ₁_inter
  let F_prev1 : Set (K ≃ G) := insert Φ₁ F_prev
  have hcard1 : #F_prev1 < #G :=
    (Cardinal.mk_insert_le).trans_lt
      (Cardinal.add_lt_of_lt hκ_inf hcard (lt_of_lt_of_le (by norm_num) hκ_inf))
  let badY3 : Set G :=
    ({y₀, y₂, y₃} : Set G) ∪
      (Set.range (fun F : F_prev1 => y₀ * (F.1 x₀)⁻¹ * F.1 x₂) ∪
       Set.range (fun F : F_prev1 => y₂ * (F.1 x₁)⁻¹ * F.1 x₂))
  have hbadY3 : #badY3 < #G :=
    mk_union_lt_of_lt hκ_inf
      ((Set.Finite.lt_aleph0 (by simp)).trans_le hκ_inf)
      (mk_union_lt_of_lt hκ_inf (Cardinal.mk_range_le.trans_lt hcard1)
        (Cardinal.mk_range_le.trans_lt hcard1))
  let y₃' : G := Classical.choose (exists_not_mem_of_mk_lt hbadY3)
  have hy3' : y₃' ∉ badY3 := Classical.choose_spec (exists_not_mem_of_mk_lt hbadY3)
  let φ₂ : Set (K × G) := {(x₀, y₀), (x₁, y₂), (x₂, y₃')}
  have hφ₂_fun : ∀ p ∈ φ₂, ∀ q ∈ φ₂, p.1 = q.1 → p.2 = q.2 := by
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h
    all_goals try rfl
    · exact absurd (Or.inl h.symm) hx1
    · exact absurd (Or.inl (Or.inl h.symm)) hx2
    · exact absurd (Or.inl h) hx1
    · exact absurd (Or.inl (Or.inr h.symm)) hx2
    · exact absurd (Or.inl (Or.inl h)) hx2
    · exact absurd (Or.inl (Or.inr h)) hx2
  have hφ₂_inj : ∀ p ∈ φ₂, ∀ q ∈ φ₂, p.2 = q.2 → p.1 = q.1 := by
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) h
    all_goals try rfl
    · exact absurd h h02
    · exact absurd (Or.inl (Or.inl h.symm)) hy3'
    · exact absurd h.symm h02
    · exact absurd (Or.inl (Or.inr (Or.inl h.symm))) hy3'
    · exact absurd (Or.inl (Or.inl h)) hy3'
    · exact absurd (Or.inl (Or.inr (Or.inl h))) hy3'
  have hφ₂_card : #φ₂ < #G := (Set.Finite.lt_aleph0 (by simp [φ₂])).trans_le hκ_inf
  have hφ₂_inter : ∀ F ∈ F_prev1, ∀ g : G, {p ∈ φ₂ | p.2 = g * F p.1}.Subsingleton := by
    intro F hF g p ⟨hp, hp_eq⟩ q ⟨hq, hq_eq⟩
    have hrelY : ∀ {a b : K} {u v : G}, u = g * F a → v = g * F b →
        v = u * (F a)⁻¹ * F b := by
      intro a b u v hu hv
      rw [hu, hv]; simp only [mul_inv_cancel_right]
    have hrelX : ∀ {a b : K} {u v : G}, u = g * F a → v = g * F b →
        F.symm (F a * u⁻¹ * v) = b := by
      intro a b u v hu hv
      apply F.injective
      rw [Equiv.apply_symm_apply, hu, hv]
      simp only [mul_inv_rev, inv_mul_cancel_left, mul_inv_cancel_left]
    have h01' : ¬ (y₀ = g * F x₀ ∧ y₂ = g * F x₁) := by
      rintro ⟨h0, h1⟩
      rcases hF with rfl | hF
      · have hΦ₁x0 : F x₀ = y₀ := hΦ₁_ext (x₀, y₀) (Or.inl rfl)
        have hΦ₁x1 : F x₁ = y₁ := hΦ₁_ext (x₁, y₁) (Or.inr (Or.inl rfl))
        rw [hΦ₁x0] at h0
        have hg : g = 1 := by
          have := congrArg (· * y₀⁻¹) h0
          simpa only [mul_inv_cancel, mul_inv_cancel_right] using this.symm
        rw [hg, one_mul, hΦ₁x1] at h1
        exact h12 h1.symm
      · exact hx1 (Or.inr (Or.inr ⟨⟨F, hF⟩, hrelX h0 h1⟩))
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals try rfl
    · exact absurd ⟨hp_eq, hq_eq⟩ h01'
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrelY hp_eq hq_eq).symm⟩)) hy3'
    · exact absurd ⟨hq_eq, hp_eq⟩ h01'
    · exact absurd (Or.inr (Or.inr ⟨⟨F, hF⟩, (hrelY hp_eq hq_eq).symm⟩)) hy3'
    · exact absurd (Or.inr (Or.inl ⟨⟨F, hF⟩, (hrelY hq_eq hp_eq).symm⟩)) hy3'
    · exact absurd (Or.inr (Or.inr ⟨⟨F, hF⟩, (hrelY hq_eq hp_eq).symm⟩)) hy3'
  obtain ⟨Φ₂, hΦ₂_ext, hΦ₂_tr⟩ := exists_transversal_extension hKG hinit
    ⟨Φ₁, Or.inl rfl⟩ hΦ₁_tr hcard1 hφ₂_fun hφ₂_inj hφ₂_card hφ₂_inter
  refine ⟨Φ₁, Φ₂, ⟨x₁, x₂, fun h => hx2 (Or.inl (Or.inr h.symm)),
    hΦ₁_ext (x₀, y₀) (Or.inl rfl),
    hΦ₁_ext (x₁, y₁) (Or.inr (Or.inl rfl)),
    hΦ₁_ext (x₂, y₂) (Or.inr (Or.inr rfl)),
    hΦ₂_ext (x₀, y₀) (Or.inl rfl),
    hΦ₂_ext (x₁, y₂) (Or.inr (Or.inl rfl)), ?_⟩, hΦ₂_tr⟩
  rw [hΦ₂_ext (x₂, y₃') (Or.inr (Or.inr rfl))]
  intro heq
  exact hy3' (Or.inl (Or.inr (Or.inr heq)))

/-- Lemma 12.2.16: There exists a `G`-transversal family `ℱ` of bijections `K ≃ G` satisfying:
- `(2)` every two points with distinct coordinates lie on `g • Φ` for some `g : G` and `Φ ∈ ℱ`;
- `(3)` for every triple `((x₁, y₁), (x₂, y₂), (x₃, y₃))` with `k₀, x₁, x₂, x₃` pairwise distinct,
  there exists `Φ ∈ ℱ` with `Φ k₀ = 1` and `Φ x₃ ≠ Φ x₂ * y₂⁻¹ * Φ x₁ * y₁⁻¹ * y₃`;
- `(4)` for every `(x₀, y₀, y₁, y₂, y₃)` with `y₀ ∉ {y₁, y₂, y₃}` and `y₁ ≠ y₂ ∧ y₂ ≠ y₃`,
  there exist `Φ₁, Φ₂ ∈ ℱ` and distinct `x₁, x₂ : K` such that
  `Φ₁ x₀ = y₀`, `Φ₁ x₁ = y₁`, `Φ₁ x₂ = y₂`, `Φ₂ x₀ = y₀`, `Φ₂ x₁ = y₂`, and `Φ₂ x₂ ≠ y₃`. -/
theorem exists_krauz_family
    (hKG : #K = #G) (hinit : ∀ a : K, #{b : K | b < a} < #G) (k₀ : K) :
    ∃ ℱ : Set (K ≃ G),
      GTransversal ℱ ∧
      (∀ x₁ x₂ : K, x₁ ≠ x₂ → ∀ y₁ y₂ : G, y₁ ≠ y₂ →
        ∃ Φ ∈ ℱ, ∃ g : G, g * Φ x₁ = y₁ ∧ g * Φ x₂ = y₂) ∧
      (∀ x₁ x₂ x₃ : K, k₀ ≠ x₁ → k₀ ≠ x₂ → k₀ ≠ x₃ → x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
        ∀ y₁ y₂ y₃ : G, ∃ Φ ∈ ℱ,
          Φ k₀ = 1 ∧ Φ x₃ ≠ Φ x₂ * y₂⁻¹ * Φ x₁ * y₁⁻¹ * y₃) ∧
      (∀ x₀ : K, ∀ y₀ y₁ y₂ y₃ : G,
        y₀ ≠ y₁ → y₀ ≠ y₂ → y₀ ≠ y₃ → y₁ ≠ y₂ → y₂ ≠ y₃ →
        ∃ Φ₁ ∈ ℱ, ∃ Φ₂ ∈ ℱ, ∃ x₁ x₂ : K, x₁ ≠ x₂ ∧
          Φ₁ x₀ = y₀ ∧ Φ₁ x₁ = y₁ ∧ Φ₁ x₂ = y₂ ∧
          Φ₂ x₀ = y₀ ∧ Φ₂ x₁ = y₂ ∧ Φ₂ x₂ ≠ y₃) := by
  classical
  have hκ_inf : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk G
  obtain ⟨eKG⟩ := Cardinal.eq.mp hKG
  have h3K : #(Fin 3 × K) = #K := by
    rw [Cardinal.mk_prod, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
      Cardinal.lift_uzero, hKG]
    exact Cardinal.mul_eq_right hκ_inf (le_trans (by norm_num) hκ_inf) (by norm_num)
  obtain ⟨e3⟩ := Cardinal.eq.mp h3K.symm
  let Ω₂ : Set K := {α | (e3 α).1 = 0}
  let Ω₃ : Set K := {α | (e3 α).1 = 1}
  let Ω₄ : Set K := {α | (e3 α).1 = 2}
  have hΩ_card : ∀ i : Fin 3, #({α : K | (e3 α).1 = i} : Set K) = #G := by
    intro i
    let eqv : {α : K | (e3 α).1 = i} ≃ K :=
      { toFun := fun ⟨α, _⟩ => (e3 α).2
        invFun := fun k => ⟨e3.symm (i, k), by simp⟩
        left_inv := fun ⟨α, hα⟩ => by
          ext; change e3.symm (i, (e3 α).2) = α
          rw [← hα]; exact e3.symm_apply_apply α
        right_inv := fun k => by simp }
    rw [Cardinal.mk_congr eqv, hKG]
  have hT2 : #(K × K × G × G) = #G :=
    mk_prod_eq_of_eq hKG (mk_prod_eq_of_eq hKG (mk_prod_eq_of_eq rfl rfl))
  have hT3 : #(K × K × K × G × G × G) = #G :=
    mk_prod_eq_of_eq hKG (mk_prod_eq_of_eq hKG (mk_prod_eq_of_eq hKG
      (mk_prod_eq_of_eq rfl (mk_prod_eq_of_eq rfl rfl))))
  have hT4 : #(K × G × G × G × G) = #G :=
    mk_prod_eq_of_eq hKG (mk_prod_eq_of_eq rfl (mk_prod_eq_of_eq rfl (mk_prod_eq_of_eq rfl rfl)))
  obtain ⟨e2⟩ := Cardinal.eq.mp ((hΩ_card 0).trans hT2.symm)
  obtain ⟨e3'⟩ := Cardinal.eq.mp ((hΩ_card 1).trans hT3.symm)
  obtain ⟨e4⟩ := Cardinal.eq.mp ((hΩ_card 2).trans hT4.symm)
  have hprev_card : ∀ (α : K) (prev : ∀ β < α, (K ≃ G) × (K ≃ G)),
      #((insert eKG (⋃ b : {β : K // β < α}, ({(prev b.1 b.2).1, (prev b.1 b.2).2} : Set (K ≃ G))) :
        Set (K ≃ G))) < #G := by
    intro α prev
    apply (Cardinal.mk_insert_le).trans_lt
    apply Cardinal.add_lt_of_lt hκ_inf _ (lt_of_lt_of_le (by norm_num) hκ_inf)
    calc #(⋃ b : {β : K // β < α}, ({(prev b.1 b.2).1, (prev b.1 b.2).2} : Set (K ≃ G)))
        ≤ Cardinal.sum (fun b : {β : K // β < α} =>
            #({(prev b.1 b.2).1, (prev b.1 b.2).2} : Set (K ≃ G))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : {β : K // β < α} => (2 : Cardinal.{u})) :=
          Cardinal.sum_le_sum _ _ (fun b => by
            calc #({(prev b.1 b.2).1, (prev b.1 b.2).2} : Set (K ≃ G))
                ≤ #({(prev b.1 b.2).2} : Set (K ≃ G)) + 1 := Cardinal.mk_insert_le
              _ = 1 + 1 := by simp
              _ = 2 := by norm_num)
      _ = #{β : K // β < α} * 2 := by
          rw [Cardinal.sum_const, Cardinal.lift_ofNat, Cardinal.lift_id]
      _ < #G := Cardinal.mul_lt_of_lt hκ_inf (hinit α) (lt_of_lt_of_le (by norm_num) hκ_inf)
  let step : ∀ (α : K), (∀ β < α, (K ≃ G) × (K ≃ G)) → (K ≃ G) × (K ≃ G) := fun α prev =>
    let F_prev : Set (K ≃ G) :=
      insert eKG (⋃ b : {β : K // β < α}, {(prev b.1 b.2).1, (prev b.1 b.2).2})
    if htr : GTransversal F_prev then
      have hne : F_prev.Nonempty := ⟨eKG, Or.inl rfl⟩
      have hcard : #F_prev < #G := hprev_card α prev
      if h2 : α ∈ Ω₂ then
        let t := e2 ⟨α, h2⟩
        if hcond : t.1 ≠ t.2.1 ∧ t.2.2.1 ≠ t.2.2.2 ∧
            ¬ ∃ F ∈ F_prev, ∃ g : G, g * F t.1 = t.2.2.1 ∧ g * F t.2.1 = t.2.2.2 then
          let Φ :=
            Classical.choose (krauz_branch2 hKG hinit hne htr hcard hcond.1 hcond.2.1 hcond.2.2)
          (Φ, Φ)
        else (eKG, eKG)
      else if h3 : α ∈ Ω₃ then
        let t := e3' ⟨α, h3⟩
        if hcond : k₀ ≠ t.1 ∧ k₀ ≠ t.2.1 ∧ k₀ ≠ t.2.2.1 ∧
            t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.1 then
          let Φ := Classical.choose (krauz_branch3 hKG hinit hne htr hcard
            hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2.1 hcond.2.2.2.2.2
            t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)
          (Φ, Φ)
        else (eKG, eKG)
      else if h4 : α ∈ Ω₄ then
        let t := e4 ⟨α, h4⟩
        if hcond : t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2.1 ∧ t.2.1 ≠ t.2.2.2.2 ∧
            t.2.2.1 ≠ t.2.2.2.1 ∧ t.2.2.2.1 ≠ t.2.2.2.2 then
          let h := krauz_branch4 hKG hinit hne htr hcard t.1
            hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
          (Classical.choose h, Classical.choose (Classical.choose_spec h))
        else (eKG, eKG)
      else (eKG, eKG)
    else (eKG, eKG)
  let seq : K → (K ≃ G) × (K ≃ G) := wellFounded_lt.fix step
  have hseq_eq : ∀ α : K, seq α = step α (fun β _ => seq β) :=
    fun α => wellFounded_lt.fix_eq step α
  let F_lt : K → Set (K ≃ G) := fun α =>
    insert eKG (⋃ b : {β : K // β < α}, {(seq b.1).1, (seq b.1).2})
  let F_le : K → Set (K ≃ G) := fun α =>
    insert eKG (⋃ b : {β : K // β ≤ α}, {(seq b.1).1, (seq b.1).2})
  have htr_le : ∀ α : K, GTransversal (F_le α) := by
    intro α
    induction α using (wellFounded_lt (α := K)).induction with
    | h α ih =>
      have htr_lt : GTransversal (F_lt α) := by
        intro F₁ hF₁ F₂ hF₂ hne g
        rcases hF₁ with rfl | hF₁ <;> rcases hF₂ with rfl | hF₂
        · exact absurd rfl hne
        · rw [Set.mem_iUnion] at hF₂
          obtain ⟨⟨β, hβ⟩, hmem₂⟩ := hF₂
          exact ih β hβ F₁ (Or.inl rfl) F₂
            (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, le_rfl⟩, hmem₂⟩)) hne g
        · rw [Set.mem_iUnion] at hF₁
          obtain ⟨⟨β, hβ⟩, hmem₁⟩ := hF₁
          exact ih β hβ F₁ (Or.inr (Set.mem_iUnion.mpr ⟨⟨β, le_rfl⟩, hmem₁⟩))
            F₂ (Or.inl rfl) hne g
        · rw [Set.mem_iUnion] at hF₁ hF₂
          obtain ⟨⟨β₁, hβ₁⟩, hmem₁⟩ := hF₁
          obtain ⟨⟨β₂, hβ₂⟩, hmem₂⟩ := hF₂
          let γ := max β₁ β₂
          have hγ : γ < α := max_lt hβ₁ hβ₂
          exact ih γ hγ F₁
            (Or.inr (Set.mem_iUnion.mpr ⟨⟨β₁, le_max_left _ _⟩, hmem₁⟩)) F₂
            (Or.inr (Set.mem_iUnion.mpr ⟨⟨β₂, le_max_right _ _⟩, hmem₂⟩)) hne g
      have hF_le_eq : F_le α = insert (seq α).2 (insert (seq α).1 (F_lt α)) := by
        ext F
        simp only [F_le, F_lt, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨⟨β, hβ⟩, rfl | rfl⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rcases eq_or_lt_of_le hβ with rfl | hlt
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr ⟨⟨β, hlt⟩, Or.inl rfl⟩))
          · rcases eq_or_lt_of_le hβ with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr ⟨⟨β, hlt⟩, Or.inr rfl⟩))
        · rintro (rfl | rfl | rfl | ⟨⟨β, hlt⟩, hmem⟩)
          · exact Or.inr ⟨⟨α, le_rfl⟩, Or.inr rfl⟩
          · exact Or.inr ⟨⟨α, le_rfl⟩, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨β, hlt.le⟩, hmem⟩
      rw [hF_le_eq, hseq_eq α]
      generalize hstep : step α (fun β _ => seq β) = res
      dsimp only [step] at hstep
      rw [dite_eq_left htr_lt] at hstep
      have htr_idem : GTransversal (insert eKG (insert eKG (F_lt α))) := by
        rw [Set.insert_idem, Set.insert_eq_of_mem (Or.inl rfl)]; exact htr_lt
      by_cases h2 : α ∈ Ω₂
      · rw [dite_eq_left h2] at hstep
        by_cases hcond : (e2 ⟨α, h2⟩).1 ≠ (e2 ⟨α, h2⟩).2.1 ∧
            (e2 ⟨α, h2⟩).2.2.1 ≠ (e2 ⟨α, h2⟩).2.2.2 ∧
            ¬ ∃ F ∈ F_lt α, ∃ g : G, g * F (e2 ⟨α, h2⟩).1 = (e2 ⟨α, h2⟩).2.2.1 ∧
              g * F (e2 ⟨α, h2⟩).2.1 = (e2 ⟨α, h2⟩).2.2.2
        · rw [dite_eq_left hcond] at hstep
          rw [← hstep]; dsimp only; rw [Set.insert_idem]
          exact (Classical.choose_spec (krauz_branch2 hKG hinit ⟨eKG, Or.inl rfl⟩ htr_lt
            (hprev_card α (fun β _ => seq β)) hcond.1 hcond.2.1 hcond.2.2)).2.2
        · rw [dite_eq_right hcond] at hstep
          rw [← hstep]; exact htr_idem
      · rw [dite_eq_right h2] at hstep
        by_cases h3 : α ∈ Ω₃
        · rw [dite_eq_left h3] at hstep
          by_cases hcond : k₀ ≠ (e3' ⟨α, h3⟩).1 ∧ k₀ ≠ (e3' ⟨α, h3⟩).2.1 ∧
              k₀ ≠ (e3' ⟨α, h3⟩).2.2.1 ∧ (e3' ⟨α, h3⟩).1 ≠ (e3' ⟨α, h3⟩).2.1 ∧
              (e3' ⟨α, h3⟩).1 ≠ (e3' ⟨α, h3⟩).2.2.1 ∧ (e3' ⟨α, h3⟩).2.1 ≠ (e3' ⟨α, h3⟩).2.2.1
          · rw [dite_eq_left hcond] at hstep
            rw [← hstep]; dsimp only; rw [Set.insert_idem]
            exact (Classical.choose_spec (krauz_branch3 hKG hinit ⟨eKG, Or.inl rfl⟩ htr_lt
              (hprev_card α (fun β _ => seq β)) hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
              hcond.2.2.2.2.1 hcond.2.2.2.2.2
              (e3' ⟨α, h3⟩).2.2.2.1 (e3' ⟨α, h3⟩).2.2.2.2.1 (e3' ⟨α, h3⟩).2.2.2.2.2)).2.2
          · rw [dite_eq_right hcond] at hstep
            rw [← hstep]; exact htr_idem
        · rw [dite_eq_right h3] at hstep
          by_cases h4 : α ∈ Ω₄
          · rw [dite_eq_left h4] at hstep
            by_cases hcond : (e4 ⟨α, h4⟩).2.1 ≠ (e4 ⟨α, h4⟩).2.2.1 ∧
                (e4 ⟨α, h4⟩).2.1 ≠ (e4 ⟨α, h4⟩).2.2.2.1 ∧
                (e4 ⟨α, h4⟩).2.1 ≠ (e4 ⟨α, h4⟩).2.2.2.2 ∧
                (e4 ⟨α, h4⟩).2.2.1 ≠ (e4 ⟨α, h4⟩).2.2.2.1 ∧
                (e4 ⟨α, h4⟩).2.2.2.1 ≠ (e4 ⟨α, h4⟩).2.2.2.2
            · rw [dite_eq_left hcond] at hstep
              rw [← hstep]; dsimp only
              exact (Classical.choose_spec (Classical.choose_spec
                (krauz_branch4 hKG hinit ⟨eKG, Or.inl rfl⟩ htr_lt
                  (hprev_card α (fun β _ => seq β)) (e4 ⟨α, h4⟩).1
                  hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1))).2
            · rw [dite_eq_right hcond] at hstep
              rw [← hstep]; exact htr_idem
          · rw [dite_eq_right h4] at hstep
            rw [← hstep]; exact htr_idem
  let ℱ : Set (K ≃ G) := insert eKG (⋃ α : K, {(seq α).1, (seq α).2})
  have hℱ_tr : GTransversal ℱ := by
    intro F₁ hF₁ F₂ hF₂ hne g
    rcases hF₁ with rfl | hF₁ <;> rcases hF₂ with rfl | hF₂
    · exact absurd rfl hne
    · rw [Set.mem_iUnion] at hF₂
      obtain ⟨α, hmem₂⟩ := hF₂
      exact htr_le α F₁ (Or.inl rfl) F₂
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨α, le_rfl⟩, hmem₂⟩)) hne g
    · rw [Set.mem_iUnion] at hF₁
      obtain ⟨α, hmem₁⟩ := hF₁
      exact htr_le α F₁ (Or.inr (Set.mem_iUnion.mpr ⟨⟨α, le_rfl⟩, hmem₁⟩))
        F₂ (Or.inl rfl) hne g
    · rw [Set.mem_iUnion] at hF₁ hF₂
      obtain ⟨α₁, hmem₁⟩ := hF₁
      obtain ⟨α₂, hmem₂⟩ := hF₂
      exact htr_le (max α₁ α₂) F₁
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨α₁, le_max_left _ _⟩, hmem₁⟩)) F₂
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨α₂, le_max_right _ _⟩, hmem₂⟩)) hne g
  have htr_lt_all : ∀ α : K, GTransversal (F_lt α) := fun α F₁ h1 F₂ h2 hne g => by
    have hsub : F_lt α ⊆ F_le α := by
      rintro F (rfl | hF)
      · exact Or.inl rfl
      · rw [Set.mem_iUnion] at hF
        obtain ⟨⟨β, hβ⟩, hmem⟩ := hF
        exact Or.inr (Set.mem_iUnion.mpr ⟨⟨β, hβ.le⟩, hmem⟩)
    exact htr_le α F₁ (hsub h1) F₂ (hsub h2) hne g
  have hF_lt_sub : ∀ α : K, F_lt α ⊆ ℱ := by
    rintro α F (rfl | hF)
    · exact Or.inl rfl
    · rw [Set.mem_iUnion] at hF
      obtain ⟨⟨β, _⟩, hmem⟩ := hF
      exact Or.inr (Set.mem_iUnion.mpr ⟨β, hmem⟩)
  refine ⟨ℱ, hℱ_tr, ?_, ?_, ?_⟩
  · -- Property (2)
    intro x₁ x₂ hx y₁ y₂ hy
    let α := (e2.symm (x₁, x₂, y₁, y₂)).1
    have hα : α ∈ Ω₂ := (e2.symm (x₁, x₂, y₁, y₂)).2
    have he2α : e2 ⟨α, hα⟩ = (x₁, x₂, y₁, y₂) := e2.apply_symm_apply _
    by_cases hex : ∃ F ∈ F_lt α, ∃ g : G, g * F x₁ = y₁ ∧ g * F x₂ = y₂
    · obtain ⟨F, hF, g, h1, h2⟩ := hex
      exact ⟨F, hF_lt_sub α hF, g, h1, h2⟩
    · have hspec := Classical.choose_spec (krauz_branch2 hKG hinit ⟨eKG, Or.inl rfl⟩
        (htr_lt_all α) (hprev_card α (fun β _ => seq β)) hx hy hex)
      refine ⟨(seq α).1, Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inl rfl⟩), 1, ?_, ?_⟩
      · rw [one_mul, hseq_eq α]; dsimp only [step]
        rw [dite_eq_left (htr_lt_all α), dite_eq_left hα, he2α]
        dsimp only; rw [dite_eq_left ⟨hx, hy, hex⟩]
        exact hspec.1
      · rw [one_mul, hseq_eq α]; dsimp only [step]
        rw [dite_eq_left (htr_lt_all α), dite_eq_left hα, he2α]
        dsimp only; rw [dite_eq_left ⟨hx, hy, hex⟩]
        exact hspec.2.1
  · -- Property (3)
    intro x₁ x₂ x₃ h01 h02 h03 h12 h13 h23 y₁ y₂ y₃
    let α := (e3'.symm (x₁, x₂, x₃, y₁, y₂, y₃)).1
    have hα : α ∈ Ω₃ := (e3'.symm (x₁, x₂, x₃, y₁, y₂, y₃)).2
    have he3α : e3' ⟨α, hα⟩ = (x₁, x₂, x₃, y₁, y₂, y₃) := e3'.apply_symm_apply _
    have hnot2 : α ∉ Ω₂ := fun h2 => absurd (h2.symm.trans hα) (by decide)
    have hspec := Classical.choose_spec (krauz_branch3 hKG hinit ⟨eKG, Or.inl rfl⟩
      (htr_lt_all α) (hprev_card α (fun β _ => seq β)) h01 h02 h03 h12 h13 h23 y₁ y₂ y₃)
    refine ⟨(seq α).1, Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inl rfl⟩), ?_⟩
    rw [hseq_eq α]; dsimp only [step]
    rw [dite_eq_left (htr_lt_all α), dite_eq_right hnot2, dite_eq_left hα, he3α]
    dsimp only; rw [dite_eq_left ⟨h01, h02, h03, h12, h13, h23⟩]
    exact ⟨hspec.1, hspec.2.1⟩
  · -- Property (4)
    intro x₀ y₀ y₁ y₂ y₃ h01 h02 h03 h12 h23
    let α := (e4.symm (x₀, y₀, y₁, y₂, y₃)).1
    have hα : α ∈ Ω₄ := (e4.symm (x₀, y₀, y₁, y₂, y₃)).2
    have he4α : e4 ⟨α, hα⟩ = (x₀, y₀, y₁, y₂, y₃) := e4.apply_symm_apply _
    have hnot2 : α ∉ Ω₂ := fun h2 => absurd (h2.symm.trans hα) (by decide)
    have hnot3 : α ∉ Ω₃ := fun h3 => absurd (h3.symm.trans hα) (by decide)
    have hspec := Classical.choose_spec (Classical.choose_spec (krauz_branch4 hKG hinit
      ⟨eKG, Or.inl rfl⟩ (htr_lt_all α) (hprev_card α (fun β _ => seq β)) x₀ h01 h02 h03 h12))
    refine ⟨(seq α).1, Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inl rfl⟩),
      (seq α).2, Or.inr (Set.mem_iUnion.mpr ⟨α, Or.inr rfl⟩), ?_⟩
    rw [hseq_eq α]; dsimp only [step]
    rw [dite_eq_left (htr_lt_all α), dite_eq_right hnot2, dite_eq_right hnot3,
      dite_eq_left hα, he4α]
    dsimp only; rw [dite_eq_left ⟨h01, h02, h03, h12, h23⟩]
    exact hspec.1

end KrauzSetup

/-- Theorem 12.2.13 (Krauz): For every infinite group `G`, there exists a Playfair plane `X`
of cardinality `#G` such that `Dil(X) = Tra(X)` and `Tra(X) ≃* G`. -/
theorem exists_playfair_plane_dil_eq_tra_iso (G : Type u) [Group G] [Infinite G] :
    ∃ (X : Type u) (_ : Liner X),
      #X = #G ∧ IsPlayfair X ∧ IsPlaneLiner X ∧
      (∀ A : LinerEquiv X X, IsDilation A ↔ IsTranslation A) ∧
      ∃ (hPA : IsProaffine X) (hReg : IsRegular X)
        (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)),
        Nonempty (G ≃* traSubgroup hPA hReg hrk) := by
  classical
  obtain ⟨K, _, _, hKG, hinit⟩ := exists_initial_wellOrder G
  have hκ_inf : ℵ₀ ≤ #G := Cardinal.aleph0_le_mk G
  obtain ⟨eKG⟩ := Cardinal.eq.mp hKG
  let k₀ : K := eKG.symm 1
  obtain ⟨ℱ, hℱ_tr, hℱ_2, hℱ_3, hℱ_4⟩ := exists_krauz_family hKG hinit k₀
  -- Define the three types of lines on `K × G`.
  let vert : K → Set (K × G) := fun a => {p | p.1 = a}
  let horiz : G → Set (K × G) := fun g => {p | p.2 = g}
  let gline : G → (K ≃ G) → Set (K × G) := fun g F => {p | p.2 = g * F p.1}
  let ℒ : Set (Set (K × G)) :=
    {S | (∃ a : K, S = vert a) ∨ (∃ g : G, S = horiz g) ∨ (∃ g : G, ∃ F ∈ ℱ, S = gline g F)}
  have hK_inf : Infinite K := Infinite.of_surjective eKG eKG.surjective
  -- Axiom (L1): every two distinct points lie on a unique line in `ℒ`.
  have hL1 : ∀ p q : K × G, p ≠ q → ∃! S : Set (K × G), S ∈ ℒ ∧ p ∈ S ∧ q ∈ S := by
    intro p q hpq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      refine ⟨vert p.1, ⟨Or.inl ⟨p.1, rfl⟩, rfl, h1.symm⟩, ?_⟩
      rintro S ⟨(⟨a, rfl⟩ | ⟨g, rfl⟩ | ⟨g, F, _, rfl⟩), hp, hq⟩
      · exact congrArg vert hp.symm
      · exact absurd (hp.trans hq.symm) h2
      · exact absurd (hp.trans (by rw [h1]; exact hq.symm)) h2
    · by_cases h2 : p.2 = q.2
      · refine ⟨horiz p.2, ⟨Or.inr (Or.inl ⟨p.2, rfl⟩), rfl, h2.symm⟩, ?_⟩
        rintro S ⟨(⟨a, rfl⟩ | ⟨g, rfl⟩ | ⟨g, F, _, rfl⟩), hp, hq⟩
        · exact absurd (hp.trans hq.symm) h1
        · exact congrArg horiz hp.symm
        · have : F p.1 = F q.1 := mul_left_cancel (hp.symm.trans (h2.trans hq))
          exact absurd (F.injective this) h1
      · obtain ⟨F, hF, g, hpF, hqF⟩ := hℱ_2 p.1 q.1 h1 p.2 q.2 h2
        refine ⟨gline g F, ⟨Or.inr (Or.inr ⟨g, F, hF, rfl⟩), hpF.symm, hqF.symm⟩, ?_⟩
        rintro S ⟨(⟨a, rfl⟩ | ⟨h, rfl⟩ | ⟨g', F', hF', rfl⟩), hp, hq⟩
        · exact absurd (hp.trans hq.symm) h1
        · exact absurd (hp.trans hq.symm) h2
        · have hFF' : F' = F := by
            by_contra hne
            obtain ⟨x₀, _, huniq⟩ := hℱ_tr F' hF' F hF hne (g'⁻¹ * g)
            have hpx : p.1 = x₀ := huniq p.1 (by
              have := congrArg (g'⁻¹ * ·) (hp.symm.trans hpF.symm)
              simpa only [mul_assoc, inv_mul_cancel_left] using this)
            have hqx : q.1 = x₀ := huniq q.1 (by
              have := congrArg (g'⁻¹ * ·) (hq.symm.trans hqF.symm)
              simpa only [mul_assoc, inv_mul_cancel_left] using this)
            exact h1 (hpx.trans hqx.symm)
          subst hFF'
          have hgg' : g' = g := mul_right_cancel (hp.symm.trans hpF.symm)
          rw [hgg']
  -- Axiom (L2): every line in `ℒ` contains at least two distinct points.
  have hL2 : ∀ S ∈ ℒ, ∃ p q : K × G, p ≠ q ∧ p ∈ S ∧ q ∈ S := by
    rintro S (⟨a, rfl⟩ | ⟨g, rfl⟩ | ⟨g, F, _, rfl⟩)
    · obtain ⟨y₁, hy⟩ := exists_ne (1 : G)
      exact ⟨(a, 1), (a, y₁), fun h => hy.symm (congrArg Prod.snd h), rfl, rfl⟩
    · obtain ⟨x₁, hx⟩ := exists_ne k₀
      exact ⟨(k₀, g), (x₁, g), fun h => hx.symm (congrArg Prod.fst h), rfl, rfl⟩
    · obtain ⟨x₁, hx⟩ := exists_ne k₀
      exact ⟨(k₀, g * F k₀), (x₁, g * F x₁), fun h => hx.symm (congrArg Prod.fst h), rfl, rfl⟩
  let : Liner (K × G) := ofLineFamily ℒ hL1 hL2
  have hIsLine : ∀ S : Set (K × G), IsLine S ↔ S ∈ ℒ := ofLineFamily_isLine_iff ℒ hL1 hL2
  have hLineEq : ∀ {S}, S ∈ ℒ → ∀ {p q}, p ∈ S → q ∈ S → p ≠ q → line p q = S := by
    intro S hS p q hp hq hpq
    exact ofLineFamily_line_eq ℒ hL1 hL2 hS hp hq hpq
  -- Cardinality `#(K × G) = #G`.
  have hX_card : #(K × G) = #G := mk_prod_eq_of_eq hKG rfl
  -- Every line has cardinality `#G`, so `K × G` is 3-long.
  have hLine_card : ∀ S : Set (K × G), IsLine S → #S = #G := by
    intro S hS
    rcases (hIsLine S).mp hS with ⟨a, rfl⟩ | ⟨g, rfl⟩ | ⟨g, F, _, rfl⟩
    · let eqv : vert a ≃ G :=
        { toFun := fun p => p.1.2, invFun := fun y => ⟨(a, y), rfl⟩,
          left_inv := fun ⟨⟨x, y⟩, hx⟩ => by subst hx; rfl, right_inv := fun _ => rfl }
      exact Cardinal.mk_congr eqv
    · let eqv : horiz g ≃ K :=
        { toFun := fun p => p.1.1, invFun := fun x => ⟨(x, g), rfl⟩,
          left_inv := fun ⟨⟨x, y⟩, hy⟩ => by subst hy; rfl, right_inv := fun _ => rfl }
      exact (Cardinal.mk_congr eqv).trans hKG
    · let eqv : gline g F ≃ K :=
        { toFun := fun p => p.1.1, invFun := fun x => ⟨(x, g * F x), rfl⟩,
          left_inv := fun ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Prod.ext rfl hy.symm),
          right_inv := fun _ => rfl }
      exact (Cardinal.mk_congr eqv).trans hKG
  have hLong3 : IsLong (K × G) 3 := fun S hS => by
    rw [hLine_card S hS]; exact le_trans (by norm_num) hκ_inf
  -- `rank Set.univ > 2`.
  have hrk_gt2 : (2 : Cardinal.{u}) < rank (Set.univ : Set (K × G)) := by
    obtain ⟨k₁, hk₁⟩ := exists_ne k₀
    have hL : IsLine (vert k₀) := (hIsLine _).mpr (Or.inl ⟨k₀, rfl⟩)
    have hp : (k₁, (1 : G)) ∉ vert k₀ := hk₁
    have hP : IsPlane (flatHull (insert (k₁, (1 : G)) (vert k₀))) := isPlane_flatHull_insert hL hp
    have h3le : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (K × G)) :=
      hP.2 ▸ rank_mono (Set.subset_univ _)
    exact lt_of_lt_of_le (by norm_num) h3le
  -- `K × G` is a Playfair plane.
  have hPlayPlane : IsPlayfair (K × G) ∧ IsPlaneLiner (K × G) := by
    rw [isPlayfair_and_isPlaneLiner_iff]
    refine ⟨hLong3, hrk_gt2, fun L hL p hp => ?_⟩
    rcases (hIsLine L).mp hL with ⟨c, rfl⟩ | ⟨h, rfl⟩ | ⟨g, F, hF, rfl⟩
    · have hpc : p.1 ≠ c := hp
      refine ⟨vert p.1, ⟨(hIsLine _).mpr (Or.inl ⟨p.1, rfl⟩), rfl,
        fun q hq => ⟨Set.mem_univ q, fun hqc => hpc (hq.symm.trans hqc)⟩⟩, ?_⟩
      rintro Λ ⟨hΛ, hpΛ, hdisj⟩
      rcases (hIsLine Λ).mp hΛ with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨g, F, _, rfl⟩
      · exact congrArg vert hpΛ.symm
      · exact absurd rfl (hdisj (a := (c, b)) rfl).2
      · exact absurd rfl (hdisj (a := (c, g * F c)) rfl).2
    · have hph : p.2 ≠ h := hp
      refine ⟨horiz p.2, ⟨(hIsLine _).mpr (Or.inr (Or.inl ⟨p.2, rfl⟩)), rfl,
        fun q hq => ⟨Set.mem_univ q, fun hqh => hph (hq.symm.trans hqh)⟩⟩, ?_⟩
      rintro Λ ⟨hΛ, hpΛ, hdisj⟩
      rcases (hIsLine Λ).mp hΛ with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨g, F, _, rfl⟩
      · exact absurd rfl (hdisj (a := (a, h)) rfl).2
      · exact congrArg horiz hpΛ.symm
      · have hmem : (F.symm (g⁻¹ * h), h) ∈ gline g F := by
          change h = g * F (F.symm (g⁻¹ * h))
          rw [Equiv.apply_symm_apply, mul_inv_cancel_left]
        exact absurd rfl (hdisj hmem).2
    · have hp_ne : p.2 ≠ g * F p.1 := hp
      let g₀ : G := p.2 * (F p.1)⁻¹
      have hg₀_ne : g₀ ≠ g := fun h => hp_ne (by rw [← h]; simp [g₀])
      refine ⟨gline g₀ F, ⟨(hIsLine _).mpr (Or.inr (Or.inr ⟨g₀, F, hF, rfl⟩)),
        by simp [gline, g₀], fun q hq => ⟨Set.mem_univ q, fun hqg =>
          hg₀_ne (mul_right_cancel (hq.symm.trans hqg))⟩⟩, ?_⟩
      rintro Λ ⟨hΛ, hpΛ, hdisj⟩
      rcases (hIsLine Λ).mp hΛ with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨g', F', hF', rfl⟩
      · exact absurd rfl (hdisj (a := (a, g * F a)) rfl).2
      · have hmem : (F.symm (g⁻¹ * b), b) ∈ gline g F := by
          change b = g * F (F.symm (g⁻¹ * b))
          rw [Equiv.apply_symm_apply, mul_inv_cancel_left]
        exact absurd hmem (hdisj (a := (F.symm (g⁻¹ * b), b)) rfl).2
      · by_cases hFF' : F' = F
        · subst hFF'
          have : g' = g₀ := by
            have := congrArg (· * (F' p.1)⁻¹) hpΛ
            simpa only [g₀, mul_inv_cancel_right] using this.symm
          rw [this]
        · obtain ⟨x, hx, _⟩ := hℱ_tr F' hF' F hF hFF' (g'⁻¹ * g)
          have hmem1 : (x, g * F x) ∈ gline g' F' := by
            change g * F x = g' * F' x
            rw [hx, ← mul_assoc, mul_inv_cancel_left]
          exact absurd rfl (hdisj hmem1).2
  obtain ⟨hPlay, hPlane⟩ := hPlayPlane
  have hProcl : IsProclus (K × G) := isProclus_of_isPlayfair hPlay
  have hPA : IsProaffine (K × G) := isProaffine_of_isProclus hProcl
  have h3rk : IsKRanked (K × G) 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (K × G)) := le_of_eq hPlane.symm
  have hReg : IsRegular (K × G) := by
    rw [isRegular_iff_isKRegular_rank_univ, hPlane]
    have hcard2 : (2 : Cardinal.{u}) < #(K × G) := by
      rw [hX_card]; exact lt_of_lt_of_le (by norm_num) hκ_inf
    have hAffReg : IsAffine (K × G) ∧ IsKRegular (K × G) 3 ∧ IsLong (K × G) 3 :=
      ((playfair_tfae hcard2).out 1 2).mp hPlay
    exact hAffReg.2.1
  -- Helper: parallel lines in `K × G` (disjoint or equal).
  have hPar_of_disj : ∀ {S T : Set (K × G)}, IsLine S → IsLine T →
      (S = T ∨ S ∩ T = ∅) → IsParallel S T := fun hS hT h =>
    (isParallel_lines_iff h3rk hS hT).mpr
      ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane), h⟩
  -- Helper: a dilation mapping a point of `S` into a parallel line `T` maps `S` onto `T`.
  have hDil_map : ∀ {D : LinerEquiv (K × G) (K × G)}, IsDilation D →
      ∀ {S T : Set (K × G)}, IsLine S → IsLine T → IsParallel S T →
      ∀ {p : K × G}, p ∈ S → D p ∈ T → D '' S = T := by
    intro D hD S T hS hT hpar p hp hDp
    have hDS : IsLine (D '' S) := (D.isLine_image_iff S).mpr hS
    have hpar' : IsParallel (D '' S) T :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hDS hS hT (hD S hS) hpar
    exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hDS) (isFlat_of_isLine hT)
      ⟨D p, ⟨p, hp, rfl⟩, hDp⟩).mp hpar'
  -- Translations `T_g : (x, y) ↦ (x, g * y)`.
  let Tg_equiv : G → (K × G) ≃ (K × G) := fun g =>
    { toFun := fun p => (p.1, g * p.2)
      invFun := fun p => (p.1, g⁻¹ * p.2)
      left_inv := fun ⟨x, y⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp }
  have hTg_img_vert : ∀ g a, Tg_equiv g '' vert a = vert a := fun g a => by
    ext ⟨x, y⟩; simp only [Set.mem_image, vert, Set.mem_ofPred_eq, Tg_equiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨x', y'⟩, rfl, h⟩; exact (congrArg Prod.fst h).symm
    · rintro rfl; exact ⟨(x, g⁻¹ * y), rfl, by simp⟩
  have hTg_img_horiz : ∀ g h, Tg_equiv g '' horiz h = horiz (g * h) := fun g h => by
    ext ⟨x, y⟩; simp only [Set.mem_image, horiz, Set.mem_ofPred_eq, Tg_equiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨x', y'⟩, rfl, heq⟩; exact (congrArg Prod.snd heq).symm
    · rintro rfl; exact ⟨(x, h), rfl, rfl⟩
  have hTg_img_gline : ∀ g h F, Tg_equiv g '' gline h F = gline (g * h) F := fun g h F => by
    ext ⟨x, y⟩; simp only [Set.mem_image, gline, Set.mem_ofPred_eq, Tg_equiv, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨x', y'⟩, hy', heq⟩
      dsimp only at hy'
      have hx : x' = x := congrArg Prod.fst heq
      have hy : g * y' = y := congrArg Prod.snd heq
      rw [← hy, hy', hx, mul_assoc]
    · rintro rfl; exact ⟨(x, h * F x), rfl, by simp [mul_assoc]⟩
  let Tg : G → LinerEquiv (K × G) (K × G) := fun g =>
    { toEquiv := Tg_equiv g
      map_L_iff := by
        have h3 : ∀ S : Set (K × G), IsLine S → IsLine (Tg_equiv g '' S) := by
          intro S hS
          rcases (hIsLine S).mp hS with ⟨a, rfl⟩ | ⟨h, rfl⟩ | ⟨h, F, hF, rfl⟩
          · rw [hTg_img_vert]; exact (hIsLine _).mpr (Or.inl ⟨a, rfl⟩)
          · rw [hTg_img_horiz]; exact (hIsLine _).mpr (Or.inr (Or.inl ⟨g * h, rfl⟩))
          · rw [hTg_img_gline]; exact (hIsLine _).mpr (Or.inr (Or.inr ⟨g * h, F, hF, rfl⟩))
        have h2 : ∀ x y z : K × G,
            L ((Tg_equiv g) x) ((Tg_equiv g) y) ((Tg_equiv g) z) ↔ L x y z :=
          ((isFlatFun_tfae_of_bijective (Tg_equiv g).bijective).out 3 2).mp h3
        exact fun {x y z} => h2 x y z }
  have hTg_tra : ∀ g : G, IsTranslation (Tg g) := by
    intro g
    refine ⟨fun S hS => ?_, ?_⟩
    · rcases (hIsLine S).mp hS with ⟨a, rfl⟩ | ⟨h, rfl⟩ | ⟨h, F, hF, rfl⟩
      · change IsParallel (Tg_equiv g '' vert a) (vert a)
        rw [hTg_img_vert]; exact isParallel_refl _
      · change IsParallel (Tg_equiv g '' horiz h) (horiz h)
        rw [hTg_img_horiz]
        apply hPar_of_disj ((hIsLine _).mpr (Or.inr (Or.inl ⟨g * h, rfl⟩))) hS
        by_cases hg : g = 1
        · left; rw [hg, one_mul]
        · right; ext ⟨x, y⟩; simp only [Set.mem_inter_iff, horiz, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl heq; exact hg (mul_right_cancel (heq.trans (one_mul h).symm))
      · change IsParallel (Tg_equiv g '' gline h F) (gline h F)
        rw [hTg_img_gline]
        apply hPar_of_disj ((hIsLine _).mpr (Or.inr (Or.inr ⟨g * h, F, hF, rfl⟩))) hS
        by_cases hg : g = 1
        · left; rw [hg, one_mul]
        · right; ext ⟨x, y⟩; simp only [Set.mem_inter_iff, gline, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl heq
          exact hg (mul_right_cancel ((mul_right_cancel heq).trans (one_mul h).symm))
    · by_cases hg : g = 1
      · left
        exact LinerEquiv.ext fun ⟨x, y⟩ => by
          change (x, g * y) = (x, y)
          simp [hg]
      · right; ext ⟨x, y⟩
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro heq
        have hy : g * y = y := congrArg Prod.snd heq
        exact hg (mul_right_cancel (hy.trans (one_mul y).symm))
  -- Every translation is `Tg g` for some `g : G`.
  have hTra_eq : ∀ T : LinerEquiv (K × G) (K × G), IsTranslation T → ∃ g : G, T = Tg g := by
    intro T hT
    by_contra hnot
    push Not at hnot
    let z₀ : K × G := (k₀, 1)
    let z₁ : K × G := T z₀
    have hTne1 : T ≠ 1 := fun h =>
      hnot 1 (h.trans <| LinerEquiv.ext fun ⟨x, y⟩ => by change (x, y) = (x, 1 * y); simp)
    have hz₁_x : z₁.1 ≠ k₀ := by
      intro hx
      have heq : T z₀ = Tg z₁.2 z₀ := Prod.ext hx (by change z₁.2 = z₁.2 * 1; simp)
      exact hnot z₁.2 (hT.eq_of_apply_eq hProcl hrk (hTg_tra z₁.2) heq)
    have hz₀₁ : z₀ ≠ z₁ := (hT.apply_ne_self hTne1 z₀).symm
    let L := line z₀ z₁
    have hL : IsLine L := ⟨z₀, z₁, hz₀₁, rfl⟩
    have hL_not_vert : ∀ a : K, L ≠ vert a := by
      intro a heq
      have h0 : z₀ ∈ vert a := heq ▸ pair_subset_line z₀ z₁ (Or.inl rfl)
      have h1 : z₁ ∈ vert a := heq ▸ pair_subset_line z₀ z₁ (Or.inr rfl)
      exact hz₁_x (h1.trans h0.symm)
    have hL_fst_inj : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p = q := by
      rcases (hIsLine L).mp hL with ⟨a, ha⟩ | ⟨h, hh⟩ | ⟨h, F, _, hF⟩
      · exact absurd ha (hL_not_vert a)
      · intro p hp q hq hx
        rw [hh] at hp hq
        exact Prod.ext hx (hp.trans hq.symm)
      · intro p hp q hq hx
        rw [hF] at hp hq
        exact Prod.ext hx (by rw [hp, hq, hx])
    -- Pick `z₂ ∈ L \ {z₀, z₁, T⁻¹ z₀, T⁻¹ z₁}`.
    have hbad_lt : #({z₀, z₁, T⁻¹ z₀, T⁻¹ z₁} : Set (K × G)) < #L := by
      rw [hLine_card L hL]
      exact (Set.Finite.lt_aleph0 (by simp)).trans_le hκ_inf
    have hex_z2 : ∃ z₂ ∈ L, z₂ ∉ ({z₀, z₁, T⁻¹ z₀, T⁻¹ z₁} : Set (K × G)) := by
      by_contra hall; push Not at hall
      exact not_lt_of_ge (Cardinal.mk_le_mk_of_subset hall) hbad_lt
    obtain ⟨z₂, hz₂L, hz₂_not⟩ := hex_z2
    let z₃ : K × G := T z₂
    have hTL : T '' L = L := hT.orbitLines_map_eq hTne1 (line_mem_orbitLines T z₀)
    have hz₃L : z₃ ∈ L := hTL ▸ ⟨z₂, hz₂L, rfl⟩
    have hz₀₂ : z₀ ≠ z₂ := fun h => hz₂_not (by simp [h])
    have hz₁₂ : z₁ ≠ z₂ := fun h => hz₂_not (by simp [h])
    have hz₀₃ : z₀ ≠ z₃ := fun h => hz₂_not (by
      have : z₂ = T⁻¹ z₀ := by rw [h]; exact (T.symm_apply_apply z₂).symm
      simp [this])
    have hz₁₃ : z₁ ≠ z₃ := fun h => hz₂_not (by
      have : z₂ = T⁻¹ z₁ := by rw [h]; exact (T.symm_apply_apply z₂).symm
      simp [this])
    have hz₂₃ : z₂ ≠ z₃ := (hT.apply_ne_self hTne1 z₂).symm
    have hx01 : k₀ ≠ z₁.1 := hz₁_x.symm
    have hx02 : k₀ ≠ z₂.1 :=
      fun h => hz₀₂ (hL_fst_inj z₀ (pair_subset_line z₀ z₁ (Or.inl rfl)) z₂ hz₂L h)
    have hx03 : k₀ ≠ z₃.1 :=
      fun h => hz₀₃ (hL_fst_inj z₀ (pair_subset_line z₀ z₁ (Or.inl rfl)) z₃ hz₃L h)
    have hx12 : z₁.1 ≠ z₂.1 :=
      fun h => hz₁₂ (hL_fst_inj z₁ (pair_subset_line z₀ z₁ (Or.inr rfl)) z₂ hz₂L h)
    have hx13 : z₁.1 ≠ z₃.1 :=
      fun h => hz₁₃ (hL_fst_inj z₁ (pair_subset_line z₀ z₁ (Or.inr rfl)) z₃ hz₃L h)
    have hx23 : z₂.1 ≠ z₃.1 := fun h => hz₂₃ (hL_fst_inj z₂ hz₂L z₃ hz₃L h)
    obtain ⟨Φ, hΦ, hΦ0, hΦ_ne⟩ := hℱ_3 z₁.1 z₂.1 z₃.1 hx01 hx02 hx03 hx12 hx13 hx23 z₁.2 z₂.2 z₃.2
    let g : G := Φ z₁.1 * z₁.2⁻¹
    let S : LinerEquiv (K × G) (K × G) := Tg g * T
    have hS_tra : IsTranslation S := (traSubgroup hPA hReg hrk).mul_mem (hTg_tra g) hT
    have hSz₀ : S z₀ = (z₁.1, Φ z₁.1) := by
      change (z₁.1, g * z₁.2) = (z₁.1, Φ z₁.1)
      simp [g]
    have hSne1 : S ≠ 1 := fun h =>
      hx01 (congrArg Prod.fst
        ((congrArg (fun f : LinerEquiv (K × G) (K × G) => f z₀) h).symm.trans hSz₀))
    have hline_Sz₀ : line z₀ (S z₀) = gline 1 Φ := by
      refine hLineEq (Or.inr (Or.inr ⟨1, Φ, hΦ, rfl⟩)) ?_ ?_
        (fun h => hx01 (congrArg Prod.fst (h.trans hSz₀)))
      · simp [gline, z₀, hΦ0]
      · rw [hSz₀]; simp [gline]
    have hpar_S : IsParallel (line z₂ (S z₂)) (gline 1 Φ) := by
      rw [← hline_Sz₀]
      exact hS_tra.orbitLines_isParallel h3rk hSne1
        (line_mem_orbitLines S z₂) (line_mem_orbitLines S z₀)
    let h₂ : G := z₂.2 * (Φ z₂.1)⁻¹
    have hpar_gline : IsParallel (gline 1 Φ) (gline h₂ Φ) := by
      apply hPar_of_disj ((hIsLine _).mpr (Or.inr (Or.inr ⟨1, Φ, hΦ, rfl⟩)))
        ((hIsLine _).mpr (Or.inr (Or.inr ⟨h₂, Φ, hΦ, rfl⟩)))
      by_cases hh : h₂ = 1
      · left; rw [hh]
      · right; ext ⟨x, y⟩; simp only [Set.mem_inter_iff, gline, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl heq; exact hh (mul_right_cancel heq.symm)
    have hline_Sz₂ : line z₂ (S z₂) = gline h₂ Φ := by
      have hL1 : IsLine (line z₂ (S z₂)) := ⟨z₂, S z₂, (hS_tra.apply_ne_self hSne1 z₂).symm, rfl⟩
      have hL2' : IsLine (gline 1 Φ) := (hIsLine _).mpr (Or.inr (Or.inr ⟨1, Φ, hΦ, rfl⟩))
      have hL3 : IsLine (gline h₂ Φ) := (hIsLine _).mpr (Or.inr (Or.inr ⟨h₂, Φ, hΦ, rfl⟩))
      have hpar' :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hL1 hL2' hL3 hpar_S hpar_gline
      exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL1) (isFlat_of_isLine hL3)
        ⟨z₂, pair_subset_line z₂ (S z₂) (Or.inl rfl), by simp [gline, h₂]⟩).mp hpar'
    have hSz₂_mem : S z₂ ∈ gline h₂ Φ := hline_Sz₂ ▸ pair_subset_line z₂ (S z₂) (Or.inr rfl)
    have hSz₂_eq : g * z₃.2 = h₂ * Φ z₃.1 := hSz₂_mem
    apply hΦ_ne
    have := congrArg (h₂⁻¹ * ·) hSz₂_eq.symm
    simpa only [h₂, g, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel_left] using this
  -- Every dilation is a translation.
  have hDil_eq_Tra : ∀ D : LinerEquiv (K × G) (K × G), IsDilation D ↔ IsTranslation D := by
    intro D
    refine ⟨fun hD => ?_, IsTranslation.isDilation⟩
    by_contra hnotTra
    have hHom : IsHomothety D :=
      ((isDilation_iff_isTranslation_or_isHomothety hrk D).mp hD).resolve_left hnotTra
    have hDne1 : D ≠ 1 := fun h => hnotTra (h ▸ isTranslation_one)
    obtain ⟨⟨x₀, y₀⟩, hfix₀, huniq₀⟩ := hHom.2.resolve_left hDne1
    have hD_vert₀ : D '' vert x₀ = vert x₀ :=
      hDil_map hD ((hIsLine _).mpr (Or.inl ⟨x₀, rfl⟩)) ((hIsLine _).mpr (Or.inl ⟨x₀, rfl⟩))
        (isParallel_refl _) (p := (x₀, y₀)) rfl (congrArg Prod.fst hfix₀)
    obtain ⟨y₁, hy₁₀⟩ := exists_ne y₀
    have hy₂_ex : ∃ y₂ : G, D (x₀, y₁) = (x₀, y₂) := by
      have hmem : D (x₀, y₁) ∈ vert x₀ := hD_vert₀ ▸ ⟨(x₀, y₁), rfl, rfl⟩
      exact ⟨(D (x₀, y₁)).2, Prod.ext hmem rfl⟩
    obtain ⟨y₂, hDy₁⟩ := hy₂_ex
    have hy₀₁ : y₀ ≠ y₁ := hy₁₀.symm
    have hy₀₂ : y₀ ≠ y₂ :=
      fun h => hy₀₁ (congrArg Prod.snd (D.injective (hfix₀.trans (by rw [h, ← hDy₁]))))
    have hy₁₂ : y₁ ≠ y₂ := fun h =>
      hy₀₁ (congrArg Prod.snd (huniq₀ (x₀, y₁) (by dsimp only; rw [hDy₁, ← h])).symm)
    have hy₃_ex : ∃ y₃ : G, D (x₀, y₂) = (x₀, y₃) := by
      have hmem : D (x₀, y₂) ∈ vert x₀ := hD_vert₀ ▸ ⟨(x₀, y₂), rfl, rfl⟩
      exact ⟨(D (x₀, y₂)).2, Prod.ext hmem rfl⟩
    obtain ⟨y₃, hDy₂⟩ := hy₃_ex
    have hy₀₃ : y₀ ≠ y₃ :=
      fun h => hy₀₂ (congrArg Prod.snd (D.injective (hfix₀.trans (by rw [h, ← hDy₂]))))
    have hy₂₃ : y₂ ≠ y₃ := fun h =>
      hy₀₂ (congrArg Prod.snd (huniq₀ (x₀, y₂) (by dsimp only; rw [hDy₂, ← h])).symm)
    obtain ⟨Φ₁, hΦ₁, Φ₂, hΦ₂, x₁, x₂, _, h10, h11, h12, h20, h21, h22_ne⟩ :=
      hℱ_4 x₀ y₀ y₁ y₂ y₃ hy₀₁ hy₀₂ hy₀₃ hy₁₂ hy₂₃
    have hD_Φ₁ : D '' gline 1 Φ₁ = gline 1 Φ₁ :=
      hDil_map hD ((hIsLine _).mpr (Or.inr (Or.inr ⟨1, Φ₁, hΦ₁, rfl⟩)))
        ((hIsLine _).mpr (Or.inr (Or.inr ⟨1, Φ₁, hΦ₁, rfl⟩))) (isParallel_refl _)
        (p := (x₀, y₀)) (by simp [gline, h10]) (by rw [hfix₀]; simp [gline, h10])
    have hD_Φ₂ : D '' gline 1 Φ₂ = gline 1 Φ₂ :=
      hDil_map hD ((hIsLine _).mpr (Or.inr (Or.inr ⟨1, Φ₂, hΦ₂, rfl⟩)))
        ((hIsLine _).mpr (Or.inr (Or.inr ⟨1, Φ₂, hΦ₂, rfl⟩))) (isParallel_refl _)
        (p := (x₀, y₀)) (by simp [gline, h20]) (by rw [hfix₀]; simp [gline, h20])
    have hpar_horiz : ∀ a b : G, IsParallel (horiz a) (horiz b) := fun a b => by
      apply hPar_of_disj ((hIsLine _).mpr (Or.inr (Or.inl ⟨a, rfl⟩)))
        ((hIsLine _).mpr (Or.inr (Or.inl ⟨b, rfl⟩)))
      by_cases hab : a = b
      · left; rw [hab]
      · right; ext ⟨x, y⟩; simp only [Set.mem_inter_iff, horiz, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl rfl; exact hab rfl
    have hpar_vert : ∀ a b : K, IsParallel (vert a) (vert b) := fun a b => by
      apply hPar_of_disj ((hIsLine _).mpr (Or.inl ⟨a, rfl⟩)) ((hIsLine _).mpr (Or.inl ⟨b, rfl⟩))
      by_cases hab : a = b
      · left; rw [hab]
      · right; ext ⟨x, y⟩; simp only [Set.mem_inter_iff, vert, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro rfl rfl; exact hab rfl
    have hD_h1 : D '' horiz y₁ = horiz y₂ :=
      hDil_map hD ((hIsLine _).mpr (Or.inr (Or.inl ⟨y₁, rfl⟩)))
        ((hIsLine _).mpr (Or.inr (Or.inl ⟨y₂, rfl⟩))) (hpar_horiz y₁ y₂)
        (p := (x₀, y₁)) rfl (by rw [hDy₁]; rfl)
    have hD_h2 : D '' horiz y₂ = horiz y₃ :=
      hDil_map hD ((hIsLine _).mpr (Or.inr (Or.inl ⟨y₂, rfl⟩)))
        ((hIsLine _).mpr (Or.inr (Or.inl ⟨y₃, rfl⟩))) (hpar_horiz y₂ y₃)
        (p := (x₀, y₂)) rfl (by rw [hDy₂]; rfl)
    have hDx₁y₁ : D (x₁, y₁) = (x₂, y₂) := by
      have hm1 : D (x₁, y₁) ∈ horiz y₂ := hD_h1 ▸ ⟨(x₁, y₁), rfl, rfl⟩
      have hm2 : D (x₁, y₁) ∈ gline 1 Φ₁ := hD_Φ₁ ▸ ⟨(x₁, y₁), by simp [gline, h11], rfl⟩
      have hy_eq : (D (x₁, y₁)).2 = y₂ := hm1
      have hx_eq : (D (x₁, y₁)).1 = x₂ := Φ₁.injective (by
        have h : (D (x₁, y₁)).2 = 1 * Φ₁ (D (x₁, y₁)).1 := hm2
        rw [one_mul, hy_eq] at h; exact h.symm.trans h12.symm)
      exact Prod.ext hx_eq hy_eq
    have hD_v1 : D '' vert x₁ = vert x₂ :=
      hDil_map hD ((hIsLine _).mpr (Or.inl ⟨x₁, rfl⟩)) ((hIsLine _).mpr (Or.inl ⟨x₂, rfl⟩))
        (hpar_vert x₁ x₂) (p := (x₁, y₁)) rfl (by rw [hDx₁y₁]; rfl)
    have hm_v : D (x₁, y₂) ∈ vert x₂ := hD_v1 ▸ ⟨(x₁, y₂), rfl, rfl⟩
    have hm_h : D (x₁, y₂) ∈ horiz y₃ := hD_h2 ▸ ⟨(x₁, y₂), rfl, rfl⟩
    have hm_Φ₂ : D (x₁, y₂) ∈ gline 1 Φ₂ := hD_Φ₂ ▸ ⟨(x₁, y₂), by simp [gline, h21], rfl⟩
    have hD_eq : D (x₁, y₂) = (x₂, y₃) := Prod.ext hm_v hm_h
    rw [hD_eq] at hm_Φ₂
    exact h22_ne (by simpa [gline] using hm_Φ₂.symm)
  -- Group isomorphism `G ≃* traSubgroup hPA hReg hrk`.
  let φ_hom : G →* traSubgroup hPA hReg hrk :=
    { toFun := fun g => ⟨Tg g, hTg_tra g⟩
      map_one' := Subtype.ext <| LinerEquiv.ext fun ⟨x, y⟩ => by
        change (x, 1 * y) = (x, y); simp
      map_mul' := fun g₁ g₂ => Subtype.ext <| LinerEquiv.ext fun ⟨x, y⟩ => by
        change (x, g₁ * g₂ * y) = (x, g₁ * (g₂ * y)); simp [mul_assoc] }
  have hφ_bij : Function.Bijective φ_hom := by
    refine ⟨fun g₁ g₂ h => ?_, fun ⟨T, hT⟩ => ?_⟩
    · have := congrArg (fun f : traSubgroup hPA hReg hrk => (f.1 (k₀, (1 : G))).2) h
      simpa [φ_hom, Tg, Tg_equiv] using this
    · obtain ⟨g, rfl⟩ := hTra_eq T hT
      exact ⟨g, rfl⟩
  exact ⟨K × G, inferInstance, hX_card, hPlay, hPlane, hDil_eq_Tra,
    hPA, hReg, hrk, ⟨MulEquiv.ofBijective φ_hom hφ_bij⟩⟩
end Liner
