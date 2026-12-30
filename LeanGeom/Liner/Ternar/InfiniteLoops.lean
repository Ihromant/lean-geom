import LeanGeom.Liner.Ternar.InfinitePlanar

/-!
# Infinite Loops and 0-Loops as Additive/Multiplicative Parts of Ternars (Chapter 27, §27.7)

Formalizes the remaining results of §27.7:
- Lemma 27.7.12 & Proposition 27.7.11: Every infinite loop `(R, +)` embeds in a concurrent biloop.
- Corollary 27.7.13 (Wilker, 1964): Every infinite loop `(R, +)` is the plus-loop of a ternar.
- Corollary 27.7.14: Any pair of infinite loops `(R, +)`, `(R, ∇)` with `1 + x = 1 ∇ x` are
  the plus and puls loops of a ternar.
- Proposition 27.7.15: Every infinite 0-loop `(R, ·)` embeds in a concurrent biloop.
- Corollary 27.7.16 (Wilker, 1964): Every infinite 0-loop `(R, ·)` is the dot 0-loop of a ternar.

## Main results
- `Liner.exists_concurrent_biloop_of_isLoop` (Prop 27.7.11)
- `Liner.exists_ternar_plus_of_isLoop` (Cor 27.7.13)
- `Liner.exists_ternar_plus_puls_of_isLoop` (Cor 27.7.14)
- `Liner.exists_concurrent_biloop_of_isZeroLoop` (Prop 27.7.15)
- `Liner.exists_ternar_dot_of_isZeroLoop` (Cor 27.7.16)
-/

universe u

namespace Liner

open Cardinal

/-! ### Proposition 27.7.11 (with Lemma 27.7.12) -/

/-- Lemma 27.7.12: For an infinite loop `(R, add)` with neutral element `zero` and `one ≠ zero`,
there exists a surjection `enum : R° → R° × R*` such that for every `a ∈ R°`,
`y_a ≠ a` and `y_a ≠ add x_a a_{-1}` where `add one a_{-1} = a`. -/
private lemma exists_good_enum_loop {R : Type u} [Infinite R]
    (add : R → R → R) (zero one : R) (hloop : IsLoop add zero) (h01 : zero ≠ one) :
    ∃ enum : {a : R // a ≠ zero ∧ a ≠ one} →
        {x : R // x ≠ zero ∧ x ≠ one} × {y : R // y ≠ zero},
      Function.Surjective enum ∧
      ∀ a : {a : R // a ≠ zero ∧ a ≠ one},
        (enum a).2.1 ≠ a.1 ∧
        ∀ b : R, add one b = a.1 → (enum a).2.1 ≠ add (enum a).1.1 b := by
  classical
  let Rstar := {y : R // y ≠ zero}
  let Rcirc := {a : R // a ≠ zero ∧ a ≠ one}
  have hinf : ℵ₀ ≤ #R := Cardinal.aleph0_le_mk R
  have hRstar_mk : #Rstar = #R := by
    have h1 : #Rstar + 1 = #R := by
      have heq : #Rstar = #((Set.univ : Set R) \ {zero} : Set R) :=
        Cardinal.mk_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, Set.mem_univ x, hx⟩
            invFun := fun ⟨x, _, hx⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, mk_sdiff_singleton_eq_sub_one (Set.mem_univ zero), Cardinal.mk_univ,
        cardSubOne_add_one (one_le_aleph0.trans hinf)]
    have hRstar_inf : ℵ₀ ≤ #Rstar := by
      by_contra hlt
      push Not at hlt
      have hfin : #Rstar + 1 < ℵ₀ := Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0
      exact not_lt_of_ge hinf (h1 ▸ hfin)
    rw [← h1, Cardinal.add_eq_left hRstar_inf (one_le_aleph0.trans hRstar_inf)]
  have hRcirc_mk : #Rcirc = #R := by
    have h1 : #Rcirc + 1 = #Rstar := by
      let oneS : Rstar := ⟨one, h01.symm⟩
      have heq : #Rcirc = #((Set.univ : Set Rstar) \ {oneS} : Set Rstar) :=
        Cardinal.mk_congr
          { toFun :=
            fun ⟨x, hx0, hx1⟩ => ⟨⟨x, hx0⟩, Set.mem_univ _, fun h => hx1 (congrArg Subtype.val h)⟩
            invFun := fun ⟨⟨x, hx0⟩, _, hx1⟩ => ⟨x, hx0, fun h => hx1 (Subtype.ext h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, mk_sdiff_singleton_eq_sub_one (Set.mem_univ oneS), Cardinal.mk_univ,
        cardSubOne_add_one (one_le_aleph0.trans (hRstar_mk.symm ▸ hinf))]
    have hRcirc_inf : ℵ₀ ≤ #Rcirc := by
      by_contra hlt
      push Not at hlt
      have hfin : #Rcirc + 1 < ℵ₀ := Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0
      exact not_lt_of_ge (hRstar_mk.symm ▸ hinf) (h1 ▸ hfin)
    rw [← hRstar_mk, ← h1, Cardinal.add_eq_left hRcirc_inf (one_le_aleph0.trans hRcirc_inf)]
  have hprod_mk : #((Rcirc × Rstar) × R) = #Rcirc := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, hRcirc_mk, hRstar_mk,
      Cardinal.mul_eq_self hinf]
  obtain ⟨e⟩ := Cardinal.eq.mp hprod_mk
  -- For each `p = (x, y) ∈ Rcirc × Rstar`, pick `r : R` such that `a := e (p, r)` avoids `y`
  -- and `1 + b` where `x + b = y`.
  have hpick : ∀ p : Rcirc × Rstar, ∃ r : R,
      p.2.1 ≠ (e (p, r)).1 ∧ ∀ b : R, add one b = (e (p, r)).1 → p.2.1 ≠ add p.1.1 b := by
    intro ⟨x, y⟩
    obtain ⟨b₀, hb₀, hb₀_uniq⟩ := hloop.2.2 x.1 y.1
    let bad : Set R := {r : R | (e ((x, y), r)).1 = y.1 ∨ (e ((x, y), r)).1 = add one b₀}
    have hbad_le : #bad ≤ 2 := by
      have hsub : bad ⊆ {r : R | (e ((x, y), r)).1 = y.1} ∪
          {r : R | (e ((x, y), r)).1 = add one b₀} := fun r hr => hr
      have h1 : #{r : R | (e ((x, y), r)).1 = y.1} ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        intro r₁ hr₁ r₂ hr₂
        have heq : e ((x, y), r₁) = e ((x, y), r₂) := Subtype.ext (hr₁.trans hr₂.symm)
        exact (Prod.mk.inj (e.injective heq)).2
      have h2 : #{r : R | (e ((x, y), r)).1 = add one b₀} ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        intro r₁ hr₁ r₂ hr₂
        have heq : e ((x, y), r₁) = e ((x, y), r₂) := Subtype.ext (hr₁.trans hr₂.symm)
        exact (Prod.mk.inj (e.injective heq)).2
      exact (Cardinal.mk_le_mk_of_subset hsub).trans
        ((Cardinal.mk_union_le _ _).trans ((add_le_add h1 h2).trans (by norm_num)))
    have hne : (Set.univ \ bad).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle : #R ≤ 2 := by
        rw [← Cardinal.mk_univ]
        exact (Cardinal.mk_le_mk_of_subset hempty).trans hbad_le
      exact not_lt_of_ge hle (lt_of_lt_of_le (by norm_num) hinf)
    obtain ⟨r, _, hr_not⟩ := hne
    refine ⟨r, fun h => hr_not (Or.inl h.symm), fun b hb hxy => ?_⟩
    have hbb₀ : b = b₀ := hb₀_uniq b hxy.symm
    exact hr_not (Or.inr (hb.symm.trans (congrArg (add one) hbb₀)))
  -- Default valid pair `(x, y)` for any `a : Rcirc`.
  have hdef : ∀ a : Rcirc, ∃ p : Rcirc × Rstar,
      p.2.1 ≠ a.1 ∧ ∀ b : R, add one b = a.1 → p.2.1 ≠ add p.1.1 b := by
    intro a
    obtain ⟨b₀, hb₀, hb₀_uniq⟩ := hloop.2.2 one a.1
    -- Pick any `x : Rcirc` (exists since `#Rcirc = #R ≥ ℵ₀`).
    have hx_ne : Nonempty Rcirc := Cardinal.mk_ne_zero_iff.mp (by
      rw [hRcirc_mk]; exact ne_of_gt (Cardinal.aleph0_pos.trans_le hinf))
    obtain ⟨x⟩ := hx_ne
    let badY : Set R := {zero, a.1, add x.1 b₀}
    have hbadY_lt : #badY < #R :=
      lt_of_le_of_lt (mk_triple_le_three _ _ _) (lt_of_lt_of_le (by norm_num) hinf)
    have hne : (Set.univ \ badY).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hle : #R ≤ #badY := by rw [← Cardinal.mk_univ]; exact Cardinal.mk_le_mk_of_subset hempty
      exact not_lt_of_ge hle hbadY_lt
    obtain ⟨y, _, hy_not⟩ := hne
    have hy0 : y ≠ zero := fun h => hy_not (Or.inl h)
    have hya : y ≠ a.1 := fun h => hy_not (Or.inr (Or.inl h))
    have hyxb : y ≠ add x.1 b₀ := fun h => hy_not (Or.inr (Or.inr h))
    refine ⟨(x, ⟨y, hy0⟩), hya, fun b hb hxy => ?_⟩
    exact hyxb (hxy.trans (congrArg (add x.1) (hb₀_uniq b hb)))
  let chosen (p : Rcirc × Rstar) : Rcirc := e (p, Classical.choose (hpick p))
  let enum : Rcirc → Rcirc × Rstar := fun a =>
    if h : ∃ p : Rcirc × Rstar, chosen p = a then
      Classical.choose h
    else
      Classical.choose (hdef a)
  refine ⟨enum, ?_, ?_⟩
  · intro p
    refine ⟨chosen p, ?_⟩
    have hex : ∃ p' : Rcirc × Rstar, chosen p' = chosen p := ⟨p, rfl⟩
    dsimp only [enum]
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    exact (Prod.mk.inj (e.injective hspec)).1
  · intro a
    dsimp only [enum]
    split_ifs with h
    · have hspec :
      (e (Classical.choose h, Classical.choose (hpick (Classical.choose h)))).1 = a.1 :=
        congrArg Subtype.val (Classical.choose_spec h)
      have hp := Classical.choose_spec (hpick (Classical.choose h))
      rwa [hspec] at hp
    · exact Classical.choose_spec (hdef a)

/-- Proposition 27.7.11: For every infinite loop `(R, add)` with neutral element `zero` and
every `one ≠ zero`, there exists a binary operation `mul` turning `(R, add, mul, zero, one)`
into a concurrent biloop. -/
theorem exists_concurrent_biloop_of_isLoop {R : Type u} [Infinite R]
    (add : R → R → R) (zero one : R) (hloop : IsLoop add zero) (h01 : zero ≠ one) :
    ∃ B : Biloop R, B.add = add ∧ B.zero = zero ∧ B.one = one ∧ B.IsConcurrent := by
  classical
  have hinf : ℵ₀ ≤ #R := Cardinal.aleph0_le_mk R
  let Rstar := {y : R // y ≠ zero}
  let Rcirc := {a : R // a ≠ zero ∧ a ≠ one}
  obtain ⟨enum, henum_surj, henum_good⟩ := exists_good_enum_loop add zero one hloop h01
  -- Diagonal bijections `Δ_b : x ↦ add x b`.
  let addEquiv (b : R) : R ≃ R :=
    { toFun := fun x => add x b
      invFun := fun y => Classical.choose (hloop.2.1 b y).exists
      left_inv := fun x => (hloop.2.1 b (add x b)).unique
        (Classical.choose_spec (hloop.2.1 b (add x b)).exists) rfl
      right_inv := fun y => Classical.choose_spec (hloop.2.1 b y).exists }
  let diagFam : Set (R ≃ R) := {f | ∃ b : R, f = addEquiv b}
  have hdiag_par : FamParallel diagFam diagFam := by
    rintro f ⟨b, rfl⟩ g ⟨d, rfl⟩ hne x hx
    have hbd : b = d := (hloop.2.2 x (add x b)).unique rfl hx.symm
    exact hne (by subst hbd; rfl)
  have hdiag_zero : addEquiv zero = Equiv.refl R := by
    ext x; exact (hloop.1 x).2
  -- Well-order `Rcirc` with order type `(#Rcirc).ord`.
  have hRcirc_mk : #Rcirc = #R := by
    have h1 : #Rstar + 1 = #R := by
      have heq : #Rstar = #((Set.univ : Set R) \ {zero} : Set R) :=
        Cardinal.mk_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, Set.mem_univ x, hx⟩
            invFun := fun ⟨x, _, hx⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, mk_sdiff_singleton_eq_sub_one (Set.mem_univ zero), Cardinal.mk_univ,
        cardSubOne_add_one (one_le_aleph0.trans hinf)]
    have hRstar_mk : #Rstar = #R := by
      have hRstar_inf : ℵ₀ ≤ #Rstar := by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge hinf (h1 ▸ Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0)
      rw [← h1, Cardinal.add_eq_left hRstar_inf (one_le_aleph0.trans hRstar_inf)]
    let oneS : Rstar := ⟨one, h01.symm⟩
    have h2 : #Rcirc + 1 = #Rstar := by
      have heq : #Rcirc = #((Set.univ : Set Rstar) \ {oneS} : Set Rstar) :=
        Cardinal.mk_congr
          { toFun :=
            fun ⟨x, hx0, hx1⟩ => ⟨⟨x, hx0⟩, Set.mem_univ _, fun h => hx1 (congrArg Subtype.val h)⟩
            invFun := fun ⟨⟨x, hx0⟩, _, hx1⟩ => ⟨x, hx0, fun h => hx1 (Subtype.ext h)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, mk_sdiff_singleton_eq_sub_one (Set.mem_univ oneS), Cardinal.mk_univ,
        cardSubOne_add_one (one_le_aleph0.trans (hRstar_mk.symm ▸ hinf))]
    have hRcirc_inf : ℵ₀ ≤ #Rcirc := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge (hRstar_mk.symm ▸ hinf)
        (h2 ▸ Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0)
    rw [← hRstar_mk, ← h2, Cardinal.add_eq_left hRcirc_inf (one_le_aleph0.trans hRcirc_inf)]
  obtain ⟨r, hr_wo, hr_ord⟩ := exists_wellOrder_ord Rcirc
  -- One step: given a small family `Prev : Set (R ≃ R)` of bijections with `f 0 = 0`, `f 1 ≠ a.1`,
  -- `diagFam ∪ Prev` subtransversal, construct `Φ_a : R ≃ R`.
  have hstep : ∀ (a : Rcirc) (Prev : Set (R ≃ R)),
      #Prev < #R →
      (∀ f ∈ Prev, f zero = zero ∧ f one ≠ a.1) →
      FamSubtransversal (diagFam ∪ Prev) (diagFam ∪ Prev) →
      ∃ Φ : R ≃ R,
        Φ zero = zero ∧ Φ one = a.1 ∧
        ((enum a).2.1 ≠ (enum a).1.1 → (∀ f ∈ Prev, f (enum a).1.1 ≠ (enum a).2.1) →
          Φ (enum a).1.1 = (enum a).2.1) ∧
        (∀ f ∈ diagFam ∪ Prev, ∃! x : R, Φ x = f x) := by
    intro a Prev hPrev_lt hPrev_prop hsubtr
    let xa := (enum a).1.1
    let ya := (enum a).2.1
    have hxa0 : xa ≠ zero := (enum a).1.2.1
    have hxa1 : xa ≠ one := (enum a).1.2.2
    have hya0 : ya ≠ zero := (enum a).2.2
    have hyaa : ya ≠ a.1 := (henum_good a).1
    have hya_add : ∀ b : R, add one b = a.1 → ya ≠ add xa b := (henum_good a).2
    have hsup : ∃ μ : Cardinal.{u}, μ < #R ∧
        ∀ p : R × R, (∀ f ∈ (∅ : Set (R ≃ R)), f p.1 ≠ p.2) →
          #{f : ↥(diagFam ∪ Prev) | f.1 p.1 = p.2} ≤ μ := by
      refine ⟨1 + #Prev, Cardinal.add_lt_of_lt hinf (Cardinal.one_lt_aleph0.trans_le hinf) hPrev_lt,
        fun p _ => ?_⟩
      let S₁ : Set ↥(diagFam ∪ Prev) := {f | f.1 ∈ diagFam ∧ f.1 p.1 = p.2}
      let S₂ : Set ↥(diagFam ∪ Prev) := {f | f.1 ∈ Prev ∧ f.1 p.1 = p.2}
      have hcov : ({f : ↥(diagFam ∪ Prev) | f.1 p.1 = p.2} : Set ↥(diagFam ∪ Prev)) ⊆ S₁ ∪ S₂ := by
        rintro ⟨f, hf | hf⟩ hfp
        · exact Or.inl ⟨hf, hfp⟩
        · exact Or.inr ⟨hf, hfp⟩
      have h1 : #S₁ ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        rintro ⟨f, _⟩ ⟨⟨b₁, rfl⟩, h1⟩ ⟨g, _⟩ ⟨⟨b₂, rfl⟩, h2⟩
        apply Subtype.ext
        have hb : b₁ = b₂ := (hloop.2.2 p.1 p.2).unique h1 h2
        subst hb; rfl
      have h2 : #S₂ ≤ #Prev := by
        let emb : S₂ → Prev := fun ⟨⟨f, _⟩, hfP, _⟩ => ⟨f, hfP⟩
        have hinj : Function.Injective emb := by
          rintro ⟨⟨f₁, _⟩, _, _⟩ ⟨⟨f₂, _⟩, _, _⟩ h
          exact Subtype.ext (Subtype.ext (congrArg (fun x : Prev => x.1) h))
        exact Cardinal.mk_le_of_injective hinj
      exact (Cardinal.mk_le_mk_of_subset hcov).trans
        ((Cardinal.mk_union_le _ _).trans (add_le_add h1 h2))
    by_cases hcov : ya = xa ∨ ∃ f ∈ Prev, f xa = ya
    · let φ : Set (R × R) := {(zero, zero), (one, a.1)}
      have hφ_inj : IsPartialInj φ := by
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
          · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) a.2.1.symm
          · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) a.2.1.symm
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      have hφ_subtr : PartSubtransversal φ (diagFam ∪ Prev) := by
        intro f hf p₁ hp₁ p₂ hp₂ h1 h2
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · rfl
        · rcases hf with ⟨b, rfl⟩ | hfP
          · have hb0 : b = zero := (hloop.1 b).1.symm.trans h1.symm
            subst hb0
            exact absurd (h2.trans (hloop.1 one).2) a.2.2
          · exact absurd h2.symm (hPrev_prop f hfP).2
        · rcases hf with ⟨b, rfl⟩ | hfP
          · have hb0 : b = zero := (hloop.1 b).1.symm.trans h2.symm
            subst hb0
            exact absurd (h1.trans (hloop.1 one).2) a.2.2
          · exact absurd h1.symm (hPrev_prop f hfP).2
        · rfl
      obtain ⟨Φ, hΦ_ext, _, hΦ_tr⟩ := exists_bijection_extending (Set.empty_subset _) hsubtr
        (by simpa using Cardinal.aleph0_pos.trans_le hinf) hsup
        hφ_inj (lt_of_le_of_lt (mk_pair_le_two _ _) (lt_of_lt_of_le (by norm_num) hinf))
        (fun _ _ _ hf => hf.elim) hφ_subtr
      refine ⟨Φ, hΦ_ext _ (Or.inl rfl), hΦ_ext _ (Or.inr rfl), fun hne hall => ?_,
        fun f hf => hΦ_tr f ⟨hf, Set.notMem_empty f⟩⟩
      rcases hcov with heq | ⟨f, hfP, hfx⟩
      · exact absurd heq hne
      · exact absurd hfx (hall f hfP)
    · push Not at hcov
      rcases hcov with ⟨hne_xy, hprev_xy⟩
      let φ : Set (R × R) := {(zero, zero), (one, a.1), (xa, ya)}
      have hφ_inj : IsPartialInj φ := by
        refine ⟨?_, ?_⟩
        · intro x y₁ y₂ h1 h2
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) h01
          · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hxa0.symm
          · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) h01
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hxa1.symm
          · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hxa0.symm
          · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hxa1.symm
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · intro x₁ x₂ y h1 h2
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) a.2.1.symm
          · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hya0.symm
          · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) a.2.1.symm
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hyaa.symm
          · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hya0.symm
          · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hyaa.symm
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      have hφ_subtr : PartSubtransversal φ (diagFam ∪ Prev) := by
        intro f hf p₁ hp₁ p₂ hp₂ h1 h2
        rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
        · rfl
        · rcases hf with ⟨b, rfl⟩ | hfP
          · have hb0 : b = zero := (hloop.1 b).1.symm.trans h1.symm
            subst hb0; exact absurd (h2.trans (hloop.1 one).2) a.2.2
          · exact absurd h2.symm (hPrev_prop f hfP).2
        · rcases hf with ⟨b, rfl⟩ | hfP
          · have hb0 : b = zero := (hloop.1 b).1.symm.trans h1.symm
            subst hb0; exact absurd (h2.trans (hloop.1 xa).2) hne_xy
          · exact absurd h2.symm (hprev_xy f hfP)
        · rcases hf with ⟨b, rfl⟩ | hfP
          · have hb0 : b = zero := (hloop.1 b).1.symm.trans h2.symm
            subst hb0; exact absurd (h1.trans (hloop.1 one).2) a.2.2
          · exact absurd h1.symm (hPrev_prop f hfP).2
        · rfl
        · rcases hf with ⟨b, rfl⟩ | hfP
          · exact absurd h2 (hya_add b h1.symm)
          · exact absurd h1.symm (hPrev_prop f hfP).2
        · rcases hf with ⟨b, rfl⟩ | hfP
          · have hb0 : b = zero := (hloop.1 b).1.symm.trans h2.symm
            subst hb0; exact absurd (h1.trans (hloop.1 xa).2) hne_xy
          · exact absurd h1.symm (hprev_xy f hfP)
        · rcases hf with ⟨b, rfl⟩ | hfP
          · exact absurd h1 (hya_add b h2.symm)
          · exact absurd h2.symm (hPrev_prop f hfP).2
        · rfl
      obtain ⟨Φ, hΦ_ext, _, hΦ_tr⟩ := exists_bijection_extending (Set.empty_subset _) hsubtr
        (by simpa using Cardinal.aleph0_pos.trans_le hinf) hsup
        hφ_inj (lt_of_le_of_lt (mk_triple_le_three _ _ _) (lt_of_lt_of_le (by norm_num) hinf))
        (fun _ _ _ hf => hf.elim) hφ_subtr
      exact ⟨Φ, hΦ_ext _ (Or.inl rfl), hΦ_ext _ (Or.inr (Or.inl rfl)),
        fun _ _ => hΦ_ext _ (Or.inr (Or.inr rfl)),
        fun f hf => hΦ_tr f ⟨hf, Set.notMem_empty f⟩⟩
  -- Transfinite recursion along `(Rcirc, r)`.
  let recF : ∀ a : Rcirc, (∀ c : Rcirc, r c a → R ≃ R) → R ≃ R := fun a prev =>
    let Prev : Set (R ≃ R) := {f | ∃ c : {c : Rcirc | r c a}, f = prev c.1 c.2}
    if h : #Prev < #R ∧ (∀ f ∈ Prev, f zero = zero ∧ f one ≠ a.1) ∧
        FamSubtransversal (diagFam ∪ Prev) (diagFam ∪ Prev) then
      Classical.choose (hstep a Prev h.1 h.2.1 h.2.2)
    else
      Equiv.refl R
  let Φ : Rcirc → (R ≃ R) := WellFounded.fix (IsWellOrder.wf (r := r)) recF
  have hΦ_eq : ∀ a : Rcirc, Φ a = recF a (fun c _ => Φ c) :=
    fun a => WellFounded.fix_eq (IsWellOrder.wf (r := r)) recF a
  let PrevOf (a : Rcirc) : Set (R ≃ R) := {f | ∃ c : {c : Rcirc | r c a}, f = Φ c.1}
  have hind : ∀ a : Rcirc,
      Φ a zero = zero ∧ Φ a one = a.1 ∧
      ((enum a).2.1 ≠ (enum a).1.1 → (∀ c : Rcirc, r c a → Φ c (enum a).1.1 ≠ (enum a).2.1) →
        Φ a (enum a).1.1 = (enum a).2.1) ∧
      (∀ f ∈ diagFam ∪ PrevOf a, ∃! x : R, Φ a x = f x) := by
    intro a
    induction a using (IsWellOrder.wf (r := r)).induction with
    | h a ih =>
    have hPrev_lt : #(PrevOf a) < #R := by
      have hle : #(PrevOf a) ≤ #{c : Rcirc | r c a} := by
        have heq : PrevOf a = (fun c : {c : Rcirc | r c a} => Φ c.1) '' Set.univ := by
          ext f; simp [PrevOf, eq_comm]
        rw [heq]
        exact Cardinal.mk_image_le.trans (by rw [Cardinal.mk_univ])
      have hlt : #{c : Rcirc | r c a} < #R := by
        rw [← hRcirc_mk]; exact mk_initSeg_lt hr_ord a
      exact lt_of_le_of_lt hle hlt
    have hPrev_prop : ∀ f ∈ PrevOf a, f zero = zero ∧ f one ≠ a.1 := by
      rintro f ⟨⟨c, hca⟩, rfl⟩
      exact ⟨(ih c hca).1, fun h => irrefl_of r c (by
        have hca_eq : c = a := Subtype.ext ((ih c hca).2.1.symm.trans h)
        rwa [← hca_eq] at hca)⟩
    have hsubtr : FamSubtransversal (diagFam ∪ PrevOf a) (diagFam ∪ PrevOf a) := by
      intro f hf g hg hne x₁ x₂ h1 h2
      rcases hf with hf | ⟨⟨c₁, hc₁⟩, rfl⟩ <;> rcases hg with hg | ⟨⟨c₂, hc₂⟩, rfl⟩
      · exact absurd h1 (hdiag_par f hf g hg hne x₁)
      · exact ((ih c₂ hc₂).2.2.2 f (Or.inl hf)).unique h1.symm h2.symm
      · exact ((ih c₁ hc₁).2.2.2 g (Or.inl hg)).unique h1 h2
      · rcases trichotomous_of r c₁ c₂ with hlt | rfl | hgt
        · exact ((ih c₂ hc₂).2.2.2 (Φ c₁) (Or.inr ⟨⟨c₁, hlt⟩, rfl⟩)).unique h1.symm h2.symm
        · exact absurd rfl hne
        · exact ((ih c₁ hc₁).2.2.2 (Φ c₂) (Or.inr ⟨⟨c₂, hgt⟩, rfl⟩)).unique h1 h2
    have hcond : #(PrevOf a) < #R ∧ (∀ f ∈ PrevOf a, f zero = zero ∧ f one ≠ a.1) ∧
        FamSubtransversal (diagFam ∪ PrevOf a) (diagFam ∪ PrevOf a) :=
      ⟨hPrev_lt, hPrev_prop, hsubtr⟩
    have hΦa : Φ a = Classical.choose (hstep a (PrevOf a) hPrev_lt hPrev_prop hsubtr) := by
      rw [hΦ_eq a]
      exact dite_eq_left hcond
    have hspec := Classical.choose_spec (hstep a (PrevOf a) hPrev_lt hPrev_prop hsubtr)
    rw [← hΦa] at hspec
    refine ⟨hspec.1, hspec.2.1, fun hne hall => hspec.2.2.1 hne ?_, hspec.2.2.2⟩
    rintro f ⟨⟨c, hca⟩, rfl⟩
    exact hall c hca
  -- Define `mul x a`.
  let mul : R → R → R := fun x a =>
    if ha0 : a = zero then zero
    else if ha1 : a = one then x
    else Φ ⟨a, ha0, ha1⟩ x
  have hmul_zero : ∀ x, mul x zero = zero := fun x => dite_eq_left rfl
  have hmul_one : ∀ x, mul x one = x := fun x => by
    dsimp only [mul]; rw [dite_eq_right h01.symm, dite_eq_left rfl]
  have hmul_circ : ∀ (x : R) (a : Rcirc), mul x a.1 = Φ a x := fun x a => by
    dsimp only [mul]; rw [dite_eq_right a.2.1, dite_eq_right a.2.2]
  let hB : Biloop R :=
    { add := add
      mul := mul
      zero := zero
      one := one
      zero_ne_one := h01
      bl0 := fun x => ⟨(hloop.1 x).2, (hloop.1 x).1⟩
      bl1 := fun a b => ⟨hloop.2.1 a b, hloop.2.2 a b⟩
      bl2 := fun x => by
        refine ⟨hmul_zero x, ?_, hmul_one x, ?_⟩
        · by_cases hx0 : x = zero
          · rw [hx0]; exact hmul_zero zero
          · by_cases hx1 : x = one
            · rw [hx1]; exact hmul_one zero
            · rw [hmul_circ zero ⟨x, hx0, hx1⟩]; exact (hind ⟨x, hx0, hx1⟩).1
        · by_cases hx0 : x = zero
          · rw [hx0]; exact hmul_zero one
          · by_cases hx1 : x = one
            · rw [hx1]; exact hmul_one one
            · rw [hmul_circ one ⟨x, hx0, hx1⟩]; exact (hind ⟨x, hx0, hx1⟩).2.1
      bl3 := fun a ha0 b => by
        constructor
        · by_cases ha1 : a = one
          · subst ha1
            refine ⟨b, hmul_one b, fun x hx => (hmul_one x).symm.trans hx⟩
          · let ac : Rcirc := ⟨a, ha0, ha1⟩
            refine ⟨(Φ ac).symm b, ?_, ?_⟩
            · change mul ((Φ ac).symm b) ac.1 = b
              rw [hmul_circ _ ac, Equiv.apply_symm_apply]
            · intro x hx
              rw [hmul_circ x ac] at hx
              exact (Φ ac).injective (hx.trans ((Φ ac).apply_symm_apply b).symm)
        · -- Unique `y` with `mul a y = b`.
          have huniq : ∀ y₁ y₂ : R, mul a y₁ = b → mul a y₂ = b → y₁ = y₂ := by
            intro y₁ y₂ h1 h2
            by_contra hne
            by_cases hy10 : y₁ = zero
            · subst hy10
              rw [hmul_zero] at h1; subst h1
              by_cases hy21 : y₂ = one
              · subst hy21; rw [hmul_one] at h2; exact ha0 h2
              · let y2c : Rcirc := ⟨y₂, Ne.symm hne, hy21⟩
                rw [hmul_circ a y2c] at h2
                exact ha0 ((Φ y2c).injective (h2.trans (hind y2c).1.symm))
            · by_cases hy20 : y₂ = zero
              · subst hy20
                rw [hmul_zero] at h2; subst h2
                by_cases hy11 : y₁ = one
                · subst hy11; rw [hmul_one] at h1; exact ha0 h1
                · let y1c : Rcirc := ⟨y₁, hy10, hy11⟩
                  rw [hmul_circ a y1c] at h1
                  exact ha0 ((Φ y1c).injective (h1.trans (hind y1c).1.symm))
              · by_cases hy11 : y₁ = one
                · subst hy11
                  have hy21 : y₂ ≠ y₁ := Ne.symm hne
                  let y2c : Rcirc := ⟨y₂, hy20, hy21⟩
                  rw [hmul_one] at h1
                  rw [hmul_circ a y2c, ← h1] at h2
                  have htr := (hind y2c).2.2.2 (addEquiv zero) (Or.inl ⟨zero, rfl⟩)
                  have h0 : Φ y2c zero = addEquiv zero zero :=
                    (hind y2c).1.trans (by rw [hdiag_zero]; rfl)
                  have ha : Φ y2c a = addEquiv zero a := h2.trans (by rw [hdiag_zero]; rfl)
                  exact ha0 (htr.unique ha h0)
                · by_cases hy21 : y₂ = one
                  · subst hy21
                    let y1c : Rcirc := ⟨y₁, hy10, hy11⟩
                    rw [hmul_one] at h2
                    rw [hmul_circ a y1c, ← h2] at h1
                    have htr := (hind y1c).2.2.2 (addEquiv zero) (Or.inl ⟨zero, rfl⟩)
                    have h0 : Φ y1c zero = addEquiv zero zero :=
                      (hind y1c).1.trans (by rw [hdiag_zero]; rfl)
                    have ha : Φ y1c a = addEquiv zero a := h1.trans (by rw [hdiag_zero]; rfl)
                    exact ha0 (htr.unique ha h0)
                  · let y1c : Rcirc := ⟨y₁, hy10, hy11⟩
                    let y2c : Rcirc := ⟨y₂, hy20, hy21⟩
                    rw [hmul_circ a y1c] at h1
                    rw [hmul_circ a y2c] at h2
                    rcases trichotomous_of r y1c y2c with hlt | heq | hgt
                    · have htr := (hind y2c).2.2.2 (Φ y1c) (Or.inr ⟨⟨y1c, hlt⟩, rfl⟩)
                      exact ha0 (htr.unique (h2.trans h1.symm)
                      ((hind y2c).1.trans (hind y1c).1.symm))
                    · exact hne (congrArg Subtype.val heq)
                    · have htr := (hind y1c).2.2.2 (Φ y2c) (Or.inr ⟨⟨y2c, hgt⟩, rfl⟩)
                      exact ha0 (htr.unique (h1.trans h2.symm)
                      ((hind y1c).1.trans (hind y2c).1.symm))
          suffices hex : ∃ y : R, mul a y = b by
            obtain ⟨y, hy⟩ := hex
            exact ⟨y, hy, fun y' hy' => huniq y' y hy' hy⟩
          by_cases hb0 : b = zero
          · subst hb0; exact ⟨b, hmul_zero a⟩
          · by_cases ha1 : a = one
            · subst ha1
              refine ⟨b, ?_⟩
              by_cases hb1 : b = a
              · subst hb1; exact hmul_one b
              · rw [hmul_circ a ⟨b, hb0, hb1⟩]; exact (hind ⟨b, hb0, hb1⟩).2.1
            · by_cases hba : b = a
              · subst hba; exact ⟨one, hmul_one b⟩
              · obtain ⟨c, hc⟩ := henum_surj (⟨a, ha0, ha1⟩, ⟨b, hb0⟩)
                by_cases hex_lt : ∃ d : Rcirc, r d c ∧ Φ d a = b
                · obtain ⟨d, _, hd⟩ := hex_lt
                  exact ⟨d.1, (hmul_circ a d).trans hd⟩
                · push Not at hex_lt
                  have hΦc := (hind c).2.2.1 (by rw [hc]; exact hba)
                    (fun d hdc => by rw [hc]; exact hex_lt d hdc)
                  rw [hc] at hΦc
                  exact ⟨c.1, (hmul_circ a c).trans hΦc⟩ }
  refine ⟨hB, rfl, rfl, rfl, ?_⟩
  intro a ha1 b
  by_cases ha0 : a = zero
  · subst ha0
    obtain ⟨x, hx, huniq⟩ := hloop.2.1 b a
    refine ⟨x, (hmul_zero x).trans hx.symm, fun x' hx' =>
      huniq x' ((hmul_zero x').symm.trans hx').symm⟩
  · let ac : Rcirc := ⟨a, ha0, ha1⟩
    obtain ⟨x, hx, huniq⟩ := (hind ac).2.2.2 (addEquiv b) (Or.inl ⟨b, rfl⟩)
    refine ⟨x, (hmul_circ x ac).trans hx, fun x' hx' =>
      huniq x' ((hmul_circ x' ac).symm.trans hx')⟩

/-! ### Corollaries 27.7.13 and 27.7.14 -/

/-- Corollary 27.7.13 (Wilker, 1964): For any infinite loop `(R, add)` with neutral element `zero`
and `one ≠ zero`, there exists a ternar `M` on `R` with `M.zero = zero`, `M.one = one`, and
`M.plus = add`. -/
theorem exists_ternar_plus_of_isLoop {R : Type u} [Infinite R]
    (add : R → R → R) (zero one : R) (hloop : IsLoop add zero) (h01 : zero ≠ one) :
    ∃ M : Ternar R, M.zero = zero ∧ M.one = one ∧ M.plus = add := by
  obtain ⟨B, hadd, hz, ho, hconc⟩ := exists_concurrent_biloop_of_isLoop add zero one hloop h01
  obtain ⟨M, hM⟩ := B.isPlanar_iff_of_infinite.mpr hconc
  refine ⟨M, ?_, ?_, ?_⟩
  · exact (congrArg Biloop.zero hM).trans hz
  · exact (congrArg Biloop.one hM).trans ho
  · exact (congrArg Biloop.add hM).trans hadd

/-- Corollary 27.7.14: For any infinite set `R` with `zero ≠ one` and two loop operations
`add`, `puls` with neutral element `zero` such that `add one x = puls one x` for all `x`,
there exists a ternar `M` on `R` with `M.zero = zero`, `M.one = one`, `M.plus = add`, and
`M.puls = puls`. -/
theorem exists_ternar_plus_puls_of_isLoop {R : Type u} [Infinite R]
    (add puls : R → R → R) (zero one : R)
    (hadd : IsLoop add zero) (hpuls : IsLoop puls zero) (h01 : zero ≠ one)
    (hp1p : ∀ x : R, add one x = puls one x) :
    ∃ M : Ternar R, M.zero = zero ∧ M.one = one ∧ M.plus = add ∧ M.puls = puls := by
  obtain ⟨B, hBadd, hBz, hBo, hconc⟩ := exists_concurrent_biloop_of_isLoop add zero one hadd h01
  let L : Triloop R :=
    { add := add
      puls := puls
      mul := B.mul
      zero := zero
      one := one
      zero_ne_one := h01
      tl0 := fun x => ⟨(hadd.1 x).2, (hadd.1 x).1⟩
      tl1 := fun a b => ⟨hadd.2.1 a b, hadd.2.2 a b⟩
      tl2 := fun x => ⟨(hpuls.1 x).2, (hpuls.1 x).1⟩
      tl3 := fun a b => ⟨hpuls.2.1 a b, hpuls.2.2 a b⟩
      tl4 := hBz ▸ hBo ▸ B.bl2
      tl5 := hBz ▸ B.bl3 }
  have hL_conc : L.IsConcurrent := by
    intro a ha1 b
    have h1 := hconc a (hBo.symm ▸ ha1) b
    simpa [L, hBadd] using h1
  obtain ⟨M, hM⟩ := L.isPlanar_iff_of_infinite.mpr ⟨hp1p, hL_conc⟩
  exact ⟨M, congrArg Triloop.zero hM, congrArg Triloop.one hM,
    congrArg Triloop.add hM, congrArg Triloop.puls hM⟩

/-! ### Proposition 27.7.15 and Corollary 27.7.16 -/

/-- Proposition 27.7.15: For every infinite 0-loop `(R, mul)` with `zero ≠ one`, there exists
a binary operation `add` turning `(R, add, mul, zero, one)` into a concurrent biloop. -/
theorem exists_concurrent_biloop_of_isZeroLoop {R : Type u} [Infinite R]
    (mul : R → R → R) (zero one : R) (hzloop : IsZeroLoop mul zero one) (h01 : zero ≠ one) :
    ∃ B : Biloop R, B.mul = mul ∧ B.zero = zero ∧ B.one = one ∧ B.IsConcurrent := by
  classical
  have hinf : ℵ₀ ≤ #R := Cardinal.aleph0_le_mk R
  let Rstar := {a : R // a ≠ zero}
  have hRstar_mk : #Rstar = #R := by
    have h1 : #Rstar + 1 = #R := by
      have heq : #Rstar = #((Set.univ : Set R) \ {zero} : Set R) :=
        Cardinal.mk_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, Set.mem_univ x, hx⟩
            invFun := fun ⟨x, _, hx⟩ => ⟨x, hx⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, mk_sdiff_singleton_eq_sub_one (Set.mem_univ zero), Cardinal.mk_univ,
        cardSubOne_add_one (one_le_aleph0.trans hinf)]
    have hRstar_inf : ℵ₀ ≤ #Rstar := by
      by_contra hlt; push Not at hlt
      exact not_lt_of_ge hinf (h1 ▸ Cardinal.add_lt_aleph0 hlt Cardinal.one_lt_aleph0)
    rw [← h1, Cardinal.add_eq_left hRstar_inf (one_le_aleph0.trans hRstar_inf)]
  -- Surjection `enum : Rstar → Rstar × R` with `(enum a).2 ≠ a.1`.
  have hex_enum : ∃ enum : Rstar → Rstar × R,
      Function.Surjective enum ∧ ∀ a : Rstar, (enum a).2 ≠ a.1 := by
    have hprod_mk : #((Rstar × R) × R) = #Rstar := by
      simp only [Cardinal.mk_prod, Cardinal.lift_id, hRstar_mk, Cardinal.mul_eq_self hinf]
    obtain ⟨e⟩ := Cardinal.eq.mp hprod_mk
    have hpick : ∀ p : Rstar × R, ∃ r : R, p.2 ≠ (e (p, r)).1 := by
      intro p
      let bad : Set R := {r : R | (e (p, r)).1 = p.2}
      have hbad_le : #bad ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        intro r₁ hr₁ r₂ hr₂
        exact (Prod.mk.inj (e.injective (Subtype.ext (hr₁.trans hr₂.symm)))).2
      have hne : (Set.univ \ bad).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hle : #R ≤ 1 := by
          rw [← Cardinal.mk_univ]; exact (Cardinal.mk_le_mk_of_subset hempty).trans hbad_le
        exact not_lt_of_ge hle (Cardinal.one_lt_aleph0.trans_le hinf)
      obtain ⟨r, _, hr_not⟩ := hne
      exact ⟨r, fun h => hr_not h.symm⟩
    let chosen (p : Rstar × R) : Rstar := e (p, Classical.choose (hpick p))
    let enum : Rstar → Rstar × R := fun a =>
      if h : ∃ p : Rstar × R, chosen p = a then Classical.choose h
      else (⟨one, h01.symm⟩, zero)
    refine ⟨enum, ?_, ?_⟩
    · intro p
      refine ⟨chosen p, ?_⟩
      have hex : ∃ p' : Rstar × R, chosen p' = chosen p := ⟨p, rfl⟩
      dsimp only [enum]
      rw [dite_eq_left hex]
      exact (Prod.mk.inj (e.injective (Classical.choose_spec hex))).1
    · intro a
      dsimp only [enum]
      split_ifs with h
      · have hspec :
        (e (Classical.choose h, Classical.choose (hpick (Classical.choose h)))).1 = a.1 :=
          congrArg Subtype.val (Classical.choose_spec h)
        have hp := Classical.choose_spec (hpick (Classical.choose h))
        rwa [hspec] at hp
      · exact a.2.symm
  obtain ⟨enum, henum_surj, henum_good⟩ := hex_enum
  -- Multiplicative bijections `Ψ_c : x ↦ mul x c` for `c ≠ 0`.
  let mulEquiv (c : R) (hc : c ≠ zero) : R ≃ R :=
    { toFun := fun x => mul x c
      invFun := fun y => Classical.choose (hzloop.2.2 c hc y).1.exists
      left_inv := fun x => (hzloop.2.2 c hc (mul x c)).1.unique
        (Classical.choose_spec (hzloop.2.2 c hc (mul x c)).1.exists) rfl
      right_inv := fun y => Classical.choose_spec (hzloop.2.2 c hc y).1.exists }
  let mulFam : Set (R ≃ R) := {f | ∃ (c : R) (hc : c ≠ zero), f = mulEquiv c hc}
  have hmul_id : mulEquiv one h01.symm = Equiv.refl R := by
    ext x; exact (hzloop.1 x).2
  have hmul_subtr : FamSubtransversal mulFam mulFam := by
    rintro f ⟨a, ha, rfl⟩ g ⟨c, hc, rfl⟩ hne x₁ x₂ h1 h2
    have hac : a ≠ c := fun h => hne (by subst h; rfl)
    have hzero : ∀ x : R, mul x a = mul x c → x = zero := fun x hx => by
      by_contra hx0
      exact hac ((hzloop.2.2 x hx0 (mul x a)).2.unique rfl hx.symm)
    exact (hzero x₁ h1).trans (hzero x₂ h2).symm
  obtain ⟨r, hr_wo, hr_ord⟩ := exists_wellOrder_ord Rstar
  -- One step: given a small parallel family `𝒜₀` containing `id` with `f 0 ≠ a.1`,
  -- `𝒜₀ ⊥ (mulFam \ {id})`, construct `Φ_a : R ≃ R`.
  have hstep : ∀ (a : Rstar) (𝒜₀ : Set (R ≃ R)),
      #𝒜₀ < #R →
      Equiv.refl R ∈ 𝒜₀ →
      (∀ f ∈ 𝒜₀, f zero ≠ a.1) →
      FamParallel 𝒜₀ 𝒜₀ →
      FamSubtransversal (𝒜₀ ∪ mulFam) (𝒜₀ ∪ mulFam) →
      ∃ Φ : R ≃ R,
        Φ zero = a.1 ∧
        ((∀ f ∈ 𝒜₀, f (enum a).1.1 ≠ (enum a).2) → Φ (enum a).1.1 = (enum a).2) ∧
        (∀ f ∈ 𝒜₀, ∀ x : R, Φ x ≠ f x) ∧
        (∀ c : R, (hc0 : c ≠ zero) → c ≠ one → ∃! x : R, Φ x = mulEquiv c hc0 x) := by
    intro a 𝒜₀ h𝒜₀_lt hid_mem h𝒜₀_0 h𝒜₀_par hsubtr
    let xa := (enum a).1.1
    let ya := (enum a).2
    have hxa0 : xa ≠ zero := (enum a).1.2
    have hyaa : ya ≠ a.1 := henum_good a
    have hsup : ∃ μ : Cardinal.{u}, μ < #R ∧
        ∀ p : R × R, (∀ f ∈ 𝒜₀, f p.1 ≠ p.2) →
          #{f : ↥(𝒜₀ ∪ mulFam) | f.1 p.1 = p.2} ≤ μ := by
      refine ⟨1, Cardinal.one_lt_aleph0.trans_le hinf, fun p hp => ?_⟩
      rw [Cardinal.mk_le_one_iff_set_subsingleton]
      rintro ⟨f, hf⟩ h1 ⟨g, hg⟩ h2
      apply Subtype.ext
      have hfM : f ∈ mulFam := hf.elim (fun h => absurd h1 (hp f h)) id
      have hgM : g ∈ mulFam := hg.elim (fun h => absurd h2 (hp g h)) id
      rcases hfM with ⟨c₁, hc₁, rfl⟩
      rcases hgM with ⟨c₂, hc₂, rfl⟩
      have hp1 : p.1 ≠ zero := by
        intro h0
        have hp2 : p.2 = zero := h1.symm.trans (h0 ▸ (hzloop.2.1 c₁).2)
        exact hp (Equiv.refl R) hid_mem (h0.trans hp2.symm)
      have hc : c₁ = c₂ := (hzloop.2.2 p.1 hp1 p.2).2.unique h1 h2
      subst hc; rfl
    have hmul_not_𝒜₀ : ∀ (c : R) (hc0 : c ≠ zero), c ≠ one → mulEquiv c hc0 ∉ 𝒜₀ := by
      intro c hc0 hc1 hmem
      have h0 : mulEquiv c hc0 zero = Equiv.refl R zero := (hzloop.2.1 c).2
      have hne : mulEquiv c hc0 ≠ Equiv.refl R := by
        intro h
        have h1 : mul one c = one := congrArg (fun f => f one) h
        exact hc1 ((hzloop.1 c).1.symm.trans h1)
      exact h𝒜₀_par _ hmem _ hid_mem hne zero h0
    by_cases hcov : ∃ f ∈ 𝒜₀, f xa = ya
    · let φ : Set (R × R) := {(zero, a.1)}
      have hφ_inj : IsPartialInj φ :=
        ⟨fun _ _ _ h1 h2 => (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm,
        fun _ _ _ h1 h2 => (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm⟩
      have hφ_disj : ∀ p ∈ φ, ∀ f ∈ 𝒜₀, f p.1 ≠ p.2 := by
        rintro _ rfl f hf; exact h𝒜₀_0 f hf
      have hφ_subtr : PartSubtransversal φ (𝒜₀ ∪ mulFam) := by
        rintro _ _ _ rfl _ rfl _ _; rfl
      obtain ⟨Φ, hΦ_ext, hΦ_disj, hΦ_tr⟩ := exists_bijection_extending Set.subset_union_left
        hsubtr h𝒜₀_lt hsup hφ_inj
        (by rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hinf)
        hφ_disj hφ_subtr
      refine ⟨Φ, hΦ_ext _ rfl, fun hall => ?_, hΦ_disj, fun c hc0 hc1 =>
        hΦ_tr _ ⟨Or.inr ⟨c, hc0, rfl⟩, hmul_not_𝒜₀ c hc0 hc1⟩⟩
      obtain ⟨f, hf, hfx⟩ := hcov
      exact absurd hfx (hall f hf)
    · push Not at hcov
      let φ : Set (R × R) := {(zero, a.1), (xa, ya)}
      have hφ_inj : IsPartialInj φ := by
        refine ⟨?_, ?_⟩
        · intro x y₁ y₂ h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
          · exact absurd ((Prod.mk.inj h1).1.symm.trans (Prod.mk.inj h2).1) hxa0.symm
          · exact absurd ((Prod.mk.inj h2).1.symm.trans (Prod.mk.inj h1).1) hxa0.symm
          · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · intro x₁ x₂ y h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
          · exact absurd ((Prod.mk.inj h1).2.symm.trans (Prod.mk.inj h2).2) hyaa.symm
          · exact absurd ((Prod.mk.inj h2).2.symm.trans (Prod.mk.inj h1).2) hyaa.symm
          · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
      have hφ_disj : ∀ p ∈ φ, ∀ f ∈ 𝒜₀, f p.1 ≠ p.2 := by
        rintro p (rfl | rfl) f hf
        · exact h𝒜₀_0 f hf
        · exact hcov f hf
      have hφ_subtr : PartSubtransversal φ (𝒜₀ ∪ mulFam) := by
        intro f hf p₁ hp₁ p₂ hp₂ h1 h2
        rcases hf with hf0 | ⟨c, hc, rfl⟩
        · exact absurd h1.symm (hφ_disj p₁ hp₁ f hf0)
        · rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
          · rfl
          · exact absurd (h1.trans (hzloop.2.1 c).2) a.2
          · exact absurd (h2.trans (hzloop.2.1 c).2) a.2
          · rfl
      obtain ⟨Φ, hΦ_ext, hΦ_disj, hΦ_tr⟩ := exists_bijection_extending Set.subset_union_left
        hsubtr h𝒜₀_lt hsup hφ_inj
        (lt_of_le_of_lt (mk_pair_le_two _ _) (lt_of_lt_of_le (by norm_num) hinf))
        hφ_disj hφ_subtr
      exact ⟨Φ, hΦ_ext _ (Or.inl rfl), fun _ => hΦ_ext _ (Or.inr rfl), hΦ_disj,
        fun c hc0 hc1 => hΦ_tr _ ⟨Or.inr ⟨c, hc0, rfl⟩, hmul_not_𝒜₀ c hc0 hc1⟩⟩
  -- Transfinite recursion along `(Rstar, r)`.
  let recF : ∀ a : Rstar, (∀ c : Rstar, r c a → R ≃ R) → R ≃ R := fun a prev =>
    let 𝒜₀ : Set (R ≃ R) := insert (Equiv.refl R) {f | ∃ c : {c : Rstar | r c a}, f = prev c.1 c.2}
    if h : #𝒜₀ < #R ∧ Equiv.refl R ∈ 𝒜₀ ∧ (∀ f ∈ 𝒜₀, f zero ≠ a.1) ∧
        FamParallel 𝒜₀ 𝒜₀ ∧ FamSubtransversal (𝒜₀ ∪ mulFam) (𝒜₀ ∪ mulFam) then
      Classical.choose (hstep a 𝒜₀ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    else
      Equiv.refl R
  let Φ : Rstar → (R ≃ R) := WellFounded.fix (IsWellOrder.wf (r := r)) recF
  have hΦ_eq : ∀ a : Rstar, Φ a = recF a (fun c _ => Φ c) :=
    fun a => WellFounded.fix_eq (IsWellOrder.wf (r := r)) recF a
  let PrevOf (a : Rstar) : Set (R ≃ R) :=
    insert (Equiv.refl R) {f | ∃ c : {c : Rstar | r c a}, f = Φ c.1}
  have hind : ∀ a : Rstar,
      Φ a zero = a.1 ∧
      ((∀ f ∈ PrevOf a, f (enum a).1.1 ≠ (enum a).2) → Φ a (enum a).1.1 = (enum a).2) ∧
      (∀ f ∈ PrevOf a, ∀ x : R, Φ a x ≠ f x) ∧
      (∀ c : R, (hc0 : c ≠ zero) → c ≠ one → ∃! x : R, Φ a x = mulEquiv c hc0 x) := by
    intro a
    induction a using (IsWellOrder.wf (r := r)).induction with
    | h a ih =>
    have h𝒜₀_lt : #(PrevOf a) < #R := by
      have hle : #{f | ∃ c : {c : Rstar | r c a}, f = Φ c.1} ≤ #{c : Rstar | r c a} := by
        have heq : {f | ∃ c : {c : Rstar | r c a}, f = Φ c.1} =
            (fun c : {c : Rstar | r c a} => Φ c.1) '' Set.univ := by
          ext f; simp [eq_comm]
        rw [heq]
        exact Cardinal.mk_image_le.trans (by rw [Cardinal.mk_univ])
      have hlt : #{c : Rstar | r c a} < #R := by
        rw [← hRstar_mk]; exact mk_initSeg_lt hr_ord a
      exact lt_of_le_of_lt Cardinal.mk_insert_le
        (Cardinal.add_lt_of_lt hinf (lt_of_le_of_lt hle hlt) (Cardinal.one_lt_aleph0.trans_le hinf))
    have h𝒜₀_0 : ∀ f ∈ PrevOf a, f zero ≠ a.1 := by
      rintro f (rfl | ⟨⟨c, hca⟩, rfl⟩)
      · exact a.2.symm
      · intro h
        have hca_eq : c = a := Subtype.ext ((ih c hca).1.symm.trans h)
        exact irrefl_of r c (hca_eq ▸ hca)
    have h𝒜₀_par : FamParallel (PrevOf a) (PrevOf a) := by
      rintro f (rfl | ⟨⟨c₁, hc₁⟩, rfl⟩) g (rfl | ⟨⟨c₂, hc₂⟩, rfl⟩) hne x
      · exact absurd rfl hne
      · exact ((ih c₂ hc₂).2.2.1 _ (Or.inl rfl) x).symm
      · exact (ih c₁ hc₁).2.2.1 _ (Or.inl rfl) x
      · rcases trichotomous_of r c₁ c₂ with hlt | rfl | hgt
        · exact ((ih c₂ hc₂).2.2.1 (Φ c₁) (Or.inr ⟨⟨c₁, hlt⟩, rfl⟩) x).symm
        · exact absurd rfl hne
        · exact (ih c₁ hc₁).2.2.1 (Φ c₂) (Or.inr ⟨⟨c₂, hgt⟩, rfl⟩) x
    have hsubtr : FamSubtransversal (PrevOf a ∪ mulFam) (PrevOf a ∪ mulFam) := by
      intro f hf g hg hne x₁ x₂ h1 h2
      rcases hf with hf | ⟨c₁, hc₁, rfl⟩ <;> rcases hg with hg | ⟨c₂, hc₂, rfl⟩
      · exact absurd h1 (h𝒜₀_par f hf g hg hne x₁)
      · rcases hf with rfl | ⟨⟨d, hd⟩, rfl⟩
        · by_cases hc21 : c₂ = one
          · subst hc21; rw [hmul_id] at hne; exact absurd rfl hne
          · exact hmul_subtr (mulEquiv one h01.symm) ⟨one, h01.symm, rfl⟩
              (mulEquiv c₂ hc₂) ⟨c₂, hc₂, rfl⟩ (hmul_id.symm ▸ hne) x₁ x₂
              (hmul_id.symm ▸ h1) (hmul_id.symm ▸ h2)
        · by_cases hc21 : c₂ = one
          · subst hc21; rw [hmul_id] at h1
            exact absurd h1 ((ih d hd).2.2.1 _ (Or.inl rfl) x₁)
          · exact ((ih d hd).2.2.2 c₂ hc₂ hc21).unique h1 h2
      · rcases hg with rfl | ⟨⟨d, hd⟩, rfl⟩
        · by_cases hc11 : c₁ = one
          · subst hc11; rw [hmul_id] at hne; exact absurd rfl hne
          · exact hmul_subtr (mulEquiv c₁ hc₁) ⟨c₁, hc₁, rfl⟩
              (mulEquiv one h01.symm) ⟨one, h01.symm, rfl⟩ (hmul_id.symm ▸ hne) x₁ x₂
              (hmul_id.symm ▸ h1) (hmul_id.symm ▸ h2)
        · by_cases hc11 : c₁ = one
          · subst hc11; rw [hmul_id] at h1
            exact absurd h1.symm ((ih d hd).2.2.1 _ (Or.inl rfl) x₁)
          · exact ((ih d hd).2.2.2 c₁ hc₁ hc11).unique h1.symm h2.symm
      · exact hmul_subtr _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ hne x₁ x₂ h1 h2
    have hcond : #(PrevOf a) < #R ∧ Equiv.refl R ∈ PrevOf a ∧
        (∀ f ∈ PrevOf a, f zero ≠ a.1) ∧ FamParallel (PrevOf a) (PrevOf a) ∧
        FamSubtransversal (PrevOf a ∪ mulFam) (PrevOf a ∪ mulFam) :=
      ⟨h𝒜₀_lt, Or.inl rfl, h𝒜₀_0, h𝒜₀_par, hsubtr⟩
    have hΦa : Φ a =
      Classical.choose (hstep a (PrevOf a) h𝒜₀_lt (Or.inl rfl) h𝒜₀_0 h𝒜₀_par hsubtr) := by
      rw [hΦ_eq a]
      exact dite_eq_left hcond
    have hspec :=
      Classical.choose_spec (hstep a (PrevOf a) h𝒜₀_lt (Or.inl rfl) h𝒜₀_0 h𝒜₀_par hsubtr)
    rwa [← hΦa] at hspec
  -- Define `add x a`.
  let add : R → R → R := fun x a =>
    if ha : a = zero then x else Φ ⟨a, ha⟩ x
  have hadd_zero : ∀ x, add x zero = x := fun x => dite_eq_left rfl
  have hadd_ne : ∀ (x : R) (a : Rstar), add x a.1 = Φ a x := fun x a => dite_eq_right a.2
  let hB : Biloop R :=
    { add := add
      mul := mul
      zero := zero
      one := one
      zero_ne_one := h01
      bl0 := fun x => by
        refine ⟨hadd_zero x, ?_⟩
        by_cases hx : x = zero
        · subst hx; exact hadd_zero x
        · rw [hadd_ne zero ⟨x, hx⟩]; exact (hind ⟨x, hx⟩).1
      bl1 := fun a b => by
        constructor
        · by_cases ha : a = zero
          · subst ha
            exact ⟨b, hadd_zero b, fun x hx => (hadd_zero x).symm.trans hx⟩
          · let as : Rstar := ⟨a, ha⟩
            refine ⟨(Φ as).symm b, ?_, ?_⟩
            · change add ((Φ as).symm b) as.1 = b
              rw [hadd_ne _ as, Equiv.apply_symm_apply]
            · intro x hx
              rw [hadd_ne x as] at hx
              exact (Φ as).injective (hx.trans ((Φ as).apply_symm_apply b).symm)
        · -- Unique `y` with `add a y = b`.
          have huniq : ∀ y₁ y₂ : R, add a y₁ = b → add a y₂ = b → y₁ = y₂ := by
            intro y₁ y₂ h1 h2
            by_contra hne
            by_cases hy1 : y₁ = zero
            · subst hy1
              rw [hadd_zero] at h1
              let y2s : Rstar := ⟨y₂, Ne.symm hne⟩
              rw [hadd_ne a y2s, ← h1] at h2
              exact (hind y2s).2.2.1 (Equiv.refl R) (Or.inl rfl) a h2
            · by_cases hy2 : y₂ = zero
              · subst hy2
                rw [hadd_zero] at h2
                let y1s : Rstar := ⟨y₁, hy1⟩
                rw [hadd_ne a y1s, ← h2] at h1
                exact (hind y1s).2.2.1 (Equiv.refl R) (Or.inl rfl) a h1
              · let y1s : Rstar := ⟨y₁, hy1⟩
                let y2s : Rstar := ⟨y₂, hy2⟩
                rw [hadd_ne a y1s] at h1
                rw [hadd_ne a y2s] at h2
                rcases trichotomous_of r y1s y2s with hlt | heq | hgt
                · exact (hind y2s).2.2.1 (Φ y1s) (Or.inr ⟨⟨y1s, hlt⟩, rfl⟩) a (h2.trans h1.symm)
                · exact hne (congrArg Subtype.val heq)
                · exact (hind y1s).2.2.1 (Φ y2s) (Or.inr ⟨⟨y2s, hgt⟩, rfl⟩) a (h1.trans h2.symm)
          suffices hex : ∃ y : R, add a y = b by
            obtain ⟨y, hy⟩ := hex
            exact ⟨y, hy, fun y' hy' => huniq y' y hy' hy⟩
          by_cases ha0 : a = zero
          · subst ha0
            refine ⟨b, ?_⟩
            by_cases hb0 : b = a
            · subst hb0; exact hadd_zero b
            · rw [hadd_ne a ⟨b, hb0⟩]; exact (hind ⟨b, hb0⟩).1
          · by_cases hba : b = a
            · subst hba; exact ⟨zero, hadd_zero b⟩
            · obtain ⟨c, hc⟩ := henum_surj (⟨a, ha0⟩, b)
              by_cases hex_lt : ∃ d : Rstar, r d c ∧ Φ d a = b
              · obtain ⟨d, _, hd⟩ := hex_lt
                exact ⟨d.1, (hadd_ne a d).trans hd⟩
              · push Not at hex_lt
                have hΦc := (hind c).2.1 (by
                  rintro f (rfl | ⟨⟨d, hdc⟩, rfl⟩)
                  · rw [hc]; exact Ne.symm hba
                  · rw [hc]; exact hex_lt d hdc)
                rw [hc] at hΦc
                exact ⟨c.1, (hadd_ne a c).trans hΦc⟩
      bl2 := fun x => ⟨(hzloop.2.1 x).1, (hzloop.2.1 x).2, (hzloop.1 x).2, (hzloop.1 x).1⟩
      bl3 := hzloop.2.2 }
  refine ⟨hB, rfl, rfl, rfl, ?_⟩
  intro a ha1 b
  by_cases ha0 : a = zero
  · subst ha0
    obtain ⟨x, hx, huniq⟩ := (hB.bl1 b a).1
    refine ⟨x, (hzloop.2.1 x).1.trans hx.symm,
      fun x' hx' => huniq x' ((hzloop.2.1 x').1.symm.trans hx').symm⟩
  · by_cases hb0 : b = zero
    · subst hb0
      refine ⟨b, (hzloop.2.1 a).2.trans (hadd_zero b).symm, ?_⟩
      intro x hx
      change mul x a = add x b at hx
      rw [hadd_zero] at hx
      by_contra hx0
      exact ha1 ((hzloop.2.2 x hx0 x).2.unique hx (hzloop.1 x).2)
    · let bs : Rstar := ⟨b, hb0⟩
      obtain ⟨x, hx, huniq⟩ := (hind bs).2.2.2 a ha0 ha1
      refine ⟨x, ((hadd_ne x bs).trans hx).symm, fun x' hx' =>
        huniq x' ((hadd_ne x' bs).symm.trans hx'.symm)⟩

/-- Corollary 27.7.16 (Wilker, 1964): For every infinite 0-loop `(R, mul)` with `zero ≠ one`,
there exists a ternar `M` on `R` with `M.zero = zero`, `M.one = one`, and `M.dot = mul`. -/
theorem exists_ternar_dot_of_isZeroLoop {R : Type u} [Infinite R]
    (mul : R → R → R) (zero one : R) (hzloop : IsZeroLoop mul zero one) (h01 : zero ≠ one) :
    ∃ M : Ternar R, M.zero = zero ∧ M.one = one ∧ M.dot = mul := by
  obtain ⟨B, hmul, hz, ho, hconc⟩ := exists_concurrent_biloop_of_isZeroLoop mul zero one hzloop h01
  obtain ⟨M, hM⟩ := B.isPlanar_iff_of_infinite.mpr hconc
  refine ⟨M, ?_, ?_, ?_⟩
  · exact (congrArg Biloop.zero hM).trans hz
  · exact (congrArg Biloop.one hM).trans ho
  · exact (congrArg Biloop.mul hM).trans hmul

end Liner
