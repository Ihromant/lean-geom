import LeanGeom.Liner.Axioms

/-!
# Regularity of 4-long Affine Liners (Chapter 4, §4.1)

Formalization of Theorem 4.1.1 and its supporting Claims 4.1.2–4.1.7:
every 4-long affine liner is Playfair and regular.
-/

open Set Cardinal

universe u

namespace Liner

section FourLongAffine

variable {X : Type u} [Liner X]

/-! ### Local helpers -/

private lemma proaffine_eq_of_inter_empty (hPro : IsProaffine X) {o x y p u₁ u₂ : X}
    (hp : p ∈ line x y \ line o x) (hu₁ : u₁ ∈ line o y) (hu₂ : u₂ ∈ line o y)
    (h₁ : line u₁ p ∩ line o x = ∅) (h₂ : line u₂ p ∩ line o x = ∅) : u₁ = u₂ := by
  rcases hPro o x y p hp with ⟨u₀, _, hall⟩
  have hEq : ∀ {u : X}, u ∈ line o y → line u p ∩ line o x = ∅ → u = u₀ := by
    intro u hu hdisj
    by_contra hne
    rcases hall u ⟨hu, hne⟩ with ⟨w, hw1, hw2⟩
    exact not_mem_of_inter_eq_empty hdisj hw1 hw2
  exact (hEq hu₁ h₁).trans (hEq hu₂ h₂).symm

private lemma proaffine_inter_nonempty_of_ne (hPro : IsProaffine X) {o x y p u v : X}
    (hp : p ∈ line x y \ line o x) (hu : u ∈ line o y) (hv : v ∈ line o y)
    (hu_disj : line u p ∩ line o x = ∅) (hvu : v ≠ u) :
    (line v p ∩ line o x).Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun hv_disj =>
    hvu (proaffine_eq_of_inter_empty hPro hp hv hu hv_disj hu_disj)

private lemma affine_exists_unique_disjoint (hAff : IsAffine X) {o x y p : X}
    (hp : p ∈ line x y \ line o x) :
    ∃! u : X, u ∈ line o y ∧ line u p ∩ line o x = ∅ := by
  rcases hAff o x y p hp with ⟨u, hu, hiff⟩
  exact ⟨u, ⟨hu, (hiff u hu).mp rfl⟩, fun v ⟨hv, hdisj⟩ => ((hiff v hv).mpr hdisj).symm⟩

omit [Liner X] in
private lemma exists_not_mem_triple_of_four_le {S : Set X} (h4 : (4 : Cardinal.{u}) ≤ #S)
    (a b c : X) : ∃ x ∈ S, x ≠ a ∧ x ≠ b ∧ x ≠ c := by
  by_contra h; push Not at h
  have hsub : S ⊆ ({a, b, c} : Set X) := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    · exact Or.inr (Or.inr (h x hx hxa hxb))
  exact not_lt_of_ge
    (h4.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_triple_le_three a b c)))
    (by norm_num)

omit [Liner X] in
private lemma exists_avoiding_point_and_two_subsingletons {S I J : Set X}
    (h4 : (4 : Cardinal.{u}) ≤ #S) (o : X) (hI : I.Subsingleton) (hJ : J.Subsingleton) :
    ∃ v ∈ S, v ≠ o ∧ v ∉ I ∧ v ∉ J := by
  have hI_sub : ∃ a : X, I ⊆ {a} := by
    rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨o, empty_subset _⟩
    · exact ⟨a, fun x hx => hI hx ha⟩
  have hJ_sub : ∃ b : X, J ⊆ {b} := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact ⟨o, empty_subset _⟩
    · exact ⟨b, fun x hx => hJ hx hb⟩
  rcases hI_sub with ⟨a, ha⟩
  rcases hJ_sub with ⟨b, hb⟩
  rcases exists_not_mem_triple_of_four_le h4 o a b with ⟨v, hvS, hvo, hva, hvb⟩
  exact ⟨v, hvS, hvo, fun hvI => hva (ha hvI), fun hvJ => hvb (hb hvJ)⟩

omit [Liner X] in
private lemma eq_quad_of_mk_eq_four {S : Set X} {x₁ x₂ x₃ x₄ : X}
    (hS : #S = 4) (hsub : ({x₁, x₂, x₃, x₄} : Set X) ⊆ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    S = {x₁, x₂, x₃, x₄} := by
  apply Subset.antisymm _ hsub
  intro y hyS
  by_contra hy_not
  have hfin : S.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (hS ▸ Cardinal.natCast_lt_aleph0)
  have hsub' : ({x₁, x₂, x₃, x₄} : Set X) ⊆ S \ {y} :=
    fun z hz => ⟨hsub hz, fun hzy => hy_not (hzy ▸ hz)⟩
  have h4le : (4 : Cardinal.{u}) ≤ #(S \ {y} : Set X) :=
    mk_quad_eq_four h12 h13 h14 h23 h24 h34 ▸ Cardinal.mk_le_mk_of_subset hsub'
  exact not_lt_of_ge h4le (hS ▸ mk_diff_singleton_lt hyS hfin)

omit [Liner X] in
private lemma exists_fourth_of_mk_eq_four {S : Set X} {x₁ x₂ x₃ : X}
    (hS : #S = 4) (h1 : x₁ ∈ S) (h2 : x₂ ∈ S) (h3 : x₃ ∈ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ x₄ ∈ S, x₄ ≠ x₁ ∧ x₄ ≠ x₂ ∧ x₄ ≠ x₃ ∧ S = {x₁, x₂, x₃, x₄} := by
  rcases exists_not_mem_triple_of_four_le (le_of_eq hS.symm) x₁ x₂ x₃ with
    ⟨x₄, hx₄S, h41, h42, h43⟩
  refine ⟨x₄, hx₄S, h41, h42, h43,
    eq_quad_of_mk_eq_four hS ?_ h12 h13 h41.symm h23 h42.symm h43.symm⟩
  intro z hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

/-! ### Claims 4.1.2–4.1.5 (3-regularity of 4-long affine liners) -/

/-- **Claim 4.1.2**: In a 4-long affine liner, if `o ∉ line a b`, `α ∈ line o a`,
`β ∈ line o b`, `c ∈ line a b`, and `line a b ∩ line α β = ∅ = line o c ∩ line α β`,
then `X` is 2-balanced of line size `4` and there exists `γ ∈ line o c ∩ line α b`
such that `line γ β ∩ line c b = ∅` and `line γ β ∩ line o a = ∅`. -/
theorem claim_4_1_2 (h4 : IsLong X 4) (hAff : IsAffine X)
    {o a b c α β : X} (ho : o ∉ line a b)
    (hα : α ∈ line o a) (hβ : β ∈ line o b) (hc : c ∈ line a b)
    (hab_αβ : line a b ∩ line α β = ∅) (hoc_αβ : line o c ∩ line α β = ∅) :
    IsKBalancedWith X 2 4 ∧
      ∃ γ ∈ line o c ∩ line α b,
        line γ β ∩ line c b = ∅ ∧ line γ β ∩ line o a = ∅ := by
  have hPro := isProaffine_of_isAffine hAff
  have hoa : o ≠ a := fun h => ho (h ▸ refl_left a b)
  have hob : o ≠ b := fun h => ho (h ▸ refl_right a b)
  have hoc : o ≠ c := fun h => ho (h ▸ hc)
  have hα_not_ab : α ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty hab_αβ h (refl_left α β)
  have hβ_not_ab : β ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty hab_αβ h (refl_right α β)
  have hα_not_oc : α ∉ line o c :=
    fun h => not_mem_of_inter_eq_empty hoc_αβ h (refl_left α β)
  have hβ_not_oc : β ∉ line o c :=
    fun h => not_mem_of_inter_eq_empty hoc_αβ h (refl_right α β)
  have hca : c ≠ a := fun h => hα_not_oc (h ▸ hα)
  have hcb : c ≠ b := fun h => hβ_not_oc (h ▸ hβ)
  have hab : a ≠ b := fun h => hca (by simpa [h, line_self] using hc)
  have hαo : α ≠ o := fun h => hα_not_oc (h ▸ refl_left o c)
  have hβo : β ≠ o := fun h => hβ_not_oc (h ▸ refl_left o c)
  have hβb : β ≠ b := fun h => hβ_not_ab (h ▸ refl_right a b)
  have hcb_eq_ab : line c b = line a b := line_eq_of_mem hc (refl_right a b) hcb
  have hca_eq_ab : line c a = line a b := line_eq_of_mem hc (refl_left a b) hca
  have hb_not_oa : b ∉ line o a :=
    fun hb => ho (line_eq_of_mem (refl_right o a) hb hab ▸ refl_left o a)
  have hβ_not_cb : β ∉ line c b := hcb_eq_ab ▸ hβ_not_ab
  -- Unique γ ∈ line o c with line γ β ∩ line c b = ∅
  rcases affine_exists_unique_disjoint hAff
      (o := c) (x := b) (y := o) (p := β) ⟨line_comm o b ▸ hβ, hβ_not_cb⟩ with
    ⟨γ, ⟨hγ_co, hγβ_cb⟩, hγ_uniq⟩
  have hγ_oc : γ ∈ line o c := line_comm c o ▸ hγ_co
  have hγ_not_αβ : γ ∉ line α β := fun h => not_mem_of_inter_eq_empty hoc_αβ hγ_oc h
  have hγ_not_ab : γ ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty (hcb_eq_ab ▸ hγβ_cb) (refl_left γ β) h
  have hγc : γ ≠ c := fun h => hγ_not_ab (h ▸ hc)
  have hγo : γ ≠ o := by
    intro h
    have hb_in : b ∈ line γ β := by
      rw [h, line_eq_of_mem (refl_left o b) hβ hβo.symm]; exact refl_right o b
    exact not_mem_of_inter_eq_empty hγβ_cb hb_in (refl_right c b)
  have hγβ_oa : line γ β ∩ line o a = ∅ := by
    by_contra hne
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨α', hα'_γβ, hα'_oa⟩
    have hα'β : α' ≠ β := by
      intro h
      have hβ_oa : β ∈ line o a := h ▸ hα'_oa
      have heq : line o b = line o a :=
        (line_eq_of_mem (refl_left o b) hβ hβo.symm).symm.trans
          (line_eq_of_mem (refl_left o a) hβ_oa hβo.symm)
      exact hb_not_oa (heq ▸ refl_right o b)
    have hline : line α' β = line γ β := line_eq_of_mem hα'_γβ (refl_right γ β) hα'β
    have hα'_eq : α' = α :=
      proaffine_eq_of_inter_empty hPro (o := a) (x := b) (y := o) (p := β)
        ⟨line_comm o b ▸ hβ, hβ_not_ab⟩ (line_comm o a ▸ hα'_oa) (line_comm o a ▸ hα)
        (by rw [hline, ← hcb_eq_ab]; exact hγβ_cb) (by rw [inter_comm]; exact hab_αβ)
    exact hγ_not_αβ (hα'_eq ▸ hline ▸ refl_left γ β)
  -- Unique v₀ ∈ line o c with line v₀ b ∩ line o a = ∅
  have hb_ac : b ∈ line a c := by
    rw [line_comm, hca_eq_ab]; exact refl_right a b
  rcases affine_exists_unique_disjoint hAff (o := o) (x := a) (y := c) (p := b)
      ⟨hb_ac, hb_not_oa⟩ with ⟨v₀, ⟨hv₀_oc, hv₀b_oa⟩, hv₀_uniq⟩
  -- Shared line equations for points on line o b and line o a
  have hb_βo : b ∈ line β o := by
    rw [line_comm, line_eq_of_mem (refl_left o b) hβ hβo.symm]; exact refl_right o b
  have hb_not_αβ : b ∉ line α β :=
    fun h => not_mem_of_inter_eq_empty hab_αβ (refl_right a b) h
  have hαo_eq : line α o = line o a := by
    rw [line_comm]; exact line_eq_of_mem (refl_left o a) hα hαo.symm
  have hγo_eq : line γ o = line o c := by
    rw [line_comm]; exact line_eq_of_mem (refl_left o c) hγ_oc hγo.symm
  -- Every p ∈ line o c \ {o, c, v₀} equals γ
  have h_only_γ : ∀ p ∈ line o c, p ≠ o → p ≠ c → p ≠ v₀ → p = γ := by
    intro p hp_oc hpo hpc hpv₀
    have hp_not_I : (line p b ∩ line o a).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hEmpty => hpv₀ (hv₀_uniq p ⟨hp_oc, hEmpty⟩)
    rcases hp_not_I with ⟨q, hq_pb, hq_oa⟩
    have hpb : p ≠ b := by
      intro h
      have heq : line o b = line o c := line_eq_of_mem (refl_left o c) (h ▸ hp_oc) hob
      exact hβ_not_oc (heq ▸ hβ)
    have hqa : q ≠ a := by
      intro h
      have hline : line a b = line p b := line_eq_of_mem (h ▸ hq_pb) (refl_right p b) hab
      have hp_ab : p ∈ line a b := hline ▸ refl_left p b
      have heq : line o c = line a b :=
        (line_eq_of_mem hp_oc (refl_right o c) hpc).symm.trans (line_eq_of_mem hp_ab hc hpc)
      exact ho (heq ▸ refl_left o c)
    have hqb : q ≠ b := fun h => hb_not_oa (h ▸ hq_oa)
    have hpb_eq_qb : line p b = line q b := (line_eq_of_mem hq_pb (refl_right p b) hqb).symm
    have hβ_not_pb : β ∉ line p b := by
      intro hβ_pb
      have hline : line o b = line p b :=
        (line_eq_of_mem hβ (refl_right o b) hβb).symm.trans
          (line_eq_of_mem hβ_pb (refl_right p b) hβb)
      have hp_ob : p ∈ line o b := hline ▸ refl_left p b
      have heq : line o c = line o b :=
        (line_eq_of_mem (refl_left o c) hp_oc hpo.symm).symm.trans
          (line_eq_of_mem (refl_left o b) hp_ob hpo.symm)
      exact hβ_not_oc (heq ▸ hβ)
    -- s ∈ line q b ∩ line α β
    rcases proaffine_inter_nonempty_of_ne hPro (o := α) (x := β) (y := o) (p := b)
        ⟨hb_βo, hb_not_αβ⟩ (hαo_eq.symm ▸ refl_right o a) (hαo_eq.symm ▸ hq_oa)
        hab_αβ hqa with ⟨s, hs_qb, hs_αβ⟩
    have hs_pb : s ∈ line p b := hpb_eq_qb ▸ hs_qb
    -- t ∈ line p b ∩ line γ β
    have hb_not_γβ : b ∉ line γ β :=
      fun h => not_mem_of_inter_eq_empty hγβ_cb h (refl_right c b)
    rcases proaffine_inter_nonempty_of_ne hPro (o := γ) (x := β) (y := o) (p := b)
        ⟨hb_βo, hb_not_γβ⟩ (hγo_eq.symm ▸ refl_right o c) (hγo_eq.symm ▸ hp_oc)
        (by rw [inter_comm]; exact hγβ_cb) hpc with ⟨t, ht_pb, ht_γβ⟩
    by_contra hpγ
    have hu_ex : (line p β ∩ line c b).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun hEmpty => hpγ (hγ_uniq p ⟨line_comm o c ▸ hp_oc, hEmpty⟩)
    rcases hu_ex with ⟨u, hu_pβ, hu_cb⟩
    have hub : u ≠ b := by
      intro h
      have hline : line p b = line p β := line_eq_of_mem (refl_left p β) (h ▸ hu_pβ) hpb
      exact hβ_not_pb (hline ▸ refl_right p β)
    have hpu : p ≠ u := by
      intro h
      have hp_ab : p ∈ line a b := hcb_eq_ab ▸ (h ▸ hu_cb)
      have heq : line o c = line a b :=
        (line_eq_of_mem hp_oc (refl_right o c) hpc).symm.trans (line_eq_of_mem hp_ab hc hpc)
      exact ho (heq ▸ refl_left o c)
    have hub_eq_ab : line u b = line a b :=
      line_eq_of_mem (hcb_eq_ab ▸ hu_cb) (refl_right a b) hub
    have hβ_up : β ∈ line u p := line_comm p u ▸ mem_line_right_of_mem hu_pβ hpu
    have hβ_not_bu : β ∉ line b u := by rw [line_comm, hub_eq_ab]; exact hβ_not_ab
    have hsβ : s ≠ β := fun h => hβ_not_pb (h ▸ hs_pb)
    have htβ : t ≠ β := fun h => hβ_not_pb (h ▸ ht_pb)
    have hsβ_eq : line s β = line α β := line_eq_of_mem hs_αβ (refl_right α β) hsβ
    have htβ_eq : line t β = line γ β := line_eq_of_mem ht_γβ (refl_right γ β) htβ
    have hs_eq_t : s = t :=
      proaffine_eq_of_inter_empty hPro (o := b) (x := u) (y := p) (p := β)
        ⟨hβ_up, hβ_not_bu⟩ (line_comm p b ▸ hs_pb) (line_comm p b ▸ ht_pb)
        (by rw [hsβ_eq, line_comm b u, hub_eq_ab, inter_comm]; exact hab_αβ)
        (by rw [htβ_eq, line_comm b u, hub_eq_ab, ← hcb_eq_ab]; exact hγβ_cb)
    exact hγ_not_αβ (hsβ_eq ▸ hs_eq_t ▸ htβ_eq ▸ refl_left γ β)
  -- Deduce #(line o c) = 4, IsKBalancedWith X 2 4, and γ ≠ v₀
  have hoc_sub : line o c ⊆ ({o, c, γ, v₀} : Set X) := by
    intro p hp
    by_cases hpo : p = o
    · exact Or.inl hpo
    by_cases hpc : p = c
    · exact Or.inr (Or.inl hpc)
    by_cases hpv₀ : p = v₀
    · exact Or.inr (Or.inr (Or.inr hpv₀))
    · exact Or.inr (Or.inr (Or.inl (h_only_γ p hp hpo hpc hpv₀)))
  have hmk_oc : #(line o c) = 4 :=
    le_antisymm ((Cardinal.mk_le_mk_of_subset hoc_sub).trans (mk_quad_le_four o c γ v₀))
      (h4 (line o c) ⟨o, c, hoc, rfl⟩)
  have hBal4 : IsKBalancedWith X 2 4 := by
    rcases isKBalanced_two_of_isAffine hAff with ⟨μ, hμ⟩
    have hμ4 : μ = 4 := (hμ.mk_line_pair hoc).symm.trans hmk_oc
    exact hμ4 ▸ hμ
  have hγ_ne_v₀ : γ ≠ v₀ := by
    intro h
    have hsub3 : line o c ⊆ ({o, c, γ} : Set X) := fun p hp => by
      rcases hoc_sub hp with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inr h.symm)
    have hle3 : #(line o c) ≤ 3 :=
      (Cardinal.mk_le_mk_of_subset hsub3).trans (mk_triple_le_three o c γ)
    rw [hmk_oc] at hle3
    exact not_lt_of_ge hle3 (by norm_num)
  -- Since γ ≠ v₀, pick q ∈ line γ b ∩ line o a and prove q = α
  have hq_ex : (line γ b ∩ line o a).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hEmpty => hγ_ne_v₀ (hv₀_uniq γ ⟨hγ_oc, hEmpty⟩)
  rcases hq_ex with ⟨q, hq_γb, hq_oa⟩
  have hqb : q ≠ b := fun h => hb_not_oa (h ▸ hq_oa)
  have hγb_eq_qb : line γ b = line q b := (line_eq_of_mem hq_γb (refl_right γ b) hqb).symm
  have hqa : q ≠ a := fun h =>
    hγ_not_ab (line_eq_of_mem (h ▸ hq_γb) (refl_right γ b) hab ▸ refl_left γ b)
  have hβ_not_γb : β ∉ line γ b := by
    intro hβ_γb
    have hline : line o b = line γ b :=
      (line_eq_of_mem hβ (refl_right o b) hβb).symm.trans
        (line_eq_of_mem hβ_γb (refl_right γ b) hβb)
    have hγ_ob : γ ∈ line o b := hline ▸ refl_left γ b
    have heq : line o c = line o b :=
      (line_eq_of_mem (refl_left o c) hγ_oc hγo.symm).symm.trans
        (line_eq_of_mem (refl_left o b) hγ_ob hγo.symm)
    exact hβ_not_oc (heq ▸ hβ)
  have hq_eq_α : q = α := by
    by_contra hqα
    rcases proaffine_inter_nonempty_of_ne hPro (o := α) (x := β) (y := o) (p := b)
        ⟨hb_βo, hb_not_αβ⟩ (hαo_eq.symm ▸ refl_right o a) (hαo_eq.symm ▸ hq_oa)
        hab_αβ hqa with ⟨s, hs_qb, hs_αβ⟩
    rcases proaffine_inter_nonempty_of_ne hPro (o := a) (x := b) (y := o) (p := β)
        ⟨line_comm o b ▸ hβ, hβ_not_ab⟩ (line_comm o a ▸ hα) (line_comm o a ▸ hq_oa)
        (by rw [inter_comm]; exact hab_αβ) hqα with ⟨w, hw_qβ, hw_ab⟩
    have hwb : w ≠ b := by
      intro h
      have hline : line q b = line q β := line_eq_of_mem (refl_left q β) (h ▸ hw_qβ) hqb
      exact hβ_not_γb (hγb_eq_qb ▸ hline ▸ refl_right q β)
    have hqw : q ≠ w := by
      intro h
      have hq_ab : q ∈ line a b := h ▸ hw_ab
      have heq : line o a = line a b :=
        (line_eq_of_mem hq_oa (refl_right o a) hqa).symm.trans
          (line_eq_of_mem hq_ab (refl_left a b) hqa)
      exact ho (heq ▸ refl_left o a)
    have hbw_eq_ab : line b w = line a b :=
      line_eq_of_mem (refl_right a b) hw_ab hwb.symm
    have hβ_wq : β ∈ line w q := line_comm q w ▸ mem_line_right_of_mem hw_qβ hqw
    have hβ_not_bw : β ∉ line b w := hbw_eq_ab ▸ hβ_not_ab
    have hsβ : s ≠ β := fun h => hβ_not_γb (hγb_eq_qb ▸ h ▸ hs_qb)
    have hsβ_eq : line s β = line α β := line_eq_of_mem hs_αβ (refl_right α β) hsβ
    have hγ_eq_s : γ = s :=
      proaffine_eq_of_inter_empty hPro (o := b) (x := w) (y := q) (p := β)
        ⟨hβ_wq, hβ_not_bw⟩ (line_comm q b ▸ hγb_eq_qb ▸ refl_left γ b) (line_comm q b ▸ hs_qb)
        (by rw [hbw_eq_ab, ← hcb_eq_ab]; exact hγβ_cb)
        (by rw [hsβ_eq, hbw_eq_ab, inter_comm]; exact hab_αβ)
    exact hγ_not_αβ (hγ_eq_s ▸ hs_αβ)
  refine ⟨hBal4, γ, ⟨hγ_oc, ?_⟩, hγβ_cb, hγβ_oa⟩
  rw [← hq_eq_α, ← hγb_eq_qb]
  exact refl_left γ b

/-- **Claim 4.1.3**: Under the hypotheses of Claim 4.1.2, there exist `a', b', γ, δ` such that
`line o a = {o, a, α, a'}`, `line o b = {o, b, β, b'}`, `line o c = {o, c, γ, δ}`,
`γ ∈ line α b ∩ line a b'`, `δ ∈ line a β ∩ line a' b`, and `line γ β ∩ line c b = ∅`. -/
theorem claim_4_1_3 (h4 : IsLong X 4) (hAff : IsAffine X)
    {o a b c α β : X} (ho : o ∉ line a b)
    (hα : α ∈ line o a) (hβ : β ∈ line o b) (hc : c ∈ line a b)
    (hab_αβ : line a b ∩ line α β = ∅) (hoc_αβ : line o c ∩ line α β = ∅) :
    ∃ a' b' γ δ : X,
      line o a = {o, a, α, a'} ∧
      line o b = {o, b, β, b'} ∧
      line o c = {o, c, γ, δ} ∧
      γ ∈ line α b ∩ line a b' ∧
      δ ∈ line a β ∩ line a' b ∧
      line γ β ∩ line c b = ∅ := by
  have hPro := isProaffine_of_isAffine hAff
  rcases claim_4_1_2 h4 hAff ho hα hβ hc hab_αβ hoc_αβ with
    ⟨hBal4, γ, ⟨hγ_oc, hγ_αb⟩, hγβ_cb, hγβ_oa⟩
  have ho_ba : o ∉ line b a := by rwa [line_comm]
  have hc_ba : c ∈ line b a := by rwa [line_comm]
  have hba_βα : line b a ∩ line β α = ∅ := by rwa [line_comm b a, line_comm β α]
  have hoc_βα : line o c ∩ line β α = ∅ := by rwa [line_comm β α]
  rcases claim_4_1_2 h4 hAff ho_ba hβ hα hc_ba hba_βα hoc_βα with
    ⟨_, δ, ⟨hδ_oc, hδ_βa⟩, hδα_ca, hδα_ob⟩
  have hoa : o ≠ a := fun h => ho (h ▸ refl_left a b)
  have hob : o ≠ b := fun h => ho (h ▸ refl_right a b)
  have hoc : o ≠ c := fun h => ho (h ▸ hc)
  have hα_not_ab : α ∉ line a b := fun h => not_mem_of_inter_eq_empty hab_αβ h (refl_left α β)
  have hβ_not_ab : β ∉ line a b := fun h => not_mem_of_inter_eq_empty hab_αβ h (refl_right α β)
  have hα_not_oc : α ∉ line o c := fun h => not_mem_of_inter_eq_empty hoc_αβ h (refl_left α β)
  have hβ_not_oc : β ∉ line o c := fun h => not_mem_of_inter_eq_empty hoc_αβ h (refl_right α β)
  have hca : c ≠ a := fun h => hα_not_oc (h ▸ hα)
  have hcb : c ≠ b := fun h => hβ_not_oc (h ▸ hβ)
  have hab : a ≠ b := fun h => hca (by simpa [h, line_self] using hc)
  have hαo : α ≠ o := fun h => hα_not_oc (h ▸ refl_left o c)
  have hβo : β ≠ o := fun h => hβ_not_oc (h ▸ refl_left o c)
  have hαa : α ≠ a := fun h => hα_not_ab (h ▸ refl_left a b)
  have hβb : β ≠ b := fun h => hβ_not_ab (h ▸ refl_right a b)
  have hcb_eq_ab : line c b = line a b := line_eq_of_mem hc (refl_right a b) hcb
  have hca_eq_ab : line c a = line a b := line_eq_of_mem hc (refl_left a b) hca
  have hγ_not_ab : γ ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty (hcb_eq_ab ▸ hγβ_cb) (refl_left γ β) h
  have hδ_not_ab : δ ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty (hca_eq_ab ▸ hδα_ca) (refl_left δ α) h
  have hγc : γ ≠ c := fun h => hγ_not_ab (h ▸ hc)
  have hδc : δ ≠ c := fun h => hδ_not_ab (h ▸ hc)
  have hγo : γ ≠ o := by
    intro h
    have hb_in : b ∈ line γ β := by
      rw [h, line_eq_of_mem (refl_left o b) hβ hβo.symm]; exact refl_right o b
    exact not_mem_of_inter_eq_empty hγβ_cb hb_in (refl_right c b)
  have hδo : δ ≠ o := by
    intro h
    have ha_in : a ∈ line δ α := by
      rw [h, line_eq_of_mem (refl_left o a) hα hαo.symm]; exact refl_right o a
    exact not_mem_of_inter_eq_empty hδα_ca ha_in (refl_right c a)
  have hγ_ne_δ : γ ≠ δ := by
    intro h
    have hγ_ne_α : γ ≠ α := fun h' => hα_not_oc (h' ▸ hγ_oc)
    have hb_in : b ∈ line α γ := by
      rw [line_eq_of_mem (refl_left α b) hγ_αb hγ_ne_α.symm]; exact refl_right α b
    rw [h, line_comm α δ] at hb_in
    exact not_mem_of_inter_eq_empty hδα_ob hb_in (refl_right o b)
  have hoc_eq : line o c = {o, c, γ, δ} :=
    eq_quad_of_mk_eq_four (hBal4.mk_line_pair hoc)
      (by intro x hx; rcases hx with rfl | rfl | rfl | rfl
          · exact refl_left x c
          · exact refl_right o x
          · exact hγ_oc
          · exact hδ_oc)
      hoc hγo.symm hδo.symm hγc.symm hδc.symm hγ_ne_δ
  rcases exists_fourth_of_mk_eq_four (hBal4.mk_line_pair hoa)
      (refl_left o a) (refl_right o a) hα hoa hαo.symm hαa.symm with
    ⟨a', ha'_oa, ha'o, ha'a, ha'α, hoa_eq⟩
  rcases exists_fourth_of_mk_eq_four (hBal4.mk_line_pair hob)
      (refl_left o b) (refl_right o b) hβ hob hβo.symm hβb.symm with
    ⟨b', hb'_ob, hb'o, hb'b, hb'β, hob_eq⟩
  -- Show line a' b' ∩ line a b = ∅
  have ha'_not_ab : a' ∉ line a b := by
    intro h
    have heq : line o a = line a b :=
      (line_eq_of_mem ha'_oa (refl_right o a) ha'a).symm.trans
        (line_eq_of_mem h (refl_left a b) ha'a)
    exact ho (heq ▸ refl_left o a)
  rcases affine_exists_unique_disjoint hAff (o := b) (x := a) (y := o) (p := a')
      ⟨line_comm o a ▸ ha'_oa, line_comm b a ▸ ha'_not_ab⟩ with
    ⟨b'', ⟨hb''_bo, hb''a'_ba⟩, _⟩
  have ha'b''_ab : line a' b'' ∩ line a b = ∅ := by
    rwa [line_comm b'' a', line_comm b a] at hb''a'_ba
  have hb''_eq : b'' = b' := by
    have hb''_not_o : b'' ≠ o := by
      intro h
      have ha_in : a ∈ line a' b'' := by
        rw [h, line_eq_of_mem ha'_oa (refl_left o a) ha'o]; exact refl_right o a
      exact not_mem_of_inter_eq_empty ha'b''_ab ha_in (refl_left a b)
    have hb''_not_b : b'' ≠ b :=
      fun h => not_mem_of_inter_eq_empty ha'b''_ab (h ▸ refl_right a' b'') (refl_right a b)
    have hb''_not_β : b'' ≠ β := by
      intro h
      exact ha'α (proaffine_eq_of_inter_empty hPro (o := a) (x := b) (y := o) (p := β)
        ⟨line_comm o b ▸ hβ, hβ_not_ab⟩ (line_comm o a ▸ ha'_oa) (line_comm o a ▸ hα)
        (by rw [← h]; exact ha'b''_ab) (by rw [inter_comm]; exact hab_αβ))
    have hb''_ob : b'' ∈ line o b := line_comm b o ▸ hb''_bo
    rw [hob_eq] at hb''_ob
    rcases hb''_ob with rfl | rfl | rfl | rfl
    · exact (hb''_not_o rfl).elim
    · exact (hb''_not_b rfl).elim
    · exact (hb''_not_β rfl).elim
    · rfl
  have ha'b'_ab : line a' b' ∩ line a b = ∅ := hb''_eq ▸ ha'b''_ab
  -- Show line a' b' ∩ line o c = ∅
  have ha'b'_oc : line a' b' ∩ line o c = ∅ := by
    by_contra hne
    rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨v, hv_a'b', hv_oc⟩
    rw [hoc_eq] at hv_oc
    rcases hv_oc with hvo | hvc | hvγ | hvδ
    · rw [hvo] at hv_a'b'
      have heq : line o a = line a' b' :=
        (line_eq_of_mem ha'_oa (refl_left o a) ha'o).symm.trans
          (line_eq_of_mem (refl_left a' b') hv_a'b' ha'o)
      exact not_mem_of_inter_eq_empty ha'b'_ab (heq ▸ refl_right o a) (refl_left a b)
    · exact not_mem_of_inter_eq_empty ha'b'_ab (hvc ▸ hv_a'b') hc
    · rw [hvγ] at hv_a'b'
      have hγ_ne_b' : γ ≠ b' := by
        intro h
        have hγ_ob : γ ∈ line o b := h ▸ hb'_ob
        have heq : line o c = line o b :=
          (line_eq_of_mem (refl_left o c) hγ_oc hγo.symm).symm.trans
            (line_eq_of_mem (refl_left o b) hγ_ob hγo.symm)
        exact hβ_not_oc (heq ▸ hβ)
      have hline : line b' γ = line a' b' :=
        line_eq_of_mem (refl_right a' b') hv_a'b' hγ_ne_b'.symm
      exact hb'β (proaffine_eq_of_inter_empty hPro (o := b) (x := c) (y := o) (p := γ)
        ⟨line_comm o c ▸ hγ_oc, by rw [line_comm, hcb_eq_ab]; exact hγ_not_ab⟩
        (line_comm o b ▸ hb'_ob) (line_comm o b ▸ hβ)
        (by rw [hline, line_comm b c, hcb_eq_ab]; exact ha'b'_ab)
        (by rw [line_comm β γ, line_comm b c]; exact hγβ_cb))
    · rw [hvδ] at hv_a'b'
      have hδ_ne_a' : δ ≠ a' := by
        intro h
        have hδ_oa : δ ∈ line o a := h ▸ ha'_oa
        have heq : line o c = line o a :=
          (line_eq_of_mem (refl_left o c) hδ_oc hδo.symm).symm.trans
            (line_eq_of_mem (refl_left o a) hδ_oa hδo.symm)
        exact hα_not_oc (heq ▸ hα)
      have hline : line a' δ = line a' b' :=
        line_eq_of_mem (refl_left a' b') hv_a'b' hδ_ne_a'.symm
      exact ha'α (proaffine_eq_of_inter_empty hPro (o := a) (x := c) (y := o) (p := δ)
        ⟨line_comm o c ▸ hδ_oc, by rw [line_comm, hca_eq_ab]; exact hδ_not_ab⟩
        (line_comm o a ▸ ha'_oa) (line_comm o a ▸ hα)
        (by rw [hline, line_comm a c, hca_eq_ab]; exact ha'b'_ab)
        (by rw [line_comm α δ, line_comm a c]; exact hδα_ca))
  -- Apply Claim 4.1.2 to (a', b')
  rcases claim_4_1_2 h4 hAff ho ha'_oa hb'_ob hc
      (by rw [inter_comm]; exact ha'b'_ab) (by rw [inter_comm]; exact ha'b'_oc) with
    ⟨_, γ', ⟨hγ'_oc, hγ'_a'b⟩, hγ'b'_cb, _⟩
  have hb'a'_ba : line b a ∩ line b' a' = ∅ := by
    rw [inter_comm, line_comm b' a', line_comm b a]; exact ha'b'_ab
  have hoc_b'a' : line o c ∩ line b' a' = ∅ := by
    rw [inter_comm, line_comm b' a']; exact ha'b'_oc
  rcases claim_4_1_2 h4 hAff ho_ba hb'_ob ha'_oa hc_ba hb'a'_ba hoc_b'a' with
    ⟨_, δ', ⟨hδ'_oc, hδ'_b'a⟩, hδ'a'_ca, _⟩
  have hγ'_not_ab : γ' ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty (hcb_eq_ab ▸ hγ'b'_cb) (refl_left γ' b') h
  have hγ'c : γ' ≠ c := fun h => hγ'_not_ab (h ▸ hc)
  have hγ'o : γ' ≠ o := by
    intro h
    have hb_in : b ∈ line γ' b' := by
      rw [h, line_eq_of_mem (refl_left o b) hb'_ob hb'o.symm]; exact refl_right o b
    exact not_mem_of_inter_eq_empty hγ'b'_cb hb_in (refl_right c b)
  have hδ'_not_ab : δ' ∉ line a b :=
    fun h => not_mem_of_inter_eq_empty (hca_eq_ab ▸ hδ'a'_ca) (refl_left δ' a') h
  have hδ'c : δ' ≠ c := fun h => hδ'_not_ab (h ▸ hc)
  have hδ'o : δ' ≠ o := by
    intro h
    have ha_in : a ∈ line δ' a' := by
      rw [h, line_eq_of_mem (refl_left o a) ha'_oa ha'o.symm]; exact refl_right o a
    exact not_mem_of_inter_eq_empty hδ'a'_ca ha_in (refl_right c a)
  have hγ'_ne_γ : γ' ≠ γ := by
    intro h
    have hγb : γ ≠ b := fun h' => hγ_not_ab (h' ▸ refl_right a b)
    have hline1 : line a' b = line γ b :=
      (line_eq_of_mem (h ▸ hγ'_a'b) (refl_right a' b) hγb).symm
    have hline2 : line α b = line γ b :=
      (line_eq_of_mem hγ_αb (refl_right α b) hγb).symm
    have heq : line o a = line γ b :=
      (line_eq_of_mem ha'_oa hα ha'α).symm.trans
        (line_eq_of_mem (hline1 ▸ refl_left a' b) (hline2 ▸ refl_left α b) ha'α)
    exact ho (line_eq_of_mem (refl_right o a) (heq ▸ refl_right γ b) hab ▸ refl_left o a)
  have hγ'_eq_δ : γ' = δ := by
    rw [hoc_eq] at hγ'_oc
    rcases hγ'_oc with rfl | rfl | rfl | rfl
    · exact (hγ'o rfl).elim
    · exact (hγ'c rfl).elim
    · exact (hγ'_ne_γ rfl).elim
    · rfl
  have hδ'_ne_δ : δ' ≠ δ := by
    intro h
    have hδa : δ ≠ a := fun h' => hδ_not_ab (h' ▸ refl_left a b)
    have hline1 : line b' a = line δ a :=
      (line_eq_of_mem (h ▸ hδ'_b'a) (refl_right b' a) hδa).symm
    have hline2 : line β a = line δ a :=
      (line_eq_of_mem hδ_βa (refl_right β a) hδa).symm
    have heq : line o b = line δ a :=
      (line_eq_of_mem hb'_ob hβ hb'β).symm.trans
        (line_eq_of_mem (hline1 ▸ refl_left b' a) (hline2 ▸ refl_left β a) hb'β)
    exact ho (line_eq_of_mem (heq ▸ refl_right δ a) (refl_right o b) hab ▸ refl_left o b)
  have hδ'_eq_γ : δ' = γ := by
    rw [hoc_eq] at hδ'_oc
    rcases hδ'_oc with rfl | rfl | rfl | rfl
    · exact (hδ'o rfl).elim
    · exact (hδ'c rfl).elim
    · rfl
    · exact (hδ'_ne_δ rfl).elim
  refine ⟨a', b', γ, δ, hoa_eq, hob_eq, hoc_eq, ⟨hγ_αb, ?_⟩, ⟨?_, ?_⟩, hγβ_cb⟩
  · rw [line_comm a b', ← hδ'_eq_γ]; exact hδ'_b'a
  · rw [line_comm a β]; exact hδ_βa
  · rw [← hγ'_eq_δ]; exact hγ'_a'b

/-- **Claim 4.1.4**: In a 4-long affine liner, if `o ∉ line a b`, `α ∈ line o a`,
`β ∈ line o b`, `c ∈ line a b`, and `line a b ∩ line α β = ∅`, then
`(line o c ∩ line α β).Nonempty`. -/
theorem claim_4_1_4 (h4 : IsLong X 4) (hAff : IsAffine X)
    {o a b c α β : X} (ho : o ∉ line a b)
    (hα : α ∈ line o a) (hβ : β ∈ line o b) (hc : c ∈ line a b)
    (hab_αβ : line a b ∩ line α β = ∅) :
    (line o c ∩ line α β).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hoc_αβ
  rcases claim_4_1_3 h4 hAff ho hα hβ hc hab_αβ hoc_αβ with
    ⟨a', b', γ, δ, hoa_eq, hob_eq, hoc_eq, ⟨hγ_αb, hγ_ab'⟩, ⟨hδ_aβ, hδ_a'b⟩, hγβ_cb⟩
  have hα_not_oc : α ∉ line o c := fun h => not_mem_of_inter_eq_empty hoc_αβ h (refl_left α β)
  have hβ_not_oc : β ∉ line o c := fun h => not_mem_of_inter_eq_empty hoc_αβ h (refl_right α β)
  have hca : c ≠ a := fun h => hα_not_oc (h ▸ hα)
  have hcb : c ≠ b := fun h => hβ_not_oc (h ▸ hβ)
  have hab : a ≠ b := fun h => hca (by simpa [h, line_self] using hc)
  have hcb_eq_ab : line c b = line a b := line_eq_of_mem hc (refl_right a b) hcb
  rcases exists_not_mem_triple_of_four_le (h4 (line a b) ⟨a, b, hab, rfl⟩) a b c with
    ⟨e, he_ab, hea, heb, hec⟩
  -- Show (line o e ∩ line α β).Nonempty
  have hε_ex : (line o e ∩ line α β).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hoe_αβ
    rcases claim_4_1_3 h4 hAff ho hα hβ he_ab hab_αβ hoe_αβ with
      ⟨_, b'', γ', _, _, hob_eq', hoe_eq, ⟨hγ'_αb, hγ'_ab''⟩, _, _⟩
    have hb''_eq_b' : b'' = b' := by
      have hb''_in : b'' ∈ ({o, b, β, b'} : Set X) := by rw [← hob_eq, hob_eq']; simp
      have hnot3 : ∀ x : X, b'' = x → x ∈ ({o, b, β} : Set X) → False := by
        intro x hbx hx3
        have hsub : line o b ⊆ ({o, b, β} : Set X) := by
          intro t ht; rw [hob_eq'] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact hbx ▸ hx3
        have h4le : (4 : Cardinal.{u}) ≤ #(line o b) :=
          h4 (line o b) ⟨o, b, fun h => ho (h ▸ refl_right a b), rfl⟩
        exact not_lt_of_ge
          (h4le.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_triple_le_three o b β)))
          (by norm_num)
      rcases hb''_in with h | h | h | h
      · exact (hnot3 o h (Or.inl rfl)).elim
      · exact (hnot3 b h (Or.inr (Or.inl rfl))).elim
      · exact (hnot3 β h (Or.inr (Or.inr rfl))).elim
      · exact h
    have hγ'_ab' : γ' ∈ line a b' := hb''_eq_b' ▸ hγ'_ab''
    have hγ'_eq_γ : γ' = γ := by
      by_contra hne
      have heq : line α b = line a b' :=
        (line_eq_of_mem hγ'_αb hγ_αb hne).symm.trans (line_eq_of_mem hγ'_ab' hγ_ab' hne)
      have ha_αb : a ∈ line α b := heq ▸ refl_left a b'
      have hline : line a b = line α b := line_eq_of_mem ha_αb (refl_right α b) hab
      exact not_mem_of_inter_eq_empty hab_αβ (hline ▸ refl_left α b) (refl_left α β)
    have hγo : γ ≠ o := by
      intro h
      have hβo : β ≠ o := fun h' => hβ_not_oc (h' ▸ refl_left o c)
      have hb_in : b ∈ line γ β := by
        rw [h, line_eq_of_mem (refl_left o b) hβ hβo.symm]; exact refl_right o b
      exact not_mem_of_inter_eq_empty hγβ_cb hb_in (refl_right c b)
    have hγ_oe : γ ∈ line o e := by rw [← hγ'_eq_γ, hoe_eq]; simp
    have hγ_oc : γ ∈ line o c := by rw [hoc_eq]; simp
    have hoe_eq_oc : line o e = line o c :=
      (line_eq_of_mem (refl_left o e) hγ_oe hγo.symm).symm.trans
        (line_eq_of_mem (refl_left o c) hγ_oc hγo.symm)
    have he_oc : e ∈ line o c := hoe_eq_oc ▸ refl_right o e
    have heq : line a b = line o c :=
      (line_eq_of_mem he_ab hc hec).symm.trans (line_eq_of_mem he_oc (refl_right o c) hec)
    exact ho (heq ▸ refl_left o c)
  rcases hε_ex with ⟨ε, hε_oe, hε_αβ⟩
  have hβo : β ≠ o := fun h => hβ_not_oc (h ▸ refl_left o c)
  have hεβ : ε ≠ β := by
    intro h
    have heq : line o e = line o b :=
      (line_eq_of_mem (refl_left o e) (h ▸ hε_oe) hβo.symm).symm.trans
        (line_eq_of_mem (refl_left o b) hβ hβo.symm)
    have he_ob : e ∈ line o b := heq ▸ refl_right o e
    have heq2 : line a b = line o b :=
      (line_eq_of_mem he_ab (refl_right a b) heb).symm.trans
        (line_eq_of_mem he_ob (refl_right o b) heb)
    exact ho (heq2 ▸ refl_left o b)
  have hεβ_eq_αβ : line ε β = line α β := line_eq_of_mem hε_αβ (refl_right α β) hεβ
  have heb_eq_ab : line e b = line a b := line_eq_of_mem he_ab (refl_right a b) heb
  rcases claim_4_1_3 h4 hAff (heb_eq_ab ▸ ho) hε_oe hβ (heb_eq_ab ▸ hc)
      (by rw [heb_eq_ab, hεβ_eq_αβ]; exact hab_αβ)
      (by rw [hεβ_eq_αβ]; exact hoc_αβ) with
    ⟨_, _, γ', δ', _, _, hoc_eq', ⟨hγ'_εb, _⟩, ⟨hδ'_eβ, _⟩, _⟩
  have hγ'_in : γ' ∈ ({o, c, γ, δ} : Set X) := by rw [← hoc_eq, hoc_eq']; simp
  have hγ'_ne_o : γ' ≠ o := by
    intro h
    have hεo : ε ≠ o := fun h' => not_mem_of_inter_eq_empty hoc_αβ (refl_left o c) (h' ▸ hε_αβ)
    have heq : line o e = line ε b :=
      (line_eq_of_mem (refl_left o e) hε_oe hεo.symm).symm.trans
        (line_eq_of_mem (h ▸ hγ'_εb) (refl_left ε b) hεo.symm)
    have hb_oe : b ∈ line o e := heq ▸ refl_right ε b
    have heq2 : line a b = line o e :=
      (line_eq_of_mem he_ab (refl_right a b) heb).symm.trans
        (line_eq_of_mem (refl_right o e) hb_oe heb)
    exact ho (heq2 ▸ refl_left o e)
  have hγ'_ne_c : γ' ≠ c := by
    intro h
    have heq : line a b = line ε b :=
      (line_eq_of_mem hc (refl_right a b) hcb).symm.trans
        (line_eq_of_mem (h ▸ hγ'_εb) (refl_right ε b) hcb)
    exact not_mem_of_inter_eq_empty hab_αβ (heq ▸ refl_left ε b) hε_αβ
  rcases hγ'_in with hγ'o | hγ'c | hγ'γ | hγ'δ
  · exact hγ'_ne_o hγ'o
  · exact hγ'_ne_c hγ'c
  · have hγb : γ ≠ b :=
      fun h => not_mem_of_inter_eq_empty (hcb_eq_ab ▸ hγβ_cb) (refl_left γ β) (h ▸ refl_right a b)
    have hline1 : line ε b = line γ b :=
      (line_eq_of_mem (hγ'γ ▸ hγ'_εb) (refl_right ε b) hγb).symm
    have hline2 : line α b = line γ b :=
      (line_eq_of_mem hγ_αb (refl_right α b) hγb).symm
    have hε_eq_α : ε = α := by
      by_contra hne
      have heq : line α β = line γ b :=
        (line_eq_of_mem hε_αβ (refl_left α β) hne).symm.trans
          (line_eq_of_mem (hline1 ▸ refl_left ε b) (hline2 ▸ refl_left α b) hne)
      exact not_mem_of_inter_eq_empty hab_αβ (refl_right a b) (heq ▸ refl_right γ b)
    have hαo : α ≠ o := fun h => hα_not_oc (h ▸ refl_left o c)
    have hoe_eq_oa : line o e = line o a :=
      (line_eq_of_mem (refl_left o e) (hε_eq_α ▸ hε_oe) hαo.symm).symm.trans
        (line_eq_of_mem (refl_left o a) hα hαo.symm)
    have he_oa : e ∈ line o a := hoe_eq_oa ▸ refl_right o e
    have heq : line a b = line o a :=
      (line_eq_of_mem he_ab (refl_left a b) hea).symm.trans
        (line_eq_of_mem he_oa (refl_right o a) hea)
    exact ho (heq ▸ refl_left o a)
  · have hδ'_in : δ' ∈ ({o, c, γ, δ} : Set X) := by rw [← hoc_eq, hoc_eq']; simp
    have hδ'_ne_γ' : δ' ≠ γ' := by
      intro h
      have hsub : line o c ⊆ ({o, c, γ'} : Set X) := fun x hx => by
        rw [hoc_eq'] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr h)
      have h4le : (4 : Cardinal.{u}) ≤ #(line o c) :=
        h4 (line o c) ⟨o, c, fun h' => ho (h' ▸ hc), rfl⟩
      exact not_lt_of_ge
        (h4le.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_triple_le_three o c γ')))
        (by norm_num)
    have hδ'_ne_o : δ' ≠ o := by
      intro h
      have heq : line o b = line e β :=
        (line_eq_of_mem (refl_left o b) hβ hβo.symm).symm.trans
          (line_eq_of_mem (h ▸ hδ'_eβ) (refl_right e β) hβo.symm)
      have he_ob : e ∈ line o b := heq ▸ refl_left e β
      have heq2 : line a b = line o b :=
        (line_eq_of_mem he_ab (refl_right a b) heb).symm.trans
          (line_eq_of_mem he_ob (refl_right o b) heb)
      exact ho (heq2 ▸ refl_left o b)
    have hδ'_ne_c : δ' ≠ c := by
      intro h
      have heq : line a b = line e β :=
        (line_eq_of_mem he_ab hc hec).symm.trans
          (line_eq_of_mem (refl_left e β) (h ▸ hδ'_eβ) hec)
      exact not_mem_of_inter_eq_empty hab_αβ (heq ▸ refl_right e β) (refl_right α β)
    have hδ'_eq_γ : δ' = γ := by
      rcases hδ'_in with rfl | rfl | rfl | rfl
      · exact (hδ'_ne_o rfl).elim
      · exact (hδ'_ne_c rfl).elim
      · rfl
      · exact (hδ'_ne_γ' hγ'δ.symm).elim
    have hγ_eβ : γ ∈ line e β := hδ'_eq_γ ▸ hδ'_eβ
    have hγβ : γ ≠ β := fun h => hβ_not_oc (h ▸ (by rw [hoc_eq]; simp))
    have hline : line γ β = line e β := line_eq_of_mem hγ_eβ (refl_right e β) hγβ
    exact not_mem_of_inter_eq_empty (hcb_eq_ab ▸ hγβ_cb) (hline ▸ refl_left e β) he_ab

/-- **Claim 4.1.5**: Every 4-long affine liner is 3-regular. -/
theorem claim_4_1_5 (h4 : IsLong X 4) (hAff : IsAffine X) : IsKRegular X 3 := by
  have hPro := isProaffine_of_isAffine hAff
  intro S hS o ho p hp
  by_cases hS2 : #S < 2
  · exact isKRegular_two S hS2 o ho p hp
  push Not at hS2
  rcases exists_pair_eq_of_two_le_mk_lt_three hS2 hS with ⟨a₁, a₂, ha₁₂, rfl⟩
  set A : Set X := flatHull ({a₁, a₂} : Set X)
  have hA : IsLine A :=
    by rw [show A = line a₁ a₂ from flatHull_pair a₁ a₂]; exact ⟨a₁, a₂, ha₁₂, rfl⟩
  have hAflat : IsFlat A := isFlat_of_isLine hA
  set Λ : Set X := line o p
  have hop : o ≠ p := fun h => hp (h ▸ ho)
  have hΛ : IsLine Λ := ⟨o, p, hop, rfl⟩
  have hΛflat : IsFlat Λ := isFlat_of_isLine hΛ
  have hA_inter_Λ : A ∩ Λ = {o} := by
    ext x
    constructor
    · rintro ⟨hxA, hxΛ⟩
      rw [mem_singleton_iff]
      by_contra hxo
      have heq : line o x = Λ := line_eq_of_mem (refl_left o p) hxΛ (Ne.symm hxo)
      exact hp (hAflat o ho x hxA (heq ▸ refl_right o p))
    · rintro rfl; exact ⟨ho, refl_left x p⟩
  have hA_sub : A ⊆ lineUnion A Λ :=
    fun x hx => mem_lineUnion.mpr ⟨x, hx, o, refl_left o p, refl_left x o⟩
  have hΛ_sub : Λ ⊆ lineUnion A Λ :=
    fun x hx => mem_lineUnion.mpr ⟨o, ho, x, hx, refl_right o x⟩
  -- Key property: lineUnion A Λ is flat
  have hFlat : IsFlat (lineUnion A Λ) := by
    intro a ha b hb c hc
    by_contra hc_not
    have hnot_both : ¬ (a ∈ A ∪ Λ ∧ b ∈ A ∪ Λ) := by
      rintro ⟨ha', hb'⟩
      rcases ha' with haA | haΛ <;> rcases hb' with hbA | hbΛ
      · exact hc_not (hA_sub (hAflat a haA b hbA hc))
      · exact hc_not (mem_lineUnion.mpr ⟨a, haA, b, hbΛ, hc⟩)
      · exact hc_not (mem_lineUnion.mpr ⟨b, hbA, a, haΛ, line_comm a b ▸ hc⟩)
      · exact hc_not (hΛ_sub (hΛflat a haΛ b hbΛ hc))
    wlog hb_not : b ∉ A ∪ Λ generalizing a b
    · push Not at hb_not
      have ha_not : a ∉ A ∪ Λ := fun ha' => hnot_both ⟨ha', hb_not⟩
      exact this b hb a ha (line_comm a b ▸ hc) (fun ⟨h1, h2⟩ => hnot_both ⟨h2, h1⟩) ha_not
    have hbA : b ∉ A := fun h => hb_not (Or.inl h)
    have hbΛ : b ∉ Λ := fun h => hb_not (Or.inr h)
    have hab : a ≠ b := by
      rintro rfl; rw [line_self] at hc; exact hc_not (hc ▸ ha)
    -- For every x ∈ lineUnion A Λ, {v ∈ Λ | line v x ∩ A = ∅} is subsingleton
    have hI_sub : ∀ x ∈ lineUnion A Λ, {v ∈ Λ | line v x ∩ A = ∅}.Subsingleton := by
      intro x hx v₁ ⟨hv₁Λ, hv₁⟩ v₂ ⟨hv₂Λ, hv₂⟩
      by_cases hxA : x ∈ A
      · exact (not_mem_of_inter_eq_empty hv₁ (refl_right v₁ x) hxA).elim
      by_cases hxΛ : x ∈ Λ
      · have hEq_x : ∀ {v : X}, v ∈ Λ → line v x ∩ A = ∅ → v = x := by
          intro v hvΛ hv_disj
          by_contra hvx
          have hline : line v x = Λ := hΛ.line_eq hvΛ hxΛ hvx
          exact not_mem_of_inter_eq_empty hv_disj (hline ▸ refl_left o p) ho
        exact (hEq_x hv₁Λ hv₁).trans (hEq_x hv₂Λ hv₂).symm
      · rcases mem_lineUnion.mp hx with ⟨u, huA, w, hwΛ, hxu⟩
        have huo : u ≠ o := fun h => hxΛ (hΛflat o (refl_left o p) w hwΛ (h ▸ hxu))
        have hwo : w ≠ o := fun h => hxA (hAflat u huA o ho (h ▸ hxu))
        have hA_eq : A = line o u := (hA.line_eq ho huA huo.symm).symm
        have hΛ_eq : Λ = line o w := (hΛ.line_eq (refl_left o p) hwΛ hwo.symm).symm
        exact proaffine_eq_of_inter_empty hPro (o := o) (x := u) (y := w) (p := x)
          ⟨hxu, hA_eq ▸ hxA⟩ (hΛ_eq ▸ hv₁Λ) (hΛ_eq ▸ hv₂Λ)
          (hA_eq ▸ hv₁) (hA_eq ▸ hv₂)
    rcases exists_avoiding_point_and_two_subsingletons (h4 Λ hΛ) o (hI_sub a ha) (hI_sub b hb) with
      ⟨lam, hlamΛ, hlamo, hlamIa, hlamIb⟩
    have hlamA : lam ∉ A := fun h => hlamo (mem_singleton_iff.mp (hA_inter_Λ ▸ ⟨h, hlamΛ⟩))
    have hα_ex : (line lam a ∩ A).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h => hlamIa ⟨hlamΛ, h⟩
    have hβ_ex : (line lam b ∩ A).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h => hlamIb ⟨hlamΛ, h⟩
    rcases hα_ex with ⟨α, hα_la, hαA⟩
    rcases hβ_ex with ⟨β, hβ_lb, hβA⟩
    have hlam_ne_α : lam ≠ α := fun h => hlamA (h ▸ hαA)
    have hlam_ne_β : lam ≠ β := fun h => hlamA (h ▸ hβA)
    have hαβ : α ≠ β := by
      intro h
      have ha_lα : a ∈ line lam α := mem_line_right_of_mem hα_la hlam_ne_α
      have hb_lα : b ∈ line lam α := mem_line_right_of_mem (h ▸ hβ_lb) hlam_ne_α
      have hc_lα : c ∈ line lam α := isFlat_line lam α a ha_lα b hb_lα hc
      exact hc_not (mem_lineUnion.mpr ⟨α, hαA, lam, hlamΛ, line_comm lam α ▸ hc_lα⟩)
    have hαβ_eq_A : line α β = A := hA.line_eq hαA hβA hαβ
    have hlam_not_ab : lam ∉ line a b := by
      intro hlam_ab
      have hlam_ne_b : lam ≠ b := fun h => hbΛ (h ▸ hlamΛ)
      have hline : line a b = line lam b := (line_eq_of_mem hlam_ab (refl_right a b) hlam_ne_b).symm
      have hline2 : line lam b = line lam β :=
        (line_eq_of_mem (refl_left lam b) hβ_lb hlam_ne_β).symm
      exact hc_not (mem_lineUnion.mpr ⟨β, hβA, lam, hlamΛ, line_comm lam β ▸ hline2 ▸ hline ▸ hc⟩)
    have hlamc_αβ : line lam c ∩ line α β = ∅ := by
      ext γ; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hγ_lc, hγ_αβ⟩
      have hγA : γ ∈ A := hαβ_eq_A ▸ hγ_αβ
      have hlamγ : lam ≠ γ := fun h => hlamA (h ▸ hγA)
      exact hc_not (mem_lineUnion.mpr ⟨γ, hγA, lam, hlamΛ,
        line_comm lam γ ▸ mem_line_right_of_mem hγ_lc hlamγ⟩)
    have hp_ex : (line a b ∩ line α β).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hab_αβ
      rcases claim_4_1_4 h4 hAff hlam_not_ab hα_la hβ_lb hc hab_αβ with ⟨w, hw1, hw2⟩
      exact not_mem_of_inter_eq_empty hlamc_αβ hw1 hw2
    rcases hp_ex with ⟨q₀, hq₀_ab, hq₀_αβ⟩
    have hq₀A : q₀ ∈ A := hαβ_eq_A ▸ hq₀_αβ
    have hq₀_ne_b : q₀ ≠ b := fun h => hbA (h ▸ hq₀A)
    have hq₀_ne_β : q₀ ≠ β := by
      intro h
      have hβ_ab : β ∈ line a b := h ▸ hq₀_ab
      have hβb : β ≠ b := fun h' => hbA (h' ▸ hβA)
      have hline1 : line a b = line β b := (line_eq_of_mem hβ_ab (refl_right a b) hβb).symm
      have hline2 : line β b = line lam b := line_eq_of_mem hβ_lb (refl_right lam b) hβb
      have hline3 : line lam b = line lam β :=
        (line_eq_of_mem (refl_left lam b) hβ_lb hlam_ne_β).symm
      exact hc_not (mem_lineUnion.mpr ⟨β, hβA, lam, hlamΛ,
        line_comm lam β ▸ hline3 ▸ hline2 ▸ hline1 ▸ hc⟩)
    have hq₀β_eq_A : line q₀ β = A := hA.line_eq hq₀A hβA hq₀_ne_β
    have hq₀b_eq_ab : line q₀ b = line a b := line_eq_of_mem hq₀_ab (refl_right a b) hq₀_ne_b
    -- Case 1: q₀ = o (i.e. o ∈ line a b); handled cleanly via affinity + Claim 4.1.4
    by_cases hq₀o : q₀ = o
    · subst hq₀o
      have hc_ob : c ∈ line q₀ b := hq₀b_eq_ab.symm ▸ hc
      have hco : c ≠ q₀ := fun h => hc_not (hA_sub (h ▸ ho))
      have hβb : β ≠ b := fun h => hbA (h ▸ hβA)
      have hb_βlam : b ∈ line β lam := line_comm lam β ▸ mem_line_right_of_mem hβ_lb hlam_ne_β
      have hβb_eq : line β b = line β lam := line_eq_of_mem (refl_left β lam) hb_βlam hβb
      have hc_not_βb : c ∉ line β b := fun h =>
        hc_not (mem_lineUnion.mpr ⟨β, hβA, lam, hlamΛ, hβb_eq ▸ h⟩)
      -- α' ∈ line β q₀ = A with line α' c ∩ line β b = ∅
      rcases affine_exists_unique_disjoint hAff (o := β) (x := b) (y := q₀) (p := c)
          ⟨line_comm q₀ b ▸ hc_ob, hc_not_βb⟩ with ⟨α', ⟨hα'_βo, hα'c_βb⟩, _⟩
      have hα'A : α' ∈ A := hq₀β_eq_A ▸ (line_comm β q₀ ▸ hα'_βo)
      have hα'o : α' ≠ q₀ := by
        intro h
        have hb_in : b ∈ line α' c := by
          rw [h, line_eq_of_mem (refl_left q₀ b) hc_ob hco.symm]; exact refl_right q₀ b
        exact not_mem_of_inter_eq_empty hα'c_βb hb_in (refl_right β b)
      have hα'β : α' ≠ β := fun h =>
        not_mem_of_inter_eq_empty hα'c_βb (h ▸ refl_left α' c) (refl_left β b)
      have hα'_not_lamβ : α' ∉ line lam β := fun h =>
        hlamA (hA.line_eq hα'A hβA hα'β ▸
          (line_eq_of_mem h (refl_right lam β) hα'β).symm ▸ refl_left lam β)
      -- v ∈ line lam q₀ = Λ with line v α' ∩ line lam β = ∅
      rcases affine_exists_unique_disjoint hAff (o := lam) (x := β) (y := q₀) (p := α')
          ⟨hα'_βo, hα'_not_lamβ⟩ with ⟨v, ⟨hv_lo, hvα'_lβ⟩, _⟩
      have hvΛ : v ∈ Λ := hΛflat lam hlamΛ q₀ (refl_left q₀ p) hv_lo
      have ho_not_βlam : q₀ ∉ line β lam := fun h =>
        hlamA (hq₀β_eq_A ▸ line_eq_of_mem h (refl_left β lam) hq₀_ne_β ▸ refl_right β lam)
      -- Apply Claim 4.1.4 to (q₀, β, lam, b, α', v)
      rcases claim_4_1_4 h4 hAff ho_not_βlam (line_comm β q₀ ▸ hα'_βo) (line_comm lam q₀ ▸ hv_lo)
          hb_βlam (by rw [line_comm β lam, line_comm α' v, inter_comm]; exact hvα'_lβ) with
        ⟨c', hc'_ob, hc'_α'v⟩
      have hc'_ne_α' : c' ≠ α' := by
        intro h
        have hα'_ob : α' ∈ line q₀ b := h ▸ hc'_ob
        have heq : line q₀ b = A :=
          (line_eq_of_mem (refl_left q₀ b) hα'_ob hα'o.symm).symm.trans
            (hA.line_eq ho hα'A hα'o.symm)
        exact hbA (heq ▸ refl_right q₀ b)
      have hc'α'_eq : line c' α' = line α' v :=
        line_eq_of_mem hc'_α'v (refl_left α' v) hc'_ne_α'
      have hc_eq_c' : c = c' :=
        proaffine_eq_of_inter_empty hPro (o := b) (x := β) (y := q₀) (p := α')
          ⟨hα'_βo, by rw [line_comm b β, hβb_eq, line_comm β lam]; exact hα'_not_lamβ⟩
          (line_comm q₀ b ▸ hc_ob) (line_comm q₀ b ▸ hc'_ob)
          (by rw [line_comm c α', line_comm b β]; exact hα'c_βb)
          (by rw [hc'α'_eq, line_comm b β, hβb_eq, line_comm β lam, line_comm α' v]; exact hvα'_lβ)
      exact hc_not (mem_lineUnion.mpr ⟨α', hα'A, v, hvΛ, hc_eq_c'.symm ▸ hc'_α'v⟩)
    -- Case 2: q₀ ≠ o; follow the book's argument directly
    · have hq₀o_eq_A : line q₀ o = A := hA.line_eq hq₀A ho hq₀o
      have hΛ_disj_ab : Λ ∩ line a b = ∅ := by
        by_contra hne
        rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨q, hqΛ, hq_ab⟩
        have hq_ne_lam : q ≠ lam := fun h => hlam_not_ab (h ▸ hq_ab)
        have hq_ne_o : q ≠ o := by
          intro h
          have heq : line a b = A :=
            (line_eq_of_mem hq₀_ab (h ▸ hq_ab) hq₀o).symm.trans hq₀o_eq_A
          exact hbA (heq ▸ refl_right a b)
        have hq₀_ne_q : q₀ ≠ q :=
          fun h => hq₀o (mem_singleton_iff.mp (hA_inter_Λ ▸ ⟨hq₀A, h ▸ hqΛ⟩))
        have hΛ_eq_oq : Λ = line o q := (hΛ.line_eq (refl_left o p) hqΛ hq_ne_o.symm).symm
        have hc_q₀q : c ∈ line q₀ q := by
          rw [line_eq_of_mem hq₀_ab hq_ab hq₀_ne_q]; exact hc
        have hc_not_oq₀ : c ∉ line o q₀ := fun h =>
          hc_not (hA_sub (hq₀o_eq_A ▸ line_comm o q₀ ▸ h))
        rcases exists_not_mem_triple_of_four_le (h4 Λ hΛ) lam o o with ⟨v, hvΛ, hvlam, hvo, _⟩
        rcases proaffine_inter_nonempty_of_ne hPro (o := o) (x := q₀) (y := q) (p := c)
            ⟨hc_q₀q, hc_not_oq₀⟩ (hΛ_eq_oq ▸ hlamΛ) (hΛ_eq_oq ▸ hvΛ)
            (by rw [line_comm o q₀, hq₀o_eq_A, ← hαβ_eq_A]; exact hlamc_αβ) hvlam with
          ⟨s, hs_vc, hs_oq₀⟩
        have hsA : s ∈ A := hq₀o_eq_A ▸ (line_comm o q₀ ▸ hs_oq₀)
        have hvs : v ≠ s := fun h => hvo (mem_singleton_iff.mp (hA_inter_Λ ▸ ⟨h ▸ hsA, hvΛ⟩))
        exact hc_not (mem_lineUnion.mpr ⟨s, hsA, v, hvΛ,
          line_comm v s ▸ mem_line_right_of_mem hs_vc hvs⟩)
      have hβ_not_q₀b : β ∉ line q₀ b := by
        intro h
        have heq : line a b = A :=
          hq₀b_eq_ab.symm.trans
            ((line_eq_of_mem (refl_left q₀ b) h hq₀_ne_β).symm.trans hq₀β_eq_A)
        exact hbA (heq ▸ refl_right a b)
      have hβq₀_eq_A : line β q₀ = A := line_comm q₀ β ▸ hq₀β_eq_A
      have hlam_βb : lam ∈ line β b := by
        have hβb : β ≠ b := fun h => hbA (h ▸ hβA)
        exact mem_line_left_of_mem' hβ_lb hβb
      have ho_lam_eq : line o lam = Λ := hΛ.line_eq (refl_left o p) hlamΛ hlamo.symm
      rcases claim_4_1_4 h4 hAff hβ_not_q₀b (hβq₀_eq_A.symm ▸ ho) hlam_βb
          (hq₀b_eq_ab.symm ▸ hc)
          (by rw [hq₀b_eq_ab, ho_lam_eq, inter_comm]; exact hΛ_disj_ab) with
        ⟨v, hv_βc, hv_olam⟩
      have hvΛ : v ∈ Λ := ho_lam_eq ▸ hv_olam
      have hβv : β ≠ v := fun h =>
        hbΛ (hΛflat lam hlamΛ β (h ▸ hvΛ) (mem_line_right_of_mem hβ_lb hlam_ne_β))
      exact hc_not (mem_lineUnion.mpr ⟨β, hβA, v, hvΛ, mem_line_right_of_mem hv_βc hβv⟩)
  apply Subset.antisymm
  · rw [← flatHull_insert_flatHull]
    refine flatHull_minimal hFlat ?_
    intro z hz
    rcases hz with rfl | hzA
    · exact hΛ_sub (refl_right o z)
    · exact hA_sub hzA
  · rw [← flatHull_insert_flatHull]
    exact lineUnion_line_subset_flatHull_insert ho

/-! ### Claims 4.1.6–4.1.7 and Theorem 4.1.1 -/

/-- **Claim 4.1.6**: In a 4-long affine liner, if `A` is flat, `Λ` is a line with `A ∩ Λ = {o}`,
and `x, y ∈ lineUnion A Λ` satisfy `line x y ∩ A = ∅`, then `line x y ⊆ lineUnion A Λ`. -/
theorem claim_4_1_6 (h4 : IsLong X 4) (hAff : IsAffine X)
    {A Λ : Set X} (hA : IsFlat A) (hΛ : IsLine Λ) {o : X} (hAΛ : A ∩ Λ = {o})
    {x y : X} (hx : x ∈ lineUnion A Λ) (hy : y ∈ lineUnion A Λ)
    (hdisj : line x y ∩ A = ∅) :
    line x y ⊆ lineUnion A Λ := by
  have hPro := isProaffine_of_isAffine hAff
  have hoA : o ∈ A := (hAΛ ▸ rfl : o ∈ A ∩ Λ).1
  have hoΛ : o ∈ Λ := (hAΛ ▸ rfl : o ∈ A ∩ Λ).2
  have hI_sub : ∀ w ∈ lineUnion A Λ, w ∉ A → {lam ∈ Λ | line lam w ∩ A = ∅}.Subsingleton := by
    intro w hw hwA v₁ ⟨hv₁Λ, hv₁⟩ v₂ ⟨hv₂Λ, hv₂⟩
    by_cases hwΛ : w ∈ Λ
    · have hEq : ∀ {v : X}, v ∈ Λ → line v w ∩ A = ∅ → v = w := by
        intro v hvΛ hv
        by_contra hvw
        exact not_mem_of_inter_eq_empty hv (hΛ.line_eq hvΛ hwΛ hvw ▸ hoΛ) hoA
      exact (hEq hv₁Λ hv₁).trans (hEq hv₂Λ hv₂).symm
    · rcases mem_lineUnion.mp hw with ⟨a, haA, u, huΛ, hw_au⟩
      have huo : u ≠ o := fun h => hwA (hA a haA o hoA (h ▸ hw_au))
      have hΛ_eq : Λ = line o u := (hΛ.line_eq hoΛ huΛ huo.symm).symm
      have hw_not_oa : w ∉ line o a := fun h => hwA (hA o hoA a haA h)
      have hdisj_oa : ∀ {v : X}, line v w ∩ A = ∅ → line v w ∩ line o a = ∅ := by
        intro v hv
        ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨ht1, ht2⟩
        exact not_mem_of_inter_eq_empty hv ht1 (hA o hoA a haA ht2)
      exact proaffine_eq_of_inter_empty hPro (o := o) (x := a) (y := u) (p := w)
        ⟨hw_au, hw_not_oa⟩ (hΛ_eq ▸ hv₁Λ) (hΛ_eq ▸ hv₂Λ) (hdisj_oa hv₁) (hdisj_oa hv₂)
  have hxA : x ∉ A := fun h => not_mem_of_inter_eq_empty hdisj (refl_left x y) h
  have hyA : y ∉ A := fun h => not_mem_of_inter_eq_empty hdisj (refl_right x y) h
  rcases exists_avoiding_point_and_two_subsingletons (h4 Λ hΛ) o
      (hI_sub x hx hxA) (hI_sub y hy hyA) with
    ⟨lam, hlamΛ, hlamo, hlamIx, hlamIy⟩
  have hlamA : lam ∉ A := fun h => hlamo (mem_singleton_iff.mp (hAΛ ▸ ⟨h, hlamΛ⟩))
  rcases Set.nonempty_iff_ne_empty.mpr (fun h => hlamIx ⟨hlamΛ, h⟩) with ⟨α, hα_lx, hαA⟩
  rcases Set.nonempty_iff_ne_empty.mpr (fun h => hlamIy ⟨hlamΛ, h⟩) with ⟨β, hβ_ly, hβA⟩
  have hlam_not_xy : lam ∉ line x y := by
    intro hlam_xy
    have hlamx : lam ≠ x := by
      intro h
      rw [h, line_self] at hα_lx
      exact hlamA (h ▸ (mem_singleton_iff.mp hα_lx ▸ hαA))
    have hline : line lam x = line x y := line_eq_of_mem hlam_xy (refl_left x y) hlamx
    exact not_mem_of_inter_eq_empty hdisj (hline ▸ hα_lx) hαA
  have hxy_αβ : line x y ∩ line α β = ∅ := by
    ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨ht1, ht2⟩
    exact not_mem_of_inter_eq_empty hdisj ht1 (hA α hαA β hβA ht2)
  intro z hz
  rcases claim_4_1_4 h4 hAff hlam_not_xy hα_lx hβ_ly hz hxy_αβ with ⟨w, hw_lz, hw_αβ⟩
  have hwA : w ∈ A := hA α hαA β hβA hw_αβ
  have hlamw : lam ≠ w := fun h => hlamA (h ▸ hwA)
  exact mem_lineUnion.mpr ⟨w, hwA, lam, hlamΛ, line_comm lam w ▸ mem_line_right_of_mem hw_lz hlamw⟩

/-- **Claim 4.1.7**: In a 4-long affine Playfair liner, if `A` is flat, `Λ` is a line
with `A ∩ Λ = {o}`, `x ∈ A`, and `y ∈ lineUnion A Λ`, then `line x y ⊆ lineUnion A Λ`. -/
theorem claim_4_1_7 (h4 : IsLong X 4) (hAff : IsAffine X) (h3Reg : IsKRegular X 3)
    (hPlay : IsPlayfair X)
    {A Λ : Set X} (hA : IsFlat A) (hΛ : IsLine Λ) {o : X} (hAΛ : A ∩ Λ = {o})
    {x y : X} (hxA : x ∈ A) (hy : y ∈ lineUnion A Λ) :
    line x y ⊆ lineUnion A Λ := by
  have hProclus : IsProclus X := isProclus_of_isPlayfair hPlay
  have h3Rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  have hoA : o ∈ A := (hAΛ ▸ rfl : o ∈ A ∩ Λ).1
  have hoΛ : o ∈ Λ := (hAΛ ▸ rfl : o ∈ A ∩ Λ).2
  have hA_sub : A ⊆ lineUnion A Λ :=
    fun w hw => mem_lineUnion.mpr ⟨w, hw, o, hoΛ, refl_left w o⟩
  have hΛ_sub : Λ ⊆ lineUnion A Λ :=
    fun w hw => mem_lineUnion.mpr ⟨o, hoA, w, hw, refl_right o w⟩
  -- Helper: for any w ∈ A and lam ∈ Λ \ {o}, flatHull (insert lam {o, w}) ⊆ lineUnion A Λ
  have h3Reg_sub : ∀ w ∈ A, ∀ lam ∈ Λ, lam ≠ o →
      flatHull (insert lam ({o, w} : Set X)) ⊆ lineUnion A Λ := by
    intro w hwA lam hlamΛ hlamo
    have hcard : #({o, w} : Set X) < 3 := lt_of_le_of_lt (mk_pair_le_two o w) (by norm_num)
    have hlam_not : lam ∉ flatHull ({o, w} : Set X) := fun h =>
      hlamo (mem_singleton_iff.mp (hAΛ ▸ ⟨flatHull_minimal hA
        (by rintro t (rfl | rfl) <;> assumption) h, hlamΛ⟩))
    rw [h3Reg ({o, w} : Set X) hcard o (subset_flatHull _ (Or.inl rfl)) lam hlam_not]
    intro t ht
    rcases mem_lineUnion.mp ht with ⟨s, hs, v, hv, htsv⟩
    have hsA : s ∈ A := flatHull_minimal hA (by rintro r (rfl | rfl) <;> assumption) hs
    have hvΛ : v ∈ Λ := hΛ.line_eq hoΛ hlamΛ hlamo.symm ▸ hv
    exact mem_lineUnion.mpr ⟨s, hsA, v, hvΛ, htsv⟩
  intro z hz
  by_contra hz_not
  have hyA : y ∉ A := fun hyA => hz_not (hA_sub (hA x hxA y hyA hz))
  have hyΛ : y ∉ Λ := by
    intro hyΛ
    have hyo : y ≠ o := fun h => hyA (h ▸ hoA)
    have hx_in : x ∈ flatHull (insert y ({o, x} : Set X)) :=
      subset_flatHull _ (Or.inr (Or.inr rfl))
    have hy_in : y ∈ flatHull (insert y ({o, x} : Set X)) := subset_flatHull _ (Or.inl rfl)
    exact hz_not (h3Reg_sub x hxA y hyΛ hyo (isFlat_flatHull _ x hx_in y hy_in hz))
  rcases mem_lineUnion.mp hy with ⟨b, hbA, lam, hlamΛ, hy_blam⟩
  have hbo : b ≠ o := fun h => hyΛ (isFlat_of_isLine hΛ o hoΛ lam hlamΛ (h ▸ hy_blam))
  have hlamo : lam ≠ o := fun h => hyA (hA b hbA o hoA (h ▸ hy_blam))
  have hlamA : lam ∉ A := fun h => hlamo (mem_singleton_iff.mp (hAΛ ▸ ⟨h, hlamΛ⟩))
  have hΛ_eq : Λ = line o lam := (hΛ.line_eq hoΛ hlamΛ hlamo.symm).symm
  have hx_not_obl : x ∉ flatHull (insert lam ({o, b} : Set X)) := by
    intro hx_in
    have hy_in : y ∈ flatHull (insert lam ({o, b} : Set X)) :=
      isFlat_flatHull _ b (subset_flatHull _ (Or.inr (Or.inr rfl)))
        lam (subset_flatHull _ (Or.inl rfl)) hy_blam
    exact hz_not (h3Reg_sub b hbA lam hlamΛ hlamo (isFlat_flatHull _ x hx_in y hy_in hz))
  have hxo : x ≠ o := fun h => hx_not_obl (h ▸ subset_flatHull _ (Or.inr (Or.inl rfl)))
  have hxb : x ≠ b := fun h => hx_not_obl (h ▸ subset_flatHull _ (Or.inr (Or.inr rfl)))
  have hxy : x ≠ y := fun h => hyA (h ▸ hxA)
  have hox_line : IsLine (line o x) := ⟨o, x, hxo.symm, rfl⟩
  have hy_not_ox : y ∉ line o x := fun h => hyA (hA o hoA x hxA h)
  -- Plane P = flatHull (insert y (line o x)) and parallel L through z
  set P : Set X := flatHull (insert y (line o x))
  have hP : IsPlane P := isPlane_flatHull_insert hox_line hy_not_ox
  have hox_sub_P : line o x ⊆ P := Subset.trans (subset_insert y _) (subset_flatHull _)
  have hxP : x ∈ P := hox_sub_P (refl_right o x)
  have hyP : y ∈ P := subset_flatHull _ (Or.inl rfl)
  have hzP : z ∈ P := hP.1 x hxP y hyP hz
  have hz_not_ox : z ∉ line o x := fun h => hz_not (hA_sub (hA o hoA x hxA h))
  rcases hPlay P (line o x) hP hox_line hox_sub_P z ⟨hzP, hz_not_ox⟩ with
    ⟨L, ⟨hL, hzL, hLsub⟩, _⟩
  have hLP : L ⊆ P := fun w hw => (hLsub hw).1
  have hdisj_ox_L : Disjoint (line o x) L :=
    Set.disjoint_left.mpr fun _ hw1 hw2 => (hLsub hw2).2 hw1
  -- Pick p ∈ line x y \ {x, y, z}
  rcases exists_not_mem_triple_of_four_le (h4 (line x y) ⟨x, y, hxy, rfl⟩) x y z with
    ⟨p, hp_xy, hpx, hpy, hpz⟩
  have hpP : p ∈ P := hP.1 x hxP y hyP hp_xy
  have hp_not_ox : p ∉ line o x := by
    intro hp_ox
    have hpA : p ∈ A := hA o hoA x hxA hp_ox
    have hline : line x y = line x p := (line_eq_of_mem (refl_left x y) hp_xy hpx.symm).symm
    exact hyA (hA x hxA p hpA (hline ▸ refl_right x y))
  -- Intersect line o y and line o p with L via Proclus Postulate
  have huniq_inter : ∀ {w : X}, w ∈ P → w ∉ line o x →
      ∃! t : X, t ∈ line o w ∩ L := by
    intro w hwP hw_not_ox
    have hwo : w ≠ o := fun h => hw_not_ox (h ▸ refl_left o x)
    refine proclus_postulate hProclus hP hox_line hL ⟨o, w, hwo.symm, rfl⟩
      hox_sub_P hLP (hP.1 o (hox_sub_P (refl_left o x)) w hwP) hdisj_ox_L ?_
    refine ⟨o, ⟨refl_left o w, refl_left o x⟩, fun t ⟨ht_ow, ht_ox⟩ => ?_⟩
    by_contra hto
    have heq : line o w = line o x :=
      (line_eq_of_mem (refl_left o w) ht_ow (Ne.symm hto)).symm.trans
        (line_eq_of_mem (refl_left o x) ht_ox (Ne.symm hto))
    exact hw_not_ox (heq ▸ refl_right o w)
  rcases huniq_inter hyP hy_not_ox with ⟨u, ⟨hu_oy, huL⟩, _⟩
  rcases huniq_inter hpP hp_not_ox with ⟨q, ⟨hq_op, hqL⟩, _⟩
  have hu_ne_q : u ≠ q := by
    intro h
    have huo : u ≠ o := fun h' => (hLsub huL).2 (h' ▸ refl_left o x)
    have hoy_eq_op : line o y = line o p :=
      (line_eq_of_mem (refl_left o y) hu_oy huo.symm).symm.trans
        (line_eq_of_mem (refl_left o p) (h ▸ hq_op) huo.symm)
    have hp_oy : p ∈ line o y := hoy_eq_op ▸ refl_right o p
    have hline : line x y = line o y :=
      (line_eq_of_mem hp_xy (refl_right x y) hpy).symm.trans
        (line_eq_of_mem hp_oy (refl_right o y) hpy)
    have hx_oy : x ∈ line o y := hline ▸ refl_left x y
    exact hy_not_ox (mem_line_right_of_mem hx_oy hxo.symm)
  have hL_eq_uq : L = line u q := (hL.line_eq huL hqL hu_ne_q).symm
  -- Show P ∩ A = line o x, hence L ∩ A = ∅
  have hP_inter_A : P ∩ A = line o x := by
    apply Subset.antisymm _ (subset_inter hox_sub_P (hA o hoA x hxA))
    intro w ⟨hwP, hwA⟩
    by_contra hw_not_ox
    have hPeq : P = flatHull (insert w (line o x)) :=
      plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP hox_line hox_sub_P hwP hw_not_ox
    have hsubA : flatHull (insert w (line o x)) ⊆ A :=
      flatHull_minimal hA (insert_subset hwA (hA o hoA x hxA))
    exact hz_not (hA_sub (hsubA (hPeq ▸ hzP)))
  have hL_disj_A : L ∩ A = ∅ := by
    ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hwL, hwA⟩
    exact (hLsub hwL).2 (hP_inter_A ▸ ⟨(hLsub hwL).1, hwA⟩)
  -- Plane Q = flatHull (insert lam (line x b))
  have hxb_line : IsLine (line x b) := ⟨x, b, hxb, rfl⟩
  have hlam_not_xb : lam ∉ line x b := fun h => hlamA (hA x hxA b hbA h)
  set Q : Set X := flatHull (insert lam (line x b))
  have hQ : IsPlane Q := isPlane_flatHull_insert hxb_line hlam_not_xb
  have hxb_sub_Q : line x b ⊆ Q := Subset.trans (subset_insert lam _) (subset_flatHull _)
  have hlamQ : lam ∈ Q := subset_flatHull _ (Or.inl rfl)
  have hyQ : y ∈ Q := hQ.1 b (hxb_sub_Q (refl_right x b)) lam hlamQ hy_blam
  have hzQ : z ∈ Q := hQ.1 x (hxb_sub_Q (refl_left x b)) y hyQ hz
  have hpQ : p ∈ Q := hQ.1 x (hxb_sub_Q (refl_left x b)) y hyQ hp_xy
  have hlamz : lam ≠ z := fun h => hz_not (hΛ_sub (h ▸ hlamΛ))
  have hlamz_disj_xb : Disjoint (line lam z) (line x b) := by
    rw [Set.disjoint_left]
    intro c hc_lz hc_xb
    have hcA : c ∈ A := hA x hxA b hbA hc_xb
    have hlamc : lam ≠ c := fun h => hlamA (h ▸ hcA)
    exact hz_not (mem_lineUnion.mpr ⟨c, hcA, lam, hlamΛ,
      line_comm lam c ▸ mem_line_right_of_mem hc_lz hlamc⟩)
  have hlamp : lam ≠ p := by
    intro h
    have hxlam : x ≠ lam := fun h' => hlamA (h' ▸ hxA)
    have hline : line x y = line x lam :=
      (line_eq_of_mem (refl_left x y) (h.symm ▸ hp_xy) hxlam).symm
    exact hz_not (mem_lineUnion.mpr ⟨x, hxA, lam, hlamΛ, hline ▸ hz⟩)
  have huniq_lam : ∃! w : X, w ∈ line lam p ∩ line lam z := by
    refine ⟨lam, ⟨refl_left lam p, refl_left lam z⟩, fun w ⟨hw_lp, hw_lz⟩ => ?_⟩
    by_contra hwlam
    have heq : line lam p = line lam z :=
      (line_eq_of_mem (refl_left lam p) hw_lp (Ne.symm hwlam)).symm.trans
        (line_eq_of_mem (refl_left lam z) hw_lz (Ne.symm hwlam))
    have hp_lz : p ∈ line lam z := heq ▸ refl_right lam p
    have hxy_eq_lz : line x y = line lam z :=
      (line_eq_of_mem hp_xy hz hpz).symm.trans (line_eq_of_mem hp_lz (refl_right lam z) hpz)
    exact Set.disjoint_left.mp hlamz_disj_xb (hxy_eq_lz ▸ refl_left x y) (refl_left x b)
  rcases proclus_postulate hProclus hQ ⟨lam, z, hlamz, rfl⟩ hxb_line ⟨lam, p, hlamp, rfl⟩
      (hQ.1 lam hlamQ z hzQ) hxb_sub_Q (hQ.1 lam hlamQ p hpQ) hlamz_disj_xb huniq_lam with
    ⟨a, ⟨ha_lp, ha_xb⟩, _⟩
  have haA : a ∈ A := hA x hxA b hbA ha_xb
  have hlam_ne_a : lam ≠ a := fun h => hlamA (h ▸ haA)
  have hp_alam : p ∈ line a lam := line_comm lam a ▸ mem_line_right_of_mem ha_lp hlam_ne_a
  -- Show q, u ∈ lineUnion A Λ via 3-regularity
  have hq_in : q ∈ lineUnion A Λ := by
    have hp_in : p ∈ flatHull (insert lam ({o, a} : Set X)) :=
      isFlat_flatHull _ a (subset_flatHull _ (Or.inr (Or.inr rfl)))
        lam (subset_flatHull _ (Or.inl rfl)) hp_alam
    exact h3Reg_sub a haA lam hlamΛ hlamo
      (isFlat_flatHull _ o (subset_flatHull _ (Or.inr (Or.inl rfl))) p hp_in hq_op)
  have hu_in : u ∈ lineUnion A Λ := by
    have hy_in : y ∈ flatHull (insert lam ({o, b} : Set X)) :=
      isFlat_flatHull _ b (subset_flatHull _ (Or.inr (Or.inr rfl)))
        lam (subset_flatHull _ (Or.inl rfl)) hy_blam
    exact h3Reg_sub b hbA lam hlamΛ hlamo
      (isFlat_flatHull _ o (subset_flatHull _ (Or.inr (Or.inl rfl))) y hy_in hu_oy)
  exact hz_not (claim_4_1_6 h4 hAff hA hΛ hAΛ hu_in hq_in (hL_eq_uq ▸ hL_disj_A) (hL_eq_uq ▸ hzL))

/-- **Theorem 4.1.1**: Every 4-long affine liner is Playfair and regular. -/
theorem isPlayfair_and_isRegular_of_isLong_four_isAffine
    (h4 : IsLong X 4) (hAff : IsAffine X) : IsPlayfair X ∧ IsRegular X := by
  have h3Reg : IsKRegular X 3 := claim_4_1_5 h4 hAff
  have h3Long : IsLong X 3 := fun S hS => le_trans (by norm_num) (h4 S hS)
  have hPlay : IsPlayfair X := by
    by_cases hcard : (2 : Cardinal.{u}) < #X
    · have hPlay12 : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
        (playfair_tfae (X := X) hcard).out 1 2
      exact hPlay12.mpr ⟨hAff, h3Reg, h3Long⟩
    · push Not at hcard
      intro P _ hP
      exfalso
      have h3 : (3 : Cardinal.{u}) ≤ #X := by
        rw [← Cardinal.mk_univ, ← hP.2]
        exact le_trans (rank_le_mk P) (Cardinal.mk_le_mk_of_subset (subset_univ P))
      exact not_lt_of_ge (le_trans h3 hcard) (by norm_num)
  refine ⟨hPlay, fun A hA o ho b hb => ?_⟩
  have hob : o ≠ b := fun h => hb (h ▸ ho)
  have hΛ : IsLine (line o b) := ⟨o, b, hob, rfl⟩
  have hAΛ : A ∩ line o b = {o} := by
    ext t
    constructor
    · rintro ⟨htA, ht_ob⟩
      rw [mem_singleton_iff]
      by_contra hto
      have heq : line o t = line o b := line_eq_of_mem (refl_left o b) ht_ob (Ne.symm hto)
      exact hb (hA o ho t htA (heq ▸ refl_right o b))
    · rintro rfl; exact ⟨ho, refl_left t b⟩
  have hFlat : IsFlat (lineUnion A (line o b)) := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; rw [line_self]; exact singleton_subset_iff.mpr hx
    by_cases hdisj : line x y ∩ A = ∅
    · exact claim_4_1_6 h4 hAff hA hΛ hAΛ hx hy hdisj
    · rcases Set.nonempty_iff_ne_empty.mpr hdisj with ⟨α, hα_xy, hαA⟩
      by_cases hyα : y = α
      · have hxα : x ≠ α := fun h => hxy (h.trans hyα.symm)
        rw [← line_eq_of_mem hα_xy (refl_left x y) hxα.symm]
        exact claim_4_1_7 h4 hAff h3Reg hPlay hA hΛ hAΛ hαA hx
      · rw [← line_eq_of_mem hα_xy (refl_right x y) (Ne.symm hyα)]
        exact claim_4_1_7 h4 hAff h3Reg hPlay hA hΛ hAΛ hαA hy
  apply Subset.antisymm
  · refine flatHull_minimal hFlat ?_
    intro z hz
    rcases hz with rfl | hzA
    · exact mem_lineUnion.mpr ⟨o, ho, z, refl_right o z, refl_right o z⟩
    · exact mem_lineUnion.mpr ⟨z, hzA, o, refl_left o b, refl_left z o⟩
  · exact lineUnion_line_subset_flatHull_insert ho

end FourLongAffine

end Liner
