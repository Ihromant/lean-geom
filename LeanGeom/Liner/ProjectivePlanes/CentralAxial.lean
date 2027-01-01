import LeanGeom.Liner.ProjectivePlanes.Duality
import LeanGeom.Liner.Automorphisms

/-!
# Central and Axial Automorphisms of Projective Planes (Chapter 34, §34.4)

Formalizes axial automorphisms (Definition 34.4.1), the equivalence of central and axial
automorphisms in projective planes (Corollary 34.4.2), the subgroup `autCentralAxial P p L`
of automorphisms with centre `p` and axis `L`, Lemma 34.4.4, and Proposition 34.4.3
(`fixSet A = insert p L` for non-identity `A ∈ autCentralAxial P p L`).
-/

namespace Liner

universe u

section CentralAxial

variable {P : Type u} [Liner P]

/-- Definition 34.4.1 (2): A line `L` is an axis of an automorphism `A` if `A` fixes `L`
pointwise. -/
def IsAxis (A : LinerEquiv P P) (L : Set P) : Prop :=
  IsLine L ∧ L ⊆ fixSet A

/-- Definition 34.4.1 (2): An automorphism `A` is axial if it has an axis. -/
def IsAxial (A : LinerEquiv P P) : Prop :=
  ∃ L : Set P, IsAxis A L

lemma isAxial_iff_isHyperfixed (hPP : IsProjectivePlane P) (A : LinerEquiv P P) :
    IsAxial A ↔ IsHyperfixed A := by
  unfold IsAxial IsAxis IsHyperfixed
  constructor
  · rintro ⟨L, hL, hfix⟩
    exact ⟨L, (hPP.isHyperplane_iff_isLine L).mpr hL, hfix⟩
  · rintro ⟨L, hL, hfix⟩
    exact ⟨L, (hPP.isHyperplane_iff_isLine L).mp hL, hfix⟩

/-- Corollary 34.4.2: An automorphism of a projective plane is central iff it is axial. -/
theorem isCentral_iff_isAxial (hPP : IsProjectivePlane P) (A : LinerEquiv P P) :
    IsCentral A ↔ IsAxial A := by
  rw [isAxial_iff_isHyperfixed hPP]
  exact isCentral_iff_isHyperfixed_of_isProjective hPP.isProjective hPP.isLong_three
    hPP.isPlaneLiner.ge A

lemma IsProjectivePlane.centre_unique (hPP : IsProjectivePlane P) {A : LinerEquiv P P}
    (hne : A ≠ 1) {p q : P} (hp : IsCentre A p) (hq : IsCentre A q) : p = q :=
  IsCentral.centre_unique hPP.isLong_three hPP.isPlaneLiner.ge hne hp hq

lemma IsProjectivePlane.axis_unique (hPP : IsProjectivePlane P) {A : LinerEquiv P P}
    (hne : A ≠ 1) {L₁ L₂ : Set P} (h1 : IsAxis A L₁) (h2 : IsAxis A L₂) : L₁ = L₂ :=
  IsHyperfixed.hyperplane_unique hPP.isLong_three (isProaffine_of_isProjective hPP.isProjective)
    (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPP.isProjective))
    hPP.isPlaneLiner.ge hne
    ((hPP.isHyperplane_iff_isLine L₁).mpr h1.1) h1.2
    ((hPP.isHyperplane_iff_isLine L₂).mpr h2.1) h2.2

/-- The subgroup `Aut_{p, L}(P)` of automorphisms of `P` with centre `p` and axis `L`. -/
def autCentralAxial (P : Type u) [Liner P] (p : P) (L : Set P) : Subgroup (LinerEquiv P P) where
  carrier := {A : LinerEquiv P P | IsCentre A p ∧ L ⊆ fixSet A}
  one_mem' := ⟨isCentre_one p, fun _ _ => rfl⟩
  mul_mem' := fun {A B} hA hB => ⟨fun x => by
    rw [LinerEquiv.mul_image, hB.1 x, hA.1 x],
    fun x hx => by
      change A (B x) = x
      rw [hB.2 hx, hA.2 hx]⟩
  inv_mem' := fun {A} hA => ⟨hA.1.inv, fun x hx => by
    change A.symm x = x
    have hAx : A x = x := hA.2 hx
    conv_lhs => rw [← hAx]
    exact A.symm_apply_apply x⟩

lemma mem_autCentralAxial_iff {p : P} {L : Set P} {A : LinerEquiv P P} :
    A ∈ autCentralAxial P p L ↔ IsCentre A p ∧ L ⊆ fixSet A :=
  Iff.rfl

/-- Lemma 34.4.4: If `A ∈ Aut_{p, L}(P)` and `A a ≠ a`, then `A x ≠ x` for every
`x ∉ {p} ∪ L ∪ line a (A a)`. -/
lemma autCentralAxial_apply_ne_self (hPP : IsProjectivePlane P) {p : P} {L : Set P}
    (hL : IsLine L) {A : LinerEquiv P P} (hA : A ∈ autCentralAxial P p L)
    {a x : P} (ha : A a ≠ a) (hx : x ∉ insert p (L ∪ line a (A a))) :
    A x ≠ x := by
  have hxp : x ≠ p := fun h => hx (Or.inl h)
  have hxL : x ∉ L := fun h => hx (Or.inr (Or.inl h))
  have hxab : x ∉ line a (A a) := fun h => hx (Or.inr (Or.inr h))
  have hax : a ≠ x := fun h => hxab (h ▸ refl_left a (A a))
  have hne_ax_L : line a x ≠ L := fun h => hxL (h ▸ refl_right a x)
  obtain ⟨lam, ⟨hlam_ax, hlam_L⟩, -⟩ :=
    hPP.existsUnique_inter ⟨a, x, hax, rfl⟩ hL hne_ax_L
  have hlam_x : lam ≠ x := fun h => hxL (h ▸ hlam_L)
  have ha_ap : A a ∈ line a p := by
    have : A a ∈ A '' line a p := ⟨a, refl_left a p, rfl⟩
    rwa [hA.1 a] at this
  have hline_ap : line a (A a) = line a p :=
    line_eq_of_mem (refl_left a p) ha_ap ha.symm
  intro hAx
  have hAlam : A lam = lam := hA.2 hlam_L
  have ha_lx : a ∈ line lam x := mem_line_left_of_mem' hlam_ax hlam_x
  have hAa_lx : A a ∈ line lam x := by
    have := A.mem_line_iff.mpr ha_lx
    rwa [hAlam, hAx] at this
  have hne_lx_ap : line lam x ≠ line a p := fun h =>
    hxab (by rw [hline_ap, ← h]; exact refl_right lam x)
  have hap : a ≠ p := fun h => ha (by rw [h]; exact hA.1.apply_self)
  have heq := (hPP.existsUnique_inter ⟨lam, x, hlam_x, rfl⟩ ⟨a, p, hap, rfl⟩ hne_lx_ap).unique
    ⟨hAa_lx, ha_ap⟩ ⟨ha_lx, refl_left a p⟩
  exact ha heq

/-- Proposition 34.4.3: For any point-line pair `(p, L)` in a projective plane `P` and any
non-identity `A ∈ Aut_{p, L}(P)`, `fixSet A = insert p L`. -/
theorem autCentralAxial_fixSet (hPP : IsProjectivePlane P) {p : P} {L : Set P}
    (hL : IsLine L) {A : LinerEquiv P P} (hA : A ∈ autCentralAxial P p L) (hne : A ≠ 1) :
    fixSet A = insert p L := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    have hxp : x ≠ p := fun h => hnot (Or.inl h)
    have hxL : x ∉ L := fun h => hnot (Or.inr h)
    have hex_a : ∃ a : P, A a ≠ a := by
      by_contra hall
      push Not at hall
      exact hne (LinerEquiv.ext hall)
    obtain ⟨a, ha⟩ := hex_a
    have hxab : x ∈ line a (A a) := by
      by_contra hnotab
      exact autCentralAxial_apply_ne_self hPP hL hA ha
        (by
          simp only [Set.mem_insert_iff, Set.mem_union, not_or]
          exact ⟨hxp, hxL, hnotab⟩)
        hx
    have ha_ap : A a ∈ line a p := by
      have : A a ∈ A '' line a p := ⟨a, refl_left a p, rfl⟩
      rwa [hA.1 a] at this
    have hline_ap : line a (A a) = line a p :=
      line_eq_of_mem (refl_left a p) ha_ap ha.symm
    have hp_ab : p ∈ line a (A a) := hline_ap ▸ refl_right a p
    -- Find `c ∉ L ∪ line a (A a)` using Proposition 1.4.3
    have hex_c : ∃ c : P, c ∉ L ∪ line a (A a) := by
      classical
      by_contra hcov
      push Not at hcov
      let ℱ : Finset (Set P) := {L, line a (A a)}
      have hℱne : ℱ.Nonempty := ⟨L, by simp [ℱ]⟩
      have hℱflat : ∀ F ∈ ℱ, IsFlat F := by
        intro F hF
        simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · exact isFlat_of_isLine hL
        · exact isFlat_line a (A a)
      have hsub : (Set.univ : Set P) ⊆ ⋃ F ∈ ℱ, F := by
        intro z _
        simp only [Set.mem_iUnion, exists_prop]
        rcases hcov z with hzL | hzab
        · exact ⟨L, by simp [ℱ], hzL⟩
        · exact ⟨line a (A a), by simp [ℱ], hzab⟩
      have hcard : ℱ.card ≤ 2 := by
        calc ℱ.card ≤ ({L} : Finset (Set P)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by norm_num
      have hlong : IsLong P ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := by
        intro S hS
        have hle : ((ℱ.card + 1 : ℕ) : Cardinal.{u}) ≤ 3 := by
          exact_mod_cast Nat.add_le_add_right hcard 1
        exact le_trans hle (hPP.isLong_three S hS)
      obtain ⟨F, hF, hFsub⟩ :=
        exists_subset_of_subset_biUnion_flats isFlat_univ hℱne hℱflat hsub hlong
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · obtain ⟨q, hq⟩ := hPP.exists_not_mem_line hL
        exact hq (hFsub (Set.mem_univ q))
      · obtain ⟨q, hq⟩ := hPP.exists_not_mem_line ⟨a, A a, ha.symm, rfl⟩
        exact hq (hFsub (Set.mem_univ q))
    obtain ⟨c, hc⟩ := hex_c
    have hc_not : c ∉ insert p (L ∪ line a (A a)) := by
      simp only [Set.mem_insert_iff, Set.mem_union, not_or] at hc ⊢
      exact ⟨fun h => hc.2 (h ▸ hp_ab), hc.1, hc.2⟩
    have hc_move : A c ≠ c := autCentralAxial_apply_ne_self hPP hL hA ha hc_not
    have hc_cp : A c ∈ line c p := by
      have : A c ∈ A '' line c p := ⟨c, refl_left c p, rfl⟩
      rwa [hA.1 c] at this
    have hline_cp : line c (A c) = line c p :=
      line_eq_of_mem (refl_left c p) hc_cp hc_move.symm
    have hne_ap_cp : line a p ≠ line c p := fun h =>
      hc (Or.inr (hline_ap ▸ (h ▸ refl_left c p)))
    have hap : a ≠ p := fun h => ha (by rw [h]; exact hA.1.apply_self)
    have hcp : c ≠ p := fun h => hc_move (by rw [h]; exact hA.1.apply_self)
    have hx_not_cp : x ∉ line c (A c) := by
      rw [hline_cp]
      intro hxcp
      have hxp' := (hPP.existsUnique_inter ⟨a, p, hap, rfl⟩ ⟨c, p, hcp, rfl⟩ hne_ap_cp).unique
        ⟨hline_ap ▸ hxab, hxcp⟩ ⟨refl_right a p, refl_right c p⟩
      exact hxp hxp'
    exact autCentralAxial_apply_ne_self hPP hL hA hc_move
      (by
        simp only [Set.mem_insert_iff, Set.mem_union, not_or]
        exact ⟨hxp, hxL, hx_not_cp⟩)
      hx
  · intro x hx
    rcases hx with rfl | hxL
    · exact hA.1.apply_self
    · exact hA.2 hxL

end CentralAxial

end Liner
