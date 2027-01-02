import LeanGeom.Liner.TernarGeom
import LeanGeom.Liner.PlusAffine.Invertible

/-!
# Invertible-Dot Affine Spaces (Chapter 38, §38.1)

Formalization of §38.1 of *Liner Geometry*:
- Definition 38.1.1 (`IsInvertibleDot`)
- Theorem 38.1.2 (`isInvertibleDot_iff_forall_ternar_isInvertible`)
- Proposition 38.1.3 (`isInvertiblePlus_of_isInvertibleDot`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Definition 38.1.1: An affine liner `X` is *invertible-dot* if for all points
`o, a, b, d, β, γ, δ ∈ X` with
`line a b ∥ line d β ∥ line δ γ ∦ line a d ∥ line b δ ∥ line β γ`,
`(line b δ ∩ line d β ∩ line a γ).Nonempty`, and `o ∈ line a γ ∩ line b β`,
we have `o ∈ line d δ`. -/
def IsInvertibleDot (X : Type u) [Liner X] : Prop :=
  ∀ (o a b d β γ δ : X),
    IsParallel (line a b) (line d β) →
    IsParallel (line d β) (line δ γ) →
    ¬ IsParallel (line δ γ) (line a d) →
    IsParallel (line a d) (line b δ) →
    IsParallel (line b δ) (line β γ) →
    (line b δ ∩ line d β ∩ line a γ).Nonempty →
    o ∈ line a γ →
    o ∈ line b β →
    o ∈ line d δ

lemma IsInvertibleDot.subliner_of_isFlat (hInv : IsInvertibleDot X) {F : Set X} (hF : IsFlat F) :
    IsInvertibleDot F := by
  intro o a b d β γ δ h1 h2 h3 h4 h5 he ho1 ho2
  rw [isParallel_subliner_iff hF] at h1 h2 h3 h4 h5
  obtain ⟨e, ⟨he1, he2⟩, he3⟩ := he
  have he' : (line b.1 δ.1 ∩ line d.1 β.1 ∩ line a.1 γ.1).Nonempty :=
    ⟨e.1, ⟨he1, he2⟩, he3⟩
  exact hInv o.1 a.1 b.1 d.1 β.1 γ.1 δ.1 h1 h2 h3 h4 h5 he' ho1 ho2

private lemma mem_flat_of_isParallel_line {F : Set X} (hF : IsFlat F)
    {p q r s : X} (hpar : IsParallel (line p q) (line r s))
    (hr : r ∈ F) (hs : s ∈ F) (hp : p ∈ F) : q ∈ F := by
  have hsub := hpar.1 p (pair_subset_line p q (Or.inl rfl))
  have hq : q ∈ flatHull (insert p (line r s)) :=
    hsub (pair_subset_line p q (Or.inr rfl))
  exact flatHull_minimal hF (Set.insert_subset hp (hF r hr s hs)) hq

private lemma eq_of_isParallel_singleton {a x y : X}
    (hpar : IsParallel (line a a) (line x y)) : x = y := by
  have hsub := hpar.2 x (pair_subset_line x y (Or.inl rfl))
  have hy : y ∈ flatHull (insert x (line a a)) :=
    hsub (pair_subset_line x y (Or.inr rfl))
  rw [line_self, flatHull_pair] at hy
  by_contra hxy
  have h1 := hpar.1 a (pair_subset_line a a (Or.inl rfl))
  have hline : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
  have hsub2 : line x y ⊆ flatHull (insert x ({a} : Set X)) := by
    simpa [line_self] using hsub
  rw [flatHull_pair] at hsub2
  have hxa : x ≠ a := by
    rintro rfl
    rw [line_self] at hsub2
    exact hxy (Set.mem_singleton_iff.mp (hsub2 (pair_subset_line x y (Or.inr rfl)))).symm
  have hsub3 : line x y ⊆ line a a ∨
      (∃ u ∈ line x y, line x y ⊆ flatHull (insert u (line a a)) \ line a a) := by
    exact (isSubparallel_tfae (isKRanked_two (X := X)) (isFlat_line a a)
      (by rw [line_self, rank_singleton]; norm_num)).out 1 2 |>.mp hpar.2
  rcases hsub3 with hle | ⟨u, hu, hle⟩
  · rw [line_self] at hle
    exact hxy ((Set.mem_singleton_iff.mp (hle (pair_subset_line x y (Or.inl rfl)))).trans
      (Set.mem_singleton_iff.mp (hle (pair_subset_line x y (Or.inr rfl)))).symm)
  · have hmem : a ∈ line x y := by
      have hua : u ≠ a := fun h => (hle hu).2 (by rw [h, line_self]; exact rfl)
      have h_eq : line x y = line u a := by
        have hsub' : line x y ⊆ line u a := by
          intro z hz
          have := (hle hz).1
          rwa [line_self, flatHull_pair] at this
        exact (IsLine.line_eq ⟨u, a, hua, rfl⟩ (hsub' (pair_subset_line x y (Or.inl rfl)))
          (hsub' (pair_subset_line x y (Or.inr rfl))) hxy)
      rw [h_eq]
      exact pair_subset_line u a (Or.inr rfl)
    exact (hle hmem).2 (by rw [line_self]; exact rfl)

/-- Theorem 38.1.2 (forward): In an invertible-dot affine plane, every ternar's dot loop
is invertible. -/
private lemma dotUnit_isInvertible_of_isInvertibleDot (hAP : IsAffinePlane X)
    (hInv : IsInvertibleDot X) (B : AffineBase X) :
    IsInvertibleOp (B.dotUnit hAP) (B.eDiagUnit hAP) := by
  let pt : B.diag hAP × B.diag hAP → X := (B.coordChart hAP).symm
  let e : B.diag hAP := B.eDiag hAP
  refine ((dot_isInvertible_tfae hAP B).out 1 3).mpr ?_
  intro x y ho_xy
  by_cases hxy : x = y
  · subst hxy
    rwa [line_comm]
  have hxe : x.1 ≠ e := by
    intro h
    have hpt : pt (x.1, e) = e.1 := by
      rw [h]; exact (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP e).symm
    have hmem : pt (e, y.1) ∈ B.vertLine hAP e.1 := (B.fromCoord_spec hAP (e, y.1)).1
    have hline : line (pt (x.1, e)) (pt (e, y.1)) ⊆ B.vertLine hAP e.1 := by
      rw [hpt]
      exact isFlat_of_isLine (B.vertLine_spec hAP e.1).1 e.1 (B.vertLine_spec hAP e.1).2.1
        (pt (e, y.1)) hmem
    have hoV : B.o ∈ B.vertLine hAP e.1 := hline ho_xy
    rw [B.vertLine_eq_setOf_fst hAP e] at hoV
    have hco : B.coordX hAP B.o = B.oDiag hAP := congrArg Prod.fst (B.coordChart_o hAP)
    exact B.oDiag_ne_eDiag hAP (hco.symm.trans hoV)
  have hye : y.1 ≠ e := by
    intro h
    have hpt : pt (e, y.1) = e.1 := by
      rw [h]; exact (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP e).symm
    have hmem : pt (x.1, e) ∈ B.horizLine hAP e.1 := (B.fromCoord_spec hAP (x.1, e)).2
    have hline : line (pt (x.1, e)) (pt (e, y.1)) ⊆ B.horizLine hAP e.1 := by
      rw [hpt]
      exact isFlat_of_isLine (B.horizLine_spec hAP e.1).1 (pt (x.1, e)) hmem
        e.1 (B.horizLine_spec hAP e.1).2.1
    have hoH : B.o ∈ B.horizLine hAP e.1 := hline ho_xy
    rw [B.horizLine_eq_setOf_snd hAP e] at hoH
    have hco : B.coordY hAP B.o = B.oDiag hAP := congrArg Prod.snd (B.coordChart_o hAP)
    exact B.oDiag_ne_eDiag hAP (hco.symm.trans hoH)
  let a : X := x.1.1
  let b : X := pt (x.1, e)
  let d : X := pt (e, x.1)
  let β : X := pt (e, y.1)
  let γ : X := y.1.1
  let δ : X := pt (y.1, e)
  have ha_eq : a = pt (x.1, x.1) :=
    ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP x.1).symm).symm
  have hγ_eq : γ = pt (y.1, y.1) :=
    ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP y.1).symm).symm
  have hab_ne : a ≠ b := by
    intro h; rw [ha_eq] at h
    exact hxe (congrArg Prod.snd ((B.coordChart hAP).symm.injective h))
  have hdβ_ne : d ≠ β := by
    intro h
    exact hxy (Subtype.ext (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)))
  have hδγ_ne : δ ≠ γ := by
    intro h; rw [hγ_eq] at h
    exact hye (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm
  have had_ne : a ≠ d := by
    intro h; rw [ha_eq] at h
    exact hxe (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
  have hbδ_ne : b ≠ δ := by
    intro h
    exact hxy (Subtype.ext (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)))
  have hβγ_ne : β ≠ γ := by
    intro h; rw [hγ_eq] at h
    exact hye (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm
  have hline_ab : line a b = B.vertLine hAP x.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP x.1.1).1 (B.vertLine_spec hAP x.1.1).2.1
      (B.fromCoord_spec hAP (x.1, e)).1 hab_ne
  have hline_dβ : line d β = B.vertLine hAP e.1 :=
    IsLine.line_eq (B.vertLine_spec hAP e.1).1 (B.fromCoord_spec hAP (e, x.1)).1
      (B.fromCoord_spec hAP (e, y.1)).1 hdβ_ne
  have hline_δγ : line δ γ = B.vertLine hAP y.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP y.1.1).1 (B.fromCoord_spec hAP (y.1, e)).1
      (B.vertLine_spec hAP y.1.1).2.1 hδγ_ne
  have hline_ad : line a d = B.horizLine hAP x.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP x.1.1).1 (B.horizLine_spec hAP x.1.1).2.1
      (B.fromCoord_spec hAP (e, x.1)).2 had_ne
  have hline_bδ : line b δ = B.horizLine hAP e.1 :=
    IsLine.line_eq (B.horizLine_spec hAP e.1).1 (B.fromCoord_spec hAP (x.1, e)).2
      (B.fromCoord_spec hAP (y.1, e)).2 hbδ_ne
  have hline_βγ : line β γ = B.horizLine hAP y.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP y.1.1).1 (B.fromCoord_spec hAP (e, y.1)).2
      (B.horizLine_spec hAP y.1.1).2.1 hβγ_ne
  have haγ_ne : a ≠ γ := fun h => hxy (Subtype.ext (Subtype.ext h))
  have hline_aγ : line a γ = B.diag hAP :=
    IsLine.line_eq (B.isLine_diag hAP) x.1.2 y.1.2 haγ_ne
  have hpar1 : IsParallel (line a b) (line d β) := by
    rw [hline_ab, hline_dβ]
    exact hAP.isParallel_trans (B.vertLine_spec hAP x.1.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP e.1).1 (B.vertLine_spec hAP x.1.1).2.2
      (isParallel_symm (B.vertLine_spec hAP e.1).2.2)
  have hpar2 : IsParallel (line d β) (line δ γ) := by
    rw [hline_dβ, hline_δγ]
    exact hAP.isParallel_trans (B.vertLine_spec hAP e.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP y.1.1).1 (B.vertLine_spec hAP e.1).2.2
      (isParallel_symm (B.vertLine_spec hAP y.1.1).2.2)
  have hnotpar : ¬ IsParallel (line δ γ) (line a d) := by
    rw [hline_δγ, hline_ad]
    exact B.not_isParallel_vertLine_horizLine hAP y.1.1 x.1.1
  have hpar4 : IsParallel (line a d) (line b δ) := by
    rw [hline_ad, hline_bδ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP x.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP e.1).1 (B.horizLine_spec hAP x.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP e.1).2.2)
  have hpar5 : IsParallel (line b δ) (line β γ) := by
    rw [hline_bδ, hline_βγ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP e.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP y.1.1).1 (B.horizLine_spec hAP e.1).2.2
      (isParallel_symm (B.horizLine_spec hAP y.1.1).2.2)
  have he_mem : (line b δ ∩ line d β ∩ line a γ).Nonempty := by
    refine ⟨e.1, ⟨?_, ?_⟩, ?_⟩
    · rw [hline_bδ]; exact (B.horizLine_spec hAP e.1).2.1
    · rw [hline_dβ]; exact (B.vertLine_spec hAP e.1).2.1
    · rw [hline_aγ]; exact B.diunit_mem_diag hAP
  have ho_aγ : B.o ∈ line a γ := by rw [hline_aγ]; exact B.o_mem_diag hAP
  exact hInv B.o a b d β γ δ hpar1 hpar2 hnotpar hpar4 hpar5 he_mem ho_aγ ho_xy

/-- Theorem 38.1.2 (converse) in an affine plane. -/
private lemma isInvertibleDot_of_forall_ternar_isInvertible_plane (hAP : IsAffinePlane X)
    (hAll : ∀ (B : AffineBase X), IsInvertibleOp (B.dotUnit hAP) (B.eDiagUnit hAP)) :
    IsInvertibleDot X := by
  intro o a b d β γ δ h1 h2 h3 h4 h5 he ho_aγ ho_bβ
  obtain ⟨e, ⟨he_bδ, he_dβ⟩, he_aγ⟩ := he
  by_cases hab : a = b
  · subst hab
    have hdβ : d = β := eq_of_isParallel_singleton h1
    have hδγ : δ = γ := eq_of_isParallel_singleton (hdβ ▸ h2)
    subst hdβ; subst hδγ
    have hed : e = d := Set.mem_singleton_iff.mp (by rwa [line_self] at he_dβ)
    subst hed
    have had : a ≠ e := by
      rintro rfl; exact h3 (by rw [line_self, line_self]; exact isParallel_singleton δ a)
    have hline_eq : line a e = line a δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a e) (isFlat_line a δ)
        ⟨a, pair_subset_line a e (Or.inl rfl), pair_subset_line a δ (Or.inl rfl)⟩).mp h4
    have he_ne_δ : e ≠ δ := by
      rintro rfl; exact h3 (isParallel_symm h5)
    have hline_eq2 : line a e = line e δ := by
      rw [hline_eq]
      exact (line_eq_of_mem he_bδ (pair_subset_line a δ (Or.inr rfl)) he_ne_δ).symm
    rwa [← hline_eq2]
  by_cases had : a = d
  · subst had
    have hbδ : b = δ := eq_of_isParallel_singleton h4
    have hβγ : β = γ := eq_of_isParallel_singleton (hbδ ▸ h5)
    subst hbδ; subst hβγ
    have heb : e = b := Set.mem_singleton_iff.mp (by rwa [line_self] at he_bδ)
    subst heb
    have hline_eq : line a e = line a β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a e) (isFlat_line a β)
        ⟨a, pair_subset_line a e (Or.inl rfl), pair_subset_line a β (Or.inl rfl)⟩).mp h1
    have hline_eq2 : line a β = line e β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a β) (isFlat_line e β)
        ⟨β, pair_subset_line a β (Or.inr rfl), pair_subset_line e β (Or.inr rfl)⟩).mp h2
    rw [← hline_eq2, ← hline_eq] at ho_bβ
    exact ho_bβ
  have hdβ : d ≠ β := fun h => hab (eq_of_isParallel_singleton (isParallel_symm (h ▸ h1)))
  have hδγ : δ ≠ γ := fun h => hdβ (eq_of_isParallel_singleton (isParallel_symm (h ▸ h2)))
  have hbδ : b ≠ δ := fun h => had (eq_of_isParallel_singleton (isParallel_symm (h ▸ h4)))
  have hβγ : β ≠ γ := fun h => hbδ (eq_of_isParallel_singleton (isParallel_symm (h ▸ h5)))
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hLdβ : IsLine (line d β) := ⟨d, β, hdβ, rfl⟩
  have hLδγ : IsLine (line δ γ) := ⟨δ, γ, hδγ, rfl⟩
  have hLad : IsLine (line a d) := ⟨a, d, had, rfl⟩
  have hLbδ : IsLine (line b δ) := ⟨b, δ, hbδ, rfl⟩
  have hLβγ : IsLine (line β γ) := ⟨β, γ, hβγ, rfl⟩
  have hnot_ab_ad : ¬ IsParallel (line a b) (line a d) := fun h =>
    h3 (hAP.isParallel_trans hLδγ hLab hLad
      (isParallel_symm (hAP.isParallel_trans hLab hLdβ hLδγ h1 h2)) h)
  have hnot_dβ_bδ : ¬ IsParallel (line d β) (line b δ) := fun h =>
    hnot_ab_ad (hAP.isParallel_trans hLab hLdβ hLad h1
      (hAP.isParallel_trans hLdβ hLbδ hLad h (isParallel_symm h4)))
  have hbe : b ≠ e := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line d β)
      ⟨b, pair_subset_line a b (Or.inr rfl), he_dβ⟩).mp h1
    exact hnot_ab_ad (by
      have hd_ab : d ∈ line a b := heq ▸ pair_subset_line d β (Or.inl rfl)
      rw [IsLine.line_eq hLab (pair_subset_line a b (Or.inl rfl)) hd_ab had]
      exact isParallel_refl _)
  have hde : d ≠ e := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line b δ)
      ⟨d, pair_subset_line a d (Or.inr rfl), he_bδ⟩).mp h4
    exact hnot_ab_ad (by
      have hb_ad : b ∈ line a d := heq ▸ pair_subset_line b δ (Or.inl rfl)
      rw [IsLine.line_eq hLad (pair_subset_line a d (Or.inl rfl)) hb_ad hab]
      exact isParallel_refl _)
  have hβe : β ≠ e := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b δ) (isFlat_line β γ)
      ⟨β, he_bδ, pair_subset_line β γ (Or.inl rfl)⟩).mp h5
    have hγ_bδ : γ ∈ line b δ := heq ▸ pair_subset_line β γ (Or.inr rfl)
    have hnot_δγ_bδ : ¬ IsParallel (line δ γ) (line b δ) := fun h =>
      h3 (hAP.isParallel_trans hLδγ hLbδ hLad h (isParallel_symm h4))
    exact hnot_δγ_bδ (by
      rw [IsLine.line_eq hLbδ (pair_subset_line b δ (Or.inr rfl)) hγ_bδ hδγ]
      exact isParallel_refl _)
  have hδe : δ ≠ e := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line d β) (isFlat_line δ γ)
      ⟨δ, he_dβ, pair_subset_line δ γ (Or.inl rfl)⟩).mp h2
    have hγ_dβ : γ ∈ line d β := heq ▸ pair_subset_line δ γ (Or.inr rfl)
    have hnot_dβ_βγ : ¬ IsParallel (line d β) (line β γ) := fun h =>
      hnot_dβ_bδ (hAP.isParallel_trans hLdβ hLβγ hLbδ h (isParallel_symm h5))
    exact hnot_dβ_βγ (by
      rw [IsLine.line_eq hLdβ (pair_subset_line d β (Or.inr rfl)) hγ_dβ hβγ]
      exact isParallel_refl _)
  have hae : a ≠ e := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line d β)
      ⟨a, pair_subset_line a b (Or.inl rfl), he_dβ⟩).mp h1
    exact hnot_ab_ad (by
      have hd_ab : d ∈ line a b := heq ▸ pair_subset_line d β (Or.inl rfl)
      rw [IsLine.line_eq hLab (pair_subset_line a b (Or.inl rfl)) hd_ab had]
      exact isParallel_refl _)
  have hγe : γ ≠ e := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line d β) (isFlat_line δ γ)
      ⟨γ, he_dβ, pair_subset_line δ γ (Or.inr rfl)⟩).mp h2
    have hδ_dβ : δ ∈ line d β := heq ▸ pair_subset_line δ γ (Or.inl rfl)
    exact hnot_dβ_bδ (by
      rw [← IsLine.line_eq hLdβ he_dβ hδ_dβ hδe.symm,
          ← IsLine.line_eq hLbδ he_bδ (pair_subset_line b δ (Or.inr rfl)) hδe.symm]
      exact isParallel_refl _)
  have haγ : a ≠ γ := by
    rintro rfl
    exact hae (Set.mem_singleton_iff.mp (by rwa [line_self] at he_aγ)).symm
  have hoe : o ≠ e := by
    rintro rfl
    have hβ_bδ : β ∈ line b δ := by
      have hsub : line b β ⊆ line b δ := by
        rw [← IsLine.line_eq hLbδ (pair_subset_line b δ (Or.inl rfl)) he_bδ hbe]
        exact (line_eq_of_mem (pair_subset_line b β (Or.inl rfl)) ho_bβ hbe).symm.subset
      exact hsub (pair_subset_line b β (Or.inr rfl))
    have huniq := hAP.existsUnique_inter_of_not_isParallel hLdβ hLbδ hnot_dβ_bδ
    exact hβe (huniq.unique ⟨pair_subset_line d β (Or.inr rfl), hβ_bδ⟩ ⟨he_dβ, he_bδ⟩)
  have hoa : o ≠ a := by
    rintro rfl
    have hβ_ab : β ∈ line o b := by
      have := line_eq_of_mem (pair_subset_line b β (Or.inl rfl)) ho_bβ (Ne.symm hab)
      rw [line_comm] at this
      exact this.symm ▸ pair_subset_line b β (Or.inr rfl)
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line o b) (isFlat_line d β)
      ⟨β, hβ_ab, pair_subset_line d β (Or.inr rfl)⟩).mp h1
    exact hnot_ab_ad (by
      have hd_ab : d ∈ line o b := heq ▸ pair_subset_line d β (Or.inl rfl)
      rw [IsLine.line_eq hLab (pair_subset_line o b (Or.inl rfl)) hd_ab had]
      exact isParallel_refl _)
  have hoγ : o ≠ γ := by
    rintro rfl
    have hb_βγ : b ∈ line β o := by
      have hβ_ne_γ : β ≠ o := hβγ
      have := line_eq_of_mem (pair_subset_line b β (Or.inr rfl)) ho_bβ hβ_ne_γ
      exact this.symm ▸ pair_subset_line b β (Or.inl rfl)
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b δ) (isFlat_line β o)
      ⟨b, pair_subset_line b δ (Or.inl rfl), hb_βγ⟩).mp h5
    have huniq := hAP.existsUnique_inter_of_not_isParallel hLdβ hLbδ hnot_dβ_bδ
    exact hβe (huniq.unique ⟨pair_subset_line d β (Or.inr rfl),
      heq.symm ▸ pair_subset_line β o (Or.inl rfl)⟩ ⟨he_dβ, he_bδ⟩)
  -- Construct affine base uow with o as origin and e as diunit
  let H₀ := parallelThrough hAP hLbδ o
  let V₀ := parallelThrough hAP hLdβ o
  have hH₀ := parallelThrough_spec hAP hLbδ o
  have hV₀ := parallelThrough_spec hAP hLdβ o
  have hnot_H₀_dβ : ¬ IsParallel H₀ (line d β) := fun h =>
    hnot_dβ_bδ (hAP.isParallel_trans hLdβ hH₀.1 hLbδ (isParallel_symm h) hH₀.2.2)
  have hnot_V₀_bδ : ¬ IsParallel V₀ (line b δ) := fun h =>
    hnot_dβ_bδ (hAP.isParallel_trans hLdβ hV₀.1 hLbδ (isParallel_symm hV₀.2.2) h)
  obtain ⟨u, huH₀, hudβ⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLdβ hnot_H₀_dβ).exists
  obtain ⟨w, hwV₀, hwbδ⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hV₀.1 hLbδ hnot_V₀_bδ).exists
  have hou : o ≠ u := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a γ) (isFlat_line d β)
      ⟨o, ho_aγ, hudβ⟩).mp
    have ho_dβ : o ∈ line d β := hudβ
    have hline_aγ_dβ : line a γ = line d β :=
      (line_eq_of_mem ho_aγ he_aγ hoe).symm.trans (line_eq_of_mem ho_dβ he_dβ hoe)
    have ha_dβ : a ∈ line d β := hline_aγ_dβ ▸ pair_subset_line a γ (Or.inl rfl)
    have heq1 := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line d β)
      ⟨a, pair_subset_line a b (Or.inl rfl), ha_dβ⟩).mp h1
    exact hnot_ab_ad (by
      have hd_ab : d ∈ line a b := heq1 ▸ pair_subset_line d β (Or.inl rfl)
      rw [IsLine.line_eq hLab (pair_subset_line a b (Or.inl rfl)) hd_ab had]
      exact isParallel_refl _)
  have how : o ≠ w := by
    rintro rfl
    have ho_bδ : o ∈ line b δ := hwbδ
    have hline_aγ_bδ : line a γ = line b δ :=
      (line_eq_of_mem ho_aγ he_aγ hoe).symm.trans (line_eq_of_mem ho_bδ he_bδ hoe)
    have ha_bδ : a ∈ line b δ := hline_aγ_bδ ▸ pair_subset_line a γ (Or.inl rfl)
    have heq4 := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line b δ)
      ⟨a, pair_subset_line a d (Or.inl rfl), ha_bδ⟩).mp h4
    exact hnot_ab_ad (by
      have hb_ad : b ∈ line a d := heq4 ▸ pair_subset_line b δ (Or.inl rfl)
      rw [IsLine.line_eq hLad (pair_subset_line a d (Or.inl rfl)) hb_ad hab]
      exact isParallel_refl _)
  have hline_ou : line o u = H₀ := IsLine.line_eq hH₀.1 hH₀.2.1 huH₀ hou
  have hline_ow : line o w = V₀ := IsLine.line_eq hV₀.1 hV₀.2.1 hwV₀ how
  have hnot_ou_ow : ¬ IsParallel (line o u) (line o w) := by
    rw [hline_ou, hline_ow]
    intro h
    exact hnot_dβ_bδ (hAP.isParallel_trans hLdβ hV₀.1 hLbδ (isParallel_symm hV₀.2.2)
      (hAP.isParallel_trans hV₀.1 hH₀.1 hLbδ (isParallel_symm h) hH₀.2.2))
  have hw_not_ou : w ∉ line o u := fun hw =>
    hnot_ou_ow (by
      rw [line_eq_of_mem (pair_subset_line o u (Or.inl rfl)) hw how]
      exact isParallel_refl _)
  have htri : IsTriangle u o w := by
    have hP : IsPlane (flatHull ({u, o, w} : Set X)) := by
      have : ({u, o, w} : Set X) = insert w {o, u} := by ext z; simp [or_comm, or_left_comm]
      rw [this, ← flatHull_insert_flatHull, flatHull_pair]
      exact isPlane_flatHull_insert ⟨o, u, hou, rfl⟩ hw_not_ou
    simpa [IsTriangle, rank_flatHull] using hP.2
  let B : AffineBase X := ⟨u, o, w, htri⟩
  have hue : u ≠ e := by
    rintro rfl
    exact hnot_H₀_dβ (by
      have he_H₀ : u ∈ H₀ := huH₀
      have hline_aγ_H₀ : line a γ = H₀ :=
        (line_eq_of_mem ho_aγ he_aγ hoe).symm.trans (IsLine.line_eq hH₀.1 hH₀.2.1 he_H₀ hoe)
      have ha_H₀ : a ∈ H₀ := hline_aγ_H₀ ▸ pair_subset_line a γ (Or.inl rfl)
      have hH₀_bδ : H₀ = line b δ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hH₀.1) (isFlat_line b δ)
          ⟨u, he_H₀, he_bδ⟩).mp hH₀.2.2
      have ha_bδ : a ∈ line b δ := hH₀_bδ ▸ ha_H₀
      have heq4 := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line b δ)
        ⟨a, pair_subset_line a d (Or.inl rfl), ha_bδ⟩).mp h4
      have hb_ad : b ∈ line a d := heq4 ▸ pair_subset_line b δ (Or.inl rfl)
      exact False.elim (hnot_ab_ad (by
        rw [IsLine.line_eq hLad (pair_subset_line a d (Or.inl rfl)) hb_ad hab]
        exact isParallel_refl _)))
  have hwe : w ≠ e := by
    rintro rfl
    have he_V₀ : w ∈ V₀ := hwV₀
    have hV₀_dβ : V₀ = line d β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hV₀.1) (isFlat_line d β)
        ⟨w, he_V₀, he_dβ⟩).mp hV₀.2.2
    have ho_dβ : o ∈ line d β := hV₀_dβ ▸ hV₀.2.1
    exact hou ((hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLdβ hnot_H₀_dβ).unique
      ⟨hH₀.2.1, ho_dβ⟩ ⟨huH₀, hudβ⟩)
  have hpara_e : IsParallelogram B.u B.o B.w e := by
    have hline_ue : line u e = line d β := IsLine.line_eq hLdβ hudβ he_dβ hue
    have hline_we : line w e = line b δ := IsLine.line_eq hLbδ hwbδ he_bδ hwe
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [line_comm u o, hline_ou, hline_we]; exact hH₀.2.2
    · intro heq
      rw [line_comm u o, hline_ou, hline_we] at heq
      exact how ((hAP.existsUnique_inter_of_not_isParallel hV₀.1 hLbδ hnot_V₀_bδ).unique
        ⟨hV₀.2.1, heq ▸ hH₀.2.1⟩ ⟨hwV₀, hwbδ⟩)
    · rw [hline_ow, hline_ue]; exact hV₀.2.2
    · intro heq
      rw [hline_ow, hline_ue] at heq
      exact hou ((hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLdβ hnot_H₀_dβ).unique
        ⟨hH₀.2.1, heq ▸ hV₀.2.1⟩ ⟨huH₀, hudβ⟩)
  have hdiunit : B.diunit hAP = e := ((B.existsUnique_diunit hAP).unique hpara_e
    (B.isParallelogram_diunit hAP)).symm
  have hdiag_eq : B.diag hAP = line a γ := by
    change line o (B.diunit hAP) = line a γ
    rw [hdiunit]
    exact line_eq_of_mem ho_aγ he_aγ hoe
  have hV_e : B.vertLine hAP e = line d β :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLdβ he_dβ
      (by change IsParallel (line d β) (line o w); rw [hline_ow]
          exact isParallel_symm hV₀.2.2)).symm
  have hH_e : B.horizLine hAP e = line b δ :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLbδ he_bδ
      (by change IsParallel (line b δ) (line o u); rw [hline_ou]
          exact isParallel_symm hH₀.2.2)).symm
  have hV_a : B.vertLine hAP a = line a b :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLab (pair_subset_line a b (Or.inl rfl))
      (by change IsParallel (line a b) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLab hLdβ hV₀.1 h1 (isParallel_symm hV₀.2.2))).symm
  have hH_a : B.horizLine hAP a = line a d :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLad (pair_subset_line a d (Or.inl rfl))
      (by change IsParallel (line a d) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLad hLbδ hH₀.1 h4 (isParallel_symm hH₀.2.2))).symm
  have hV_γ : B.vertLine hAP γ = line δ γ :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLδγ (pair_subset_line δ γ (Or.inr rfl))
      (by change IsParallel (line δ γ) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLδγ hLdβ hV₀.1 (isParallel_symm h2)
            (isParallel_symm hV₀.2.2))).symm
  have hH_γ : B.horizLine hAP γ = line β γ :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLβγ (pair_subset_line β γ (Or.inr rfl))
      (by change IsParallel (line β γ) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLβγ hLbδ hH₀.1 (isParallel_symm h5)
            (isParallel_symm hH₀.2.2))).symm
  let xD : B.diag hAP := ⟨a, hdiag_eq.symm ▸ pair_subset_line a γ (Or.inl rfl)⟩
  let yD : B.diag hAP := ⟨γ, hdiag_eq.symm ▸ pair_subset_line a γ (Or.inr rfl)⟩
  let xU : B.diagUnits hAP := ⟨xD, fun h => hoa (congrArg Subtype.val h).symm⟩
  let yU : B.diagUnits hAP := ⟨yD, fun h => hoγ (congrArg Subtype.val h).symm⟩
  have hb_pt : (B.coordChart hAP).symm (xU.1, B.eDiag hAP) = b := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP b xD).mpr (by
        have hmem : b ∈ B.vertLine hAP a := hV_a.symm ▸ pair_subset_line a b (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP a).2.1)).symm
    · exact ((B.coordY_eq_iff hAP b (B.eDiag hAP)).mpr (by
        have hmem : b ∈ B.horizLine hAP e := hH_e.symm ▸ pair_subset_line b δ (Or.inl rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]
        change (B.diunit hAP) ∈ B.horizLine hAP e
        rw [hdiunit]; exact (B.horizLine_spec hAP e).2.1)).symm
  have hβ_pt : (B.coordChart hAP).symm (B.eDiag hAP, yU.1) = β := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP β (B.eDiag hAP)).mpr (by
        have hmem : β ∈ B.vertLine hAP e := hV_e.symm ▸ pair_subset_line d β (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]
        change (B.diunit hAP) ∈ B.vertLine hAP e
        rw [hdiunit]; exact (B.vertLine_spec hAP e).2.1)).symm
    · exact ((B.coordY_eq_iff hAP β yD).mpr (by
        have hmem : β ∈ B.horizLine hAP γ := hH_γ.symm ▸ pair_subset_line β γ (Or.inl rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP γ).2.1)).symm
  have hd_pt : (B.coordChart hAP).symm (B.eDiag hAP, xU.1) = d := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP d (B.eDiag hAP)).mpr (by
        have hmem : d ∈ B.vertLine hAP e := hV_e.symm ▸ pair_subset_line d β (Or.inl rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]
        change (B.diunit hAP) ∈ B.vertLine hAP e
        rw [hdiunit]; exact (B.vertLine_spec hAP e).2.1)).symm
    · exact ((B.coordY_eq_iff hAP d xD).mpr (by
        have hmem : d ∈ B.horizLine hAP a := hH_a.symm ▸ pair_subset_line a d (Or.inr rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP a).2.1)).symm
  have hδ_pt : (B.coordChart hAP).symm (yU.1, B.eDiag hAP) = δ := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP δ yD).mpr (by
        have hmem : δ ∈ B.vertLine hAP γ := hV_γ.symm ▸ pair_subset_line δ γ (Or.inl rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP γ).2.1)).symm
    · exact ((B.coordY_eq_iff hAP δ (B.eDiag hAP)).mpr (by
        have hmem : δ ∈ B.horizLine hAP e := hH_e.symm ▸ pair_subset_line b δ (Or.inr rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]
        change (B.diunit hAP) ∈ B.horizLine hAP e
        rw [hdiunit]; exact (B.horizLine_spec hAP e).2.1)).symm
  have hcond := ((dot_isInvertible_tfae hAP B).out 1 3).mp (hAll B)
  have hres : B.o ∈ line ((B.coordChart hAP).symm (B.eDiag hAP, xU.1))
      ((B.coordChart hAP).symm (yU.1, B.eDiag hAP)) :=
    hcond xU yU (show B.o ∈ line ((B.coordChart hAP).symm (xU.1, B.eDiag hAP))
      ((B.coordChart hAP).symm (B.eDiag hAP, yU.1)) by rw [hb_pt, hβ_pt]; exact ho_bβ)
  rw [hd_pt, hδ_pt] at hres
  exact hres

/-- Theorem 38.1.2: An affine space `X` is invertible-dot if and only if for every ternar
of `X`, its dot loop `(R*, ·)` is invertible. -/
theorem isInvertibleDot_iff_forall_ternar_isInvertible (hAffSp : IsAffineSpace X) :
    IsInvertibleDot X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsInvertibleOp (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))
        (B.eDiagUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hInv P hP B
    exact dotUnit_isInvertible_of_isInvertibleDot
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)
      (hInv.subliner_of_isFlat hP.1) B
  · intro hAll o a b d β γ δ h1 h2 h3 h4 h5 he ho_aγ ho_bβ
    obtain ⟨e, ⟨he_bδ, he_dβ⟩, he_aγ⟩ := he
    by_cases hab : a = b
    · subst hab
      have hdβ : d = β := eq_of_isParallel_singleton h1
      have hδγ : δ = γ := eq_of_isParallel_singleton (hdβ ▸ h2)
      subst hdβ; subst hδγ
      have hed : e = d := Set.mem_singleton_iff.mp (by rwa [line_self] at he_dβ)
      subst hed
      have hline_eq : line a e = line a δ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a e) (isFlat_line a δ)
          ⟨a, pair_subset_line a e (Or.inl rfl), pair_subset_line a δ (Or.inl rfl)⟩).mp h4
      have he_ne_δ : e ≠ δ := by
        rintro rfl; exact h3 (isParallel_symm h5)
      have hline_eq2 : line a e = line e δ := by
        rw [hline_eq]
        exact (line_eq_of_mem he_bδ (pair_subset_line a δ (Or.inr rfl)) he_ne_δ).symm
      rwa [← hline_eq2]
    by_cases had : a = d
    · subst had
      have hbδ : b = δ := eq_of_isParallel_singleton h4
      have hβγ : β = γ := eq_of_isParallel_singleton (hbδ ▸ h5)
      subst hbδ; subst hβγ
      have heb : e = b := Set.mem_singleton_iff.mp (by rwa [line_self] at he_bδ)
      subst heb
      have hline_eq : line a e = line a β :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a e) (isFlat_line a β)
          ⟨a, pair_subset_line a e (Or.inl rfl), pair_subset_line a β (Or.inl rfl)⟩).mp h1
      have hline_eq2 : line a β = line e β :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a β) (isFlat_line e β)
          ⟨β, pair_subset_line a β (Or.inr rfl), pair_subset_line e β (Or.inr rfl)⟩).mp h2
      rw [← hline_eq2, ← hline_eq] at ho_bβ
      exact ho_bβ
    have hdβ : d ≠ β := fun h => hab (eq_of_isParallel_singleton (isParallel_symm (h ▸ h1)))
    have hδγ : δ ≠ γ := fun h => hdβ (eq_of_isParallel_singleton (isParallel_symm (h ▸ h2)))
    have hPA := isProaffine_of_isAffine hAffSp.isAffine
    have hnot_ab_ad : ¬ IsParallel (line a b) (line a d) := fun h =>
      h3 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hAffSp.isRegular
        ⟨δ, γ, hδγ, rfl⟩ ⟨a, b, hab, rfl⟩ ⟨a, d, had, rfl⟩
        (isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hAffSp.isRegular
          ⟨a, b, hab, rfl⟩ ⟨d, β, hdβ, rfl⟩ ⟨δ, γ, hδγ, rfl⟩ h1 h2)) h)
    have hd_not_ab : d ∉ line a b := fun hd_mem =>
      hnot_ab_ad (by
        rw [IsLine.line_eq ⟨a, b, hab, rfl⟩ (pair_subset_line a b (Or.inl rfl)) hd_mem had]
        exact isParallel_refl _)
    let P : Set X := flatHull (insert d (line a b))
    have hP : IsPlane P := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hd_not_ab
    have haP : a ∈ P := subset_flatHull _ (Or.inr (pair_subset_line a b (Or.inl rfl)))
    have hbP : b ∈ P := subset_flatHull _ (Or.inr (pair_subset_line a b (Or.inr rfl)))
    have hdP : d ∈ P := subset_flatHull _ (Or.inl rfl)
    have hδP : δ ∈ P := mem_flat_of_isParallel_line hP.1 (isParallel_symm h4) haP hdP hbP
    have hβP : β ∈ P := mem_flat_of_isParallel_line hP.1 (isParallel_symm h1) haP hbP hdP
    have hγP : γ ∈ P := mem_flat_of_isParallel_line hP.1 (isParallel_symm h5) hbP hδP hβP
    have heP : e ∈ P := hP.1 b hbP δ hδP he_bδ
    have hoP : o ∈ P := hP.1 a haP γ hγP ho_aγ
    have hInvP : IsInvertibleDot P :=
      isInvertibleDot_of_forall_ternar_isInvertible_plane
        (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) (hAll P hP)
    exact hInvP ⟨o, hoP⟩ ⟨a, haP⟩ ⟨b, hbP⟩ ⟨d, hdP⟩ ⟨β, hβP⟩ ⟨γ, hγP⟩ ⟨δ, hδP⟩
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h1)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h2)
      (fun h => h3 ((isParallel_subliner_iff hP.1 _ _ _ _).mp h))
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h4)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h5)
      ⟨⟨e, heP⟩, ⟨he_bδ, he_dβ⟩, he_aγ⟩ ho_aγ ho_bβ

/-- Proposition 38.1.3: Every invertible-dot affine space is invertible-plus. -/
theorem isInvertiblePlus_of_isInvertibleDot (hAffSp : IsAffineSpace X)
    (hInv : IsInvertibleDot X) : IsInvertiblePlus X := by
  intro a b c α β γ o ho_aα ho_bβ ho_cγ h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases hca : c = a
  · subst hca
    have hob : o = b := eq_of_isParallel_singleton h1
    subst hob
    have hoβ : o = β := eq_of_isParallel_singleton h2
    subst hoβ
    have hαγ : α = γ := eq_of_isParallel_singleton h3
    subst hαγ
    have hco_eq : line c o = line o α :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c o) (isFlat_line o α)
        ⟨o, pair_subset_line c o (Or.inr rfl), pair_subset_line o α (Or.inl rfl)⟩).mp h9
    rw [hco_eq, line_comm]
    exact isParallel_refl _
  by_cases hcβ : c = β
  · subst hcβ
    have hoa : o = a := eq_of_isParallel_singleton (isParallel_symm h7)
    subst hoa
    have hoα : o = α := eq_of_isParallel_singleton (isParallel_symm h6)
    subst hoα
    rw [line_comm c o]
    exact isParallel_refl _
  have hPA := isProaffine_of_isAffine hAffSp.isAffine
  have hReg := hAffSp.isRegular
  have hob : o ≠ b := fun h => hca (eq_of_isParallel_singleton (isParallel_symm (h ▸ h1))).symm
  have hoβ : o ≠ β := by rintro rfl; exact hob (eq_of_isParallel_singleton (isParallel_symm h2))
  have hαγ : α ≠ γ := fun h => hoβ (eq_of_isParallel_singleton (isParallel_symm (h ▸ h3)))
  have hoa : o ≠ a := fun h => hcβ (eq_of_isParallel_singleton (h ▸ h7))
  have hoα : o ≠ α := by rintro rfl; exact hoa (eq_of_isParallel_singleton h6)
  have hbγ : b ≠ γ := fun h => hoα (eq_of_isParallel_singleton (h ▸ h5))
  have hLac : IsLine (line a c) := ⟨a, c, fun h => hca h.symm, rfl⟩
  have hLob : IsLine (line o b) := ⟨o, b, hob, rfl⟩
  have hLoβ : IsLine (line o β) := ⟨o, β, hoβ, rfl⟩
  have hLαγ : IsLine (line α γ) := ⟨α, γ, hαγ, rfl⟩
  have hLbγ : IsLine (line b γ) := ⟨b, γ, hbγ, rfl⟩
  have hLoα : IsLine (line o α) := ⟨o, α, hoα, rfl⟩
  have hLoa : IsLine (line o a) := ⟨o, a, hoa, rfl⟩
  have hLcβ : IsLine (line c β) := ⟨c, β, hcβ, rfl⟩
  have hnot_ob_oa : ¬ IsParallel (line o b) (line o a) := fun h =>
    h4 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLαγ hLob hLbγ
      (isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        hLob hLoβ hLαγ h2 h3))
      (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLob hLoa hLbγ h
        (isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hLbγ hLoα hLoa h5 h6))))
  have ha_not_ob : a ∉ line o b := fun ha_mem =>
    hnot_ob_oa (by
      rw [IsLine.line_eq hLob (pair_subset_line o b (Or.inl rfl)) ha_mem hoa]
      exact isParallel_refl _)
  let P : Set X := flatHull (insert a (line o b))
  have hP : IsPlane P := isPlane_flatHull_insert hLob ha_not_ob
  have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hoP : o ∈ P := subset_flatHull _ (Or.inr (pair_subset_line o b (Or.inl rfl)))
  have hbP : b ∈ P := subset_flatHull _ (Or.inr (pair_subset_line o b (Or.inr rfl)))
  have haP : a ∈ P := subset_flatHull _ (Or.inl rfl)
  have hβP : β ∈ P := mem_flat_of_isParallel_line hP.1 (isParallel_symm h2) hoP hbP hoP
  have hαP : α ∈ P := mem_flat_of_isParallel_line hP.1 h6 hoP haP hoP
  have hcP : c ∈ P := mem_flat_of_isParallel_line hP.1 h1 hoP hbP haP
  have hγP : γ ∈ P := mem_flat_of_isParallel_line hP.1 h5 hoP hαP hbP
  have hco : c ≠ o := by
    rintro rfl
    exact hnot_ob_oa (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      hLob hLac hLoa (isParallel_symm h1) (by rw [line_comm]; exact isParallel_refl _))
  have hαβ : α ≠ β := by
    rintro rfl
    exact hnot_ob_oa (by
      have heq1 : line o b = line o α :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line o b) (isFlat_line o α)
          ⟨o, pair_subset_line o b (Or.inl rfl), pair_subset_line o α (Or.inl rfl)⟩).mp h2
      rw [heq1]; exact h6)
  by_contra hnotpar
  have hnotparP : ¬ IsParallel (line (⟨c, hcP⟩ : P) ⟨o, hoP⟩) (line ⟨α, hαP⟩ ⟨β, hβP⟩) :=
    fun h => hnotpar ((isParallel_subliner_iff hP.1 _ _ _ _).mp h)
  obtain ⟨o', ho'_co, ho'_αβ⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel
      ⟨⟨c, hcP⟩, ⟨o, hoP⟩, fun h => hco (congrArg Subtype.val h), rfl⟩
      ⟨⟨α, hαP⟩, ⟨β, hβP⟩, fun h => hαβ (congrArg Subtype.val h), rfl⟩ hnotparP).exists
  have hline_aα : line a α = line o a := by
    have haα : a ≠ α := by
      rintro rfl
      exact hoa (Set.mem_singleton_iff.mp (by rwa [line_self] at ho_aα))
    exact (line_eq_of_mem (pair_subset_line a α (Or.inl rfl)) ho_aα hoa.symm).symm.trans
      (line_comm a o)
  have hline_βb : line β b = line o b := by
    have hβb : β ≠ b := by
      rintro rfl
      exact hob (Set.mem_singleton_iff.mp (by rwa [line_self] at ho_bβ))
    rw [line_comm β b]
    exact (line_eq_of_mem (pair_subset_line b β (Or.inl rfl)) ho_bβ hob.symm).symm.trans
      (line_comm b o)
  have hline_cγ_co : line c γ = line c o := by
    exact (line_eq_of_mem (pair_subset_line c γ (Or.inl rfl)) ho_cγ hco).symm
  have ho'_ab : o'.1 ∈ line a b := by
    refine hInv o'.1 c β a α γ b ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hline_aα]; exact isParallel_symm h7
    · rw [hline_aα]
      exact isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        hLbγ hLoα hLoa h5 h6)
    · intro h
      exact h4 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLαγ hLac hLbγ
        (isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hLac hLob hLαγ h1 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            hLob hLoβ hLαγ h2 h3)))
        (by rw [line_comm a c]; exact isParallel_symm h))
    · rw [line_comm c a, hline_βb]; exact h1
    · rw [hline_βb]
      exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLob hLoβ hLαγ h2 h3
    · refine ⟨o, ⟨?_, ?_⟩, ho_cγ⟩
      · rw [hline_βb]; exact pair_subset_line o b (Or.inl rfl)
      · rw [hline_aα]; exact pair_subset_line o a (Or.inl rfl)
    · rw [hline_cγ_co]; exact ho'_co
    · rw [line_comm β α]; exact ho'_αβ
  have heq_ab_co : line a b = line c o :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line c o)
      ⟨o'.1, ho'_ab, ho'_co⟩).mp h8
  have ha_co : a ∈ line c o := heq_ab_co ▸ pair_subset_line a b (Or.inl rfl)
  have hline_ac_co : line a c = line c o :=
    IsLine.line_eq ⟨c, o, hco, rfl⟩ ha_co (pair_subset_line c o (Or.inl rfl)) (fun h => hca h.symm)
  exact hnot_ob_oa (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
    hLob hLac hLoa (isParallel_symm h1)
    (by rw [hline_ac_co,
      IsLine.line_eq ⟨c, o, hco, rfl⟩ (pair_subset_line c o (Or.inr rfl)) ha_co hoa]
        exact isParallel_refl _))

end Liner
