import LeanGeom.Liner.Pappian.Basic
import LeanGeom.Liner.Spread.Spreading
import LeanGeom.Liner.Spread.ParaPlayfair

/-!
# Para-Playfair Property of ω-Long Pappian Proclus Planes (Chapter 21, §21.4)

This file formalizes Lemmas 21.4.1–21.4.5 of *Liner Geometry*:
* `infinite_parallelClass_of_finite_missingParallels` (Lem 21.4.1)
* `exists_parallel_through_of_finite_missingParallels` (Lem 21.4.2)
* `exists_parallel_through_of_finite_missingParallels'` (Lem 21.4.3)
* `isPlayfair_of_finite_missingParallels` (Lem 21.4.4)
* `isParaPlayfair_of_isLong_aleph0_isPappian_isProclus_plane` (Lem 21.4.5)
-/

universe u

namespace Liner

open Cardinal

section Section21_4_Helpers

variable {X : Type u} [Liner X]

/-- The family `ℱ_b := {L ∈ ℒ_b : ℒ_{b'} ∩ L_∥ = ∅}` of lines through `b` having no parallel
through `b'`. -/
def missingParallels (b b' : X) : Set (Set X) :=
  {L : Set X | IsLine L ∧ b ∈ L ∧ ∀ Λ : Set X, IsLine Λ → b' ∈ Λ → ¬ IsParallel Λ L}

private lemma isKRanked_three_of_isProclus (hProcl : IsProclus X) : IsKRanked X 3 :=
  (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1

private lemma isParallel_lines_iff_plane (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) :
    IsParallel L Λ ↔ L = Λ ∨ L ∩ Λ = ∅ := by
  have h3rk := isKRanked_three_of_isProclus hProcl
  rw [isParallel_lines_iff h3rk hL hΛ]
  have hrk : rank (L ∪ Λ) ≤ 3 := by rw [← hPlane]; exact rank_mono (Set.subset_univ _)
  simp [hrk]

private lemma isParallel_trans_plane (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {A B C : Set X} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C :=
  isParallel_trans_lines_of_isProclus hProcl hA hB hC hAB hBC
    (by rw [← hPlane]; exact rank_mono (Set.subset_univ _))

private lemma inter_nonempty_of_not_isParallel_plane (hProcl : IsProclus X)
    (hPlane : IsPlaneLiner X) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (hnot : ¬ IsParallel L Λ) : (L ∩ Λ).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  exact hnot ((isParallel_lines_iff_plane hProcl hPlane hL hΛ).mpr (Or.inr hempty))

private lemma parallel_unique_plane (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {L Λ₁ Λ₂ : Set X} (hL : IsLine L) (hΛ₁ : IsLine Λ₁) (hΛ₂ : IsLine Λ₂)
    {p : X} (hp₁ : p ∈ Λ₁) (hp₂ : p ∈ Λ₂)
    (hpar₁ : IsParallel Λ₁ L) (hpar₂ : IsParallel Λ₂ L) : Λ₁ = Λ₂ := by
  have hpar : IsParallel Λ₁ Λ₂ :=
    isParallel_trans_plane hProcl hPlane hΛ₁ hL hΛ₂ hpar₁ hpar₂.symm
  exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ₁) (isFlat_of_isLine hΛ₂)
    ⟨p, hp₁, hp₂⟩).mp hpar

private lemma line_inter_sUnion_finite {L : Set X} (hL : IsLine L) {ℱ : Set (Set X)}
    (hℱfin : ℱ.Finite) (hℱline : ∀ M ∈ ℱ, IsLine M) (hnot : L ∉ ℱ) :
    (L ∩ ⋃₀ ℱ).Finite := by
  have hsub : L ∩ ⋃₀ ℱ ⊆ ⋃ M ∈ ℱ, L ∩ M := by
    rintro x ⟨hxL, M, hM, hxM⟩
    exact Set.mem_biUnion hM ⟨hxL, hxM⟩
  refine (hℱfin.biUnion fun M hM => ?_).subset hsub
  have hsub' : (L ∩ M).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    exact hnot (hL.eq_of_mem_two (hℱline M hM) hx.1 hy.1 hx.2 hy.2 hxy ▸ hM)
  exact hsub'.finite

private lemma line_infinite_of_isLong_aleph0 (hInf : IsLong X ℵ₀) {L : Set X} (hL : IsLine L) :
    L.Infinite :=
  Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp (hInf L hL))

private lemma exists_line_disjoint_finset_of_infinite_parallelClass
    (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) {Λ : Set X} (hΛ : IsLine Λ)
    (hinf : (parallelClass Λ).Infinite) {F : Set X} (hF : F.Finite) :
    ∃ Λ' ∈ parallelClass Λ, Λ' ∩ F = ∅ := by
  have hbad : {M ∈ parallelClass Λ | (M ∩ F).Nonempty}.Finite := by
    have hsub : {M ∈ parallelClass Λ | (M ∩ F).Nonempty} ⊆
        ⋃ x ∈ F, {M ∈ parallelClass Λ | x ∈ M} := by
      rintro M ⟨hM, x, hxM, hxF⟩
      exact Set.mem_biUnion hxF ⟨hM, hxM⟩
    refine (hF.biUnion fun x _ => ?_).subset hsub
    have hss : {M ∈ parallelClass Λ | x ∈ M}.Subsingleton := fun M₁ h₁ M₂ h₂ =>
      parallel_unique_plane hProcl hPlane hΛ h₁.1.1 h₂.1.1 h₁.2 h₂.2 h₁.1.2 h₂.1.2
    exact hss.finite
  obtain ⟨Λ', hΛ', hnot⟩ := (hinf.sdiff hbad).nonempty
  refine ⟨Λ', hΛ', ?_⟩
  by_contra hne
  exact hnot ⟨hΛ', Set.nonempty_iff_ne_empty.mpr hne⟩

private lemma exists_not_mem_finset_proper_flats (hInf : IsLong X ℵ₀)
    {ℱ : Finset (Set X)} (hℱne : ℱ.Nonempty) (hℱ : ∀ F ∈ ℱ, IsFlat F)
    (hprop : ∀ F ∈ ℱ, F ≠ Set.univ) : ∃ y : X, ∀ F ∈ ℱ, y ∉ F := by
  by_contra hno
  push Not at hno
  have hcov : (Set.univ : Set X) ⊆ ⋃ F ∈ ℱ, F := fun y _ => by
    obtain ⟨F, hF, hyF⟩ := hno y
    exact Set.mem_biUnion hF hyF
  have hlong : IsLong X ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
    le_trans (le_of_lt Cardinal.natCast_lt_aleph0) (hInf S hS)
  obtain ⟨F, hF, hsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ hℱne hℱ hcov hlong
  exact hprop F hF (Set.eq_univ_of_univ_subset hsub)

private lemma ne_univ_of_rank_le_two (hPlane : IsPlaneLiner X) {F : Set X} (hrk : rank F ≤ 2) :
    F ≠ Set.univ := by
  intro h
  rw [h, hPlane] at hrk
  exact absurd hrk (by norm_num)

end Section21_4_Helpers

section Section21_4_Lemmas

variable {X : Type u} [Liner X]

/-- **Lemma 21.4.1.** Let `X` be an `ℵ₀`-long Pappian Proclus plane and `b, b' ∈ X` be distinct
points such that `missingParallels b b'` is finite. Then for every line `Λ` not containing `b`
or `b'`, the parallel class `parallelClass Λ` is infinite. -/
theorem infinite_parallelClass_of_finite_missingParallels
    (hInf : IsLong X ℵ₀) (hPap : IsPappian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {b b' : X} (hbb' : b ≠ b') (hfin : (missingParallels b b').Finite)
    {Λ : Set X} (hΛ : IsLine Λ) (hbΛ : b ∉ Λ) (hb'Λ : b' ∉ Λ) :
    (parallelClass Λ).Infinite := by
  have hAP := hasAffinePappus_of_isPappian hPap
  have hΛ_not_F : Λ ∉ missingParallels b b' := fun h => hbΛ h.2.1
  have hΛ_inter_F : (Λ ∩ ⋃₀ missingParallels b b').Finite :=
    line_inter_sUnion_finite hΛ hfin (fun _ hM => hM.1) hΛ_not_F
  have hΛ_inter_bb' : (Λ ∩ line b b').Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have heq : Λ = line b b' := hΛ.eq_of_mem_two ⟨b, b', hbb', rfl⟩ hx.1 hy.1 hx.2 hy.2 hxy
    exact hbΛ (heq ▸ refl_left b b')
  have hbad_a' : (Λ ∩ (line b b' ∪ ⋃₀ missingParallels b b')).Finite := by
    rw [Set.inter_union_distrib_left]
    exact hΛ_inter_bb'.finite.union hΛ_inter_F
  obtain ⟨a', ha'Λ, ha'_not⟩ := ((line_infinite_of_isLong_aleph0 hInf hΛ).sdiff hbad_a').nonempty
  have ha'_not_bb' : a' ∉ line b b' := fun h => ha'_not ⟨ha'Λ, Or.inl h⟩
  have ha'_not_F : a' ∉ ⋃₀ missingParallels b b' := fun h => ha'_not ⟨ha'Λ, Or.inr h⟩
  have ha'b' : a' ≠ b' := fun h => hb'Λ (h ▸ ha'Λ)
  have ha'b : a' ≠ b := fun h => hbΛ (h ▸ ha'Λ)
  let L' : Set X := line a' b'
  have hL' : IsLine L' := ⟨a', b', ha'b', rfl⟩
  have hbL' : b ∉ L' := fun hb_in => by
    have heq : line a' b' = line b b' :=
      (line_eq_of_mem hb_in (refl_right a' b') hbb').symm
    exact ha'_not_bb' (heq ▸ refl_left a' b')
  have hL'_ne_Λ : L' ≠ Λ := fun h => hb'Λ (h ▸ refl_right a' b')
  have hL'_notpar_Λ : ¬ IsParallel L' Λ := fun hpar =>
    hL'_ne_Λ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL') (isFlat_of_isLine hΛ)
      ⟨a', refl_left a' b', ha'Λ⟩).mp hpar)
  have hL'_not_F : L' ∉ missingParallels b b' := fun h => hbL' h.2.1
  let F : Set X := L' ∩ ⋃₀ missingParallels b b'
  have hF_fin : F.Finite := line_inter_sUnion_finite hL' hfin (fun _ hM => hM.1) hL'_not_F
  let I : Set X := {x ∈ L' | line b x ∩ Λ = ∅}
  have hI_sub : I.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have hbx : IsLine (line b x) := ⟨b, x, fun h => hbL' (h ▸ hx.1), rfl⟩
    have hby : IsLine (line b y) := ⟨b, y, fun h => hbL' (h ▸ hy.1), rfl⟩
    have heq : line b x = line b y := parallel_unique_plane hProcl hPlane hΛ hbx hby
      (refl_left b x) (refl_left b y)
      ((isParallel_lines_iff_plane hProcl hPlane hbx hΛ).mpr (Or.inr hx.2))
      ((isParallel_lines_iff_plane hProcl hPlane hby hΛ).mpr (Or.inr hy.2))
    have hL'eq : line b x = L' := by
      rw [← hL'.line_eq hx.1 hy.1 hxy]
      exact (line_eq_of_mem (refl_right b x) (heq ▸ refl_right b y) hxy).symm
    exact hbL' (hL'eq ▸ refl_left b x)
  let J : Set X := {x ∈ L' | ∃ L : Set X, IsLine L ∧ b ∈ L ∧ IsParallel L L' ∧
    ∃ lam ∈ L ∩ Λ, IsParallel (line b x) (line lam b')}
  have hJ_sub : J.Subsingleton := by
    intro x hx y hy
    by_contra hxy
    obtain ⟨L₁, hL₁, hbL₁, hparL₁, lam₁, hlam₁, hparx⟩ := hx.2
    obtain ⟨L₂, hL₂, hbL₂, hparL₂, lam₂, hlam₂, hpary⟩ := hy.2
    have hL_eq : L₁ = L₂ :=
      parallel_unique_plane hProcl hPlane hL' hL₁ hL₂ hbL₁ hbL₂ hparL₁ hparL₂
    subst hL_eq
    have hlam_eq : lam₁ = lam₂ := by
      by_contra hne
      have h1 : L₁ = Λ := hL₁.eq_of_mem_two hΛ hlam₁.1 hlam₂.1 hlam₁.2 hlam₂.2 hne
      exact hbΛ (h1 ▸ hbL₁)
    subst hlam_eq
    have hbx : IsLine (line b x) := ⟨b, x, fun h => hbL' (h ▸ hx.1), rfl⟩
    have hby : IsLine (line b y) := ⟨b, y, fun h => hbL' (h ▸ hy.1), rfl⟩
    have hlam_b' : IsLine (line lam₁ b') := ⟨lam₁, b', fun h => hb'Λ (h ▸ hlam₁.2), rfl⟩
    have heq : line b x = line b y := parallel_unique_plane hProcl hPlane hlam_b' hbx hby
      (refl_left b x) (refl_left b y) hparx hpary
    have hL'eq : line b x = L' := by
      rw [← hL'.line_eq hx.1 hy.1 hxy]
      exact (line_eq_of_mem (refl_right b x) (heq ▸ refl_right b y) hxy).symm
    exact hbL' (hL'eq ▸ refl_left b x)
  let F' : Set X := ({a', b'} : Set X) ∪ F ∪ I ∪ J
  have hF'_fin : F'.Finite :=
    (((Set.toFinite ({a', b'} : Set X)).union hF_fin).union hI_sub.finite).union hJ_sub.finite
  have hex : ∀ c' ∈ L' \ F', ∃ M ∈ parallelClass Λ, c' ∈ M := by
    rintro c' ⟨hc'L', hc'not⟩
    have hc'a' : c' ≠ a' := fun h => hc'not (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have hc'b' : c' ≠ b' := fun h => hc'not (Or.inl (Or.inl (Or.inl (Or.inr h))))
    have hc'F : c' ∉ F := fun h => hc'not (Or.inl (Or.inl (Or.inr h)))
    have hc'I : c' ∉ I := fun h => hc'not (Or.inl (Or.inr h))
    have hc'J : c' ∉ J := fun h => hc'not (Or.inr h)
    have hbc' : b ≠ c' := fun h => hbL' (h ▸ hc'L')
    have hLbc' : IsLine (line b c') := ⟨b, c', hbc', rfl⟩
    have hbc'_not_F : line b c' ∉ missingParallels b b' := fun h =>
      hc'F ⟨hc'L', line b c', h, refl_right b c'⟩
    have ⟨Lc, hLc, hb'Lc, hLc_par⟩ :
        ∃ Lc : Set X, IsLine Lc ∧ b' ∈ Lc ∧ IsParallel Lc (line b c') := by
      by_contra hno
      push Not at hno
      exact hbc'_not_F ⟨hLbc', refl_left b c', hno⟩
    have hbc'_notpar_Λ : ¬ IsParallel (line b c') Λ := by
      intro hpar
      have hne : line b c' ≠ Λ := fun h => hbΛ (h ▸ refl_left b c')
      have hdisj := ((isParallel_lines_iff_plane hProcl hPlane hLbc' hΛ).mp hpar).resolve_left hne
      exact hc'I ⟨hc'L', hdisj⟩
    have hLc_notpar_Λ : ¬ IsParallel Lc Λ := fun hpar =>
      hbc'_notpar_Λ (isParallel_trans_plane hProcl hPlane hLbc' hLc hΛ hLc_par.symm hpar)
    obtain ⟨c, hcLc, hcΛ⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hLc hΛ hLc_notpar_Λ
    have hcb : c ≠ b := fun h => hbΛ (h ▸ hcΛ)
    have hcb' : c ≠ b' := fun h => hb'Λ (h ▸ hcΛ)
    have hca' : c ≠ a' := by
      intro h; subst h
      have hLc_L' : Lc = L' := (hLc.line_eq hcLc hb'Lc hcb').symm
      have hpar_L' : IsParallel L' (line b c') := hLc_L' ▸ hLc_par
      have heq : L' = line b c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL') (isFlat_line b c')
          ⟨c', hc'L', refl_right b c'⟩).mp hpar_L'
      exact hbL' (heq ▸ refl_left b c')
    have hLc_eq : Lc = line b' c := (hLc.line_eq hb'Lc hcLc hcb'.symm).symm
    have hLc_disj : line b c' ∩ line b' c = ∅ := by
      have hne : line b c' ≠ line b' c := by
        intro heq
        have hb'_in : b' ∈ line b c' := heq ▸ refl_left b' c
        have hL'eq : line b c' = L' := by
          rw [← hL'.line_eq (refl_right a' b') hc'L' hc'b'.symm]
          exact (line_eq_of_mem hb'_in (refl_right b c') hc'b'.symm).symm
        exact hbL' (hL'eq ▸ refl_left b c')
      have hpar' : IsParallel (line b c') (line b' c) := hLc_eq ▸ hLc_par.symm
      exact ((isParallel_lines_iff_plane hProcl hPlane hLbc'
        ⟨b', c, hcb'.symm, rfl⟩).mp hpar').resolve_left hne
    have hLcb : IsLine (line c b) := ⟨c, b, hcb, rfl⟩
    have hcb_notpar_L' : ¬ IsParallel (line c b) L' := by
      intro hpar
      apply hc'J
      refine ⟨hc'L', line c b, hLcb, refl_right c b, hpar, c, ⟨refl_left c b, hcΛ⟩, ?_⟩
      rw [line_comm c b', ← hLc_eq]
      exact hLc_par.symm
    have hcb_conc_L' : Concurrent (line c b) L' :=
      Concurrent.of_inter_nonempty_ne hLcb hL'
        (fun h => hbL' (h ▸ refl_right c b))
        (inter_nonempty_of_not_isParallel_plane hProcl hPlane hLcb hL' hcb_notpar_L')
    have hb'_not_cb : b' ∉ line c b := by
      intro hb'_in
      have h1 : line c b = line b' c := by
        rw [line_comm b' c]
        exact (line_eq_of_mem (refl_left c b) hb'_in hcb').symm
      exact not_mem_of_inter_eq_empty hLc_disj (refl_left b c') (h1 ▸ refl_right c b)
    have ha'_not_cb : a' ∉ line c b := by
      intro ha'_in
      have h1 : line c b = Λ := by
        rw [← hΛ.line_eq hcΛ ha'Λ hca']
        exact (line_eq_of_mem (refl_left c b) ha'_in hca').symm
      exact hbΛ (h1 ▸ refl_right c b)
    have hc'_not_cb : c' ∉ line c b := by
      intro hc'_in
      have h1 : line c b = line b c' := by
        rw [line_comm b c']
        exact (line_eq_of_mem hc'_in (refl_right c b) hbc'.symm).symm
      exact not_mem_of_inter_eq_empty hLc_disj (h1 ▸ refl_left c b) (refl_right b' c)
    have hc_not_L' : c ∉ L' := by
      intro hcL'
      exact hL'_ne_Λ (hL'.eq_of_mem_two hΛ hcL' (refl_left a' b') hcΛ ha'Λ hca')
    have hLa'b : IsLine (line a' b) := ⟨a', b, ha'b, rfl⟩
    have ha'b_not_F : line a' b ∉ missingParallels b b' := fun h =>
      ha'_not_F ⟨line a' b, h, refl_left a' b⟩
    have ⟨La, hLa, hb'La, hLa_par⟩ :
        ∃ La : Set X, IsLine La ∧ b' ∈ La ∧ IsParallel La (line a' b) := by
      by_contra hno
      push Not at hno
      exact ha'b_not_F ⟨hLa'b, refl_right a' b, hno⟩
    have ha'b_ne_cb : line a' b ≠ line c b := fun h => ha'_not_cb (h ▸ refl_left a' b)
    have hLa_notpar_cb : ¬ IsParallel La (line c b) := by
      intro hpar
      have hpar2 : IsParallel (line a' b) (line c b) :=
        isParallel_trans_plane hProcl hPlane hLa'b hLa hLcb hLa_par.symm hpar
      exact ha'b_ne_cb ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b) (isFlat_line c b)
        ⟨b, refl_right a' b, refl_right c b⟩).mp hpar2)
    obtain ⟨a, haLa, hacb⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hLa hLcb hLa_notpar_cb
    have hLa_disj : La ∩ line a' b = ∅ := by
      have hne : La ≠ line a' b := fun h => ha'_not_bb' (by
        have h1 : line a' b = line b b' := by
          exact (line_eq_of_mem (refl_right a' b) (h ▸ hb'La) hbb').symm
        exact h1 ▸ refl_left a' b)
      exact ((isParallel_lines_iff_plane hProcl hPlane hLa hLa'b).mp hLa_par).resolve_left hne
    have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hLa_disj (h ▸ haLa) (refl_right a' b)
    have hab' : a ≠ b' := fun h => hb'_not_cb (h ▸ hacb)
    have hLa_eq : La = line a b' := (hLa.line_eq haLa hb'La hab').symm
    have ha_not_L' : a ∉ L' := by
      intro haL'
      have hLa_L' : La = L' := hLa.eq_of_mem_two hL' haLa hb'La haL' (refl_right a' b') hab'
      exact not_mem_of_inter_eq_empty hLa_disj (hLa_L'.symm ▸ refl_left a' b') (refl_left a' b)
    have hac : a ≠ c := by
      intro h; subst h
      have hLa_Lc : La = Lc := hLa.eq_of_mem_two hLc haLa hb'La hcLc hb'Lc hcb'
      have hpar : IsParallel (line a' b) (line b c') :=
        isParallel_trans_plane hProcl hPlane hLa'b hLc hLbc' (hLa_Lc ▸ hLa_par.symm) hLc_par
      have heq : line a' b = line b c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b) (isFlat_line b c')
          ⟨b, refl_right a' b, refl_left b c'⟩).mp hpar
      have hL'eq : line b c' = L' := by
        rw [← hL'.line_eq (refl_left a' b') hc'L' hc'a'.symm]
        exact (line_eq_of_mem (heq ▸ refl_left a' b) (refl_right b c') hc'a'.symm).symm
      exact hbL' (hL'eq ▸ refl_left b c')
    have hdisj_ac : line a c' ∩ line a' c = ∅ :=
      hAP (line c b) L' hcb_conc_L' a b c a' b' c'
        ⟨hacb, ha_not_L'⟩ ⟨refl_right c b, hbL'⟩ ⟨refl_left c b, hc_not_L'⟩
        hab hac hcb.symm
        ⟨refl_left a' b', ha'_not_cb⟩ ⟨refl_right a' b', hb'_not_cb⟩ ⟨hc'L', hc'_not_cb⟩
        ha'b' hc'a'.symm hc'b'.symm
        (hLa_eq ▸ hLa_disj) hLc_disj
    have hLac' : IsLine (line a c') := ⟨a, c', fun h => ha_not_L' (h ▸ hc'L'), rfl⟩
    have ha'c_Λ : line a' c = Λ := hΛ.line_eq ha'Λ hcΛ hca'.symm
    refine ⟨line a c', ⟨hLac', ?_⟩, refl_right a c'⟩
    rw [isParallel_lines_iff_plane hProcl hPlane hLac' hΛ]
    exact Or.inr (ha'c_Λ ▸ hdisj_ac)
  have hinf_dom : (L' \ F').Infinite := (line_infinite_of_isLong_aleph0 hInf hL').sdiff hF'_fin
  have : Infinite {x : X // x ∈ L' \ F'} := Set.infinite_coe_iff.mpr hinf_dom
  let f : {x : X // x ∈ L' \ F'} → {M : Set X // M ∈ parallelClass Λ} :=
    fun x => ⟨(hex x.1 x.2).choose, (hex x.1 x.2).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hM_eq : (f x).1 = (f y).1 := congrArg Subtype.val hxy
    have hMx : x.1 ∈ (f x).1 := (hex x.1 x.2).choose_spec.2
    have hMy : y.1 ∈ (f x).1 := hM_eq ▸ (hex y.1 y.2).choose_spec.2
    have hM_L' : (f x).1 = L' :=
      (f x).2.1.eq_of_mem_two hL' hMx hMy x.2.1 y.2.1 hne
    exact hL'_notpar_Λ (hM_L' ▸ (f x).2.2)
  exact Set.infinite_coe_iff.mp (Infinite.of_injective f hf_inj)

/-- **Lemma 21.4.2.** Let `X` be an `ℵ₀`-long Pappian Proclus plane and `b, b' ∈ X` be distinct
points such that `missingParallels b b'` is finite. Then for every line `Λ` not containing `b`
or `b'` and every `c' ∉ line b b' ∪ ⋃₀ missingParallels b b'`, there exists a line through `c'`
parallel to `Λ`. -/
theorem exists_parallel_through_of_finite_missingParallels
    (hInf : IsLong X ℵ₀) (hPap : IsPappian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {b b' : X} (hbb' : b ≠ b') (hfin : (missingParallels b b').Finite)
    {Λ : Set X} (hΛ : IsLine Λ) (hbΛ : b ∉ Λ) (hb'Λ : b' ∉ Λ)
    {c' : X} (hc'_bb' : c' ∉ line b b') (hc'_F : c' ∉ ⋃₀ missingParallels b b') :
    ∃ M ∈ parallelClass Λ, c' ∈ M := by
  have hAP := hasAffinePappus_of_isPappian hPap
  by_contra hno
  push Not at hno
  have hc'b : c' ≠ b := fun h => hc'_bb' (h ▸ refl_left b b')
  have hc'b' : c' ≠ b' := fun h => hc'_bb' (h ▸ refl_right b b')
  let L' : Set X := line b' c'
  have hL' : IsLine L' := ⟨b', c', hc'b'.symm, rfl⟩
  have hbL' : b ∉ L' := fun hb_in => by
    have heq : line b' c' = line b b' := by
      rw [line_comm b b']
      exact (line_eq_of_mem (refl_left b' c') hb_in hbb'.symm).symm
    exact hc'_bb' (heq ▸ refl_right b' c')
  have hL'_notpar_Λ : ¬ IsParallel L' Λ := fun hpar => hno L' ⟨hL', hpar⟩ (refl_right b' c')
  have hLbc' : IsLine (line b c') := ⟨b, c', hc'b.symm, rfl⟩
  have hbc'_notpar_Λ : ¬ IsParallel (line b c') Λ :=
    fun hpar => hno (line b c') ⟨hLbc', hpar⟩ (refl_right b c')
  let F : Set X := L' ∩ ⋃₀ missingParallels b b'
  have hF_fin : F.Finite :=
    line_inter_sUnion_finite hL' hfin (fun _ hM => hM.1) (fun h => hbL' h.2.1)
  let I : Set X := {u : X | ∃ L : Set X, IsLine L ∧ b ∈ L ∧ IsParallel L L' ∧ u ∈ L ∧
    IsParallel (line u b') (line b c')}
  have hI_sub : I.Subsingleton := by
    intro u hu v hv
    by_contra huv
    obtain ⟨L₁, hL₁, hbL₁, hparL₁, huL₁, hparu⟩ := hu
    obtain ⟨L₂, hL₂, hbL₂, hparL₂, hvL₂, hparv⟩ := hv
    have hL_eq : L₁ = L₂ :=
      parallel_unique_plane hProcl hPlane hL' hL₁ hL₂ hbL₁ hbL₂ hparL₁ hparL₂
    subst hL_eq
    have hb'_not_L₁ : b' ∉ L₁ := fun hb'L₁ => by
      have heq : L₁ = L' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL₁) (isFlat_of_isLine hL')
          ⟨b', hb'L₁, refl_left b' c'⟩).mp hparL₁
      exact hbL' (heq ▸ hbL₁)
    have hub' : u ≠ b' := fun h => hb'_not_L₁ (h ▸ huL₁)
    have hvb' : v ≠ b' := fun h => hb'_not_L₁ (h ▸ hvL₂)
    have heq : line u b' = line v b' :=
      parallel_unique_plane hProcl hPlane hLbc' ⟨u, b', hub', rfl⟩ ⟨v, b', hvb', rfl⟩
        (refl_right u b') (refl_right v b') hparu hparv
    have hL₁_eq : line u b' = L₁ := by
      rw [← hL₁.line_eq huL₁ hvL₂ huv]
      exact (line_eq_of_mem (refl_left u b') (heq ▸ refl_left v b') huv).symm
    exact hb'_not_L₁ (hL₁_eq ▸ refl_right u b')
  let F' : Set X := ({c', b, b'} : Set X) ∪ F ∪ I
  have hF'_fin : F'.Finite :=
    ((Set.toFinite ({c', b, b'} : Set X)).union hF_fin).union hI_sub.finite
  have hinf := infinite_parallelClass_of_finite_missingParallels hInf hPap hProcl hPlane
    hbb' hfin hΛ hbΛ hb'Λ
  obtain ⟨Λ', hΛ'_mem, hΛ'_disj⟩ :=
    exists_line_disjoint_finset_of_infinite_parallelClass hProcl hPlane hΛ hinf hF'_fin
  have hΛ' : IsLine Λ' := hΛ'_mem.1
  have hΛ'_par : IsParallel Λ' Λ := hΛ'_mem.2
  have hnot_Λ' : ∀ x ∈ F', x ∉ Λ' := fun x hx hx' => not_mem_of_inter_eq_empty hΛ'_disj hx' hx
  have hbΛ' : b ∉ Λ' := hnot_Λ' b (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have hb'Λ' : b' ∉ Λ' := hnot_Λ' b' (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
  have hc'Λ' : c' ∉ Λ' := hnot_Λ' c' (Or.inl (Or.inl (Or.inl rfl)))
  have hL'_notpar_Λ' : ¬ IsParallel L' Λ' := fun hpar =>
    hL'_notpar_Λ (isParallel_trans_plane hProcl hPlane hL' hΛ' hΛ hpar hΛ'_par)
  obtain ⟨a', ha'L', ha'Λ'⟩ :=
    inter_nonempty_of_not_isParallel_plane hProcl hPlane hL' hΛ' hL'_notpar_Λ'
  have ha'b : a' ≠ b := fun h => hbΛ' (h ▸ ha'Λ')
  have ha'b' : a' ≠ b' := fun h => hb'Λ' (h ▸ ha'Λ')
  have ha'c' : a' ≠ c' := fun h => hc'Λ' (h ▸ ha'Λ')
  have ha'_not_F : a' ∉ F := fun h => hnot_Λ' a' (Or.inl (Or.inr h)) ha'Λ'
  have hLa'b : IsLine (line a' b) := ⟨a', b, ha'b, rfl⟩
  have ⟨La, hLa, hb'La, hLa_par⟩ :
      ∃ La : Set X, IsLine La ∧ b' ∈ La ∧ IsParallel La (line a' b) := by
    by_contra hno'; push Not at hno'
    exact ha'_not_F ⟨ha'L', line a' b, ⟨hLa'b, refl_right a' b, hno'⟩, refl_left a' b⟩
  have ⟨Lc, hLc, hb'Lc, hLc_par⟩ :
      ∃ Lc : Set X, IsLine Lc ∧ b' ∈ Lc ∧ IsParallel Lc (line b c') := by
    by_contra hno'; push Not at hno'
    exact hc'_F ⟨line b c', ⟨hLbc', refl_left b c', hno'⟩, refl_right b c'⟩
  have hLc_notpar_Λ' : ¬ IsParallel Lc Λ' := fun hpar =>
    hbc'_notpar_Λ (isParallel_trans_plane hProcl hPlane hLbc' hΛ' hΛ
      (isParallel_trans_plane hProcl hPlane hLbc' hLc hΛ' hLc_par.symm hpar) hΛ'_par)
  obtain ⟨c, hcLc, hcΛ'⟩ :=
    inter_nonempty_of_not_isParallel_plane hProcl hPlane hLc hΛ' hLc_notpar_Λ'
  have hcb : c ≠ b := fun h => hbΛ' (h ▸ hcΛ')
  have hcb' : c ≠ b' := fun h => hb'Λ' (h ▸ hcΛ')
  have hca' : c ≠ a' := by
    intro h; subst h
    have hLc_L' : Lc = L' := hLc.eq_of_mem_two hL' hb'Lc hcLc (refl_left b' c') ha'L' ha'b'.symm
    have heq : L' = line b c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL') (isFlat_line b c')
        ⟨c', refl_right b' c', refl_right b c'⟩).mp (hLc_L' ▸ hLc_par)
    exact hbL' (heq ▸ refl_left b c')
  have hLc_eq : Lc = line b' c := (hLc.line_eq hb'Lc hcLc hcb'.symm).symm
  have hLcb : IsLine (line c b) := ⟨c, b, hcb, rfl⟩
  have hcb_notpar_L' : ¬ IsParallel (line c b) L' := by
    intro hpar
    have hcI : c ∈ I := ⟨line c b, hLcb, refl_right c b, hpar, refl_left c b, by
      rw [line_comm c b', ← hLc_eq]; exact hLc_par⟩
    exact hnot_Λ' c (Or.inr hcI) hcΛ'
  have hcb_conc_L' : Concurrent (line c b) L' :=
    Concurrent.of_inter_nonempty_ne hLcb hL'
      (fun h => hbL' (h ▸ refl_right c b))
      (inter_nonempty_of_not_isParallel_plane hProcl hPlane hLcb hL' hcb_notpar_L')
  have hLc_disj : line b c' ∩ line b' c = ∅ := by
    have hne : line b c' ≠ line b' c := by
      intro heq
      have hL'eq : line b c' = L' := by
        rw [← hL'.line_eq (refl_left b' c') (refl_right b' c') hc'b'.symm]
        exact (line_eq_of_mem (heq ▸ refl_left b' c) (refl_right b c') hc'b'.symm).symm
      exact hbL' (hL'eq ▸ refl_left b c')
    exact ((isParallel_lines_iff_plane hProcl hPlane hLbc'
      ⟨b', c, hcb'.symm, rfl⟩).mp (hLc_eq ▸ hLc_par.symm)).resolve_left hne
  have hb'_not_cb : b' ∉ line c b := fun hb'_in => by
    have h1 : line c b = line b' c := by
      rw [line_comm b' c]; exact (line_eq_of_mem (refl_left c b) hb'_in hcb').symm
    exact not_mem_of_inter_eq_empty hLc_disj (refl_left b c') (h1 ▸ refl_right c b)
  have ha'_not_cb : a' ∉ line c b := fun ha'_in => by
    have h1 : line c b = Λ' := by
      rw [← hΛ'.line_eq hcΛ' ha'Λ' hca']
      exact (line_eq_of_mem (refl_left c b) ha'_in hca').symm
    exact hbΛ' (h1 ▸ refl_right c b)
  have hc'_not_cb : c' ∉ line c b := fun hc'_in => by
    have h1 : line c b = line b c' := by
      rw [line_comm b c']; exact (line_eq_of_mem hc'_in (refl_right c b) hc'b).symm
    exact not_mem_of_inter_eq_empty hLc_disj (h1 ▸ refl_left c b) (refl_right b' c)
  have hc_not_L' : c ∉ L' := fun hcL' =>
    hL'_notpar_Λ' ((hL'.eq_of_mem_two hΛ' hcL' ha'L' hcΛ' ha'Λ' hca') ▸ isParallel_refl Λ')
  have hLa_notpar_cb : ¬ IsParallel La (line c b) := fun hpar => by
    have hpar2 : IsParallel (line a' b) (line c b) :=
      isParallel_trans_plane hProcl hPlane hLa'b hLa hLcb hLa_par.symm hpar
    have heq : line a' b = line c b :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b) (isFlat_line c b)
        ⟨b, refl_right a' b, refl_right c b⟩).mp hpar2
    exact ha'_not_cb (heq ▸ refl_left a' b)
  obtain ⟨a, haLa, hacb⟩ :=
    inter_nonempty_of_not_isParallel_plane hProcl hPlane hLa hLcb hLa_notpar_cb
  have hLa_disj : La ∩ line a' b = ∅ := by
    have hne : La ≠ line a' b := fun h => by
      have hL'eq : line a' b = L' := by
        rw [← hL'.line_eq ha'L' (refl_left b' c') ha'b']
        exact (line_eq_of_mem (refl_left a' b) (h ▸ hb'La) ha'b').symm
      exact hbL' (hL'eq ▸ refl_right a' b)
    exact ((isParallel_lines_iff_plane hProcl hPlane hLa hLa'b).mp hLa_par).resolve_left hne
  have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hLa_disj (h ▸ haLa) (refl_right a' b)
  have hab' : a ≠ b' := fun h => hb'_not_cb (h ▸ hacb)
  have hLa_eq : La = line a b' := (hLa.line_eq haLa hb'La hab').symm
  have ha_not_L' : a ∉ L' := fun haL' => by
    have hLa_L' : La = L' := hLa.eq_of_mem_two hL' haLa hb'La haL' (refl_left b' c') hab'
    exact not_mem_of_inter_eq_empty hLa_disj (hLa_L'.symm ▸ ha'L') (refl_left a' b)
  have hac : a ≠ c := by
    intro h; subst h
    have hLa_Lc : La = Lc := hLa.eq_of_mem_two hLc haLa hb'La hcLc hb'Lc hcb'
    have hpar : IsParallel (line a' b) (line b c') :=
      isParallel_trans_plane hProcl hPlane hLa'b hLc hLbc' (hLa_Lc ▸ hLa_par.symm) hLc_par
    have heq : line a' b = line b c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b) (isFlat_line b c')
        ⟨b, refl_right a' b, refl_left b c'⟩).mp hpar
    have hL'eq : line b c' = L' := by
      rw [← hL'.line_eq ha'L' (refl_right b' c') ha'c']
      exact (line_eq_of_mem (heq ▸ refl_left a' b) (refl_right b c') ha'c').symm
    exact hbL' (hL'eq ▸ refl_left b c')
  have hdisj_ac : line a c' ∩ line a' c = ∅ :=
    hAP (line c b) L' hcb_conc_L' a b c a' b' c'
      ⟨hacb, ha_not_L'⟩ ⟨refl_right c b, hbL'⟩ ⟨refl_left c b, hc_not_L'⟩
      hab hac hcb.symm
      ⟨ha'L', ha'_not_cb⟩ ⟨refl_left b' c', hb'_not_cb⟩ ⟨refl_right b' c', hc'_not_cb⟩
      ha'b' ha'c' hc'b'.symm
      (hLa_eq ▸ hLa_disj) hLc_disj
  have hLac' : IsLine (line a c') := ⟨a, c', fun h => ha_not_L' (h ▸ refl_right b' c'), rfl⟩
  have ha'c_Λ' : line a' c = Λ' := hΛ'.line_eq ha'Λ' hcΛ' hca'.symm
  have hpar_ac'_Λ' : IsParallel (line a c') Λ' :=
    (isParallel_lines_iff_plane hProcl hPlane hLac' hΛ').mpr (Or.inr (ha'c_Λ' ▸ hdisj_ac))
  exact hno (line a c') ⟨hLac', isParallel_trans_plane hProcl hPlane hLac' hΛ' hΛ
    hpar_ac'_Λ' hΛ'_par⟩ (refl_right a c')

/-- **Lemma 21.4.3.** Let `X` be an `ℵ₀`-long Pappian Proclus plane and `p, p' ∈ X` be distinct
points such that `missingParallels p p'` is finite. Then for every line `Λ` not containing `p`
or `p'` and every `c ∈ X \ {p, p'}`, there exists a line through `c` parallel to `Λ`. -/
theorem exists_parallel_through_of_finite_missingParallels'
    (hInf : IsLong X ℵ₀) (hPap : IsPappian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {p p' : X} (hpp' : p ≠ p') (hfin : (missingParallels p p').Finite)
    {Λ : Set X} (hΛ : IsLine Λ) (hpΛ : p ∉ Λ) (hp'Λ : p' ∉ Λ)
    {c : X} (hcp : c ≠ p) (hcp' : c ≠ p') :
    ∃ M ∈ parallelClass Λ, c ∈ M := by
  have hAP := hasAffinePappus_of_isPappian hPap
  by_contra hno
  push Not at hno
  have hcΛ : c ∉ Λ := fun hc => hno Λ ⟨hΛ, isParallel_refl Λ⟩ hc
  have hΛ_inter_F : (Λ ∩ ⋃₀ missingParallels p p').Finite :=
    line_inter_sUnion_finite hΛ hfin (fun _ hM => hM.1) (fun h => hpΛ h.2.1)
  have hΛ_cp : (Λ ∩ line c p).Subsingleton := fun x hx y hy => by
    by_contra hxy
    exact hpΛ (hΛ.eq_of_mem_two ⟨c, p, hcp, rfl⟩ hx.1 hy.1 hx.2 hy.2 hxy ▸ refl_right c p)
  have hΛ_cp' : (Λ ∩ line c p').Subsingleton := fun x hx y hy => by
    by_contra hxy
    exact hp'Λ (hΛ.eq_of_mem_two ⟨c, p', hcp', rfl⟩ hx.1 hy.1 hx.2 hy.2 hxy ▸ refl_right c p')
  have hbad_a : (Λ ∩ (line c p ∪ line c p' ∪ ⋃₀ missingParallels p p')).Finite := by
    rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    exact (hΛ_cp.finite.union hΛ_cp'.finite).union hΛ_inter_F
  obtain ⟨a, haΛ, ha_not⟩ := ((line_infinite_of_isLong_aleph0 hInf hΛ).sdiff hbad_a).nonempty
  have ha_cp : a ∉ line c p := fun h => ha_not ⟨haΛ, Or.inl (Or.inl h)⟩
  have ha_cp' : a ∉ line c p' := fun h => ha_not ⟨haΛ, Or.inl (Or.inr h)⟩
  have hac : a ≠ c := fun h => hcΛ (h ▸ haΛ)
  have hap : a ≠ p := fun h => hpΛ (h ▸ haΛ)
  have hap' : a ≠ p' := fun h => hp'Λ (h ▸ haΛ)
  have hbad_q : (Λ ∩ ({a} ∪ line c p ∪ line c p')).Finite := by
    rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    exact (((Set.finite_singleton a).inter_of_right Λ).union hΛ_cp.finite).union hΛ_cp'.finite
  obtain ⟨q, hqΛ, hq_not⟩ := ((line_infinite_of_isLong_aleph0 hInf hΛ).sdiff hbad_q).nonempty
  have hqc : q ≠ c := fun h => hcΛ (h ▸ hqΛ)
  have hqa : q ≠ a := fun h => hq_not ⟨hqΛ, Or.inl (Or.inl h)⟩
  let Lc : Set X := line c q
  have hLc : IsLine Lc := ⟨c, q, hqc.symm, rfl⟩
  have hpLc : p ∉ Lc := fun hp_in =>
    hq_not ⟨hqΛ, Or.inl (Or.inr (by
      have heq : line c q = line c p := (line_eq_of_mem (refl_left c q) hp_in hcp).symm
      exact heq ▸ refl_right c q))⟩
  have hp'Lc : p' ∉ Lc := fun hp'_in =>
    hq_not ⟨hqΛ, Or.inr (by
      have heq : line c q = line c p' := (line_eq_of_mem (refl_left c q) hp'_in hcp').symm
      exact heq ▸ refl_right c q)⟩
  have haLc : a ∉ Lc := fun ha_in =>
    hcΛ (hLc.eq_of_mem_two hΛ ha_in (refl_right c q) haΛ hqΛ hqa.symm ▸ refl_left c q)
  have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
  have hp_ac : p ∉ line a c := fun hp_in =>
    ha_cp (by
      have heq : line a c = line c p := by
        exact (line_eq_of_mem (refl_right a c) hp_in hcp).symm
      exact heq ▸ refl_left a c)
  have hp'_ac : p' ∉ line a c := fun hp'_in =>
    ha_cp' (by
      have heq : line a c = line c p' := by
        exact (line_eq_of_mem (refl_right a c) hp'_in hcp').symm
      exact heq ▸ refl_left a c)
  have hac_inter_F : (line a c ∩ ⋃₀ missingParallels p p').Finite :=
    line_inter_sUnion_finite hLac hfin (fun _ hM => hM.1) (fun h => hp_ac h.2.1)
  have hac_pp' : (line a c ∩ line p p').Subsingleton := fun x hx y hy => by
    by_contra hxy
    exact hp_ac (hLac.eq_of_mem_two ⟨p, p', hpp', rfl⟩ hx.1 hy.1 hx.2 hy.2 hxy ▸ refl_left p p')
  have hbad_b : (line a c ∩ ({a, c} ∪ line p p' ∪ ⋃₀ missingParallels p p')).Finite := by
    rw [Set.inter_union_distrib_left, Set.inter_union_distrib_left]
    exact (((Set.toFinite ({a, c} : Set X)).inter_of_right _).union hac_pp'.finite).union
      hac_inter_F
  obtain ⟨b, hb_ac, hb_not⟩ := ((line_infinite_of_isLong_aleph0 hInf hLac).sdiff hbad_b).nonempty
  have hba : b ≠ a := fun h => hb_not ⟨hb_ac, Or.inl (Or.inl (Or.inl h))⟩
  have hbc : b ≠ c := fun h => hb_not ⟨hb_ac, Or.inl (Or.inl (Or.inr h))⟩
  have hb_pp' : b ∉ line p p' := fun h => hb_not ⟨hb_ac, Or.inl (Or.inr h)⟩
  have hb_F : b ∉ ⋃₀ missingParallels p p' := fun h => hb_not ⟨hb_ac, Or.inr h⟩
  obtain ⟨Lc', ⟨hLc', hLc'_par⟩, hbLc'⟩ :=
    exists_parallel_through_of_finite_missingParallels hInf hPap hProcl hPlane
      hpp' hfin hLc hpLc hp'Lc hb_pp' hb_F
  have hLc_notpar_Λ : ¬ IsParallel Lc Λ := fun hpar => hno Lc ⟨hLc, hpar⟩ (refl_left c q)
  have hLc'_notpar_Λ : ¬ IsParallel Lc' Λ := fun hpar =>
    hLc_notpar_Λ (isParallel_trans_plane hProcl hPlane hLc hLc' hΛ hLc'_par.symm hpar)
  obtain ⟨c', hc'Lc', hc'Λ⟩ :=
    inter_nonempty_of_not_isParallel_plane hProcl hPlane hLc' hΛ hLc'_notpar_Λ
  have hc'a : c' ≠ a := by
    intro h; subst h
    have hLc'_eq : Lc' = line c' c :=
      hLc'.eq_of_mem_two hLac hc'Lc' hbLc' (refl_left c' c) hb_ac hba.symm
    have hpar : IsParallel (line c' c) Lc := hLc'_eq ▸ hLc'_par
    have heq : line c' c = Lc :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c' c) (isFlat_of_isLine hLc)
        ⟨c, refl_right c' c, refl_left c q⟩).mp hpar
    exact haLc (heq ▸ refl_left c' c)
  have hc'b : c' ≠ b := by
    intro h; subst h
    have h1 : line a c = Λ := hLac.eq_of_mem_two hΛ (refl_left a c) hb_ac haΛ hc'Λ hba.symm
    exact hcΛ (h1 ▸ refl_right a c)
  have hLc'_eq : Lc' = line b c' := (hLc'.line_eq hbLc' hc'Lc' hc'b.symm).symm
  let I : Set X := {u ∈ Lc | line u c' ∩ line a c = ∅}
  have hI_sub : I.Subsingleton := fun u hu v hv => by
    by_contra huv
    have hc'Lc_not : c' ∉ Lc := fun hc'Lc => by
      have heq : Lc' = Lc :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLc') (isFlat_of_isLine hLc)
          ⟨c', hc'Lc', hc'Lc⟩).mp hLc'_par
      exact haLc (hLac.eq_of_mem_two hLc hb_ac (refl_right a c) (heq ▸ hbLc')
        (refl_left c q) hbc ▸ refl_left a c)
    have huc' : IsLine (line u c') := ⟨u, c', fun h => hc'Lc_not (h ▸ hu.1), rfl⟩
    have hvc' : IsLine (line v c') := ⟨v, c', fun h => hc'Lc_not (h ▸ hv.1), rfl⟩
    have heq : line u c' = line v c' := parallel_unique_plane hProcl hPlane hLac huc' hvc'
      (refl_right u c') (refl_right v c')
      ((isParallel_lines_iff_plane hProcl hPlane huc' hLac).mpr (Or.inr hu.2))
      ((isParallel_lines_iff_plane hProcl hPlane hvc' hLac).mpr (Or.inr hv.2))
    have hLc_eq : line u c' = Lc := by
      rw [← hLc.line_eq hu.1 hv.1 huv]
      exact (line_eq_of_mem (refl_left u c') (heq ▸ refl_left v c') huv).symm
    exact hc'Lc_not (hLc_eq ▸ refl_right u c')
  have hLc_F : (Lc ∩ ⋃₀ missingParallels p p').Finite :=
    line_inter_sUnion_finite hLc hfin (fun _ hM => hM.1) (fun h => hpLc h.2.1)
  have hLc_inter_sub : ∀ {M : Set X}, IsLine M → M ≠ Lc → (Lc ∩ M).Subsingleton :=
    fun hM hne x hx y hy => by
      by_contra hxy
      exact hne (hM.eq_of_mem_two hLc hx.2 hy.2 hx.1 hy.1 hxy)
  have hbad_b' : (Lc ∩ ({c} ∪ Λ ∪ I ∪ line a p ∪ line a p' ∪ line p p' ∪
      ⋃₀ missingParallels p p')).Finite := by
    simp only [Set.inter_union_distrib_left]
    refine ((((((Set.finite_singleton c).inter_of_right _).union
      (hLc_inter_sub hΛ (fun h => hcΛ (h ▸ refl_left c q))).finite).union
      (hI_sub.finite.inter_of_right _)).union
      (hLc_inter_sub ⟨a, p, hap, rfl⟩ (fun h => hpLc (h ▸ refl_right a p))).finite).union
      (hLc_inter_sub ⟨a, p', hap', rfl⟩ (fun h => hp'Lc (h ▸ refl_right a p'))).finite).union
      (hLc_inter_sub ⟨p, p', hpp', rfl⟩ (fun h => hpLc (h ▸ refl_left p p'))).finite |>.union
      hLc_F
  obtain ⟨b', hb'Lc, hb'_not⟩ := ((line_infinite_of_isLong_aleph0 hInf hLc).sdiff hbad_b').nonempty
  have hb'c : b' ≠ c :=
    fun h => hb'_not ⟨hb'Lc, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))⟩
  have hb'Λ : b' ∉ Λ :=
    fun h => hb'_not ⟨hb'Lc, Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))⟩
  have hb'I : b' ∉ I :=
    fun h => hb'_not ⟨hb'Lc, Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))⟩
  have hb'_ap : b' ∉ line a p :=
    fun h => hb'_not ⟨hb'Lc, Or.inl (Or.inl (Or.inl (Or.inr h)))⟩
  have hb'_ap' : b' ∉ line a p' :=
    fun h => hb'_not ⟨hb'Lc, Or.inl (Or.inl (Or.inr h))⟩
  have hb'a : b' ≠ a := fun h => haLc (h ▸ hb'Lc)
  have hb'c' : b' ≠ c' := fun h => hb'Λ (h ▸ hc'Λ)
  have hLc_eq : Lc = line b' c := (hLc.line_eq hb'Lc (refl_left c q) hb'c).symm
  have hLab' : IsLine (line a b') := ⟨a, b', hb'a.symm, rfl⟩
  have hp_ab' : p ∉ line a b' := fun hp_in =>
    hb'_ap (line_eq_of_mem (refl_left a b') hp_in hap ▸ refl_right a b')
  have hp'_ab' : p' ∉ line a b' := fun hp'_in =>
    hb'_ap' (line_eq_of_mem (refl_left a b') hp'_in hap' ▸ refl_right a b')
  obtain ⟨La', ⟨hLa', hLa'_par⟩, hbLa'⟩ :=
    exists_parallel_through_of_finite_missingParallels hInf hPap hProcl hPlane
      hpp' hfin hLab' hp_ab' hp'_ab' hb_pp' hb_F
  have hLc'b' : IsLine (line c' b') := ⟨c', b', hb'c'.symm, rfl⟩
  have hLa'_notpar_c'b' : ¬ IsParallel La' (line c' b') := by
    intro hpar
    have hpar2 : IsParallel (line a b') (line c' b') :=
      isParallel_trans_plane hProcl hPlane hLab' hLa' hLc'b' hLa'_par.symm hpar
    have heq : line a b' = line c' b' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line c' b')
        ⟨b', refl_right a b', refl_right c' b'⟩).mp hpar2
    have h1 : line a b' = Λ := by
      rw [← hΛ.line_eq haΛ hc'Λ hc'a.symm]
      exact (line_eq_of_mem (refl_left a b') (heq ▸ refl_left c' b') hc'a.symm).symm
    exact hb'Λ (h1 ▸ refl_right a b')
  obtain ⟨a', ha'La', ha'c'b'⟩ :=
    inter_nonempty_of_not_isParallel_plane hProcl hPlane hLa' hLc'b' hLa'_notpar_c'b'
  have hb'_not_ac : b' ∉ line a c := fun hb'_in =>
    haLc (hLac.eq_of_mem_two hLc hb'_in (refl_right a c) hb'Lc (refl_left c q) hb'c ▸ refl_left a c)
  have hLa'_disj : line a b' ∩ La' = ∅ := by
    have hne : line a b' ≠ La' := fun h =>
      hb'_not_ac (hLac.eq_of_mem_two hLab' (refl_left a c) hb_ac (refl_left a b')
        (h ▸ hbLa') hba.symm ▸ refl_right a b')
    exact ((isParallel_lines_iff_plane hProcl hPlane hLab' hLa').mp hLa'_par.symm).resolve_left hne
  have ha'b' : a' ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hLa'_disj (refl_right a b') (h ▸ ha'La')
  have ha'b : a' ≠ b := by
    intro h; subst h
    have h1 : line c' b' = line a' c' := by
      rw [line_comm a' c']
      exact (line_eq_of_mem (refl_left c' b') ha'c'b' hc'b).symm
    have hpar : IsParallel (line c' b') Lc := h1 ▸ hLc'_eq ▸ hLc'_par
    have heq : line c' b' = Lc :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c' b') (isFlat_of_isLine hLc)
        ⟨b', refl_right c' b', hb'Lc⟩).mp hpar
    have h2 : Lc' = Lc := by rw [hLc'_eq, ← h1, heq]
    exact haLc (hLac.eq_of_mem_two hLc hb_ac (refl_right a c) (h2 ▸ hbLc') (refl_left c q) hbc ▸
      refl_left a c)
  have hLa'_eq : La' = line a' b := (hLa'.line_eq ha'La' hbLa' ha'b).symm
  have ha'c' : a' ≠ c' := by
    intro h; subst h
    have hLa'_Lc' : La' = Lc' := hLa'.eq_of_mem_two hLc' ha'La' hbLa' hc'Lc' hbLc' hc'b
    have hpar : IsParallel (line a b') Lc :=
      isParallel_trans_plane hProcl hPlane hLab' hLc' hLc (hLa'_Lc' ▸ hLa'_par.symm) hLc'_par
    have heq : line a b' = Lc :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_of_isLine hLc)
        ⟨b', refl_right a b', hb'Lc⟩).mp hpar
    exact haLc (heq ▸ refl_left a b')
  have hc'b'_conc_ac : Concurrent (line a c) (line c' b') := by
    have hne_inter : (line a c ∩ line c' b').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hb'I ⟨hb'Lc, by rw [line_comm b' c', Set.inter_comm]; exact hempty⟩
    exact Concurrent.of_inter_nonempty_ne hLac hLc'b'
      (fun h => hb'_not_ac (h ▸ refl_right c' b')) hne_inter
  have hc'_not_ac : c' ∉ line a c := fun hc'_in =>
    hcΛ (hLac.eq_of_mem_two hΛ (refl_left a c) hc'_in haΛ hc'Λ hc'a.symm ▸ refl_right a c)
  have ha'_not_ac : a' ∉ line a c := fun ha'_in => by
    have h1 : La' = line a c := hLa'.eq_of_mem_two hLac ha'La' hbLa' ha'_in hb_ac ha'b
    exact not_mem_of_inter_eq_empty hLa'_disj (refl_left a b') (h1.symm ▸ refl_left a c)
  have ha_not_c'b' : a ∉ line c' b' := fun ha_in =>
    hb'Λ (hLc'b'.eq_of_mem_two hΛ (refl_left c' b') ha_in hc'Λ haΛ hc'a ▸ refl_right c' b')
  have hb_not_c'b' : b ∉ line c' b' := fun hb_in =>
    ha'b (by
      by_contra hne
      have h1 : La' = line c' b' := hLa'.eq_of_mem_two hLc'b' ha'La' hbLa' ha'c'b' hb_in hne
      exact hLa'_notpar_c'b' (h1 ▸ isParallel_refl _))
  have hc_not_c'b' : c ∉ line c' b' := fun hc_in => by
    have h1 : line c' b' = Lc :=
      hLc'b'.eq_of_mem_two hLc (refl_right c' b') hc_in hb'Lc (refl_left c q) hb'c
    have hc'Lc : c' ∈ Lc := h1 ▸ refl_left c' b'
    have h2 : Lc' = Lc :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLc') (isFlat_of_isLine hLc)
        ⟨c', hc'Lc', hc'Lc⟩).mp hLc'_par
    exact haLc (hLac.eq_of_mem_two hLc hb_ac (refl_right a c) (h2 ▸ hbLc') (refl_left c q) hbc ▸
      refl_left a c)
  have hLc'_disj : line b c' ∩ line b' c = ∅ := by
    have hne : line b c' ≠ line b' c := fun h => by
      have hb_in : b ∈ Lc := hLc_eq.symm ▸ h ▸ refl_left b c'
      exact haLc (hLac.eq_of_mem_two hLc hb_ac (refl_right a c) hb_in (refl_left c q) hbc ▸
        refl_left a c)
    have hpar : IsParallel (line b c') (line b' c) := hLc'_eq ▸ hLc_eq ▸ hLc'_par
    exact ((isParallel_lines_iff_plane hProcl hPlane ⟨b, c', hc'b.symm, rfl⟩
      ⟨b', c, hb'c, rfl⟩).mp hpar).resolve_left hne
  have hdisj_ac : line a c' ∩ line a' c = ∅ :=
    hAP (line a c) (line c' b') hc'b'_conc_ac a b c a' b' c'
      ⟨refl_left a c, ha_not_c'b'⟩ ⟨hb_ac, hb_not_c'b'⟩ ⟨refl_right a c, hc_not_c'b'⟩
      hba.symm hac hbc
      ⟨ha'c'b', ha'_not_ac⟩ ⟨refl_right c' b', hb'_not_ac⟩ ⟨refl_left c' b', hc'_not_ac⟩
      ha'b' ha'c' hb'c'
      (hLa'_eq ▸ hLa'_disj) hLc'_disj
  have ha'c : a' ≠ c := fun h => ha'_not_ac (h ▸ refl_right a c)
  have hLa'c : IsLine (line a' c) := ⟨a', c, ha'c, rfl⟩
  have hac'_Λ : line a c' = Λ := hΛ.line_eq haΛ hc'Λ hc'a.symm
  exact hno (line a' c) ⟨hLa'c, (isParallel_lines_iff_plane hProcl hPlane hLa'c hΛ).mpr
    (Or.inr (by rw [Set.inter_comm, ← hac'_Λ]; exact hdisj_ac))⟩ (refl_right a' c)

/-- **Lemma 21.4.4.** Let `X` be an `ℵ₀`-long Pappian Proclus plane and `b, b' ∈ X` be distinct
points such that `missingParallels b b'` is finite. Then `X` is Playfair. -/
theorem isPlayfair_of_finite_missingParallels
    (hInf : IsLong X ℵ₀) (hPap : IsPappian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {b b' : X} (hbb' : b ≠ b') (hfin : (missingParallels b b').Finite) :
    IsPlayfair X := by
  apply ((playfair_bolyai_tfae (X := X)).out 1 2).mpr
  refine ⟨hProcl, fun P Λ hP hΛ _ x hx => ?_⟩
  have hP_univ : P = Set.univ :=
    isKRanked_three_of_isProclus hProcl P Set.univ hP.1 isFlat_univ (Set.subset_univ _)
      (hP.2.trans hPlane.symm) (by rw [hP.2]; norm_num) (le_of_eq hP.2)
  subst hP_univ
  have hrk_Λ : rank Λ ≤ 2 := le_of_eq ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2
  have hrk_bb' : rank (line b b') ≤ 2 :=
    le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨b, b', hbb', rfl⟩).2
  obtain ⟨p, hp⟩ := exists_not_mem_finset_proper_flats hInf
    (ℱ := {({x} : Set X), Λ, line b b'}) (by simp)
    (by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      · exact isFlat_singleton x
      · exact isFlat_of_isLine hΛ
      · exact isFlat_line b b')
    (by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      · exact ne_univ_of_rank_le_two hPlane (by rw [rank_singleton]; norm_num)
      · exact ne_univ_of_rank_le_two hPlane hrk_Λ
      · exact ne_univ_of_rank_le_two hPlane hrk_bb')
  have hpx : p ≠ x := fun h => hp {x} (by simp) h
  have hpΛ : p ∉ Λ := hp Λ (by simp)
  have hp_bb' : p ∉ line b b' := hp (line b b') (by simp)
  obtain ⟨p', hp'⟩ := exists_not_mem_finset_proper_flats hInf
    (ℱ := {({x} : Set X), {p}, Λ, line b b'}) (by simp)
    (by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact isFlat_singleton x
      · exact isFlat_singleton p
      · exact isFlat_of_isLine hΛ
      · exact isFlat_line b b')
    (by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl
      · exact ne_univ_of_rank_le_two hPlane (by rw [rank_singleton]; norm_num)
      · exact ne_univ_of_rank_le_two hPlane (by rw [rank_singleton]; norm_num)
      · exact ne_univ_of_rank_le_two hPlane hrk_Λ
      · exact ne_univ_of_rank_le_two hPlane hrk_bb')
  have hp'x : p' ≠ x := fun h => hp' {x} (by simp) h
  have hp'p : p' ≠ p := fun h => hp' {p} (by simp) h
  have hp'Λ : p' ∉ Λ := hp' Λ (by simp)
  have hp'_bb' : p' ∉ line b b' := hp' (line b b') (by simp)
  have hFp_sub : missingParallels p p' ⊆ {line p b, line p b'} := by
    intro L hL
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hbL : b ∉ L := fun hb =>
      hnot.1 (hL.1.line_eq hL.2.1 hb (fun h => hp_bb' (h ▸ refl_left b b'))).symm
    have hb'L : b' ∉ L := fun hb' =>
      hnot.2 (hL.1.line_eq hL.2.1 hb' (fun h => hp_bb' (h ▸ refl_right b b'))).symm
    obtain ⟨M, ⟨hM, hMpar⟩, hp'M⟩ :=
      exists_parallel_through_of_finite_missingParallels' hInf hPap hProcl hPlane
        hbb' hfin hL.1 hbL hb'L
        (fun h => hp'_bb' (h ▸ refl_left b b')) (fun h => hp'_bb' (h ▸ refl_right b b'))
    exact hL.2.2 M hM hp'M hMpar
  have hFp_fin : (missingParallels p p').Finite :=
    (Set.toFinite ({line p b, line p b'} : Set (Set X))).subset hFp_sub
  obtain ⟨M, ⟨hM, hMpar⟩, hxM⟩ :=
    exists_parallel_through_of_finite_missingParallels' hInf hPap hProcl hPlane
      hp'p.symm hFp_fin hΛ hpΛ hp'Λ hpx.symm hp'x.symm
  have hM_ne_Λ : M ≠ Λ := fun h => hx.2 (h ▸ hxM)
  have hM_disj : M ∩ Λ = ∅ :=
    ((isParallel_lines_iff_plane hProcl hPlane hM hΛ).mp hMpar).resolve_left hM_ne_Λ
  exact ⟨M, hM, hxM, fun u hu => ⟨trivial, fun huΛ => not_mem_of_inter_eq_empty hM_disj hu huΛ⟩⟩

/-- **Lemma 21.4.5.** Every `ℵ₀`-long Pappian Proclus plane `X` is para-Playfair. -/
theorem isParaPlayfair_of_isLong_aleph0_isPappian_isProclus_plane
    (hInf : IsLong X ℵ₀) (hPap : IsPappian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) :
    IsParaPlayfair X := by
  by_contra hnotPP
  have hnotPlay : ¬ IsPlayfair X := fun h => hnotPP (isParaPlayfair_of_isPlayfair h)
  unfold IsParaPlayfair at hnotPP
  push Not at hnotPP
  obtain ⟨P, L, L', hP, hL, hL', _, _, hdisjLL', x, hx, hno_uniq⟩ := hnotPP
  have hP_univ : P = Set.univ :=
    isKRanked_three_of_isProclus hProcl P Set.univ hP.1 isFlat_univ (Set.subset_univ _)
      (hP.2.trans hPlane.symm) (by rw [hP.2]; norm_num) (le_of_eq hP.2)
  subst hP_univ
  have hxL : x ∉ L := hx.2
  have hLL'_empty : L ∩ L' = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisjLL'
  have hL_par_L' : IsParallel L L' :=
    (isParallel_lines_iff_plane hProcl hPlane hL hL').mpr (Or.inr hLL'_empty)
  have hno_par_L : ∀ M : Set X, IsLine M → x ∈ M → ¬ IsParallel M L := by
    intro M hM hxM hMpar
    apply hno_uniq
    have hM_ne_L : M ≠ L := fun h => hxL (h ▸ hxM)
    have hM_disj : M ∩ L = ∅ :=
      ((isParallel_lines_iff_plane hProcl hPlane hM hL).mp hMpar).resolve_left hM_ne_L
    have hM_mem : M ∈ parallelLines Set.univ L x :=
      ⟨hM, hxM, fun u hu => ⟨trivial, fun huL => not_mem_of_inter_eq_empty hM_disj hu huL⟩⟩
    exact ⟨M, hM_mem, fun N hN => hProcl Set.univ L ⟨isFlat_univ, hPlane⟩ hL
      (Set.subset_univ _) x hx hN hM_mem⟩
  have hno_par_L' : ∀ M : Set X, IsLine M → x ∈ M → ¬ IsParallel M L' := fun M hM hxM hpar =>
    hno_par_L M hM hxM (isParallel_trans_plane hProcl hPlane hM hL' hL hpar hL_par_L'.symm)
  have hxL' : x ∉ L' := fun hx' => hno_par_L' L' hL' hx' (isParallel_refl L')
  obtain ⟨c, hc⟩ := exists_not_mem_finset_proper_flats hInf
    (ℱ := {({x} : Set X), L, L'}) (by simp)
    (by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      · exact isFlat_singleton x
      · exact isFlat_of_isLine hL
      · exact isFlat_of_isLine hL')
    (by
      intro F hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with hF | hF | hF <;> rw [hF]
      · exact ne_univ_of_rank_le_two hPlane (by rw [rank_singleton]; norm_num)
      · exact ne_univ_of_rank_le_two hPlane
          (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2)
      · exact ne_univ_of_rank_le_two hPlane
          (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two L').mp hL').2))
  have hcx : c ≠ x := fun h => hc {x} (by simp) h
  have hcL : c ∉ L := hc L (by simp)
  have hcL' : c ∉ L' := hc L' (by simp)
  have hFx_empty : missingParallels x c = ∅ := by
    ext Λ; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hΛ, hxΛ, hΛ_miss⟩
    have hcΛ : c ∉ Λ := fun hc' => hΛ_miss Λ hΛ hc' (isParallel_refl Λ)
    obtain ⟨a, haΛ, haL⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hΛ hL (hno_par_L Λ hΛ hxΛ)
    have hax : a ≠ x := fun h => hxL (h ▸ haL)
    have hac : a ≠ c := fun h => hcL (h ▸ haL)
    have hΛ_eq : Λ = line a x := (hΛ.line_eq haΛ hxΛ hax).symm
    have hLcx : IsLine (line c x) := ⟨c, x, hcx, rfl⟩
    obtain ⟨a', ha'cx, ha'L'⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hLcx hL'
        (hno_par_L' (line c x) hLcx (refl_right c x))
    have ha'c : a' ≠ c := fun h => hcL' (h ▸ ha'L')
    have ha'x : a' ≠ x := fun h => hxL' (h ▸ ha'L')
    have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
    have hac_notpar_L' : ¬ IsParallel (line a c) L' := fun hpar => by
      have hparL : IsParallel (line a c) L :=
        isParallel_trans_plane hProcl hPlane hLac hL' hL hpar hL_par_L'.symm
      have heq : line a c = L :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_of_isLine hL)
          ⟨a, refl_left a c, haL⟩).mp hparL
      exact hcL (heq ▸ refl_right a c)
    obtain ⟨b, hbac, hbL'⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hLac hL' hac_notpar_L'
    have hba : b ≠ a := fun h => not_mem_of_inter_eq_empty hLL'_empty haL (h ▸ hbL')
    have hbc : b ≠ c := fun h => hcL' (h ▸ hbL')
    have hba' : b ≠ a' := by
      intro h; subst h
      have h1 : line c x = line a c :=
        (line_eq_of_mem (refl_left c x) ha'cx hbc.symm).symm.trans
          (line_eq_of_mem (refl_right a c) hbac hbc.symm)
      have hx_ac : x ∈ line a c := h1 ▸ refl_right c x
      have h2 : Λ = line a c := by
        rw [hΛ_eq]; exact line_eq_of_mem (refl_left a c) hx_ac hax
      exact hcΛ (h2.symm ▸ refl_right a c)
    have hb_not_ax : b ∉ line a x := by
      intro hb_in
      have h1 : line a x = line a c :=
        (line_eq_of_mem (refl_left a x) hb_in hba.symm).symm.trans
          (line_eq_of_mem (refl_left a c) hbac hba.symm)
      exact hcΛ (hΛ_eq.symm ▸ h1.symm ▸ refl_right a c)
    have hFa'_inf : (missingParallels a' b).Infinite := fun hfin =>
      hnotPlay (isPlayfair_of_finite_missingParallels hInf hPap hProcl hPlane hba'.symm hfin)
    have hpar_sub : {M ∈ missingParallels a' b | IsParallel M Λ}.Subsingleton := fun M₁ h₁ M₂ h₂ =>
      parallel_unique_plane hProcl hPlane hΛ h₁.1.1 h₂.1.1 h₁.1.2.1 h₂.1.2.1 h₁.2 h₂.2
    have hbad_Λ' : (({line a' x, line a' a, L'} : Set (Set X)) ∪
        {M ∈ missingParallels a' b | IsParallel M Λ}).Finite :=
      (Set.toFinite _).union hpar_sub.finite
    obtain ⟨Λ', hΛ'_mem, hΛ'_not⟩ := (hFa'_inf.sdiff hbad_Λ').nonempty
    have hΛ' : IsLine Λ' := hΛ'_mem.1
    have ha'Λ' : a' ∈ Λ' := hΛ'_mem.2.1
    have hΛ'_miss : ∀ M : Set X, IsLine M → b ∈ M → ¬ IsParallel M Λ' := hΛ'_mem.2.2
    have hΛ'_ne_a'x : Λ' ≠ line a' x := fun h => hΛ'_not (Or.inl (Or.inl h))
    have hΛ'_ne_a'a : Λ' ≠ line a' a := fun h => hΛ'_not (Or.inl (Or.inr (Or.inl h)))
    have hΛ'_ne_L' : Λ' ≠ L' := fun h => hΛ'_not (Or.inl (Or.inr (Or.inr h)))
    have hΛ'_notpar_Λ : ¬ IsParallel Λ' Λ := fun h => hΛ'_not (Or.inr ⟨hΛ'_mem, h⟩)
    have hΛ'_notpar_L : ¬ IsParallel Λ' L := fun hpar => by
      have hparL' : IsParallel Λ' L' :=
        isParallel_trans_plane hProcl hPlane hΛ' hL hL' hpar hL_par_L'
      exact hΛ'_ne_L' ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ')
        (isFlat_of_isLine hL') ⟨a', ha'Λ', ha'L'⟩).mp hparL')
    obtain ⟨b', hb'Λ', hb'L⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hΛ' hL hΛ'_notpar_L
    obtain ⟨c', hc'Λ', hc'Λ⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hΛ' hΛ hΛ'_notpar_Λ
    have ha'b' : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hLL'_empty hb'L (h ▸ ha'L')
    have ha'c' : a' ≠ c' := fun h => by
      have ha'Λ : a' ∈ Λ := h ▸ hc'Λ
      have h1 : Λ = line a' x := (hΛ.line_eq ha'Λ hxΛ ha'x).symm
      have hcx_eq : line c x = line a' x :=
        (line_eq_of_mem ha'cx (refl_right c x) ha'x).symm
      exact hcΛ (h1.symm ▸ hcx_eq ▸ refl_left c x)
    have hb'c' : b' ≠ c' := by
      intro h; subst h
      have h1 : b' = a := by
        by_contra hne
        exact hno_par_L Λ hΛ hxΛ (hΛ.eq_of_mem_two hL hc'Λ haΛ hb'L haL hne ▸ isParallel_refl L)
      exact hΛ'_ne_a'a (hΛ'.eq_of_mem_two ⟨a', a, fun h' =>
        not_mem_of_inter_eq_empty hLL'_empty haL (h' ▸ ha'L'), rfl⟩
        ha'Λ' (h1 ▸ hb'Λ') (refl_left a' a) (refl_right a' a) (h1 ▸ ha'b'))
    have ha_ne_b' : a ≠ b' := fun h =>
      hΛ'_ne_a'a (hΛ'.eq_of_mem_two ⟨a', a, fun h' =>
        not_mem_of_inter_eq_empty hLL'_empty haL (h' ▸ ha'L'), rfl⟩
        ha'Λ' (h ▸ hb'Λ') (refl_left a' a) (refl_right a' a) (h ▸ ha'b'))
    have hLab : IsLine (line a b) := ⟨a, b, hba.symm, rfl⟩
    have hLab_eq_ac : line a b = line a c :=
      line_eq_of_mem (refl_left a c) hbac hba.symm
    have hLab_conc_Λ' : Concurrent (line a b) Λ' :=
      Concurrent.of_inter_nonempty_ne hLab hΛ'
        (fun h => hΛ'_miss (line a b) hLab (refl_right a b) (h ▸ isParallel_refl Λ'))
        (inter_nonempty_of_not_isParallel_plane hProcl hPlane hLab hΛ'
          (hΛ'_miss (line a b) hLab (refl_right a b)))
    have hnot_ab_Λ' : a ∉ Λ' ∧ b ∉ Λ' ∧ c ∉ Λ' := by
      refine ⟨?_, ?_, ?_⟩
      · intro haΛ'
        exact hΛ'_ne_a'a (hΛ'.eq_of_mem_two ⟨a', a, fun h' =>
          not_mem_of_inter_eq_empty hLL'_empty haL (h' ▸ ha'L'), rfl⟩
          ha'Λ' haΛ' (refl_left a' a) (refl_right a' a)
          (fun h' => not_mem_of_inter_eq_empty hLL'_empty haL (h' ▸ ha'L')))
      · intro hbΛ'
        exact hΛ'_miss Λ' hΛ' hbΛ' (isParallel_refl Λ')
      · intro hcΛ'
        have h1 : line a' c = line a' x := by
          rw [line_comm a' c, line_eq_of_mem (refl_left c x) ha'cx ha'c.symm,
            ← line_eq_of_mem ha'cx (refl_right c x) ha'x]
        exact hΛ'_ne_a'x (hΛ'.eq_of_mem_two ⟨a', c, ha'c, rfl⟩ ha'Λ' hcΛ'
          (refl_left a' c) (refl_right a' c) ha'c |>.trans h1)
    have hnot_Λ'_ab : a' ∉ line a b ∧ b' ∉ line a b ∧ c' ∉ line a b := by
      refine ⟨?_, ?_, ?_⟩
      · intro ha'_in
        have h1 : line a b = L' := by
          rw [← hL'.line_eq ha'L' hbL' hba'.symm]
          exact (line_eq_of_mem ha'_in (refl_right a b) hba'.symm).symm
        exact not_mem_of_inter_eq_empty hLL'_empty haL (h1 ▸ refl_left a b)
      · intro hb'_in
        have h1 : line a b = L := by
          rw [← hL.line_eq haL hb'L ha_ne_b']
          exact (line_eq_of_mem (refl_left a b) hb'_in ha_ne_b').symm
        exact not_mem_of_inter_eq_empty hLL'_empty (h1 ▸ refl_right a b) hbL'
      · intro hc'_in
        have h1 : line a b = Λ := by
          rw [← hΛ.line_eq haΛ hc'Λ (fun h => hnot_ab_Λ'.1 (h ▸ hc'Λ'))]
          exact (line_eq_of_mem (refl_left a b) hc'_in
            (fun h => hnot_ab_Λ'.1 (h ▸ hc'Λ'))).symm
        exact hb_not_ax (hΛ_eq ▸ h1 ▸ refl_right a b)
    have hab'_L : line a b' = L := hL.line_eq haL hb'L ha_ne_b'
    have ha'b_L' : line a' b = L' := hL'.line_eq ha'L' hbL' hba'.symm
    have hac'_Λ : line a c' = Λ := hΛ.line_eq haΛ hc'Λ (fun h => hnot_ab_Λ'.1 (h ▸ hc'Λ'))
    have ha'c_cx : line a' c = line c x := by
      rw [line_comm a' c]; exact line_eq_of_mem (refl_left c x) ha'cx ha'c.symm
    have hPap1 := hPap (line a b) Λ' hLab_conc_Λ' a b c a' b' c'
      ⟨refl_left a b, hnot_ab_Λ'.1⟩ ⟨refl_right a b, hnot_ab_Λ'.2.1⟩
      ⟨hLab_eq_ac ▸ refl_right a c, hnot_ab_Λ'.2.2⟩
      hba.symm hac hbc
      ⟨ha'Λ', hnot_Λ'_ab.1⟩ ⟨hb'Λ', hnot_Λ'_ab.2.1⟩ ⟨hc'Λ', hnot_Λ'_ab.2.2⟩
      ha'b' ha'c' hb'c'
    have hx_in_ac : x ∈ line a c' ∩ line a' c := ⟨hac'_Λ ▸ hxΛ, ha'c_cx ▸ refl_right c x⟩
    have hsub_ac : (line a c' ∩ line a' c).Subsingleton := fun u hu v hv => by
      by_contra huv
      have heq : Λ = line c x := by
        rw [← hac'_Λ, ← ha'c_cx]
        exact (line_eq_of_mem hu.1 hv.1 huv).symm.trans (line_eq_of_mem hu.2 hv.2 huv)
      exact hcΛ (heq ▸ refl_left c x)
    have hac_eq_x : line a c' ∩ line a' c = {x} :=
      Set.Subsingleton.eq_singleton_of_mem hsub_ac hx_in_ac
    rw [hab'_L, ha'b_L', hLL'_empty, Set.empty_union, hac_eq_x] at hPap1
    have hrk2 : rank ({x} ∪ (line b c' ∩ line b' c)) = 2 :=
      hPap1.resolve_left (rank_ne_zero_of_nonempty ⟨x, Or.inl rfl⟩)
    have hy_exists : ∃ y ∈ line b c' ∩ line b' c, y ≠ x := by
      by_contra hno
      push Not at hno
      have hsub : {x} ∪ (line b c' ∩ line b' c) ⊆ ({x} : Set X) := by
        rintro u (rfl | hu)
        · rfl
        · exact hno u hu
      have hle : rank ({x} ∪ (line b c' ∩ line b' c)) ≤ 1 := by
        rw [← rank_singleton x]; exact rank_mono hsub
      rw [hrk2] at hle; exact absurd hle (by norm_num)
    obtain ⟨y, hy, hyx⟩ := hy_exists
    have hLxy : IsLine (line x y) := ⟨x, y, hyx.symm, rfl⟩
    obtain ⟨z, hzxy, hzL⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hLxy hL
        (hno_par_L (line x y) hLxy (refl_left x y))
    have hzb : z ≠ b := fun h => not_mem_of_inter_eq_empty hLL'_empty hzL (h ▸ hbL')
    have hLbz : IsLine (line b z) := ⟨b, z, hzb.symm, rfl⟩
    obtain ⟨α', hα'bz, hα'Λ'⟩ :=
      inter_nonempty_of_not_isParallel_plane hProcl hPlane hLbz hΛ'
        (hΛ'_miss (line b z) hLbz (refl_left b z))
    have hyb' : y ≠ b' := fun h => by
      have hb'_bc' : b' ∈ line b c' := h ▸ hy.1
      have h1 : line b c' = Λ' :=
        (line_eq_of_mem hb'_bc' (refl_right b c') hb'c').symm.trans (hΛ'.line_eq hb'Λ' hc'Λ' hb'c')
      exact hnot_ab_Λ'.2.1 (h1 ▸ refl_left b c')
    have hyc' : y ≠ c' := fun h => by
      have hc'_b'c : c' ∈ line b' c := h ▸ hy.2
      have h1 : line b' c = Λ' :=
        (line_eq_of_mem (refl_left b' c) hc'_b'c hb'c').symm.trans (hΛ'.line_eq hb'Λ' hc'Λ' hb'c')
      exact hnot_ab_Λ'.2.2 (h1 ▸ refl_right b' c)
    have hα'b' : α' ≠ b' := by
      intro h; subst h
      have hzb' : z = α' := by
        by_contra hne
        have h1 : line b z = L := by
          rw [← hL.line_eq hzL hb'L hne]
          exact (line_eq_of_mem (refl_right b z) hα'bz hne).symm
        exact not_mem_of_inter_eq_empty hLL'_empty (h1 ▸ refl_left b z) hbL'
      have hxy_b'c : line x y = line α' c := by
        rw [← line_eq_of_mem (refl_right x y) (hzb' ▸ hzxy) hyb']
        exact line_eq_of_mem hy.2 (refl_left α' c) hyb'
      have hx_b'c : x ∈ line α' c := hxy_b'c ▸ refl_left x y
      have h1 : line α' c = line a' c := by
        rw [← line_eq_of_mem hx_b'c (refl_right α' c) hcx.symm]
        exact line_eq_of_mem (ha'c_cx ▸ refl_right c x) (refl_right a' c) hcx.symm
      have h2 : line α' c = Λ' := by
        rw [← hΛ'.line_eq hb'Λ' ha'Λ' ha'b'.symm]
        exact (line_eq_of_mem (refl_left α' c) (h1.symm ▸ refl_left a' c) ha'b'.symm).symm
      exact hnot_ab_Λ'.2.2 (h2 ▸ refl_right α' c)
    have hα'c' : α' ≠ c' := by
      intro h; subst h
      have hbz_bc' : line b z = line b α' :=
        (line_eq_of_mem (refl_left b z) hα'bz (fun h => hnot_ab_Λ'.2.1 (h ▸ hc'Λ'))).symm
      have hz_bc' : z ∈ line b α' := hbz_bc' ▸ refl_right b z
      have hyz : y ≠ z := fun h => by
        have hzb' : z = b' := by
          by_contra hne
          have h1 : line b' c = L := by
            rw [← hL.line_eq hb'L hzL (Ne.symm hne)]
            exact (line_eq_of_mem (refl_left b' c) (h ▸ hy.2) (Ne.symm hne)).symm
          exact hcL (h1 ▸ refl_right b' c)
        exact hyb' (h.trans hzb')
      have hxy_bc' : line x y = line b α' := by
        rw [← line_eq_of_mem (refl_right x y) hzxy hyz]
        exact line_eq_of_mem hy.1 hz_bc' hyz
      have hx_bc' : x ∈ line b α' := hxy_bc' ▸ refl_left x y
      have hxc' : x = α' := by
        by_contra hne
        have h1 : line a α' = line b α' := by
          rw [← line_eq_of_mem (hac'_Λ ▸ hxΛ) (refl_right a α') hne]
          exact line_eq_of_mem hx_bc' (refl_right b α') hne
        have ha_bc' : a ∈ line b α' := by rw [← h1]; exact refl_left a α'
        have h2 : line a b = line b α' := by
          rw [line_comm a b]
          exact line_eq_of_mem (refl_left b α') ha_bc' hba
        exact hnot_Λ'_ab.2.2 (by rw [h2]; exact refl_right b α')
      exact hΛ'_ne_a'x (hΛ'.eq_of_mem_two ⟨a', x, ha'x, rfl⟩ ha'Λ' (hxc' ▸ hc'Λ')
        (refl_left a' x) (refl_right a' x) ha'x)
    have hα'_not_ab : α' ∉ line a b := by
      intro hα'_in
      have hne_bα' : b ≠ α' := fun h => hnot_ab_Λ'.2.1 (h ▸ hα'Λ')
      have hbz_ab : line b z = line a b := by
        exact (line_eq_of_mem (refl_left b z) hα'bz hne_bα').symm.trans
          (line_eq_of_mem (refl_right a b) hα'_in hne_bα')
      have hza : z = a := by
        by_contra hne
        have h1 : line a b = L := by
          rw [← hL.line_eq haL hzL (Ne.symm hne)]
          exact (line_eq_of_mem (refl_left a b) (hbz_ab ▸ refl_right b z) (Ne.symm hne)).symm
        exact not_mem_of_inter_eq_empty hLL'_empty (h1 ▸ refl_right a b) hbL'
      have hxy_ac' : line x y = line a c' := by
        rw [← line_eq_of_mem (refl_left x y) (hza ▸ hzxy) hax.symm, hac'_Λ, hΛ_eq, line_comm a x]
      have hy_ac' : y ∈ line a c' := hxy_ac' ▸ refl_right x y
      exact hyc' (by
        by_contra hne
        have h1 : line a c' = line b c' := by
          rw [← line_eq_of_mem hy_ac' (refl_right a c') hne]
          exact line_eq_of_mem hy.1 (refl_right b c') hne
        have hb_ac' : b ∈ line a c' := h1 ▸ refl_left b c'
        exact hb_not_ax (hΛ_eq ▸ hac'_Λ ▸ hb_ac'))
    have hα'a' : α' ≠ a' := by
      intro h; subst h
      have hbz_L' : line b z = L' :=
        (line_eq_of_mem (refl_left b z) hα'bz hba').symm.trans (hL'.line_eq hbL' ha'L' hba')
      exact not_mem_of_inter_eq_empty hLL'_empty hzL (hbz_L' ▸ refl_right b z)
    have hPap2 := hPap (line a b) Λ' hLab_conc_Λ' a b c α' b' c'
      ⟨refl_left a b, hnot_ab_Λ'.1⟩ ⟨refl_right a b, hnot_ab_Λ'.2.1⟩
      ⟨hLab_eq_ac ▸ refl_right a c, hnot_ab_Λ'.2.2⟩
      hba.symm hac hbc
      ⟨hα'Λ', hα'_not_ab⟩ ⟨hb'Λ', hnot_Λ'_ab.2.1⟩ ⟨hc'Λ', hnot_Λ'_ab.2.2⟩
      hα'b' hα'c' hb'c'
    have hα'b_bz : line α' b = line b z := by
      rw [line_comm α' b]
      exact line_eq_of_mem (refl_left b z) hα'bz (fun h => hnot_ab_Λ'.2.1 (h ▸ hα'Λ'))
    have hz_in_T' : z ∈ line a b' ∩ line α' b := ⟨hab'_L ▸ hzL, hα'b_bz ▸ refl_right b z⟩
    have hdisj_α'c : line a c' ∩ line α' c = ∅ := by
      ext p; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp1, hp2⟩
      have hrk2' : rank ((line a b' ∩ line α' b) ∪ (line a c' ∩ line α' c) ∪
          (line b c' ∩ line b' c)) = 2 :=
        hPap2.resolve_left (rank_ne_zero_of_nonempty ⟨z, Or.inl (Or.inl hz_in_T')⟩)
      have hyz : y ≠ z := fun h => by
        have hzb' : z = b' := by
          by_contra hne
          have h1 : line b' c = L := by
            rw [← hL.line_eq hb'L hzL (Ne.symm hne)]
            exact (line_eq_of_mem (refl_left b' c) (h ▸ hy.2) (Ne.symm hne)).symm
          exact hcL (h1 ▸ refl_right b' c)
        exact hyb' (h.trans hzb')
      have hp_xy : p ∈ line x y := by
        obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank
          ((line a b' ∩ line α' b) ∪ (line a c' ∩ line α' c) ∪ (line b c' ∩ line b' c))
        rw [hrk2'] at hBmk
        obtain ⟨u, v, huv, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
          (le_of_eq hBmk.symm) (by rw [hBmk]; norm_num)
        rw [flatHull_pair] at hBsub
        have h1 : line u v = line x y := by
          rw [← line_eq_of_mem (hBsub (Or.inr hy)) (hBsub (Or.inl (Or.inl hz_in_T'))) hyz]
          exact line_eq_of_mem (refl_right x y) hzxy hyz
        exact h1 ▸ hBsub (Or.inl (Or.inr ⟨hp1, hp2⟩))
      have hpx : p ≠ x := by
        intro h; subst h
        have h1 : line α' c = line a' c := by
          rw [← line_eq_of_mem hp2 (refl_right α' c) hcx.symm]
          exact line_eq_of_mem (ha'c_cx ▸ refl_right c p) (refl_right a' c) hcx.symm
        have h2 : line α' c = Λ' := by
          rw [← hΛ'.line_eq hα'Λ' ha'Λ' hα'a']
          exact (line_eq_of_mem (refl_left α' c) (h1.symm ▸ refl_left a' c) hα'a').symm
        exact hnot_ab_Λ'.2.2 (h2 ▸ refl_right α' c)
      have hy_ac' : y ∈ line a c' := by
        have h1 : line x y = line a c' := by
          rw [← line_eq_of_mem (refl_left x y) hp_xy hpx.symm]
          exact line_eq_of_mem (hac'_Λ ▸ hxΛ) hp1 hpx.symm
        exact h1 ▸ refl_right x y
      exact hyc' (by
        by_contra hne
        have h1 : line a c' = line b c' := by
          rw [← line_eq_of_mem hy_ac' (refl_right a c') hne]
          exact line_eq_of_mem hy.1 (refl_right b c') hne
        exact hb_not_ax (hΛ_eq ▸ hac'_Λ ▸ h1 ▸ refl_left b c'))
    have hα'c : α' ≠ c := fun h => hnot_ab_Λ'.2.2 (h ▸ hα'Λ')
    have hLα'c : IsLine (line α' c) := ⟨α', c, hα'c, rfl⟩
    exact hΛ_miss (line α' c) hLα'c (refl_right α' c)
      ((isParallel_lines_iff_plane hProcl hPlane hLα'c hΛ).mpr
        (Or.inr (by rw [Set.inter_comm, ← hac'_Λ]; exact hdisj_α'c)))
  exact hnotPlay (isPlayfair_of_finite_missingParallels hInf hPap hProcl hPlane hcx.symm
    (hFx_empty ▸ Set.finite_empty))

end Section21_4_Lemmas

end Liner
