import LeanGeom.Liner.ParallelProjections.LineProj
import LeanGeom.Liner.Thales

/-!
# Line Translations in Thalesian Affine Spaces (Chapter 13, §13.4)

This file formalizes Section 13.4 of the textbook:
- Characterization of Thalesian affine spaces via composition of line shifts
  (Theorem 13.4.1);
- Factorization and reduction of compositions of line shifts in Thalesian affine spaces
  (Lemma 13.4.2, Lemma 13.4.3, Corollary 13.4.4);
- Characterization of Thalesian affine spaces via unique line translations
  (Theorem 13.4.5).
-/

open Cardinal

namespace Liner

section ThalesianLineShifts

variable {X : Type u} [Liner X]

omit [Liner X] in
lemma relComp_assoc (F G H : Set (X × X)) :
    relComp (relComp F G) H = relComp F (relComp G H) := by
  ext ⟨x, y⟩
  simp only [relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hxz, w, hzw, hwy⟩; exact ⟨w, ⟨z, hxz, hzw⟩, hwy⟩
  · rintro ⟨w, ⟨z, hxz, hzw⟩, hwy⟩; exact ⟨z, hxz, w, hzw, hwy⟩

omit [Liner X] in
lemma relComp_idRel_univ_left (F : Set (X × X)) :
    relComp (idRel Set.univ) F = F := by
  ext ⟨x, y⟩
  simp only [relComp, idRel, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨z, hxz, rfl⟩; exact hxz
  · intro h; exact ⟨y, h, rfl⟩

omit [Liner X] in
lemma relComp_idRel_univ_right (F : Set (X × X)) :
    relComp F (idRel Set.univ) = F := by
  ext ⟨x, y⟩
  simp only [relComp, idRel, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨z, rfl, hzy⟩; exact hzy
  · intro h; exact ⟨x, rfl, h⟩

omit [Liner X] in
lemma relComp_idRel_left {F : Set (X × X)} {A : Set X} (hsub : Prod.snd '' F ⊆ A) :
    relComp (idRel A) F = F := by
  ext ⟨x, y⟩
  simp only [relComp, idRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hxz, _, rfl⟩; exact hxz
  · intro h; exact ⟨y, h, hsub ⟨(x, y), h, rfl⟩, rfl⟩

omit [Liner X] in
lemma relComp_idRel_right {F : Set (X × X)} {A : Set X} (hsub : Prod.fst '' F ⊆ A) :
    relComp F (idRel A) = F := by
  ext ⟨x, y⟩
  simp only [relComp, idRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨_, rfl⟩, hzy⟩; exact hzy
  · intro h; exact ⟨x, ⟨hsub ⟨(x, y), h, rfl⟩, rfl⟩, h⟩

omit [Liner X] in
lemma relComp_relInv_self {F : Set (X × X)} (hInj : IsPartialInj F) :
    relComp (relInv F) F = idRel (Prod.fst '' F) := by
  ext ⟨x, y⟩
  simp only [relComp, relInv, idRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hxz, hyz⟩
    exact ⟨⟨(x, z), hxz, rfl⟩, hInj.2 y x z hyz hxz⟩
  · rintro ⟨⟨⟨x', z⟩, hxz, rfl⟩, rfl⟩
    exact ⟨z, hxz, hxz⟩

omit [Liner X] in
lemma relComp_dom_rng_of_eq {F G : Set (X × X)} (hmid : Prod.snd '' G = Prod.fst '' F) :
    Prod.fst '' relComp F G = Prod.fst '' G ∧ Prod.snd '' relComp F G = Prod.snd '' F := by
  constructor
  · ext x
    simp only [Set.mem_image, Prod.exists, relComp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, haz, _⟩, rfl⟩; exact ⟨a, z, haz, rfl⟩
    · rintro ⟨a, z, haz, rfl⟩
      have hz : z ∈ Prod.fst '' F := hmid ▸ ⟨(a, z), haz, rfl⟩
      obtain ⟨⟨z', y⟩, hzy, rfl⟩ := hz
      exact ⟨a, y, ⟨z', haz, hzy⟩, rfl⟩
  · ext y
    simp only [Set.mem_image, Prod.exists, relComp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, _, hzb⟩, rfl⟩; exact ⟨z, b, hzb, rfl⟩
    · rintro ⟨z, b, hzb, rfl⟩
      have hz : z ∈ Prod.snd '' G := hmid.symm ▸ ⟨(z, b), hzb, rfl⟩
      obtain ⟨⟨a, z'⟩, haz, rfl⟩ := hz
      exact ⟨a, b, ⟨z', haz, hzb⟩, rfl⟩

/-- **Theorem 13.4.1.** An affine space `X` is Thalesian if and only if for any line shifts
`F : L₁ → L₂` and `G : L₂ → L₃` with `L₁ ≠ L₃`, the composition `relComp G F` is a line shift. -/
theorem isThalesian_iff_comp_lineShift (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔
      ∀ (F G : Set (X × X)), IsLineShift F → IsLineShift G →
        Prod.snd '' F = Prod.fst '' G → Prod.fst '' F ≠ Prod.snd '' G →
        IsLineShift (relComp G F) := by
  rw [isThalesian_iff_parallel_of_isProaffine_isRegular hAffSp.isProaffine hAffSp.isRegular]
  constructor
  · intro hTh F G hF hG hmid hne13
    set L₁ := Prod.fst '' F
    set L₂ := Prod.snd '' F
    set L₃ := Prod.snd '' G
    have hL₁ : IsLine L₁ := hF.1.2.1
    have hL₂ : IsLine L₂ := hF.1.2.2
    have hL₃ : IsLine L₃ := hG.1.2.2
    obtain ⟨hdomGF, hrngGF⟩ := relComp_dom_rng_of_eq hmid
    by_cases h12 : L₁ = L₂
    · obtain ⟨dF, hFd⟩ := hF.1.1
      have hFid : F = idRel L₁ := hFd.eq_idRel_of_dom_eq_rng h12
      have hGF : relComp G F = G := by
        rw [hFid]
        exact relComp_idRel_right (by rw [← hmid, h12])
      rw [hGF]; exact hG
    by_cases h23 : L₂ = L₃
    · obtain ⟨dG, hGd⟩ := hG.1.1
      have hGid : G = idRel L₂ := by
        have h := hGd.eq_idRel_of_dom_eq_rng (hmid.symm.trans h23)
        rwa [← hmid] at h
      have hGF : relComp G F = F := by
        rw [hGid]
        exact relComp_idRel_left (le_refl _)
      rw [hGF]; exact hF
    have hpar12 : IsParallel L₁ L₂ := hF.2
    have hpar23 : IsParallel L₂ L₃ := hmid ▸ hG.2
    have hpar13 : IsParallel L₁ L₃ :=
      isParallel_trans_lines_of_isProaffine_of_isRegular
        hAffSp.isProaffine hAffSp.isRegular hL₁ hL₂ hL₃ hpar12 hpar23
    have hdisj12 : L₁ ∩ L₂ = ∅ := by
      by_contra hne
      exact h12 ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL₁)
        (isFlat_of_isLine hL₂) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar12)
    have hdisj23 : L₂ ∩ L₃ = ∅ := by
      by_contra hne
      exact h23 ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL₂)
        (isFlat_of_isLine hL₃) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar23)
    have hdisj13 : L₁ ∩ L₃ = ∅ := by
      by_contra hne
      exact hne13 ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL₁)
        (isFlat_of_isLine hL₃) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar13)
    obtain ⟨a₁, ha₁, _, _, _⟩ := hL₁.exists_two_ne
    obtain ⟨⟨a₁', a₂⟩, ha₁₂, rfl⟩ := ha₁
    have ha₂ : a₂ ∈ Prod.fst '' G := hmid ▸ ⟨(a₁', a₂), ha₁₂, rfl⟩
    obtain ⟨⟨a₂', a₃⟩, ha₂₃, rfl⟩ := ha₂
    have ha₁_L₁ : a₁' ∈ L₁ := ⟨(a₁', a₂'), ha₁₂, rfl⟩
    have ha₂_L₂ : a₂' ∈ L₂ := ⟨(a₁', a₂'), ha₁₂, rfl⟩
    have ha₃_L₃ : a₃ ∈ L₃ := ⟨(a₂', a₃), ha₂₃, rfl⟩
    have ha₁_not_L₃ : a₁' ∉ L₃ := fun h => not_mem_of_inter_eq_empty hdisj13 ha₁_L₁ h
    have ha₃_not_L₁ : a₃ ∉ L₁ := fun h => not_mem_of_inter_eq_empty hdisj13 h ha₃_L₃
    obtain ⟨S, ⟨hSproj, hSdom, hSrng, hSa₁₃⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hL₁ hL₃ (Or.inr hpar13)
        ha₁_L₁ ha₁_not_L₃ ha₃_L₃ ha₃_not_L₁
    have hS : IsLineShift S := ⟨hSproj, hSdom ▸ hSrng ▸ hpar13⟩
    have hGFeqS : relComp G F = S := by
      obtain ⟨dF, hFd⟩ := hF.1.1
      obtain ⟨dG, hGd⟩ := hG.1.1
      obtain ⟨dS, hSd⟩ := hSproj.1
      have hInjF := hF.1.isPartialInj hAffSp
      have hInjG := hG.1.isPartialInj hAffSp
      have hInjS := hSproj.isPartialInj hAffSp
      have hGF_sub_S : relComp G F ⊆ S := by
        rintro ⟨x₁, x₃⟩ ⟨x₂, hx₁₂, hx₂₃⟩
        by_cases hx1a1 : x₁ = a₁'
        · subst hx1a1
          have hx2a2 : x₂ = a₂' := hInjF.1 x₁ x₂ a₂' hx₁₂ ha₁₂
          subst hx2a2
          have hx3a3 : x₃ = a₃ := hInjG.1 x₂ x₃ a₃ hx₂₃ ha₂₃
          subst hx3a3
          exact hSa₁₃
        · have hx₁_L₁ : x₁ ∈ L₁ := ⟨(x₁, x₂), hx₁₂, rfl⟩
          have hx₂_L₂ : x₂ ∈ L₂ := ⟨(x₁, x₂), hx₁₂, rfl⟩
          have hx₃_L₃ : x₃ ∈ L₃ := ⟨(x₂, x₃), hx₂₃, rfl⟩
          have hx₂a₂ : x₂ ≠ a₂' := fun h => hx1a1 (hInjF.2 x₁ a₁' a₂' (h ▸ hx₁₂) ha₁₂)
          have hx₁x₂ : x₁ ≠ x₂ := fun h => not_mem_of_inter_eq_empty hdisj12 hx₁_L₁ (h ▸ hx₂_L₂)
          have ha₁a₂ : a₁' ≠ a₂' := fun h => not_mem_of_inter_eq_empty hdisj12 ha₁_L₁ (h ▸ ha₂_L₂)
          have hx₂x₃ : x₂ ≠ x₃ := fun h => not_mem_of_inter_eq_empty hdisj23 hx₂_L₂ (h ▸ hx₃_L₃)
          have ha₂a₃ : a₂' ≠ a₃ := fun h => not_mem_of_inter_eq_empty hdisj23 ha₂_L₂ (h ▸ ha₃_L₃)
          have hx₁x₃ : x₁ ≠ x₃ := fun h => not_mem_of_inter_eq_empty hdisj13 hx₁_L₁ (h ▸ hx₃_L₃)
          have ha₁a₃ : a₁' ≠ a₃ := fun h => not_mem_of_inter_eq_empty hdisj13 ha₁_L₁ (h ▸ ha₃_L₃)
          have hdisj_12_lines : line x₁ x₂ ∩ line a₁' a₂' = ∅ := by
            have h1 : line x₁ x₂ = dirLine x₁ dF := by
              have h := hx₁₂; rw [hFd.2] at h
              exact (dirLine_isLine x₁ dF).line_eq (mem_dirLine x₁ dF)
                (h.2.2 ▸ mem_dirLine x₂ dF) hx₁x₂
            have h2 : line a₁' a₂' = dirLine a₁' dF := by
              have h := ha₁₂; rw [hFd.2] at h
              exact (dirLine_isLine a₁' dF).line_eq (mem_dirLine a₁' dF)
                (h.2.2 ▸ mem_dirLine a₂' dF) ha₁a₂
            rw [h1, h2]
            by_contra hne
            have heq := (isParallel_iff_eq_of_inter_nonempty
              (isFlat_of_isLine (dirLine_isLine x₁ dF))
              (isFlat_of_isLine (dirLine_isLine a₁' dF))
              (Set.nonempty_iff_ne_empty.mpr hne)).mp (dirLine_isParallel x₁ a₁' dF)
            have hx₁_a₂ : (x₁, a₂') ∈ F := by
              rw [hFd.2]
              exact ⟨hx₁_L₁, ha₂_L₂, heq.trans (by have h := ha₁₂; rw [hFd.2] at h; exact h.2.2)⟩
            exact hx1a1 (hInjF.2 x₁ a₁' a₂' hx₁_a₂ ha₁₂)
          have hdisj_23_lines : line x₂ x₃ ∩ line a₂' a₃ = ∅ := by
            have h1 : line x₂ x₃ = dirLine x₂ dG := by
              have h := hx₂₃; rw [hGd.2] at h
              exact (dirLine_isLine x₂ dG).line_eq (mem_dirLine x₂ dG)
                (h.2.2 ▸ mem_dirLine x₃ dG) hx₂x₃
            have h2 : line a₂' a₃ = dirLine a₂' dG := by
              have h := ha₂₃; rw [hGd.2] at h
              exact (dirLine_isLine a₂' dG).line_eq (mem_dirLine a₂' dG)
                (h.2.2 ▸ mem_dirLine a₃ dG) ha₂a₃
            rw [h1, h2]
            by_contra hne
            have heq := (isParallel_iff_eq_of_inter_nonempty
              (isFlat_of_isLine (dirLine_isLine x₂ dG))
              (isFlat_of_isLine (dirLine_isLine a₂' dG))
              (Set.nonempty_iff_ne_empty.mpr hne)).mp (dirLine_isParallel x₂ a₂' dG)
            have hx₂_a₃ : (x₂, a₃) ∈ G := by
              rw [hGd.2]
              exact ⟨hmid ▸ hx₂_L₂, ha₃_L₃,
                heq.trans (by have h := ha₂₃; rw [hGd.2] at h; exact h.2.2)⟩
            exact hx₂a₂ (hInjG.2 x₂ a₂' a₃ hx₂_a₃ ha₂₃)
          have hdisj_13_lines : line x₁ x₃ ∩ line a₁' a₃ = ∅ :=
            hTh L₁ L₂ L₃ hL₁ hL₂ hL₃ h12 hne13 h23 hpar12 hpar13 hpar23
              x₁ hx₁_L₁ a₁' ha₁_L₁ x₂ hx₂_L₂ a₂' ha₂_L₂ x₃ hx₃_L₃ a₃ ha₃_L₃
              hdisj_12_lines hdisj_23_lines
          have hrk13 : rank (line x₁ x₃ ∪ line a₁' a₃) ≤ 3 := by
            have h13 : rank (L₁ ∪ L₃) ≤ 3 :=
              ((isParallel_lines_iff hAffSp.isKRanked_three hL₁ hL₃).mp hpar13).1
            have hsub : line x₁ x₃ ∪ line a₁' a₃ ⊆ flatHull (L₁ ∪ L₃) :=
              Set.union_subset
                (isFlat_flatHull _ x₁ (subset_flatHull _ (Or.inl hx₁_L₁))
                  x₃ (subset_flatHull _ (Or.inr hx₃_L₃)))
                (isFlat_flatHull _ a₁' (subset_flatHull _ (Or.inl ha₁_L₁))
                  a₃ (subset_flatHull _ (Or.inr ha₃_L₃)))
            exact (rank_mono hsub).trans ((rank_flatHull _).le.trans h13)
          have hpar_13_lines : IsParallel (line x₁ x₃) (line a₁' a₃) :=
            (isParallel_lines_iff hAffSp.isKRanked_three ⟨x₁, x₃, hx₁x₃, rfl⟩
              ⟨a₁', a₃, ha₁a₃, rfl⟩).mpr ⟨hrk13, Or.inr hdisj_13_lines⟩
          have ha₁a₃_dS : line a₁' a₃ ∈ dS.1 := by
            have h := hSa₁₃; rw [hSd.2] at h
            exact ((dirLine_isLine a₁' dS).line_eq (mem_dirLine a₁' dS)
              (h.2.2 ▸ mem_dirLine a₃ dS) ha₁a₃) ▸ dirLine_mem a₁' dS
          have hx₁x₃_dS : line x₁ x₃ ∈ dS.1 := by
            rw [← dS.parallelClass_eq ha₁a₃_dS]
            exact ⟨⟨x₁, x₃, hx₁x₃, rfl⟩, hpar_13_lines⟩
          rw [hSd.2]
          refine ⟨hSdom ▸ hx₁_L₁, hSrng ▸ hx₃_L₃, ?_⟩
          rw [dirLine_eq_of_mem hx₁x₃_dS (refl_left x₁ x₃),
              dirLine_eq_of_mem hx₁x₃_dS (refl_right x₁ x₃)]
      ext ⟨x₁, x₃⟩
      constructor
      · exact fun h => hGF_sub_S h
      · intro hSmem
        have hx₁_dom : x₁ ∈ Prod.fst '' relComp G F := by
          rw [hdomGF]
          change x₁ ∈ L₁
          rw [← hSdom]
          exact ⟨(x₁, x₃), hSmem, rfl⟩
        obtain ⟨⟨x₁', x₃'⟩, hGFmem, rfl⟩ := hx₁_dom
        have hSmem' : (x₁', x₃') ∈ S := hGF_sub_S hGFmem
        have heq : x₃ = x₃' := hInjS.1 x₁' x₃ x₃' hSmem hSmem'
        exact heq ▸ hGFmem
    rw [hGFeqS]
    exact hS
  · intro hcomp A B C hA hB hC hAB hAC hBC hparAB hparAC hparBC
      a haA a' ha'A b hbB b' hb'B c hcC c' hc'C hdisj_ab hdisj_bc
    have hdisjAB : A ∩ B = ∅ := by
      by_contra hne
      exact hAB ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA) (isFlat_of_isLine hB)
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hparAB)
    have hdisjBC : B ∩ C = ∅ := by
      by_contra hne
      exact hBC ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hB) (isFlat_of_isLine hC)
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hparBC)
    have hdisjAC : A ∩ C = ∅ := by
      by_contra hne
      exact hAC ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA) (isFlat_of_isLine hC)
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hparAC)
    obtain ⟨F, ⟨hFproj, hFdom, hFrng, hFab⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hA hB (Or.inr hparAB)
        haA (fun h => not_mem_of_inter_eq_empty hdisjAB haA h)
        hbB (fun h => not_mem_of_inter_eq_empty hdisjAB h hbB)
    obtain ⟨G, ⟨hGproj, hGdom, hGrng, hGbc⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hB hC (Or.inr hparBC)
        hbB (fun h => not_mem_of_inter_eq_empty hdisjBC hbB h)
        hcC (fun h => not_mem_of_inter_eq_empty hdisjBC h hcC)
    have hF : IsLineShift F := ⟨hFproj, hFdom ▸ hFrng ▸ hparAB⟩
    have hG : IsLineShift G := ⟨hGproj, hGdom ▸ hGrng ▸ hparBC⟩
    have hGF : IsLineShift (relComp G F) :=
      hcomp F G hF hG (hFrng.trans hGdom.symm) (by rw [hFdom, hGrng]; exact hAC)
    have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisjAB haA (h ▸ hbB)
    have ha'b' : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hdisjAB ha'A (h ▸ hb'B)
    have hbc : b ≠ c := fun h => not_mem_of_inter_eq_empty hdisjBC hbB (h ▸ hcC)
    have hb'c' : b' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjBC hb'B (h ▸ hc'C)
    have hac : a ≠ c := fun h => not_mem_of_inter_eq_empty hdisjAC haA (h ▸ hcC)
    have ha'c' : a' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjAC ha'A (h ▸ hc'C)
    have hpar_ab : IsParallel (line a b) (line a' b') := by
      have hrkAB : rank (A ∪ B) ≤ 3 :=
        ((isParallel_lines_iff hAffSp.isKRanked_three hA hB).mp hparAB).1
      have hsub : line a b ∪ line a' b' ⊆ flatHull (A ∪ B) :=
        Set.union_subset
          (isFlat_flatHull _ a (subset_flatHull _ (Or.inl haA)) b (subset_flatHull _ (Or.inr hbB)))
          (isFlat_flatHull _ a' (subset_flatHull _ (Or.inl ha'A)) b'
          (subset_flatHull _ (Or.inr hb'B)))
      have hrk : rank (line a b ∪ line a' b') ≤ 3 :=
        (rank_mono hsub).trans ((rank_flatHull _).le.trans hrkAB)
      exact (isParallel_lines_iff hAffSp.isKRanked_three ⟨a, b, hab, rfl⟩
        ⟨a', b', ha'b', rfl⟩).mpr ⟨hrk, Or.inr hdisj_ab⟩
    have hpar_bc : IsParallel (line b c) (line b' c') := by
      have hrkBC : rank (B ∪ C) ≤ 3 :=
        ((isParallel_lines_iff hAffSp.isKRanked_three hB hC).mp hparBC).1
      have hsub : line b c ∪ line b' c' ⊆ flatHull (B ∪ C) :=
        Set.union_subset
          (isFlat_flatHull _ b (subset_flatHull _ (Or.inl hbB)) c (subset_flatHull _ (Or.inr hcC)))
          (isFlat_flatHull _ b' (subset_flatHull _ (Or.inl hb'B)) c'
          (subset_flatHull _ (Or.inr hc'C)))
      have hrk : rank (line b c ∪ line b' c') ≤ 3 :=
        (rank_mono hsub).trans ((rank_flatHull _).le.trans hrkBC)
      exact (isParallel_lines_iff hAffSp.isKRanked_three ⟨b, c, hbc, rfl⟩
        ⟨b', c', hb'c', rfl⟩).mpr ⟨hrk, Or.inr hdisj_bc⟩
    have hFa'b' : (a', b') ∈ F := by
      obtain ⟨dF, hFd⟩ := hFproj.1
      have hab_dF : line a b ∈ dF.1 := by
        have h := hFab; rw [hFd.2] at h
        exact ((dirLine_isLine a dF).line_eq (mem_dirLine a dF) (h.2.2 ▸ mem_dirLine b dF) hab) ▸
          dirLine_mem a dF
      have ha'b'_dF : line a' b' ∈ dF.1 := by
        rw [← dF.parallelClass_eq hab_dF]
        exact ⟨⟨a', b', ha'b', rfl⟩, isParallel_symm hpar_ab⟩
      rw [hFd.2]
      refine ⟨hFdom ▸ ha'A, hFrng ▸ hb'B, ?_⟩
      rw [dirLine_eq_of_mem ha'b'_dF (refl_left a' b'),
          dirLine_eq_of_mem ha'b'_dF (refl_right a' b')]
    have hGb'c' : (b', c') ∈ G := by
      obtain ⟨dG, hGd⟩ := hGproj.1
      have hbc_dG : line b c ∈ dG.1 := by
        have h := hGbc; rw [hGd.2] at h
        exact ((dirLine_isLine b dG).line_eq (mem_dirLine b dG) (h.2.2 ▸ mem_dirLine c dG) hbc) ▸
          dirLine_mem b dG
      have hb'c'_dG : line b' c' ∈ dG.1 := by
        rw [← dG.parallelClass_eq hbc_dG]
        exact ⟨⟨b', c', hb'c', rfl⟩, isParallel_symm hpar_bc⟩
      rw [hGd.2]
      refine ⟨hGdom ▸ hb'B, hGrng ▸ hc'C, ?_⟩
      rw [dirLine_eq_of_mem hb'c'_dG (refl_left b' c'),
          dirLine_eq_of_mem hb'c'_dG (refl_right b' c')]
    have hGFac : (a, c) ∈ relComp G F := ⟨b, hFab, hGbc⟩
    have hGFa'c' : (a', c') ∈ relComp G F := ⟨b', hFa'b', hGb'c'⟩
    have haa' : a ≠ a' := fun h => not_mem_of_inter_eq_empty hdisj_ab (refl_left a b)
      (h ▸ refl_left a' b')
    obtain ⟨dGF, hGFd⟩ := hGF.1.1
    have h1 : line a c = dirLine a dGF := by
      have h := hGFac; rw [hGFd.2] at h
      exact (dirLine_isLine a dGF).line_eq (mem_dirLine a dGF) (h.2.2 ▸ mem_dirLine c dGF) hac
    have h2 : line a' c' = dirLine a' dGF := by
      have h := hGFa'c'; rw [hGFd.2] at h
      exact (dirLine_isLine a' dGF).line_eq (mem_dirLine a' dGF) (h.2.2 ▸ mem_dirLine c' dGF) ha'c'
    rw [h1, h2]
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine (dirLine_isLine a dGF))
      (isFlat_of_isLine (dirLine_isLine a' dGF))
      (Set.nonempty_iff_ne_empty.mpr hne)).mp (dirLine_isParallel a a' dGF)
    have hGFa'c : (a', c) ∈ relComp G F := by
      rw [hGFd.2]
      exact ⟨⟨(a', c'), hGFa'c', rfl⟩, ⟨(a, c), hGFac, rfl⟩,
        heq.symm.trans (by have h := hGFac; rw [hGFd.2] at h; exact h.2.2)⟩
    exact haa' ((hGF.1.isPartialInj hAffSp).2 a a' c hGFac hGFa'c)

/-- **Lemma 13.4.2.** Let `S` be a line shift in a Thalesian affine space `X`. For every
line shift `S₁` with `dom[S₁] = dom[S]` and `rng[S₁] ≠ rng[S]`, there exists a line shift
`S₂` such that `S = relComp S₂ S₁`. -/
lemma exists_lineShift_comp_eq (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {S S₁ : Set (X × X)} (hS : IsLineShift S) (hS₁ : IsLineShift S₁)
    (hdom : Prod.fst '' S₁ = Prod.fst '' S) (hrng_ne : Prod.snd '' S₁ ≠ Prod.snd '' S) :
    ∃ S₂ : Set (X × X), IsLineShift S₂ ∧ Prod.fst '' S₂ = Prod.snd '' S₁ ∧
      Prod.snd '' S₂ = Prod.snd '' S ∧ S = relComp S₂ S₁ := by
  by_cases hS_id : Prod.fst '' S = Prod.snd '' S
  · obtain ⟨dS, hSd⟩ := hS.1.1
    have hSeq : S = idRel (Prod.fst '' S) := hSd.eq_idRel_of_dom_eq_rng hS_id
    refine ⟨relInv S₁, hS₁.relInv hAffSp, relInv_fst_image S₁, ?_, ?_⟩
    · rw [relInv_snd_image, hdom, hS_id]
    · rw [relComp_relInv_self (hS₁.1.isPartialInj hAffSp), hdom]
      exact hSeq
  · have hpar_rng : IsParallel (Prod.snd '' S₁) (Prod.snd '' S) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hS₁.1.2.2 hS.1.2.1 hS.1.2.2 (hdom ▸ isParallel_symm hS₁.2) hS.2
    have hdisj_rng : (Prod.snd '' S₁) ∩ (Prod.snd '' S) = ∅ := by
      by_contra hne
      exact hrng_ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS₁.1.2.2)
        (isFlat_of_isLine hS.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar_rng)
    have hdisj_S : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
      by_contra hne
      exact hS_id ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS.1.2.1)
        (isFlat_of_isLine hS.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2)
    obtain ⟨x, hx_dom, _, _, _⟩ := hS.1.2.1.exists_two_ne
    obtain ⟨⟨x', y⟩, hSxy, rfl⟩ := hx_dom
    have hx_dom1 : x' ∈ Prod.fst '' S₁ := hdom ▸ ⟨(x', y), hSxy, rfl⟩
    obtain ⟨⟨x'', y₁⟩, hS₁xy₁, rfl⟩ := hx_dom1
    have hy_rng : y ∈ Prod.snd '' S := ⟨(x'', y), hSxy, rfl⟩
    have hy₁_rng : y₁ ∈ Prod.snd '' S₁ := ⟨(x'', y₁), hS₁xy₁, rfl⟩
    obtain ⟨S₂, ⟨hS₂proj, hS₂dom, hS₂rng, hS₂y₁y⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hS₁.1.2.2 hS.1.2.2 (Or.inr hpar_rng)
        hy₁_rng (fun h => not_mem_of_inter_eq_empty hdisj_rng hy₁_rng h)
        hy_rng (fun h => not_mem_of_inter_eq_empty hdisj_rng h hy_rng)
    have hS₂ : IsLineShift S₂ := ⟨hS₂proj, hS₂dom ▸ hS₂rng ▸ hpar_rng⟩
    have hcomp_shift : IsLineShift (relComp S₂ S₁) :=
      (isThalesian_iff_comp_lineShift hAffSp).mp hTh S₁ S₂ hS₁ hS₂ hS₂dom.symm
        (by rw [hdom, hS₂rng]; exact hS_id)
    obtain ⟨hdom_c, _⟩ := relComp_dom_rng_of_eq hS₂dom.symm
    have hx''_dom : x'' ∈ Prod.fst '' S := ⟨(x'', y), hSxy, rfl⟩
    have hy_not_dom : y ∉ Prod.fst '' S := fun h => not_mem_of_inter_eq_empty hdisj_S h hy_rng
    have heq : S = relComp S₂ S₁ :=
      (existsUnique_lineShift_of_not_mem hAffSp hS.1.2.1 hx''_dom hy_not_dom).unique
        ⟨hS, rfl, hSxy⟩ ⟨hcomp_shift, hdom_c.trans hdom, ⟨y₁, hS₁xy₁, hS₂y₁y⟩⟩
    exact ⟨S₂, hS₂, hS₂dom, hS₂rng, heq⟩

/-- **Lemma 13.4.3.** The composition of three line shifts in a Thalesian affine space `X`
is equal to the composition of two line shifts in `X`. -/
lemma comp_three_lineShifts_eq_comp_two (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {P₁ P₂ P₃ : Set (X × X)} (hP₁ : IsLineShift P₁) (hP₂ : IsLineShift P₂) (hP₃ : IsLineShift P₃) :
    ∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧
      relComp P₃ (relComp P₂ P₁) = relComp S₂ S₁ := by
  set P := relComp P₃ (relComp P₂ P₁)
  by_cases hsub : P.Subsingleton
  · obtain ⟨S₁, S₂, hS₁, hS₂, hEq⟩ := (subsingleton_eq_comp_lineProj hAffSp hsub).1
    exact ⟨S₁, S₂, hS₁, hS₂, hEq.symm⟩
  · -- P has at least 2 elements, so its domain and all intermediate lines must match.
    have hInj1 := hP₁.1.isPartialInj hAffSp
    have hInj2 := hP₂.1.isPartialInj hAffSp
    have hInj3 := hP₃.1.isPartialInj hAffSp
    have hdom_notsub : ¬ (Prod.fst '' P).Subsingleton := by
      intro hds
      apply hsub
      intro p hp q hq
      have h1 : p.1 = q.1 := hds ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      have hInjP : IsPartialInj P := isPartialInj_relComp hInj3 (isPartialInj_relComp hInj2 hInj1)
      exact Prod.ext h1 (hInjP.1 p.1 p.2 q.2 hp (h1 ▸ hq))
    have hflat_dom : IsFlat (Prod.fst '' P) := by
      have hflatP : IsFlatRel P :=
        isFlatRel_relComp (hP₃.isParallelShift.isFlatRel hAffSp)
          (isFlatRel_relComp (hP₂.isParallelShift.isFlatRel hAffSp)
            (hP₁.isParallelShift.isFlatRel hAffSp))
      have heq : Prod.fst '' P = relPreimage P Set.univ := by ext x; simp [relPreimage]
      exact heq ▸ hflatP.2 Set.univ isFlat_univ
    have hmid12 : Prod.snd '' P₁ = Prod.fst '' P₂ := by
      have hsub_inter : relImage P₁ (Prod.fst '' P) ⊆ Prod.snd '' P₁ ∩ Prod.fst '' P₂ := by
        rintro z ⟨x, ⟨⟨x', y'⟩, ⟨w, ⟨z', hx'z', hz'w⟩, hwy'⟩, rfl⟩, hxz⟩
        have hzz' : z = z' := hInj1.1 x' z z' hxz hx'z'
        exact ⟨⟨(x', z), hxz, rfl⟩, hzz' ▸ ⟨(z', w), hz'w, rfl⟩⟩
      have hnot_sub_img : ¬ (Prod.snd '' P₁ ∩ Prod.fst '' P₂).Subsingleton := by
        intro hs
        apply hdom_notsub
        intro x₁ hx₁ x₂ hx₂
        obtain ⟨⟨x₁', y₁⟩, ⟨w₁, ⟨z₁, hx₁z₁, hz₁w₁⟩, hw₁y₁⟩, rfl⟩ := hx₁
        obtain ⟨⟨x₂', y₂⟩, ⟨w₂, ⟨z₂, hx₂z₂, hz₂w₂⟩, hw₂y₂⟩, rfl⟩ := hx₂
        have hz : z₁ = z₂ := hs ⟨⟨(x₁', z₁), hx₁z₁, rfl⟩, ⟨(z₁, w₁), hz₁w₁, rfl⟩⟩
          ⟨⟨(x₂', z₂), hx₂z₂, rfl⟩, ⟨(z₂, w₂), hz₂w₂, rfl⟩⟩
        exact hInj1.2 x₁' x₂' z₁ hx₁z₁ (hz ▸ hx₂z₂)
      obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Set.not_subsingleton_iff.mp hnot_sub_img
      exact hP₁.1.2.2.eq_of_mem_two hP₂.1.2.1 hz₁.1 hz₂.1 hz₁.2 hz₂.2 hz12
    have hmid23 : Prod.snd '' P₂ = Prod.fst '' P₃ := by
      have hnot_sub_img : ¬ (Prod.snd '' P₂ ∩ Prod.fst '' P₃).Subsingleton := by
        intro hs
        apply hdom_notsub
        intro x₁ hx₁ x₂ hx₂
        obtain ⟨⟨x₁', y₁⟩, ⟨w₁, ⟨z₁, hx₁z₁, hz₁w₁⟩, hw₁y₁⟩, rfl⟩ := hx₁
        obtain ⟨⟨x₂', y₂⟩, ⟨w₂, ⟨z₂, hx₂z₂, hz₂w₂⟩, hw₂y₂⟩, rfl⟩ := hx₂
        have hw : w₁ = w₂ := hs ⟨⟨(z₁, w₁), hz₁w₁, rfl⟩, ⟨(w₁, y₁), hw₁y₁, rfl⟩⟩
          ⟨⟨(z₂, w₂), hz₂w₂, rfl⟩, ⟨(w₂, y₂), hw₂y₂, rfl⟩⟩
        have hz : z₁ = z₂ := hInj2.2 z₁ z₂ w₁ hz₁w₁ (hw ▸ hz₂w₂)
        exact hInj1.2 x₁' x₂' z₁ hx₁z₁ (hz ▸ hx₂z₂)
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Set.not_subsingleton_iff.mp hnot_sub_img
      exact hP₂.1.2.2.eq_of_mem_two hP₃.1.2.1 hw₁.1 hw₂.1 hw₁.2 hw₂.2 hw12
    by_cases h12 : Prod.fst '' P₁ ≠ Prod.snd '' P₂
    · exact ⟨relComp P₂ P₁, P₃,
        (isThalesian_iff_comp_lineShift hAffSp).mp hTh P₁ P₂ hP₁ hP₂ hmid12 h12, hP₃, rfl⟩
    by_cases h23 : Prod.fst '' P₂ ≠ Prod.snd '' P₃
    · refine ⟨P₁, relComp P₃ P₂, hP₁,
        (isThalesian_iff_comp_lineShift hAffSp).mp hTh P₂ P₃ hP₂ hP₃ hmid23 h23, ?_⟩
      exact (relComp_assoc P₃ P₂ P₁).symm
    push Not at h12 h23
    set L := Prod.fst '' P₁
    set Λ := Prod.snd '' P₁
    have hL : IsLine L := hP₁.1.2.1
    have hΛ : IsLine Λ := hP₁.1.2.2
    obtain ⟨L', hL', hparL'L, hdisj⟩ := exists_parallel_line_disjoint_union hAffSp hL hΛ hP₁.2
    obtain ⟨x, hxL, _, _, _⟩ := hL.exists_two_ne
    obtain ⟨x', hx'L', _, _, _⟩ := hL'.exists_two_ne
    have hxL' : x ∉ L' := fun h => not_mem_of_inter_eq_empty hdisj h (Or.inl hxL)
    have hx'L : x' ∉ L := fun h => not_mem_of_inter_eq_empty hdisj hx'L' (Or.inl h)
    obtain ⟨S, ⟨hSproj, hSdom, hSrng, _⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hL hL' (Or.inr (isParallel_symm hparL'L))
        hxL hxL' hx'L' hx'L
    have hS : IsLineShift S := ⟨hSproj, hSdom ▸ hSrng ▸ isParallel_symm hparL'L⟩
    have hL'_ne_Λ : L' ≠ Λ := fun h =>
      not_mem_of_inter_eq_empty hdisj hx'L' (Or.inr (h ▸ hx'L'))
    obtain ⟨S', hS', hS'dom, hS'rng, hP₁eq⟩ :=
      exists_lineShift_comp_eq hAffSp hTh hP₁ hS hSdom (hSrng.trans_ne hL'_ne_Λ)
    have hL'_ne_L : L' ≠ L := fun h =>
      not_mem_of_inter_eq_empty hdisj hx'L' (Or.inl (h ▸ hx'L'))
    have hP₂S' : IsLineShift (relComp P₂ S') :=
      (isThalesian_iff_comp_lineShift hAffSp).mp hTh S' P₂ hS' hP₂ (hS'rng.trans hmid12)
        (by rw [hS'dom, hSrng, ← h12]; exact hL'_ne_L)
    obtain ⟨hdom2', hrng2'⟩ := relComp_dom_rng_of_eq (hS'rng.trans hmid12)
    have hP₃2S' : IsLineShift (relComp P₃ (relComp P₂ S')) :=
      (isThalesian_iff_comp_lineShift hAffSp).mp hTh (relComp P₂ S') P₃ hP₂S' hP₃
        (hrng2'.trans hmid23)
        (by rw [hdom2', hS'dom, hSrng, ← h23, ← hmid12]; exact hL'_ne_Λ)
    refine ⟨S, relComp P₃ (relComp P₂ S'), hS, hP₃2S', ?_⟩
    change relComp P₃ (relComp P₂ P₁) = relComp (relComp P₃ (relComp P₂ S')) S
    rw [hP₁eq, relComp_assoc, relComp_assoc]

lemma inLineTraMonoid_eq_id_or_comp_two (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {F : Set (X × X)} (hF : InLineTraMonoid F) :
    F = idRel Set.univ ∨
      ∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ F = relComp S₂ S₁ := by
  induction hF with
  | id => exact Or.inl rfl
  | of_lineShift hS =>
    obtain ⟨L', hL', hparL'L, hdisj⟩ :=
      exists_parallel_line_disjoint_union hAffSp hS.1.2.1 hS.1.2.2 hS.2
    obtain ⟨x, hxL, _, _, _⟩ := hS.1.2.1.exists_two_ne
    obtain ⟨x', hx'L', _, _, _⟩ := hL'.exists_two_ne
    have hxL' : x ∉ L' := fun h => not_mem_of_inter_eq_empty hdisj h (Or.inl hxL)
    have hx'L : x' ∉ Prod.fst '' _ := fun h => not_mem_of_inter_eq_empty hdisj hx'L' (Or.inl h)
    obtain ⟨S₁, ⟨hS₁proj, hS₁dom, hS₁rng, _⟩, _⟩ :=
      existsUnique_lineProj_of_paraconcurrent hAffSp hS.1.2.1 hL' (Or.inr (isParallel_symm hparL'L))
        hxL hxL' hx'L' hx'L
    have hS₁ : IsLineShift S₁ := ⟨hS₁proj, hS₁dom ▸ hS₁rng ▸ isParallel_symm hparL'L⟩
    have hL'_ne_rng : L' ≠ Prod.snd '' _ := fun h =>
      not_mem_of_inter_eq_empty hdisj hx'L' (Or.inr (h ▸ hx'L'))
    obtain ⟨S₂, hS₂, _, _, hEq⟩ :=
      exists_lineShift_comp_eq hAffSp hTh hS hS₁ hS₁dom (hS₁rng.trans_ne hL'_ne_rng)
    exact Or.inr ⟨S₁, S₂, hS₁, hS₂, hEq⟩
  | comp _ _ ih1 ih2 =>
    rcases ih1 with rfl | ⟨A₁, A₂, hA₁, hA₂, rfl⟩
    · rw [relComp_idRel_univ_left]; exact ih2
    rcases ih2 with rfl | ⟨B₁, B₂, hB₁, hB₂, rfl⟩
    · rw [relComp_idRel_univ_right]; exact Or.inr ⟨A₁, A₂, hA₁, hA₂, rfl⟩
    obtain ⟨U₁, U₂, hU₁, hU₂, hU⟩ :=
      comp_three_lineShifts_eq_comp_two hAffSp hTh hB₁ hB₂ hA₁
    obtain ⟨V₁, V₂, hV₁, hV₂, hV⟩ :=
      comp_three_lineShifts_eq_comp_two hAffSp hTh hU₁ hU₂ hA₂
    refine Or.inr ⟨V₁, V₂, hV₁, hV₂, ?_⟩
    rw [relComp_assoc, hU, hV]

/-- **Corollary 13.4.4.** In a Thalesian affine space `X`, every line translation `T` is
the composition of two line shifts. -/
theorem IsLineTranslation.eq_comp_two_lineShifts (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {T : Set (X × X)} (hT : IsLineTranslation T) :
    ∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ T = relComp S₂ S₁ := by
  rcases inLineTraMonoid_eq_id_or_comp_two hAffSp hTh hT.2.2.2 with rfl | h
  · exfalso
    have hdom : Prod.fst '' idRel (Set.univ : Set X) = Set.univ := by
      ext x; simp [idRel]
    have hrk : rank (Set.univ : Set X) = 2 := by
      rw [← hdom]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hT.2.1).2
    have h3 := hAffSp.three_le_rank
    rw [hrk] at h3
    exact absurd h3 (by norm_num)
  · exact h

/-- **Theorem 13.4.5.** An affine space `X` is Thalesian if and only if for every line `L`
in `X` and every `x ∈ L`, `x' ∈ X`, there exists a unique line translation `T` in `X`
with `dom[T] = L` and `(x, x') ∈ T`. -/
theorem isThalesian_iff_existsUnique_lineTranslation (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔
      ∀ (L : Set X), IsLine L → ∀ x ∈ L, ∀ x' : X,
        ∃! T : Set (X × X), IsLineTranslation T ∧ Prod.fst '' T = L ∧ (x, x') ∈ T := by
  constructor
  · intro hTh L hL x hxL x'
    obtain ⟨L', ⟨hL', hx'L', hparL'L⟩, huniqL'⟩ :
        ∃! L' : Set X, IsLine L' ∧ x' ∈ L' ∧ IsParallel L' L := by
      by_cases hx'L : x' ∈ L
      · refine ⟨L, ⟨hL, hx'L, isParallel_refl L⟩, ?_⟩
        rintro M ⟨hM, hx'M, hparML⟩
        exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM) (isFlat_of_isLine hL)
          ⟨x', hx'M, hx'L⟩).mp hparML
      · exact existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hx'L
    obtain ⟨S₁, S₂, _, _, hT, hTdom, hTrng, hTxx'⟩ :=
      exists_lineTranslation_two_shifts hAffSp hL hL' (isParallel_symm hparL'L) hxL hx'L'
    set T := relComp S₂ S₁
    refine ⟨_, ⟨hT, hTdom, hTxx'⟩, ?_⟩
    rintro T' ⟨hT', hT'dom, hT'xx'⟩
    -- Helper: any line translation T' has rng[T'] = L'
    obtain ⟨T₁, T₂, hT₁, hT₂, hTeq⟩ := hT.eq_comp_two_lineShifts hAffSp hTh
    obtain ⟨T₁', T₂', hT₁', hT₂', hT'eq⟩ := hT'.eq_comp_two_lineShifts hAffSp hTh
    -- Both T and T' are parallel translations, so dom ∥ rng
    have hT'par : IsParallel L (Prod.snd '' T') := by
      have hpt : IsParallelTranslation T' := by
        rw [hT'eq]; exact .comp (.of_shift hT₂'.isParallelShift) (.of_shift hT₁'.isParallelShift)
      exact hT'dom ▸ hpt.isParallel_dom_rng hAffSp
    have hT'rng : Prod.snd '' T' = L' :=
      huniqL' (Prod.snd '' T') ⟨hT'.2.2.1, ⟨(x, x'), hT'xx', rfl⟩, isParallel_symm hT'par⟩
    -- Extract intermediate matching for T = T₂ ∘ T₁ and T' = T₂' ∘ T₁'
    have hmatch : ∀ {A B : Set (X × X)}, IsLineShift A → IsLineShift B →
        IsLine (Prod.fst '' relComp B A) →
        Prod.fst '' A = Prod.fst '' relComp B A ∧
        Prod.snd '' A = Prod.fst '' B ∧
        Prod.snd '' B = Prod.snd '' relComp B A := by
      intro A B hA hB hdomBA
      have hInjA := hA.1.isPartialInj hAffSp
      have hsub_dom : Prod.fst '' relComp B A ⊆ Prod.fst '' A := by
        rintro u ⟨⟨u', v⟩, ⟨z, huz, _⟩, rfl⟩; exact ⟨(u', z), huz, rfl⟩
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := hdomBA.exists_two_ne
      have hdom_eq : Prod.fst '' A = Prod.fst '' relComp B A :=
        hA.1.2.1.eq_of_mem_two hdomBA (hsub_dom hu₁) (hsub_dom hu₂) hu₁ hu₂ hu12
      obtain ⟨⟨u₁', v₁⟩, ⟨z₁, hu₁z₁, hz₁v₁⟩, rfl⟩ := hu₁
      obtain ⟨⟨u₂', v₂⟩, ⟨z₂, hu₂z₂, hz₂v₂⟩, rfl⟩ := hu₂
      have hz12 : z₁ ≠ z₂ := fun h => hu12 (hInjA.2 u₁' u₂' z₁ hu₁z₁ (h ▸ hu₂z₂))
      have hmid : Prod.snd '' A = Prod.fst '' B :=
        hA.1.2.2.eq_of_mem_two hB.1.2.1
          ⟨(u₁', z₁), hu₁z₁, rfl⟩ ⟨(u₂', z₂), hu₂z₂, rfl⟩
          ⟨(z₁, v₁), hz₁v₁, rfl⟩ ⟨(z₂, v₂), hz₂v₂, rfl⟩ hz12
      obtain ⟨_, hrng_eq⟩ := relComp_dom_rng_of_eq hmid
      exact ⟨hdom_eq, hmid, hrng_eq.symm⟩
    obtain ⟨hT₁dom, hTmid, hT₂rng⟩ := hmatch hT₁ hT₂ (hTeq ▸ hT.2.1)
    obtain ⟨hT₁'dom, hT'mid, hT₂'rng⟩ := hmatch hT₁' hT₂' (hT'eq ▸ hT'.2.1)
    rw [← hTeq, hTdom] at hT₁dom; rw [← hTeq, hTrng] at hT₂rng
    rw [← hT'eq, hT'dom] at hT₁'dom; rw [← hT'eq, hT'rng] at hT₂'rng
    by_cases hLL' : L ≠ L'
    · have hTshift : IsLineShift T := by
        rw [hTeq]
        exact (isThalesian_iff_comp_lineShift hAffSp).mp hTh T₁ T₂ hT₁ hT₂ hTmid
          (by rw [hT₁dom, hT₂rng]; exact hLL')
      have hT'shift : IsLineShift T' := by
        rw [hT'eq]
        exact (isThalesian_iff_comp_lineShift hAffSp).mp hTh T₁' T₂' hT₁' hT₂' hT'mid
          (by rw [hT₁'dom, hT₂'rng]; exact hLL')
      have hx'notL : x' ∉ L := by
        intro hx'in
        exact hLL' ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
          (isFlat_of_isLine hL') ⟨x', hx'in, hx'L'⟩).mp (isParallel_symm hparL'L))
      exact (existsUnique_lineShift_of_not_mem hAffSp hL hxL hx'notL).unique
        ⟨hT'shift, hT'dom, hT'xx'⟩ ⟨hTshift, hTdom, hTxx'⟩
    · push Not at hLL'
      subst hLL'
      set Λ := Prod.snd '' T₁
      set Λ' := Prod.snd '' T₁'
      have hΛ : IsLine Λ := hT₁.1.2.2
      have hΛ' : IsLine Λ' := hT₁'.1.2.2
      have hparΛΛ' : IsParallel Λ Λ' :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          hΛ hL hΛ' (hT₁dom ▸ isParallel_symm hT₁.2) (hT₁'dom ▸ hT₁'.2)
      -- Extract y = T₁(x) and z = T₁'(x)
      have hx_T₁ : x ∈ Prod.fst '' T₁ := hT₁dom ▸ hxL
      obtain ⟨⟨x₁, y⟩, hT₁xy, rfl⟩ := hx_T₁
      have hx_T₁' : x₁ ∈ Prod.fst '' T₁' := hT₁'dom ▸ hxL
      obtain ⟨⟨x₂, z⟩, hT₁'xz, rfl⟩ := hx_T₁'
      have hT₂yx' : (y, x') ∈ T₂ := by
        have h := hTxx'; rw [hTeq] at h
        obtain ⟨w, hxw, hwx'⟩ := h
        have hwy : w = y := hT₁.1.1.isPartialFun x₂ w y hxw hT₁xy
        exact hwy ▸ hwx'
      have hT₂'zx' : (z, x') ∈ T₂' := by
        have h := hT'xx'; rw [hT'eq] at h
        obtain ⟨w, hxw, hwx'⟩ := h
        have hwz : w = z := hT₁'.1.1.isPartialFun x₂ w z hxw hT₁'xz
        exact hwz ▸ hwx'
      by_cases hΛΛ' : Λ ≠ Λ'
      · have hdisjΛ : Λ ∩ Λ' = ∅ := by
          by_contra hne
          exact hΛΛ' ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ)
            (isFlat_of_isLine hΛ') (Set.nonempty_iff_ne_empty.mpr hne)).mp hparΛΛ')
        have hyΛ : y ∈ Λ := ⟨(x₂, y), hT₁xy, rfl⟩
        have hzΛ' : z ∈ Λ' := ⟨(x₂, z), hT₁'xz, rfl⟩
        obtain ⟨S, ⟨hSproj, hSdom, hSrng, hSyz⟩, _⟩ :=
          existsUnique_lineProj_of_paraconcurrent hAffSp hΛ hΛ' (Or.inr hparΛΛ')
            hyΛ (fun h => not_mem_of_inter_eq_empty hdisjΛ hyΛ h)
            hzΛ' (fun h => not_mem_of_inter_eq_empty hdisjΛ h hzΛ')
        have hS : IsLineShift S := ⟨hSproj, hSdom ▸ hSrng ▸ hparΛΛ'⟩
        by_cases hLΛ' : L = Λ'
        · -- Then T₁' = id_L, T₂' = id_L, and x' = x₂
          obtain ⟨d1, hd1⟩ := hT₁'.1.1
          have hT₁'id : T₁' = idRel L :=
            by rw [← hT₁'dom]; exact hd1.eq_idRel_of_dom_eq_rng (hT₁'dom.trans hLΛ')
          have hT₂'id : T₂' = idRel L := by
            obtain ⟨d2, hd2⟩ := hT₂'.1.1
            have h := hd2.eq_idRel_of_dom_eq_rng (hT'mid.symm.trans (hLΛ'.symm.trans hT₂'rng.symm))
            rwa [← hT'mid, ← hLΛ'] at h
          have hzx : z = x₂ := by rw [hT₁'id] at hT₁'xz; exact hT₁'xz.2
          have hx'x : x' = x₂ := by rw [hT₂'id] at hT₂'zx'; exact hT₂'zx'.2.trans hzx
          have hT'id : T' = idRel L := by
            rw [hT'eq, hT₁'id, hT₂'id]
            exact relComp_idRel_left (by
              rintro u ⟨⟨a, b⟩, ⟨ha, hab⟩, rfl⟩
              dsimp at ha hab
              exact hab ▸ ha)
          -- Also S ∘ T₁ = id_L? No, S : Λ → L with S(y) = x₂ = x', and T₂ : Λ → L with T₂(y) = x₂.
          have hdisjΛL : Λ ∩ L = ∅ := hLΛ' ▸ hdisjΛ
          have hx₂_not_Λ : x₂ ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisjΛL h hxL
          have hT₂eq : T₂ = relInv T₁ :=
            (existsUnique_lineShift_of_not_mem hAffSp hΛ hyΛ hx₂_not_Λ).unique
              ⟨hT₂, hTmid.symm, hx'x ▸ hT₂yx'⟩
              ⟨hT₁.relInv hAffSp, relInv_fst_image T₁, hT₁xy⟩
          rw [hT'id, hTeq, hT₂eq, relComp_relInv_self (hT₁.1.isPartialInj hAffSp), hT₁dom]
        · have hST₁ : IsLineShift (relComp S T₁) :=
            (isThalesian_iff_comp_lineShift hAffSp).mp hTh T₁ S hT₁ hS hSdom.symm
              (by rw [hT₁dom, hSrng]; exact hLΛ')
          have hdisjLΛ' : L ∩ Λ' = ∅ := by
            by_contra hne
            exact hLΛ' ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
              (isFlat_of_isLine hΛ') (Set.nonempty_iff_ne_empty.mpr hne)).mp (hT₁'dom ▸ hT₁'.2))
          have hz_not_L : z ∉ L := fun h => not_mem_of_inter_eq_empty hdisjLΛ' h hzΛ'
          obtain ⟨hdomST₁, _⟩ := relComp_dom_rng_of_eq hSdom.symm
          have hST₁_eq : relComp S T₁ = T₁' :=
            (existsUnique_lineShift_of_not_mem hAffSp hL hxL hz_not_L).unique
              ⟨hST₁, hdomST₁.trans hT₁dom, ⟨y, hT₁xy, hSyz⟩⟩ ⟨hT₁', hT₁'dom, hT₁'xz⟩
          by_cases hLΛ : L = Λ
          · obtain ⟨d1, hd1⟩ := hT₁.1.1
            have hT₁id : T₁ = idRel L :=
              by rw [← hT₁dom]; exact hd1.eq_idRel_of_dom_eq_rng (hT₁dom.trans hLΛ)
            have hT₂id : T₂ = idRel L := by
              obtain ⟨d2, hd2⟩ := hT₂.1.1
              have h := hd2.eq_idRel_of_dom_eq_rng (hTmid.symm.trans (hLΛ.symm.trans hT₂rng.symm))
              rwa [← hTmid, ← hLΛ] at h
            have hyx : y = x₂ := by rw [hT₁id] at hT₁xy; exact hT₁xy.2
            have hx'x : x' = x₂ := by rw [hT₂id] at hT₂yx'; exact hT₂yx'.2.trans hyx
            have hTid : T = idRel L := by
              rw [hTeq, hT₁id, hT₂id]
              exact relComp_idRel_left (by
                rintro u ⟨⟨a, b⟩, ⟨ha, hab⟩, rfl⟩
                dsimp at ha hab
                exact hab ▸ ha)
            have hx₂_not_Λ' : x₂ ∉ Λ' := fun h => not_mem_of_inter_eq_empty hdisjLΛ' hxL h
            have hT₂'eq : T₂' = relInv T₁' :=
              (existsUnique_lineShift_of_not_mem hAffSp hΛ' hzΛ' hx₂_not_Λ').unique
                ⟨hT₂', hT'mid.symm, hx'x ▸ hT₂'zx'⟩
                ⟨hT₁'.relInv hAffSp, relInv_fst_image T₁', hT₁'xz⟩
            rw [hT'eq, hT₂'eq, relComp_relInv_self (hT₁'.1.isPartialInj hAffSp), hT₁'dom, ← hTid]
          · have hT₂'S : IsLineShift (relComp T₂' S) :=
              (isThalesian_iff_comp_lineShift hAffSp).mp hTh S T₂' hS hT₂' (hSrng.trans hT'mid)
                (by rw [hSdom, hT₂'rng]; exact Ne.symm hLΛ)
            have hdisjΛL : Λ ∩ L = ∅ := by
              by_contra hne
              exact hLΛ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ)
                (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr hne)).mp
                (hT₁dom ▸ isParallel_symm hT₁.2)).symm
            have hx'_not_Λ : x' ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisjΛL h hx'L'
            obtain ⟨hdomT₂'S, _⟩ := relComp_dom_rng_of_eq (hSrng.trans hT'mid)
            have hT₂'S_eq : relComp T₂' S = T₂ :=
              (existsUnique_lineShift_of_not_mem hAffSp hΛ hyΛ hx'_not_Λ).unique
                ⟨hT₂'S, hdomT₂'S.trans hSdom, ⟨z, hSyz, hT₂'zx'⟩⟩ ⟨hT₂, hTmid.symm, hT₂yx'⟩
            rw [hT'eq, ← hST₁_eq, ← relComp_assoc, hT₂'S_eq, ← hTeq]
      · push Not at hΛΛ'
        -- Λ = Λ'
        obtain ⟨I, hI, hparIL, hdisjI⟩ :=
          exists_parallel_line_disjoint_union hAffSp hL hΛ (hT₁dom ▸ hT₁.2)
        obtain ⟨p, hpI, _, _, _⟩ := hI.exists_two_ne
        have hpL : p ∉ L := fun h => not_mem_of_inter_eq_empty hdisjI hpI (Or.inl h)
        have hpΛ : p ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisjI hpI (Or.inr h)
        have hxI : x₂ ∉ I := fun h => not_mem_of_inter_eq_empty hdisjI h (Or.inl hxL)
        have hyI : y ∉ I :=
          fun h => not_mem_of_inter_eq_empty hdisjI h (Or.inr ⟨(x₂, y), hT₁xy, rfl⟩)
        have hzI : z ∉ I := fun h =>
          not_mem_of_inter_eq_empty hdisjI h (Or.inr (hΛΛ' ▸ ⟨(x₂, z), hT₁'xz, rfl⟩))
        obtain ⟨P, ⟨hPproj, hPdom, hPrng, hPxp⟩, _⟩ :=
          existsUnique_lineProj_of_paraconcurrent hAffSp hL hI (Or.inr (isParallel_symm hparIL))
            hxL hxI hpI hpL
        have hP : IsLineShift P := ⟨hPproj, hPdom ▸ hPrng ▸ isParallel_symm hparIL⟩
        have hI_ne_Λ : I ≠ Λ := fun h => hpΛ (h ▸ hpI)
        have hI_ne_L : I ≠ L := fun h => hpL (h ▸ hpI)
        obtain ⟨S, hS, hSdom, hSrng, hT₁eq⟩ :=
          exists_lineShift_comp_eq hAffSp hTh hT₁ hP (hPdom.trans hT₁dom.symm)
            (hPrng.trans_ne hI_ne_Λ)
        obtain ⟨S', hS', hS'dom, hS'rng, hT₁'eq⟩ :=
          exists_lineShift_comp_eq hAffSp hTh hT₁' hP (hPdom.trans hT₁'dom.symm)
            (hPrng.trans_ne (by change I ≠ Λ'; rw [← hΛΛ']; exact hI_ne_Λ))
        have hT₂S : IsLineShift (relComp T₂ S) :=
          (isThalesian_iff_comp_lineShift hAffSp).mp hTh S T₂ hS hT₂ (hSrng.trans hTmid)
            (by rw [hSdom, hPrng, hT₂rng]; exact hI_ne_L)
        have hT₂'S' : IsLineShift (relComp T₂' S') :=
          (isThalesian_iff_comp_lineShift hAffSp).mp hTh S' T₂' hS' hT₂' (hS'rng.trans hT'mid)
            (by rw [hS'dom, hPrng, hT₂'rng]; exact hI_ne_L)
        have hSpy : (p, y) ∈ S := by
          have h := hT₁xy; rw [hT₁eq] at h
          obtain ⟨w, hxw, hwy⟩ := h
          have hwp : w = p := hP.1.1.isPartialFun x₂ w p hxw hPxp
          exact hwp ▸ hwy
        have hS'pz : (p, z) ∈ S' := by
          have h := hT₁'xz; rw [hT₁'eq] at h
          obtain ⟨w, hxw, hwz⟩ := h
          have hwp : w = p := hP.1.1.isPartialFun x₂ w p hxw hPxp
          exact hwp ▸ hwz
        have hx'_not_I : x' ∉ I := fun h => not_mem_of_inter_eq_empty hdisjI h (Or.inl hx'L')
        obtain ⟨hdom2S, _⟩ := relComp_dom_rng_of_eq (hSrng.trans hTmid)
        obtain ⟨hdom2'S', _⟩ := relComp_dom_rng_of_eq (hS'rng.trans hT'mid)
        have h2Seq : relComp T₂ S = relComp T₂' S' :=
          (existsUnique_lineShift_of_not_mem hAffSp hI hpI hx'_not_I).unique
            ⟨hT₂S, hdom2S.trans (hSdom.trans hPrng), ⟨y, hSpy, hT₂yx'⟩⟩
            ⟨hT₂'S', hdom2'S'.trans (hS'dom.trans hPrng), ⟨z, hS'pz, hT₂'zx'⟩⟩
        rw [hT'eq, hT₁'eq, ← relComp_assoc, ← h2Seq, relComp_assoc, ← hT₁eq, ← hTeq]
  · intro huniq
    rw [isThalesian_iff_comp_lineShift hAffSp]
    intro F G hF hG hmid hne13
    by_contra hnot
    set L₁ := Prod.fst '' F
    set L₃ := Prod.snd '' G
    obtain ⟨hdomGF, hrngGF⟩ := relComp_dom_rng_of_eq hmid
    have hGF_tra : IsLineTranslation (relComp G F) :=
      ⟨isPartialInj_relComp (hG.1.isPartialInj hAffSp) (hF.1.isPartialInj hAffSp),
        hdomGF ▸ hF.1.2.1, hrngGF ▸ hG.1.2.2,
        .comp (.of_lineShift hG) (.of_lineShift hF)⟩
    obtain ⟨x, hxL₁, _, _, _⟩ := hF.1.2.1.exists_two_ne
    have hx_dom : x ∈ Prod.fst '' relComp G F := hdomGF ▸ hxL₁
    obtain ⟨⟨x₁, x'⟩, hGFxx', rfl⟩ := hx_dom
    have hpar13 : IsParallel L₁ L₃ :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hF.1.2.1 hF.1.2.2 hG.1.2.2 hF.2 (hmid ▸ hG.2)
    have hdisj13 : L₁ ∩ L₃ = ∅ := by
      by_contra hne
      exact hne13 ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hF.1.2.1)
        (isFlat_of_isLine hG.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar13)
    have hx₁_L₁ : x₁ ∈ L₁ := by
      change x₁ ∈ Prod.fst '' F
      rw [← hdomGF]
      exact ⟨(x₁, x'), hGFxx', rfl⟩
    have hx'_L₃ : x' ∈ L₃ := by
      change x' ∈ Prod.snd '' G
      rw [← hrngGF]
      exact ⟨(x₁, x'), hGFxx', rfl⟩
    have hx'_not_L₁ : x' ∉ L₁ := fun h => not_mem_of_inter_eq_empty hdisj13 h hx'_L₃
    obtain ⟨S, ⟨hS, hSdom, hSxx'⟩, _⟩ :=
      existsUnique_lineShift_of_not_mem hAffSp hF.1.2.1 hx₁_L₁ hx'_not_L₁
    have hS_tra : IsLineTranslation S :=
      ⟨hS.1.isPartialInj hAffSp, hS.1.2.1, hS.1.2.2, .of_lineShift hS⟩
    have heq : relComp G F = S :=
      (huniq L₁ hF.1.2.1 x₁ hx₁_L₁ x').unique
        ⟨hGF_tra, hdomGF, hGFxx'⟩ ⟨hS_tra, hSdom, hSxx'⟩
    exact hnot (heq ▸ hS)

end ThalesianLineShifts

end Liner
