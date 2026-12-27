import LeanGeom.Liner.Pappian.CompletelyRegular

/-!
# Desarguesianity, Finite Equivalence, and Projective Completions of Pappian Liners
(Chapter 21, §21.5–§21.7)

This file formalizes Sections 21.5–21.7 of *Liner Geometry*:
* `isDesarguesian_of_isPappian_isCompletelyRegular` (Thm 21.5.1, completely regular)
* `isDesarguesian_of_isPappian_isProaffine_isRegular` (Thm 21.5.1, excluding 10-point planes)
* `isPappian_iff_spreadCompletion_of_isCompletelyRegular` (Thm 21.7.1)
* `isPappian_of_finite_isDesarguesian_isProaffine_isRegular` (Thm 21.6.1, `←`)
* `isPappian_iff_isDesarguesian_of_finite_isProaffine_isRegular` (Thm 21.6.1)
* `isPappian_of_isProjectiveCompletion` (Cor 21.7.3)
* `isCompletely_isPappian_iff` (Cor 21.7.4)
* `isCompleteProperty_isPappian` (Cor 21.7.5)
* `isPappian_projective_tfae` & `isPappian_projective_threeLong_tfae` (Thm 21.7.6)
* `isPappian_iff_isEverywhere_of_isProjective` &
  `isPappian_iff_isSomewhere_of_isProjective` (Cor 21.7.7)
-/

universe u

namespace Liner

open Cardinal

section Helpers

variable {X : Type u} [Liner X]

/-- In a projective plane, every proper flat is contained in some line (hyperplane). -/
private lemma exists_hyperplane_superset_of_isPlaneLiner
    (hProj : IsProjective X) (hPlane : IsPlaneLiner X)
    {F : Set X} (hF : IsFlat F) (hFne : F ≠ Set.univ) :
    ∃ H : Set X, IsHyperplane H Set.univ ∧ F ⊆ H := by
  have hRk := (isRanked_and_hasExchange_of_isProjective hProj).1
  have hEx := (isRanked_and_hasExchange_of_isProjective hProj).2
  have hlt3 : rank F < 3 := by
    apply lt_of_le_of_ne (hPlane ▸ rank_mono (Set.subset_univ F))
    intro heq
    exact hFne (hRk.isKRanked 3 F Set.univ hF isFlat_univ (Set.subset_univ F)
      (heq.trans hPlane.symm) (by rw [heq]; norm_num) (le_of_eq heq))
  have hline_hyp : ∀ L : Set X, IsLine L → IsHyperplane L Set.univ := by
    intro L hL
    rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_of_isLine hL) (Set.subset_univ _)
      (hRk.isKRanked _)]
    have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ L))
      (hasKExchange_of_hasExchange hEx _)
    rw [hPlane, ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2] at hadd
    have hadd' : (2 : Cardinal.{u}) + 1 = 2 + relRank L Set.univ := by rw [← hadd]; norm_num
    exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
  by_cases hsub : F.Subsingleton
  · obtain ⟨L, hL, _, _⟩ := exists_line_and_point_not_mem_of_isPlane ⟨isFlat_univ, hPlane⟩
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨L, hline_hyp L hL, Set.empty_subset L⟩
    · obtain ⟨y, _, hyx⟩ := hL.exists_ne x
      refine ⟨line x y, hline_hyp (line x y) ⟨x, y, hyx.symm, rfl⟩, ?_⟩
      intro z hz; rw [hsub hz hx]; exact refl_left x y
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨u, hu, v, hv, huv⟩ := hsub
    have hrk2 : rank F = 2 := by
      have hge2 : (2 : Cardinal.{u}) ≤ rank F := by
        have hpair : ({u, v} : Set X) ⊆ F := by rintro w (rfl | rfl) <;> assumption
        have hr2 : rank ({u, v} : Set X) = 2 := by
          rw [← rank_flatHull, flatHull_pair]
          exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2
        rw [← hr2]; exact rank_mono hpair
      exact cardinal_eq_nat_of_le_of_lt hge2 (by simpa using hlt3)
    exact ⟨F, hline_hyp F ((isLine_iff_isFlat_and_rank_eq_two F).mpr ⟨hF, hrk2⟩), Set.Subset.rfl⟩

/-- The canonical isomorphism between `X` and `Set.univ \ Set.range Sum.inr` in
`SpreadCompletion X`. -/
private def equivSpreadSdiffBoundary (h3rk : IsKRanked X 3) :
    letI := spreadCompletionLiner h3rk
    LinerEquiv X (Set.univ \ Set.range (Sum.inr : Boundary X → SpreadCompletion X) :
      Set (SpreadCompletion X)) :=
  letI := spreadCompletionLiner h3rk
  { toFun := fun x => ⟨Sum.inl x, trivial, fun ⟨_, h⟩ => Sum.inl_ne_inr h.symm⟩
    invFun := fun p => match h : p.1 with
      | Sum.inl x => x
      | Sum.inr d => absurd ⟨d, h.symm⟩ p.2.2
    left_inv := fun _ => rfl
    right_inv := fun ⟨p, hp⟩ => by
      cases p with
      | inl x => rfl
      | inr d => exact absurd ⟨d, rfl⟩ hp.2
    map_L_iff := fun {_ _ _} => Iff.rfl }

/-- A flat plane `P` in a completely regular liner `X` is completely regular. -/
private lemma isCompletelyRegular_plane_of_isCompletelyRegular
    (hCR : IsCompletelyRegular X) {P : Set X} (hP : IsPlane P) :
    IsCompletelyRegular P := by
  have hRegX := isRegular_of_isCompletelyRegular hCR
  have hExX := (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular hRegX).1).2
  have hP_plane : IsPlaneLiner P := by
    rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExX _), hP.2]
  have hP_reg : IsRegular P := by
    intro A hA u hu v hv
    apply Set.Subset.antisymm
    · intro w hw
      have h1 : w.1 ∈ flatHull (insert v.1 (Subtype.val '' A)) := by
        have hfl : IsFlat {q : P | q.1 ∈ flatHull (insert v.1 (Subtype.val '' A))} :=
          fun p₁ h₁ p₂ h₂ r hr => isFlat_flatHull _ p₁.1 h₁ p₂.1 h₂ hr
        exact flatHull_minimal hfl (by
          rintro q (rfl | hq)
          · exact subset_flatHull _ (Set.mem_insert _ _)
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩)) hw
      have hA' : IsFlat (Subtype.val '' A) := by
        intro p₁ hp₁ p₂ hp₂ r hr
        obtain ⟨q₁, hq₁, rfl⟩ := hp₁; obtain ⟨q₂, hq₂, rfl⟩ := hp₂
        exact ⟨⟨r, hP.1 q₁.1 q₁.2 q₂.1 q₂.2 hr⟩, hA q₁ hq₁ q₂ hq₂ hr, rfl⟩
      have hv' : v.1 ∉ Subtype.val '' A := fun ⟨q, hq, hqv⟩ => hv (Subtype.ext hqv ▸ hq)
      rw [hRegX _ hA' u.1 ⟨u, hu, rfl⟩ v.1 hv'] at h1
      rw [mem_lineUnion] at h1
      obtain ⟨_, ⟨q, hq, rfl⟩, r, hr, hwr⟩ := h1
      exact mem_lineUnion.mpr ⟨q, hq, ⟨r, hP.1 u.1 u.2 v.1 v.2 hr⟩, hr, hwr⟩
    · exact lineUnion_line_subset_flatHull_insert hu
  by_cases hProjP : IsProjective P
  · have h3rkP : IsKRanked P 3 :=
      (isRanked_and_hasExchange_of_isProjective hProjP).1.isKRanked 3
    have : IsEmpty (Boundary P) :=
      isEmpty_boundary_of_isProjective_of_rank_ne_two hProjP (by rw [hP_plane]; norm_num)
    let := spreadCompletionLiner h3rkP
    exact ⟨h3rkP, (regularity_invariance (spreadCompletionEquivSelfOfIsEmpty h3rkP) 0).2.1.mp
      (isStronglyRegular_of_isProjective hProjP)⟩
  · apply ((isCompletelyRegular_tfae hProjP).out 1 3).mpr
    let := spreadCompletionLiner hCR.1
    have hProjSC : IsProjective (SpreadCompletion X) :=
      ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
    have hXnotProj : ¬ IsProjective X := fun hProjX => hProjP (hProjX.subliner hP.1)
    obtain ⟨L₀, hL₀, hL₀P, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
    obtain ⟨a₀, ha₀L₀, _⟩ := hL₀.exists_two_ne
    have hSC_3 : IsLong (SpreadCompletion X) 3 :=
      (isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR ⟨a₀⟩
        (Or.inr hXnotProj)).1.1
    let P_SC : Set (SpreadCompletion X) := spreadBar P
    have hP_SC_flat : IsFlat P_SC := isFlat_spreadBar hCR.1 hP.1
    have hP_SC_3 : IsLong P_SC 3 := by
      rintro M ⟨u, v, huv, rfl⟩
      rw [mk_line_subliner_of_isFlat hP_SC_flat u v]
      exact hSC_3 _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
    let S : Set P_SC := Subtype.val ⁻¹' (Sum.inl '' P)
    let e : LinerEquiv P S :=
      { toFun := fun p => ⟨⟨Sum.inl p.1, Or.inl ⟨p.1, p.2, rfl⟩⟩, p.1, p.2, rfl⟩
        invFun := fun q => ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
        left_inv := fun p => Subtype.ext (Sum.inl_injective (Classical.choose_spec
          (⟨p.1, p.2, rfl⟩ : ∃ r ∈ P, Sum.inl r = Sum.inl p.1)).2)
        right_inv := fun q => Subtype.ext (Subtype.ext (Classical.choose_spec q.2).2)
        map_L_iff := fun {_ _ _} => Iff.rfl }
    have hhor_flat : IsFlat (Set.univ \ S : Set P_SC) := by
      intro u hu v hv w hw
      refine ⟨trivial, fun hwS => ?_⟩
      obtain ⟨q, _, hqw⟩ := hwS
      have huB : u.1 ∈ Sum.inr '' (Set.univ : Set (Boundary X)) := by
        cases h : u.1 with
        | inr d => exact ⟨d, trivial, rfl⟩
        | inl p =>
          exfalso; apply hu.2
          have hpP : p ∈ P := by
            rcases h ▸ u.2 with ⟨r, hr, hpr⟩ | ⟨d, _, hd⟩
            · exact Sum.inl_injective hpr ▸ hr
            · exact nomatch hd
          exact ⟨p, hpP, h.symm⟩
      have hvB : v.1 ∈ Sum.inr '' (Set.univ : Set (Boundary X)) := by
        cases h : v.1 with
        | inr d => exact ⟨d, trivial, rfl⟩
        | inl p =>
          exfalso; apply hv.2
          have hpP : p ∈ P := by
            rcases h ▸ v.2 with ⟨r, hr, hpr⟩ | ⟨d, _, hd⟩
            · exact Sum.inl_injective hpr ▸ hr
            · exact nomatch hd
          exact ⟨p, hpP, h.symm⟩
      obtain ⟨d, _, hd⟩ := isFlat_boundary hCR.1 u.1 huB v.1 hvB hw
      exact Sum.inl_ne_inr (hqw.trans hd.symm)
    refine ⟨hP_reg, P_SC, inferInstance, S, ⟨e⟩, ⟨⟨hP_SC_3, ?_⟩, hProjSC.subliner hP_SC_flat, ?_⟩,
      hhor_flat⟩
    · intro huniv
      have ha_in : (⟨Sum.inl a₀, Or.inl ⟨a₀, hL₀P ha₀L₀, rfl⟩⟩ : P_SC) ∈ Set.univ \ S :=
        flatHull_minimal hhor_flat Set.Subset.rfl (by rw [huniv]; trivial)
      exact ha_in.2 ⟨a₀, hL₀P ha₀L₀, rfl⟩
    · intro hrk2
      exfalso
      have := e.rank_image Set.univ
      rw [Set.image_univ, e.surjective.range_eq, hrk2, hP_plane] at this
      exact absurd this (by norm_num)

end Helpers

section Section21_5

variable {X : Type u} [Liner X]

/-- **Theorem 21.5.1 (completely regular version).** Every Pappian completely regular liner `X`
is Desarguesian. -/
theorem isDesarguesian_of_isPappian_isCompletelyRegular
    (hPap : IsPappian X) (hCR : IsCompletelyRegular X) : IsDesarguesian X := by
  have hProcl : IsProclus X :=
    isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)
  rw [isDesarguesian_iff_forall_threeLong_plane_of_isProclus hProcl]
  intro P hP h3P
  have hPapP : IsPappian P := hPap.subliner_of_isFlat hP.1
  have hCRP : IsCompletelyRegular P := isCompletelyRegular_plane_of_isCompletelyRegular hCR hP
  have hExX := (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular
      (isRegular_of_isCompletelyRegular hCR)).1).2
  have hP_plane : IsPlaneLiner P := by
    rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExX _), hP.2]
  obtain ⟨L₀, hL₀, _, _⟩ := exists_line_and_point_not_mem_of_isPlane ⟨isFlat_univ, hP_plane⟩
  obtain ⟨p₀, _, _⟩ := hL₀.exists_two_ne
  let := spreadCompletionLiner hCRP.1
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : P → SpreadCompletion P)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRP ⟨p₀⟩ (Or.inl h3P)
  have hProjSC : IsProjective (SpreadCompletion P) := hPC.2.1
  have hSC3 : IsLong (SpreadCompletion P) 3 := hPC.1.1
  have hP_equiv : LinerEquiv P (Set.range (Sum.inl : P → SpreadCompletion P)) :=
    { toFun := fun p => ⟨Sum.inl p, p, rfl⟩
      invFun := fun q => Classical.choose q.2
      left_inv := fun p => Sum.inl_injective
        (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, Sum.inl q = Sum.inl p))
      right_inv := fun q => Subtype.ext (Classical.choose_spec q.2)
      map_L_iff := fun {_ _ _} => Iff.rfl }
  have hSC_plane : IsPlaneLiner (SpreadCompletion P) := by
    have h3r : IsLong (Set.range (Sum.inl : P → SpreadCompletion P)) 3 := fun S hS => by
      have h1 := h3P _ ((hP_equiv.symm.isLine_image_iff S).mpr hS)
      rwa [Cardinal.mk_image_eq hP_equiv.symm.injective] at h1
    rw [IsPlaneLiner, ← rank_eq_of_isProjectiveCompletion hPC h3r]
    have := hP_equiv.rank_image Set.univ
    rw [Set.image_univ, hP_equiv.surjective.range_eq, hP_plane] at this
    exact this
  have hDesSC : IsDesarguesian (SpreadCompletion P) := by
    obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hSC3 hProjSC
    by_cases hμ3 : μ = 3
    · have hS : IsSteiner (SpreadCompletion P) := by subst hμ3; exact hbal
      have h3Reg : IsKRegular (SpreadCompletion P) 3 :=
        isRegular_iff_forall_isKRegular.mp
          (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjSC)) 3
      exact isDesarguesian_of_isSteiner_isKRegular_three hS h3Reg
    · have hBflat : IsFlat (Set.range (Sum.inr : Boundary P → SpreadCompletion P)) := by
        have h := isFlat_boundary hCRP.1; rwa [Set.image_univ] at h
      have hBne : Set.range (Sum.inr : Boundary P → SpreadCompletion P) ≠ Set.univ := by
        intro heq
        have : (Sum.inl p₀ : SpreadCompletion P) ∈
            Set.range (Sum.inr : Boundary P → SpreadCompletion P) := heq ▸ Set.mem_univ _
        obtain ⟨d, hd⟩ := this
        exact Sum.inl_ne_inr hd.symm
      obtain ⟨H, hH, hBsub⟩ :=
        exists_hyperplane_superset_of_isPlaneLiner hProjSC hSC_plane hBflat hBne
      have hPapA : IsPappian (Set.univ \ H : Set (SpreadCompletion P)) :=
        isPappian_sdiff_hyperplane_spreadCompletion hPapP hCRP hH hBsub
      have hAffA : IsAffine (Set.univ \ H : Set (SpreadCompletion P)) :=
        (isAffine_and_isRegular_sdiff_of_isHyperplane hProjSC hH).1
      have hDesA : IsDesarguesian (Set.univ \ H : Set (SpreadCompletion P)) :=
        isDesarguesian_of_isAffine_hasAffinePappus hAffA (hasAffinePappus_of_isPappian hPapA)
      have : Nonempty (SpreadCompletion P) := ⟨Sum.inl p₀⟩
      exact ((isDesarguesian_projective_threeLong_tfae hProjSC hSC3).out 4 1).mp
        (Exists.intro H (And.intro hH hDesA))
  have hBflat : IsFlat (Set.range (Sum.inr : Boundary P → SpreadCompletion P)) := by
    have h := isFlat_boundary hCRP.1; rwa [Set.image_univ] at h
  exact (equivSpreadSdiffBoundary hCRP.1).isDesarguesian_iff.mpr
    (isDesarguesian_sdiff_of_isProjective hProjSC hDesSC hBflat)

/-- **Theorem 21.5.1 (with `#P ≠ 10` for planes `P`).** Every Pappian proaffine regular liner `X`
having no 10-point plane is Desarguesian. (The unique 10-point exception is `pg23Ten`.) -/
theorem isDesarguesian_of_isPappian_isProaffine_isRegular
    (hPap : IsPappian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hnot10 : ∀ P : Set X, IsPlane P → #P ≠ 10) : IsDesarguesian X := by
  by_cases hrk3 : rank (Set.univ : Set X) = 3
  · have hXnot10 : #X ≠ 10 := by
      have h := hnot10 Set.univ ⟨isFlat_univ, hrk3⟩
      rwa [Cardinal.mk_univ] at h
    exact isDesarguesian_of_isPappian_isCompletelyRegular hPap
      (isCompletelyRegular_of_isPappian_isProaffine_isRegular hPap hPA hReg hXnot10)
  · exact isDesarguesian_of_isPappian_isCompletelyRegular hPap
      (isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk3)

end Section21_5

section Section21_7_Part1

variable {X : Type u} [Liner X]

/-- **Theorem 21.7.1.** A completely regular liner `X` is Pappian if and only if its spread
completion `SpreadCompletion X` is a Pappian projective liner. -/
theorem isPappian_iff_spreadCompletion_of_isCompletelyRegular (hCR : IsCompletelyRegular X) :
    letI := spreadCompletionLiner hCR.1
    IsPappian X ↔ IsPappian (SpreadCompletion X) := by
  let := spreadCompletionLiner hCR.1
  have hProjSC : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
  have hBflat : IsFlat (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) := by
    have h := isFlat_boundary hCR.1; rwa [Set.image_univ] at h
  constructor
  · intro hPap
    by_cases hProjX : IsProjective X
    · by_cases hrk2 : rank (Set.univ : Set X) = 2
      · -- Rank 2: SpreadCompletion X has rank 2, hence vacuously Pappian
        intro L L' hconc
        exfalso
        have h3rk := hCR.1
        -- Every point of SpreadCompletion X lies on L (since rank ≤ 2)
        have hSC_rk2 : rank (Set.univ : Set (SpreadCompletion X)) ≤ 2 := by
          obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set X)
          rw [hrk2] at hBmk
          have hcov : (Set.univ : Set (SpreadCompletion X)) ⊆ flatHull (Sum.inl '' B) := by
            intro q _
            have h1 : flatHull (Sum.inl '' (Set.univ : Set X) : Set (SpreadCompletion X)) =
                Set.univ := by
              rw [spreadCompletion_flatHull_inl_image h3rk isFlat_univ]
              ext p
              simp only [Set.mem_univ, iff_true]
              cases p with
              | inl x => exact Or.inl ⟨x, trivial, rfl⟩
              | inr d =>
                obtain ⟨M, hM, _⟩ := (d.isSpread.2 (d.nonempty_carrier.some)).exists
                exact Or.inr ⟨d, ⟨M, hM, Set.subset_univ _⟩, rfl⟩
            have hq : q ∈ flatHull (Sum.inl '' (Set.univ : Set X) : Set (SpreadCompletion X)) :=
              h1.symm ▸ Set.mem_univ q
            refine flatHull_minimal (isFlat_flatHull _) ?_ hq
            rintro _ ⟨x, _, rfl⟩
            have hfl : IsFlat {u : X | (Sum.inl u : SpreadCompletion X) ∈
                flatHull (Sum.inl '' B)} := fun u hu v hv w hw =>
              isFlat_flatHull _ (Sum.inl u) hu (Sum.inl v) hv hw
            exact flatHull_minimal hfl (fun u hu => subset_flatHull _ ⟨u, hu, rfl⟩)
              (hBsub (Set.mem_univ x))
          calc rank (Set.univ : Set (SpreadCompletion X)) ≤ #(Sum.inl '' B) :=
                rank_le_mk_of_subset_flatHull hcov
            _ = #B := Cardinal.mk_image_eq Sum.inl_injective
            _ = 2 := hBmk
        have hP : IsPlane (flatHull (L ∪ L')) := hconc.isPlane_flatHull_union
        have h3le : (3 : Cardinal.{u}) ≤ 2 :=
          le_trans (hP.2 ▸ rank_mono (Set.subset_univ _)) hSC_rk2
        exact absurd h3le (by norm_num)
      · have : IsEmpty (Boundary X) :=
          isEmpty_boundary_of_isProjective_of_rank_ne_two hProjX hrk2
        exact (spreadCompletionEquivSelfOfIsEmpty hCR.1).isPappian_iff.mp hPap
    · -- ¬ IsProjective X
      have hXne : Nonempty X := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hProjX (fun o _ _ _ _ _ _ => (IsEmpty.false o).elim)
      have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
        isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inr hProjX)
      have hSC3 : IsLong (SpreadCompletion X) 3 := hPC.1.1
      have hDesX : IsDesarguesian X := isDesarguesian_of_isPappian_isCompletelyRegular hPap hCR
      have hDesSC : IsDesarguesian (SpreadCompletion X) := isDesarguesian_spreadCompletion hDesX hCR
      have hRkSC := (isRanked_and_hasExchange_of_isProjective hProjSC).1
      have hExSC := (isRanked_and_hasExchange_of_isProjective hProjSC).2
      -- Core contradiction helper assuming o ∉ line x y
      have hcore : ∀ (L L' : Set (SpreadCompletion X)), Concurrent L L' →
          ∀ (a b c a' b' c' x y z : SpreadCompletion X),
            a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
            a ≠ b → a ≠ c → b ≠ c →
            a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
            a' ≠ b' → a' ≠ c' → b' ≠ c' →
            x ∈ line a b' ∩ line a' b → y ∈ line b c' ∩ line b' c → z ∈ line a c' ∩ line a' c →
            x ≠ y → z ∉ line x y → (∀ o ∈ L ∩ L', o ∉ line x y) → False := by
        intro L L' hconc a b c a' b' c' x y z ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
          hx hy hz hxy hz_not ho_not
        obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
        let P : Set (SpreadCompletion X) := flatHull (L ∪ L')
        have hP : IsPlane P := hconc.isPlane_flatHull_union
        have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
        have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
        have hsubP : ∀ {u v : SpreadCompletion X}, u ∈ P → v ∈ P → line u v ⊆ P :=
          fun hu hv => hP.1 _ hu _ hv
        have hxP : x ∈ P := hsubP (hLP ha.1) (hL'P hb'.1) hx.1
        have hyP : y ∈ P := hsubP (hLP hb.1) (hL'P hc'.1) hy.1
        have hzP : z ∈ P := hsubP (hLP ha.1) (hL'P hc'.1) hz.1
        -- None of o, a, b, c, a', b', c' lie on line x y
        have hnot_xy : ∀ p ∈ ({o, a, b, c, a', b', c'} : Set (SpreadCompletion X)),
            p ∉ line x y := by
          intro p hp hp_on
          have hcross_ne : ∀ {u v u' v' : SpreadCompletion X}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
              u' ∈ L' \ L → v' ∈ L' \ L → line u v' ≠ line u' v := by
            intro u v u' v' hu hv huv hu' _ heq
            have hLeq : line u' v = L := by
              rw [← hconc.1.line_eq hu.1 hv.1 huv]
              exact (line_eq_of_mem (heq ▸ refl_left u v') (refl_right u' v) huv).symm
            exact hu'.2 (hLeq ▸ refl_left u' v)
          have hne_pt : ∀ {u v u' v' t : SpreadCompletion X}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
              u' ∈ L' \ L → v' ∈ L' \ L → u' ≠ v' → t ∈ line u v' ∩ line u' v →
              u ≠ t ∧ v ≠ t ∧ u' ≠ t ∧ v' ≠ t := by
            intro u v u' v' t hu hv huv hu' hv' hu'v' ht
            refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl
              exact hu'.2 ((by rw [← hconc.1.line_eq hu.1 hv.1 huv]; exact
                (line_eq_of_mem ht.2 (refl_right u' v) huv).symm : line u' v = L) ▸ refl_left u' v)
            · rintro rfl
              exact hv'.2 ((by rw [← hconc.1.line_eq hu.1 hv.1 huv]; exact
                (line_eq_of_mem (refl_left u v') ht.1 huv).symm : line u v' = L) ▸ refl_right u v')
            · rintro rfl
              exact hu.2 ((by rw [← hconc.2.1.line_eq hu'.1 hv'.1 hu'v']; exact
                (line_eq_of_mem ht.1 (refl_right u v') hu'v').symm : line u v' = L') ▸
                refl_left u v')
            · rintro rfl
              exact hv.2 ((by rw [← hconc.2.1.line_eq hu'.1 hv'.1 hu'v']; exact
                (line_eq_of_mem (refl_left u' v) ht.2 hu'v').symm : line u' v = L') ▸
                refl_right u' v)
          have hne_x := hne_pt ha hb hab ha' hb' ha'b' hx
          have hne_y := hne_pt hb hc hbc hb' hc' hb'c' hy
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ho_not p ⟨hoL, hoL'⟩ hp_on
          · have h1 : line x y = line p b' :=
              (line_eq_of_mem hp_on (refl_left x y) hne_x.1).symm.trans
                (line_eq_of_mem (refl_left p b') hx.1 hne_x.1)
            have h2 : line p b' = line b' c :=
              (line_eq_of_mem (h1 ▸ refl_right x y) (refl_right p b') hne_y.2.2.1.symm).symm.trans
                (line_eq_of_mem hy.2 (refl_left b' c) hne_y.2.2.1.symm)
            exact hcross_ne ha hc hac hb' hb' h2
          · have h1 : line x y = line a' p :=
              (line_eq_of_mem (refl_left x y) hp_on hne_x.2.1.symm).symm.trans
                (line_eq_of_mem hx.2 (refl_right a' p) hne_x.2.1.symm)
            have h2 : line a' p = line p c' :=
              (line_eq_of_mem (refl_right a' p) (h1 ▸ refl_right x y) hne_y.1).symm.trans
                (line_eq_of_mem (refl_left p c') hy.1 hne_y.1)
            exact hb.2 ((by rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']; exact
              (line_eq_of_mem (refl_left a' p) (h2 ▸ refl_right p c') ha'c').symm :
                line a' p = L') ▸ refl_right a' p)
          · have h1 : line x y = line b' p :=
              (line_eq_of_mem (refl_right x y) hp_on hne_y.2.1.symm).symm.trans
                (line_eq_of_mem hy.2 (refl_right b' p) hne_y.2.1.symm)
            have h2 : line a b' = line b' p :=
              (line_eq_of_mem hx.1 (refl_right a b') hne_x.2.2.2.symm).symm.trans
                (line_eq_of_mem (h1 ▸ refl_left x y) (refl_left b' p) hne_x.2.2.2.symm)
            exact hcross_ne ha hc hac hb' hb' h2
          · have h1 : line x y = line p b :=
              (line_eq_of_mem hp_on (refl_left x y) hne_x.2.2.1).symm.trans
                (line_eq_of_mem (refl_left p b) hx.2 hne_x.2.2.1)
            have h2 : line p b = line b c' :=
              (line_eq_of_mem (refl_right p b) (h1 ▸ refl_right x y) hne_y.1).symm.trans
                (line_eq_of_mem (refl_left b c') hy.1 hne_y.1)
            exact hb.2 ((by rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']; exact
              (line_eq_of_mem (refl_left p b) (h2 ▸ refl_right b c') ha'c').symm :
                line p b = L') ▸ refl_right p b)
          · have h1 : line x y = line a p :=
              (line_eq_of_mem (refl_left x y) hp_on hne_x.2.2.2.symm).symm.trans
                (line_eq_of_mem hx.1 (refl_right a p) hne_x.2.2.2.symm)
            have h2 : line a p = line p c :=
              (line_eq_of_mem (h1 ▸ refl_right x y) (refl_right a p) hne_y.2.2.1.symm).symm.trans
                (line_eq_of_mem hy.2 (refl_left p c) hne_y.2.2.1.symm)
            exact hcross_ne ha hc hac hb' hb' h2
          · have h1 : line x y = line b p :=
              (line_eq_of_mem (refl_right x y) hp_on hne_y.2.2.2.symm).symm.trans
                (line_eq_of_mem hy.1 (refl_right b p) hne_y.2.2.2.symm)
            have h2 : line a' b = line b p :=
              (line_eq_of_mem hx.2 (refl_right a' b) hne_x.2.1.symm).symm.trans
                (line_eq_of_mem (h1 ▸ refl_left x y) (refl_left b p) hne_x.2.1.symm)
            exact hb.2 ((by rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']; exact
              (line_eq_of_mem (refl_left a' b) (h2 ▸ refl_right b p) ha'c').symm :
                line a' b = L') ▸ refl_right a' b)
        -- Helper: given a Pappian subliner A ⊆ SpreadCompletion X and an automorphism Φ of a
        -- flat subliner Q ⊇ P such that Φ '' (P \ line x y) ⊆ A and Φ '' line x y ∩ A = ∅,
        -- derive a contradiction.
        have hcontra_of_map : ∀ {Q : Set (SpreadCompletion X)} (hQ : IsFlat Q) (hPQ : P ⊆ Q)
            (A : Set Q) (hPapA : IsPappian A) (Φ : LinerEquiv Q Q)
            (hmap_in : ∀ p : P, p.1 ∉ line x y → Φ ⟨p.1, hPQ p.2⟩ ∈ A)
            (hmap_out : ∀ p : P, p.1 ∈ line x y → Φ ⟨p.1, hPQ p.2⟩ ∉ A), False := by
          intro Q hQ hPQ A hPapA Φ hmap_in hmap_out
          let mp : ∀ p : SpreadCompletion X, p ∈ P → p ∉ line x y → A :=
            fun p hp hnot => ⟨Φ ⟨p, hPQ hp⟩, hmap_in ⟨p, hp⟩ hnot⟩
          let oA := mp o (hLP hoL) (hnot_xy o (by simp))
          let aA := mp a (hLP ha.1) (hnot_xy a (by simp))
          let bA := mp b (hLP hb.1) (hnot_xy b (by simp))
          let cA := mp c (hLP hc.1) (hnot_xy c (by simp))
          let a'A := mp a' (hL'P ha'.1) (hnot_xy a' (by simp))
          let b'A := mp b' (hL'P hb'.1) (hnot_xy b' (by simp))
          let c'A := mp c' (hL'P hc'.1) (hnot_xy c' (by simp))
          let zA := mp z hzP hz_not
          have hinj : ∀ {p₁ p₂ : SpreadCompletion X} {h₁ h₂ hn₁ hn₂},
              p₁ ≠ p₂ → mp p₁ h₁ hn₁ ≠ mp p₂ h₂ hn₂ := fun hne heq =>
            hne (congrArg Subtype.val (Φ.injective (congrArg Subtype.val heq)))
          have hmem_line : ∀ {p₁ p₂ p₃ : SpreadCompletion X} {h₁ h₂ h₃ hn₁ hn₂ hn₃},
              mp p₂ h₂ hn₂ ∈ line (mp p₁ h₁ hn₁) (mp p₃ h₃ hn₃) ↔ p₂ ∈ line p₁ p₃ := by
            intro p₁ p₂ p₃ h₁ h₂ h₃ hn₁ hn₂ hn₃
            change Φ ⟨p₂, hPQ h₂⟩ ∈ line (Φ ⟨p₁, hPQ h₁⟩) (Φ ⟨p₃, hPQ h₃⟩) ↔ _
            exact Φ.mem_line_iff
          have hL_eq : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
          have hL'_eq : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
          have habA : aA ≠ bA := fun h =>
            hab (congrArg Subtype.val (Φ.injective (congrArg Subtype.val h)))
          have hacA : aA ≠ cA := fun h =>
            hac (congrArg Subtype.val (Φ.injective (congrArg Subtype.val h)))
          have hbcA : bA ≠ cA := fun h =>
            hbc (congrArg Subtype.val (Φ.injective (congrArg Subtype.val h)))
          have ha'b'A : a'A ≠ b'A := fun h =>
            ha'b' (congrArg Subtype.val (Φ.injective (congrArg Subtype.val h)))
          have ha'c'A : a'A ≠ c'A := fun h =>
            ha'c' (congrArg Subtype.val (Φ.injective (congrArg Subtype.val h)))
          have hb'c'A : b'A ≠ c'A := fun h =>
            hb'c' (congrArg Subtype.val (Φ.injective (congrArg Subtype.val h)))
          have hconcA : Concurrent (line aA bA) (line a'A b'A) :=
            Concurrent.of_inter_nonempty_ne
              ⟨aA, bA, habA, rfl⟩ ⟨a'A, b'A, ha'b'A, rfl⟩
              (fun h => by
                have ha_in : aA ∈ line aA bA := refl_left aA bA
                rw [h] at ha_in
                exact ha.2 (hL'_eq ▸ Φ.mem_line_iff.mp ha_in))
              ⟨oA, Φ.mem_line_iff.mpr (hL_eq ▸ hoL), Φ.mem_line_iff.mpr (hL'_eq ▸ hoL')⟩
          have hdisj_ab : line aA b'A ∩ line a'A bA = ∅ := by
            ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hw1, hw2⟩
            have hw1' : (Φ.symm w.1).1 ∈ line a b' := by
              change Φ.symm w.1 ∈ line (⟨a, hPQ (hLP ha.1)⟩ : Q) ⟨b', hPQ (hL'P hb'.1)⟩
              rw [← Φ.mem_line_iff, Φ.apply_symm_apply]
              exact hw1
            have hw2' : (Φ.symm w.1).1 ∈ line a' b := by
              change Φ.symm w.1 ∈ line (⟨a', hPQ (hL'P ha'.1)⟩ : Q) ⟨b, hPQ (hLP hb.1)⟩
              rw [← Φ.mem_line_iff, Φ.apply_symm_apply]
              exact hw2
            have hwx : (Φ.symm w.1).1 = x := by
              by_contra hne
              have h1 : line a b' = line a' b :=
                (line_eq_of_mem hw1' hx.1 hne).symm.trans (line_eq_of_mem hw2' hx.2 hne)
              exact ha'.2 ((by rw [← hconc.1.line_eq ha.1 hb.1 hab]; exact
                (line_eq_of_mem (h1 ▸ refl_left a b') (refl_right a' b) hab).symm :
                  line a' b = L) ▸ refl_left a' b)
            have hw_eq : w.1 = Φ ⟨x, hPQ hxP⟩ := by
              have : Φ.symm w.1 = ⟨x, hPQ hxP⟩ := Subtype.ext hwx
              rw [← this, Φ.apply_symm_apply]
            exact hmap_out ⟨x, hxP⟩ (refl_left x y) (hw_eq ▸ w.2)
          have hdisj_bc : line bA c'A ∩ line b'A cA = ∅ := by
            ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hw1, hw2⟩
            have hw1' : (Φ.symm w.1).1 ∈ line b c' := by
              change Φ.symm w.1 ∈ line (⟨b, hPQ (hLP hb.1)⟩ : Q) ⟨c', hPQ (hL'P hc'.1)⟩
              rw [← Φ.mem_line_iff, Φ.apply_symm_apply]
              exact hw1
            have hw2' : (Φ.symm w.1).1 ∈ line b' c := by
              change Φ.symm w.1 ∈ line (⟨b', hPQ (hL'P hb'.1)⟩ : Q) ⟨c, hPQ (hLP hc.1)⟩
              rw [← Φ.mem_line_iff, Φ.apply_symm_apply]
              exact hw2
            have hwy : (Φ.symm w.1).1 = y := by
              by_contra hne
              have h1 : line b c' = line b' c :=
                (line_eq_of_mem hw1' hy.1 hne).symm.trans (line_eq_of_mem hw2' hy.2 hne)
              exact hb'.2 ((by rw [← hconc.1.line_eq hb.1 hc.1 hbc]; exact
                (line_eq_of_mem (h1 ▸ refl_left b c') (refl_right b' c) hbc).symm :
                  line b' c = L) ▸ refl_left b' c)
            have hw_eq : w.1 = Φ ⟨y, hPQ hyP⟩ := by
              have : Φ.symm w.1 = ⟨y, hPQ hyP⟩ := Subtype.ext hwy
              rw [← this, Φ.apply_symm_apply]
            exact hmap_out ⟨y, hyP⟩ (refl_right x y) (hw_eq ▸ w.2)
          have hdisj_ac : line aA c'A ∩ line a'A cA = ∅ :=
            hasAffinePappus_of_isPappian hPapA (line aA bA) (line a'A b'A) hconcA
              aA bA cA a'A b'A c'A
              ⟨refl_left aA bA, fun h => ha.2 (hL'_eq ▸ Φ.mem_line_iff.mp h)⟩
              ⟨refl_right aA bA, fun h => hb.2 (hL'_eq ▸ Φ.mem_line_iff.mp h)⟩
              ⟨Φ.mem_line_iff.mpr (hL_eq ▸ hc.1), fun h => hc.2 (hL'_eq ▸ Φ.mem_line_iff.mp h)⟩
              habA hacA hbcA
              ⟨refl_left a'A b'A, fun h => ha'.2 (hL_eq ▸ Φ.mem_line_iff.mp h)⟩
              ⟨refl_right a'A b'A, fun h => hb'.2 (hL_eq ▸ Φ.mem_line_iff.mp h)⟩
              ⟨Φ.mem_line_iff.mpr (hL'_eq ▸ hc'.1), fun h => hc'.2 (hL_eq ▸ Φ.mem_line_iff.mp h)⟩
              ha'b'A ha'c'A hb'c'A hdisj_ab hdisj_bc
          exact not_mem_of_inter_eq_empty hdisj_ac (x := zA)
            (Φ.mem_line_iff.mpr hz.1) (Φ.mem_line_iff.mpr hz.2)
        -- Case split on whether P meets Set.range Sum.inl
        by_cases hP_X : (P ∩ Set.range (Sum.inl : X → SpreadCompletion X)).Nonempty
        · -- Case 1: P meets X
          have hP_plane : IsPlaneLiner P := by
            rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1
              (hasKExchange_of_hasExchange hExSC _), hP.2]
          have hP_proj : IsProjective P := hProjSC.subliner hP.1
          have hP_3 : IsLong P 3 := by
            rintro S ⟨u, v, huv, rfl⟩
            rw [mk_line_subliner_of_isFlat hP.1 u v]
            exact hSC3 _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
          have hP_des : IsDesarguesian P :=
            (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
              (isProclus_of_isKHypoparallel_zero
                (isKHypoparallel_zero_iff_isKParallel_zero.mpr
                  (isKParallel_zero_iff_isProjective.mpr hProjSC)))).mp hDesSC P hP hP_3
          let B_P : Set P := Subtype.val ⁻¹' Set.range (Sum.inr : Boundary X → SpreadCompletion X)
          have hB_P_flat : IsFlat B_P := fun u hu v hv w hw => hBflat u.1 hu v.1 hv hw
          have hB_P_ne : B_P ≠ Set.univ := by
            obtain ⟨_, hpP, x₀, rfl⟩ := hP_X
            intro heq
            have : (⟨Sum.inl x₀, hpP⟩ : P) ∈ B_P := heq ▸ Set.mem_univ _
            obtain ⟨d, hd⟩ := this
            exact Sum.inl_ne_inr hd.symm
          obtain ⟨H, hH, hBsub⟩ :=
            exists_hyperplane_superset_of_isPlaneLiner hP_proj hP_plane hB_P_flat hB_P_ne
          -- Show P ⊄ flatHull (B ∪ H) so we can extend B ∪ H to a hyperplane H_SC not containing P
          have hP_not_sub : ¬ P ⊆ flatHull (Set.range (Sum.inr : Boundary X → SpreadCompletion X) ∪
              Subtype.val '' H) := by
            intro hsub
            have hlt : relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                (Subtype.val '' H) <
                relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) P := by
              have hH_flat : IsFlat (Subtype.val '' H) := by
                intro u hu v hv w hw
                obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
                exact ⟨⟨w, hP.1 u'.1 u'.2 v'.1 v'.2 hw⟩, hH.1 u' hu' v' hv' hw, rfl⟩
              have hH_rk2 : rank (Subtype.val '' H) = 2 := by
                have hH_rkP : rank H = 2 := by
                  have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ H))
                    (hasKExchange_of_hasExchange
                      (isRanked_and_hasExchange_of_isProjective hP_proj).2 _)
                  rw [hP_plane, relRank_eq_one_of_isHyperplane hH] at hadd
                  have hadd' : rank H + 1 = (2 : Cardinal.{u}) + 1 := by rw [← hadd]; norm_num
                  exact cardinal_add_right_cancel hadd' (Or.inl (by norm_num))
                have hlineH : IsLine H :=
                  (isLine_iff_isFlat_and_rank_eq_two H).mpr ⟨hH.1, hH_rkP⟩
                obtain ⟨u, v, huv, rfl⟩ := hlineH
                rw [val_image_line_of_isFlat hP.1 u v]
                exact ((isLine_iff_isFlat_and_rank_eq_two _).mp
                  ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩).2
              by_cases hBP : B_P = ∅
              · have hdisj : Disjoint P (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) :=
                  Set.disjoint_iff.mpr fun q ⟨hqP, hqB⟩ => by
                    have : (⟨q, hqP⟩ : P) ∈ B_P := hqB
                    rw [hBP] at this; exact this
                rw [relRank_eq_rank_of_disjoint hProjSC hP.1 hBflat hdisj, hP.2]
                calc relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                      (Subtype.val '' H) ≤ rank (Subtype.val '' H) := by
                        rw [← relRank_empty_eq_rank]; exact relRank_mono Set.Subset.rfl
                          (Set.empty_subset _)
                  _ = 2 := hH_rk2
                  _ < 3 := by norm_num
              · by_cases hBP_H : B_P = H
                · have hHsubB : Subtype.val '' H ⊆
                      Set.range (Sum.inr : Boundary X → SpreadCompletion X) := by
                    rintro _ ⟨q, hqH, rfl⟩; rw [← hBP_H] at hqH; exact hqH
                  have h0 : relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                      (Subtype.val '' H) = 0 := by
                    have hle : relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                        (Subtype.val '' H) ≤ #(∅ : Set (SpreadCompletion X)) :=
                      relRank_le_mk_of_subset (by
                        rw [Set.union_empty]; exact Set.Subset.trans hHsubB (subset_flatHull _))
                    simpa using hle
                  rw [h0]
                  by_contra hle0
                  push Not at hle0
                  have hr0 : relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                    P = 0 := le_antisymm hle0 zero_le
                  obtain ⟨C, hCP, hCmk⟩ := exists_set_mk_eq_relRank
                    (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) P
                  rw [hr0, Cardinal.mk_eq_zero_iff] at hCmk
                  have hCempty : C = ∅ := Set.isEmpty_coe_sort.mp hCmk
                  rw [hCempty, Set.union_empty, flatHull_eq_self hBflat] at hCP
                  obtain ⟨_, hpP, x₀, rfl⟩ := hP_X
                  obtain ⟨d, hd⟩ := hCP hpP
                  exact Sum.inl_ne_inr hd.symm
                · -- B_P is nonempty and strictly contained in H, so B_P = {d}
                  obtain ⟨d, hdB⟩ := Set.nonempty_iff_ne_empty.mpr hBP
                  have hH_rk1 : relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                      (Subtype.val '' H) ≤ 1 := by
                    obtain ⟨u, huH, huB⟩ : ∃ u ∈ H, u ∉ B_P := by
                      by_contra hno; push Not at hno
                      exact hBP_H (Set.Subset.antisymm hBsub hno)
                    have hud : u ≠ d := fun h => huB (h ▸ hdB)
                    have hH_eq : Subtype.val '' H = line d.1 u.1 := by
                      have hH_rkP : rank H = 2 := by
                        have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ H))
                          (hasKExchange_of_hasExchange
                            (isRanked_and_hasExchange_of_isProjective hP_proj).2 _)
                        rw [hP_plane, relRank_eq_one_of_isHyperplane hH] at hadd
                        have hadd' : rank H + 1 = (2 : Cardinal.{u}) + 1 := by rw [← hadd]; norm_num
                        exact cardinal_add_right_cancel hadd' (Or.inl (by norm_num))
                      have hlineH : IsLine H :=
                        (isLine_iff_isFlat_and_rank_eq_two H).mpr ⟨hH.1, hH_rkP⟩
                      rw [← hlineH.line_eq (hBsub hdB) huH hud.symm, val_image_line_of_isFlat hP.1]
                    have hsub1 : Subtype.val '' H ⊆ flatHull (Set.range
                        (Sum.inr : Boundary X → SpreadCompletion X) ∪ {u.1}) := by
                      rw [hH_eq]
                      exact isFlat_flatHull _ d.1 (subset_flatHull _ (Or.inl hdB)) u.1
                        (subset_flatHull _ (Or.inr rfl))
                    calc relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                          (Subtype.val '' H) ≤ #({u.1} : Set (SpreadCompletion X)) :=
                            relRank_le_mk_of_subset hsub1
                      _ = 1 := Cardinal.mk_singleton u.1
                  -- Pick v ∈ P \ H; then line u v ⊆ P is disjoint from Set.range Sum.inr
                  obtain ⟨u, huH, huB⟩ : ∃ u ∈ H, u ∉ B_P := by
                    by_contra hno; push Not at hno
                    exact hBP_H (Set.Subset.antisymm hBsub hno)
                  obtain ⟨v, hvH⟩ : ∃ v : P, v ∉ H := by
                    by_contra hno; push Not at hno
                    exact hH.2.2.1.ne (Set.eq_univ_of_forall hno)
                  have huv : u ≠ v := fun h => hvH (h ▸ huH)
                  have hdisj_uv : Disjoint (line u.1 v.1)
                      (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) := by
                    rw [Set.disjoint_iff]
                    rintro w ⟨hw_uv, hwB⟩
                    have hwP : w ∈ P := hP.1 u.1 u.2 v.1 v.2 hw_uv
                    have hwH : (⟨w, hwP⟩ : P) ∈ H := hBsub hwB
                    have hwu : (⟨w, hwP⟩ : P) ≠ u := fun h => huB (h ▸ hwB)
                    have hH_rkP : rank H = 2 := by
                      have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ H))
                        (hasKExchange_of_hasExchange
                          (isRanked_and_hasExchange_of_isProjective hP_proj).2 _)
                      rw [hP_plane, relRank_eq_one_of_isHyperplane hH] at hadd
                      have hadd' : rank H + 1 = (2 : Cardinal.{u}) + 1 := by rw [← hadd]; norm_num
                      exact cardinal_add_right_cancel hadd' (Or.inl (by norm_num))
                    have hlineH : IsLine H :=
                      (isLine_iff_isFlat_and_rank_eq_two H).mpr ⟨hH.1, hH_rkP⟩
                    have h1 : line u.1 v.1 = Subtype.val '' H := by
                      rw [← hlineH.line_eq huH hwH hwu.symm, val_image_line_of_isFlat hP.1]
                      exact (line_eq_of_mem (refl_left u.1 v.1) hw_uv
                        (Subtype.val_injective.ne hwu.symm)).symm
                    have hv_in : v.1 ∈ Subtype.val '' H := h1 ▸ refl_right u.1 v.1
                    obtain ⟨w', hw'H, hw'v⟩ := hv_in
                    exact hvH (Subtype.ext hw'v ▸ hw'H)
                  have h2le : (2 : Cardinal.{u}) ≤
                      relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) P := by
                    calc (2 : Cardinal.{u}) = rank (line u.1 v.1) :=
                          ((isLine_iff_isFlat_and_rank_eq_two _).mp
                            ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩).2.symm
                      _ = relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                            (line u.1 v.1) :=
                          (relRank_eq_rank_of_disjoint hProjSC (isFlat_line u.1 v.1) hBflat
                            hdisj_uv).symm
                      _ ≤ relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) P :=
                          relRank_mono (hP.1 u.1 u.2 v.1 v.2) Set.Subset.rfl
                  exact lt_of_le_of_lt hH_rk1 (lt_of_lt_of_le (by norm_num) h2le)
            have hle : relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) P ≤
                relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X))
                  (Subtype.val '' H) := by
              obtain ⟨C, hCH, hCmk⟩ := exists_set_mk_eq_relRank
                (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) (Subtype.val '' H)
              rw [← hCmk]
              apply relRank_le_mk_of_subset
              calc P ⊆ flatHull (Set.range (Sum.inr : Boundary X → SpreadCompletion X) ∪
                      Subtype.val '' H) := hsub
                _ ⊆ flatHull (Set.range (Sum.inr : Boundary X → SpreadCompletion X) ∪ C) :=
                    flatHull_minimal (isFlat_flatHull _) (Set.union_subset
                      (Set.Subset.trans Set.subset_union_left (subset_flatHull _)) hCH)
            exact not_lt_of_ge hle hlt
          -- Extend B ∪ H to a hyperplane H_SC of SpreadCompletion X not containing P
          obtain ⟨p₁, hp₁P, hp₁_not⟩ := Set.not_subset.mp hP_not_sub
          let BH := flatHull (Set.range (Sum.inr : Boundary X → SpreadCompletion X) ∪
            Subtype.val '' H)
          obtain ⟨M, hp₁M, hMmax⟩ := exists_maximal_relIndependent BH Set.univ
            (Set.singleton_subset_iff.mpr (Set.mem_univ p₁))
            (by
              intro u hu
              rw [Set.mem_singleton_iff.mp hu, Set.sdiff_self, Set.union_empty, flatHull_flatHull]
              exact hp₁_not)
          let H_SC := flatHull (BH ∪ (M \ {p₁}))
          have hp₁_not_HSC : p₁ ∉ H_SC := hMmax.2.1 p₁ (hp₁M rfl)
          have hH_SC_hyp : IsHyperplane H_SC Set.univ := by
            rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
              (hRkSC.isKRanked _)]
            have hle1 : relRank H_SC Set.univ ≤ 1 := by
              have hcov : (Set.univ : Set (SpreadCompletion X)) ⊆ flatHull (H_SC ∪ {p₁}) := by
                have h1 := subset_flatHull_union_of_isMaximalRelIndependent
                  (hasKExchange_of_hasExchange hExSC _) hMmax
                refine Set.Subset.trans h1 (flatHull_minimal (isFlat_flatHull _)
                  (Set.union_subset
                    (Set.Subset.trans Set.subset_union_left
                      (Set.Subset.trans (subset_flatHull _)
                        (Set.Subset.trans Set.subset_union_left (subset_flatHull _))))
                    (fun u hu => ?_)))
                by_cases hup : u = p₁
                · exact subset_flatHull _ (Or.inr hup)
                · exact subset_flatHull _ (Or.inl (subset_flatHull _ (Or.inr ⟨hu, hup⟩)))
              calc relRank H_SC Set.univ ≤ #({p₁} : Set (SpreadCompletion X)) :=
                    relRank_le_mk_of_subset hcov
                _ = 1 := Cardinal.mk_singleton p₁
            have hne0 : relRank H_SC Set.univ ≠ 0 := by
              intro h0
              obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H_SC Set.univ
              rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
              have hCe : C = ∅ := Set.isEmpty_coe_sort.mp hCmk
              rw [hCe, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hCsub
              exact hp₁_not_HSC (hCsub (Set.mem_univ p₁))
            have hge1 : (1 : Cardinal.{u}) ≤ relRank H_SC Set.univ :=
              Cardinal.one_le_iff_ne_zero.mpr hne0
            exact le_antisymm hle1 hge1
          have hBsub_HSC : Set.range (Sum.inr : Boundary X → SpreadCompletion X) ⊆ H_SC :=
            Set.Subset.trans Set.subset_union_left
              (Set.Subset.trans (subset_flatHull _)
                (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
          have hPap_HSC : IsPappian (Set.univ \ H_SC : Set (SpreadCompletion X)) :=
            isPappian_sdiff_hyperplane_spreadCompletion hPap hCR hH_SC_hyp hBsub_HSC
          -- H = Subtype.val ⁻¹' H_SC
          have hH_eq_HSC : H = Subtype.val ⁻¹' H_SC := by
            have hsub1 : H ⊆ Subtype.val ⁻¹' H_SC := fun q hqH =>
              subset_flatHull _ (Or.inl (subset_flatHull _ (Or.inr ⟨q, hqH, rfl⟩)))
            rcases hH.2.2.2 (Subtype.val ⁻¹' H_SC) (isFlat_preimage_of_isFlat (isFlat_flatHull _))
                hsub1 (Set.subset_univ _) with h | h
            · exact h.symm
            · exfalso
              have : (⟨p₁, hp₁P⟩ : P) ∈ Subtype.val ⁻¹' H_SC := h ▸ Set.mem_univ _
              exact hp₁_not_HSC this
          have hPap_PH : IsPappian (Set.univ \ H : Set P) := by
            -- Set.univ \ H ≃ P ∩ (Set.univ \ H_SC), a flat subliner of Set.univ \ H_SC
            let ePH : LinerEquiv (Set.univ \ H : Set P)
                ((Subtype.val : (Set.univ \ H_SC : Set (SpreadCompletion X)) → SpreadCompletion X)
                  ⁻¹' P) :=
              { toFun := fun q =>
                  ⟨⟨q.1.1, trivial, fun h => q.2.2 ((Set.ext_iff.mp hH_eq_HSC q.1).mpr h)⟩, q.1.2⟩
                invFun := fun q =>
                  ⟨⟨q.1.1, q.2⟩, trivial,
                    fun h => q.1.2.2 ((Set.ext_iff.mp hH_eq_HSC ⟨q.1.1, q.2⟩).mp h)⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_L_iff := fun {_ _ _} => Iff.rfl }
            exact ePH.isPappian_iff.mpr
              (hPap_HSC.subliner_of_isFlat (isFlat_preimage_of_isFlat hP.1))
          -- Automorphism Φ of P mapping line x y to H
          have hxy_hyp : IsHyperplane (line (⟨x, hxP⟩ : P) ⟨y, hyP⟩) Set.univ := by
            have hRkP := (isRanked_and_hasExchange_of_isProjective hP_proj).1
            have hExP := (isRanked_and_hasExchange_of_isProjective hP_proj).2
            rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_line _ _) (Set.subset_univ _)
              (hRkP.isKRanked _)]
            have hadd := rank_eq_add_relRank
              (flatHull_mono (Set.subset_univ (line (⟨x, hxP⟩ : P) ⟨y, hyP⟩)))
              (hasKExchange_of_hasExchange hExP _)
            have hr2 : rank (line (⟨x, hxP⟩ : P) ⟨y, hyP⟩) = 2 :=
              ((isLine_iff_isFlat_and_rank_eq_two _).mp
                ⟨⟨x, hxP⟩, ⟨y, hyP⟩, fun h => hxy (congrArg Subtype.val h), rfl⟩).2
            rw [hP_plane, hr2] at hadd
            have hadd' : (2 : Cardinal.{u}) + 1 =
                2 + relRank (line (⟨x, hxP⟩ : P) ⟨y, hyP⟩) Set.univ := by rw [← hadd]; norm_num
            exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
          obtain ⟨Φ, _, hΦ⟩ := exists_aut_fix_flat_map_hyperplane hP_3 hP_proj
            (le_of_eq hP_plane.symm) hP_des hxy_hyp hH isFlat_empty (Set.empty_subset _)
            (Set.empty_subset _)
          exact hcontra_of_map hP.1 Set.Subset.rfl (Set.univ \ H) hPap_PH Φ
            (fun p hp => ⟨trivial, fun hpH => by
              rw [← hΦ] at hpH
              obtain ⟨q, hq, hqp⟩ := hpH
              have h : q = p := Φ.injective hqp
              subst h
              exact hp hq⟩)
            (fun p hp hnot => hnot.2 (hΦ ▸ ⟨p, hp, rfl⟩))
        · -- Case 2: P ⊆ Set.range Sum.inr
          rw [Set.not_nonempty_iff_eq_empty] at hP_X
          obtain ⟨v₀⟩ := hXne
          have hv₀_not_P : (Sum.inl v₀ : SpreadCompletion X) ∉ P := fun hvP =>
            not_mem_of_inter_eq_empty hP_X hvP ⟨v₀, rfl⟩
          let V : Set (SpreadCompletion X) := flatHull (insert (Sum.inl v₀) P)
          have hV_flat : IsFlat V := isFlat_flatHull _
          have hPV : P ⊆ V := Set.Subset.trans (Set.subset_insert _ _) (subset_flatHull _)
          have hv₀V : (Sum.inl v₀ : SpreadCompletion X) ∈ V :=
            subset_flatHull _ (Set.mem_insert _ _)
          have hV_rk4 : rank V = 4 := by
            have hadd := rank_eq_add_relRank (flatHull_mono hPV)
              (hasKExchange_of_hasExchange hExSC _)
            have hrel1 : relRank P V = 1 := by
              have hle1 : relRank P V ≤ 1 := by
                calc relRank P V ≤ #({(Sum.inl v₀ : SpreadCompletion X)} :
                        Set (SpreadCompletion X)) :=
                      relRank_le_mk_of_subset (by rw [Set.union_singleton])
                  _ = 1 := Cardinal.mk_singleton _
              have hne0 : relRank P V ≠ 0 := by
                intro h0
                obtain ⟨C, hCV, hCmk⟩ := exists_set_mk_eq_relRank P V
                rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
                have hCe : C = ∅ := Set.isEmpty_coe_sort.mp hCmk
                rw [hCe, Set.union_empty, flatHull_eq_self hP.1] at hCV
                exact hv₀_not_P (hCV hv₀V)
              exact le_antisymm hle1 (Cardinal.one_le_iff_ne_zero.mpr hne0)
            rw [hP.2, hrel1] at hadd
            norm_num at hadd
            exact hadd
          have hV_rkU : rank (Set.univ : Set V) = 4 := by
            rw [rank_univ_subliner_of_isFlat hV_flat (hasKExchange_of_hasExchange hExSC _), hV_rk4]
          have hV_proj : IsProjective V := hProjSC.subliner hV_flat
          have hV_3 : IsLong V 3 := by
            rintro S ⟨u, w, huw, rfl⟩
            rw [mk_line_subliner_of_isFlat hV_flat u w]
            exact hSC3 _ ⟨u.1, w.1, Subtype.val_injective.ne huw, rfl⟩
          have hV_des : IsDesarguesian V := by
            rw [isDesarguesian_iff_forall_threeLong_plane_of_isProclus
              (isProclus_of_isKHypoparallel_zero
                (isKHypoparallel_zero_iff_isKParallel_zero.mpr
                  (isKParallel_zero_iff_isProjective.mpr hV_proj)))]
            intro Q hQ h3Q
            have hQ' : IsPlane (Subtype.val '' Q) := by
              refine ⟨?_, ?_⟩
              · intro u hu w hw r hr
                obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨w', hw', rfl⟩ := hw
                exact ⟨⟨r, hV_flat u'.1 u'.2 w'.1 w'.2 hr⟩, hQ.1 u' hu' w' hw' hr, rfl⟩
              · have hRkV := (isRanked_and_hasExchange_of_isProjective hV_proj).2
                have := rank_univ_subliner_of_isFlat hQ.1 (hasKExchange_of_hasExchange hRkV _)
                have hQflat : IsFlat (Subtype.val '' Q) := by
                  intro u hu w hw r hr
                  obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨w', hw', rfl⟩ := hw
                  exact ⟨⟨r, hV_flat u'.1 u'.2 w'.1 w'.2 hr⟩, hQ.1 u' hu' w' hw' hr, rfl⟩
                have eQ : LinerEquiv Q (Subtype.val '' Q) :=
                  { toFun := fun q => ⟨q.1.1, q.1, q.2, rfl⟩
                    invFun := fun q => ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
                    left_inv := fun q => Subtype.ext (Subtype.ext (Classical.choose_spec
                      (⟨q.1, q.2, rfl⟩ : ∃ u ∈ Q, u.1 = q.1.1)).2)
                    right_inv := fun q => Subtype.ext (Classical.choose_spec q.2).2
                    map_L_iff := fun {_ _ _} => Iff.rfl }
                rw [← rank_univ_subliner_of_isFlat hQflat (hasKExchange_of_hasExchange hExSC _)]
                have h1 := eQ.rank_image Set.univ
                rw [Set.image_univ, eQ.surjective.range_eq] at h1
                rw [h1, this, hQ.2]
            have h3Q' : IsLong (Subtype.val '' Q) 3 := by
              rintro S ⟨u, w, huw, rfl⟩
              obtain ⟨u', hu', hu''⟩ := u.2; obtain ⟨w', hw', hw''⟩ := w.2
              have hne : (⟨u', hu'⟩ : Q) ≠ ⟨w', hw'⟩ := fun h =>
                huw (Subtype.ext (hu''.symm.trans ((congrArg (fun q : Q => q.1.1) h).trans hw'')))
              have h1 := h3Q _ ⟨⟨u', hu'⟩, ⟨w', hw'⟩, hne, rfl⟩
              rw [mk_line_subliner_of_isFlat hQ.1, mk_line_subliner_of_isFlat hV_flat] at h1
              rw [mk_line_subliner_of_isFlat hQ'.1]
              simpa [hu'', hw''] using h1
            have hDesQ' := (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
              (isProclus_of_isKHypoparallel_zero
                (isKHypoparallel_zero_iff_isKParallel_zero.mpr
                  (isKParallel_zero_iff_isProjective.mpr hProjSC)))).mp hDesSC _ hQ' h3Q'
            let eQ : LinerEquiv Q (Subtype.val '' Q) :=
              { toFun := fun q => ⟨q.1.1, q.1, q.2, rfl⟩
                invFun := fun q => ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
                left_inv := fun q => Subtype.ext (Subtype.ext (Classical.choose_spec
                  (⟨q.1, q.2, rfl⟩ : ∃ u ∈ Q, u.1 = q.1.1)).2)
                right_inv := fun q => Subtype.ext (Classical.choose_spec q.2).2
                map_L_iff := fun {_ _ _} => Iff.rfl }
            exact eQ.isDesarguesian_iff.mpr hDesQ'
          -- V \ P = V ∩ Set.range Sum.inl, which is Pappian
          let PV : Set V := Subtype.val ⁻¹' P
          have hPV_eq_B : PV = Subtype.val ⁻¹' Set.range
            (Sum.inr : Boundary X → SpreadCompletion X) := by
            have hsub1 : PV ⊆ Subtype.val ⁻¹' Set.range
              (Sum.inr : Boundary X → SpreadCompletion X) := by
              intro q hqP
              cases h : q.1 with
              | inr d => exact ⟨d, h.symm⟩
              | inl u => exfalso; exact not_mem_of_inter_eq_empty hP_X (h ▸ hqP) ⟨u, rfl⟩
            have hB_V_flat : IsFlat (Subtype.val ⁻¹'
                Set.range (Sum.inr : Boundary X → SpreadCompletion X) : Set V) :=
              isFlat_preimage_of_isFlat hBflat
            have hB_V_ne : (Subtype.val ⁻¹'
                Set.range (Sum.inr : Boundary X → SpreadCompletion X) : Set V) ≠ Set.univ := by
              intro heq
              have : (⟨Sum.inl v₀, hv₀V⟩ : V) ∈
                  Subtype.val ⁻¹' Set.range (Sum.inr : Boundary X → SpreadCompletion X) :=
                heq ▸ Set.mem_univ _
              obtain ⟨d, hd⟩ := this
              exact Sum.inl_ne_inr hd.symm
            have hPV_hyp : IsHyperplane PV Set.univ := by
              have hRkV := (isRanked_and_hasExchange_of_isProjective hV_proj).1
              have hExV := (isRanked_and_hasExchange_of_isProjective hV_proj).2
              rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_preimage_of_isFlat hP.1)
                (Set.subset_univ _) (hRkV.isKRanked _)]
              have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ PV))
                (hasKExchange_of_hasExchange hExV _)
              have hrkPV : rank PV = 3 := by
                have ePV : LinerEquiv P PV :=
                  { toFun := fun p => ⟨⟨p.1, hPV p.2⟩, p.2⟩
                    invFun := fun p => ⟨p.1.1, p.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl
                    map_L_iff := fun {_ _ _} => Iff.rfl }
                have := ePV.rank_image Set.univ
                rw [Set.image_univ, ePV.surjective.range_eq] at this
                rw [← rank_univ_subliner_of_isFlat (isFlat_preimage_of_isFlat hP.1)
                  (hasKExchange_of_hasExchange hExV _), this,
                  rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExSC _), hP.2]
              rw [hV_rkU, hrkPV] at hadd
              have hadd' : (3 : Cardinal.{u}) + 1 = 3 + relRank PV Set.univ := by
                rw [← hadd]; norm_num
              exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
            rcases hPV_hyp.2.2.2 _ hB_V_flat hsub1 (Set.subset_univ _) with h | h
            · exact h.symm
            · exact absurd h hB_V_ne
          have hPap_VP : IsPappian (Set.univ \ PV : Set V) := by
            let VX : Set X := Sum.inl ⁻¹' V
            have hVX_flat : IsFlat VX := isFlat_preimage_inl_of_isFlat hCR.1 hV_flat
            let eVX : LinerEquiv (Set.univ \ PV : Set V) VX :=
              { toFun := fun q => match h : q.1.1 with
                  | Sum.inl u => ⟨u, by change Sum.inl u ∈ V; rw [← h]; exact q.1.2⟩
                  | Sum.inr d =>
                    absurd ((Set.ext_iff.mp hPV_eq_B q.1).mpr ⟨d, h.symm⟩) q.2.2
                invFun := fun u => ⟨⟨Sum.inl u.1, u.2⟩, trivial, fun h => by
                  obtain ⟨d, hd⟩ := (Set.ext_iff.mp hPV_eq_B ⟨Sum.inl u.1, u.2⟩).mp h
                  exact Sum.inl_ne_inr hd.symm⟩
                left_inv := fun ⟨⟨p, hpV⟩, hp⟩ => by
                  cases p with
                  | inl u => rfl
                  | inr d =>
                    exact absurd ((Set.ext_iff.mp hPV_eq_B ⟨Sum.inr d, hpV⟩).mpr ⟨d, rfl⟩) hp.2
                right_inv := fun _ => rfl
                map_L_iff := fun {p₁ p₂ p₃} => by
                  rcases p₁ with ⟨⟨p₁, hp₁V⟩, hp₁⟩
                  rcases p₂ with ⟨⟨p₂, hp₂V⟩, hp₂⟩
                  rcases p₃ with ⟨⟨p₃, hp₃V⟩, hp₃⟩
                  cases p₁ with
                  | inr d =>
                    exact absurd ((Set.ext_iff.mp hPV_eq_B ⟨Sum.inr d, hp₁V⟩).mpr ⟨d, rfl⟩) hp₁.2
                  | inl u₁ =>
                    cases p₂ with
                    | inr d =>
                      exact absurd ((Set.ext_iff.mp hPV_eq_B ⟨Sum.inr d, hp₂V⟩).mpr ⟨d, rfl⟩) hp₂.2
                    | inl u₂ =>
                      cases p₃ with
                      | inr d =>
                      exact absurd ((Set.ext_iff.mp hPV_eq_B ⟨Sum.inr d, hp₃V⟩).mpr ⟨d, rfl⟩) hp₃.2
                      | inl u₃ => exact Iff.rfl }
            exact eVX.isPappian_iff.mpr (hPap.subliner_of_isFlat hVX_flat)
          -- Maximal independent set M = {x, y, o, v₀} in V
          let xV : V := ⟨x, hPV hxP⟩
          let yV : V := ⟨y, hPV hyP⟩
          let oV : V := ⟨o, hPV (hLP hoL)⟩
          let vV : V := ⟨Sum.inl v₀, hv₀V⟩
          let M : Set V := {xV, yV, oV, vV}
          have hxyV : xV ≠ yV := fun h => hxy (congrArg Subtype.val h)
          have hxoV : xV ≠ oV := fun h => hnot_xy o (by simp) (by
            have h' : x = o := congrArg Subtype.val h; rw [← h']; exact refl_left x y)
          have hyoV : yV ≠ oV := fun h => hnot_xy o (by simp) (by
            have h' : y = o := congrArg Subtype.val h; rw [← h']; exact refl_right x y)
          have hxvV : xV ≠ vV := fun h => hv₀_not_P (by
            have h' : x = Sum.inl v₀ := congrArg Subtype.val h; rw [← h']; exact hxP)
          have hyvV : yV ≠ vV := fun h => hv₀_not_P (by
            have h' : y = Sum.inl v₀ := congrArg Subtype.val h; rw [← h']; exact hyP)
          have hovV : oV ≠ vV := fun h => hv₀_not_P (by
            have h' : o = Sum.inl v₀ := congrArg Subtype.val h; rw [← h']; exact hLP hoL)
          have hM_ind : IsIndependent M := by
            have hRkV := (isRanked_and_hasExchange_of_isProjective hV_proj).1
            have hExV := (isRanked_and_hasExchange_of_isProjective hV_proj).2
            have h1 : IsRelIndependent (∅ : Set V) ({xV, yV} : Set V) := by
              rintro u (rfl | rfl)
              · rw [Set.empty_union, Set.pair_sdiff_left hxyV, flatHull_singleton]; exact hxyV
              · rw [Set.empty_union, Set.pair_sdiff_right hxyV, flatHull_singleton]; exact hxyV.symm
            have h2 : IsRelIndependent (∅ : Set V) (insert oV {xV, yV}) := by
              apply isRelIndependent_insert h1 (hRkV.isKRanked _)
              rw [Set.empty_union, flatHull_pair]
              exact hnot_xy o (by simp)
            have h3 : IsRelIndependent (∅ : Set V) (insert vV (insert oV {xV, yV})) := by
              apply isRelIndependent_insert h2 (hRkV.isKRanked _)
              rw [Set.empty_union]
              intro hv_in
              have hsubP' : flatHull (insert oV ({xV, yV} : Set V)) ⊆ PV :=
                flatHull_minimal (isFlat_preimage_of_isFlat hP.1) (by
                  rintro u (rfl | rfl | rfl)
                  · exact hLP hoL
                  · exact hxP
                  · exact hyP)
              exact hv₀_not_P (hsubP' hv_in)
            rw [isIndependent_iff_relIndependent_empty]
            convert h3 using 1; ext u; simp only [M, Set.mem_insert_iff,
              Set.mem_singleton_iff]; tauto
          have hM_max : IsMaximalRelIndependent ∅ (Set.univ : Set V) M := by
            refine ⟨Set.subset_univ _, (isIndependent_iff_relIndependent_empty M).mp hM_ind, ?_⟩
            intro J hMJ _ hJind
            by_contra hne
            have hlt : M ⊂ J := ssubset_iff_subset_ne.mpr ⟨hMJ, hne⟩
            obtain ⟨w, hwJ, hwM⟩ := Set.exists_of_ssubset hlt
            have hM4 : #M = 4 := mk_quad_eq_four hxyV hxoV hxvV hyoV hyvV hovV
            have h5le : (5 : Cardinal.{u}) ≤ #J := by
              have hsub : insert w M ⊆ J := Set.insert_subset hwJ hMJ
              have hmk : #(insert w M : Set V) = 5 := by
                rw [Cardinal.mk_insert hwM, hM4]; norm_num
              rw [← hmk]; exact Cardinal.mk_le_mk_of_subset hsub
            obtain ⟨K, hJK, hKmax⟩ :=
              exists_maximal_relIndependent ∅ Set.univ (Set.subset_univ J) hJind
            have hK4 : #K = 4 := by
              rw [mk_eq_rank_of_isMaximalIndependent
                (hasKExchange_of_hasExchange (isRanked_and_hasExchange_of_isProjective hV_proj).2 _)
                hKmax, hV_rkU]
            exact absurd (le_trans h5le (le_trans (Cardinal.mk_le_mk_of_subset hJK) (le_of_eq hK4)))
              (by norm_num)
          -- Automorphism Ψ of V swapping oV and vV, fixing xV and yV
          classical
          let swapFun : M → M := fun q =>
            if q.1 = oV then ⟨vV, by simp [M]⟩
            else if q.1 = vV then ⟨oV, by simp [M]⟩
            else q
          have hswap_invol : Function.Involutive swapFun := fun q => by
            dsimp only [swapFun]
            by_cases h1 : q.1 = oV
            · simp only [h1, ↓reduceIte, hovV.symm]
              exact Subtype.ext h1.symm
            · by_cases h2 : q.1 = vV
              · simp only [h2, ↓reduceIte, hovV.symm]
                exact Subtype.ext h2.symm
              · simp only [h1, h2, ↓reduceIte]
          obtain ⟨Ψ, hΨ⟩ := exists_aut_of_maximalIndependent_equiv hV_3 hV_proj
            (by rw [hV_rkU]; norm_num) hV_des hM_max hM_max hswap_invol.toPerm
          have hΨx : Ψ xV = xV := by
            have := hΨ ⟨xV, by simp [M]⟩
            simpa [swapFun, hxoV, hxvV] using this
          have hΨy : Ψ yV = yV := by
            have := hΨ ⟨yV, by simp [M]⟩
            simpa [swapFun, hyoV, hyvV] using this
          have hΨo : Ψ oV = vV := by
            have := hΨ ⟨oV, by simp [M]⟩
            simpa [swapFun] using this
          have hΨ_xy : Ψ '' line xV yV = line xV yV := by
            rw [Ψ.image_line, hΨx, hΨy]
          have hΨP_inter : Ψ '' PV ∩ PV = line xV yV := by
            apply Set.Subset.antisymm
            · have hxy_PV : line xV yV ⊆ PV := fun _ hq => hP.1 x hxP y hyP hq
              have hsub1 : line xV yV ⊆ Ψ '' PV ∩ PV :=
                Set.subset_inter (hΨ_xy ▸ Set.image_mono hxy_PV) hxy_PV
              have hfl : IsFlat (Ψ '' PV ∩ PV) := fun u hu w hw r hr =>
                ⟨((Ψ.isFlat_image_iff PV).mpr (isFlat_preimage_of_isFlat hP.1)) u hu.1 w hw.1 hr,
                  (isFlat_preimage_of_isFlat hP.1) u hu.2 w hw.2 hr⟩
              have hne : Ψ '' PV ∩ PV ≠ Ψ '' PV := fun h => by
                have hv_in : vV ∈ Ψ '' PV := hΨo ▸ ⟨oV, hLP hoL, rfl⟩
                exact hv₀_not_P ((h ▸ hv_in).2)
              have hRkV := (isRanked_and_hasExchange_of_isProjective hV_proj).1
              have hExV := (isRanked_and_hasExchange_of_isProjective hV_proj).2
              have hrkΨP : rank (Ψ '' PV) = 3 := by
                rw [Ψ.rank_image]
                have ePV : LinerEquiv P PV :=
                  { toFun := fun p => ⟨⟨p.1, hPV p.2⟩, p.2⟩
                    invFun := fun p => ⟨p.1.1, p.2⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl
                    map_L_iff := fun {_ _ _} => Iff.rfl }
                have := ePV.rank_image Set.univ
                rw [Set.image_univ, ePV.surjective.range_eq] at this
                rw [← rank_univ_subliner_of_isFlat (isFlat_preimage_of_isFlat hP.1)
                  (hasKExchange_of_hasExchange hExV _), this,
                  rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExSC _), hP.2]
              have hlt3 : rank (Ψ '' PV ∩ PV) < 3 := by
                apply lt_of_le_of_ne (hrkΨP ▸ rank_mono Set.inter_subset_left)
                intro heq
                exact hne (hRkV.isKRanked 3 _ _ hfl
                  ((Ψ.isFlat_image_iff PV).mpr (isFlat_preimage_of_isFlat hP.1))
                  Set.inter_subset_left (heq.trans hrkΨP.symm) (by rw [heq]; norm_num)
                  (le_of_eq heq))
              have hrk2 : rank (Ψ '' PV ∩ PV) = 2 := by
                have hge2 : (2 : Cardinal.{u}) ≤ rank (Ψ '' PV ∩ PV) := by
                  rw [← ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨xV, yV, hxyV, rfl⟩).2]
                  exact rank_mono hsub1
                exact cardinal_eq_nat_of_le_of_lt hge2 (by simpa using hlt3)
              exact (hRkV.isKRanked 3 _ _ (isFlat_line xV yV) hfl hsub1
                (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨xV, yV, hxyV, rfl⟩).2.trans hrk2.symm)
                (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨xV, yV, hxyV, rfl⟩).2]; norm_num)
                (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
                  ⟨xV, yV, hxyV, rfl⟩).2]; norm_num)).symm.subset
            · have hxy_PV : line xV yV ⊆ PV := fun _ hq => hP.1 x hxP y hyP hq
              exact Set.subset_inter (hΨ_xy ▸ Set.image_mono hxy_PV) hxy_PV
          exact hcontra_of_map hV_flat hPV (Set.univ \ PV) hPap_VP Ψ
            (fun p hp => ⟨trivial, fun hpPV => by
              have hmem : Ψ ⟨p.1, hPV p.2⟩ ∈ Ψ '' PV ∩ PV := ⟨⟨⟨p.1, hPV p.2⟩, p.2, rfl⟩, hpPV⟩
              rw [hΨP_inter, ← hΨ_xy] at hmem
              obtain ⟨q, hq, hqp⟩ := hmem
              exact hp (congrArg Subtype.val (Ψ.injective hqp) ▸ hq)⟩)
            (fun p hp hnot => hnot.2 (by
              have hmem : Ψ ⟨p.1, hPV p.2⟩ ∈ line xV yV := hΨ_xy ▸ ⟨⟨p.1, hPV p.2⟩, hp, rfl⟩
              exact (hΨP_inter ▸ hmem).2))
      -- Main proof of IsPappian (SpreadCompletion X)
      intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      dsimp only
      by_contra hnot
      push Not at hnot
      let P : Set (SpreadCompletion X) := flatHull (L ∪ L')
      have hP : IsPlane P := hconc.isPlane_flatHull_union
      have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
      have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
      have hsubP : ∀ {u v : SpreadCompletion X}, u ∈ P → v ∈ P → line u v ⊆ P :=
        fun hu hv => hP.1 _ hu _ hv
      have hcross_ne : ∀ {u v u' v' : SpreadCompletion X}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
          u' ∈ L' \ L → v' ∈ L' \ L → line u v' ≠ line u' v := by
        intro u v u' v' hu hv huv hu' _ heq
        have hLeq : line u' v = L := by
          rw [← hconc.1.line_eq hu.1 hv.1 huv]
          exact (line_eq_of_mem (heq ▸ refl_left u v') (refl_right u' v) huv).symm
        exact hu'.2 (hLeq ▸ refl_left u' v)
      obtain ⟨x, hx⟩ := projective_inter_unique_of_subset_plane hProjSC hP
        ⟨a, b', fun h => ha.2 (h ▸ hb'.1), rfl⟩ ⟨a', b, fun h => ha'.2 (h ▸ hb.1), rfl⟩
        (hsubP (hLP ha.1) (hL'P hb'.1)) (hsubP (hL'P ha'.1) (hLP hb.1))
        (hcross_ne ha hb hab ha' hb')
      obtain ⟨y, hy⟩ := projective_inter_unique_of_subset_plane hProjSC hP
        ⟨b, c', fun h => hb.2 (h ▸ hc'.1), rfl⟩ ⟨b', c, fun h => hb'.2 (h ▸ hc.1), rfl⟩
        (hsubP (hLP hb.1) (hL'P hc'.1)) (hsubP (hL'P hb'.1) (hLP hc.1))
        (hcross_ne hb hc hbc hb' hc')
      obtain ⟨z, hz⟩ := projective_inter_unique_of_subset_plane hProjSC hP
        ⟨a, c', fun h => ha.2 (h ▸ hc'.1), rfl⟩ ⟨a', c, fun h => ha'.2 (h ▸ hc.1), rfl⟩
        (hsubP (hLP ha.1) (hL'P hc'.1)) (hsubP (hL'P ha'.1) (hLP hc.1))
        (hcross_ne ha hc hac ha' hc')
      have hx_mem : x ∈ line a b' ∩ line a' b := hx ▸ Set.mem_singleton x
      have hy_mem : y ∈ line b c' ∩ line b' c := hy ▸ Set.mem_singleton y
      have hz_mem : z ∈ line a c' ∩ line a' c := hz ▸ Set.mem_singleton z
      have hxy : x ≠ y := by
        rintro rfl
        have hxb : x ≠ b := fun h => hb'.2 ((by rw [← hconc.1.line_eq ha.1 hb.1 hab]; exact
          (line_eq_of_mem (refl_left a b') (h ▸ hx_mem.1) hab).symm : line a b' = L) ▸
          refl_right a b')
        have h1 : line a' b = line b c' :=
          (line_eq_of_mem hx_mem.2 (refl_right a' b) hxb).symm.trans
            (line_eq_of_mem hy_mem.1 (refl_left b c') hxb)
        exact hb.2 ((by rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']; exact
          (line_eq_of_mem (refl_left a' b) (h1 ▸ refl_right b c') ha'c').symm :
            line a' b = L') ▸ refl_right a' b)
      have hxz : x ≠ z := by
        rintro rfl
        have hxa : x ≠ a := fun h => ha'.2 ((by rw [← hconc.1.line_eq ha.1 hb.1 hab]; exact
          (line_eq_of_mem (h ▸ hx_mem.2) (refl_right a' b) hab).symm : line a' b = L) ▸
          refl_left a' b)
        have h1 : line a b' = line a c' :=
          (line_eq_of_mem (refl_left a b') hx_mem.1 hxa.symm).symm.trans
            (line_eq_of_mem (refl_left a c') hz_mem.1 hxa.symm)
        exact ha.2 ((by rw [← hconc.2.1.line_eq hb'.1 hc'.1 hb'c']; exact
          (line_eq_of_mem (refl_right a b') (h1 ▸ refl_right a c') hb'c').symm :
            line a b' = L') ▸ refl_left a b')
      have hz_not : z ∉ line x y := by
        intro hcol
        apply hnot.2
        have hT_eq : (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
            (line b c' ∩ line b' c) = {x, y, z} := by
          rw [hx, hy, hz]; ext w; simp only [Set.mem_union, Set.mem_singleton_iff,
            Set.mem_insert_iff]; tauto
        rw [hT_eq]
        have hfh : flatHull ({x, y, z} : Set (SpreadCompletion X)) = line x y :=
          Set.Subset.antisymm
            (flatHull_minimal (isFlat_line x y) (by
              rintro w (rfl | rfl | rfl)
              · exact refl_left w y
              · exact refl_right x w
              · exact hcol))
            (isFlat_flatHull _ x (subset_flatHull _ (by simp)) y (subset_flatHull _ (by simp)))
        rw [← rank_flatHull, hfh]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2
      obtain ⟨o, ⟨hoL, hoL'⟩, ho_uniq⟩ := hconc.2.2
      by_cases ho1 : o ∉ line x y
      · exact hcore L L' hconc a b c a' b' c' x y z ha hb hc hab hac hbc ha' hb' hc'
          ha'b' ha'c' hb'c' hx_mem hy_mem hz_mem hxy hz_not
          (fun o' ho' => (ho_uniq o' ho').symm ▸ ho1)
      · push Not at ho1
        have ho2 : o ∉ line x z := by
          intro ho2
          by_cases hox : o = x
          · exact hb'.2 ((by rw [← hconc.1.line_eq hoL ha.1
            (by intro h; subst h; exact ha.2 hoL')]; exact
              (line_eq_of_mem (hox ▸ hx_mem.1) (refl_left a b')
                (fun (h : o = a) => ha.2 (h ▸ hoL'))).symm : line a b' = L) ▸ refl_right a b')
          · have h1 : line x y = line x z :=
              (line_eq_of_mem (refl_left x y) ho1 (Ne.symm hox)).symm.trans
                (line_eq_of_mem (refl_left x z) ho2 (Ne.symm hox))
            exact hz_not (h1 ▸ refl_right x z)
        have hy_not : y ∉ line x z := fun h => hz_not (mem_line_right_of_mem h hxy)
        exact hcore L L' hconc b a c b' a' c' x z y hb ha hc hab.symm hbc hac
          hb' ha' hc' ha'b'.symm hb'c' ha'c'
          ⟨line_comm a' b ▸ hx_mem.2, line_comm a b' ▸ hx_mem.1⟩ hz_mem hy_mem hxz hy_not
          (fun o' ho' => (ho_uniq o' ho').symm ▸ ho2)
  · intro hPapSC
    exact (equivSpreadSdiffBoundary hCR.1).isPappian_iff.mpr
      (isPappian_sdiff_of_isProjective hProjSC hPapSC hBflat)

end Section21_7_Part1

section Section21_6

variable {X : Type u} [Liner X]

/-- **Theorem 21.6.1 (`←` direction, unconditional).** Every finite Desarguesian proaffine
regular liner is Pappian. -/
theorem isPappian_of_finite_isDesarguesian_isProaffine_isRegular [Finite X]
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) : IsPappian X := by
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  have hProcl : IsProclus X :=
    isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)
  rw [isPappian_iff_spreadCompletion_of_isCompletelyRegular hCR]
  let := spreadCompletionLiner hCR.1
  have hProjSC : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
  have hDesSC : IsDesarguesian (SpreadCompletion X) := isDesarguesian_spreadCompletion hDes hCR
  rw [isPappian_iff_forall_fourLong_plane_of_isProjective hProjSC]
  intro P hP h4P
  have hExSC := (isRanked_and_hasExchange_of_isProjective hProjSC).2
  have hP_plane : IsPlaneLiner P := by
    rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExSC _), hP.2]
  have hP_proj : IsProjective P := hProjSC.subliner hP.1
  have hP_3 : IsLong P 3 := fun L hL => le_trans (by norm_num) (h4P L hL)
  have hP_des : IsDesarguesian P :=
    (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
      (isProclus_of_isKHypoparallel_zero
        (isKHypoparallel_zero_iff_isKParallel_zero.mpr
          (isKParallel_zero_iff_isProjective.mpr hProjSC)))).mp hDesSC P hP hP_3
  -- Pick a line H in P; A := P \ H is a finite Desarguesian affine plane, hence Pappian!
  obtain ⟨H, hH_line, _, _⟩ := exists_line_and_point_not_mem_of_isPlane ⟨isFlat_univ, hP_plane⟩
  have hH_hyp : IsHyperplane H Set.univ := by
    have hRkP := (isRanked_and_hasExchange_of_isProjective hP_proj).1
    have hExP := (isRanked_and_hasExchange_of_isProjective hP_proj).2
    rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_of_isLine hH_line) (Set.subset_univ _)
      (hRkP.isKRanked _)]
    have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ H))
      (hasKExchange_of_hasExchange hExP _)
    rw [hP_plane, ((isLine_iff_isFlat_and_rank_eq_two H).mp hH_line).2] at hadd
    have hadd' : (2 : Cardinal.{u}) + 1 = 2 + relRank H Set.univ := by rw [← hadd]; norm_num
    exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
  let A : Set P := Set.univ \ H
  have hA_aff_reg := isAffine_and_isRegular_sdiff_of_isHyperplane hP_proj hH_hyp
  have hA_des : IsDesarguesian A := isDesarguesian_sdiff_of_isProjective hP_proj hP_des hH_hyp.1
  have hA_LF : LineFinite A := by
    -- SpreadCompletion X is finite because Boundary X injects into Set (Set X)
    have : Finite (Boundary X) := Subtype.finite
    have : Finite (SpreadCompletion X) := inferInstance
    have : Finite P := Subtype.finite
    have : Finite A := Subtype.finite
    intro L _; exact Set.toFinite L
  have hA_pap : IsPappian A :=
    (isPappian_iff_isDesarguesian_of_lineFinite_isAffine hA_aff_reg.1 hA_LF).mpr hA_des
  have hA_CR : IsCompletelyRegular A :=
    isCompletelyRegular_of_isAffine_of_isRegular hA_aff_reg.1 hA_aff_reg.2
  have hA_3 : IsLong A 3 := by
    rintro L ⟨u, v, huv, rfl⟩
    have h4uv : (4 : Cardinal.{u}) ≤ #(line u.1 v.1) :=
      h4P _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
    have hsub : (line u.1 v.1 ∩ H).Subsingleton :=
      inter_subsingleton_of_isProflat (isProflat_of_isFlat hH_hyp.1) u.2.2 v.2.2
    have hcov : line u.1 v.1 ⊆ Subtype.val '' (line u v : Set A) ∪ (line u.1 v.1 ∩ H) := by
      intro w hw
      by_cases hwH : w ∈ H
      · exact Or.inr ⟨hw, hwH⟩
      · exact Or.inl ⟨⟨w, trivial, hwH⟩, hw, rfl⟩
    have hle : (4 : Cardinal.{u}) ≤ #(line u v : Set A) + 1 := by
      calc (4 : Cardinal.{u}) ≤ #(line u.1 v.1) := h4uv
        _ ≤ #(Subtype.val '' (line u v : Set A) ∪ (line u.1 v.1 ∩ H) : Set P) :=
            Cardinal.mk_le_mk_of_subset hcov
        _ ≤ #(Subtype.val '' (line u v : Set A)) + #((line u.1 v.1 ∩ H : Set P)) :=
            Cardinal.mk_union_le _ _
        _ ≤ #(line u v : Set A) + 1 := by
            rw [Cardinal.mk_image_eq Subtype.val_injective]
            exact add_le_add le_rfl (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
    by_contra hlt3
    push Not at hlt3
    have hle2 : #(line u v : Set A) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt3)
    exact absurd (le_trans hle (add_le_add hle2 le_rfl)) (by norm_num)
  have hPC_A : IsProjectiveCompletion A := by
    have hss : Set.univ \ A = H := by ext q; simp [A]
    refine ⟨⟨hP_3, ?_⟩, hP_proj, ?_⟩
    · rw [hss, flatHull_eq_self hH_hyp.1]; exact hH_hyp.2.2.1.ne
    · intro _; rw [hss]; obtain ⟨u, hu, _⟩ := hH_line.exists_two_ne; exact ⟨u, hu⟩
  obtain ⟨F, _, _⟩ := existsUnique_linerEquiv_spreadCompletion hA_CR hA_3 hPC_A
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_L_iff := fun {_ _ _} => Iff.rfl }
  let := spreadCompletionLiner hA_CR.1
  exact F.isPappian_iff.mpr
    ((isPappian_iff_spreadCompletion_of_isCompletelyRegular hA_CR).mp hA_pap)

/-- **Theorem 21.6.1.** A finite proaffine regular liner `X` having no 10-point plane is Pappian
if and only if it is Desarguesian. -/
theorem isPappian_iff_isDesarguesian_of_finite_isProaffine_isRegular [Finite X]
    (hPA : IsProaffine X) (hReg : IsRegular X)
    (hnot10 : ∀ P : Set X, IsPlane P → #P ≠ 10) : IsPappian X ↔ IsDesarguesian X :=
  ⟨fun hPap => isDesarguesian_of_isPappian_isProaffine_isRegular hPap hPA hReg hnot10,
    fun hDes => isPappian_of_finite_isDesarguesian_isProaffine_isRegular hDes hPA hReg⟩

end Section21_6

section Section21_7_Part2

variable {X : Type u} [Liner X]

/-- **Corollary 21.7.3 (unconditional).** Any projective completion `Y` of a Pappian liner `S`
is a Pappian projective liner. -/
theorem isPappian_of_isProjectiveCompletion {Y : Type u} [Liner Y] {S : Set Y}
    (hPC : IsProjectiveCompletion S) (hPap : IsPappian S) : IsPappian Y := by
  have hProjY : IsProjective Y := hPC.2.1
  have hY3 : IsLong Y 3 := hPC.1.1
  let idS : LinerEquiv S S :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_L_iff := fun {_ _ _} => Iff.rfl }
  by_cases h4Y : IsLong Y 4
  · by_cases h5Y : IsLong Y 5
    · have hHflat : IsFlat (Set.univ \ S : Set Y) :=
        isFlat_horizon_of_isLong_five_isProjectiveCompletion_isPappian hPC h5Y hPap
      have hS3 : IsLong S 3 := by
        rintro L ⟨u, v, huv, rfl⟩
        have h5uv := h5Y _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
        have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hHflat)
          (fun h => h.2 u.2) (fun h => h.2 v.2)
        have hcov : line u.1 v.1 ⊆ Subtype.val '' (line u v : Set S) ∪
            (line u.1 v.1 ∩ (Set.univ \ S)) := by
          intro w hw
          by_cases hwS : w ∈ S
          · exact Or.inl ⟨⟨w, hwS⟩, hw, rfl⟩
          · exact Or.inr ⟨hw, trivial, hwS⟩
        have hle : (5 : Cardinal.{u}) ≤ #(line u v : Set S) + 1 := by
          calc (5 : Cardinal.{u}) ≤ #(line u.1 v.1) := h5uv
            _ ≤ #(Subtype.val '' (line u v : Set S) ∪ (line u.1 v.1 ∩ (Set.univ \ S)) : Set Y) :=
                Cardinal.mk_le_mk_of_subset hcov
            _ ≤ #(Subtype.val '' (line u v : Set S)) + #((line u.1 v.1 ∩ (Set.univ \ S) : Set Y)) :=
                Cardinal.mk_union_le _ _
            _ ≤ #(line u v : Set S) + 1 := by
                rw [Cardinal.mk_image_eq Subtype.val_injective]
                exact add_le_add le_rfl (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
        by_contra hlt3; push Not at hlt3
        have hle2 : #(line u v : Set S) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt3)
        exact absurd (le_trans hle (add_le_add hle2 le_rfl)) (by norm_num)
      have hRegS : IsRegular S := (flat_horizon_props hPC hS3 hHflat).2.1
      have hCRS : IsCompletelyRegular S := by
        by_cases hProjS : IsProjective S
        · have h3rkS := (isRanked_and_hasExchange_of_isProjective hProjS).1.isKRanked 3
          by_cases hrk2 : rank (Set.univ : Set S) = 2
          · exact isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three
              (isProaffine_of_isProjective hProjS) hRegS (by rw [hrk2]; norm_num)
          · have : IsEmpty (Boundary S) :=
              isEmpty_boundary_of_isProjective_of_rank_ne_two hProjS hrk2
            let := spreadCompletionLiner h3rkS
            exact ⟨h3rkS,
              (regularity_invariance (spreadCompletionEquivSelfOfIsEmpty h3rkS) 0).2.1.mp
              (isStronglyRegular_of_isProjective hProjS)⟩
        · apply ((isCompletelyRegular_tfae hProjS).out 3 1).mp
          exact ⟨hRegS, Y, inferInstance, S, ⟨idS⟩, hPC, hHflat⟩
      obtain ⟨F, _, _⟩ := existsUnique_linerEquiv_spreadCompletion hCRS hS3 hPC idS
      let := spreadCompletionLiner hCRS.1
      exact F.isPappian_iff.mpr
        ((isPappian_iff_spreadCompletion_of_isCompletelyRegular hCRS).mp hPap)
    · -- Y is 4-long but not 5-long: every 4-long plane P in Y has projective order 3,
      -- hence is finite Desarguesian and therefore Pappian!
      rw [isPappian_iff_forall_fourLong_plane_of_isProjective hProjY]
      intro P hP h4P
      obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hY3 hProjY
      have hμ4 : μ = 4 := by
        obtain ⟨L₀, hL₀, _, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
        have hge4 : (4 : Cardinal.{u}) ≤ μ := hbal.mk_line hL₀ ▸ h4Y L₀ hL₀
        have hlt5 : μ < 5 := by
          by_contra hge; push Not at hge
          exact h5Y fun L hL => hbal.mk_line hL ▸ hge
        exact cardinal_eq_nat_of_le_of_lt hge4 (by simpa using hlt5)
      have hExY := (isRanked_and_hasExchange_of_isProjective hProjY).2
      have hP_plane : IsPlaneLiner P := by
        rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExY _),
          hP.2]
      have hP_proj : IsProjective P := hProjY.subliner hP.1
      have hP_ord : HasProjectiveOrder P 3 :=
        ⟨hP_proj, by simpa [hμ4] using hbal.subliner_two hP.1⟩
      have hP13 : #P = 13 := by
        have h := (mk_eq_geom_sum_of_hasProjectiveOrder hP_ord hP_plane).1
        norm_num [Finset.sum_range_succ] at h
        exact h
      have : Finite P := Cardinal.lt_aleph0_iff_finite.mp (by rw [hP13]; norm_num)
      -- Remove any line H from P to get an affine plane of order 3, which is Desarguesian
      obtain ⟨H, hH_line, _, _⟩ := exists_line_and_point_not_mem_of_isPlane ⟨isFlat_univ, hP_plane⟩
      have hH_hyp : IsHyperplane H Set.univ := by
        have hRkP := (isRanked_and_hasExchange_of_isProjective hP_proj).1
        have hExP := (isRanked_and_hasExchange_of_isProjective hP_proj).2
        rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_of_isLine hH_line)
          (Set.subset_univ _) (hRkP.isKRanked _)]
        have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ H))
          (hasKExchange_of_hasExchange hExP _)
        rw [hP_plane, ((isLine_iff_isFlat_and_rank_eq_two H).mp hH_line).2] at hadd
        have hadd' : (2 : Cardinal.{u}) + 1 = 2 + relRank H Set.univ := by rw [← hadd]; norm_num
        exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
      have hAffA : IsAffine (Set.univ \ H : Set P) :=
        (isAffine_and_isRegular_sdiff_of_isHyperplane hP_proj hH_hyp).1
      have hle3 : ∀ L : Set (Set.univ \ H : Set P), IsLine L → #L ≤ 3 := by
        rintro L ⟨u, v, huv, rfl⟩
        have hsub : (line u.1 v.1 ∩ H).Nonempty :=
          line_inter_hyperplane_nonempty hP_proj
          ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩ hH_hyp
        obtain ⟨q, hq1, hq2⟩ := hsub
        have himg : Subtype.val '' (line u v : Set (Set.univ \ H : Set P)) ⊆
          line u.1 v.1 \ {q} := by
          rintro _ ⟨w, hw, rfl⟩; exact ⟨hw, fun h => w.2.2 (h ▸ hq2)⟩
        rw [← Cardinal.mk_image_eq Subtype.val_injective]
        calc #(Subtype.val '' (line u v : Set (Set.univ \ H : Set P))) ≤
              #(line u.1 v.1 \ {q} : Set P) := Cardinal.mk_le_mk_of_subset himg
          _ = cardSubOne #(line u.1 v.1) := mk_sdiff_singleton_eq_sub_one hq1
          _ = 3 := by
              rw [(hbal.subliner_two hP.1).mk_line_pair (Subtype.val_injective.ne huv), hμ4,
                show (4 : Cardinal.{u}) = ((4 : ℕ) : Cardinal.{u}) by norm_num, cardSubOne_nat]
              norm_num
      have hDesA : IsDesarguesian (Set.univ \ H : Set P) :=
        isDesarguesian_of_isAffine_mk_line_le_three hAffA hle3
      obtain ⟨p₀, _, _⟩ := hH_line.exists_two_ne
      have : Nonempty P := ⟨p₀⟩
      have hP_des : IsDesarguesian P := by
        apply ((isDesarguesian_projective_threeLong_tfae hP_proj
          (fun L hL => le_trans (by norm_num) (h4P L hL))).out 4 1).mp
        exact ⟨H, hH_hyp, hDesA⟩
      exact isPappian_of_finite_isDesarguesian_isProaffine_isRegular hP_des
        (isProaffine_of_isProjective hP_proj)
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hP_proj))
  · -- ¬ IsLong Y 4: since Y is 3-long and 2-balanced, every line has 3 points, so vacuously Pappian
    obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hY3 hProjY
    intro L L' hconc a b c _ _ _ ha hb hc hab hac hbc _ _ _ _ _ _
    exfalso
    obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
    have h4L : (4 : Cardinal.{u}) ≤ #L := by
      have hsub : ({o, a, b, c} : Set Y) ⊆ L := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact hoL
        · exact ha.1
        · exact hb.1
        · exact hc.1
      rw [← mk_quad_eq_four (fun (h : o = a) => ha.2 (h ▸ hoL'))
        (fun (h : o = b) => hb.2 (h ▸ hoL'))
        (fun (h : o = c) => hc.2 (h ▸ hoL')) hab hac hbc]
      exact Cardinal.mk_le_mk_of_subset hsub
    exact h4Y fun M hM => by rw [hbal.mk_line hM, ← hbal.mk_line hconc.1]; exact h4L

/-- **Corollary 21.7.4 (with `#X ≠ 10`).** A liner `X` with `#X ≠ 10` is completely Pappian if
and only if it is Pappian, proaffine, and regular. -/
theorem isCompletely_isPappian_iff (hnot10 : #X ≠ 10) :
    IsCompletely IsPappian X ↔ IsPappian X ∧ IsProaffine X ∧ IsRegular X := by
  constructor
  · rintro ⟨hCR, hPapSC⟩
    exact ⟨(isPappian_iff_spreadCompletion_of_isCompletelyRegular hCR).mpr hPapSC,
      isProaffine_of_isProclus
        (isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)),
      isRegular_of_isCompletelyRegular hCR⟩
  · rintro ⟨hPap, hPA, hReg⟩
    have hCR := isCompletelyRegular_of_isPappian_isProaffine_isRegular hPap hPA hReg hnot10
    exact ⟨hCR, (isPappian_iff_spreadCompletion_of_isCompletelyRegular hCR).mp hPap⟩

/-- **Corollary 21.7.5.** The property of being Pappian is a complete property of liners. -/
theorem isCompleteProperty_isPappian : IsCompleteProperty IsPappian :=
  fun _ _ hCR => isPappian_iff_spreadCompletion_of_isCompletelyRegular hCR

/-- **Theorem 21.7.6 (Part 1).** For any projective liner `X`, being Pappian is equivalent to
`X \ H` being Pappian for every flat `H`, and to `X \ H` being Pappian for every hyperplane `H`. -/
theorem isPappian_projective_tfae (hProj : IsProjective X) :
    List.TFAE [
      IsPappian X,
      ∀ H : Set X, IsFlat H → IsPappian ((Set.univ \ H : Set X)),
      ∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsPappian ((Set.univ \ H : Set X))
    ] := by
  tfae_have 1 → 2 := fun hPap H hH => isPappian_sdiff_of_isProjective hProj hPap hH
  tfae_have 2 → 3 := fun h H hH => h H hH.1
  tfae_have 3 → 1 := by
    intro hHyp
    rw [isPappian_iff_forall_fourLong_plane_of_isProjective hProj]
    intro P hP h4P
    have hRk := (isRanked_and_hasExchange_of_isProjective hProj).1
    have hEx := (isRanked_and_hasExchange_of_isProjective hProj).2
    obtain ⟨L, hL, hLP, a, haP, haL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    obtain ⟨b, hbL, c, hcL, hbc⟩ := hL.exists_two_ne
    have hbc_ind : IsIndependent ({a, b, c} : Set X) := by
      have h1 : IsRelIndependent (∅ : Set X) ({b, c} : Set X) := by
        rintro u (rfl | rfl)
        · rw [Set.empty_union, Set.pair_sdiff_left hbc, flatHull_singleton]; exact hbc
        · rw [Set.empty_union, Set.pair_sdiff_right hbc, flatHull_singleton]; exact hbc.symm
      have h2 := isRelIndependent_insert h1 (hRk.isKRanked _) (x := a)
        (by rw [Set.empty_union, flatHull_pair, hL.line_eq hbL hcL hbc]; exact haL)
      exact (isIndependent_iff_relIndependent_empty _).mpr h2
    obtain ⟨I, hsubI, hImax⟩ := exists_maximal_relIndependent ∅ Set.univ (Set.subset_univ _)
      ((isIndependent_iff_relIndependent_empty _).mp hbc_ind)
    have haI : a ∈ I := hsubI (by simp)
    let H : Set X := flatHull (I \ {a})
    have ha_not_H : a ∉ H := by
      have := hImax.2.1 a haI; rwa [Set.empty_union] at this
    have hH_hyp : IsHyperplane H Set.univ := by
      rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
        (hRk.isKRanked _)]
      have hle1 : relRank H Set.univ ≤ 1 := by
        have hcov : (Set.univ : Set X) ⊆ flatHull (H ∪ {a}) := by
          have h1 := subset_flatHull_union_of_isMaximalRelIndependent
            (hasKExchange_of_hasExchange hEx _) hImax
          rw [Set.empty_union] at h1
          refine Set.Subset.trans h1 (flatHull_minimal (isFlat_flatHull _) fun u hu => ?_)
          by_cases hua : u = a
          · exact subset_flatHull _ (Or.inr hua)
          · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hu, hua⟩))
        calc relRank H Set.univ ≤ #({a} : Set X) := relRank_le_mk_of_subset hcov
          _ = 1 := Cardinal.mk_singleton a
      have hne0 : relRank H Set.univ ≠ 0 := by
        intro h0
        obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H Set.univ
        rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
        have hCe : C = ∅ := Set.isEmpty_coe_sort.mp hCmk
        rw [hCe, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hCsub
        exact ha_not_H (hCsub (Set.mem_univ a))
      exact le_antisymm hle1 (Cardinal.one_le_iff_ne_zero.mpr hne0)
    have hPap_H : IsPappian (Set.univ \ H : Set X) := hHyp H hH_hyp
    let HP : Set P := Subtype.val ⁻¹' H
    have hPap_PH : IsPappian (Set.univ \ HP : Set P) := by
      let e : LinerEquiv (Set.univ \ HP : Set P)
          ((Subtype.val : (Set.univ \ H : Set X) → X) ⁻¹' P) :=
        { toFun := fun q => ⟨⟨q.1.1, trivial, q.2.2⟩, q.1.2⟩
          invFun := fun q => ⟨⟨q.1.1, q.2⟩, trivial, q.1.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := fun {_ _ _} => Iff.rfl }
      exact e.isPappian_iff.mpr (hPap_H.subliner_of_isFlat (isFlat_preimage_of_isFlat hP.1))
    have hPC_P : IsProjectiveCompletion (Set.univ \ HP : Set P) := by
      have hss : Set.univ \ (Set.univ \ HP : Set P) = HP := by ext q; simp
      refine ⟨⟨fun M hM => le_trans (by norm_num) (h4P M hM), ?_⟩, hProj.subliner hP.1, ?_⟩
      · rw [hss, flatHull_eq_self (isFlat_preimage_of_isFlat (isFlat_flatHull _))]
        intro heq
        have : (⟨a, haP⟩ : P) ∈ HP := by
          change (⟨a, haP⟩ : P) ∈ Subtype.val ⁻¹' flatHull (I \ {a})
          rw [heq]
          exact Set.mem_univ _
        exact ha_not_H this
      · intro _
        rw [hss]
        refine ⟨⟨b, hLP hbL⟩, subset_flatHull _ ⟨hsubI (by simp), fun h => haL (h ▸ hbL)⟩⟩
    exact isPappian_of_isProjectiveCompletion hPC_P hPap_PH
  tfae_finish

/-- **Theorem 21.7.6 (Part 2).** For a 3-long nonempty projective liner `X`, conditions (1)–(3)
are also equivalent to `X \ H` being Pappian for some hyperplane `H`, and to `X \ H` being
Pappian for some proper flat `H`. -/
theorem isPappian_projective_threeLong_tfae (hProj : IsProjective X)
    (h3 : IsLong X 3) [Nonempty X] :
    List.TFAE [
      IsPappian X,
      ∀ H : Set X, IsFlat H → IsPappian ((Set.univ \ H : Set X)),
      ∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsPappian ((Set.univ \ H : Set X)),
      ∃ H : Set X, IsHyperplane H (Set.univ : Set X) ∧ IsPappian ((Set.univ \ H : Set X)),
      ∃ H : Set X, IsFlat H ∧ H ≠ Set.univ ∧ IsPappian ((Set.univ \ H : Set X))
    ] := by
  have h123 := isPappian_projective_tfae hProj
  tfae_have 1 → 2 := (h123.out 1 2).mp
  tfae_have 2 → 3 := (h123.out 2 3).mp
  tfae_have 3 → 4 := by
    intro hHyp
    have hRk := (isRanked_and_hasExchange_of_isProjective hProj).1
    have hEx := (isRanked_and_hasExchange_of_isProjective hProj).2
    obtain ⟨a⟩ := ‹Nonempty X›
    obtain ⟨I, haI, hImax⟩ := exists_maximal_relIndependent ∅ Set.univ (Set.subset_univ {a})
      (by intro u hu; rw [Set.mem_singleton_iff.mp hu, Set.sdiff_self, Set.union_empty,
        flatHull_empty]; exact id)
    let H : Set X := flatHull (I \ {a})
    have ha_not_H : a ∉ H := by
      have := hImax.2.1 a (haI rfl); rwa [Set.empty_union] at this
    have hH_hyp : IsHyperplane H Set.univ := by
      rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
        (hRk.isKRanked _)]
      have hle1 : relRank H Set.univ ≤ 1 := by
        have hcov : (Set.univ : Set X) ⊆ flatHull (H ∪ {a}) := by
          have h1 := subset_flatHull_union_of_isMaximalRelIndependent
            (hasKExchange_of_hasExchange hEx _) hImax
          rw [Set.empty_union] at h1
          refine Set.Subset.trans h1 (flatHull_minimal (isFlat_flatHull _) fun u hu => ?_)
          by_cases hua : u = a
          · exact subset_flatHull _ (Or.inr hua)
          · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hu, hua⟩))
        calc relRank H Set.univ ≤ #({a} : Set X) := relRank_le_mk_of_subset hcov
          _ = 1 := Cardinal.mk_singleton a
      have hne0 : relRank H Set.univ ≠ 0 := by
        intro h0
        obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H Set.univ
        rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
        have hCe : C = ∅ := Set.isEmpty_coe_sort.mp hCmk
        rw [hCe, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hCsub
        exact ha_not_H (hCsub (Set.mem_univ a))
      exact le_antisymm hle1 (Cardinal.one_le_iff_ne_zero.mpr hne0)
    exact ⟨H, hH_hyp, hHyp H hH_hyp⟩
  tfae_have 4 → 5 := fun ⟨H, hH, hPap⟩ => ⟨H, hH.1, hH.2.2.1.ne, hPap⟩
  tfae_have 5 → 1 := by
    rintro ⟨H, hH, hHne, hPap⟩
    have hss : Set.univ \ (Set.univ \ H : Set X) = H := by ext q; simp
    by_cases hHempty : H = ∅
    · subst hHempty
      let e : LinerEquiv X (Set.univ \ (∅ : Set X) : Set X) :=
        { toFun := fun x => ⟨x, trivial, id⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := fun {_ _ _} => Iff.rfl }
      exact e.isPappian_iff.mpr hPap
    · have hPC : IsProjectiveCompletion (Set.univ \ H : Set X) :=
        ⟨⟨h3, by rw [hss, flatHull_eq_self hH]; exact hHne⟩, hProj,
          fun _ => by rw [hss]; exact Set.nonempty_iff_ne_empty.mpr hHempty⟩
      exact isPappian_of_isProjectiveCompletion hPC hPap
  tfae_finish

/-- **Corollary 21.7.7 (Part 1).** A projective liner `X` is Pappian if and only if it is
everywhere Pappian. -/
theorem isPappian_iff_isEverywhere_of_isProjective (hProj : IsProjective X) :
    IsPappian X ↔ IsEverywhere IsPappian X :=
  ⟨fun h => ⟨hProj, ((isPappian_projective_tfae hProj).out 1 3).mp h⟩,
    fun h => ((isPappian_projective_tfae hProj).out 3 1).mp h.2⟩

/-- **Corollary 21.7.7 (Part 2).** A 3-long nonempty projective liner `X` is Pappian if and only
if it is somewhere Pappian. -/
theorem isPappian_iff_isSomewhere_of_isProjective (hProj : IsProjective X)
    (h3 : IsLong X 3) [Nonempty X] :
    IsPappian X ↔ IsSomewhere IsPappian X :=
  ⟨fun h => ⟨hProj, ((isPappian_projective_threeLong_tfae hProj h3).out 1 4).mp h⟩,
    fun h => ((isPappian_projective_threeLong_tfae hProj h3).out 4 1).mp h.2⟩

end Section21_7_Part2

end Liner
