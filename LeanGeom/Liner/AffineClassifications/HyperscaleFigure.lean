import LeanGeom.Liner.AffineClassifications.Hyperscale

/-!
# Hyperscale Figure Classification (§33.6: Lemma 33.6.26, Lemma 33.6.28, Theorem 33.6.5)

This file formalizes:
- Lemma 33.6.26 (`hyperscaleFigure_of_mk_eq_two`)
- Claim 33.6.29 (`linePencil_subset_rng_hyperscaleTrace_of_involution`)
- Lemma 33.6.28 (`ostrom_involution_order_nine`, Ostrom 1957, with Claims 33.6.30–33.6.35)
- Theorem 33.6.5 (`hyperscaleFigure_cases`, 7-case classification of `hyperscaleFigure X`)
-/

namespace Liner

open scoped Cardinal

universe u

section Helpers

variable {X : Type u} [Liner X]

/-- In an affine plane, `#(Boundary X) ≥ 4`. -/
lemma four_le_mk_boundary (hAP : IsAffinePlane X) : (4 : Cardinal.{u}) ≤ #(Boundary X) := by
  have hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  obtain ⟨μ, h2⟩ := isKBalanced_two_of_isAffine hAP.isAffine
  rw [mk_boundary_of_isPlaneLiner hAffSp hAP.isPlaneLiner h2]
  obtain ⟨B⟩ := hAP.exists_base
  have h3 : (3 : Cardinal.{u}) ≤ μ := by
    rw [← h2.mk_line B.isLine_vertAxis]
    exact hAP.isLong_three _ B.isLine_vertAxis
  calc (4 : Cardinal.{u}) = 1 + 3 := by norm_num
    _ ≤ 1 + μ := add_le_add le_rfl h3

/-- In an affine plane, there exist 3 distinct directions other than any given direction `d`. -/
lemma exists_three_boundary_ne (hAP : IsAffinePlane X) (d : Boundary X) :
    ∃ d₁ d₂ d₃ : Boundary X,
      d₁ ≠ d ∧ d₂ ≠ d ∧ d₃ ≠ d ∧ d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ := by
  have h4 := four_le_mk_boundary hAP
  have hdiff : (3 : Cardinal.{u}) ≤ #((Set.univ : Set (Boundary X)) \ {d} : Set (Boundary X)) := by
    have hle : #(Boundary X) ≤
        #((Set.univ : Set (Boundary X)) \ {d} : Set (Boundary X)) + #({d} : Set (Boundary X)) := by
      calc #(Boundary X) = #(Set.univ : Set (Boundary X)) := (Cardinal.mk_univ).symm
        _ ≤ #(((Set.univ : Set (Boundary X)) \ {d}) ∪ {d} : Set (Boundary X)) :=
            Cardinal.mk_le_mk_of_subset (fun x _ => by
              by_cases hx : x = d
              · exact Or.inr hx
              · exact Or.inl ⟨trivial, hx⟩)
        _ ≤ _ := Cardinal.mk_union_le _ _
    rw [Cardinal.mk_singleton] at hle
    by_contra hlt
    push Not at hlt
    have hle2 : #((Set.univ : Set (Boundary X)) \ {d} : Set (Boundary X)) ≤ 2 :=
      cardinal_le_nat_of_lt_succ (k := 2) (by simpa using hlt)
    have h43 : (4 : Cardinal.{u}) ≤ 2 + 1 := h4.trans (hle.trans (add_le_add hle2 le_rfl))
    norm_num at h43
  obtain ⟨d₁, hd₁, d₂, hd₂, h12⟩ := exists_pair_ne_of_two_le_mk (le_trans (by norm_num) hdiff)
  obtain ⟨d₃, hd₃, h31, h32⟩ := exists_third_ne_of_two_lt_mk
    (lt_of_lt_of_le (by norm_num) hdiff) d₁ d₂
  exact ⟨d₁, d₂, d₃, hd₁.2, hd₂.2, hd₃.2, h12, h31.symm, h32.symm⟩

/-- Lemma 33.6.26: If `|F_X| = 2`, then `F_X = {(d, d'), (d', d)}` for some distinct `d, d'`. -/
lemma hyperscaleFigure_of_mk_eq_two (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    (h2 : #(hyperscaleFigure X) = 2) :
    ∃ d d' : Boundary X, d ≠ d' ∧ hyperscaleFigure X = {(d, d'), (d', d)} := by
  have hND : ¬ IsDesarguesian X := by
    intro hDes
    have hF := (hyperscaleTrace_and_figure_of_isDesarguesian hAP hDes).2
    obtain ⟨B⟩ := hAP.exists_base
    obtain ⟨d₁, d₂, d₃, _, _, _, h12, h13, h23⟩ :=
      exists_three_boundary_ne hAP (hAP.direction B.isLine_vertAxis)
    have hsub : ({(d₁, d₂), (d₂, d₁), (d₁, d₃)} : Set (Boundary X × Boundary X)) ⊆
        hyperscaleFigure X := by
      intro p hp
      rw [hF]
      rcases hp with rfl | rfl | rfl
      · exact h12
      · exact h12.symm
      · exact h13
    have h3 : (3 : Cardinal.{u}) ≤ #(hyperscaleFigure X) := by
      rw [← mk_triple_eq_three (a := (d₁, d₂)) (b := (d₂, d₁)) (c := (d₁, d₃))
        (fun h => h12 (congrArg Prod.fst h))
        (fun h => h23 (congrArg Prod.snd h))
        (fun h => h12 (congrArg Prod.fst h).symm)]
      exact Cardinal.mk_le_mk_of_subset hsub
    rw [h2] at h3
    norm_num at h3
  have hfun : IsRelFun (hyperscaleFigure X) := by
    by_contra hnot
    obtain ⟨d, hF⟩ := hyperscaleFigure_of_not_isRelFun hAP hSmall hND hnot
    obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, h12, h13, h23⟩ := exists_three_boundary_ne hAP d
    have hsub : ({(d, d₁), (d, d₂), (d, d₃)} : Set (Boundary X × Boundary X)) ⊆
        hyperscaleFigure X := by
      intro p hp
      rw [hF]
      rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, by assumption⟩
    have h3 : (3 : Cardinal.{u}) ≤ #(hyperscaleFigure X) := by
      rw [← mk_triple_eq_three (a := (d, d₁)) (b := (d, d₂)) (c := (d, d₃))
        (fun h => h12 (congrArg Prod.snd h))
        (fun h => h13 (congrArg Prod.snd h))
        (fun h => h23 (congrArg Prod.snd h))]
      exact Cardinal.mk_le_mk_of_subset hsub
    rw [h2] at h3
    norm_num at h3
  have hinj : IsRelFun (relInv (hyperscaleFigure X)) := by
    by_contra hnot
    obtain ⟨d, hF⟩ := hyperscaleFigure_of_not_inv_isRelFun hAP hSmall hND hnot
    obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, h12, h13, h23⟩ := exists_three_boundary_ne hAP d
    have hsub : ({(d₁, d), (d₂, d), (d₃, d)} : Set (Boundary X × Boundary X)) ⊆
        hyperscaleFigure X := by
      intro p hp
      rw [hF]
      rcases hp with rfl | rfl | rfl <;> exact ⟨by assumption, rfl⟩
    have h3 : (3 : Cardinal.{u}) ≤ #(hyperscaleFigure X) := by
      rw [← mk_triple_eq_three (a := (d₁, d)) (b := (d₂, d)) (c := (d₃, d))
        (fun h => h12 (congrArg Prod.fst h))
        (fun h => h13 (congrArg Prod.fst h))
        (fun h => h23 (congrArg Prod.fst h))]
      exact Cardinal.mk_le_mk_of_subset hsub
    rw [h2] at h3
    norm_num at h3
  obtain ⟨⟨v, h⟩, ⟨v', h'⟩, hne, hF⟩ := exists_pair_eq_of_two_le_mk_lt_three
    (le_of_eq h2.symm) (by rw [h2]; norm_num)
  have h1 : (v, h) ∈ hyperscaleFigure X := hF ▸ Set.mem_insert _ _
  have h2' : (v', h') ∈ hyperscaleFigure X := hF ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hshare : v = v' ∨ v = h' ∨ h = v' ∨ h = h' := by
    by_contra hnot
    push Not at hnot
    obtain ⟨_, _, _, hdom, _⟩ := full_dom_rng_of_injective_gt_two hAP h1 h2' hnot
    have hdom_le : #(Prod.fst '' hyperscaleFigure X) ≤ 2 := by
      rw [hF, Set.image_pair]
      exact mk_pair_le_two v v'
    rw [hdom, Cardinal.mk_univ] at hdom_le
    have h4 := four_le_mk_boundary hAP
    have h42 : (4 : Cardinal.{u}) ≤ 2 := h4.trans hdom_le
    norm_num at h42
  rcases pair_eq_of_injective_hyperscaleFigure hAP hfun hinj h1 h2' hshare with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (hne rfl).elim
  · exact ⟨v, h, fun heq => hyperscaleFigure_irrefl (heq ▸ h1), hF⟩

/-- Claim 33.6.29: If `F_X` is an involution with `dom[F_X] = univ`, and `(v, H), (h, V) ∈ T_X`
for `V ∈ v`, `H ∈ h` meeting at `o`, then `linePencil o ⊆ rng[T_X]`. -/
lemma linePencil_subset_rng_hyperscaleTrace_of_involution (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    (hinv : IsRelInvolution (hyperscaleFigure X))
    (hdom : Prod.fst '' hyperscaleFigure X = Set.univ)
    {v h : Boundary X} {V H : Set X} {o : X}
    (hVv : V ∈ v.1) (hHh : H ∈ h.1) (hoV : o ∈ V) (hoH : o ∈ H)
    (h1 : (v, H) ∈ hyperscaleTrace X) (h2 : (h, V) ∈ hyperscaleTrace X) :
    ∀ D ∈ linePencil o, ∃ d : Boundary X, (d, D) ∈ hyperscaleTrace X := by
  intro D hDo
  by_cases hDV : D = V
  · exact ⟨h, hDV ▸ h2⟩
  · by_cases hDH : D = H
    · exact ⟨v, hDH ▸ h1⟩
    · set dD := hAP.direction hDo.1
      have hdD_dom : dD ∈ Prod.fst '' hyperscaleFigure X := hdom ▸ Set.mem_univ dD
      rcases hdD_dom with ⟨⟨_, d⟩, hd_fig, rfl⟩
      have hd_fig' : (d, dD) ∈ hyperscaleFigure X := (hinv.2 dD d).mp hd_fig
      have ⟨Δ, hΔdD, hpairΔ⟩ := hd_fig'
      dsimp only at hΔdD hpairΔ
      by_cases hΔD : Δ = D
      · exact ⟨d, hΔD ▸ hpairΔ⟩
      · have hoΔ : o ∉ Δ := fun hoΔ =>
          hΔD ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hpairΔ.1)
            (isFlat_of_isLine hDo.1) ⟨o, hoΔ, hDo.2⟩).mp hΔdD.2)
        have hdD_ne_h : dD ≠ h := fun heq =>
          hDH ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hDo.1)
            (isFlat_of_isLine h1.1) ⟨o, hDo.2, hoH⟩).mp
            ((hAP.direction_eq_iff hDo.1 h1.1).mp
              (heq.trans (hAP.direction_eq_of_mem hHh).symm)))
        have hnot_par_HΔ : ¬ IsParallel H Δ := fun hpar =>
          hdD_ne_h ((hAP.direction_eq_of_mem hΔdD).symm.trans
            ((hAP.direction_eq_iff hpairΔ.1 h1.1).mpr (isParallel_symm hpar) |>.trans
              (hAP.direction_eq_of_mem hHh)))
        obtain ⟨x, hxH, hxΔ⟩ := (hAP.existsUnique_inter_of_not_isParallel h1.1 hpairΔ.1
          hnot_par_HΔ).exists
        have hd_ne_v : d ≠ v := by
          intro heq; subst heq
          have hhv : (d, h) ∈ hyperscaleFigure X := ⟨H, hHh, h1⟩
          have hdD_eq_h := hinv.1 d dD h hd_fig' hhv
          exact hdD_ne_h hdD_eq_h
        have hnot_par_vd : ¬ IsParallel (dirLine x v) (dirLine o d) := fun hpar =>
          hd_ne_v (Boundary.eq_of_mem_mem (dirLine_mem o d) (by
            rw [← hAP.direction_eq_of_mem (dirLine_mem x v)]
            exact ⟨dirLine_isLine o d, isParallel_symm hpar⟩))
        obtain ⟨y, hyv, hyd⟩ := (hAP.existsUnique_inter_of_not_isParallel
          (dirLine_isLine x v) (dirLine_isLine o d) hnot_par_vd).exists
        have hyΔ : y ∉ Δ := by
          intro hyΔ
          have hyx : y = x :=
            (hAP.existsUnique_inter_of_not_isParallel (dirLine_isLine x v) hpairΔ.1
              (fun hpar => by
                have hdv : dD = v := (hAP.direction_eq_of_mem hΔdD).symm.trans
                  ((hAP.direction_eq_iff hpairΔ.1 (dirLine_isLine x v)).mpr (isParallel_symm hpar)
                    |>.trans (hAP.direction_eq_of_mem (dirLine_mem x v)))
                exact hDV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hDo.1)
                  (isFlat_of_isLine h2.1) ⟨o, hDo.2, hoV⟩).mp
                  ((hAP.direction_eq_iff hDo.1 h2.1).mp
                    (hdv.trans (hAP.direction_eq_of_mem hVv).symm))))).unique
              ⟨hyv, hyΔ⟩ ⟨mem_dirLine x v, hxΔ⟩
          have hx_od : x ∈ dirLine o d := hyx ▸ hyd
          have hxo : x ≠ o := fun heq => hoΔ (heq ▸ hxΔ)
          have hH_eq : H = dirLine o d :=
            h1.1.eq_of_mem_two (dirLine_isLine o d) hoH hxH (mem_dirLine o d) hx_od hxo.symm
          have hhd : h = d := Boundary.eq_of_mem_mem hHh (hH_eq ▸ dirLine_mem o d)
          have hhv : (h, v) ∈ hyperscaleFigure X := ⟨V, hVv, h2⟩
          have hdD_eq_v := hinv.1 d dD v hd_fig' (hhd ▸ hhv)
          exact hDV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hDo.1)
            (isFlat_of_isLine h2.1) ⟨o, hDo.2, hoV⟩).mp
            ((hAP.direction_eq_iff hDo.1 h2.1).mp
              (hdD_eq_v.trans (hAP.direction_eq_of_mem hVv).symm)))
        obtain ⟨Φ, hΦoy, hΦΔ⟩ := hpairΔ.2.2 (dirLine o d) (dirLine_mem o d)
          o (mem_dirLine o d) y hyd hoΔ hyΔ
        have hΦx : Φ x = x := hΦΔ hxΔ
        have hxo : x ≠ o := fun heq => hoΔ (heq ▸ hxΔ)
        have hxy : x ≠ y := fun heq => hyΔ (heq ▸ hxΔ)
        have hΦH : Φ '' H = dirLine x v := by
          have hH_eq : line x o = H := h1.1.line_eq hxH hoH hxo
          rw [← hH_eq, Φ.image_line, hΦx, hΦoy,
            (dirLine_isLine x v).line_eq (mem_dirLine x v) hyv hxy]
        have hpair_Φ : (Φ.mapBoundary v, dirLine x v) ∈ hyperscaleTrace X := by
          have himg := h1.image Φ
          rwa [hΦH] at himg
        have hΦv_fig : (Φ.mapBoundary v, v) ∈ hyperscaleFigure X :=
          ⟨dirLine x v, dirLine_mem x v, hpair_Φ⟩
        have hhv : (h, v) ∈ hyperscaleFigure X := ⟨V, hVv, h2⟩
        have hΦv_eq_h : Φ.mapBoundary v = h :=
          hinv.1 v (Φ.mapBoundary v) h ((hinv.2 _ _).mp hΦv_fig) ((hinv.2 _ _).mp hhv)
        rw [hΦv_eq_h] at hpair_Φ
        have hxV : x ∉ V := fun hxV => by
          have hxo' : x = o :=
            (hAP.existsUnique_inter_of_not_isParallel h1.1 h2.1 (fun hpar =>
              h1.2.1 (by rw [← hAP.direction_eq_of_mem hVv]; exact ⟨h1.1, hpar⟩))).unique
              ⟨hxH, hxV⟩ ⟨hoH, hoV⟩
          exact hxo hxo'
        have hdisj_V : V ∩ dirLine x v = ∅ := by
          have hpar : IsParallel V (dirLine x v) :=
            (hAP.direction_eq_iff h2.1 (dirLine_isLine x v)).mp
              ((hAP.direction_eq_of_mem hVv).trans (hAP.direction_eq_of_mem (dirLine_mem x v)).symm)
          rcases (hAP.isParallel_iff h2.1 (dirLine_isLine x v)).mp hpar with heq | hdisj
          · exact (hxV (by dsimp only at heq; rw [heq]; exact mem_dirLine x v)).elim
          · exact hdisj
        have hTr : IsTranslationLiner X :=
          isTranslationLiner_of_two_parallel_hyperscale hAP hSmall h2 hpair_Φ hdisj_V
        obtain ⟨T, hT, hTxo⟩ := hTr x o
        have hTΔ : T '' Δ = D := by
          have hpar1 : IsParallel (T '' Δ) Δ := hT.1 Δ hpairΔ.1
          have hpar2 : IsParallel (T '' Δ) D :=
            hAP.isParallel_trans ((T.isLine_image_iff Δ).mpr hpairΔ.1) hpairΔ.1 hDo.1
              hpar1 hΔdD.2
          exact (isParallel_iff_eq_of_inter_nonempty
            (isFlat_of_isLine ((T.isLine_image_iff Δ).mpr hpairΔ.1)) (isFlat_of_isLine hDo.1)
            ⟨o, ⟨x, hxΔ, hTxo⟩, hDo.2⟩).mp hpar2
        have himg := hpairΔ.image T
        rw [hT.mapBoundary_eq hAP d, hTΔ] at himg
        exact ⟨d, himg⟩

end Helpers

section Ostrom

variable {X : Type u} [Liner X]

/-- Lemma 33.6.28 (Ostrom, 1957): If `F_X` is an involution with `dom[F_X] = ∂X = rng[F_X]`,
then `X` has order 9 and `|F_X| = |∂X| = 10` (assuming Corollary 38.6.2 as `hSmall7`). -/
theorem ostrom_involution_order_nine (hAP : IsAffinePlane X)
    (hSmall7 : ¬ IsLong X 7 → IsDesarguesian X)
    (hinv : IsRelInvolution (hyperscaleFigure X))
    (hdom : Prod.fst '' hyperscaleFigure X = Set.univ) :
    IsKBalancedWith X 2 9 ∧ #(Boundary X) = 10 ∧ #(hyperscaleFigure X) = 10 := by
  have hSmall5 : ¬ IsLong X 5 → IsDesarguesian X := fun h5 =>
    hSmall7 fun h7 => h5 fun L hL => le_trans (by norm_num) (h7 L hL)
  have hND : ¬ IsDesarguesian X := by
    intro hDes
    have hF := (hyperscaleTrace_and_figure_of_isDesarguesian hAP hDes).2
    obtain ⟨B⟩ := hAP.exists_base
    obtain ⟨d₁, d₂, d₃, _, _, _, h12, h13, h23⟩ :=
      exists_three_boundary_ne hAP (hAP.direction B.isLine_vertAxis)
    have hmem1 : (d₁, d₂) ∈ hyperscaleFigure X := hF ▸ h12
    have hmem2 : (d₁, d₃) ∈ hyperscaleFigure X := hF ▸ h13
    exact h23 (hinv.1 d₁ d₂ d₃ hmem1 hmem2)
  have h7 : IsLong X 7 := by
    by_contra hnot7
    exact hND (hSmall7 hnot7)
  obtain ⟨B₀⟩ := hAP.exists_base
  set h := hAP.direction B₀.isLine_horizAxis
  have hh_dom : h ∈ Prod.fst '' hyperscaleFigure X := hdom ▸ Set.mem_univ h
  rcases hh_dom with ⟨⟨_, v⟩, hhv_fig, rfl⟩
  have hvh_fig : (v, h) ∈ hyperscaleFigure X := (hinv.2 h v).mp hhv_fig
  have ⟨V, hVv, hpair_hV⟩ := hhv_fig
  have ⟨H, hHh, hpair_vH⟩ := hvh_fig
  dsimp only at hVv hpair_hV hHh hpair_vH
  have hhv : h ≠ v := fun heq => hyperscaleFigure_irrefl (heq ▸ hhv_fig)
  have hnot_par_HV : ¬ IsParallel H V := fun hpar =>
    hhv (Boundary.eq_of_mem_mem hHh
    (by rw [← hAP.direction_eq_of_mem hVv]; exact ⟨hpair_vH.1, hpar⟩))
  obtain ⟨o, hoH, hoV⟩ := (hAP.existsUnique_inter_of_not_isParallel hpair_vH.1 hpair_hV.1
    hnot_par_HV).exists
  have hpencil := linePencil_subset_rng_hyperscaleTrace_of_involution hAP hSmall5 hinv hdom
    hVv hHh hoV hoH hpair_vH hpair_hV
  obtain ⟨u, huH, huo⟩ := hpair_vH.1.exists_ne o
  obtain ⟨w, hwV, hwo⟩ := hpair_hV.1.exists_ne o
  have hline_ou : line o u = H := hpair_vH.1.line_eq hoH huH huo.symm
  have hline_ow : line o w = V := hpair_hV.1.line_eq hoV hwV hwo.symm
  have hwH : w ∉ H := fun hwH => by
    have hEq : H = V := hpair_vH.1.eq_of_mem_two hpair_hV.1 hoH hwH hoV hwV hwo.symm
    exact hnot_par_HV (hEq ▸ isParallel_refl V)
  have htri : IsTriangle u o w := by
    have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
      rw [← flatHull_pair o u, flatHull_insert_flatHull]
      congr 1; ext x; simp [or_comm, or_left_comm]
    unfold IsTriangle
    rw [← rank_flatHull, h1]
    exact (isPlane_flatHull_insert (hline_ou ▸ hpair_vH.1) (hline_ou ▸ hwH)).2
  let B : AffineBase X := ⟨u, o, w, htri⟩
  have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr (by
    have hdir : hAP.direction B.isLine_horizAxis = h :=
      hAP.direction_eq_of_mem (by simpa [B, hline_ou] using hHh)
    simpa [B, hline_ow, hdir] using hpair_hV)
  have hVS : B.IsVertScale := (B.isVertScale_iff_mem_hyperscaleTrace hAP).mpr (by
    have hdir : hAP.direction B.isLine_vertAxis = v :=
      hAP.direction_eq_of_mem (by simpa [B, hline_ow] using hVv)
    simpa [B, hline_ou, hdir] using hpair_vH)
  set M := B.toTernar hAP
  obtain ⟨hLin, hRD, hAssocDot⟩ :=
    ((B.isHorizScale_and_isVertScale_tfae hAP).out 1 3).mp (And.intro hHS hVS)
  have hM_VS : M.IsVertScale := (B.isVertScale_iff_ternar hAP).mp hVS
  -- Diagonal Δ = B.diag hAP
  let Δ := B.diag hAP
  have hΔ_pencil : Δ ∈ linePencil o := ⟨B.isLine_diag hAP, B.o_mem_diag hAP⟩
  obtain ⟨dbar, hdbar_Δ⟩ := hpencil Δ hΔ_pencil
  set d := hAP.direction (B.isLine_diag hAP)
  have hd_ne_h : d ≠ h := fun heq =>
    B.not_isParallel_diag_horizAxis hAP ((hAP.direction_eq_iff (B.isLine_diag hAP)
      B.isLine_horizAxis).mp (heq.trans (hAP.direction_eq_of_mem
        (by simpa [B, hline_ou] using hHh)).symm))
  have hd_ne_v : d ≠ v := fun heq =>
    B.not_isParallel_diag_vertAxis hAP ((hAP.direction_eq_iff (B.isLine_diag hAP)
      B.isLine_vertAxis).mp (heq.trans (hAP.direction_eq_of_mem
        (by simpa [B, hline_ow] using hVv)).symm))
  have hdbar_fig : (dbar, d) ∈ hyperscaleFigure X :=
    ⟨Δ, hAP.mem_direction_self (B.isLine_diag hAP), hdbar_Δ⟩
  have hdbar_ne_v : dbar ≠ v := fun heq =>
    hd_ne_h (hinv.1 v d h (heq ▸ hdbar_fig) hvh_fig)
  have hdbar_ne_h : dbar ≠ h := fun heq =>
    hd_ne_v (hinv.1 h d v (heq ▸ hdbar_fig) hhv_fig)
  have hdbar_ne_d : dbar ≠ d := fun heq =>
    hyperscaleFigure_irrefl (heq ▸ hdbar_fig)
  have hnot_par_ud : ¬ IsParallel (dirLine u dbar) V := fun hpar =>
    hdbar_ne_v (Boundary.eq_of_mem_mem (dirLine_mem u dbar)
      (by rw [← hAP.direction_eq_of_mem hVv]; exact ⟨dirLine_isLine u dbar, hpar⟩))
  obtain ⟨w', hw'_dbar, hw'V⟩ := (hAP.existsUnique_inter_of_not_isParallel
    (dirLine_isLine u dbar) hpair_hV.1 hnot_par_ud).exists
  have huΔ : u ∉ Δ := fun huΔ =>
    B.not_isParallel_diag_horizAxis hAP ((B.isLine_diag hAP).eq_of_mem_two B.isLine_horizAxis
      (B.o_mem_diag hAP) huΔ (refl_left _ _) (refl_right _ _) huo.symm ▸ isParallel_refl _)
  have hw'Δ : w' ∉ Δ := by
    intro hw'Δ
    have hw'o : w' = o :=
      (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP) hpair_hV.1
        (by rw [← hline_ow]; exact B.not_isParallel_diag_vertAxis hAP)).unique
        ⟨hw'Δ, hw'V⟩ ⟨B.o_mem_diag hAP, hoV⟩
    have ho_dbar : o ∈ dirLine u dbar := hw'o ▸ hw'_dbar
    have hEq : dirLine u dbar = H :=
      (dirLine_isLine u dbar).eq_of_mem_two hpair_vH.1 (mem_dirLine u dbar) ho_dbar huH hoH huo
    exact hdbar_ne_h (Boundary.eq_of_mem_mem (dirLine_mem u dbar) (hEq ▸ hHh))
  obtain ⟨S, hSuw', hSΔ⟩ := hdbar_Δ.2.2 (dirLine u dbar) (dirLine_mem u dbar)
    u (mem_dirLine u dbar) w' hw'_dbar huΔ hw'Δ
  have hSo : S o = o := hSΔ (B.o_mem_diag hAP)
  have hw'o : w' ≠ o := fun heq => hw'Δ (heq ▸ B.o_mem_diag hAP)
  have hSH : S '' H = V := by
    rw [← hline_ou, S.image_line, hSo, hSuw', hpair_hV.1.line_eq hoV hw'V hw'o.symm]
  have hSh : S.mapBoundary h = v :=
    Boundary.eq_of_mem_mem (hSH ▸ S.image_mem_mapBoundary hHh) hVv
  have hpair_SV : (v, S '' V) ∈ hyperscaleTrace X := by
    have himg := hpair_hV.image S
    rwa [hSh] at himg
  have hSv : S.mapBoundary v = h :=
    hinv.1 v (S.mapBoundary v) h ⟨S '' V, S.image_mem_mapBoundary hVv, hpair_SV⟩ hvh_fig
  -- Claim 33.6.30: S swaps coordinates (x, y) ↦ (y, x)
  have hS_coord : ∀ p : X, B.coordChart hAP (S p) =
      ((B.coordChart hAP p).2, (B.coordChart hAP p).1) := by
    intro p
    set x := B.coordX hAP p
    set y := B.coordY hAP p
    have hSx : S x.1 = x.1 := hSΔ x.2
    have hSy : S y.1 = y.1 := hSΔ y.2
    have hV_mem : B.vertLine hAP p ∈ v.1 := by
      rw [← hAP.direction_eq_of_mem hVv]
      exact ⟨(B.vertLine_spec hAP p).1, hline_ow ▸ (B.vertLine_spec hAP p).2.2⟩
    have hH_mem : B.horizLine hAP p ∈ h.1 := by
      rw [← hAP.direction_eq_of_mem hHh]
      exact ⟨(B.horizLine_spec hAP p).1, hline_ou ▸ (B.horizLine_spec hAP p).2.2⟩
    have hSV_p : S '' B.vertLine hAP p = B.horizLine hAP x.1 := by
      have hmem : S '' B.vertLine hAP p ∈ h.1 := hSv ▸ S.image_mem_mapBoundary hV_mem
      have hpar : IsParallel (S '' B.vertLine hAP p) (line B.o B.u) := by
        rw [← hAP.direction_eq_iff ((S.isLine_image_iff _).mpr (B.vertLine_spec hAP p).1)
          B.isLine_horizAxis, hAP.direction_eq_of_mem hmem,
          hAP.direction_eq_of_mem (by simpa [B, hline_ou] using hHh)]
      exact parallelThrough_unique hAP B.isLine_horizAxis
        ((S.isLine_image_iff _).mpr (B.vertLine_spec hAP p).1)
        ⟨x.1, B.coordX_mem_vertLine hAP p, hSx⟩ hpar
    have hSH_p : S '' B.horizLine hAP p = B.vertLine hAP y.1 := by
      have hmem : S '' B.horizLine hAP p ∈ v.1 := hSh ▸ S.image_mem_mapBoundary hH_mem
      have hpar : IsParallel (S '' B.horizLine hAP p) (line B.o B.w) := by
        rw [← hAP.direction_eq_iff ((S.isLine_image_iff _).mpr (B.horizLine_spec hAP p).1)
          B.isLine_vertAxis, hAP.direction_eq_of_mem hmem,
          hAP.direction_eq_of_mem (by simpa [B, hline_ow] using hVv)]
      exact parallelThrough_unique hAP B.isLine_vertAxis
        ((S.isLine_image_iff _).mpr (B.horizLine_spec hAP p).1)
        ⟨y.1, B.coordY_mem_horizLine hAP p, hSy⟩ hpar
    have hSp_V : S p ∈ B.vertLine hAP y.1 := hSH_p ▸ ⟨p, (B.horizLine_spec hAP p).2.1, rfl⟩
    have hSp_H : S p ∈ B.horizLine hAP x.1 := hSV_p ▸ ⟨p, (B.vertLine_spec hAP p).2.1, rfl⟩
    apply Prod.ext
    · change B.coordX hAP (S p) = y
      rw [B.coordX_eq_iff hAP (S p) y, B.vertLine_eq_of_mem hAP hSp_V]
      exact (B.vertLine_spec hAP y.1).2.1
    · change B.coordY hAP (S p) = x
      rw [B.coordY_eq_iff hAP (S p) x, B.horizLine_eq_of_mem hAP hSp_H]
      exact (B.horizLine_spec hAP x.1).2.1
  have hSuw : S u = w := by
    apply (B.coordChart hAP).injective
    rw [hS_coord u, B.coordChart_u hAP, B.coordChart_w hAP]
  have hSwu : S w = u := by
    apply (B.coordChart hAP).injective
    rw [hS_coord w, B.coordChart_w hAP, B.coordChart_u hAP]
  have hS_dbar : S.mapBoundary dbar = dbar := by
    have huw_mem : line u w ∈ dbar.1 := by
      have huw' : line u w = dirLine u dbar :=
        (dirLine_isLine u dbar).line_eq (mem_dirLine u dbar) (hSuw ▸ hSuw' ▸ hw'_dbar)
          (fun heq => hwH (heq ▸ huH))
      exact huw' ▸ dirLine_mem u dbar
    have hS_uw : S '' line u w = line u w := by
      rw [S.image_line, hSuw, hSwu, line_comm]
    exact Boundary.eq_of_mem_mem (hS_uw ▸ S.image_mem_mapBoundary huw_mem) huw_mem
  -- Group operations on M* = B.diag hAP \ {M.zero}
  have hdot_one_left : ∀ a, M.dot M.one a = a := fun a => (M.operations_properties.2.2.1.1 a).1
  have hdot_one_right : ∀ a, M.dot a M.one = a := fun a => (M.operations_properties.2.2.1.1 a).2
  have hdot_zero_right : ∀ a, M.dot a M.zero = M.zero :=
    fun a => (M.operations_properties.2.2.1.2.1 a).1
  have hdot_zero_left : ∀ a, M.dot M.zero a = M.zero :=
    fun a => (M.operations_properties.2.2.1.2.1 a).2
  have hdot_ne_zero : ∀ {a b}, a ≠ M.zero → b ≠ M.zero → M.dot a b ≠ M.zero := by
    intro a b ha hb h0
    have hu := (M.operations_properties.2.2.1.2.2 a ha M.zero).2.unique h0 (hdot_zero_right a)
    exact hb hu
  have hdot_left_cancel : ∀ {a b c}, a ≠ M.zero → M.dot a b = M.dot a c → b = c := fun ha h =>
    (M.operations_properties.2.2.1.2.2 _ ha (M.dot _ _)).2.unique h rfl
  have hdot_right_cancel : ∀ {a b c}, c ≠ M.zero → M.dot a c = M.dot b c → a = b := fun hc h =>
    (M.operations_properties.2.2.1.2.2 _ hc (M.dot _ _)).1.unique h rfl
  let inv : B.diag hAP → B.diag hAP := fun a =>
    open Classical in
    if ha : a = M.zero then M.zero
    else Classical.choose (M.operations_properties.2.2.1.2.2 a ha M.one).2.exists
  have hdot_inv : ∀ {a}, a ≠ M.zero → M.dot a (inv a) = M.one := by
    intro a ha
    simp only [inv, dite_eq_right ha]
    exact Classical.choose_spec (M.operations_properties.2.2.1.2.2 a ha M.one).2.exists
  have hinv_ne_zero : ∀ {a}, a ≠ M.zero → inv a ≠ M.zero := by
    intro a ha h0
    have h1 := hdot_inv ha
    rw [h0, hdot_zero_right] at h1
    exact M.zero_ne_one h1
  have hdot_assoc : ∀ x y z, M.dot (M.dot x y) z = M.dot x (M.dot y z) := hAssocDot
  have hinv_dot : ∀ {a}, a ≠ M.zero → M.dot (inv a) a = M.one := by
    intro a ha
    apply hdot_right_cancel (hinv_ne_zero ha)
    rw [hdot_assoc, hdot_inv ha, hdot_one_right, hdot_one_left]
  have hinv_unique : ∀ {a b}, a ≠ M.zero → M.dot a b = M.one → b = inv a := fun ha h =>
    (M.operations_properties.2.2.1.2.2 _ ha M.one).2.unique h (hdot_inv ha)
  have hinv_inv : ∀ {a}, a ≠ M.zero → inv (inv a) = a := fun ha =>
    (hinv_unique (hinv_ne_zero ha) (hinv_dot ha)).symm
  have hinv_mul : ∀ {a b}, a ≠ M.zero → b ≠ M.zero → inv (M.dot a b) = M.dot (inv b) (inv a) := by
    intro a b ha hb
    symm
    apply hinv_unique (hdot_ne_zero ha hb)
    rw [hdot_assoc, ← hdot_assoc b (inv b) (inv a), hdot_inv hb, hdot_one_left, hdot_inv ha]
  -- Claim 33.6.31: S '' slopeLine a = slopeLine (inv a)
  have hS_slope : ∀ {a}, a ≠ M.zero → S '' B.slopeLine hAP a = B.slopeLine hAP (inv a) := by
    intro a ha
    set p := (B.coordChart hAP).symm (M.one, a)
    have hp_sl : p ∈ B.slopeLine hAP a := refl_right B.o p
    have hSp : S p = (B.coordChart hAP).symm (a, M.one) := by
      apply (B.coordChart hAP).injective
      rw [hS_coord p, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hSp_sl : S p ∈ B.slopeLine hAP (inv a) := by
      have haff : B.affineLine hAP (inv a) M.zero = B.slopeLine hAP (inv a) := by
        apply parallelThrough_eq_self hAP (B.isLine_slopeLine hAP (inv a))
        have ho_eq : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
          apply (B.coordChart hAP).injective
          rw [Equiv.apply_symm_apply, B.coordChart_o hAP]
        exact ho_eq ▸ refl_left B.o _
      rw [← haff, hSp, B.fromCoord_mem_affineLine_iff hAP]
      exact (hdot_inv ha).symm
    have hSp_ne_o : S p ≠ B.o := fun heq => by
      have h1 := congrArg (B.coordChart hAP) (hSp.symm.trans heq)
      rw [Equiv.apply_symm_apply, B.coordChart_o hAP] at h1
      exact ha (congrArg Prod.fst h1)
    rw [AffineBase.slopeLine, S.image_line, hSo]
    exact (B.isLine_slopeLine hAP (inv a)).line_eq (refl_left B.o _) hSp_sl hSp_ne_o.symm
  -- Find ebar with slopeLine ebar ∈ dbar.1
  have hnot_par_dbar_vu : ¬ IsParallel (dirLine o dbar) (B.vertLine hAP u) := fun hpar =>
    hdbar_ne_v (Boundary.eq_of_mem_mem (dirLine_mem o dbar) (by
      rw [← hAP.direction_eq_of_mem hVv]
      exact ⟨dirLine_isLine o dbar, hAP.isParallel_trans (dirLine_isLine o dbar)
        (B.vertLine_spec hAP u).1 hpair_hV.1 hpar (hline_ow ▸ (B.vertLine_spec hAP u).2.2)⟩))
  obtain ⟨pe, hpe_dbar, hpe_vu⟩ := (hAP.existsUnique_inter_of_not_isParallel
    (dirLine_isLine o dbar) (B.vertLine_spec hAP u).1 hnot_par_dbar_vu).exists
  set ebar := B.coordY hAP pe
  have hpe_eq : pe = (B.coordChart hAP).symm (M.one, ebar) := by
    apply (B.coordChart hAP).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · change B.coordX hAP pe = B.eDiag hAP
      rw [B.coordX_eq_iff hAP pe (B.eDiag hAP), B.vertLine_eq_of_mem hAP hpe_vu]
      have hu_x : B.coordX hAP u = B.eDiag hAP := congrArg Prod.fst (B.coordChart_u hAP)
      exact hu_x ▸ B.coordX_mem_vertLine hAP u
    · rfl
  have hsl_ebar : B.slopeLine hAP ebar = dirLine o dbar := by
    change line o ((B.coordChart hAP).symm (M.one, ebar)) = dirLine o dbar
    rw [← hpe_eq]
    exact (dirLine_isLine o dbar).line_eq (mem_dirLine o dbar) hpe_dbar
      (fun heq => M.zero_ne_one (by
        have h1 := congrArg (B.coordChart hAP) (heq.trans hpe_eq)
        rw [B.coordChart_o hAP, Equiv.apply_symm_apply] at h1
        exact congrArg Prod.fst h1))
  have hsl_ebar_mem : B.slopeLine hAP ebar ∈ dbar.1 := hsl_ebar ▸ dirLine_mem o dbar
  have hsl_zero : B.slopeLine hAP M.zero = line B.o B.u := B.slopeLine_o hAP
  have hsl_one : B.slopeLine hAP M.one = B.diag hAP := B.slopeLine_e hAP
  have hebar_ne_zero : ebar ≠ M.zero := fun heq => by
    rw [heq, hsl_zero, hline_ou] at hsl_ebar_mem
    exact hdbar_ne_h (Boundary.eq_of_mem_mem hsl_ebar_mem hHh)
  have hebar_ne_one : ebar ≠ M.one := fun heq => by
    rw [heq, hsl_one] at hsl_ebar_mem
    exact hdbar_ne_d (Boundary.eq_of_mem_mem hsl_ebar_mem
      (hAP.mem_direction_self (B.isLine_diag hAP)))
  have hsl_inj : ∀ {a b}, B.slopeLine hAP a = B.slopeLine hAP b → a = b := by
    intro a b heq
    have hmem : (B.coordChart hAP).symm (M.one, a) ∈ B.slopeLine hAP b :=
      heq ▸ refl_right B.o _
    have haff : B.affineLine hAP b M.zero = B.slopeLine hAP b := by
      apply parallelThrough_eq_self hAP (B.isLine_slopeLine hAP b)
      have ho_eq : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply, B.coordChart_o hAP]
      exact ho_eq ▸ refl_left B.o _
    rw [← haff, B.fromCoord_mem_affineLine_iff hAP] at hmem
    exact hmem.trans (hdot_one_left b)
  have hebar_sq : M.dot ebar ebar = M.one := by
    have hS_ebar : S '' B.slopeLine hAP ebar = B.slopeLine hAP ebar := by
      have hmem : S '' B.slopeLine hAP ebar ∈ dbar.1 :=
        hS_dbar ▸ S.image_mem_mapBoundary hsl_ebar_mem
      exact (Boundary.existsUnique_line dbar o).unique
        ⟨hmem, ⟨o, refl_left B.o _, hSo⟩⟩ ⟨hsl_ebar_mem, refl_left B.o _⟩
    rw [hS_slope hebar_ne_zero] at hS_ebar
    have hinv_e : inv ebar = ebar := hsl_inj hS_ebar
    simpa [hinv_e] using hdot_inv hebar_ne_zero
  -- Claim 33.6.32: a · a = 1 → a = 1 ∨ a = ebar (direct proof without Prop 34.4.3)
  have hclaim32 : ∀ {a}, a ≠ M.zero → M.dot a a = M.one → a = M.one ∨ a = ebar := by
    intro a ha haa
    by_cases ha1 : a = M.one
    · exact Or.inl ha1
    · right
      have hinv_a : inv a = a := (hinv_unique ha haa).symm
      have hSa : S '' B.slopeLine hAP a = B.slopeLine hAP a := by
        rw [hS_slope ha, hinv_a]
      set p := (B.coordChart hAP).symm (M.one, a)
      have hSp : S p = (B.coordChart hAP).symm (a, M.one) := by
        apply (B.coordChart hAP).injective
        rw [hS_coord p, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hp_ne_Sp : p ≠ S p := fun heq => by
        have h1 := congrArg (B.coordChart hAP) (heq.trans hSp)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
        exact ha1 (congrArg Prod.fst h1).symm
      set D := dirLine p dbar
      have hnot_par_DΔ : ¬ IsParallel D Δ := fun hpar =>
        hdbar_ne_d (Boundary.eq_of_mem_mem (dirLine_mem p dbar) ⟨dirLine_isLine p dbar, hpar⟩)
      obtain ⟨q, hqD, hqΔ⟩ := (hAP.existsUnique_inter_of_not_isParallel
        (dirLine_isLine p dbar) (B.isLine_diag hAP) hnot_par_DΔ).exists
      have hSD : S '' D = D := by
        have hmem : S '' D ∈ dbar.1 := hS_dbar ▸ S.image_mem_mapBoundary (dirLine_mem p dbar)
        exact (Boundary.existsUnique_line dbar q).unique
          ⟨hmem, ⟨q, hqD, hSΔ hqΔ⟩⟩ ⟨dirLine_mem p dbar, hqD⟩
      have hSpD : S p ∈ D := hSD ▸ ⟨p, mem_dirLine p dbar, rfl⟩
      have hSp_sl : S p ∈ B.slopeLine hAP a := hSa ▸ ⟨p, refl_right B.o p, rfl⟩
      have hsl_eq_D : B.slopeLine hAP a = D :=
        (B.isLine_slopeLine hAP a).eq_of_mem_two (dirLine_isLine p dbar)
          (refl_right B.o p) hSp_sl (mem_dirLine p dbar) hSpD hp_ne_Sp
      have hsl_mem : B.slopeLine hAP a ∈ dbar.1 := hsl_eq_D ▸ dirLine_mem p dbar
      have hsl_eq_e : B.slopeLine hAP a = B.slopeLine hAP ebar :=
        (Boundary.existsUnique_line dbar o).unique
          ⟨hsl_mem, refl_left B.o _⟩ ⟨hsl_ebar_mem, refl_left B.o _⟩
      exact hsl_inj hsl_eq_e
  -- Claim 33.6.33: x · ebar = ebar · x
  have hclaim33 : ∀ x, M.dot x ebar = M.dot ebar x := by
    intro x
    by_cases hx : x = M.zero
    · rw [hx, hdot_zero_left, hdot_zero_right]
    · set y := M.dot (inv x) (M.dot ebar x)
      have hy0 : y ≠ M.zero := hdot_ne_zero (hinv_ne_zero hx) (hdot_ne_zero hebar_ne_zero hx)
      have hyy : M.dot y y = M.one := by
        calc M.dot y y = M.dot (inv x) (M.dot ebar (M.dot x (M.dot (inv x) (M.dot ebar x)))) := by
              simp only [y, hdot_assoc]
          _ = M.dot (inv x) (M.dot ebar (M.dot ebar x)) := by
              rw [← hdot_assoc x (inv x), hdot_inv hx, hdot_one_left]
          _ = M.dot (inv x) x := by
              rw [← hdot_assoc ebar ebar x, hebar_sq, hdot_one_left]
          _ = M.one := hinv_dot hx
      have hy1 : y ≠ M.one := fun h1 => by
        have h2 : M.dot ebar x = x := by
          calc M.dot ebar x = M.dot x y := by
                simp only [y, ← hdot_assoc, hdot_inv hx, hdot_one_left]
            _ = x := by rw [h1, hdot_one_right]
        exact hebar_ne_one (hdot_right_cancel hx (h2.trans (hdot_one_left x).symm))
      have hye : y = ebar := (hclaim32 hy0 hyy).resolve_left hy1
      calc M.dot x ebar = M.dot x y := by rw [hye]
        _ = M.dot ebar x := by simp only [y, ← hdot_assoc, hdot_inv hx, hdot_one_left]
  -- Claim 33.6.34: a ∉ {0, 1, ebar} → a · a = ebar
  have hclaim34 : ∀ {a}, a ≠ M.zero → a ≠ M.one → a ≠ ebar → M.dot a a = ebar := by
    intro a ha0 ha1 hae
    have h3 : ∃ c : B.diag hAP, c ≠ M.zero ∧ c ≠ M.one := ⟨ebar, hebar_ne_zero, hebar_ne_one⟩
    obtain ⟨A₀, hA₀⟩ := ((M.vertScale_tfae h3 hebar_ne_zero).out 3 2).mp
      (fun x u b => hM_VS x u b ebar)
    set Φ := B.coordChartEquiv hAP
    let A : LinerEquiv X X :=
      { toEquiv := Φ.toEquiv.trans (A₀.toEquiv.trans Φ.symm.toEquiv)
        map_L_iff := by intro p q r; exact Φ.symm.map_L_iff.trans (A₀.map_L_iff.trans Φ.map_L_iff) }
    have hA_coord : ∀ p : X, B.coordChart hAP (A p) =
        ((B.coordChart hAP p).1, M.dot (B.coordChart hAP p).2 ebar) := by
      intro p
      change Φ (Φ.symm (A₀ (Φ p))) = _
      rw [Φ.apply_symm_apply, hA₀ (Φ p)]
      rfl
    have hA_H : H ⊆ fixSet A := by
      intro p hpH
      rw [mem_fixSet]
      apply (B.coordChart hAP).injective
      rw [hA_coord p]
      have hp0 : (B.coordChart hAP p).2 = M.zero := by
        have hmem : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.u :=
          ⟨p, hline_ou.symm ▸ hpH, rfl⟩
        rw [B.coordChart_image_horizAxis hAP] at hmem
        exact hmem
      exact Prod.ext rfl (by rw [hp0, hdot_zero_left])
    have hA_V : A '' V = V := by
      ext p
      constructor
      · rintro ⟨q, hqV, rfl⟩
        have hq0 : (B.coordChart hAP q).1 = M.zero := by
          have hmem : B.coordChart hAP q ∈ B.coordChart hAP '' line B.o B.w :=
            ⟨q, hline_ow.symm ▸ hqV, rfl⟩
          rw [B.coordChart_image_vertAxis hAP] at hmem
          exact hmem
        have hAq0 : B.coordChart hAP (A q) ∈ B.coordChart hAP '' line B.o B.w := by
          rw [B.coordChart_image_vertAxis hAP, hA_coord q]
          exact hq0
        rcases hAq0 with ⟨r, hrV, hrq⟩
        exact (B.coordChart hAP).injective hrq ▸ (hline_ow ▸ hrV)
      · intro hpV
        refine ⟨A p, ?_, ?_⟩
        · have hp0 : (B.coordChart hAP p).1 = M.zero := by
            have hmem : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w :=
              ⟨p, hline_ow.symm ▸ hpV, rfl⟩
            rw [B.coordChart_image_vertAxis hAP] at hmem
            exact hmem
          have hAp0 : B.coordChart hAP (A p) ∈ B.coordChart hAP '' line B.o B.w := by
            rw [B.coordChart_image_vertAxis hAP, hA_coord p]
            exact hp0
          rcases hAp0 with ⟨r, hrV, hrp⟩
          exact (B.coordChart hAP).injective hrp ▸ (hline_ow ▸ hrV)
        · apply (B.coordChart hAP).injective
          rw [hA_coord (A p), hA_coord p, hdot_assoc, hebar_sq, hdot_one_right]
    have hA_slope : ∀ b, A '' B.slopeLine hAP b = B.slopeLine hAP (M.dot b ebar) := by
      intro b
      set p := (B.coordChart hAP).symm (M.one, b)
      have hAo : A o = o := hA_H hoH
      have hAp : A p = (B.coordChart hAP).symm (M.one, M.dot b ebar) := by
        apply (B.coordChart hAP).injective
        rw [hA_coord p, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change A '' line o p = B.slopeLine hAP (M.dot b ebar)
      rw [A.image_line, hAo, hAp]
      rfl
    have hA_Δ : A '' Δ = B.slopeLine hAP ebar := by
      change A '' B.diag hAP = B.slopeLine hAP ebar
      rw [← hsl_one, hA_slope, hdot_one_left]
    -- (d, slopeLine ebar) ∈ T_X
    have hd_sl_ebar : (d, B.slopeLine hAP ebar) ∈ hyperscaleTrace X := by
      obtain ⟨d', hd'⟩ := hpencil (B.slopeLine hAP ebar)
        ⟨B.isLine_slopeLine hAP ebar, refl_left B.o _⟩
      have hd'_fig : (d', dbar) ∈ hyperscaleFigure X := ⟨B.slopeLine hAP ebar, hsl_ebar_mem, hd'⟩
      have hd'_eq : d' = d :=
        hinv.1 dbar d' d ((hinv.2 _ _).mp hd'_fig) hdbar_fig
      exact hd'_eq ▸ hd'
    have hHV : H ≠ V := fun heq => hnot_par_HV (heq ▸ isParallel_refl V)
    have hΔH : Δ ≠ H := fun heq => hd_ne_h (by
      have hmem : Δ ∈ h.1 := by rw [heq]; exact hHh
      exact Boundary.eq_of_mem_mem (hAP.mem_direction_self (B.isLine_diag hAP)) hmem)
    have hΔV : Δ ≠ V := fun heq => hd_ne_v (by
      have hmem : Δ ∈ v.1 := by rw [heq]; exact hVv
      exact Boundary.eq_of_mem_mem (hAP.mem_direction_self (B.isLine_diag hAP)) hmem)
    have hLa_H : B.slopeLine hAP a ≠ H := fun heq =>
      ha0 (hsl_inj (heq.trans (hline_ou.symm.trans (B.slopeLine_o hAP).symm)))
    have hLa_V : B.slopeLine hAP a ≠ V := fun heq =>
      B.not_isParallel_slopeLine_vertAxis hAP a (heq ▸ hline_ow ▸ isParallel_refl _)
    have hA_La : (hAP.direction (B.isLine_slopeLine hAP a), A '' B.slopeLine hAP a) ∈
        hyperscaleTrace X :=
      hyperscale_image_pencil_of_one hAP ⟨hpair_vH.1, hoH⟩ ⟨hpair_hV.1, hoV⟩ hHV
        (by rw [hAP.direction_eq_of_mem hHh]; exact hpair_hV)
        A hA_H hA_V hΔ_pencil hΔH hΔV (by rw [hA_Δ]; exact hd_sl_ebar)
        (B.slopeLine hAP a) ⟨B.isLine_slopeLine hAP a, refl_left B.o _⟩ hLa_H hLa_V
    -- Apply Lemma 33.6.27 to S with H_27 = Δ, V_27 = slopeLine ebar, A_27 = H
    have hS_ebar : S '' B.slopeLine hAP ebar = B.slopeLine hAP ebar := by
      have hmem : S '' B.slopeLine hAP ebar ∈ dbar.1 :=
        hS_dbar ▸ S.image_mem_mapBoundary hsl_ebar_mem
      exact (Boundary.existsUnique_line dbar o).unique
        ⟨hmem, ⟨o, refl_left B.o _, hSo⟩⟩ ⟨hsl_ebar_mem, refl_left B.o _⟩
    have hΔ_ne_ebar : Δ ≠ B.slopeLine hAP ebar := fun heq =>
      hebar_ne_one (hsl_inj (heq.symm.trans (B.slopeLine_e hAP).symm))
    have hH_ne_ebar : H ≠ B.slopeLine hAP ebar := fun heq =>
      hebar_ne_zero (hsl_inj (heq.symm.trans (hline_ou.symm.trans (B.slopeLine_o hAP).symm)))
    have hLa_ne_Δ : B.slopeLine hAP a ≠ Δ := fun heq =>
      ha1 (hsl_inj (heq.trans (B.slopeLine_e hAP).symm))
    have hLa_ne_ebar : B.slopeLine hAP a ≠ B.slopeLine hAP ebar := fun heq =>
      hae (hsl_inj heq)
    have hS_La : (hAP.direction (B.isLine_slopeLine hAP a), S '' B.slopeLine hAP a) ∈
        hyperscaleTrace X :=
      hyperscale_image_pencil_of_one hAP hΔ_pencil
        ⟨B.isLine_slopeLine hAP ebar, refl_left B.o _⟩ hΔ_ne_ebar hd_sl_ebar
        S hSΔ hS_ebar ⟨hpair_vH.1, hoH⟩ hΔH.symm hH_ne_ebar
        (by rw [hAP.direction_eq_of_mem hHh, hSH]; exact hpair_hV)
        (B.slopeLine hAP a) ⟨B.isLine_slopeLine hAP a, refl_left B.o _⟩ hLa_ne_Δ hLa_ne_ebar
    -- Since F_X is a function, A '' L_a and S '' L_a have the same direction, hence are equal
    rw [hA_slope] at hA_La
    rw [hS_slope ha0] at hS_La
    have hdir_eq : hAP.direction (B.isLine_slopeLine hAP (M.dot a ebar)) =
        hAP.direction (B.isLine_slopeLine hAP (inv a)) :=
      hinv.1 _ _ _
        ⟨_, hAP.mem_direction_self (B.isLine_slopeLine hAP (M.dot a ebar)), hA_La⟩
        ⟨_, hAP.mem_direction_self (B.isLine_slopeLine hAP (inv a)), hS_La⟩
    have hpar := (hAP.direction_eq_iff (B.isLine_slopeLine hAP (M.dot a ebar))
      (B.isLine_slopeLine hAP (inv a))).mp hdir_eq
    have heq_sl : B.slopeLine hAP (M.dot a ebar) = B.slopeLine hAP (inv a) :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (B.isLine_slopeLine hAP _))
        (isFlat_of_isLine (B.isLine_slopeLine hAP _))
        ⟨o, refl_left B.o _, refl_left B.o _⟩).mp hpar
    have hae_inv : M.dot a ebar = inv a := hsl_inj heq_sl
    calc M.dot a a = M.dot a (M.dot (M.dot a ebar) ebar) := by
          rw [hdot_assoc, hebar_sq, hdot_one_right]
      _ = M.dot a (M.dot (inv a) ebar) := by rw [hae_inv]
      _ = ebar := by rw [← hdot_assoc, hdot_inv ha0, hdot_one_left]
  -- Claim 33.6.35: x, y, x·y ∉ {0, 1, ebar} → y · x = ebar · x · y
  have hclaim35 : ∀ {x y}, x ≠ M.zero → y ≠ M.zero →
      x ≠ M.one → x ≠ ebar → y ≠ M.one → y ≠ ebar →
      M.dot x y ≠ M.one → M.dot x y ≠ ebar →
      M.dot y x = M.dot ebar (M.dot x y) := by
    intro x y hx0 hy0 hx1 hxe hy1 hye hxy1 hxye
    have h1 : M.dot x (M.dot (M.dot y x) y) = M.dot x (M.dot (M.dot ebar (M.dot x y)) y) := by
      calc M.dot x (M.dot (M.dot y x) y) = M.dot (M.dot x y) (M.dot x y) := by
            simp only [hdot_assoc]
        _ = ebar := hclaim34 (hdot_ne_zero hx0 hy0) hxy1 hxye
        _ = M.dot ebar (M.dot ebar ebar) := by rw [hebar_sq, hdot_one_right]
        _ = M.dot ebar (M.dot (M.dot x x) (M.dot y y)) := by
            rw [hclaim34 hx0 hx1 hxe, hclaim34 hy0 hy1 hye]
        _ = M.dot x (M.dot (M.dot ebar (M.dot x y)) y) := by
            rw [← hdot_assoc ebar (M.dot x x), ← hdot_assoc ebar x x, ← hclaim33 x,
              hdot_assoc x ebar x, hdot_assoc x (M.dot ebar x), ← hdot_assoc ebar x,
              ← hdot_assoc (M.dot ebar x) y y, hdot_assoc ebar x y]
    exact hdot_right_cancel hy0 (hdot_left_cancel hx0 h1)
  -- Helper: x ∉ {0, 1, ebar} → inv x = ebar · x
  have hinv_eq_ebar : ∀ {x}, x ≠ M.zero → x ≠ M.one → x ≠ ebar → inv x = M.dot ebar x := by
    intro x hx0 hx1 hxe
    symm
    apply hinv_unique hx0
    rw [← hclaim33 x, ← hdot_assoc, hclaim34 hx0 hx1 hxe, hebar_sq]
  -- Pick a ∈ Δ \ {0, 1, ebar} and b ∈ Δ \ {0, 1, ebar, a, ebar · a}
  have hΔ7 : (7 : Cardinal.{u}) ≤ #(B.diag hAP) := by
    have h := h7 Δ (B.isLine_diag hAP)
    exact h
  have hex_not_mem_finset : ∀ (S : Finset (B.diag hAP)), S.card < 7 →
      ∃ x : B.diag hAP, x ∉ S := by
    intro S hSc
    by_contra hall
    push Not at hall
    have hle : #(B.diag hAP) ≤ (S.card : Cardinal.{u}) := by
      have hsub : (Set.univ : Set (B.diag hAP)) ⊆ (S : Set (B.diag hAP)) := fun x _ => hall x
      calc #(B.diag hAP) = #(Set.univ : Set (B.diag hAP)) := Cardinal.mk_univ.symm
        _ ≤ #(S : Set (B.diag hAP)) := Cardinal.mk_le_mk_of_subset hsub
        _ = S.card := Cardinal.mk_coe_finset
    have h7lt : (7 : Cardinal.{u}) < (7 : Cardinal.{u}) :=
      lt_of_le_of_lt (hΔ7.trans hle) (by exact_mod_cast hSc)
    exact lt_irrefl _ h7lt
  open Classical in
  obtain ⟨a, ha_not⟩ := hex_not_mem_finset {M.zero, M.one, ebar} (by
    calc ({M.zero, M.one, ebar} : Finset _).card ≤ 3 := by
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (by simp)))
      _ < 7 := by omega)
  have ha0 : a ≠ M.zero := fun h => ha_not (by simp [h])
  have ha1 : a ≠ M.one := fun h => ha_not (by simp [h])
  have hae : a ≠ ebar := fun h => ha_not (by simp [h])
  open Classical in
  obtain ⟨b, hb_not⟩ := hex_not_mem_finset {M.zero, M.one, ebar, a, M.dot ebar a} (by
    calc ({M.zero, M.one, ebar, a, M.dot ebar a} : Finset _).card ≤ 5 := by
          exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
                (le_trans (Finset.card_insert_le _ _) (by simp)))))))
      _ < 7 := by omega)
  have hb0 : b ≠ M.zero := fun h => hb_not (by simp [h])
  have hb1 : b ≠ M.one := fun h => hb_not (by simp [h])
  have hbe : b ≠ ebar := fun h => hb_not (by simp [h])
  have hba : b ≠ a := fun h => hb_not (by simp [h])
  have hbea : b ≠ M.dot ebar a := fun h => hb_not (by simp [h])
  have hab1 : M.dot a b ≠ M.one := fun h1 => by
    have h2 := hinv_unique ha0 h1
    rw [hinv_eq_ebar ha0 ha1 hae] at h2
    exact hbea h2
  have habe : M.dot a b ≠ ebar := fun he => by
    have h1 : M.dot a b = M.dot a a := he.trans (hclaim34 ha0 ha1 hae).symm
    exact hba (hdot_left_cancel ha0 h1)
  have hba_eq : M.dot b a = M.dot ebar (M.dot a b) :=
    hclaim35 ha0 hb0 ha1 hae hb1 hbe hab1 habe
  have hab_ne_ba : M.dot a b ≠ M.dot b a := by
    intro heq
    rw [hba_eq] at heq
    exact hebar_ne_one (hdot_right_cancel (hdot_ne_zero ha0 hb0)
      (heq.symm.trans (hdot_one_left _).symm))
  -- Show every element of Δ is in {0, 1, ebar, a, ebar·a, b, ebar·b, a·b, ebar·(a·b)}
  let G : Set (B.diag hAP) :=
    {M.zero, M.one, ebar, a, M.dot ebar a, b, M.dot ebar b, M.dot a b, M.dot ebar (M.dot a b)}
  have hG_univ : G = Set.univ := by
    by_contra hne
    obtain ⟨c, hcG⟩ : ∃ c : B.diag hAP, c ∉ G := by
      by_contra hall; push Not at hall
      exact hne (Set.eq_univ_iff_forall.mpr hall)
    have hc0 : c ≠ M.zero := fun h => hcG (by simp [G, h])
    have hc1 : c ≠ M.one := fun h => hcG (by simp [G, h])
    have hce : c ≠ ebar := fun h => hcG (by simp [G, h])
    have hconj : ∀ {x}, x ≠ M.zero → x ≠ M.one → x ≠ ebar →
        M.dot c x ≠ M.one → M.dot c x ≠ ebar →
        M.dot c (M.dot x (inv c)) = inv x := by
      intro x hx0 hx1 hxe hcx1 hcxe
      have h1 : M.dot x c = M.dot ebar (M.dot c x) := hclaim35 hc0 hx0 hc1 hce hx1 hxe hcx1 hcxe
      have h2 : M.dot c (M.dot x (inv c)) = M.dot ebar x := by
        calc M.dot c (M.dot x (inv c)) = M.dot (M.dot ebar (M.dot x c)) (inv c) := by
              rw [h1, ← hdot_assoc ebar ebar, hebar_sq, hdot_one_left, hdot_assoc]
          _ = M.dot ebar (M.dot x (M.dot c (inv c))) := by simp only [hdot_assoc]
          _ = M.dot ebar x := by rw [hdot_inv hc0, hdot_one_right]
      exact h2.trans (hinv_eq_ebar hx0 hx1 hxe).symm
    have hca1 : M.dot c a ≠ M.one := fun h => hcG (by
      have h1 : c = inv a := hdot_right_cancel ha0 (h.trans (hinv_dot ha0).symm)
      rw [h1, hinv_eq_ebar ha0 ha1 hae]; simp [G])
    have hcae : M.dot c a ≠ ebar := fun h => hcG (by
      have h1 : c = a := hdot_right_cancel ha0 (h.trans (hclaim34 ha0 ha1 hae).symm)
      rw [h1]; simp [G])
    have hcb1 : M.dot c b ≠ M.one := fun h => hcG (by
      have h1 : c = inv b := hdot_right_cancel hb0 (h.trans (hinv_dot hb0).symm)
      rw [h1, hinv_eq_ebar hb0 hb1 hbe]; simp [G])
    have hcbe : M.dot c b ≠ ebar := fun h => hcG (by
      have h1 : c = b := hdot_right_cancel hb0 (h.trans (hclaim34 hb0 hb1 hbe).symm)
      rw [h1]; simp [G])
    have hcab1 : M.dot c (M.dot a b) ≠ M.one := fun h => hcG (by
      have h1 : c = inv (M.dot a b) :=
        hdot_right_cancel (hdot_ne_zero ha0 hb0) (h.trans (hinv_dot (hdot_ne_zero ha0 hb0)).symm)
      rw [h1, hinv_eq_ebar (hdot_ne_zero ha0 hb0) hab1 habe]; simp [G])
    have hcabe : M.dot c (M.dot a b) ≠ ebar := fun h => hcG (by
      have h1 : c = M.dot a b := hdot_right_cancel (hdot_ne_zero ha0 hb0)
        (h.trans (hclaim34 (hdot_ne_zero ha0 hb0) hab1 habe).symm)
      rw [h1]; simp [G])
    have hca := hconj ha0 ha1 hae hca1 hcae
    have hcb := hconj hb0 hb1 hbe hcb1 hcbe
    have hcab := hconj (hdot_ne_zero ha0 hb0) hab1 habe hcab1 hcabe
    have heq_inv : inv (M.dot a b) = inv (M.dot b a) := by
      calc inv (M.dot a b) = M.dot c (M.dot (M.dot a b) (inv c)) := hcab.symm
        _ = M.dot (M.dot c (M.dot a (inv c))) (M.dot c (M.dot b (inv c))) := by
            simp only [hdot_assoc]
            rw [← hdot_assoc (inv c) c, hinv_dot hc0, hdot_one_left]
        _ = M.dot (inv a) (inv b) := by rw [hca, hcb]
        _ = inv (M.dot b a) := (hinv_mul hb0 ha0).symm
    have heq_ab : M.dot a b = M.dot b a := by
      rw [← hinv_inv (hdot_ne_zero ha0 hb0), ← hinv_inv (hdot_ne_zero hb0 ha0), heq_inv]
    exact hab_ne_ba heq_ab
  -- Show the 9 elements of G are pairwise distinct, so #(B.diag hAP) = 9
  have hcard9 : #(B.diag hAP) = 9 := by
    let f : Fin 9 → B.diag hAP
      | 0 => M.zero
      | 1 => M.one
      | 2 => ebar
      | 3 => a
      | 4 => M.dot ebar a
      | 5 => b
      | 6 => M.dot ebar b
      | 7 => M.dot a b
      | 8 => M.dot ebar (M.dot a b)
    have hsurj : Function.Surjective f := by
      intro x
      have hx : x ∈ G := hG_univ ▸ Set.mem_univ x
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
    have hne_mul_ebar : ∀ {x}, x ≠ M.zero → M.dot ebar x ≠ x := fun hx heq =>
      hebar_ne_one (hdot_right_cancel hx (heq.trans (hdot_one_left _).symm))
    have hea0 : M.dot ebar a ≠ M.zero := hdot_ne_zero hebar_ne_zero ha0
    have hea1 : M.dot ebar a ≠ M.one := fun h =>
      hae (hdot_left_cancel hebar_ne_zero (h.trans hebar_sq.symm))
    have heae : M.dot ebar a ≠ ebar := fun h =>
      ha1 (hdot_left_cancel hebar_ne_zero (h.trans (hdot_one_right ebar).symm))
    have heb0 : M.dot ebar b ≠ M.zero := hdot_ne_zero hebar_ne_zero hb0
    have heb1 : M.dot ebar b ≠ M.one := fun h =>
      hbe (hdot_left_cancel hebar_ne_zero (h.trans hebar_sq.symm))
    have hebe : M.dot ebar b ≠ ebar := fun h =>
      hb1 (hdot_left_cancel hebar_ne_zero (h.trans (hdot_one_right ebar).symm))
    have hab0 : M.dot a b ≠ M.zero := hdot_ne_zero ha0 hb0
    have heab0 : M.dot ebar (M.dot a b) ≠ M.zero := hdot_ne_zero hebar_ne_zero hab0
    have heab1 : M.dot ebar (M.dot a b) ≠ M.one := fun h =>
      habe (hdot_left_cancel hebar_ne_zero (h.trans hebar_sq.symm))
    have heabe : M.dot ebar (M.dot a b) ≠ ebar := fun h =>
      hab1 (hdot_left_cancel hebar_ne_zero (h.trans (hdot_one_right ebar).symm))
    have hmul_ebar_inj : ∀ {x y}, M.dot ebar x = M.dot ebar y → x = y :=
      hdot_left_cancel hebar_ne_zero
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp only [f] at hij ⊢
      all_goals exfalso
      · exact M.zero_ne_one hij
      · exact hebar_ne_zero hij.symm
      · exact ha0 hij.symm
      · exact hea0 hij.symm
      · exact hb0 hij.symm
      · exact heb0 hij.symm
      · exact hab0 hij.symm
      · exact heab0 hij.symm
      · exact M.zero_ne_one hij.symm
      · exact hebar_ne_one hij.symm
      · exact ha1 hij.symm
      · exact hea1 hij.symm
      · exact hb1 hij.symm
      · exact heb1 hij.symm
      · exact hab1 hij.symm
      · exact heab1 hij.symm
      · exact hebar_ne_zero hij
      · exact hebar_ne_one hij
      · exact hae hij.symm
      · exact heae hij.symm
      · exact hbe hij.symm
      · exact hebe hij.symm
      · exact habe hij.symm
      · exact heabe hij.symm
      · exact ha0 hij
      · exact ha1 hij
      · exact hae hij
      · exact hne_mul_ebar ha0 hij.symm
      · exact hba hij.symm
      · exact hbea (by
          have := congrArg (M.dot ebar) hij
          rw [← hdot_assoc, hebar_sq, hdot_one_left] at this
          exact this.symm)
      · exact hb1 (hdot_left_cancel ha0 (hij.symm.trans (hdot_one_right a).symm))
      · exact hbe (hdot_left_cancel ha0 (by
          have h1 := congrArg (M.dot ebar) hij
          rw [← hdot_assoc, hebar_sq, hdot_one_left, ← hclaim33 a] at h1
          exact h1.symm))
      · exact hea0 hij
      · exact hea1 hij
      · exact heae hij
      · exact hne_mul_ebar ha0 hij
      · exact hbea hij.symm
      · exact hba (hmul_ebar_inj hij.symm)
      · exact hbe (hdot_left_cancel ha0 (by
          rw [← hclaim33 a] at hij
          exact hij.symm))
      · exact hb1 (hdot_left_cancel ha0 (by
          have := hmul_ebar_inj hij
          exact this.symm.trans (hdot_one_right a).symm))
      · exact hb0 hij
      · exact hb1 hij
      · exact hbe hij
      · exact hba hij
      · exact hbea hij
      · exact hne_mul_ebar hb0 hij.symm
      · exact ha1 (hdot_right_cancel hb0 (hij.symm.trans (hdot_one_left b).symm))
      · exact hea1 (hdot_right_cancel hb0 (by
          rw [← hdot_assoc] at hij
          exact hij.symm.trans (hdot_one_left b).symm))
      · exact heb0 hij
      · exact heb1 hij
      · exact hebe hij
      · exact hbea (by
          have := congrArg (M.dot ebar) hij
          rw [← hdot_assoc, hebar_sq, hdot_one_left] at this
          exact this)
      · exact hba (hmul_ebar_inj hij)
      · exact hne_mul_ebar hb0 hij
      · exact hae (hdot_right_cancel hb0 hij.symm)
      · exact ha1 (hdot_right_cancel hb0 ((hmul_ebar_inj hij).symm.trans (hdot_one_left b).symm))
      · exact hab0 hij
      · exact hab1 hij
      · exact habe hij
      · exact hb1 (hdot_left_cancel ha0 (hij.trans (hdot_one_right a).symm))
      · exact hbe (hdot_left_cancel ha0 (hij.trans (hclaim33 a).symm))
      · exact ha1 (hdot_right_cancel hb0 (hij.trans (hdot_one_left b).symm))
      · exact hae (hdot_right_cancel hb0 hij)
      · exact hne_mul_ebar hab0 hij.symm
      · exact heab0 hij
      · exact heab1 hij
      · exact heabe hij
      · exact heb1 (hdot_left_cancel ha0 (by
          rw [← hdot_assoc, ← hclaim33 a, hdot_assoc] at hij
          exact hij.trans (hdot_one_right a).symm))
      · exact hb1 (hdot_left_cancel ha0 ((hmul_ebar_inj hij).trans (hdot_one_right a).symm))
      · exact hea1 (hdot_right_cancel hb0 (by
          rw [← hdot_assoc] at hij
          exact hij.trans (hdot_one_left b).symm))
      · exact ha1 (hdot_right_cancel hb0 ((hmul_ebar_inj hij).trans (hdot_one_left b).symm))
      · exact hne_mul_ebar hab0 hij
    calc #(B.diag hAP) = #(ULift.{u} (Fin 9)) :=
          Cardinal.mk_congr ((Equiv.ofBijective f ⟨hinj, hsurj⟩).symm.trans Equiv.ulift.symm)
      _ = 9 := by simp
  obtain ⟨μ, h2⟩ := isKBalanced_two_of_isAffine hAP.isAffine
  have hμ9 : μ = 9 := (h2.mk_line (B.isLine_diag hAP)).symm.trans hcard9
  have h2_9 : IsKBalancedWith X 2 9 := hμ9 ▸ h2
  have hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  have hbd10 : #(Boundary X) = 10 := by
    rw [mk_boundary_of_isPlaneLiner hAffSp hAP.isPlaneLiner h2_9]
    norm_num
  have hF10 : #(hyperscaleFigure X) = 10 := by
    have hbij : Function.Bijective (fun p : hyperscaleFigure X => p.1.1) := by
      constructor
      · intro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
        dsimp only at heq
        subst heq
        exact Subtype.ext (Prod.ext rfl (hinv.1 a₁ b₁ b₂ h₁ h₂))
      · intro x
        have hx : x ∈ Prod.fst '' hyperscaleFigure X := hdom ▸ Set.mem_univ x
        rcases hx with ⟨⟨y, z⟩, hyz, rfl⟩
        exact ⟨⟨(y, z), hyz⟩, rfl⟩
    calc #(hyperscaleFigure X) = #(Boundary X) := Cardinal.mk_congr (Equiv.ofBijective _ hbij)
      _ = 10 := hbd10
  exact ⟨h2_9, hbd10, hF10⟩

end Ostrom

section HyperscaleFigureClassification

variable {X : Type u} [Liner X]

/-- Theorem 33.6.5: For every affine plane `X`, one of the following 7 cases holds:
(1) `(0, 0)`: `F_X = ∅`;
(2) `(1, 1)`: `F_X = {(h, v)}` for distinct `h, v`;
(3) `(1, 2)`: `F_X = {d} × (∂X \ {d})`;
(4) `(2, 1)`: `F_X = (∂X \ {d}) × {d}`;
(5) `(2, 2)`: `F_X = {(d, d'), (d', d)}` for distinct `d, d'`;
(6) `(2, 2)`: `F_X` is an involution with `|F_X| = 10 = |∂X|`;
(7) `(2, 2)`: `F_X = {(d, d') | d ≠ d'}`. -/
theorem hyperscaleFigure_cases (hAP : IsAffinePlane X)
    (hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) :
    (hyperscaleFigureRank X = (0, 0) ∧ hyperscaleFigure X = ∅) ∨
    (hyperscaleFigureRank X = (1, 1) ∧
      ∃ h v : Boundary X, h ≠ v ∧ hyperscaleFigure X = {(h, v)}) ∨
    (hyperscaleFigureRank X = (1, 2) ∧
      ∃ d : Boundary X, hyperscaleFigure X = {p | p.1 = d ∧ p.2 ≠ d}) ∨
    (hyperscaleFigureRank X = (2, 1) ∧
      ∃ d : Boundary X, hyperscaleFigure X = {p | p.1 ≠ d ∧ p.2 = d}) ∨
    (hyperscaleFigureRank X = (2, 2) ∧
      ∃ d d' : Boundary X, d ≠ d' ∧ hyperscaleFigure X = {(d, d'), (d', d)}) ∨
    (hyperscaleFigureRank X = (2, 2) ∧
      IsRelInvolution (hyperscaleFigure X) ∧
      #(hyperscaleFigure X) = 10 ∧ #(Boundary X) = 10) ∨
    (hyperscaleFigureRank X = (2, 2) ∧
      hyperscaleFigure X = {p | p.1 ≠ p.2}) := by
  have hSmall5 : ¬ IsLong X 5 → IsDesarguesian X := fun h5 =>
    hSmall7 fun h7 => h5 fun L hL => le_trans (by norm_num) (h7 L hL)
  by_cases hDes : IsDesarguesian X
  · right; right; right; right; right; right
    have hF := (hyperscaleTrace_and_figure_of_isDesarguesian hAP hDes).2
    obtain ⟨B⟩ := hAP.exists_base
    obtain ⟨d₁, d₂, _, _, _, _, h12, _, _⟩ :=
      exists_three_boundary_ne hAP (hAP.direction B.isLine_vertAxis)
    have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 2 :=
      (dirFamilyRank_eq_two_iff _).mpr ⟨d₁, ⟨(d₁, d₂), hF ▸ h12, rfl⟩,
        d₂, ⟨(d₂, d₁), hF ▸ h12.symm, rfl⟩, h12⟩
    have hrng2 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 2 :=
      (dirFamilyRank_eq_two_iff _).mpr ⟨d₂, ⟨(d₁, d₂), hF ▸ h12, rfl⟩,
        d₁, ⟨(d₂, d₁), hF ▸ h12.symm, rfl⟩, h12.symm⟩
    exact ⟨Prod.ext hdom2 hrng2, hF⟩
  · by_cases h0 : hyperscaleFigure X = ∅
    · left
      have hdom0 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 0 :=
        (dirFamilyRank_eq_zero_iff _).mpr (by rw [h0, Set.image_empty])
      have hrng0 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 0 :=
        (dirFamilyRank_eq_zero_iff _).mpr (by rw [h0, Set.image_empty])
      exact ⟨Prod.ext hdom0 hrng0, h0⟩
    · by_cases h1 : ∃ p, hyperscaleFigure X = {p}
      · right; left
        rcases h1 with ⟨⟨h, v⟩, hF⟩
        have hhv : h ≠ v := fun heq =>
          hyperscaleFigure_irrefl (heq ▸ hF ▸ Set.mem_singleton (h, v))
        have hdom1 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 1 :=
          (dirFamilyRank_eq_one_iff _).mpr ⟨h, by rw [hF, Set.image_singleton]⟩
        have hrng1 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 1 :=
          (dirFamilyRank_eq_one_iff _).mpr ⟨v, by rw [hF, Set.image_singleton]⟩
        exact ⟨Prod.ext hdom1 hrng1, h, v, hhv, hF⟩
      · by_cases h2 : #(hyperscaleFigure X) = 2
        · right; right; right; right; left
          obtain ⟨d, d', hdd', hF⟩ := hyperscaleFigure_of_mk_eq_two hAP hSmall5 h2
          have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 2 :=
            (dirFamilyRank_eq_two_iff _).mpr ⟨d, ⟨(d, d'), hF ▸ Set.mem_insert _ _, rfl⟩,
              d', ⟨(d', d), hF ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩, hdd'⟩
          have hrng2 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 2 :=
            (dirFamilyRank_eq_two_iff _).mpr ⟨d', ⟨(d, d'), hF ▸ Set.mem_insert _ _, rfl⟩,
              d, ⟨(d', d), hF ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩, hdd'.symm⟩
          exact ⟨Prod.ext hdom2 hrng2, d, d', hdd', hF⟩
        · by_cases hfun : IsRelFun (hyperscaleFigure X)
          · by_cases hinj : IsRelFun (relInv (hyperscaleFigure X))
            · -- F_X is an injective function of size ≥ 3
              right; right; right; right; right; left
              have h3 : (2 : Cardinal.{u}) < #(hyperscaleFigure X) := by
                have hge2 : (2 : Cardinal.{u}) ≤ #(hyperscaleFigure X) := by
                  obtain ⟨p₁, hp₁⟩ := Set.nonempty_iff_ne_empty.mpr h0
                  have hex : ∃ p₂ ∈ hyperscaleFigure X, p₂ ≠ p₁ := by
                    by_contra hall; push Not at hall
                    exact h1 ⟨p₁, Set.ext fun p => ⟨fun hp => hall p hp, fun hp => hp ▸ hp₁⟩⟩
                  obtain ⟨p₂, hp₂, hne⟩ := hex
                  rw [← mk_pair_eq_two hne.symm]
                  exact Cardinal.mk_le_mk_of_subset (Set.pair_subset hp₁ hp₂)
                exact lt_of_le_of_ne hge2 (Ne.symm h2)
              obtain ⟨⟨v, h⟩, h1', ⟨v', h'⟩, h2', hne⟩ := exists_pair_ne_of_two_le_mk (le_of_lt h3)
              obtain ⟨⟨v'', h''⟩, h3', hne1, hne2⟩ :=
                exists_third_ne_of_two_lt_mk h3 (v, h) (v', h')
              have hex_disj : ∃ a b a' b', (a, b) ∈ hyperscaleFigure X ∧
                  (a', b') ∈ hyperscaleFigure X ∧ a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' := by
                by_cases hdisj : v ≠ v' ∧ v ≠ h' ∧ h ≠ v' ∧ h ≠ h'
                · exact ⟨v, h, v', h', h1', h2', hdisj⟩
                · have hshare : v = v' ∨ v = h' ∨ h = v' ∨ h = h' := by tauto
                  rcases pair_eq_of_injective_hyperscaleFigure hAP hfun hinj h1' h2' hshare with
                    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact (hne rfl).elim
                  · refine ⟨v, h, v'', h'', h1', h3', ?_, ?_, ?_, ?_⟩
                    · intro heq; subst heq
                      exact hne1 (Prod.ext rfl (hfun v h'' h h3' h1'))
                    · intro heq; subst heq
                      exact hne2 (Prod.ext (hinj v v'' h h3' h2') rfl)
                    · intro heq; subst heq
                      exact hne2 (Prod.ext rfl (hfun h h'' v h3' h2'))
                    · intro heq; subst heq
                      exact hne1 (Prod.ext (hinj h v'' v h3' h1') rfl)
              obtain ⟨a, b, a', b', hab, ha'b', hdisj⟩ := hex_disj
              obtain ⟨_, _, _, hdom, hrng⟩ := full_dom_rng_of_injective_gt_two hAP hab ha'b' hdisj
              have hinv :=
                isRelInvolution_of_injective_dom_eq_rng hAP hfun hinj (hdom.trans hrng.symm)
              obtain ⟨_, hbd10, hF10⟩ := ostrom_involution_order_nine hAP hSmall7 hinv hdom
              have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 2 :=
                (dirFamilyRank_eq_two_iff _).mpr ⟨a, hdom ▸ Set.mem_univ a,
                  a', hdom ▸ Set.mem_univ a', hdisj.1⟩
              have hrng2 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 2 :=
                (dirFamilyRank_eq_two_iff _).mpr ⟨b, hrng ▸ Set.mem_univ b,
                  b', hrng ▸ Set.mem_univ b', hdisj.2.2.2⟩
              exact ⟨Prod.ext hdom2 hrng2, hinv, hF10, hbd10⟩
            · -- F_X⁻¹ is not a function
              right; right; right; left
              obtain ⟨d, hF⟩ := hyperscaleFigure_of_not_inv_isRelFun hAP hSmall5 hDes hinj
              obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP d
              have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 2 :=
                (dirFamilyRank_eq_two_iff _).mpr ⟨d₁, ⟨(d₁, d), hF ▸ ⟨hd₁, rfl⟩, rfl⟩,
                  d₂, ⟨(d₂, d), hF ▸ ⟨hd₂, rfl⟩, rfl⟩, h12⟩
              have hrng1 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 1 :=
                (dirFamilyRank_eq_one_iff _).mpr ⟨d, Set.ext fun x => by
                  constructor
                  · rintro ⟨⟨a, b⟩, hab, rfl⟩
                    rw [hF] at hab; exact hab.2
                  · rintro rfl; exact ⟨(d₁, _), hF ▸ ⟨hd₁, rfl⟩, rfl⟩⟩
              exact ⟨Prod.ext hdom2 hrng1, d, hF⟩
          · -- F_X is not a function
            right; right; left
            obtain ⟨d, hF⟩ := hyperscaleFigure_of_not_isRelFun hAP hSmall5 hDes hfun
            obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP d
            have hdom1 : dirFamilyRank (Prod.fst '' hyperscaleFigure X) = 1 :=
              (dirFamilyRank_eq_one_iff _).mpr ⟨d, Set.ext fun x => by
                constructor
                · rintro ⟨⟨a, b⟩, hab, rfl⟩
                  rw [hF] at hab; exact hab.1
                · rintro rfl; exact ⟨(_, d₁), hF ▸ ⟨rfl, hd₁⟩, rfl⟩⟩
            have hrng2 : dirFamilyRank (Prod.snd '' hyperscaleFigure X) = 2 :=
              (dirFamilyRank_eq_two_iff _).mpr ⟨d₁, ⟨(d, d₁), hF ▸ ⟨rfl, hd₁⟩, rfl⟩,
                d₂, ⟨(d, d₂), hF ▸ ⟨rfl, hd₂⟩, rfl⟩, h12⟩
            exact ⟨Prod.ext hdom1 hrng2, d, hF⟩

end HyperscaleFigureClassification

end Liner
