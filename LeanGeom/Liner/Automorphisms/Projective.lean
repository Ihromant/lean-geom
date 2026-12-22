import Mathlib.Order.Zorn
import LeanGeom.Liner.Automorphisms.Hyperfixed

/-!
# Central and Hyperfixed Automorphisms of Projective Spaces (Chapter 12, §12.6)

Formalizes §12.6:
- `isCentral_iff_isHyperfixed_of_isProjective` (Thm 12.6.1, Claims 12.6.2–12.6.5)
- `isHyperfixed_iff_isCentral_or_isParacentral_of_isCompletelyRegular` (Cor 12.6.6)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Theorem 12.6.1 (Claims 12.6.2–12.6.5) -/

/-- Helper: every ranked liner of rank `≥ 1` (in particular, rank `≥ 3`) has a hyperplane. -/
private theorem exists_isHyperplane_of_isRanked (hRk : IsRanked X)
    (hne : Nonempty X) : ∃ H : Set X, IsHyperplane H Set.univ := by
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hRk
  obtain ⟨M, _, hM⟩ :=
    exists_maximal_relIndependent (∅ : Set X) (Set.univ : Set X) (Set.empty_subset _)
      (fun _ h => h.elim)
  have hMne : M.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM
    rw [hemp, Set.union_empty, flatHull_empty] at hsub
    exact hsub (Set.mem_univ (Classical.arbitrary X))
  obtain ⟨m, hmM⟩ := hMne
  let H : Set X := flatHull (M \ {m})
  have hHflat : IsFlat H := isFlat_flatHull _
  have hm_notH : m ∉ H := by
    have := hM.2.1 m hmM
    rwa [Set.empty_union] at this
  have hHne : H ≠ Set.univ := fun h => hm_notH (h ▸ Set.mem_univ m)
  have huniv_sub : (Set.univ : Set X) ⊆ flatHull (H ∪ {m}) := by
    have h1 := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM
    rw [Set.empty_union] at h1
    refine h1.trans (flatHull_minimal (isFlat_flatHull _) fun x hxM => ?_)
    by_cases hxm : x = m
    · subst hxm; exact subset_flatHull _ (Or.inr rfl)
    · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hxM, hxm⟩))
  have hrel_le : relRank H Set.univ ≤ 1 :=
    (relRank_le_mk_of_subset huniv_sub).trans (by simp)
  have hrel_pos : (0 : Cardinal.{u}) < relRank H Set.univ := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    obtain ⟨C, hCsub, hCcard⟩ := exists_set_mk_eq_relRank H Set.univ
    rw [h0, Cardinal.mk_eq_zero_iff, Set.isEmpty_coe_sort] at hCcard
    rw [hCcard, Set.union_empty, flatHull_eq_self hHflat] at hCsub
    exact hHne (Set.Subset.antisymm (Set.subset_univ _) hCsub)
  have hrel1 : relRank H Set.univ = 1 := by
    simpa using cardinal_eq_succ_of_lt_of_le (n := 0) (by simpa using hrel_pos)
      (by simpa using hrel_le)
  exact ⟨H, isHyperplane_of_relRank_eq_one isFlat_univ hHflat (Set.subset_univ H)
    (hRk.isKRanked _) hrel1⟩

/-- Claim 12.6.2: If `A` is a central automorphism of a projective liner `X`, then `fixSet A`
meets every line `L`. -/
private theorem claim_12_6_2 (hProj : IsProjective X) {A : LinerEquiv X X} {c : X}
    (hc : IsCentre A c) {L : Set X} (hL : IsLine L) : (L ∩ fixSet A).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hcL : c ∉ L := fun h => not_mem_of_inter_eq_empty hemp h hc.apply_self
  obtain ⟨x, hxL, y, hyL, hxy⟩ := hL.exists_two_ne
  let P := flatHull (insert c L)
  have hP : IsPlane P := isPlane_flatHull_insert hL hcL
  have hLsub : L ⊆ P := fun z hz => subset_flatHull _ (Or.inr hz)
  have hALsub : A '' L ⊆ P := by
    rw [← hL.line_eq hxL hyL hxy, A.image_line x y]
    have hAx : A x ∈ P := isFlat_flatHull _ x (hLsub hxL) c (subset_flatHull _ (Or.inl rfl))
      (hc x ▸ ⟨x, pair_subset_line x c (Or.inl rfl), rfl⟩)
    have hAy : A y ∈ P := isFlat_flatHull _ y (hLsub hyL) c (subset_flatHull _ (Or.inl rfl))
      (hc y ▸ ⟨y, pair_subset_line y c (Or.inl rfl), rfl⟩)
    exact isFlat_flatHull _ (A x) hAx (A y) hAy
  obtain ⟨o, hoL, hoAL⟩ := hProj.inter_nonempty_of_subset_plane hP hL
    ((A.isLine_image_iff L).mpr hL) hLsub hALsub
  have hAo_ne : A o ≠ o := fun h => not_mem_of_inter_eq_empty hemp hoL h
  have hAo_AL : A o ∈ A '' L := ⟨o, hoL, rfl⟩
  have hAL_eq : line o (A o) = A '' L :=
    ((A.isLine_image_iff L).mpr hL).line_eq hoAL hAo_AL hAo_ne.symm
  have hc_AL : c ∈ A '' L := by
    rw [← hAL_eq]
    exact mem_line_right_of_mem (hc o ▸ ⟨o, pair_subset_line o c (Or.inl rfl), rfl⟩) hAo_ne.symm
  obtain ⟨z, hzL, hzc⟩ := hc_AL
  exact hcL (A.injective (hzc.trans hc.apply_self.symm) ▸ hzL)

/-- Claim 12.6.3: If `c` is a centre of `A`, `x, y ∈ fixSet A`, and `c ∉ line x y`, then
`line x y ⊆ fixSet A`. -/
private theorem claim_12_6_3 {A : LinerEquiv X X} {c : X} (hc : IsCentre A c)
    {x y : X} (hx : x ∈ fixSet A) (hy : y ∈ fixSet A) (hc_not : c ∉ line x y) :
    line x y ⊆ fixSet A := by
  intro z hz
  have hAxy : A '' line x y = line x y := by rw [A.image_line x y, hx, hy]
  have hAz1 : A z ∈ line x y := hAxy ▸ ⟨z, hz, rfl⟩
  have hAz2 : A z ∈ line z c := hc z ▸ ⟨z, pair_subset_line z c (Or.inl rfl), rfl⟩
  by_contra hne
  have hline : line x y = line z c := by
    rw [← line_eq_of_mem hz hAz1 (Ne.symm hne),
      line_eq_of_mem (pair_subset_line z c (Or.inl rfl)) hAz2 (Ne.symm hne)]
  exact hc_not (hline ▸ pair_subset_line z c (Or.inr rfl))

/-- Claim 12.6.4: If `A ≠ 1` is a central automorphism of a projective liner `X` with centre `c`
and `line x c ⊆ fixSet A` for every `x ∈ fixSet A`, then `fixSet A` is a hyperplane in `X`. -/
private theorem claim_12_6_4 (hProj : IsProjective X) {A : LinerEquiv X X} (hne : A ≠ 1)
    {c : X} (hc : IsCentre A c) (hall : ∀ x ∈ fixSet A, line x c ⊆ fixSet A) :
    IsHyperplane (fixSet A) Set.univ := by
  have hflat : IsFlat (fixSet A) := by
    intro x hx y hy
    by_cases hc_xy : c ∈ line x y
    · by_cases hxc : x = c
      · subst hxc; rw [line_comm]; exact hall y hy
      · rw [← line_eq_of_mem (pair_subset_line x y (Or.inl rfl)) hc_xy hxc]
        exact hall x hx
    · exact claim_12_6_3 hc hx hy hc_xy
  have hne_univ : fixSet A ≠ Set.univ := fun h => hne (LinerEquiv.ext fun x => by
    have hx : x ∈ fixSet A := h ▸ Set.mem_univ x
    exact hx)
  refine ⟨hflat, isFlat_univ, ⟨Set.subset_univ _, fun h => hne_univ (Set.Subset.antisymm
    (Set.subset_univ _) h)⟩, fun C hC hsub _ => ?_⟩
  by_cases hCeq : C = fixSet A
  · exact Or.inl hCeq
  by_cases hCuniv : C = Set.univ
  · exact Or.inr hCuniv
  exfalso
  obtain ⟨x, hxC, hx_not⟩ : ∃ x ∈ C, x ∉ fixSet A := by
    by_contra h; push Not at h; exact hCeq (Set.Subset.antisymm h hsub)
  obtain ⟨y, hyC⟩ : ∃ y : X, y ∉ C := by
    by_contra h; push Not at h; exact hCuniv (Set.eq_univ_iff_forall.mpr h)
  have hxy : x ≠ y := fun h => hyC (h ▸ hxC)
  obtain ⟨z, hz_xy, hz_fix⟩ := claim_12_6_2 hProj hc ⟨x, y, hxy, rfl⟩
  have hzx : z ≠ x := fun h => hx_not (h ▸ hz_fix)
  exact hyC (hC x hxC z (hsub hz_fix) (mem_line_right_of_mem hz_xy hzx.symm))

/-- Claim 12.6.5: If `A ≠ 1` is a central automorphism of a projective space `X` with centre `c`
and `¬ line a c ⊆ fixSet A` for some `a ∈ fixSet A`, then `fixSet A \ {c}` is a hyperplane. -/
private theorem claim_12_6_5 (hProj : IsProjective X) (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hne : A ≠ 1) {c a : X} (hc : IsCentre A c)
    (ha : a ∈ fixSet A) (hnot : ¬ line a c ⊆ fixSet A) :
    IsHyperplane (fixSet A \ {c}) Set.univ := by
  have hSR : IsStronglyRegular X := isStronglyRegular_of_isProjective hProj
  have hReg : IsRegular X := isRegular_of_isStronglyRegular hSR
  have hPA : IsProaffine X := isProaffine_of_isProjective hProj
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  let 𝒮 : Set (Set X) := {F | IsFlat F ∧ a ∈ F ∧ F ⊆ fixSet A}
  have hchain : ∀ 𝒞 ⊆ 𝒮, IsChain (· ⊆ ·) 𝒞 → ∃ ub ∈ 𝒮, ∀ F ∈ 𝒞, F ⊆ ub := by
    intro 𝒞 h𝒞S hCh
    by_cases hemp : 𝒞.Nonempty
    · refine ⟨⋃₀ 𝒞, ⟨?_, ?_, ?_⟩, fun F hF => Set.subset_sUnion_of_mem hF⟩
      · intro x hx y hy
        obtain ⟨F₁, hF₁, hx₁⟩ := hx
        obtain ⟨F₂, hF₂, hy₂⟩ := hy
        rcases hCh.total hF₁ hF₂ with h12 | h21
        · exact (h𝒞S hF₂).1 x (h12 hx₁) y hy₂ |>.trans (Set.subset_sUnion_of_mem hF₂)
        · exact (h𝒞S hF₁).1 x hx₁ y (h21 hy₂) |>.trans (Set.subset_sUnion_of_mem hF₁)
      · obtain ⟨F, hF⟩ := hemp
        exact Set.subset_sUnion_of_mem hF (h𝒞S hF).2.1
      · intro x hx
        obtain ⟨F, hF, hxF⟩ := hx
        exact (h𝒞S hF).2.2 hxF
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      refine ⟨{a}, ⟨isFlat_singleton a, rfl, Set.singleton_subset_iff.mpr ha⟩, fun F hF => ?_⟩
      rw [hemp] at hF; exact hF.elim
  obtain ⟨M, hM, hMax⟩ := zorn_subset 𝒮 hchain
  have hcM : c ∉ M := fun hc_mem => hnot ((hM.1 a hM.2.1 c hc_mem).trans hM.2.2)
  obtain ⟨b, hb_ac, hb_not⟩ := Set.not_subset.mp hnot
  have hMc_univ : flatHull (insert c M) = Set.univ := by
    by_contra hne_univ
    obtain ⟨d, hd_not⟩ : ∃ d : X, d ∉ flatHull (insert c M) := by
      by_contra h; push Not at h; exact hne_univ (Set.eq_univ_iff_forall.mpr h)
    have hb_fl : b ∈ flatHull (insert c M) := isFlat_flatHull _ a
      (subset_flatHull _ (Or.inr hM.2.1)) c (subset_flatHull _ (Or.inl rfl)) hb_ac
    have hbd : b ≠ d := fun h => hd_not (h ▸ hb_fl)
    obtain ⟨e, he_bd, he_fix⟩ := claim_12_6_2 hProj hc ⟨b, d, hbd, rfl⟩
    have he_not_fl : e ∉ flatHull (insert c M) := by
      intro he_fl
      have hbe : b ≠ e := fun h => hb_not (h ▸ he_fix)
      exact hd_not (isFlat_flatHull _ b hb_fl e he_fl (mem_line_right_of_mem he_bd hbe))
    have heM : e ∉ M := fun h => he_not_fl (subset_flatHull _ (Or.inr h))
    have hsub_fix : flatHull (insert e M) ⊆ fixSet A := by
      rw [hSR M hM.1 ⟨a, hM.2.1⟩ e heM]
      intro z hz
      obtain ⟨x, hxM, t, ht, hz_xe⟩ := mem_lineUnion.mp hz
      rw [Set.mem_singleton_iff.mp ht] at hz_xe
      have hc_not_xe : c ∉ line x e := by
        intro hc_xe
        have hxc : x ≠ c := fun h => hcM (h ▸ hxM)
        exact he_not_fl (isFlat_flatHull _ x (subset_flatHull _ (Or.inr hxM)) c
          (subset_flatHull _ (Or.inl rfl)) (mem_line_right_of_mem hc_xe hxc))
      exact claim_12_6_3 hc (hM.2.2 hxM) he_fix hc_not_xe hz_xe
    have hM_sub : M ⊆ flatHull (insert e M) :=
      (Set.subset_insert e M).trans (subset_flatHull _)
    have hfl_mem : flatHull (insert e M) ∈ 𝒮 :=
      ⟨isFlat_flatHull _, hM_sub hM.2.1, hsub_fix⟩
    exact heM (hMax hfl_mem hM_sub (subset_flatHull _ (Set.mem_insert e M)))
  have hrel_le : relRank M Set.univ ≤ 1 := by
    refine (relRank_le_mk_of_subset (C := {c}) ?_).trans (by simp)
    rw [Set.union_singleton, hMc_univ]
  have hrel_pos : (0 : Cardinal.{u}) < relRank M Set.univ := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    obtain ⟨C, hCsub, hCcard⟩ := exists_set_mk_eq_relRank M Set.univ
    rw [h0, Cardinal.mk_eq_zero_iff, Set.isEmpty_coe_sort] at hCcard
    rw [hCcard, Set.union_empty, flatHull_eq_self hM.1] at hCsub
    exact hcM (hCsub (Set.mem_univ c))
  have hrel1 : relRank M Set.univ = 1 := by
    simpa using cardinal_eq_succ_of_lt_of_le (n := 0) (by simpa using hrel_pos)
      (by simpa using hrel_le)
  have hM_hyp : IsHyperplane M Set.univ :=
    isHyperplane_of_relRank_eq_one isFlat_univ hM.1 (Set.subset_univ M) (hRk.isKRanked _) hrel1
  have hM_eq : M = fixSet A \ {c} := by
    have hsub_sdiff := IsHyperfixed.fixSet_sdiff_subsingleton h3 hPA hReg hrk hne hM_hyp hM.2.2
    ext x
    constructor
    · intro hxM; exact ⟨hM.2.2 hxM, fun h => hcM (h ▸ hxM)⟩
    · rintro ⟨hx_fix, hxc⟩
      by_contra hxM
      exact hxc (hsub_sdiff ⟨hx_fix, hxM⟩ ⟨hc.apply_self, hcM⟩)
  exact hM_eq ▸ hM_hyp

/-- Theorem 12.6.1: An automorphism `A` of a projective space `X` (3-long projective liner of
rank `≥ 3`) is central if and only if `A` is hyperfixed. -/
theorem isCentral_iff_isHyperfixed_of_isProjective (hProj : IsProjective X) (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :
    IsCentral A ↔ IsHyperfixed A := by
  have hSR : IsStronglyRegular X := isStronglyRegular_of_isProjective hProj
  have hReg : IsRegular X := isRegular_of_isStronglyRegular hSR
  have hPA : IsProaffine X := isProaffine_of_isProjective hProj
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  have h3rk : IsKRanked X 3 := hRk.isKRanked 3
  constructor
  · intro hCen
    by_cases h1 : A = 1
    · subst h1
      have hne : Nonempty X := by
        by_contra h; rw [not_nonempty_iff] at h
        rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), rank_empty] at hrk
        exact absurd hrk (by norm_num)
      exact isHyperfixed_one (exists_isHyperplane_of_isRanked hRk hne)
    · obtain ⟨c, hc⟩ := hCen
      by_cases hall : ∀ x ∈ fixSet A, line x c ⊆ fixSet A
      · exact ⟨fixSet A, claim_12_6_4 hProj h1 hc hall, Set.Subset.rfl⟩
      · push Not at hall
        obtain ⟨a, ha, hnot⟩ := hall
        exact ⟨fixSet A \ {c}, claim_12_6_5 hProj h3 hrk h1 hc ha hnot, Set.sdiff_subset⟩
  · intro hHyp
    rcases hHyp.isCentral_or_isParacentral hPA hReg with hCen | hPara
    · exact hCen
    · by_contra hNotCen
      have hH : IsHyperplane (fixSet A) Set.univ := by
        by_contra hnot
        exact hNotCen (hHyp.isCentral_of_not_isHyperplane hPA hReg hnot)
      obtain ⟨x, hx⟩ : ∃ x : X, x ∉ fixSet A := by
        by_contra h; push Not at h
        exact hH.2.2.1.2 (Set.eq_univ_iff_forall.mpr h).symm.subset
      have hLx : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hx, rfl⟩
      have hLx_ne : line x (A x) ≠ Set.univ := by
        intro h
        have h2 : rank (line x (A x)) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLx).2
        rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
      obtain ⟨y, hy_notH, hy_notL⟩ :=
        exists_not_mem_two_proper_flats h3 hH.1 (isFlat_line x (A x)) hH.2.2.1.ne hLx_ne
      have hLy : IsLine (line y (A y)) := ⟨y, A y, Ne.symm hy_notH, rfl⟩
      have hpar : IsParallel (line x (A x)) (line y (A y)) :=
        hPara _ ⟨x, hx, rfl⟩ _ ⟨y, hy_notH, rfl⟩
      have ⟨hcop, hdisj_or⟩ := (isParallel_lines_iff h3rk hLx hLy).mp hpar
      have hdisj : Disjoint (line x (A x)) (line y (A y)) :=
        Set.disjoint_iff_inter_eq_empty.mpr (hdisj_or.resolve_left fun heq =>
          hy_notL (heq ▸ pair_subset_line y (A y) (Or.inl rfl)))
      have hskew : ∀ L Λ : Set X, IsLine L → IsLine Λ → Disjoint L Λ → rank (L ∪ Λ) = 4 :=
        (projective_tfae.out 4 3).mp hProj
      have hrk4 : rank (line x (A x) ∪ line y (A y)) = 4 := hskew _ _ hLx hLy hdisj
      rw [hrk4] at hcop
      exact absurd hcop (by norm_num)

/-! ### Corollary 12.6.6 -/

/-- Helper: if `Y` is a projective completion of a 3-long liner `S` with flat horizon
`Set.univ \ S`, and `H` is a hyperplane in `Y` meeting `S`, then `Subtype.val ⁻¹' H` is a
hyperplane in `S`. -/
private theorem isHyperplane_preimage_of_isProjectiveCompletion {Y : Type u} [Liner Y]
    {S : Set Y} (hPC : IsProjectiveCompletion S) (h3S : IsLong S 3)
    (hFlat : IsFlat (Set.univ \ S)) {H : Set Y} (hH : IsHyperplane H Set.univ)
    (hinter : (H ∩ S).Nonempty) : IsHyperplane ((Subtype.val : S → Y) ⁻¹' H) Set.univ := by
  let HS : Set S := (Subtype.val : S → Y) ⁻¹' H
  have hHS_flat : IsFlat HS := isFlat_preimage_of_isFlat hH.1
  have hHS_ne : HS ≠ Set.univ := by
    intro h
    have hSH : S ⊆ H := fun x hx => by
      have : (⟨x, hx⟩ : S) ∈ HS := h ▸ Set.mem_univ _
      exact this
    have huniv : (Set.univ : Set Y) ⊆ H :=
      flatHull_eq_univ_of_isCompletion hPC.1 ▸ flatHull_minimal hH.1 hSH
    exact hH.2.2.1.2 huniv
  have hH_eq : flatHull (Subtype.val '' HS) = H := by
    refine Set.Subset.antisymm (flatHull_minimal hH.1 (by rintro _ ⟨x, hx, rfl⟩; exact hx)) ?_
    intro y hyH
    by_cases hyS : y ∈ S
    · exact subset_flatHull _ ⟨⟨y, hyS⟩, hyH, rfl⟩
    · obtain ⟨o, hoH, hoS⟩ := hinter
      have hoy : o ≠ y := fun h => hyS (h ▸ hoS)
      have hLnot : ¬ line o y ⊆ flatHull (Set.univ \ S) := by
        rw [flatHull_eq_self hFlat]
        intro hsub; exact (hsub (pair_subset_line o y (Or.inl rfl))).2 hoS
      have hLpre : IsLine ((Subtype.val : S → Y) ⁻¹' line o y) :=
        isLine_preimage_of_isCompletion hPC.1 ⟨o, y, hoy, rfl⟩ hLnot
      obtain ⟨u, hu, v, hv, huv⟩ := hLpre.exists_two_ne
      have huH : u.1 ∈ H := hH.1 o hoH y hyH hu
      have hvH : v.1 ∈ H := hH.1 o hoH y hyH hv
      have hline : line u.1 v.1 = line o y :=
        line_eq_of_mem hu hv (fun h => huv (Subtype.ext h))
      exact isFlat_flatHull _ u.1 (subset_flatHull (Subtype.val '' HS) ⟨u, huH, rfl⟩)
        v.1 (subset_flatHull (Subtype.val '' HS) ⟨v, hvH, rfl⟩)
        (hline ▸ pair_subset_line o y (Or.inr rfl))
  refine ⟨hHS_flat, isFlat_univ, ⟨Set.subset_univ _, fun h => hHS_ne (Set.Subset.antisymm
    (Set.subset_univ _) h)⟩, fun C hC hsub _ => ?_⟩
  by_cases hCeq : C = HS
  · exact Or.inl hCeq
  · right
    obtain ⟨x, hxC, hx_not⟩ : ∃ x ∈ C, x ∉ HS := by
      by_contra h; push Not at h; exact hCeq (Set.Subset.antisymm h hsub)
    have hHsub : H ⊆ flatHull (Subtype.val '' C) :=
      hH_eq ▸ flatHull_mono (Set.image_mono hsub)
    have hfl_univ : flatHull (Subtype.val '' C) = Set.univ := by
      rcases hH.2.2.2 _ (isFlat_flatHull _) hHsub (Set.subset_univ _) with h | h
      · exfalso
        have hxH : x.1 ∈ H := h ▸ subset_flatHull (Subtype.val '' C) ⟨x, hxC, rfl⟩
        exact hx_not hxH
      · exact h
    have hC_eq := (flat_horizon_props hPC h3S hFlat).1 C
    rw [flatHull_eq_self hC, hfl_univ, Set.preimage_univ] at hC_eq
    exact hC_eq

/-- Corollary 12.6.6: An automorphism `A` of a non-affine completely regular space `X`
(3-long completely regular liner of rank `≥ 3`) is hyperfixed if and only if `A` is central
or paracentral. -/
theorem isHyperfixed_iff_isCentral_or_isParacentral_of_isCompletelyRegular
    (hCR : IsCompletelyRegular X) (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    (hNotAff : ¬ IsAffine X) (A : LinerEquiv X X) :
    IsHyperfixed A ↔ IsCentral A ∨ IsParacentral A := by
  have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
  have hPP : IsParaPlayfair X := isParaPlayfair_of_isCompletelyRegular hCR
  have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isParaPlayfair hPP)
  constructor
  · exact fun hHyp => hHyp.isCentral_or_isParacentral hPA hReg
  · intro hCP
    have h3rk : IsKRanked X 3 := hCR.1
    let : Liner (SpreadCompletion X) := spreadCompletionLiner h3rk
    let S : Set (SpreadCompletion X) := Set.range Sum.inl
    have hXne : Nonempty X := by
      by_contra h; rw [not_nonempty_iff] at h
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), rank_empty] at hrk
      exact absurd hrk (by norm_num)
    have hPC : IsProjectiveCompletion S :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3)
    let eXS : LinerEquiv X S :=
      { toEquiv :=
          { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
            invFun := fun s => Classical.choose s.2
            left_inv := fun x =>
              Sum.inl.inj (Classical.choose_spec (p := fun y => Sum.inl y = Sum.inl x) ⟨x, rfl⟩)
            right_inv := fun s => Subtype.ext (Classical.choose_spec s.2) }
        map_L_iff := by
          intro x y z
          change spreadL (Sum.inl x) (Sum.inl y) (Sum.inl z) ↔ L x y z
          rfl }
    have h3S : IsLong S 3 := fun L hL => by
      have h1 := h3 (eXS.symm '' L) ((eXS.symm.isLine_image_iff L).mpr hL)
      rwa [Cardinal.mk_image_eq eXS.symm.injective] at h1
    have h3rkS : IsKRanked S 3 :=
      (isKRanked_iff_hasKExchange 3).mpr
        ((hasKExchange_iff_of_equiv eXS 3).mp ((isKRanked_iff_hasKExchange 3).mp h3rk))
    have hrkS : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set S) := by
      have h1 : rank (eXS '' (Set.univ : Set X)) = rank (Set.univ : Set X) :=
        eXS.rank_image Set.univ
      rw [Set.image_univ_of_surjective eXS.surjective] at h1
      rwa [h1]
    have hrkY : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (SpreadCompletion X)) := by
      rw [← rank_eq_of_isProjectiveCompletion hPC h3S]; exact hrkS
    have hFlat : IsFlat (Set.univ \ S) := by
      have heq : (Set.univ \ S : Set (SpreadCompletion X)) = Sum.inr '' Set.univ := by
        ext p
        cases p with
        | inl x => simp [S]
        | inr d => simp [S]
      rw [heq]; exact isFlat_boundary h3rk
    obtain ⟨E, hE_eq, _⟩ := existsUnique_spreadCompletion_equiv h3rk h3rk A
    have hES : E '' S = S := by
      ext p; simp only [Set.mem_image, S, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨A x, (hE_eq x).symm⟩
      · rintro ⟨x, rfl⟩; exact ⟨Sum.inl (A.symm x), ⟨A.symm x, rfl⟩, by
          rw [hE_eq, A.apply_symm_apply]⟩
    let R : LinerEquiv S S := E.restrictSubliner S hES
    have hR_conj : ∀ x : X, R (eXS x) = eXS (A x) := fun x => Subtype.ext (hE_eq x)
    have hCP_R : IsCentral R ∨ IsParacentral R := by
      rcases hCP with ⟨c, hc⟩ | hPara
      · left
        refine ⟨eXS c, fun s => ?_⟩
        obtain ⟨x, rfl⟩ := eXS.surjective s
        have h1 : R '' line (eXS x) (eXS c) = eXS '' (A '' line x c) := by
          rw [← eXS.image_line x c, ← Set.image_comp, ← Set.image_comp]
          congr 1; funext z; exact hR_conj z
        rw [h1, hc x, eXS.image_line x c]
      · right
        rintro L₁ ⟨s₁, hs₁, rfl⟩ L₂ ⟨s₂, hs₂, rfl⟩
        obtain ⟨x₁, rfl⟩ := eXS.surjective s₁
        obtain ⟨x₂, rfl⟩ := eXS.surjective s₂
        have hx₁ : A x₁ ≠ x₁ := fun h => hs₁ (by rw [hR_conj, h])
        have hx₂ : A x₂ ≠ x₂ := fun h => hs₂ (by rw [hR_conj, h])
        have hpar := hPara _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        have h1 := eXS.isParallel_image hpar
        rwa [eXS.image_line x₁ (A x₁), eXS.image_line x₂ (A x₂), ← hR_conj, ← hR_conj] at h1
    have hE_cen : IsCentral E :=
      (isCentral_iff_restrict_isCentral_or_isParacentral hPC hFlat h3S h3rkS hrkS hES).mpr hCP_R
    have hE_hyp : IsHyperfixed E :=
      (isCentral_iff_isHyperfixed_of_isProjective hPC.2.1 hPC.1.1 hrkY E).mp hE_cen
    obtain ⟨H, hH, hHfix⟩ := hE_hyp
    have hNotAffS : ¬ IsAffine S := fun h =>
      hNotAff ((parallelity_invariance eXS 0).2.2.1.mpr h)
    have hNotHypHor : ¬ IsHyperplane (Set.univ \ S) Set.univ := fun h =>
      hNotAffS (((isAffine_tfae_of_isProjectiveCompletion hPC).out 3 2).mp h)
    have hinter : (H ∩ S).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hHsub : H ⊆ Set.univ \ S := fun p hp =>
        ⟨Set.mem_univ p, fun hpS => not_mem_of_inter_eq_empty hemp hp hpS⟩
      rcases hH.2.2.2 _ hFlat hHsub (Set.subset_univ _) with h | h
      · exact hNotHypHor (h ▸ hH)
      · obtain ⟨x⟩ := hXne
        have : (Sum.inl x : SpreadCompletion X) ∈ Set.univ \ S := by
          rw [h]; exact Set.mem_univ _
        exact this.2 ⟨x, rfl⟩
    have hHS_hyp : IsHyperplane ((Subtype.val : S → SpreadCompletion X) ⁻¹' H) Set.univ :=
      isHyperplane_preimage_of_isProjectiveCompletion hPC h3S hFlat hH hinter
    let HX : Set X := eXS ⁻¹' ((Subtype.val : S → SpreadCompletion X) ⁻¹' H)
    have hHX_eq : HX = eXS.symm '' ((Subtype.val : S → SpreadCompletion X) ⁻¹' H) := by
      ext x; simp only [HX, Set.mem_preimage, Set.mem_image]
      exact ⟨fun hx => ⟨eXS x, hx, eXS.symm_apply_apply x⟩,
        fun ⟨s, hs, hse⟩ => by rw [← hse, eXS.apply_symm_apply]; exact hs⟩
    have hHX_hyp : IsHyperplane HX Set.univ := by
      refine ⟨?_, isFlat_univ, ⟨Set.subset_univ _, fun h => hHS_hyp.2.2.1.2 fun s _ => ?_⟩,
        fun C hC hsub _ => ?_⟩
      · rw [hHX_eq]; exact (eXS.symm.isFlat_image_iff _).mpr hHS_hyp.1
      · have : eXS.symm s ∈ HX := h (Set.mem_univ _)
        simpa only [HX, Set.mem_preimage, LinerEquiv.apply_symm_apply] using this
      · have hC_img : IsFlat (eXS '' C) := (eXS.isFlat_image_iff C).mpr hC
        have hsub_img : (Subtype.val : S → SpreadCompletion X) ⁻¹' H ⊆ eXS '' C := by
          intro s hs
          refine ⟨eXS.symm s, hsub ?_, eXS.apply_symm_apply s⟩
          simpa only [HX, Set.mem_preimage, LinerEquiv.apply_symm_apply] using hs
        rcases hHS_hyp.2.2.2 (eXS '' C) hC_img hsub_img (Set.subset_univ _) with h | h
        · left
          ext x
          have : eXS x ∈ eXS '' C ↔ eXS x ∈ (Subtype.val : S → SpreadCompletion X) ⁻¹' H :=
            by rw [h]
          simpa only [HX, Set.mem_preimage, Set.mem_image, eXS.injective.eq_iff, exists_eq_right]
            using this
        · right
          ext x; simp only [Set.mem_univ, iff_true]
          have : eXS x ∈ eXS '' C := h ▸ Set.mem_univ _
          obtain ⟨y, hyC, hyx⟩ := this
          exact eXS.injective hyx ▸ hyC
    refine ⟨HX, hHX_hyp, fun x hx => ?_⟩
    have hEx : E (Sum.inl x) = Sum.inl x := hHfix hx
    exact Sum.inl.inj ((hE_eq x).symm.trans hEx)

end Liner
