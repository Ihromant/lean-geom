import LeanGeom.Liner.Proscalars.Multiplication
import LeanGeom.Liner.Completion
import LeanGeom.Liner.LineAffinities
import LeanGeom.Liner.Scalars

/-!
# Proscalars versus Scalars (Chapter 24, §24.6)

Formalizes the extension of line projections and line affinities to line
perspectivities and line projectivities in a projective completion, the
canonical injective map `Ψ_A : 𝔽_X → ℝ_A`, and its properties
(Lemmas 24.6.1, 24.6.2, 24.6.3; Theorem 24.6.4; Corollary 24.6.12).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Helpers for a projective completion of an affine space -/

lemma IsProjectiveCompletion.isProjectiveSpace {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :
    IsProjectiveSpace X := by
  refine ⟨hPC.1.1, hPC.2.1, ?_⟩
  rw [← rank_eq_of_isProjectiveCompletion hPC hAffSp.isLong_three]
  exact hAffSp.three_le_rank

lemma IsProjectiveCompletion.isHyperplane_horizon {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :
    IsHyperplane (Set.univ \ A) Set.univ :=
  ((isAffine_tfae_of_isProjectiveCompletion hPC).out 2 3).mp hAffSp.isAffine

/-- Every line `L` in `A` has a unique horizon point in `flatHull (Subtype.val '' L) \ A`. -/
lemma existsUnique_horizon_point {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {L : Set A} (hL : IsLine L) :
    ∃! p : X, p ∈ flatHull (Subtype.val '' L : Set X) \ A := by
  have hH : IsHyperplane (Set.univ \ A) Set.univ := hPC.isHyperplane_horizon hAffSp
  have hL_amb : IsLine (flatHull (Subtype.val '' L : Set X)) :=
    (ambient_line_of_subliner_line hL).1
  obtain ⟨p, hpL, hpH⟩ := line_inter_hyperplane_nonempty hPC.2.1 hL_amb hH
  refine ⟨p, ⟨hpL, hpH.2⟩, ?_⟩
  rintro q ⟨hqL, hqA⟩
  obtain ⟨x, hxL, y, hyL, hxy⟩ := hL.exists_two_ne
  have hline_eq : line x.1 y.1 = flatHull (Subtype.val '' L : Set X) :=
    hL_amb.line_eq (subset_flatHull _ ⟨x, hxL, rfl⟩)
      (subset_flatHull _ ⟨y, hyL, rfl⟩) (Subtype.coe_ne_coe.mpr hxy)
  have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
    (show x.1 ∉ (Set.univ \ A) from fun h => h.2 x.2)
    (show y.1 ∉ (Set.univ \ A) from fun h => h.2 y.2)
  exact hsub ⟨hline_eq.symm ▸ hqL, trivial, hqA⟩ ⟨hline_eq.symm ▸ hpL, trivial, hpH.2⟩

/-- Parallel lines in `A` have the same horizon point in `X`. -/
lemma horizon_eq_of_isParallel {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {L₁ L₂ : Set A} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (hpar : IsParallel L₁ L₂) :
    flatHull (Subtype.val '' L₁ : Set X) \ A = flatHull (Subtype.val '' L₂ : Set X) \ A := by
  by_cases hEq : L₁ = L₂
  · rw [hEq]
  have hdisj : L₁ ∩ L₂ = ∅ := by
    by_contra hne
    exact hEq ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL₁)
      (isFlat_of_isLine hL₂) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar)
  have hL₁_amb : IsLine (flatHull (Subtype.val '' L₁ : Set X)) :=
    (ambient_line_of_subliner_line hL₁).1
  have hL₂_amb : IsLine (flatHull (Subtype.val '' L₂ : Set X)) :=
    (ambient_line_of_subliner_line hL₂).1
  have hrkA : rank (L₁ ∪ L₂) ≤ 3 :=
    ((isParallel_lines_iff hAffSp.isKRanked_three hL₁ hL₂).mp hpar).1
  have hcop : rank (flatHull (Subtype.val '' L₁ : Set X) ∪
      flatHull (Subtype.val '' L₂ : Set X)) ≤ 3 := by
    have hsub : flatHull (Subtype.val '' L₁ : Set X) ∪ flatHull (Subtype.val '' L₂ : Set X) ⊆
        flatHull (Subtype.val '' (L₁ ∪ L₂) : Set X) := by
      rw [Set.image_union]
      exact Set.union_subset (flatHull_mono Set.subset_union_left)
        (flatHull_mono Set.subset_union_right)
    calc rank (flatHull (Subtype.val '' L₁ : Set X) ∪ flatHull (Subtype.val '' L₂ : Set X))
        ≤ rank (flatHull (Subtype.val '' (L₁ ∪ L₂) : Set X)) := rank_mono hsub
      _ = rank (Subtype.val '' (L₁ ∪ L₂) : Set X) := rank_flatHull _
      _ ≤ rank (L₁ ∪ L₂) := by
          obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank (L₁ ∪ L₂)
          have hsub2 : (Subtype.val '' (L₁ ∪ L₂) : Set X) ⊆
              flatHull (Subtype.val '' B : Set X) :=
            (Set.image_mono hBsub).trans (image_flatHull_subset_flatHull_image B)
          calc rank (Subtype.val '' (L₁ ∪ L₂) : Set X)
              ≤ #(Subtype.val '' B : Set X) := rank_le_mk_of_subset_flatHull hsub2
            _ = #B := Cardinal.mk_image_eq Subtype.val_injective
            _ = rank (L₁ ∪ L₂) := hBmk
      _ ≤ 3 := hrkA
  have hPS := hPC.isProjectiveSpace hAffSp
  have hinter : (flatHull (Subtype.val '' L₁ : Set X) ∩
      flatHull (Subtype.val '' L₂ : Set X)).Nonempty := by
    have hP : IsPlane (flatHull (flatHull (Subtype.val '' L₁ : Set X) ∪
        flatHull (Subtype.val '' L₂ : Set X))) := by
      have hne_amb : flatHull (Subtype.val '' L₁ : Set X) ≠
          flatHull (Subtype.val '' L₂ : Set X) := by
        intro hEq'
        have := congrArg (fun S => (Subtype.val : A → X) ⁻¹' S) hEq'
        rw [(ambient_line_of_subliner_line hL₁).2, (ambient_line_of_subliner_line hL₂).2] at this
        exact hEq this
      obtain ⟨x, hxL₂, hxL₁⟩ := hL₂_amb.exists_mem_not_mem_of_ne hL₁_amb hne_amb.symm
      have hPl := isPlane_flatHull_insert hL₁_amb hxL₁
      have hsub1 : flatHull (insert x (flatHull (Subtype.val '' L₁ : Set X))) ⊆
          flatHull (flatHull (Subtype.val '' L₁ : Set X) ∪
            flatHull (Subtype.val '' L₂ : Set X)) := by
        refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro t (rfl | ht)
        · exact subset_flatHull _ (Or.inr hxL₂)
        · exact subset_flatHull _ (Or.inl ht)
      have hrk_ge : (3 : Cardinal.{u}) ≤ rank (flatHull (flatHull (Subtype.val '' L₁ : Set X) ∪
          flatHull (Subtype.val '' L₂ : Set X))) := hPl.2 ▸ rank_mono hsub1
      refine ⟨isFlat_flatHull _, le_antisymm ?_ hrk_ge⟩
      rw [rank_flatHull]
      exact hcop
    exact hPC.2.1.inter_nonempty_of_subset_plane hP hL₁_amb hL₂_amb
      (Set.subset_union_left.trans (subset_flatHull _))
      (Set.subset_union_right.trans (subset_flatHull _))
  obtain ⟨c, hc1, hc2⟩ := hinter
  have hcA : c ∉ A := by
    intro hcA
    have h1 : (⟨c, hcA⟩ : A) ∈ L₁ := (ambient_line_of_subliner_line hL₁).2 ▸ hc1
    have h2 : (⟨c, hcA⟩ : A) ∈ L₂ := (ambient_line_of_subliner_line hL₂).2 ▸ hc2
    exact not_mem_of_inter_eq_empty hdisj h1 h2
  obtain ⟨p₁, hp₁, huniq₁⟩ := existsUnique_horizon_point hPC hAffSp hL₁
  obtain ⟨p₂, hp₂, huniq₂⟩ := existsUnique_horizon_point hPC hAffSp hL₂
  have hc_eq1 : c = p₁ := huniq₁ c ⟨hc1, hcA⟩
  have hc_eq2 : c = p₂ := huniq₂ c ⟨hc2, hcA⟩
  ext x
  exact ⟨fun hx => by rw [huniq₁ x hx, ← hc_eq1, hc_eq2]; exact hp₂,
    fun hx => by rw [huniq₂ x hx, ← hc_eq2, hc_eq1]; exact hp₁⟩

/-- Extension of a relation `P` on `A` to `X` by adjoining the product of the
horizon points of `dom P` and `rng P`. -/
def extendRel {A : Set X} (P : Set (A × A)) : Set (X × X) :=
  (fun p : A × A => (p.1.1, p.2.1)) '' P ∪
    ((flatHull (Subtype.val '' (Prod.fst '' P) : Set X) \ A) ×ˢ
     (flatHull (Subtype.val '' (Prod.snd '' P) : Set X) \ A))

/-- Lemma 24.6.1: Every line projection `P` in `A` extends to a line perspectivity
`extendRel P` in the projective completion `X`. -/
theorem extendRel_isLinePerspectivity {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {P : Set (A × A)} (hP : IsLineProj P) :
    IsLinePerspectivity (extendRel P) ∧
    Prod.fst '' extendRel P = flatHull (Subtype.val '' (Prod.fst '' P) : Set X) ∧
    Prod.snd '' extendRel P = flatHull (Subtype.val '' (Prod.snd '' P) : Set X) := by
  have hPS := hPC.isProjectiveSpace hAffSp
  have hH : IsHyperplane (Set.univ \ A) Set.univ := hPC.isHyperplane_horizon hAffSp
  have hL₁ : IsLine (Prod.fst '' P) := hP.2.1
  have hL₂ : IsLine (Prod.snd '' P) := hP.2.2
  set L₁ : Set X := flatHull (Subtype.val '' (Prod.fst '' P) : Set X)
  set L₂ : Set X := flatHull (Subtype.val '' (Prod.snd '' P) : Set X)
  have hL₁_amb : IsLine L₁ := (ambient_line_of_subliner_line hL₁).1
  have hL₂_amb : IsLine L₂ := (ambient_line_of_subliner_line hL₂).1
  obtain ⟨a, ha_mem, ha_uniq⟩ := existsUnique_horizon_point hPC hAffSp hL₁
  obtain ⟨b, hb_mem, hb_uniq⟩ := existsUnique_horizon_point hPC hAffSp hL₂
  have hL₁_sdiff : L₁ \ A = {a} := Set.eq_singleton_iff_unique_mem.mpr ⟨ha_mem, ha_uniq⟩
  have hL₂_sdiff : L₂ \ A = {b} := Set.eq_singleton_iff_unique_mem.mpr ⟨hb_mem, hb_uniq⟩
  have hdom : Prod.fst '' extendRel P = L₁ := by
    ext x
    constructor
    · rintro ⟨⟨x', y'⟩, hmem, rfl⟩
      rcases hmem with ⟨⟨u, v⟩, huv, hEq⟩ | ⟨hx, _⟩
      · cases hEq; exact subset_flatHull _ ⟨u, ⟨(u, v), huv, rfl⟩, rfl⟩
      · exact hx.1
    · intro hx
      by_cases hxA : x ∈ A
      · have hx_dom : (⟨x, hxA⟩ : A) ∈ Prod.fst '' P :=
          (ambient_line_of_subliner_line hL₁).2 ▸ hx
        rcases hx_dom with ⟨⟨u, v⟩, huv, hu⟩
        exact ⟨(u.1, v.1), Or.inl ⟨(u, v), huv, rfl⟩, congrArg Subtype.val hu⟩
      · exact ⟨(x, b), Or.inr ⟨⟨hx, hxA⟩, hb_mem⟩, rfl⟩
  have hrng : Prod.snd '' extendRel P = L₂ := by
    ext y
    constructor
    · rintro ⟨⟨x', y'⟩, hmem, rfl⟩
      rcases hmem with ⟨⟨u, v⟩, huv, hEq⟩ | ⟨_, hy⟩
      · cases hEq; exact subset_flatHull _ ⟨v, ⟨(u, v), huv, rfl⟩, rfl⟩
      · exact hy.1
    · intro hy
      by_cases hyA : y ∈ A
      · have hy_rng : (⟨y, hyA⟩ : A) ∈ Prod.snd '' P :=
          (ambient_line_of_subliner_line hL₂).2 ▸ hy
        rcases hy_rng with ⟨⟨u, v⟩, huv, hv⟩
        exact ⟨(u.1, v.1), Or.inl ⟨(u, v), huv, rfl⟩, congrArg Subtype.val hv⟩
      · exact ⟨(a, y), Or.inr ⟨ha_mem, ⟨hy, hyA⟩⟩, rfl⟩
  refine ⟨?_, hdom, hrng⟩
  rcases hP.1 with ⟨d, hd⟩
  by_cases hEq_dr : Prod.fst '' P = Prod.snd '' P
  · have hPid : P = idRel (Prod.fst '' P) := hd.eq_idRel_of_dom_eq_rng hEq_dr
    have hab : a = b := by
      have : b ∈ L₁ \ A := by rw [show L₁ = L₂ from by simp only [L₁, L₂, hEq_dr]]; exact hb_mem
      exact (ha_uniq b this).symm
    have hext_id : extendRel P = idRel L₁ := by
      ext ⟨x, y⟩
      constructor
      · rintro (⟨⟨u, v⟩, huv, hEq⟩ | ⟨hx, hy⟩)
        · rw [hPid] at huv
          cases hEq; exact ⟨subset_flatHull _ ⟨u, huv.1, rfl⟩, congrArg Subtype.val huv.2⟩
        · have hx' : x = a := ha_uniq x hx
          have hy' : y = b := hb_uniq y hy
          exact ⟨hx.1, by rw [hx', hy', hab]⟩
      · rintro ⟨hx, hxy⟩
        change y = x at hxy; subst hxy
        by_cases hxA : y ∈ A
        · have hx_dom : (⟨y, hxA⟩ : A) ∈ Prod.fst '' P :=
            (ambient_line_of_subliner_line hL₁).2 ▸ hx
          refine Or.inl ⟨(⟨y, hxA⟩, ⟨y, hxA⟩), ?_, rfl⟩
          rw [hPid]; exact ⟨hx_dom, rfl⟩
        · exact Or.inr ⟨⟨hx, hxA⟩, by rw [ha_uniq y ⟨hx, hxA⟩, hab]; exact hb_mem⟩
    have hne : L₁ ≠ Set.univ := by
      intro hU
      have h2 : rank (Set.univ : Set X) = 2 := by
        rw [← hU]; exact ((isLine_iff_isFlat_and_rank_eq_two L₁).mp hL₁_amb).2
      have h3 : (3 : Cardinal.{u}) ≤ 2 := h2 ▸ hPS.three_le_rank
      norm_num at h3
    exact ⟨hext_id.symm ▸ idRel_isCentralProj (isFlat_of_isLine hL₁_amb) hne,
      hdom.symm ▸ hL₁_amb, hrng.symm ▸ hL₂_amb⟩
  -- Non-degenerate case: `Prod.fst '' P ≠ Prod.snd '' P`.
  obtain ⟨x₀, hx₀⟩ := hL₁.exists_two_ne
  set Λ : Set A := dirLine x₀ d
  have hΛ : IsLine Λ := dirLine_isLine x₀ d
  obtain ⟨c, hc_mem, hc_uniq⟩ := existsUnique_horizon_point hPC hAffSp hΛ
  have hnot_d1 : ¬ IsDirSubparallel d (Prod.fst '' P) := by
    have hPne : (dirProjRel (Prod.fst '' P) (Prod.snd '' P) d).Nonempty := by
      rcases hx₀.1 with ⟨p, hp, _⟩
      exact ⟨p, hd.2 ▸ hp⟩
    have hinv_ne : (relInv (dirProjRel (Prod.fst '' P) (Prod.snd '' P) d)).Nonempty := by
      rcases hPne with ⟨p, hp⟩
      exact ⟨(p.2, p.1), hp⟩
    have hinv_fun : IsPartialFun (relInv (dirProjRel (Prod.fst '' P) (Prod.snd '' P) d)) := by
      have hInj := hP.isPartialInj hAffSp
      rw [hd.2] at hInj
      exact fun x y₁ y₂ h1 h2 => hInj.2 y₁ y₂ x h1 h2
    exact not_isDirSubparallel_of_dirProjRel_inv_isPartialFun (isFlat_of_isLine hL₁)
      hinv_ne hinv_fun
  have hnot_d2 : ¬ IsDirSubparallel d (Prod.snd '' P) := by
    have hPne : (dirProjRel (Prod.fst '' P) (Prod.snd '' P) d).Nonempty := by
      rcases hx₀.1 with ⟨p, hp, _⟩
      exact ⟨p, hd.2 ▸ hp⟩
    exact not_isDirSubparallel_of_dirProjRel_isPartialFun (isFlat_of_isLine hL₂)
      hPne (hd.2 ▸ hd.1)
  have hc_not_L₁ : c ∉ L₁ := by
    intro hc1
    have hca : c = a := ha_uniq c ⟨hc1, hc_mem.2⟩
    have hL₁_eq : flatHull (Subtype.val '' Λ : Set X) = L₁ := by
      have hx₀_L₁ : x₀.1 ∈ L₁ := subset_flatHull _ ⟨x₀, hx₀.1, rfl⟩
      have hx₀_Λ : x₀.1 ∈ flatHull (Subtype.val '' Λ : Set X) :=
        subset_flatHull _ ⟨x₀, mem_dirLine x₀ d, rfl⟩
      have hx₀c : x₀.1 ≠ c := fun hEq => hc_mem.2 (hEq ▸ x₀.2)
      exact (ambient_line_of_subliner_line hΛ).1.eq_of_mem_two hL₁_amb
        hx₀_Λ hc_mem.1 hx₀_L₁ hc1 hx₀c
    have hΛ_eq : Λ = Prod.fst '' P := by
      have := congrArg (fun S => (Subtype.val : A → X) ⁻¹' S) hL₁_eq
      rw [(ambient_line_of_subliner_line hΛ).2, (ambient_line_of_subliner_line hL₁).2] at this
      exact this
    exact hnot_d1 ((isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular
      (isFlat_of_isLine hL₁) ⟨x₀, hx₀.1⟩).mpr ⟨Λ, dirLine_mem x₀ d, hΛ_eq.subset⟩)
  have hc_not_L₂ : c ∉ L₂ := by
    intro hc2
    obtain ⟨y₀, hy₀, _, _, _⟩ := hL₂.exists_two_ne
    have hpar_y : IsParallel (dirLine y₀ d) Λ := dirLine_isParallel y₀ x₀ d
    have hc_y : c ∈ flatHull (Subtype.val '' dirLine y₀ d : Set X) \ A := by
      rw [horizon_eq_of_isParallel hPC hAffSp (dirLine_isLine y₀ d) hΛ hpar_y]
      exact hc_mem
    have hy₀_L₂ : y₀.1 ∈ L₂ := subset_flatHull _ ⟨y₀, hy₀, rfl⟩
    have hy₀_dir : y₀.1 ∈ flatHull (Subtype.val '' dirLine y₀ d : Set X) :=
      subset_flatHull _ ⟨y₀, mem_dirLine y₀ d, rfl⟩
    have hy₀c : y₀.1 ≠ c := fun hEq => hc_mem.2 (hEq ▸ y₀.2)
    have hL₂_eq : flatHull (Subtype.val '' dirLine y₀ d : Set X) = L₂ :=
      (ambient_line_of_subliner_line (dirLine_isLine y₀ d)).1.eq_of_mem_two hL₂_amb
        hy₀_dir hc_y.1 hy₀_L₂ hc2 hy₀c
    have hdir_eq : dirLine y₀ d = Prod.snd '' P := by
      have := congrArg (fun S => (Subtype.val : A → X) ⁻¹' S) hL₂_eq
      rw [(ambient_line_of_subliner_line (dirLine_isLine y₀ d)).2,
          (ambient_line_of_subliner_line hL₂).2] at this
      exact this
    exact hnot_d2 ((isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular
      (isFlat_of_isLine hL₂) ⟨y₀, hy₀⟩).mpr ⟨dirLine y₀ d, dirLine_mem y₀ d, hdir_eq.subset⟩)
  -- `L₁` and `L₂` are coplanar in `X` and `c ∈ flatHull (L₁ ∪ L₂)`.
  have hcop : Coplanar L₁ L₂ := by
    refine ⟨hL₁_amb, hL₂_amb, ?_⟩
    have hrkA : rank (Prod.fst '' P ∪ Prod.snd '' P) ≤ 3 := by
      rcases hP.concurrent_or_isParallel hAffSp with hconc | hpar
      · exact le_of_eq hconc.isPlane_flatHull_union.2 |> fun h => by
          rw [rank_flatHull] at h; exact h
      · exact ((isParallel_lines_iff hAffSp.isKRanked_three hL₁ hL₂).mp hpar).1
    have hsub : L₁ ∪ L₂ ⊆ flatHull (Subtype.val '' (Prod.fst '' P ∪ Prod.snd '' P) : Set X) := by
      rw [Set.image_union]
      exact Set.union_subset (flatHull_mono Set.subset_union_left)
        (flatHull_mono Set.subset_union_right)
    calc rank (L₁ ∪ L₂)
        ≤ rank (flatHull (Subtype.val '' (Prod.fst '' P ∪ Prod.snd '' P) : Set X)) := rank_mono hsub
      _ = rank (Subtype.val '' (Prod.fst '' P ∪ Prod.snd '' P) : Set X) := rank_flatHull _
      _ ≤ rank (Prod.fst '' P ∪ Prod.snd '' P) := by
          obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank (Prod.fst '' P ∪ Prod.snd '' P)
          have hsub2 : (Subtype.val '' (Prod.fst '' P ∪ Prod.snd '' P) : Set X) ⊆
              flatHull (Subtype.val '' B : Set X) :=
            (Set.image_mono hBsub).trans (image_flatHull_subset_flatHull_image B)
          calc rank (Subtype.val '' (Prod.fst '' P ∪ Prod.snd '' P) : Set X)
              ≤ #(Subtype.val '' B : Set X) := rank_le_mk_of_subset_flatHull hsub2
            _ = #B := Cardinal.mk_image_eq Subtype.val_injective
            _ = rank (Prod.fst '' P ∪ Prod.snd '' P) := hBmk
      _ ≤ 3 := hrkA
  have h_sub_cpr : extendRel P ⊆ centralProjRel L₁ L₂ c := by
    rintro ⟨x, y⟩ (⟨⟨u, v⟩, huv, hEq⟩ | ⟨hx, hy⟩)
    · cases hEq
      have hu_L₁ : u.1 ∈ L₁ := subset_flatHull _ ⟨u, ⟨(u, v), huv, rfl⟩, rfl⟩
      have hv_L₂ : v.1 ∈ L₂ := subset_flatHull _ ⟨v, ⟨(u, v), huv, rfl⟩, rfl⟩
      refine ⟨hu_L₁, hv_L₂, ?_⟩
      by_cases huv_eq : u = v
      · rw [huv_eq]; exact refl_right c v.1
      have huv_d : dirLine u d = dirLine v d := (hd.2 ▸ huv).2.2
      have hline_eq : line u v = dirLine u d :=
        (dirLine_isLine u d).line_eq (mem_dirLine u d) (huv_d ▸ mem_dirLine v d) huv_eq
      have hpar_u : IsParallel (dirLine u d) Λ := dirLine_isParallel u x₀ d
      have hc_u : c ∈ flatHull (Subtype.val '' dirLine u d : Set X) \ A := by
        rw [horizon_eq_of_isParallel hPC hAffSp (dirLine_isLine u d) hΛ hpar_u]
        exact hc_mem
      have hline_amb : flatHull (Subtype.val '' dirLine u d : Set X) = line u.1 v.1 := by
        rw [← hline_eq]
        exact (ambient_line_of_subliner_line ⟨u, v, huv_eq, rfl⟩).1.line_eq
          (subset_flatHull _ ⟨u, refl_left u v, rfl⟩)
          (subset_flatHull _ ⟨v, refl_right u v, rfl⟩)
          (Subtype.coe_ne_coe.mpr huv_eq) |>.symm
      have hc_uv : c ∈ line u.1 v.1 := hline_amb ▸ hc_u.1
      have hcu : c ≠ u.1 := fun hEq => hc_mem.2 (hEq ▸ u.2)
      rw [line_comm]
      exact mem_line_right_of_mem hc_uv hcu.symm
    · have hx_eq : x = a := ha_uniq x hx
      have hy_eq : y = b := hb_uniq y hy
      subst hx_eq; subst hy_eq
      refine ⟨ha_mem.1, hb_mem.1, ?_⟩
      -- Both `a, b, c` lie in `flatHull (L₁ ∪ L₂) ∩ H`, which is a line.
      obtain ⟨u, hu_dom, hu_not_rng⟩ := hL₁.exists_mem_not_mem_of_ne hL₂ hEq_dr
      rcases hu_dom with ⟨⟨u', v⟩, huv, rfl⟩
      have huv_ne : u' ≠ v := fun hEq =>
        hu_not_rng (by rw [hEq]; exact ⟨(u', v), huv, rfl⟩)
      have huv_d : dirLine u' d = dirLine v d := (hd.2 ▸ huv).2.2
      have hline_eq : line u' v = dirLine u' d :=
        (dirLine_isLine u' d).line_eq (mem_dirLine u' d) (huv_d ▸ mem_dirLine v d) huv_ne
      have hpar_u : IsParallel (dirLine u' d) Λ := dirLine_isParallel u' x₀ d
      have hc_u : c ∈ flatHull (Subtype.val '' dirLine u' d : Set X) \ A := by
        rw [horizon_eq_of_isParallel hPC hAffSp (dirLine_isLine u' d) hΛ hpar_u]
        exact hc_mem
      have hline_amb : flatHull (Subtype.val '' dirLine u' d : Set X) = line u'.1 v.1 := by
        rw [← hline_eq]
        exact (ambient_line_of_subliner_line ⟨u', v, huv_ne, rfl⟩).1.line_eq
          (subset_flatHull _ ⟨u', refl_left u' v, rfl⟩)
          (subset_flatHull _ ⟨v, refl_right u' v, rfl⟩)
          (Subtype.coe_ne_coe.mpr huv_ne) |>.symm
      have hu'_L₁ : u'.1 ∈ L₁ := subset_flatHull _ ⟨u', ⟨(u', v), huv, rfl⟩, rfl⟩
      have hv_L₂ : v.1 ∈ L₂ := subset_flatHull _ ⟨v, ⟨(u', v), huv, rfl⟩, rfl⟩
      have hc_P₀ : c ∈ flatHull (L₁ ∪ L₂) :=
        (isFlat_flatHull (L₁ ∪ L₂)) u'.1 (subset_flatHull _ (Or.inl hu'_L₁))
          v.1 (subset_flatHull _ (Or.inr hv_L₂)) (hline_amb ▸ hc_u.1)
      have ha_P₀ : x ∈ flatHull (L₁ ∪ L₂) := subset_flatHull _ (Or.inl ha_mem.1)
      have hb_P₀ : y ∈ flatHull (L₁ ∪ L₂) := subset_flatHull _ (Or.inr hb_mem.1)
      have hca : c ≠ x := fun hEq => hc_not_L₁ (hEq ▸ ha_mem.1)
      have hP₀_plane : IsPlane (flatHull (L₁ ∪ L₂)) := by
        have hne_amb : L₁ ≠ L₂ := by
          intro hEq'
          have := congrArg (fun S => (Subtype.val : A → X) ⁻¹' S) hEq'
          rw [(ambient_line_of_subliner_line hL₁).2, (ambient_line_of_subliner_line hL₂).2] at this
          exact hEq_dr this
        obtain ⟨t, htL₂, htL₁⟩ := hL₂_amb.exists_mem_not_mem_of_ne hL₁_amb hne_amb.symm
        have hPl := isPlane_flatHull_insert hL₁_amb htL₁
        have hsub1 : flatHull (insert t L₁) ⊆ flatHull (L₁ ∪ L₂) := by
          refine flatHull_minimal (isFlat_flatHull _) ?_
          rintro s (rfl | hs)
          · exact subset_flatHull _ (Or.inr htL₂)
          · exact subset_flatHull _ (Or.inl hs)
        exact ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop.2.2)
          (hPl.2 ▸ rank_mono hsub1)⟩
      -- `line c a ⊆ flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)` and `flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)`
      -- is a proper flat of the plane `flatHull (L₁ ∪ L₂)`
      -- containing `c, a, b`, hence equals `line c a`.
      have hflat_inter : IsFlat (flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)) :=
        fun x hx y hy _ hz => ⟨hP₀_plane.1 x hx.1 y hy.1 hz, hH.1 x hx.2 y hy.2 hz⟩
      have hline_sub : line c x ⊆ flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A) :=
        hflat_inter c ⟨hc_P₀, trivial, hc_mem.2⟩ x ⟨ha_P₀, trivial, ha_mem.2⟩
      have hlt_rk : rank (flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)) < 3 := by
        by_contra hge
        push Not at hge
        have hEq_rk : rank (flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)) = rank (flatHull (L₁ ∪ L₂)) :=
          le_antisymm (rank_mono Set.inter_subset_left) (hP₀_plane.2 ▸ hge)
        have hEq_set := hPS.isRanked _ _ hflat_inter hP₀_plane.1 Set.inter_subset_left hEq_rk
          (by rw [hEq_rk, hP₀_plane.2]; exact Cardinal.natCast_lt_aleph0)
        have hu'_H : u'.1 ∈ Set.univ \ A :=
          (hEq_set ▸ subset_flatHull (L₁ ∪ L₂) (Or.inl hu'_L₁)).2
        exact hu'_H.2 u'.2
      have hrk_eq : rank (flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)) = 2 := by
        have h2 : (2 : Cardinal.{u}) ≤ rank (flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A)) := by
          have := ((isLine_iff_isFlat_and_rank_eq_two (line c x)).mp ⟨c, x, hca, rfl⟩).2
          exact this ▸ rank_mono hline_sub
        exact cardinal_eq_nat_of_le_of_lt h2 hlt_rk
      have hline_eq_inter : line c x = flatHull (L₁ ∪ L₂) ∩ (Set.univ \ A) :=
        hPS.isRanked _ _ (isFlat_line c x) hflat_inter hline_sub
          (by rw [((isLine_iff_isFlat_and_rank_eq_two (line c x)).mp ⟨c, x, hca, rfl⟩).2, hrk_eq])
          (by rw [((isLine_iff_isFlat_and_rank_eq_two (line c x)).mp
          ⟨c, x, hca, rfl⟩).2]; exact Cardinal.natCast_lt_aleph0)
      exact hline_eq_inter.symm ▸ ⟨hb_P₀, trivial, hb_mem.2⟩
  -- Since `extendRel P ⊆ centralProjRel L₁ L₂ c`, `centralProjRel L₁ L₂ c` is a partial function,
  -- and `Prod.fst '' extendRel P = L₁`, they are equal!
  have hfun_cpr : IsPartialFun (centralProjRel L₁ L₂ c) :=
    centralProjRel_isPartialFun (isFlat_of_isLine hL₂_amb) hc_not_L₂
  have heq_cpr : extendRel P = centralProjRel L₁ L₂ c := by
    apply le_antisymm h_sub_cpr
    rintro ⟨x, y⟩ hxy
    have hx_dom : x ∈ Prod.fst '' extendRel P := hdom.symm ▸ hxy.1
    rcases hx_dom with ⟨⟨x', y'⟩, hxy', rfl⟩
    have hyy' : y = y' := hfun_cpr x' y y' hxy (h_sub_cpr hxy')
    exact hyy'.symm ▸ hxy'
  have hcp : IsCentralProjWith (centralProjRel L₁ L₂ c) c :=
    centralProjRel_isCentralProjWith (isFlat_of_isLine hL₂_amb) hc_not_L₂
  exact ⟨⟨c, heq_cpr.symm ▸ hcp⟩, hdom.symm ▸ hL₁_amb, hrng.symm ▸ hL₂_amb⟩

/-- Helper for Lemma 24.6.2: induction on `InLineAffMonoid`. -/
private lemma extendRel_inter_isLineProjectivity {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {F : Set (A × A)} (hF : InLineAffMonoid F) :
    ∀ {L₁ L₂ : Set A}, IsLine L₁ → IsLine L₂ →
      L₁ ⊆ Prod.fst '' F → relImage F L₁ = L₂ →
      IsLineProjectivity (extendRel (F ∩ (L₁ ×ˢ L₂))) ∧
      Prod.fst '' extendRel (F ∩ (L₁ ×ˢ L₂)) = flatHull (Subtype.val '' L₁ : Set X) ∧
      Prod.snd '' extendRel (F ∩ (L₁ ×ˢ L₂)) = flatHull (Subtype.val '' L₂ : Set X) := by
  have hPS := hPC.isProjectiveSpace hAffSp
  induction hF with
  | id =>
    intro L₁ L₂ hL₁ hL₂ _ himg
    have hL₁_eq : L₁ = L₂ := by
      rw [← himg]; ext x
      exact ⟨fun hx => ⟨x, hx, trivial, rfl⟩,
        fun ⟨y, hy, _, hEq⟩ => (show x = y from hEq) ▸ hy⟩
    subst hL₁_eq
    have hinter : idRel (Set.univ : Set A) ∩ (L₁ ×ˢ L₁) = idRel L₁ := by
      ext ⟨x, y⟩; simp only [Set.mem_inter_iff, idRel, Set.mem_ofPred_eq, Set.mem_univ,
        true_and, Set.mem_prod]
      exact ⟨fun ⟨hEq, hx, _⟩ => ⟨hx, hEq⟩, fun ⟨hx, hEq⟩ => ⟨hEq, hx, hEq ▸ hx⟩⟩
    rw [hinter]
    have hproj : IsLineProj (idRel L₁) := (idRel_isLineShift hAffSp hL₁).1
    obtain ⟨hpersp, hdom, hrng⟩ := extendRel_isLinePerspectivity hPC hAffSp hproj
    have hdom_id : Prod.fst '' idRel L₁ = L₁ := by
      ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨h, _⟩, hEq⟩ => hEq ▸ h, fun h => ⟨x, x, ⟨h, rfl⟩, rfl⟩⟩
    have hrng_id : Prod.snd '' idRel L₁ = L₁ := by
      ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨h, hEq1⟩, hEq2⟩ => hEq2 ▸ hEq1 ▸ h, fun h => ⟨x, x, ⟨h, rfl⟩, rfl⟩⟩
    rw [hdom_id] at hdom; rw [hrng_id] at hrng
    exact ⟨hpersp.isLineProjectivity, hdom, hrng⟩
  | @of_lineProj P hP =>
    intro L₁ L₂ hL₁ hL₂ hsub himg
    have hL₁_eq : Prod.fst '' P = L₁ :=
      (hAffSp.isRanked L₁ (Prod.fst '' P) (isFlat_of_isLine hL₁) (isFlat_of_isLine hP.2.1) hsub
        (by rw [((isLine_iff_isFlat_and_rank_eq_two L₁).mp hL₁).2,
                ((isLine_iff_isFlat_and_rank_eq_two (Prod.fst '' P)).mp hP.2.1).2])
        (by rw [((isLine_iff_isFlat_and_rank_eq_two L₁).mp
          hL₁).2]; exact Cardinal.natCast_lt_aleph0)).symm
    have hL₂_eq : Prod.snd '' P = L₂ := by
      rw [← himg, ← hL₁_eq]
      ext y
      exact ⟨fun ⟨⟨x, y'⟩, hxy, hEq⟩ => ⟨x, ⟨(x, y'), hxy, rfl⟩, hEq ▸ hxy⟩,
        fun ⟨x, _, hxy⟩ => ⟨(x, y), hxy, rfl⟩⟩
    have hinter : P ∩ (L₁ ×ˢ L₂) = P := by
      ext ⟨x, y⟩
      exact ⟨fun h => h.1, fun h => ⟨h, hL₁_eq ▸ ⟨(x, y), h, rfl⟩, hL₂_eq ▸ ⟨(x, y), h, rfl⟩⟩⟩
    rw [hinter]
    obtain ⟨hpersp, hdom, hrng⟩ := extendRel_isLinePerspectivity hPC hAffSp hP
    exact ⟨hpersp.isLineProjectivity, hL₁_eq ▸ hdom, hL₂_eq ▸ hrng⟩
  | @comp F G hF hG ihF ihG =>
    intro L₁ L₂ hL₁ hL₂ hsub himg
    have hG_props := inLineAffMonoid_props hAffSp hG
    have hL₁_G : L₁ ⊆ Prod.fst '' G := fun x hx => by
      rcases hsub hx with ⟨⟨x', z⟩, ⟨y, hxy, _⟩, rfl⟩
      exact ⟨(x', y), hxy, rfl⟩
    set M : Set A := relImage G L₁
    have hM_line : IsLine M := by
      rw [isLine_iff_isFlat_and_rank_eq_two]
      exact ⟨hG_props.2.1.1 L₁ (isFlat_of_isLine hL₁), by
        rw [rank_relImage_eq_of_isFlatPartialInj hAffSp.isRanked hG_props.2.1 hG_props.1 hL₁_G,
            ((isLine_iff_isFlat_and_rank_eq_two L₁).mp hL₁).2]⟩
    have hM_F : M ⊆ Prod.fst '' F := by
      intro y hy
      rcases hy with ⟨x, hxL₁, hxy⟩
      have hx_dom : x ∈ Prod.fst '' relComp F G := hsub hxL₁
      rcases hx_dom with ⟨⟨x', z⟩, ⟨y', hxy', hy'z⟩, rfl⟩
      have hyy' : y = y' := hG_props.1.1 x' y y' hxy hxy'
      exact ⟨(y, z), hyy'.symm ▸ hy'z, rfl⟩
    have hM_img : relImage F M = L₂ := by
      rw [← himg]; ext z
      exact ⟨fun ⟨y, ⟨x, hxL₁, hxy⟩, hyz⟩ => ⟨x, hxL₁, ⟨y, hxy, hyz⟩⟩,
        fun ⟨x, hxL₁, ⟨y, hxy, hyz⟩⟩ => ⟨y, ⟨x, hxL₁, hxy⟩, hyz⟩⟩
    obtain ⟨hG_proj, hG_dom, hG_rng⟩ := ihG hL₁ hM_line hL₁_G rfl
    obtain ⟨hF_proj, hF_dom, hF_rng⟩ := ihF hM_line hL₂ hM_F hM_img
    have hcomp_proj : IsLineProjectivity
        (relComp (extendRel (F ∩ (M ×ˢ L₂))) (extendRel (G ∩ (L₁ ×ˢ M)))) :=
      hF_proj.comp hG_proj (hG_rng.trans hF_dom.symm)
    -- Show `relComp (extendRel (F ∩ M ×ˢ L₂)) (extendRel (G ∩ L₁ ×ˢ M)) =
    -- extendRel (relComp F G ∩ L₁ ×ˢ L₂)`.
    have hdom_G : Prod.fst '' (G ∩ (L₁ ×ˢ M)) = L₁ := by
      ext x; constructor
      · rintro ⟨⟨x', y⟩, ⟨_, hx', _⟩, rfl⟩; exact hx'
      · intro hx; rcases hL₁_G hx with ⟨⟨x', y⟩, hxy, rfl⟩
        exact ⟨(x', y), ⟨hxy, hx, ⟨x', hx, hxy⟩⟩, rfl⟩
    have hrng_G : Prod.snd '' (G ∩ (L₁ ×ˢ M)) = M := by
      ext y; constructor
      · rintro ⟨⟨x, y'⟩, ⟨_, _, hy'⟩, rfl⟩; exact hy'
      · rintro ⟨x, hx, hxy⟩; exact ⟨(x, y), ⟨hxy, hx, ⟨x, hx, hxy⟩⟩, rfl⟩
    have hdom_F : Prod.fst '' (F ∩ (M ×ˢ L₂)) = M := by
      ext y; constructor
      · rintro ⟨⟨y', z⟩, ⟨_, hy', _⟩, rfl⟩; exact hy'
      · intro hy; rcases hM_F hy with ⟨⟨y', z⟩, hyz, rfl⟩
        exact ⟨(y', z), ⟨hyz, hy, hM_img ▸ ⟨y', hy, hyz⟩⟩, rfl⟩
    have hrng_F : Prod.snd '' (F ∩ (M ×ˢ L₂)) = L₂ := by
      ext z; constructor
      · rintro ⟨⟨y, z'⟩, ⟨_, _, hz'⟩, rfl⟩; exact hz'
      · intro hz; rw [← hM_img] at hz; rcases hz with ⟨y, hy, hyz⟩
        exact ⟨(y, z), ⟨hyz, hy, hM_img ▸ ⟨y, hy, hyz⟩⟩, rfl⟩
    have hdom_FG : Prod.fst '' (relComp F G ∩ (L₁ ×ˢ L₂)) = L₁ := by
      ext x; constructor
      · rintro ⟨⟨x', z⟩, ⟨_, hx', _⟩, rfl⟩; exact hx'
      · intro hx; rcases hsub hx with ⟨⟨x', z⟩, hxz, rfl⟩
        exact ⟨(x', z), ⟨hxz, hx, himg ▸ ⟨x', hx, hxz⟩⟩, rfl⟩
    have hrng_FG : Prod.snd '' (relComp F G ∩ (L₁ ×ˢ L₂)) = L₂ := by
      ext z; constructor
      · rintro ⟨⟨x, z'⟩, ⟨_, _, hz'⟩, rfl⟩; exact hz'
      · intro hz; rw [← himg] at hz; rcases hz with ⟨x, hx, hxz⟩
        exact ⟨(x, z), ⟨hxz, hx, himg ▸ ⟨x, hx, hxz⟩⟩, rfl⟩
    have heq_comp : relComp (extendRel (F ∩ (M ×ˢ L₂))) (extendRel (G ∩ (L₁ ×ˢ M))) =
        extendRel (relComp F G ∩ (L₁ ×ˢ L₂)) := by
      ext ⟨x, z⟩
      simp only [extendRel, hdom_G, hrng_G, hdom_F, hrng_F, hdom_FG, hrng_FG]
      simp only [relComp, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_prod]
      constructor
      · rintro ⟨y, (⟨⟨u, v⟩, ⟨huv, hu, hv⟩, hEq1⟩ | ⟨hx, hy1⟩),
                   (⟨⟨v', w⟩, ⟨hv'w, hv', hw⟩, hEq2⟩ | ⟨hy2, hz⟩)⟩
        · rw [Prod.mk.injEq] at hEq1 hEq2
          rcases hEq1 with ⟨rfl, rfl⟩
          rcases hEq2 with ⟨hv_eq, rfl⟩
          have hvv' : v = v' := Subtype.ext hv_eq.symm
          subst hvv'
          exact Or.inl ⟨(u, w), ⟨⟨v, huv, hv'w⟩, hu, hw⟩, rfl⟩
        · rw [Prod.mk.injEq] at hEq1; rcases hEq1 with ⟨rfl, rfl⟩; exact absurd v.2 hy2.2
        · rw [Prod.mk.injEq] at hEq2; rcases hEq2 with ⟨rfl, rfl⟩; exact absurd v'.2 hy1.2
        · exact Or.inr ⟨hx, hz⟩
      · rintro (⟨⟨u, w⟩, ⟨⟨v, huv, hvw⟩, hu, hw⟩, hEq⟩ | ⟨hx, hz⟩)
        · rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
          have hv : v ∈ M := ⟨u, hu, huv⟩
          exact ⟨v.1, Or.inl ⟨(u, v), ⟨huv, hu, hv⟩, rfl⟩,
            Or.inl ⟨(v, w), ⟨hvw, hv, hw⟩, rfl⟩⟩
        · obtain ⟨m, hm, _⟩ := existsUnique_horizon_point hPC hAffSp hM_line
          exact ⟨m, Or.inr ⟨hx, hm⟩, Or.inr ⟨hm, hz⟩⟩
    rw [← heq_comp]
    refine ⟨hcomp_proj, ?_, ?_⟩
    · exact (relComp_dom_rng_of_eq (hG_rng.trans hF_dom.symm)).1.trans hG_dom
    · exact (relComp_dom_rng_of_eq (hG_rng.trans hF_dom.symm)).2.trans hF_rng

/-- Lemma 24.6.2: Every line affinity `P` in `A` extends to a line projectivity
`extendRel P` in the projective completion `X`. -/
theorem extendRel_isLineProjectivity {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {P : Set (A × A)} (hP : IsLineAffinity P) :
    IsLineProjectivity (extendRel P) ∧
    Prod.fst '' extendRel P = flatHull (Subtype.val '' (Prod.fst '' P) : Set X) ∧
    Prod.snd '' extendRel P = flatHull (Subtype.val '' (Prod.snd '' P) : Set X) := by
  have hinter : P ∩ ((Prod.fst '' P) ×ˢ (Prod.snd '' P)) = P := by
    ext ⟨x, y⟩
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨(x, y), h, rfl⟩, ⟨(x, y), h, rfl⟩⟩⟩
  have himg : relImage P (Prod.fst '' P) = Prod.snd '' P := by
    ext y
    exact ⟨fun ⟨x, _, hxy⟩ => ⟨(x, y), hxy, rfl⟩,
      fun ⟨⟨x, y'⟩, hxy, hEq⟩ => ⟨x, ⟨(x, y'), hxy, rfl⟩, hEq ▸ hxy⟩⟩
  have h := extendRel_inter_isLineProjectivity hPC hAffSp hP.2.2.2 hP.2.1 hP.2.2.1 subset_rfl himg
  rw [hinter] at h
  exact h

/-- Lemma 24.6.3: For any Pappian quadruple `z v u i` with `z, v, u ∈ A` and `i ∉ A`,
the triple `(z, v, u)` is Desarguesian in `A`; moreover, projectively equivalent
Pappian quadruples in `A³ × H` yield affinely equivalent triples in `A`. -/
theorem isDesarguesianTriple_of_isPappianQuad {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {z v u : A} {i : X} (hi : i ∉ A) (hPap : IsPappianQuad z.1 v.1 u.1 i) :
    IsDesarguesianTriple z v u := by
  have hPS := hPC.isProjectiveSpace hAffSp
  have hzu : z ≠ u := fun hEq => hPap.1.ne_zu (congrArg Subtype.val hEq)
  have hlt : IsLineTriple z v u := ⟨hzu, (line_subliner_eq_preimage z u).symm ▸ hPap.1.2⟩
  rw [isDesarguesianTriple_iff_fix hAffSp hlt]
  intro F hF hz hu
  obtain ⟨hF_proj, _, _⟩ := extendRel_isLineProjectivity hPC hAffSp hF
  have hdomF : Prod.fst '' F = line z u := hF.dom_eq_line hzu hz hu
  have hrngF : Prod.snd '' F = line z u := hF.rng_eq_line hzu hz hu
  have hline_amb : flatHull (Subtype.val '' (line z u : Set A) : Set X) = line z.1 u.1 :=
    (ambient_line_of_subliner_line ⟨z, u, hzu, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z, refl_left z u, rfl⟩)
      (subset_flatHull _ ⟨u, refl_right z u, rfl⟩)
      hPap.1.ne_zu |>.symm
  have hi_mem : i ∈ flatHull (Subtype.val '' (Prod.fst '' F) : Set X) \ A := by
    rw [hdomF, hline_amb]; exact ⟨hPap.1.i_mem_line_zu, hi⟩
  have hFi : (i, i) ∈ extendRel F :=
    Or.inr ⟨hi_mem, by rw [hrngF, ← hdomF]; exact hi_mem⟩
  have hFv : (v.1, v.1) ∈ extendRel F :=
    (isPappianQuad_iff_fix hPS hPap.1).mp hPap _ hF_proj
      (Or.inl ⟨(z, z), hz, rfl⟩) (Or.inl ⟨(u, u), hu, rfl⟩) hFi
  rcases hFv with ⟨⟨a, b⟩, hab, hEq⟩ | ⟨hvH, _⟩
  · rw [Prod.mk.injEq] at hEq
    rcases hEq with ⟨ha_eq, hb_eq⟩
    have ha : a = v := Subtype.ext ha_eq
    have hb : b = v := Subtype.ext hb_eq
    subst ha; subst hb; exact hab
  · exact absurd v.2 hvH.2

theorem affEquiv_of_projEquiv_pappian {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {z₁ v₁ u₁ z₂ v₂ u₂ : A} {i₁ i₂ : X} (hi₁ : i₁ ∉ A) (hi₂ : i₂ ∉ A)
    (hPap₁ : IsPappianQuad z₁.1 v₁.1 u₁.1 i₁) (hPap₂ : IsPappianQuad z₂.1 v₂.1 u₂.1 i₂)
    (heq : ProjEquiv z₁.1 v₁.1 u₁.1 i₁ z₂.1 v₂.1 u₂.1 i₂) :
    AffEquiv z₁ v₁ u₁ z₂ v₂ u₂ := by
  have hPS := hPC.isProjectiveSpace hAffSp
  have hzu₁ : z₁ ≠ u₁ := fun hEq => hPap₁.1.ne_zu (congrArg Subtype.val hEq)
  have hzu₂ : z₂ ≠ u₂ := fun hEq => hPap₂.1.ne_zu (congrArg Subtype.val hEq)
  obtain ⟨P₁, P₂, _, hF, hFdom, hFrng, hFz, hFu⟩ :=
    exists_lineAffinity_two_points hAffSp hzu₁ hzu₂
  set F := relComp P₂ P₁
  obtain ⟨hF_proj, _, _⟩ := extendRel_isLineProjectivity hPC hAffSp hF
  have hline₁ : flatHull (Subtype.val '' (line z₁ u₁ : Set A) : Set X) = line z₁.1 u₁.1 :=
    (ambient_line_of_subliner_line ⟨z₁, u₁, hzu₁, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z₁, refl_left z₁ u₁, rfl⟩)
      (subset_flatHull _ ⟨u₁, refl_right z₁ u₁, rfl⟩) hPap₁.1.ne_zu |>.symm
  have hline₂ : flatHull (Subtype.val '' (line z₂ u₂ : Set A) : Set X) = line z₂.1 u₂.1 :=
    (ambient_line_of_subliner_line ⟨z₂, u₂, hzu₂, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z₂, refl_left z₂ u₂, rfl⟩)
      (subset_flatHull _ ⟨u₂, refl_right z₂ u₂, rfl⟩) hPap₂.1.ne_zu |>.symm
  have hFi : (i₁, i₂) ∈ extendRel F :=
    Or.inr ⟨by rw [hFdom, hline₁]; exact ⟨hPap₁.1.i_mem_line_zu, hi₁⟩,
            by rw [hFrng, hline₂]; exact ⟨hPap₂.1.i_mem_line_zu, hi₂⟩⟩
  -- Find `v₂'` such that `(v₁, v₂') ∈ F`.
  have hv₁_dom : v₁ ∈ Prod.fst '' F :=
    hFdom.symm ▸ ((line_subliner_eq_preimage z₁ u₁).symm ▸ hPap₁.1.2)
  rcases hv₁_dom with ⟨⟨v₁', v₂'⟩, hFv, rfl⟩
  have hv₂'_memA : v₂' ∈ line z₂ u₂ := hFrng ▸ ⟨(v₁', v₂'), hFv, rfl⟩
  have hv₂'_mem : v₂'.1 ∈ line z₂.1 u₂.1 := by
    rw [line_subliner_eq_preimage] at hv₂'_memA
    exact hv₂'_memA
  have heq' : ProjEquiv z₂.1 v₂'.1 u₂.1 i₂ z₁.1 v₁'.1 u₁.1 i₁ :=
    ProjEquiv.symm ⟨extendRel F, hF_proj, Or.inl ⟨(z₁, z₂), hFz, rfl⟩,
      Or.inl ⟨(v₁', v₂'), hFv, rfl⟩, Or.inl ⟨(u₁, u₂), hFu, rfl⟩, hFi⟩
  have heq_v₂ : ProjEquiv z₂.1 v₂'.1 u₂.1 i₂ z₂.1 v₂.1 u₂.1 i₂ :=
    heq'.trans hPap₁.1.ne_zu heq
  have hv_eq : v₂'.1 = v₂.1 :=
    (hPap₂.2 z₂.1 u₂.1 i₂ hPap₂.1.1).unique ⟨hv₂'_mem, heq_v₂⟩
      ⟨hPap₂.1.2, ProjEquiv.refl hPS hPap₂.1⟩
  have hv_eq' : v₂' = v₂ := Subtype.ext hv_eq
  exact ⟨F, hF, hFz, hv_eq' ▸ hFv, hFu⟩

/-! ### The map `Ψ_A : 𝔽_X → ℝ_A` and Theorem 24.6.4 -/

/-- Helper: every finite proscalar `α ∈ 𝔽_X` has a representative `(z, v, u, i)`
with `z, v, u ∈ A` and `i ∉ A`. -/
lemma exists_affine_rep_of_finiteProscalar {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {α : Set (X × X × X × X)} (hα : α ∈ finiteProscalarSet X) :
    ∃ (z v u : A) (i : X), i ∉ A ∧ (z.1, v.1, u.1, i) ∈ α := by
  have hPS := hPC.isProjectiveSpace hAffSp
  obtain ⟨z, u, hzu⟩ := hAffSp.exists_two_ne
  obtain ⟨i, hi_mem, _⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
  have hline_amb : flatHull (Subtype.val '' (line z u : Set A) : Set X) = line z.1 u.1 :=
    (ambient_line_of_subliner_line ⟨z, u, hzu, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z, refl_left z u, rfl⟩)
      (subset_flatHull _ ⟨u, refl_right z u, rfl⟩) (Subtype.coe_ne_coe.mpr hzu) |>.symm
  have hi_zu : i ∈ line z.1 u.1 := hline_amb ▸ hi_mem.1
  have ht : IsCollinearTriple z.1 u.1 i :=
    isCollinearTriple_iff_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr hzu,
      fun hEq => hi_mem.2 (hEq ▸ z.2), fun hEq => hi_mem.2 (hEq ▸ u.2), hi_zu⟩
  obtain ⟨v, hv_zu, hv_mem⟩ := exists_mem_proportion hPS ht hα.1.isProportion
  have hvi : v ≠ i := by
    intro hEq
    have hq : IsProjQuad z.1 v u.1 i := ⟨ht, hv_zu⟩
    exact hα.2 ((hα.1.isProportion.proportion_eq_of_mem hPS hv_mem).symm.trans
      ((proportion_eq_inftyProscalar_iff hPS hq).mpr hEq))
  have hvA : v ∈ A := by
    by_contra hv_not_A
    obtain ⟨p, _, hp_uniq⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
    have h1 := hp_uniq v ⟨hline_amb.symm ▸ hv_zu, hv_not_A⟩
    have h2 := hp_uniq i ⟨hline_amb.symm ▸ hi_zu, hi_mem.2⟩
    exact hvi (h1.trans h2.symm)
  exact ⟨z, ⟨v, hvA⟩, u, i, hi_mem.2, hv_mem⟩

/-- The canonical map `Ψ_A : 𝔽_X → ℝ_A` (Theorem 24.6.4). -/
noncomputable def psiA {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (α : FiniteProscalar X) : Scalar A :=
  let h := exists_affine_rep_of_finiteProscalar hPC hAffSp α.2
  let z := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  let u := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  ⟨portion z v u, ⟨z, v, u,
    isDesarguesianTriple_of_isPappianQuad hPC hAffSp hspec.1
      (α.2.1.isPappianQuad_of_mem (hPC.isProjectiveSpace hAffSp) hspec.2), rfl⟩⟩

lemma psiA_eq_portion {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (α : FiniteProscalar X) {z v u : A} {i : X}
    (hi : i ∉ A) (hmem : (z.1, v.1, u.1, i) ∈ α.1) :
    (psiA hPC hAffSp α).1 = portion z v u := by
  have hPS := hPC.isProjectiveSpace hAffSp
  unfold psiA
  dsimp only
  set h := exists_affine_rep_of_finiteProscalar hPC hAffSp α.2
  set z₀ := Classical.choose h
  set v₀ := Classical.choose (Classical.choose_spec h)
  set u₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  set i₀ :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  have hspec :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  have hPap₀ : IsPappianQuad z₀.1 v₀.1 u₀.1 i₀ := α.2.1.isPappianQuad_of_mem hPS hspec.2
  have hPap : IsPappianQuad z.1 v.1 u.1 i := α.2.1.isPappianQuad_of_mem hPS hmem
  have heq : ProjEquiv z₀.1 v₀.1 u₀.1 i₀ z.1 v.1 u.1 i :=
    (proportion_eq_proportion_iff hPS hPap₀.1 hPap.1).mp
      ((α.2.1.isProportion.proportion_eq_of_mem hPS hspec.2).trans
        (α.2.1.isProportion.proportion_eq_of_mem hPS hmem).symm)
  have hAffEq := affEquiv_of_projEquiv_pappian hPC hAffSp hspec.1 hi hPap₀ hPap heq
  have hlt₀ : IsLineTriple z₀ v₀ u₀ :=
    (isDesarguesianTriple_of_isPappianQuad hPC hAffSp hspec.1 hPap₀).1
  have hlt : IsLineTriple z v u :=
    (isDesarguesianTriple_of_isPappianQuad hPC hAffSp hi hPap).1
  exact (portion_eq_portion_iff hAffSp hlt₀ hlt).mpr hAffEq

/-- Theorem 24.6.4(1): `Ψ_A : 𝔽_X → ℝ_A` is injective. -/
theorem psiA_injective {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :
    Function.Injective (psiA hPC hAffSp) := by
  have hPS := hPC.isProjectiveSpace hAffSp
  intro α β hEq
  obtain ⟨z, u, hzu⟩ := hAffSp.exists_two_ne
  obtain ⟨i, hi_mem, _⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
  have hline_amb : flatHull (Subtype.val '' (line z u : Set A) : Set X) = line z.1 u.1 :=
    (ambient_line_of_subliner_line ⟨z, u, hzu, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z, refl_left z u, rfl⟩)
      (subset_flatHull _ ⟨u, refl_right z u, rfl⟩) (Subtype.coe_ne_coe.mpr hzu) |>.symm
  have hi_zu : i ∈ line z.1 u.1 := hline_amb ▸ hi_mem.1
  have ht : IsCollinearTriple z.1 u.1 i :=
    isCollinearTriple_iff_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr hzu,
      fun h => hi_mem.2 (h ▸ z.2), fun h => hi_mem.2 (h ▸ u.2), hi_zu⟩
  obtain ⟨a_x, ha_zu, ha_mem⟩ := exists_mem_proportion hPS ht α.2.1.isProportion
  obtain ⟨b_x, hb_zu, hb_mem⟩ := exists_mem_proportion hPS ht β.2.1.isProportion
  have haA : a_x ∈ A := by
    by_contra hnot
    obtain ⟨p, _, hp_uniq⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
    have hai : a_x = i :=
      (hp_uniq a_x ⟨hline_amb.symm ▸ ha_zu, hnot⟩).trans
        (hp_uniq i ⟨hline_amb.symm ▸ hi_zu, hi_mem.2⟩).symm
    exact α.2.2 ((α.2.1.isProportion.proportion_eq_of_mem hPS ha_mem).symm.trans
      ((proportion_eq_inftyProscalar_iff hPS ⟨ht, ha_zu⟩).mpr hai))
  have hbA : b_x ∈ A := by
    by_contra hnot
    obtain ⟨p, _, hp_uniq⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
    have hbi : b_x = i :=
      (hp_uniq b_x ⟨hline_amb.symm ▸ hb_zu, hnot⟩).trans
        (hp_uniq i ⟨hline_amb.symm ▸ hi_zu, hi_mem.2⟩).symm
    exact β.2.2 ((β.2.1.isProportion.proportion_eq_of_mem hPS hb_mem).symm.trans
      ((proportion_eq_inftyProscalar_iff hPS ⟨ht, hb_zu⟩).mpr hbi))
  set a : A := ⟨a_x, haA⟩
  set b : A := ⟨b_x, hbA⟩
  have hpor : portion z a u = portion z b u := by
    rw [← psiA_eq_portion hPC hAffSp α hi_mem.2 ha_mem,
        ← psiA_eq_portion hPC hAffSp β hi_mem.2 hb_mem, hEq]
  have hAffEq : AffEquiv z a u z b u :=
    (portion_eq_portion_iff hAffSp ⟨hzu, (line_subliner_eq_preimage z u).symm ▸ ha_zu⟩
      ⟨hzu, (line_subliner_eq_preimage z u).symm ▸ hb_zu⟩).mp hpor
  rcases hAffEq with ⟨F, hF, hFz, hFab, hFu⟩
  obtain ⟨hF_proj, _, _⟩ := extendRel_isLineProjectivity hPC hAffSp hF
  have hdomF : Prod.fst '' F = line z u := hF.dom_eq_line hzu hFz hFu
  have hrngF : Prod.snd '' F = line z u := hF.rng_eq_line hzu hFz hFu
  have hFi : (i, i) ∈ extendRel F :=
    Or.inr ⟨by rw [hdomF, hline_amb]; exact ⟨hi_zu, hi_mem.2⟩,
            by rw [hrngF, hline_amb]; exact ⟨hi_zu, hi_mem.2⟩⟩
  have heq : ProjEquiv z.1 a.1 u.1 i z.1 b.1 u.1 i :=
    ⟨extendRel F, hF_proj, Or.inl ⟨(z, z), hFz, rfl⟩, Or.inl ⟨(a, b), hFab, rfl⟩,
      Or.inl ⟨(u, u), hFu, rfl⟩, hFi⟩
  exact Subtype.ext (by
    rw [← α.2.1.isProportion.proportion_eq_of_mem hPS ha_mem,
        ← β.2.1.isProportion.proportion_eq_of_mem hPS hb_mem]
    exact (proportion_eq_proportion_iff hPS ⟨ht, ha_zu⟩ ⟨ht, hb_zu⟩).mpr heq)

/-- Theorem 24.6.4(2): `Ψ_A(0) = 0` and `Ψ_A(1) = 1`. -/
theorem psiA_zero {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :
    (psiA hPC hAffSp ⟨zeroProscalar X,
      ⟨zeroProscalar_isProscalar (hPC.isProjectiveSpace hAffSp),
       zeroProscalar_ne_inftyProscalar (hPC.isProjectiveSpace hAffSp)⟩⟩).1 = zeroScalar A := by
  obtain ⟨z, u, hzu⟩ := hAffSp.exists_two_ne
  obtain ⟨i, hi_mem, _⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
  have hline_amb : flatHull (Subtype.val '' (line z u : Set A) : Set X) = line z.1 u.1 :=
    (ambient_line_of_subliner_line ⟨z, u, hzu, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z, refl_left z u, rfl⟩)
      (subset_flatHull _ ⟨u, refl_right z u, rfl⟩) (Subtype.coe_ne_coe.mpr hzu) |>.symm
  have ht : IsCollinearTriple z.1 u.1 i :=
    isCollinearTriple_iff_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr hzu,
      fun h => hi_mem.2 (h ▸ z.2), fun h => hi_mem.2 (h ▸ u.2), hline_amb ▸ hi_mem.1⟩
  rw [psiA_eq_portion hPC hAffSp _ hi_mem.2
    (show (z.1, z.1, u.1, i) ∈ zeroProscalar X from ⟨⟨ht, refl_left z.1 u.1⟩, rfl⟩)]
  exact (zeroScalar_eq_portion hAffSp hzu).symm

theorem psiA_one {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) :
    (psiA hPC hAffSp ⟨oneProscalar X,
      ⟨oneProscalar_isProscalar (hPC.isProjectiveSpace hAffSp),
       oneProscalar_ne_inftyProscalar (hPC.isProjectiveSpace hAffSp)⟩⟩).1 = oneScalar A := by
  obtain ⟨z, u, hzu⟩ := hAffSp.exists_two_ne
  obtain ⟨i, hi_mem, _⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzu, rfl⟩
  have hline_amb : flatHull (Subtype.val '' (line z u : Set A) : Set X) = line z.1 u.1 :=
    (ambient_line_of_subliner_line ⟨z, u, hzu, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z, refl_left z u, rfl⟩)
      (subset_flatHull _ ⟨u, refl_right z u, rfl⟩) (Subtype.coe_ne_coe.mpr hzu) |>.symm
  have ht : IsCollinearTriple z.1 u.1 i :=
    isCollinearTriple_iff_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr hzu,
      fun h => hi_mem.2 (h ▸ z.2), fun h => hi_mem.2 (h ▸ u.2), hline_amb ▸ hi_mem.1⟩
  rw [psiA_eq_portion hPC hAffSp _ hi_mem.2
    (show (z.1, u.1, u.1, i) ∈ oneProscalar X from ⟨⟨ht, refl_right z.1 u.1⟩, rfl⟩)]
  exact (oneScalar_eq_portion hAffSp hzu).symm

/-- Theorem 24.6.4(3): `Ψ_A(α · β) = Ψ_A(α) · Ψ_A(β)` for `α, β ∈ 𝔽_X`. -/
theorem psiA_mul {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (α β : FiniteProscalar X) :
    (psiA hPC hAffSp ⟨proscalarMul α.1 β.1,
      proscalarMul_mem_finiteProscalarSet (hPC.isProjectiveSpace hAffSp) α.2 β.2⟩).1 =
    portionMul (psiA hPC hAffSp α).1 (psiA hPC hAffSp β).1 := by
  have hPS := hPC.isProjectiveSpace hAffSp
  by_cases hβ0 : β.1 = zeroProscalar X
  · have h0_mem : zeroProscalar X ∈ finiteProscalarSet X :=
      ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩
    have hβ_eq : β = ⟨zeroProscalar X, h0_mem⟩ := Subtype.ext hβ0
    subst hβ_eq
    have hmul : proscalarMul α.1 (zeroProscalar X) = zeroProscalar X :=
      proscalarMul_zero_right hPS α.2.2
    have hsub : (⟨proscalarMul α.1 (zeroProscalar X),
        proscalarMul_mem_finiteProscalarSet hPS α.2 h0_mem⟩ : FiniteProscalar X) =
        ⟨zeroProscalar X, h0_mem⟩ := Subtype.ext hmul
    rw [hsub, psiA_zero hPC hAffSp, portionMul_zeroScalar]
  by_cases hα0 : α.1 = zeroProscalar X
  · have h0_mem : zeroProscalar X ∈ finiteProscalarSet X :=
      ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩
    have hα_eq : α = ⟨zeroProscalar X, h0_mem⟩ := Subtype.ext hα0
    subst hα_eq
    have hmul : proscalarMul (zeroProscalar X) β.1 = zeroProscalar X :=
      proscalarMul_zero_left hPS β.2.2
    have hsub : (⟨proscalarMul (zeroProscalar X) β.1,
        proscalarMul_mem_finiteProscalarSet hPS h0_mem β.2⟩ : FiniteProscalar X) =
        ⟨zeroProscalar X, h0_mem⟩ := Subtype.ext hmul
    rw [hsub, psiA_zero hPC hAffSp,
        (portionMul_zero_and_zero_mul hAffSp (psiA hPC hAffSp β).2.isPortion).2]
  obtain ⟨z, b, u, i, hi, hbu_mem⟩ := exists_affine_rep_of_finiteProscalar hPC hAffSp β.2
  have hq2 : IsProjQuad z.1 b.1 u.1 i := β.2.1.isProportion.isProjQuad_of_mem hbu_mem
  have hbz : b.1 ≠ z.1 := fun hEq =>
    hβ0 ((β.2.1.isProportion.proportion_eq_of_mem hPS hbu_mem).symm.trans
      ((proportion_eq_zeroProscalar_iff hPS hq2).mpr hEq))
  have hbi : b.1 ≠ i := fun hEq => hi (hEq ▸ b.2)
  have ht_zbi : IsCollinearTriple z.1 b.1 i := (hq2.swap_vu hbz hbi).1
  obtain ⟨a_x, ha_zb, hab_mem⟩ := exists_mem_proportion hPS ht_zbi α.2.1.isProportion
  have hbzA : b ≠ z := fun hEq => hbz (congrArg Subtype.val hEq)
  have hline_amb : flatHull (Subtype.val '' (line z b : Set A) : Set X) = line z.1 b.1 :=
    (ambient_line_of_subliner_line ⟨z, b, hbzA.symm, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨z, refl_left z b, rfl⟩)
      (subset_flatHull _ ⟨b, refl_right z b, rfl⟩) hbz.symm |>.symm
  have haA : a_x ∈ A := by
    by_contra hnot
    obtain ⟨p, _, hp_uniq⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, b, hbzA.symm, rfl⟩
    have hai : a_x = i :=
      (hp_uniq a_x ⟨hline_amb.symm ▸ ha_zb, hnot⟩).trans
        (hp_uniq i ⟨hline_amb.symm ▸ (isCollinearTriple_iff_mem_line.mp ht_zbi).2.2.2, hi⟩).symm
    exact α.2.2 ((α.2.1.isProportion.proportion_eq_of_mem hPS hab_mem).symm.trans
      ((proportion_eq_inftyProscalar_iff hPS ⟨ht_zbi, ha_zb⟩).mpr hai))
  set a : A := ⟨a_x, haA⟩
  have hα_prop : α.1 ∈ nonzeroFiniteProportionSet X :=
    ⟨α.2.1.isProportion, fun h => h.elim hα0 α.2.2⟩
  have hβ_prop : β.1 ∈ nonzeroFiniteProportionSet X :=
    ⟨β.2.1.isProportion, fun h => h.elim hβ0 β.2.2⟩
  have hmul_eq : proscalarMul α.1 β.1 = proportion z.1 a.1 u.1 i := by
    rw [proscalarMul_eq_proportionMul hα0 α.2.2 hβ0 β.2.2]
    exact proportionMul_eq_proportion hPS hα_prop hβ_prop (Or.inl α.2.1) hab_mem hbu_mem
  have hq3 : IsProjQuad z.1 a.1 u.1 i :=
    ⟨hq2.1, hq2.line_zi_eq_zu ▸ IsProjQuad.mem_line_zi ⟨ht_zbi, ha_zb⟩⟩
  have hau_mem : (z.1, a.1, u.1, i) ∈ proscalarMul α.1 β.1 :=
    hmul_eq.symm ▸ mem_proportion_self hPS hq3
  rw [psiA_eq_portion hPC hAffSp _ hi hau_mem]
  have hα_psi := psiA_eq_portion hPC hAffSp α hi (show (z.1, a.1, b.1, i) ∈ α.1 from hab_mem)
  have hβ_psi := psiA_eq_portion hPC hAffSp β hi hbu_mem
  have hlt1 : IsLineTriple z a b :=
    ⟨hbzA.symm, (line_subliner_eq_preimage z b).symm ▸ ha_zb⟩
  have hlt2 : IsLineTriple z b u :=
    ⟨fun hEq => hq2.ne_zu (congrArg Subtype.val hEq),
     (line_subliner_eq_preimage z u).symm ▸ hq2.2⟩
  have h1 : (z, a, b) ∈ (psiA hPC hAffSp α).1 := hα_psi.symm ▸ mem_portion_self hAffSp hlt1
  have h2 : (z, b, u) ∈ (psiA hPC hAffSp β).1 := hβ_psi.symm ▸ mem_portion_self hAffSp hlt2
  exact (portionMul_eq_portion hAffSp (psiA hPC hAffSp α).2.isPortion
    (psiA hPC hAffSp β).2.isPortion (Or.inl (psiA hPC hAffSp α).2) h1 h2).symm

/-- Theorem 24.6.4(4): `Ψ_A(1 - α) = 1 - Ψ_A(α)` for `α ∈ 𝔽_X`. -/
theorem psiA_subOne {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (α : FiniteProscalar X) :
    (psiA hPC hAffSp ⟨proportionSubOne α.1,
      ⟨α.2.1.subOne (hPC.isProjectiveSpace hAffSp), fun h => by
        rw [Set.mem_singleton_iff] at h
        exact α.2.2 (by rw [← proportionSubOne_subOne α.1, h, proportionSubOne_infty]; rfl)⟩⟩).1 =
    portionSubOne (psiA hPC hAffSp α).1 := by
  obtain ⟨z, v, u, i, hi, hmem⟩ := exists_affine_rep_of_finiteProscalar hPC hAffSp α.2
  rw [psiA_eq_portion hPC hAffSp α hi hmem, portionSubOne_portion]
  exact psiA_eq_portion hPC hAffSp _ hi hmem

/-- Corollary 24.6.12: If `𝔽_X ≠ {0, 1}`, then for every hyperplane `H` of `X`
whose complement `A = X \ H` is an affine space, `A` is Thalesian. -/
theorem isThalesian_of_exists_finiteProscalar_ne_zero_ne_one {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (h : ∃ α : FiniteProscalar X, α.1 ≠ zeroProscalar X ∧ α.1 ≠ oneProscalar X) :
    IsThalesian A := by
  have hPS := hPC.isProjectiveSpace hAffSp
  rcases h with ⟨α, hα0, hα1⟩
  refine isThalesian_of_exists_scalar_ne_zero_ne_one hAffSp ⟨(psiA hPC hAffSp α).1,
    (psiA hPC hAffSp α).2, ?_, ?_⟩
  · intro h0
    have hEq : psiA hPC hAffSp α = psiA hPC hAffSp ⟨zeroProscalar X,
        ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩⟩ :=
      Subtype.ext (h0.trans (psiA_zero hPC hAffSp).symm)
    exact hα0 (congrArg Subtype.val (psiA_injective hPC hAffSp hEq))
  · intro h1
    have hEq : psiA hPC hAffSp α = psiA hPC hAffSp ⟨oneProscalar X,
        ⟨oneProscalar_isProscalar hPS, oneProscalar_ne_inftyProscalar hPS⟩⟩ :=
      Subtype.ext (h1.trans (psiA_one hPC hAffSp).symm)
    exact hα1 (congrArg Subtype.val (psiA_injective hPC hAffSp hEq))

end Liner
