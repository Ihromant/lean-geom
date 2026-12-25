import LeanGeom.Liner.LineAffinities.DesarguesianShears

/-!
# Line Affinities in Desarguesian Affine Spaces (§15.4)

This file formalizes §15.4 of *Liner Geometry*:
- `exists_lineTranslation_comp_lineShear_of_not_isParallel` (Lemma 15.4.1): if `A` is a line
  affinity in a Desarguesian affine space with `¬ IsParallel (dom[A]) (rng[A])` and `o ∈ dom[A]`,
  then `A = T ∘ R` for a line translation `T` and a line shear `R` centered at `o`.
- `lineAffinity_eq_of_not_isParallel_of_two_points` (Lemma 15.4.2): two line affinities between
  the same pair of non-parallel lines that agree on two distinct points are equal.
- `lineAffinity_eq_iff` (Theorem 15.4.3): two line affinities in a Desarguesian affine space
  coincide iff they have the same domain, the same range, and agree on two distinct points.
- `isDesarguesian_iff_existsUnique_lineAffinity` (Corollary 15.4.4): an affine space `X` is
  Desarguesian iff for any `x ≠ y` and `x' ≠ y'` there is a unique line affinity
  `line x y → line x' y'` sending `x ↦ x'` and `y ↦ y'`.
- `IsLineAffinity.eq_comp_two_shears_or_shifts` (Corollary 15.4.5): every line affinity in a
  Desarguesian affine space is a composition of two line shears or two line shifts.
- `IsLineAffinity.eq_comp_three_shears` (Proposition 15.4.6): every line affinity in a
  Desarguesian affine space is a composition of three line shears.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Helper: given a line `L` in an affine space `X`, there exists a line shear `R` with
`dom[R] = L`. -/
private lemma exists_lineShear_dom_eq (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) :
    ∃ R : Set (X × X), IsLineShear R ∧ Prod.fst '' R = L := by
  obtain ⟨o, hoL, x, hxL, hox⟩ := hL.exists_two_ne
  have hL_ne_univ : L ≠ Set.univ := by
    intro hu
    have h1 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
    rw [hu] at h1
    have h3 := hAffSp.three_le_rank
    rw [h1] at h3; norm_num at h3
  obtain ⟨y, hyL⟩ : ∃ y : X, y ∉ L := by
    by_contra h; push Not at h; exact hL_ne_univ (Set.eq_univ_of_forall h)
  have hoy : o ≠ y := fun heq => hyL (heq ▸ hoL)
  have hL' : IsLine (line o y) := ⟨o, y, hoy, rfl⟩
  have hLL'_ne : L ≠ line o y := fun heq => hyL (heq ▸ refl_right o y)
  have hconc : Concurrent L (line o y) :=
    Concurrent.of_inter_nonempty_ne hL hL' hLL'_ne ⟨o, hoL, refl_left o y⟩
  have hxL' : x ∉ line o y := fun hx' =>
    hLL'_ne (hL.eq_of_mem_two hL' hoL hxL (refl_left o y) hx' hox)
  obtain ⟨R, ⟨hR, hR_dom, _, _, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc ⟨hoL, refl_left o y⟩ hxL hxL'
      (refl_right o y) hyL
  exact ⟨R, hR, hR_dom⟩

/-- Helper: if `F ∘ G` has line domain `L` and `G` is a partial injection with line domain and
range, while `F` has line domain, then `dom[F ∘ G] = dom[G]`, `rng[G] = dom[F]`, and
`rng[F ∘ G] = rng[F]`. -/
private lemma relComp_eq_dom_mid_rng {F G : Set (X × X)}
    (hGinj : IsPartialInj G) (hFdom : IsLine (Prod.fst '' F))
    (hGdom : IsLine (Prod.fst '' G)) (hGrng : IsLine (Prod.snd '' G))
    (hdom : IsLine (Prod.fst '' relComp F G)) :
    Prod.fst '' relComp F G = Prod.fst '' G ∧
    Prod.snd '' G = Prod.fst '' F ∧
    Prod.snd '' relComp F G = Prod.snd '' F := by
  have hsub_G : Prod.fst '' relComp F G ⊆ Prod.fst '' G := by
    rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
  have hdom_eq : Prod.fst '' relComp F G = Prod.fst '' G :=
    isKRanked_two _ _ (isFlat_of_isLine hdom) (isFlat_of_isLine hGdom) hsub_G
      (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans
        ((isLine_iff_isFlat_and_rank_eq_two _).mp hGdom).2.symm)
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]; simp)
      (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
  have hsub_F : Prod.snd '' G ⊆ Prod.fst '' F := by
    rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
    have hx : x ∈ Prod.fst '' relComp F G := hdom_eq ▸ ⟨(x, y₀), hxy, rfl⟩
    obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
    have : y₁ = y₀ := hGinj.1 x₀ y₁ y₀ hxy₁ hxy
    exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
  have hmid_eq : Prod.snd '' G = Prod.fst '' F :=
    isKRanked_two _ _ (isFlat_of_isLine hGrng) (isFlat_of_isLine hFdom) hsub_F
      (((isLine_iff_isFlat_and_rank_eq_two _).mp hGrng).2.trans
        ((isLine_iff_isFlat_and_rank_eq_two _).mp hFdom).2.symm)
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hGrng).2]; simp)
      (((isLine_iff_isFlat_and_rank_eq_two _).mp hGrng).2.le)
  exact ⟨hdom_eq, hmid_eq, (relComp_dom_rng_of_eq hmid_eq).2⟩

/-- **Lemma 15.4.1.** Let `A` be a line affinity in a Desarguesian affine space `X`. If
`dom[A]` and `rng[A]` are not parallel, then for every `o ∈ dom[A]` there exist a line
translation `T` and a line shear `R` in `X` such that `A = T ∘ R`, `(o, o) ∈ R`,
`dom[R] = dom[A]`, `rng[R] = dom[T]`, and `rng[T] = rng[A]`. -/
lemma exists_lineTranslation_comp_lineShear_of_not_isParallel
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {A : Set (X × X)} (hA : IsLineAffinity A)
    (hnpar : ¬ IsParallel (Prod.fst '' A) (Prod.snd '' A))
    {o : X} (ho : o ∈ Prod.fst '' A) :
    ∃ T R : Set (X × X), IsLineTranslation T ∧ IsLineShear R ∧ (o, o) ∈ R ∧
      Prod.fst '' R = Prod.fst '' A ∧ Prod.snd '' R = Prod.fst '' T ∧
      Prod.snd '' T = Prod.snd '' A ∧ A = relComp T R := by
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  obtain ⟨T₀, T, l, hl_ne, _, hT, hl, hA_eq, hT₀_id⟩ :=
    exists_lineAffinity_thalesian_decomp hAffSp hTh hA o
  have hT₀_eq : T₀ = idRel (Prod.fst '' A) := hT₀_id ho
  obtain ⟨R₁, R₂, hR₁, hR₂, ho₁, ho₂, hfold⟩ :=
    foldr_lineShears_eq_comp_two hAffSp hDes l hl_ne hl
  rw [hT₀_eq, hfold] at hA_eq
  -- Simplify relComp (relComp R₂ R₁) (idRel (Prod.fst '' A)) = relComp R₂ R₁
  have hdom_R₂R₁ : Prod.fst '' relComp R₂ R₁ = Prod.fst '' A := by
    have hsub1 : Prod.fst '' A ⊆ Prod.fst '' relComp R₂ R₁ := by
      rw [hA_eq]; rintro x ⟨⟨x₀, z⟩, ⟨y, ⟨w, ⟨_, hwx⟩, hwy⟩, _⟩, rfl⟩
      dsimp only at hwx; subst hwx; exact ⟨(w, y), hwy, rfl⟩
    have hsub2 : Prod.fst '' relComp R₂ R₁ ⊆ Prod.fst '' R₁ := by
      rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
    have hA_eq_R₁ : Prod.fst '' A = Prod.fst '' R₁ :=
      isKRanked_two _ _ (isFlat_of_isLine hA.2.1) (isFlat_of_isLine hR₁.1.2.1)
        (hsub1.trans hsub2)
        (((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2.trans
          ((isLine_iff_isFlat_and_rank_eq_two _).mp hR₁.1.2.1).2.symm)
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2]; simp)
        (((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2.le)
    exact Set.Subset.antisymm (hA_eq_R₁ ▸ hsub2) hsub1
  have hA_eq' : A = relComp T (relComp R₂ R₁) := by
    rw [hA_eq, relComp_idRel_right hdom_R₂R₁.le]
  have hR₁R₂ := relComp_eq_dom_mid_rng (hR₁.1.isPartialInj hAffSp) hR₂.1.2.1 hR₁.1.2.1 hR₁.1.2.2
    (hdom_R₂R₁.symm ▸ hA.2.1)
  have hTR := relComp_eq_dom_mid_rng
    (isPartialInj_relComp (hR₂.1.isPartialInj hAffSp) (hR₁.1.isPartialInj hAffSp))
    hT.2.1 (hdom_R₂R₁.symm ▸ hA.2.1) (hR₁R₂.2.2.symm ▸ hR₂.1.2.2) (hA_eq' ▸ hA.2.1)
  have hne : Prod.fst '' R₁ ≠ Prod.snd '' R₂ := by
    intro heq
    have h1 : Prod.fst '' A = Prod.fst '' T := by
      rw [← hdom_R₂R₁, hR₁R₂.1, heq, ← hR₁R₂.2.2, hTR.2.1]
    apply hnpar
    rw [h1, hA_eq', hTR.2.2]
    exact hT.isParallel_dom_rng hAffSp
  have hR_sh : IsLineShear (relComp R₂ R₁) :=
    (isDesarguesian_iff_comp_lineShear hAffSp).mp hDes R₁ R₂ hR₁ hR₂ hR₁R₂.2.1 hne
      ⟨o, ⟨⟨(o, o), ho₁, rfl⟩, ⟨(o, o), ho₁, rfl⟩⟩, ⟨(o, o), ho₂, rfl⟩⟩
  exact ⟨T, relComp R₂ R₁, hT, hR_sh, ⟨o, ho₁, ho₂⟩, hdom_R₂R₁, hTR.2.1,
    hTR.2.2.symm.trans (congrArg (Prod.snd '' ·) hA_eq').symm, hA_eq'⟩

/-- **Lemma 15.4.2.** Let `L, Λ` be two non-parallel lines in a Desarguesian affine space `X`.
Two line affinities `F, G` with `dom[F] = L = dom[G]` and `rng[F] = Λ = rng[G]` are equal if and
only if there exist distinct points `x, y ∈ L` and points `x', y'` such that `(x, x'), (y, y') ∈ F`
and `(x, x'), (y, y') ∈ G`. -/
lemma lineAffinity_eq_of_not_isParallel_of_two_points
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {F G : Set (X × X)} (hF : IsLineAffinity F) (hG : IsLineAffinity G)
    (hdom : Prod.fst '' F = Prod.fst '' G) (hrng : Prod.snd '' F = Prod.snd '' G)
    (hnpar : ¬ IsParallel (Prod.fst '' F) (Prod.snd '' F)) :
    F = G ↔ ∃ x y x' y' : X, x ≠ y ∧ (x, x') ∈ F ∧ (y, y') ∈ F ∧ (x, x') ∈ G ∧ (y, y') ∈ G := by
  constructor
  · rintro rfl
    obtain ⟨x, hx, y, hy, hxy⟩ := hF.2.1.exists_two_ne
    obtain ⟨⟨x₀, x'⟩, hxx', rfl⟩ := hx
    obtain ⟨⟨y₀, y'⟩, hyy', rfl⟩ := hy
    exact ⟨x₀, y₀, x', y', hxy, hxx', hyy', hxx', hyy'⟩
  · rintro ⟨x, y, x', y', hxy, hxx'F, hyy'F, hxx'G, hyy'G⟩
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    have hxF : x ∈ Prod.fst '' F := ⟨(x, x'), hxx'F, rfl⟩
    have hxG : x ∈ Prod.fst '' G := hdom ▸ hxF
    obtain ⟨T, R, hT, hR, hxR, hR_dom, hRT_mid, hT_rng, hF_eq⟩ :=
      exists_lineTranslation_comp_lineShear_of_not_isParallel hAffSp hDes hF hnpar hxF
    obtain ⟨T', R', hT', hR', hxR', hR'_dom, hR'T'_mid, hT'_rng, hG_eq⟩ :=
      exists_lineTranslation_comp_lineShear_of_not_isParallel hAffSp hDes hG
        (hdom ▸ hrng ▸ hnpar) hxG
    -- Show (x, x') ∈ T and (x, x') ∈ T'
    have hxx'T : (x, x') ∈ T := by
      have h1 : (x, x') ∈ relComp T R := hF_eq ▸ hxx'F
      obtain ⟨w, hxw, hwx'⟩ := h1
      have : w = x := (hR.1.isPartialInj hAffSp).1 x w x hxw hxR
      exact this ▸ hwx'
    have hxx'T' : (x, x') ∈ T' := by
      have h1 : (x, x') ∈ relComp T' R' := hG_eq ▸ hxx'G
      obtain ⟨w, hxw, hwx'⟩ := h1
      have : w = x := (hR'.1.isPartialInj hAffSp).1 x w x hxw hxR'
      exact this ▸ hwx'
    -- Use uniqueness of line translations on relInv T and relInv T'
    have hTinv : IsLineTranslation (relInv T) :=
      ⟨⟨fun x y₁ y₂ h₁ h₂ => hT.1.2 y₁ y₂ x h₁ h₂,
        fun x₁ x₂ y h₁ h₂ => hT.1.1 y x₁ x₂ h₁ h₂⟩,
        relInv_fst_image T ▸ hT.2.2.1, relInv_snd_image T ▸ hT.2.1,
        hT.2.2.2.relInv hAffSp⟩
    have hT'inv : IsLineTranslation (relInv T') :=
      ⟨⟨fun x y₁ y₂ h₁ h₂ => hT'.1.2 y₁ y₂ x h₁ h₂,
        fun x₁ x₂ y h₁ h₂ => hT'.1.1 y x₁ x₂ h₁ h₂⟩,
        relInv_fst_image T' ▸ hT'.2.2.1, relInv_snd_image T' ▸ hT'.2.1,
        hT'.2.2.2.relInv hAffSp⟩
    have huniq_tra := (isThalesian_iff_existsUnique_lineTranslation hAffSp).mp hTh
      (Prod.snd '' F) hF.2.2.1 x' ⟨(x, x'), hxx'F, rfl⟩ x
    have hTinv_eq : relInv T = relInv T' :=
      huniq_tra.unique ⟨hTinv, (relInv_fst_image T).trans hT_rng, hxx'T⟩
        ⟨hT'inv, (relInv_fst_image T').trans (hT'_rng.trans hrng.symm), hxx'T'⟩
    have hT_eq : T = T' := by
      ext ⟨a, b⟩
      have := Set.ext_iff.mp hTinv_eq (b, a)
      exact this
    subst hT_eq
    -- Now dom[R] = dom[R'], rng[R] = rng[R'], and R, R' agree at x and y
    have hR_dom_eq : Prod.fst '' R = Prod.fst '' R' := hR_dom.trans (hdom.trans hR'_dom.symm)
    have hR_rng_eq : Prod.snd '' R = Prod.snd '' R' := hRT_mid.trans hR'T'_mid.symm
    obtain ⟨w, hywR, hwy'T⟩ := (hF_eq ▸ hyy'F : (y, y') ∈ relComp T R)
    obtain ⟨w', hyw'R', hw'y'T⟩ := (hG_eq ▸ hyy'G : (y, y') ∈ relComp T R')
    have hw_eq : w = w' := hT.1.2 w w' y' hwy'T hw'y'T
    subst hw_eq
    have hconcR : Concurrent (Prod.fst '' R) (Prod.snd '' R) := ⟨hR.1.2.1, hR.1.2.2, hR.2⟩
    have hx_inter : x ∈ Prod.fst '' R ∩ Prod.snd '' R := ⟨⟨(x, x), hxR, rfl⟩, ⟨(x, x), hxR, rfl⟩⟩
    have hy_not_rng : y ∉ Prod.snd '' R := fun h =>
      hxy.symm (hconcR.2.2.unique ⟨⟨(y, w), hywR, rfl⟩, h⟩ hx_inter)
    have hw_not_dom : w ∉ Prod.fst '' R := fun h => by
      have hwx : w = x := hconcR.2.2.unique ⟨h, ⟨(y, w), hywR, rfl⟩⟩ hx_inter
      exact hxy.symm ((hR.1.isPartialInj hAffSp).2 y x x (hwx ▸ hywR) hxR)
    have huniq_sh := existsUnique_lineShear_of_concurrent hAffSp hconcR hx_inter
      ⟨(y, w), hywR, rfl⟩ hy_not_rng ⟨(y, w), hywR, rfl⟩ hw_not_dom
    have hR_eq : R = R' :=
      huniq_sh.unique ⟨hR, rfl, rfl, hxR, hywR⟩
        ⟨hR', hR_dom_eq.symm, hR_rng_eq.symm, hxR', hyw'R'⟩
    rw [hF_eq, hG_eq, hR_eq]

/-- **Theorem 15.4.3.** Two line affinities `F, G` in a Desarguesian affine space `X` coincide
if and only if `dom[F] = dom[G]`, `rng[F] = rng[G]`, and there exist distinct points `x, y`
and points `x', y'` such that `(x, x'), (y, y') ∈ F` and `(x, x'), (y, y') ∈ G`. -/
theorem lineAffinity_eq_iff (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {F G : Set (X × X)} (hF : IsLineAffinity F) (hG : IsLineAffinity G) :
    F = G ↔ Prod.fst '' F = Prod.fst '' G ∧ Prod.snd '' F = Prod.snd '' G ∧
      ∃ x y x' y' : X, x ≠ y ∧ (x, x') ∈ F ∧ (y, y') ∈ F ∧ (x, x') ∈ G ∧ (y, y') ∈ G := by
  constructor
  · rintro rfl
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hF.2.1.exists_two_ne
    obtain ⟨⟨x₀, x'⟩, hxx', rfl⟩ := hx
    obtain ⟨⟨y₀, y'⟩, hyy', rfl⟩ := hy
    exact ⟨x₀, y₀, x', y', hxy, hxx', hyy', hxx', hyy'⟩
  · rintro ⟨hdom, hrng, x, y, x', y', hxy, hxx'F, hyy'F, hxx'G, hyy'G⟩
    by_cases hpar : IsParallel (Prod.fst '' F) (Prod.snd '' F)
    · obtain ⟨R, hR, hR_dom⟩ := exists_lineShear_dom_eq hAffSp hF.2.2.1
      have hRF_hdr := relComp_dom_rng_of_eq hR_dom.symm
      have hRG_hdr := relComp_dom_rng_of_eq (hrng.symm.trans hR_dom.symm)
      have hRF : IsLineAffinity (relComp R F) :=
        ⟨isPartialInj_relComp (hR.1.isPartialInj hAffSp) hF.1,
          hRF_hdr.1 ▸ hF.2.1, hRF_hdr.2 ▸ hR.1.2.2,
          InLineAffMonoid.comp (InLineAffMonoid.of_lineProj hR.1) hF.2.2.2⟩
      have hRG : IsLineAffinity (relComp R G) :=
        ⟨isPartialInj_relComp (hR.1.isPartialInj hAffSp) hG.1,
          hRG_hdr.1 ▸ hG.2.1, hRG_hdr.2 ▸ hR.1.2.2,
          InLineAffMonoid.comp (InLineAffMonoid.of_lineProj hR.1) hG.2.2.2⟩
      have hnpar : ¬ IsParallel (Prod.fst '' relComp R F) (Prod.snd '' relComp R F) := by
        rw [hRF_hdr.1, hRF_hdr.2]
        intro hpar'
        have hpar_R : IsParallel (Prod.fst '' R) (Prod.snd '' R) :=
          isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            (isFlat_of_isLine hR.1.2.1) (isFlat_of_isLine hF.2.1) (isFlat_of_isLine hR.1.2.2)
            (hR_dom.symm ▸ isParallel_symm hpar) hpar'
        obtain ⟨o, ho, ho_uniq⟩ := hR.2
        have heq_R : Prod.fst '' R = Prod.snd '' R :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hR.1.2.1)
            (isFlat_of_isLine hR.1.2.2) ⟨o, ho⟩).mp hpar_R
        obtain ⟨a, ha, hao⟩ := hR.1.2.1.exists_ne o
        exact hao (ho_uniq a ⟨ha, heq_R ▸ ha⟩)
      obtain ⟨⟨x'₀, x''⟩, hx'x'', hx'_eq⟩ := (hR_dom.symm ▸ ⟨(x, x'), hxx'F, rfl⟩ :
        x' ∈ Prod.fst '' R)
      dsimp only at hx'_eq; subst hx'_eq
      obtain ⟨⟨y'₀, y''⟩, hy'y'', hy'_eq⟩ := (hR_dom.symm ▸ ⟨(y, y'), hyy'F, rfl⟩ :
        y' ∈ Prod.fst '' R)
      dsimp only at hy'_eq; subst hy'_eq
      have hRF_eq_RG : relComp R F = relComp R G :=
        (lineAffinity_eq_of_not_isParallel_of_two_points hAffSp hDes hRF hRG
          (hRF_hdr.1.trans (hdom.trans hRG_hdr.1.symm))
          (hRF_hdr.2.trans hRG_hdr.2.symm) hnpar).mpr
          ⟨x, y, x'', y'', hxy, ⟨x'₀, hxx'F, hx'x''⟩, ⟨y'₀, hyy'F, hy'y''⟩,
            ⟨x'₀, hxx'G, hx'x''⟩, ⟨y'₀, hyy'G, hy'y''⟩⟩
      have hinv := congrArg (relComp (relInv R)) hRF_eq_RG
      rw [← relComp_assoc, ← relComp_assoc,
        relComp_relInv_self (hR.1.isPartialInj hAffSp), hR_dom,
        relComp_idRel_left Set.Subset.rfl, relComp_idRel_left hrng.symm.le] at hinv
      exact hinv
    · exact (lineAffinity_eq_of_not_isParallel_of_two_points hAffSp hDes hF hG
        hdom hrng hpar).mpr ⟨x, y, x', y', hxy, hxx'F, hyy'F, hxx'G, hyy'G⟩

/-- **Corollary 15.4.4.** An affine space `X` is Desarguesian if and only if for any points
`x, x', y, y' ∈ X` with `x ≠ y` and `x' ≠ y'` there exists a unique line affinity
`A : line x y → line x' y'` such that `(x, x') ∈ A` and `(y, y') ∈ A`. -/
theorem isDesarguesian_iff_existsUnique_lineAffinity (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔
      ∀ x y x' y' : X, x ≠ y → x' ≠ y' →
        ∃! A : Set (X × X), IsLineAffinity A ∧
          Prod.fst '' A = line x y ∧ Prod.snd '' A = line x' y' ∧
          (x, x') ∈ A ∧ (y, y') ∈ A := by
  constructor
  · intro hDes x y x' y' hxy hx'y'
    obtain ⟨P₁, P₂, _, hAff, hdom, hrng, hx, hy⟩ :=
      exists_lineAffinity_two_points hAffSp hxy hx'y'
    refine ⟨relComp P₂ P₁, ⟨hAff, hdom, hrng, hx, hy⟩, ?_⟩
    rintro B ⟨hB, hB_dom, hB_rng, hBx, hBy⟩
    exact (lineAffinity_eq_iff hAffSp hDes hB hAff).mpr
      ⟨hB_dom.trans hdom.symm, hB_rng.trans hrng.symm, x, y, x', y', hxy, hBx, hBy, hx, hy⟩
  · intro huniq
    rw [isDesarguesian_iff_comp_lineShear hAffSp]
    intro P R hP hR hmid hne ⟨o, ⟨ho₁, ho₂⟩, ho₃⟩
    have hL₁L₃ : Concurrent (Prod.fst '' P) (Prod.snd '' R) :=
      Concurrent.of_inter_nonempty_ne hP.1.2.1 hR.1.2.2 hne ⟨o, ho₁, ho₃⟩
    have hoP : (o, o) ∈ P := hP.1.1.choose_spec.self_mem_of_mem_inter ho₁ ho₂
    have hoR : (o, o) ∈ R := hR.1.1.choose_spec.self_mem_of_mem_inter (hmid ▸ ho₂) ho₃
    obtain ⟨a₁, ha₁, ha₁o⟩ := hP.1.2.1.exists_ne o
    obtain ⟨⟨a₁', a₂⟩, ha₁₂, rfl⟩ := ha₁
    have ha₂ : a₂ ∈ Prod.snd '' P := ⟨(a₁', a₂), ha₁₂, rfl⟩
    have ha₂o : a₂ ≠ o := fun h => ha₁o ((hP.1.isPartialInj hAffSp).2 a₁' o o (h ▸ ha₁₂) hoP)
    obtain ⟨⟨a₂', a₃⟩, ha₂₃, ha₂_eq⟩ := (hmid ▸ ha₂ : a₂ ∈ Prod.fst '' R)
    dsimp only at ha₂_eq; subst ha₂_eq
    have ha₃ : a₃ ∈ Prod.snd '' R := ⟨(a₂', a₃), ha₂₃, rfl⟩
    have ha₃o : a₃ ≠ o := fun h => ha₂o ((hR.1.isPartialInj hAffSp).2 a₂' o o (h ▸ ha₂₃) hoR)
    have ha₁_not : a₁' ∉ Prod.snd '' R := fun h =>
      ha₁o (hL₁L₃.2.2.unique ⟨⟨(a₁', a₂'), ha₁₂, rfl⟩, h⟩ ⟨ho₁, ho₃⟩)
    have ha₃_not : a₃ ∉ Prod.fst '' P := fun h =>
      ha₃o (hL₁L₃.2.2.unique ⟨h, ha₃⟩ ⟨ho₁, ho₃⟩)
    obtain ⟨T, ⟨hT, hT_dom, hT_rng, hoT, haT⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hL₁L₃ ⟨ho₁, ho₃⟩
        ⟨(a₁', a₂'), ha₁₂, rfl⟩ ha₁_not ha₃ ha₃_not
    have hhdr := relComp_dom_rng_of_eq hmid
    have hRP_aff : IsLineAffinity (relComp R P) :=
      ⟨isPartialInj_relComp (hR.1.isPartialInj hAffSp) (hP.1.isPartialInj hAffSp),
        hhdr.1 ▸ hP.1.2.1, hhdr.2 ▸ hR.1.2.2,
        InLineAffMonoid.comp (InLineAffMonoid.of_lineProj hR.1)
          (InLineAffMonoid.of_lineProj hP.1)⟩
    have hT_aff : IsLineAffinity T :=
      ⟨hT.1.isPartialInj hAffSp, hT.1.2.1, hT.1.2.2, InLineAffMonoid.of_lineProj hT.1⟩
    have hL₁_eq : Prod.fst '' P = line o a₁' :=
      (hP.1.2.1.line_eq ho₁ ⟨(a₁', a₂'), ha₁₂, rfl⟩ ha₁o.symm).symm
    have hL₃_eq : Prod.snd '' R = line o a₃ :=
      (hR.1.2.2.line_eq ho₃ ha₃ ha₃o.symm).symm
    have hEq : relComp R P = T :=
      (huniq o a₁' o a₃ ha₁o.symm ha₃o.symm).unique
        ⟨hRP_aff, hhdr.1.trans hL₁_eq, hhdr.2.trans hL₃_eq, ⟨o, hoP, hoR⟩, ⟨a₂', ha₁₂, ha₂₃⟩⟩
        ⟨hT_aff, hT_dom.trans hL₁_eq, hT_rng.trans hL₃_eq, hoT, haT⟩
    rw [hEq]; exact hT

/-- **Corollary 15.4.5.** Every line affinity `A` in a Desarguesian affine space `X` is the
composition of two line shears or two line shifts. -/
theorem IsLineAffinity.eq_comp_two_shears_or_shifts
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {A : Set (X × X)} (hA : IsLineAffinity A) :
    ∃ P₁ P₂ : Set (X × X),
      ((IsLineShear P₁ ∧ IsLineShear P₂) ∨ (IsLineShift P₁ ∧ IsLineShift P₂)) ∧
      A = relComp P₂ P₁ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hA.2.1.exists_two_ne
  obtain ⟨⟨x₀, x'⟩, hxx', rfl⟩ := hx
  obtain ⟨⟨y₀, y'⟩, hyy', rfl⟩ := hy
  have hx'y' : x' ≠ y' := fun h => hxy (hA.1.2 x₀ y₀ y' (h ▸ hxx') hyy')
  obtain ⟨P₁, P₂, hP, hAff, hdom, hrng, hPx, hPy⟩ :=
    exists_lineAffinity_two_points hAffSp hxy hx'y'
  have hL₁ : Prod.fst '' A = line x₀ y₀ :=
    (hA.2.1.line_eq ⟨(x₀, x'), hxx', rfl⟩ ⟨(y₀, y'), hyy', rfl⟩ hxy).symm
  have hL₂ : Prod.snd '' A = line x' y' :=
    (hA.2.2.1.line_eq ⟨(x₀, x'), hxx', rfl⟩ ⟨(y₀, y'), hyy', rfl⟩ hx'y').symm
  have hEq : A = relComp P₂ P₁ :=
    (lineAffinity_eq_iff hAffSp hDes hA hAff).mpr
      ⟨hL₁.trans hdom.symm, hL₂.trans hrng.symm, x₀, y₀, x', y', hxy, hxx', hyy', hPx, hPy⟩
  exact ⟨P₁, P₂, hP, hEq⟩

/-- **Proposition 15.4.6.** Every line affinity `A` in a Desarguesian affine space `X` is the
composition of three line shears. -/
theorem IsLineAffinity.eq_comp_three_shears
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {A : Set (X × X)} (hA : IsLineAffinity A) :
    ∃ R₁ R₂ R₃ : Set (X × X),
      IsLineShear R₁ ∧ IsLineShear R₂ ∧ IsLineShear R₃ ∧
      A = relComp R₃ (relComp R₂ R₁) := by
  rcases hA.eq_comp_two_shears_or_shifts hAffSp hDes with ⟨P₁, P₂, ⟨hP₁, hP₂⟩ | ⟨hP₁, hP₂⟩, hEq⟩
  · obtain ⟨o, ho, _⟩ := hP₁.2
    have ho₁ : (o, o) ∈ P₁ := hP₁.1.1.choose_spec.self_mem_of_mem_inter ho.1 ho.2
    obtain ⟨Q₁, Q₂, hQ₁, hQ₂, _, _, hP₁_eq⟩ :=
      isLineShear_eq_comp_two_shears hAffSp hDes hP₁ ho₁
    exact ⟨Q₁, Q₂, P₂, hQ₁, hQ₂, hP₂, by rw [hEq, hP₁_eq]⟩
  · -- A is a composition of two line shifts, so dom[A] ∥ rng[A]
    have hpar_A : IsParallel (Prod.fst '' A) (Prod.snd '' A) := by
      have hTra : IsLineTranslation A :=
        ⟨hA.1, hA.2.1, hA.2.2.1, hEq ▸ InLineTraMonoid.comp
          (InLineTraMonoid.of_lineShift hP₂) (InLineTraMonoid.of_lineShift hP₁)⟩
      exact hTra.isParallel_dom_rng hAffSp
    -- Pick a line shear R₃ with rng[R₃] = rng[A] (by taking relInv of a shear from rng[A])
    obtain ⟨R₃', hR₃', hR₃'_dom⟩ := exists_lineShear_dom_eq hAffSp hA.2.2.1
    set R₃ := relInv R₃'
    have hR₃ : IsLineShear R₃ := hR₃'.relInv hAffSp
    have hR₃_rng : Prod.snd '' R₃ = Prod.snd '' A := (relInv_snd_image R₃').trans hR₃'_dom
    have hhdr := relComp_dom_rng_of_eq hR₃'_dom.symm
    have hB_aff : IsLineAffinity (relComp R₃' A) :=
      ⟨isPartialInj_relComp (hR₃'.1.isPartialInj hAffSp) hA.1,
        hhdr.1 ▸ hA.2.1, hhdr.2 ▸ hR₃'.1.2.2,
        InLineAffMonoid.comp (InLineAffMonoid.of_lineProj hR₃'.1) hA.2.2.2⟩
    rcases hB_aff.eq_comp_two_shears_or_shifts hAffSp hDes with
      ⟨R₁, R₂, ⟨hR₁, hR₂⟩ | ⟨hS₁, hS₂⟩, hB_eq⟩
    · refine ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, ?_⟩
      have h1 : relComp R₃ (relComp R₃' A) = A := by
        rw [← relComp_assoc, relComp_relInv_self (hR₃'.1.isPartialInj hAffSp), hR₃'_dom,
          relComp_idRel_left Set.Subset.rfl]
      rw [← h1, hB_eq]
    · -- Impossible: dom[R₃' ∘ A] = dom[A] ∥ rng[A] = dom[R₃'] ∦ rng[R₃'] = rng[R₃' ∘ A]
      exfalso
      have hTra : IsLineTranslation (relComp R₃' A) :=
        ⟨hB_aff.1, hB_aff.2.1, hB_aff.2.2.1, hB_eq ▸ InLineTraMonoid.comp
          (InLineTraMonoid.of_lineShift hS₂) (InLineTraMonoid.of_lineShift hS₁)⟩
      have hpar_B : IsParallel (Prod.fst '' A) (Prod.snd '' R₃') :=
        hhdr.1 ▸ hhdr.2 ▸ hTra.isParallel_dom_rng hAffSp
      have hpar_R₃' : IsParallel (Prod.fst '' R₃') (Prod.snd '' R₃') :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_of_isLine hR₃'.1.2.1) (isFlat_of_isLine hA.2.1) (isFlat_of_isLine hR₃'.1.2.2)
          (hR₃'_dom.symm ▸ isParallel_symm hpar_A) hpar_B
      obtain ⟨o, ho, ho_uniq⟩ := hR₃'.2
      have heq_R : Prod.fst '' R₃' = Prod.snd '' R₃' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hR₃'.1.2.1)
          (isFlat_of_isLine hR₃'.1.2.2) ⟨o, ho⟩).mp hpar_R₃'
      obtain ⟨a, ha, hao⟩ := hR₃'.1.2.1.exists_ne o
      exact hao (ho_uniq a ⟨ha, heq_R ▸ ha⟩)

end Liner
