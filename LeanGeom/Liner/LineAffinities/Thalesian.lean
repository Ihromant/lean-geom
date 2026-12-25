import LeanGeom.Liner.LineAffinities.Affine
import LeanGeom.Liner.Vectors.ThalesianPairs

/-!
# Line Affinities in Thalesian Affine Spaces (§15.2)

This file formalizes §15.2 of *Liner Geometry*:
- `IsLineShear.conj_lineTranslation` (Proposition 15.2.1): if `R` is a line shear in a Thalesian
  affine space `X` and `T : dom[R] → dom[R]` is a line translation, then `R ∘ T ∘ R⁻¹` is a line
  translation `rng[R] → rng[R]`.
- `exists_lineAffinity_thalesian_decomp` (Theorem 15.2.2): every line affinity `A` in a Thalesian
  affine space `X` can be written as `T' ∘ R_n ∘ ⋯ ∘ R_1 ∘ T` where `T, T'` are line translations
  and `R_1, ..., R_n` are line shears centered at any prescribed point `o`; moreover, if
  `o ∈ dom[A]`, then `T = idRel (dom[A])`.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- **Proposition 15.2.1.** Let `R` be a line shear in a Thalesian affine space `X`. For every
line translation `T` with `dom[T] = rng[T] = dom[R]`, the conjugate `R ∘ T ∘ R⁻¹` is a line
translation with `dom = rng = rng[R]`. -/
theorem IsLineShear.conj_lineTranslation (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {R T : Set (X × X)} (hR : IsLineShear R) (hT : IsLineTranslation T)
    (hT_dom : Prod.fst '' T = Prod.fst '' R) (hT_rng : Prod.snd '' T = Prod.fst '' R) :
    IsLineTranslation (relComp R (relComp T (Liner.relInv R))) ∧
    Prod.fst '' relComp R (relComp T (Liner.relInv R)) = Prod.snd '' R ∧
    Prod.snd '' relComp R (relComp T (Liner.relInv R)) = Prod.snd '' R := by
  obtain ⟨⟨⟨d, hRd⟩, hdom, hrng⟩, ⟨o, ho, ho_uniq⟩⟩ := hR
  set A := Prod.fst '' R
  set B := Prod.snd '' R
  have hR_eq : R = dirProjRel A B d := hRd.2
  have hTr : IsTranslationLiner X := translationSpace_of_isThalesian hAffSp hTh
  -- Global translation T' extending T on A
  have hTr4 := ((translation_space_tfae hAffSp).out 1 4).mp hTr
  obtain ⟨T', hT', hT'_eq⟩ := hTr4 A hdom T hT hT_dom hT_rng
  have hT'A : T' '' A = A := by
    rw [← equivRestrict_snd_image T' A, hT'_eq, hT_rng]
  set o' := T' o
  have ho'A : o' ∈ A := hT'A ▸ ⟨o, ho.1, rfl⟩
  -- Pick b₀ ∈ B with (o', b₀) ∈ R
  obtain ⟨⟨o'₀, b₀⟩, ho'b₀, rfl⟩ := ho'A
  have hb₀B : b₀ ∈ B := ⟨(o', b₀), ho'b₀, rfl⟩
  have hdir_o'b₀ : dirLine o' d = dirLine b₀ d := (hR_eq ▸ ho'b₀).2.2
  -- Global translation U with U o = b₀
  obtain ⟨U, hU, hUo⟩ := hTr o b₀
  have hUB : U '' B = B := by
    have hpar := hU.isDilation B hrng
    exact (isParallel_iff_eq_of_inter_nonempty
      (U.isFlatFun.1 B (isFlat_of_isLine hrng)) (isFlat_of_isLine hrng)
      ⟨b₀, ⟨o, ho.2, hUo⟩, hb₀B⟩).mp hpar
  -- W = U * T'⁻¹ is a translation preserving every d-line
  have hW_mem : U * T'⁻¹ ∈ traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank :=
    Subgroup.mul_mem _ hU (Subgroup.inv_mem _ hT')
  have hW : IsTranslation (U * T'⁻¹) := hW_mem
  have hWo' : (U * T'⁻¹) o' = b₀ := by
    rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
    have h1 : T'.symm (T' o) = o := T'.toEquiv.symm_apply_apply o
    change U (T'.symm (T' o)) = b₀
    rw [h1, hUo]
  have hW_dir : ∀ p : X, dirLine ((U * T'⁻¹) p) d = dirLine p d := by
    intro p
    by_cases hW1 : U * T'⁻¹ = 1
    · rw [hW1, LinerEquiv.one_apply]
    · have ho'_ne : (U * T'⁻¹) o' ≠ o' := hW.apply_ne_self hW1 o'
      have hline_o' : line o' ((U * T'⁻¹) o') = dirLine o' d := by
        rw [hWo']
        exact (dirLine_isLine o' d).line_eq (mem_dirLine o' d)
          (dirLine_eq_iff.mp hdir_o'b₀) (Ne.symm (hWo' ▸ ho'_ne))
      have hpar_p : IsParallel (line p ((U * T'⁻¹) p)) (dirLine o' d) := by
        rw [← hline_o']
        exact hW.orbitLines_isParallel hAffSp.isKRanked_three hW1
          (line_mem_orbitLines _ p) (line_mem_orbitLines _ o')
      have hpar_pd : IsParallel (line p ((U * T'⁻¹) p)) (dirLine p d) :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line p _) (isFlat_of_isLine (dirLine_isLine o' d))
          (isFlat_of_isLine (dirLine_isLine p d)) hpar_p (dirLine_isParallel o' p d)
      have heq_p : line p ((U * T'⁻¹) p) = dirLine p d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line p _)
          (isFlat_of_isLine (dirLine_isLine p d))
          ⟨p, refl_left p _, mem_dirLine p d⟩).mp hpar_pd
      exact (dirLine_eq_iff.mpr (heq_p ▸ refl_right p _)).symm
  -- T' maps d-lines to d-lines
  have hT'_dir : ∀ x y : X, dirLine x d = dirLine y d → dirLine (T' x) d = dirLine (T' y) d := by
    intro x y hxy
    have hpar_T' : IsParallel (T' '' dirLine x d) (dirLine x d) :=
      hT'.isDilation (dirLine x d) (dirLine_isLine x d)
    have hpar_Tx : IsParallel (T' '' dirLine x d) (dirLine (T' x) d) :=
      isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (T'.isFlatFun.1 _ (isFlat_of_isLine (dirLine_isLine x d)))
        (isFlat_of_isLine (dirLine_isLine x d)) (isFlat_of_isLine (dirLine_isLine (T' x) d))
        hpar_T' (dirLine_isParallel x (T' x) d)
    have heq : T' '' dirLine x d = dirLine (T' x) d :=
      (isParallel_iff_eq_of_inter_nonempty
        (T'.isFlatFun.1 _ (isFlat_of_isLine (dirLine_isLine x d)))
        (isFlat_of_isLine (dirLine_isLine (T' x) d))
        ⟨T' x, ⟨x, mem_dirLine x d, rfl⟩, mem_dirLine (T' x) d⟩).mp hpar_Tx
    exact dirLine_eq_iff.mpr (heq ▸ ⟨y, dirLine_eq_iff.mp hxy, rfl⟩)
  -- Show relComp R (relComp T (relInv R)) = equivRestrict U B
  have hconj_eq : relComp R (relComp T (Liner.relInv R)) = equivRestrict U B := by
    ext ⟨x, w⟩
    constructor
    · rintro ⟨z, ⟨y, hyx, hyz⟩, hzw⟩
      have hxB : x ∈ B := (hR_eq ▸ hyx).2.1
      have hdir_yx : dirLine y d = dirLine x d := (hR_eq ▸ hyx).2.2
      have hz_eq : z = T' y := (hT'_eq ▸ hyz).2
      have hUxB : U x ∈ B := hUB ▸ ⟨x, hxB, rfl⟩
      have hdir_zUx : dirLine z d = dirLine (U x) d := by
        rw [hz_eq, hT'_dir y x hdir_yx]
        have h1 : U x = (U * T'⁻¹) (T' x) := by
          rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
          exact congrArg U (T'.toEquiv.symm_apply_apply x).symm
        rw [h1, hW_dir (T' x)]
      have hzUx : (z, U x) ∈ R := hR_eq.symm ▸ ⟨(hR_eq ▸ hzw).1, hUxB, hdir_zUx⟩
      exact ⟨hxB, hRd.1 z w (U x) hzw hzUx⟩
    · rintro ⟨hxB, hw_eq⟩
      dsimp only at hxB hw_eq
      subst hw_eq
      obtain ⟨⟨y, x₀⟩, hyx, hxeq⟩ := hxB
      dsimp only at hxeq; subst hxeq
      have hyA : y ∈ A := (hR_eq ▸ hyx).1
      have hdir_yx : dirLine y d = dirLine x₀ d := (hR_eq ▸ hyx).2.2
      have hTyA : T' y ∈ A := hT'A ▸ ⟨y, hyA, rfl⟩
      have hUxB : U x₀ ∈ B := hUB ▸ ⟨x₀, ⟨(y, x₀), hyx, rfl⟩, rfl⟩
      have hdir_TyUx : dirLine (T' y) d = dirLine (U x₀) d := by
        rw [hT'_dir y x₀ hdir_yx]
        have h1 : U x₀ = (U * T'⁻¹) (T' x₀) := by
          rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
          exact congrArg U (T'.toEquiv.symm_apply_apply x₀).symm
        rw [h1, hW_dir (T' x₀)]
      refine ⟨T' y, ⟨y, hyx, hT'_eq.symm ▸ ⟨hyA, rfl⟩⟩, hR_eq.symm ▸ ⟨hTyA, hUxB, hdir_TyUx⟩⟩
  rw [hconj_eq]
  have hrk_orb : rank {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x} ≠ 2 := by
    have huniv : {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x} = Set.univ :=
      Set.eq_univ_of_forall fun x => hTr o x
    rw [huniv]
    intro h2
    have h3 := hAffSp.three_le_rank
    rw [h2] at h3; norm_num at h3
  exact ⟨hU.equivRestrict_isLineTranslation hAffSp hrk_orb hrng,
    equivRestrict_fst_image U B, (equivRestrict_snd_image U B).trans hUB⟩

/-- Helper: if `F` and `G` are partial injections with line domains and ranges, and
`dom[F ∘ G]` is a line, then `dom[F ∘ G] = dom[G]`, `rng[F ∘ G] = rng[F]`, and
`rng[G] = dom[F]`. -/
private lemma relComp_dom_rng_of_isLine {F G : Set (X × X)}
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

private lemma foldr_shears_isPartialInj (hAffSp : IsAffineSpace X)
    {l : List (Set (X × X))} (hl : ∀ R ∈ l, IsLineShear R) :
    IsPartialInj (l.foldr relComp (idRel Set.univ)) := by
  induction l with
  | nil =>
    exact ⟨fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm,
      fun _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2⟩
  | cons Q l' ih =>
    exact isPartialInj_relComp ((hl Q List.mem_cons_self).1.isPartialInj hAffSp)
      (ih fun Q' hQ' => hl Q' (List.mem_cons_of_mem Q hQ'))

private lemma foldr_shears_isFlatRel (hAffSp : IsAffineSpace X)
    {l : List (Set (X × X))} (hl : ∀ R ∈ l, IsLineShear R) :
    IsFlatRel (l.foldr relComp (idRel Set.univ)) := by
  induction l with
  | nil =>
    exact ⟨fun A hA => by convert hA using 1; ext y; simp [idRel],
      fun B hB => by convert hB using 1; ext x; simp [idRel]⟩
  | cons Q l' ih =>
    obtain ⟨⟨_, hQd⟩, hQd1, hQd2⟩ := (hl Q List.mem_cons_self).1
    exact isFlatRel_relComp
      ((hQd.isFlatRel_iff hAffSp).mpr ⟨isFlat_of_isLine hQd1, isFlat_of_isLine hQd2⟩)
      (ih fun Q' hQ' => hl Q' (List.mem_cons_of_mem Q hQ'))

/-- Helper: push a line translation `T` through a list of line shears centered at `o`, given
that `T` fixes the line `dom[R_1]` setwise (i.e. `dom[T] = rng[T] = dom[R_1]`). -/
private lemma push_lineTranslation_past_shears (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {o : X} (l : List (Set (X × X))) (hl : ∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R)
    {T : Set (X × X)} (hT : IsLineTranslation T)
    (hdom : IsLine (Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T))
    (hT_self : Prod.fst '' T = Prod.snd '' T) :
    ∃ T' : Set (X × X), IsLineTranslation T' ∧
      Prod.fst '' T' = Prod.snd '' relComp (l.foldr relComp (idRel Set.univ)) T ∧
      Prod.snd '' T' = Prod.snd '' relComp (l.foldr relComp (idRel Set.univ)) T ∧
      relComp (l.foldr relComp (idRel Set.univ)) T =
        relComp T' (l.foldr relComp (idRel Set.univ)) := by
  induction l generalizing T with
  | nil =>
    rw [List.foldr_nil, relComp_idRel_univ_left] at hdom ⊢
    exact ⟨T, hT, hT_self, rfl, (relComp_idRel_univ_right T).symm⟩
  | cons R l' ih =>
    have hR : IsLineShear R := (hl R List.mem_cons_self).1
    have hl' : ∀ Q ∈ l', IsLineShear Q ∧ (o, o) ∈ Q := fun Q hQ => hl Q (List.mem_cons_of_mem R hQ)
    simp only [List.foldr_cons] at hdom ⊢
    rw [relComp_assoc] at hdom ⊢
    have hsub : Prod.fst '' relComp R (relComp (l'.foldr relComp (idRel Set.univ)) T) ⊆
        Prod.fst '' relComp (l'.foldr relComp (idRel Set.univ)) T := by
      rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
    have hsubT : Prod.fst '' relComp (l'.foldr relComp (idRel Set.univ)) T ⊆ Prod.fst '' T := by
      rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
    have hdom_inner : IsLine (Prod.fst '' relComp (l'.foldr relComp (idRel Set.univ)) T) := by
      have h1 : Prod.fst '' relComp R (relComp (l'.foldr relComp (idRel Set.univ)) T) =
          Prod.fst '' T :=
        isKRanked_two _ _ (isFlat_of_isLine hdom) (isFlat_of_isLine hT.2.1)
          (hsub.trans hsubT)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hT.2.1).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]; simp)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
      have h2 : Prod.fst '' relComp (l'.foldr relComp (idRel Set.univ)) T = Prod.fst '' T :=
        Set.Subset.antisymm hsubT (h1 ▸ hsub)
      exact h2.symm ▸ hT.2.1
    obtain ⟨T₁, hT₁, hT₁_dom, hT₁_rng, heq₁⟩ := ih hl' hT hdom_inner hT_self
    have hT₁_self : Prod.fst '' T₁ = Prod.snd '' T₁ := hT₁_dom.trans hT₁_rng.symm
    -- Now relComp R (relComp T₁ (l'.foldr ...)) = relComp (relComp R T₁) (l'.foldr ...)
    have hdom_RT₁ : Prod.snd '' T₁ = Prod.fst '' R := by
      have hsub_R : Prod.snd '' relComp (l'.foldr relComp (idRel Set.univ)) T ⊆ Prod.fst '' R := by
        rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
        have hx : x ∈ Prod.fst '' relComp R (relComp (l'.foldr relComp (idRel Set.univ)) T) := by
          have h1 : Prod.fst '' relComp R (relComp (l'.foldr relComp (idRel Set.univ)) T) =
              Prod.fst '' relComp (l'.foldr relComp (idRel Set.univ)) T :=
            isKRanked_two _ _ (isFlat_of_isLine hdom) (isFlat_of_isLine hdom_inner) hsub
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom_inner).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
          exact h1.symm ▸ ⟨(x, y₀), hxy, rfl⟩
        obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
        have hInj_inner : IsPartialInj (relComp (l'.foldr relComp (idRel Set.univ)) T) := by
          rw [heq₁]
          refine isPartialInj_relComp hT₁.1 ?_
          clear hdom hsub hsubT hdom_inner heq₁ hT₁ hT₁_dom hT₁_rng hT₁_self
          exact foldr_shears_isPartialInj hAffSp (fun Q hQ => (hl' Q hQ).1)
        have : y₁ = y₀ := hInj_inner.1 x₀ y₁ y₀ hxy₁ hxy
        exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
      rw [hT₁_rng]
      exact isKRanked_two _ _ (isFlat_of_isLine (hT₁_rng ▸ hT₁.2.2.1)) (isFlat_of_isLine hR.1.2.1)
        hsub_R
        (((isLine_iff_isFlat_and_rank_eq_two _).mp (hT₁_rng ▸ hT₁.2.2.1)).2.trans
          ((isLine_iff_isFlat_and_rank_eq_two _).mp hR.1.2.1).2.symm)
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (hT₁_rng ▸ hT₁.2.2.1)).2]; simp)
        (((isLine_iff_isFlat_and_rank_eq_two _).mp (hT₁_rng ▸ hT₁.2.2.1)).2.le)
    obtain ⟨hT₂, hT₂_dom, hT₂_rng⟩ :=
      hR.conj_lineTranslation hAffSp hTh hT₁ (hT₁_self.trans hdom_RT₁) hdom_RT₁
    have hRT₁_eq : relComp R T₁ = relComp (relComp R (relComp T₁ (relInv R))) R := by
      rw [relComp_assoc, relComp_assoc, relComp_relInv_self (hR.1.isPartialInj hAffSp),
        relComp_idRel_right (hT₁_self.trans hdom_RT₁).le]
    have hrng_eq : Prod.snd '' relComp R (relComp (l'.foldr relComp (idRel Set.univ)) T) =
        Prod.snd '' R :=
      (relComp_dom_rng_of_eq (hT₁_rng.symm.trans hdom_RT₁)).2
    refine ⟨relComp R (relComp T₁ (relInv R)), hT₂, hT₂_dom.trans hrng_eq.symm,
      hT₂_rng.trans hrng_eq.symm, ?_⟩
    rw [heq₁, ← relComp_assoc, hRT₁_eq, relComp_assoc]

omit [Liner X] in
private lemma fst_mem_getLast_of_mem_foldr {l : List (Set (X × X))} (hl : l ≠ [])
    {x z : X} (h : (x, z) ∈ l.foldr relComp (idRel Set.univ)) :
    x ∈ Prod.fst '' (l.getLast hl) := by
  induction l generalizing x z with
  | nil => exact absurd rfl hl
  | cons R l' ih =>
    cases l' with
    | nil =>
      simp only [List.foldr_cons, List.foldr_nil, relComp_idRel_univ_right] at h
      simp only [List.getLast_singleton]
      exact ⟨(x, z), h, rfl⟩
    | cons R' l'' =>
      simp only [List.foldr_cons] at h
      obtain ⟨w, hxw, _⟩ := h
      simpa [List.getLast_cons (List.cons_ne_nil R' l'')] using
        ih (List.cons_ne_nil R' l'') hxw

omit [Liner X] in
private lemma fst_relCompAlt_subset (T₀ : Set (X × X))
    (ps : List (Set (X × X) × Set (X × X))) :
    Prod.fst '' relCompAlt T₀ ps ⊆ Prod.fst '' T₀ := by
  induction ps with
  | nil => exact Set.Subset.rfl
  | cons q rest ih =>
    simp only [relCompAlt]
    rintro x ⟨⟨x₀, z⟩, ⟨y, ⟨w, hxw, _⟩, _⟩, rfl⟩
    exact ih ⟨(x₀, w), hxw, rfl⟩

/-- **Theorem 15.2.2.** Let `A` be a line affinity in a Thalesian affine space `X`. For every
point `o ∈ X`, there exist line translations `T, T'` and a nonempty list `l` of line shears
centered at `o` such that `A = T' ∘ (l.foldr relComp (idRel Set.univ)) ∘ T`. Moreover, if
`o ∈ dom[A]`, then `T = idRel (dom[A])`. -/
theorem exists_lineAffinity_thalesian_decomp (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {A : Set (X × X)} (hA : IsLineAffinity A) (o : X) :
    ∃ (T T' : Set (X × X)) (l : List (Set (X × X))),
      l ≠ [] ∧ IsLineTranslation T ∧ IsLineTranslation T' ∧
      (∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R) ∧
      A = relComp T' (relComp (l.foldr relComp (idRel Set.univ)) T) ∧
      (o ∈ Prod.fst '' A → T = idRel (Prod.fst '' A)) := by
  obtain ⟨T₀, pairs, hpne, hT₀, hpairs, hA_eq⟩ :=
    exists_lineAffinity_alt_decomp hAffSp hA o
  -- First, push all intermediate T_i to the left by induction on `pairs`
  suffices h : ∀ (ps : List (Set (X × X) × Set (X × X))), ps ≠ [] →
      (∀ p ∈ ps, IsLineTranslation p.1 ∧ IsLineShear p.2 ∧ (o, o) ∈ p.2) →
      IsLine (Prod.fst '' relCompAlt T₀ ps) →
      ∃ (T' : Set (X × X)) (l : List (Set (X × X))),
        l ≠ [] ∧ IsLineTranslation T' ∧
        (∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R) ∧
        relCompAlt T₀ ps = relComp T' (relComp (l.foldr relComp (idRel Set.univ)) T₀) by
    obtain ⟨T', l, hl_ne, hT', hl, heq⟩ := h pairs hpne hpairs (hA_eq ▸ hA.2.1)
    have hA_decomp : A = relComp T' (relComp (l.foldr relComp (idRel Set.univ)) T₀) :=
      hA_eq.trans heq
    by_cases hoA : o ∈ Prod.fst '' A
    · -- If o ∈ dom[A], then dom[T₀] = rng[T₀] (both contain o and are parallel), so push T₀ left
      have hdom_eq : Prod.fst '' A = Prod.fst '' T₀ := by
        have hsub : Prod.fst '' A ⊆ Prod.fst '' T₀ := by
          rw [hA_decomp]
          rintro x ⟨⟨x₀, z⟩, ⟨y, ⟨w, hxw, _⟩, _⟩, rfl⟩; exact ⟨(x₀, w), hxw, rfl⟩
        exact isKRanked_two _ _ (isFlat_of_isLine hA.2.1) (isFlat_of_isLine hT₀.2.1) hsub
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2]; simp)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2.le)
      have ho_T₀_dom : o ∈ Prod.fst '' T₀ := hdom_eq ▸ hoA
      have ho_T₀_rng : o ∈ Prod.snd '' T₀ := by
        -- o ∈ dom[l.getLast], and rng[T₀] = dom[l.getLast]
        have hdom_inner : IsLine (Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀) := by
          have hsub1 : Prod.fst '' A ⊆ Prod.fst '' relComp
            (l.foldr relComp (idRel Set.univ)) T₀ := by
            rw [hA_decomp]
            rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
          have hsub2 : Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ ⊆
              Prod.fst '' T₀ := by
            rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
          have heq_inner : Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ =
              Prod.fst '' T₀ := Set.Subset.antisymm hsub2 (hdom_eq ▸ hsub1)
          exact heq_inner.symm ▸ hT₀.2.1
        have hsub_last : Prod.snd '' T₀ ⊆ Prod.fst '' (l.getLast hl_ne) := by
          rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
          have hx : x ∈ Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ := by
            have hsub1 : Prod.fst '' A ⊆
                Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ := by
              rw [hA_decomp]
              rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
            exact hsub1 (hdom_eq.symm ▸ ⟨(x, y₀), hxy, rfl⟩)
          obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
          have : y₁ = y₀ := hT₀.1.1 x₀ y₁ y₀ hxy₁ hxy
          subst this
          exact fst_mem_getLast_of_mem_foldr hl_ne hy₁z
        have hlast_sh := hl (l.getLast hl_ne) (List.getLast_mem hl_ne)
        have hrng_eq : Prod.snd '' T₀ = Prod.fst '' (l.getLast hl_ne) :=
          isKRanked_two _ _ (isFlat_of_isLine hT₀.2.2.1) (isFlat_of_isLine hlast_sh.1.1.2.1)
            hsub_last
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.2.1).2.trans
              ((isLine_iff_isFlat_and_rank_eq_two _).mp hlast_sh.1.1.2.1).2.symm)
            (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.2.1).2]; simp)
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.2.1).2.le)
        exact hrng_eq.symm ▸ ⟨(o, o), hlast_sh.2, rfl⟩
      have hT₀_self : Prod.fst '' T₀ = Prod.snd '' T₀ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hT₀.2.1)
          (isFlat_of_isLine hT₀.2.2.1) ⟨o, ho_T₀_dom, ho_T₀_rng⟩).mp
          (hT₀.isParallel_dom_rng hAffSp)
      have hdom_inner : IsLine (Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀) := by
        have hsub1 : Prod.fst '' A ⊆ Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ := by
          rw [hA_decomp]
          rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
        have hsub2 : Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ ⊆
            Prod.fst '' T₀ := by
          rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
        have heq_inner : Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ =
            Prod.fst '' T₀ := Set.Subset.antisymm hsub2 (hdom_eq ▸ hsub1)
        exact heq_inner.symm ▸ hT₀.2.1
      obtain ⟨T₁, hT₁, hT₁_dom, hT₁_rng, hpush⟩ :=
        push_lineTranslation_past_shears hAffSp hTh l hl hT₀ hdom_inner hT₀_self
      have hmid_T'T₁ : Prod.snd '' T₁ = Prod.fst '' T' := by
        have hsub_T' : Prod.snd '' relComp (l.foldr relComp (idRel Set.univ)) T₀ ⊆
            Prod.fst '' T' := by
          rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
          have hx : x ∈ Prod.fst '' A := hdom_eq.symm ▸ (by
            have hsub2 : Prod.fst '' relComp (l.foldr relComp (idRel Set.univ)) T₀ ⊆
                Prod.fst '' T₀ := by
              rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
            exact hsub2 ⟨(x, y₀), hxy, rfl⟩)
          rw [hA_decomp] at hx
          obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
          have hInj_inner : IsPartialInj (relComp (l.foldr relComp (idRel Set.univ)) T₀) := by
            rw [hpush]
            refine isPartialInj_relComp hT₁.1 ?_
            clear hA_decomp hdom_inner hpush hT₁ hT₁_dom hT₁_rng
            exact foldr_shears_isPartialInj hAffSp (fun Q hQ => (hl Q hQ).1)
          have : y₁ = y₀ := hInj_inner.1 x₀ y₁ y₀ hxy₁ hxy
          exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
        rw [hT₁_rng]
        exact isKRanked_two _ _ (isFlat_of_isLine (hT₁_rng ▸ hT₁.2.2.1))
          (isFlat_of_isLine hT'.2.1) hsub_T'
          (((isLine_iff_isFlat_and_rank_eq_two _).mp (hT₁_rng ▸ hT₁.2.2.1)).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hT'.2.1).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (hT₁_rng ▸ hT₁.2.2.1)).2]; simp)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp (hT₁_rng ▸ hT₁.2.2.1)).2.le)
      have hT'T₁ : IsLineTranslation (relComp T' T₁) := by
        have hdr := relComp_dom_rng_of_eq hmid_T'T₁
        exact ⟨isPartialInj_relComp hT'.1 hT₁.1, hdr.1 ▸ hT₁.2.1, hdr.2 ▸ hT'.2.2.1,
          InLineTraMonoid.comp hT'.2.2.2 hT₁.2.2.2⟩
      refine ⟨idRel (Prod.fst '' A), relComp T' T₁, l, hl_ne,
        idRel_isLineTranslation hAffSp hA.2.1, hT'T₁, hl, ?_, fun _ => rfl⟩
      have hsub_A : Prod.fst '' (l.foldr relComp (idRel Set.univ)) ⊆ Prod.fst '' A := by
        have hdom_fold : Prod.fst '' (l.foldr relComp (idRel Set.univ)) = Prod.fst '' A := by
          have h1 : Prod.fst '' A = Prod.fst '' relComp (relComp T' T₁)
              (l.foldr relComp (idRel Set.univ)) := by
            rw [hA_decomp, hpush, ← relComp_assoc]
          have hsub_f : Prod.fst '' A ⊆ Prod.fst '' (l.foldr relComp (idRel Set.univ)) := by
            rw [h1]; rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
          have hsub_last : Prod.fst '' (l.foldr relComp (idRel Set.univ)) ⊆
              Prod.fst '' (l.getLast hl_ne) := by
            rintro x ⟨⟨x₀, z⟩, hxz, rfl⟩
            exact fst_mem_getLast_of_mem_foldr hl_ne hxz
          have hlast_line := (hl (l.getLast hl_ne) (List.getLast_mem hl_ne)).1.1.2.1
          have hA_eq_last : Prod.fst '' A = Prod.fst '' (l.getLast hl_ne) :=
            isKRanked_two _ _ (isFlat_of_isLine hA.2.1) (isFlat_of_isLine hlast_line)
              (hsub_f.trans hsub_last)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hlast_line).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hA.2.1).2.le)
          exact Set.Subset.antisymm (hA_eq_last ▸ hsub_last) hsub_f
        exact hdom_fold.le
      rw [relComp_idRel_right hsub_A, hA_decomp, hpush, ← relComp_assoc]
    · exact ⟨T₀, T', l, hl_ne, hT₀, hT', hl, hA_decomp, fun h => absurd h hoA⟩
  -- Proof of `suffices h` by induction on `ps`
  intro ps
  induction ps with
  | nil => intro hne; exact absurd rfl hne
  | cons p rest ih =>
    intro _ hps hdom
    obtain ⟨T_p, R_p⟩ := p
    have hp := hps (T_p, R_p) List.mem_cons_self
    cases rest with
    | nil =>
      refine ⟨T_p, [R_p], by simp, hp.1, ?_, ?_⟩
      · intro R hR; simp only [List.mem_singleton] at hR; rw [hR]; exact hp.2
      · simp [relCompAlt, relComp_idRel_univ_right]
    | cons q rest' =>
      have hrest_ne : q :: rest' ≠ [] := List.cons_ne_nil q rest'
      have hdom_rest : IsLine (Prod.fst '' relCompAlt T₀ (q :: rest')) := by
        simp only [relCompAlt] at hdom
        have hsub : Prod.fst '' relComp T_p (relComp R_p (relCompAlt T₀ (q :: rest'))) ⊆
            Prod.fst '' relCompAlt T₀ (q :: rest') := by
          rintro x ⟨⟨x₀, z⟩, ⟨y, ⟨w, hxw, _⟩, _⟩, rfl⟩; exact ⟨(x₀, w), hxw, rfl⟩
        have hsubT₀ : Prod.fst '' relCompAlt T₀ (q :: rest') ⊆ Prod.fst '' T₀ :=
          fst_relCompAlt_subset T₀ (q :: rest')
        have h1 : Prod.fst '' relComp T_p (relComp R_p (relCompAlt T₀ (q :: rest'))) =
            Prod.fst '' T₀ :=
          isKRanked_two _ _ (isFlat_of_isLine hdom) (isFlat_of_isLine hT₀.2.1)
            (hsub.trans hsubT₀)
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans
              ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
            (by simp only [relCompAlt]; rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
              hdom).2]; simp)
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
        have h2 : Prod.fst '' relCompAlt T₀ (q :: rest') = Prod.fst '' T₀ :=
          Set.Subset.antisymm hsubT₀ (h1 ▸ hsub)
        exact h2.symm ▸ hT₀.2.1
      obtain ⟨T_r, l_r, hl_r_ne, hT_r, hl_r, hrest_eq⟩ :=
        ih hrest_ne (fun p' hp' => hps p' (List.mem_cons_of_mem _ hp')) hdom_rest
      -- Push T_r past R_p: since o ∈ rng[l_r.head] = dom[T_r] and o ∈ dom[R_p] = rng[T_r],
      -- dom[T_r] = rng[T_r] = dom[R_p]
      simp only [relCompAlt] at hdom hdom_rest hrest_eq ⊢
      rw [hrest_eq] at hdom ⊢
      have hdom_R_Tr : IsLine (Prod.fst '' relComp R_p
          (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) := by
        have hsub1 : Prod.fst '' relComp T_p (relComp R_p
            (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) ⊆
            Prod.fst '' relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) := by
          rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
        have hsub2 : Prod.fst '' relComp R_p
            (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) ⊆
            Prod.fst '' T₀ := by
          rintro x ⟨⟨x₀, z⟩, ⟨y, ⟨w, ⟨u, hxu, _⟩, _⟩, _⟩, rfl⟩; exact ⟨(x₀, u), hxu, rfl⟩
        have h1 : Prod.fst '' relComp T_p (relComp R_p
            (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) =
            Prod.fst '' T₀ :=
          isKRanked_two _ _ (isFlat_of_isLine hdom) (isFlat_of_isLine hT₀.2.1)
            (hsub1.trans hsub2)
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans
              ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
            (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]; simp)
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
        exact (Set.Subset.antisymm hsub2 (h1 ▸ hsub1)).symm ▸ hT₀.2.1
      have hTr_rng : Prod.snd '' T_r = Prod.fst '' R_p := by
        have hsub_Rp : Prod.snd '' T_r ⊆ Prod.fst '' R_p := by
          -- Every y ∈ rng[T_r] is in rng[T_r ∘ l_r ∘ T₀] because dom[T_r ∘ l_r ∘ T₀] = dom[T₀]
          have hrng_eq : Prod.snd '' relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) =
              Prod.snd '' T_r := by
            have hsub_in : Prod.snd '' relComp T_r
                (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) ⊆ Prod.snd '' T_r := by
              rintro y ⟨⟨x, y₀⟩, ⟨w, _, hwy⟩, rfl⟩; exact ⟨(w, y₀), hwy, rfl⟩
            have hInj_in : IsPartialInj (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) := by
              refine isPartialInj_relComp ?_ hT₀.1
              clear hdom hdom_rest hrest_eq hdom_R_Tr
              exact foldr_shears_isPartialInj hAffSp (fun Q hQ => (hl_r Q hQ).1)
            have hdom_in : Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ =
                Prod.fst '' T₀ := by
              have hsub1 : Prod.fst '' relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) ⊆
                  Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ := by
                rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
              have hsub2 : Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ ⊆
                  Prod.fst '' T₀ := by
                rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
              have h1 : Prod.fst '' relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) = Prod.fst '' T₀ :=
                isKRanked_two _ _ (isFlat_of_isLine (hrest_eq ▸ hdom_rest))
                  (isFlat_of_isLine hT₀.2.1) (hsub1.trans hsub2)
                  (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.trans
                    ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
                  (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
                    (hrest_eq ▸ hdom_rest)).2]; simp)
                  (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.le)
              exact Set.Subset.antisymm hsub2 (h1 ▸ hsub1)
            have hsub_Tr_dom : Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ ⊆
                Prod.fst '' T_r := by
              rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
              have hx : x ∈ Prod.fst '' relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) := by
                have hsub1 : Prod.fst '' relComp T_r
                    (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) ⊆ Prod.fst '' T₀ := by
                  rintro a ⟨⟨a₀, z⟩, ⟨b, ⟨c, hac, _⟩, _⟩, rfl⟩; exact ⟨(a₀, c), hac, rfl⟩
                have h1 : Prod.fst '' relComp T_r
                    (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) = Prod.fst '' T₀ :=
                  isKRanked_two _ _ (isFlat_of_isLine (hrest_eq ▸ hdom_rest))
                    (isFlat_of_isLine hT₀.2.1) hsub1
                    (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.trans
                      ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
                    (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2]
                        simp)
                    (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.le)
                exact h1.symm ▸ (hdom_in ▸ ⟨(x, y₀), hxy, rfl⟩)
              obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
              have : y₁ = y₀ := hInj_in.1 x₀ y₁ y₀ hxy₁ hxy
              exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
            -- Need rng[l_r ∘ T₀] = dom[T_r]: both are lines (or use flatRel)
            have hrng_in_line : IsLine (Prod.snd '' relComp
              (l_r.foldr relComp (idRel Set.univ)) T₀) := by
              rw [isLine_iff_isFlat_and_rank_eq_two]
              have hflat_in : IsFlatRel (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) :=
                isFlatRel_relComp (foldr_shears_isFlatRel hAffSp fun Q hQ => (hl_r Q hQ).1)
                  (inLineAffMonoid_props hAffSp hT₀.2.2.2.inLineAffMonoid).2.1
              have hrng_flat : IsFlat (Prod.snd '' relComp
                (l_r.foldr relComp (idRel Set.univ)) T₀) := by
                have := hflat_in.1 Set.univ isFlat_univ
                convert this using 1; ext y; simp
              have hrk := rank_relImage_eq_of_isFlatPartialInj hAffSp.isRanked hflat_in hInj_in
                (Set.Subset.refl _)
              have hrelImg : relImage (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)
                  (Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀) =
                  Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ := by
                ext y; simp only [relImage, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
                constructor
                · rintro ⟨x, _, hxy⟩; exact ⟨x, y, hxy, rfl⟩
                · rintro ⟨x, y₀, hxy, rfl⟩; exact ⟨x, ⟨x, y₀, hxy, rfl⟩, hxy⟩
              rw [hrelImg, hdom_in] at hrk
              exact ⟨hrng_flat, hrk.trans ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2⟩
            have hmid : Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ =
                Prod.fst '' T_r :=
              isKRanked_two _ _ (isFlat_of_isLine hrng_in_line) (isFlat_of_isLine hT_r.2.1)
                hsub_Tr_dom
                (((isLine_iff_isFlat_and_rank_eq_two _).mp hrng_in_line).2.trans
                  ((isLine_iff_isFlat_and_rank_eq_two _).mp hT_r.2.1).2.symm)
                (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hrng_in_line).2]; simp)
                (((isLine_iff_isFlat_and_rank_eq_two _).mp hrng_in_line).2.le)
            exact (relComp_dom_rng_of_eq hmid).2
          intro y hy
          rw [← hrng_eq] at hy
          obtain ⟨⟨x, y₀⟩, hxy, rfl⟩ := hy
          have hsub_x : Prod.fst '' relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) =
              Prod.fst '' relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) := by
            have hsub1 : Prod.fst '' relComp R_p
                (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) ⊆
                Prod.fst '' relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) := by
              rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
            exact isKRanked_two _ _ (isFlat_of_isLine hdom_R_Tr)
              (isFlat_of_isLine (hrest_eq ▸ hdom_rest)) hsub1
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom_R_Tr).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom_R_Tr).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom_R_Tr).2.le)
          have hx : x ∈ Prod.fst '' relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) :=
            hsub_x.symm ▸ ⟨(x, y₀), hxy, rfl⟩
          obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
          have hInj_r : IsPartialInj
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) :=
            isPartialInj_relComp hT_r.1
              (isPartialInj_relComp (foldr_shears_isPartialInj
              hAffSp fun Q hQ => (hl_r Q hQ).1) hT₀.1)
          have : y₁ = y₀ := hInj_r.1 x₀ y₁ y₀ hxy₁ hxy
          exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
        exact isKRanked_two _ _ (isFlat_of_isLine hT_r.2.2.1) (isFlat_of_isLine hp.2.1.1.2.1)
          hsub_Rp
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hT_r.2.2.1).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hp.2.1.1.2.1).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hT_r.2.2.1).2]; simp)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hT_r.2.2.1).2.le)
      have ho_Tr_dom : o ∈ Prod.fst '' T_r := by
        -- o ∈ rng[l_r.head] and rng[l_r.head] = dom[T_r]
        have hhead := hl_r (l_r.head hl_r_ne) (List.head_mem hl_r_ne)
        have hsub_head : Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ ⊆
            Prod.snd '' (l_r.head hl_r_ne) := by
          cases l_r with
          | nil => exact absurd rfl hl_r_ne
          | cons Q l'' =>
            simp only [List.foldr_cons, List.head_cons]
            rintro y ⟨⟨x, y₀⟩, ⟨w, _, ⟨u, _, huy⟩⟩, rfl⟩; exact ⟨(u, y₀), huy, rfl⟩
        -- Since rng[l_r ∘ T₀] ⊆ rng[l_r.head] and rng[l_r ∘ T₀] = dom[T_r],
        -- dom[T_r] = rng[l_r.head]
        have hdom_in_eq : Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ ⊆
            Prod.fst '' T_r := by
          rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
          have hInj_in : IsPartialInj (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) :=
            isPartialInj_relComp (foldr_shears_isPartialInj hAffSp fun Q hQ => (hl_r Q hQ).1) hT₀.1
          have hsub1 : Prod.fst '' relComp T_r
              (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) ⊆
              Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ := by
            rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
          have hsub2 : Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ ⊆
              Prod.fst '' T₀ := by
            rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
          have h1 : Prod.fst '' relComp T_r
              (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) = Prod.fst '' T₀ :=
            isKRanked_two _ _ (isFlat_of_isLine (hrest_eq ▸ hdom_rest))
              (isFlat_of_isLine hT₀.2.1) (hsub1.trans hsub2)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.le)
          have hx : x ∈ Prod.fst '' relComp T_r
              (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) :=
            h1.symm ▸ hsub2 ⟨(x, y₀), hxy, rfl⟩
          obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
          have : y₁ = y₀ := hInj_in.1 x₀ y₁ y₀ hxy₁ hxy
          exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
        -- Use rank of relComp (l_r.foldr ...) T₀ = 2 to equate both with rng[l_r.head]
        have hdom_Tr_eq : Prod.fst '' T_r = Prod.snd '' (l_r.head hl_r_ne) := by
          have hflat_in : IsFlatRel (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) :=
            isFlatRel_relComp (foldr_shears_isFlatRel hAffSp fun Q hQ => (hl_r Q hQ).1)
              (inLineAffMonoid_props hAffSp hT₀.2.2.2.inLineAffMonoid).2.1
          have hInj_in : IsPartialInj (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) :=
            isPartialInj_relComp (foldr_shears_isPartialInj hAffSp fun Q hQ => (hl_r Q hQ).1) hT₀.1
          have hdom_in : Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ =
              Prod.fst '' T₀ := by
            have hsub1 : Prod.fst '' relComp T_r
                (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) ⊆
                Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ := by
              rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
            have hsub2 : Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ ⊆
                Prod.fst '' T₀ := by
              rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
            have h1 : Prod.fst '' relComp T_r
                (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) = Prod.fst '' T₀ :=
              isKRanked_two _ _ (isFlat_of_isLine (hrest_eq ▸ hdom_rest))
                (isFlat_of_isLine hT₀.2.1) (hsub1.trans hsub2)
                (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.trans
                  ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2.symm)
                (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2]; simp)
                (((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2.le)
            exact Set.Subset.antisymm hsub2 (h1 ▸ hsub1)
          have hrng_flat : IsFlat (Prod.snd '' relComp
            (l_r.foldr relComp (idRel Set.univ)) T₀) := by
            have := hflat_in.1 Set.univ isFlat_univ
            convert this using 1; ext y; simp
          have hrk := rank_relImage_eq_of_isFlatPartialInj hAffSp.isRanked hflat_in hInj_in
            (Set.Subset.refl _)
          have hrelImg : relImage (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)
              (Prod.fst '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀) =
              Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ := by
            ext y; simp only [relImage, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
            constructor
            · rintro ⟨x, _, hxy⟩; exact ⟨x, y, hxy, rfl⟩
            · rintro ⟨x, y₀, hxy, rfl⟩; exact ⟨x, ⟨x, y₀, hxy, rfl⟩, hxy⟩
          rw [hrelImg, hdom_in] at hrk
          have hrk2 : rank (Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀) = 2 :=
            hrk.trans ((isLine_iff_isFlat_and_rank_eq_two _).mp hT₀.2.1).2
          have heq1 : Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ =
              Prod.fst '' T_r :=
            isKRanked_two _ _ hrng_flat (isFlat_of_isLine hT_r.2.1) hdom_in_eq
              (hrk2.trans ((isLine_iff_isFlat_and_rank_eq_two _).mp hT_r.2.1).2.symm)
              (by rw [hrk2]; simp) hrk2.le
          have heq2 : Prod.snd '' relComp (l_r.foldr relComp (idRel Set.univ)) T₀ =
              Prod.snd '' (l_r.head hl_r_ne) :=
            isKRanked_two _ _ hrng_flat (isFlat_of_isLine hhead.1.1.2.2) hsub_head
              (hrk2.trans ((isLine_iff_isFlat_and_rank_eq_two _).mp hhead.1.1.2.2).2.symm)
              (by rw [hrk2]; simp) hrk2.le
          exact heq1.symm.trans heq2
        exact hdom_Tr_eq.symm ▸ ⟨(o, o), hhead.2, rfl⟩
      have ho_Tr_rng : o ∈ Prod.snd '' T_r := hTr_rng.symm ▸ ⟨(o, o), hp.2.2, rfl⟩
      have hTr_self : Prod.fst '' T_r = Prod.snd '' T_r :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hT_r.2.1)
          (isFlat_of_isLine hT_r.2.2.1) ⟨o, ho_Tr_dom, ho_Tr_rng⟩).mp
          (hT_r.isParallel_dom_rng hAffSp)
      obtain ⟨hConj, hConj_dom, hConj_rng⟩ :=
        hp.2.1.conj_lineTranslation hAffSp hTh hT_r (hTr_self.trans hTr_rng) hTr_rng
      have hmid_Tp : Prod.snd '' relComp R_p (relComp T_r (relInv R_p)) = Prod.fst '' T_p := by
        rw [hConj_rng]
        have hsub_Tp : Prod.snd '' R_p ⊆ Prod.fst '' T_p := by
          have hrng_eq : Prod.snd '' relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) =
              Prod.snd '' R_p := by
            have hmid : Prod.snd '' relComp T_r
                (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) = Prod.fst '' R_p := by
              rw [← hTr_rng]
              have hsub_in : Prod.snd '' relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) ⊆ Prod.snd '' T_r := by
                rintro y ⟨⟨x, y₀⟩, ⟨w, _, hwy⟩, rfl⟩; exact ⟨(w, y₀), hwy, rfl⟩
              have hflat_r : IsFlatRel (relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) :=
                isFlatRel_relComp (inLineAffMonoid_props hAffSp hT_r.2.2.2.inLineAffMonoid).2.1
                  (isFlatRel_relComp (foldr_shears_isFlatRel hAffSp fun Q hQ => (hl_r Q hQ).1)
                    (inLineAffMonoid_props hAffSp hT₀.2.2.2.inLineAffMonoid).2.1)
              have hInj_r : IsPartialInj (relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) :=
                isPartialInj_relComp hT_r.1
                  (isPartialInj_relComp (foldr_shears_isPartialInj
                    hAffSp fun Q hQ => (hl_r Q hQ).1) hT₀.1)
              have hrng_flat : IsFlat (Prod.snd '' relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) := by
                have := hflat_r.1 Set.univ isFlat_univ
                convert this using 1; ext y; simp
              have hrk := rank_relImage_eq_of_isFlatPartialInj hAffSp.isRanked hflat_r hInj_r
                (Set.Subset.refl _)
              have hrelImg : relImage (relComp T_r
                (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))
                  (Prod.fst '' relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) =
                  Prod.snd '' relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀) := by
                ext y; simp only [relImage, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
                constructor
                · rintro ⟨x, _, hxy⟩; exact ⟨x, y, hxy, rfl⟩
                · rintro ⟨x, y₀, hxy, rfl⟩; exact ⟨x, ⟨x, y₀, hxy, rfl⟩, hxy⟩
              rw [hrelImg] at hrk
              have hrk2 : rank (Prod.snd '' relComp T_r
                  (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) = 2 :=
                hrk.trans ((isLine_iff_isFlat_and_rank_eq_two _).mp (hrest_eq ▸ hdom_rest)).2
              exact isKRanked_two _ _ hrng_flat (isFlat_of_isLine hT_r.2.2.1) hsub_in
                (hrk2.trans ((isLine_iff_isFlat_and_rank_eq_two _).mp hT_r.2.2.1).2.symm)
                (by rw [hrk2]; simp) hrk2.le
            exact (relComp_dom_rng_of_eq hmid).2
          intro y hy
          rw [← hrng_eq] at hy
          obtain ⟨⟨x, y₀⟩, hxy, rfl⟩ := hy
          have hsub1 : Prod.fst '' relComp T_p (relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) ⊆
              Prod.fst '' relComp R_p
                (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) := by
            rintro a ⟨⟨a₀, z⟩, ⟨b, hab, _⟩, rfl⟩; exact ⟨(a₀, b), hab, rfl⟩
          have heq_x : Prod.fst '' relComp T_p (relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) =
              Prod.fst '' relComp R_p
                (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀)) :=
            isKRanked_two _ _ (isFlat_of_isLine hdom) (isFlat_of_isLine hdom_R_Tr) hsub1
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom_R_Tr).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
          have hx : x ∈ Prod.fst '' relComp T_p (relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) :=
            heq_x.symm ▸ ⟨(x, y₀), hxy, rfl⟩
          obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
          have hInj_Rp : IsPartialInj (relComp R_p
              (relComp T_r (relComp (l_r.foldr relComp (idRel Set.univ)) T₀))) :=
            isPartialInj_relComp (hp.2.1.1.isPartialInj hAffSp)
              (isPartialInj_relComp hT_r.1
                (isPartialInj_relComp (foldr_shears_isPartialInj
                hAffSp fun Q hQ => (hl_r Q hQ).1) hT₀.1))
          have : y₁ = y₀ := hInj_Rp.1 x₀ y₁ y₀ hxy₁ hxy
          exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
        exact isKRanked_two _ _ (isFlat_of_isLine hp.2.1.1.2.2) (isFlat_of_isLine hp.1.2.1)
          hsub_Tp
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hp.2.1.1.2.2).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hp.1.2.1).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hp.2.1.1.2.2).2]; simp)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hp.2.1.1.2.2).2.le)
      have hTp_conj : IsLineTranslation
          (relComp T_p (relComp R_p (relComp T_r (relInv R_p)))) := by
        have hdr := relComp_dom_rng_of_eq hmid_Tp
        exact ⟨isPartialInj_relComp hp.1.1 hConj.1, hdr.1 ▸ hConj.2.1, hdr.2 ▸ hp.1.2.2.1,
          InLineTraMonoid.comp hp.1.2.2.2 hConj.2.2.2⟩
      refine ⟨relComp T_p (relComp R_p (relComp T_r (relInv R_p))), R_p :: l_r, by simp,
        hTp_conj, ?_, ?_⟩
      · intro Q hQ
        simp only [List.mem_cons] at hQ
        rcases hQ with rfl | hmem
        · exact hp.2
        · exact hl_r Q hmem
      · simp only [List.foldr_cons]
        have hRp_Tr : relComp R_p T_r = relComp (relComp R_p (relComp T_r (relInv R_p))) R_p := by
          rw [relComp_assoc, relComp_assoc, relComp_relInv_self (hp.2.1.1.isPartialInj hAffSp),
            relComp_idRel_right (hTr_self.trans hTr_rng).le]
        rw [← relComp_assoc R_p T_r, hRp_Tr]
        simp only [relComp_assoc]

end Liner
