import LeanGeom.Liner.ParallelProjections.Thalesian
import LeanGeom.Liner.ParallelProjections.Translations
import LeanGeom.Liner.Vectors.TranslationEquiv
import LeanGeom.Liner.Desargues.Basic
import LeanGeom.Liner.Thales.Desargues

/-!
# Line Affinities in Affine Spaces (§15.1)

This file formalizes §15.1 of *Liner Geometry*:
- `exists_lineShear_conj_shifts` (Proposition 15.1.1): every line shear `R` in an affine space `X`
  can be conjugated by line shifts `S, S'` to a line shear `R'`
  centered at any prescribed point `o'`.
- `exists_lineAffinity_alt_decomp` (Corollary 15.1.2):
  every line affinity `A` in an affine space `X`
  can be decomposed as an alternating composition `T_n ∘ R_n ∘ ⋯ ∘ T_1 ∘ R_1 ∘ T_0` of line
  translations and line shears centered at any prescribed point `o`.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- If `L` is a line in a plane `P`, `d` is subparallel to `P`, and `d` is not subparallel to `L`,
then for every `a ∈ P`, the `d`-line through `a` meets `L`. -/
lemma exists_mem_inter_dirLine_of_subset_plane
    (hAffSp : IsAffineSpace X) {P L : Set X} (hP : IsPlane P)
    (hL : IsLine L) (hLP : L ⊆ P)
    {d : Boundary X} (hdP : IsDirSubparallel d P) (hdL : ¬ IsDirSubparallel d L)
    {a : X} (ha : a ∈ P) : ∃ b ∈ L, dirLine a d = dirLine b d := by
  have hda_sub : dirLine a d ⊆ P := by
    have hsub := hdP (dirLine a d) (dirLine_mem a d)
    have h1 := hsub a (mem_dirLine a d)
    rw [Set.insert_eq_of_mem ha, flatHull_eq_self hP.1] at h1
    exact h1
  by_contra hnone
  push Not at hnone
  have hdisj : dirLine a d ∩ L = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hza hzL
    exact hnone z hzL (dirLine_eq_iff.mpr hza)
  have hrk : rank (dirLine a d ∪ L) ≤ 3 :=
    (rank_mono (Set.union_subset hda_sub hLP)).trans hP.2.le
  have hpar : IsParallel (dirLine a d) L :=
    (isParallel_lines_iff hAffSp.isKRanked_three (dirLine_isLine a d) hL).mpr
      ⟨hrk, Or.inr hdisj⟩
  exact hdL ((isDirSubparallel_iff_exists_isSubparallel
    hAffSp.isProaffine hAffSp.isRegular (isFlat_of_isLine hL)).mpr
    ⟨dirLine a d, dirLine_mem a d, hpar.1⟩)

/-- Helper: if `L₁, L₂` are lines in a plane `P`, `d` is subparallel to `P`, and `d` is not
subparallel to `L₁` or `L₂`, then `dirProjRel L₁ L₂ d` has domain `L₁`, range `L₂`, and is a
line projection. -/
private lemma dirProjRel_isLineProj_in_plane
    (hAffSp : IsAffineSpace X) {P L₁ L₂ : Set X} (hP : IsPlane P)
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (hL₁P : L₁ ⊆ P) (hL₂P : L₂ ⊆ P)
    {d : Boundary X} (hdP : IsDirSubparallel d P)
    (hdL₁ : ¬ IsDirSubparallel d L₁) (hdL₂ : ¬ IsDirSubparallel d L₂) :
    IsLineProj (dirProjRel L₁ L₂ d) ∧
    Prod.fst '' dirProjRel L₁ L₂ d = L₁ ∧
    Prod.snd '' dirProjRel L₁ L₂ d = L₂ := by
  have hdom : Prod.fst '' dirProjRel L₁ L₂ d = L₁ := by
    ext a; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, _, _⟩, rfl⟩; exact hx
    · intro ha
      obtain ⟨b, hb, hdir⟩ :=
        exists_mem_inter_dirLine_of_subset_plane hAffSp hP hL₂ hL₂P hdP hdL₂ (hL₁P ha)
      exact ⟨(a, b), ⟨ha, hb, hdir⟩, rfl⟩
  have hrng : Prod.snd '' dirProjRel L₁ L₂ d = L₂ := by
    ext b; constructor
    · rintro ⟨⟨x, y⟩, ⟨_, hy, _⟩, rfl⟩; exact hy
    · intro hb
      obtain ⟨a, ha, hdir⟩ :=
        exists_mem_inter_dirLine_of_subset_plane hAffSp hP hL₁ hL₁P hdP hdL₁ (hL₂P hb)
      exact ⟨(a, b), ⟨ha, hb, hdir.symm⟩, rfl⟩
  have hproj := (dirProjRel_isParallelProjIn hAffSp
    (isFlat_of_isLine hL₁) (isFlat_of_isLine hL₂) hdL₂).2
  exact ⟨⟨⟨d, hproj⟩, by rw [hdom]; exact hL₁, by rw [hrng]; exact hL₂⟩, hdom, hrng⟩

/-- **Proposition 15.1.1.** For every line shear `R` in an affine space `X` and every point
`o' ∈ X`, there exist line shifts `S, S'` and a line shear `R'` such that `R = S' ∘ R' ∘ S`
and `(o', o') ∈ R'` (with matching domains and ranges). -/
theorem exists_lineShear_conj_shifts (hAffSp : IsAffineSpace X)
    {R : Set (X × X)} (hR : IsLineShear R) (o' : X) :
    ∃ S S' R' : Set (X × X),
      IsLineShift S ∧ IsLineShift S' ∧ IsLineShear R' ∧
      Prod.fst '' S = Prod.fst '' R ∧ Prod.snd '' S = Prod.fst '' R' ∧
      Prod.fst '' S' = Prod.snd '' R' ∧ Prod.snd '' S' = Prod.snd '' R ∧
      R = relComp S' (relComp R' S) ∧ (o', o') ∈ R' := by
  obtain ⟨⟨⟨d, hRd⟩, hdom, hrng⟩, ⟨o, ho, ho_uniq⟩⟩ := hR
  set A := Prod.fst '' R
  set B := Prod.snd '' R
  have hAB_ne : A ≠ B := by
    intro heq
    obtain ⟨x, hxA, hxo⟩ := hdom.exists_ne o
    exact hxo (ho_uniq x ⟨hxA, heq ▸ hxA⟩)
  have hAB_conc : Concurrent A B := ⟨hdom, hrng, o, ho, ho_uniq⟩
  have hR_ne : R.Nonempty := by
    obtain ⟨p, hp, _⟩ := ho.1; exact ⟨p, hp⟩
  have hR_eq_dir : R = dirProjRel A B d := hRd.2
  have hdB : ¬ IsDirSubparallel d B := by
    apply not_isDirSubparallel_of_dirProjRel_isPartialFun (isFlat_of_isLine hrng)
      (hR_eq_dir ▸ hR_ne) (hR_eq_dir ▸ hRd.1)
  have hdA : ¬ IsDirSubparallel d A := by
    have hInj := hRd.isPartialInj_of_isLine hAffSp hdom hrng
    have hinv_ne : (relInv (dirProjRel A B d)).Nonempty := by
      obtain ⟨⟨x, y⟩, hxy⟩ := hR_ne
      exact ⟨(y, x), hR_eq_dir ▸ hxy⟩
    have hinv_fun : IsPartialFun (relInv (dirProjRel A B d)) := fun x y₁ y₂ h₁ h₂ =>
      hInj.2 y₁ y₂ x (hR_eq_dir.symm ▸ h₁) (hR_eq_dir.symm ▸ h₂)
    exact not_isDirSubparallel_of_dirProjRel_inv_isPartialFun
      (isFlat_of_isLine hdom) hinv_ne hinv_fun
  -- Unique lines L ∥ A and L' ∥ B through o'
  obtain ⟨L, ⟨hL_flat, ho'L, hLA⟩, _⟩ :=
    existsUnique_parallel_flat_of_isPlayfair_of_isRegular
      hAffSp.isPlayfair hAffSp.isRegular (isFlat_of_isLine hdom) o'
  obtain ⟨L', ⟨hL'_flat, ho'L', hL'B⟩, _⟩ :=
    existsUnique_parallel_flat_of_isPlayfair_of_isRegular
      hAffSp.isPlayfair hAffSp.isRegular (isFlat_of_isLine hrng) o'
  have hL : IsLine L := by
    rw [isLine_iff_isFlat_and_rank_eq_two]
    refine ⟨hL_flat, ?_⟩
    have hrkA : rank A = 2 := (isLine_iff_isFlat_and_rank_eq_two A).mp hdom |>.2
    have hpos : (0 : Cardinal.{u}) < min (rank L) (rank A) := by
      rw [lt_min_iff]
      refine ⟨pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty ⟨o', ho'L⟩), ?_⟩
      rw [hrkA]; exact two_pos
    have hlt : min (rank L) (rank A) < 3 := by
      calc min (rank L) (rank A) ≤ rank A := min_le_right _ _
        _ = 2 := hrkA
        _ < 3 := by norm_num
    exact (rank_eq_of_isParallel hAffSp.isKRanked_three hL_flat (isFlat_of_isLine hdom)
      hpos hlt hLA).trans hrkA
  have hL' : IsLine L' := by
    rw [isLine_iff_isFlat_and_rank_eq_two]
    refine ⟨hL'_flat, ?_⟩
    have hrkB : rank B = 2 := (isLine_iff_isFlat_and_rank_eq_two B).mp hrng |>.2
    have hpos : (0 : Cardinal.{u}) < min (rank L') (rank B) := by
      rw [lt_min_iff]
      refine ⟨pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty ⟨o', ho'L'⟩), ?_⟩
      rw [hrkB]; exact two_pos
    have hlt : min (rank L') (rank B) < 3 := by
      calc min (rank L') (rank B) ≤ rank B := min_le_right _ _
        _ = 2 := hrkB
        _ < 3 := by norm_num
    exact (rank_eq_of_isParallel hAffSp.isKRanked_three hL'_flat (isFlat_of_isLine hrng)
      hpos hlt hL'B).trans hrkB
  have hLL'_ne : L ≠ L' := by
    intro heq
    have hparAB : IsParallel A B :=
      isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_of_isLine hdom) hL_flat (isFlat_of_isLine hrng) (isParallel_symm hLA)
        (heq ▸ hL'B)
    exact hAB_ne ((isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine hdom) (isFlat_of_isLine hrng) ⟨o, ho⟩).mp hparAB)
  have hLL'_conc : Concurrent L L' :=
    Concurrent.of_inter_nonempty_ne hL hL' hLL'_ne ⟨o', ho'L, ho'L'⟩
  -- Planes P = flatHull (A ∪ B) and P' = flatHull (L ∪ L') are parallel
  set P := flatHull (A ∪ B)
  set P' := flatHull (L ∪ L')
  have hP : IsPlane P := hAB_conc.isPlane_flatHull_union
  have hP' : IsPlane P' := hLL'_conc.isPlane_flatHull_union
  have hAP : A ⊆ P := Set.subset_union_left.trans (subset_flatHull _)
  have hBP : B ⊆ P := Set.subset_union_right.trans (subset_flatHull _)
  have hLP' : L ⊆ P' := Set.subset_union_left.trans (subset_flatHull _)
  have hL'P' : L' ⊆ P' := Set.subset_union_right.trans (subset_flatHull _)
  have hP'P : IsSubparallel P' P := by
    have hLP : IsSubparallel L P :=
      isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hL_flat (isFlat_of_isLine hdom) hP.1 hLA.1 (isSubparallel_of_subset hAP)
    have hL'P : IsSubparallel L' P :=
      isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hL'_flat (isFlat_of_isLine hrng) hP.1 hL'B.1 (isSubparallel_of_subset hBP)
    exact isSubparallel_union_line hAffSp.isProaffine hAffSp.isRegular
      hL_flat hP.1 hL' hLP hL'P ⟨o', ho'L, ho'L'⟩
  have hPP' : IsSubparallel P P' := by
    have hAP' : IsSubparallel A P' :=
      isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_of_isLine hdom) hL_flat hP'.1 (isParallel_symm hLA).1
        (isSubparallel_of_subset hLP')
    have hBP' : IsSubparallel B P' :=
      isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_of_isLine hrng) hL'_flat hP'.1 (isParallel_symm hL'B).1
        (isSubparallel_of_subset hL'P')
    exact isSubparallel_union_line hAffSp.isProaffine hAffSp.isRegular
      (isFlat_of_isLine hdom) hP'.1 hrng hAP' hBP' ⟨o, ho⟩
  -- d is subparallel to P and P', and not to L or L'
  have hdP : IsDirSubparallel d P := by
    obtain ⟨x, hxA, hxo⟩ := hdom.exists_ne o
    obtain ⟨⟨x₀, y⟩, hxyR, rfl⟩ := hxA
    have hyB : y ∈ B := ⟨(x₀, y), hxyR, rfl⟩
    have hxy_ne : x₀ ≠ y := by
      intro heq; subst heq; exact hxo (ho_uniq x₀ ⟨⟨(x₀, x₀), hxyR, rfl⟩, hyB⟩)
    have hdir_eq : dirLine x₀ d = line x₀ y := by
      have hmem : y ∈ dirLine x₀ d := by
        have h1 : (x₀, y) ∈ dirProjRel A B d := hR_eq_dir ▸ hxyR
        exact dirLine_eq_iff.mp h1.2.2
      exact ((dirLine_isLine x₀ d).line_eq (mem_dirLine x₀ d) hmem hxy_ne).symm
    have hsub : dirLine x₀ d ⊆ P := by
      rw [hdir_eq]
      exact hP.1 x₀ (hAP ⟨(x₀, y), hxyR, rfl⟩) y (hBP hyB)
    exact (isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular
      hP.1 ⟨o, hAP ho.1⟩).mpr ⟨dirLine x₀ d, dirLine_mem x₀ d, hsub⟩
  have hdP' : IsDirSubparallel d P' := by
    rw [isDirSubparallel_iff_exists_isSubparallel hAffSp.isProaffine hAffSp.isRegular hP'.1]
    exact ⟨dirLine o d, dirLine_mem o d,
      isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_of_isLine (dirLine_isLine o d)) hP.1 hP'.1 (hdP _ (dirLine_mem o d)) hPP'⟩
  have hdL : ¬ IsDirSubparallel d L := fun h =>
    hdA ((isDirSubparallel_iff_exists_isSubparallel hAffSp.isProaffine hAffSp.isRegular
      (isFlat_of_isLine hdom)).mpr ⟨dirLine o' d, dirLine_mem o' d,
        isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_of_isLine (dirLine_isLine o' d)) hL_flat (isFlat_of_isLine hdom)
          (h _ (dirLine_mem o' d)) hLA.1⟩)
  have hdL' : ¬ IsDirSubparallel d L' := fun h =>
    hdB ((isDirSubparallel_iff_exists_isSubparallel hAffSp.isProaffine hAffSp.isRegular
      (isFlat_of_isLine hrng)).mpr ⟨dirLine o' d, dirLine_mem o' d,
        isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_of_isLine (dirLine_isLine o' d)) hL'_flat (isFlat_of_isLine hrng)
          (h _ (dirLine_mem o' d)) hL'B.1⟩)
  -- Construct R' := dirProjRel L L' d
  set R' := dirProjRel L L' d
  obtain ⟨hR'_proj, hR'_dom, hR'_rng⟩ :=
    dirProjRel_isLineProj_in_plane hAffSp hP' hL hL' hLP' hL'P' hdP' hdL hdL'
  have hR'_shear : IsLineShear R' :=
    ⟨hR'_proj, hR'_dom.symm ▸ hR'_rng.symm ▸ hLL'_conc.2.2⟩
  have ho'_R' : (o', o') ∈ R' := ⟨ho'L, ho'L', rfl⟩
  -- Case split on o' ∈ P
  by_cases ho'P : o' ∈ P
  · -- Case 1: o' ∈ P, so P' = P; use dirProjRel for S and S'
    have hP'_eq : P' = P :=
      (isParallel_iff_eq_of_inter_nonempty hP'.1 hP.1 ⟨o', hLP' ho'L, ho'P⟩).mp ⟨hP'P, hPP'⟩
    set S := dirProjRel A L d
    set S' := dirProjRel L' B d
    obtain ⟨hS_proj, hS_dom, hS_rng⟩ :=
      dirProjRel_isLineProj_in_plane hAffSp hP hdom hL hAP (hP'_eq ▸ hLP') hdP hdA hdL
    obtain ⟨hS'_proj, hS'_dom, hS'_rng⟩ :=
      dirProjRel_isLineProj_in_plane hAffSp hP hL' hrng (hP'_eq ▸ hL'P') hBP hdP hdL' hdB
    have hS_shift : IsLineShift S := ⟨hS_proj, hS_dom.symm ▸ hS_rng.symm ▸ isParallel_symm hLA⟩
    have hS'_shift : IsLineShift S' := ⟨hS'_proj, hS'_dom.symm ▸ hS'_rng.symm ▸ hL'B⟩
    refine ⟨S, S', R', hS_shift, hS'_shift, hR'_shear, hS_dom, hS_rng.trans hR'_dom.symm,
      hS'_dom.trans hR'_rng.symm, hS'_rng, ?_, ho'_R'⟩
    ext ⟨x, y⟩
    rw [hR_eq_dir]
    constructor
    · rintro ⟨hxA, hyB, hdir⟩
      have hx_dom : x ∈ Prod.fst '' S := hS_dom.symm ▸ hxA
      obtain ⟨⟨x₀, x'⟩, hxS, rfl⟩ := hx_dom
      have hx'_dom : x' ∈ Prod.fst '' R' := hR'_dom.symm ▸ hxS.2.1
      obtain ⟨⟨x'₀, y'⟩, hx'R', rfl⟩ := hx'_dom
      have hdir_y'y : dirLine y' d = dirLine y d :=
        hx'R'.2.2.symm.trans (hxS.2.2.symm.trans hdir)
      exact ⟨y', ⟨x'₀, hxS, hx'R'⟩, ⟨hx'R'.2.1, hyB, hdir_y'y⟩⟩
    · rintro ⟨y', ⟨x', hxS, hx'R'⟩, hy'S'⟩
      exact ⟨hxS.1, hy'S'.2.1, hxS.2.2.trans (hx'R'.2.2.trans hy'S'.2.2)⟩
  · -- Case 2: o' ∉ P, so rank Set.univ ≠ 3, X is Desarguesian and Thalesian
    have hrk_ne3 : rank (Set.univ : Set X) ≠ 3 := by
      intro heq
      have hP_univ : P = Set.univ :=
        hAffSp.isRanked P Set.univ hP.1 isFlat_univ (Set.subset_univ P)
          (hP.2.trans heq.symm) (by rw [hP.2]; simp)
      exact ho'P (hP_univ ▸ Set.mem_univ o')
    have hDes : IsDesarguesian X :=
      isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk_ne3
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    obtain ⟨T, hT, hTo⟩ := translationSpace_of_isThalesian hAffSp hTh o o'
    have hTA : T '' A = L := by
      have hpar := hT.isDilation A hdom
      have ho'_mem : o' ∈ T '' A := ⟨o, ho.1, hTo⟩
      have huniq := existsUnique_parallel_flat_of_isPlayfair_of_isRegular
        hAffSp.isPlayfair hAffSp.isRegular (isFlat_of_isLine hdom) o'
      exact (huniq.unique ⟨T.isFlatFun.1 A (isFlat_of_isLine hdom), ho'_mem, hpar⟩
        ⟨hL_flat, ho'L, hLA⟩)
    have hTB : T '' B = L' := by
      have hpar := hT.isDilation B hrng
      have ho'_mem : o' ∈ T '' B := ⟨o, ho.2, hTo⟩
      have huniq := existsUnique_parallel_flat_of_isPlayfair_of_isRegular
        hAffSp.isPlayfair hAffSp.isRegular (isFlat_of_isLine hrng) o'
      exact (huniq.unique ⟨T.isFlatFun.1 B (isFlat_of_isLine hrng), ho'_mem, hpar⟩
        ⟨hL'_flat, ho'L', hL'B⟩)
    have hTA_ne : T '' A ≠ A := by
      intro heq; exact ho'P (hAP (heq ▸ ⟨o, ho.1, hTo⟩))
    have hTinv : IsTranslation T⁻¹ := by
      refine ⟨hT.isDilation.inv, ?_⟩
      rcases hT.2 with rfl | hfix
      · left; exact inv_one
      · right
        ext x; simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hx
        have h1 : T x = x := by
          have h2 : T (T.symm x) = T x :=
            congrArg T (by simpa [LinerEquiv.inv_apply] using hx)
          rw [T.apply_symm_apply] at h2
          exact h2.symm
        have : x ∈ fixSet T := h1
        rw [hfix] at this; exact this
    have hTinvL' : (T⁻¹ : LinerEquiv X X) '' L' = B := by
      rw [← hTB, ← LinerEquiv.mul_image, inv_mul_cancel, LinerEquiv.one_image]
    have hTinvL'_ne : (T⁻¹ : LinerEquiv X X) '' L' ≠ L' := by
      intro heq; rw [hTinvL'] at heq
      exact ho'P (hBP (heq ▸ ho'L'))
    set S := equivRestrict T A
    set S' := equivRestrict T⁻¹ L'
    have hS_shift : IsLineShift S := hT.equivRestrict_isLineShift hAffSp hdom hTA_ne
    have hS'_shift : IsLineShift S' := hTinv.equivRestrict_isLineShift hAffSp hL' hTinvL'_ne
    have hS_dom : Prod.fst '' S = A := equivRestrict_fst_image T A
    have hS_rng : Prod.snd '' S = L := (equivRestrict_snd_image T A).trans hTA
    have hS'_dom : Prod.fst '' S' = L' := equivRestrict_fst_image T⁻¹ L'
    have hS'_rng : Prod.snd '' S' = B := (equivRestrict_snd_image T⁻¹ L').trans hTinvL'
    refine ⟨S, S', R', hS_shift, hS'_shift, hR'_shear, hS_dom, hS_rng.trans hR'_dom.symm,
      hS'_dom.trans hR'_rng.symm, hS'_rng, ?_, ho'_R'⟩
    ext ⟨x, y⟩
    rw [hR_eq_dir]
    constructor
    · rintro ⟨hxA, hyB, hdir⟩
      have hTxL : T x ∈ L := hTA ▸ ⟨x, hxA, rfl⟩
      have hTyL' : T y ∈ L' := hTB ▸ ⟨y, hyB, rfl⟩
      have hdir_T : dirLine (T x) d = dirLine (T y) d := by
        by_cases hxy : x = y
        · subst hxy; rfl
        · have hline_eq : dirLine x d = line x y :=
            ((dirLine_isLine x d).line_eq (mem_dirLine x d) (dirLine_eq_iff.mp hdir) hxy).symm
          have hpar_T : IsParallel (line (T x) (T y)) (dirLine x d) := by
            rw [hline_eq, ← T.image_line x y]
            exact hT.isDilation (line x y) ⟨x, y, hxy, rfl⟩
          have hpar_Tx : IsParallel (line (T x) (T y)) (dirLine (T x) d) :=
            isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              (isFlat_line (T x) (T y)) (isFlat_of_isLine (dirLine_isLine x d))
              (isFlat_of_isLine (dirLine_isLine (T x) d)) hpar_T (dirLine_isParallel x (T x) d)
          have heq_line : line (T x) (T y) = dirLine (T x) d :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line (T x) (T y))
              (isFlat_of_isLine (dirLine_isLine (T x) d))
              ⟨T x, refl_left (T x) (T y), mem_dirLine (T x) d⟩).mp hpar_Tx
          exact dirLine_eq_iff.mpr (heq_line ▸ refl_right (T x) (T y))
      refine ⟨T y, ⟨T x, ⟨hxA, rfl⟩, ⟨hTxL, hTyL', hdir_T⟩⟩, ⟨hTyL', ?_⟩⟩
      rw [LinerEquiv.inv_apply]
      exact (T.toEquiv.symm_apply_apply y).symm
    · rintro ⟨y', ⟨x', ⟨hxA, hx'_eq⟩, ⟨_, hy'L', hdir_T⟩⟩, ⟨_, hy_eq⟩⟩
      dsimp only at hxA hx'_eq hy'L' hdir_T hy_eq
      subst hx'_eq; subst hy_eq
      have hyB : (T⁻¹ : LinerEquiv X X) y' ∈ B := hTinvL' ▸ ⟨y', hy'L', rfl⟩
      have hdir : dirLine x d = dirLine ((T⁻¹ : LinerEquiv X X) y') d := by
        by_cases hxy' : T x = y'
        · have : x = (T⁻¹ : LinerEquiv X X) y' := by
            rw [← hxy', LinerEquiv.inv_apply]
            exact (T.toEquiv.symm_apply_apply x).symm
          subst this; rfl
        · have hline_eq : dirLine (T x) d = line (T x) y' :=
            ((dirLine_isLine (T x) d).line_eq (mem_dirLine (T x) d)
              (dirLine_eq_iff.mp hdir_T) hxy').symm
          have hpar_inv : IsParallel (line x ((T⁻¹ : LinerEquiv X X) y')) (dirLine (T x) d) := by
            have h1 : (T⁻¹ : LinerEquiv X X) '' line (T x) y' =
                line x ((T⁻¹ : LinerEquiv X X) y') := by
              rw [(T⁻¹ : LinerEquiv X X).image_line (T x) y']
              have htx : (T⁻¹ : LinerEquiv X X) (T x) = x := T.toEquiv.symm_apply_apply x
              rw [htx]
            rw [hline_eq, ← h1]
            exact hTinv.isDilation (line (T x) y') ⟨T x, y', hxy', rfl⟩
          have hpar_x : IsParallel (line x ((T⁻¹ : LinerEquiv X X) y')) (dirLine x d) :=
            isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              (isFlat_line x ((T⁻¹ : LinerEquiv X X) y'))
              (isFlat_of_isLine (dirLine_isLine (T x) d))
              (isFlat_of_isLine (dirLine_isLine x d)) hpar_inv (dirLine_isParallel (T x) x d)
          have heq_line : line x ((T⁻¹ : LinerEquiv X X) y') = dirLine x d :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line x ((T⁻¹ : LinerEquiv X X) y'))
              (isFlat_of_isLine (dirLine_isLine x d))
              ⟨x, refl_left x ((T⁻¹ : LinerEquiv X X) y'), mem_dirLine x d⟩).mp hpar_x
          exact dirLine_eq_iff.mpr (heq_line ▸ refl_right x ((T⁻¹ : LinerEquiv X X) y'))
      exact ⟨hxA, hyB, hdir⟩

/-- Alternating composition `T_n ∘ R_n ∘ ⋯ ∘ T_1 ∘ R_1 ∘ T_0` represented by `T_0` and a list
of `(T_i, R_i)` pairs (outermost first). -/
def relCompAlt {X : Type u} (T₀ : Set (X × X)) :
    List (Set (X × X) × Set (X × X)) → Set (X × X)
  | [] => T₀
  | (T, R) :: l => relComp T (relComp R (relCompAlt T₀ l))

/-- Every line shift is a composition of two line shears with matching domains and ranges. -/
lemma isLineShift_eq_comp_two_shears (hAffSp : IsAffineSpace X)
    {S : Set (X × X)} (hS : IsLineShift S) :
    ∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧
      Prod.fst '' R₁ = Prod.fst '' S ∧ Prod.snd '' R₁ = Prod.fst '' R₂ ∧
      Prod.snd '' R₂ = Prod.snd '' S ∧ S = relComp R₂ R₁ := by
  by_cases hne : Prod.fst '' S ≠ Prod.snd '' S
  · obtain ⟨a, ha⟩ := hS.1.2.1.exists_two_ne
    obtain ⟨⟨a₀, a'⟩, haa', rfl⟩ := ha.1
    obtain ⟨b', hb', hb'ne⟩ := hS.1.2.2.exists_ne a'
    obtain ⟨⟨R₁, R₂⟩, ⟨hR₁, hR₂, hdom₁, hrng₁, hdom₂, hrng₂, heq⟩, _⟩ :=
      existsUnique_lineShift_eq_comp_shears hAffSp hS hne haa' hb' hb'ne
    exact ⟨R₁, R₂, hR₁, hR₂, hdom₁, hrng₁.trans hdom₂.symm, hrng₂, heq⟩
  · push Not at hne
    obtain ⟨⟨d, hSd⟩, hL, _⟩ := hS.1
    have hS_id : S = idRel (Prod.fst '' S) := hSd.eq_idRel_of_dom_eq_rng hne
    -- Pick a point outside L and a line shear R₁ from L to another line through o ∈ L
    obtain ⟨o, hoL, x, hxL, hox⟩ := hL.exists_two_ne
    have hL_ne_univ : Prod.fst '' S ≠ Set.univ := by
      intro hu
      have h1 : rank (Prod.fst '' S) = 2 :=
        (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
      rw [hu] at h1
      have h3 := hAffSp.three_le_rank
      rw [h1] at h3; norm_num at h3
    obtain ⟨y, hyL⟩ : ∃ y : X, y ∉ Prod.fst '' S := by
      by_contra h; push Not at h; exact hL_ne_univ (Set.eq_univ_of_forall h)
    have hoy : o ≠ y := fun heq => hyL (heq ▸ hoL)
    have hL' : IsLine (line o y) := ⟨o, y, hoy, rfl⟩
    have hLL'_ne : Prod.fst '' S ≠ line o y := fun heq => hyL (heq ▸ refl_right o y)
    have hconc : Concurrent (Prod.fst '' S) (line o y) :=
      Concurrent.of_inter_nonempty_ne hL hL' hLL'_ne ⟨o, hoL, refl_left o y⟩
    have hxL' : x ∉ line o y := by
      intro hx'
      exact hLL'_ne (hL.eq_of_mem_two hL' hoL hxL (refl_left o y) hx' hox)
    obtain ⟨R₁, ⟨hR₁, hR₁_dom, hR₁_rng, _, _⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc ⟨hoL, refl_left o y⟩ hxL hxL'
        (refl_right o y) hyL
    refine ⟨R₁, relInv R₁, hR₁, hR₁.relInv hAffSp, hR₁_dom,
      (relInv_fst_image R₁).symm, (relInv_snd_image R₁).trans (hR₁_dom.trans hne), ?_⟩
    rw [hS_id, relComp_relInv_self (hR₁.1.isPartialInj hAffSp), hR₁_dom]

/-- Every element of `InLineAffMonoid` is a partial injection, a flat relation, and either
`idRel Set.univ` or has domain of rank at most `2`. -/
lemma inLineAffMonoid_props (hAffSp : IsAffineSpace X)
    {F : Set (X × X)} (hF : InLineAffMonoid F) :
    IsPartialInj F ∧ IsFlatRel F ∧ (F = idRel Set.univ ∨ rank (Prod.fst '' F) ≤ 2) := by
  induction hF with
  | id =>
    refine ⟨⟨fun _ _ _ h₁ h₂ => h₁.2.trans h₂.2.symm, fun _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2⟩,
      ⟨fun A hA => ?_, fun B hB => ?_⟩, Or.inl rfl⟩
    · convert hA using 1; ext y; simp [idRel]
    · convert hB using 1; ext x; simp [idRel]
  | of_lineProj hP =>
    obtain ⟨⟨d, hPd⟩, hdom, hrng⟩ := hP
    exact ⟨hPd.isPartialInj_of_isLine hAffSp hdom hrng,
      (hPd.isFlatRel_iff hAffSp).mpr ⟨isFlat_of_isLine hdom, isFlat_of_isLine hrng⟩,
      Or.inr ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le⟩
  | comp hF hG ihF ihG =>
    refine ⟨isPartialInj_relComp ihF.1 ihG.1, isFlatRel_relComp ihF.2.1 ihG.2.1, ?_⟩
    rcases ihG.2.2 with rfl | hGrk
    · rw [relComp_idRel_univ_right]; exact ihF.2.2
    · right
      refine (rank_mono ?_).trans hGrk
      rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩
      exact ⟨(x₀, y), hxy, rfl⟩

private def MatchChain : List (Set (X × X)) → Prop
  | [] | [_] => True
  | R₂ :: R₁ :: l => Prod.fst '' R₂ = Prod.snd '' R₁ ∧ MatchChain (R₁ :: l)

omit [Liner X] in
private lemma matchChain_append {l₁ l₂ : List (Set (X × X))}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ [])
    (hc₁ : MatchChain l₁) (hc₂ : MatchChain l₂)
    (hmid : Prod.fst '' (l₁.getLast h₁) = Prod.snd '' (l₂.head h₂)) :
    MatchChain (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a l₁' ih =>
    cases l₁' with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons b l₂' => exact ⟨hmid, hc₂⟩
    | cons c l₁'' =>
      exact ⟨hc₁.1, ih (List.cons_ne_nil c l₁'') hc₁.2 hmid⟩

/-- Helper: every element of `InLineAffMonoid` whose domain is a line can be written as a
nonempty composition of line shears with matching domains and ranges. -/
private lemma inLineAffMonoid_eq_comp_shears (hAffSp : IsAffineSpace X)
    {F : Set (X × X)} (hF : InLineAffMonoid F) (hdom : IsLine (Prod.fst '' F)) :
    ∃ (l : List (Set (X × X))) (hne : l ≠ []),
      (∀ R ∈ l, IsLineShear R) ∧
      MatchChain l ∧
      F = l.foldr relComp (idRel Set.univ) ∧
      Prod.fst '' F = Prod.fst '' (l.getLast hne) ∧
      Prod.snd '' F = Prod.snd '' (l.head hne) := by
  induction hF with
  | id =>
    exfalso
    have h1 : Prod.fst '' idRel (Set.univ : Set X) = Set.univ := by
      ext x; simp [idRel]
    rw [h1] at hdom
    have h2 : rank (Set.univ : Set X) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2
    have h3 := hAffSp.three_le_rank
    rw [h2] at h3; norm_num at h3
  | @of_lineProj P hP =>
    rcases hP.isLineShift_or_isLineShear hAffSp with hS | hR
    · obtain ⟨R₁, R₂, hR₁, hR₂, hdom₁, hmid, hrng₂, heq⟩ :=
        isLineShift_eq_comp_two_shears hAffSp hS
      refine ⟨[R₂, R₁], by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro R hR; simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl <;> assumption
      · exact ⟨hmid.symm, trivial⟩
      · simp [relComp_idRel_univ_right, heq]
      · simp [hdom₁]
      · simp [hrng₂]
    · refine ⟨[P], by simp, ?_, trivial, by simp [relComp_idRel_univ_right], by simp, by simp⟩
      intro R hmem; simp only [List.mem_singleton] at hmem; exact hmem ▸ hR
  | @comp F G hF hG ihF ihG =>
    obtain ⟨hFinj, hFflat, hFcase⟩ := inLineAffMonoid_props hAffSp hF
    obtain ⟨hGinj, hGflat, hGcase⟩ := inLineAffMonoid_props hAffSp hG
    rcases hGcase with rfl | hGrk
    · rw [relComp_idRel_univ_right] at hdom ⊢
      exact ihF hdom
    · have hsub_G : Prod.fst '' relComp F G ⊆ Prod.fst '' G := by
        rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
      have hGdom_flat : IsFlat (Prod.fst '' G) := by
        have := hGflat.2 Set.univ isFlat_univ
        convert this using 1; ext x; simp
      have hGdom_rk : rank (Prod.fst '' G) = 2 :=
        le_antisymm hGrk
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2 ▸ rank_mono hsub_G)
      have hGdom_line : IsLine (Prod.fst '' G) :=
        (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hGdom_flat, hGdom_rk⟩
      have hdom_eq : Prod.fst '' relComp F G = Prod.fst '' G :=
        isKRanked_two _ _ (isFlat_of_isLine hdom) hGdom_flat hsub_G
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.trans hGdom_rk.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]; simp)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2.le)
      obtain ⟨lG, hlG_ne, hlG_sh, hlG_ch, hG_eq, hG_fst, hG_snd⟩ := ihG hGdom_line
      rcases hFcase with rfl | hFrk
      · rw [relComp_idRel_univ_left]
        exact ⟨lG, hlG_ne, hlG_sh, hlG_ch, hG_eq, hG_fst, hG_snd⟩
      · have hsub_F : Prod.snd '' G ⊆ Prod.fst '' F := by
          rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
          have hx : x ∈ Prod.fst '' relComp F G := hdom_eq ▸ ⟨(x, y₀), hxy, rfl⟩
          obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
          have : y₁ = y₀ := hGinj.1 x₀ y₁ y₀ hxy₁ hxy
          exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
        have hGsnd_line : IsLine (Prod.snd '' G) :=
          hG_snd ▸ (hlG_sh _ (List.head_mem hlG_ne)).1.2.2
        have hFdom_flat : IsFlat (Prod.fst '' F) := by
          have := hFflat.2 Set.univ isFlat_univ
          convert this using 1; ext x; simp
        have hFdom_rk : rank (Prod.fst '' F) = 2 :=
          le_antisymm hFrk
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hGsnd_line).2 ▸ rank_mono hsub_F)
        have hFdom_line : IsLine (Prod.fst '' F) :=
          (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hFdom_flat, hFdom_rk⟩
        have hmid_eq : Prod.snd '' G = Prod.fst '' F :=
          isKRanked_two _ _ (isFlat_of_isLine hGsnd_line) hFdom_flat hsub_F
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hGsnd_line).2.trans hFdom_rk.symm)
            (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hGsnd_line).2]; simp)
            (((isLine_iff_isFlat_and_rank_eq_two _).mp hGsnd_line).2.le)
        obtain ⟨lF, hlF_ne, hlF_sh, hlF_ch, hF_eq, hF_fst, hF_snd⟩ := ihF hFdom_line
        have hne : lF ++ lG ≠ [] := List.append_ne_nil_of_left_ne_nil hlF_ne lG
        refine ⟨lF ++ lG, hne, ?_, ?_, ?_, ?_, ?_⟩
        · intro R hR
          rcases List.mem_append.mp hR with h | h
          · exact hlF_sh R h
          · exact hlG_sh R h
        · exact matchChain_append hlF_ne hlG_ne hlF_ch hlG_ch
            (by rw [← hF_fst, ← hG_snd, hmid_eq])
        · rw [List.foldr_append, ← hG_eq, hF_eq]
          clear hlF_sh hlF_ch hF_fst hF_snd hF_eq hlF_ne hne
          induction lF with
          | nil => simp [relComp_idRel_univ_left]
          | cons R lF' ih =>
            simp only [List.foldr_cons]
            rw [relComp_assoc, ih]
        · rw [(relComp_dom_rng_of_eq hmid_eq).1, hG_fst, List.getLast_append_of_ne_nil _ hlG_ne]
        · rw [(relComp_dom_rng_of_eq hmid_eq).2, hF_snd, List.head_append_of_ne_nil hlF_ne]

/-- **Corollary 15.1.2.** Let `A` be a line affinity in an affine space `X`. For every point
`o ∈ X`, there exist a line translation `T₀` and a nonempty list of pairs `(T_i, R_i)` of line
translations and line shears centered at `o` such that `A = relCompAlt T₀ l`. -/
theorem exists_lineAffinity_alt_decomp (hAffSp : IsAffineSpace X)
    {A : Set (X × X)} (hA : IsLineAffinity A) (o : X) :
    ∃ (T₀ : Set (X × X)) (l : List (Set (X × X) × Set (X × X))),
      l ≠ [] ∧ IsLineTranslation T₀ ∧
      (∀ p ∈ l, IsLineTranslation p.1 ∧ IsLineShear p.2 ∧ (o, o) ∈ p.2) ∧
      A = relCompAlt T₀ l := by
  obtain ⟨l, hne, hsh, hch, hA_eq, _, _⟩ :=
    inLineAffMonoid_eq_comp_shears hAffSp hA.2.2.2 hA.2.1
  suffices h : ∀ (m : List (Set (X × X))) (hm : m ≠ []),
      (∀ R ∈ m, IsLineShear R) →
      MatchChain m →
      ∃ (T₀ : Set (X × X)) (pairs : List (Set (X × X) × Set (X × X))) (hpne : pairs ≠ []),
        IsLineTranslation T₀ ∧
        (∀ p ∈ pairs, IsLineTranslation p.1 ∧ IsLineShear p.2 ∧ (o, o) ∈ p.2) ∧
        Prod.snd '' (pairs.head hpne).1 = Prod.snd '' (m.head hm) ∧
        m.foldr relComp (idRel Set.univ) = relCompAlt T₀ pairs by
    obtain ⟨T₀, pairs, hpne, hT₀, hpairs, _, heq⟩ := h l hne hsh hch
    exact ⟨T₀, pairs, hpne, hT₀, hpairs, hA_eq.trans heq⟩
  intro m
  induction m with
  | nil => intro hm; exact absurd rfl hm
  | cons R m' ih =>
    intro _ hsh' hch'
    have hR : IsLineShear R := hsh' R List.mem_cons_self
    obtain ⟨S, S', R', hS, hS', hR', hS_dom, hS_rng, hS'_dom, hS'_rng, hR_eq, hoR'⟩ :=
      exists_lineShear_conj_shifts hAffSp hR o
    cases m' with
    | nil =>
      refine ⟨S, [(S', R')], by simp, hS.isLineTranslation hAffSp, ?_, by simp [hS'_rng], ?_⟩
      · intro p hp; simp only [List.mem_singleton] at hp; rw [hp]
        exact ⟨hS'.isLineTranslation hAffSp, hR', hoR'⟩
      · simp [relComp_idRel_univ_right, relCompAlt, hR_eq]
    | cons R₁ m'' =>
      have hm'_ne : R₁ :: m'' ≠ [] := List.cons_ne_nil R₁ m''
      have hmid : Prod.fst '' R = Prod.snd '' R₁ := hch'.1
      obtain ⟨T₀, pairs, hpne, hT₀, hpairs, htop_snd, hfold⟩ :=
        ih hm'_ne (fun Q hQ => hsh' Q (List.mem_cons_of_mem R hQ)) hch'.2
      cases pairs with
      | nil => exact absurd rfl hpne
      | cons p rest =>
        obtain ⟨T_top, R_top⟩ := p
        have hp_mem := hpairs (T_top, R_top) List.mem_cons_self
        have hmid_ST : Prod.snd '' T_top = Prod.fst '' S := by
          simpa [hS_dom] using htop_snd.trans hmid.symm
        have hST_tra : IsLineTranslation (relComp S T_top) := by
          have hdom_rng := relComp_dom_rng_of_eq hmid_ST
          exact ⟨isPartialInj_relComp (hS.1.isPartialInj hAffSp) hp_mem.1.1,
            hdom_rng.1 ▸ hp_mem.1.2.1, hdom_rng.2 ▸ hS.1.2.2,
            InLineTraMonoid.comp (InLineTraMonoid.of_lineShift hS) hp_mem.1.2.2.2⟩
        refine ⟨T₀, (S', R') :: (relComp S T_top, R_top) :: rest, by simp, hT₀, ?_,
          by simp [hS'_rng], ?_⟩
        · intro q hq
          simp only [List.mem_cons] at hq
          rcases hq with rfl | rfl | hrest
          · exact ⟨hS'.isLineTranslation hAffSp, hR', hoR'⟩
          · exact ⟨hST_tra, hp_mem.2.1, hp_mem.2.2⟩
          · exact hpairs q (List.mem_cons_of_mem _ hrest)
        · simp only [List.foldr_cons, relCompAlt] at hfold ⊢
          rw [hfold, hR_eq, relComp_assoc, relComp_assoc, relComp_assoc]

end Liner
