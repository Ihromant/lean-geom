import LeanGeom.Liner.AffineClassifications.ShearCentral

/-!
# Combined Classifications of Affine Planes (§33.4–§33.5)

This file formalizes Sections 33.4 and 33.5 of Chapter 33:

- §33.4: Translation–shear classification of affine planes:
  - `translationShearRank`, `TSRankLe` (Def 33.4.1 & §33.4 partial order)
  - `translation_shear_cases` (Thm 33.4.2, exact 8 cases)
  - `coordinatized_tsRank_*` (Thm 33.4.4, all 6 coordinatization equivalences)
- §33.5: Translation–shear–central (INX) classification of affine planes:
  - `inxRank`, `INXRankLe` (Def 33.5.1 & §33.5 partial order)
  - `translation_shear_central_cases` (Thm 33.5.2, exact 13 cases)
  - `coordinatized_inxRank_*` (Thm 33.5.3, all 10 coordinatization equivalences)
  - `inxRank_ne_230_of_finite` (Prop 33.5.4, Artin–Zorn part; the `020`/`021`
    exclusions depend on the unformalized external Hering–Kantor theorem, Rem 33.4.3)
-/

namespace Liner

open scoped Cardinal

universe u

section Helpers

variable {X : Type u} [Liner X]

/-- Construct an affine base with given origin `o` and vertical axis `L` (`o ∈ L`). -/
lemma IsAffinePlane.exists_base_with_o_vertAxis (hAP : IsAffinePlane X) {L : Set X}
    (hL : IsLine L) {o : X} (ho : o ∈ L) :
    ∃ B : AffineBase X, B.o = o ∧ line B.o B.w = L := by
  obtain ⟨w, hwL, hwo⟩ := hL.exists_ne o
  obtain ⟨u, huL⟩ : ∃ u : X, u ∉ L := by
    by_contra hall
    push Not at hall
    have heq : L = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← heq]
      exact ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    rw [hAP.isPlaneLiner] at h2
    norm_num at h2
  have hline_ow : line o w = L := hL.line_eq ho hwL hwo.symm
  have htri : IsTriangle u o w := by
    have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
      rw [← flatHull_pair o w, flatHull_insert_flatHull]
    unfold IsTriangle
    rw [← rank_flatHull, h1]
    exact (isPlane_flatHull_insert (hline_ow ▸ hL) (hline_ow ▸ huL)).2
  exact ⟨⟨u, o, w, htri⟩, rfl, hline_ow⟩

/-- Construct an affine base with given vertical axis `L`. -/
lemma IsAffinePlane.exists_base_with_vertAxis (hAP : IsAffinePlane X) {L : Set X}
    (hL : IsLine L) :
    ∃ B : AffineBase X, line B.o B.w = L := by
  obtain ⟨o, ho, _, _, _⟩ := hL.exists_two_ne
  obtain ⟨B, _, hBL⟩ := hAP.exists_base_with_o_vertAxis hL ho
  exact ⟨B, hBL⟩

/-- Construct an affine base with given origin `o` and vertical direction `d`. -/
lemma IsAffinePlane.exists_base_with_o_vert_dir (hAP : IsAffinePlane X) (o : X)
    (d : Boundary X) :
    ∃ B : AffineBase X, B.o = o ∧ line B.o B.w ∈ d.1 := by
  obtain ⟨L, hLd, hoL⟩ := (d.isSpread.2 o).exists
  obtain ⟨B, hBo, hBL⟩ := hAP.exists_base_with_o_vertAxis (d.isSpread.1 L hLd) hoL
  exact ⟨B, hBo, hBL ▸ hLd⟩

/-- Every affine plane has at least one affine base. -/
lemma IsAffinePlane.exists_base (hAP : IsAffinePlane X) : Nonempty (AffineBase X) := by
  have h3 : (2 : Cardinal.{u}) < #X := hAP.two_lt_mk
  obtain ⟨a, _, b, _, hab⟩ := exists_pair_ne_of_two_le_mk
    (S := (Set.univ : Set X)) (by rw [Cardinal.mk_univ]; exact le_of_lt h3)
  obtain ⟨B, _⟩ := hAP.exists_base_with_vertAxis ⟨a, b, hab, rfl⟩
  exact ⟨B⟩

/-- Central points are invariant under automorphisms. -/
lemma IsCentralPoint.image {o : X} (ho : IsCentralPoint o) (Φ : LinerEquiv X X) :
    IsCentralPoint (Φ o) := by
  intro x hx y hcol hy
  have hx' : Φ.symm x ≠ o := fun h => hx (by rw [← h, Φ.apply_symm_apply])
  have hy' : Φ.symm y ≠ o := fun h => hy (by rw [← h, Φ.apply_symm_apply])
  have hcol' : Φ.symm y ∈ line o (Φ.symm x) := by
    have h1 := Φ.symm.mem_line_iff.mpr hcol
    have hΦo : Φ.symm (Φ o) = o := Φ.toEquiv.symm_apply_apply o
    rwa [hΦo] at h1
  obtain ⟨H, hH, hHo, hHxy⟩ := ho (Φ.symm x) hx' (Φ.symm y) hcol' hy'
  refine ⟨Φ * H * Φ⁻¹, ?_, ?_, ?_⟩
  · intro L hL
    have hL' : IsLine (Φ.symm '' L) := (Φ.symm.isLine_image_iff L).mpr hL
    have hpar' : IsParallel (H '' (Φ.symm '' L)) (Φ.symm '' L) := hH (Φ.symm '' L) hL'
    have hpar : IsParallel (Φ '' (H '' (Φ.symm '' L))) (Φ '' (Φ.symm '' L)) :=
      Φ.isParallel_image hpar'
    have h1 : Φ '' (H '' (Φ.symm '' L)) = (Φ * H * Φ⁻¹) '' L := by
      ext z
      constructor
      · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨u, hu, by rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply]⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨H (Φ.symm u), ⟨Φ.symm u, ⟨u, hu, rfl⟩, rfl⟩,
          by rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply]⟩
    have h2 : Φ '' (Φ.symm '' L) = L := by
      ext z
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have hΦu : Φ (Φ.symm u) = u := Φ.apply_symm_apply u
        rwa [hΦu]
      · intro hz
        exact ⟨Φ.symm z, ⟨z, hz, rfl⟩, Φ.apply_symm_apply z⟩
    rwa [h1, h2] at hpar
  · have hΦo : Φ.symm (Φ o) = o := Φ.toEquiv.symm_apply_apply o
    rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, hΦo, hHo]
  · have hΦy : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
    rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, hHxy, hΦy]

/-- If `d` is a direction of shear lines (`d.1 ⊆ shearTrace X`), then `d` is a translation
direction (`d ∈ translationTrace X`). -/
lemma mem_translationTrace_of_dir_subset_shearTrace (hAP : IsAffinePlane X) {d : Boundary X}
    (hd : d.1 ⊆ shearTrace X) : d ∈ translationTrace X := by
  obtain ⟨B, hBd⟩ := hAP.exists_base_with_vert_dir d
  have hV_sh : line B.o B.w ∈ shearTrace X := hd hBd
  have hV'_mem : line B.u (B.diunit hAP) ∈ d.1 := by
    have hp := B.isParallelogram_diunit hAP
    rw [← hAP.direction_eq_of_mem hBd]
    exact ⟨⟨B.u, B.diunit hAP, hp.isTriangle_abd.ne_ac, rfl⟩,
      isParallel_symm (by simpa [line_comm] using hp.2.2.1)⟩
  have hV'_sh : line B.u (B.diunit hAP) ∈ shearTrace X := hd hV'_mem
  have hVS : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr hV_sh
  have hcond5 : B.IsVertShear hAP ∧ ∀ y ∈ line B.o B.w, y ≠ B.o →
      ∃ A : LinerEquiv X X, A B.o = y ∧ line B.u (B.diunit hAP) ⊆ fixSet A := by
    refine ⟨hVS, fun y hy hyo => ?_⟩
    have hline_oy : line B.o y = line B.o B.w :=
      B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy hyo.symm
    have hdisj : line B.o y ∩ line B.u (B.diunit hAP) = ∅ := by
      rw [hline_oy]
      exact (B.isParallelogram_diunit hAP).inter_bc_ad
    exact hV'_sh.2 B.o y hdisj
  have hVTS : B.IsVertTranslation ∧ B.IsVertShear hAP :=
    ((B.isVertTranslation_and_isVertShear_tfae hAP).out 5 1).mp hcond5
  exact (B.isVertTranslation_iff_mem_translationTrace hAP).mp hVTS.1 |>
    fun h => by rwa [hAP.direction_eq_of_mem hBd] at h

/-- If `shearTrace X = allLines X`, then `translationTrace X = Set.univ`. -/
lemma translationTrace_eq_univ_of_shearTrace_eq_allLines (hAP : IsAffinePlane X)
    (hSh : shearTrace X = allLines X) : translationTrace X = Set.univ := by
  ext d
  simp only [Set.mem_univ, iff_true]
  exact mem_translationTrace_of_dir_subset_shearTrace hAP (fun L hL => by
    rw [hSh]; exact d.isSpread.1 L hL)

/-- If `L ∈ shearTrace X` and `d ∈ translationTrace X` with `L ∉ d.1`, then every line
parallel to `L` is also a shear line (so `(hAP.direction hL.1).1 ⊆ shearTrace X`). -/
lemma dir_subset_shearTrace_of_mem_translationTrace (hAP : IsAffinePlane X)
    {L : Set X} (hL : L ∈ shearTrace X) {d : Boundary X} (hd : d ∈ translationTrace X)
    (hL_not : L ∉ d.1) : (hAP.direction hL.1).1 ⊆ shearTrace X := by
  intro M hM
  have hML : IsLine M := hM.1
  obtain ⟨a, a', _, hLa⟩ := hL.1
  have haL : a ∈ L := hLa ▸ refl_left a a'
  obtain ⟨D, hD_mem, haD⟩ := (d.isSpread.2 a).exists
  have hD_line : IsLine D := d.isSpread.1 D hD_mem
  have hnot_par_MD : ¬ IsParallel M D := by
    intro hparMD
    have hparLD : IsParallel L D :=
      hAP.isParallel_trans hL.1 hML hD_line (isParallel_symm hM.2) hparMD
    exact hL_not (by rw [← hAP.direction_eq_of_mem hD_mem]; exact ⟨hL.1, hparLD⟩)
  obtain ⟨b, hbM, hbD⟩ := (hAP.existsUnique_inter_of_not_isParallel hML hD_line hnot_par_MD).exists
  by_cases hab : a = b
  · have hM_eq : M = L :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hML) (isFlat_of_isLine hL.1)
        ⟨a, hab ▸ hbM, haL⟩).mp hM.2
    exact hM_eq ▸ hL
  · have hline_ab : line a b = D := hD_line.line_eq haD hbD hab
    have hab_mem : line a b ∈ d.1 := hline_ab ▸ hD_mem
    obtain ⟨T, hT, hTab⟩ := hd a b hab_mem
    have hTL_sh : T '' L ∈ shearTrace X := hL.image T
    have hTL_par : IsParallel (T '' L) L := hT.1 L hL.1
    have hTL_par_M : IsParallel (T '' L) M :=
      hAP.isParallel_trans ((T.isLine_image_iff L).mpr hL.1) hL.1 hML hTL_par (isParallel_symm hM.2)
    have hb_TL : b ∈ T '' L := ⟨a, haL, hTab⟩
    have hTL_eq : T '' L = M :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine ((T.isLine_image_iff L).mpr hL.1))
        (isFlat_of_isLine hML) ⟨b, hb_TL, hbM⟩).mp hTL_par_M
    exact hTL_eq ▸ hTL_sh

/-- If `d ∈ translationTrace X` and some `L ∈ d.1` is a shear line, then `d.1 ⊆ shearTrace X`
(Theorem 32.4.7). -/
lemma dir_subset_shearTrace_of_mem_translationTrace_of_mem_dir (hAP : IsAffinePlane X)
    {d : Boundary X} (hd : d ∈ translationTrace X) {L : Set X} (hLd : L ∈ d.1)
    (hL : L ∈ shearTrace X) : d.1 ⊆ shearTrace X := by
  obtain ⟨B, hBL⟩ := hAP.exists_base_with_vertAxis hL.1
  have hVS : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr (hBL.symm ▸ hL)
  have hdir : hAP.direction B.isLine_vertAxis = d := hAP.direction_eq_of_mem (hBL.symm ▸ hLd)
  have hVT : B.IsVertTranslation :=
    (B.isVertTranslation_iff_mem_translationTrace hAP).mpr (hdir ▸ hd)
  have hcond4 := ((B.isVertTranslation_and_isVertShear_tfae hAP).out 1 4).mp (And.intro hVT hVS)
  intro M hMd
  have hML : IsLine M := d.isSpread.1 M hMd
  have hpar : IsParallel M (line B.o B.w) := by
    rw [← hAP.direction_eq_iff hML B.isLine_vertAxis, hAP.direction_eq_of_mem hMd, hdir]
  refine ⟨hML, fun x y hdisj => ?_⟩
  have hxM : x ∉ M := fun hx => not_mem_of_inter_eq_empty hdisj (refl_left x y) hx
  have hyM : y ∉ M := fun hy => not_mem_of_inter_eq_empty hdisj (refl_right x y) hy
  obtain ⟨A, _, hAxy, hMfix⟩ := hcond4 M hML hpar x y hxM hyM hdisj
  exact ⟨A, hAxy, hMfix⟩

/-- If `shearTrace X = linePencil p`, then `translationTrace X = ∅`. -/
lemma translationTrace_eq_empty_of_shearTrace_eq_linePencil (hAP : IsAffinePlane X) {p : X}
    (hp : shearTrace X = linePencil p) : translationTrace X = ∅ := by
  by_contra hne
  obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨D, hD_mem, hpD⟩ := (d.isSpread.2 p).exists
  have hD_line : IsLine D := d.isSpread.1 D hD_mem
  obtain ⟨q, hqD, hqp⟩ := hD_line.exists_ne p
  have hline_pq : line p q = D := hD_line.line_eq hpD hqD hqp.symm
  obtain ⟨T, hT, hTpq⟩ := hd p q (hline_pq ▸ hD_mem)
  obtain ⟨L, hL_pencil, hL_not_D⟩ : ∃ L ∈ linePencil p, L ≠ D := by
    obtain ⟨r, hr⟩ : ∃ r : X, r ∉ D := by
      by_contra hall
      push Not at hall
      have heq : D = Set.univ := Set.eq_univ_iff_forall.mpr hall
      have h2 : rank (Set.univ : Set X) = 2 := by
        rw [← heq]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hD_line).2
      rw [hAP.isPlaneLiner] at h2
      norm_num at h2
    have hrp : r ≠ p := fun h => hr (h ▸ hpD)
    exact ⟨line p r, ⟨⟨p, r, hrp.symm, rfl⟩, refl_left p r⟩,
      fun h => hr (h ▸ refl_right p r)⟩
  have hL_sh : L ∈ shearTrace X := hp ▸ hL_pencil
  have hTL_sh : T '' L ∈ shearTrace X := hL_sh.image T
  rw [hp] at hTL_sh
  have hp_TL : p ∈ T '' L := hTL_sh.2
  have hq_TL : q ∈ T '' L := ⟨p, hL_pencil.2, hTpq⟩
  have hTL_eq_D : T '' L = D :=
    (T.isLine_image_iff L).mpr hL_pencil.1 |>.eq_of_mem_two hD_line hp_TL hq_TL hpD hqD hqp.symm
  have hT_D : T '' D = D :=
    (isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine ((T.isLine_image_iff D).mpr hD_line))
      (isFlat_of_isLine hD_line)
      ⟨q, ⟨p, hpD, hTpq⟩, hqD⟩).mp (hT.1 D hD_line)
  exact hL_not_D (Set.image_injective.mpr (fun _ _ h => T.toEquiv.injective h)
    (hTL_eq_D.trans hT_D.symm))

/-! ### Ternar property transport along `TernarEquiv` -/

lemma ternarEquiv_isLinear {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsLinear) : M.IsLinear := by
  intro x a b
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  constructor
  · apply e.toEquiv.injective
    rw [heT, (h (e x) (e a) (e b)).1]
    simp only [Ternar.plus, Ternar.dot, heT, e.map_zero, e.map_one]
  · apply e.toEquiv.injective
    rw [heT, (h (e x) (e a) (e b)).2]
    simp only [Ternar.puls, Ternar.dot, heT, e.map_zero, e.map_one]

lemma ternarEquiv_isAssocPlus {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsAssocPlus) : M.IsAssocPlus := by
  intro x y z
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  apply e.toEquiv.injective
  change e (M.plus (M.plus x y) z) = e (M.plus x (M.plus y z))
  simp only [Ternar.plus, heT, e.map_one]
  exact h (e x) (e y) (e z)

lemma ternarEquiv_isAssocDot {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsAssocDot) : M.IsAssocDot := by
  intro x y z
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  apply e.toEquiv.injective
  change e (M.dot (M.dot x y) z) = e (M.dot x (M.dot y z))
  simp only [Ternar.dot, heT, e.map_zero]
  exact h (e x) (e y) (e z)

lemma ternarEquiv_isLeftDistrib {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsLeftDistrib) : M.IsLeftDistrib := by
  intro a x y
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  apply e.toEquiv.injective
  change e (M.dot a (M.plus x y)) = e (M.plus (M.dot a x) (M.dot a y))
  simp only [Ternar.dot, Ternar.plus, heT, e.map_zero, e.map_one]
  exact h (e a) (e x) (e y)

lemma ternarEquiv_isRightDistrib {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsRightDistrib) : M.IsRightDistrib := by
  intro x y b
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  apply e.toEquiv.injective
  change e (M.dot (M.plus x y) b) = e (M.plus (M.dot x b) (M.dot y b))
  simp only [Ternar.dot, Ternar.plus, heT, e.map_zero, e.map_one]
  exact h (e x) (e y) (e b)

private lemma ternarEquiv_isAltDot {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsAltDot) : M.IsAltDot := by
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  constructor
  · intro x y
    apply e.toEquiv.injective
    change e (M.dot (M.dot x x) y) = e (M.dot x (M.dot x y))
    simp only [Ternar.dot, heT, e.map_zero]
    exact h.1 (e x) (e y)
  · intro x y
    apply e.toEquiv.injective
    change e (M.dot x (M.dot y y)) = e (M.dot (M.dot x y) y)
    simp only [Ternar.dot, heT, e.map_zero]
    exact h.2 (e x) (e y)

private lemma ternarEquiv_isVertShear {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsVertShear) : M.IsVertShear := by
  intro x a b c
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  apply e.toEquiv.injective
  simp only [heT, e.map_one]
  exact h (e x) (e a) (e b) (e c)

private lemma ternarEquiv_isHomocentral {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsHomocentral) : M.IsHomocentral := by
  intro x a b c
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  apply e.toEquiv.injective
  simp only [Ternar.dot, heT, e.map_zero]
  exact h (e x) (e a) (e b) (e c)

end Helpers

/-! ### §33.4 The translation–shear classification of affine planes -/

section TranslationShearClassification

variable {X : Type u} [Liner X]

/-- Definition 33.4.1: The translation–shear rank `(‖I_X‖, ‖N_X‖)` of an affine plane `X`. -/
noncomputable def translationShearRank (X : Type u) [Liner X] : ℕ × ℕ :=
  (translationRank X, shearRank X)

/-- Partial order on translation–shear ranks (§33.4):
`(i, n) ≤ (j, k) ↔ i ≤ j ∧ n ≤ k ∧ ¬(i = 0 ∧ 0 < j ∧ n = 2 ∧ k = 2)`. -/
def TSRankLe (a b : ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ ¬(a.1 = 0 ∧ 0 < b.1 ∧ a.2 = 2 ∧ b.2 = 2)

/-- Theorem 33.4.2 (Translation–shear classification): For every affine plane `X`,
exactly one of the following 8 cases holds:
(1) `00`: `I_X = ∅`, `N_X = ∅`;
(2) `01`: `I_X = ∅`, `N_X = {L}`;
(3) `02`: `I_X = ∅`, `N_X = linePencil p`;
(4) `10`: `I_X = {d}`, `N_X = ∅`;
(5) `12`: `I_X = {d}`, `N_X = d`;
(6) `20`: `I_X = ∂X`, `N_X = ∅`;
(7) `22`: `I_X = ∂X`, `N_X = d`;
(8) `23`: `I_X = ∂X`, `N_X = allLines X`. -/
theorem translation_shear_cases (hAP : IsAffinePlane X) :
    (translationShearRank X = (0, 0) ∧ translationTrace X = ∅ ∧ shearTrace X = ∅) ∨
    (translationShearRank X = (0, 1) ∧ translationTrace X = ∅ ∧
      ∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∨
    (translationShearRank X = (0, 2) ∧ translationTrace X = ∅ ∧
      ∃ p : X, shearTrace X = linePencil p) ∨
    (translationShearRank X = (1, 0) ∧
      ∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = ∅) ∨
    (translationShearRank X = (1, 2) ∧
      ∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = d.1) ∨
    (translationShearRank X = (2, 0) ∧
      translationTrace X = Set.univ ∧ shearTrace X = ∅) ∨
    (translationShearRank X = (2, 2) ∧
      translationTrace X = Set.univ ∧ ∃ d : Boundary X, shearTrace X = d.1) ∨
    (translationShearRank X = (2, 3) ∧
      translationTrace X = Set.univ ∧ shearTrace X = allLines X) := by
  rcases translationTrace_cases hAP with ⟨hrT0, hT0⟩ | ⟨hrT1, d, hT1⟩ | ⟨hrT2, hT2⟩
  · rcases shearTrace_cases hAP with
      ⟨hrS0, hS0⟩ | ⟨hrS1, L, hL, hS1⟩ | ⟨hrS2, p, hSp⟩ | ⟨_, d, hSd⟩ | ⟨_, hSa⟩
    · exact Or.inl ⟨Prod.ext hrT0 hrS0, hT0, hS0⟩
    · exact Or.inr (Or.inl ⟨Prod.ext hrT0 hrS1, hT0, L, hL, hS1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Prod.ext hrT0 hrS2, hT0, p, hSp⟩))
    · exfalso
      have hd : d ∈ translationTrace X :=
        mem_translationTrace_of_dir_subset_shearTrace hAP (hSd ▸ Set.Subset.rfl)
      rw [hT0] at hd
      exact hd
    · exfalso
      have hu := translationTrace_eq_univ_of_shearTrace_eq_allLines hAP hSa
      rw [hT0] at hu
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : hAP.direction B.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hu ▸ Set.mem_univ _
      exact hmem
  · rcases shearTrace_cases hAP with
      ⟨hrS0, hS0⟩ | ⟨_, L, hL, hS1⟩ | ⟨_, p, hSp⟩ | ⟨hrS2, d', hSd'⟩ | ⟨_, hSa⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext hrT1 hrS0, d, hT1, hS0⟩)))
    · exfalso
      have hd_mem : d ∈ translationTrace X := hT1 ▸ Set.mem_singleton d
      have hL_sh : L ∈ shearTrace X := hS1 ▸ Set.mem_singleton L
      have hLd : L ∈ d.1 := by
        by_contra hnot
        have hsub : (hAP.direction hL).1 ⊆ shearTrace X :=
          dir_subset_shearTrace_of_mem_translationTrace hAP hL_sh hd_mem hnot
        have hdL : hAP.direction hL ∈ translationTrace X :=
          mem_translationTrace_of_dir_subset_shearTrace hAP hsub
        rw [hT1, Set.mem_singleton_iff] at hdL
        exact hnot (hdL ▸ ⟨hL, isParallel_refl L⟩)
      have hsub : d.1 ⊆ shearTrace X :=
        dir_subset_shearTrace_of_mem_translationTrace_of_mem_dir hAP hd_mem hLd hL_sh
      obtain ⟨B, hBL⟩ := hAP.exists_base_with_vertAxis hL
      have hV'_mem : B.vertLine hAP B.u ∈ d.1 := by
        rw [← hAP.direction_eq_of_mem hLd]
        exact ⟨(B.vertLine_spec hAP B.u).1, hBL ▸ (B.vertLine_spec hAP B.u).2.2⟩
      have hV'_sh : B.vertLine hAP B.u ∈ shearTrace X := hsub hV'_mem
      rw [hS1, Set.mem_singleton_iff] at hV'_sh
      exact B.isTriangle.not_mem_line_bc
        ((hBL.trans hV'_sh.symm) ▸ (B.vertLine_spec hAP B.u).2.1)
    · exfalso
      have hT0 := translationTrace_eq_empty_of_shearTrace_eq_linePencil hAP hSp
      rw [hT1] at hT0
      exact Set.singleton_ne_empty d hT0
    · have hd'eq : d' = d := by
        have hd'_mem : d' ∈ translationTrace X :=
          mem_translationTrace_of_dir_subset_shearTrace hAP (hSd' ▸ Set.Subset.rfl)
        rwa [hT1, Set.mem_singleton_iff] at hd'_mem
      subst hd'eq
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext hrT1 hrS2, d', hT1, hSd'⟩))))
    · exfalso
      have hu := translationTrace_eq_univ_of_shearTrace_eq_allLines hAP hSa
      obtain ⟨B, hBd⟩ := hAP.exists_base_with_vert_dir d
      have hd_h : hAP.direction B.isLine_horizAxis ∈ translationTrace X := hu ▸ Set.mem_univ _
      rw [hT1, Set.mem_singleton_iff] at hd_h
      have hpar : IsParallel (line B.o B.u) (line B.o B.w) := by
        have h1 : line B.o B.u ∈ d.1 := hd_h ▸ ⟨B.isLine_horizAxis, isParallel_refl _⟩
        rw [← hAP.direction_eq_of_mem hBd] at h1
        exact h1.2
      exact B.not_isParallel_horizAxis_vertAxis hpar
  · rcases shearTrace_cases hAP with
      ⟨hrS0, hS0⟩ | ⟨_, L, hL, hS1⟩ | ⟨_, p, hSp⟩ | ⟨hrS2, d, hSd⟩ | ⟨hrS3, hSa⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Prod.ext hrT2 hrS0, hT2, hS0⟩)))))
    · exfalso
      have hsub : (hAP.direction hL).1 ⊆ shearTrace X :=
        dir_subset_shearTrace_of_mem_translationTrace_of_mem_dir hAP
          (hT2 ▸ Set.mem_univ _) (hAP.mem_direction_self hL) (hS1 ▸ Set.mem_singleton L)
      obtain ⟨B, hBL⟩ := hAP.exists_base_with_vertAxis hL
      have hV'_sh : B.vertLine hAP B.u ∈ shearTrace X :=
        hsub ⟨(B.vertLine_spec hAP B.u).1, hBL ▸ (B.vertLine_spec hAP B.u).2.2⟩
      rw [hS1, Set.mem_singleton_iff] at hV'_sh
      exact B.isTriangle.not_mem_line_bc
        ((hBL.trans hV'_sh.symm) ▸ (B.vertLine_spec hAP B.u).2.1)
    · exfalso
      have hT0 := translationTrace_eq_empty_of_shearTrace_eq_linePencil hAP hSp
      rw [hT2] at hT0
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : hAP.direction B.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hT0 ▸ Set.mem_univ _
      exact hmem
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨Prod.ext hrT2 hrS2, hT2, d, hSd⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨Prod.ext hrT2 hrS3, hT2, hSa⟩))))))

/-- Theorem 33.4.4 (01): `X` is coordinatized by a vertical-shear ternar iff
`(0, 1) ≤ translationShearRank X`. -/
theorem coordinatized_tsRank_01_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsVertShear ∧ IsCoordinatizedBy hAP M) ↔
    TSRankLe (0, 1) (translationShearRank X) := by
  constructor
  · rintro ⟨R, M, hVS, B, ⟨e⟩⟩
    have hVSB : B.IsVertShear hAP :=
      (B.isVertShear_iff_ternar hAP).mpr (ternarEquiv_isVertShear e hVS)
    have hmem : line B.o B.w ∈ shearTrace X := (B.isVertShear_iff_mem_shearTrace hAP).mp hVSB
    have hne : shearTrace X ≠ ∅ := Set.Nonempty.ne_empty ⟨_, hmem⟩
    have h1 : 1 ≤ shearRank X := by
      have h0 : shearRank X ≠ 0 := fun h => hne ((lineFamilyRank_eq_zero_iff _).mp h)
      omega
    exact ⟨Nat.zero_le _, h1, by simp⟩
  · intro hle
    have hne : shearTrace X ≠ ∅ := by
      intro h0
      have hr0 : shearRank X = 0 := (lineFamilyRank_eq_zero_iff _).mpr h0
      have h1 : 1 ≤ shearRank X := hle.2.1
      omega
    obtain ⟨L, hL⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨B, hBL⟩ := hAP.exists_base_with_vertAxis hL.1
    have hVSB : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr (hBL.symm ▸ hL)
    exact ⟨B.diag hAP, B.toTernar hAP, (B.isVertShear_iff_ternar hAP).mp hVSB,
      B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.4.4 (10): `X` is coordinatized by a linear associative-plus ternar iff
`(1, 0) ≤ translationShearRank X`. -/
theorem coordinatized_tsRank_10_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    TSRankLe (1, 0) (translationShearRank X) := by
  rw [coordinatized_linear_assocPlus_iff hAP]
  exact ⟨fun h => ⟨h, Nat.zero_le _, by simp⟩, fun h => h.1⟩

/-- Theorem 33.4.4 (12): `X` is coordinatized by a linear left-distributive associative-plus
ternar iff `(1, 2) ≤ translationShearRank X`. -/
theorem coordinatized_tsRank_12_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    TSRankLe (1, 2) (translationShearRank X) := by
  constructor
  · rintro ⟨R, M, hLin, hLD, hAP_M, B, ⟨e⟩⟩
    have hVTS : B.IsVertTranslation ∧ B.IsVertShear hAP :=
      ((B.isVertTranslation_and_isVertShear_tfae hAP).out 3 1).mp
        (And.intro (ternarEquiv_isLinear e hLin)
          (And.intro (ternarEquiv_isLeftDistrib e hLD) (ternarEquiv_isAssocPlus e hAP_M)))
    have hd : hAP.direction B.isLine_vertAxis ∈ translationTrace X :=
      (B.isVertTranslation_iff_mem_translationTrace hAP).mp hVTS.1
    have hL : line B.o B.w ∈ shearTrace X :=
      (B.isVertShear_iff_mem_shearTrace hAP).mp hVTS.2
    rcases translation_shear_cases hAP with
      ⟨_, hT0, _⟩ | ⟨_, hT0, _⟩ | ⟨_, hT0, _⟩ | ⟨_, _, _, hS0⟩ |
      ⟨hr, _⟩ | ⟨_, _, hS0⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
    · rw [hT0] at hd; exact hd.elim
    · rw [hT0] at hd; exact hd.elim
    · rw [hT0] at hd; exact hd.elim
    · rw [hS0] at hL; exact hL.elim
    · rw [hr]; exact ⟨by omega, by omega, by simp⟩
    · rw [hS0] at hL; exact hL.elim
    · rw [hr]; exact ⟨by omega, by omega, by simp⟩
    · rw [hr]; exact ⟨by omega, by omega, by simp⟩
  · intro hle
    have hex : ∃ d : Boundary X, d ∈ translationTrace X ∧ d.1 ⊆ shearTrace X := by
      rcases translation_shear_cases hAP with
        ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
        ⟨_, d, hT, hS⟩ | ⟨hr, _⟩ | ⟨_, hT, d, hS⟩ | ⟨_, hT, hS⟩
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.2.1 (by omega)
      · exact ⟨d, hT ▸ Set.mem_singleton d, hS ▸ Set.Subset.rfl⟩
      · rw [hr] at hle; exact absurd hle.2.1 (by omega)
      · exact ⟨d, hT ▸ Set.mem_univ d, hS ▸ Set.Subset.rfl⟩
      · obtain ⟨B⟩ := hAP.exists_base
        refine ⟨hAP.direction B.isLine_vertAxis, hT ▸ Set.mem_univ _, fun L hL => ?_⟩
        rw [hS]; exact hL.1
    obtain ⟨d, hd, hsub⟩ := hex
    obtain ⟨B, hBd⟩ := hAP.exists_base_with_vert_dir d
    have hdir : hAP.direction B.isLine_vertAxis = d := hAP.direction_eq_of_mem hBd
    have hVT : B.IsVertTranslation :=
      (B.isVertTranslation_iff_mem_translationTrace hAP).mpr (hdir ▸ hd)
    have hVS : B.IsVertShear hAP :=
      (B.isVertShear_iff_mem_shearTrace hAP).mpr (hsub hBd)
    obtain ⟨hLin, hLD, hAP_M⟩ :=
      ((B.isVertTranslation_and_isVertShear_tfae hAP).out 1 3).mp (And.intro hVT hVS)
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hLD, hAP_M, B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.4.4 (20): `X` is coordinatized by a linear right-distributive associative-plus
ternar iff `(2, 0) ≤ translationShearRank X`. -/
theorem coordinatized_tsRank_20_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    TSRankLe (2, 0) (translationShearRank X) := by
  rw [coordinatized_linear_rightDistrib_assocPlus_iff hAP]
  constructor
  · intro h2
    exact ⟨by change 2 ≤ translationRank X; omega, Nat.zero_le _, by simp⟩
  · intro hle
    rcases translationTrace_cases hAP with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · have : 2 ≤ translationRank X := hle.1; omega
    · have : 2 ≤ translationRank X := hle.1; omega
    · exact h2

/-- Theorem 33.4.4 (22): `X` is coordinatized by a linear distributive associative-plus ternar
iff `(2, 2) ≤ translationShearRank X`. -/
theorem coordinatized_tsRank_22_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    TSRankLe (2, 2) (translationShearRank X) := by
  constructor
  · rintro ⟨R, M, hLin, hD, hAP_M, B, ⟨e⟩⟩
    have hTrVS : IsTranslationLiner X ∧ B.IsVertShear hAP :=
      ((B.isTranslation_and_isVertShear_tfae hAP).out 3 4).mp
        (And.intro (ternarEquiv_isLinear e hLin)
          (And.intro (And.intro (ternarEquiv_isLeftDistrib e hD.1)
            (ternarEquiv_isRightDistrib e hD.2)) (ternarEquiv_isAssocPlus e hAP_M)))
    have hL : line B.o B.w ∈ shearTrace X :=
      (B.isVertShear_iff_mem_shearTrace hAP).mp hTrVS.2
    have hTr : translationTrace X = Set.univ :=
      (isTranslationLiner_iff_translationTrace_eq_univ hAP).mp hTrVS.1
    rcases translation_shear_cases hAP with
      ⟨_, hT0, _⟩ | ⟨_, hT0, _⟩ | ⟨_, hT0, _⟩ | ⟨_, _, _, hS0⟩ |
      ⟨hr, d, hT1, _⟩ | ⟨_, _, hS0⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
    · exfalso
      obtain ⟨B'⟩ := hAP.exists_base
      have hmem : hAP.direction B'.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hT0 ▸ hTr ▸ Set.mem_univ _
      exact hmem
    · exfalso
      obtain ⟨B'⟩ := hAP.exists_base
      have hmem : hAP.direction B'.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hT0 ▸ hTr ▸ Set.mem_univ _
      exact hmem
    · exfalso
      obtain ⟨B'⟩ := hAP.exists_base
      have hmem : hAP.direction B'.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hT0 ▸ hTr ▸ Set.mem_univ _
      exact hmem
    · rw [hS0] at hL; exact hL.elim
    · exfalso
      have hr2 : translationRank X = 2 := by
        obtain ⟨B'⟩ := hAP.exists_base
        have hne : hAP.direction B'.isLine_horizAxis ≠ hAP.direction B'.isLine_vertAxis :=
          fun heq => B'.not_isParallel_horizAxis_vertAxis
            ((hAP.direction_eq_iff B'.isLine_horizAxis B'.isLine_vertAxis).mp heq)
        exact (dirFamilyRank_eq_two_iff _).mpr
          ⟨_, hTr ▸ Set.mem_univ _, _, hTr ▸ Set.mem_univ _, hne⟩
      have hr1 : translationRank X = 1 := congrArg Prod.fst hr
      omega
    · rw [hS0] at hL; exact hL.elim
    · rw [hr]; exact ⟨by omega, by omega, by simp⟩
    · rw [hr]; exact ⟨by omega, by omega, by simp⟩
  · intro hle
    have hTr_sh : translationTrace X = Set.univ ∧ (shearTrace X).Nonempty := by
      rcases translation_shear_cases hAP with
        ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
        ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, hT, d, hS⟩ | ⟨_, hT, hS⟩
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.1 (by omega)
      · rw [hr] at hle; exact absurd hle.2.1 (by omega)
      · obtain ⟨B, hBd⟩ := hAP.exists_base_with_vert_dir d
        exact ⟨hT, line B.o B.w, hS ▸ hBd⟩
      · obtain ⟨B⟩ := hAP.exists_base
        exact ⟨hT, line B.o B.w, hS ▸ B.isLine_vertAxis⟩
    obtain ⟨hTu, L, hL⟩ := hTr_sh
    obtain ⟨B, hBL⟩ := hAP.exists_base_with_vertAxis hL.1
    have hTr : IsTranslationLiner X :=
      (isTranslationLiner_iff_translationTrace_eq_univ hAP).mpr hTu
    have hVS : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr (hBL.symm ▸ hL)
    obtain ⟨hLin, hD, hAP_M⟩ :=
      ((B.isTranslation_and_isVertShear_tfae hAP).out 4 3).mp (And.intro hTr hVS)
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hD, hAP_M, B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.4.4 (23): `X` is coordinatized by a linear distributive alternative-dot
associative-plus ternar iff `translationShearRank X = (2, 3)`. -/
theorem coordinatized_tsRank_23_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot ∧ IsCoordinatizedBy hAP M) ↔
    translationShearRank X = (2, 3) := by
  constructor
  · rintro ⟨R, M, hLin, hD, hAP_M, hAlt, B, ⟨e⟩⟩
    have hSh : IsShearLiner X :=
      ((B.isShearLiner_tfae hAP).out 1 4).mp
        (And.intro (ternarEquiv_isLinear e hLin)
          (And.intro (And.intro (ternarEquiv_isLeftDistrib e hD.1)
            (ternarEquiv_isRightDistrib e hD.2))
            (And.intro (ternarEquiv_isAssocPlus e hAP_M) (ternarEquiv_isAltDot e hAlt))))
    have hSa : shearTrace X = allLines X := (isShearLiner_iff_shearTrace_eq_allLines hAP).mp hSh
    have hr3 : shearRank X = 3 := by
      rcases shearTrace_cases hAP with
        ⟨_, hS0⟩ | ⟨_, L, _, hS1⟩ | ⟨_, p, hSp⟩ | ⟨_, d, hSd⟩ | ⟨hr, _⟩
      · exfalso
        obtain ⟨B'⟩ := hAP.exists_base
        have hmem : line B'.o B'.w ∈ (∅ : Set (Set X)) := hS0 ▸ hSa ▸ B'.isLine_vertAxis
        exact hmem
      · exfalso
        obtain ⟨B'⟩ := hAP.exists_base
        have h1 : line B'.o B'.u = L := by
          have : line B'.o B'.u ∈ shearTrace X := hSa ▸ B'.isLine_horizAxis
          rwa [hS1, Set.mem_singleton_iff] at this
        have h2 : line B'.o B'.w = L := by
          have : line B'.o B'.w ∈ shearTrace X := hSa ▸ B'.isLine_vertAxis
          rwa [hS1, Set.mem_singleton_iff] at this
        exact B'.horizAxis_ne_vertAxis (h1.trans h2.symm)
      · exfalso
        obtain ⟨B'⟩ := hAP.exists_base
        have h1 : p ∈ line B'.o B'.u := by
          have : line B'.o B'.u ∈ linePencil p := by rw [← hSp, hSa]; exact B'.isLine_horizAxis
          exact this.2
        have h2 : p ∈ line B'.o B'.w := by
          have : line B'.o B'.w ∈ linePencil p := by rw [← hSp, hSa]; exact B'.isLine_vertAxis
          exact this.2
        have h3 : p ∈ line B'.u B'.w := by
          have : line B'.u B'.w ∈ linePencil p := by
            rw [← hSp, hSa]; exact ⟨B'.u, B'.w, B'.isTriangle.ne_ac, rfl⟩
          exact this.2
        have hpo : p = B'.o :=
          (hAP.existsUnique_inter_of_not_isParallel B'.isLine_horizAxis B'.isLine_vertAxis
            B'.not_isParallel_horizAxis_vertAxis).unique ⟨h1, h2⟩
            ⟨refl_left B'.o B'.u, refl_left B'.o B'.w⟩
        exact B'.isTriangle.not_mem_line_ac (hpo ▸ h3)
      · exfalso
        obtain ⟨B'⟩ := hAP.exists_base
        have h1 : line B'.o B'.u ∈ d.1 := hSd ▸ hSa ▸ B'.isLine_horizAxis
        have h2 : line B'.o B'.w ∈ d.1 := hSd ▸ hSa ▸ B'.isLine_vertAxis
        exact B'.not_isParallel_horizAxis_vertAxis
          ((hAP.direction_eq_iff B'.isLine_horizAxis B'.isLine_vertAxis).mp
            ((hAP.direction_eq_of_mem h1).trans (hAP.direction_eq_of_mem h2).symm))
      · exact hr
    rcases translation_shear_cases hAP with
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
    · have : shearRank X = 0 := congrArg Prod.snd hr; omega
    · have : shearRank X = 1 := congrArg Prod.snd hr; omega
    · have : shearRank X = 2 := congrArg Prod.snd hr; omega
    · have : shearRank X = 0 := congrArg Prod.snd hr; omega
    · have : shearRank X = 2 := congrArg Prod.snd hr; omega
    · have : shearRank X = 0 := congrArg Prod.snd hr; omega
    · have : shearRank X = 2 := congrArg Prod.snd hr; omega
    · exact hr
  · intro hr23
    have hSa : shearTrace X = allLines X := by
      rcases translation_shear_cases hAP with
        ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
        ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, hSa⟩
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · rw [hr] at hr23; exact absurd hr23 (by decide)
      · exact hSa
    have hSh : IsShearLiner X := (isShearLiner_iff_shearTrace_eq_allLines hAP).mpr hSa
    obtain ⟨B⟩ := hAP.exists_base
    obtain ⟨hLin, hD, hAP_M, hAlt⟩ := ((B.isShearLiner_tfae hAP).out 4 1).mp hSh
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hD, hAP_M, hAlt, B, ⟨TernarEquiv.refl _⟩⟩

end TranslationShearClassification

/-! ### §33.5 The translation–shear–central classification of affine planes -/

section TranslationShearCentralClassification

variable {X : Type u} [Liner X]

/-- Definition 33.5.1: The translation–shear–central (INX) rank
`(‖I_X‖, ‖N_X‖, ‖X_X‖)` of an affine plane `X`. -/
noncomputable def inxRank (X : Type u) [Liner X] : ℕ × ℕ × ℕ :=
  (translationRank X, shearRank X, centralRank X)

/-- Partial order on INX ranks (§33.5):
`(i, n, x) ≤ (j, k, y) ↔ i ≤ j ∧ n ≤ k ∧ x ≤ y ∧ ¬(i = 0 ∧ 0 < j ∧ n = 2 ∧ k = 2)`. -/
def INXRankLe (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1 ∧ a.2.2 ≤ b.2.2 ∧
    ¬(a.1 = 0 ∧ 0 < b.1 ∧ a.2.1 = 2 ∧ b.2.1 = 2)

/-- If `o ∈ centralTrace X` and `d ∈ translationTrace X`, then the line in `d` through `o`
is contained in `centralTrace X`. -/
lemma line_subset_centralTrace_of_mem_translationTrace
    {o : X} (ho : o ∈ centralTrace X) {d : Boundary X} (hd : d ∈ translationTrace X)
    {L : Set X} (hLd : L ∈ d.1) (hoL : o ∈ L) : L ⊆ centralTrace X := by
  intro p hpL
  by_cases hop : o = p
  · exact hop ▸ ho
  · have hL : IsLine L := d.isSpread.1 L hLd
    have hline : line o p = L := hL.line_eq hoL hpL hop
    obtain ⟨T, _, hTop⟩ := hd o p (hline ▸ hLd)
    exact hTop ▸ ho.image T

/-- If `o ∈ centralTrace X` and `L ∈ shearTrace X` with `o ∉ L`, then every line parallel
to `L` is a shear line (so `(hAP.direction hL.1).1 ⊆ shearTrace X`). -/
lemma dir_subset_shearTrace_of_centralPoint_not_mem (hAP : IsAffinePlane X)
    {o : X} (ho : o ∈ centralTrace X) {L : Set X} (hL : L ∈ shearTrace X) (hoL : o ∉ L) :
    (hAP.direction hL.1).1 ⊆ shearTrace X := by
  obtain ⟨a, a', _, hLa⟩ := hL.1
  have haL : a ∈ L := hLa ▸ refl_left a a'
  have hoa : a ≠ o := fun h => hoL (h ▸ haL)
  have hline_oa : IsLine (line o a) := ⟨o, a, hoa.symm, rfl⟩
  have h3 := hAP.isLong_three (line o a) hline_oa
  obtain ⟨b, hb_oa, hbo, hba⟩ := exists_third_point_of_three_le_mk
    (a := o) (b := a) (by simpa using h3)
  obtain ⟨H, hH, hHo, hHab⟩ := ho a hoa b hb_oa hbo
  have hHL_sh : H '' L ∈ shearTrace X := hL.image H
  have hHL_par : IsParallel (H '' L) L := hH L hL.1
  have hHL_ne : H '' L ≠ L := by
    intro heq
    have hbL : b ∈ L := heq ▸ ⟨a, haL, hHab⟩
    have hline_eq : line o a = L :=
      hline_oa.eq_of_mem_two hL.1 (refl_right o a) hb_oa haL hbL hba.symm
    exact hoL (hline_eq ▸ refl_left o a)
  have hHL_disj : L ∩ (H '' L) = ∅ := by
    rcases (hAP.isParallel_iff hL.1 ((H.isLine_image_iff L).mpr hL.1)).mp
      (isParallel_symm hHL_par) with heq | hdisj
    · exact (hHL_ne heq.symm).elim
    · exact hdisj
  rcases shearTrace_cases hAP with
    ⟨_, hS0⟩ | ⟨_, M, _, hS1⟩ | ⟨_, p, hSp⟩ | ⟨_, d, hSd⟩ | ⟨_, hSa⟩
  · rw [hS0] at hL; exact hL.elim
  · have h1 : L = M := by rwa [hS1, Set.mem_singleton_iff] at hL
    have h2 : H '' L = M := by rwa [hS1, Set.mem_singleton_iff] at hHL_sh
    exact (hHL_ne (h2.trans h1.symm)).elim
  · exfalso
    rw [hSp] at hL hHL_sh
    exact not_mem_of_inter_eq_empty hHL_disj hL.2 hHL_sh.2
  · have hd_eq : hAP.direction hL.1 = d := hAP.direction_eq_of_mem (hSd ▸ hL)
    rw [hd_eq, ← hSd]
  · intro M hM; rw [hSa]; exact hM.1

/-- If `centralTrace X = {p}` (rank 1), then `translationTrace X = ∅` and
`shearTrace X ⊆ linePencil p`. -/
lemma centralTrace_singleton_imp (hAP : IsAffinePlane X) {p : X}
    (hC : centralTrace X = {p}) :
    translationTrace X = ∅ ∧ shearTrace X ⊆ linePencil p := by
  have hp : p ∈ centralTrace X := hC ▸ Set.mem_singleton p
  have hT0 : translationTrace X = ∅ := by
    by_contra hne
    obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨L, hLd, hpL⟩ := (d.isSpread.2 p).exists
    have hsub := line_subset_centralTrace_of_mem_translationTrace hp hd hLd hpL
    obtain ⟨q, hqL, hqp⟩ := (d.isSpread.1 L hLd).exists_ne p
    have hqC : q ∈ centralTrace X := hsub hqL
    rw [hC, Set.mem_singleton_iff] at hqC
    exact hqp hqC
  refine ⟨hT0, fun L hL => ⟨hL.1, ?_⟩⟩
  by_contra hpL
  have hsub := dir_subset_shearTrace_of_centralPoint_not_mem hAP hp hL hpL
  have hd_mem := mem_translationTrace_of_dir_subset_shearTrace hAP hsub
  rw [hT0] at hd_mem
  exact hd_mem

/-- If `centralTrace X = L` (rank 2), then `translationTrace X = {hAP.direction hL}` and
`shearTrace X = (hAP.direction hL).1`. -/
lemma centralTrace_line_imp (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L)
    (hC : centralTrace X = L) :
    translationTrace X = {hAP.direction hL} ∧ shearTrace X = (hAP.direction hL).1 := by
  obtain ⟨o, hoL, w, hwL, how⟩ := hL.exists_two_ne
  obtain ⟨u, hu⟩ : ∃ u : X, u ∉ L := by
    by_contra hall
    push Not at hall
    have heq : L = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← heq]
      exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
    rw [hAP.isPlaneLiner] at h2
    norm_num at h2
  have hline_ow : line o w = L := hL.line_eq hoL hwL how
  have htri : IsTriangle u o w := by
    have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
      rw [← flatHull_pair o w, flatHull_insert_flatHull]
    unfold IsTriangle
    rw [← rank_flatHull, h1]
    exact (isPlane_flatHull_insert (hline_ow ▸ hL) (hline_ow ▸ hu)).2
  let B : AffineBase X := ⟨u, o, w, htri⟩
  have hVT_H : B.IsVertTranslation ∧ B.IsHomocentral hAP :=
    ((B.isVertTranslation_and_isHomocentral_tfae hAP).out 5 2).mp
      (And.intro (hC ▸ hoL) (hC ▸ hwL))
  have hVS_HS : B.IsVertShear hAP ∧ B.IsHorizScale :=
    ((B.isVertTranslation_and_isHomocentral_tfae hAP).out 5 3).mp
      (And.intro (hC ▸ hoL) (hC ▸ hwL))
  have hdL_mem : hAP.direction hL ∈ translationTrace X := by
    have h := (B.isVertTranslation_iff_mem_translationTrace hAP).mp hVT_H.1
    simpa [B, hline_ow] using h
  have hL_sh : L ∈ shearTrace X := by
    have h := (B.isVertShear_iff_mem_shearTrace hAP).mp hVS_HS.1
    simpa [B, hline_ow] using h
  have hT_eq : translationTrace X = {hAP.direction hL} := by
    ext d
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hd
      obtain ⟨D, hDd, hoD⟩ := (d.isSpread.2 o).exists
      have hD_sub : D ⊆ L := hC ▸ line_subset_centralTrace_of_mem_translationTrace
        (hC ▸ hoL) hd hDd hoD
      obtain ⟨a, b, hab, hD_eq_ab⟩ := d.isSpread.1 D hDd
      have hD_eq : D = L :=
        hD_eq_ab.trans (hL.line_eq (hD_sub (hD_eq_ab ▸ refl_left a b))
          (hD_sub (hD_eq_ab ▸ refl_right a b)) hab)
      exact (hAP.direction_eq_of_mem (hD_eq ▸ hDd)).symm
    · rintro rfl; exact hdL_mem
  refine ⟨hT_eq, ?_⟩
  rcases translation_shear_cases hAP with
    ⟨_, hT0, _⟩ | ⟨_, hT0, _⟩ | ⟨_, hT0, _⟩ | ⟨_, d, hTd, hS0⟩ |
    ⟨_, d, hTd, hSd⟩ | ⟨_, hTu, _⟩ | ⟨_, hTu, _⟩ | ⟨_, hTu, _⟩
  · exfalso; rw [hT_eq] at hT0; exact Set.singleton_ne_empty _ hT0
  · exfalso; rw [hT_eq] at hT0; exact Set.singleton_ne_empty _ hT0
  · exfalso; rw [hT_eq] at hT0; exact Set.singleton_ne_empty _ hT0
  · rw [hS0] at hL_sh; exact hL_sh.elim
  · have hdeq : d = hAP.direction hL := by
      have hmem : d ∈ ({hAP.direction hL} : Set (Boundary X)) :=
        hT_eq ▸ hTd ▸ Set.mem_singleton d
      rwa [Set.mem_singleton_iff] at hmem
    exact hdeq ▸ hSd
  · exfalso
    have hr1 : translationRank X = 1 := (dirFamilyRank_eq_one_iff _).mpr ⟨_, hT_eq⟩
    have hr2 : translationRank X = 2 := by
      have hne : hAP.direction B.isLine_horizAxis ≠ hAP.direction B.isLine_vertAxis :=
        fun heq => B.not_isParallel_horizAxis_vertAxis
          ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp heq)
      exact (dirFamilyRank_eq_two_iff _).mpr
        ⟨_, hTu ▸ Set.mem_univ _, _, hTu ▸ Set.mem_univ _, hne⟩
    omega
  · exfalso
    have hr1 : translationRank X = 1 := (dirFamilyRank_eq_one_iff _).mpr ⟨_, hT_eq⟩
    have hr2 : translationRank X = 2 := by
      have hne : hAP.direction B.isLine_horizAxis ≠ hAP.direction B.isLine_vertAxis :=
        fun heq => B.not_isParallel_horizAxis_vertAxis
          ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp heq)
      exact (dirFamilyRank_eq_two_iff _).mpr
        ⟨_, hTu ▸ Set.mem_univ _, _, hTu ▸ Set.mem_univ _, hne⟩
    omega
  · exfalso
    have hr1 : translationRank X = 1 := (dirFamilyRank_eq_one_iff _).mpr ⟨_, hT_eq⟩
    have hr2 : translationRank X = 2 := by
      have hne : hAP.direction B.isLine_horizAxis ≠ hAP.direction B.isLine_vertAxis :=
        fun heq => B.not_isParallel_horizAxis_vertAxis
          ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp heq)
      exact (dirFamilyRank_eq_two_iff _).mpr
        ⟨_, hTu ▸ Set.mem_univ _, _, hTu ▸ Set.mem_univ _, hne⟩
    omega

/-- If `centralTrace X = Set.univ` (rank 3, dilation / Desarguesian plane), then
`translationTrace X = Set.univ` and `shearTrace X = allLines X`. -/
lemma centralTrace_univ_imp (hAP : IsAffinePlane X) (hC : centralTrace X = Set.univ) :
    translationTrace X = Set.univ ∧ shearTrace X = allLines X := by
  have hall : ∀ c : X, IsCentralPoint c := Set.eq_univ_iff_forall.mp hC
  obtain ⟨B⟩ := hAP.exists_base
  have hM : (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧
      (B.toTernar hAP).IsAssoc :=
    ((B.isDesarguesian_ternar_tfae hAP).out 3 6).mp hall
  have hAlt : (B.toTernar hAP).IsAltDot :=
    ⟨fun x y => hM.2.2.2 x x y, fun x y => (hM.2.2.2 x y y).symm⟩
  have hSh : IsShearLiner X :=
    ((B.isShearLiner_tfae hAP).out 1 4).mp
      (And.intro hM.1 (And.intro hM.2.1 (And.intro hM.2.2.1 hAlt)))
  have hSa : shearTrace X = allLines X :=
    (isShearLiner_iff_shearTrace_eq_allLines hAP).mp hSh
  exact ⟨translationTrace_eq_univ_of_shearTrace_eq_allLines hAP hSa, hSa⟩

/-- Helper: if `translationTrace X = Set.univ` and `centralTrace X` is nonempty, then
`centralTrace X = Set.univ`. -/
private lemma centralTrace_eq_univ_of_translationTrace_eq_univ (hAP : IsAffinePlane X)
    (hTu : translationTrace X = Set.univ) {o : X} (ho : o ∈ centralTrace X) :
    centralTrace X = Set.univ := by
  have hTr : IsTranslationLiner X :=
    (isTranslationLiner_iff_translationTrace_eq_univ hAP).mpr hTu
  ext p
  simp only [Set.mem_univ, iff_true]
  obtain ⟨T, _, hTop⟩ := hTr o p
  exact hTop ▸ ho.image T

/-- Theorem 33.5.2 (Translation–shear–central classification):
For every affine plane `X`, exactly one of the following 13 cases holds:
(1) `000`, (2) `001`, (3) `010`, (4) `011`, (5) `020`, (6) `021`,
(7) `100`, (8) `120`, (9) `122`, (10) `200`, (11) `220`, (12) `230`, (13) `233`. -/
theorem translation_shear_central_cases (hAP : IsAffinePlane X) :
    (inxRank X = (0, 0, 0) ∧ translationTrace X = ∅ ∧ shearTrace X = ∅ ∧
      centralTrace X = ∅) ∨
    (inxRank X = (0, 0, 1) ∧ translationTrace X = ∅ ∧ shearTrace X = ∅ ∧
      ∃ p : X, centralTrace X = {p}) ∨
    (inxRank X = (0, 1, 0) ∧ translationTrace X = ∅ ∧
      (∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∧ centralTrace X = ∅) ∨
    (inxRank X = (0, 1, 1) ∧ translationTrace X = ∅ ∧
      ∃ (L : Set X) (p : X), IsLine L ∧ p ∈ L ∧ shearTrace X = {L} ∧ centralTrace X = {p}) ∨
    (inxRank X = (0, 2, 0) ∧ translationTrace X = ∅ ∧
      (∃ p : X, shearTrace X = linePencil p) ∧ centralTrace X = ∅) ∨
    (inxRank X = (0, 2, 1) ∧ translationTrace X = ∅ ∧
      ∃ p : X, shearTrace X = linePencil p ∧ centralTrace X = {p}) ∨
    (inxRank X = (1, 0, 0) ∧ (∃ d : Boundary X, translationTrace X = {d}) ∧
      shearTrace X = ∅ ∧ centralTrace X = ∅) ∨
    (inxRank X = (1, 2, 0) ∧ (∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = d.1) ∧
      centralTrace X = ∅) ∨
    (inxRank X = (1, 2, 2) ∧ ∃ (d : Boundary X) (L : Set X), L ∈ d.1 ∧
      translationTrace X = {d} ∧ shearTrace X = d.1 ∧ centralTrace X = L) ∨
    (inxRank X = (2, 0, 0) ∧ translationTrace X = Set.univ ∧ shearTrace X = ∅ ∧
      centralTrace X = ∅) ∨
    (inxRank X = (2, 2, 0) ∧ translationTrace X = Set.univ ∧
      (∃ d : Boundary X, shearTrace X = d.1) ∧ centralTrace X = ∅) ∨
    (inxRank X = (2, 3, 0) ∧ translationTrace X = Set.univ ∧ shearTrace X = allLines X ∧
      centralTrace X = ∅) ∨
    (inxRank X = (2, 3, 3) ∧ translationTrace X = Set.univ ∧ shearTrace X = allLines X ∧
      centralTrace X = Set.univ) := by
  have hmk_inx : ∀ i n x, translationShearRank X = (i, n) → centralRank X = x →
      inxRank X = (i, n, x) := by
    intro i n x hts hx
    have hi : translationRank X = i := congrArg Prod.fst hts
    have hn : shearRank X = n := congrArg Prod.snd hts
    exact Prod.ext hi (Prod.ext hn hx)
  rcases translation_shear_cases hAP with
    ⟨hts, hT0, hS0⟩ | ⟨hts, hT0, L, hL, hS1⟩ | ⟨hts, hT0, p, hSp⟩ |
    ⟨hts, d, hT1, hS0⟩ | ⟨hts, d, hT1, hSd⟩ |
    ⟨hts, hT2, hS0⟩ | ⟨hts, hT2, d, hSd⟩ | ⟨hts, hT2, hSa⟩
  · -- 00
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨hC1r, p, hC1⟩ | ⟨_, L, hL, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inl ⟨hmk_inx 0 0 0 hts hC0r, hT0, hS0, hC0⟩
    · exact Or.inr (Or.inl ⟨hmk_inx 0 0 1 hts hC1r, hT0, hS0, p, hC1⟩)
    · exfalso
      have hTd := (centralTrace_line_imp hAP hL hC2).1
      rw [hT0] at hTd
      exact Set.singleton_ne_empty _ hTd.symm
    · exfalso
      have hTu := (centralTrace_univ_imp hAP hC3).1
      rw [hT0] at hTu
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : hAP.direction B.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hTu ▸ Set.mem_univ _
      exact hmem
  · -- 01
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨hC1r, p, hC1⟩ | ⟨_, M, hM, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hmk_inx 0 1 0 hts hC0r, hT0, ⟨L, hL, hS1⟩, hC0⟩))
    · have hpL : p ∈ L :=
        ((centralTrace_singleton_imp hAP hC1).2 (hS1 ▸ Set.mem_singleton L)).2
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hmk_inx 0 1 1 hts hC1r, hT0, L, p, hL, hpL, hS1, hC1⟩)))
    · exfalso
      have hTd := (centralTrace_line_imp hAP hM hC2).1
      rw [hT0] at hTd
      exact Set.singleton_ne_empty _ hTd.symm
    · exfalso
      have hTu := (centralTrace_univ_imp hAP hC3).1
      rw [hT0] at hTu
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : hAP.direction B.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hTu ▸ Set.mem_univ _
      exact hmem
  · -- 02
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨hC1r, q, hC1⟩ | ⟨_, M, hM, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmk_inx 0 2 0 hts hC0r, hT0, ⟨p, hSp⟩, hC0⟩))))
    · have hSsub := (centralTrace_singleton_imp hAP hC1).2
      have hqp : q = p := by
        by_contra hne
        have hLpq : IsLine (line p q) := ⟨p, q, Ne.symm hne, rfl⟩
        obtain ⟨r, hr⟩ : ∃ r : X, r ∉ line p q := by
          by_contra hall
          push Not at hall
          have heq : line p q = Set.univ := Set.eq_univ_iff_forall.mpr hall
          have h2 : rank (Set.univ : Set X) = 2 := by
            rw [← heq]
            exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hLpq).2
          rw [hAP.isPlaneLiner] at h2
          norm_num at h2
        have hrp : r ≠ p := fun h => hr (h ▸ refl_left p q)
        have hM_mem : line p r ∈ shearTrace X := hSp ▸ ⟨⟨p, r, hrp.symm, rfl⟩, refl_left p r⟩
        have hq_M : q ∈ line p r := (hSsub hM_mem).2
        have hpr : IsLine (line p r) := ⟨p, r, hrp.symm, rfl⟩
        have hline_eq : line p r = line p q :=
          (hpr.line_eq (refl_left p r) hq_M (Ne.symm hne)).symm
        exact hr (hline_eq ▸ refl_right p r)
      subst hqp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmk_inx 0 2 1 hts hC1r, hT0, q, hSp, hC1⟩)))))
    · exfalso
      have hTd := (centralTrace_line_imp hAP hM hC2).1
      rw [hT0] at hTd
      exact Set.singleton_ne_empty _ hTd.symm
    · exfalso
      have hTu := (centralTrace_univ_imp hAP hC3).1
      rw [hT0] at hTu
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : hAP.direction B.isLine_vertAxis ∈ (∅ : Set (Boundary X)) :=
        hTu ▸ Set.mem_univ _
      exact hmem
  · -- 10
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨_, p, hC1⟩ | ⟨_, L, hL, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmk_inx 1 0 0 hts hC0r, ⟨d, hT1⟩, hS0, hC0⟩))))))
    · exfalso
      have hT0 := (centralTrace_singleton_imp hAP hC1).1
      rw [hT1] at hT0
      exact Set.singleton_ne_empty d hT0
    · exfalso
      have hSh := (centralTrace_line_imp hAP hL hC2).2
      rw [hS0] at hSh
      have hmem : L ∈ (∅ : Set (Set X)) := hSh ▸ hAP.mem_direction_self hL
      exact hmem
    · exfalso
      have hSa := (centralTrace_univ_imp hAP hC3).2
      rw [hS0] at hSa
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : line B.o B.w ∈ (∅ : Set (Set X)) := hSa ▸ B.isLine_vertAxis
      exact hmem
  · -- 12
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨_, p, hC1⟩ | ⟨hC2r, L, hL, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmk_inx 1 2 0 hts hC0r, ⟨d, hT1, hSd⟩, hC0⟩)))))))
    · exfalso
      have hT0 := (centralTrace_singleton_imp hAP hC1).1
      rw [hT1] at hT0
      exact Set.singleton_ne_empty d hT0
    · have hTd := (centralTrace_line_imp hAP hL hC2).1
      have hdeq : hAP.direction hL = d := by
        have hmem : hAP.direction hL ∈ ({d} : Set (Boundary X)) :=
          hT1 ▸ hTd ▸ Set.mem_singleton _
        rwa [Set.mem_singleton_iff] at hmem
      have hLd : L ∈ d.1 := hdeq ▸ hAP.mem_direction_self hL
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmk_inx 1 2 2 hts hC2r, d, L, hLd, hT1, hSd, hC2⟩))))))))
    · exfalso
      have hTu := (centralTrace_univ_imp hAP hC3).1
      have hr1 : translationRank X = 1 := congrArg Prod.fst hts
      obtain ⟨B⟩ := hAP.exists_base
      have hne : hAP.direction B.isLine_horizAxis ≠ hAP.direction B.isLine_vertAxis :=
        fun heq => B.not_isParallel_horizAxis_vertAxis
          ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp heq)
      have hr2 : translationRank X = 2 :=
        (dirFamilyRank_eq_two_iff _).mpr ⟨_, hTu ▸ Set.mem_univ _, _, hTu ▸ Set.mem_univ _, hne⟩
      omega
  · -- 20
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨_, p, hC1⟩ | ⟨_, L, hL, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hmk_inx 2 0 0 hts hC0r, hT2, hS0, hC0⟩)))))))))
    · exfalso
      have hCu := centralTrace_eq_univ_of_translationTrace_eq_univ hAP hT2
        (hC1 ▸ Set.mem_singleton p)
      have hSa := (centralTrace_univ_imp hAP hCu).2
      rw [hS0] at hSa
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : line B.o B.w ∈ (∅ : Set (Set X)) := hSa ▸ B.isLine_vertAxis
      exact hmem
    · exfalso
      obtain ⟨o, ho, _, _, _⟩ := hL.exists_two_ne
      have hCu := centralTrace_eq_univ_of_translationTrace_eq_univ hAP hT2 (hC2 ▸ ho)
      have hSa := (centralTrace_univ_imp hAP hCu).2
      rw [hS0] at hSa
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : line B.o B.w ∈ (∅ : Set (Set X)) := hSa ▸ B.isLine_vertAxis
      exact hmem
    · exfalso
      have hSa := (centralTrace_univ_imp hAP hC3).2
      rw [hS0] at hSa
      obtain ⟨B⟩ := hAP.exists_base
      have hmem : line B.o B.w ∈ (∅ : Set (Set X)) := hSa ▸ B.isLine_vertAxis
      exact hmem
  · -- 22
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨_, p, hC1⟩ | ⟨_, L, hL, hC2⟩ | ⟨_, hC3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨hmk_inx 2 2 0 hts hC0r, hT2, ⟨d, hSd⟩, hC0⟩))))))))))
    · exfalso
      have hCu := centralTrace_eq_univ_of_translationTrace_eq_univ hAP hT2
        (hC1 ▸ Set.mem_singleton p)
      have hSa := (centralTrace_univ_imp hAP hCu).2
      obtain ⟨B⟩ := hAP.exists_base
      have h1 : line B.o B.u ∈ d.1 := hSd ▸ hSa ▸ B.isLine_horizAxis
      have h2 : line B.o B.w ∈ d.1 := hSd ▸ hSa ▸ B.isLine_vertAxis
      exact B.not_isParallel_horizAxis_vertAxis
        ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp
          ((hAP.direction_eq_of_mem h1).trans (hAP.direction_eq_of_mem h2).symm))
    · exfalso
      obtain ⟨o, ho, _, _, _⟩ := hL.exists_two_ne
      have hCu := centralTrace_eq_univ_of_translationTrace_eq_univ hAP hT2 (hC2 ▸ ho)
      have hSa := (centralTrace_univ_imp hAP hCu).2
      obtain ⟨B⟩ := hAP.exists_base
      have h1 : line B.o B.u ∈ d.1 := hSd ▸ hSa ▸ B.isLine_horizAxis
      have h2 : line B.o B.w ∈ d.1 := hSd ▸ hSa ▸ B.isLine_vertAxis
      exact B.not_isParallel_horizAxis_vertAxis
        ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp
          ((hAP.direction_eq_of_mem h1).trans (hAP.direction_eq_of_mem h2).symm))
    · exfalso
      have hSa := (centralTrace_univ_imp hAP hC3).2
      obtain ⟨B⟩ := hAP.exists_base
      have h1 : line B.o B.u ∈ d.1 := hSd ▸ hSa ▸ B.isLine_horizAxis
      have h2 : line B.o B.w ∈ d.1 := hSd ▸ hSa ▸ B.isLine_vertAxis
      exact B.not_isParallel_horizAxis_vertAxis
        ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp
          ((hAP.direction_eq_of_mem h1).trans (hAP.direction_eq_of_mem h2).symm))
  · -- 23
    rcases centralTrace_cases hAP with
      ⟨hC0r, hC0⟩ | ⟨_, p, hC1⟩ | ⟨_, L, hL, hC2⟩ | ⟨hC3r, hC3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨hmk_inx 2 3 0 hts hC0r, hT2, hSa, hC0⟩)))))))))))
    · exfalso
      have hCu := centralTrace_eq_univ_of_translationTrace_eq_univ hAP hT2
        (hC1 ▸ Set.mem_singleton p)
      have h1 : centralRank X = 1 := (pointSetRank_eq_one_iff _).mpr ⟨p, hC1⟩
      have h3 : centralRank X = 3 := by rw [centralRank, hCu]; exact pointSetRank_univ hAP
      omega
    · exfalso
      obtain ⟨o, ho, _, _, _⟩ := hL.exists_two_ne
      have hCu := centralTrace_eq_univ_of_translationTrace_eq_univ hAP hT2 (hC2 ▸ ho)
      have h2 : centralRank X = 2 := by rw [centralRank, hC2]; exact pointSetRank_line hL
      have h3 : centralRank X = 3 := by rw [centralRank, hCu]; exact pointSetRank_univ hAP
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr ⟨hmk_inx 2 3 3 hts hC3r, hT2, hSa, hC3⟩)))))))))))

/-- Theorem 33.5.3 (001): `X` is coordinatized by a homocentral ternar iff
`(0, 0, 1) ≤ inxRank X`. -/
theorem coordinatized_inxRank_001_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsHomocentral ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (0, 0, 1) (inxRank X) := by
  rw [coordinatized_homocentral_iff hAP]
  exact ⟨fun h => ⟨Nat.zero_le _, Nat.zero_le _, h, by simp⟩, fun h => h.2.2.1⟩

/-- Theorem 33.5.3 (010): `X` is coordinatized by a vertical-shear ternar iff
`(0, 1, 0) ≤ inxRank X`. -/
theorem coordinatized_inxRank_010_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsVertShear ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (0, 1, 0) (inxRank X) := by
  rw [coordinatized_tsRank_01_iff hAP]
  exact ⟨fun h => ⟨h.1, h.2.1, Nat.zero_le _, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- Theorem 33.5.3 (011): `X` is coordinatized by a vertical-shear homocentral ternar iff
`(0, 1, 1) ≤ inxRank X`. -/
theorem coordinatized_inxRank_011_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsVertShear ∧ M.IsHomocentral ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (0, 1, 1) (inxRank X) := by
  constructor
  · rintro ⟨R, M, hVS, hH, B, ⟨e⟩⟩
    have hVSB : B.IsVertShear hAP :=
      (B.isVertShear_iff_ternar hAP).mpr (ternarEquiv_isVertShear e hVS)
    have hHB : B.IsHomocentral hAP :=
      (B.isHomocentral_iff_ternar hAP).mpr (ternarEquiv_isHomocentral e hH)
    have h1n : 1 ≤ shearRank X := by
      have hne : shearTrace X ≠ ∅ :=
        Set.Nonempty.ne_empty ⟨_, (B.isVertShear_iff_mem_shearTrace hAP).mp hVSB⟩
      have h0 : shearRank X ≠ 0 := fun h => hne ((lineFamilyRank_eq_zero_iff _).mp h)
      omega
    have h1x : 1 ≤ centralRank X :=
      (one_le_pointSetRank_iff _).mpr ⟨B.o, (B.isHomocentral_iff_mem_centralTrace hAP).mp hHB⟩
    exact ⟨Nat.zero_le _, h1n, h1x, by simp⟩
  · intro hle
    have hex : ∃ (L : Set X) (p : X),
        IsLine L ∧ p ∈ L ∧ L ∈ shearTrace X ∧ p ∈ centralTrace X := by
      rcases translation_shear_central_cases hAP with
        ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, L, p, hL, hpL, hS, hC⟩ |
        ⟨hr, _⟩ | ⟨_, _, p, hS, hC⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
        ⟨_, d, L, hLd, _, hS, hC⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨_, _, hS, hC⟩
      · rw [hr] at hle; simp [INXRankLe] at hle
      · rw [hr] at hle; simp [INXRankLe] at hle
      · rw [hr] at hle; simp [INXRankLe] at hle
      · exact ⟨L, p, hL, hpL, hS ▸ Set.mem_singleton L, hC ▸ Set.mem_singleton p⟩
      · rw [hr] at hle; simp [INXRankLe] at hle
      · obtain ⟨B⟩ := hAP.exists_base
        obtain ⟨L, hLd, hpL⟩ := ((hAP.direction B.isLine_vertAxis).isSpread.2 p).exists
        have hL : IsLine L := (hAP.direction B.isLine_vertAxis).isSpread.1 L hLd
        exact ⟨L, p, hL, hpL, hS ▸ ⟨hL, hpL⟩, hC ▸ Set.mem_singleton p⟩
      · rw [hr] at hle; simp [INXRankLe] at hle
      · rw [hr] at hle; simp [INXRankLe] at hle
      · have hL : IsLine L := d.isSpread.1 L hLd
        obtain ⟨p, hpL, _, _, _⟩ := hL.exists_two_ne
        exact ⟨L, p, hL, hpL, hS ▸ hLd, hC ▸ hpL⟩
      · rw [hr] at hle; simp [INXRankLe] at hle
      · rw [hr] at hle; simp [INXRankLe] at hle
      · rw [hr] at hle; simp [INXRankLe] at hle
      · obtain ⟨B⟩ := hAP.exists_base
        exact ⟨line B.o B.w, B.o, B.isLine_vertAxis, refl_left B.o B.w,
          hS ▸ B.isLine_vertAxis, hC ▸ Set.mem_univ B.o⟩
    obtain ⟨L, p, hL, hpL, hL_sh, hp_c⟩ := hex
    obtain ⟨B, hBo, hBL⟩ := hAP.exists_base_with_o_vertAxis hL hpL
    have hVSB : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr (hBL.symm ▸ hL_sh)
    have hHB : B.IsHomocentral hAP :=
      (B.isHomocentral_iff_mem_centralTrace hAP).mpr (hBo.symm ▸ hp_c)
    exact ⟨B.diag hAP, B.toTernar hAP, (B.isVertShear_iff_ternar hAP).mp hVSB,
      (B.isHomocentral_iff_ternar hAP).mp hHB, B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.5.3 (100): `X` is coordinatized by a linear associative-plus ternar iff
`(1, 0, 0) ≤ inxRank X`. -/
theorem coordinatized_inxRank_100_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (1, 0, 0) (inxRank X) := by
  rw [coordinatized_tsRank_10_iff hAP]
  exact ⟨fun h => ⟨h.1, h.2.1, Nat.zero_le _, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- Theorem 33.5.3 (120): `X` is coordinatized by a linear left-distributive associative-plus
ternar iff `(1, 2, 0) ≤ inxRank X`. -/
theorem coordinatized_inxRank_120_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (1, 2, 0) (inxRank X) := by
  rw [coordinatized_tsRank_12_iff hAP]
  exact ⟨fun h => ⟨h.1, h.2.1, Nat.zero_le _, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- Theorem 33.5.3 (122): `X` is coordinatized by a linear left-distributive associative ternar
iff `(1, 2, 2) ≤ inxRank X`. -/
theorem coordinatized_inxRank_122_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (1, 2, 2) (inxRank X) := by
  rw [coordinatized_linear_leftDistrib_assoc_iff hAP]
  constructor
  · intro h2
    rcases translation_shear_central_cases hAP with
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 1 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 1 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 1 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · rw [hr]; exact ⟨by omega, by omega, by omega, by simp⟩
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · rw [hr]; simp [INXRankLe]
  · exact fun h => h.2.2.1

/-- Theorem 33.5.3 (200): `X` is coordinatized by a linear right-distributive associative-plus
ternar iff `(2, 0, 0) ≤ inxRank X`. -/
theorem coordinatized_inxRank_200_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (2, 0, 0) (inxRank X) := by
  rw [coordinatized_tsRank_20_iff hAP]
  exact ⟨fun h => ⟨h.1, h.2.1, Nat.zero_le _, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- Theorem 33.5.3 (220): `X` is coordinatized by a linear distributive associative-plus ternar
iff `(2, 2, 0) ≤ inxRank X`. -/
theorem coordinatized_inxRank_220_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (2, 2, 0) (inxRank X) := by
  rw [coordinatized_tsRank_22_iff hAP]
  exact ⟨fun h => ⟨h.1, h.2.1, Nat.zero_le _, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

/-- Theorem 33.5.3 (230): `X` is coordinatized by a linear distributive associative-plus
alternative-dot ternar iff `(2, 3, 0) ≤ inxRank X`. -/
theorem coordinatized_inxRank_230_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot ∧ IsCoordinatizedBy hAP M) ↔
    INXRankLe (2, 3, 0) (inxRank X) := by
  rw [coordinatized_tsRank_23_iff hAP]
  constructor
  · intro h
    exact ⟨by change 2 ≤ (translationShearRank X).1; rw [h],
      by change 3 ≤ (translationShearRank X).2; rw [h], Nat.zero_le _, by simp⟩
  · intro hle
    have h1 : 2 ≤ translationRank X := hle.1
    have h2 : 3 ≤ shearRank X := hle.2.1
    rcases translation_shear_cases hAP with
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
    · have : translationRank X = 0 := congrArg Prod.fst hr; omega
    · have : translationRank X = 0 := congrArg Prod.fst hr; omega
    · have : translationRank X = 0 := congrArg Prod.fst hr; omega
    · have : translationRank X = 1 := congrArg Prod.fst hr; omega
    · have : translationRank X = 1 := congrArg Prod.fst hr; omega
    · have : shearRank X = 0 := congrArg Prod.snd hr; omega
    · have : shearRank X = 2 := congrArg Prod.snd hr; omega
    · exact hr

/-- Theorem 33.5.3 (233): `X` is coordinatized by a linear distributive associative ternar iff
`inxRank X = (2, 3, 3)`. -/
theorem coordinatized_inxRank_233_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔
    inxRank X = (2, 3, 3) := by
  rw [coordinatized_linear_distrib_assoc_iff hAP]
  constructor
  · intro h3
    rcases translation_shear_central_cases hAP with
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ |
      ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩ | ⟨hr, _⟩
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 1 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 1 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 1 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 2 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · have : centralRank X = 0 := congrArg (fun t => t.2.2) hr; omega
    · exact hr
  · intro hr
    exact congrArg (fun t => t.2.2) hr

/-- Proposition 33.5.4 (Artin–Zorn part): A finite affine plane cannot have INX-rank `(2, 3, 0)`
(by Theorem 30.3.3, Artin–Zorn, every finite alternative division ring is associative). -/
theorem inxRank_ne_230_of_finite [Finite X] (hAP : IsAffinePlane X) :
    inxRank X ≠ (2, 3, 0) := by
  intro h230
  have hle : INXRankLe (2, 3, 0) (inxRank X) := by
    rw [h230]
    exact ⟨le_refl 2, le_refl 3, le_refl 0, by simp⟩
  obtain ⟨R, M, hLin, hD, hAP_M, hAlt, B, ⟨e⟩⟩ := (coordinatized_inxRank_230_iff hAP).mpr hle
  set M' := B.toTernar hAP
  have hLin' : M'.IsLinear := ternarEquiv_isLinear e hLin
  have hD' : M'.IsDistrib :=
    And.intro (ternarEquiv_isLeftDistrib e hD.1) (ternarEquiv_isRightDistrib e hD.2)
  have hAP' : M'.IsAssocPlus := ternarEquiv_isAssocPlus e hAP_M
  have hAlt' : M'.IsAltDot := ternarEquiv_isAltDot e hAlt
  let A := M'.toBiloop.toNARing hD' hAP'
  have hDiv : A.IsDivision := M'.toBiloop.toNARing_isDivision hD' hAP'
  have hAssocDot : M'.IsAssocDot :=
    (NARing.IsAlt.isAssoc_and_isComm_of_finite_isDivision (A := A) hAlt' hDiv).1
  have h233 : inxRank X = (2, 3, 3) :=
    (coordinatized_inxRank_233_iff hAP).mp
      ⟨B.diag hAP, M', hLin', hD', And.intro hAP' hAssocDot, B, ⟨TernarEquiv.refl _⟩⟩
  rw [h230] at h233
  exact absurd h233 (by decide)

end TranslationShearCentralClassification

end Liner
