import LeanGeom.Liner.BasedPlanes
import LeanGeom.Liner.Vectors

/-!
# Classification Schemes for Affine Planes — Preliminaries & §33.1

This file formalizes the introductory definitions of Chapter 33 (coordinatization, directions,
line pencils, and ranks of point sets, line families, and direction families) and Section 33.1
(the translation classification of affine planes):

- `IsCoordinatizedBy` (Chapter 33 intro)
- `linePencil`, `IsAffinePlane.direction` (Chapter 33 intro)
- `pointSetRank`, `lineFamilyRank`, `dirFamilyRank` (Chapter 33 intro)
- `IsTranslationDir`, `translationTrace`, `translationRank` (Def 33.1.1)
- Example 33.1.2 (`isVertTranslation_iff_mem_translationTrace`,
  `isHorizTranslation_iff_mem_translationTrace`, `isTranslationLiner_iff_translationTrace_eq_univ`)
- Theorem 33.1.3 (`translationTrace_cases`)
- Theorem 33.1.4 (`coordinatized_linear_assocPlus_iff`,
  `coordinatized_linear_rightDistrib_assocPlus_iff`)
- Proposition 33.1.5 (`isTranslationDir_iff_thales`)
-/

namespace Liner

universe u

section Preliminaries

variable {X : Type u} [Liner X]

/-- An affine plane `X` is coordinatized by a ternar `M` if `X` has an affine base whose
ternar is isomorphic to `M` (Chapter 33 intro). -/
def IsCoordinatizedBy (hAP : IsAffinePlane X) {R : Type u} (M : Ternar R) : Prop :=
  ∃ B : AffineBase X, Nonempty (TernarEquiv (B.toTernar hAP) M)

/-- The pencil `ℒ_p` of all lines in `X` passing through a point `p` (Chapter 33 intro, §33.2). -/
def linePencil (p : X) : Set (Set X) :=
  {L : Set X | IsLine L ∧ p ∈ L}

lemma mem_linePencil_iff {p : X} {L : Set X} : L ∈ linePencil p ↔ IsLine L ∧ p ∈ L :=
  Iff.rfl

/-- Every line in an affine plane is a spreading line. -/
lemma IsAffinePlane.isSpreadingLine (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) :
    IsSpreadingLine L :=
  (isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine.mp
    ⟨hAP.isRegular, hAP.isPlayfair⟩).2 L hL

/-- The direction `L_‖ ∈ ∂X` of a line `L` in an affine plane `X`. -/
def IsAffinePlane.direction (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) : Boundary X :=
  Boundary.ofSpreading (hAP.isSpreadingLine hL)

lemma IsAffinePlane.mem_direction_self (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) :
    L ∈ (hAP.direction hL).1 :=
  Boundary.mem_ofSpreading (hAP.isSpreadingLine hL)

lemma IsAffinePlane.mem_direction_iff (hAP : IsAffinePlane X) {L Λ : Set X} (hL : IsLine L) :
    Λ ∈ (hAP.direction hL).1 ↔ IsLine Λ ∧ IsParallel Λ L :=
  Iff.rfl

lemma IsAffinePlane.direction_eq_iff (hAP : IsAffinePlane X) {L₁ L₂ : Set X}
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) :
    hAP.direction hL₁ = hAP.direction hL₂ ↔ IsParallel L₁ L₂ := by
  constructor
  · intro h
    have hmem : L₁ ∈ (hAP.direction hL₂).1 := h ▸ hAP.mem_direction_self hL₁
    exact hmem.2
  · intro hpar
    exact Boundary.eq_of_mem_mem (hAP.mem_direction_self hL₁) ⟨hL₁, hpar⟩

lemma IsAffinePlane.direction_eq_of_mem (hAP : IsAffinePlane X) {d : Boundary X} {L : Set X}
    (hL : L ∈ d.1) :
    hAP.direction (d.isSpread.1 L hL) = d :=
  Boundary.eq_of_mem_mem (hAP.mem_direction_self (d.isSpread.1 L hL)) hL

lemma IsAffinePlane.exists_base_with_directions
    {h v : Boundary X} (hhv : h ≠ v) :
    ∃ B : AffineBase X, line B.o B.u ∈ h.1 ∧ line B.o B.w ∈ v.1 := by
  have : Nonempty X := h.nonempty_carrier
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨H, ⟨hHh, hoH⟩, _⟩ := h.existsUnique_line o
  obtain ⟨V, ⟨hVv, hoV⟩, _⟩ := v.existsUnique_line o
  have hH : IsLine H := h.isSpread.1 H hHh
  have hV : IsLine V := v.isSpread.1 V hVv
  obtain ⟨u, huH, huo⟩ := hH.exists_ne o
  obtain ⟨w, hwV, hwo⟩ := hV.exists_ne o
  have hline_ou : line o u = H := hH.line_eq hoH huH huo.symm
  have hline_ow : line o w = V := hV.line_eq hoV hwV hwo.symm
  have hHV : H ≠ V := fun heq => hhv (Boundary.eq_of_mem_mem hHh (heq ▸ hVv))
  have hw_not_H : w ∉ H := by
    intro hwH
    exact hHV (hH.eq_of_mem_two hV hoH hwH hoV hwV hwo.symm)
  have htri : IsTriangle u o w := by
    have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
      rw [← flatHull_pair o u, flatHull_insert_flatHull]
      congr 1; ext x; simp [or_comm, or_left_comm]
    have hpl : IsPlane (flatHull (insert w (line o u))) :=
      isPlane_flatHull_insert (hline_ou ▸ hH) (hline_ou ▸ hw_not_H)
    unfold IsTriangle
    rw [← rank_flatHull, h1]
    exact hpl.2
  refine ⟨⟨u, o, w, htri⟩, ?_, ?_⟩
  · rwa [hline_ou]
  · rwa [hline_ow]

lemma IsAffinePlane.exists_base_with_vert_dir (hAP : IsAffinePlane X) (v : Boundary X) :
    ∃ B : AffineBase X, line B.o B.w ∈ v.1 := by
  have : Nonempty X := v.nonempty_carrier
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨V, ⟨hVv, hoV⟩, _⟩ := v.existsUnique_line o
  have hV : IsLine V := v.isSpread.1 V hVv
  obtain ⟨w, hwV, hwo⟩ := hV.exists_ne o
  have hnot_univ : V ≠ Set.univ := by
    intro hVu
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← hVu]; exact (isLine_iff_isFlat_and_rank_eq_two V).mp hV |>.2
    have h3 : rank (Set.univ : Set X) = 3 := hAP.isPlaneLiner
    rw [h2] at h3
    norm_num at h3
  obtain ⟨u, huV⟩ : ∃ u : X, u ∉ V := by
    by_contra hall
    push Not at hall
    exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
  have hline_ow : line o w = V := hV.line_eq hoV hwV hwo.symm
  have htri : IsTriangle u o w := by
    have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
      rw [← flatHull_pair o w, flatHull_insert_flatHull]
    have hpl : IsPlane (flatHull (insert u (line o w))) :=
      isPlane_flatHull_insert (hline_ow ▸ hV) (hline_ow ▸ huV)
    unfold IsTriangle
    rw [← rank_flatHull, h1]
    exact hpl.2
  exact ⟨⟨u, o, w, htri⟩, hline_ow ▸ hVv⟩

/-- The rank `‖A‖ ∈ {0, 1, 2, 3}` of a subset `A` of an affine plane (Chapter 33 intro). -/
noncomputable def pointSetRank (A : Set X) : ℕ :=
  open Classical in
  if A = ∅ then 0
  else if ∃ p : X, A = {p} then 1
  else if ∃! L : Set X, IsLine L ∧ A ⊆ L then 2
  else 3

/-- The rank `‖ℬ‖ ∈ {0, 1, 2, 3}` of a family of lines `ℬ` (Chapter 33 intro). -/
noncomputable def lineFamilyRank (ℬ : Set (Set X)) : ℕ :=
  open Classical in
  if ℬ = ∅ then 0
  else if ∃ L : Set X, IsLine L ∧ ℬ = {L} then 1
  else if IsParaconcurrentFamily ℬ ∧ ∃ L₁ ∈ ℬ, ∃ L₂ ∈ ℬ, L₁ ≠ L₂ then 2
  else 3

/-- The rank `‖𝒟‖ ∈ {0, 1, 2}` of a family of directions `𝒟 ⊆ ∂X` (Chapter 33 intro). -/
noncomputable def dirFamilyRank (𝒟 : Set (Boundary X)) : ℕ :=
  open Classical in
  if 𝒟 = ∅ then 0
  else if ∃ d : Boundary X, 𝒟 = {d} then 1
  else 2

lemma dirFamilyRank_eq_zero_iff (𝒟 : Set (Boundary X)) :
    dirFamilyRank 𝒟 = 0 ↔ 𝒟 = ∅ := by
  unfold dirFamilyRank
  split_ifs with h0 h1 <;> simp_all

lemma dirFamilyRank_eq_one_iff (𝒟 : Set (Boundary X)) :
    dirFamilyRank 𝒟 = 1 ↔ ∃ d : Boundary X, 𝒟 = {d} := by
  unfold dirFamilyRank
  split_ifs with h0 h1
  · subst h0; simp
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => by norm_num at h, fun h => (h1 h).elim⟩

lemma dirFamilyRank_eq_two_iff (𝒟 : Set (Boundary X)) :
    dirFamilyRank 𝒟 = 2 ↔ ∃ d₁ ∈ 𝒟, ∃ d₂ ∈ 𝒟, d₁ ≠ d₂ := by
  unfold dirFamilyRank
  split_ifs with h0 h1
  · subst h0; simp
  · rcases h1 with ⟨d, rfl⟩
    simp
  · constructor
    · intro _
      obtain ⟨d₁, hd₁⟩ := Set.nonempty_iff_ne_empty.mpr h0
      by_contra h
      push Not at h
      apply h1
      refine ⟨d₁, Set.ext fun d => ⟨fun hd => h d₁ hd₁ d hd |>.symm, fun hd => hd ▸ hd₁⟩⟩
    · intro _; rfl

lemma one_le_dirFamilyRank_iff (𝒟 : Set (Boundary X)) :
    1 ≤ dirFamilyRank 𝒟 ↔ 𝒟.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ← dirFamilyRank_eq_zero_iff]
  omega

end Preliminaries

/-! ### §33.1 The translation classification of affine planes -/

section TranslationClassification

variable {X : Type u} [Liner X]

/-- Definition 33.1.1: A direction `d ∈ ∂X` is a translation direction of `X` if for every
`x, y ∈ X` with `line x y ∈ d`, there exists a translation `T` of `X` with `T x = y`. -/
def IsTranslationDir (d : Boundary X) : Prop :=
  ∀ x y : X, line x y ∈ d.1 → ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y

/-- Definition 33.1.1: The translation trace `I_X ⊆ ∂X` of an affine plane `X`. -/
def translationTrace (X : Type u) [Liner X] : Set (Boundary X) :=
  {d : Boundary X | IsTranslationDir d}

/-- Definition 33.1.1: The translation rank `‖I_X‖ ∈ {0, 1, 2}` of an affine plane `X`. -/
noncomputable def translationRank (X : Type u) [Liner X] : ℕ :=
  dirFamilyRank (translationTrace X)

/-- Helper: if `o ∈ L` and every point of `L` is reachable from `o` by a translation,
then `L_‖` is a translation direction. -/
private lemma isTranslationDir_of_line_trans (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L)
    {o : X} (ho : o ∈ L)
    (hreach : ∀ y ∈ L, ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = y) :
    IsTranslationDir (hAP.direction hL) := by
  intro x y hxy_mem
  have hxy_line : IsLine (line x y) := (hAP.direction hL).isSpread.1 _ hxy_mem
  have hxy_par : IsParallel (line x y) L := hxy_mem.2
  have hxy_ne : x ≠ y := by
    intro heq
    subst heq
    rw [line_self] at hxy_line
    have h2 := hxy_line.two_le_mk
    simp at h2
  have hPA : IsProaffine X := isProaffine_of_isAffine hAP.isAffine
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hAP.isPlaneLiner.ge
  by_cases hxL : x ∈ L
  · have hxy_eq_L : line x y = L :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hxy_line) (isFlat_of_isLine hL)
        ⟨x, pair_subset_line x y (by simp), hxL⟩).mp hxy_par
    have hyL : y ∈ L := hxy_eq_L ▸ pair_subset_line x y (by simp)
    obtain ⟨T₁, hT₁, hT₁o⟩ := hreach x hxL
    obtain ⟨T₂, hT₂, hT₂o⟩ := hreach y hyL
    refine ⟨T₂ * T₁⁻¹, ?_, ?_⟩
    · exact (traSubgroup hPA hAP.isRegular hrk).mul_mem hT₂
        ((traSubgroup hPA hAP.isRegular hrk).inv_mem hT₁)
    · rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply, ← hT₁o]
      exact (congrArg T₂ (T₁.toEquiv.symm_apply_apply o)).trans hT₂o
  · have hox_ne : o ≠ x := fun h => hxL (h ▸ ho)
    have hM : IsLine (line o x) := ⟨o, x, hox_ne, rfl⟩
    have hM_not_par_L : ¬ IsParallel (line o x) L := by
      intro hpar
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM)
        (isFlat_of_isLine hL) ⟨o, pair_subset_line o x (by simp), ho⟩).mp hpar
      exact hxL (heq ▸ pair_subset_line o x (by simp))
    set M' := parallelThrough hAP hM y
    have hM'_spec := parallelThrough_spec hAP hM y
    have hM'_not_par_L : ¬ IsParallel M' L := fun hpar =>
      hM_not_par_L (hAP.isParallel_trans hM hM'_spec.1 hL (isParallel_symm hM'_spec.2.2) hpar)
    obtain ⟨z, hzM', hzL⟩ := (hAP.existsUnique_inter_of_not_isParallel hM'_spec.1 hL
      hM'_not_par_L).exists
    obtain ⟨T, hT, hTo⟩ := hreach z hzL
    refine ⟨T, hT, ?_⟩
    have hT_ne : T ≠ 1 := by
      intro h1
      subst h1
      rw [LinerEquiv.one_apply] at hTo
      have hoM' : o ∈ M' := hTo ▸ hzM'
      have hM'_eq : M' = line o x :=
        (parallelThrough_unique hAP hM hM'_spec.1 hoM' hM'_spec.2.2).trans
          (parallelThrough_eq_self hAP hM (refl_left o x))
      have hy_ox : y ∈ line o x := hM'_eq ▸ hM'_spec.2.1
      have hline_xy_eq : line x y = line o x :=
        hM.line_eq (pair_subset_line o x (by simp)) hy_ox hxy_ne
      exact hM_not_par_L (hline_xy_eq ▸ hxy_par)
    have hT_ox : T '' line o x = M' := by
      have hline_img : IsLine (T '' line o x) := (T.isLine_image_iff _).mpr hM
      have hpar_img : IsParallel (T '' line o x) (line o x) := hT.isDilation (line o x) hM
      have hz_img : z ∈ T '' line o x := ⟨o, pair_subset_line o x (by simp), hTo⟩
      have heq1 := parallelThrough_unique hAP hM hline_img hz_img hpar_img
      have heq2 := parallelThrough_unique hAP hM hM'_spec.1 hzM' hM'_spec.2.2
      exact heq1.trans heq2.symm
    have hTx_M' : T x ∈ M' := hT_ox ▸ ⟨x, pair_subset_line o x (by simp), rfl⟩
    have horb_par : IsParallel (line x (T x)) (line o (T o)) :=
      hT.orbitLines_isParallel hAP.isKRanked_three hT_ne
        (line_mem_orbitLines T x) (line_mem_orbitLines T o)
    have hline_oz : line o (T o) = L :=
      hL.line_eq ho (hTo ▸ hzL) (hT.apply_ne_self hT_ne o).symm
    have hTx_xy : T x ∈ line x y := by
      have hline_xTx : IsLine (line x (T x)) := ⟨x, T x, (hT.apply_ne_self hT_ne x).symm, rfl⟩
      have hpar_xy : IsParallel (line x (T x)) (line x y) :=
        hAP.isParallel_trans hline_xTx hL hxy_line (hline_oz ▸ horb_par) (isParallel_symm hxy_par)
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hline_xTx)
        (isFlat_of_isLine hxy_line)
        ⟨x, pair_subset_line x (T x) (by simp), pair_subset_line x y (by simp)⟩).mp hpar_xy
      exact heq ▸ pair_subset_line x (T x) (by simp)
    have hM'_not_par_xy : ¬ IsParallel M' (line x y) := fun hpar =>
      hM'_not_par_L (hAP.isParallel_trans hM'_spec.1 hxy_line hL hpar hxy_par)
    have huniq := hAP.existsUnique_inter_of_not_isParallel hM'_spec.1 hxy_line hM'_not_par_xy
    exact huniq.unique ⟨hTx_M', hTx_xy⟩ ⟨hM'_spec.2.1, pair_subset_line x y (by simp)⟩

/-- Example 33.1.2 (1): A based affine plane `(X, B)` is vertical-translation iff
`(line B.o B.w)_‖ ∈ I_X`. -/
theorem AffineBase.isVertTranslation_iff_mem_translationTrace (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsVertTranslation ↔ hAP.direction B.isLine_vertAxis ∈ translationTrace X := by
  constructor
  · intro hVT
    exact isTranslationDir_of_line_trans hAP B.isLine_vertAxis
      (pair_subset_line B.o B.w (by simp)) hVT
  · intro hdir y hy
    by_cases hyo : y = B.o
    · exact ⟨1, isTranslation_one, by simp [hyo]⟩
    · have hline : line B.o y = line B.o B.w :=
        B.isLine_vertAxis.line_eq (pair_subset_line B.o B.w (by simp)) hy (Ne.symm hyo)
      exact hdir B.o y (by rw [hline]; exact hAP.mem_direction_self B.isLine_vertAxis)

/-- Example 33.1.2 (2): A based affine plane `(X, B)` is horizontal-translation iff
`(line B.o B.u)_‖ ∈ I_X`. -/
theorem AffineBase.isHorizTranslation_iff_mem_translationTrace (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsHorizTranslation ↔ hAP.direction B.isLine_horizAxis ∈ translationTrace X := by
  constructor
  · intro hHT
    exact isTranslationDir_of_line_trans hAP B.isLine_horizAxis
      (pair_subset_line B.o B.u (by simp)) hHT
  · intro hdir x hx
    by_cases hxo : x = B.o
    · exact ⟨1, isTranslation_one, by simp [hxo]⟩
    · have hline : line B.o x = line B.o B.u :=
        B.isLine_horizAxis.line_eq (pair_subset_line B.o B.u (by simp)) hx (Ne.symm hxo)
      exact hdir B.o x (by rw [hline]; exact hAP.mem_direction_self B.isLine_horizAxis)

/-- Example 33.1.2 (3): An affine plane `X` is a translation plane iff `I_X = ∂X`. -/
theorem isTranslationLiner_iff_translationTrace_eq_univ (hAP : IsAffinePlane X) :
    IsTranslationLiner X ↔ translationTrace X = Set.univ := by
  constructor
  · intro hTr
    ext d
    simp only [Set.mem_univ, iff_true]
    intro x y _
    exact hTr x y
  · intro huniv x y
    by_cases hxy : x = y
    · exact ⟨1, isTranslation_one, by simp [hxy]⟩
    · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
      have hd : hAP.direction hL ∈ translationTrace X := by rw [huniv]; trivial
      exact hd x y (hAP.mem_direction_self hL)

/-- Theorem 33.1.3: For every affine plane `X`, one of the 3 cases holds:
(0) `‖I_X‖ = 0` and `I_X = ∅`;
(1) `‖I_X‖ = 1` and `I_X = {d}` for some `d ∈ ∂X`;
(2) `‖I_X‖ = 2` and `I_X = ∂X`. -/
theorem translationTrace_cases (hAP : IsAffinePlane X) :
    (translationRank X = 0 ∧ translationTrace X = ∅) ∨
    (translationRank X = 1 ∧ ∃ d : Boundary X, translationTrace X = {d}) ∨
    (translationRank X = 2 ∧ translationTrace X = Set.univ) := by
  by_cases h0 : translationTrace X = ∅
  · exact Or.inl ⟨(dirFamilyRank_eq_zero_iff _).mpr h0, h0⟩
  · by_cases h1 : ∃ d : Boundary X, translationTrace X = {d}
    · exact Or.inr (Or.inl ⟨(dirFamilyRank_eq_one_iff _).mpr h1, h1⟩)
    · right; right
      have hrk2 : translationRank X = 2 := by
        unfold translationRank dirFamilyRank
        simp [h0, h1]
      refine ⟨hrk2, ?_⟩
      obtain ⟨h, hh, v, hv, hhv⟩ := (dirFamilyRank_eq_two_iff _).mp hrk2
      obtain ⟨B, hBh, hBv⟩ := IsAffinePlane.exists_base_with_directions hhv
      have hH_dir : hAP.direction B.isLine_horizAxis = h := hAP.direction_eq_of_mem hBh
      have hV_dir : hAP.direction B.isLine_vertAxis = v := hAP.direction_eq_of_mem hBv
      have hHT : B.IsHorizTranslation :=
        (B.isHorizTranslation_iff_mem_translationTrace hAP).mpr (hH_dir ▸ hh)
      have hVT : B.IsVertTranslation :=
        (B.isVertTranslation_iff_mem_translationTrace hAP).mpr (hV_dir ▸ hv)
      have hTr : IsTranslationLiner X :=
        ((B.isTranslationLiner_tfae hAP).out 2 1).mp (And.intro hHT hVT)
      exact (isTranslationLiner_iff_translationTrace_eq_univ hAP).mp hTr

/-- Theorem 33.1.4 (1): An affine plane `X` is coordinatized by a linear associative-plus ternar
iff `‖I_X‖ ≥ 1`. -/
theorem coordinatized_linear_assocPlus_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    1 ≤ translationRank X := by
  constructor
  · rintro ⟨R, M, hLin, hAP_M, B, ⟨e⟩⟩
    have heT : ∀ x a b, e ((B.toTernar hAP).T x a b) = M.T (e x) (e a) (e b) := e.map_T
    have hLinB : (B.toTernar hAP).IsLinear := by
      intro x a b
      constructor
      · apply e.toEquiv.injective
        rw [heT, (hLin (e x) (e a) (e b)).1]
        simp only [Ternar.plus, Ternar.dot, heT, e.map_zero, e.map_one]
      · apply e.toEquiv.injective
        rw [heT, (hLin (e x) (e a) (e b)).2]
        simp only [Ternar.puls, Ternar.dot, heT, e.map_zero, e.map_one]
    have hAssocB : (B.toTernar hAP).IsAssocPlus := by
      intro x y z
      apply e.toEquiv.injective
      change e ((B.toTernar hAP).plus ((B.toTernar hAP).plus x y) z) =
        e ((B.toTernar hAP).plus x ((B.toTernar hAP).plus y z))
      simp only [Ternar.plus, heT, e.map_one]
      exact hAP_M (e x) (e y) (e z)
    have hVT : B.IsVertTranslation :=
      ((B.isVertTranslation_tfae hAP).out 3 1).mp (And.intro hLinB hAssocB)
    have hmem := (B.isVertTranslation_iff_mem_translationTrace hAP).mp hVT
    exact (one_le_dirFamilyRank_iff _).mpr ⟨_, hmem⟩
  · intro h1
    obtain ⟨v, hv⟩ := (one_le_dirFamilyRank_iff _).mp h1
    obtain ⟨B, hBv⟩ := hAP.exists_base_with_vert_dir v
    have hV_dir : hAP.direction B.isLine_vertAxis = v := hAP.direction_eq_of_mem hBv
    have hVT : B.IsVertTranslation :=
      (B.isVertTranslation_iff_mem_translationTrace hAP).mpr (hV_dir ▸ hv)
    obtain ⟨hLin, hAssoc⟩ := ((B.isVertTranslation_tfae hAP).out 1 3).mp hVT
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hAssoc, B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.1.4 (2): An affine plane `X` is coordinatized by a linear right-distributive
associative-plus ternar iff `‖I_X‖ = 2`. -/
theorem coordinatized_linear_rightDistrib_assocPlus_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocPlus ∧ IsCoordinatizedBy hAP M) ↔
    translationRank X = 2 := by
  constructor
  · rintro ⟨R, M, hLin, hRD, hAssoc, B, ⟨e⟩⟩
    have heT : ∀ x a b, e ((B.toTernar hAP).T x a b) = M.T (e x) (e a) (e b) := e.map_T
    have hLinB : (B.toTernar hAP).IsLinear := by
      intro x a b
      constructor
      · apply e.toEquiv.injective
        rw [heT, (hLin (e x) (e a) (e b)).1]
        simp only [Ternar.plus, Ternar.dot, heT, e.map_zero, e.map_one]
      · apply e.toEquiv.injective
        rw [heT, (hLin (e x) (e a) (e b)).2]
        simp only [Ternar.puls, Ternar.dot, heT, e.map_zero, e.map_one]
    have hRDB : (B.toTernar hAP).IsRightDistrib := by
      intro x y b
      apply e.toEquiv.injective
      change e ((B.toTernar hAP).dot ((B.toTernar hAP).plus x y) b) =
        e ((B.toTernar hAP).plus ((B.toTernar hAP).dot x b) ((B.toTernar hAP).dot y b))
      simp only [Ternar.dot, Ternar.plus, heT, e.map_zero, e.map_one]
      exact hRD (e x) (e y) (e b)
    have hAssocB : (B.toTernar hAP).IsAssocPlus := by
      intro x y z
      apply e.toEquiv.injective
      change e ((B.toTernar hAP).plus ((B.toTernar hAP).plus x y) z) =
        e ((B.toTernar hAP).plus x ((B.toTernar hAP).plus y z))
      simp only [Ternar.plus, heT, e.map_one]
      exact hAssoc (e x) (e y) (e z)
    have hTr : IsTranslationLiner X :=
      ((B.isTranslationLiner_ternar_tfae hAP).out 5 1).mp (And.intro hLinB (And.intro hRDB hAssocB))
    have huniv := (isTranslationLiner_iff_translationTrace_eq_univ hAP).mp hTr
    let hdir1 := hAP.direction B.isLine_horizAxis
    let hdir2 := hAP.direction B.isLine_vertAxis
    have hne : hdir1 ≠ hdir2 := fun heq =>
      B.not_isParallel_horizAxis_vertAxis
        ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp heq)
    exact (dirFamilyRank_eq_two_iff _).mpr ⟨hdir1, by rw [huniv]; trivial,
      hdir2, by rw [huniv]; trivial, hne⟩
  · intro hrk2
    have huniv : translationTrace X = Set.univ := by
      rcases translationTrace_cases hAP with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hu⟩
      · omega
      · omega
      · exact hu
    have hTr : IsTranslationLiner X :=
      (isTranslationLiner_iff_translationTrace_eq_univ hAP).mpr huniv
    obtain ⟨d, _⟩ := (dirFamilyRank_eq_two_iff _).mp hrk2
    obtain ⟨B, _⟩ := hAP.exists_base_with_vert_dir d
    obtain ⟨hLin, hRD, hAssoc⟩ := ((B.isTranslationLiner_ternar_tfae hAP).out 1 5).mp hTr
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hRD, hAssoc, B, ⟨TernarEquiv.refl _⟩⟩

/-- Proposition 33.1.5: A direction `d ∈ ∂X` of an affine plane `X` is a translation direction
iff for every distinct lines `A, B, C ∈ d` and distinct points `a, a' ∈ A`, `b, b' ∈ B`,
`c, c' ∈ C` with `line a b ∩ line a' b' = ∅` and `line b c ∩ line b' c' = ∅`, we have
`line a c ∩ line a' c' = ∅`. -/
theorem isTranslationDir_iff_thales (hAP : IsAffinePlane X) (hAffSp : IsAffineSpace X)
    (d : Boundary X) :
    IsTranslationDir d ↔
      ∀ A ∈ d.1, ∀ B ∈ d.1, ∀ C ∈ d.1, A ≠ B → A ≠ C → B ≠ C →
      ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
      line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ →
      line a c ∩ line a' c' = ∅ := by
  constructor
  · intro hd A hA B hB C hC hAB hAC hBC a ha a' ha' haa' b hb b' hb' hbb' c hc c' hc' hcc'
      hab hbc
    have hLA : IsLine A := d.isSpread.1 A hA
    have hLB : IsLine B := d.isSpread.1 B hB
    have hLC : IsLine C := d.isSpread.1 C hC
    have hline_aa' : line a a' = A := hLA.line_eq ha ha' haa'
    have hline_bb' : line b b' = B := hLB.line_eq hb hb' hbb'
    have hline_cc' : line c c' = C := hLC.line_eq hc hc' hcc'
    have hdisj_AB : A ∩ B = ∅ := by
      have hpar : IsParallel A B := by
        rw [← hAP.direction_eq_iff hLA hLB, hAP.direction_eq_of_mem hA, hAP.direction_eq_of_mem hB]
      rcases (hAP.isParallel_iff hLA hLB).mp hpar with rfl | hdisj
      · exact (hAB rfl).elim
      · exact hdisj
    have hdisj_BC : B ∩ C = ∅ := by
      have hpar : IsParallel B C := by
        rw [← hAP.direction_eq_iff hLB hLC, hAP.direction_eq_of_mem hB, hAP.direction_eq_of_mem hC]
      rcases (hAP.isParallel_iff hLB hLC).mp hpar with rfl | hdisj
      · exact (hBC rfl).elim
      · exact hdisj
    have hdisj_AC : A ∩ C = ∅ := by
      have hpar : IsParallel A C := by
        rw [← hAP.direction_eq_iff hLA hLC, hAP.direction_eq_of_mem hA, hAP.direction_eq_of_mem hC]
      rcases (hAP.isParallel_iff hLA hLC).mp hpar with rfl | hdisj
      · exact (hAC rfl).elim
      · exact hdisj
    have hab_ne : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisj_AB ha (h ▸ hb)
    have ha'b'_ne : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hdisj_AB ha' (h ▸ hb')
    have hbc_ne : b ≠ c := fun h => not_mem_of_inter_eq_empty hdisj_BC hb (h ▸ hc)
    have hb'c'_ne : b' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisj_BC hb' (h ▸ hc')
    have hac_ne : a ≠ c := fun h => not_mem_of_inter_eq_empty hdisj_AC ha (h ▸ hc)
    have ha'c'_ne : a' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisj_AC ha' (h ▸ hc')
    have hpar_ab : IsParallel (line a b) (line a' b') :=
      (hAP.isParallel_iff ⟨a, b, hab_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩).mpr (Or.inr hab)
    have hpar_bc : IsParallel (line b c) (line b' c') :=
      (hAP.isParallel_iff ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩).mpr (Or.inr hbc)
    have htr := (exists_isTranslation_apply_iff hAffSp a a').mp (hd a a' (hline_aa' ▸ hA))
    have hpar_ac := htr b b' c c' hpar_ab hpar_bc (hline_aa' ▸ hline_bb' ▸ hdisj_AB)
      (hline_bb' ▸ hline_cc' ▸ hdisj_BC)
    rcases (hAP.isParallel_iff ⟨a, c, hac_ne, rfl⟩
      ⟨a', c', ha'c'_ne, rfl⟩).mp hpar_ac with heq | hd'
    · exfalso
      have ha'_ac : a' ∈ line a c := heq ▸ pair_subset_line a' c' (by simp)
      have hline_ac : line a c = A := hLA.line_eq ha ha' haa' ▸
        (IsLine.line_eq ⟨a, c, hac_ne, rfl⟩ (pair_subset_line a c (by simp)) ha'_ac haa').symm
      exact not_mem_of_inter_eq_empty hdisj_AC (hline_ac ▸ pair_subset_line a c (by simp)) hc
    · exact hd'
  · intro hth a a' haa'_mem
    rw [exists_isTranslation_apply_iff hAffSp]
    intro b b' c c' hpar_ab hpar_bc hdisj_ab hdisj_bc
    have hLA : IsLine (line a a') := d.isSpread.1 _ haa'_mem
    have haa'_ne : a ≠ a' := by
      intro h; subst h; rw [line_self] at hLA
      have h2 := hLA.two_le_mk; simp at h2
    have hne_ab : a ≠ b := fun h => by
      subst h; exact not_mem_of_inter_eq_empty hdisj_ab (refl_left a a') (refl_left a b')
    have hne_a'b' : a' ≠ b' := fun h => by
      subst h; exact not_mem_of_inter_eq_empty hdisj_ab (refl_right a a') (refl_right b a')
    have hne_bc : b ≠ c := fun h => by
      subst h; exact not_mem_of_inter_eq_empty hdisj_bc (refl_left b b') (refl_left b c')
    have hne_b'c' : b' ≠ c' := fun h => by
      subst h; exact not_mem_of_inter_eq_empty hdisj_bc (refl_right b b') (refl_right c b')
    by_cases hbb' : b = b'
    · subst hbb'
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b)
        ⟨b, refl_right a b, refl_right a' b⟩).mp hpar_ab
      have ha'_ab : a' ∈ line a b := heq ▸ refl_left a' b
      have hline_ab : line a b = line a a' :=
        (IsLine.line_eq ⟨a, b, hne_ab, rfl⟩ (refl_left a b) ha'_ab haa'_ne).symm
      exact (not_mem_of_inter_eq_empty hdisj_ab
        (hline_ab ▸ refl_right a b) (refl_left b b)).elim
    · by_cases hcc' : c = c'
      · subst hcc'
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b' c)
          ⟨c, refl_right b c, refl_right b' c⟩).mp hpar_bc
        have hb'_bc : b' ∈ line b c := heq ▸ refl_left b' c
        have hline_bc : line b c = line b b' :=
          (IsLine.line_eq ⟨b, c, hne_bc, rfl⟩ (refl_left b c) hb'_bc hbb').symm
        exact (not_mem_of_inter_eq_empty hdisj_bc
          (hline_bc ▸ refl_right b c) (refl_left c c)).elim
      · have hLB : IsLine (line b b') := ⟨b, b', hbb', rfl⟩
        have hLC : IsLine (line c c') := ⟨c, c', hcc', rfl⟩
        have hAB_par : IsParallel (line b b') (line a a') :=
          (hAP.isParallel_iff hLB hLA).mpr (Or.inr (Set.inter_comm _ _ ▸ hdisj_ab))
        have hBC_par : IsParallel (line c c') (line b b') :=
          (hAP.isParallel_iff hLC hLB).mpr (Or.inr (Set.inter_comm _ _ ▸ hdisj_bc))
        have hAC_par : IsParallel (line c c') (line a a') :=
          hAP.isParallel_trans hLC hLB hLA hBC_par hAB_par
        have hB_mem : line b b' ∈ d.1 := by
          rw [← hAP.direction_eq_of_mem haa'_mem]; exact ⟨hLB, hAB_par⟩
        have hC_mem : line c c' ∈ d.1 := by
          rw [← hAP.direction_eq_of_mem haa'_mem]; exact ⟨hLC, hAC_par⟩
        have hAB_ne : line a a' ≠ line b b' := fun heq =>
          not_mem_of_inter_eq_empty hdisj_ab (refl_left a a') (heq ▸ refl_left a a')
        have hBC_ne : line b b' ≠ line c c' := fun heq =>
          not_mem_of_inter_eq_empty hdisj_bc (refl_left b b') (heq ▸ refl_left b b')
        by_cases hAC_eq : line a a' = line c c'
        · have hcA : c ∈ line a a' := hAC_eq ▸ refl_left c c'
          have hc'A : c' ∈ line a a' := hAC_eq ▸ refl_right c c'
          by_cases hac : a = c
          · subst hac
            by_cases ha'c' : a' = c'
            · subst ha'c'; rw [line_self, line_self]; exact isParallel_singleton a a'
            · exfalso
              have hpar1 : IsParallel (line b' a') (line b' c') :=
                hAP.isParallel_trans
                  ⟨b', a', hne_a'b'.symm, rfl⟩ ⟨a, b, hne_ab, rfl⟩ ⟨b', c', hne_b'c', rfl⟩
                  (isParallel_symm (by simpa [line_comm] using hpar_ab))
                  (by simpa [line_comm] using hpar_bc)
              have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b' a')
                (isFlat_line b' c') ⟨b', refl_left b' a', refl_left b' c'⟩).mp hpar1
              have hline_b'a' : line b' a' = line a a' :=
                (IsLine.line_eq ⟨b', a', hne_a'b'.symm, rfl⟩ (refl_right b' a')
                  (heq ▸ refl_right b' c') ha'c').symm.trans
                  (hLA.line_eq (refl_right a a') hc'A ha'c')
              exact not_mem_of_inter_eq_empty hdisj_ab
                (hline_b'a' ▸ refl_left b' a') (refl_right b b')
          · by_cases ha'c' : a' = c'
            · subst ha'c'
              exfalso
              have hpar1 : IsParallel (line b a) (line b c) :=
                hAP.isParallel_trans
                  ⟨b, a, hne_ab.symm, rfl⟩ ⟨a', b', hne_a'b', rfl⟩ ⟨b, c, hne_bc, rfl⟩
                  (by simpa [line_comm] using hpar_ab)
                  (isParallel_symm (by simpa [line_comm] using hpar_bc))
              have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b a) (isFlat_line b c)
                ⟨b, refl_left b a, refl_left b c⟩).mp hpar1
              have hline_ba : line b a = line a a' :=
                (IsLine.line_eq ⟨b, a, hne_ab.symm, rfl⟩ (refl_right b a)
                  (heq ▸ refl_right b c) hac).symm.trans
                  (hLA.line_eq (refl_left a a') hcA hac)
              exact not_mem_of_inter_eq_empty hdisj_ab
                (hline_ba ▸ refl_left b a) (refl_left b b')
            · rw [hLA.line_eq (refl_left a a') hcA hac, hLA.line_eq (refl_right a a') hc'A ha'c']
              exact isParallel_refl _
        · have hab_disj : line a b ∩ line a' b' = ∅ := by
            rcases (hAP.isParallel_iff ⟨a, b, hne_ab, rfl⟩ ⟨a', b', hne_a'b', rfl⟩).mp hpar_ab with
              heq | hdisj
            · exfalso
              have ha'_ab : a' ∈ line a b := heq ▸ refl_left a' b'
              have hline_ab : line a b = line a a' :=
                (IsLine.line_eq ⟨a, b, hne_ab, rfl⟩ (refl_left a b) ha'_ab haa'_ne).symm
              exact not_mem_of_inter_eq_empty hdisj_ab
                (hline_ab ▸ refl_right a b) (refl_left b b')
            · exact hdisj
          have hbc_disj : line b c ∩ line b' c' = ∅ := by
            rcases (hAP.isParallel_iff ⟨b, c, hne_bc, rfl⟩ ⟨b', c', hne_b'c', rfl⟩).mp hpar_bc with
              heq | hdisj
            · exfalso
              have hb'_bc : b' ∈ line b c := heq ▸ refl_left b' c'
              have hline_bc : line b c = line b b' :=
                (IsLine.line_eq ⟨b, c, hne_bc, rfl⟩ (refl_left b c) hb'_bc hbb').symm
              exact not_mem_of_inter_eq_empty hdisj_bc
                (hline_bc ▸ refl_right b c) (refl_left c c')
            · exact hdisj
          have hac_disj := hth (line a a') haa'_mem (line b b') hB_mem (line c c') hC_mem
            hAB_ne hAC_eq hBC_ne a (refl_left a a') a' (refl_right a a') haa'_ne
            b (refl_left b b') b' (refl_right b b') hbb'
            c (refl_left c c') c' (refl_right c c') hcc'
            hab_disj hbc_disj
          have hdisj_AC : line a a' ∩ line c c' = ∅ := by
            rcases (hAP.isParallel_iff hLA hLC).mp (isParallel_symm hAC_par) with heq | hdisj
            · exact (hAC_eq heq).elim
            · exact hdisj
          have hac_ne : a ≠ c := fun h => by
            subst h; exact not_mem_of_inter_eq_empty hdisj_AC (refl_left a a') (refl_left a c')
          have ha'c'_ne : a' ≠ c' := fun h => by
            subst h; exact not_mem_of_inter_eq_empty hdisj_AC (refl_right a a') (refl_right c a')
          exact (hAP.isParallel_iff ⟨a, c, hac_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩).mpr
            (Or.inr hac_disj)

end TranslationClassification

end Liner
