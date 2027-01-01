import LeanGeom.Liner.AffineClassifications.HyperscaleFigure

/-!
# Hyperscale Trace Classification & Coordinatization (§33.6: Thm 33.6.36–Thm 33.6.39)

This file formalizes the remainder of Section 33.6:
- Theorem 33.6.36 (`hyperscaleTrace_cases`, 10-case classification of `hyperscaleTrace X`)
- Definition 33.6.38 (`ScaleType`, `HasScaleTypeAtLeast`)
- Theorem 33.6.39 (`hasScaleTypeAtLeast_*_iff`, all 6 coordinatization equivalences)
-/

namespace Liner

open scoped Cardinal

universe u

section Helpers

variable {X : Type u} [Liner X]

/-- A binary relation `F ⊆ α × β` is injective if every `y` has at most one `x` with
`(x, y) ∈ F`. -/
def IsRelInj {α β : Type u} (F : Set (α × β)) : Prop :=
  ∀ x₁ x₂ y, (x₁, y) ∈ F → (x₂, y) ∈ F → x₁ = x₂

/-- In an affine plane, `lineFamilyRank (linePencil p \ d.1) = 2`. -/
lemma lineFamilyRank_linePencil_sdiff_dir (hAP : IsAffinePlane X) (p : X) (d : Boundary X) :
    lineFamilyRank (linePencil p \ d.1) = 2 := by
  obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP d
  set L₁ := dirLine p d₁
  set L₂ := dirLine p d₂
  have hL₁_mem : L₁ ∈ linePencil p \ d.1 :=
    ⟨⟨dirLine_isLine p d₁, mem_dirLine p d₁⟩, fun hm =>
      hd₁ (Boundary.eq_of_mem_mem (dirLine_mem p d₁) hm)⟩
  have hL₂_mem : L₂ ∈ linePencil p \ d.1 :=
    ⟨⟨dirLine_isLine p d₂, mem_dirLine p d₂⟩, fun hm =>
      hd₂ (Boundary.eq_of_mem_mem (dirLine_mem p d₂) hm)⟩
  have hne12 : L₁ ≠ L₂ := fun heq =>
    h12 (Boundary.eq_of_mem_mem (L := L₁) (dirLine_mem p d₁) (by rw [heq]; exact dirLine_mem p d₂))
  have hne0 : linePencil p \ d.1 ≠ ∅ := Set.Nonempty.ne_empty ⟨L₁, hL₁_mem⟩
  have hne1 : ¬ ∃ L : Set X, IsLine L ∧ linePencil p \ d.1 = {L} := by
    rintro ⟨L, _, hL⟩
    have h1 : L₁ = L := by rwa [hL, Set.mem_singleton_iff] at hL₁_mem
    have h2 : L₂ = L := by rwa [hL, Set.mem_singleton_iff] at hL₂_mem
    exact hne12 (h1.trans h2.symm)
  have hpara : IsParaconcurrentFamily (linePencil p \ d.1) := Or.inr ⟨p, fun L hL => hL.1.2⟩
  unfold lineFamilyRank
  rw [ite_eq_right hne0, ite_eq_right hne1, ite_eq_left ⟨hpara, L₁, hL₁_mem, L₂, hL₂_mem, hne12⟩]

/-- In an affine plane, `lineFamilyRank d.1 = 2`. -/
lemma lineFamilyRank_dir (hAP : IsAffinePlane X) (d : Boundary X) :
    lineFamilyRank d.1 = 2 := by
  obtain ⟨B, hBd⟩ := hAP.exists_base_with_vert_dir d
  have hV : line B.o B.w ∈ d.1 := hBd
  have hV' : B.vertLine hAP B.u ∈ d.1 := by
    rw [← hAP.direction_eq_of_mem hBd]
    exact ⟨(B.vertLine_spec hAP B.u).1, (B.vertLine_spec hAP B.u).2.2⟩
  have hne : line B.o B.w ≠ B.vertLine hAP B.u := fun heq =>
    B.isTriangle.not_mem_line_bc (heq ▸ (B.vertLine_spec hAP B.u).2.1)
  have hne0 : d.1 ≠ ∅ := Set.Nonempty.ne_empty ⟨_, hV⟩
  have hne1 : ¬ ∃ L : Set X, IsLine L ∧ d.1 = {L} := by
    rintro ⟨L, _, hL⟩
    have h1 : line B.o B.w = L := by rwa [hL, Set.mem_singleton_iff] at hV
    have h2 : B.vertLine hAP B.u = L := by rwa [hL, Set.mem_singleton_iff] at hV'
    exact hne (h1.trans h2.symm)
  have hpara : IsParaconcurrentFamily d.1 := Or.inl fun A hA C hC => by
    rw [← hAP.direction_eq_iff (d.isSpread.1 A hA) (d.isSpread.1 C hC),
      hAP.direction_eq_of_mem hA, hAP.direction_eq_of_mem hC]
  unfold lineFamilyRank
  simp [hne0, hne1, hpara, show ∃ A ∈ d.1, ∃ C ∈ d.1, A ≠ C from ⟨_, hV, _, hV', hne⟩]

/-- In an affine plane, `lineFamilyRank (linePencil p) = 2`. -/
lemma lineFamilyRank_linePencil (hAP : IsAffinePlane X) (p : X) :
    lineFamilyRank (linePencil p) = 2 := by
  obtain ⟨B⟩ := hAP.exists_base
  obtain ⟨d₁, d₂, _, _, _, _, h12, _, _⟩ :=
    exists_three_boundary_ne hAP (hAP.direction B.isLine_vertAxis)
  set L₁ := dirLine p d₁
  set L₂ := dirLine p d₂
  have hL₁ : L₁ ∈ linePencil p := ⟨dirLine_isLine p d₁, mem_dirLine p d₁⟩
  have hL₂ : L₂ ∈ linePencil p := ⟨dirLine_isLine p d₂, mem_dirLine p d₂⟩
  have hne12 : L₁ ≠ L₂ := fun heq =>
    h12 (Boundary.eq_of_mem_mem (L := L₁) (dirLine_mem p d₁) (by rw [heq]; exact dirLine_mem p d₂))
  have hne0 : linePencil p ≠ ∅ := Set.Nonempty.ne_empty ⟨L₁, hL₁⟩
  have hne1 : ¬ ∃ L : Set X, IsLine L ∧ linePencil p = {L} := by
    rintro ⟨L, _, hL⟩
    have h1 : L₁ = L := by rwa [hL, Set.mem_singleton_iff] at hL₁
    have h2 : L₂ = L := by rwa [hL, Set.mem_singleton_iff] at hL₂
    exact hne12 (h1.trans h2.symm)
  have hpara : IsParaconcurrentFamily (linePencil p) := Or.inr ⟨p, fun L hL => hL.2⟩
  unfold lineFamilyRank
  simp [hne0, hne1, hpara, show ∃ A ∈ linePencil p, ∃ C ∈ linePencil p, A ≠ C from
    ⟨L₁, hL₁, L₂, hL₂, hne12⟩]

/-- For concurrent lines `L, Λ`, `lineFamilyRank {L, Λ} = 2`. -/
lemma lineFamilyRank_pair_concurrent {L Λ : Set X} (hconc : Concurrent L Λ) :
    lineFamilyRank ({L, Λ} : Set (Set X)) = 2 := by
  have hne : L ≠ Λ := hconc.ne
  obtain ⟨p, hpL, hpΛ⟩ := hconc.2.2.exists
  have hne0 : ({L, Λ} : Set (Set X)) ≠ ∅ := Set.Nonempty.ne_empty ⟨L, Set.mem_insert _ _⟩
  have hne1 : ¬ ∃ M : Set X, IsLine M ∧ ({L, Λ} : Set (Set X)) = {M} := by
    rintro ⟨M, _, hM⟩
    have h1 : L = M := by
      have : L ∈ ({L, Λ} : Set (Set X)) := Set.mem_insert _ _
      rwa [hM, Set.mem_singleton_iff] at this
    have h2 : Λ = M := by
      have : Λ ∈ ({L, Λ} : Set (Set X)) := Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rwa [hM, Set.mem_singleton_iff] at this
    exact hne (h1.trans h2.symm)
  have hpara : IsParaconcurrentFamily ({L, Λ} : Set (Set X)) :=
    Or.inr ⟨p, fun _ hM => by rcases hM with rfl | rfl <;> assumption⟩
  unfold lineFamilyRank
  rw [ite_eq_right hne0, ite_eq_right hne1,
    ite_eq_left ⟨hpara, L, Set.mem_insert _ _, Λ,
      Set.mem_insert_of_mem _ (Set.mem_singleton _), hne⟩]

/-- If `v ≠ h`, then `lineFamilyRank (v.1 ∪ h.1) = 3`. -/
lemma lineFamilyRank_union_dirs (hAP : IsAffinePlane X) {v h : Boundary X} (hvh : v ≠ h) :
    lineFamilyRank (v.1 ∪ h.1) = 3 := by
  obtain ⟨B, hBh, hBv⟩ := IsAffinePlane.exists_base_with_directions hvh.symm
  have hH_mem : line B.o B.u ∈ v.1 ∪ h.1 := Or.inr hBh
  have hV_mem : line B.o B.w ∈ v.1 ∪ h.1 := Or.inl hBv
  have hV'_mem : B.vertLine hAP B.u ∈ v.1 ∪ h.1 :=
    Or.inl (by rw [← hAP.direction_eq_of_mem hBv]; exact ⟨(B.vertLine_spec hAP B.u).1,
      (B.vertLine_spec hAP B.u).2.2⟩)
  have hne0 : v.1 ∪ h.1 ≠ ∅ := Set.Nonempty.ne_empty ⟨_, hH_mem⟩
  have hne1 : ¬ ∃ M : Set X, IsLine M ∧ v.1 ∪ h.1 = {M} := by
    rintro ⟨M, _, hM⟩
    have h1 : line B.o B.u = M := by rwa [hM, Set.mem_singleton_iff] at hH_mem
    have h2 : line B.o B.w = M := by rwa [hM, Set.mem_singleton_iff] at hV_mem
    exact B.horizAxis_ne_vertAxis (h1.trans h2.symm)
  have hnot_para : ¬ IsParaconcurrentFamily (v.1 ∪ h.1) := by
    rintro (hpar | ⟨c, hc⟩)
    · exact B.not_isParallel_horizAxis_vertAxis (hpar _ hH_mem _ hV_mem)
    · have hc1 : c ∈ line B.o B.w := hc _ hV_mem
      have hc2 : c ∈ B.vertLine hAP B.u := hc _ hV'_mem
      have hdisj : line B.o B.w ∩ B.vertLine hAP B.u = ∅ := by
        rcases (hAP.isParallel_iff B.isLine_vertAxis (B.vertLine_spec hAP B.u).1).mp
          (isParallel_symm (B.vertLine_spec hAP B.u).2.2) with heq | hd
        · exact (B.isTriangle.not_mem_line_bc (heq ▸ (B.vertLine_spec hAP B.u).2.1)).elim
        · exact hd
      exact not_mem_of_inter_eq_empty hdisj hc1 hc2
  unfold lineFamilyRank
  simp [hne0, hne1, hnot_para]

/-- In an affine plane, `lineFamilyRank (allLines X) = 3`. -/
lemma lineFamilyRank_allLines (hAP : IsAffinePlane X) :
    lineFamilyRank (allLines X) = 3 := by
  obtain ⟨B⟩ := hAP.exists_base
  have hne0 : allLines X ≠ ∅ := Set.Nonempty.ne_empty ⟨line B.o B.u, B.isLine_horizAxis⟩
  have hne1 : ¬ ∃ M : Set X, IsLine M ∧ allLines X = {M} := by
    rintro ⟨M, _, hM⟩
    have h1 : line B.o B.u = M := by
      have : line B.o B.u ∈ allLines X := B.isLine_horizAxis
      rwa [hM, Set.mem_singleton_iff] at this
    have h2 : line B.o B.w = M := by
      have : line B.o B.w ∈ allLines X := B.isLine_vertAxis
      rwa [hM, Set.mem_singleton_iff] at this
    exact B.horizAxis_ne_vertAxis (h1.trans h2.symm)
  have hnot_para : ¬ IsParaconcurrentFamily (allLines X) := by
    rintro (hpar | ⟨c, hc⟩)
    · exact B.not_isParallel_horizAxis_vertAxis
        (hpar _ B.isLine_horizAxis _ B.isLine_vertAxis)
    · have hc1 : c ∈ line B.o B.u := hc _ B.isLine_horizAxis
      have hc2 : c ∈ line B.o B.w := hc _ B.isLine_vertAxis
      have hc3 : c ∈ line B.u B.w := hc _ ⟨B.u, B.w, B.isTriangle.ne_ac, rfl⟩
      have hco : c = B.o :=
        (hAP.existsUnique_inter_of_not_isParallel B.isLine_horizAxis B.isLine_vertAxis
          B.not_isParallel_horizAxis_vertAxis).unique ⟨hc1, hc2⟩
          ⟨refl_left B.o B.u, refl_left B.o B.w⟩
      exact B.isTriangle.not_mem_line_ac (hco ▸ hc3)
  unfold lineFamilyRank
  simp [hne0, hne1, hnot_para]

/-- Transport `IsDiagScale` along a `TernarEquiv`. -/
lemma ternarEquiv_isDiagScale {R R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (e : TernarEquiv M M') (h : M'.IsDiagScale) : M.IsDiagScale := by
  have heT : ∀ u v w, e (M.T u v w) = M'.T (e u) (e v) (e w) := e.map_T
  have heplus : ∀ u v, e (M.plus u v) = M'.plus (e u) (e v) := fun u v => by
    simp only [Ternar.plus, heT, e.map_one]
  have hedot : ∀ u v, e (M.dot u v) = M'.dot (e u) (e v) := fun u v => by
    simp only [Ternar.dot, heT, e.map_zero]
  have helSub : ∀ u v, e (M.lSub u v) = M'.lSub (e u) (e v) := fun u v => by
    apply M'.lSub_unique
    rw [← heplus, M.plus_lSub]
  intro a b c x
  apply e.toEquiv.injective
  simp only [heplus, hedot, helSub]
  exact h (e a) (e b) (e c) (e x)

/-- In an affine plane, a base `(X, B)` is diagonal-scale iff `(dir(diag), line u e) ∈ T_X`. -/
lemma AffineBase.isDiagScale_iff_mem_hyperscaleTrace (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsDiagScale hAP ↔
      (hAP.direction (B.isLine_diag hAP), line B.u (B.diunit hAP)) ∈ hyperscaleTrace X := by
  have hp := B.isParallelogram_diunit hAP
  have hue_line : IsLine (line B.u (B.diunit hAP)) :=
    ⟨B.u, B.diunit hAP, hp.isTriangle_abd.ne_ac, rfl⟩
  have hnot_par_diag_ue : ¬ IsParallel (B.diag hAP) (line B.u (B.diunit hAP)) := fun hpar =>
    B.not_isParallel_diag_vertAxis hAP (hAP.isParallel_trans (B.isLine_diag hAP) hue_line
      B.isLine_vertAxis hpar (isParallel_symm (by simpa [line_comm] using hp.2.2.1)))
  constructor
  · intro hDS
    refine ⟨hue_line, fun hm => hnot_par_diag_ue (isParallel_symm hm.2),
      fun D hD x hxD y hyD hxue hyue => ?_⟩
    set M := B.toTernar hAP
    set Φ := B.coordChartEquiv hAP
    have h3 : ∃ c : B.diag hAP, c ≠ M.zero ∧ c ≠ M.one := by
      have hlong := hAP.isLong_three (B.diag hAP) (B.isLine_diag hAP)
      obtain ⟨z, hz, hzo, hze⟩ := exists_third_point_of_three_le_mk (by
        simpa [AffineBase.diag] using hlong)
      exact ⟨⟨z, hz⟩, fun h => hzo (congrArg Subtype.val h),
        fun h => hze (congrArg Subtype.val h)⟩
    have hue_eq : B.coordChart hAP '' line B.u (B.diunit hAP) = TernarPlane.vertLine M M.one := by
      have h1 : line B.u (B.diunit hAP) = B.vertLine hAP B.u :=
        parallelThrough_unique hAP B.isLine_vertAxis hue_line (refl_left _ _)
          (isParallel_symm (by simpa [line_comm] using hp.2.2.1))
      have h2 : B.vertLine hAP B.u = B.vertLine hAP (B.eDiag hAP).1 := by
        have hu_x : B.coordX hAP B.u = B.eDiag hAP := congrArg Prod.fst (B.coordChart_u hAP)
        exact (B.vertLine_eq_of_mem hAP (hu_x ▸ B.coordX_mem_vertLine hAP B.u)).symm
      ext ⟨a, b⟩
      simp only [Set.mem_image, TernarPlane.vertLine]
      constructor
      · rintro ⟨p, hpue, hpab⟩
        rw [h1, h2, B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hpue
        have ha : a = B.coordX hAP p := (congrArg Prod.fst hpab).symm
        exact ha.trans hpue
      · intro ha
        refine ⟨(B.coordChart hAP).symm (a, b), ?_, Equiv.apply_symm_apply _ _⟩
        rw [h1, h2, B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)]
        change ((B.coordChart hAP) ((B.coordChart hAP).symm (a, b))).1 = M.one
        rw [Equiv.apply_symm_apply]
        exact ha
    have hmk : ∀ z : B.diag hAP, z ≠ M.one →
        ∃ A : LinerEquiv X X, line B.u (B.diunit hAP) ⊆ fixSet A ∧ A B.o = z.1 ∧
          A '' B.diag hAP = B.diag hAP := by
      intro z hz1
      have hze : z.1 ≠ B.diunit hAP := fun heq => hz1 (Subtype.ext heq)
      obtain ⟨A, ⟨hAo_diag, hA_fix⟩, hAo⟩ := hDS z.1 z.2 hze
      have hAe : A (B.diunit hAP) = B.diunit hAP := hA_fix (refl_right _ _)
      have hA_diag : A '' B.diag hAP = B.diag hAP := by
        rw [AffineBase.diag, A.image_line, hAo, hAe]
        exact (B.isLine_diag hAP).line_eq z.2 (B.diunit_mem_diag hAP) hze
      exact ⟨A, hA_fix, hAo, hA_diag⟩
    set px := Φ x
    set py := Φ y
    have hx1 : px.1 ≠ M.one := fun h => by
      have hmem : B.coordChart hAP x ∈ B.coordChart hAP '' line B.u (B.diunit hAP) := by
        rw [hue_eq]; exact h
      rcases hmem with ⟨z, hz, hzx⟩
      exact hxue ((B.coordChart hAP).injective hzx ▸ hz)
    have hy1 : py.1 ≠ M.one := fun h => by
      have hmem : B.coordChart hAP y ∈ B.coordChart hAP '' line B.u (B.diunit hAP) := by
        rw [hue_eq]; exact h
      rcases hmem with ⟨z, hz, hzy⟩
      exact hyue ((B.coordChart hAP).injective hzy ▸ hz)
    obtain ⟨Ax, hAx_fix, hAx_o, hAx_diag⟩ := hmk px.1 hx1
    obtain ⟨Ay, hAy_fix, hAy_o, hAy_diag⟩ := hmk py.1 hy1
    set A := Ay * Ax⁻¹
    have hA_fix : line B.u (B.diunit hAP) ⊆ fixSet A := fun z hz => by
      rw [mem_fixSet, LinerEquiv.mul_apply, LinerEquiv.inv_apply]
      have h1 : Ax.symm z = z := Ax.toEquiv.symm_apply_eq.mpr (hAx_fix hz).symm
      rw [h1, hAy_fix hz]
    have hA_diag : A '' B.diag hAP = B.diag hAP := by
      rw [LinerEquiv.mul_image]
      have hinv_diag : (Ax⁻¹ : LinerEquiv X X) '' B.diag hAP = B.diag hAP := by
        apply Set.image_injective.mpr (fun _ _ h => Ax.toEquiv.injective h)
        change Ax '' ((Ax⁻¹ : LinerEquiv X X) '' B.diag hAP) = Ax '' B.diag hAP
        rw [← LinerEquiv.mul_image, mul_inv_cancel, LinerEquiv.one_image, hAx_diag]
      rw [hinv_diag, hAy_diag]
    have hA_ue : A '' line B.u (B.diunit hAP) = line B.u (B.diunit hAP) := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; rwa [hA_fix hw]
      · intro hz; exact ⟨z, hz, hA_fix hz⟩
    have hA_D : A '' D = D := by
      have hpar1 : IsParallel (A '' D) (B.diag hAP) := hA_diag ▸ A.isParallel_image hD.2
      have hpar2 : IsParallel (A '' D) D :=
        hAP.isParallel_trans ((A.isLine_image_iff D).mpr hD.1) (B.isLine_diag hAP) hD.1
          hpar1 (isParallel_symm hD.2)
      have hnot_par_Due : ¬ IsParallel D (line B.u (B.diunit hAP)) := fun hpar =>
        hnot_par_diag_ue (hAP.isParallel_trans (B.isLine_diag hAP) hD.1 hue_line
          (isParallel_symm hD.2) hpar)
      obtain ⟨q, hqD, hque⟩ := (hAP.existsUnique_inter_of_not_isParallel hD.1 hue_line
        hnot_par_Due).exists
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((A.isLine_image_iff D).mpr hD.1)) (isFlat_of_isLine hD.1)
        ⟨q, ⟨q, hqD, hA_fix hque⟩, hqD⟩).mp hpar2
    have hA_Vx : A '' B.vertLine hAP x = B.vertLine hAP y := by
      have hpar1 : IsParallel (B.vertLine hAP x) (line B.u (B.diunit hAP)) :=
        hAP.isParallel_trans (B.vertLine_spec hAP x).1 B.isLine_vertAxis hue_line
          (B.vertLine_spec hAP x).2.2 (by simpa [line_comm] using hp.2.2.1)
      have hpar2 : IsParallel (A '' B.vertLine hAP x) (line B.u (B.diunit hAP)) :=
        hA_ue ▸ A.isParallel_image hpar1
      have hpar3 : IsParallel (A '' B.vertLine hAP x) (line B.o B.w) :=
        hAP.isParallel_trans ((A.isLine_image_iff _).mpr (B.vertLine_spec hAP x).1)
          hue_line B.isLine_vertAxis hpar2 (isParallel_symm (by simpa [line_comm] using hp.2.2.1))
      have hApx : A px.1.1 = py.1.1 := by
        rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply]
        have h1 : Ax.symm px.1.1 = B.o := Ax.toEquiv.symm_apply_eq.mpr hAx_o.symm
        rw [h1, hAy_o]
      have hpy_mem : py.1.1 ∈ A '' B.vertLine hAP x :=
        ⟨px.1.1, B.coordX_mem_vertLine hAP x, hApx⟩
      have hVy_eq : B.vertLine hAP y = B.vertLine hAP py.1.1 :=
        (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP y)).symm
      rw [hVy_eq]
      exact parallelThrough_unique hAP B.isLine_vertAxis
        ((A.isLine_image_iff _).mpr (B.vertLine_spec hAP x).1) hpy_mem hpar3
    refine ⟨A, ?_, hA_fix⟩
    have hAx_D : A x ∈ D := hA_D ▸ ⟨x, hxD, rfl⟩
    have hAx_Vy : A x ∈ B.vertLine hAP y := hA_Vx ▸ ⟨x, (B.vertLine_spec hAP x).2.1, rfl⟩
    have hnot_par_DVy : ¬ IsParallel D (B.vertLine hAP y) := fun hpar =>
      B.not_isParallel_diag_vertAxis hAP (hAP.isParallel_trans (B.isLine_diag hAP) hD.1
        B.isLine_vertAxis (isParallel_symm hD.2) (hAP.isParallel_trans hD.1
          (B.vertLine_spec hAP y).1 B.isLine_vertAxis hpar (B.vertLine_spec hAP y).2.2))
    exact (hAP.existsUnique_inter_of_not_isParallel hD.1 (B.vertLine_spec hAP y).1
      hnot_par_DVy).unique ⟨hAx_D, hAx_Vy⟩ ⟨hyD, (B.vertLine_spec hAP y).2.1⟩
  · intro hpair z hz hze
    have ho_ue : B.o ∉ line B.u (B.diunit hAP) := fun hm =>
      not_mem_of_inter_eq_empty hp.inter_bc_ad (refl_left B.o B.w) hm
    have hz_ue : z ∉ line B.u (B.diunit hAP) := fun hm =>
      hze ((hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP) hue_line
        hnot_par_diag_ue).unique ⟨hz, hm⟩ ⟨B.diunit_mem_diag hAP, refl_right _ _⟩)
    obtain ⟨A, hAo, hfix⟩ := hpair.2.2 (B.diag hAP) (hAP.mem_direction_self (B.isLine_diag hAP))
      B.o (B.o_mem_diag hAP) z hz ho_ue hz_ue
    exact ⟨A, ⟨hAo ▸ hz, hfix⟩, hAo⟩

end Helpers

section HyperscaleTraceClassification

variable {X : Type u} [Liner X]

/-- Theorem 33.6.36 (Hyperscale trace classification): For every affine plane `X`,
one of the following 10 cases holds:
(1) `(∘)` `(0, 0)`: `T_X = ∅`;
(2) `(•)` `(1, 1)`: `T_X = {(d, L)}` with `L ∉ d`;
(3) `(|)` `(1, 2)`: `T_X = {d} × (linePencil p \ d)`;
(4) `(-)` `(2, 1)`: `T_X = (∂X \ {d}) × {L}` with `L ∈ d`;
(5) `(\)` `(2, 2)`: `T_X` is an injective function with `dom[T_X] = ∂X \ {d}` and `rng[T_X] = d`;
(6) `(·.·)` `(2, 2)`: `T_X = {(L_‖, Λ), (Λ_‖, L)}` for concurrent lines `L, Λ`;
(7) `(#)` `(2, 3)`: `T_X = ({h} × v) ∪ ({v} × h)` for distinct directions `v, h`;
(8) `(··/··)` `(2, 2)`: `F_X` is an involution of size 10 and
    `T_X = {(d, L) ∈ ∂X × linePencil p | (d, L_‖) ∈ F_X}` for some `p`;
(9) `(//)` `(2, 3)`: `F_X` is an involution of size 10 and
    `T_X = {(d, L) ∈ ∂X × ℒ_X | (d, L_‖) ∈ F_X}`;
(10) `(⧄)` `(2, 3)`: `T_X = {(d, L) | IsLine L ∧ L ∉ d}`. -/
theorem hyperscaleTrace_cases (hAP : IsAffinePlane X)
    (hSmall7 : ¬ IsLong X 7 → IsDesarguesian X) :
    (hyperscaleTraceRank X = (0, 0) ∧ hyperscaleTrace X = ∅) ∨
    (hyperscaleTraceRank X = (1, 1) ∧
      ∃ (d : Boundary X) (L : Set X), IsLine L ∧ L ∉ d.1 ∧ hyperscaleTrace X = {(d, L)}) ∨
    (hyperscaleTraceRank X = (1, 2) ∧
      ∃ (d : Boundary X) (p : X),
        hyperscaleTrace X = {q | q.1 = d ∧ q.2 ∈ linePencil p ∧ q.2 ∉ d.1}) ∨
    (hyperscaleTraceRank X = (2, 1) ∧
      ∃ (d : Boundary X) (L : Set X), L ∈ d.1 ∧
        hyperscaleTrace X = {q | q.1 ≠ d ∧ q.2 = L}) ∨
    (hyperscaleTraceRank X = (2, 2) ∧
      ∃ d : Boundary X,
        IsRelFun (hyperscaleTrace X) ∧ IsRelInj (hyperscaleTrace X) ∧
        Prod.fst '' hyperscaleTrace X = {a | a ≠ d} ∧
        Prod.snd '' hyperscaleTrace X = d.1) ∨
    (hyperscaleTraceRank X = (2, 2) ∧
      ∃ (L Λ : Set X) (hL : IsLine L) (hΛ : IsLine Λ), Concurrent L Λ ∧
        hyperscaleTrace X = {(hAP.direction hL, Λ), (hAP.direction hΛ, L)}) ∨
    (hyperscaleTraceRank X = (2, 3) ∧
      ∃ v h : Boundary X, v ≠ h ∧
        hyperscaleTrace X = {q | (q.1 = h ∧ q.2 ∈ v.1) ∨ (q.1 = v ∧ q.2 ∈ h.1)}) ∨
    (hyperscaleTraceRank X = (2, 2) ∧
      IsRelInvolution (hyperscaleFigure X) ∧
      #(hyperscaleFigure X) = 10 ∧ #(Boundary X) = 10 ∧
      ∃ p : X, hyperscaleTrace X =
        {q | q.2 ∈ linePencil p ∧ ∃ d' : Boundary X, q.2 ∈ d'.1 ∧
          (q.1, d') ∈ hyperscaleFigure X}) ∨
    (hyperscaleTraceRank X = (2, 3) ∧
      IsRelInvolution (hyperscaleFigure X) ∧
      #(hyperscaleFigure X) = 10 ∧ #(Boundary X) = 10 ∧
      hyperscaleTrace X =
        {q | ∃ d' : Boundary X, q.2 ∈ d'.1 ∧ (q.1, d') ∈ hyperscaleFigure X}) ∨
    (hyperscaleTraceRank X = (2, 3) ∧
      hyperscaleTrace X = {q | IsLine q.2 ∧ q.2 ∉ q.1.1}) := by
  have hSmall5 : ¬ IsLong X 5 → IsDesarguesian X := fun h5 =>
    hSmall7 fun h7 => h5 fun L hL => le_trans (by norm_num) (h7 L hL)
  have hdom_eq : Prod.fst '' hyperscaleTrace X = Prod.fst '' hyperscaleFigure X := by
    ext d
    simp only [Set.mem_image, Prod.exists, hyperscaleFigure, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, L, hpair, rfl⟩
      exact ⟨a, hAP.direction hpair.1, ⟨L, hAP.mem_direction_self hpair.1, hpair⟩, rfl⟩
    · rintro ⟨a, d', ⟨L, _, hpair⟩, rfl⟩
      exact ⟨a, L, hpair, rfl⟩
  rcases hyperscaleFigure_cases hAP hSmall7 with
    ⟨hFrk, hF0⟩ | ⟨hFrk, h, v, hhv, hF1⟩ | ⟨hFrk, d, hF12⟩ |
    ⟨hFrk, d, hF21⟩ | ⟨hFrk, v, h, hvh, hF2⟩ | ⟨hFrk, hinv, hF10, hbd10⟩ | ⟨hFrk, hFall⟩
  · -- Case (∘): F_X = ∅
    left
    have hT0 : hyperscaleTrace X = ∅ := by
      ext ⟨d, L⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      have hmem : (d, hAP.direction hp.1) ∈ hyperscaleFigure X :=
        ⟨L, hAP.mem_direction_self hp.1, hp⟩
      rw [hF0] at hmem
      exact hmem
    have hdom0 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 0 :=
      (dirFamilyRank_eq_zero_iff _).mpr (by rw [hT0, Set.image_empty])
    have hrng0 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 0 :=
      (lineFamilyRank_eq_zero_iff _).mpr (by rw [hT0, Set.image_empty])
    exact ⟨Prod.ext hdom0 hrng0, hT0⟩
  · -- Case (•): F_X = {(h, v)}
    right; left
    have hhv_mem : (h, v) ∈ hyperscaleFigure X := hF1 ▸ Set.mem_singleton (h, v)
    rcases hhv_mem with ⟨L, hLv, hpairL⟩
    have hT1 : hyperscaleTrace X = {(h, L)} := by
      ext ⟨a, M⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hp
        have hfig : (a, hAP.direction hp.1) ∈ hyperscaleFigure X :=
          ⟨M, hAP.mem_direction_self hp.1, hp⟩
        rw [hF1, Set.mem_singleton_iff, Prod.mk.injEq] at hfig
        have ha : a = h := hfig.1
        have hMv : hAP.direction hp.1 = v := hfig.2
        subst a
        refine ⟨rfl, ?_⟩
        by_contra hML
        have hpar : IsParallel M L :=
          (hAP.direction_eq_iff hp.1 hpairL.1).mp (hMv.trans (hAP.direction_eq_of_mem hLv).symm)
        have hdisj : M ∩ L = ∅ := by
          rcases (hAP.isParallel_iff hp.1 hpairL.1).mp hpar with heq | hd
          · exact (hML heq).elim
          · exact hd
        have hsub := hyperscale_dir_of_two_parallel hAP hpairL hp (Set.inter_comm _ _ ▸ hdisj)
        have hne : h ≠ hAP.direction hpairL.1 := fun heq =>
          hpairL.2.1 (heq ▸ hAP.mem_direction_self hpairL.1)
        have hswap :=
          (isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace hAP hSmall5 hne hsub).2
        obtain ⟨D, hDh, _⟩ := (h.isSpread.2 h.nonempty_carrier.some).exists
        have hfig2 : (v, h) ∈ hyperscaleFigure X := by
          have h1 := hswap D hDh
          rw [hAP.direction_eq_of_mem hLv] at h1
          exact ⟨D, hDh, h1⟩
        rw [hF1, Set.mem_singleton_iff, Prod.mk.injEq] at hfig2
        exact hhv hfig2.1.symm
      · rintro ⟨rfl, rfl⟩; exact hpairL
    have hdom1 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 1 :=
      (dirFamilyRank_eq_one_iff _).mpr ⟨h, by rw [hT1, Set.image_singleton]⟩
    have hrng1 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 1 :=
      (lineFamilyRank_eq_one_iff _).mpr ⟨L, hpairL.1, by rw [hT1, Set.image_singleton]⟩
    exact ⟨Prod.ext hdom1 hrng1, h, L, hpairL.1, hpairL.2.1, hT1⟩
  · -- Case (|): F_X = {d} × (∂X \ {d})
    right; right; left
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP d
    obtain ⟨p, hpencil, _⟩ := hyperscale_pencil_of_two_dirs hAP h12
      (by rw [hF12]; exact ⟨rfl, hd₁⟩) (by rw [hF12]; exact ⟨rfl, hd₂⟩)
    have hT_eq : hyperscaleTrace X = {q | q.1 = d ∧ q.2 ∈ linePencil p ∧ q.2 ∉ d.1} := by
      ext ⟨a, L⟩
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hp
        have hfig : (a, hAP.direction hp.1) ∈ hyperscaleFigure X :=
          ⟨L, hAP.mem_direction_self hp.1, hp⟩
        rw [hF12] at hfig
        have ha : a = d := hfig.1
        subst a
        refine ⟨rfl, ⟨hp.1, ?_⟩, hp.2.1⟩
        by_contra hpL
        set B := parallelThrough hAP hp.1 p
        have hB_spec := parallelThrough_spec hAP hp.1 p
        have hB_not_d : B ∉ d.1 := fun hm => hp.2.1 (by
          rw [← hAP.direction_eq_of_mem hm]; exact ⟨hp.1, isParallel_symm hB_spec.2.2⟩)
        have hB_pair : (d, B) ∈ hyperscaleTrace X := hpencil B ⟨hB_spec.1, hB_spec.2.1⟩ hB_not_d
        have hdisj : L ∩ B = ∅ := by
          rcases (hAP.isParallel_iff hp.1 hB_spec.1).mp (isParallel_symm hB_spec.2.2) with heq | hd
          · exact (hpL (by rw [show L = B from heq]; exact hB_spec.2.1)).elim
          · exact hd
        have hsub := hyperscale_dir_of_two_parallel hAP hp hB_pair hdisj
        have hne : d ≠ hAP.direction hp.1 := fun heq => hp.2.1 (heq ▸ hAP.mem_direction_self hp.1)
        have hswap :=
          (isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace hAP hSmall5 hne hsub).2
        obtain ⟨D, hDd, _⟩ := (d.isSpread.2 d.nonempty_carrier.some).exists
        have hfig2 : (hAP.direction hp.1, d) ∈ hyperscaleFigure X := ⟨D, hDd, hswap D hDd⟩
        rw [hF12] at hfig2
        exact hne hfig2.1.symm
      · rintro ⟨rfl, hLp, hLd⟩
        exact hpencil L hLp hLd
    have hdom1 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 1 := by
      rw [hdom_eq]
      exact congrArg Prod.fst hFrk
    have hrng_eq : Prod.snd '' hyperscaleTrace X = linePencil p \ d.1 := by
      ext L
      simp only [Set.mem_image, Prod.exists, hT_eq, Set.mem_ofPred_eq, Set.mem_sdiff]
      exact ⟨fun ⟨_, _, ⟨_, h1, h2⟩, rfl⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨d, L, ⟨rfl, h1, h2⟩, rfl⟩⟩
    have hrng2 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 2 := by
      rw [hrng_eq]
      exact lineFamilyRank_linePencil_sdiff_dir hAP p d
    exact ⟨Prod.ext hdom1 hrng2, d, p, hT_eq⟩
  · -- Case (-) or (\): F_X = (∂X \ {d}) × {d}
    have hT_fun : IsRelFun (hyperscaleTrace X) := by
      intro a L Λ hL hΛ
      by_contra hne
      have hL_d : L ∈ d.1 := by
        have hfig : (a, hAP.direction hL.1) ∈ hyperscaleFigure X :=
          ⟨L, hAP.mem_direction_self hL.1, hL⟩
        rw [hF21] at hfig
        exact hfig.2 ▸ hAP.mem_direction_self hL.1
      have hΛ_d : Λ ∈ d.1 := by
        have hfig : (a, hAP.direction hΛ.1) ∈ hyperscaleFigure X :=
          ⟨Λ, hAP.mem_direction_self hΛ.1, hΛ⟩
        rw [hF21] at hfig
        exact hfig.2 ▸ hAP.mem_direction_self hΛ.1
      have hpar : IsParallel L Λ :=
        (hAP.direction_eq_iff hL.1 hΛ.1).mp
          ((hAP.direction_eq_of_mem hL_d).trans (hAP.direction_eq_of_mem hΛ_d).symm)
      have hdisj : L ∩ Λ = ∅ := by
        rcases (hAP.isParallel_iff hL.1 hΛ.1).mp hpar with heq | hd
        · exact (hne heq).elim
        · exact hd
      have hsub := hyperscale_dir_of_two_parallel hAP hL hΛ hdisj
      have hne_ad : a ≠ hAP.direction hL.1 := fun heq => hL.2.1 (heq ▸ hAP.mem_direction_self hL.1)
      have hswap :=
        (isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace hAP hSmall5 hne_ad hsub).2
      obtain ⟨D, hDa, _⟩ := (a.isSpread.2 a.nonempty_carrier.some).exists
      have hfig2 : (hAP.direction hL.1, a) ∈ hyperscaleFigure X := ⟨D, hDa, hswap D hDa⟩
      rw [hF21] at hfig2
      exact hne_ad (hfig2.2.trans (hAP.direction_eq_of_mem hL_d).symm)
    have hdom_T : Prod.fst '' hyperscaleTrace X = {a | a ≠ d} := by
      rw [hdom_eq]
      ext a
      simp only [Set.mem_image, Prod.exists, hF21, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, ⟨h, _⟩, rfl⟩ => h, fun h => ⟨a, d, ⟨h, rfl⟩, rfl⟩⟩
    have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 2 := by
      rw [hdom_eq]
      exact congrArg Prod.fst hFrk
    by_cases hinj : IsRelInj (hyperscaleTrace X)
    · -- Case (\): T_X is an injective function with dom = ∂X \ {d}, rng = d
      right; right; right; right; left
      have hrng_T : Prod.snd '' hyperscaleTrace X = d.1 := by
        ext Λ
        constructor
        · rintro ⟨⟨a, L⟩, hpair, rfl⟩
          have hfig : (a, hAP.direction hpair.1) ∈ hyperscaleFigure X :=
            ⟨L, hAP.mem_direction_self hpair.1, hpair⟩
          rw [hF21] at hfig
          exact hfig.2 ▸ hAP.mem_direction_self hpair.1
        · intro hΛd
          obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP d
          have hd₁_dom : d₁ ∈ Prod.fst '' hyperscaleTrace X := hdom_T ▸ hd₁
          have hd₂_dom : d₂ ∈ Prod.fst '' hyperscaleTrace X := hdom_T ▸ hd₂
          rcases hd₁_dom with ⟨⟨a₁, L₁⟩, hL₁, ha₁⟩
          dsimp only at ha₁; subst a₁
          rcases hd₂_dom with ⟨⟨a₂, L₂⟩, hL₂, ha₂⟩
          dsimp only at ha₂; subst a₂
          by_cases hΛ1 : Λ = L₁
          · exact ⟨(d₁, L₁), hL₁, hΛ1.symm⟩
          · by_cases hΛ2 : Λ = L₂
            · exact ⟨(d₂, L₂), hL₂, hΛ2.symm⟩
            · have hL₁d : L₁ ∈ d.1 := by
                have hf : (d₁, hAP.direction hL₁.1) ∈ hyperscaleFigure X :=
                  ⟨L₁, hAP.mem_direction_self hL₁.1, hL₁⟩
                rw [hF21] at hf; exact hf.2 ▸ hAP.mem_direction_self hL₁.1
              have hL₂d : L₂ ∈ d.1 := by
                have hf : (d₂, hAP.direction hL₂.1) ∈ hyperscaleFigure X :=
                  ⟨L₂, hAP.mem_direction_self hL₂.1, hL₂⟩
                rw [hF21] at hf; exact hf.2 ▸ hAP.mem_direction_self hL₂.1
              have hL₁_ne_L₂ : L₁ ≠ L₂ := fun heq => h12 (hinj d₁ d₂ L₁ hL₁ (heq ▸ hL₂))
              obtain ⟨x, hxL₂, _, _, _⟩ := hL₂.1.exists_two_ne
              have hnot_par : ¬ IsParallel (dirLine x d₁) Λ := fun hpar =>
                hd₁ (Boundary.eq_of_mem_mem (dirLine_mem x d₁) (by
                  rw [← hAP.direction_eq_of_mem hΛd]; exact ⟨dirLine_isLine x d₁, hpar⟩))
              obtain ⟨y, hyd₁, hyΛ⟩ := (hAP.existsUnique_inter_of_not_isParallel
                (dirLine_isLine x d₁) (d.isSpread.1 Λ hΛd) hnot_par).exists
              have hxL₁ : x ∉ L₁ := fun hxL₁ => hL₁_ne_L₂
                ((Boundary.existsUnique_line d x).unique ⟨hL₁d, hxL₁⟩ ⟨hL₂d, hxL₂⟩)
              have hyL₁ : y ∉ L₁ := fun hyL₁ => hΛ1
                ((Boundary.existsUnique_line d y).unique ⟨hΛd, hyΛ⟩ ⟨hL₁d, hyL₁⟩)
              obtain ⟨Ψ, hΨxy, hΨL₁⟩ := hL₁.2.2 (dirLine x d₁) (dirLine_mem x d₁)
                x (mem_dirLine x d₁) y hyd₁ hxL₁ hyL₁
              have hΨL₁_eq : Ψ '' L₁ = L₁ := by
                ext z; constructor
                · rintro ⟨u, hu, rfl⟩; rwa [hΨL₁ hu]
                · intro hz; exact ⟨z, hz, hΨL₁ hz⟩
              have hΨd : Ψ.mapBoundary d = d :=
                Boundary.eq_of_mem_mem (hΨL₁_eq ▸ Ψ.image_mem_mapBoundary hL₁d) hL₁d
              have hΨL₂ : Ψ '' L₂ = Λ :=
                (Boundary.existsUnique_line d y).unique
                  ⟨hΨd ▸ Ψ.image_mem_mapBoundary hL₂d, ⟨x, hxL₂, hΨxy⟩⟩ ⟨hΛd, hyΛ⟩
              have himg := hL₂.image Ψ
              rw [hΨL₂] at himg
              exact ⟨(Ψ.mapBoundary d₂, Λ), himg, rfl⟩
      have hrng2 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 2 := by
        rw [hrng_T]
        exact lineFamilyRank_dir hAP d
      exact ⟨Prod.ext hdom2 hrng2, d, hT_fun, hinj, hdom_T, hrng_T⟩
    · -- Case (-): T_X is not injective, so T_X = (∂X \ {d}) × {L}
      right; right; right; left
      unfold IsRelInj at hinj
      push Not at hinj
      obtain ⟨v₁, v₂, L, hv₁, hv₂, hv₁₂⟩ := hinj
      have hLd : L ∈ d.1 := by
        have hf : (v₁, hAP.direction hv₁.1) ∈ hyperscaleFigure X :=
          ⟨L, hAP.mem_direction_self hv₁.1, hv₁⟩
        rw [hF21] at hf; exact hf.2 ▸ hAP.mem_direction_self hv₁.1
      have hT_eq : hyperscaleTrace X = {q | q.1 ≠ d ∧ q.2 = L} := by
        ext ⟨w, M⟩
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hp
          have hwd : w ≠ d := fun heq => hp.2.1 (heq ▸ (by
            have hf : (w, hAP.direction hp.1) ∈ hyperscaleFigure X :=
              ⟨M, hAP.mem_direction_self hp.1, hp⟩
            rw [hF21] at hf; exact hf.2 ▸ hAP.mem_direction_self hp.1))
          have hwL : (w, L) ∈ hyperscaleTrace X := by
            by_cases hw1 : w = v₁
            · exact hw1 ▸ hv₁
            · by_cases hw2 : w = v₂
              · exact hw2 ▸ hv₂
              · obtain ⟨o, hoL, _, _, _⟩ := hv₁.1.exists_two_ne
                obtain ⟨x, hx2, hxo⟩ := (dirLine_isLine o v₂).exists_ne o
                have hxL : x ∉ L := fun hxL => by
                  have hEq : dirLine o v₂ = L := (dirLine_isLine o v₂).eq_of_mem_two hv₁.1
                    (mem_dirLine o v₂) hx2 hoL hxL hxo.symm
                  exact hv₂.2.1 (hEq ▸ dirLine_mem o v₂)
                have hnot_par : ¬ IsParallel (dirLine o w) (dirLine x v₁) := fun hpar =>
                  hw1 (Boundary.eq_of_mem_mem (dirLine_mem o w) (by
                    rw [← hAP.direction_eq_of_mem (dirLine_mem x v₁)]
                    exact ⟨dirLine_isLine o w, hpar⟩))
                obtain ⟨y, hyw, hyv₁⟩ := (hAP.existsUnique_inter_of_not_isParallel
                  (dirLine_isLine o w) (dirLine_isLine x v₁) hnot_par).exists
                have hyL : y ∉ L := fun hyL => by
                  have hyo : y = o := (hAP.existsUnique_inter_of_not_isParallel
                    (dirLine_isLine o w) hv₁.1 (fun hpar => hwd (Boundary.eq_of_mem_mem
                      (dirLine_mem o w) (by rw [← hAP.direction_eq_of_mem hLd]; exact
                        ⟨dirLine_isLine o w, hpar⟩)))).unique ⟨hyw, hyL⟩ ⟨mem_dirLine o w, hoL⟩
                  have ho_xv₁ : o ∈ dirLine x v₁ := hyo ▸ hyv₁
                  have hEq : dirLine o v₂ = dirLine x v₁ :=
                    (dirLine_isLine o v₂).eq_of_mem_two (dirLine_isLine x v₁)
                      (mem_dirLine o v₂) hx2 ho_xv₁ (mem_dirLine x v₁) hxo.symm
                  exact hv₁₂ (Boundary.eq_of_mem_mem (dirLine_mem x v₁) (hEq ▸ dirLine_mem o v₂))
                obtain ⟨Φ, hΦxy, hΦL⟩ := hv₁.2.2 (dirLine x v₁) (dirLine_mem x v₁)
                  x (mem_dirLine x v₁) y hyv₁ hxL hyL
                have hΦo : Φ o = o := hΦL hoL
                have hyo : y ≠ o := fun heq => hyL (heq ▸ hoL)
                have hΦ_v₂ : Φ '' dirLine o v₂ = dirLine o w := by
                  rw [← (dirLine_isLine o v₂).line_eq (mem_dirLine o v₂) hx2 hxo.symm,
                    Φ.image_line, hΦo, hΦxy,
                    (dirLine_isLine o w).line_eq (mem_dirLine o w) hyw hyo.symm]
                have hΦw : Φ.mapBoundary v₂ = w :=
                  Boundary.eq_of_mem_mem (hΦ_v₂ ▸ Φ.image_mem_mapBoundary (dirLine_mem o v₂))
                    (dirLine_mem o w)
                have hΦL_eq : Φ '' L = L := by
                  ext z; constructor
                  · rintro ⟨u, hu, rfl⟩; rwa [hΦL hu]
                  · intro hz; exact ⟨z, hz, hΦL hz⟩
                have himg := hv₂.image Φ
                rwa [hΦw, hΦL_eq] at himg
          exact ⟨hwd, hT_fun w M L hp hwL⟩
        · rintro ⟨hwd, hML⟩
          subst M
          by_cases hw1 : w = v₁
          · exact hw1 ▸ hv₁
          · by_cases hw2 : w = v₂
            · exact hw2 ▸ hv₂
            · obtain ⟨o, hoL, _, _, _⟩ := hv₁.1.exists_two_ne
              obtain ⟨x, hx2, hxo⟩ := (dirLine_isLine o v₂).exists_ne o
              have hxL : x ∉ L := fun hxL => by
                have hEq : dirLine o v₂ = L := (dirLine_isLine o v₂).eq_of_mem_two hv₁.1
                  (mem_dirLine o v₂) hx2 hoL hxL hxo.symm
                exact hv₂.2.1 (hEq ▸ dirLine_mem o v₂)
              have hnot_par : ¬ IsParallel (dirLine o w) (dirLine x v₁) := fun hpar =>
                hw1 (Boundary.eq_of_mem_mem (dirLine_mem o w) (by
                  rw [← hAP.direction_eq_of_mem (dirLine_mem x v₁)]
                  exact ⟨dirLine_isLine o w, hpar⟩))
              obtain ⟨y, hyw, hyv₁⟩ := (hAP.existsUnique_inter_of_not_isParallel
                (dirLine_isLine o w) (dirLine_isLine x v₁) hnot_par).exists
              have hyL : y ∉ L := fun hyL => by
                have hyo : y = o := (hAP.existsUnique_inter_of_not_isParallel
                  (dirLine_isLine o w) hv₁.1 (fun hpar => hwd (Boundary.eq_of_mem_mem
                    (dirLine_mem o w) (by rw [← hAP.direction_eq_of_mem hLd]; exact
                      ⟨dirLine_isLine o w, hpar⟩)))).unique ⟨hyw, hyL⟩ ⟨mem_dirLine o w, hoL⟩
                have ho_xv₁ : o ∈ dirLine x v₁ := hyo ▸ hyv₁
                have hEq : dirLine o v₂ = dirLine x v₁ :=
                  (dirLine_isLine o v₂).eq_of_mem_two (dirLine_isLine x v₁)
                    (mem_dirLine o v₂) hx2 ho_xv₁ (mem_dirLine x v₁) hxo.symm
                exact hv₁₂ (Boundary.eq_of_mem_mem (dirLine_mem x v₁) (hEq ▸ dirLine_mem o v₂))
              obtain ⟨Φ, hΦxy, hΦL⟩ := hv₁.2.2 (dirLine x v₁) (dirLine_mem x v₁)
                x (mem_dirLine x v₁) y hyv₁ hxL hyL
              have hΦo : Φ o = o := hΦL hoL
              have hyo : y ≠ o := fun heq => hyL (heq ▸ hoL)
              have hΦ_v₂ : Φ '' dirLine o v₂ = dirLine o w := by
                rw [← (dirLine_isLine o v₂).line_eq (mem_dirLine o v₂) hx2 hxo.symm,
                  Φ.image_line, hΦo, hΦxy,
                  (dirLine_isLine o w).line_eq (mem_dirLine o w) hyw hyo.symm]
              have hΦw : Φ.mapBoundary v₂ = w :=
                Boundary.eq_of_mem_mem (hΦ_v₂ ▸ Φ.image_mem_mapBoundary (dirLine_mem o v₂))
                  (dirLine_mem o w)
              have hΦL_eq : Φ '' L = L := by
                ext z; constructor
                · rintro ⟨u, hu, rfl⟩; rwa [hΦL hu]
                · intro hz; exact ⟨z, hz, hΦL hz⟩
              have himg := hv₂.image Φ
              rwa [hΦw, hΦL_eq] at himg
      have hrng1 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 1 := by
        refine (lineFamilyRank_eq_one_iff _).mpr ⟨L, hv₁.1, Set.ext fun M => ?_⟩
        simp only [Set.mem_image, Prod.exists, hT_eq, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, _, ⟨_, rfl⟩, rfl⟩; rfl
        · intro h
          rw [h]
          exact ⟨v₁, L, ⟨fun heq => hv₁.2.1 (heq ▸ hLd), rfl⟩, rfl⟩
      exact ⟨Prod.ext hdom2 hrng1, d, L, hLd, hT_eq⟩
  · -- Case (·.·) or (#): F_X = {(v, h), (h, v)}
    have hvh_mem : (v, h) ∈ hyperscaleFigure X := hF2 ▸ Set.mem_insert _ _
    have hhv_mem : (h, v) ∈ hyperscaleFigure X :=
      hF2 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hvh_mem with ⟨H, hHh, hpairH⟩
    rcases hhv_mem with ⟨V, hVv, hpairV⟩
    dsimp only at hHh hpairH hVv hpairV
    have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 2 := by
      rw [hdom_eq]; exact congrArg Prod.fst hFrk
    by_cases hT2 : hyperscaleTrace X = {(v, H), (h, V)}
    · -- Case (·.·)
      right; right; right; right; right; left
      have hnot_par : ¬ IsParallel V H := fun hpar =>
        hvh (Boundary.eq_of_mem_mem hVv (by rw [← hAP.direction_eq_of_mem hHh]; exact
          ⟨hpairV.1, hpar⟩))
      have hconc : Concurrent V H :=
        ⟨hpairV.1, hpairH.1, hAP.existsUnique_inter_of_not_isParallel hpairV.1 hpairH.1 hnot_par⟩
      have hrng_eq : Prod.snd '' hyperscaleTrace X = {V, H} := by
        rw [hT2, Set.image_pair, Set.pair_comm]
      have hrng2 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 2 := by
        rw [hrng_eq]; exact lineFamilyRank_pair_concurrent hconc
      refine ⟨Prod.ext hdom2 hrng2, V, H, hpairV.1, hpairH.1, hconc, ?_⟩
      rw [hAP.direction_eq_of_mem hVv, hAP.direction_eq_of_mem hHh]
      exact hT2
    · -- Case (#)
      right; right; right; right; right; right; left
      have hsub2 : ({(v, H), (h, V)} : Set (Boundary X × Set X)) ⊆ hyperscaleTrace X :=
        Set.pair_subset hpairH hpairV
      have hex : ∃ p ∈ hyperscaleTrace X, p ≠ (v, H) ∧ p ≠ (h, V) := by
        by_contra hall; push Not at hall
        apply hT2
        exact Set.Subset.antisymm (fun p hp => by
          by_cases h1 : p = (v, H)
          · exact Or.inl h1
          · exact Or.inr (hall p hp h1)) hsub2
      obtain ⟨⟨a, L⟩, hpairL, hne1, hne2⟩ := hex
      have hfigL : (a, hAP.direction hpairL.1) ∈ hyperscaleFigure X :=
        ⟨L, hAP.mem_direction_self hpairL.1, hpairL⟩
      rw [hF2] at hfigL
      have hTr : IsTranslationLiner X := by
        rcases hfigL with h1 | h2
        · rcases Prod.mk.inj h1 with ⟨rfl, hLh⟩
          have hLH : L ≠ H := fun heq => hne1 (Prod.ext rfl heq)
          have hdisj : L ∩ H = ∅ := by
            have hpar := (hAP.direction_eq_iff hpairL.1 hpairH.1).mp
              (hLh.trans (hAP.direction_eq_of_mem hHh).symm)
            rcases (hAP.isParallel_iff hpairL.1 hpairH.1).mp hpar with heq | hd
            · exact (hLH heq).elim
            · exact hd
          exact isTranslationLiner_of_two_parallel_hyperscale hAP hSmall5 hpairL hpairH hdisj
        · rcases Prod.mk.inj h2 with ⟨rfl, hLv⟩
          have hLV : L ≠ V := fun heq => hne2 (Prod.ext rfl heq)
          have hdisj : L ∩ V = ∅ := by
            have hpar := (hAP.direction_eq_iff hpairL.1 hpairV.1).mp
              (hLv.trans (hAP.direction_eq_of_mem hVv).symm)
            rcases (hAP.isParallel_iff hpairL.1 hpairV.1).mp hpar with heq | hd
            · exact (hLV heq).elim
            · exact hd
          exact isTranslationLiner_of_two_parallel_hyperscale hAP hSmall5 hpairL hpairV hdisj
      have hT_eq : hyperscaleTrace X = {q | (q.1 = h ∧ q.2 ∈ v.1) ∨ (q.1 = v ∧ q.2 ∈ h.1)} := by
        ext ⟨b, M⟩
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hp
          have hf : (b, hAP.direction hp.1) ∈ hyperscaleFigure X :=
            ⟨M, hAP.mem_direction_self hp.1, hp⟩
          rw [hF2] at hf
          rcases hf with h1 | h2
          · rcases Prod.mk.inj h1 with ⟨rfl, hMh⟩
            exact Or.inr ⟨rfl, hMh ▸ hAP.mem_direction_self hp.1⟩
          · rcases Prod.mk.inj h2 with ⟨rfl, hMv⟩
            exact Or.inl ⟨rfl, hMv ▸ hAP.mem_direction_self hp.1⟩
        · rintro (⟨rfl, hMv⟩ | ⟨rfl, hMh⟩)
          · obtain ⟨p, hpV, _, _, _⟩ := hpairV.1.exists_two_ne
            obtain ⟨q, hqM, _, _, _⟩ := (v.isSpread.1 M hMv).exists_two_ne
            obtain ⟨T, hT, hTpq⟩ := hTr p q
            have hTM : T '' V = M := (Boundary.existsUnique_line v q).unique
              ⟨hT.mapBoundary_eq hAP v ▸ T.image_mem_mapBoundary hVv, ⟨p, hpV, hTpq⟩⟩ ⟨hMv, hqM⟩
            have himg := hpairV.image T
            rwa [hT.mapBoundary_eq hAP _, hTM] at himg
          · obtain ⟨p, hpH, _, _, _⟩ := hpairH.1.exists_two_ne
            obtain ⟨q, hqM, _, _, _⟩ := (h.isSpread.1 M hMh).exists_two_ne
            obtain ⟨T, hT, hTpq⟩ := hTr p q
            have hTM : T '' H = M := (Boundary.existsUnique_line h q).unique
              ⟨hT.mapBoundary_eq hAP h ▸ T.image_mem_mapBoundary hHh, ⟨p, hpH, hTpq⟩⟩ ⟨hMh, hqM⟩
            have himg := hpairH.image T
            rwa [hT.mapBoundary_eq hAP _, hTM] at himg
      have hrng_eq : Prod.snd '' hyperscaleTrace X = v.1 ∪ h.1 := by
        ext M
        simp only [Set.mem_image, Prod.exists, hT_eq, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨_, _, (⟨_, hm⟩ | ⟨_, hm⟩), rfl⟩
          · exact Or.inl hm
          · exact Or.inr hm
        · rintro (hm | hm)
          · exact ⟨h, M, Or.inl ⟨rfl, hm⟩, rfl⟩
          · exact ⟨v, M, Or.inr ⟨rfl, hm⟩, rfl⟩
      have hrng3 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 3 := by
        rw [hrng_eq]; exact lineFamilyRank_union_dirs hAP hvh
      exact ⟨Prod.ext hdom2 hrng3, v, h, hvh, hT_eq⟩
  · -- Case (··/··) or (//): F_X is an involution of size 10
    have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 2 := by
      rw [hdom_eq]; exact congrArg Prod.fst hFrk
    have hF_ne : hyperscaleFigure X ≠ ∅ := by
      intro h0; simp [h0] at hF10
    obtain ⟨⟨v, h⟩, hvh_fig⟩ := Set.nonempty_iff_ne_empty.mpr hF_ne
    have hhv_fig : (h, v) ∈ hyperscaleFigure X := (hinv.2 v h).mp hvh_fig
    rcases hvh_fig with ⟨H, hHh, hpairH⟩
    rcases hhv_fig with ⟨V, hVv, hpairV⟩
    dsimp only at hHh hpairH hVv hpairV
    have hvh : v ≠ h := fun heq => hpairH.2.1 (heq ▸ hHh)
    have hnot_par : ¬ IsParallel H V := fun hpar =>
      hvh (Boundary.eq_of_mem_mem hVv (by rw [← hAP.direction_eq_of_mem hHh]; exact
        ⟨hpairV.1, isParallel_symm hpar⟩))
    obtain ⟨p, hpH, hpV⟩ := (hAP.existsUnique_inter_of_not_isParallel hpairH.1 hpairV.1
      hnot_par).exists
    have hdom_univ : Prod.fst '' hyperscaleFigure X = Set.univ := by
      have hcard_eq : #(Prod.fst '' hyperscaleFigure X) = #(Boundary X) := by
        have hbij : Function.Bijective (fun q : hyperscaleFigure X =>
            (⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ : Prod.fst '' hyperscaleFigure X)) := by
          constructor
          · intro ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ heq
            have ha : a₁ = a₂ := congrArg Subtype.val heq
            subst ha
            exact Subtype.ext (Prod.ext rfl (hinv.1 a₁ b₁ b₂ h₁ h₂))
          · rintro ⟨a, ⟨⟨_, b⟩, hab, rfl⟩⟩
            exact ⟨⟨(_, b), hab⟩, rfl⟩
        calc #(Prod.fst '' hyperscaleFigure X) = #(hyperscaleFigure X) :=
              (Cardinal.mk_congr (Equiv.ofBijective _ hbij)).symm
          _ = 10 := hF10
          _ = #(Boundary X) := hbd10.symm
      have hfin : Finite (Boundary X) :=
        Cardinal.lt_aleph0_iff_finite.mp (by rw [hbd10]; exact Cardinal.natCast_lt_aleph0)
      ext d
      simp only [Set.mem_univ, iff_true]
      by_contra hnot
      have hsub : Prod.fst '' hyperscaleFigure X ⊂ (Set.univ : Set (Boundary X)) :=
        Set.ssubset_univ_iff.mpr fun hu => hnot (hu ▸ Set.mem_univ d)
      have hlt : Nat.card (Prod.fst '' hyperscaleFigure X) <
          Nat.card (Set.univ : Set (Boundary X)) :=
        Set.Finite.card_lt_card (Set.toFinite _) hsub
      have heq_nat : Nat.card (Prod.fst '' hyperscaleFigure X) =
          Nat.card (Set.univ : Set (Boundary X)) := by
        simp only [Nat.card, hcard_eq, Cardinal.mk_univ]
      exact lt_irrefl _ (heq_nat ▸ hlt)
    have hpencil := linePencil_subset_rng_hyperscaleTrace_of_involution hAP hSmall5 hinv
      hdom_univ hVv hHh hpV hpH hpairH hpairV
    by_cases hrng_p : Prod.snd '' hyperscaleTrace X = linePencil p
    · -- Case (··/··)
      right; right; right; right; right; right; right; left
      have hrng2 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 2 := by
        rw [hrng_p]; exact lineFamilyRank_linePencil hAP p
      have hT_eq : hyperscaleTrace X =
          {q | q.2 ∈ linePencil p ∧ ∃ d' : Boundary X, q.2 ∈ d'.1 ∧
            (q.1, d') ∈ hyperscaleFigure X} := by
        ext ⟨a, L⟩
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hp
          exact ⟨hrng_p ▸ ⟨(a, L), hp, rfl⟩, hAP.direction hp.1, hAP.mem_direction_self hp.1,
            ⟨L, hAP.mem_direction_self hp.1, hp⟩⟩
        · rintro ⟨hLp, d', hLd', had'⟩
          obtain ⟨b, hbL⟩ := hpencil L hLp
          have hbd' : (b, d') ∈ hyperscaleFigure X := ⟨L, hLd', hbL⟩
          have hab : a = b := hinv.1 d' a b ((hinv.2 _ _).mp had') ((hinv.2 _ _).mp hbd')
          exact hab ▸ hbL
      exact ⟨Prod.ext hdom2 hrng2, hinv, hF10, hbd10, p, hT_eq⟩
    · -- Case (//)
      right; right; right; right; right; right; right; right; left
      have hsub_p : linePencil p ⊆ Prod.snd '' hyperscaleTrace X := fun L hLp => by
        obtain ⟨a, haL⟩ := hpencil L hLp
        exact ⟨(a, L), haL, rfl⟩
      have hex : ∃ L ∈ Prod.snd '' hyperscaleTrace X, L ∉ linePencil p := by
        by_contra hall; push Not at hall
        exact hrng_p (Set.Subset.antisymm hall hsub_p)
      obtain ⟨L, ⟨⟨a, M⟩, haL, hML⟩, hL_not_p⟩ := hex
      dsimp only at hML; subst M
      set L' := parallelThrough hAP haL.1 p
      have hL'_spec := parallelThrough_spec hAP haL.1 p
      obtain ⟨b, hbL'⟩ := hpencil L' ⟨hL'_spec.1, hL'_spec.2.1⟩
      have hdir_eq : hAP.direction hL'_spec.1 = hAP.direction haL.1 :=
        (hAP.direction_eq_iff hL'_spec.1 haL.1).mpr hL'_spec.2.2
      have hab : a = b := hinv.1 (hAP.direction haL.1) a b
        ((hinv.2 _ _).mp ⟨L, hAP.mem_direction_self haL.1, haL⟩)
        ((hinv.2 _ _).mp ⟨L', hdir_eq ▸ hAP.mem_direction_self hL'_spec.1, hbL'⟩)
      have hdisj : L ∩ L' = ∅ := by
        rcases (hAP.isParallel_iff haL.1 hL'_spec.1).mp (isParallel_symm hL'_spec.2.2) with heq | hd
        · exact (hL_not_p ⟨haL.1, by rw [show L = L' from heq]; exact hL'_spec.2.1⟩).elim
        · exact hd
      have hTr : IsTranslationLiner X :=
        isTranslationLiner_of_two_parallel_hyperscale hAP hSmall5 haL (hab ▸ hbL') hdisj
      have hT_eq : hyperscaleTrace X =
          {q | ∃ d' : Boundary X, q.2 ∈ d'.1 ∧ (q.1, d') ∈ hyperscaleFigure X} := by
        ext ⟨c, M⟩
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hp
          exact ⟨hAP.direction hp.1, hAP.mem_direction_self hp.1,
            ⟨M, hAP.mem_direction_self hp.1, hp⟩⟩
        · rintro ⟨d', hMd', hcd'⟩
          set M' := dirLine p d'
          obtain ⟨c', hc'M'⟩ := hpencil M' ⟨dirLine_isLine p d', mem_dirLine p d'⟩
          have hcc' : c = c' := hinv.1 d' c c'
            ((hinv.2 _ _).mp hcd') ((hinv.2 _ _).mp ⟨M', dirLine_mem p d', hc'M'⟩)
          obtain ⟨q, hqM, _, _, _⟩ := (d'.isSpread.1 M hMd').exists_two_ne
          obtain ⟨T, hT, hTpq⟩ := hTr p q
          have hTM' : T '' M' = M := (Boundary.existsUnique_line d' q).unique
            ⟨hT.mapBoundary_eq hAP d' ▸ T.image_mem_mapBoundary (dirLine_mem p d'),
              ⟨p, mem_dirLine p d', hTpq⟩⟩ ⟨hMd', hqM⟩
          have himg := (hcc' ▸ hc'M').image T
          rwa [hT.mapBoundary_eq hAP c, hTM'] at himg
      have hrng_all : Prod.snd '' hyperscaleTrace X = allLines X := by
        ext M
        simp only [Set.mem_image, Prod.exists, hT_eq, Set.mem_ofPred_eq, allLines]
        constructor
        · rintro ⟨_, _, ⟨d', hMd', _⟩, rfl⟩
          exact d'.isSpread.1 _ hMd'
        · intro hML
          set d' := hAP.direction hML
          have hd'_dom : d' ∈ Prod.fst '' hyperscaleFigure X := hdom_univ ▸ Set.mem_univ d'
          rcases hd'_dom with ⟨⟨_, c⟩, hd'c, rfl⟩
          exact ⟨c, M, ⟨d', hAP.mem_direction_self hML, (hinv.2 d' c).mp hd'c⟩, rfl⟩
      have hrng3 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 3 := by
        rw [hrng_all]; exact lineFamilyRank_allLines hAP
      exact ⟨Prod.ext hdom2 hrng3, hinv, hF10, hbd10, hT_eq⟩
  · -- Case (⧄): F_X = {(v, h) | v ≠ h}
    right; right; right; right; right; right; right; right; right
    have hDes : IsDesarguesian X := by
      obtain ⟨B⟩ := hAP.exists_base
      set v := hAP.direction B.isLine_vertAxis
      obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP v
      obtain ⟨p, hpencil, _⟩ := hyperscale_pencil_of_two_dirs hAP h12
        (by rw [hFall]; exact hd₁.symm) (by rw [hFall]; exact hd₂.symm)
      have hmem : (d₁, d₂) ∈ hyperscaleFigure X := hFall ▸ h12
      rcases hmem with ⟨L, _, hpairL⟩
      exact isDesarguesian_of_hyperscale_pencil_and_other hAP hSmall5 hd₁.symm hpairL hpencil
    have hT := (hyperscaleTrace_and_figure_of_isDesarguesian hAP hDes).1
    have hdom2 : dirFamilyRank (Prod.fst '' hyperscaleTrace X) = 2 := by
      rw [hdom_eq]; exact congrArg Prod.fst hFrk
    have hrng_all : Prod.snd '' hyperscaleTrace X = allLines X := by
      ext L
      simp only [Set.mem_image, Prod.exists, hT, Set.mem_ofPred_eq, allLines]
      constructor
      · rintro ⟨_, _, ⟨hL, _⟩, rfl⟩; exact hL
      · intro hL
        obtain ⟨d, _, _, hd, _, _, _, _, _⟩ := exists_three_boundary_ne hAP (hAP.direction hL)
        exact ⟨d, L, ⟨hL, fun hm => hd (hAP.direction_eq_of_mem hm).symm⟩, rfl⟩
    have hrng3 : lineFamilyRank (Prod.snd '' hyperscaleTrace X) = 3 := by
      rw [hrng_all]; exact lineFamilyRank_allLines hAP
    exact ⟨Prod.ext hdom2 hrng3, hT⟩

end HyperscaleTraceClassification

section ScaleTypeCoordinatization

variable {X : Type u} [Liner X]

/-- Definition 33.6.38: The 10 scale types of affine planes. -/
inductive ScaleType : Type
  | empty      -- (∘)
  | point      -- (•)
  | vert       -- (|)
  | horiz      -- (-)
  | diag       -- (\)
  | twoPoints  -- (·.·)
  | grid       -- (#)
  | invPencil  -- (··/··)
  | invFull    -- (//)
  | desarg     -- (⧄)
  deriving DecidableEq

/-- Definition 33.6.38: An affine plane `X` has scale type at least `t`. -/
def HasScaleTypeAtLeast (X : Type u) [Liner X] : ScaleType → Prop
  | .empty => True
  | .point => ∃ (d : Boundary X) (L : Set X), (d, L) ∈ hyperscaleTrace X
  | .vert => ∃ (d : Boundary X) (p : X),
      ∀ L ∈ linePencil p, L ∉ d.1 → (d, L) ∈ hyperscaleTrace X
  | .horiz => ∃ (d : Boundary X) (L : Set X), L ∈ d.1 ∧
      ∀ a : Boundary X, a ≠ d → (a, L) ∈ hyperscaleTrace X
  | .diag => ∃ (d : Boundary X) (F : Set (Boundary X × Set X)),
      F ⊆ hyperscaleTrace X ∧ IsRelFun F ∧ IsRelInj F ∧
      Prod.fst '' F = {a | a ≠ d} ∧ Prod.snd '' F = d.1
  | .twoPoints => ∃ (L Λ : Set X), Concurrent L Λ ∧
      ∃ (dL dΛ : Boundary X), L ∈ dL.1 ∧ Λ ∈ dΛ.1 ∧
        (dL, Λ) ∈ hyperscaleTrace X ∧ (dΛ, L) ∈ hyperscaleTrace X
  | .grid => ∃ v h : Boundary X, v ≠ h ∧
      (∀ V ∈ v.1, (h, V) ∈ hyperscaleTrace X) ∧ (∀ H ∈ h.1, (v, H) ∈ hyperscaleTrace X)
  | .invPencil => ∃ (F : Set (Boundary X × Boundary X)) (p : X),
      IsRelInvolution F ∧ Prod.fst '' F = Set.univ ∧
      ∀ (d d' : Boundary X) (L : Set X), L ∈ linePencil p → L ∈ d'.1 → (d, d') ∈ F →
        (d, L) ∈ hyperscaleTrace X
  | .invFull => ∃ F : Set (Boundary X × Boundary X),
      IsRelInvolution F ∧ Prod.fst '' F = Set.univ ∧
      ∀ (d d' : Boundary X) (L : Set X), L ∈ d'.1 → (d, d') ∈ F →
        (d, L) ∈ hyperscaleTrace X
  | .desarg => ∀ (d : Boundary X) (L : Set X), IsLine L → L ∉ d.1 →
      (d, L) ∈ hyperscaleTrace X

/-- Theorem 33.6.39 `(•)`: `X` has scale type at least `(•)` iff some ternar of `X` is linear
and associative-dot. -/
theorem hasScaleTypeAtLeast_point_iff (hAP : IsAffinePlane X) :
    HasScaleTypeAtLeast X .point ↔
    ∃ (R : Type u) (M : Ternar R), M.IsLinear ∧ M.IsAssocDot ∧ IsCoordinatizedBy hAP M := by
  constructor
  · rintro ⟨h, V, hpair⟩
    have hhv : h ≠ hAP.direction hpair.1 := fun heq =>
      hpair.2.1 (heq ▸ hAP.mem_direction_self hpair.1)
    obtain ⟨B, hBV⟩ := hAP.exists_base_with_vertAxis hpair.1
    dsimp only at hBV
    -- Pick u' on dirLine B.o h to get a base with horizAxis ∈ h and vertAxis = V
    obtain ⟨u', hu'h, hu'o⟩ := (dirLine_isLine B.o h).exists_ne B.o
    have hu'V : u' ∉ V := fun hu'V => by
      have hEq : dirLine B.o h = V := (dirLine_isLine B.o h).eq_of_mem_two hpair.1
        (mem_dirLine B.o h) hu'h (hBV ▸ refl_left B.o B.w) hu'V hu'o.symm
      exact hpair.2.1 (hEq ▸ dirLine_mem B.o h)
    have htri : IsTriangle u' B.o B.w := by
      have h1 : flatHull ({u', B.o, B.w} : Set X) = flatHull (insert u' (line B.o B.w)) := by
        rw [← flatHull_pair B.o B.w, flatHull_insert_flatHull]
      unfold IsTriangle
      rw [← rank_flatHull, h1]
      exact (isPlane_flatHull_insert B.isLine_vertAxis (hBV ▸ hu'V)).2
    let B' : AffineBase X := ⟨u', B.o, B.w, htri⟩
    have hHS : B'.IsHorizScale := (B'.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hline_ou' : line B.o u' = dirLine B.o h :=
        (dirLine_isLine B.o h).line_eq (mem_dirLine B.o h) hu'h hu'o.symm
      have hdir : hAP.direction B'.isLine_horizAxis = h :=
        hAP.direction_eq_of_mem (by simpa [B', hline_ou'] using dirLine_mem B.o h)
      simpa [B', hBV, hdir] using hpair)
    obtain ⟨hLin, hAD⟩ := ((B'.isHorizScale_tfae hAP).out 1 3).mp hHS
    exact ⟨B'.diag hAP, B'.toTernar hAP, hLin, hAD, B', ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, hLin, hAD, B, ⟨e⟩⟩
    have hHS : B.IsHorizScale :=
      ((B.isHorizScale_tfae hAP).out 3 1).mp
        (And.intro (ternarEquiv_isLinear e hLin) (ternarEquiv_isAssocDot e hAD))
    exact ⟨hAP.direction B.isLine_horizAxis, line B.o B.w,
      (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS⟩

/-- Theorem 33.6.39 `(-)`: `X` has scale type at least `(-)` iff some ternar of `X` is linear,
left-distributive, and associative. -/
theorem hasScaleTypeAtLeast_horiz_iff (hAP : IsAffinePlane X) :
    HasScaleTypeAtLeast X .horiz ↔
    ∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M := by
  constructor
  · rintro ⟨v, V, hVv, hall⟩
    have hV : IsLine V := v.isSpread.1 V hVv
    obtain ⟨B, hBV⟩ := hAP.exists_base_with_vertAxis hV
    have hdir_v : hAP.direction B.isLine_vertAxis = v := hAP.direction_eq_of_mem (hBV.symm ▸ hVv)
    have hdir_h_ne : hAP.direction B.isLine_horizAxis ≠ v := fun heq =>
      B.not_isParallel_horizAxis_vertAxis
        ((hAP.direction_eq_iff B.isLine_horizAxis B.isLine_vertAxis).mp (heq.trans hdir_v.symm))
    have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr
      (hBV.symm ▸ hall (hAP.direction B.isLine_horizAxis) hdir_h_ne)
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ := exists_three_boundary_ne hAP v
    have hV_sh : V ∈ shearTrace X :=
      mem_shearTrace_of_two_hyperscale_dirs hAP h12 (hall d₁ hd₁) (hall d₂ hd₂)
    have hVS : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr (hBV.symm ▸ hV_sh)
    obtain ⟨hLin, hLD, hAssoc⟩ :=
      ((B.isVertShear_and_isHorizScale_tfae hAP).out 3 1).mp (And.intro hVS hHS)
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hLD, hAssoc, B, ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, hLin, hLD, hAssoc, B, ⟨e⟩⟩
    obtain ⟨hVS, hHS⟩ := ((B.isVertShear_and_isHorizScale_tfae hAP).out 1 3).mp
      (And.intro (ternarEquiv_isLinear e hLin)
        (And.intro (ternarEquiv_isLeftDistrib e hLD)
          (And.intro (ternarEquiv_isAssocPlus e hAssoc.1) (ternarEquiv_isAssocDot e hAssoc.2))))
    have hpair0 : (hAP.direction B.isLine_horizAxis, line B.o B.w) ∈ hyperscaleTrace X :=
      (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS
    have hV_sh : line B.o B.w ∈ shearTrace X := (B.isVertShear_iff_mem_shearTrace hAP).mp hVS
    refine ⟨hAP.direction B.isLine_vertAxis, line B.o B.w,
      hAP.mem_direction_self B.isLine_vertAxis, fun a ha => ?_⟩
    set L := dirLine B.o a
    have hnot_par : ¬ IsParallel L (B.vertLine hAP B.u) := fun hpar =>
      ha (Boundary.eq_of_mem_mem (dirLine_mem B.o a) ⟨dirLine_isLine B.o a,
        hAP.isParallel_trans (dirLine_isLine B.o a) (B.vertLine_spec hAP B.u).1 B.isLine_vertAxis
          hpar (B.vertLine_spec hAP B.u).2.2⟩)
    obtain ⟨y, hyL, hyVu⟩ := (hAP.existsUnique_inter_of_not_isParallel
      (dirLine_isLine B.o a) (B.vertLine_spec hAP B.u).1 hnot_par).exists
    have hdisj : line B.u y ∩ line B.o B.w = ∅ := by
      have hsub : line B.u y ⊆ B.vertLine hAP B.u :=
        isFlat_of_isLine (B.vertLine_spec hAP B.u).1 B.u (B.vertLine_spec hAP B.u).2.1 y hyVu
      have hdisj_V : B.vertLine hAP B.u ∩ line B.o B.w = ∅ := by
        rcases (hAP.isParallel_iff (B.vertLine_spec hAP B.u).1 B.isLine_vertAxis).mp
          (B.vertLine_spec hAP B.u).2.2 with heq | hd
        · exact (B.isTriangle.not_mem_line_bc (heq ▸ (B.vertLine_spec hAP B.u).2.1)).elim
        · exact hd
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hz1 hz2 => not_mem_of_inter_eq_empty hdisj_V (hsub hz1) hz2
    obtain ⟨Φ, hΦuy, hΦV⟩ := hV_sh.2 B.u y hdisj
    have hΦo : Φ B.o = B.o := hΦV (refl_left B.o B.w)
    have hyo : y ≠ B.o := fun heq =>
      B.isTriangle.not_mem_line_bc (by
        have h1 : B.vertLine hAP B.u = line B.o B.w :=
          Eq.trans
            (parallelThrough_unique hAP B.isLine_vertAxis B.isLine_vertAxis
              (refl_left B.o B.w) (isParallel_refl (line B.o B.w)))
            (parallelThrough_unique hAP B.isLine_vertAxis (B.vertLine_spec hAP B.u).1
              (heq ▸ hyVu) (B.vertLine_spec hAP B.u).2.2).symm |>.symm
        exact h1 ▸ (B.vertLine_spec hAP B.u).2.1)
    have hΦH : Φ '' line B.o B.u = L := by
      rw [Φ.image_line, hΦo, hΦuy]
      exact (dirLine_isLine B.o a).line_eq (mem_dirLine B.o a) hyL hyo.symm
    have hΦa : Φ.mapBoundary (hAP.direction B.isLine_horizAxis) = a :=
      Boundary.eq_of_mem_mem
        (hΦH ▸ Φ.image_mem_mapBoundary (hAP.mem_direction_self _))
        (show L ∈ a.1 from dirLine_mem B.o a)
    have hΦV_eq : Φ '' line B.o B.w = line B.o B.w := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; rwa [hΦV hu]
      · intro hz; exact ⟨z, hz, hΦV hz⟩
    have himg := hpair0.image Φ
    rwa [hΦa, hΦV_eq] at himg

/-- Theorem 33.6.39 `(\)`: `X` has scale type at least `(\)` iff some ternar of `X` is linear,
associative-dot, and diagonal-scale. -/
theorem hasScaleTypeAtLeast_diag_iff (hAP : IsAffinePlane X) :
    HasScaleTypeAtLeast X .diag ↔
    ∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsAssocDot ∧ M.IsDiagScale ∧ IsCoordinatizedBy hAP M := by
  constructor
  · rintro ⟨v, F, hFsub, hFfun, hFinj, hFdom, hFrng⟩
    obtain ⟨h, d, _, hhv, hdv, _, hhd, _, _⟩ := exists_three_boundary_ne hAP v
    have hh_dom : h ∈ Prod.fst '' F := hFdom ▸ hhv
    have hd_dom : d ∈ Prod.fst '' F := hFdom ▸ hdv
    rcases hh_dom with ⟨⟨a₁, V⟩, hV_F, ha₁⟩
    dsimp only at ha₁; subst a₁
    rcases hd_dom with ⟨⟨a₂, E⟩, hE_F, ha₂⟩
    dsimp only at ha₂; subst a₂
    have hV_pair : (h, V) ∈ hyperscaleTrace X := hFsub hV_F
    have hE_pair : (d, E) ∈ hyperscaleTrace X := hFsub hE_F
    have hVv : V ∈ v.1 := hFrng ▸ ⟨(h, V), hV_F, rfl⟩
    have hEv : E ∈ v.1 := hFrng ▸ ⟨(d, E), hE_F, rfl⟩
    have hVE_ne : V ≠ E := fun heq => hhd (hFinj h d V hV_F (heq ▸ hE_F))
    obtain ⟨o, hoV, _, _, _⟩ := hV_pair.1.exists_two_ne
    have hnot_par_dE : ¬ IsParallel (dirLine o d) E := fun hpar =>
      hdv (Boundary.eq_of_mem_mem (dirLine_mem o d) (by
        rw [← hAP.direction_eq_of_mem hEv]; exact ⟨dirLine_isLine o d, hpar⟩))
    obtain ⟨e, hed, heE⟩ := (hAP.existsUnique_inter_of_not_isParallel
      (dirLine_isLine o d) hE_pair.1 hnot_par_dE).exists
    have hnot_par_hE : ¬ IsParallel (dirLine o h) E := fun hpar =>
      hhv (Boundary.eq_of_mem_mem (dirLine_mem o h) (by
        rw [← hAP.direction_eq_of_mem hEv]; exact ⟨dirLine_isLine o h, hpar⟩))
    obtain ⟨u, huh, huE⟩ := (hAP.existsUnique_inter_of_not_isParallel
      (dirLine_isLine o h) hE_pair.1 hnot_par_hE).exists
    have hnot_par_ehV : ¬ IsParallel (dirLine e h) V := fun hpar =>
      hhv (Boundary.eq_of_mem_mem (dirLine_mem e h) (by
        rw [← hAP.direction_eq_of_mem hVv]; exact ⟨dirLine_isLine e h, hpar⟩))
    obtain ⟨w, hwh, hwV⟩ := (hAP.existsUnique_inter_of_not_isParallel
      (dirLine_isLine e h) hV_pair.1 hnot_par_ehV).exists
    have hVE_disj : V ∩ E = ∅ := by
      have hpar := (hAP.direction_eq_iff hV_pair.1 hE_pair.1).mp
        ((hAP.direction_eq_of_mem hVv).trans (hAP.direction_eq_of_mem hEv).symm)
      rcases (hAP.isParallel_iff hV_pair.1 hE_pair.1).mp hpar with heq | hd
      · exact (hVE_ne heq).elim
      · exact hd
    have hou : o ≠ u := fun heq => not_mem_of_inter_eq_empty hVE_disj hoV (heq ▸ huE)
    have hoe : o ≠ e := fun heq => not_mem_of_inter_eq_empty hVE_disj hoV (heq ▸ heE)
    have hue : u ≠ e := fun heq => by
      have hEq : dirLine o h = dirLine o d :=
        (dirLine_isLine o h).eq_of_mem_two (dirLine_isLine o d)
          (mem_dirLine o h) huh (mem_dirLine o d) (heq ▸ hed) hou
      exact hhd (Boundary.eq_of_mem_mem (dirLine_mem o h) (hEq ▸ dirLine_mem o d))
    have how : o ≠ w := fun heq => by
      have hEq : dirLine o h = dirLine e h :=
        (Boundary.existsUnique_line h o).unique ⟨dirLine_mem o h, mem_dirLine o h⟩
          ⟨dirLine_mem e h, heq ▸ hwh⟩
      have he_oh : e ∈ dirLine o h := hEq ▸ mem_dirLine e h
      have hEq2 : dirLine o h = dirLine o d :=
        (dirLine_isLine o h).eq_of_mem_two (dirLine_isLine o d)
          (mem_dirLine o h) he_oh (mem_dirLine o d) hed hoe
      exact hhd (Boundary.eq_of_mem_mem (dirLine_mem o h) (hEq2 ▸ dirLine_mem o d))
    have hline_ow : line o w = V := hV_pair.1.line_eq hoV hwV how
    have hline_ou : line o u = dirLine o h :=
      (dirLine_isLine o h).line_eq (mem_dirLine o h) huh hou
    have hline_ue : line u e = E := hE_pair.1.line_eq huE heE hue
    have hline_oe : line o e = dirLine o d :=
      (dirLine_isLine o d).line_eq (mem_dirLine o d) hed hoe
    have huV : u ∉ V := fun huV => not_mem_of_inter_eq_empty hVE_disj huV huE
    have htri : IsTriangle u o w := by
      have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
        rw [← flatHull_pair o w, flatHull_insert_flatHull]
      unfold IsTriangle
      rw [← rank_flatHull, h1]
      exact (isPlane_flatHull_insert (hline_ow ▸ hV_pair.1) (hline_ow ▸ huV)).2
    let B : AffineBase X := ⟨u, o, w, htri⟩
    have hdiunit : B.diunit hAP = e := by
      have hpar_ow_ue : IsParallel (line o w) (line u e) := by
        rw [hline_ow, hline_ue]
        exact (hAP.direction_eq_iff hV_pair.1 hE_pair.1).mp
          ((hAP.direction_eq_of_mem hVv).trans (hAP.direction_eq_of_mem hEv).symm)
      have hpar_ou_we : IsParallel (line o u) (line w e) := by
        have hwe : line w e = dirLine e h :=
          (dirLine_isLine e h).line_eq hwh (mem_dirLine e h)
            (fun heq => not_mem_of_inter_eq_empty hVE_disj hwV (heq ▸ heE))
        rw [hline_ou, hwe]
        exact (hAP.direction_eq_iff (dirLine_isLine o h) (dirLine_isLine e h)).mp
          ((hAP.direction_eq_of_mem (dirLine_mem o h)).trans
            (hAP.direction_eq_of_mem (dirLine_mem e h)).symm)
      have hpara : IsParallelogram u o w e :=
        ⟨by simpa [line_comm] using hpar_ou_we,
          fun heq => htri.not_mem_line_ab (heq.symm ▸ refl_left w e),
          by simpa [line_comm] using hpar_ow_ue,
          fun heq => htri.not_mem_line_bc (heq.symm ▸ refl_left u e)⟩
      exact (B.existsUnique_diunit hAP).unique (B.isParallelogram_diunit hAP) hpara
    have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hdir : hAP.direction B.isLine_horizAxis = h :=
        hAP.direction_eq_of_mem (by simpa [B, hline_ou] using dirLine_mem o h)
      simpa [B, hline_ow, hdir] using hV_pair)
    obtain ⟨hLin, _⟩ := ((B.isHorizScale_tfae hAP).out 1 3).mp hHS
    have hDS : B.IsDiagScale hAP := (B.isDiagScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hdir : hAP.direction (B.isLine_diag hAP) = d :=
        hAP.direction_eq_of_mem
        (by simpa [B, AffineBase.diag, hdiunit, hline_oe] using (dirLine_mem o d))
      rw [hdir, hdiunit]
      exact hline_ue.symm ▸ hE_pair)
    obtain ⟨hLin', hAD', hDS'⟩ :=
      ((B.isHorizScale_and_isDiagScale_tfae hAP).out 1 3).mp (And.intro hHS hDS)
    exact ⟨B.diag hAP, B.toTernar hAP, hLin', hAD', hDS', B, ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, hLin, hAD, hDS, B, ⟨e⟩⟩
    set M' := B.toTernar hAP
    have hLin' : M'.IsLinear := ternarEquiv_isLinear e hLin
    have hAD' : M'.IsAssocDot := ternarEquiv_isAssocDot e hAD
    have hDS' : M'.IsDiagScale := ternarEquiv_isDiagScale e hDS
    obtain ⟨hHS, hDS_B⟩ := ((B.isHorizScale_and_isDiagScale_tfae hAP).out 3 1).mp
      (And.intro hLin' (And.intro hAD' hDS'))
    have hpair0 : (hAP.direction B.isLine_horizAxis, line B.o B.w) ∈ hyperscaleTrace X :=
      (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS
    have hpair1 : (hAP.direction (B.isLine_diag hAP), line B.u (B.diunit hAP)) ∈
        hyperscaleTrace X :=
      (B.isDiagScale_iff_mem_hyperscaleTrace hAP).mp hDS_B
    set v := hAP.direction B.isLine_vertAxis
    -- Group inverse on M'*
    have hdot_one_left : ∀ a, M'.dot M'.one a = a := fun a => (M'.operations_properties.2.2.1.1 a).1
    have hdot_one_right : ∀ a, M'.dot a M'.one = a :=
      fun a => (M'.operations_properties.2.2.1.1 a).2
    have hdot_zero_right : ∀ a, M'.dot a M'.zero = M'.zero :=
      fun a => (M'.operations_properties.2.2.1.2.1 a).1
    let inv : B.diag hAP → B.diag hAP := fun a =>
      open Classical in
      if ha : a = M'.zero then M'.zero
      else Classical.choose (M'.operations_properties.2.2.1.2.2 a ha M'.one).2.exists
    have hdot_inv : ∀ {a}, a ≠ M'.zero → M'.dot a (inv a) = M'.one := by
      intro a ha; simp only [inv, dite_eq_right ha]
      exact Classical.choose_spec (M'.operations_properties.2.2.1.2.2 a ha M'.one).2.exists
    have hinv_ne_zero : ∀ {a}, a ≠ M'.zero → inv a ≠ M'.zero := by
      intro a ha h0; have h1 := hdot_inv ha; rw [h0, hdot_zero_right] at h1
      exact M'.zero_ne_one h1
    have hinv_inv : ∀ {a}, inv (inv a) = a := by
      intro a
      by_cases ha : a = M'.zero
      · subst ha; simp [inv]
      · have h1 : M'.dot (inv a) a = M'.one := by
          have h2 : M'.dot (M'.dot (inv a) a) (inv a) = M'.dot M'.one (inv a) := by
            rw [show M'.dot (M'.dot (inv a) a) (inv a) = M'.dot (inv a) (M'.dot a (inv a)) from
              hAD' (inv a) a (inv a), hdot_inv ha, hdot_one_right, hdot_one_left]
          exact (M'.operations_properties.2.2.1.2.2 (inv a) (hinv_ne_zero ha) _).1.unique h2 rfl
        exact ((M'.operations_properties.2.2.1.2.2 (inv a) (hinv_ne_zero ha) M'.one).2.unique
          h1 (hdot_inv (hinv_ne_zero ha))).symm
    let F : Set (Boundary X × Set X) :=
      {q | ∃ c : B.diag hAP,
        q = (hAP.direction (B.isLine_slopeLine hAP (inv c)), B.vertLine hAP c.1)}
    have hF_sub : F ⊆ hyperscaleTrace X := by
      rintro q ⟨c, rfl⟩
      by_cases hc : c = M'.zero
      · subst hc
        have hinv0 : inv M'.zero = M'.zero := by simp [inv]
        rw [hinv0]
        have hsl0 : B.slopeLine hAP M'.zero = line B.o B.u := B.slopeLine_o hAP
        have hv0 : B.vertLine hAP M'.zero.1 = line B.o B.w :=
          parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
        simpa [hsl0, hv0] using hpair0
      · have h3 : ∃ z : B.diag hAP, z ≠ M'.zero ∧ z ≠ M'.one := by
          have hlong := hAP.isLong_three (B.diag hAP) (B.isLine_diag hAP)
          obtain ⟨z, hz, hzo, hze⟩ := exists_third_point_of_three_le_mk (by
            simpa [AffineBase.diag] using hlong)
          exact ⟨⟨z, hz⟩, fun h => hzo (congrArg Subtype.val h),
            fun h => hze (congrArg Subtype.val h)⟩
        have hM'_HS : M'.IsHorizScale := ((B.isHorizScale_tfae hAP).out 1 2).mp hHS
        obtain ⟨A₀, hA₀⟩ := ((M'.horizScale_tfae h3 hc).out 3 2).mp
          (fun u a b => hM'_HS u a b c)
        set Φ := B.coordChartEquiv hAP
        let A : LinerEquiv X X :=
          { toEquiv := Φ.toEquiv.trans (A₀.toEquiv.trans Φ.symm.toEquiv)
            map_L_iff := Φ.symm.map_L_iff.trans (A₀.map_L_iff.trans Φ.map_L_iff) }
        have hA_coord : ∀ p : X, B.coordChart hAP (A p) =
            (M'.dot (B.coordChart hAP p).1 c, (B.coordChart hAP p).2) := by
          intro p; change Φ (Φ.symm (A₀ (Φ p))) = _; rw [Φ.apply_symm_apply, hA₀ (Φ p)]; rfl
        have hAo : A B.o = B.o := by
          apply (B.coordChart hAP).injective
          rw [hA_coord B.o, B.coordChart_o hAP]
          exact Prod.ext (M'.operations_properties.2.2.1.2.1 c).2 rfl
        have hAe : A (B.diunit hAP) = (B.coordChart hAP).symm (c, M'.one) := by
          apply (B.coordChart hAP).injective
          rw [hA_coord (B.diunit hAP), Equiv.apply_symm_apply]
          have he : B.coordChart hAP (B.diunit hAP) = (M'.one, M'.one) :=
            B.coordChart_diag hAP (B.eDiag hAP)
          rw [he, hdot_one_left]
        have hA_diag : A '' B.diag hAP = B.slopeLine hAP (inv c) := by
          rw [AffineBase.diag, A.image_line, hAo, hAe]
          have hmem : (B.coordChart hAP).symm (c, M'.one) ∈ B.slopeLine hAP (inv c) := by
            have haff : B.affineLine hAP (inv c) M'.zero = B.slopeLine hAP (inv c) := by
              apply parallelThrough_eq_self hAP (B.isLine_slopeLine hAP (inv c))
              have ho_eq : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
                apply (B.coordChart hAP).injective
                rw [Equiv.apply_symm_apply, B.coordChart_o hAP]
              exact ho_eq ▸ refl_left B.o _
            rw [← haff, B.fromCoord_mem_affineLine_iff hAP]
            exact (hdot_inv hc).symm
          have hne_o : (B.coordChart hAP).symm (c, M'.one) ≠ B.o := fun heq => by
            have h1 := congrArg (B.coordChart hAP) heq
            rw [Equiv.apply_symm_apply, B.coordChart_o hAP] at h1
            exact hc (congrArg Prod.fst h1)
          exact (B.isLine_slopeLine hAP (inv c)).line_eq (refl_left B.o _) hmem hne_o.symm
        have hA_ue : A '' line B.u (B.diunit hAP) = B.vertLine hAP c.1 := by
          have hp := B.isParallelogram_diunit hAP
          have hue_eq : line B.u (B.diunit hAP) = B.vertLine hAP (B.eDiag hAP).1 := by
            have hu_x : B.coordX hAP B.u = B.eDiag hAP := congrArg Prod.fst (B.coordChart_u hAP)
            exact (parallelThrough_unique hAP B.isLine_vertAxis
              ⟨B.u, B.diunit hAP, hp.isTriangle_abd.ne_ac, rfl⟩ (refl_left _ _)
              (isParallel_symm (by simpa [line_comm] using hp.2.2.1))).trans
              (B.vertLine_eq_of_mem hAP (hu_x ▸ B.coordX_mem_vertLine hAP B.u)).symm
          ext p
          rw [hue_eq, B.vertLine_eq_setOf_fst hAP (B.eDiag hAP),
            B.vertLine_eq_setOf_fst hAP c]
          simp only [Set.mem_image, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨q, hqx, rfl⟩
            change (B.coordChart hAP (A q)).1 = c
            rw [hA_coord q]
            change M'.dot (B.coordX hAP q) c = c
            rw [hqx]; exact hdot_one_left c
          · intro hpx
            refine ⟨(B.coordChart hAP).symm (M'.one, B.coordY hAP p), ?_, ?_⟩
            · change ((B.coordChart hAP) ((B.coordChart hAP).symm (M'.one, B.coordY hAP p))).1 = _
              rw [Equiv.apply_symm_apply]; rfl
            · apply (B.coordChart hAP).injective
              rw [hA_coord, Equiv.apply_symm_apply, hdot_one_left]
              exact Prod.ext hpx.symm rfl
        have himg := hpair1.image A
        have hdir_img : A.mapBoundary (hAP.direction (B.isLine_diag hAP)) =
            hAP.direction (B.isLine_slopeLine hAP (inv c)) := by
          rw [A.mapBoundary_direction hAP (B.isLine_diag hAP)]
          simp only [hA_diag]
        rwa [hdir_img, hA_ue] at himg
    have hsl_dir_inj : ∀ {a b : B.diag hAP},
        hAP.direction (B.isLine_slopeLine hAP a) = hAP.direction (B.isLine_slopeLine hAP b) →
        a = b := by
      intro a b heq
      have hpar := (hAP.direction_eq_iff (B.isLine_slopeLine hAP a)
        (B.isLine_slopeLine hAP b)).mp heq
      have heq_sl : B.slopeLine hAP a = B.slopeLine hAP b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (B.isLine_slopeLine hAP a))
          (isFlat_of_isLine (B.isLine_slopeLine hAP b))
          ⟨B.o, refl_left B.o _, refl_left B.o _⟩).mp hpar
      have hmem : (B.coordChart hAP).symm (M'.one, a) ∈ B.slopeLine hAP b :=
        heq_sl ▸ refl_right B.o _
      have haff : B.affineLine hAP b M'.zero = B.slopeLine hAP b := by
        apply parallelThrough_eq_self hAP (B.isLine_slopeLine hAP b)
        have ho_eq : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
          apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply, B.coordChart_o hAP]
        exact ho_eq ▸ refl_left B.o _
      rw [← haff, B.fromCoord_mem_affineLine_iff hAP] at hmem
      exact hmem.trans (hdot_one_left b)
    have hv_inj : ∀ {a b : B.diag hAP}, B.vertLine hAP a.1 = B.vertLine hAP b.1 → a = b := by
      intro a b heq
      have hmem : a.1 ∈ B.vertLine hAP b.1 := heq ▸ (B.vertLine_spec hAP a.1).2.1
      rw [B.vertLine_eq_setOf_fst hAP b] at hmem
      have ha : B.coordX hAP a.1 = a := congrArg Prod.fst (B.coordChart_diag hAP a)
      exact ha.symm.trans hmem
    refine ⟨v, F, hF_sub, ?_, ?_, ?_, ?_⟩
    · rintro d L₁ L₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      rcases Prod.mk.inj h₁ with ⟨hd₁, rfl⟩
      rcases Prod.mk.inj h₂ with ⟨hd₂, rfl⟩
      have hinv_eq : inv c₁ = inv c₂ := hsl_dir_inj (hd₁.symm.trans hd₂)
      have hc_eq : c₁ = c₂ := by rw [← hinv_inv (a := c₁), ← hinv_inv (a := c₂), hinv_eq]
      rw [hc_eq]
    · rintro d₁ d₂ L ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      rcases Prod.mk.inj h₁ with ⟨rfl, hL₁⟩
      rcases Prod.mk.inj h₂ with ⟨rfl, hL₂⟩
      have hc_eq : c₁ = c₂ := hv_inj (hL₁.symm.trans hL₂)
      rw [hc_eq]
    · ext a
      simp only [Set.mem_image, Prod.exists, F, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, ⟨c, hq⟩, rfl⟩
        rcases Prod.mk.inj hq with ⟨rfl, _⟩
        intro heq
        exact B.not_isParallel_slopeLine_vertAxis hAP (inv c)
          ((hAP.direction_eq_iff (B.isLine_slopeLine hAP (inv c)) B.isLine_vertAxis).mp heq)
      · intro hav
        set L := dirLine B.o a
        have hnot_par : ¬ IsParallel L (B.vertLine hAP B.u) := fun hpar =>
          hav (Boundary.eq_of_mem_mem (dirLine_mem B.o a) ⟨dirLine_isLine B.o a,
            hAP.isParallel_trans (dirLine_isLine B.o a) (B.vertLine_spec hAP B.u).1
              B.isLine_vertAxis hpar (B.vertLine_spec hAP B.u).2.2⟩)
        obtain ⟨p, hpL, hpVu⟩ := (hAP.existsUnique_inter_of_not_isParallel
          (dirLine_isLine B.o a) (B.vertLine_spec hAP B.u).1 hnot_par).exists
        set y := B.coordY hAP p
        have hp_eq : p = (B.coordChart hAP).symm (M'.one, y) := by
          apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
          apply Prod.ext
          · change B.coordX hAP p = B.eDiag hAP
            rw [B.coordX_eq_iff hAP p (B.eDiag hAP), B.vertLine_eq_of_mem hAP hpVu]
            have hu_x : B.coordX hAP B.u = B.eDiag hAP := congrArg Prod.fst (B.coordChart_u hAP)
            exact hu_x ▸ B.coordX_mem_vertLine hAP B.u
          · rfl
        have hsl_eq : B.slopeLine hAP y = L := by
          change line B.o ((B.coordChart hAP).symm (M'.one, y)) = L
          rw [← hp_eq]
          exact (dirLine_isLine B.o a).line_eq (mem_dirLine B.o a) hpL
            (fun h => B.o_ne_fromCoord_e hAP y (hp_eq ▸ h))
        have hdir : hAP.direction (B.isLine_slopeLine hAP y) = a :=
          hAP.direction_eq_of_mem (hsl_eq.symm ▸ dirLine_mem B.o a)
        exact ⟨a, B.vertLine hAP (inv y).1, ⟨inv y, Prod.ext (by rw [hinv_inv, hdir]) rfl⟩, rfl⟩
    · ext L
      simp only [Set.mem_image, Prod.exists, F, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, _, ⟨c, hq⟩, rfl⟩
        rcases Prod.mk.inj hq with ⟨_, rfl⟩
        exact ⟨(B.vertLine_spec hAP c.1).1, (B.vertLine_spec hAP c.1).2.2⟩
      · intro hLv
        have hL : IsLine L := v.isSpread.1 L hLv
        have hnot_par : ¬ IsParallel L (B.diag hAP) := fun hpar =>
          B.not_isParallel_diag_vertAxis hAP (hAP.isParallel_trans (B.isLine_diag hAP) hL
            B.isLine_vertAxis (isParallel_symm hpar) hLv.2)
        obtain ⟨p, hpL, hpD⟩ := (hAP.existsUnique_inter_of_not_isParallel hL
          (B.isLine_diag hAP) hnot_par).exists
        have hL_eq : B.vertLine hAP p = L :=
          (parallelThrough_unique hAP B.isLine_vertAxis hL hpL hLv.2).symm
        exact ⟨hAP.direction (B.isLine_slopeLine hAP (inv ⟨p, hpD⟩)), L,
          ⟨⟨p, hpD⟩, Prod.ext rfl hL_eq.symm⟩, rfl⟩

/-- Theorem 33.6.39 `(·.·)`: `X` has scale type at least `(·.·)` iff some ternar of `X` is
linear, right-distributive, and associative-dot. -/
theorem hasScaleTypeAtLeast_twoPoints_iff (hAP : IsAffinePlane X) :
    HasScaleTypeAtLeast X .twoPoints ↔
    ∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssocDot ∧ IsCoordinatizedBy hAP M := by
  constructor
  · rintro ⟨H, V, hconc, h, v, hHh, hVv, hH_V, hV_H⟩
    obtain ⟨o, hoH, hoV⟩ := hconc.2.2.exists
    obtain ⟨u, huH, huo⟩ := hconc.1.exists_ne o
    obtain ⟨w, hwV, hwo⟩ := hconc.2.1.exists_ne o
    have hwH : w ∉ H := fun hwH =>
      hconc.ne (hconc.1.eq_of_mem_two hconc.2.1 hoH hwH hoV hwV hwo.symm)
    have hline_ou : line o u = H := hconc.1.line_eq hoH huH huo.symm
    have hline_ow : line o w = V := hconc.2.1.line_eq hoV hwV hwo.symm
    have htri : IsTriangle u o w := by
      have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
        rw [← flatHull_pair o u, flatHull_insert_flatHull]
        congr 1; ext x; simp [or_comm, or_left_comm]
      unfold IsTriangle
      rw [← rank_flatHull, h1]
      exact (isPlane_flatHull_insert (hline_ou ▸ hconc.1) (hline_ou ▸ hwH)).2
    let B : AffineBase X := ⟨u, o, w, htri⟩
    have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hdir : hAP.direction B.isLine_horizAxis = h :=
        hAP.direction_eq_of_mem (by simpa [B, hline_ou] using hHh)
      simpa [B, hline_ow, hdir] using hH_V)
    have hVS : B.IsVertScale := (B.isVertScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hdir : hAP.direction B.isLine_vertAxis = v :=
        hAP.direction_eq_of_mem (by simpa [B, hline_ow] using hVv)
      simpa [B, hline_ou, hdir] using hV_H)
    obtain ⟨hLin, hRD, hAD⟩ :=
      ((B.isHorizScale_and_isVertScale_tfae hAP).out 1 3).mp (And.intro hHS hVS)
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hRD, hAD, B, ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, hLin, hRD, hAD, B, ⟨e⟩⟩
    obtain ⟨hHS, hVS⟩ := ((B.isHorizScale_and_isVertScale_tfae hAP).out 3 1).mp
      (And.intro (ternarEquiv_isLinear e hLin)
        (And.intro (ternarEquiv_isRightDistrib e hRD) (ternarEquiv_isAssocDot e hAD)))
    have hconc : Concurrent (line B.o B.u) (line B.o B.w) :=
      ⟨B.isLine_horizAxis, B.isLine_vertAxis,
        hAP.existsUnique_inter_of_not_isParallel B.isLine_horizAxis B.isLine_vertAxis
          B.not_isParallel_horizAxis_vertAxis⟩
    exact ⟨line B.o B.u, line B.o B.w, hconc,
      hAP.direction B.isLine_horizAxis, hAP.direction B.isLine_vertAxis,
      hAP.mem_direction_self B.isLine_horizAxis, hAP.mem_direction_self B.isLine_vertAxis,
      (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS,
      (B.isVertScale_iff_mem_hyperscaleTrace hAP).mp hVS⟩

/-- Theorem 33.6.39 `(#)`: `X` has scale type at least `(#)` iff some ternar of `X` is linear,
right-distributive, and associative. -/
theorem hasScaleTypeAtLeast_grid_iff (hAP : IsAffinePlane X)
    (hSmall5 : ¬ IsLong X 5 → IsDesarguesian X) :
    HasScaleTypeAtLeast X .grid ↔
    ∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsRightDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M := by
  constructor
  · rintro ⟨v, h, hvh, hhV, hvH⟩
    obtain ⟨B, hBh, hBv⟩ := IsAffinePlane.exists_base_with_directions hvh.symm
    have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr (by
      rw [hAP.direction_eq_of_mem hBh]; exact hhV (line B.o B.w) hBv)
    have hVS : B.IsVertScale := (B.isVertScale_iff_mem_hyperscaleTrace hAP).mpr (by
      rw [hAP.direction_eq_of_mem hBv]; exact hvH (line B.o B.u) hBh)
    have hTr : IsTranslationLiner X :=
      (isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace hAP hSmall5 hvh hvH).1
    obtain ⟨hLin, hRD, hAD⟩ :=
      ((B.isHorizScale_and_isVertScale_tfae hAP).out 1 3).mp (And.intro hHS hVS)
    obtain ⟨_, _, hAP_M⟩ := ((B.isTranslationLiner_ternar_tfae hAP).out 1 5).mp hTr
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hRD, And.intro hAP_M hAD, B, ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, hLin, hRD, hAssoc, B, ⟨e⟩⟩
    have hVT_VS : B.IsVertTranslation ∧ B.IsVertScale :=
      ((B.isVertTranslation_and_isVertScale_tfae hAP).out 4 1).mp
        (And.intro (ternarEquiv_isLinear e hLin)
          (And.intro (ternarEquiv_isRightDistrib e hRD)
            (And.intro (ternarEquiv_isAssocPlus e hAssoc.1) (ternarEquiv_isAssocDot e hAssoc.2))))
    have hcond3 := ((B.isVertTranslation_and_isVertScale_tfae hAP).out 1 3).mp hVT_VS
    have hTr : IsTranslationLiner X := ((B.isTranslationLiner_ternar_tfae hAP).out 3 1).mp hcond3.1
    have hHS : B.IsHorizScale := ((B.isHorizScale_tfae hAP).out 2 1).mp hcond3.2.1
    have hpairH : (hAP.direction B.isLine_horizAxis, line B.o B.w) ∈ hyperscaleTrace X :=
      (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS
    have hpairV : (hAP.direction B.isLine_vertAxis, line B.o B.u) ∈ hyperscaleTrace X :=
      (B.isVertScale_iff_mem_hyperscaleTrace hAP).mp hVT_VS.2
    have hvh : hAP.direction B.isLine_vertAxis ≠ hAP.direction B.isLine_horizAxis := fun heq =>
      B.not_isParallel_horizAxis_vertAxis
        (isParallel_symm ((hAP.direction_eq_iff B.isLine_vertAxis B.isLine_horizAxis).mp heq))
    refine ⟨hAP.direction B.isLine_vertAxis, hAP.direction B.isLine_horizAxis, hvh, ?_, ?_⟩
    · intro V hVv
      obtain ⟨q, hqV, _, _, _⟩ := hVv.1.exists_two_ne
      obtain ⟨T, hT, hToq⟩ := hTr B.o q
      have hTV : T '' line B.o B.w = V :=
        (Boundary.existsUnique_line (hAP.direction B.isLine_vertAxis) q).unique
          ⟨by rw [← hT.mapBoundary_eq hAP (hAP.direction B.isLine_vertAxis)]
              exact T.image_mem_mapBoundary (hAP.mem_direction_self _),
            ⟨B.o, refl_left _ _, hToq⟩⟩ ⟨hVv, hqV⟩
      have himg := hpairH.image T
      rwa [hT.mapBoundary_eq hAP _, hTV] at himg
    · intro H hHh
      obtain ⟨q, hqH, _, _, _⟩ := hHh.1.exists_two_ne
      obtain ⟨T, hT, hToq⟩ := hTr B.o q
      have hTH : T '' line B.o B.u = H :=
        (Boundary.existsUnique_line (hAP.direction B.isLine_horizAxis) q).unique
          ⟨by rw [← hT.mapBoundary_eq hAP (hAP.direction B.isLine_horizAxis)]
              exact T.image_mem_mapBoundary (hAP.mem_direction_self _),
            ⟨B.o, refl_left _ _, hToq⟩⟩ ⟨hHh, hqH⟩
      have himg := hpairV.image T
      rwa [hT.mapBoundary_eq hAP _, hTH] at himg

/-- Theorem 33.6.39 `(⧄)`: `X` has scale type at least `(⧄)` iff some ternar of `X` is linear,
distributive, and associative. -/
theorem hasScaleTypeAtLeast_desarg_iff (hAP : IsAffinePlane X) :
    HasScaleTypeAtLeast X .desarg ↔
    ∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M := by
  constructor
  · intro hall
    obtain ⟨B⟩ := hAP.exists_base
    have hvh : hAP.direction B.isLine_vertAxis ≠ hAP.direction B.isLine_horizAxis := fun heq =>
      B.not_isParallel_horizAxis_vertAxis
        (isParallel_symm ((hAP.direction_eq_iff B.isLine_vertAxis B.isLine_horizAxis).mp heq))
    have hgrid : HasScaleTypeAtLeast X .grid :=
      ⟨hAP.direction B.isLine_vertAxis, hAP.direction B.isLine_horizAxis, hvh,
        fun V hVv => hall _ V hVv.1 fun hm => hvh (Boundary.eq_of_mem_mem hVv hm),
        fun H hHh => hall _ H hHh.1 fun hm => hvh.symm (Boundary.eq_of_mem_mem hHh hm)⟩
    have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr
      (hall _ _ B.isLine_vertAxis fun hm => B.not_isParallel_horizAxis_vertAxis
        (isParallel_symm hm.2))
    have hVS : B.IsVertScale := (B.isVertScale_iff_mem_hyperscaleTrace hAP).mpr
      (hall _ _ B.isLine_horizAxis fun hm => B.not_isParallel_horizAxis_vertAxis hm.2)
    obtain ⟨d₁, d₂, _, hd₁, hd₂, _, h12, _, _⟩ :=
      exists_three_boundary_ne hAP (hAP.direction B.isLine_vertAxis)
    have hV_sh : line B.o B.w ∈ shearTrace X :=
      mem_shearTrace_of_two_hyperscale_dirs hAP h12
        (hall d₁ _ B.isLine_vertAxis fun hm => hd₁ (hAP.direction_eq_of_mem hm).symm)
        (hall d₂ _ B.isLine_vertAxis fun hm => hd₂ (hAP.direction_eq_of_mem hm).symm)
    have hVSh : B.IsVertShear hAP := (B.isVertShear_iff_mem_shearTrace hAP).mpr hV_sh
    obtain ⟨hLin, hD, hAssoc⟩ :=
      ((B.isCorps_scales_tfae hAP).out 2 1).mp (And.intro hHS (And.intro hVSh hVS))
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hD, hAssoc, B, ⟨TernarEquiv.refl _⟩⟩
  · rintro ⟨R, M, hLin, hD, hAssoc, B, ⟨e⟩⟩
    have hDes : IsDesarguesian X :=
      ((B.isDesarguesian_ternar_tfae hAP).out 6 1).mp
        (And.intro (ternarEquiv_isLinear e hLin)
          (And.intro (And.intro (ternarEquiv_isLeftDistrib e hD.1)
            (ternarEquiv_isRightDistrib e hD.2))
            (And.intro (ternarEquiv_isAssocPlus e hAssoc.1) (ternarEquiv_isAssocDot e hAssoc.2))))
    have hT := (hyperscaleTrace_and_figure_of_isDesarguesian hAP hDes).1
    intro d L hL hLd
    rw [hT]
    exact ⟨hL, hLd⟩

end ScaleTypeCoordinatization

end Liner
