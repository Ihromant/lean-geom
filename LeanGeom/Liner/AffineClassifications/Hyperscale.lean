import LeanGeom.Liner.AffineClassifications.Combined
import LeanGeom.Liner.ParallelProjections

/-!
# Hyperscale Classification of Affine Planes — Preliminaries & Lemmas (§33.6)

This file formalizes the definitions and structural lemmas of Section 33.6:

- Definitions 33.6.1–33.6.4: `IsHyperscalePair`, `hyperscaleTrace`, `hyperscaleFigure`,
  `hyperscaleTraceRank`, `hyperscaleFigureRank`, `IsRelFun`, `IsRelInvolution`
- Lemmas 33.6.6–33.6.27 (including Claims 33.6.10–33.6.13)
-/

namespace Liner

open scoped Cardinal

universe u

section Definitions

variable {X : Type u} [Liner X]

/-- Definition 33.6.1: A pair `(d, L) ∈ ∂X × ℒ_X` is a hyperscale pair if `L ∉ d` and for
every line `D ∈ d` and points `x, y ∈ D \ L`, there exists an automorphism `A` of `X` with
`A x = y` and `L ⊆ fixSet A`. -/
def IsHyperscalePair (d : Boundary X) (L : Set X) : Prop :=
  IsLine L ∧ L ∉ d.1 ∧
    ∀ D ∈ d.1, ∀ x ∈ D, ∀ y ∈ D, x ∉ L → y ∉ L →
      ∃ A : LinerEquiv X X, A x = y ∧ L ⊆ fixSet A

/-- Definition 33.6.2: The hyperscale trace `T_X ⊆ ∂X × ℒ_X` of an affine plane `X`. -/
def hyperscaleTrace (X : Type u) [Liner X] : Set (Boundary X × Set X) :=
  {p | IsHyperscalePair p.1 p.2}

/-- Definition 33.6.3: The hyperscale trace birank `(‖dom[T_X]‖, ‖rng[T_X]‖)`. -/
noncomputable def hyperscaleTraceRank (X : Type u) [Liner X] : ℕ × ℕ :=
  (dirFamilyRank (Prod.fst '' hyperscaleTrace X),
    lineFamilyRank (Prod.snd '' hyperscaleTrace X))

/-- Definition 33.6.4: The hyperscale figure `F_X ⊆ ∂X × ∂X` of an affine plane `X`. -/
def hyperscaleFigure (X : Type u) [Liner X] : Set (Boundary X × Boundary X) :=
  {p | ∃ L ∈ p.2.1, (p.1, L) ∈ hyperscaleTrace X}

/-- Definition 33.6.4: The hyperscale figure birank `(‖dom[F_X]‖, ‖rng[F_X]‖)`. -/
noncomputable def hyperscaleFigureRank (X : Type u) [Liner X] : ℕ × ℕ :=
  (dirFamilyRank (Prod.fst '' hyperscaleFigure X),
    dirFamilyRank (Prod.snd '' hyperscaleFigure X))

/-- A binary relation `F` is a function if every `x` has at most one `y` with `(x, y) ∈ F`. -/
def IsRelFun {α β : Type u} (F : Set (α × β)) : Prop :=
  ∀ x y₁ y₂, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂

/-- A binary relation `F` on `α` is an involution if it is a symmetric function (`F = F⁻¹`). -/
def IsRelInvolution {α : Type u} (F : Set (α × α)) : Prop :=
  IsRelFun F ∧ ∀ x y, (x, y) ∈ F ↔ (y, x) ∈ F

lemma hyperscaleFigure_irrefl {d : Boundary X} : (d, d) ∉ hyperscaleFigure X := by
  rintro ⟨L, hLd, hpair⟩
  exact hpair.2.1 hLd

end Definitions

section BoundaryHelpers

variable {X : Type u} [Liner X]

lemma LinerEquiv.mem_mapBoundary_iff (Φ : LinerEquiv X X) {d : Boundary X} {M : Set X} :
    M ∈ (Φ.mapBoundary d).1 ↔ ∃ L ∈ d.1, Φ '' L = M :=
  Iff.rfl

lemma LinerEquiv.image_mem_mapBoundary (Φ : LinerEquiv X X) {d : Boundary X} {L : Set X}
    (hL : L ∈ d.1) : Φ '' L ∈ (Φ.mapBoundary d).1 :=
  ⟨L, hL, rfl⟩

lemma LinerEquiv.mapBoundary_direction (hAP : IsAffinePlane X) (Φ : LinerEquiv X X)
    {L : Set X} (hL : IsLine L) :
    Φ.mapBoundary (hAP.direction hL) = hAP.direction ((Φ.isLine_image_iff L).mpr hL) := by
  apply Boundary.eq_of_mem_mem (L := Φ '' L)
  · exact Φ.image_mem_mapBoundary (hAP.mem_direction_self hL)
  · exact hAP.mem_direction_self ((Φ.isLine_image_iff L).mpr hL)

lemma LinerEquiv.mapBoundary_one (d : Boundary X) :
    (1 : LinerEquiv X X).mapBoundary d = d := by
  obtain ⟨L, hL⟩ := d.isSpread.2 (d.nonempty_carrier.some) |>.exists
  apply Boundary.eq_of_mem_mem (L := L)
  · exact ⟨L, hL.1, LinerEquiv.one_image L⟩
  · exact hL.1

lemma LinerEquiv.mapBoundary_mul (Φ Ψ : LinerEquiv X X) (d : Boundary X) :
    (Φ * Ψ).mapBoundary d = Φ.mapBoundary (Ψ.mapBoundary d) := by
  obtain ⟨L, hL⟩ := d.isSpread.2 (d.nonempty_carrier.some) |>.exists
  apply Boundary.eq_of_mem_mem (L := Φ '' (Ψ '' L))
  · exact ⟨L, hL.1, LinerEquiv.mul_image Φ Ψ L⟩
  · exact ⟨Ψ '' L, ⟨L, hL.1, rfl⟩, rfl⟩

lemma LinerEquiv.mapBoundary_inv_apply (Φ : LinerEquiv X X) (d : Boundary X) :
    Φ.mapBoundary (Φ⁻¹.mapBoundary d) = d := by
  rw [← LinerEquiv.mapBoundary_mul, mul_inv_cancel, LinerEquiv.mapBoundary_one]

lemma LinerEquiv.mapBoundary_apply_inv (Φ : LinerEquiv X X) (d : Boundary X) :
    Φ⁻¹.mapBoundary (Φ.mapBoundary d) = d := by
  rw [← LinerEquiv.mapBoundary_mul, inv_mul_cancel, LinerEquiv.mapBoundary_one]

lemma LinerEquiv.mapBoundary_injective (Φ : LinerEquiv X X) :
    Function.Injective Φ.mapBoundary := by
  intro d₁ d₂ h
  have := congrArg Φ⁻¹.mapBoundary h
  rwa [Φ.mapBoundary_apply_inv, Φ.mapBoundary_apply_inv] at this

lemma IsTranslation.mapBoundary_eq {T : LinerEquiv X X} (hT : IsTranslation T)
    (hAP : IsAffinePlane X) (d : Boundary X) : T.mapBoundary d = d := by
  obtain ⟨L, hLd, _⟩ := (d.isSpread.2 d.nonempty_carrier.some).exists
  have hL : IsLine L := d.isSpread.1 L hLd
  have hpar : IsParallel (T '' L) L := hT.1 L hL
  have hTL : T '' L ∈ d.1 := by
    rw [← hAP.direction_eq_of_mem hLd]
    exact ⟨(T.isLine_image_iff L).mpr hL, hpar⟩
  exact Boundary.eq_of_mem_mem (T.image_mem_mapBoundary hLd) hTL

/-- In an affine plane, a horizontal-scale base `(X, B)` has `(dir(ou), line o w) ∈ T_X`. -/
lemma AffineBase.isHorizScale_iff_mem_hyperscaleTrace (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsHorizScale ↔ (hAP.direction B.isLine_horizAxis, line B.o B.w) ∈ hyperscaleTrace X := by
  constructor
  · intro hHS
    refine ⟨B.isLine_vertAxis, ?_, fun D hD x hxD y hyD hxV hyV => ?_⟩
    · intro hmem
      exact B.not_isParallel_horizAxis_vertAxis (isParallel_symm hmem.2)
    · have hM_HS : (B.toTernar hAP).IsHorizScale :=
        ((B.isHorizScale_tfae hAP).out 1 2).mp hHS
      set M := B.toTernar hAP
      set Φ := B.coordChartEquiv hAP
      have h3 : ∃ c : B.diag hAP, c ≠ M.zero ∧ c ≠ M.one := by
        have hlong := hAP.isLong_three (B.diag hAP) (B.isLine_diag hAP)
        obtain ⟨z, hz, hzo, hze⟩ := exists_third_point_of_three_le_mk (by
          simpa [AffineBase.diag] using hlong)
        exact ⟨⟨z, hz⟩, fun h => hzo (congrArg Subtype.val h),
          fun h => hze (congrArg Subtype.val h)⟩
      set px := Φ x
      set py := Φ y
      have hx0 : px.1 ≠ M.zero := by
        intro h
        have hmem : Φ x ∈ B.coordChart hAP '' line B.o B.w := by
          rw [B.coordChart_image_vertAxis hAP]; exact h
        rcases hmem with ⟨z, hz, hzx⟩
        exact hxV ((B.coordChart hAP).injective hzx ▸ hz)
      have hy0 : py.1 ≠ M.zero := by
        intro h
        have hmem : Φ y ∈ B.coordChart hAP '' line B.o B.w := by
          rw [B.coordChart_image_vertAxis hAP]; exact h
        rcases hmem with ⟨z, hz, hzy⟩
        exact hyV ((B.coordChart hAP).injective hzy ▸ hz)
      have hsame_y : py.2 = px.2 := by
        have hhoriz : D = B.horizLine hAP x :=
          parallelThrough_unique hAP B.isLine_horizAxis hD.1 hxD hD.2
        have hy_h : y ∈ B.horizLine hAP x := hhoriz ▸ hyD
        rw [← B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP x),
          B.horizLine_eq_setOf_snd hAP (B.coordY hAP x)] at hy_h
        exact hy_h
      obtain ⟨c, hc, _⟩ := (M.operations_properties.2.2.1.2.2 px.1 hx0 py.1).2
      have hc0 : c ≠ M.zero := by
        intro h; subst h
        rw [M.operations_properties.2.2.1.2.1 px.1 |>.1] at hc
        exact hy0 hc.symm
      obtain ⟨A, hA⟩ := ((M.horizScale_tfae h3 hc0).out 3 2).mp (fun u a b => hM_HS u a b c)
      let A' : LinerEquiv X X :=
        { toEquiv := Φ.toEquiv.trans (A.toEquiv.trans Φ.symm.toEquiv)
          map_L_iff := by
            intro p q r
            exact Φ.symm.map_L_iff.trans (A.map_L_iff.trans Φ.map_L_iff) }
      refine ⟨A', ?_, ?_⟩
      · change Φ.symm (A (Φ x)) = y
        rw [hA (Φ x)]
        have hAx : (M.dot px.1 c, px.2) = py := Prod.ext hc hsame_y.symm
        rw [hAx]
        exact Φ.toEquiv.symm_apply_apply y
      · intro z hz
        change Φ.symm (A (Φ z)) = z
        rw [hA (Φ z)]
        have hz0 : (Φ z).1 = M.zero := by
          have hmem : B.coordChart hAP z ∈ B.coordChart hAP '' line B.o B.w := ⟨z, hz, rfl⟩
          rw [B.coordChart_image_vertAxis hAP] at hmem
          exact hmem
        have hAz : (M.dot (Φ z).1 c, (Φ z).2) = Φ z :=
          Prod.ext (by rw [hz0]; exact (M.operations_properties.2.2.1.2.1 c).2) rfl
        rw [hAz]
        exact Φ.toEquiv.symm_apply_apply z
  · intro hpair x hx hxo
    have huV : B.u ∉ line B.o B.w := B.isTriangle.not_mem_line_bc
    have hxV : x ∉ line B.o B.w := fun hxV =>
      hxo ((hAP.existsUnique_inter_of_not_isParallel B.isLine_horizAxis B.isLine_vertAxis
        B.not_isParallel_horizAxis_vertAxis).unique ⟨hx, hxV⟩
        ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
    obtain ⟨A, hAu, hfix⟩ := hpair.2.2 (line B.o B.u) (hAP.mem_direction_self B.isLine_horizAxis)
      B.u (refl_right B.o B.u) x hx huV hxV
    exact ⟨A, ⟨hAu ▸ hx, hfix⟩, hAu⟩

/-- In an affine plane, a vertical-scale base `(X, B)` has `(dir(ow), line o u) ∈ T_X`. -/
lemma AffineBase.isVertScale_iff_mem_hyperscaleTrace (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsVertScale ↔ (hAP.direction B.isLine_vertAxis, line B.o B.u) ∈ hyperscaleTrace X := by
  have hsw : B.IsVertScale ↔ B.swap.IsHorizScale := Iff.rfl
  rw [hsw, B.swap.isHorizScale_iff_mem_hyperscaleTrace hAP]
  rfl

end BoundaryHelpers

section HyperscaleLemmas

variable {X : Type u} [Liner X]

/-- Lemma 33.6.6 (1): Hyperscale trace is invariant under automorphisms. -/
lemma IsHyperscalePair.image (Φ : LinerEquiv X X) {d : Boundary X} {L : Set X}
    (h : IsHyperscalePair d L) :
    IsHyperscalePair (Φ.mapBoundary d) (Φ '' L) := by
  refine ⟨(Φ.isLine_image_iff L).mpr h.1, ?_, fun D hD y hyD y' hy'D hyL hy'L => ?_⟩
  · rintro ⟨M, hMd, hML⟩
    have heq : M = L := Set.image_injective.mpr (fun _ _ h => Φ.toEquiv.injective h) hML
    exact h.2.1 (heq ▸ hMd)
  · rcases hD with ⟨D₀, hD₀, rfl⟩
    have hxD₀ : Φ.symm y ∈ D₀ := by
      rcases hyD with ⟨x, hx, rfl⟩
      have hΦx : Φ.symm (Φ x) = x := Φ.toEquiv.symm_apply_apply x
      rwa [hΦx]
    have hx'D₀ : Φ.symm y' ∈ D₀ := by
      rcases hy'D with ⟨x', hx', rfl⟩
      have hΦx' : Φ.symm (Φ x') = x' := Φ.toEquiv.symm_apply_apply x'
      rwa [hΦx']
    have hxL : Φ.symm y ∉ L := fun hm => hyL ⟨Φ.symm y, hm, Φ.apply_symm_apply y⟩
    have hx'L : Φ.symm y' ∉ L := fun hm => hy'L ⟨Φ.symm y', hm, Φ.apply_symm_apply y'⟩
    obtain ⟨B, hBxy, hBL⟩ := h.2.2 D₀ hD₀ (Φ.symm y) hxD₀ (Φ.symm y') hx'D₀ hxL hx'L
    refine ⟨Φ * B * Φ⁻¹, ?_, ?_⟩
    · rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, hBxy,
        Φ.apply_symm_apply]
    · rintro _ ⟨z, hzL, rfl⟩
      have hΦz : Φ.symm (Φ z) = z := Φ.toEquiv.symm_apply_apply z
      have hBz : B z = z := hBL hzL
      rw [mem_fixSet, LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, hΦz, hBz]

/-- Lemma 33.6.6 (2): Hyperscale figure is invariant under automorphisms. -/
lemma mem_hyperscaleFigure_image (Φ : LinerEquiv X X) {d d' : Boundary X}
    (h : (d, d') ∈ hyperscaleFigure X) :
    (Φ.mapBoundary d, Φ.mapBoundary d') ∈ hyperscaleFigure X := by
  rcases h with ⟨L, hLd', hpair⟩
  exact ⟨Φ '' L, Φ.image_mem_mapBoundary hLd', hpair.image Φ⟩

/-- Lemma 33.6.7: If `(d, h), (d, v) ∈ F_X` with `h ≠ v`, then there exists `p ∈ X` such that
`{d} × (linePencil p \ d) ⊆ T_X` and `{d} × (∂X \ {d}) ⊆ F_X`. -/
lemma hyperscale_pencil_of_two_dirs (hAP : IsAffinePlane X) {d h v : Boundary X}
    (hhv : h ≠ v) (hdh : (d, h) ∈ hyperscaleFigure X) (hdv : (d, v) ∈ hyperscaleFigure X) :
    ∃ p : X, (∀ L ∈ linePencil p, L ∉ d.1 → (d, L) ∈ hyperscaleTrace X) ∧
      ∀ d' : Boundary X, d' ≠ d → (d, d') ∈ hyperscaleFigure X := by
  rcases hdh with ⟨H, hHh, hpairH⟩
  rcases hdv with ⟨V, hVv, hpairV⟩
  dsimp only at hHh hpairH hVv hpairV
  have hH : IsLine H := hpairH.1
  have hV : IsLine V := hpairV.1
  have hnot_par : ¬ IsParallel H V := fun hpar =>
    hhv (Boundary.eq_of_mem_mem hHh (by
      rw [← hAP.direction_eq_of_mem hVv]
      exact ⟨hH, hpar⟩))
  obtain ⟨p, hpH, hpV⟩ := (hAP.existsUnique_inter_of_not_isParallel hH hV hnot_par).exists
  have hpencil : ∀ L ∈ linePencil p, L ∉ d.1 → (d, L) ∈ hyperscaleTrace X := by
    intro L hLp hLd
    by_cases hLH : L = H
    · exact hLH ▸ hpairH
    · by_cases hLV : L = V
      · exact hLV ▸ hpairV
      · obtain ⟨x, hxV, hxp⟩ := hV.exists_ne p
        have hxH : x ∉ H := fun hxH =>
          hnot_par ((hV.eq_of_mem_two hH hpV hxV hpH hxH hxp.symm) ▸ isParallel_refl H)
        set D := dirLine x d
        have hD_mem : D ∈ d.1 := dirLine_mem x d
        have hD_line : IsLine D := dirLine_isLine x d
        have hnot_par_DL : ¬ IsParallel D L := fun hpar =>
          hLd (by rw [← hAP.direction_eq_of_mem hD_mem]; exact ⟨hLp.1, isParallel_symm hpar⟩)
        obtain ⟨y, hyD, hyL⟩ := (hAP.existsUnique_inter_of_not_isParallel hD_line hLp.1
          hnot_par_DL).exists
        have hyH : y ∉ H := by
          intro hyH
          have hyp : y = p :=
            (hAP.existsUnique_inter_of_not_isParallel hLp.1 hH
              (fun hpar => hLH ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLp.1)
                (isFlat_of_isLine hH) ⟨p, hLp.2, hpH⟩).mp hpar))).unique ⟨hyL, hyH⟩ ⟨hLp.2, hpH⟩
          have hpD : p ∈ D := hyp ▸ hyD
          have hDV : D = V := hD_line.eq_of_mem_two hV (mem_dirLine x d) hpD hxV hpV hxp
          exact hpairV.2.1 (hDV ▸ hD_mem)
        obtain ⟨Φ, hΦxy, hΦH⟩ := hpairH.2.2 D hD_mem x (mem_dirLine x d) y hyD hxH hyH
        have hΦp : Φ p = p := hΦH hpH
        have hΦV : Φ '' V = L := by
          have hline_px : line p x = V := hV.line_eq hpV hxV hxp.symm
          have hline_py : line p y = L :=
            hLp.1.line_eq hLp.2 hyL (fun h => hyH (h ▸ hpH))
          rw [← hline_px, Φ.image_line, hΦp, hΦxy, hline_py]
        have hnot_par_DH : ¬ IsParallel D H := fun hpar =>
          hpairH.2.1 (by rw [← hAP.direction_eq_of_mem hD_mem]; exact ⟨hH, isParallel_symm hpar⟩)
        obtain ⟨o, hoD, hoH⟩ := (hAP.existsUnique_inter_of_not_isParallel hD_line hH
          hnot_par_DH).exists
        have hΦo : Φ o = o := hΦH hoH
        have hox : o ≠ x := fun h => hxH (h ▸ hoH)
        have hoy : o ≠ y := fun h => hyH (h ▸ hoH)
        have hΦD : Φ '' D = D := by
          calc Φ '' D = Φ '' line o x := by rw [hD_line.line_eq hoD (mem_dirLine x d) hox]
            _ = line (Φ o) (Φ x) := Φ.image_line o x
            _ = line o y := by rw [hΦo, hΦxy]
            _ = D := hD_line.line_eq hoD hyD hoy
        have hΦd : Φ.mapBoundary d = d :=
          Boundary.eq_of_mem_mem (hΦD ▸ Φ.image_mem_mapBoundary hD_mem) hD_mem
        have himg := hpairV.image Φ
        rw [hΦd, hΦV] at himg
        exact himg
  refine ⟨p, hpencil, fun d' hd' => ?_⟩
  obtain ⟨L, hLd', hpL⟩ := (d'.isSpread.2 p).exists
  have hLd : L ∉ d.1 := fun hm => hd' (Boundary.eq_of_mem_mem hLd' hm)
  exact ⟨L, hLd', hpencil L ⟨d'.isSpread.1 L hLd', hpL⟩ hLd⟩

/-- Lemma 33.6.8: If `(d, V), (d, Λ) ∈ T_X` for disjoint lines `V, Λ`, then
`{d} × V_‖ ⊆ T_X`. -/
lemma hyperscale_dir_of_two_parallel (hAP : IsAffinePlane X) {d : Boundary X} {V Λ : Set X}
    (hV : (d, V) ∈ hyperscaleTrace X) (hΛ : (d, Λ) ∈ hyperscaleTrace X)
    (hdisj : V ∩ Λ = ∅) :
    ∀ L ∈ (hAP.direction hV.1).1, (d, L) ∈ hyperscaleTrace X := by
  intro L hL
  by_cases hLV : L = V
  · exact hLV ▸ hV
  · by_cases hLΛ : L = Λ
    · exact hLΛ ▸ hΛ
    · obtain ⟨a, haΛ, _, _, _⟩ := hΛ.1.exists_two_ne
      set D := dirLine a d
      have hD_mem : D ∈ d.1 := dirLine_mem a d
      have hD_line : IsLine D := dirLine_isLine a d
      have hnot_par_DL : ¬ IsParallel D L := fun hpar =>
        hV.2.1 (by
          rw [← hAP.direction_eq_of_mem hD_mem]
          exact ⟨hV.1, hAP.isParallel_trans hV.1 hL.1 hD_line (isParallel_symm hL.2)
            (isParallel_symm hpar)⟩)
      obtain ⟨b, hbD, hbL⟩ := (hAP.existsUnique_inter_of_not_isParallel hD_line hL.1
        hnot_par_DL).exists
      have haV : a ∉ V := fun haV => not_mem_of_inter_eq_empty hdisj haV haΛ
      have hbV : b ∉ V := by
        intro hbV
        exact hLV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL.1)
          (isFlat_of_isLine hV.1) ⟨b, hbL, hbV⟩).mp hL.2)
      obtain ⟨B, hBab, hBV⟩ := hV.2.2 D hD_mem a (mem_dirLine a d) b hbD haV hbV
      have hB_V : B '' V = V := by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩; rwa [hBV hu]
        · intro hz; exact ⟨z, hz, hBV hz⟩
      have hpar_ΛV : IsParallel Λ V :=
        (hAP.isParallel_iff hΛ.1 hV.1).mpr (Or.inr (Set.inter_comm _ _ ▸ hdisj))
      have hBΛ_par_V : IsParallel (B '' Λ) V := by
        rw [← hB_V]; exact B.isParallel_image hpar_ΛV
      have hBΛ_par_L : IsParallel (B '' Λ) L :=
        hAP.isParallel_trans ((B.isLine_image_iff Λ).mpr hΛ.1) hV.1 hL.1
          hBΛ_par_V (isParallel_symm hL.2)
      have hBΛ : B '' Λ = L :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine ((B.isLine_image_iff Λ).mpr hΛ.1))
          (isFlat_of_isLine hL.1) ⟨b, ⟨a, haΛ, hBab⟩, hbL⟩).mp hBΛ_par_L
      have hnot_par_DV : ¬ IsParallel D V := fun hpar =>
        hV.2.1 (by rw [← hAP.direction_eq_of_mem hD_mem]; exact ⟨hV.1, isParallel_symm hpar⟩)
      obtain ⟨o, hoD, hoV⟩ := (hAP.existsUnique_inter_of_not_isParallel hD_line hV.1
        hnot_par_DV).exists
      have hBo : B o = o := hBV hoV
      have hoa : o ≠ a := fun h => haV (h ▸ hoV)
      have hob : o ≠ b := fun h => hbV (h ▸ hoV)
      have hBD : B '' D = D := by
        calc B '' D = B '' line o a := by rw [hD_line.line_eq hoD (mem_dirLine a d) hoa]
          _ = line (B o) (B a) := B.image_line o a
          _ = line o b := by rw [hBo, hBab]
          _ = D := hD_line.line_eq hoD hbD hob
      have hBd : B.mapBoundary d = d :=
        Boundary.eq_of_mem_mem (hBD ▸ B.image_mem_mapBoundary hD_mem) hD_mem
      have himg := hΛ.image B
      rw [hBd, hBΛ] at himg
      exact himg

/-- Lemma 33.6.9 (with external Corollary 38.6.3 as hypothesis `hSmall`):
If `{v} × h ⊆ T_X` for distinct directions `v, h ∈ ∂X`, then `v ∈ translationTrace X`. -/
lemma mem_translationTrace_of_dir_prod_subset_hyperscaleTrace (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    {v h : Boundary X} (hvh : v ≠ h)
    (hsub : ∀ H ∈ h.1, (v, H) ∈ hyperscaleTrace X) :
    v ∈ translationTrace X := by
  by_cases h5 : IsLong X 5
  · intro x x' hxx'_mem
    have hV : IsLine (line x x') := v.isSpread.1 _ hxx'_mem
    have hxx'_ne : x ≠ x' := by
      intro heq; subst heq; rw [line_self] at hV
      have h2 := hV.two_le_mk; simp at h2
    set V := line x x'
    have hV_mem : V ∈ v.1 := hxx'_mem
    -- Pick 3 distinct points on V \ {x, x'} using IsLong X 5
    have hV5 : (5 : Cardinal.{u}) ≤ #V := h5 V hV
    have hdiff : (3 : Cardinal.{u}) ≤ #(V \ ({x, x'} : Set X) : Set X) := by
      have hle : #V ≤ #(V \ ({x, x'} : Set X) : Set X) + #({x, x'} : Set X) := by
        calc #V ≤ #((V \ ({x, x'} : Set X)) ∪ {x, x'} : Set X) :=
              Cardinal.mk_le_mk_of_subset (fun z hz => by
                by_cases hzx : z ∈ ({x, x'} : Set X)
                · exact Or.inr hzx
                · exact Or.inl ⟨hz, hzx⟩)
          _ ≤ _ := Cardinal.mk_union_le _ _
      have h2 : #({x, x'} : Set X) = 2 := mk_pair_eq_two hxx'_ne
      rw [h2] at hle
      by_contra hlt
      push Not at hlt
      have hle2 : #(V \ ({x, x'} : Set X) : Set X) ≤ 2 :=
        cardinal_le_nat_of_lt_succ (k := 2) (by simpa using hlt)
      have h54 : (5 : Cardinal.{u}) ≤ 2 + 2 :=
        hV5.trans (hle.trans (add_le_add hle2 le_rfl))
      norm_num at h54
    obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := exists_pair_ne_of_two_le_mk
      (le_trans (by norm_num) hdiff)
    obtain ⟨p₃, hp₃, hp₃₁, hp₃₂⟩ := exists_third_ne_of_two_lt_mk
      (lt_of_lt_of_le (by norm_num) hdiff) p₁ p₂
    set A := dirLine p₁ h
    set B := dirLine p₂ h
    set C := dirLine p₃ h
    have hA_mem : A ∈ h.1 := dirLine_mem p₁ h
    have hB_mem : B ∈ h.1 := dirLine_mem p₂ h
    have hC_mem : C ∈ h.1 := dirLine_mem p₃ h
    have hA : IsLine A := dirLine_isLine p₁ h
    have hB : IsLine B := dirLine_isLine p₂ h
    have hC : IsLine C := dirLine_isLine p₃ h
    have hnot_par_Vh : ∀ H ∈ h.1, ¬ IsParallel V H := fun H hHh hpar =>
      hvh (Boundary.eq_of_mem_mem hV_mem (by rw [← hAP.direction_eq_of_mem hHh]; exact ⟨hV, hpar⟩))
    have hAB_ne : A ≠ B := fun heq => hp₁₂ ((hAP.existsUnique_inter_of_not_isParallel hV hA
      (hnot_par_Vh A hA_mem)).unique ⟨hp₁.1, mem_dirLine p₁ h⟩ ⟨hp₂.1, heq ▸ mem_dirLine p₂ h⟩)
    have hAC_ne : A ≠ C := fun heq => hp₃₁.symm ((hAP.existsUnique_inter_of_not_isParallel hV hA
      (hnot_par_Vh A hA_mem)).unique ⟨hp₁.1, mem_dirLine p₁ h⟩ ⟨hp₃.1, heq ▸ mem_dirLine p₃ h⟩)
    have hBC_ne : B ≠ C := fun heq => hp₃₂.symm ((hAP.existsUnique_inter_of_not_isParallel hV hB
      (hnot_par_Vh B hB_mem)).unique ⟨hp₂.1, mem_dirLine p₂ h⟩ ⟨hp₃.1, heq ▸ mem_dirLine p₃ h⟩)
    have hxA : x ∉ A := fun hxA => hp₁.2 (Or.inl ((hAP.existsUnique_inter_of_not_isParallel hV hA
      (hnot_par_Vh A hA_mem)).unique ⟨hp₁.1, mem_dirLine p₁ h⟩ ⟨refl_left x x', hxA⟩))
    have hx'A : x' ∉ A := fun hx'A => hp₁.2 (Or.inr ((hAP.existsUnique_inter_of_not_isParallel hV hA
      (hnot_par_Vh A hA_mem)).unique ⟨hp₁.1, mem_dirLine p₁ h⟩ ⟨refl_right x x', hx'A⟩))
    have hxB : x ∉ B := fun hxB => hp₂.2 (Or.inl ((hAP.existsUnique_inter_of_not_isParallel hV hB
      (hnot_par_Vh B hB_mem)).unique ⟨hp₂.1, mem_dirLine p₂ h⟩ ⟨refl_left x x', hxB⟩))
    have hx'B : x' ∉ B := fun hx'B => hp₂.2 (Or.inr ((hAP.existsUnique_inter_of_not_isParallel hV hB
      (hnot_par_Vh B hB_mem)).unique ⟨hp₂.1, mem_dirLine p₂ h⟩ ⟨refl_right x x', hx'B⟩))
    have hxC : x ∉ C := fun hxC => hp₃.2 (Or.inl ((hAP.existsUnique_inter_of_not_isParallel hV hC
      (hnot_par_Vh C hC_mem)).unique ⟨hp₃.1, mem_dirLine p₃ h⟩ ⟨refl_left x x', hxC⟩))
    have hx'C : x' ∉ C := fun hx'C => hp₃.2 (Or.inr ((hAP.existsUnique_inter_of_not_isParallel hV hC
      (hnot_par_Vh C hC_mem)).unique ⟨hp₃.1, mem_dirLine p₃ h⟩ ⟨refl_right x x', hx'C⟩))
    -- Pick a ∈ A \ V, set Λ = line x a, Λ' = parallelThrough Λ x'
    obtain ⟨a, haA, hap₁⟩ := hA.exists_ne p₁
    have haV : a ∉ V := fun haV => hap₁ ((hAP.existsUnique_inter_of_not_isParallel hV hA
      (hnot_par_Vh A hA_mem)).unique ⟨haV, haA⟩ ⟨hp₁.1, mem_dirLine p₁ h⟩)
    have hxa : x ≠ a := fun heq => hxA (heq ▸ haA)
    set Λ := line x a
    have hΛ : IsLine Λ := ⟨x, a, hxa, rfl⟩
    have hnot_par_Λh : ∀ H ∈ h.1, ¬ IsParallel Λ H := by
      intro H hHh hpar
      have hparA : IsParallel Λ A :=
        hAP.isParallel_trans hΛ (h.isSpread.1 H hHh) hA hpar
          ((hAP.direction_eq_iff (h.isSpread.1 H hHh) hA).mp
            ((hAP.direction_eq_of_mem hHh).trans (hAP.direction_eq_of_mem hA_mem).symm))
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ) (isFlat_of_isLine hA)
        ⟨a, refl_right x a, haA⟩).mp hparA
      exact hxA (heq ▸ refl_left x a)
    have hnot_par_ΛV : ¬ IsParallel Λ V := fun hpar =>
      haV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ) (isFlat_of_isLine hV)
        ⟨x, refl_left x a, refl_left x x'⟩).mp hpar ▸ refl_right x a)
    set Λ' := parallelThrough hAP hΛ x'
    have hΛ'_spec := parallelThrough_spec hAP hΛ x'
    have hnot_par_Λ'h : ∀ H ∈ h.1, ¬ IsParallel Λ' H := fun H hHh hpar =>
      hnot_par_Λh H hHh (hAP.isParallel_trans hΛ hΛ'_spec.1 (h.isSpread.1 H hHh)
        (isParallel_symm hΛ'_spec.2.2) hpar)
    obtain ⟨b', hb'Λ', hb'B⟩ := (hAP.existsUnique_inter_of_not_isParallel hΛ'_spec.1 hB
      (hnot_par_Λ'h B hB_mem)).exists
    obtain ⟨c', hc'Λ', hc'C⟩ := (hAP.existsUnique_inter_of_not_isParallel hΛ'_spec.1 hC
      (hnot_par_Λ'h C hC_mem)).exists
    have hΛ_disj_Λ' : Λ ∩ Λ' = ∅ := by
      rcases (hAP.isParallel_iff hΛ hΛ'_spec.1).mp (isParallel_symm hΛ'_spec.2.2) with heq | hdisj
      · exfalso
        have hx'Λ : x' ∈ Λ := heq ▸ hΛ'_spec.2.1
        have hΛV : Λ = V := hΛ.eq_of_mem_two hV (refl_left x a) hx'Λ
          (refl_left x x') (refl_right x x') hxx'_ne
        exact haV (hΛV ▸ refl_right x a)
      · exact hdisj
    have hab' : a ≠ b' := fun heq =>
      not_mem_of_inter_eq_empty hΛ_disj_Λ' (refl_right x a) (heq ▸ hb'Λ')
    have hac' : a ≠ c' := fun heq =>
      not_mem_of_inter_eq_empty hΛ_disj_Λ' (refl_right x a) (heq ▸ hc'Λ')
    have hnot_both_par : ¬ IsParallel (line a b') V ∨ ¬ IsParallel (line a c') V := by
      by_contra hboth
      push Not at hboth
      have hpar_bc : IsParallel (line a b') (line a c') :=
        hAP.isParallel_trans ⟨a, b', hab', rfl⟩ hV ⟨a, c', hac', rfl⟩ hboth.1
          (isParallel_symm hboth.2)
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line a c')
        ⟨a, refl_left a b', refl_left a c'⟩).mp hpar_bc
      have hb'c'_ne : b' ≠ c' := fun heq' => by
        have hBC_par : IsParallel B C :=
          (hAP.direction_eq_iff hB hC).mp
            ((hAP.direction_eq_of_mem hB_mem).trans (hAP.direction_eq_of_mem hC_mem).symm)
        exact hBC_ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hB)
          (isFlat_of_isLine hC) ⟨b', hb'B, heq' ▸ hc'C⟩).mp hBC_par)
      have hline_eq : line a b' = Λ' :=
        (IsLine.eq_of_mem_two ⟨a, b', hab', rfl⟩ hΛ'_spec.1 (refl_right a b')
          (heq ▸ refl_right a c') hb'Λ' hc'Λ' hb'c'_ne)
      exact not_mem_of_inter_eq_empty hΛ_disj_Λ' (refl_right x a) (hline_eq ▸ refl_left a b')
    -- WLOG reduce to a helper given (B₀ ∈ h.1, B₀ ≠ A, x ∉ B₀,
    -- x' ∉ B₀, b₀ ∈ Λ' ∩ B₀, ¬ line a b₀ ∥ V)
    have hmain : ∀ (B₀ : Set X) (hB₀_mem : B₀ ∈ h.1) (hAB₀ : A ≠ B₀)
        (hxB₀ : x ∉ B₀) (hx'B₀ : x' ∉ B₀) (b₀ : X) (hb₀Λ' : b₀ ∈ Λ') (hb₀B₀ : b₀ ∈ B₀)
        (hab₀ : a ≠ b₀) (hnot_par_ab₀ : ¬ IsParallel (line a b₀) V),
        ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = x' := by
      intro B₀ hB₀_mem hAB₀ hxB₀ hx'B₀ b₀ hb₀Λ' hb₀B₀ hab₀ hnot_par_ab₀
      have hB₀ : IsLine B₀ := h.isSpread.1 B₀ hB₀_mem
      obtain ⟨o, ho_ab₀, hoV⟩ := (hAP.existsUnique_inter_of_not_isParallel
        ⟨a, b₀, hab₀, rfl⟩ hV hnot_par_ab₀).exists
      have hoA : o ∉ A := by
        intro hoA
        have hpar_AB₀ : IsParallel A B₀ :=
          (hAP.direction_eq_iff hA hB₀).mp
            ((hAP.direction_eq_of_mem hA_mem).trans (hAP.direction_eq_of_mem hB₀_mem).symm)
        have hdisj_AB₀ : A ∩ B₀ = ∅ := by
          rcases (hAP.isParallel_iff hA hB₀).mp hpar_AB₀ with heq | hd
          · exact (hAB₀ heq).elim
          · exact hd
        have hoa : o ≠ a := fun h => haV (h ▸ hoV)
        have hline_eq : line a b₀ = A :=
          (IsLine.line_eq ⟨a, b₀, hab₀, rfl⟩ (refl_left a b₀) ho_ab₀ hoa.symm).symm.trans
            (hA.line_eq haA hoA hoa.symm)
        exact not_mem_of_inter_eq_empty hdisj_AB₀ (hline_eq ▸ refl_right a b₀) hb₀B₀
      have hoB₀ : o ∉ B₀ := by
        intro hoB₀
        have hpar_AB₀ : IsParallel A B₀ :=
          (hAP.direction_eq_iff hA hB₀).mp
            ((hAP.direction_eq_of_mem hA_mem).trans (hAP.direction_eq_of_mem hB₀_mem).symm)
        have hdisj_AB₀ : A ∩ B₀ = ∅ := by
          rcases (hAP.isParallel_iff hA hB₀).mp hpar_AB₀ with heq | hd
          · exact (hAB₀ heq).elim
          · exact hd
        have hob₀ : o ≠ b₀ := by
          intro h; subst h
          have hx'o : o = x' :=
            (hAP.existsUnique_inter_of_not_isParallel hV hΛ'_spec.1
              (fun hpar => hnot_par_ΛV (hAP.isParallel_trans hΛ hΛ'_spec.1 hV
                (isParallel_symm hΛ'_spec.2.2) (isParallel_symm hpar)))).unique
              ⟨hoV, hb₀Λ'⟩ ⟨refl_right x x', hΛ'_spec.2.1⟩
          exact hx'B₀ (hx'o ▸ hb₀B₀)
        have hline_eq : line a b₀ = B₀ :=
          (IsLine.line_eq ⟨a, b₀, hab₀, rfl⟩ ho_ab₀ (refl_right a b₀) hob₀).symm.trans
            (hB₀.line_eq hoB₀ hb₀B₀ hob₀)
        exact not_mem_of_inter_eq_empty hdisj_AB₀ haA (hline_eq ▸ refl_left a b₀)
      obtain ⟨ΦA, hΦAx, hΦA_fix⟩ := (hsub A hA_mem).2.2 V hV_mem x (refl_left x x') o hoV hxA hoA
      obtain ⟨ΦB, hΦBo, hΦB_fix⟩ := (hsub B₀ hB₀_mem).2.2 V hV_mem o hoV x' (refl_right x x')
        hoB₀ hx'B₀
      set Φ := ΦB * ΦA
      have hΦx : Φ x = x' := by rw [LinerEquiv.mul_apply, hΦAx, hΦBo]
      -- Claim 33.6.10: ΦA, ΦB, Φ preserve h
      have hΦA_h : ∀ L ∈ h.1, ΦA '' L ∈ h.1 := by
        intro L hLh
        have hLL : IsLine L := h.isSpread.1 L hLh
        have hpar : IsParallel L A :=
          (hAP.direction_eq_iff hLL hA).mp
            ((hAP.direction_eq_of_mem hLh).trans (hAP.direction_eq_of_mem hA_mem).symm)
        have hΦAA : ΦA '' A = A := by
          ext z; constructor
          · rintro ⟨u, hu, rfl⟩; rwa [hΦA_fix hu]
          · intro hz; exact ⟨z, hz, hΦA_fix hz⟩
        have hpar' : IsParallel (ΦA '' L) A := hΦAA ▸ ΦA.isParallel_image hpar
        rw [← hAP.direction_eq_of_mem hA_mem]
        exact ⟨(ΦA.isLine_image_iff L).mpr hLL, hpar'⟩
      have hΦB_h : ∀ L ∈ h.1, ΦB '' L ∈ h.1 := by
        intro L hLh
        have hLL : IsLine L := h.isSpread.1 L hLh
        have hpar : IsParallel L B₀ :=
          (hAP.direction_eq_iff hLL hB₀).mp
            ((hAP.direction_eq_of_mem hLh).trans (hAP.direction_eq_of_mem hB₀_mem).symm)
        have hΦBB : ΦB '' B₀ = B₀ := by
          ext z; constructor
          · rintro ⟨u, hu, rfl⟩; rwa [hΦB_fix hu]
          · intro hz; exact ⟨z, hz, hΦB_fix hz⟩
        have hpar' : IsParallel (ΦB '' L) B₀ := hΦBB ▸ ΦB.isParallel_image hpar
        rw [← hAP.direction_eq_of_mem hB₀_mem]
        exact ⟨(ΦB.isLine_image_iff L).mpr hLL, hpar'⟩
      -- Claim 33.6.11: ΦA, ΦB, Φ fix every line in v
      have hΦA_V : ΦA '' V = V := by
        have hα : p₁ ∈ V ∧ p₁ ∈ A := ⟨hp₁.1, mem_dirLine p₁ h⟩
        have hΦAp₁ : ΦA p₁ = p₁ := hΦA_fix hα.2
        have hp₁x : p₁ ≠ x := fun heq => hxA (heq ▸ hα.2)
        have hp₁o : p₁ ≠ o := fun heq => hoA (heq ▸ hα.2)
        calc ΦA '' V = ΦA '' line p₁ x := by rw [hV.line_eq hα.1 (refl_left x x') hp₁x]
          _ = line (ΦA p₁) (ΦA x) := ΦA.image_line p₁ x
          _ = line p₁ o := by rw [hΦAp₁, hΦAx]
          _ = V := hV.line_eq hα.1 hoV hp₁o
      have hΦB_V : ΦB '' V = V := by
        obtain ⟨β, hβV, hβB₀⟩ := (hAP.existsUnique_inter_of_not_isParallel hV hB₀
          (hnot_par_Vh B₀ hB₀_mem)).exists
        have hΦBβ : ΦB β = β := hΦB_fix hβB₀
        have hβo : β ≠ o := fun heq => hoB₀ (heq ▸ hβB₀)
        have hβx' : β ≠ x' := fun heq => hx'B₀ (heq ▸ hβB₀)
        calc ΦB '' V = ΦB '' line β o := by rw [hV.line_eq hβV hoV hβo]
          _ = line (ΦB β) (ΦB o) := ΦB.image_line β o
          _ = line β x' := by rw [hΦBβ, hΦBo]
          _ = V := hV.line_eq hβV (refl_right x x') hβx'
      have hΦ_v : ∀ L ∈ v.1, Φ '' L = L := by
        intro L hLv
        have hLL : IsLine L := v.isSpread.1 L hLv
        have hpar : IsParallel L V :=
          (hAP.direction_eq_iff hLL hV).mp
            ((hAP.direction_eq_of_mem hLv).trans (hAP.direction_eq_of_mem hV_mem).symm)
        have hnot_par_LA : ¬ IsParallel L A := fun hparLA =>
          hnot_par_Vh A hA_mem (hAP.isParallel_trans hV hLL hA (isParallel_symm hpar) hparLA)
        obtain ⟨α', hα'L, hα'A⟩ := (hAP.existsUnique_inter_of_not_isParallel hLL hA
          hnot_par_LA).exists
        have hΦA_L : ΦA '' L = L := by
          have hpar1 : IsParallel (ΦA '' L) V := hΦA_V ▸ ΦA.isParallel_image hpar
          have hpar2 : IsParallel (ΦA '' L) L :=
            hAP.isParallel_trans ((ΦA.isLine_image_iff L).mpr hLL) hV hLL hpar1
              (isParallel_symm hpar)
          exact (isParallel_iff_eq_of_inter_nonempty
            (isFlat_of_isLine ((ΦA.isLine_image_iff L).mpr hLL)) (isFlat_of_isLine hLL)
            ⟨α', ⟨α', hα'L, hΦA_fix hα'A⟩, hα'L⟩).mp hpar2
        have hnot_par_LB₀ : ¬ IsParallel L B₀ := fun hparLB =>
          hnot_par_Vh B₀ hB₀_mem (hAP.isParallel_trans hV hLL hB₀ (isParallel_symm hpar) hparLB)
        obtain ⟨β', hβ'L, hβ'B₀⟩ := (hAP.existsUnique_inter_of_not_isParallel hLL hB₀
          hnot_par_LB₀).exists
        have hΦB_L : ΦB '' L = L := by
          have hpar1 : IsParallel (ΦB '' L) V := hΦB_V ▸ ΦB.isParallel_image hpar
          have hpar2 : IsParallel (ΦB '' L) L :=
            hAP.isParallel_trans ((ΦB.isLine_image_iff L).mpr hLL) hV hLL hpar1
              (isParallel_symm hpar)
          exact (isParallel_iff_eq_of_inter_nonempty
            (isFlat_of_isLine ((ΦB.isLine_image_iff L).mpr hLL)) (isFlat_of_isLine hLL)
            ⟨β', ⟨β', hβ'L, hΦB_fix hβ'B₀⟩, hβ'L⟩).mp hpar2
        rw [LinerEquiv.mul_image, hΦA_L, hΦB_L]
      -- Claim 33.6.12: For every L ∥ Λ, Φ '' L ∩ L = ∅
      have hΦA_Λ : ΦA '' Λ = line a o := by
        rw [show Λ = line a x from line_comm x a, ΦA.image_line, hΦA_fix haA, hΦAx]
      have hline_ao_eq : line a o = line o b₀ := by
        have hoa : o ≠ a := fun h => haV (h ▸ hoV)
        have hob₀ : o ≠ b₀ := by
          intro h; subst h
          have hx'o : o = x' :=
            (hAP.existsUnique_inter_of_not_isParallel hV hΛ'_spec.1
              (fun hpar => hnot_par_ΛV (hAP.isParallel_trans hΛ hΛ'_spec.1 hV
                (isParallel_symm hΛ'_spec.2.2) (isParallel_symm hpar)))).unique
              ⟨hoV, hb₀Λ'⟩ ⟨refl_right x x', hΛ'_spec.2.1⟩
          exact hx'B₀ (hx'o ▸ hb₀B₀)
        have h1 : line a o = line a b₀ :=
          IsLine.line_eq ⟨a, b₀, hab₀, rfl⟩ (refl_left a b₀) ho_ab₀ hoa.symm
        have h2 : line o b₀ = line a b₀ :=
          IsLine.line_eq ⟨a, b₀, hab₀, rfl⟩ ho_ab₀ (refl_right a b₀) hob₀
        exact h1.trans h2.symm
      have hΦB_ob₀ : ΦB '' line o b₀ = Λ' := by
        have hx'b₀ : x' ≠ b₀ := fun h => hx'B₀ (h ▸ hb₀B₀)
        rw [ΦB.image_line, hΦBo, hΦB_fix hb₀B₀, hΛ'_spec.1.line_eq hΛ'_spec.2.1 hb₀Λ' hx'b₀]
      have hΦ_disj_Λ : ∀ L : Set X, IsLine L → IsParallel L Λ → Φ '' L ∩ L = ∅ := by
        intro L hLL hparL
        have hnot_par_LA : ¬ IsParallel L A := fun hparLA =>
          hnot_par_Λh A hA_mem (hAP.isParallel_trans hΛ hLL hA (isParallel_symm hparL) hparLA)
        obtain ⟨α, hαL, hαA⟩ := (hAP.existsUnique_inter_of_not_isParallel hLL hA hnot_par_LA).exists
        have hΦAL_par_ao : IsParallel (ΦA '' L) (line a o) :=
          hΦA_Λ ▸ ΦA.isParallel_image hparL
        have hnot_par_ΦAL_B₀ : ¬ IsParallel (ΦA '' L) B₀ := by
          intro hpar1
          have hpar_ao_B₀ : IsParallel (line a o) B₀ :=
            hAP.isParallel_trans (hΦA_Λ ▸ (ΦA.isLine_image_iff Λ).mpr hΛ)
              ((ΦA.isLine_image_iff L).mpr hLL) hB₀ (isParallel_symm hΦAL_par_ao) hpar1
          have hpar_ob₀_B₀ : IsParallel (line o b₀) B₀ := hline_ao_eq ▸ hpar_ao_B₀
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line o b₀) (isFlat_of_isLine hB₀)
            ⟨b₀, refl_right o b₀, hb₀B₀⟩).mp hpar_ob₀_B₀
          exact hoB₀ (heq ▸ refl_left o b₀)
        obtain ⟨β, hβΦAL, hβB₀⟩ := (hAP.existsUnique_inter_of_not_isParallel
          ((ΦA.isLine_image_iff L).mpr hLL) hB₀ hnot_par_ΦAL_B₀).exists
        have hα_ΦAL : α ∈ ΦA '' L := ⟨α, hαL, hΦA_fix hαA⟩
        have hβ_not_L : β ∉ L := by
          intro hβL
          have hαβ : α ≠ β := by
            intro heq; subst heq
            have hpar_AB₀ : IsParallel A B₀ :=
              (hAP.direction_eq_iff hA hB₀).mp
                ((hAP.direction_eq_of_mem hA_mem).trans (hAP.direction_eq_of_mem hB₀_mem).symm)
            exact hAB₀ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA)
              (isFlat_of_isLine hB₀) ⟨α, hαA, hβB₀⟩).mp hpar_AB₀)
          have hΦAL_eq_L : ΦA '' L = L :=
            ((ΦA.isLine_image_iff L).mpr hLL).eq_of_mem_two hLL hα_ΦAL hβΦAL hαL hβL hαβ
          have hpar_Λ_ao : IsParallel Λ (line a o) :=
            hAP.isParallel_trans hΛ hLL (hΦA_Λ ▸ (ΦA.isLine_image_iff Λ).mpr hΛ)
              (isParallel_symm hparL) (hΦAL_eq_L ▸ hΦAL_par_ao)
          have hΛ_eq_ao : Λ = line a o :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ) (isFlat_line a o)
              ⟨a, refl_right x a, refl_left a o⟩).mp hpar_Λ_ao
          exact not_mem_of_inter_eq_empty hΛ_disj_Λ'
            (hΛ_eq_ao ▸ hline_ao_eq ▸ refl_right o b₀) hb₀Λ'
        have hΦL_par_Λ' : IsParallel (Φ '' L) Λ' := by
          rw [LinerEquiv.mul_image, ← hΦB_ob₀]
          exact ΦB.isParallel_image (hline_ao_eq ▸ hΦAL_par_ao)
        have hΦL_par_L : IsParallel (Φ '' L) L :=
          hAP.isParallel_trans ((Φ.isLine_image_iff L).mpr hLL) hΛ'_spec.1 hLL hΦL_par_Λ'
            (hAP.isParallel_trans hΛ'_spec.1 hΛ hLL hΛ'_spec.2.2 (isParallel_symm hparL))
        rcases (hAP.isParallel_iff ((Φ.isLine_image_iff L).mpr hLL) hLL).mp hΦL_par_L with
          heq | hdisj
        · exfalso
          have hβ_ΦL : β ∈ Φ '' L := by
            rw [LinerEquiv.mul_image]
            exact ⟨β, hβΦAL, hΦB_fix hβB₀⟩
          exact hβ_not_L (heq ▸ hβ_ΦL)
        · exact hdisj
      -- Claim 33.6.13: Φ has no fixed points
      have hfix_empty : fixSet Φ = ∅ := by
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hΦp
        set Lp := parallelThrough hAP hΛ p
        have hLp_spec := parallelThrough_spec hAP hΛ p
        have hdisj := hΦ_disj_Λ Lp hLp_spec.1 hLp_spec.2.2
        exact not_mem_of_inter_eq_empty hdisj ⟨p, hLp_spec.2.1, hΦp⟩ hLp_spec.2.1
      -- Conclude Φ is a dilation, hence a translation
      have hΦ_dil : IsDilation Φ := by
        intro L hLL
        by_cases hpar : IsParallel (Φ '' L) L
        · exact hpar
        · exfalso
          obtain ⟨p, hpΦL, hpL⟩ := (hAP.existsUnique_inter_of_not_isParallel
            ((Φ.isLine_image_iff L).mpr hLL) hLL hpar).exists
          set V' := dirLine p v
          have hV'_mem : V' ∈ v.1 := dirLine_mem p v
          have hV'_line : IsLine V' := dirLine_isLine p v
          have hnot_par_LV' : ¬ IsParallel L V' := by
            intro hparLV'
            have hLv : L ∈ v.1 := by rw [← hAP.direction_eq_of_mem hV'_mem]; exact ⟨hLL, hparLV'⟩
            exact hpar (by rw [hΦ_v L hLv]; exact isParallel_refl L)
          have hΦV' : Φ '' V' = V' := hΦ_v V' hV'_mem
          rcases hpΦL with ⟨q, hqL, hΦqp⟩
          have hqV' : q ∈ V' := by
            have hp_ΦV' : Φ q ∈ Φ '' V' := hΦqp ▸ hΦV'.symm ▸ mem_dirLine p v
            rcases hp_ΦV' with ⟨r, hrV', hrq⟩
            exact Φ.toEquiv.injective hrq ▸ hrV'
          have hqp : q = p :=
            (hAP.existsUnique_inter_of_not_isParallel hLL hV'_line hnot_par_LV').unique
              ⟨hqL, hqV'⟩ ⟨hpL, mem_dirLine p v⟩
          have hp_fix : p ∈ fixSet Φ := hqp ▸ hΦqp
          rw [hfix_empty] at hp_fix
          exact hp_fix
      exact ⟨Φ, ⟨hΦ_dil, Or.inr hfix_empty⟩, hΦx⟩
    rcases hnot_both_par with hnb | hnc
    · exact hmain B hB_mem hAB_ne hxB hx'B b' hb'Λ' hb'B hab' hnb
    · exact hmain C hC_mem hAC_ne hxC hx'C c' hc'Λ' hc'C hac' hnc
  · have hDes : IsDesarguesian X := hSmall h5
    have hTh : IsThalesian X := isThalesian_of_isDesarguesian_isProclus hDes hAP.isProclus
    have hTr : IsTranslationLiner X :=
      (isThalesian_iff_isTranslationLiner hAP.isLong_three hAP.isAffine hAP.isRegular).mp hTh
    rw [(isTranslationLiner_iff_translationTrace_eq_univ hAP).mp hTr]
    trivial

/-- Lemma 33.6.14: If `{v} × h ⊆ T_X` for distinct directions `v, h`, then `X` is a
translation plane and `{h} × v ⊆ T_X`. -/
lemma isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    {v h : Boundary X} (hvh : v ≠ h)
    (hsub : ∀ H ∈ h.1, (v, H) ∈ hyperscaleTrace X) :
    IsTranslationLiner X ∧ ∀ V ∈ v.1, (h, V) ∈ hyperscaleTrace X := by
  have hv_tr : v ∈ translationTrace X :=
    mem_translationTrace_of_dir_prod_subset_hyperscaleTrace hAP hSmall hvh hsub
  obtain ⟨B₀, hB₀h, hB₀v⟩ := IsAffinePlane.exists_base_with_directions hvh.symm
  have hVT : B₀.IsVertTranslation :=
    (B₀.isVertTranslation_iff_mem_translationTrace hAP).mpr
      ((hAP.direction_eq_of_mem hB₀v).symm ▸ hv_tr)
  have hVS : B₀.IsVertScale :=
    (B₀.isVertScale_iff_mem_hyperscaleTrace hAP).mpr
      ((hAP.direction_eq_of_mem hB₀v).symm ▸ hsub (line B₀.o B₀.u) hB₀h)
  have hcond3 := ((B₀.isVertTranslation_and_isVertScale_tfae hAP).out 1 3).mp (And.intro hVT hVS)
  have hTr : IsTranslationLiner X :=
    ((B₀.isTranslationLiner_ternar_tfae hAP).out 3 1).mp hcond3.1
  refine ⟨hTr, fun V hVv => ?_⟩
  have hHS₀ : B₀.IsHorizScale := ((B₀.isHorizScale_tfae hAP).out 2 1).mp hcond3.2.1
  have hpair₀ : (h, line B₀.o B₀.w) ∈ hyperscaleTrace X := by
    have hp := (B₀.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS₀
    rwa [hAP.direction_eq_of_mem hB₀h] at hp
  obtain ⟨p, hpV, _, _, _⟩ := (v.isSpread.1 V hVv).exists_two_ne
  obtain ⟨T, hT, hTop⟩ := hTr B₀.o p
  have hTV : T '' line B₀.o B₀.w = V := by
    have hpar1 : IsParallel (T '' line B₀.o B₀.w) (line B₀.o B₀.w) := hT.1 _ B₀.isLine_vertAxis
    have hpar2 : IsParallel (line B₀.o B₀.w) V :=
      (hAP.direction_eq_iff B₀.isLine_vertAxis (v.isSpread.1 V hVv)).mp
        ((hAP.direction_eq_of_mem hB₀v).trans (hAP.direction_eq_of_mem hVv).symm)
    have hpar3 : IsParallel (T '' line B₀.o B₀.w) V :=
      hAP.isParallel_trans ((T.isLine_image_iff _).mpr B₀.isLine_vertAxis)
        B₀.isLine_vertAxis (v.isSpread.1 V hVv) hpar1 hpar2
    exact (isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine ((T.isLine_image_iff _).mpr B₀.isLine_vertAxis))
      (isFlat_of_isLine (v.isSpread.1 V hVv)) ⟨p, ⟨B₀.o, refl_left _ _, hTop⟩, hpV⟩).mp hpar3
  have himg := hpair₀.image T
  rw [hT.mapBoundary_eq hAP h, hTV] at himg
  exact himg

/-- Lemma 33.6.15: If `(d, L), (d, Λ) ∈ T_X` for disjoint lines `L, Λ`, then `X` is a
translation plane. -/
lemma isTranslationLiner_of_two_parallel_hyperscale (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    {d : Boundary X} {L Λ : Set X}
    (hL : (d, L) ∈ hyperscaleTrace X) (hΛ : (d, Λ) ∈ hyperscaleTrace X)
    (hdisj : L ∩ Λ = ∅) :
    IsTranslationLiner X := by
  have hsub := hyperscale_dir_of_two_parallel hAP hL hΛ hdisj
  have hne : d ≠ hAP.direction hL.1 := fun heq => hL.2.1 (heq ▸ hAP.mem_direction_self hL.1)
  exact (isTranslationLiner_and_swap_of_dir_prod_subset_hyperscaleTrace hAP hSmall hne hsub).1

/-- Lemma 33.6.16: If `(v, L), (v', L) ∈ T_X` for distinct directions `v, v'`, then
`L ∈ shearTrace X`. -/
lemma mem_shearTrace_of_two_hyperscale_dirs (hAP : IsAffinePlane X) {v v' : Boundary X}
    {L : Set X} (hvv' : v ≠ v')
    (hv : (v, L) ∈ hyperscaleTrace X) (hv' : (v', L) ∈ hyperscaleTrace X) :
    L ∈ shearTrace X := by
  refine ⟨hv.1, fun x x' hdisj => ?_⟩
  by_cases hxx' : x = x'
  · exact ⟨1, by simp [hxx'], fun z _ => rfl⟩
  · have hxL : x ∉ L := fun hx => not_mem_of_inter_eq_empty hdisj (refl_left x x') hx
    have hx'L : x' ∉ L := fun hx' => not_mem_of_inter_eq_empty hdisj (refl_right x x') hx'
    have hstep : ∀ a a' : X, a ∉ L → a' ∉ L →
        (∃ y : X, y ∈ dirLine a v ∧ y ∈ dirLine a' v' ∧ y ∉ L) →
        ∃ A : LinerEquiv X X, A a = a' ∧ L ⊆ fixSet A := by
      intro a a' haL ha'L ⟨y, hy1, hy2, hyL⟩
      obtain ⟨Φ, hΦay, hΦL⟩ := hv.2.2 (dirLine a v) (dirLine_mem a v)
        a (mem_dirLine a v) y hy1 haL hyL
      obtain ⟨Ψ, hΨya', hΨL⟩ := hv'.2.2 (dirLine a' v') (dirLine_mem a' v')
        y hy2 a' (mem_dirLine a' v') hyL ha'L
      refine ⟨Ψ * Φ, by rw [LinerEquiv.mul_apply, hΦay, hΨya'], fun z hz => ?_⟩
      rw [mem_fixSet, LinerEquiv.mul_apply, hΦL hz, hΨL hz]
    have hnot_par : ¬ IsParallel (dirLine x v) (dirLine x' v') := fun hpar =>
      hvv' (Boundary.eq_of_mem_mem (dirLine_mem x v) (by
        rw [← hAP.direction_eq_of_mem (dirLine_mem x' v')]
        exact ⟨dirLine_isLine x v, hpar⟩))
    obtain ⟨y, hy1, hy2⟩ := (hAP.existsUnique_inter_of_not_isParallel
      (dirLine_isLine x v) (dirLine_isLine x' v') hnot_par).exists
    by_cases hyL : y ∉ L
    · exact hstep x x' hxL hx'L ⟨y, hy1, hy2, hyL⟩
    · push Not at hyL
      have h3 := hAP.isLong_three (line x x') ⟨x, x', hxx', rfl⟩
      obtain ⟨o, ho_xx', hox, hox'⟩ := exists_third_point_of_three_le_mk (by simpa using h3)
      have hoL : o ∉ L := fun ho => not_mem_of_inter_eq_empty hdisj ho_xx' ho
      have hnot_par1 : ¬ IsParallel (dirLine x v) (dirLine o v') := fun hpar =>
        hvv' (Boundary.eq_of_mem_mem (dirLine_mem x v) (by
          rw [← hAP.direction_eq_of_mem (dirLine_mem o v')]
          exact ⟨dirLine_isLine x v, hpar⟩))
      obtain ⟨z, hz1, hz2⟩ := (hAP.existsUnique_inter_of_not_isParallel
        (dirLine_isLine x v) (dirLine_isLine o v') hnot_par1).exists
      have hzL : z ∉ L := by
        intro hzL
        have hnot_par_xL : ¬ IsParallel (dirLine x v) L := fun hpar =>
          hv.2.1 (by rw [← hAP.direction_eq_of_mem (dirLine_mem x v)]; exact ⟨hv.1,
            isParallel_symm hpar⟩)
        have hzy : z = y := (hAP.existsUnique_inter_of_not_isParallel
          (dirLine_isLine x v) hv.1 hnot_par_xL).unique ⟨hz1, hzL⟩ ⟨hy1, hyL⟩
        have hy_ov' : y ∈ dirLine o v' := hzy ▸ hz2
        have hpar_v' : dirLine o v' = dirLine x' v' :=
          (dirLine_eq_of_mem (dirLine_mem x' v') hy2).symm.trans
            (dirLine_eq_of_mem (dirLine_mem o v') hy_ov') |>.symm
        have hx'_ov' : x' ∈ dirLine o v' := hpar_v' ▸ mem_dirLine x' v'
        have hline_eq : line x x' = dirLine o v' :=
          (IsLine.line_eq ⟨x, x', hxx', rfl⟩ ho_xx' (refl_right x x') hox').symm.trans
            ((dirLine_isLine o v').line_eq (mem_dirLine o v') hx'_ov' hox')
        exact not_mem_of_inter_eq_empty hdisj (hline_eq ▸ hy_ov') hyL
      have hnot_par2 : ¬ IsParallel (dirLine o v) (dirLine x' v') := fun hpar =>
        hvv' (Boundary.eq_of_mem_mem (dirLine_mem o v) (by
          rw [← hAP.direction_eq_of_mem (dirLine_mem x' v')]
          exact ⟨dirLine_isLine o v, hpar⟩))
      obtain ⟨z', hz'1, hz'2⟩ := (hAP.existsUnique_inter_of_not_isParallel
        (dirLine_isLine o v) (dirLine_isLine x' v') hnot_par2).exists
      have hz'L : z' ∉ L := by
        intro hz'L
        have hnot_par_x'L : ¬ IsParallel (dirLine x' v') L := fun hpar =>
          hv'.2.1 (by rw [← hAP.direction_eq_of_mem (dirLine_mem x' v')]; exact ⟨hv'.1,
            isParallel_symm hpar⟩)
        have hz'y : z' = y := (hAP.existsUnique_inter_of_not_isParallel
          (dirLine_isLine x' v') hv'.1 hnot_par_x'L).unique ⟨hz'2, hz'L⟩ ⟨hy2, hyL⟩
        have hy_ov : y ∈ dirLine o v := hz'y ▸ hz'1
        have hpar_v : dirLine o v = dirLine x v :=
          (dirLine_eq_of_mem (dirLine_mem x v) hy1).symm.trans
            (dirLine_eq_of_mem (dirLine_mem o v) hy_ov) |>.symm
        have hx_ov : x ∈ dirLine o v := hpar_v ▸ mem_dirLine x v
        have hline_eq : line x x' = dirLine o v :=
          (IsLine.line_eq ⟨x, x', hxx', rfl⟩ (refl_left x x') ho_xx' hox.symm).symm.trans
            ((dirLine_isLine o v).line_eq hx_ov (mem_dirLine o v) hox.symm)
        exact not_mem_of_inter_eq_empty hdisj (hline_eq ▸ hy_ov) hyL
      obtain ⟨A₁, hA₁xo, hA₁L⟩ := hstep x o hxL hoL ⟨z, hz1, hz2, hzL⟩
      obtain ⟨A₂, hA₂ox', hA₂L⟩ := hstep o x' hoL hx'L ⟨z', hz'1, hz'2, hz'L⟩
      refine ⟨A₂ * A₁, by rw [LinerEquiv.mul_apply, hA₁xo, hA₂ox'], fun w hw => ?_⟩
      rw [mem_fixSet, LinerEquiv.mul_apply, hA₁L hw, hA₂L hw]

/-- Lemma 33.6.17: If `v ≠ h`, `(h, L) ∈ T_X`, and `{v} × (linePencil o \ v) ⊆ T_X`, then
`X` is Desarguesian. -/
lemma isDesarguesian_of_hyperscale_pencil_and_other (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    {v h : Boundary X} (hvh : v ≠ h) {L : Set X} {o : X}
    (hL : (h, L) ∈ hyperscaleTrace X)
    (hpencil : ∀ M ∈ linePencil o, M ∉ v.1 → (v, M) ∈ hyperscaleTrace X) :
    IsDesarguesian X := by
  -- Case 1 helper: o ∈ L ∧ L ∈ v.1
  have hcase1 : ∀ (h' : Boundary X) (L' : Set X), h' ≠ v → o ∈ L' → L' ∈ v.1 →
      (h', L') ∈ hyperscaleTrace X → IsDesarguesian X := by
    intro h' L' hh'v hoL' hL'v hpair'
    set H := dirLine o h'
    have hHh' : H ∈ h'.1 := dirLine_mem o h'
    have hH : IsLine H := dirLine_isLine o h'
    have hL' : IsLine L' := hpair'.1
    have hnot_par_HL' : ¬ IsParallel H L' := fun hpar =>
      hh'v (Boundary.eq_of_mem_mem hHh' (by rw [← hAP.direction_eq_of_mem hL'v]; exact ⟨hH, hpar⟩))
    obtain ⟨u, huH, huo⟩ := hH.exists_ne o
    obtain ⟨w, hwL', hwo⟩ := hL'.exists_ne o
    have hline_ou : line o u = H := hH.line_eq (mem_dirLine o h') huH huo.symm
    have hline_ow : line o w = L' := hL'.line_eq hoL' hwL' hwo.symm
    have hw_not_H : w ∉ H := fun hwH =>
      hnot_par_HL' ((hH.eq_of_mem_two hL' (mem_dirLine o h') hwH hoL' hwL' hwo.symm) ▸
        isParallel_refl L')
    have htri : IsTriangle u o w := by
      have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
        rw [← flatHull_pair o u, flatHull_insert_flatHull]
        congr 1; ext x; simp [or_comm, or_left_comm]
      unfold IsTriangle
      rw [← rank_flatHull, h1]
      exact (isPlane_flatHull_insert (hline_ou ▸ hH) (hline_ou ▸ hw_not_H)).2
    let B : AffineBase X := ⟨u, o, w, htri⟩
    have hHS : B.IsHorizScale := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hdir : hAP.direction B.isLine_horizAxis = h' :=
        hAP.direction_eq_of_mem (by simpa [B, hline_ou] using hHh')
      simpa [B, hline_ow, hdir] using hpair')
    have hVS : B.IsVertScale := (B.isVertScale_iff_mem_hyperscaleTrace hAP).mpr (by
      have hdir : hAP.direction B.isLine_vertAxis = v :=
        hAP.direction_eq_of_mem (by simpa [B, hline_ow] using hL'v)
      have hH_not_v : H ∉ v.1 := fun hm => hh'v (Boundary.eq_of_mem_mem hHh' hm)
      simpa [B, hline_ou, hdir] using hpencil H ⟨hH, mem_dirLine o h'⟩ hH_not_v)
    -- Use (v, diag) ∈ T_X to get another direction for L', hence L' ∈ shearTrace X
    have hdiag_not_v : B.diag hAP ∉ v.1 := fun hm =>
      B.not_isParallel_diag_vertAxis hAP ((hAP.direction_eq_iff (B.isLine_diag hAP)
        B.isLine_vertAxis).mp ((hAP.direction_eq_of_mem hm).trans
        (hAP.direction_eq_of_mem (by simpa [B, hline_ow] using hL'v)).symm))
    have hdiag_pair : (v, B.diag hAP) ∈ hyperscaleTrace X :=
      hpencil (B.diag hAP) ⟨B.isLine_diag hAP, B.o_mem_diag hAP⟩ hdiag_not_v
    have hp_diunit := B.isParallelogram_diunit hAP
    have hBv : line B.o B.w ∈ v.1 := by simpa [B, hline_ow] using hL'v
    have hue_mem_v : line B.u (B.diunit hAP) ∈ v.1 := by
      rw [← hAP.direction_eq_of_mem hBv]
      exact ⟨⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩,
        isParallel_symm (by simpa [line_comm] using hp_diunit.2.2.1)⟩
    have h3_ue := hAP.isLong_three (line B.u (B.diunit hAP))
      ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩
    obtain ⟨u', hu'_ue, hu'u, hu'e⟩ := exists_third_point_of_three_le_mk (by simpa using h3_ue)
    have hu_not_diag : B.u ∉ B.diag hAP := fun huD =>
      hp_diunit.isTriangle_abd.not_mem_line_bc huD
    have hu'_not_diag : u' ∉ B.diag hAP := by
      intro hu'D
      have hu'e' : u' = B.diunit hAP :=
        (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
          ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩
          (fun hpar => B.not_isParallel_diag_vertAxis hAP
            (hAP.isParallel_trans (B.isLine_diag hAP)
              ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩ B.isLine_vertAxis
              hpar (isParallel_symm (by simpa [line_comm] using hp_diunit.2.2.1))))).unique
          ⟨hu'D, hu'_ue⟩ ⟨B.diunit_mem_diag hAP, refl_right _ _⟩
      exact hu'e hu'e'
    obtain ⟨Φ, hΦuu', hΦ_diag⟩ := hdiag_pair.2.2 (line B.u (B.diunit hAP)) hue_mem_v
      B.u (refl_left _ _) u' hu'_ue hu_not_diag hu'_not_diag
    have hΦo : Φ B.o = B.o := hΦ_diag (B.o_mem_diag hAP)
    have hΦe : Φ (B.diunit hAP) = B.diunit hAP := hΦ_diag (B.diunit_mem_diag hAP)
    have hΦ_ue : Φ '' line B.u (B.diunit hAP) = line B.u (B.diunit hAP) := by
      rw [Φ.image_line, hΦuu', hΦe]
      exact (IsLine.line_eq ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩
        hu'_ue (refl_right _ _) hu'e)
    have hΦ_L' : Φ '' L' = L' := by
      have hpar1 : IsParallel L' (line B.u (B.diunit hAP)) := by
        rw [← hline_ow]; exact by simpa [line_comm] using hp_diunit.2.2.1
      have hpar2 : IsParallel (Φ '' L') L' :=
        hAP.isParallel_trans ((Φ.isLine_image_iff L').mpr hL')
          ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩ hL'
          (hΦ_ue ▸ Φ.isParallel_image hpar1) (isParallel_symm hpar1)
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Φ.isLine_image_iff L').mpr hL')) (isFlat_of_isLine hL')
        ⟨B.o, ⟨B.o, hoL', hΦo⟩, hoL'⟩).mp hpar2
    have hΦ_H_ne : Φ '' H ≠ H := by
      intro heq
      have hu'H : u' ∈ H := heq ▸ ⟨B.u, huH, hΦuu'⟩
      have heq_u' : u' = B.u :=
        (hAP.existsUnique_inter_of_not_isParallel hH
          ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩
          (fun hpar => B.not_isParallel_horizAxis_vertAxis
            (hAP.isParallel_trans B.isLine_horizAxis
              ⟨B.u, B.diunit hAP, hp_diunit.isTriangle_abd.ne_ac, rfl⟩ B.isLine_vertAxis
              (hline_ou.symm ▸ hpar)
              (isParallel_symm (by simpa [line_comm] using hp_diunit.2.2.1))))).unique
          ⟨hu'H, hu'_ue⟩ ⟨huH, refl_left _ _⟩
      exact hu'u heq_u'
    have hΦh'_ne : Φ.mapBoundary h' ≠ h' := by
      intro heq
      have hΦH_mem : Φ '' H ∈ h'.1 := heq ▸ Φ.image_mem_mapBoundary hHh'
      have hpar : IsParallel (Φ '' H) H :=
        (hAP.direction_eq_iff ((Φ.isLine_image_iff H).mpr hH) hH).mp
          ((hAP.direction_eq_of_mem hΦH_mem).trans (hAP.direction_eq_of_mem hHh').symm)
      exact hΦ_H_ne ((isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Φ.isLine_image_iff H).mpr hH)) (isFlat_of_isLine hH)
        ⟨B.o, ⟨B.o, mem_dirLine o h', hΦo⟩, mem_dirLine o h'⟩).mp hpar)
    have hpair'' : (Φ.mapBoundary h', L') ∈ hyperscaleTrace X := by
      have himg := hpair'.image Φ
      rwa [hΦ_L'] at himg
    have hL'_sh : L' ∈ shearTrace X :=
      mem_shearTrace_of_two_hyperscale_dirs hAP hΦh'_ne hpair'' hpair'
    have hVSh : B.IsVertShear hAP :=
      (B.isVertShear_iff_mem_shearTrace hAP).mpr (by simpa [B, hline_ow] using hL'_sh)
    have hM := ((B.isCorps_scales_tfae hAP).out 2 1).mp (And.intro hHS (And.intro hVSh hVS))
    exact ((B.isDesarguesian_ternar_tfae hAP).out 6 1).mp hM
  -- Case 3 helper: o ∉ L' ∧ L' ∈ v.1
  have hcase3 : ∀ (h' : Boundary X) (L' : Set X), h' ≠ v → o ∉ L' → L' ∈ v.1 →
      (h', L') ∈ hyperscaleTrace X → IsDesarguesian X := by
    intro h' L' hh'v hoL' hL'v hpair'
    set D := dirLine o h'
    have hD_mem : D ∈ h'.1 := dirLine_mem o h'
    have hD : IsLine D := dirLine_isLine o h'
    have h3 := hAP.isLong_three D hD
    obtain ⟨q, hqD, hqL'⟩ : ∃ q ∈ D, q ∈ L' := by
      have hnot_par : ¬ IsParallel D L' := fun hpar =>
        hh'v (Boundary.eq_of_mem_mem hD_mem (by
          rw [← hAP.direction_eq_of_mem hL'v]; exact ⟨hD, hpar⟩))
      exact (hAP.existsUnique_inter_of_not_isParallel hD hpair'.1 hnot_par).exists
    have hoq : o ≠ q := fun heq => hoL' (heq ▸ hqL')
    have hD_eq : D = line o q := (hD.line_eq (mem_dirLine o h') hqD hoq).symm
    obtain ⟨x, hxD, hxo, hxq⟩ := exists_third_point_of_three_le_mk (by rw [← hD_eq]; exact h3)
    have hxL' : x ∉ L' := fun hxL' =>
      hxq ((hAP.existsUnique_inter_of_not_isParallel hD hpair'.1 (fun hpar =>
        hh'v (Boundary.eq_of_mem_mem hD_mem (by
          rw [← hAP.direction_eq_of_mem hL'v]; exact ⟨hD, hpar⟩)))).unique
        ⟨hD_eq.symm ▸ hxD, hxL'⟩ ⟨hqD, hqL'⟩)
    obtain ⟨Φ, hΦox, hΦL'⟩ := hpair'.2.2 D hD_mem o (mem_dirLine o h') x (hD_eq.symm ▸ hxD)
      hoL' hxL'
    have hΦ_L'_eq : Φ '' L' = L' := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; rwa [hΦL' hu]
      · intro hz; exact ⟨z, hz, hΦL' hz⟩
    have hΦv : Φ.mapBoundary v = v :=
      Boundary.eq_of_mem_mem (hΦ_L'_eq ▸ Φ.image_mem_mapBoundary hL'v) hL'v
    have hD_not_v : D ∉ v.1 := fun hm => hh'v (Boundary.eq_of_mem_mem hD_mem hm)
    -- Choose a line Λ through o not in v and not D, so Φ '' Λ is disjoint from Λ?
    -- Actually take Λ ∈ linePencil o \ v with x ∉ Λ (e.g., if Λ ≠ D, then x ∉ Λ since D ∩ Λ = {o})
    -- Wait: we just need a line Λ through o not in v, and Λ' = Φ '' Λ through x.
    -- If Λ = D, then Φ '' D = D, not disjoint! So pick Λ ∈ linePencil o \ (v ∪ h').
    obtain ⟨M, hMp, hMv, hMh'⟩ : ∃ M ∈ linePencil o, M ∉ v.1 ∧ M ∉ h'.1 := by
      set V₀ := dirLine o v
      have hV₀ : IsLine V₀ := dirLine_isLine o v
      obtain ⟨w, hwV₀, hwo⟩ := hV₀.exists_ne o
      have hw_not_D : w ∉ D := fun hwD =>
        hD_not_v ((hD.eq_of_mem_two hV₀ (mem_dirLine o h') hwD (mem_dirLine o v) hwV₀
          hwo.symm) ▸ dirLine_mem o v)
      have hline_wx : IsLine (line w x) := ⟨w, x, fun heq => hw_not_D (heq ▸ hD_eq.symm ▸ hxD), rfl⟩
      obtain ⟨z, hz_wx, hzw, hzx⟩ := exists_third_point_of_three_le_mk
        (hAP.isLong_three (line w x) hline_wx)
      have hzo : z ≠ o := by
        intro heq; subst heq
        have hline_eq : line w x = D :=
          (hline_wx.line_eq hz_wx (refl_right w x) hzx).symm.trans
            (hD.line_eq (mem_dirLine z h') (hD_eq.symm ▸ hxD) hxo.symm)
        exact hw_not_D (hline_eq ▸ refl_left w x)
      refine ⟨line o z, ⟨⟨o, z, hzo.symm, rfl⟩, refl_left o z⟩, ?_, ?_⟩
      · intro hmv
        have heq : line o z = V₀ := dirLine_eq_of_mem hmv (refl_left o z) |>.symm
        have hzV₀ : z ∈ V₀ := heq ▸ refl_right o z
        have hline_eq : line w x = V₀ :=
          (hline_wx.line_eq (refl_left w x) hz_wx hzw.symm).symm.trans
            (hV₀.line_eq hwV₀ hzV₀ hzw.symm)
        have hxV₀ : x ∈ V₀ := hline_eq ▸ refl_right w x
        have hD_eq_V₀ : D = V₀ :=
          hD.eq_of_mem_two hV₀ (mem_dirLine o h') (hD_eq.symm ▸ hxD)
            (mem_dirLine o v) hxV₀ hxo.symm
        exact hD_not_v (hD_eq_V₀ ▸ dirLine_mem o v)
      · intro hmh'
        have heq : line o z = D := dirLine_eq_of_mem hmh' (refl_left o z) |>.symm
        have hzD : z ∈ D := heq ▸ refl_right o z
        have hline_eq : line w x = D :=
          (hline_wx.line_eq hz_wx (refl_right w x) hzx).symm.trans
            (hD.line_eq hzD (hD_eq.symm ▸ hxD) hzx)
        exact hw_not_D (hline_eq ▸ refl_left w x)
    have hM_pair : (v, M) ∈ hyperscaleTrace X := hpencil M hMp hMv
    have hΦM_pair : (v, Φ '' M) ∈ hyperscaleTrace X := by
      have himg := hM_pair.image Φ
      rwa [hΦv] at himg
    have hM'_mem_x : x ∈ Φ '' M := ⟨o, hMp.2, hΦox⟩
    have hM_not_x : x ∉ M := fun hxM =>
      hMh' ((hD.eq_of_mem_two hMp.1 (mem_dirLine o h') (hD_eq.symm ▸ hxD)
        hMp.2 hxM hxo.symm) ▸ hD_mem)
    -- Take Λ' through x parallel to M
    set M' := parallelThrough hAP hMp.1 x
    have hM'_spec := parallelThrough_spec hAP hMp.1 x
    have hM'_not_v : M' ∉ v.1 := fun hm =>
      hMv (by rw [← hAP.direction_eq_of_mem hm]; exact ⟨hMp.1, isParallel_symm hM'_spec.2.2⟩)
    -- Φ '' M' is not needed; instead, Φ⁻¹ '' M' ∈ linePencil o \ v!
    have hΦinvM'_pencil : Φ.symm '' M' ∈ linePencil o :=
      ⟨(Φ.symm.isLine_image_iff M').mpr hM'_spec.1,
       ⟨x, hM'_spec.2.1, by
          have h1 : Φ.symm (Φ o) = o := Φ.toEquiv.symm_apply_apply o
          rw [← hΦox, h1]⟩⟩
    have hΦinvM'_not_v : Φ.symm '' M' ∉ v.1 := by
      intro hm
      have h1 : Φ '' (Φ.symm '' M') ∈ v.1 := hΦv ▸ Φ.image_mem_mapBoundary hm
      have h2 : Φ '' (Φ.symm '' M') = M' := by
        ext z; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [Φ.apply_symm_apply]
        · intro hz; exact ⟨Φ.symm z, ⟨z, hz, rfl⟩, Φ.apply_symm_apply z⟩
      exact hM'_not_v (h2 ▸ h1)
    have hM'_pair : (v, M') ∈ hyperscaleTrace X := by
      have himg := (hpencil (Φ.symm '' M') hΦinvM'_pencil hΦinvM'_not_v).image Φ
      have h2 : Φ '' (Φ.symm '' M') = M' := by
        ext z; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [Φ.apply_symm_apply]
        · intro hz; exact ⟨Φ.symm z, ⟨z, hz, rfl⟩, Φ.apply_symm_apply z⟩
      rwa [hΦv, h2] at himg
    have hdisj_MM' : M ∩ M' = ∅ := by
      rcases (hAP.isParallel_iff hMp.1 hM'_spec.1).mp (isParallel_symm hM'_spec.2.2) with heq | hd
      · exact (hM_not_x (heq ▸ hM'_spec.2.1)).elim
      · exact hd
    have hTr : IsTranslationLiner X :=
      isTranslationLiner_of_two_parallel_hyperscale hAP hSmall hM_pair hM'_pair hdisj_MM'
    obtain ⟨p, hpL', _, _, _⟩ := hpair'.1.exists_two_ne
    obtain ⟨T, hT, hTpo⟩ := hTr p o
    have hTL'_v : T '' L' ∈ v.1 := by
      rw [← hT.mapBoundary_eq hAP v]
      exact T.image_mem_mapBoundary hL'v
    have hTL'_pair : (h', T '' L') ∈ hyperscaleTrace X := by
      have himg := hpair'.image T
      rwa [hT.mapBoundary_eq hAP h'] at himg
    exact hcase1 h' (T '' L') hh'v ⟨p, hpL', hTpo⟩ hTL'_v hTL'_pair
  -- Now split on o ∈ L and L ∈ v.1
  by_cases hLv : L ∈ v.1
  · by_cases hoL : o ∈ L
    · exact hcase1 h L hvh.symm hoL hLv hL
    · exact hcase3 h L hvh.symm hoL hLv hL
  · by_cases hoL : o ∈ L
    · -- Case 2: o ∈ L ∧ L ∉ v.1
      set H := dirLine o h
      set V := dirLine o v
      have hH_mem : H ∈ h.1 := dirLine_mem o h
      have hV_mem : V ∈ v.1 := dirLine_mem o v
      have hH : IsLine H := dirLine_isLine o h
      have hV : IsLine V := dirLine_isLine o v
      have hH_not_v : H ∉ v.1 := fun hm => hvh (Boundary.eq_of_mem_mem hm hH_mem)
      have hpairH : (v, H) ∈ hyperscaleTrace X := hpencil H ⟨hH, mem_dirLine o h⟩ hH_not_v
      obtain ⟨x, hxL, hxo⟩ := hL.1.exists_ne o
      have hxH : x ∉ H := fun hxH => by
        have heq : L = H := hL.1.eq_of_mem_two hH hoL hxL (mem_dirLine o h) hxH hxo.symm
        exact hL.2.1 (heq ▸ hH_mem)
      have hxV : x ∉ V := fun hxV => by
        have heq : L = V := hL.1.eq_of_mem_two hV hoL hxL (mem_dirLine o v) hxV hxo.symm
        exact hLv (heq ▸ hV_mem)
      set D := dirLine x v
      have hD_mem : D ∈ v.1 := dirLine_mem x v
      have hD : IsLine D := dirLine_isLine x v
      have hnot_par_DH : ¬ IsParallel D H := fun hpar =>
        hvh (Boundary.eq_of_mem_mem hD_mem
          (by rw [← hAP.direction_eq_of_mem hH_mem]; exact ⟨hD, hpar⟩))
      obtain ⟨q, hqD, hqH⟩ := (hAP.existsUnique_inter_of_not_isParallel hD hH hnot_par_DH).exists
      have hxq : x ≠ q := fun heq => hxH (heq ▸ hqH)
      have hD_eq : D = line x q := (hD.line_eq (mem_dirLine x v) hqD hxq).symm
      obtain ⟨y, hyD, hyx, hyq⟩ := exists_third_point_of_three_le_mk
        (by rw [← hD_eq]; exact hAP.isLong_three D hD)
      have hyH : y ∉ H := fun hyH =>
        hyq ((hAP.existsUnique_inter_of_not_isParallel hD hH hnot_par_DH).unique
          ⟨hD_eq.symm ▸ hyD, hyH⟩ ⟨hqD, hqH⟩)
      obtain ⟨Φ, hΦxy, hΦH⟩ := hpairH.2.2 D hD_mem x (mem_dirLine x v) y (hD_eq.symm ▸ hyD)
        hxH hyH
      have hΦo : Φ o = o := hΦH (mem_dirLine o h)
      have hΦV : Φ '' V = V := by
        have hΦq : Φ q = q := hΦH hqH
        have hΦD : Φ '' D = D := by
          calc Φ '' D = Φ '' line x q := by rw [hD_eq]
            _ = line (Φ x) (Φ q) := Φ.image_line x q
            _ = line y q := by rw [hΦxy, hΦq]
            _ = D := hD.line_eq (hD_eq.symm ▸ hyD) hqD hyq
        have hpar : IsParallel V D :=
          (hAP.direction_eq_iff hV hD).mp
            ((hAP.direction_eq_of_mem hV_mem).trans (hAP.direction_eq_of_mem hD_mem).symm)
        have hpar' : IsParallel (Φ '' V) V :=
          hAP.isParallel_trans ((Φ.isLine_image_iff V).mpr hV) hD hV
            (hΦD ▸ Φ.isParallel_image hpar) (isParallel_symm hpar)
        exact (isParallel_iff_eq_of_inter_nonempty
          (isFlat_of_isLine ((Φ.isLine_image_iff V).mpr hV)) (isFlat_of_isLine hV)
          ⟨o, ⟨o, mem_dirLine o v, hΦo⟩, mem_dirLine o v⟩).mp hpar'
      set Dh := dirLine y h
      have hDh_mem : Dh ∈ h.1 := dirLine_mem y h
      have hDh : IsLine Dh := dirLine_isLine y h
      have hnot_par_DhV : ¬ IsParallel Dh V := fun hpar =>
        hvh (Boundary.eq_of_mem_mem hV_mem (by
          rw [← hAP.direction_eq_of_mem hDh_mem]; exact ⟨hV, isParallel_symm hpar⟩))
      obtain ⟨z, hzDh, hzV⟩ := (hAP.existsUnique_inter_of_not_isParallel hDh hV hnot_par_DhV).exists
      have hyL : y ∉ L := by
        intro hyL
        have hD_eq_L : D = L := hD.eq_of_mem_two hL.1 (mem_dirLine x v) (hD_eq.symm ▸ hyD)
          hxL hyL hyx.symm
        exact hLv (hD_eq_L ▸ hD_mem)
      have hzL : z ∉ L := by
        intro hzL
        have hzo : z = o :=
          (hAP.existsUnique_inter_of_not_isParallel hV hL.1
            (fun hpar => hLv (by rw [← hAP.direction_eq_of_mem hV_mem]; exact ⟨hL.1,
              isParallel_symm hpar⟩))).unique
            ⟨hzV, hzL⟩ ⟨mem_dirLine o v, hoL⟩
        have hoDh : o ∈ Dh := hzo ▸ hzDh
        have hDh_eq_H : Dh = H := dirLine_eq_of_mem hDh_mem hoDh |>.symm.trans rfl
        exact hyH (hDh_eq_H ▸ mem_dirLine y h)
      obtain ⟨Ψ, hΨyz, hΨL⟩ := hL.2.2 Dh hDh_mem y (mem_dirLine y h) z hzDh hyL hzL
      set A := Ψ * Φ
      have hAo : A o = o := by rw [LinerEquiv.mul_apply, hΦo, hΨL hoL]
      have hAx : A x = z := by rw [LinerEquiv.mul_apply, hΦxy, hΨyz]
      have hAL : A '' L = V := by
        have hzo : z ≠ o := fun heq => hzL (heq ▸ hoL)
        have hL_eq : line o x = L := hL.1.line_eq hoL hxL hxo.symm
        rw [← hL_eq, A.image_line, hAo, hAx, hV.line_eq (mem_dirLine o v) hzV hzo.symm]
      have hpairA : (A.mapBoundary h, V) ∈ hyperscaleTrace X := by
        have himg := hL.image A
        rwa [hAL] at himg
      have hAh_ne_v : A.mapBoundary h ≠ v := fun heq =>
        hpairA.2.1 (heq.symm ▸ hV_mem)
      exact hcase1 (A.mapBoundary h) V hAh_ne_v (mem_dirLine o v) hV_mem hpairA
    · -- Case 4: o ∉ L ∧ L ∉ v.1
      -- Pick Λ ∈ linePencil o \ (v ∪ h ∪ L_‖) using #(linePencil o) ≥ 4
      have hex_Λ : ∃ Λ ∈ linePencil o, Λ ∉ v.1 ∧ Λ ∉ h.1 ∧ Λ ∉ (hAP.direction hL.1).1 := by
        -- Pick 4 distinct points on L? No, L has ≥ 3 points; if #L = 3, |∂X| = 4, and
        -- v, h, L_‖ are 3 distinct directions, so there is a 4th direction!
        have h3 := hAP.isLong_three L hL.1
        obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := exists_pair_ne_of_two_le_mk (le_trans (by norm_num) h3)
        obtain ⟨a₃, ha₃, ha₃₁, ha₃₂⟩ := exists_third_ne_of_two_lt_mk
          (lt_of_lt_of_le (by norm_num) h3) a₁ a₂
        -- Each line o aᵢ is not parallel to L (since o ∉ L), and they are 3 distinct lines
        -- through o! At most 1 is in v.1 and at most 1 is in h.1, so at least 1 is in neither!
        have hmk : ∀ a ∈ L, line o a ∈ linePencil o ∧ line o a ∉ (hAP.direction hL.1).1 := by
          intro a ha
          have hoa : o ≠ a := fun heq => hoL (heq ▸ ha)
          refine ⟨⟨⟨o, a, hoa, rfl⟩, refl_left o a⟩, fun hm => ?_⟩
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line o a) (isFlat_of_isLine hL.1)
            ⟨a, refl_right o a, ha⟩).mp hm.2
          dsimp only at heq
          exact hoL (heq ▸ refl_left o a)
        have hne_oa : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → line o a ≠ line o b := by
          intro a ha b hb hab heq
          have hb_oa : b ∈ line o a := heq ▸ refl_right o b
          have hoa : o ≠ a := fun h => hoL (h ▸ ha)
          have hL_eq : line o a = L :=
            (IsLine.line_eq ⟨o, a, hoa, rfl⟩ (refl_right o a) hb_oa hab).symm.trans
              (hL.1.line_eq ha hb hab)
          exact hoL (hL_eq ▸ refl_left o a)
        have h12 := hne_oa a₁ ha₁ a₂ ha₂ ha₁₂
        have h13 := hne_oa a₁ ha₁ a₃ ha₃ ha₃₁.symm
        have h23 := hne_oa a₂ ha₂ a₃ ha₃ ha₃₂.symm
        by_cases h1v : line o a₁ ∈ v.1
        · have h2v : line o a₂ ∉ v.1 := fun hm =>
            h12 ((dirLine_eq_of_mem h1v (refl_left o a₁)).symm.trans
              (dirLine_eq_of_mem hm (refl_left o a₂)))
          have h3v : line o a₃ ∉ v.1 := fun hm =>
            h13 ((dirLine_eq_of_mem h1v (refl_left o a₁)).symm.trans
              (dirLine_eq_of_mem hm (refl_left o a₃)))
          by_cases h2h : line o a₂ ∈ h.1
          · have h3h : line o a₃ ∉ h.1 := fun hm =>
              h23 ((dirLine_eq_of_mem h2h (refl_left o a₂)).symm.trans
                (dirLine_eq_of_mem hm (refl_left o a₃)))
            exact ⟨line o a₃, (hmk a₃ ha₃).1, h3v, h3h, (hmk a₃ ha₃).2⟩
          · exact ⟨line o a₂, (hmk a₂ ha₂).1, h2v, h2h, (hmk a₂ ha₂).2⟩
        · by_cases h1h : line o a₁ ∈ h.1
          · have h2h : line o a₂ ∉ h.1 := fun hm =>
              h12 ((dirLine_eq_of_mem h1h (refl_left o a₁)).symm.trans
                (dirLine_eq_of_mem hm (refl_left o a₂)))
            have h3h : line o a₃ ∉ h.1 := fun hm =>
              h13 ((dirLine_eq_of_mem h1h (refl_left o a₁)).symm.trans
                (dirLine_eq_of_mem hm (refl_left o a₃)))
            by_cases h2v : line o a₂ ∈ v.1
            · have h3v : line o a₃ ∉ v.1 := fun hm =>
                h23 ((dirLine_eq_of_mem h2v (refl_left o a₂)).symm.trans
                  (dirLine_eq_of_mem hm (refl_left o a₃)))
              exact ⟨line o a₃, (hmk a₃ ha₃).1, h3v, h3h, (hmk a₃ ha₃).2⟩
            · exact ⟨line o a₂, (hmk a₂ ha₂).1, h2v, h2h, (hmk a₂ ha₂).2⟩
          · exact ⟨line o a₁, (hmk a₁ ha₁).1, h1v, h1h, (hmk a₁ ha₁).2⟩
      obtain ⟨Λ, hΛp, hΛv, hΛh, hΛL⟩ := hex_Λ
      have hnot_par_ΛL : ¬ IsParallel Λ L := fun hpar => hΛL ⟨hΛp.1, hpar⟩
      obtain ⟨x, hxΛ, hxL⟩ := (hAP.existsUnique_inter_of_not_isParallel hΛp.1 hL.1
        hnot_par_ΛL).exists
      have hnot_par_hv : ¬ IsParallel (dirLine o h) (dirLine x v) := fun hpar =>
        hvh (Boundary.eq_of_mem_mem (dirLine_mem x v) (by
          rw [← hAP.direction_eq_of_mem (dirLine_mem o h)]
          exact ⟨dirLine_isLine x v, isParallel_symm hpar⟩))
      obtain ⟨y, hyh, hyv⟩ := (hAP.existsUnique_inter_of_not_isParallel
        (dirLine_isLine o h) (dirLine_isLine x v) hnot_par_hv).exists
      have hyL : y ∉ L := by
        intro hyL
        have hxy : y = x :=
          (hAP.existsUnique_inter_of_not_isParallel (dirLine_isLine x v) hL.1
            (fun hpar => hLv (by rw [← hAP.direction_eq_of_mem (dirLine_mem x v)]; exact ⟨hL.1,
              isParallel_symm hpar⟩))).unique
            ⟨hyv, hyL⟩ ⟨mem_dirLine x v, hxL⟩
        have hx_oh : x ∈ dirLine o h := hxy ▸ hyh
        have hxo : x ≠ o := fun heq => hoL (heq ▸ hxL)
        have hΛ_eq : Λ = dirLine o h :=
          hΛp.1.eq_of_mem_two (dirLine_isLine o h) hΛp.2 hxΛ (mem_dirLine o h) hx_oh hxo.symm
        exact hΛh (hΛ_eq ▸ dirLine_mem o h)
      obtain ⟨Φ, hΦoy, hΦL⟩ := hL.2.2 (dirLine o h) (dirLine_mem o h) o (mem_dirLine o h) y hyh
        hoL hyL
      have hΦx : Φ x = x := hΦL hxL
      have hxo : x ≠ o := fun heq => hoL (heq ▸ hxL)
      have hxy : x ≠ y := fun heq => hyL (heq ▸ hxL)
      have hΦΛ : Φ '' Λ = dirLine x v := by
        rw [← hΛp.1.line_eq hxΛ hΛp.2 hxo, Φ.image_line, hΦx, hΦoy,
          (dirLine_isLine x v).line_eq (mem_dirLine x v) hyv hxy]
      have hΦΛ_v : Φ '' Λ ∈ v.1 := hΦΛ ▸ dirLine_mem x v
      have hΦv_ne : Φ.mapBoundary v ≠ v := by
        intro heq
        have hΛ_pair := hpencil Λ hΛp hΛv
        have himg := hΛ_pair.image Φ
        rw [heq] at himg
        exact himg.2.1 hΦΛ_v
      have hpairΦ : (Φ.mapBoundary v, Φ '' Λ) ∈ hyperscaleTrace X := (hpencil Λ hΛp hΛv).image Φ
      by_cases hoΦΛ : o ∈ Φ '' Λ
      · exact hcase1 (Φ.mapBoundary v) (Φ '' Λ) hΦv_ne hoΦΛ hΦΛ_v hpairΦ
      · exact hcase3 (Φ.mapBoundary v) (Φ '' Λ) hΦv_ne hoΦΛ hΦΛ_v hpairΦ

/-- Lemma 33.6.18: If `X` is not Desarguesian and `F_X` is not a function, then
`F_X = {d} × (∂X \ {d})` for some `d ∈ ∂X`. -/
lemma hyperscaleFigure_of_not_isRelFun (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    (hND : ¬ IsDesarguesian X) (hnot : ¬ IsRelFun (hyperscaleFigure X)) :
    ∃ d : Boundary X, hyperscaleFigure X = {p | p.1 = d ∧ p.2 ≠ d} := by
  unfold IsRelFun at hnot
  push Not at hnot
  obtain ⟨d, h, v, hdh, hdv, hhv⟩ := hnot
  obtain ⟨p, hpencil, hfig⟩ := hyperscale_pencil_of_two_dirs hAP hhv hdh hdv
  refine ⟨d, Set.ext fun ⟨a, b⟩ => ⟨fun hab => ?_, fun ⟨ha, hb⟩ => ?_⟩⟩
  · by_cases had : a = d
    · subst had
      exact ⟨rfl, fun hba => hyperscaleFigure_irrefl (hba ▸ hab)⟩
    · exfalso
      rcases hab with ⟨L, _, hpair⟩
      exact hND (isDesarguesian_of_hyperscale_pencil_and_other hAP hSmall
        (Ne.symm had) hpair hpencil)
  · dsimp only at ha hb
    subst ha
    exact hfig b hb

/-- Lemma 33.6.19: If `(v, d), (h, d) ∈ F_X` for distinct `v, h, d`, then
`(∂X \ {d}) × {d} ⊆ F_X`. -/
lemma hyperscaleFigure_col_of_two_rows (hAP : IsAffinePlane X) {v h d : Boundary X}
    (hvh : v ≠ h) (hvd : (v, d) ∈ hyperscaleFigure X) (hhd : (h, d) ∈ hyperscaleFigure X) :
    ∀ a : Boundary X, a ≠ d → (a, d) ∈ hyperscaleFigure X := by
  rcases hvd with ⟨L, hLd, hpairL⟩
  rcases hhd with ⟨Λ, hΛd, hpairΛ⟩
  dsimp only at hLd hpairL hΛd hpairΛ
  intro a had
  by_cases hav : a = v
  · exact hav ▸ ⟨L, hLd, hpairL⟩
  · by_cases hah : a = h
    · exact hah ▸ ⟨Λ, hΛd, hpairΛ⟩
    · obtain ⟨o, hoL, _, _, _⟩ := hpairL.1.exists_two_ne
      set H := dirLine o h
      have hH_mem : H ∈ h.1 := dirLine_mem o h
      have hH : IsLine H := dirLine_isLine o h
      obtain ⟨x, hxH, hxo⟩ := hH.exists_ne o
      have hxL : x ∉ L := fun hxL => by
        have hHL : H = L := hH.eq_of_mem_two hpairL.1 (mem_dirLine o h) hxH hoL hxL hxo.symm
        have hhd_eq : h = d := Boundary.eq_of_mem_mem hH_mem (hHL ▸ hLd)
        exact hpairΛ.2.1 (hhd_eq.symm ▸ hΛd)
      set D := dirLine o a
      set V := dirLine x v
      have hD_mem : D ∈ a.1 := dirLine_mem o a
      have hV_mem : V ∈ v.1 := dirLine_mem x v
      have hD : IsLine D := dirLine_isLine o a
      have hV : IsLine V := dirLine_isLine x v
      have hnot_par_DV : ¬ IsParallel D V := fun hpar =>
        hav (Boundary.eq_of_mem_mem hD_mem
          (by rw [← hAP.direction_eq_of_mem hV_mem]; exact ⟨hD, hpar⟩))
      obtain ⟨y, hyD, hyV⟩ := (hAP.existsUnique_inter_of_not_isParallel hD hV hnot_par_DV).exists
      have hyL : y ∉ L := by
        intro hyL
        have hnot_par_DL : ¬ IsParallel D L := fun hpar =>
          had (Boundary.eq_of_mem_mem hD_mem (by
            rw [← hAP.direction_eq_of_mem hLd]; exact ⟨hD, hpar⟩))
        have hyo : y = o := (hAP.existsUnique_inter_of_not_isParallel hD hpairL.1
          hnot_par_DL).unique ⟨hyD, hyL⟩ ⟨mem_dirLine o a, hoL⟩
        have hoV : o ∈ V := hyo ▸ hyV
        have hH_eq_V : H = V :=
          hH.eq_of_mem_two hV (mem_dirLine o h) hxH hoV (mem_dirLine x v) hxo.symm
        exact hvh (Boundary.eq_of_mem_mem hV_mem (hH_eq_V ▸ hH_mem))
      obtain ⟨Φ, hΦxy, hΦL⟩ := hpairL.2.2 V hV_mem x (mem_dirLine x v) y hyV hxL hyL
      have hΦo : Φ o = o := hΦL hoL
      have hyo : y ≠ o := fun heq => hyL (heq ▸ hoL)
      have hΦH : Φ '' H = D := by
        rw [← hH.line_eq (mem_dirLine o h) hxH hxo.symm, Φ.image_line, hΦo, hΦxy,
          hD.line_eq (mem_dirLine o a) hyD hyo.symm]
      have hΦh : Φ.mapBoundary h = a :=
        Boundary.eq_of_mem_mem (hΦH ▸ Φ.image_mem_mapBoundary hH_mem) hD_mem
      have hΦL_eq : Φ '' L = L := by
        ext z; constructor
        · rintro ⟨u, hu, rfl⟩; rwa [hΦL hu]
        · intro hz; exact ⟨z, hz, hΦL hz⟩
      have hΦd : Φ.mapBoundary d = d :=
        Boundary.eq_of_mem_mem (hΦL_eq ▸ Φ.image_mem_mapBoundary hLd) hLd
      have himg := hpairΛ.image Φ
      rw [hΦh] at himg
      exact ⟨Φ '' Λ, hΦd ▸ Φ.image_mem_mapBoundary hΛd, himg⟩

theorem isDesarguesian_of_hyperscale_col_and_other {X : Type u} [Liner X]
    (hAP : IsAffinePlane X) (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    {a b d : Boundary X} (hbd : d ≠ b) (hab : (a, b) ∈ hyperscaleFigure X)
    (hcol : ∀ x : Boundary X, x ≠ d → (x, d) ∈ hyperscaleFigure X) :
    IsDesarguesian X := by
  by_cases h5 : IsLong X 5
  · by_cases had : a = d
    · subst had
      -- Pick a third direction c ≠ d, c ≠ b
      rcases hab with ⟨B₀, hB₀b, hpairB₀⟩
      dsimp only at hB₀b hpairB₀
      obtain ⟨p, q, hpq, hB₀_eq⟩ := hpairB₀.1
      dsimp only at hB₀_eq
      have hpB₀ : p ∈ B₀ := hB₀_eq.symm ▸ refl_left p q
      have hqB₀ : q ∈ B₀ := hB₀_eq.symm ▸ refl_right p q
      set D₀ := dirLine p a
      have hD₀_mem : D₀ ∈ a.1 := dirLine_mem p a
      have hD₀ : IsLine D₀ := by rcases a.2 with ⟨_, _, h⟩; exact (h ▸ hD₀_mem).1
      obtain ⟨r, hrD₀, hrp⟩ := hD₀.exists_ne p
      have hqr : q ≠ r := fun heq => by
        subst heq
        have hEq : B₀ = D₀ := hpairB₀.1.eq_of_mem_two hD₀ hpB₀ hqB₀ (mem_dirLine p a) hrD₀ hpq
        exact hbd (Boundary.eq_of_mem_mem hD₀_mem (hEq ▸ hB₀b))
      set c := hAP.direction ⟨q, r, hqr, rfl⟩
      have heq_of_mem : ∀ {e : Boundary X} {M₁ M₂ : Set X} {z : X},
          M₁ ∈ e.1 → M₂ ∈ e.1 → z ∈ M₁ → z ∈ M₂ → M₁ = M₂ := by
        intro e M₁ M₂ z hM₁ hM₂ hz₁ hz₂
        exact (Boundary.existsUnique_line e z).unique ⟨hM₁, hz₁⟩ ⟨hM₂, hz₂⟩
      have hcd : c ≠ a := fun heq => by
        have hmem : line q r ∈ a.1 := heq ▸ ⟨⟨q, r, hqr, rfl⟩, isParallel_refl (line q r)⟩
        have hEq : line q r = D₀ := heq_of_mem hmem hD₀_mem (refl_right q r) hrD₀
        have hqD₀ : q ∈ D₀ := hEq ▸ refl_left q r
        have hB₀D₀ : B₀ = D₀ := hpairB₀.1.eq_of_mem_two hD₀ hpB₀ hqB₀ (mem_dirLine p a) hqD₀ hpq
        exact hbd (Boundary.eq_of_mem_mem hD₀_mem (hB₀D₀ ▸ hB₀b))
      have hcb : c ≠ b := fun heq => by
        have hmem : line q r ∈ b.1 := heq ▸ ⟨⟨q, r, hqr, rfl⟩, isParallel_refl (line q r)⟩
        have hEq : line q r = B₀ := heq_of_mem hmem hB₀b (refl_left q r) hqB₀
        have hrB₀ : r ∈ B₀ := hEq ▸ refl_right q r
        have hB₀D₀ : B₀ = D₀ :=
          hpairB₀.1.eq_of_mem_two hD₀ hpB₀ hrB₀ (mem_dirLine p a) hrD₀ hrp.symm
        exact hbd (Boundary.eq_of_mem_mem hD₀_mem (hB₀D₀ ▸ hB₀b))
      -- Use a (c, d)-hyperscale to move b to a distinct direction b' ≠ b while fixing d
      rcases hcol c hcd with ⟨Λ, hΛd, hpairΛ⟩
      dsimp only at hΛd hpairΛ
      obtain ⟨o, hoΛ, _, _, _⟩ := hpairΛ.1.exists_two_ne
      set B := dirLine o b
      have hB_mem : B ∈ b.1 := dirLine_mem o b
      have hB : IsLine B := by rcases b.2 with ⟨_, _, h⟩; exact (h ▸ hB_mem).1
      obtain ⟨x, hxB, hxo⟩ := hB.exists_ne o
      have hxΛ : x ∉ Λ := fun hxΛ => by
        have hEq : B = Λ := hB.eq_of_mem_two hpairΛ.1 (mem_dirLine o b) hxB hoΛ hxΛ hxo.symm
        exact hbd (Boundary.eq_of_mem_mem hΛd (hEq ▸ hB_mem))
      set C := dirLine x c
      have hC_mem : C ∈ c.1 := dirLine_mem x c
      have hC : IsLine C := by rcases c.2 with ⟨_, _, h⟩; exact (h ▸ hC_mem).1
      have hnot_par_CΛ : ¬ IsParallel C Λ := fun hpar =>
        hcd (Boundary.eq_of_mem_mem hC_mem
          (by rw [← hAP.direction_eq_of_mem hΛd]; exact ⟨hC, hpar⟩))
      obtain ⟨s, hsC, hsΛ⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hC hpairΛ.1 hnot_par_CΛ).exists
      have hxs : x ≠ s := fun heq => hxΛ (heq ▸ hsΛ)
      have hC3 : 3 ≤ #(C : Set X) := le_trans (by norm_num) (h5 C hC)
      have hC2 : (2 : Cardinal.{u}) < #(C : Set X) :=
        lt_of_lt_of_le (by norm_num) (h5 C hC)
      obtain ⟨y, hyC, hyx, hys⟩ := exists_third_ne_of_two_lt_mk hC2 x s
      have hyΛ : y ∉ Λ := fun hyΛ => by
        have hEq : C = Λ := hC.eq_of_mem_two hpairΛ.1 hyC hsC hyΛ hsΛ hys
        exact hxΛ (hEq ▸ mem_dirLine x c)
      obtain ⟨Φ, hΦxy, hΦΛ⟩ := hpairΛ.2.2 C hC_mem x (mem_dirLine x c) y hyC hxΛ hyΛ
      have hΦo : Φ o = o := hΦΛ hoΛ
      have hΦd : Φ.mapBoundary a = a := by
        have hΦΛ_eq : Φ '' Λ = Λ := by
          obtain ⟨u, huΛ, huo⟩ := hpairΛ.1.exists_ne o
          calc Φ '' Λ = Φ '' line o u := by rw [hpairΛ.1.line_eq hoΛ huΛ huo.symm]
            _ = line (Φ o) (Φ u) := Φ.image_line o u
            _ = line o u := by rw [hΦo, hΦΛ huΛ]
            _ = Λ := hpairΛ.1.line_eq hoΛ huΛ huo.symm
        exact Boundary.eq_of_mem_mem (hΦΛ_eq ▸ Φ.image_mem_mapBoundary hΛd) hΛd
      have hΦb_ne : Φ.mapBoundary b ≠ b := fun heq => by
        have hΦB_mem : Φ '' B ∈ b.1 := heq ▸ Φ.image_mem_mapBoundary hB_mem
        have hΦB_eq : Φ '' B = B :=
          heq_of_mem hΦB_mem hB_mem ⟨o, mem_dirLine o b, hΦo⟩ (mem_dirLine o b)
        have hyB : y ∈ B := hΦB_eq ▸ ⟨x, hxB, hΦxy⟩
        have hCB : C = B := hC.eq_of_mem_two hB (mem_dirLine x c) hyC hxB hyB hyx.symm
        exact hcb (Boundary.eq_of_mem_mem hC_mem (hCB ▸ hB_mem))
      have hdb' : (a, Φ.mapBoundary b) ∈ hyperscaleFigure X := by
        have himg := hpairB₀.image Φ
        exact ⟨Φ '' B₀, Φ.image_mem_mapBoundary hB₀b, hΦd ▸ himg⟩
      obtain ⟨p₀, hpencil⟩ := hyperscale_pencil_of_two_dirs hAP hΦb_ne.symm ⟨B₀, hB₀b, hpairB₀⟩ hdb'
      rcases hcol b hbd.symm with ⟨M, _, hpairM⟩
      exact isDesarguesian_of_hyperscale_pencil_and_other hAP hSmall hbd hpairM hpencil.1
    · obtain ⟨p₀, hpencil⟩ := hyperscale_pencil_of_two_dirs hAP hbd (hcol a had) hab
      rcases hcol b hbd.symm with ⟨M, _, hpairM⟩
      have hab_ne : a ≠ b := fun heq => hyperscaleFigure_irrefl (heq ▸ hab)
      exact isDesarguesian_of_hyperscale_pencil_and_other hAP hSmall hab_ne hpairM hpencil.1
  · exact hSmall h5

/-- Lemma 33.6.20: If `X` is not Desarguesian and `F_X⁻¹` is not a function, then
`F_X = (∂X \ {d}) × {d}` for some `d ∈ ∂X`. -/
lemma hyperscaleFigure_of_not_inv_isRelFun (hAP : IsAffinePlane X)
    (hSmall : ¬ IsLong X 5 → IsDesarguesian X)
    (hND : ¬ IsDesarguesian X)
    (hnot : ¬ IsRelFun (relInv (hyperscaleFigure X))) :
    ∃ d : Boundary X, hyperscaleFigure X = {p | p.1 ≠ d ∧ p.2 = d} := by
  unfold IsRelFun relInv at hnot
  push Not at hnot
  obtain ⟨d, v, h, hvd, hhd, hvh⟩ := hnot
  have hcol := hyperscaleFigure_col_of_two_rows hAP hvh hvd hhd
  refine ⟨d, Set.ext fun ⟨a, b⟩ => ⟨fun hab => ?_, fun ⟨ha, hb⟩ => ?_⟩⟩
  · by_cases hbd : b = d
    · subst hbd
      exact ⟨fun had => hyperscaleFigure_irrefl (had ▸ hab), rfl⟩
    · exfalso
      exact hND (isDesarguesian_of_hyperscale_col_and_other hAP hSmall (Ne.symm hbd) hab hcol)
  · dsimp only at ha hb
    subst hb
    exact hcol a ha

/-- Lemma 33.6.21: If `F_X⁻¹` is a function (i.e., `F_X` is injective) and `(d, L), (d', L') ∈ T_X`
with `L' ∈ d`, then `L ∈ d'`. -/
lemma mem_dir_of_injective_hyperscaleFigure (hAP : IsAffinePlane X)
    (hinj : IsRelFun (relInv (hyperscaleFigure X)))
    {d d' : Boundary X} {L L' : Set X}
    (h1 : (d, L) ∈ hyperscaleTrace X) (h2 : (d', L') ∈ hyperscaleTrace X)
    (hL'd : L' ∈ d.1) : L ∈ d'.1 := by
  by_contra hnot
  have hnot_par_LL' : ¬ IsParallel L L' := fun hpar =>
    h1.2.1 (by rw [← hAP.direction_eq_of_mem hL'd]; exact ⟨h1.1, hpar⟩)
  obtain ⟨o, hoL, hoL'⟩ := (hAP.existsUnique_inter_of_not_isParallel h1.1 h2.1 hnot_par_LL').exists
  set D' := dirLine o d'
  have hD'_mem : D' ∈ d'.1 := dirLine_mem o d'
  have hD' : IsLine D' := dirLine_isLine o d'
  obtain ⟨x, hxD', hxo⟩ := hD'.exists_ne o
  have hxL : x ∉ L := fun hxL => by
    have hEq : D' = L := hD'.eq_of_mem_two h1.1 (mem_dirLine o d') hxD' hoL hxL hxo.symm
    exact hnot (hEq ▸ hD'_mem)
  set D := dirLine x d
  have hD_mem : D ∈ d.1 := dirLine_mem x d
  have hD : IsLine D := dirLine_isLine x d
  have hnot_par_DL : ¬ IsParallel D L := fun hpar =>
    h1.2.1 (by rw [← hAP.direction_eq_of_mem hD_mem]; exact ⟨h1.1, isParallel_symm hpar⟩)
  obtain ⟨p, hpD, hpL⟩ := (hAP.existsUnique_inter_of_not_isParallel hD h1.1 hnot_par_DL).exists
  have hxp : x ≠ p := fun heq => hxL (heq ▸ hpL)
  have hD_eq : D = line x p := (hD.line_eq (mem_dirLine x d) hpD hxp).symm
  obtain ⟨y, hyD, hyx, hyp⟩ := exists_third_point_of_three_le_mk
    (by rw [← hD_eq]; exact hAP.isLong_three D hD)
  have hyL : y ∉ L := fun hyL =>
    hyp ((hAP.existsUnique_inter_of_not_isParallel hD h1.1 hnot_par_DL).unique
      ⟨hD_eq.symm ▸ hyD, hyL⟩ ⟨hpD, hpL⟩)
  obtain ⟨Φ, hΦxy, hΦL⟩ := h1.2.2 D hD_mem x (mem_dirLine x d) y (hD_eq.symm ▸ hyD) hxL hyL
  have hΦo : Φ o = o := hΦL hoL
  have hΦp : Φ p = p := hΦL hpL
  have hΦD : Φ '' D = D := by
    rw [hD_eq, Φ.image_line, hΦxy, hΦp, hD.line_eq (hD_eq.symm ▸ hyD) hpD hyp]
    exact hD_eq
  have hΦL' : Φ '' L' = L' := by
    have hpar : IsParallel L' D :=
      (hAP.direction_eq_iff h2.1 hD).mp
        ((hAP.direction_eq_of_mem hL'd).trans (hAP.direction_eq_of_mem hD_mem).symm)
    have hpar' : IsParallel (Φ '' L') L' :=
      hAP.isParallel_trans ((Φ.isLine_image_iff L').mpr h2.1) hD h2.1
        (hΦD ▸ Φ.isParallel_image hpar) (isParallel_symm hpar)
    exact (isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine ((Φ.isLine_image_iff L').mpr h2.1)) (isFlat_of_isLine h2.1)
      ⟨o, ⟨o, hoL', hΦo⟩, hoL'⟩).mp hpar'
  have hΦd'_ne : Φ.mapBoundary d' ≠ d' := by
    intro heq
    have hΦD' : Φ '' D' = D' := by
      have hmem : Φ '' D' ∈ d'.1 := heq ▸ Φ.image_mem_mapBoundary hD'_mem
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Φ.isLine_image_iff D').mpr hD')) (isFlat_of_isLine hD')
        ⟨o, ⟨o, mem_dirLine o d', hΦo⟩, mem_dirLine o d'⟩).mp
        ((hAP.direction_eq_iff ((Φ.isLine_image_iff D').mpr hD') hD').mp
          ((hAP.direction_eq_of_mem hmem).trans (hAP.direction_eq_of_mem hD'_mem).symm))
    have hyD' : y ∈ D' := hΦD' ▸ ⟨x, hxD', hΦxy⟩
    have hD_eq_D' : D = D' :=
      hD.eq_of_mem_two hD' (mem_dirLine x d) (hD_eq.symm ▸ hyD) hxD' hyD' hyx.symm
    have hdd' : d = d' := Boundary.eq_of_mem_mem hD_mem (hD_eq_D' ▸ hD'_mem)
    exact h2.2.1 (hdd' ▸ hL'd)
  have himg := h2.image Φ
  rw [hΦL'] at himg
  have hmem1 : (d', d) ∈ hyperscaleFigure X := ⟨L', hL'd, h2⟩
  have hmem2 : (Φ.mapBoundary d', d) ∈ hyperscaleFigure X := ⟨L', hL'd, himg⟩
  exact hΦd'_ne (hinj d (Φ.mapBoundary d') d' hmem2 hmem1)

/-- Lemma 33.6.22: If `F_X` is an injective function and `(v, h), (v', h') ∈ F_X` share an
element (`v = v' ∨ v = h' ∨ h = v' ∨ h = h'`), then `{v, h} = {v', h'}`. -/
lemma pair_eq_of_injective_hyperscaleFigure (hAP : IsAffinePlane X)
    (hfun : IsRelFun (hyperscaleFigure X)) (hinj : IsRelFun (relInv (hyperscaleFigure X)))
    {v h v' h' : Boundary X}
    (h1 : (v, h) ∈ hyperscaleFigure X) (h2 : (v', h') ∈ hyperscaleFigure X)
    (hshare : v = v' ∨ v = h' ∨ h = v' ∨ h = h') :
    (v = v' ∧ h = h') ∨ (v = h' ∧ h = v') := by
  rcases hshare with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨rfl, hfun v h h' h1 h2⟩
  · rcases h1 with ⟨H, hHh, hpairH⟩
    rcases h2 with ⟨H', hH'v, hpairH'⟩
    have hHv' : H ∈ v'.1 :=
      mem_dir_of_injective_hyperscaleFigure hAP hinj hpairH hpairH' hH'v
    exact Or.inr ⟨rfl, Boundary.eq_of_mem_mem hHh hHv'⟩
  · rcases h1 with ⟨H, hHv', hpairH⟩
    rcases h2 with ⟨H', hH'h', hpairH'⟩
    have hH'v : H' ∈ v.1 :=
      mem_dir_of_injective_hyperscaleFigure hAP hinj hpairH' hpairH hHv'
    exact Or.inr ⟨(Boundary.eq_of_mem_mem hH'h' hH'v).symm, rfl⟩
  · exact Or.inl ⟨hinj h v v' h1 h2, rfl⟩

/-- Lemma 33.6.23: If `F_X` is an injective function with `dom[F_X] = rng[F_X]`, then `F_X` is
an involution. -/
lemma isRelInvolution_of_injective_dom_eq_rng (hAP : IsAffinePlane X)
    (hfun : IsRelFun (hyperscaleFigure X)) (hinj : IsRelFun (relInv (hyperscaleFigure X)))
    (heq : Prod.fst '' hyperscaleFigure X = Prod.snd '' hyperscaleFigure X) :
    IsRelInvolution (hyperscaleFigure X) := by
  refine ⟨hfun, fun d d' => ?_⟩
  have hsymm : ∀ a b, (a, b) ∈ hyperscaleFigure X → (b, a) ∈ hyperscaleFigure X := by
    intro a b hab
    have hb_dom : b ∈ Prod.fst '' hyperscaleFigure X := heq.symm ▸ ⟨(a, b), hab, rfl⟩
    rcases hb_dom with ⟨⟨_, c⟩, hbc, rfl⟩
    rcases pair_eq_of_injective_hyperscaleFigure hAP hfun hinj hab hbc
      (Or.inr (Or.inr (Or.inl rfl)))
      with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (hyperscaleFigure_irrefl (h1 ▸ hab)).elim
    · simp only; rw [‹a = c›]; exact hbc
  exact ⟨hsymm d d', hsymm d' d⟩

/-- Lemma 33.6.24: If `(v, h), (v', h') ∈ F_X` with `{v, h} ∩ {v', h'} = ∅`, then
`dom[F_X] = Set.univ = rng[F_X]` and there exists `p ∈ X` such that
`dom[T_X ∩ (∂X × linePencil p)] = Set.univ` and `rng[T_X ∩ (∂X × linePencil p)] = linePencil p`. -/
lemma full_dom_rng_of_injective_gt_two (hAP : IsAffinePlane X)
    {v h v' h' : Boundary X}
    (h1 : (v, h) ∈ hyperscaleFigure X) (h2 : (v', h') ∈ hyperscaleFigure X)
    (hdisj : v ≠ v' ∧ v ≠ h' ∧ h ≠ v' ∧ h ≠ h') :
    ∃ p : X, (∀ d : Boundary X, ∃ L ∈ linePencil p, (d, L) ∈ hyperscaleTrace X) ∧
      (∀ L ∈ linePencil p, ∃ d : Boundary X, (d, L) ∈ hyperscaleTrace X) ∧
      Prod.fst '' hyperscaleFigure X = Set.univ ∧
      Prod.snd '' hyperscaleFigure X = Set.univ := by
  rcases h1 with ⟨H, hHh, hpairH⟩
  rcases h2 with ⟨H', hH'h', hpairH'⟩
  have hnot_par : ¬ IsParallel H H' := fun hpar =>
    hdisj.2.2.2 (Boundary.eq_of_mem_mem hHh
      ((Boundary.parallelClass_eq h' hH'h') ▸ (⟨hpairH.1, hpar⟩ : H ∈ parallelClass H')))
  obtain ⟨p, hpH, hpH'⟩ := (hAP.existsUnique_inter_of_not_isParallel hpairH.1 hpairH'.1
    hnot_par).exists
  have hdom : ∀ d : Boundary X, ∃ L ∈ linePencil p, (d, L) ∈ hyperscaleTrace X := by
    intro d
    by_cases hdv : d = v
    · exact ⟨H, ⟨hpairH.1, hpH⟩, hdv ▸ hpairH⟩
    · by_cases hdv' : d = v'
      · exact ⟨H', ⟨hpairH'.1, hpH'⟩, hdv' ▸ hpairH'⟩
      · have hstep : ∀ (a b a' b' : Boundary X) (Ha Ha' : Set X),
            Ha ∈ b.1 → p ∈ Ha → (a, Ha) ∈ hyperscaleTrace X →
            Ha' ∈ b'.1 → p ∈ Ha' → (a', Ha') ∈ hyperscaleTrace X →
            a ≠ a' → a ≠ b' → b ≠ a' → b ≠ b' →
            d ≠ a → d ≠ a' → d ≠ b →
            ∃ L ∈ linePencil p, (d, L) ∈ hyperscaleTrace X := by
          intro a b a' b' Ha Ha' hHab hpHa hpa hHa'b' hpHa' hpa' haa' hab' hba' hbb' hda hda' hdb
          set Da' := dirLine p a'
          have hDa'_mem : Da' ∈ a'.1 := dirLine_mem p a'
          have hDa' : IsLine Da' := dirLine_isLine p a'
          obtain ⟨x, hxDa', hxp⟩ := hDa'.exists_ne p
          have hxHa : x ∉ Ha := fun hxHa => by
            have hEq : Da' = Ha :=
              hDa'.eq_of_mem_two hpa.1 (mem_dirLine p a') hxDa' hpHa hxHa hxp.symm
            exact hba' (Boundary.eq_of_mem_mem hHab (hEq ▸ hDa'_mem))
          set Da := dirLine x a
          set Dd := dirLine p d
          have hnot_par_ad : ¬ IsParallel Da Dd := fun hpar =>
            hda (Boundary.eq_of_mem_mem (dirLine_mem p d) (by
              rw [← hAP.direction_eq_of_mem (dirLine_mem x a)]
              exact ⟨dirLine_isLine p d, isParallel_symm hpar⟩))
          obtain ⟨y, hyDa, hyDd⟩ := (hAP.existsUnique_inter_of_not_isParallel
            (dirLine_isLine x a) (dirLine_isLine p d) hnot_par_ad).exists
          have hyHa : y ∉ Ha := by
            intro hyHa
            have hyp : y = p :=
              (hAP.existsUnique_inter_of_not_isParallel (dirLine_isLine p d) hpa.1
                (fun hpar => hdb (Boundary.eq_of_mem_mem (dirLine_mem p d) (by
                  rw [← hAP.direction_eq_of_mem hHab]; exact ⟨dirLine_isLine p d, hpar⟩)))).unique
                ⟨hyDd, hyHa⟩ ⟨mem_dirLine p d, hpHa⟩
            have hpDa : p ∈ Da := hyp ▸ hyDa
            have hDa_eq : Da = Da' :=
              (dirLine_isLine x a).eq_of_mem_two hDa' (mem_dirLine x a) hpDa hxDa'
                (mem_dirLine p a') hxp
            have hDa_mem : Da ∈ a.1 := dirLine_mem x a
            have hDa_mem' : Da ∈ a'.1 := hDa_eq ▸ hDa'_mem
            exact haa' (Boundary.eq_of_mem_mem hDa_mem hDa_mem')
          obtain ⟨Φ, hΦxy, hΦHa⟩ := hpa.2.2 Da (dirLine_mem x a) x (mem_dirLine x a) y hyDa
            hxHa hyHa
          have hΦp : Φ p = p := hΦHa hpHa
          have hyp : y ≠ p := fun heq => hyHa (heq ▸ hpHa)
          have hΦDa' : Φ '' Da' = Dd := by
            rw [← hDa'.line_eq (mem_dirLine p a') hxDa' hxp.symm, Φ.image_line, hΦp, hΦxy,
              (dirLine_isLine p d).line_eq (mem_dirLine p d) hyDd hyp.symm]
          have hDd_mem : Dd ∈ d.1 := dirLine_mem p d
          have hDd_mem' : Dd ∈ (Φ.mapBoundary a').1 := hΦDa' ▸ Φ.image_mem_mapBoundary hDa'_mem
          have hΦa' : Φ.mapBoundary a' = d := Boundary.eq_of_mem_mem hDd_mem' hDd_mem
          have himg := hpa'.image Φ
          rw [hΦa'] at himg
          exact ⟨Φ '' Ha', ⟨himg.1, ⟨p, hpHa', hΦp⟩⟩, himg⟩
        by_cases hdh : d ≠ h
        · exact hstep v h v' h' H H' hHh hpH hpairH hH'h' hpH' hpairH'
            hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 hdv hdv' hdh
        · push Not at hdh
          have hdh' : d ≠ h' := hdh ▸ hdisj.2.2.2
          exact hstep v' h' v h H' H hH'h' hpH' hpairH' hHh hpH hpairH
            hdisj.1.symm hdisj.2.2.1.symm hdisj.2.1.symm hdisj.2.2.2.symm hdv' hdv hdh'
  have hrng : ∀ L ∈ linePencil p, ∃ d : Boundary X, (d, L) ∈ hyperscaleTrace X := by
    intro L hLp
    by_cases hLH : L = H
    · exact ⟨v, hLH ▸ hpairH⟩
    · by_cases hLH' : L = H'
      · exact ⟨v', hLH' ▸ hpairH'⟩
      · have hstep : ∀ (a b a' b' : Boundary X) (Ha Ha' : Set X),
            Ha ∈ b.1 → p ∈ Ha → (a, Ha) ∈ hyperscaleTrace X →
            Ha' ∈ b'.1 → p ∈ Ha' → (a', Ha') ∈ hyperscaleTrace X →
            a ≠ a' → a ≠ b' → b ≠ a' → b ≠ b' →
            L ∉ b.1 → L ∉ a.1 →
            ∃ d : Boundary X, (d, L) ∈ hyperscaleTrace X := by
          intro a b a' b' Ha Ha' hHab hpHa hpa hHa'b' hpHa' hpa' haa' hab' hba' hbb' hLb hLa
          obtain ⟨x, hxHa', hxp⟩ := hpa'.1.exists_ne p
          have hxHa : x ∉ Ha := fun hxHa => by
            have hEq : Ha' = Ha :=
              hpa'.1.eq_of_mem_two hpa.1 hpHa' hxHa' hpHa hxHa hxp.symm
            exact hbb' (Boundary.eq_of_mem_mem hHab (hEq ▸ hHa'b'))
          set Da := dirLine x a
          have hnot_par_DaL : ¬ IsParallel Da L := fun hpar =>
            hLa (by rw [← hAP.direction_eq_of_mem (dirLine_mem x a)]; exact ⟨hLp.1,
              isParallel_symm hpar⟩)
          obtain ⟨y, hyDa, hyL⟩ := (hAP.existsUnique_inter_of_not_isParallel
            (dirLine_isLine x a) hLp.1 hnot_par_DaL).exists
          have hyHa : y ∉ Ha := by
            intro hyHa
            have hyp : y = p :=
              (hAP.existsUnique_inter_of_not_isParallel hLp.1 hpa.1
                (fun hpar => hLb (by rw [← hAP.direction_eq_of_mem hHab]; exact ⟨hLp.1,
                  hpar⟩))).unique
                ⟨hyL, hyHa⟩ ⟨hLp.2, hpHa⟩
            have hpDa : p ∈ Da := hyp ▸ hyDa
            have hDa_eq : Da = Ha' :=
              (dirLine_isLine x a).eq_of_mem_two hpa'.1 (mem_dirLine x a) hpDa hxHa' hpHa' hxp
            have hDa_mem : Da ∈ a.1 := dirLine_mem x a
            have hDa_mem' : Da ∈ b'.1 := hDa_eq ▸ hHa'b'
            exact hab' (Boundary.eq_of_mem_mem hDa_mem hDa_mem')
          obtain ⟨Ψ, hΨxy, hΨHa⟩ := hpa.2.2 Da (dirLine_mem x a) x (mem_dirLine x a) y hyDa
            hxHa hyHa
          have hΨp : Ψ p = p := hΨHa hpHa
          have hyp : y ≠ p := fun heq => hyHa (heq ▸ hpHa)
          have hΨHa' : Ψ '' Ha' = L := by
            have hHa'_eq : Ha' = line p x := (hpa'.1.line_eq hpHa' hxHa' hxp.symm).symm
            rw [hHa'_eq, Ψ.image_line, hΨp, hΨxy, hLp.1.line_eq hLp.2 hyL hyp.symm]
          have himg := hpa'.image Ψ
          rw [hΨHa'] at himg
          exact ⟨Ψ.mapBoundary a', himg⟩
        have hLb : L ∉ h.1 := fun hm =>
          hLH ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLp.1)
            (isFlat_of_isLine hpairH.1)
            ⟨p, hLp.2, hpH⟩).mp ((hAP.direction_eq_iff hLp.1 hpairH.1).mp
            ((hAP.direction_eq_of_mem hm).trans (hAP.direction_eq_of_mem hHh).symm)))
        have hLb' : L ∉ h'.1 := fun hm =>
          hLH' ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLp.1)
            (isFlat_of_isLine hpairH'.1)
            ⟨p, hLp.2, hpH'⟩).mp ((hAP.direction_eq_iff hLp.1 hpairH'.1).mp
            ((hAP.direction_eq_of_mem hm).trans (hAP.direction_eq_of_mem hH'h').symm)))
        by_cases hLv : L ∉ v.1
        · exact hstep v h v' h' H H' hHh hpH hpairH hH'h' hpH' hpairH'
            hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2 hLb hLv
        · push Not at hLv
          have hLv' : L ∉ v'.1 := fun hm => hdisj.1 (Boundary.eq_of_mem_mem hLv hm)
          exact hstep v' h' v h H' H hH'h' hpH' hpairH' hHh hpH hpairH
            hdisj.1.symm hdisj.2.2.1.symm hdisj.2.1.symm hdisj.2.2.2.symm hLb' hLv'
  refine ⟨p, hdom, hrng, ?_, ?_⟩
  · ext d
    simp only [Set.mem_univ, iff_true]
    obtain ⟨L, hLp, hpair⟩ := hdom d
    exact ⟨(d, hAP.direction hLp.1), ⟨L, hAP.mem_direction_self hLp.1, hpair⟩, rfl⟩
  · ext d
    simp only [Set.mem_univ, iff_true]
    obtain ⟨L, hLd, hpL⟩ := (d.isSpread.2 p).exists
    obtain ⟨a, hpair⟩ := hrng L ⟨d.isSpread.1 L hLd, hpL⟩
    exact ⟨(a, d), ⟨L, hLd, hpair⟩, rfl⟩

/-- Lemma 33.6.25: If `X` is a Desarguesian affine plane, then
`T_X = {(d, L) | IsLine L ∧ L ∉ d}` and `F_X = {(v, h) | v ≠ h}`. -/
lemma hyperscaleTrace_and_figure_of_isDesarguesian (hAP : IsAffinePlane X)
    (hDes : IsDesarguesian X) :
    hyperscaleTrace X = {p | IsLine p.2 ∧ p.2 ∉ p.1.1} ∧
    hyperscaleFigure X = {p | p.1 ≠ p.2} := by
  have hT : hyperscaleTrace X = {p | IsLine p.2 ∧ p.2 ∉ p.1.1} := by
    ext ⟨h, V⟩
    refine ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun ⟨hV, hVh⟩ => ?_⟩
    have hvh : h ≠ hAP.direction hV := fun heq => hVh (heq ▸ hAP.mem_direction_self hV)
    obtain ⟨B, hBh, hBV⟩ := IsAffinePlane.exists_base_with_directions hvh
    -- Shift B so that line B.o B.w = V using IsTranslationLiner
    have hTr : IsTranslationLiner X :=
      (isThalesian_iff_isTranslationLiner hAP.isLong_three hAP.isAffine hAP.isRegular).mp
        (isThalesian_of_isDesarguesian_isProclus hDes hAP.isProclus)
    have hM := ((B.isDesarguesian_ternar_tfae hAP).out 1 6).mp hDes
    have hHS : B.IsHorizScale :=
      ((B.isHorizScale_tfae hAP).out 3 1).mp (And.intro hM.1 hM.2.2.2)
    have hpair0 : (h, line B.o B.w) ∈ hyperscaleTrace X := by
      have hp := (B.isHorizScale_iff_mem_hyperscaleTrace hAP).mp hHS
      rwa [hAP.direction_eq_of_mem hBh] at hp
    obtain ⟨p, hpV, _, _, _⟩ := hV.exists_two_ne
    obtain ⟨T, hT, hTop⟩ := hTr B.o p
    have hTV : T '' line B.o B.w = V := by
      have hpar1 : IsParallel (T '' line B.o B.w) (line B.o B.w) := hT.1 _ B.isLine_vertAxis
      have hpar2 : IsParallel (line B.o B.w) V := hBV.2
      have hpar3 : IsParallel (T '' line B.o B.w) V :=
        hAP.isParallel_trans ((T.isLine_image_iff _).mpr B.isLine_vertAxis)
          B.isLine_vertAxis hV hpar1 hpar2
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((T.isLine_image_iff _).mpr B.isLine_vertAxis))
        (isFlat_of_isLine hV) ⟨p, ⟨B.o, refl_left _ _, hTop⟩, hpV⟩).mp hpar3
    have himg := hpair0.image T
    rw [hT.mapBoundary_eq hAP h, hTV] at himg
    exact himg
  refine ⟨hT, ?_⟩
  ext ⟨v, h⟩
  constructor
  · rintro ⟨L, hLh, hpair⟩ heq
    exact hpair.2.1 (heq ▸ hLh)
  · intro hne
    obtain ⟨L, hLh, _⟩ := (h.isSpread.2 h.nonempty_carrier.some).exists
    have hLv : L ∉ v.1 := fun hm => hne (Boundary.eq_of_mem_mem hm hLh)
    exact ⟨L, hLh, by rw [hT]; exact ⟨h.isSpread.1 L hLh, hLv⟩⟩

/-- Lemma 33.6.27: Let `H, V ∈ linePencil o` be distinct lines with `(H_‖, V) ∈ T_X`.
If `Φ` is an automorphism with `H ⊆ fixSet Φ`, `Φ '' V = V`, and `(A_‖, Φ '' A) ∈ T_X` for
some `A ∈ linePencil o \ {H, V}`, then `(B_‖, Φ '' B) ∈ T_X` for all
`B ∈ linePencil o \ {H, V}`. -/
lemma hyperscale_image_pencil_of_one (hAP : IsAffinePlane X) {o : X} {H V A : Set X}
    (hHp : H ∈ linePencil o) (hVp : V ∈ linePencil o) (hHV : H ≠ V)
    (hH_V : (hAP.direction hHp.1, V) ∈ hyperscaleTrace X)
    (Φ : LinerEquiv X X) (hΦH : H ⊆ fixSet Φ) (hΦV : Φ '' V = V)
    (hAp : A ∈ linePencil o) (hAH : A ≠ H) (hAV : A ≠ V)
    (hA_pair : (hAP.direction hAp.1, Φ '' A) ∈ hyperscaleTrace X) :
    ∀ (B : Set X) (hBp : B ∈ linePencil o), B ≠ H → B ≠ V →
      (hAP.direction hBp.1, Φ '' B) ∈ hyperscaleTrace X := by
  intro B hBp hBH hBV
  by_cases hBA : B = A
  · subst hBA; exact hA_pair
  · obtain ⟨a, haA, hao⟩ := hAp.1.exists_ne o
    have haH : a ∉ H := fun haH =>
      hAH (hAp.1.eq_of_mem_two hHp.1 hAp.2 haA hHp.2 haH hao.symm)
    have haV : a ∉ V := fun haV =>
      hAV (hAp.1.eq_of_mem_two hVp.1 hAp.2 haA hVp.2 haV hao.symm)
    set Ha := parallelThrough hAP hHp.1 a
    have hHa_spec := parallelThrough_spec hAP hHp.1 a
    have hnot_par_HaB : ¬ IsParallel Ha B := fun hpar =>
      hBH ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hBp.1) (isFlat_of_isLine hHp.1)
        ⟨o, hBp.2, hHp.2⟩).mp (hAP.isParallel_trans hBp.1 hHa_spec.1 hHp.1
          (isParallel_symm hpar) hHa_spec.2.2))
    obtain ⟨b, hbHa, hbB⟩ := (hAP.existsUnique_inter_of_not_isParallel hHa_spec.1 hBp.1
      hnot_par_HaB).exists
    have hbV : b ∉ V := by
      intro hbV
      have hbo : b = o :=
        (hAP.existsUnique_inter_of_not_isParallel hBp.1 hVp.1
          (fun hpar => hBV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hBp.1)
            (isFlat_of_isLine hVp.1) ⟨o, hBp.2, hVp.2⟩).mp hpar))).unique
          ⟨hbB, hbV⟩ ⟨hBp.2, hVp.2⟩
      have hoHa : o ∈ Ha := hbo ▸ hbHa
      have hHa_eq_H : Ha = H :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hHa_spec.1) (isFlat_of_isLine hHp.1)
          ⟨o, hoHa, hHp.2⟩).mp hHa_spec.2.2
      exact haH (hHa_eq_H ▸ hHa_spec.2.1)
    have hΦo : Φ o = o := hΦH hHp.2
    have hΦ_vert : ∀ x : X, Φ '' parallelThrough hAP hVp.1 x = parallelThrough hAP hVp.1 x := by
      intro x
      set Vx := parallelThrough hAP hVp.1 x
      have hVx_spec := parallelThrough_spec hAP hVp.1 x
      have hnot_par : ¬ IsParallel Vx H := fun hpar =>
        hHV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hHp.1) (isFlat_of_isLine hVp.1)
          ⟨o, hHp.2, hVp.2⟩).mp (isParallel_symm (hAP.isParallel_trans hVp.1 hVx_spec.1 hHp.1
            (isParallel_symm hVx_spec.2.2) hpar)))
      obtain ⟨α, hαVx, hαH⟩ := (hAP.existsUnique_inter_of_not_isParallel hVx_spec.1 hHp.1
        hnot_par).exists
      have hpar1 : IsParallel (Φ '' Vx) V := hΦV ▸ Φ.isParallel_image hVx_spec.2.2
      have hpar2 : IsParallel (Φ '' Vx) Vx :=
        hAP.isParallel_trans ((Φ.isLine_image_iff Vx).mpr hVx_spec.1) hVp.1 hVx_spec.1
          hpar1 (isParallel_symm hVx_spec.2.2)
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Φ.isLine_image_iff Vx).mpr hVx_spec.1)) (isFlat_of_isLine hVx_spec.1)
        ⟨α, ⟨α, hαVx, hΦH hαH⟩, hαVx⟩).mp hpar2
    have hΦa_mem : Φ a ∈ parallelThrough hAP hVp.1 a :=
      hΦ_vert a ▸ ⟨a, (parallelThrough_spec hAP hVp.1 a).2.1, rfl⟩
    have hΦb_mem : Φ b ∈ parallelThrough hAP hVp.1 b :=
      hΦ_vert b ▸ ⟨b, (parallelThrough_spec hAP hVp.1 b).2.1, rfl⟩
    have hΦH_eq : Φ '' H = H := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; rwa [hΦH hu]
      · intro hz; exact ⟨z, hz, hΦH hz⟩
    obtain ⟨Ψ, hΨab, hΨV⟩ := hH_V.2.2 Ha ⟨hHa_spec.1, hHa_spec.2.2⟩
      a hHa_spec.2.1 b hbHa haV hbV
    have hΨo : Ψ o = o := hΨV hVp.2
    have hΨV_eq : Ψ '' V = V := by
      ext z; constructor
      · rintro ⟨u, hu, rfl⟩; rwa [hΨV hu]
      · intro hz; exact ⟨z, hz, hΨV hz⟩
    have hΨ_Va : Ψ '' parallelThrough hAP hVp.1 a = parallelThrough hAP hVp.1 b := by
      have hpar1 : IsParallel (Ψ '' parallelThrough hAP hVp.1 a) V := by
        have h := Ψ.isParallel_image (parallelThrough_spec hAP hVp.1 a).2.2
        rw [hΨV_eq] at h
        exact h
      have hpar2 : IsParallel (Ψ '' parallelThrough hAP hVp.1 a) (parallelThrough hAP hVp.1 b) :=
        hAP.isParallel_trans ((Ψ.isLine_image_iff _).mpr (parallelThrough_spec hAP hVp.1 a).1)
          hVp.1 (parallelThrough_spec hAP hVp.1 b).1 hpar1
          (isParallel_symm (parallelThrough_spec hAP hVp.1 b).2.2)
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Ψ.isLine_image_iff _).mpr (parallelThrough_spec hAP hVp.1 a).1))
        (isFlat_of_isLine (parallelThrough_spec hAP hVp.1 b).1)
        ⟨b, ⟨a, (parallelThrough_spec hAP hVp.1 a).2.1, hΨab⟩,
          (parallelThrough_spec hAP hVp.1 b).2.1⟩).mp hpar2
    have hΨ_H : Ψ '' H = H := by
      have hpar1 : IsParallel (Ψ '' Ha) (Ψ '' H) := Ψ.isParallel_image hHa_spec.2.2
      -- Actually Ha = line a b (or a = b), and Ψ a = b ∈ Ha, so Ψ '' Ha = Ha
      have hab : a ≠ b := fun heq => hBA (hBp.1.eq_of_mem_two hAp.1 hBp.2 (heq ▸ hbB)
        hAp.2 haA hao.symm)
      have hHa_eq_ab : Ha = line a b := (hHa_spec.1.line_eq hHa_spec.2.1 hbHa hab).symm
      have hΨH_par_Ha : IsParallel (Ψ '' H) Ha := by
        have h1 : Ψ '' Ha = Ha := by
          have hnot_par : ¬ IsParallel Ha V := fun hpar =>
            hHV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hHp.1)
              (isFlat_of_isLine hVp.1) ⟨o, hHp.2, hVp.2⟩).mp
              (hAP.isParallel_trans hHp.1 hHa_spec.1 hVp.1 (isParallel_symm hHa_spec.2.2) hpar))
          obtain ⟨q, hqHa, hqV⟩ := (hAP.existsUnique_inter_of_not_isParallel hHa_spec.1 hVp.1
            hnot_par).exists
          have hqa : q ≠ a := fun heq => haV (heq ▸ hqV)
          have hqb : q ≠ b := fun heq => hbV (heq ▸ hqV)
          calc Ψ '' Ha = Ψ '' line q a :=
                congrArg (Ψ '' ·) (hHa_spec.1.line_eq hqHa hHa_spec.2.1 hqa).symm
            _ = line (Ψ q) (Ψ a) := by rw [Ψ.image_line]
            _ = line q b := by rw [hΨV hqV, hΨab]
            _ = Ha := hHa_spec.1.line_eq hqHa hbHa hqb
        exact h1 ▸ isParallel_symm hpar1
      have hpar_H : IsParallel (Ψ '' H) H :=
        hAP.isParallel_trans ((Ψ.isLine_image_iff H).mpr hHp.1) hHa_spec.1 hHp.1
          hΨH_par_Ha hHa_spec.2.2
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Ψ.isLine_image_iff H).mpr hHp.1)) (isFlat_of_isLine hHp.1)
        ⟨o, ⟨o, hHp.2, hΨo⟩, hHp.2⟩).mp hpar_H
    have hΨ_horiz : ∀ x : X, Ψ '' parallelThrough hAP hHp.1 x = parallelThrough hAP hHp.1 x := by
      intro x
      set Hx := parallelThrough hAP hHp.1 x
      have hHx_spec := parallelThrough_spec hAP hHp.1 x
      have hnot_par : ¬ IsParallel Hx V := fun hpar =>
        hHV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hHp.1) (isFlat_of_isLine hVp.1)
          ⟨o, hHp.2, hVp.2⟩).mp (hAP.isParallel_trans hHp.1 hHx_spec.1 hVp.1
            (isParallel_symm hHx_spec.2.2) hpar))
      obtain ⟨q, hqHx, hqV⟩ := (hAP.existsUnique_inter_of_not_isParallel hHx_spec.1 hVp.1
        hnot_par).exists
      have hpar1 : IsParallel (Ψ '' Hx) H := hΨ_H ▸ Ψ.isParallel_image hHx_spec.2.2
      have hpar2 : IsParallel (Ψ '' Hx) Hx :=
        hAP.isParallel_trans ((Ψ.isLine_image_iff Hx).mpr hHx_spec.1) hHp.1 hHx_spec.1
          hpar1 (isParallel_symm hHx_spec.2.2)
      exact (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((Ψ.isLine_image_iff Hx).mpr hHx_spec.1)) (isFlat_of_isLine hHx_spec.1)
        ⟨q, ⟨q, hqHx, hΨV hqV⟩, hqHx⟩).mp hpar2
    have hΨ_Φa : Ψ (Φ a) = Φ b := by
      have h1 : Ψ (Φ a) ∈ parallelThrough hAP hVp.1 b := hΨ_Va ▸ ⟨Φ a, hΦa_mem, rfl⟩
      have hΦHa : Φ '' Ha = parallelThrough hAP hHp.1 (Φ a) := by
        have hpar : IsParallel (Φ '' Ha) H := hΦH_eq ▸ Φ.isParallel_image hHa_spec.2.2
        exact parallelThrough_unique hAP hHp.1 ((Φ.isLine_image_iff Ha).mpr hHa_spec.1)
          ⟨a, hHa_spec.2.1, rfl⟩ hpar
      have hΦb_mem_H : Φ b ∈ parallelThrough hAP hHp.1 (Φ a) := hΦHa ▸ ⟨b, hbHa, rfl⟩
      have h2 : Ψ (Φ a) ∈ parallelThrough hAP hHp.1 (Φ a) :=
        hΨ_horiz (Φ a) ▸ ⟨Φ a, (parallelThrough_spec hAP hHp.1 (Φ a)).2.1, rfl⟩
      have hnot_par : ¬ IsParallel (parallelThrough hAP hVp.1 b)
          (parallelThrough hAP hHp.1 (Φ a)) := fun hpar =>
        hHV ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hHp.1) (isFlat_of_isLine hVp.1)
          ⟨o, hHp.2, hVp.2⟩).mp (isParallel_symm (hAP.isParallel_trans hVp.1
            (parallelThrough_spec hAP hVp.1 b).1 hHp.1
            (isParallel_symm (parallelThrough_spec hAP hVp.1 b).2.2)
            (hAP.isParallel_trans (parallelThrough_spec hAP hVp.1 b).1
              (parallelThrough_spec hAP hHp.1 (Φ a)).1 hHp.1 hpar
              (parallelThrough_spec hAP hHp.1 (Φ a)).2.2))))
      exact (hAP.existsUnique_inter_of_not_isParallel (parallelThrough_spec hAP hVp.1 b).1
        (parallelThrough_spec hAP hHp.1 (Φ a)).1 hnot_par).unique ⟨h1, h2⟩ ⟨hΦb_mem, hΦb_mem_H⟩
    have hbo : b ≠ o := fun heq => hbV (heq ▸ hVp.2)
    have hΨA : Ψ '' A = B := by
      rw [← hAp.1.line_eq hAp.2 haA hao.symm, Ψ.image_line, hΨo, hΨab,
        hBp.1.line_eq hBp.2 hbB hbo.symm]
    have hΨΦA : Ψ '' (Φ '' A) = Φ '' B := by
      have hΦa_ne_o : Φ a ≠ o := fun heq => hao (Φ.toEquiv.injective (heq.trans hΦo.symm))
      have hΦb_ne_o : Φ b ≠ o := fun heq => hbo (Φ.toEquiv.injective (heq.trans hΦo.symm))
      have hΦA_eq : Φ '' A = line o (Φ a) := by
        rw [← hAp.1.line_eq hAp.2 haA hao.symm, Φ.image_line, hΦo]
      have hΦB_eq : Φ '' B = line o (Φ b) := by
        rw [← hBp.1.line_eq hBp.2 hbB hbo.symm, Φ.image_line, hΦo]
      rw [hΦA_eq, Ψ.image_line, hΨo, hΨ_Φa, hΦB_eq]
    have himg := hA_pair.image Ψ
    have hdir : Ψ.mapBoundary (hAP.direction hAp.1) = hAP.direction hBp.1 := by
      rw [Ψ.mapBoundary_direction hAP hAp.1]
      simp only [hΨA]
    dsimp only at himg
    rw [hdir, hΨΦA] at himg
    exact himg

end HyperscaleLemmas

end Liner
