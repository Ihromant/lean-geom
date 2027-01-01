import LeanGeom.Liner.ProjectiveClassifications.LenzBarlottiClass

/-!
# Spread Completion Bridge for Affine Planes (Chapter 33, §33.8)

Connects an affine plane `X` to its projective plane `SpreadCompletion X`:
- `IsAffinePlane.isCompletelyRegular`, `IsAffinePlane.spreadCompletion_isProjectivePlane`
- The horizon line `horizonLine hAP` and projective closure `barLine hAP L hL`
- Automorphism extension (`extendToSpread`) and restriction (`restrictToAffine`)
- The 4 exact equivalences between `lenzBarlottiFigure (SpreadCompletion X)` and
  `translationTrace X`, `shearTrace X`, `centralTrace X`, `hyperscaleTrace X`.
-/

namespace Liner

open scoped Cardinal

universe u

section SpreadBridge

variable {X : Type u} [Liner X]

lemma IsAffinePlane.isCompletelyRegular (hAP : IsAffinePlane X) : IsCompletelyRegular X :=
  isCompletelyRegular_of_isAffine_of_isRegular hAP.isAffine hAP.isRegular

lemma IsAffinePlane.nonempty (hAP : IsAffinePlane X) : Nonempty X := by
  have h0 : (0 : Cardinal.{u}) < #X := lt_trans (by norm_num) hAP.two_lt_mk
  exact Cardinal.mk_ne_zero_iff.mp (ne_of_gt h0)

/-- Collinearity of affine points in `SpreadCompletion X` agrees with `X`. -/
lemma IsAffinePlane.spreadCompletion_L_inl_iff (hAP : IsAffinePlane X) (x y z : X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    L (Sum.inl x : SpreadCompletion X) (Sum.inl y) (Sum.inl z) ↔ L x y z :=
  Iff.rfl

/-- The canonical embedding `X ≃ Set.range Sum.inl` into `SpreadCompletion X`. -/
noncomputable def IsAffinePlane.inlEquiv (hAP : IsAffinePlane X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) := by
  let := spreadCompletionLiner hAP.isKRanked_three
  exact
    { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
      map_L_iff := fun {x y z} => hAP.spreadCompletion_L_inl_iff x y z }

/-- The spread completion of an affine plane `X` is a projective plane. -/
theorem IsAffinePlane.spreadCompletion_isProjectivePlane (hAP : IsAffinePlane X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    IsProjectivePlane (SpreadCompletion X) := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isAffine_of_isRegular hAP.isAffine hAP.isRegular
  obtain ⟨_, hProj, h3⟩ :=
    spreadCompletion_isProjective_and_three_long_of_three_long hCR hAP.isLong_three
  obtain ⟨B⟩ := hAP.exists_base
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR ⟨B.o⟩ (Or.inl hAP.isLong_three)
  let e := hAP.inlEquiv
  have h3S : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := fun S hS => by
    have h := hAP.isLong_three _ ((e.symm.isLine_image_iff S).mpr hS)
    rwa [Cardinal.mk_image_eq e.symm.injective] at h
  refine ⟨h3, hProj, ?_⟩
  unfold IsPlaneLiner
  rw [← rank_eq_of_isProjectiveCompletion hPC h3S,
    ← Set.image_univ_of_surjective e.surjective, e.rank_image]
  exact hAP.2

/-- The horizon `Set.range Sum.inr` is a line in `SpreadCompletion X`. -/
lemma IsAffinePlane.isLine_horizon (hAP : IsAffinePlane X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    IsLine (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isAffine_of_isRegular hAP.isAffine hAP.isRegular
  obtain ⟨B⟩ := hAP.exists_base
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR ⟨B.o⟩ (Or.inl hAP.isLong_three)
  have hAff : IsAffine (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    (parallelity_invariance hAP.inlEquiv 0).2.2.1.mp hAP.isAffine
  have hHyp : IsHyperplane (Set.univ \ Set.range (Sum.inl : X → SpreadCompletion X)) Set.univ :=
    ((isAffine_tfae_of_isProjectiveCompletion hPC).out 2 3).mp hAff
  have heq : (Set.univ \ Set.range (Sum.inl : X → SpreadCompletion X)) = Set.range Sum.inr := by
    ext (x | d) <;> simp
  rw [heq] at hHyp
  exact (hAP.spreadCompletion_isProjectivePlane.isHyperplane_iff_isLine _).mp hHyp

/-- The horizon line `H = ∂X` as an element of `DualPlane (SpreadCompletion X)`. -/
def IsAffinePlane.horizonLine (hAP : IsAffinePlane X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    DualPlane (SpreadCompletion X) :=
  ⟨Set.range Sum.inr, hAP.isLine_horizon⟩

/-- Projective closure of an affine line `L` as an element of `DualPlane (SpreadCompletion X)`. -/
noncomputable def IsAffinePlane.barLine (hAP : IsAffinePlane X) (L : Set X) (hL : IsLine L) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    DualPlane (SpreadCompletion X) :=
  ⟨insert (Sum.inr (hAP.direction hL)) (Sum.inl '' L),
    spreadCompletion_line_of_isSpreadingLine hAP.isKRanked_three (hAP.isSpreadingLine hL)⟩

lemma IsAffinePlane.barLine_ne_horizon (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    hAP.barLine L hL ≠ hAP.horizonLine := by
  let := spreadCompletionLiner hAP.isKRanked_three
  intro h
  obtain ⟨x, hxL, -, -, -⟩ := hL.exists_two_ne
  have hmem : (Sum.inl x : SpreadCompletion X) ∈ (hAP.horizonLine).1 :=
    (congrArg Subtype.val h) ▸ Or.inr ⟨x, hxL, rfl⟩
  rcases hmem with ⟨d, hd⟩
  cases hd

lemma IsAffinePlane.barLine_injective (hAP : IsAffinePlane X) {L₁ L₂ : Set X}
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    (h : hAP.barLine L₁ hL₁ = hAP.barLine L₂ hL₂) : L₁ = L₂ := by
  have hv : (hAP.barLine L₁ hL₁).1 = (hAP.barLine L₂ hL₂).1 := congrArg Subtype.val h
  ext x
  have h1 : (Sum.inl x : SpreadCompletion X) ∈ (hAP.barLine L₁ hL₁).1 ↔
      (Sum.inl x : SpreadCompletion X) ∈ (hAP.barLine L₂ hL₂).1 := by rw [hv]
  simpa [IsAffinePlane.barLine] using h1

lemma IsAffinePlane.mem_barLine_inl_iff (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L)
    (x : X) : (Sum.inl x : SpreadCompletion X) ∈ (hAP.barLine L hL).1 ↔ x ∈ L := by
  simp [IsAffinePlane.barLine]

lemma IsAffinePlane.mem_barLine_inr_iff (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L)
    (d : Boundary X) :
    (Sum.inr d : SpreadCompletion X) ∈ (hAP.barLine L hL).1 ↔ d = hAP.direction hL := by
  simp [IsAffinePlane.barLine]

/-- Every line of `SpreadCompletion X` is either `horizonLine` or `barLine L hL`. -/
lemma IsAffinePlane.dualPlane_eq_horizon_or_barLine (hAP : IsAffinePlane X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    ∀ M : DualPlane (SpreadCompletion X),
      M = hAP.horizonLine ∨ ∃ (L : Set X) (hL : IsLine L), M = hAP.barLine L hL := by
  let := spreadCompletionLiner hAP.isKRanked_three
  intro M
  by_cases hne : (Sum.inl ⁻¹' M.1).Nonempty
  · right
    have hL : IsLine (Sum.inl ⁻¹' M.1) :=
      (spreadCompletion_line_inter_carrier hAP.isKRanked_three M.2 hne).1
    obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
    refine ⟨Sum.inl ⁻¹' M.1, hL, Subtype.ext ?_⟩
    exact M.2.eq_of_mem_two (hAP.barLine _ hL).2 ha hb
      (Or.inr ⟨a, ha, rfl⟩) (Or.inr ⟨b, hb, rfl⟩) (fun e => hab (Sum.inl.inj e))
  · left
    have hsub : M.1 ⊆ (hAP.horizonLine).1 := by
      rintro (x | d) hx
      · exact absurd ⟨x, hx⟩ hne
      · exact ⟨d, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := M.2.exists_two_ne
    exact Subtype.ext (M.2.eq_of_mem_two hAP.isLine_horizon ha hb (hsub ha) (hsub hb) hab)

/-- Restrict an automorphism of `SpreadCompletion X` preserving `horizonLine` to `X`. -/
noncomputable def IsAffinePlane.restrictToAffine (hAP : IsAffinePlane X)
    (A : letI := spreadCompletionLiner hAP.isKRanked_three
      LinerEquiv (SpreadCompletion X) (SpreadCompletion X))
    (hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1) : LinerEquiv X X := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hA_inl : ∀ x : X, ∃ y : X, A (Sum.inl x) = Sum.inl y := by
    intro x
    cases h : A (Sum.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr d =>
      exfalso
      have hmem : (Sum.inr d : SpreadCompletion X) ∈ A '' (hAP.horizonLine).1 := hH.symm ▸ ⟨d, rfl⟩
      obtain ⟨w, ⟨d', rfl⟩, hw⟩ := hmem
      cases (A.injective (hw.trans h.symm))
  have hAs_inl : ∀ y : X, ∃ x : X, A.symm (Sum.inl y) = Sum.inl x := by
    intro y
    cases h : A.symm (Sum.inl y) with
    | inl x => exact ⟨x, rfl⟩
    | inr d =>
      exfalso
      have hmem : A (Sum.inr d) ∈ (hAP.horizonLine).1 := hH ▸ ⟨Sum.inr d, ⟨d, rfl⟩, rfl⟩
      rw [← h, A.apply_symm_apply] at hmem
      rcases hmem with ⟨d', hd'⟩
      cases hd'
  exact
    { toFun := fun x => Classical.choose (hA_inl x)
      invFun := fun y => Classical.choose (hAs_inl y)
      left_inv := fun x => by
        have h1 := Classical.choose_spec (hA_inl x)
        have h2 := Classical.choose_spec (hAs_inl (Classical.choose (hA_inl x)))
        exact Sum.inl.inj (h2.symm.trans (by rw [← h1, A.symm_apply_apply]))
      right_inv := fun y => by
        have h1 := Classical.choose_spec (hAs_inl y)
        have h2 := Classical.choose_spec (hA_inl (Classical.choose (hAs_inl y)))
        exact Sum.inl.inj (h2.symm.trans (by rw [← h1, A.apply_symm_apply]))
      map_L_iff := fun {x y z} => by
        rw [← hAP.spreadCompletion_L_inl_iff, ← hAP.spreadCompletion_L_inl_iff x y z]
        have hx := Classical.choose_spec (hA_inl x)
        have hy := Classical.choose_spec (hA_inl y)
        have hz := Classical.choose_spec (hA_inl z)
        rw [← hx, ← hy, ← hz]
        exact A.map_L_iff }

lemma IsAffinePlane.restrictToAffine_spec (hAP : IsAffinePlane X)
    (A : letI := spreadCompletionLiner hAP.isKRanked_three
      LinerEquiv (SpreadCompletion X) (SpreadCompletion X))
    (hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1) (x : X) :
    Sum.inl (hAP.restrictToAffine A hH x) = A (Sum.inl x) := by
  let := spreadCompletionLiner hAP.isKRanked_three
  exact (Classical.choose_spec (show ∃ y : X, A (Sum.inl x) = Sum.inl y from by
    cases h : A (Sum.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr d =>
      exfalso
      have hmem : (Sum.inr d : SpreadCompletion X) ∈ A '' (hAP.horizonLine).1 := hH.symm ▸ ⟨d, rfl⟩
      obtain ⟨w, ⟨d', rfl⟩, hw⟩ := hmem
      cases (A.injective (hw.trans h.symm)))).symm

/-- Extend an automorphism `Φ : LinerEquiv X X` to `SpreadCompletion X`. -/
noncomputable def IsAffinePlane.extendToSpread (hAP : IsAffinePlane X) (Φ : LinerEquiv X X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    LinerEquiv (SpreadCompletion X) (SpreadCompletion X) :=
  Classical.choose (existsUnique_spreadCompletion_equiv
    hAP.isKRanked_three hAP.isKRanked_three Φ).exists

lemma IsAffinePlane.extendToSpread_inl (hAP : IsAffinePlane X) (Φ : LinerEquiv X X) (x : X) :
    hAP.extendToSpread Φ (Sum.inl x) = Sum.inl (Φ x) :=
  Classical.choose_spec
    (existsUnique_spreadCompletion_equiv hAP.isKRanked_three hAP.isKRanked_three Φ).exists x

lemma IsAffinePlane.extendToSpread_inr (hAP : IsAffinePlane X) (Φ : LinerEquiv X X)
    (d : Boundary X) :
    hAP.extendToSpread Φ (Sum.inr d) = Sum.inr (Φ.mapBoundary d) := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨x⟩ := hAP.nonempty
  obtain ⟨L, ⟨hLd, -⟩, -⟩ := d.isSpread.2 x
  have hL : IsLine L := d.isSpread.1 L hLd
  have hdir : hAP.direction hL = d := hAP.direction_eq_of_mem hLd
  have hΦL : IsLine (Φ '' L) := (Φ.isLine_image_iff L).mpr hL
  have hΦdir : hAP.direction hΦL = Φ.mapBoundary d := by
    rw [← hdir, Φ.mapBoundary_direction hAP hL]
  have himg : hAP.extendToSpread Φ '' (hAP.barLine L hL).1 = (hAP.barLine (Φ '' L) hΦL).1 := by
    obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
    have h1 : IsLine (hAP.extendToSpread Φ '' (hAP.barLine L hL).1) :=
      ((hAP.extendToSpread Φ).isLine_image_iff _).mpr (hAP.barLine L hL).2
    refine h1.eq_of_mem_two (hAP.barLine (Φ '' L) hΦL).2
      ⟨Sum.inl a, Or.inr ⟨a, ha, rfl⟩, hAP.extendToSpread_inl Φ a⟩
      ⟨Sum.inl b, Or.inr ⟨b, hb, rfl⟩, hAP.extendToSpread_inl Φ b⟩
      (Or.inr ⟨Φ a, ⟨a, ha, rfl⟩, rfl⟩) (Or.inr ⟨Φ b, ⟨b, hb, rfl⟩, rfl⟩)
      (fun e => hab (Φ.injective (Sum.inl.inj e)))
  have hmem : hAP.extendToSpread Φ (Sum.inr d) ∈ (hAP.barLine (Φ '' L) hΦL).1 :=
    himg ▸ ⟨Sum.inr d, Or.inl (congrArg Sum.inr hdir.symm), rfl⟩
  rcases hmem with h1 | ⟨y, -, hy⟩
  · exact h1.trans (congrArg Sum.inr hΦdir)
  · exfalso
    have hpre := hAP.extendToSpread_inl Φ (Φ.symm y)
    rw [Φ.apply_symm_apply] at hpre
    cases ((hAP.extendToSpread Φ).injective (hy.symm.trans hpre.symm))

lemma IsAffinePlane.extendToSpread_horizon (hAP : IsAffinePlane X) (Φ : LinerEquiv X X) :
    hAP.extendToSpread Φ '' (hAP.horizonLine).1 = (hAP.horizonLine).1 := by
  ext z
  simp only [Set.mem_image, IsAffinePlane.horizonLine, Set.mem_range]
  constructor
  · rintro ⟨w, ⟨d, rfl⟩, rfl⟩
    exact ⟨Φ.mapBoundary d, (hAP.extendToSpread_inr Φ d).symm⟩
  · rintro ⟨d, rfl⟩
    refine ⟨Sum.inr (Φ⁻¹.mapBoundary d), ⟨Φ⁻¹.mapBoundary d, rfl⟩, ?_⟩
    rw [hAP.extendToSpread_inr, Φ.mapBoundary_inv_apply]

lemma IsAffinePlane.restrictToAffine_mapBoundary (hAP : IsAffinePlane X)
    (A : letI := spreadCompletionLiner hAP.isKRanked_three
      LinerEquiv (SpreadCompletion X) (SpreadCompletion X))
    (hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1) (d : Boundary X) :
    A (Sum.inr d) = Sum.inr ((hAP.restrictToAffine A hH).mapBoundary d) := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have huniq := (existsUnique_spreadCompletion_equiv hAP.isKRanked_three hAP.isKRanked_three
    (hAP.restrictToAffine A hH)).unique
    (fun x => (hAP.restrictToAffine_spec A hH x).symm)
    (fun x => hAP.extendToSpread_inl (hAP.restrictToAffine A hH) x)
  exact (congrArg (fun E => E (Sum.inr d)) huniq).trans (hAP.extendToSpread_inr _ d)

/-! ### The 4 exact equivalences for `lenzBarlottiFigure (SpreadCompletion X)` -/

/-- Equivalence 1: `(Sum.inr d, horizonLine) ∈ LB(SpreadCompletion X) ↔ d ∈ translationTrace X`. -/
theorem IsAffinePlane.mem_lenzBarlottiFigure_dir_horizon_iff (hAP : IsAffinePlane X)
    (d : Boundary X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    (Sum.inr d, hAP.horizonLine) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔
      d ∈ translationTrace X := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hPP := hAP.spreadCompletion_isProjectivePlane
  constructor
  · intro htr x y hxy_d
    by_cases hxy : x = y
    · exact ⟨1, isTranslation_one, hxy⟩
    have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    have hdir : hAP.direction hL = d := hAP.direction_eq_of_mem hxy_d
    have hy_dx : (Sum.inl y : SpreadCompletion X) ∈ line (Sum.inr d) (Sum.inl x) := by
      let hbar := hAP.barLine (line x y) hL
      have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = hbar.1 :=
        hbar.2.line_eq (Or.inl (congrArg Sum.inr hdir.symm)) (Or.inr ⟨x, refl_left x y, rfl⟩)
          (fun e => nomatch e)
      rw [hline]; exact Or.inr ⟨y, refl_right x y, rfl⟩
    obtain ⟨A, hA, hAx⟩ := htr (Sum.inl x) (Sum.inl y)
      (fun | Or.inl e => nomatch e | Or.inr ⟨_, hd'⟩ => nomatch hd')
      hy_dx
      (fun | Or.inl e => nomatch e | Or.inr ⟨_, hd'⟩ => nomatch hd')
    have hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1 := by
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, hA.2 hw]; exact hw,
        fun hz => ⟨z, hz, hA.2 hz⟩⟩
    let T := hAP.restrictToAffine A hH
    have hTx : T x = y := Sum.inl.inj ((hAP.restrictToAffine_spec A hH x).trans hAx)
    have hT_dil : IsDilation T := by
      intro L hL'
      have hdir_eq : T.mapBoundary (hAP.direction hL') = hAP.direction hL' := by
        have h1 := hAP.restrictToAffine_mapBoundary A hH (hAP.direction hL')
        have h2 : A (Sum.inr (hAP.direction hL')) = Sum.inr (hAP.direction hL') :=
          hA.2 ⟨hAP.direction hL', rfl⟩
        exact Sum.inr.inj (h1.symm.trans h2)
      rw [T.mapBoundary_direction hAP hL'] at hdir_eq
      exact (hAP.direction_eq_iff _ hL').mp hdir_eq
    have hT_tr : IsTranslation T := by
      refine ⟨hT_dil, Or.inr ?_⟩
      ext z; simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro hTz
      have hAz : A (Sum.inl z) = Sum.inl z := (hAP.restrictToAffine_spec A hH z).symm.trans
        (congrArg Sum.inl hTz)
      have hAne : A ≠ 1 := fun e =>
        hxy (Sum.inl.inj (by rw [e, LinerEquiv.one_apply] at hAx; exact hAx))
      have hfix := autCentralAxial_fixSet hPP hAP.isLine_horizon hA hAne
      have hmem : (Sum.inl z : SpreadCompletion X) ∈ insert (Sum.inr d) (hAP.horizonLine).1 :=
        hfix ▸ hAz
      simp [IsAffinePlane.horizonLine] at hmem
    exact ⟨T, hT_tr, hTx⟩
  · intro hd a b ha hba hb
    cases a with
    | inr d' => exact absurd (Or.inr ⟨d', rfl⟩) ha
    | inl x =>
      cases b with
      | inr d' => exact absurd (Or.inr ⟨d', rfl⟩) hb
      | inl y =>
        by_cases hxy : x = y
        · exact ⟨1, (autCentralAxial _ _ _).one_mem, congrArg Sum.inl hxy⟩
        have hxy_d : line x y ∈ d.1 := by
          have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
          let hbar := hAP.barLine (line x y) hL
          have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = hbar.1 := by
            have hline_xy : line (Sum.inl x : SpreadCompletion X) (Sum.inl y) = hbar.1 :=
              hbar.2.line_eq (Or.inr ⟨x, refl_left x y, rfl⟩) (Or.inr ⟨y, refl_right x y, rfl⟩)
                (fun e => hxy (Sum.inl.inj e))
            rw [← hline_xy]
            exact (line_eq_of_mem (refl_right (Sum.inr d) (Sum.inl x)) hba
              (fun e => hxy (Sum.inl.inj e))).symm
          have hd_mem : (Sum.inr d : SpreadCompletion X) ∈ hbar.1 := by
            rw [← hline]; exact refl_left (Sum.inr d : SpreadCompletion X) (Sum.inl x)
          have hdir : d = hAP.direction hL := (hAP.mem_barLine_inr_iff hL d).mp hd_mem
          exact hdir ▸ hAP.mem_direction_self hL
        obtain ⟨T, hT, hTx⟩ := hd x y hxy_d
        refine ⟨hAP.extendToSpread T, ⟨?_, ?_⟩,
          (hAP.extendToSpread_inl T x).trans (congrArg Sum.inl hTx)⟩
        · intro z
          cases z with
          | inr d' =>
            by_cases hdd' : d' = d
            · rw [hdd', line_self, Set.image_singleton, hAP.extendToSpread_inr,
                hT.mapBoundary_eq hAP d]
            · have hline : line (Sum.inr d' : SpreadCompletion X) (Sum.inr d) =
                  (hAP.horizonLine).1 :=
                hAP.isLine_horizon.line_eq ⟨d', rfl⟩ ⟨d, rfl⟩ (fun e => hdd' (Sum.inr.inj e))
              rw [hline]; exact hAP.extendToSpread_horizon T
          | inl w =>
            obtain ⟨L, ⟨hLd, hwL⟩, -⟩ := d.isSpread.2 w
            have hL : IsLine L := d.isSpread.1 L hLd
            have hdir : hAP.direction hL = d := hAP.direction_eq_of_mem hLd
            have hline : line (Sum.inl w : SpreadCompletion X) (Sum.inr d) = (hAP.barLine L hL).1 :=
              (hAP.barLine L hL).2.line_eq (Or.inr ⟨w, hwL, rfl⟩)
                (Or.inl (congrArg Sum.inr hdir.symm)) (fun e => nomatch e)
            rw [hline]
            have hTL : T '' L = L := by
              have hTne : T ≠ 1 := fun e =>
                hxy (by rw [e, LinerEquiv.one_apply] at hTx; exact hTx)
              have hTpar : IsParallel (T '' L) L := hT.isDilation L hL
              -- `line x (T x) = line x y ∈ d.1`, so `L ∈ orbitLines T`
              have hTx_orb : line x y ∈ orbitLines T := ⟨x, by rw [hTx]⟩
              have hL_par : IsParallel L (line x y) :=
                ((hAP.mem_direction_iff ⟨x, y, hxy, rfl⟩).mp
                  (by rwa [hAP.direction_eq_of_mem hxy_d])).2
              have hTw_in : T w ∈ L := by
                have hpar_w : IsParallel (line w (T w)) (line x y) :=
                  hT.orbitLines_isParallel hAP.isKRanked_three hTne ⟨w, rfl⟩ hTx_orb
                have hpar_L : IsParallel (line w (T w)) L :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular
                    (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                    ⟨w, T w, (hT.apply_ne_self hTne w).symm, rfl⟩ ⟨x, y, hxy, rfl⟩ hL
                    hpar_w (isParallel_symm hL_par)
                have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line w (T w))
                  (isFlat_of_isLine hL) ⟨w, refl_left _ _, hwL⟩).mp hpar_L
                exact heq ▸ refl_right w (T w)
              exact (isParallel_iff_eq_of_inter_nonempty
                ((T.isLine_image_iff L).mpr hL |> isFlat_of_isLine)
                (isFlat_of_isLine hL) ⟨T w, ⟨w, hwL, rfl⟩, hTw_in⟩).mp hTpar
            ext q; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
            constructor
            · rintro ⟨u, rfl | ⟨v, hvL, rfl⟩, rfl⟩
              · rw [hAP.extendToSpread_inr, hT.mapBoundary_eq hAP]; exact Or.inl rfl
              · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨T v, hTL ▸ ⟨v, hvL, rfl⟩, rfl⟩
            · rintro (rfl | ⟨v, hvL, rfl⟩)
              · exact ⟨Sum.inr (hAP.direction hL), Or.inl rfl,
                  by rw [hAP.extendToSpread_inr, hT.mapBoundary_eq hAP]⟩
              · obtain ⟨u, huL, rfl⟩ : v ∈ T '' L := hTL.symm ▸ hvL
                exact ⟨Sum.inl u, Or.inr ⟨u, huL, rfl⟩, hAP.extendToSpread_inl T u⟩
        · rintro _ ⟨d', rfl⟩
          change hAP.extendToSpread T (Sum.inr d') = Sum.inr d'
          rw [hAP.extendToSpread_inr, hT.mapBoundary_eq hAP d']

/-- Equivalence 2: `(Sum.inr (dir L), barLine L) ∈ LB(SpreadCompletion X) ↔ L ∈ shearTrace X`. -/
theorem IsAffinePlane.mem_lenzBarlottiFigure_dir_barLine_self_iff (hAP : IsAffinePlane X)
    {L : Set X} (hL : IsLine L) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    (Sum.inr (hAP.direction hL), hAP.barLine L hL) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔
      L ∈ shearTrace X := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let d := hAP.direction hL
  constructor
  · intro htr
    refine ⟨hL, fun x y hdisj => ?_⟩
    by_cases hxy : x = y
    · exact ⟨1, hxy, fun _ _ => rfl⟩
    have hxL : x ∉ L := fun h => not_mem_of_inter_eq_empty hdisj (refl_left x y) h
    have hyL : y ∉ L := fun h => not_mem_of_inter_eq_empty hdisj (refl_right x y) h
    have hxy_par : IsParallel (line x y) L :=
      (hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ hL).mpr (Or.inr hdisj)
    have hdir : hAP.direction ⟨x, y, hxy, rfl⟩ = d :=
      (hAP.direction_eq_iff ⟨x, y, hxy, rfl⟩ hL).mpr hxy_par
    have hy_dx : (Sum.inl y : SpreadCompletion X) ∈ line (Sum.inr d) (Sum.inl x) := by
      let hbar := hAP.barLine (line x y) ⟨x, y, hxy, rfl⟩
      have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = hbar.1 :=
        hbar.2.line_eq (Or.inl (congrArg Sum.inr hdir.symm)) (Or.inr ⟨x, refl_left x y, rfl⟩)
          (fun e => nomatch e)
      rw [hline]; exact Or.inr ⟨y, refl_right x y, rfl⟩
    obtain ⟨A, hA, hAx⟩ := htr (Sum.inl x) (Sum.inl y)
      (fun | Or.inl e => nomatch e | Or.inr h1 => hxL ((hAP.mem_barLine_inl_iff hL x).mp h1))
      hy_dx
      (fun | Or.inl e => nomatch e | Or.inr h1 => hyL ((hAP.mem_barLine_inl_iff hL y).mp h1))
    have hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1 := by
      obtain ⟨d', hd'⟩ : ∃ d' : Boundary X, d' ≠ d := by
        obtain ⟨d₁, -, -, h1, -⟩ := exists_three_boundary_ne hAP d
        exact ⟨d₁, h1⟩
      have hline : line (Sum.inr d' : SpreadCompletion X) (Sum.inr d) = (hAP.horizonLine).1 :=
        hAP.isLine_horizon.line_eq ⟨d', rfl⟩ ⟨d, rfl⟩ (fun e => hd' (Sum.inr.inj e))
      rw [← hline]; exact hA.1 (Sum.inr d')
    refine ⟨hAP.restrictToAffine A hH,
      Sum.inl.inj ((hAP.restrictToAffine_spec A hH x).trans hAx), fun w hwL => ?_⟩
    exact Sum.inl.inj ((hAP.restrictToAffine_spec A hH w).trans
      (hA.2 (Or.inr ⟨w, hwL, rfl⟩)))
  · intro hsh a b ha hba hb
    cases a with
    | inr d' =>
      have hd'd : d' ≠ d := fun e => ha (Or.inl (congrArg Sum.inr e))
      have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inr d') = (hAP.horizonLine).1 :=
        hAP.isLine_horizon.line_eq ⟨d, rfl⟩ ⟨d', rfl⟩ (fun e => hd'd (Sum.inr.inj e).symm)
      rw [hline] at hba
      obtain ⟨d'', rfl⟩ := hba
      have hd''d : d'' ≠ d := fun e => hb (Or.inl (congrArg Sum.inr e))
      -- Pick `o ∈ L`, `x ∈ (d' through o) \ {o}`, `y ∈ (d'' through o)` with `line x y ∈ d.1`
      obtain ⟨o, hoL, -, -, -⟩ := hL.exists_two_ne
      obtain ⟨L₁, ⟨hL₁d', hoL₁⟩, -⟩ := d'.isSpread.2 o
      obtain ⟨L₂, ⟨hL₂d'', hoL₂⟩, -⟩ := d''.isSpread.2 o
      obtain ⟨x, hxL₁, hxo⟩ := (d'.isSpread.1 L₁ hL₁d').exists_ne o
      have hxL : x ∉ L := fun h => hxo (by
        have heq := (d'.isSpread.1 L₁ hL₁d').eq_of_mem_two hL hoL₁ hxL₁ hoL h hxo.symm
        exact False.elim (hd'd (Boundary.eq_of_mem_mem hL₁d' (heq ▸ hAP.mem_direction_self hL))))
      obtain ⟨D, ⟨hDd, hxD⟩, -⟩ := d.isSpread.2 x
      have hDL₂ : D ≠ L₂ := fun e => hd''d (Boundary.eq_of_mem_mem hL₂d'' (e ▸ hDd))
      have hpar_not : ¬ IsParallel D L₂ := fun hpar => hd''d
        ((hAP.direction_eq_of_mem hL₂d'').symm.trans
          (((hAP.direction_eq_iff (d.isSpread.1 D hDd)
          (d''.isSpread.1 L₂ hL₂d'')).mpr hpar).symm.trans
            (hAP.direction_eq_of_mem hDd)))
      have hinter : (D ∩ L₂).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hpar_not ((hAP.isParallel_iff (d.isSpread.1 D hDd) (d''.isSpread.1 L₂ hL₂d'')).mpr
          (Or.inr hemp))
      obtain ⟨y, hyD, hyL₂⟩ := hinter
      have hdisj : line x y ∩ L = ∅ := by
        by_cases hxy : x = y
        · rw [hxy, line_self]; exact Set.singleton_inter_eq_empty.mpr (hxy ▸ hxL)
        · have hDeq : line x y = D := (d.isSpread.1 D hDd).line_eq hxD hyD hxy
          rw [hDeq]
          have hpar := ((hAP.mem_direction_iff hL).mp hDd).2
          exact ((hAP.isParallel_iff (d.isSpread.1 D hDd) hL).mp hpar).resolve_left
            (fun e => hxL (e ▸ hxD))
      obtain ⟨Φ, hΦx, hΦL⟩ := hsh.2 x y hdisj
      have hΦo : Φ o = o := hΦL hoL
      have hΦL₁ : Φ '' L₁ = L₂ := by
        rw [← (d'.isSpread.1 L₁ hL₁d').line_eq hoL₁ hxL₁ hxo.symm, Φ.image_line, hΦo, hΦx]
        have hyo : y ≠ o := fun e => hxL (by
          have hD_eq : D = L := ((hAP.isParallel_iff (d.isSpread.1 D hDd) hL).mp
            ((hAP.mem_direction_iff hL).mp hDd).2).resolve_right
            (fun h => not_mem_of_inter_eq_empty h (e ▸ hyD) hoL)
          exact hD_eq ▸ hxD)
        exact (d''.isSpread.1 L₂ hL₂d'').line_eq hoL₂ hyL₂ hyo.symm
      refine ⟨hAP.extendToSpread Φ, ⟨?_, ?_⟩, ?_⟩
      · intro z
        cases z with
        | inr d₀ =>
          by_cases hd₀d : d₀ = d
          · rw [hd₀d, line_self, Set.image_singleton, hAP.extendToSpread_inr]
            have hΦd : Φ.mapBoundary d = d := by
              dsimp only [d]
              rw [Φ.mapBoundary_direction hAP hL]
              have hΦL_eq : Φ '' L = L := by
                ext w; simp only [Set.mem_image]
                exact ⟨fun ⟨u, hu, huw⟩ => by rw [← huw, hΦL hu]; exact hu,
                  fun hw => ⟨w, hw, hΦL hw⟩⟩
              exact (hAP.direction_eq_iff _ hL).mpr (by rw [hΦL_eq]; exact isParallel_refl L)
            rw [hΦd]
          · have hline' : line (Sum.inr d₀ : SpreadCompletion X) (Sum.inr d) =
            (hAP.horizonLine).1 :=
              hAP.isLine_horizon.line_eq ⟨d₀, rfl⟩ ⟨d, rfl⟩ (fun e => hd₀d (Sum.inr.inj e))
            rw [hline']; exact hAP.extendToSpread_horizon Φ
        | inl w =>
          obtain ⟨M, ⟨hMd, hwM⟩, -⟩ := d.isSpread.2 w
          have hM : IsLine M := d.isSpread.1 M hMd
          have hMdir : hAP.direction hM = d := hAP.direction_eq_of_mem hMd
          have hline' : line (Sum.inl w : SpreadCompletion X) (Sum.inr d) = (hAP.barLine M hM).1 :=
            (hAP.barLine M hM).2.line_eq (Or.inr ⟨w, hwM, rfl⟩)
              (Or.inl (congrArg Sum.inr hMdir.symm)) (fun e => nomatch e)
          rw [hline']
          have hΦM : Φ '' M = M := by
            have hΦL_eq : Φ '' L = L := by
              ext u; simp only [Set.mem_image]
              exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
                fun hu => ⟨u, hu, hΦL hu⟩⟩
            by_cases hML : M = L
            · rw [hML]; exact hΦL_eq
            · have hΦM_par : IsParallel (Φ '' M) M := by
                have h1 : IsParallel (Φ '' M) (Φ '' L) :=
                  Φ.isParallel_image (((hAP.mem_direction_iff hL).mp hMd).2)
                rw [hΦL_eq] at h1
                exact isParallel_trans_lines_of_isProaffine_of_isRegular
                  (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                  ((Φ.isLine_image_iff M).mpr hM) hL hM h1
                  (isParallel_symm (((hAP.mem_direction_iff hL).mp hMd).2))
              -- Since `Φ` fixes `d` (direction of `L`), every moved line is parallel to `L`!
              by_cases hΦw : Φ w = w
              · exact (isParallel_iff_eq_of_inter_nonempty
                  (isFlat_of_isLine ((Φ.isLine_image_iff M).mpr hM)) (isFlat_of_isLine hM)
                  ⟨w, ⟨w, hwM, hΦw⟩, hwM⟩).mp hΦM_par
              · have hHyp : IsHyperfixed Φ :=
                  ⟨L, (hAP.isHyperplane_iff_isLine L).mpr hL, hΦL⟩
                have hPar := hHyp.isParacentral_of_isAffine hAP.isAffine hAP.isRegular hAP.2.ge
                have hxy_ne : Φ x ≠ x := fun e => by
                  have hΦ_ne : Φ ≠ 1 := fun e1 =>
                    hΦw (by rw [e1, LinerEquiv.one_apply])
                  have hfix := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
                    hAP.2.ge hΦ_ne
                  have hfeq := IsHyperfixed.hyperplane_unique hAP.isLong_three
                    (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hAP.2.ge hΦ_ne
                    hfix (fun _ h => h) ((hAP.isHyperplane_iff_isLine L).mpr hL) hΦL
                  exact hxL (hfeq ▸ e)
                have hpar_wx : IsParallel (line w (Φ w)) (line x (Φ x)) :=
                  hPar (line w (Φ w)) ⟨w, hΦw, rfl⟩ (line x (Φ x)) ⟨x, hxy_ne, rfl⟩
                have hpar_xL : IsParallel (line x (Φ x)) L := by
                  rw [hΦx]
                  exact (hAP.isParallel_iff ⟨x, y, fun e => hxy_ne (hΦx.trans e.symm), rfl⟩ hL).mpr
                    (Or.inr hdisj)
                have hpar_wM : IsParallel (line w (Φ w)) M :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular
                    (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                    ⟨w, Φ w, Ne.symm hΦw, rfl⟩ hL hM
                    (isParallel_trans_lines_of_isProaffine_of_isRegular
                      (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                      ⟨w, Φ w, Ne.symm hΦw, rfl⟩ ⟨x, Φ x, Ne.symm hxy_ne, rfl⟩ hL hpar_wx hpar_xL)
                    (isParallel_symm (((hAP.mem_direction_iff hL).mp hMd).2))
                have hΦwM : Φ w ∈ M :=
                  ((isParallel_iff_eq_of_inter_nonempty (isFlat_line w (Φ w)) (isFlat_of_isLine hM)
                    ⟨w, refl_left _ _, hwM⟩).mp hpar_wM) ▸ refl_right w (Φ w)
                exact (isParallel_iff_eq_of_inter_nonempty
                  (isFlat_of_isLine ((Φ.isLine_image_iff M).mpr hM)) (isFlat_of_isLine hM)
                  ⟨Φ w, ⟨w, hwM, rfl⟩, hΦwM⟩).mp hΦM_par
          ext q; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
          constructor
          · rintro ⟨u, rfl | ⟨v, hvM, rfl⟩, rfl⟩
            · rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hM]
              exact Or.inl (congrArg Sum.inr
                ((hAP.direction_eq_iff _ hM).mpr (by rw [hΦM]; exact isParallel_refl M)))
            · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨Φ v, hΦM ▸ ⟨v, hvM, rfl⟩, rfl⟩
          · rintro (rfl | ⟨v, hvM, rfl⟩)
            · refine ⟨Sum.inr (hAP.direction hM), Or.inl rfl, ?_⟩
              rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hM]
              exact congrArg Sum.inr
                ((hAP.direction_eq_iff _ hM).mpr (by rw [hΦM]; exact isParallel_refl M))
            · obtain ⟨u, huM, rfl⟩ : v ∈ Φ '' M := hΦM.symm ▸ hvM
              exact ⟨Sum.inl u, Or.inr ⟨u, huM, rfl⟩, hAP.extendToSpread_inl Φ u⟩
      · rintro q (rfl | ⟨u, huL, rfl⟩)
        · change hAP.extendToSpread Φ (Sum.inr (hAP.direction hL)) = Sum.inr (hAP.direction hL)
          rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hL]
          have hΦL_eq : Φ '' L = L := by
            ext u; simp only [Set.mem_image]
            exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
              fun hu => ⟨u, hu, hΦL hu⟩⟩
          exact congrArg Sum.inr
            ((hAP.direction_eq_iff _ hL).mpr (by rw [hΦL_eq]; exact isParallel_refl L))
        · exact (hAP.extendToSpread_inl Φ u).trans (congrArg Sum.inl (hΦL huL))
      · rw [hAP.extendToSpread_inr]
        have h1 : Φ.mapBoundary d' = d'' := by
          rw [← hAP.direction_eq_of_mem hL₁d', Φ.mapBoundary_direction hAP (d'.isSpread.1 L₁ hL₁d')]
          have h2 : Φ '' L₁ ∈ d''.1 := hΦL₁ ▸ hL₂d''
          exact hAP.direction_eq_of_mem h2
        rw [h1]
    | inl x =>
      cases b with
      | inr d' =>
        have hL' : IsLine (line (Sum.inr d : SpreadCompletion X) (Sum.inl x)) :=
          ⟨Sum.inr d, Sum.inl x, (fun e => nomatch e), rfl⟩
        obtain ⟨M, ⟨hMd, hxM⟩, -⟩ := d.isSpread.2 x
        have hM : IsLine M := d.isSpread.1 M hMd
        have hMdir : hAP.direction hM = d := hAP.direction_eq_of_mem hMd
        have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = (hAP.barLine M hM).1 :=
          (hAP.barLine M hM).2.line_eq (Or.inl (congrArg Sum.inr hMdir.symm))
            (Or.inr ⟨x, hxM, rfl⟩) (fun e => nomatch e)
        rw [hline] at hba
        have hd'd : d' = d := hMdir ▸ (hAP.mem_barLine_inr_iff hM d').mp hba
        exact absurd (Or.inl (congrArg Sum.inr hd'd)) hb
      | inl y =>
        by_cases hxy : x = y
        · exact ⟨1, (autCentralAxial _ _ _).one_mem, congrArg Sum.inl hxy⟩
        have hxL : x ∉ L := fun h => ha (Or.inr ((hAP.mem_barLine_inl_iff hL x).mpr h))
        have hxy_d : line x y ∈ d.1 := by
          have hxyL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
          have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) =
              (hAP.barLine (line x y) hxyL).1 := by
            have h1 : line (Sum.inl x : SpreadCompletion X) (Sum.inl y) =
                (hAP.barLine (line x y) hxyL).1 :=
              (hAP.barLine (line x y) hxyL).2.line_eq (Or.inr ⟨x, refl_left x y, rfl⟩)
                (Or.inr ⟨y, refl_right x y, rfl⟩) (fun e => hxy (Sum.inl.inj e))
            rw [← h1]
            exact (line_eq_of_mem (refl_right (Sum.inr d) (Sum.inl x)) hba
              (fun e => hxy (Sum.inl.inj e))).symm
          have hd_mem : (Sum.inr d : SpreadCompletion X) ∈ (hAP.barLine (line x y) hxyL).1 := by
            rw [← hline]; exact refl_left (Sum.inr d : SpreadCompletion X) (Sum.inl x)
          exact ((hAP.mem_barLine_inr_iff hxyL d).mp hd_mem) ▸ hAP.mem_direction_self hxyL
        have hdisj : line x y ∩ L = ∅ :=
          ((hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ hL).mp
            ((hAP.mem_direction_iff hL).mp hxy_d).2).resolve_left (fun e => hxL (e ▸ refl_left x y))
        obtain ⟨Φ, hΦx, hΦL⟩ := hsh.2 x y hdisj
        refine ⟨hAP.extendToSpread Φ, ⟨?_, ?_⟩,
          (hAP.extendToSpread_inl Φ x).trans (congrArg Sum.inl hΦx)⟩
        · intro z
          cases z with
          | inr d₀ =>
            by_cases hd₀d : d₀ = d
            · rw [hd₀d, line_self, Set.image_singleton, hAP.extendToSpread_inr]
              have hΦL_eq : Φ '' L = L := by
                ext u; simp only [Set.mem_image]
                exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
                  fun hu => ⟨u, hu, hΦL hu⟩⟩
              dsimp only [d]
              rw [Φ.mapBoundary_direction hAP hL,
                (hAP.direction_eq_iff _ hL).mpr (by rw [hΦL_eq]; exact isParallel_refl L)]
            · have hline' : line (Sum.inr d₀ : SpreadCompletion X) (Sum.inr d) =
                  (hAP.horizonLine).1 :=
                hAP.isLine_horizon.line_eq ⟨d₀, rfl⟩ ⟨d, rfl⟩ (fun e => hd₀d (Sum.inr.inj e))
              rw [hline']; exact hAP.extendToSpread_horizon Φ
          | inl w =>
            obtain ⟨M, ⟨hMd, hwM⟩, -⟩ := d.isSpread.2 w
            have hM : IsLine M := d.isSpread.1 M hMd
            have hMdir : hAP.direction hM = d := hAP.direction_eq_of_mem hMd
            have hline' : line (Sum.inl w : SpreadCompletion X) (Sum.inr d) =
                (hAP.barLine M hM).1 :=
              (hAP.barLine M hM).2.line_eq (Or.inr ⟨w, hwM, rfl⟩)
                (Or.inl (congrArg Sum.inr hMdir.symm)) (fun e => nomatch e)
            rw [hline']
            have hΦM : Φ '' M = M := by
              have hΦL_eq : Φ '' L = L := by
                ext u; simp only [Set.mem_image]
                exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
                  fun hu => ⟨u, hu, hΦL hu⟩⟩
              have hΦM_par : IsParallel (Φ '' M) M := by
                have h1 : IsParallel (Φ '' M) (Φ '' L) :=
                  Φ.isParallel_image (((hAP.mem_direction_iff hL).mp hMd).2)
                rw [hΦL_eq] at h1
                exact isParallel_trans_lines_of_isProaffine_of_isRegular
                  (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                  ((Φ.isLine_image_iff M).mpr hM) hL hM h1
                  (isParallel_symm (((hAP.mem_direction_iff hL).mp hMd).2))
              by_cases hΦw : Φ w = w
              · exact (isParallel_iff_eq_of_inter_nonempty
                  (isFlat_of_isLine ((Φ.isLine_image_iff M).mpr hM)) (isFlat_of_isLine hM)
                  ⟨w, ⟨w, hwM, hΦw⟩, hwM⟩).mp hΦM_par
              · have hHyp : IsHyperfixed Φ := ⟨L, (hAP.isHyperplane_iff_isLine L).mpr hL, hΦL⟩
                have hPar := hHyp.isParacentral_of_isAffine hAP.isAffine hAP.isRegular hAP.2.ge
                have hpar_wx : IsParallel (line w (Φ w)) (line x (Φ x)) :=
                  hPar (line w (Φ w)) ⟨w, hΦw, rfl⟩ (line x (Φ x))
                    ⟨x, fun e => hxy (hΦx.symm.trans e).symm, rfl⟩
                have hpar_xL : IsParallel (line x (Φ x)) L := by
                  rw [hΦx]; exact (hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ hL).mpr (Or.inr hdisj)
                have hpar_wM : IsParallel (line w (Φ w)) M :=
                  isParallel_trans_lines_of_isProaffine_of_isRegular
                    (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                    ⟨w, Φ w, Ne.symm hΦw, rfl⟩ hL hM
                    (isParallel_trans_lines_of_isProaffine_of_isRegular
                      (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular
                      ⟨w, Φ w, Ne.symm hΦw, rfl⟩
                      ⟨x, Φ x, by rw [hΦx]; exact hxy, rfl⟩ hL hpar_wx hpar_xL)
                    (isParallel_symm (((hAP.mem_direction_iff hL).mp hMd).2))
                have hΦwM : Φ w ∈ M :=
                  ((isParallel_iff_eq_of_inter_nonempty (isFlat_line w (Φ w)) (isFlat_of_isLine hM)
                    ⟨w, refl_left _ _, hwM⟩).mp hpar_wM) ▸ refl_right w (Φ w)
                exact (isParallel_iff_eq_of_inter_nonempty
                  (isFlat_of_isLine ((Φ.isLine_image_iff M).mpr hM)) (isFlat_of_isLine hM)
                  ⟨Φ w, ⟨w, hwM, rfl⟩, hΦwM⟩).mp hΦM_par
            ext q; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
            constructor
            · rintro ⟨u, rfl | ⟨v, hvM, rfl⟩, rfl⟩
              · rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hM]
                exact Or.inl (congrArg Sum.inr
                  ((hAP.direction_eq_iff _ hM).mpr (by rw [hΦM]; exact isParallel_refl M)))
              · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨Φ v, hΦM ▸ ⟨v, hvM, rfl⟩, rfl⟩
            · rintro (rfl | ⟨v, hvM, rfl⟩)
              · refine ⟨Sum.inr (hAP.direction hM), Or.inl rfl, ?_⟩
                rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hM]
                exact congrArg Sum.inr
                  ((hAP.direction_eq_iff _ hM).mpr (by rw [hΦM]; exact isParallel_refl M))
              · obtain ⟨u, huM, rfl⟩ : v ∈ Φ '' M := hΦM.symm ▸ hvM
                exact ⟨Sum.inl u, Or.inr ⟨u, huM, rfl⟩, hAP.extendToSpread_inl Φ u⟩
        · rintro q (rfl | ⟨u, huL, rfl⟩)
          · change hAP.extendToSpread Φ (Sum.inr (hAP.direction hL)) = Sum.inr (hAP.direction hL)
            rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hL]
            have hΦL_eq : Φ '' L = L := by
              ext u; simp only [Set.mem_image]
              exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
                fun hu => ⟨u, hu, hΦL hu⟩⟩
            exact congrArg Sum.inr
              ((hAP.direction_eq_iff _ hL).mpr (by rw [hΦL_eq]; exact isParallel_refl L))
          · exact (hAP.extendToSpread_inl Φ u).trans (congrArg Sum.inl (hΦL huL))

/-- Equivalence 3: `(Sum.inl p, horizonLine) ∈ LB(SpreadCompletion X) ↔ p ∈ centralTrace X`. -/
theorem IsAffinePlane.mem_lenzBarlottiFigure_pt_horizon_iff (hAP : IsAffinePlane X) (p : X) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    (Sum.inl p, hAP.horizonLine) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔
      p ∈ centralTrace X := by
  let := spreadCompletionLiner hAP.isKRanked_three
  constructor
  · intro htr x hxp y hyl hyp
    have hy_px : (Sum.inl y : SpreadCompletion X) ∈ line (Sum.inl p) (Sum.inl x) :=
      (hAP.spreadCompletion_L_inl_iff _ _ _).mpr hyl
    obtain ⟨A, hA, hAx⟩ := htr (Sum.inl x) (Sum.inl y)
      (fun | Or.inl e => hxp (Sum.inl.inj e) | Or.inr ⟨_, hd⟩ => nomatch hd)
      hy_px
      (fun | Or.inl e => hyp (Sum.inl.inj e) | Or.inr ⟨_, hd⟩ => nomatch hd)
    have hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1 := by
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨w, hw, hwz⟩ => by rw [← hwz, hA.2 hw]; exact hw, fun hz => ⟨z, hz, hA.2 hz⟩⟩
    let C := hAP.restrictToAffine A hH
    have hCp : IsCentre C p := by
      intro z
      ext w; simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine (hAP.spreadCompletion_L_inl_iff _ _ _).mp ?_
        rw [hAP.restrictToAffine_spec A hH u]
        have : A (Sum.inl u) ∈ A '' line (Sum.inl z) (Sum.inl p) :=
          ⟨Sum.inl u, (hAP.spreadCompletion_L_inl_iff z u p).mpr hu, rfl⟩
        rwa [hA.1 (Sum.inl z)] at this
      · intro hw
        have h1 : (Sum.inl w : SpreadCompletion X) ∈ A '' line (Sum.inl z) (Sum.inl p) := by
          rw [hA.1 (Sum.inl z)]; exact (hAP.spreadCompletion_L_inl_iff z w p).mpr hw
        obtain ⟨u, hu, huw⟩ := h1
        cases u with
        | inr d =>
          have hmem : A (Sum.inr d) ∈ (hAP.horizonLine).1 := hH ▸ ⟨Sum.inr d, ⟨d, rfl⟩, rfl⟩
          rw [huw] at hmem; rcases hmem with ⟨d', hd'⟩; exact nomatch hd'
        | inl v =>
          exact ⟨v, (hAP.spreadCompletion_L_inl_iff z v p).mp hu,
            Sum.inl.inj ((hAP.restrictToAffine_spec A hH v).trans huw)⟩
    have hCdil : ∀ L : Set X, IsLine L → IsParallel (C.toFun '' L) L := by
      intro L hL
      have hCL : IsLine (C.toFun '' L) := (C.isLine_image_iff L).mpr hL
      obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
      have hLs : IsSpreadingLine L :=
        Boundary.isSpreadingLine_of_mem _ (hAP.mem_direction_self hL)
      have hCLs : IsSpreadingLine (C.toFun '' L) :=
        Boundary.isSpreadingLine_of_mem _ (hAP.mem_direction_self hCL)
      let d := Boundary.ofSpreading hLs
      let d' := Boundary.ofSpreading hCLs
      have hΛ₀_eq : line (Sum.inl a : SpreadCompletion X) (Sum.inl b) =
          insert (Sum.inr d : SpreadCompletion X) (Sum.inl '' L) :=
        (spreadCompletion_line_of_isSpreadingLine _ hLs).line_eq
          (Or.inr ⟨a, haL, rfl⟩) (Or.inr ⟨b, hbL, rfl⟩) (fun e => hab (Sum.inl.inj e))
      have hΛ₁_eq : line (Sum.inl (C.toFun a) : SpreadCompletion X) (Sum.inl (C.toFun b)) =
          insert (Sum.inr d' : SpreadCompletion X) (Sum.inl '' (C.toFun '' L)) :=
        (spreadCompletion_line_of_isSpreadingLine _ hCLs).line_eq
          (Or.inr ⟨C.toFun a, ⟨a, haL, rfl⟩, rfl⟩)
          (Or.inr ⟨C.toFun b, ⟨b, hbL, rfl⟩, rfl⟩)
          (fun e => hab (C.injective (Sum.inl.inj e)))
      have hfix : A.toFun (Sum.inr d) = Sum.inr d := hA.2 ⟨d, rfl⟩
      have hd_mem : (Sum.inr d : SpreadCompletion X) ∈
          insert (Sum.inr d' : SpreadCompletion X) (Sum.inl '' (C.toFun '' L)) := by
        rw [← hΛ₁_eq, hAP.restrictToAffine_spec A hH a,
          hAP.restrictToAffine_spec A hH b, ← hfix]
        refine A.map_L_iff.mpr ?_
        change (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl b)
        rw [hΛ₀_eq]
        exact Set.mem_insert _ _
      rcases hd_mem with hd_eq | ⟨_, _, hne⟩
      · refine (hAP.direction_eq_iff hCL hL).mp ?_
        have h1 : hAP.direction hCL = d' :=
          Boundary.eq_of_mem_mem (hAP.mem_direction_self hCL) (Boundary.mem_ofSpreading hCLs)
        have h2 : hAP.direction hL = d :=
          Boundary.eq_of_mem_mem (hAP.mem_direction_self hL) (Boundary.mem_ofSpreading hLs)
        rw [h1, h2, Sum.inr.inj hd_eq]
      · exact nomatch hne
    exact ⟨C, hCdil, hCp.apply_self, Sum.inl.inj ((hAP.restrictToAffine_spec A hH x).trans hAx)⟩
  · intro hp a b ha hba hb
    cases a with
    | inr d => exact absurd (Or.inr ⟨d, rfl⟩) ha
    | inl x =>
      cases b with
      | inr d => exact absurd (Or.inr ⟨d, rfl⟩) hb
      | inl y =>
        have hxp : x ≠ p := fun e => ha (Or.inl (congrArg Sum.inl e))
        have hyp : y ≠ p := fun e => hb (Or.inl (congrArg Sum.inl e))
        by_cases hxy : x = y
        · exact ⟨1, (autCentralAxial _ _ _).one_mem, congrArg Sum.inl hxy⟩
        obtain ⟨C, hC_dil, hCp, hCx⟩ :=
          hp x hxp y ((hAP.spreadCompletion_L_inl_iff p y x).mp hba) hyp
        have hC_dir : ∀ d : Boundary X, C.mapBoundary d = d := by
          intro d
          obtain ⟨L, ⟨hLd, -⟩, -⟩ := d.isSpread.2 p
          have hL : IsLine L := d.isSpread.1 L hLd
          rw [← hAP.direction_eq_of_mem hLd, C.mapBoundary_direction hAP hL]
          exact (hAP.direction_eq_iff _ hL).mpr (hC_dil L hL)
        have hC_centre_p : IsCentre C p := by
          intro z
          by_cases hzp : z = p
          · subst hzp
            rw [line_self, Set.image_singleton, hCp]
          · have hL : IsLine (line z p) := ⟨z, p, hzp, rfl⟩
            have hCL : IsLine (C.toFun '' line z p) := (C.isLine_image_iff _).mpr hL
            exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hCL) (isFlat_of_isLine hL)
              ⟨p, ⟨p, refl_right z p, hCp⟩, refl_right z p⟩).mp (hC_dil _ hL)
        refine ⟨hAP.extendToSpread C, ⟨?_, ?_⟩,
          (hAP.extendToSpread_inl C x).trans (congrArg Sum.inl hCx)⟩
        · intro z
          cases z with
          | inr d =>
            obtain ⟨L, ⟨hLd, hpL⟩, -⟩ := d.isSpread.2 p
            have hL : IsLine L := d.isSpread.1 L hLd
            have hdir : hAP.direction hL = d := hAP.direction_eq_of_mem hLd
            have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl p) = (hAP.barLine L hL).1 :=
              (hAP.barLine L hL).2.line_eq (Or.inl (congrArg Sum.inr hdir.symm))
                (Or.inr ⟨p, hpL, rfl⟩) (fun e => nomatch e)
            rw [hline]
            have hCL : C '' L = L := by
              obtain ⟨q, hqL, hqp⟩ := hL.exists_ne p
              rw [← hL.line_eq hqL hpL hqp]; exact hC_centre_p q
            ext w; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
            constructor
            · rintro ⟨u, rfl | ⟨v, hvL, rfl⟩, rfl⟩
              · rw [hAP.extendToSpread_inr, hC_dir]; exact Or.inl rfl
              · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨C v, hCL ▸ ⟨v, hvL, rfl⟩, rfl⟩
            · rintro (rfl | ⟨v, hvL, rfl⟩)
              · exact ⟨Sum.inr (hAP.direction hL), Or.inl rfl,
                  by rw [hAP.extendToSpread_inr, hC_dir]⟩
              · obtain ⟨u, huL, rfl⟩ : v ∈ C '' L := hCL.symm ▸ hvL
                exact ⟨Sum.inl u, Or.inr ⟨u, huL, rfl⟩, hAP.extendToSpread_inl C u⟩
          | inl w =>
            by_cases hwp : w = p
            · rw [hwp, line_self, Set.image_singleton, hAP.extendToSpread_inl, hCp]
            · have hL : IsLine (line w p) := ⟨w, p, hwp, rfl⟩
              have hline : line (Sum.inl w : SpreadCompletion X) (Sum.inl p) =
                  (hAP.barLine (line w p) hL).1 :=
                (hAP.barLine (line w p) hL).2.line_eq (Or.inr ⟨w, refl_left w p, rfl⟩)
                  (Or.inr ⟨p, refl_right w p, rfl⟩) (fun e => hwp (Sum.inl.inj e))
              rw [hline]
              have hCL : C '' line w p = line w p := hC_centre_p w
              ext u; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
              constructor
              · rintro ⟨v, rfl | ⟨v', hv', rfl⟩, rfl⟩
                · rw [hAP.extendToSpread_inr, hC_dir]; exact Or.inl rfl
                · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨C v', hCL ▸ ⟨v', hv', rfl⟩, rfl⟩
              · rintro (rfl | ⟨v', hv', rfl⟩)
                · exact ⟨Sum.inr (hAP.direction hL), Or.inl rfl,
                    by rw [hAP.extendToSpread_inr, hC_dir]⟩
                · obtain ⟨v, hv, rfl⟩ : v' ∈ C '' line w p := hCL.symm ▸ hv'
                  exact ⟨Sum.inl v, Or.inr ⟨v, hv, rfl⟩, hAP.extendToSpread_inl C v⟩
        · rintro _ ⟨d, rfl⟩
          change hAP.extendToSpread C (Sum.inr d) = Sum.inr d
          rw [hAP.extendToSpread_inr, hC_dir]

/-- Equivalence 4: for `L ∉ d.1`,
`(Sum.inr d, barLine L hL) ∈ LB(SpreadCompletion X) ↔ (d, L) ∈ hyperscaleTrace X`. -/
theorem IsAffinePlane.mem_lenzBarlottiFigure_dir_barLine_ne_iff (hAP : IsAffinePlane X)
    {d : Boundary X} {L : Set X} (hL : IsLine L) (hLd : L ∉ d.1) :
    letI := spreadCompletionLiner hAP.isKRanked_three
    (Sum.inr d, hAP.barLine L hL) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔
      (d, L) ∈ hyperscaleTrace X := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hddL : d ≠ hAP.direction hL := fun e => hLd (e ▸ hAP.mem_direction_self hL)
  constructor
  · intro htr
    refine ⟨hL, hLd, fun D hDd x hxD y hyD hxL hyL => ?_⟩
    by_cases hxy : x = y
    · exact ⟨1, hxy, fun _ _ => rfl⟩
    have hD : IsLine D := d.isSpread.1 D hDd
    have hDdir : hAP.direction hD = d := hAP.direction_eq_of_mem hDd
    have hy_dx : (Sum.inl y : SpreadCompletion X) ∈ line (Sum.inr d) (Sum.inl x) := by
      have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = (hAP.barLine D hD).1 :=
        (hAP.barLine D hD).2.line_eq (Or.inl (congrArg Sum.inr hDdir.symm))
          (Or.inr ⟨x, hxD, rfl⟩) (fun e => nomatch e)
      rw [hline]; exact Or.inr ⟨y, hyD, rfl⟩
    obtain ⟨A, hA, hAx⟩ := htr (Sum.inl x) (Sum.inl y)
      (fun | Or.inl e => nomatch e | Or.inr h1 => hxL ((hAP.mem_barLine_inl_iff hL x).mp h1))
      hy_dx
      (fun | Or.inl e => nomatch e | Or.inr h1 => hyL ((hAP.mem_barLine_inl_iff hL y).mp h1))
    have hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1 := by
      have hline : line (Sum.inr (hAP.direction hL) : SpreadCompletion X) (Sum.inr d) =
          (hAP.horizonLine).1 :=
        hAP.isLine_horizon.line_eq ⟨_, rfl⟩ ⟨d, rfl⟩ (fun e => hddL (Sum.inr.inj e).symm)
      rw [← hline]; exact hA.1 (Sum.inr (hAP.direction hL))
    refine ⟨hAP.restrictToAffine A hH,
      Sum.inl.inj ((hAP.restrictToAffine_spec A hH x).trans hAx), fun w hwL => ?_⟩
    exact Sum.inl.inj ((hAP.restrictToAffine_spec A hH w).trans
      (hA.2 (Or.inr ⟨w, hwL, rfl⟩)))
  · intro hhs a b ha hba hb
    cases a with
    | inr d' =>
      have hd'd : d' ≠ d := fun e => ha (Or.inl (congrArg Sum.inr e))
      have hd'L : d' ≠ hAP.direction hL := fun e => ha (Or.inr (Or.inl (congrArg Sum.inr e)))
      have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inr d') = (hAP.horizonLine).1 :=
        hAP.isLine_horizon.line_eq ⟨d, rfl⟩ ⟨d', rfl⟩ (fun e => hd'd (Sum.inr.inj e).symm)
      rw [hline] at hba
      obtain ⟨d'', rfl⟩ := hba
      have hd''d : d'' ≠ d := fun e => hb (Or.inl (congrArg Sum.inr e))
      have hd''L : d'' ≠ hAP.direction hL := fun e => hb (Or.inr (Or.inl (congrArg Sum.inr e)))
      obtain ⟨o, hoL, -, -, -⟩ := hL.exists_two_ne
      obtain ⟨L₁, ⟨hL₁d', hoL₁⟩, -⟩ := d'.isSpread.2 o
      obtain ⟨L₂, ⟨hL₂d'', hoL₂⟩, -⟩ := d''.isSpread.2 o
      obtain ⟨x, hxL₁, hxo⟩ := (d'.isSpread.1 L₁ hL₁d').exists_ne o
      have hxL : x ∉ L := fun h => hxo (by
        have heq := (d'.isSpread.1 L₁ hL₁d').eq_of_mem_two hL hoL₁ hxL₁ hoL h hxo.symm
        exact False.elim (hd'L (Boundary.eq_of_mem_mem hL₁d' (heq ▸ hAP.mem_direction_self hL))))
      obtain ⟨D, ⟨hDd, hxD⟩, -⟩ := d.isSpread.2 x
      have hpar_not : ¬ IsParallel D L₂ := fun hpar => hd''d
        ((hAP.direction_eq_of_mem hL₂d'').symm.trans
          (((hAP.direction_eq_iff (d.isSpread.1 D hDd)
          (d''.isSpread.1 L₂ hL₂d'')).mpr hpar).symm.trans
            (hAP.direction_eq_of_mem hDd)))
      have hinter : (D ∩ L₂).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact hpar_not ((hAP.isParallel_iff (d.isSpread.1 D hDd) (d''.isSpread.1 L₂ hL₂d'')).mpr
          (Or.inr hemp))
      obtain ⟨y, hyD, hyL₂⟩ := hinter
      have hyL : y ∉ L := fun h => by
        have hyo : y = o := by
          by_contra hne
          have heq := (d''.isSpread.1 L₂ hL₂d'').eq_of_mem_two hL hoL₂ hyL₂ hoL h (Ne.symm hne)
          exact hd''L (Boundary.eq_of_mem_mem hL₂d'' (heq ▸ hAP.mem_direction_self hL))
        have hxD_L : D = L₁ := by
          -- `o ∈ D` and `x ∈ D` with `o, x ∈ L₁`, so `D = L₁`, contradicting `d ≠ d'`
          exact (d.isSpread.1 D hDd).eq_of_mem_two (d'.isSpread.1 L₁ hL₁d')
            (hyo ▸ hyD) hxD hoL₁ hxL₁ hxo.symm
        exact hd'd (Boundary.eq_of_mem_mem hL₁d' (hxD_L ▸ hDd))
      obtain ⟨Φ, hΦx, hΦL⟩ := hhs.2.2 D hDd x hxD y hyD hxL hyL
      have hΦo : Φ o = o := hΦL hoL
      have hΦL₁ : Φ '' L₁ = L₂ := by
        rw [← (d'.isSpread.1 L₁ hL₁d').line_eq hoL₁ hxL₁ hxo.symm, Φ.image_line, hΦo, hΦx]
        exact (d''.isSpread.1 L₂ hL₂d'').line_eq hoL₂ hyL₂ (fun e => hyL (e ▸ hoL))
      have hΦ_d : Φ.mapBoundary d = d := by
        have hD : IsLine D := d.isSpread.1 D hDd
        have hpar_D : ¬ IsParallel D L := fun hpar => hddL
          ((hAP.direction_eq_of_mem hDd).symm.trans ((hAP.direction_eq_iff hD hL).mpr hpar))
        have hinter_DL : (D ∩ L).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hpar_D ((hAP.isParallel_iff hD hL).mpr (Or.inr hemp))
        obtain ⟨q, hqD, hqL⟩ := hinter_DL
        have hqx : q ≠ x := fun e => hxL (e ▸ hqL)
        have hΦD : Φ '' D = D := by
          conv_lhs => rw [← hD.line_eq hqD hxD hqx, Φ.image_line, hΦL hqL, hΦx]
          exact hD.line_eq hqD hyD (fun e => hyL (e ▸ hqL))
        rw [← hAP.direction_eq_of_mem hDd, Φ.mapBoundary_direction hAP hD]
        exact (hAP.direction_eq_iff _ hD).mpr (by rw [hΦD]; exact isParallel_refl D)
      refine ⟨hAP.extendToSpread Φ, ⟨?_, ?_⟩, ?_⟩
      · intro z
        cases z with
        | inr d₀ =>
          by_cases hd₀d : d₀ = d
          · rw [hd₀d, line_self, Set.image_singleton, hAP.extendToSpread_inr, hΦ_d]
          · have hline' : line (Sum.inr d₀ : SpreadCompletion X) (Sum.inr d) =
                (hAP.horizonLine).1 :=
              hAP.isLine_horizon.line_eq ⟨d₀, rfl⟩ ⟨d, rfl⟩ (fun e => hd₀d (Sum.inr.inj e))
            rw [hline']; exact hAP.extendToSpread_horizon Φ
        | inl w =>
          obtain ⟨M, ⟨hMd, hwM⟩, -⟩ := d.isSpread.2 w
          have hM : IsLine M := d.isSpread.1 M hMd
          have hMdir : hAP.direction hM = d := hAP.direction_eq_of_mem hMd
          have hline' : line (Sum.inl w : SpreadCompletion X) (Sum.inr d) =
              (hAP.barLine M hM).1 :=
            (hAP.barLine M hM).2.line_eq (Or.inr ⟨w, hwM, rfl⟩)
              (Or.inl (congrArg Sum.inr hMdir.symm)) (fun e => nomatch e)
          rw [hline']
          have hΦM : Φ '' M = M := by
            have hpar_M : ¬ IsParallel M L := fun hpar => hddL
              ((hAP.direction_eq_of_mem hMd).symm.trans ((hAP.direction_eq_iff hM hL).mpr hpar))
            have hinter_ML : (M ∩ L).Nonempty := by
              by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
              exact hpar_M ((hAP.isParallel_iff hM hL).mpr (Or.inr hemp))
            obtain ⟨q, hqM, hqL⟩ := hinter_ML
            have hΦM_par : IsParallel (Φ '' M) M := by
              have h1 := Φ.mapBoundary_direction hAP hM
              rw [hMdir, hΦ_d, ← hMdir] at h1
              exact (hAP.direction_eq_iff _ hM).mp h1.symm
            exact (isParallel_iff_eq_of_inter_nonempty
              (isFlat_of_isLine ((Φ.isLine_image_iff M).mpr hM)) (isFlat_of_isLine hM)
              ⟨q, ⟨q, hqM, hΦL hqL⟩, hqM⟩).mp hΦM_par
          ext u; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
          constructor
          · rintro ⟨v, rfl | ⟨v', hv', rfl⟩, rfl⟩
            · rw [hAP.extendToSpread_inr, hMdir, hΦ_d]; exact Or.inl rfl
            · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨Φ v', hΦM ▸ ⟨v', hv', rfl⟩, rfl⟩
          · rintro (rfl | ⟨v', hv', rfl⟩)
            · exact ⟨Sum.inr (hAP.direction hM), Or.inl rfl,
                by rw [hAP.extendToSpread_inr, hMdir, hΦ_d]⟩
            · obtain ⟨v, hv, rfl⟩ : v' ∈ Φ '' M := hΦM.symm ▸ hv'
              exact ⟨Sum.inl v, Or.inr ⟨v, hv, rfl⟩, hAP.extendToSpread_inl Φ v⟩
      · rintro q (rfl | ⟨u, huL, rfl⟩)
        · change hAP.extendToSpread Φ (Sum.inr (hAP.direction hL)) = Sum.inr (hAP.direction hL)
          rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hL]
          have hΦL_eq : Φ '' L = L := by
            ext u; simp only [Set.mem_image]
            exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
              fun hu => ⟨u, hu, hΦL hu⟩⟩
          exact congrArg Sum.inr
            ((hAP.direction_eq_iff _ hL).mpr (by rw [hΦL_eq]; exact isParallel_refl L))
        · exact (hAP.extendToSpread_inl Φ u).trans (congrArg Sum.inl (hΦL huL))
      · rw [hAP.extendToSpread_inr]
        have h1 : Φ.mapBoundary d' = d'' := by
          rw [← hAP.direction_eq_of_mem hL₁d', Φ.mapBoundary_direction hAP (d'.isSpread.1 L₁ hL₁d')]
          exact hAP.direction_eq_of_mem (hΦL₁ ▸ hL₂d'')
        rw [h1]
    | inl x =>
      cases b with
      | inr d' =>
        obtain ⟨D, ⟨hDd, hxD⟩, -⟩ := d.isSpread.2 x
        have hD : IsLine D := d.isSpread.1 D hDd
        have hDdir : hAP.direction hD = d := hAP.direction_eq_of_mem hDd
        have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = (hAP.barLine D hD).1 :=
          (hAP.barLine D hD).2.line_eq (Or.inl (congrArg Sum.inr hDdir.symm))
            (Or.inr ⟨x, hxD, rfl⟩) (fun e => nomatch e)
        rw [hline] at hba
        have hd'd : d' = d := hDdir ▸ (hAP.mem_barLine_inr_iff hD d').mp hba
        exact absurd (Or.inl (congrArg Sum.inr hd'd)) hb
      | inl y =>
        by_cases hxy : x = y
        · exact ⟨1, (autCentralAxial _ _ _).one_mem, congrArg Sum.inl hxy⟩
        have hxL : x ∉ L := fun h => ha (Or.inr ((hAP.mem_barLine_inl_iff hL x).mpr h))
        have hyL : y ∉ L := fun h => hb (Or.inr ((hAP.mem_barLine_inl_iff hL y).mpr h))
        obtain ⟨D, ⟨hDd, hxD⟩, -⟩ := d.isSpread.2 x
        have hD : IsLine D := d.isSpread.1 D hDd
        have hDdir : hAP.direction hD = d := hAP.direction_eq_of_mem hDd
        have hline : line (Sum.inr d : SpreadCompletion X) (Sum.inl x) = (hAP.barLine D hD).1 :=
          (hAP.barLine D hD).2.line_eq (Or.inl (congrArg Sum.inr hDdir.symm))
            (Or.inr ⟨x, hxD, rfl⟩) (fun e => nomatch e)
        have hyD : y ∈ D := (hAP.mem_barLine_inl_iff hD y).mp (hline ▸ hba)
        obtain ⟨Φ, hΦx, hΦL⟩ := hhs.2.2 D hDd x hxD y hyD hxL hyL
        have hΦ_d : Φ.mapBoundary d = d := by
          have hpar_D : ¬ IsParallel D L := fun hpar => hddL
            ((hAP.direction_eq_of_mem hDd).symm.trans ((hAP.direction_eq_iff hD hL).mpr hpar))
          have hinter_DL : (D ∩ L).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hpar_D ((hAP.isParallel_iff hD hL).mpr (Or.inr hemp))
          obtain ⟨q, hqD, hqL⟩ := hinter_DL
          have hΦD : Φ '' D = D := by
            conv_lhs =>
              rw [← hD.line_eq hqD hxD (fun e => hxL (e ▸ hqL)), Φ.image_line, hΦL hqL, hΦx]
            exact hD.line_eq hqD hyD (fun e => hyL (e ▸ hqL))
          rw [← hAP.direction_eq_of_mem hDd, Φ.mapBoundary_direction hAP hD]
          exact (hAP.direction_eq_iff _ hD).mpr (by rw [hΦD]; exact isParallel_refl D)
        refine ⟨hAP.extendToSpread Φ, ⟨?_, ?_⟩,
          (hAP.extendToSpread_inl Φ x).trans (congrArg Sum.inl hΦx)⟩
        · intro z
          cases z with
          | inr d₀ =>
            by_cases hd₀d : d₀ = d
            · rw [hd₀d, line_self, Set.image_singleton, hAP.extendToSpread_inr, hΦ_d]
            · have hline' : line (Sum.inr d₀ : SpreadCompletion X) (Sum.inr d) =
                  (hAP.horizonLine).1 :=
                hAP.isLine_horizon.line_eq ⟨d₀, rfl⟩ ⟨d, rfl⟩ (fun e => hd₀d (Sum.inr.inj e))
              rw [hline']; exact hAP.extendToSpread_horizon Φ
          | inl w =>
            obtain ⟨M, ⟨hMd, hwM⟩, -⟩ := d.isSpread.2 w
            have hM : IsLine M := d.isSpread.1 M hMd
            have hMdir : hAP.direction hM = d := hAP.direction_eq_of_mem hMd
            have hline' : line (Sum.inl w : SpreadCompletion X) (Sum.inr d) =
                (hAP.barLine M hM).1 :=
              (hAP.barLine M hM).2.line_eq (Or.inr ⟨w, hwM, rfl⟩)
                (Or.inl (congrArg Sum.inr hMdir.symm)) (fun e => nomatch e)
            rw [hline']
            have hΦM : Φ '' M = M := by
              have hpar_M : ¬ IsParallel M L := fun hpar => hddL
                ((hAP.direction_eq_of_mem hMd).symm.trans ((hAP.direction_eq_iff hM hL).mpr hpar))
              have hinter_ML : (M ∩ L).Nonempty := by
                by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
                exact hpar_M ((hAP.isParallel_iff hM hL).mpr (Or.inr hemp))
              obtain ⟨q, hqM, hqL⟩ := hinter_ML
              have hΦM_par : IsParallel (Φ '' M) M := by
                have h1 := Φ.mapBoundary_direction hAP hM
                rw [hMdir, hΦ_d, ← hMdir] at h1
                exact (hAP.direction_eq_iff _ hM).mp h1.symm
              exact (isParallel_iff_eq_of_inter_nonempty
                (isFlat_of_isLine ((Φ.isLine_image_iff M).mpr hM)) (isFlat_of_isLine hM)
                ⟨q, ⟨q, hqM, hΦL hqL⟩, hqM⟩).mp hΦM_par
            ext u; simp only [Set.mem_image, IsAffinePlane.barLine, Set.mem_insert_iff]
            constructor
            · rintro ⟨v, rfl | ⟨v', hv', rfl⟩, rfl⟩
              · rw [hAP.extendToSpread_inr, hMdir, hΦ_d]; exact Or.inl rfl
              · rw [hAP.extendToSpread_inl]; exact Or.inr ⟨Φ v', hΦM ▸ ⟨v', hv', rfl⟩, rfl⟩
            · rintro (rfl | ⟨v', hv', rfl⟩)
              · exact ⟨Sum.inr (hAP.direction hM), Or.inl rfl,
                  by rw [hAP.extendToSpread_inr, hMdir, hΦ_d]⟩
              · obtain ⟨v, hv, rfl⟩ : v' ∈ Φ '' M := hΦM.symm ▸ hv'
                exact ⟨Sum.inl v, Or.inr ⟨v, hv, rfl⟩, hAP.extendToSpread_inl Φ v⟩
        · rintro q (rfl | ⟨u, huL, rfl⟩)
          · change hAP.extendToSpread Φ (Sum.inr (hAP.direction hL)) = Sum.inr (hAP.direction hL)
            rw [hAP.extendToSpread_inr, Φ.mapBoundary_direction hAP hL]
            have hΦL_eq : Φ '' L = L := by
              ext u; simp only [Set.mem_image]
              exact ⟨fun ⟨v, hv, hvu⟩ => by rw [← hvu, hΦL hv]; exact hv,
                fun hu => ⟨u, hu, hΦL hu⟩⟩
            exact congrArg Sum.inr
              ((hAP.direction_eq_iff _ hL).mpr (by rw [hΦL_eq]; exact isParallel_refl L))
          · exact (hAP.extendToSpread_inl Φ u).trans (congrArg Sum.inl (hΦL huL))

end SpreadBridge

end Liner
