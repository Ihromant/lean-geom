import LeanGeom.Liner.AffineClassifications.Basic

/-!
# Shear and Central Classifications of Affine Planes (§33.2–§33.3)

This file formalizes Sections 33.2 and 33.3 of Chapter 33:

- §33.2: `IsShearLine`, `shearTrace`, `shearRank` (Def 33.2.1),
  Example 33.2.2 (`isVertShear_iff_mem_shearTrace`, `isHorizShear_iff_mem_shearTrace`,
  `isShearLiner_iff_shearTrace_eq_allLines`),
  Theorem 33.2.3 (`shearTrace_cases`).
- §33.3: `centralTrace`, `centralRank` (Def 33.3.1),
  Example 33.3.3 (`isHomocentral_iff_mem_centralTrace`),
  Example 33.3.4 (`isDilationLiner_iff_centralTrace_eq_univ`),
  Theorem 33.3.5 (`centralTrace_cases`),
  Theorem 33.3.6 (`coordinatized_homocentral_iff`,
  `coordinatized_linear_leftDistrib_assoc_iff`, `coordinatized_linear_distrib_assoc_iff`).
-/

namespace Liner

open scoped Cardinal

universe u

section Helpers

variable {X : Type u} [Liner X]

/-- In an affine plane, hyperplanes are precisely lines. -/
lemma IsAffinePlane.isHyperplane_iff_isLine (hAP : IsAffinePlane X) (L : Set X) :
    IsHyperplane L Set.univ ↔ IsLine L := by
  have hEx : HasKExchange X (rank (Set.univ : Set X)) := by
    rw [hAP.isPlaneLiner, ← isKRanked_iff_hasKExchange]
    exact hAP.isKRanked_three
  constructor
  · intro hH
    have hrr : relRank L Set.univ = 1 := relRank_eq_one_of_isHyperplane hH
    have hsum : rank (Set.univ : Set X) = rank L + relRank L Set.univ :=
      rank_eq_add_relRank (by rw [flatHull_eq_self isFlat_univ]; exact Set.subset_univ _) hEx
    rw [hAP.isPlaneLiner, hrr] at hsum
    have hrk : rank L = 2 := by
      have h21 : (3 : Cardinal.{u}) = 2 + 1 := by norm_num
      rw [h21] at hsum
      exact (cardinal_add_right_cancel hsum (Or.inl Cardinal.natCast_lt_aleph0)).symm
    exact (isLine_iff_isFlat_and_rank_eq_two L).mpr ⟨hH.1, hrk⟩
  · intro hL
    have hF : IsFlat L := isFlat_of_isLine hL
    have hrkL : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    have hsum : rank (Set.univ : Set X) = rank L + relRank L Set.univ :=
      rank_eq_add_relRank (by rw [flatHull_eq_self isFlat_univ]; exact Set.subset_univ _) hEx
    rw [hAP.isPlaneLiner, hrkL] at hsum
    have hrr : relRank L Set.univ = 1 := by
      have h21 : (3 : Cardinal.{u}) = 2 + 1 := by norm_num
      rw [h21] at hsum
      exact (cardinal_add_left_cancel hsum (Or.inl Cardinal.natCast_lt_aleph0)).symm
    exact isHyperplane_of_relRank_eq_one isFlat_univ hF (Set.subset_univ L)
      (hAP.isPlaneLiner ▸ hAP.isKRanked_three) hrr

/-- Swapping the horizontal and vertical unit points of an affine base. -/
def AffineBase.swap (B : AffineBase X) : AffineBase X where
  u := B.w
  o := B.o
  w := B.u
  isTriangle := by
    have hset : ({B.w, B.o, B.u} : Set X) = {B.u, B.o, B.w} := by
      ext x; simp [or_comm, or_left_comm]
    unfold IsTriangle
    rw [hset]
    exact B.isTriangle

lemma AffineBase.swap_diunit (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.swap.diunit hAP = B.diunit hAP := by
  have hp : IsParallelogram B.w B.o B.u (B.diunit hAP) := (B.isParallelogram_diunit hAP).cbad
  exact (B.swap.existsUnique_diunit hAP).unique (B.swap.isParallelogram_diunit hAP) hp

lemma AffineBase.isHorizShear_iff_swap_isVertShear (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsHorizShear hAP ↔ B.swap.IsVertShear hAP := by
  unfold AffineBase.IsHorizShear AffineBase.IsVertShear
    AffineBase.IsHorizShearMap AffineBase.IsVertShearMap
  rw [B.swap_diunit hAP]
  rfl

lemma lineFamilyRank_eq_zero_iff (ℬ : Set (Set X)) :
    lineFamilyRank ℬ = 0 ↔ ℬ = ∅ := by
  unfold lineFamilyRank
  split_ifs <;> simp_all

lemma lineFamilyRank_eq_one_iff (ℬ : Set (Set X)) :
    lineFamilyRank ℬ = 1 ↔ ∃ L : Set X, IsLine L ∧ ℬ = {L} := by
  unfold lineFamilyRank
  split_ifs with h0 h1
  · subst h0; simp
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => by norm_num at h, fun h => (h1 h).elim⟩
  · exact ⟨fun h => by norm_num at h, fun h => (h1 h).elim⟩

lemma pointSetRank_eq_zero_iff (A : Set X) :
    pointSetRank A = 0 ↔ A = ∅ := by
  unfold pointSetRank
  split_ifs <;> simp_all

lemma pointSetRank_eq_one_iff (A : Set X) :
    pointSetRank A = 1 ↔ ∃ p : X, A = {p} := by
  unfold pointSetRank
  split_ifs with h0 h1
  · subst h0; simp
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun h => by norm_num at h, fun h => (h1 h).elim⟩
  · exact ⟨fun h => by norm_num at h, fun h => (h1 h).elim⟩

lemma pointSetRank_line {L : Set X} (hL : IsLine L) : pointSetRank L = 2 := by
  unfold pointSetRank
  obtain ⟨a, ha, b, hb, hab⟩ := hL.exists_two_ne
  have hne0 : L ≠ ∅ := fun h => by rw [h] at ha; exact ha
  have hne1 : ¬ ∃ p : X, L = {p} := by
    rintro ⟨p, rfl⟩
    exact hab (ha.trans hb.symm)
  have huniq : ∃! Λ : Set X, IsLine Λ ∧ L ⊆ Λ :=
    ⟨L, ⟨hL, Set.Subset.rfl⟩,
      fun Λ ⟨hΛ, hLΛ⟩ => (hL.eq_of_mem_two hΛ ha hb (hLΛ ha) (hLΛ hb) hab).symm⟩
  simp [hne0, hne1, huniq]

lemma pointSetRank_univ (hAP : IsAffinePlane X) : pointSetRank (Set.univ : Set X) = 3 := by
  unfold pointSetRank
  have h3 : (2 : Cardinal.{u}) < #X := hAP.two_lt_mk
  have : Nonempty X := Cardinal.mk_ne_zero_iff.mp (by intro h; rw [h] at h3; norm_num at h3)
  obtain ⟨o⟩ := ‹Nonempty X›
  have hne0 : (Set.univ : Set X) ≠ ∅ := Set.univ_nonempty.ne_empty
  have hne1 : ¬ ∃ p : X, (Set.univ : Set X) = {p} := by
    rintro ⟨p, hp⟩
    have h1 : #(Set.univ : Set X) = 1 := by rw [hp, Cardinal.mk_singleton]
    rw [Cardinal.mk_univ] at h1
    rw [h1] at h3
    norm_num at h3
  have hne2 : ¬ ∃! L : Set X, IsLine L ∧ L = Set.univ := by
    rintro ⟨L, ⟨hL, heq⟩, _⟩
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← heq]; exact ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    rw [hAP.isPlaneLiner] at h2
    norm_num at h2
  simp [hne0, hne1, hne2]

lemma one_le_pointSetRank_iff (A : Set X) : 1 ≤ pointSetRank A ↔ A.Nonempty := by
  rw [Set.nonempty_iff_ne_empty, ne_eq, ← pointSetRank_eq_zero_iff]
  omega

end Helpers

/-! ### §33.2 The shear classification of affine planes -/

section ShearClassification

variable {X : Type u} [Liner X]

/-- Definition 33.2.1: A line `L` in an affine plane `X` is a shear line if for every
`x, y ∈ X` with `line x y ∩ L = ∅`, there exists an automorphism `A` of `X` with `A x = y`
and `L ⊆ fixSet A`. -/
def IsShearLine (L : Set X) : Prop :=
  IsLine L ∧ ∀ x y : X, line x y ∩ L = ∅ → ∃ A : LinerEquiv X X, A x = y ∧ L ⊆ fixSet A

/-- Definition 33.2.1: The shear trace `N_X` of an affine plane `X`. -/
def shearTrace (X : Type u) [Liner X] : Set (Set X) :=
  {L : Set X | IsShearLine L}

/-- Definition 33.2.1: The shear rank `‖N_X‖ ∈ {0, 1, 2, 3}` of an affine plane `X`. -/
noncomputable def shearRank (X : Type u) [Liner X] : ℕ :=
  lineFamilyRank (shearTrace X)

/-- Shear lines are invariant under automorphisms. -/
lemma IsShearLine.image {L : Set X} (hL : IsShearLine L) (Φ : LinerEquiv X X) :
    IsShearLine (Φ '' L) := by
  refine ⟨(Φ.isLine_image_iff L).mpr hL.1, fun x y hdisj => ?_⟩
  have hdisj' : line (Φ.symm x) (Φ.symm y) ∩ L = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz1 hz2
    have h1 : Φ z ∈ line x y := by
      have hΦx : Φ (Φ.symm x) = x := Φ.apply_symm_apply x
      have hΦy : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
      have := Φ.mem_line_iff.mpr hz1
      rwa [hΦx, hΦy] at this
    exact not_mem_of_inter_eq_empty hdisj h1 ⟨z, hz2, rfl⟩
  obtain ⟨B, hBxy, hBL⟩ := hL.2 (Φ.symm x) (Φ.symm y) hdisj'
  refine ⟨Φ * B * Φ⁻¹, ?_, ?_⟩
  · rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, hBxy,
      Φ.apply_symm_apply]
  · rintro _ ⟨z, hzL, rfl⟩
    have hΦz : Φ.symm (Φ z) = z := Φ.toEquiv.symm_apply_apply z
    have hBz : B z = z := hBL hzL
    rw [mem_fixSet, LinerEquiv.mul_apply, LinerEquiv.mul_apply, LinerEquiv.inv_apply, hΦz, hBz]

/-- Example 33.2.2 (1): A based affine plane `(X, B)` is vertical-shear iff
`line B.o B.w ∈ N_X`. -/
theorem AffineBase.isVertShear_iff_mem_shearTrace (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsVertShear hAP ↔ line B.o B.w ∈ shearTrace X := by
  constructor
  · intro hVS
    refine ⟨B.isLine_vertAxis, fun x y hdisj => ?_⟩
    by_cases hxy : x = y
    · exact ⟨1, by simp [hxy], fun z _ => rfl⟩
    · have hM_VS : (B.toTernar hAP).IsVertShear :=
        (B.isVertShear_iff_ternar hAP).mp hVS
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
        have hxV : x ∈ line B.o B.w := by
          have hmem : Φ x ∈ B.coordChart hAP '' line B.o B.w := by
            rw [B.coordChart_image_vertAxis hAP]; exact h
          rcases hmem with ⟨z, hz, hzx⟩
          exact (B.coordChart hAP).injective hzx ▸ hz
        exact not_mem_of_inter_eq_empty hdisj (refl_left x y) hxV
      have hpar : IsParallel (line x y) (line B.o B.w) :=
        (hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ B.isLine_vertAxis).mpr (Or.inr hdisj)
      have hsame_x : py.1 = px.1 := by
        have hvert : line x y = B.vertLine hAP x :=
          parallelThrough_unique hAP B.isLine_vertAxis ⟨x, y, hxy, rfl⟩ (refl_left x y) hpar
        have hy_vert : y ∈ B.vertLine hAP x := hvert ▸ refl_right x y
        rw [← B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP x),
          B.vertLine_eq_setOf_fst hAP (B.coordX hAP x)] at hy_vert
        exact hy_vert
      obtain ⟨⟨c, b⟩, ⟨hb, hcb⟩, _⟩ := M.t4 M.zero px.2 px.1 py.2 hx0.symm
      rw [M.t1_zero_left] at hb
      subst hb
      obtain ⟨A, hA⟩ := ((M.vertShear_tfae h3 c).out 3 2).mp (fun u a d => hM_VS u a d c)
      let A' : LinerEquiv X X :=
        { toEquiv := Φ.toEquiv.trans (A.toEquiv.trans Φ.symm.toEquiv)
          map_L_iff := by
            intro p q r
            exact Φ.symm.map_L_iff.trans (A.map_L_iff.trans Φ.map_L_iff) }
      refine ⟨A', ?_, ?_⟩
      · change Φ.symm (A (Φ x)) = y
        rw [hA (Φ x)]
        have hAx : (px.1, M.T px.1 c px.2) = py := Prod.ext hsame_x.symm hcb
        rw [hAx]
        exact Φ.toEquiv.symm_apply_apply y
      · intro z hz
        change Φ.symm (A (Φ z)) = z
        rw [hA (Φ z)]
        have hz0 : (Φ z).1 = M.zero := by
          have hmem : B.coordChart hAP z ∈ B.coordChart hAP '' line B.o B.w := ⟨z, hz, rfl⟩
          rw [B.coordChart_image_vertAxis hAP] at hmem
          exact hmem
        have hAz : ((Φ z).1, M.T (Φ z).1 c (Φ z).2) = Φ z :=
          Prod.ext rfl (by rw [hz0, M.t1_zero_left])
        rw [hAz]
        exact Φ.toEquiv.symm_apply_apply z
  · intro hS y hy
    by_cases hyu : y = B.u
    · exact ⟨1, ⟨fun z _ => rfl, by rw [LinerEquiv.one_apply]; exact refl_left _ _⟩, by simp [hyu]⟩
    · have hp := B.isParallelogram_diunit hAP
      have hL : IsLine (line B.u (B.diunit hAP)) :=
        ⟨B.u, B.diunit hAP, hp.isTriangle_abd.ne_ac, rfl⟩
      have hline : line B.u y = line B.u (B.diunit hAP) :=
        hL.line_eq (refl_left B.u (B.diunit hAP)) hy (Ne.symm hyu)
      have hdisj : line B.u y ∩ line B.o B.w = ∅ := by
        rw [hline, Set.inter_comm]
        exact hp.inter_bc_ad
      obtain ⟨A, hAu, hfix⟩ := hS.2 B.u y hdisj
      exact ⟨A, ⟨hfix, hAu ▸ hy⟩, hAu⟩

/-- Example 33.2.2 (2): A based affine plane `(X, B)` is horizontal-shear iff
`line B.o B.u ∈ N_X`. -/
theorem AffineBase.isHorizShear_iff_mem_shearTrace (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsHorizShear hAP ↔ line B.o B.u ∈ shearTrace X := by
  rw [B.isHorizShear_iff_swap_isVertShear hAP, B.swap.isVertShear_iff_mem_shearTrace hAP]
  rfl

/-- Example 33.2.2 (3): An affine plane `X` is a shear plane iff `N_X = allLines X`. -/
theorem isShearLiner_iff_shearTrace_eq_allLines (hAP : IsAffinePlane X) :
    IsShearLiner X ↔ shearTrace X = allLines X := by
  constructor
  · intro hSh
    ext L
    simp only [shearTrace, allLines, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hL => ⟨hL, fun x y hdisj => ?_⟩⟩
    by_cases hxy : x = y
    · exact ⟨1, by simp [hxy], fun z _ => rfl⟩
    · have hxL : x ∉ L := fun hx => not_mem_of_inter_eq_empty hdisj (refl_left x y) hx
      have hyL : y ∉ L := fun hy => not_mem_of_inter_eq_empty hdisj (refl_right x y) hy
      obtain ⟨A, hAxy, hfix⟩ :=
        hSh L ((hAP.isHyperplane_iff_isLine L).mpr hL) x y hxL hyL hxy hdisj
      exact ⟨A, hAxy, hfix ▸ Set.Subset.rfl⟩
  · intro heq H hH x y hxH hyH hxy hdisj
    have hL : IsLine H := (hAP.isHyperplane_iff_isLine H).mp hH
    have hS : IsShearLine H := by
      have : H ∈ allLines X := hL
      rwa [← heq] at this
    obtain ⟨A, hAxy, hHfix⟩ := hS.2 x y hdisj
    have hAne : A ≠ 1 := fun h1 => hxy (by rw [← hAxy, h1, LinerEquiv.one_apply])
    have hfixH : IsHyperplane (fixSet A) Set.univ :=
      IsHyperfixed.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge ⟨H, hH, hHfix⟩ hAne
    have hfix_eq : fixSet A = H :=
      (IsHyperfixed.hyperplane_unique hAP.isLong_three (isProaffine_of_isAffine hAP.isAffine)
        hAP.isRegular hAP.isPlaneLiner.ge hAne hfixH Set.Subset.rfl hH hHfix)
    exact ⟨A, hAxy, hfix_eq⟩

/-- Helper: Case (i) of Theorem 33.2.3 — if two distinct shear lines meet at `o`, then either
`N_X = linePencil o` or `N_X = allLines X`. -/
private lemma shearTrace_of_concurrent (hAP : IsAffinePlane X) {L₁ L₂ : Set X}
    (hL₁ : L₁ ∈ shearTrace X) (hL₂ : L₂ ∈ shearTrace X) (hne : L₁ ≠ L₂)
    {o : X} (ho₁ : o ∈ L₁) (ho₂ : o ∈ L₂) :
    shearTrace X = linePencil o ∨ shearTrace X = allLines X := by
  obtain ⟨u, hu₁, huo⟩ := hL₁.1.exists_ne o
  obtain ⟨w, hw₂, hwo⟩ := hL₂.1.exists_ne o
  have hline_ou : line o u = L₁ := hL₁.1.line_eq ho₁ hu₁ huo.symm
  have hline_ow : line o w = L₂ := hL₂.1.line_eq ho₂ hw₂ hwo.symm
  have hw_not_L₁ : w ∉ L₁ := fun hw₁ =>
    hne (hL₁.1.eq_of_mem_two hL₂.1 ho₁ hw₁ ho₂ hw₂ hwo.symm)
  have htri : IsTriangle u o w := by
    have h1 : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
      rw [← flatHull_pair o u, flatHull_insert_flatHull]
      congr 1; ext x; simp [or_comm, or_left_comm]
    unfold IsTriangle
    rw [← rank_flatHull, h1]
    exact (isPlane_flatHull_insert (hline_ou ▸ hL₁.1) (hline_ou ▸ hw_not_L₁)).2
  let B : AffineBase X := ⟨u, o, w, htri⟩
  have hHS : B.IsHorizShear hAP :=
    (B.isHorizShear_iff_mem_shearTrace hAP).mpr (by simpa [B, hline_ou] using hL₁)
  have hVS : B.IsVertShear hAP :=
    (B.isVertShear_iff_mem_shearTrace hAP).mpr (by simpa [B, hline_ow] using hL₂)
  have hpencil : linePencil o ⊆ shearTrace X := by
    intro L ⟨hL, hoL⟩
    refine ⟨hL, fun x y hdisj => ?_⟩
    obtain ⟨S, _, hSxy, hSL⟩ := B.exists_hypershear_through_o hAP hVS hHS hL hoL hdisj
    exact ⟨S, hSxy, hSL⟩
  by_cases heq : shearTrace X = linePencil o
  · exact Or.inl heq
  · right
    have hex : ∃ Λ ∈ shearTrace X, Λ ∉ linePencil o := by
      by_contra hall
      push Not at hall
      exact heq (Set.Subset.antisymm hall hpencil)
    obtain ⟨Λ, hΛ_sh, hΛ_not⟩ := hex
    have ho_not_Λ : o ∉ Λ := fun hoΛ => hΛ_not ⟨hΛ_sh.1, hoΛ⟩
    set L₀ := parallelThrough hAP hΛ_sh.1 o
    have hL₀_spec := parallelThrough_spec hAP hΛ_sh.1 o
    have hL₀_sh : L₀ ∈ shearTrace X := hpencil ⟨hL₀_spec.1, hL₀_spec.2.1⟩
    obtain ⟨w', hw'₀, hw'o⟩ := hL₀_spec.1.exists_ne o
    obtain ⟨u', hu'Λ, _⟩ := hΛ_sh.1.exists_two_ne
    have hL₀_disj_Λ : L₀ ∩ Λ = ∅ := by
      rcases (hAP.isParallel_iff hL₀_spec.1 hΛ_sh.1).mp hL₀_spec.2.2 with heq' | hdisj
      · exact (ho_not_Λ (heq' ▸ hL₀_spec.2.1)).elim
      · exact hdisj
    have hu'_not_L₀ : u' ∉ L₀ := fun hu'₀ => not_mem_of_inter_eq_empty hL₀_disj_Λ hu'₀ hu'Λ
    have hline_ow' : line o w' = L₀ := hL₀_spec.1.line_eq hL₀_spec.2.1 hw'₀ hw'o.symm
    have htri' : IsTriangle u' o w' := by
      have h1 : flatHull ({u', o, w'} : Set X) = flatHull (insert u' (line o w')) := by
        rw [← flatHull_pair o w', flatHull_insert_flatHull]
      unfold IsTriangle
      rw [← rank_flatHull, h1]
      exact (isPlane_flatHull_insert (hline_ow' ▸ hL₀_spec.1) (hline_ow' ▸ hu'_not_L₀)).2
    let B' : AffineBase X := ⟨u', o, w', htri'⟩
    have hB'_VS : B'.IsVertShear hAP :=
      (B'.isVertShear_iff_mem_shearTrace hAP).mpr (by simpa [B', hline_ow'] using hL₀_sh)
    have hB'_HS : B'.IsHorizShear hAP :=
      (B'.isHorizShear_iff_mem_shearTrace hAP).mpr
        (hpencil ⟨B'.isLine_horizAxis, refl_left B'.o B'.u⟩)
    have hB'_ue_eq : line B'.u (B'.diunit hAP) = Λ := by
      have hp := B'.isParallelogram_diunit hAP
      have hpar_ue : IsParallel (line B'.u (B'.diunit hAP)) L₀ := by
        rw [← hline_ow']
        exact isParallel_symm (by simpa [line_comm] using hp.2.2.1)
      have hpar_Λ : IsParallel (line B'.u (B'.diunit hAP)) Λ :=
        hAP.isParallel_trans ⟨B'.u, B'.diunit hAP, hp.isTriangle_abd.ne_ac, rfl⟩
          hL₀_spec.1 hΛ_sh.1 hpar_ue hL₀_spec.2.2
      exact (isParallel_iff_eq_of_inter_nonempty (isFlat_line B'.u (B'.diunit hAP))
        (isFlat_of_isLine hΛ_sh.1) ⟨u', refl_left _ _, hu'Λ⟩).mp hpar_Λ
    have hB'_cond5 : B'.IsVertShear hAP ∧ ∀ y ∈ line B'.o B'.w, y ≠ B'.o →
        ∃ A : LinerEquiv X X, A B'.o = y ∧ line B'.u (B'.diunit hAP) ⊆ fixSet A := by
      refine ⟨hB'_VS, fun y hy hyo => ?_⟩
      have hline_oy : line B'.o y = L₀ :=
        hL₀_spec.1.line_eq hL₀_spec.2.1 (by simpa [B', hline_ow'] using hy) hyo.symm
      rw [hB'_ue_eq]
      exact hΛ_sh.2 B'.o y (hline_oy ▸ hL₀_disj_Λ)
    have hB'_VTS : B'.IsVertTranslation ∧ B'.IsVertShear hAP :=
      ((B'.isVertTranslation_and_isVertShear_tfae hAP).out 5 1).mp hB'_cond5
    obtain ⟨T, _, hTo⟩ := hB'_VTS.1 w' (refl_right B'.o B'.w)
    have hT_move : ∃ A : LinerEquiv X X, A B'.o ≠ B'.o :=
      ⟨T, fun h => hw'o (hTo.symm.trans h)⟩
    have hSh : IsShearLiner X :=
      ((B'.isShearLiner_tfae hAP).out 3 4).mp (And.intro hB'_VS (And.intro hB'_HS hT_move))
    exact (isShearLiner_iff_shearTrace_eq_allLines hAP).mp hSh

/-- Theorem 33.2.3: For every affine plane `X`, one of the following 5 cases holds:
(0) `‖N_X‖ = 0` and `N_X = ∅`;
(1) `‖N_X‖ = 1` and `N_X = {L}` for some line `L`;
(2a) `‖N_X‖ = 2` and `N_X = linePencil p` for some point `p`;
(2b) `‖N_X‖ = 2` and `N_X = d` for some direction `d ∈ ∂X`;
(3) `‖N_X‖ = 3` and `N_X = allLines X`. -/
theorem shearTrace_cases (hAP : IsAffinePlane X) :
    (shearRank X = 0 ∧ shearTrace X = ∅) ∨
    (shearRank X = 1 ∧ ∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∨
    (shearRank X = 2 ∧ ∃ p : X, shearTrace X = linePencil p) ∨
    (shearRank X = 2 ∧ ∃ d : Boundary X, shearTrace X = d.1) ∨
    (shearRank X = 3 ∧ shearTrace X = allLines X) := by
  by_cases h0 : shearTrace X = ∅
  · exact Or.inl ⟨(lineFamilyRank_eq_zero_iff _).mpr h0, h0⟩
  · by_cases h1 : ∃ L : Set X, IsLine L ∧ shearTrace X = {L}
    · exact Or.inr (Or.inl ⟨(lineFamilyRank_eq_one_iff _).mpr h1, h1⟩)
    · have htwo : ∃ L₁ ∈ shearTrace X, ∃ L₂ ∈ shearTrace X, L₁ ≠ L₂ := by
        obtain ⟨L₁, hL₁⟩ := Set.nonempty_iff_ne_empty.mpr h0
        by_contra hall
        push Not at hall
        exact h1 ⟨L₁, hL₁.1, Set.ext fun L => ⟨fun hL => (hall L₁ hL₁ L hL).symm,
          fun hL => hL ▸ hL₁⟩⟩
      obtain ⟨L₁, hL₁, L₂, hL₂, hne⟩ := htwo
      have hrk_pencil : ∀ p : X, lineFamilyRank (linePencil p) = 2 := by
        intro p
        have htri : ∃ B : AffineBase X, B.o = p := by
          have h3 : (2 : Cardinal.{u}) < #X := hAP.two_lt_mk
          obtain ⟨a, _, b, _, hab⟩ := exists_pair_ne_of_two_le_mk
            (S := (Set.univ : Set X)) (by rw [Cardinal.mk_univ]; exact le_of_lt h3)
          obtain ⟨u, hu⟩ : ∃ u : X, u ≠ p := by
            by_cases hap : a = p
            · exact ⟨b, fun hbp => hab (hap.trans hbp.symm)⟩
            · exact ⟨a, hap⟩
          have hL : IsLine (line p u) := ⟨p, u, hu.symm, rfl⟩
          obtain ⟨w, hw⟩ : ∃ w : X, w ∉ line p u := by
            by_contra hall; push Not at hall
            have heq : line p u = Set.univ := Set.eq_univ_iff_forall.mpr hall
            have h2 : rank (Set.univ : Set X) = 2 := by
              rw [← heq]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
            rw [hAP.isPlaneLiner] at h2; norm_num at h2
          have htri' : IsTriangle u p w := by
            have h1' : flatHull ({u, p, w} : Set X) = flatHull (insert w (line p u)) := by
              rw [← flatHull_pair p u, flatHull_insert_flatHull]
              congr 1; ext x; simp [or_comm, or_left_comm]
            unfold IsTriangle
            rw [← rank_flatHull, h1']
            exact (isPlane_flatHull_insert hL hw).2
          exact ⟨⟨u, p, w, htri'⟩, rfl⟩
        obtain ⟨B, rfl⟩ := htri
        have hne0 : linePencil B.o ≠ ∅ :=
          Set.Nonempty.ne_empty ⟨line B.o B.u, B.isLine_horizAxis, refl_left B.o B.u⟩
        have hne1 : ¬ ∃ L : Set X, IsLine L ∧ linePencil B.o = {L} := by
          rintro ⟨L, _, hL⟩
          have h1' : line B.o B.u = L := by
            have : line B.o B.u ∈ linePencil B.o := ⟨B.isLine_horizAxis, refl_left B.o B.u⟩
            rwa [hL, Set.mem_singleton_iff] at this
          have h2' : line B.o B.w = L := by
            have : line B.o B.w ∈ linePencil B.o := ⟨B.isLine_vertAxis, refl_left B.o B.w⟩
            rwa [hL, Set.mem_singleton_iff] at this
          exact B.horizAxis_ne_vertAxis (h1'.trans h2'.symm)
        have hpara : IsParaconcurrentFamily (linePencil B.o) :=
          Or.inr ⟨B.o, fun L hL => hL.2⟩
        have htwo' : ∃ A ∈ linePencil B.o, ∃ C ∈ linePencil B.o, A ≠ C :=
          ⟨line B.o B.u, ⟨B.isLine_horizAxis, refl_left B.o B.u⟩,
           line B.o B.w, ⟨B.isLine_vertAxis, refl_left B.o B.w⟩, B.horizAxis_ne_vertAxis⟩
        unfold lineFamilyRank
        simp [hne0, hne1, hpara, htwo']
      have hrk_dir : ∀ d : Boundary X, lineFamilyRank d.1 = 2 := by
        intro d
        obtain ⟨B, hBd⟩ := hAP.exists_base_with_vert_dir d
        have hV : line B.o B.w ∈ d.1 := hBd
        have hV' : B.vertLine hAP B.u ∈ d.1 := by
          rw [← hAP.direction_eq_of_mem hBd]
          exact ⟨(B.vertLine_spec hAP B.u).1, (B.vertLine_spec hAP B.u).2.2⟩
        have hne' : line B.o B.w ≠ B.vertLine hAP B.u := fun heq =>
          B.isTriangle.not_mem_line_bc (heq ▸ (B.vertLine_spec hAP B.u).2.1)
        have hne0 : d.1 ≠ ∅ := Set.Nonempty.ne_empty ⟨_, hV⟩
        have hne1 : ¬ ∃ L : Set X, IsLine L ∧ d.1 = {L} := by
          rintro ⟨L, _, hL⟩
          have h1' : line B.o B.w = L := by rwa [hL, Set.mem_singleton_iff] at hV
          have h2' : B.vertLine hAP B.u = L := by rwa [hL, Set.mem_singleton_iff] at hV'
          exact hne' (h1'.trans h2'.symm)
        have hpara : IsParaconcurrentFamily d.1 := Or.inl fun A hA C hC => by
          rw [← hAP.direction_eq_iff (d.isSpread.1 A hA) (d.isSpread.1 C hC),
            hAP.direction_eq_of_mem hA, hAP.direction_eq_of_mem hC]
        unfold lineFamilyRank
        simp [hne0, hne1, hpara, show ∃ A ∈ d.1, ∃ C ∈ d.1, A ≠ C from ⟨_, hV, _, hV', hne'⟩]
      have hrk_all : lineFamilyRank (allLines X) = 3 := by
        obtain ⟨B, _⟩ := hAP.exists_base_with_vert_dir (hAP.direction hL₁.1)
        have hne0 : allLines X ≠ ∅ := Set.Nonempty.ne_empty ⟨L₁, hL₁.1⟩
        have hne1 : ¬ ∃ M : Set X, IsLine M ∧ allLines X = {M} := by
          rintro ⟨M, _, hM⟩
          have h1' : line B.o B.u = M := by
            have : line B.o B.u ∈ allLines X := B.isLine_horizAxis
            rwa [hM, Set.mem_singleton_iff] at this
          have h2' : line B.o B.w = M := by
            have : line B.o B.w ∈ allLines X := B.isLine_vertAxis
            rwa [hM, Set.mem_singleton_iff] at this
          exact B.horizAxis_ne_vertAxis (h1'.trans h2'.symm)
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
      by_cases hinter : (L₁ ∩ L₂).Nonempty
      · obtain ⟨o, ho₁, ho₂⟩ := hinter
        rcases shearTrace_of_concurrent hAP hL₁ hL₂ hne ho₁ ho₂ with hp | ha
        · exact Or.inr (Or.inr (Or.inl ⟨by rw [shearRank, hp]; exact hrk_pencil o, o, hp⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [shearRank, ha]; exact hrk_all, ha⟩)))
      · rw [Set.not_nonempty_iff_eq_empty] at hinter
        obtain ⟨o, ho₁, w, hw₁, how⟩ := hL₁.1.exists_two_ne
        obtain ⟨u, hu₂, _⟩ := hL₂.1.exists_two_ne
        have hu_not_L₁ : u ∉ L₁ := fun hu₁ => not_mem_of_inter_eq_empty hinter hu₁ hu₂
        have hline_ow : line o w = L₁ := hL₁.1.line_eq ho₁ hw₁ how
        have htri : IsTriangle u o w := by
          have h1' : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
            rw [← flatHull_pair o w, flatHull_insert_flatHull]
          unfold IsTriangle
          rw [← rank_flatHull, h1']
          exact (isPlane_flatHull_insert (hline_ow ▸ hL₁.1) (hline_ow ▸ hu_not_L₁)).2
        let B : AffineBase X := ⟨u, o, w, htri⟩
        have hVS : B.IsVertShear hAP :=
          (B.isVertShear_iff_mem_shearTrace hAP).mpr (by simpa [B, hline_ow] using hL₁)
        have hpar_L₁L₂ : IsParallel L₁ L₂ :=
          (hAP.isParallel_iff hL₁.1 hL₂.1).mpr (Or.inr hinter)
        have hue_eq : line B.u (B.diunit hAP) = L₂ := by
          have hp := B.isParallelogram_diunit hAP
          have hpar_ue : IsParallel (line B.u (B.diunit hAP)) L₁ := by
            rw [← hline_ow]; exact isParallel_symm (by simpa [line_comm] using hp.2.2.1)
          have hpar_L₂ : IsParallel (line B.u (B.diunit hAP)) L₂ :=
            hAP.isParallel_trans ⟨B.u, B.diunit hAP, hp.isTriangle_abd.ne_ac, rfl⟩
              hL₁.1 hL₂.1 hpar_ue hpar_L₁L₂
          exact (isParallel_iff_eq_of_inter_nonempty (isFlat_line B.u (B.diunit hAP))
            (isFlat_of_isLine hL₂.1) ⟨u, refl_left _ _, hu₂⟩).mp hpar_L₂
        have hcond5 : B.IsVertShear hAP ∧ ∀ y ∈ line B.o B.w, y ≠ B.o →
            ∃ A : LinerEquiv X X, A B.o = y ∧ line B.u (B.diunit hAP) ⊆ fixSet A := by
          refine ⟨hVS, fun y hy hyo => ?_⟩
          have hline_oy : line B.o y = L₁ :=
            hL₁.1.line_eq ho₁ (by simpa [B, hline_ow] using hy) hyo.symm
          rw [hue_eq]
          exact hL₂.2 B.o y (hline_oy ▸ hinter)
        have hcond4 := ((B.isVertTranslation_and_isVertShear_tfae hAP).out 5 4).mp hcond5
        set d := hAP.direction hL₁.1
        have hd_sub : d.1 ⊆ shearTrace X := by
          intro L hLd
          have hLL : IsLine L := d.isSpread.1 L hLd
          refine ⟨hLL, fun x y hdisj => ?_⟩
          have hxL : x ∉ L := fun hx => not_mem_of_inter_eq_empty hdisj (refl_left x y) hx
          have hyL : y ∉ L := fun hy => not_mem_of_inter_eq_empty hdisj (refl_right x y) hy
          have hparL : IsParallel L (line B.o B.w) := by
            rw [hline_ow]; exact hLd.2
          obtain ⟨A, _, hAxy, hLfix⟩ := hcond4 L hLL hparL x y hxL hyL hdisj
          exact ⟨A, hAxy, hLfix⟩
        by_cases heq : shearTrace X = d.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by rw [shearRank, heq]; exact hrk_dir d, d, heq⟩)))
        · have hex : ∃ L₃ ∈ shearTrace X, L₃ ∉ d.1 := by
            by_contra hall; push Not at hall
            exact heq (Set.Subset.antisymm hall hd_sub)
          obtain ⟨L₃, hL₃, hL₃_not⟩ := hex
          have hnot_par : ¬ IsParallel L₃ L₁ := fun hpar => hL₃_not ⟨hL₃.1, hpar⟩
          obtain ⟨p, hp₃, hp₁⟩ := (hAP.existsUnique_inter_of_not_isParallel hL₃.1 hL₁.1
            hnot_par).exists
          have hne31 : L₃ ≠ L₁ := fun h => hnot_par (h ▸ isParallel_refl L₁)
          rcases shearTrace_of_concurrent hAP hL₃ hL₁ hne31 hp₃ hp₁ with hp | ha
          · exact Or.inr (Or.inr (Or.inl ⟨by rw [shearRank, hp]; exact hrk_pencil p, p, hp⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [shearRank, ha]; exact hrk_all, ha⟩)))

end ShearClassification

/-! ### §33.3 The central classification of affine planes -/

section CentralClassification

variable {X : Type u} [Liner X]

/-- Definition 33.3.1: The central trace `X_X` of an affine plane `X`. -/
def centralTrace (X : Type u) [Liner X] : Set X :=
  {o : X | IsCentralPoint o}

/-- Definition 33.3.1: The central rank `‖X_X‖ ∈ {0, 1, 2, 3}` of an affine plane `X`. -/
noncomputable def centralRank (X : Type u) [Liner X] : ℕ :=
  pointSetRank (centralTrace X)

/-- Example 33.3.3: A based affine plane `(X, B)` is homocentral iff `B.o ∈ X_X`. -/
theorem AffineBase.isHomocentral_iff_mem_centralTrace (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsHomocentral hAP ↔ B.o ∈ centralTrace X :=
  B.isHomocentral_iff_isCentralPoint_o hAP

/-- Example 33.3.4: An affine plane `X` is dilation iff `X_X = Set.univ`. -/
theorem isDilationLiner_iff_centralTrace_eq_univ :
    IsDilationLiner X ↔ centralTrace X = Set.univ := by
  rw [isDilationLiner_iff_forall_isCentralPoint, Set.eq_univ_iff_forall]
  rfl

/-- Theorem 33.3.5: For every affine plane `X`, one of the following 4 cases holds:
(0) `‖X_X‖ = 0` and `X_X = ∅`;
(1) `‖X_X‖ = 1` and `X_X = {p}` for some point `p`;
(2) `‖X_X‖ = 2` and `X_X = L` for some line `L`;
(3) `‖X_X‖ = 3` and `X_X = Set.univ`. -/
theorem centralTrace_cases (hAP : IsAffinePlane X) :
    (centralRank X = 0 ∧ centralTrace X = ∅) ∨
    (centralRank X = 1 ∧ ∃ p : X, centralTrace X = {p}) ∨
    (centralRank X = 2 ∧ ∃ L : Set X, IsLine L ∧ centralTrace X = L) ∨
    (centralRank X = 3 ∧ centralTrace X = Set.univ) := by
  by_cases h0 : centralTrace X = ∅
  · exact Or.inl ⟨(pointSetRank_eq_zero_iff _).mpr h0, h0⟩
  · by_cases h1 : ∃ p : X, centralTrace X = {p}
    · exact Or.inr (Or.inl ⟨(pointSetRank_eq_one_iff _).mpr h1, h1⟩)
    · have htwo : ∃ o ∈ centralTrace X, ∃ w ∈ centralTrace X, o ≠ w := by
        obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr h0
        by_contra hall; push Not at hall
        exact h1 ⟨o, Set.ext fun p => ⟨fun hp => (hall o ho p hp).symm, fun hp => hp ▸ ho⟩⟩
      obtain ⟨o, ho, w, hw, how⟩ := htwo
      have hL : IsLine (line o w) := ⟨o, w, how, rfl⟩
      by_cases hsub : centralTrace X ⊆ line o w
      · obtain ⟨u, hu⟩ : ∃ u : X, u ∉ line o w := by
          by_contra hall; push Not at hall
          have heq : line o w = Set.univ := Set.eq_univ_iff_forall.mpr hall
          have h2 : rank (Set.univ : Set X) = 2 := by
            rw [← heq]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
          rw [hAP.isPlaneLiner] at h2; norm_num at h2
        have htri : IsTriangle u o w := by
          have h1' : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
            rw [← flatHull_pair o w, flatHull_insert_flatHull]
          unfold IsTriangle
          rw [← rank_flatHull, h1']
          exact (isPlane_flatHull_insert hL hu).2
        let B : AffineBase X := ⟨u, o, w, htri⟩
        have hline_sub : line o w ⊆ centralTrace X :=
          ((B.isVertTranslation_and_isHomocentral_tfae hAP).out 5 4).mp (And.intro ho hw)
        have heq : centralTrace X = line o w := Set.Subset.antisymm hsub hline_sub
        exact Or.inr (Or.inr (Or.inl ⟨by rw [centralRank, heq]; exact pointSetRank_line hL,
          line o w, hL, heq⟩))
      · obtain ⟨u, hu_mem, hu_not⟩ := Set.not_subset.mp hsub
        have htri : IsTriangle u o w := by
          have h1' : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
            rw [← flatHull_pair o w, flatHull_insert_flatHull]
          unfold IsTriangle
          rw [← rank_flatHull, h1']
          exact (isPlane_flatHull_insert hL hu_not).2
        let B : AffineBase X := ⟨u, o, w, htri⟩
        have hall : ∀ c : X, IsCentralPoint c :=
          ((B.isDesarguesian_ternar_tfae hAP).out 4 3).mp (And.intro ho (And.intro hu_mem hw))
        have heq : centralTrace X = Set.univ := Set.eq_univ_iff_forall.mpr hall
        exact Or.inr (Or.inr (Or.inr ⟨by rw [centralRank, heq]; exact pointSetRank_univ hAP, heq⟩))

/-- Theorem 33.3.6 (1): An affine plane `X` is coordinatized by a homocentral ternar iff
`‖X_X‖ ≥ 1`. -/
theorem coordinatized_homocentral_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R), M.IsHomocentral ∧ IsCoordinatizedBy hAP M) ↔
    1 ≤ centralRank X := by
  constructor
  · rintro ⟨R, M, hH, B, ⟨e⟩⟩
    have heT : ∀ x a b, e ((B.toTernar hAP).T x a b) = M.T (e x) (e a) (e b) := e.map_T
    have hHB : (B.toTernar hAP).IsHomocentral := by
      intro x a b c
      apply e.toEquiv.injective
      simp only [Ternar.dot, heT, e.map_zero]
      exact hH (e x) (e a) (e b) (e c)
    have hhom : B.IsHomocentral hAP := (B.isHomocentral_iff_ternar hAP).mpr hHB
    have ho : B.o ∈ centralTrace X := (B.isHomocentral_iff_mem_centralTrace hAP).mp hhom
    exact (one_le_pointSetRank_iff _).mpr ⟨B.o, ho⟩
  · intro h1
    obtain ⟨o, ho⟩ := (one_le_pointSetRank_iff _).mp h1
    have h3 : (2 : Cardinal.{u}) < #X := hAP.two_lt_mk
    obtain ⟨a, _, b, _, hab⟩ := exists_pair_ne_of_two_le_mk
      (S := (Set.univ : Set X)) (by rw [Cardinal.mk_univ]; exact le_of_lt h3)
    obtain ⟨u, hu⟩ : ∃ u : X, u ≠ o := by
      by_cases hao : a = o
      · exact ⟨b, fun hbo => hab (hao.trans hbo.symm)⟩
      · exact ⟨a, hao⟩
    have hL : IsLine (line o u) := ⟨o, u, hu.symm, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : X, w ∉ line o u := by
      by_contra hall; push Not at hall
      have heq : line o u = Set.univ := Set.eq_univ_iff_forall.mpr hall
      have h2 : rank (Set.univ : Set X) = 2 := by
        rw [← heq]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      rw [hAP.isPlaneLiner] at h2; norm_num at h2
    have htri : IsTriangle u o w := by
      have h1' : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
        rw [← flatHull_pair o u, flatHull_insert_flatHull]
        congr 1; ext x; simp [or_comm, or_left_comm]
      unfold IsTriangle
      rw [← rank_flatHull, h1']
      exact (isPlane_flatHull_insert hL hw).2
    let B : AffineBase X := ⟨u, o, w, htri⟩
    have hhom : B.IsHomocentral hAP := (B.isHomocentral_iff_mem_centralTrace hAP).mpr ho
    exact ⟨B.diag hAP, B.toTernar hAP, (B.isHomocentral_iff_ternar hAP).mp hhom,
      B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.3.6 (2): An affine plane `X` is coordinatized by a linear left-distributive
associative ternar iff `‖X_X‖ ≥ 2`. -/
theorem coordinatized_linear_leftDistrib_assoc_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsLeftDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔
    2 ≤ centralRank X := by
  constructor
  · rintro ⟨R, M, hLin, hLD, hAssoc, B, ⟨e⟩⟩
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
    have hLDB : (B.toTernar hAP).IsLeftDistrib := by
      intro a x y
      apply e.toEquiv.injective
      change e ((B.toTernar hAP).dot a ((B.toTernar hAP).plus x y)) =
        e ((B.toTernar hAP).plus ((B.toTernar hAP).dot a x) ((B.toTernar hAP).dot a y))
      simp only [Ternar.dot, Ternar.plus, heT, e.map_zero, e.map_one]
      exact hLD (e a) (e x) (e y)
    have hAssocB : (B.toTernar hAP).IsAssoc := by
      constructor
      · intro x y z
        apply e.toEquiv.injective
        change e ((B.toTernar hAP).plus ((B.toTernar hAP).plus x y) z) =
          e ((B.toTernar hAP).plus x ((B.toTernar hAP).plus y z))
        simp only [Ternar.plus, heT, e.map_one]
        exact hAssoc.1 (e x) (e y) (e z)
      · intro x y z
        apply e.toEquiv.injective
        change e ((B.toTernar hAP).dot ((B.toTernar hAP).dot x y) z) =
          e ((B.toTernar hAP).dot x ((B.toTernar hAP).dot y z))
        simp only [Ternar.dot, heT, e.map_zero]
        exact hAssoc.2 (e x) (e y) (e z)
    have hohw : IsCentralPoint B.o ∧ IsCentralPoint B.w :=
      ((B.isVertTranslation_and_isHomocentral_tfae hAP).out 1 5).mp
        (And.intro hLinB (And.intro hLDB hAssocB))
    obtain ⟨ho, hw⟩ := hohw
    rcases centralTrace_cases hAP with ⟨h0, he⟩ | ⟨h1, p, hp⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · change B.o ∈ centralTrace X at ho
      rw [he] at ho; exact ho.elim
    · change B.o ∈ centralTrace X at ho
      change B.w ∈ centralTrace X at hw
      have h1' : B.o = p := by rwa [hp, Set.mem_singleton_iff] at ho
      have h2' : B.w = p := by rwa [hp, Set.mem_singleton_iff] at hw
      exact (B.isTriangle.ne_bc (h1'.trans h2'.symm)).elim
    · omega
    · omega
  · intro h2
    have htwo : ∃ o ∈ centralTrace X, ∃ w ∈ centralTrace X, o ≠ w := by
      rcases centralTrace_cases hAP with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, L, hL, hLeq⟩ | ⟨_, hu⟩
      · omega
      · omega
      · obtain ⟨o, ho, w, hw, how⟩ := hL.exists_two_ne
        exact ⟨o, hLeq ▸ ho, w, hLeq ▸ hw, how⟩
      · have h3 : (2 : Cardinal.{u}) < #X := hAP.two_lt_mk
        obtain ⟨o, _, w, _, how⟩ := exists_pair_ne_of_two_le_mk
          (S := (Set.univ : Set X)) (by rw [Cardinal.mk_univ]; exact le_of_lt h3)
        exact ⟨o, hu ▸ Set.mem_univ o, w, hu ▸ Set.mem_univ w, how⟩
    obtain ⟨o, ho, w, hw, how⟩ := htwo
    have hL : IsLine (line o w) := ⟨o, w, how, rfl⟩
    obtain ⟨u, hu⟩ : ∃ u : X, u ∉ line o w := by
      by_contra hall; push Not at hall
      have heq : line o w = Set.univ := Set.eq_univ_iff_forall.mpr hall
      have h2' : rank (Set.univ : Set X) = 2 := by
        rw [← heq]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      rw [hAP.isPlaneLiner] at h2'; norm_num at h2'
    have htri : IsTriangle u o w := by
      have h1' : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
        rw [← flatHull_pair o w, flatHull_insert_flatHull]
      unfold IsTriangle
      rw [← rank_flatHull, h1']
      exact (isPlane_flatHull_insert hL hu).2
    let B : AffineBase X := ⟨u, o, w, htri⟩
    obtain ⟨hLin, hLD, hAssoc⟩ :=
      ((B.isVertTranslation_and_isHomocentral_tfae hAP).out 5 1).mp (And.intro ho hw)
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hLD, hAssoc, B, ⟨TernarEquiv.refl _⟩⟩

/-- Theorem 33.3.6 (3): An affine plane `X` is coordinatized by a linear distributive
associative ternar iff `‖X_X‖ = 3`. -/
theorem coordinatized_linear_distrib_assoc_iff (hAP : IsAffinePlane X) :
    (∃ (R : Type u) (M : Ternar R),
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ IsCoordinatizedBy hAP M) ↔
    centralRank X = 3 := by
  constructor
  · rintro ⟨R, M, hLin, hD, hAssoc, B, ⟨e⟩⟩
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
    have hDB : (B.toTernar hAP).IsDistrib := by
      constructor
      · intro a x y
        apply e.toEquiv.injective
        change e ((B.toTernar hAP).dot a ((B.toTernar hAP).plus x y)) =
          e ((B.toTernar hAP).plus ((B.toTernar hAP).dot a x) ((B.toTernar hAP).dot a y))
        simp only [Ternar.dot, Ternar.plus, heT, e.map_zero, e.map_one]
        exact hD.1 (e a) (e x) (e y)
      · intro x y b
        apply e.toEquiv.injective
        change e ((B.toTernar hAP).dot ((B.toTernar hAP).plus x y) b) =
          e ((B.toTernar hAP).plus ((B.toTernar hAP).dot x b) ((B.toTernar hAP).dot y b))
        simp only [Ternar.dot, Ternar.plus, heT, e.map_zero, e.map_one]
        exact hD.2 (e x) (e y) (e b)
    have hAssocB : (B.toTernar hAP).IsAssoc := by
      constructor
      · intro x y z
        apply e.toEquiv.injective
        change e ((B.toTernar hAP).plus ((B.toTernar hAP).plus x y) z) =
          e ((B.toTernar hAP).plus x ((B.toTernar hAP).plus y z))
        simp only [Ternar.plus, heT, e.map_one]
        exact hAssoc.1 (e x) (e y) (e z)
      · intro x y z
        apply e.toEquiv.injective
        change e ((B.toTernar hAP).dot ((B.toTernar hAP).dot x y) z) =
          e ((B.toTernar hAP).dot x ((B.toTernar hAP).dot y z))
        simp only [Ternar.dot, heT, e.map_zero]
        exact hAssoc.2 (e x) (e y) (e z)
    have hall : ∀ c : X, IsCentralPoint c :=
      ((B.isDesarguesian_ternar_tfae hAP).out 6 3).mp (And.intro hLinB (And.intro hDB hAssocB))
    have heq : centralTrace X = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [centralRank, heq]
    exact pointSetRank_univ hAP
  · intro hrk3
    have hall : ∀ c : X, IsCentralPoint c := by
      rcases centralTrace_cases hAP with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hu⟩
      · omega
      · omega
      · omega
      · exact Set.eq_univ_iff_forall.mp hu
    have h3 : (2 : Cardinal.{u}) < #X := hAP.two_lt_mk
    obtain ⟨o, _, u, _, hou⟩ := exists_pair_ne_of_two_le_mk
      (S := (Set.univ : Set X)) (by rw [Cardinal.mk_univ]; exact le_of_lt h3)
    have hL : IsLine (line o u) := ⟨o, u, hou, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : X, w ∉ line o u := by
      by_contra h; push Not at h
      have heq : line o u = Set.univ := Set.eq_univ_iff_forall.mpr h
      have h2' : rank (Set.univ : Set X) = 2 := by
        rw [← heq]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      rw [hAP.isPlaneLiner] at h2'; norm_num at h2'
    have htri : IsTriangle u o w := by
      have h1' : flatHull ({u, o, w} : Set X) = flatHull (insert w (line o u)) := by
        rw [← flatHull_pair o u, flatHull_insert_flatHull]
        congr 1; ext x; simp [or_comm, or_left_comm]
      unfold IsTriangle
      rw [← rank_flatHull, h1']
      exact (isPlane_flatHull_insert hL hw).2
    let B : AffineBase X := ⟨u, o, w, htri⟩
    obtain ⟨hLin, hD, hAssoc⟩ := ((B.isDesarguesian_ternar_tfae hAP).out 3 6).mp hall
    exact ⟨B.diag hAP, B.toTernar hAP, hLin, hD, hAssoc, B, ⟨TernarEquiv.refl _⟩⟩

end CentralClassification

end Liner
