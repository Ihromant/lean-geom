import LeanGeom.Liner.ParallelProjections.AffineSpace
import LeanGeom.Liner.Automorphisms

/-!
# Parallel Projections, Shifts, and Translations (Chapter 13, §13.2)

This file formalizes Section 13.2 of the textbook:
- `IsParallelProjIn`, `IsParallelProj`, `IsLineProj` (Definition 13.2.1);
- Examples of parallel projections (Examples 13.2.2, 13.2.3);
- Line-based characterization of parallel projections (Proposition 13.2.4);
- Properties of parallel projections (Proposition 13.2.5);
- `IsParallelShift` and `IsParallelTranslation` (Definition 13.2.6);
- Parallelity of domain and range of a parallel translation (Proposition 13.2.7);
- Invariance under liner isomorphisms (Exercise 13.2.8).
-/

open Cardinal

namespace Liner

section ParallelProj

variable {X : Type u} [Liner X]

/-- The identity relation on a subset `A ⊆ X`. -/
def idRel (A : Set X) : Set (X × X) :=
  {p : X × X | p.1 ∈ A ∧ p.2 = p.1}

/-- **Definition 13.2.1 (1).** A partial function `F ⊆ X × X` is a *parallel projection
in direction `d`* if `F = dirProjRel (dom F) (rng F) d`. -/
def IsParallelProjIn (F : Set (X × X)) (d : Boundary X) : Prop :=
  IsPartialFun F ∧ F = dirProjRel (Prod.fst '' F) (Prod.snd '' F) d

/-- **Definition 13.2.1 (2).** A relation `F ⊆ X × X` is a *parallel projection* if it is a
parallel projection in some direction `d : Boundary X`. -/
def IsParallelProj (F : Set (X × X)) : Prop :=
  ∃ d : Boundary X, IsParallelProjIn F d

/-- **Definition 13.2.1 (3).** A *line projection* is a parallel projection whose domain and
range are lines. -/
def IsLineProj (F : Set (X × X)) : Prop :=
  IsParallelProj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F)

lemma IsParallelProjIn.isPartialFun {F : Set (X × X)} {d : Boundary X}
    (h : IsParallelProjIn F d) : IsPartialFun F := h.1

lemma IsParallelProj.isPartialFun {F : Set (X × X)} (h : IsParallelProj F) :
    IsPartialFun F := by
  obtain ⟨_, hF⟩ := h
  exact hF.1

/-- **Example 13.2.2.** If `A, B` are flats in an affine space `X` and `d` is not subparallel
to `B`, then `dirProjRel A B d` is a flat parallel projection in direction `d`. -/
theorem dirProjRel_isParallelProjIn (hAffSp : IsAffineSpace X) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) {d : Boundary X} (hnot : ¬ IsDirSubparallel d B) :
    IsFlatRel (dirProjRel A B d) ∧ IsParallelProjIn (dirProjRel A B d) d := by
  refine ⟨dirProjRel_isFlatRel hAffSp hA hB d, dirProjRel_isPartialFun hAffSp hB hnot, ?_⟩
  ext ⟨x, y⟩
  constructor
  · intro h
    exact ⟨Set.mem_image_of_mem Prod.fst h, Set.mem_image_of_mem Prod.snd h, h.2.2⟩
  · rintro ⟨⟨⟨x', y'⟩, h1, rfl⟩, ⟨⟨x'', y''⟩, h2, rfl⟩, hdir⟩
    exact ⟨h1.1, h2.2.1, hdir⟩

/-- **Example 13.2.3.** For every proper flat `A ≠ Set.univ` in an affine space `X`,
the identity map `idRel A` is a parallel projection. -/
theorem idRel_isParallelProj (hAffSp : IsAffineSpace X) {A : Set X}
    (hA : IsFlat A) (hne : A ≠ Set.univ) :
    IsParallelProj (idRel A) := by
  by_cases hAemp : A = ∅
  · subst hAemp
    obtain ⟨L, hL, _, _, _, _⟩ :=
      exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
    refine ⟨Boundary.ofSpreading (hAffSp.isSpreadingLine hL), ?_, ?_⟩
    · intro _ _ _ h; simp [idRel] at h
    · ext ⟨x, y⟩; simp [idRel, dirProjRel]
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hAemp
    have hnot_sub : ¬ (Set.univ : Set X) ⊆ A := fun h => hne (Set.eq_univ_of_univ_subset h)
    obtain ⟨b, -, hb⟩ := Set.not_subset.mp hnot_sub
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    let d : Boundary X := Boundary.ofSpreading (hAffSp.isSpreadingLine hLab)
    have hnot : ¬ IsDirSubparallel d A := by
      intro hsub
      have hsubA : line a b ⊆ A :=
        (isSubparallel_iff_subset_of_inter_nonempty hA ⟨a, refl_left a b, ha⟩).mp
          (hsub _ (Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hLab)))
      exact hb (hsubA (refl_right a b))
    have heq : idRel A = dirProjRel A A d := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨hx, hxy⟩
        dsimp at hx hxy
        subst hxy
        exact ⟨hx, hx, rfl⟩
      · rintro ⟨hx, hy, hdir⟩
        refine ⟨hx, ?_⟩
        by_contra hxy
        have hLxy : line x y = dirLine x d :=
          (dirLine_isLine x d).line_eq (mem_dirLine x d) (hdir ▸ mem_dirLine y d)
            (Ne.symm hxy)
        have hsubA : dirLine x d ⊆ A := hLxy ▸ hA x hx y hy
        exact hnot ((isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular hA
          ⟨x, hx⟩).mpr ⟨dirLine x d, dirLine_mem x d, hsubA⟩)
    rw [heq]
    exact ⟨d, (dirProjRel_isParallelProjIn hAffSp hA hA hnot).2⟩

/-- **Proposition 13.2.4.** A partial function `F ⊆ X × X` is a parallel projection in
direction `d` if and only if there exists a line `L ∈ d.1` such that
`F = {(x, y) ∈ dom[F] × rng[F] : line x y ∥s L}`. -/
theorem isParallelProjIn_iff_exists_line (hAffSp : IsAffineSpace X)
    {F : Set (X × X)} (hfun : IsPartialFun F) (d : Boundary X) :
    IsParallelProjIn F d ↔
      ∃ L ∈ d.1, F = {p : X × X | p.1 ∈ Prod.fst '' F ∧ p.2 ∈ Prod.snd '' F ∧
        IsSubparallel (line p.1 p.2) L} := by
  have hiff_dir : ∀ (L : Set X) (_ : L ∈ d.1) (x y : X),
      dirLine x d = dirLine y d ↔ IsSubparallel (line x y) L := by
    intro L hLd x y
    have hL : IsLine L := d.isSpread.1 L hLd
    have hpar_xL : IsParallel (dirLine x d) L := by
      have hmem : dirLine x d ∈ parallelClass L := by
        rw [d.parallelClass_eq hLd]
        exact dirLine_mem x d
      exact hmem.2
    constructor
    · intro hxy
      have hsub : line x y ⊆ dirLine x d :=
        isFlat_of_isLine (dirLine_isLine x d) x (mem_dirLine x d) y (hxy ▸ mem_dirLine y d)
      exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_line x y) (isFlat_of_isLine (dirLine_isLine x d)) (isFlat_of_isLine hL)
        (isSubparallel_of_subset hsub) hpar_xL.1
    · intro hsub
      by_cases hxy : x = y
      · rw [hxy]
      · have hLxy : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
        have hpar_xyL : IsParallel (line x y) L := by
          refine ⟨hsub, ?_⟩
          have hrk_eq : rank (line x y) = rank L := by
            rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hLxy).2,
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2]
          have hBrk : rank L < 3 := by
            rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2]
            norm_num
          exact (isSubparallel_comm_of_rank_eq hAffSp.isKRanked_three (by norm_num)
            (isFlat_line x y) (isFlat_of_isLine hL) hrk_eq hBrk).mp hsub
        have hmem_d : line x y ∈ d.1 := by
          rw [← d.parallelClass_eq hLd]
          exact ⟨hLxy, hpar_xyL⟩
        have h1 : dirLine x d = line x y := dirLine_eq_of_mem hmem_d (refl_left x y)
        have h2 : dirLine y d = line x y := dirLine_eq_of_mem hmem_d (refl_right x y)
        exact h1.trans h2.symm
  constructor
  · intro ⟨_, hF⟩
    obtain ⟨x₀⟩ := d.nonempty_carrier
    refine ⟨dirLine x₀ d, dirLine_mem x₀ d, ?_⟩
    nth_rw 1 [hF]
    ext ⟨x, y⟩
    simp only [dirProjRel, Set.mem_ofPred_eq, hiff_dir (dirLine x₀ d) (dirLine_mem x₀ d)]
  · rintro ⟨L, hLd, hF⟩
    refine ⟨hfun, ?_⟩
    nth_rw 1 [hF]
    ext ⟨x, y⟩
    simp only [dirProjRel, Set.mem_ofPred_eq, hiff_dir L hLd]

/-- **Proposition 13.2.5 (1).** For every `x ∈ dom[F] ∩ rng[F]`, `(x, x) ∈ F`. -/
theorem IsParallelProjIn.self_mem_of_mem_inter {F : Set (X × X)} {d : Boundary X}
    (hF : IsParallelProjIn F d) {x : X}
    (hx_dom : x ∈ Prod.fst '' F) (hx_rng : x ∈ Prod.snd '' F) : (x, x) ∈ F := by
  rw [hF.2]
  exact ⟨hx_dom, hx_rng, rfl⟩

/-- **Proposition 13.2.5 (2).** If `dom[F] = rng[F]`, then `F = idRel (dom[F])`. -/
theorem IsParallelProjIn.eq_idRel_of_dom_eq_rng {F : Set (X × X)} {d : Boundary X}
    (hF : IsParallelProjIn F d) (heq : Prod.fst '' F = Prod.snd '' F) :
    F = idRel (Prod.fst '' F) := by
  ext ⟨x, y⟩
  constructor
  · intro hxy
    have hx_dom : x ∈ Prod.fst '' F := Set.mem_image_of_mem Prod.fst hxy
    have hxx : (x, x) ∈ F := hF.self_mem_of_mem_inter hx_dom (heq ▸ hx_dom)
    exact ⟨hx_dom, hF.1 x y x hxy hxx⟩
  · rintro ⟨hx_dom, hxy⟩
    dsimp at hx_dom hxy
    subst hxy
    exact hF.self_mem_of_mem_inter hx_dom (heq ▸ hx_dom)

/-- **Proposition 13.2.5 (3).** A parallel projection `F` is flat if and only if
`dom[F]` and `rng[F]` are flats. -/
theorem IsParallelProjIn.isFlatRel_iff (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    {d : Boundary X} (hF : IsParallelProjIn F d) :
    IsFlatRel F ↔ IsFlat (Prod.fst '' F) ∧ IsFlat (Prod.snd '' F) := by
  constructor
  · intro hflat
    have hdom_eq : Prod.fst '' F = relPreimage F Set.univ := by ext x; simp [relPreimage]
    have hrng_eq : Prod.snd '' F = relImage F Set.univ := by ext y; simp [relImage]
    exact ⟨hdom_eq ▸ hflat.2 Set.univ isFlat_univ, hrng_eq ▸ hflat.1 Set.univ isFlat_univ⟩
  · rintro ⟨hdom, hrng⟩
    rw [hF.2]
    exact dirProjRel_isFlatRel hAffSp hdom hrng d

/-- **Proposition 13.2.5 (4).** If `dom[F]` and `rng[F]` are disjoint flats, then `F` is
injective and `dom[F] ∥ rng[F]`. -/
theorem IsParallelProjIn.disjoint_flats_props (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    {d : Boundary X} (hF : IsParallelProjIn F d)
    (hdom : IsFlat (Prod.fst '' F)) (hrng : IsFlat (Prod.snd '' F))
    (hdisj : (Prod.fst '' F) ∩ (Prod.snd '' F) = ∅) :
    IsPartialInj F ∧ IsParallel (Prod.fst '' F) (Prod.snd '' F) := by
  have h := dirProjRel_disjoint_props hAffSp hdom hrng hdisj d
  rw [← hF.2] at h
  exact ⟨h.1, h.2.2.2.2⟩

/-- **Proposition 13.2.5 (5).** If `dom[F]` and `rng[F]` are two lines, then `F` is injective. -/
theorem IsParallelProjIn.isPartialInj_of_isLine (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    {d : Boundary X} (hF : IsParallelProjIn F d)
    (hdom : IsLine (Prod.fst '' F)) (hrng : IsLine (Prod.snd '' F)) :
    IsPartialInj F := by
  have hnotA : ¬ IsDirSubparallel d (Prod.fst '' F) := by
    intro hsub
    obtain ⟨a, ha_dom, _, _, _⟩ := hdom.exists_two_ne
    obtain ⟨⟨a', b⟩, hab, rfl⟩ := ha_dom
    have hLab : dirLine a' d = dirLine b d := by
      have h' := hab; rw [hF.2] at h'; exact h'.2.2
    have hdom_sub : dirLine a' d ⊆ Prod.fst '' F :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hdom)
        ⟨a', mem_dirLine a' d, Set.mem_image_of_mem Prod.fst hab⟩).mp
        (hsub _ (dirLine_mem a' d))
    have hdom_eq : dirLine a' d = Prod.fst '' F := by
      have hrk_eq : rank (dirLine a' d) = rank (Prod.fst '' F) := by
        rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (dirLine_isLine a' d)).2,
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2]
      exact hAffSp.isRanked (dirLine a' d) (Prod.fst '' F)
        (isFlat_of_isLine (dirLine_isLine a' d)) (isFlat_of_isLine hdom) hdom_sub hrk_eq
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (dirLine_isLine a' d)).2]; norm_num)
    obtain ⟨b', hb'_rng, hb'b⟩ := hrng.exists_ne b
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hb'_rng
    have hx_dom : x ∈ Prod.fst '' F := Set.mem_image_of_mem Prod.fst hxy
    have hxb : (x, b) ∈ F := by
      rw [hF.2]
      refine ⟨hx_dom, ⟨(a', b), hab, rfl⟩, ?_⟩
      have hxL : x ∈ dirLine a' d := hdom_eq ▸ hx_dom
      exact (dirLine_eq_of_mem (dirLine_mem a' d) hxL).trans hLab
    exact hb'b (hF.1 x y b hxy hxb)
  refine ⟨hF.1, fun x₁ x₂ y h1 h2 => ?_⟩
  rw [hF.2] at h1 h2
  exact dirProjRel_inv_isPartialFun hAffSp (isFlat_of_isLine hdom) hnotA y x₁ x₂ h1 h2

end ParallelProj

section ParallelShift

variable {X : Type u} [Liner X]

/-- **Definition 13.2.6 (1).** A parallel projection `P ⊆ X × X` is a *parallel shift* if
`dom[P]` and `rng[P]` are parallel flats in `X`. -/
def IsParallelShift (P : Set (X × X)) : Prop :=
  IsParallelProj P ∧ IsFlat (Prod.fst '' P) ∧ IsFlat (Prod.snd '' P) ∧
    IsParallel (Prod.fst '' P) (Prod.snd '' P)

/-- **Definition 13.2.6 (2).** A relation `T ⊆ X × X` is a *parallel translation* if it is
the composition of finitely many parallel shifts. -/
inductive IsParallelTranslation : Set (X × X) → Prop
  | of_shift {P : Set (X × X)} (hP : IsParallelShift P) : IsParallelTranslation P
  | comp {T₁ T₂ : Set (X × X)} (h₁ : IsParallelTranslation T₁)
      (h₂ : IsParallelTranslation T₂) : IsParallelTranslation (relComp T₁ T₂)

lemma IsParallelShift.isFlatRel (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsParallelShift P) : IsFlatRel P := by
  obtain ⟨⟨d, hPd⟩, hdom, hrng, _⟩ := hP
  exact (hPd.isFlatRel_iff hAffSp).mpr ⟨hdom, hrng⟩

lemma IsParallelShift.isPartialInj (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsParallelShift P) : IsPartialInj P := by
  obtain ⟨⟨d, hPd⟩, hdom, hrng, hpar⟩ := hP
  by_cases hinter : ((Prod.fst '' P) ∩ (Prod.snd '' P)).Nonempty
  · have heq : Prod.fst '' P = Prod.snd '' P :=
      (isParallel_iff_eq_of_inter_nonempty hdom hrng hinter).mp hpar
    have hPid : P = idRel (Prod.fst '' P) := hPd.eq_idRel_of_dom_eq_rng heq
    refine ⟨hPd.1, fun x₁ x₂ y h1 h2 => ?_⟩
    rw [hPid] at h1 h2
    exact h1.2.symm.trans h2.2
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    exact (hPd.disjoint_flats_props hAffSp hdom hrng hinter).1

lemma isFlatRel_relComp {F G : Set (X × X)} (hF : IsFlatRel F) (hG : IsFlatRel G) :
    IsFlatRel (relComp F G) := by
  constructor
  · intro A hA
    have heq : {y | ∃ x ∈ A, (x, y) ∈ relComp F G} =
        {y | ∃ z ∈ {w | ∃ x ∈ A, (x, w) ∈ G}, (z, y) ∈ F} := by
      ext y; simp only [relComp, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hxA, z, hxz, hzy⟩; exact ⟨z, ⟨x, hxA, hxz⟩, hzy⟩
      · rintro ⟨z, ⟨x, hxA, hxz⟩, hzy⟩; exact ⟨x, hxA, z, hxz, hzy⟩
    rw [heq]
    exact hF.1 _ (hG.1 A hA)
  · intro B hB
    have heq : {x | ∃ y ∈ B, (x, y) ∈ relComp F G} =
        {x | ∃ z ∈ {w | ∃ y ∈ B, (w, y) ∈ F}, (x, z) ∈ G} := by
      ext x; simp only [relComp, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hyB, z, hxz, hzy⟩; exact ⟨z, ⟨y, hyB, hzy⟩, hxz⟩
      · rintro ⟨z, ⟨y, hyB, hzy⟩, hxz⟩; exact ⟨y, hyB, z, hxz, hzy⟩
    rw [heq]
    exact hG.2 _ (hF.2 B hB)

omit [Liner X] in
lemma isPartialInj_relComp {F G : Set (X × X)} (hF : IsPartialInj F) (hG : IsPartialInj G) :
    IsPartialInj (relComp F G) := by
  refine ⟨fun x y₁ y₂ ⟨z₁, h1, h2⟩ ⟨z₂, h3, h4⟩ => ?_,
    fun x₁ x₂ y ⟨z₁, h1, h2⟩ ⟨z₂, h3, h4⟩ => ?_⟩
  · have hz : z₁ = z₂ := hG.1 x z₁ z₂ h1 h3
    exact hF.1 z₁ y₁ y₂ h2 (hz ▸ h4)
  · have hz : z₁ = z₂ := hF.2 z₁ z₂ y h2 h4
    exact hG.2 x₁ x₂ z₁ h1 (hz ▸ h3)

lemma IsParallelTranslation.isFlatRel (hAffSp : IsAffineSpace X) {T : Set (X × X)}
    (hT : IsParallelTranslation T) : IsFlatRel T := by
  induction hT with
  | of_shift hP => exact hP.isFlatRel hAffSp
  | comp _ _ ih1 ih2 => exact isFlatRel_relComp ih1 ih2

lemma IsParallelTranslation.isPartialInj (hAffSp : IsAffineSpace X) {T : Set (X × X)}
    (hT : IsParallelTranslation T) : IsPartialInj T := by
  induction hT with
  | of_shift hP => exact hP.isPartialInj hAffSp
  | comp _ _ ih1 ih2 => exact isPartialInj_relComp ih1 ih2

lemma IsParallelShift.isParallel_relImage (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsParallelShift P) {A : Set X} (hA : IsFlat A) :
    IsParallel (A ∩ Prod.fst '' P) (relImage P A) := by
  obtain ⟨⟨d, hPd⟩, hdom, hrng, hpar⟩ := hP
  by_cases hinter : ((Prod.fst '' P) ∩ (Prod.snd '' P)).Nonempty
  · have heq : Prod.fst '' P = Prod.snd '' P :=
      (isParallel_iff_eq_of_inter_nonempty hdom hrng hinter).mp hpar
    have hPid : P = idRel (Prod.fst '' P) := hPd.eq_idRel_of_dom_eq_rng heq
    have himg : relImage P A = A ∩ Prod.fst '' P := by
      ext y
      constructor
      · rintro ⟨x, hxA, hxy⟩
        rw [hPid] at hxy
        change x ∈ Prod.fst '' P ∧ y = x at hxy
        rcases hxy with ⟨hxdom, rfl⟩
        exact ⟨hxA, hxdom⟩
      · rintro ⟨hyA, hydom⟩
        refine ⟨y, hyA, ?_⟩
        rw [hPid]
        exact ⟨hydom, rfl⟩
    rw [himg]
    exact isParallel_refl _
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    have hAdom_flat : IsFlat (A ∩ Prod.fst '' P) := by
      intro x hx y hy z hz
      exact ⟨hA x hx.1 y hy.1 hz, hdom x hx.2 y hy.2 hz⟩
    have hdisj' : (A ∩ Prod.fst '' P) ∩ (Prod.snd '' P) = ∅ :=
      Set.eq_empty_of_subset (Set.inter_subset_inter_left _ Set.inter_subset_right) hinter
    have hprops := dirProjRel_disjoint_props hAffSp hAdom_flat hrng hdisj' d
    have hfst : Prod.fst '' dirProjRel (A ∩ Prod.fst '' P) (Prod.snd '' P) d =
        A ∩ Prod.fst '' P := by
      ext x
      constructor
      · rintro ⟨⟨x', y'⟩, ⟨hx', _, _⟩, rfl⟩; exact hx'
      · rintro ⟨hxA, ⟨⟨x', y'⟩, hxy', rfl⟩⟩
        have hxy'' := hxy'
        rw [hPd.2] at hxy''
        exact ⟨(x', y'), ⟨⟨hxA, hxy''.1⟩, hxy''.2.1, hxy''.2.2⟩, rfl⟩
    have hsnd : Prod.snd '' dirProjRel (A ∩ Prod.fst '' P) (Prod.snd '' P) d = relImage P A := by
      ext y
      constructor
      · rintro ⟨⟨x, y'⟩, ⟨⟨hxA, hxdom⟩, hyrng, hdir⟩, rfl⟩
        refine ⟨x, hxA, ?_⟩
        rw [hPd.2]
        exact ⟨hxdom, hyrng, hdir⟩
      · rintro ⟨x, hxA, hxy⟩
        have hxy' := hxy
        rw [hPd.2] at hxy'
        exact ⟨(x, y), ⟨⟨hxA, hxy'.1⟩, hxy'.2.1, hxy'.2.2⟩, rfl⟩
    rw [hfst, hsnd] at hprops
    exact hprops.2.2.2.2

lemma IsParallelTranslation.isParallel_relImage (hAffSp : IsAffineSpace X) {T : Set (X × X)}
    (hT : IsParallelTranslation T) {A : Set X} (hA : IsFlat A) :
    IsParallel (A ∩ Prod.fst '' T) (relImage T A) := by
  induction hT generalizing A with
  | of_shift hP => exact hP.isParallel_relImage hAffSp hA
  | @comp T₁ T₂ h₁ h₂ ih1 ih2 =>
    have hflat1 := h₁.isFlatRel hAffSp
    have hflat2 := h₂.isFlatRel hAffSp
    have hinj2 := h₂.isPartialInj hAffSp
    have hdom_flat : IsFlat (Prod.fst '' relComp T₁ T₂) := by
      have heq : Prod.fst '' relComp T₁ T₂ = relPreimage (relComp T₁ T₂) Set.univ := by
        ext x; simp [relPreimage]
      rw [heq]
      exact (isFlatRel_relComp hflat1 hflat2).2 Set.univ isFlat_univ
    let A' : Set X := A ∩ Prod.fst '' relComp T₁ T₂
    have hA'flat : IsFlat A' := fun x hx y hy z hz =>
      ⟨hA x hx.1 y hy.1 hz, hdom_flat x hx.2 y hy.2 hz⟩
    have hA'_sub_dom2 : A' ⊆ Prod.fst '' T₂ := by
      rintro x ⟨_, ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩⟩
      exact ⟨(x', z), hxz, rfl⟩
    have h1_par : IsParallel A' (relImage T₂ A') := by
      have h := ih2 hA'flat
      rwa [Set.inter_eq_left.mpr hA'_sub_dom2] at h
    have himg2_flat : IsFlat (relImage T₂ A') := hflat2.1 A' hA'flat
    have himg2_sub_dom1 : relImage T₂ A' ⊆ Prod.fst '' T₁ := by
      rintro z ⟨x, ⟨_, ⟨⟨x', y'⟩, ⟨z', hxz', hz'y'⟩, rfl⟩⟩, hxz⟩
      have hzz' : z = z' := hinj2.1 x' z z' hxz hxz'
      rw [hzz']
      exact Set.mem_image_of_mem Prod.fst hz'y'
    have h2_par : IsParallel (relImage T₂ A') (relImage T₁ (relImage T₂ A')) := by
      have h := ih1 himg2_flat
      rwa [Set.inter_eq_left.mpr himg2_sub_dom1] at h
    have himg12_eq : relImage T₁ (relImage T₂ A') = relImage (relComp T₁ T₂) A := by
      ext y
      simp only [relImage, relComp, A', Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨z, ⟨x, ⟨hxA, _⟩, hxz⟩, hzy⟩
        exact ⟨x, hxA, z, hxz, hzy⟩
      · rintro ⟨x, hxA, z, hxz, hzy⟩
        exact ⟨z, ⟨x, ⟨hxA, ⟨(x, y), ⟨z, hxz, hzy⟩, rfl⟩⟩, hxz⟩, hzy⟩
    rw [himg12_eq] at h2_par
    exact isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      hA'flat himg2_flat ((isFlatRel_relComp hflat1 hflat2).1 A hA) h1_par h2_par

/-- **Proposition 13.2.7.** For every parallel translation `T` in an affine space `X`,
the flats `dom[T]` and `rng[T]` are parallel. -/
theorem IsParallelTranslation.isParallel_dom_rng (hAffSp : IsAffineSpace X) {T : Set (X × X)}
    (hT : IsParallelTranslation T) :
    IsParallel (Prod.fst '' T) (Prod.snd '' T) := by
  have h := hT.isParallel_relImage hAffSp isFlat_univ
  have hdom : Set.univ ∩ Prod.fst '' T = Prod.fst '' T := Set.univ_inter _
  have hrng : relImage T Set.univ = Prod.snd '' T := by ext y; simp [relImage]
  rwa [hdom, hrng] at h

end ParallelShift

section EquivInvariance

variable {X Y : Type u} [Liner X] [Liner Y]

/-- Conjugation of a relation `R ⊆ X × X` by a liner equivalence `e : LinerEquiv X Y`. -/
def relConj (e : LinerEquiv X Y) (R : Set (X × X)) : Set (Y × Y) :=
  {q : Y × Y | (e.symm q.1, e.symm q.2) ∈ R}

lemma LinerEquiv.isSpreadingLine_image (e : LinerEquiv X Y) {L : Set X}
    (hL : IsSpreadingLine L) : IsSpreadingLine (e '' L) := by
  have heL : IsLine (e '' L) := (e.isLine_image_iff L).mpr hL.1
  have hpc : parallelClass (e '' L) = (fun M => e '' M) '' parallelClass L := by
    ext N
    constructor
    · rintro ⟨hN, hpar⟩
      refine ⟨e.symm '' N, ⟨(e.symm.isLine_image_iff N).mpr hN, ?_⟩, e.image_symm_image N⟩
      have h := e.symm.isParallel_image hpar
      change IsParallel (e.symm '' _) (e.symm '' (e.symm.symm '' _)) at h
      rwa [e.symm.image_symm_image] at h
    · rintro ⟨M, ⟨hM, hpar⟩, rfl⟩
      exact ⟨(e.isLine_image_iff M).mpr hM, e.isParallel_image hpar⟩
  refine ⟨heL, ⟨fun N hN => hN.1, fun y => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨M, ⟨hMpc, hyM⟩, huniq⟩ := hL.2.1.2 (e.symm y)
    refine ⟨e '' M, ⟨?_, ⟨e.symm y, hyM, e.apply_symm_apply y⟩⟩, fun N ⟨hNpc, hyN⟩ => ?_⟩
    · rw [hpc]; exact ⟨M, hMpc, rfl⟩
    · rw [hpc] at hNpc
      obtain ⟨M', hM'pc, rfl⟩ := hNpc
      have hmem : e.symm y ∈ M' := by
        obtain ⟨x, hxM', hxy⟩ := hyN
        have : x = e.symm y := by rw [← hxy]; exact (e.symm_apply_apply x).symm
        exact this ▸ hxM'
      rw [huniq M' ⟨hM'pc, hmem⟩]
  · rw [hpc] at hN
    obtain ⟨M, hMpc, rfl⟩ := hN
    have hpcM : parallelClass (e '' M) = (fun K => e '' K) '' parallelClass M := by
      ext K
      constructor
      · rintro ⟨hK, hpar⟩
        refine ⟨e.symm '' K, ⟨(e.symm.isLine_image_iff K).mpr hK, ?_⟩, e.image_symm_image K⟩
        have h := e.symm.isParallel_image hpar
        change IsParallel (e.symm '' _) (e.symm '' (e.symm.symm '' _)) at h
        rwa [e.symm.image_symm_image] at h
      · rintro ⟨K, ⟨hK, hpar⟩, rfl⟩
        exact ⟨(e.isLine_image_iff K).mpr hK, e.isParallel_image hpar⟩
    rw [hpc, hpcM, hL.2.2 M hMpc]

/-- Pushforward of a direction `d : Boundary X` along `e : LinerEquiv X Y`. -/
def LinerEquiv.mapBoundary (e : LinerEquiv X Y) (d : Boundary X) : Boundary Y :=
  ⟨(fun L => e '' L) '' d.1, by
    obtain ⟨L, hL, hd⟩ := d.2
    refine ⟨e '' L, e.isSpreadingLine_image hL, ?_⟩
    rw [hd]
    ext N
    constructor
    · rintro ⟨M, ⟨hM, hpar⟩, rfl⟩
      exact ⟨(e.isLine_image_iff M).mpr hM, e.isParallel_image hpar⟩
    · rintro ⟨hN, hpar⟩
      refine ⟨e.symm '' N, ⟨(e.symm.isLine_image_iff N).mpr hN, ?_⟩, e.image_symm_image N⟩
      have h := e.symm.isParallel_image hpar
      change IsParallel (e.symm '' _) (e.symm '' (e.symm.symm '' _)) at h
      rwa [e.symm.image_symm_image] at h⟩

lemma LinerEquiv.dirLine_mapBoundary (e : LinerEquiv X Y) (x : X) (d : Boundary X) :
    dirLine (e x) (e.mapBoundary d) = e '' dirLine x d :=
  dirLine_eq_of_mem ⟨dirLine x d, dirLine_mem x d, rfl⟩ ⟨x, mem_dirLine x d, rfl⟩

lemma relConj_fst_image (e : LinerEquiv X Y) (R : Set (X × X)) :
    Prod.fst '' relConj e R = e '' (Prod.fst '' R) := by
  ext y
  simp only [Set.mem_image, Prod.exists, relConj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y₁, y₂, h, rfl⟩
    exact ⟨e.symm y₁, ⟨e.symm y₁, e.symm y₂, h, rfl⟩, e.apply_symm_apply y₁⟩
  · rintro ⟨x, ⟨x₁, x₂, h, rfl⟩, rfl⟩
    refine ⟨e x₁, e x₂, ?_, rfl⟩
    change (e.toEquiv.symm (e.toEquiv x₁), e.toEquiv.symm (e.toEquiv x₂)) ∈ R
    rw [e.toEquiv.symm_apply_apply, e.toEquiv.symm_apply_apply]
    exact h

lemma relConj_snd_image (e : LinerEquiv X Y) (R : Set (X × X)) :
    Prod.snd '' relConj e R = e '' (Prod.snd '' R) := by
  ext y
  simp only [Set.mem_image, Prod.exists, relConj, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y₁, y₂, h, rfl⟩
    exact ⟨e.symm y₂, ⟨e.symm y₁, e.symm y₂, h, rfl⟩, e.apply_symm_apply y₂⟩
  · rintro ⟨x, ⟨x₁, x₂, h, rfl⟩, rfl⟩
    refine ⟨e x₁, e x₂, ?_, rfl⟩
    change (e.toEquiv.symm (e.toEquiv x₁), e.toEquiv.symm (e.toEquiv x₂)) ∈ R
    rw [e.toEquiv.symm_apply_apply, e.toEquiv.symm_apply_apply]
    exact h

/-- **Exercise 13.2.8.** If `e : LinerEquiv X Y` is an isomorphism of liners, then for every
(flat) parallel projection `P ⊆ X × X`, `relConj e P` is a (flat) parallel projection. -/
theorem LinerEquiv.isParallelProj_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : IsParallelProj P) : IsParallelProj (relConj e P) := by
  obtain ⟨d, hfun, hPeq⟩ := hP
  refine ⟨e.mapBoundary d, ?_, ?_⟩
  · intro y z₁ z₂ h1 h2
    have heq := hfun (e.symm y) (e.symm z₁) (e.symm z₂) h1 h2
    simpa [e.apply_symm_apply] using congrArg e heq
  · ext ⟨y₁, y₂⟩
    simp only [dirProjRel, relConj_fst_image, relConj_snd_image, Set.mem_ofPred_eq]
    change (e.symm y₁, e.symm y₂) ∈ P ↔ _
    nth_rw 1 [hPeq]
    simp only [dirProjRel, Set.mem_ofPred_eq]
    have h1 : y₁ ∈ e '' (Prod.fst '' P) ↔ e.symm y₁ ∈ Prod.fst '' P := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        change e.toEquiv.symm (e.toEquiv x) ∈ Prod.fst '' P
        rwa [e.toEquiv.symm_apply_apply]
      · intro h; exact ⟨e.symm y₁, h, e.apply_symm_apply y₁⟩
    have h2 : y₂ ∈ e '' (Prod.snd '' P) ↔ e.symm y₂ ∈ Prod.snd '' P := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        change e.toEquiv.symm (e.toEquiv x) ∈ Prod.snd '' P
        rwa [e.toEquiv.symm_apply_apply]
      · intro h; exact ⟨e.symm y₂, h, e.apply_symm_apply y₂⟩
    have h3 : dirLine y₁ (e.mapBoundary d) = dirLine y₂ (e.mapBoundary d) ↔
        dirLine (e.symm y₁) d = dirLine (e.symm y₂) d := by
      have hd1 : dirLine y₁ (e.mapBoundary d) = e '' dirLine (e.symm y₁) d := by
        have h := e.dirLine_mapBoundary (e.symm y₁) d
        rwa [e.apply_symm_apply] at h
      have hd2 : dirLine y₂ (e.mapBoundary d) = e '' dirLine (e.symm y₂) d := by
        have h := e.dirLine_mapBoundary (e.symm y₂) d
        rwa [e.apply_symm_apply] at h
      rw [hd1, hd2, Set.image_eq_image e.injective]
    rw [h1, h2, h3]

theorem LinerEquiv.isFlatRel_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hflat : IsFlatRel P) : IsFlatRel (relConj e P) := by
  constructor
  · intro A hA
    have hA' : IsFlat (e.symm '' A) := (e.symm.isFlat_image_iff A).mpr hA
    have heq : {y | ∃ x ∈ A, (x, y) ∈ relConj e P} =
        e '' {z | ∃ w ∈ e.symm '' A, (w, z) ∈ P} := by
      ext y
      simp only [relConj, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨x, hxA, hxy⟩
        exact ⟨e.symm y, ⟨e.symm x, ⟨x, hxA, rfl⟩, hxy⟩, e.apply_symm_apply y⟩
      · rintro ⟨z, ⟨w, ⟨x, hxA, rfl⟩, hwz⟩, rfl⟩
        refine ⟨x, hxA, ?_⟩
        change (e.toEquiv.symm x, e.toEquiv.symm (e.toEquiv z)) ∈ P
        rwa [e.toEquiv.symm_apply_apply]
    rw [heq]
    exact (e.isFlat_image_iff _).mpr (hflat.1 _ hA')
  · intro B hB
    have hB' : IsFlat (e.symm '' B) := (e.symm.isFlat_image_iff B).mpr hB
    have heq : {x | ∃ y ∈ B, (x, y) ∈ relConj e P} =
        e '' {w | ∃ z ∈ e.symm '' B, (w, z) ∈ P} := by
      ext x
      simp only [relConj, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨y, hyB, hxy⟩
        exact ⟨e.symm x, ⟨e.symm y, ⟨y, hyB, rfl⟩, hxy⟩, e.apply_symm_apply x⟩
      · rintro ⟨w, ⟨z, ⟨y, hyB, rfl⟩, hwz⟩, rfl⟩
        refine ⟨y, hyB, ?_⟩
        change (e.toEquiv.symm (e.toEquiv w), e.toEquiv.symm y) ∈ P
        rwa [e.toEquiv.symm_apply_apply]
    rw [heq]
    exact (e.isFlat_image_iff _).mpr (hflat.2 _ hB')

end EquivInvariance

end Liner
