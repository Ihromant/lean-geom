import LeanGeom.Liner.ParallelProjections.Thalesian
import LeanGeom.Liner.Desargues

/-!
# Translations versus Line Translations (Chapter 13, §13.5, Part 1)

This file formalizes the first part of Section 13.5 of the textbook:
- Restriction of a translation to a non-invariant line is a line shift (Proposition 13.5.1);
- Restriction of a translation to any line is a line translation when the translation orbit
  does not have rank 2 (Proposition 13.5.2);
- Commutativity of line shifts and line translations with translations preserving their
  domain (Lemma 13.5.4, Theorem 13.5.5);
- Gleason's Theorem characterizing restrictions of translations to a line
  (Theorem 13.5.6, Claims 13.5.7–13.5.9).
-/

open scoped Cardinal

namespace Liner

section EquivRestrict

variable {X : Type u} [Liner X]

/-- The restriction of an automorphism `T : LinerEquiv X X` to a subset `A ⊆ X`,
viewed as a relation in `Set (X × X)`. -/
def equivRestrict (T : LinerEquiv X X) (A : Set X) : Set (X × X) :=
  {p : X × X | p.1 ∈ A ∧ p.2 = T p.1}

lemma equivRestrict_fst_image (T : LinerEquiv X X) (A : Set X) :
    Prod.fst '' equivRestrict T A = A := by
  ext x
  simp only [Set.mem_image, Prod.exists, equivRestrict, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, _⟩, rfl⟩; exact ha
  · intro hx; exact ⟨x, T x, ⟨hx, rfl⟩, rfl⟩

lemma equivRestrict_snd_image (T : LinerEquiv X X) (A : Set X) :
    Prod.snd '' equivRestrict T A = T '' A := by
  ext y
  simp only [Set.mem_image, Prod.exists, equivRestrict, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, T a, ⟨ha, rfl⟩, rfl⟩

lemma equivRestrict_isPartialInj (T : LinerEquiv X X) (A : Set X) :
    IsPartialInj (equivRestrict T A) :=
  ⟨fun _ _ _ h1 h2 => h1.2.trans h2.2.symm,
   fun _ _ _ h1 h2 => T.injective (h1.2.symm.trans h2.2)⟩

lemma equivRestrict_one (A : Set X) :
    equivRestrict (1 : LinerEquiv X X) A = idRel A := by
  ext ⟨x, y⟩
  simp [equivRestrict, idRel]

lemma equivRestrict_mul (T₁ T₂ : LinerEquiv X X) (A : Set X) :
    equivRestrict (T₁ * T₂) A = relComp (equivRestrict T₁ (T₂ '' A)) (equivRestrict T₂ A) := by
  ext ⟨x, y⟩
  simp only [equivRestrict, relComp, Set.mem_ofPred_eq, LinerEquiv.mul_apply]
  constructor
  · rintro ⟨hx, rfl⟩
    exact ⟨T₂ x, ⟨hx, rfl⟩, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hx, rfl⟩, ⟨_, rfl⟩⟩
    exact ⟨hx, rfl⟩

lemma idRel_isLineShift (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    IsLineShift (idRel L) := by
  have hne : L ≠ Set.univ := by
    intro h
    have hrk : rank (Set.univ : Set X) = 2 := by
      rw [← h]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
    have h3 := hAffSp.three_le_rank
    rw [hrk] at h3
    exact absurd h3 (by norm_num)
  have hdom : Prod.fst '' idRel L = L := by
    ext x; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, ⟨hx, _⟩, rfl⟩ => hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩
  have hrng : Prod.snd '' idRel L = L := by
    ext y; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, ⟨hx, rfl⟩, rfl⟩ => hx, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩
  refine ⟨⟨idRel_isParallelProj hAffSp (isFlat_of_isLine hL) hne, ?_, ?_⟩, ?_⟩
  · rw [hdom]; exact hL
  · rw [hrng]; exact hL
  · rw [hdom, hrng]; exact isParallel_refl L

/-- **Proposition 13.5.1.** Let `T` be a translation of an affine space `X`. For every line `L`
with `T '' L ≠ L`, the restriction `equivRestrict T L` is a line shift of `X`. -/
theorem IsTranslation.equivRestrict_isLineShift (hAffSp : IsAffineSpace X)
    {T : LinerEquiv X X} (hT : IsTranslation T) {L : Set X} (hL : IsLine L)
    (hne : T '' L ≠ L) :
    IsLineShift (equivRestrict T L) := by
  have hTne : T ≠ 1 := fun h => hne (by rw [h, LinerEquiv.one_image])
  have hTL : IsLine (T '' L) := (T.isLine_image_iff L).mpr hL
  have hpar : IsParallel (T '' L) L := hT.isDilation L hL
  have hdisj : (T '' L) ∩ L = ∅ := by
    by_contra h
    exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hTL) (isFlat_of_isLine hL)
      (Set.nonempty_iff_ne_empty.mpr h)).mp hpar)
  obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
  have hab : a ≠ T a := (hT.apply_ne_self hTne a).symm
  have hLab : IsLine (line a (T a)) := ⟨a, T a, hab, rfl⟩
  let d : Boundary X := Boundary.ofSpreading (hAffSp.isSpreadingLine hLab)
  have horb_mem : ∀ x : X, line x (T x) ∈ d.1 := by
    intro x
    have hxne : x ≠ T x := (hT.apply_ne_self hTne x).symm
    have hpar_x : IsParallel (line x (T x)) (line a (T a)) :=
      hT.orbitLines_isParallel hAffSp.isKRanked_three hTne
        (line_mem_orbitLines T x) (line_mem_orbitLines T a)
    rw [← d.parallelClass_eq (Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hLab))]
    exact ⟨⟨x, T x, hxne, rfl⟩, hpar_x⟩
  have hproj : IsParallelProjIn (equivRestrict T L) d := by
    refine ⟨(equivRestrict_isPartialInj T L).1, ?_⟩
    rw [equivRestrict_fst_image, equivRestrict_snd_image]
    ext ⟨x, y⟩
    simp only [equivRestrict, dirProjRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxL, rfl⟩
      refine ⟨hxL, ⟨x, hxL, rfl⟩, ?_⟩
      rw [dirLine_eq_of_mem (horb_mem x) (refl_left x (T x)),
          dirLine_eq_of_mem (horb_mem x) (refl_right x (T x))]
    · rintro ⟨hxL, hyTL, hdir⟩
      refine ⟨hxL, ?_⟩
      have hdx : dirLine x d = line x (T x) := dirLine_eq_of_mem (horb_mem x) (refl_left x (T x))
      have hy_on : y ∈ line x (T x) := by
        rw [← hdx, hdir]; exact mem_dirLine y d
      by_contra hyTx
      have hTxTL : T x ∈ T '' L := ⟨x, hxL, rfl⟩
      have heq : line x (T x) = T '' L :=
        (line_eq_of_mem hy_on (refl_right x (T x)) hyTx).symm.trans (hTL.line_eq hyTL hTxTL hyTx)
      exact not_mem_of_inter_eq_empty hdisj (heq ▸ refl_left x (T x)) hxL
  refine ⟨⟨⟨d, hproj⟩, ?_, ?_⟩, ?_⟩
  · rw [equivRestrict_fst_image]; exact hL
  · rw [equivRestrict_snd_image]; exact hTL
  · rw [equivRestrict_fst_image, equivRestrict_snd_image]; exact isParallel_symm hpar

/-- **Proposition 13.5.2.** If `rank {T o | IsTranslation T} ≠ 2` for some `o : X`, then
for every translation `T` and every line `L`, `equivRestrict T L` is a line translation. -/
theorem IsTranslation.equivRestrict_isLineTranslation (hAffSp : IsAffineSpace X)
    {o : X} (hrk : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2)
    {T : LinerEquiv X X} (hT : IsTranslation T) {L : Set X} (hL : IsLine L) :
    IsLineTranslation (equivRestrict T L) := by
  by_cases hT1 : T = 1
  · subst hT1
    rw [equivRestrict_one]
    have hS := idRel_isLineShift hAffSp hL
    exact ⟨hS.1.isPartialInj hAffSp, hS.1.2.1, hS.1.2.2, .of_lineShift hS⟩
  by_cases hTL : T '' L ≠ L
  · have hS := hT.equivRestrict_isLineShift hAffSp hL hTL
    exact ⟨hS.1.isPartialInj hAffSp, hS.1.2.1, hS.1.2.2, .of_lineShift hS⟩
  push Not at hTL
  have ho_ne : T o ≠ o := hT.apply_ne_self hT1 o
  have hA_ex : ∃ A : LinerEquiv X X, IsTranslation A ∧ A o ∉ line o (T o) := by
    by_contra hall
    push Not at hall
    set O := {x : X | ∃ A : LinerEquiv X X, IsTranslation A ∧ A o = x}
    have hsub : O ⊆ line o (T o) := by
      rintro x ⟨A, hA, rfl⟩; exact hall A hA
    have hsup : ({o, T o} : Set X) ⊆ O := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨1, isTranslation_one, rfl⟩
      · exact ⟨T, hT, rfl⟩
    have hle1 : (2 : Cardinal.{u}) ≤ rank O := by
      have hL0 : IsLine (line o (T o)) := ⟨o, T o, ho_ne.symm, rfl⟩
      calc (2 : Cardinal.{u}) = rank (line o (T o)) :=
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hL0).2.symm
        _ = rank ({o, T o} : Set X) := by rw [← flatHull_pair, rank_flatHull]
        _ ≤ rank O := rank_mono hsup
    have hle2 : rank O ≤ 2 := by
      have hL0 : IsLine (line o (T o)) := ⟨o, T o, ho_ne.symm, rfl⟩
      exact (rank_mono hsub).trans (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp hL0).2)
    exact hrk (le_antisymm hle2 hle1)
  obtain ⟨A, hA, hAo_not⟩ := hA_ex
  have hA1 : A ≠ 1 := fun h => hAo_not (by rw [h, LinerEquiv.one_apply]; exact refl_left o (T o))
  have hAL_ne : A '' L ≠ L := by
    intro hAL
    obtain ⟨x, hxL, _, _, _⟩ := hL.exists_two_ne
    have hTxL : T x ∈ L := hTL ▸ ⟨x, hxL, rfl⟩
    have hAxL : A x ∈ L := hAL ▸ ⟨x, hxL, rfl⟩
    have hL_eq_T : line x (T x) = L := hL.line_eq hxL hTxL (hT.apply_ne_self hT1 x).symm
    have hL_eq_A : line x (A x) = L := hL.line_eq hxL hAxL (hA.apply_ne_self hA1 x).symm
    have hpar_oT : IsParallel (line o (T o)) L :=
      hL_eq_T ▸ hT.orbitLines_isParallel hAffSp.isKRanked_three hT1
        (line_mem_orbitLines T o) (line_mem_orbitLines T x)
    have hpar_oA : IsParallel (line o (A o)) L :=
      hL_eq_A ▸ hA.orbitLines_isParallel hAffSp.isKRanked_three hA1
        (line_mem_orbitLines A o) (line_mem_orbitLines A x)
    have hpar_AT : IsParallel (line o (A o)) (line o (T o)) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨o, A o, (hA.apply_ne_self hA1 o).symm, rfl⟩ hL
        ⟨o, T o, ho_ne.symm, rfl⟩ hpar_oA (isParallel_symm hpar_oT)
    have heq : line o (A o) = line o (T o) :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line o (A o)) (isFlat_line o (T o))
        ⟨o, refl_left o (A o), refl_left o (T o)⟩).mp hpar_AT
    exact hAo_not (heq ▸ refl_right o (A o))
  set Λ := A '' L
  have hΛ : IsLine Λ := (A.isLine_image_iff L).mpr hL
  have hAT : IsTranslation (A * T) :=
    (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hA hT
  have hAinv : IsTranslation A⁻¹ :=
    (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).inv_mem hA
  have hAT_L : (A * T) '' L = Λ := by rw [LinerEquiv.mul_image, hTL]
  have hAinv_Λ : (A⁻¹ : LinerEquiv X X) '' Λ = L := by
    change A.symm '' (A '' L) = L
    exact A.symm.image_symm_image L
  have hS1 : IsLineShift (equivRestrict (A * T) L) :=
    hAT.equivRestrict_isLineShift hAffSp hL (hAT_L.trans_ne hAL_ne)
  have hS2 : IsLineShift (equivRestrict A⁻¹ Λ) :=
    hAinv.equivRestrict_isLineShift hAffSp hΛ (hAinv_Λ.trans_ne hAL_ne.symm)
  have hcomp : equivRestrict T L = relComp (equivRestrict A⁻¹ Λ) (equivRestrict (A * T) L) := by
    have h := equivRestrict_mul A⁻¹ (A * T) L
    rw [hAT_L, inv_mul_cancel_left] at h
    exact h
  rw [hcomp]
  exact ⟨equivRestrict_isPartialInj T L |> (hcomp ▸ ·),
    by rw [← hcomp, equivRestrict_fst_image]; exact hL,
    by rw [← hcomp, equivRestrict_snd_image, hTL]; exact hL,
    .comp (.of_lineShift hS2) (.of_lineShift hS1)⟩

end EquivRestrict

section Commutativity

variable {X : Type u} [Liner X]

lemma IsTranslation.image_eq_of_isParallel (hAffSp : IsAffineSpace X)
    {T : LinerEquiv X X} (hT : IsTranslation T) {L Λ : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) (hTL : T '' L = L) (hpar : IsParallel Λ L) :
    T '' Λ = Λ := by
  by_cases hT1 : T = 1
  · rw [hT1, LinerEquiv.one_image]
  obtain ⟨x, hxL, _, _, _⟩ := hL.exists_two_ne
  obtain ⟨y, hyΛ, _, _, _⟩ := hΛ.exists_two_ne
  have hL_orb : L ∈ orbitLines T := by
    have hTxL : T x ∈ L := hTL ▸ ⟨x, hxL, rfl⟩
    rw [← hL.line_eq hxL hTxL (hT.apply_ne_self hT1 x).symm]
    exact line_mem_orbitLines T x
  have hpar_yL : IsParallel (line y (T y)) L :=
    hT.orbitLines_isParallel hAffSp.isKRanked_three hT1 (line_mem_orbitLines T y) hL_orb
  have hpar_yΛ : IsParallel (line y (T y)) Λ :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      ⟨y, T y, (hT.apply_ne_self hT1 y).symm, rfl⟩ hL hΛ hpar_yL (isParallel_symm hpar)
  have hΛ_eq : line y (T y) = Λ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line y (T y)) (isFlat_of_isLine hΛ)
      ⟨y, refl_left y (T y), hyΛ⟩).mp hpar_yΛ
  exact hT.orbitLines_map_eq hT1 (hΛ_eq ▸ line_mem_orbitLines T y)

/-- **Lemma 13.5.4.** For every line shift `S` in an affine space `X` and every translation `T`
with `T '' dom[S] = dom[S]`, we have `T ∘ S = S ∘ T`. -/
lemma IsLineShift.comm_translation (hAffSp : IsAffineSpace X)
    {S : Set (X × X)} (hS : IsLineShift S) {T : LinerEquiv X X} (hT : IsTranslation T)
    (hTL : T '' (Prod.fst '' S) = Prod.fst '' S) :
    relComp (funGraph T) S = relComp S (funGraph T) := by
  set L := Prod.fst '' S
  set Λ := Prod.snd '' S
  have hL : IsLine L := hS.1.2.1
  have hΛ : IsLine Λ := hS.1.2.2
  by_cases hLΛ : L = Λ
  · obtain ⟨d, hSd⟩ := hS.1.1
    have hSid : S = idRel L := hSd.eq_idRel_of_dom_eq_rng hLΛ
    rw [hSid]
    ext ⟨x, y⟩
    simp only [relComp, funGraph, idRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hxL, rfl⟩, rfl⟩
      exact ⟨T z, rfl, hTL ▸ ⟨z, hxL, rfl⟩, rfl⟩
    · rintro ⟨z, rfl, ⟨hTxL, rfl⟩⟩
      have hxL : x ∈ L := by
        have h : T x ∈ T '' L := hTL.symm ▸ hTxL
        obtain ⟨x', hx'L, hEq⟩ := h
        exact T.injective hEq ▸ hx'L
      exact ⟨x, ⟨hxL, rfl⟩, rfl⟩
  · have hTΛ : T '' Λ = Λ := hT.image_eq_of_isParallel hAffSp hL hΛ hTL (isParallel_symm hS.2)
    have hdisj : L ∩ Λ = ∅ := by
      by_contra hne
      exact hLΛ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hΛ) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2)
    have hSfun := hS.1.1.isPartialFun
    have hpt : ∀ o s : X, (o, s) ∈ S → (T o, T s) ∈ S := by
      intro o s hos
      have hoL : o ∈ L := ⟨(o, s), hos, rfl⟩
      have hsΛ : s ∈ Λ := ⟨(o, s), hos, rfl⟩
      have hToL : T o ∈ L := hTL ▸ ⟨o, hoL, rfl⟩
      have hTsΛ : T s ∈ Λ := hTΛ ▸ ⟨s, hsΛ, rfl⟩
      obtain ⟨⟨t', st⟩, hTost, ht'eq⟩ := id hToL
      dsimp at ht'eq
      subst ht'eq
      have hstΛ : st ∈ Λ := ⟨(T o, st), hTost, rfl⟩
      have hos_ne : o ≠ s := fun h => not_mem_of_inter_eq_empty hdisj hoL (h ▸ hsΛ)
      have hTost_ne : T o ≠ st := fun h => not_mem_of_inter_eq_empty hdisj hToL (h ▸ hstΛ)
      have hToTs_ne : T o ≠ T s := fun h => hos_ne (T.injective h)
      obtain ⟨d, hSd⟩ := hS.1.1
      have hpar_os_tst : IsParallel (line (T o) st) (line o s) := by
        have h1 : line o s = dirLine o d := by
          have h := hos; rw [hSd.2] at h
          exact (dirLine_isLine o d).line_eq (mem_dirLine o d) (h.2.2 ▸ mem_dirLine s d) hos_ne
        have h2 : line (T o) st = dirLine (T o) d := by
          have h := hTost; rw [hSd.2] at h
          exact (dirLine_isLine (T o) d).line_eq (mem_dirLine (T o) d)
            (h.2.2 ▸ mem_dirLine st d) hTost_ne
        rw [h1, h2]
        exact dirLine_isParallel (T o) o d
      have hpar_ToTs_os : IsParallel (line (T o) (T s)) (line o s) := by
        have himg : T '' line o s = line (T o) (T s) := T.image_line o s
        rw [← himg]
        exact hT.isDilation (line o s) ⟨o, s, hos_ne, rfl⟩
      have hpar_both : IsParallel (line (T o) (T s)) (line (T o) st) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨T o, T s, hToTs_ne, rfl⟩ ⟨o, s, hos_ne, rfl⟩ ⟨T o, st, hTost_ne, rfl⟩
          hpar_ToTs_os (isParallel_symm hpar_os_tst)
      have hline_eq : line (T o) (T s) = line (T o) st :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line (T o) (T s)) (isFlat_line (T o) st)
          ⟨T o, refl_left (T o) (T s), refl_left (T o) st⟩).mp hpar_both
      have hTs_on : T s ∈ line (T o) st := hline_eq ▸ refl_right (T o) (T s)
      have hTs_eq_st : T s = st := by
        by_contra hne
        have hΛ_eq : line (T o) st = Λ :=
          (line_eq_of_mem hTs_on (refl_right (T o) st) hne).symm.trans (hΛ.line_eq hTsΛ hstΛ hne)
        exact not_mem_of_inter_eq_empty hdisj hToL (hΛ_eq ▸ refl_left (T o) st)
      exact hTs_eq_st ▸ hTost
    ext ⟨x, y⟩
    simp only [relComp, funGraph, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hxz, rfl⟩
      exact ⟨T x, rfl, hpt x z hxz⟩
    · rintro ⟨z, rfl, hTxy⟩
      have hTxL : T x ∈ L := ⟨(T x, y), hTxy, rfl⟩
      have hxL : x ∈ L := by
        have h : T x ∈ T '' L := hTL.symm ▸ hTxL
        obtain ⟨x', hx'L, hEq⟩ := h
        exact T.injective hEq ▸ hx'L
      obtain ⟨⟨x', s⟩, hxs, hx'eq⟩ := hxL
      dsimp at hx'eq; subst hx'eq
      have hTs : (T x', T s) ∈ S := hpt x' s hxs
      have hy_eq : y = T s := hSfun (T x') y (T s) hTxy hTs
      exact ⟨s, hxs, hy_eq⟩

private def listRelComp : List (Set (X × X)) → Set (X × X)
  | [] => idRel Set.univ
  | S :: rest => relComp S (listRelComp rest)

private lemma inLineTraMonoid_iff_exists_list (F : Set (X × X)) :
    InLineTraMonoid F ↔ ∃ l : List (Set (X × X)), (∀ S ∈ l, IsLineShift S) ∧ F = listRelComp l := by
  constructor
  · intro hF
    induction hF with
    | id => exact ⟨[], by simp, rfl⟩
    | @of_lineShift P hS =>
      refine ⟨[P], by simp [hS], ?_⟩
      simp [listRelComp, relComp_idRel_univ_right]
    | comp _ _ ih1 ih2 =>
      obtain ⟨l1, hl1, rfl⟩ := ih1
      obtain ⟨l2, hl2, rfl⟩ := ih2
      refine ⟨l1 ++ l2, fun S hS => (List.mem_append.mp hS).elim (hl1 S) (hl2 S), ?_⟩
      have h_app : ∀ l₁ : List (Set (X × X)),
          relComp (listRelComp l₁) (listRelComp l2) = listRelComp (l₁ ++ l2) := by
        intro l₁
        induction l₁ with
        | nil => simp [listRelComp, relComp_idRel_univ_left]
        | cons A as ih => simp [listRelComp, relComp_assoc, ih]
      exact h_app l1
  · rintro ⟨l, hl, rfl⟩
    induction l with
    | nil => exact .id
    | cons S rest ih =>
      exact .comp (.of_lineShift (hl S (List.mem_cons_self ..)))
        (ih fun R hR => hl R (List.mem_cons_of_mem S hR))

/-- **Theorem 13.5.5.** For every line translation `S` in an affine space `X` and every
translation `T` with `T '' dom[S] = dom[S]`, we have `T ∘ S = S ∘ T`. -/
theorem IsLineTranslation.comm_translation (hAffSp : IsAffineSpace X)
    {S : Set (X × X)} (hS : IsLineTranslation S) {T : LinerEquiv X X} (hT : IsTranslation T)
    (hTL : T '' (Prod.fst '' S) = Prod.fst '' S) :
    relComp (funGraph T) S = relComp S (funGraph T) := by
  obtain ⟨l, hl, hSeq⟩ := (inLineTraMonoid_iff_exists_list S).mp hS.2.2.2
  have haux : ∀ (m : List (Set (X × X))), (∀ R ∈ m, IsLineShift R) →
      IsLine (Prod.fst '' listRelComp m) →
      T '' (Prod.fst '' listRelComp m) = Prod.fst '' listRelComp m →
      relComp (funGraph T) (listRelComp m) = relComp (listRelComp m) (funGraph T) := by
    intro m
    induction m with
    | nil =>
      intro _ _ _
      simp [listRelComp, relComp_idRel_univ_left, relComp_idRel_univ_right]
    | cons R rest ih =>
      intro hm hdom hTm
      have hR : IsLineShift R := hm R (List.mem_cons_self ..)
      have hrest : ∀ Q ∈ rest, IsLineShift Q := fun Q hQ => hm Q (List.mem_cons_of_mem R hQ)
      cases rest with
      | nil =>
        have heq : listRelComp [R] = R := by simp [listRelComp, relComp_idRel_univ_right]
        rw [heq] at hTm ⊢
        exact hR.comm_translation hAffSp hT hTm
      | cons R' rest' =>
        set B := listRelComp (R' :: rest')
        have hB_pt : IsParallelTranslation B := by
          have haux_pt : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
              (∀ Q ∈ k, IsLineShift Q) → IsParallelTranslation (listRelComp k) := by
            intro k
            induction k with
            | nil => intro h; exact absurd rfl h
            | cons Q qs ihk =>
              intro _ hq
              cases qs with
              | nil =>
                have : listRelComp [Q] = Q := by simp [listRelComp, relComp_idRel_univ_right]
                rw [this]; exact .of_shift (hq Q (List.mem_cons_self ..)).isParallelShift
              | cons Q' qs' =>
                exact .comp (.of_shift (hq Q (List.mem_cons_self ..)).isParallelShift)
                  (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
          exact haux_pt (R' :: rest') (List.cons_ne_nil _ _) hrest
        have hB_inj : IsPartialInj B := hB_pt.isPartialInj hAffSp
        have hdom_sub : Prod.fst '' relComp R B ⊆ Prod.fst '' B := by
          rintro x ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩; exact ⟨(x', z), hxz, rfl⟩
        have hB_dom_flat : IsFlat (Prod.fst '' B) := by
          have heq : Prod.fst '' B = relPreimage B Set.univ := by ext x; simp [relPreimage]
          exact heq ▸ (hB_pt.isFlatRel hAffSp).2 Set.univ isFlat_univ
        have hB_dom_rk : rank (Prod.fst '' B) ≤ 2 := by
          have hsub_last : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
              (∀ Q ∈ k, IsLineShift Q) → rank (Prod.fst '' listRelComp k) ≤ 2 := by
            intro k
            induction k with
            | nil => intro h; exact absurd rfl h
            | cons Q qs ihk =>
              intro _ hq
              cases qs with
              | nil =>
                have : listRelComp [Q] = Q := by simp [listRelComp, relComp_idRel_univ_right]
                rw [this]
                exact le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
                  (hq Q (List.mem_cons_self ..)).1.2.1).2
              | cons Q' qs' =>
                have hsub : Prod.fst '' listRelComp (Q :: Q' :: qs') ⊆
                    Prod.fst '' listRelComp (Q' :: qs') := by
                  rintro x ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩; exact ⟨(x', z), hxz, rfl⟩
                exact (rank_mono hsub).trans
                  (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
          exact hsub_last (R' :: rest') (List.cons_ne_nil _ _) hrest
        have hB_dom_eq : Prod.fst '' relComp R B = Prod.fst '' B := by
          have hrk_dom : rank (Prod.fst '' relComp R B) = 2 :=
            ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2
          have hrk_eq : rank (Prod.fst '' relComp R B) = rank (Prod.fst '' B) :=
            le_antisymm (rank_mono hdom_sub) (hrk_dom ▸ hB_dom_rk)
          exact hAffSp.isRanked _ _ (isFlat_of_isLine hdom) hB_dom_flat hdom_sub hrk_eq
            (by rw [hrk_dom]; norm_num)
        have hB_dom_line : IsLine (Prod.fst '' B) := hB_dom_eq ▸ hdom
        have hB_rng_line : IsLine (Prod.snd '' B) := by
          have hflat_rng : IsFlat (Prod.snd '' B) := by
            have heq : Prod.snd '' B = relImage B Set.univ := by ext y; simp [relImage]
            exact heq ▸ (hB_pt.isFlatRel hAffSp).1 Set.univ isFlat_univ
          have hrk_rng : rank (Prod.snd '' B) = 2 := by
            have h1 :=
              rankRel_eq_of_isFlatPartialInj hAffSp.isRanked (hB_pt.isFlatRel hAffSp) hB_inj
            rw [← h1.2, h1.1, ((isLine_iff_isFlat_and_rank_eq_two _).mp hB_dom_line).2]
          exact (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hflat_rng, hrk_rng⟩
        have hmid : Prod.snd '' B = Prod.fst '' R := by
          obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := hdom.exists_two_ne
          obtain ⟨⟨x₁', y₁⟩, ⟨z₁, hx₁z₁, hz₁y₁⟩, rfl⟩ := hx₁
          obtain ⟨⟨x₂', y₂⟩, ⟨z₂, hx₂z₂, hz₂y₂⟩, rfl⟩ := hx₂
          have hz12 : z₁ ≠ z₂ := fun h => hx12 (hB_inj.2 x₁' x₂' z₁ hx₁z₁ (h ▸ hx₂z₂))
          exact hB_rng_line.eq_of_mem_two hR.1.2.1
            ⟨(x₁', z₁), hx₁z₁, rfl⟩ ⟨(x₂', z₂), hx₂z₂, rfl⟩
            ⟨(z₁, y₁), hz₁y₁, rfl⟩ ⟨(z₂, y₂), hz₂y₂, rfl⟩ hz12
        have hpar_R : IsParallel (Prod.fst '' R) (Prod.fst '' B) :=
          hmid ▸ isParallel_symm (hB_pt.isParallel_dom_rng hAffSp)
        have hTR : T '' (Prod.fst '' R) = Prod.fst '' R :=
          hT.image_eq_of_isParallel hAffSp hB_dom_line hR.1.2.1 (hB_dom_eq ▸ hTm) hpar_R
        have hcommB : relComp (funGraph T) B = relComp B (funGraph T) :=
          ih hrest hB_dom_line (hB_dom_eq ▸ hTm)
        have hcommR : relComp (funGraph T) R = relComp R (funGraph T) :=
          hR.comm_translation hAffSp hT hTR
        change relComp (funGraph T) (relComp R B) = relComp (relComp R B) (funGraph T)
        rw [← relComp_assoc, hcommR, relComp_assoc, hcommB, ← relComp_assoc]
  rw [hSeq] at hS hTL ⊢
  exact haux l hl hS.2.1 hTL

end Commutativity

section Gleason

variable {X : Type u} [Liner X]

private lemma exists_lineShift_between_parallel (hAffSp : IsAffineSpace X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (hpar : IsParallel L Λ)
    {x : X} (hx : x ∈ L) {y : X} (hy : y ∈ Λ) (hne : L ≠ Λ) :
    ∃ A : Set (X × X), IsLineShift A ∧ Prod.fst '' A = L ∧ Prod.snd '' A = Λ ∧ (x, y) ∈ A := by
  have hdisj : L ∩ Λ = ∅ := by
    by_contra h
    exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_of_isLine hΛ)
      (Set.nonempty_iff_ne_empty.mpr h)).mp hpar)
  obtain ⟨A, ⟨hAproj, hAdom, hArng, hAxy⟩, _⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hL hΛ (Or.inr hpar)
      hx (fun h => not_mem_of_inter_eq_empty hdisj hx h)
      hy (fun h => not_mem_of_inter_eq_empty hdisj h hy)
  exact ⟨A, ⟨hAproj, hAdom ▸ hArng ▸ hpar⟩, hAdom, hArng, hAxy⟩

/-- **Theorem 13.5.6 (Gleason, 1956).** Let `X` be an affine space, `L` a line in `X`, and
`P : L → L` a bijection. Then the following are equivalent:
(1) `P = T|_L` for some translation `T` of `X`;
(2) `S ∘ P = P ∘ S` for every line translation `S : L → L`;
(3) `(B ∘ A) ∘ P = P ∘ (B ∘ A)` for every line `Λ` and line shifts `A : L → Λ`, `B : Λ → L`;
(4) `A⁻¹ ∘ P ∘ A = B⁻¹ ∘ P ∘ B` for every line `Λ` and line shifts `A, B : Λ → L`. -/
theorem gleason_tfae (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L)
    {P : Set (X × X)} (hPinj : IsPartialInj P) (hPdom : Prod.fst '' P = L)
    (hPrng : Prod.snd '' P = L) :
    List.TFAE
      [ ∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T L = P,
        ∀ S : Set (X × X), IsLineTranslation S → Prod.fst '' S = L → Prod.snd '' S = L →
          relComp S P = relComp P S,
        ∀ (Λ : Set X), IsLine Λ → ∀ (A B : Set (X × X)),
          IsLineShift A → IsLineShift B →
          Prod.fst '' A = L → Prod.snd '' A = Λ →
          Prod.fst '' B = Λ → Prod.snd '' B = L →
          relComp (relComp B A) P = relComp P (relComp B A),
        ∀ (Λ : Set X), IsLine Λ → ∀ (A B : Set (X × X)),
          IsLineShift A → IsLineShift B →
          Prod.fst '' A = Λ → Prod.snd '' A = L →
          Prod.fst '' B = Λ → Prod.snd '' B = L →
          relComp (relInv A) (relComp P A) = relComp (relInv B) (relComp P B) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨T, hT, hTP⟩ S hS hSdom hSrng
    have hTL : T '' L = L := by
      rw [← equivRestrict_snd_image T L, hTP, hPrng]
    have hcomm := hS.comm_translation hAffSp hT (hSdom ▸ hTL)
    have hSP : relComp S P = relComp S (funGraph T) := by
      rw [← hTP]
      ext ⟨x, y⟩
      simp only [relComp, equivRestrict, funGraph, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, ⟨_, rfl⟩, hzy⟩; exact ⟨T x, rfl, hzy⟩
      · rintro ⟨z, rfl, hzy⟩
        have hTxL : T x ∈ L := hSdom ▸ ⟨(T x, y), hzy, rfl⟩
        have hxL : x ∈ L := by
          obtain ⟨x', hx'L, hEq⟩ := hTL.symm ▸ hTxL
          exact T.injective hEq ▸ hx'L
        exact ⟨T x, ⟨hxL, rfl⟩, hzy⟩
    have hPS : relComp P S = relComp (funGraph T) S := by
      rw [← hTP]
      ext ⟨x, y⟩
      simp only [relComp, equivRestrict, funGraph, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨z, hxz, ⟨_, rfl⟩⟩; exact ⟨z, hxz, rfl⟩
      · rintro ⟨z, hxz, rfl⟩
        exact ⟨z, hxz, hSrng ▸ ⟨(x, z), hxz, rfl⟩, rfl⟩
    rw [hSP, hPS, hcomm]
  tfae_have 2 → 3 := by
    intro h2 Λ hΛ A B hA hB hAdom hArng hBdom hBrng
    obtain ⟨hdomBA, hrngBA⟩ := relComp_dom_rng_of_eq (hArng.trans hBdom.symm)
    have hBA : IsLineTranslation (relComp B A) :=
      ⟨isPartialInj_relComp (hB.1.isPartialInj hAffSp) (hA.1.isPartialInj hAffSp),
        hdomBA ▸ hA.1.2.1, hrngBA ▸ hB.1.2.2,
        .comp (.of_lineShift hB) (.of_lineShift hA)⟩
    exact h2 (relComp B A) hBA (hdomBA.trans hAdom) (hrngBA.trans hBrng)
  tfae_have 3 → 4 := by
    intro h3 Λ hΛ A B hA hB hAdom hArng hBdom hBrng
    have hAinv : IsLineShift (relInv A) := hA.relInv hAffSp
    have hcomm := h3 Λ hΛ (relInv A) B hAinv hB (relInv_fst_image A ▸ hArng)
      (relInv_snd_image A ▸ hAdom) hBdom hBrng
    have hBinj := hB.1.isPartialInj hAffSp
    have hAinj := hA.1.isPartialInj hAffSp
    have hBinvB : relComp (relInv B) B = idRel Λ := by
      rw [relComp_relInv_self hBinj, hBdom]
    have hAinvA : relComp (relInv A) A = idRel Λ := by
      rw [relComp_relInv_self hAinj, hAdom]
    calc relComp (relInv A) (relComp P A)
        = relComp (idRel Λ) (relComp (relInv A) (relComp P A)) :=
          (relComp_idRel_left (by
            rintro y ⟨⟨x, y'⟩, ⟨z, _, hzy⟩, rfl⟩
            exact hAdom ▸ ⟨(y', z), hzy, rfl⟩)).symm
      _ = relComp (relComp (relInv B) B) (relComp (relInv A) (relComp P A)) := by rw [hBinvB]
      _ = relComp (relInv B) (relComp (relComp (relComp B (relInv A)) P) A) := by
          simp only [relComp_assoc]
      _ = relComp (relInv B) (relComp (relComp P (relComp B (relInv A))) A) := by rw [hcomm]
      _ = relComp (relInv B) (relComp P (relComp B (relComp (relInv A) A))) := by
          simp only [relComp_assoc]
      _ = relComp (relInv B) (relComp P (relComp B (idRel Λ))) := by rw [hAinvA]
      _ = relComp (relInv B) (relComp P B) := by
          rw [relComp_idRel_right (by rw [hBdom])]
  tfae_have 4 → 1 := by
    intro h4
    classical
    -- For each x : X, let L_x be the unique line through x parallel to L.
    have hexL : ∀ x : X, ∃! M : Set X, IsLine M ∧ x ∈ M ∧ IsParallel M L := by
      intro x
      by_cases hxL : x ∈ L
      · refine ⟨L, ⟨hL, hxL, isParallel_refl L⟩, ?_⟩
        rintro M ⟨hM, hxM, hpar⟩
        exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM) (isFlat_of_isLine hL)
          ⟨x, hxM, hxL⟩).mp hpar
      · exact existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hxL
    let Lx : X → Set X := fun x => Classical.choose (hexL x)
    have hLx_spec : ∀ x, IsLine (Lx x) ∧ x ∈ Lx x ∧ IsParallel (Lx x) L :=
      fun x => (Classical.choose_spec (hexL x)).1
    have hLx_uniq : ∀ x M, IsLine M → x ∈ M → IsParallel M L → M = Lx x :=
      fun x M hM hxM hpar => (Classical.choose_spec (hexL x)).2 M ⟨hM, hxM, hpar⟩
    have hLx_eq_L : ∀ x ∈ L, Lx x = L := fun x hx =>
      (hLx_uniq x L hL hx (isParallel_refl L)).symm
    -- Define the relation Trel ⊆ X × X via any line shift A : Lx x → L
    have hexA : ∀ x : X, ∃ A : Set (X × X),
        IsLineShift A ∧ Prod.fst '' A = Lx x ∧ Prod.snd '' A = L := by
      intro x
      by_cases hEq : Lx x = L
      · exact ⟨idRel L, idRel_isLineShift hAffSp hL,
          by rw [hEq]; ext u; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
             exact ⟨fun ⟨_, _, ⟨hu, _⟩, rfl⟩ => hu, fun hu => ⟨u, u, ⟨hu, rfl⟩, rfl⟩⟩,
          by ext u; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
             exact ⟨fun ⟨_, _, ⟨hu, rfl⟩, rfl⟩ => hu, fun hu => ⟨u, u, ⟨hu, rfl⟩, rfl⟩⟩⟩
      · obtain ⟨y, hyL, _, _, _⟩ := hL.exists_two_ne
        obtain ⟨A, hA, hAdom, hArng, _⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec x).1 hL (hLx_spec x).2.2
            (hLx_spec x).2.1 hyL hEq
        exact ⟨A, hA, hAdom, hArng⟩
    -- Helper: for any line shift A : Lx x → L, (x, y) ∈ A⁻¹ ∘ P ∘ A determines a unique y ∈ Lx x
    have hT_exist : ∀ x : X, ∃! y : X,
        ∀ A : Set (X × X), IsLineShift A → Prod.fst '' A = Lx x → Prod.snd '' A = L →
          (x, y) ∈ relComp (relInv A) (relComp P A) := by
      intro x
      obtain ⟨A₀, hA₀, hA₀dom, hA₀rng⟩ := hexA x
      have hx_dom : x ∈ Prod.fst '' A₀ := hA₀dom ▸ (hLx_spec x).2.1
      obtain ⟨⟨x', u⟩, hA₀xu, rfl⟩ := hx_dom
      have hu_dom : u ∈ Prod.fst '' P := hPdom ▸ hA₀rng ▸ ⟨(x', u), hA₀xu, rfl⟩
      obtain ⟨⟨u', v⟩, hPuv, rfl⟩ := hu_dom
      have hv_rng : v ∈ Prod.snd '' A₀ := hA₀rng ▸ hPrng ▸ ⟨(u', v), hPuv, rfl⟩
      obtain ⟨⟨y, v'⟩, hA₀yv, rfl⟩ := hv_rng
      have hmem₀ : (x', y) ∈ relComp (relInv A₀) (relComp P A₀) :=
        ⟨v', ⟨u', hA₀xu, hPuv⟩, hA₀yv⟩
      refine ⟨y, ?_, ?_⟩
      · intro A hA hAdom hArng
        rw [h4 (Lx x') (hLx_spec x').1 A A₀ hA hA₀ hAdom hArng hA₀dom hA₀rng]
        exact hmem₀
      · intro y' hy'
        have hmem' := hy' A₀ hA₀ hA₀dom hA₀rng
        have hInj : IsPartialInj (relComp (relInv A₀) (relComp P A₀)) :=
          isPartialInj_relComp ((hA₀.relInv hAffSp).1.isPartialInj hAffSp)
            (isPartialInj_relComp hPinj (hA₀.1.isPartialInj hAffSp))
        exact hInj.1 x' y' y hmem' hmem₀
    let f : X → X := fun x => Classical.choose (hT_exist x)
    have hf_spec : ∀ (x : X) (A : Set (X × X)), IsLineShift A →
        Prod.fst '' A = Lx x → Prod.snd '' A = L →
        (x, f x) ∈ relComp (relInv A) (relComp P A) :=
      fun x => (Classical.choose_spec (hT_exist x)).1
    have hf_mem_Lx : ∀ x : X, f x ∈ Lx x := by
      intro x
      obtain ⟨A, hA, hAdom, hArng⟩ := hexA x
      obtain ⟨v, _, hfv⟩ := hf_spec x A hA hAdom hArng
      exact hAdom ▸ ⟨(f x, v), hfv, rfl⟩
    have hf_Lx_eq : ∀ x : X, Lx (f x) = Lx x := fun x =>
      (hLx_uniq (f x) (Lx x) (hLx_spec x).1 (hf_mem_Lx x) (hLx_spec x).2.2).symm
    have hf_on_L : ∀ x ∈ L, (x, f x) ∈ P := by
      intro x hxL
      have hS := idRel_isLineShift hAffSp hL
      have hdom : Prod.fst '' idRel L = Lx x := by
        rw [hLx_eq_L x hxL]
        ext u; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, ⟨hu, _⟩, rfl⟩ => hu, fun hu => ⟨u, u, ⟨hu, rfl⟩, rfl⟩⟩
      have hrng : Prod.snd '' idRel L = L := by
        ext u; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
        exact ⟨fun ⟨_, _, ⟨hu, rfl⟩, rfl⟩ => hu, fun hu => ⟨u, u, ⟨hu, rfl⟩, rfl⟩⟩
      obtain ⟨v, ⟨u, ⟨_, hux⟩, hPuv⟩, ⟨_, hfv⟩⟩ := hf_spec x (idRel L) hS hdom hrng
      dsimp at hux hfv hPuv
      rw [hux, hfv] at hPuv
      exact hPuv
    have hf_bij : Function.Bijective f := by
      constructor
      · intro x₁ x₂ hEq
        have hLx_eq : Lx x₁ = Lx x₂ := by
          rw [← hf_Lx_eq x₁, hEq, hf_Lx_eq x₂]
        obtain ⟨A, hA, hAdom, hArng⟩ := hexA x₁
        have h1 := hf_spec x₁ A hA hAdom hArng
        have h2 := hf_spec x₂ A hA (hAdom.trans hLx_eq) hArng
        have hInj : IsPartialInj (relComp (relInv A) (relComp P A)) :=
          isPartialInj_relComp ((hA.relInv hAffSp).1.isPartialInj hAffSp)
            (isPartialInj_relComp hPinj (hA.1.isPartialInj hAffSp))
        exact hInj.2 x₁ x₂ (f x₁) h1 (hEq ▸ h2)
      · intro y
        obtain ⟨A, hA, hAdom, hArng⟩ := hexA y
        have hy_dom : y ∈ Prod.fst '' A := hAdom ▸ (hLx_spec y).2.1
        obtain ⟨⟨y', v⟩, hAyv, rfl⟩ := hy_dom
        have hv_rng : v ∈ Prod.snd '' P := hPrng ▸ hArng ▸ ⟨(y', v), hAyv, rfl⟩
        obtain ⟨⟨u, v'⟩, hPuv, rfl⟩ := hv_rng
        have hu_rng : u ∈ Prod.snd '' A := hArng ▸ hPdom ▸ ⟨(u, v'), hPuv, rfl⟩
        obtain ⟨⟨x, u'⟩, hAxu, rfl⟩ := hu_rng
        have hx_Lx : x ∈ Lx y' := hAdom ▸ ⟨(x, u'), hAxu, rfl⟩
        have hLx_eq : Lx x = Lx y' :=
          (hLx_uniq x (Lx y') (hLx_spec y').1 hx_Lx (hLx_spec y').2.2).symm
        have hmem : (x, y') ∈ relComp (relInv A) (relComp P A) :=
          ⟨v', ⟨u', hAxu, hPuv⟩, hAyv⟩
        have h1 := hf_spec x A hA (hAdom.trans hLx_eq.symm) hArng
        have hInj : IsPartialInj (relComp (relInv A) (relComp P A)) :=
          isPartialInj_relComp ((hA.relInv hAffSp).1.isPartialInj hAffSp)
            (isPartialInj_relComp hPinj (hA.1.isPartialInj hAffSp))
        exact ⟨x, hInj.1 x (f x) y' h1 hmem⟩
    -- Claim 13.5.7: For every x ≠ y, line (f x) (f y) ∥ line x y
    have hclaim7 : ∀ x y : X, x ≠ y → IsParallel (line (f x) (f y)) (line x y) := by
      intro x y hxy
      have hfxy : f x ≠ f y := fun h => hxy (hf_bij.1 h)
      by_cases hLx_Ly : Lx x = Lx y
      · have hy_Lx : y ∈ Lx x := hLx_Ly ▸ (hLx_spec y).2.1
        have hfy_Lx : f y ∈ Lx x := hLx_Ly ▸ hf_mem_Lx y
        have h1 : line x y = Lx x := (hLx_spec x).1.line_eq (hLx_spec x).2.1 hy_Lx hxy
        have h2 : line (f x) (f y) = Lx x :=
          (hLx_spec x).1.line_eq (hf_mem_Lx x) hfy_Lx hfxy
        rw [h1, h2]; exact isParallel_refl _
      by_cases hLx_L : Lx x = L
      · have hxL : x ∈ L := hLx_L ▸ (hLx_spec x).2.1
        have hLy_ne_L : Lx y ≠ L := fun h => hLx_Ly (hLx_L.trans h.symm)
        obtain ⟨Ay, hAy, hAydom, hAyrng, hAyyx⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec y).1 hL (hLx_spec y).2.2
            (hLx_spec y).2.1 hxL hLy_ne_L
        obtain ⟨v, ⟨u, hAyyu, hPuv⟩, hAyfyv⟩ := hf_spec y Ay hAy hAydom hAyrng
        have hux : u = x := hAy.1.1.isPartialFun y u x hAyyu hAyyx
        rw [hux] at hPuv
        have hvfx : v = f x := hPinj.1 x v (f x) hPuv (hf_on_L x hxL)
        rw [hvfx] at hAyfyv
        obtain ⟨d, hAyd⟩ := hAy.1.1
        have h1 : line y x = dirLine y d := by
          have h := hAyyx; rw [hAyd.2] at h
          exact (dirLine_isLine y d).line_eq (mem_dirLine y d) (h.2.2 ▸ mem_dirLine x d) hxy.symm
        have h2 : line (f y) (f x) = dirLine (f y) d := by
          have h := hAyfyv; rw [hAyd.2] at h
          exact (dirLine_isLine (f y) d).line_eq (mem_dirLine (f y) d)
            (h.2.2 ▸ mem_dirLine (f x) d) hfxy.symm
        rw [line_comm (f x) (f y), line_comm x y, h1, h2]
        exact dirLine_isParallel (f y) y d
      by_cases hLy_L : Lx y = L
      · have hyL : y ∈ L := hLy_L ▸ (hLx_spec y).2.1
        obtain ⟨Ax, hAx, hAxdom, hAxrng, hAxxy⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec x).1 hL (hLx_spec x).2.2
            (hLx_spec x).2.1 hyL hLx_L
        obtain ⟨v, ⟨u, hAxxu, hPuv⟩, hAxfxv⟩ := hf_spec x Ax hAx hAxdom hAxrng
        have huy : u = y := hAx.1.1.isPartialFun x u y hAxxu hAxxy
        rw [huy] at hPuv
        have hvfy : v = f y := hPinj.1 y v (f y) hPuv (hf_on_L y hyL)
        rw [hvfy] at hAxfxv
        obtain ⟨d, hAxd⟩ := hAx.1.1
        have h1 : line x y = dirLine x d := by
          have h := hAxxy; rw [hAxd.2] at h
          exact (dirLine_isLine x d).line_eq (mem_dirLine x d) (h.2.2 ▸ mem_dirLine y d) hxy
        have h2 : line (f x) (f y) = dirLine (f x) d := by
          have h := hAxfxv; rw [hAxd.2] at h
          exact (dirLine_isLine (f x) d).line_eq (mem_dirLine (f x) d)
            (h.2.2 ▸ mem_dirLine (f y) d) hfxy
        rw [h1, h2]
        exact dirLine_isParallel (f x) x d
      -- Now L, Lx x, Lx y are three distinct parallel lines
      have hdisj_xL : Lx x ∩ L = ∅ := by
        by_contra h
        exact hLx_L ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec x).1)
          (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr h)).mp (hLx_spec x).2.2)
      have hdisj_yL : Lx y ∩ L = ∅ := by
        by_contra h
        exact hLy_L ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec y).1)
          (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr h)).mp (hLx_spec y).2.2)
      have hpar_xy : IsParallel (Lx x) (Lx y) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (hLx_spec x).1 hL (hLx_spec y).1 (hLx_spec x).2.2 (isParallel_symm (hLx_spec y).2.2)
      have hdisj_xy : Lx x ∩ Lx y = ∅ := by
        by_contra h
        exact hLx_Ly ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec x).1)
          (isFlat_of_isLine (hLx_spec y).1) (Set.nonempty_iff_ne_empty.mpr h)).mp hpar_xy)
      by_cases hcopl : (line x y ∩ L).Nonempty
      · -- Case 5: line x y intersects L at z
        obtain ⟨z, hzxy, hzL⟩ := hcopl
        obtain ⟨Ax, hAx, hAxdom, hAxrng, hAxxz⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec x).1 hL (hLx_spec x).2.2
            (hLx_spec x).2.1 hzL hLx_L
        obtain ⟨Ay, hAy, hAydom, hAyrng, hAyyz⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec y).1 hL (hLx_spec y).2.2
            (hLx_spec y).2.1 hzL hLy_L
        obtain ⟨vx, ⟨ux, hAxxu, hPux⟩, hAxfx⟩ := hf_spec x Ax hAx hAxdom hAxrng
        obtain ⟨vy, ⟨uy, hAyyu, hPuy⟩, hAyfy⟩ := hf_spec y Ay hAy hAydom hAyrng
        have hux : ux = z := hAx.1.1.isPartialFun x ux z hAxxu hAxxz
        have huy : uy = z := hAy.1.1.isPartialFun y uy z hAyyu hAyyz
        rw [hux] at hPux; rw [huy] at hPuy
        have hvx : vx = f z := hPinj.1 z vx (f z) hPux (hf_on_L z hzL)
        have hvy : vy = f z := hPinj.1 z vy (f z) hPuy (hf_on_L z hzL)
        rw [hvx] at hAxfx; rw [hvy] at hAyfy
        have hxz : x ≠ z := fun h => not_mem_of_inter_eq_empty hdisj_xL (hLx_spec x).2.1 (h ▸ hzL)
        have hyz : y ≠ z := fun h => not_mem_of_inter_eq_empty hdisj_yL (hLx_spec y).2.1 (h ▸ hzL)
        have hfxz : f x ≠ f z := fun h => hxz (hf_bij.1 h)
        have hfyz : f y ≠ f z := fun h => hyz (hf_bij.1 h)
        have hpar_xz : IsParallel (line (f x) (f z)) (line x z) := by
          obtain ⟨dx, hAxd⟩ := hAx.1.1
          have h1 : line x z = dirLine x dx := by
            have h := hAxxz; rw [hAxd.2] at h
            exact (dirLine_isLine x dx).line_eq (mem_dirLine x dx) (h.2.2 ▸ mem_dirLine z dx) hxz
          have h2 : line (f x) (f z) = dirLine (f x) dx := by
            have h := hAxfx; rw [hAxd.2] at h
            exact (dirLine_isLine (f x) dx).line_eq (mem_dirLine (f x) dx)
              (h.2.2 ▸ mem_dirLine (f z) dx) hfxz
          rw [h1, h2]; exact dirLine_isParallel (f x) x dx
        have hpar_yz : IsParallel (line (f y) (f z)) (line y z) := by
          obtain ⟨dy, hAyd⟩ := hAy.1.1
          have h1 : line y z = dirLine y dy := by
            have h := hAyyz; rw [hAyd.2] at h
            exact (dirLine_isLine y dy).line_eq (mem_dirLine y dy) (h.2.2 ▸ mem_dirLine z dy) hyz
          have h2 : line (f y) (f z) = dirLine (f y) dy := by
            have h := hAyfy; rw [hAyd.2] at h
            exact (dirLine_isLine (f y) dy).line_eq (mem_dirLine (f y) dy)
              (h.2.2 ▸ mem_dirLine (f z) dy) hfyz
          rw [h1, h2]; exact dirLine_isParallel (f y) y dy
        have hline_xz : line x z = line x y := line_eq_of_mem (refl_left x y) hzxy hxz
        have hline_yz : line y z = line x y := line_eq_of_mem (refl_right x y) hzxy hyz
        have hpar_f : IsParallel (line (f x) (f z)) (line (f y) (f z)) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨f x, f z, hfxz, rfl⟩ ⟨x, y, hxy, rfl⟩ ⟨f y, f z, hfyz, rfl⟩
            (hline_xz ▸ hpar_xz) (isParallel_symm (hline_yz ▸ hpar_yz))
        have hline_f : line (f x) (f z) = line (f y) (f z) :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line (f x) (f z)) (isFlat_line (f y) (f z))
            ⟨f z, refl_right (f x) (f z), refl_right (f y) (f z)⟩).mp hpar_f
        have hline_fxy : line (f x) (f y) = line (f x) (f z) :=
          line_eq_of_mem (refl_left (f x) (f z)) (hline_f ▸ refl_left (f y) (f z)) hfxy
        rw [hline_fxy, ← hline_xz]
        exact hpar_xz
      · -- Case 6: line x y ∩ L = ∅, so L, Lx x, Lx y are non-coplanar (rank ≥ 4)
        rw [Set.not_nonempty_iff_eq_empty] at hcopl
        have hnot_copl : ¬ (rank (Lx x ∪ Lx y ∪ L) ≤ 3) := by
          intro hrk
          have hP : IsPlane (flatHull (Lx x ∪ Lx y)) := by
            have h1 : rank (Lx x ∪ Lx y) = 3 := by
              have hle := ((isParallel_lines_iff hAffSp.isKRanked_three (hLx_spec x).1
                (hLx_spec y).1).mp hpar_xy).1
              have hlt : (2 : Cardinal.{u}) < rank (Lx x ∪ Lx y) := by
                by_contra hle2
                push Not at hle2
                have h2 : rank (Lx x ∪ Lx y) = 2 :=
                  le_antisymm hle2
                    (((isLine_iff_isFlat_and_rank_eq_two _).mp (hLx_spec x).1).2 ▸
                      rank_mono Set.subset_union_left)
                have heq : Lx x = flatHull (Lx x ∪ Lx y) :=
                  hAffSp.isRanked _ _ (isFlat_of_isLine (hLx_spec x).1) (isFlat_flatHull _)
                    (Set.subset_union_left.trans (subset_flatHull _))
                    (by rw [rank_flatHull, h2, ((isLine_iff_isFlat_and_rank_eq_two _).mp
                      (hLx_spec x).1).2])
                    (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp (hLx_spec x).1).2]; norm_num)
                exact not_mem_of_inter_eq_empty hdisj_xy
                  (heq ▸ subset_flatHull _ (Or.inr (hLx_spec y).2.1)) (hLx_spec y).2.1
              exact cardinal_eq_succ_of_lt_of_le hlt hle
            exact ⟨isFlat_flatHull _, by rw [rank_flatHull, h1]⟩
          have hL_sub_P : L ⊆ flatHull (Lx x ∪ Lx y) := by
            have hsub : flatHull (Lx x ∪ Lx y) ⊆ flatHull (Lx x ∪ Lx y ∪ L) :=
              flatHull_mono Set.subset_union_left
            have hrk_eq : rank (flatHull (Lx x ∪ Lx y)) = rank (flatHull (Lx x ∪ Lx y ∪ L)) :=
              le_antisymm (rank_mono hsub) (by rw [rank_flatHull, hP.2]; exact hrk)
            have heq := hAffSp.isRanked _ _ (isFlat_flatHull _) (isFlat_flatHull _) hsub hrk_eq
              (by rw [hP.2]; norm_num)
            exact (Set.subset_union_right.trans (subset_flatHull _)).trans heq.symm.subset
          have hxy_sub_P : line x y ⊆ flatHull (Lx x ∪ Lx y) :=
            hP.1 x (subset_flatHull _ (Or.inl (hLx_spec x).2.1))
              y (subset_flatHull _ (Or.inr (hLx_spec y).2.1))
          have hpar_xyL : IsParallel (line x y) L :=
            (isParallel_lines_iff hAffSp.isKRanked_three ⟨x, y, hxy, rfl⟩ hL).mpr
              ⟨(rank_mono (Set.union_subset hxy_sub_P hL_sub_P)).trans (le_of_eq hP.2),
              Or.inr hcopl⟩
          have hpar_xy_Lx : IsParallel (line x y) (Lx x) :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              ⟨x, y, hxy, rfl⟩ hL (hLx_spec x).1 hpar_xyL (isParallel_symm (hLx_spec x).2.2)
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y)
            (isFlat_of_isLine (hLx_spec x).1) ⟨x, refl_left x y, (hLx_spec x).2.1⟩).mp hpar_xy_Lx
          exact not_mem_of_inter_eq_empty hdisj_xy (heq ▸ refl_right x y) (hLx_spec y).2.1
        have hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
          have hgt3 : (3 : Cardinal.{u}) < rank (Lx x ∪ Lx y ∪ L) := lt_of_not_ge hnot_copl
          exact (show (4 : Cardinal.{u}) = 3 + 1 by norm_num) ▸
            (cardinal_add_one_le_of_lt (by norm_num) hgt3).trans (rank_mono (Set.subset_univ _))
        obtain ⟨z, hzL, _, _, _⟩ := hL.exists_two_ne
        obtain ⟨Ax, hAx, hAxdom, hAxrng, hAxxz⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec x).1 hL (hLx_spec x).2.2
            (hLx_spec x).2.1 hzL hLx_L
        obtain ⟨Ay, hAy, hAydom, hAyrng, hAyyz⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec y).1 hL (hLx_spec y).2.2
            (hLx_spec y).2.1 hzL hLy_L
        obtain ⟨vx, ⟨ux, hAxxu, hPux⟩, hAxfx⟩ := hf_spec x Ax hAx hAxdom hAxrng
        obtain ⟨vy, ⟨uy, hAyyu, hPuy⟩, hAyfy⟩ := hf_spec y Ay hAy hAydom hAyrng
        have hux : ux = z := hAx.1.1.isPartialFun x ux z hAxxu hAxxz
        have huy : uy = z := hAy.1.1.isPartialFun y uy z hAyyu hAyyz
        rw [hux] at hPux; rw [huy] at hPuy
        have hvx : vx = f z := hPinj.1 z vx (f z) hPux (hf_on_L z hzL)
        have hvy : vy = f z := hPinj.1 z vy (f z) hPuy (hf_on_L z hzL)
        rw [hvx] at hAxfx; rw [hvy] at hAyfy
        have hxz : x ≠ z := fun h => not_mem_of_inter_eq_empty hdisj_xL (hLx_spec x).2.1 (h ▸ hzL)
        have hyz : y ≠ z := fun h => not_mem_of_inter_eq_empty hdisj_yL (hLx_spec y).2.1 (h ▸ hzL)
        have hfxz : f x ≠ f z := fun h => hxz (hf_bij.1 h)
        have hfyz : f y ≠ f z := fun h => hyz (hf_bij.1 h)
        have hpar_xz : IsParallel (line x z) (line (f x) (f z)) := by
          obtain ⟨dx, hAxd⟩ := hAx.1.1
          have h1 : line x z = dirLine x dx := by
            have h := hAxxz; rw [hAxd.2] at h
            exact (dirLine_isLine x dx).line_eq (mem_dirLine x dx) (h.2.2 ▸ mem_dirLine z dx) hxz
          have h2 : line (f x) (f z) = dirLine (f x) dx := by
            have h := hAxfx; rw [hAxd.2] at h
            exact (dirLine_isLine (f x) dx).line_eq (mem_dirLine (f x) dx)
              (h.2.2 ▸ mem_dirLine (f z) dx) hfxz
          rw [h1, h2]; exact dirLine_isParallel x (f x) dx
        have hpar_zy : IsParallel (line z y) (line (f z) (f y)) := by
          obtain ⟨dy, hAyd⟩ := hAy.1.1
          have h1 : line y z = dirLine y dy := by
            have h := hAyyz; rw [hAyd.2] at h
            exact (dirLine_isLine y dy).line_eq (mem_dirLine y dy) (h.2.2 ▸ mem_dirLine z dy) hyz
          have h2 : line (f y) (f z) = dirLine (f y) dy := by
            have h := hAyfy; rw [hAyd.2] at h
            exact (dirLine_isLine (f y) dy).line_eq (mem_dirLine (f y) dy)
              (h.2.2 ▸ mem_dirLine (f z) dy) hfyz
          rw [line_comm z y, line_comm (f z) (f y), h1, h2]; exact dirLine_isParallel y (f y) dy
        have hpara : AreParaconcurrent ({Lx x, L, Lx y} : Set (Set X)) := by
          refine Or.inl ⟨?_, ?_⟩
          · intro M hM
            rcases hM with rfl | rfl | rfl
            · exact (hLx_spec x).1
            · exact hL
            · exact (hLx_spec y).1
          · intro M₁ hM₁ M₂ hM₂
            rcases hM₁ with rfl | rfl | rfl <;> rcases hM₂ with rfl | rfl | rfl
            · exact isParallel_refl _
            · exact (hLx_spec x).2.2
            · exact hpar_xy
            · exact isParallel_symm (hLx_spec x).2.2
            · exact isParallel_refl _
            · exact isParallel_symm (hLx_spec y).2.2
            · exact isParallel_symm hpar_xy
            · exact (hLx_spec y).2.2
            · exact isParallel_refl _
        have hfzL : f z ∈ L := hLx_eq_L z hzL ▸ hf_mem_Lx z
        have hres := desargues_affine hAffSp.isAffine hAffSp.isRegular hrk4 hpara
          (a := x) (a' := f x) (b := z) (b' := f z) (c := y) (c' := f y)
          ⟨(hLx_spec x).2.1, fun h => h.elim (not_mem_of_inter_eq_empty hdisj_xL (hLx_spec x).2.1)
            (not_mem_of_inter_eq_empty hdisj_xy (hLx_spec x).2.1)⟩
          ⟨hf_mem_Lx x, fun h => h.elim (not_mem_of_inter_eq_empty hdisj_xL (hf_mem_Lx x))
            (not_mem_of_inter_eq_empty hdisj_xy (hf_mem_Lx x))⟩
          ⟨hzL, fun h => h.elim (fun h1 => not_mem_of_inter_eq_empty hdisj_xL h1 hzL)
            (fun h2 => not_mem_of_inter_eq_empty hdisj_yL h2 hzL)⟩
          ⟨hfzL, fun h => h.elim (fun h1 => not_mem_of_inter_eq_empty hdisj_xL h1 hfzL)
            (fun h2 => not_mem_of_inter_eq_empty hdisj_yL h2 hfzL)⟩
          ⟨(hLx_spec y).2.1, fun h => h.elim
            (fun h1 => not_mem_of_inter_eq_empty hdisj_xy h1 (hLx_spec y).2.1)
            (not_mem_of_inter_eq_empty hdisj_yL (hLx_spec y).2.1)⟩
          ⟨hf_mem_Lx y, fun h => h.elim
            (fun h1 => not_mem_of_inter_eq_empty hdisj_xy h1 (hf_mem_Lx y))
            (not_mem_of_inter_eq_empty hdisj_yL (hf_mem_Lx y))⟩
          hpar_xz hpar_zy
        exact isParallel_symm hres
    -- Build LinerEquiv T from f
    have hf_isLine_img : ∀ Λ : Set X, IsLine Λ → IsLine (f '' Λ) ∧ IsParallel (f '' Λ) Λ := by
      intro Λ hΛ
      obtain ⟨x, hxΛ, y, hyΛ, hxy⟩ := hΛ.exists_two_ne
      have hfxy : f x ≠ f y := fun h => hxy (hf_bij.1 h)
      have hpar_xy := hclaim7 x y hxy
      have hΛ_eq : line x y = Λ := hΛ.line_eq hxΛ hyΛ hxy
      have hsub : f '' Λ ⊆ line (f x) (f y) := by
        rintro _ ⟨z, hzΛ, rfl⟩
        by_cases hzx : z = x
        · rw [hzx]; exact refl_left (f x) (f y)
        · have hpar_xz := hclaim7 x z (Ne.symm hzx)
          have hxz_eq : line x z = line x y := line_eq_of_mem (refl_left x y) (hΛ_eq.symm ▸ hzΛ)
            (Ne.symm hzx)
          have hpar_f : IsParallel (line (f x) (f z)) (line (f x) (f y)) :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              ⟨f x, f z, fun h => hzx (hf_bij.1 h.symm), rfl⟩ ⟨x, y, hxy, rfl⟩
              ⟨f x, f y, hfxy, rfl⟩ (hxz_eq ▸ hpar_xz) (isParallel_symm hpar_xy)
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line (f x) (f z))
            (isFlat_line (f x) (f y)) ⟨f x, refl_left _ _, refl_left _ _⟩).mp hpar_f
          exact heq ▸ refl_right (f x) (f z)
      have hsup : line (f x) (f y) ⊆ f '' Λ := by
        intro w hw
        obtain ⟨z, rfl⟩ := hf_bij.2 w
        refine ⟨z, ?_, rfl⟩
        by_cases hzx : z = x
        · exact hzx ▸ hxΛ
        · have hpar_xz := hclaim7 x z (Ne.symm hzx)
          have hfxz_eq : line (f x) (f z) = line (f x) (f y) :=
            line_eq_of_mem (refl_left (f x) (f y)) hw (fun h => hzx (hf_bij.1 h.symm))
          have hpar_orig : IsParallel (line x z) (line x y) :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              ⟨x, z, Ne.symm hzx, rfl⟩ ⟨f x, f y, hfxy, rfl⟩ ⟨x, y, hxy, rfl⟩
              (hfxz_eq ▸ isParallel_symm hpar_xz) hpar_xy
          have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x z)
            (isFlat_line x y) ⟨x, refl_left _ _, refl_left _ _⟩).mp hpar_orig
          exact hΛ_eq ▸ heq ▸ refl_right x z
      have himg : f '' Λ = line (f x) (f y) := Set.Subset.antisymm hsub hsup
      rw [himg, ← hΛ_eq]
      exact ⟨⟨f x, f y, hfxy, rfl⟩, hpar_xy⟩
    have hf_flat : ∀ x y z : X, Liner.L (f x) (f y) (f z) ↔ Liner.L x y z :=
      ((isFlatFun_tfae_of_bijective hf_bij).out 3 2).mp (fun S hS => (hf_isLine_img S hS).1)
    let T : LinerEquiv X X :=
      { toEquiv := Equiv.ofBijective f hf_bij
        map_L_iff := fun {x y z} => hf_flat x y z }
    have hTdil : IsDilation T := fun Λ hΛ => by
      simpa [T] using (hf_isLine_img Λ hΛ).2
    -- Claim 13.5.8: If T o = o for some o ∉ L, then T = 1
    have hclaim8 : ∀ o : X, o ∉ L → T o = o → T = 1 := by
      intro o hoL hTo
      have hLo_ne_L : Lx o ≠ L := fun h => hoL (h ▸ (hLx_spec o).2.1)
      have hP_id : ∀ z ∈ L, (z, z) ∈ P := by
        intro z hzL
        obtain ⟨A, hA, hAdom, hArng, hAoz⟩ :=
          exists_lineShift_between_parallel hAffSp (hLx_spec o).1 hL (hLx_spec o).2.2
            (hLx_spec o).2.1 hzL hLo_ne_L
        obtain ⟨v, ⟨u, hAou, hPuv⟩, hAfov⟩ := hf_spec o A hA hAdom hArng
        have huz : u = z := hA.1.1.isPartialFun o u z hAou hAoz
        have hfo : f o = o := hTo
        have hvz : v = z := hA.1.1.isPartialFun o v z (hfo ▸ hAfov) hAoz
        rw [huz, hvz] at hPuv
        exact hPuv
      ext x
      change f x = x
      obtain ⟨A, hA, hAdom, hArng⟩ := hexA x
      obtain ⟨v, ⟨u, hAxu, hPuv⟩, hAfxv⟩ := hf_spec x A hA hAdom hArng
      have huL : u ∈ L := hArng ▸ ⟨(x, u), hAxu, rfl⟩
      have hvu : v = u := hPinj.1 u v u hPuv (hP_id u huL)
      exact (hA.1.isPartialInj hAffSp).2 (f x) x u (hvu ▸ hAfxv) hAxu
    -- Claim 13.5.9: If T o = o for any o : X, then T = 1
    have hTtra : IsTranslation T := by
      refine ⟨hTdil, ?_⟩
      by_cases hfix : fixSet T = ∅
      · exact Or.inr hfix
      · left
        obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.mpr hfix
        change T o = o at ho
        by_cases hoL : o ∈ L
        · obtain ⟨x, hxL⟩ : ∃ x : X, x ∉ L := by
            by_contra hall; push Not at hall
            have hrk : rank (Set.univ : Set X) = 2 := by
              rw [← Set.eq_univ_of_forall hall]
              exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
            have h3 := hAffSp.three_le_rank; rw [hrk] at h3; exact absurd h3 (by norm_num)
          have hLx_ne_L : Lx x ≠ L := fun h => hxL (h ▸ (hLx_spec x).2.1)
          obtain ⟨Ax, hAx, hAxdom, hAxrng, hAxxo⟩ :=
            exists_lineShift_between_parallel hAffSp (hLx_spec x).1 hL (hLx_spec x).2.2
              (hLx_spec x).2.1 hoL hLx_ne_L
          obtain ⟨v, ⟨u, hAxxu, hPuv⟩, hAxfxv⟩ := hf_spec x Ax hAx hAxdom hAxrng
          have huo : u = o := hAx.1.1.isPartialFun x u o hAxxu hAxxo
          rw [huo] at hPuv
          have hvo : v = o := hPinj.1 o v o hPuv (by
            have hfo : f o = o := ho
            have h := hf_on_L o hoL
            rwa [hfo] at h)
          rw [hvo] at hAxfxv
          have hTx : T x = x := (hAx.1.isPartialInj hAffSp).2 (f x) x o hAxfxv hAxxo
          exact hclaim8 x hxL hTx
        · exact hclaim8 o hoL ho
    refine ⟨T, hTtra, ?_⟩
    ext ⟨x, y⟩
    simp only [equivRestrict, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxL, rfl⟩; exact hf_on_L x hxL
    · intro hPxy
      have hxL : x ∈ L := hPdom ▸ ⟨(x, y), hPxy, rfl⟩
      exact ⟨hxL, hPinj.1 x y (f x) hPxy (hf_on_L x hxL)⟩
  tfae_finish

end Gleason

section TranslationSpaces

variable {X : Type u} [Liner X]

/-- **Theorem 13.5.10.** For an affine space `X`, the following are equivalent:
(1) `X` is a translation affine space (translations act transitively on `X`);
(2) every line shift is the restriction of a translation;
(3) every line translation is the restriction of a translation;
(4) every line translation `S : L → L` is the restriction of a translation. -/
theorem translation_space_tfae (hAffSp : IsAffineSpace X) :
    List.TFAE
      [ ∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y,
        ∀ S : Set (X × X), IsLineShift S →
          ∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T (Prod.fst '' S) = S,
        ∀ S : Set (X × X), IsLineTranslation S →
          ∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T (Prod.fst '' S) = S,
        ∀ (L : Set X), IsLine L → ∀ S : Set (X × X), IsLineTranslation S →
          Prod.fst '' S = L → Prod.snd '' S = L →
          ∃ T : LinerEquiv X X, IsTranslation T ∧ equivRestrict T L = S ] := by
  tfae_have 1 → 2 := by
    intro h1 S hS
    set L := Prod.fst '' S
    set Λ := Prod.snd '' S
    have hL : IsLine L := hS.1.2.1
    have hΛ : IsLine Λ := hS.1.2.2
    by_cases hLΛ : L = Λ
    · obtain ⟨d, hSd⟩ := hS.1.1
      refine ⟨1, isTranslation_one, ?_⟩
      rw [equivRestrict_one, hSd.eq_idRel_of_dom_eq_rng hLΛ]
    · have hdisj : L ∩ Λ = ∅ := by
        by_contra h
        exact hLΛ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
          (isFlat_of_isLine hΛ) (Set.nonempty_iff_ne_empty.mpr h)).mp hS.2)
      obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
      obtain ⟨⟨a', b⟩, hSab, rfl⟩ := haL
      have hbΛ : b ∈ Λ := ⟨(a', b), hSab, rfl⟩
      have hb_not_L : b ∉ L := fun h => not_mem_of_inter_eq_empty hdisj h hbΛ
      obtain ⟨T, hT, hTab⟩ := h1 a' b
      have hTL_ne : T '' L ≠ L := fun h => hb_not_L (h ▸ hTab ▸ ⟨a', ⟨(a', b), hSab, rfl⟩, rfl⟩)
      have hTshift : IsLineShift (equivRestrict T L) :=
        hT.equivRestrict_isLineShift hAffSp hL hTL_ne
      have huniq := existsUnique_lineShift_of_not_mem hAffSp hL ⟨(a', b), hSab, rfl⟩ hb_not_L
      refine ⟨T, hT, huniq.unique ⟨hTshift, equivRestrict_fst_image T L,
        ⟨⟨(a', b), hSab, rfl⟩, hTab.symm⟩⟩ ⟨hS, rfl, hSab⟩⟩
  tfae_have 2 → 3 := by
    intro h2 S hS
    obtain ⟨l, hl, hSeq⟩ := (inLineTraMonoid_iff_exists_list S).mp hS.2.2.2
    have haux : ∀ (m : List (Set (X × X))), (∀ R ∈ m, IsLineShift R) →
        IsLine (Prod.fst '' listRelComp m) →
        ∃ T : LinerEquiv X X, IsTranslation T ∧
          equivRestrict T (Prod.fst '' listRelComp m) = listRelComp m := by
      intro m
      induction m with
      | nil =>
        intro _ hdom
        have hdom_univ : Prod.fst '' listRelComp ([] : List (Set (X × X))) = Set.univ := by
          ext x; simp [listRelComp, idRel]
        rw [hdom_univ] at hdom
        have h3 := hAffSp.three_le_rank
        rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2] at h3
        exact absurd h3 (by norm_num)
      | cons R rest ih =>
        intro hm hdom
        have hR : IsLineShift R := hm R (List.mem_cons_self ..)
        have hrest : ∀ Q ∈ rest, IsLineShift Q := fun Q hQ => hm Q (List.mem_cons_of_mem R hQ)
        cases rest with
        | nil =>
          have heq : listRelComp [R] = R := by simp [listRelComp, relComp_idRel_univ_right]
          rw [heq]
          exact h2 R hR
        | cons R' rest' =>
          set B := listRelComp (R' :: rest')
          have hB_pt : IsParallelTranslation B := by
            have haux_pt : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
                (∀ Q ∈ k, IsLineShift Q) → IsParallelTranslation (listRelComp k) := by
              intro k
              induction k with
              | nil => intro h; exact absurd rfl h
              | cons Q qs ihk =>
                intro _ hq
                cases qs with
                | nil =>
                  have : listRelComp [Q] = Q := by simp [listRelComp, relComp_idRel_univ_right]
                  rw [this]; exact .of_shift (hq Q (List.mem_cons_self ..)).isParallelShift
                | cons Q' qs' =>
                  exact .comp (.of_shift (hq Q (List.mem_cons_self ..)).isParallelShift)
                    (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
            exact haux_pt (R' :: rest') (List.cons_ne_nil _ _) hrest
          have hB_inj : IsPartialInj B := hB_pt.isPartialInj hAffSp
          have hdom_sub : Prod.fst '' relComp R B ⊆ Prod.fst '' B := by
            rintro x ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩; exact ⟨(x', z), hxz, rfl⟩
          have hB_dom_flat : IsFlat (Prod.fst '' B) := by
            have heq : Prod.fst '' B = relPreimage B Set.univ := by ext x; simp [relPreimage]
            exact heq ▸ (hB_pt.isFlatRel hAffSp).2 Set.univ isFlat_univ
          have hB_dom_rk : rank (Prod.fst '' B) ≤ 2 := by
            have hsub_last : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
                (∀ Q ∈ k, IsLineShift Q) → rank (Prod.fst '' listRelComp k) ≤ 2 := by
              intro k
              induction k with
              | nil => intro h; exact absurd rfl h
              | cons Q qs ihk =>
                intro _ hq
                cases qs with
                | nil =>
                  have : listRelComp [Q] = Q := by simp [listRelComp, relComp_idRel_univ_right]
                  rw [this]
                  exact le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
                    (hq Q (List.mem_cons_self ..)).1.2.1).2
                | cons Q' qs' =>
                  have hsub : Prod.fst '' listRelComp (Q :: Q' :: qs') ⊆
                      Prod.fst '' listRelComp (Q' :: qs') := by
                    rintro x ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩; exact ⟨(x', z), hxz, rfl⟩
                  exact (rank_mono hsub).trans
                    (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
            exact hsub_last (R' :: rest') (List.cons_ne_nil _ _) hrest
          have hB_dom_eq : Prod.fst '' relComp R B = Prod.fst '' B := by
            have hrk_dom : rank (Prod.fst '' relComp R B) = 2 :=
              ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom).2
            have hrk_eq : rank (Prod.fst '' relComp R B) = rank (Prod.fst '' B) :=
              le_antisymm (rank_mono hdom_sub) (hrk_dom ▸ hB_dom_rk)
            exact hAffSp.isRanked _ _ (isFlat_of_isLine hdom) hB_dom_flat hdom_sub hrk_eq
              (by rw [hrk_dom]; norm_num)
          have hB_dom_line : IsLine (Prod.fst '' B) := hB_dom_eq ▸ hdom
          have hB_rng_line : IsLine (Prod.snd '' B) := by
            have hflat_rng : IsFlat (Prod.snd '' B) := by
              have heq : Prod.snd '' B = relImage B Set.univ := by ext y; simp [relImage]
              exact heq ▸ (hB_pt.isFlatRel hAffSp).1 Set.univ isFlat_univ
            have hrk_rng : rank (Prod.snd '' B) = 2 := by
              have h1 :=
                rankRel_eq_of_isFlatPartialInj hAffSp.isRanked (hB_pt.isFlatRel hAffSp) hB_inj
              rw [← h1.2, h1.1, ((isLine_iff_isFlat_and_rank_eq_two _).mp hB_dom_line).2]
            exact (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hflat_rng, hrk_rng⟩
          have hmid : Prod.snd '' B = Prod.fst '' R := by
            obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := hdom.exists_two_ne
            obtain ⟨⟨x₁', y₁⟩, ⟨z₁, hx₁z₁, hz₁y₁⟩, rfl⟩ := hx₁
            obtain ⟨⟨x₂', y₂⟩, ⟨z₂, hx₂z₂, hz₂y₂⟩, rfl⟩ := hx₂
            have hz12 : z₁ ≠ z₂ := fun h => hx12 (hB_inj.2 x₁' x₂' z₁ hx₁z₁ (h ▸ hx₂z₂))
            exact hB_rng_line.eq_of_mem_two hR.1.2.1
              ⟨(x₁', z₁), hx₁z₁, rfl⟩ ⟨(x₂', z₂), hx₂z₂, rfl⟩
              ⟨(z₁, y₁), hz₁y₁, rfl⟩ ⟨(z₂, y₂), hz₂y₂, rfl⟩ hz12
          obtain ⟨TB, hTB, hTB_eq⟩ := ih hrest hB_dom_line
          obtain ⟨TR, hTR, hTR_eq⟩ := h2 R hR
          have hTB_img : TB '' (Prod.fst '' B) = Prod.fst '' R := by
            rw [← equivRestrict_snd_image TB (Prod.fst '' B), hTB_eq, hmid]
          refine ⟨TR * TB,
            (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hTR hTB,
            ?_⟩
          change equivRestrict (TR * TB) (Prod.fst '' relComp R B) = relComp R B
          rw [hB_dom_eq, equivRestrict_mul, hTB_img, hTR_eq, hTB_eq]
    rw [hSeq] at hS ⊢
    exact haux l hl hS.2.1
  tfae_have 3 → 4 := by
    intro h3 L _ S hS hSdom _
    exact hSdom ▸ h3 S hS
  tfae_have 4 → 1 := by
    intro h4 x y
    by_cases hxy : x = y
    · exact ⟨1, isTranslation_one, hxy⟩
    · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
      obtain ⟨S₁, S₂, _, _, hT, hTdom, hTrng, hTxy⟩ :=
        exists_lineTranslation_two_shifts hAffSp hL hL (isParallel_refl _)
          (refl_left x y) (refl_right x y)
      obtain ⟨T, hTtra, hTeq⟩ := h4 (line x y) hL (relComp S₂ S₁) hT hTdom hTrng
      refine ⟨T, hTtra, ?_⟩
      have hmem : (x, y) ∈ equivRestrict T (line x y) := hTeq.symm ▸ hTxy
      exact hmem.2.symm
  tfae_finish

/-- The set `{1_X} ∪ {T|_L : T ∈ Tra(X), L flat, rank L ≤ 2}` from Theorem 13.5.11. -/
def traRestrictSet (X : Type u) [Liner X] : Set (Set (X × X)) :=
  {idRel Set.univ} ∪
    {R : Set (X × X) | ∃ (T : LinerEquiv X X) (L : Set X),
      IsTranslation T ∧ IsFlat L ∧ rank L ≤ 2 ∧ R = equivRestrict T L}

/-- **Theorem 13.5.11.** For an affine space `X`, the following are equivalent:
(1) `X` is a translation affine space;
(2) `InLineTraMonoid` coincides with `traRestrictSet X`;
(3) every subgroup in the monoid `InLineTraMonoid` is commutative;
(4) for all line shifts `A, B, C, D` with `dom[A] = rng[B] = dom[C] = rng[D]`,
    `(D ∘ C) ∘ (B ∘ A) = (B ∘ A) ∘ (D ∘ C)`. -/
theorem translation_space_monoid_tfae (hAffSp : IsAffineSpace X) :
    List.TFAE
      [ ∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y,
        {R : Set (X × X) | InLineTraMonoid R} = traRestrictSet X,
        ∀ (G : Set (Set (X × X))) (e : Set (X × X)),
          (∀ g ∈ G, InLineTraMonoid g) → e ∈ G → relComp e e = e →
          (∀ g ∈ G, relComp e g = g ∧ relComp g e = g) →
          (∀ g ∈ G, ∀ h ∈ G, relComp g h ∈ G) →
          (∀ g ∈ G, ∃ g' ∈ G, relComp g g' = e ∧ relComp g' g = e) →
          ∀ g ∈ G, ∀ h ∈ G, relComp g h = relComp h g,
        ∀ (A B C D : Set (X × X)),
          IsLineShift A → IsLineShift B → IsLineShift C → IsLineShift D →
          Prod.fst '' A = Prod.snd '' B →
          Prod.fst '' A = Prod.fst '' C →
          Prod.fst '' A = Prod.snd '' D →
          relComp (relComp D C) (relComp B A) = relComp (relComp B A) (relComp D C) ] := by
  tfae_have 1 → 2 := by
    intro h1
    ext R
    simp only [Set.mem_ofPred_eq, traRestrictSet, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · intro hR
      obtain ⟨l, hl, hReq⟩ := (inLineTraMonoid_iff_exists_list R).mp hR
      cases l with
      | nil => left; exact hReq
      | cons S rest =>
        right
        have hR_pt : IsParallelTranslation R := by
          rw [hReq]
          have haux_pt : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
              (∀ Q ∈ k, IsLineShift Q) → IsParallelTranslation (listRelComp k) := by
            intro k
            induction k with
            | nil => intro h; exact absurd rfl h
            | cons Q qs ihk =>
              intro _ hq
              cases qs with
              | nil =>
                have : listRelComp [Q] = Q := by simp [listRelComp, relComp_idRel_univ_right]
                rw [this]; exact .of_shift (hq Q (List.mem_cons_self ..)).isParallelShift
              | cons Q' qs' =>
                exact .comp (.of_shift (hq Q (List.mem_cons_self ..)).isParallelShift)
                  (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
          exact haux_pt (S :: rest) (List.cons_ne_nil _ _) hl
        have hR_inj : IsPartialInj R := hR_pt.isPartialInj hAffSp
        have hdom_flat : IsFlat (Prod.fst '' R) := by
          have heq : Prod.fst '' R = relPreimage R Set.univ := by ext x; simp [relPreimage]
          exact heq ▸ (hR_pt.isFlatRel hAffSp).2 Set.univ isFlat_univ
        have hdom_rk : rank (Prod.fst '' R) ≤ 2 := by
          rw [hReq]
          have hsub_last : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
              (∀ Q ∈ k, IsLineShift Q) → rank (Prod.fst '' listRelComp k) ≤ 2 := by
            intro k
            induction k with
            | nil => intro h; exact absurd rfl h
            | cons Q qs ihk =>
              intro _ hq
              cases qs with
              | nil =>
                have : listRelComp [Q] = Q := by simp [listRelComp, relComp_idRel_univ_right]
                rw [this]
                exact le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
                  (hq Q (List.mem_cons_self ..)).1.2.1).2
              | cons Q' qs' =>
                have hsub : Prod.fst '' listRelComp (Q :: Q' :: qs') ⊆
                    Prod.fst '' listRelComp (Q' :: qs') := by
                  rintro x ⟨⟨x', y'⟩, ⟨z, hxz, _⟩, rfl⟩; exact ⟨(x', z), hxz, rfl⟩
                exact (rank_mono hsub).trans
                  (ihk (List.cons_ne_nil _ _) fun P hP => hq P (List.mem_cons_of_mem Q hP))
          exact hsub_last (S :: rest) (List.cons_ne_nil _ _) hl
        by_cases hsub : (Prod.fst '' R).Subsingleton
        · by_cases hemp : Prod.fst '' R = ∅
          · refine ⟨1, ∅, isTranslation_one, isFlat_empty, by rw [rank_empty]; norm_num, ?_⟩
            ext ⟨x, y⟩
            simp only [equivRestrict, Set.mem_ofPred_eq,
              Set.mem_empty_iff_false, false_and, iff_false]
            intro hxy
            have : x ∈ Prod.fst '' R := ⟨(x, y), hxy, rfl⟩
            rw [hemp] at this; exact this
          · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hemp
            obtain ⟨⟨a', b⟩, hRab, rfl⟩ := ha
            obtain ⟨T, hT, hTab⟩ := h1 a' b
            refine ⟨T, {a'}, hT, isFlat_singleton a', by rw [rank_singleton]; norm_num, ?_⟩
            ext ⟨x, y⟩
            simp only [equivRestrict, Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · intro hRxy
              have hxa : x = a' := hsub ⟨(x, y), hRxy, rfl⟩ ⟨(a', b), hRab, rfl⟩
              subst hxa
              exact ⟨rfl, (hR_inj.1 x y b hRxy hRab).trans hTab.symm⟩
            · rintro ⟨rfl, rfl⟩
              exact hTab.symm ▸ hRab
        · have hdom_line : IsLine (Prod.fst '' R) := by
            obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
            have hge2 : (2 : Cardinal.{u}) ≤ rank (Prod.fst '' R) := by
              have hL0 : IsLine (line a b) := ⟨a, b, hab, rfl⟩
              calc (2 : Cardinal.{u}) = rank (line a b) :=
                    ((isLine_iff_isFlat_and_rank_eq_two _).mp hL0).2.symm
                _ = rank ({a, b} : Set X) := by rw [← flatHull_pair, rank_flatHull]
                _ ≤ rank (Prod.fst '' R) := rank_mono (Set.pair_subset ha hb)
            exact (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hdom_flat, le_antisymm hdom_rk hge2⟩
          have hrng_line : IsLine (Prod.snd '' R) := by
            have hflat_rng : IsFlat (Prod.snd '' R) := by
              have heq : Prod.snd '' R = relImage R Set.univ := by ext y; simp [relImage]
              exact heq ▸ (hR_pt.isFlatRel hAffSp).1 Set.univ isFlat_univ
            have hrk_rng : rank (Prod.snd '' R) = 2 := by
              have h1' :=
                rankRel_eq_of_isFlatPartialInj hAffSp.isRanked (hR_pt.isFlatRel hAffSp) hR_inj
              rw [← h1'.2, h1'.1, ((isLine_iff_isFlat_and_rank_eq_two _).mp hdom_line).2]
            exact (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hflat_rng, hrk_rng⟩
          have hR_ltra : IsLineTranslation R := ⟨hR_inj, hdom_line, hrng_line, hR⟩
          have h13 := (translation_space_tfae hAffSp).out 1 3
          obtain ⟨T, hT, hTeq⟩ := h13.mp h1 R hR_ltra
          exact ⟨T, Prod.fst '' R, hT, hdom_flat, hdom_rk, hTeq.symm⟩
    · rintro (rfl | ⟨T, L, hT, hLflat, hLrk, rfl⟩)
      · exact .id
      · by_cases hsub : L.Subsingleton
        · refine inLineTraMonoid_of_subsingleton hAffSp ?_
          rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩
          dsimp at hx₁ hy₁ hx₂ hy₂
          have h12 : x₁ = x₂ := hsub hx₁ hx₂
          exact Prod.ext h12 (hy₁.trans (h12 ▸ hy₂.symm))
        · have hL : IsLine L := by
            obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
            have hge2 : (2 : Cardinal.{u}) ≤ rank L := by
              have hL0 : IsLine (line a b) := ⟨a, b, hab, rfl⟩
              calc (2 : Cardinal.{u}) = rank (line a b) :=
                    ((isLine_iff_isFlat_and_rank_eq_two _).mp hL0).2.symm
                _ = rank ({a, b} : Set X) := by rw [← flatHull_pair, rank_flatHull]
                _ ≤ rank L := rank_mono (Set.pair_subset ha hb)
            exact (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hLflat, le_antisymm hLrk hge2⟩
          obtain ⟨o, _⟩ := Set.not_subsingleton_iff.mp hsub
          have horb : {x : X | ∃ A : LinerEquiv X X, IsTranslation A ∧ A o = x} = Set.univ := by
            ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact h1 o x
          have hrk_ne : rank {x : X | ∃ A : LinerEquiv X X, IsTranslation A ∧ A o = x} ≠ 2 := by
            rw [horb]; intro h; have h3 :=
              hAffSp.three_le_rank; rw [h] at h3; exact absurd h3 (by norm_num)
          exact (hT.equivRestrict_isLineTranslation hAffSp hrk_ne hL).2.2.2
  tfae_have 2 → 3 := by
    intro h2 G e hG_mem he_mem he_idem he_id hG_mul hG_inv g hg h hh
    have hmem_tra : ∀ {R}, InLineTraMonoid R → R ∈ traRestrictSet X :=
      fun h => (Set.ext_iff.mp h2 _).mp h
    -- First show Tra(X) is commutative (Theorem 12.2.7)
    have htra_comm : ∀ T₁ T₂ : LinerEquiv X X, IsTranslation T₁ → IsTranslation T₂ →
        T₁ * T₂ = T₂ * T₁ := by
      -- Pick 3 non-collinear points o, a, b from rank X ≥ 3
      obtain ⟨o, a, b, hne_oa, hne_ob, hnot_col⟩ : ∃ o a b : X, o ≠ a ∧ o ≠ b ∧ b ∉ line o a := by
        have h3 := hAffSp.three_le_rank
        obtain ⟨o, ho, a, ha, hoa⟩ : ∃ o : X, True ∧ ∃ a : X, True ∧ o ≠ a := by
          by_contra hall; push Not at hall
          have hsub : (Set.univ : Set X).Subsingleton := fun x _ y _ => hall x trivial y trivial
          have hle : rank (Set.univ : Set X) ≤ 1 := by
            by_cases hemp : (Set.univ : Set X) = ∅
            · rw [hemp, rank_empty]; norm_num
            · obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr hemp
              have : (Set.univ : Set X) = {x} :=
                Set.eq_singleton_iff_unique_mem.mpr ⟨trivial, fun y _ => hsub trivial trivial⟩
              rw [this, rank_singleton]
          exact absurd (h3.trans hle) (by norm_num)
        obtain ⟨b, hb⟩ : ∃ b : X, b ∉ line o a := by
          by_contra hall; push Not at hall
          have hL0 : IsLine (line o a) := ⟨o, a, hoa, rfl⟩
          have huniv : line o a = Set.univ := Set.eq_univ_of_forall hall
          rw [← huniv, ((isLine_iff_isFlat_and_rank_eq_two _).mp hL0).2] at h3
          exact absurd h3 (by norm_num)
        exact ⟨o, a, b, hoa, fun h => hb (h ▸ refl_left o a), hb⟩
      have hLa : IsLine (line o a) := ⟨o, a, hne_oa, rfl⟩
      have hLb : IsLine (line o b) := ⟨o, b, hne_ob, rfl⟩
      obtain ⟨Sa, ⟨hSa, hSadom, hSaoa⟩, _⟩ :=
        existsUnique_lineShift_of_not_mem hAffSp hLb (refl_left o b)
          (fun h => hnot_col (by
            have : line o a = line o b := hLb.line_eq (refl_left o b) h hne_oa
            rw [this]; exact refl_right o b))
      obtain ⟨Sb, ⟨hSb, hSbdom, hSbob⟩, _⟩ :=
        existsUnique_lineShift_of_not_mem hAffSp hLa (refl_left o a) hnot_col
      have hSa_mem : Sa ∈ traRestrictSet X := hmem_tra (.of_lineShift hSa)
      have hSb_mem : Sb ∈ traRestrictSet X := hmem_tra (.of_lineShift hSb)
      have hSa_ne_univ : Sa ≠ idRel Set.univ := by
        intro h
        have : Prod.fst '' Sa = Set.univ := by rw [h]; ext x; simp [idRel]
        rw [hSadom] at this
        have h3 := hAffSp.three_le_rank
        rw [← this, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLb).2] at h3
        exact absurd h3 (by norm_num)
      have hSb_ne_univ : Sb ≠ idRel Set.univ := by
        intro h
        have : Prod.fst '' Sb = Set.univ := by rw [h]; ext x; simp [idRel]
        rw [hSbdom] at this
        have h3 := hAffSp.three_le_rank
        rw [← this, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLa).2] at h3
        exact absurd h3 (by norm_num)
      obtain ⟨Ta, La, hTa, _, _, hSa_eq⟩ := hSa_mem.resolve_left hSa_ne_univ
      obtain ⟨Tb, Lb, hTb, _, _, hSb_eq⟩ := hSb_mem.resolve_left hSb_ne_univ
      have hTao : Ta o = a := (hSa_eq ▸ hSaoa).2.symm
      have hTbo : Tb o = b := (hSb_eq ▸ hSbob).2.symm
      have hrk_orb : (3 : Cardinal.{u}) ≤
          rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} := by
        have hsub : ({o, a, b} : Set X) ⊆
            {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨1, isTranslation_one, rfl⟩
          · exact ⟨Ta, hTa, hTao⟩
          · exact ⟨Tb, hTb, hTbo⟩
        have hrk3 : rank ({o, a, b} : Set X) = 3 := by
          have hlt : (2 : Cardinal.{u}) < rank ({o, a, b} : Set X) := by
            by_contra hle2; push Not at hle2
            have hge2 : (2 : Cardinal.{u}) ≤ rank ({o, a, b} : Set X) := by
              calc (2 : Cardinal.{u}) = rank (line o a) :=
                    ((isLine_iff_isFlat_and_rank_eq_two _).mp hLa).2.symm
                _ = rank ({o, a} : Set X) := by rw [← flatHull_pair, rank_flatHull]
                _ ≤ rank ({o, a, b} : Set X) :=
                  rank_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
            have heq2 : rank ({o, a, b} : Set X) = 2 := le_antisymm hle2 hge2
            have hfl_eq : line o a = flatHull ({o, a, b} : Set X) :=
              hAffSp.isRanked _ _ (isFlat_line o a) (isFlat_flatHull _)
                (by rw [← flatHull_pair]; exact flatHull_mono (by intro x hx; rcases hx with rfl
                  | rfl <;> simp))
                (by rw [rank_flatHull, heq2, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLa).2])
                (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hLa).2]; norm_num)
            exact hnot_col (hfl_eq ▸ subset_flatHull _ (by simp))
          have hle3 : rank ({o, a, b} : Set X) ≤ 3 := by
            refine (rank_le_mk _).trans ?_
            have hsurj : Function.Surjective (fun i : ULift.{u} (Fin 3) =>
                match i.down with
                | ⟨0, _⟩ => (⟨o, by simp⟩ : ({o, a, b} : Set X))
                | ⟨1, _⟩ => ⟨a, by simp⟩
                | ⟨2, _⟩ => ⟨b, by simp⟩) := by
              rintro ⟨x, rfl | rfl | rfl⟩
              · exact ⟨⟨0⟩, rfl⟩
              · exact ⟨⟨1⟩, rfl⟩
              · exact ⟨⟨2⟩, rfl⟩
            calc #({o, a, b} : Set X) ≤ #(ULift.{u} (Fin 3)) := Cardinal.mk_le_of_surjective hsurj
              _ = 3 := by simp
          exact cardinal_eq_succ_of_lt_of_le hlt hle3
        exact hrk3 ▸ rank_mono hsub
      exact fun T₁ T₂ hT₁ hT₂ =>
        traSubgroup_comm hAffSp.isProaffine hAffSp.isRegular
          (fun h => absurd (h ▸ hrk_orb) (by norm_num)) hT₁ hT₂
    -- Now show g and h commute
    have he_inj : IsPartialInj e := by
      have hm := hmem_tra (hG_mem e he_mem)
      rcases hm with rfl | ⟨T, L, _, _, _, rfl⟩
      · exact ⟨fun _ _ _ h1 h2 => h1.2.trans h2.2.symm, fun _ _ _ h1 h2 => h1.2.symm.trans h2.2⟩
      · exact equivRestrict_isPartialInj T L
    have he_idRel : e = idRel (Prod.fst '' e) := by
      ext ⟨x, y⟩
      simp only [idRel, Set.mem_ofPred_eq]
      constructor
      · intro hxy
        have h1 : (x, y) ∈ relComp e e := he_idem.symm ▸ hxy
        obtain ⟨z, hxz, hzy⟩ := h1
        have hzy' : z = y := he_inj.1 x z y hxz hxy
        have hxz' : x = z := he_inj.2 x z y hxy hzy
        exact ⟨⟨(x, y), hxy, rfl⟩, (hxz'.trans hzy').symm⟩
      · rintro ⟨⟨⟨_, y'⟩, hxy', rfl⟩, rfl⟩
        obtain ⟨z, hxz, hzy'⟩ := he_idem.symm ▸ hxy'
        exact (he_inj.2 _ z y' hxy' hzy') ▸ hxz
    have hdom_rng : ∀ k ∈ G, Prod.fst '' k = Prod.fst '' e ∧ Prod.snd '' k = Prod.fst '' e := by
      intro k hk
      obtain ⟨k', hk', hkk', hk'k⟩ := hG_inv k hk
      have h1 := he_id k hk
      constructor
      · ext x; constructor
        · rintro ⟨⟨x', y⟩, hxy, rfl⟩
          rw [← h1.2] at hxy
          obtain ⟨z, hxz, _⟩ := hxy
          exact ⟨(x', z), hxz, rfl⟩
        · intro hx
          have hxx : (x, x) ∈ e := he_idRel.symm ▸ ⟨hx, rfl⟩
          rw [← hk'k] at hxx
          obtain ⟨z, hxz, _⟩ := hxx
          exact ⟨(x, z), hxz, rfl⟩
      · ext y; constructor
        · rintro ⟨⟨x, y'⟩, hxy, rfl⟩
          rw [← h1.1] at hxy
          obtain ⟨z, _, hzy⟩ := hxy
          rw [he_idRel] at hzy
          exact hzy.2 ▸ hzy.1
        · intro hy
          have hyy : (y, y) ∈ e := he_idRel.symm ▸ ⟨hy, rfl⟩
          rw [← hkk'] at hyy
          obtain ⟨z, _, hzy⟩ := hyy
          exact ⟨(z, y), hzy, rfl⟩
    by_cases he_univ : e = idRel Set.univ
    · have hge : g = e := by
        have hm := hmem_tra (hG_mem g hg)
        rcases hm with h | ⟨T, L, _, _, hLrk, rfl⟩
        · exact h.trans he_univ.symm
        · have hdomL : L = Set.univ := by
            rw [← equivRestrict_fst_image T L, (hdom_rng _ hg).1, he_univ]
            ext x; simp [idRel]
          rw [hdomL] at hLrk
          exact absurd (hAffSp.three_le_rank.trans hLrk) (by norm_num)
      rw [hge, (he_id h hh).1, (he_id h hh).2]
    · have hg_ne : g ≠ idRel Set.univ := by
        intro h
        have hdom_e : Prod.fst '' e = Set.univ := by
          rw [← (hdom_rng g hg).1, h]; ext x; simp [idRel]
        exact he_univ (he_idRel.trans (by rw [hdom_e]))
      have hh_ne : h ≠ idRel Set.univ := by
        intro h'
        have hdom_e : Prod.fst '' e = Set.univ := by
          rw [← (hdom_rng h hh).1, h']; ext x; simp [idRel]
        exact he_univ (he_idRel.trans (by rw [hdom_e]))
      obtain ⟨Tg, Lg, hTg, _, _, hgeq⟩ := (hmem_tra (hG_mem g hg)).resolve_left hg_ne
      obtain ⟨Th, Lh, hTh, _, _, hheq⟩ := (hmem_tra (hG_mem h hh)).resolve_left hh_ne
      set L := Prod.fst '' e
      have hLg : Lg = L := by rw [← equivRestrict_fst_image Tg Lg, ← hgeq, (hdom_rng g hg).1]
      have hLh : Lh = L := by rw [← equivRestrict_fst_image Th Lh, ← hheq, (hdom_rng h hh).1]
      subst hLg; subst hLh
      have hTgL : Tg '' L = L := by rw [← equivRestrict_snd_image Tg L, ← hgeq, (hdom_rng g hg).2]
      have hThL : Th '' L = L := by rw [← equivRestrict_snd_image Th L, ← hheq, (hdom_rng h hh).2]
      rw [hgeq, hheq]
      calc relComp (equivRestrict Tg L) (equivRestrict Th L)
          = relComp (equivRestrict Tg (Th '' L)) (equivRestrict Th L) := by rw [hThL]
        _ = equivRestrict (Tg * Th) L := (equivRestrict_mul Tg Th L).symm
        _ = equivRestrict (Th * Tg) L := by rw [htra_comm Tg Th hTg hTh]
        _ = relComp (equivRestrict Th (Tg '' L)) (equivRestrict Tg L) := equivRestrict_mul Th Tg L
        _ = relComp (equivRestrict Th L) (equivRestrict Tg L) := by rw [hTgL]
  tfae_have 3 → 4 := by
    intro h3 A B C D hA hB hC hD hAB hAC hAD
    set L := Prod.fst '' A
    have hL : IsLine L := hA.1.2.1
    by_cases h1 : (Prod.snd '' A ∩ Prod.fst '' B).Nonempty
    · by_cases h2 : (Prod.snd '' C ∩ Prod.fst '' D).Nonempty
      · have hpar_AB : IsParallel (Prod.snd '' A) (Prod.fst '' B) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            hA.1.2.2 hL hB.1.2.1 (isParallel_symm hA.2) (hAB ▸ isParallel_symm hB.2)
        have hpar_CD : IsParallel (Prod.snd '' C) (Prod.fst '' D) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            hC.1.2.2 hL hD.1.2.1 (hAC ▸ isParallel_symm hC.2) (hAD ▸ isParallel_symm hD.2)
        have heq_AB : Prod.snd '' A = Prod.fst '' B :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA.1.2.2)
            (isFlat_of_isLine hB.1.2.1) h1).mp hpar_AB
        have heq_CD : Prod.snd '' C = Prod.fst '' D :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hC.1.2.2)
            (isFlat_of_isLine hD.1.2.1) h2).mp hpar_CD
        obtain ⟨hdomBA, hrngBA⟩ := relComp_dom_rng_of_eq heq_AB
        obtain ⟨hdomDC, hrngDC⟩ := relComp_dom_rng_of_eq heq_CD
        let G : Set (Set (X × X)) :=
          {g | InLineTraMonoid g ∧ Prod.fst '' g = L ∧ Prod.snd '' g = L}
        have he_mem : idRel L ∈ G :=
          ⟨.of_lineShift (idRel_isLineShift hAffSp hL),
            by ext x; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
               exact ⟨fun ⟨_, _, ⟨hx, _⟩, rfl⟩ => hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩,
            by ext y; simp only [Set.mem_image, Prod.exists, idRel, Set.mem_ofPred_eq]
               exact ⟨fun ⟨_, _, ⟨hy, rfl⟩, rfl⟩ => hy, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩⟩
        have hBA_mem : relComp B A ∈ G :=
          ⟨.comp (.of_lineShift hB) (.of_lineShift hA), hdomBA, hrngBA.trans hAB.symm⟩
        have hDC_mem : relComp D C ∈ G :=
          ⟨.comp (.of_lineShift hD)
          (.of_lineShift hC), hdomDC.trans hAC.symm, hrngDC.trans hAD.symm⟩
        exact h3 G (idRel L) (fun g hg => hg.1) he_mem
          (relComp_idRel_left (by rw [he_mem.2.2]))
          (fun g hg => ⟨relComp_idRel_left (by rw [hg.2.2]), relComp_idRel_right (by rw [hg.2.1])⟩)
          (fun g hg h hh => by
            obtain ⟨hd, hr⟩ := relComp_dom_rng_of_eq (hh.2.2.trans hg.2.1.symm)
            exact ⟨.comp hg.1 hh.1, hd.trans hh.2.1, hr.trans hg.2.2⟩)
          (fun g hg => by
            have hginj : IsPartialInj g := by
              have hlt : IsLineTranslation g := by
                have hpt : IsParallelTranslation g := by
                  obtain ⟨l, hl, hgeq⟩ := (inLineTraMonoid_iff_exists_list g).mp hg.1
                  cases l with
                  | nil =>
                    have : Prod.fst '' g = Set.univ :=
                      by rw [hgeq]; ext x; simp [listRelComp, idRel]
                    rw [hg.2.1] at this
                    have h3' := hAffSp.three_le_rank
                    rw [← this, ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2] at h3'
                    exact absurd h3' (by norm_num)
                  | cons S rest =>
                    rw [hgeq]
                    have haux_pt : ∀ (k : List (Set (X × X))) (hk : k ≠ []),
                        (∀ Q ∈ k, IsLineShift Q) → IsParallelTranslation (listRelComp k) := by
                      intro k
                      induction k with
                      | nil => intro h; exact absurd rfl h
                      | cons Q qs ihk =>
                        intro _ hq
                        cases qs with
                        | nil =>
                          have : listRelComp [Q] = Q :=
                            by simp [listRelComp, relComp_idRel_univ_right]
                          rw [this]; exact .of_shift (hq Q (List.mem_cons_self ..)).isParallelShift
                        | cons Q' qs' =>
                          exact .comp (.of_shift (hq Q (List.mem_cons_self ..)).isParallelShift)
                            (ihk (List.cons_ne_nil _ _) fun P hP => hq P
                            (List.mem_cons_of_mem Q hP))
                    exact haux_pt (S :: rest) (List.cons_ne_nil _ _) hl
                exact ⟨hpt.isPartialInj hAffSp, hg.2.1 ▸ hL, hg.2.2 ▸ hL, hg.1⟩
              exact hlt.1
            refine ⟨relInv g, ⟨hg.1.relInv hAffSp, (relInv_fst_image g).trans hg.2.2,
              (relInv_snd_image g).trans hg.2.1⟩, ?_, ?_⟩
            · ext ⟨x, y⟩
              simp only [relComp, relInv, idRel, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨z, hzx, hzy⟩
                exact ⟨hg.2.2 ▸ ⟨(z, x), hzx, rfl⟩, (hginj.1 z x y hzx hzy).symm⟩
              · rintro ⟨hx, rfl⟩
                obtain ⟨⟨z, x'⟩, hzx, rfl⟩ := hg.2.2 ▸ hx
                exact ⟨z, hzx, hzx⟩
            · ext ⟨x, y⟩
              simp only [relComp, relInv, idRel, Set.mem_ofPred_eq]
              constructor
              · rintro ⟨z, hxz, hyz⟩
                exact ⟨hg.2.1 ▸ ⟨(x, z), hxz, rfl⟩, (hginj.2 x y z hxz hyz).symm⟩
              · rintro ⟨hx, rfl⟩
                obtain ⟨⟨x', z⟩, hxz, rfl⟩ := hg.2.1 ▸ hx
                exact ⟨z, hxz, hxz⟩)
          (relComp D C) hDC_mem (relComp B A) hBA_mem
      · rw [Set.not_nonempty_iff_eq_empty] at h2
        have hDC_emp : relComp D C = ∅ := by
          ext ⟨x, y⟩; simp only [relComp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨z, hxz, hzy⟩
          exact not_mem_of_inter_eq_empty h2 ⟨(x, z), hxz, rfl⟩ ⟨(z, y), hzy, rfl⟩
        rw [hDC_emp]; ext ⟨x, y⟩; simp [relComp]
    · rw [Set.not_nonempty_iff_eq_empty] at h1
      have hBA_emp : relComp B A = ∅ := by
        ext ⟨x, y⟩; simp only [relComp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hxz, hzy⟩
        exact not_mem_of_inter_eq_empty h1 ⟨(x, z), hxz, rfl⟩ ⟨(z, y), hzy, rfl⟩
      rw [hBA_emp]; ext ⟨x, y⟩; simp [relComp]
  tfae_have 4 → 1 := by
    intro h4 x y
    by_cases hxy : x = y
    · exact ⟨1, isTranslation_one, hxy⟩
    · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
      obtain ⟨L', hL', hpar, hdisj⟩ :=
        exists_parallel_line_disjoint_union hAffSp hL hL (isParallel_refl _)
      obtain ⟨x', hx'L', _, _, _⟩ := hL'.exists_two_ne
      have hne : line x y ≠ L' := fun h => by
        rw [← h, Set.union_self, Set.inter_self] at hdisj
        exact Set.Nonempty.ne_empty ⟨x, refl_left x y⟩ hdisj
      obtain ⟨A, hA, hAdom, hArng, hAxx'⟩ :=
        exists_lineShift_between_parallel hAffSp hL hL' (isParallel_symm hpar)
          (refl_left x y) hx'L' hne
      obtain ⟨B, hB, hBdom, hBrng, hBx'y⟩ :=
        exists_lineShift_between_parallel hAffSp hL' hL hpar hx'L' (refl_right x y) hne.symm
      obtain ⟨hdomBA, hrngBA⟩ := relComp_dom_rng_of_eq (hArng.trans hBdom.symm)
      have hPinj : IsPartialInj (relComp B A) :=
        isPartialInj_relComp (hB.1.isPartialInj hAffSp) (hA.1.isPartialInj hAffSp)
      have hgl := (gleason_tfae hAffSp hL hPinj (hdomBA.trans hAdom) (hrngBA.trans hBrng)).out 3 1
      obtain ⟨T, hT, hTeq⟩ := hgl.mp (fun Λ _ C D hC hD hCdom _ _ hDrng =>
        h4 A B C D hA hB hC hD (hAdom.trans hBrng.symm)
          (hAdom.trans hCdom.symm) (hAdom.trans hDrng.symm))
      refine ⟨T, hT, ?_⟩
      have hmem : (x, y) ∈ equivRestrict T (line x y) := hTeq.symm ▸ ⟨x', hAxx', hBx'y⟩
      exact hmem.2.symm
  tfae_finish

/-- Every translation affine space is Thalesian. -/
theorem isThalesian_of_translationSpace (hAffSp : IsAffineSpace X)
    (htra : ∀ x y : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T x = y) :
    IsThalesian X := by
  refine (isThalesian_iff_comp_lineShift hAffSp).mpr ?_
  intro F G hF hG hmid hne
  have h12 := (translation_space_tfae hAffSp).out 1 2
  obtain ⟨TF, hTF, hTFeq⟩ := h12.mp htra F hF
  obtain ⟨TG, hTG, hTGeq⟩ := h12.mp htra G hG
  set L₁ := Prod.fst '' F
  have hL₁ : IsLine L₁ := hF.1.2.1
  have hTF_img : TF '' L₁ = Prod.fst '' G := by
    rw [← equivRestrict_snd_image TF L₁, hTFeq, hmid]
  have hcomp : equivRestrict (TG * TF) L₁ = relComp G F := by
    rw [equivRestrict_mul, hTF_img, hTGeq, hTFeq]
  have hne_img : (TG * TF) '' L₁ ≠ L₁ := by
    rw [← equivRestrict_snd_image (TG * TF) L₁, hcomp]
    obtain ⟨_, hrng⟩ := relComp_dom_rng_of_eq hmid
    rw [hrng]
    exact hne.symm
  rw [← hcomp]
  exact ((traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem
    hTG hTF).equivRestrict_isLineShift hAffSp hL₁ hne_img

/-- Every Thalesian affine space is a translation affine space. -/
theorem translationSpace_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    ∀ a b : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T a = b := by
  intro a b
  by_cases hab : a = b
  · exact ⟨1, isTranslation_one, hab⟩
  classical
  set L := line a b
  have hL : IsLine L := ⟨a, b, hab, rfl⟩
  have haL : a ∈ L := refl_left a b
  have hbL : b ∈ L := refl_right a b
  -- Unique line through x parallel to L
  have hexL : ∀ x : X, ∃! M : Set X, IsLine M ∧ x ∈ M ∧ IsParallel M L := by
    intro x
    by_cases hxL : x ∈ L
    · refine ⟨L, ⟨hL, hxL, isParallel_refl L⟩, ?_⟩
      rintro M ⟨hM, hxM, hpar⟩
      exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM) (isFlat_of_isLine hL)
        ⟨x, hxM, hxL⟩).mp hpar
    · exact existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hxL
  let Lx : X → Set X := fun x => Classical.choose (hexL x)
  have hLx_spec : ∀ x, IsLine (Lx x) ∧ x ∈ Lx x ∧ IsParallel (Lx x) L :=
    fun x => (Classical.choose_spec (hexL x)).1
  have hLx_uniq : ∀ x M, IsLine M → x ∈ M → IsParallel M L → M = Lx x :=
    fun x M hM hxM hpar => (Classical.choose_spec (hexL x)).2 M ⟨hM, hxM, hpar⟩
  have hLx_eq_L : ∀ x ∈ L, Lx x = L := fun x hx =>
    (hLx_uniq x L hL hx (isParallel_refl L)).symm
  -- Helper: given distinct parallel lines M₁, M₂, u₁, u₂ ∈ M₁, v₁ ∈ M₂,
  -- there is a unique v₂ ∈ M₂ with line u₂ v₂ ∥ line u₁ v₁.
  have hshift_pt : ∀ {M₁ M₂ : Set X}, IsLine M₁ → IsLine M₂ → IsParallel M₁ M₂ → M₁ ≠ M₂ →
      ∀ {u₁ u₂ v₁ : X}, u₁ ∈ M₁ → u₂ ∈ M₁ → v₁ ∈ M₂ →
      ∃! v₂ : X, v₂ ∈ M₂ ∧ IsParallel (line u₂ v₂) (line u₁ v₁) := by
    intro M₁ M₂ hM₁ hM₂ hpar hne u₁ u₂ v₁ hu₁ hu₂ hv₁
    have hdisj : M₁ ∩ M₂ = ∅ := by
      by_contra h
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hM₁)
        (isFlat_of_isLine hM₂) (Set.nonempty_iff_ne_empty.mpr h)).mp hpar)
    obtain ⟨S, hS, hSdom, hSrng, hSu₁v₁⟩ :=
      exists_lineShift_between_parallel hAffSp hM₁ hM₂ hpar hu₁ hv₁ hne
    obtain ⟨⟨u₂', v₂⟩, hSu₂v₂, hu₂'⟩ := hSdom ▸ hu₂
    dsimp at hu₂'; rw [hu₂'] at hSu₂v₂
    have hv₂M₂ : v₂ ∈ M₂ := hSrng ▸ ⟨(u₂, v₂), hSu₂v₂, rfl⟩
    have hu₁v₁ : u₁ ≠ v₁ := fun h => not_mem_of_inter_eq_empty hdisj hu₁ (h ▸ hv₁)
    have hu₂v₂ : u₂ ≠ v₂ := fun h => not_mem_of_inter_eq_empty hdisj hu₂ (h ▸ hv₂M₂)
    obtain ⟨d, hSd⟩ := hS.1.1
    have hd_u₁v₁ : line u₁ v₁ = dirLine u₁ d := by
      have h := hSu₁v₁; rw [hSd.2] at h
      exact (dirLine_isLine u₁ d).line_eq (mem_dirLine u₁ d) (h.2.2 ▸ mem_dirLine v₁ d) hu₁v₁
    have hd_u₂v₂ : line u₂ v₂ = dirLine u₂ d := by
      have h := hSu₂v₂; rw [hSd.2] at h
      exact (dirLine_isLine u₂ d).line_eq (mem_dirLine u₂ d) (h.2.2 ▸ mem_dirLine v₂ d) hu₂v₂
    refine ⟨v₂, ⟨hv₂M₂, by rw [hd_u₁v₁, hd_u₂v₂]; exact dirLine_isParallel u₂ u₁ d⟩, ?_⟩
    rintro v₂' ⟨hv₂'M₂, hpar'⟩
    have hu₂v₂' : u₂ ≠ v₂' := fun h => not_mem_of_inter_eq_empty hdisj hu₂ (h ▸ hv₂'M₂)
    have hmem_d : line u₂ v₂' ∈ d.1 := by
      have h1 : line u₁ v₁ ∈ d.1 := hd_u₁v₁ ▸ dirLine_mem u₁ d
      rw [← d.parallelClass_eq h1]
      exact ⟨⟨u₂, v₂', hu₂v₂', rfl⟩, hpar'⟩
    have hSu₂v₂' : (u₂, v₂') ∈ S := by
      rw [hSd.2]
      refine ⟨hSdom ▸ hu₂, hSrng ▸ hv₂'M₂, ?_⟩
      rw [dirLine_eq_of_mem hmem_d (refl_left u₂ v₂'),
          dirLine_eq_of_mem hmem_d (refl_right u₂ v₂')]
    exact (hS.1.isPartialInj hAffSp).1 u₂ v₂' v₂ hSu₂v₂' hSu₂v₂
  -- Helper: Thales on 3 distinct parallel lines
  have hThales_par : ∀ {A B C : Set X}, IsLine A → IsLine B → IsLine C →
      A ≠ B → A ≠ C → B ≠ C → IsParallel A B → IsParallel A C → IsParallel B C →
      ∀ {u u' v v' w w' : X}, u ∈ A → u' ∈ A → u ≠ u' → v ∈ B → v' ∈ B → w ∈ C → w' ∈ C →
      IsParallel (line u v) (line u' v') → IsParallel (line v w) (line v' w') →
      IsParallel (line u w) (line u' w') := by
    intro A B C hA hB hC hAB hAC hBC hparAB hparAC hparBC u u' v v' w w'
      hu hu' huu' hv hv' hw hw' hpar_uv hpar_vw
    have hdisjAB : A ∩ B = ∅ := by
      by_contra h
      exact hAB ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA)
        (isFlat_of_isLine hB) (Set.nonempty_iff_ne_empty.mpr h)).mp hparAB)
    have hdisjBC : B ∩ C = ∅ := by
      by_contra h
      exact hBC ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hB)
        (isFlat_of_isLine hC) (Set.nonempty_iff_ne_empty.mpr h)).mp hparBC)
    have hdisjAC : A ∩ C = ∅ := by
      by_contra h
      exact hAC ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA)
        (isFlat_of_isLine hC) (Set.nonempty_iff_ne_empty.mpr h)).mp hparAC)
    have huv : u ≠ v := fun h => not_mem_of_inter_eq_empty hdisjAB hu (h ▸ hv)
    have hu'v' : u' ≠ v' := fun h => not_mem_of_inter_eq_empty hdisjAB hu' (h ▸ hv')
    have hvw : v ≠ w := fun h => not_mem_of_inter_eq_empty hdisjBC hv (h ▸ hw)
    have hv'w' : v' ≠ w' := fun h => not_mem_of_inter_eq_empty hdisjBC hv' (h ▸ hw')
    have huw : u ≠ w := fun h => not_mem_of_inter_eq_empty hdisjAC hu (h ▸ hw)
    have hu'w' : u' ≠ w' := fun h => not_mem_of_inter_eq_empty hdisjAC hu' (h ▸ hw')
    have hvv' : v ≠ v' := by
      rintro rfl
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line u v) (isFlat_line u' v)
        ⟨v, refl_right u v, refl_right u' v⟩).mp hpar_uv
      have hAeq : line u v = A :=
        (line_eq_of_mem (refl_left u v) (heq ▸ refl_left u' v) huu').symm.trans
          (hA.line_eq hu hu' huu')
      exact not_mem_of_inter_eq_empty hdisjAB (hAeq ▸ refl_right u v) hv
    have hdisj_uv : line u v ∩ line u' v' = ∅ := by
      by_contra hne
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line u v) (isFlat_line u' v')
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar_uv
      have hAeq : line u v = A :=
        (line_eq_of_mem (refl_left u v) (heq ▸ refl_left u' v') huu').symm.trans
          (hA.line_eq hu hu' huu')
      exact not_mem_of_inter_eq_empty hdisjAB (hAeq ▸ refl_right u v) hv
    have hdisj_vw : line v w ∩ line v' w' = ∅ := by
      by_contra hne
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line v' w')
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar_vw
      have hBeq : line v w = B :=
        (line_eq_of_mem (refl_left v w) (heq ▸ refl_left v' w') hvv').symm.trans
          (hB.line_eq hv hv' hvv')
      exact not_mem_of_inter_eq_empty hdisjBC (hBeq ▸ refl_right v w) hw
    have hdisj_uw : line u w ∩ line u' w' = ∅ :=
      ((isThalesian_iff_parallel_of_isProaffine_isRegular hAffSp.isProaffine hAffSp.isRegular).mp
        hTh) A B C hA hB hC hAB hAC hBC hparAB hparAC hparBC
        u hu u' hu' v hv v' hv' w hw w' hw' hdisj_uv hdisj_vw
    have hrk : rank (line u w ∪ line u' w') ≤ 3 := by
      have h13 : rank (A ∪ C) ≤ 3 :=
        ((isParallel_lines_iff hAffSp.isKRanked_three hA hC).mp hparAC).1
      have hsub : line u w ∪ line u' w' ⊆ flatHull (A ∪ C) :=
        Set.union_subset
          (isFlat_flatHull _ u (subset_flatHull _ (Or.inl hu)) w (subset_flatHull _ (Or.inr hw)))
          (isFlat_flatHull _ u' (subset_flatHull _ (Or.inl hu')) w'
          (subset_flatHull _ (Or.inr hw')))
      exact (rank_mono hsub).trans ((rank_flatHull _).le.trans h13)
    exact (isParallel_lines_iff hAffSp.isKRanked_three ⟨u, w, huw, rfl⟩
      ⟨u', w', hu'w', rfl⟩).mpr ⟨hrk, Or.inr hdisj_uw⟩
  -- Pick a fixed auxiliary point p ∉ L
  obtain ⟨p, hpL⟩ : ∃ p : X, p ∉ L := by
    by_contra hall; push Not at hall
    have h3 := hAffSp.three_le_rank
    rw [← Set.eq_univ_of_forall hall, ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2] at h3
    exact absurd h3 (by norm_num)
  have hLp_ne_L : Lx p ≠ L := fun h => hpL (h ▸ (hLx_spec p).2.1)
  -- For x ∉ L, f_out x is the unique y ∈ Lx x with line b y ∥ line a x
  have hex_out : ∀ x : X, x ∉ L → ∃! y : X, y ∈ Lx x ∧ IsParallel (line b y) (line a x) :=
    fun x hxL => hshift_pt hL (hLx_spec x).1 (isParallel_symm (hLx_spec x).2.2)
      (fun h => hxL (h ▸ (hLx_spec x).2.1)) haL hbL (hLx_spec x).2.1
  let q : X := Classical.choose (hex_out p hpL)
  have hq_spec : q ∈ Lx p ∧ IsParallel (line b q) (line a p) :=
    (Classical.choose_spec (hex_out p hpL)).1
  have hpq : p ≠ q := by
    intro h
    have hpar := hq_spec.2
    rw [← h] at hpar
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b p) (isFlat_line a p)
      ⟨p, refl_right b p, refl_right a p⟩).mp hpar
    have hLeq : line a p = L :=
      (line_eq_of_mem (refl_left a p) (heq ▸ refl_left b p) hab).symm
    exact hpL (hLeq ▸ refl_right a p)
  -- For x ∈ L, f_in x is the unique y ∈ L with line q y ∥ line p x
  have hex_in : ∀ x : X, x ∈ L → ∃! y : X, y ∈ L ∧ IsParallel (line q y) (line p x) :=
    fun x hxL => hshift_pt (hLx_spec p).1 hL (hLx_spec p).2.2 hLp_ne_L
      (hLx_spec p).2.1 hq_spec.1 hxL
  let f : X → X := fun x =>
    if hx : x ∈ L then Classical.choose (hex_in x hx)
    else Classical.choose (hex_out x hx)
  have hf_in : ∀ x (hx : x ∈ L), f x ∈ L ∧ IsParallel (line q (f x)) (line p x) := by
    intro x hx; simp only [f, dite_eq_left hx]; exact (Classical.choose_spec (hex_in x hx)).1
  have hf_out : ∀ x (hx : x ∉ L), f x ∈ Lx x ∧ IsParallel (line b (f x)) (line a x) := by
    intro x hx; simp only [f, dite_eq_right hx]; exact (Classical.choose_spec (hex_out x hx)).1
  have hf_mem_Lx : ∀ x : X, f x ∈ Lx x := fun x => by
    by_cases hx : x ∈ L
    · rw [hLx_eq_L x hx]; exact (hf_in x hx).1
    · exact (hf_out x hx).1
  have hf_a : f a = b := by
    simp only [f, dite_eq_left haL]
    exact ((Classical.choose_spec (hex_in a haL)).2 b
      ⟨hbL, by rw [line_comm q b, line_comm p a]; exact hq_spec.2⟩).symm
  have hf_p : f p = q := by
    simp only [f, dite_eq_right hpL]
    rfl
  have hf_ne_self : ∀ x : X, f x ≠ x := by
    intro x heq
    by_cases hx : x ∈ L
    · have hpar := (hf_in x hx).2
      rw [heq] at hpar
      have hline := (isParallel_iff_eq_of_inter_nonempty (isFlat_line q x) (isFlat_line p x)
        ⟨x, refl_right q x, refl_right p x⟩).mp hpar
      have hLpeq : line p x = Lx p :=
        (line_eq_of_mem (refl_left p x) (hline ▸ refl_left q x) hpq).symm.trans
          ((hLx_spec p).1.line_eq (hLx_spec p).2.1 hq_spec.1 hpq)
      have hdisj : Lx p ∩ L = ∅ := by
        by_contra h
        exact hLp_ne_L ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec p).1)
          (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr h)).mp (hLx_spec p).2.2)
      exact not_mem_of_inter_eq_empty hdisj (hLpeq ▸ refl_right p x) hx
    · have hpar := (hf_out x hx).2
      rw [heq] at hpar
      have hline := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b x) (isFlat_line a x)
        ⟨x, refl_right b x, refl_right a x⟩).mp hpar
      have hLeq : line a x = L :=
        (line_eq_of_mem (refl_left a x) (hline ▸ refl_left b x) hab).symm
      exact hx (hLeq ▸ refl_right a x)
  -- Bijectivity of f
  have hf_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ hEq
      have hLx_eq : Lx x₁ = Lx x₂ := by
        have h1 : Lx (f x₁) = Lx x₁ :=
          (hLx_uniq (f x₁) (Lx x₁) (hLx_spec x₁).1 (hf_mem_Lx x₁) (hLx_spec x₁).2.2).symm
        have h2 : Lx (f x₂) = Lx x₂ :=
          (hLx_uniq (f x₂) (Lx x₂) (hLx_spec x₂).1 (hf_mem_Lx x₂) (hLx_spec x₂).2.2).symm
        rw [← h1, hEq, h2]
      by_cases hx₁ : x₁ ∈ L
      · have hx₂ : x₂ ∈ L := by rw [← hLx_eq_L x₁ hx₁, hLx_eq]; exact (hLx_spec x₂).2.1
        have hpar1 := (hf_in x₁ hx₁).2
        have hpar2 := (hf_in x₂ hx₂).2
        rw [← hEq] at hpar2
        have h12 : IsParallel (line p x₁) (line p x₂) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨p, x₁, fun h => hpL (h ▸ hx₁), rfl⟩
            ⟨q, f x₁, fun h => not_mem_of_inter_eq_empty (by
              by_contra h'
              exact hLp_ne_L ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec p).1)
                (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr h')).mp (hLx_spec p).2.2))
              hq_spec.1 (h ▸ (hf_in x₁ hx₁).1), rfl⟩
            ⟨p, x₂, fun h => hpL (h ▸ hx₂), rfl⟩
            (isParallel_symm hpar1) hpar2
        have heq_line := (isParallel_iff_eq_of_inter_nonempty (isFlat_line p x₁) (isFlat_line p x₂)
          ⟨p, refl_left p x₁, refl_left p x₂⟩).mp h12
        by_contra hne
        have hLeq : line p x₁ = L :=
          (line_eq_of_mem (refl_right p x₁) (heq_line ▸ refl_right p x₂) hne).symm.trans
            (hL.line_eq hx₁ hx₂ hne)
        exact hpL (hLeq ▸ refl_left p x₁)
      · have hx₂ : x₂ ∉ L := fun h => hx₁ ((hLx_eq.trans (hLx_eq_L x₂ h)) ▸ (hLx_spec x₁).2.1)
        have hpar1 := (hf_out x₁ hx₁).2
        have hpar2 := (hf_out x₂ hx₂).2
        rw [← hEq] at hpar2
        have h12 : IsParallel (line a x₁) (line a x₂) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨a, x₁, fun h => hx₁ (h ▸ haL), rfl⟩
            ⟨b, f x₁, fun h => by
              have : f x₁ ∈ L := h ▸ hbL
              have hdisj : Lx x₁ ∩ L = ∅ := by
                by_contra h'
                exact hx₁ (((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec x₁).1)
                  (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr h')).mp (hLx_spec x₁).2.2) ▸
                  (hLx_spec x₁).2.1)
              exact not_mem_of_inter_eq_empty hdisj (hf_out x₁ hx₁).1 this, rfl⟩
            ⟨a, x₂, fun h => hx₂ (h ▸ haL), rfl⟩
            (isParallel_symm hpar1) hpar2
        have heq_line := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a x₁) (isFlat_line a x₂)
          ⟨a, refl_left a x₁, refl_left a x₂⟩).mp h12
        by_contra hne
        have hLxeq : line a x₁ = Lx x₁ :=
          (line_eq_of_mem (refl_right a x₁) (heq_line ▸ refl_right a x₂) hne).symm.trans
            ((hLx_spec x₁).1.line_eq (hLx_spec x₁).2.1 (hLx_eq ▸ (hLx_spec x₂).2.1) hne)
        have hdisj : Lx x₁ ∩ L = ∅ := by
          by_contra h'
          exact hx₁ (((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec x₁).1)
            (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr h')).mp (hLx_spec x₁).2.2) ▸
            (hLx_spec x₁).2.1)
        exact not_mem_of_inter_eq_empty hdisj (hLxeq ▸ refl_left a x₁) haL
    · intro y
      by_cases hy : y ∈ L
      · obtain ⟨x, ⟨hxL, hpar⟩, _⟩ :=
          hshift_pt (hLx_spec p).1 hL (hLx_spec p).2.2 hLp_ne_L hq_spec.1 (hLx_spec p).2.1 hy
        refine ⟨x, ?_⟩
        have hfx := (Classical.choose_spec (hex_in x hxL)).2 y ⟨hy, isParallel_symm hpar⟩
        simpa only [f, dite_eq_left hxL] using hfx.symm
      · have hLy_ne_L : Lx y ≠ L := fun h => hy (h ▸ (hLx_spec y).2.1)
        obtain ⟨x, ⟨hxLy, hpar⟩, _⟩ :=
          hshift_pt hL (hLx_spec y).1 (isParallel_symm (hLx_spec y).2.2) hLy_ne_L.symm
            hbL haL (hLx_spec y).2.1
        have hx_not_L : x ∉ L := by
          intro hxL
          exact hLy_ne_L ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (hLx_spec y).1)
            (isFlat_of_isLine hL) ⟨x, hxLy, hxL⟩).mp (hLx_spec y).2.2)
        have hLx_eq : Lx x = Lx y :=
          (hLx_uniq x (Lx y) (hLx_spec y).1 hxLy (hLx_spec y).2.2).symm
        refine ⟨x, ?_⟩
        have hfx := (Classical.choose_spec (hex_out x hx_not_L)).2 y
          ⟨hLx_eq.symm ▸ (hLx_spec y).2.1, isParallel_symm hpar⟩
        simpa only [f, dite_eq_right hx_not_L] using hfx.symm
  -- Parallelism: line (f x) (f y) ∥ line x y for all x ≠ y
  have hf_par_out : ∀ x y : X, x ∉ L → y ∉ L → x ≠ y →
    IsParallel (line (f x) (f y)) (line x y) := by
    intro x y hx hy hxy
    have hfxy : f x ≠ f y := fun h => hxy (hf_bij.1 h)
    by_cases hLx_Ly : Lx x = Lx y
    · have h1 : line x y = Lx x :=
        (hLx_spec x).1.line_eq (hLx_spec x).2.1 (hLx_Ly ▸ (hLx_spec y).2.1) hxy
      have h2 : line (f x) (f y) = Lx x :=
        (hLx_spec x).1.line_eq (hf_mem_Lx x) (hLx_Ly ▸ hf_mem_Lx y) hfxy
      rw [h1, h2]; exact isParallel_refl _
    · have hLx_ne_L : Lx x ≠ L := fun h => hx (h ▸ (hLx_spec x).2.1)
      have hLy_ne_L : Lx y ≠ L := fun h => hy (h ▸ (hLx_spec y).2.1)
      have hpar_xy : IsParallel (Lx x) (Lx y) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (hLx_spec x).1 hL (hLx_spec y).1 (hLx_spec x).2.2 (isParallel_symm (hLx_spec y).2.2)
      exact isParallel_symm (hThales_par (hLx_spec x).1 hL (hLx_spec y).1
        hLx_ne_L hLx_Ly hLy_ne_L.symm (hLx_spec x).2.2 hpar_xy (isParallel_symm (hLx_spec y).2.2)
        (hLx_spec x).2.1 (hf_mem_Lx x) (hf_ne_self x).symm haL hbL
        (hLx_spec y).2.1 (hf_mem_Lx y)
        (by rw [line_comm x a, line_comm (f x) b]; exact isParallel_symm (hf_out x hx).2)
        (isParallel_symm (hf_out y hy).2))
  have hf_par : ∀ x y : X, x ≠ y → IsParallel (line (f x) (f y)) (line x y) := by
    intro x y hxy
    have hfxy : f x ≠ f y := fun h => hxy (hf_bij.1 h)
    by_cases hx : x ∈ L
    · by_cases hy : y ∈ L
      · have h1 : line x y = L := hL.line_eq hx hy hxy
        have h2 : line (f x) (f y) = L := hL.line_eq (hf_in x hx).1 (hf_in y hy).1 hfxy
        rw [h1, h2]; exact isParallel_refl _
      · by_cases hyp : y = p
        · subst hyp; rw [hf_p, line_comm (f x) q, line_comm x y]; exact (hf_in x hx).2
        · by_cases hLy_Lp : Lx y = Lx p
          · -- Pick a third parallel line Lz disjoint from L ∪ Lx p
            obtain ⟨Lz, hLz, hparLzL, hdisjLz⟩ :=
              exists_parallel_line_disjoint_union hAffSp hL (hLx_spec p).1
              (isParallel_symm (hLx_spec p).2.2)
            obtain ⟨z, hzLz, _, _, _⟩ := hLz.exists_two_ne
            have hzL : z ∉ L := fun h => not_mem_of_inter_eq_empty hdisjLz hzLz (Or.inl h)
            have hzLp : z ∉ Lx p := fun h => not_mem_of_inter_eq_empty hdisjLz hzLz (Or.inr h)
            have hLz_eq : Lx z = Lz := (hLx_uniq z Lz hLz hzLz hparLzL).symm
            have hLz_ne_L : Lz ≠ L := fun h => hzL (h ▸ hzLz)
            have hLz_ne_Lp : Lz ≠ Lx p := fun h => hzLp (h ▸ hzLz)
            have hparLpLz : IsParallel (Lx p) Lz :=
              isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                (hLx_spec p).1 hL hLz (hLx_spec p).2.2 (isParallel_symm hparLzL)
            have hxz : IsParallel (line x z) (line (f x) (f z)) :=
              hThales_par hL (hLx_spec p).1 hLz hLp_ne_L.symm hLz_ne_L.symm hLz_ne_Lp.symm
                (isParallel_symm (hLx_spec p).2.2) (isParallel_symm hparLzL) hparLpLz
                hx (hf_in x hx).1 (hf_ne_self x).symm (hLx_spec p).2.1 hq_spec.1
                hzLz (hLz_eq ▸ hf_mem_Lx z)
                (by rw [line_comm x p, line_comm (f x) q]; exact isParallel_symm (hf_in x hx).2)
                (by rw [← hf_p]; exact isParallel_symm (hf_par_out p z hpL hzL
                (fun h => hzLp (h ▸ (hLx_spec p).2.1))))
            exact isParallel_symm (hThales_par hL hLz (hLx_spec p).1
              hLz_ne_L.symm hLp_ne_L.symm hLz_ne_Lp (isParallel_symm hparLzL)
              (isParallel_symm (hLx_spec p).2.2) (isParallel_symm hparLpLz)
              hx (hf_in x hx).1 (hf_ne_self x).symm hzLz (hLz_eq ▸ hf_mem_Lx z)
              (hLy_Lp ▸ (hLx_spec y).2.1) (hLy_Lp ▸ hf_mem_Lx y)
              hxz
              (isParallel_symm (hf_par_out z y hzL hy
              (fun h => hzLp (h ▸ hLy_Lp ▸ (hLx_spec y).2.1)))))
          · have hLy_ne_L : Lx y ≠ L := fun h => hy (h ▸ (hLx_spec y).2.1)
            have hparLpLy : IsParallel (Lx p) (Lx y) :=
              isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                (hLx_spec p).1 hL (hLx_spec y).1 (hLx_spec p).2.2 (isParallel_symm (hLx_spec y).2.2)
            exact isParallel_symm (hThales_par hL (hLx_spec p).1 (hLx_spec y).1
              hLp_ne_L.symm hLy_ne_L.symm (Ne.symm hLy_Lp)
              (isParallel_symm (hLx_spec p).2.2) (isParallel_symm (hLx_spec y).2.2) hparLpLy
              hx (hf_in x hx).1 (hf_ne_self x).symm (hLx_spec p).2.1 hq_spec.1
              (hLx_spec y).2.1 (hf_mem_Lx y)
              (by rw [line_comm x p, line_comm (f x) q]; exact isParallel_symm (hf_in x hx).2)
              (by rw [← hf_p]; exact isParallel_symm (hf_par_out p y hpL hy (Ne.symm hyp))))
    · by_cases hy : y ∈ L
      · rw [line_comm (f x) (f y), line_comm x y]
        -- Symmetric to the x ∈ L, y ∉ L case above
        by_cases hxp : x = p
        · subst hxp; rw [hf_p, line_comm (f y) q, line_comm y x]; exact (hf_in y hy).2
        · by_cases hLx_Lp : Lx x = Lx p
          · obtain ⟨Lz, hLz, hparLzL, hdisjLz⟩ :=
              exists_parallel_line_disjoint_union hAffSp hL (hLx_spec p).1
              (isParallel_symm (hLx_spec p).2.2)
            obtain ⟨z, hzLz, _, _, _⟩ := hLz.exists_two_ne
            have hzL : z ∉ L := fun h => not_mem_of_inter_eq_empty hdisjLz hzLz (Or.inl h)
            have hzLp : z ∉ Lx p := fun h => not_mem_of_inter_eq_empty hdisjLz hzLz (Or.inr h)
            have hLz_eq : Lx z = Lz := (hLx_uniq z Lz hLz hzLz hparLzL).symm
            have hLz_ne_L : Lz ≠ L := fun h => hzL (h ▸ hzLz)
            have hLz_ne_Lp : Lz ≠ Lx p := fun h => hzLp (h ▸ hzLz)
            have hparLpLz : IsParallel (Lx p) Lz :=
              isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                (hLx_spec p).1 hL hLz (hLx_spec p).2.2 (isParallel_symm hparLzL)
            have hyz : IsParallel (line y z) (line (f y) (f z)) :=
              hThales_par hL (hLx_spec p).1 hLz hLp_ne_L.symm hLz_ne_L.symm hLz_ne_Lp.symm
                (isParallel_symm (hLx_spec p).2.2) (isParallel_symm hparLzL) hparLpLz
                hy (hf_in y hy).1 (hf_ne_self y).symm (hLx_spec p).2.1 hq_spec.1
                hzLz (hLz_eq ▸ hf_mem_Lx z)
                (by rw [line_comm y p, line_comm (f y) q]; exact isParallel_symm (hf_in y hy).2)
                (by rw [← hf_p]; exact isParallel_symm (hf_par_out p z hpL hzL
                (fun h => hzLp (h ▸ (hLx_spec p).2.1))))
            exact isParallel_symm (hThales_par hL hLz
              (hLx_spec p).1 hLz_ne_L.symm hLp_ne_L.symm hLz_ne_Lp (isParallel_symm hparLzL)
              (isParallel_symm (hLx_spec p).2.2) (isParallel_symm hparLpLz)
              hy (hf_in y hy).1 (hf_ne_self y).symm hzLz (hLz_eq ▸ hf_mem_Lx z)
              (hLx_Lp ▸ (hLx_spec x).2.1) (hLx_Lp ▸ hf_mem_Lx x)
              hyz
              (isParallel_symm (hf_par_out z x hzL hx
              (fun h => hzLp (h ▸ hLx_Lp ▸ (hLx_spec x).2.1)))))
          · have hLx_ne_L : Lx x ≠ L := fun h => hx (h ▸ (hLx_spec x).2.1)
            have hparLpLx : IsParallel (Lx p) (Lx x) :=
              isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
                (hLx_spec p).1 hL (hLx_spec x).1 (hLx_spec p).2.2 (isParallel_symm (hLx_spec x).2.2)
            exact isParallel_symm (hThales_par hL (hLx_spec p).1 (hLx_spec x).1
              hLp_ne_L.symm hLx_ne_L.symm (Ne.symm hLx_Lp)
              (isParallel_symm (hLx_spec p).2.2) (isParallel_symm (hLx_spec x).2.2) hparLpLx
              hy (hf_in y hy).1 (hf_ne_self y).symm (hLx_spec p).2.1 hq_spec.1
              (hLx_spec x).2.1 (hf_mem_Lx x)
              (by rw [line_comm y p, line_comm (f y) q]; exact isParallel_symm (hf_in y hy).2)
              (by rw [← hf_p]; exact isParallel_symm (hf_par_out p x hpL hx (Ne.symm hxp))))
      · exact hf_par_out x y hx hy hxy
  -- Build LinerEquiv T from f
  have hf_isLine_img : ∀ Λ : Set X, IsLine Λ → IsLine (f '' Λ) ∧ IsParallel (f '' Λ) Λ := by
    intro Λ hΛ
    obtain ⟨x, hxΛ, y, hyΛ, hxy⟩ := hΛ.exists_two_ne
    have hfxy : f x ≠ f y := fun h => hxy (hf_bij.1 h)
    have hpar_xy := hf_par x y hxy
    have hΛ_eq : line x y = Λ := hΛ.line_eq hxΛ hyΛ hxy
    have hsub : f '' Λ ⊆ line (f x) (f y) := by
      rintro _ ⟨z, hzΛ, rfl⟩
      by_cases hzx : z = x
      · rw [hzx]; exact refl_left (f x) (f y)
      · have hpar_xz := hf_par x z (Ne.symm hzx)
        have hxz_eq : line x z = line x y := line_eq_of_mem (refl_left x y) (hΛ_eq.symm ▸ hzΛ)
          (Ne.symm hzx)
        have hpar_f : IsParallel (line (f x) (f z)) (line (f x) (f y)) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨f x, f z, fun h => hzx (hf_bij.1 h.symm), rfl⟩ ⟨x, y, hxy, rfl⟩
            ⟨f x, f y, hfxy, rfl⟩ (hxz_eq ▸ hpar_xz) (isParallel_symm hpar_xy)
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line (f x) (f z))
          (isFlat_line (f x) (f y)) ⟨f x, refl_left _ _, refl_left _ _⟩).mp hpar_f
        exact heq ▸ refl_right (f x) (f z)
    have hsup : line (f x) (f y) ⊆ f '' Λ := by
      intro w hw
      obtain ⟨z, rfl⟩ := hf_bij.2 w
      refine ⟨z, ?_, rfl⟩
      by_cases hzx : z = x
      · exact hzx ▸ hxΛ
      · have hpar_xz := hf_par x z (Ne.symm hzx)
        have hfxz_eq : line (f x) (f z) = line (f x) (f y) :=
          line_eq_of_mem (refl_left (f x) (f y)) hw (fun h => hzx (hf_bij.1 h.symm))
        have hpar_orig : IsParallel (line x z) (line x y) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨x, z, Ne.symm hzx, rfl⟩ ⟨f x, f y, hfxy, rfl⟩ ⟨x, y, hxy, rfl⟩
            (hfxz_eq ▸ isParallel_symm hpar_xz) hpar_xy
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x z)
          (isFlat_line x y) ⟨x, refl_left _ _, refl_left _ _⟩).mp hpar_orig
        exact hΛ_eq ▸ heq ▸ refl_right x z
    have himg : f '' Λ = line (f x) (f y) := Set.Subset.antisymm hsub hsup
    rw [himg, ← hΛ_eq]
    exact ⟨⟨f x, f y, hfxy, rfl⟩, hpar_xy⟩
  have hf_flat : ∀ x y z : X, Liner.L (f x) (f y) (f z) ↔ Liner.L x y z :=
    ((isFlatFun_tfae_of_bijective hf_bij).out 3 2).mp (fun S hS => (hf_isLine_img S hS).1)
  let T : LinerEquiv X X :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_L_iff := fun {x y z} => hf_flat x y z }
  refine ⟨T, ⟨fun Λ hΛ => by simpa [T] using (hf_isLine_img Λ hΛ).2, Or.inr ?_⟩, hf_a⟩
  ext x
  simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
  exact hf_ne_self x

/-- **Theorem 13.5.12.** For an affine space `X`, the following are equivalent:
(1) `X` is Thalesian;
(2) for every line `L` in `X`, the group of line translations `Sym_X^#(L)` is Abelian;
(3) for some concurrent lines `L, Λ` in `X`, both `Sym_X^#(L)` and `Sym_X^#(Λ)` are Abelian. -/
theorem thalesian_tfae (hAffSp : IsAffineSpace X) :
    List.TFAE
      [ IsThalesian X,
        ∀ L : Set X, IsLine L → ∀ S₁ S₂ : Set (X × X),
          IsLineTranslation S₁ → IsLineTranslation S₂ →
          Prod.fst '' S₁ = L → Prod.snd '' S₁ = L →
          Prod.fst '' S₂ = L → Prod.snd '' S₂ = L →
          relComp S₁ S₂ = relComp S₂ S₁,
        ∃ L Λ : Set X, IsLine L ∧ IsLine Λ ∧ (L ∩ Λ).Nonempty ∧ L ≠ Λ ∧
          (∀ S₁ S₂ : Set (X × X), IsLineTranslation S₁ → IsLineTranslation S₂ →
            Prod.fst '' S₁ = L → Prod.snd '' S₁ = L →
            Prod.fst '' S₂ = L → Prod.snd '' S₂ = L →
            relComp S₁ S₂ = relComp S₂ S₁) ∧
          (∀ S₁ S₂ : Set (X × X), IsLineTranslation S₁ → IsLineTranslation S₂ →
            Prod.fst '' S₁ = Λ → Prod.snd '' S₁ = Λ →
            Prod.fst '' S₂ = Λ → Prod.snd '' S₂ = Λ →
            relComp S₁ S₂ = relComp S₂ S₁) ] := by
  tfae_have 1 → 2 := by
    intro hTh L hL S₁ S₂ hS₁ hS₂ hS₁dom hS₁rng hS₂dom hS₂rng
    have htra := translationSpace_of_isThalesian hAffSp hTh
    have h13 := (translation_space_tfae hAffSp).out 1 3
    obtain ⟨T₁, hT₁, hT₁eq⟩ := h13.mp htra S₁ hS₁
    obtain ⟨T₂, hT₂, hT₂eq⟩ := h13.mp htra S₂ hS₂
    rw [hS₁dom] at hT₁eq; rw [hS₂dom] at hT₂eq
    have hT₁L : T₁ '' L = L := by rw [← equivRestrict_snd_image T₁ L, hT₁eq, hS₁rng]
    have hT₂L : T₂ '' L = L := by rw [← equivRestrict_snd_image T₂ L, hT₂eq, hS₂rng]
    obtain ⟨o, _, _, _, _⟩ := hL.exists_two_ne
    have horb : {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} = Set.univ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact htra o x
    have hrk_ne : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2 := by
      rw [horb]; intro h; have h3 :=
        hAffSp.three_le_rank; rw [h] at h3; exact absurd h3 (by norm_num)
    have hcomm : T₁ * T₂ = T₂ * T₁ :=
      traSubgroup_comm hAffSp.isProaffine hAffSp.isRegular hrk_ne hT₁ hT₂
    rw [← hT₁eq, ← hT₂eq]
    calc relComp (equivRestrict T₁ L) (equivRestrict T₂ L)
        = relComp (equivRestrict T₁ (T₂ '' L)) (equivRestrict T₂ L) := by rw [hT₂L]
      _ = equivRestrict (T₁ * T₂) L := (equivRestrict_mul T₁ T₂ L).symm
      _ = equivRestrict (T₂ * T₁) L := by rw [hcomm]
      _ = relComp (equivRestrict T₂ (T₁ '' L)) (equivRestrict T₁ L) := equivRestrict_mul T₂ T₁ L
      _ = relComp (equivRestrict T₂ L) (equivRestrict T₁ L) := by rw [hT₁L]
  tfae_have 2 → 3 := by
    intro h2
    obtain ⟨o, a, b, hoa, hob, hnot_col⟩ : ∃ o a b : X, o ≠ a ∧ o ≠ b ∧ b ∉ line o a := by
      have h3 := hAffSp.three_le_rank
      obtain ⟨o, a, hoa⟩ : ∃ o a : X, o ≠ a := by
        by_contra hall; push Not at hall
        have hle : rank (Set.univ : Set X) ≤ 1 := by
          by_cases hemp : (Set.univ : Set X) = ∅
          · rw [hemp, rank_empty]; norm_num
          · obtain ⟨x, _⟩ := Set.nonempty_iff_ne_empty.mpr hemp
            have : (Set.univ : Set X) = {x} :=
              Set.eq_singleton_iff_unique_mem.mpr ⟨trivial, fun y _ => hall y x⟩
            rw [this, rank_singleton]
        exact absurd (h3.trans hle) (by norm_num)
      obtain ⟨b, hb⟩ : ∃ b : X, b ∉ line o a := by
        by_contra hall; push Not at hall
        have hL0 : IsLine (line o a) := ⟨o, a, hoa, rfl⟩
        have huniv : line o a = Set.univ := Set.eq_univ_of_forall hall
        rw [← huniv, ((isLine_iff_isFlat_and_rank_eq_two _).mp hL0).2] at h3
        exact absurd h3 (by norm_num)
      exact ⟨o, a, b, hoa, fun h => hb (h ▸ refl_left o a), hb⟩
    refine ⟨line o a, line o b, ⟨o, a, hoa, rfl⟩, ⟨o, b, hob, rfl⟩,
      ⟨o, refl_left o a, refl_left o b⟩, fun h => hnot_col (h ▸ refl_right o b),
      h2 (line o a) ⟨o, a, hoa, rfl⟩, h2 (line o b) ⟨o, b, hob, rfl⟩⟩
  tfae_have 3 → 1 := by
    rintro ⟨L, Λ, hL, hΛ, ⟨o, hoL, hoΛ⟩, hLΛ, hcommL, hcommΛ⟩
    by_cases hrk : rank (Set.univ : Set X) ≠ 3
    · exact isThalesian_of_isDesarguesian_isProclus
        (isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk)
        (isProclus_of_isPlayfair hAffSp.isPlayfair)
    · push Not at hrk
      -- X is a Playfair plane (rank 3). Show X is a translation space, then apply
      -- isThalesian_of_translationSpace.
      -- Claim 13.5.13: For every p ∈ L ∪ Λ, there exists a translation T with T o = p.
      have hclaim13 : ∀ p ∈ L ∪ Λ, ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = p := by
        intro p hp
        rcases hp with hpL | hpΛ
        · obtain ⟨S₁, S₂, _, _, hS, hSdom, hSrng, hSop⟩ :=
            exists_lineTranslation_two_shifts hAffSp hL hL (isParallel_refl L) hoL hpL
          obtain ⟨T, hT, hTeq⟩ :=
            ((gleason_tfae hAffSp hL hS.1 hSdom hSrng).out 2 1).mp
              (fun S' hS' hS'dom hS'rng => hcommL S' (relComp S₂ S₁)
              hS' hS hS'dom hS'rng hSdom hSrng)
          refine ⟨T, hT, ?_⟩
          exact (hTeq.symm ▸ hSop).2.symm
        · obtain ⟨S₁, S₂, _, _, hS, hSdom, hSrng, hSop⟩ :=
            exists_lineTranslation_two_shifts hAffSp hΛ hΛ (isParallel_refl Λ) hoΛ hpΛ
          obtain ⟨T, hT, hTeq⟩ :=
            ((gleason_tfae hAffSp hΛ hS.1 hSdom hSrng).out 2 1).mp
              (fun S' hS' hS'dom hS'rng => hcommΛ S' (relComp S₂ S₁)
              hS' hS hS'dom hS'rng hSdom hSrng)
          refine ⟨T, hT, ?_⟩
          exact (hTeq.symm ▸ hSop).2.symm
      -- Show every p ∈ X is T o for some translation T
      have horb : ∀ p : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = p := by
        intro p
        by_cases hp : p ∈ L ∪ Λ
        · exact hclaim13 p hp
        · have hpL : p ∉ L := fun h => hp (Or.inl h)
          have hpΛ : p ∉ Λ := fun h => hp (Or.inr h)
          obtain ⟨Lp, ⟨hLp, hpLp, hparLpL⟩, _⟩ :=
            existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hpL
          obtain ⟨Λp, ⟨hΛp, hpΛp, hparΛpΛ⟩, _⟩ :=
            existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hΛ hpΛ
          have hnot_par_LΛ : ¬ IsParallel L Λ := fun h =>
            hLΛ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
              (isFlat_of_isLine hΛ) ⟨o, hoL, hoΛ⟩).mp h)
          have hnot_par_LpΛ : ¬ IsParallel Lp Λ := fun h =>
            hnot_par_LΛ (isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
              hAffSp.isRegular hL hLp hΛ (isParallel_symm hparLpL) h)
          have hnot_par_ΛpL : ¬ IsParallel Λp L := fun h =>
            hnot_par_LΛ (isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
              hAffSp.isRegular hL hΛp hΛ (isParallel_symm h) hparΛpΛ)
          have hLp_inter_Λ : (Lp ∩ Λ).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hnot_par_LpΛ ((isParallel_lines_iff hAffSp.isKRanked_three hLp hΛ).mpr
              ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hrk), Or.inr hemp⟩)
          have hΛp_inter_L : (Λp ∩ L).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            exact hnot_par_ΛpL ((isParallel_lines_iff hAffSp.isKRanked_three hΛp hL).mpr
              ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hrk), Or.inr hemp⟩)
          obtain ⟨y, hyLp, hyΛ⟩ := hLp_inter_Λ
          obtain ⟨x, hxΛp, hxL⟩ := hΛp_inter_L
          obtain ⟨Tx, hTx, hTxo⟩ := hclaim13 x (Or.inl hxL)
          obtain ⟨Ty, hTy, hTyo⟩ := hclaim13 y (Or.inr hyΛ)
          refine ⟨Tx * Ty,
            (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hTx hTy,
            ?_⟩
          -- Tx (Ty o) = Tx y = p, since Tx y ∈ Tx '' Λ = Λp and Tx y ∈ Tx '' L_y = Lp
          rw [LinerEquiv.mul_apply, hTyo]
          have hTxL : Tx '' L = L :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine ((Tx.isLine_image_iff L).mpr hL))
              (isFlat_of_isLine hL) ⟨x, ⟨o, hoL, hTxo⟩, hxL⟩).mp (hTx.isDilation L hL)
          have hTxLp : Tx '' Lp = Lp :=
            hTx.image_eq_of_isParallel hAffSp hL hLp hTxL hparLpL
          have hTxΛ : Tx '' Λ = Λp := by
            have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine
              hAffSp.isRegular ((Tx.isLine_image_iff Λ).mpr hΛ) hΛ hΛp
              (hTx.isDilation Λ hΛ) (isParallel_symm hparΛpΛ)
            exact (isParallel_iff_eq_of_inter_nonempty
              (isFlat_of_isLine ((Tx.isLine_image_iff Λ).mpr hΛ))
              (isFlat_of_isLine hΛp) ⟨x, ⟨o, hoΛ, hTxo⟩, hxΛp⟩).mp hpar
          have hTxy_Lp : Tx y ∈ Lp := hTxLp ▸ ⟨y, hyLp, rfl⟩
          have hTxy_Λp : Tx y ∈ Λp := hTxΛ ▸ ⟨y, hyΛ, rfl⟩
          by_contra hne
          have heq : Lp = Λp := hLp.eq_of_mem_two hΛp hTxy_Lp hpLp hTxy_Λp hpΛp hne
          exact hnot_par_LpΛ (heq ▸ hparΛpΛ)
      -- Now X is a translation space (compose T_y * T_x⁻¹)
      refine isThalesian_of_translationSpace hAffSp (fun x y => ?_)
      obtain ⟨Tx, hTx, hTxo⟩ := horb x
      obtain ⟨Ty, hTy, hTyo⟩ := horb y
      refine ⟨Ty * Tx⁻¹,
        (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hTy
          ((traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).inv_mem hTx),
        ?_⟩
      rw [LinerEquiv.mul_apply, ← hTxo]
      change Ty (Tx.toEquiv.symm (Tx.toEquiv o)) = y
      rw [Tx.toEquiv.symm_apply_apply]
      exact hTyo
  tfae_finish

end TranslationSpaces

end Liner
