import LeanGeom.Liner.ProjectivePlanes.AlgebraGeometry
import LeanGeom.Liner.Thales
import LeanGeom.Liner.Vectors

/-!
# Moufang Projective Planes (Chapter 34, §34.7)

Formalizes translation lines in projective planes and Theorem 34.7.1 (Moufang, 1933;
Skornyakov, 1951; San-Soucie, 1955) characterizing Moufang projective planes.
-/

namespace Liner

open scoped Cardinal

universe u

section MoufangProjectivePlanes

variable {P : Type u} [Liner P]

/-- A line `L` in a projective plane `P` is a *translation line* if for any distinct points
`x, y ∉ L`, there exists an automorphism `A` of `P` with `A x = y` and `fixSet A = L`. -/
def IsTranslationLine (P : Type u) [Liner P] (L : Set P) : Prop :=
  IsLine L ∧ ∀ x y : P, x ∉ L → y ∉ L → x ≠ y →
    ∃ A : LinerEquiv P P, A x = y ∧ fixSet A = L

/-- A line `L` in a projective plane `P` is a translation line iff `P` is `[L, L)`-transitive. -/
lemma isTranslationLine_iff_isLineLineTransitive (hPP : IsProjectivePlane P)
    {L : Set P} (hL : IsLine L) :
    IsTranslationLine P L ↔ IsLineLineTransitive P L L := by
  constructor
  · rintro ⟨-, hTr⟩ p hp x y hx hyx hy
    by_cases hxy : x = y
    · exact ⟨1, (autCentralAxial P p L).one_mem, hxy⟩
    have hxL : x ∉ L := fun h => hx (Or.inr h)
    have hyL : y ∉ L := fun h => hy (Or.inr h)
    obtain ⟨A, hAx, hfix⟩ := hTr x y hxL hyL hxy
    have hAL : L ⊆ fixSet A := hfix.symm.subset
    obtain ⟨c, hc⟩ := (isCentral_iff_isAxial hPP A).mpr ⟨L, hL, hAL⟩
    have hcL : c ∈ L := hfix ▸ hc.apply_self
    have hc_xy : c ∈ line x y := by
      have hy_xc : y ∈ line x c := by
        have : A x ∈ A '' line x c := ⟨x, refl_left x c, rfl⟩
        rw [hc x, hAx] at this; exact this
      exact mem_line_right_of_mem hy_xc hxy
    have hline_xy : line x y = line p x := by
      have hxp : x ≠ p := fun h => hx (Or.inl h)
      exact line_eq_of_mem (refl_right p x) hyx hxy
    have hcp : c = p := (hPP.existsUnique_inter ⟨p, x, fun h => hx (Or.inl h.symm), rfl⟩ hL
      (fun h => hxL (h ▸ refl_right p x))).unique ⟨hline_xy ▸ hc_xy, hcL⟩ ⟨refl_left p x, hp⟩
    exact ⟨A, ⟨hcp ▸ hc, hAL⟩, hAx⟩
  · intro hLL
    refine ⟨hL, fun x y hxL hyL hxy => ?_⟩
    have hne : line x y ≠ L := fun h => hxL (h ▸ refl_left x y)
    obtain ⟨p, ⟨hp_xy, hpL⟩, -⟩ := hPP.existsUnique_inter ⟨x, y, hxy, rfl⟩ hL hne
    have hxp : x ≠ p := fun h => hxL (h ▸ hpL)
    have hyp : y ≠ p := fun h => hyL (h ▸ hpL)
    have hy_px : y ∈ line p x := by
      rw [line_eq_of_mem hp_xy (refl_left x y) hxp.symm]; exact refl_right x y
    obtain ⟨A, hA, hAx⟩ := hLL p hpL x y
      (fun | Or.inl h => hxp h | Or.inr h => hxL h) hy_px
      (fun | Or.inl h => hyp h | Or.inr h => hyL h)
    have hAne : A ≠ 1 := fun h => hxy (by rw [← hAx, h]; rfl)
    refine ⟨A, hAx, ?_⟩
    rw [autCentralAxial_fixSet hPP hL hA hAne, Set.insert_eq_of_mem hpL]

/-- `IsTranslationLine` is preserved by automorphisms. -/
lemma IsTranslationLine.map_equiv {L : Set P} (h : IsTranslationLine P L) (A : LinerEquiv P P) :
    IsTranslationLine P (A '' L) := by
  refine ⟨(A.isLine_image_iff L).mpr h.1, fun x y hx hy hxy => ?_⟩
  have hx' : A.symm x ∉ L := fun h1 => hx ⟨A.symm x, h1, A.apply_symm_apply x⟩
  have hy' : A.symm y ∉ L := fun h1 => hy ⟨A.symm y, h1, A.apply_symm_apply y⟩
  have hxy' : A.symm x ≠ A.symm y := fun h1 => hxy (A.symm.injective h1)
  obtain ⟨F, hFx, hfix⟩ := h.2 (A.symm x) (A.symm y) hx' hy' hxy'
  refine ⟨A * F * A⁻¹, ?_, ?_⟩
  · change A (F (A.symm x)) = y
    rw [hFx, A.apply_symm_apply]
  · ext z
    simp only [mem_fixSet, Set.mem_image]
    constructor
    · intro hz
      have hFz : F (A.symm z) = A.symm z := A.injective (hz.trans (A.apply_symm_apply z).symm)
      exact ⟨A.symm z, hfix ▸ hFz, A.apply_symm_apply z⟩
    · rintro ⟨w, hwL, rfl⟩
      change A (F (A.symm (A w))) = A w
      have hFw : F w = w := by rwa [← hfix] at hwL
      rw [A.symm_apply_apply, hFw]

/-- Helper: every projective plane that is not 4-long is Desarguesian (hence Moufang). -/
lemma isDesarguesian_of_not_isLong_four (hPP : IsProjectivePlane P) (hnot4 : ¬ IsLong P 4) :
    IsDesarguesian P := by
  obtain ⟨μ, hμ⟩ := isKBalanced_two_of_isLong_three_and_isProjective hPP.isLong_three
    hPP.isProjective
  have hμ3 : μ = 3 := by
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
    have hge : (3 : Cardinal.{u}) ≤ μ := by
      have := hPP.isLong_three L₀ hL₀; rwa [hμ.mk_line hL₀] at this
    have hlt : μ < 4 := by
      by_contra h4; push Not at h4
      exact hnot4 (fun S hS => by rw [hμ.mk_line hS]; exact h4)
    exact cardinal_eq_nat_of_le_of_lt hge (by simpa using hlt)
  have hSt : IsSteiner P := by subst hμ3; exact hμ
  have h3Reg : IsKRegular P 3 :=
    isRegular_iff_forall_isKRegular.mp
      (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPP.isProjective)) 3
  exact isDesarguesian_of_isSteiner_isKRegular_three hSt h3Reg

/-- Helper: every 4-long projective plane admits a projective base. -/
lemma exists_projectiveBase (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    Nonempty (ProjectiveBase P) := by
  obtain ⟨o⟩ := hPP.nonempty
  obtain ⟨M, hM, hoM⟩ := hPP.exists_line_not_mem o
  obtain ⟨h, hhM, v, hvM, hhv⟩ := hM.exists_two_ne
  have ho_hv : o ∉ line h v := by rwa [hM.line_eq hhM hvM hhv]
  obtain ⟨B, -, -, -⟩ := exists_projectiveBase_of_triangle hPP h4 hhv ho_hv
  exact ⟨B⟩

/-- Theorem 34.7.1 (Moufang, 1933; Skornyakov, 1951; San-Soucie, 1955), conditions (1)–(6)
for 4-long projective planes. -/
theorem isMoufang_projectivePlane_ternar_tfae (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    List.TFAE
      [ IsMoufang P
      , IsEverywhere IsThalesian P
      , ∀ L : Set P, IsLine L → IsTranslationLine P L
      , ∃ L₁ L₂ : Set P, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧
          IsTranslationLine P L₁ ∧ IsTranslationLine P L₂
      , ∃ B : ProjectiveBase P,
          (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus ∧ (B.toTernar hPP h4).IsAltDot
      , ∀ B : ProjectiveBase P,
          (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus ∧ (B.toTernar hPP h4).IsAltDot ] := by
  tfae_have 1 ↔ 2 := isMoufang_iff_isEverywhere_isThalesian hPP.isProjective
  tfae_have 2 ↔ 3 := by
    rw [← isMoufang_iff_isEverywhere_isThalesian hPP.isProjective,
        isMoufang_iff_forall_hyperplane_isThalesian hPP.isProjective]
    constructor
    · intro hAll L hL
      obtain ⟨h, hhL, v, hvL, hhv⟩ := hL.exists_two_ne
      obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hhv.symm
      have hinf : B.infLine hPP = L := by
        unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact hL.line_eq hhL hvL hhv
      have hTh : IsThalesian (B.affPlane hPP) := by
        unfold ProjectiveBase.affPlane; rw [hinf]
        exact hAll L ((hPP.isHyperplane_iff_isLine L).mpr hL)
      have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective
        (B.isHyperplane_infLine hPP)
      have hTr : IsTranslationLiner (B.affPlane hPP) :=
        (isThalesian_iff_isTranslationLiner (B.affPlane_isLong_three hPP h4)
          hAffReg.1 hAffReg.2).mp hTh
      have hLL : IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) :=
        (B.isLineLineTransitive_infLine_iff hPP h4).mpr hTr
      rw [hinf] at hLL
      exact (isTranslationLine_iff_isLineLineTransitive hPP hL).mpr hLL
    · intro hAll H hH
      have hL : IsLine H := (hPP.isHyperplane_iff_isLine H).mp hH
      obtain ⟨h, hhL, v, hvL, hhv⟩ := hL.exists_two_ne
      obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hhv.symm
      have hinf : B.infLine hPP = H := by
        unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact hL.line_eq hhL hvL hhv
      have hLL : IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) := by
        rw [hinf]; exact (isTranslationLine_iff_isLineLineTransitive hPP hL).mp (hAll H hL)
      have hTr : IsTranslationLiner (B.affPlane hPP) :=
        (B.isLineLineTransitive_infLine_iff hPP h4).mp hLL
      have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective
        (B.isHyperplane_infLine hPP)
      have hTh : IsThalesian (B.affPlane hPP) :=
        (isThalesian_iff_isTranslationLiner (B.affPlane_isLong_three hPP h4)
          hAffReg.1 hAffReg.2).mpr hTr
      unfold ProjectiveBase.affPlane at hTh
      rwa [hinf] at hTh
  tfae_have 3 → 4 := by
    intro hAll
    obtain ⟨B⟩ := exists_projectiveBase hPP h4
    refine ⟨B.infLine hPP, line B.o (B.vertInf hPP), B.isLine_infLine hPP,
      ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩,
      fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _),
      hAll _ (B.isLine_infLine hPP),
      hAll _ ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩⟩
  tfae_have 4 → 5 := by
    rintro ⟨L₁, L₂, hL₁, hL₂, hne, hTr₁, hTr₂⟩
    obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ := hPP.existsUnique_inter hL₁ hL₂ hne
    obtain ⟨h, hh₁, hhv⟩ := hL₁.exists_ne v
    obtain ⟨o, ho₂, hov⟩ := hL₂.exists_ne v
    have ho_not : o ∉ line h v := by
      rw [hL₁.line_eq hh₁ hv₁ hhv]
      intro ho₁
      exact hov ((hPP.existsUnique_inter hL₁ hL₂ hne).unique ⟨ho₁, ho₂⟩ ⟨hv₁, hv₂⟩)
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hhv ho_not
    have hinf : B.infLine hPP = L₁ := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact hL₁.line_eq hh₁ hv₁ hhv
    have hov_eq : line B.o (B.vertInf hPP) = L₂ := by
      rw [hBo, hBv]; exact hL₂.line_eq ho₂ hv₂ hov
    have hLL₁ : IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) := by
      rw [hinf]; exact (isTranslationLine_iff_isLineLineTransitive hPP hL₁).mp hTr₁
    have hLL₂ : IsLineLineTransitive P (line B.o (B.vertInf hPP)) (line B.o (B.vertInf hPP)) := by
      rw [hov_eq]; exact (isTranslationLine_iff_isLineLineTransitive hPP hL₂).mp hTr₂
    exact ⟨B, ((B.ternar_isAlt_trans_tfae hPP h4).out 2 1).mp
      (And.intro hLL₁ (And.intro (hLL₂ _ (refl_right _ _)) (hLL₂ _ (refl_left _ _))))⟩
  tfae_have 5 → 3 := by
    rintro ⟨B, hAlt⟩
    have hAP := B.affPlane_isAffinePlane hPP h4
    let AB := B.toAffineBase hPP h4
    have h15 := ((B.ternar_isAlt_trans_tfae hPP h4).out 1 2).mp hAlt
    have hShear : IsShearLiner (B.affPlane hPP) :=
      ((B.ternar_isAlt_shears_tfae hPP h4).out 1 4).mp hAlt
    have hTr_inf : IsTranslationLine P (B.infLine hPP) :=
      (isTranslationLine_iff_isLineLineTransitive hPP (B.isLine_infLine hPP)).mpr h15.1
    have hLL_ov : IsLineLineTransitive P (line B.o (B.vertInf hPP))
        (line B.o (B.vertInf hPP)) := fun p hp =>
      h15.2.2.of_mem_line hPP ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ h15.2.1 hp
    have hTr_ov : IsTranslationLine P (line B.o (B.vertInf hPP)) :=
      (isTranslationLine_iff_isLineLineTransitive hPP
        ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩).mpr hLL_ov
    intro L hL
    by_cases hL_inf : L = B.infLine hPP
    · rwa [hL_inf]
    obtain ⟨q, ⟨hqL, hqI⟩, hq_uniq⟩ := hPP.existsUnique_inter hL (B.isLine_infLine hPP) hL_inf
    obtain ⟨x, hxL, hxq⟩ := hL.exists_ne q
    obtain ⟨y, hy_xq, hyx, hyq⟩ := hPP.isLong_three.exists_third_point hxq
    have hyL : y ∈ L := (hL.line_eq hxL hqL hxq).symm ▸ hy_xq
    have hxI : x ∉ B.infLine hPP := fun h => hxq (hq_uniq x ⟨hxL, h⟩)
    have hyI : y ∉ B.infLine hPP := fun h => hyq (hq_uniq y ⟨hyL, h⟩)
    let x' : B.affPlane hPP := ⟨x, Set.mem_univ _, hxI⟩
    let y' : B.affPlane hPP := ⟨y, Set.mem_univ _, hyI⟩
    have hxy' : x' ≠ y' := fun h => hyx (congrArg Subtype.val h).symm
    have how' : AB.o ≠ AB.w := fun h => B.o_ne_w (congrArg Subtype.val h)
    obtain ⟨A, hAo, hAw⟩ :=
      hShear.exists_equiv_map_pair hAP.isPlayfair hAP.isPlaneLiner how' hxy'
    have hPC := B.isProjectiveCompletion_affPlane hPP
    have h3 := B.affPlane_isLong_three hPP h4
    obtain ⟨Abar, hAbar, -⟩ := existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 A
    have hAbar_o : Abar B.o = x := (hAbar AB.o).trans (congrArg Subtype.val hAo)
    have hAbar_w : Abar B.w = y := (hAbar AB.w).trans (congrArg Subtype.val hAw)
    have himg : Abar '' line B.o (B.vertInf hPP) = L := by
      rw [B.line_o_vertInf hPP, Abar.image_line, hAbar_o, hAbar_w]
      exact hL.line_eq hxL hyL hyx.symm
    rw [← himg]
    exact hTr_ov.map_equiv Abar
  tfae_have 3 → 6 := by
    intro hAll B
    have hLL_inf : IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) :=
      (isTranslationLine_iff_isLineLineTransitive hPP (B.isLine_infLine hPP)).mp
        (hAll _ (B.isLine_infLine hPP))
    have hLL_ov : IsLineLineTransitive P (line B.o (B.vertInf hPP))
        (line B.o (B.vertInf hPP)) :=
      (isTranslationLine_iff_isLineLineTransitive hPP
        ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩).mp
        (hAll _ ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩)
    exact ((B.ternar_isAlt_trans_tfae hPP h4).out 2 1).mp
      (And.intro hLL_inf (And.intro (hLL_ov _ (refl_right _ _)) (hLL_ov _ (refl_left _ _))))
  tfae_have 6 → 5 := fun h => let ⟨B⟩ := exists_projectiveBase hPP h4; ⟨B, h B⟩
  tfae_finish

/-- Theorem 34.7.1, conditions (1)–(4) for an arbitrary projective plane. -/
theorem isMoufang_projectivePlane_tfae (hPP : IsProjectivePlane P) :
    List.TFAE
      [ IsMoufang P
      , IsEverywhere IsThalesian P
      , ∀ L : Set P, IsLine L → IsTranslationLine P L
      , ∃ L₁ L₂ : Set P, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧
          IsTranslationLine P L₁ ∧ IsTranslationLine P L₂ ] := by
  by_cases h4 : IsLong P 4
  · have h := isMoufang_projectivePlane_ternar_tfae hPP h4
    tfae_have 1 ↔ 2 := h.out 1 2
    tfae_have 2 ↔ 3 := h.out 2 3
    tfae_have 3 ↔ 4 := h.out 3 4
    tfae_finish
  · have hM : IsMoufang P := isMoufang_of_isDesarguesian (isDesarguesian_of_not_isLong_four hPP h4)
    have hTh : IsEverywhere IsThalesian P :=
      (isMoufang_iff_isEverywhere_isThalesian hPP.isProjective).mp hM
    have hAll : ∀ L : Set P, IsLine L → IsTranslationLine P L := fun L hL =>
      (isTranslationLine_iff_isLineLineTransitive hPP hL).mpr
        (fun _ _ => isPointLineTransitive_of_not_isLong_four hPP h4 hL)
    have hTwo : ∃ L₁ L₂ : Set P, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧
        IsTranslationLine P L₁ ∧ IsTranslationLine P L₂ := by
      obtain ⟨p⟩ := hPP.nonempty
      obtain ⟨L₁, hL₁, hpL₁⟩ := hPP.exists_line_not_mem p
      obtain ⟨q, hqL₁, -⟩ := hL₁.exists_two_ne
      have hpq : p ≠ q := fun h => hpL₁ (h ▸ hqL₁)
      exact ⟨L₁, line p q, hL₁, ⟨p, q, hpq, rfl⟩, fun h => hpL₁ (h ▸ refl_left p q),
        hAll L₁ hL₁, hAll _ ⟨p, q, hpq, rfl⟩⟩
    tfae_have 1 → 2 := fun _ => hTh
    tfae_have 2 → 3 := fun _ => hAll
    tfae_have 3 → 4 := fun _ => hTwo
    tfae_have 4 → 1 := fun _ => hM
    tfae_finish

end MoufangProjectivePlanes

end Liner
