import LeanGeom.Liner.DotAffine.Invertible

/-!
# Dot Loops of Boolean Affine Spaces (Chapter 38, §38.5)

Formalization of §38.5 of *Liner Geometry*:
- Definition 38.5.1 (`IsInvolutiveElem`)
- Theorem 38.5.2 (`isBoolean_iff_forall_ternar_no_involutive_dot`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Definition 38.5.1: An element `x` of a unital magma `(M, op, e)` is *involutive*
if `op x x = e` and `x ≠ e`. -/
def IsInvolutiveElem {M : Type u} (op : M → M → M) (e x : M) : Prop :=
  op x x = e ∧ x ≠ e

private lemma mem_flat_of_isParallel_line_bool {F : Set X} (hF : IsFlat F)
    {p q r s : X} (hpar : IsParallel (line p q) (line r s))
    (hr : r ∈ F) (hs : s ∈ F) (hp : p ∈ F) : q ∈ F := by
  have hsub := hpar.1 p (pair_subset_line p q (Or.inl rfl))
  have hq : q ∈ flatHull (insert p (line r s)) :=
    hsub (pair_subset_line p q (Or.inr rfl))
  exact flatHull_minimal hF (Set.insert_subset hp (hF r hr s hs)) hq

/-- Theorem 38.5.2: An affine space `X` is Boolean if and only if for every ternar of `X`,
its dot loop `(R*, ·)` has no involutive elements. -/
theorem isBoolean_iff_forall_ternar_no_involutive_dot (hAffSp : IsAffineSpace X) :
    IsBoolean X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P)
      (a : B.diagUnits (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)),
      ¬ IsInvolutiveElem (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))
        (B.eDiagUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) a := by
  constructor
  · intro hBool P hP B a ⟨haa, hae⟩
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let pt : B.diag hAP × B.diag hAP → P := (B.coordChart hAP).symm
    let e : B.diag hAP := B.eDiag hAP
    let b : P := pt (a.1, e)
    let d : P := pt (e, a.1)
    have ha_ne_e : a.1 ≠ e := fun h => hae (Subtype.ext h)
    have hab : a.1.1 ≠ b := fun h => ha_ne_e (by
      have h1 := congrArg (B.coordY hAP) h
      have h2 : B.coordY hAP a.1.1 = a.1 := congrArg Prod.snd (B.coordChart_diag hAP a.1)
      have h3 : B.coordY hAP b = e := congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply _)
      exact h2.symm.trans (h1.trans h3))
    have hed : e.1 ≠ d := fun h => ha_ne_e.symm (by
      have h1 := congrArg (B.coordY hAP) h
      have h2 : B.coordY hAP e.1 = e := congrArg Prod.snd (B.coordChart_diag hAP e)
      have h3 : B.coordY hAP d = a.1 := congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply _)
      exact h2.symm.trans (h1.trans h3))
    have hbe : b ≠ e.1 := fun h => ha_ne_e (by
      have h1 := congrArg (B.coordX hAP) h
      have h2 : B.coordX hAP b = a.1 := congrArg Prod.fst ((B.coordChart hAP).apply_symm_apply _)
      have h3 : B.coordX hAP e.1 = e := congrArg Prod.fst (B.coordChart_diag hAP e)
      exact h2.symm.trans (h1.trans h3))
    have had : a.1.1 ≠ d := fun h => ha_ne_e (by
      have h1 := congrArg (B.coordX hAP) h
      have h2 : B.coordX hAP a.1.1 = a.1 := congrArg Prod.fst (B.coordChart_diag hAP a.1)
      have h3 : B.coordX hAP d = e := congrArg Prod.fst ((B.coordChart hAP).apply_symm_apply _)
      exact h2.symm.trans (h1.trans h3))
    have hl_ab : line a.1.1 b = B.vertLine hAP a.1.1 :=
      IsLine.line_eq (B.vertLine_spec hAP a.1.1).1 (B.vertLine_spec hAP a.1.1).2.1
        (B.fromCoord_spec hAP (a.1, e)).1 hab
    have hl_ed : line e.1 d = B.vertLine hAP e.1 :=
      IsLine.line_eq (B.vertLine_spec hAP e.1).1 (B.vertLine_spec hAP e.1).2.1
        (B.fromCoord_spec hAP (e, a.1)).1 hed
    have hl_be : line b e.1 = B.horizLine hAP e.1 :=
      IsLine.line_eq (B.horizLine_spec hAP e.1).1 (B.fromCoord_spec hAP (a.1, e)).2
        (B.horizLine_spec hAP e.1).2.1 hbe
    have hl_ad : line a.1.1 d = B.horizLine hAP a.1.1 :=
      IsLine.line_eq (B.horizLine_spec hAP a.1.1).1 (B.horizLine_spec hAP a.1.1).2.1
        (B.fromCoord_spec hAP (e, a.1)).2 had
    have hdisj1 : line a.1.1.1 b.1 ∩ line e.1.1 d.1 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz1, hz2⟩
      have hzP : z ∈ P := hP.1 a.1.1.1 a.1.1.2 b.1 b.2 hz1
      have h1 : (⟨z, hzP⟩ : P) ∈ B.vertLine hAP a.1.1 := hl_ab ▸ hz1
      have h2 : (⟨z, hzP⟩ : P) ∈ B.vertLine hAP e.1 := hl_ed ▸ hz2
      rw [B.vertLine_eq_setOf_fst hAP a.1] at h1
      rw [B.vertLine_eq_setOf_fst hAP e] at h2
      exact ha_ne_e (h1.symm.trans h2)
    have hdisj2 : line b.1 e.1.1 ∩ line a.1.1.1 d.1 = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz1, hz2⟩
      have hzP : z ∈ P := hP.1 b.1 b.2 e.1.1 e.1.2 hz1
      have h1 : (⟨z, hzP⟩ : P) ∈ B.horizLine hAP e.1 := hl_be ▸ hz1
      have h2 : (⟨z, hzP⟩ : P) ∈ B.horizLine hAP a.1.1 := hl_ad ▸ hz2
      rw [B.horizLine_eq_setOf_snd hAP e] at h1
      rw [B.horizLine_eq_setOf_snd hAP a.1] at h2
      exact ha_ne_e (h2.symm.trans h1)
    have hdisj_diag : line a.1.1.1 e.1.1 ∩ line b.1 d.1 = ∅ := hBool _ _ _ _ hdisj1 hdisj2
    have ho_ae : B.o ∈ line a.1.1 e.1 := by
      rw [IsLine.line_eq (B.isLine_diag hAP) a.1.2 e.2 (fun h => ha_ne_e (Subtype.ext h))]
      exact B.o_mem_diag hAP
    have ho_bd : B.o ∈ line b d :=
      (o_mem_line_pt_e_iff hAP B a (B.eDiagUnit hAP) a).mpr ⟨hae, haa⟩
    exact not_mem_of_inter_eq_empty hdisj_diag ho_ae ho_bd
  · intro hNoInv
    have h3rk : IsKRanked X 3 :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1.isKRanked 3
    rw [isBoolean_iff_forall_parallelogram_boolean h3rk]
    intro a b c d hpara
    refine ⟨hpara, ?_⟩
    by_contra hnotpar
    let P : Set X := flatHull ({a, b, c} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hpara.isTriangle_abc⟩
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have haP : a ∈ P := subset_flatHull _ (Or.inl rfl)
    have hbP : b ∈ P := subset_flatHull _ (Or.inr (Or.inl rfl))
    have hcP : c ∈ P := subset_flatHull _ (Or.inr (Or.inr rfl))
    have hdP : d ∈ P := mem_flat_of_isParallel_line_bool hP.1 (isParallel_symm hpara.1) haP hbP hcP
    let aP : P := ⟨a, haP⟩
    let bP : P := ⟨b, hbP⟩
    let cP : P := ⟨c, hcP⟩
    let dP : P := ⟨d, hdP⟩
    have hab : aP ≠ bP := fun h => hpara.isTriangle_abc.ne_ab (congrArg Subtype.val h)
    have hbc : bP ≠ cP := fun h => hpara.isTriangle_abc.ne_bc (congrArg Subtype.val h)
    have hac : aP ≠ cP := fun h => hpara.isTriangle_abc.ne_ac (congrArg Subtype.val h)
    have hcd : cP ≠ dP := fun h => hpara.isTriangle_bcd.ne_bc (congrArg Subtype.val h)
    have had : aP ≠ dP := fun h => hpara.isTriangle_abd.ne_ac (congrArg Subtype.val h)
    have hbd : bP ≠ dP := fun h => hpara.isTriangle_abd.ne_bc (congrArg Subtype.val h)
    have hpar_ab_cd : IsParallel (line aP bP) (line cP dP) :=
      (isParallel_subliner_iff hP.1 _ _ _ _).mpr hpara.1
    have hpar_bc_ad : IsParallel (line bP cP) (line aP dP) :=
      (isParallel_subliner_iff hP.1 _ _ _ _).mpr hpara.2.2.1
    have hnotparP : ¬ IsParallel (line aP cP) (line bP dP) :=
      fun h => hnotpar ((isParallel_subliner_iff hP.1 _ _ _ _).mp h)
    obtain ⟨o, ho_ac, ho_bd⟩ := (hAP.existsUnique_inter_of_not_isParallel
      ⟨aP, cP, hac, rfl⟩ ⟨bP, dP, hbd, rfl⟩ hnotparP).exists
    have hnot_ab_bc : ¬ IsParallel (line aP bP) (line bP cP) := fun h => by
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line aP bP) (isFlat_line bP cP)
        ⟨bP, pair_subset_line aP bP (Or.inr rfl), pair_subset_line bP cP (Or.inl rfl)⟩).mp h
      exact hpara.isTriangle_abc.not_mem_line_ab
        (show cP ∈ line aP bP from heq.symm ▸ pair_subset_line bP cP (Or.inr rfl))
    let H := parallelThrough hAP ⟨bP, cP, hbc, rfl⟩ o
    let V := parallelThrough hAP ⟨aP, bP, hab, rfl⟩ o
    have hH := parallelThrough_spec hAP ⟨bP, cP, hbc, rfl⟩ o
    have hV := parallelThrough_spec hAP ⟨aP, bP, hab, rfl⟩ o
    have hnot_H_cd : ¬ IsParallel H (line cP dP) := fun h =>
      hnot_ab_bc (hAP.isParallel_trans ⟨aP, bP, hab, rfl⟩ ⟨cP, dP, hcd, rfl⟩ ⟨bP, cP, hbc, rfl⟩
        hpar_ab_cd (hAP.isParallel_trans ⟨cP, dP, hcd, rfl⟩ hH.1 ⟨bP, cP, hbc, rfl⟩
          (isParallel_symm h) hH.2.2))
    have hnot_V_bc : ¬ IsParallel V (line bP cP) := fun h =>
      hnot_ab_bc (hAP.isParallel_trans ⟨aP, bP, hab, rfl⟩ hV.1 ⟨bP, cP, hbc, rfl⟩
        (isParallel_symm hV.2.2) h)
    obtain ⟨u, huH, hucd⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel hH.1 ⟨cP, dP, hcd, rfl⟩ hnot_H_cd).exists
    obtain ⟨w, hwV, hwbc⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel hV.1 ⟨bP, cP, hbc, rfl⟩ hnot_V_bc).exists
    have hoc : o ≠ cP := fun h =>
      hpara.isTriangle_bcd.not_mem_line_ac (show cP ∈ line bP dP from h ▸ ho_bd)
    have hoa : o ≠ aP := fun h =>
      hpara.isTriangle_abd.not_mem_line_bc (show aP ∈ line bP dP from h ▸ ho_bd)
    have hou : o ≠ u := by
      rintro rfl
      have hnot_ac_cd : ¬ IsParallel (line aP cP) (line cP dP) := fun h => by
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line aP cP) (isFlat_line cP dP)
          ⟨cP, pair_subset_line aP cP (Or.inr rfl), pair_subset_line cP dP (Or.inl rfl)⟩).mp h
        exact hpara.isTriangle_acd.not_mem_line_ab
          (show dP ∈ line aP cP from heq.symm ▸ pair_subset_line cP dP (Or.inr rfl))
      exact hoc ((hAP.existsUnique_inter_of_not_isParallel ⟨aP, cP, hac, rfl⟩ ⟨cP, dP, hcd, rfl⟩
        hnot_ac_cd).unique ⟨ho_ac, hucd⟩
        ⟨pair_subset_line aP cP (Or.inr rfl), pair_subset_line cP dP (Or.inl rfl)⟩)
    have how : o ≠ w := by
      rintro rfl
      have hnot_ac_bc : ¬ IsParallel (line aP cP) (line bP cP) := fun h => by
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line aP cP) (isFlat_line bP cP)
          ⟨cP, pair_subset_line aP cP (Or.inr rfl), pair_subset_line bP cP (Or.inr rfl)⟩).mp h
        exact hpara.isTriangle_abc.not_mem_line_ac
          (show bP ∈ line aP cP from heq.symm ▸ pair_subset_line bP cP (Or.inl rfl))
      exact hoc ((hAP.existsUnique_inter_of_not_isParallel ⟨aP, cP, hac, rfl⟩ ⟨bP, cP, hbc, rfl⟩
        hnot_ac_bc).unique ⟨ho_ac, hwbc⟩
        ⟨pair_subset_line aP cP (Or.inr rfl), pair_subset_line bP cP (Or.inr rfl)⟩)
    have hline_ou : line o u = H := IsLine.line_eq hH.1 hH.2.1 huH hou
    have hline_ow : line o w = V := IsLine.line_eq hV.1 hV.2.1 hwV how
    have hw_not_ou : w ∉ line o u := fun hw => by
      rw [hline_ou] at hw
      have heq := IsLine.line_eq hH.1 hH.2.1 hw how
      rw [hline_ow] at heq
      exact hnot_V_bc (heq ▸ hH.2.2)
    have htri : IsTriangle u o w := by
      have hPl : IsPlane (flatHull ({u, o, w} : Set P)) := by
        have : ({u, o, w} : Set P) = insert w {o, u} := by ext z; simp [or_comm, or_left_comm]
        rw [this, ← flatHull_insert_flatHull, flatHull_pair]
        exact isPlane_flatHull_insert ⟨o, u, hou, rfl⟩ hw_not_ou
      simpa [IsTriangle, rank_flatHull] using hPl.2
    let B : AffineBase P := ⟨u, o, w, htri⟩
    have huc : u ≠ cP := by
      rintro rfl
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hH.1) (isFlat_line bP cP)
        ⟨cP, huH, pair_subset_line bP cP (Or.inr rfl)⟩).mp hH.2.2
      have ho_bc : o ∈ line bP cP := heq ▸ hH.2.1
      have hnot_ac_bc : ¬ IsParallel (line aP cP) (line bP cP) := fun h => by
        have heq' := (isParallel_iff_eq_of_inter_nonempty (isFlat_line aP cP) (isFlat_line bP cP)
          ⟨cP, pair_subset_line aP cP (Or.inr rfl), pair_subset_line bP cP (Or.inr rfl)⟩).mp h
        exact hpara.isTriangle_abc.not_mem_line_ac
          (show bP ∈ line aP cP from heq'.symm ▸ pair_subset_line bP cP (Or.inl rfl))
      exact hoc ((hAP.existsUnique_inter_of_not_isParallel ⟨aP, cP, hac, rfl⟩ ⟨bP, cP, hbc, rfl⟩
        hnot_ac_bc).unique ⟨ho_ac, ho_bc⟩
        ⟨pair_subset_line aP cP (Or.inr rfl), pair_subset_line bP cP (Or.inr rfl)⟩)
    have hwc : w ≠ cP := by
      rintro rfl
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hV.1) (isFlat_line cP dP)
        ⟨cP, hwV, pair_subset_line cP dP (Or.inl rfl)⟩).mp
        (hAP.isParallel_trans hV.1 ⟨aP, bP, hab, rfl⟩ ⟨cP, dP, hcd, rfl⟩ hV.2.2 hpar_ab_cd)
      have ho_cd : o ∈ line cP dP := heq ▸ hV.2.1
      have hnot_ac_cd : ¬ IsParallel (line aP cP) (line cP dP) := fun h => by
        have heq' := (isParallel_iff_eq_of_inter_nonempty (isFlat_line aP cP) (isFlat_line cP dP)
          ⟨cP, pair_subset_line aP cP (Or.inr rfl), pair_subset_line cP dP (Or.inl rfl)⟩).mp h
        exact hpara.isTriangle_acd.not_mem_line_ab
          (show dP ∈ line aP cP from heq'.symm ▸ pair_subset_line cP dP (Or.inr rfl))
      exact hoc ((hAP.existsUnique_inter_of_not_isParallel ⟨aP, cP, hac, rfl⟩ ⟨cP, dP, hcd, rfl⟩
        hnot_ac_cd).unique ⟨ho_ac, ho_cd⟩
        ⟨pair_subset_line aP cP (Or.inr rfl), pair_subset_line cP dP (Or.inl rfl)⟩)
    have hpara_c : IsParallelogram B.u B.o B.w cP := by
      have hl_uc : line u cP = line cP dP :=
        IsLine.line_eq ⟨cP, dP, hcd, rfl⟩ hucd (pair_subset_line cP dP (Or.inl rfl)) huc
      have hl_wc : line w cP = line bP cP :=
        IsLine.line_eq ⟨bP, cP, hbc, rfl⟩ hwbc (pair_subset_line bP cP (Or.inr rfl)) hwc
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [line_comm u o, hline_ou, hl_wc]; exact hH.2.2
      · intro heq; rw [line_comm u o, hline_ou, hl_wc] at heq
        exact huc ((hAP.existsUnique_inter_of_not_isParallel hH.1 ⟨cP, dP, hcd, rfl⟩
          hnot_H_cd).unique ⟨huH, hucd⟩
          ⟨show cP ∈ H from heq.symm ▸ pair_subset_line bP cP (Or.inr rfl),
            pair_subset_line cP dP (Or.inl rfl)⟩)
      · rw [hline_ow, hl_uc]
        exact hAP.isParallel_trans hV.1 ⟨aP, bP, hab, rfl⟩ ⟨cP, dP, hcd, rfl⟩ hV.2.2 hpar_ab_cd
      · intro heq; rw [hline_ow, hl_uc] at heq
        exact hwc ((hAP.existsUnique_inter_of_not_isParallel hV.1 ⟨bP, cP, hbc, rfl⟩
          hnot_V_bc).unique ⟨hwV, hwbc⟩
          ⟨show cP ∈ V from heq.symm ▸ pair_subset_line cP dP (Or.inl rfl),
            pair_subset_line bP cP (Or.inr rfl)⟩)
    have hdiunit : B.diunit hAP = cP :=
      ((B.existsUnique_diunit hAP).unique hpara_c (B.isParallelogram_diunit hAP)).symm
    have hdiag_eq : B.diag hAP = line aP cP := by
      change line o (B.diunit hAP) = line aP cP
      rw [hdiunit]
      exact line_eq_of_mem ho_ac (pair_subset_line aP cP (Or.inr rfl)) hoc
    let aD : B.diag hAP := ⟨aP, hdiag_eq.symm ▸ pair_subset_line aP cP (Or.inl rfl)⟩
    let aU : B.diagUnits hAP := ⟨aD, fun h => hoa (congrArg Subtype.val h).symm⟩
    have haU_ne_e : aU ≠ B.eDiagUnit hAP := fun h =>
      hac ((congrArg Subtype.val (congrArg Subtype.val h)).trans hdiunit)
    have hV_a : B.vertLine hAP aP = line aP bP :=
      (parallelThrough_unique hAP B.isLine_vertAxis ⟨aP, bP, hab, rfl⟩
        (pair_subset_line aP bP (Or.inl rfl))
        (by change IsParallel (line aP bP) (line o w); rw [hline_ow]
            exact isParallel_symm hV.2.2)).symm
    have hV_c : B.vertLine hAP cP = line cP dP :=
      (parallelThrough_unique hAP B.isLine_vertAxis ⟨cP, dP, hcd, rfl⟩
        (pair_subset_line cP dP (Or.inl rfl))
        (by change IsParallel (line cP dP) (line o w); rw [hline_ow]
            exact hAP.isParallel_trans ⟨cP, dP, hcd, rfl⟩ ⟨aP, bP, hab, rfl⟩ hV.1
              (isParallel_symm hpar_ab_cd) (isParallel_symm hV.2.2))).symm
    have hH_a : B.horizLine hAP aP = line aP dP :=
      (parallelThrough_unique hAP B.isLine_horizAxis ⟨aP, dP, had, rfl⟩
        (pair_subset_line aP dP (Or.inl rfl))
        (by change IsParallel (line aP dP) (line o u); rw [hline_ou]
            exact hAP.isParallel_trans ⟨aP, dP, had, rfl⟩ ⟨bP, cP, hbc, rfl⟩ hH.1
              (isParallel_symm hpar_bc_ad) (isParallel_symm hH.2.2))).symm
    have hH_c : B.horizLine hAP cP = line bP cP :=
      (parallelThrough_unique hAP B.isLine_horizAxis ⟨bP, cP, hbc, rfl⟩
        (pair_subset_line bP cP (Or.inr rfl))
        (by change IsParallel (line bP cP) (line o u); rw [hline_ou]
            exact isParallel_symm hH.2.2)).symm
    have hb_pt : (B.coordChart hAP).symm (aU.1, B.eDiag hAP) = bP := by
      apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
      · exact ((B.coordX_eq_iff hAP bP aD).mpr (by
          rw [B.vertLine_eq_of_mem hAP (hV_a.symm ▸ pair_subset_line aP bP (Or.inr rfl))]
          exact (B.vertLine_spec hAP aP).2.1)).symm
      · exact ((B.coordY_eq_iff hAP bP (B.eDiag hAP)).mpr (by
          rw [B.horizLine_eq_of_mem hAP (hH_c.symm ▸ pair_subset_line bP cP (Or.inl rfl))]
          change B.diunit hAP ∈ B.horizLine hAP cP; rw [hdiunit]
          exact (B.horizLine_spec hAP cP).2.1)).symm
    have hd_pt : (B.coordChart hAP).symm (B.eDiag hAP, aU.1) = dP := by
      apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
      · exact ((B.coordX_eq_iff hAP dP (B.eDiag hAP)).mpr (by
          rw [B.vertLine_eq_of_mem hAP (hV_c.symm ▸ pair_subset_line cP dP (Or.inr rfl))]
          change B.diunit hAP ∈ B.vertLine hAP cP; rw [hdiunit]
          exact (B.vertLine_spec hAP cP).2.1)).symm
      · exact ((B.coordY_eq_iff hAP dP aD).mpr (by
          rw [B.horizLine_eq_of_mem hAP (hH_a.symm ▸ pair_subset_line aP dP (Or.inr rfl))]
          exact (B.horizLine_spec hAP aP).2.1)).symm
    have hmul : B.dotUnit hAP aU aU = B.eDiagUnit hAP :=
      ((o_mem_line_pt_e_iff hAP B aU (B.eDiagUnit hAP) aU).mp (by
        change B.o ∈ line ((B.coordChart hAP).symm (aU.1, B.eDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, aU.1))
        rw [hb_pt, hd_pt]; exact ho_bd)).2
    exact hNoInv P hP B aU ⟨hmul, haU_ne_e⟩

end Liner
