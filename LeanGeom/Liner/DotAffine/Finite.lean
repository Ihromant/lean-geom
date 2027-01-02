import LeanGeom.Liner.DotAffine.Commutative
import LeanGeom.Liner.PulsAffine.Prime
import LeanGeom.Liner.BruckRyser
import LeanGeom.Liner.Completion

/-!
# Affine Spaces of Finite Order (Chapter 38, §38.6)

Formalization of §38.6 of *Liner Geometry*:
- Theorem 38.6.1 (`finite_affineSpace_dot_tfae`, `prime_affineSpace_dot_tfae`)
- Corollary 38.6.2 (`isPappian_and_isDesarguesian_of_order_le_six`)
- Corollary 38.6.3 (`isPappian_and_isDesarguesian_projective_of_order_le_six`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Theorem 38.6.1 (Part 1): For an affine space `X` of finite order, the seven conditions
(commutative-dot, associative-dot, inversive-dot, Pappian, Desarguesian, dilation, shear)
are equivalent. -/
theorem finite_affineSpace_dot_tfae (hAffSp : IsAffineSpace X) (hFin : LineFinite X) :
    List.TFAE [
      IsCommutativeDot X,
      IsAssociativeDot X,
      IsInversiveDot X,
      IsPappian X,
      IsDesarguesian X,
      IsDilationLiner X,
      IsShearLiner X
    ] := by
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hAffSp.three_le_rank
  have h14 : IsCommutativeDot X → IsPappian X := ((commutativeDot_tfae hAffSp hrk).out 1 2).mp
  have h41 : IsPappian X → IsCommutativeDot X := ((commutativeDot_tfae hAffSp hrk).out 2 1).mp
  have h45 : IsPappian X → IsDesarguesian X := fun hPap =>
    isDesarguesian_of_isAffine_hasAffinePappus hAffSp.isAffine (hasAffinePappus_of_isPappian hPap)
  have h52 : IsDesarguesian X → IsAssociativeDot X :=
    ((associativeDot_tfae hAffSp hrk).out 2 1).mp
  have h25 : IsAssociativeDot X → IsDesarguesian X :=
    ((associativeDot_tfae hAffSp hrk).out 1 2).mp
  have h56 : IsDesarguesian X → IsDilationLiner X :=
    ((associativeDot_tfae hAffSp hrk).out 2 3).mp
  have h65 : IsDilationLiner X → IsDesarguesian X :=
    ((associativeDot_tfae hAffSp hrk).out 3 2).mp
  have h53 : IsDesarguesian X → IsInversiveDot X := by
    intro hDes
    obtain ⟨P, hP, B, hLin, hDist, hAssoc⟩ := ((associativeDot_tfae hAffSp hrk).out 2 6).mp hDes
    refine ((inversiveDot_tfae hAffSp hrk).out 6 1).mp ?_
    exact ⟨P, hP, B, hLin, hDist, hAssoc.1, hAssoc.2.isAltOp⟩
  have h37 : IsInversiveDot X → IsShearLiner X := ((inversiveDot_tfae hAffSp hrk).out 1 4).mp
  have h73 : IsShearLiner X → IsInversiveDot X := ((inversiveDot_tfae hAffSp hrk).out 4 1).mp
  have h71 : IsShearLiner X → IsCommutativeDot X := by
    intro hShear
    obtain ⟨P, hP, B, hLin, hDist, hAssocPlus, hAltDot⟩ :=
      ((inversiveDot_tfae hAffSp hrk).out 4 6).mp hShear
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let bl := (B.toTernar hAP).toBiloop
    let nr := bl.toNARing hDist hAssocPlus
    have hDiagFin : (B.diag hAP).Finite := by
      have hImgLine : IsLine (Subtype.val '' (B.diag hAP) : Set X) := by
        obtain ⟨p, q, hpq, heq⟩ := B.isLine_diag hAP
        refine ⟨p.1, q.1, fun h => hpq (Subtype.ext h), ?_⟩
        rw [heq, val_image_line_of_isFlat hP.1]
      exact (hFin _ hImgLine).of_finite_image (Subtype.val_injective.injOn)
    have : Finite (B.diag hAP) := hDiagFin.to_subtype
    obtain ⟨hAssocDot, hCommDot⟩ :=
      NARing.IsAlt.isAssoc_and_isComm_of_finite_isDivision (A := nr) hAltDot
        (bl.toNARing_isDivision hDist hAssocPlus)
    have hCommPlus : (B.toTernar hAP).IsCommPlus := nr.add_comm
    refine ((commutativeDot_tfae hAffSp hrk).out 5 1).mp ?_
    exact ⟨P, hP, B, hLin, hDist, ⟨hAssocPlus, hAssocDot⟩, ⟨hCommPlus, hCommDot⟩⟩
  tfae_have 1 → 4 := h14
  tfae_have 4 → 1 := h41
  tfae_have 4 → 5 := h45
  tfae_have 5 → 2 := h52
  tfae_have 2 → 5 := h25
  tfae_have 5 → 6 := h56
  tfae_have 6 → 5 := h65
  tfae_have 5 → 3 := h53
  tfae_have 3 → 7 := h37
  tfae_have 7 → 3 := h73
  tfae_have 7 → 1 := h71
  tfae_finish

/-- Theorem 38.6.1 (Part 2): For an affine space `X` of prime order, conditions (1)–(7)
are also equivalent to conditions (8)–(17). -/
theorem prime_affineSpace_dot_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) :
    List.TFAE [
      IsCommutativeDot X,
      IsAssociativeDot X,
      IsInversiveDot X,
      IsPappian X,
      IsDesarguesian X,
      IsDilationLiner X,
      IsShearLiner X,
      IsThalesian X,
      IsTranslationLiner X,
      IsDirTranslation X,
      IsCommutativePlus X,
      IsAssociativePlus X,
      IsInversivePlus X,
      IsCommutativePuls X,
      IsAssociativePuls X,
      IsInversivePuls X,
      IsLeftInversivePuls X
    ] := by
  have hFin : LineFinite X := fun S hS =>
    Cardinal.lt_aleph0_iff_set_finite.mp ((h2.mk_line hS).symm ▸ Cardinal.natCast_lt_aleph0)
  have hDot := finite_affineSpace_dot_tfae hAffSp hFin
  have hPuls := prime_affineSpace_puls_tfae hAffSp hp h2
  tfae_have 1 ↔ 4 := hDot.out 1 4
  tfae_have 2 ↔ 4 := hDot.out 2 4
  tfae_have 3 ↔ 4 := hDot.out 3 4
  tfae_have 5 ↔ 4 := hDot.out 5 4
  tfae_have 6 ↔ 4 := hDot.out 6 4
  tfae_have 7 ↔ 4 := hDot.out 7 4
  tfae_have 8 ↔ 4 := hPuls.out 3 1
  tfae_have 9 ↔ 4 := hPuls.out 4 1
  tfae_have 10 ↔ 4 := hPuls.out 5 1
  tfae_have 11 ↔ 4 := hPuls.out 6 1
  tfae_have 12 ↔ 4 := hPuls.out 7 1
  tfae_have 13 ↔ 4 := hPuls.out 8 1
  tfae_have 14 ↔ 4 := hPuls.out 9 1
  tfae_have 15 ↔ 4 := hPuls.out 10 1
  tfae_have 16 ↔ 4 := hPuls.out 11 1
  tfae_have 17 ↔ 4 := hPuls.out 12 1
  tfae_finish

private lemma isCommOp_of_isLoop_card_le_four {G : Type u} [Fintype G]
    {op : G → G → G} {e : G} (hLoop : IsLoop op e) (hcard : Fintype.card G ≤ 4) :
    IsCommOp op := by
  intro a b
  by_cases hae : a = e
  · rw [hae, (hLoop.1 b).1, (hLoop.1 b).2]
  by_cases hbe : b = e
  · rw [hbe, (hLoop.1 a).2, (hLoop.1 a).1]
  by_cases hab : a = b
  · rw [hab]
  have hop_ne_a : op a b ≠ a := fun h => hbe ((hLoop.2.2 a a).unique h (hLoop.1 a).2)
  have hop_ne_b : op a b ≠ b := fun h => hae ((hLoop.2.1 b b).unique h (hLoop.1 b).1)
  have hba_ne_a : op b a ≠ a := fun h => hbe ((hLoop.2.1 a a).unique h (hLoop.1 a).1)
  have hba_ne_b : op b a ≠ b := fun h => hae ((hLoop.2.2 b b).unique h (hLoop.1 b).2)
  by_contra hne
  classical
  have hstep : ∀ (x y : G), x ≠ e → y ≠ e → x ≠ y → op x y = e → op y x ≠ e → False := by
    intro x y hxe hye hxy hxye hyxe
    let c := op y x
    have hcx : c ≠ x := fun h => hye ((hLoop.2.1 x x).unique h (hLoop.1 x).1)
    have hcy : c ≠ y := fun h => hxe ((hLoop.2.2 y y).unique h (hLoop.1 y).2)
    have hS : ({e, x, y, c} : Finset G) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : ({e, x, y, c} : Finset G).card ≤ Fintype.card G :=
        Finset.card_le_univ _
      have hce : c ≠ e := hyxe
      have hge : ({e, x, y, c} : Finset G).card = 4 := by
        simp [hxe.symm, hye.symm, hxy, hce.symm, hcx.symm,
          hcy.symm]
      omega
    have hmem : ∀ z : G, z = e ∨ z = x ∨ z = y ∨ z = c := fun z => by
      have : z ∈ ({e, x, y, c} : Finset G) := hS.symm ▸ Finset.mem_univ z
      simpa using this
    have hxc : op x c = y := by
      rcases hmem (op x c) with h | h | h | h
      · exact False.elim (hcy ((hLoop.2.2 x e).unique h hxye))
      · exact False.elim (hyxe ((hLoop.2.2 x x).unique h (hLoop.1 x).2))
      · exact h
      · exact False.elim (hxe ((hLoop.2.1 c c).unique h (hLoop.1 c).1))
    have hxx : op x x = c := by
      rcases hmem (op x x) with h | h | h | h
      · exact False.elim (hxy ((hLoop.2.2 x e).unique h hxye))
      · exact False.elim (hxe ((hLoop.2.2 x x).unique h (hLoop.1 x).2))
      · exact False.elim (hcx.symm ((hLoop.2.2 x y).unique h hxc))
      · exact h
    exact hxy ((hLoop.2.1 x c).unique hxx rfl)
  by_cases h1 : op a b = e
  · exact hstep a b hae hbe hab h1 (fun h => hne (h1.trans h.symm))
  · by_cases h2 : op b a = e
    · exact hstep b a hbe hae (Ne.symm hab) h2 h1
    · have hS : ({e, a, b, op a b} : Finset G) = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : ({e, a, b, op a b} : Finset G).card ≤ Fintype.card G :=
          Finset.card_le_univ _
        have hge : ({e, a, b, op a b} : Finset G).card = 4 := by
          simp [(Ne.symm hae), (Ne.symm hbe), hab, (Ne.symm h1), hop_ne_a.symm,
            hop_ne_b.symm]
        omega
      have hmem : op b a ∈ ({e, a, b, op a b} : Finset G) := hS.symm ▸ Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · exact h2 h
      · exact hba_ne_a h
      · exact hba_ne_b h
      · exact hne h.symm

open scoped Cardinal in
/-- Corollary 38.6.2: Every affine space `X` of order `n ≤ 6` is Pappian and Desarguesian. -/
theorem isPappian_and_isDesarguesian_of_order_le_six (hAffSp : IsAffineSpace X) {n : ℕ}
    (h2 : IsKBalancedWith X 2 (n : Cardinal.{u})) (hn : n ≤ 6) :
    IsPappian X ∧ IsDesarguesian X := by
  have hne6 : n ≠ 6 := fun h =>
    no_plane_of_order_six.2 ⟨hAffSp.isAffine, hAffSp.three_le_rank, by subst h; simpa using h2⟩
  have hn5 : n ≤ 5 := by omega
  have hPap : IsPappian X := by
    refine ((commutativeDot_tfae hAffSp hAffSp.three_le_rank).out 3 2).mp ?_
    intro P hP B x y
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have h0 := (B.toTernar hAP).operations_properties.2.2.1.2.1
    by_cases hx : x = B.oDiag hAP
    · subst hx
      change (B.toTernar hAP).dot (B.toTernar hAP).zero y =
        (B.toTernar hAP).dot y (B.toTernar hAP).zero
      rw [(h0 y).2, (h0 y).1]
    by_cases hy : y = B.oDiag hAP
    · subst hy
      change (B.toTernar hAP).dot x (B.toTernar hAP).zero =
        (B.toTernar hAP).dot (B.toTernar hAP).zero x
      rw [(h0 x).1, (h0 x).2]
    have hDiagMk : #(B.diag hAP) = (n : Cardinal.{u}) := (h2.subliner_two hP.1).mk_line
      (B.isLine_diag hAP)
    have hDiagFin : (B.diag hAP).Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (hDiagMk.symm ▸ Cardinal.natCast_lt_aleph0)
    have : Fintype (B.diag hAP) := hDiagFin.fintype
    classical
    have : Fintype (B.diagUnits hAP) := Subtype.fintype _
    have hcard_diag : Fintype.card (B.diag hAP) = n := by
      have := Cardinal.mk_fintype (B.diag hAP)
      rw [hDiagMk] at this
      exact_mod_cast this.symm
    have hcard_units : Fintype.card (B.diagUnits hAP) ≤ 4 := by
      have h1 : Fintype.card (B.diagUnits hAP) = Fintype.card (B.diag hAP) - 1 := by
        have := Fintype.card_subtype_compl (fun z : B.diag hAP => z = B.oDiag hAP)
        simp only [Fintype.card_unique] at this
        exact this
      omega
    exact congrArg Subtype.val
      (isCommOp_of_isLoop_card_le_four (B.dotUnit_isLoop hAP) hcard_units ⟨x, hx⟩ ⟨y, hy⟩)
  exact ⟨hPap,
    isDesarguesian_of_isAffine_hasAffinePappus hAffSp.isAffine (hasAffinePappus_of_isPappian hPap)⟩

open scoped Cardinal in
/-- Corollary 38.6.3: Every projective space `Y` of order `n ≤ 6` is Pappian and Desarguesian. -/
theorem isPappian_and_isDesarguesian_projective_of_order_le_six {Y : Type u} [Liner Y] {n : ℕ}
    (hOrd : HasProjectiveOrder Y n) (hn : n ≤ 6) :
    IsPappian Y ∧ IsDesarguesian Y := by
  have hProj : IsProjective Y := hOrd.1
  have h2Y : IsKBalancedWith Y 2 ((n + 1 : ℕ) : Cardinal.{u}) := hOrd.2
  have hPapY : IsPappian Y := by
    refine ((isPappian_projective_tfae hProj).out 3 1).mp ?_
    intro H hH
    let X : Set Y := Set.univ \ H
    have hLineMk : ∀ L : Set X, IsLine L → #L = (n : Cardinal.{u}) := by
      intro L hL
      let L_Y : Set Y := flatHull (Subtype.val '' L : Set Y)
      obtain ⟨hL_Y, hL_pre⟩ := ambient_line_of_subliner_line hL
      obtain ⟨h, hhL, hhH⟩ := line_inter_hyperplane_nonempty hProj hL_Y hH
      have hsub : L_Y ∩ H = {h} := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzL, hzH⟩
          by_contra hne
          have hLY_sub : L_Y ⊆ H := by
            dsimp only [L_Y]
            rw [← IsLine.line_eq hL_Y hzL hhL hne]
            exact hH.1 z hzH h hhH
          obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
          have ha_in : a.1 ∈ L_Y := subset_flatHull _ ⟨a, haL, rfl⟩
          exact a.2.2 (hLY_sub ha_in)
        · rintro rfl; exact ⟨hhL, hhH⟩
      have heq_img : Subtype.val '' L = L_Y \ {h} := by
        rw [← hL_pre]
        ext z; simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨z', hz'⟩, hz'L, rfl⟩
          exact ⟨hz'L, fun hzh => hz'.2 ((show z' = h from hzh) ▸ hhH)⟩
        · rintro ⟨hzL, hzh⟩
          have hzH : z ∉ H := fun hz' => hzh (Set.mem_singleton_iff.mp (hsub ▸ ⟨hzL, hz'⟩))
          exact ⟨⟨z, ⟨trivial, hzH⟩⟩, hzL, rfl⟩
      have hmk1 : #L = #(L_Y \ {h} : Set Y) := by
        rw [← heq_img, Cardinal.mk_image_eq Subtype.val_injective]
      rw [hmk1, mk_sdiff_singleton_eq_sub_one hhL, h2Y.mk_line hL_Y, cardSubOne_nat]
      simp
    by_cases hn3 : n ≤ 3
    · intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc _ _ _ _ _ _
      obtain ⟨hL, _, o, ⟨hoL, hoL'⟩, _⟩ := hconc
      have hao : a ≠ o := fun h => ha.2 (h ▸ hoL')
      have hbo : b ≠ o := fun h => hb.2 (h ▸ hoL')
      have hco : c ≠ o := fun h => hc.2 (h ▸ hoL')
      have h4 : (4 : Cardinal.{u}) ≤ #L := by
        have hsub : ({a, b, c, o} : Set X) ⊆ L := by
          rintro z (rfl | rfl | rfl | rfl)
          · exact ha.1
          · exact hb.1
          · exact hc.1
          · exact hoL
        have hmk4 : #({a, b, c, o} : Set X) = 4 :=
          mk_quad_eq_four hab hac hao hbc hbo hco
        exact hmk4 ▸ Cardinal.mk_le_mk_of_subset hsub
      rw [hLineMk L hL] at h4
      have : 4 ≤ n := by exact_mod_cast h4
      omega
    · have hn4 : 4 ≤ n := by omega
      have h2X : IsKBalancedWith X 2 (n : Cardinal.{u}) :=
        (isKBalancedWith_two_iff _).mpr hLineMk
      have h3X : IsLong X 3 := fun L hL => by
        rw [hLineMk L hL]; exact_mod_cast (by omega : 3 ≤ n)
      obtain ⟨hAffX, hRegX⟩ := isAffine_and_isRegular_sdiff_of_isHyperplane hProj hH
      by_cases hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
      · have hAffSpX : IsAffineSpace X := ⟨h3X, hAffX, hRegX, hrk3⟩
        exact (isPappian_and_isDesarguesian_of_order_le_six hAffSpX h2X hn).1
      · intro L L' hconc
        exfalso
        have hP := hconc.isPlane_flatHull_union
        have hle : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
          hP.2 ▸ rank_mono (Set.subset_univ _)
        exact hrk3 hle
  have hDesY : IsDesarguesian Y := by
    refine isDesarguesian_of_isPappian_isProaffine_isRegular hPapY
      (isProaffine_of_isProjective hProj)
      (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProj)) ?_
    intro P hP hP10
    have h3Y := (isProjective_iff_isKBalancedWith_three_of_isKBalancedWith_two h2Y).mp hProj
    have hmk := h3Y P hP.1 hP.2
    rw [hP10] at hmk
    have hnat : (n + 1) ^ 2 - (n + 1) + 1 = 10 := by exact_mod_cast hmk.symm
    interval_cases n <;> omega
  exact ⟨hPapY, hDesY⟩

end Liner
