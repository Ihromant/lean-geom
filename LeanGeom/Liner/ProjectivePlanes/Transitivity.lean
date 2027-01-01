import LeanGeom.Liner.ProjectivePlanes.PointLineTransitivity
import LeanGeom.Liner.ProjectivePlanes.ProjectiveBase
import LeanGeom.Liner.BasedPlanes

/-!
# Inheritance of Point-Line Transitivity (Chapter 34, §34.5, Part 2)

Formalizes Theorem 34.5.10 (with Claims 34.5.11–34.5.13), Corollary 34.5.14,
Definition 34.5.15 (`(p, q]`-transitivity and `[Λ, L)`-transitivity), Theorem 34.5.16,
Corollary 34.5.17, and Theorem 34.5.18.
-/

namespace Liner

open scoped Cardinal

universe u

section Inheritance

variable {P : Type u} [Liner P]

/-- Theorem 34.5.10: If `P` is `(p, L)`-transitive and `(q, L)`-transitive, then `P` is
`(c, L)`-transitive for every `c ∈ line p q`. -/
theorem IsPointLineTransitive.of_mem_line (hPP : IsProjectivePlane P) {p q c : P} {L : Set P}
    (hL : IsLine L) (hp : IsPointLineTransitive P p L) (hq : IsPointLineTransitive P q L)
    (hc : c ∈ line p q) : IsPointLineTransitive P c L := by
  by_cases hcp : c = p
  · rwa [hcp]
  by_cases hcq : c = q
  · rwa [hcq]
  have hpq : p ≠ q := fun h => hcq (by rw [h, line_self] at hc; exact hc)
  by_cases hcL : c ∈ L
  · by_cases h4 : IsLong P 4
    · -- Claim 34.5.11
      have hclaim11 : ∀ x y : P, x ∉ L → x ∉ line p q → y ∈ line x c → y ≠ x → y ≠ c → y ∉ L →
          (∃ z : P, z ∈ line p x ∩ line q y ∧ z ∉ L) →
          ∃ A ∈ autCentralAxial P c L, A x = y := by
        intro x y hxL hxpq hyxc hyx hyc hyL ⟨z, ⟨hzpx, hzqy⟩, hzL⟩
        have hxp : x ≠ p := fun h => hxpq (h ▸ refl_left p q)
        have hypq : y ∉ line p q := fun h => hxpq (by
          have hline : line x c = line p q :=
            (line_eq_of_mem (refl_right x c) hyxc hyc.symm).symm.trans
              (line_eq_of_mem hc h hyc.symm)
          exact hline ▸ refl_left x c)
        have hyq : y ≠ q := fun h => hypq (h ▸ refl_right p q)
        have hzp : z ≠ p := fun h => hypq (by
          have hpqy : p ∈ line q y := h ▸ hzqy
          rw [line_comm]; exact mem_line_right_of_mem hpqy hpq.symm)
        have hzq : z ≠ q := fun h => hxpq (by
          have hqpx : q ∈ line p x := h ▸ hzpx
          exact mem_line_right_of_mem hqpx hpq)
        obtain ⟨Φ, hΦ, hΦx⟩ := hp x z (fun | Or.inl h => hxp h | Or.inr h => hxL h)
          hzpx (fun | Or.inl h => hzp h | Or.inr h => hzL h)
        obtain ⟨Ψ, hΨ, hΨz⟩ := hq z y (fun | Or.inl h => hzq h | Or.inr h => hzL h)
          (mem_line_right_of_mem hzqy hzq.symm) (fun | Or.inl h => hyq h | Or.inr h => hyL h)
        let A : LinerEquiv P P := Ψ * Φ
        have hAx : A x = y := by change Ψ (Φ x) = y; rw [hΦx, hΨz]
        have hAL : L ⊆ fixSet A := fun w hw => by
          change Ψ (Φ w) = w; rw [hΦ.2 hw, hΨ.2 hw]
        obtain ⟨c', hc'⟩ := (isCentral_iff_isAxial hPP A).mpr ⟨L, hL, hAL⟩
        have hc'_eq : c' = c := by
          have hc'_fix : A c' = c' := hc'.apply_self
          have hc'_xy : c' ∈ line x y := by
            have hy_xc' : y ∈ line x c' := by
              have : A x ∈ A '' line x c' := ⟨x, refl_left x c', rfl⟩
              rw [hc' x, hAx] at this; exact this
            by_cases hxc' : x = c'
            · exact hxc' ▸ refl_left x y
            · exact mem_line_right_of_mem hy_xc' hyx.symm
          have hline_xy : line x y = line x c :=
            line_eq_of_mem (refl_left x c) hyxc hyx.symm
          by_cases hc'_pq : c' ∈ line p q
          · have hne_xy_pq : line x c ≠ line p q := fun h => hxpq (h ▸ refl_left x c)
            exact (hPP.existsUnique_inter ⟨x, c, fun h => hxL (h ▸ hcL), rfl⟩
              ⟨p, q, hpq, rfl⟩ hne_xy_pq).unique
              ⟨hline_xy ▸ hc'_xy, hc'_pq⟩ ⟨refl_right x c, hc⟩
          · have hc'_L : c' ∈ L := by
              have hP_eq : Φ c' = Ψ.symm c' := by
                have : Ψ (Φ c') = c' := hc'_fix
                exact (Ψ.symm_apply_apply (Φ c')).symm.trans (congrArg Ψ.symm this)
              have h1 : Φ c' ∈ line p c' := by
                have : Φ c' ∈ Φ '' line c' p := ⟨c', refl_left c' p, rfl⟩
                rw [hΦ.1 c', line_comm] at this; exact this
              have h2 : Φ c' ∈ line q c' := by
                rw [hP_eq]
                have : (Ψ⁻¹ : LinerEquiv P P) c' ∈ (Ψ⁻¹ : LinerEquiv P P) '' line c' q :=
                  ⟨c', refl_left c' q, rfl⟩
                rw [hΨ.1.inv c', line_comm] at this
                simpa [LinerEquiv.inv_eq_symm] using this
              have hc'p : c' ≠ p := fun h => hc'_pq (h ▸ refl_left p q)
              have hc'q : c' ≠ q := fun h => hc'_pq (h ▸ refl_right p q)
              have hne_pc'_qc' : line p c' ≠ line q c' := fun h => hc'_pq (by
                have hq_pc' : q ∈ line p c' := h ▸ refl_left q c'
                exact mem_line_right_of_mem hq_pc' hpq)
              have hΦc' : Φ c' = c' := (hPP.existsUnique_inter ⟨p, c', hc'p.symm, rfl⟩
                ⟨q, c', hc'q.symm, rfl⟩ hne_pc'_qc').unique ⟨h1, h2⟩
                ⟨refl_right p c', refl_right q c'⟩
              have hΦne : Φ ≠ 1 := fun h => by
                have hxz : x = z := by rw [← hΦx, h]; rfl
                have hxqy : x ∈ line q y := hxz ▸ hzqy
                have hq_xc : q ∈ line x c := by
                  rw [← hline_xy]; exact mem_line_left_of_mem' hxqy hyx.symm
                exact hxpq ((line_eq_of_mem (refl_right x c) hq_xc hcq).symm.trans
                  (line_eq_of_mem hc (refl_right p q) hcq) ▸ refl_left x c)
              have hmem : c' ∈ insert p L :=
                (autCentralAxial_fixSet hPP hL hΦ hΦne) ▸ (show c' ∈ fixSet Φ from hΦc')
              rcases hmem with h | h
              · exact absurd h hc'p
              · exact h
            have hne_xy_L : line x c ≠ L := fun h => hxL (h ▸ refl_left x c)
            exact (hPP.existsUnique_inter ⟨x, c, fun h => hxL (h ▸ hcL), rfl⟩ hL hne_xy_L).unique
              ⟨hline_xy ▸ hc'_xy, hc'_L⟩ ⟨refl_right x c, hcL⟩
        exact ⟨A, ⟨hc'_eq ▸ hc', hAL⟩, hAx⟩
      -- Claim 34.5.12
      have hclaim12 : ∀ x y : P, x ∉ L → x ∉ line p q → y ∈ line x c → y ≠ x → y ≠ c → y ∉ L →
          ∃ A ∈ autCentralAxial P c L, A x = y := by
        intro x y hxL hxpq hyxc hyx hyc hyL
        by_cases h1 : ∃ z : P, z ∈ line p x ∩ line q y ∧ z ∉ L
        · exact hclaim11 x y hxL hxpq hyxc hyx hyc hyL h1
        by_cases h2 : ∃ z : P, z ∈ line p y ∩ line q x ∧ z ∉ L
        · have hypq : y ∉ line p q := fun h => hxpq (by
            have hline : line x c = line p q :=
              (line_eq_of_mem (refl_right x c) hyxc hyc.symm).symm.trans
                (line_eq_of_mem hc h hyc.symm)
            exact hline ▸ refl_left x c)
          have hx_yc : x ∈ line y c := mem_line_left_of_mem' hyxc hyc
          obtain ⟨B, hB, hBy⟩ := hclaim11 y x hyL hypq hx_yc hyx.symm
            (fun h => hxL (h ▸ hcL)) hxL h2
          exact ⟨B⁻¹, (autCentralAxial P c L).inv_mem hB, by
            rw [LinerEquiv.inv_eq_symm, ← hBy]; exact B.symm_apply_apply y⟩
        push Not at h1 h2
        have h4xy : (4 : Cardinal.{u}) ≤ #(line x y) := h4 _ ⟨x, y, hyx.symm, rfl⟩
        have hex_z : ∃ z : P, z ∈ line x y ∧ z ≠ c ∧ z ≠ x ∧ z ≠ y := by
          by_contra hall; push Not at hall
          have hsub : line x y ⊆ ({c, x, y} : Set P) := by
            intro w hw
            by_cases hwc : w = c
            · exact Or.inl hwc
            by_cases hwx : w = x
            · exact Or.inr (Or.inl hwx)
            · exact Or.inr (Or.inr (hall w hw hwc hwx))
          have hle : #(line x y) ≤ #({c, x, y} : Set P) := Cardinal.mk_le_mk_of_subset hsub
          have h3 : #({c, x, y} : Set P) = 3 :=
            mk_triple_eq_three (fun h => hxL (h.symm ▸ hcL)) hyc.symm hyx.symm
          rw [h3] at hle
          exact not_le_of_gt (show (3 : Cardinal.{u}) < 4 by norm_num) (le_trans h4xy hle)
        obtain ⟨z, hzxy, hzc, hzx, hzy⟩ := hex_z
        have hline_xy : line x y = line x c := line_eq_of_mem (refl_left x c) hyxc hyx.symm
        have hzxc : z ∈ line x c := hline_xy ▸ hzxy
        have hzL : z ∉ L := fun h => hzc ((hPP.existsUnique_inter
          ⟨x, c, fun h1 => hxL (h1 ▸ hcL), rfl⟩ hL (fun h1 => hxL (h1 ▸ refl_left x c))).unique
          ⟨hzxc, h⟩ ⟨refl_right x c, hcL⟩)
        have hzpq : z ∉ line p q := fun h => hxpq (by
          have hline : line x c = line p q :=
            (line_eq_of_mem (refl_right x c) hzxc hzc.symm).symm.trans
              (line_eq_of_mem hc h hzc.symm)
          exact hline ▸ refl_left x c)
        have hxp : x ≠ p := fun h => hxpq (h ▸ refl_left p q)
        have hzq : z ≠ q := fun h => hzpq (h ▸ refl_right p q)
        have hyq : y ≠ q := fun h => hxpq (by
          have hline : line x c = line p q :=
            (line_eq_of_mem (refl_right x c) hyxc hyc.symm).symm.trans
              (line_eq_of_mem hc (h ▸ refl_right p q) hyc.symm)
          exact hline ▸ refl_left x c)
        have hzp : z ≠ p := fun h => hzpq (h ▸ refl_left p q)
        have hex_w1 : ∃ w : P, w ∈ line p x ∩ line q z ∧ w ∉ L := by
          have hne : line p x ≠ line q z := fun h => hxpq (by
            have hq_px : q ∈ line p x := h ▸ refl_left q z
            exact mem_line_right_of_mem hq_px hpq)
          obtain ⟨w, hw, -⟩ := hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩
            ⟨q, z, hzq.symm, rfl⟩ hne
          refine ⟨w, hw, fun hwL => ?_⟩
          have hne2 : line p x ≠ line q y := fun h => hxpq (by
            have hq_px : q ∈ line p x := h ▸ refl_left q y
            exact mem_line_right_of_mem hq_px hpq)
          obtain ⟨w', hw', -⟩ := hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩
            ⟨q, y, hyq.symm, rfl⟩ hne2
          have hw'L : w' ∈ L := h1 w' hw'
          have hww' : w = w' := (hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩ hL
            (fun h => hxL (h ▸ refl_right p x))).unique ⟨hw.1, hwL⟩ ⟨hw'.1, hw'L⟩
          have hwq : w ≠ q := fun h => hxpq (mem_line_right_of_mem (h ▸ hw.1) hpq)
          have hline_qz : line q z = line q y :=
            (line_eq_of_mem (refl_left q z) hw.2 hwq.symm).symm.trans
              (line_eq_of_mem (refl_left q y) (hww' ▸ hw'.2) hwq.symm)
          have hq_xy : q ∈ line x c := by
            have hz_qy : z ∈ line q y := hline_qz ▸ refl_right q z
            have h1' : line q y = line z y := (line_eq_of_mem hz_qy (refl_right q y) hzy).symm
            have h2' : line z y = line x c := line_eq_of_mem hzxc hyxc hzy
            rw [← h2', ← h1']; exact refl_left q y
          exact hxpq ((line_eq_of_mem (refl_right x c) hq_xy hcq).symm.trans
            (line_eq_of_mem hc (refl_right p q) hcq) ▸ refl_left x c)
        have hex_w2 : ∃ w : P, w ∈ line p z ∩ line q y ∧ w ∉ L := by
          have hne : line p z ≠ line q y := fun h => hzpq (by
            have hq_pz : q ∈ line p z := h ▸ refl_left q y
            exact mem_line_right_of_mem hq_pz hpq)
          obtain ⟨w, hw, -⟩ := hPP.existsUnique_inter ⟨p, z, hzp.symm, rfl⟩
            ⟨q, y, hyq.symm, rfl⟩ hne
          refine ⟨w, hw, fun hwL => ?_⟩
          have hne2 : line p x ≠ line q y := fun h => hxpq (by
            have hq_px : q ∈ line p x := h ▸ refl_left q y
            exact mem_line_right_of_mem hq_px hpq)
          obtain ⟨w', hw', -⟩ := hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩
            ⟨q, y, hyq.symm, rfl⟩ hne2
          have hw'L : w' ∈ L := h1 w' hw'
          have hww' : w = w' := (hPP.existsUnique_inter ⟨q, y, hyq.symm, rfl⟩ hL
            (fun h => hyL (h ▸ refl_right q y))).unique ⟨hw.2, hwL⟩ ⟨hw'.2, hw'L⟩
          have hwp : w ≠ p := fun h => by
            have hp_qy : p ∈ line q y := h ▸ hw.2
            have hypq : y ∈ line p q := by
              rw [line_comm]; exact mem_line_right_of_mem hp_qy hpq.symm
            exact hxpq ((line_eq_of_mem (refl_right x c) hyxc hyc.symm).symm.trans
              (line_eq_of_mem hc hypq hyc.symm) ▸ refl_left x c)
          have hline_pz : line p z = line p x :=
            (line_eq_of_mem (refl_left p z) hw.1 hwp.symm).symm.trans
              (line_eq_of_mem (refl_left p x) (hww' ▸ hw'.1) hwp.symm)
          have hp_xc : p ∈ line x c := by
            have hz_px : z ∈ line p x := hline_pz ▸ refl_right p z
            have h1' : line p x = line z x := (line_eq_of_mem hz_px (refl_right p x) hzx).symm
            have h2' : line z x = line x c := line_eq_of_mem hzxc (refl_left x c) hzx
            rw [← h2', ← h1']; exact refl_left p x
          exact hxpq ((line_eq_of_mem (refl_right x c) hp_xc hcp).symm.trans
            (line_eq_of_mem hc (refl_left p q) hcp) ▸ refl_left x c)
        obtain ⟨A, hA, hAx⟩ := hclaim11 x z hxL hxpq hzxc hzx hzc hzL hex_w1
        have hy_zc : y ∈ line z c := (line_eq_of_mem hzxc (refl_right x c) hzc).symm ▸ hyxc
        obtain ⟨B, hB, hBz⟩ := hclaim11 z y hzL hzpq hy_zc hzy.symm hyc hyL hex_w2
        exact ⟨B * A, (autCentralAxial P c L).mul_mem hB hA, by
          change B (A x) = y; rw [hAx, hBz]⟩
      -- Claim 34.5.13
      intro x y hx hycx hy
      by_cases hxy : x = y
      · exact ⟨1, (autCentralAxial P c L).one_mem, hxy⟩
      have hxL : x ∉ L := fun h => hx (Or.inr h)
      have hyL : y ∉ L := fun h => hy (Or.inr h)
      have hxc : x ≠ c := fun h => hx (Or.inl h)
      have hyc : y ≠ c := fun h => hy (Or.inl h)
      have hyxc : y ∈ line x c := by rwa [line_comm]
      by_cases hxpq : x ∉ line p q
      · exact hclaim12 x y hxL hxpq hyxc (Ne.symm hxy) hyc hyL
      · push Not at hxpq
        have hline_pq : line p q = line x c := (line_eq_of_mem hxpq hc hxc).symm
        obtain ⟨lam, hlamL, hlamc⟩ := hL.exists_ne c
        have hlam_pq : lam ∉ line p q := fun h => hlamc ((hPP.existsUnique_inter hL
          ⟨p, q, hpq, rfl⟩ (fun h1 => hxL (h1 ▸ hxpq))).unique ⟨hlamL, h⟩ ⟨hcL, hc⟩)
        have hx_lam : x ≠ lam := fun h => hxL (h ▸ hlamL)
        obtain ⟨x', hx'_xlam, hx'x, hx'lam⟩ := hPP.isLong_three.exists_third_point hx_lam
        have hx'L : x' ∉ L := fun h => hx'lam ((hPP.existsUnique_inter ⟨x, lam, hx_lam, rfl⟩ hL
          (fun h1 => hxL (h1 ▸ refl_left x lam))).unique ⟨hx'_xlam, h⟩ ⟨refl_right x lam, hlamL⟩)
        have hx'pq : x' ∉ line p q := fun h => hx'x ((hPP.existsUnique_inter ⟨x, lam, hx_lam, rfl⟩
          ⟨p, q, hpq, rfl⟩ (fun h1 => hlam_pq (h1 ▸ refl_right x lam))).unique
          ⟨hx'_xlam, h⟩ ⟨refl_left x lam, hxpq⟩)
        have hlam_y : lam ≠ y := fun h => hyL (h ▸ hlamL)
        have hcx' : c ≠ x' := fun h => hx'L (h ▸ hcL)
        have hne_ly_cx' : line lam y ≠ line c x' := fun h => hlamc (by
          have hlam_cx' : lam ∈ line c x' := h ▸ refl_left lam y
          have hne_cx'_L : line c x' ≠ L := fun h1 => hx'L (h1 ▸ refl_right c x')
          exact (hPP.existsUnique_inter ⟨c, x', hcx', rfl⟩ hL hne_cx'_L).unique
            ⟨hlam_cx', hlamL⟩ ⟨refl_left c x', hcL⟩)
        obtain ⟨y', ⟨hy'_ly, hy'_cx'⟩, -⟩ := hPP.existsUnique_inter
          ⟨lam, y, hlam_y, rfl⟩ ⟨c, x', hcx', rfl⟩ hne_ly_cx'
        have hy'x' : y' ≠ x' := fun h => hxy (by
          have hx'_ly : x' ∈ line lam y := h ▸ hy'_ly
          have hline : line x lam = line lam y :=
            (line_eq_of_mem (refl_right x lam) hx'_xlam hx'lam.symm).symm.trans
              (line_eq_of_mem (refl_left lam y) hx'_ly hx'lam.symm)
          have hy_xlam : y ∈ line x lam := hline ▸ refl_right lam y
          exact (hPP.existsUnique_inter ⟨x, lam, hx_lam, rfl⟩ ⟨p, q, hpq, rfl⟩
            (fun h1 => hlam_pq (h1 ▸ refl_right x lam))).unique
            ⟨refl_left x lam, hxpq⟩ ⟨hy_xlam, hline_pq ▸ hyxc⟩)
        have hy'c : y' ≠ c := fun h => hlam_pq (by
          have hc_ly : c ∈ line lam y := h ▸ hy'_ly
          have hline : line lam y = line p q :=
            (line_eq_of_mem hc_ly (refl_right lam y) hyc.symm).symm.trans
              (line_eq_of_mem hc (hline_pq ▸ hyxc) hyc.symm)
          exact hline ▸ refl_left lam y)
        have hy'L : y' ∉ L := fun h => hy'c ((hPP.existsUnique_inter ⟨c, x', hcx', rfl⟩ hL
          (fun h1 => hx'L (h1 ▸ refl_right c x'))).unique ⟨hy'_cx', h⟩ ⟨refl_left c x', hcL⟩)
        obtain ⟨A, hA, hAx'⟩ := hclaim12 x' y' hx'L hx'pq (by rwa [line_comm]) hy'x' hy'c hy'L
        refine ⟨A, hA, ?_⟩
        have hA_pq : A '' line p q = line p q := by rw [hline_pq]; exact hA.1 x
        have hAx_pq : A x ∈ line p q := hA_pq ▸ ⟨x, hxpq, rfl⟩
        have hAx_ly : A x ∈ line lam y := by
          have hx_x'lam : x ∈ line x' lam := mem_line_left_of_mem' hx'_xlam hx'lam
          have h1 := A.mem_line_iff.mpr hx_x'lam
          rw [hAx', hA.2 hlamL] at h1
          have hy'_lam : y' ≠ lam := fun h => hy'L (h ▸ hlamL)
          rwa [line_eq_of_mem hy'_ly (refl_left lam y) hy'_lam] at h1
        have hne_pq_ly : line p q ≠ line lam y := fun h => hlam_pq (h ▸ refl_left lam y)
        exact (hPP.existsUnique_inter ⟨p, q, hpq, rfl⟩ ⟨lam, y, hlam_y, rfl⟩ hne_pq_ly).unique
          ⟨hAx_pq, hAx_ly⟩ ⟨hline_pq ▸ hyxc, refl_right lam y⟩
    · exact isPointLineTransitive_of_not_isLong_four hPP h4 hL
  · -- Case 1: `c ∉ L`
    by_cases hqL : q ∈ L
    · have hpL : p ∉ L := fun h => hcL (by rw [← hL.line_eq h hqL hpq]; exact hc)
      obtain ⟨F, hF, hFp⟩ := hq p c (fun | Or.inl h => hpq h | Or.inr h => hpL h)
        (by rwa [line_comm]) (fun | Or.inl h => hcq h | Or.inr h => hcL h)
      have hFL : F '' L = L := by
        ext z; simp only [Set.mem_image]
        exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, hF.2 hw], fun hz => ⟨z, hz, hF.2 hz⟩⟩
      have htr := hp.map_equiv F
      rwa [hFp, hFL] at htr
    · obtain ⟨F, hF, hFq⟩ := hp q c (fun | Or.inl h => hpq h.symm | Or.inr h => hqL h)
        hc (fun | Or.inl h => hcp h | Or.inr h => hcL h)
      have hFL : F '' L = L := by
        ext z; simp only [Set.mem_image]
        exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, hF.2 hw], fun hz => ⟨z, hz, hF.2 hz⟩⟩
      have htr := hq.map_equiv F
      rwa [hFq, hFL] at htr

/-- Corollary 34.5.14: If `P` is `(p, L)`-transitive and `(p, L')`-transitive for distinct lines
`L, L'` meeting at `o`, then `P` is `(p, Λ)`-transitive for every line `Λ` through `o`. -/
theorem IsPointLineTransitive.of_inter_line (hPP : IsProjectivePlane P) {p o : P}
    {L L' Λ : Set P} (hL : IsLine L) (hL' : IsLine L') (hΛ : IsLine Λ) (hne : L ≠ L')
    (hoL : o ∈ L) (hoL' : o ∈ L') (hoΛ : o ∈ Λ)
    (h1 : IsPointLineTransitive P p L) (h2 : IsPointLineTransitive P p L') :
    IsPointLineTransitive P p Λ := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  have h1' := (isPointLineTransitive_iff_dual hPP hL).mp h1
  have h2' := (isPointLineTransitive_iff_dual hPP hL').mp h2
  have hmem : (⟨Λ, hΛ⟩ : DualPlane P) ∈ line (⟨L, hL⟩ : DualPlane P) ⟨L', hL'⟩ := by
    rw [dualLiner_line_eq hPP hoL hoL' (fun h => hne (congrArg Subtype.val h))]
    exact hoΛ
  have h3' := h1'.of_mem_line hPP' (dualLiner_isLine_dualPencil hPP p) h2' hmem
  exact (isPointLineTransitive_iff_dual hPP hΛ).mpr h3'

/-- Definition 34.5.15 (1): `P` is `(p, q]`-transitive if `P` is `(p, L)`-transitive for every
line `L` through `q`. -/
def IsPointPointTransitive (P : Type u) [Liner P] (p q : P) : Prop :=
  ∀ L : Set P, IsLine L → q ∈ L → IsPointLineTransitive P p L

/-- Definition 34.5.15 (2): `P` is `[Λ, L)`-transitive if `P` is `(p, L)`-transitive for every
point `p ∈ Λ`. -/
def IsLineLineTransitive (P : Type u) [Liner P] (Λ L : Set P) : Prop :=
  ∀ p ∈ Λ, IsPointLineTransitive P p L

/-- Helper: given three non-collinear points `o, h, v` in a 4-long projective plane `P`, there
exists a projective base `B` with `B.o = o`, `B.horizInf hPP = h`, and `B.vertInf hPP = v`. -/
lemma exists_projectiveBase_of_triangle (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    {o h v : P} (hhv : h ≠ v) (hnot : o ∉ line h v) :
    ∃ B : ProjectiveBase P, B.o = o ∧ B.horizInf hPP = h ∧ B.vertInf hPP = v := by
  have hoh : o ≠ h := fun e => hnot (e ▸ refl_left h v)
  have hov : o ≠ v := fun e => hnot (e ▸ refl_right h v)
  obtain ⟨e, he_hv, he_oh, he_ov⟩ :
      ∃ e : P, e ∉ line h v ∧ e ∉ line o h ∧ e ∉ line o v := by
    classical
    by_contra hcov; push Not at hcov
    let ℱ : Finset (Set P) := {line h v, line o h, line o v}
    have hcard : ℱ.card ≤ 3 := by
      calc ℱ.card ≤ ({line o h, line o v} : Finset (Set P)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({line o v} : Finset (Set P)).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by norm_num
    have hlong : IsLong P ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
      le_trans (by exact_mod_cast Nat.add_le_add_right hcard 1) (h4 S hS)
    obtain ⟨F, hF, hFsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ
      ⟨line h v, by simp [ℱ]⟩ (by
        intro F hF; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl | rfl
        · exact isFlat_line h v
        · exact isFlat_line o h
        · exact isFlat_line o v)
      (by
        intro z _; simp only [Set.mem_iUnion, exists_prop]
        by_cases h1 : z ∈ line h v
        · exact ⟨line h v, by simp [ℱ], h1⟩
        by_cases h2 : z ∈ line o h
        · exact ⟨line o h, by simp [ℱ], h2⟩
        · exact ⟨line o v, by simp [ℱ], hcov z h1 h2⟩) hlong
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
    rcases hF with rfl | rfl | rfl
    · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨h, v, hhv, rfl⟩; exact hw (hFsub (Set.mem_univ w))
    · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨o, h, hoh, rfl⟩; exact hw (hFsub (Set.mem_univ w))
    · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨o, v, hov, rfl⟩; exact hw (hFsub (Set.mem_univ w))
  have hve : v ≠ e := fun e1 => he_hv (e1 ▸ refl_right h v)
  have hhe : h ≠ e := fun e1 => he_hv (e1 ▸ refl_left h v)
  have hne_oh_ve : line o h ≠ line v e := fun e1 => he_oh (e1 ▸ refl_right v e)
  have hne_ov_he : line o v ≠ line h e := fun e1 => he_ov (e1 ▸ refl_right h e)
  obtain ⟨u, ⟨hu_oh, hu_ve⟩, -⟩ := hPP.existsUnique_inter ⟨o, h, hoh, rfl⟩ ⟨v, e, hve, rfl⟩
    hne_oh_ve
  obtain ⟨w, ⟨hw_ov, hw_he⟩, -⟩ := hPP.existsUnique_inter ⟨o, v, hov, rfl⟩ ⟨h, e, hhe, rfl⟩
    hne_ov_he
  have huo : u ≠ o := fun e1 => he_ov (by
    have ho_ve : o ∈ line v e := e1 ▸ hu_ve
    rw [line_comm]; exact mem_line_right_of_mem ho_ve hov.symm)
  have hwo : w ≠ o := fun e1 => he_oh (by
    have ho_he : o ∈ line h e := e1 ▸ hw_he
    rw [line_comm]; exact mem_line_right_of_mem ho_he hoh.symm)
  have hline_uo : line u o = line o h := line_eq_of_mem hu_oh (refl_left o h) huo
  have hline_ow : line o w = line o v := line_eq_of_mem (refl_left o v) hw_ov hwo.symm
  have hw_not_uo : w ∉ line u o := fun hw1 => by
    rw [hline_uo] at hw1
    have hne : line o h ≠ line o v := fun e1 => hnot (by
      have hv_oh : v ∈ line o h := e1 ▸ refl_right o v
      rw [line_comm]; exact mem_line_left_of_mem' hv_oh hhv.symm)
    exact hwo ((hPP.existsUnique_inter ⟨o, h, hoh, rfl⟩ ⟨o, v, hov, rfl⟩ hne).unique
      ⟨hw1, hw_ov⟩ ⟨refl_left o h, refl_left o v⟩)
  have he_not_uw : e ∉ line u w := fun he1 => by
    have hue : u ≠ e := fun e2 => he_oh (e2 ▸ hu_oh)
    have hwe : w ≠ e := fun e2 => he_ov (e2 ▸ hw_ov)
    have hline_ue : line u e = line v e := line_eq_of_mem hu_ve (refl_right v e) hue
    have hw_ve : w ∈ line v e := by
      rw [← hline_ue]; exact mem_line_right_of_mem he1 hue
    have hne_ve_he : line v e ≠ line h e := fun e2 => he_hv (by
      have hh_ve : h ∈ line v e := e2 ▸ refl_left h e
      rw [line_comm]; exact mem_line_right_of_mem hh_ve hhv.symm)
    exact hwe ((hPP.existsUnique_inter ⟨v, e, hve, rfl⟩ ⟨h, e, hhe, rfl⟩ hne_ve_he).unique
      ⟨hw_ve, hw_he⟩ ⟨refl_right v e, refl_right h e⟩)
  let B : ProjectiveBase P :=
    { u := u, o := o, w := w, e := e
      isTriangle := by
        have hP : IsPlane (flatHull (insert w (line u o))) :=
          isPlane_flatHull_insert ⟨u, o, huo, rfl⟩ hw_not_uo
        have heq : flatHull (insert w (line u o)) = flatHull ({u, o, w} : Set P) := by
          rw [← flatHull_pair u o, flatHull_insert_flatHull]
          congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hrk : rank (flatHull ({u, o, w} : Set P)) = 3 := heq ▸ hP.2
        rw [rank_flatHull] at hrk; exact hrk
      e_not_mem_uo := hline_uo ▸ he_oh
      e_not_mem_ow := hline_ow ▸ he_ov
      e_not_mem_uw := he_not_uw }
  refine ⟨B, rfl, ?_, ?_⟩
  · symm; apply B.horizInf_unique hPP
    · change h ∈ line o u; rw [line_comm, hline_uo]; exact refl_right o h
    · change h ∈ line w e
      have hwe : w ≠ e := fun e1 => he_ov (e1 ▸ hw_ov)
      rw [line_eq_of_mem hw_he (refl_right h e) hwe]; exact refl_left h e
  · symm; apply B.vertInf_unique hPP
    · change v ∈ line o w; rw [hline_ow]; exact refl_right o v
    · change v ∈ line u e
      have hue : u ≠ e := fun e1 => he_oh (e1 ▸ hu_oh)
      rw [line_eq_of_mem hu_ve (refl_right v e) hue]; exact refl_left v e

/-- Helper: given any two distinct points `p, q` in a 4-long projective plane `P`, there exists a
projective base `B` with `B.vertInf hPP = p` and `B.horizInf hPP = q`. -/
lemma exists_projectiveBase_of_ne (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    {p q : P} (hpq : p ≠ q) :
    ∃ B : ProjectiveBase P, B.vertInf hPP = p ∧ B.horizInf hPP = q := by
  obtain ⟨o, ho⟩ := hPP.exists_not_mem_line ⟨q, p, hpq.symm, rfl⟩
  obtain ⟨B, -, hB_h, hB_v⟩ := exists_projectiveBase_of_triangle hPP h4 hpq.symm ho
  exact ⟨B, hB_v, hB_h⟩

/-- Helper: if `A ∈ autCentralAxial P p L` fixes a line `M` through `p` and maps `a ∈ M \ ({p} ∪ L)`
to every point of `M \ ({p} ∪ L)`, then `P` is `(p, L)`-transitive. -/
lemma isPointLineTransitive_of_transitive_on_line (hPP : IsProjectivePlane P) {p a : P}
    {L : Set P} (hL : IsLine L) (ha : a ∉ insert p L)
    (htr : ∀ z ∈ line p a, z ∉ insert p L → ∃ A ∈ autCentralAxial P p L, A a = z) :
    IsPointLineTransitive P p L := by
  intro x y hx hyx hy
  by_cases hxy : x = y
  · exact ⟨1, (autCentralAxial P p L).one_mem, hxy⟩
  have hxp : x ≠ p := fun h => hx (Or.inl h)
  have hyp : y ≠ p := fun h => hy (Or.inl h)
  have hxL : x ∉ L := fun h => hx (Or.inr h)
  have hyL : y ∉ L := fun h => hy (Or.inr h)
  have hap : a ≠ p := fun h => ha (Or.inl h)
  have haL : a ∉ L := fun h => ha (Or.inr h)
  by_cases hx_pa : x ∈ line p a
  · obtain ⟨A₁, hA₁, hA₁a⟩ := htr x hx_pa hx
    have hy_pa : y ∈ line p a := by
      have h1 : line p x = line p a := line_eq_of_mem (refl_left p a) hx_pa hxp.symm
      rwa [h1] at hyx
    obtain ⟨A₂, hA₂, hA₂a⟩ := htr y hy_pa hy
    exact ⟨A₂ * A₁⁻¹, (autCentralAxial P p L).mul_mem hA₂ ((autCentralAxial P p L).inv_mem hA₁), by
      change A₂ (A₁.symm x) = y
      rw [← hA₁a, A₁.symm_apply_apply, hA₂a]⟩
  · -- We need `c ∈ L` with `c ∉ line p a` and `c ∉ line p x`.
    have hex_c : ∃ c : P, c ∈ L ∧ c ∉ line p a ∧ c ∉ line p x := by
      have hne1 : L ≠ line p a := fun h => haL (h ▸ refl_right p a)
      have hne2 : L ≠ line p x := fun h => hxL (h ▸ refl_right p x)
      obtain ⟨r₁, hr₁, hr₁u⟩ := hPP.existsUnique_inter hL ⟨p, a, hap.symm, rfl⟩ hne1
      obtain ⟨r₂, hr₂, hr₂u⟩ := hPP.existsUnique_inter hL ⟨p, x, hxp.symm, rfl⟩ hne2
      by_cases hr : r₁ = r₂
      · obtain ⟨c, hcL, hcr⟩ := hL.exists_ne r₁
        exact ⟨c, hcL, fun h => hcr (hr₁u c ⟨hcL, h⟩), fun h => hcr (hr ▸ hr₂u c ⟨hcL, h⟩)⟩
      · obtain ⟨c, hcL, hc1, hc2⟩ := hPP.isLong_three.exists_third_point hr
        have hc_in : c ∈ L := (hL.line_eq hr₁.1 hr₂.1 hr).symm ▸ hcL
        exact ⟨c, hc_in, fun h => hc1 (hr₁u c ⟨hc_in, h⟩), fun h => hc2 (hr₂u c ⟨hc_in, h⟩)⟩
    obtain ⟨c, hcL, hc_pa, hc_px⟩ := hex_c
    have hcx : c ≠ x := fun h => hxL (h ▸ hcL)
    have hcy : c ≠ y := fun h => hyL (h ▸ hcL)
    have hne_cx_pa : line c x ≠ line p a := fun h => hc_pa (h ▸ refl_left c x)
    have hne_cy_pa : line c y ≠ line p a := fun h => hc_pa (h ▸ refl_left c y)
    obtain ⟨x₁, ⟨hx₁_cx, hx₁_pa⟩, -⟩ := hPP.existsUnique_inter ⟨c, x, hcx, rfl⟩
      ⟨p, a, hap.symm, rfl⟩ hne_cx_pa
    obtain ⟨y₁, ⟨hy₁_cy, hy₁_pa⟩, -⟩ := hPP.existsUnique_inter ⟨c, y, hcy, rfl⟩
      ⟨p, a, hap.symm, rfl⟩ hne_cy_pa
    have hx₁_out : x₁ ∉ insert p L := by
      rintro (rfl | hx₁L)
      · exact hc_px (by
          have h1 : line c x = line x₁ x := line_eq_of_mem hx₁_cx (refl_right c x) hxp.symm |>.symm
          exact h1 ▸ refl_left c x)
      · exact hxL (by
          have hne_cx_L : line c x ≠ L := fun h => hxL (h ▸ refl_right c x)
          have hx₁c := (hPP.existsUnique_inter ⟨c, x, hcx, rfl⟩ hL hne_cx_L).unique
            ⟨hx₁_cx, hx₁L⟩ ⟨refl_left c x, hcL⟩
          exact False.elim (hc_pa (hx₁c ▸ hx₁_pa)))
    have hy₁_out : y₁ ∉ insert p L := by
      rintro (rfl | hy₁L)
      · exact hc_px (by
          have h1 : line c y = line y₁ y := line_eq_of_mem hy₁_cy (refl_right c y) hyp.symm |>.symm
          have h2 : line y₁ y = line y₁ x := line_eq_of_mem (refl_left y₁ x) hyx hyp.symm
          rw [← h2, ← h1]; exact refl_left c y)
      · exact hyL (by
          have hne_cy_L : line c y ≠ L := fun h => hyL (h ▸ refl_right c y)
          have hy₁c := (hPP.existsUnique_inter ⟨c, y, hcy, rfl⟩ hL hne_cy_L).unique
            ⟨hy₁_cy, hy₁L⟩ ⟨refl_left c y, hcL⟩
          exact False.elim (hc_pa (hy₁c ▸ hy₁_pa)))
    obtain ⟨A₁, hA₁, hA₁a⟩ := htr x₁ hx₁_pa hx₁_out
    obtain ⟨A₂, hA₂, hA₂a⟩ := htr y₁ hy₁_pa hy₁_out
    let A := A₂ * A₁⁻¹
    have hA : A ∈ autCentralAxial P p L :=
      (autCentralAxial P p L).mul_mem hA₂ ((autCentralAxial P p L).inv_mem hA₁)
    have hAx₁ : A x₁ = y₁ := by
      change A₂ (A₁.symm x₁) = y₁; rw [← hA₁a, A₁.symm_apply_apply, hA₂a]
    refine ⟨A, hA, ?_⟩
    have hAx_px : A x ∈ line p x := by
      have : A x ∈ A '' line x p := ⟨x, refl_left x p, rfl⟩
      rw [hA.1 x, line_comm] at this; exact this
    have hAx_cy : A x ∈ line c y := by
      have hx₁c : x₁ ≠ c := fun h => hx₁_out (Or.inr (h ▸ hcL))
      have hy₁c : y₁ ≠ c := fun h => hy₁_out (Or.inr (h ▸ hcL))
      have hx_cx₁ : x ∈ line c x₁ := (line_eq_of_mem (refl_left c x) hx₁_cx hx₁c.symm).symm ▸
        refl_right c x
      have h1 := A.mem_line_iff.mpr hx_cx₁
      rw [hA.2 hcL, hAx₁] at h1
      rwa [line_eq_of_mem (refl_left c y) hy₁_cy hy₁c.symm] at h1
    have hne_px_cy : line p x ≠ line c y := fun h => hc_px (h ▸ refl_left c y)
    exact (hPP.existsUnique_inter ⟨p, x, hxp.symm, rfl⟩ ⟨c, y, hcy, rfl⟩ hne_px_cy).unique
      ⟨hAx_px, hAx_cy⟩ ⟨hyx, refl_right c y⟩

/-- Helper: restricting `A ∈ autCentralAxial P p (infLine)` to `B.affPlane` gives a translation. -/
lemma ProjectiveBase.restrict_aut_infLine_isTranslation (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) (h4 : IsLong P 4) {p : P} (hp : p ∈ B.infLine hPP)
    {A : LinerEquiv P P} (hA : A ∈ autCentralAxial P p (B.infLine hPP)) :
    let haff : A '' B.affPlane hPP = B.affPlane hPP := by
      unfold ProjectiveBase.affPlane
      ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩ hy
        exact hx (A.injective (hA.2 hy) ▸ hy)
      · intro hy
        refine ⟨A.symm y, fun hx => hy ?_, A.apply_symm_apply y⟩
        have hfix : A (A.symm y) = A.symm y := hA.2 hx
        rw [A.apply_symm_apply] at hfix
        rwa [hfix]
    IsTranslation (A.restrictSets haff) := by
  intro haff
  let T := A.restrictSets haff
  have hAP := B.affPlane_isAffinePlane hPP h4
  refine ⟨?_, ?_⟩
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := hS
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    rw [T.image_line, hAP.isParallel_iff ⟨T a, T b, fun h => hab (T.injective h), rfl⟩
      ⟨a, b, hab, rfl⟩]
    by_cases heq : line (T a) (T b) = line a b
    · exact Or.inl heq
    · right
      ext ⟨z, hz⟩
      simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      have hne_L : line a.1 b.1 ≠ B.infLine hPP := fun h => a.2.2 (h ▸ refl_left a.1 b.1)
      obtain ⟨q, ⟨hq_ab, hq_inf⟩, -⟩ := hPP.existsUnique_inter ⟨a.1, b.1, hab', rfl⟩
        (B.isLine_infLine hPP) hne_L
      have hAq : A q = q := hA.2 hq_inf
      have hq_Tab : q ∈ line (A a.1) (A b.1) := by
        have := A.mem_line_iff.mpr hq_ab; rwa [hAq] at this
      have hne_Tab : line (A a.1) (A b.1) ≠ line a.1 b.1 := by
        intro h; apply heq
        ext ⟨w, hw⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
        exact Set.ext_iff.mp h w
      have hzq := (hPP.existsUnique_inter ⟨A a.1, A b.1, fun h => hab' (A.injective h), rfl⟩
        ⟨a.1, b.1, hab', rfl⟩ hne_Tab).unique ⟨hz1, hz2⟩ ⟨hq_Tab, hq_ab⟩
      exact hz.2 (hzq ▸ hq_inf)
  · by_cases hA1 : A = 1
    · left
      apply LinerEquiv.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change A x = x
      rw [hA1]; rfl
    · right
      ext ⟨x, hx⟩
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro hTx
      have hAx : A x = x := congrArg Subtype.val hTx
      have hmem : x ∈ insert p (B.infLine hPP) :=
        (autCentralAxial_fixSet hPP (B.isLine_infLine hPP) hA hA1) ▸ (show x ∈ fixSet A from hAx)
      rcases hmem with rfl | hxI
      · exact hx.2 hp
      · exact hx.2 hxI

/-- Helper: extending a translation `T` of `B.affPlane` with `T o ∈ line o p` (for `p ∈ infLine`)
gives an automorphism in `autCentralAxial P p (infLine)`. -/
lemma ProjectiveBase.extend_translation_mem_autCentralAxial (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) (h4 : IsLong P 4) {p : P} (hp : p ∈ B.infLine hPP)
    {T : LinerEquiv (B.affPlane hPP) (B.affPlane hPP)} (hTr : IsTranslation T)
    (hTo : (T (B.toAffineBase hPP h4).o).1 ∈ line B.o p) :
    ∃ A ∈ autCentralAxial P p (B.infLine hPP),
      ∀ x : B.affPlane hPP, A x.1 = (T x).1 := by
  have hPC := B.isProjectiveCompletion_affPlane hPP
  have h3 := B.affPlane_isLong_three hPP h4
  have hAP := B.affPlane_isAffinePlane hPP h4
  obtain ⟨A, hA, -⟩ := existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 T
  have hA_inf : A '' B.infLine hPP = B.infLine hPP := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hy
      let y' : B.affPlane hPP := ⟨A x, Set.mem_univ _, hy⟩
      have h1 := hA (T.symm y')
      rw [T.apply_symm_apply] at h1
      exact (T.symm y').2.2 (A.injective h1 ▸ hx)
    · intro hy
      refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
      by_contra hx
      let x' : B.affPlane hPP := ⟨A.symm y, Set.mem_univ _, hx⟩
      have h1 := hA x'
      rw [A.apply_symm_apply] at h1
      exact (T x').2.2 (h1.symm ▸ hy)
  have hA_fix : B.infLine hPP ⊆ fixSet A := by
    intro q hq
    let o' := (B.toAffineBase hPP h4).o
    have hoq : B.o ≠ q := fun h => B.o_not_mem_infLine hPP (h ▸ hq)
    obtain ⟨r, hr_oq, hro, hrq⟩ := hPP.isLong_three.exists_third_point hoq
    have hr_inf : r ∉ B.infLine hPP := fun h => hrq ((hPP.existsUnique_inter ⟨B.o, q, hoq, rfl⟩
      (B.isLine_infLine hPP) (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o q))).unique
      ⟨hr_oq, h⟩ ⟨refl_right B.o q, hq⟩)
    let r' : B.affPlane hPP := ⟨r, Set.mem_univ _, hr_inf⟩
    have hor' : o' ≠ r' := fun h => hro (congrArg Subtype.val h).symm
    have hpar : IsParallel (T '' line o' r') (line o' r') := hTr.1 _ ⟨o', r', hor', rfl⟩
    rw [T.image_line] at hpar
    have hAq_inf : A q ∈ B.infLine hPP := hA_inf ▸ ⟨q, hq, rfl⟩
    have hAq_L : A q ∈ line (T o').1 (T r').1 := by
      rw [← hA o', ← hA r']
      exact A.mem_line_iff.mpr
        (by
          change q ∈ line B.o r
          rw [line_eq_of_mem (refl_left B.o q) hr_oq hro.symm]
          exact refl_right B.o q)
    by_cases heq : line (T o') (T r') = line o' r'
    · have hline_eq : line (T o').1 (T r').1 = line B.o q := by
        have h1 : (T o').1 ∈ line B.o r := by
          have : T o' ∈ line o' r' := heq ▸ refl_left _ _; exact this
        have h2 : (T r').1 ∈ line B.o r := by
          have : T r' ∈ line o' r' := heq ▸ refl_right _ _; exact this
        have hne : (T o').1 ≠ (T r').1 := fun h => hor' (T.injective (Subtype.ext h))
        rw [line_eq_of_mem h1 h2 hne]
        exact line_eq_of_mem (refl_left B.o q) hr_oq hro.symm
      rw [hline_eq] at hAq_L
      exact (hPP.existsUnique_inter ⟨B.o, q, hoq, rfl⟩ (B.isLine_infLine hPP)
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o q))).unique
        ⟨hAq_L, hAq_inf⟩ ⟨refl_right B.o q, hq⟩
    · have hdisj : line (T o') (T r') ∩ line o' r' = ∅ :=
        ((hAP.isParallel_iff ⟨T o', T r', fun h => hor' (T.injective h), rfl⟩
          ⟨o', r', hor', rfl⟩).mp hpar).resolve_left heq
      have hne_L : line (T o').1 (T r').1 ≠ line B.o q := by
        intro h
        have h1 : T o' ∈ line (T o') (T r') ∩ line o' r' :=
          ⟨refl_left _ _, by
            change (T o').1 ∈ line B.o r
            rw [line_eq_of_mem (refl_left B.o q) hr_oq hro.symm, ← h]
            exact refl_left _ _⟩
        rw [hdisj] at h1; exact h1
      obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP.existsUnique_inter
        ⟨(T o').1, (T r').1, fun h => hor' (T.injective (Subtype.ext h)), rfl⟩
        ⟨B.o, q, hoq, rfl⟩ hne_L
      have hz_inf : z ∈ B.infLine hPP := by
        by_contra hz
        have h1 : (⟨z, Set.mem_univ _, hz⟩ : B.affPlane hPP) ∈ line (T o') (T r') ∩ line o' r' :=
          ⟨hz1, by
            change z ∈ line B.o r
            rwa [line_eq_of_mem (refl_left B.o q) hr_oq hro.symm]⟩
        rw [hdisj] at h1; exact h1
      have hzq : z = q := (hPP.existsUnique_inter ⟨B.o, q, hoq, rfl⟩ (B.isLine_infLine hPP)
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o q))).unique
        ⟨hz2, hz_inf⟩ ⟨refl_right B.o q, hq⟩
      exact (hPP.existsUnique_inter
        ⟨(T o').1, (T r').1, fun h => hor' (T.injective (Subtype.ext h)), rfl⟩
        (B.isLine_infLine hPP) (fun h => (T o').2.2 (h ▸ refl_left _ _))).unique
        ⟨hAq_L, hAq_inf⟩ ⟨hzq ▸ hz1, hq⟩
  refine ⟨A, ⟨?_, hA_fix⟩, hA⟩
  by_cases hAne : A = 1
  · rw [hAne]; exact isCentre_one p
  · obtain ⟨c, hc⟩ :=
      (isCentral_iff_isAxial hPP A).mpr ⟨B.infLine hPP, B.isLine_infLine hPP, hA_fix⟩
    have hc_eq : c = p := by
      have hAo_ne : A B.o ≠ B.o := by
        intro h
        have hTo_eq : T (B.toAffineBase hPP h4).o = (B.toAffineBase hPP h4).o :=
          Subtype.ext ((hA _).symm.trans h)
        have hT1 : T = 1 := hTr.2.resolve_right (fun hemp => by
          have : (B.toAffineBase hPP h4).o ∈ fixSet T := hTo_eq
          rw [hemp] at this; exact this)
        exact hAne ((existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 T).unique
          hA (fun x => by rw [hT1]; rfl))
      have hAo_oc : A B.o ∈ line B.o c := by
        have : A B.o ∈ A '' line B.o c := ⟨B.o, refl_left B.o c, rfl⟩
        rwa [hc B.o] at this
      have hc_inf : c ∈ B.infLine hPP := by
        by_contra hcI
        let c' : B.affPlane hPP := ⟨c, Set.mem_univ _, hcI⟩
        have hTc : T c' = c' := Subtype.ext ((hA c').symm.trans hc.apply_self)
        have hT1 : T = 1 := hTr.2.resolve_right (fun hemp => by
          have : c' ∈ fixSet T := hTc
          rw [hemp] at this; exact this)
        exact hAne ((existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 T).unique
          hA (fun x => by rw [hT1]; rfl))
      have hc_op : c ∈ line B.o p := by
        have hAo_op : A B.o ∈ line B.o p := (hA (B.toAffineBase hPP h4).o).symm ▸ hTo
        have hline : line B.o c = line B.o (A B.o) :=
          (line_eq_of_mem (refl_left B.o c) hAo_oc hAo_ne.symm).symm
        have hline2 : line B.o (A B.o) = line B.o p :=
          line_eq_of_mem (refl_left B.o p) hAo_op hAo_ne.symm
        rw [← hline2, ← hline]; exact refl_right B.o c
      exact (hPP.existsUnique_inter ⟨B.o, p, fun h => B.o_not_mem_infLine hPP (h ▸ hp), rfl⟩
        (B.isLine_infLine hPP) (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o p))).unique
        ⟨hc_op, hc_inf⟩ ⟨refl_right B.o p, hp⟩
    rwa [← hc_eq]

/-- Helper: extending an automorphism `Φ` of `B.affPlane` fixing `L ∩ B.affPlane` (for a line `L`
distinct from `infLine`) with `Φ a ∈ line p a` (for `p ∈ infLine`) gives an automorphism in
`autCentralAxial P p L`. -/
lemma ProjectiveBase.extend_aff_mem_autCentralAxial (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) (h4 : IsLong P 4) {p : P} (hp : p ∈ B.infLine hPP)
    {L : Set P} (hL : IsLine L) (hLne : L ≠ B.infLine hPP)
    {Φ : LinerEquiv (B.affPlane hPP) (B.affPlane hPP)}
    (hfix : ∀ x : B.affPlane hPP, x.1 ∈ L → Φ x = x)
    {a : B.affPlane hPP} (hΦa_ne : Φ a ≠ a) (hΦa : (Φ a).1 ∈ line p a.1) :
    ∃ A ∈ autCentralAxial P p L, ∀ x : B.affPlane hPP, A x.1 = (Φ x).1 := by
  have hPC := B.isProjectiveCompletion_affPlane hPP
  have h3 := B.affPlane_isLong_three hPP h4
  obtain ⟨A, hA, -⟩ := existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 Φ
  have hA_inf : A '' B.infLine hPP = B.infLine hPP := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; by_contra hy
      let y' : B.affPlane hPP := ⟨A x, Set.mem_univ _, hy⟩
      have h1 := hA (Φ.symm y'); rw [Φ.apply_symm_apply] at h1
      exact (Φ.symm y').2.2 (A.injective h1 ▸ hx)
    · intro hy; refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩; by_contra hx
      let x' : B.affPlane hPP := ⟨A.symm y, Set.mem_univ _, hx⟩
      have h1 := hA x'; rw [A.apply_symm_apply] at h1
      exact (Φ x').2.2 (h1.symm ▸ hy)
  have hAL : L ⊆ fixSet A := by
    intro z hz
    by_cases hzI : z ∈ B.infLine hPP
    · obtain ⟨u, huL, huz⟩ := hL.exists_ne z
      obtain ⟨v, hvL, hvu, hvz⟩ := hPP.isLong_three.exists_third_point huz
      have hv_in : v ∈ L := (hL.line_eq huL hz huz).symm ▸ hvL
      have huI : u ∉ B.infLine hPP := fun h => huz ((hPP.existsUnique_inter hL
        (B.isLine_infLine hPP) hLne).unique ⟨huL, h⟩ ⟨hz, hzI⟩)
      have hvI : v ∉ B.infLine hPP := fun h => hvz ((hPP.existsUnique_inter hL
        (B.isLine_infLine hPP) hLne).unique ⟨hv_in, h⟩ ⟨hz, hzI⟩)
      have hAu : A u = u := (hA ⟨u, Set.mem_univ _, huI⟩).trans
        (congrArg Subtype.val (hfix ⟨u, Set.mem_univ _, huI⟩ huL))
      have hAv : A v = v := (hA ⟨v, Set.mem_univ _, hvI⟩).trans
        (congrArg Subtype.val (hfix ⟨v, Set.mem_univ _, hvI⟩ hv_in))
      have hAL_eq : A '' L = L := by
        rw [← hL.line_eq huL hv_in hvu.symm, A.image_line, hAu, hAv]
      exact (hPP.existsUnique_inter hL (B.isLine_infLine hPP) hLne).unique
        ⟨hAL_eq ▸ ⟨z, hz, rfl⟩, hA_inf ▸ ⟨z, hzI, rfl⟩⟩ ⟨hz, hzI⟩
    · exact (hA ⟨z, Set.mem_univ _, hzI⟩).trans
        (congrArg Subtype.val (hfix ⟨z, Set.mem_univ _, hzI⟩ hz))
  obtain ⟨c, hc⟩ := (isCentral_iff_isAxial hPP A).mpr ⟨L, hL, hAL⟩
  have hc_eq : c = p := by
    have hAa_ne : A a.1 ≠ a.1 := fun h => hΦa_ne (Subtype.ext ((hA a).symm.trans h))
    have hAa_ac : A a.1 ∈ line a.1 c := by
      have : A a.1 ∈ A '' line a.1 c := ⟨a.1, refl_left a.1 c, rfl⟩
      rwa [hc a.1] at this
    have hc_pa : c ∈ line p a.1 := by
      have h1 : A a.1 ∈ line p a.1 := (hA a).symm ▸ hΦa
      have h2 : line a.1 c = line a.1 (A a.1) :=
        (line_eq_of_mem (refl_left a.1 c) hAa_ac hAa_ne.symm).symm
      have h3' : line a.1 (A a.1) = line p a.1 :=
        line_eq_of_mem (refl_right p a.1) h1 hAa_ne.symm
      rw [← h3', ← h2]; exact refl_right a.1 c
    have hc_inf : c ∈ B.infLine hPP := by
      by_contra hcI
      have hinf_fix : B.infLine hPP ⊆ fixSet A := by
        intro x hx
        have hne : line x c ≠ B.infLine hPP := fun h => hcI (h ▸ refl_right x c)
        have hAx1 : A x ∈ line x c := by
          have : A x ∈ A '' line x c := ⟨x, refl_left x c, rfl⟩
          rwa [hc x] at this
        have hAx2 : A x ∈ B.infLine hPP := hA_inf ▸ ⟨x, hx, rfl⟩
        exact (hPP.existsUnique_inter ⟨x, c, fun h => hcI (h ▸ hx), rfl⟩
          (B.isLine_infLine hPP) hne).unique ⟨hAx1, hAx2⟩ ⟨refl_left x c, hx⟩
      have hAne : A ≠ 1 := fun h => hAa_ne (by rw [h]; rfl)
      exact hLne (hPP.axis_unique hAne ⟨hL, hAL⟩ ⟨B.isLine_infLine hPP, hinf_fix⟩)
    exact (hPP.existsUnique_inter ⟨p, a.1, fun h => a.2.2 (h ▸ hp), rfl⟩ (B.isLine_infLine hPP)
      (fun h => a.2.2 (h ▸ refl_right p a.1))).unique ⟨hc_pa, hc_inf⟩ ⟨refl_left p a.1, hp⟩
  exact ⟨A, ⟨hc_eq ▸ hc, hAL⟩, hA⟩

/-- Theorem 34.5.16: For distinct points `p, q` in a projective plane `P`, `P` is
`(p, q]`-transitive if and only if `P` is `(q, p]`-transitive. -/
theorem isPointPointTransitive_comm (hPP : IsProjectivePlane P) {p q : P} (hpq : p ≠ q) :
    IsPointPointTransitive P p q ↔ IsPointPointTransitive P q p := by
  have hdir : ∀ {a b : P}, a ≠ b → IsPointPointTransitive P a b → IsPointPointTransitive P b a := by
    intro a b hab htr
    by_cases h4 : IsLong P 4
    · obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hab
      have hAP := B.affPlane_isAffinePlane hPP h4
      let AB := B.toAffineBase hPP h4
      have h_v_inf : IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) := by
        rw [hBv]; exact htr (B.infLine hPP) (B.isLine_infLine hPP) (hBh ▸ refl_left _ _)
      have h_v_ou : IsPointLineTransitive P (B.vertInf hPP) (line B.o B.u) := by
        rw [hBv]; exact htr (line B.o B.u) ⟨B.o, B.u, B.o_ne_u, rfl⟩
          (hBh ▸ (B.horizInf_spec hPP).1)
      -- Deduce `AB.IsVertTranslation`
      have hVT : AB.IsVertTranslation := by
        intro y hy
        have hline_ov : line (B.vertInf hPP) B.o = line B.o B.w := by
          rw [line_comm]; exact line_eq_of_mem (refl_left B.o B.w) (B.vertInf_spec hPP).1
            (B.vertInf_ne_o hPP).symm
        obtain ⟨A, hA, hAo⟩ := h_v_inf B.o y.1
          (fun | Or.inl h => B.vertInf_ne_o hPP h.symm | Or.inr h => B.o_not_mem_infLine hPP h)
          (hline_ov ▸ hy)
          (fun | Or.inl h => y.2.2 (h ▸ refl_right _ _) | Or.inr h => y.2.2 h)
        have haff : A '' B.affPlane hPP = B.affPlane hPP := by
          unfold ProjectiveBase.affPlane
          ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, rfl⟩ hz
            exact hw (A.injective (hA.2 hz) ▸ hz)
          · intro hz; refine ⟨A.symm z, fun hw => hz ?_, A.apply_symm_apply z⟩
            have hfix : A (A.symm z) = A.symm z := hA.2 hw
            rw [A.apply_symm_apply] at hfix
            rwa [hfix]
        exact ⟨A.restrictSets haff,
          B.restrict_aut_infLine_isTranslation hPP h4 (refl_right _ _) hA, Subtype.ext hAo⟩
      -- Deduce `AB.IsVertScale`
      have hVS : AB.IsVertScale := by
        intro y hy hyo
        have hline_vw : line (B.vertInf hPP) B.w = line B.o B.w :=
          line_eq_of_mem (B.vertInf_spec hPP).1 (refl_right B.o B.w) (B.vertInf_ne_w hPP)
        have hy_ou : y.1 ∉ line B.o B.u := fun h => hyo (Subtype.ext (by
          have hne : line B.o B.w ≠ line B.o B.u := fun h1 =>
            B.isTriangle.not_mem_line_ab (by rw [line_comm, ← h1]; exact refl_right B.o B.w)
          exact (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ ⟨B.o, B.u, B.o_ne_u, rfl⟩
            hne).unique ⟨hy, h⟩ ⟨refl_left B.o B.w, refl_left B.o B.u⟩))
        obtain ⟨A, hA, hAw⟩ := h_v_ou B.w y.1
          (fun | Or.inl h => B.vertInf_ne_w hPP h.symm
               | Or.inr h => B.isTriangle.not_mem_line_ab (by rwa [line_comm]))
          (hline_vw ▸ hy)
          (fun | Or.inl h => y.2.2 (h ▸ refl_right _ _) | Or.inr h => hy_ou h)
        have haff : A '' B.affPlane hPP = B.affPlane hPP := by
          have hAinf : A '' B.infLine hPP = B.infLine hPP := by
            unfold ProjectiveBase.infLine
            exact hA.1 (B.horizInf hPP)
          unfold ProjectiveBase.affPlane
          ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, rfl⟩ hz
            obtain ⟨u, hu, huw⟩ := hAinf.symm ▸ hz
            exact hw (A.injective huw ▸ hu)
          · intro hz; refine ⟨A.symm z, fun hw => hz ?_, A.apply_symm_apply z⟩
            exact hAinf ▸ ⟨A.symm z, hw, A.apply_symm_apply z⟩
        refine ⟨A.restrictSets haff, ⟨?_, ?_⟩, Subtype.ext hAw⟩
        · have heq : (A.restrictSets haff) AB.w = y := Subtype.ext hAw
          rw [heq]; exact hy
        · intro x hx; exact Subtype.ext (hA.2 hx)
      -- By Corollary 32.5.11, `AB` is translation and horizontal-scale
      have h3 := ((AB.isVertTranslation_and_isVertScale_tfae hAP).out 1 3).mp (And.intro hVT hVS)
      have hTrLiner : IsTranslationLiner (B.affPlane hPP) :=
        ((AB.isTranslationLiner_ternar_tfae hAP).out 3 1).mp h3.1
      have hHS : AB.IsHorizScale := ((AB.isHorizScale_tfae hAP).out 2 1).mp h3.2.1
      -- Deduce `(h, infLine)`-transitivity
      have h_h_inf : IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) := by
        apply isPointLineTransitive_of_transitive_on_line hPP (B.isLine_infLine hPP)
          (a := B.o) (fun | Or.inl h => B.horizInf_ne_o hPP h.symm
                          | Or.inr h => B.o_not_mem_infLine hPP h)
        intro z hz hz_out
        have hzI : z ∉ B.infLine hPP := fun h => hz_out (Or.inr h)
        let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
        obtain ⟨T, hT, hTo⟩ := hTrLiner AB.o z'
        obtain ⟨A, hA, hAext⟩ := B.extend_translation_mem_autCentralAxial hPP h4
          (refl_left _ _) hT (by rw [hTo, line_comm]; exact hz)
        exact ⟨A, hA, (hAext AB.o).trans (congrArg Subtype.val hTo)⟩
      -- Deduce `(h, line o v)`-transitivity
      have h_h_ov : IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) := by
        have hline_ov : line B.o (B.vertInf hPP) = line B.o B.w :=
          line_eq_of_mem (refl_left B.o B.w) (B.vertInf_spec hPP).1 (B.vertInf_ne_o hPP).symm
        rw [hline_ov]
        apply isPointLineTransitive_of_transitive_on_line hPP ⟨B.o, B.w, B.o_ne_w, rfl⟩
          (a := B.u) (fun | Or.inl h => B.horizInf_ne_u hPP h.symm
                          | Or.inr h => B.isTriangle.not_mem_line_bc h)
        intro z hz hz_out
        by_cases hzu : z = B.u
        · exact ⟨1, (autCentralAxial P _ _).one_mem, hzu.symm⟩
        have hline_hu : line (B.horizInf hPP) B.u = line B.o B.u :=
          line_eq_of_mem (B.horizInf_spec hPP).1 (refl_right B.o B.u) (B.horizInf_ne_u hPP)
        have hz_ou : z ∈ line B.o B.u := hline_hu ▸ hz
        have hzo : z ≠ B.o := fun h => hz_out (Or.inr (h ▸ refl_left B.o B.w))
        have hzh : z ≠ B.horizInf hPP := fun h => hz_out (Or.inl h)
        have hzI : z ∉ B.infLine hPP := fun h => hzh ((hPP.existsUnique_inter
          ⟨B.o, B.u, B.o_ne_u, rfl⟩ (B.isLine_infLine hPP)
          (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o B.u))).unique
          ⟨hz_ou, h⟩ ⟨(B.horizInf_spec hPP).1, refl_left _ _⟩)
        let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
        obtain ⟨Φ, hΦ, hΦu⟩ := hHS z' hz_ou (fun h => hzo (congrArg Subtype.val h))
        obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 (refl_left _ _)
          ⟨B.o, B.w, B.o_ne_w, rfl⟩ (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.w))
          (fun w hw => hΦ.2 hw)
          (fun h => hzu (congrArg Subtype.val (hΦu.symm.trans h)))
          (by rw [hΦu]; exact hz)
        exact ⟨A, hA, (hAext AB.u).trans (congrArg Subtype.val hΦu)⟩
      -- Combine `(h, infLine)` and `(h, line o v)` via Corollary 34.5.14
      intro L hL haL
      have hne_inf_ov : B.infLine hPP ≠ line B.o (B.vertInf hPP) :=
        fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _)
      rw [← hBh]
      exact h_h_inf.of_inter_line hPP (B.isLine_infLine hPP)
        ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ hL hne_inf_ov
        (refl_right _ _) (refl_right _ _) (hBv ▸ haL) h_h_ov
    · intro L hL _
      exact isPointLineTransitive_of_not_isLong_four hPP h4 hL
  exact ⟨hdir hpq, hdir hpq.symm⟩

/-- Corollary 34.5.17: For distinct lines `L, Λ` in a projective plane `P`, `P` is
`[L, Λ)`-transitive if and only if `P` is `[Λ, L)`-transitive. -/
theorem isLineLineTransitive_comm (hPP : IsProjectivePlane P) {L Λ : Set P}
    (hL : IsLine L) (hΛ : IsLine Λ) (hne : L ≠ Λ) :
    IsLineLineTransitive P L Λ ↔ IsLineLineTransitive P Λ L := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  have hne' : (⟨L, hL⟩ : DualPlane P) ≠ ⟨Λ, hΛ⟩ := fun h => hne (congrArg Subtype.val h)
  have hiff : ∀ {A B : Set P} (hA : IsLine A) (hB : IsLine B),
      IsLineLineTransitive P A B ↔
        IsPointPointTransitive (DualPlane P) ⟨B, hB⟩ ⟨A, hA⟩ := by
    intro A B hA hB
    constructor
    · intro h S hS hAS
      obtain ⟨p, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
      exact (isPointLineTransitive_iff_dual hPP hB).mp (h p hAS)
    · intro h p hpA
      exact (isPointLineTransitive_iff_dual hPP hB).mpr
        (h (dualPencil p) (dualLiner_isLine_dualPencil hPP p) hpA)
  rw [hiff hL hΛ, hiff hΛ hL]
  exact isPointPointTransitive_comm hPP' hne'.symm

/-- Theorem 34.5.18: If `P` is `(h, line o h)`-transitive and `(v, line o v)`-transitive for
three distinct points `h, o, v`, then `P` is `(p, line o p)`-transitive for every
`p ∈ line h v \ {o}`. -/
theorem IsPointLineTransitive.of_shears (hPP : IsProjectivePlane P) {h o v p : P}
    (hho : h ≠ o) (hvo : v ≠ o) (hhv : h ≠ v)
    (hh : IsPointLineTransitive P h (line o h)) (hv : IsPointLineTransitive P v (line o v))
    (hp : p ∈ line h v) (hpo : p ≠ o) :
    IsPointLineTransitive P p (line o p) := by
  by_cases ho_hv : o ∈ line h v
  · have h1 : line o h = line h v := line_eq_of_mem ho_hv (refl_left h v) hho.symm
    have h2 : line o v = line h v := line_eq_of_mem ho_hv (refl_right h v) hvo.symm
    have h3 : line o p = line h v := line_eq_of_mem ho_hv hp hpo.symm
    rw [h1] at hh; rw [h2] at hv; rw [h3]
    exact hh.of_mem_line hPP ⟨h, v, hhv, rfl⟩ hv hp
  · by_cases h4 : IsLong P 4
    · obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hhv ho_hv
      have hAP := B.affPlane_isAffinePlane hPP h4
      let AB := B.toAffineBase hPP h4
      have hline_oh : line o h = line B.o B.u := by
        rw [← hBo, ← hBh]; exact line_eq_of_mem (refl_left B.o B.u) (B.horizInf_spec hPP).1
          (B.horizInf_ne_o hPP).symm
      have hline_ov : line o v = line B.o B.w := by
        rw [← hBo, ← hBv]; exact line_eq_of_mem (refl_left B.o B.w) (B.vertInf_spec hPP).1
          (B.vertInf_ne_o hPP).symm
      -- Deduce `AB.IsHorizShear hAP` and `AB.IsVertShear hAP`
      have hHS : AB.IsHorizShear hAP := by
        intro x hx
        rw [B.toAffineBase_diunit hPP h4] at hx
        have hline_hw : line h B.w = line B.w B.e := by
          rw [← hBh]; exact line_eq_of_mem (B.horizInf_spec hPP).2 (refl_left B.w B.e)
            (fun h1 => B.e_not_mem_ow (by
              have hw_h : B.w = B.horizInf hPP := h1.symm
              have hw_ou : B.w ∈ line B.o B.u := hw_h ▸ (B.horizInf_spec hPP).1
              rw [line_comm] at hw_ou; exact False.elim (B.isTriangle.not_mem_line_ab hw_ou)))
        have hx_oh : x.1 ∉ line o h := fun h1 => by
          rw [hline_oh] at h1
          have hxh := B.horizInf_unique hPP h1 hx
          exact x.2.2 (hxh ▸ refl_left _ _)
        obtain ⟨A, hA, hAw⟩ := hh B.w x.1
          (fun | Or.inl h1 => by
                  rw [← hBh] at h1; exact B.w_not_mem_infLine hPP (h1 ▸ refl_left _ _)
               | Or.inr h1 => B.isTriangle.not_mem_line_ab
                 (by rw [hline_oh, line_comm] at h1; exact h1))
          (hline_hw ▸ hx)
          (fun | Or.inl h1 => x.2.2 (h1 ▸ hBh ▸ refl_left _ _) | Or.inr h1 => hx_oh h1)
        have haff : A '' B.affPlane hPP = B.affPlane hPP := by
          have hAinf : A '' B.infLine hPP = B.infLine hPP := by
            unfold ProjectiveBase.infLine; rw [hBh, line_comm]; exact hA.1 (B.vertInf hPP)
          unfold ProjectiveBase.affPlane
          ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, rfl⟩ hz
            obtain ⟨u, hu, huw⟩ := hAinf.symm ▸ hz; exact hw (A.injective huw ▸ hu)
          · intro hz; refine ⟨A.symm z, fun hw => hz ?_, A.apply_symm_apply z⟩
            exact hAinf ▸ ⟨A.symm z, hw, A.apply_symm_apply z⟩
        refine ⟨A.restrictSets haff, ⟨fun z hz => Subtype.ext (hA.2 (hline_oh ▸ hz)), ?_⟩,
          Subtype.ext hAw⟩
        rw [B.toAffineBase_diunit hPP h4]
        have heq : (A.restrictSets haff) AB.w = x := Subtype.ext hAw
        rw [heq]; exact hx
      have hVS : AB.IsVertShear hAP := by
        intro y hy
        rw [B.toAffineBase_diunit hPP h4] at hy
        have hline_vu : line v B.u = line B.u B.e := by
          rw [← hBv]; exact line_eq_of_mem (B.vertInf_spec hPP).2 (refl_left B.u B.e)
            (fun h1 => B.u_not_mem_infLine hPP (h1 ▸ refl_right _ _))
        have hy_ov : y.1 ∉ line o v := fun h1 => by
          rw [hline_ov] at h1
          have hyv := B.vertInf_unique hPP h1 hy
          exact y.2.2 (hyv ▸ refl_right _ _)
        obtain ⟨A, hA, hAu⟩ := hv B.u y.1
          (fun | Or.inl h1 => by
                  rw [← hBv] at h1; exact B.u_not_mem_infLine hPP (h1 ▸ refl_right _ _)
               | Or.inr h1 => B.isTriangle.not_mem_line_bc (hline_ov ▸ h1))
          (hline_vu ▸ hy)
          (fun | Or.inl h1 => y.2.2 (h1 ▸ hBv ▸ refl_right _ _) | Or.inr h1 => hy_ov h1)
        have haff : A '' B.affPlane hPP = B.affPlane hPP := by
          have hAinf : A '' B.infLine hPP = B.infLine hPP := by
            unfold ProjectiveBase.infLine; rw [hBv]; exact hA.1 (B.horizInf hPP)
          unfold ProjectiveBase.affPlane
          ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
          constructor
          · rintro ⟨w, hw, rfl⟩ hz
            obtain ⟨u, hu, huw⟩ := hAinf.symm ▸ hz; exact hw (A.injective huw ▸ hu)
          · intro hz; refine ⟨A.symm z, fun hw => hz ?_, A.apply_symm_apply z⟩
            exact hAinf ▸ ⟨A.symm z, hw, A.apply_symm_apply z⟩
        refine ⟨A.restrictSets haff, ⟨fun z hz => Subtype.ext (hA.2 (hline_ov ▸ hz)), ?_⟩,
          Subtype.ext hAu⟩
        rw [B.toAffineBase_diunit hPP h4]
        have heq : (A.restrictSets haff) AB.u = y := Subtype.ext hAu
        rw [heq]; exact hy
      -- Apply Lemma 32.4.11 to `line o p \ {p}`
      have hp_inf : p ∈ B.infLine hPP := by
        unfold ProjectiveBase.infLine; rwa [hBh, hBv]
      have hne_op_inf : line o p ≠ B.infLine hPP :=
        fun h1 => B.o_not_mem_infLine hPP (hBo ▸ h1 ▸ refl_left o p)
      -- Pick a point `a ∈ B.affPlane \ line o p`
      obtain ⟨a_pt, ha_op, ha_inf⟩ : ∃ a : P, a ∉ line o p ∧ a ∉ B.infLine hPP := by
        classical
        by_contra hcov; push Not at hcov
        let ℱ : Finset (Set P) := {line o p, B.infLine hPP}
        have hcard : ℱ.card ≤ 2 := by
          calc ℱ.card ≤ ({B.infLine hPP} : Finset (Set P)).card + 1 := Finset.card_insert_le _ _
            _ = 2 := by norm_num
        have hlong : IsLong P ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
          le_trans (by exact_mod_cast Nat.add_le_add_right hcard 1) (hPP.isLong_three S hS)
        obtain ⟨F, hF, hFsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ
          ⟨line o p, by simp [ℱ]⟩ (by
            intro F hF; simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
            rcases hF with rfl | rfl
            · exact isFlat_line o p
            · exact isFlat_of_isLine (B.isLine_infLine hPP))
          (by
            intro z _; simp only [Set.mem_iUnion, exists_prop]
            by_cases h1 : z ∈ line o p
            · exact ⟨line o p, by simp [ℱ], h1⟩
            · exact ⟨B.infLine hPP, by simp [ℱ], hcov z h1⟩) hlong
        simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line ⟨o, p, hpo.symm, rfl⟩
          exact hw (hFsub (Set.mem_univ w))
        · obtain ⟨w, hw⟩ := hPP.exists_not_mem_line (B.isLine_infLine hPP)
          exact hw (hFsub (Set.mem_univ w))
      apply isPointLineTransitive_of_transitive_on_line hPP ⟨o, p, hpo.symm, rfl⟩ (a := a_pt)
        (fun | Or.inl h1 => ha_op (h1 ▸ refl_right o p) | Or.inr h1 => ha_op h1)
      intro z hz hz_out
      by_cases hza : z = a_pt
      · exact ⟨1, (autCentralAxial P p (line o p)).one_mem, hza.symm⟩
      have hz_op : z ∉ line o p := fun h1 => hz_out (Or.inr h1)
      have hz_inf : z ∉ B.infLine hPP := fun h1 => hz_out (Or.inl (by
        have hne_pa : line p a_pt ≠ B.infLine hPP := fun h2 => ha_inf (h2 ▸ refl_right p a_pt)
        exact (hPP.existsUnique_inter ⟨p, a_pt, fun h2 => ha_inf (h2 ▸ hp_inf), rfl⟩
          (B.isLine_infLine hPP) hne_pa).unique ⟨hz, h1⟩ ⟨refl_left p a_pt, hp_inf⟩))
      let a' : B.affPlane hPP := ⟨a_pt, Set.mem_univ _, ha_inf⟩
      let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hz_inf⟩
      -- `L_aff := {w : B.affPlane | w.1 ∈ line o p}` is a line in `B.affPlane` through `AB.o`
      obtain ⟨r, hr_op, hro, hrp⟩ := hPP.isLong_three.exists_third_point hpo.symm
      have hr_inf : r ∉ B.infLine hPP := fun h1 => hrp ((hPP.existsUnique_inter
        ⟨o, p, hpo.symm, rfl⟩ (B.isLine_infLine hPP) hne_op_inf).unique
        ⟨hr_op, h1⟩ ⟨refl_right o p, hp_inf⟩)
      let r' : B.affPlane hPP := ⟨r, Set.mem_univ _, hr_inf⟩
      have hor' : AB.o ≠ r' := fun h1 => hro (by rw [← hBo]; exact (congrArg Subtype.val h1).symm)
      have hL_aff : ∀ w : B.affPlane hPP, w ∈ line AB.o r' ↔ w.1 ∈ line o p := by
        intro w
        change w.1 ∈ line B.o r ↔ w.1 ∈ line o p
        rw [hBo, line_eq_of_mem (refl_left o p) hr_op hro.symm]
      have hdisj : line a' z' ∩ line AB.o r' = ∅ := by
        ext ⟨w, hw⟩
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw1 hw2
        have hw_op : w ∈ line o p := (hL_aff ⟨w, hw⟩).mp hw2
        have hline_az : line a_pt z = line p a_pt :=
          line_eq_of_mem (refl_right p a_pt) hz (Ne.symm hza)
        have hw_pa : w ∈ line p a_pt := hline_az ▸ hw1
        have hne_pa_op : line p a_pt ≠ line o p := fun h1 => ha_op (h1 ▸ refl_right p a_pt)
        have hwp := (hPP.existsUnique_inter ⟨p, a_pt, fun h1 => ha_inf (h1 ▸ hp_inf), rfl⟩
          ⟨o, p, hpo.symm, rfl⟩ hne_pa_op).unique ⟨hw_pa, hw_op⟩ ⟨refl_left p a_pt, refl_right o p⟩
        exact hw.2 (hwp ▸ hp_inf)
      obtain ⟨S, -, hSa, hSfix⟩ := AB.exists_hypershear_through_o hAP hVS hHS
        ⟨AB.o, r', hor', rfl⟩ (refl_left AB.o r') hdisj
      obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 hp_inf
        ⟨o, p, hpo.symm, rfl⟩ hne_op_inf (fun w hw => hSfix ((hL_aff w).mpr hw))
        (fun h1 => hza (congrArg Subtype.val (hSa.symm.trans h1))) (by rw [hSa]; exact hz)
      exact ⟨A, hA, (hAext a').trans (congrArg Subtype.val hSa)⟩
    · exact isPointLineTransitive_of_not_isLong_four hPP h4 ⟨o, p, hpo.symm, rfl⟩

end Inheritance

end Liner
