import LeanGeom.Liner.DotAffine.Invertible
import LeanGeom.Liner.PlusAffine.Inversive
import LeanGeom.Liner.PlusAffine.Commutative
import LeanGeom.Liner.PlusAffine.Associative
import LeanGeom.Liner.AffineAutomorphisms
import LeanGeom.Liner.BasedPlanes
import LeanGeom.Liner.Automorphisms
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.AlternativeRings

/-!
# Inversive-Dot Affine Spaces (Chapter 38, §38.2)

Formalization of §38.2 of *Liner Geometry*:
- Definition 38.2.1 (`IsLeftInversiveDot`, corrected with `o ∉ line a b`)
- Theorem 38.2.2 (`isLeftInversiveDot_iff_forall_ternar_isLeftInversive`)
- Corollary 38.2.4 (`isInvertibleDot_of_isLeftInversiveDot`)
- Definition 38.2.5 (`IsRightInversiveDot`)
- Theorem 38.2.6 (`isRightInversiveDot_iff_forall_ternar_isRightInversive`)
- Proposition 38.2.8 (`isInversivePlus_of_isRightInversiveDot`)
- Proposition 38.2.9 (`isHypersymmetric_of_isRightInversiveDot`)
- Definition 38.2.10 (`IsInversiveDot`)
- Theorem 38.2.11 (`inversiveDot_tfae`, `inversiveDot_iff_exists_finite_moufang`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

private lemma mem_flat_of_isParallel_line' {F : Set X} (hF : IsFlat F)
    {p q r s : X} (hpar : IsParallel (line p q) (line r s))
    (hr : r ∈ F) (hs : s ∈ F) (hp : p ∈ F) : q ∈ F := by
  have hsub := hpar.1 p (pair_subset_line p q (Or.inl rfl))
  have hq : q ∈ flatHull (insert p (line r s)) :=
    hsub (pair_subset_line p q (Or.inr rfl))
  exact flatHull_minimal hF (Set.insert_subset hp (hF r hr s hs)) hq

private lemma eq_of_isParallel_singleton' {a x y : X}
    (hpar : IsParallel (line a a) (line x y)) : x = y := by
  by_contra hxy
  have hsub3 : line x y ⊆ line a a ∨
      (∃ u ∈ line x y, line x y ⊆ flatHull (insert u (line a a)) \ line a a) :=
    ((isSubparallel_tfae (isKRanked_two (X := X)) (isFlat_line a a)
      (by rw [line_self, rank_singleton]; norm_num)).out 1 2).mp hpar.2
  rcases hsub3 with hle | ⟨u, hu, hle⟩
  · rw [line_self] at hle
    exact hxy ((Set.mem_singleton_iff.mp (hle (pair_subset_line x y (Or.inl rfl)))).trans
      (Set.mem_singleton_iff.mp (hle (pair_subset_line x y (Or.inr rfl)))).symm)
  · have hua : u ≠ a := fun h => (hle hu).2 (by rw [h, line_self]; exact rfl)
    have hsub' : line x y ⊆ line u a := by
      intro z hz
      have := (hle hz).1
      rwa [line_self, flatHull_pair] at this
    have h_eq : line x y = line u a :=
      IsLine.line_eq ⟨u, a, hua, rfl⟩ (hsub' (pair_subset_line x y (Or.inl rfl)))
        (hsub' (pair_subset_line x y (Or.inr rfl))) hxy
    exact (hle (h_eq ▸ pair_subset_line u a (Or.inr rfl))).2 (by rw [line_self]; exact rfl)

/-! ### Left-inversive-dot affine spaces (§38.2) -/

/-- Definition 38.2.1 (corrected with `o ∉ line a b`): An affine liner `X` is
*left-inversive-dot* if for all points `o, a, b, c, d, α, β, γ, δ ∈ X` with
`line a b ∥ line c d ∥ line α β ∥ line γ δ ∦ line a d ∥ line b c ∥ line β γ ∥ line α δ`,
`line b c = line α δ`, `o ∉ line a b`, and `o ∈ line a α ∩ line b β ∩ line c γ`,
we have `o ∈ line d δ`. -/
def IsLeftInversiveDot (X : Type u) [Liner X] : Prop :=
  ∀ (o a b c d α β γ δ : X),
    IsParallel (line a b) (line c d) →
    IsParallel (line c d) (line α β) →
    IsParallel (line α β) (line γ δ) →
    ¬ IsParallel (line γ δ) (line a d) →
    IsParallel (line a d) (line b c) →
    IsParallel (line b c) (line β γ) →
    IsParallel (line β γ) (line α δ) →
    line b c = line α δ →
    o ∉ line a b →
    o ∈ line a α →
    o ∈ line b β →
    o ∈ line c γ →
    o ∈ line d δ

lemma IsLeftInversiveDot.subliner_of_isFlat (hLI : IsLeftInversiveDot X)
    {F : Set X} (hF : IsFlat F) : IsLeftInversiveDot F := by
  intro o a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 hbc hoab ho1 ho2 ho3
  rw [isParallel_subliner_iff hF] at h1 h2 h3 h4 h5 h6 h7
  have hbc' : line b.1 c.1 = line α.1 δ.1 := by
    have := congrArg (fun S : Set F => Subtype.val '' S) hbc
    rwa [val_image_line_of_isFlat hF, val_image_line_of_isFlat hF] at this
  exact hLI o.1 a.1 b.1 c.1 d.1 α.1 β.1 γ.1 δ.1 h1 h2 h3 h4 h5 h6 h7 hbc' hoab ho1 ho2 ho3

private lemma dotUnit_isLeftInversive_of_isLeftInversiveDot (hAP : IsAffinePlane X)
    (hLI : IsLeftInversiveDot X) (B : AffineBase X) :
    IsLeftInversiveOp (B.dotUnit hAP) := by
  let pt : B.diag hAP × B.diag hAP → X := (B.coordChart hAP).symm
  let e : B.diag hAP := B.eDiag hAP
  refine ((dot_isLeftInversive_tfae hAP B).out 1 2).mpr ?_
  intro x x' y z ho1 ho2
  have hxe : x.1 ≠ e := by
    intro h
    have hpt : pt (e, x.1) = e.1 := by
      rw [h]; exact (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP e).symm
    have hmem : pt (x'.1, e) ∈ B.horizLine hAP e.1 := (B.fromCoord_spec hAP (x'.1, e)).2
    have hsub : line (pt (e, x.1)) (pt (x'.1, e)) ⊆ B.horizLine hAP e.1 := by
      rw [hpt]
      exact isFlat_of_isLine (B.horizLine_spec hAP e.1).1 e.1 (B.horizLine_spec hAP e.1).2.1
        (pt (x'.1, e)) hmem
    have hoH : B.o ∈ B.horizLine hAP e.1 := hsub ho1
    rw [B.horizLine_eq_setOf_snd hAP e] at hoH
    exact B.oDiag_ne_eDiag hAP ((congrArg Prod.snd (B.coordChart_o hAP)).symm.trans hoH)
  have hx'e : x'.1 ≠ e := by
    intro h
    have hpt : pt (x'.1, e) = e.1 := by
      rw [h]; exact (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP e).symm
    have hmem : pt (e, x.1) ∈ B.vertLine hAP e.1 := (B.fromCoord_spec hAP (e, x.1)).1
    have hsub : line (pt (e, x.1)) (pt (x'.1, e)) ⊆ B.vertLine hAP e.1 := by
      rw [hpt]
      exact isFlat_of_isLine (B.vertLine_spec hAP e.1).1 (pt (e, x.1)) hmem
        e.1 (B.vertLine_spec hAP e.1).2.1
    have hoV : B.o ∈ B.vertLine hAP e.1 := hsub ho1
    rw [B.vertLine_eq_setOf_fst hAP e] at hoV
    exact B.oDiag_ne_eDiag hAP ((congrArg Prod.fst (B.coordChart_o hAP)).symm.trans hoV)
  by_cases hye : y.1 = e
  · have hpt : pt (e, y.1) = e.1 := by
      rw [hye]; exact (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP e).symm
    have hxz : x.1 = z.1 := by
      have hne : B.o ≠ pt (e, y.1) := by rw [hpt]; exact B.o_ne_diunit hAP
      have hdiag : line (pt (x.1, z.1)) (pt (e, y.1)) = B.diag hAP := by
        have h1 : line B.o (pt (e, y.1)) = line (pt (x.1, z.1)) (pt (e, y.1)) :=
          line_eq_of_mem ho2 (pair_subset_line (pt (x.1, z.1)) (pt (e, y.1)) (Or.inr rfl)) hne
        rw [← h1, hpt]
        rfl
      have hmem : pt (x.1, z.1) ∈ B.diag hAP :=
        hdiag.subset (pair_subset_line (pt (x.1, z.1)) (pt (e, y.1)) (Or.inl rfl))
      have hc := B.coordChart_diag hAP ⟨pt (x.1, z.1), hmem⟩
      have hc2 : B.coordChart hAP (pt (x.1, z.1)) = (x.1, z.1) :=
        (B.coordChart hAP).apply_symm_apply (x.1, z.1)
      rw [hc] at hc2
      exact (congrArg Prod.fst hc2).symm.trans (congrArg Prod.snd hc2)
    rw [hye, ← hxz, line_comm]; exact ho1
  have hxz : x.1 ≠ z.1 := by
    intro h
    have hpt : pt (x.1, z.1) = x.1.1 := by
      rw [← h]; exact (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP x.1).symm
    have hne : B.o ≠ x.1.1 := fun h0 => x.2 (Subtype.ext h0.symm)
    have hdiag : line (pt (x.1, z.1)) (pt (e, y.1)) = B.diag hAP := by
      have hne' : B.o ≠ pt (x.1, z.1) := by rw [hpt]; exact hne
      have h1 : line B.o (pt (x.1, z.1)) = line (pt (x.1, z.1)) (pt (e, y.1)) :=
        line_eq_of_mem ho2 (pair_subset_line (pt (x.1, z.1)) (pt (e, y.1)) (Or.inl rfl)) hne'
      rw [← h1, hpt]
      exact IsLine.line_eq (B.isLine_diag hAP) (B.o_mem_diag hAP) x.1.2 hne
    have hmem : pt (e, y.1) ∈ B.diag hAP :=
      hdiag.subset (pair_subset_line (pt (x.1, z.1)) (pt (e, y.1)) (Or.inr rfl))
    have hc := B.coordChart_diag hAP ⟨pt (e, y.1), hmem⟩
    have hc2 : B.coordChart hAP (pt (e, y.1)) = (e, y.1) :=
      (B.coordChart hAP).apply_symm_apply (e, y.1)
    rw [hc] at hc2
    exact hye ((congrArg Prod.snd hc2).symm.trans (congrArg Prod.fst hc2))
  let a : X := pt (x'.1, e)
  let b : X := pt (e, e)
  let c : X := pt (e, y.1)
  let d : X := pt (x'.1, y.1)
  let α : X := pt (e, x.1)
  let β : X := pt (x.1, x.1)
  let γ : X := pt (x.1, z.1)
  let δ : X := pt (e, z.1)
  have hab : a ≠ b := fun h => hx'e (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
  have hcd : c ≠ d := fun h => hx'e (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm
  have hαβ : α ≠ β := fun h => hxe (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm
  have hγδ : γ ≠ δ := fun h => hxe (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
  have had : a ≠ d := fun h => hye (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm
  have hbc : b ≠ c := fun h => hye (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm
  have hβγ : β ≠ γ := fun h => hxz (congrArg Prod.snd ((B.coordChart hAP).symm.injective h))
  have hαδ : α ≠ δ := fun h => hxz (congrArg Prod.snd ((B.coordChart hAP).symm.injective h))
  have hl_ab : line a b = B.horizLine hAP e.1 :=
    IsLine.line_eq (B.horizLine_spec hAP e.1).1 (B.fromCoord_spec hAP (x'.1, e)).2
      (B.fromCoord_spec hAP (e, e)).2 hab
  have hl_cd : line c d = B.horizLine hAP y.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP y.1.1).1 (B.fromCoord_spec hAP (e, y.1)).2
      (B.fromCoord_spec hAP (x'.1, y.1)).2 hcd
  have hl_αβ : line α β = B.horizLine hAP x.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP x.1.1).1 (B.fromCoord_spec hAP (e, x.1)).2
      (B.fromCoord_spec hAP (x.1, x.1)).2 hαβ
  have hl_γδ : line γ δ = B.horizLine hAP z.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP z.1.1).1 (B.fromCoord_spec hAP (x.1, z.1)).2
      (B.fromCoord_spec hAP (e, z.1)).2 hγδ
  have hl_ad : line a d = B.vertLine hAP x'.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP x'.1.1).1 (B.fromCoord_spec hAP (x'.1, e)).1
      (B.fromCoord_spec hAP (x'.1, y.1)).1 had
  have hl_bc : line b c = B.vertLine hAP e.1 :=
    IsLine.line_eq (B.vertLine_spec hAP e.1).1 (B.fromCoord_spec hAP (e, e)).1
      (B.fromCoord_spec hAP (e, y.1)).1 hbc
  have hl_βγ : line β γ = B.vertLine hAP x.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP x.1.1).1 (B.fromCoord_spec hAP (x.1, x.1)).1
      (B.fromCoord_spec hAP (x.1, z.1)).1 hβγ
  have hl_αδ : line α δ = B.vertLine hAP e.1 :=
    IsLine.line_eq (B.vertLine_spec hAP e.1).1 (B.fromCoord_spec hAP (e, x.1)).1
      (B.fromCoord_spec hAP (e, z.1)).1 hαδ
  have hb_eq : b = e.1 :=
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP e).symm
  have hβ_eq : β = x.1.1 :=
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP x.1).symm
  have hl_bβ : line b β = B.diag hAP := by
    rw [hb_eq, hβ_eq]
    exact IsLine.line_eq (B.isLine_diag hAP) e.2 x.1.2 (fun h => hxe (Subtype.ext h.symm))
  have ho_not_ab : B.o ∉ line a b := by
    rw [hl_ab, B.horizLine_eq_setOf_snd hAP e]
    intro hoH
    exact B.oDiag_ne_eDiag hAP ((congrArg Prod.snd (B.coordChart_o hAP)).symm.trans hoH)
  refine hLI B.o a b c d α β γ δ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ho_not_ab ?_ ?_ ?_
  · rw [hl_ab, hl_cd]
    exact hAP.isParallel_trans (B.horizLine_spec hAP e.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP y.1.1).1 (B.horizLine_spec hAP e.1).2.2
      (isParallel_symm (B.horizLine_spec hAP y.1.1).2.2)
  · rw [hl_cd, hl_αβ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP y.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP x.1.1).1 (B.horizLine_spec hAP y.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP x.1.1).2.2)
  · rw [hl_αβ, hl_γδ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP x.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP z.1.1).1 (B.horizLine_spec hAP x.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP z.1.1).2.2)
  · rw [hl_γδ, hl_ad]
    exact fun h => B.not_isParallel_vertLine_horizLine hAP x'.1.1 z.1.1 (isParallel_symm h)
  · rw [hl_ad, hl_bc]
    exact hAP.isParallel_trans (B.vertLine_spec hAP x'.1.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP e.1).1 (B.vertLine_spec hAP x'.1.1).2.2
      (isParallel_symm (B.vertLine_spec hAP e.1).2.2)
  · rw [hl_bc, hl_βγ]
    exact hAP.isParallel_trans (B.vertLine_spec hAP e.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP x.1.1).1 (B.vertLine_spec hAP e.1).2.2
      (isParallel_symm (B.vertLine_spec hAP x.1.1).2.2)
  · rw [hl_βγ, hl_αδ]
    exact hAP.isParallel_trans (B.vertLine_spec hAP x.1.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP e.1).1 (B.vertLine_spec hAP x.1.1).2.2
      (isParallel_symm (B.vertLine_spec hAP e.1).2.2)
  · rw [hl_bc, hl_αδ]
  · rw [line_comm]; exact ho1
  · rw [hl_bβ]; exact B.o_mem_diag hAP
  · rw [line_comm]; exact ho2

private lemma isLeftInversiveDot_of_forall_ternar_isLeftInversive_plane (hAP : IsAffinePlane X)
    (hAll : ∀ (B : AffineBase X), IsLeftInversiveOp (B.dotUnit hAP)) :
    IsLeftInversiveDot X := by
  intro o a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 hbc ho_ab ho_aα ho_bβ ho_cγ
  by_cases hab : a = b
  · subst hab
    have hcd : c = d := eq_of_isParallel_singleton' h1
    have hαβ : α = β := eq_of_isParallel_singleton' (hcd ▸ h2)
    have hγδ : γ = δ := eq_of_isParallel_singleton' (hαβ ▸ h3)
    subst hcd; subst hαβ; subst hγδ
    exact ho_cγ
  by_cases had : a = d
  · subst had
    have hbc_eq : b = c := eq_of_isParallel_singleton' h5
    have hβγ : β = γ := eq_of_isParallel_singleton' (hbc_eq ▸ h6)
    have hαδ : α = δ := eq_of_isParallel_singleton' (hβγ ▸ h7)
    subst hbc_eq; subst hβγ; subst hαδ
    exact ho_aα
  have hcd : c ≠ d := fun h => hab (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h1)))
  have hαβ : α ≠ β := fun h => hcd (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h2)))
  have hγδ : γ ≠ δ := fun h => hαβ (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h3)))
  have hbc_ne : b ≠ c := fun h => had (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h5)))
  have hβγ : β ≠ γ := fun h => hbc_ne (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h6)))
  have hαδ : α ≠ δ := fun h => hβγ (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h7)))
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hLcd : IsLine (line c d) := ⟨c, d, hcd, rfl⟩
  have hLαβ : IsLine (line α β) := ⟨α, β, hαβ, rfl⟩
  have hLγδ : IsLine (line γ δ) := ⟨γ, δ, hγδ, rfl⟩
  have hLad : IsLine (line a d) := ⟨a, d, had, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hbc_ne, rfl⟩
  have hLβγ : IsLine (line β γ) := ⟨β, γ, hβγ, rfl⟩
  have hLαδ : IsLine (line α δ) := ⟨α, δ, hαδ, rfl⟩
  have hnot_ab_bc : ¬ IsParallel (line a b) (line b c) := fun h =>
    h4 (hAP.isParallel_trans hLγδ hLab hLad
      (isParallel_symm (hAP.isParallel_trans hLab hLcd hLγδ h1
        (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3)))
      (hAP.isParallel_trans hLab hLbc hLad h (isParallel_symm h5)))
  have ho_bc : o ∉ line b c := by
    intro ho_bc
    have hα_bc : α ∈ line b c := hbc ▸ pair_subset_line α δ (Or.inl rfl)
    have hbo : b ≠ o := fun h => ho_ab (h ▸ pair_subset_line a b (Or.inr rfl))
    by_cases hoa : o = α
    · subst hoa
      have hβ_bc : β ∈ line b c := by
        have h1' := line_eq_of_mem (pair_subset_line b β (Or.inl rfl)) ho_bβ hbo
        have h2' := IsLine.line_eq hLbc (pair_subset_line b c (Or.inl rfl)) ho_bc hbo
        rw [← h2', h1']; exact pair_subset_line b β (Or.inr rfl)
      have hnot_αβ_bc : ¬ IsParallel (line o β) (line b c) := fun h =>
        hnot_ab_bc (hAP.isParallel_trans hLab hLαβ hLbc
          (hAP.isParallel_trans hLab hLcd hLαβ h1 h2) h)
      exact hnot_αβ_bc (by
        rw [IsLine.line_eq hLbc hα_bc hβ_bc hαβ]; exact isParallel_refl _)
    · have ha_bc : a ∈ line b c := by
        have h1' := line_eq_of_mem ho_aα (pair_subset_line a α (Or.inr rfl)) hoa
        have h2' := IsLine.line_eq hLbc ho_bc hα_bc hoa
        rw [← h2', h1']; exact pair_subset_line a α (Or.inl rfl)
      exact hnot_ab_bc (by
        rw [IsLine.line_eq hLbc ha_bc (pair_subset_line b c (Or.inl rfl)) hab]
        exact isParallel_refl _)
  -- Construct affine base uow with o as origin and b as diunit
  let H₀ := parallelThrough hAP hLab o
  let V₀ := parallelThrough hAP hLbc o
  have hH₀ := parallelThrough_spec hAP hLab o
  have hV₀ := parallelThrough_spec hAP hLbc o
  have hnot_H₀_bc : ¬ IsParallel H₀ (line b c) := fun h =>
    hnot_ab_bc (hAP.isParallel_trans hLab hH₀.1 hLbc (isParallel_symm hH₀.2.2) h)
  have hnot_V₀_ab : ¬ IsParallel V₀ (line a b) := fun h =>
    hnot_ab_bc (hAP.isParallel_trans hLab hV₀.1 hLbc (isParallel_symm h) hV₀.2.2)
  obtain ⟨u, huH₀, hubc⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLbc hnot_H₀_bc).exists
  obtain ⟨w, hwV₀, hwab⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hV₀.1 hLab hnot_V₀_ab).exists
  have hou : o ≠ u := fun h => ho_bc (h ▸ hubc)
  have how : o ≠ w := fun h => ho_ab (h ▸ hwab)
  have hline_ou : line o u = H₀ := IsLine.line_eq hH₀.1 hH₀.2.1 huH₀ hou
  have hline_ow : line o w = V₀ := IsLine.line_eq hV₀.1 hV₀.2.1 hwV₀ how
  have hw_not_ou : w ∉ line o u := fun hw => by
    rw [hline_ou] at hw
    have heq := IsLine.line_eq hH₀.1 hH₀.2.1 hw how
    rw [hline_ow] at heq
    exact hnot_V₀_ab (heq ▸ hH₀.2.2)
  have htri : IsTriangle u o w := by
    have hP : IsPlane (flatHull ({u, o, w} : Set X)) := by
      have : ({u, o, w} : Set X) = insert w {o, u} := by ext z; simp [or_comm, or_left_comm]
      rw [this, ← flatHull_insert_flatHull, flatHull_pair]
      exact isPlane_flatHull_insert ⟨o, u, hou, rfl⟩ hw_not_ou
    simpa [IsTriangle, rank_flatHull] using hP.2
  let B : AffineBase X := ⟨u, o, w, htri⟩
  have hub : u ≠ b := fun h => by
    rw [h] at huH₀
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hH₀.1) (isFlat_line a b)
      ⟨b, huH₀, pair_subset_line a b (Or.inr rfl)⟩).mp hH₀.2.2
    exact ho_ab (heq ▸ hH₀.2.1)
  have hwb : w ≠ b := fun h => by
    rw [h] at hwV₀
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hV₀.1) (isFlat_line b c)
      ⟨b, hwV₀, pair_subset_line b c (Or.inl rfl)⟩).mp hV₀.2.2
    exact ho_bc (heq ▸ hV₀.2.1)
  have hpara_b : IsParallelogram B.u B.o B.w b := by
    have hl_ub : line u b = line b c :=
      IsLine.line_eq hLbc hubc (pair_subset_line b c (Or.inl rfl)) hub
    have hl_wb : line w b = line a b :=
      IsLine.line_eq hLab hwab (pair_subset_line a b (Or.inr rfl)) hwb
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [line_comm u o, hline_ou, hl_wb]; exact hH₀.2.2
    · intro heq; rw [line_comm u o, hline_ou, hl_wb] at heq; exact ho_ab (heq ▸ hH₀.2.1)
    · rw [hline_ow, hl_ub]; exact hV₀.2.2
    · intro heq; rw [hline_ow, hl_ub] at heq; exact ho_bc (heq ▸ hV₀.2.1)
  have hdiunit : B.diunit hAP = b := ((B.existsUnique_diunit hAP).unique hpara_b
    (B.isParallelogram_diunit hAP)).symm
  have hbo : o ≠ b := fun h => ho_bc (h ▸ pair_subset_line b c (Or.inl rfl))
  have hdiag_eq : B.diag hAP = line b β := by
    change line o (B.diunit hAP) = line b β
    rw [hdiunit]
    exact line_eq_of_mem ho_bβ (pair_subset_line b β (Or.inl rfl)) hbo
  let xD : B.diag hAP := ⟨β, hdiag_eq.symm ▸ pair_subset_line b β (Or.inr rfl)⟩
  let x'D : B.diag hAP := B.coordX hAP a
  let yD : B.diag hAP := B.coordY hAP c
  let zD : B.diag hAP := B.coordY hAP γ
  have hx0 : xD ≠ B.oDiag hAP := by
    intro h
    have hβo : β = o := congrArg Subtype.val h
    have hα_H₀ : α ∈ H₀ := by
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line α β) (isFlat_of_isLine hH₀.1)
        ⟨β, pair_subset_line α β (Or.inr rfl), hβo ▸ hH₀.2.1⟩).mp
        (hAP.isParallel_trans hLαβ hLab hH₀.1
          (isParallel_symm (hAP.isParallel_trans hLab hLcd hLαβ h1 h2)) (isParallel_symm hH₀.2.2))
      exact heq.subset (pair_subset_line α β (Or.inl rfl))
    have hαu : α = u :=
      (hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLbc hnot_H₀_bc).unique
        ⟨hα_H₀, hbc ▸ pair_subset_line α δ (Or.inl rfl)⟩ ⟨huH₀, hubc⟩
    have ha_H₀ : a ∈ H₀ := by
      have h1' := line_eq_of_mem ho_aα (pair_subset_line a α (Or.inr rfl)) (hαu ▸ hou)
      have h2' := IsLine.line_eq hH₀.1 hH₀.2.1 (hαu ▸ huH₀) (hαu ▸ hou)
      exact (h1'.symm.trans h2').subset (pair_subset_line a α (Or.inl rfl))
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hH₀.1) (isFlat_line a b)
      ⟨a, ha_H₀, pair_subset_line a b (Or.inl rfl)⟩).mp hH₀.2.2
    exact ho_ab (heq ▸ hH₀.2.1)
  have hx'0 : x'D ≠ B.oDiag hAP := by
    intro h
    have haV₀ : a ∈ V₀ := by
      have h1' := (B.coordX_eq_iff hAP a (B.oDiag hAP)).mp h
      have h2' : B.vertLine hAP a = V₀ := by
        rw [← B.vertLine_eq_of_mem hAP h1']
        exact (parallelThrough_unique hAP B.isLine_vertAxis hV₀.1 hV₀.2.1
          (by change IsParallel V₀ (line o w); rw [hline_ow]; exact isParallel_refl _)).symm
      exact h2' ▸ (B.vertLine_spec hAP a).2.1
    have haw : a = w :=
      (hAP.existsUnique_inter_of_not_isParallel hV₀.1 hLab hnot_V₀_ab).unique
        ⟨haV₀, pair_subset_line a b (Or.inl rfl)⟩ ⟨hwV₀, hwab⟩
    have hα_V₀ : α ∈ V₀ := by
      have h1' := line_eq_of_mem ho_aα (pair_subset_line a α (Or.inl rfl)) (haw ▸ how)
      have h2' := IsLine.line_eq hV₀.1 hV₀.2.1 (haw ▸ hwV₀) (haw ▸ how)
      exact (h1'.symm.trans h2').subset (pair_subset_line a α (Or.inr rfl))
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hV₀.1) (isFlat_line b c)
      ⟨α, hα_V₀, hbc ▸ pair_subset_line α δ (Or.inl rfl)⟩).mp hV₀.2.2
    exact ho_bc (heq ▸ hV₀.2.1)
  by_cases hy0 : yD = B.oDiag hAP
  · have hcH₀ : c ∈ H₀ := by
      have h1' := (B.coordY_eq_iff hAP c (B.oDiag hAP)).mp hy0
      have h2' : B.horizLine hAP c = H₀ := by
        rw [← B.horizLine_eq_of_mem hAP h1']
        exact (parallelThrough_unique hAP B.isLine_horizAxis hH₀.1 hH₀.2.1
          (by change IsParallel H₀ (line o u); rw [hline_ou]; exact isParallel_refl _)).symm
      exact h2' ▸ (B.horizLine_spec hAP c).2.1
    have hcu : c = u :=
      (hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLbc hnot_H₀_bc).unique
        ⟨hcH₀, pair_subset_line b c (Or.inr rfl)⟩ ⟨huH₀, hubc⟩
    have hγH₀ : γ ∈ H₀ := by
      have h1' := line_eq_of_mem ho_cγ (pair_subset_line c γ (Or.inl rfl)) (hcu ▸ hou)
      have h2' := IsLine.line_eq hH₀.1 hH₀.2.1 (hcu ▸ huH₀) (hcu ▸ hou)
      exact (h1'.symm.trans h2').subset (pair_subset_line c γ (Or.inr rfl))
    have hδH₀ : δ ∈ H₀ := by
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line γ δ) (isFlat_of_isLine hH₀.1)
        ⟨γ, pair_subset_line γ δ (Or.inl rfl), hγH₀⟩).mp
        (hAP.isParallel_trans hLγδ hLab hH₀.1
          (isParallel_symm (hAP.isParallel_trans hLab hLcd hLγδ h1
            (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3))) (isParallel_symm hH₀.2.2))
      exact heq.subset (pair_subset_line γ δ (Or.inr rfl))
    have hδu : δ = u :=
      (hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLbc hnot_H₀_bc).unique
        ⟨hδH₀, hbc ▸ pair_subset_line α δ (Or.inr rfl)⟩ ⟨huH₀, hubc⟩
    have hdH₀ : d ∈ H₀ := by
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_of_isLine hH₀.1)
        ⟨c, pair_subset_line c d (Or.inl rfl), hcH₀⟩).mp
        (hAP.isParallel_trans hLcd hLab hH₀.1 (isParallel_symm h1) (isParallel_symm hH₀.2.2))
      exact heq.subset (pair_subset_line c d (Or.inr rfl))
    have hdδ : d ≠ δ := fun h => hcd (hcu.trans (hδu.symm.trans h.symm))
    rw [IsLine.line_eq hH₀.1 hdH₀ hδH₀ hdδ]; exact hH₀.2.1
  have hz0 : zD ≠ B.oDiag hAP := by
    intro h
    have hγH₀ : γ ∈ H₀ := by
      have h1' := (B.coordY_eq_iff hAP γ (B.oDiag hAP)).mp h
      have h2' : B.horizLine hAP γ = H₀ := by
        rw [← B.horizLine_eq_of_mem hAP h1']
        exact (parallelThrough_unique hAP B.isLine_horizAxis hH₀.1 hH₀.2.1
          (by change IsParallel H₀ (line o u); rw [hline_ou]; exact isParallel_refl _)).symm
      exact h2' ▸ (B.horizLine_spec hAP γ).2.1
    by_cases hγo : γ = o
    · have hβV₀ : β ∈ V₀ := by
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line β γ) (isFlat_of_isLine hV₀.1)
          ⟨γ, pair_subset_line β γ (Or.inr rfl), hγo ▸ hV₀.2.1⟩).mp
          (hAP.isParallel_trans hLβγ hLbc hV₀.1 (isParallel_symm h6) (isParallel_symm hV₀.2.2))
        exact heq.subset (pair_subset_line β γ (Or.inl rfl))
      have hnot_diag_V₀ : ¬ IsParallel (B.diag hAP) V₀ := by
        rw [← hline_ow]; exact B.not_isParallel_diag_vertAxis hAP
      have hβo : β = o :=
        (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP) hV₀.1 hnot_diag_V₀).unique
          ⟨xD.2, hβV₀⟩ ⟨B.o_mem_diag hAP, hV₀.2.1⟩
      exact hx0 (Subtype.ext hβo)
    · have hcH₀ : c ∈ H₀ := by
        have h1' := line_eq_of_mem ho_cγ (pair_subset_line c γ (Or.inr rfl)) (Ne.symm hγo)
        have h2' := IsLine.line_eq hH₀.1 hH₀.2.1 hγH₀ (Ne.symm hγo)
        exact (h1'.symm.trans h2').subset (pair_subset_line c γ (Or.inl rfl))
      have hH_c : B.horizLine hAP c = H₀ :=
        (parallelThrough_unique hAP B.isLine_horizAxis hH₀.1 hcH₀
          (by change IsParallel H₀ (line o u); rw [hline_ou]; exact isParallel_refl _)).symm
      exact hy0 ((B.coordY_eq_iff hAP c (B.oDiag hAP)).mpr (hH_c.symm ▸ hH₀.2.1))
  let xU : B.diagUnits hAP := ⟨xD, hx0⟩
  let x'U : B.diagUnits hAP := ⟨x'D, hx'0⟩
  let yU : B.diagUnits hAP := ⟨yD, hy0⟩
  let zU : B.diagUnits hAP := ⟨zD, hz0⟩
  -- Identify coordinates of a, α, c, γ, d, δ
  have hV_b : B.vertLine hAP b = line b c :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLbc (pair_subset_line b c (Or.inl rfl))
      (by change IsParallel (line b c) (line o w); rw [hline_ow]
          exact isParallel_symm hV₀.2.2)).symm
  have hH_b : B.horizLine hAP b = line a b :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLab (pair_subset_line a b (Or.inr rfl))
      (by change IsParallel (line a b) (line o u); rw [hline_ou]
          exact isParallel_symm hH₀.2.2)).symm
  have hV_a : B.vertLine hAP a = line a d :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLad (pair_subset_line a d (Or.inl rfl))
      (by change IsParallel (line a d) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLad hLbc hV₀.1 h5 (isParallel_symm hV₀.2.2))).symm
  have hH_c : B.horizLine hAP c = line c d :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLcd (pair_subset_line c d (Or.inl rfl))
      (by change IsParallel (line c d) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLcd hLab hH₀.1 (isParallel_symm h1)
            (isParallel_symm hH₀.2.2))).symm
  have hH_β : B.horizLine hAP β = line α β :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLαβ (pair_subset_line α β (Or.inr rfl))
      (by change IsParallel (line α β) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLαβ hLab hH₀.1
            (isParallel_symm (hAP.isParallel_trans hLab hLcd hLαβ h1 h2))
            (isParallel_symm hH₀.2.2))).symm
  have hV_β : B.vertLine hAP β = line β γ :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLβγ (pair_subset_line β γ (Or.inl rfl))
      (by change IsParallel (line β γ) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLβγ hLbc hV₀.1 (isParallel_symm h6)
            (isParallel_symm hV₀.2.2))).symm
  have hH_γ : B.horizLine hAP γ = line γ δ :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLγδ (pair_subset_line γ δ (Or.inl rfl))
      (by change IsParallel (line γ δ) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLγδ hLab hH₀.1
            (isParallel_symm (hAP.isParallel_trans hLab hLcd hLγδ h1
              (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3)))
            (isParallel_symm hH₀.2.2))).symm
  have ha_pt : (B.coordChart hAP).symm (x'U.1, B.eDiag hAP) = a := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · rfl
    · exact ((B.coordY_eq_iff hAP a (B.eDiag hAP)).mpr (by
        have hmem : a ∈ B.horizLine hAP b := hH_b.symm ▸ pair_subset_line a b (Or.inl rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]
        change B.diunit hAP ∈ B.horizLine hAP b; rw [hdiunit]
        exact (B.horizLine_spec hAP b).2.1)).symm
  have hα_pt : (B.coordChart hAP).symm (B.eDiag hAP, xU.1) = α := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP α (B.eDiag hAP)).mpr (by
        have hmem : α ∈ B.vertLine hAP b :=
          hV_b.symm ▸ (hbc ▸ pair_subset_line α δ (Or.inl rfl))
        rw [B.vertLine_eq_of_mem hAP hmem]
        change B.diunit hAP ∈ B.vertLine hAP b; rw [hdiunit]
        exact (B.vertLine_spec hAP b).2.1)).symm
    · exact ((B.coordY_eq_iff hAP α xD).mpr (by
        have hmem : α ∈ B.horizLine hAP β := hH_β.symm ▸ pair_subset_line α β (Or.inl rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP β).2.1)).symm
  have hc_pt : (B.coordChart hAP).symm (B.eDiag hAP, yU.1) = c := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP c (B.eDiag hAP)).mpr (by
        have hmem : c ∈ B.vertLine hAP b := hV_b.symm ▸ pair_subset_line b c (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]
        change B.diunit hAP ∈ B.vertLine hAP b; rw [hdiunit]
        exact (B.vertLine_spec hAP b).2.1)).symm
    · rfl
  have hγ_pt : (B.coordChart hAP).symm (xU.1, zU.1) = γ := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP γ xD).mpr (by
        have hmem : γ ∈ B.vertLine hAP β := hV_β.symm ▸ pair_subset_line β γ (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP β).2.1)).symm
    · rfl
  have hd_pt : (B.coordChart hAP).symm (x'U.1, yU.1) = d := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP d x'D).mpr (by
        have hmem : d ∈ B.vertLine hAP a := hV_a.symm ▸ pair_subset_line a d (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact B.coordX_mem_vertLine hAP a)).symm
    · exact ((B.coordY_eq_iff hAP d yD).mpr (by
        have hmem : d ∈ B.horizLine hAP c := hH_c.symm ▸ pair_subset_line c d (Or.inr rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact B.coordY_mem_horizLine hAP c)).symm
  have hδ_pt : (B.coordChart hAP).symm (B.eDiag hAP, zU.1) = δ := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP δ (B.eDiag hAP)).mpr (by
        have hmem : δ ∈ B.vertLine hAP b :=
          hV_b.symm ▸ (hbc ▸ pair_subset_line α δ (Or.inr rfl))
        rw [B.vertLine_eq_of_mem hAP hmem]
        change B.diunit hAP ∈ B.vertLine hAP b; rw [hdiunit]
        exact (B.vertLine_spec hAP b).2.1)).symm
    · exact ((B.coordY_eq_iff hAP δ zD).mpr (by
        have hmem : δ ∈ B.horizLine hAP γ := hH_γ.symm ▸ pair_subset_line γ δ (Or.inr rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact B.coordY_mem_horizLine hAP γ)).symm
  have hcond := ((dot_isLeftInversive_tfae hAP B).out 1 2).mp (hAll B)
  have hres : B.o ∈ line ((B.coordChart hAP).symm (x'U.1, yU.1))
      ((B.coordChart hAP).symm (B.eDiag hAP, zU.1)) :=
    hcond xU x'U yU zU
      (show B.o ∈ line ((B.coordChart hAP).symm (B.eDiag hAP, xU.1))
        ((B.coordChart hAP).symm (x'U.1, B.eDiag hAP)) by
        rw [hα_pt, ha_pt, line_comm]; exact ho_aα)
      (show B.o ∈ line ((B.coordChart hAP).symm (xU.1, zU.1))
        ((B.coordChart hAP).symm (B.eDiag hAP, yU.1)) by
        rw [hγ_pt, hc_pt, line_comm]; exact ho_cγ)
  rwa [hd_pt, hδ_pt] at hres

/-- Theorem 38.2.2: An affine space `X` is left-inversive-dot if and only if for every ternar
of `X`, its multiplicative loop `(R*, ·)` is left-inversive. -/
theorem isLeftInversiveDot_iff_forall_ternar_isLeftInversive (hAffSp : IsAffineSpace X) :
    IsLeftInversiveDot X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsLeftInversiveOp (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hLI P hP B
    exact dotUnit_isLeftInversive_of_isLeftInversiveDot
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)
      (hLI.subliner_of_isFlat hP.1) B
  · intro hAll o a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 hbc ho_ab ho_aα ho_bβ ho_cγ
    by_cases hab : a = b
    · subst hab
      have hcd : c = d := eq_of_isParallel_singleton' h1
      have hαβ : α = β := eq_of_isParallel_singleton' (hcd ▸ h2)
      have hγδ : γ = δ := eq_of_isParallel_singleton' (hαβ ▸ h3)
      subst hcd; subst hαβ; subst hγδ; exact ho_cγ
    by_cases had : a = d
    · subst had
      have hbc_eq : b = c := eq_of_isParallel_singleton' h5
      have hβγ : β = γ := eq_of_isParallel_singleton' (hbc_eq ▸ h6)
      have hαδ : α = δ := eq_of_isParallel_singleton' (hβγ ▸ h7)
      subst hbc_eq; subst hβγ; subst hαδ; exact ho_aα
    have hcd : c ≠ d := fun h => hab (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h1)))
    have hαβ : α ≠ β := fun h => hcd (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h2)))
    have hγδ : γ ≠ δ := fun h => hαβ (eq_of_isParallel_singleton' (isParallel_symm (h ▸ h3)))
    have hPA := isProaffine_of_isAffine hAffSp.isAffine
    have hReg := hAffSp.isRegular
    have hnot_ab_ad : ¬ IsParallel (line a b) (line a d) := fun h =>
      h4 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨γ, δ, hγδ, rfl⟩ ⟨a, b, hab, rfl⟩ ⟨a, d, had, rfl⟩
        (isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩ ⟨γ, δ, hγδ, rfl⟩ h1
          (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨c, d, hcd, rfl⟩ ⟨α, β, hαβ, rfl⟩ ⟨γ, δ, hγδ, rfl⟩ h2 h3))) h)
    have hd_not_ab : d ∉ line a b := fun hd_mem =>
      hnot_ab_ad (by
        rw [IsLine.line_eq ⟨a, b, hab, rfl⟩ (pair_subset_line a b (Or.inl rfl)) hd_mem had]
        exact isParallel_refl _)
    let P : Set X := flatHull (insert d (line a b))
    have hP : IsPlane P := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hd_not_ab
    have haP : a ∈ P := subset_flatHull _ (Or.inr (pair_subset_line a b (Or.inl rfl)))
    have hbP : b ∈ P := subset_flatHull _ (Or.inr (pair_subset_line a b (Or.inr rfl)))
    have hdP : d ∈ P := subset_flatHull _ (Or.inl rfl)
    have hcP : c ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h5) haP hdP hbP
    have hαP : α ∈ P := hP.1 b hbP c hcP (hbc ▸ pair_subset_line α δ (Or.inl rfl))
    have hδP : δ ∈ P := hP.1 b hbP c hcP (hbc ▸ pair_subset_line α δ (Or.inr rfl))
    have hβP : β ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h2) hcP hdP hαP
    have hγP : γ ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h6) hbP hcP hβP
    have hoP : o ∈ P := hP.1 a haP α hαP ho_aα
    have hLIP : IsLeftInversiveDot P :=
      isLeftInversiveDot_of_forall_ternar_isLeftInversive_plane
        (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) (hAll P hP)
    have hbcP : line (⟨b, hbP⟩ : P) ⟨c, hcP⟩ = line ⟨α, hαP⟩ ⟨δ, hδP⟩ := by
      ext ⟨z, hz⟩; exact Set.ext_iff.mp hbc z
    exact hLIP ⟨o, hoP⟩ ⟨a, haP⟩ ⟨b, hbP⟩ ⟨c, hcP⟩ ⟨d, hdP⟩ ⟨α, hαP⟩ ⟨β, hβP⟩ ⟨γ, hγP⟩ ⟨δ, hδP⟩
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h1)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h2)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h3)
      (fun h => h4 ((isParallel_subliner_iff hP.1 _ _ _ _).mp h))
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h5)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h6)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h7)
      hbcP ho_ab ho_aα ho_bβ ho_cγ

/-- Corollary 38.2.4: Every left-inversive-dot affine space is invertible-dot. -/
theorem isInvertibleDot_of_isLeftInversiveDot (hAffSp : IsAffineSpace X)
    (hLI : IsLeftInversiveDot X) : IsInvertibleDot X := by
  rw [isInvertibleDot_iff_forall_ternar_isInvertible hAffSp]
  intro P hP B
  have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hLoop := B.dotUnit_isLoop hAP
  exact isInvertibleOp_of_left_or_right_inversive (fun x => ⟨(hLoop.1 x).2, (hLoop.1 x).1⟩)
    (Or.inl ((isLeftInversiveDot_iff_forall_ternar_isLeftInversive hAffSp).mp hLI P hP B))

/-! ### Right-inversive-dot affine spaces (§38.2) -/

/-- Definition 38.2.5: An affine liner `X` is *right-inversive-dot* if for every line `D ⊆ X`
and points `o, a, c, α, γ ∈ D` and `b, d, β, δ ∈ X \ D` with
`line a b ∥ line c d ∥ line α β ∥ line γ δ ∦ line a d ∥ line b c ∥ line β γ ∥ line α δ`
and `o ∈ line b β`, we have `o ∈ line d δ`. -/
def IsRightInversiveDot (X : Type u) [Liner X] : Prop :=
  ∀ (D : Set X) (_hD : IsLine D) (o a c α γ b d β δ : X),
    o ∈ D → a ∈ D → c ∈ D → α ∈ D → γ ∈ D →
    b ∉ D → d ∉ D → β ∉ D → δ ∉ D →
    IsParallel (line a b) (line c d) →
    IsParallel (line c d) (line α β) →
    IsParallel (line α β) (line γ δ) →
    ¬ IsParallel (line γ δ) (line a d) →
    IsParallel (line a d) (line b c) →
    IsParallel (line b c) (line β γ) →
    IsParallel (line β γ) (line α δ) →
    o ∈ line b β →
    o ∈ line d δ

lemma IsRightInversiveDot.subliner_of_isFlat (hRI : IsRightInversiveDot X)
    {F : Set X} (hF : IsFlat F) : IsRightInversiveDot F := by
  intro D hD o a c α γ b d β δ ho ha hc hα hγ hb hd hβ hδ h1 h2 h3 h4 h5 h6 h7 ho_bβ
  rw [isParallel_subliner_iff hF] at h1 h2 h3 h4 h5 h6 h7
  obtain ⟨p, q, hpq, rfl⟩ := hD
  have hD' : IsLine (line p.1 q.1 : Set X) := ⟨p.1, q.1, fun h => hpq (Subtype.ext h), rfl⟩
  exact hRI (line p.1 q.1) hD' o.1 a.1 c.1 α.1 γ.1 b.1 d.1 β.1 δ.1
    ho ha hc hα hγ hb hd hβ hδ h1 h2 h3 h4 h5 h6 h7 ho_bβ

private lemma dotUnit_isRightInversive_of_isRightInversiveDot (hAP : IsAffinePlane X)
    (hRI : IsRightInversiveDot X) (B : AffineBase X) :
    IsRightInversiveOp (B.dotUnit hAP) := by
  let pt : B.diag hAP × B.diag hAP → X := (B.coordChart hAP).symm
  refine ((dot_isRightInversive_tfae hAP B).out 1 3).mpr ?_
  intro a b α β ho_ab
  by_cases hab : a = b
  · subst hab
    have hpt : pt (a.1, a.1) = a.1.1 :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP a.1).symm
    have hαβ : α = β := by
      have hne : B.o ≠ a.1.1 := fun h => a.2 (Subtype.ext h.symm)
      have hdiag : line (pt (a.1, a.1)) (pt (α.1, β.1)) = B.diag hAP := by
        have hne' : B.o ≠ pt (a.1, a.1) := by rw [hpt]; exact hne
        have h1 : line B.o (pt (a.1, a.1)) = line (pt (a.1, a.1)) (pt (α.1, β.1)) :=
          line_eq_of_mem ho_ab (pair_subset_line (pt (a.1, a.1)) (pt (α.1, β.1)) (Or.inl rfl)) hne'
        rw [← h1, hpt]
        exact IsLine.line_eq (B.isLine_diag hAP) (B.o_mem_diag hAP) a.1.2 hne
      have hmem : pt (α.1, β.1) ∈ B.diag hAP :=
        hdiag.subset (pair_subset_line (pt (a.1, a.1)) (pt (α.1, β.1)) (Or.inr rfl))
      have hc := B.coordChart_diag hAP ⟨pt (α.1, β.1), hmem⟩
      have hc2 : B.coordChart hAP (pt (α.1, β.1)) = (α.1, β.1) :=
        (B.coordChart hAP).apply_symm_apply (α.1, β.1)
      rw [hc] at hc2
      exact Subtype.ext ((congrArg Prod.fst hc2).symm.trans (congrArg Prod.snd hc2))
    subst hαβ; exact ho_ab
  by_cases hαβ : α = β
  · subst hαβ
    have hpt : pt (α.1, α.1) = α.1.1 :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP α.1).symm
    have hne : B.o ≠ α.1.1 := fun h => α.2 (Subtype.ext h.symm)
    have hdiag : line (pt (a.1, b.1)) (pt (α.1, α.1)) = B.diag hAP := by
      have hne' : B.o ≠ pt (α.1, α.1) := by rw [hpt]; exact hne
      have h1 : line B.o (pt (α.1, α.1)) = line (pt (a.1, b.1)) (pt (α.1, α.1)) :=
        line_eq_of_mem ho_ab (pair_subset_line (pt (a.1, b.1)) (pt (α.1, α.1)) (Or.inr rfl)) hne'
      rw [← h1, hpt]
      exact IsLine.line_eq (B.isLine_diag hAP) (B.o_mem_diag hAP) α.1.2 hne
    have hmem : pt (a.1, b.1) ∈ B.diag hAP :=
      hdiag.subset (pair_subset_line (pt (a.1, b.1)) (pt (α.1, α.1)) (Or.inl rfl))
    have hc := B.coordChart_diag hAP ⟨pt (a.1, b.1), hmem⟩
    have hc2 : B.coordChart hAP (pt (a.1, b.1)) = (a.1, b.1) :=
      (B.coordChart hAP).apply_symm_apply (a.1, b.1)
    rw [hc] at hc2
    exact False.elim (hab (Subtype.ext ((congrArg Prod.fst hc2).symm.trans
      (congrArg Prod.snd hc2))))
  have hmem_not_diag : ∀ u v : B.diag hAP, u ≠ v → pt (u, v) ∉ B.diag hAP := by
    intro u v huv hmem
    have hc := B.coordChart_diag hAP ⟨pt (u, v), hmem⟩
    have hc2 : B.coordChart hAP (pt (u, v)) = (u, v) := (B.coordChart hAP).apply_symm_apply (u, v)
    rw [hc] at hc2
    exact huv ((congrArg Prod.fst hc2).symm.trans (congrArg Prod.snd hc2))
  have ha_ne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hα_ne : α.1 ≠ β.1 := fun h => hαβ (Subtype.ext h)
  have hl_ab : line a.1.1 (pt (a.1, b.1)) = B.vertLine hAP a.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP a.1.1).1 (B.vertLine_spec hAP a.1.1).2.1
      (B.fromCoord_spec hAP (a.1, b.1)).1 (fun h => hmem_not_diag a.1 b.1 ha_ne (h ▸ a.1.2))
  have hl_cd : line b.1.1 (pt (b.1, a.1)) = B.vertLine hAP b.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP b.1.1).1 (B.vertLine_spec hAP b.1.1).2.1
      (B.fromCoord_spec hAP (b.1, a.1)).1
      (fun h => hmem_not_diag b.1 a.1 ha_ne.symm (h ▸ b.1.2))
  have hl_αβ : line α.1.1 (pt (α.1, β.1)) = B.vertLine hAP α.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP α.1.1).1 (B.vertLine_spec hAP α.1.1).2.1
      (B.fromCoord_spec hAP (α.1, β.1)).1 (fun h => hmem_not_diag α.1 β.1 hα_ne (h ▸ α.1.2))
  have hl_γδ : line β.1.1 (pt (β.1, α.1)) = B.vertLine hAP β.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP β.1.1).1 (B.vertLine_spec hAP β.1.1).2.1
      (B.fromCoord_spec hAP (β.1, α.1)).1
      (fun h => hmem_not_diag β.1 α.1 hα_ne.symm (h ▸ β.1.2))
  have hl_ad : line a.1.1 (pt (b.1, a.1)) = B.horizLine hAP a.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP a.1.1).1 (B.horizLine_spec hAP a.1.1).2.1
      (B.fromCoord_spec hAP (b.1, a.1)).2
      (fun h => hmem_not_diag b.1 a.1 ha_ne.symm (h ▸ a.1.2))
  have hl_bc : line (pt (a.1, b.1)) b.1.1 = B.horizLine hAP b.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP b.1.1).1 (B.fromCoord_spec hAP (a.1, b.1)).2
      (B.horizLine_spec hAP b.1.1).2.1 (fun h => hmem_not_diag a.1 b.1 ha_ne (h.symm ▸ b.1.2))
  have hl_βγ : line (pt (α.1, β.1)) β.1.1 = B.horizLine hAP β.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP β.1.1).1 (B.fromCoord_spec hAP (α.1, β.1)).2
      (B.horizLine_spec hAP β.1.1).2.1 (fun h => hmem_not_diag α.1 β.1 hα_ne (h.symm ▸ β.1.2))
  have hl_αδ : line α.1.1 (pt (β.1, α.1)) = B.horizLine hAP α.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP α.1.1).1 (B.horizLine_spec hAP α.1.1).2.1
      (B.fromCoord_spec hAP (β.1, α.1)).2
      (fun h => hmem_not_diag β.1 α.1 hα_ne.symm (h ▸ α.1.2))
  refine hRI (B.diag hAP) (B.isLine_diag hAP) B.o a.1.1 b.1.1 α.1.1 β.1.1
    (pt (a.1, b.1)) (pt (b.1, a.1)) (pt (α.1, β.1)) (pt (β.1, α.1))
    (B.o_mem_diag hAP) a.1.2 b.1.2 α.1.2 β.1.2
    (hmem_not_diag a.1 b.1 ha_ne) (hmem_not_diag b.1 a.1 ha_ne.symm)
    (hmem_not_diag α.1 β.1 hα_ne) (hmem_not_diag β.1 α.1 hα_ne.symm)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ho_ab
  · rw [hl_ab, hl_cd]
    exact hAP.isParallel_trans (B.vertLine_spec hAP a.1.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP b.1.1).1 (B.vertLine_spec hAP a.1.1).2.2
      (isParallel_symm (B.vertLine_spec hAP b.1.1).2.2)
  · rw [hl_cd, hl_αβ]
    exact hAP.isParallel_trans (B.vertLine_spec hAP b.1.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP α.1.1).1 (B.vertLine_spec hAP b.1.1).2.2
      (isParallel_symm (B.vertLine_spec hAP α.1.1).2.2)
  · rw [hl_αβ, hl_γδ]
    exact hAP.isParallel_trans (B.vertLine_spec hAP α.1.1).1 B.isLine_vertAxis
      (B.vertLine_spec hAP β.1.1).1 (B.vertLine_spec hAP α.1.1).2.2
      (isParallel_symm (B.vertLine_spec hAP β.1.1).2.2)
  · rw [hl_γδ, hl_ad]
    exact B.not_isParallel_vertLine_horizLine hAP β.1.1 a.1.1
  · rw [hl_ad, hl_bc]
    exact hAP.isParallel_trans (B.horizLine_spec hAP a.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP b.1.1).1 (B.horizLine_spec hAP a.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP b.1.1).2.2)
  · rw [hl_bc, hl_βγ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP b.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP β.1.1).1 (B.horizLine_spec hAP b.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP β.1.1).2.2)
  · rw [hl_βγ, hl_αδ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP β.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP α.1.1).1 (B.horizLine_spec hAP β.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP α.1.1).2.2)

private lemma isRightInversiveDot_of_forall_ternar_isRightInversive_plane (hAP : IsAffinePlane X)
    (hAll : ∀ (B : AffineBase X), IsRightInversiveOp (B.dotUnit hAP)) :
    IsRightInversiveDot X := by
  intro D hD o a c α γ b d β δ ho ha hc hα hγ hb hd hβ hδ h1 h2 h3 h4 h5 h6 h7 ho_bβ
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have hcd : c ≠ d := fun h => hd (h ▸ hc)
  have hαβ : α ≠ β := fun h => hβ (h ▸ hα)
  have hγδ : γ ≠ δ := fun h => hδ (h ▸ hγ)
  have had : a ≠ d := fun h => hd (h ▸ ha)
  have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
  have hβγ : β ≠ γ := fun h => hβ (h ▸ hγ)
  have hαδ : α ≠ δ := fun h => hδ (h ▸ hα)
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hLcd : IsLine (line c d) := ⟨c, d, hcd, rfl⟩
  have hLαβ : IsLine (line α β) := ⟨α, β, hαβ, rfl⟩
  have hLγδ : IsLine (line γ δ) := ⟨γ, δ, hγδ, rfl⟩
  have hLad : IsLine (line a d) := ⟨a, d, had, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have hLβγ : IsLine (line β γ) := ⟨β, γ, hβγ, rfl⟩
  have hLαδ : IsLine (line α δ) := ⟨α, δ, hαδ, rfl⟩
  have hnot_ab_ad : ¬ IsParallel (line a b) (line a d) := fun h =>
    h4 (hAP.isParallel_trans hLγδ hLab hLad
      (isParallel_symm (hAP.isParallel_trans hLab hLcd hLγδ h1
        (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3))) h)
  have hbβ : b ≠ β := fun h => hb (h ▸ (by
    rw [h, line_self] at ho_bβ; exact (Set.mem_singleton_iff.mp ho_bβ) ▸ ho))
  have hnot_ab_D : ¬ IsParallel (line a b) D := fun h =>
    hb ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_of_isLine hD)
      ⟨a, pair_subset_line a b (Or.inl rfl), ha⟩).mp h ▸ pair_subset_line a b (Or.inr rfl))
  have hnot_ad_D : ¬ IsParallel (line a d) D := fun h =>
    hd ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_of_isLine hD)
      ⟨a, pair_subset_line a d (Or.inl rfl), ha⟩).mp h ▸ pair_subset_line a d (Or.inr rfl))
  -- Handle degenerate cases where o ∈ {a, c, α, γ}
  by_cases hoa : o = a
  · subst hoa
    have hβ_ab : β ∈ line o b := by
      have := line_eq_of_mem ho_bβ (pair_subset_line b β (Or.inl rfl)) hab
      rw [this]; exact pair_subset_line b β (Or.inr rfl)
    have heq_αβ : line α β = line o b :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line α β) (isFlat_line o b)
        ⟨β, pair_subset_line α β (Or.inr rfl), hβ_ab⟩).mp
        (isParallel_symm (hAP.isParallel_trans hLab hLcd hLαβ h1 h2))
    have hαo : α = o :=
      (hAP.existsUnique_inter_of_not_isParallel hLab hD hnot_ab_D).unique
        ⟨heq_αβ ▸ pair_subset_line α β (Or.inl rfl), hα⟩
        ⟨pair_subset_line o b (Or.inl rfl), ho⟩
    subst hαo
    have heq_αδ : line α δ = line α d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line α δ) (isFlat_line α d)
        ⟨α, pair_subset_line α δ (Or.inl rfl), pair_subset_line α d (Or.inl rfl)⟩).mp
        (isParallel_symm (hAP.isParallel_trans hLad hLbc hLαδ h5
          (hAP.isParallel_trans hLbc hLβγ hLαδ h6 h7)))
    have hdδ : d ≠ δ := by
      rintro rfl
      have hγc : γ = c :=
        (hAP.existsUnique_inter_of_not_isParallel hLcd hD (fun h =>
          hnot_ab_D (hAP.isParallel_trans hLab hLcd hD h1 h))).unique
          ⟨(isParallel_iff_eq_of_inter_nonempty (isFlat_line γ d) (isFlat_line c d)
            ⟨d, pair_subset_line γ d (Or.inr rfl), pair_subset_line c d (Or.inr rfl)⟩).mp
            (isParallel_symm (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3)) ▸
            pair_subset_line γ d (Or.inl rfl), hγ⟩
          ⟨pair_subset_line c d (Or.inl rfl), hc⟩
      subst hγc
      have heq_βc : line β γ = line b γ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line β γ) (isFlat_line b γ)
          ⟨γ, pair_subset_line β γ (Or.inr rfl), pair_subset_line b γ (Or.inr rfl)⟩).mp
          (isParallel_symm h6)
      exact hbβ ((hAP.existsUnique_inter_of_not_isParallel hLab hLbc (fun h =>
        hnot_ab_ad (hAP.isParallel_trans hLab hLbc hLad h (isParallel_symm h5)))).unique
        ⟨pair_subset_line α b (Or.inr rfl), pair_subset_line b γ (Or.inl rfl)⟩
        ⟨hβ_ab, heq_βc ▸ pair_subset_line β γ (Or.inl rfl)⟩)
    rw [IsLine.line_eq hLad (pair_subset_line α d (Or.inr rfl))
      (heq_αδ ▸ pair_subset_line α δ (Or.inr rfl)) hdδ]
    exact pair_subset_line α d (Or.inl rfl)
  by_cases hoc : o = c
  · subst hoc
    have hβ_bc : β ∈ line b o := by
      have := line_eq_of_mem (pair_subset_line b β (Or.inl rfl)) ho_bβ hbc
      rw [this]; exact pair_subset_line b β (Or.inr rfl)
    have heq_βγ : line β γ = line b o :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line β γ) (isFlat_line b o)
        ⟨β, pair_subset_line β γ (Or.inl rfl), hβ_bc⟩).mp (isParallel_symm h6)
    have hnot_bc_D : ¬ IsParallel (line b o) D := fun h =>
      hnot_ad_D (hAP.isParallel_trans hLad hLbc hD h5 h)
    have hγo : γ = o :=
      (hAP.existsUnique_inter_of_not_isParallel hLbc hD hnot_bc_D).unique
        ⟨heq_βγ ▸ pair_subset_line β γ (Or.inr rfl), hγ⟩
        ⟨pair_subset_line b o (Or.inr rfl), ho⟩
    subst hγo
    have heq_γδ : line γ δ = line γ d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line γ δ) (isFlat_line γ d)
        ⟨γ, pair_subset_line γ δ (Or.inl rfl), pair_subset_line γ d (Or.inl rfl)⟩).mp
        (isParallel_symm (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3))
    have hdδ : d ≠ δ := by
      rintro rfl
      have heq_αd : line α d = line a d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line α d) (isFlat_line a d)
          ⟨d, pair_subset_line α d (Or.inr rfl), pair_subset_line a d (Or.inr rfl)⟩).mp
          (isParallel_symm (hAP.isParallel_trans hLad hLbc hLαδ h5
            (hAP.isParallel_trans hLbc hLβγ hLαδ h6 h7)))
      have hαa : α = a :=
        (hAP.existsUnique_inter_of_not_isParallel hLad hD hnot_ad_D).unique
          ⟨heq_αd ▸ pair_subset_line α d (Or.inl rfl), hα⟩
          ⟨pair_subset_line a d (Or.inl rfl), ha⟩
      subst hαa
      have heq_aβ : line α β = line α b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line α β) (isFlat_line α b)
          ⟨α, pair_subset_line α β (Or.inl rfl), pair_subset_line α b (Or.inl rfl)⟩).mp
          (isParallel_symm (hAP.isParallel_trans hLab hLcd hLαβ h1 h2))
      exact hbβ ((hAP.existsUnique_inter_of_not_isParallel hLab hLbc (fun h =>
        hnot_ab_ad (hAP.isParallel_trans hLab hLbc hLad h (isParallel_symm h5)))).unique
        ⟨pair_subset_line α b (Or.inr rfl), pair_subset_line b γ (Or.inl rfl)⟩
        ⟨heq_aβ ▸ pair_subset_line α β (Or.inr rfl), hβ_bc⟩)
    rw [IsLine.line_eq hLcd (pair_subset_line γ d (Or.inr rfl))
      (heq_γδ ▸ pair_subset_line γ δ (Or.inr rfl)) hdδ]
    exact pair_subset_line γ d (Or.inl rfl)
  by_cases hoα : o = α
  · subst hoα
    have hb_αβ : b ∈ line o β := by
      have := line_eq_of_mem ho_bβ (pair_subset_line b β (Or.inr rfl)) hαβ
      rw [this]; exact pair_subset_line b β (Or.inl rfl)
    have heq_ab : line a b = line o β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line o β)
        ⟨b, pair_subset_line a b (Or.inr rfl), hb_αβ⟩).mp
        (hAP.isParallel_trans hLab hLcd hLαβ h1 h2)
    have hao : a = o :=
      (hAP.existsUnique_inter_of_not_isParallel hLαβ hD (fun h =>
        hnot_ab_D (hAP.isParallel_trans hLab hLαβ hD
          (hAP.isParallel_trans hLab hLcd hLαβ h1 h2) h))).unique
        ⟨heq_ab ▸ pair_subset_line a b (Or.inl rfl), ha⟩
        ⟨pair_subset_line o β (Or.inl rfl), ho⟩
    exact False.elim (hoa hao.symm)
  by_cases hoγ : o = γ
  · subst hoγ
    have hb_βγ : b ∈ line β o := by
      have := line_eq_of_mem (pair_subset_line b β (Or.inr rfl)) ho_bβ hβγ
      rw [this]; exact pair_subset_line b β (Or.inl rfl)
    have heq_bc : line b c = line β o :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line β o)
        ⟨b, pair_subset_line b c (Or.inl rfl), hb_βγ⟩).mp h6
    have hco : c = o :=
      (hAP.existsUnique_inter_of_not_isParallel hLβγ hD (fun h =>
        hnot_ad_D (hAP.isParallel_trans hLad hLbc hD h5
          (hAP.isParallel_trans hLbc hLβγ hD h6 h)))).unique
        ⟨heq_bc ▸ pair_subset_line b c (Or.inr rfl), hc⟩
        ⟨pair_subset_line β o (Or.inr rfl), ho⟩
    exact False.elim (hoc hco.symm)
  -- Construct affine base uow with o as origin and a as diunit (so diag = D)
  let H₀ := parallelThrough hAP hLad o
  let V₀ := parallelThrough hAP hLab o
  have hH₀ := parallelThrough_spec hAP hLad o
  have hV₀ := parallelThrough_spec hAP hLab o
  have hnot_H₀_ab : ¬ IsParallel H₀ (line a b) := fun h =>
    hnot_ab_ad (hAP.isParallel_trans hLab hH₀.1 hLad (isParallel_symm h) hH₀.2.2)
  have hnot_V₀_ad : ¬ IsParallel V₀ (line a d) := fun h =>
    hnot_ab_ad (hAP.isParallel_trans hLab hV₀.1 hLad (isParallel_symm hV₀.2.2) h)
  obtain ⟨u, huH₀, huab⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hH₀.1 hLab hnot_H₀_ab).exists
  obtain ⟨w, hwV₀, hwad⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hV₀.1 hLad hnot_V₀_ad).exists
  have hou : o ≠ u := fun h => by
    have ho_ab : o ∈ line a b := h ▸ huab
    exact hoa ((hAP.existsUnique_inter_of_not_isParallel hLab hD hnot_ab_D).unique
      ⟨ho_ab, ho⟩ ⟨pair_subset_line a b (Or.inl rfl), ha⟩)
  have how : o ≠ w := fun h => by
    have ho_ad : o ∈ line a d := h ▸ hwad
    exact hoa ((hAP.existsUnique_inter_of_not_isParallel hLad hD hnot_ad_D).unique
      ⟨ho_ad, ho⟩ ⟨pair_subset_line a d (Or.inl rfl), ha⟩)
  have hline_ou : line o u = H₀ := IsLine.line_eq hH₀.1 hH₀.2.1 huH₀ hou
  have hline_ow : line o w = V₀ := IsLine.line_eq hV₀.1 hV₀.2.1 hwV₀ how
  have hw_not_ou : w ∉ line o u := fun hw => by
    rw [hline_ou] at hw
    have heq := IsLine.line_eq hH₀.1 hH₀.2.1 hw how
    rw [hline_ow] at heq
    exact hnot_V₀_ad (heq ▸ hH₀.2.2)
  have htri : IsTriangle u o w := by
    have hP : IsPlane (flatHull ({u, o, w} : Set X)) := by
      have : ({u, o, w} : Set X) = insert w {o, u} := by ext z; simp [or_comm, or_left_comm]
      rw [this, ← flatHull_insert_flatHull, flatHull_pair]
      exact isPlane_flatHull_insert ⟨o, u, hou, rfl⟩ hw_not_ou
    simpa [IsTriangle, rank_flatHull] using hP.2
  let B : AffineBase X := ⟨u, o, w, htri⟩
  have hua : u ≠ a := fun h => by
    have haH₀ : a ∈ H₀ := h ▸ huH₀
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hH₀.1) (isFlat_line a d)
      ⟨a, haH₀, pair_subset_line a d (Or.inl rfl)⟩).mp hH₀.2.2
    exact hoa ((hAP.existsUnique_inter_of_not_isParallel hLad hD hnot_ad_D).unique
      ⟨heq ▸ hH₀.2.1, ho⟩ ⟨pair_subset_line a d (Or.inl rfl), ha⟩)
  have hwa : w ≠ a := fun h => by
    have haV₀ : a ∈ V₀ := h ▸ hwV₀
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hV₀.1) (isFlat_line a b)
      ⟨a, haV₀, pair_subset_line a b (Or.inl rfl)⟩).mp hV₀.2.2
    exact hoa ((hAP.existsUnique_inter_of_not_isParallel hLab hD hnot_ab_D).unique
      ⟨heq ▸ hV₀.2.1, ho⟩ ⟨pair_subset_line a b (Or.inl rfl), ha⟩)
  have hpara_a : IsParallelogram B.u B.o B.w a := by
    have hl_ua : line u a = line a b :=
      IsLine.line_eq hLab huab (pair_subset_line a b (Or.inl rfl)) hua
    have hl_wa : line w a = line a d :=
      IsLine.line_eq hLad hwad (pair_subset_line a d (Or.inl rfl)) hwa
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [line_comm u o, hline_ou, hl_wa]; exact hH₀.2.2
    · intro heq; rw [line_comm u o, hline_ou, hl_wa] at heq
      exact hoa ((hAP.existsUnique_inter_of_not_isParallel hLad hD hnot_ad_D).unique
        ⟨heq ▸ hH₀.2.1, ho⟩ ⟨pair_subset_line a d (Or.inl rfl), ha⟩)
    · rw [hline_ow, hl_ua]; exact hV₀.2.2
    · intro heq; rw [hline_ow, hl_ua] at heq
      exact hoa ((hAP.existsUnique_inter_of_not_isParallel hLab hD hnot_ab_D).unique
        ⟨heq ▸ hV₀.2.1, ho⟩ ⟨pair_subset_line a b (Or.inl rfl), ha⟩)
  have hdiunit : B.diunit hAP = a := ((B.existsUnique_diunit hAP).unique hpara_a
    (B.isParallelogram_diunit hAP)).symm
  have hdiag_eq : B.diag hAP = D := by
    change line o (B.diunit hAP) = D
    rw [hdiunit]; exact IsLine.line_eq hD ho ha hoa
  let aU : B.diagUnits hAP := ⟨⟨a, hdiag_eq.symm ▸ ha⟩, fun h => hoa (congrArg Subtype.val h).symm⟩
  let cU : B.diagUnits hAP := ⟨⟨c, hdiag_eq.symm ▸ hc⟩, fun h => hoc (congrArg Subtype.val h).symm⟩
  let αU : B.diagUnits hAP := ⟨⟨α, hdiag_eq.symm ▸ hα⟩, fun h => hoα (congrArg Subtype.val h).symm⟩
  let γU : B.diagUnits hAP := ⟨⟨γ, hdiag_eq.symm ▸ hγ⟩, fun h => hoγ (congrArg Subtype.val h).symm⟩
  have hV_a : B.vertLine hAP a = line a b :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLab (pair_subset_line a b (Or.inl rfl))
      (by change IsParallel (line a b) (line o w); rw [hline_ow]
          exact isParallel_symm hV₀.2.2)).symm
  have hV_c : B.vertLine hAP c = line c d :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLcd (pair_subset_line c d (Or.inl rfl))
      (by change IsParallel (line c d) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLcd hLab hV₀.1 (isParallel_symm h1)
            (isParallel_symm hV₀.2.2))).symm
  have hV_α : B.vertLine hAP α = line α β :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLαβ (pair_subset_line α β (Or.inl rfl))
      (by change IsParallel (line α β) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLαβ hLab hV₀.1
            (isParallel_symm (hAP.isParallel_trans hLab hLcd hLαβ h1 h2))
            (isParallel_symm hV₀.2.2))).symm
  have hV_γ : B.vertLine hAP γ = line γ δ :=
    (parallelThrough_unique hAP B.isLine_vertAxis hLγδ (pair_subset_line γ δ (Or.inl rfl))
      (by change IsParallel (line γ δ) (line o w); rw [hline_ow]
          exact hAP.isParallel_trans hLγδ hLab hV₀.1
            (isParallel_symm (hAP.isParallel_trans hLab hLcd hLγδ h1
              (hAP.isParallel_trans hLcd hLαβ hLγδ h2 h3)))
            (isParallel_symm hV₀.2.2))).symm
  have hH_a : B.horizLine hAP a = line a d :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLad (pair_subset_line a d (Or.inl rfl))
      (by change IsParallel (line a d) (line o u); rw [hline_ou]
          exact isParallel_symm hH₀.2.2)).symm
  have hH_c : B.horizLine hAP c = line b c :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLbc (pair_subset_line b c (Or.inr rfl))
      (by change IsParallel (line b c) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLbc hLad hH₀.1 (isParallel_symm h5)
            (isParallel_symm hH₀.2.2))).symm
  have hH_γ : B.horizLine hAP γ = line β γ :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLβγ (pair_subset_line β γ (Or.inr rfl))
      (by change IsParallel (line β γ) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLβγ hLad hH₀.1
            (isParallel_symm (hAP.isParallel_trans hLad hLbc hLβγ h5 h6))
            (isParallel_symm hH₀.2.2))).symm
  have hH_α : B.horizLine hAP α = line α δ :=
    (parallelThrough_unique hAP B.isLine_horizAxis hLαδ (pair_subset_line α δ (Or.inl rfl))
      (by change IsParallel (line α δ) (line o u); rw [hline_ou]
          exact hAP.isParallel_trans hLαδ hLad hH₀.1
            (isParallel_symm (hAP.isParallel_trans hLad hLbc hLαδ h5
              (hAP.isParallel_trans hLbc hLβγ hLαδ h6 h7)))
            (isParallel_symm hH₀.2.2))).symm
  have hb_pt : (B.coordChart hAP).symm (aU.1, cU.1) = b := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP b aU.1).mpr (by
        have hmem : b ∈ B.vertLine hAP a := hV_a.symm ▸ pair_subset_line a b (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP a).2.1)).symm
    · exact ((B.coordY_eq_iff hAP b cU.1).mpr (by
        have hmem : b ∈ B.horizLine hAP c := hH_c.symm ▸ pair_subset_line b c (Or.inl rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP c).2.1)).symm
  have hd_pt : (B.coordChart hAP).symm (cU.1, aU.1) = d := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP d cU.1).mpr (by
        have hmem : d ∈ B.vertLine hAP c := hV_c.symm ▸ pair_subset_line c d (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP c).2.1)).symm
    · exact ((B.coordY_eq_iff hAP d aU.1).mpr (by
        have hmem : d ∈ B.horizLine hAP a := hH_a.symm ▸ pair_subset_line a d (Or.inr rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP a).2.1)).symm
  have hβ_pt : (B.coordChart hAP).symm (αU.1, γU.1) = β := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP β αU.1).mpr (by
        have hmem : β ∈ B.vertLine hAP α := hV_α.symm ▸ pair_subset_line α β (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP α).2.1)).symm
    · exact ((B.coordY_eq_iff hAP β γU.1).mpr (by
        have hmem : β ∈ B.horizLine hAP γ := hH_γ.symm ▸ pair_subset_line β γ (Or.inl rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP γ).2.1)).symm
  have hδ_pt : (B.coordChart hAP).symm (γU.1, αU.1) = δ := by
    apply (B.coordChart hAP).symm_apply_eq.mpr
    apply Prod.ext
    · exact ((B.coordX_eq_iff hAP δ γU.1).mpr (by
        have hmem : δ ∈ B.vertLine hAP γ := hV_γ.symm ▸ pair_subset_line γ δ (Or.inr rfl)
        rw [B.vertLine_eq_of_mem hAP hmem]; exact (B.vertLine_spec hAP γ).2.1)).symm
    · exact ((B.coordY_eq_iff hAP δ αU.1).mpr (by
        have hmem : δ ∈ B.horizLine hAP α := hH_α.symm ▸ pair_subset_line α δ (Or.inr rfl)
        rw [B.horizLine_eq_of_mem hAP hmem]; exact (B.horizLine_spec hAP α).2.1)).symm
  have hcond := ((dot_isRightInversive_tfae hAP B).out 1 3).mp (hAll B)
  have hres : B.o ∈ line ((B.coordChart hAP).symm (cU.1, aU.1))
      ((B.coordChart hAP).symm (γU.1, αU.1)) :=
    hcond aU cU αU γU
      (show B.o ∈ line ((B.coordChart hAP).symm (aU.1, cU.1))
        ((B.coordChart hAP).symm (αU.1, γU.1)) by
        rw [hb_pt, hβ_pt]; exact ho_bβ)
  rwa [hd_pt, hδ_pt] at hres

/-- Theorem 38.2.6: An affine space `X` is right-inversive-dot if and only if for every ternar
of `X`, its multiplicative loop `(R*, ·)` is right-inversive. -/
theorem isRightInversiveDot_iff_forall_ternar_isRightInversive (hAffSp : IsAffineSpace X) :
    IsRightInversiveDot X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsRightInversiveOp (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hRI P hP B
    exact dotUnit_isRightInversive_of_isRightInversiveDot
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)
      (hRI.subliner_of_isFlat hP.1) B
  · intro hAll D hD o a c α γ b d β δ ho ha hc hα hγ hb hd hβ hδ h1 h2 h3 h4 h5 h6 h7 ho_bβ
    let P : Set X := flatHull (insert b D)
    have hP : IsPlane P := isPlane_flatHull_insert hD hb
    have hDP : D ⊆ P := fun z hz => subset_flatHull _ (Or.inr hz)
    have hoP : o ∈ P := hDP ho
    have haP : a ∈ P := hDP ha
    have hcP : c ∈ P := hDP hc
    have hαP : α ∈ P := hDP hα
    have hγP : γ ∈ P := hDP hγ
    have hbP : b ∈ P := subset_flatHull _ (Or.inl rfl)
    have hdP : d ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h1) haP hbP hcP
    have hβP : β ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h2) hcP hdP hαP
    have hδP : δ ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h3) hαP hβP hγP
    have hRIP : IsRightInversiveDot P :=
      isRightInversiveDot_of_forall_ternar_isRightInversive_plane
        (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) (hAll P hP)
    obtain ⟨p, q, hpq, rfl⟩ := hD
    have hpP : p ∈ P := hDP (pair_subset_line p q (Or.inl rfl))
    have hqP : q ∈ P := hDP (pair_subset_line p q (Or.inr rfl))
    have hD' : IsLine (line (⟨p, hpP⟩ : P) ⟨q, hqP⟩) :=
      ⟨⟨p, hpP⟩, ⟨q, hqP⟩, fun h => hpq (congrArg Subtype.val h), rfl⟩
    exact hRIP (line ⟨p, hpP⟩ ⟨q, hqP⟩) hD' ⟨o, hoP⟩ ⟨a, haP⟩ ⟨c, hcP⟩ ⟨α, hαP⟩ ⟨γ, hγP⟩
      ⟨b, hbP⟩ ⟨d, hdP⟩ ⟨β, hβP⟩ ⟨δ, hδP⟩ ho ha hc hα hγ hb hd hβ hδ
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h1)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h2)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h3)
      (fun h => h4 ((isParallel_subliner_iff hP.1 _ _ _ _).mp h))
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h5)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h6)
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h7) ho_bβ

/-- Proposition 38.2.8: Every right-inversive-dot affine space is inversive-plus. -/
theorem isInversivePlus_of_isRightInversiveDot (hAffSp : IsAffineSpace X)
    (hRI : IsRightInversiveDot X) : IsInversivePlus X := by
  intro D hD a d α δ b c β γ ha hd hα hδ hb hc hβ hγ h1 h2 h3 h4 h5 h6 h7 hbβ_sub
  by_cases hcγ : c = γ
  · rw [hcγ, line_self]
    intro z hz w hw
    rw [Set.mem_singleton_iff.mp hz, Set.mem_singleton_iff.mp hw]
    exact subset_flatHull _ (Set.mem_insert γ D)
  let P : Set X := flatHull (insert b D)
  have hP : IsPlane P := isPlane_flatHull_insert hD hb
  have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hDP : D ⊆ P := fun z hz => subset_flatHull _ (Or.inr hz)
  have haP : a ∈ P := hDP ha
  have hdP : d ∈ P := hDP hd
  have hαP : α ∈ P := hDP hα
  have hδP : δ ∈ P := hDP hδ
  have hbP : b ∈ P := subset_flatHull _ (Or.inl rfl)
  have hcP : c ∈ P := mem_flat_of_isParallel_line' hP.1 h5 hbP hdP haP
  have hβP : β ∈ P := mem_flat_of_isParallel_line' hP.1 (isParallel_symm h2) hcP hdP hαP
  have hγP : γ ∈ P := mem_flat_of_isParallel_line' hP.1
    (by rw [line_comm]; exact isParallel_symm h3) hαP hβP hδP
  obtain ⟨p, q, hpq, rfl⟩ := hD
  have hpP : p ∈ P := hDP (pair_subset_line p q (Or.inl rfl))
  have hqP : q ∈ P := hDP (pair_subset_line p q (Or.inr rfl))
  have hD' : IsLine (line (⟨p, hpP⟩ : P) ⟨q, hqP⟩) :=
    ⟨⟨p, hpP⟩, ⟨q, hqP⟩, fun h => hpq (congrArg Subtype.val h), rfl⟩
  have hLcγ : IsLine (line (⟨c, hcP⟩ : P) ⟨γ, hγP⟩) :=
    ⟨⟨c, hcP⟩, ⟨γ, hγP⟩, fun h => hcγ (congrArg Subtype.val h), rfl⟩
  by_contra hnot_sub
  have hnot_par : ¬ IsParallel (line (⟨c, hcP⟩ : P) ⟨γ, hγP⟩) (line ⟨p, hpP⟩ ⟨q, hqP⟩) :=
    fun h => hnot_sub ((isParallel_subliner_iff hP.1 _ _ _ _).mp h).1
  obtain ⟨o', ho'_cγ, ho'_D⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hLcγ hD' hnot_par).exists
  have hPA := isProaffine_of_isAffine hAffSp.isAffine
  have hReg := hAffSp.isRegular
  have hLab : IsLine (line a b) := ⟨a, b, fun h => hb (h ▸ ha), rfl⟩
  have hLcd : IsLine (line c d) := ⟨c, d, fun h => hc (h.symm ▸ hd), rfl⟩
  have hLαβ : IsLine (line α β) := ⟨α, β, fun h => hβ (h ▸ hα), rfl⟩
  have hLγδ : IsLine (line γ δ) := ⟨γ, δ, fun h => hγ (h.symm ▸ hδ), rfl⟩
  have hLac : IsLine (line a c) := ⟨a, c, fun h => hc (h ▸ ha), rfl⟩
  have hLbd : IsLine (line b d) := ⟨b, d, fun h => hb (h.symm ▸ hd), rfl⟩
  have hLαγ : IsLine (line α γ) := ⟨α, γ, fun h => hγ (h ▸ hα), rfl⟩
  have hLβδ : IsLine (line β δ) := ⟨β, δ, fun h => hβ (h.symm ▸ hδ), rfl⟩
  have hpar_cd_γδ : IsParallel (line c d) (line γ δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLcd hLαβ hLγδ h2 h3
  have hpar_ab_γδ : IsParallel (line a b) (line γ δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLcd hLγδ h1 hpar_cd_γδ
  have hpar_ac_βδ : IsParallel (line a c) (line β δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLac hLbd hLβδ h5
      (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLbd hLαγ hLβδ h6 h7)
  have ho'_bβ : o'.1 ∈ line b β :=
    hRI (line p q) ⟨p, q, hpq, rfl⟩ o'.1 a d α δ c b γ β ho'_D ha hd hα hδ hc hb hγ hβ
      (by rw [line_comm d b]; exact h5)
      (by rw [line_comm d b]; exact h6)
      (by rw [line_comm δ β]; exact h7)
      (fun h => by
        rw [line_comm δ β] at h
        exact h4 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLγδ hLab hLac
          (isParallel_symm hpar_ab_γδ)
          (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLβδ hLac
            (isParallel_symm h) (isParallel_symm hpar_ac_βδ))))
      h1
      hpar_cd_γδ
      (isParallel_symm h3)
      ho'_cγ
  have hsub : line b β ⊆ line p q :=
    (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line p q) ⟨o'.1, ho'_bβ, ho'_D⟩).mp hbβ_sub
  exact hb (hsub (pair_subset_line b β (Or.inl rfl)))

/-- Proposition 38.2.9: Every right-inversive-dot affine space is hypersymmetric. -/
theorem isHypersymmetric_of_isRightInversiveDot (hAffSp : IsAffineSpace X)
    (hRI : IsRightInversiveDot X) : IsHypersymmetric X := by
  by_cases hrk3 : rank (Set.univ : Set X) = 3
  · -- Plane case: coordinate swap relative to the affine base ⟨a, b, c, ht⟩
    have hAP : IsAffinePlane X := ⟨hAffSp.isPlayfair, hrk3⟩
    intro a b c ht
    let B : AffineBase X := ⟨a, b, c, ht⟩
    let pt : B.diag hAP × B.diag hAP → X := (B.coordChart hAP).symm
    let e : X ≃ X :=
      (B.coordChart hAP).trans ((Equiv.prodComm _ _).trans (B.coordChart hAP).symm)
    have he_pt : ∀ x y : B.diag hAP, e (pt (x, y)) = pt (y, x) := fun x y => by
      simp [e, pt]
    have he_invol : Function.Involutive e := fun z => by
      simp [e]
    have he_diag : ∀ x : B.diag hAP, e x.1 = x.1 := fun x => by
      have hx : x.1 = pt (x, x) :=
        ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP x).symm).symm
      rw [hx, he_pt]
    have hInvPlus : IsInversivePlus X := isInversivePlus_of_isRightInversiveDot hAffSp hRI
    have hPlusRI : IsRightInversiveOp (B.toTernar hAP).plus := by
      have hPl : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hrk3⟩
      have hAll : ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus :=
        ((inversivePlus_tfae hAffSp).out 1 4).mp hInvPlus
      let eUniv : LinerEquiv (Set.univ : Set X) X :=
        { toEquiv := Equiv.Set.univ X, map_L_iff := Iff.rfl }
      let B' : AffineBase (Set.univ : Set X) :=
        ⟨⟨a, trivial⟩, ⟨b, trivial⟩, ⟨c, trivial⟩, by
          have himg : ({⟨a, trivial⟩, ⟨b, trivial⟩, ⟨c, trivial⟩} : Set (Set.univ : Set X)) =
              eUniv.symm '' ({a, b, c} : Set X) := by
            ext ⟨z, _⟩; simp [eUniv, LinerEquiv.symm]
          change rank ({⟨a, trivial⟩, ⟨b, trivial⟩, ⟨c, trivial⟩} : Set (Set.univ : Set X)) = 3
          rw [himg]
          exact (eUniv.symm.rank_image {a, b, c}).trans ht⟩
      have hRI' := hAll Set.univ hPl B'
      have hIso : BasedAffinePlaneEquiv B' B :=
        { toLinerEquiv := eUniv, map_u := rfl, map_o := rfl, map_w := rfl }
      let tEq := hIso.toTernarEquiv (isAffinePlane_of_isAffineSpace_isPlane hAffSp hPl) hAP
      intro x
      obtain ⟨y, hy⟩ := hRI' (tEq.symm x)
      refine ⟨tEq y, fun z => ?_⟩
      have h1 := hy (tEq.symm z)
      have h2 := congrArg tEq.toFun h1
      rw [Ternar.plus, Ternar.plus] at h2
      rw [tEq.map_T, tEq.map_T] at h2
      have h1_one : tEq.toFun (B'.toTernar _).one = (B.toTernar hAP).one := tEq.map_one
      have hinv : ∀ u, tEq.toFun (tEq.symm u) = u := fun u => tEq.toEquiv.apply_symm_apply u
      rw [h1_one, hinv, hinv] at h2
      exact h2
    have hMapLine : ∀ S : Set X, IsLine S → IsLine (e '' S) := by
      intro S hS
      by_cases hV : IsParallel S (line B.o B.w)
      · obtain ⟨p, hp⟩ := hS.exists_two_ne
        let x := B.coordX hAP p
        have hSeq : S = B.vertLine hAP x.1 :=
          (parallelThrough_unique hAP B.isLine_vertAxis hS hp.1 hV).trans
            (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP p)).symm
        have himg : e '' S = B.horizLine hAP x.1 := by
          rw [hSeq, B.vertLine_eq_setOf_fst hAP x, B.horizLine_eq_setOf_snd hAP x]
          ext q; constructor
          · rintro ⟨r, hr, rfl⟩
            have : B.coordChart hAP (e r) = (B.coordY hAP r, B.coordX hAP r) :=
              (B.coordChart hAP).apply_symm_apply _
            exact (congrArg Prod.snd this).trans hr
          · intro hq
            refine ⟨e q, ?_, he_invol q⟩
            have : B.coordChart hAP (e q) = (B.coordY hAP q, B.coordX hAP q) :=
              (B.coordChart hAP).apply_symm_apply _
            exact (congrArg Prod.fst this).trans hq
        rw [himg]; exact (B.horizLine_spec hAP x.1).1
      by_cases hH : IsParallel S (line B.o B.u)
      · obtain ⟨p, hp⟩ := hS.exists_two_ne
        let y := B.coordY hAP p
        have hSeq : S = B.horizLine hAP y.1 :=
          (parallelThrough_unique hAP B.isLine_horizAxis hS hp.1 hH).trans
            (B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP p)).symm
        have himg : e '' S = B.vertLine hAP y.1 := by
          rw [hSeq, B.horizLine_eq_setOf_snd hAP y, B.vertLine_eq_setOf_fst hAP y]
          ext q; constructor
          · rintro ⟨r, hr, rfl⟩
            have : B.coordChart hAP (e r) = (B.coordY hAP r, B.coordX hAP r) :=
              (B.coordChart hAP).apply_symm_apply _
            exact (congrArg Prod.fst this).trans hr
          · intro hq
            refine ⟨e q, ?_, he_invol q⟩
            have : B.coordChart hAP (e q) = (B.coordY hAP q, B.coordX hAP q) :=
              (B.coordChart hAP).apply_symm_apply _
            exact (congrArg Prod.snd this).trans hq
        rw [himg]; exact (B.vertLine_spec hAP y.1).1
      by_cases hD : IsParallel S (B.diag hAP)
      · have hPlusRI_geom : ∀ x y s t : B.diag hAP,
            IsSubparallel (line ((B.coordChart hAP).symm (x, y))
              ((B.coordChart hAP).symm (s, t))) (B.diag hAP) →
            IsSubparallel (line ((B.coordChart hAP).symm (y, x))
              ((B.coordChart hAP).symm (t, s))) (B.diag hAP) :=
          ((plus_isRightInversive_tfae hAP B).out 1 3).mp hPlusRI
        obtain ⟨p, hp, q, hq, hpq⟩ := hS.exists_two_ne
        have hT := parallelThrough hAP (B.isLine_diag hAP) (e p)
        have hT_spec := parallelThrough_spec hAP (B.isLine_diag hAP) (e p)
        have hsub : ∀ r ∈ S, e r ∈ parallelThrough hAP (B.isLine_diag hAP) (e p) := by
          intro r hr
          have h1 : IsSubparallel (line p r) (B.diag hAP) :=
            fun z hz => hD.1 z (isFlat_of_isLine hS p hp r hr hz) |> fun hsub' =>
              (isFlat_of_isLine hS p hp r hr).trans hsub'
          have h2 := hPlusRI_geom
            (B.coordX hAP p) (B.coordY hAP p) (B.coordX hAP r) (B.coordY hAP r) (by
              have hp_eq : (B.coordChart hAP).symm (B.coordX hAP p, B.coordY hAP p) = p :=
                (B.coordChart hAP).symm_apply_apply p
              have hr_eq : (B.coordChart hAP).symm (B.coordX hAP r, B.coordY hAP r) = r :=
                (B.coordChart hAP).symm_apply_apply r
              rwa [hp_eq, hr_eq])
          have hpe : (B.coordChart hAP).symm (B.coordY hAP p, B.coordX hAP p) = e p := rfl
          have hre : (B.coordChart hAP).symm (B.coordY hAP r, B.coordX hAP r) = e r := rfl
          rw [hpe, hre, isSubparallel_line_diag_iff] at h2
          rw [h2]; exact (parallelThrough_spec hAP (B.isLine_diag hAP) (e r)).2.1
        have himg : e '' S = parallelThrough hAP (B.isLine_diag hAP) (e p) := by
          ext z; constructor
          · rintro ⟨r, hr, rfl⟩; exact hsub r hr
          · intro hz
            refine ⟨e z, ?_, he_invol z⟩
            have h1 : IsSubparallel (line (e p) z) (B.diag hAP) := by
              rw [isSubparallel_line_diag_iff]
              exact (parallelThrough_unique hAP (B.isLine_diag hAP) hT_spec.1 hz hT_spec.2.2)
            have h2 := hPlusRI_geom
              (B.coordX hAP (e p)) (B.coordY hAP (e p)) (B.coordX hAP z) (B.coordY hAP z) (by
                have h1' : (B.coordChart hAP).symm (B.coordX hAP (e p), B.coordY hAP (e p)) = e p :=
                  (B.coordChart hAP).symm_apply_apply (e p)
                have h2' : (B.coordChart hAP).symm (B.coordX hAP z, B.coordY hAP z) = z :=
                  (B.coordChart hAP).symm_apply_apply z
                rwa [h1', h2'])
            have h1' : (B.coordChart hAP).symm (B.coordY hAP (e p), B.coordX hAP (e p)) = p :=
              he_invol p
            have h2' : (B.coordChart hAP).symm (B.coordY hAP z, B.coordX hAP z) = e z := rfl
            rw [h1', h2', isSubparallel_line_diag_iff] at h2
            have hSeq : S = parallelThrough hAP (B.isLine_diag hAP) p :=
              parallelThrough_unique hAP (B.isLine_diag hAP) hS hp hD
            rw [hSeq, h2]; exact (parallelThrough_spec hAP (B.isLine_diag hAP) (e z)).2.1
        rw [himg]; exact hT_spec.1
      · -- S intersects B.diag hAP at a unique point o'
        obtain ⟨o', ho'S, ho'D⟩ :=
          (hAP.existsUnique_inter_of_not_isParallel hS (B.isLine_diag hAP) hD).exists
        obtain ⟨p, hpS, hpo'⟩ := hS.exists_ne o'
        have hpD : p ∉ B.diag hAP := fun hp' =>
          hD (by rw [← IsLine.line_eq hS hpS ho'S hpo',
                     ← IsLine.line_eq (B.isLine_diag hAP) hp' ho'D hpo']
                 exact isParallel_refl _)
        have hstep : ∀ {r s : X}, r ∉ B.diag hAP → s ∉ B.diag hAP → o' ∈ line r s →
            o' ∈ line (e r) (e s) := by
          intro r s hrD hsD ho'_rs
          let xr := B.coordX hAP r; let yr := B.coordY hAP r
          let xs := B.coordX hAP s; let ys := B.coordY hAP s
          have herD : e r ∉ B.diag hAP := fun h => hrD (by
            have := he_diag ⟨e r, h⟩; rw [he_invol] at this; exact this ▸ h)
          have hesD : e s ∉ B.diag hAP := fun h => hsD (by
            have := he_diag ⟨e s, h⟩; rw [he_invol] at this; exact this ▸ h)
          have hl1 : line xr.1 r = B.vertLine hAP xr.1 :=
            IsLine.line_eq (B.vertLine_spec hAP xr.1).1 (B.vertLine_spec hAP xr.1).2.1
              (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP r) ▸
                (B.vertLine_spec hAP r).2.1) (fun h => hrD (h ▸ xr.2))
          have hl2 : line yr.1 (e r) = B.vertLine hAP yr.1 :=
            IsLine.line_eq (B.vertLine_spec hAP yr.1).1 (B.vertLine_spec hAP yr.1).2.1
              (B.fromCoord_spec hAP (yr, xr)).1 (fun h => herD (h ▸ yr.2))
          have hl3 : line xs.1 s = B.vertLine hAP xs.1 :=
            IsLine.line_eq (B.vertLine_spec hAP xs.1).1 (B.vertLine_spec hAP xs.1).2.1
              (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP s) ▸
                (B.vertLine_spec hAP s).2.1) (fun h => hsD (h ▸ xs.2))
          have hl4 : line ys.1 (e s) = B.vertLine hAP ys.1 :=
            IsLine.line_eq (B.vertLine_spec hAP ys.1).1 (B.vertLine_spec hAP ys.1).2.1
              (B.fromCoord_spec hAP (ys, xs)).1 (fun h => hesD (h ▸ ys.2))
          have hl5 : line xr.1 (e r) = B.horizLine hAP xr.1 :=
            IsLine.line_eq (B.horizLine_spec hAP xr.1).1 (B.horizLine_spec hAP xr.1).2.1
              (B.fromCoord_spec hAP (yr, xr)).2 (fun h => herD (h ▸ xr.2))
          have hl6 : line r yr.1 = B.horizLine hAP yr.1 :=
            IsLine.line_eq (B.horizLine_spec hAP yr.1).1
              (B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP r) ▸
                (B.horizLine_spec hAP r).2.1)
              (B.horizLine_spec hAP yr.1).2.1 (fun h => hrD (h.symm ▸ yr.2))
          have hl7 : line s ys.1 = B.horizLine hAP ys.1 :=
            IsLine.line_eq (B.horizLine_spec hAP ys.1).1
              (B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP s) ▸
                (B.horizLine_spec hAP s).2.1)
              (B.horizLine_spec hAP ys.1).2.1 (fun h => hsD (h.symm ▸ ys.2))
          have hl8 : line xs.1 (e s) = B.horizLine hAP xs.1 :=
            IsLine.line_eq (B.horizLine_spec hAP xs.1).1 (B.horizLine_spec hAP xs.1).2.1
              (B.fromCoord_spec hAP (ys, xs)).2 (fun h => hesD (h ▸ xs.2))
          refine hRI (B.diag hAP) (B.isLine_diag hAP) o' xr.1 yr.1 xs.1 ys.1 r (e r) s (e s)
            ho'D xr.2 yr.2 xs.2 ys.2 hrD herD hsD hesD ?_ ?_ ?_ ?_ ?_ ?_ ?_ ho'_rs
          · rw [hl1, hl2]
            exact hAP.isParallel_trans (B.vertLine_spec hAP xr.1).1 B.isLine_vertAxis
              (B.vertLine_spec hAP yr.1).1 (B.vertLine_spec hAP xr.1).2.2
              (isParallel_symm (B.vertLine_spec hAP yr.1).2.2)
          · rw [hl2, hl3]
            exact hAP.isParallel_trans (B.vertLine_spec hAP yr.1).1 B.isLine_vertAxis
              (B.vertLine_spec hAP xs.1).1 (B.vertLine_spec hAP yr.1).2.2
              (isParallel_symm (B.vertLine_spec hAP xs.1).2.2)
          · rw [hl3, hl4]
            exact hAP.isParallel_trans (B.vertLine_spec hAP xs.1).1 B.isLine_vertAxis
              (B.vertLine_spec hAP ys.1).1 (B.vertLine_spec hAP xs.1).2.2
              (isParallel_symm (B.vertLine_spec hAP ys.1).2.2)
          · rw [hl4, hl5]
            exact B.not_isParallel_vertLine_horizLine hAP ys.1 xr.1
          · rw [hl5, hl6]
            exact hAP.isParallel_trans (B.horizLine_spec hAP xr.1).1 B.isLine_horizAxis
              (B.horizLine_spec hAP yr.1).1 (B.horizLine_spec hAP xr.1).2.2
              (isParallel_symm (B.horizLine_spec hAP yr.1).2.2)
          · rw [hl6, hl7]
            exact hAP.isParallel_trans (B.horizLine_spec hAP yr.1).1 B.isLine_horizAxis
              (B.horizLine_spec hAP ys.1).1 (B.horizLine_spec hAP yr.1).2.2
              (isParallel_symm (B.horizLine_spec hAP ys.1).2.2)
          · rw [hl7, hl8]
            exact hAP.isParallel_trans (B.horizLine_spec hAP ys.1).1 B.isLine_horizAxis
              (B.horizLine_spec hAP xs.1).1 (B.horizLine_spec hAP ys.1).2.2
              (isParallel_symm (B.horizLine_spec hAP xs.1).2.2)
        have hep_ne_o' : e p ≠ o' := fun h => by
          have := congrArg e h; rw [he_invol, he_diag ⟨o', ho'D⟩] at this; exact hpo' this
        have himg : e '' S = line o' (e p) := by
          ext z; constructor
          · rintro ⟨r, hrS, rfl⟩
            by_cases hro' : r = o'
            · rw [hro', he_diag ⟨o', ho'D⟩]; exact pair_subset_line o' (e p) (Or.inl rfl)
            · have hrD : r ∉ B.diag hAP := fun hr' =>
                hro' ((hAP.existsUnique_inter_of_not_isParallel hS (B.isLine_diag hAP) hD).unique
                  ⟨hrS, hr'⟩ ⟨ho'S, ho'D⟩)
              by_cases hpr : p = r
              · subst hpr; exact pair_subset_line o' (e p) (Or.inr rfl)
              · have ho'_pr : o' ∈ line p r := by
                  rw [IsLine.line_eq hS hpS hrS hpr]; exact ho'S
                have ho'_ep_er : o' ∈ line (e p) (e r) := hstep hpD hrD ho'_pr
                have hline := line_eq_of_mem ho'_ep_er
                  (pair_subset_line (e p) (e r) (Or.inl rfl)) hep_ne_o'.symm
                rw [hline]; exact pair_subset_line (e p) (e r) (Or.inr rfl)
          · intro hz
            refine ⟨e z, ?_, he_invol z⟩
            by_cases hzo' : z = o'
            · rw [hzo', he_diag ⟨o', ho'D⟩]; exact ho'S
            · have hzD : z ∉ B.diag hAP := fun hz' => by
                have hline : line o' (e p) = B.diag hAP := by
                  rw [← line_eq_of_mem (pair_subset_line o' (e p) (Or.inl rfl)) hz (Ne.symm hzo')]
                  exact IsLine.line_eq (B.isLine_diag hAP) ho'D hz' (Ne.symm hzo')
                have hepD : e p ∈ B.diag hAP := hline ▸ pair_subset_line o' (e p) (Or.inr rfl)
                have := he_diag ⟨e p, hepD⟩; rw [he_invol] at this; exact hpD (this ▸ hepD)
              have hepD : e p ∉ B.diag hAP := fun hep' => by
                have := he_diag ⟨e p, hep'⟩; rw [he_invol] at this; exact hpD (this ▸ hep')
              by_cases hepz : e p = z
              · subst hepz; rw [he_invol p]; exact hpS
              · have ho'_epz : o' ∈ line (e p) z := by
                  rw [IsLine.line_eq ⟨o', e p, hep_ne_o'.symm, rfl⟩
                    (pair_subset_line o' (e p) (Or.inr rfl)) hz hepz]
                  exact pair_subset_line o' (e p) (Or.inl rfl)
                have ho'_p_ez : o' ∈ line p (e z) := by
                  have h := hstep hepD hzD ho'_epz
                  rwa [he_invol p] at h
                have hline := line_eq_of_mem ho'_p_ez
                  (pair_subset_line p (e z) (Or.inl rfl)) hpo'.symm
                rw [← IsLine.line_eq hS ho'S hpS hpo'.symm, hline]
                exact pair_subset_line p (e z) (Or.inr rfl)
        rw [himg]; exact ⟨o', e p, Ne.symm hep_ne_o', rfl⟩
    have hLiff : ∀ x y z : X, L (e x) (e y) (e z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective e.bijective).out 3 2).mp hMapLine
    let A : LinerEquiv X X := { toEquiv := e, map_L_iff := fun {x y z} => hLiff x y z }
    have hHyp : IsHyperfixed A := by
      refine ⟨B.diag hAP, ?_, fun z hz => he_diag ⟨z, hz⟩⟩
      have hKR : IsKRanked X (rank (Set.univ : Set X)) := by
        rw [hrk3]; exact hAP.isKRanked_three
      refine isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_of_isLine (B.isLine_diag hAP))
        (Set.subset_univ _) hKR ?_
      have h1 := rank_eq_add_relRank (A := B.diag hAP) (B := Set.univ)
        ((Set.subset_univ _).trans (subset_flatHull Set.univ))
        ((isKRanked_iff_hasKExchange _).mp hKR)
      rw [hrk3, (isLine_iff_isFlat_and_rank_eq_two _).mp (B.isLine_diag hAP) |>.2] at h1
      exact cardinal_add_left_cancel (a := relRank (B.diag hAP) Set.univ) (b := 1) (c := 2)
        (by rw [← h1]; norm_num) (Or.inl (by exact Cardinal.natCast_lt_aleph0))
    refine ⟨A, hHyp, he_invol, ?_, ?_, ?_⟩
    · change e B.u = B.w
      have hu : B.u = pt (B.eDiag hAP, B.oDiag hAP) :=
        ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_u hAP).symm).symm
      have hw : B.w = pt (B.oDiag hAP, B.eDiag hAP) :=
        ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm).symm
      rw [hu, hw, he_pt]
    · exact he_diag (B.oDiag hAP)
    · change e B.w = B.u
      have hu : B.u = pt (B.eDiag hAP, B.oDiag hAP) :=
        ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_u hAP).symm).symm
      have hw : B.w = pt (B.oDiag hAP, B.eDiag hAP) :=
        ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm).symm
      rw [hu, hw, he_pt]
  · -- Higher rank (or rank ≤ 2) case: Desarguesian by Cor 10.4.8
    have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk3
    intro a b c ht
    have hInd : IsRelIndependent (∅ : Set X) ({a, b, c} : Set X) := by
      intro x hx hxmem
      rw [Set.empty_union] at hxmem
      rcases hx with rfl | rfl | rfl
      · have : ({x, b, c} : Set X) \ {x} = {b, c} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact (hne rfl).elim
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), ht.ne_ab.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), ht.ne_ac.symm⟩
        rw [this, flatHull_pair] at hxmem; exact ht.not_mem_line_bc hxmem
      · have : ({a, x, c} : Set X) \ {x} = {a, c} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact (hne rfl).elim
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ht.ne_ab⟩
            · exact ⟨Or.inr (Or.inr rfl), ht.ne_bc.symm⟩
        rw [this, flatHull_pair] at hxmem; exact ht.not_mem_line_ac hxmem
      · have : ({a, b, x} : Set X) \ {x} = {a, b} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (hne rfl).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ht.ne_ac⟩
            · exact ⟨Or.inr (Or.inl rfl), ht.ne_bc⟩
        rw [this, flatHull_pair] at hxmem; exact ht.not_mem_line_ab hxmem
    obtain ⟨M, hsubM, hM⟩ := exists_maximal_relIndependent ∅ Set.univ (Set.subset_univ _) hInd
    have haM : a ∈ M := hsubM (Or.inl rfl)
    have hbM : b ∈ M := hsubM (Or.inr (Or.inl rfl))
    have hcM : c ∈ M := hsubM (Or.inr (Or.inr rfl))
    classical
    let swap : M ≃ M := Equiv.swap ⟨a, haM⟩ ⟨c, hcM⟩
    obtain ⟨A, ⟨hAaff, hAmap⟩, hAuniq⟩ :=
      existsUnique_affine_linerEquiv_of_maximalIndependent_equiv hAffSp hDes hM hM swap
    have hAa : A a = c := by simpa [swap] using hAmap ⟨a, haM⟩
    have hAb : A b = b := by
      have h1 := hAmap ⟨b, hbM⟩
      have hba : (⟨b, hbM⟩ : M) ≠ ⟨a, haM⟩ := fun h => ht.ne_ab (congrArg Subtype.val h).symm
      have hbc : (⟨b, hbM⟩ : M) ≠ ⟨c, hcM⟩ := fun h => ht.ne_bc (congrArg Subtype.val h)
      simpa [swap, Equiv.swap_apply_of_ne_of_ne hba hbc] using h1
    have hAc : A c = a := by simpa [swap] using hAmap ⟨c, hcM⟩
    have hAA : A * A = 1 := by
      obtain ⟨I, _, hIuniq⟩ :=
        existsUnique_affine_linerEquiv_of_maximalIndependent_equiv hAffSp hDes hM hM (Equiv.refl M)
      have h1 : A * A = I := hIuniq (A * A) ⟨(affSubgroup hAffSp).mul_mem hAaff hAaff, fun x => by
        change A (A x.1) = x.1
        rw [hAmap x, hAmap (swap x), Equiv.swap_apply_self]⟩
      have h2 : (1 : LinerEquiv X X) = I :=
        hIuniq 1 ⟨(affSubgroup hAffSp).one_mem, fun _ => rfl⟩
      exact h1.trans h2.symm
    have hInvol : Function.Involutive A := fun x => by
      have := congrArg (fun f : LinerEquiv X X => f x) hAA
      simpa [LinerEquiv.mul_apply, LinerEquiv.one_apply] using this
    let d : X := paraFourth hAffSp.isPlayfair ht
    have hAd : A d = d := A.map_paraFourth hAffSp.isPlayfair ht hAa hAb hAc
    let M' : Set X := insert d (M \ ({a, c} : Set X))
    let H : Set X := flatHull M'
    have hFixFlat : IsFlat (fixSet A) := by
      intro x hx y hy z hz
      have := A.map_L_iff.mpr hz
      rw [hx, hy] at this
      have : A z ∈ line x y := this
      by_cases hxy : x = y
      · subst hxy; rw [line_self] at hz; rwa [Set.mem_singleton_iff.mp hz]
      · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
        have hAL : A '' line x y = line x y := by
          rw [A.image_line, hx, hy]
        let F : line x y ≃ line x y :=
          { toFun := fun p => ⟨A p.1, hAL.subset (Set.mem_image_of_mem A p.2)⟩
            invFun := fun p => ⟨A.symm p.1, by
              have : A (A.symm p.1) ∈ A '' line x y := by rw [A.apply_symm_apply, hAL]; exact p.2
              rcases this with ⟨q, hq, hqe⟩
              rwa [← A.injective hqe]⟩
            left_inv := fun p => Subtype.ext (A.symm_apply_apply p.1)
            right_inv := fun p => Subtype.ext (A.apply_symm_apply p.1) }
        have hFaff : IsLineAffinity (equivGraph F) := by
          convert hAaff (line x y) hL using 1
          ext ⟨p, q⟩
          simp [equivGraph, equivRestrict, F]
        have hFx : (F ⟨x, pair_subset_line x y (Or.inl rfl)⟩).1 = x := hx
        have hFy : (F ⟨y, pair_subset_line x y (Or.inr rfl)⟩).1 = y := hy
        have hchart := (isLineAffinity_iff_coordChart_eq_id hAffSp hDes hL hL F
          (pair_subset_line x y (Or.inl rfl)) (pair_subset_line x y (Or.inr rfl)) hxy).mp hFaff
        let φ := coordChart hAffSp hDes hL
          (pair_subset_line x y (Or.inl rfl)) (pair_subset_line x y (Or.inr rfl)) hxy
        have h1 := hchart (φ ⟨z, hz⟩)
        have h2 : φ (F ⟨z, hz⟩) = φ ⟨z, hz⟩ := by
          simpa [φ, hFx, hFy] using h1
        exact congrArg Subtype.val (φ.injective h2)
    have hH_sub_fix : H ⊆ fixSet A := by
      refine flatHull_minimal hFixFlat ?_
      rintro z (rfl | ⟨hzM, hz_not⟩)
      · exact hAd
      · have hza : (⟨z, hzM⟩ : M) ≠ ⟨a, haM⟩ := fun h => hz_not (Or.inl (congrArg Subtype.val h))
        have hzc : (⟨z, hzM⟩ : M) ≠ ⟨c, hcM⟩ := fun h => hz_not (Or.inr (congrArg Subtype.val h))
        simpa [swap, Equiv.swap_apply_of_ne_of_ne hza hzc] using hAmap ⟨z, hzM⟩
    have ha_not_H : a ∉ H := fun haH => ht.ne_ac (hAa.symm.trans (hH_sub_fix haH)).symm
    have hc_mem_ins : c ∈ flatHull (insert a H) := by
      have hpara : IsParallelogram a b c d := paraFourth_spec hAffSp.isPlayfair ht
      have ha' : a ∈ flatHull (insert a H) := subset_flatHull _ (Or.inl rfl)
      have hb' : b ∈ flatHull (insert a H) :=
        subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inr ⟨hbM, fun h =>
          h.elim ht.ne_ab.symm ht.ne_bc⟩)))
      have hd' : d ∈ flatHull (insert a H) :=
        subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inl rfl)))
      exact mem_flat_of_isParallel_line' (isFlat_flatHull _) hpara.2.2.1 ha' hd' hb'
    have hM_sub : M ⊆ flatHull (insert a H) := by
      intro z hzM
      by_cases hza : z = a
      · rw [hza]; exact subset_flatHull _ (Or.inl rfl)
      by_cases hzc : z = c
      · rw [hzc]; exact hc_mem_ins
      exact subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inr ⟨hzM, fun h => h.elim hza hzc⟩)))
    have hUniv_sub : (Set.univ : Set X) ⊆ flatHull (H ∪ {a}) := by
      rw [Set.union_singleton]
      have h1 := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).2 _) hM
      rw [Set.empty_union] at h1
      exact h1.trans (flatHull_minimal (isFlat_flatHull _) hM_sub)
    have hRel : relRank H Set.univ = 1 := by
      apply le_antisymm
      · exact (relRank_le_mk_of_subset hUniv_sub).trans (by rw [Cardinal.mk_singleton])
      · by_contra hlt
        push Not at hlt
        have h0 : relRank H Set.univ = 0 := by
          exact le_antisymm (by
            have := Cardinal.lt_one_iff.mp hlt; exact le_of_eq this) zero_le
        obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H Set.univ
        rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
        have hCempty : C = ∅ := Set.eq_empty_of_isEmpty C
        rw [hCempty, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hCsub
        exact ha_not_H (hCsub trivial)
    have hH_hyp : IsHyperplane H Set.univ :=
      isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
        ((isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1.isKRanked _) hRel
    exact ⟨A, ⟨H, hH_hyp, hH_sub_fix⟩, hInvol, hAa, hAb, hAc⟩

/-! ### Inversive-dot affine spaces and Theorem 38.2.11 (§38.2) -/

/-- Definition 38.2.10: An affine liner `X` is *inversive-dot* if it is both
right-inversive-dot and left-inversive-dot. -/
def IsInversiveDot (X : Type u) [Liner X] : Prop :=
  IsRightInversiveDot X ∧ IsLeftInversiveDot X

/-- Theorem 38.2.11: Equivalent characterizations of inversive-dot affine spaces
(conditions (1)–(9)). -/
theorem inversiveDot_tfae (hAffSp : IsAffineSpace X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    List.TFAE [
      IsInversiveDot X,
      IsRightInversiveDot X,
      IsHypersymmetric X,
      IsShearLiner X,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsCommPlus ∧ M.IsAltDot,
      ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufang,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufangDot,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsInversiveDot
    ] := by
  have h12 : IsInversiveDot X → IsRightInversiveDot X := fun h => h.1
  have h23 : IsRightInversiveDot X → IsHypersymmetric X :=
    isHypersymmetric_of_isRightInversiveDot hAffSp
  have h34 : IsHypersymmetric X → IsShearLiner X := by
    intro hHyp
    by_cases hrk3 : rank (Set.univ : Set X) = 3
    · exact isShearLiner_of_isHypersymmetric_of_isPlayfair_plane hHyp hAffSp.isPlayfair hrk3
    · have hDes : IsDesarguesian X :=
        isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk3
      intro H hH x y hxH hyH hxy _
      have hEx : HasExchange X :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).2
      obtain ⟨M₀, _, hM₀⟩ :=
        exists_maximal_relIndependent ∅ H (Set.empty_subset _) (fun _ h => h.elim)
      have hInd_x : IsRelIndependent ∅ (insert x M₀) := by
        refine isRelIndependent_insert hM₀.2.1
          ((isRanked_and_hasExchange_of_isProregular
            (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1.isKRanked _) ?_
        rw [Set.empty_union]
        intro hx'; exact hxH (flatHull_minimal hH.1 hM₀.1 hx')
      have hInd_y : IsRelIndependent ∅ (insert y M₀) := by
        refine isRelIndependent_insert hM₀.2.1
          ((isRanked_and_hasExchange_of_isProregular
            (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1.isKRanked _) ?_
        rw [Set.empty_union]
        intro hy'; exact hyH (flatHull_minimal hH.1 hM₀.1 hy')
      have hSpan_H : flatHull M₀ = H := by
        apply le_antisymm (flatHull_minimal hH.1 hM₀.1)
        have := subset_flatHull_union_of_isMaximalRelIndependent
          (hasKExchange_of_hasExchange hEx _) hM₀
        rwa [Set.empty_union] at this
      have hMax_x : IsMaximalRelIndependent ∅ Set.univ (insert x M₀) := by
        refine ⟨Set.subset_univ _, hInd_x, fun J hsubJ _ hJind => ?_⟩
        by_contra hne
        obtain ⟨z, hzJ, hznot⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hsubJ hne)
        have hUniv : flatHull (insert x H) = Set.univ :=
          (hH.2.2.2 (flatHull (insert x H)) (isFlat_flatHull _)
            (fun u hu => subset_flatHull _ (Or.inr hu)) (Set.subset_univ _)).resolve_left
            (fun heq => hxH (heq ▸ subset_flatHull _ (Or.inl rfl)))
        have hz_mem : z ∈ flatHull (insert x M₀) := by
          rw [← flatHull_insert_flatHull, hSpan_H, hUniv]; trivial
        have := hJind z hzJ
        rw [Set.empty_union] at this
        exact this (flatHull_mono (Set.subset_sdiff_singleton hsubJ hznot) hz_mem)
      have hMax_y : IsMaximalRelIndependent ∅ Set.univ (insert y M₀) := by
        refine ⟨Set.subset_univ _, hInd_y, fun J hsubJ _ hJind => ?_⟩
        by_contra hne
        obtain ⟨z, hzJ, hznot⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hsubJ hne)
        have hUniv : flatHull (insert y H) = Set.univ :=
          (hH.2.2.2 (flatHull (insert y H)) (isFlat_flatHull _)
            (fun u hu => subset_flatHull _ (Or.inr hu)) (Set.subset_univ _)).resolve_left
            (fun heq => hyH (heq ▸ subset_flatHull _ (Or.inl rfl)))
        have hz_mem : z ∈ flatHull (insert y M₀) := by
          rw [← flatHull_insert_flatHull, hSpan_H, hUniv]; trivial
        have := hJind z hzJ
        rw [Set.empty_union] at this
        exact this (flatHull_mono (Set.subset_sdiff_singleton hsubJ hznot) hz_mem)
      classical
      have hxM₀ : x ∉ M₀ := fun h => hxH (hM₀.1 h)
      have hyM₀ : y ∉ M₀ := fun h => hyH (hM₀.1 h)
      let eB : (insert x M₀ : Set X) ≃ (insert y M₀ : Set X) :=
        { toFun := fun u =>
            if h : u.1 = x then ⟨y, Or.inl rfl⟩ else ⟨u.1, Or.inr (u.2.resolve_left h)⟩
          invFun := fun v =>
            if h : v.1 = y then ⟨x, Or.inl rfl⟩ else ⟨v.1, Or.inr (v.2.resolve_left h)⟩
          left_inv := fun u => by
            by_cases h : u.1 = x
            · ext; simp [h]
            · simp [h, show u.1 ≠ y from fun hy => hyM₀ (hy ▸ u.2.resolve_left h)]
          right_inv := fun v => by
            by_cases h : v.1 = y
            · ext; simp [h]
            · simp [h, show v.1 ≠ x from fun hx => hxM₀ (hx ▸ v.2.resolve_left h)] }
      obtain ⟨A, ⟨hAaff, hAmap⟩, _⟩ :=
        existsUnique_affine_linerEquiv_of_maximalIndependent_equiv hAffSp hDes hMax_x hMax_y eB
      have hAx : A x = y := by simpa [eB] using hAmap ⟨x, Or.inl rfl⟩
      have hAM₀ : ∀ u ∈ M₀, A u = u := fun u hu => by
        have hux : u ≠ x := fun h => hxM₀ (h ▸ hu)
        simpa [eB, hux] using hAmap ⟨u, Or.inr hu⟩
      have hFixFlat : IsFlat (fixSet A) := by
        intro p hp q hq r hr
        by_cases hpq : p = q
        · subst hpq; rw [line_self] at hr; rwa [Set.mem_singleton_iff.mp hr]
        · have hL : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
          have hAL : A '' line p q = line p q := by rw [A.image_line, hp, hq]
          let F : line p q ≃ line p q :=
            { toFun := fun u => ⟨A u.1, hAL.subset (Set.mem_image_of_mem A u.2)⟩
              invFun := fun u => ⟨A.symm u.1, by
                have : A (A.symm u.1) ∈ A '' line p q := by
                  rw [A.apply_symm_apply, hAL]; exact u.2
                rcases this with ⟨v, hv, hve⟩; rwa [← A.injective hve]⟩
              left_inv := fun u => Subtype.ext (A.symm_apply_apply u.1)
              right_inv := fun u => Subtype.ext (A.apply_symm_apply u.1) }
          have hchart := (isLineAffinity_iff_coordChart_eq_id hAffSp hDes hL hL F
            (pair_subset_line p q (Or.inl rfl)) (pair_subset_line p q (Or.inr rfl)) hpq).mp (by
              convert hAaff (line p q) hL using 1
              ext ⟨r, s⟩
              simp [equivGraph, equivRestrict, F])
          let φ := coordChart hAffSp hDes hL
            (pair_subset_line p q (Or.inl rfl)) (pair_subset_line p q (Or.inr rfl)) hpq
          have hFp : (F ⟨p, pair_subset_line p q (Or.inl rfl)⟩).1 = p := hp
          have hFq : (F ⟨q, pair_subset_line p q (Or.inr rfl)⟩).1 = q := hq
          have h1 : φ (F ⟨r, hr⟩) = φ ⟨r, hr⟩ := by
            have h := hchart (φ ⟨r, hr⟩)
            rw [φ.symm_apply_apply] at h
            simpa only [hFp, hFq] using h
          exact congrArg Subtype.val (φ.injective h1)
      have hH_sub : H ⊆ fixSet A := by
        rw [← hSpan_H]; exact flatHull_minimal hFixFlat hAM₀
      have hAne1 : A ≠ 1 := fun h => hxy (hAx.symm.trans (by rw [h]; rfl)).symm
      have hFixH : fixSet A = H := by
        have hHyp : IsHyperfixed A := ⟨H, hH, hH_sub⟩
        have hFixHyp := hHyp.isHyperplane_fixSet_of_isAffine hAffSp.isAffine hAffSp.isRegular
          hrk hAne1
        exact (hH.2.2.2 (fixSet A) hFixFlat hH_sub (Set.subset_univ _)).resolve_right
          (fun h => hFixHyp.2.2.1.ne h)
      exact ⟨A, hAx, hFixH⟩
  have h45 : IsShearLiner X → ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsCommPlus ∧ M.IsAltDot := by
    intro hShear P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    by_cases hrk3 : rank (Set.univ : Set X) = 3
    · have hPuniv : P = Set.univ :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1
          P Set.univ hP.1 isFlat_univ (Set.subset_univ _) (by rw [hP.2, hrk3])
          (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0)
      have hShearP : IsShearLiner P := by
        subst hPuniv
        intro H hH x y hxH hyH hxy hdisj
        let eU : LinerEquiv (Set.univ : Set X) X :=
          { toEquiv := Equiv.Set.univ X, map_L_iff := Iff.rfl }
        obtain ⟨A, hAx, hFix⟩ := hShear (eU '' H)
          ⟨(eU.isFlat_image_iff H).mpr hH.1, isFlat_univ,
            ⟨Set.subset_univ _, fun h => hH.2.2.1.ne (Set.eq_univ_of_forall fun u => by
               obtain ⟨v, hv, hve⟩ := h (Set.mem_univ (eU u))
               exact (eU.injective hve) ▸ hv)⟩,
            fun C hC hHC _ => by
              have hpre : IsFlat (eU ⁻¹' C) := eU.isFlatFun.2 C hC
              have := hH.2.2.2 (eU ⁻¹' C) hpre (fun u hu => hHC ⟨u, hu, rfl⟩) (Set.subset_univ _)
              rcases this with h1 | h1
              · left; ext z; exact ⟨fun hz => by
                  have : (⟨z, trivial⟩ : Set.univ) ∈ H := h1 ▸ hz
                  exact ⟨⟨z, trivial⟩, this, rfl⟩, fun hz => hHC hz⟩
              · right; ext z; exact ⟨fun _ => trivial, fun _ => by
                  have : (⟨z, trivial⟩ : Set.univ) ∈ eU ⁻¹' C := h1 ▸ trivial; exact this⟩⟩
          x.1 y.1 (fun ⟨u, hu, h⟩ => hxH (Subtype.ext h ▸ hu))
          (fun ⟨u, hu, h⟩ => hyH (Subtype.ext h ▸ hu)) (fun h => hxy (Subtype.ext h))
          (by ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
              rintro ⟨hz1, u, hu, rfl⟩
              have : u ∈ line x y ∩ H := ⟨hz1, hu⟩
              rw [hdisj] at this; exact this)
        refine ⟨{
          toEquiv := eU.toEquiv.trans (A.toEquiv.trans eU.toEquiv.symm)
          map_L_iff := A.map_L_iff
        }, Subtype.ext hAx, ?_⟩
        ext u; simp only [mem_fixSet]
        constructor
        · intro hu
          have : u.1 ∈ eU '' H := hFix ▸ (congrArg Subtype.val hu)
          rcases this with ⟨v, hv, hve⟩; exact (Subtype.ext hve) ▸ hv
        · intro hu
          exact Subtype.ext (hFix.symm.subset ⟨u, hu, rfl⟩)
      have h1 := ((B.isShearLiner_tfae hAP).out 4 1).mp hShearP
      have h2 := ((B.isShearLiner_tfae hAP).out 4 2).mp hShearP
      have hComm : (B.toTernar hAP).IsCommPlus :=
        B.isCommPlus_of_isTranslationLiner hAP
          (isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner) h2.2.2
      exact ⟨h1.1, h1.2.1, hComm, h1.2.2.2⟩
    · have hDes : IsDesarguesian X :=
        isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk3
      have hDesP : IsDesarguesian P :=
        (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
          (fun P L hP hL hLP x hx _ h₁ _ h₂ =>
            (hAffSp.isPlayfair P L hP hL hLP x hx).unique h₁ h₂)).mp
          hDes P hP hAP.isLong_three
      have h1 := ((B.isDesarguesian_ternar_tfae hAP).out 1 6).mp hDesP
      have h2 := ((B.isDesarguesian_ternar_tfae hAP).out 1 5).mp hDesP
      have hComm : (B.toTernar hAP).IsCommPlus :=
        B.isCommPlus_of_isTranslationLiner hAP
          (isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner) h2.1
      exact ⟨h1.1, h1.2.1, hComm, h1.2.2.2.isAltOp⟩
  have h5_assoc : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsCommPlus ∧ M.IsAltDot) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsAssocPlus := by
    intro hAll
    have hComm : IsCommutativePlus X :=
      (isCommutativePlus_iff_forall_ternar_isComm hAffSp).mpr
        (fun P hP B => (hAll P hP B).2.2.1)
    exact (isAssociativePlus_iff_forall_ternar_isAssoc hAffSp).mp
      (isAssociativePlus_of_isCommutativePlus hAffSp hComm)
  have h56 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsCommPlus ∧ M.IsAltDot) →
      ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot := by
    intro hAll
    obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk
    obtain ⟨L, hL, hLP, p, hpP, hpL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
    have htri : IsTriangle (⟨a, hLP haL⟩ : P) ⟨b, hLP hbL⟩ ⟨p, hpP⟩ := by
      have hP' : IsPlane (flatHull ({(⟨a, hLP haL⟩ : P), ⟨b, hLP hbL⟩, ⟨p, hpP⟩} : Set P)) := by
        have : ({(⟨a, hLP haL⟩ : P), ⟨b, hLP hbL⟩, ⟨p, hpP⟩} : Set P) =
            insert ⟨p, hpP⟩ {⟨a, hLP haL⟩, ⟨b, hLP hbL⟩} := by
          ext z; simp [or_comm, or_left_comm]
        rw [this, ← flatHull_insert_flatHull, flatHull_pair]
        exact isPlane_flatHull_insert ⟨⟨a, hLP haL⟩, ⟨b, hLP hbL⟩,
          fun h => hab (congrArg Subtype.val h), rfl⟩
          (fun hp' => hpL (IsLine.line_eq hL haL hbL hab ▸ hp'))
      simpa [IsTriangle, rank_flatHull] using hP'.2
    let B : AffineBase P := ⟨⟨a, hLP haL⟩, ⟨b, hLP hbL⟩, ⟨p, hpP⟩, htri⟩
    have h5 := hAll P hP B
    exact ⟨P, hP, B, h5.1, h5.2.1, h5_assoc hAll P hP B, h5.2.2.2⟩
  have h64 : (∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot) → IsShearLiner X := by
    rintro ⟨P, hP, B, hLin, hDist, hAssoc, hAlt⟩
    by_cases hrk3 : rank (Set.univ : Set X) = 3
    · have hPuniv : P = Set.univ :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1
          P Set.univ hP.1 isFlat_univ (Set.subset_univ _) (by rw [hP.2, hrk3])
          (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0)
      have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have hShearP : IsShearLiner P :=
        ((B.isShearLiner_tfae hAP).out 1 4).mp
          (And.intro hLin (And.intro hDist (And.intro hAssoc hAlt)))
      subst hPuniv
      intro H hH x y hxH hyH hxy hdisj
      let eU : LinerEquiv (Set.univ : Set X) X :=
        { toEquiv := Equiv.Set.univ X, map_L_iff := Iff.rfl }
      obtain ⟨A, hAx, hFix⟩ := hShearP (eU ⁻¹' H)
        ⟨eU.isFlatFun.2 H hH.1, isFlat_univ,
          ⟨Set.subset_univ _, fun h => hH.2.2.1.ne (Set.eq_univ_of_forall fun z =>
            h (Set.mem_univ ⟨z, trivial⟩))⟩,
          fun C hC hHC _ => by
            have := hH.2.2.2 (eU '' C) ((eU.isFlat_image_iff C).mpr hC)
              (fun z hz => ⟨⟨z, trivial⟩, hHC hz, rfl⟩) (Set.subset_univ _)
            rcases this with h1 | h1
            · left; ext u; exact ⟨fun hu => h1 ▸ ⟨u, hu, rfl⟩, fun hu => hHC hu⟩
            · right; ext u; exact ⟨fun _ => trivial, fun _ => by
                obtain ⟨v, hv, hve⟩ := h1.symm.subset (Set.mem_univ (eU u))
                exact (eU.injective hve) ▸ hv⟩⟩
        ⟨x, trivial⟩ ⟨y, trivial⟩ hxH hyH (fun h => hxy (congrArg Subtype.val h))
        (by ext ⟨z, hz⟩; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨hz1, hz2⟩
            have : z ∈ line x y ∩ H := ⟨hz1, hz2⟩
            rw [hdisj] at this; exact this)
      refine ⟨{
        toEquiv := eU.toEquiv.symm.trans (A.toEquiv.trans eU.toEquiv)
        map_L_iff := A.map_L_iff
      }, congrArg Subtype.val hAx, ?_⟩
      ext z; simp only [mem_fixSet]
      constructor
      · intro hz
        have : (⟨z, trivial⟩ : Set.univ) ∈ fixSet A := Subtype.ext hz
        rw [hFix] at this; exact this
      · intro hz
        have : (⟨z, trivial⟩ : Set.univ) ∈ fixSet A := hFix ▸ hz
        exact congrArg Subtype.val this
    · exact h34 (h23 (by
        -- For rank ≥ 4, Desarguesian → shear directly via h34 after showing IsHypersymmetric
        -- Actually h34 didn't use hHyp in the rank ≠ 3 branch!
        have hDes := isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk3
        -- Wait: we can just use h34 on any dummy proof? No, better: prove IsRightInversiveDot
        -- from Desarguesian (since every ternar is associative-dot hence right-inversive)!
        rw [isRightInversiveDot_iff_forall_ternar_isRightInversive hAffSp]
        intro Q hQ B'
        have hAPQ := isAffinePlane_of_isAffineSpace_isPlane hAffSp hQ
        have hDesQ : IsDesarguesian Q :=
          (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
            (fun P L hP hL hLP x hx _ h₁ _ h₂ =>
              (hAffSp.isPlayfair P L hP hL hLP x hx).unique h₁ h₂)).mp
            hDes Q hQ hAPQ.isLong_three
        obtain ⟨_, _, _, hAssocDot⟩ := ((B'.isDesarguesian_ternar_tfae hAPQ).out 1 6).mp hDesQ
        have hLoop := B'.dotUnit_isLoop hAPQ
        intro a
        obtain ⟨b, hb, _⟩ := hLoop.2.2 a (B'.eDiagUnit hAPQ)
        refine ⟨b, fun x => ?_⟩
        have h1 : B'.dotUnit hAPQ (B'.dotUnit hAPQ x a) b =
            B'.dotUnit hAPQ x (B'.dotUnit hAPQ a b) :=
          Subtype.ext (hAssocDot x.1 a.1 b.1)
        rw [h1, hb, (hLoop.1 x).2]))
  have h57 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsCommPlus ∧ M.IsAltDot) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufang := by
    intro hAll P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have h5 := hAll P hP B
    have hAssocP := h5_assoc hAll P hP B
    let bl := (B.toTernar hAP).toBiloop
    let nr := bl.toNARing h5.2.1 hAssocP
    have hMoufangPlus : bl.IsMoufangPlus := fun x y z => by
      repeat rw [hAssocP]
    have hMoufangDot : bl.IsMoufangDot := NARing.IsAlt.isMoufang (A := nr) h5.2.2.2
    exact ⟨hMoufangPlus, hMoufangDot⟩
  have h78 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufang) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufangDot :=
    fun h P hP B => (h P hP B).2
  have h89 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufangDot) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsInversiveDot := by
    intro hAll P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hM := hAll P hP B
    have hMU : IsMoufangOp (B.dotUnit hAP) := fun x y z => Subtype.ext (hM x.1 y.1 z.1)
    have hL := B.dotUnit_isLoop hAP
    have hInvU := IsMoufangOp.isInversiveOp
      ⟨fun x => ⟨(hL.1 x).2, (hL.1 x).1⟩, fun a b => ⟨hL.2.2 a b, hL.2.1 a b⟩⟩ hMU
    intro x hx
    obtain ⟨y, hy⟩ := hInvU ⟨x, hx⟩
    refine ⟨y.1, y.2, fun z => ?_⟩
    by_cases hz : z = B.oDiag hAP
    · subst hz
      have h0 := (B.toTernar hAP).operations_properties.2.2.1.2.1
      exact ⟨(congrArg ((B.toTernar hAP).dot y.1) (h0 x).1).trans (h0 y.1).1,
        (congrArg (fun t => (B.toTernar hAP).dot t y.1) (h0 x).2).trans (h0 y.1).2⟩
    · have h1 := hy ⟨z, hz⟩
      exact ⟨congrArg Subtype.val h1.1, congrArg Subtype.val h1.2⟩
  have h91 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsInversiveDot) →
      IsInversiveDot X := by
    intro hAll
    refine ⟨(isRightInversiveDot_iff_forall_ternar_isRightInversive hAffSp).mpr ?_,
            (isLeftInversiveDot_iff_forall_ternar_isLeftInversive hAffSp).mpr ?_⟩
    · intro P hP B a
      obtain ⟨b, hb0, hb⟩ := hAll P hP B a.1 a.2
      exact ⟨⟨b, hb0⟩, fun x => Subtype.ext (hb x.1).2⟩
    · intro P hP B a
      obtain ⟨b, hb0, hb⟩ := hAll P hP B a.1 a.2
      exact ⟨⟨b, hb0⟩, fun x => Subtype.ext (hb x.1).1⟩
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 5 := h45
  tfae_have 5 → 6 := h56
  tfae_have 6 → 4 := h64
  tfae_have 5 → 7 := h57
  tfae_have 7 → 8 := h78
  tfae_have 8 → 9 := h89
  tfae_have 9 → 1 := h91
  tfae_finish

/-- Theorem 38.2.11 (finite order): For an affine space `X` of finite order, `IsInversiveDot X`
is equivalent to the existence of a linear, distributive, Moufang ternar (modulo the
Bruck–Slaby theorem for finite commutative Moufang loops of exponent 3). -/
theorem inversiveDot_iff_exists_finite_moufang (hAffSp : IsAffineSpace X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    (_hFin : LineFinite X)
    (hBS : ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let bl := (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop;
      bl.IsCommPlus → bl.IsMoufangPlus → HasExpThreeOp bl.add bl.zero →
      loopCentre bl.add = {bl.zero} → False) :
    IsInversiveDot X ↔ ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.toBiloop.IsMoufang := by
  constructor
  · intro hInv
    obtain ⟨P, hP, B, hLin, hDist, _, _⟩ := ((inversiveDot_tfae hAffSp hrk).out 1 6).mp hInv
    have hMAll := ((inversiveDot_tfae hAffSp hrk).out 1 7).mp hInv
    have hM := hMAll P hP B
    exact ⟨P, hP, B, hLin, hDist, hM⟩
  · rintro ⟨P, hP, B, hLin, hDist, hM⟩
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let bl := (B.toTernar hAP).toBiloop
    have hAltDot : bl.IsAltDot := bl.isAltDot_of_isMoufangDot hM.2
    have hAssocPlus : bl.IsAssocPlus := by
      by_contra hNA
      have h3 := bl.comm_exp3_trivialCentre_of_not_isAssocPlus hDist hM.1 hNA
      exact hBS P hP B h3.1 hM.1 h3.2.2 h3.2.1
    have h61 := ((inversiveDot_tfae hAffSp hrk).out 6 1).mp
    exact h61 ⟨P, hP, B, hLin, hDist, hAssocPlus, hAltDot⟩

end Liner
