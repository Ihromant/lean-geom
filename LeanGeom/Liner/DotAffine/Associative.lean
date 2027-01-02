import LeanGeom.Liner.DotAffine.Inversive
import LeanGeom.Liner.Scalars

/-!
# Associative-Dot Affine Spaces (Chapter 38, §38.3)

Formalization of §38.3 of *Liner Geometry*:
- Definition 38.3.1 (`IsAssociativeDot`, corrected with `o ∉ line a b` and `o ∉ line b c`)
- Theorem 38.3.2 (`associativeDot_tfae`, Klingenberg)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

private lemma eq_of_isParallel_singleton'' {a x y : X}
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

/-- Definition 38.3.1 (corrected with `o ∉ line a b` and `o ∉ line b c`): An affine liner `X`
is *associative-dot* if for all points `o, a, b, c, d, α, β, γ, δ ∈ X` with
`line a b ∥ line c d ∥ line α β ∥ line γ δ ∦ line a d ∥ line b c ∥ line β γ ∥ line α δ`,
`o ∉ line a b`, `o ∉ line b c`, and `o ∈ line a α ∩ line b β ∩ line c γ`,
we have `o ∈ line d δ`. -/
def IsAssociativeDot (X : Type u) [Liner X] : Prop :=
  ∀ (o a b c d α β γ δ : X),
    IsParallel (line a b) (line c d) →
    IsParallel (line c d) (line α β) →
    IsParallel (line α β) (line γ δ) →
    ¬ IsParallel (line γ δ) (line a d) →
    IsParallel (line a d) (line b c) →
    IsParallel (line b c) (line β γ) →
    IsParallel (line β γ) (line α δ) →
    o ∉ line a b →
    o ∉ line b c →
    o ∈ line a α →
    o ∈ line b β →
    o ∈ line c γ →
    o ∈ line d δ

lemma IsAssociativeDot.subliner_of_isFlat (hAD : IsAssociativeDot X)
    {F : Set X} (hF : IsFlat F) : IsAssociativeDot F := by
  intro o a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 hoab hobc ho1 ho2 ho3
  rw [isParallel_subliner_iff hF] at h1 h2 h3 h4 h5 h6 h7
  exact hAD o.1 a.1 b.1 c.1 d.1 α.1 β.1 γ.1 δ.1 h1 h2 h3 h4 h5 h6 h7 hoab hobc ho1 ho2 ho3

private lemma dotUnit_isAssoc_of_isAssociativeDot (hAP : IsAffinePlane X)
    (hAD : IsAssociativeDot X) (B : AffineBase X) :
    IsAssocOp (B.dotUnit hAP) := by
  let pt : B.diag hAP × B.diag hAP → X := (B.coordChart hAP).symm
  refine ((dot_isAssoc_tfae hAP B).out 1 3).mpr ?_
  intro a b c d α β γ δ ho_ac ho_ad ho_bc
  by_cases hab : a = b
  · subst hab
    have hαβ : α = β := by
      have h1 := ((o_mem_line_pt_iff hAP B a c α γ).mp ho_ac)
      have h2 := ((o_mem_line_pt_iff hAP B a c β γ).mp ho_bc)
      rcases h1 with ⟨_, k₁, hk₁a, hk₁α⟩
      rcases h2 with ⟨_, k₂, hk₂a, hk₂β⟩
      have hLoop := B.dotUnit_isLoop hAP
      have hk : k₁ = k₂ := (hLoop.2.2 a c).unique hk₁a hk₂a
      rw [← hk] at hk₂β
      exact (hLoop.2.1 k₁ γ).unique hk₁α hk₂β
    subst hαβ; exact ho_ad
  by_cases hcd : c = d
  · subst hcd
    have hγδ : γ = δ := by
      have h1 := ((o_mem_line_pt_iff hAP B a c α γ).mp ho_ac)
      have h2 := ((o_mem_line_pt_iff hAP B a c α δ).mp ho_ad)
      rcases h1 with ⟨_, k₁, hk₁a, hk₁γ⟩
      rcases h2 with ⟨_, k₂, hk₂a, hk₂δ⟩
      have hLoop := B.dotUnit_isLoop hAP
      have hk : k₁ = k₂ := (hLoop.2.2 a c).unique hk₁a hk₂a
      rw [← hk₁γ, ← hk₂δ, hk]
    subst hγδ; exact ho_bc
  have hαβ : α ≠ β := by
    rintro rfl
    have h1 := ((o_mem_line_pt_iff hAP B a c α γ).mp ho_ac)
    have h2 := ((o_mem_line_pt_iff hAP B b c α γ).mp ho_bc)
    rcases h1 with ⟨_, k₁, hk₁a, hk₁α⟩
    rcases h2 with ⟨_, k₂, hk₂b, hk₂α⟩
    have hLoop := B.dotUnit_isLoop hAP
    have hk : k₁ = k₂ := (hLoop.2.2 α γ).unique hk₁α hk₂α
    rw [← hk] at hk₂b
    exact hab ((hLoop.2.1 k₁ c).unique hk₁a hk₂b)
  have hγδ : γ ≠ δ := by
    rintro rfl
    have h1 := ((o_mem_line_pt_iff hAP B a c α γ).mp ho_ac)
    have h2 := ((o_mem_line_pt_iff hAP B a d α γ).mp ho_ad)
    rcases h1 with ⟨_, k₁, hk₁a, hk₁γ⟩
    rcases h2 with ⟨_, k₂, hk₂a, hk₂γ⟩
    have hLoop := B.dotUnit_isLoop hAP
    have hk : k₁ = k₂ := (hLoop.2.2 α γ).unique hk₁γ hk₂γ
    rw [← hk₁a, ← hk₂a, hk] at hcd
    exact hcd rfl
  let pa : X := pt (a.1, d.1)
  let pb : X := pt (a.1, c.1)
  let pc : X := pt (b.1, c.1)
  let pd : X := pt (b.1, d.1)
  let pα : X := pt (α.1, δ.1)
  let pβ : X := pt (α.1, γ.1)
  let pγ : X := pt (β.1, γ.1)
  let pδ : X := pt (β.1, δ.1)
  have hab_pt : pa ≠ pb := fun h => hcd (Subtype.ext
    (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm)
  have hcd_pt : pc ≠ pd := fun h => hcd (Subtype.ext
    (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)))
  have hαβ_pt : pα ≠ pβ := fun h => hγδ (Subtype.ext
    (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm)
  have hγδ_pt : pγ ≠ pδ := fun h => hγδ (Subtype.ext
    (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)))
  have had_pt : pa ≠ pd := fun h => hab (Subtype.ext
    (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)))
  have hbc_pt : pb ≠ pc := fun h => hab (Subtype.ext
    (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)))
  have hβγ_pt : pβ ≠ pγ := fun h => hαβ (Subtype.ext
    (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)))
  have hαδ_pt : pα ≠ pδ := fun h => hαβ (Subtype.ext
    (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)))
  have hl_ab : line pa pb = B.vertLine hAP a.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP a.1.1).1 (B.fromCoord_spec hAP (a.1, d.1)).1
      (B.fromCoord_spec hAP (a.1, c.1)).1 hab_pt
  have hl_cd : line pc pd = B.vertLine hAP b.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP b.1.1).1 (B.fromCoord_spec hAP (b.1, c.1)).1
      (B.fromCoord_spec hAP (b.1, d.1)).1 hcd_pt
  have hl_αβ : line pα pβ = B.vertLine hAP α.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP α.1.1).1 (B.fromCoord_spec hAP (α.1, δ.1)).1
      (B.fromCoord_spec hAP (α.1, γ.1)).1 hαβ_pt
  have hl_γδ : line pγ pδ = B.vertLine hAP β.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP β.1.1).1 (B.fromCoord_spec hAP (β.1, γ.1)).1
      (B.fromCoord_spec hAP (β.1, δ.1)).1 hγδ_pt
  have hl_ad : line pa pd = B.horizLine hAP d.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP d.1.1).1 (B.fromCoord_spec hAP (a.1, d.1)).2
      (B.fromCoord_spec hAP (b.1, d.1)).2 had_pt
  have hl_bc : line pb pc = B.horizLine hAP c.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP c.1.1).1 (B.fromCoord_spec hAP (a.1, c.1)).2
      (B.fromCoord_spec hAP (b.1, c.1)).2 hbc_pt
  have hl_βγ : line pβ pγ = B.horizLine hAP γ.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP γ.1.1).1 (B.fromCoord_spec hAP (α.1, γ.1)).2
      (B.fromCoord_spec hAP (β.1, γ.1)).2 hβγ_pt
  have hl_αδ : line pα pδ = B.horizLine hAP δ.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP δ.1.1).1 (B.fromCoord_spec hAP (α.1, δ.1)).2
      (B.fromCoord_spec hAP (β.1, δ.1)).2 hαδ_pt
  have ho_not_ab : B.o ∉ line pa pb := by
    rw [hl_ab, B.vertLine_eq_setOf_fst hAP a.1]
    intro h
    exact a.2 ((congrArg Prod.fst (B.coordChart_o hAP)).symm.trans h).symm
  have ho_not_bc : B.o ∉ line pb pc := by
    rw [hl_bc, B.horizLine_eq_setOf_snd hAP c.1]
    intro h
    exact c.2 ((congrArg Prod.snd (B.coordChart_o hAP)).symm.trans h).symm
  refine hAD B.o pa pb pc pd pα pβ pγ pδ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ho_not_ab ho_not_bc
    ho_ad ho_ac ho_bc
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
    exact B.not_isParallel_vertLine_horizLine hAP β.1.1 d.1.1
  · rw [hl_ad, hl_bc]
    exact hAP.isParallel_trans (B.horizLine_spec hAP d.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP c.1.1).1 (B.horizLine_spec hAP d.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP c.1.1).2.2)
  · rw [hl_bc, hl_βγ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP c.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP γ.1.1).1 (B.horizLine_spec hAP c.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP γ.1.1).2.2)
  · rw [hl_βγ, hl_αδ]
    exact hAP.isParallel_trans (B.horizLine_spec hAP γ.1.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP δ.1.1).1 (B.horizLine_spec hAP γ.1.1).2.2
      (isParallel_symm (B.horizLine_spec hAP δ.1.1).2.2)

private lemma isAssociativeDot_of_isDilationLiner (hAffSp : IsAffineSpace X)
    (hDil : IsDilationLiner X) : IsAssociativeDot X := by
  intro o a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 ho_ab ho_bc ho_aα ho_bβ ho_cγ
  by_cases hab : a = b
  · subst hab
    have hcd : c = d := eq_of_isParallel_singleton'' h1
    have hαβ : α = β := eq_of_isParallel_singleton'' (hcd ▸ h2)
    have hγδ : γ = δ := eq_of_isParallel_singleton'' (hαβ ▸ h3)
    subst hcd; subst hαβ; subst hγδ; exact ho_cγ
  by_cases had : a = d
  · subst had
    have hbc : b = c := eq_of_isParallel_singleton'' h5
    have hβγ : β = γ := eq_of_isParallel_singleton'' (hbc ▸ h6)
    have hαδ : α = δ := eq_of_isParallel_singleton'' (hβγ ▸ h7)
    subst hbc; subst hβγ; subst hαδ; exact ho_aα
  have hcd : c ≠ d := fun h => hab (eq_of_isParallel_singleton'' (isParallel_symm (h ▸ h1)))
  have hαβ : α ≠ β := fun h => hcd (eq_of_isParallel_singleton'' (isParallel_symm (h ▸ h2)))
  have hγδ : γ ≠ δ := fun h => hαβ (eq_of_isParallel_singleton'' (isParallel_symm (h ▸ h3)))
  have hbc : b ≠ c := fun h => had (eq_of_isParallel_singleton'' (isParallel_symm (h ▸ h5)))
  have hβγ : β ≠ γ := fun h => hbc (eq_of_isParallel_singleton'' (isParallel_symm (h ▸ h6)))
  have hαδ : α ≠ δ := fun h => hβγ (eq_of_isParallel_singleton'' (isParallel_symm (h ▸ h7)))
  have hPA := isProaffine_of_isAffine hAffSp.isAffine
  have hReg := hAffSp.isRegular
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hLcd : IsLine (line c d) := ⟨c, d, hcd, rfl⟩
  have hLαβ : IsLine (line α β) := ⟨α, β, hαβ, rfl⟩
  have hLγδ : IsLine (line γ δ) := ⟨γ, δ, hγδ, rfl⟩
  have hLad : IsLine (line a d) := ⟨a, d, had, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have hLβγ : IsLine (line β γ) := ⟨β, γ, hβγ, rfl⟩
  have hLαδ : IsLine (line α δ) := ⟨α, δ, hαδ, rfl⟩
  have hob : o ≠ b := fun h => ho_ab (h ▸ pair_subset_line a b (Or.inr rfl))
  have hoa : o ≠ a := fun h => ho_ab (h ▸ pair_subset_line a b (Or.inl rfl))
  have hoc : o ≠ c := fun h => ho_bc (h ▸ pair_subset_line b c (Or.inr rfl))
  have hoβ : o ≠ β := by
    rintro rfl
    have hpar_ab_αβ : IsParallel (line a b) (line α o) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLcd hLαβ h1 h2
    have hoα : o ≠ α := hαβ.symm
    have ha_αo : a ∈ line α o := by
      have := line_eq_of_mem ho_aα (pair_subset_line a α (Or.inr rfl)) hoα
      rw [line_comm α o, this]; exact pair_subset_line a α (Or.inl rfl)
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line α o)
      ⟨a, pair_subset_line a b (Or.inl rfl), ha_αo⟩).mp hpar_ab_αβ
    exact ho_ab (heq ▸ pair_subset_line α o (Or.inr rfl))
  -- Construct dilation D with D o = o and D b = β
  have hexD : ∃ D : LinerEquiv X X, IsDilation D ∧ D o = o ∧ D b = β := by
    by_cases hbβ : b = β
    · subst hbβ; exact ⟨1, isDilation_one, rfl, rfl⟩
    · have hβ_ob : β ∈ line o b := by
        have := line_eq_of_mem ho_bβ (pair_subset_line b β (Or.inl rfl)) hob
        rw [this]; exact pair_subset_line b β (Or.inr rfl)
      exact hDil o b β hob hoβ hbβ hβ_ob
  obtain ⟨D, hD, hDo, hDb⟩ := hexD
  have hD_line_eq : ∀ {x y : X}, x ≠ y → IsParallel (D '' line x y) (line x y) :=
    fun hxy => hD (line _ _) ⟨_, _, hxy, rfl⟩
  -- Show D a = α
  have hDa : D a = α := by
    have hDa_αβ : D a ∈ line α β := by
      have hpar1 : IsParallel (D '' line a b) (line α β) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ((D.isLine_image_iff _).mpr hLab) hLab hLαβ (hD_line_eq hab)
          (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLcd hLαβ h1 h2)
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr hLab)) (isFlat_line α β)
        ⟨β, ⟨b, pair_subset_line a b (Or.inr rfl), hDb⟩,
          pair_subset_line α β (Or.inr rfl)⟩).mp hpar1
      exact heq ▸ ⟨a, pair_subset_line a b (Or.inl rfl), rfl⟩
    have hDa_oa : D a ∈ line o a := by
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr ⟨o, a, hoa, rfl⟩)) (isFlat_line o a)
        ⟨o, ⟨o, pair_subset_line o a (Or.inl rfl), hDo⟩,
          pair_subset_line o a (Or.inl rfl)⟩).mp (hD_line_eq hoa)
      exact heq ▸ ⟨a, pair_subset_line o a (Or.inr rfl), rfl⟩
    have hα_oa : α ∈ line o a := by
      by_cases haα : a = α
      · subst haα; exact pair_subset_line o a (Or.inr rfl)
      · have := line_eq_of_mem ho_aα (pair_subset_line a α (Or.inl rfl)) hoa
        rw [this]; exact pair_subset_line a α (Or.inr rfl)
    by_contra hne
    have heq_oa_αβ : line o a = line α β :=
      IsLine.eq_of_mem_two ⟨o, a, hoa, rfl⟩ hLαβ hDa_oa hα_oa hDa_αβ
        (pair_subset_line α β (Or.inl rfl)) hne
    have hpar_oa_ab : IsParallel (line o a) (line a b) := by
      rw [heq_oa_αβ]
      exact isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        hLab hLcd hLαβ h1 h2)
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line o a) (isFlat_line a b)
      ⟨a, pair_subset_line o a (Or.inr rfl), pair_subset_line a b (Or.inl rfl)⟩).mp hpar_oa_ab
    exact ho_ab (heq ▸ pair_subset_line o a (Or.inl rfl))
  -- Show D c = γ
  have hDc : D c = γ := by
    have hDc_βγ : D c ∈ line β γ := by
      have hpar1 : IsParallel (D '' line b c) (line β γ) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ((D.isLine_image_iff _).mpr hLbc) hLbc hLβγ (hD_line_eq hbc) h6
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr hLbc)) (isFlat_line β γ)
        ⟨β, ⟨b, pair_subset_line b c (Or.inl rfl), hDb⟩,
          pair_subset_line β γ (Or.inl rfl)⟩).mp hpar1
      exact heq ▸ ⟨c, pair_subset_line b c (Or.inr rfl), rfl⟩
    have hDc_oc : D c ∈ line o c := by
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr ⟨o, c, hoc, rfl⟩)) (isFlat_line o c)
        ⟨o, ⟨o, pair_subset_line o c (Or.inl rfl), hDo⟩,
          pair_subset_line o c (Or.inl rfl)⟩).mp (hD_line_eq hoc)
      exact heq ▸ ⟨c, pair_subset_line o c (Or.inr rfl), rfl⟩
    have hγ_oc : γ ∈ line o c := by
      by_cases hcγ : c = γ
      · subst hcγ; exact pair_subset_line o c (Or.inr rfl)
      · have := line_eq_of_mem ho_cγ (pair_subset_line c γ (Or.inl rfl)) hoc
        rw [this]; exact pair_subset_line c γ (Or.inr rfl)
    by_contra hne
    have heq_oc_βγ : line o c = line β γ :=
      IsLine.eq_of_mem_two ⟨o, c, hoc, rfl⟩ hLβγ hDc_oc hγ_oc hDc_βγ
        (pair_subset_line β γ (Or.inr rfl)) hne
    have hpar_oc_bc : IsParallel (line o c) (line b c) := by
      rw [heq_oc_βγ]; exact isParallel_symm h6
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line o c) (isFlat_line b c)
      ⟨c, pair_subset_line o c (Or.inr rfl), pair_subset_line b c (Or.inr rfl)⟩).mp hpar_oc_bc
    exact ho_bc (heq ▸ pair_subset_line o c (Or.inl rfl))
  -- Show D d = δ
  have hDd : D d = δ := by
    have hDd_αδ : D d ∈ line α δ := by
      have hpar1 : IsParallel (D '' line a d) (line α δ) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ((D.isLine_image_iff _).mpr hLad) hLad hLαδ (hD_line_eq had)
          (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLad hLbc hLαδ h5
            (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLbc hLβγ hLαδ h6 h7))
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr hLad)) (isFlat_line α δ)
        ⟨α, ⟨a, pair_subset_line a d (Or.inl rfl), hDa⟩,
          pair_subset_line α δ (Or.inl rfl)⟩).mp hpar1
      exact heq ▸ ⟨d, pair_subset_line a d (Or.inr rfl), rfl⟩
    have hDd_γδ : D d ∈ line γ δ := by
      have hpar1 : IsParallel (D '' line c d) (line γ δ) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ((D.isLine_image_iff _).mpr hLcd) hLcd hLγδ (hD_line_eq hcd)
          (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLcd hLαβ hLγδ h2 h3)
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr hLcd)) (isFlat_line γ δ)
        ⟨γ, ⟨c, pair_subset_line c d (Or.inl rfl), hDc⟩,
          pair_subset_line γ δ (Or.inl rfl)⟩).mp hpar1
      exact heq ▸ ⟨d, pair_subset_line c d (Or.inr rfl), rfl⟩
    by_contra hne
    have heq : line γ δ = line α δ :=
      IsLine.eq_of_mem_two hLγδ hLαδ hDd_γδ (pair_subset_line γ δ (Or.inr rfl))
        hDd_αδ (pair_subset_line α δ (Or.inr rfl)) hne
    exact h4 (by
      rw [heq]
      exact isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        hLad hLbc hLαδ h5
        (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLbc hLβγ hLαδ h6 h7)))
  by_cases hod : o = d
  · rw [hod]; exact pair_subset_line d δ (Or.inl rfl)
  · have hδ_od : δ ∈ line o d := by
      have heq := (isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine ((D.isLine_image_iff _).mpr ⟨o, d, hod, rfl⟩)) (isFlat_line o d)
        ⟨o, ⟨o, pair_subset_line o d (Or.inl rfl), hDo⟩,
          pair_subset_line o d (Or.inl rfl)⟩).mp (hD_line_eq hod)
      exact heq ▸ ⟨d, pair_subset_line o d (Or.inr rfl), hDd⟩
    by_cases hdδ : d = δ
    · have hDo_d : D d = d := hDd.trans hdδ.symm
      by_cases hD1 : D = 1
      · have haα : a = α := by rw [← hDa, hD1]; rfl
        rw [← haα, line_self] at ho_aα
        exact (hoa (Set.mem_singleton_iff.mp ho_aα)).elim
      · exact False.elim (hD1 (hD.eq_one_of_two_fixed hAffSp.three_le_rank hod hDo hDo_d))
    · have := line_eq_of_mem (pair_subset_line o d (Or.inr rfl)) hδ_od hdδ
      rw [this]; exact pair_subset_line o d (Or.inl rfl)

/-- Theorem 38.3.2 (Klingenberg, 1955): Equivalent characterizations of associative-dot
affine spaces. -/
theorem associativeDot_tfae (hAffSp : IsAffineSpace X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    List.TFAE [
      IsAssociativeDot X,
      IsDesarguesian X,
      IsDilationLiner X,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsAssocDot,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc,
      ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc
    ] := by
  have h14 : IsAssociativeDot X → ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsAssocDot := by
    intro hAD P hP B x y z
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    change (B.toTernar hAP).dot ((B.toTernar hAP).dot x y) z =
      (B.toTernar hAP).dot x ((B.toTernar hAP).dot y z)
    have h0 := (B.toTernar hAP).operations_properties.2.2.1.2.1
    by_cases hx : x = B.oDiag hAP
    · subst hx
      change (B.toTernar hAP).dot ((B.toTernar hAP).dot (B.toTernar hAP).zero y) z =
        (B.toTernar hAP).dot (B.toTernar hAP).zero ((B.toTernar hAP).dot y z)
      rw [(h0 y).2, (h0 z).2, (h0 _).2]
    by_cases hy : y = B.oDiag hAP
    · subst hy
      change (B.toTernar hAP).dot ((B.toTernar hAP).dot x (B.toTernar hAP).zero) z =
        (B.toTernar hAP).dot x ((B.toTernar hAP).dot (B.toTernar hAP).zero z)
      rw [(h0 x).1, (h0 z).2, (h0 x).1]
    by_cases hz : z = B.oDiag hAP
    · subst hz
      change (B.toTernar hAP).dot ((B.toTernar hAP).dot x y) (B.toTernar hAP).zero =
        (B.toTernar hAP).dot x ((B.toTernar hAP).dot y (B.toTernar hAP).zero)
      rw [(h0 _).1, (h0 y).1, (h0 x).1]
    have hAssocU := dotUnit_isAssoc_of_isAssociativeDot hAP (hAD.subliner_of_isFlat hP.1) B
    exact congrArg Subtype.val (hAssocU ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)
  have h45 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsAssocDot) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc := by
    intro hAll
    have hInvDot : ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar
        (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsInversiveDot := by
      intro P hP B
      have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have hAssoc := hAll P hP B
      have hLoop := B.dotUnit_isLoop hAP
      intro x hx
      obtain ⟨y, hy, _⟩ := hLoop.2.2 ⟨x, hx⟩ (B.eDiagUnit hAP)
      have hyx : B.dotUnit hAP y ⟨x, hx⟩ = B.eDiagUnit hAP := by
        obtain ⟨z, hz, _⟩ := hLoop.2.1 ⟨x, hx⟩ (B.eDiagUnit hAP)
        have hzy : z = y := by
          have h1 : B.dotUnit hAP z (B.dotUnit hAP ⟨x, hx⟩ y) =
              B.dotUnit hAP (B.dotUnit hAP z ⟨x, hx⟩) y :=
            Subtype.ext (hAssoc z.1 x y.1).symm
          rw [hy, hz, (hLoop.1 z).2, (hLoop.1 y).1] at h1
          exact h1
        rwa [← hzy]
      refine ⟨y.1, y.2, fun z => ⟨?_, ?_⟩⟩
      · have h1 := hAssoc y.1 x z
        rw [← h1]
        change (B.toTernar hAP).dot ((B.toTernar hAP).dot y.1 x) z = z
        have he : (B.toTernar hAP).dot y.1 x = (B.toTernar hAP).one := congrArg Subtype.val hyx
        rw [he]; exact ((B.toTernar hAP).operations_properties.2.2.1.1 z).1
      · have h1 := hAssoc z x y.1
        rw [h1]
        change (B.toTernar hAP).dot z ((B.toTernar hAP).dot x y.1) = z
        have he : (B.toTernar hAP).dot x y.1 = (B.toTernar hAP).one := congrArg Subtype.val hy
        rw [he]; exact ((B.toTernar hAP).operations_properties.2.2.1.1 z).2
    have h5 := ((inversiveDot_tfae hAffSp hrk).out 9 5).mp hInvDot
    have hComm : IsCommutativePlus X :=
      (isCommutativePlus_iff_forall_ternar_isComm hAffSp).mpr (fun P hP B => (h5 P hP B).2.2.1)
    have hAssocPlus := (isAssociativePlus_iff_forall_ternar_isAssoc hAffSp).mp
      (isAssociativePlus_of_isCommutativePlus hAffSp hComm)
    intro P hP B
    exact ⟨(h5 P hP B).1, (h5 P hP B).2.1, hAssocPlus P hP B, hAll P hP B⟩
  have h56 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc) →
      ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc := by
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
    exact ⟨P, hP, B, hAll P hP B⟩
  have h62 : (∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc) → IsDesarguesian X := by
    rintro ⟨P, hP, B, hLin, hDist, hAssoc⟩
    by_cases hrk3 : rank (Set.univ : Set X) = 3
    · have hPuniv : P = Set.univ :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1
          P Set.univ hP.1 isFlat_univ (Set.subset_univ _) (by rw [hP.2, hrk3])
          (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0)
      have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have hDesP : IsDesarguesian P :=
        ((B.isDesarguesian_ternar_tfae hAP).out 6 1).mp
          (And.intro hLin (And.intro hDist hAssoc))
      subst hPuniv
      let eU : LinerEquiv (Set.univ : Set X) X :=
        { toEquiv := Equiv.Set.univ X, map_L_iff := Iff.rfl }
      exact eU.isDesarguesian_iff.mp hDesP
    · exact isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk3
  have h23 : IsDesarguesian X → IsDilationLiner X :=
    (isDesarguesian_iff_isDilationLiner hAffSp).mp
  have h32 : IsDilationLiner X → IsDesarguesian X :=
    (isDesarguesian_iff_isDilationLiner hAffSp).mpr
  have h31 : IsDilationLiner X → IsAssociativeDot X :=
    isAssociativeDot_of_isDilationLiner hAffSp
  tfae_have 1 → 4 := h14
  tfae_have 4 → 5 := h45
  tfae_have 5 → 6 := h56
  tfae_have 6 → 2 := h62
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_have 3 → 1 := h31
  tfae_finish

end Liner
