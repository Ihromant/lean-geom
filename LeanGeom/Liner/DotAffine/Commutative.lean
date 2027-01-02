import LeanGeom.Liner.DotAffine.Associative
import LeanGeom.Liner.Pappian

/-!
# Commutative-Dot Affine Spaces (Chapter 38, §38.4)

Formalization of §38.4 of *Liner Geometry*:
- Definition 38.4.1 (`IsCommutativeDot`)
- Lemma 38.4.3 (`isRightInversiveDot_of_isCommutativeDot`)
- Theorem 38.4.4 (`commutativeDot_tfae`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

private lemma mem_flat_of_isParallel_line''' {F : Set X} (hF : IsFlat F)
    {p q r s : X} (hpar : IsParallel (line p q) (line r s))
    (hr : r ∈ F) (hs : s ∈ F) (hp : p ∈ F) : q ∈ F := by
  have hsub := hpar.1 p (pair_subset_line p q (Or.inl rfl))
  have hq : q ∈ flatHull (insert p (line r s)) :=
    hsub (pair_subset_line p q (Or.inr rfl))
  exact flatHull_minimal hF (Set.insert_subset hp (hF r hr s hs)) hq

private lemma eq_of_isParallel_singleton''' {a x y : X}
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

/-- Definition 38.4.1: An affine liner `X` is *commutative-dot* if for all points
`a, b, c, α, β, γ ∈ X` with
`line a b ∥ line α c ∥ line β γ ∦ line b c ∥ line a γ ∥ line α β`,
the lines `line a α`, `line b β`, `line c γ` are paraconcurrent. -/
def IsCommutativeDot (X : Type u) [Liner X] : Prop :=
  ∀ (a b c α β γ : X),
    IsParallel (line a b) (line α c) →
    IsParallel (line α c) (line β γ) →
    ¬ IsParallel (line β γ) (line b c) →
    IsParallel (line b c) (line a γ) →
    IsParallel (line a γ) (line α β) →
    AreParaconcurrent ({line a α, line b β, line c γ} : Set (Set X))

lemma IsCommutativeDot.subliner_of_isFlat (hCD : IsCommutativeDot X)
    {F : Set X} (hF : IsFlat F) : IsCommutativeDot F := by
  intro a b c α β γ h1 h2 h3 h4 h5
  rw [isParallel_subliner_iff hF] at h1 h2 h3 h4 h5
  have hpc := hCD a.1 b.1 c.1 α.1 β.1 γ.1 h1 h2 h3 h4 h5
  have hIsLine : ∀ (x y : F), IsLine (line x.1 y.1) → IsLine (line x y) := by
    rintro x y ⟨u, v, huv, heq⟩
    have hne : x ≠ y := by
      rintro rfl
      rw [line_self] at heq
      have hu : u = x.1 := Set.mem_singleton_iff.mp (heq ▸ pair_subset_line u v (Or.inl rfl))
      have hv : v = x.1 := Set.mem_singleton_iff.mp (heq ▸ pair_subset_line u v (Or.inr rfl))
      exact huv (hu.trans hv.symm)
    exact ⟨x, y, hne, rfl⟩
  rcases hpc with ⟨hL, hpar⟩ | ⟨hL, o, ho, huniq⟩
  · left
    refine ⟨?_, ?_⟩
    · rintro L (rfl | rfl | rfl)
      · exact hIsLine a α (hL _ (Or.inl rfl))
      · exact hIsLine b β (hL _ (Or.inr (Or.inl rfl)))
      · exact hIsLine c γ (hL _ (Or.inr (Or.inr rfl)))
    · rintro L (rfl | rfl | rfl) M (rfl | rfl | rfl)
      all_goals
        rw [isParallel_subliner_iff hF]
        exact hpar _ (by simp) _ (by simp)
  · right
    have ho_aα : o ∈ line a.1 α.1 := ho _ (Or.inl rfl)
    have hoF : o ∈ F := hF a.1 a.2 α.1 α.2 ho_aα
    refine ⟨?_, ⟨o, hoF⟩, ?_, ?_⟩
    · rintro L (rfl | rfl | rfl)
      · exact hIsLine a α (hL _ (Or.inl rfl))
      · exact hIsLine b β (hL _ (Or.inr (Or.inl rfl)))
      · exact hIsLine c γ (hL _ (Or.inr (Or.inr rfl)))
    · rintro L (rfl | rfl | rfl)
      · exact ho _ (Or.inl rfl)
      · exact ho _ (Or.inr (Or.inl rfl))
      · exact ho _ (Or.inr (Or.inr rfl))
    · intro p hp
      refine Subtype.ext (huniq p.1 ?_)
      rintro L (rfl | rfl | rfl)
      · exact hp _ (Or.inl rfl)
      · exact hp _ (Or.inr (Or.inl rfl))
      · exact hp _ (Or.inr (Or.inr rfl))

/-- Lemma 38.4.3: Every commutative-dot affine space is right-inversive-dot. -/
theorem isRightInversiveDot_of_isCommutativeDot (hAffSp : IsAffineSpace X)
    (hCD : IsCommutativeDot X) : IsRightInversiveDot X := by
  intro D hD o a c α γ b d β δ ho ha hc hα hγ hb hd hβ hδ h1 h2 h3 h4 h5 h6 h7 ho_bβ
  have hPA := isProaffine_of_isAffine hAffSp.isAffine
  have hReg := hAffSp.isRegular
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
  have hpar_ab_αβ : IsParallel (line a b) (line α β) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLcd hLαβ h1 h2
  have hpar_ab_γδ : IsParallel (line a b) (line γ δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLαβ hLγδ hpar_ab_αβ h3
  have hpar_cd_γδ : IsParallel (line c d) (line γ δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLcd hLαβ hLγδ h2 h3
  have hpar_ad_βγ : IsParallel (line a d) (line β γ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLad hLbc hLβγ h5 h6
  have hpar_ad_αδ : IsParallel (line a d) (line α δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLad hLβγ hLαδ hpar_ad_βγ h7
  have hpar_bc_αδ : IsParallel (line b c) (line α δ) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLbc hLβγ hLαδ h6 h7
  have hbβ : b ≠ β := by
    rintro rfl
    rw [line_self, Set.mem_singleton_iff] at ho_bβ
    exact hb (ho_bβ ▸ ho)
  have hnot_ab_ad : ¬ IsParallel (line a b) (line a d) := fun h =>
    h4 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLγδ hLab hLad
      (isParallel_symm hpar_ab_γδ) h)
  -- Degenerate case a = α
  by_cases haα : a = α
  · subst haα
    have heq_ab : line a b = line a β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a β)
        ⟨a, pair_subset_line a b (Or.inl rfl), pair_subset_line a β (Or.inl rfl)⟩).mp hpar_ab_αβ
    have heq_bβ : line b β = line a b :=
      IsLine.line_eq hLab (pair_subset_line a b (Or.inr rfl))
        (heq_ab ▸ pair_subset_line a β (Or.inr rfl)) hbβ
    have hoa : o = a := by
      by_contra hne
      have hDeq : D = line a b :=
        IsLine.eq_of_mem_two hD hLab ho ha (heq_bβ ▸ ho_bβ)
          (pair_subset_line a b (Or.inl rfl)) hne
      exact hb (hDeq ▸ pair_subset_line a b (Or.inr rfl))
    have heq_ad : line a d = line a δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line a δ)
        ⟨a, pair_subset_line a d (Or.inl rfl), pair_subset_line a δ (Or.inl rfl)⟩).mp hpar_ad_αδ
    have hdδ : d ≠ δ := by
      rintro rfl
      have heq_cd : line c d = line γ d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line γ d)
          ⟨d, pair_subset_line c d (Or.inr rfl), pair_subset_line γ d (Or.inr rfl)⟩).mp hpar_cd_γδ
      have hcγ : c = γ := by
        by_contra hne
        have hDeq : D = line c d :=
          IsLine.eq_of_mem_two hD hLcd hc hγ (pair_subset_line c d (Or.inl rfl))
            (heq_cd ▸ pair_subset_line γ d (Or.inl rfl)) hne
        exact hd (hDeq ▸ pair_subset_line c d (Or.inr rfl))
      subst hcγ
      have heq_bc : line b c = line β c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line β c)
          ⟨c, pair_subset_line b c (Or.inr rfl), pair_subset_line β c (Or.inr rfl)⟩).mp h6
      have heq_bβ' : line b β = line b c :=
        IsLine.line_eq hLbc (pair_subset_line b c (Or.inl rfl))
          (heq_bc ▸ pair_subset_line β c (Or.inl rfl)) hbβ
      exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLbc hLad
        (by rw [← heq_bβ, heq_bβ']; exact isParallel_refl _) (isParallel_symm h5))
    rw [hoa, IsLine.line_eq hLad (pair_subset_line a d (Or.inr rfl))
      (heq_ad ▸ pair_subset_line a δ (Or.inr rfl)) hdδ]
    exact pair_subset_line a d (Or.inl rfl)
  -- Degenerate case c = γ
  by_cases hcγ : c = γ
  · subst hcγ
    have heq_bc : line b c = line β c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line β c)
        ⟨c, pair_subset_line b c (Or.inr rfl), pair_subset_line β c (Or.inr rfl)⟩).mp h6
    have heq_bβ : line b β = line b c :=
      IsLine.line_eq hLbc (pair_subset_line b c (Or.inl rfl))
        (heq_bc ▸ pair_subset_line β c (Or.inl rfl)) hbβ
    have hoc : o = c := by
      by_contra hne
      have hDeq : D = line b c :=
        IsLine.eq_of_mem_two hD hLbc ho hc (heq_bβ ▸ ho_bβ)
          (pair_subset_line b c (Or.inr rfl)) hne
      exact hb (hDeq ▸ pair_subset_line b c (Or.inl rfl))
    have heq_cd : line c d = line c δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c δ)
        ⟨c, pair_subset_line c d (Or.inl rfl), pair_subset_line c δ (Or.inl rfl)⟩).mp hpar_cd_γδ
    have hdδ : d ≠ δ := by
      rintro rfl
      have heq_ad : line a d = line α d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line α d)
          ⟨d, pair_subset_line a d (Or.inr rfl), pair_subset_line α d (Or.inr rfl)⟩).mp hpar_ad_αδ
      exact haα (by
        by_contra hne
        have hDeq : D = line a d :=
          IsLine.eq_of_mem_two hD hLad ha hα (pair_subset_line a d (Or.inl rfl))
            (heq_ad ▸ pair_subset_line α d (Or.inl rfl)) hne
        exact hd (hDeq ▸ pair_subset_line a d (Or.inr rfl)))
    rw [hoc, IsLine.line_eq hLcd (pair_subset_line c d (Or.inr rfl))
      (heq_cd ▸ pair_subset_line c δ (Or.inr rfl)) hdδ]
    exact pair_subset_line c d (Or.inl rfl)
  -- Non-degenerate: a ≠ c and α ≠ γ
  have hac : a ≠ c := by
    rintro rfl
    exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLbc hLad
      (by rw [line_comm b a]; exact isParallel_refl _) (isParallel_symm h5))
  have hαγ : α ≠ γ := by
    rintro rfl
    have hnot_αβ_βγ : ¬ IsParallel (line α β) (line β α) := fun h =>
      hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLαβ hLad
        hpar_ab_αβ (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLαβ hLβγ hLad
          h (isParallel_symm hpar_ad_βγ)))
    exact hnot_αβ_βγ (by rw [line_comm β α]; exact isParallel_refl _)
  -- Case a = γ
  by_cases haγ : a = γ
  · subst haγ
    have heq_ab_aδ : line a b = line a δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a δ)
        ⟨a, pair_subset_line a b (Or.inl rfl), pair_subset_line a δ (Or.inl rfl)⟩).mp hpar_ab_γδ
    have heq_ad_βa : line a d = line β a :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line β a)
        ⟨a, pair_subset_line a d (Or.inl rfl), pair_subset_line β a (Or.inr rfl)⟩).mp hpar_ad_βγ
    by_cases hβd : β = d
    · subst hβd
      have heq_cd : line c β = line α β :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c β) (isFlat_line α β)
          ⟨β, pair_subset_line c β (Or.inr rfl), pair_subset_line α β (Or.inr rfl)⟩).mp h2
      have hcα : c = α := by
        by_contra hne
        exact hd (IsLine.eq_of_mem_two hD hLcd hc hα (pair_subset_line c β (Or.inl rfl))
          (heq_cd ▸ pair_subset_line α β (Or.inl rfl)) hne ▸ pair_subset_line c β (Or.inr rfl))
      subst hcα
      have heq_bc : line b c = line c δ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line c δ)
          ⟨c, pair_subset_line b c (Or.inr rfl), pair_subset_line c δ (Or.inl rfl)⟩).mp hpar_bc_αδ
      have hbδ : b = δ := by
        by_contra hne
        have : line a b = line b c :=
          IsLine.eq_of_mem_two hLab hLbc (pair_subset_line a b (Or.inr rfl))
            (heq_ab_aδ ▸ pair_subset_line a δ (Or.inr rfl))
            (pair_subset_line b c (Or.inl rfl)) (heq_bc ▸ pair_subset_line c δ (Or.inr rfl)) hne
        exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLbc hLad
          (this ▸ isParallel_refl _) (isParallel_symm h5))
      rw [← hbδ, line_comm]; exact ho_bβ
    by_cases hbδ : b = δ
    · subst hbδ
      -- b = δ ∈ line b c ∩ line α δ; since line b c ∥ line α δ, line b c = line α b
      have heq_bc : line b c = line α b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line α b)
          ⟨b, pair_subset_line b c (Or.inl rfl), pair_subset_line α b (Or.inr rfl)⟩).mp hpar_bc_αδ
      have hcα : c ≠ α := fun h => by
        subst h
        exact hβd (by
          have heq1 : line c d = line c β :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c β)
              ⟨c, pair_subset_line c d (Or.inl rfl), pair_subset_line c β (Or.inl rfl)⟩).mp h2
          -- d, β ∈ line a d ∩ line c d, which are non-parallel!
          by_contra hne
          have : line a d = line c d :=
            IsLine.eq_of_mem_two hLad hLcd (pair_subset_line a d (Or.inr rfl))
              (heq_ad_βa ▸ pair_subset_line β a (Or.inl rfl))
              (pair_subset_line c d (Or.inr rfl)) (heq1 ▸ pair_subset_line c β (Or.inr rfl))
              (Ne.symm hne)
          exact hnot_ab_ad (this ▸ h1))
      exact False.elim (hb (IsLine.eq_of_mem_two hD hLbc hc hα
        (pair_subset_line b c (Or.inr rfl)) (heq_bc ▸ pair_subset_line α b (Or.inl rfl)) hcα ▸
        pair_subset_line b c (Or.inl rfl)))
    have hl_βd : line β d = line a d :=
      IsLine.line_eq hLad (heq_ad_βa ▸ pair_subset_line β a (Or.inl rfl))
        (pair_subset_line a d (Or.inr rfl)) hβd
    have hl_bδ : line b δ = line a b :=
      IsLine.line_eq hLab (pair_subset_line a b (Or.inr rfl))
        (heq_ab_aδ ▸ pair_subset_line a δ (Or.inr rfl)) hbδ
    have hpc := hCD b c d β α δ
      (by rw [hl_βd]; exact isParallel_symm h5)
      (by rw [hl_βd]; exact hpar_ad_αδ)
      (fun h => hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLcd
        hLad h1 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLcd hLαδ hLad
          (isParallel_symm h) (isParallel_symm hpar_ad_αδ))))
      (by rw [hl_bδ]; exact isParallel_symm h1)
      (by rw [hl_bδ, line_comm β α]; exact hpar_ab_αβ)
    have hcα : c ≠ α := by
      rintro rfl
      have h1' := hpc.isLine (Or.inr (Or.inl rfl))
      rw [line_self] at h1'
      obtain ⟨p, q, hpq, heq⟩ := h1'
      exact hpq ((Set.mem_singleton_iff.mp (heq ▸ pair_subset_line p q (Or.inl rfl))).trans
        (Set.mem_singleton_iff.mp (heq ▸ pair_subset_line p q (Or.inr rfl))).symm)
    have hl_cα : line c α = D := IsLine.line_eq hD hc hα hcα
    rcases hpc with ⟨_, hpar⟩ | ⟨_, o', ho', _⟩
    · exfalso
      have hpar' : IsParallel (line c α) (line b β) := hpar _ (Or.inr (Or.inl rfl)) _ (Or.inl rfl)
      rw [hl_cα] at hpar'
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hD) (isFlat_line b β)
        ⟨o, ho, ho_bβ⟩).mp hpar'
      exact hb (heq ▸ pair_subset_line b β (Or.inl rfl))
    · have hoo' : o = o' := by
        have ho'_cα : o' ∈ line c α := ho' _ (Or.inr (Or.inl rfl))
        have ho'_bβ : o' ∈ line b β := ho' _ (Or.inl rfl)
        by_contra hne
        have heq := IsLine.eq_of_mem_two hD ⟨b, β, hbβ, rfl⟩ ho (hl_cα ▸ ho'_cα) ho_bβ ho'_bβ hne
        exact hb (heq ▸ pair_subset_line b β (Or.inl rfl))
      rw [hoo']; exact ho' _ (Or.inr (Or.inr rfl))
  -- Case c = α
  by_cases hcα : c = α
  · subst hcα
    have heq_cd_cβ : line c d = line c β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c β)
        ⟨c, pair_subset_line c d (Or.inl rfl), pair_subset_line c β (Or.inl rfl)⟩).mp h2
    have heq_bc_cδ : line b c = line c δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line c δ)
        ⟨c, pair_subset_line b c (Or.inr rfl), pair_subset_line c δ (Or.inl rfl)⟩).mp hpar_bc_αδ
    have hdβ : d ≠ β := by
      rintro rfl
      have h1' : line a d = line d γ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line d γ)
          ⟨d, pair_subset_line a d (Or.inr rfl), pair_subset_line d γ (Or.inl rfl)⟩).mp hpar_ad_βγ
      have hDeq : D = line a d :=
        IsLine.eq_of_mem_two hD hLad ha hγ (pair_subset_line a d (Or.inl rfl))
          (h1' ▸ pair_subset_line d γ (Or.inr rfl)) haγ
      exact hd (hDeq ▸ pair_subset_line a d (Or.inr rfl))
    have hbδ : b ≠ δ := fun h => by
      subst h
      have hba : line a b = line γ b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line γ b)
          ⟨b, pair_subset_line a b (Or.inr rfl), pair_subset_line γ b (Or.inr rfl)⟩).mp hpar_ab_γδ
      have hDeq : D = line a b :=
        IsLine.eq_of_mem_two hD hLab ha hγ (pair_subset_line a b (Or.inl rfl))
          (hba ▸ pair_subset_line γ b (Or.inl rfl)) haγ
      exact hb (hDeq ▸ pair_subset_line a b (Or.inr rfl))
    have hl_dβ : line d β = line c d :=
      IsLine.line_eq hLcd (pair_subset_line c d (Or.inr rfl))
        (heq_cd_cβ ▸ pair_subset_line c β (Or.inr rfl)) hdβ
    have hl_δb : line δ b = line b c :=
      IsLine.line_eq hLbc (heq_bc_cδ ▸ pair_subset_line c δ (Or.inr rfl))
        (pair_subset_line b c (Or.inl rfl)) hbδ.symm
    have hpc := hCD a d β γ δ b
      (by rw [line_comm γ β]; exact hpar_ad_βγ)
      (by rw [line_comm γ β, hl_δb]; exact isParallel_symm h6)
      (fun h => by
        rw [hl_δb, hl_dβ] at h
        exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLcd hLad
          h1 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLcd hLbc hLad
            (isParallel_symm h) (isParallel_symm h5))))
      (by rw [hl_dβ]; exact isParallel_symm h1)
      hpar_ab_γδ
    have hl_aγ : line a γ = D := IsLine.line_eq hD ha hγ haγ
    rcases hpc with ⟨_, hpar⟩ | ⟨_, o', ho', _⟩
    · exfalso
      have hpar' : IsParallel (line a γ) (line β b) := hpar _ (Or.inl rfl) _ (Or.inr (Or.inr rfl))
      rw [hl_aγ, line_comm β b] at hpar'
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hD) (isFlat_line b β)
        ⟨o, ho, ho_bβ⟩).mp hpar'
      exact hb (heq ▸ pair_subset_line b β (Or.inl rfl))
    · have hoo' : o = o' := by
        have ho'_aγ : o' ∈ line a γ := ho' _ (Or.inl rfl)
        have ho'_bβ : o' ∈ line b β := by rw [line_comm]; exact ho' _ (Or.inr (Or.inr rfl))
        by_contra hne
        have heq := IsLine.eq_of_mem_two hD ⟨b, β, hbβ, rfl⟩ ho (hl_aγ ▸ ho'_aγ) ho_bβ ho'_bβ hne
        exact hb (heq ▸ pair_subset_line b β (Or.inl rfl))
      rw [hoo']; exact ho' _ (Or.inr (Or.inl rfl))
  -- General case: a ≠ α, c ≠ γ, a ≠ γ, c ≠ α
  let P : Set X := flatHull (insert b D)
  have hP : IsPlane P := isPlane_flatHull_insert hD hb
  have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hDP : D ⊆ P := fun z hz => subset_flatHull _ (Or.inr hz)
  have haP : a ∈ P := hDP ha
  have hcP : c ∈ P := hDP hc
  have hαP : α ∈ P := hDP hα
  have hγP : γ ∈ P := hDP hγ
  have hbP : b ∈ P := subset_flatHull _ (Or.inl rfl)
  have hdP : d ∈ P := mem_flat_of_isParallel_line''' hP.1 (isParallel_symm h1) haP hbP hcP
  have hβP : β ∈ P := mem_flat_of_isParallel_line''' hP.1 (isParallel_symm h2) hcP hdP hαP
  have hδP : δ ∈ P := mem_flat_of_isParallel_line''' hP.1 (isParallel_symm h3) hαP hβP hγP
  have hnot_ad_αβ : ¬ IsParallel (line (⟨a, haP⟩ : P) ⟨d, hdP⟩) (line ⟨α, hαP⟩ ⟨β, hβP⟩) := by
    rw [isParallel_subliner_iff hP.1]
    intro h
    exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLαβ hLad
      hpar_ab_αβ (isParallel_symm h))
  have hnot_bc_γδ : ¬ IsParallel (line (⟨b, hbP⟩ : P) ⟨c, hcP⟩) (line ⟨γ, hγP⟩ ⟨δ, hδP⟩) := by
    rw [isParallel_subliner_iff hP.1]
    intro h
    exact h4 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLγδ hLbc hLad
      (isParallel_symm h) (isParallel_symm h5))
  obtain ⟨xP, hx_ad, hx_αβ⟩ := (hAP.existsUnique_inter_of_not_isParallel
    ⟨⟨a, haP⟩, ⟨d, hdP⟩, fun h => had (congrArg Subtype.val h), rfl⟩
    ⟨⟨α, hαP⟩, ⟨β, hβP⟩, fun h => hαβ (congrArg Subtype.val h), rfl⟩ hnot_ad_αβ).exists
  obtain ⟨yP, hy_bc, hy_γδ⟩ := (hAP.existsUnique_inter_of_not_isParallel
    ⟨⟨b, hbP⟩, ⟨c, hcP⟩, fun h => hbc (congrArg Subtype.val h), rfl⟩
    ⟨⟨γ, hγP⟩, ⟨δ, hδP⟩, fun h => hγδ (congrArg Subtype.val h), rfl⟩ hnot_bc_γδ).exists
  let x : X := xP.1
  let y : X := yP.1
  have hax : a ≠ x := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x b) (isFlat_line α β)
      ⟨x, pair_subset_line x b (Or.inl rfl), hx_αβ⟩).mp hpar_ab_αβ
    exact hb (IsLine.eq_of_mem_two hD hLab ha hα (pair_subset_line x b (Or.inl rfl))
      (heq ▸ pair_subset_line α β (Or.inl rfl)) haα ▸ pair_subset_line x b (Or.inr rfl))
  have hby : b ≠ y := fun h => by
    have hb_γδ : b ∈ line γ δ := h ▸ hy_γδ
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line γ δ)
      ⟨b, pair_subset_line a b (Or.inr rfl), hb_γδ⟩).mp hpar_ab_γδ
    exact hb (IsLine.eq_of_mem_two hD hLab ha hγ (pair_subset_line a b (Or.inl rfl))
      (heq ▸ pair_subset_line γ δ (Or.inl rfl)) haγ ▸ pair_subset_line a b (Or.inr rfl))
  have hxβ : x ≠ β := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line x γ)
      ⟨x, hx_ad, pair_subset_line x γ (Or.inl rfl)⟩).mp hpar_ad_βγ
    exact hd (IsLine.eq_of_mem_two hD hLad ha hγ (pair_subset_line a d (Or.inl rfl))
      (heq ▸ pair_subset_line x γ (Or.inr rfl)) haγ ▸ pair_subset_line a d (Or.inr rfl))
  have hγy : γ ≠ y := fun h => by
    have hγ_bc : γ ∈ line b c := h ▸ hy_bc
    exact hb (IsLine.eq_of_mem_two hD hLbc hc hγ (pair_subset_line b c (Or.inr rfl)) hγ_bc hcγ ▸
      pair_subset_line b c (Or.inl rfl))
  have hdx : d ≠ x := by
    rintro rfl
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line c x) (isFlat_line α β)
      ⟨x, pair_subset_line c x (Or.inr rfl), hx_αβ⟩).mp h2
    exact hd (IsLine.eq_of_mem_two hD hLcd hc hα (pair_subset_line c x (Or.inl rfl))
      (heq ▸ pair_subset_line α β (Or.inl rfl)) hcα ▸ pair_subset_line c x (Or.inr rfl))
  have hcy : c ≠ y := fun h => by
    have hc_γδ : c ∈ line γ δ := h ▸ hy_γδ
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line γ δ)
      ⟨c, pair_subset_line c d (Or.inl rfl), hc_γδ⟩).mp hpar_cd_γδ
    exact hd (IsLine.eq_of_mem_two hD hLcd hc hγ (pair_subset_line c d (Or.inl rfl))
      (heq ▸ pair_subset_line γ δ (Or.inl rfl)) hcγ ▸ pair_subset_line c d (Or.inr rfl))
  have hαx : α ≠ x := fun h => by
    have hα_ad : α ∈ line a d := h ▸ hx_ad
    exact hd (IsLine.eq_of_mem_two hD hLad ha hα (pair_subset_line a d (Or.inl rfl))
      hα_ad haα ▸ pair_subset_line a d (Or.inr rfl))
  have hδy : δ ≠ y := fun h => by
    have hδ_bc : δ ∈ line b c := h ▸ hy_bc
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line α δ)
      ⟨δ, hδ_bc, pair_subset_line α δ (Or.inr rfl)⟩).mp hpar_bc_αδ
    exact hb (IsLine.eq_of_mem_two hD hLbc hc hα (pair_subset_line b c (Or.inr rfl))
      (heq ▸ pair_subset_line α δ (Or.inl rfl)) hcα ▸ pair_subset_line b c (Or.inl rfl))
  have hl_ax : line a x = line a d :=
    IsLine.line_eq hLad (pair_subset_line a d (Or.inl rfl)) hx_ad hax
  have hl_yb : line y b = line b c :=
    IsLine.line_eq hLbc hy_bc (pair_subset_line b c (Or.inl rfl)) hby.symm
  have hl_xβ : line x β = line α β :=
    IsLine.line_eq hLαβ hx_αβ (pair_subset_line α β (Or.inr rfl)) hxβ
  have hl_γy : line γ y = line γ δ :=
    IsLine.line_eq hLγδ (pair_subset_line γ δ (Or.inl rfl)) hy_γδ hγy
  -- Apply IsCommutativeDot to (a, x, β, γ, y, b) to get o ∈ line x y
  have ho_xy : o ∈ line x y := by
    have hpc := hCD a x β γ y b
      (by rw [hl_ax, line_comm γ β]; exact hpar_ad_βγ)
      (by rw [line_comm γ β, hl_yb]; exact isParallel_symm h6)
      (fun h => by
        rw [hl_yb, hl_xβ] at h
        exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLαβ hLad
          hpar_ab_αβ (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLαβ hLbc hLad
            (isParallel_symm h) (isParallel_symm h5))))
      (by rw [hl_xβ]; exact isParallel_symm hpar_ab_αβ)
      (by rw [hl_γy]; exact hpar_ab_γδ)
    have hl_aγ : line a γ = D := IsLine.line_eq hD ha hγ haγ
    rcases hpc with ⟨_, hpar⟩ | ⟨_, o', ho', _⟩
    · exfalso
      have hpar' : IsParallel (line a γ) (line β b) := hpar _ (Or.inl rfl) _ (Or.inr (Or.inr rfl))
      rw [hl_aγ, line_comm β b] at hpar'
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hD) (isFlat_line b β)
        ⟨o, ho, ho_bβ⟩).mp hpar'
      exact hb (heq ▸ pair_subset_line b β (Or.inl rfl))
    · have hoo' : o = o' := by
        have ho'_aγ : o' ∈ line a γ := ho' _ (Or.inl rfl)
        have ho'_bβ : o' ∈ line b β := by rw [line_comm]; exact ho' _ (Or.inr (Or.inr rfl))
        by_contra hne
        have heq := IsLine.eq_of_mem_two hD ⟨b, β, hbβ, rfl⟩ ho (hl_aγ ▸ ho'_aγ) ho_bβ ho'_bβ hne
        exact hb (heq ▸ pair_subset_line b β (Or.inl rfl))
      rw [hoo']; exact ho' _ (Or.inr (Or.inl rfl))
  -- Apply IsCommutativeDot to (d, x, α, δ, y, c) to get o ∈ line d δ
  have hl_dx : line d x = line a d :=
    IsLine.line_eq hLad (pair_subset_line a d (Or.inr rfl)) hx_ad hdx
  have hl_yc : line y c = line b c :=
    IsLine.line_eq hLbc hy_bc (pair_subset_line b c (Or.inr rfl)) hcy.symm
  have hl_xα : line x α = line α β :=
    IsLine.line_eq hLαβ hx_αβ (pair_subset_line α β (Or.inl rfl)) hαx.symm
  have hl_δy : line δ y = line γ δ :=
    IsLine.line_eq hLγδ (pair_subset_line γ δ (Or.inr rfl)) hy_γδ hδy
  have hpc2 := hCD d x α δ y c
    (by rw [hl_dx, line_comm δ α]; exact hpar_ad_αδ)
    (by rw [line_comm δ α, hl_yc]; exact isParallel_symm hpar_bc_αδ)
    (fun h => by
      rw [hl_yc, hl_xα] at h
      exact hnot_ab_ad (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLαβ hLad
        hpar_ab_αβ (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLαβ hLbc hLad
          (isParallel_symm h) (isParallel_symm h5))))
    (by rw [hl_xα, line_comm d c]; exact isParallel_symm h2)
    (by rw [line_comm d c, hl_δy]; exact hpar_cd_γδ)
  have hl_αc : line α c = D := IsLine.line_eq hD hα hc (Ne.symm hcα)
  have hxD : x ∉ D := fun hx' =>
    hd (IsLine.eq_of_mem_two hD hLad ha hx' (pair_subset_line a d (Or.inl rfl)) hx_ad hax ▸
      pair_subset_line a d (Or.inr rfl))
  have hxy : x ≠ y := fun h => by
    have hx_bc : x ∈ line b c := h.symm ▸ hy_bc
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line b c)
      ⟨x, hx_ad, hx_bc⟩).mp h5
    exact hb (IsLine.eq_of_mem_two hD hLad ha hc (pair_subset_line a d (Or.inl rfl))
      (heq ▸ pair_subset_line b c (Or.inr rfl)) hac ▸ (heq ▸ pair_subset_line b c (Or.inl rfl)))
  rcases hpc2 with ⟨_, hpar⟩ | ⟨_, o', ho', _⟩
  · exfalso
    have hpar' : IsParallel (line α c) (line x y) :=
      hpar _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inl rfl))
    rw [hl_αc] at hpar'
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hD) (isFlat_line x y)
      ⟨o, ho, ho_xy⟩).mp hpar'
    exact hxD (heq ▸ pair_subset_line x y (Or.inl rfl))
  · have hoo' : o = o' := by
      have ho'_αc : o' ∈ line α c := ho' _ (Or.inr (Or.inr rfl))
      have ho'_xy : o' ∈ line x y := ho' _ (Or.inr (Or.inl rfl))
      by_contra hne
      have heq := IsLine.eq_of_mem_two hD ⟨x, y, hxy, rfl⟩ ho (hl_αc ▸ ho'_αc) ho_xy ho'_xy hne
      exact hxD (heq ▸ pair_subset_line x y (Or.inl rfl))
    rw [hoo']; exact ho' _ (Or.inl rfl)

private lemma dotUnit_isComm_of_isCommutativeDot (hAP : IsAffinePlane X)
    (hCD : IsCommutativeDot X) (B : AffineBase X) :
    IsCommOp (B.dotUnit hAP) := by
  let pt : B.diag hAP × B.diag hAP → X := (B.coordChart hAP).symm
  let e : B.diag hAP := B.eDiag hAP
  refine ((dot_isComm_tfae hAP B).out 1 2).mpr ?_
  intro x y z hxe hye hze ho1
  by_cases hxy : x = y
  · subst hxy; exact ho1
  have hxz : x ≠ z := by
    rintro rfl
    have hpt : pt (x.1, x.1) = x.1.1 :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP x.1).symm
    have hne : B.o ≠ pt (x.1, x.1) := by rw [hpt]; exact fun h => x.2 (Subtype.ext h.symm)
    have hdiag : line (pt (x.1, x.1)) (pt (e, y.1)) = B.diag hAP := by
      have h1 :=
        line_eq_of_mem ho1 (pair_subset_line (pt (x.1, x.1)) (pt (e, y.1)) (Or.inl rfl)) hne
      rw [← h1, hpt]
      exact IsLine.line_eq (B.isLine_diag hAP) (B.o_mem_diag hAP) x.1.2
        (fun h => x.2 (Subtype.ext h.symm))
    have hmem : pt (e, y.1) ∈ B.diag hAP :=
      hdiag.subset (pair_subset_line (pt (x.1, x.1)) (pt (e, y.1)) (Or.inr rfl))
    have hc := B.coordChart_diag hAP ⟨pt (e, y.1), hmem⟩
    have hc2 : B.coordChart hAP (pt (e, y.1)) = (e, y.1) :=
      (B.coordChart hAP).apply_symm_apply (e, y.1)
    rw [hc] at hc2
    exact hye (Subtype.ext ((congrArg Prod.snd hc2).symm.trans (congrArg Prod.fst hc2)))
  have hyz : y ≠ z := by
    rintro rfl
    have hsub : line (pt (x.1, y.1)) (pt (e, y.1)) ⊆ B.horizLine hAP y.1.1 :=
      isFlat_of_isLine (B.horizLine_spec hAP y.1.1).1 (pt (x.1, y.1))
        (B.fromCoord_spec hAP (x.1, y.1)).2 (pt (e, y.1)) (B.fromCoord_spec hAP (e, y.1)).2
    have hoH : B.o ∈ B.horizLine hAP y.1.1 := hsub ho1
    rw [B.horizLine_eq_setOf_snd hAP y.1] at hoH
    exact y.2 ((congrArg Prod.snd (B.coordChart_o hAP)).symm.trans hoH).symm
  let pa := pt (x.1, z.1)
  let pb := pt (x.1, x.1)
  let pc := pt (e, x.1)
  let pα := pt (e, y.1)
  let pβ := pt (y.1, y.1)
  let pγ := pt (y.1, z.1)
  have hl_ab : line pa pb = B.vertLine hAP x.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP x.1.1).1 (B.fromCoord_spec hAP (x.1, z.1)).1
      (B.fromCoord_spec hAP (x.1, x.1)).1 (fun h => hxz (Subtype.ext
        (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm))
  have hl_αc : line pα pc = B.vertLine hAP e.1 :=
    IsLine.line_eq (B.vertLine_spec hAP e.1).1 (B.fromCoord_spec hAP (e, y.1)).1
      (B.fromCoord_spec hAP (e, x.1)).1 (fun h => hxy (Subtype.ext
        (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm))
  have hl_βγ : line pβ pγ = B.vertLine hAP y.1.1 :=
    IsLine.line_eq (B.vertLine_spec hAP y.1.1).1 (B.fromCoord_spec hAP (y.1, y.1)).1
      (B.fromCoord_spec hAP (y.1, z.1)).1 (fun h => hyz (Subtype.ext
        (congrArg Prod.snd ((B.coordChart hAP).symm.injective h))))
  have hl_bc : line pb pc = B.horizLine hAP x.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP x.1.1).1 (B.fromCoord_spec hAP (x.1, x.1)).2
      (B.fromCoord_spec hAP (e, x.1)).2 (fun h => hxe (Subtype.ext
        (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))))
  have hl_aγ : line pa pγ = B.horizLine hAP z.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP z.1.1).1 (B.fromCoord_spec hAP (x.1, z.1)).2
      (B.fromCoord_spec hAP (y.1, z.1)).2 (fun h => hxy (Subtype.ext
        (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))))
  have hl_αβ : line pα pβ = B.horizLine hAP y.1.1 :=
    IsLine.line_eq (B.horizLine_spec hAP y.1.1).1 (B.fromCoord_spec hAP (e, y.1)).2
      (B.fromCoord_spec hAP (y.1, y.1)).2 (fun h => hye (Subtype.ext
        (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm))
  have hpc := hCD pa pb pc pα pβ pγ
    (by rw [hl_ab, hl_αc]
        exact hAP.isParallel_trans (B.vertLine_spec hAP x.1.1).1 B.isLine_vertAxis
          (B.vertLine_spec hAP e.1).1 (B.vertLine_spec hAP x.1.1).2.2
          (isParallel_symm (B.vertLine_spec hAP e.1).2.2))
    (by rw [hl_αc, hl_βγ]
        exact hAP.isParallel_trans (B.vertLine_spec hAP e.1).1 B.isLine_vertAxis
          (B.vertLine_spec hAP y.1.1).1 (B.vertLine_spec hAP e.1).2.2
          (isParallel_symm (B.vertLine_spec hAP y.1.1).2.2))
    (by rw [hl_βγ, hl_bc]; exact B.not_isParallel_vertLine_horizLine hAP y.1.1 x.1.1)
    (by rw [hl_bc, hl_aγ]
        exact hAP.isParallel_trans (B.horizLine_spec hAP x.1.1).1 B.isLine_horizAxis
          (B.horizLine_spec hAP z.1.1).1 (B.horizLine_spec hAP x.1.1).2.2
          (isParallel_symm (B.horizLine_spec hAP z.1.1).2.2))
    (by rw [hl_aγ, hl_αβ]
        exact hAP.isParallel_trans (B.horizLine_spec hAP z.1.1).1 B.isLine_horizAxis
          (B.horizLine_spec hAP y.1.1).1 (B.horizLine_spec hAP z.1.1).2.2
          (isParallel_symm (B.horizLine_spec hAP y.1.1).2.2))
  have hpb_eq : pb = x.1.1 :=
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP x.1).symm
  have hpβ_eq : pβ = y.1.1 :=
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP y.1).symm
  have hl_bβ : line pb pβ = B.diag hAP := by
    rw [hpb_eq, hpβ_eq]
    exact IsLine.line_eq (B.isLine_diag hAP) x.1.2 y.1.2
      (fun h => hxy (Subtype.ext (Subtype.ext h)))
  have hpα_not_diag : pα ∉ B.diag hAP := by
    intro hmem
    have hc := B.coordChart_diag hAP ⟨pα, hmem⟩
    have hc2 : B.coordChart hAP pα = (e, y.1) := (B.coordChart hAP).apply_symm_apply (e, y.1)
    rw [hc] at hc2
    exact hye (Subtype.ext ((congrArg Prod.snd hc2).symm.trans (congrArg Prod.fst hc2)))
  rcases hpc with ⟨_, hpar⟩ | ⟨hL, o', ho', _⟩
  · exfalso
    have hpar' : IsParallel (line pa pα) (line pb pβ) := hpar _ (Or.inl rfl) _ (Or.inr (Or.inl rfl))
    rw [hl_bβ] at hpar'
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line pa pα)
      (isFlat_of_isLine (B.isLine_diag hAP)) ⟨B.o, ho1, B.o_mem_diag hAP⟩).mp hpar'
    exact hpα_not_diag (heq ▸ pair_subset_line pa pα (Or.inr rfl))
  · have hoo' : B.o = o' := by
      have ho'_aα : o' ∈ line pa pα := ho' _ (Or.inl rfl)
      have ho'_diag : o' ∈ B.diag hAP := hl_bβ ▸ ho' _ (Or.inr (Or.inl rfl))
      by_contra hne
      have hLaα : IsLine (line pa pα) := hL _ (Or.inl rfl)
      have heq := IsLine.eq_of_mem_two hLaα (B.isLine_diag hAP) ho1 ho'_aα
        (B.o_mem_diag hAP) ho'_diag hne
      exact hpα_not_diag (heq ▸ pair_subset_line pa pα (Or.inr rfl))
    rw [hoo', line_comm]
    exact ho' _ (Or.inr (Or.inr rfl))

/-- Theorem 38.4.4: Equivalent characterizations of commutative-dot affine spaces. -/
theorem commutativeDot_tfae (hAffSp : IsAffineSpace X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    List.TFAE [
      IsCommutativeDot X,
      IsPappian X,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsCommDot,
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm,
      ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm
    ] := by
  have h13 : IsCommutativeDot X → ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsCommDot := by
    intro hCD P hP B x y
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    change (B.toTernar hAP).dot x y = (B.toTernar hAP).dot y x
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
    exact congrArg Subtype.val
      (dotUnit_isComm_of_isCommutativeDot hAP (hCD.subliner_of_isFlat hP.1) B ⟨x, hx⟩ ⟨y, hy⟩)
  have h14 : IsCommutativeDot X → ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm := by
    intro hCD
    have hRI : IsRightInversiveDot X := isRightInversiveDot_of_isCommutativeDot hAffSp hCD
    have h5 := ((inversiveDot_tfae hAffSp hrk).out 2 5).mp hRI
    have hCommPlus : IsCommutativePlus X :=
      (isCommutativePlus_iff_forall_ternar_isComm hAffSp).mpr (fun P hP B => (h5 P hP B).2.2.1)
    have hAssocPlus := (isAssociativePlus_iff_forall_ternar_isAssoc hAffSp).mp
      (isAssociativePlus_of_isCommutativePlus hAffSp hCommPlus)
    have hCommDot := h13 hCD
    intro P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let bl := (B.toTernar hAP).toBiloop
    have hDist := (h5 P hP B).2.1
    have hAP' := hAssocPlus P hP B
    let nr := bl.toNARing hDist hAP'
    have hAssocDot : (B.toTernar hAP).IsAssocDot :=
      NARing.IsComm.isAssoc_of_isDivision (A := nr) (hCommDot P hP B) (h5 P hP B).2.2.2
        (bl.toNARing_isDivision hDist hAP')
    exact ⟨(h5 P hP B).1, hDist, ⟨hAP', hAssocDot⟩, ⟨(h5 P hP B).2.2.1, hCommDot P hP B⟩⟩
  have h45 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm) →
      ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
        M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm := by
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
  have h52 : (∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm) → IsPappian X := by
    rintro ⟨P, hP, B, hLin, hDist, hAssoc, hComm⟩
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hPapP : IsPappian P :=
      (B.isPappian_iff_ternar_isField hAP).mpr ⟨hLin, hComm, hDist, hAssoc⟩
    by_cases hrk3 : rank (Set.univ : Set X) = 3
    · have hPuniv : P = Set.univ :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.isRegular).1).1
          P Set.univ hP.1 isFlat_univ (Set.subset_univ _) (by rw [hP.2, hrk3])
          (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0)
      subst hPuniv
      let eU : LinerEquiv (Set.univ : Set X) X :=
        { toEquiv := Equiv.Set.univ X, map_L_iff := Iff.rfl }
      exact eU.isPappian_iff.mp hPapP
    · have hDes : IsDesarguesian X :=
        isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk3
      rw [isPappian_iff_isDesarguesian_and_scalar_comm hAffSp]
      refine ⟨hDes, fun α β hα hβ => ?_⟩
      by_cases hα0 : α = zeroScalar X
      · subst hα0
        rw [(portionMul_zero_and_zero_mul hAffSp hβ.isPortion).2,
            (portionMul_zero_and_zero_mul hAffSp hβ.isPortion).1]
      by_cases hβ0 : β = zeroScalar X
      · subst hβ0
        rw [(portionMul_zero_and_zero_mul hAffSp hα.isPortion).1,
            (portionMul_zero_and_zero_mul hAffSp hα.isPortion).2]
      by_cases hα1 : α = oneScalar X
      · subst hα1
        rw [(portionMul_one_and_one_mul hAffSp hβ.isPortion).2,
            (portionMul_one_and_one_mul hAffSp hβ.isPortion).1]
      by_cases hβ1 : β = oneScalar X
      · subst hβ1
        rw [(portionMul_one_and_one_mul hAffSp hα.isPortion).1,
            (portionMul_one_and_one_mul hAffSp hα.isPortion).2]
      by_cases hαβ : α = β
      · subst hαβ; rfl
      -- Use two homotheties H₁, H₂ centered at o = B.o.1 in P and HasAffinePappus P
      let o : X := B.o.1
      let e : X := B.u.1
      let e' : X := B.w.1
      have hoe : o ≠ e := fun h => B.isTriangle.ne_ab (Subtype.ext h.symm)
      have hoe' : o ≠ e' := fun h => B.isTriangle.ne_bc (Subtype.ext h)
      let H₁ := scalarHomothety hAffSp hα hα0 o
      let H₂ := scalarHomothety hAffSp hβ hβ0 o
      have hH₁ : IsHomothety H₁ ∧ H₁ o = o := scalarHomothety_isHomothety hAffSp hα hα0 o
      have hH₂ : IsHomothety H₂ ∧ H₂ o = o := scalarHomothety_isHomothety hAffSp hβ hβ0 o
      let y₂ : X := H₁ e
      let y₁ : X := H₂ e
      let x₁ : X := H₁ y₁
      let x₂ : X := H₂ y₂
      have hy₂_mem : (o, y₂, e) ∈ α := scalarHomothetyFun_mem hα hoe
      have hy₁_mem : (o, y₁, e) ∈ β := scalarHomothetyFun_mem hβ hoe
      have hoy₁ : o ≠ y₁ := fun h =>
        hβ0 ((portion_eq_zeroScalar_iff hAffSp (hβ.isPortion.isLineTriple_of_mem hy₁_mem)).mpr
          h.symm ▸ (hβ.isPortion.portion_eq_of_mem hAffSp hy₁_mem).symm)
      have hoy₂ : o ≠ y₂ := fun h =>
        hα0 ((portion_eq_zeroScalar_iff hAffSp (hα.isPortion.isLineTriple_of_mem hy₂_mem)).mpr
          h.symm ▸ (hα.isPortion.portion_eq_of_mem hAffSp hy₂_mem).symm)
      have hx₁_mem : (o, x₁, y₁) ∈ α := scalarHomothetyFun_mem hα hoy₁
      have hx₂_mem : (o, x₂, y₂) ∈ β := scalarHomothetyFun_mem hβ hoy₂
      have hmul1 : portionMul α β = portion o x₁ e :=
        portionMul_eq_portion hAffSp hα.isPortion hβ.isPortion (Or.inl hα) hx₁_mem hy₁_mem
      have hmul2 : portionMul β α = portion o x₂ e :=
        portionMul_eq_portion hAffSp hβ.isPortion hα.isPortion (Or.inl hβ) hx₂_mem hy₂_mem
      rw [hmul1, hmul2]
      suffices hx : x₁ = x₂ by rw [hx]
      -- All points o, e, y₁, y₂, x₁, x₂, e', H₁ e', H₂ e' lie in P
      have hy₁P : y₁ ∈ P := hP.1 o B.o.2 e B.u.2 (hβ.isPortion.isLineTriple_of_mem hy₁_mem).2
      have hy₂P : y₂ ∈ P := hP.1 o B.o.2 e B.u.2 (hα.isPortion.isLineTriple_of_mem hy₂_mem).2
      have hx₁P : x₁ ∈ P := hP.1 o B.o.2 y₁ hy₁P (hα.isPortion.isLineTriple_of_mem hx₁_mem).2
      have hx₂P : x₂ ∈ P := hP.1 o B.o.2 y₂ hy₂P (hβ.isPortion.isLineTriple_of_mem hx₂_mem).2
      have hH₁e'_mem : (o, H₁ e', e') ∈ α := scalarHomothetyFun_mem hα hoe'
      have hH₂e'_mem : (o, H₂ e', e') ∈ β := scalarHomothetyFun_mem hβ hoe'
      have hH₁e'P : H₁ e' ∈ P :=
        hP.1 o B.o.2 e' B.w.2 (hα.isPortion.isLineTriple_of_mem hH₁e'_mem).2
      have hH₂e'P : H₂ e' ∈ P :=
        hP.1 o B.o.2 e' B.w.2 (hβ.isPortion.isLineTriple_of_mem hH₂e'_mem).2
      have hL_oe : line o e = line B.o.1 B.u.1 := rfl
      have hL_oe' : line o e' = line B.o.1 B.w.1 := rfl
      have hconc : Concurrent (line B.o B.u) (line B.o B.w) := by
        refine ⟨B.isLine_horizAxis, B.isLine_vertAxis, B.o,
          ⟨pair_subset_line B.o B.u (Or.inl rfl), pair_subset_line B.o B.w (Or.inl rfl)⟩, ?_⟩
        rintro p ⟨hp1, hp2⟩
        by_contra hne
        exact B.horizAxis_ne_vertAxis (IsLine.eq_of_mem_two B.isLine_horizAxis B.isLine_vertAxis
          hp1 (pair_subset_line B.o B.u (Or.inl rfl)) hp2
          (pair_subset_line B.o B.w (Or.inl rfl)) hne)
      have hne_y₂y₁ : y₂ ≠ y₁ := fun h => hαβ (by
        rw [← hα.isPortion.portion_eq_of_mem hAffSp hy₂_mem,
            ← hβ.isPortion.portion_eq_of_mem hAffSp hy₁_mem, h])
      have hne_y₂x₁ : y₂ ≠ x₁ := fun h => hβ1 (by
        have h1 : e = y₁ := H₁.injective h
        rw [← hβ.isPortion.portion_eq_of_mem hAffSp hy₁_mem, ← h1]
        exact (portion_eq_oneScalar_iff hAffSp (IsLineTriple.right_self hoe)).mpr rfl)
      have hne_y₁x₁ : y₁ ≠ x₁ := fun h => hα1 (by
        rw [← hα.isPortion.portion_eq_of_mem hAffSp hx₁_mem, ← h]
        exact (portion_eq_oneScalar_iff hAffSp (IsLineTriple.right_self hoy₁)).mpr rfl)
      have hne_H₂e'_H₁e' : H₂ e' ≠ H₁ e' := fun h => hαβ (by
        rw [← hα.isPortion.portion_eq_of_mem hAffSp hH₁e'_mem,
            ← hβ.isPortion.portion_eq_of_mem hAffSp hH₂e'_mem, h])
      have hne_H₂e'_e' : H₂ e' ≠ e' := fun h => hβ1 (by
        rw [← hβ.isPortion.portion_eq_of_mem hAffSp hH₂e'_mem, h]
        exact (portion_eq_oneScalar_iff hAffSp (IsLineTriple.right_self hoe')).mpr rfl)
      have hne_H₁e'_e' : H₁ e' ≠ e' := fun h => hα1 (by
        rw [← hα.isPortion.portion_eq_of_mem hAffSp hH₁e'_mem, h]
        exact (portion_eq_oneScalar_iff hAffSp (IsLineTriple.right_self hoe')).mpr rfl)
      have hpar_H₁ : ∀ {p q : X}, p ≠ q → IsParallel (line p q) (line (H₁ p) (H₁ q)) := by
        intro p q hpq
        rw [← H₁.image_line]
        exact isParallel_symm (hH₁.1.1 (line p q) ⟨p, q, hpq, rfl⟩)
      have hpar_H₂ : ∀ {p q : X}, p ≠ q → IsParallel (line p q) (line (H₂ p) (H₂ q)) := by
        intro p q hpq
        rw [← H₂.image_line]
        exact isParallel_symm (hH₂.1.1 (line p q) ⟨p, q, hpq, rfl⟩)
      have hPA := isProaffine_of_isAffine hAffSp.isAffine
      have hReg := hAffSp.isRegular
      have he_ne_e' : e ≠ e' := fun h => B.isTriangle.ne_ac (Subtype.ext h)
      have hy₁_ne_e' : y₁ ≠ e' := fun h => by
        have : e' ∈ line o e := h ▸ (hβ.isPortion.isLineTriple_of_mem hy₁_mem).2
        exact B.isTriangle.not_mem_line_ab (by rw [line_comm]; exact this)
      have hy₂_ne_e' : y₂ ≠ e' := fun h => by
        have : e' ∈ line o e := h ▸ (hα.isPortion.isLineTriple_of_mem hy₂_mem).2
        exact B.isTriangle.not_mem_line_ab (by rw [line_comm]; exact this)
      have hpar1 : IsParallel (line y₂ (H₁ e')) (line (H₂ e') y₁) := by
        rw [line_comm (H₂ e') y₁]
        exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨y₂, H₁ e', fun h => he_ne_e' (H₁.injective h), rfl⟩
          ⟨e, e', he_ne_e', rfl⟩
          ⟨y₁, H₂ e', fun h => he_ne_e' (H₂.injective h), rfl⟩
          (isParallel_symm (hpar_H₁ he_ne_e')) (hpar_H₂ he_ne_e')
      have hpar2 : IsParallel (line y₁ e') (line (H₁ e') x₁) := by
        rw [line_comm (H₁ e') x₁]
        exact hpar_H₁ hy₁_ne_e'
      have hPapPar := (hasAffinePappus_iff_parallel_of_isAffine hAP.isAffine).mp
        (hasAffinePappus_of_isPappian hPapP)
      have hnot_mem_ow : ∀ z ∈ line o e, z ≠ o → z ∉ line o e' := fun z hz hzo hz' =>
        let zP : P := ⟨z, hP.1 o B.o.2 e B.u.2 hz⟩
        B.horizAxis_ne_vertAxis (IsLine.eq_of_mem_two B.isLine_horizAxis B.isLine_vertAxis
          (pair_subset_line B.o B.u (Or.inl rfl)) (show zP ∈ line B.o B.u from hz)
          (pair_subset_line B.o B.w (Or.inl rfl)) (show zP ∈ line B.o B.w from hz')
          (fun h => hzo (congrArg Subtype.val h).symm))
      have hnot_mem_ou : ∀ z ∈ line o e', z ≠ o → z ∉ line o e := fun z hz hzo hz' =>
        hnot_mem_ow z hz' hzo hz
      have hox₁ : o ≠ x₁ := fun h =>
        hα0 ((portion_eq_zeroScalar_iff hAffSp (hα.isPortion.isLineTriple_of_mem hx₁_mem)).mpr
          h.symm ▸ (hα.isPortion.portion_eq_of_mem hAffSp hx₁_mem).symm)
      have hoH₁e' : o ≠ H₁ e' := fun h =>
        hα0 ((portion_eq_zeroScalar_iff hAffSp (hα.isPortion.isLineTriple_of_mem hH₁e'_mem)).mpr
          h.symm ▸ (hα.isPortion.portion_eq_of_mem hAffSp hH₁e'_mem).symm)
      have hoH₂e' : o ≠ H₂ e' := fun h =>
        hβ0 ((portion_eq_zeroScalar_iff hAffSp (hβ.isPortion.isLineTriple_of_mem hH₂e'_mem)).mpr
          h.symm ▸ (hβ.isPortion.portion_eq_of_mem hAffSp hH₂e'_mem).symm)
      have hx₁_oe : x₁ ∈ line o e := by
        have h1' : line o y₁ = line o e :=
          IsLine.line_eq ⟨o, e, hoe, rfl⟩ (pair_subset_line o e (Or.inl rfl))
            (hβ.isPortion.isLineTriple_of_mem hy₁_mem).2 hoy₁
        exact h1' ▸ (hα.isPortion.isLineTriple_of_mem hx₁_mem).2
      have hx₂_oe : x₂ ∈ line o e := by
        have h1' : line o y₂ = line o e :=
          IsLine.line_eq ⟨o, e, hoe, rfl⟩ (pair_subset_line o e (Or.inl rfl))
            (hα.isPortion.isLineTriple_of_mem hy₂_mem).2 hoy₂
        exact h1' ▸ (hβ.isPortion.isLineTriple_of_mem hx₂_mem).2
      have hpar_conclP : IsParallel (line (⟨y₂, hy₂P⟩ : P) ⟨e', B.w.2⟩)
          (line ⟨H₂ e', hH₂e'P⟩ ⟨x₁, hx₁P⟩) :=
        hPapPar (line B.o B.u) (line B.o B.w) hconc
          ⟨y₂, hy₂P⟩ ⟨y₁, hy₁P⟩ ⟨x₁, hx₁P⟩ ⟨H₂ e', hH₂e'P⟩ ⟨H₁ e', hH₁e'P⟩ ⟨e', B.w.2⟩
          ⟨(hα.isPortion.isLineTriple_of_mem hy₂_mem).2,
            hnot_mem_ow y₂ (hα.isPortion.isLineTriple_of_mem hy₂_mem).2 hoy₂.symm⟩
          ⟨(hβ.isPortion.isLineTriple_of_mem hy₁_mem).2,
            hnot_mem_ow y₁ (hβ.isPortion.isLineTriple_of_mem hy₁_mem).2 hoy₁.symm⟩
          ⟨hx₁_oe, hnot_mem_ow x₁ hx₁_oe hox₁.symm⟩
          (fun h => hne_y₂y₁ (congrArg Subtype.val h))
          (fun h => hne_y₂x₁ (congrArg Subtype.val h))
          (fun h => hne_y₁x₁ (congrArg Subtype.val h))
          ⟨(hβ.isPortion.isLineTriple_of_mem hH₂e'_mem).2,
            hnot_mem_ou (H₂ e') (hβ.isPortion.isLineTriple_of_mem hH₂e'_mem).2 hoH₂e'.symm⟩
          ⟨(hα.isPortion.isLineTriple_of_mem hH₁e'_mem).2,
            hnot_mem_ou (H₁ e') (hα.isPortion.isLineTriple_of_mem hH₁e'_mem).2 hoH₁e'.symm⟩
          ⟨pair_subset_line o e' (Or.inr rfl),
            hnot_mem_ou e' (pair_subset_line o e' (Or.inr rfl)) hoe'.symm⟩
          (fun h => hne_H₂e'_H₁e' (congrArg Subtype.val h))
          (fun h => hne_H₂e'_e' (congrArg Subtype.val h))
          (fun h => hne_H₁e'_e' (congrArg Subtype.val h))
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr hpar1)
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr hpar2)
      have hpar_concl : IsParallel (line y₂ e') (line (H₂ e') x₁) :=
        (isParallel_subliner_iff hP.1 _ _ _ _).mp hpar_conclP
      have hpar_H₂_concl : IsParallel (line y₂ e') (line x₂ (H₂ e')) := hpar_H₂ hy₂_ne_e'
      have hpar_same : IsParallel (line (H₂ e') x₁) (line (H₂ e') x₂) := by
        rw [line_comm (H₂ e') x₂]
        exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨H₂ e', x₁, fun h => hnot_mem_ou (H₂ e')
            (hβ.isPortion.isLineTriple_of_mem hH₂e'_mem).2 hoH₂e'.symm (h ▸ hx₁_oe), rfl⟩
          ⟨y₂, e', hy₂_ne_e', rfl⟩
          ⟨x₂, H₂ e', fun h => hy₂_ne_e' (H₂.injective h), rfl⟩
          (isParallel_symm hpar_concl) hpar_H₂_concl
      have heq_lines : line (H₂ e') x₁ = line (H₂ e') x₂ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line (H₂ e') x₁) (isFlat_line (H₂ e') x₂)
          ⟨H₂ e', pair_subset_line _ _ (Or.inl rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp
          hpar_same
      by_contra hne
      have hline_eq : line o e = line (H₂ e') x₁ :=
        IsLine.eq_of_mem_two ⟨o, e, hoe, rfl⟩
          ⟨H₂ e', x₁, fun h => hnot_mem_ou (H₂ e')
            (hβ.isPortion.isLineTriple_of_mem hH₂e'_mem).2 hoH₂e'.symm (h ▸ hx₁_oe), rfl⟩
          hx₁_oe hx₂_oe (pair_subset_line _ _ (Or.inr rfl))
          (heq_lines ▸ pair_subset_line _ _ (Or.inr rfl)) hne
      exact hnot_mem_ou (H₂ e') (hβ.isPortion.isLineTriple_of_mem hH₂e'_mem).2 hoH₂e'.symm
        (hline_eq ▸ pair_subset_line _ _ (Or.inl rfl))
  have h24 : IsPappian X → ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm := by
    intro hPap P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hPapP : IsPappian P := hPap.subliner_of_isFlat hP.1
    obtain ⟨hLin, hComm, hDist, hAssoc⟩ := (B.isPappian_iff_ternar_isField hAP).mp hPapP
    exact ⟨hLin, hDist, hAssoc, hComm⟩
  have h43 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);
      M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsCommDot :=
    fun h P hP B => (h P hP B).2.2.2.2
  have h31 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsCommDot) →
      IsCommutativeDot X := by
    intro hAll a b c α β γ h1 h2 h3 h4 h5
    -- Handle degenerate cases a = b or b = c
    by_cases hab : a = b
    · subst hab
      have hαc : α = c := eq_of_isParallel_singleton''' h1
      have hβγ : β = γ := eq_of_isParallel_singleton''' (hαc ▸ h2)
      subst hαc; subst hβγ
      have haα : a ≠ α :=
        fun h => h3 (by rw [h, line_self, line_self]; exact isParallel_singleton β α)
      have haβ : a ≠ β := by
        rintro rfl; exact haα (eq_of_isParallel_singleton''' (isParallel_symm h4))
      have hαβ : α ≠ β := by
        rintro rfl; exact haα (eq_of_isParallel_singleton''' (isParallel_symm h5))
      have heq1 : line a α = line a β :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a α) (isFlat_line a β)
          ⟨a, pair_subset_line a α (Or.inl rfl), pair_subset_line a β (Or.inl rfl)⟩).mp h4
      have heq2 : line a α = line α β :=
        (IsLine.line_eq ⟨a, α, haα, rfl⟩ (pair_subset_line a α (Or.inr rfl))
          (heq1 ▸ pair_subset_line a β (Or.inr rfl)) hαβ).symm
      left
      refine ⟨?_, ?_⟩
      · rintro L (rfl | rfl | rfl)
        · exact ⟨a, α, haα, rfl⟩
        · exact ⟨a, β, haβ, rfl⟩
        · exact ⟨α, β, hαβ, rfl⟩
      · rintro L (rfl | rfl | rfl) M (rfl | rfl | rfl)
        all_goals
          try rw [← heq1]
          try rw [← heq2]
          exact isParallel_refl _
    by_cases hbc : b = c
    · subst hbc
      have haγ : a = γ := eq_of_isParallel_singleton''' h4
      have hαβ : α = β := eq_of_isParallel_singleton''' (haγ ▸ h5)
      subst haγ; subst hαβ
      have hαb : α ≠ b := fun h => hab (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ h1)))
      have hαa : α ≠ a := fun h => hab (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ h2)))
      have heq1 : line a b = line α b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line α b)
          ⟨b, pair_subset_line a b (Or.inr rfl), pair_subset_line α b (Or.inr rfl)⟩).mp h1
      have heq2 : line a b = line a α :=
        (IsLine.line_eq ⟨a, b, hab, rfl⟩ (pair_subset_line a b (Or.inl rfl))
          (heq1 ▸ pair_subset_line α b (Or.inl rfl)) hαa.symm).symm
      left
      refine ⟨?_, ?_⟩
      · rintro L (rfl | rfl | rfl)
        · exact ⟨a, α, hαa.symm, rfl⟩
        · exact ⟨b, α, hαb.symm, rfl⟩
        · exact ⟨b, a, (Ne.symm hab), rfl⟩
      · rintro L (rfl | rfl | rfl) M (rfl | rfl | rfl)
        all_goals
          try rw [line_comm b α]
          try rw [line_comm b a]
          try rw [← heq1]
          try rw [← heq2]
          exact isParallel_refl _
    -- Non-degenerate: all six side lines are genuine lines
    have hαc : α ≠ c := fun h => hab (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ h1)))
    have hβγ : β ≠ γ := fun h => hαc (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ h2)))
    have haγ : a ≠ γ := fun h => hbc (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ h4)))
    have hαβ : α ≠ β := fun h => haγ (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ h5)))
    have hPA := isProaffine_of_isAffine hAffSp.isAffine
    have hReg := hAffSp.isRegular
    have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    have hLαc : IsLine (line α c) := ⟨α, c, hαc, rfl⟩
    have hLβγ : IsLine (line β γ) := ⟨β, γ, hβγ, rfl⟩
    have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
    have hLaγ : IsLine (line a γ) := ⟨a, γ, haγ, rfl⟩
    have hLαβ : IsLine (line α β) := ⟨α, β, hαβ, rfl⟩
    have hnot_ab_bc : ¬ IsParallel (line a b) (line b c) := fun h =>
      h3 (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLβγ hLab hLbc
        (isParallel_symm (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hLab hLαc hLβγ h1 h2)) h)
    have hc_not_ab : c ∉ line a b := fun hc_mem =>
      hnot_ab_bc (by
        rw [IsLine.line_eq hLab (pair_subset_line a b (Or.inr rfl)) hc_mem hbc]
        exact isParallel_refl _)
    let P : Set X := flatHull (insert c (line a b))
    have hP : IsPlane P := isPlane_flatHull_insert hLab hc_not_ab
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have haP : a ∈ P := subset_flatHull _ (Or.inr (pair_subset_line a b (Or.inl rfl)))
    have hbP : b ∈ P := subset_flatHull _ (Or.inr (pair_subset_line a b (Or.inr rfl)))
    have hcP : c ∈ P := subset_flatHull _ (Or.inl rfl)
    have hαP : α ∈ P := mem_flat_of_isParallel_line''' hP.1
      (by rw [line_comm]; exact isParallel_symm h1) haP hbP hcP
    have hγP : γ ∈ P := mem_flat_of_isParallel_line''' hP.1 (isParallel_symm h4) hbP hcP haP
    have hβP : β ∈ P := mem_flat_of_isParallel_line''' hP.1 (isParallel_symm h5) haP hγP hαP
    -- Helper: if o ∈ line a α ∩ line b β (in P), then o ∈ line c γ
    have haα : a ≠ α := by
      rintro rfl
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a c)
        ⟨a, pair_subset_line a b (Or.inl rfl), pair_subset_line a c (Or.inl rfl)⟩).mp h1
      exact hc_not_ab (heq ▸ pair_subset_line a c (Or.inr rfl))
    have hbβ : b ≠ β := by
      rintro rfl
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line α b)
        ⟨b, pair_subset_line b c (Or.inl rfl), pair_subset_line α b (Or.inr rfl)⟩).mp
        (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLbc hLaγ hLαβ h4 h5)
      have hα_bc : α ∈ line b c := heq ▸ pair_subset_line α b (Or.inl rfl)
      exact hnot_ab_bc (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLαc hLbc
        h1 (by rw [IsLine.line_eq hLbc hα_bc (pair_subset_line b c (Or.inr rfl)) hαc]
               exact isParallel_refl _))
    have hcγ : c ≠ γ := by
      rintro rfl
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line a c)
        ⟨c, pair_subset_line b c (Or.inr rfl), pair_subset_line a c (Or.inr rfl)⟩).mp h4
      have ha_bc : a ∈ line b c := heq ▸ pair_subset_line a c (Or.inl rfl)
      exact hnot_ab_bc (by
        rw [IsLine.line_eq hLbc ha_bc (pair_subset_line b c (Or.inl rfl)) hab]
        exact isParallel_refl _)
    have hconc_step : ∀ (a₁ b₁ c₁ α₁ β₁ γ₁ : P),
        IsParallel (line a₁ b₁) (line α₁ c₁) →
        IsParallel (line α₁ c₁) (line β₁ γ₁) →
        ¬ IsParallel (line β₁ γ₁) (line b₁ c₁) →
        IsParallel (line b₁ c₁) (line a₁ γ₁) →
        IsParallel (line a₁ γ₁) (line α₁ β₁) →
        a₁ ≠ b₁ → b₁ ≠ c₁ → a₁ ≠ α₁ → b₁ ≠ β₁ → c₁ ≠ γ₁ →
        ∀ o : P, o ∈ line a₁ α₁ → o ∈ line b₁ β₁ → o ∈ line c₁ γ₁ := by
      intro a₁ b₁ c₁ α₁ β₁ γ₁ k1 k2 k3 k4 k5 kab kbc kaα kbβ kcγ o ho_aα ho_bβ
      have kαc : α₁ ≠ c₁ := fun h => kab (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ k1)))
      have kβγ : β₁ ≠ γ₁ := fun h => kαc (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ k2)))
      have kaγ : a₁ ≠ γ₁ := fun h => kbc (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ k4)))
      have kαβ : α₁ ≠ β₁ := fun h => kaγ (eq_of_isParallel_singleton''' (isParallel_symm (h ▸ k5)))
      have kLab : IsLine (line a₁ b₁) := ⟨a₁, b₁, kab, rfl⟩
      have kLαc : IsLine (line α₁ c₁) := ⟨α₁, c₁, kαc, rfl⟩
      have kLβγ : IsLine (line β₁ γ₁) := ⟨β₁, γ₁, kβγ, rfl⟩
      have kLbc : IsLine (line b₁ c₁) := ⟨b₁, c₁, kbc, rfl⟩
      have kLaγ : IsLine (line a₁ γ₁) := ⟨a₁, γ₁, kaγ, rfl⟩
      have kLαβ : IsLine (line α₁ β₁) := ⟨α₁, β₁, kαβ, rfl⟩
      have knot_ab_bc : ¬ IsParallel (line a₁ b₁) (line b₁ c₁) := fun h =>
        k3 (hAP.isParallel_trans kLβγ kLab kLbc
          (isParallel_symm (hAP.isParallel_trans kLab kLαc kLβγ k1 k2)) h)
      -- Degenerate cases where o lies on one of the side lines
      by_cases ho_αc : o ∈ line α₁ c₁
      · have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁ α₁) (isFlat_line α₁ c₁)
          ⟨α₁, pair_subset_line a₁ α₁ (Or.inr rfl), pair_subset_line α₁ c₁ (Or.inl rfl)⟩).mp
        by_cases hoα : o = α₁
        · subst hoα
          have heq_bβ : line b₁ β₁ = line o β₁ :=
            (line_eq_of_mem ho_bβ (pair_subset_line b₁ β₁ (Or.inr rfl)) kαβ).symm
          have hb_αβ : b₁ ∈ line o β₁ := heq_bβ ▸ pair_subset_line b₁ β₁ (Or.inl rfl)
          have heq_bc : line b₁ c₁ = line o β₁ :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ c₁) (isFlat_line o β₁)
              ⟨b₁, pair_subset_line b₁ c₁ (Or.inl rfl), hb_αβ⟩).mp
              (hAP.isParallel_trans kLbc kLaγ kLαβ k4 k5)
          have ho_bc : o ∈ line b₁ c₁ := heq_bc.symm ▸ pair_subset_line o β₁ (Or.inl rfl)
          exact False.elim (knot_ab_bc (hAP.isParallel_trans kLab kLαc kLbc k1
            (by rw [IsLine.line_eq kLbc ho_bc (pair_subset_line b₁ c₁ (Or.inr rfl)) kαc]
                exact isParallel_refl _)))
        · have hl_aα : line a₁ α₁ = line α₁ c₁ :=
            IsLine.eq_of_mem_two ⟨a₁, α₁, kaα, rfl⟩ kLαc ho_aα
              (pair_subset_line a₁ α₁ (Or.inr rfl)) ho_αc (pair_subset_line α₁ c₁ (Or.inl rfl)) hoα
          have ha_αc : a₁ ∈ line α₁ c₁ := hl_aα ▸ pair_subset_line a₁ α₁ (Or.inl rfl)
          have heq_ab : line a₁ b₁ = line α₁ c₁ :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁ b₁) (isFlat_line α₁ c₁)
              ⟨a₁, pair_subset_line a₁ b₁ (Or.inl rfl), ha_αc⟩).mp k1
          have hc_ab : c₁ ∈ line a₁ b₁ := heq_ab.symm ▸ pair_subset_line α₁ c₁ (Or.inr rfl)
          exact False.elim (knot_ab_bc (by
            rw [IsLine.line_eq kLab (pair_subset_line a₁ b₁ (Or.inr rfl)) hc_ab kbc]
            exact isParallel_refl _))
      have knot_bβ_αc : ¬ IsParallel (line b₁ β₁) (line α₁ c₁) := fun h => by
        have heq_bβ : line b₁ β₁ = line a₁ b₁ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ β₁) (isFlat_line a₁ b₁)
            ⟨b₁, pair_subset_line b₁ β₁ (Or.inl rfl), pair_subset_line a₁ b₁ (Or.inr rfl)⟩).mp
            (hAP.isParallel_trans ⟨b₁, β₁, kbβ, rfl⟩ kLαc kLab h (isParallel_symm k1))
        have hβ_ab : β₁ ∈ line a₁ b₁ := heq_bβ ▸ pair_subset_line b₁ β₁ (Or.inr rfl)
        have heq_βγ : line β₁ γ₁ = line a₁ b₁ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line β₁ γ₁) (isFlat_line a₁ b₁)
            ⟨β₁, pair_subset_line β₁ γ₁ (Or.inl rfl), hβ_ab⟩).mp
            (isParallel_symm (hAP.isParallel_trans kLab kLαc kLβγ k1 k2))
        have hγ_ab : γ₁ ∈ line a₁ b₁ := heq_βγ ▸ pair_subset_line β₁ γ₁ (Or.inr rfl)
        exact knot_ab_bc (hAP.isParallel_trans kLab kLaγ kLbc
          (by rw [IsLine.line_eq kLab (pair_subset_line a₁ b₁ (Or.inl rfl)) hγ_ab kaγ]
              exact isParallel_refl _) (isParallel_symm k4))
      -- Construct affine base B with origin o and diunit e ∈ line b₁ β₁ ∩ line α₁ c₁
      obtain ⟨e, he_bβ, he_αc⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel ⟨b₁, β₁, kbβ, rfl⟩ kLαc knot_bβ_αc).exists
      have hoe : o ≠ e := fun h => ho_αc (h ▸ he_αc)
      let H₀ := parallelThrough hAP kLbc o
      let V₀ := parallelThrough hAP kLαc o
      have hH₀ := parallelThrough_spec hAP kLbc o
      have hV₀ := parallelThrough_spec hAP kLαc o
      have knot_H₀_αc : ¬ IsParallel H₀ (line α₁ c₁) := fun h =>
        knot_ab_bc (hAP.isParallel_trans kLab kLαc kLbc k1
          (hAP.isParallel_trans kLαc hH₀.1 kLbc (isParallel_symm h) hH₀.2.2))
      have knot_V₀_eH : ¬ IsParallel V₀ (parallelThrough hAP kLbc e) := fun h =>
        knot_ab_bc (hAP.isParallel_trans kLab kLαc kLbc k1
          (hAP.isParallel_trans kLαc hV₀.1 kLbc (isParallel_symm hV₀.2.2)
            (hAP.isParallel_trans hV₀.1 (parallelThrough_spec hAP kLbc e).1 kLbc h
              (parallelThrough_spec hAP kLbc e).2.2)))
      obtain ⟨u, huH₀, hu_αc⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hH₀.1 kLαc knot_H₀_αc).exists
      obtain ⟨w, hwV₀, hw_eH⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hV₀.1
          (parallelThrough_spec hAP kLbc e).1 knot_V₀_eH).exists
      have hou : o ≠ u := fun h => ho_αc (h ▸ hu_αc)
      have how : o ≠ w := by
        rintro rfl
        have h1' : parallelThrough hAP kLbc e = H₀ :=
          parallelThrough_unique hAP kLbc (parallelThrough_spec hAP kLbc e).1 hw_eH
            (parallelThrough_spec hAP kLbc e).2.2
        have heH₀ : e ∈ H₀ := h1' ▸ (parallelThrough_spec hAP kLbc e).2.1
        have heq_diag : line b₁ β₁ = H₀ :=
          (line_eq_of_mem ho_bβ he_bβ hoe).symm.trans (IsLine.line_eq hH₀.1 hH₀.2.1 heH₀ hoe)
        have hβ_H₀ : β₁ ∈ H₀ := heq_diag ▸ pair_subset_line b₁ β₁ (Or.inr rfl)
        have hb_H₀ : b₁ ∈ H₀ := heq_diag ▸ pair_subset_line b₁ β₁ (Or.inl rfl)
        have heq_bc : line b₁ c₁ = H₀ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ c₁) (isFlat_of_isLine hH₀.1)
            ⟨b₁, pair_subset_line b₁ c₁ (Or.inl rfl), hb_H₀⟩).mp (isParallel_symm hH₀.2.2)
        have heq_αβ : line α₁ β₁ = H₀ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line α₁ β₁) (isFlat_of_isLine hH₀.1)
            ⟨β₁, pair_subset_line α₁ β₁ (Or.inr rfl), hβ_H₀⟩).mp
            (hAP.isParallel_trans kLαβ kLbc hH₀.1
              (isParallel_symm (hAP.isParallel_trans kLbc kLaγ kLαβ k4 k5))
              (isParallel_symm hH₀.2.2))
        have hα_H₀ : α₁ ∈ H₀ := heq_αβ ▸ pair_subset_line α₁ β₁ (Or.inl rfl)
        have hc_H₀ : c₁ ∈ H₀ := heq_bc ▸ pair_subset_line b₁ c₁ (Or.inr rfl)
        exact knot_H₀_αc (by rw [IsLine.line_eq hH₀.1 hα_H₀ hc_H₀ kαc]; exact isParallel_refl _)
      have hline_ou : line o u = H₀ := IsLine.line_eq hH₀.1 hH₀.2.1 huH₀ hou
      have hline_ow : line o w = V₀ := IsLine.line_eq hV₀.1 hV₀.2.1 hwV₀ how
      have hw_not_ou : w ∉ line o u := fun hw => by
        rw [hline_ou] at hw
        have heq := IsLine.line_eq hH₀.1 hH₀.2.1 hw how
        rw [hline_ow] at heq
        exact knot_H₀_αc (by change IsParallel (parallelThrough hAP kLbc o)
                                      (line α₁ c₁); rw [← heq]; exact hV₀.2.2)
      have htri : IsTriangle u o w := by
        have hPl : IsPlane (flatHull ({u, o, w} : Set P)) := by
          have : ({u, o, w} : Set P) = insert w {o, u} := by ext z; simp [or_comm, or_left_comm]
          rw [this, ← flatHull_insert_flatHull, flatHull_pair]
          exact isPlane_flatHull_insert ⟨o, u, hou, rfl⟩ hw_not_ou
        simpa [IsTriangle, rank_flatHull] using hPl.2
      let B : AffineBase P := ⟨u, o, w, htri⟩
      have hue : u ≠ e := fun h => how (by
        have h1' : parallelThrough hAP kLbc o = parallelThrough hAP kLbc e :=
          parallelThrough_unique hAP kLbc hH₀.1 (h ▸ huH₀) hH₀.2.2
        exact (hAP.existsUnique_inter_of_not_isParallel hV₀.1 hH₀.1 (fun hpar =>
          knot_H₀_αc (hAP.isParallel_trans hH₀.1 hV₀.1 kLαc (isParallel_symm hpar) hV₀.2.2))).unique
          ⟨hV₀.2.1, hH₀.2.1⟩ ⟨hwV₀, h1'.symm ▸ hw_eH⟩)
      have hwe : w ≠ e := fun h => ho_αc (by
        have heq :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hV₀.1) (isFlat_line α₁ c₁)
          ⟨e, h ▸ hwV₀, he_αc⟩).mp hV₀.2.2
        exact heq ▸ hV₀.2.1)
      have hpara_e : IsParallelogram B.u B.o B.w e := by
        have hl_ue : line u e = line α₁ c₁ := IsLine.line_eq kLαc hu_αc he_αc hue
        have hl_we : line w e = parallelThrough hAP kLbc e :=
          IsLine.line_eq (parallelThrough_spec hAP kLbc e).1 hw_eH
            (parallelThrough_spec hAP kLbc e).2.1 hwe
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [line_comm u o, hline_ou, hl_we]
          exact hAP.isParallel_trans hH₀.1 kLbc (parallelThrough_spec hAP kLbc e).1 hH₀.2.2
            (isParallel_symm (parallelThrough_spec hAP kLbc e).2.2)
        · intro heq; rw [line_comm u o, hline_ou, hl_we] at heq
          exact hue ((hAP.existsUnique_inter_of_not_isParallel hH₀.1 kLαc knot_H₀_αc).unique
            ⟨huH₀, hu_αc⟩
            ⟨by change e ∈ H₀; rw [heq]; exact (parallelThrough_spec hAP kLbc e).2.1, he_αc⟩)
        · rw [hline_ow, hl_ue]; exact hV₀.2.2
        · intro heq; rw [hline_ow, hl_ue] at heq; exact ho_αc (heq ▸ hV₀.2.1)
      have hdiunit : B.diunit hAP = e := ((B.existsUnique_diunit hAP).unique hpara_e
        (B.isParallelogram_diunit hAP)).symm
      have hdiag_eq : B.diag hAP = line b₁ β₁ := by
        change line o (B.diunit hAP) = line b₁ β₁
        rw [hdiunit]
        exact line_eq_of_mem ho_bβ he_bβ hoe
      -- Check non-zero & non-e conditions for x = b₁, y = β₁, z = coordY a₁
      by_cases hob₁ : o = b₁
      · subst hob₁
        have hl : line a₁ o = line a₁ α₁ :=
          line_eq_of_mem (pair_subset_line a₁ α₁ (Or.inl rfl)) ho_aα kab
        have hα_ab : α₁ ∈ line a₁ o := hl ▸ pair_subset_line a₁ α₁ (Or.inr rfl)
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line α₁ c₁) (isFlat_line a₁ o)
          ⟨α₁, pair_subset_line α₁ c₁ (Or.inl rfl), hα_ab⟩).mp (isParallel_symm k1)
        exact False.elim (knot_ab_bc (by
          rw [IsLine.line_eq kLab (pair_subset_line a₁ o (Or.inr rfl))
            (heq ▸ pair_subset_line α₁ c₁ (Or.inr rfl)) kbc]
          exact isParallel_refl _))
      by_cases hoβ₁ : o = β₁
      · subst hoβ₁
        have hl : line a₁ α₁ = line α₁ o :=
          (line_eq_of_mem (pair_subset_line a₁ α₁ (Or.inr rfl)) ho_aα kαβ).symm
        have ha_αβ : a₁ ∈ line α₁ o := hl ▸ pair_subset_line a₁ α₁ (Or.inl rfl)
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁ γ₁) (isFlat_line α₁ o)
          ⟨a₁, pair_subset_line a₁ γ₁ (Or.inl rfl), ha_αβ⟩).mp k5
        have hγ_αβ : γ₁ ∈ line α₁ o := heq ▸ pair_subset_line a₁ γ₁ (Or.inr rfl)
        exact False.elim (k3 (hAP.isParallel_trans kLβγ kLαβ kLbc
          (by rw [IsLine.line_eq kLαβ (pair_subset_line α₁ o (Or.inr rfl)) hγ_αβ kβγ]
              exact isParallel_refl _)
          (isParallel_symm (hAP.isParallel_trans kLbc kLaγ kLαβ k4 k5))))
      let xD : B.diag hAP := ⟨b₁, hdiag_eq.symm ▸ pair_subset_line b₁ β₁ (Or.inl rfl)⟩
      let yD : B.diag hAP := ⟨β₁, hdiag_eq.symm ▸ pair_subset_line b₁ β₁ (Or.inr rfl)⟩
      let zD : B.diag hAP := B.coordY hAP a₁
      have hx0 : xD ≠ B.oDiag hAP := fun h => hob₁ (congrArg Subtype.val h).symm
      have hy0 : yD ≠ B.oDiag hAP := fun h => hoβ₁ (congrArg Subtype.val h).symm
      by_cases hz0 : zD = B.oDiag hAP
      · -- a₁ ∈ H₀, so line a₁ γ₁ = H₀, hence o ∈ H₀ = line a₁ γ₁
        -- Then o ∈ line a₁ α₁ ∩ H₀ = {a₁} or line a₁ α₁ = H₀
        have haH₀ : a₁ ∈ H₀ := by
          have h1' := (B.coordY_eq_iff hAP a₁ (B.oDiag hAP)).mp hz0
          have h2' : B.horizLine hAP a₁ = H₀ := by
            rw [← B.horizLine_eq_of_mem hAP h1']
            exact (parallelThrough_unique hAP B.isLine_horizAxis hH₀.1 hH₀.2.1
              (by change IsParallel H₀ (line o u); rw [hline_ou]; exact isParallel_refl _)).symm
          exact h2' ▸ (B.horizLine_spec hAP a₁).2.1
        have heq_aγ : line a₁ γ₁ = H₀ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁ γ₁) (isFlat_of_isLine hH₀.1)
            ⟨a₁, pair_subset_line a₁ γ₁ (Or.inl rfl), haH₀⟩).mp
            (hAP.isParallel_trans kLaγ kLbc hH₀.1 (isParallel_symm k4) (isParallel_symm hH₀.2.2))
        by_cases hoa₁ : o = a₁
        · subst hoa₁
          -- o = a₁ ∈ line b₁ β₁ ∩ line a₁ b₁ = {b₁} or line b₁ β₁ = line a₁ b₁
          -- Already know o ≠ b₁, so line b₁ β₁ = line a₁ b₁, contradicting knot_bβ_αc!
          exact False.elim (knot_bβ_αc (by
            have hl : line b₁ β₁ = line o b₁ :=
              (line_eq_of_mem ho_bβ (pair_subset_line b₁ β₁ (Or.inl rfl)) hob₁).symm
            rw [hl]; exact k1))
        · have hl : line a₁ α₁ = H₀ :=
            IsLine.eq_of_mem_two ⟨a₁, α₁, kaα, rfl⟩ hH₀.1 (pair_subset_line a₁ α₁ (Or.inl rfl))
              ho_aα haH₀ hH₀.2.1 (Ne.symm hoa₁)
          have hαH₀ : α₁ ∈ H₀ := hl ▸ pair_subset_line a₁ α₁ (Or.inr rfl)
          have heq_αβ : line α₁ β₁ = H₀ :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line α₁ β₁) (isFlat_of_isLine hH₀.1)
              ⟨α₁, pair_subset_line α₁ β₁ (Or.inl rfl), hαH₀⟩).mp
              (hAP.isParallel_trans kLαβ kLaγ hH₀.1 (isParallel_symm k5)
                (heq_aγ ▸ isParallel_refl _))
          have hβH₀ : β₁ ∈ H₀ := heq_αβ ▸ pair_subset_line α₁ β₁ (Or.inr rfl)
          have hl_bβ : line b₁ β₁ = H₀ :=
            IsLine.eq_of_mem_two ⟨b₁, β₁, kbβ, rfl⟩ hH₀.1 ho_bβ
              (pair_subset_line b₁ β₁ (Or.inr rfl)) hH₀.2.1 hβH₀ hoβ₁
          have hbH₀ : b₁ ∈ H₀ := hl_bβ ▸ pair_subset_line b₁ β₁ (Or.inl rfl)
          have heq_bc : line b₁ c₁ = H₀ :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ c₁) (isFlat_of_isLine hH₀.1)
              ⟨b₁, pair_subset_line b₁ c₁ (Or.inl rfl), hbH₀⟩).mp (isParallel_symm hH₀.2.2)
          have hcH₀ : c₁ ∈ H₀ := heq_bc ▸ pair_subset_line b₁ c₁ (Or.inr rfl)
          exact False.elim (knot_H₀_αc (by
            rw [IsLine.line_eq hH₀.1 hαH₀ hcH₀ kαc]; exact isParallel_refl _))
      let xU : B.diagUnits hAP := ⟨xD, hx0⟩
      let yU : B.diagUnits hAP := ⟨yD, hy0⟩
      let zU : B.diagUnits hAP := ⟨zD, hz0⟩
      have hxe : xU ≠ B.eDiagUnit hAP := fun h => by
        have hbe : b₁ = e := (congrArg Subtype.val (congrArg Subtype.val h)).trans hdiunit
        have hb_αc : b₁ ∈ line α₁ c₁ := hbe ▸ he_αc
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁ b₁) (isFlat_line α₁ c₁)
          ⟨b₁, pair_subset_line a₁ b₁ (Or.inr rfl), hb_αc⟩).mp k1
        exact knot_ab_bc (by
          rw [IsLine.line_eq kLab (pair_subset_line a₁ b₁ (Or.inr rfl))
            (heq ▸ pair_subset_line α₁ c₁ (Or.inr rfl)) kbc]
          exact isParallel_refl _)
      have hye : yU ≠ B.eDiagUnit hAP := fun h => by
        have hβe : β₁ = e := (congrArg Subtype.val (congrArg Subtype.val h)).trans hdiunit
        have hβ_αc : β₁ ∈ line α₁ c₁ := hβe ▸ he_αc
        exact k3 (hAP.isParallel_trans kLβγ kLαβ kLbc
          (by rw [IsLine.line_eq kLαc (pair_subset_line α₁ c₁ (Or.inl rfl)) hβ_αc kαβ]
              exact isParallel_symm k2)
          (isParallel_symm (hAP.isParallel_trans kLbc kLaγ kLαβ k4 k5)))
      by_cases hze : zU = B.eDiagUnit hAP
      · have hV_b : B.vertLine hAP b₁ = line a₁ b₁ :=
          (parallelThrough_unique hAP B.isLine_vertAxis kLab (pair_subset_line a₁ b₁ (Or.inr rfl))
            (by change IsParallel (line a₁ b₁) (line o w); rw [hline_ow]
                exact hAP.isParallel_trans kLab kLαc hV₀.1 k1 (isParallel_symm hV₀.2.2))).symm
        have hV_e : B.vertLine hAP e = line α₁ c₁ :=
          (parallelThrough_unique hAP B.isLine_vertAxis kLαc he_αc
            (by change IsParallel (line α₁ c₁) (line o w); rw [hline_ow]
                exact isParallel_symm hV₀.2.2)).symm
        have hV_β : B.vertLine hAP β₁ = line β₁ γ₁ :=
          (parallelThrough_unique hAP B.isLine_vertAxis kLβγ (pair_subset_line β₁ γ₁ (Or.inl rfl))
            (by change IsParallel (line β₁ γ₁) (line o w); rw [hline_ow]
                exact hAP.isParallel_trans kLβγ kLαc hV₀.1 (isParallel_symm k2)
                  (isParallel_symm hV₀.2.2))).symm
        have hH_b : B.horizLine hAP b₁ = line b₁ c₁ :=
          (parallelThrough_unique hAP B.isLine_horizAxis kLbc (pair_subset_line b₁ c₁ (Or.inl rfl))
            (by change IsParallel (line b₁ c₁) (line o u); rw [hline_ou]
                exact isParallel_symm hH₀.2.2)).symm
        have hH_β : B.horizLine hAP β₁ = line α₁ β₁ :=
          (parallelThrough_unique hAP B.isLine_horizAxis kLαβ (pair_subset_line α₁ β₁ (Or.inr rfl))
            (by change IsParallel (line α₁ β₁) (line o u); rw [hline_ou]
                exact hAP.isParallel_trans kLαβ kLbc hH₀.1
                  (isParallel_symm (hAP.isParallel_trans kLbc kLaγ kLαβ k4 k5))
                  (isParallel_symm hH₀.2.2))).symm
        have hH_a : B.horizLine hAP a₁ = line a₁ γ₁ :=
          (parallelThrough_unique hAP B.isLine_horizAxis kLaγ (pair_subset_line a₁ γ₁ (Or.inl rfl))
            (by change IsParallel (line a₁ γ₁) (line o u); rw [hline_ou]
                exact hAP.isParallel_trans kLaγ kLbc hH₀.1 (isParallel_symm k4)
                  (isParallel_symm hH₀.2.2))).symm
        have ha_pt : (B.coordChart hAP).symm (xU.1, B.eDiag hAP) = a₁ := by
          apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
          · exact ((B.coordX_eq_iff hAP a₁ xD).mpr (by
              rw [B.vertLine_eq_of_mem hAP (hV_b.symm ▸ pair_subset_line a₁ b₁ (Or.inl rfl))]
              exact (B.vertLine_spec hAP b₁).2.1)).symm
          · exact (congrArg Subtype.val hze).symm
        have hα_pt : (B.coordChart hAP).symm (B.eDiag hAP, yU.1) = α₁ := by
          apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
          · exact ((B.coordX_eq_iff hAP α₁ (B.eDiag hAP)).mpr (by
              rw [B.vertLine_eq_of_mem hAP (hV_e.symm ▸ pair_subset_line α₁ c₁ (Or.inl rfl))]
              change B.diunit hAP ∈ B.vertLine hAP e; rw [hdiunit]
              exact (B.vertLine_spec hAP e).2.1)).symm
          · exact ((B.coordY_eq_iff hAP α₁ yD).mpr (by
              rw [B.horizLine_eq_of_mem hAP (hH_β.symm ▸ pair_subset_line α₁ β₁ (Or.inl rfl))]
              exact (B.horizLine_spec hAP β₁).2.1)).symm
        have hc_pt : (B.coordChart hAP).symm (B.eDiag hAP, xU.1) = c₁ := by
          apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
          · exact ((B.coordX_eq_iff hAP c₁ (B.eDiag hAP)).mpr (by
              rw [B.vertLine_eq_of_mem hAP (hV_e.symm ▸ pair_subset_line α₁ c₁ (Or.inr rfl))]
              change B.diunit hAP ∈ B.vertLine hAP e; rw [hdiunit]
              exact (B.vertLine_spec hAP e).2.1)).symm
          · exact ((B.coordY_eq_iff hAP c₁ xD).mpr (by
              rw [B.horizLine_eq_of_mem hAP (hH_b.symm ▸ pair_subset_line b₁ c₁ (Or.inr rfl))]
              exact (B.horizLine_spec hAP b₁).2.1)).symm
        have hγ_pt : (B.coordChart hAP).symm (yU.1, B.eDiag hAP) = γ₁ := by
          apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
          · exact ((B.coordX_eq_iff hAP γ₁ yD).mpr (by
              rw [B.vertLine_eq_of_mem hAP (hV_β.symm ▸ pair_subset_line β₁ γ₁ (Or.inr rfl))]
              exact (B.vertLine_spec hAP β₁).2.1)).symm
          · exact ((B.coordY_eq_iff hAP γ₁ (B.eDiag hAP)).mpr (by
              rw [B.horizLine_eq_of_mem hAP (hH_a.symm ▸ pair_subset_line a₁ γ₁ (Or.inr rfl))]
              have : B.coordY hAP a₁ = B.eDiag hAP := congrArg Subtype.val hze
              exact this ▸ B.coordY_mem_horizLine hAP a₁)).symm
        have h1' : B.o ∈ line ((B.coordChart hAP).symm (xU.1, (B.eDiagUnit hAP).1))
            ((B.coordChart hAP).symm (B.eDiag hAP, yU.1)) := by
          change B.o ∈ line ((B.coordChart hAP).symm (xU.1, B.eDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, yU.1))
          rw [ha_pt, hα_pt]; exact ho_aα
        have hmul : B.dotUnit hAP xU yU = B.eDiagUnit hAP :=
          ((o_mem_line_pt_e_iff hAP B xU (B.eDiagUnit hAP) yU).mp h1').2
        have hcomm : B.dotUnit hAP yU xU = B.eDiagUnit hAP :=
          Subtype.ext ((hAll P hP B yU.1 xU.1).trans (congrArg Subtype.val hmul))
        have hres : B.o ∈ line ((B.coordChart hAP).symm (yU.1, B.eDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, xU.1)) :=
          (o_mem_line_pt_e_iff hAP B yU (B.eDiagUnit hAP) xU).mpr ⟨hye, hcomm⟩
        rw [hγ_pt, hc_pt, line_comm] at hres
        exact hres
      -- General case zU ≠ eDiagUnit: apply dot_isComm_tfae
      have hV_b : B.vertLine hAP b₁ = line a₁ b₁ :=
        (parallelThrough_unique hAP B.isLine_vertAxis kLab (pair_subset_line a₁ b₁ (Or.inr rfl))
          (by change IsParallel (line a₁ b₁) (line o w); rw [hline_ow]
              exact hAP.isParallel_trans kLab kLαc hV₀.1 k1 (isParallel_symm hV₀.2.2))).symm
      have hV_e : B.vertLine hAP e = line α₁ c₁ :=
        (parallelThrough_unique hAP B.isLine_vertAxis kLαc he_αc
          (by change IsParallel (line α₁ c₁) (line o w); rw [hline_ow]
              exact isParallel_symm hV₀.2.2)).symm
      have hV_β : B.vertLine hAP β₁ = line β₁ γ₁ :=
        (parallelThrough_unique hAP B.isLine_vertAxis kLβγ (pair_subset_line β₁ γ₁ (Or.inl rfl))
          (by change IsParallel (line β₁ γ₁) (line o w); rw [hline_ow]
              exact hAP.isParallel_trans kLβγ kLαc hV₀.1 (isParallel_symm k2)
                (isParallel_symm hV₀.2.2))).symm
      have hH_b : B.horizLine hAP b₁ = line b₁ c₁ :=
        (parallelThrough_unique hAP B.isLine_horizAxis kLbc (pair_subset_line b₁ c₁ (Or.inl rfl))
          (by change IsParallel (line b₁ c₁) (line o u); rw [hline_ou]
              exact isParallel_symm hH₀.2.2)).symm
      have hH_β : B.horizLine hAP β₁ = line α₁ β₁ :=
        (parallelThrough_unique hAP B.isLine_horizAxis kLαβ (pair_subset_line α₁ β₁ (Or.inr rfl))
          (by change IsParallel (line α₁ β₁) (line o u); rw [hline_ou]
              exact hAP.isParallel_trans kLαβ kLbc hH₀.1
                (isParallel_symm (hAP.isParallel_trans kLbc kLaγ kLαβ k4 k5))
                (isParallel_symm hH₀.2.2))).symm
      have hH_a : B.horizLine hAP a₁ = line a₁ γ₁ :=
        (parallelThrough_unique hAP B.isLine_horizAxis kLaγ (pair_subset_line a₁ γ₁ (Or.inl rfl))
          (by change IsParallel (line a₁ γ₁) (line o u); rw [hline_ou]
              exact hAP.isParallel_trans kLaγ kLbc hH₀.1 (isParallel_symm k4)
                (isParallel_symm hH₀.2.2))).symm
      have ha_pt : (B.coordChart hAP).symm (xU.1, zU.1) = a₁ := by
        apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
        · exact ((B.coordX_eq_iff hAP a₁ xD).mpr (by
            rw [B.vertLine_eq_of_mem hAP (hV_b.symm ▸ pair_subset_line a₁ b₁ (Or.inl rfl))]
            exact (B.vertLine_spec hAP b₁).2.1)).symm
        · rfl
      have hα_pt : (B.coordChart hAP).symm (B.eDiag hAP, yU.1) = α₁ := by
        apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
        · exact ((B.coordX_eq_iff hAP α₁ (B.eDiag hAP)).mpr (by
            rw [B.vertLine_eq_of_mem hAP (hV_e.symm ▸ pair_subset_line α₁ c₁ (Or.inl rfl))]
            change B.diunit hAP ∈ B.vertLine hAP e; rw [hdiunit]
            exact (B.vertLine_spec hAP e).2.1)).symm
        · exact ((B.coordY_eq_iff hAP α₁ yD).mpr (by
            rw [B.horizLine_eq_of_mem hAP (hH_β.symm ▸ pair_subset_line α₁ β₁ (Or.inl rfl))]
            exact (B.horizLine_spec hAP β₁).2.1)).symm
      have hc_pt : (B.coordChart hAP).symm (B.eDiag hAP, xU.1) = c₁ := by
        apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
        · exact ((B.coordX_eq_iff hAP c₁ (B.eDiag hAP)).mpr (by
            rw [B.vertLine_eq_of_mem hAP (hV_e.symm ▸ pair_subset_line α₁ c₁ (Or.inr rfl))]
            change B.diunit hAP ∈ B.vertLine hAP e; rw [hdiunit]
            exact (B.vertLine_spec hAP e).2.1)).symm
        · exact ((B.coordY_eq_iff hAP c₁ xD).mpr (by
            rw [B.horizLine_eq_of_mem hAP (hH_b.symm ▸ pair_subset_line b₁ c₁ (Or.inr rfl))]
            exact (B.horizLine_spec hAP b₁).2.1)).symm
      have hγ_pt : (B.coordChart hAP).symm (yU.1, zU.1) = γ₁ := by
        apply (B.coordChart hAP).symm_apply_eq.mpr; apply Prod.ext
        · exact ((B.coordX_eq_iff hAP γ₁ yD).mpr (by
            rw [B.vertLine_eq_of_mem hAP (hV_β.symm ▸ pair_subset_line β₁ γ₁ (Or.inr rfl))]
            exact (B.vertLine_spec hAP β₁).2.1)).symm
        · exact ((B.coordY_eq_iff hAP γ₁ zD).mpr (by
            rw [B.horizLine_eq_of_mem hAP (hH_a.symm ▸ pair_subset_line a₁ γ₁ (Or.inr rfl))]
            exact B.coordY_mem_horizLine hAP a₁)).symm
      have hCommU : IsCommOp (B.dotUnit hAP) := fun u v => Subtype.ext (hAll P hP B u.1 v.1)
      have hcond := ((dot_isComm_tfae hAP B).out 1 2).mp hCommU
      have hres : B.o ∈ line ((B.coordChart hAP).symm (yU.1, zU.1))
          ((B.coordChart hAP).symm (B.eDiag hAP, xU.1)) :=
        hcond xU yU zU hxe hye hze
          (show B.o ∈ line ((B.coordChart hAP).symm (xU.1, zU.1))
            ((B.coordChart hAP).symm (B.eDiag hAP, yU.1)) by
            rw [ha_pt, hα_pt]; exact ho_aα)
      rw [hγ_pt, hc_pt, line_comm] at hres
      exact hres
    -- Now conclude AreParaconcurrent {line a α, line b β, line c γ}
    by_cases hpar_ab : IsParallel (line a α) (line b β)
    · -- Parallel case: show line c γ ∥ line a α
      have hpar_ac : IsParallel (line a α) (line c γ) := by
        by_contra hnot
        have hnotP : ¬ IsParallel (line (⟨a, haP⟩ : P) ⟨α, hαP⟩) (line ⟨c, hcP⟩ ⟨γ, hγP⟩) :=
          fun h => hnot ((isParallel_subliner_iff hP.1 _ _ _ _).mp h)
        obtain ⟨o, ho_aα, ho_cγ⟩ := (hAP.existsUnique_inter_of_not_isParallel
          ⟨⟨a, haP⟩, ⟨α, hαP⟩, fun h => haα (congrArg Subtype.val h), rfl⟩
          ⟨⟨c, hcP⟩, ⟨γ, hγP⟩, fun h => hcγ (congrArg Subtype.val h), rfl⟩ hnotP).exists
        have ho_bβ : o ∈ line (⟨b, hbP⟩ : P) ⟨β, hβP⟩ :=
          hconc_step ⟨α, hαP⟩ ⟨c, hcP⟩ ⟨b, hbP⟩ ⟨a, haP⟩ ⟨γ, hγP⟩ ⟨β, hβP⟩
            ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (isParallel_symm h1))
            ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (by
              rw [line_comm γ β]
              exact isParallel_trans_lines_of_isProaffine_of_isRegular
                hPA hReg hLab hLαc hLβγ h1 h2))
            (fun h => by
              rw [isParallel_subliner_iff hP.1, line_comm γ β, line_comm c b] at h
              exact h3 h)
            ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (by
              rw [line_comm c b]
              exact isParallel_trans_lines_of_isProaffine_of_isRegular
                hPA hReg hLbc hLaγ hLαβ h4 h5))
            ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (isParallel_symm h5))
            (fun h => hαc (congrArg Subtype.val h))
            (fun h => hbc (congrArg Subtype.val h).symm)
            (fun h => haα (congrArg Subtype.val h).symm)
            (fun h => hcγ (congrArg Subtype.val h))
            (fun h => hbβ (congrArg Subtype.val h))
            o (by rw [line_comm]; exact ho_aα) ho_cγ
        have heq : line a α = line b β :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a α) (isFlat_line b β)
            ⟨o.1, ho_aα, ho_bβ⟩).mp hpar_ab
        have hb_aα : b ∈ line a α := heq.symm ▸ pair_subset_line b β (Or.inl rfl)
        have hα_ab : α ∈ line a b := by
          have := IsLine.line_eq ⟨a, α, haα, rfl⟩ (pair_subset_line a α (Or.inl rfl)) hb_aα hab
          rw [this]; exact pair_subset_line a α (Or.inr rfl)
        have heq_ab : line a b = line α c :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line α c)
            ⟨α, hα_ab, pair_subset_line α c (Or.inl rfl)⟩).mp h1
        exact hc_not_ab (heq_ab ▸ pair_subset_line α c (Or.inr rfl))
      left
      refine ⟨?_, ?_⟩
      · rintro L (rfl | rfl | rfl)
        · exact ⟨a, α, haα, rfl⟩
        · exact ⟨b, β, hbβ, rfl⟩
        · exact ⟨c, γ, hcγ, rfl⟩
      · rintro L (rfl | rfl | rfl) M (rfl | rfl | rfl)
        · exact isParallel_refl _
        · exact hpar_ab
        · exact hpar_ac
        · exact isParallel_symm hpar_ab
        · exact isParallel_refl _
        · exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨b, β, hbβ, rfl⟩ ⟨a, α, haα, rfl⟩ ⟨c, γ, hcγ, rfl⟩ (isParallel_symm hpar_ab) hpar_ac
        · exact isParallel_symm hpar_ac
        · exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨c, γ, hcγ, rfl⟩ ⟨a, α, haα, rfl⟩ ⟨b, β, hbβ, rfl⟩ (isParallel_symm hpar_ac) hpar_ab
        · exact isParallel_refl _
    · -- Concurrent case: line a α and line b β meet at o
      have hnotP : ¬ IsParallel (line (⟨a, haP⟩ : P) ⟨α, hαP⟩) (line ⟨b, hbP⟩ ⟨β, hβP⟩) :=
        fun h => hpar_ab ((isParallel_subliner_iff hP.1 _ _ _ _).mp h)
      obtain ⟨o, ho_aα, ho_bβ⟩ := (hAP.existsUnique_inter_of_not_isParallel
        ⟨⟨a, haP⟩, ⟨α, hαP⟩, fun h => haα (congrArg Subtype.val h), rfl⟩
        ⟨⟨b, hbP⟩, ⟨β, hβP⟩, fun h => hbβ (congrArg Subtype.val h), rfl⟩ hnotP).exists
      have ho_cγ : o ∈ line (⟨c, hcP⟩ : P) ⟨γ, hγP⟩ :=
        hconc_step ⟨a, haP⟩ ⟨b, hbP⟩ ⟨c, hcP⟩ ⟨α, hαP⟩ ⟨β, hβP⟩ ⟨γ, hγP⟩
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h1)
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h2)
          (fun h => h3 ((isParallel_subliner_iff hP.1 _ _ _ _).mp h))
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h4)
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h5)
          (fun h => hab (congrArg Subtype.val h))
          (fun h => hbc (congrArg Subtype.val h))
          (fun h => haα (congrArg Subtype.val h))
          (fun h => hbβ (congrArg Subtype.val h))
          (fun h => hcγ (congrArg Subtype.val h))
          o ho_aα ho_bβ
      right
      refine ⟨?_, o.1, ?_, ?_⟩
      · rintro L (rfl | rfl | rfl)
        · exact ⟨a, α, haα, rfl⟩
        · exact ⟨b, β, hbβ, rfl⟩
        · exact ⟨c, γ, hcγ, rfl⟩
      · rintro L (rfl | rfl | rfl)
        · exact ho_aα
        · exact ho_bβ
        · exact ho_cγ
      · intro o' ho'
        by_contra hne
        have heq := IsLine.eq_of_mem_two ⟨a, α, haα, rfl⟩ ⟨b, β, hbβ, rfl⟩
          (ho' _ (Or.inl rfl)) ho_aα (ho' _ (Or.inr (Or.inl rfl))) ho_bβ hne
        exact hpar_ab (heq ▸ isParallel_refl _)
  tfae_have 1 → 3 := h13
  tfae_have 1 → 4 := h14
  tfae_have 4 → 5 := h45
  tfae_have 5 → 2 := h52
  tfae_have 2 → 4 := h24
  tfae_have 4 → 3 := h43
  tfae_have 3 → 1 := h31
  tfae_finish

end Liner
