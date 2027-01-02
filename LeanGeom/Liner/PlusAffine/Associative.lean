import LeanGeom.Liner.PlusAffine.Inversive
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Thales

/-!
# Associative-Plus Affine Spaces (Chapter 36, §36.3)

Formalizes Definition 36.3.1, Lemma 36.3.3 (Claims 36.3.4–36.3.7), Theorem 36.3.2,
and Theorem 36.3.8:
* `IsAssociativePlus X` (Def 36.3.1)
* `isAssociativePlus_degenerate` (Lem 36.3.3)
* `isAssociativePlus_iff_forall_ternar_isAssoc` (Thm 36.3.2)
* `isDirTranslation_of_isAssociativePlus_prime_pow` (Thm 36.3.8)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Definition 36.3.1: An affine liner `X` is *associative-plus* if for every
`a, b, c, d, α, β, γ, δ ∈ X`,
`((ab ∥ cd ∥ αβ ∥ γδ ∦ bc ∥ ad ∥ βγ ∥ αδ) ∧ (aα ∥ bβ ∥ cγ)) → dδ ∥ aα`. -/
def IsAssociativePlus (X : Type u) [Liner X] : Prop :=
  ∀ (a b c d α β γ δ : X),
    IsParallel (line a b) (line c d) →
    IsParallel (line c d) (line α β) →
    IsParallel (line α β) (line γ δ) →
    ¬ IsParallel (line γ δ) (line b c) →
    IsParallel (line b c) (line a d) →
    IsParallel (line a d) (line β γ) →
    IsParallel (line β γ) (line α δ) →
    IsParallel (line a α) (line b β) →
    IsParallel (line b β) (line c γ) →
    IsParallel (line d δ) (line a α)

/-! ### Helper lemmas -/

lemma IsAssociativePlus.subliner_of_isFlat (hAssoc : IsAssociativePlus X)
    {F : Set X} (hF : IsFlat F) : IsAssociativePlus F := by
  intro a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hres := hAssoc a.1 b.1 c.1 d.1 α.1 β.1 γ.1 δ.1
    ((isParallel_subliner_iff hF _ _ _ _).mp h1)
    ((isParallel_subliner_iff hF _ _ _ _).mp h2)
    ((isParallel_subliner_iff hF _ _ _ _).mp h3)
    (fun h => h4 ((isParallel_subliner_iff hF _ _ _ _).mpr h))
    ((isParallel_subliner_iff hF _ _ _ _).mp h5)
    ((isParallel_subliner_iff hF _ _ _ _).mp h6)
    ((isParallel_subliner_iff hF _ _ _ _).mp h7)
    ((isParallel_subliner_iff hF _ _ _ _).mp h8)
    ((isParallel_subliner_iff hF _ _ _ _).mp h9)
  exact (isParallel_subliner_iff hF _ _ _ _).mpr hres

private lemma eq_of_isParallel_singleton' {a b c : X} (h3rk : IsKRanked X 3)
    (hpar : IsParallel (line a a) (line b c)) : b = c := by
  by_contra hbc
  have hL : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have hrk1 : rank (line a a) = 1 := by rw [line_self, rank_singleton]
  have hrk2 : rank (line b c) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hmin : min (rank (line a a)) (rank (line b c)) = 1 := by rw [hrk1, hrk2]; simp
  have heq := rank_eq_of_isParallel h3rk (isFlat_line a a) (isFlat_line b c)
    (by rw [hmin]; norm_num) (by rw [hmin]; norm_num) hpar
  rw [hrk1, hrk2] at heq
  norm_num at heq

private lemma line_pt_eq_vertLine'' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y₁ y₂ : B.diag hAP} (hy : y₁ ≠ y₂) :
    line ((B.coordChart hAP).symm (x, y₁)) ((B.coordChart hAP).symm (x, y₂)) =
      B.vertLine hAP x.1 := by
  have h1 := (B.fromCoord_spec hAP (x, y₁)).1
  have h2 := (B.fromCoord_spec hAP (x, y₂)).1
  have hne : (B.coordChart hAP).symm (x, y₁) ≠ (B.coordChart hAP).symm (x, y₂) := fun h =>
    hy (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2
  exact (B.vertLine_spec hAP x.1).1.line_eq h1 h2 hne

private lemma line_pt_eq_horizLine'' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x₁ x₂ y : B.diag hAP} (hx : x₁ ≠ x₂) :
    line ((B.coordChart hAP).symm (x₁, y)) ((B.coordChart hAP).symm (x₂, y)) =
      B.horizLine hAP y.1 := by
  have h1 := (B.fromCoord_spec hAP (x₁, y)).2
  have h2 := (B.fromCoord_spec hAP (x₂, y)).2
  have hne : (B.coordChart hAP).symm (x₁, y) ≠ (B.coordChart hAP).symm (x₂, y) := fun h =>
    hx (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
  exact (B.horizLine_spec hAP y.1).1.line_eq h1 h2 hne

private lemma isParallel_vertLine'' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.vertLine hAP p) (B.vertLine hAP q) :=
  hAP.isParallel_trans (B.vertLine_spec hAP p).1 B.isLine_vertAxis (B.vertLine_spec hAP q).1
    (B.vertLine_spec hAP p).2.2 (isParallel_symm (B.vertLine_spec hAP q).2.2)

private lemma isParallel_horizLine'' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.horizLine hAP p) (B.horizLine hAP q) :=
  hAP.isParallel_trans (B.horizLine_spec hAP p).1 B.isLine_horizAxis (B.horizLine_spec hAP q).1
    (B.horizLine_spec hAP p).2.2 (isParallel_symm (B.horizLine_spec hAP q).2.2)

/-! ### Lemma 36.3.3 (Degenerate cases) -/

/-- Claim 36.3.4: Degenerate case `ab ∥⊆ aα` in an affine space. -/
private lemma associativePlus_claim_ab_sub_aα (hAffSp : IsAffineSpace X)
    {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (hsub : IsSubparallel (line a b) (line a α)) :
    IsParallel (line d δ) (line a α) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  have haα_cγ : IsParallel (line a α) (line c γ) :=
    isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a α) (isFlat_line b β) (isFlat_line c γ) h8 h9
  by_cases hab : a = b
  · subst hab
    have hcd : c = d := eq_of_isParallel_singleton' h3rk h1
    have hαβ : α = β := eq_of_isParallel_singleton' h3rk
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a a) (isFlat_line c d) (isFlat_line α β) h1 h2)
    have hγδ : γ = δ := eq_of_isParallel_singleton' h3rk
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a a) (isFlat_line α β) (isFlat_line γ δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a a) (isFlat_line c d) (isFlat_line α β) h1 h2) h3)
    subst hcd hαβ hγδ
    exact isParallel_symm haα_cγ
  · have hinc : line a b ⊆ line a α :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line a α)
        ⟨a, refl_left _ _, refl_left _ _⟩).mp hsub
    have haα_ne : a ≠ α := by
      intro h; subst h
      have hb : b ∈ line a a := hinc (refl_right a b)
      rw [line_self, Set.mem_singleton_iff] at hb
      exact hab hb.symm
    have hab_eq : line a b = line a α :=
      line_eq_of_mem (refl_left a α) (hinc (refl_right a b)) hab
    have hcγ_cd : IsParallel (line c γ) (line c d) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line c γ) (isFlat_line a α) (isFlat_line c d)
        (isParallel_symm haα_cγ) (hab_eq ▸ h1)
    have hcd_eq : line c d = line c γ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c γ)
        ⟨c, refl_left _ _, refl_left _ _⟩).mp (isParallel_symm hcγ_cd)
    have hcγ_γδ : IsParallel (line c γ) (line γ δ) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line c γ) (isFlat_line α β) (isFlat_line γ δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line c γ) (isFlat_line c d) (isFlat_line α β) hcγ_cd h2) h3
    have hγδ_eq : line γ δ = line c γ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line γ δ) (isFlat_line c γ)
        ⟨γ, refl_left _ _, refl_right _ _⟩).mp (isParallel_symm hcγ_γδ)
    have hdδ_ne : d ≠ δ := by
      intro h; subst h
      have had_αδ : IsParallel (line a d) (line α d) :=
        isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a d) (isFlat_line β γ) (isFlat_line α d) h6 h7
      have had_eq : line a d = line α d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line α d)
          ⟨d, refl_right _ _, refl_right _ _⟩).mp had_αδ
      have hnot_ad_aα : ¬ IsParallel (line a d) (line a α) := by
        intro hp
        apply h4
        have hγδ_aα : IsParallel (line γ d) (line a α) :=
          isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a α) (isFlat_line c γ) (isFlat_line γ d) haα_cγ hcγ_γδ)
        have hγδ_ad := isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ d) (isFlat_line a α) (isFlat_line a d) hγδ_aα (isParallel_symm hp)
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ d) (isFlat_line a d) (isFlat_line b c) hγδ_ad (isParallel_symm h5)
      have hα_mem : α ∈ line a d := had_eq ▸ refl_left α d
      have hline_eq : line a α = line a d := line_eq_of_mem (refl_left a d) hα_mem haα_ne
      exact hnot_ad_aα (hline_eq ▸ isParallel_refl _)
    have hd_mem : d ∈ line c γ := hcd_eq ▸ refl_right c d
    have hδ_mem : δ ∈ line c γ := hγδ_eq ▸ refl_right γ δ
    have hdδ_eq : line d δ = line c γ := line_eq_of_mem hd_mem hδ_mem hdδ_ne
    rw [hdδ_eq]
    exact isParallel_symm haα_cγ

/-- Claim 36.3.5 (and 36.3.7 when `a = α`): Degenerate case `a = α` in an affine space. -/
private lemma associativePlus_claim_a_eq_α (hAffSp : IsAffineSpace X)
    {a b c d α β γ δ : X}
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (haα : a = α) :
    IsParallel (line d δ) (line a α) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  subst haα
  have hbβ : b = β := eq_of_isParallel_singleton' h3rk h8
  have hcγ : c = γ := eq_of_isParallel_singleton' h3rk
    (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a a) (isFlat_line b β) (isFlat_line c γ) h8 h9)
  subst hbβ hcγ
  have had_eq : line a d = line a δ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line a δ)
      ⟨a, refl_left _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line b c) (isFlat_line a δ) h6 h7)
  have hcd_eq : line c d = line c δ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c δ)
      ⟨c, refl_left _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line c d) (isFlat_line a b) (isFlat_line c δ) h2 h3)
  have hdδ : d = δ := by
    by_contra hne
    have heq1 : line d δ = line a d := line_eq_of_mem (refl_right a d) (had_eq ▸ refl_right a δ) hne
    have heq2 : line d δ = line c d := line_eq_of_mem (refl_right c d) (hcd_eq ▸ refl_right c δ) hne
    have hcd_ad : line c d = line a d := heq2.symm.trans heq1
    apply h4
    have hγδ_cd : IsParallel (line c δ) (line c d) := by rw [hcd_eq]; exact isParallel_refl _
    have hγδ_ad : IsParallel (line c δ) (line a d) := by rw [← hcd_ad]; exact hγδ_cd
    exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line c δ) (isFlat_line a d) (isFlat_line b c) hγδ_ad (isParallel_symm h5)
  subst hdδ
  rw [line_self, line_self]
  exact isParallel_singleton d a

/-- Claim 36.3.6: Degenerate case `ad ∥⊆ aα` in an affine space. -/
private lemma associativePlus_claim_ad_sub_aα (hAffSp : IsAffineSpace X)
    {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (hsub : IsSubparallel (line a d) (line a α)) :
    IsParallel (line d δ) (line a α) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  by_cases had : a = d
  · subst had
    have hbc : b = c := eq_of_isParallel_singleton' h3rk (isParallel_symm h5)
    have hβγ : β = γ := eq_of_isParallel_singleton' h3rk h6
    have hαδ : α = δ := eq_of_isParallel_singleton' h3rk
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a a) (isFlat_line β γ) (isFlat_line α δ) h6 h7)
    subst hbc hβγ hαδ
    exact isParallel_refl _
  · have hinc : line a d ⊆ line a α :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line a α)
        ⟨a, refl_left _ _, refl_left _ _⟩).mp hsub
    have haα_ne : a ≠ α := by
      intro h; subst h
      have hd : d ∈ line a a := hinc (refl_right a d)
      rw [line_self, Set.mem_singleton_iff] at hd
      exact had hd.symm
    have had_eq : line a d = line a α :=
      line_eq_of_mem (refl_left a α) (hinc (refl_right a d)) had
    have hαδ_eq : line α δ = line a α :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line α δ) (isFlat_line a α)
        ⟨α, refl_left _ _, refl_right _ _⟩).mp
        (isParallel_symm (had_eq ▸ isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a d) (isFlat_line β γ) (isFlat_line α δ) h6 h7))
    have hbβ_bc : IsParallel (line b β) (line b c) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line b β) (isFlat_line a α) (isFlat_line b c)
        (isParallel_symm h8) (had_eq ▸ isParallel_symm h5)
    have hbc_eq : line b c = line b β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b β)
        ⟨b, refl_left _ _, refl_left _ _⟩).mp (isParallel_symm hbβ_bc)
    have hβγ_eq : line β γ = line b β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line β γ) (isFlat_line b β)
        ⟨β, refl_left _ _, refl_right _ _⟩).mp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line β γ) (isFlat_line a α) (isFlat_line b β)
          (had_eq ▸ isParallel_symm h6) h8)
    have hdδ_ne : d ≠ δ := by
      intro h; subst h
      have hcd_γd : IsParallel (line c d) (line γ d) :=
        isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line c d) (isFlat_line α β) (isFlat_line γ d) h2 h3
      have hcd_eq : line c d = line γ d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line γ d)
          ⟨d, refl_right _ _, refl_right _ _⟩).mp hcd_γd
      have hcγ_ne : c ≠ γ := by
        intro hc; subst hc
        exact haα_ne (eq_of_isParallel_singleton' h3rk
          (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a α) (isFlat_line b β) (isFlat_line c c) h8 h9)))
      have hc_mem : c ∈ line b β := hbc_eq ▸ refl_right b c
      have hγ_mem : γ ∈ line b β := hβγ_eq ▸ refl_right β γ
      have hc_γd : c ∈ line γ d := hcd_eq ▸ refl_left c d
      have hline_eq : line c γ = line γ d := line_eq_of_mem hc_γd (refl_left γ d) hcγ_ne
      have hline_bc : line c γ = line b c := by
        rw [hbc_eq]; exact line_eq_of_mem hc_mem hγ_mem hcγ_ne
      exact h4 (by rw [← hline_eq, hline_bc]; exact isParallel_refl _)
    have hd_mem : d ∈ line a α := had_eq ▸ refl_right a d
    have hδ_mem : δ ∈ line a α := hαδ_eq ▸ refl_right α δ
    rw [line_eq_of_mem hd_mem hδ_mem hdδ_ne]
    exact isParallel_refl _

/-- Lemma 36.3.3: Degenerate cases of the associative-plus configuration in an affine space. -/
lemma isAssociativePlus_degenerate (hAffSp : IsAffineSpace X)
    {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (hdeg : IsSubparallel (line a b) (line a α) ∨ IsSubparallel (line a α) (line a b) ∨
      IsSubparallel (line a d) (line a α) ∨ IsSubparallel (line a α) (line a d)) :
    IsParallel (line d δ) (line a α) := by
  rcases hdeg with h | h | h | h
  · exact associativePlus_claim_ab_sub_aα hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9 h
  · by_cases haα : a = α
    · exact associativePlus_claim_a_eq_α hAffSp h2 h3 h4 h5 h6 h7 h8 h9 haα
    · have hinc : line a α ⊆ line a b :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line a b)
          ⟨a, refl_left _ _, refl_left _ _⟩).mp h
      have hline_eq : line a b = line a α :=
        (line_eq_of_mem (refl_left a b) (hinc (refl_right a α)) haα).symm
      exact associativePlus_claim_ab_sub_aα hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9
        (hline_eq ▸ isSubparallel_of_subset Set.Subset.rfl)
  · exact associativePlus_claim_ad_sub_aα hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9 h
  · by_cases haα : a = α
    · exact associativePlus_claim_a_eq_α hAffSp h2 h3 h4 h5 h6 h7 h8 h9 haα
    · have hinc : line a α ⊆ line a d :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line a d)
          ⟨a, refl_left _ _, refl_left _ _⟩).mp h
      have hline_eq : line a d = line a α :=
        (line_eq_of_mem (refl_left a d) (hinc (refl_right a α)) haα).symm
      exact associativePlus_claim_ad_sub_aα hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9
        (hline_eq ▸ isSubparallel_of_subset Set.Subset.rfl)

/-- Every Thalesian affine space is associative-plus. -/
lemma isAssociativePlus_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    IsAssociativePlus X := by
  intro a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases hdeg : IsSubparallel (line a b) (line a α) ∨ IsSubparallel (line a α) (line a b) ∨
      IsSubparallel (line a d) (line a α) ∨ IsSubparallel (line a α) (line a d)
  · exact isAssociativePlus_degenerate hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9 hdeg
  push Not at hdeg
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  have haα_ne : a ≠ α := by
    intro h; subst h; apply hdeg.2.1; rw [line_self]
    intro p hp q hq; rw [Set.mem_singleton_iff] at hp hq; subst hp hq
    exact subset_flatHull _ (Set.mem_insert _ _)
  have hab_ne : a ≠ b := by
    intro h; subst h; apply hdeg.1; rw [line_self]
    intro p hp q hq; rw [Set.mem_singleton_iff] at hp hq; subst hp hq
    exact subset_flatHull _ (Set.mem_insert _ _)
  have had_ne : a ≠ d := by
    intro h; subst h; apply hdeg.2.2.1; rw [line_self]
    intro p hp q hq; rw [Set.mem_singleton_iff] at hp hq; subst hp hq
    exact subset_flatHull _ (Set.mem_insert _ _)
  obtain ⟨T, hT, hTa⟩ := translationSpace_of_isThalesian hAffSp hTh a α
  have hTne : T ≠ 1 := fun h => haα_ne (by rw [h, LinerEquiv.one_apply] at hTa; exact hTa)
  have horb_par : ∀ x : X, IsParallel (line x (T x)) (line a α) := fun x => by
    rw [← hTa]
    exact hT.orbitLines_isParallel h3rk hTne (line_mem_orbitLines T x) (line_mem_orbitLines T a)
  -- Simpler direct check: T b = β, T c = γ, T d = δ
  have hTb : T b = β := by
    have h_par1 : IsParallel (line α (T b)) (line α β) := by
      have hT_ab : IsParallel (line (T a) (T b)) (line a b) := by
        rw [← T.image_line a b]; exact hT.isDilation (line a b) ⟨a, b, hab_ne, rfl⟩
      rw [hTa] at hT_ab
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line α (T b)) (isFlat_line c d) (isFlat_line α β)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line α (T b)) (isFlat_line a b) (isFlat_line c d) hT_ab h1) h2
    have h_eq1 : line α (T b) = line α β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨α, refl_left _ _, refl_left _ _⟩).mp h_par1
    have h_eq2 : line b (T b) = line b β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨b, refl_left _ _, refl_left _ _⟩).mp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line _ _) (isFlat_line a α) (isFlat_line b β) (horb_par b) h8)
    by_contra hne
    have hl1 : line (T b) β = line α β :=
      line_eq_of_mem (h_eq1 ▸ refl_right _ _) (refl_right _ _) hne
    have hl2 : line (T b) β = line b β :=
      line_eq_of_mem (h_eq2 ▸ refl_right _ _) (refl_right _ _) hne
    have hpar : IsParallel (line a b) (line a α) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line α β) (isFlat_line a α)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2)
        (by rw [← hl1, hl2]; exact isParallel_symm h8)
    exact hdeg.1 hpar.1
  have hbc_ne : b ≠ c := fun h =>
    had_ne (eq_of_isParallel_singleton' h3rk (h ▸ h5))
  have hTc : T c = γ := by
    have h_par1 : IsParallel (line β (T c)) (line β γ) := by
      have hT_bc : IsParallel (line (T b) (T c)) (line b c) := by
        rw [← T.image_line b c]; exact hT.isDilation (line b c) ⟨b, c, hbc_ne, rfl⟩
      rw [hTb] at hT_bc
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line β (T c)) (isFlat_line a d) (isFlat_line β γ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line β (T c)) (isFlat_line b c) (isFlat_line a d) hT_bc h5) h6
    have h_eq1 : line β (T c) = line β γ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨β, refl_left _ _, refl_left _ _⟩).mp h_par1
    have h_eq2 : line c (T c) = line c γ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨c, refl_left _ _, refl_left _ _⟩).mp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line _ _) (isFlat_line a α) (isFlat_line c γ) (horb_par c)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a α) (isFlat_line b β) (isFlat_line c γ) h8 h9))
    by_contra hne
    have hl1 : line (T c) γ = line β γ :=
      line_eq_of_mem (h_eq1 ▸ refl_right _ _) (refl_right _ _) hne
    have hl2 : line (T c) γ = line c γ :=
      line_eq_of_mem (h_eq2 ▸ refl_right _ _) (refl_right _ _) hne
    have hpar : IsParallel (line a d) (line a α) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line β γ) (isFlat_line a α) h6
        (by
          rw [← hl1, hl2]
          exact isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a α) (isFlat_line b β) (isFlat_line c γ) h8 h9))
    exact hdeg.2.2.1 hpar.1
  have hcd_ne : c ≠ d := fun h =>
    hab_ne (eq_of_isParallel_singleton' h3rk (h ▸ isParallel_symm h1))
  have hTd : T d = δ := by
    have h_par1 : IsParallel (line α (T d)) (line α δ) := by
      have hT_ad : IsParallel (line (T a) (T d)) (line a d) := by
        rw [← T.image_line a d]; exact hT.isDilation (line a d) ⟨a, d, had_ne, rfl⟩
      rw [hTa] at hT_ad
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line α (T d)) (isFlat_line β γ) (isFlat_line α δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line α (T d)) (isFlat_line a d) (isFlat_line β γ) hT_ad h6) h7
    have h_par2 : IsParallel (line γ (T d)) (line γ δ) := by
      have hT_cd : IsParallel (line (T c) (T d)) (line c d) := by
        rw [← T.image_line c d]; exact hT.isDilation (line c d) ⟨c, d, hcd_ne, rfl⟩
      rw [hTc] at hT_cd
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line γ (T d)) (isFlat_line α β) (isFlat_line γ δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ (T d)) (isFlat_line c d) (isFlat_line α β) hT_cd h2) h3
    have h_eq1 : line α (T d) = line α δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨α, refl_left _ _, refl_left _ _⟩).mp h_par1
    have h_eq2 : line γ (T d) = line γ δ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
        ⟨γ, refl_left _ _, refl_left _ _⟩).mp h_par2
    by_contra hne
    have hl1 : line (T d) δ = line α δ :=
      line_eq_of_mem (h_eq1 ▸ refl_right _ _) (refl_right _ _) hne
    have hl2 : line (T d) δ = line γ δ :=
      line_eq_of_mem (h_eq2 ▸ refl_right _ _) (refl_right _ _) hne
    apply h4
    rw [← hl2, hl1]
    exact isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line b c) (isFlat_line β γ) (isFlat_line α δ)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line b c) (isFlat_line a d) (isFlat_line β γ) h5 h6) h7)
  rw [← hTd]
  exact horb_par d

/-! ### Theorem 36.3.2 -/

/-- Theorem 36.3.2: An affine space `X` is associative-plus if and only if for every plane `P`
and affine base `B` in `P`, the plus loop of `B.toTernar` is associative. -/
theorem isAssociativePlus_iff_forall_ternar_isAssoc (hAffSp : IsAffineSpace X) :
    IsAssociativePlus X ↔
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus := by
  constructor
  · intro hAssoc P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hAssocP : IsAssociativePlus P := hAssoc.subliner_of_isFlat hP.1
    refine ((plus_isAssoc_tfae hAP B).out 1 3).mpr ?_
    intro a b c d α β γ δ hac hbc hbd
    let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
    have hne_ac : pt (a, c) ≠ pt (α, γ) := ((line_mem_parallelClass_diag_iff hAP B _ _).mp hac).1
    have hne_bc : pt (b, c) ≠ pt (β, γ) := ((line_mem_parallelClass_diag_iff hAP B _ _).mp hbc).1
    have hne_bd : pt (b, d) ≠ pt (β, δ) := ((line_mem_parallelClass_diag_iff hAP B _ _).mp hbd).1
    have hsub_ac : IsSubparallel (line (pt (a, c)) (pt (α, γ))) (B.diag hAP) :=
      ((line_mem_parallelClass_diag_iff hAP B _ _).mp hac).2
    have hsub_bc : IsSubparallel (line (pt (b, c)) (pt (β, γ))) (B.diag hAP) :=
      ((line_mem_parallelClass_diag_iff hAP B _ _).mp hbc).2
    have hsub_bd : IsSubparallel (line (pt (b, d)) (pt (β, δ))) (B.diag hAP) :=
      ((line_mem_parallelClass_diag_iff hAP B _ _).mp hbd).2
    have hpar_ac : IsParallel (line (pt (a, c)) (pt (α, γ))) (B.diag hAP) := hac.2
    have hpar_bc : IsParallel (line (pt (b, c)) (pt (β, γ))) (B.diag hAP) := hbc.2
    have hpar_bd : IsParallel (line (pt (b, d)) (pt (β, δ))) (B.diag hAP) := hbd.2
    by_cases hab : a = b
    · subst hab
      have hαβ : α = β := by
        have heq_L : line (pt (a, c)) (pt (α, γ)) = line (pt (a, c)) (pt (β, γ)) :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨pt (a, c), refl_left _ _, refl_left _ _⟩).mp
            (hAP.isParallel_trans ⟨_, _, hne_ac, rfl⟩ (B.isLine_diag hAP) ⟨_, _, hne_bc, rfl⟩
              hpar_ac (isParallel_symm hpar_bc))
        have hnot : ¬ IsParallel (line (pt (a, c)) (pt (α, γ))) (B.horizLine hAP γ.1) := fun hp =>
          B.not_isParallel_diag_horizLine hAP γ.1
            (hAP.isParallel_trans (B.isLine_diag hAP) ⟨_, _, hne_ac, rfl⟩
              (B.horizLine_spec hAP γ.1).1 (isParallel_symm hpar_ac) hp)
        have hpt_eq := (hAP.existsUnique_inter_of_not_isParallel ⟨_, _, hne_ac, rfl⟩
          (B.horizLine_spec hAP γ.1).1 hnot).unique
          ⟨refl_right _ _, (B.fromCoord_spec hAP (α, γ)).2⟩
          ⟨heq_L ▸ refl_right _ _, (B.fromCoord_spec hAP (β, γ)).2⟩
        exact (Prod.mk.inj ((B.coordChart hAP).symm.injective hpt_eq)).1
      subst hαβ; exact hbd
    by_cases hcd : c = d
    · subst hcd
      have hγδ : γ = δ := by
        have heq_L : line (pt (b, c)) (pt (β, γ)) = line (pt (b, c)) (pt (β, δ)) :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨pt (b, c), refl_left _ _, refl_left _ _⟩).mp
            (hAP.isParallel_trans ⟨_, _, hne_bc, rfl⟩ (B.isLine_diag hAP) ⟨_, _, hne_bd, rfl⟩
              hpar_bc (isParallel_symm hpar_bd))
        have hnot : ¬ IsParallel (line (pt (b, c)) (pt (β, γ))) (B.vertLine hAP β.1) := fun hp =>
          B.not_isParallel_diag_vertLine hAP β.1
            (hAP.isParallel_trans (B.isLine_diag hAP) ⟨_, _, hne_bc, rfl⟩
              (B.vertLine_spec hAP β.1).1 (isParallel_symm hpar_bc) hp)
        have hpt_eq := (hAP.existsUnique_inter_of_not_isParallel ⟨_, _, hne_bc, rfl⟩
          (B.vertLine_spec hAP β.1).1 hnot).unique
          ⟨refl_right _ _, (B.fromCoord_spec hAP (β, γ)).1⟩
          ⟨heq_L ▸ refl_right _ _, (B.fromCoord_spec hAP (β, δ)).1⟩
        exact (Prod.mk.inj ((B.coordChart hAP).symm.injective hpt_eq)).2
      subst hγδ; exact hac
    have hαβ : α ≠ β := by
      intro h; subst h
      have heq_L : line (pt (a, c)) (pt (α, γ)) = line (pt (b, c)) (pt (α, γ)) :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
          ⟨pt (α, γ), refl_right _ _, refl_right _ _⟩).mp
          (hAP.isParallel_trans ⟨_, _, hne_ac, rfl⟩ (B.isLine_diag hAP) ⟨_, _, hne_bc, rfl⟩
            hpar_ac (isParallel_symm hpar_bc))
      have hnot : ¬ IsParallel (line (pt (a, c)) (pt (α, γ))) (B.horizLine hAP c.1) := fun hp =>
        B.not_isParallel_diag_horizLine hAP c.1
          (hAP.isParallel_trans (B.isLine_diag hAP) ⟨_, _, hne_ac, rfl⟩
            (B.horizLine_spec hAP c.1).1 (isParallel_symm hpar_ac) hp)
      have hpt_eq := (hAP.existsUnique_inter_of_not_isParallel ⟨_, _, hne_ac, rfl⟩
        (B.horizLine_spec hAP c.1).1 hnot).unique
        ⟨refl_left _ _, (B.fromCoord_spec hAP (a, c)).2⟩
        ⟨heq_L ▸ refl_left _ _, (B.fromCoord_spec hAP (b, c)).2⟩
      exact hab (Prod.mk.inj ((B.coordChart hAP).symm.injective hpt_eq)).1
    have hγδ : γ ≠ δ := by
      intro h; subst h
      have heq_L : line (pt (b, c)) (pt (β, γ)) = line (pt (b, d)) (pt (β, γ)) :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
          ⟨pt (β, γ), refl_right _ _, refl_right _ _⟩).mp
          (hAP.isParallel_trans ⟨_, _, hne_bc, rfl⟩ (B.isLine_diag hAP) ⟨_, _, hne_bd, rfl⟩
            hpar_bc (isParallel_symm hpar_bd))
      have hnot : ¬ IsParallel (line (pt (b, c)) (pt (β, γ))) (B.vertLine hAP b.1) := fun hp =>
        B.not_isParallel_diag_vertLine hAP b.1
          (hAP.isParallel_trans (B.isLine_diag hAP) ⟨_, _, hne_bc, rfl⟩
            (B.vertLine_spec hAP b.1).1 (isParallel_symm hpar_bc) hp)
      have hpt_eq := (hAP.existsUnique_inter_of_not_isParallel ⟨_, _, hne_bc, rfl⟩
        (B.vertLine_spec hAP b.1).1 hnot).unique
        ⟨refl_left _ _, (B.fromCoord_spec hAP (b, c)).1⟩
        ⟨heq_L ▸ refl_left _ _, (B.fromCoord_spec hAP (b, d)).1⟩
      exact hcd (Prod.mk.inj ((B.coordChart hAP).symm.injective hpt_eq)).2
    have hres := hAssocP (pt (a, c)) (pt (b, c)) (pt (b, d)) (pt (a, d))
      (pt (α, γ)) (pt (β, γ)) (pt (β, δ)) (pt (α, δ))
      (by rw [line_pt_eq_horizLine'' hAP B hab, line_pt_eq_horizLine'' hAP B (Ne.symm hab)]
          exact isParallel_horizLine'' hAP B c.1 d.1)
      (by rw [line_pt_eq_horizLine'' hAP B (Ne.symm hab), line_pt_eq_horizLine'' hAP B hαβ]
          exact isParallel_horizLine'' hAP B d.1 γ.1)
      (by rw [line_pt_eq_horizLine'' hAP B hαβ, line_pt_eq_horizLine'' hAP B (Ne.symm hαβ)]
          exact isParallel_horizLine'' hAP B γ.1 δ.1)
      (by rw [line_pt_eq_horizLine'' hAP B (Ne.symm hαβ), line_pt_eq_vertLine'' hAP B hcd]
          exact fun hp => B.not_isParallel_vertLine_horizLine hAP b.1 δ.1 (isParallel_symm hp))
      (by rw [line_pt_eq_vertLine'' hAP B hcd, line_pt_eq_vertLine'' hAP B hcd]
          exact isParallel_vertLine'' hAP B b.1 a.1)
      (by rw [line_pt_eq_vertLine'' hAP B hcd, line_pt_eq_vertLine'' hAP B hγδ]
          exact isParallel_vertLine'' hAP B a.1 β.1)
      (by rw [line_pt_eq_vertLine'' hAP B hγδ, line_pt_eq_vertLine'' hAP B hγδ]
          exact isParallel_vertLine'' hAP B β.1 α.1)
      (hAP.isParallel_trans ⟨_, _, hne_ac, rfl⟩ (B.isLine_diag hAP) ⟨_, _, hne_bc, rfl⟩
        hpar_ac (isParallel_symm hpar_bc))
      (hAP.isParallel_trans ⟨_, _, hne_bc, rfl⟩ (B.isLine_diag hAP) ⟨_, _, hne_bd, rfl⟩
        hpar_bc (isParallel_symm hpar_bd))
    have hne_ad : pt (a, d) ≠ pt (α, δ) := fun h =>
      hne_ac (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ hres))
    exact ⟨⟨_, _, hne_ad, rfl⟩,
      hAP.isParallel_trans ⟨_, _, hne_ad, rfl⟩ ⟨_, _, hne_ac, rfl⟩ (B.isLine_diag hAP)
        hres hpar_ac⟩
  · intro hall
    by_cases hrk : rank (Set.univ : Set X) = 3
    · -- Plane case: X itself is an affine plane
      have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hrk⟩
      have hAP : IsAffinePlane X := ⟨hAffSp.isPlayfair, hrk⟩
      intro a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 h8 h9
      by_cases hdeg : IsSubparallel (line a b) (line a α) ∨ IsSubparallel (line a α) (line a b) ∨
          IsSubparallel (line a d) (line a α) ∨ IsSubparallel (line a α) (line a d)
      · exact isAssociativePlus_degenerate hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9 hdeg
      push Not at hdeg
      have hPA := hAffSp.isProaffine
      have hReg := hAffSp.isRegular
      have haα_ne : a ≠ α := by
        intro h; subst h; apply hdeg.2.1; rw [line_self]
        intro p hp q hq; rw [Set.mem_singleton_iff] at hp hq; subst hp hq
        exact subset_flatHull _ (Set.mem_insert _ _)
      have hab_ne : a ≠ b := by
        intro h; subst h; apply hdeg.1; rw [line_self]
        intro p hp q hq; rw [Set.mem_singleton_iff] at hp hq; subst hp hq
        exact subset_flatHull _ (Set.mem_insert _ _)
      have had_ne : a ≠ d := by
        intro h; subst h; apply hdeg.2.2.1; rw [line_self]
        intro p hp q hq; rw [Set.mem_singleton_iff] at hp hq; subst hp hq
        exact subset_flatHull _ (Set.mem_insert _ _)
      have hbc_ne : b ≠ c := fun h =>
        had_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ h5))
      have hnot_ab_ad : ¬ IsParallel (line a b) (line a d) := by
        intro hp; apply h4
        have hγδ_ab := isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3)
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ δ) (isFlat_line a d) (isFlat_line b c)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line γ δ) (isFlat_line a b) (isFlat_line a d) hγδ_ab hp)
          (isParallel_symm h5)
      -- Construct affine base B in X with horizAxis = line a b, vertAxis = line a d,
      -- diag = line a α
      have hnot_aα_bc : ¬ IsParallel (line a α) (line b c) := fun hp =>
        hdeg.2.2.2 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a α) (isFlat_line b c) (isFlat_line a d) hp h5).1
      obtain ⟨e, ⟨he_aα, he_bc⟩, _⟩ :=
        hAP.existsUnique_inter_of_not_isParallel ⟨a, α, haα_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩ hnot_aα_bc
      let L_e := parallelThrough hAP ⟨a, b, hab_ne, rfl⟩ e
      have hLe_spec := parallelThrough_spec hAP ⟨a, b, hab_ne, rfl⟩ e
      have hnot_Le_ad : ¬ IsParallel L_e (line a d) := fun hp =>
        hnot_ab_ad (hAP.isParallel_trans ⟨a, b, hab_ne, rfl⟩ hLe_spec.1 ⟨a, d, had_ne, rfl⟩
          (isParallel_symm hLe_spec.2.2) hp)
      obtain ⟨w, ⟨hw_Le, hw_ad⟩, _⟩ :=
        hAP.existsUnique_inter_of_not_isParallel hLe_spec.1 ⟨a, d, had_ne, rfl⟩ hnot_Le_ad
      have hwa_ne : w ≠ a := by
        intro h; subst h
        have hLe_eq : L_e = line w b :=
          (isParallel_iff_eq_of_inter_nonempty
            (by rcases hLe_spec.1 with ⟨x, y, _, hL⟩; rw [hL]; exact isFlat_line x y)
            (isFlat_line w b) ⟨w, hw_Le, refl_left w b⟩).mp hLe_spec.2.2
        have he_ab : e ∈ line w b := hLe_eq ▸ hLe_spec.2.1
        have he_ne_a : e ≠ w := by
          intro hea; subst hea
          have : line e b = line b c :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line e b) (isFlat_line b c)
              ⟨b, refl_right _ _, refl_left _ _⟩).mp
              (by exfalso; exact hnot_ab_ad (by
                have ha_bc : e ∈ line b c := he_bc
                have hline : line e b = line b c := line_eq_of_mem ha_bc (refl_left b c) hab_ne
                rw [hline]; exact h5))
          exact hnot_ab_ad (this ▸ h5)
        have h1' := line_eq_of_mem (refl_left _ _) he_aα he_ne_a.symm
        have h2' := line_eq_of_mem (refl_left _ _) he_ab he_ne_a.symm
        exact hdeg.1 (by rw [← h2', h1']; exact (isParallel_refl _).1)
      have htri_baw : IsTriangle b a w := by
        have hb_not_ad : b ∉ line a d := fun hb =>
          hnot_ab_ad (line_eq_of_mem (refl_left a d) hb hab_ne ▸ isParallel_refl _)
        have hline_aw : line a w = line a d := line_eq_of_mem (refl_left a d) hw_ad hwa_ne.symm
        have hPl := isPlane_flatHull_insert ⟨a, w, hwa_ne.symm, rfl⟩ (hline_aw.symm ▸ hb_not_ad)
        have hset : flatHull ({b, a, w} : Set X) = flatHull (insert b (line a w)) := by
          rw [← flatHull_pair a w, flatHull_insert_flatHull]
        unfold IsTriangle; rw [← rank_flatHull, hset]; exact hPl.2
      let B : AffineBase X := ⟨b, a, w, htri_baw⟩
      have he_diunit : e = B.diunit hAP := by
        refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
        have hwe_ne : w ≠ e := by
          intro h; subst h
          have he_ne_a : w ≠ a := hwa_ne
          have hline_eq : line a α = line a d :=
            (line_eq_of_mem (refl_left a α) he_aα he_ne_a.symm).symm.trans
              (line_eq_of_mem (refl_left a d) hw_ad he_ne_a.symm)
          exact hdeg.2.2.2 (by rw [hline_eq]; exact (isParallel_refl _).1)
        have hbe_ne : b ≠ e := by
          intro h; subst h
          exact hdeg.1
            (by rw [line_eq_of_mem (refl_left a α) he_aα hab_ne]; exact (isParallel_refl _).1)
        have hline_we : line w e = L_e := hLe_spec.1.line_eq hw_Le hLe_spec.2.1 hwe_ne
        have hline_be : line b e = line b c := line_eq_of_mem (refl_left b c) he_bc hbe_ne
        have hline_aw : line a w = line a d := line_eq_of_mem (refl_left a d) hw_ad hwa_ne.symm
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [line_comm b a, hline_we]; exact isParallel_symm hLe_spec.2.2
        · intro heq
          have hw_ab : w ∈ line a b := line_comm b a ▸ (heq ▸ refl_left w e)
          exact hnot_ab_ad (hline_aw ▸ (line_eq_of_mem (refl_left a b) hw_ab hwa_ne.symm ▸
            isParallel_refl _))
        · rw [hline_aw, hline_be]; exact isParallel_symm h5
        · intro heq
          have hb_ad : b ∈ line a d := hline_aw ▸ (heq ▸ refl_left b e)
          exact hnot_ab_ad (line_eq_of_mem (refl_left a d) hb_ad hab_ne ▸ isParallel_refl _)
      have hdiag_eq : B.diag hAP = line a α := by
        change line a (B.diunit hAP) = line a α
        rw [← he_diunit]
        have hea : a ≠ e := by rw [he_diunit]; exact B.o_ne_diunit hAP
        exact line_eq_of_mem (refl_left a α) he_aα hea
      -- Transfer associativity from Set.univ to X via the tautological LinerEquiv
      let eUniv : LinerEquiv X (Set.univ : Set X) :=
        { toEquiv := (Equiv.Set.univ X).symm
          map_L_iff := Iff.rfl }
      let B_univ : AffineBase (Set.univ : Set X) :=
        ⟨⟨b, trivial⟩, ⟨a, trivial⟩, ⟨w, trivial⟩, by
          unfold IsTriangle
          have h1' : eUniv '' ({b, a, w} : Set X) =
              ({⟨b, trivial⟩, ⟨a, trivial⟩, ⟨w, trivial⟩} : Set (Set.univ : Set X)) := by
            ext ⟨z, _⟩; simp [eUniv]
          rw [← h1', eUniv.rank_image]; exact htri_baw⟩
      have hAssocUniv := hall Set.univ hP B_univ
      have hB_eq : BasedAffinePlaneEquiv B B_univ :=
        { toLinerEquiv := eUniv, map_u := rfl, map_o := rfl, map_w := rfl }
      let eT := hB_eq.toTernarEquiv hAP (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)
      have hAssocB : IsAssocOp (B.toTernar hAP).plus := by
        intro x y z
        apply eT.injective
        have hmap : ∀ p q : B.diag hAP,
            eT ((B.toTernar hAP).plus p q) =
              (B_univ.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus
                (eT p) (eT q) := fun p q => by
          change eT ((B.toTernar hAP).T p (B.toTernar hAP).one q) = _
          exact (eT.map_T p (B.toTernar hAP).one q).trans
            (congrArg (fun u => (B_univ.toTernar _).T (eT p) u (eT q)) eT.map_one)
        rw [hmap, hmap, hmap, hmap, hAssocUniv]
      -- Now apply Prop 35.1.4 (3) to B!
      have hProp3 : ∀ (a₁ b₁ c₁ d₁ α₁ β₁ γ₁ δ₁ : B.diag hAP),
          line ((B.coordChart hAP).symm (a₁, c₁)) ((B.coordChart hAP).symm (α₁, γ₁)) ∈
            parallelClass (B.diag hAP) →
          line ((B.coordChart hAP).symm (b₁, c₁)) ((B.coordChart hAP).symm (β₁, γ₁)) ∈
            parallelClass (B.diag hAP) →
          line ((B.coordChart hAP).symm (b₁, d₁)) ((B.coordChart hAP).symm (β₁, δ₁)) ∈
            parallelClass (B.diag hAP) →
          line ((B.coordChart hAP).symm (a₁, d₁)) ((B.coordChart hAP).symm (α₁, δ₁)) ∈
            parallelClass (B.diag hAP) :=
        ((plus_isAssoc_tfae hAP B).out 1 3).mp hAssocB
      have hH_eq : line B.o B.u = line a b := rfl
      have hV_eq : line B.o B.w = line a d := line_eq_of_mem (refl_left a d) hw_ad hwa_ne.symm
      have hcd_ne : c ≠ d := fun h =>
        hab_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h1))
      have hαβ_ne : α ≠ β := fun h =>
        hcd_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h2))
      have hγδ_ne : γ ≠ δ := fun h =>
        hαβ_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h3))
      have hβγ_ne : β ≠ γ := fun h =>
        had_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h6))
      have hαδ_ne : α ≠ δ := fun h =>
        hβγ_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h7))
      have hbβ_ne : b ≠ β := fun h =>
        haα_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h8))
      have hcγ_ne : c ≠ γ := fun h =>
        hbβ_ne (eq_of_isParallel_singleton' hAP.isKRanked_three (h ▸ isParallel_symm h9))
      have hcoordY_eq : ∀ {p q : X}, p ≠ q → IsParallel (line p q) (line a b) →
          B.coordY hAP p = B.coordY hAP q := by
        intro p q hpq hpar
        have hhl : line p q = B.horizLine hAP p :=
          parallelThrough_unique hAP B.isLine_horizAxis ⟨p, q, hpq, rfl⟩ (refl_left p q)
            (hH_eq.symm ▸ hpar)
        have hhl2 := B.horizLine_eq_of_mem hAP (by rw [← hhl]; exact refl_right p q)
        rw [B.coordY_eq_iff, ← hhl2]; exact B.coordY_mem_horizLine hAP q
      have hcoordX_eq : ∀ {p q : X}, p ≠ q → IsParallel (line p q) (line a d) →
          B.coordX hAP p = B.coordX hAP q := by
        intro p q hpq hpar
        have hvl : line p q = B.vertLine hAP p :=
          parallelThrough_unique hAP B.isLine_vertAxis ⟨p, q, hpq, rfl⟩ (refl_left p q)
            (hV_eq.symm ▸ hpar)
        have hvl2 := B.vertLine_eq_of_mem hAP (by rw [← hvl]; exact refl_right p q)
        rw [B.coordX_eq_iff, ← hvl2]; exact B.coordX_mem_vertLine hAP q
      have hYa_b : B.coordY hAP a = B.coordY hAP b := hcoordY_eq hab_ne (isParallel_refl _)
      have hYc_d : B.coordY hAP c = B.coordY hAP d := hcoordY_eq hcd_ne (isParallel_symm h1)
      have hYα_β : B.coordY hAP α = B.coordY hAP β :=
        hcoordY_eq hαβ_ne (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2))
      have hYγ_δ : B.coordY hAP γ = B.coordY hAP δ :=
        hcoordY_eq hγδ_ne (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3))
      have hXb_c : B.coordX hAP b = B.coordX hAP c := hcoordX_eq hbc_ne h5
      have hXa_d : B.coordX hAP a = B.coordX hAP d := hcoordX_eq had_ne (isParallel_refl _)
      have hXβ_γ : B.coordX hAP β = B.coordX hAP γ := hcoordX_eq hβγ_ne (isParallel_symm h6)
      have hXα_δ : B.coordX hAP α = B.coordX hAP δ :=
        hcoordX_eq hαδ_ne (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a d) (isFlat_line β γ) (isFlat_line α δ) h6 h7))
      have hpt_eq : ∀ p : X, (B.coordChart hAP).symm (B.coordX hAP p, B.coordY hAP p) = p :=
        fun p => (B.coordChart hAP).symm_apply_apply p
      have hres := hProp3 (B.coordX hAP a) (B.coordX hAP b) (B.coordY hAP a) (B.coordY hAP c)
        (B.coordX hAP α) (B.coordX hAP β) (B.coordY hAP α) (B.coordY hAP γ)
        (by rw [hpt_eq a, hpt_eq α, hdiag_eq]; exact ⟨⟨a, α, haα_ne, rfl⟩, isParallel_refl _⟩)
        (by rw [hYa_b, hYα_β, hpt_eq b, hpt_eq β, hdiag_eq]
            exact ⟨⟨b, β, hbβ_ne, rfl⟩, isParallel_symm h8⟩)
        (by rw [hXb_c, hXβ_γ, hpt_eq c, hpt_eq γ, hdiag_eq]
            exact ⟨⟨c, γ, hcγ_ne, rfl⟩, isParallel_symm
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a α) (isFlat_line b β) (isFlat_line c γ) h8 h9)⟩)
      rw [hXa_d, hYc_d, hXα_δ, hYγ_δ, hpt_eq d, hpt_eq δ, hdiag_eq] at hres
      exact hres.2
    · -- Higher-dimensional case: rank ≥ 4 → Desarguesian → Thalesian → associative-plus
      have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk
      have hTh : IsThalesian X :=
        isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
      exact isAssociativePlus_of_isThalesian hAffSp hTh

/-! ### Theorem 36.3.8 -/

/-- Theorem 36.3.8: Every associative-plus affine space of prime-power order `p ^ n` is
`∂`-translation. -/
theorem isDirTranslation_of_isAssociativePlus_prime_pow (hAffSp : IsAffineSpace X)
    (hAssoc : IsAssociativePlus X) {p n : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u})) :
    IsDirTranslation X := by
  by_cases hrk : rank (Set.univ : Set X) = 3
  · have hAP : IsAffinePlane X := ⟨hAffSp.isPlayfair, hrk⟩
    have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hrk⟩
    refine isDirTranslation_of_symSharpUV_subgroup hAffSp.isPlayfair hrk hp h2 ?_
    intro Δ hΔ h v hΔh hΔv
    by_cases hhv : h = v
    · subst hhv
      refine ⟨⊥, ?_⟩
      exact (symSharpUV_self _ (show IsPlaneLiner X from hrk) hΔ hΔh).symm
    · obtain ⟨o, hoΔ, e, heΔ, hoe⟩ := hΔ.exists_two_ne
      have h_not_hv' : ¬ IsParallel (dirLine o h) (dirLine e v) := by
        intro hp'
        have hmem_h : dirLine e v ∈ h.1 := by
          rw [← h.parallelClass_eq (dirLine_mem o h)]
          exact ⟨dirLine_isLine e v, isParallel_symm hp'⟩
        exact hhv (Boundary.eq_of_mem_mem hmem_h (dirLine_mem e v))
      have h_not_vh : ¬ IsParallel (dirLine o v) (dirLine e h) := by
        intro hp'
        have hmem_v : dirLine e h ∈ v.1 := by
          rw [← v.parallelClass_eq (dirLine_mem o v)]
          exact ⟨dirLine_isLine e h, isParallel_symm hp'⟩
        exact hhv (Boundary.eq_of_mem_mem (dirLine_mem e h) hmem_v)
      obtain ⟨u, ⟨hu_oh, hu_ev⟩, _⟩ :=
        hAP.existsUnique_inter_of_not_isParallel (dirLine_isLine o h) (dirLine_isLine e v) h_not_hv'
      obtain ⟨w, ⟨hw_ov, hw_eh⟩, _⟩ :=
        hAP.existsUnique_inter_of_not_isParallel (dirLine_isLine o v) (dirLine_isLine e h) h_not_vh
      have hou_ne : o ≠ u := by
        intro h'; subst h'
        have heq : dirLine o v = Δ := by
          have : o ∈ dirLine e v := hu_ev
          have : line o e = dirLine e v := (dirLine_isLine e v).line_eq this (mem_dirLine e v) hoe
          rw [← hΔ.line_eq hoΔ heΔ hoe, this, dirLine_eq_of_mem (dirLine_mem e v) hu_ev]
        exact hΔv (heq ▸ dirLine_mem o v)
      have how_ne : o ≠ w := by
        intro h'; subst h'
        have heq : dirLine o h = Δ := by
          have : line o e = dirLine e h := (dirLine_isLine e h).line_eq hw_eh (mem_dirLine e h) hoe
          rw [← hΔ.line_eq hoΔ heΔ hoe, this, dirLine_eq_of_mem (dirLine_mem e h) hw_eh]
        exact hΔh (heq ▸ dirLine_mem o h)
      have hline_ou : line o u = dirLine o h :=
        (dirLine_isLine o h).line_eq (mem_dirLine o h) hu_oh hou_ne
      have hline_ow : line o w = dirLine o v :=
        (dirLine_isLine o v).line_eq (mem_dirLine o v) hw_ov how_ne
      have htri : IsTriangle u o w := by
        have hu_not_ow : u ∉ line o w := by
          intro huw
          have heq : line o u = line o w := line_eq_of_mem (refl_left o w) huw hou_ne
          rw [hline_ou, hline_ow] at heq
          exact hhv (Boundary.eq_of_mem_mem (dirLine_mem o h) (heq ▸ dirLine_mem o v))
        have hPl := isPlane_flatHull_insert ⟨o, w, how_ne, rfl⟩ hu_not_ow
        have hset : flatHull ({u, o, w} : Set X) = flatHull (insert u (line o w)) := by
          rw [← flatHull_pair o w, flatHull_insert_flatHull]
        unfold IsTriangle; rw [← rank_flatHull, hset]; exact hPl.2
      let B : AffineBase X := ⟨u, o, w, htri⟩
      have he_diunit : e = B.diunit hAP := by
        refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
        have hwe_ne : w ≠ e := by
          intro h'; subst h'
          exact hΔv (by rw [← hΔ.line_eq hoΔ heΔ hoe, hline_ow]; exact dirLine_mem o v)
        have hue_ne : u ≠ e := by
          intro h'; subst h'
          exact hΔh (by rw [← hΔ.line_eq hoΔ heΔ hoe, hline_ou]; exact dirLine_mem o h)
        have hline_we : line w e = dirLine e h :=
          (dirLine_isLine e h).line_eq hw_eh (mem_dirLine e h) hwe_ne
        have hline_ue : line u e = dirLine e v :=
          (dirLine_isLine e v).line_eq hu_ev (mem_dirLine e v) hue_ne
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [line_comm u o, hline_ou, hline_we]; exact dirLine_isParallel o e h
        · intro heq
          have he_oh : e ∈ dirLine o h := hline_ou ▸ (line_comm u o ▸ (heq ▸ refl_right w e))
          exact hΔh (by
            rw [← hΔ.line_eq hoΔ heΔ hoe, (dirLine_isLine o h).line_eq (mem_dirLine o h) he_oh hoe]
            exact dirLine_mem o h)
        · rw [hline_ow, hline_ue]; exact dirLine_isParallel o e v
        · intro heq
          have he_ov : e ∈ dirLine o v := hline_ow ▸ (heq ▸ refl_right u e)
          exact hΔv (by
            rw [← hΔ.line_eq hoΔ heΔ hoe, (dirLine_isLine o v).line_eq (mem_dirLine o v) he_ov hoe]
            exact dirLine_mem o v)
      have hdiag_eq : B.diag hAP = Δ := by
        change line o (B.diunit hAP) = Δ
        rw [← he_diunit]
        exact hΔ.line_eq hoΔ heΔ hoe
      have hh_eq' : B.horizDir hAP = h := by
        have h1' : line B.o B.u ∈ (B.horizDir hAP).1 := by
          have := dirLine_mem B.o (B.horizDir hAP)
          rw [B.dirLine_horizDir hAP B.o] at this
          have heq : B.horizLine hAP B.o = line B.o B.u :=
            parallelThrough_eq_self hAP B.isLine_horizAxis (refl_left B.o B.u)
          rw [heq] at this
          exact this
        exact Boundary.eq_of_mem_mem h1' (hline_ou ▸ dirLine_mem o h)
      have hv_eq' : B.vertDir hAP = v := by
        have h1' : line B.o B.w ∈ (B.vertDir hAP).1 := B.vertAxis_mem_vertDir hAP
        exact Boundary.eq_of_mem_mem h1' (hline_ow ▸ dirLine_mem o v)
      -- Get IsAssocOp (B.toTernar hAP).plus from hAssoc via Thm 36.3.2
      let eUniv : LinerEquiv X (Set.univ : Set X) :=
        { toEquiv := (Equiv.Set.univ X).symm
          map_L_iff := Iff.rfl }
      let B_univ : AffineBase (Set.univ : Set X) :=
        ⟨⟨u, trivial⟩, ⟨o, trivial⟩, ⟨w, trivial⟩, by
          unfold IsTriangle
          have h1' : eUniv '' ({u, o, w} : Set X) =
              ({⟨u, trivial⟩, ⟨o, trivial⟩, ⟨w, trivial⟩} : Set (Set.univ : Set X)) := by
            ext ⟨z, _⟩; simp [eUniv]
          rw [← h1', eUniv.rank_image]; exact htri⟩
      have hAssocUniv := ((isAssociativePlus_iff_forall_ternar_isAssoc hAffSp).mp hAssoc)
        Set.univ hP B_univ
      have hB_eq : BasedAffinePlaneEquiv B B_univ :=
        { toLinerEquiv := eUniv, map_u := rfl, map_o := rfl, map_w := rfl }
      let eT := hB_eq.toTernarEquiv hAP (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)
      have hAssocB : IsAssocOp (B.toTernar hAP).plus := by
        intro x y z
        apply eT.injective
        have hmap : ∀ p q : B.diag hAP,
            eT ((B.toTernar hAP).plus p q) =
              (B_univ.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus
                (eT p) (eT q) := fun p q => by
          change eT ((B.toTernar hAP).T p (B.toTernar hAP).one q) = _
          exact (eT.map_T p (B.toTernar hAP).one q).trans
            (congrArg (fun u => (B_univ.toTernar _).T (eT p) u (eT q)) eT.map_one)
        rw [hmap, hmap, hmap, hmap, hAssocUniv]
      have hSubB := ((plus_isAssoc_tfae_symSharpUV hAP B).out 1 2).mp hAssocB
      subst hdiag_eq hh_eq' hv_eq'
      exact hSubB
  · have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    exact isDirTranslation_of_isTranslationLiner hAffSp (translationSpace_of_isThalesian hAffSp hTh)

end Liner
