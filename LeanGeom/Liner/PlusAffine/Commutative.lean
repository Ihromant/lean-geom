import LeanGeom.Liner.PlusAffine.Associative
import LeanGeom.Liner.Vectors

/-!
# Commutative-Plus Affine Spaces (Chapter 36, §36.4)

Formalizes Definition 36.4.1, Theorem 36.4.2, Lemma 36.4.3, Theorem 36.4.4
(Claims 36.4.5–36.4.8), and Corollary 36.4.9:
* `IsCommutativePlus X` (Def 36.4.1)
* `isCommutativePlus_iff_forall_ternar_isComm` (Thm 36.4.2)
* `isCommutativePlus_subparallel` (Lem 36.4.3)
* `isAssociativePlus_of_isCommutativePlus` (Thm 36.4.4)
* `isCommutativePlus_of_isThalesian` (Cor 36.4.9)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Definition 36.4.1: An affine liner `X` is *commutative-plus* if for every
`a, b, c, α, β, γ ∈ X`,
`((ab ∥ αc ∥ βγ ∦ αβ ∥ aγ ∥ bc) ∧ (aα ∥ bβ)) → bβ ∥ cγ`. -/
def IsCommutativePlus (X : Type u) [Liner X] : Prop :=
  ∀ (a b c α β γ : X),
    IsParallel (line a b) (line α c) →
    IsParallel (line α c) (line β γ) →
    ¬ IsParallel (line β γ) (line α β) →
    IsParallel (line α β) (line a γ) →
    IsParallel (line a γ) (line b c) →
    IsParallel (line a α) (line b β) →
    IsParallel (line b β) (line c γ)

/-! ### Helper lemmas -/

lemma IsCommutativePlus.subliner_of_isFlat (hComm : IsCommutativePlus X)
    {F : Set X} (hF : IsFlat F) : IsCommutativePlus F := by
  intro a b c α β γ h1 h2 h3 h4 h5 h6
  have hres := hComm a.1 b.1 c.1 α.1 β.1 γ.1
    ((isParallel_subliner_iff hF _ _ _ _).mp h1)
    ((isParallel_subliner_iff hF _ _ _ _).mp h2)
    (fun h => h3 ((isParallel_subliner_iff hF _ _ _ _).mpr h))
    ((isParallel_subliner_iff hF _ _ _ _).mp h4)
    ((isParallel_subliner_iff hF _ _ _ _).mp h5)
    ((isParallel_subliner_iff hF _ _ _ _).mp h6)
  exact (isParallel_subliner_iff hF _ _ _ _).mpr hres

private lemma eq_of_isParallel_singleton''' {a b c : X} (h3rk : IsKRanked X 3)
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

private lemma isParallel_of_isSubparallel_line''' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    {p q : P} (hpq : p ≠ q) {D : Set P} (hD : IsLine D)
    (hsub : IsSubparallel (line p q) D) : IsParallel (line p q) D := by
  have hL : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  have hrkL : rank (line p q) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hrkD : rank D = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hD |>.2
  exact ⟨hsub, (isSubparallel_comm_of_rank_eq hAP.isKRanked_three (by norm_num)
    (isFlat_line p q) (isFlat_of_isLine hD) (hrkL.trans hrkD.symm)
    (by rw [hrkD]; norm_num)).mp hsub⟩

private lemma line_pt_eq_vertLine''' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y₁ y₂ : B.diag hAP} (hy : y₁ ≠ y₂) :
    line ((B.coordChart hAP).symm (x, y₁)) ((B.coordChart hAP).symm (x, y₂)) =
      B.vertLine hAP x.1 := by
  have h1 := (B.fromCoord_spec hAP (x, y₁)).1
  have h2 := (B.fromCoord_spec hAP (x, y₂)).1
  have hne : (B.coordChart hAP).symm (x, y₁) ≠ (B.coordChart hAP).symm (x, y₂) := fun h =>
    hy (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2
  exact (B.vertLine_spec hAP x.1).1.line_eq h1 h2 hne

private lemma line_pt_eq_horizLine''' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x₁ x₂ y : B.diag hAP} (hx : x₁ ≠ x₂) :
    line ((B.coordChart hAP).symm (x₁, y)) ((B.coordChart hAP).symm (x₂, y)) =
      B.horizLine hAP y.1 := by
  have h1 := (B.fromCoord_spec hAP (x₁, y)).2
  have h2 := (B.fromCoord_spec hAP (x₂, y)).2
  have hne : (B.coordChart hAP).symm (x₁, y) ≠ (B.coordChart hAP).symm (x₂, y) := fun h =>
    hx (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
  exact (B.horizLine_spec hAP y.1).1.line_eq h1 h2 hne

private lemma isParallel_vertLine''' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.vertLine hAP p) (B.vertLine hAP q) :=
  hAP.isParallel_trans (B.vertLine_spec hAP p).1 B.isLine_vertAxis (B.vertLine_spec hAP q).1
    (B.vertLine_spec hAP p).2.2 (isParallel_symm (B.vertLine_spec hAP q).2.2)

private lemma isParallel_horizLine''' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.horizLine hAP p) (B.horizLine hAP q) :=
  hAP.isParallel_trans (B.horizLine_spec hAP p).1 B.isLine_horizAxis (B.horizLine_spec hAP q).1
    (B.horizLine_spec hAP p).2.2 (isParallel_symm (B.horizLine_spec hAP q).2.2)

private lemma pt_not_mem_diag_of_ne''' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y : B.diag hAP} (hxy : x ≠ y) :
    (B.coordChart hAP).symm (x, y) ∉ B.diag hAP := by
  intro hmem
  have h1 := B.coordChart_diag hAP ⟨(B.coordChart hAP).symm (x, y), hmem⟩
  rw [(B.coordChart hAP).apply_symm_apply] at h1
  exact hxy ((Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm)

private lemma isSubparallel_singleton_left (p : X) (S : Set X) :
    IsSubparallel (line p p) S := by
  rw [line_self]
  intro q hq r hr
  rw [Set.mem_singleton_iff] at hq hr
  subst hq hr
  exact subset_flatHull _ (Set.mem_insert _ _)

/-! ### Theorem 36.4.2 -/

/-- Theorem 36.4.2: An affine space `X` is commutative-plus if and only if for every plane `P`
and affine base `B` in `P`, the plus loop of `B.toTernar` is commutative. -/
theorem isCommutativePlus_iff_forall_ternar_isComm (hAffSp : IsAffineSpace X) :
    IsCommutativePlus X ↔
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsCommOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus := by
  constructor
  · intro hComm P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hCommP : IsCommutativePlus P := hComm.subliner_of_isFlat hP.1
    refine ((plus_isComm_tfae hAP B).out 1 2).mpr ?_
    have himp : ∀ x y z : B.diag hAP,
        IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (y, z))) (B.diag hAP) →
        IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, y))
          ((B.coordChart hAP).symm (x, z))) (B.diag hAP) := by
      intro x y z hsub
      let o := B.oDiag hAP
      let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
      have hpt_diag : ∀ w : B.diag hAP, pt (w, w) = w.1 := fun w =>
        (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP w).symm
      by_cases hyo : y = o
      · subst hyo
        have hxz : x = z := by
          by_contra hne
          have hpar := isParallel_of_isSubparallel_line''' hAP
            (fun h => hne (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2)
            (B.isLine_diag hAP) hsub
          rw [line_pt_eq_vertLine''' hAP B hne] at hpar
          exact B.not_isParallel_diag_vertLine hAP o.1 (isParallel_symm hpar)
        subst hxz
        exact isSubparallel_of_subset (isFlat_of_isLine (B.isLine_diag hAP)
          (pt (o, o)) (by rw [hpt_diag]; exact o.2)
          (pt (x, x)) (by rw [hpt_diag]; exact x.2))
      by_cases hxz : x = z
      · subst hxz
        exfalso
        have hpar := isParallel_of_isSubparallel_line''' hAP
          (fun h => hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm)
          (B.isLine_diag hAP) hsub
        rw [line_pt_eq_horizLine''' hAP B (Ne.symm hyo)] at hpar
        exact B.not_isParallel_diag_horizLine hAP x.1 (isParallel_symm hpar)
      by_cases hxo : x = o
      · subst hxo
        have hyz : y = z := by
          have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
          have hmem : pt (y, z) ∈ B.diag hAP :=
            (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
              ⟨pt (o, o), refl_left _ _, h0⟩).mp hsub (refl_right _ _)
          by_contra hne; exact pt_not_mem_diag_of_ne''' hAP B hne hmem
        subst hyz
        exact isSubparallel_singleton_left _ _
      by_cases hyz : y = z
      · subst hyz
        exfalso
        have h0 : pt (y, y) ∈ B.diag hAP := by rw [hpt_diag]; exact y.2
        have hmem : pt (o, x) ∈ B.diag hAP :=
          (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
            ⟨pt (y, y), refl_right _ _, h0⟩).mp hsub (refl_left _ _)
        exact pt_not_mem_diag_of_ne''' hAP B (Ne.symm hxo) hmem
      by_cases hxy : x = y
      · subst hxy; exact hsub
      have hab : line (pt (o, x)) (pt (x, x)) = B.horizLine hAP x.1 :=
        line_pt_eq_horizLine''' hAP B (Ne.symm hxo)
      have hαc : line (pt (y, z)) (pt (x, z)) = B.horizLine hAP z.1 :=
        line_pt_eq_horizLine''' hAP B (Ne.symm hxy)
      have hβγ : line (pt (y, y)) (pt (o, y)) = B.horizLine hAP y.1 :=
        line_pt_eq_horizLine''' hAP B hyo
      have hαβ : line (pt (y, z)) (pt (y, y)) = B.vertLine hAP y.1 :=
        line_pt_eq_vertLine''' hAP B (Ne.symm hyz)
      have haγ : line (pt (o, x)) (pt (o, y)) = B.vertLine hAP o.1 :=
        line_pt_eq_vertLine''' hAP B hxy
      have hbc : line (pt (x, x)) (pt (x, z)) = B.vertLine hAP x.1 :=
        line_pt_eq_vertLine''' hAP B hxz
      have hbβ : line (pt (x, x)) (pt (y, y)) = B.diag hAP := by
        rw [hpt_diag x, hpt_diag y]
        exact (B.isLine_diag hAP).line_eq x.2 y.2 (Subtype.coe_ne_coe.mpr hxy)
      have haα_ne : pt (o, x) ≠ pt (y, z) := fun h =>
        hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
      have haα_par : IsParallel (line (pt (o, x)) (pt (y, z))) (line (pt (x, x)) (pt (y, y))) := by
        rw [hbβ]
        exact isParallel_of_isSubparallel_line''' hAP haα_ne (B.isLine_diag hAP) hsub
      have hres := hCommP (pt (o, x)) (pt (x, x)) (pt (x, z))
        (pt (y, z)) (pt (y, y)) (pt (o, y))
        (by rw [hab, hαc]; exact isParallel_horizLine''' hAP B x.1 z.1)
        (by rw [hαc, hβγ]; exact isParallel_horizLine''' hAP B z.1 y.1)
        (by rw [hβγ, hαβ]; exact fun hp =>
          B.not_isParallel_vertLine_horizLine hAP y.1 y.1 (isParallel_symm hp))
        (by rw [hαβ, haγ]; exact isParallel_vertLine''' hAP B y.1 o.1)
        (by rw [haγ, hbc]; exact isParallel_vertLine''' hAP B o.1 x.1)
        haα_par
      rw [hbβ, line_comm] at hres
      exact hres.2
    intro x y z
    exact ⟨himp x y z, himp y x z⟩
  · intro hall a b c α β γ h1 h2 h3 h4 h5 h6
    have hPA := hAffSp.isProaffine
    have hReg := hAffSp.isRegular
    have h3rk := hAffSp.isKRanked_three
    by_cases hab : a = b
    · subst hab
      have hαc : α = c := eq_of_isParallel_singleton''' h3rk h1
      have hβγ : β = γ := eq_of_isParallel_singleton''' h3rk
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a a) (isFlat_line α c) (isFlat_line β γ) h1 h2)
      subst hαc hβγ
      exact isParallel_symm h4
    by_cases hαβ : α = β
    · subst hαβ
      have haγ : a = γ := eq_of_isParallel_singleton''' h3rk h4
      have hbc : b = c := eq_of_isParallel_singleton''' h3rk
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line α α) (isFlat_line a γ) (isFlat_line b c) h4 h5)
      subst haγ hbc
      rw [line_comm b α, line_comm b a]
      exact isParallel_symm h1
    have hαc_ne : α ≠ c := fun h =>
      hab (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h1))
    have hβγ_ne : β ≠ γ := fun h =>
      hαc_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h2))
    have haγ_ne : a ≠ γ := fun h =>
      hαβ (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h4))
    have hbc_ne : b ≠ c := fun h =>
      haγ_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h5))
    have hnot_ab_aγ : ¬ IsParallel (line a b) (line a γ) := by
      intro hp; apply h3
      have hβγ_ab := isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line α c) (isFlat_line β γ) h1 h2)
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line β γ) (isFlat_line a γ) (isFlat_line α β)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line β γ) (isFlat_line a b) (isFlat_line a γ) hβγ_ab hp)
        (isParallel_symm h4)
    have haα_ne : a ≠ α := by
      intro h; subst h
      have hbβ : b = β := eq_of_isParallel_singleton''' h3rk h6
      subst hbβ
      exact hnot_ab_aγ h4
    have hbβ_ne : b ≠ β := fun h =>
      haα_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h6))
    have hnot_aα_ab : ¬ IsParallel (line a α) (line a b) := by
      intro hp
      have haα_eq : line a α = line a b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a α) (isFlat_line a b)
          ⟨a, refl_left _ _, refl_left _ _⟩).mp hp
      have hbβ_eq : line b β = line a b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b β) (isFlat_line a b)
          ⟨b, refl_left _ _, refl_right _ _⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line b β) (isFlat_line a α) (isFlat_line a b) (isParallel_symm h6) hp)
      have hαβ_eq : line α β = line a b :=
        line_eq_of_mem (haα_eq ▸ refl_right a α) (hbβ_eq ▸ refl_right b β) hαβ
      exact hnot_ab_aγ (hαβ_eq ▸ h4)
    have hnot_aα_aγ : ¬ IsParallel (line a α) (line a γ) := by
      intro hp
      have haα_eq : line a α = line a γ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a α) (isFlat_line a γ)
          ⟨a, refl_left _ _, refl_left _ _⟩).mp hp
      have hαβ_eq : line α β = line a γ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line α β) (isFlat_line a γ)
          ⟨α, refl_left _ _, haα_eq ▸ refl_right a α⟩).mp h4
      have hbβ_eq : line b β = line a γ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b β) (isFlat_line a γ)
          ⟨β, refl_right _ _, hαβ_eq ▸ refl_right α β⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line b β) (isFlat_line a α) (isFlat_line a γ) (isParallel_symm h6) hp)
      have hab_eq : line a b = line a γ :=
        line_eq_of_mem (refl_left a γ) (hbβ_eq ▸ refl_left b β) hab
      exact hnot_ab_aγ (hab_eq ▸ isParallel_refl _)
    have hb_not_aγ : b ∉ line a γ := fun hb =>
      hnot_ab_aγ (line_eq_of_mem (refl_left a γ) hb hab ▸ isParallel_refl _)
    have htri : IsTriangle b a γ := by
      have hPl := isPlane_flatHull_insert ⟨a, γ, haγ_ne, rfl⟩ hb_not_aγ
      have hset : flatHull ({b, a, γ} : Set X) = flatHull (insert b (line a γ)) := by
        rw [← flatHull_pair a γ, flatHull_insert_flatHull]
      unfold IsTriangle; rw [← rank_flatHull, hset]; exact hPl.2
    let P : Set X := flatHull ({b, a, γ} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hbP : b ∈ P := subset_flatHull _ (by simp)
    have haP : a ∈ P := subset_flatHull _ (by simp)
    have hγP : γ ∈ P := subset_flatHull _ (by simp)
    have hcP : c ∈ P := by
      have hsub : line b c ⊆ flatHull (insert b (line a γ)) :=
        (isParallel_symm h5).1 b (refl_left _ _)
      exact flatHull_minimal hP.1 (Set.insert_subset hbP (hP.1 a haP γ hγP)) (hsub (refl_right _ _))
    have hαP : α ∈ P := by
      have hsub : line α c ⊆ flatHull (insert c (line a b)) :=
        (isParallel_symm h1).1 c (refl_right _ _)
      exact flatHull_minimal hP.1 (Set.insert_subset hcP (hP.1 a haP b hbP)) (hsub (refl_left _ _))
    have hβP : β ∈ P := by
      have hsub : line α β ⊆ flatHull (insert α (line a γ)) := h4.1 α (refl_left _ _)
      exact flatHull_minimal hP.1 (Set.insert_subset hαP (hP.1 a haP γ hγP)) (hsub (refl_right _ _))
    -- In plane P, intersect line b β with line a γ to get origin o
    have hnot_bβ_aγ : ¬ IsParallel (line (⟨b, hbP⟩ : P) ⟨β, hβP⟩) (line ⟨a, haP⟩ ⟨γ, hγP⟩) := by
      intro hp
      have hpX := (isParallel_subliner_iff hP.1 _ _ _ _).mp hp
      exact hnot_aα_aγ (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a α) (isFlat_line b β) (isFlat_line a γ) h6 hpX)
    obtain ⟨o, ⟨ho_bβ, ho_aγ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      ⟨⟨b, hbP⟩, ⟨β, hβP⟩, Subtype.coe_ne_coe.mp hbβ_ne, rfl⟩
      ⟨⟨a, haP⟩, ⟨γ, hγP⟩, Subtype.coe_ne_coe.mp haγ_ne, rfl⟩ hnot_bβ_aγ
    have ho_ne_a : o ≠ ⟨a, haP⟩ := by
      intro h; subst h
      have ha_bβ : a ∈ line b β := ho_bβ
      have heq : line a b = line b β := line_eq_of_mem ha_bβ (refl_left b β) hab
      exact hnot_aα_ab (heq ▸ h6)
    have ho_ne_b : o ≠ ⟨b, hbP⟩ := by
      intro h; subst h; exact hb_not_aγ ho_aγ
    let L_o := parallelThrough hAP ⟨⟨a, haP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp hab, rfl⟩ o
    have hLo_spec := parallelThrough_spec hAP
      ⟨⟨a, haP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp hab, rfl⟩ o
    have hnot_Lo_bc : ¬ IsParallel L_o (line (⟨b, hbP⟩ : P) ⟨c, hcP⟩) := by
      intro hp
      have h1' := hAP.isParallel_trans ⟨⟨a, haP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp hab, rfl⟩
        hLo_spec.1 ⟨⟨b, hbP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hbc_ne, rfl⟩
        (isParallel_symm hLo_spec.2.2) hp
      have h1X := (isParallel_subliner_iff hP.1 _ _ _ _).mp h1'
      exact hnot_ab_aγ (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line b c) (isFlat_line a γ) h1X (isParallel_symm h5))
    obtain ⟨u, ⟨hu_Lo, hu_bc⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      hLo_spec.1 ⟨⟨b, hbP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hbc_ne, rfl⟩ hnot_Lo_bc
    have hu_ne_o : u ≠ o := by
      intro h; subst h
      have ho_bc : u.1 ∈ line b c := hu_bc
      have heq : line a γ = line b c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a γ) (isFlat_line b c)
          ⟨u.1, ho_aγ, ho_bc⟩).mp h5
      exact hb_not_aγ (heq ▸ refl_left b c)
    have hu_ne_b : u ≠ ⟨b, hbP⟩ := by
      intro h; subst h
      have hLo_eq : L_o = line (⟨a, haP⟩ : P) ⟨b, hbP⟩ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLo_spec.1)
          (isFlat_line _ _) ⟨⟨b, hbP⟩, hu_Lo, refl_right _ _⟩).mp hLo_spec.2.2
      have ho_ab : o.1 ∈ line a b := by
        have ho_abP : o ∈ line (⟨a, haP⟩ : P) ⟨b, hbP⟩ := hLo_eq ▸ hLo_spec.2.1
        exact ho_abP
      have heq : line o.1 a = line a b :=
        line_eq_of_mem ho_ab (refl_left a b) (Subtype.coe_ne_coe.mpr ho_ne_a)
      have heq2 : line o.1 a = line a γ :=
        line_eq_of_mem ho_aγ (refl_left a γ) (Subtype.coe_ne_coe.mpr ho_ne_a)
      exact hnot_ab_aγ (heq.symm.trans heq2 ▸ isParallel_refl _)
    have hline_oa : line o ⟨a, haP⟩ = line ⟨a, haP⟩ ⟨γ, hγP⟩ :=
      line_eq_of_mem ho_aγ (refl_left _ _) ho_ne_a
    have hline_uo : line u o = L_o := hLo_spec.1.line_eq hu_Lo hLo_spec.2.1 hu_ne_o
    have hline_ub : line u ⟨b, hbP⟩ = line ⟨b, hbP⟩ ⟨c, hcP⟩ :=
      line_eq_of_mem hu_bc (refl_left _ _) hu_ne_b
    have htriP : IsTriangle u o ⟨a, haP⟩ := by
      have hu_not_oa : u ∉ line o ⟨a, haP⟩ := by
        rw [hline_oa]; intro hu_aγ
        have heq : line a γ = line b c :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a γ) (isFlat_line b c)
            ⟨u.1, hu_aγ, hu_bc⟩).mp h5
        exact hb_not_aγ (heq ▸ refl_left b c)
      have hPl := isPlane_flatHull_insert ⟨o, ⟨a, haP⟩, ho_ne_a, rfl⟩ hu_not_oa
      have hset : flatHull ({u, o, ⟨a, haP⟩} : Set P) = flatHull (insert u (line o ⟨a, haP⟩)) := by
        rw [← flatHull_pair o ⟨a, haP⟩, flatHull_insert_flatHull]
      unfold IsTriangle; rw [← rank_flatHull, hset]; exact hPl.2
    let B : AffineBase P := ⟨u, o, ⟨a, haP⟩, htriP⟩
    have hb_diunit : (⟨b, hbP⟩ : P) = B.diunit hAP := by
      refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hline_uo]; exact hLo_spec.2.2
      · intro heq
        have ho_ab : o ∈ line (⟨a, haP⟩ : P) ⟨b, hbP⟩ := heq ▸ refl_right u o
        exact hnot_ab_aγ (by
          have h1' : line o.1 a = line a b :=
            line_eq_of_mem ho_ab (refl_left a b) (Subtype.coe_ne_coe.mpr ho_ne_a)
          have h2' : line o.1 a = line a γ :=
            line_eq_of_mem ho_aγ (refl_left a γ) (Subtype.coe_ne_coe.mpr ho_ne_a)
          rw [← h1', h2']; exact isParallel_refl _)
      · rw [hline_oa, hline_ub]
        exact (isParallel_subliner_iff hP.1 _ _ _ _).mpr h5
      · intro heq
        have hb_aγ : (⟨b, hbP⟩ : P) ∈ line (⟨a, haP⟩ : P) ⟨γ, hγP⟩ :=
          hline_oa ▸ (heq ▸ refl_right u ⟨b, hbP⟩)
        exact hb_not_aγ hb_aγ
    have hdiag_eq : B.diag hAP = line (⟨b, hbP⟩ : P) ⟨β, hβP⟩ := by
      change line o (B.diunit hAP) = _
      rw [← hb_diunit]
      exact line_eq_of_mem ho_bβ (refl_left _ _) ho_ne_b
    have hH_par_ab : IsParallel (line B.o B.u) (line (⟨a, haP⟩ : P) ⟨b, hbP⟩) := by
      rw [line_comm B.o B.u, hline_uo]; exact hLo_spec.2.2
    have hV_eq_aγ : line B.o B.w = line (⟨a, haP⟩ : P) ⟨γ, hγP⟩ := hline_oa
    have hβ_diag : (⟨β, hβP⟩ : P) ∈ B.diag hAP := hdiag_eq.symm ▸ refl_right _ _
    let xD := B.eDiag hAP
    let yD : B.diag hAP := ⟨⟨β, hβP⟩, hβ_diag⟩
    let zD := B.coordY hAP ⟨α, hαP⟩
    have ha_coord : (⟨a, haP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, xD) :=
      ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm).symm
    have hα_coord : (⟨α, hαP⟩ : P) = (B.coordChart hAP).symm (yD, zD) := by
      apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
      · change (B.coordX hAP ⟨α, hαP⟩).1.1 = β
        have h1' : B.coordX hAP ⟨α, hαP⟩ = yD := by
          rw [B.coordX_eq_iff]
          have hpar : IsParallel (line (⟨α, hαP⟩ : P) ⟨β, hβP⟩) (line B.o B.w) := by
            rw [hV_eq_aγ]; exact (isParallel_subliner_iff hP.1 _ _ _ _).mpr h4
          have hvl : line (⟨α, hαP⟩ : P) ⟨β, hβP⟩ = B.vertLine hAP ⟨α, hαP⟩ :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨_, _, Subtype.coe_ne_coe.mp hαβ, rfl⟩ (refl_left _ _) hpar
          rw [← hvl]; exact refl_right _ _
        exact congrArg (fun w : B.diag hAP => w.1.1) h1'
      · rfl
    have hγ_coord : (⟨γ, hγP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, yD) := by
      apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
      · change (B.coordX hAP ⟨γ, hγP⟩).1.1 = o.1
        have h1' : B.coordX hAP ⟨γ, hγP⟩ = B.oDiag hAP := by
          rw [B.coordX_eq_iff]
          have hvl : line B.o B.w = B.vertLine hAP ⟨γ, hγP⟩ :=
            parallelThrough_unique hAP B.isLine_vertAxis B.isLine_vertAxis
              (hV_eq_aγ.symm ▸ refl_right _ _) (isParallel_refl _)
          rw [← hvl]; exact refl_left _ _
        exact congrArg (fun w : B.diag hAP => w.1.1) h1'
      · change (B.coordY hAP ⟨γ, hγP⟩).1.1 = β
        have h2' : B.coordY hAP ⟨γ, hγP⟩ = yD := by
          rw [B.coordY_eq_iff]
          have hpar : IsParallel (line (⟨β, hβP⟩ : P) ⟨γ, hγP⟩) (line B.o B.u) :=
            hAP.isParallel_trans ⟨_, _, Subtype.coe_ne_coe.mp hβγ_ne, rfl⟩
              ⟨⟨a, haP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp hab, rfl⟩ B.isLine_horizAxis
              ((isParallel_subliner_iff hP.1 _ _ _ _).mpr
                (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                  (isFlat_line a b) (isFlat_line α c) (isFlat_line β γ) h1 h2)))
              (isParallel_symm hH_par_ab)
          have hhl : line (⟨β, hβP⟩ : P) ⟨γ, hγP⟩ = B.horizLine hAP ⟨γ, hγP⟩ :=
            parallelThrough_unique hAP B.isLine_horizAxis
              ⟨_, _, Subtype.coe_ne_coe.mp hβγ_ne, rfl⟩ (refl_right _ _) hpar
          rw [← hhl]; exact refl_left _ _
        exact congrArg (fun w : B.diag hAP => w.1.1) h2'
    have hc_coord : (⟨c, hcP⟩ : P) = (B.coordChart hAP).symm (xD, zD) := by
      apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
      · change (B.coordX hAP ⟨c, hcP⟩).1.1 = (B.diunit hAP).1
        have h1' : B.coordX hAP ⟨c, hcP⟩ = xD := by
          rw [B.coordX_eq_iff]
          have hpar : IsParallel (line (⟨b, hbP⟩ : P) ⟨c, hcP⟩) (line B.o B.w) := by
            rw [hV_eq_aγ]; exact (isParallel_subliner_iff hP.1 _ _ _ _).mpr (isParallel_symm h5)
          have hvl : line (⟨b, hbP⟩ : P) ⟨c, hcP⟩ = B.vertLine hAP ⟨c, hcP⟩ :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨_, _, Subtype.coe_ne_coe.mp hbc_ne, rfl⟩ (refl_right _ _) hpar
          rw [← hvl]; change B.diunit hAP ∈ _; rw [← hb_diunit]; exact refl_left _ _
        exact congrArg (fun w : B.diag hAP => w.1.1) h1'
      · change (B.coordY hAP ⟨c, hcP⟩).1.1 = zD.1.1
        have h2' : B.coordY hAP ⟨c, hcP⟩ = zD := by
          have hpar : IsParallel (line (⟨α, hαP⟩ : P) ⟨c, hcP⟩) (line B.o B.u) :=
            hAP.isParallel_trans ⟨_, _, Subtype.coe_ne_coe.mp hαc_ne, rfl⟩
              ⟨⟨a, haP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp hab, rfl⟩ B.isLine_horizAxis
              ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (isParallel_symm h1))
              (isParallel_symm hH_par_ab)
          have hhl : line (⟨α, hαP⟩ : P) ⟨c, hcP⟩ = B.horizLine hAP ⟨α, hαP⟩ :=
            parallelThrough_unique hAP B.isLine_horizAxis
              ⟨_, _, Subtype.coe_ne_coe.mp hαc_ne, rfl⟩ (refl_left _ _) hpar
          have hhl2 := B.horizLine_eq_of_mem hAP (by rw [← hhl]; exact refl_right _ _)
          rw [B.coordY_eq_iff, hhl2]; exact B.coordY_mem_horizLine hAP ⟨α, hαP⟩
        exact congrArg (fun w : B.diag hAP => w.1.1) h2'
    have hprem : IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, xD))
        ((B.coordChart hAP).symm (yD, zD))) (B.diag hAP) := by
      rw [← ha_coord, ← hα_coord, hdiag_eq]
      exact ((isParallel_subliner_iff hP.1 _ _ _ _).mpr h6).1
    have hCommProp : ∀ x y z : B.diag hAP,
        IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (y, z))) (B.diag hAP) ↔
        IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, y))
          ((B.coordChart hAP).symm (x, z))) (B.diag hAP) :=
      ((plus_isComm_tfae hAP B).out 1 2).mp (hall P hP B)
    have hconc : IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, yD))
        ((B.coordChart hAP).symm (xD, zD))) (B.diag hAP) :=
      (hCommProp xD yD zD).mp hprem
    rw [← hγ_coord, ← hc_coord, hdiag_eq, line_comm] at hconc
    have hcγ_ne : (⟨c, hcP⟩ : P) ≠ ⟨γ, hγP⟩ := by
      intro h
      rw [hc_coord, hγ_coord] at h
      exact (B.oDiag_ne_eDiag hAP).symm (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
    have hparP := isParallel_of_isSubparallel_line''' hAP hcγ_ne
      ⟨⟨b, hbP⟩, ⟨β, hβP⟩, Subtype.coe_ne_coe.mp hbβ_ne, rfl⟩ hconc
    exact isParallel_symm ((isParallel_subliner_iff hP.1 _ _ _ _).mp hparP)

/-! ### Lemma 36.4.3 -/

/-- Lemma 36.4.3: Subparallelity variant of the commutative-plus condition. -/
lemma isCommutativePlus_subparallel (hAffSp : IsAffineSpace X) (hComm : IsCommutativePlus X)
    {a b c α β γ : X}
    (h1 : IsParallel (line a b) (line α c))
    (h2 : IsParallel (line α c) (line β γ))
    (h3 : ¬ IsParallel (line β γ) (line α β))
    (h4 : IsParallel (line α β) (line a γ))
    (h5 : IsParallel (line a γ) (line b c))
    (hsub : IsSubparallel (line a α) (line b β) ∨ IsSubparallel (line b β) (line a α)) :
    IsSubparallel (line c γ) (line a α) ∨ IsSubparallel (line c γ) (line b β) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  by_cases hab : a = b
  · subst hab
    have hαc : α = c := eq_of_isParallel_singleton''' h3rk h1
    have hβγ : β = γ := eq_of_isParallel_singleton''' h3rk
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a a) (isFlat_line α c) (isFlat_line β γ) h1 h2)
    subst hαc hβγ
    exact Or.inr h4.1
  by_cases hαβ : α = β
  · subst hαβ
    have haγ : a = γ := eq_of_isParallel_singleton''' h3rk h4
    have hbc : b = c := eq_of_isParallel_singleton''' h3rk
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line α α) (isFlat_line a γ) (isFlat_line b c) h4 h5)
    subst haγ hbc
    exact Or.inr (by rw [line_comm b a, line_comm b α]; exact h1.1)
  have hnot_ab_aγ : ¬ IsParallel (line a b) (line a γ) := by
    intro hp; apply h3
    have hβγ_ab := isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a b) (isFlat_line α c) (isFlat_line β γ) h1 h2)
    exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line β γ) (isFlat_line a γ) (isFlat_line α β)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line β γ) (isFlat_line a b) (isFlat_line a γ) hβγ_ab hp)
      (isParallel_symm h4)
  by_cases haα : a = α
  · subst haα
    have hab_eq : line a b = line a c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a c)
        ⟨a, refl_left _ _, refl_left _ _⟩).mp h1
    have hbc : b = c := by
      by_contra hne
      have heq : line b c = line a b :=
        line_eq_of_mem (refl_right a b) (hab_eq ▸ refl_right a c) hne
      exact hnot_ab_aγ (heq ▸ isParallel_symm h5)
    have haγ_eq : line a γ = line a β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a γ) (isFlat_line a β)
        ⟨a, refl_left _ _, refl_left _ _⟩).mp (isParallel_symm h4)
    have hβγ : β = γ := by
      by_contra hne
      have heq : line β γ = line a γ :=
        line_eq_of_mem (haγ_eq ▸ refl_right a β) (refl_right a γ) hne
      exact h3 (heq ▸ isParallel_symm h4)
    subst hbc hβγ
    exact Or.inr (isParallel_refl _).1
  by_cases hbβ : b = β
  · subst hbβ
    have hbc_eq : line b c = line b α :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b α)
        ⟨b, refl_left _ _, refl_left _ _⟩).mp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line b c) (isFlat_line a γ) (isFlat_line b α)
          (isParallel_symm h5) (by rw [line_comm b α]; exact isParallel_symm h4))
    have hcα : c = α := by
      by_contra hne
      have heq : line α c = line b c :=
        line_eq_of_mem (hbc_eq ▸ refl_right b α) (refl_right b c) (Ne.symm hne)
      exact hnot_ab_aγ (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line b c) (isFlat_line a γ) (heq ▸ h1) (isParallel_symm h5))
    have hab_eq : line a b = line b γ :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line b γ)
        ⟨b, refl_right _ _, refl_left _ _⟩).mp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line α c) (isFlat_line b γ) h1 h2)
    have haγ : a = γ := by
      by_contra hne
      have heq : line a γ = line a b :=
        line_eq_of_mem (refl_left a b) (hab_eq ▸ refl_right b γ) hne
      exact hnot_ab_aγ (heq ▸ isParallel_refl _)
    subst hcα haγ
    exact Or.inl (by rw [line_comm c a]; exact (isParallel_refl _).1)
  have hpar : IsParallel (line a α) (line b β) := by
    have hrk1 : rank (line a α) = 2 :=
      (isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, α, haα, rfl⟩ |>.2
    have hrk2 : rank (line b β) = 2 :=
      (isLine_iff_isFlat_and_rank_eq_two _).mp ⟨b, β, hbβ, rfl⟩ |>.2
    rcases hsub with h | h
    · exact ⟨h, (isSubparallel_comm_of_rank_eq h3rk (by norm_num)
        (isFlat_line a α) (isFlat_line b β) (hrk1.trans hrk2.symm)
        (by rw [hrk2]; norm_num)).mp h⟩
    · exact ⟨(isSubparallel_comm_of_rank_eq h3rk (by norm_num)
        (isFlat_line b β) (isFlat_line a α) (hrk2.trans hrk1.symm)
        (by rw [hrk1]; norm_num)).mp h, h⟩
  exact Or.inr (isParallel_symm (hComm a b c α β γ h1 h2 h3 h4 h5 hpar)).1

/-! ### Theorem 36.4.4 (Plus counterpart of Hessenberg's Theorem) -/

/-- Claim 36.4.5: Case `γ = a` and `c = α` in Theorem 36.4.4. -/
private lemma associativePlus_claim_36_4_5 (hAffSp : IsAffineSpace X)
    {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (hγa : γ = a) (hcα : c = α) :
    IsParallel (line d δ) (line a α) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  subst hγa hcα
  have hab_γδ : line γ b = line γ δ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line γ b) (isFlat_line γ δ)
      ⟨γ, refl_left _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line γ b) (isFlat_line c β) (isFlat_line γ δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ b) (isFlat_line c d) (isFlat_line c β) h1 h2) h3)
  have had_βγ : line γ d = line β γ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line γ d) (isFlat_line β γ)
      ⟨γ, refl_left _ _, refl_right _ _⟩).mp h6
  have hcd_αβ : line c d = line c β :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c β)
      ⟨c, refl_left _ _, refl_left _ _⟩).mp h2
  have hbc_αδ : line b c = line c δ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line c δ)
      ⟨c, refl_right _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line b c) (isFlat_line β γ) (isFlat_line c δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line b c) (isFlat_line γ d) (isFlat_line β γ) h5 h6) h7)
  have hδb : δ = b := by
    by_contra hne
    have hl1 : line δ b = line γ δ :=
      line_eq_of_mem (refl_right γ δ) (hab_γδ ▸ refl_right γ b) hne
    have hl2 : line δ b = line b c :=
      line_eq_of_mem (hbc_αδ ▸ refl_right c δ) (refl_left b c) hne
    exact h4 (hl1.symm.trans hl2 ▸ isParallel_refl _)
  have hdβ : d = β := by
    by_contra hne
    have hl1 : line d β = line γ d :=
      line_eq_of_mem (refl_right γ d) (had_βγ ▸ refl_left β γ) hne
    have hl2 : line d β = line c d :=
      line_eq_of_mem (refl_right c d) (hcd_αβ ▸ refl_right c β) hne
    exact h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line γ δ) (isFlat_line c d) (isFlat_line b c)
      (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line c d) (isFlat_line c β) (isFlat_line γ δ) h2 h3))
      (hl2.symm.trans hl1 ▸ isParallel_symm h5))
  subst hδb hdβ
  rw [line_comm d δ]
  exact isParallel_symm h8

/-- Claim 36.4.6: Case `c = α` and `a ≠ γ` in Theorem 36.4.4. -/
private lemma associativePlus_claim_36_4_6 (hAffSp : IsAffineSpace X)
    (hComm : IsCommutativePlus X) {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (hndeg1 : ¬ IsSubparallel (line a b) (line a α))
    (hndeg3 : ¬ IsSubparallel (line a d) (line a α))
    (hcα : c = α) (haγ : a ≠ γ) :
    IsParallel (line d δ) (line a α) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  subst hcα
  have haα_cγ : line a c = line c γ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line c γ)
      ⟨c, refl_right _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a c) (isFlat_line b β) (isFlat_line c γ) h8 h9)
  have hγa_eq : line γ a = line a c :=
    line_eq_of_mem (haα_cγ ▸ refl_right c γ) (refl_left a c) haγ.symm
  have hcd_cβ : line c d = line c β :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line c β)
      ⟨c, refl_left _ _, refl_left _ _⟩).mp h2
  have hbc_cδ : line b c = line c δ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line c δ)
      ⟨c, refl_right _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line b c) (isFlat_line β γ) (isFlat_line c δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line b c) (isFlat_line a d) (isFlat_line β γ) h5 h6) h7)
  have hβd_ne : β ≠ d := by
    intro h; subst h
    have haγ_eq : line a γ = line a β :=
      line_eq_of_mem (refl_left a β)
        ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a β) (isFlat_line β γ)
          ⟨β, refl_right _ _, refl_left _ _⟩).mp h6 ▸ refl_right β γ) haγ
    exact hndeg3 (by rw [← haγ_eq, line_comm a γ, hγa_eq]; exact (isParallel_refl _).1)
  have hbδ_ne : b ≠ δ := by
    intro h; subst h
    have haγ_eq : line a γ = line a b :=
      line_eq_of_mem (refl_left a b)
        ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line γ b)
          ⟨b, refl_right _ _, refl_right _ _⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line c β) (isFlat_line γ b)
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line c d) (isFlat_line c β) h1 h2) h3)
          ▸ refl_left γ b) haγ
    exact hndeg1 (by rw [← haγ_eq, line_comm a γ, hγa_eq]; exact (isParallel_refl _).1)
  have hβd_eq : line β d = line c d :=
    line_eq_of_mem (hcd_cβ ▸ refl_right c β) (refl_right c d) hβd_ne
  have hbδ_eq : line b δ = line b c :=
    line_eq_of_mem (refl_left b c) (hbc_cδ ▸ refl_right c δ) hbδ_ne
  have hres := hComm γ β d a b δ
    (by rw [line_comm γ β]; exact isParallel_symm h6)
    (by rw [hbδ_eq]; exact isParallel_symm h5)
    (by rw [hbδ_eq]; intro hp; apply h4
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ δ) (isFlat_line a b) (isFlat_line b c)
          (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line c β) (isFlat_line γ δ)
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line c d) (isFlat_line c β) h1 h2) h3))
          (isParallel_symm hp))
    (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a b) (isFlat_line c β) (isFlat_line γ δ)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c d) (isFlat_line c β) h1 h2) h3)
    (by rw [hβd_eq]; exact isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line c d) (isFlat_line c β) (isFlat_line γ δ) h2 h3))
    (by rw [hγa_eq, line_comm β b]; exact h8)
  rw [line_comm β b] at hres
  exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
    (isFlat_line d δ) (isFlat_line b β) (isFlat_line a c)
    (isParallel_symm hres) (isParallel_symm h8)

/-- Claim 36.4.7: Case `a = γ` and `c ≠ α` in Theorem 36.4.4. -/
private lemma associativePlus_claim_36_4_7 (hAffSp : IsAffineSpace X)
    (hComm : IsCommutativePlus X) {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (hndeg1 : ¬ IsSubparallel (line a b) (line a α))
    (hndeg3 : ¬ IsSubparallel (line a d) (line a α))
    (haγ : a = γ) (hcα : c ≠ α) :
    IsParallel (line d δ) (line a α) := by
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  subst haγ
  have haα_ca : line a α = line c a :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a α) (isFlat_line c a)
      ⟨a, refl_left _ _, refl_right _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a α) (isFlat_line b β) (isFlat_line c a) h8 h9)
  have hcα_eq : line c α = line a α :=
    line_eq_of_mem (haα_ca ▸ refl_left c a) (refl_right a α) hcα
  have hab_aδ : line a b = line a δ :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a δ)
      ⟨a, refl_left _ _, refl_left _ _⟩).mp
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line α β) (isFlat_line a δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3)
  have had_βa : line a d = line β a :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a d) (isFlat_line β a)
      ⟨a, refl_left _ _, refl_right _ _⟩).mp h6
  have hbδ_ne : b ≠ δ := by
    intro h; subst h
    have hcα_eq2 : line c α = line b c :=
      line_eq_of_mem (refl_right b c)
        ((isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line α b)
          ⟨b, refl_left _ _, refl_right _ _⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line b c) (isFlat_line β a) (isFlat_line α b)
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line b c) (isFlat_line a d) (isFlat_line β a) h5 h6) h7)
          ▸ refl_left α b) hcα
    exact hndeg3 (by rw [← hcα_eq, hcα_eq2]; exact (isParallel_symm h5).1)
  have hβd_ne : β ≠ d := by
    intro h; subst h
    have hcα_eq2 : line c α = line c β :=
      line_eq_of_mem (refl_left c β)
        ((isParallel_iff_eq_of_inter_nonempty (isFlat_line c β) (isFlat_line α β)
          ⟨β, refl_right _ _, refl_right _ _⟩).mp h2 ▸ refl_left α β) hcα
    exact hndeg1 (by rw [← hcα_eq, hcα_eq2]; exact h1.1)
  have hbδ_eq : line b δ = line a b :=
    line_eq_of_mem (refl_right a b) (hab_aδ ▸ refl_right a δ) hbδ_ne
  have hβd_eq : line β d = line a d :=
    line_eq_of_mem (had_βa ▸ refl_left β a) (refl_right a d) hβd_ne
  have hres := hComm c b δ α β d
    (by rw [line_comm c b]
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line b c) (isFlat_line β a) (isFlat_line α δ)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line b c) (isFlat_line a d) (isFlat_line β a) h5 h6) h7)
    (by rw [hβd_eq]
        exact isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a d) (isFlat_line β a) (isFlat_line α δ) h6 h7))
    (by rw [hβd_eq]; intro hp; apply h4
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a δ) (isFlat_line a d) (isFlat_line b c)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a δ) (isFlat_line α β) (isFlat_line a d) (isParallel_symm h3)
            (isParallel_symm hp))
          (isParallel_symm h5))
    (isParallel_symm h2)
    (by rw [hbδ_eq]; exact isParallel_symm h1)
    (by rw [hcα_eq]; exact h8)
  rw [line_comm δ d] at hres
  exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
    (isFlat_line d δ) (isFlat_line b β) (isFlat_line a α)
    (isParallel_symm hres) (isParallel_symm h8)

/-- Claim 36.4.8: Case `cγ = aα` in Theorem 36.4.4. -/
private lemma associativePlus_claim_36_4_8 (hAffSp : IsAffineSpace X)
    (hAP : IsAffinePlane X) (hComm : IsCommutativePlus X) {a b c d α β γ δ : X}
    (h1 : IsParallel (line a b) (line c d))
    (h2 : IsParallel (line c d) (line α β))
    (h3 : IsParallel (line α β) (line γ δ))
    (h4 : ¬ IsParallel (line γ δ) (line b c))
    (h5 : IsParallel (line b c) (line a d))
    (h6 : IsParallel (line a d) (line β γ))
    (h7 : IsParallel (line β γ) (line α δ))
    (h8 : IsParallel (line a α) (line b β))
    (h9 : IsParallel (line b β) (line c γ))
    (hndeg1 : ¬ IsSubparallel (line a b) (line a α))
    (hndeg2 : ¬ IsSubparallel (line a α) (line a b))
    (hndeg3 : ¬ IsSubparallel (line a d) (line a α))
    (hndeg4 : ¬ IsSubparallel (line a α) (line a d))
    (hcγ_eq : line c γ = line a α) :
    IsParallel (line d δ) (line a α) := by
  by_cases haγ : a = γ
  · by_cases hcα : c = α
    · exact associativePlus_claim_36_4_5 hAffSp h1 h2 h3 h4 h5 h6 h7 h8 haγ.symm hcα
    · exact associativePlus_claim_36_4_7 hAffSp hComm h1 h2 h3 h4 h5 h6 h7 h8 h9
        hndeg1 hndeg3 haγ hcα
  by_cases hcα : c = α
  · exact associativePlus_claim_36_4_6 hAffSp hComm h1 h2 h3 h4 h5 h6 h7 h8 h9
      hndeg1 hndeg3 hcα haγ
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  have hab_ne : a ≠ b := fun h => hndeg1 (h ▸ isSubparallel_singleton_left _ _)
  have haα_ne : a ≠ α := fun h => hndeg2 (h ▸ isSubparallel_singleton_left _ _)
  have had_ne : a ≠ d := fun h => hndeg3 (h ▸ isSubparallel_singleton_left _ _)
  have hcd_ne : c ≠ d := fun h =>
    hab_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h1))
  have hαβ_ne : α ≠ β := fun h =>
    hcd_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h2))
  have hγδ_ne : γ ≠ δ := fun h =>
    hαβ_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h3))
  have hbc_ne : b ≠ c := fun h =>
    had_ne (eq_of_isParallel_singleton''' h3rk (h ▸ h5))
  have hβγ_ne : β ≠ γ := fun h =>
    had_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h6))
  have hαδ_ne : α ≠ δ := fun h =>
    hβγ_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h7))
  have hnot_ad_αβ : ¬ IsParallel (line a d) (line α β) := fun hp =>
    h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line γ δ) (isFlat_line a d) (isFlat_line b c)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line γ δ) (isFlat_line α β) (isFlat_line a d)
        (isParallel_symm h3) (isParallel_symm hp))
      (isParallel_symm h5))
  obtain ⟨x, ⟨hx_bc, hx_γδ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
    ⟨b, c, hbc_ne, rfl⟩ ⟨γ, δ, hγδ_ne, rfl⟩ (fun hp => h4 (isParallel_symm hp))
  obtain ⟨y, ⟨hy_ad, hy_αβ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
    ⟨a, d, had_ne, rfl⟩ ⟨α, β, hαβ_ne, rfl⟩ hnot_ad_αβ
  have haγ_eq : line a γ = line a α :=
    line_eq_of_mem (refl_left a α) (hcγ_eq ▸ refl_right c γ) haγ
  have hcα_eq : line c α = line a α :=
    line_eq_of_mem (hcγ_eq ▸ refl_left c γ) (refl_right a α) hcα
  have hγx_ne : γ ≠ x := by
    intro h; subst h
    have hcγ_ne : c ≠ γ := by
      intro hc; subst hc
      have ha_mem : a ∈ line c c := hcγ_eq ▸ refl_left a α
      have hα_mem : α ∈ line c c := hcγ_eq ▸ refl_right a α
      rw [line_self, Set.mem_singleton_iff] at ha_mem hα_mem
      exact haα_ne (ha_mem.trans hα_mem.symm)
    have hbc_eq : line c γ = line b c := line_eq_of_mem (refl_right b c) hx_bc hcγ_ne
    exact hndeg3 (by rw [← hcγ_eq, hbc_eq]; exact (isParallel_symm h5).1)
  have hβy_ne : β ≠ y := by
    intro h; subst h
    have hβγ_eq : line β γ = line a d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line β γ) (isFlat_line a d)
        ⟨β, refl_left _ _, hy_ad⟩).mp (isParallel_symm h6)
    have haγ_ad : line a γ = line a d :=
      line_eq_of_mem (refl_left a d) (hβγ_eq ▸ refl_right β γ) haγ
    exact hndeg3 (by rw [← haγ_ad, haγ_eq]; exact (isParallel_refl _).1)
  have hay_ne : a ≠ y := by
    intro h; subst h
    have hαβ_eq : line α β = line a α :=
      (line_eq_of_mem hy_αβ (refl_left α β) haα_ne).symm
    have h12 : IsParallel (line a b) (line a α) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line α β) (isFlat_line a α)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2)
        (by rw [hαβ_eq]; exact isParallel_refl _)
    exact hndeg1 h12.1
  have hbx_ne : b ≠ x := by
    intro h; subst h
    have hγδ_eq : line γ δ = line a b :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line γ δ) (isFlat_line a b)
        ⟨b, hx_γδ, refl_right _ _⟩).mp
        (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3))
    have haγ_ab : line a γ = line a b :=
      line_eq_of_mem (refl_left a b) (hγδ_eq ▸ refl_left γ δ) haγ
    exact hndeg1 (by rw [← haγ_ab, haγ_eq]; exact (isParallel_refl _).1)
  have hγx_eq : line γ x = line γ δ := line_eq_of_mem (refl_left γ δ) hx_γδ hγx_ne
  have hβy_eq : line β y = line α β := line_eq_of_mem (refl_right α β) hy_αβ hβy_ne
  have hay_eq : line a y = line a d := line_eq_of_mem (refl_left a d) hy_ad hay_ne
  have hbx_eq : line b x = line b c := line_eq_of_mem (refl_left b c) hx_bc hbx_ne
  -- First commutative-plus application: (a, b, x, γ, β, y) → bβ ∥ xy
  have hxy_par : IsParallel (line b β) (line x y) := hComm a b x γ β y
    (by
      rw [hγx_eq]
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3)
    (by rw [hγx_eq, hβy_eq]; exact isParallel_symm h3)
    (by
      rw [hβy_eq]; intro hp
      exact hnot_ad_αβ (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line β γ) (isFlat_line α β) h6
        (by rw [line_comm β γ]; exact isParallel_symm hp)))
    (by rw [hay_eq, line_comm γ β]; exact isParallel_symm h6)
    (by rw [hay_eq, hbx_eq]; exact isParallel_symm h5)
    (by rw [haγ_eq]; exact h8)
  have hxc_ne : x ≠ c := by
    intro h; subst h
    have hγδ_eq : line γ δ = line x γ :=
      (line_eq_of_mem hx_γδ (refl_left γ δ) hγx_ne.symm).symm
    exact hndeg1 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a b) (isFlat_line γ δ) (isFlat_line a α)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line x d) (isFlat_line α β) h1 h2) h3)
      (by rw [hγδ_eq, hcγ_eq]; exact isParallel_refl _)).1
  have hyd_ne : y ≠ d := by
    intro h; subst h
    have hcd_eq : line c y = line α β :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line c y) (isFlat_line α β)
        ⟨y, refl_right _ _, hy_αβ⟩).mp h2
    have hcα_cd : line c α = line c y :=
      line_eq_of_mem (refl_left c y) (hcd_eq ▸ refl_left α β) hcα
    exact hndeg1 (by rw [← hcα_eq, hcα_cd]; exact h1.1)
  have hyα_ne : y ≠ α := by
    intro h; subst h
    have haα_ad : line a y = line a d := line_eq_of_mem (refl_left a d) hy_ad haα_ne
    exact hndeg3 (haα_ad ▸ (isParallel_refl _).1)
  have hxδ_ne : x ≠ δ := by
    intro h; subst h
    have hbc_eq : line b c = line α x :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line α x)
        ⟨x, hx_bc, refl_right _ _⟩).mp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line b c) (isFlat_line β γ) (isFlat_line α x)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line b c) (isFlat_line a d) (isFlat_line β γ) h5 h6) h7)
    have hcα_bc : line c α = line b c :=
      line_eq_of_mem (refl_right b c) (hbc_eq ▸ refl_left α x) hcα
    exact hndeg3 (by rw [← hcα_eq, hcα_bc]; exact (isParallel_symm h5).1)
  have hxc_eq : line x c = line b c := line_eq_of_mem hx_bc (refl_right b c) hxc_ne
  have hyd_eq : line y d = line a d := line_eq_of_mem hy_ad (refl_right a d) hyd_ne
  have hyα_eq : line y α = line α β := line_eq_of_mem hy_αβ (refl_left α β) hyα_ne
  have hxδ_eq : line x δ = line γ δ := line_eq_of_mem hx_γδ (refl_right γ δ) hxδ_ne
  -- Second commutative-plus application: (x, c, d, y, α, δ) → cα ∥ dδ
  have hres := hComm x c d y α δ
    (by rw [hxc_eq, hyd_eq]; exact h5)
    (by
      rw [hyd_eq]
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line β γ) (isFlat_line α δ) h6 h7)
    (by
      rw [hyα_eq]; intro hp
      exact hnot_ad_αβ (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line α δ) (isFlat_line α β)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a d) (isFlat_line β γ) (isFlat_line α δ) h6 h7) hp))
    (by rw [hyα_eq, hxδ_eq]; exact h3)
    (by
      rw [hxδ_eq]
      exact isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3))
    (by
      rw [hcα_eq]
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line x y) (isFlat_line b β) (isFlat_line a α)
        (isParallel_symm hxy_par) (isParallel_symm h8))
  rw [hcα_eq] at hres
  exact isParallel_symm hres

/-- Theorem 36.4.4: Every commutative-plus affine space is associative-plus. -/
theorem isAssociativePlus_of_isCommutativePlus (hAffSp : IsAffineSpace X)
    (hComm : IsCommutativePlus X) : IsAssociativePlus X := by
  by_cases hrk : rank (Set.univ : Set X) = 3
  · have hAP : IsAffinePlane X := ⟨hAffSp.isPlayfair, hrk⟩
    have hPA := hAffSp.isProaffine
    have hReg := hAffSp.isRegular
    have h3rk := hAffSp.isKRanked_three
    intro a b c d α β γ δ h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_cases hdeg : IsSubparallel (line a b) (line a α) ∨ IsSubparallel (line a α) (line a b) ∨
        IsSubparallel (line a d) (line a α) ∨ IsSubparallel (line a α) (line a d)
    · exact isAssociativePlus_degenerate hAffSp h1 h2 h3 h4 h5 h6 h7 h8 h9 hdeg
    push Not at hdeg
    by_cases hcγ_eq : line c γ = line a α
    · exact associativePlus_claim_36_4_8 hAffSp hAP hComm h1 h2 h3 h4 h5 h6 h7 h8 h9
        hdeg.1 hdeg.2.1 hdeg.2.2.1 hdeg.2.2.2 hcγ_eq
    have hab_ne : a ≠ b := fun h => hdeg.1 (h ▸ isSubparallel_singleton_left _ _)
    have haα_ne : a ≠ α := fun h => hdeg.2.1 (h ▸ isSubparallel_singleton_left _ _)
    have had_ne : a ≠ d := fun h => hdeg.2.2.1 (h ▸ isSubparallel_singleton_left _ _)
    have hcd_ne : c ≠ d := fun h =>
      hab_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h1))
    have hαβ_ne : α ≠ β := fun h =>
      hcd_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h2))
    have hγδ_ne : γ ≠ δ := fun h =>
      hαβ_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h3))
    have hbc_ne : b ≠ c := fun h =>
      had_ne (eq_of_isParallel_singleton''' h3rk (h ▸ h5))
    have hβγ_ne : β ≠ γ := fun h =>
      had_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h6))
    have hbβ_ne : b ≠ β := fun h =>
      haα_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h8))
    have hcγ_ne : c ≠ γ := fun h =>
      hbβ_ne (eq_of_isParallel_singleton''' h3rk (h ▸ isParallel_symm h9))
    have haα_cγ : IsParallel (line a α) (line c γ) :=
      isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a α) (isFlat_line b β) (isFlat_line c γ) h8 h9
    have hnot_ad_cγ : ¬ IsParallel (line a d) (line c γ) := fun hp =>
      hdeg.2.2.1 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line c γ) (isFlat_line a α) hp (isParallel_symm haα_cγ)).1
    have hnot_ad_αβ : ¬ IsParallel (line a d) (line α β) := fun hp =>
      h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line γ δ) (isFlat_line a d) (isFlat_line b c)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ δ) (isFlat_line α β) (isFlat_line a d)
          (isParallel_symm h3) (isParallel_symm hp))
        (isParallel_symm h5))
    have hnot_γδ_bβ : ¬ IsParallel (line γ δ) (line b β) := fun hp =>
      hdeg.1 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line b β) (isFlat_line a α)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line a b) (isFlat_line γ δ) (isFlat_line b β)
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3) hp)
        (isParallel_symm h8)).1
    -- Construct auxiliary points x, y, s, t, z
    obtain ⟨x, ⟨hx_ad, hx_cγ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      ⟨a, d, had_ne, rfl⟩ ⟨c, γ, hcγ_ne, rfl⟩ hnot_ad_cγ
    let L_x := parallelThrough hAP ⟨γ, δ, hγδ_ne, rfl⟩ x
    have hLx_spec := parallelThrough_spec hAP ⟨γ, δ, hγδ_ne, rfl⟩ x
    have hnot_Lx_bβ : ¬ IsParallel L_x (line b β) := fun hp =>
      hnot_γδ_bβ (hAP.isParallel_trans ⟨γ, δ, hγδ_ne, rfl⟩ hLx_spec.1 ⟨b, β, hbβ_ne, rfl⟩
        (isParallel_symm hLx_spec.2.2) hp)
    obtain ⟨y, ⟨hy_Lx, hy_bβ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      hLx_spec.1 ⟨b, β, hbβ_ne, rfl⟩ hnot_Lx_bβ
    obtain ⟨s, ⟨hs_ad, hs_αβ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      ⟨a, d, had_ne, rfl⟩ ⟨α, β, hαβ_ne, rfl⟩ hnot_ad_αβ
    let L_y := parallelThrough hAP ⟨a, d, had_ne, rfl⟩ y
    have hLy_spec := parallelThrough_spec hAP ⟨a, d, had_ne, rfl⟩ y
    have hnot_Ly_γδ : ¬ IsParallel L_y (line γ δ) := fun hp =>
      h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line γ δ) (isFlat_line a d) (isFlat_line b c)
        (isParallel_symm (hAP.isParallel_trans ⟨a, d, had_ne, rfl⟩ hLy_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩
          (isParallel_symm hLy_spec.2.2) hp))
        (isParallel_symm h5))
    obtain ⟨t, ⟨ht_Ly, ht_γδ⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      hLy_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩ hnot_Ly_γδ
    have hnot_Ly_cd : ¬ IsParallel L_y (line c d) := fun hp =>
      hnot_Ly_γδ (hAP.isParallel_trans hLy_spec.1 ⟨c, d, hcd_ne, rfl⟩ ⟨γ, δ, hγδ_ne, rfl⟩ hp
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3))
    obtain ⟨z, ⟨hz_Ly, hz_cd⟩, _⟩ := hAP.existsUnique_inter_of_not_isParallel
      hLy_spec.1 ⟨c, d, hcd_ne, rfl⟩ hnot_Ly_cd
    -- Check non-degeneracies of x, y, s, t, z
    have hx_ne_a : x ≠ a := fun h =>
      hcγ_eq ((isParallel_iff_eq_of_inter_nonempty (isFlat_line c γ) (isFlat_line a α)
        ⟨a, h ▸ hx_cγ, refl_left a α⟩).mp (isParallel_symm haα_cγ))
    have hx_ne_c : x ≠ c := by
      intro h; subst h
      have heq : line b x = line a d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b x) (isFlat_line a d)
          ⟨x, refl_right _ _, hx_ad⟩).mp h5
      have hab_ad : line a b = line a d :=
        line_eq_of_mem (refl_left a d) (heq ▸ refl_left b x) hab_ne
      exact h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line γ δ) (isFlat_line a d) (isFlat_line b x)
        (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ δ) (isFlat_line a b) (isFlat_line a d)
          (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line x d) (isFlat_line α β) h1 h2) h3))
          (hab_ad ▸ isParallel_refl _))
        (isParallel_symm h5))
    have hy_ne_x : y ≠ x := by
      intro h; subst h
      have hbβ_eq : line b β = line c γ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b β) (isFlat_line c γ)
          ⟨y, hy_bβ, hx_cγ⟩).mp h9
      have hbc_eq : line b c = line c γ :=
        line_eq_of_mem (hbβ_eq ▸ refl_left b β) (refl_left c γ) hbc_ne
      exact hnot_ad_cγ (hbc_eq ▸ isParallel_symm h5)
    have hLy_ne_ad : L_y ≠ line a d := by
      intro heq
      have hy_ad : y ∈ line a d := heq ▸ hLy_spec.2.1
      have hyx_eq : line y x = line a d := line_eq_of_mem hy_ad hx_ad hy_ne_x
      have hyx_Lx : line y x = L_x := hLx_spec.1.line_eq hy_Lx hLx_spec.2.1 hy_ne_x
      exact hnot_Ly_γδ (by rw [heq, ← hyx_eq, hyx_Lx]; exact hLx_spec.2.2)
    -- Let's use `isParallel_subparallel` cleanly! Notice that in Claim 36.4.8 we had `cγ = aα`,
    -- and here `cγ ≠ aα`. Let's check if we need `x ≠ γ` or `y ≠ t` at all:
    -- Step 1: `st ∥ cγ` (using `isCommutativePlus_subparallel` on `y, x, s, β, γ, t`).
    have hLx_eq_yx : line y x = L_x := hLx_spec.1.line_eq hy_Lx hLx_spec.2.1 hy_ne_x
    have hyx_par_γδ : IsParallel (line y x) (line γ δ) := hLx_eq_yx ▸ hLx_spec.2.2
    -- Note: if `y = β`, then `β ∈ L_x` and `β ∈ bβ`, and `s ∈ ad ∩ αβ`.
    -- Actually, let's check if `x = s` is possible: if `x = s`, then `x ∈ αβ ∩ cγ`.
    -- And if `β = s`: `β ∈ ad`, so `βγ = ad`, so `γ ∈ ad ∩ cγ`, hence `x = γ`.
    -- To avoid ANY case analysis on coincidences of `x, y, s, t, z` with `a, b, c, d, α, β, γ, δ`,
    -- let's just check whether `s = t` or `a = z` is possible:
    -- `s ∈ ad`, `t ∈ L_y`, and `L_y ∥ ad` with `L_y ≠ ad`, so `L_y ∩ ad = ∅`!
    have hLy_disj_ad : L_y ∩ line a d = ∅ := by
      by_contra hne
      rcases Set.nonempty_iff_ne_empty.mpr hne with ⟨p, hp1, hp2⟩
      exact hLy_ne_ad ((isParallel_iff_eq_of_inter_nonempty
        (isFlat_of_isLine hLy_spec.1) (isFlat_line a d) ⟨p, hp1, hp2⟩).mp hLy_spec.2.2)
    have hs_ne_t : s ≠ t := fun h => not_mem_of_inter_eq_empty hLy_disj_ad (h ▸ ht_Ly) hs_ad
    have ha_ne_z : a ≠ z :=
      fun h => not_mem_of_inter_eq_empty hLy_disj_ad (h ▸ hz_Ly) (refl_left a d)
    have hd_ne_z : d ≠ z :=
      fun h => not_mem_of_inter_eq_empty hLy_disj_ad (h ▸ hz_Ly) (refl_right a d)
    -- Step 1: `st ∥ cγ`
    have hst_par : IsParallel (line s t) (line c γ) := by
      -- If y = β, then β ∈ L_x, so L_x = αβ (since L_x ∥ γδ ∥ αβ), hence x ∈ αβ ∩ ad, so x = s!
      -- Wait: if y = β and x = s, then yx = βs = αβ, and t ∈ L_y ∩ γδ = βγ ∩ γδ = {γ}, so t = γ!
      -- Then st = xγ = cγ! Let's check that!
      by_cases hyβ : y = β
      · subst hyβ
        have hLx_eq : L_x = line α y :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_spec.1) (isFlat_line α y)
            ⟨y, hy_Lx, refl_right α y⟩).mp
            (hAP.isParallel_trans hLx_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩ ⟨α, y, hαβ_ne, rfl⟩
              hLx_spec.2.2 (isParallel_symm h3))
        have hxs : x = s := (hAP.existsUnique_inter_of_not_isParallel
          ⟨a, d, had_ne, rfl⟩ ⟨α, y, hαβ_ne, rfl⟩ hnot_ad_αβ).unique
          ⟨hx_ad, hLx_eq ▸ hLx_spec.2.1⟩ ⟨hs_ad, hs_αβ⟩
        have hLy_eq : L_y = line y γ :=
          (parallelThrough_unique hAP ⟨a, d, had_ne, rfl⟩ ⟨y, γ, hβγ_ne, rfl⟩
            (refl_left y γ) (isParallel_symm h6)).symm
        have htγ : t = γ := (hAP.existsUnique_inter_of_not_isParallel
          ⟨y, γ, hβγ_ne, rfl⟩ ⟨γ, δ, hγδ_ne, rfl⟩ (fun hp => h4
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line γ δ) (isFlat_line y γ) (isFlat_line b c) (isParallel_symm hp)
              (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line b c) (isFlat_line a d) (isFlat_line y γ) h5 h6))))).unique
          ⟨hLy_eq ▸ ht_Ly, ht_γδ⟩ ⟨refl_right y γ, refl_left γ δ⟩
        subst hxs htγ
        rw [line_eq_of_mem hx_cγ (refl_right c t) hs_ne_t]
        exact isParallel_refl _
      by_cases hxγ : x = γ
      · subst hxγ
        have hLx_eq : L_x = line x δ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_spec.1) (isFlat_line x δ)
            ⟨x, hLx_spec.2.1, refl_left x δ⟩).mp hLx_spec.2.2
        have hyt : y = t := (hAP.existsUnique_inter_of_not_isParallel
          hLy_spec.1 ⟨x, δ, hγδ_ne, rfl⟩ hnot_Ly_γδ).unique
          ⟨hLy_spec.2.1, hLx_eq ▸ hy_Lx⟩ ⟨ht_Ly, ht_γδ⟩
        have hβγ_eq : line β x = line a d :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line β x) (isFlat_line a d)
            ⟨x, refl_right _ _, hx_ad⟩).mp (isParallel_symm h6)
        have hsβ : s = β := (hAP.existsUnique_inter_of_not_isParallel
          ⟨a, d, had_ne, rfl⟩ ⟨α, β, hαβ_ne, rfl⟩ hnot_ad_αβ).unique
          ⟨hs_ad, hs_αβ⟩ ⟨hβγ_eq ▸ refl_left β x, refl_right α β⟩
        subst hyt hsβ
        rw [line_eq_of_mem (refl_right b s) hy_bβ (Ne.symm hyβ)]
        exact h9
      -- Wait: in the hxγ branch above, we want to close the goal directly!
      -- Let's restructure cleanly without `exfalso`!
      have hβs_ne : β ≠ s := by
        intro h; subst h
        have hβγ_eq : line β γ = line a d :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line β γ) (isFlat_line a d)
            ⟨β, refl_left _ _, hs_ad⟩).mp (isParallel_symm h6)
        exact hxγ ((hAP.existsUnique_inter_of_not_isParallel
          ⟨a, d, had_ne, rfl⟩ ⟨c, γ, hcγ_ne, rfl⟩ hnot_ad_cγ).unique
          ⟨hx_ad, hx_cγ⟩ ⟨hβγ_eq ▸ refl_right β γ, refl_right c γ⟩)
      have hγt_ne : γ ≠ t := by
        intro h; subst h
        have hLy_eq : L_y = line β γ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLy_spec.1) (isFlat_line β γ)
            ⟨γ, ht_Ly, refl_right _ _⟩).mp
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_of_isLine hLy_spec.1) (isFlat_line a d) (isFlat_line β γ) hLy_spec.2.2 h6)
        exact hyβ ((hAP.existsUnique_inter_of_not_isParallel
          ⟨b, β, hbβ_ne, rfl⟩ ⟨β, γ, hβγ_ne, rfl⟩ (fun hp => hnot_ad_cγ
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a d) (isFlat_line b β) (isFlat_line c γ)
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a d) (isFlat_line β γ) (isFlat_line b β) h6 (isParallel_symm hp))
              h9))).unique ⟨hy_bβ, hLy_eq ▸ hLy_spec.2.1⟩ ⟨refl_right b β, refl_left β γ⟩)
      have hyt_ne' : y ≠ t := by
        intro h; subst h
        have hLx_eq : L_x = line γ δ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_spec.1) (isFlat_line γ δ)
            ⟨y, hy_Lx, ht_γδ⟩).mp hLx_spec.2.2
        exact hxγ ((hAP.existsUnique_inter_of_not_isParallel
          ⟨γ, δ, hγδ_ne, rfl⟩ ⟨c, γ, hcγ_ne, rfl⟩ (fun hp => hnot_γδ_bβ
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line γ δ) (isFlat_line c γ) (isFlat_line b β)
              hp (isParallel_symm h9)))).unique
          ⟨hLx_eq ▸ hLx_spec.2.1, hx_cγ⟩ ⟨refl_left γ δ, refl_right c γ⟩)
      have hxs_ne : x ≠ s := by
        intro h; subst h
        have hLx_eq : L_x = line α β :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_spec.1) (isFlat_line α β)
            ⟨x, hLx_spec.2.1, hs_αβ⟩).mp
            (hAP.isParallel_trans hLx_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩ ⟨α, β, hαβ_ne, rfl⟩
              hLx_spec.2.2 (isParallel_symm h3))
        exact hyβ ((hAP.existsUnique_inter_of_not_isParallel
          ⟨α, β, hαβ_ne, rfl⟩ ⟨b, β, hbβ_ne, rfl⟩ (fun hp => hnot_γδ_bβ
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line γ δ) (isFlat_line α β) (isFlat_line b β)
              (isParallel_symm h3) hp))).unique
          ⟨hLx_eq ▸ hy_Lx, hy_bβ⟩ ⟨refl_right α β, refl_right b β⟩)
      have hβs_eq : line β s = line α β := line_eq_of_mem (refl_right α β) hs_αβ hβs_ne
      have hγt_eq : line γ t = line γ δ := line_eq_of_mem (refl_left γ δ) ht_γδ hγt_ne
      have hyt_eq : line y t = L_y := hLy_spec.1.line_eq hLy_spec.2.1 ht_Ly hyt_ne'
      have hxs_eq : line x s = line a d := line_eq_of_mem hx_ad hs_ad hxs_ne
      have hyβ_eq : line y β = line b β := line_eq_of_mem hy_bβ (refl_right b β) hyβ
      have hxγ_eq : line x γ = line c γ := line_eq_of_mem hx_cγ (refl_right c γ) hxγ
      have hres := hComm y x s β γ t
        (by
          rw [hβs_eq]
          exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line y x) (isFlat_line γ δ) (isFlat_line α β) hyx_par_γδ (isParallel_symm h3))
        (by rw [hβs_eq, hγt_eq]; exact h3)
        (by
          rw [hγt_eq]; intro hp
          exact h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line γ δ) (isFlat_line β γ) (isFlat_line b c) hp
            (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line b c) (isFlat_line a d) (isFlat_line β γ) h5 h6))))
        (by
          rw [hyt_eq]
          exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line β γ) (isFlat_line a d) (isFlat_of_isLine hLy_spec.1)
            (isParallel_symm h6) (isParallel_symm hLy_spec.2.2))
        (by rw [hyt_eq, hxs_eq]; exact hLy_spec.2.2)
        (by rw [hyβ_eq, hxγ_eq]; exact h9)
      rw [hxγ_eq] at hres
      exact isParallel_symm hres
    -- Step 2: `az ∥ cγ` (hence `z ∈ line a α`)
    have haz_par : IsParallel (line a z) (line a α) := by
      by_cases hyb : y = b
      · subst hyb
        have hLx_eq : L_x = line a y :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_spec.1) (isFlat_line a y)
            ⟨y, hy_Lx, refl_right a y⟩).mp
            (hAP.isParallel_trans hLx_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩ ⟨a, y, hab_ne, rfl⟩
              hLx_spec.2.2 (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a y) (isFlat_line α β) (isFlat_line γ δ)
                (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                  (isFlat_line a y) (isFlat_line c d) (isFlat_line α β) h1 h2) h3)))
        have hxa : x = a := (hAP.existsUnique_inter_of_not_isParallel
          ⟨a, d, had_ne, rfl⟩ ⟨a, y, hab_ne, rfl⟩ (fun hp => h4
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line γ δ) (isFlat_line a d) (isFlat_line y c)
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line γ δ) (isFlat_line a y) (isFlat_line a d)
                (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                  (isFlat_line a y) (isFlat_line α β) (isFlat_line γ δ)
                  (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                    (isFlat_line a y) (isFlat_line c d) (isFlat_line α β) h1 h2) h3))
                (isParallel_symm hp))
              (isParallel_symm h5)))).unique ⟨hx_ad, hLx_eq ▸ hLx_spec.2.1⟩
          ⟨refl_left a d, refl_left a y⟩
        exact absurd hxa hx_ne_a
      have hcz_ne : c ≠ z := by
        intro h; subst h
        have hLy_eq : L_y = line b c :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLy_spec.1) (isFlat_line b c)
            ⟨c, hz_Ly, refl_right _ _⟩).mp
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_of_isLine hLy_spec.1) (isFlat_line a d) (isFlat_line b c)
              hLy_spec.2.2 (isParallel_symm h5))
        exact hyb ((hAP.existsUnique_inter_of_not_isParallel
          ⟨b, β, hbβ_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩ (fun hp => hnot_ad_cγ
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a d) (isFlat_line b β) (isFlat_line c γ)
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a d) (isFlat_line b c) (isFlat_line b β)
                (isParallel_symm h5) (isParallel_symm hp)) h9))).unique
          ⟨hy_bβ, hLy_eq ▸ hLy_spec.2.1⟩ ⟨refl_left b β, refl_left b c⟩)
      have hyz_ne : y ≠ z := by
        intro h; subst h
        have hLx_eq : L_x = line c d :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_spec.1) (isFlat_line c d)
            ⟨y, hy_Lx, hz_cd⟩).mp
            (hAP.isParallel_trans hLx_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩ ⟨c, d, hcd_ne, rfl⟩
              hLx_spec.2.2 (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3)))
        exact hx_ne_c ((hAP.existsUnique_inter_of_not_isParallel
          ⟨c, d, hcd_ne, rfl⟩ ⟨c, γ, hcγ_ne, rfl⟩ (fun hp => hnot_γδ_bβ
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line γ δ) (isFlat_line c γ) (isFlat_line b β)
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line γ δ) (isFlat_line c d) (isFlat_line c γ)
                (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                  (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3)) hp)
              (isParallel_symm h9)))).unique
          ⟨hLx_eq ▸ hLx_spec.2.1, hx_cγ⟩ ⟨refl_left c d, refl_left c γ⟩)
      have hcz_eq : line c z = line c d := line_eq_of_mem (refl_left c d) hz_cd hcz_ne
      have hyz_eq : line y z = L_y := hLy_spec.1.line_eq hLy_spec.2.1 hz_Ly hyz_ne
      have hxa_eq : line x a = line a d := line_eq_of_mem hx_ad (refl_left a d) hx_ne_a
      have hyb_eq : line y b = line b β := line_eq_of_mem hy_bβ (refl_left b β) hyb
      have hxc_eq : line x c = line c γ := line_eq_of_mem hx_cγ (refl_left c γ) hx_ne_c
      have hres := hComm y x a b c z
        (by rw [line_comm b a]
            exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line y x) (isFlat_line γ δ) (isFlat_line a b) hyx_par_γδ
              (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
                (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                  (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3)))
        (by rw [line_comm b a, hcz_eq]; exact h1)
        (by rw [hcz_eq]; intro hp; exact h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line γ δ) (isFlat_line c d) (isFlat_line b c)
          (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3)) hp))
        (by
          rw [hyz_eq]
          exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line b c) (isFlat_line a d) (isFlat_of_isLine hLy_spec.1) h5
            (isParallel_symm hLy_spec.2.2))
        (by rw [hyz_eq, hxa_eq]; exact hLy_spec.2.2)
        (by rw [hyb_eq, hxc_eq]; exact h9)
      rw [hxc_eq] at hres
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a z) (isFlat_line c γ) (isFlat_line a α)
        (isParallel_symm hres) (isParallel_symm haα_cγ)
    have hz_aα : z ∈ line a α :=
      ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a z) (isFlat_line a α)
        ⟨a, refl_left _ _, refl_left _ _⟩).mp haz_par) ▸ refl_right a z
    -- Step 3: `dδ ∥ st` (using `isCommutativePlus_subparallel` on `z, t, δ, α, s, d`)
    -- Wait: check if `z = t` or `α = s` or `t = δ` or `z = α`!
    by_cases hzα : z = α
    · subst hzα
      have hcd_eq : line c d = line z β :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line z β)
          ⟨z, hz_cd, refl_left _ _⟩).mp h2
      have hLy_eq : L_y = line z δ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLy_spec.1) (isFlat_line z δ)
          ⟨z, hz_Ly, refl_left _ _⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_of_isLine hLy_spec.1) (isFlat_line a d) (isFlat_line z δ)
            hLy_spec.2.2 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a d) (isFlat_line β γ) (isFlat_line z δ) h6 h7))
      have hds : d = s := (hAP.existsUnique_inter_of_not_isParallel
        ⟨a, d, had_ne, rfl⟩ ⟨z, β, hαβ_ne, rfl⟩ hnot_ad_αβ).unique
        ⟨refl_right a d, hcd_eq ▸ refl_right c d⟩ ⟨hs_ad, hs_αβ⟩
      have hδt : δ = t := (hAP.existsUnique_inter_of_not_isParallel
        hLy_spec.1 ⟨γ, δ, hγδ_ne, rfl⟩ hnot_Ly_γδ).unique
        ⟨by change δ ∈ L_y; rw [hLy_eq]; exact refl_right z δ, refl_right γ δ⟩ ⟨ht_Ly, ht_γδ⟩
      subst hds hδt
      exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line d δ) (isFlat_line c γ) (isFlat_line a z)
        hst_par (isParallel_symm haα_cγ)
    have hzt_ne : z ≠ t := by
      intro h; subst h
      have hcd_eq : line c d = line γ δ :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line γ δ)
          ⟨z, hz_cd, ht_γδ⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3)
      have hcγ_cd : line c γ = line c d :=
        line_eq_of_mem (refl_left c d) (hcd_eq ▸ refl_left γ δ) hcγ_ne
      exact hdeg.1 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c γ) (isFlat_line a α)
        (hcγ_cd ▸ h1) (isParallel_symm haα_cγ)).1
    have hαs_ne : α ≠ s := by
      intro h; subst h
      have haα_ad : line a α = line a d := line_eq_of_mem (refl_left a d) hs_ad haα_ne
      exact hdeg.2.2.1 (haα_ad ▸ (isParallel_refl _).1)
    have hds_ne : d ≠ s := by
      intro h; subst h
      have hcd_eq : line c d = line α β :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line c d) (isFlat_line α β)
          ⟨d, refl_right _ _, hs_αβ⟩).mp h2
      have hα_cd : α ∈ line c d := hcd_eq ▸ refl_left α β
      exact hzα ((hAP.existsUnique_inter_of_not_isParallel
        ⟨c, d, hcd_ne, rfl⟩ ⟨a, α, haα_ne, rfl⟩ (fun hp => hdeg.1
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line c d) (isFlat_line a α) h1 hp).1)).unique
        ⟨hz_cd, hz_aα⟩ ⟨hα_cd, refl_right a α⟩)
    have htδ_ne : t ≠ δ := by
      intro h; subst h
      have hLy_eq : L_y = line α t :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLy_spec.1) (isFlat_line α t)
          ⟨t, ht_Ly, refl_right _ _⟩).mp
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_of_isLine hLy_spec.1) (isFlat_line a d) (isFlat_line α t)
            hLy_spec.2.2 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a d) (isFlat_line β γ) (isFlat_line α t) h6 h7))
      exact hzα ((hAP.existsUnique_inter_of_not_isParallel
        hLy_spec.1 ⟨a, α, haα_ne, rfl⟩ (fun hp => hdeg.2.2.1
          (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a d) (isFlat_of_isLine hLy_spec.1) (isFlat_line a α)
            (isParallel_symm hLy_spec.2.2) hp).1)).unique
        ⟨hz_Ly, hz_aα⟩ ⟨by change α ∈ L_y; rw [hLy_eq]; exact refl_left α _, refl_right a α⟩)
    have hzt_eq : line z t = L_y := hLy_spec.1.line_eq hz_Ly ht_Ly hzt_ne
    have hsd_eq : line s d = line a d := line_eq_of_mem hs_ad (refl_right a d) hds_ne.symm
    have hαs_eq : line α s = line α β := line_eq_of_mem (refl_left α β) hs_αβ hαs_ne
    have hzd_eq : line z d = line c d := line_eq_of_mem hz_cd (refl_right c d) hd_ne_z.symm
    have htδ_eq : line t δ = line γ δ := line_eq_of_mem ht_γδ (refl_right γ δ) htδ_ne
    have hzα_eq : line z α = line a α := line_eq_of_mem hz_aα (refl_right a α) hzα
    have hres := hComm z t δ α s d
      (by
        rw [hzt_eq]
        exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine hLy_spec.1) (isFlat_line a d) (isFlat_line α δ)
          hLy_spec.2.2 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a d) (isFlat_line β γ) (isFlat_line α δ) h6 h7))
      (by rw [hsd_eq]; exact isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a d) (isFlat_line β γ) (isFlat_line α δ) h6 h7))
      (by rw [hsd_eq, hαs_eq]; exact hnot_ad_αβ)
      (by rw [hαs_eq, hzd_eq]; exact isParallel_symm h2)
      (by
        rw [hzd_eq, htδ_eq]; exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_line c d) (isFlat_line α β) (isFlat_line γ δ) h2 h3)
      (by rw [hzα_eq, line_comm t s]
          exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a α) (isFlat_line c γ) (isFlat_line s t)
            haα_cγ (isParallel_symm hst_par))
    rw [line_comm t s, line_comm δ d] at hres
    exact isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line d δ) (isFlat_line c γ) (isFlat_line a α)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line d δ) (isFlat_line s t) (isFlat_line c γ) (isParallel_symm hres) hst_par)
      (isParallel_symm haα_cγ)
  · have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    exact isAssociativePlus_of_isThalesian hAffSp hTh

/-! ### Corollary 36.4.9 -/

/-- Corollary 36.4.9: Every Thalesian affine space is commutative-plus. -/
theorem isCommutativePlus_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    IsCommutativePlus X := by
  rw [isCommutativePlus_iff_forall_ternar_isComm hAffSp]
  intro P hP B
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hAffP : IsAffineSpace P :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  have hThP : IsThalesian P := by
    intro _ A B C _ hA hB hC _ _ _ hAB hAC hBC a ha a' ha' b hb b' hb' c hc c' hc' hab hbc
    have hLine : ∀ {S : Set P}, IsLine S → IsLine (Subtype.val '' S) ∧ Subtype.val '' S ⊆ P := by
      rintro S ⟨p, q, hpq, rfl⟩
      rw [val_image_line_of_isFlat hP.1 p q]
      exact ⟨⟨p.1, q.1, Subtype.coe_ne_coe.mpr hpq, rfl⟩, hP.1 p.1 p.2 q.1 q.2⟩
    have hdisj : ∀ {S T : Set P}, S ∩ T = ∅ → Subtype.val '' S ∩ Subtype.val '' T = ∅ := by
      intro S T hST
      ext z; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
      exact not_mem_of_inter_eq_empty hST hu (Subtype.ext huv ▸ hv)
    have hline_disj : ∀ {u v u' v' : P},
        line u v ∩ line u' v' = ∅ → line u.1 v.1 ∩ line u'.1 v'.1 = ∅ := by
      intro u v u' v' h
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz1, hz2⟩
      exact not_mem_of_inter_eq_empty h (x := ⟨z, hP.1 u.1 u.2 v.1 v.2 hz1⟩) hz1 hz2
    have hres := hTh P (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C) hP
      (hLine hA).1 (hLine hB).1 (hLine hC).1 (hLine hA).2 (hLine hB).2 (hLine hC).2
      (hdisj hAB) (hdisj hAC) (hdisj hBC)
      a.1 ⟨a, ha, rfl⟩ a'.1 ⟨a', ha', rfl⟩ b.1 ⟨b, hb, rfl⟩ b'.1 ⟨b', hb', rfl⟩
      c.1 ⟨c, hc, rfl⟩ c'.1 ⟨c', hc', rfl⟩ (hline_disj hab) (hline_disj hbc)
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hz1, hz2⟩
    exact not_mem_of_inter_eq_empty hres (x := z.1) hz1 hz2
  intro x y
  let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
  have hpt_diag : ∀ w : B.diag hAP, pt (w, w) = w.1 := fun w =>
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP w).symm
  -- For any a, b ∈ B.diag, the translation T with T o = a satisfies T b = a + b
  have htra_plus : ∀ (a b : B.diag hAP) (T : LinerEquiv P P),
      IsTranslation T → T (B.oDiag hAP).1 = a.1 →
      T b.1 = ((B.toTernar hAP).plus a b).1 := by
    intro a b T hT hTo
    by_cases hao : a = B.oDiag hAP
    · subst hao
      have hTid : T = 1 := hT.2.resolve_right fun hfix => by
        have hmem : (B.oDiag hAP).1 ∈ fixSet T.toFun := hTo
        rw [hfix] at hmem
        exact hmem
      rw [hTid, LinerEquiv.one_apply]
      exact congrArg Subtype.val ((B.toTernar hAP).operations_properties.1.1 b).1.symm
    have hTne : T ≠ 1 := fun h =>
      hao (Subtype.ext (by rw [h, LinerEquiv.one_apply] at hTo; exact hTo.symm))
    have hT_orb : ∀ p : P, IsParallel (line p (T p)) (B.diag hAP) := fun p => by
      have h1' : IsParallel (line p (T p)) (line (B.oDiag hAP).1 (T (B.oDiag hAP).1)) :=
        hT.orbitLines_isParallel hAP.isKRanked_three hTne
          (line_mem_orbitLines T p) (line_mem_orbitLines T (B.oDiag hAP).1)
      have h2' : line (B.oDiag hAP).1 (T (B.oDiag hAP).1) = B.diag hAP := by
        rw [hTo]
        exact (B.isLine_diag hAP).line_eq (B.oDiag hAP).2 a.2 (Subtype.coe_ne_coe.mpr (Ne.symm hao))
      rwa [h2'] at h1'
    -- T (pt (o, b)) = pt (a, a + b)
    have hT_ob : T (pt (B.oDiag hAP, b)) = pt (a, (B.toTernar hAP).plus a b) := by
      have h1' : T (pt (B.oDiag hAP, b)) ∈ B.vertLine hAP a.1 := by
        by_cases hbo : b = B.oDiag hAP
        · subst hbo; rw [hpt_diag, hTo]; exact (B.vertLine_spec hAP a.1).2.1
        · have hne : (B.oDiag hAP).1 ≠ pt (B.oDiag hAP, b) := by
            rw [← hpt_diag]; intro h
            exact hbo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2.symm
          have hT_par : IsParallel (line (T (B.oDiag hAP).1) (T (pt (B.oDiag hAP, b))))
              (line (B.oDiag hAP).1 (pt (B.oDiag hAP, b))) := by
            rw [← T.image_line]; exact hT.isDilation _ ⟨_, _, hne, rfl⟩
          rw [hTo] at hT_par
          have hvl0 : line (B.oDiag hAP).1 (pt (B.oDiag hAP, b)) =
              B.vertLine hAP (B.oDiag hAP).1 := by
            conv_lhs => rw [← hpt_diag (B.oDiag hAP)]
            exact line_pt_eq_vertLine''' hAP B (Ne.symm hbo)
          rw [hvl0] at hT_par
          have hne' : a.1 ≠ T (pt (B.oDiag hAP, b)) := by
            rw [← hTo]; exact fun h => hne (T.injective h)
          have hparV := hAP.isParallel_trans ⟨_, _, hne', rfl⟩
            (B.vertLine_spec hAP (B.oDiag hAP).1).1 B.isLine_vertAxis
            hT_par (B.vertLine_spec hAP (B.oDiag hAP).1).2.2
          have heq : line a.1 (T (pt (B.oDiag hAP, b))) = B.vertLine hAP a.1 :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨_, _, hne', rfl⟩ (refl_left _ _) hparV
          rw [← heq]; exact refl_right _ _
      have h2' : T (pt (B.oDiag hAP, b)) ∈
          parallelThrough hAP (B.isLine_diag hAP) (pt (B.oDiag hAP, b)) := by
        have hsub : IsSubparallel (line (pt (B.oDiag hAP, b)) (T (pt (B.oDiag hAP, b))))
            (B.diag hAP) := (hT_orb _).1
        rw [(isSubparallel_line_diag_iff hAP B _ _).mp hsub]
        exact (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.1
      have h3' : pt (a, (B.toTernar hAP).plus a b) ∈ B.vertLine hAP a.1 :=
        (B.fromCoord_spec hAP (a, (B.toTernar hAP).plus a b)).1
      have h4' : pt (a, (B.toTernar hAP).plus a b) ∈
          parallelThrough hAP (B.isLine_diag hAP) (pt (B.oDiag hAP, b)) := by
        have hsub := (plus_eq_iff_isSubparallel hAP B a b ((B.toTernar hAP).plus a b)).mp rfl
        rw [← (isSubparallel_line_diag_iff hAP B _ _).mp hsub]
        exact (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.1
      have hnot : ¬ IsParallel (B.vertLine hAP a.1)
          (parallelThrough hAP (B.isLine_diag hAP) (pt (B.oDiag hAP, b))) := fun hp =>
        B.not_isParallel_diag_vertLine hAP a.1
          (hAP.isParallel_trans (B.isLine_diag hAP)
            (parallelThrough_spec hAP (B.isLine_diag hAP) _).1 (B.vertLine_spec hAP a.1).1
            (isParallel_symm (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.2)
            (isParallel_symm hp))
      exact (hAP.existsUnique_inter_of_not_isParallel (B.vertLine_spec hAP a.1).1
        (parallelThrough_spec hAP (B.isLine_diag hAP) _).1 hnot).unique ⟨h1', h2'⟩ ⟨h3', h4'⟩
    -- T b ∈ diag ∩ horizLine (a + b) = {a + b}
    have hTb_diag : T b.1 ∈ B.diag hAP := by
      have hsub : IsSubparallel (line b.1 (T b.1)) (B.diag hAP) := (hT_orb b.1).1
      exact (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
        ⟨b.1, refl_left _ _, b.2⟩).mp hsub (refl_right _ _)
    have hTb_horiz : T b.1 ∈ B.horizLine hAP ((B.toTernar hAP).plus a b).1 := by
      by_cases hbo : b = B.oDiag hAP
      · subst hbo
        rw [hTo]
        have hplus : (B.toTernar hAP).plus a (B.oDiag hAP) = a :=
          ((B.toTernar hAP).operations_properties.1.1 a).2
        rw [hplus]; exact (B.horizLine_spec hAP a.1).2.1
      · have hne : pt (B.oDiag hAP, b) ≠ b.1 := by
          rw [← hpt_diag b]; intro h
          exact hbo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
        have hT_par : IsParallel (line (T (pt (B.oDiag hAP, b))) (T b.1))
            (line (pt (B.oDiag hAP, b)) b.1) := by
          rw [← T.image_line]; exact hT.isDilation _ ⟨_, _, hne, rfl⟩
        rw [hT_ob] at hT_par
        have hhl0 : line (pt (B.oDiag hAP, b)) b.1 = B.horizLine hAP b.1 := by
          conv_lhs => rw [← hpt_diag b]
          exact line_pt_eq_horizLine''' hAP B (Ne.symm hbo)
        rw [hhl0] at hT_par
        have hne' : pt (a, (B.toTernar hAP).plus a b) ≠ T b.1 := by
          rw [← hT_ob]; exact fun h => hne (T.injective h)
        have hparH := hAP.isParallel_trans ⟨_, _, hne', rfl⟩
          (B.horizLine_spec hAP b.1).1 B.isLine_horizAxis
          hT_par (B.horizLine_spec hAP b.1).2.2
        have heq : line (pt (a, (B.toTernar hAP).plus a b)) (T b.1) =
            B.horizLine hAP (pt (a, (B.toTernar hAP).plus a b)) :=
          parallelThrough_unique hAP B.isLine_horizAxis
            ⟨_, _, hne', rfl⟩ (refl_left _ _) hparH
        have hhl_eq : B.horizLine hAP (pt (a, (B.toTernar hAP).plus a b)) =
            B.horizLine hAP ((B.toTernar hAP).plus a b).1 :=
          B.horizLine_eq_of_mem hAP (B.fromCoord_spec hAP (a, (B.toTernar hAP).plus a b)).2
        rw [← hhl_eq, ← heq]; exact refl_right _ _
    exact (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
      (B.horizLine_spec hAP ((B.toTernar hAP).plus a b).1).1
      (B.not_isParallel_diag_horizLine hAP _)).unique
      ⟨hTb_diag, hTb_horiz⟩ ⟨((B.toTernar hAP).plus a b).2, (B.horizLine_spec hAP _).2.1⟩
  obtain ⟨Tx, hTx, hTxo⟩ := translationSpace_of_isThalesian hAffP hThP (B.oDiag hAP).1 x.1
  obtain ⟨Ty, hTy, hTyo⟩ := translationSpace_of_isThalesian hAffP hThP (B.oDiag hAP).1 y.1
  have hcomm_vec : vecAdd (funGraph Tx) (funGraph Ty) = vecAdd (funGraph Ty) (funGraph Tx) :=
    vecAdd_comm_of_isThalesian hAffP hThP
      (hTx.funGraph_isFunVector hAffP).1 (hTy.funGraph_isFunVector hAffP).1
  have hcomm_T : Tx * Ty = Ty * Tx := by
    ext p
    have h1 : (p, (Ty * Tx) p) ∈ funGraph (Ty * Tx) := rfl
    rw [funGraph_mul, ← vecAdd, hcomm_vec, vecAdd, ← funGraph_mul] at h1
    exact congrArg Subtype.val h1.symm
  apply Subtype.ext
  calc ((B.toTernar hAP).plus x y).1
      = Tx y.1 := (htra_plus x y Tx hTx hTxo).symm
    _ = (Tx * Ty) (B.oDiag hAP).1 := by rw [LinerEquiv.mul_apply, hTyo]
    _ = (Ty * Tx) (B.oDiag hAP).1 := by rw [hcomm_T]
    _ = Ty x.1 := by rw [LinerEquiv.mul_apply, hTxo]
    _ = ((B.toTernar hAP).plus y x).1 := htra_plus y x Ty hTy hTyo

end Liner
