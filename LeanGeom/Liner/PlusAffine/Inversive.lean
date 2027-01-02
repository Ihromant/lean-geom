import LeanGeom.Liner.PlusAffine.Invertible

/-!
# Inversive-Plus Affine Spaces (Chapter 36, §36.2)

Formalizes Definition 36.2.1, Theorem 36.2.2, and Corollary 36.2.3:
* `IsInversivePlus X` (Def 36.2.1)
* `inversivePlus_tfae` (Thm 36.2.2)
* `isCyclicSubgroupOp_plus_of_isInversivePlus_prime_order` (Cor 36.2.3)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Definition 36.2.1: An affine liner `X` is *inversive-plus* if for every line `D ⊂ X`,
points `a, d, α, δ ∈ D`, and points `b, c, β, γ ∈ X \ D`,
`((ab ∥ cd ∥ αβ ∥ γδ ∦ ac ∥ bd ∥ αγ ∥ βδ) ∧ (bβ ∥ D)) → cγ ∥ D`. -/
def IsInversivePlus (X : Type u) [Liner X] : Prop :=
  ∀ (D : Set X) (_hD : IsLine D) (a d α δ b c β γ : X),
    a ∈ D → d ∈ D → α ∈ D → δ ∈ D →
    b ∉ D → c ∉ D → β ∉ D → γ ∉ D →
    IsParallel (line a b) (line c d) →
    IsParallel (line c d) (line α β) →
    IsParallel (line α β) (line γ δ) →
    ¬ IsParallel (line γ δ) (line a c) →
    IsParallel (line a c) (line b d) →
    IsParallel (line b d) (line α γ) →
    IsParallel (line α γ) (line β δ) →
    IsSubparallel (line b β) D →
    IsSubparallel (line c γ) D

/-! ### Helper lemmas -/

private lemma isLoopOp_plus {P : Type u} [Liner P] (hAP : IsAffinePlane P) (B : AffineBase P) :
    IsLoopOp (B.toTernar hAP).plus (B.oDiag hAP) := by
  have h := (B.toTernar hAP).operations_properties.1
  exact ⟨fun x => (h.1 x).symm, fun a b => ⟨h.2.2 a b, h.2.1 a b⟩⟩

private lemma isSubparallel_subliner_iff {F : Set X} (hF : IsFlat F) (a b : F)
    {D : Set F} :
    IsSubparallel (line a b : Set F) D ↔
      IsSubparallel (line a.1 b.1 : Set X) (Subtype.val '' D) := by
  constructor
  · intro h x hx
    have hxF : x ∈ F := hF a.1 a.2 b.1 b.2 hx
    intro y hy
    have hyF : y ∈ F := hF a.1 a.2 b.1 b.2 hy
    have hy' : (⟨y, hyF⟩ : F) ∈ flatHull (insert (⟨x, hxF⟩ : F) D) := h ⟨x, hxF⟩ hx hy
    have hpre : IsFlat ((Subtype.val : F → X) ⁻¹' flatHull (insert x (Subtype.val '' D))) := by
      intro u hu v hv t ht
      exact isFlat_flatHull _ u.1 hu v.1 hv ht
    have hinc : insert (⟨x, hxF⟩ : F) D ⊆
        (Subtype.val : F → X) ⁻¹' flatHull (insert x (Subtype.val '' D)) := by
      intro u hu
      rcases hu with rfl | hu
      · exact subset_flatHull _ (Set.mem_insert _ _)
      · exact subset_flatHull _ (Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩)
    exact flatHull_minimal hpre hinc hy'
  · intro h x hx y hy
    have hy' : y.1 ∈ flatHull (insert x.1 (Subtype.val '' D)) := h x.1 hx hy
    have hflat : IsFlat (Subtype.val '' flatHull (insert x D)) := by
      intro u hu v hv t ht
      rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      exact ⟨⟨t, hF u'.1 u'.2 v'.1 v'.2 ht⟩, isFlat_flatHull _ u' hu' v' hv' ht, rfl⟩
    have hinc : insert x.1 (Subtype.val '' D) ⊆ Subtype.val '' flatHull (insert x D) := by
      intro u hu
      rcases hu with rfl | ⟨u', hu', rfl⟩
      · exact ⟨x, subset_flatHull _ (Set.mem_insert _ _), rfl⟩
      · exact ⟨u', subset_flatHull _ (Set.mem_insert_of_mem _ hu'), rfl⟩
    rcases flatHull_minimal hflat hinc hy' with ⟨w, hw, hwy⟩
    have : w = y := Subtype.ext hwy
    rwa [← this]

lemma IsInversivePlus.subliner_of_isFlat (hInv : IsInversivePlus X)
    {F : Set X} (hF : IsFlat F) : IsInversivePlus F := by
  intro D hD a d α δ b c β γ ha hd hα hδ hb hc hβ hγ h1 h2 h3 h4 h5 h6 h7 hbβ
  rcases hD with ⟨p, q, hpq, rfl⟩
  have hDX : IsLine (Subtype.val '' (line p q : Set F)) := by
    rw [val_image_line_of_isFlat hF p q]
    exact ⟨p.1, q.1, Subtype.coe_ne_coe.mpr hpq, rfl⟩
  have hmem : ∀ z : F, z ∈ (line p q : Set F) ↔ z.1 ∈ Subtype.val '' (line p q : Set F) := by
    intro z; exact ⟨fun hz => ⟨z, hz, rfl⟩, fun ⟨w, hw, h⟩ => Subtype.ext h ▸ hw⟩
  have hres := hInv (Subtype.val '' (line p q : Set F)) hDX
    a.1 d.1 α.1 δ.1 b.1 c.1 β.1 γ.1
    ((hmem a).mp ha) ((hmem d).mp hd) ((hmem α).mp hα) ((hmem δ).mp hδ)
    (fun h => hb ((hmem b).mpr h)) (fun h => hc ((hmem c).mpr h))
    (fun h => hβ ((hmem β).mpr h)) (fun h => hγ ((hmem γ).mpr h))
    ((isParallel_subliner_iff hF _ _ _ _).mp h1)
    ((isParallel_subliner_iff hF _ _ _ _).mp h2)
    ((isParallel_subliner_iff hF _ _ _ _).mp h3)
    (fun h => h4 ((isParallel_subliner_iff hF _ _ _ _).mpr h))
    ((isParallel_subliner_iff hF _ _ _ _).mp h5)
    ((isParallel_subliner_iff hF _ _ _ _).mp h6)
    ((isParallel_subliner_iff hF _ _ _ _).mp h7)
    ((isSubparallel_subliner_iff hF b β).mp hbβ)
  exact (isSubparallel_subliner_iff hF c γ).mpr hres

private lemma line_pt_eq_vertLine' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y₁ y₂ : B.diag hAP} (hy : y₁ ≠ y₂) :
    line ((B.coordChart hAP).symm (x, y₁)) ((B.coordChart hAP).symm (x, y₂)) =
      B.vertLine hAP x.1 := by
  have h1 := (B.fromCoord_spec hAP (x, y₁)).1
  have h2 := (B.fromCoord_spec hAP (x, y₂)).1
  have hne : (B.coordChart hAP).symm (x, y₁) ≠ (B.coordChart hAP).symm (x, y₂) := fun h =>
    hy (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2
  exact (B.vertLine_spec hAP x.1).1.line_eq h1 h2 hne

private lemma line_pt_eq_horizLine' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x₁ x₂ y : B.diag hAP} (hx : x₁ ≠ x₂) :
    line ((B.coordChart hAP).symm (x₁, y)) ((B.coordChart hAP).symm (x₂, y)) =
      B.horizLine hAP y.1 := by
  have h1 := (B.fromCoord_spec hAP (x₁, y)).2
  have h2 := (B.fromCoord_spec hAP (x₂, y)).2
  have hne : (B.coordChart hAP).symm (x₁, y) ≠ (B.coordChart hAP).symm (x₂, y) := fun h =>
    hx (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
  exact (B.horizLine_spec hAP y.1).1.line_eq h1 h2 hne

private lemma isParallel_vertLine' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.vertLine hAP p) (B.vertLine hAP q) :=
  hAP.isParallel_trans (B.vertLine_spec hAP p).1 B.isLine_vertAxis (B.vertLine_spec hAP q).1
    (B.vertLine_spec hAP p).2.2 (isParallel_symm (B.vertLine_spec hAP q).2.2)

private lemma isParallel_horizLine' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.horizLine hAP p) (B.horizLine hAP q) :=
  hAP.isParallel_trans (B.horizLine_spec hAP p).1 B.isLine_horizAxis (B.horizLine_spec hAP q).1
    (B.horizLine_spec hAP p).2.2 (isParallel_symm (B.horizLine_spec hAP q).2.2)

private lemma isParallel_of_isSubparallel_line' {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    {p q : P} (hpq : p ≠ q) {D : Set P} (hD : IsLine D)
    (hsub : IsSubparallel (line p q) D) : IsParallel (line p q) D := by
  have hL : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  have hrkL : rank (line p q) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hrkD : rank D = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hD |>.2
  exact ⟨hsub, (isSubparallel_comm_of_rank_eq hAP.isKRanked_three (by norm_num)
    (isFlat_line p q) (isFlat_of_isLine hD) (hrkL.trans hrkD.symm)
    (by rw [hrkD]; norm_num)).mp hsub⟩

private lemma pt_not_mem_diag_of_ne {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y : B.diag hAP} (hxy : x ≠ y) :
    (B.coordChart hAP).symm (x, y) ∉ B.diag hAP := by
  intro hmem
  have h1 := B.coordChart_diag hAP ⟨(B.coordChart hAP).symm (x, y), hmem⟩
  rw [(B.coordChart hAP).apply_symm_apply] at h1
  exact hxy ((Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm)

/-! ### Core implications for Theorem 36.2.2 -/

/-- `(1) → (4)` of Theorem 36.2.2 via Proposition 35.1.2. -/
private lemma isRightInversive_plus_of_isInversivePlus {P : Type u} [Liner P]
    (hAP : IsAffinePlane P) (hInvP : IsInversivePlus P) (B : AffineBase P) :
    IsRightInversiveOp (B.toTernar hAP).plus := by
  refine ((plus_isRightInversive_tfae hAP B).out 1 2).mpr ?_
  intro x s t hsub
  let o := B.oDiag hAP
  let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
  have hpt_diag : ∀ z : B.diag hAP, pt (z, z) = z.1 := fun z =>
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP z).symm
  by_cases hxo : x = o
  · subst hxo
    have hst : s = t := by
      have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
      have hmem : pt (s, t) ∈ B.diag hAP :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
          ⟨pt (o, o), refl_left _ _, h0⟩).mp hsub (refl_right _ _)
      by_contra hne; exact pt_not_mem_diag_of_ne hAP B hne hmem
    subst hst
    exact isSubparallel_of_subset (isFlat_of_isLine (B.isLine_diag hAP)
      (pt (o, o)) (by rw [hpt_diag]; exact o.2) (pt (s, s)) (by rw [hpt_diag]; exact s.2))
  by_cases hst : s = t
  · subst hst
    have h0 : pt (s, s) ∈ B.diag hAP := by rw [hpt_diag]; exact s.2
    have hmem : pt (o, x) ∈ B.diag hAP :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
        ⟨pt (s, s), refl_right _ _, h0⟩).mp hsub (refl_left _ _)
    exact absurd hmem (pt_not_mem_diag_of_ne hAP B (Ne.symm hxo))
  have ha : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
  have hd : pt (x, x) ∈ B.diag hAP := by rw [hpt_diag]; exact x.2
  have hα : pt (s, s) ∈ B.diag hAP := by rw [hpt_diag]; exact s.2
  have hδ : pt (t, t) ∈ B.diag hAP := by rw [hpt_diag]; exact t.2
  have hb : pt (o, x) ∉ B.diag hAP := pt_not_mem_diag_of_ne hAP B (Ne.symm hxo)
  have hc : pt (x, o) ∉ B.diag hAP := pt_not_mem_diag_of_ne hAP B hxo
  have hβ : pt (s, t) ∉ B.diag hAP := pt_not_mem_diag_of_ne hAP B hst
  have hγ : pt (t, s) ∉ B.diag hAP := pt_not_mem_diag_of_ne hAP B (Ne.symm hst)
  have hab : line (pt (o, o)) (pt (o, x)) = B.vertLine hAP o.1 :=
    line_pt_eq_vertLine' hAP B (Ne.symm hxo)
  have hcd : line (pt (x, o)) (pt (x, x)) = B.vertLine hAP x.1 :=
    line_pt_eq_vertLine' hAP B (Ne.symm hxo)
  have hαβ : line (pt (s, s)) (pt (s, t)) = B.vertLine hAP s.1 :=
    line_pt_eq_vertLine' hAP B hst
  have hγδ : line (pt (t, s)) (pt (t, t)) = B.vertLine hAP t.1 :=
    line_pt_eq_vertLine' hAP B hst
  have hac : line (pt (o, o)) (pt (x, o)) = B.horizLine hAP o.1 :=
    line_pt_eq_horizLine' hAP B (Ne.symm hxo)
  have hbd : line (pt (o, x)) (pt (x, x)) = B.horizLine hAP x.1 :=
    line_pt_eq_horizLine' hAP B (Ne.symm hxo)
  have hαγ : line (pt (s, s)) (pt (t, s)) = B.horizLine hAP s.1 :=
    line_pt_eq_horizLine' hAP B hst
  have hβδ : line (pt (s, t)) (pt (t, t)) = B.horizLine hAP t.1 :=
    line_pt_eq_horizLine' hAP B hst
  exact hInvP (B.diag hAP) (B.isLine_diag hAP)
    (pt (o, o)) (pt (x, x)) (pt (s, s)) (pt (t, t))
    (pt (o, x)) (pt (x, o)) (pt (s, t)) (pt (t, s))
    ha hd hα hδ hb hc hβ hγ
    (by rw [hab, hcd]; exact isParallel_vertLine' hAP B o.1 x.1)
    (by rw [hcd, hαβ]; exact isParallel_vertLine' hAP B x.1 s.1)
    (by rw [hαβ, hγδ]; exact isParallel_vertLine' hAP B s.1 t.1)
    (by rw [hγδ, hac]; exact B.not_isParallel_vertLine_horizLine hAP t.1 o.1)
    (by rw [hac, hbd]; exact isParallel_horizLine' hAP B o.1 x.1)
    (by rw [hbd, hαγ]; exact isParallel_horizLine' hAP B x.1 s.1)
    (by rw [hαγ, hβδ]; exact isParallel_horizLine' hAP B s.1 t.1)
    hsub

/-- `(4) → (1)` of Theorem 36.2.2 via Proposition 35.1.2. -/
private lemma isInversivePlus_of_forall_isRightInversive (hAffSp : IsAffineSpace X)
    (hall : ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus) :
    IsInversivePlus X := by
  intro D hD a d α δ b c β γ ha hd hα hδ hb hc hβ hγ h1 h2 h3 h4 h5 h6 h7 hbβ
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
  have hac_ne : a ≠ c := fun h => hc (h ▸ ha)
  have hcd_ne : c ≠ d := fun h => hc (h.symm ▸ hd)
  have hbd_ne : b ≠ d := fun h => hb (h.symm ▸ hd)
  have hαβ_ne : α ≠ β := fun h => hβ (h ▸ hα)
  have hγδ_ne : γ ≠ δ := fun h => hγ (h.symm ▸ hδ)
  have hαγ_ne : α ≠ γ := fun h => hγ (h ▸ hα)
  have hβδ_ne : β ≠ δ := fun h => hβ (h.symm ▸ hδ)
  have hnot_ab_ac : ¬ IsParallel (line a b) (line a c) := by
    intro hp
    have h_ab_γδ := isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3
    exact h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line γ δ) (isFlat_line a b) (isFlat_line a c) (isParallel_symm h_ab_γδ) hp)
  have hc_not_ab : c ∉ line a b := by
    intro hcm
    exact hnot_ab_ac ((line_eq_of_mem (refl_left a b) hcm hac_ne).symm ▸ isParallel_refl _)
  have htri : IsTriangle c a b := by
    have hP : IsPlane (flatHull (insert c (line a b))) :=
      isPlane_flatHull_insert ⟨a, b, hab_ne, rfl⟩ hc_not_ab
    have hset : flatHull ({c, a, b} : Set X) = flatHull (insert c (line a b)) := by
      rw [← flatHull_pair a b, flatHull_insert_flatHull]
    unfold IsTriangle
    rw [← rank_flatHull, hset]
    exact hP.2
  let P : Set X := flatHull ({c, a, b} : Set X)
  have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hcP : c ∈ P := subset_flatHull _ (by simp)
  have haP : a ∈ P := subset_flatHull _ (by simp)
  have hbP : b ∈ P := subset_flatHull _ (by simp)
  have hdP : d ∈ P := by
    have hsub : line c d ⊆ flatHull (insert c (line a b)) :=
      (isParallel_symm h1).1 c (refl_left _ _)
    have hsub2 : flatHull (insert c (line a b)) ⊆ P :=
      flatHull_minimal hP.1 (Set.insert_subset hcP (hP.1 a haP b hbP))
    exact hsub2 (hsub (refl_right _ _))
  have had_ne : a ≠ d := by
    intro heq; subst heq
    have hcb_eq : line a b = line c a :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line c a)
        ⟨a, refl_left _ _, refl_right _ _⟩).mp h1
    exact hnot_ab_ac (by rw [hcb_eq, line_comm]; exact isParallel_refl _)
  have hD_eq : D = line a d := (hD.line_eq ha hd had_ne).symm
  have hDP : D ⊆ P := hD_eq ▸ hP.1 a haP d hdP
  have hαP : α ∈ P := hDP hα
  have hδP : δ ∈ P := hDP hδ
  have hβP : β ∈ P := by
    have hsub : line α β ⊆ flatHull (insert α (line a b)) :=
      (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2)).1 α (refl_left _ _)
    have hsub2 : flatHull (insert α (line a b)) ⊆ P :=
      flatHull_minimal hP.1 (Set.insert_subset hαP (hP.1 a haP b hbP))
    exact hsub2 (hsub (refl_right _ _))
  have hγP : γ ∈ P := by
    have hsub : line α γ ⊆ flatHull (insert α (line a c)) :=
      (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a c) (isFlat_line b d) (isFlat_line α γ) h5 h6)).1 α (refl_left _ _)
    have hsub2 : flatHull (insert α (line a c)) ⊆ P :=
      flatHull_minimal hP.1 (Set.insert_subset hαP (hP.1 a haP c hcP))
    exact hsub2 (hsub (refl_right _ _))
  -- Build affine base B = cab in P
  have htriP : IsTriangle (⟨c, hcP⟩ : P) ⟨a, haP⟩ ⟨b, hbP⟩ := by
    have hEx : HasKExchange X (rank P) := by
      rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp h3rk
    have hPl : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
    have hgen : flatHull ({⟨c, hcP⟩, ⟨a, haP⟩, ⟨b, hbP⟩} : Set P) = Set.univ := by
      ext ⟨z, hz⟩; simp only [Set.mem_univ, iff_true]
      have hflat : IsFlat (Subtype.val '' flatHull ({⟨c, hcP⟩, ⟨a, haP⟩, ⟨b, hbP⟩} : Set P)) := by
        intro u hu v hv t ht
        rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
        exact ⟨⟨t, hP.1 u'.1 u'.2 v'.1 v'.2 ht⟩, isFlat_flatHull _ u' hu' v' hv' ht, rfl⟩
      have hsub : ({c, a, b} : Set X) ⊆
          Subtype.val '' flatHull ({⟨c, hcP⟩, ⟨a, haP⟩, ⟨b, hbP⟩} : Set P) := by
        intro w hw; rcases hw with rfl | rfl | rfl
        · exact ⟨⟨w, hcP⟩, subset_flatHull _ (by simp), rfl⟩
        · exact ⟨⟨w, haP⟩, subset_flatHull _ (by simp), rfl⟩
        · exact ⟨⟨w, hbP⟩, subset_flatHull _ (by simp), rfl⟩
      rcases flatHull_minimal hflat hsub hz with ⟨w, hw, hwz⟩
      have : w = ⟨z, hz⟩ := Subtype.ext hwz; rwa [← this]
    unfold IsTriangle; rw [← rank_flatHull, hgen, hPl]
  let B : AffineBase P := ⟨⟨c, hcP⟩, ⟨a, haP⟩, ⟨b, hbP⟩, htriP⟩
  have hd_diunit : (⟨d, hdP⟩ : P) = B.diunit hAP := by
    refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
    refine ⟨(isParallel_subliner_iff hP.1 B.u B.o B.w ⟨d, hdP⟩).mpr
      (by rw [line_comm c a]; exact h5),
      ?_, (isParallel_subliner_iff hP.1 B.o B.w B.u ⟨d, hdP⟩).mpr h1, ?_⟩
    · intro heq
      have hmem : B.w ∈ line B.u B.o := heq.symm ▸ refl_left B.w ⟨d, hdP⟩
      exact hc_not_ab (mem_line_left_of_mem hmem hab_ne)
    · intro heq
      have hmem : B.u ∈ line B.o B.w := heq.symm ▸ refl_left B.u ⟨d, hdP⟩
      exact hc_not_ab hmem
  have hdiag_val : Subtype.val '' (B.diag hAP) = D := by
    change Subtype.val '' (line B.o (B.diunit hAP) : Set P) = D
    rw [← hd_diunit, val_image_line_of_isFlat hP.1, hD_eq]
  have hαD : (⟨α, hαP⟩ : P) ∈ B.diag hAP := by
    change α ∈ line a (B.diunit hAP).1; rw [← hd_diunit, ← hD_eq]; exact hα
  have hδD : (⟨δ, hδP⟩ : P) ∈ B.diag hAP := by
    change δ ∈ line a (B.diunit hAP).1; rw [← hd_diunit, ← hD_eq]; exact hδ
  let αD : B.diag hAP := ⟨⟨α, hαP⟩, hαD⟩
  let δD : B.diag hAP := ⟨⟨δ, hδP⟩, hδD⟩
  have hb_coord : (⟨b, hbP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) :=
    ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm).symm
  have hc_coord : (⟨c, hcP⟩ : P) = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) :=
    ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_u hAP).symm).symm
  have hβ_coord : (⟨β, hβP⟩ : P) = (B.coordChart hAP).symm (αD, δD) := by
    apply (B.coordChart hAP).injective
    rw [(B.coordChart hAP).apply_symm_apply]
    ext
    · change (B.coordX hAP ⟨β, hβP⟩).1.1 = α
      have h1' : B.coordX hAP ⟨β, hβP⟩ = αD := by
        rw [B.coordX_eq_iff]
        have hpar : IsParallel (line (⟨α, hαP⟩ : P) ⟨β, hβP⟩) (line B.o B.w) :=
          (isParallel_subliner_iff hP.1 _ _ _ _).mpr
            (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2))
        have hvl : line (⟨α, hαP⟩ : P) ⟨β, hβP⟩ = B.vertLine hAP ⟨β, hβP⟩ :=
          parallelThrough_unique hAP B.isLine_vertAxis
          ⟨⟨α, hαP⟩, ⟨β, hβP⟩, Subtype.coe_ne_coe.mp hαβ_ne, rfl⟩ (refl_right _ _) hpar
        rw [← hvl]; exact refl_left _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h1'
    · change (B.coordY hAP ⟨β, hβP⟩).1.1 = δ
      have h2' : B.coordY hAP ⟨β, hβP⟩ = δD := by
        rw [B.coordY_eq_iff]
        have hpar : IsParallel (line (⟨β, hβP⟩ : P) ⟨δ, hδP⟩) (line B.o B.u) :=
          (isParallel_subliner_iff hP.1 _ _ _ _).mpr
            (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a c) (isFlat_line α γ) (isFlat_line β δ)
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a c) (isFlat_line b d) (isFlat_line α γ) h5 h6) h7))
        have hhl : line (⟨β, hβP⟩ : P) ⟨δ, hδP⟩ = B.horizLine hAP ⟨β, hβP⟩ :=
          parallelThrough_unique hAP B.isLine_horizAxis
            ⟨⟨β, hβP⟩, ⟨δ, hδP⟩, Subtype.coe_ne_coe.mp hβδ_ne, rfl⟩ (refl_left _ _) hpar
        rw [← hhl]; exact refl_right _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h2'
  have hγ_coord : (⟨γ, hγP⟩ : P) = (B.coordChart hAP).symm (δD, αD) := by
    apply (B.coordChart hAP).injective
    rw [(B.coordChart hAP).apply_symm_apply]
    ext
    · change (B.coordX hAP ⟨γ, hγP⟩).1.1 = δ
      have h1' : B.coordX hAP ⟨γ, hγP⟩ = δD := by
        rw [B.coordX_eq_iff]
        have hpar : IsParallel (line (⟨γ, hγP⟩ : P) ⟨δ, hδP⟩) (line B.o B.w) :=
          (isParallel_subliner_iff hP.1 _ _ _ _).mpr
            (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
              (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3))
        have hvl : line (⟨γ, hγP⟩ : P) ⟨δ, hδP⟩ = B.vertLine hAP ⟨γ, hγP⟩ :=
          parallelThrough_unique hAP B.isLine_vertAxis
            ⟨⟨γ, hγP⟩, ⟨δ, hδP⟩, Subtype.coe_ne_coe.mp hγδ_ne, rfl⟩ (refl_left _ _) hpar
        rw [← hvl]; exact refl_right _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h1'
    · change (B.coordY hAP ⟨γ, hγP⟩).1.1 = α
      have h2' : B.coordY hAP ⟨γ, hγP⟩ = αD := by
        rw [B.coordY_eq_iff]
        have hpar : IsParallel (line (⟨α, hαP⟩ : P) ⟨γ, hγP⟩) (line B.o B.u) :=
          (isParallel_subliner_iff hP.1 _ _ _ _).mpr
            (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a c) (isFlat_line b d) (isFlat_line α γ) h5 h6))
        have hhl : line (⟨α, hαP⟩ : P) ⟨γ, hγP⟩ = B.horizLine hAP ⟨γ, hγP⟩ :=
          parallelThrough_unique hAP B.isLine_horizAxis
            ⟨⟨α, hαP⟩, ⟨γ, hγP⟩, Subtype.coe_ne_coe.mp hαγ_ne, rfl⟩ (refl_right _ _) hpar
        rw [← hhl]; exact refl_left _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h2'
  have hbβP : IsSubparallel (line (⟨b, hbP⟩ : P) ⟨β, hβP⟩) (B.diag hAP) :=
    (isSubparallel_subliner_iff hP.1 ⟨b, hbP⟩ ⟨β, hβP⟩).mpr (hdiag_val.symm ▸ hbβ)
  have hRI : ∀ x s t : B.diag hAP,
      IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
        ((B.coordChart hAP).symm (s, t))) (B.diag hAP) →
      IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))
        ((B.coordChart hAP).symm (t, s))) (B.diag hAP) :=
    ((plus_isRightInversive_tfae hAP B).out 1 2).mp (hall P hP B)
  have hconc := hRI (B.eDiag hAP) αD δD (by rw [← hb_coord, ← hβ_coord]; exact hbβP)
  rw [← hc_coord, ← hγ_coord] at hconc
  exact hdiag_val ▸ (isSubparallel_subliner_iff hP.1 ⟨c, hcP⟩ ⟨γ, hγP⟩).mp hconc

/-- `(1) → (3)` of Theorem 36.2.2 via Proposition 35.1.3. -/
private lemma isLeftInversive_plus_of_isInversivePlus {P : Type u} [Liner P]
    (hAP : IsAffinePlane P) (hInvP : IsInversivePlus P) (B : AffineBase P) :
    IsLeftInversiveOp (B.toTernar hAP).plus := by
  refine ((plus_isLeftInversive_tfae hAP B).out 1 2).mpr ?_
  intro x y z s hxy hzs
  let o := B.oDiag hAP
  let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
  have hpt_diag : ∀ w : B.diag hAP, pt (w, w) = w.1 := fun w =>
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP w).symm
  by_cases hxo : x = o
  · subst hxo
    have hyo : y = o := by
      have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
      have hmem : pt (o, y) ∈ B.diag hAP :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
          ⟨pt (o, o), refl_left _ _, h0⟩).mp hxy (refl_right _ _)
      by_contra hne; exact pt_not_mem_diag_of_ne hAP B (Ne.symm hne) hmem
    subst hyo
    have hzs_eq : z = s := by
      by_contra hne
      have hpar := isParallel_of_isSubparallel_line' hAP
        (fun h => hne (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2)
        (B.isLine_diag hAP) hzs
      rw [line_pt_eq_vertLine' hAP B hne] at hpar
      exact B.not_isParallel_diag_vertLine hAP o.1 (isParallel_symm hpar)
    subst hzs_eq
    rw [line_self]
    intro p hp q hq
    rw [Set.mem_singleton_iff] at hp hq
    subst hp hq
    exact subset_flatHull _ (Set.mem_insert _ _)
  have hyo : y ≠ o := by
    intro h; subst h
    have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
    have hmem : pt (x, o) ∈ B.diag hAP :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
        ⟨pt (o, o), refl_right _ _, h0⟩).mp hxy (refl_left _ _)
    exact pt_not_mem_diag_of_ne hAP B hxo hmem
  have hzs_ne : z ≠ s := by
    intro h; subst h
    have hpar := isParallel_of_isSubparallel_line' hAP
      (fun h => hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm)
      (B.isLine_diag hAP) hzs
    rw [line_pt_eq_horizLine' hAP B (Ne.symm hyo)] at hpar
    exact B.not_isParallel_diag_horizLine hAP z.1 (isParallel_symm hpar)
  let V := B.vertLine hAP o.1
  have hV : IsLine V := (B.vertLine_spec hAP o.1).1
  have hmemV : ∀ u v : B.diag hAP, pt (u, v) ∈ V ↔ u = o := by
    intro u v
    constructor
    · intro hm
      have hcx : B.coordX hAP (pt (u, v)) = u :=
        (Prod.mk.inj ((B.coordChart hAP).apply_symm_apply (u, v))).1
      have hvl : B.vertLine hAP (pt (u, v)) = V := B.vertLine_eq_of_mem hAP hm
      have ho_mem : o.1 ∈ B.vertLine hAP (pt (u, v)) := by
        rw [hvl]; exact (B.vertLine_spec hAP o.1).2.1
      exact hcx.symm.trans ((B.coordX_eq_iff hAP (pt (u, v)) o).mpr ho_mem)
    · rintro rfl; exact (B.fromCoord_spec hAP (o, v)).1
  let L_os := parallelThrough hAP (B.isLine_diag hAP) (pt (o, s))
  have hL_os_spec := parallelThrough_spec hAP (B.isLine_diag hAP) (pt (o, s))
  have hnot_par : ¬ IsParallel L_os (B.horizLine hAP z.1) := fun hp =>
    B.not_isParallel_diag_horizLine hAP z.1
      (hAP.isParallel_trans (B.isLine_diag hAP) hL_os_spec.1 (B.horizLine_spec hAP z.1).1
        (isParallel_symm hL_os_spec.2.2) hp)
  obtain ⟨γ, ⟨hγL, hγH⟩, _⟩ :=
    hAP.existsUnique_inter_of_not_isParallel hL_os_spec.1 (B.horizLine_spec hAP z.1).1 hnot_par
  have hγ_not_V : γ ∉ V := by
    intro hγV
    have hγ_eq : γ = pt (o, z) :=
      (hAP.existsUnique_inter_of_not_isParallel hV (B.horizLine_spec hAP z.1).1
        (B.not_isParallel_vertLine_horizLine hAP o.1 z.1)).unique
        ⟨hγV, hγH⟩ (B.fromCoord_spec hAP (o, z))
    have hpar : IsParallel (line (pt (o, z)) (pt (o, s))) (B.diag hAP) := by
      have heq : line (pt (o, z)) (pt (o, s)) = L_os :=
        hL_os_spec.1.line_eq (hγ_eq ▸ hγL) hL_os_spec.2.1
          (fun h => hzs_ne (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2)
      rw [heq]; exact hL_os_spec.2.2
    rw [line_pt_eq_vertLine' hAP B hzs_ne] at hpar
    exact B.not_isParallel_diag_vertLine hAP o.1 (isParallel_symm hpar)
  have hγ_ne_oz : γ ≠ pt (o, z) := fun h => hγ_not_V (h ▸ (hmemV o z).mpr rfl)
  have hγ_ne_os : γ ≠ pt (o, s) := fun h => hγ_not_V (h ▸ (hmemV o s).mpr rfl)
  have hab : line (pt (o, o)) (pt (y, y)) = B.diag hAP := by
    rw [hpt_diag o, hpt_diag y]
    exact (B.isLine_diag hAP).line_eq o.2 y.2 (Subtype.coe_ne_coe.mpr hyo.symm)
  have hcd : IsParallel (line (pt (x, o)) (pt (o, y))) (B.diag hAP) :=
    isParallel_of_isSubparallel_line' hAP
      (fun h => hxo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1)
      (B.isLine_diag hAP) hxy
  have hαβ : IsParallel (line (pt (o, z)) (pt (y, s))) (B.diag hAP) :=
    isParallel_of_isSubparallel_line' hAP
      (fun h => hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm)
      (B.isLine_diag hAP) hzs
  have hγδ : IsParallel (line γ (pt (o, s))) (B.diag hAP) := by
    have heq : line γ (pt (o, s)) = L_os :=
      hL_os_spec.1.line_eq hγL hL_os_spec.2.1 hγ_ne_os
    rw [heq]; exact hL_os_spec.2.2
  have hac : line (pt (o, o)) (pt (x, o)) = B.horizLine hAP o.1 :=
    line_pt_eq_horizLine' hAP B (Ne.symm hxo)
  have hbd : line (pt (y, y)) (pt (o, y)) = B.horizLine hAP y.1 :=
    line_pt_eq_horizLine' hAP B hyo
  have hαγ : line (pt (o, z)) γ = B.horizLine hAP z.1 :=
    (B.horizLine_spec hAP z.1).1.line_eq (B.fromCoord_spec hAP (o, z)).2 hγH hγ_ne_oz.symm
  have hβδ : line (pt (y, s)) (pt (o, s)) = B.horizLine hAP s.1 :=
    line_pt_eq_horizLine' hAP B hyo
  have hbβ : IsSubparallel (line (pt (y, y)) (pt (y, s))) V := by
    by_cases hys : y = s
    · subst hys; rw [line_self]
      intro p hp q hq
      rw [Set.mem_singleton_iff] at hp hq
      subst hp hq
      exact subset_flatHull _ (Set.mem_insert _ _)
    · rw [line_pt_eq_vertLine' hAP B hys]
      exact (isParallel_vertLine' hAP B y.1 o.1).1
  have hcγ := hInvP V hV
    (pt (o, o)) (pt (o, y)) (pt (o, z)) (pt (o, s))
    (pt (y, y)) (pt (x, o)) (pt (y, s)) γ
    ((hmemV o o).mpr rfl) ((hmemV o y).mpr rfl) ((hmemV o z).mpr rfl) ((hmemV o s).mpr rfl)
    (fun h => hyo ((hmemV y y).mp h)) (fun h => hxo ((hmemV x o).mp h))
    (fun h => hyo ((hmemV y s).mp h)) hγ_not_V
    (by rw [hab]; exact isParallel_symm hcd)
    (hAP.isParallel_trans ⟨_, _, fun h => hxo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1,
      rfl⟩ (B.isLine_diag hAP)
      ⟨_, _, fun h => hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm, rfl⟩
      hcd (isParallel_symm hαβ))
    (hAP.isParallel_trans
      ⟨_, _, fun h => hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm, rfl⟩
      (B.isLine_diag hAP) ⟨_, _, hγ_ne_os, rfl⟩ hαβ (isParallel_symm hγδ))
    (by
      rw [hac]
      intro hp
      exact B.not_isParallel_diag_horizLine hAP o.1
        (hAP.isParallel_trans (B.isLine_diag hAP) ⟨_, _, hγ_ne_os, rfl⟩
          (B.horizLine_spec hAP o.1).1 (isParallel_symm hγδ) hp))
    (by rw [hac, hbd]; exact isParallel_horizLine' hAP B o.1 y.1)
    (by rw [hbd, hαγ]; exact isParallel_horizLine' hAP B y.1 z.1)
    (by rw [hαγ, hβδ]; exact isParallel_horizLine' hAP B z.1 s.1)
    hbβ
  have hγ_vert : γ ∈ B.vertLine hAP x.1 := by
    by_cases h_eq : pt (x, o) = γ
    · rw [← h_eq]; exact (B.fromCoord_spec hAP (x, o)).1
    · have hpar := isParallel_of_isSubparallel_line' hAP h_eq hV hcγ
      have hparV := hAP.isParallel_trans ⟨_, _, h_eq, rfl⟩ hV B.isLine_vertAxis
        hpar (B.vertLine_spec hAP o.1).2.2
      have heq : line (pt (x, o)) γ = B.vertLine hAP (pt (x, o)) :=
        parallelThrough_unique hAP B.isLine_vertAxis ⟨_, _, h_eq, rfl⟩
          (refl_left _ _) hparV
      have hvl_eq : B.vertLine hAP (pt (x, o)) = B.vertLine hAP x.1 :=
        B.vertLine_eq_of_mem hAP (B.fromCoord_spec hAP (x, o)).1
      rw [← hvl_eq, ← heq]; exact refl_right _ _
  have hγ_eq : γ = pt (x, z) :=
    (hAP.existsUnique_inter_of_not_isParallel (B.vertLine_spec hAP x.1).1
      (B.horizLine_spec hAP z.1).1 (B.not_isParallel_vertLine_horizLine hAP x.1 z.1)).unique
      ⟨hγ_vert, hγH⟩ (B.fromCoord_spec hAP (x, z))
  change IsSubparallel (line (pt (o, s)) (pt (x, z))) (B.diag hAP)
  rw [line_comm, ← hγ_eq]
  exact hγδ.1

/-- `(3) → (1)` of Theorem 36.2.2 via Proposition 35.1.3. -/
private lemma isInversivePlus_of_forall_isLeftInversive (hAffSp : IsAffineSpace X)
    (hall : ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus) :
    IsInversivePlus X := by
  intro D hD a d α δ b c β γ ha hd hα hδ hb hc hβ hγ h1 h2 h3 h4 h5 h6 h7 hbβ
  have hPA := hAffSp.isProaffine
  have hReg := hAffSp.isRegular
  have h3rk := hAffSp.isKRanked_three
  have hab_ne : a ≠ b := fun h => hb (h ▸ ha)
  have hac_ne : a ≠ c := fun h => hc (h ▸ ha)
  have hcd_ne : c ≠ d := fun h => hc (h.symm ▸ hd)
  have hbd_ne : b ≠ d := fun h => hb (h.symm ▸ hd)
  have hαβ_ne : α ≠ β := fun h => hβ (h ▸ hα)
  have hγδ_ne : γ ≠ δ := fun h => hγ (h.symm ▸ hδ)
  have hαγ_ne : α ≠ γ := fun h => hγ (h ▸ hα)
  have hβδ_ne : β ≠ δ := fun h => hβ (h.symm ▸ hδ)
  have hnot_ab_ac : ¬ IsParallel (line a b) (line a c) := by
    intro hp
    have h_ab_γδ := isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
      (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3
    exact h4 (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_line γ δ) (isFlat_line a b) (isFlat_line a c) (isParallel_symm h_ab_γδ) hp)
  have hc_not_ab : c ∉ line a b := by
    intro hcm
    exact hnot_ab_ac ((line_eq_of_mem (refl_left a b) hcm hac_ne).symm ▸ isParallel_refl _)
  have had_ne : a ≠ d := by
    intro heq; subst heq
    have hcb_eq : line a b = line c a :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line c a)
        ⟨a, refl_left _ _, refl_right _ _⟩).mp h1
    exact hnot_ab_ac (by rw [hcb_eq, line_comm]; exact isParallel_refl _)
  have hD_eq : D = line a d := (hD.line_eq ha hd had_ne).symm
  have htri_bad : IsTriangle b a d := by
    have hb_not_D : b ∉ line a d := hD_eq ▸ hb
    have hP : IsPlane (flatHull (insert b (line a d))) :=
      isPlane_flatHull_insert ⟨a, d, had_ne, rfl⟩ hb_not_D
    have hset : flatHull ({b, a, d} : Set X) = flatHull (insert b (line a d)) := by
      rw [← flatHull_pair a d, flatHull_insert_flatHull]
    unfold IsTriangle; rw [← rank_flatHull, hset]; exact hP.2
  let P : Set X := flatHull ({b, a, d} : Set X)
  have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri_bad⟩
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hbP : b ∈ P := subset_flatHull _ (by simp)
  have haP : a ∈ P := subset_flatHull _ (by simp)
  have hdP : d ∈ P := subset_flatHull _ (by simp)
  have hDP : D ⊆ P := hD_eq ▸ hP.1 a haP d hdP
  have hαP : α ∈ P := hDP hα
  have hδP : δ ∈ P := hDP hδ
  have hcP : c ∈ P := by
    have hsub : line c d ⊆ flatHull (insert d (line a b)) :=
      (isParallel_symm h1).1 d (refl_right _ _)
    exact flatHull_minimal hP.1 (Set.insert_subset hdP (hP.1 a haP b hbP)) (hsub (refl_left _ _))
  have hβP : β ∈ P := by
    have hsub : line α β ⊆ flatHull (insert α (line a b)) :=
      (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2)).1 α (refl_left _ _)
    exact flatHull_minimal hP.1 (Set.insert_subset hαP (hP.1 a haP b hbP)) (hsub (refl_right _ _))
  have hγP : γ ∈ P := by
    have hsub : line α γ ⊆ flatHull (insert α (line a c)) :=
      (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a c) (isFlat_line b d) (isFlat_line α γ) h5 h6)).1 α (refl_left _ _)
    exact flatHull_minimal hP.1 (Set.insert_subset hαP (hP.1 a haP c hcP)) (hsub (refl_right _ _))
  -- Construct u ∈ P completing parallelogram with o = a, w = d, e = b
  have htri_bd : IsTriangle (⟨a, haP⟩ : P) ⟨d, hdP⟩ ⟨b, hbP⟩ := by
    have hEx : HasKExchange X (rank P) := by
      rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp h3rk
    have hPl : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
    have hgen : flatHull ({⟨a, haP⟩, ⟨d, hdP⟩, ⟨b, hbP⟩} : Set P) = Set.univ := by
      ext ⟨z, hz⟩; simp only [Set.mem_univ, iff_true]
      have hflat : IsFlat (Subtype.val '' flatHull ({⟨a, haP⟩, ⟨d, hdP⟩, ⟨b, hbP⟩} : Set P)) := by
        intro u hu v hv t ht
        rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
        exact ⟨⟨t, hP.1 u'.1 u'.2 v'.1 v'.2 ht⟩, isFlat_flatHull _ u' hu' v' hv' ht, rfl⟩
      have hsub : ({b, a, d} : Set X) ⊆
          Subtype.val '' flatHull ({⟨a, haP⟩, ⟨d, hdP⟩, ⟨b, hbP⟩} : Set P) := by
        intro w hw; rcases hw with rfl | rfl | rfl
        · exact ⟨⟨w, hbP⟩, subset_flatHull _ (by simp), rfl⟩
        · exact ⟨⟨w, haP⟩, subset_flatHull _ (by simp), rfl⟩
        · exact ⟨⟨w, hdP⟩, subset_flatHull _ (by simp), rfl⟩
      rcases flatHull_minimal hflat hsub hz with ⟨w, hw, hwz⟩
      have : w = ⟨z, hz⟩ := Subtype.ext hwz; rwa [← this]
    unfold IsTriangle; rw [← rank_flatHull, hgen, hPl]
  obtain ⟨uP, huP_para, _⟩ :=
    (isPlayfair_iff_unique_parallelogram.mp hAP.isPlayfair).2.2 ⟨b, hbP⟩ ⟨d, hdP⟩ ⟨a, haP⟩
      (by
        unfold IsTriangle at htri_bd ⊢
        have : ({⟨b, hbP⟩, ⟨d, hdP⟩, ⟨a, haP⟩} : Set P) = {⟨a, haP⟩, ⟨d, hdP⟩, ⟨b, hbP⟩} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [this]; exact htri_bd)
  let B : AffineBase P := ⟨uP, ⟨a, haP⟩, ⟨d, hdP⟩, huP_para.dcba.isTriangle_abc⟩
  have hb_diunit : (⟨b, hbP⟩ : P) = B.diunit hAP :=
    (B.existsUnique_diunit hAP).unique huP_para.dcba (B.isParallelogram_diunit hAP)
  -- Coordinate identifications in B = uP a d (with diag = line a b, vertAxis = D = line a d)
  have hV_eq : Subtype.val '' (line B.o B.w : Set P) = D := by
    rw [val_image_line_of_isFlat hP.1, hD_eq]
  have hH_par_ac : IsParallel (line B.o B.u) (line (⟨a, haP⟩ : P) ⟨c, hcP⟩) := by
    have h1' : IsParallel (line B.o B.u) (line (⟨d, hdP⟩ : P) ⟨b, hbP⟩) := by
      rw [line_comm B.o B.u]; exact huP_para.dcba.1
    exact hAP.isParallel_trans B.isLine_horizAxis
      ⟨⟨d, hdP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp hbd_ne.symm, rfl⟩
      ⟨⟨a, haP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hac_ne, rfl⟩ h1'
      ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (by rw [line_comm d b]; exact isParallel_symm h5))
  have hc_coord : (⟨c, hcP⟩ : P) =
    (B.coordChart hAP).symm (B.coordX hAP ⟨c, hcP⟩, B.oDiag hAP) := by
    apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
    · rfl
    · change (B.coordY hAP ⟨c, hcP⟩).1.1 = a
      have h2' : B.coordY hAP ⟨c, hcP⟩ = B.oDiag hAP := by
        rw [B.coordY_eq_iff]
        have hhl : line (⟨a, haP⟩ : P) ⟨c, hcP⟩ = B.horizLine hAP ⟨c, hcP⟩ :=
          parallelThrough_unique hAP B.isLine_horizAxis
            ⟨⟨a, haP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hac_ne, rfl⟩ (refl_right _ _)
            (isParallel_symm hH_par_ac)
        rw [← hhl]; exact refl_left _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h2'
  let xD := B.coordX hAP ⟨c, hcP⟩
  let yD := B.eDiag hAP
  let zD := B.coordY hAP ⟨α, hαP⟩
  let sD := B.coordY hAP ⟨δ, hδP⟩
  have hα_coord : (⟨α, hαP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, zD) := by
    apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
    · change (B.coordX hAP ⟨α, hαP⟩).1.1 = a
      have h1' : B.coordX hAP ⟨α, hαP⟩ = B.oDiag hAP := by
        rw [B.coordX_eq_iff]
        have hvl : line B.o B.w = B.vertLine hAP ⟨α, hαP⟩ :=
          parallelThrough_unique hAP B.isLine_vertAxis B.isLine_vertAxis
            (by change α ∈ line a d; rw [← hD_eq]; exact hα) (isParallel_refl _)
        rw [← hvl]; exact refl_left _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h1'
    · rfl
  have hδ_coord : (⟨δ, hδP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, sD) := by
    apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
    · change (B.coordX hAP ⟨δ, hδP⟩).1.1 = a
      have h1' : B.coordX hAP ⟨δ, hδP⟩ = B.oDiag hAP := by
        rw [B.coordX_eq_iff]
        have hvl : line B.o B.w = B.vertLine hAP ⟨δ, hδP⟩ :=
          parallelThrough_unique hAP B.isLine_vertAxis B.isLine_vertAxis
            (by change δ ∈ line a d; rw [← hD_eq]; exact hδ) (isParallel_refl _)
        rw [← hvl]; exact refl_left _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h1'
    · rfl
  have hβ_coord : (⟨β, hβP⟩ : P) = (B.coordChart hAP).symm (yD, sD) := by
    apply (B.coordChart hAP).injective; rw [(B.coordChart hAP).apply_symm_apply]; ext
    · change (B.coordX hAP ⟨β, hβP⟩).1.1 = (B.diunit hAP).1
      have h1' : B.coordX hAP ⟨β, hβP⟩ = yD := by
        rw [B.coordX_eq_iff]
        have hbβP : IsSubparallel (line (⟨b, hbP⟩ : P) ⟨β, hβP⟩) (line B.o B.w) :=
          (isSubparallel_subliner_iff hP.1 ⟨b, hbP⟩ ⟨β, hβP⟩).mpr (hV_eq.symm ▸ hbβ)
        by_cases h_eq : (⟨b, hbP⟩ : P) = ⟨β, hβP⟩
        · rw [← h_eq, hb_diunit]; exact (B.vertLine_spec hAP _).2.1
        · have hpar := isParallel_of_isSubparallel_line' hAP h_eq B.isLine_vertAxis hbβP
          have hvl : line (⟨b, hbP⟩ : P) ⟨β, hβP⟩ = B.vertLine hAP ⟨β, hβP⟩ :=
            parallelThrough_unique hAP B.isLine_vertAxis ⟨_, _, h_eq, rfl⟩
              (refl_right _ _) hpar
          rw [← hvl]
          change B.diunit hAP ∈ line (⟨b, hbP⟩ : P) ⟨β, hβP⟩
          rw [← hb_diunit]
          exact refl_left _ _
      exact congrArg (fun z : B.diag hAP => z.1.1) h1'
    · change (B.coordY hAP ⟨β, hβP⟩).1.1 = sD.1.1
      have h2' : B.coordY hAP ⟨β, hβP⟩ = sD := by
        have hpar : IsParallel (line (⟨β, hβP⟩ : P) ⟨δ, hδP⟩) (line B.o B.u) :=
          hAP.isParallel_trans ⟨_, _, Subtype.coe_ne_coe.mp hβδ_ne, rfl⟩
            ⟨⟨a, haP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hac_ne, rfl⟩ B.isLine_horizAxis
            ((isParallel_subliner_iff hP.1 _ _ _ _).mpr
              (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                (isFlat_line a c) (isFlat_line α γ) (isFlat_line β δ)
                (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
                  (isFlat_line a c) (isFlat_line b d) (isFlat_line α γ) h5 h6) h7)))
            (isParallel_symm hH_par_ac)
        have hhl : line (⟨β, hβP⟩ : P) ⟨δ, hδP⟩ = B.horizLine hAP ⟨δ, hδP⟩ :=
          parallelThrough_unique hAP B.isLine_horizAxis
            ⟨_, _, Subtype.coe_ne_coe.mp hβδ_ne, rfl⟩ (refl_right _ _) hpar
        have hhl2 := B.horizLine_eq_of_mem hAP (by rw [← hhl]; exact refl_left _ _)
        rw [B.coordY_eq_iff, hhl2]; exact B.coordY_mem_horizLine hAP ⟨δ, hδP⟩
      exact congrArg (fun z : B.diag hAP => z.1.1) h2'
  have hd_coord : (⟨d, hdP⟩ : P) = (B.coordChart hAP).symm (B.oDiag hAP, yD) :=
    ((B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm).symm
  have hdiag_eq : B.diag hAP = line (⟨a, haP⟩ : P) ⟨b, hbP⟩ := by
    change line B.o (B.diunit hAP) = _; rw [← hb_diunit]
  have hxy_sub : IsSubparallel (line ((B.coordChart hAP).symm (xD, B.oDiag hAP))
      ((B.coordChart hAP).symm (B.oDiag hAP, yD))) (B.diag hAP) := by
    rw [← hc_coord, ← hd_coord, hdiag_eq]
    exact ((isParallel_subliner_iff hP.1 _ _ _ _).mpr (isParallel_symm h1)).1
  have hzs_sub : IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, zD))
      ((B.coordChart hAP).symm (yD, sD))) (B.diag hAP) := by
    rw [← hα_coord, ← hβ_coord, hdiag_eq]
    exact ((isParallel_subliner_iff hP.1 _ _ _ _).mpr
      (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2))).1
  have hLI : ∀ x y z s : B.diag hAP,
      IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))
        ((B.coordChart hAP).symm (B.oDiag hAP, y))) (B.diag hAP) →
      IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, z))
        ((B.coordChart hAP).symm (y, s))) (B.diag hAP) →
      IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, s))
        ((B.coordChart hAP).symm (x, z))) (B.diag hAP) :=
    ((plus_isLeftInversive_tfae hAP B).out 1 2).mp (hall P hP B)
  have hconc := hLI xD yD zD sD hxy_sub hzs_sub
  -- Show γ = pt (xD, zD)
  have hγ_eq : (⟨γ, hγP⟩ : P) = (B.coordChart hAP).symm (xD, zD) := by
    have h1' : (⟨γ, hγP⟩ : P) ∈ parallelThrough hAP (B.isLine_diag hAP) ⟨δ, hδP⟩ := by
      have hpar : IsParallel (line (⟨γ, hγP⟩ : P) ⟨δ, hδP⟩) (B.diag hAP) := by
        rw [hdiag_eq]
        exact (isParallel_subliner_iff hP.1 _ _ _ _).mpr
          (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
            (isFlat_line a b) (isFlat_line α β) (isFlat_line γ δ)
            (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a b) (isFlat_line c d) (isFlat_line α β) h1 h2) h3))
      have heq := parallelThrough_unique hAP (B.isLine_diag hAP)
        ⟨_, _, Subtype.coe_ne_coe.mp hγδ_ne, rfl⟩ (refl_right _ _) hpar
      rw [← heq]; exact refl_left _ _
    have h2' : (B.coordChart hAP).symm (xD, zD) ∈
        parallelThrough hAP (B.isLine_diag hAP) ⟨δ, hδP⟩ := by
      rw [hδ_coord, (isSubparallel_line_diag_iff hAP B _ _).mp hconc]
      exact (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.1
    have h3' : (⟨γ, hγP⟩ : P) ∈ B.horizLine hAP zD.1 := by
      have hpar : IsParallel (line (⟨α, hαP⟩ : P) ⟨γ, hγP⟩) (line B.o B.u) :=
        hAP.isParallel_trans ⟨_, _, Subtype.coe_ne_coe.mp hαγ_ne, rfl⟩
          ⟨⟨a, haP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hac_ne, rfl⟩ B.isLine_horizAxis
          ((isParallel_subliner_iff hP.1 _ _ _ _).mpr
            (isParallel_symm (isParallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line a c) (isFlat_line b d) (isFlat_line α γ) h5 h6)))
          (isParallel_symm hH_par_ac)
      have hhl : line (⟨α, hαP⟩ : P) ⟨γ, hγP⟩ = B.horizLine hAP ⟨α, hαP⟩ :=
        parallelThrough_unique hAP B.isLine_horizAxis
          ⟨_, _, Subtype.coe_ne_coe.mp hαγ_ne, rfl⟩ (refl_left _ _) hpar
      have hhl2 := B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP ⟨α, hαP⟩)
      rw [hhl2, ← hhl]; exact refl_right _ _
    have h4' : (B.coordChart hAP).symm (xD, zD) ∈ B.horizLine hAP zD.1 :=
      (B.fromCoord_spec hAP (xD, zD)).2
    have hnot : ¬ IsParallel (parallelThrough hAP (B.isLine_diag hAP) ⟨δ, hδP⟩)
        (B.horizLine hAP zD.1) := fun hp =>
      B.not_isParallel_diag_horizLine hAP zD.1
        (hAP.isParallel_trans (B.isLine_diag hAP)
          (parallelThrough_spec hAP (B.isLine_diag hAP) ⟨δ, hδP⟩).1
          (B.horizLine_spec hAP zD.1).1
          (isParallel_symm (parallelThrough_spec hAP (B.isLine_diag hAP) ⟨δ, hδP⟩).2.2) hp)
    exact (hAP.existsUnique_inter_of_not_isParallel
      (parallelThrough_spec hAP (B.isLine_diag hAP) ⟨δ, hδP⟩).1
      (B.horizLine_spec hAP zD.1).1 hnot).unique ⟨h1', h3'⟩ ⟨h2', h4'⟩
  have hcγP : IsSubparallel (line (⟨c, hcP⟩ : P) ⟨γ, hγP⟩) (line B.o B.w) := by
    rw [hc_coord, hγ_eq]
    by_cases hzo : B.oDiag hAP = zD
    · rw [← hzo, line_self]
      intro p hp q hq
      rw [Set.mem_singleton_iff] at hp hq
      subst hp hq
      exact subset_flatHull _ (Set.mem_insert _ _)
    · rw [line_pt_eq_vertLine' hAP B hzo]
      exact (B.vertLine_spec hAP xD.1).2.2.1
  exact hV_eq ▸ (isSubparallel_subliner_iff hP.1 ⟨c, hcP⟩ ⟨γ, hγP⟩).mp hcγP

/-- `(1) → (5)` of Theorem 36.2.2: inversive-plus implies left-Bol. -/
private lemma isLeftBol_plus_of_isInversivePlus {P : Type u} [Liner P]
    (hAP : IsAffinePlane P) (hInvP : IsInversivePlus P) (B : AffineBase P)
    (hInvOp : IsInversiveOp (B.toTernar hAP).plus) :
    IsLeftBolOp (B.toTernar hAP).plus := by
  let M := B.toTernar hAP
  let o := B.oDiag hAP
  let pt : B.diag hAP × B.diag hAP → P := fun p => (B.coordChart hAP).symm p
  have hLoop := M.operations_properties.1
  have hpt_diag : ∀ w : B.diag hAP, pt (w, w) = w.1 := fun w =>
    (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP w).symm
  intro x y z
  let a := M.plus x z
  let b := M.plus y a
  let s := M.plus x b
  let c := M.plus y x
  let d := M.plus x c
  change s = M.plus d z
  rcases hInvOp y with ⟨y', hy'⟩
  have hy'c : M.plus y' c = x := (hy' x).1
  have hy'b : M.plus y' b = a := (hy' a).1
  by_cases hy'x : y' = x
  · have hco : c = o := by
      have h1 : M.plus x c = x := hy'x ▸ hy'c
      exact (hLoop.2.2 x x).unique h1 (hLoop.1 x).2
    have hdo : d = x := by dsimp only [d]; rw [hco]; exact (hLoop.1 x).2
    have hsb : s = a := by dsimp only [s]; rw [← hy'x]; exact hy'b
    rw [hsb, hdo]
  have hdx : d ≠ x := by
    intro h
    have hco : c = o := (hLoop.2.2 x x).unique h (hLoop.1 x).2
    have : y' = x := by
      have h1 : M.plus y' o = x := by rw [← hco]; exact hy'c
      have h2 : M.plus y' o = y' := (hLoop.1 y').2
      exact h2.symm.trans h1
    exact hy'x this
  -- Apply IsInversivePlus P with D = B.vertLine hAP x.1
  let D := B.vertLine hAP x.1
  have hD : IsLine D := (B.vertLine_spec hAP x.1).1
  have hmemD : ∀ u v : B.diag hAP, pt (u, v) ∈ D ↔ u = x := by
    intro u v
    constructor
    · intro hm
      have hcx : B.coordX hAP (pt (u, v)) = u :=
        (Prod.mk.inj ((B.coordChart hAP).apply_symm_apply (u, v))).1
      have hvl : B.vertLine hAP (pt (u, v)) = D := B.vertLine_eq_of_mem hAP hm
      have hx_mem : x.1 ∈ B.vertLine hAP (pt (u, v)) := by
        rw [hvl]; exact (B.vertLine_spec hAP x.1).2.1
      exact hcx.symm.trans ((B.coordX_eq_iff hAP (pt (u, v)) x).mpr hx_mem)
    · rintro rfl; exact (B.fromCoord_spec hAP (u, v)).1
  have h_xd_y'x : IsSubparallel (line (pt (x, d)) (pt (y', x))) (B.diag hAP) := by
    rw [isSubparallel_line_diag_iff]
    have h1 := (isSubparallel_line_diag_iff hAP B _ _).mp
      ((plus_eq_iff_isSubparallel hAP B x c d).mp rfl)
    have h2 := (isSubparallel_line_diag_iff hAP B _ _).mp
      ((plus_eq_iff_isSubparallel hAP B y' c x).mp hy'c)
    exact h1.trans h2.symm
  have h_xs_y'a : IsSubparallel (line (pt (x, s)) (pt (y', a))) (B.diag hAP) := by
    rw [isSubparallel_line_diag_iff]
    have h1 := (isSubparallel_line_diag_iff hAP B _ _).mp
      ((plus_eq_iff_isSubparallel hAP B x b s).mp rfl)
    have h2 := (isSubparallel_line_diag_iff hAP B _ _).mp
      ((plus_eq_iff_isSubparallel hAP B y' b a).mp hy'b)
    exact h1.trans h2.symm
  -- Find unique γ ∈ horizLine s ∩ parallelThrough diag (pt (x, a))
  let L_xa := parallelThrough hAP (B.isLine_diag hAP) (pt (x, a))
  have hL_xa_spec := parallelThrough_spec hAP (B.isLine_diag hAP) (pt (x, a))
  have hnot_par : ¬ IsParallel L_xa (B.horizLine hAP s.1) := fun hp =>
    B.not_isParallel_diag_horizLine hAP s.1
      (hAP.isParallel_trans (B.isLine_diag hAP) hL_xa_spec.1 (B.horizLine_spec hAP s.1).1
        (isParallel_symm hL_xa_spec.2.2) hp)
  obtain ⟨γ, ⟨hγL, hγH⟩, hγ_uniq⟩ :=
    hAP.existsUnique_inter_of_not_isParallel hL_xa_spec.1 (B.horizLine_spec hAP s.1).1 hnot_par
  have hγ_not_D : γ ∉ D := by
    intro hγD
    -- If γ ∈ D, then γ = pt (x, s) (unique inter of D and horizLine s)
    have hγ_eq : γ = pt (x, s) := by
      have hnot := B.not_isParallel_vertLine_horizLine hAP x.1 s.1
      exact (hAP.existsUnique_inter_of_not_isParallel hD (B.horizLine_spec hAP s.1).1 hnot).unique
        ⟨hγD, hγH⟩ (B.fromCoord_spec hAP (x, s))
    -- Then pt (x, s) ∈ L_xa, so line (pt (x, a)) (pt (x, s)) ∥ diag, forcing a = s
    have hxa_xs : IsSubparallel (line (pt (x, a)) (pt (x, s))) (B.diag hAP) :=
      (isSubparallel_line_diag_iff hAP B _ _).mpr
        (parallelThrough_unique hAP (B.isLine_diag hAP) hL_xa_spec.1 (hγ_eq ▸ hγL) hL_xa_spec.2.2)
    have has : a = s := by
      by_contra hne
      rw [line_pt_eq_vertLine' hAP B hne] at hxa_xs
      have hpar := isParallel_of_isSubparallel_line' hAP
        (fun h => hne (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2)
        (B.isLine_diag hAP) ((line_pt_eq_vertLine' hAP B hne).symm ▸ hxa_xs)
      rw [line_pt_eq_vertLine' hAP B hne] at hpar
      exact B.not_isParallel_diag_vertLine hAP x.1 (isParallel_symm hpar)
    -- If a = s = x + b, then x + b = y' + b, so x = y', contradicting hy'x
    have : y' = x := (hLoop.2.1 b a).unique hy'b has.symm
    exact hy'x this
  have hγ_ne_xs : γ ≠ pt (x, s) := fun h => hγ_not_D (h ▸ (hmemD x s).mpr rfl)
  have hγ_ne_xa : γ ≠ pt (x, a) := fun h => hγ_not_D (h ▸ (hmemD x a).mpr rfl)
  have h1 : line (pt (x, x)) (pt (y', x)) = B.horizLine hAP x.1 :=
    line_pt_eq_horizLine' hAP B (Ne.symm hy'x)
  have h2 : line (pt (d, d)) (pt (x, d)) = B.horizLine hAP d.1 :=
    line_pt_eq_horizLine' hAP B hdx
  have h3 : line (pt (x, a)) (pt (y', a)) = B.horizLine hAP a.1 :=
    line_pt_eq_horizLine' hAP B (Ne.symm hy'x)
  have h4 : line γ (pt (x, s)) = B.horizLine hAP s.1 :=
    (B.horizLine_spec hAP s.1).1.line_eq hγH (B.fromCoord_spec hAP (x, s)).2 hγ_ne_xs
  have h5 : line (pt (x, x)) (pt (d, d)) = B.diag hAP := by
    rw [hpt_diag x, hpt_diag d]
    exact (B.isLine_diag hAP).line_eq x.2 d.2 (Subtype.coe_ne_coe.mpr hdx.symm)
  have h6 : IsParallel (line (pt (y', x)) (pt (x, d))) (B.diag hAP) := by
    rw [line_comm]
    exact isParallel_of_isSubparallel_line' hAP
      (fun h => hy'x (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm)
      (B.isLine_diag hAP) h_xd_y'x
  have h7 : IsParallel (line (pt (x, a)) γ) (B.diag hAP) := by
    have heq : line (pt (x, a)) γ = L_xa :=
      hL_xa_spec.1.line_eq hL_xa_spec.2.1 hγL hγ_ne_xa.symm
    rw [heq]; exact hL_xa_spec.2.2
  have h8 : IsParallel (line (pt (y', a)) (pt (x, s))) (B.diag hAP) := by
    rw [line_comm]
    exact isParallel_of_isSubparallel_line' hAP
      (fun h => hy'x (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm)
      (B.isLine_diag hAP) h_xs_y'a
  have hbβ : IsSubparallel (line (pt (y', x)) (pt (y', a))) D := by
    by_cases hxa : x = a
    · rw [hxa, line_self]
      intro p hp q hq
      rw [Set.mem_singleton_iff] at hp hq
      subst hp hq
      exact subset_flatHull _ (Set.mem_insert _ _)
    · rw [line_pt_eq_vertLine' hAP B hxa]
      exact (isParallel_vertLine' hAP B y'.1 x.1).1
  have hcγ := hInvP D hD
    (pt (x, x)) (pt (x, d)) (pt (x, a)) (pt (x, s))
    (pt (y', x)) (pt (d, d)) (pt (y', a)) γ
    ((hmemD x x).mpr rfl) ((hmemD x d).mpr rfl) ((hmemD x a).mpr rfl) ((hmemD x s).mpr rfl)
    (fun h => hy'x ((hmemD y' x).mp h)) (fun h => hdx ((hmemD d d).mp h))
    (fun h => hy'x ((hmemD y' a).mp h)) hγ_not_D
    (by rw [h1, h2]; exact isParallel_horizLine' hAP B x.1 d.1)
    (by rw [h2, h3]; exact isParallel_horizLine' hAP B d.1 a.1)
    (by rw [h3, h4]; exact isParallel_horizLine' hAP B a.1 s.1)
    (by rw [h4, h5]; exact fun hp => B.not_isParallel_diag_horizLine hAP s.1 (isParallel_symm hp))
    (by rw [h5]; exact isParallel_symm h6)
    (hAP.isParallel_trans ⟨_, _, fun h =>
      hy'x (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1,
      rfl⟩ (B.isLine_diag hAP) ⟨_, _, hγ_ne_xa.symm, rfl⟩ h6 (isParallel_symm h7))
    (hAP.isParallel_trans ⟨_, _, hγ_ne_xa.symm, rfl⟩ (B.isLine_diag hAP)
      ⟨_, _, fun h => hy'x (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1, rfl⟩
      h7 (isParallel_symm h8))
    hbβ
  -- From cγ ∥ D = vertLine x, we get γ ∈ vertLine d, hence γ = pt (d, s)
  have hγ_vert : γ ∈ B.vertLine hAP d.1 := by
    by_cases hcd_eq : pt (d, d) = γ
    · rw [← hcd_eq]; exact (B.fromCoord_spec hAP (d, d)).1
    · have hpar := isParallel_of_isSubparallel_line' hAP hcd_eq hD hcγ
      have hparV := hAP.isParallel_trans ⟨_, _, hcd_eq, rfl⟩ hD B.isLine_vertAxis
        hpar (B.vertLine_spec hAP x.1).2.2
      have heq : line (pt (d, d)) γ = B.vertLine hAP (pt (d, d)) :=
        parallelThrough_unique hAP B.isLine_vertAxis ⟨_, _, hcd_eq, rfl⟩
        (refl_left _ _) hparV
      have hvl_eq : B.vertLine hAP (pt (d, d)) = B.vertLine hAP d.1 :=
        B.vertLine_eq_of_mem hAP (B.fromCoord_spec hAP (d, d)).1
      rw [← hvl_eq, ← heq]; exact refl_right _ _
  have hγ_eq_ds : γ = pt (d, s) := by
    have hnot := B.not_isParallel_vertLine_horizLine hAP d.1 s.1
    exact (hAP.existsUnique_inter_of_not_isParallel (B.vertLine_spec hAP d.1).1
      (B.horizLine_spec hAP s.1).1 hnot).unique ⟨hγ_vert, hγH⟩ (B.fromCoord_spec hAP (d, s))
  -- Now line (pt (x, a)) (pt (d, s)) ∥ diag and line (pt (x, a)) (pt (o, z)) ∥ diag
  have hds_oz : IsSubparallel (line (pt (d, s)) (pt (o, z))) (B.diag hAP) := by
    rw [isSubparallel_line_diag_iff]
    have h_xa_ds : parallelThrough hAP (B.isLine_diag hAP) (pt (x, a)) =
        parallelThrough hAP (B.isLine_diag hAP) (pt (d, s)) :=
      (isSubparallel_line_diag_iff hAP B _ _).mp (hγ_eq_ds ▸ h7.1)
    have h_xa_oz : parallelThrough hAP (B.isLine_diag hAP) (pt (x, a)) =
        parallelThrough hAP (B.isLine_diag hAP) (pt (o, z)) :=
      (isSubparallel_line_diag_iff hAP B _ _).mp
        ((plus_eq_iff_isSubparallel hAP B x z a).mp rfl)
    exact h_xa_ds.symm.trans h_xa_oz
  exact ((plus_eq_iff_isSubparallel hAP B d z s).mpr hds_oz).symm

/-! ### Theorem 36.2.2 and Corollary 36.2.3 -/

/-- Theorem 36.2.2: Eight equivalent characterizations of inversive-plus affine spaces. -/
theorem inversivePlus_tfae (hAffSp : IsAffineSpace X) :
    List.TFAE
      [ IsInversivePlus X,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsRightBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus,
        ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
          IsMoufangOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus ] := by
  have h14 : IsInversivePlus X →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus :=
    fun hInv P hP B => isRightInversive_plus_of_isInversivePlus
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) (hInv.subliner_of_isFlat hP.1) B
  have h41 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus) →
      IsInversivePlus X :=
    isInversivePlus_of_forall_isRightInversive hAffSp
  have h13 : IsInversivePlus X →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus :=
    fun hInv P hP B => isLeftInversive_plus_of_isInversivePlus
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) (hInv.subliner_of_isFlat hP.1) B
  have h12 : IsInversivePlus X →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus := by
    intro hInv P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    exact (isInversiveOp_iff_left_and_right (isLoopOp_plus hAP B).1).mpr
      ⟨h13 hInv P hP B, h14 hInv P hP B⟩
  have h15 : IsInversivePlus X →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus :=
    fun hInv P hP B => isLeftBol_plus_of_isInversivePlus
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) (hInv.subliner_of_isFlat hP.1) B
      (h12 hInv P hP B)
  have h57 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus := by
    intro hLB P hP B
    have hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hLI : ∀ (Q : Set X) (hQ : IsPlane Q) (C : AffineBase Q),
        IsLeftInversiveOp (C.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hQ)).plus :=
      fun Q hQ C => (hLB Q hQ C).isLeftInversiveOp
        (isLoopOp_plus (isAffinePlane_of_isAffineSpace_isPlane hAffSp hQ) C)
    have hRI := h14 (isInversivePlus_of_forall_isLeftInversive hAffSp hLI) P hP B
    exact ((bol_loop_tfae (isLoopOp_plus hAP B)).out 4 1).mp (And.intro hRI (hLB P hP B))
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := fun h P hP B =>
    ((isInversiveOp_iff_left_and_right
      (isLoopOp_plus (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) B).1).mp (h P hP B)).1
  tfae_have 2 → 4 := fun h P hP B =>
    ((isInversiveOp_iff_left_and_right
      (isLoopOp_plus (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) B).1).mp (h P hP B)).2
  tfae_have 4 → 1 := h41
  tfae_have 1 → 5 := h15
  tfae_have 5 → 7 := h57
  tfae_have 7 → 8 := fun h P hP B =>
    ((moufang_loop_tfae (isLoopOp_plus (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) B)).out
      8 1).mp (h P hP B)
  tfae_have 8 → 7 := fun h P hP B =>
    ((moufang_loop_tfae (isLoopOp_plus (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) B)).out
      1 8).mp (h P hP B)
  tfae_have 7 → 6 := fun h P hP B => (h P hP B).2
  tfae_have 6 → 4 := fun h P hP B =>
    (h P hP B).isRightInversiveOp
      (isLoopOp_plus (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) B)
  tfae_have 3 → 1 := isInversivePlus_of_forall_isLeftInversive hAffSp
  tfae_finish

/-- Corollary 36.2.3: If an inversive-plus affine space `X` has prime order `p`, then for every
plane `P` and affine base `B` in `P`, the additive loop of `B.toTernar` is a cyclic group. -/
theorem isCyclicSubgroupOp_plus_of_isInversivePlus_prime_order
    (hAffSp : IsAffineSpace X) (hInv : IsInversivePlus X)
    {p : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 (p : Cardinal.{u}))
    (P : Set X) (hP : IsPlane P) (B : AffineBase P) :
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    IsCyclicSubgroupOp (B.toTernar hAP).plus (B.oDiag hAP) Set.univ := by
  intro hAP
  have hLB_all : ∀ (Q : Set X) (hQ : IsPlane Q) (C : AffineBase Q),
      IsLeftBolOp (C.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hQ)).plus :=
    ((inversivePlus_tfae hAffSp).out 1 5).mp hInv
  have hLB : IsLeftBolOp (B.toTernar hAP).plus := hLB_all P hP B
  have hmk : #(B.diag hAP) = (p : Cardinal.{u}) := by
    have h2P := h2.subliner_two hP.1
    exact h2P.mk_line (B.isLine_diag hAP)
  have : Finite (B.diag hAP) :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hmk]; exact Cardinal.natCast_lt_aleph0)
  have hcard : Nat.card (B.diag hAP) = p := by
    rw [Nat.card, hmk, Cardinal.toNat_natCast]
  exact isCyclicSubgroupOp_univ_of_prime_order (isLoopOp_plus hAP B) hLB (hcard ▸ hp)

end Liner
