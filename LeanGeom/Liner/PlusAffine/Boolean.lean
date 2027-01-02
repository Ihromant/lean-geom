import LeanGeom.Liner.PlusAffine.Commutative

/-!
# Plus Loops of Boolean Affine Spaces (Chapter 36, §36.5)

Formalizes Theorem 36.5.1, Theorem 36.5.2, Corollary 36.5.3, Corollary 36.5.4,
and Proposition 36.5.5:
* `isBoolean_iff_forall_ternar_isBoolean` (Thm 36.5.1)
* `isCommutativePlus_of_isBoolean` (Thm 36.5.2)
* `exists_order_two_pow_of_isBoolean_finite` (Cor 36.5.3)
* `exists_booleanParallelogram_of_isInvertiblePlus_even` (Cor 36.5.4)
* `exists_booleanParallelogram_iff_even_of_isInversivePlus` (Prop 36.5.5)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-! ### Helper lemmas -/

private lemma isBoolean_subliner_of_isFlat (hBool : IsBoolean X)
    {F : Set X} (hF : IsFlat F) : IsBoolean F := by
  intro a b c d hab hbc
  have hdisj : ∀ {u v w z : F}, line u v ∩ line w z = ∅ → line u.1 v.1 ∩ line w.1 z.1 = ∅ := by
    intro u v w z h
    ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hp1, hp2⟩
    exact not_mem_of_inter_eq_empty h (x := ⟨p, hF u.1 u.2 v.1 v.2 hp1⟩) hp1 hp2
  have hres := hBool a.1 b.1 c.1 d.1 (hdisj hab) (hdisj hbc)
  ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hp1, hp2⟩
  exact not_mem_of_inter_eq_empty hres (x := p.1) hp1 hp2

private lemma line_pt_eq_vertLine4 {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y₁ y₂ : B.diag hAP} (hy : y₁ ≠ y₂) :
    line ((B.coordChart hAP).symm (x, y₁)) ((B.coordChart hAP).symm (x, y₂)) =
      B.vertLine hAP x.1 := by
  have h1 := (B.fromCoord_spec hAP (x, y₁)).1
  have h2 := (B.fromCoord_spec hAP (x, y₂)).1
  have hne : (B.coordChart hAP).symm (x, y₁) ≠ (B.coordChart hAP).symm (x, y₂) := fun h =>
    hy (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2
  exact (B.vertLine_spec hAP x.1).1.line_eq h1 h2 hne

private lemma line_pt_eq_horizLine4 {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x₁ x₂ y : B.diag hAP} (hx : x₁ ≠ x₂) :
    line ((B.coordChart hAP).symm (x₁, y)) ((B.coordChart hAP).symm (x₂, y)) =
      B.horizLine hAP y.1 := by
  have h1 := (B.fromCoord_spec hAP (x₁, y)).2
  have h2 := (B.fromCoord_spec hAP (x₂, y)).2
  have hne : (B.coordChart hAP).symm (x₁, y) ≠ (B.coordChart hAP).symm (x₂, y) := fun h =>
    hx (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
  exact (B.horizLine_spec hAP y.1).1.line_eq h1 h2 hne

private lemma isParallel_vertLine4 {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.vertLine hAP p) (B.vertLine hAP q) :=
  hAP.isParallel_trans (B.vertLine_spec hAP p).1 B.isLine_vertAxis (B.vertLine_spec hAP q).1
    (B.vertLine_spec hAP p).2.2 (isParallel_symm (B.vertLine_spec hAP q).2.2)

private lemma isParallel_horizLine4 {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) (p q : P) :
    IsParallel (B.horizLine hAP p) (B.horizLine hAP q) :=
  hAP.isParallel_trans (B.horizLine_spec hAP p).1 B.isLine_horizAxis (B.horizLine_spec hAP q).1
    (B.horizLine_spec hAP p).2.2 (isParallel_symm (B.horizLine_spec hAP q).2.2)

private lemma isParallelogram_coord_rect {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x₁ x₂ y₁ y₂ : B.diag hAP} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂) :
    IsParallelogram ((B.coordChart hAP).symm (x₁, y₁)) ((B.coordChart hAP).symm (x₂, y₁))
      ((B.coordChart hAP).symm (x₂, y₂)) ((B.coordChart hAP).symm (x₁, y₂)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [line_pt_eq_horizLine4 hAP B hx, line_pt_eq_horizLine4 hAP B (Ne.symm hx)]
    exact isParallel_horizLine4 hAP B y₁.1 y₂.1
  · rw [line_pt_eq_horizLine4 hAP B hx, line_pt_eq_horizLine4 hAP B (Ne.symm hx)]
    intro heq
    have h1 : y₁.1 ∈ B.horizLine hAP y₂.1 := heq ▸ (B.horizLine_spec hAP y₁.1).2.1
    have h2 := (B.coordY_eq_iff hAP y₂.1 y₁).mpr h1
    have h3 : B.coordY hAP y₂.1 = y₂ := (Prod.mk.inj (B.coordChart_diag hAP y₂)).2
    exact hy (h2.symm.trans h3)
  · rw [line_pt_eq_vertLine4 hAP B hy, line_pt_eq_vertLine4 hAP B hy]
    exact isParallel_vertLine4 hAP B x₂.1 x₁.1
  · rw [line_pt_eq_vertLine4 hAP B hy, line_pt_eq_vertLine4 hAP B hy]
    intro heq
    have h1 : x₂.1 ∈ B.vertLine hAP x₁.1 := heq ▸ (B.vertLine_spec hAP x₂.1).2.1
    have h2 := (B.coordX_eq_iff hAP x₁.1 x₂).mpr h1
    have h3 : B.coordX hAP x₁.1 = x₁ := (Prod.mk.inj (B.coordChart_diag hAP x₁)).1
    exact hx (h3.symm.trans h2)

private lemma isParallel_of_isSubparallel_line4 {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    {p q : P} (hpq : p ≠ q) {D : Set P} (hD : IsLine D)
    (hsub : IsSubparallel (line p q) D) : IsParallel (line p q) D := by
  have hL : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  have hrkL : rank (line p q) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hrkD : rank D = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hD |>.2
  exact ⟨hsub, (isSubparallel_comm_of_rank_eq hAP.isKRanked_three (by norm_num)
    (isFlat_line p q) (isFlat_of_isLine hD) (hrkL.trans hrkD.symm)
    (by rw [hrkD]; norm_num)).mp hsub⟩

private lemma pt_not_mem_diag_of_ne4 {P : Type u} [Liner P] (hAP : IsAffinePlane P)
    (B : AffineBase P) {x y : B.diag hAP} (hxy : x ≠ y) :
    (B.coordChart hAP).symm (x, y) ∉ B.diag hAP := by
  intro hmem
  have h1 := B.coordChart_diag hAP ⟨(B.coordChart hAP).symm (x, y), hmem⟩
  rw [(B.coordChart hAP).apply_symm_apply] at h1
  exact hxy ((Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm)

private lemma exists_affineBase_of_isPlane {P : Set X} (hP : IsPlane P) (h3rk : IsKRanked X 3) :
    Nonempty (AffineBase P) := by
  obtain ⟨L, hL, hLP, w, hwP, hwL⟩ := exists_line_and_point_not_mem_of_isPlane hP
  obtain ⟨o, hoL, u, huL, hou⟩ := hL.exists_two_ne
  have hoP : o ∈ P := hLP hoL
  have huP : u ∈ P := hLP huL
  have hEx : HasKExchange X (rank P) := by
    rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp h3rk
  have hPl : rank (Set.univ : Set P) = 3 := by
    rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
  have hw_not_ou : w ∉ line o u := by rwa [hL.line_eq hoL huL hou]
  have htriP : IsTriangle (⟨u, huP⟩ : P) ⟨o, hoP⟩ ⟨w, hwP⟩ := by
    have hP_eq : P = flatHull ({o, u, w} : Set X) :=
      plane_eq_flatHull_triple h3rk hP hoP huP hou hwP hw_not_ou
    have hgen : flatHull ({⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩} : Set P) = Set.univ := by
      ext ⟨z, hz⟩; simp only [Set.mem_univ, iff_true]
      have hflat : IsFlat (Subtype.val '' flatHull ({⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩} : Set P)) := by
        intro a ha b hb t ht
        rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
        exact ⟨⟨t, hP.1 a'.1 a'.2 b'.1 b'.2 ht⟩, isFlat_flatHull _ a' ha' b' hb' ht, rfl⟩
      have hsub : ({o, u, w} : Set X) ⊆
          Subtype.val '' flatHull ({⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩} : Set P) := by
        intro p hp; rcases hp with rfl | rfl | rfl
        · exact ⟨⟨p, hoP⟩, subset_flatHull _ (by simp), rfl⟩
        · exact ⟨⟨p, huP⟩, subset_flatHull _ (by simp), rfl⟩
        · exact ⟨⟨p, hwP⟩, subset_flatHull _ (by simp), rfl⟩
      rw [hP_eq] at hz
      rcases flatHull_minimal hflat hsub hz with ⟨v, hv, hvz⟩
      have : v = ⟨z, hP_eq.symm ▸ hz⟩ := Subtype.ext hvz
      rwa [← this]
    unfold IsTriangle; rw [← rank_flatHull, hgen, hPl]
  exact ⟨⟨⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩, htriP⟩⟩

/-! ### Theorem 36.5.1 -/

/-- Theorem 36.5.1: An affine space `X` is Boolean if and only if for every plane `P` and affine
base `B` in `P`, the plus loop of `B.toTernar` is Boolean. -/
theorem isBoolean_iff_forall_ternar_isBoolean (hAffSp : IsAffineSpace X) :
    IsBoolean X ↔
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsBooleanOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus
          (B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hBool P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hBoolP : IsBoolean P := isBoolean_subliner_of_isFlat hBool hP.1
    rw [plus_isBoolean_iff hAP B]
    intro x
    by_cases hxo : x = B.oDiag hAP
    · subst hxo; exact isParallel_refl _
    · have hpara := isParallelogram_coord_rect hAP B (Ne.symm hxo) (Ne.symm hxo)
      have hbp := (isBoolean_iff_forall_parallelogram_boolean hAP.isKRanked_three).mp hBoolP
        _ _ _ _ hpara
      rw [line_comm]
      exact isParallel_symm hbp.2
  · intro hall
    rw [isBoolean_iff_forall_parallelogram_boolean hAffSp.isKRanked_three]
    intro a b c d hpara
    refine ⟨hpara, ?_⟩
    have htri := hpara.isTriangle_abc
    let P : Set X := flatHull ({a, b, c} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have haP : a ∈ P := subset_flatHull _ (by simp)
    have hbP : b ∈ P := subset_flatHull _ (by simp)
    have hcP : c ∈ P := subset_flatHull _ (by simp)
    have hdP : d ∈ P := by
      have hsub : line c d ⊆ flatHull (insert c (line a b)) :=
        (isParallel_symm hpara.1).1 c (refl_left _ _)
      exact flatHull_minimal hP.1 (Set.insert_subset hcP (hP.1 a haP b hbP)) (hsub (refl_right _ _))
    have hEx : HasKExchange X (rank P) := by
      rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp hAffSp.isKRanked_three
    have hPl : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
    have htriP : IsTriangle (⟨a, haP⟩ : P) ⟨b, hbP⟩ ⟨c, hcP⟩ := by
      have hgen : flatHull ({⟨a, haP⟩, ⟨b, hbP⟩, ⟨c, hcP⟩} : Set P) = Set.univ := by
        ext ⟨z, hz⟩; simp only [Set.mem_univ, iff_true]
        have hflat : IsFlat (Subtype.val '' flatHull ({⟨a, haP⟩, ⟨b, hbP⟩, ⟨c, hcP⟩} : Set P)) := by
          intro u hu v hv t ht
          rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
          exact ⟨⟨t, hP.1 u'.1 u'.2 v'.1 v'.2 ht⟩, isFlat_flatHull _ u' hu' v' hv' ht, rfl⟩
        have hsub : ({a, b, c} : Set X) ⊆
            Subtype.val '' flatHull ({⟨a, haP⟩, ⟨b, hbP⟩, ⟨c, hcP⟩} : Set P) := by
          intro w hw; rcases hw with rfl | rfl | rfl
          · exact ⟨⟨w, haP⟩, subset_flatHull _ (by simp), rfl⟩
          · exact ⟨⟨w, hbP⟩, subset_flatHull _ (by simp), rfl⟩
          · exact ⟨⟨w, hcP⟩, subset_flatHull _ (by simp), rfl⟩
        rcases flatHull_minimal hflat hsub hz with ⟨w, hw, hwz⟩
        have : w = ⟨z, hz⟩ := Subtype.ext hwz; rwa [← this]
      unfold IsTriangle; rw [← rank_flatHull, hgen, hPl]
    let B : AffineBase P := ⟨⟨a, haP⟩, ⟨b, hbP⟩, ⟨c, hcP⟩, htriP⟩
    have hd_diunit : (⟨d, hdP⟩ : P) = B.diunit hAP := by
      refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
      refine ⟨(isParallel_subliner_iff hP.1 _ _ _ _).mpr hpara.1, ?_,
        (isParallel_subliner_iff hP.1 _ _ _ _).mpr hpara.2.2.1, ?_⟩
      · intro heq; exact hpara.2.1 (by
          have h1 := congrArg (fun S : Set P => Subtype.val '' S) heq
          rwa [val_image_line_of_isFlat hP.1, val_image_line_of_isFlat hP.1] at h1)
      · intro heq; exact hpara.2.2.2 (by
          have h1 := congrArg (fun S : Set P => Subtype.val '' S) heq
          rwa [val_image_line_of_isFlat hP.1, val_image_line_of_isFlat hP.1] at h1)
    have hparP := ((plus_isBoolean_iff hAP B).mp (hall P hP B)) (B.eDiag hAP)
    have hwu : (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) = B.w :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm
    have huo : (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) = B.u :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_u hAP).symm
    have hoo : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_o hAP).symm
    have hee : (B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP) = B.diunit hAP :=
      (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_diag hAP (B.eDiag hAP)).symm
    change IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP))
        ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))
      (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
        ((B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP))) at hparP
    rw [hwu, huo, hoo, hee, ← hd_diunit, line_comm] at hparP
    exact (isParallel_subliner_iff hP.1 ⟨a, haP⟩ ⟨c, hcP⟩ ⟨b, hbP⟩ ⟨d, hdP⟩).mp hparP

/-! ### Theorem 36.5.2 -/

/-- Theorem 36.5.2: Every Boolean affine space is commutative-plus. -/
theorem isCommutativePlus_of_isBoolean (hAffSp : IsAffineSpace X) (hBool : IsBoolean X) :
    IsCommutativePlus X := by
  rw [isCommutativePlus_iff_forall_ternar_isComm hAffSp]
  intro P hP B
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hBoolP : IsBoolean P := isBoolean_subliner_of_isFlat hBool hP.1
  have hBP := (isBoolean_iff_forall_parallelogram_boolean hAP.isKRanked_three).mp hBoolP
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
        have hpar := isParallel_of_isSubparallel_line4 hAP
          (fun h => hne (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).2)
          (B.isLine_diag hAP) hsub
        rw [line_pt_eq_vertLine4 hAP B hne] at hpar
        exact B.not_isParallel_diag_vertLine hAP o.1 (isParallel_symm hpar)
      subst hxz
      exact isSubparallel_of_subset (isFlat_of_isLine (B.isLine_diag hAP)
        (pt (o, o)) (by rw [hpt_diag]; exact o.2)
        (pt (x, x)) (by rw [hpt_diag]; exact x.2))
    by_cases hxz : x = z
    · subst hxz
      exfalso
      have hpar := isParallel_of_isSubparallel_line4 hAP
        (fun h => hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm)
        (B.isLine_diag hAP) hsub
      rw [line_pt_eq_horizLine4 hAP B (Ne.symm hyo)] at hpar
      exact B.not_isParallel_diag_horizLine hAP x.1 (isParallel_symm hpar)
    by_cases hxo : x = o
    · subst hxo
      have hyz : y = z := by
        have h0 : pt (o, o) ∈ B.diag hAP := by rw [hpt_diag]; exact o.2
        have hmem : pt (y, z) ∈ B.diag hAP :=
          (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
            ⟨pt (o, o), refl_left _ _, h0⟩).mp hsub (refl_right _ _)
        by_contra hne; exact pt_not_mem_diag_of_ne4 hAP B hne hmem
      subst hyz
      rw [line_self]
      intro p hp q hq
      rw [Set.mem_singleton_iff] at hp hq; subst hp hq
      exact subset_flatHull _ (Set.mem_insert _ _)
    by_cases hyz : y = z
    · subst hyz
      exfalso
      have h0 : pt (y, y) ∈ B.diag hAP := by rw [hpt_diag]; exact y.2
      have hmem : pt (o, x) ∈ B.diag hAP :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine (B.isLine_diag hAP))
          ⟨pt (y, y), refl_right _ _, h0⟩).mp hsub (refl_left _ _)
      exact pt_not_mem_diag_of_ne4 hAP B (Ne.symm hxo) hmem
    by_cases hxy : x = y
    · subst hxy; exact hsub
    -- Three Boolean parallelograms:
    -- 1. (x, y), (y, y), (y, x), (x, x): line (x, y) (y, x) ∥ line (y, y) (x, x) = Δ
    have hbp1 := hBP _ _ _ _ (isParallelogram_coord_rect hAP B hxy (Ne.symm hxy))
    have hdiag_xy : line (pt (y, y)) (pt (x, x)) = B.diag hAP := by
      rw [hpt_diag y, hpt_diag x]
      exact (B.isLine_diag hAP).line_eq y.2 x.2 (Subtype.coe_ne_coe.mpr (Ne.symm hxy))
    have h1_sub : IsSubparallel (line (pt (x, y)) (pt (y, x))) (B.diag hAP) := by
      have h := hbp1.2; rw [hdiag_xy] at h; exact h.1
    -- 2. (o, z), (y, z), (y, x), (o, x): line (o, z) (y, x) ∥ line (y, z) (o, x) ∥ Δ
    have hbp2 := hBP _ _ _ _ (isParallelogram_coord_rect hAP B (Ne.symm hyo) (Ne.symm hxz))
    have h2_par : IsParallel (line (pt (o, z)) (pt (y, x))) (B.diag hAP) := by
      have hne1 : pt (o, z) ≠ pt (y, x) := fun h =>
        hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
      have hne2 : pt (y, z) ≠ pt (o, x) := fun h =>
        hyo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
      have hpar_ox : IsParallel (line (pt (y, z)) (pt (o, x))) (B.diag hAP) := by
        rw [line_comm]
        exact isParallel_of_isSubparallel_line4 hAP hne2.symm (B.isLine_diag hAP) hsub
      exact hAP.isParallel_trans ⟨_, _, hne1, rfl⟩ ⟨_, _, hne2, rfl⟩ (B.isLine_diag hAP)
        hbp2.2 hpar_ox
    -- 3. Combine: parallelThrough Δ (x, y) = parallelThrough Δ (y, x) = parallelThrough Δ (o, z)
    have hxy_oz : IsSubparallel (line (pt (x, y)) (pt (o, z))) (B.diag hAP) := by
      rw [isSubparallel_line_diag_iff]
      exact ((isSubparallel_line_diag_iff hAP B _ _).mp h1_sub).trans
        ((isSubparallel_line_diag_iff hAP B _ _).mp h2_par.1).symm
    -- 4. (x, y), (o, y), (o, z), (x, z): line (o, y) (x, z) ∥ line (x, y) (o, z) ∥ Δ
    have hbp3 := hBP _ _ _ _ (isParallelogram_coord_rect hAP B hxo hyz)
    have hne3 : pt (x, y) ≠ pt (o, z) := fun h =>
      hxo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1
    have hne4 : pt (o, y) ≠ pt (x, z) := fun h =>
      hxo (Prod.mk.inj ((B.coordChart hAP).symm.injective h)).1.symm
    have hpar_xy_oz := isParallel_of_isSubparallel_line4 hAP hne3 (B.isLine_diag hAP) hxy_oz
    have hfin := hAP.isParallel_trans ⟨_, _, hne4, rfl⟩ ⟨_, _, hne3, rfl⟩ (B.isLine_diag hAP)
      (isParallel_symm hbp3.2) hpar_xy_oz
    exact hfin.1
  intro x y z
  exact ⟨himp x y z, himp y x z⟩

/-! ### Corollary 36.5.3 -/

/-- Corollary 36.5.3: If a Boolean affine space `X` has finite order `k` (and `rank X ≥ 3`),
then `k = 2 ^ n` for some `n ≥ 2`. -/
theorem exists_order_two_pow_of_isBoolean_finite (hAffSp : IsAffineSpace X) (hBool : IsBoolean X)
    (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}
    (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :
    ∃ n : ℕ, 2 ≤ n ∧ k = 2 ^ n := by
  obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ h3
  obtain ⟨B⟩ := exists_affineBase_of_isPlane hP hAffSp.isKRanked_three
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hBoolOp : IsBooleanOp (B.toTernar hAP).plus (B.oDiag hAP) :=
    (isBoolean_iff_forall_ternar_isBoolean hAffSp).mp hBool P hP B
  have hComm : IsCommOp (B.toTernar hAP).plus :=
    (isCommutativePlus_iff_forall_ternar_isComm hAffSp).mp
      (isCommutativePlus_of_isBoolean hAffSp hBool) P hP B
  have hAssoc : IsAssocOp (B.toTernar hAP).plus :=
    (isAssociativePlus_iff_forall_ternar_isAssoc hAffSp).mp
      (isAssociativePlus_of_isCommutativePlus hAffSp
        (isCommutativePlus_of_isBoolean hAffSp hBool)) P hP B
  have hLoop := (B.toTernar hAP).operations_properties.1
  -- Equip B.diag hAP with a Group structure whose operation is plus
  let : Group (B.diag hAP) :=
    { mul := (B.toTernar hAP).plus
      mul_assoc := hAssoc
      one := B.oDiag hAP
      one_mul := fun x => (hLoop.1 x).1
      mul_one := fun x => (hLoop.1 x).2
      inv := id
      inv_mul_cancel := hBoolOp }
  have hmk : #(B.diag hAP) = (k : Cardinal.{u}) :=
    (h2.subliner_two hP.1).mk_line (B.isLine_diag hAP)
  have : Finite (B.diag hAP) :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hmk]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype (B.diag hAP) := Fintype.ofFinite _
  have hcard : Fintype.card (B.diag hAP) = k := by
    rw [← Nat.card_eq_fintype_card, Nat.card, hmk, Cardinal.toNat_natCast]
  -- Every prime divisor of k equals 2
  have hdvd2 : ∀ p : ℕ, Nat.Prime p → p ∣ k → p = 2 := by
    intro p hp hpk
    have : Fact (Nat.Prime p) := ⟨hp⟩
    rw [← hcard] at hpk
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hpk
    have hg2 : g ^ 2 = 1 := by
      rw [pow_two]; exact hBoolOp g
    have hp2 : p ∣ 2 := by rw [← hg]; exact orderOf_dvd_of_pow_eq_one hg2
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  have hk_pos : 0 < k := by
    rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨B.oDiag hAP⟩
  have hk_pow : ∃ n : ℕ, k = 2 ^ n := by
    refine ⟨k.primeFactorsList.length, ?_⟩
    have h1 := Nat.prod_primeFactorsList hk_pos.ne'
    have hall2 : ∀ p ∈ k.primeFactorsList, p = 2 := fun p hp =>
      hdvd2 p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    have h2' : k.primeFactorsList = List.replicate k.primeFactorsList.length 2 :=
      List.eq_replicate_iff.mpr ⟨rfl, hall2⟩
    calc k = k.primeFactorsList.prod := h1.symm
      _ = (List.replicate k.primeFactorsList.length 2).prod := congrArg List.prod h2'
      _ = 2 ^ k.primeFactorsList.length := List.prod_replicate _ 2
  obtain ⟨n, hn⟩ := hk_pow
  have hk3 : 3 ≤ k := by
    have h3c : (3 : Cardinal.{u}) ≤ #(B.diag hAP) :=
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP).isLong_three _ (B.isLine_diag hAP)
    rw [hmk] at h3c
    exact_mod_cast h3c
  refine ⟨n, ?_, hn⟩
  by_contra hlt
  have hle : n ≤ 1 := by omega
  interval_cases n <;> omega

/-! ### Corollary 36.5.4 and Proposition 36.5.5 -/

/-- Corollary 36.5.4: Every invertible-plus affine space of even order (with `rank X ≥ 3`)
contains a Boolean parallelogram. -/
theorem exists_booleanParallelogram_of_isInvertiblePlus_even (hAffSp : IsAffineSpace X)
    (hInv : IsInvertiblePlus X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {k : ℕ} (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (heven : Even k) :
    ∃ a b c d : X, IsBooleanParallelogram a b c d := by
  obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ h3
  obtain ⟨B⟩ := exists_affineBase_of_isPlane hP hAffSp.isKRanked_three
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hmk : #(B.diag hAP) = (k : Cardinal.{u}) :=
    (h2.subliner_two hP.1).mk_line (B.isLine_diag hAP)
  have hmkP : #P = ((k * k : ℕ) : Cardinal.{u}) := by
    have h1 := isPlayfair_iff_balanced23.1 hAP.isPlayfair
    rcases h1 with ⟨μ, hμ2, hμ3⟩
    have hμk : μ = (k : Cardinal.{u}) :=
      (hμ2.mk_line (B.isLine_diag hAP)).symm.trans hmk
    have hP_card := hμ3 Set.univ isFlat_univ hAP.isPlaneLiner
    rw [Cardinal.mk_univ, hμk] at hP_card
    simpa [pow_two] using hP_card
  have : Finite P :=
    Cardinal.lt_aleph0_iff_finite.mp (by rw [hmkP]; exact Cardinal.natCast_lt_aleph0)
  have hcard : Nat.card (B.diag hAP) = k := by
    rw [Nat.card, hmk, Cardinal.toNat_natCast]
  have hInvOp := (isInvertiblePlus_iff_forall_ternar_isInvertible hAffSp).mp hInv P hP B
  obtain ⟨_, p, q, r, s, hbp⟩ :=
    exists_booleanParallelogram_of_even_order_plus_invertible hAP B (hcard ▸ heven) hInvOp
  refine ⟨p.1, q.1, r.1, s.1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (isParallel_subliner_iff hP.1 _ _ _ _).mp hbp.1.1
  · intro heq; exact hbp.1.2.1 (by
      ext z; change z.1 ∈ line p.1 q.1 ↔ z.1 ∈ line r.1 s.1; rw [heq])
  · exact (isParallel_subliner_iff hP.1 _ _ _ _).mp hbp.1.2.2.1
  · intro heq; exact hbp.1.2.2.2 (by
      ext z; change z.1 ∈ line q.1 r.1 ↔ z.1 ∈ line p.1 s.1; rw [heq])
  · exact (isParallel_subliner_iff hP.1 _ _ _ _).mp hbp.2

/-- Proposition 36.5.5: An inversive-plus affine space of finite order `k` (with `rank X ≥ 3`)
contains a Boolean parallelogram if and only if `k` is even. -/
theorem exists_booleanParallelogram_iff_even_of_isInversivePlus (hAffSp : IsAffineSpace X)
    (hInv : IsInversivePlus X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {k : ℕ} (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :
    (∃ a b c d : X, IsBooleanParallelogram a b c d) ↔ Even k := by
  have hLI_all : ∀ (Q : Set X) (hQ : IsPlane Q) (C : AffineBase Q),
      IsLeftInversiveOp (C.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hQ)).plus :=
    ((inversivePlus_tfae hAffSp).out 1 3).mp hInv
  constructor
  · rintro ⟨u, o, w, e, hbp⟩
    have htri := hbp.1.isTriangle_abc
    let P : Set X := flatHull ({u, o, w} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have huP : u ∈ P := subset_flatHull _ (by simp)
    have hoP : o ∈ P := subset_flatHull _ (by simp)
    have hwP : w ∈ P := subset_flatHull _ (by simp)
    have heP : e ∈ P := by
      have hsub : line w e ⊆ flatHull (insert w (line u o)) :=
        (isParallel_symm hbp.1.1).1 w (refl_left _ _)
      exact flatHull_minimal hP.1 (Set.insert_subset hwP (hP.1 u huP o hoP)) (hsub (refl_right _ _))
    have hEx : HasKExchange X (rank P) := by
      rw [hP.2]; exact (isKRanked_iff_hasKExchange 3).mp hAffSp.isKRanked_three
    have hPl : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 hEx, hP.2]
    have htriP : IsTriangle (⟨u, huP⟩ : P) ⟨o, hoP⟩ ⟨w, hwP⟩ := by
      have hgen : flatHull ({⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩} : Set P) = Set.univ := by
        ext ⟨z, hz⟩; simp only [Set.mem_univ, iff_true]
        have hflat : IsFlat (Subtype.val '' flatHull ({⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩} : Set P)) := by
          intro a ha b hb t ht
          rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩
          exact ⟨⟨t, hP.1 a'.1 a'.2 b'.1 b'.2 ht⟩, isFlat_flatHull _ a' ha' b' hb' ht, rfl⟩
        have hsub : ({u, o, w} : Set X) ⊆
            Subtype.val '' flatHull ({⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩} : Set P) := by
          intro z hz'; rcases hz' with rfl | rfl | rfl
          · exact ⟨⟨z, huP⟩, subset_flatHull _ (by simp), rfl⟩
          · exact ⟨⟨z, hoP⟩, subset_flatHull _ (by simp), rfl⟩
          · exact ⟨⟨z, hwP⟩, subset_flatHull _ (by simp), rfl⟩
        rcases flatHull_minimal hflat hsub hz with ⟨v, hv, hvz⟩
        have : v = ⟨z, hz⟩ := Subtype.ext hvz; rwa [← this]
      unfold IsTriangle; rw [← rank_flatHull, hgen, hPl]
    let B : AffineBase P := ⟨⟨u, huP⟩, ⟨o, hoP⟩, ⟨w, hwP⟩, htriP⟩
    have he_diunit : (⟨e, heP⟩ : P) = B.diunit hAP := by
      refine (B.existsUnique_diunit hAP).unique ?_ (B.isParallelogram_diunit hAP)
      refine ⟨(isParallel_subliner_iff hP.1 _ _ _ _).mpr hbp.1.1, ?_,
        (isParallel_subliner_iff hP.1 _ _ _ _).mpr hbp.1.2.2.1, ?_⟩
      · intro heq; exact hbp.1.2.1 (by
          have h1 := congrArg (fun S : Set P => Subtype.val '' S) heq
          rwa [val_image_line_of_isFlat hP.1, val_image_line_of_isFlat hP.1] at h1)
      · intro heq; exact hbp.1.2.2.2 (by
          have h1 := congrArg (fun S : Set P => Subtype.val '' S) heq
          rwa [val_image_line_of_isFlat hP.1, val_image_line_of_isFlat hP.1] at h1)
    have hee : (B.toTernar hAP).plus (B.eDiag hAP) (B.eDiag hAP) = B.oDiag hAP := by
      rw [B.plus_self_eq_zero_iff hAP (B.eDiag hAP)]
      have hwu : (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) = B.w :=
        (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_w hAP).symm
      have huo : (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) = B.u :=
        (B.coordChart hAP).symm_apply_eq.mpr (B.coordChart_u hAP).symm
      rw [hwu, huo, line_comm]
      change IsParallel (line B.u B.w) (line B.o (B.diunit hAP))
      rw [← he_diunit]
      exact (isParallel_subliner_iff hP.1 _ _ _ _).mpr hbp.2
    have hLI : IsLeftInversiveOp (B.toTernar hAP).plus := hLI_all P hP B
    have hLoopOp : IsLoopOp (B.toTernar hAP).plus (B.oDiag hAP) := by
      have h := (B.toTernar hAP).operations_properties.1
      exact ⟨fun x => (h.1 x).symm, fun a b => ⟨h.2.2 a b, h.2.1 a b⟩⟩
    have hmk : #(B.diag hAP) = (k : Cardinal.{u}) :=
      (h2.subliner_two hP.1).mk_line (B.isLine_diag hAP)
    have : Finite (B.diag hAP) :=
      Cardinal.lt_aleph0_iff_finite.mp (by rw [hmk]; exact Cardinal.natCast_lt_aleph0)
    have hcard : Nat.card (B.diag hAP) = k := by
      rw [Nat.card, hmk, Cardinal.toNat_natCast]
    rw [← hcard]
    exact (exists_hasOrderTwo_iff_even_card hLoopOp (Or.inl hLI)).mp
      ⟨B.eDiag hAP, (B.oDiag_ne_eDiag hAP).symm, hee⟩
  · intro heven
    have hInvPlus : IsInvertiblePlus X := by
      rw [isInvertiblePlus_iff_forall_ternar_isInvertible hAffSp]
      intro P hP B
      let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have hLI := hLI_all P hP B
      have hU : IsUnitalOp (B.toTernar hAP).plus (B.oDiag hAP) :=
        fun x => ((B.toTernar hAP).operations_properties.1.1 x).symm
      exact isInvertibleOp_of_left_or_right_inversive hU (Or.inl hLI)
    exact exists_booleanParallelogram_of_isInvertiblePlus_even hAffSp hInvPlus h3 h2 heven

end Liner
