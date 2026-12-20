import LeanGeom.Liner.Desargues.MoufangComplete

/-!
# Inverse Desargues Theorems (Chapter 10, §10.7)

This file proves the Proclus-plane counterpart of Lemma 10.5.4 (Theorem 10.7.1), defines
paraperspective triangles (Definition 10.7.2, Exercise 10.7.3), and proves the Inverse
Desargues Theorems (Theorems 10.7.4, 10.7.6, 10.7.7 and Corollary 10.7.5).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Theorem 10.7.1.** Let `a b c` and `a' b' c'` be two centrally perspective disjoint
triangles in a Desarguesian Proclus plane `X`. If `line a c ∩ line a' c' = ∅` and
`line a b ∩ line a' b' = {x}`, then there exists `y ≠ x` such that
`line b c ∩ line b' c' = {y}` and `line x y ∩ line a c = ∅ ∧ line x y ∩ line a' c' = ∅`. -/
theorem theorem_10_7_1 (hDes : IsDesarguesian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {a b c a' b' c' x : X}
    (hdisj : DisjointTriangles a b c a' b' c')
    (hpersp : AreCentrallyPerspective a b c a' b' c')
    (hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :
    ∃ y : X, y ≠ x ∧ line b c ∩ line b' c' = {y} ∧
      line x y ∩ line a c = ∅ ∧ line x y ∩ line a' c' = ∅ := by
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  obtain ⟨o, ho⟩ := hpersp
  have hne_disj : ∀ {u v : X}, u ∈ ({a, b, c} : Set X) → v ∈ ({a', b', c'} : Set X) →
      u ≠ v := fun hu hv heq => not_mem_of_inter_eq_empty hdisj hu (heq ▸ hv)
  have haa' : a ≠ a' := hne_disj (by simp) (by simp)
  have hbb' : b ≠ b' := hne_disj (by simp) (by simp)
  have hcc' : c ≠ c' := hne_disj (by simp) (by simp)
  have hA_aa' : line o a = line a a' :=
    (line_eq_of_mem (pair_subset_line o a (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
  have hB_bb' : line o b = line b b' :=
    (line_eq_of_mem (pair_subset_line o b (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
  have hC_cc' : line o c = line c c' :=
    (line_eq_of_mem (pair_subset_line o c (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)) hcc').symm
  have hx_mem : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  -- Step 1: line b c ∩ line b' c' = {y} for some y ≠ x
  have hT_rk := hDes Set.univ hP a b c a' b' c'
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hdisj ⟨o, ho⟩
  change rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 0 ∨
    rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 2 at hT_rk
  rw [hab, hac, Set.union_empty] at hT_rk
  have hT2 : rank ({x} ∪ (line b c ∩ line b' c')) = 2 := by
    rcases hT_rk with h0 | h2
    · exfalso; exact rank_ne_zero_of_nonempty ⟨x, Or.inl rfl⟩ h0
    · exact h2
  have hbc_ne_emp : (line b c ∩ line b' c').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.union_empty, rank_singleton] at hT2
    norm_num at hT2
  obtain ⟨y, hybc, hyb'c'⟩ := hbc_ne_emp
  have hbc_ne : line b c ≠ line b' c' := fun h => by
    have hEq : line o c = line b c := by
      rw [hC_cc']; exact line_eq_of_mem (pair_subset_line b c (by simp))
        (h ▸ pair_subset_line b' c' (by simp)) hcc'
    exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o c (by simp))
  have hy_eq : line b c ∩ line b' c' = {y} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨⟨hybc, hyb'c'⟩, fun z hz => ?_⟩
    by_contra hzy
    exact hbc_ne (IsLine.eq_of_mem_two ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩
      hz.1 hybc hz.2 hyb'c' hzy)
  have hbx : b ≠ x := fun h => by
    have hEq : line o b = line a' b' := by
      rw [hB_bb']; exact line_eq_of_mem (h ▸ hx_mem.2) (pair_subset_line a' b' (by simp)) hbb'
    exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o b (by simp))
  have hyx : y ≠ x := fun h => by
    have hEq : line a b = line b c :=
      IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨b, c, ho.1.ne_bc, rfl⟩
        hx_mem.1 (pair_subset_line a b (by simp))
        (h ▸ hybc) (pair_subset_line b c (by simp)) hbx.symm
    exact ho.1.not_mem_line_ab (hEq ▸ pair_subset_line b c (by simp))
  -- Step 2: X is not projective, hence 3-long, regular, and completely regular
  have hNotProj : ¬ IsProjective X := fun hProj => by
    obtain ⟨w, hw1, hw2⟩ := hProj.inter_nonempty_of_subset_plane hP
      ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
    exact Set.notMem_empty w (hac ▸ ⟨hw1, hw2⟩)
  have h3long : IsLong X 3 := by
    by_contra hnot3
    have hle6 : #X ≤ 6 := (small_proclus_plane_structure hProcl hPlane hNotProj hnot3).2.1
    let f : Fin 7 → X := fun i => match i with
      | ⟨0, _⟩ => o | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c
      | ⟨4, _⟩ => a' | ⟨5, _⟩ => b' | ⟨6, _⟩ => c'
    have hab' : a ≠ b' := hne_disj (by simp) (by simp)
    have hac' : a ≠ c' := hne_disj (by simp) (by simp)
    have hba' : b ≠ a' := hne_disj (by simp) (by simp)
    have hbc' : b ≠ c' := hne_disj (by simp) (by simp)
    have hca' : c ≠ a' := hne_disj (by simp) (by simp)
    have hcb' : c ≠ b' := hne_disj (by simp) (by simp)
    have hf_inj : Function.Injective f := by
      intro i j hij
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
      all_goals rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | m, hj⟩ <;> try omega
      all_goals simp only [f] at hij ⊢
      all_goals first
        | exact absurd hij ho.ne_oa | exact absurd hij.symm ho.ne_oa
        | exact absurd hij ho.ne_ob | exact absurd hij.symm ho.ne_ob
        | exact absurd hij ho.ne_oc | exact absurd hij.symm ho.ne_oc
        | exact absurd hij ho.ne_oa' | exact absurd hij.symm ho.ne_oa'
        | exact absurd hij ho.ne_ob' | exact absurd hij.symm ho.ne_ob'
        | exact absurd hij ho.ne_oc' | exact absurd hij.symm ho.ne_oc'
        | exact absurd hij ho.1.ne_ab | exact absurd hij.symm ho.1.ne_ab
        | exact absurd hij ho.1.ne_ac | exact absurd hij.symm ho.1.ne_ac
        | exact absurd hij ho.1.ne_bc | exact absurd hij.symm ho.1.ne_bc
        | exact absurd hij ho.2.1.ne_ab | exact absurd hij.symm ho.2.1.ne_ab
        | exact absurd hij ho.2.1.ne_ac | exact absurd hij.symm ho.2.1.ne_ac
        | exact absurd hij ho.2.1.ne_bc | exact absurd hij.symm ho.2.1.ne_bc
        | exact absurd hij haa' | exact absurd hij.symm haa'
        | exact absurd hij hab' | exact absurd hij.symm hab'
        | exact absurd hij hac' | exact absurd hij.symm hac'
        | exact absurd hij hba' | exact absurd hij.symm hba'
        | exact absurd hij hbb' | exact absurd hij.symm hbb'
        | exact absurd hij hbc' | exact absurd hij.symm hbc'
        | exact absurd hij hca' | exact absurd hij.symm hca'
        | exact absurd hij hcb' | exact absurd hij.symm hcb'
        | exact absurd hij hcc' | exact absurd hij.symm hcc'
    have h7le : (7 : Cardinal.{u}) ≤ #X := by
      have := Cardinal.mk_le_of_injective (hf_inj.comp (ULift.down_injective (α := Fin 7)))
      simpa only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin,
        Nat.cast_ofNat] using this
    exact not_lt_of_ge (h7le.trans hle6) (by norm_num)
  have hPA : IsProaffine X := isProaffine_of_isProclus hProcl
  have h3Reg : IsKRegular X 3 := (isKRegular_iff_isKProregular_of_isLong_three h3long 3).mpr
    (isKProregular_three_of_isProclus hProcl)
  have hReg : IsRegular X := isRegular_iff_isKRegular_rank_univ.mpr (hPlane ▸ h3Reg)
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  obtain ⟨_, hPP, hBB⟩ := isCompletelyRegular_iff.mp hCR
  refine ⟨y, hyx, hy_eq, ?_⟩
  -- Step 3: Split on whether X is Playfair
  by_cases hPlay : IsPlayfair X
  · have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
    have hADA : HasAffineDesargues X := hasAffineDesargues_of_isDesarguesian hDes
    obtain ⟨y', hy'_eq, hsub_xy'⟩ := lemma_10_5_4 hAff hPlane hADA ⟨o, ho⟩ hac hab
    have hy'y : y' = y := Set.singleton_eq_singleton_iff.mp (hy'_eq.symm.trans hy_eq)
    rw [hy'y] at hsub_xy'
    have hpar_xy_ac : IsParallel (line x y) (line a c) := by
      have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
        (isFlat_line x y) (isFlat_line a c)
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hyx.symm, rfl⟩).2,
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, ho.1.ne_ac, rfl⟩).2])
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, ho.1.ne_ac, rfl⟩).2]; norm_num)
      exact ⟨hsub_xy', hcomm.mp hsub_xy'⟩
    have hpar_ac_a'c' : IsParallel (line a c) (line a' c') :=
      (isParallel_lines_iff h3rk ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩).mpr
        ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hac⟩
    have hpar_xy_a'c' : IsParallel (line x y) (line a' c') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨x, y, hyx.symm, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
        hpar_xy_ac hpar_ac_a'c'
    have hxa : x ≠ a := fun h => by
      have hEq : line o a = line a' b' := by
        rw [hA_aa']; exact line_eq_of_mem (h ▸ hx_mem.2) (pair_subset_line a' b' (by simp)) haa'
      exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o a (by simp))
    have hxa' : x ≠ a' := fun h => by
      have hEq : line o a = line a b := by
        rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a b (by simp)) (h ▸ hx_mem.1) haa'
      exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o a (by simp))
    constructor
    · by_contra hne
      have hEq : line x y = line a c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y) (isFlat_line a c)
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar_xy_ac
      have hx_ac : x ∈ line a c := hEq ▸ pair_subset_line x y (by simp)
      have hEq2 : line a b = line a c :=
        IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩
          (pair_subset_line a b (by simp)) hx_mem.1 (pair_subset_line a c (by simp)) hx_ac hxa.symm
      exact ho.1.not_mem_line_ab (hEq2 ▸ pair_subset_line a c (by simp))
    · by_contra hne
      have hEq : line x y = line a' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y) (isFlat_line a' c')
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar_xy_a'c'
      have hx_a'c' : x ∈ line a' c' := hEq ▸ pair_subset_line x y (by simp)
      have hEq2 : line a' b' = line a' c' :=
        IsLine.eq_of_mem_two ⟨a', b', ho.2.1.ne_ab, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
          (pair_subset_line a' b' (by simp)) hx_mem.2
          (pair_subset_line a' c' (by simp)) hx_a'c' hxa'.symm
      exact ho.2.1.not_mem_line_ab (hEq2 ▸ pair_subset_line a' c' (by simp))
  · -- Case 2: X is not Playfair, so any two disjoint lines in X are parallel to line a c
    have hpar_of_disj : ∀ {L₁ L₂ : Set X}, IsLine L₁ → IsLine L₂ → L₁ ∩ L₂ = ∅ →
        IsParallel L₁ (line a c) := by
      intro L₁ L₂ hL₁ hL₂ hdisjL
      have hB_ac : IsBolyaiLine (line a c) :=
        (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg (hPlane ▸ le_rfl)
          ⟨a, c, ho.1.ne_ac, rfl⟩).mpr
          ⟨line a' c', ⟨a', c', ho.2.1.ne_ac, rfl⟩, hac,
            ⟨⟨a, c, ho.1.ne_ac, rfl⟩, ⟨a', c', ho.2.1.ne_ac, rfl⟩,
              hPlane ▸ rank_mono (Set.subset_univ _)⟩⟩
      have hB_L₁ : IsBolyaiLine L₁ :=
        (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg (hPlane ▸ le_rfl) hL₁).mpr
          ⟨L₂, hL₂, hdisjL, ⟨hL₁, hL₂, hPlane ▸ rank_mono (Set.subset_univ _)⟩⟩
      by_cases hEq : L₁ = line a c
      · rw [hEq]; exact isParallel_refl _
      · by_contra hnotpar
        have hinter : (L₁ ∩ line a c).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hnotpar ((isParallel_lines_iff h3rk hL₁ ⟨a, c, ho.1.ne_ac, rfl⟩).mpr
            ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hemp⟩)
        have hconc : Concurrent L₁ (line a c) :=
          Concurrent.of_inter_nonempty_ne hL₁ ⟨a, c, ho.1.ne_ac, rfl⟩ hEq hinter
        have hflat_univ : flatHull (L₁ ∪ line a c) = Set.univ :=
          h3rk _ Set.univ (isFlat_flatHull _) isFlat_univ (Set.subset_univ _)
            (hconc.isPlane_flatHull_union.2.trans hPlane.symm)
            (by rw [hconc.isPlane_flatHull_union.2]; exact Cardinal.ofNat_lt_aleph0)
            (by rw [hconc.isPlane_flatHull_union.2])
        have hAllB : ∀ M : Set X, IsLine M → IsBolyaiLine M := fun M hM =>
          hBB L₁ (line a c) hconc hB_L₁ hB_ac M hM (hflat_univ ▸ Set.subset_univ M)
        exact hPlay (((playfair_bolyai_tfae (X := X)).out 3 1).mp (And.intro hProcl hAllB))
    have hinter_of_not_par : ∀ {L₁ L₂ : Set X}, IsLine L₁ → IsLine L₂ →
        ¬ IsParallel L₁ (line a c) → (L₁ ∩ L₂).Nonempty := by
      intro L₁ L₂ hL₁ hL₂ hnotpar
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hnotpar (hpar_of_disj hL₁ hL₂ hemp)
    -- Symmetric helper: line x y ∩ line u w = ∅ for (u, w) = (a, c) or (a', c')
    have hdisj_side : ∀ {u v w u' v' w' : X},
        DisjointTriangles u v w u' v' w' →
        ArePerspectiveFrom o u v w u' v' w' →
        line u w ∩ line u' w' = ∅ →
        line u v ∩ line u' v' = {x} →
        line v w ∩ line v' w' = {y} →
        (∀ {L₁ L₂ : Set X}, IsLine L₁ → IsLine L₂ → ¬ IsParallel L₁ (line u w) →
          (L₁ ∩ L₂).Nonempty) →
        line x y ∩ line u w = ∅ := by
      intro u v w u' v' w' hdj hp huw huv hvw hmeet
      by_contra hne
      obtain ⟨z, hz_xy, hz_uw⟩ := Set.nonempty_iff_ne_empty.mpr hne
      have hx_m : x ∈ line u v ∧ x ∈ line u' v' := by
        rw [← Set.mem_inter_iff, huv]; exact Set.mem_singleton x
      have hy_m : y ∈ line v w ∧ y ∈ line v' w' := by
        rw [← Set.mem_inter_iff, hvw]; exact Set.mem_singleton y
      have huu' : u ≠ u' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : u ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hvv' : v ≠ v' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : v ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hww' : w ≠ w' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : w ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hU_uu' : line o u = line u u' :=
        (line_eq_of_mem (pair_subset_line o u (by simp))
          (hp.2.2.2.2.2.1 ▸ pair_subset_line o u' (by simp)) huu').symm
      have hV_vv' : line o v = line v v' :=
        (line_eq_of_mem (pair_subset_line o v (by simp))
          (hp.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp)) hvv').symm
      have hW_ww' : line o w = line w w' :=
        (line_eq_of_mem (pair_subset_line o w (by simp))
          (hp.2.2.2.2.2.2.2.1 ▸ pair_subset_line o w' (by simp)) hww').symm
      have hxu : x ≠ u := fun h => by
        have hEq : line o u = line u' v' := by
          rw [hU_uu']; exact line_eq_of_mem (h ▸ hx_m.2) (pair_subset_line u' v' (by simp)) huu'
        exact hp.o_not_mem_a'b' (hEq ▸ pair_subset_line o u (by simp))
      have hxv : x ≠ v := fun h => by
        have hEq : line o v = line u' v' := by
          rw [hV_vv']; exact line_eq_of_mem (h ▸ hx_m.2) (pair_subset_line u' v' (by simp)) hvv'
        exact hp.o_not_mem_a'b' (hEq ▸ pair_subset_line o v (by simp))
      have hyv : y ≠ v := fun h => by
        have hEq : line o v = line v' w' := by
          rw [hV_vv']; exact line_eq_of_mem (h ▸ hy_m.2) (pair_subset_line v' w' (by simp)) hvv'
        exact hp.o_not_mem_b'c' (hEq ▸ pair_subset_line o v (by simp))
      have hyw : y ≠ w := fun h => by
        have hEq : line o w = line v' w' := by
          rw [hW_ww']; exact line_eq_of_mem (h ▸ hy_m.2) (pair_subset_line v' w' (by simp)) hww'
        exact hp.o_not_mem_b'c' (hEq ▸ pair_subset_line o w (by simp))
      have hzx : z ≠ x := fun h => by
        have hEq : line u v = line u w :=
          IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩
            (pair_subset_line u v (by simp)) hx_m.1
            (pair_subset_line u w (by simp)) (h ▸ hz_uw) hxu.symm
        exact hp.1.not_mem_line_ab (hEq ▸ pair_subset_line u w (by simp))
      have hzy : z ≠ y := fun h => by
        have hEq : line v w = line u w :=
          IsLine.eq_of_mem_two ⟨v, w, hp.1.ne_bc, rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩
            hy_m.1 (pair_subset_line v w (by simp))
            (h ▸ hz_uw) (pair_subset_line u w (by simp)) hyw
        exact hp.1.not_mem_line_ac (hEq ▸ pair_subset_line v w (by simp))
      have hzu : z ≠ u := fun h => by
        have hEq : line u v = line x y :=
          IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨x, y, hyx.symm, rfl⟩
            (pair_subset_line u v (by simp)) hx_m.1 (h ▸ hz_xy)
            (pair_subset_line x y (by simp)) hxu.symm
        have hy_uv : y ∈ line u v := hEq ▸ pair_subset_line x y (by simp)
        have hEq2 : line u v = line v w :=
          IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨v, w, hp.1.ne_bc, rfl⟩
            (pair_subset_line u v (by simp)) hy_uv (pair_subset_line v w (by simp)) hy_m.1 hyv.symm
        exact hp.1.not_mem_line_ab (hEq2 ▸ pair_subset_line v w (by simp))
      have hzw' : z ≠ w' := fun h => by
        subst h
        exact Set.notMem_empty z (huw ▸ ⟨hz_uw, pair_subset_line u' z (by simp)⟩)
      have hoa_not_par : ¬ IsParallel (line o u) (line u w) := fun hpar => by
        have hEq : line o u = line u w :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line o u) (isFlat_line u w)
            ⟨u, pair_subset_line o u (by simp), pair_subset_line u w (by simp)⟩).mp hpar
        exact hp.o_not_mem_ac (hEq ▸ pair_subset_line o u (by simp))
      obtain ⟨u'', hu''_ou, hu''_zw'⟩ := hmeet ⟨o, u, hp.ne_oa, rfl⟩ ⟨z, w', hzw', rfl⟩ hoa_not_par
      have hu''_ne_o : u'' ≠ o := fun h => by
        have hEq : line o w = line z w' := by
          rw [hp.2.2.2.2.2.2.2.1]
          exact line_eq_of_mem (h ▸ hu''_zw') (pair_subset_line z w' (by simp)) hp.ne_oc'
        have hz_ow : z ∈ line o w := hEq ▸ pair_subset_line z w' (by simp)
        have hzw : z ≠ w := fun h2 => by
          have hEq2 : line v w = line x y :=
            IsLine.eq_of_mem_two ⟨v, w, hp.1.ne_bc, rfl⟩ ⟨x, y, hyx.symm, rfl⟩
              hy_m.1 (pair_subset_line v w (by simp))
              (pair_subset_line x y (by simp)) (h2 ▸ hz_xy) hyw
          have hx_vw : x ∈ line v w := hEq2 ▸ pair_subset_line x y (by simp)
          have hEq3 : line u v = line v w :=
            IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨v, w, hp.1.ne_bc, rfl⟩
              hx_m.1 (pair_subset_line u v (by simp)) hx_vw (pair_subset_line v w (by simp)) hxv
          exact hp.1.not_mem_line_ab (hEq3 ▸ pair_subset_line v w (by simp))
        have hEq2 : line o w = line u w :=
          IsLine.eq_of_mem_two ⟨o, w, hp.ne_oc, rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩
            hz_ow (pair_subset_line o w (by simp)) hz_uw (pair_subset_line u w (by simp)) hzw
        exact hp.o_not_mem_ac (hEq2 ▸ pair_subset_line o w (by simp))
      have hu''_ne_u : u'' ≠ u := fun h => by
        have hEq : line z w' = line u w :=
          IsLine.eq_of_mem_two ⟨z, w', hzw', rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩
            (pair_subset_line z w' (by simp)) (h ▸ hu''_zw') hz_uw
            (pair_subset_line u w (by simp)) hzu
        exact Set.notMem_empty w' (huw ▸ ⟨hEq ▸ pair_subset_line z w' (by simp),
          pair_subset_line u' w' (by simp)⟩)
      have hu''_ne_u' : u'' ≠ u' := fun h => by
        have hu'_zw' : u' ∈ line z w' := h ▸ hu''_zw'
        have hEq : line z w' = line u' w' :=
          IsLine.eq_of_mem_two ⟨z, w', hzw', rfl⟩ ⟨u', w', hp.2.1.ne_ac, rfl⟩
            hu'_zw' (pair_subset_line z w' (by simp))
            (pair_subset_line u' w' (by simp)) (pair_subset_line u' w' (by simp)) hp.2.1.ne_ac
        exact Set.notMem_empty z (huw ▸ ⟨hz_uw, hEq ▸ pair_subset_line z w' (by simp)⟩)
      have hu''_not_v'w' : u'' ∉ line v' w' := fun h => by
        have hu''w' : u'' ≠ w' := fun h2 =>
          hp.2.2.2.2.2.2.2.2.2.1 (by
            rw [hp.2.2.2.2.2.2.2.1]
            exact (line_eq_of_mem (pair_subset_line o u (by simp)) (h2 ▸ hu''_ou) hp.ne_oc').symm)
        have hEq : line z w' = line v' w' :=
          IsLine.eq_of_mem_two ⟨z, w', hzw', rfl⟩ ⟨v', w', hp.2.1.ne_bc, rfl⟩
            hu''_zw' (pair_subset_line z w' (by simp)) h (pair_subset_line v' w' (by simp)) hu''w'
        have hz_v'w' : z ∈ line v' w' := hEq ▸ pair_subset_line z w' (by simp)
        have hEq2 : line x y = line v' w' :=
          IsLine.eq_of_mem_two ⟨x, y, hyx.symm, rfl⟩ ⟨v', w', hp.2.1.ne_bc, rfl⟩
            hz_xy (pair_subset_line x y (by simp)) hz_v'w' hy_m.2 hzy
        have hx_v'w' : x ∈ line v' w' := hEq2 ▸ pair_subset_line x y (by simp)
        have hxv' : x ≠ v' := fun h2 => by
          have hEq3 : line o v = line u v := by
            rw [hV_vv']; exact line_eq_of_mem (pair_subset_line u v (by simp)) (h2 ▸ hx_m.1) hvv'
          exact hp.o_not_mem_ab (hEq3 ▸ pair_subset_line o v (by simp))
        have hEq3 : line u' v' = line v' w' :=
          IsLine.eq_of_mem_two ⟨u', v', hp.2.1.ne_ab, rfl⟩ ⟨v', w', hp.2.1.ne_bc, rfl⟩
            hx_m.2 (pair_subset_line u' v' (by simp)) hx_v'w'
            (pair_subset_line v' w' (by simp)) hxv'
        exact hp.2.1.not_mem_line_ab (hEq3 ▸ pair_subset_line v' w' (by simp))
      have hT_u''v'w' : IsTriangle u'' v' w' := by
        have hpl := isPlane_flatHull_insert ⟨v', w', hp.2.1.ne_bc, rfl⟩ hu''_not_v'w'
        rw [← flatHull_pair v' w', flatHull_insert_flatHull] at hpl
        change rank ({u'', v', w'} : Set X) = 3; rw [← rank_flatHull]; exact hpl.2
      have hdj2 : DisjointTriangles u v w u'' v' w' := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ⟨ht1, ht2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl
        · rcases ht2 with rfl | rfl | rfl
          · exact hu''_ne_u rfl
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({t, v, w} : Set X)) (by simp)
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({t, v, w} : Set X)) (by simp)
        · rcases ht2 with rfl | rfl | rfl
          · exact hp.2.2.2.2.2.2.2.2.1 (line_eq_of_mem (pair_subset_line o u (by simp))
              hu''_ou hp.ne_ob).symm
          · exact hvv' rfl
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, t, w} : Set X)) (by simp)
        · rcases ht2 with rfl | rfl | rfl
          · exact hp.2.2.2.2.2.2.2.2.2.1 (line_eq_of_mem (pair_subset_line o u (by simp))
              hu''_ou hp.ne_oc).symm
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, v, t} : Set X)) (by simp)
          · exact hww' rfl
      have hpersp2 : AreCentrallyPerspective u v w u'' v' w' :=
        ⟨o, hp.1, hT_u''v'w', hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
          (line_eq_of_mem (pair_subset_line o u (by simp)) hu''_ou hu''_ne_o.symm).symm,
          hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩
      have huv_not_par : ¬ IsParallel (line u v) (line u w) := fun hpar => by
        have hEq : line u v = line u w :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u v) (isFlat_line u w)
            ⟨u, pair_subset_line u v (by simp), pair_subset_line u w (by simp)⟩).mp hpar
        exact hp.1.not_mem_line_ab (hEq ▸ pair_subset_line u w (by simp))
      obtain ⟨x', hx'_uv, hx'_u''v'⟩ :=
        hmeet ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨u'', v', hT_u''v'w'.ne_ab, rfl⟩ huv_not_par
      have hx'x : x' ≠ x := fun h => by
        have hEq : line u' v' = line u'' v' :=
          IsLine.eq_of_mem_two ⟨u', v', hp.2.1.ne_ab, rfl⟩ ⟨u'', v', hT_u''v'w'.ne_ab, rfl⟩
            (b := v') hx_m.2 (pair_subset_line u' v' (by simp))
            (h ▸ hx'_u''v') (pair_subset_line u'' v' (by simp)) (fun h2 => by
              have hEq2 : line o v = line u v := by
                rw [hV_vv']
                exact line_eq_of_mem (pair_subset_line u v (by simp)) (h2 ▸ hx_m.1) hvv'
              exact hp.o_not_mem_ab (hEq2 ▸ pair_subset_line o v (by simp)))
        have hu''_u'v' : u'' ∈ line u' v' := hEq ▸ pair_subset_line u'' v' (by simp)
        have hEq2 : line o u = line u' v' :=
          (line_eq_of_mem (hp.2.2.2.2.2.1 ▸ pair_subset_line o u' (by simp))
            hu''_ou hu''_ne_u'.symm).symm.trans
            (line_eq_of_mem (pair_subset_line u' v' (by simp)) hu''_u'v' hu''_ne_u'.symm)
        exact hp.o_not_mem_a'b' (hEq2 ▸ pair_subset_line o u (by simp))
      -- By Desargues on (u, v, w) and (u'', v', w'), x' ∈ line y z = line x y
      set T₂ : Set X :=
        (line u v ∩ line u'' v') ∪ (line v w ∩ line v' w') ∪ (line u w ∩ line u'' w')
      have hT₂_rk := hDes Set.univ hP u v w u'' v' w'
        (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
        (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hdj2 hpersp2
      have hy_T₂ : y ∈ T₂ := Or.inl (Or.inr hy_m)
      have hz_T₂ : z ∈ T₂ := Or.inr ⟨hz_uw,
        (line_eq_of_mem hu''_zw' (pair_subset_line z w' (by simp)) hT_u''v'w'.ne_ac).symm ▸
          pair_subset_line z w' (by simp)⟩
      have hT₂_2 : rank T₂ = 2 := by
        rcases hT₂_rk with h0 | h2
        · exfalso; exact rank_ne_zero_of_nonempty ⟨y, hy_T₂⟩ h0
        · exact h2
      have hFT₂ : IsLine (flatHull T₂) :=
        (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull T₂, by rw [rank_flatHull, hT₂_2]⟩
      have hx'_yz : x' ∈ line y z := by
        rw [hFT₂.line_eq (subset_flatHull T₂ hy_T₂) (subset_flatHull T₂ hz_T₂) hzy.symm]
        exact subset_flatHull T₂ (Or.inl (Or.inl ⟨hx'_uv, hx'_u''v'⟩))
      have hyz_xy : line y z = line x y :=
        line_eq_of_mem (pair_subset_line x y (by simp)) hz_xy hzy.symm
      have hEq_uv_xy : line u v = line x y :=
        IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨x, y, hyx.symm, rfl⟩
          hx_m.1 hx'_uv (pair_subset_line x y (by simp)) (hyz_xy ▸ hx'_yz) hx'x.symm
      have hy_uv : y ∈ line u v := hEq_uv_xy ▸ pair_subset_line x y (by simp)
      have hEq_uv_vw : line u v = line v w :=
        IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨v, w, hp.1.ne_bc, rfl⟩
          (pair_subset_line u v (by simp)) hy_uv (pair_subset_line v w (by simp)) hy_m.1 hyv.symm
      exact hp.1.not_mem_line_ab (hEq_uv_vw ▸ pair_subset_line v w (by simp))
    constructor
    · exact hdisj_side hdisj ho hac hab hy_eq hinter_of_not_par
    · have hdisj' : DisjointTriangles a' b' c' a b c := by
        unfold DisjointTriangles at hdisj ⊢; rwa [Set.inter_comm]
      have ho' : ArePerspectiveFrom o a' b' c' a b c := by
        rcases ho with ⟨h1, h2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
        exact ⟨h2, h1, hea ▸ hLa, heb ▸ hLb, hec ▸ hLc, hea.symm, heb.symm, hec.symm,
          by rwa [← hea, ← heb], by rwa [← hea, ← hec], by rwa [← heb, ← hec]⟩
      have hpar_ac_a'c' : IsParallel (line a c) (line a' c') :=
        (isParallel_lines_iff h3rk ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩).mpr
          ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hac⟩
      exact hdisj_side hdisj' ho' (Set.inter_comm _ _ ▸ hac) (Set.inter_comm _ _ ▸ hab)
        (Set.inter_comm _ _ ▸ hy_eq) (fun hL₁ hL₂ hnotpar =>
          hinter_of_not_par hL₁ hL₂ fun hpar =>
            hnotpar (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
              hL₁ ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩ hpar hpar_ac_a'c'))

/-- **Definition 10.7.2.** Two triangles `a b c` and `a' b' c'` in `X` are *paraperspective*
if there exist pairwise distinct paraconcurrent lines `A, B, C` with `a, a' ∈ A`,
`b, b' ∈ B`, `c, c' ∈ C`. -/
def AreParaperspective (a b c a' b' c' : X) : Prop :=
  IsTriangle a b c ∧ IsTriangle a' b' c' ∧
    ∃ A B C : Set X, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      AreParaconcurrent ({A, B, C} : Set (Set X)) ∧
      a ∈ A ∧ a' ∈ A ∧ b ∈ B ∧ b' ∈ B ∧ c ∈ C ∧ c' ∈ C

/-- **Exercise 10.7.3.** Two disjoint triangles `a b c` and `a' b' c'` are paraperspective
if and only if the lines `line a a'`, `line b b'`, `line c c'` are pairwise distinct and
paraconcurrent. -/
theorem areParaperspective_iff_of_disjoint {a b c a' b' c' : X}
    (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c') :
    AreParaperspective a b c a' b' c' ↔
      line a a' ≠ line b b' ∧ line a a' ≠ line c c' ∧ line b b' ≠ line c c' ∧
      AreParaconcurrent ({line a a', line b b', line c c'} : Set (Set X)) := by
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  constructor
  · rintro ⟨_, _, A, B, C, hAB, hAC, hBC, hpara, haA, ha'A, hbB, hb'B, hcC, hc'C⟩
    have hA : line a a' = A := (hpara.isLine (by simp)).line_eq haA ha'A haa'
    have hB : line b b' = B := (hpara.isLine (by simp)).line_eq hbB hb'B hbb'
    have hC : line c c' = C := (hpara.isLine (by simp)).line_eq hcC hc'C hcc'
    rw [hA, hB, hC]
    exact ⟨hAB, hAC, hBC, hpara⟩
  · rintro ⟨hAB, hAC, hBC, hpara⟩
    exact ⟨hT1, hT2, line a a', line b b', line c c', hAB, hAC, hBC, hpara,
      pair_subset_line a a' (by simp), pair_subset_line a a' (by simp),
      pair_subset_line b b' (by simp), pair_subset_line b b' (by simp),
      pair_subset_line c c' (by simp), pair_subset_line c c' (by simp)⟩

/-- **Theorem 10.7.4.** Let `X` be a proaffine regular liner satisfying `HasAffineDesargues`,
and let `a b c`, `a' b' c'` be disjoint triangles such that `line a a'`, `line b b'`,
`line c c'` are pairwise distinct. If `line a b ∥ line a' b'`, `line b c ∥ line b' c'`, and
`line a c ∥ line a' c'`, then `a b c` and `a' b' c'` are paraperspective. -/
theorem areParaperspective_of_parallel_sides (hPA : IsProaffine X) (hReg : IsRegular X)
    (hADA : HasAffineDesargues X) {a b c a' b' c' : X}
    (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c')
    (hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c'))
    (hac : IsParallel (line a c) (line a' c')) :
    AreParaperspective a b c a' b' c' := by
  have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have hWM : IsWeaklyModular X :=
    ((weaklyModular_char_tfae (X := X)).out 3 1).mp (And.intro hRank hW)
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  let A := line a a'
  let B := line b b'
  let C := line c c'
  have hA : IsLine A := ⟨a, a', haa', rfl⟩
  have hB : IsLine B := ⟨b, b', hbb', rfl⟩
  have hC : IsLine C := ⟨c, c', hcc', rfl⟩
  have hcop_AB : rank (A ∪ B) ≤ 3 := by
    have hle : rank (line a b ∪ line a' b') ≤ 3 :=
      ((isParallel_lines_iff h3rk ⟨a, b, hT1.ne_ab, rfl⟩ ⟨a', b', hT2.ne_ab, rfl⟩).mp hab).1
    have hsub : A ∪ B ⊆ flatHull (line a b ∪ line a' b') := Set.union_subset
      (isFlat_flatHull _ a (subset_flatHull _ (Or.inl (pair_subset_line a b (by simp))))
        a' (subset_flatHull _ (Or.inr (pair_subset_line a' b' (by simp)))))
      (isFlat_flatHull _ b (subset_flatHull _ (Or.inl (pair_subset_line a b (by simp))))
        b' (subset_flatHull _ (Or.inr (pair_subset_line a' b' (by simp)))))
    exact (rank_mono hsub).trans ((rank_flatHull _).trans_le hle)
  have hcop_BC : rank (B ∪ C) ≤ 3 := by
    have hle : rank (line b c ∪ line b' c') ≤ 3 :=
      ((isParallel_lines_iff h3rk ⟨b, c, hT1.ne_bc, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩).mp hbc).1
    have hsub : B ∪ C ⊆ flatHull (line b c ∪ line b' c') := Set.union_subset
      (isFlat_flatHull _ b (subset_flatHull _ (Or.inl (pair_subset_line b c (by simp))))
        b' (subset_flatHull _ (Or.inr (pair_subset_line b' c' (by simp)))))
      (isFlat_flatHull _ c (subset_flatHull _ (Or.inl (pair_subset_line b c (by simp))))
        c' (subset_flatHull _ (Or.inr (pair_subset_line b' c' (by simp)))))
    exact (rank_mono hsub).trans ((rank_flatHull _).trans_le hle)
  have hcop_AC : rank (A ∪ C) ≤ 3 := by
    have hle : rank (line a c ∪ line a' c') ≤ 3 :=
      ((isParallel_lines_iff h3rk ⟨a, c, hT1.ne_ac, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩).mp hac).1
    have hsub : A ∪ C ⊆ flatHull (line a c ∪ line a' c') := Set.union_subset
      (isFlat_flatHull _ a (subset_flatHull _ (Or.inl (pair_subset_line a c (by simp))))
        a' (subset_flatHull _ (Or.inr (pair_subset_line a' c' (by simp)))))
      (isFlat_flatHull _ c (subset_flatHull _ (Or.inl (pair_subset_line a c (by simp))))
        c' (subset_flatHull _ (Or.inr (pair_subset_line a' c' (by simp)))))
    exact (rank_mono hsub).trans ((rank_flatHull _).trans_le hle)
  rw [areParaperspective_iff_of_disjoint hT1 hT2 hdisj]
  refine ⟨hAB, hAC, hBC, ?_⟩
  by_cases hO : ((A ∩ B) ∪ (B ∩ C) ∪ (A ∩ C)).Nonempty
  · right
    -- Symmetric helper: if o ∈ U ∩ V (two of A, B, C), then o lies in the third line W
    have hconc_of_inter : ∀ {u v w u' v' w' o : X},
        IsTriangle u v w → IsTriangle u' v' w' → DisjointTriangles u v w u' v' w' →
        line u u' ≠ line v v' → line u u' ≠ line w w' → line v v' ≠ line w w' →
        IsParallel (line u v) (line u' v') → IsParallel (line v w) (line v' w') →
        IsParallel (line u w) (line u' w') →
        o ∈ line u u' ∩ line v v' → o ∈ line w w' := by
      intro u v w u' v' w' o hTu hTu' hdj hUV hUW hVW huv hvw huw ⟨hoU, hoV⟩
      have huu' : u ≠ u' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : u ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hvv' : v ≠ v' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : v ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hww' : w ≠ w' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : w ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hou : o ≠ u := fun h => by
        have hEq1 : line u v = line v v' :=
          line_eq_of_mem (h ▸ hoV) (pair_subset_line v v' (by simp)) hTu.ne_ab
        have hEq2 : line v v' = line u' v' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v v') (isFlat_line u' v')
            ⟨v', pair_subset_line v v' (by simp), pair_subset_line u' v' (by simp)⟩).mp
            (hEq1 ▸ huv)
        exact hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
          (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp))
          (h ▸ hoV) (hEq2 ▸ pair_subset_line u' v' (by simp)) huu')
      have hou' : o ≠ u' := fun h => by
        have hEq1 : line u' v' = line v v' :=
          line_eq_of_mem (h ▸ hoV) (pair_subset_line v v' (by simp)) hTu'.ne_ab
        have hEq2 : line v v' = line u v :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v v') (isFlat_line u v)
            ⟨v, pair_subset_line v v' (by simp), pair_subset_line u v (by simp)⟩).mp
            (hEq1 ▸ huv.symm)
        exact hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
          (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp))
          (hEq2 ▸ pair_subset_line u v (by simp)) (h ▸ hoV) huu')
      have hov : o ≠ v := fun h => by
        have hEq1 : line u v = line u u' :=
          line_eq_of_mem (pair_subset_line u u' (by simp)) (h ▸ hoU) hTu.ne_ab
        have hEq2 : line u u' = line u' v' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u u') (isFlat_line u' v')
            ⟨u', pair_subset_line u u' (by simp), pair_subset_line u' v' (by simp)⟩).mp
            (hEq1 ▸ huv)
        exact hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
          (h ▸ hoU) (hEq2 ▸ pair_subset_line u' v' (by simp))
          (pair_subset_line v v' (by simp)) (pair_subset_line v v' (by simp)) hvv')
      have hov' : o ≠ v' := fun h => by
        have hEq1 : line u' v' = line u u' :=
          line_eq_of_mem (pair_subset_line u u' (by simp)) (h ▸ hoU) hTu'.ne_ab
        have hEq2 : line u u' = line u v :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u u') (isFlat_line u v)
            ⟨u, pair_subset_line u u' (by simp), pair_subset_line u v (by simp)⟩).mp
            (hEq1 ▸ huv.symm)
        exact hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
          (hEq2 ▸ pair_subset_line u v (by simp)) (h ▸ hoU)
          (pair_subset_line v v' (by simp)) (pair_subset_line v v' (by simp)) hvv')
      have how : o ≠ w := fun h => by
        have hEq1 : line u w = line u u' :=
          line_eq_of_mem (pair_subset_line u u' (by simp)) (h ▸ hoU) hTu.ne_ac
        have hEq2 : line u u' = line u' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u u') (isFlat_line u' w')
            ⟨u', pair_subset_line u u' (by simp), pair_subset_line u' w' (by simp)⟩).mp
            (hEq1 ▸ huw)
        exact hUW (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨w, w', hww', rfl⟩
          (h ▸ hoU) (hEq2 ▸ pair_subset_line u' w' (by simp))
          (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww')
      have ho_not_vw : o ∉ line v w := fun h => by
        have hEq1 : line v v' = line v w :=
          (line_eq_of_mem hoV (pair_subset_line v v' (by simp)) hov).symm.trans
            (line_eq_of_mem h (pair_subset_line v w (by simp)) hov)
        have hEq2 : line v w = line v' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line v' w')
            ⟨v', hEq1 ▸ pair_subset_line v v' (by simp), pair_subset_line v' w' (by simp)⟩).mp hvw
        exact hVW (IsLine.eq_of_mem_two ⟨v, v', hvv', rfl⟩ ⟨w, w', hww', rfl⟩
          (hEq1 ▸ pair_subset_line v w (by simp)) (hEq1 ▸ hEq2 ▸ pair_subset_line v' w' (by simp))
          (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww')
      have huv_disj : line u v ∩ line u' v' = ∅ := by
        by_contra hne
        have hEq : line u v = line u' v' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u v) (isFlat_line u' v')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp huv
        have hEq2 : line u u' = line u v :=
          IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨u, v, hTu.ne_ab, rfl⟩
            (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp))
            (pair_subset_line u v (by simp)) (hEq ▸ pair_subset_line u' v' (by simp)) huu'
        exact hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
          (hEq2 ▸ pair_subset_line u v (by simp)) (hEq2 ▸ hEq ▸ pair_subset_line u' v' (by simp))
          (pair_subset_line v v' (by simp)) (pair_subset_line v v' (by simp)) hvv')
      have hvw_disj : line v w ∩ line v' w' = ∅ := by
        by_contra hne
        have hEq : line v w = line v' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line v' w')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp hvw
        have hEq2 : line v v' = line v w :=
          IsLine.eq_of_mem_two ⟨v, v', hvv', rfl⟩ ⟨v, w, hTu.ne_bc, rfl⟩
            (pair_subset_line v v' (by simp)) (pair_subset_line v v' (by simp))
            (pair_subset_line v w (by simp)) (hEq ▸ pair_subset_line v' w' (by simp)) hvv'
        exact hVW (IsLine.eq_of_mem_two ⟨v, v', hvv', rfl⟩ ⟨w, w', hww', rfl⟩
          (hEq2 ▸ pair_subset_line v w (by simp)) (hEq2 ▸ hEq ▸ pair_subset_line v' w' (by simp))
          (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww')
      -- In the plane P_vw := flatHull (line v w ∪ line v' w'), line o w meets line v' w' at w''
      have hP_vw : IsPlane (flatHull (line v w ∪ line v' w')) := by
        have hle := ((isParallel_lines_iff h3rk ⟨v, w, hTu.ne_bc, rfl⟩
          ⟨v', w', hTu'.ne_bc, rfl⟩).mp hvw).1
        have hv'_not : v' ∉ line v w := fun h =>
          Set.notMem_empty v' (hvw_disj ▸ ⟨h, pair_subset_line v' w' (by simp)⟩)
        have hpl := isPlane_flatHull_insert ⟨v, w, hTu.ne_bc, rfl⟩ hv'_not
        have hge : (3 : Cardinal.{u}) ≤ rank (line v w ∪ line v' w') := by
          calc (3 : Cardinal.{u}) = rank (flatHull (insert v' (line v w))) := hpl.2.symm
            _ = rank (insert v' (line v w)) := rank_flatHull _
            _ ≤ rank (line v w ∪ line v' w') :=
                rank_mono (Set.insert_subset (Or.inr (pair_subset_line v' w' (by simp)))
                  Set.subset_union_left)
        exact ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact le_antisymm hle hge⟩
      have ho_Pvw : o ∈ flatHull (line v w ∪ line v' w') :=
        isFlat_flatHull _ v (subset_flatHull _ (Or.inl (pair_subset_line v w (by simp))))
          v' (subset_flatHull _ (Or.inr (pair_subset_line v' w' (by simp)))) hoV
      have how_ne_vw : line o w ≠ line v w := fun h =>
        ho_not_vw (h ▸ pair_subset_line o w (by simp))
      obtain ⟨w'', ⟨hw''_ow, hw''_v'w'⟩, _⟩ := proclus_postulate hProcl hP_vw
        ⟨v, w, hTu.ne_bc, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩ ⟨o, w, how, rfl⟩
        (Set.subset_union_left.trans (subset_flatHull _))
        (Set.subset_union_right.trans (subset_flatHull _))
        (hP_vw.1 o ho_Pvw w (subset_flatHull _ (Or.inl (pair_subset_line v w (by simp)))))
        (Set.disjoint_iff_inter_eq_empty.mpr hvw_disj)
        ⟨w, ⟨pair_subset_line o w (by simp), pair_subset_line v w (by simp)⟩, fun z hz => by
          by_contra hzw
          exact how_ne_vw (IsLine.eq_of_mem_two ⟨o, w, how, rfl⟩ ⟨v, w, hTu.ne_bc, rfl⟩
            hz.1 (pair_subset_line o w (by simp)) hz.2 (pair_subset_line v w (by simp)) hzw)⟩
      have how'' : o ≠ w'' := fun h => by
        have hEq1 : line v v' = line v' w' :=
          (line_eq_of_mem hoV (pair_subset_line v v' (by simp)) hov').symm.trans
            (line_eq_of_mem (h ▸ hw''_v'w') (pair_subset_line v' w' (by simp)) hov')
        have hEq2 : line v w = line v' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line v' w')
            ⟨v, pair_subset_line v w (by simp), hEq1 ▸ pair_subset_line v v' (by simp)⟩).mp hvw
        exact Set.notMem_empty v (hvw_disj ▸ ⟨pair_subset_line v w (by simp),
          hEq2 ▸ pair_subset_line v w (by simp)⟩)
      have hw''_not_u'v' : w'' ∉ line u' v' := fun h => by
        have hv'w'' : v' ≠ w'' := fun h2 =>
          ho_not_vw (by
            have hEq : line o w = line v v' :=
              line_eq_of_mem hoV (h2 ▸ pair_subset_line v v' (by simp)) how'' |>
                fun h3 => (line_eq_of_mem (pair_subset_line o w (by simp))
                hw''_ow how'').symm.trans h3
            exact absurd (hEq ▸ pair_subset_line o w (by simp)) (fun hwV =>
              hVW (IsLine.eq_of_mem_two ⟨v, v', hvv', rfl⟩ ⟨w, w', hww', rfl⟩
                hwV (by
                  have hEq2 : line v w = line v v' :=
                    line_eq_of_mem (pair_subset_line v v' (by simp)) hwV hTu.ne_bc
                  exact absurd (hEq2 ▸ pair_subset_line v v' (by simp)) (fun hv'_vw =>
                    Set.notMem_empty v' (hvw_disj ▸ ⟨hv'_vw, pair_subset_line v' w' (by simp)⟩)))
                (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww')))
        have hEq : line u' v' = line v' w' :=
          IsLine.eq_of_mem_two ⟨u', v', hTu'.ne_ab, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩
            (pair_subset_line u' v' (by simp)) h (pair_subset_line v' w' (by simp))
            hw''_v'w' hv'w''
        exact hTu'.not_mem_line_ab (hEq ▸ pair_subset_line v' w' (by simp))
      have hT_u'v'w'' : IsTriangle u' v' w'' := by
        have hpl := isPlane_flatHull_insert ⟨u', v', hTu'.ne_ab, rfl⟩ hw''_not_u'v'
        rw [← flatHull_pair u' v', flatHull_insert_flatHull] at hpl
        have hset : ({w'', u', v'} : Set X) = {u', v', w''} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({u', v', w''} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
      have hpersp_o : ArePerspectiveFrom o u v w u' v' w'' := by
        have h1 : line o u = line u u' :=
          line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou
        have h1' : line o u' = line u u' :=
          line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou'
        have h2 : line o v = line v v' :=
          line_eq_of_mem hoV (pair_subset_line v v' (by simp)) hov
        have h2' : line o v' = line v v' :=
          line_eq_of_mem hoV (pair_subset_line v v' (by simp)) hov'
        refine ⟨hTu, hT_u'v'w'', ⟨o, u, hou, rfl⟩, ⟨o, v, hov, rfl⟩, ⟨o, w, how, rfl⟩,
          h1.trans h1'.symm, h2.trans h2'.symm,
          (line_eq_of_mem (pair_subset_line o w (by simp)) hw''_ow how'').symm,
          by rw [h1, h2]; exact hUV,
          fun heq => by
            have hwU : w ∈ line u u' := h1 ▸ heq ▸ pair_subset_line o w (by simp)
            have hEq1 : line u w = line u u' :=
              line_eq_of_mem (pair_subset_line u u' (by simp)) hwU hTu.ne_ac
            have hEq2 : line u u' = line u' w' :=
              (isParallel_iff_eq_of_inter_nonempty (isFlat_line u u') (isFlat_line u' w')
                ⟨u', pair_subset_line u u' (by simp), pair_subset_line u' w' (by simp)⟩).mp
                (hEq1 ▸ huw)
            exact hUW (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨w, w', hww', rfl⟩
              hwU (hEq2 ▸ pair_subset_line u' w' (by simp))
              (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww'),
          fun heq => ho_not_vw (by
            have hEq : line v w = line v v' :=
              line_eq_of_mem (pair_subset_line v v' (by simp))
                (h2 ▸ heq ▸ pair_subset_line o w (by simp)) hTu.ne_bc
            exact hEq ▸ hoV)⟩
      -- Show line u w ∩ line u' w'' = ∅ (via ADA if coplanar, or Theorem 10.2.1 if distinct planes)
      have huw''_disj : line u w ∩ line u' w'' = ∅ := by
        have hvw''_eq : line v' w'' = line v' w' :=
          line_eq_of_mem (pair_subset_line v' w' (by simp)) hw''_v'w' hT_u'v'w''.ne_bc
        by_cases hPQ : flatHull ({u, v, w} : Set X) = flatHull ({u', v', w''} : Set X)
        · have hPl : IsPlane (flatHull ({u, v, w} : Set X)) :=
            ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hTu⟩
          exact hADA _ hPl u v w u' v' w''
            (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
            (subset_flatHull _ (by simp))
            (hPQ ▸ subset_flatHull _ (by simp)) (hPQ ▸ subset_flatHull _ (by simp))
            (hPQ ▸ subset_flatHull _ (by simp)) ⟨o, hpersp_o⟩ huv_disj (hvw''_eq ▸ hvw_disj)
        · have hdisj2 : DisjointTriangles u v w u' v' w'' := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro t ⟨ht1, ht2⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
            rcases ht1 with rfl | rfl | rfl
            · rcases ht2 with rfl | rfl | rfl
              · exact huu' rfl
              · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({t, v, w} : Set X)) (by simp)
              · exact hpersp_o.2.2.2.2.2.2.2.2.2.1 (by
                  rw [hpersp_o.2.2.2.2.2.2.2.1])
            · rcases ht2 with rfl | rfl | rfl
              · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, t, w} : Set X)) (by simp)
              · exact hvv' rfl
              · exact Set.notMem_empty t (hvw_disj ▸ ⟨pair_subset_line t w (by simp), hw''_v'w'⟩)
            · rcases ht2 with rfl | rfl | rfl
              · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, v, t} : Set X)) (by simp)
              · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, v, t} : Set X)) (by simp)
              · exact Set.notMem_empty t (hvw_disj ▸ ⟨pair_subset_line v t (by simp), hw''_v'w'⟩)
          have hP1 : IsPlane (flatHull ({u, v, w} : Set X)) :=
            ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hTu⟩
          have hQ1 : IsPlane (flatHull ({u', v', w''} : Set X)) :=
            ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT_u'v'w''⟩
          have hpara' : AreParaconcurrent ({line o u, line o v, line o w} : Set (Set X)) := by
            right
            refine ⟨?_, o, ?_, ?_⟩
            · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
              rcases hL with rfl | rfl | rfl
              · exact ⟨o, u, hou, rfl⟩
              · exact ⟨o, v, hov, rfl⟩
              · exact ⟨o, w, how, rfl⟩
            · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
              rcases hL with rfl | rfl | rfl <;> exact pair_subset_line _ _ (by simp)
            · intro z hz; by_contra hzo
              exact hpersp_o.2.2.2.2.2.2.2.2.1
                (IsLine.eq_of_mem_two ⟨o, u, hou, rfl⟩ ⟨o, v, hov, rfl⟩
                  (hz _ (by simp)) (pair_subset_line o u (by simp))
                  (hz _ (by simp)) (pair_subset_line o v (by simp)) hzo)
          have hmem_d : ∀ {L₁ L₂ : Set X} {z : X}, IsLine L₁ → IsLine L₂ → L₁ ≠ L₂ →
              o ∈ L₁ → o ∈ L₂ → z ∈ L₁ → o ≠ z → z ∉ L₂ := fun hL₁ hL₂ hne ho₁ ho₂ hz₁ hoz hz₂ =>
            hne (hL₁.eq_of_mem_two hL₂ ho₁ hz₁ ho₂ hz₂ hoz)
          have hp' := hpersp_o
          have hT_rk := desargues_proclus hProcl hWM hpara'
            ⟨pair_subset_line o u (by simp), by
              rintro (h | h)
              · exact hmem_d hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.2.2.2.2.1
                  (pair_subset_line o u (by simp)) (pair_subset_line o v (by simp))
                  (pair_subset_line o u (by simp)) hou h
              · exact hmem_d hp'.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2.2.2.2.2.1
                  (pair_subset_line o u (by simp)) (pair_subset_line o w (by simp))
                  (pair_subset_line o u (by simp)) hou h⟩
            ⟨hp'.2.2.2.2.2.1 ▸ pair_subset_line o u' (by simp), by
              rintro (h | h)
              · exact hmem_d hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.2.2.2.2.1
                  (pair_subset_line o u (by simp)) (pair_subset_line o v (by simp))
                  (hp'.2.2.2.2.2.1 ▸ pair_subset_line o u' (by simp)) hou' h
              · exact hmem_d hp'.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2.2.2.2.2.1
                  (pair_subset_line o u (by simp)) (pair_subset_line o w (by simp))
                  (hp'.2.2.2.2.2.1 ▸ pair_subset_line o u' (by simp)) hou' h⟩
            huu'
            ⟨pair_subset_line o v (by simp), by
              rintro (h | h)
              · exact hmem_d hp'.2.2.2.1 hp'.2.2.1 hp'.2.2.2.2.2.2.2.2.1.symm
                  (pair_subset_line o v (by simp)) (pair_subset_line o u (by simp))
                  (pair_subset_line o v (by simp)) hov h
              · exact hmem_d hp'.2.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2.2.2.2.2.2
                  (pair_subset_line o v (by simp)) (pair_subset_line o w (by simp))
                  (pair_subset_line o v (by simp)) hov h⟩
            ⟨hp'.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp), by
              rintro (h | h)
              · exact hmem_d hp'.2.2.2.1 hp'.2.2.1 hp'.2.2.2.2.2.2.2.2.1.symm
                  (pair_subset_line o v (by simp)) (pair_subset_line o u (by simp))
                  (hp'.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp)) hov' h
              · exact hmem_d hp'.2.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2.2.2.2.2.2
                  (pair_subset_line o v (by simp)) (pair_subset_line o w (by simp))
                  (hp'.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp)) hov' h⟩
            hvv'
            ⟨pair_subset_line o w (by simp), by
              rintro (h | h)
              · exact hmem_d hp'.2.2.2.2.1 hp'.2.2.1 hp'.2.2.2.2.2.2.2.2.2.1.symm
                  (pair_subset_line o w (by simp)) (pair_subset_line o u (by simp))
                  (pair_subset_line o w (by simp)) how h
              · exact hmem_d hp'.2.2.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.2.2.2.2.2.2.symm
                  (pair_subset_line o w (by simp)) (pair_subset_line o v (by simp))
                  (pair_subset_line o w (by simp)) how h⟩
            ⟨hw''_ow, by
              rintro (h | h)
              · exact hmem_d hp'.2.2.2.2.1 hp'.2.2.1 hp'.2.2.2.2.2.2.2.2.2.1.symm
                  (pair_subset_line o w (by simp)) (pair_subset_line o u (by simp)) hw''_ow how'' h
              · exact hmem_d hp'.2.2.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.2.2.2.2.2.2.symm
                  (pair_subset_line o w (by simp)) (pair_subset_line o v (by simp)) hw''_ow how'' h⟩
            (fun (h : w = w'') =>
              Set.notMem_empty w (hvw_disj ▸ ⟨pair_subset_line v w (by simp), h.symm ▸ hw''_v'w'⟩))
            hP1 hQ1 hPQ
          change rank ((line u v ∩ line u' v') ∪ (line v w ∩ line v' w'') ∪
            (line u w ∩ line u' w'')) = 0 ∨ _ at hT_rk
          rw [huv_disj, hvw''_eq, hvw_disj, Set.empty_union, Set.empty_union] at hT_rk
          rcases hT_rk with h0 | h2
          · exact Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
              rank_ne_zero_of_nonempty ⟨z, hz⟩ h0
          · exfalso
            have hneL : line u w ≠ line u' w'' := fun h =>
              hPQ (by
                have hEq : line o u = line u w :=
                  (line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou).trans
                    ((line_eq_of_mem (pair_subset_line u u' (by simp))
                      (pair_subset_line u u' (by simp)) huu').symm.trans
                      (line_eq_of_mem (pair_subset_line u w (by simp))
                        (h ▸ pair_subset_line u' w'' (by simp)) huu'))
                exact absurd (hEq ▸ pair_subset_line o u (by simp)) hp'.o_not_mem_ac)
            have hsub : (line u w ∩ line u' w'').Subsingleton := fun p hp1 q hq1 => by
              by_contra hpq
              exact hneL (IsLine.eq_of_mem_two ⟨u, w, hTu.ne_ac, rfl⟩
                ⟨u', w'', hT_u'v'w''.ne_ac, rfl⟩ hp1.1 hq1.1 hp1.2 hq1.2 hpq)
            have hle1 : rank (line u w ∩ line u' w'') ≤ 1 :=
              (rank_le_mk _).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
            exact not_lt_of_ge (h2 ▸ hle1) (by norm_num)
      -- line u' w'' ∥ line u w ∥ line u' w', so line u' w'' = line u' w', hence w'' = w'
      have hpar_uw_u'w'' : IsParallel (line u w) (line u' w'') := by
        have hsub : line u w ∪ line u' w'' ⊆ flatHull ({o, u, w} : Set X) := Set.union_subset
          (isFlat_flatHull _ u (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)))
          (isFlat_flatHull _ u'
            (isFlat_flatHull _ o (subset_flatHull _ (by simp)) u (subset_flatHull _ (by simp))
              (line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou ▸
                pair_subset_line u u' (by simp)))
            w'' (isFlat_flatHull _ o (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp))
              hw''_ow))
        have hle3 : rank (line u w ∪ line u' w'') ≤ 3 :=
          (rank_mono hsub).trans ((rank_flatHull _).trans_le ((rank_le_mk _).trans
            (mk_triple_le_three o u w)))
        exact (isParallel_lines_iff h3rk ⟨u, w, hTu.ne_ac, rfl⟩
          ⟨u', w'', hT_u'v'w''.ne_ac, rfl⟩).mpr
          ⟨hle3, Or.inr huw''_disj⟩
      have hpar_eq : IsParallel (line u' w') (line u' w'') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨u, w, hTu.ne_ac, rfl⟩ ⟨u', w'', hT_u'v'w''.ne_ac, rfl⟩
          huw.symm hpar_uw_u'w''
      have hEq_uw : line u' w' = line u' w'' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line u' w') (isFlat_line u' w'')
          ⟨u', pair_subset_line u' w' (by simp), pair_subset_line u' w'' (by simp)⟩).mp hpar_eq
      have hw''_eq_w' : w'' = w' := by
        by_contra hne
        have hEq2 : line u' w' = line v' w' :=
          IsLine.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩
            (hEq_uw ▸ pair_subset_line u' w'' (by simp)) (pair_subset_line u' w' (by simp))
            hw''_v'w' (pair_subset_line v' w' (by simp)) hne
        exact hTu'.not_mem_line_ac (hEq2 ▸ pair_subset_line v' w' (by simp))
      have hEq_ow : line o w = line w w' :=
        (line_eq_of_mem (pair_subset_line o w (by simp)) (hw''_eq_w' ▸ hw''_ow) hww').symm
      exact hEq_ow ▸ pair_subset_line o w (by simp)
    -- Extract the common point o from (A ∩ B) ∪ (B ∩ C) ∪ (A ∩ C)
    have hex_o : ∃ o : X, o ∈ A ∧ o ∈ B ∧ o ∈ C := by
      rcases hO with ⟨o, (hoAB | hoBC) | hoAC⟩
      · exact ⟨o, hoAB.1, hoAB.2,
          hconc_of_inter hT1 hT2 hdisj hAB hAC hBC hab hbc hac hoAB⟩
      · have hT1' : IsTriangle b c a := by
          unfold IsTriangle at hT1 ⊢
          have h : ({b, c, a} : Set X) = {a, b, c} := by ext z; simp; tauto
          rwa [h]
        have hT2' : IsTriangle b' c' a' := by
          unfold IsTriangle at hT2 ⊢
          have h : ({b', c', a'} : Set X) = {a', b', c'} := by ext z; simp; tauto
          rwa [h]
        have hdj' : DisjointTriangles b c a b' c' a' := by
          unfold DisjointTriangles at hdisj ⊢
          have h1 : ({b, c, a} : Set X) = {a, b, c} := by ext z; simp; tauto
          have h2 : ({b', c', a'} : Set X) = {a', b', c'} := by ext z; simp; tauto
          rwa [h1, h2]
        exact ⟨o, hconc_of_inter hT1' hT2' hdj' hBC hAB.symm hAC.symm hbc
          (by rw [line_comm c a, line_comm c' a']; exact hac)
          (by rw [line_comm b a, line_comm b' a']; exact hab) hoBC, hoBC.1, hoBC.2⟩
      · have hT1' : IsTriangle a c b := by
          unfold IsTriangle at hT1 ⊢
          have h : ({a, c, b} : Set X) = {a, b, c} := by ext z; simp; tauto
          rwa [h]
        have hT2' : IsTriangle a' c' b' := by
          unfold IsTriangle at hT2 ⊢
          have h : ({a', c', b'} : Set X) = {a', b', c'} := by ext z; simp; tauto
          rwa [h]
        have hdj' : DisjointTriangles a c b a' c' b' := by
          unfold DisjointTriangles at hdisj ⊢
          have h1 : ({a, c, b} : Set X) = {a, b, c} := by ext z; simp; tauto
          have h2 : ({a', c', b'} : Set X) = {a', b', c'} := by ext z; simp; tauto
          rwa [h1, h2]
        exact ⟨o, hoAC.1, hconc_of_inter hT1' hT2' hdj' hAC hAB hBC.symm hac
          (by rw [line_comm c b, line_comm c' b']; exact hbc) hab hoAC, hoAC.2⟩
    obtain ⟨o, hoA, hoB, hoC⟩ := hex_o
    refine ⟨?_, o, ?_, ?_⟩
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro z hz; by_contra hzo
      exact hAB (IsLine.eq_of_mem_two hA hB (hz A (by simp [A])) hoA (hz B (by simp [B])) hoB hzo)
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hO
    have hAB_emp : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      Set.notMem_empty z (hO ▸ Or.inl (Or.inl hz))
    have hBC_emp : B ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      Set.notMem_empty z (hO ▸ Or.inl (Or.inr hz))
    have hAC_emp : A ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      Set.notMem_empty z (hO ▸ Or.inr hz)
    have hpar_AB : IsParallel A B := (isParallel_lines_iff h3rk hA hB).mpr ⟨hcop_AB, Or.inr hAB_emp⟩
    have hpar_BC : IsParallel B C := (isParallel_lines_iff h3rk hB hC).mpr ⟨hcop_BC, Or.inr hBC_emp⟩
    have hpar_AC : IsParallel A C := (isParallel_lines_iff h3rk hA hC).mpr ⟨hcop_AC, Or.inr hAC_emp⟩
    refine ⟨?_, ?_⟩
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL hM
      rcases hL with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl
      all_goals first
        | exact isParallel_refl _
        | exact hpar_AB | exact hpar_AB.symm
        | exact hpar_BC | exact hpar_BC.symm
        | exact hpar_AC | exact hpar_AC.symm

/-- **Corollary 10.7.5.** Let `a b c` and `a' b' c'` be disjoint triangles in a Desarguesian
proaffine regular liner `X` such that `line a a'`, `line b b'`, `line c c'` are pairwise
distinct. If `line a b ∥ line a' b'`, `line b c ∥ line b' c'`, and `line a c ∥ line a' c'`,
then `a b c` and `a' b' c'` are paraperspective. -/
theorem areParaperspective_of_parallel_sides_of_isDesarguesian
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {a b c a' b' c' : X}
    (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c')
    (hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c'))
    (hac : IsParallel (line a c) (line a' c')) :
    AreParaperspective a b c a' b' c' :=
  areParaperspective_of_parallel_sides hPA hReg (hasAffineDesargues_of_isDesarguesian hDes)
    hT1 hT2 hdisj hAB hAC hBC hab hbc hac

private lemma isFlat_image_val_of_isFlat {F : Set X} (hF : IsFlat F) {A : Set F}
    (hA : IsFlat A) : IsFlat (Subtype.val '' A) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ z hz
  have hzF : z ∈ F := hF u.1 u.2 v.1 v.2 hz
  exact ⟨⟨z, hzF⟩, hA u hu v hv hz, rfl⟩

private lemma flatHull_image_val_of_isFlat {F : Set X} (hF : IsFlat F) (A : Set F) :
    Subtype.val '' flatHull A = flatHull (Subtype.val '' A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hpre : IsFlat (Subtype.val ⁻¹' flatHull (Subtype.val '' A) : Set F) := by
      intro x hx y hy z hz
      exact isFlat_flatHull _ x.1 hx y.1 hy hz
    exact flatHull_minimal hpre (fun a ha => subset_flatHull _ ⟨a, ha, rfl⟩) hu
  · exact flatHull_minimal (isFlat_image_val_of_isFlat hF (isFlat_flatHull A))
      (Set.image_mono (subset_flatHull A))

private lemma rank_image_val_of_isFlat_of_le {F : Set X} (hF : IsFlat F) {κ : Cardinal.{u}}
    (hEx : HasKExchange X κ) {A : Set F} (hle : rank A ≤ κ) :
    rank (Subtype.val '' A) = rank A := by
  have hle_val : rank (Subtype.val '' A) ≤ rank A := by
    obtain ⟨B, hAB, hB⟩ := exists_set_mk_eq_rank A
    calc rank (Subtype.val '' A)
        ≤ rank (Subtype.val '' flatHull B) := rank_mono (Set.image_mono hAB)
      _ = rank (flatHull (Subtype.val '' B)) := by rw [flatHull_image_val_of_isFlat hF]
      _ = rank (Subtype.val '' B) := rank_flatHull _
      _ ≤ #(Subtype.val '' B) := rank_le_mk _
      _ = #B := Cardinal.mk_image_eq Subtype.val_injective
      _ = rank A := hB
  apply le_antisymm hle_val
  obtain ⟨B, hBA, hBmk, hAB⟩ := exists_subset_mk_eq_rank hEx (hle_val.trans hle)
  let B' : Set F := Subtype.val ⁻¹' B
  have hB'img : Subtype.val '' B' = B :=
    Set.image_preimage_eq_of_subset (hBA.trans (Set.image_subset_range _ _))
  have hAB' : A ⊆ flatHull B' := by
    intro a ha
    have haB : a.1 ∈ flatHull (Subtype.val '' B') := hB'img ▸ hAB ⟨a, ha, rfl⟩
    rw [← flatHull_image_val_of_isFlat hF] at haB
    obtain ⟨b, hb, hba⟩ := haB
    exact Subtype.ext hba ▸ hb
  calc rank A ≤ #B' := rank_le_mk_of_subset_flatHull hAB'
    _ = #(Subtype.val '' B') := (Cardinal.mk_image_eq Subtype.val_injective).symm
    _ = #B := by rw [hB'img]
    _ = rank (Subtype.val '' A) := hBmk

private lemma isProclus_subtype_of_isFlat (hProcl : IsProclus X) {F : Set X} (hF : IsFlat F) :
    IsProclus F := by
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
  intro P L hP hL hLP x hx Λ₁ hΛ₁ Λ₂ hΛ₂
  have hP' : IsPlane (Subtype.val '' P) :=
    ⟨isFlat_image_val_of_isFlat hF hP.1, by
      rw [rank_image_val_of_isFlat_of_le hF hEx3 hP.2.le]; exact hP.2⟩
  have hL' : IsLine (Subtype.val '' L) := by
    obtain ⟨u, v, huv, rfl⟩ := hL
    exact ⟨u.1, v.1, fun h => huv (Subtype.ext h), val_image_line_of_isFlat hF u v⟩
  have hpar' : ∀ {Λ : Set F}, Λ ∈ parallelLines P L x →
      Subtype.val '' Λ ∈ parallelLines (Subtype.val '' P) (Subtype.val '' L) x.1 := by
    intro Λ ⟨hΛL, hxΛ, hΛsub⟩
    refine ⟨?_, ⟨x, hxΛ, rfl⟩, ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := hΛL
      exact ⟨u.1, v.1, fun h => huv (Subtype.ext h), val_image_line_of_isFlat hF u v⟩
    · rintro _ ⟨z, hzΛ, rfl⟩
      have hz := hΛsub hzΛ
      exact ⟨⟨z, hz.1, rfl⟩, fun ⟨w, hwL, hwz⟩ => hz.2 (Subtype.ext hwz ▸ hwL)⟩
  have hEq := hProcl (Subtype.val '' P) (Subtype.val '' L) hP' hL' (Set.image_mono hLP) x.1
    ⟨⟨x, hx.1, rfl⟩, fun ⟨w, hwL, hwx⟩ => hx.2 (Subtype.ext hwx ▸ hwL)⟩
    (hpar' hΛ₁) (hpar' hΛ₂)
  exact Subtype.val_injective.image_injective hEq

/-- **Theorem 10.7.1 (in a plane `P ⊆ X`).** -/
theorem theorem_10_7_1_in_plane (hDes : IsDesarguesian X) (hProcl : IsProclus X)
    {P : Set X} (hP : IsPlane P) {a b c a' b' c' x : X}
    (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P)
    (ha'P : a' ∈ P) (hb'P : b' ∈ P) (hc'P : c' ∈ P)
    (hdisj : DisjointTriangles a b c a' b' c')
    (hpersp : AreCentrallyPerspective a b c a' b' c')
    (hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :
    ∃ y : X, y ≠ x ∧ line b c ∩ line b' c' = {y} ∧
      line x y ∩ line a c = ∅ ∧ line x y ∩ line a' c' = ∅ := by
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
  have hxP : x ∈ P := hP.1 a haP b hbP
    ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton x)).1
  have hDesP : IsDesarguesian P := by
    intro Q hQ u v w u' v' w' hu hv hw hu' hv' hw' hdj hp
    have hQ' : IsPlane ((Subtype.val '' Q) : Set X) :=
      ⟨isFlat_image_val_of_isFlat hP.1 hQ.1, by
        rw [rank_image_val_of_isFlat_of_le hP.1 hEx3 hQ.2.le]; exact hQ.2⟩
    have hdj' : DisjointTriangles u.1 v.1 w.1 u'.1 v'.1 w'.1 := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z ⟨hz1, hz2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
      have hne : ∀ {p q : P}, p ∈ ({u, v, w} : Set P) → q ∈ ({u', v', w'} : Set P) → p.1 ≠ q.1 :=
        fun hp1 hq1 heq => not_mem_of_inter_eq_empty hdj hp1 (Subtype.ext heq ▸ hq1)
      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with h | h | h
      all_goals exact hne (by simp) (by simp) h
    have hp' : AreCentrallyPerspective u.1 v.1 w.1 u'.1 v'.1 w'.1 := by
      obtain ⟨o, ho⟩ := hp
      rcases ho with ⟨h1, h2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
      have hoa : o ≠ u := fun h => by
        obtain ⟨p, q, hpq, hEq⟩ := hLa; rw [h, line_self] at hEq
        have hp_o : p = u := Set.mem_singleton_iff.mp (hEq ▸ pair_subset_line p q (by simp))
        have hq_o : q = u := Set.mem_singleton_iff.mp (hEq ▸ pair_subset_line p q (by simp))
        exact hpq (hp_o.trans hq_o.symm)
      have hob : o ≠ v := fun h => by
        obtain ⟨p, q, hpq, hEq⟩ := hLb; rw [h, line_self] at hEq
        have hp_o : p = v := Set.mem_singleton_iff.mp (hEq ▸ pair_subset_line p q (by simp))
        have hq_o : q = v := Set.mem_singleton_iff.mp (hEq ▸ pair_subset_line p q (by simp))
        exact hpq (hp_o.trans hq_o.symm)
      have hoc : o ≠ w := fun h => by
        obtain ⟨p, q, hpq, hEq⟩ := hLc; rw [h, line_self] at hEq
        have hp_o : p = w := Set.mem_singleton_iff.mp (hEq ▸ pair_subset_line p q (by simp))
        have hq_o : q = w := Set.mem_singleton_iff.mp (hEq ▸ pair_subset_line p q (by simp))
        exact hpq (hp_o.trans hq_o.symm)
      refine ⟨o.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change rank ({u.1, v.1, w.1} : Set X) = 3
        have hset : ({u.1, v.1, w.1} : Set X) = Subtype.val '' ({u, v, w} : Set P) := by
          ext z; simp
        rw [hset, rank_image_val_of_isFlat_of_le hP.1 hEx3 h1.le]; exact h1
      · change rank ({u'.1, v'.1, w'.1} : Set X) = 3
        have hset : ({u'.1, v'.1, w'.1} : Set X) = Subtype.val '' ({u', v', w'} : Set P) := by
          ext z; simp
        rw [hset, rank_image_val_of_isFlat_of_le hP.1 hEx3 h2.le]; exact h2
      · exact ⟨o.1, u.1, fun h => hoa (Subtype.ext h), rfl⟩
      · exact ⟨o.1, v.1, fun h => hob (Subtype.ext h), rfl⟩
      · exact ⟨o.1, w.1, fun h => hoc (Subtype.ext h), rfl⟩
      · rw [← val_image_line_of_isFlat hP.1, ← val_image_line_of_isFlat hP.1, hea]
      · rw [← val_image_line_of_isFlat hP.1, ← val_image_line_of_isFlat hP.1, heb]
      · rw [← val_image_line_of_isFlat hP.1, ← val_image_line_of_isFlat hP.1, hec]
      · intro h; rw [← val_image_line_of_isFlat hP.1, ← val_image_line_of_isFlat hP.1] at h
        exact hab' (Subtype.val_injective.image_injective h)
      · intro h; rw [← val_image_line_of_isFlat hP.1, ← val_image_line_of_isFlat hP.1] at h
        exact hac' (Subtype.val_injective.image_injective h)
      · intro h; rw [← val_image_line_of_isFlat hP.1, ← val_image_line_of_isFlat hP.1] at h
        exact hbc' (Subtype.val_injective.image_injective h)
    have hT := hDes _ hQ' u.1 v.1 w.1 u'.1 v'.1 w'.1
      ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩ ⟨u', hu', rfl⟩ ⟨v', hv', rfl⟩ ⟨w', hw', rfl⟩ hdj' hp'
    have hT_le3 : rank ((line u v ∩ line u' v') ∪ (line v w ∩ line v' w') ∪
        (line u w ∩ line u' w')) ≤ 3 := by
      have hsub : (line u v ∩ line u' v') ∪ (line v w ∩ line v' w') ∪
          (line u w ∩ line u' w') ⊆ Q := by
        refine Set.union_subset (Set.union_subset ?_ ?_) ?_
        · exact Set.inter_subset_left.trans (hQ.1 u hu v hv)
        · exact Set.inter_subset_left.trans (hQ.1 v hv w hw)
        · exact Set.inter_subset_left.trans (hQ.1 u hu w hw)
      exact (rank_mono hsub).trans hQ.2.le
    dsimp only at hT ⊢
    rw [← rank_image_val_of_isFlat_of_le hP.1 hEx3 hT_le3]
    have himg : Subtype.val '' ((line u v ∩ line u' v') ∪ (line v w ∩ line v' w') ∪
        (line u w ∩ line u' w')) =
        (line u.1 v.1 ∩ line u'.1 v'.1) ∪ (line v.1 w.1 ∩ line v'.1 w'.1) ∪
        (line u.1 w.1 ∩ line u'.1 w'.1) := by
      simp only [Set.image_union, Set.image_inter Subtype.val_injective,
        val_image_line_of_isFlat hP.1]
    rw [himg]; exact hT
  have hProclP : IsProclus P := isProclus_subtype_of_isFlat hProcl hP.1
  have hPlaneP : IsPlaneLiner P := by
    change rank (Set.univ : Set P) = 3
    rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3)]; exact hP.2
  have hdisjP : DisjointTriangles (⟨a, haP⟩ : P)
    ⟨b, hbP⟩ ⟨c, hcP⟩ ⟨a', ha'P⟩ ⟨b', hb'P⟩ ⟨c', hc'P⟩ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z ⟨hz1, hz2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    refine not_mem_of_inter_eq_empty hdisj (x := z.1) ?_ ?_
    · rcases hz1 with rfl | rfl | rfl <;> simp
    · rcases hz2 with rfl | rfl | rfl <;> simp
  have hperspP : AreCentrallyPerspective (⟨a, haP⟩ : P) ⟨b, hbP⟩ ⟨c, hcP⟩
      ⟨a', ha'P⟩ ⟨b', hb'P⟩ ⟨c', hc'P⟩ := by
    obtain ⟨o, ho⟩ := hpersp
    have hoa := ho.ne_oa; have hob := ho.ne_ob; have hoc := ho.ne_oc
    rcases ho with ⟨h1, h2, _, _, _, hea, heb, hec, hab', hac', hbc'⟩
    have haa' : a ≠ a' := fun h =>
      not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
    have hoP : o ∈ P := hP.1 a haP a' ha'P (by
      have hEq : line o a = line a a' :=
        (line_eq_of_mem (pair_subset_line o a (by simp))
          (hea ▸ pair_subset_line o a' (by simp)) haa').symm
      exact hEq ▸ pair_subset_line o a (by simp))
    refine ⟨⟨o, hoP⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change rank ({(⟨a, haP⟩ : P), ⟨b, hbP⟩, ⟨c, hcP⟩} : Set P) = 3
      rw [← rank_image_val_of_isFlat_of_le hP.1 hEx3 ((rank_le_mk _).trans
        (mk_triple_le_three _ _ _))]
      have hset : Subtype.val '' ({(⟨a, haP⟩ : P), ⟨b, hbP⟩, ⟨c, hcP⟩} : Set P) = {a, b, c} := by
        ext z; simp
      rw [hset]; exact h1
    · change rank ({(⟨a', ha'P⟩ : P), ⟨b', hb'P⟩, ⟨c', hc'P⟩} : Set P) = 3
      rw [← rank_image_val_of_isFlat_of_le hP.1 hEx3 ((rank_le_mk _).trans
        (mk_triple_le_three _ _ _))]
      have hset : Subtype.val '' ({(⟨a', ha'P⟩ : P), ⟨b', hb'P⟩, ⟨c', hc'P⟩} : Set P) =
          {a', b', c'} := by ext z; simp
      rw [hset]; exact h2
    · exact ⟨⟨o, hoP⟩, ⟨a, haP⟩, fun h => hoa (congrArg Subtype.val h), rfl⟩
    · exact ⟨⟨o, hoP⟩, ⟨b, hbP⟩, fun h => hob (congrArg Subtype.val h), rfl⟩
    · exact ⟨⟨o, hoP⟩, ⟨c, hcP⟩, fun h => hoc (congrArg Subtype.val h), rfl⟩
    · apply Subtype.val_injective.image_injective
      simpa [val_image_line_of_isFlat hP.1] using hea
    · apply Subtype.val_injective.image_injective
      simpa [val_image_line_of_isFlat hP.1] using heb
    · apply Subtype.val_injective.image_injective
      simpa [val_image_line_of_isFlat hP.1] using hec
    · intro h; exact hab'
        (by simpa [val_image_line_of_isFlat hP.1] using congrArg (Subtype.val '' ·) h)
    · intro h; exact hac'
        (by simpa [val_image_line_of_isFlat hP.1] using congrArg (Subtype.val '' ·) h)
    · intro h; exact hbc'
        (by simpa [val_image_line_of_isFlat hP.1] using congrArg (Subtype.val '' ·) h)
  have hacP : line (⟨a, haP⟩ : P) ⟨c, hcP⟩ ∩ line ⟨a', ha'P⟩ ⟨c', hc'P⟩ = ∅ := by
    apply Subtype.val_injective.image_injective
    simp only [Set.image_inter Subtype.val_injective, val_image_line_of_isFlat hP.1,
      Set.image_empty]
    exact hac
  have habP : line (⟨a, haP⟩ : P) ⟨b, hbP⟩ ∩ line ⟨a', ha'P⟩ ⟨b', hb'P⟩ = {⟨x, hxP⟩} := by
    apply Subtype.val_injective.image_injective
    simp only [Set.image_inter Subtype.val_injective, val_image_line_of_isFlat hP.1,
      Set.image_singleton]
    exact hab
  obtain ⟨y, hyx, hbcP, hxy_acP, hxy_a'c'P⟩ :=
    theorem_10_7_1 hDesP hProclP hPlaneP hdisjP hperspP hacP habP
  refine ⟨y.1, fun h => hyx (Subtype.ext h), ?_, ?_, ?_⟩
  · have := congrArg (Subtype.val '' ·) hbcP
    simpa only [Set.image_inter Subtype.val_injective, val_image_line_of_isFlat hP.1,
      Set.image_singleton] using this
  · have := congrArg (Subtype.val '' ·) hxy_acP
    simpa only [Set.image_inter Subtype.val_injective, val_image_line_of_isFlat hP.1,
      Set.image_empty] using this
  · have := congrArg (Subtype.val '' ·) hxy_a'c'P
    simpa only [Set.image_inter Subtype.val_injective, val_image_line_of_isFlat hP.1,
      Set.image_empty] using this

/-- **Theorem 10.7.6.** Let `a b c` and `a' b' c'` be two disjoint triangles in a Desarguesian
proaffine regular liner `X` such that `line a a' ≠ line c c'`, `line a c ∥ line a' c'`,
`line a b ∩ line a' b' = {x}`, and `line b c ∩ line b' c' = {y}`. If `line x y ∥ line a c`,
then `a b c` and `a' b' c'` are paraperspective. -/
theorem areParaperspective_of_parallel_axis
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {a b c a' b' c' x y : X}
    (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c')
    (hAC : line a a' ≠ line c c')
    (hac : IsParallel (line a c) (line a' c'))
    (hab : line a b ∩ line a' b' = {x})
    (hbc : line b c ∩ line b' c' = {y})
    (hxy : IsParallel (line x y) (line a c)) :
    AreParaperspective a b c a' b' c' := by
  have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have hWM : IsWeaklyModular X :=
    ((weaklyModular_char_tfae (X := X)).out 3 1).mp (And.intro hRank hW)
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  let A := line a a'
  let B := line b b'
  let C := line c c'
  have hA : IsLine A := ⟨a, a', haa', rfl⟩
  have hB : IsLine B := ⟨b, b', hbb', rfl⟩
  have hC : IsLine C := ⟨c, c', hcc', rfl⟩
  have hAB : A ≠ B := fun h => by
    have hEq1 : line a b = A :=
      line_eq_of_mem (pair_subset_line a a' (by simp))
        (show b ∈ A by rw [h]; exact pair_subset_line b b' (by simp)) hT1.ne_ab
    have hEq2 : line a' b' = A :=
      line_eq_of_mem (pair_subset_line a a' (by simp))
        (show b' ∈ A by rw [h]; exact pair_subset_line b b' (by simp)) hT2.ne_ab
    have ha_x : a = x :=
      Set.mem_singleton_iff.mp (hab ▸ ⟨hEq1.symm ▸ pair_subset_line a a' (by simp),
      hEq2.symm ▸ pair_subset_line a a' (by simp)⟩)
    have hb_x : b = x := Set.mem_singleton_iff.mp (hab ▸ ⟨pair_subset_line a b (by simp),
      hEq2.symm ▸ show b ∈ A by rw [h]; exact pair_subset_line b b' (by simp)⟩)
    exact hT1.ne_ab (ha_x.trans hb_x.symm)
  have hBC : B ≠ C := fun h => by
    have hEq1 : line b c = B :=
      line_eq_of_mem (pair_subset_line b b' (by simp))
        (show c ∈ B by rw [h]; exact pair_subset_line c c' (by simp)) hT1.ne_bc
    have hEq2 : line b' c' = B :=
      line_eq_of_mem (pair_subset_line b b' (by simp))
        (show c' ∈ B by rw [h]; exact pair_subset_line c c' (by simp)) hT2.ne_bc
    have hb_y : b = y :=
      Set.mem_singleton_iff.mp (hbc ▸ ⟨hEq1.symm ▸ pair_subset_line b b' (by simp),
      hEq2.symm ▸ pair_subset_line b b' (by simp)⟩)
    have hc_y : c = y := Set.mem_singleton_iff.mp (hbc ▸ ⟨pair_subset_line b c (by simp),
      hEq2.symm ▸ show c ∈ B by rw [h]; exact pair_subset_line c c' (by simp)⟩)
    exact hT1.ne_bc (hb_y.trans hc_y.symm)
  have hab_ne : line a b ≠ line a' b' := fun h => by
    have ha_x : a = x := Set.mem_singleton_iff.mp (hab ▸ ⟨pair_subset_line a b (by simp),
      h ▸ pair_subset_line a b (by simp)⟩)
    have hb_x : b = x := Set.mem_singleton_iff.mp (hab ▸ ⟨pair_subset_line a b (by simp),
      h ▸ pair_subset_line a b (by simp)⟩)
    exact hT1.ne_ab (ha_x.trans hb_x.symm)
  have hbc_ne : line b c ≠ line b' c' := fun h => by
    have hb_y : b = y := Set.mem_singleton_iff.mp (hbc ▸ ⟨pair_subset_line b c (by simp),
      h ▸ pair_subset_line b c (by simp)⟩)
    have hc_y : c = y := Set.mem_singleton_iff.mp (hbc ▸ ⟨pair_subset_line b c (by simp),
      h ▸ pair_subset_line b c (by simp)⟩)
    exact hT1.ne_bc (hb_y.trans hc_y.symm)
  have hcop_AB : rank (A ∪ B) ≤ 3 := by
    have hconc : Concurrent (line a b) (line a' b') :=
      Concurrent.of_inter_nonempty_ne ⟨a, b, hT1.ne_ab, rfl⟩ ⟨a', b', hT2.ne_ab, rfl⟩ hab_ne
        (hab ▸ Set.singleton_nonempty x)
    have hsub : A ∪ B ⊆ flatHull (line a b ∪ line a' b') := Set.union_subset
      (isFlat_flatHull _ a (subset_flatHull _ (Or.inl (pair_subset_line a b (by simp))))
        a' (subset_flatHull _ (Or.inr (pair_subset_line a' b' (by simp)))))
      (isFlat_flatHull _ b (subset_flatHull _ (Or.inl (pair_subset_line a b (by simp))))
        b' (subset_flatHull _ (Or.inr (pair_subset_line a' b' (by simp)))))
    exact (rank_mono hsub).trans hconc.isPlane_flatHull_union.2.le
  have hcop_BC : rank (B ∪ C) ≤ 3 := by
    have hconc : Concurrent (line b c) (line b' c') :=
      Concurrent.of_inter_nonempty_ne ⟨b, c, hT1.ne_bc, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩ hbc_ne
        (hbc ▸ Set.singleton_nonempty y)
    have hsub : B ∪ C ⊆ flatHull (line b c ∪ line b' c') := Set.union_subset
      (isFlat_flatHull _ b (subset_flatHull _ (Or.inl (pair_subset_line b c (by simp))))
        b' (subset_flatHull _ (Or.inr (pair_subset_line b' c' (by simp)))))
      (isFlat_flatHull _ c (subset_flatHull _ (Or.inl (pair_subset_line b c (by simp))))
        c' (subset_flatHull _ (Or.inr (pair_subset_line b' c' (by simp)))))
    exact (rank_mono hsub).trans hconc.isPlane_flatHull_union.2.le
  rw [areParaperspective_iff_of_disjoint hT1 hT2 hdisj]
  refine ⟨hAB, hAC, hBC, ?_⟩
  by_cases hO : ((A ∩ B) ∪ (B ∩ C)).Nonempty
  · right
    -- Helper: if o ∈ U ∩ V (where U = line u u', V = line v v',
    -- W = line w w') and w ∉ V, then o ∈ W
    have hconc_w : ∀ {u v w u' v' w' p q o : X},
        IsTriangle u v w → IsTriangle u' v' w' → DisjointTriangles u v w u' v' w' →
        line u u' ≠ line v v' → line u u' ≠ line w w' → line v v' ≠ line w w' →
        IsParallel (line u w) (line u' w') →
        line u v ∩ line u' v' = {p} → line v w ∩ line v' w' = {q} →
        IsParallel (line p q) (line u w) →
        o ∈ line u u' ∩ line v v' → w ∉ line v v' → o ∈ line w w' := by
      intro u v w u' v' w' p q o hTu hTu' hdj hUV hUW hVW huw huv hvw hpq ⟨hoU, hoV⟩ hw_not_V
      by_contra ho_not_W
      have huu' : u ≠ u' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : u ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hvv' : v ≠ v' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : v ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hww' : w ≠ w' := fun h =>
        not_mem_of_inter_eq_empty hdj (by simp : w ∈ ({u, v, w} : Set X)) (h ▸ by simp)
      have hp_m : p ∈ line u v ∧ p ∈ line u' v' := by
        rw [← Set.mem_inter_iff, huv]; exact Set.mem_singleton p
      have hq_m : q ∈ line v w ∧ q ∈ line v' w' := by
        rw [← Set.mem_inter_iff, hvw]; exact Set.mem_singleton q
      have hpq_ne : p ≠ q := fun h => by
        have hrk : rank (line p q) = rank (line u w) :=
          rank_eq_of_isParallel h3rk (isFlat_line p q) (isFlat_line u w)
            (lt_min (pos_iff_ne_zero.mpr
              (rank_ne_zero_of_nonempty ⟨p, pair_subset_line p q (by simp)⟩))
              (pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty ⟨u, pair_subset_line u w (by simp)⟩)))
            ((min_le_right _ _).trans_lt (by
              rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, w, hTu.ne_ac, rfl⟩).2]; norm_num))
            hpq
        rw [h, line_self, rank_singleton,
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, w, hTu.ne_ac, rfl⟩).2] at hrk
        norm_num at hrk
      have hpq_u'w' : IsParallel (line p q) (line u' w') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨p, q, hpq_ne, rfl⟩ ⟨u, w, hTu.ne_ac, rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩ hpq huw
      have hou : o ≠ u := fun h => by
        have hEq_uv : line u v = line v v' :=
          line_eq_of_mem (h ▸ hoV) (pair_subset_line v v' (by simp)) hTu.ne_ab
        have hu'_not_V : u' ∉ line v v' := fun hu'V =>
          hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
            (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp))
            (h ▸ hoV) hu'V huu')
        have hp_v' : p = v' := by
          by_contra hne
          have hEq : line u' v' = line v v' :=
            IsLine.eq_of_mem_two ⟨u', v', hTu'.ne_ab, rfl⟩ ⟨v, v', hvv', rfl⟩
              hp_m.2 (pair_subset_line u' v' (by simp))
              (hEq_uv ▸ hp_m.1) (pair_subset_line v v' (by simp)) hne
          exact hu'_not_V (hEq ▸ pair_subset_line u' v' (by simp))
        have hEq_pq : line p q = line v' w' :=
          line_eq_of_mem (by rw [hp_v']; exact pair_subset_line v' w' (by simp)) hq_m.2 hpq_ne
        have hEq2 : line v' w' = line u' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v' w') (isFlat_line u' w')
            ⟨w', pair_subset_line v' w' (by simp), pair_subset_line u' w' (by simp)⟩).mp
            (hEq_pq ▸ hpq_u'w')
        exact hTu'.not_mem_line_ac (hEq2 ▸ pair_subset_line v' w' (by simp))
      have hou' : o ≠ u' := fun h => by
        have hEq_u'v' : line u' v' = line v v' :=
          line_eq_of_mem (h ▸ hoV) (pair_subset_line v v' (by simp)) hTu'.ne_ab
        have hu_not_V : u ∉ line v v' := fun huV =>
          hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
            (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp))
            huV (h ▸ hoV) huu')
        have hp_v : p = v := by
          by_contra hne
          have hEq : line u v = line v v' :=
            IsLine.eq_of_mem_two ⟨u, v, hTu.ne_ab, rfl⟩ ⟨v, v', hvv', rfl⟩
              hp_m.1 (pair_subset_line u v (by simp))
              (hEq_u'v' ▸ hp_m.2) (pair_subset_line v v' (by simp)) hne
          exact hu_not_V (hEq ▸ pair_subset_line u v (by simp))
        have hEq_pq : line p q = line v w :=
          line_eq_of_mem (by rw [hp_v]; exact pair_subset_line v w (by simp)) hq_m.1 hpq_ne
        have hEq2 : line v w = line u w :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line u w)
            ⟨w, pair_subset_line v w (by simp), pair_subset_line u w (by simp)⟩).mp
            (hEq_pq ▸ hpq)
        exact hTu.not_mem_line_ac (hEq2 ▸ pair_subset_line v w (by simp))
      have hov : o ≠ v := fun h => by
        have hEq_uv : line u v = line u u' :=
          line_eq_of_mem (pair_subset_line u u' (by simp)) (h ▸ hoU) hTu.ne_ab
        have hv'_not_U : v' ∉ line u u' := fun hv'U =>
          hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
            (h ▸ hoU) hv'U (pair_subset_line v v' (by simp)) (pair_subset_line v v' (by simp)) hvv')
        have hp_u' : p = u' := by
          by_contra hne
          have hEq : line u' v' = line u u' :=
            IsLine.eq_of_mem_two ⟨u', v', hTu'.ne_ab, rfl⟩ ⟨u, u', huu', rfl⟩
              hp_m.2 (pair_subset_line u' v' (by simp))
              (hEq_uv ▸ hp_m.1) (pair_subset_line u u' (by simp)) hne
          exact hv'_not_U (hEq ▸ pair_subset_line u' v' (by simp))
        have hEq_pq : line p q = line u' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line p q) (isFlat_line u' w')
            ⟨u', hp_u' ▸ pair_subset_line p q (by simp), pair_subset_line u' w' (by simp)⟩).mp
            hpq_u'w'
        have hq_w' : q = w' := by
          by_contra hne
          have hEq : line u' w' = line v' w' :=
            IsLine.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩
              (hEq_pq ▸ pair_subset_line p q (by simp)) (pair_subset_line u' w' (by simp))
              hq_m.2 (pair_subset_line v' w' (by simp)) hne
          exact hTu'.not_mem_line_ac (hEq ▸ pair_subset_line v' w' (by simp))
        have hw'_vw : w' ∈ line v w := hq_w' ▸ hq_m.1
        have hEq_ww' : line w w' = line v w :=
          line_eq_of_mem (pair_subset_line v w (by simp)) hw'_vw hww'
        exact ho_not_W (by rw [h, hEq_ww']; exact pair_subset_line v w (by simp))
      have hov' : o ≠ v' := fun h => by
        have hEq_u'v' : line u' v' = line u u' :=
          line_eq_of_mem (pair_subset_line u u' (by simp)) (h ▸ hoU) hTu'.ne_ab
        have hv_not_U : v ∉ line u u' := fun hvU =>
          hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
            hvU (h ▸ hoU) (pair_subset_line v v' (by simp)) (pair_subset_line v v' (by simp)) hvv')
        have hp_u : p = u := by
          by_contra hne
          have hEq : line u v = line u u' :=
            IsLine.eq_of_mem_two ⟨u, v, hTu.ne_ab, rfl⟩ ⟨u, u', huu', rfl⟩
              hp_m.1 (pair_subset_line u v (by simp))
              (hEq_u'v' ▸ hp_m.2) (pair_subset_line u u' (by simp)) hne
          exact hv_not_U (hEq ▸ pair_subset_line u v (by simp))
        have hEq_pq : line p q = line u w :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line p q) (isFlat_line u w)
            ⟨u, hp_u ▸ pair_subset_line p q (by simp), pair_subset_line u w (by simp)⟩).mp hpq
        have hq_w : q = w := by
          by_contra hne
          have hEq : line u w = line v w :=
            IsLine.eq_of_mem_two ⟨u, w, hTu.ne_ac, rfl⟩ ⟨v, w, hTu.ne_bc, rfl⟩
              (hEq_pq ▸ pair_subset_line p q (by simp)) (pair_subset_line u w (by simp))
              hq_m.1 (pair_subset_line v w (by simp)) hne
          exact hTu.not_mem_line_ac (hEq ▸ pair_subset_line v w (by simp))
        have hw_v'w' : w ∈ line v' w' := hq_w ▸ hq_m.2
        have hEq_ww' : line w w' = line v' w' :=
          line_eq_of_mem hw_v'w' (pair_subset_line v' w' (by simp)) hww'
        exact ho_not_W (by rw [h, hEq_ww']; exact pair_subset_line v' w' (by simp))
      have ho_not_uw : o ∉ line u w := fun h => by
        have hEq1 : line u u' = line u w :=
          (line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou).symm.trans
            (line_eq_of_mem h (pair_subset_line u w (by simp)) hou)
        have hEq2 : line u w = line u' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u w) (isFlat_line u' w')
            ⟨u', hEq1 ▸ pair_subset_line u u' (by simp), pair_subset_line u' w' (by simp)⟩).mp huw
        exact hUW (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨w, w', hww', rfl⟩
          (hEq1 ▸ pair_subset_line u w (by simp)) (hEq1 ▸ hEq2 ▸ pair_subset_line u' w' (by simp))
          (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww')
      have ho_not_u'w' : o ∉ line u' w' := fun h => by
        have hEq1 : line u u' = line u' w' :=
          (line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou').symm.trans
            (line_eq_of_mem h (pair_subset_line u' w' (by simp)) hou')
        have hEq2 : line u' w' = line u w :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u' w') (isFlat_line u w)
            ⟨u, hEq1 ▸ pair_subset_line u u' (by simp), pair_subset_line u w (by simp)⟩).mp
            huw.symm
        exact hUW (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨w, w', hww', rfl⟩
          (hEq1 ▸ hEq2 ▸ pair_subset_line u w (by simp)) (hEq1 ▸ pair_subset_line u' w' (by simp))
          (pair_subset_line w w' (by simp)) (pair_subset_line w w' (by simp)) hww')
      have huw_disj : line u w ∩ line u' w' = ∅ := by
        by_contra hne
        have hEq : line u w = line u' w' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line u w) (isFlat_line u' w')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp huw
        have hEq2 : line u u' = line u w :=
          IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨u, w, hTu.ne_ac, rfl⟩
            (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp))
            (pair_subset_line u w (by simp)) (hEq ▸ pair_subset_line u' w' (by simp)) huu'
        exact ho_not_uw (hEq2 ▸ hoU)
      have how : o ≠ w := fun h => ho_not_uw (by rw [h]; exact pair_subset_line u w (by simp))
      -- In plane P_uw = flatHull (line u w ∪ line u' w'), line o w meets line u' w' at w''
      have hP_uw : IsPlane (flatHull (line u w ∪ line u' w')) := by
        have hle := ((isParallel_lines_iff h3rk ⟨u, w, hTu.ne_ac, rfl⟩
          ⟨u', w', hTu'.ne_ac, rfl⟩).mp huw).1
        have hu'_not : u' ∉ line u w := fun h =>
          Set.notMem_empty u' (huw_disj ▸ ⟨h, pair_subset_line u' w' (by simp)⟩)
        have hpl := isPlane_flatHull_insert ⟨u, w, hTu.ne_ac, rfl⟩ hu'_not
        have hge : (3 : Cardinal.{u}) ≤ rank (line u w ∪ line u' w') := by
          calc (3 : Cardinal.{u}) = rank (flatHull (insert u' (line u w))) := hpl.2.symm
            _ = rank (insert u' (line u w)) := rank_flatHull _
            _ ≤ rank (line u w ∪ line u' w') :=
                rank_mono (Set.insert_subset (Or.inr (pair_subset_line u' w' (by simp)))
                  Set.subset_union_left)
        exact ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact le_antisymm hle hge⟩
      have ho_Puw : o ∈ flatHull (line u w ∪ line u' w') :=
        isFlat_flatHull _ u (subset_flatHull _ (Or.inl (pair_subset_line u w (by simp))))
          u' (subset_flatHull _ (Or.inr (pair_subset_line u' w' (by simp)))) hoU
      have how_ne_uw : line o w ≠ line u w := fun h =>
        ho_not_uw (h ▸ pair_subset_line o w (by simp))
      obtain ⟨w'', ⟨hw''_ow, hw''_u'w'⟩, _⟩ := proclus_postulate hProcl hP_uw
        ⟨u, w, hTu.ne_ac, rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨o, w, how, rfl⟩
        (Set.subset_union_left.trans (subset_flatHull _))
        (Set.subset_union_right.trans (subset_flatHull _))
        (hP_uw.1 o ho_Puw w (subset_flatHull _ (Or.inl (pair_subset_line u w (by simp)))))
        (Set.disjoint_iff_inter_eq_empty.mpr huw_disj)
        ⟨w, ⟨pair_subset_line o w (by simp), pair_subset_line u w (by simp)⟩, fun z hz => by
          by_contra hzw
          exact how_ne_uw (IsLine.eq_of_mem_two ⟨o, w, how, rfl⟩ ⟨u, w, hTu.ne_ac, rfl⟩
            hz.1 (pair_subset_line o w (by simp)) hz.2 (pair_subset_line u w (by simp)) hzw)⟩
      have how'' : o ≠ w'' := fun h => ho_not_u'w' (h ▸ hw''_u'w')
      have hw''_ne_u' : w'' ≠ u' := fun h => by
        have hu'_ow : u' ∈ line o w := h ▸ hw''_ow
        have hEq : line u u' = line o w :=
          (line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou').symm.trans
            (line_eq_of_mem (pair_subset_line o w (by simp)) hu'_ow hou')
        have hw_U : w ∈ line u u' := hEq.symm ▸ pair_subset_line o w (by simp)
        have hEq2 : line u w = line u u' :=
          line_eq_of_mem (pair_subset_line u u' (by simp)) hw_U hTu.ne_ac
        exact ho_not_uw (hEq2 ▸ hoU)
      have hw''_not_u'v' : w'' ∉ line u' v' := fun h => by
        have hEq : line u' v' = line u' w' :=
          IsLine.eq_of_mem_two ⟨u', v', hTu'.ne_ab, rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩
            (pair_subset_line u' v' (by simp)) h (pair_subset_line u' w' (by simp))
            hw''_u'w' hw''_ne_u'.symm
        exact hTu'.not_mem_line_ab (hEq ▸ pair_subset_line u' w' (by simp))
      have hT_u'v'w'' : IsTriangle u' v' w'' := by
        have hpl := isPlane_flatHull_insert ⟨u', v', hTu'.ne_ab, rfl⟩ hw''_not_u'v'
        rw [← flatHull_pair u' v', flatHull_insert_flatHull] at hpl
        have hset : ({w'', u', v'} : Set X) = {u', v', w''} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({u', v', w''} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
      have hdj2 : DisjointTriangles u v w u' v' w'' := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ⟨ht1, ht2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl
        · rcases ht2 with rfl | rfl | rfl
          · exact huu' rfl
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({t, v, w} : Set X)) (by simp)
          · exact Set.notMem_empty t (huw_disj ▸ ⟨pair_subset_line t w (by simp), hw''_u'w'⟩)
        · rcases ht2 with rfl | rfl | rfl
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, t, w} : Set X)) (by simp)
          · exact hvv' rfl
          · have hv_ow : t ∈ line o w := hw''_ow
            have hEq : line o w = line t v' :=
              (line_eq_of_mem (pair_subset_line o w (by simp)) hv_ow hov).symm.trans
                (line_eq_of_mem hoV (pair_subset_line t v' (by simp)) hov)
            exact hw_not_V (hEq ▸ pair_subset_line o w (by simp))
        · rcases ht2 with rfl | rfl | rfl
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, v, t} : Set X)) (by simp)
          · exact not_mem_of_inter_eq_empty hdj (by simp : t ∈ ({u, v, t} : Set X)) (by simp)
          · exact Set.notMem_empty t (huw_disj ▸ ⟨pair_subset_line u t (by simp), hw''_u'w'⟩)
      have h1 : line o u = line u u' := line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou
      have h1' : line o u' = line u u' := line_eq_of_mem hoU (pair_subset_line u u' (by simp)) hou'
      have h2 : line o v = line v v' := line_eq_of_mem hoV (pair_subset_line v v' (by simp)) hov
      have h2' : line o v' = line v v' := line_eq_of_mem hoV (pair_subset_line v v' (by simp)) hov'
      have hpersp_o : ArePerspectiveFrom o u v w u' v' w'' :=
        ⟨hTu, hT_u'v'w'', ⟨o, u, hou, rfl⟩, ⟨o, v, hov, rfl⟩, ⟨o, w, how, rfl⟩,
          h1.trans h1'.symm, h2.trans h2'.symm,
          (line_eq_of_mem (pair_subset_line o w (by simp)) hw''_ow how'').symm,
          by rw [h1, h2]; exact hUV,
          fun heq => by
            have hw_U : w ∈ line u u' := h1 ▸ heq ▸ pair_subset_line o w (by simp)
            exact ho_not_uw (line_eq_of_mem (pair_subset_line u u' (by simp)) hw_U hTu.ne_ac ▸ hoU),
          fun heq => hw_not_V (h2 ▸ heq ▸ pair_subset_line o w (by simp))⟩
      have hu'w''_eq : line u' w'' = line u' w' :=
        line_eq_of_mem (pair_subset_line u' w' (by simp)) hw''_u'w' hw''_ne_u'.symm
      -- Find q' ∈ line v w ∩ line v' w'' with q' = q
      have hq_in_v'w'' : q ∈ line v' w'' := by
        by_cases hPQ : flatHull ({u, v, w} : Set X) = flatHull ({u', v', w''} : Set X)
        · have hPl : IsPlane (flatHull ({u, v, w} : Set X)) :=
            ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hTu⟩
          obtain ⟨q', hq'p, hq'_eq, hq'p_uw, _⟩ := theorem_10_7_1_in_plane hDes hProcl hPl
            (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
            (subset_flatHull _ (by simp))
            (hPQ ▸ subset_flatHull _ (by simp)) (hPQ ▸ subset_flatHull _ (by simp))
            (hPQ ▸ subset_flatHull _ (by simp)) hdj2 ⟨o, hpersp_o⟩ (hu'w''_eq.symm ▸ huw_disj) huv
          have hpq'_par : IsParallel (line p q') (line u w) := by
            have hq'_P : q' ∈ flatHull ({u, v, w} : Set X) :=
              hPl.1 v (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp))
                ((Set.mem_inter_iff _ _ _).mp (hq'_eq ▸ Set.mem_singleton q')).1
            have hp_P : p ∈ flatHull ({u, v, w} : Set X) :=
              hPl.1 u (subset_flatHull _ (by simp)) v (subset_flatHull _ (by simp)) hp_m.1
            have hsub : line p q' ∪ line u w ⊆ flatHull ({u, v, w} : Set X) :=
              Set.union_subset (hPl.1 p hp_P q' hq'_P)
                (hPl.1 u (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)))
            exact (isParallel_lines_iff h3rk ⟨p, q', hq'p.symm, rfl⟩ ⟨u, w, hTu.ne_ac, rfl⟩).mpr
              ⟨(rank_mono hsub).trans hPl.2.le, Or.inr hq'p_uw⟩
          have hpq'_eq : line p q' = line p q :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line p q') (isFlat_line p q)
              ⟨p, pair_subset_line p q' (by simp), pair_subset_line p q (by simp)⟩).mp
              (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
                ⟨p, q', hq'p.symm, rfl⟩ ⟨u, w, hTu.ne_ac, rfl⟩
                ⟨p, q, hpq_ne, rfl⟩ hpq'_par hpq.symm)
          have hvw_ne_pq : line v w ≠ line p q := fun h => by
            have hEq : line v w = line u w :=
              (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line u w)
                ⟨w, pair_subset_line v w (by simp), pair_subset_line u w (by simp)⟩).mp (h ▸ hpq)
            exact hTu.not_mem_line_ac (hEq ▸ pair_subset_line v w (by simp))
          have hq'_q : q' = q := by
            by_contra hne
            have hq'_vw : q' ∈ line v w :=
              ((Set.mem_inter_iff _ _ _).mp (hq'_eq ▸ Set.mem_singleton q')).1
            exact hvw_ne_pq (IsLine.eq_of_mem_two ⟨v, w, hTu.ne_bc, rfl⟩ ⟨p, q, hpq_ne, rfl⟩
              hq'_vw hq_m.1 (hpq'_eq ▸ pair_subset_line p q' (by simp))
              (pair_subset_line p q (by simp)) hne)
          rw [← hq'_q]
          exact (Set.mem_inter_iff _ _ _).mp (hq'_eq ▸ Set.mem_singleton q') |>.2
        · -- Distinct planes: Desargues (Theorem 10.2.1)
          -- gives q' ∈ line v w ∩ line v' w'' ⊆ P ∩ Q = line p q
          have hP1 : IsPlane (flatHull ({u, v, w} : Set X)) :=
            ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hTu⟩
          have hQ1 : IsPlane (flatHull ({u', v', w''} : Set X)) :=
            ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT_u'v'w''⟩
          have hQ1_eq : flatHull ({u', v', w''} : Set X) = flatHull ({u', v', w'} : Set X) := by
            have hle : flatHull ({u', v', w''} : Set X) ⊆ flatHull ({u', v', w'} : Set X) :=
              flatHull_minimal (isFlat_flatHull _) (by
                intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
                rcases hz with rfl | rfl | rfl
                · exact subset_flatHull _ (by simp)
                · exact subset_flatHull _ (by simp)
                · exact isFlat_flatHull _ u' (subset_flatHull _ (by simp))
                    w' (subset_flatHull _ (by simp)) hw''_u'w')
            exact h3rk _ _ (isFlat_flatHull _) (isFlat_flatHull _) hle
              (by rw [rank_flatHull, rank_flatHull, hT_u'v'w'', hTu'])
              (by rw [rank_flatHull, hT_u'v'w'']; exact Cardinal.ofNat_lt_aleph0)
              (by rw [rank_flatHull, hT_u'v'w''])
          have hT_rk := (isDesarguesian_iff_of_isProclus_isWeaklyModular hProcl hWM).mp hDes
            u v w u' v' w'' hdj2 ⟨o, hpersp_o⟩
          change rank ((line u v ∩ line u' v') ∪ (line v w ∩ line v' w'') ∪
            (line u w ∩ line u' w'')) = 0 ∨ _ at hT_rk
          rw [huv, hu'w''_eq, huw_disj, Set.union_empty] at hT_rk
          have hT2 : rank ({p} ∪ (line v w ∩ line v' w'')) = 2 := by
            rcases hT_rk with h0 | h2
            · exfalso; exact rank_ne_zero_of_nonempty ⟨p, Or.inl rfl⟩ h0
            · exact h2
          have hne_vw : (line v w ∩ line v' w'').Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            rw [hemp, Set.union_empty, rank_singleton] at hT2; norm_num at hT2
          obtain ⟨q', hq'_vw, hq'_v'w''⟩ := hne_vw
          have hPQ_inter_eq : flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X) =
              line p q := by
            have hp_PQ : p ∈ flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X) :=
              ⟨hP1.1 u (subset_flatHull _ (by simp)) v (subset_flatHull _ (by simp)) hp_m.1,
               hQ1.1 u' (subset_flatHull _ (by simp)) v' (subset_flatHull _ (by simp)) hp_m.2⟩
            have hq_PQ : q ∈ flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X) :=
              ⟨hP1.1 v (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)) hq_m.1,
               hQ1_eq ▸ isFlat_flatHull _ v' (subset_flatHull _ (by simp))
                 w' (subset_flatHull _ (by simp)) hq_m.2⟩
            have hPQ_flat : IsFlat
              (flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X)) :=
              fun x hx y hy => Set.subset_inter (hP1.1 x hx.1 y hy.1) (hQ1.1 x hx.2 y hy.2)
            have hle : line p q ⊆ flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X) :=
              hPQ_flat p hp_PQ q hq_PQ
            have hlt : rank
              (flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X)) < 3 := by
              by_contra hge; push Not at hge
              have hrk : rank
                (flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X)) = 3 :=
                le_antisymm ((rank_mono Set.inter_subset_left).trans hP1.2.le) hge
              have hEqP := h3rk _ _ hPQ_flat hP1.1 Set.inter_subset_left
                (hrk.trans hP1.2.symm) (by rw [hrk]; exact Cardinal.ofNat_lt_aleph0) (by rw [hrk])
              have hEqQ := h3rk _ _ hPQ_flat hQ1.1 Set.inter_subset_right
                (hrk.trans hQ1.2.symm) (by rw [hrk]; exact Cardinal.ofNat_lt_aleph0) (by rw [hrk])
              exact hPQ (hEqP.symm.trans hEqQ)
            have hrk2 : rank
              (flatHull ({u, v, w} : Set X) ∩ flatHull ({u', v', w''} : Set X)) = 2 := by
              have hge2 : (2 : Cardinal.{u}) ≤ rank (flatHull ({u, v, w} : Set X) ∩
                  flatHull ({u', v', w''} : Set X)) := by
                rw [← ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩).2]
                exact rank_mono hle
              exact le_antisymm (cardinal_le_nat_of_lt_succ (k := 2) (by norm_num; exact hlt)) hge2
            exact (h3rk _ _ (isFlat_line p q) hPQ_flat hle
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩).2, hrk2])
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩).2];
                  exact Cardinal.ofNat_lt_aleph0)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq_ne, rfl⟩).2];
                  norm_num)).symm
          have hq'_pq : q' ∈ line p q := hPQ_inter_eq ▸
            ⟨hP1.1 v (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)) hq'_vw,
             hQ1.1 v' (subset_flatHull _ (by simp)) w'' (subset_flatHull _ (by simp)) hq'_v'w''⟩
          have hvw_ne_pq : line v w ≠ line p q := fun h => by
            have hEq : line v w = line u w :=
              (isParallel_iff_eq_of_inter_nonempty (isFlat_line v w) (isFlat_line u w)
                ⟨w, pair_subset_line v w (by simp), pair_subset_line u w (by simp)⟩).mp (h ▸ hpq)
            exact hTu.not_mem_line_ac (hEq ▸ pair_subset_line v w (by simp))
          have hq'_q : q' = q := by
            by_contra hne
            exact hvw_ne_pq (IsLine.eq_of_mem_two ⟨v, w, hTu.ne_bc, rfl⟩ ⟨p, q, hpq_ne, rfl⟩
              hq'_vw hq_m.1 hq'_pq (pair_subset_line p q (by simp)) hne)
          exact hq'_q ▸ hq'_v'w''
      -- q ≠ v' (since w ∉ line v v'), so w'' ∈ line u' w' ∩ line v' q = {w'}
      have hqv' : q ≠ v' := fun h => by
        have hv'_vw : v' ∈ line v w := h ▸ hq_m.1
        have hEq : line v v' = line v w :=
          line_eq_of_mem (pair_subset_line v w (by simp)) hv'_vw hvv'
        exact hw_not_V (hEq ▸ pair_subset_line v w (by simp))
      have hv'w''_eq : line v' w'' = line v' w' :=
        IsLine.eq_of_mem_two ⟨v', w'', hT_u'v'w''.ne_bc, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩
          (pair_subset_line v' w'' (by simp)) hq_in_v'w''
          (pair_subset_line v' w' (by simp)) hq_m.2 hqv'.symm
      have hw''_eq_w' : w'' = w' := by
        by_contra hne
        have hEq : line u' w' = line v' w' :=
          IsLine.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩
            hw''_u'w' (pair_subset_line u' w' (by simp))
            (hv'w''_eq ▸ pair_subset_line v' w'' (by simp)) (pair_subset_line v' w' (by simp)) hne
        exact hTu'.not_mem_line_ac (hEq ▸ pair_subset_line v' w' (by simp))
      have hEq_ow : line o w = line w w' :=
        (line_eq_of_mem (pair_subset_line o w (by simp)) (hw''_eq_w' ▸ hw''_ow) hww').symm
      exact ho_not_W (hEq_ow ▸ pair_subset_line o w (by simp))
    have hex_o : ∃ o : X, o ∈ A ∧ o ∈ B ∧ o ∈ C := by
      rcases hO with ⟨o, hoAB | hoBC⟩
      · by_cases hcB : c ∉ B
        · exact ⟨o, hoAB.1, hoAB.2,
            hconc_w hT1 hT2 hdisj hAB hAC hBC hac hab hbc hxy hoAB hcB⟩
        · push Not at hcB
          have hc'B : c' ∉ B := fun h =>
            hBC (IsLine.eq_of_mem_two hB hC hcB h (pair_subset_line c c' (by simp))
              (pair_subset_line c c' (by simp)) hcc')
          have hdj' : DisjointTriangles a' b' c' a b c := by
            unfold DisjointTriangles at hdisj ⊢; rwa [Set.inter_comm]
          have hA_eq : line a' a = A := line_comm a' a
          have hB_eq : line b' b = B := line_comm b' b
          have hC_eq : line c' c = C := line_comm c' c
          have hxy' : IsParallel (line x y) (line a' c') :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
              ⟨x, y, fun h => by
                have hrk := rank_eq_of_isParallel h3rk (isFlat_line x y) (isFlat_line a c)
                  (lt_min (pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty
                    ⟨x, pair_subset_line x y (by simp)⟩))
                    (pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty
                    ⟨a, pair_subset_line a c (by simp)⟩)))
                  ((min_le_right _ _).trans_lt (by
                    rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
                    ⟨a, c, hT1.ne_ac, rfl⟩).2]; norm_num))
                  hxy
                rw [h, line_self, rank_singleton,
                  ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, hT1.ne_ac, rfl⟩).2] at hrk
                norm_num at hrk, rfl⟩
              ⟨a, c, hT1.ne_ac, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩ hxy hac
          exact ⟨o, hoAB.1, hoAB.2, hC_eq ▸
            hconc_w hT2 hT1 hdj' (by rwa [hA_eq, hB_eq]) (by rwa [hA_eq, hC_eq])
              (by rwa [hB_eq, hC_eq]) hac.symm (Set.inter_comm _ _ ▸ hab) (Set.inter_comm _ _ ▸ hbc)
              hxy' (by rwa [hA_eq, hB_eq]) (by rwa [hB_eq])⟩
      · have hT1' : IsTriangle c b a := by
          unfold IsTriangle at hT1 ⊢
          have h : ({c, b, a} : Set X) = {a, b, c} := by ext z; simp; tauto
          rwa [h]
        have hT2' : IsTriangle c' b' a' := by
          unfold IsTriangle at hT2 ⊢
          have h : ({c', b', a'} : Set X) = {a', b', c'} := by ext z; simp; tauto
          rwa [h]
        have hdj' : DisjointTriangles c b a c' b' a' := by
          unfold DisjointTriangles at hdisj ⊢
          have h1 : ({c, b, a} : Set X) = {a, b, c} := by ext z; simp; tauto
          have h2 : ({c', b', a'} : Set X) = {a', b', c'} := by ext z; simp; tauto
          rwa [h1, h2]
        have hab' : line c b ∩ line c' b' = {y} := by rwa [line_comm c b, line_comm c' b']
        have hbc' : line b a ∩ line b' a' = {x} := by rwa [line_comm b a, line_comm b' a']
        have hac' : IsParallel (line c a) (line c' a') := by rwa [line_comm c a, line_comm c' a']
        have hxy' : IsParallel (line y x) (line c a) := by rwa [line_comm y x, line_comm c a]
        by_cases haB : a ∉ B
        · exact ⟨o, hconc_w hT1' hT2' hdj' hBC.symm hAC.symm hAB.symm hac' hab' hbc' hxy'
            ⟨hoBC.2, hoBC.1⟩ haB, hoBC.1, hoBC.2⟩
        · push Not at haB
          have ha'B : a' ∉ B := fun h =>
            hAB (IsLine.eq_of_mem_two hA hB (pair_subset_line a a' (by simp))
              (pair_subset_line a a' (by simp)) haB h haa')
          have hdj'' : DisjointTriangles c' b' a' c b a := by
            unfold DisjointTriangles at hdj' ⊢; rwa [Set.inter_comm]
          have hA_eq : line a' a = A := line_comm a' a
          have hB_eq : line b' b = B := line_comm b' b
          have hC_eq : line c' c = C := line_comm c' c
          have hxy'' : IsParallel (line y x) (line c' a') :=
            isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
              ⟨y, x, fun h => by
                have hrk := rank_eq_of_isParallel h3rk (isFlat_line y x) (isFlat_line c a)
                  (lt_min (pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty
                    ⟨y, pair_subset_line y x (by simp)⟩))
                    (pos_iff_ne_zero.mpr (rank_ne_zero_of_nonempty
                    ⟨c, pair_subset_line c a (by simp)⟩)))
                  ((min_le_right _ _).trans_lt (by
                    rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
                    ⟨c, a, hT1'.ne_ac, rfl⟩).2]; norm_num))
                  hxy'
                rw [h, line_self, rank_singleton,
                  ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨c, a, hT1'.ne_ac, rfl⟩).2] at hrk
                norm_num at hrk, rfl⟩
              ⟨c, a, hT1'.ne_ac, rfl⟩ ⟨c', a', hT2'.ne_ac, rfl⟩ hxy' hac'
          exact ⟨o, hA_eq ▸ hconc_w hT2' hT1' hdj'' (by rw [hC_eq, hB_eq]; exact hBC.symm)
            (by rw [hC_eq, hA_eq]; exact hAC.symm) (by rw [hB_eq, hA_eq]; exact hAB.symm)
            hac'.symm (Set.inter_comm _ _ ▸ hab') (Set.inter_comm _ _ ▸ hbc') hxy''
            (by rw [hC_eq, hB_eq]; exact ⟨hoBC.2, hoBC.1⟩) (by rwa [hB_eq]), hoBC.1, hoBC.2⟩
    obtain ⟨o, hoA, hoB, hoC⟩ := hex_o
    refine ⟨?_, o, ?_, ?_⟩
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro z hz; by_contra hzo
      exact hAB (IsLine.eq_of_mem_two hA hB (hz A (by simp [A])) hoA (hz B (by simp [B])) hoB hzo)
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hO
    have hAB_emp : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      Set.notMem_empty z (hO ▸ Or.inl hz)
    have hBC_emp : B ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      Set.notMem_empty z (hO ▸ Or.inr hz)
    have hpar_AB : IsParallel A B := (isParallel_lines_iff h3rk hA hB).mpr ⟨hcop_AB, Or.inr hAB_emp⟩
    have hpar_BC : IsParallel B C := (isParallel_lines_iff h3rk hB hC).mpr ⟨hcop_BC, Or.inr hBC_emp⟩
    have hpar_AC : IsParallel A C :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hA hB hC hpar_AB hpar_BC
    refine ⟨?_, ?_⟩
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL hM
      rcases hL with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl
      all_goals first
        | exact isParallel_refl _
        | exact hpar_AB | exact hpar_AB.symm
        | exact hpar_BC | exact hpar_BC.symm
        | exact hpar_AC | exact hpar_AC.symm

private lemma collinear_axis_coplanar
    (hDes : IsDesarguesian X) (hProcl : IsProclus X)
    {u₁ v₁ w u₁' v₁' w'' p₁ q₁ r₁ o : X}
    (hT : IsTriangle u₁ v₁ w) (hT'' : IsTriangle u₁' v₁' w'')
    (hdj'' : DisjointTriangles u₁ v₁ w u₁' v₁' w'')
    (hpersp : ArePerspectiveFrom o u₁ v₁ w u₁' v₁' w'')
    (hu₁v₁ : line u₁ v₁ ∩ line u₁' v₁' = {p₁})
    (hu₁w'' : line u₁ w ∩ line u₁' w'' = {r₁})
    (hp₁r₁ : p₁ ≠ r₁) (hq₁_pr : q₁ ∈ line p₁ r₁) (hq₁_vw : q₁ ∈ line v₁ w)
    (hv₁_not_pr : v₁ ∉ line p₁ r₁)
    (hPQ : flatHull ({u₁, v₁, w} : Set X) = flatHull ({u₁', v₁', w''} : Set X)) :
    q₁ ∈ line v₁' w'' := by
  have hPl : IsPlane (flatHull ({u₁, v₁, w} : Set X)) :=
    ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT⟩
  have hT_rk := hDes _ hPl u₁ v₁ w u₁' v₁' w''
    (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
    (subset_flatHull _ (by simp))
    (hPQ ▸ subset_flatHull _ (by simp)) (hPQ ▸ subset_flatHull _ (by simp))
    (hPQ ▸ subset_flatHull _ (by simp)) hdj'' ⟨o, hpersp⟩
  set T' : Set X := (line u₁ v₁ ∩ line u₁' v₁') ∪ (line v₁ w ∩ line v₁' w'') ∪
    (line u₁ w ∩ line u₁' w'')
  have hp₁_T' : p₁ ∈ T' := Or.inl (Or.inl (hu₁v₁ ▸ Set.mem_singleton p₁))
  have hr₁_T' : r₁ ∈ T' := Or.inr (hu₁w'' ▸ Set.mem_singleton r₁)
  have hT'_2 : rank T' = 2 := by
    rcases hT_rk with h0 | h2
    · exfalso; exact rank_ne_zero_of_nonempty ⟨p₁, hp₁_T'⟩ h0
    · exact h2
  have hFT' : IsLine (flatHull T') :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr
      ⟨isFlat_flatHull T', by rw [rank_flatHull, hT'_2]⟩
  have hsub_pr : line v₁ w ∩ line v₁' w'' ⊆ line p₁ r₁ := by
    intro t ht
    rw [hFT'.line_eq (subset_flatHull T' hp₁_T') (subset_flatHull T' hr₁_T') hp₁r₁]
    exact subset_flatHull T' (Or.inl (Or.inr ht))
  have hne_vw : (line v₁ w ∩ line v₁' w'').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h1' : ({v₁, u₁, w} : Set X) = {u₁, v₁, w} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have h2' : ({v₁', u₁', w''} : Set X) = {u₁', v₁', w''} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hdj_sw : DisjointTriangles v₁ u₁ w v₁' u₁' w'' := by
      unfold DisjointTriangles at hdj'' ⊢; rwa [h1', h2']
    have hpersp_sw : AreCentrallyPerspective v₁ u₁ w v₁' u₁' w'' :=
      ⟨o, by unfold IsTriangle at hT ⊢; rwa [h1'],
        by unfold IsTriangle at hT'' ⊢; rwa [h2'],
        hpersp.2.2.2.1, hpersp.2.2.1, hpersp.2.2.2.2.1,
        hpersp.2.2.2.2.2.2.1, hpersp.2.2.2.2.2.1, hpersp.2.2.2.2.2.2.2.1,
        hpersp.2.2.2.2.2.2.2.2.1.symm, hpersp.2.2.2.2.2.2.2.2.2.2,
        hpersp.2.2.2.2.2.2.2.2.2.1⟩
    obtain ⟨r', _, hr'_eq, hpr'_vw, _⟩ := theorem_10_7_1_in_plane hDes hProcl hPl
      (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
      (subset_flatHull _ (by simp))
      (hPQ ▸ subset_flatHull _ (by simp)) (hPQ ▸ subset_flatHull _ (by simp))
      (hPQ ▸ subset_flatHull _ (by simp)) hdj_sw hpersp_sw hemp
      (by rw [line_comm v₁ u₁, line_comm v₁' u₁']; exact hu₁v₁)
    have hr'r₁ : r' = r₁ := Set.singleton_eq_singleton_iff.mp (hr'_eq.symm.trans hu₁w'')
    rw [hr'r₁] at hpr'_vw
    exact Set.notMem_empty q₁ (hpr'_vw ▸ ⟨hq₁_pr, hq₁_vw⟩)
  obtain ⟨q', hq'_vw, hq'_v₁'w''⟩ := hne_vw
  have hq'_q₁ : q' = q₁ := by
    by_contra hne
    have hEq : line v₁ w = line p₁ r₁ :=
      IsLine.eq_of_mem_two ⟨v₁, w, hT.ne_bc, rfl⟩ ⟨p₁, r₁, hp₁r₁, rfl⟩
        hq'_vw hq₁_vw (hsub_pr ⟨hq'_vw, hq'_v₁'w''⟩) hq₁_pr hne
    exact hv₁_not_pr (hEq ▸ pair_subset_line v₁ w (by simp))
  exact hq'_q₁ ▸ hq'_v₁'w''

private lemma collinear_axis_distinct_planes
    (h3rk : IsKRanked X 3)
    {u₁ v₁ w u₁' v₁' w'' p₁ q₁ r₁ o : X}
    (hT : IsTriangle u₁ v₁ w) (hT'' : IsTriangle u₁' v₁' w'')
    (hpersp : ArePerspectiveFrom o u₁ v₁ w u₁' v₁' w'')
    (hw''_ow : w'' ∈ line o w)
    (hp₁_u'v' : p₁ ∈ line u₁' v₁') (hr₁_u'w'' : r₁ ∈ line u₁' w'')
    (hq₁_pr : q₁ ∈ line p₁ r₁) (hq₁_vw : q₁ ∈ line v₁ w)
    (hPQ : flatHull ({u₁, v₁, w} : Set X) ≠ flatHull ({u₁', v₁', w''} : Set X)) :
    q₁ ∈ line v₁' w'' := by
  have hP1 : IsPlane (flatHull ({u₁, v₁, w} : Set X)) :=
    ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT⟩
  have hQ1 : IsPlane (flatHull ({u₁', v₁', w''} : Set X)) :=
    ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT''⟩
  have hp₁_Q1 : p₁ ∈ flatHull ({u₁', v₁', w''} : Set X) :=
    hQ1.1 u₁' (subset_flatHull _ (by simp)) v₁' (subset_flatHull _ (by simp)) hp₁_u'v'
  have hr₁_Q1 : r₁ ∈ flatHull ({u₁', v₁', w''} : Set X) :=
    hQ1.1 u₁' (subset_flatHull _ (by simp)) w'' (subset_flatHull _ (by simp)) hr₁_u'w''
  have hq₁_Q1 : q₁ ∈ flatHull ({u₁', v₁', w''} : Set X) :=
    hQ1.1 p₁ hp₁_Q1 r₁ hr₁_Q1 hq₁_pr
  let R : Set X := flatHull ({o, v₁, w} : Set X)
  have hR : IsPlane R := by
    have hpl := isPlane_flatHull_insert ⟨v₁, w, hT.ne_bc, rfl⟩ hpersp.o_not_mem_bc
    rwa [← flatHull_pair v₁ w, flatHull_insert_flatHull] at hpl
  have hq₁_R : q₁ ∈ R :=
    hR.1 v₁ (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)) hq₁_vw
  have hv₁'_R : v₁' ∈ R :=
    hR.1 o (subset_flatHull _ (by simp)) v₁ (subset_flatHull _ (by simp))
      (hpersp.2.2.2.2.2.2.1 ▸ pair_subset_line o v₁' (by simp))
  have hw''_R : w'' ∈ R :=
    hR.1 o (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)) hw''_ow
  have hRQ_flat : IsFlat (R ∩ flatHull ({u₁', v₁', w''} : Set X)) :=
    fun s hs t ht => Set.subset_inter (hR.1 s hs.1 t ht.1) (hQ1.1 s hs.2 t ht.2)
  have hle : line v₁' w'' ⊆ R ∩ flatHull ({u₁', v₁', w''} : Set X) :=
    hRQ_flat v₁' ⟨hv₁'_R, subset_flatHull _ (by simp)⟩
      w'' ⟨hw''_R, subset_flatHull _ (by simp)⟩
  have hR_ne_Q1 : R ≠ flatHull ({u₁', v₁', w''} : Set X) := fun hEq => by
    have hu₁'_R : u₁' ∈ R := hEq ▸ subset_flatHull _ (by simp)
    have hu₁_R : u₁ ∈ R :=
      hR.1 o (subset_flatHull _ (by simp)) u₁' hu₁'_R
        (hpersp.2.2.2.2.2.1.symm ▸ pair_subset_line o u₁ (by simp))
    have hPsubR : flatHull ({u₁, v₁, w} : Set X) ⊆ R := flatHull_minimal hR.1 (by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact hu₁_R
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp))
    have hPR : flatHull ({u₁, v₁, w} : Set X) = R :=
      h3rk _ _ hP1.1 hR.1 hPsubR (hP1.2.trans hR.2.symm)
        (by rw [hP1.2]; exact Cardinal.ofNat_lt_aleph0) (by rw [hP1.2])
    exact hPQ (hPR.trans hEq)
  have hlt : rank (R ∩ flatHull ({u₁', v₁', w''} : Set X)) < 3 := by
    by_contra hge; push Not at hge
    have hrk : rank (R ∩ flatHull ({u₁', v₁', w''} : Set X)) = 3 :=
      le_antisymm ((rank_mono Set.inter_subset_left).trans hR.2.le) hge
    have h1' := h3rk _ _ hRQ_flat hR.1 Set.inter_subset_left
      (hrk.trans hR.2.symm) (by rw [hrk]; exact Cardinal.ofNat_lt_aleph0) (by rw [hrk])
    have h2' := h3rk _ _ hRQ_flat hQ1.1 Set.inter_subset_right
      (hrk.trans hQ1.2.symm) (by rw [hrk]; exact Cardinal.ofNat_lt_aleph0) (by rw [hrk])
    exact hR_ne_Q1 (h1'.symm.trans h2')
  have hrk_v'w'' : rank (line v₁' w'') = 2 :=
    ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨v₁', w'', hT''.ne_bc, rfl⟩).2
  have hrk2 : rank (R ∩ flatHull ({u₁', v₁', w''} : Set X)) = 2 :=
    le_antisymm (cardinal_le_nat_of_lt_succ (k := 2) (by norm_num; exact hlt))
      (hrk_v'w'' ▸ rank_mono hle)
  have hEq := h3rk _ _ (isFlat_line v₁' w'') hRQ_flat hle
    (hrk_v'w''.trans hrk2.symm) (by rw [hrk_v'w'']; exact Cardinal.ofNat_lt_aleph0)
    (by rw [hrk_v'w'']; norm_num)
  exact hEq ▸ ⟨hq₁_R, hq₁_Q1⟩

private lemma collinear_axis_step
    (hDes : IsDesarguesian X) (hProcl : IsProclus X) (h3rk : IsKRanked X 3)
    {u₁ v₁ w u₁' v₁' w' p₁ q₁ r₁ o : X}
    (hT : IsTriangle u₁ v₁ w) (hT' : IsTriangle u₁' v₁' w')
    (hdj₁ : DisjointTriangles u₁ v₁ w u₁' v₁' w')
    (hu₁u₁' : u₁ ≠ u₁') (hv₁v₁' : v₁ ≠ v₁') (hww' : w ≠ w')
    (hU₁V₁ : line u₁ u₁' ≠ line v₁ v₁')
    (hu₁v₁ : line u₁ v₁ ∩ line u₁' v₁' = {p₁}) (hv₁w : line v₁ w ∩ line v₁' w' = {q₁})
    (hu₁w : line u₁ w ∩ line u₁' w' = {r₁})
    (hp₁_not : p₁ ∉ ({u₁, u₁', v₁, v₁', w, w'} : Set X))
    (hq₁_not : q₁ ∉ ({u₁, u₁', v₁, v₁', w, w'} : Set X))
    (hcol₁ : rank ({p₁, q₁, r₁} : Set X) ≤ 2)
    (hoU₁ : o ∈ line u₁ u₁') (hoV₁ : o ∈ line v₁ v₁')
    (hu₁V₁ : u₁ ∉ line v₁ v₁') (hu₁'V₁ : u₁' ∉ line v₁ v₁')
    (hv₁U₁ : v₁ ∉ line u₁ u₁') (hv₁'U₁ : v₁' ∉ line u₁ u₁')
    (hwU₁ : w ∉ line u₁ u₁') (hw'U₁ : w' ∉ line u₁ u₁')
    (hwV₁ : w ∉ line v₁ v₁') (hu₁'W : u₁' ∉ line w w')
    (hmeet : (line o w ∩ line u₁' w').Nonempty) : o ∈ line w w' := by
  obtain ⟨w'', hw''_ow, hw''_u₁'w'⟩ := hmeet
  have how : o ≠ w := fun h => hwU₁ (h ▸ hoU₁)
  have ho_u₁ : o ≠ u₁ := fun h => hu₁V₁ (h ▸ hoV₁)
  have ho_u₁' : o ≠ u₁' := fun h => hu₁'V₁ (h ▸ hoV₁)
  have ho_v₁ : o ≠ v₁ := fun h => hv₁U₁ (h ▸ hoU₁)
  have ho_v₁' : o ≠ v₁' := fun h => hv₁'U₁ (h ▸ hoU₁)
  have hp₁_m : p₁ ∈ line u₁ v₁ ∧ p₁ ∈ line u₁' v₁' := by
    rw [← Set.mem_inter_iff, hu₁v₁]; exact Set.mem_singleton p₁
  have hq₁_m : q₁ ∈ line v₁ w ∧ q₁ ∈ line v₁' w' := by
    rw [← Set.mem_inter_iff, hv₁w]; exact Set.mem_singleton q₁
  have hr₁_m : r₁ ∈ line u₁ w ∧ r₁ ∈ line u₁' w' := by
    rw [← Set.mem_inter_iff, hu₁w]; exact Set.mem_singleton r₁
  have hp₁r₁ : p₁ ≠ r₁ := fun h => by
    have hp₁u₁ : p₁ = u₁ := by
      by_contra hne
      have hEq : line u₁ v₁ = line u₁ w :=
        IsLine.eq_of_mem_two ⟨u₁, v₁, hT.ne_ab, rfl⟩ ⟨u₁, w, hT.ne_ac, rfl⟩
          hp₁_m.1 (pair_subset_line u₁ v₁ (by simp))
          (h ▸ hr₁_m.1) (pair_subset_line u₁ w (by simp)) hne
      exact hT.not_mem_line_ab (hEq ▸ pair_subset_line u₁ w (by simp))
    exact hp₁_not (by simp [hp₁u₁])
  have hq₁_pr : q₁ ∈ line p₁ r₁ := by
    have hrk2 : rank ({p₁, q₁, r₁} : Set X) = 2 := by
      apply le_antisymm hcol₁
      have hsub : ({p₁, r₁} : Set X) ⊆ {p₁, q₁, r₁} := by
        intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
      have h2 : rank ({p₁, r₁} : Set X) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p₁, r₁, hp₁r₁, rfl⟩).2
      exact h2 ▸ rank_mono hsub
    have hL : IsLine (flatHull ({p₁, q₁, r₁} : Set X)) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hrk2]⟩
    rw [hL.line_eq (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hp₁r₁]
    exact subset_flatHull _ (by simp)
  have hw''_ne_o : w'' ≠ o := fun h => by
    have ho_u₁'w' : o ∈ line u₁' w' := h ▸ hw''_u₁'w'
    have hEq : line u₁ u₁' = line u₁' w' :=
      (line_eq_of_mem hoU₁ (pair_subset_line u₁ u₁' (by simp)) ho_u₁').symm.trans
        (line_eq_of_mem ho_u₁'w' (pair_subset_line u₁' w' (by simp)) ho_u₁')
    exact hw'U₁ (hEq ▸ pair_subset_line u₁' w' (by simp))
  have hw''_ne_w : w'' ≠ w := fun h => by
    have hw_u₁'w' : w ∈ line u₁' w' := h ▸ hw''_u₁'w'
    have hEq : line w w' = line u₁' w' :=
      line_eq_of_mem hw_u₁'w' (pair_subset_line u₁' w' (by simp)) hww'
    exact hu₁'W (hEq ▸ pair_subset_line u₁' w' (by simp))
  have hw''_ne_u₁' : w'' ≠ u₁' := fun h => by
    have hu₁'_ow : u₁' ∈ line o w := h ▸ hw''_ow
    have hEq : line u₁ u₁' = line o w :=
      (line_eq_of_mem hoU₁ (pair_subset_line u₁ u₁' (by simp)) ho_u₁').symm.trans
        (line_eq_of_mem (pair_subset_line o w (by simp)) hu₁'_ow ho_u₁')
    exact hwU₁ (hEq ▸ pair_subset_line o w (by simp))
  have hw''_not_u₁'v₁' : w'' ∉ line u₁' v₁' := fun h => by
    have hEq : line u₁' v₁' = line u₁' w' :=
      IsLine.eq_of_mem_two ⟨u₁', v₁', hT'.ne_ab, rfl⟩ ⟨u₁', w', hT'.ne_ac, rfl⟩
        (pair_subset_line u₁' v₁' (by simp)) h (pair_subset_line u₁' w' (by simp))
        hw''_u₁'w' hw''_ne_u₁'.symm
    exact hT'.not_mem_line_ab (hEq ▸ pair_subset_line u₁' w' (by simp))
  have hT'' : IsTriangle u₁' v₁' w'' := by
    have hpl := isPlane_flatHull_insert ⟨u₁', v₁', hT'.ne_ab, rfl⟩ hw''_not_u₁'v₁'
    rw [← flatHull_pair u₁' v₁', flatHull_insert_flatHull] at hpl
    have hset : ({w'', u₁', v₁'} : Set X) = {u₁', v₁', w''} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({u₁', v₁', w''} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hdj'' : DisjointTriangles u₁ v₁ w u₁' v₁' w'' := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl
    · rcases ht2 with rfl | rfl | rfl
      · exact hu₁u₁' rfl
      · exact not_mem_of_inter_eq_empty hdj₁ (by simp : t ∈ ({t, v₁, w} : Set X)) (by simp)
      · have hEq : line t u₁' = line o w :=
          (line_eq_of_mem hoU₁ (pair_subset_line t u₁' (by simp)) ho_u₁).symm.trans
            (line_eq_of_mem (pair_subset_line o w (by simp)) hw''_ow ho_u₁)
        exact hwU₁ (hEq ▸ pair_subset_line o w (by simp))
    · rcases ht2 with rfl | rfl | rfl
      · exact not_mem_of_inter_eq_empty hdj₁ (by simp : t ∈ ({u₁, t, w} : Set X)) (by simp)
      · exact hv₁v₁' rfl
      · have hEq : line t v₁' = line o w :=
          (line_eq_of_mem hoV₁ (pair_subset_line t v₁' (by simp)) ho_v₁).symm.trans
            (line_eq_of_mem (pair_subset_line o w (by simp)) hw''_ow ho_v₁)
        exact hwV₁ (hEq ▸ pair_subset_line o w (by simp))
    · rcases ht2 with rfl | rfl | rfl
      · exact not_mem_of_inter_eq_empty hdj₁ (by simp : t ∈ ({u₁, v₁, t} : Set X)) (by simp)
      · exact not_mem_of_inter_eq_empty hdj₁ (by simp : t ∈ ({u₁, v₁, t} : Set X)) (by simp)
      · exact hw''_ne_w rfl
  have h1 : line o u₁ = line u₁ u₁' :=
    line_eq_of_mem hoU₁ (pair_subset_line u₁ u₁' (by simp)) ho_u₁
  have h1' : line o u₁' = line u₁ u₁' :=
    line_eq_of_mem hoU₁ (pair_subset_line u₁ u₁' (by simp)) ho_u₁'
  have h2 : line o v₁ = line v₁ v₁' :=
    line_eq_of_mem hoV₁ (pair_subset_line v₁ v₁' (by simp)) ho_v₁
  have h2' : line o v₁' = line v₁ v₁' :=
    line_eq_of_mem hoV₁ (pair_subset_line v₁ v₁' (by simp)) ho_v₁'
  have hpersp : ArePerspectiveFrom o u₁ v₁ w u₁' v₁' w'' :=
    ⟨hT, hT'', ⟨o, u₁, ho_u₁, rfl⟩, ⟨o, v₁, ho_v₁, rfl⟩, ⟨o, w, how, rfl⟩,
      h1.trans h1'.symm, h2.trans h2'.symm,
      (line_eq_of_mem (pair_subset_line o w (by simp)) hw''_ow hw''_ne_o.symm).symm,
      by rw [h1, h2]; exact hU₁V₁,
      fun heq => hwU₁ (h1 ▸ heq ▸ pair_subset_line o w (by simp)),
      fun heq => hwV₁ (h2 ▸ heq ▸ pair_subset_line o w (by simp))⟩
  have hu₁'w''_eq : line u₁' w'' = line u₁' w' :=
    line_eq_of_mem (pair_subset_line u₁' w' (by simp)) hw''_u₁'w' hw''_ne_u₁'.symm
  have hv₁_not_pr : v₁ ∉ line p₁ r₁ := fun hv₁_pr => by
    have hv₁p₁ : v₁ ≠ p₁ := fun h => hp₁_not (by simp [h])
    have hv₁q₁ : v₁ ≠ q₁ := fun h => hq₁_not (by simp [h])
    have hEq1 : line u₁ v₁ = line p₁ r₁ :=
      IsLine.eq_of_mem_two ⟨u₁, v₁, hT.ne_ab, rfl⟩ ⟨p₁, r₁, hp₁r₁, rfl⟩
        hp₁_m.1 (pair_subset_line u₁ v₁ (by simp))
        (pair_subset_line p₁ r₁ (by simp)) hv₁_pr hv₁p₁.symm
    have hEq2 : line v₁ w = line p₁ r₁ :=
      IsLine.eq_of_mem_two ⟨v₁, w, hT.ne_bc, rfl⟩ ⟨p₁, r₁, hp₁r₁, rfl⟩
        (pair_subset_line v₁ w (by simp)) hq₁_m.1 hv₁_pr hq₁_pr hv₁q₁
    exact hT.not_mem_line_ab (hEq1 ▸ hEq2.symm ▸ pair_subset_line v₁ w (by simp))
  have hq₁_in : q₁ ∈ line v₁' w'' := by
    by_cases hPQ : flatHull ({u₁, v₁, w} : Set X) = flatHull ({u₁', v₁', w''} : Set X)
    · exact collinear_axis_coplanar hDes hProcl hT hT'' hdj'' hpersp hu₁v₁
        (hu₁'w''_eq.symm ▸ hu₁w) hp₁r₁ hq₁_pr hq₁_m.1 hv₁_not_pr hPQ
    · exact collinear_axis_distinct_planes h3rk hT hT'' hpersp hw''_ow hp₁_m.2
        (hu₁'w''_eq.symm ▸ hr₁_m.2) hq₁_pr hq₁_m.1 hPQ
  have hq₁v₁' : q₁ ≠ v₁' := fun h => hq₁_not (by simp [h])
  have hv₁'w''_eq : line v₁' w'' = line v₁' w' :=
    IsLine.eq_of_mem_two ⟨v₁', w'', hT''.ne_bc, rfl⟩ ⟨v₁', w', hT'.ne_bc, rfl⟩
      (pair_subset_line v₁' w'' (by simp)) hq₁_in
      (pair_subset_line v₁' w' (by simp)) hq₁_m.2 hq₁v₁'.symm
  have hw''_eq_w' : w'' = w' := by
    by_contra hne
    have hEq : line u₁' w' = line v₁' w' :=
      IsLine.eq_of_mem_two ⟨u₁', w', hT'.ne_ac, rfl⟩ ⟨v₁', w', hT'.ne_bc, rfl⟩
        hw''_u₁'w' (pair_subset_line u₁' w' (by simp))
        (hv₁'w''_eq ▸ pair_subset_line v₁' w'' (by simp))
        (pair_subset_line v₁' w' (by simp)) hne
    exact hT'.not_mem_line_ac (hEq ▸ pair_subset_line v₁' w' (by simp))
  have hEq_ow : line o w = line w w' :=
    (line_eq_of_mem (pair_subset_line o w (by simp)) (hw''_eq_w' ▸ hw''_ow) hww').symm
  exact hEq_ow ▸ pair_subset_line o w (by simp)

private lemma collinear_axis_conc_of_inter
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hProcl : IsProclus X) (h3rk : IsKRanked X 3)
    {u v w u' v' w' p q r o : X}
    (hTu : IsTriangle u v w) (hTu' : IsTriangle u' v' w')
    (hdj : DisjointTriangles u v w u' v' w')
    (hUV : line u u' ≠ line v v') (hUW : line u u' ≠ line w w') (hVW : line v v' ≠ line w w')
    (huv : line u v ∩ line u' v' = {p}) (hvw : line v w ∩ line v' w' = {q})
    (huw : line u w ∩ line u' w' = {r})
    (hp_not : p ∉ ({u, u', v, v', w, w'} : Set X))
    (hq_not : q ∉ ({u, u', v, v', w, w'} : Set X))
    (hr_not : r ∉ ({u, u', v, v', w, w'} : Set X))
    (hcol_pqr : rank ({p, q, r} : Set X) ≤ 2)
    (hoUV : o ∈ line u u' ∩ line v v') : o ∈ line w w' := by
  obtain ⟨hoU, hoV⟩ := hoUV
  have hclaim : ∀ {a b a' b' t : X}, a ≠ a' → b ≠ b' → a ≠ b → a' ≠ b' →
      line a a' ≠ line b b' → line a b ∩ line a' b' = {t} → t ≠ b' → a ∉ line b b' := by
    intro a b a' b' t haa' hbb' hab ha'b' hAB ht htb' haB
    have ha'_not_B : a' ∉ line b b' := fun ha'B =>
      hAB (IsLine.eq_of_mem_two ⟨a, a', haa', rfl⟩ ⟨b, b', hbb', rfl⟩
        (pair_subset_line a a' (by simp)) (pair_subset_line a a' (by simp)) haB ha'B haa')
    have hab_eq : line a b = line b b' :=
      line_eq_of_mem haB (pair_subset_line b b' (by simp)) hab
    have ht_m : t ∈ line a b ∧ t ∈ line a' b' := by
      rw [← Set.mem_inter_iff, ht]; exact Set.mem_singleton t
    exact htb' (by
      by_contra hne
      have hEq : line a' b' = line b b' :=
        IsLine.eq_of_mem_two ⟨a', b', ha'b', rfl⟩ ⟨b, b', hbb', rfl⟩
          ht_m.2 (pair_subset_line a' b' (by simp))
          (hab_eq ▸ ht_m.1) (pair_subset_line b b' (by simp)) hne
      exact ha'_not_B (hEq ▸ pair_subset_line a' b' (by simp)))
  have huu' : u ≠ u' := fun h =>
    not_mem_of_inter_eq_empty hdj (by simp : u ∈ ({u, v, w} : Set X)) (h ▸ by simp)
  have hvv' : v ≠ v' := fun h =>
    not_mem_of_inter_eq_empty hdj (by simp : v ∈ ({u, v, w} : Set X)) (h ▸ by simp)
  have hww' : w ≠ w' := fun h =>
    not_mem_of_inter_eq_empty hdj (by simp : w ∈ ({u, v, w} : Set X)) (h ▸ by simp)
  have hu_not_V : u ∉ line v v' := hclaim huu' hvv' hTu.ne_ab hTu'.ne_ab hUV huv
    (fun h => hp_not (by simp [h]))
  have hu'_not_V : u' ∉ line v v' := by
    rw [line_comm]
    exact hclaim huu'.symm hvv'.symm hTu'.ne_ab hTu.ne_ab
      (by rw [line_comm u' u, line_comm v' v]; exact hUV) (Set.inter_comm _ _ ▸ huv)
      (fun h => hp_not (by simp [h]))
  have hv_not_U : v ∉ line u u' := hclaim hvv' huu' hTu.ne_ab.symm hTu'.ne_ab.symm hUV.symm
    (by rw [line_comm v u, line_comm v' u']; exact huv) (fun h => hp_not (by simp [h]))
  have hv'_not_U : v' ∉ line u u' := by
    rw [line_comm]
    exact hclaim hvv'.symm huu'.symm hTu'.ne_ab.symm hTu.ne_ab.symm
      (by rw [line_comm v' v, line_comm u' u]; exact hUV.symm)
      (by rw [line_comm v' u', line_comm v u, Set.inter_comm]; exact huv)
      (fun h => hp_not (by simp [h]))
  have hw_not_U : w ∉ line u u' := hclaim hww' huu' hTu.ne_ac.symm hTu'.ne_ac.symm hUW.symm
    (by rw [line_comm w u, line_comm w' u']; exact huw) (fun h => hr_not (by simp [h]))
  have hw'_not_U : w' ∉ line u u' := by
    rw [line_comm]
    exact hclaim hww'.symm huu'.symm hTu'.ne_ac.symm hTu.ne_ac.symm
      (by rw [line_comm w' w, line_comm u' u]; exact hUW.symm)
      (by rw [line_comm w' u', line_comm w u, Set.inter_comm]; exact huw)
      (fun h => hr_not (by simp [h]))
  have hw_not_V : w ∉ line v v' := hclaim hww' hvv' hTu.ne_bc.symm hTu'.ne_bc.symm hVW.symm
    (by rw [line_comm w v, line_comm w' v']; exact hvw) (fun h => hq_not (by simp [h]))
  have hw'_not_V : w' ∉ line v v' := by
    rw [line_comm]
    exact hclaim hww'.symm hvv'.symm hTu'.ne_bc.symm hTu.ne_bc.symm
      (by rw [line_comm w' w, line_comm v' v]; exact hVW.symm)
      (by rw [line_comm w' v', line_comm w v, Set.inter_comm]; exact hvw)
      (fun h => hq_not (by simp [h]))
  have hu'_not_W : u' ∉ line w w' := by
    rw [line_comm]
    exact hclaim huu'.symm hww'.symm hTu'.ne_ac hTu.ne_ac
      (by rw [line_comm u' u, line_comm w' w]; exact hUW) (Set.inter_comm _ _ ▸ huw)
      (fun h => hr_not (by simp [h]))
  have hv'_not_W : v' ∉ line w w' := by
    rw [line_comm]
    exact hclaim hvv'.symm hww'.symm hTu'.ne_bc hTu.ne_bc
      (by rw [line_comm v' v, line_comm w' w]; exact hVW) (Set.inter_comm _ _ ▸ hvw)
      (fun h => hq_not (by simp [h]))
  have how : o ≠ w := fun h => hw_not_U (h ▸ hoU)
  have hmeet : (line o w ∩ line u' w').Nonempty ∨ (line o w ∩ line v' w').Nonempty := by
    by_contra hboth
    push Not at hboth
    have hcop1 : rank (line o w ∪ line u' w') ≤ 3 := by
      have hne : line u w ≠ line u' w' := fun h => by
        have h1 : u = r := Set.mem_singleton_iff.mp
          (huw ▸ ⟨pair_subset_line u w (by simp), h ▸ pair_subset_line u w (by simp)⟩)
        exact hr_not (by simp [h1])
      have hconc := Concurrent.of_inter_nonempty_ne ⟨u, w, hTu.ne_ac, rfl⟩
        ⟨u', w', hTu'.ne_ac, rfl⟩ hne (huw ▸ Set.singleton_nonempty r)
      have hsub : line o w ∪ line u' w' ⊆ flatHull (line u w ∪ line u' w') := Set.union_subset
        (isFlat_flatHull _ o
          (isFlat_flatHull _ u (subset_flatHull _ (Or.inl (pair_subset_line u w (by simp))))
            u' (subset_flatHull _ (Or.inr (pair_subset_line u' w' (by simp)))) hoU)
          w (subset_flatHull _ (Or.inl (pair_subset_line u w (by simp)))))
        (Set.subset_union_right.trans (subset_flatHull _))
      exact (rank_mono hsub).trans hconc.isPlane_flatHull_union.2.le
    have hcop2 : rank (line o w ∪ line v' w') ≤ 3 := by
      have hne : line v w ≠ line v' w' := fun h => by
        have h1 : v = q := Set.mem_singleton_iff.mp
          (hvw ▸ ⟨pair_subset_line v w (by simp), h ▸ pair_subset_line v w (by simp)⟩)
        exact hq_not (by simp [h1])
      have hconc := Concurrent.of_inter_nonempty_ne ⟨v, w, hTu.ne_bc, rfl⟩
        ⟨v', w', hTu'.ne_bc, rfl⟩ hne (hvw ▸ Set.singleton_nonempty q)
      have hsub : line o w ∪ line v' w' ⊆ flatHull (line v w ∪ line v' w') := Set.union_subset
        (isFlat_flatHull _ o
          (isFlat_flatHull _ v (subset_flatHull _ (Or.inl (pair_subset_line v w (by simp))))
            v' (subset_flatHull _ (Or.inr (pair_subset_line v' w' (by simp)))) hoV)
          w (subset_flatHull _ (Or.inl (pair_subset_line v w (by simp)))))
        (Set.subset_union_right.trans (subset_flatHull _))
      exact (rank_mono hsub).trans hconc.isPlane_flatHull_union.2.le
    have hpar1 : IsParallel (line u' w') (line o w) :=
      ((isParallel_lines_iff h3rk ⟨o, w, how, rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩).mpr
        ⟨hcop1, Or.inr hboth.1⟩).symm
    have hpar2 : IsParallel (line o w) (line v' w') :=
      (isParallel_lines_iff h3rk ⟨o, w, how, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩).mpr
        ⟨hcop2, Or.inr hboth.2⟩
    have hpar3 : IsParallel (line u' w') (line v' w') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨o, w, how, rfl⟩ ⟨v', w', hTu'.ne_bc, rfl⟩ hpar1 hpar2
    have hEq : line u' w' = line v' w' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line u' w') (isFlat_line v' w')
        ⟨w', pair_subset_line u' w' (by simp), pair_subset_line v' w' (by simp)⟩).mp hpar3
    exact hTu'.not_mem_line_ac (hEq ▸ pair_subset_line v' w' (by simp))
  rcases hmeet with hm1 | hm2
  · exact collinear_axis_step hDes hProcl h3rk hTu hTu' hdj huu' hvv' hww' hUV huv hvw huw
      hp_not hq_not hcol_pqr hoU hoV hu_not_V hu'_not_V hv_not_U hv'_not_U
      hw_not_U hw'_not_U hw_not_V hu'_not_W hm1
  · have hTu_sw : IsTriangle v u w := by
      unfold IsTriangle at hTu ⊢
      have h : ({v, u, w} : Set X) = {u, v, w} := by ext t; simp; tauto
      rwa [h]
    have hTu'_sw : IsTriangle v' u' w' := by
      unfold IsTriangle at hTu' ⊢
      have h : ({v', u', w'} : Set X) = {u', v', w'} := by ext t; simp; tauto
      rwa [h]
    have hdj_sw : DisjointTriangles v u w v' u' w' := by
      unfold DisjointTriangles at hdj ⊢
      have h1 : ({v, u, w} : Set X) = {u, v, w} := by ext t; simp; tauto
      have h2 : ({v', u', w'} : Set X) = {u', v', w'} := by ext t; simp; tauto
      rwa [h1, h2]
    have hset6 : ({v, v', u, u', w, w'} : Set X) = {u, u', v, v', w, w'} := by
      ext t; simp; tauto
    have hset3 : ({p, r, q} : Set X) = {p, q, r} := by ext t; simp; tauto
    exact collinear_axis_step hDes hProcl h3rk hTu_sw hTu'_sw hdj_sw hvv' huu' hww' hUV.symm
      (by rw [line_comm v u, line_comm v' u']; exact huv) huw hvw
      (hset6.symm ▸ hp_not) (hset6.symm ▸ hr_not) (hset3.symm ▸ hcol_pqr) hoV hoU
      hv_not_U hv'_not_U hu_not_V hu'_not_V hw_not_V hw'_not_V hw_not_U hv'_not_W hm2

/-- **Theorem 10.7.7.** Let `a b c` and `a' b' c'` be two disjoint triangles in a Desarguesian
proaffine regular liner `X` such that `line a a'`, `line b b'`, `line c c'` are distinct, and
`line a b ∩ line a' b' = {x}`, `line b c ∩ line b' c' = {y}`, `line a c ∩ line a' c' = {z}`
with `x, y, z ∉ {a, a', b, b', c, c'}`. If `x, y, z` are collinear (`rank {x, y, z} ≤ 2`),
then `a b c` and `a' b' c'` are paraperspective. -/
theorem areParaperspective_of_collinear_axis
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {a b c a' b' c' x y z : X}
    (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c')
    (hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c')
    (hab : line a b ∩ line a' b' = {x})
    (hbc : line b c ∩ line b' c' = {y})
    (hac : line a c ∩ line a' c' = {z})
    (hx_not : x ∉ ({a, a', b, b', c, c'} : Set X))
    (hy_not : y ∉ ({a, a', b, b', c, c'} : Set X))
    (hz_not : z ∉ ({a, a', b, b', c, c'} : Set X))
    (hcol : rank ({x, y, z} : Set X) ≤ 2) :
    AreParaperspective a b c a' b' c' := by
  have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  let A := line a a'
  let B := line b b'
  let C := line c c'
  have hA : IsLine A := ⟨a, a', haa', rfl⟩
  have hB : IsLine B := ⟨b, b', hbb', rfl⟩
  have hC : IsLine C := ⟨c, c', hcc', rfl⟩
  have hcop : ∀ {u v u' v' p : X}, u ≠ u' → v ≠ v' → u ≠ v → u' ≠ v' →
      line u v ∩ line u' v' = {p} → rank (line u u' ∪ line v v') ≤ 3 := by
    intro u v u' v' p huu' hvv' huv hu'v' hp
    have hne : line u v ≠ line u' v' := fun h => by
      have h1 : u = p := Set.mem_singleton_iff.mp
        (hp ▸ ⟨pair_subset_line u v (by simp), h ▸ pair_subset_line u v (by simp)⟩)
      have h2 : v = p := Set.mem_singleton_iff.mp
        (hp ▸ ⟨pair_subset_line u v (by simp), h ▸ pair_subset_line u v (by simp)⟩)
      exact huv (h1.trans h2.symm)
    have hconc : Concurrent (line u v) (line u' v') :=
      Concurrent.of_inter_nonempty_ne ⟨u, v, huv, rfl⟩ ⟨u', v', hu'v', rfl⟩ hne
        (hp ▸ Set.singleton_nonempty p)
    have hsub : line u u' ∪ line v v' ⊆ flatHull (line u v ∪ line u' v') := Set.union_subset
      (isFlat_flatHull _ u (subset_flatHull _ (Or.inl (pair_subset_line u v (by simp))))
        u' (subset_flatHull _ (Or.inr (pair_subset_line u' v' (by simp)))))
      (isFlat_flatHull _ v (subset_flatHull _ (Or.inl (pair_subset_line u v (by simp))))
        v' (subset_flatHull _ (Or.inr (pair_subset_line u' v' (by simp)))))
    exact (rank_mono hsub).trans hconc.isPlane_flatHull_union.2.le
  have hcop_AB : rank (A ∪ B) ≤ 3 := hcop haa' hbb' hT1.ne_ab hT2.ne_ab hab
  have hcop_BC : rank (B ∪ C) ≤ 3 := hcop hbb' hcc' hT1.ne_bc hT2.ne_bc hbc
  have hcop_AC : rank (A ∪ C) ≤ 3 := hcop haa' hcc' hT1.ne_ac hT2.ne_ac hac
  rw [areParaperspective_iff_of_disjoint hT1 hT2 hdisj]
  refine ⟨hAB, hAC, hBC, ?_⟩
  by_cases hO : ((A ∩ B) ∪ (B ∩ C) ∪ (A ∩ C)).Nonempty
  · right
    have hex_o : ∃ o : X, o ∈ A ∧ o ∈ B ∧ o ∈ C := by
      rcases hO with ⟨o, (hoAB | hoBC) | hoAC⟩
      · exact ⟨o, hoAB.1, hoAB.2,
          collinear_axis_conc_of_inter hDes hPA hReg hProcl h3rk
            hT1 hT2 hdisj hAB hAC hBC hab hbc hac hx_not hy_not hz_not hcol hoAB⟩
      · have hT1' : IsTriangle b c a := by
          unfold IsTriangle at hT1 ⊢
          have h : ({b, c, a} : Set X) = {a, b, c} := by ext t; simp; tauto
          rwa [h]
        have hT2' : IsTriangle b' c' a' := by
          unfold IsTriangle at hT2 ⊢
          have h : ({b', c', a'} : Set X) = {a', b', c'} := by ext t; simp; tauto
          rwa [h]
        have hdj' : DisjointTriangles b c a b' c' a' := by
          unfold DisjointTriangles at hdisj ⊢
          have h1 : ({b, c, a} : Set X) = {a, b, c} := by ext t; simp; tauto
          have h2 : ({b', c', a'} : Set X) = {a', b', c'} := by ext t; simp; tauto
          rwa [h1, h2]
        have hset6 : ({b, b', c, c', a, a'} : Set X) = {a, a', b, b', c, c'} := by
          ext t; simp; tauto
        have hset3 : ({y, z, x} : Set X) = {x, y, z} := by ext t; simp; tauto
        exact ⟨o, collinear_axis_conc_of_inter hDes hPA hReg hProcl h3rk
          hT1' hT2' hdj' hBC hAB.symm hAC.symm hbc
          (by rw [line_comm c a, line_comm c' a']; exact hac)
          (by rw [line_comm b a, line_comm b' a']; exact hab)
          (hset6.symm ▸ hy_not) (hset6.symm ▸ hz_not) (hset6.symm ▸ hx_not)
          (hset3.symm ▸ hcol) hoBC, hoBC.1, hoBC.2⟩
      · have hT1' : IsTriangle a c b := by
          unfold IsTriangle at hT1 ⊢
          have h : ({a, c, b} : Set X) = {a, b, c} := by ext t; simp; tauto
          rwa [h]
        have hT2' : IsTriangle a' c' b' := by
          unfold IsTriangle at hT2 ⊢
          have h : ({a', c', b'} : Set X) = {a', b', c'} := by ext t; simp; tauto
          rwa [h]
        have hdj' : DisjointTriangles a c b a' c' b' := by
          unfold DisjointTriangles at hdisj ⊢
          have h1 : ({a, c, b} : Set X) = {a, b, c} := by ext t; simp; tauto
          have h2 : ({a', c', b'} : Set X) = {a', b', c'} := by ext t; simp; tauto
          rwa [h1, h2]
        have hset6 : ({a, a', c, c', b, b'} : Set X) = {a, a', b, b', c, c'} := by
          ext t; simp; tauto
        have hset3 : ({z, y, x} : Set X) = {x, y, z} := by ext t; simp; tauto
        exact ⟨o, hoAC.1, collinear_axis_conc_of_inter hDes hPA hReg hProcl h3rk
          hT1' hT2' hdj' hAC hAB hBC.symm hac
          (by rw [line_comm c b, line_comm c' b']; exact hbc) hab
          (hset6.symm ▸ hz_not) (hset6.symm ▸ hy_not) (hset6.symm ▸ hx_not)
          (hset3.symm ▸ hcol) hoAC, hoAC.2⟩
    obtain ⟨o, hoA, hoB, hoC⟩ := hex_o
    refine ⟨?_, o, ?_, ?_⟩
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro t ht; by_contra hto
      exact hAB (IsLine.eq_of_mem_two hA hB (ht A (by simp [A])) hoA (ht B (by simp [B])) hoB hto)
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hO
    have hAB_emp : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
      Set.notMem_empty t (hO ▸ Or.inl (Or.inl ht))
    have hBC_emp : B ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
      Set.notMem_empty t (hO ▸ Or.inl (Or.inr ht))
    have hAC_emp : A ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht =>
      Set.notMem_empty t (hO ▸ Or.inr ht)
    have hpar_AB : IsParallel A B := (isParallel_lines_iff h3rk hA hB).mpr ⟨hcop_AB, Or.inr hAB_emp⟩
    have hpar_BC : IsParallel B C := (isParallel_lines_iff h3rk hB hC).mpr ⟨hcop_BC, Or.inr hBC_emp⟩
    have hpar_AC : IsParallel A C := (isParallel_lines_iff h3rk hA hC).mpr ⟨hcop_AC, Or.inr hAC_emp⟩
    refine ⟨?_, ?_⟩
    · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL hM
      rcases hL with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl
      all_goals first
        | exact isParallel_refl _
        | exact hpar_AB | exact hpar_AB.symm
        | exact hpar_BC | exact hpar_BC.symm
        | exact hpar_AC | exact hpar_AC.symm

end Liner
