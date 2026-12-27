import LeanGeom.Liner.Pappian.Basic
import LeanGeom.Liner.Desargues.Basic
import LeanGeom.Liner.Desargues.AffineDesargues

/-!
# Hessenberg's Theorem (Chapter 21, §21.2)

This file formalizes Section 21.2 of *Liner Geometry*:
* `isDesarguesian_of_isAffine_hasAffinePappus` (Thm 21.2.1, Hessenberg 1905)
-/

universe u

namespace Liner

open Cardinal

section Section21_2

variable {X : Type u} [Liner X]

/-- Core asymmetric case of Hessenberg's theorem (Thm 21.2.1)
assuming `¬ IsParallel B (line a' c')`. -/
private lemma hessenberg_core (hPlay : IsPlayfair X) (hReg : IsRegular X)
    (hAP : HasAffinePappus X) {P A B C : Set X} (hP : IsPlane P)
    (hconc : AreConcurrent ({A, B, C} : Set (Set X)))
    (hAP_sub : A ⊆ P) (hBP_sub : B ⊆ P) (hCP_sub : C ⊆ P)
    {a a' b b' c c' : X}
    (ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C))
    (hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C))
    (hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B))
    (hT : IsTriangle a b c) (hT' : IsTriangle a' b' c')
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c'))
    (hbb' : b ≠ b') (haa' : a ≠ a')
    (hnotpar : ¬ IsParallel B (line a' c')) :
    IsParallel (line a c) (line a' c') := by
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  have hPappus := (hasAffinePappus_iff_parallel_of_isPlayfair hPlay).mp hAP
  have hA : IsLine A := hconc.1 A (by simp)
  have hB : IsLine B := hconc.1 B (by simp)
  have hC : IsLine C := hconc.1 C (by simp)
  obtain ⟨o, ho_all, ho_uniq⟩ := hconc.2
  have hoA : o ∈ A := ho_all A (by simp)
  have hoB : o ∈ B := ho_all B (by simp)
  have hoC : o ∈ C := ho_all C (by simp)
  have hoa : o ≠ a := fun h => ha.2 (Or.inl (h ▸ hoB))
  have hoa' : o ≠ a' := fun h => ha'.2 (Or.inl (h ▸ hoB))
  have hob : o ≠ b := fun h => hb.2 (Or.inl (h ▸ hoA))
  have hob' : o ≠ b' := fun h => hb'.2 (Or.inl (h ▸ hoA))
  have hoc : o ≠ c := fun h => hc.2 (Or.inl (h ▸ hoA))
  have hoc' : o ≠ c' := fun h => hc'.2 (Or.inl (h ▸ hoA))
  have hA_eq_oa : A = line o a := (hA.line_eq hoA ha.1 hoa).symm
  have hA_eq_oa' : A = line o a' := (hA.line_eq hoA ha'.1 hoa').symm
  have hB_eq_ob : B = line o b := (hB.line_eq hoB hb.1 hob).symm
  have hB_eq_ob' : B = line o b' := (hB.line_eq hoB hb'.1 hob').symm
  have hC_eq_oc : C = line o c := (hC.line_eq hoC hc.1 hoc).symm
  have hC_eq_oc' : C = line o c' := (hC.line_eq hoC hc'.1 hoc').symm
  have hAB : A ≠ B := fun h => ha.2 (Or.inl (h ▸ ha.1))
  have hAC : A ≠ C := fun h => ha.2 (Or.inr (h ▸ ha.1))
  have hBC : B ≠ C := fun h => hb.2 (Or.inr (h ▸ hb.1))
  have hLab : IsLine (line a b) := ⟨a, b, hT.ne_ab, rfl⟩
  have hLa'b' : IsLine (line a' b') := ⟨a', b', hT'.ne_ab, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hT.ne_bc, rfl⟩
  have hLb'c' : IsLine (line b' c') := ⟨b', c', hT'.ne_bc, rfl⟩
  have hLac : IsLine (line a c) := ⟨a, c, hT.ne_ac, rfl⟩
  have hLa'c' : IsLine (line a' c') := ⟨a', c', hT'.ne_ac, rfl⟩
  have haP : a ∈ P := hAP_sub ha.1
  have ha'P : a' ∈ P := hAP_sub ha'.1
  have hbP : b ∈ P := hBP_sub hb.1
  have hb'P : b' ∈ P := hBP_sub hb'.1
  have hcP : c ∈ P := hCP_sub hc.1
  have hc'P : c' ∈ P := hCP_sub hc'.1
  have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
  -- Unique line ℓa through a parallel to B
  have ha_not_B : a ∉ B := fun h => ha.2 (Or.inl h)
  obtain ⟨ℓa, ⟨hℓa_line, ha_ℓa, hℓa_par⟩, _⟩ :=
    existsUnique_parallel_line_of_isPlayfair hPlay hB ha_not_B
  have hℓa_disj_B : ℓa ∩ B = ∅ := by
    by_contra hne
    have heq : ℓa = B :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hℓa_line) (isFlat_of_isLine hB)
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hℓa_par
    exact ha_not_B (heq ▸ ha_ℓa)
  have hℓaP : ℓa ⊆ P :=
    Set.Subset.trans (hℓa_par.1 a ha_ℓa) (flatHull_minimal hP.1 (Set.insert_subset haP hBP_sub))
  -- ℓa and line a' c' intersect at some point x
  have hℓa_notpar_a'c' : ¬ IsParallel ℓa (line a' c') := fun h =>
    hnotpar (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hB hℓa_line hLa'c'
      hℓa_par.symm h)
  have hx_nonempty : (ℓa ∩ line a' c').Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    apply hℓa_notpar_a'c'
    rw [isParallel_lines_iff h3rk hℓa_line hLa'c']
    refine ⟨?_, Or.inr hempty⟩
    rw [← hP.2]
    exact rank_mono (Set.union_subset hℓaP (hsubP ha'P hc'P))
  obtain ⟨x, hx_ℓa, hx_a'c'⟩ := hx_nonempty
  have hxP : x ∈ P := hℓaP hx_ℓa
  -- Claim 21.2.2: x ≠ a and x ∉ line a' b'
  have hxa : x ≠ a := by
    intro h
    subst h
    have hA_a'c' : A = line a' c' := by
      rw [← hA.line_eq ha.1 ha'.1 haa']
      exact line_eq_of_mem hx_a'c' (refl_left a' c') haa'
    exact hc'.2 (Or.inl (hA_a'c' ▸ refl_right a' c'))
  have hx_not_a'b' : x ∉ line a' b' := by
    intro h
    have hxa' : x = a' := by
      by_contra hne
      have heq : line a' b' = line a' c' := by
        rw [← line_eq_of_mem (refl_left a' b') h (Ne.symm hne),
          line_eq_of_mem (refl_left a' c') hx_a'c' (Ne.symm hne)]
      exact hT'.not_mem_line_ab (heq ▸ refl_right a' c')
    have hℓa_A : ℓa = A := by
      rw [← hℓa_line.line_eq ha_ℓa (hxa' ▸ hx_ℓa) haa', hA.line_eq ha.1 ha'.1 haa']
    have hAB_eq : A = B :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA) (isFlat_of_isLine hB)
        ⟨o, hoA, hoB⟩).mp (hℓa_A ▸ hℓa_par)
    exact hAB hAB_eq
  have hℓa_eq_ax : ℓa = line a x := (hℓa_line.line_eq ha_ℓa hx_ℓa hxa.symm).symm
  have hxa' : x ≠ a' := fun h => hx_not_a'b' (h ▸ refl_left a' b')
  have hxb' : x ≠ b' := fun h => hx_not_a'b' (h ▸ refl_right a' b')
  have hLa'x : line a' x = line a' c' :=
    line_eq_of_mem (refl_left a' c') hx_a'c' hxa'.symm
  -- Unique common point y ∈ ℓa ∩ C, with y ≠ o
  have hCB : ∃! u, u ∈ C ∩ B := by
    refine ⟨o, ⟨hoC, hoB⟩, ?_⟩
    rintro u ⟨huC, huB⟩
    by_contra huo
    exact hBC ((hB.eq_of_mem_two hC huB hoB huC hoC huo))
  obtain ⟨y, ⟨hy_C, hy_ℓa⟩, hy_uniq⟩ :=
    proclus_postulate hProcl hP hB hℓa_line hC hBP_sub hℓaP hCP_sub
      (Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact hℓa_disj_B)) hCB
  have hyo : y ≠ o := fun h => not_mem_of_inter_eq_empty hℓa_disj_B (h ▸ hy_ℓa) hoB
  have hya : y ≠ a := fun h => ha.2 (Or.inr (h ▸ hy_C))
  have hC_eq_oy : C = line o y := (hC.line_eq hoC hy_C hyo.symm).symm
  have hℓa_eq_ay : ℓa = line a y := (hℓa_line.line_eq ha_ℓa hy_ℓa hya.symm).symm
  -- Unique common point z ∈ line x b' ∩ line a b
  have hab_disj : line a b ∩ line a' b' = ∅ := by
    have hne : line a b ≠ line a' b' := by
      intro h
      have hb'_in : b' ∈ line a b := h ▸ refl_right a' b'
      have hB_ab : B = line a b := by
        rw [← hB.line_eq hb.1 hb'.1 hbb']
        exact line_eq_of_mem (refl_right a b) hb'_in hbb'
      exact ha.2 (Or.inl (hB_ab ▸ refl_left a b))
    exact ((isParallel_lines_iff h3rk hLab hLa'b').mp hab).2.resolve_left hne
  have hLxb' : IsLine (line x b') := ⟨x, b', hxb', rfl⟩
  have hxb'_a'b' : ∃! u, u ∈ line x b' ∩ line a' b' := by
    refine ⟨b', ⟨refl_right x b', refl_right a' b'⟩, ?_⟩
    rintro u ⟨hu1, hu2⟩
    by_contra hub'
    have heq : line x b' = line a' b' := by
      rw [← line_eq_of_mem hu1 (refl_right x b') hub',
        line_eq_of_mem hu2 (refl_right a' b') hub']
    exact hx_not_a'b' (heq ▸ refl_left x b')
  obtain ⟨z, ⟨hz_xb', hz_ab⟩, _⟩ :=
    proclus_postulate hProcl hP hLa'b' hLab hLxb' (hsubP ha'P hb'P) (hsubP haP hbP)
      (hsubP hxP hb'P)
      (Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact hab_disj)) hxb'_a'b'
  -- Claim 21.2.3: x, b', z ∉ A
  have hx_not_A : x ∉ A := by
    intro hxA
    have h1 : x = a := by
      by_contra hne
      have hℓa_A : ℓa = A := by
        rw [← hℓa_line.line_eq ha_ℓa hx_ℓa (Ne.symm hne), hA.line_eq ha.1 hxA (Ne.symm hne)]
      exact hAB ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA) (isFlat_of_isLine hB)
        ⟨o, hoA, hoB⟩).mp (hℓa_A ▸ hℓa_par))
    exact hxa h1
  have hb'_not_A : b' ∉ A := fun h => hb'.2 (Or.inl h)
  have hz_not_A : z ∉ A := by
    intro hzA
    have hza : z = a := by
      by_contra hne
      have hA_ab : A = line a b := by
        rw [← hA.line_eq ha.1 hzA (Ne.symm hne)]
        exact line_eq_of_mem (refl_left a b) hz_ab (Ne.symm hne)
      exact hb.2 (Or.inl (hA_ab ▸ refl_right a b))
    have hb'_ℓa : b' ∈ ℓa := by
      rw [hℓa_eq_ax]
      have h1 : line a x = line x b' := by
        rw [line_comm a x]
        exact line_eq_of_mem (refl_left x b') (hza ▸ hz_xb') hxa
      exact h1 ▸ refl_right x b'
    exact not_mem_of_inter_eq_empty hℓa_disj_B hb'_ℓa hb'.1
  -- Claim 21.2.4: o, a, a' ∉ line x b'
  have ho_not_xb' : o ∉ line x b' := by
    intro ho_xb'
    have hB_xb' : B = line x b' := by
      rw [hB_eq_ob']
      exact line_eq_of_mem ho_xb' (refl_right x b') hob'
    exact not_mem_of_inter_eq_empty hℓa_disj_B hx_ℓa (hB_xb' ▸ refl_left x b')
  have ha_not_xb' : a ∉ line x b' := by
    intro ha_xb'
    have hb'_ℓa : b' ∈ ℓa := by
      rw [hℓa_eq_ax, line_comm a x]
      have h1 : line x a = line x b' := line_eq_of_mem (refl_left x b') ha_xb' hxa
      exact h1 ▸ refl_right x b'
    exact not_mem_of_inter_eq_empty hℓa_disj_B hb'_ℓa hb'.1
  have ha'_not_xb' : a' ∉ line x b' := by
    intro ha'_xb'
    have h1 : line x b' = line a' b' :=
      (line_eq_of_mem ha'_xb' (refl_right x b') hT'.ne_ab).symm
    exact not_mem_of_inter_eq_empty hab_disj hz_ab (h1 ▸ hz_xb')
  have hza : z ≠ a := fun h => hz_not_A (h ▸ ha.1)
  -- Apply Corollary 21.1.9 to A (o, a, a') and line x b' (x, b', z) -> line o z ∥ line a' c'
  have hoz_par_a'c' : IsParallel (line o z) (line a' c') := by
    have h1 : IsParallel (line o z) (line x a') := by
      apply hPappus A (line x b') hA hLxb' o a a' x b' z
        ⟨hoA, ho_not_xb'⟩ ⟨ha.1, ha_not_xb'⟩ ⟨ha'.1, ha'_not_xb'⟩
        ⟨refl_left x b', hx_not_A⟩ ⟨refl_right x b', hb'_not_A⟩ ⟨hz_xb', hz_not_A⟩
      · rw [← hB_eq_ob', line_comm x a, ← hℓa_eq_ax]
        exact hℓa_par.symm
      · rw [line_eq_of_mem (refl_left a b) hz_ab hza.symm, line_comm b' a']
        exact hab
    rw [line_comm x a', hLa'x] at h1
    exact h1
  have hoz_ne : o ≠ z := fun h => ho_not_xb' (h ▸ hz_xb')
  have hLoz : IsLine (line o z) := ⟨o, z, hoz_ne, rfl⟩
  -- Claim 21.2.5: z ∉ B and z ∉ C (already have z ∉ A)
  have hz_not_B : z ∉ B := by
    intro hzB
    have hB_oz : B = line o z := (hB.line_eq hoB hzB hoz_ne).symm
    exact hnotpar (hB_oz ▸ hoz_par_a'c')
  have hz_not_C : z ∉ C := by
    intro hzC
    have hC_oz : C = line o z := (hC.line_eq hoC hzC hoz_ne).symm
    have hC_a'c' : C = line a' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hC) (isFlat_line a' c')
        ⟨c', hc'.1, refl_right a' c'⟩).mp (hC_oz ▸ hoz_par_a'c')
    exact ha'.2 (Or.inr (hC_a'c' ▸ refl_left a' c'))
  -- Claim 21.2.6: o, y, c ∉ line a b
  have ho_not_ab : o ∉ line a b := by
    intro h
    have hB_ab : B = line a b := by
      rw [hB_eq_ob]
      exact line_eq_of_mem h (refl_right a b) hob
    exact ha.2 (Or.inl (hB_ab ▸ refl_left a b))
  have hc_not_ab : c ∉ line a b := hT.not_mem_line_ab
  have hy_not_ab : y ∉ line a b := by
    intro hy_ab
    have hℓa_ab : ℓa = line a b := by
      rw [hℓa_eq_ay]
      exact line_eq_of_mem (refl_left a b) hy_ab hya.symm
    exact not_mem_of_inter_eq_empty hℓa_disj_B (hℓa_ab ▸ refl_right a b) hb.1
  -- Case split on x ∈ C
  by_cases hxC : x ∈ C
  · -- Case 2: x ∈ C
    have hxc' : x = c' := by
      by_contra hne
      have hC_a'c' : C = line a' c' := by
        rw [← hC.line_eq hxC hc'.1 hne]
        exact line_eq_of_mem hx_a'c' (refl_right a' c') hne
      exact ha'.2 (Or.inr (hC_a'c' ▸ refl_left a' c'))
    have hzc' : z ≠ c' := fun h => hz_not_C (h ▸ hc'.1)
    have hline_zc' : line c' z = line b' c' := by
      rw [line_comm b' c', ← hxc']
      exact line_eq_of_mem (refl_left x b') hz_xb' (by rw [hxc']; exact hzc'.symm)
    have hℓa_ac' : ℓa = line a c' := by rw [hℓa_eq_ax, hxc']
    -- Claim 21.2.10: c' ∉ line a b
    have hc'_not_ab : c' ∉ line a b := by
      intro hc'_ab
      have hab_eq : line a b = line c' z :=
        (line_eq_of_mem hc'_ab hz_ab hzc'.symm).symm
      have hpar_ab_bc : IsParallel (line a b) (line b c) := by
        rw [hab_eq, hline_zc']
        exact hbc.symm
      have heq : line a b = line b c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line b c)
          ⟨b, refl_right a b, refl_left b c⟩).mp hpar_ab_bc
      exact hc_not_ab (heq ▸ refl_right b c)
    -- Apply Corollary 21.1.9 to line a b (a, b, z) and C (o, c', c)
    have hac_par_oz : IsParallel (line a c) (line o z) := by
      apply hPappus (line a b) C hLab hC a b z o c' c
        ⟨refl_left a b, fun h => ha.2 (Or.inr h)⟩
        ⟨refl_right a b, fun h => hb.2 (Or.inr h)⟩
        ⟨hz_ab, hz_not_C⟩
        ⟨hoC, ho_not_ab⟩ ⟨hc'.1, hc'_not_ab⟩ ⟨hc.1, hc_not_ab⟩
      · rw [← hℓa_ac', ← hB_eq_ob]
        exact hℓa_par
      · rw [hline_zc']
        exact hbc
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLac hLoz hLa'c'
      hac_par_oz hoz_par_a'c'
  · -- Case 1: x ∉ C
    -- Claim 21.2.7: x, b', z ∉ C (already have hxC, hb'.2, hz_not_C)
    -- Claim 21.2.8: o, y, c' ∉ line x b'
    have hxy : x ≠ y := fun h => hxC (h ▸ hy_C)
    have hy_not_xb' : y ∉ line x b' := by
      intro hy_xb'
      have hb'_ℓa : b' ∈ ℓa := by
        rw [← hℓa_line.line_eq hx_ℓa hy_ℓa hxy]
        have h1 : line x y = line x b' := line_eq_of_mem (refl_left x b') hy_xb' hxy
        exact h1 ▸ refl_right x b'
      exact not_mem_of_inter_eq_empty hℓa_disj_B hb'_ℓa hb'.1
    have hc'_not_xb' : c' ∉ line x b' := by
      intro hc'_xb'
      have hxc' : x ≠ c' := fun h => hxC (h ▸ hc'.1)
      have hb'_a'c' : b' ∈ line a' c' := by
        have h1 : line x c' = line a' c' :=
          line_eq_of_mem hx_a'c' (refl_right a' c') hxc'
        have h2 : line x c' = line x b' :=
          line_eq_of_mem (refl_left x b') hc'_xb' hxc'
        rw [← h1, h2]
        exact refl_right x b'
      exact hT'.not_mem_line_ac hb'_a'c'
    -- Apply Corollary 21.1.9 to C (c', o, y) and line x b' (z, x, b') -> line c' b' ∥ line z y
    have hzy_par_b'c' : IsParallel (line z y) (line b' c') := by
      have h1 : IsParallel (line c' b') (line z y) := by
        apply hPappus C (line x b') hC hLxb' c' o y z x b'
          ⟨hc'.1, hc'_not_xb'⟩ ⟨hoC, ho_not_xb'⟩ ⟨hy_C, hy_not_xb'⟩
          ⟨hz_xb', hz_not_C⟩ ⟨refl_left x b', hxC⟩ ⟨refl_right x b', fun h => hb'.2 (Or.inr h)⟩
        · have hxc' : c' ≠ x := fun h => hxC (h ▸ hc'.1)
          rw [line_eq_of_mem (refl_right a' c') hx_a'c' hxc', line_comm z o]
          exact hoz_par_a'c'.symm
        · rw [← hB_eq_ob', hℓa_line.line_eq hx_ℓa hy_ℓa hxy]
          exact hℓa_par.symm
      rw [line_comm c' b'] at h1
      exact h1.symm
    have hzy_ne : z ≠ y := fun h => hz_not_C (h ▸ hy_C)
    have hLzy : IsLine (line z y) := ⟨z, y, hzy_ne, rfl⟩
    have hzy_par_bc : IsParallel (line z y) (line b c) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLzy hLb'c' hLbc
        hzy_par_b'c' hbc.symm
    -- Apply Corollary 21.1.9 to C (o, y, c) and line a b (a, b, z) -> line o z ∥ line a c
    have hoz_par_ac : IsParallel (line o z) (line a c) := by
      apply hPappus C (line a b) hC hLab o y c a b z
        ⟨hoC, ho_not_ab⟩ ⟨hy_C, hy_not_ab⟩ ⟨hc.1, hc_not_ab⟩
        ⟨refl_left a b, fun h => ha.2 (Or.inr h)⟩
        ⟨refl_right a b, fun h => hb.2 (Or.inr h)⟩
        ⟨hz_ab, hz_not_C⟩
      · rw [← hB_eq_ob, ← hℓa_eq_ay]
        exact hℓa_par.symm
      · rw [line_comm y z]
        exact hzy_par_bc
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLac hLoz hLa'c'
      hoz_par_ac.symm hoz_par_a'c'

/-- **Theorem 21.2.1 (Hessenberg, 1905).** If an affine liner `X` satisfies the Affine Pappus Axiom,
then `X` is Desarguesian. -/
theorem isDesarguesian_of_isAffine_hasAffinePappus (hAff : IsAffine X) (hAP : HasAffinePappus X) :
    IsDesarguesian X := by
  by_cases h4 : IsLong X 4
  · by_cases hrk3 : rank (Set.univ : Set X) = 3
    · have ⟨hPlay, hReg⟩ := isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff
      have hPA : IsProaffine X := isProaffine_of_isAffine hAff
      have h3rk : IsKRanked X 3 :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
      rw [isDesarguesian_iff_hasAffineDesargues_of_isAffine hAff,
        hasAffineDesargues_iff_parallel_of_isKRanked_three h3rk]
      intro P A B C hP hconc hAP_sub hBP_sub hCP_sub a a' b b' c c' ha ha' hb hb' hc hc'
        hT hT' hab hbc
      have hA : IsLine A := hconc.1 A (by simp)
      have hB : IsLine B := hconc.1 B (by simp)
      have hC : IsLine C := hconc.1 C (by simp)
      have hLac : IsLine (line a c) := ⟨a, c, hT.ne_ac, rfl⟩
      have hLa'c' : IsLine (line a' c') := ⟨a', c', hT'.ne_ac, rfl⟩
      -- Degenerate case: b = b'
      by_cases hbb' : b = b'
      · subst hbb'
        have hab_eq : line a b = line a' b :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b)
            ⟨b, refl_right a b, refl_right a' b⟩).mp hab
        have hbc_eq : line b c = line b c' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b c')
            ⟨b, refl_left b c, refl_left b c'⟩).mp hbc
        have haa' : a = a' := by
          by_contra hne
          have hA_ab : A = line a b := by
            rw [← hA.line_eq ha.1 ha'.1 hne]
            exact line_eq_of_mem (refl_left a b) (hab_eq ▸ refl_left a' b) hne
          exact hb.2 (Or.inl (hA_ab ▸ refl_right a b))
        have hcc' : c = c' := by
          by_contra hne
          have hC_bc : C = line b c := by
            rw [← hC.line_eq hc.1 hc'.1 hne]
            exact line_eq_of_mem (refl_right b c) (hbc_eq ▸ refl_right b c') hne
          exact hb.2 (Or.inr (hC_bc ▸ refl_left b c))
        subst haa'; subst hcc'
        exact isParallel_refl (line a c)
      -- Since b ≠ b', we also have a ≠ a' and c ≠ c'
      have haa' : a ≠ a' := by
        intro h; subst h
        have hab_eq : line a b = line a b' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a b')
            ⟨a, refl_left a b, refl_left a b'⟩).mp hab
        have hB_ab : B = line a b := by
          rw [← hB.line_eq hb.1 hb'.1 hbb']
          exact line_eq_of_mem (refl_right a b) (hab_eq ▸ refl_right a b') hbb'
        exact ha.2 (Or.inl (hB_ab ▸ refl_left a b))
      have hcc' : c ≠ c' := by
        intro h; subst h
        have hbc_eq : line b c = line b' c :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b' c)
            ⟨c, refl_right b c, refl_right b' c⟩).mp hbc
        have hB_bc : B = line b c := by
          rw [← hB.line_eq hb.1 hb'.1 hbb']
          exact line_eq_of_mem (refl_left b c) (hbc_eq ▸ refl_left b' c) hbb'
        exact hc.2 (Or.inr (hB_bc ▸ refl_right b c))
      by_cases hpar_a'c' : IsParallel B (line a' c')
      · by_cases hpar_ac : IsParallel B (line a c)
        · exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLac hB hLa'c'
            hpar_ac.symm hpar_a'c'
        · exact (hessenberg_core hPlay hReg hAP hP hconc hAP_sub hBP_sub hCP_sub
            ha' ha hb' hb hc' hc hT' hT hab.symm hbc.symm (Ne.symm hbb') haa'.symm
            hpar_ac).symm
      · exact hessenberg_core hPlay hReg hAP hP hconc hAP_sub hBP_sub hCP_sub
          ha ha' hb hb' hc hc' hT hT' hab hbc hbb' haa' hpar_a'c'
    · exact isDesarguesian_of_isAffine_rank_ne_three hAff hrk3
  · apply isDesarguesian_of_isAffine_mk_line_le_three hAff
    obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isAffine hAff
    have hμ : μ ≤ 3 := by
      by_contra hgt
      push Not at hgt
      apply h4
      intro L hL
      rw [hbal.mk_line hL]
      simpa [show (3 : Cardinal.{u}) + 1 = 4 by norm_num] using
        cardinal_add_one_le_of_lt (by norm_num) hgt
    intro L hL
    rw [hbal.mk_line hL]
    exact hμ

end Section21_2

end Liner
