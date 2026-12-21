import LeanGeom.Liner.Thales.Basic
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Completion

/-!
# Moufang Projective Liners Are Everywhere Thalesian (Chapter 11, §11.2)

This file proves Theorem 11.2.1: a projective liner `Y` is Moufang if and only if
for every hyperplane `H` in `Y`, the affine liner `Y \ H` is Thalesian
(equivalently, `IsEverywhere IsThalesian Y`).
-/

universe u

open scoped Cardinal

namespace Liner

variable {Y : Type u} [Liner Y]

/-- Helper: in a projective liner `Y`, if `H` is a hyperplane and `P` is a plane not
contained in `H`, then `P ∩ H` is a line. -/
private lemma isLine_inter_hyperplane_of_isPlane (hProj : IsProjective Y)
    {H P : Set Y} (hH : IsHyperplane H (Set.univ : Set Y)) (hP : IsPlane P)
    (hnot : ¬ P ⊆ H) : IsLine (P ∩ H) := by
  have hRk : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProj).1
  have hPH_flat : IsFlat (P ∩ H) := fun x hx y hy z hz =>
    ⟨hP.1 x hx.1 y hy.1 hz, hH.1 x hx.2 y hy.2 hz⟩
  have hPH_lt : rank (P ∩ H) < 3 := by
    have hle : rank (P ∩ H) ≤ 3 := hP.2 ▸ rank_mono Set.inter_subset_left
    refine lt_of_le_of_ne hle (fun heq => ?_)
    have hPeq : P ∩ H = P := hRk (P ∩ H) P hPH_flat hP.1 Set.inter_subset_left
      (heq.trans hP.2.symm) (heq ▸ by norm_num)
    exact hnot (hPeq ▸ Set.inter_subset_right)
  have hPH_ge2 : (2 : Cardinal.{u}) ≤ rank (P ∩ H) := by
    obtain ⟨L, hL, hLP, p, hpP, hpL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    obtain ⟨q₁, hq₁L, hq₁H⟩ := line_inter_hyperplane_nonempty hProj hL hH
    obtain ⟨x, hxL, hxq₁⟩ := hL.exists_ne q₁
    have hpx : p ≠ x := fun h => hpL (h ▸ hxL)
    obtain ⟨q₂, hq₂L, hq₂H⟩ := line_inter_hyperplane_nonempty hProj ⟨p, x, hpx, rfl⟩ hH
    have hq₁₂ : q₁ ≠ q₂ := by
      intro h
      subst h
      have hle : line p x = L := by
        rw [← hL.line_eq hxL hq₁L hxq₁,
          line_eq_of_mem (pair_subset_line p x (Set.mem_insert_of_mem _ rfl)) hq₂L hxq₁]
      exact hpL (hle ▸ pair_subset_line p x (Set.mem_insert _ _))
    have hq₁PH : q₁ ∈ P ∩ H := ⟨hLP hq₁L, hq₁H⟩
    have hq₂PH : q₂ ∈ P ∩ H := ⟨hP.1 p hpP x (hLP hxL) hq₂L, hq₂H⟩
    have hline_sub : line q₁ q₂ ⊆ P ∩ H := hPH_flat q₁ hq₁PH q₂ hq₂PH
    have hline_rk : rank (line q₁ q₂) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two (line q₁ q₂)).mp ⟨q₁, q₂, hq₁₂, rfl⟩).2
    exact hline_rk ▸ rank_mono hline_sub
  have hPH_eq2 : rank (P ∩ H) = 2 :=
    cardinal_eq_nat_of_le_of_lt hPH_ge2 (by simpa using hPH_lt)
  exact (isLine_iff_isFlat_and_rank_eq_two (P ∩ H)).mpr ⟨hPH_flat, hPH_eq2⟩

/-- Forward direction of Theorem 11.2.1: if `Y` is a Moufang projective liner and `H` is
a hyperplane in `Y`, then `Y \ H` is Thalesian. -/
theorem isThalesian_sdiff_of_isMoufang_isProjective (hProj : IsProjective Y)
    (hM : IsMoufang Y) {H : Set Y} (hH : IsHyperplane H (Set.univ : Set Y)) :
    IsThalesian ((Set.univ \ H : Set Y)) := by
  set X : Set Y := Set.univ \ H
  have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hProj hH
  have hAff : IsAffine X := hAffReg.1
  have hReg : IsRegular X := hAffReg.2
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have hRkX : IsRanked X := (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  have h3rkX : IsKRanked X 3 := hRkX.isKRanked 3
  have hRkY : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProj).1
  have h3rkY : IsKRanked Y 3 := hRkY.isKRanked 3
  intro P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC
    a ha a' ha' b hb b' hb' c hc c' hc' hab_disj hbc_disj
  have haa'_ne : a ≠ a' := fun h => by
    subst h
    exact Set.eq_empty_iff_forall_notMem.mp hab_disj a
      ⟨pair_subset_line a b (Set.mem_insert _ _), pair_subset_line a b' (Set.mem_insert _ _)⟩
  have hbb'_ne : b ≠ b' := fun h => by
    subst h
    exact Set.eq_empty_iff_forall_notMem.mp hab_disj b
      ⟨pair_subset_line a b (Set.mem_insert_of_mem _ rfl),
       pair_subset_line a' b (Set.mem_insert_of_mem _ rfl)⟩
  have hcc'_ne : c ≠ c' := fun h => by
    subst h
    exact Set.eq_empty_iff_forall_notMem.mp hbc_disj c
      ⟨pair_subset_line b c (Set.mem_insert_of_mem _ rfl),
       pair_subset_line b' c (Set.mem_insert_of_mem _ rfl)⟩
  have hab_ne : a ≠ b := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a ⟨ha, hb⟩
  have ha'b'_ne : a' ≠ b' := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a' ⟨ha', hb'⟩
  have hbc_ne : b ≠ c := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hBC b ⟨hb, hc⟩
  have hb'c'_ne : b' ≠ c' := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hBC b' ⟨hb', hc'⟩
  have hac_ne : a ≠ c := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hAC a ⟨ha, hc⟩
  have ha'c'_ne : a' ≠ c' := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hAC a' ⟨ha', hc'⟩
  -- Collinear cases: `b ∈ line a c` or `b' ∈ line a' c'`.
  have hpar_ab : IsParallel (line a b) (line a' b') :=
    (isParallel_lines_iff h3rkX ⟨a, b, hab_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩).mpr
      ⟨(rank_mono (Set.union_subset (hP.1 a (hAP ha) b (hBP hb))
        (hP.1 a' (hAP ha') b' (hBP hb')))).trans hP.2.le, Or.inr hab_disj⟩
  have hpar_bc : IsParallel (line b c) (line b' c') :=
    (isParallel_lines_iff h3rkX ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩).mpr
      ⟨(rank_mono (Set.union_subset (hP.1 b (hBP hb) c (hCP hc))
        (hP.1 b' (hBP hb') c' (hCP hc')))).trans hP.2.le, Or.inr hbc_disj⟩
  by_cases hcol1 : b ∈ line a c
  · have h1 : line a b = line b c := by
      rw [line_eq_of_mem (pair_subset_line a c (Set.mem_insert _ _)) hcol1 hab_ne,
          line_eq_of_mem hcol1 (pair_subset_line a c (Set.mem_insert_of_mem _ rfl)) hbc_ne]
    have hpar' : IsParallel (line a' b') (line b' c') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨a', b', ha'b'_ne, rfl⟩ ⟨a, b, hab_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩
        (isParallel_symm hpar_ab) (h1 ▸ hpar_bc)
    have h2 : line a' b' = line b' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b') (isFlat_line b' c')
        ⟨b', pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl),
             pair_subset_line b' c' (Set.mem_insert _ _)⟩).mp hpar'
    have hac_eq : line a c = line a b :=
      (line_eq_of_mem (pair_subset_line a c (Set.mem_insert _ _)) hcol1 hab_ne).symm
    have ha'c'_eq : line a' c' = line a' b' :=
      line_eq_of_mem (pair_subset_line a' b' (Set.mem_insert _ _))
        (h2 ▸ pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl)) ha'c'_ne
    rw [hac_eq, ha'c'_eq]; exact hab_disj
  · by_cases hcol2 : b' ∈ line a' c'
    · have h2 : line a' b' = line b' c' := by
        rw [line_eq_of_mem (pair_subset_line a' c' (Set.mem_insert _ _)) hcol2 ha'b'_ne,
            line_eq_of_mem hcol2 (pair_subset_line a' c' (Set.mem_insert_of_mem _ rfl)) hb'c'_ne]
      have hpar' : IsParallel (line a b) (line b c) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨a, b, hab_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩
          hpar_ab (h2 ▸ isParallel_symm hpar_bc)
      have h1 : line a b = line b c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line b c)
          ⟨b, pair_subset_line a b (Set.mem_insert_of_mem _ rfl),
              pair_subset_line b c (Set.mem_insert _ _)⟩).mp hpar'
      exact absurd (h1 ▸ pair_subset_line a b (Set.mem_insert_of_mem _ rfl))
        (fun h => hcol1 (line_eq_of_mem (pair_subset_line a b (Set.mem_insert _ _))
          (h1 ▸ pair_subset_line b c (Set.mem_insert_of_mem _ rfl)) hac_ne ▸
          pair_subset_line a b (Set.mem_insert_of_mem _ rfl)))
    · -- Non-collinear case: `a b c` and `a' b' c'` are triangles in `P`.
      have hP_eq : P = flatHull ({a, a', b} : Set X) :=
        plane_eq_flatHull_triple h3rkX hP (hAP ha) (hAP ha') haa'_ne (hBP hb)
          (by rw [hA.line_eq ha ha' haa'_ne]; exact fun h =>
            Set.eq_empty_iff_forall_notMem.mp hAB b ⟨h, hb⟩)
      -- Ambient plane `PY` in `Y`.
      have hba_Y : b.1 ∉ line a.1 a'.1 := by
        intro h
        have hbA : b ∈ line a a' := h
        rw [hA.line_eq ha ha' haa'_ne] at hbA
        exact Set.eq_empty_iff_forall_notMem.mp hAB b ⟨hbA, hb⟩
      set PY : Set Y := flatHull ({a.1, a'.1, b.1} : Set Y)
      have hPY : IsPlane PY :=
        (isPlane_iff_exists_triple h3rkY PY).mpr
          ⟨a.1, a'.1, b.1, Subtype.coe_ne_coe.mpr haa'_ne, hba_Y, rfl⟩
      have hP_sub_PY : Subtype.val '' P ⊆ PY := by
        rw [hP_eq]
        calc Subtype.val '' flatHull ({a, a', b} : Set X)
            ⊆ flatHull (Subtype.val '' ({a, a', b} : Set X)) :=
              image_flatHull_subset_flatHull_image _
          _ = PY := by simp [PY]
      have haPY : a.1 ∈ PY := hP_sub_PY ⟨a, hAP ha, rfl⟩
      have ha'PY : a'.1 ∈ PY := hP_sub_PY ⟨a', hAP ha', rfl⟩
      have hbPY : b.1 ∈ PY := hP_sub_PY ⟨b, hBP hb, rfl⟩
      have hb'PY : b'.1 ∈ PY := hP_sub_PY ⟨b', hBP hb', rfl⟩
      have hcPY : c.1 ∈ PY := hP_sub_PY ⟨c, hCP hc, rfl⟩
      have hc'PY : c'.1 ∈ PY := hP_sub_PY ⟨c', hCP hc', rfl⟩
      have hnotH : ¬ PY ⊆ H := fun h => a.2.2 (h haPY)
      have hPYH_line : IsLine (PY ∩ H) := isLine_inter_hyperplane_of_isPlane hProj hH hPY hnotH
      -- Helper: two distinct lines in `PY` whose intersections with `X` are disjoint meet in `H`.
      have hinter_H : ∀ {u₁ v₁ u₂ v₂ : X}, u₁ ∈ P → v₁ ∈ P → u₂ ∈ P → v₂ ∈ P →
          u₁ ≠ v₁ → u₂ ≠ v₂ → line u₁ v₁ ∩ line u₂ v₂ = ∅ →
          ∃ t : Y, line u₁.1 v₁.1 ∩ line u₂.1 v₂.1 = {t} ∧ t ∈ PY ∩ H := by
        intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ h1 h2 hdisj
        have hneL : line u₁.1 v₁.1 ≠ line u₂.1 v₂.1 := by
          intro heq
          have : u₁ ∈ line u₂ v₂ := show u₁.1 ∈ line u₂.1 v₂.1 from
            heq ▸ pair_subset_line u₁.1 v₁.1 (Set.mem_insert _ _)
          exact Set.eq_empty_iff_forall_notMem.mp hdisj u₁
            ⟨pair_subset_line u₁ v₁ (Set.mem_insert _ _), this⟩
        obtain ⟨t, ht⟩ := projective_inter_unique_of_subset_plane hProj hPY
          ⟨u₁.1, v₁.1, Subtype.coe_ne_coe.mpr h1, rfl⟩
          ⟨u₂.1, v₂.1, Subtype.coe_ne_coe.mpr h2, rfl⟩
          (hPY.1 u₁.1 (hP_sub_PY ⟨u₁, hu₁, rfl⟩) v₁.1 (hP_sub_PY ⟨v₁, hv₁, rfl⟩))
          (hPY.1 u₂.1 (hP_sub_PY ⟨u₂, hu₂, rfl⟩) v₂.1 (hP_sub_PY ⟨v₂, hv₂, rfl⟩)) hneL
        have ht12 : t ∈ line u₁.1 v₁.1 ∩ line u₂.1 v₂.1 := ht ▸ Set.mem_singleton t
        have htPY : t ∈ PY := hPY.1 u₁.1 (hP_sub_PY ⟨u₁, hu₁, rfl⟩)
          v₁.1 (hP_sub_PY ⟨v₁, hv₁, rfl⟩) ht12.1
        have htH : t ∈ H := by
          by_contra htnotH
          have htX : t ∈ X := ⟨trivial, htnotH⟩
          exact Set.eq_empty_iff_forall_notMem.mp hdisj ⟨t, htX⟩ ⟨ht12.1, ht12.2⟩
        exact ⟨t, ht, htPY, htH⟩
      have hA_eq : line a a' = A := hA.line_eq ha ha' haa'_ne
      have hB_eq : line b b' = B := hB.line_eq hb hb' hbb'_ne
      have hC_eq : line c c' = C := hC.line_eq hc hc' hcc'_ne
      obtain ⟨β', hβ'_eq, hβ'_PY, hβ'_H⟩ :=
        hinter_H (hAP ha) (hAP ha') (hCP hc) (hCP hc') haa'_ne hcc'_ne
          (by rw [hA_eq, hC_eq]; exact hAC)
      obtain ⟨β'', hβ''_eq, _, hβ''_H⟩ :=
        hinter_H (hAP ha) (hAP ha') (hBP hb) (hBP hb') haa'_ne hbb'_ne
          (by rw [hA_eq, hB_eq]; exact hAB)
      have hβ''_eq_β' : β'' = β' := by
        have hsub : (line a.1 a'.1 ∩ H).Subsingleton :=
          inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1) a.2.2 a'.2.2
        exact hsub ⟨(hβ''_eq ▸ Set.mem_singleton β'').1, hβ''_H⟩
          ⟨(hβ'_eq ▸ Set.mem_singleton β').1, hβ'_H⟩
      have hβ'_A : β' ∈ line a.1 a'.1 := (hβ'_eq ▸ Set.mem_singleton β').1
      have hβ'_C : β' ∈ line c.1 c'.1 := (hβ'_eq ▸ Set.mem_singleton β').2
      have hβ'_B : β' ∈ line b.1 b'.1 := hβ''_eq_β' ▸ (hβ''_eq ▸ Set.mem_singleton β'').2
      obtain ⟨α, hα_eq, hα_PY, hα_H⟩ :=
        hinter_H (hAP ha) (hBP hb) (hAP ha') (hBP hb') hab_ne ha'b'_ne hab_disj
      obtain ⟨γ, hγ_eq, hγ_PY, hγ_H⟩ :=
        hinter_H (hBP hb) (hCP hc) (hBP hb') (hCP hc') hbc_ne hb'c'_ne hbc_disj
      have hα_ab : α ∈ line a.1 b.1 := (hα_eq ▸ Set.mem_singleton α).1
      have hα_a'b' : α ∈ line a'.1 b'.1 := (hα_eq ▸ Set.mem_singleton α).2
      have hγ_bc : γ ∈ line b.1 c.1 := (hγ_eq ▸ Set.mem_singleton γ).1
      have hγ_b'c' : γ ∈ line b'.1 c'.1 := (hγ_eq ▸ Set.mem_singleton γ).2
      have hαγ_ne : α ≠ γ := by
        intro h
        subst h
        have h1 : line a.1 b.1 = line b.1 α :=
          (line_eq_of_mem (pair_subset_line a.1 b.1 (Set.mem_insert_of_mem _ rfl)) hα_ab
            (fun he => b.2.2 (he ▸ hα_H))).symm
        have h2 : line b.1 c.1 = line b.1 α :=
          (line_eq_of_mem (pair_subset_line b.1 c.1 (Set.mem_insert _ _)) hγ_bc
            (fun he => b.2.2 (he ▸ hα_H))).symm
        have hb_ac : b ∈ line a c := by
          have hc_ab : c.1 ∈ line a.1 b.1 :=
            (h1.trans h2.symm) ▸ pair_subset_line b.1 c.1 (Set.mem_insert_of_mem _ rfl)
          exact mem_line_right_of_mem hc_ab hac_ne
        exact hcol1 hb_ac
      have hline_αγ : line α γ = PY ∩ H :=
        hPYH_line.line_eq ⟨hα_PY, hα_H⟩ ⟨hγ_PY, hγ_H⟩ hαγ_ne
      have hβ'_αγ : β' ∈ line α γ := hline_αγ.symm ▸ ⟨hβ'_PY, hβ'_H⟩
      -- Check `DisjointTriangles α b.1 γ a'.1 β' c'.1`.
      have hα_ne_β' : α ≠ β' := by
        intro h; subst h
        have h1 : line a.1 a'.1 = line a'.1 b'.1 := by
          rw [← line_eq_of_mem (pair_subset_line a.1 a'.1 (Set.mem_insert_of_mem _ rfl)) hβ'_A
              (fun he => a'.2.2 (he ▸ hα_H)),
            line_eq_of_mem (pair_subset_line a'.1 b'.1 (Set.mem_insert _ _)) hα_a'b'
              (fun he => a'.2.2 (he ▸ hα_H))]
        have hb'A : b' ∈ A := by
          rw [← hA_eq]
          exact show b'.1 ∈ line a.1 a'.1 from
            h1.symm ▸ pair_subset_line a'.1 b'.1 (Set.mem_insert_of_mem _ rfl)
        exact Set.eq_empty_iff_forall_notMem.mp hAB b' ⟨hb'A, hb'⟩
      have hγ_ne_β' : γ ≠ β' := by
        intro h; subst h
        have h1 : line c.1 c'.1 = line b'.1 c'.1 := by
          rw [← line_eq_of_mem (pair_subset_line c.1 c'.1 (Set.mem_insert_of_mem _ rfl)) hβ'_C
              (fun he => c'.2.2 (he ▸ hγ_H)),
            line_eq_of_mem (pair_subset_line b'.1 c'.1 (Set.mem_insert_of_mem _ rfl)) hγ_b'c'
              (fun he => c'.2.2 (he ▸ hγ_H))]
        have hb'C : b' ∈ C := by
          rw [← hC_eq]
          exact show b'.1 ∈ line c.1 c'.1 from
            h1.symm ▸ pair_subset_line b'.1 c'.1 (Set.mem_insert _ _)
        exact Set.eq_empty_iff_forall_notMem.mp hBC b' ⟨hb', hb'C⟩
      have hdisj_T : DisjointTriangles α b.1 γ a'.1 β' c'.1 := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl | rfl, h2⟩
        · rcases h2 with h | h | h
          · exact a'.2.2 (h ▸ hα_H)
          · exact hα_ne_β' h
          · exact c'.2.2 (h ▸ hα_H)
        · rcases h2 with h | h | h
          · exact Set.eq_empty_iff_forall_notMem.mp hAB b ⟨(Subtype.ext h) ▸ ha', hb⟩
          · exact b.2.2 (h ▸ hβ'_H)
          · exact Set.eq_empty_iff_forall_notMem.mp hBC b ⟨hb, (Subtype.ext h) ▸ hc'⟩
        · rcases h2 with h | h | h
          · exact a'.2.2 (h ▸ hγ_H)
          · exact hγ_ne_β' h
          · exact c'.2.2 (h ▸ hγ_H)
      -- Check `ArePerspectiveFrom b'.1 α b.1 γ a'.1 β' c'.1`.
      have hT1 : IsTriangle α b.1 γ := by
        have h1 : IsPlane (flatHull ({α, γ, b.1} : Set Y)) :=
          (isPlane_iff_exists_triple h3rkY _).mpr ⟨α, γ, b.1, hαγ_ne,
            fun h => b.2.2 ((hline_αγ ▸ h).2), rfl⟩
        unfold IsTriangle
        have heq : ({α, b.1, γ} : Set Y) = {α, γ, b.1} := by ext x; simp [or_comm]
        rw [heq, ← rank_flatHull]
        exact h1.2
      have hT2 : IsTriangle a'.1 β' c'.1 := by
        have hβ'_not : β' ∉ line a'.1 c'.1 := by
          intro h
          have h1 : line a.1 a'.1 = line a'.1 c'.1 := by
            rw [← line_eq_of_mem (pair_subset_line a.1 a'.1 (Set.mem_insert_of_mem _ rfl)) hβ'_A
                (fun he => a'.2.2 (he ▸ hβ'_H)),
              line_eq_of_mem (pair_subset_line a'.1 c'.1 (Set.mem_insert _ _)) h
                (fun he => a'.2.2 (he ▸ hβ'_H))]
          have hc'A : c' ∈ A := by
            rw [← hA_eq]
            exact show c'.1 ∈ line a.1 a'.1 from
              h1.symm ▸ pair_subset_line a'.1 c'.1 (Set.mem_insert_of_mem _ rfl)
          exact Set.eq_empty_iff_forall_notMem.mp hAC c' ⟨hc'A, hc'⟩
        have h1 : IsPlane (flatHull ({a'.1, c'.1, β'} : Set Y)) :=
          (isPlane_iff_exists_triple h3rkY _).mpr
            ⟨a'.1, c'.1, β', Subtype.coe_ne_coe.mpr ha'c'_ne, hβ'_not, rfl⟩
        unfold IsTriangle
        have heq : ({a'.1, β', c'.1} : Set Y) = {a'.1, c'.1, β'} := by
          ext x; simp [or_comm, or_left_comm]
        rw [heq, ← rank_flatHull]
        exact h1.2
      have hb'α_eq : line b'.1 α = line b'.1 a'.1 := by
        rw [line_comm b'.1 a'.1]
        exact line_eq_of_mem (pair_subset_line a'.1 b'.1 (Set.mem_insert_of_mem _ rfl)) hα_a'b'
          (fun he => b'.2.2 (he ▸ hα_H))
      have hb'b_eq : line b'.1 b.1 = line b'.1 β' := by
        rw [line_comm b'.1 b.1]
        exact (line_eq_of_mem (pair_subset_line b.1 b'.1 (Set.mem_insert_of_mem _ rfl)) hβ'_B
          (fun he => b'.2.2 (he ▸ hβ'_H))).symm
      have hb'γ_eq : line b'.1 γ = line b'.1 c'.1 :=
        line_eq_of_mem (pair_subset_line b'.1 c'.1 (Set.mem_insert _ _)) hγ_b'c'
          (fun he => b'.2.2 (he ▸ hγ_H))
      have hpersp : ArePerspectiveFrom b'.1 α b.1 γ a'.1 β' c'.1 := by
        refine ⟨hT1, hT2, ⟨b'.1, α, fun h => b'.2.2 (h ▸ hα_H), rfl⟩,
          ⟨b'.1, b.1, Subtype.coe_ne_coe.mpr hbb'_ne.symm, rfl⟩,
          ⟨b'.1, γ, fun h => b'.2.2 (h ▸ hγ_H), rfl⟩,
          hb'α_eq, hb'b_eq, hb'γ_eq, ?_, ?_, ?_⟩
        · intro h
          rw [hb'α_eq, line_comm b'.1 b.1] at h
          have ha'B : a' ∈ B := by
            rw [← hB_eq]
            exact show a'.1 ∈ line b.1 b'.1 from
              h ▸ pair_subset_line b'.1 a'.1 (Set.mem_insert_of_mem _ rfl)
          exact Set.eq_empty_iff_forall_notMem.mp hAB a' ⟨ha', ha'B⟩
        · intro h
          rw [hb'α_eq, hb'γ_eq] at h
          have hc'_a'b' : c' ∈ line a' b' := by
            have : c'.1 ∈ line b'.1 a'.1 :=
              h.symm ▸ pair_subset_line b'.1 c'.1 (Set.mem_insert_of_mem _ rfl)
            rw [line_comm] at this; exact this
          exact hcol2 (mem_line_right_of_mem hc'_a'b' ha'c'_ne)
        · intro h
          rw [line_comm b'.1 b.1, hb'γ_eq] at h
          have hc'B : c' ∈ B := by
            rw [← hB_eq]
            exact show c'.1 ∈ line b.1 b'.1 from
              h.symm ▸ pair_subset_line b'.1 c'.1 (Set.mem_insert_of_mem _ rfl)
          exact Set.eq_empty_iff_forall_notMem.mp hBC c' ⟨hc'B, hc'⟩
      -- Apply `IsMoufang Y` to `α b.1 γ` and `a'.1 β' c'.1`.
      have hM_res := hM α b.1 γ a'.1 β' c'.1 hdisj_T ⟨b'.1, hpersp⟩ hβ'_αγ
      set T := (line α b.1 ∩ line a'.1 β') ∪ (line b.1 γ ∩ line β' c'.1) ∪
        (line α γ ∩ line a'.1 c'.1)
      have ha_T : a.1 ∈ T := by
        left; left
        refine ⟨?_, ?_⟩
        · have h1 : line α b.1 = line a.1 b.1 :=
            line_eq_of_mem hα_ab (pair_subset_line a.1 b.1 (Set.mem_insert_of_mem _ rfl))
              (fun h => b.2.2 (h ▸ hα_H))
          exact h1 ▸ pair_subset_line a.1 b.1 (Set.mem_insert _ _)
        · have h1 : line a'.1 β' = line a.1 a'.1 :=
            line_eq_of_mem (pair_subset_line a.1 a'.1 (Set.mem_insert_of_mem _ rfl)) hβ'_A
              (fun h => a'.2.2 (h ▸ hβ'_H))
          exact h1 ▸ pair_subset_line a.1 a'.1 (Set.mem_insert _ _)
      have hc_T : c.1 ∈ T := by
        left; right
        refine ⟨?_, ?_⟩
        · have h1 : line b.1 γ = line b.1 c.1 :=
            line_eq_of_mem (pair_subset_line b.1 c.1 (Set.mem_insert _ _)) hγ_bc
              (fun h => b.2.2 (h ▸ hγ_H))
          exact h1 ▸ pair_subset_line b.1 c.1 (Set.mem_insert_of_mem _ rfl)
        · have h1 : line β' c'.1 = line c.1 c'.1 :=
            line_eq_of_mem hβ'_C (pair_subset_line c.1 c'.1 (Set.mem_insert_of_mem _ rfl))
              (fun h => c'.2.2 (h ▸ hβ'_H))
          exact h1 ▸ pair_subset_line c.1 c'.1 (Set.mem_insert _ _)
      have hT_rk2 : rank T = 2 := by
        rcases hM_res with h0 | h2
        · exfalso; exact rank_ne_zero_of_nonempty ⟨a.1, ha_T⟩ h0
        · exact h2
      have hT_sub : T ⊆ line a.1 c.1 := by
        have hsub : line a.1 c.1 ⊆ flatHull T :=
          isFlat_flatHull T a.1 (subset_flatHull T ha_T) c.1 (subset_flatHull T hc_T)
        have heq : line a.1 c.1 = flatHull T :=
          hRkY (line a.1 c.1) (flatHull T) (isFlat_line a.1 c.1) (isFlat_flatHull T) hsub
            (by rw [rank_flatHull, hT_rk2]
                exact ((isLine_iff_isFlat_and_rank_eq_two _).mp
                  ⟨a.1, c.1, Subtype.coe_ne_coe.mpr hac_ne, rfl⟩).2)
            (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
                  ⟨a.1, c.1, Subtype.coe_ne_coe.mpr hac_ne, rfl⟩).2]; norm_num)
        exact heq ▸ subset_flatHull T
      -- `line α γ` and `line a'.1 c'.1` meet at a point `q ∈ H ∩ line a.1 c.1 ∩ line a'.1 c'.1`.
      obtain ⟨q, hq_αγ, hq_a'c'⟩ := hProj.inter_nonempty_of_subset_plane hPY
        ⟨α, γ, hαγ_ne, rfl⟩ ⟨a'.1, c'.1, Subtype.coe_ne_coe.mpr ha'c'_ne, rfl⟩
        (hline_αγ ▸ Set.inter_subset_left) (hPY.1 a'.1 ha'PY c'.1 hc'PY)
      have hq_ac : q ∈ line a.1 c.1 := hT_sub (Or.inr ⟨hq_αγ, hq_a'c'⟩)
      have hq_H : q ∈ H := (hline_αγ ▸ hq_αγ).2
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz_ac, hz_a'c'⟩
      have hqz : q ≠ z.1 := fun h => z.2.2 (h ▸ hq_H)
      have heq_ac : line a.1 c.1 = line a'.1 c'.1 := by
        rw [← line_eq_of_mem hq_ac hz_ac hqz, line_eq_of_mem hq_a'c' hz_a'c' hqz]
      have ha'_ac : a' ∈ line a c := show a'.1 ∈ line a.1 c.1 from
        heq_ac ▸ pair_subset_line a'.1 c'.1 (Set.mem_insert _ _)
      have hA_ac : A = line a c := by
        rw [← hA_eq]
        exact line_eq_of_mem (pair_subset_line a c (Set.mem_insert _ _)) ha'_ac haa'_ne
      exact Set.eq_empty_iff_forall_notMem.mp hAC c
        ⟨hA_ac ▸ pair_subset_line a c (Set.mem_insert_of_mem _ rfl), hc⟩

/-- Backward direction of Theorem 11.2.1: if `Y` is a projective liner such that `Y \ H`
is Thalesian for every hyperplane `H` in `Y`, then `Y` is Moufang. -/
theorem isMoufang_of_isProjective_forall_hyperplane_isThalesian (hProj : IsProjective Y)
    (hAll : ∀ H : Set Y, IsHyperplane H (Set.univ : Set Y) →
      IsThalesian ((Set.univ \ H : Set Y))) : IsMoufang Y := by
  have hRkY : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProj).1
  have hExY : HasExchange Y := (isRanked_and_hasExchange_of_isProjective hProj).2
  have h3rkY : IsKRanked Y 3 := hRkY.isKRanked 3
  intro a b c a' b' c' hdisj ⟨o, ho⟩ hb'ac
  have hT1 : IsTriangle a b c := ho.1
  have hT2 : IsTriangle a' b' c' := ho.2.1
  set P : Set Y := flatHull ({o, a, c} : Set Y)
  have hP : IsPlane P :=
    (isPlane_iff_exists_triple h3rkY P).mpr ⟨a, c, o, hT1.ne_ac, ho.o_not_mem_ac, by
      dsimp only [P]; congr 1; ext x; simp [or_comm, or_left_comm]⟩
  have hoP : o ∈ P := subset_flatHull _ (by simp)
  have haP : a ∈ P := subset_flatHull _ (by simp)
  have hcP : c ∈ P := subset_flatHull _ (by simp)
  have hb'P : b' ∈ P := hP.1 a haP c hcP hb'ac
  have ha'P : a' ∈ P :=
    hP.1 o hoP a haP (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (Set.mem_insert_of_mem _ rfl))
  have hc'P : c' ∈ P :=
    hP.1 o hoP c hcP (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (Set.mem_insert_of_mem _ rfl))
  have hbP : b ∈ P :=
    hP.1 o hoP b' hb'P (ho.2.2.2.2.2.2.1.symm ▸ pair_subset_line o b (Set.mem_insert_of_mem _ rfl))
  -- `P` is 3-long via a maximal 3-long flat containing `o` (Lemma 3.4.7).
  obtain ⟨F, hoF, hFmax⟩ := exists_maximalLongFlat_mem o 3
  have haF : a ∈ F := by
    by_contra h
    have hpair := line_eq_pair_of_isMaximalLongFlat_three hProj hFmax hoF h
    have ha'_oa : a' ∈ line o a :=
      ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (Set.mem_insert_of_mem _ rfl)
    rw [hpair] at ha'_oa
    rcases ha'_oa with rfl | rfl
    · exact ho.ne_oa' rfl
    · exact Set.eq_empty_iff_forall_notMem.mp hdisj a' ⟨by simp, by simp⟩
  have hcF : c ∈ F := by
    by_contra h
    have hpair := line_eq_pair_of_isMaximalLongFlat_three hProj hFmax hoF h
    have hc'_oc : c' ∈ line o c :=
      ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (Set.mem_insert_of_mem _ rfl)
    rw [hpair] at hc'_oc
    rcases hc'_oc with rfl | rfl
    · exact ho.ne_oc' rfl
    · exact Set.eq_empty_iff_forall_notMem.mp hdisj c' ⟨by simp, by simp⟩
  have hPF : P ⊆ F := flatHull_minimal hFmax.1.1 (by
    intro x hx; rcases hx with rfl | rfl | rfl <;> assumption)
  have h3P : IsLong P 3 := by
    rintro L ⟨u, v, huv, rfl⟩
    rw [mk_line_subliner_of_isFlat hP.1 u v]
    exact hFmax.1.2 u.1 (hPF u.2) v.1 (hPF v.2) (Subtype.coe_ne_coe.mpr huv)
  have hP_proj : IsProjective P := hProj.subliner hP.1
  obtain ⟨μ, hμ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3P hP_proj
  -- Case 1: `μ = 3` (Fano plane, which is Desarguesian by Prop 10.4.9).
  by_cases hμ3 : μ = 3
  · subst hμ3
    have hP_3reg : IsKRegular P 3 :=
      isRegular_iff_forall_isKRegular.mp
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hP_proj)) 3
    have hP_des : IsDesarguesian P := isDesarguesian_of_isSteiner_isKRegular_three hμ hP_3reg
    have hP_plane : IsPlane (Set.univ : Set P) := by
      refine ⟨isFlat_univ, ?_⟩
      rw [rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExY _), hP.2]
    have hdisjP : DisjointTriangles (⟨a, haP⟩ : P) ⟨b, hbP⟩ ⟨c, hcP⟩
        ⟨a', ha'P⟩ ⟨b', hb'P⟩ ⟨c', hc'P⟩ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      have h1' : z.1 ∈ ({a, b, c} : Set Y) := by
        rcases h1 with rfl | rfl | rfl <;> simp
      have h2' : z.1 ∈ ({a', b', c'} : Set Y) := by
        rcases h2 with rfl | rfl | rfl <;> simp
      exact Set.eq_empty_iff_forall_notMem.mp hdisj z.1 ⟨h1', h2'⟩
    have hT1P : IsTriangle (⟨a, haP⟩ : P) ⟨b, hbP⟩ ⟨c, hcP⟩ := by
      have : IsPlane (flatHull ({(⟨a, haP⟩ : P), ⟨b, hbP⟩, ⟨c, hcP⟩} : Set P)) :=
        (isPlane_iff_exists_triple
          ((isRanked_and_hasExchange_of_isProjective hP_proj).1.isKRanked 3)
          _).mpr ⟨⟨a, haP⟩, ⟨b, hbP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hT1.ne_ab,
            hT1.not_mem_line_ab, rfl⟩
      unfold IsTriangle; rw [← rank_flatHull]; exact this.2
    have hT2P : IsTriangle (⟨a', ha'P⟩ : P) ⟨b', hb'P⟩ ⟨c', hc'P⟩ := by
      have : IsPlane (flatHull ({(⟨a', ha'P⟩ : P), ⟨b', hb'P⟩, ⟨c', hc'P⟩} : Set P)) :=
        (isPlane_iff_exists_triple
          ((isRanked_and_hasExchange_of_isProjective hP_proj).1.isKRanked 3)
          _).mpr ⟨⟨a', ha'P⟩, ⟨b', hb'P⟩, ⟨c', hc'P⟩, Subtype.coe_ne_coe.mp hT2.ne_ab,
            hT2.not_mem_line_ab, rfl⟩
      unfold IsTriangle; rw [← rank_flatHull]; exact this.2
    have hperspP : AreCentrallyPerspective (⟨a, haP⟩ : P) ⟨b, hbP⟩ ⟨c, hcP⟩
        ⟨a', ha'P⟩ ⟨b', hb'P⟩ ⟨c', hc'P⟩ := by
      refine ⟨⟨o, hoP⟩, hT1P, hT2P,
        ⟨⟨o, hoP⟩, ⟨a, haP⟩, Subtype.coe_ne_coe.mp ho.ne_oa, rfl⟩,
        ⟨⟨o, hoP⟩, ⟨b, hbP⟩, Subtype.coe_ne_coe.mp ho.ne_ob, rfl⟩,
        ⟨⟨o, hoP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp ho.ne_oc, rfl⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext z; exact Set.ext_iff.mp ho.2.2.2.2.2.1 z.1
      · ext z; exact Set.ext_iff.mp ho.2.2.2.2.2.2.1 z.1
      · ext z; exact Set.ext_iff.mp ho.2.2.2.2.2.2.2.1 z.1
      · intro h; apply ho.2.2.2.2.2.2.2.2.1
        rw [← val_image_line_of_isFlat hP.1 ⟨o, hoP⟩ ⟨a, haP⟩,
            ← val_image_line_of_isFlat hP.1 ⟨o, hoP⟩ ⟨b, hbP⟩, h]
      · intro h; apply ho.2.2.2.2.2.2.2.2.2.1
        rw [← val_image_line_of_isFlat hP.1 ⟨o, hoP⟩ ⟨a, haP⟩,
            ← val_image_line_of_isFlat hP.1 ⟨o, hoP⟩ ⟨c, hcP⟩, h]
      · intro h; apply ho.2.2.2.2.2.2.2.2.2.2
        rw [← val_image_line_of_isFlat hP.1 ⟨o, hoP⟩ ⟨b, hbP⟩,
            ← val_image_line_of_isFlat hP.1 ⟨o, hoP⟩ ⟨c, hcP⟩, h]
    have hdes_res := hP_des Set.univ hP_plane ⟨a, haP⟩ ⟨b, hbP⟩ ⟨c, hcP⟩
      ⟨a', ha'P⟩ ⟨b', hb'P⟩ ⟨c', hc'P⟩ trivial trivial trivial trivial trivial trivial
      hdisjP hperspP
    -- Transfer `rank` from `P` to `Y`.
    set TP : Set P := (line (⟨a, haP⟩ : P) ⟨b, hbP⟩ ∩ line ⟨a', ha'P⟩ ⟨b', hb'P⟩) ∪
      (line ⟨b, hbP⟩ ⟨c, hcP⟩ ∩ line ⟨b', hb'P⟩ ⟨c', hc'P⟩) ∪
      (line ⟨a, haP⟩ ⟨c, hcP⟩ ∩ line ⟨a', ha'P⟩ ⟨c', hc'P⟩)
    set TY : Set Y := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
    have himg : Subtype.val '' TP = TY := by
      ext z
      simp only [Set.mem_image, TP, TY, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        have hzP : z ∈ P := by
          rcases hz with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨h1, _⟩
          · exact hP.1 a haP b hbP h1
          · exact hP.1 b hbP c hcP h1
          · exact hP.1 a haP c hcP h1
        exact ⟨⟨z, hzP⟩, hz, rfl⟩
    have hrk_eq : rank TP = rank TY := by
      rw [← himg]
      have hF_flat : IsFlat (flatHull TP) := isFlat_flatHull TP
      have hFY_flat : IsFlat (Subtype.val '' flatHull TP : Set Y) := by
        intro u hu v hv z hz
        rcases hu with ⟨u', hu', rfl⟩; rcases hv with ⟨v', hv', rfl⟩
        exact ⟨⟨z, hP.1 u'.1 u'.2 v'.1 v'.2 hz⟩, hF_flat u' hu' v' hv' hz, rfl⟩
      have h_eq1 : rank (Set.univ : Set (flatHull TP)) = rank (flatHull TP) :=
        rank_univ_subliner_of_isFlat hF_flat
          (hasKExchange_of_hasExchange (isRanked_and_hasExchange_of_isProjective hP_proj).2 _)
      have h_eq2 : rank (Set.univ : Set (Subtype.val '' flatHull TP : Set Y)) =
          rank (Subtype.val '' flatHull TP : Set Y) :=
        rank_univ_subliner_of_isFlat hFY_flat (hasKExchange_of_hasExchange hExY _)
      have heq_e : LinerEquiv (flatHull TP) (Subtype.val '' flatHull TP : Set Y) :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            have hyP : y.1 ∈ P := by rcases y.2 with ⟨w, _, hwy⟩; exact hwy ▸ w.2
            ⟨⟨y.1, hyP⟩, by
              rcases y.2 with ⟨w, hw, hwy⟩
              have heq : w = ⟨y.1, hyP⟩ := Subtype.ext hwy
              exact heq ▸ hw⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := by intro _ _ _; rfl }
      have h_rk_flat : rank (flatHull TP) = rank (Subtype.val '' flatHull TP : Set Y) := by
        rw [← h_eq1, ← h_eq2]
        have := heq_e.rank_image (Set.univ : Set (flatHull TP))
        rw [Set.image_univ, heq_e.surjective.range_eq] at this
        exact this.symm
      rw [← rank_flatHull TP, h_rk_flat]
      have hsub1 : Subtype.val '' TP ⊆ Subtype.val '' flatHull TP :=
        Set.image_mono (subset_flatHull TP)
      have hsub2 : Subtype.val '' flatHull TP ⊆ flatHull (Subtype.val '' TP) :=
        image_flatHull_subset_flatHull_image TP
      have heq_f : flatHull (Subtype.val '' TP) = Subtype.val '' flatHull TP :=
        le_antisymm (flatHull_minimal hFY_flat hsub1) hsub2
      rw [← rank_flatHull (Subtype.val '' TP), heq_f]
    change rank TY = 0 ∨ rank TY = 2
    rw [← hrk_eq]
    exact hdes_res
  -- Case 2: `μ ≥ 4`.
  · have hμ4 : (4 : Cardinal.{u}) ≤ μ := by
      have hacP : (⟨a, haP⟩ : P) ≠ ⟨c, hcP⟩ := fun h => hT1.ne_ac (congrArg Subtype.val h)
      have h3le : (3 : Cardinal.{u}) ≤ μ := by
        rw [← hμ.mk_line_pair hacP]
        exact h3P _ ⟨⟨a, haP⟩, ⟨c, hcP⟩, hacP, rfl⟩
      have h3lt : (3 : Cardinal.{u}) < μ := lt_of_le_of_ne h3le (Ne.symm hμ3)
      have h := cardinal_add_one_le_of_lt (by norm_num) h3lt
      have h31 : (4 : Cardinal.{u}) = 3 + 1 := by norm_num
      exact h31 ▸ h
    -- Extend the independent set `{o, a, c}` to a maximal independent set `M` in `Y`.
    have hInd_oac : IsIndependent ({o, a, c} : Set Y) := by
      intro x hx
      rcases hx with hxo | hxa | hxc
      · rw [hxo]
        have : ({o, a, c} : Set Y) \ {o} = {a, c} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact absurd rfl hne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), ho.ne_oa.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), ho.ne_oc.symm⟩
        rw [this, flatHull_pair]; exact ho.o_not_mem_ac
      · rw [hxa]
        have : ({o, a, c} : Set Y) \ {a} = {o, c} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact absurd rfl hne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ho.ne_oa⟩
            · exact ⟨Or.inr (Or.inr rfl), hT1.ne_ac.symm⟩
        rw [this, flatHull_pair]
        intro ha_oc
        exact ho.o_not_mem_ac (line_comm c a ▸ mem_line_left_of_mem ha_oc hT1.ne_ac.symm)
      · rw [hxc]
        have : ({o, a, c} : Set Y) \ {c} = {o, a} := by
          ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, hne⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ho.ne_oc⟩
            · exact ⟨Or.inr (Or.inl rfl), hT1.ne_ac⟩
        rw [this, flatHull_pair]
        intro hc_oa
        exact ho.o_not_mem_ac (mem_line_left_of_mem hc_oa hT1.ne_ac)
    obtain ⟨M, hoac_sub, hM_max⟩ := exists_maximal_relIndependent ∅ (Set.univ : Set Y)
      (Set.subset_univ _) ((isIndependent_iff_relIndependent_empty _).mp hInd_oac)
    set H : Set Y := flatHull (M \ {o})
    have hoM : o ∈ M := hoac_sub (by simp)
    have haM : a ∈ M := hoac_sub (by simp)
    have hcM : c ∈ M := hoac_sub (by simp)
    have ho_not_H : o ∉ H := by
      have := hM_max.2.1 o hoM
      rwa [Set.empty_union] at this
    have hH : IsHyperplane H (Set.univ : Set Y) := by
      refine isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
        (hRkY.isKRanked _) ?_
      apply le_antisymm
      · have hcov : (Set.univ : Set Y) ⊆ flatHull (H ∪ {o}) := by
          have hMcov : (Set.univ : Set Y) ⊆ flatHull M := by
            have := subset_flatHull_union_of_isMaximalRelIndependent
              (hasKExchange_of_hasExchange hExY _) hM_max
            rwa [Set.empty_union] at this
          refine hMcov.trans (flatHull_minimal (isFlat_flatHull _) ?_)
          intro x hx
          by_cases hxo : x = o
          · subst hxo; exact subset_flatHull _ (Or.inr rfl)
          · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hx, hxo⟩))
        calc relRank H Set.univ ≤ #({o} : Set Y) := relRank_le_mk_of_subset hcov
          _ = 1 := Cardinal.mk_singleton o
      · refine Cardinal.one_le_iff_ne_zero.mpr (fun h0 => ?_)
        obtain ⟨C, hCU, hC0⟩ := exists_set_mk_eq_relRank H Set.univ
        rw [h0] at hC0
        have : IsEmpty C := Cardinal.mk_eq_zero_iff.mp hC0
        have hCe : C = ∅ := Set.eq_empty_of_isEmpty C
        rw [hCe, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hCU
        exact ho_not_H (hCU trivial)
    have hThX : IsThalesian ((Set.univ \ H : Set Y)) := hAll H hH
    set X : Set Y := Set.univ \ H
    have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hProj hH
    have hExX : HasExchange X := (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffReg.2).1).2
    -- `P ∩ H = line a c`.
    have hPH_eq : P ∩ H = line a c := by
      have hline_PH : IsLine (P ∩ H) :=
        isLine_inter_hyperplane_of_isPlane hProj hH hP (fun h => ho_not_H (h hoP))
      have haH : a ∈ H := subset_flatHull _ ⟨haM, ho.ne_oa.symm⟩
      have hcH : c ∈ H := subset_flatHull _ ⟨hcM, ho.ne_oc.symm⟩
      exact (hline_PH.line_eq ⟨haP, haH⟩ ⟨hcP, hcH⟩ hT1.ne_ac).symm
    -- Show `P_X := val ⁻¹' P` is a plane in `X`.
    set PX : Set X := (Subtype.val : X → Y) ⁻¹' P
    have hPX_flat : IsFlat PX := isFlat_preimage_of_isFlat hP.1
    have hPX_plane : IsPlane PX := by
      refine ⟨hPX_flat, ?_⟩
      rw [← rank_univ_subliner_of_isFlat hPX_flat (hasKExchange_of_hasExchange hExX _)]
      -- `PX` is isomorphic to `S := Set.univ \ (val ⁻¹' line a c)` in `P`, which is a
      -- 3-long projective completion of `S` in `P`.
      set LP : Set P := (Subtype.val : P → Y) ⁻¹' line a c
      set SP : Set P := Set.univ \ LP
      have hSP_pc : IsProjectiveCompletion SP := by
        refine ⟨⟨h3P, ?_⟩, hP_proj, ?_⟩
        · intro h
          have h1 : Set.univ \ SP = LP := Set.sdiff_sdiff_cancel_left (Set.subset_univ LP)
          rw [h1, flatHull_eq_self (isFlat_preimage_of_isFlat (isFlat_line a c))] at h
          have : (⟨o, hoP⟩ : P) ∈ LP := by dsimp only [LP]; rw [h]; trivial
          exact ho.o_not_mem_ac this
        · intro _
          exact ⟨⟨a, haP⟩, trivial, fun h => h.2 (pair_subset_line a c (Set.mem_insert _ _))⟩
      have hSP_3long : IsLong SP 3 := by
        rintro L ⟨u, v, huv, rfl⟩
        have hL_P : #(line u.1 v.1 : Set P) = μ :=
          hμ.mk_line_pair (Subtype.coe_ne_coe.mpr huv)
        have hLP_line : IsLine LP := ⟨⟨a, haP⟩, ⟨c, hcP⟩, Subtype.coe_ne_coe.mp hT1.ne_ac,
          (line_subliner_eq_preimage ⟨a, haP⟩ ⟨c, hcP⟩).symm⟩
        have hne_LP : line u.1 v.1 ≠ LP := fun h => u.2.2 (h ▸ pair_subset_line u.1 v.1
          (Set.mem_insert _ _))
        obtain ⟨q, hq⟩ := projective_inter_unique_of_subset_plane hP_proj
          ⟨isFlat_univ, by rw [rank_univ_subliner_of_isFlat hP.1
            (hasKExchange_of_hasExchange hExY _), hP.2]⟩
          ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, rfl⟩ hLP_line
          (Set.subset_univ _) (Set.subset_univ _) hne_LP
        have hdiff : Subtype.val '' (line u v : Set SP) = (line u.1 v.1 : Set P) \ {q} := by
          ext z
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨w, hw, rfl⟩
            refine ⟨hw, fun h => w.2.2 (h ▸ (hq ▸ Set.mem_singleton q).2)⟩
          · rintro ⟨hz1, hzq⟩
            have hzSP : z ∈ SP := ⟨trivial, fun hzLP =>
              hzq (Set.mem_singleton_iff.mp (show z ∈ ({q} : Set P) from hq ▸ ⟨hz1, hzLP⟩))⟩
            exact ⟨⟨z, hzSP⟩, hz1, rfl⟩
        have hmk : #(line u v : Set SP) = cardSubOne μ := by
          rw [← Cardinal.mk_image_eq Subtype.val_injective, hdiff,
            mk_sdiff_singleton_eq_sub_one (hq ▸ Set.mem_singleton q).1, hL_P]
        rw [hmk]
        have h1 : (3 : Cardinal.{u}) + 1 ≤ cardSubOne μ + 1 := by
          rw [cardSubOne_add_one (le_trans (by norm_num) hμ4)]
          exact le_trans (by norm_num) hμ4
        exact le_of_not_gt (fun hlt => by
          have : cardSubOne μ + 1 < 3 + 1 := by
            have hle : cardSubOne μ ≤ 2 := by
              have := cardinal_le_nat_of_lt_succ (k := 2) (by simpa using hlt)
              simpa using this
            calc cardSubOne μ + 1 ≤ 2 + 1 := add_le_add hle le_rfl
              _ = 3 := by norm_num
              _ < 3 + 1 := by norm_num
          exact not_lt_of_ge h1 this)
      have hSP_rk : rank (Set.univ : Set SP) = 3 := by
        rw [rank_eq_of_isProjectiveCompletion hSP_pc hSP_3long,
          rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hExY _), hP.2]
      have heq_e : LinerEquiv PX SP :=
        { toFun := fun z => ⟨⟨z.1.1, z.2⟩, trivial, fun h =>
            z.1.2.2 ((show z.1.1 ∈ P ∩ H from hPH_eq.symm ▸ (h : z.1.1 ∈ line a c)).2)⟩
          invFun := fun z => ⟨⟨z.1.1, trivial, fun h =>
            z.2.2 (show z.1.1 ∈ line a c from hPH_eq ▸ ⟨z.1.2, h⟩)⟩, z.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := by intro _ _ _; rfl }
      have := heq_e.rank_image (Set.univ : Set PX)
      rw [Set.image_univ, heq_e.surjective.range_eq, hSP_rk] at this
      exact this.symm
    -- Intersections `x ∈ line a b ∩ line a' b'`, `y ∈ line b c ∩ line b' c'`,
    -- `z ∈ line a c ∩ line a' c'` in `P`.
    have hne_ab : line a b ≠ line a' b' := by
      intro h
      have ha'_ab : a' ∈ line a b := h ▸ pair_subset_line a' b' (Set.mem_insert _ _)
      have haa'_ne : a ≠ a' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj a ⟨by simp, he ▸ by simp⟩
      have hoa_eq : line o a = line a b := by
        rw [← line_eq_of_mem (pair_subset_line o a (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (Set.mem_insert_of_mem _ rfl)) haa'_ne,
          line_eq_of_mem (pair_subset_line a b (Set.mem_insert _ _)) ha'_ab haa'_ne]
      exact ho.o_not_mem_ab (hoa_eq ▸ pair_subset_line o a (Set.mem_insert _ _))
    have hne_bc : line b c ≠ line b' c' := by
      intro h
      have hc'_bc : c' ∈ line b c := h ▸ pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl)
      have hcc'_ne : c ≠ c' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj c ⟨by simp, he ▸ by simp⟩
      have hoc_eq : line o c = line b c := by
        rw [← line_eq_of_mem (pair_subset_line o c (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (Set.mem_insert_of_mem _ rfl)) hcc'_ne,
          line_eq_of_mem (pair_subset_line b c (Set.mem_insert_of_mem _ rfl)) hc'_bc hcc'_ne]
      exact ho.o_not_mem_bc (hoc_eq ▸ pair_subset_line o c (Set.mem_insert _ _))
    have hne_ac : line a c ≠ line a' c' := by
      intro h
      have ha'_ac : a' ∈ line a c := h ▸ pair_subset_line a' c' (Set.mem_insert _ _)
      have haa'_ne : a ≠ a' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj a ⟨by simp, he ▸ by simp⟩
      have hoa_eq : line o a = line a c := by
        rw [← line_eq_of_mem (pair_subset_line o a (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (Set.mem_insert_of_mem _ rfl)) haa'_ne,
          line_eq_of_mem (pair_subset_line a c (Set.mem_insert _ _)) ha'_ac haa'_ne]
      exact ho.o_not_mem_ac (hoa_eq ▸ pair_subset_line o a (Set.mem_insert _ _))
    obtain ⟨x, hx_eq⟩ := projective_inter_unique_of_subset_plane hProj hP
      ⟨a, b, hT1.ne_ab, rfl⟩ ⟨a', b', hT2.ne_ab, rfl⟩
      (hP.1 a haP b hbP) (hP.1 a' ha'P b' hb'P) hne_ab
    obtain ⟨y, hy_eq⟩ := projective_inter_unique_of_subset_plane hProj hP
      ⟨b, c, hT1.ne_bc, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩
      (hP.1 b hbP c hcP) (hP.1 b' hb'P c' hc'P) hne_bc
    obtain ⟨z, hz_eq⟩ := projective_inter_unique_of_subset_plane hProj hP
      ⟨a, c, hT1.ne_ac, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩
      (hP.1 a haP c hcP) (hP.1 a' ha'P c' hc'P) hne_ac
    have hx_ab : x ∈ line a b := (hx_eq ▸ Set.mem_singleton x).1
    have hx_a'b' : x ∈ line a' b' := (hx_eq ▸ Set.mem_singleton x).2
    have hy_bc : y ∈ line b c := (hy_eq ▸ Set.mem_singleton y).1
    have hy_b'c' : y ∈ line b' c' := (hy_eq ▸ Set.mem_singleton y).2
    have hz_ac : z ∈ line a c := (hz_eq ▸ Set.mem_singleton z).1
    have hz_a'c' : z ∈ line a' c' := (hz_eq ▸ Set.mem_singleton z).2
    -- Show `o, a', b, c', x, y ∈ X` (i.e. not in `H`, equivalently not in `line a c`).
    have hnot_ac_H : ∀ u ∈ P, u ∉ line a c → u ∈ X := fun u huP huac =>
      ⟨trivial, fun huH => huac (hPH_eq ▸ ⟨huP, huH⟩)⟩
    have hoX : o ∈ X := hnot_ac_H o hoP ho.o_not_mem_ac
    have hbX : b ∈ X := hnot_ac_H b hbP hT1.not_mem_line_ac
    have ha'X : a' ∈ X := hnot_ac_H a' ha'P (fun h => by
      have haa'_ne : a ≠ a' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj a ⟨by simp, he ▸ by simp⟩
      have hoa_eq : line o a = line a c := by
        rw [← line_eq_of_mem (pair_subset_line o a (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (Set.mem_insert_of_mem _ rfl)) haa'_ne,
          line_eq_of_mem (pair_subset_line a c (Set.mem_insert _ _)) h haa'_ne]
      exact ho.o_not_mem_ac (hoa_eq ▸ pair_subset_line o a (Set.mem_insert _ _)))
    have hc'X : c' ∈ X := hnot_ac_H c' hc'P (fun h => by
      have hcc'_ne : c ≠ c' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj c ⟨by simp, he ▸ by simp⟩
      have hoc_eq : line o c = line a c := by
        rw [← line_eq_of_mem (pair_subset_line o c (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (Set.mem_insert_of_mem _ rfl)) hcc'_ne,
          line_eq_of_mem (pair_subset_line a c (Set.mem_insert_of_mem _ rfl)) h hcc'_ne]
      exact ho.o_not_mem_ac (hoc_eq ▸ pair_subset_line o c (Set.mem_insert _ _)))
    have hxP : x ∈ P := hP.1 a haP b hbP hx_ab
    have hyP : y ∈ P := hP.1 b hbP c hcP hy_bc
    have hxX : x ∈ X := hnot_ac_H x hxP (fun hx_ac => by
      by_cases hxa : x = a
      · subst hxa
        have hxb'_ne : x ≠ b' := fun he =>
          Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨by simp, he ▸ by simp⟩
        have h1 : line a' b' = line x c := by
          rw [← line_eq_of_mem hx_a'b' (pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl))
              hxb'_ne,
            line_eq_of_mem (pair_subset_line x c (Set.mem_insert _ _)) hb'ac hxb'_ne]
        exact ha'X.2 (show a' ∈ P ∩ H from
          hPH_eq.symm ▸ (show a' ∈ line x c from
            h1 ▸ pair_subset_line a' b' (Set.mem_insert _ _))).2
      · have h1 : line a b = line a c := by
          rw [← line_eq_of_mem (pair_subset_line a b (Set.mem_insert _ _)) hx_ab (Ne.symm hxa),
            line_eq_of_mem (pair_subset_line a c (Set.mem_insert _ _)) hx_ac (Ne.symm hxa)]
        exact hT1.not_mem_line_ac (h1 ▸ pair_subset_line a b (Set.mem_insert_of_mem _ rfl)))
    have hyX : y ∈ X := hnot_ac_H y hyP (fun hy_ac => by
      by_cases hyc : y = c
      · subst hyc
        have hyb'_ne : y ≠ b' := fun he =>
          Set.eq_empty_iff_forall_notMem.mp hdisj y ⟨by simp, he ▸ by simp⟩
        have h1 : line b' c' = line a y := by
          rw [← line_eq_of_mem (pair_subset_line b' c' (Set.mem_insert _ _)) hy_b'c' hyb'_ne.symm,
            line_eq_of_mem hb'ac (pair_subset_line a y (Set.mem_insert_of_mem _ rfl)) hyb'_ne.symm]
        exact hc'X.2 (show c' ∈ P ∩ H from
          hPH_eq.symm ▸ (show c' ∈ line a y from
            h1 ▸ pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl))).2
      · have h1 : line b c = line a c := by
          rw [← line_eq_of_mem (pair_subset_line b c (Set.mem_insert_of_mem _ rfl)) hy_bc
              (Ne.symm hyc),
            line_eq_of_mem (pair_subset_line a c (Set.mem_insert_of_mem _ rfl)) hy_ac
              (Ne.symm hyc)]
        exact hT1.not_mem_line_ac (h1 ▸ pair_subset_line b c (Set.mem_insert _ _)))
    -- Lift `x, a', b, o, y, c'` to `X` and apply `hThX` in `PX`.
    let xX : X := ⟨x, hxX⟩
    let a'X : X := ⟨a', ha'X⟩
    let bX : X := ⟨b, hbX⟩
    let oX : X := ⟨o, hoX⟩
    let yX : X := ⟨y, hyX⟩
    let c'X : X := ⟨c', hc'X⟩
    have hxa'_ne : x ≠ a' := fun h => by
      have haa'_ne : a ≠ a' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj a ⟨by simp, he ▸ by simp⟩
      have hoa_eq : line o a = line a b := by
        rw [← line_eq_of_mem (pair_subset_line o a (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (Set.mem_insert_of_mem _ rfl)) haa'_ne,
          line_eq_of_mem (pair_subset_line a b (Set.mem_insert _ _)) (h ▸ hx_ab) haa'_ne]
      exact ho.o_not_mem_ab (hoa_eq ▸ pair_subset_line o a (Set.mem_insert _ _))
    have hyc'_ne : y ≠ c' := fun h => by
      have hcc'_ne : c ≠ c' := fun he =>
        Set.eq_empty_iff_forall_notMem.mp hdisj c ⟨by simp, he ▸ by simp⟩
      have hoc_eq : line o c = line b c := by
        rw [← line_eq_of_mem (pair_subset_line o c (Set.mem_insert_of_mem _ rfl))
            (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (Set.mem_insert_of_mem _ rfl)) hcc'_ne,
          line_eq_of_mem (pair_subset_line b c (Set.mem_insert_of_mem _ rfl)) (h ▸ hy_bc) hcc'_ne]
      exact ho.o_not_mem_bc (hoc_eq ▸ pair_subset_line o c (Set.mem_insert _ _))
    have hLxa'_eq : line x a' = line a' b' :=
      line_eq_of_mem hx_a'b' (pair_subset_line a' b' (Set.mem_insert _ _)) hxa'_ne
    have hLyc'_eq : line y c' = line b' c' :=
      line_eq_of_mem hy_b'c' (pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl)) hyc'_ne
    have hdisj_X : ∀ {u₁ v₁ u₂ v₂ : X} {q : Y},
        line u₁.1 v₁.1 ∩ line u₂.1 v₂.1 = {q} → q ∈ H → line u₁ v₁ ∩ line u₂ v₂ = ∅ := by
      intro u₁ v₁ u₂ v₂ q hq hqH
      ext w
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hw1, hw2⟩
      have : w.1 = q := Set.mem_singleton_iff.mp (show w.1 ∈ ({q} : Set Y) from hq ▸ ⟨hw1, hw2⟩)
      exact w.2.2 (this ▸ hqH)
    have hInter_unique : ∀ {L₁ L₂ : Set Y} {q : Y}, IsLine L₁ → IsLine L₂ → L₁ ≠ L₂ →
        q ∈ L₁ → q ∈ L₂ → L₁ ∩ L₂ = {q} := by
      intro L₁ L₂ q hL₁ hL₂ hne hq₁ hq₂
      ext w
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hw₁, hw₂⟩ => ?_, fun h => h ▸ ⟨hq₁, hq₂⟩⟩
      by_contra hwq
      exact hne (hL₁.eq_of_mem_two hL₂ hw₁ hq₁ hw₂ hq₂ hwq)
    have hb'_H : b' ∈ H := (hPH_eq.symm ▸ hb'ac).2
    have ha_H : a ∈ H := (hPH_eq.symm ▸ pair_subset_line a c (Set.mem_insert _ _)).2
    have hc_H : c ∈ H := (hPH_eq.symm ▸ pair_subset_line a c (Set.mem_insert_of_mem _ rfl)).2
    have hA_disj_B : line xX a'X ∩ line bX oX = ∅ := by
      refine hdisj_X (q := b') ?_ hb'_H
      rw [hLxa'_eq, line_comm b o]
      refine hInter_unique ⟨a', b', hT2.ne_ab, rfl⟩ ⟨o, b, ho.ne_ob, rfl⟩ ?_
        (pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl))
        (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (Set.mem_insert_of_mem _ rfl))
      intro heq
      exact ho.o_not_mem_a'b' (heq ▸ pair_subset_line o b (Set.mem_insert _ _))
    have hA_disj_C : line xX a'X ∩ line yX c'X = ∅ := by
      refine hdisj_X (q := b') ?_ hb'_H
      rw [hLxa'_eq, hLyc'_eq]
      refine hInter_unique ⟨a', b', hT2.ne_ab, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩ ?_
        (pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl))
        (pair_subset_line b' c' (Set.mem_insert _ _))
      intro heq
      exact hT2.not_mem_line_ab (heq ▸ pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl))
    have hB_disj_C : line bX oX ∩ line yX c'X = ∅ := by
      refine hdisj_X (q := b') ?_ hb'_H
      rw [line_comm b o, hLyc'_eq]
      refine hInter_unique ⟨o, b, ho.ne_ob, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩ ?_
        (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (Set.mem_insert_of_mem _ rfl))
        (pair_subset_line b' c' (Set.mem_insert _ _))
      intro heq
      exact ho.o_not_mem_b'c' (heq ▸ pair_subset_line o b (Set.mem_insert _ _))
    have hxb_disj : line xX bX ∩ line a'X oX = ∅ := by
      refine hdisj_X (q := a) ?_ ha_H
      have hxb_ne : x ≠ b := fun h => by
        subst h
        exact Set.eq_empty_iff_forall_notMem.mp hA_disj_B bX
          ⟨pair_subset_line xX a'X (Set.mem_insert _ _),
           pair_subset_line bX oX (Set.mem_insert _ _)⟩
      have hxb_eq : line x b = line a b :=
        line_eq_of_mem hx_ab (pair_subset_line a b (Set.mem_insert_of_mem _ rfl)) hxb_ne
      have ha'o_eq : line a' o = line o a := by
        rw [line_comm, ← ho.2.2.2.2.2.1]
      rw [hxb_eq, ha'o_eq]
      refine hInter_unique ⟨a, b, hT1.ne_ab, rfl⟩ ⟨o, a, ho.ne_oa, rfl⟩ ?_
        (pair_subset_line a b (Set.mem_insert _ _))
        (pair_subset_line o a (Set.mem_insert_of_mem _ rfl))
      intro heq
      exact ho.o_not_mem_ab (heq ▸ pair_subset_line o a (Set.mem_insert _ _))
    have hby_disj : line bX yX ∩ line oX c'X = ∅ := by
      refine hdisj_X (q := c) ?_ hc_H
      have hby_ne : b ≠ y := fun h => by
        subst h
        exact Set.eq_empty_iff_forall_notMem.mp hB_disj_C bX
          ⟨pair_subset_line bX oX (Set.mem_insert _ _),
           pair_subset_line yX c'X (Set.mem_insert _ _)⟩
      have hby_eq : line b y = line b c :=
        line_eq_of_mem (pair_subset_line b c (Set.mem_insert _ _)) hy_bc hby_ne
      rw [hby_eq, ← ho.2.2.2.2.2.2.2.1]
      refine hInter_unique ⟨b, c, hT1.ne_bc, rfl⟩ ⟨o, c, ho.ne_oc, rfl⟩ ?_
        (pair_subset_line b c (Set.mem_insert_of_mem _ rfl))
        (pair_subset_line o c (Set.mem_insert_of_mem _ rfl))
      intro heq
      exact ho.o_not_mem_bc (heq ▸ pair_subset_line o c (Set.mem_insert _ _))
    have hxy_disj : line xX yX ∩ line a'X c'X = ∅ :=
      hThX PX (line xX a'X) (line bX oX) (line yX c'X) hPX_plane
        ⟨xX, a'X, Subtype.coe_ne_coe.mp hxa'_ne, rfl⟩
        ⟨bX, oX, Subtype.coe_ne_coe.mp ho.ne_ob.symm, rfl⟩
        ⟨yX, c'X, Subtype.coe_ne_coe.mp hyc'_ne, rfl⟩
        (hPX_flat xX hxP a'X ha'P) (hPX_flat bX hbP oX hoP) (hPX_flat yX hyP c'X hc'P)
        hA_disj_B hA_disj_C hB_disj_C
        xX (pair_subset_line xX a'X (Set.mem_insert _ _))
        a'X (pair_subset_line xX a'X (Set.mem_insert_of_mem _ rfl))
        bX (pair_subset_line bX oX (Set.mem_insert _ _))
        oX (pair_subset_line bX oX (Set.mem_insert_of_mem _ rfl))
        yX (pair_subset_line yX c'X (Set.mem_insert _ _))
        c'X (pair_subset_line yX c'X (Set.mem_insert_of_mem _ rfl))
        hxb_disj hby_disj
    have hxy_ne : x ≠ y := fun h => by
      subst h
      exact Set.eq_empty_iff_forall_notMem.mp hA_disj_C xX
        ⟨pair_subset_line xX a'X (Set.mem_insert _ _),
         pair_subset_line yX c'X (Set.mem_insert _ _)⟩
    obtain ⟨w, hw_xy, hw_a'c'⟩ := hProj.inter_nonempty_of_subset_plane hP
      ⟨x, y, hxy_ne, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩
      (hP.1 x hxP y hyP) (hP.1 a' ha'P c' hc'P)
    have hw_H : w ∈ H := by
      by_contra hwnotH
      exact Set.eq_empty_iff_forall_notMem.mp hxy_disj ⟨w, trivial, hwnotH⟩ ⟨hw_xy, hw_a'c'⟩
    have hw_ac : w ∈ line a c := hPH_eq ▸ ⟨hP.1 x hxP y hyP hw_xy, hw_H⟩
    have hwz : w = z :=
      Set.mem_singleton_iff.mp (show w ∈ ({z} : Set Y) from hz_eq ▸ ⟨hw_ac, hw_a'c'⟩)
    have hz_xy : z ∈ line x y := hwz ▸ hw_xy
    right
    rw [hx_eq, hy_eq, hz_eq]
    have hT_eq : ({x} ∪ {y} ∪ {z} : Set Y) = {x, y, z} := by
      ext u; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hT_eq]
    have hsub1 : ({x, y} : Set Y) ⊆ {x, y, z} := by intro u hu; rcases hu with rfl | rfl <;> simp
    have hsub2 : ({x, y, z} : Set Y) ⊆ line x y := by
      intro u hu
      rcases hu with rfl | rfl | rfl
      · exact pair_subset_line u y (Set.mem_insert _ _)
      · exact pair_subset_line x u (Set.mem_insert_of_mem _ rfl)
      · exact hz_xy
    have hrk_xy : rank (line x y) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two (line x y)).mp ⟨x, y, hxy_ne, rfl⟩).2
    apply le_antisymm
    · exact (rank_mono hsub2).trans hrk_xy.le
    · rw [← hrk_xy, ← flatHull_pair, rank_flatHull]
      exact rank_mono hsub1

/-- Theorem 11.2.1: A projective liner `Y` is Moufang iff for every hyperplane `H` in `Y`,
the affine liner `Y \ H` is Thalesian. -/
theorem isMoufang_iff_forall_hyperplane_isThalesian (hProj : IsProjective Y) :
    IsMoufang Y ↔ ∀ H : Set Y, IsHyperplane H (Set.univ : Set Y) →
      IsThalesian ((Set.univ \ H : Set Y)) :=
  ⟨fun hM _ hH => isThalesian_sdiff_of_isMoufang_isProjective hProj hM hH,
   isMoufang_of_isProjective_forall_hyperplane_isThalesian hProj⟩

/-- Remark 11.2.2: A projective liner `Y` is Moufang iff it is everywhere Thalesian. -/
theorem isMoufang_iff_isEverywhere_isThalesian (hProj : IsProjective Y) :
    IsMoufang Y ↔ IsEverywhere IsThalesian Y :=
  (isMoufang_iff_forall_hyperplane_isThalesian hProj).trans
    ⟨fun h => ⟨hProj, h⟩, fun h => h.2⟩

end Liner
