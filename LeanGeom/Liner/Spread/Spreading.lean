import LeanGeom.Liner.Spread.BolyaiLines
import LeanGeom.Liner.Parallelity.Proaffine
import LeanGeom.Liner.Parallelity.Affine

/-!
# Spreading Lines in Liners (Chapter 7, §7.4)

This file defines spreads of lines and spreading lines (Definition 7.4.1) and establishes:
- Characterization of spreads via covering and pairwise disjointness (Exercise 7.4.2).
- Equivalence of spreading, Bolyai, and `⋃₀ parallelClass L = univ` in proaffine regular
  liners (Theorem 7.4.3).
- A liner is regular and Playfair iff it is 3-ranked and every line is spreading
  (Theorem 7.4.4).
- Parallel classes of two spreading lines are either equal or disjoint (Remark 7.4.5).
- In a 3-ranked liner with a spreading line `L`, every line `Λ ∉ parallelClass L` is
  3-long (Proposition 7.4.6).

Exercise 7.4.7 (a 6-point Proclus plane with a 2-point spreading line) is a concrete
example and belongs in `LeanGeom/Exercises/`.
-/

universe u

namespace Liner

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- **Definition 7.4.1 (1).** A family `𝒮` of lines in `X` is a *spread of lines* if every
point `x : X` belongs to a unique line `L ∈ 𝒮`. -/
def IsSpread (𝒮 : Set (Set X)) : Prop :=
  (∀ L ∈ 𝒮, IsLine L) ∧ ∀ x : X, ∃! L : Set X, L ∈ 𝒮 ∧ x ∈ L

/-- **Definition 7.4.1 (2).** The parallel class `L_‖` of a line `L` in `X`. -/
def parallelClass (L : Set X) : Set (Set X) :=
  {Λ : Set X | IsLine Λ ∧ IsParallel Λ L}

/-- **Definition 7.4.1 (3).** A line `L` in `X` is *spreading* if `parallelClass L` is a
spread of lines in `X` and `parallelClass L = parallelClass Λ` for every `Λ ∈ parallelClass L`. -/
def IsSpreadingLine (L : Set X) : Prop :=
  IsLine L ∧ IsSpread (parallelClass L) ∧ ∀ Λ ∈ parallelClass L, parallelClass L = parallelClass Λ

theorem mem_parallelClass_self {L : Set X} (hL : IsLine L) : L ∈ parallelClass L :=
  ⟨hL, isParallel_refl L⟩

/-- **Exercise 7.4.2.** A family of lines `𝒮` in `X` is a spread iff `⋃₀ 𝒮 = univ` and any
two distinct lines in `𝒮` are disjoint. -/
theorem isSpread_iff_sUnion_eq_univ_and_pairwiseDisjoint {𝒮 : Set (Set X)}
    (h𝒮 : ∀ L ∈ 𝒮, IsLine L) :
    IsSpread 𝒮 ↔ ⋃₀ 𝒮 = Set.univ ∧ 𝒮.PairwiseDisjoint id := by
  constructor
  · rintro ⟨_, huniq⟩
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      obtain ⟨L, ⟨hL, hxL⟩, _⟩ := huniq x
      exact ⟨L, hL, hxL⟩
    · intro L₁ hL₁ L₂ hL₂ hne
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ => hne ?_
      obtain ⟨L, _, hu⟩ := huniq x
      exact (hu L₁ ⟨hL₁, hx₁⟩).trans (hu L₂ ⟨hL₂, hx₂⟩).symm
  · rintro ⟨hcov, hdisj⟩
    refine ⟨h𝒮, fun x => ?_⟩
    have hx : x ∈ ⋃₀ 𝒮 := hcov ▸ Set.mem_univ x
    obtain ⟨L, hL, hxL⟩ := Set.mem_sUnion.mp hx
    refine ⟨L, ⟨hL, hxL⟩, fun Λ ⟨hΛ, hxΛ⟩ => ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hΛ hL hne) hxΛ hxL

/-- **Theorem 7.4.3.** For a line `L` in a proaffine regular liner `X`, being spreading,
being Bolyai, and having `⋃₀ parallelClass L = univ` are equivalent. -/
theorem spreadingLine_tfae (hPA : IsProaffine X) (hReg : IsRegular X) {L : Set X}
    (hL : IsLine L) :
    List.TFAE [IsSpreadingLine L, IsBolyaiLine L, ⋃₀ parallelClass L = Set.univ] := by
  have hProreg : IsProregular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).1
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProregular hProreg).1
  have h3rk : IsKRanked X 3 := hRk.isKRanked 3
  tfae_have 1 → 2 := by
    rintro ⟨_, ⟨_, huniq⟩, _⟩
    refine ⟨hL, fun x hxL => ?_⟩
    obtain ⟨Lx, ⟨⟨hLx_line, hLx_par⟩, hxLx⟩, _⟩ := huniq x
    refine ⟨Lx, hLx_line, hxLx, fun z hz => ⟨hLx_par.1 x hxLx hz, fun hzL => ?_⟩⟩
    have heq : Lx = L := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_line)
      (isFlat_of_isLine hL) ⟨z, hz, hzL⟩).mp hLx_par
    exact hxL (heq ▸ hxLx)
  tfae_have 2 → 3 := by
    rintro ⟨_, hB⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
    by_cases hxL : x ∈ L
    · exact ⟨L, mem_parallelClass_self hL, hxL⟩
    · obtain ⟨Lx, hLx_line, hxLx, hLx_sub⟩ := hB x hxL
      have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hxL
      have hU : Lx ∪ L ⊆ flatHull (insert x L) :=
        Set.union_subset (fun z hz => (hLx_sub hz).1)
          (Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _))
      have hdisj : Lx ∩ L = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hzLx => (hLx_sub hzLx).2
      have hpar : IsParallel Lx L :=
        (isParallel_lines_iff h3rk hLx_line hL).mpr ⟨hP.2 ▸ rank_mono hU, Or.inr hdisj⟩
      exact ⟨Lx, ⟨hLx_line, hpar⟩, hxLx⟩
  tfae_have 3 → 1 := by
    intro hcov
    refine ⟨hL, ⟨fun _ h => h.1, fun x => ?_⟩, fun Λ ⟨hΛ_line, hΛ_par⟩ => ?_⟩
    · have hx : x ∈ ⋃₀ parallelClass L := hcov ▸ Set.mem_univ x
      obtain ⟨Lx, hLx_mem, hxLx⟩ := Set.mem_sUnion.mp hx
      refine ⟨Lx, ⟨hLx_mem, hxLx⟩, fun Lx' ⟨hLx'_mem, hxLx'⟩ => ?_⟩
      have hpar : IsParallel Lx' Lx :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hLx'_mem.1 hL hLx_mem.1 hLx'_mem.2 (isParallel_symm hLx_mem.2)
      exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx'_mem.1)
        (isFlat_of_isLine hLx_mem.1) ⟨x, hxLx', hxLx⟩).mp hpar
    · ext M
      constructor
      · rintro ⟨hM_line, hM_par⟩
        exact ⟨hM_line, isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hM_line hL hΛ_line hM_par (isParallel_symm hΛ_par)⟩
      · rintro ⟨hM_line, hM_par⟩
        exact ⟨hM_line, isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hM_line hΛ_line hL hM_par hΛ_par⟩
  tfae_finish

/-- **Theorem 7.4.4.** A liner `X` is regular and Playfair iff `X` is 3-ranked and every
line in `X` is spreading. -/
theorem isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine :
    (IsRegular X ∧ IsPlayfair X) ↔
      IsKRanked X 3 ∧ ∀ L : Set X, IsLine L → IsSpreadingLine L := by
  constructor
  · rintro ⟨hReg, hPlay⟩
    have hProreg : IsProregular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).1
    have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProregular hProreg).1
    have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isPlayfair hPlay)
    refine ⟨hRk.isKRanked 3, fun L hL => ?_⟩
    have hB : IsBolyaiLine L :=
      isBolyai_iff_forall_isBolyaiLine.mp (isBolyai_of_isPlayfair hPlay) L hL
    have hiff : IsBolyaiLine L ↔ IsSpreadingLine L :=
      (spreadingLine_tfae hPA hReg hL).out 2 1
    exact hiff.mp hB
  · rintro ⟨h3rk, hsp⟩
    have hPlay : IsPlayfair X := by
      intro P L hP hL hLP x ⟨hxP, hxL⟩
      obtain ⟨_, ⟨_, huniq⟩, _⟩ := hsp L hL
      obtain ⟨Lx, ⟨⟨hLx_line, hLx_par⟩, hxLx⟩, hLx_uniq⟩ := huniq x
      have hLx_mem : Lx ∈ parallelLines P L x := by
        refine ⟨hLx_line, hxLx, fun z hz => ⟨?_, fun hzL => ?_⟩⟩
        · exact flatHull_minimal hP.1 (Set.insert_subset hxP hLP) (hLx_par.1 x hxLx hz)
        · have heq : Lx = L := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLx_line)
            (isFlat_of_isLine hL) ⟨z, hz, hzL⟩).mp hLx_par
          exact hxL (heq ▸ hxLx)
      refine ⟨Lx, hLx_mem, fun Λ hΛ => ?_⟩
      have hU : Λ ∪ L ⊆ P := Set.union_subset (fun z hz => (hΛ.2.2 hz).1) hLP
      have hdisj : Λ ∩ L = ∅ := parallelLines.inter_eq_empty hΛ
      have hpar : IsParallel Λ L :=
        (isParallel_lines_iff h3rk hΛ.1 hL).mpr ⟨hP.2 ▸ rank_mono hU, Or.inr hdisj⟩
      exact hLx_uniq Λ ⟨⟨hΛ.1, hpar⟩, hΛ.2.1⟩
    have hReg : IsRegular X := by
      refine ((isPlayfair_and_isRegular_iff X).mpr ⟨isBolyai_of_isPlayfair hPlay, h3rk, ?_⟩).2
      intro A B C hA hB hC hAB hBC
      have hspB : IsSpreadingLine B := hsp B hB
      have hA_mem : A ∈ parallelClass B := ⟨hA, hAB⟩
      have hC_mem : C ∈ parallelClass B := ⟨hC, isParallel_symm hBC⟩
      have hC_in_A : C ∈ parallelClass A := (hspB.2.2 A hA_mem) ▸ hC_mem
      exact isParallel_symm hC_in_A.2
    exact ⟨hReg, hPlay⟩

/-- **Remark 7.4.5.** For any two spreading lines `A, B`, their parallel classes either
coincide or are disjoint. -/
theorem parallelClass_eq_or_disjoint {A B : Set X} (hA : IsSpreadingLine A)
    (hB : IsSpreadingLine B) :
    parallelClass A = parallelClass B ∨ Disjoint (parallelClass A) (parallelClass B) := by
  by_cases h : (parallelClass A ∩ parallelClass B).Nonempty
  · obtain ⟨L, hLA, hLB⟩ := h
    exact Or.inl ((hA.2.2 L hLA).trans (hB.2.2 L hLB).symm)
  · rw [Set.not_nonempty_iff_eq_empty] at h
    exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr h)

/-- **Proposition 7.4.6.** If `L` is a spreading line in a 3-ranked liner `X`, then every
line `Λ ∉ parallelClass L` is 3-long. -/
theorem three_le_mk_of_not_mem_parallelClass (h3rk : IsKRanked X 3) {L Λ : Set X}
    (hL : IsSpreadingLine L) (hΛ : IsLine Λ) (hnot : Λ ∉ parallelClass L) :
    (3 : Cardinal.{u}) ≤ #Λ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, y, hxy, hΛ_eq⟩ := exists_pair_eq_of_two_le_mk_lt_three hΛ.two_le_mk hlt
  obtain ⟨Lx, ⟨⟨hLx_line, hLx_par⟩, hxLx⟩, hLx_uniq⟩ := hL.2.1.2 x
  obtain ⟨Ly, ⟨⟨hLy_line, hLy_par⟩, hyLy⟩, hLy_uniq⟩ := hL.2.1.2 y
  have hLx_ne_Ly : Lx ≠ Ly := by
    rintro rfl
    have hΛ_eq_Lx : Λ = Lx := hΛ.eq_of_mem_two hLx_line
      (hΛ_eq ▸ Set.mem_insert x {y}) (hΛ_eq ▸ Set.mem_insert_of_mem x rfl) hxLx hyLy hxy
    exact hnot (hΛ_eq_Lx ▸ ⟨hLx_line, hLx_par⟩)
  have hLx_disj_Ly : Disjoint Lx Ly := by
    refine Set.disjoint_left.mpr fun w hw1 hw2 => hLx_ne_Ly ?_
    obtain ⟨M, _, hM⟩ := hL.2.1.2 w
    exact (hM Lx ⟨⟨hLx_line, hLx_par⟩, hw1⟩).trans (hM Ly ⟨⟨hLy_line, hLy_par⟩, hw2⟩).symm
  have hyLx : y ∉ Lx := Set.disjoint_right.mp hLx_disj_Ly hyLy
  have hLy_par_Lx : IsParallel Ly Lx := by
    have hLy_in : Ly ∈ parallelClass Lx :=
      (hL.2.2 Lx ⟨hLx_line, hLx_par⟩) ▸ ⟨hLy_line, hLy_par⟩
    exact hLy_in.2
  -- Show there exists `u ∈ Lx` such that `line u y ≠ {u, y}`:
  have hu_ex : ∃ u ∈ Lx, line u y ≠ {u, y} := by
    by_contra hall
    push Not at hall
    have hflat : IsFlat (insert y Lx) := isFlat_insert_of_line_eq_pair (isFlat_of_isLine hLx_line)
      (fun a ha => by rw [hall a ha])
    have hLy_sub : Ly ⊆ insert y Lx := by
      have h1 : Ly ⊆ flatHull (insert y Lx) := hLy_par_Lx.1 y hyLy
      rwa [flatHull_eq_self hflat] at h1
    obtain ⟨w, hwLy, hwy⟩ := hLy_line.exists_ne y
    rcases hLy_sub hwLy with rfl | hwLx
    · exact hwy rfl
    · exact Set.disjoint_left.mp hLx_disj_Ly hwLx hwLy
  obtain ⟨u, huLx, huy_ne⟩ := hu_ex
  obtain ⟨v, hv_uy, hvu, hvy⟩ := exists_third_point_of_line_ne_pair huy_ne
  obtain ⟨Lv, ⟨⟨hLv_line, hLv_par⟩, hvLv⟩, _⟩ := hL.2.1.2 v
  have hLv_ne_Lx : Lv ≠ Lx := by
    rintro rfl
    have hy_in : y ∈ Lv := (isFlat_of_isLine hLv_line) u huLx v hvLv
      (mem_line_right_of_mem hv_uy hvu.symm)
    exact hyLx hy_in
  have hLv_ne_Ly : Lv ≠ Ly := by
    rintro rfl
    have hu_in : u ∈ Lv := (isFlat_of_isLine hLv_line) v hvLv y hyLy
      (mem_line_left_of_mem' hv_uy hvy)
    exact Set.disjoint_left.mp hLx_disj_Ly huLx hu_in
  have hLv_disj_Lx : Disjoint Lv Lx := by
    refine Set.disjoint_left.mpr fun w hw1 hw2 => hLv_ne_Lx ?_
    obtain ⟨M, _, hM⟩ := hL.2.1.2 w
    exact (hM Lv ⟨⟨hLv_line, hLv_par⟩, hw1⟩).trans (hM Lx ⟨⟨hLx_line, hLx_par⟩, hw2⟩).symm
  have hLv_disj_Ly : Disjoint Lv Ly := by
    refine Set.disjoint_left.mpr fun w hw1 hw2 => hLv_ne_Ly ?_
    obtain ⟨M, _, hM⟩ := hL.2.1.2 w
    exact (hM Lv ⟨⟨hLv_line, hLv_par⟩, hw1⟩).trans (hM Ly ⟨⟨hLy_line, hLy_par⟩, hw2⟩).symm
  have hLv_par_Lx : IsParallel Lv Lx := by
    have hLv_in : Lv ∈ parallelClass Lx :=
      (hL.2.2 Lx ⟨hLx_line, hLx_par⟩) ▸ ⟨hLv_line, hLv_par⟩
    exact hLv_in.2
  set P := flatHull (insert y Lx)
  have hP : IsPlane P := isPlane_flatHull_insert hLx_line hyLx
  have hvP : v ∈ P := hP.1 u (subset_flatHull _ (Set.mem_insert_of_mem y huLx))
    y (subset_flatHull _ (Set.mem_insert y Lx)) hv_uy
  have hLv_sub_P : Lv ⊆ P :=
    Set.Subset.trans (hLv_par_Lx.1 v hvLv)
      (flatHull_minimal hP.1 (Set.insert_subset hvP
        (Set.Subset.trans (Set.subset_insert y Lx) (subset_flatHull _))))
  have hΛ_sub_P : Λ ⊆ P := by
    rw [hΛ_eq]
    refine Set.insert_subset (subset_flatHull _ (Set.mem_insert_of_mem y hxLx)) ?_
    exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert y Lx))
  have hΛ_disj_Lv : Λ ∩ Lv = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hwΛ hwLv
    rw [hΛ_eq] at hwΛ
    rcases hwΛ with rfl | rfl
    · exact Set.disjoint_left.mp hLv_disj_Lx hwLv hxLx
    · exact Set.disjoint_left.mp hLv_disj_Ly hwLv hyLy
  have hΛ_par_Lv : IsParallel Λ Lv :=
    (isParallel_lines_iff h3rk hΛ hLv_line).mpr
      ⟨hP.2 ▸ rank_mono (Set.union_subset hΛ_sub_P hLv_sub_P), Or.inr hΛ_disj_Lv⟩
  have hΛ_in : Λ ∈ parallelClass L :=
    (hL.2.2 Lv ⟨hLv_line, hLv_par⟩).symm ▸ ⟨hΛ, hΛ_par_Lv⟩
  exact hnot hΛ_in

end Liner
