import LeanGeom.Liner.Parallelity.Subparallel
import LeanGeom.Liner.Axioms.Proclus
import LeanGeom.Liner.Axioms.Balanced

/-!
# Parallelity in Liners (§6.2)

Formalization of Chapter 6, Section 6.2 (Parallelity):
- Definition 6.2.1 (`IsParallel`)
- Theorem 6.2.2 (`isParallel_tfae`, `isParallel_tfae_finite`)
- Corollary 6.2.3 (`isParallel_singleton`)
- Corollary 6.2.4 (`rank_eq_of_isParallel`)
- Proposition 6.2.5 (`isParallel_iff_eq_of_inter_nonempty`)
- Corollary 6.2.6 (`isParallel_lines_iff`)
- Corollary 6.2.7 (`isParallel_trans_lines_of_isProclus`)
- Proposition 6.2.8 (`isLong_three_of_isKBalanced_two_of_disjoint_parallel_lines`)
- Corollary 6.2.9 (`IsFlatFun.isParallel_image`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 6.2.1.** Two flats `A` and `B` are *parallel* if `A` is subparallel to `B`
and `B` is subparallel to `A`. -/
def IsParallel (A B : Set X) : Prop :=
  IsSubparallel A B ∧ IsSubparallel B A

theorem isParallel_refl (A : Set X) : IsParallel A A :=
  ⟨isSubparallel_of_subset Set.Subset.rfl, isSubparallel_of_subset Set.Subset.rfl⟩

theorem isParallel_symm {A B : Set X} (h : IsParallel A B) : IsParallel B A :=
  ⟨h.2, h.1⟩

/-- **Proposition 6.2.5.** Two intersecting flats in a liner are parallel if and only if
they are equal. -/
theorem isParallel_iff_eq_of_inter_nonempty {A B : Set X} (hA : IsFlat A) (hB : IsFlat B)
    (hAB : (A ∩ B).Nonempty) : IsParallel A B ↔ A = B := by
  constructor
  · intro h
    have hsub1 : A ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB hAB).mp h.1
    have hsub2 : B ⊆ A :=
      (isSubparallel_iff_subset_of_inter_nonempty hA (Set.inter_comm A B ▸ hAB)).mp h.2
    exact Set.Subset.antisymm hsub1 hsub2
  · rintro rfl
    exact isParallel_refl A

/-- **Corollary 6.2.3.** Any two singletons in a liner are parallel. -/
theorem isParallel_singleton (a b : X) : IsParallel ({a} : Set X) {b} := by
  constructor
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert a {b}))
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert b {a}))

/-- **Corollary 6.2.4.** In a `κ`-ranked liner, if `A, B` are parallel flats with
`0 < min (rank A) (rank B)` and `min (rank A) (rank B) < κ`, then `rank A = rank B`. -/
theorem rank_eq_of_isParallel {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hpos : 0 < min (rank A) (rank B))
    (hlt : min (rank A) (rank B) < κ) (hpar : IsParallel A B) : rank A = rank B := by
  have hAne : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, rank_empty] at hpos
    exact lt_irrefl 0 (lt_of_lt_of_le hpos (min_le_left _ _))
  have hBne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, rank_empty] at hpos
    exact lt_irrefl 0 (lt_of_lt_of_le hpos (min_le_right _ _))
  rcases le_total (rank A) (rank B) with hle | hle
  · have hArk : rank A < κ := by rwa [min_eq_left hle] at hlt
    exact le_antisymm hle (rank_le_of_isSubparallel hX hB hA hArk hpar.2 hAne)
  · have hBrk : rank B < κ := by rwa [min_eq_right hle] at hlt
    exact le_antisymm (rank_le_of_isSubparallel hX hA hB hBrk hpar.1 hBne) hle

/-- **Theorem 6.2.2 (1)–(3).** In a `κ`-ranked liner, for nonempty flats `A, B` with
`max (rank A) (rank B) < κ`, conditions (1)–(3) are equivalent. -/
theorem isParallel_tfae {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmax : max (rank A) (rank B) < κ) :
    List.TFAE [
      IsParallel A B,
      A = B ∨ (∃ a ∈ A, A ⊆ flatHull (insert a B) \ B) ∧
        (∃ b ∈ B, B ⊆ flatHull (insert b A) \ A),
      A = B ∨ (A ∩ B = ∅ ∧ relRank B A = 1 ∧ relRank A B = 1)
    ] := by
  have hArk : rank A < κ := lt_of_le_of_lt (le_max_left _ _) hmax
  have hBrk : rank B < κ := lt_of_le_of_lt (le_max_right _ _) hmax
  have hAB := isSubparallel_tfae (A := A) hX hB hBrk
  have hBA := isSubparallel_tfae (A := B) hX hA hArk
  tfae_have 1 → 2 := by
    intro hpar
    have h1 := (hAB.out 1 2).mp hpar.1
    have h2 := (hBA.out 1 2).mp hpar.2
    rcases h1 with hsub1 | hex1
    · left
      exact (isParallel_iff_eq_of_inter_nonempty hA hB
        (let ⟨a, ha⟩ := hAne; ⟨a, ha, hsub1 ha⟩)).mp hpar
    · rcases h2 with hsub2 | hex2
      · left
        exact (isParallel_iff_eq_of_inter_nonempty hA hB
          (let ⟨b, hb⟩ := hBne; ⟨b, hsub2 hb, hb⟩)).mp hpar
      · exact Or.inr ⟨hex1, hex2⟩
  tfae_have 2 → 3 := by
    rintro (rfl | ⟨hex1, hex2⟩)
    · exact Or.inl rfl
    · have h31 := (hAB.out 2 3).mp (Or.inr hex1)
      have h32 := (hBA.out 2 3).mp (Or.inr hex2)
      rcases h31 with hsub1 | ⟨hdisj, hr1⟩
      · rcases hex1 with ⟨a, ha, hsub⟩
        exact absurd (hsub1 ha) (hsub ha).2
      · rcases h32 with hsub2 | ⟨_, hr2⟩
        · rcases hex2 with ⟨b, hb, hsub⟩
          exact absurd (hsub2 hb) (hsub hb).2
        · exact Or.inr ⟨hdisj, hr1, hr2⟩
  tfae_have 3 → 1 := by
    rintro (rfl | ⟨hdisj, hr1, hr2⟩)
    · exact isParallel_refl A
    · constructor
      · have hiff := hAB.out 1 3
        rw [hiff]
        exact Or.inr ⟨hdisj, hr1⟩
      · have hiff := hBA.out 1 3
        rw [hiff]
        exact Or.inr ⟨by rwa [Set.inter_comm], hr2⟩
  tfae_finish

/-- **Theorem 6.2.2 (1)–(4) (finite rank case).** If `min (rank A) (rank B) < ℵ₀`,
then (1)–(3) are also equivalent to (4). -/
theorem isParallel_tfae_finite {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmax : max (rank A) (rank B) < κ) (hmin : min (rank A) (rank B) < Cardinal.aleph0) :
    List.TFAE [
      IsParallel A B,
      A = B ∨ (∃ a ∈ A, A ⊆ flatHull (insert a B) \ B) ∧
        (∃ b ∈ B, B ⊆ flatHull (insert b A) \ A),
      A = B ∨ (A ∩ B = ∅ ∧ relRank B A = 1 ∧ relRank A B = 1),
      A = B ∨ (A ∩ B = ∅ ∧ rank A + 1 = rank (A ∪ B) ∧ rank (A ∪ B) = rank B + 1)
    ] := by
  have hArk : rank A < κ := lt_of_le_of_lt (le_max_left _ _) hmax
  have hBrk : rank B < κ := lt_of_le_of_lt (le_max_right _ _) hmax
  have h123 := isParallel_tfae hX hA hB hAne hBne hmax
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 3 → 4 := by
    rintro (rfl | ⟨hdisj, hr1, hr2⟩)
    · exact Or.inl rfl
    · right
      have h41 := isSubparallel_cond3_imp_cond4 hX hBrk (Or.inr ⟨hdisj, hr1⟩)
      have h42 := isSubparallel_cond3_imp_cond4 hX hArk
        (Or.inr ⟨by rwa [Set.inter_comm], hr2⟩)
      rcases h41 with hsub1 | ⟨_, heq1⟩
      · obtain ⟨a, ha⟩ := hAne
        exact absurd (hdisj ▸ ⟨ha, hsub1 ha⟩) (Set.notMem_empty a)
      · rcases h42 with hsub2 | ⟨_, heq2⟩
        · obtain ⟨b, hb⟩ := hBne
          exact absurd (hdisj ▸ ⟨hsub2 hb, hb⟩) (Set.notMem_empty b)
        · rw [Set.union_comm] at heq2
          exact ⟨hdisj, heq2.symm, heq1⟩
  tfae_have 4 → 1 := by
    rintro (rfl | ⟨hdisj, h1, h2⟩)
    · exact isParallel_refl A
    · have hAfin : rank A < Cardinal.aleph0 := by
        rcases min_cases (rank A) (rank B) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rwa [hm] at hmin
        · have hBfin : rank B < Cardinal.aleph0 := by rwa [hm] at hmin
          have hABfin : rank (A ∪ B) < Cardinal.aleph0 :=
            h2 ▸ Cardinal.add_lt_aleph0 hBfin Cardinal.one_lt_aleph0
          exact lt_of_le_of_lt (rank_mono Set.subset_union_left) hABfin
      have hBfin : rank B < Cardinal.aleph0 := by
        have hABfin : rank (A ∪ B) < Cardinal.aleph0 :=
          h1 ▸ Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0
        exact lt_of_le_of_lt (rank_mono Set.subset_union_right) hABfin
      have hAB := (isSubparallel_tfae_finite (A := A) hX hB hBrk hBfin).out 1 4
      have hBA := (isSubparallel_tfae_finite (A := B) hX hA hArk hAfin).out 1 4
      exact ⟨hAB.mpr (Or.inr ⟨hdisj, h2⟩),
        hBA.mpr (Or.inr ⟨by rwa [Set.inter_comm], by rw [Set.union_comm, ← h1]⟩)⟩
  tfae_finish

/-- **Corollary 6.2.6.** Two lines `L, Λ` in a 3-ranked liner are parallel if and only if
`rank (L ∪ Λ) ≤ 3` and either `L = Λ` or `L ∩ Λ = ∅`. -/
theorem isParallel_lines_iff (h3 : IsKRanked X 3) {L Λ : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) :
    IsParallel L Λ ↔ rank (L ∪ Λ) ≤ 3 ∧ (L = Λ ∨ L ∩ Λ = ∅) := by
  have hLf : IsFlat L := isFlat_of_isLine hL
  have hΛf : IsFlat Λ := isFlat_of_isLine hΛ
  have hLrk : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
  have hΛrk : rank Λ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2
  have hLne : L.Nonempty := let ⟨a, ha, _⟩ := hL.exists_two_ne; ⟨a, ha⟩
  have hΛne : Λ.Nonempty := let ⟨a, ha, _⟩ := hΛ.exists_two_ne; ⟨a, ha⟩
  have hmax : max (rank L) (rank Λ) < 3 := by
    rw [hLrk, hΛrk, max_self]; norm_num
  have hmin : min (rank L) (rank Λ) < Cardinal.aleph0 := by
    rw [hLrk, hΛrk, min_self]
    simp
  have hiff := (isParallel_tfae_finite h3 hLf hΛf hLne hΛne hmax hmin).out 1 4
  rw [hiff]
  constructor
  · rintro (rfl | ⟨hdisj, _, h2⟩)
    · refine ⟨?_, Or.inl rfl⟩
      rw [Set.union_self, hLrk]
      norm_num
    · refine ⟨?_, Or.inr hdisj⟩
      rw [h2, hΛrk]
      norm_num
  · rintro ⟨hrk, rfl | hdisj⟩
    · exact Or.inl rfl
    · right
      have hgt : (2 : Cardinal.{u}) < rank (L ∪ Λ) := by
        by_contra hle
        rw [not_lt] at hle
        have heq : rank L = rank (flatHull (L ∪ Λ)) := by
          rw [rank_flatHull]
          exact le_antisymm (rank_mono Set.subset_union_left) (hLrk ▸ hle)
        have hLeq : L = flatHull (L ∪ Λ) := h3 L (flatHull (L ∪ Λ)) hLf (isFlat_flatHull _)
          (Set.subset_union_left.trans (subset_flatHull _)) heq
          (by rw [hLrk]; simp)
          (by rw [hLrk]; norm_num)
        obtain ⟨b, hb⟩ := hΛne
        exact Set.notMem_empty b (hdisj ▸ ⟨hLeq ▸ subset_flatHull _ (Or.inr hb), hb⟩)
      have h3eq : rank (L ∪ Λ) = 3 :=
        cardinal_eq_succ_of_lt_of_le (n := 2) hgt hrk
      refine ⟨hdisj, ?_, ?_⟩
      · rw [hLrk, h3eq]; norm_num
      · rw [hΛrk, h3eq]; norm_num

/-- **Corollary 6.2.7.** Let `A, B, C` be three lines in a Proclus liner.
If `IsParallel A B`, `IsParallel B C`, and `rank (A ∪ C) ≤ 3`, then `IsParallel A C`. -/
theorem isParallel_trans_lines_of_isProclus (hP : IsProclus X) {A B C : Set X}
    (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : IsParallel A B) (hBC : IsParallel B C) (hAC : rank (A ∪ C) ≤ 3) :
    IsParallel A C := by
  have h3 : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hP)).1
  have hAf := isFlat_of_isLine hA
  have hBf := isFlat_of_isLine hB
  have hCf := isFlat_of_isLine hC
  by_cases hABi : (A ∩ B).Nonempty
  · rw [(isParallel_iff_eq_of_inter_nonempty hAf hBf hABi).mp hAB]
    exact hBC
  · by_cases hBCi : (B ∩ C).Nonempty
    · rw [← (isParallel_iff_eq_of_inter_nonempty hBf hCf hBCi).mp hBC]
      exact hAB
    · rw [Set.not_nonempty_iff_eq_empty] at hABi hBCi
      by_cases hACi : (A ∩ C).Nonempty
      · obtain ⟨x, hxA, hxC⟩ := hACi
        have hxB : x ∉ B := fun hxB => Set.notMem_empty x (hABi ▸ ⟨hxA, hxB⟩)
        have hPl : IsPlane (flatHull (insert x B)) := isPlane_flatHull_insert hB hxB
        have hBsub : B ⊆ flatHull (insert x B) :=
          (Set.subset_insert x B).trans (subset_flatHull _)
        have hA_mem : A ∈ parallelLines (flatHull (insert x B)) B x :=
          ⟨hA, hxA, fun y hy => ⟨hAB.1 x hxA hy,
            fun hyB => Set.notMem_empty y (hABi ▸ ⟨hy, hyB⟩)⟩⟩
        have hC_mem : C ∈ parallelLines (flatHull (insert x B)) B x :=
          ⟨hC, hxC, fun y hy => ⟨hBC.2 x hxC hy,
            fun hyB => Set.notMem_empty y (hBCi ▸ ⟨hyB, hy⟩)⟩⟩
        have hEq : A = C := hP _ B hPl hB hBsub x
          ⟨subset_flatHull _ (Set.mem_insert x B), hxB⟩ hA_mem hC_mem
        exact hEq ▸ isParallel_refl A
      · rw [Set.not_nonempty_iff_eq_empty] at hACi
        exact (isParallel_lines_iff h3 hA hC).mpr ⟨hAC, Or.inr hACi⟩

/-- **Proposition 6.2.8** (strengthened). If a 2-balanced liner contains two disjoint sets `A, B`
with `2 ≤ #A` and `IsSubparallel A B`, then it is 3-long. -/
theorem isLong_three_of_isKBalanced_two_of_disjoint_isSubparallel (h2 : IsKBalanced X 2)
    {A B : Set X} (hA : 2 ≤ #A) (hdisj : A ∩ B = ∅) (hsub : IsSubparallel A B) :
    IsLong X 3 := by
  by_contra hnot3
  have hall : ∀ a b : X, line a b = {a, b} :=
    line_eq_pair_of_isKBalanced_two_of_not_isLong_three h2 hnot3
  obtain ⟨x, hxA, y, hyA, hxy⟩ := exists_pair_ne_of_two_le_mk hA
  have hflat : IsFlat (insert x B) := isFlat_of_forall_line_eq_pair hall (insert x B)
  have hy_in : y ∈ insert x B := by
    have hAB : A ⊆ flatHull (insert x B) := hsub x hxA
    rw [flatHull_eq_self hflat] at hAB
    exact hAB hyA
  rcases Set.mem_insert_iff.mp hy_in with rfl | hyB
  · exact hxy rfl
  · exact Set.notMem_empty y (hdisj ▸ ⟨hyA, hyB⟩)

/-- **Corollary 6.2.9.** If `f : X → Y` is a flat function between liners and `A, B` are
parallel flats in `X`, then `f '' A` and `f '' B` are parallel. -/
theorem IsFlatFun.isParallel_image {Y : Type u} [Liner Y] {f : X → Y} (hf : IsFlatFun f)
    {A B : Set X} (hpar : IsParallel A B) :
    IsParallel (f '' A) (f '' B) :=
  ⟨hf.isSubparallel_image hpar.1, hf.isSubparallel_image hpar.2⟩

end Liner
