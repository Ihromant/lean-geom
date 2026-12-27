import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Modularity

/-!
# Reguli in Liners (Chapter 22, §22.1)

This file defines skew families of lines, the coplanar-line family `ℱ^±` (`coplanarLines`),
and reguli (`IsRegulus`), and proves Lemma 22.1.1 and Proposition 22.1.2.
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-- A family of lines `ℱ` is *skew* if every element of `ℱ` is a line and any two distinct
lines in `ℱ` are skew (§22.1). -/
def IsSkewFamily (ℱ : Set (Set X)) : Prop :=
  (∀ L ∈ ℱ, IsLine L) ∧ ∀ L ∈ ℱ, ∀ Λ ∈ ℱ, L ≠ Λ → Skew L Λ

/-- Given a family of lines `ℱ`, `coplanarLines ℱ` (denoted `ℱ^±` in the book) is the family
of all lines coplanar with every line in `ℱ` (§22.1). -/
def coplanarLines (ℱ : Set (Set X)) : Set (Set X) :=
  {L : Set X | IsLine L ∧ ∀ F ∈ ℱ, rank (F ∪ L) ≤ 3}

/-- Helper: the union of two lines has rank at most `4`. -/
lemma rank_union_lines_le_four {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) :
    rank (L ∪ Λ) ≤ 4 := by
  rcases hL with ⟨a, b, _, rfl⟩
  rcases hΛ with ⟨c, d, _, rfl⟩
  have hsub : line a b ∪ line c d ⊆ flatHull ({a, b, c, d} : Set X) := by
    intro z hz
    have hF := isFlat_flatHull ({a, b, c, d} : Set X)
    rcases hz with hz | hz
    · exact hF a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)) hz
    · exact hF c (subset_flatHull _ (by simp)) d (subset_flatHull _ (by simp)) hz
  exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_quad_le_four a b c d)

/-- Helper: two distinct lines with `rank (L ∪ Λ) ≤ 3` span a plane. -/
lemma isPlane_flatHull_union_of_ne_of_rank_le_three {L Λ : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) (hne : L ≠ Λ) (hrk : rank (L ∪ Λ) ≤ 3) :
    IsPlane (flatHull (L ∪ Λ)) := by
  refine ⟨isFlat_flatHull _, le_antisymm ?_ ?_⟩
  · rw [rank_flatHull]; exact hrk
  · obtain ⟨y, hyΛ, hyL⟩ := hΛ.exists_mem_not_mem_of_ne hL hne.symm
    have hP := isPlane_flatHull_insert hL hyL
    have hsub : flatHull (insert y L) ⊆ flatHull (L ∪ Λ) :=
      flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
        (subset_flatHull _ (Or.inr hyΛ))
        (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
    calc (3 : Cardinal.{u}) = rank (flatHull (insert y L)) := hP.2.symm
      _ ≤ rank (flatHull (L ∪ Λ)) := rank_mono hsub

/-- Helper: a line `L` and a distinct line `Λ` sharing a point have `rank (L ∪ Λ) ≤ 3`. -/
lemma rank_union_le_three_of_inter_nonempty {L Λ : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) (hinter : (L ∩ Λ).Nonempty) :
    rank (L ∪ Λ) ≤ 3 := by
  by_cases hne : L = Λ
  · subst hne
    rw [Set.union_self, (isLine_iff_isFlat_and_rank_eq_two L).mp hL |>.2]
    norm_num
  · have hP := (Concurrent.of_inter_nonempty_ne hL hΛ hne hinter).isPlane_flatHull_union
    rw [← rank_flatHull, hP.2]

/-- Helper: a line `L` and a point `x ∉ L` give a plane `flatHull (insert x L)` whose rank is `3`;
if `L` and `Λ` are coplanar and `x ∈ Λ \ L`,
then in a 3-ranked liner `Λ ⊆ flatHull (insert x L)`. -/
lemma subset_flatHull_insert_of_coplanar (h3rk : IsKRanked X 3) {L Λ : Set X}
    (hL : IsLine L) (hrk : rank (L ∪ Λ) ≤ 3) {x : X} (hxΛ : x ∈ Λ) (hxL : x ∉ L) :
    Λ ⊆ flatHull (insert x L) := by
  have hP := isPlane_flatHull_insert hL hxL
  have hsub : flatHull (insert x L) ⊆ flatHull (L ∪ Λ) :=
    flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
      (subset_flatHull _ (Or.inr hxΛ))
      (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
  have hrk_eq : rank (flatHull (insert x L)) = rank (flatHull (L ∪ Λ)) :=
    le_antisymm (rank_mono hsub) (by rw [rank_flatHull, hP.2]; exact hrk)
  have heq : flatHull (insert x L) = flatHull (L ∪ Λ) :=
    h3rk _ _ hP.1 (isFlat_flatHull _) hsub hrk_eq
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
  rw [heq]
  exact Set.Subset.trans Set.subset_union_right (subset_flatHull _)

/-- **Lemma 22.1.1**: For skew lines `A, B` in a weakly modular liner `X` and every point
`x ∈ flatHull (A ∪ B)`, there exists a line `L ∈ {A, B}^±` such that `x ∈ L`. -/
lemma exists_coplanar_line_of_skew (hWM : IsWeaklyModular X) {A B : Set X}
    (hAB : Skew A B) {x : X} (hx : x ∈ flatHull (A ∪ B)) :
    ∃ L ∈ coplanarLines ({A, B} : Set (Set X)), x ∈ L := by
  have hA : IsLine A := hAB.1
  have hB : IsLine B := hAB.2.1
  have hdisj : Disjoint A B := disjoint_of_skew hAB
  by_cases hxA : x ∈ A
  · obtain ⟨y, hyB, _, _, _⟩ := hB.exists_two_ne
    have hxy : x ≠ y := fun h => Set.disjoint_left.mp hdisj hxA (h ▸ hyB)
    have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    refine ⟨line x y, ⟨hL, ?_⟩, refl_left x y⟩
    intro F hF
    rcases hF with rfl | rfl
    · exact rank_union_le_three_of_inter_nonempty hA hL ⟨x, hxA, refl_left x y⟩
    · exact rank_union_le_three_of_inter_nonempty hB hL ⟨y, hyB, refl_right x y⟩
  · by_cases hxB : x ∈ B
    · obtain ⟨y, hyA, _, _, _⟩ := hA.exists_two_ne
      have hxy : x ≠ y := fun h => Set.disjoint_right.mp hdisj hxB (h ▸ hyA)
      have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
      refine ⟨line x y, ⟨hL, ?_⟩, refl_left x y⟩
      intro F hF
      rcases hF with rfl | rfl
      · exact rank_union_le_three_of_inter_nonempty hA hL ⟨y, hyA, refl_right x y⟩
      · exact rank_union_le_three_of_inter_nonempty hB hL ⟨x, hxB, refl_left x y⟩
    · set P := flatHull (insert x A)
      set Q := flatHull (insert x B)
      have hP : IsPlane P := isPlane_flatHull_insert hA hxA
      have hQ : IsPlane Q := isPlane_flatHull_insert hB hxB
      have hxP : x ∈ P := subset_flatHull _ (Set.mem_insert x A)
      have hxQ : x ∈ Q := subset_flatHull _ (Set.mem_insert x B)
      have hAB_sub : A ∪ B ⊆ P ∪ Q := by
        intro z hz
        rcases hz with hzA | hzB
        · exact Or.inl (subset_flatHull _ (Set.mem_insert_of_mem x hzA))
        · exact Or.inr (subset_flatHull _ (Set.mem_insert_of_mem x hzB))
      have hPQ_sub : P ∪ Q ⊆ flatHull (A ∪ B) := by
        refine Set.union_subset ?_ ?_
        · exact flatHull_minimal (isFlat_flatHull _) (Set.insert_subset hx
            (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        · exact flatHull_minimal (isFlat_flatHull _) (Set.insert_subset hx
            (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
      have hrkPQ : rank (P ∪ Q) = 4 := by
        apply le_antisymm
        · calc rank (P ∪ Q) ≤ rank (flatHull (A ∪ B)) := rank_mono hPQ_sub
            _ = rank (A ∪ B) := rank_flatHull _
            _ = 4 := hAB.2.2
        · calc (4 : Cardinal.{u}) = rank (A ∪ B) := hAB.2.2.symm
            _ ≤ rank (P ∪ Q) := rank_mono hAB_sub
      have hmod := hWM P Q hP.1 hQ.1 ⟨x, hxP, hxQ⟩
      unfold IsModularPair at hmod
      rw [hrkPQ, hP.2, hQ.2] at hmod
      have hrk_inter : rank (P ∩ Q) = 2 := by
        have h46 : (4 : Cardinal.{u}) + rank (P ∩ Q) = 4 + 2 := by
          rw [hmod]; norm_num
        exact cardinal_add_left_cancel h46 (Or.inl Cardinal.natCast_lt_aleph0)
      have hPQ_flat : IsFlat (P ∩ Q) := by
        intro u hu v hv z hz
        exact ⟨hP.1 u hu.1 v hv.1 hz, hQ.1 u hu.2 v hv.2 hz⟩
      have hL : IsLine (P ∩ Q) :=
        (isLine_iff_isFlat_and_rank_eq_two (P ∩ Q)).mpr ⟨hPQ_flat, hrk_inter⟩
      refine ⟨P ∩ Q, ⟨hL, ?_⟩, hxP, hxQ⟩
      intro F hF
      rcases hF with rfl | rfl
      · calc rank (F ∪ (P ∩ Q)) ≤ rank P :=
              rank_mono (Set.union_subset
                (Set.Subset.trans (Set.subset_insert x F) (subset_flatHull _))
                Set.inter_subset_left)
          _ = 3 := hP.2
      · calc rank (F ∪ (P ∩ Q)) ≤ rank Q :=
              rank_mono (Set.union_subset
                (Set.Subset.trans (Set.subset_insert x F) (subset_flatHull _))
                Set.inter_subset_right)
          _ = 3 := hQ.2

/-- **Proposition 22.1.2 (1)**: If `X` is 3-ranked and `A, B, C` are pairwise skew lines,
then `{A, B, C}^±` consists of pairwise disjoint lines. -/
lemma coplanarLines_pairwiseDisjoint_of_isKRanked_three (h3rk : IsKRanked X 3)
    {A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :
    (coplanarLines ({A, B, C} : Set (Set X))).PairwiseDisjoint id := by
  have aux : ∀ {U V L Λ : Set X}, Skew U V → IsLine L → IsLine Λ → L ≠ Λ →
      rank (U ∪ L) ≤ 3 → rank (U ∪ Λ) ≤ 3 → rank (V ∪ L) ≤ 3 → rank (V ∪ Λ) ≤ 3 →
      ∀ x ∈ L ∩ Λ, x ∉ U → x ∉ V → False := by
    intro U V L Λ hUV hL hΛ hne hUL hUΛ hVL hVΛ x hx hxU hxV
    have hPU := isPlane_flatHull_insert hUV.1 hxU
    have hPV := isPlane_flatHull_insert hUV.2.1 hxV
    have hL_PU : L ⊆ flatHull (insert x U) :=
      subset_flatHull_insert_of_coplanar h3rk hUV.1 hUL hx.1 hxU
    have hΛ_PU : Λ ⊆ flatHull (insert x U) :=
      subset_flatHull_insert_of_coplanar h3rk hUV.1 hUΛ hx.2 hxU
    have hL_PV : L ⊆ flatHull (insert x V) :=
      subset_flatHull_insert_of_coplanar h3rk hUV.2.1 hVL hx.1 hxV
    have hΛ_PV : Λ ⊆ flatHull (insert x V) :=
      subset_flatHull_insert_of_coplanar h3rk hUV.2.1 hVΛ hx.2 hxV
    have hP_LΛ : IsPlane (flatHull (L ∪ Λ)) :=
      (Concurrent.of_inter_nonempty_ne hL hΛ hne ⟨x, hx⟩).isPlane_flatHull_union
    have hLΛ_PU : flatHull (L ∪ Λ) ⊆ flatHull (insert x U) :=
      flatHull_minimal hPU.1 (Set.union_subset hL_PU hΛ_PU)
    have hLΛ_PV : flatHull (L ∪ Λ) ⊆ flatHull (insert x V) :=
      flatHull_minimal hPV.1 (Set.union_subset hL_PV hΛ_PV)
    have heqU : flatHull (L ∪ Λ) = flatHull (insert x U) :=
      h3rk _ _ hP_LΛ.1 hPU.1 hLΛ_PU (by rw [hP_LΛ.2, hPU.2])
        (by rw [hP_LΛ.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP_LΛ.2])
    have heqV : flatHull (L ∪ Λ) = flatHull (insert x V) :=
      h3rk _ _ hP_LΛ.1 hPV.1 hLΛ_PV (by rw [hP_LΛ.2, hPV.2])
        (by rw [hP_LΛ.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP_LΛ.2])
    have hU_sub : U ⊆ flatHull (L ∪ Λ) := by
      rw [heqU]; exact Set.Subset.trans (Set.subset_insert x U) (subset_flatHull _)
    have hV_sub : V ⊆ flatHull (L ∪ Λ) := by
      rw [heqV]; exact Set.Subset.trans (Set.subset_insert x V) (subset_flatHull _)
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (U ∪ V) := hUV.2.2.symm
        _ ≤ rank (flatHull (L ∪ Λ)) := rank_mono (Set.union_subset hU_sub hV_sub)
        _ = 3 := hP_LΛ.2
    norm_num at h4le3
  intro L hL Λ hΛ hne
  change Disjoint L Λ
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_empty
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne_empty
  have hLA := hL.2 A (by simp)
  have hLB := hL.2 B (by simp)
  have hLC := hL.2 C (by simp)
  have hΛA := hΛ.2 A (by simp)
  have hΛB := hΛ.2 B (by simp)
  have hΛC := hΛ.2 C (by simp)
  by_cases hxA : x ∈ A
  · have hxB : x ∉ B := Set.disjoint_left.mp (disjoint_of_skew hAB) hxA
    have hxC : x ∉ C := Set.disjoint_left.mp (disjoint_of_skew hAC) hxA
    exact aux hBC hL.1 hΛ.1 hne hLB hΛB hLC hΛC x hx hxB hxC
  · by_cases hxB : x ∈ B
    · have hxC : x ∉ C := Set.disjoint_left.mp (disjoint_of_skew hBC) hxB
      exact aux hAC hL.1 hΛ.1 hne hLA hΛA hLC hΛC x hx hxA hxC
    · exact aux hAB hL.1 hΛ.1 hne hLA hΛA hLB hΛB x hx hxA hxB

/-- **Proposition 22.1.2 (2)**: If `X` is 4-ranked and `A, B, C` are pairwise skew lines,
then `⋃₀ {A, B, C}^± ⊆ flatHull (A ∪ B) ∩ flatHull (B ∪ C) ∩ flatHull (A ∪ C)`. -/
lemma sUnion_coplanarLines_subset_of_isKRanked_four (h4rk : IsKRanked X 4)
    {A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :
    ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ⊆
      flatHull (A ∪ B) ∩ flatHull (B ∪ C) ∩ flatHull (A ∪ C) := by
  have h3rk : IsKRanked X 3 := isKRanked_mono (by norm_num) h4rk
  have aux : ∀ {U V L : Set X}, Skew U V → IsLine L →
      rank (U ∪ L) ≤ 3 → rank (V ∪ L) ≤ 3 → L ⊆ flatHull (U ∪ V) := by
    intro U V L hUV hL hUL hVL
    have hLU : L ≠ U := by
      rintro rfl
      have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
        rw [← hUV.2.2, Set.union_comm]; exact hVL
      norm_num at h4le3
    have hLV : L ≠ V := by
      rintro rfl
      have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
        rw [← hUV.2.2]; exact hUL
      norm_num at h4le3
    obtain ⟨u, huU, huL⟩ := hUV.1.exists_mem_not_mem_of_ne hL hLU.symm
    obtain ⟨v, hvV, hvL⟩ := hUV.2.1.exists_mem_not_mem_of_ne hL hLV.symm
    have hU_sub : U ⊆ flatHull (insert u L) :=
      subset_flatHull_insert_of_coplanar h3rk hL (by rw [Set.union_comm]; exact hUL) huU huL
    have hV_sub : V ⊆ flatHull (insert v L) :=
      subset_flatHull_insert_of_coplanar h3rk hL (by rw [Set.union_comm]; exact hVL) hvV hvL
    have hUV_sub : flatHull (U ∪ V) ⊆ flatHull (L ∪ {u, v}) := by
      refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
      · exact hU_sub.trans (flatHull_mono (Set.insert_subset (Or.inr (Or.inl rfl))
          Set.subset_union_left))
      · exact hV_sub.trans (flatHull_mono (Set.insert_subset (Or.inr (Or.inr rfl))
          Set.subset_union_left))
    have hrk_le4 : rank (flatHull (L ∪ {u, v})) ≤ 4 := by
      rw [rank_flatHull]
      rcases hL with ⟨p, q, _, rfl⟩
      have hsub : line p q ∪ {u, v} ⊆ flatHull ({p, q, u, v} : Set X) := by
        intro z hz
        rcases hz with hz | (rfl | rfl)
        · exact isFlat_flatHull _ p (subset_flatHull _ (by simp))
            q (subset_flatHull _ (by simp)) hz
        · exact subset_flatHull _ (by simp)
        · exact subset_flatHull _ (by simp)
      exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_quad_le_four p q u v)
    have hrk_eq : rank (flatHull (U ∪ V)) = rank (flatHull (L ∪ {u, v})) := by
      apply le_antisymm (rank_mono hUV_sub)
      rw [rank_flatHull (U ∪ V), hUV.2.2]
      exact hrk_le4
    have heq : flatHull (U ∪ V) = flatHull (L ∪ {u, v}) :=
      h4rk _ _ (isFlat_flatHull _) (isFlat_flatHull _) hUV_sub hrk_eq
        (by rw [rank_flatHull, hUV.2.2]; exact Cardinal.natCast_lt_aleph0)
        (by rw [rank_flatHull, hUV.2.2])
    rw [heq]
    exact Set.Subset.trans Set.subset_union_left (subset_flatHull _)
  intro x hx
  rcases hx with ⟨L, hL, hxL⟩
  have hLA := hL.2 A (by simp)
  have hLB := hL.2 B (by simp)
  have hLC := hL.2 C (by simp)
  exact ⟨⟨aux hAB hL.1 hLA hLB hxL, aux hBC hL.1 hLB hLC hxL⟩, aux hAC hL.1 hLA hLC hxL⟩

/-- **Proposition 22.1.2 (3)**: If `X` is weakly modular and `A, B, C` are pairwise skew lines,
then `(A ∩ flatHull (B ∪ C)) ∪ (B ∩ flatHull (A ∪ C)) ∪ (C ∩ flatHull (A ∪ B)) ⊆ ⋃₀ {A, B, C}^±`. -/
lemma inter_flatHull_subset_sUnion_coplanarLines_of_isWeaklyModular (hWM : IsWeaklyModular X)
    {A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :
    (A ∩ flatHull (B ∪ C)) ∪ (B ∩ flatHull (A ∪ C)) ∪ (C ∩ flatHull (A ∪ B)) ⊆
      ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) := by
  intro x hx
  rcases hx with (⟨hxA, hxBC⟩ | ⟨hxB, hxAC⟩) | ⟨hxC, hxAB⟩
  · obtain ⟨L, hL, hxL⟩ := exists_coplanar_line_of_skew hWM hBC hxBC
    refine ⟨L, ⟨hL.1, ?_⟩, hxL⟩
    intro F hF
    rcases hF with rfl | rfl | rfl
    · exact rank_union_le_three_of_inter_nonempty hAB.1 hL.1 ⟨x, hxA, hxL⟩
    · exact hL.2 F (by simp)
    · exact hL.2 F (by simp)
  · obtain ⟨L, hL, hxL⟩ := exists_coplanar_line_of_skew hWM hAC hxAC
    refine ⟨L, ⟨hL.1, ?_⟩, hxL⟩
    intro F hF
    rcases hF with rfl | rfl | rfl
    · exact hL.2 F (by simp)
    · exact rank_union_le_three_of_inter_nonempty hBC.1 hL.1 ⟨x, hxB, hxL⟩
    · exact hL.2 F (by simp)
  · obtain ⟨L, hL, hxL⟩ := exists_coplanar_line_of_skew hWM hAB hxAB
    refine ⟨L, ⟨hL.1, ?_⟩, hxL⟩
    intro F hF
    rcases hF with rfl | rfl | rfl
    · exact hL.2 F (by simp)
    · exact hL.2 F (by simp)
    · exact rank_union_le_three_of_inter_nonempty hAC.2.1 hL.1 ⟨x, hxC, hxL⟩

/-- **Proposition 22.1.2 (4)**: If `X` is weakly modular, `A, B, C` are pairwise skew lines,
and `rank (A ∪ B ∪ C) = 4`, then
`A ∪ B ∪ C ⊆ ⋃₀ {A, B, C}^± ⊆ flatHull (A ∪ B) = flatHull (B ∪ C) =
flatHull (A ∪ C) = flatHull (A ∪ B ∪ C)`. -/
lemma coplanarLines_of_isWeaklyModular_rank_four (hWM : IsWeaklyModular X)
    {A B C : Set X} (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C)
    (hrk : rank (A ∪ B ∪ C) = 4) :
    A ∪ B ∪ C ⊆ ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ∧
    ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ⊆ flatHull (A ∪ B) ∧
    flatHull (A ∪ B) = flatHull (B ∪ C) ∧
    flatHull (B ∪ C) = flatHull (A ∪ C) ∧
    flatHull (A ∪ C) = flatHull (A ∪ B ∪ C) := by
  have hRW : IsRanked X ∧ IsWeaklyRegular X := (weaklyModular_char_tfae.out 1 3).mp hWM
  have hR : IsRanked X := hRW.1
  have hAB_eq : flatHull (A ∪ B) = flatHull (A ∪ B ∪ C) :=
    hR _ _ (isFlat_flatHull _) (isFlat_flatHull _)
      (flatHull_mono Set.subset_union_left)
      (by rw [rank_flatHull, rank_flatHull, hAB.2.2, hrk])
      (by rw [rank_flatHull, hAB.2.2]; exact Cardinal.natCast_lt_aleph0)
  have hBC_eq : flatHull (B ∪ C) = flatHull (A ∪ B ∪ C) :=
    hR _ _ (isFlat_flatHull _) (isFlat_flatHull _)
      (flatHull_mono (fun _ hz => hz.elim (fun h => Or.inl (Or.inr h)) Or.inr))
      (by rw [rank_flatHull, rank_flatHull, hBC.2.2, hrk])
      (by rw [rank_flatHull, hBC.2.2]; exact Cardinal.natCast_lt_aleph0)
  have hAC_eq : flatHull (A ∪ C) = flatHull (A ∪ B ∪ C) :=
    hR _ _ (isFlat_flatHull _) (isFlat_flatHull _)
      (flatHull_mono (fun _ hz => hz.elim (fun h => Or.inl (Or.inl h)) Or.inr))
      (by rw [rank_flatHull, rank_flatHull, hAC.2.2, hrk])
      (by rw [rank_flatHull, hAC.2.2]; exact Cardinal.natCast_lt_aleph0)
  have hsub1 : A ∪ B ∪ C ⊆ ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) := by
    intro x hx
    apply inter_flatHull_subset_sUnion_coplanarLines_of_isWeaklyModular hWM hAB hBC hAC
    rcases hx with (hxA | hxB) | hxC
    · exact Or.inl (Or.inl ⟨hxA, by rw [hBC_eq]; exact subset_flatHull _ (Or.inl (Or.inl hxA))⟩)
    · exact Or.inl (Or.inr ⟨hxB, by rw [hAC_eq]; exact subset_flatHull _ (Or.inl (Or.inr hxB))⟩)
    · exact Or.inr ⟨hxC, by rw [hAB_eq]; exact subset_flatHull _ (Or.inr hxC)⟩
  have hsub2 : ⋃₀ coplanarLines ({A, B, C} : Set (Set X)) ⊆ flatHull (A ∪ B) := by
    intro x hx
    exact (sUnion_coplanarLines_subset_of_isKRanked_four (hR.isKRanked 4) hAB hBC hAC hx).1.1
  exact ⟨hsub1, hsub2, hAB_eq.trans hBC_eq.symm, hBC_eq.trans hAC_eq.symm, hAC_eq⟩

/-- **Proposition 22.1.2 (5)**: If `X` is proaffine and regular and `A, B, C` are pairwise skew
lines, then `{A, B, C}^±` is a skew family of lines. -/
lemma isSkewFamily_coplanarLines_of_isProaffine_of_isRegular (hPA : IsProaffine X)
    (hReg : IsRegular X) {A B C : Set X}
    (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C) :
    IsSkewFamily (coplanarLines ({A, B, C} : Set (Set X))) := by
  have hR : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  have h3rk : IsKRanked X 3 := hR.isKRanked 3
  refine ⟨fun L hL => hL.1, fun L hL Λ hΛ hne => ?_⟩
  refine ⟨hL.1, hΛ.1, ?_⟩
  have hdisj : L ∩ Λ = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp
      (coplanarLines_pairwiseDisjoint_of_isKRanked_three h3rk hAB hBC hAC hL hΛ hne)
  by_contra hrk4
  have hrk_le4 : rank (L ∪ Λ) ≤ 4 := rank_union_lines_le_four hL.1 hΛ.1
  have hrk_le3 : rank (L ∪ Λ) ≤ 3 :=
    cardinal_le_nat_of_lt_succ (lt_of_le_of_ne hrk_le4 hrk4)
  have hP : IsPlane (flatHull (L ∪ Λ)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three hL.1 hΛ.1 hne hrk_le3
  have hpar_of_not_sub : ∀ {U : Set X}, IsLine U → ¬ U ⊆ flatHull (L ∪ Λ) →
      rank (U ∪ L) ≤ 3 → rank (U ∪ Λ) ≤ 3 → IsParallel U L := by
    intro U hU hU_not hUL hUΛ
    have hUL_ne : U ≠ L :=
      fun h => hU_not (h ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _))
    have hUΛ_ne : U ≠ Λ :=
      fun h => hU_not (h ▸ Set.Subset.trans Set.subset_union_right (subset_flatHull _))
    have hPUL : IsPlane (flatHull (U ∪ L)) :=
      isPlane_flatHull_union_of_ne_of_rank_le_three hU hL.1 hUL_ne hUL
    have hPUΛ : IsPlane (flatHull (U ∪ Λ)) :=
      isPlane_flatHull_union_of_ne_of_rank_le_three hU hΛ.1 hUΛ_ne hUΛ
    have hUL_inter_P : flatHull (U ∪ L) ∩ flatHull (L ∪ Λ) = L := by
      apply Set.Subset.antisymm
      · intro z hz
        by_contra hzL
        have hPz := isPlane_flatHull_insert hL.1 hzL
        have hsub1 : flatHull (insert z L) ⊆ flatHull (U ∪ L) :=
          flatHull_minimal hPUL.1 (Set.insert_subset hz.1
            (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
        have hsub2 : flatHull (insert z L) ⊆ flatHull (L ∪ Λ) :=
          flatHull_minimal hP.1 (Set.insert_subset hz.2
            (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        have heq1 : flatHull (insert z L) = flatHull (U ∪ L) :=
          h3rk _ _ hPz.1 hPUL.1 hsub1 (by rw [hPz.2, hPUL.2])
            (by rw [hPz.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hPz.2])
        have heq2 : flatHull (insert z L) = flatHull (L ∪ Λ) :=
          h3rk _ _ hPz.1 hP.1 hsub2 (by rw [hPz.2, hP.2])
            (by rw [hPz.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hPz.2])
        exact hU_not
          (by rw [← heq2, heq1]; exact Set.Subset.trans Set.subset_union_left (subset_flatHull _))
      · exact Set.subset_inter
          (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
          (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
    have hUΛ_inter_P : flatHull (U ∪ Λ) ∩ flatHull (L ∪ Λ) = Λ := by
      apply Set.Subset.antisymm
      · intro z hz
        by_contra hzΛ
        have hPz := isPlane_flatHull_insert hΛ.1 hzΛ
        have hsub1 : flatHull (insert z Λ) ⊆ flatHull (U ∪ Λ) :=
          flatHull_minimal hPUΛ.1 (Set.insert_subset hz.1
            (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
        have hsub2 : flatHull (insert z Λ) ⊆ flatHull (L ∪ Λ) :=
          flatHull_minimal hP.1 (Set.insert_subset hz.2
            (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
        have heq1 : flatHull (insert z Λ) = flatHull (U ∪ Λ) :=
          h3rk _ _ hPz.1 hPUΛ.1 hsub1 (by rw [hPz.2, hPUΛ.2])
            (by rw [hPz.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hPz.2])
        have heq2 : flatHull (insert z Λ) = flatHull (L ∪ Λ) :=
          h3rk _ _ hPz.1 hP.1 hsub2 (by rw [hPz.2, hP.2])
            (by rw [hPz.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hPz.2])
        exact hU_not
          (by rw [← heq2, heq1]; exact Set.Subset.trans Set.subset_union_left (subset_flatHull _))
      · exact Set.subset_inter
          (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
          (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
    have hU_disj_L : U ∩ L = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzU hzL
      have hzΛ : z ∈ Λ := by
        rw [← hUΛ_inter_P]
        exact ⟨subset_flatHull _ (Or.inl hzU), subset_flatHull _ (Or.inl hzL)⟩
      exact not_mem_of_inter_eq_empty hdisj hzL hzΛ
    exact (isParallel_lines_iff h3rk hU hL.1).mpr ⟨hUL, Or.inr hU_disj_L⟩
  have hcontra : ∀ {U V : Set X}, Skew U V → ¬ U ⊆ flatHull (L ∪ Λ) → ¬ V ⊆ flatHull (L ∪ Λ) →
      rank (U ∪ L) ≤ 3 → rank (U ∪ Λ) ≤ 3 → rank (V ∪ L) ≤ 3 → rank (V ∪ Λ) ≤ 3 → False := by
    intro U V hUV hUn hVn hUL hUΛ hVL hVΛ
    have hparUL := hpar_of_not_sub hUV.1 hUn hUL hUΛ
    have hparVL := hpar_of_not_sub hUV.2.1 hVn hVL hVΛ
    have hparUV := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      hUV.1 hL.1 hUV.2.1 hparUL (isParallel_symm hparVL)
    have hle3 := ((isParallel_lines_iff h3rk hUV.1 hUV.2.1).mp hparUV).1
    rw [hUV.2.2] at hle3
    norm_num at hle3
  have hnot_both : ∀ {U V : Set X}, Skew U V → U ⊆ flatHull (L ∪ Λ) → ¬ V ⊆ flatHull (L ∪ Λ) := by
    intro U V hUV hU hV
    have hle3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (U ∪ V) := hUV.2.2.symm
        _ ≤ rank (flatHull (L ∪ Λ)) := rank_mono (Set.union_subset hU hV)
        _ = 3 := hP.2
    norm_num at hle3
  by_cases hA_sub : A ⊆ flatHull (L ∪ Λ)
  · exact hcontra hBC (hnot_both hAB hA_sub) (hnot_both hAC hA_sub)
      (hL.2 B (by simp)) (hΛ.2 B (by simp)) (hL.2 C (by simp)) (hΛ.2 C (by simp))
  · by_cases hB_sub : B ⊆ flatHull (L ∪ Λ)
    · exact hcontra hAC hA_sub (hnot_both hBC hB_sub)
        (hL.2 A (by simp)) (hΛ.2 A (by simp)) (hL.2 C (by simp)) (hΛ.2 C (by simp))
    · exact hcontra hAB hA_sub hB_sub
        (hL.2 A (by simp)) (hΛ.2 A (by simp)) (hL.2 B (by simp)) (hΛ.2 B (by simp))

open scoped Cardinal

/-- **Proposition 22.1.2 (6)**: If `X` is proaffine and regular, `A, B, C` are pairwise skew
lines, and `2 ≤ #{A, B, C}^±`, then `rank (A ∪ B ∪ C) = 4`. -/
lemma rank_union_three_eq_four_of_two_le_mk_coplanarLines (hPA : IsProaffine X)
    (hReg : IsRegular X) {A B C : Set X}
    (hAB : Skew A B) (hBC : Skew B C) (hAC : Skew A C)
    (h2 : (2 : Cardinal.{u}) ≤ #(coplanarLines ({A, B, C} : Set (Set X)))) :
    rank (A ∪ B ∪ C) = 4 := by
  have hR : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  have h4rk : IsKRanked X 4 := hR.isKRanked 4
  obtain ⟨L, hL, Λ, hΛ, hne⟩ := exists_pair_ne_of_two_le_mk h2
  have hskew : Skew L Λ :=
    (isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hAB hBC hAC).2 L hL Λ hΛ hne
  have hsub := sUnion_coplanarLines_subset_of_isKRanked_four h4rk hAB hBC hAC
  have hLΛ_AB : flatHull (L ∪ Λ) = flatHull (A ∪ B) := by
    have hs : flatHull (L ∪ Λ) ⊆ flatHull (A ∪ B) :=
      flatHull_minimal (isFlat_flatHull _) (Set.union_subset
        (fun z hz => (hsub ⟨L, hL, hz⟩).1.1) (fun z hz => (hsub ⟨Λ, hΛ, hz⟩).1.1))
    exact h4rk _ _ (isFlat_flatHull _) (isFlat_flatHull _) hs
      (by rw [rank_flatHull, rank_flatHull, hskew.2.2, hAB.2.2])
      (by rw [rank_flatHull, hskew.2.2]; exact Cardinal.natCast_lt_aleph0)
      (by rw [rank_flatHull, hskew.2.2])
  have hLΛ_BC : flatHull (L ∪ Λ) = flatHull (B ∪ C) := by
    have hs : flatHull (L ∪ Λ) ⊆ flatHull (B ∪ C) :=
      flatHull_minimal (isFlat_flatHull _) (Set.union_subset
        (fun z hz => (hsub ⟨L, hL, hz⟩).1.2) (fun z hz => (hsub ⟨Λ, hΛ, hz⟩).1.2))
    exact h4rk _ _ (isFlat_flatHull _) (isFlat_flatHull _) hs
      (by rw [rank_flatHull, rank_flatHull, hskew.2.2, hBC.2.2])
      (by rw [rank_flatHull, hskew.2.2]; exact Cardinal.natCast_lt_aleph0)
      (by rw [rank_flatHull, hskew.2.2])
  have hABC_sub : A ∪ B ∪ C ⊆ flatHull (L ∪ Λ) := by
    intro z hz
    rcases hz with (hzA | hzB) | hzC
    · rw [hLΛ_AB]; exact subset_flatHull _ (Or.inl hzA)
    · rw [hLΛ_AB]; exact subset_flatHull _ (Or.inr hzB)
    · rw [hLΛ_BC]; exact subset_flatHull _ (Or.inr hzC)
  apply le_antisymm
  · calc rank (A ∪ B ∪ C) ≤ rank (flatHull (L ∪ Λ)) := rank_mono hABC_sub
      _ = rank (L ∪ Λ) := rank_flatHull _
      _ = 4 := hskew.2.2
  · calc (4 : Cardinal.{u}) = rank (A ∪ B) := hAB.2.2.symm
      _ ≤ rank (A ∪ B ∪ C) := rank_mono Set.subset_union_left

/-- **Definition 22.1.3**: A family of lines `ℛ` in a liner `X` is a *regulus* if `3 ≤ #ℛ` and
`ℛ = {A, B, C}^±` for some pairwise skew lines `A, B, C` in `X`. -/
def IsRegulus (ℛ : Set (Set X)) : Prop :=
  (3 : Cardinal.{u}) ≤ #ℛ ∧
  ∃ A B C : Set X, Skew A B ∧ Skew B C ∧ Skew A C ∧
    ℛ = coplanarLines ({A, B, C} : Set (Set X))

end Liner
