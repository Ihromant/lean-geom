import LeanGeom.Liner.Gallucci.GallucciLiners
import LeanGeom.Liner.Pappian

/-!
# Pappian Proaffine Regular Liners and Gallucci Liners (Chapter 22, §22.3)

This file proves:
- Theorem 22.3.1 (Gallucci, 1906): Every Pappian projective liner is Gallucci.
- Theorem 22.3.2: Every Pappian proaffine regular liner is Gallucci.
- Theorem 22.3.3: A 3-long proaffine regular liner of rank `≠ 3` is Gallucci iff it is Pappian.
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Helper: in a 3-ranked liner, two distinct planes sharing two distinct points intersect
precisely in the line through those two points. -/
private lemma inter_planes_eq_line (h3rk : IsKRanked X 3) {P Q : Set X}
    (hP : IsPlane P) (hQ : IsPlane Q) (hPQ : P ≠ Q) {u v : X}
    (huP : u ∈ P) (huQ : u ∈ Q) (hvP : v ∈ P) (hvQ : v ∈ Q) (huv : u ≠ v) :
    P ∩ Q = line u v := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hxuv
    have hL : IsLine (line u v) := ⟨u, v, huv, rfl⟩
    have hsub : line u v ⊆ P := hP.1 u huP v hvP
    have hsubQ : line u v ⊆ Q := hQ.1 u huQ v hvQ
    have heqP := plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL hsub hx.1 hxuv
    have heqQ := plane_eq_flatHull_insert_of_isKRanked_three h3rk hQ hL hsubQ hx.2 hxuv
    exact hPQ (heqP.trans heqQ.symm)
  · exact Set.subset_inter (hP.1 u huP v hvP) (hQ.1 u huQ v hvQ)

/-- Helper: in a projective liner, two distinct coplanar lines intersect. -/
private lemma projective_inter_of_coplanar (hProj : IsProjective X) {A B : Set X}
    (hA : IsLine A) (hB : IsLine B) (hne : A ≠ B) (hrk : rank (A ∪ B) ≤ 3) :
    (A ∩ B).Nonempty := by
  have hP := isPlane_flatHull_union_of_ne_of_rank_le_three hA hB hne hrk
  exact hProj.inter_nonempty_of_subset_plane hP hA hB
    (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
    (Set.Subset.trans Set.subset_union_right (subset_flatHull _))

/-- Helper: two distinct points on concurrent lines (not at the intersection) have distinct
cross-lines intersecting in a unique point in a projective liner. -/
private lemma line_inter_eq_singleton_of_ne {A B : Set X} (hA : IsLine A) (hB : IsLine B)
    (hne : A ≠ B) {p : X} (hp : p ∈ A ∩ B) : A ∩ B = {p} := by
  ext q
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun hq => ?_, fun h => h ▸ hp⟩
  by_contra hqp
  exact hne (hA.eq_of_mem_two hB hq.1 hp.1 hq.2 hp.2 hqp)

/-- **Theorem 22.3.1 (Gallucci, 1906)**: Every Pappian projective liner is Gallucci. -/
theorem isGallucci_of_isPappian_of_isProjective (hPap : IsPappian X) (hProj : IsProjective X) :
    IsGallucci X := by
  have hR : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  have h3rk : IsKRanked X 3 := hR.isKRanked 3
  intro L hL
  have hLine : ∀ i : Fin 8, IsLine (L i) := hL.1
  have hInj : Function.Injective L := hL.2.1
  have hSkew : ∀ i j : Fin 8, i ≠ j → i.val % 2 = j.val % 2 → Skew (L i) (L j) := by
    intro i j hij hpar
    have hd1 : i.val - j.val < 7 := by omega
    have hd2 : j.val - i.val < 7 := by omega
    exact ⟨hLine i, hLine j, (hL.2.2 i j hij hd1 hd2).1 hpar⟩
  have hDisj : ∀ i j : Fin 8, i ≠ j → i.val % 2 = j.val % 2 → Disjoint (L i) (L j) :=
    fun i j hij hpar => disjoint_of_skew (hSkew i j hij hpar)
  have hInter : ∀ i j : Fin 8, i.val % 2 ≠ j.val % 2 →
      i.val - j.val < 7 → j.val - i.val < 7 → (L i ∩ L j).Nonempty := by
    intro i j hpar hd1 hd2
    have hij : i ≠ j := fun h => hpar (congrArg (fun k : Fin 8 => k.val % 2) h)
    have hrk : rank (L i ∪ L j) = 3 := (hL.2.2 i j hij hd1 hd2).2 hpar
    exact projective_inter_of_coplanar hProj (hLine i) (hLine j) (hInj.ne hij) hrk.le
  obtain ⟨a, ha1, ha4⟩ := hInter 1 4 (by decide) (by decide) (by decide)
  obtain ⟨b, hb1, hb2⟩ := hInter 1 2 (by decide) (by decide) (by decide)
  obtain ⟨c, hc1, hc0⟩ := hInter 1 0 (by decide) (by decide) (by decide)
  obtain ⟨u, hu3, hu4⟩ := hInter 3 4 (by decide) (by decide) (by decide)
  obtain ⟨a', ha'6, ha'3⟩ := hInter 6 3 (by decide) (by decide) (by decide)
  obtain ⟨b', hb'6, hb'5⟩ := hInter 6 5 (by decide) (by decide) (by decide)
  obtain ⟨c', hc'6, hc'7⟩ := hInter 6 7 (by decide) (by decide) (by decide)
  obtain ⟨v, hv2, hv5⟩ := hInter 2 5 (by decide) (by decide) (by decide)
  have hConc16 : Concurrent (L 1) (L 6) :=
    Concurrent.of_inter_nonempty_ne (hLine 1) (hLine 6) (hInj.ne (by decide))
      (hInter 1 6 (by decide) (by decide) (by decide))
  have ha6 : a ∉ L 6 := Set.disjoint_left.mp (hDisj 4 6 (by decide) (by decide)) ha4
  have hb6 : b ∉ L 6 := Set.disjoint_left.mp (hDisj 2 6 (by decide) (by decide)) hb2
  have hc6 : c ∉ L 6 := Set.disjoint_left.mp (hDisj 0 6 (by decide) (by decide)) hc0
  have ha'1 : a' ∉ L 1 := Set.disjoint_left.mp (hDisj 3 1 (by decide) (by decide)) ha'3
  have hb'1 : b' ∉ L 1 := Set.disjoint_left.mp (hDisj 5 1 (by decide) (by decide)) hb'5
  have hc'1 : c' ∉ L 1 := Set.disjoint_left.mp (hDisj 7 1 (by decide) (by decide)) hc'7
  have hab : a ≠ b :=
    fun h => Set.disjoint_left.mp (hDisj 4 2 (by decide) (by decide)) ha4 (h ▸ hb2)
  have hac : a ≠ c :=
    fun h => Set.disjoint_left.mp (hDisj 4 0 (by decide) (by decide)) ha4 (h ▸ hc0)
  have hbc : b ≠ c :=
    fun h => Set.disjoint_left.mp (hDisj 2 0 (by decide) (by decide)) hb2 (h ▸ hc0)
  have ha'b' : a' ≠ b' :=
    fun h => Set.disjoint_left.mp (hDisj 3 5 (by decide) (by decide)) ha'3 (h ▸ hb'5)
  have ha'c' : a' ≠ c' :=
    fun h => Set.disjoint_left.mp (hDisj 3 7 (by decide) (by decide)) ha'3 (h ▸ hc'7)
  have hb'c' : b' ≠ c' :=
    fun h => Set.disjoint_left.mp (hDisj 5 7 (by decide) (by decide)) hb'5 (h ▸ hc'7)
  set P := flatHull (L 1 ∪ L 6)
  have hP : IsPlane P := hConc16.isPlane_flatHull_union
  have haP : a ∈ P := subset_flatHull _ (Or.inl ha1)
  have hbP : b ∈ P := subset_flatHull _ (Or.inl hb1)
  have hcP : c ∈ P := subset_flatHull _ (Or.inl hc1)
  have ha'P : a' ∈ P := subset_flatHull _ (Or.inr ha'6)
  have hb'P : b' ∈ P := subset_flatHull _ (Or.inr hb'6)
  have hc'P : c' ∈ P := subset_flatHull _ (Or.inr hc'6)
  have hab' : a ≠ b' := fun h => ha6 (h ▸ hb'6)
  have ha'b : a' ≠ b := fun h => hb6 (h ▸ ha'6)
  have hac' : a ≠ c' := fun h => ha6 (h ▸ hc'6)
  have ha'c : a' ≠ c := fun h => hc6 (h ▸ ha'6)
  have hbc' : b ≠ c' := fun h => hb6 (h ▸ hc'6)
  have hb'c : b' ≠ c := fun h => hc6 (h ▸ hb'6)
  obtain ⟨x, hxab', hxa'b⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨a, b', hab', rfl⟩ ⟨a', b, ha'b, rfl⟩ (hP.1 a haP b' hb'P) (hP.1 a' ha'P b hbP)
  obtain ⟨y, hyac', hya'c⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨a, c', hac', rfl⟩ ⟨a', c, ha'c, rfl⟩ (hP.1 a haP c' hc'P) (hP.1 a' ha'P c hcP)
  obtain ⟨z, hzbc', hzb'c⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨b, c', hbc', rfl⟩ ⟨b', c, hb'c, rfl⟩ (hP.1 b hbP c' hc'P) (hP.1 b' hb'P c hcP)
  set T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)
  have hT_rk : rank T = 2 := by
    rcases hPap (L 1) (L 6) hConc16 a b c a' b' c'
      ⟨ha1, ha6⟩ ⟨hb1, hb6⟩ ⟨hc1, hc6⟩ hab hac hbc
      ⟨ha'6, ha'1⟩ ⟨hb'6, hb'1⟩ ⟨hc'6, hc'1⟩ ha'b' ha'c' hb'c' with h0 | h2
    · exact absurd h0 (rank_ne_zero_of_nonempty ⟨x, Or.inl (Or.inl ⟨hxab', hxa'b⟩)⟩)
    · exact h2
  set M := flatHull T
  have hM : IsLine M :=
    (isLine_iff_isFlat_and_rank_eq_two M).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hT_rk]⟩
  have hxM : x ∈ M := subset_flatHull _ (Or.inl (Or.inl ⟨hxab', hxa'b⟩))
  have hyM : y ∈ M := subset_flatHull _ (Or.inl (Or.inr ⟨hyac', hya'c⟩))
  have hzM : z ∈ M := subset_flatHull _ (Or.inr ⟨hzbc', hzb'c⟩)
  have hMP : M ⊆ P := flatHull_minimal hP.1 (by
    intro p hp
    rcases hp with (⟨hp1, _⟩ | ⟨hp1, _⟩) | ⟨hp1, _⟩
    · exact hP.1 a haP b' hb'P hp1
    · exact hP.1 a haP c' hc'P hp1
    · exact hP.1 b hbP c' hc'P hp1)
  have huP : u ∉ P := by
    intro huP_mem
    have hua' : u ≠ a' :=
      fun h => Set.disjoint_left.mp (hDisj 4 6 (by decide) (by decide)) hu4 (h ▸ ha'6)
    have hL3P : L 3 ⊆ P := by
      rw [← (hLine 3).line_eq hu3 ha'3 hua']
      exact hP.1 u huP_mem a' ha'P
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (L 1 ∪ L 3) := (hSkew 1 3 (by decide) (by decide)).2.2.symm
        _ ≤ rank P := rank_mono (Set.union_subset
            (Set.Subset.trans Set.subset_union_left (subset_flatHull _)) hL3P)
        _ = 3 := hP.2
    norm_num at h4le3
  have hvP : v ∉ P := by
    intro hvP_mem
    have hvb : v ≠ b :=
      fun h => Set.disjoint_left.mp (hDisj 5 1 (by decide) (by decide)) hv5 (h ▸ hb1)
    have hL2P : L 2 ⊆ P := by
      rw [← (hLine 2).line_eq hv2 hb2 hvb]
      exact hP.1 v hvP_mem b hbP
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (L 2 ∪ L 6) := (hSkew 2 6 (by decide) (by decide)).2.2.symm
        _ ≤ rank P := rank_mono (Set.union_subset hL2P
            (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
        _ = 3 := hP.2
    norm_num at h4le3
  have hP23 : IsPlane (flatHull (L 2 ∪ L 3)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three (hLine 2) (hLine 3) (hInj.ne (by decide))
      ((hL.2.2 2 3 (by decide) (by decide) (by decide)).2 (by decide)).le
  have hP45 : IsPlane (flatHull (L 4 ∪ L 5)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three (hLine 4) (hLine 5) (hInj.ne (by decide))
      ((hL.2.2 4 5 (by decide) (by decide) (by decide)).2 (by decide)).le
  have hP23_ne_P45 : flatHull (L 2 ∪ L 3) ≠ flatHull (L 4 ∪ L 5) := by
    intro heq
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (L 2 ∪ L 4) := (hSkew 2 4 (by decide) (by decide)).2.2.symm
        _ ≤ rank (flatHull (L 2 ∪ L 3)) := rank_mono (Set.union_subset
            (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
            (heq ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        _ = 3 := hP23.2
    norm_num at h4le3
  have huv : u ≠ v :=
    fun h => Set.disjoint_left.mp (hDisj 4 2 (by decide) (by decide)) hu4 (h ▸ hv2)
  have hx_uv : x ∈ line u v := by
    rw [← inter_planes_eq_line h3rk hP23 hP45 hP23_ne_P45
      (subset_flatHull _ (Or.inr hu3)) (subset_flatHull _ (Or.inl hu4))
      (subset_flatHull _ (Or.inl hv2)) (subset_flatHull _ (Or.inr hv5)) huv]
    refine ⟨?_, ?_⟩
    · exact hP23.1 a' (subset_flatHull _ (Or.inr ha'3)) b (subset_flatHull _ (Or.inl hb2)) hxa'b
    · exact hP45.1 a (subset_flatHull _ (Or.inl ha4)) b' (subset_flatHull _ (Or.inr hb'5)) hxab'
  have hxu : x ≠ u := fun h => huP (h ▸ hMP hxM)
  have hv_xu : v ∈ line x u := by
    rw [line_comm]
    exact mem_line_right_of_mem hx_uv hxu.symm
  set Q := flatHull (insert u M)
  have hQ : IsPlane Q := isPlane_flatHull_insert hM (fun h => huP (hMP h))
  have hxQ : x ∈ Q := subset_flatHull _ (Set.mem_insert_of_mem u hxM)
  have hyQ : y ∈ Q := subset_flatHull _ (Set.mem_insert_of_mem u hyM)
  have hzQ : z ∈ Q := subset_flatHull _ (Set.mem_insert_of_mem u hzM)
  have huQ : u ∈ Q := subset_flatHull _ (Set.mem_insert u M)
  have hvQ : v ∈ Q := hQ.1 x hxQ u huQ hv_xu
  have hyu : y ≠ u := fun h => huP (h ▸ hMP hyM)
  have hzv : z ≠ v := fun h => hvP (h ▸ hMP hzM)
  obtain ⟨w, hwyu, hwzv⟩ := hProj.inter_nonempty_of_subset_plane hQ
    ⟨y, u, hyu, rfl⟩ ⟨z, v, hzv, rfl⟩ (hQ.1 y hyQ u huQ) (hQ.1 z hzQ v hvQ)
  have hP30 : IsPlane (flatHull (L 3 ∪ L 0)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three (hLine 3) (hLine 0) (hInj.ne (by decide))
      ((hL.2.2 3 0 (by decide) (by decide) (by decide)).2 (by decide)).le
  have hP50 : IsPlane (flatHull (L 5 ∪ L 0)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three (hLine 5) (hLine 0) (hInj.ne (by decide))
      ((hL.2.2 5 0 (by decide) (by decide) (by decide)).2 (by decide)).le
  have hP47 : IsPlane (flatHull (L 4 ∪ L 7)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three (hLine 4) (hLine 7) (hInj.ne (by decide))
      ((hL.2.2 4 7 (by decide) (by decide) (by decide)).2 (by decide)).le
  have hP27 : IsPlane (flatHull (L 2 ∪ L 7)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three (hLine 2) (hLine 7) (hInj.ne (by decide))
      ((hL.2.2 2 7 (by decide) (by decide) (by decide)).2 (by decide)).le
  have hwP30 : w ∈ flatHull (L 3 ∪ L 0) :=
    hP30.1 y (hP30.1 a' (subset_flatHull _ (Or.inl ha'3)) c (subset_flatHull _ (Or.inr hc0)) hya'c)
      u (subset_flatHull _ (Or.inl hu3)) hwyu
  have hwP50 : w ∈ flatHull (L 5 ∪ L 0) :=
    hP50.1 z (hP50.1 b' (subset_flatHull _ (Or.inl hb'5)) c (subset_flatHull _ (Or.inr hc0)) hzb'c)
      v (subset_flatHull _ (Or.inl hv5)) hwzv
  have hwP47 : w ∈ flatHull (L 4 ∪ L 7) :=
    hP47.1 y (hP47.1 a (subset_flatHull _ (Or.inl ha4)) c' (subset_flatHull _ (Or.inr hc'7)) hyac')
      u (subset_flatHull _ (Or.inl hu4)) hwyu
  have hwP27 : w ∈ flatHull (L 2 ∪ L 7) :=
    hP27.1 z (hP27.1 b (subset_flatHull _ (Or.inl hb2)) c' (subset_flatHull _ (Or.inr hc'7)) hzbc')
      v (subset_flatHull _ (Or.inl hv2)) hwzv
  have hP30_ne_P50 : flatHull (L 3 ∪ L 0) ≠ flatHull (L 5 ∪ L 0) := by
    intro heq
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (L 3 ∪ L 5) := (hSkew 3 5 (by decide) (by decide)).2.2.symm
        _ ≤ rank (flatHull (L 3 ∪ L 0)) := rank_mono (Set.union_subset
            (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
            (heq ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        _ = 3 := hP30.2
    norm_num at h4le3
  have hP47_ne_P27 : flatHull (L 4 ∪ L 7) ≠ flatHull (L 2 ∪ L 7) := by
    intro heq
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      calc (4 : Cardinal.{u}) = rank (L 4 ∪ L 2) := (hSkew 4 2 (by decide) (by decide)).2.2.symm
        _ ≤ rank (flatHull (L 4 ∪ L 7)) := rank_mono (Set.union_subset
            (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
            (heq ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        _ = 3 := hP47.2
    norm_num at h4le3
  have hw0 : w ∈ L 0 := by
    obtain ⟨p0, hp0, q0, hq0, hpq0⟩ := (hLine 0).exists_two_ne
    rw [← (hLine 0).line_eq hp0 hq0 hpq0,
      ← inter_planes_eq_line h3rk hP30 hP50 hP30_ne_P50
        (subset_flatHull _ (Or.inr hp0)) (subset_flatHull _ (Or.inr hp0))
        (subset_flatHull _ (Or.inr hq0)) (subset_flatHull _ (Or.inr hq0)) hpq0]
    exact ⟨hwP30, hwP50⟩
  have hw7 : w ∈ L 7 := by
    obtain ⟨p7, hp7, q7, hq7, hpq7⟩ := (hLine 7).exists_two_ne
    rw [← (hLine 7).line_eq hp7 hq7 hpq7,
      ← inter_planes_eq_line h3rk hP47 hP27 hP47_ne_P27
        (subset_flatHull _ (Or.inr hp7)) (subset_flatHull _ (Or.inr hp7))
        (subset_flatHull _ (Or.inr hq7)) (subset_flatHull _ (Or.inr hq7)) hpq7]
    exact ⟨hwP47, hwP27⟩
  exact ⟨hLine 0, hLine 7, rank_union_le_three_of_inter_nonempty (hLine 0) (hLine 7) ⟨w, hw0, hw7⟩⟩

/-- Helper: `Sum.inl ⁻¹' spreadBar A = A`. -/
private lemma preimage_inl_spreadBar (A : Set X) :
    (Sum.inl : X → SpreadCompletion X) ⁻¹' spreadBar A = A := by
  ext x
  simp only [Set.mem_preimage, spreadBar, Set.mem_union, Set.mem_image, Sum.inl.injEq,
    exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]

/-- Helper: `spreadBar L` is a line in `SpreadCompletion X` whenever `L` is a line in `X`. -/
private lemma isLine_spreadBar (h3rk : IsKRanked X 3) {L : Set X} (hL : IsLine L) :
    letI := spreadCompletionLiner h3rk
    IsLine (spreadBar L) := by
  let := spreadCompletionLiner h3rk
  rcases hL with ⟨a, b, hab, rfl⟩
  have heq : spreadBar (line a b) = line (Sum.inl a : SpreadCompletion X) (Sum.inl b) := by
    rw [← spreadCompletion_flatHull_inl_image h3rk (isFlat_line a b)]
    apply Set.Subset.antisymm
    · refine flatHull_minimal (isFlat_line _ _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hpre := isFlat_preimage_inl_of_isFlat h3rk (isFlat_line (Sum.inl a) (Sum.inl b))
      exact hpre a (refl_left _ _) b (refl_right _ _) hx
    · exact isFlat_flatHull _ (Sum.inl a)
        (subset_flatHull (Sum.inl '' line a b) ⟨a, refl_left a b, rfl⟩)
        (Sum.inl b) (subset_flatHull (Sum.inl '' line a b) ⟨b, refl_right a b, rfl⟩)
  rw [heq]
  exact ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), rfl⟩

/-- Helper: two distinct lines in `X` have `rank (A ∪ B) ≤ 3` iff their `spreadBar`s do in
`SpreadCompletion X`. -/
private lemma rank_union_spreadBar_le_three_iff (h3rk : IsKRanked X 3) {A B : Set X}
    (hA : IsLine A) (hB : IsLine B) (hne : A ≠ B) :
    letI := spreadCompletionLiner h3rk
    rank (spreadBar A ∪ spreadBar B) ≤ 3 ↔ rank (A ∪ B) ≤ 3 := by
  let := spreadCompletionLiner h3rk
  have hAbar : IsLine (spreadBar A) := isLine_spreadBar h3rk hA
  have hBbar : IsLine (spreadBar B) := isLine_spreadBar h3rk hB
  have hne_bar : spreadBar A ≠ spreadBar B := by
    intro h
    have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
    rw [preimage_inl_spreadBar, preimage_inl_spreadBar] at this
    exact hne this
  constructor
  · intro hrk
    have hP : IsPlane (flatHull (spreadBar A ∪ spreadBar B)) :=
      isPlane_flatHull_union_of_ne_of_rank_le_three hAbar hBbar hne_bar hrk
    obtain ⟨a, ha, _, _, _⟩ := hA.exists_two_ne
    have hne_pre : ((Sum.inl : X → SpreadCompletion X) ⁻¹'
        flatHull (spreadBar A ∪ spreadBar B)).Nonempty :=
      ⟨a, subset_flatHull _ (Or.inl (Or.inl ⟨a, ha, rfl⟩))⟩
    have hP_pre := isPlane_preimage_inl_of_isPlane_spreadCompletion h3rk hP hne_pre
    have hsub : A ∪ B ⊆ (Sum.inl : X → SpreadCompletion X) ⁻¹'
        flatHull (spreadBar A ∪ spreadBar B) := by
      intro x hx
      rcases hx with hxA | hxB
      · exact subset_flatHull _ (Or.inl (Or.inl ⟨x, hxA, rfl⟩))
      · exact subset_flatHull _ (Or.inr (Or.inl ⟨x, hxB, rfl⟩))
    calc rank (A ∪ B) ≤ rank ((Sum.inl : X → SpreadCompletion X) ⁻¹'
            flatHull (spreadBar A ∪ spreadBar B)) := rank_mono hsub
      _ = 3 := hP_pre.2
  · intro hrk
    obtain ⟨S, hAB_sub, hS_mk⟩ := exists_set_mk_eq_rank (A ∪ B)
    have hsub : spreadBar A ∪ spreadBar B ⊆ flatHull (Sum.inl '' S : Set (SpreadCompletion X)) := by
      rw [← spreadCompletion_flatHull_inl_image h3rk (isFlat_of_isLine hA),
        ← spreadCompletion_flatHull_inl_image h3rk (isFlat_of_isLine hB)]
      refine Set.union_subset (flatHull_minimal (isFlat_flatHull _) ?_)
        (flatHull_minimal (isFlat_flatHull _) ?_)
      · rintro _ ⟨x, hxA, rfl⟩
        have hpre := isFlat_preimage_inl_of_isFlat h3rk
          (isFlat_flatHull (Sum.inl '' S : Set (SpreadCompletion X)))
        exact flatHull_minimal hpre (fun s hs => subset_flatHull _ ⟨s, hs, rfl⟩)
          (hAB_sub (Or.inl hxA))
      · rintro _ ⟨x, hxB, rfl⟩
        have hpre := isFlat_preimage_inl_of_isFlat h3rk
          (isFlat_flatHull (Sum.inl '' S : Set (SpreadCompletion X)))
        exact flatHull_minimal hpre (fun s hs => subset_flatHull _ ⟨s, hs, rfl⟩)
          (hAB_sub (Or.inr hxB))
    calc rank (spreadBar A ∪ spreadBar B) ≤ #(Sum.inl '' S : Set (SpreadCompletion X)) :=
          rank_le_mk_of_subset_flatHull hsub
      _ = #S := Cardinal.mk_image_eq Sum.inl_injective
      _ = rank (A ∪ B) := hS_mk
      _ ≤ 3 := hrk

/-- **Theorem 22.3.2**: Every Pappian proaffine regular liner is Gallucci. -/
theorem isGallucci_of_isPappian_of_isProaffine_of_isRegular (hPap : IsPappian X)
    (hPA : IsProaffine X) (hReg : IsRegular X) : IsGallucci X := by
  intro L hL
  have hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
    calc (4 : Cardinal.{u}) = rank (L 0 ∪ L 2) :=
          ((hL.2.2 0 2 (by decide) (by decide) (by decide)).1 (by decide)).symm
      _ ≤ rank (Set.univ : Set X) := rank_mono (Set.subset_univ _)
  have hrk_ne3 : rank (Set.univ : Set X) ≠ 3 := by
    intro h; rw [h] at hrk4; norm_num at hrk4
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk_ne3
  let := spreadCompletionLiner hCR.1
  have hProj_sc : IsProjective (SpreadCompletion X) := (projective_tfae.out 5 4).mp hCR.2
  have hPap_sc : IsPappian (SpreadCompletion X) :=
    (isPappian_iff_spreadCompletion_of_isCompletelyRegular hCR).mp hPap
  let Lbar : Fin 8 → Set (SpreadCompletion X) := fun i => spreadBar (L i)
  have hInj_bar : Function.Injective Lbar := by
    intro i j hij
    have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) hij
    rw [preimage_inl_spreadBar, preimage_inl_spreadBar] at this
    exact hL.2.1 this
  have hCfg_bar : IsGallucciConfig Lbar := by
    refine ⟨fun i => isLine_spreadBar hCR.1 (hL.1 i), hInj_bar,
      fun i j hij hd1 hd2 => ⟨fun hpar => ?_, fun hpar => ?_⟩⟩
    · have h4 : rank (L i ∪ L j) = 4 := (hL.2.2 i j hij hd1 hd2).1 hpar
      have hnot3 : ¬ rank (Lbar i ∪ Lbar j) ≤ 3 := by
        rw [rank_union_spreadBar_le_three_iff hCR.1 (hL.1 i) (hL.1 j) (hL.2.1.ne hij), h4]
        norm_num
      have hle4 : rank (Lbar i ∪ Lbar j) ≤ 4 :=
        rank_union_lines_le_four (isLine_spreadBar hCR.1 (hL.1 i)) (isLine_spreadBar hCR.1 (hL.1 j))
      exact cardinal_eq_succ_of_lt_of_le (lt_of_not_ge hnot3) hle4
    · have h3 : rank (L i ∪ L j) = 3 := (hL.2.2 i j hij hd1 hd2).2 hpar
      have hle3 : rank (Lbar i ∪ Lbar j) ≤ 3 :=
        (rank_union_spreadBar_le_three_iff hCR.1 (hL.1 i) (hL.1 j) (hL.2.1.ne hij)).mpr h3.le
      have hP := isPlane_flatHull_union_of_ne_of_rank_le_three
        (isLine_spreadBar hCR.1 (hL.1 i)) (isLine_spreadBar hCR.1 (hL.1 j)) (hInj_bar.ne hij) hle3
      rw [← rank_flatHull, hP.2]
  have hCop_bar : Coplanar (Lbar 0) (Lbar 7) :=
    isGallucci_of_isPappian_of_isProjective hPap_sc hProj_sc Lbar hCfg_bar
  have hle3 : rank (L 0 ∪ L 7) ≤ 3 :=
    (rank_union_spreadBar_le_three_iff hCR.1 (hL.1 0) (hL.1 7)
    (hL.2.1.ne (by decide))).mp hCop_bar.2.2
  exact ⟨hL.1 0, hL.1 7, hle3⟩

private lemma mem_of_inl_mem_spreadBar {A : Set X} {x : X} (h : Sum.inl x ∈ spreadBar A) :
    x ∈ A := by
  rw [← preimage_inl_spreadBar A]
  exact h

/-- **Theorem 22.3.3**: A 3-long proaffine regular liner `X` of rank `≠ 3` is Gallucci if and
only if it is Pappian. -/
theorem isGallucci_iff_isPappian_of_isLong_three_isProaffine_isRegular (h3 : IsLong X 3)
    (hPA : IsProaffine X) (hReg : IsRegular X) (hrk_ne3 : rank (Set.univ : Set X) ≠ 3) :
    IsGallucci X ↔ IsPappian X := by
  refine ⟨fun hG => ?_,
    fun hPap => isGallucci_of_isPappian_of_isProaffine_of_isRegular hPap hPA hReg⟩
  have hR : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  have h3rk : IsKRanked X 3 := hR.isKRanked 3
  have h4rk : IsKRanked X 4 := hR.isKRanked 4
  have hWM : IsWeaklyModular X :=
    (weaklyModular_char_tfae.out 3 1).mp
      (And.intro hR (isProregular_and_isWeaklyRegular_of_isRegular hReg).2)
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk_ne3
  let := spreadCompletionLiner hCR.1
  have hProj_sc : IsProjective (SpreadCompletion X) := (projective_tfae.out 5 4).mp hCR.2
  have hR_sc : IsRanked (SpreadCompletion X) :=
    (isRanked_and_hasExchange_of_isProjective hProj_sc).1
  have h3rk_sc : IsKRanked (SpreadCompletion X) 3 := hR_sc.isKRanked 3
  intro L L' hConc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
  have hL : IsLine L := hConc.1
  have hL' : IsLine L' := hConc.2.1
  set P := flatHull (L ∪ L')
  have hP : IsPlane P := hConc.isPlane_flatHull_union
  have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
    calc (3 : Cardinal.{u}) = rank P := hP.2.symm
      _ ≤ rank (Set.univ : Set X) := rank_mono (Set.subset_univ _)
  have hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
    have h :=
      cardinal_add_one_le_of_lt Cardinal.natCast_lt_aleph0 (lt_of_le_of_ne hrk3 hrk_ne3.symm)
    norm_num at h
    exact h
  have hu_ex : ∃ u : X, u ∉ P := by
    by_contra hall
    push Not at hall
    have hP_univ : P = Set.univ := Set.eq_univ_of_forall hall
    rw [← hP_univ, hP.2] at hrk4
    norm_num at hrk4
  obtain ⟨u, huP⟩ := hu_ex
  set Pbar : Set (SpreadCompletion X) := spreadBar P
  have hPbar_flat : IsFlat Pbar := isFlat_spreadBar hCR.1 hP.1
  have hPbar_eq : Pbar = flatHull (spreadBar L ∪ spreadBar L') := by
    have hLbar := isLine_spreadBar hCR.1 hL
    have hL'bar := isLine_spreadBar hCR.1 hL'
    have hne_bar : spreadBar L ≠ spreadBar L' := by
      intro h
      have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
      rw [preimage_inl_spreadBar, preimage_inl_spreadBar] at this
      exact hConc.ne this
    have hle3 : rank (spreadBar L ∪ spreadBar L') ≤ 3 :=
      (rank_union_spreadBar_le_three_iff hCR.1 hL hL' hConc.ne).mpr (by rw [← rank_flatHull, hP.2])
    have hP2 := isPlane_flatHull_union_of_ne_of_rank_le_three hLbar hL'bar hne_bar hle3
    have hsub : flatHull (spreadBar L ∪ spreadBar L') ⊆ Pbar := by
      refine flatHull_minimal hPbar_flat (Set.union_subset ?_ ?_)
      · rw [← spreadCompletion_flatHull_inl_image hCR.1 (isFlat_of_isLine hL)]
        exact flatHull_minimal hPbar_flat (by
          rintro _ ⟨p, hp, rfl⟩; exact Or.inl ⟨p, subset_flatHull _ (Or.inl hp), rfl⟩)
      · rw [← spreadCompletion_flatHull_inl_image hCR.1 (isFlat_of_isLine hL')]
        exact flatHull_minimal hPbar_flat (by
          rintro _ ⟨p, hp, rfl⟩; exact Or.inl ⟨p, subset_flatHull _ (Or.inr hp), rfl⟩)
    dsimp only [Pbar]
    rw [← spreadCompletion_flatHull_inl_image hCR.1 hP.1]
    refine Set.Subset.antisymm (flatHull_minimal hP2.1 ?_) (by
      rw [spreadCompletion_flatHull_inl_image hCR.1 hP.1]; exact hsub)
    rintro _ ⟨p, hp, rfl⟩
    have hpre := isFlat_preimage_inl_of_isFlat hCR.1 hP2.1
    exact flatHull_minimal hpre (Set.union_subset
      (fun q hq => subset_flatHull _ (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
      (fun q hq => subset_flatHull _ (Or.inr (Or.inl ⟨q, hq, rfl⟩)))) hp
  have hPbar : IsPlane Pbar := by
    rw [hPbar_eq]
    have hLbar := isLine_spreadBar hCR.1 hL
    have hL'bar := isLine_spreadBar hCR.1 hL'
    have hne_bar : spreadBar L ≠ spreadBar L' := by
      intro h
      have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
      rw [preimage_inl_spreadBar, preimage_inl_spreadBar] at this
      exact hConc.ne this
    exact isPlane_flatHull_union_of_ne_of_rank_le_three hLbar hL'bar hne_bar
      ((rank_union_spreadBar_le_three_iff hCR.1 hL hL' hConc.ne).mpr
      (by rw [← rank_flatHull, hP.2]))
  have haP : (Sum.inl a : SpreadCompletion X) ∈ Pbar :=
    Or.inl ⟨a, subset_flatHull _ (Or.inl ha.1), rfl⟩
  have hbP : (Sum.inl b : SpreadCompletion X) ∈ Pbar :=
    Or.inl ⟨b, subset_flatHull _ (Or.inl hb.1), rfl⟩
  have hcP : (Sum.inl c : SpreadCompletion X) ∈ Pbar :=
    Or.inl ⟨c, subset_flatHull _ (Or.inl hc.1), rfl⟩
  have ha'P : (Sum.inl a' : SpreadCompletion X) ∈ Pbar :=
    Or.inl ⟨a', subset_flatHull _ (Or.inr ha'.1), rfl⟩
  have hb'P : (Sum.inl b' : SpreadCompletion X) ∈ Pbar :=
    Or.inl ⟨b', subset_flatHull _ (Or.inr hb'.1), rfl⟩
  have hc'P : (Sum.inl c' : SpreadCompletion X) ∈ Pbar :=
    Or.inl ⟨c', subset_flatHull _ (Or.inr hc'.1), rfl⟩
  have hab' : (Sum.inl a : SpreadCompletion X) ≠ Sum.inl b' :=
    fun h => ha.2 (Sum.inl.inj h ▸ hb'.1)
  have ha'b : (Sum.inl a' : SpreadCompletion X) ≠ Sum.inl b :=
    fun h => hb.2 (Sum.inl.inj h ▸ ha'.1)
  have hac' : (Sum.inl a : SpreadCompletion X) ≠ Sum.inl c' :=
    fun h => ha.2 (Sum.inl.inj h ▸ hc'.1)
  have ha'c : (Sum.inl a' : SpreadCompletion X) ≠ Sum.inl c :=
    fun h => hc.2 (Sum.inl.inj h ▸ ha'.1)
  have hbc' : (Sum.inl b : SpreadCompletion X) ≠ Sum.inl c' :=
    fun h => hb.2 (Sum.inl.inj h ▸ hc'.1)
  have hb'c : (Sum.inl b' : SpreadCompletion X) ≠ Sum.inl c :=
    fun h => hc.2 (Sum.inl.inj h ▸ hb'.1)
  obtain ⟨x, hxab', hxa'b⟩ := hProj_sc.inter_nonempty_of_subset_plane hPbar
    ⟨Sum.inl a, Sum.inl b', hab', rfl⟩ ⟨Sum.inl a', Sum.inl b, ha'b, rfl⟩
    (hPbar.1 _ haP _ hb'P) (hPbar.1 _ ha'P _ hbP)
  obtain ⟨y, hyac', hya'c⟩ := hProj_sc.inter_nonempty_of_subset_plane hPbar
    ⟨Sum.inl a, Sum.inl c', hac', rfl⟩ ⟨Sum.inl a', Sum.inl c, ha'c, rfl⟩
    (hPbar.1 _ haP _ hc'P) (hPbar.1 _ ha'P _ hcP)
  obtain ⟨z, hzbc', hzb'c⟩ := hProj_sc.inter_nonempty_of_subset_plane hPbar
    ⟨Sum.inl b, Sum.inl c', hbc', rfl⟩ ⟨Sum.inl b', Sum.inl c, hb'c, rfl⟩
    (hPbar.1 _ hbP _ hc'P) (hPbar.1 _ hb'P _ hcP)
  have hxP : x ∈ Pbar := hPbar.1 _ haP _ hb'P hxab'
  have hyP : y ∈ Pbar := hPbar.1 _ haP _ hc'P hyac'
  have hzP : z ∈ Pbar := hPbar.1 _ hbP _ hc'P hzbc'
  have huPbar : (Sum.inl u : SpreadCompletion X) ∉ Pbar := by
    intro h
    have : u ∈ (Sum.inl : X → SpreadCompletion X) ⁻¹' Pbar := h
    rw [preimage_inl_spreadBar] at this
    exact huP this
  have hxu : x ≠ Sum.inl u := fun h => huPbar (h ▸ hxP)
  have hLine_xu : IsLine (line x (Sum.inl u)) := ⟨x, Sum.inl u, hxu, rfl⟩
  have hPre_xu : IsLine ((Sum.inl : X → SpreadCompletion X) ⁻¹' line x (Sum.inl u)) :=
    (spreadCompletion_line_inter_carrier hCR.1 hLine_xu ⟨u, refl_right x (Sum.inl u)⟩).1
  have hv_ex : ∃ v : X, Sum.inl v ∈ line x (Sum.inl u) ∧ v ≠ u ∧ Sum.inl v ≠ x := by
    have h3mk : (2 : Cardinal.{u}) < #((Sum.inl : X → SpreadCompletion X) ⁻¹' line x (Sum.inl u)) :=
      lt_of_lt_of_le (by norm_num) (h3 _ hPre_xu)
    cases hx_eq : x with
    | inl x0 =>
      obtain ⟨v, hv, hvu, hvx0⟩ := exists_third_ne_of_two_lt_mk h3mk u x0
      exact ⟨v, by rw [← hx_eq]; exact hv, hvu, fun h => hvx0 (Sum.inl.inj h)⟩
    | inr d =>
      obtain ⟨v, hv, hvu, _⟩ := exists_third_ne_of_two_lt_mk h3mk u u
      exact ⟨v, by rw [← hx_eq]; exact hv, hvu, by simp⟩
  obtain ⟨v, hv_xu, hvu, hvx⟩ := hv_ex
  have huv_sc : (Sum.inl u : SpreadCompletion X) ≠ Sum.inl v :=
    fun h => hvu (Sum.inl.inj h).symm
  have hvP : v ∉ P := by
    intro hvP_mem
    have hvPbar : (Sum.inl v : SpreadCompletion X) ∈ Pbar := Or.inl ⟨v, hvP_mem, rfl⟩
    have hu_xv : Sum.inl u ∈ line x (Sum.inl v) := mem_line_right_of_mem hv_xu hvx.symm
    exact huPbar (hPbar.1 x hxP (Sum.inl v) hvPbar hu_xv)
  have hLine_bar_eq : ∀ p q : X, p ≠ q →
      spreadBar (line p q) = line (Sum.inl p : SpreadCompletion X) (Sum.inl q) := by
    intro p q hpq
    rw [← spreadCompletion_flatHull_inl_image hCR.1 (isFlat_line p q)]
    apply Set.Subset.antisymm
    · refine flatHull_minimal (isFlat_line _ _) ?_
      rintro _ ⟨r, hr, rfl⟩
      exact isFlat_preimage_inl_of_isFlat hCR.1 (isFlat_line (Sum.inl p) (Sum.inl q))
        p (refl_left _ _) q (refl_right _ _) hr
    · exact isFlat_flatHull _ (Sum.inl p)
        (subset_flatHull (Sum.inl '' line p q) ⟨p, refl_left p q, rfl⟩)
        (Sum.inl q) (subset_flatHull (Sum.inl '' line p q) ⟨q, refl_right p q, rfl⟩)
  have hbv : b ≠ v := fun h => hvP (h ▸ subset_flatHull _ (Or.inl hb.1))
  have hua' : u ≠ a' := fun h => huP (h ▸ subset_flatHull _ (Or.inr ha'.1))
  have hau : a ≠ u := fun h => huP (h ▸ subset_flatHull _ (Or.inl ha.1))
  have hvb' : v ≠ b' := fun h => hvP (h ▸ subset_flatHull _ (Or.inr hb'.1))
  let L1 : Set X := L
  set L2 : Set X := line b v
  set L3 : Set X := line u a'
  set L4 : Set X := line a u
  set L5 : Set X := line v b'
  let L6 : Set X := L'
  have hL1 : IsLine L1 := hL
  have hL2 : IsLine L2 := ⟨b, v, hbv, rfl⟩
  have hL3 : IsLine L3 := ⟨u, a', hua', rfl⟩
  have hL4 : IsLine L4 := ⟨a, u, hau, rfl⟩
  have hL5 : IsLine L5 := ⟨v, b', hvb', rfl⟩
  have hL6 : IsLine L6 := hL'
  have hx_ne_a : x ≠ Sum.inl a := by
    intro h; subst h
    have hL_eq : line (Sum.inl a') (Sum.inl b) = spreadBar L := by
      rw [← hLine_bar_eq a' b (fun h => hb.2 (h ▸ ha'.1))]
      have ha'b_in : a' ∈ line a b := by
        have : L' ∩ L = L ∩ L' := Set.inter_comm L' L
        have ha_in_a'b : a ∈ (Sum.inl : X → SpreadCompletion X) ⁻¹' line (Sum.inl a') (Sum.inl b) :=
          hxa'b
        rw [← hLine_bar_eq a' b (fun h => hb.2 (h ▸ ha'.1)), preimage_inl_spreadBar] at ha_in_a'b
        exact mem_line_left_of_mem' ha_in_a'b hab
      rw [hL.line_eq ha.1 hb.1 hab] at ha'b_in
      exact absurd ha'b_in ha'.2
    exact ha'.2 (by
      have : Sum.inl a' ∈ spreadBar L := hL_eq ▸ refl_left _ _
      exact mem_of_inl_mem_spreadBar this)
  have hx_ne_b : x ≠ Sum.inl b := by
    intro h; subst h
    have hb_in : b ∈ line a b' := by
      have : Sum.inl b ∈ spreadBar (line a b') :=
        (hLine_bar_eq a b' (fun h => ha.2 (h ▸ hb'.1))).symm ▸ hxab'
      exact mem_of_inl_mem_spreadBar this
    have hb'_in : b' ∈ L := by
      rw [← hL.line_eq ha.1 hb.1 hab]
      exact mem_line_right_of_mem hb_in hab
    exact hb'.2 hb'_in
  have hx_ne_a' : x ≠ Sum.inl a' := by
    intro h; subst h
    have ha'_in : a' ∈ line a b' := by
      have : Sum.inl a' ∈ spreadBar (line a b') :=
        (hLine_bar_eq a b' (fun h => ha.2 (h ▸ hb'.1))).symm ▸ hxab'
      exact mem_of_inl_mem_spreadBar this
    have ha_in : a ∈ L' := by
      rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
      exact mem_line_left_of_mem' ha'_in ha'b'
    exact ha.2 ha_in
  have hx_ne_b' : x ≠ Sum.inl b' := by
    intro h; subst h
    have hb'_in : b' ∈ line a' b := by
      have : Sum.inl b' ∈ spreadBar (line a' b) :=
        (hLine_bar_eq a' b (fun h => hb.2 (h ▸ ha'.1))).symm ▸ hxa'b
      exact mem_of_inl_mem_spreadBar this
    have hb_in : b ∈ L' := by
      rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
      exact mem_line_right_of_mem hb'_in ha'b'
    exact hb.2 hb_in
  have hSkew35 : Skew L3 L5 := by
    refine ⟨hL3, hL5, ?_⟩
    by_contra hne4
    have hle3 : rank (L3 ∪ L5) ≤ 3 :=
      cardinal_le_nat_of_lt_succ (lt_of_le_of_ne (rank_union_lines_le_four hL3 hL5) hne4)
    have hL35_ne : L3 ≠ L5 := by
      intro h
      have hu5 : u ∈ line v b' := by
        change u ∈ L5; rw [← h]; exact refl_left u a'
      have hx_in : x ∈ spreadBar (line v b') := by
        rw [hLine_bar_eq v b' hvb']
        have h1 : (Sum.inl u : SpreadCompletion X) ∈ line (Sum.inl v) (Sum.inl b') := by
          rw [← hLine_bar_eq v b' hvb']; exact Or.inl ⟨u, hu5, rfl⟩
        have h2 : line (Sum.inl v : SpreadCompletion X) (Sum.inl u) =
            line (Sum.inl v) (Sum.inl b') :=
          line_eq_of_mem (refl_left _ _) h1 (fun he => hvu (Sum.inl.inj he))
        rw [← h2, line_comm]
        exact mem_line_left_of_mem hv_xu huv_sc
      have hb'P : Sum.inl v ∈ Pbar := by
        have h1 : Sum.inl v ∈ line x (Sum.inl b') := by
          rw [hLine_bar_eq v b' hvb'] at hx_in
          exact mem_line_left_of_mem' hx_in hx_ne_b'
        exact hPbar.1 x hxP (Sum.inl b') hb'P h1
      exact hvP (by rwa [← preimage_inl_spreadBar P])
    have hQ := isPlane_flatHull_union_of_ne_of_rank_le_three hL3 hL5 hL35_ne hle3
    set Q := flatHull (L3 ∪ L5)
    have hQbar : IsFlat (spreadBar Q) := isFlat_spreadBar hCR.1 hQ.1
    have huQ : Sum.inl u ∈ spreadBar Q :=
      Or.inl ⟨u, subset_flatHull _ (Or.inl (refl_left u a')), rfl⟩
    have hvQ : Sum.inl v ∈ spreadBar Q :=
      Or.inl ⟨v, subset_flatHull _ (Or.inr (refl_left v b')), rfl⟩
    have ha'Q : Sum.inl a' ∈ spreadBar Q :=
      Or.inl ⟨a', subset_flatHull _ (Or.inl (refl_right u a')), rfl⟩
    have hb'Q : Sum.inl b' ∈ spreadBar Q :=
      Or.inl ⟨b', subset_flatHull _ (Or.inr (refl_right v b')), rfl⟩
    have hxQ : x ∈ spreadBar Q := hQbar (Sum.inl u) huQ (Sum.inl v) hvQ
      (mem_line_left_of_mem hv_xu huv_sc)
    have haQ : Sum.inl a ∈ spreadBar Q := hQbar x hxQ (Sum.inl b') hb'Q
      (by rw [line_comm]; exact mem_line_left_of_mem hxab' hx_ne_b'.symm)
    have hbQ : Sum.inl b ∈ spreadBar Q := hQbar x hxQ (Sum.inl a') ha'Q
      (by rw [line_comm]; exact mem_line_right_of_mem hxa'b hx_ne_a'.symm)
    have hLP : L ⊆ Q := by
      rw [← hL.line_eq ha.1 hb.1 hab]
      exact hQ.1 a (by rwa [← preimage_inl_spreadBar Q]) b (by rwa [← preimage_inl_spreadBar Q])
    have hL'P : L' ⊆ Q := by
      rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
      exact hQ.1 a' (by rwa [← preimage_inl_spreadBar Q]) b' (by rwa [← preimage_inl_spreadBar Q])
    have hPQ : P ⊆ Q := flatHull_minimal hQ.1 (Set.union_subset hLP hL'P)
    have heq : P = Q := h3rk P Q hP.1 hQ.1 hPQ (by rw [hP.2, hQ.2])
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
    exact huP (heq ▸ subset_flatHull _ (Or.inl (refl_left u a')))
  have hSkew24 : Skew L2 L4 := by
    refine ⟨hL2, hL4, ?_⟩
    by_contra hne4
    have hle3 : rank (L2 ∪ L4) ≤ 3 :=
      cardinal_le_nat_of_lt_succ (lt_of_le_of_ne (rank_union_lines_le_four hL2 hL4) hne4)
    have hL24_ne : L2 ≠ L4 := by
      intro h
      have hu2 : u ∈ line b v := by
        change u ∈ L2; rw [h]; exact refl_right a u
      have hx_in : x ∈ spreadBar (line b v) := by
        rw [hLine_bar_eq b v hbv]
        have h1 : (Sum.inl u : SpreadCompletion X) ∈ line (Sum.inl b) (Sum.inl v) := by
          rw [← hLine_bar_eq b v hbv]; exact Or.inl ⟨u, hu2, rfl⟩
        have h2 : line (Sum.inl v : SpreadCompletion X) (Sum.inl u) =
            line (Sum.inl b) (Sum.inl v) :=
          line_eq_of_mem (refl_right _ _) h1 (fun he => hvu (Sum.inl.inj he))
        rw [← h2, line_comm]
        exact mem_line_left_of_mem hv_xu huv_sc
      have hvPbar : Sum.inl v ∈ Pbar := by
        have h1 : Sum.inl v ∈ line x (Sum.inl b) := by
          rw [hLine_bar_eq b v hbv] at hx_in
          rw [line_comm]
          exact mem_line_right_of_mem hx_in hx_ne_b.symm
        exact hPbar.1 x hxP (Sum.inl b) hbP h1
      exact hvP (by rwa [← preimage_inl_spreadBar P])
    have hQ := isPlane_flatHull_union_of_ne_of_rank_le_three hL2 hL4 hL24_ne hle3
    set Q := flatHull (L2 ∪ L4)
    have hQbar : IsFlat (spreadBar Q) := isFlat_spreadBar hCR.1 hQ.1
    have huQ : Sum.inl u ∈ spreadBar Q :=
      Or.inl ⟨u, subset_flatHull _ (Or.inr (refl_right a u)), rfl⟩
    have hvQ : Sum.inl v ∈ spreadBar Q :=
      Or.inl ⟨v, subset_flatHull _ (Or.inl (refl_right b v)), rfl⟩
    have haQ : Sum.inl a ∈ spreadBar Q :=
      Or.inl ⟨a, subset_flatHull _ (Or.inr (refl_left a u)), rfl⟩
    have hbQ : Sum.inl b ∈ spreadBar Q :=
      Or.inl ⟨b, subset_flatHull _ (Or.inl (refl_left b v)), rfl⟩
    have hxQ : x ∈ spreadBar Q := hQbar (Sum.inl u) huQ (Sum.inl v) hvQ
      (mem_line_left_of_mem hv_xu huv_sc)
    have ha'Q : Sum.inl a' ∈ spreadBar Q := hQbar x hxQ (Sum.inl b) hbQ
      (by rw [line_comm]; exact mem_line_left_of_mem hxa'b hx_ne_b.symm)
    have hb'Q : Sum.inl b' ∈ spreadBar Q := hQbar x hxQ (Sum.inl a) haQ
      (by rw [line_comm]; exact mem_line_right_of_mem hxab' hx_ne_a.symm)
    have hLP : L ⊆ Q := by
      rw [← hL.line_eq ha.1 hb.1 hab]
      exact hQ.1 a (by rwa [← preimage_inl_spreadBar Q]) b
        (by rwa [← preimage_inl_spreadBar Q])
    have hL'P : L' ⊆ Q := by
      rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
      exact hQ.1 a' (by rwa [← preimage_inl_spreadBar Q]) b'
        (by rwa [← preimage_inl_spreadBar Q])
    have hPQ : P ⊆ Q := flatHull_minimal hQ.1 (Set.union_subset hLP hL'P)
    have heq : P = Q := h3rk P Q hP.1 hQ.1 hPQ (by rw [hP.2, hQ.2])
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
    exact huP (heq ▸ subset_flatHull _ (Or.inr (refl_right a u)))
  set V := flatHull (insert u P)
  have hV_rk : rank V = 4 := by
    have hrel : relRank P V = 1 := by
      apply le_antisymm
      · calc relRank P V ≤ #({u} : Set X) :=
            relRank_le_mk_of_subset (by rw [Set.union_singleton])
          _ = 1 := Cardinal.mk_singleton u
      · by_contra hlt
        have h0 : relRank P V = 0 := by
          have : relRank P V < (0 + 1 : ℕ) := lt_of_not_ge (by simpa using hlt)
          exact le_antisymm (cardinal_le_nat_of_lt_succ this) zero_le
        obtain ⟨C, hVC, hC0⟩ := exists_set_mk_eq_relRank P V
        have hCe : C = ∅ :=
          Set.isEmpty_coe_sort.mp (Cardinal.mk_eq_zero_iff.mp (hC0.trans h0))
        rw [hCe, Set.union_empty, flatHull_eq_self hP.1] at hVC
        exact huP (hVC (subset_flatHull _ (Set.mem_insert u P)))
    have hPV : flatHull P ⊆ flatHull V :=
      flatHull_minimal (isFlat_flatHull _)
        ((Set.subset_insert u P).trans ((subset_flatHull _).trans (subset_flatHull _)))
    rw [rank_eq_add_relRank hPV
      (hasKExchange_of_hasExchange (isRanked_iff_hasExchange.mp hR) _), hP.2, hrel]
    norm_num
  have hvV : v ∈ V := by
    have hVbar : IsFlat (spreadBar V) := isFlat_spreadBar hCR.1 (isFlat_flatHull _)
    have hxVbar : x ∈ spreadBar V := by
      have hPV : spreadBar P ⊆ spreadBar V := by
        rw [← spreadCompletion_flatHull_inl_image hCR.1 hP.1,
          ← spreadCompletion_flatHull_inl_image hCR.1 (isFlat_flatHull _)]
        exact flatHull_mono (Set.image_mono (Set.Subset.trans (Set.subset_insert u P)
          (subset_flatHull _)))
      exact hPV hxP
    have huVbar : Sum.inl u ∈ spreadBar V := Or.inl ⟨u, subset_flatHull _ (Set.mem_insert u P), rfl⟩
    have hvVbar : Sum.inl v ∈ spreadBar V := hVbar x hxVbar (Sum.inl u) huVbar hv_xu
    rwa [← preimage_inl_spreadBar V]
  have hL35_eq_V : flatHull (L3 ∪ L5) = V := by
    have hsub : flatHull (L3 ∪ L5) ⊆ V :=
      flatHull_minimal (isFlat_flatHull _) (Set.union_subset
        (isFlat_flatHull _ u (subset_flatHull _ (Set.mem_insert u P)) a'
          (subset_flatHull _ (Set.mem_insert_of_mem u (subset_flatHull _ (Or.inr ha'.1)))))
        (isFlat_flatHull _ v hvV b'
          (subset_flatHull _ (Set.mem_insert_of_mem u (subset_flatHull _ (Or.inr hb'.1))))))
    exact h4rk _ _ (isFlat_flatHull _) (isFlat_flatHull _) hsub
      (by rw [rank_flatHull, hSkew35.2.2, hV_rk])
      (by rw [rank_flatHull, hSkew35.2.2]; exact Cardinal.natCast_lt_aleph0)
      (by rw [rank_flatHull, hSkew35.2.2])
  have hL24_eq_V : flatHull (L2 ∪ L4) = V := by
    have hsub : flatHull (L2 ∪ L4) ⊆ V :=
      flatHull_minimal (isFlat_flatHull _) (Set.union_subset
        (isFlat_flatHull _ b (subset_flatHull _ (Set.mem_insert_of_mem u
        (subset_flatHull _ (Or.inl hb.1)))) v hvV)
        (isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem u
        (subset_flatHull _ (Or.inl ha.1)))) u
          (subset_flatHull _ (Set.mem_insert u P))))
    exact h4rk _ _ (isFlat_flatHull _) (isFlat_flatHull _) hsub
      (by rw [rank_flatHull, hSkew24.2.2, hV_rk])
      (by rw [rank_flatHull, hSkew24.2.2]; exact Cardinal.natCast_lt_aleph0)
      (by rw [rank_flatHull, hSkew24.2.2])
  obtain ⟨L0, hL0_cop, hcL0⟩ := exists_coplanar_line_of_skew hWM hSkew35 (by
    rw [hL35_eq_V]
    exact subset_flatHull _ (Set.mem_insert_of_mem u (subset_flatHull _ (Or.inl hc.1))))
  obtain ⟨L7, hL7_cop, hc'L7⟩ := exists_coplanar_line_of_skew hWM hSkew24 (by
    rw [hL24_eq_V]
    exact subset_flatHull _ (Set.mem_insert_of_mem u (subset_flatHull _ (Or.inr hc'.1))))
  have hL0 : IsLine L0 := hL0_cop.1
  have hL7 : IsLine L7 := hL7_cop.1
  -- All 8 lines form a Gallucci configuration:
  have hSkew13 : Skew L1 L3 := by
    refine ⟨hL1, hL3, ?_⟩
    by_contra hne4
    have hle3 : rank (L1 ∪ L3) ≤ 3 :=
      cardinal_le_nat_of_lt_succ (lt_of_le_of_ne (rank_union_lines_le_four hL1 hL3) hne4)
    have hne : L1 ≠ L3 :=
      fun h => huP (subset_flatHull _ (Or.inl (by change u ∈ L1; rw [h]; exact refl_left u a')))
    have hQ := isPlane_flatHull_union_of_ne_of_rank_le_three hL1 hL3 hne hle3
    have hPQ : P ⊆ flatHull (L1 ∪ L3) := by
      have ha'Q : a' ∈ flatHull (L1 ∪ L3) := subset_flatHull _ (Or.inr (refl_right u a'))
      have heq := plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL1
        (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
        (subset_flatHull _ (Or.inr ha'.1)) ha'.2
      rw [heq]
      exact flatHull_minimal hQ.1 (Set.insert_subset ha'Q
        (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
    have heq := h3rk P _ hP.1 hQ.1 hPQ (by rw [hP.2, hQ.2])
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
    exact huP (heq ▸ subset_flatHull _ (Or.inr (refl_left u a')))
  have hSkew15 : Skew L1 L5 := by
    refine ⟨hL1, hL5, ?_⟩
    by_contra hne4
    have hle3 : rank (L1 ∪ L5) ≤ 3 :=
      cardinal_le_nat_of_lt_succ (lt_of_le_of_ne (rank_union_lines_le_four hL1 hL5) hne4)
    have hne : L1 ≠ L5 :=
      fun h => hvP (subset_flatHull _ (Or.inl (by change v ∈ L1; rw [h]; exact refl_left v b')))
    have hQ := isPlane_flatHull_union_of_ne_of_rank_le_three hL1 hL5 hne hle3
    have hPQ : P ⊆ flatHull (L1 ∪ L5) := by
      have hb'Q : b' ∈ flatHull (L1 ∪ L5) := subset_flatHull _ (Or.inr (refl_right v b'))
      have heq := plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL1
        (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
        (subset_flatHull _ (Or.inr hb'.1)) hb'.2
      rw [heq]
      exact flatHull_minimal hQ.1 (Set.insert_subset hb'Q
        (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
    have heq := h3rk P _ hP.1 hQ.1 hPQ (by rw [hP.2, hQ.2])
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
    exact hvP (heq ▸ subset_flatHull _ (Or.inr (refl_left v b')))
  have hSkew26 : Skew L2 L6 := by
    refine ⟨hL2, hL6, ?_⟩
    by_contra hne4
    have hle3 : rank (L2 ∪ L6) ≤ 3 :=
      cardinal_le_nat_of_lt_succ (lt_of_le_of_ne (rank_union_lines_le_four hL2 hL6) hne4)
    have hne : L2 ≠ L6 :=
      fun h => hvP (subset_flatHull _ (Or.inr (by change v ∈ L6; rw [← h]; exact refl_right b v)))
    have hQ := isPlane_flatHull_union_of_ne_of_rank_le_three hL2 hL6 hne hle3
    have hPQ : P ⊆ flatHull (L2 ∪ L6) := by
      have hbQ : b ∈ flatHull (L2 ∪ L6) := subset_flatHull _ (Or.inl (refl_left b v))
      have heq := plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL6
        (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
        (subset_flatHull _ (Or.inl hb.1)) hb.2
      rw [heq]
      exact flatHull_minimal hQ.1 (Set.insert_subset hbQ
        (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
    have heq := h3rk P _ hP.1 hQ.1 hPQ (by rw [hP.2, hQ.2])
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
    exact hvP (heq ▸ subset_flatHull _ (Or.inl (refl_right b v)))
  have hSkew46 : Skew L4 L6 := by
    refine ⟨hL4, hL6, ?_⟩
    by_contra hne4
    have hle3 : rank (L4 ∪ L6) ≤ 3 :=
      cardinal_le_nat_of_lt_succ (lt_of_le_of_ne (rank_union_lines_le_four hL4 hL6) hne4)
    have hne : L4 ≠ L6 :=
      fun h => huP (subset_flatHull _ (Or.inr (by change u ∈ L6; rw [← h]; exact refl_right a u)))
    have hQ := isPlane_flatHull_union_of_ne_of_rank_le_three hL4 hL6 hne hle3
    have hPQ : P ⊆ flatHull (L4 ∪ L6) := by
      have haQ : a ∈ flatHull (L4 ∪ L6) := subset_flatHull _ (Or.inl (refl_left a u))
      have heq := plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL6
        (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
        (subset_flatHull _ (Or.inl ha.1)) ha.2
      rw [heq]
      exact flatHull_minimal hQ.1 (Set.insert_subset haQ
        (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
    have heq := h3rk P _ hP.1 hQ.1 hPQ (by rw [hP.2, hQ.2])
      (by rw [hP.2]; exact Cardinal.natCast_lt_aleph0) (by rw [hP.2])
    exact huP (heq ▸ subset_flatHull _ (Or.inl (refl_right a u)))
  have hL0_in : L0 ∈ coplanarLines ({L1, L3, L5} : Set (Set X)) := by
    refine ⟨hL0, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · exact rank_union_le_three_of_inter_nonempty hL1 hL0 ⟨c, hc.1, hcL0⟩
    · exact hL0_cop.2 L3 (by simp)
    · exact hL0_cop.2 L5 (by simp)
  have hL2_in : L2 ∈ coplanarLines ({L1, L3, L5} : Set (Set X)) := by
    refine ⟨hL2, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · exact rank_union_le_three_of_inter_nonempty hL1 hL2 ⟨b, hb.1, refl_left b v⟩
    · rw [← rank_union_spreadBar_le_three_iff hCR.1 hL3 hL2
      (fun h => hvP (subset_flatHull _ (Or.inl (by
        have : L2 ≠ L3 := fun he => by
          have hb3 : b ∈ L3 := he ▸ refl_left b v
          have h1 : b ∈ flatHull (L3 ∪ L5) := subset_flatHull _ (Or.inl hb3)
          have hle3 := rank_union_le_three_of_inter_nonempty hL1 hL3 ⟨b, hb.1, hb3⟩
          rw [hSkew13.2.2] at hle3; norm_num at hle3
        exact absurd h.symm this))))]
      have hx_in : x ∈ spreadBar L3 ∪ spreadBar L2 → True := fun _ => trivial
      have hsub : spreadBar L3 ∪ spreadBar L2 ⊆ flatHull ({Sum.inl u, Sum.inl v, Sum.inl a'} :
        Set (SpreadCompletion X)) := by
        rw [hLine_bar_eq u a' hua', hLine_bar_eq b v hbv]
        refine Set.union_subset ?_ ?_
        · exact isFlat_flatHull _ _ (subset_flatHull _ (by simp)) _ (subset_flatHull _ (by simp))
        · have hx_uv : x ∈ flatHull ({Sum.inl u, Sum.inl v, Sum.inl a'} :
          Set (SpreadCompletion X)) :=
            isFlat_flatHull _ (Sum.inl u) (subset_flatHull _ (by simp))
              (Sum.inl v) (subset_flatHull _ (by simp))
              (mem_line_left_of_mem hv_xu huv_sc)
          have hb_in : Sum.inl b ∈ flatHull ({Sum.inl u, Sum.inl v, Sum.inl a'} :
            Set (SpreadCompletion X)) :=
            isFlat_flatHull _ x hx_uv (Sum.inl a') (subset_flatHull _ (by simp))
              (by rw [line_comm]; exact mem_line_right_of_mem hxa'b hx_ne_a'.symm)
          exact isFlat_flatHull _ _ hb_in _ (subset_flatHull _ (by simp))
      exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three _ _ _)
    · exact rank_union_le_three_of_inter_nonempty hL5 hL2 ⟨v, refl_left v b', refl_right b v⟩
  have hL4_in : L4 ∈ coplanarLines ({L1, L3, L5} : Set (Set X)) := by
    refine ⟨hL4, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · exact rank_union_le_three_of_inter_nonempty hL1 hL4 ⟨a, ha.1, refl_left a u⟩
    · exact rank_union_le_three_of_inter_nonempty hL3 hL4 ⟨u, refl_left u a', refl_right a u⟩
    · have hne54 : L5 ≠ L4 := by
        intro h
        have ha5 : a ∈ L5 := h ▸ refl_left a u
        have hle3 := rank_union_le_three_of_inter_nonempty hL1 hL5 ⟨a, ha.1, ha5⟩
        rw [hSkew15.2.2] at hle3; norm_num at hle3
      rw [← rank_union_spreadBar_le_three_iff hCR.1 hL5 hL4 hne54]
      have hsub : spreadBar L5 ∪ spreadBar L4 ⊆ flatHull ({Sum.inl u, Sum.inl v, Sum.inl b'} :
        Set (SpreadCompletion X)) := by
        rw [hLine_bar_eq v b' hvb', hLine_bar_eq a u hau]
        refine Set.union_subset ?_ ?_
        · exact isFlat_flatHull _ _ (subset_flatHull _ (by simp)) _ (subset_flatHull _ (by simp))
        · have hx_uv : x ∈ flatHull ({Sum.inl u, Sum.inl v, Sum.inl b'} :
          Set (SpreadCompletion X)) :=
            isFlat_flatHull _ (Sum.inl u) (subset_flatHull _ (by simp))
              (Sum.inl v) (subset_flatHull _ (by simp))
              (mem_line_left_of_mem hv_xu huv_sc)
          have ha_in : Sum.inl a ∈ flatHull ({Sum.inl u, Sum.inl v, Sum.inl b'} :
            Set (SpreadCompletion X)) :=
            isFlat_flatHull _ x hx_uv (Sum.inl b') (subset_flatHull _ (by simp))
              (by rw [line_comm]; exact mem_line_left_of_mem hxab' hx_ne_b'.symm)
          exact isFlat_flatHull _ _ ha_in _ (subset_flatHull _ (by simp))
      exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three _ _ _)
  have hL6_in : L6 ∈ coplanarLines ({L1, L3, L5} : Set (Set X)) := by
    refine ⟨hL6, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · exact rank_union_le_three_of_inter_nonempty hL1 hL6 (hConc.2.2.exists)
    · exact rank_union_le_three_of_inter_nonempty hL3 hL6 ⟨a', refl_right u a', ha'.1⟩
    · exact rank_union_le_three_of_inter_nonempty hL5 hL6 ⟨b', refl_right v b', hb'.1⟩
  have hSkewEven :=
    isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hSkew13 hSkew35 hSkew15
  have hL7_in : L7 ∈ coplanarLines ({L2, L4, L6} : Set (Set X)) := by
    refine ⟨hL7, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · exact hL7_cop.2 L2 (by simp)
    · exact hL7_cop.2 L4 (by simp)
    · exact rank_union_le_three_of_inter_nonempty hL6 hL7 ⟨c', hc'.1, hc'L7⟩
  have hL1_in : L1 ∈ coplanarLines ({L2, L4, L6} : Set (Set X)) := by
    refine ⟨hL1, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · rw [Set.union_comm]; exact hL2_in.2 L1 (by simp)
    · rw [Set.union_comm]; exact hL4_in.2 L1 (by simp)
    · rw [Set.union_comm]; exact hL6_in.2 L1 (by simp)
  have hL3_in : L3 ∈ coplanarLines ({L2, L4, L6} : Set (Set X)) := by
    refine ⟨hL3, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · rw [Set.union_comm]; exact hL2_in.2 L3 (by simp)
    · rw [Set.union_comm]; exact hL4_in.2 L3 (by simp)
    · rw [Set.union_comm]; exact hL6_in.2 L3 (by simp)
  have hL5_in : L5 ∈ coplanarLines ({L2, L4, L6} : Set (Set X)) := by
    refine ⟨hL5, fun F hF => ?_⟩
    rcases hF with rfl | rfl | rfl
    · rw [Set.union_comm]; exact hL2_in.2 L5 (by simp)
    · rw [Set.union_comm]; exact hL4_in.2 L5 (by simp)
    · rw [Set.union_comm]; exact hL6_in.2 L5 (by simp)
  have hSkewOdd :=
    isSkewFamily_coplanarLines_of_isProaffine_of_isRegular hPA hReg hSkew24 hSkew46 hSkew26
  have hL0_ne_L2 : L0 ≠ L2 := by
    intro h
    have hc2 : c ∈ L2 := h ▸ hcL0
    have hL1_eq : L1 = L2 := hL1.eq_of_mem_two hL2 hc.1 hb.1 hc2 (refl_left b v) hbc.symm
    exact hvP (subset_flatHull _ (Or.inl (by change v ∈ L1; rw [hL1_eq]; exact refl_right b v)))
  have hL0_ne_L4 : L0 ≠ L4 := by
    intro h
    have hc4 : c ∈ L4 := h ▸ hcL0
    have hL1_eq : L1 = L4 := hL1.eq_of_mem_two hL4 hc.1 ha.1 hc4 (refl_left a u) hac.symm
    exact huP (subset_flatHull _ (Or.inl (by change u ∈ L1; rw [hL1_eq]; exact refl_right a u)))
  have hL0_ne_L6 : L0 ≠ L6 := fun h => hc.2 (by change c ∈ L6; rw [← h]; exact hcL0)
  have hL2_ne_L4 : L2 ≠ L4 := by
    intro h
    have h4le2 : (4 : Cardinal.{u}) = 2 := by
      rw [← hSkew24.2.2, h, Set.union_self]
      exact ((isLine_iff_isFlat_and_rank_eq_two L4).mp hL4).2
    norm_num at h4le2
  have hL2_ne_L6 : L2 ≠ L6 :=
    fun h => hvP (subset_flatHull _ (Or.inr (by change v ∈ L6; rw [← h]; exact refl_right b v)))
  have hL4_ne_L6 : L4 ≠ L6 :=
    fun h => huP (subset_flatHull _ (Or.inr (by change u ∈ L6; rw [← h]; exact refl_right a u)))
  have hL1_ne_L3 : L1 ≠ L3 :=
    fun h => huP (subset_flatHull _ (Or.inl (by change u ∈ L1; rw [h]; exact refl_left u a')))
  have hL1_ne_L5 : L1 ≠ L5 :=
    fun h => hvP (subset_flatHull _ (Or.inl (by change v ∈ L1; rw [h]; exact refl_left v b')))
  have hL1_ne_L7 : L1 ≠ L7 :=
    fun h => hc'.2 (by change c' ∈ L1; rw [h]; exact hc'L7)
  have hL3_ne_L5 : L3 ≠ L5 := by
    intro h
    have h4le2 : (4 : Cardinal.{u}) = 2 := by
      rw [← hSkew35.2.2, h, Set.union_self]
      exact ((isLine_iff_isFlat_and_rank_eq_two L5).mp hL5).2
    norm_num at h4le2
  have hL3_ne_L7 : L3 ≠ L7 := by
    intro h
    have hc'3 : c' ∈ L3 := h.symm ▸ hc'L7
    have hL6_eq : L6 = L3 := hL6.eq_of_mem_two hL3 hc'.1 ha'.1 hc'3 (refl_right u a') ha'c'.symm
    exact huP (subset_flatHull _ (Or.inr (by change u ∈ L6; rw [hL6_eq]; exact refl_left u a')))
  have hL5_ne_L7 : L5 ≠ L7 := by
    intro h
    have hc'5 : c' ∈ L5 := h.symm ▸ hc'L7
    have hL6_eq : L6 = L5 := hL6.eq_of_mem_two hL5 hc'.1 hb'.1 hc'5 (refl_right v b') hb'c'.symm
    exact hvP (subset_flatHull _ (Or.inr (by change v ∈ L6; rw [hL6_eq]; exact refl_left v b')))
  let Lcfg : Fin 8 → Set X := fun i => match i with
    | 0 => L0 | 1 => L1 | 2 => L2 | 3 => L3
    | 4 => L4 | 5 => L5 | 6 => L6 | 7 => L7
  have hEven_mem : ∀ i : Fin 8, i.val % 2 = 0 →
      Lcfg i ∈ coplanarLines ({L1, L3, L5} : Set (Set X)) := by
    intro i hi; fin_cases i <;>
    first | exact hL0_in | exact hL2_in | exact hL4_in | exact hL6_in | simp at hi
  have hOdd_mem : ∀ i : Fin 8, i.val % 2 = 1 →
      Lcfg i ∈ coplanarLines ({L2, L4, L6} : Set (Set X)) := by
    intro i hi; fin_cases i <;>
    first | exact hL1_in | exact hL3_in | exact hL5_in | exact hL7_in | simp at hi
  have hEven_ne_Odd : ∀ E ∈ coplanarLines ({L1, L3, L5} : Set (Set X)),
      ∀ O ∈ coplanarLines ({L2, L4, L6} : Set (Set X)), E ≠ O := by
    intro E hE O hO hEO
    subst hEO
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      by_cases hE2 : E = L2
      · subst hE2; rw [← hSkew24.2.2, Set.union_comm]; exact hO.2 L4 (by simp)
      · rw [← (hSkewEven.2 E hE L2 hL2_in hE2).2.2, Set.union_comm]; exact hO.2 L2 (by simp)
    norm_num at h4le3
  have hInj_cfg : Function.Injective Lcfg := by
    intro i j hij
    by_cases hpar : i.val % 2 = j.val % 2
    · by_contra hne
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hne
        | exact absurd hpar (by decide)
        | exact absurd hij ‹_›
        | exact absurd hij.symm ‹_›
    · exfalso
      by_cases hi : i.val % 2 = 0
      · exact hEven_ne_Odd _ (hEven_mem i hi) _ (hOdd_mem j (by omega)) hij
      · exact hEven_ne_Odd _ (hEven_mem j (by omega)) _ (hOdd_mem i (by omega)) hij.symm
  have hCfg : IsGallucciConfig Lcfg := by
    refine ⟨fun i => ?_, hInj_cfg, fun i j hij hd1 hd2 => ⟨fun hpar => ?_, fun hpar => ?_⟩⟩
    · by_cases hi : i.val % 2 = 0
      · exact (hEven_mem i hi).1
      · exact (hOdd_mem i (by omega)).1
    · by_cases hi : i.val % 2 = 0
      · exact (hSkewEven.2 _ (hEven_mem i hi) _ (hEven_mem j
        (hpar.symm.trans hi)) (hInj_cfg.ne hij)).2.2
      · exact (hSkewOdd.2 _ (hOdd_mem i (by omega)) _ (hOdd_mem j (by omega)) (hInj_cfg.ne hij)).2.2
    · have hle3_eo : ∀ p q : Fin 8, p.val % 2 = 0 → q.val % 2 = 1 →
          q.val - p.val < 7 → rank (Lcfg p ∪ Lcfg q) ≤ 3 := by
        intro p q hp hq hqp
        by_cases hq7 : q = 7
        · subst hq7
          have hp0 : p ≠ 0 := by intro h; subst h; simp at hqp
          have hp_mem : Lcfg p ∈ ({L2, L4, L6} : Set (Set X)) := by
            fin_cases p <;>
              first
              | exact absurd hp (by decide)
              | exact absurd rfl hp0
              | simp [Lcfg]
          exact hL7_in.2 (Lcfg p) hp_mem
        · have hq_mem : Lcfg q ∈ ({L1, L3, L5} : Set (Set X)) := by
            fin_cases q <;>
              first
              | exact absurd hq (by decide)
              | exact absurd rfl hq7
              | simp [Lcfg]
          rw [Set.union_comm]
          exact (hEven_mem p hp).2 (Lcfg q) hq_mem
      have hle3 : rank (Lcfg i ∪ Lcfg j) ≤ 3 := by
        by_cases hi : i.val % 2 = 0
        · exact hle3_eo i j hi (by omega) hd2
        · rw [Set.union_comm]; exact hle3_eo j i (by omega) (by omega) hd1
      have hLi : IsLine (Lcfg i) := by
        by_cases hi : i.val % 2 = 0
        · exact (hEven_mem i hi).1
        · exact (hOdd_mem i (by omega)).1
      have hLj : IsLine (Lcfg j) := by
        by_cases hj : j.val % 2 = 0
        · exact (hEven_mem j hj).1
        · exact (hOdd_mem j (by omega)).1
      have hPij :=
        isPlane_flatHull_union_of_ne_of_rank_le_three hLi hLj (hInj_cfg.ne hij) hle3
      rw [← rank_flatHull, hPij.2]
  have hCop07 : Coplanar L0 L7 := hG Lcfg hCfg
  have hL0_ne_L7 : L0 ≠ L7 := hInj_cfg.ne (show (0 : Fin 8) ≠ 7 by decide)
  have hCop07_bar : rank (spreadBar L0 ∪ spreadBar L7) ≤ 3 :=
    (rank_union_spreadBar_le_three_iff hCR.1 hL0 hL7 hL0_ne_L7).mpr hCop07.2.2
  obtain ⟨w, hw0, hw7⟩ := projective_inter_of_coplanar hProj_sc
    (isLine_spreadBar hCR.1 hL0) (isLine_spreadBar hCR.1 hL7)
    (fun h => hL0_ne_L7 (by
      have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
      rwa [preimage_inl_spreadBar, preimage_inl_spreadBar] at this))
    hCop07_bar
  -- Deduce collinearity of x, y, z in SpreadCompletion X:
  have hP47 : IsPlane (flatHull (spreadBar L4 ∪ spreadBar L7)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three
      (isLine_spreadBar hCR.1 hL4) (isLine_spreadBar hCR.1 hL7)
      (fun h => hEven_ne_Odd L4 hL4_in L7 hL7_in (by
        have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
        rwa [preimage_inl_spreadBar, preimage_inl_spreadBar] at this))
      ((rank_union_spreadBar_le_three_iff hCR.1 hL4 hL7 (hEven_ne_Odd L4 hL4_in L7 hL7_in)).mpr
        (hL7_in.2 L4 (by simp)))
  have hP03 : IsPlane (flatHull (spreadBar L0 ∪ spreadBar L3)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three
      (isLine_spreadBar hCR.1 hL0) (isLine_spreadBar hCR.1 hL3)
      (fun h => hEven_ne_Odd L0 hL0_in L3 hL3_in (by
        have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
        rwa [preimage_inl_spreadBar, preimage_inl_spreadBar] at this))
      ((rank_union_spreadBar_le_three_iff hCR.1 hL0 hL3 (hEven_ne_Odd L0 hL0_in L3 hL3_in)).mpr
        (by rw [Set.union_comm]; exact hL0_in.2 L3 (by simp)))
  have hP47_ne_P03 : flatHull (spreadBar L4 ∪ spreadBar L7) ≠
    flatHull (spreadBar L0 ∪ spreadBar L3) := by
    intro heq
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 := by
      have hSkew04 := hSkewEven.2 L0 hL0_in L4 hL4_in hL0_ne_L4
      have hnot3 : ¬ rank (spreadBar L0 ∪ spreadBar L4) ≤ 3 := by
        rw [rank_union_spreadBar_le_three_iff hCR.1 hL0 hL4 hL0_ne_L4, hSkew04.2.2]; norm_num
      have hle : rank (spreadBar L0 ∪ spreadBar L4) ≤ 3 := by
        calc rank (spreadBar L0 ∪ spreadBar L4) ≤
          rank (flatHull (spreadBar L0 ∪ spreadBar L3)) :=
              rank_mono (Set.union_subset
                (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
                (heq ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
          _ = 3 := hP03.2
      exact absurd hle hnot3
    norm_num at h4le3
  have hyu : y ≠ Sum.inl u := fun h => huPbar (h ▸ hyP)
  have hw_yu : w ∈ line y (Sum.inl u) := by
    have hy47 : y ∈ flatHull (spreadBar L4 ∪ spreadBar L7) :=
      hP47.1 (Sum.inl a) (subset_flatHull _ (Or.inl (Or.inl ⟨a, refl_left a u, rfl⟩)))
        (Sum.inl c') (subset_flatHull _ (Or.inr (Or.inl ⟨c', hc'L7, rfl⟩))) hyac'
    have hy03 : y ∈ flatHull (spreadBar L0 ∪ spreadBar L3) :=
      hP03.1 (Sum.inl a') (subset_flatHull _ (Or.inr (Or.inl ⟨a', refl_right u a', rfl⟩)))
        (Sum.inl c) (subset_flatHull _ (Or.inl (Or.inl ⟨c, hcL0, rfl⟩))) hya'c
    rw [← inter_planes_eq_line h3rk_sc hP47 hP03 hP47_ne_P03 hy47 hy03
      (subset_flatHull _ (Or.inl (Or.inl ⟨u, refl_right a u, rfl⟩)))
      (subset_flatHull _ (Or.inr (Or.inl ⟨u, refl_left u a', rfl⟩))) hyu]
    exact ⟨subset_flatHull _ (Or.inr hw7), subset_flatHull _ (Or.inl hw0)⟩
  have hP27 : IsPlane (flatHull (spreadBar L2 ∪ spreadBar L7)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three
      (isLine_spreadBar hCR.1 hL2) (isLine_spreadBar hCR.1 hL7)
      (fun h => hEven_ne_Odd L2 hL2_in L7 hL7_in (by
        have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
        rwa [preimage_inl_spreadBar, preimage_inl_spreadBar] at this))
      ((rank_union_spreadBar_le_three_iff hCR.1 hL2 hL7 (hEven_ne_Odd L2 hL2_in L7 hL7_in)).mpr
        (hL7_in.2 L2 (by simp)))
  have hP05 : IsPlane (flatHull (spreadBar L0 ∪ spreadBar L5)) :=
    isPlane_flatHull_union_of_ne_of_rank_le_three
      (isLine_spreadBar hCR.1 hL0) (isLine_spreadBar hCR.1 hL5)
      (fun h => hEven_ne_Odd L0 hL0_in L5 hL5_in (by
        have := congrArg (fun S => (Sum.inl : X → SpreadCompletion X) ⁻¹' S) h
        rwa [preimage_inl_spreadBar, preimage_inl_spreadBar] at this))
      ((rank_union_spreadBar_le_three_iff hCR.1 hL0 hL5 (hEven_ne_Odd L0 hL0_in L5 hL5_in)).mpr
        (by rw [Set.union_comm]; exact hL0_in.2 L5 (by simp)))
  have hP27_ne_P05 : flatHull (spreadBar L2 ∪ spreadBar L7) ≠
    flatHull (spreadBar L0 ∪ spreadBar L5) := by
    intro heq
    have hSkew02 := hSkewEven.2 L0 hL0_in L2 hL2_in hL0_ne_L2
    have hnot3 : ¬ rank (spreadBar L0 ∪ spreadBar L2) ≤ 3 := by
      rw [rank_union_spreadBar_le_three_iff hCR.1 hL0 hL2 hL0_ne_L2, hSkew02.2.2]; norm_num
    have hle : rank (spreadBar L0 ∪ spreadBar L2) ≤ 3 := by
      calc rank (spreadBar L0 ∪ spreadBar L2) ≤ rank (flatHull (spreadBar L0 ∪ spreadBar L5)) :=
            rank_mono (Set.union_subset
              (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
              (heq ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
        _ = 3 := hP05.2
    exact absurd hle hnot3
  have hvPbar : (Sum.inl v : SpreadCompletion X) ∉ Pbar := by
    intro h; exact hvP (by rwa [← preimage_inl_spreadBar P])
  have hzv : z ≠ Sum.inl v := fun h => hvPbar (h ▸ hzP)
  have hw_zv : w ∈ line z (Sum.inl v) := by
    have hz27 : z ∈ flatHull (spreadBar L2 ∪ spreadBar L7) :=
      hP27.1 (Sum.inl b) (subset_flatHull _ (Or.inl (Or.inl ⟨b, refl_left b v, rfl⟩)))
        (Sum.inl c') (subset_flatHull _ (Or.inr (Or.inl ⟨c', hc'L7, rfl⟩))) hzbc'
    have hz05 : z ∈ flatHull (spreadBar L0 ∪ spreadBar L5) :=
      hP05.1 (Sum.inl b') (subset_flatHull _ (Or.inr (Or.inl ⟨b', refl_right v b', rfl⟩)))
        (Sum.inl c) (subset_flatHull _ (Or.inl (Or.inl ⟨c, hcL0, rfl⟩))) hzb'c
    rw [← inter_planes_eq_line h3rk_sc hP27 hP05 hP27_ne_P05 hz27 hz05
      (subset_flatHull _ (Or.inl (Or.inl ⟨v, refl_right b v, rfl⟩)))
      (subset_flatHull _ (Or.inr (Or.inl ⟨v, refl_left v b', rfl⟩))) hzv]
    exact ⟨subset_flatHull _ (Or.inr hw7), subset_flatHull _ (Or.inl hw0)⟩
  -- x, y, z are pairwise distinct:
  have hxy : x ≠ y := by
    intro h; subst h
    have hx_a : x = Sum.inl a := by
      have hne_ab'c' : line (Sum.inl a : SpreadCompletion X) (Sum.inl b') ≠
        line (Sum.inl a) (Sum.inl c') := by
        intro heq
        have hc'_in : c' ∈ line a b' := by
          have h : c' ∈ Sum.inl ⁻¹' spreadBar (line a b') :=
            (hLine_bar_eq a b' (fun h => ha.2 (h ▸ hb'.1))).symm ▸ (heq ▸ refl_right _ _)
          rwa [preimage_inl_spreadBar] at h
        have ha_in : a ∈ L' := by
          rw [← hL'.line_eq hb'.1 hc'.1 hb'c']
          exact mem_line_left_of_mem hc'_in hb'c'
        exact ha.2 ha_in
      have hsing := line_inter_eq_singleton_of_ne ⟨_, _, hab', rfl⟩ ⟨_, _, hac', rfl⟩ hne_ab'c'
        (show Sum.inl a ∈ line (Sum.inl a) (Sum.inl b') ∩ line (Sum.inl a) (Sum.inl c') from
          ⟨by dsimp [line]; exact refl_left _ _, by dsimp [line]; exact refl_left _ _⟩)
      exact Set.mem_singleton_iff.mp (hsing ▸ ⟨hxab', hyac'⟩)
    exact hx_ne_a hx_a
  have hxz : x ≠ z := by
    intro h; subst h
    have hx_b' : x = Sum.inl b' := by
      have hne_ab'c : line (Sum.inl a : SpreadCompletion X) (Sum.inl b') ≠
        line (Sum.inl b') (Sum.inl c) := by
        intro heq
        have hc_in : c ∈ line a b' := by
          have h : c ∈ Sum.inl ⁻¹' spreadBar (line a b') :=
            (hLine_bar_eq a b' (fun h => ha.2 (h ▸ hb'.1))).symm ▸ (heq ▸ refl_right _ _)
          rwa [preimage_inl_spreadBar] at h
        have hb'_in : b' ∈ L := by
          rw [← hL.line_eq ha.1 hc.1 hac]
          exact mem_line_right_of_mem hc_in hac
        exact hb'.2 hb'_in
      have hsing := line_inter_eq_singleton_of_ne ⟨_, _, hab', rfl⟩ ⟨_, _, hb'c, rfl⟩ hne_ab'c
        (show Sum.inl b' ∈ line (Sum.inl a) (Sum.inl b') ∩ line (Sum.inl b') (Sum.inl c) from
          ⟨by dsimp [line]; exact refl_right _ _, by dsimp [line]; exact refl_left _ _⟩)
      exact Set.mem_singleton_iff.mp (hsing ▸ ⟨hxab', hzb'c⟩)
    exact hx_ne_b' hx_b'
  have hyz : y ≠ z := by
    intro h; subst h
    have hy_c' : y = Sum.inl c' := by
      have hne_ac'bc' : line (Sum.inl a : SpreadCompletion X) (Sum.inl c') ≠
        line (Sum.inl b) (Sum.inl c') := by
        intro heq
        have hb_in : b ∈ line a c' := by
          have h : b ∈ Sum.inl ⁻¹' spreadBar (line a c') :=
            (hLine_bar_eq a c' (fun h => ha.2 (h ▸ hc'.1))).symm ▸ (heq ▸ refl_left _ _)
          rwa [preimage_inl_spreadBar] at h
        have hc'_in : c' ∈ L := by
          rw [← hL.line_eq ha.1 hb.1 hab]
          exact mem_line_right_of_mem hb_in hab
        exact hc'.2 hc'_in
      have hsing := line_inter_eq_singleton_of_ne ⟨_, _, hac', rfl⟩ ⟨_, _, hbc', rfl⟩ hne_ac'bc'
        (show Sum.inl c' ∈ line (Sum.inl a) (Sum.inl c') ∩ line (Sum.inl b) (Sum.inl c') from
          ⟨by dsimp [line]; exact refl_right _ _, by dsimp [line]; exact refl_right _ _⟩)
      exact Set.mem_singleton_iff.mp (hsing ▸ ⟨hyac', hzbc'⟩)
    have hc'_in : c' ∈ line a' c := by
      have h : c' ∈ Sum.inl ⁻¹' spreadBar (line a' c) := by
        change Sum.inl c' ∈ spreadBar (line a' c)
        rw [hLine_bar_eq a' c (fun h => hc.2 (h ▸ ha'.1)), ← hy_c']
        exact hya'c
      rwa [preimage_inl_spreadBar] at h
    have hc_in : c ∈ L' := by
      rw [← hL'.line_eq ha'.1 hc'.1 ha'c']
      exact mem_line_right_of_mem hc'_in ha'c'
    exact hc.2 hc_in
  have hwPbar : w ∉ Pbar := by
    intro hw_in
    have hwy : w = y := by
      by_contra hne
      exact huPbar (hPbar.1 y hyP w hw_in (mem_line_right_of_mem hw_yu (Ne.symm hne)))
    have hwz : w = z := by
      by_contra hne
      exact hvPbar (hPbar.1 z hzP w hw_in (mem_line_right_of_mem hw_zv (Ne.symm hne)))
    exact hyz (hwy.symm.trans hwz)
  have hx_yz : x ∈ line y z := by
    have hLyz : IsLine (line y z) := ⟨y, z, hyz, rfl⟩
    have hQ := isPlane_flatHull_insert hLyz (fun h => hwPbar (hPbar.1 y hyP z hzP h))
    have hQ_ne_P : flatHull (insert w (line y z)) ≠ Pbar :=
      fun h => hwPbar (h ▸ subset_flatHull _ (Set.mem_insert w _))
    have huQ : Sum.inl u ∈ flatHull (insert w (line y z)) :=
      hQ.1 y (subset_flatHull _ (Set.mem_insert_of_mem w (refl_left y z)))
        w (subset_flatHull _ (Set.mem_insert w _))
        (mem_line_right_of_mem hw_yu (fun h => hwPbar (h ▸ hyP)))
    have hvQ : Sum.inl v ∈ flatHull (insert w (line y z)) :=
      hQ.1 z (subset_flatHull _ (Set.mem_insert_of_mem w (refl_right y z)))
        w (subset_flatHull _ (Set.mem_insert w _))
        (mem_line_right_of_mem hw_zv (fun h => hwPbar (h ▸ hzP)))
    have hxQ : x ∈ flatHull (insert w (line y z)) :=
      hQ.1 (Sum.inl u) huQ (Sum.inl v) hvQ
        (mem_line_left_of_mem hv_xu huv_sc)
    rw [← inter_planes_eq_line h3rk_sc hQ hPbar hQ_ne_P
      (subset_flatHull _ (Set.mem_insert_of_mem w (refl_left y z))) hyP
      (subset_flatHull _ (Set.mem_insert_of_mem w (refl_right y z))) hzP hyz]
    exact ⟨hxQ, hxP⟩
  -- Transfer rank T ∈ {0, 2} back to X using that the boundary is flat:
  set T : Set X := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)
  have hT_sub : Sum.inl '' T ⊆ ({x, y, z} : Set (SpreadCompletion X)) := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht with (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩) | ⟨ht1, ht2⟩
    · have h1 : Sum.inl t ∈ line (Sum.inl a : SpreadCompletion X) (Sum.inl b') := by
        rw [← hLine_bar_eq a b' (fun h => ha.2 (h ▸ hb'.1))]; exact Or.inl ⟨t, ht1, rfl⟩
      have h2 : Sum.inl t ∈ line (Sum.inl a' : SpreadCompletion X) (Sum.inl b) := by
        rw [← hLine_bar_eq a' b (fun h => hb.2 (h ▸ ha'.1))]; exact Or.inl ⟨t, ht2, rfl⟩
      have hne_l : line (Sum.inl a : SpreadCompletion X) (Sum.inl b') ≠
        line (Sum.inl a') (Sum.inl b) := by
        intro heq; exact hx_ne_a (Set.mem_singleton_iff.mp (by
          have : (Sum.inl a : SpreadCompletion X) ∈ line (Sum.inl a') (Sum.inl b) := by
            rw [← heq]; exact refl_left _ _
          have ha_in : a ∈ line a' b := by
            have h' : a ∈ Sum.inl ⁻¹' spreadBar (line a' b) :=
              (hLine_bar_eq a' b (fun h => hb.2 (h ▸ ha'.1))).symm ▸ this
            rwa [preimage_inl_spreadBar] at h'
          have ha'_in : a' ∈ L := by
            rw [← hL.line_eq hb.1 ha.1 hab.symm]; exact mem_line_left_of_mem ha_in hab.symm
          exact absurd ha'_in ha'.2))
      have hsing :=
        line_inter_eq_singleton_of_ne ⟨_, _, hab', rfl⟩ ⟨_, _, ha'b, rfl⟩ hne_l ⟨hxab', hxa'b⟩
      exact Or.inl (Set.mem_singleton_iff.mp (hsing ▸ ⟨h1, h2⟩))
    · have h1 : Sum.inl t ∈ line (Sum.inl a : SpreadCompletion X) (Sum.inl c') := by
        rw [← hLine_bar_eq a c' (fun h => ha.2 (h ▸ hc'.1))]; exact Or.inl ⟨t, ht1, rfl⟩
      have h2 : Sum.inl t ∈ line (Sum.inl a' : SpreadCompletion X) (Sum.inl c) := by
        rw [← hLine_bar_eq a' c (fun h => hc.2 (h ▸ ha'.1))]; exact Or.inl ⟨t, ht2, rfl⟩
      have hne_l : line (Sum.inl a : SpreadCompletion X) (Sum.inl c') ≠
        line (Sum.inl a') (Sum.inl c) := by
        intro heq
        have ha_in : a ∈ line a' c := by
          have h' : a ∈ Sum.inl ⁻¹' spreadBar (line a' c) := by
            change (Sum.inl a : SpreadCompletion X) ∈ spreadBar (line a' c)
            rw [hLine_bar_eq a' c (fun h => hc.2 (h ▸ ha'.1)), ← heq]
            exact refl_left _ _
          rwa [preimage_inl_spreadBar] at h'
        have ha'_in : a' ∈ L := by
          rw [← hL.line_eq hc.1 ha.1 hac.symm]; exact mem_line_left_of_mem ha_in hac.symm
        exact ha'.2 ha'_in
      have hsing :=
        line_inter_eq_singleton_of_ne ⟨_, _, hac', rfl⟩ ⟨_, _, ha'c, rfl⟩ hne_l ⟨hyac', hya'c⟩
      exact Or.inr (Or.inl (Set.mem_singleton_iff.mp (hsing ▸ ⟨h1, h2⟩)))
    · have h1 : Sum.inl t ∈ line (Sum.inl b : SpreadCompletion X) (Sum.inl c') := by
        rw [← hLine_bar_eq b c' (fun h => hb.2 (h ▸ hc'.1))]; exact Or.inl ⟨t, ht1, rfl⟩
      have h2 : Sum.inl t ∈ line (Sum.inl b' : SpreadCompletion X) (Sum.inl c) := by
        rw [← hLine_bar_eq b' c (fun h => hc.2 (h ▸ hb'.1))]; exact Or.inl ⟨t, ht2, rfl⟩
      have hne_l : line (Sum.inl b : SpreadCompletion X) (Sum.inl c') ≠
        line (Sum.inl b') (Sum.inl c) := by
        intro heq
        have hb_in : b ∈ line b' c := by
          have h' : b ∈ Sum.inl ⁻¹' spreadBar (line b' c) := by
            change (Sum.inl b : SpreadCompletion X) ∈ spreadBar (line b' c)
            rw [hLine_bar_eq b' c (fun h => hc.2 (h ▸ hb'.1)), ← heq]
            exact refl_left _ _
          rwa [preimage_inl_spreadBar] at h'
        have hb'_in : b' ∈ L := by
          rw [← hL.line_eq hc.1 hb.1 hbc.symm]; exact mem_line_left_of_mem hb_in hbc.symm
        exact hb'.2 hb'_in
      have hsing :=
        line_inter_eq_singleton_of_ne ⟨_, _, hbc', rfl⟩ ⟨_, _, hb'c, rfl⟩ hne_l ⟨hzbc', hzb'c⟩
      exact Or.inr (Or.inr (Set.mem_singleton_iff.mp (hsing ▸ ⟨h1, h2⟩)))
  have hBdry : IsFlat (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) :=
    isFlat_boundary hCR.1
  have hT_pre : T ⊆ (Sum.inl : X → SpreadCompletion X) ⁻¹' line y z := by
    intro t ht
    change Sum.inl t ∈ line y z
    rcases hT_sub ⟨t, ht, rfl⟩ with h | h | h
    · rw [h]; exact hx_yz
    · rw [h]; exact refl_left y z
    · rw [h]; exact refl_right y z
  by_cases hTe : T = ∅
  · left; rw [hTe, rank_empty]
  · right
    obtain ⟨t0, ht0⟩ := Set.nonempty_iff_ne_empty.mpr hTe
    have hPre_yz : IsLine ((Sum.inl : X → SpreadCompletion X) ⁻¹' line y z) :=
      (spreadCompletion_line_inter_carrier hCR.1 ⟨y, z, hyz, rfl⟩ ⟨t0, hT_pre ht0⟩).1
    have hle2 : rank T ≤ 2 := by
      calc rank T ≤ rank ((Sum.inl : X → SpreadCompletion X) ⁻¹' line y z) := rank_mono hT_pre
        _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hPre_yz).2
    have h2_in : ∃ t1 ∈ T, ∃ t2 ∈ T, t1 ≠ t2 := by
      have hx_in : ∀ t : X, x = Sum.inl t → t ∈ T := fun t ht => by
        refine Or.inl (Or.inl ⟨?_, ?_⟩)
        · have h : t ∈ Sum.inl ⁻¹' spreadBar (line a b') := by
            change (Sum.inl t : SpreadCompletion X) ∈ spreadBar (line a b')
            rw [hLine_bar_eq a b' (fun h => ha.2 (h ▸ hb'.1)), ← ht]
            exact hxab'
          rwa [preimage_inl_spreadBar] at h
        · have h : t ∈ Sum.inl ⁻¹' spreadBar (line a' b) := by
            change (Sum.inl t : SpreadCompletion X) ∈ spreadBar (line a' b)
            rw [hLine_bar_eq a' b (fun h => hb.2 (h ▸ ha'.1)), ← ht]
            exact hxa'b
          rwa [preimage_inl_spreadBar] at h
      have hy_in : ∀ t : X, y = Sum.inl t → t ∈ T := fun t ht => by
        refine Or.inl (Or.inr ⟨?_, ?_⟩)
        · have h : t ∈ Sum.inl ⁻¹' spreadBar (line a c') := by
            change (Sum.inl t : SpreadCompletion X) ∈ spreadBar (line a c')
            rw [hLine_bar_eq a c' (fun h => ha.2 (h ▸ hc'.1)), ← ht]
            exact hyac'
          rwa [preimage_inl_spreadBar] at h
        · have h : t ∈ Sum.inl ⁻¹' spreadBar (line a' c) := by
            change (Sum.inl t : SpreadCompletion X) ∈ spreadBar (line a' c)
            rw [hLine_bar_eq a' c (fun h => hc.2 (h ▸ ha'.1)), ← ht]
            exact hya'c
          rwa [preimage_inl_spreadBar] at h
      have hz_in : ∀ t : X, z = Sum.inl t → t ∈ T := fun t ht => by
        refine Or.inr ⟨?_, ?_⟩
        · have h : t ∈ Sum.inl ⁻¹' spreadBar (line b c') := by
            change (Sum.inl t : SpreadCompletion X) ∈ spreadBar (line b c')
            rw [hLine_bar_eq b c' (fun h => hb.2 (h ▸ hc'.1)), ← ht]
            exact hzbc'
          rwa [preimage_inl_spreadBar] at h
        · have h : t ∈ Sum.inl ⁻¹' spreadBar (line b' c) := by
            change (Sum.inl t : SpreadCompletion X) ∈ spreadBar (line b' c)
            rw [hLine_bar_eq b' c (fun h => hc.2 (h ▸ hb'.1)), ← ht]
            exact hzb'c
          rwa [preimage_inl_spreadBar] at h
      cases hx_eq : x with
      | inl x0 =>
        cases hy_eq : y with
        | inl y0 =>
          exact ⟨x0, hx_in x0 hx_eq, y0, hy_in y0 hy_eq, fun h => hxy (by rw [hx_eq, hy_eq, h])⟩
        | inr dy =>
          cases hz_eq : z with
          | inl z0 =>
            exact ⟨x0, hx_in x0 hx_eq, z0, hz_in z0 hz_eq, fun h => hxz (by rw [hx_eq, hz_eq, h])⟩
          | inr dz =>
            exfalso
            have hx_bdry : Sum.inl x0 ∈ (Sum.inr '' (Set.univ : Set (Boundary X)) :
              Set (SpreadCompletion X)) :=
              hx_eq ▸ hBdry y (hy_eq ▸ ⟨dy, trivial, rfl⟩) z (hz_eq ▸ ⟨dz, trivial, rfl⟩) hx_yz
            rcases hx_bdry with ⟨_, _, h⟩; nomatch h
      | inr dx =>
        cases hy_eq : y with
        | inl y0 =>
          cases hz_eq : z with
          | inl z0 =>
            exact ⟨y0, hy_in y0 hy_eq, z0, hz_in z0 hz_eq, fun h => hyz (by rw [hy_eq, hz_eq, h])⟩
          | inr dz =>
            exfalso
            have hy_bdry : Sum.inl y0 ∈ (Sum.inr '' (Set.univ : Set (Boundary X)) :
              Set (SpreadCompletion X)) :=
              hy_eq ▸ hBdry x (hx_eq ▸ ⟨dx, trivial, rfl⟩) z (hz_eq ▸ ⟨dz, trivial, rfl⟩)
                (by rw [line_comm]; exact mem_line_left_of_mem hx_yz hxz.symm)
            rcases hy_bdry with ⟨_, _, h⟩; nomatch h
        | inr dy =>
          exfalso
          have hz_bdry : z ∈ (Sum.inr '' (Set.univ : Set (Boundary X)) :
            Set (SpreadCompletion X)) :=
            hBdry x (hx_eq ▸ ⟨dx, trivial, rfl⟩) y (hy_eq ▸ ⟨dy, trivial, rfl⟩)
              (by rw [line_comm]; exact mem_line_right_of_mem hx_yz hxy.symm)
          have ht0_bdry : Sum.inl t0 ∈ (Sum.inr '' (Set.univ : Set (Boundary X)) :
            Set (SpreadCompletion X)) := by
            rcases hT_sub ⟨t0, ht0, rfl⟩ with h | h | h
            · rw [h, hx_eq]; exact ⟨dx, trivial, rfl⟩
            · rw [h, hy_eq]; exact ⟨dy, trivial, rfl⟩
            · exact h ▸ hz_bdry
          rcases ht0_bdry with ⟨_, _, h⟩; nomatch h
    obtain ⟨t1, ht1, t2, ht2, ht12⟩ := h2_in
    apply le_antisymm hle2
    calc (2 : Cardinal.{u}) = rank (line t1 t2) :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨t1, t2, ht12, rfl⟩).2.symm
      _ = rank ({t1, t2} : Set X) := by rw [← flatHull_pair, rank_flatHull]
      _ ≤ rank T := rank_mono (Set.pair_subset ht1 ht2)

end Liner
