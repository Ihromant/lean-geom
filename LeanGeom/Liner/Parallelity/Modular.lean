import LeanGeom.Liner.Parallelity.Parallel
import LeanGeom.Liner.Modularity.Modular
import LeanGeom.Liner.Axioms.Projective

/-!
# Parallelity in Modular and Weakly Modular Liners (§6.3–6.4)

Formalization of Chapter 6, Sections 6.3 and 6.4:
- Proposition 6.3.1 (`isSubparallel_tfae_of_isModular`)
- Corollary 6.3.2 (`isParallel_tfae_of_isModular`)
- Proposition 6.4.1 (`isSubparallel_inter_of_isWeaklyModular`)
- Corollary 6.4.2 (`isParallel_inter_of_isWeaklyModular`)
- Proposition 6.4.3 (`isSubparallel_disjoint_tfae_of_isWeaklyModular`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

private theorem subsingleton_of_rank_le_one {A : Set X} (h : rank A ≤ 1) : A.Subsingleton := by
  obtain ⟨C, hAC, hCmk⟩ := exists_set_mk_eq_rank A
  have hCsub : C.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp (hCmk.le.trans h)
  rcases hCsub.eq_empty_or_singleton with rfl | ⟨c, rfl⟩
  · rw [flatHull_empty, Set.subset_empty_iff] at hAC
    rw [hAC]
    exact Set.subsingleton_empty
  · rw [flatHull_singleton] at hAC
    exact Set.subsingleton_singleton.anti hAC

private theorem isSubparallel_of_rank_le_one {A B : Set X} (h : rank A ≤ 1) :
    IsSubparallel A B := by
  intro a ha x hx
  rw [(subsingleton_of_rank_le_one h) hx ha]
  exact subset_flatHull _ (Set.mem_insert a B)

private theorem isFlat_inter {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) : IsFlat (A ∩ B) :=
  fun _ hx _ hy _ hz => ⟨hA _ hx.1 _ hy.1 hz, hB _ hx.2 _ hy.2 hz⟩

/-! ### §6.3 Parallelity in modular liners -/

/-- **Proposition 6.3.1.** For two flats `A, B` in a modular liner, the following are equivalent:
(1) `IsSubparallel A B`;
(2) `A ⊆ B ∨ rank A = 1`;
(3) `A ⊆ B ∨ rank A ≤ 1`. -/
theorem isSubparallel_tfae_of_isModular (hM : IsModular X) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) :
    List.TFAE [
      IsSubparallel A B,
      A ⊆ B ∨ rank A = 1,
      A ⊆ B ∨ rank A ≤ 1
    ] := by
  have hProj : IsProjective X := ((modular_char_tfae (X := X)).out 1 3).mp hM
  have hR : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  tfae_have 1 → 2 := by
    intro hsub
    by_cases hAB : A ⊆ B
    · exact Or.inl hAB
    · right
      have hdisj : A ∩ B = ∅ := by
        by_contra hne
        exact hAB ((isSubparallel_iff_subset_of_inter_nonempty hB
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hsub)
      obtain ⟨a, haA, _⟩ := Set.not_subset.mp hAB
      have hM2 := ((modular_tfae hR).out 1 2).mp hM
      have hmod := hM2 A B {a} hA hB (Set.singleton_subset_iff.mpr haA)
      rw [hdisj, Set.empty_union, flatHull_singleton, Set.union_singleton] at hmod
      have hA_eq : A = {a} := by
        rw [← hmod]
        exact (Set.inter_eq_left.mpr (hsub a haA)).symm
      rw [hA_eq, rank_singleton]
  tfae_have 2 → 3 := fun h => h.imp_right le_of_eq
  tfae_have 3 → 1 := by
    rintro (hAB | hrk)
    · exact isSubparallel_of_subset hAB
    · exact isSubparallel_of_rank_le_one hrk
  tfae_finish

/-- **Corollary 6.3.2.** For two flats `A, B` in a modular liner, the following are equivalent:
(1) `IsParallel A B`;
(2) `A = B ∨ max (rank A) (rank B) = 1`;
(3) `A = B ∨ max (rank A) (rank B) ≤ 1`. -/
theorem isParallel_tfae_of_isModular (hM : IsModular X) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) :
    List.TFAE [
      IsParallel A B,
      A = B ∨ max (rank A) (rank B) = 1,
      A = B ∨ max (rank A) (rank B) ≤ 1
    ] := by
  tfae_have 1 → 2 := by
    intro hpar
    by_cases hEq : A = B
    · exact Or.inl hEq
    · right
      have h1 := ((isSubparallel_tfae_of_isModular hM hA hB).out 1 2).mp hpar.1
      have h2 := ((isSubparallel_tfae_of_isModular hM hB hA).out 1 2).mp hpar.2
      rcases h1 with hAB | hrA
      · rcases h2 with hBA | hrB
        · exact absurd (Set.Subset.antisymm hAB hBA) hEq
        · exact (max_eq_right (rank_mono hAB)).trans hrB
      · rcases h2 with hBA | hrB
        · exact (max_eq_left (rank_mono hBA)).trans hrA
        · rw [hrA, hrB, max_self]
  tfae_have 2 → 3 := fun h => h.imp_right le_of_eq
  tfae_have 3 → 1 := by
    rintro (rfl | hmax)
    · exact isParallel_refl A
    · exact ⟨isSubparallel_of_rank_le_one ((le_max_left _ _).trans hmax),
        isSubparallel_of_rank_le_one ((le_max_right _ _).trans hmax)⟩
  tfae_finish

/-! ### §6.4 Parallelity in weakly modular liners -/

/-- **Proposition 6.4.1.** Let `A, B, C` be flats in a weakly modular liner (only `B, C` need
to be flat). If `IsSubparallel A B` and `(B ∩ C).Nonempty`, then `IsSubparallel (A ∩ C) (B ∩ C)`. -/
theorem isSubparallel_inter_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B C : Set X}
    (hB : IsFlat B) (hC : IsFlat C) (hBC : (B ∩ C).Nonempty) (hsub : IsSubparallel A B) :
    IsSubparallel (A ∩ C) (B ∩ C) := by
  have h3 := ((weaklyModular_char_tfae (X := X)).out 1 3).mp hWM
  have hR : IsRanked X := h3.1
  intro a ha
  have hWM2 := ((weaklyModular_tfae hR).out 1 2).mp hWM
  have hmod := hWM2 C B {a} hC hB (Set.inter_comm B C ▸ hBC) (Set.singleton_subset_iff.mpr ha.2)
  rw [Set.inter_comm C B, Set.union_singleton, Set.union_singleton] at hmod
  intro x hx
  rw [← hmod]
  exact ⟨hx.2, hsub a ha.1 hx.1⟩

/-- **Corollary 6.4.2.** Let `A, B, C` be flats in a weakly modular liner. If `IsParallel A B`,
`(A ∩ C).Nonempty`, and `(B ∩ C).Nonempty`, then `IsParallel (A ∩ C) (B ∩ C)`. -/
theorem isParallel_inter_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B C : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hC : IsFlat C)
    (hAC : (A ∩ C).Nonempty) (hBC : (B ∩ C).Nonempty) (hpar : IsParallel A B) :
    IsParallel (A ∩ C) (B ∩ C) :=
  ⟨isSubparallel_inter_of_isWeaklyModular hWM hB hC hBC hpar.1,
    isSubparallel_inter_of_isWeaklyModular hWM hA hC hAC hpar.2⟩

private theorem rank_insert_eq_add_one {Q : Set X} (hR : IsRanked X) (hQ : IsFlat Q)
    (hQfin : rank Q < Cardinal.aleph0) {a : X} (ha : a ∉ Q) :
    rank (insert a Q) = rank Q + 1 := by
  apply le_antisymm
  · obtain ⟨S, hQS, hSmk⟩ := exists_set_mk_eq_rank Q
    have hsub : insert a Q ⊆ flatHull (insert a S) := by
      rw [Set.insert_subset_iff]
      exact ⟨subset_flatHull _ (Set.mem_insert a S),
        hQS.trans (flatHull_mono (Set.subset_insert a S))⟩
    calc rank (insert a Q) ≤ #(insert a S : Set X) := rank_le_mk_of_subset_flatHull hsub
      _ ≤ #S + 1 := by
        rw [← Set.union_singleton]
        exact (Cardinal.mk_union_le S {a}).trans (by simp)
      _ = rank Q + 1 := by rw [hSmk]
  · apply cardinal_add_one_le_of_lt hQfin
    refine lt_of_le_of_ne (rank_mono (Set.subset_insert a Q)) ?_
    intro heq
    have hEq : Q = flatHull (insert a Q) :=
      hR Q (flatHull (insert a Q)) hQ (isFlat_flatHull _)
        ((Set.subset_insert a Q).trans (subset_flatHull _)) (by rw [rank_flatHull, heq]) hQfin
    exact ha (hEq ▸ subset_flatHull _ (Set.mem_insert a Q))

/-- **Proposition 6.4.3.** For two disjoint flats `A, B` in a weakly modular liner with
`B.Nonempty`, the following conditions are equivalent:
(1) `IsSubparallel A B`;
(2) `∀ b ∈ B, IsParallel A (B ∩ flatHull (insert b A))`;
(3) `∃ C, IsFlat C ∧ C ⊆ B ∧ IsParallel A C`;
(4) `∀ a ∈ A, ∀ x ∈ A, ∀ b ∈ B, ∃ y ∈ B, IsParallel (line a x) (line b y)`. -/
theorem isSubparallel_disjoint_tfae_of_isWeaklyModular (hWM : IsWeaklyModular X) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hdisj : A ∩ B = ∅) (hBne : B.Nonempty) :
    List.TFAE [
      IsSubparallel A B,
      ∀ b ∈ B, IsParallel A (B ∩ flatHull (insert b A)),
      ∃ C, IsFlat C ∧ C ⊆ B ∧ IsParallel A C,
      ∀ a ∈ A, ∀ x ∈ A, ∀ b ∈ B, ∃ y ∈ B, IsParallel (line a x) (line b y)
    ] := by
  have h3 := ((weaklyModular_char_tfae (X := X)).out 1 3).mp hWM
  have hR : IsRanked X := h3.1
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hR
  tfae_have 1 → 4 := by
    intro hsub a ha x hx b hb
    by_cases hxa : x = a
    · subst hxa
      refine ⟨b, hb, ?_⟩
      rw [line_self, line_self]
      exact isParallel_singleton x b
    · have hline_ax : IsLine (line a x) := ⟨a, x, Ne.symm hxa, rfl⟩
      have hb_not_ax : b ∉ line a x := fun hb' =>
        Set.notMem_empty b (hdisj ▸ ⟨hA a ha x hx hb', hb⟩)
      have hP_plane : IsPlane (flatHull (insert b (line a x))) :=
        isPlane_flatHull_insert hline_ax hb_not_ax
      set P := flatHull (insert b (line a x)) with hP_def
      have hP_eq : P = flatHull ({a, b, x} : Set X) := by
        rw [hP_def, ← flatHull_pair a x, flatHull_insert_flatHull]
        congr 1
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      obtain ⟨F₀, hF₀sub, hxF₀⟩ := mem_flatHull_iff_exists_finset.mp (hsub a ha hx)
      classical
      set F : Finset X := insert b (F₀.erase a)
      have hFB : (F : Set X) ⊆ B := by
        intro z hz
        simp only [F, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
          Set.mem_sdiff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | ⟨hz₀, hza⟩
        · exact hb
        · exact (Set.mem_insert_iff.mp (hF₀sub hz₀)).resolve_left hza
      have hF₀_in : (F₀ : Set X) ⊆ insert a (F : Set X) := by
        intro z hz
        by_cases hza : z = a
        · exact Set.mem_insert_iff.mpr (Or.inl hza)
        · exact Set.mem_insert_of_mem a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩))
      set Q := flatHull (F : Set X) with hQ_def
      have hQB : Q ⊆ B := flatHull_minimal hB hFB
      have haQ : a ∉ Q := fun ha' => Set.notMem_empty a (hdisj ▸ ⟨ha, hQB ha'⟩)
      have hbQ : b ∈ Q := subset_flatHull _ (Finset.mem_insert_self b _)
      have hbP : b ∈ P := subset_flatHull _ (Set.mem_insert b _)
      have hx_in_aQ : x ∈ flatHull (insert a Q) := by
        have h1 : flatHull (F₀ : Set X) ⊆ flatHull (insert a (F : Set X)) := flatHull_mono hF₀_in
        rw [← flatHull_insert_flatHull (F : Set X) a] at h1
        exact h1 hxF₀
      have hPQ_eq : flatHull (P ∪ Q) = flatHull (insert a Q) := by
        apply Set.Subset.antisymm
        · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
          · rw [hP_eq]
            refine flatHull_minimal (isFlat_flatHull _) ?_
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · exact subset_flatHull _ (Set.mem_insert z Q)
            · exact subset_flatHull _ (Set.mem_insert_of_mem a hbQ)
            · exact hx_in_aQ
          · exact (Set.subset_insert a Q).trans (subset_flatHull _)
        · refine flatHull_minimal (isFlat_flatHull _) ?_
          rw [Set.insert_subset_iff]
          refine ⟨subset_flatHull _ (Or.inl (hP_eq ▸ subset_flatHull _ (Set.mem_insert a _))),
            Set.subset_union_right.trans (subset_flatHull _)⟩
      have hQfin : rank Q < Cardinal.aleph0 := by
        rw [hQ_def, rank_flatHull]
        exact (rank_le_mk (F : Set X)).trans_lt (Cardinal.lt_aleph0_of_finite _)
      have hrk_PQ : rank (P ∪ Q) = rank Q + 1 := by
        rw [← rank_flatHull (P ∪ Q), hPQ_eq, rank_flatHull]
        exact rank_insert_eq_add_one hR (isFlat_flatHull _) hQfin haQ
      have hmod := hWM P Q (isFlat_flatHull _) (isFlat_flatHull _) ⟨b, hbP, hbQ⟩
      unfold IsModularPair at hmod
      rw [hrk_PQ, hP_plane.2] at hmod
      have heq1 : rank Q + (1 + rank (P ∩ Q)) = rank Q + 3 := by
        calc rank Q + (1 + rank (P ∩ Q)) = (rank Q + 1) + rank (P ∩ Q) := (add_assoc _ _ _).symm
          _ = 3 + rank Q := hmod
          _ = rank Q + 3 := add_comm _ _
      have heq2 : 1 + rank (P ∩ Q) = 3 := cardinal_add_left_cancel heq1 (Or.inl hQfin)
      have hrk_inter : rank (P ∩ Q) = 2 := by
        have h13 : (1 : Cardinal.{u}) + 2 = 3 := by norm_num
        rw [← h13] at heq2
        exact cardinal_add_left_cancel heq2 (Or.inl Cardinal.one_lt_aleph0)
      have hInter_line : IsLine (P ∩ Q) :=
        (isLine_iff_isFlat_and_rank_eq_two _).mpr
          ⟨isFlat_inter (isFlat_flatHull _) (isFlat_flatHull _), hrk_inter⟩
      obtain ⟨y, hyPQ, hyb⟩ := hInter_line.exists_ne b
      refine ⟨y, hQB hyPQ.2, ?_⟩
      have hline_by : IsLine (line b y) := ⟨b, y, Ne.symm hyb, rfl⟩
      have hby_eq : line b y = P ∩ Q := hInter_line.line_eq ⟨hbP, hbQ⟩ hyPQ (Ne.symm hyb)
      refine (isParallel_lines_iff (hR.isKRanked 3) hline_ax hline_by).mpr ⟨?_, Or.inr ?_⟩
      · have hsubP : line a x ∪ line b y ⊆ P :=
          Set.union_subset ((Set.subset_insert b _).trans (subset_flatHull _))
            (hby_eq ▸ Set.inter_subset_left)
        exact (rank_mono hsubP).trans_eq hP_plane.2
      · ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2
        exact Set.notMem_empty z (hdisj ▸ ⟨hA a ha x hx hz1, hB b hb y (hQB hyPQ.2) hz2⟩)
  tfae_have 4 → 2 := by
    intro h4 b hb
    set C := B ∩ flatHull (insert b A)
    constructor
    · intro a ha x hx
      obtain ⟨y, hyB, hpar⟩ := h4 a ha x hx b hb
      have hx_in : x ∈ flatHull (insert a (line b y)) :=
        hpar.1 a (pair_subset_line a x (Or.inl rfl)) (pair_subset_line a x (Or.inr rfl))
      have hbC : b ∈ C := ⟨hb, subset_flatHull _ (Set.mem_insert b A)⟩
      by_cases hxab : x ∈ line a b
      · exact flatHull_mono (Set.pair_subset (Set.mem_insert a C)
          (Set.mem_insert_of_mem a hbC)) (flatHull_pair a b ▸ hxab)
      · have hx_in' : x ∈ flatHull (insert y (line a b)) := by
          have hsub : insert a (line b y) ⊆ flatHull (insert y (line a b)) := by
            rw [Set.insert_subset_iff]
            refine ⟨subset_flatHull _ (Set.mem_insert_of_mem y (pair_subset_line a b (Or.inl rfl))),
              ?_⟩
            rw [← flatHull_pair b y]
            exact flatHull_mono (Set.pair_subset
              (Set.mem_insert_of_mem y (pair_subset_line a b (Or.inr rfl)))
              (Set.mem_insert y _))
          exact flatHull_minimal (isFlat_flatHull _) hsub hx_in
        have hy_not_ab : y ∉ line a b := by
          intro hyab
          rw [Set.insert_eq_of_mem hyab, flatHull_eq_self (isFlat_line a b)] at hx_in'
          exact hxab hx_in'
        have hy_in : y ∈ flatHull (insert x (line a b)) :=
          hEx (line a b) (isFlat_line a b) y hy_not_ab x hx_in' hxab
        have hyC : y ∈ C := by
          refine ⟨hyB, ?_⟩
          have hsub : insert x (line a b) ⊆ flatHull (insert b A) := by
            rw [Set.insert_subset_iff]
            refine ⟨subset_flatHull _ (Set.mem_insert_of_mem b hx), ?_⟩
            rw [← flatHull_pair a b]
            exact flatHull_mono (Set.pair_subset (Set.mem_insert_of_mem b ha) (Set.mem_insert b A))
          exact flatHull_minimal (isFlat_flatHull _) hsub hy_in
        have hsub : insert a (line b y) ⊆ flatHull (insert a C) := by
          rw [Set.insert_subset_iff]
          refine ⟨subset_flatHull _ (Set.mem_insert a C), ?_⟩
          rw [← flatHull_pair b y]
          exact flatHull_mono (Set.pair_subset
            (Set.mem_insert_of_mem a hbC) (Set.mem_insert_of_mem a hyC))
        exact flatHull_minimal (isFlat_flatHull _) hsub hx_in
    · intro c hc
      have hbA : b ∉ A := fun hb' => Set.notMem_empty b (hdisj ▸ ⟨hb', hb⟩)
      have hcA : c ∉ A := fun hc' => Set.notMem_empty c (hdisj ▸ ⟨hc', hc.1⟩)
      have hb_in : b ∈ flatHull (insert c A) := hEx A hA b hbA c hc.2 hcA
      have hsub : flatHull (insert b A) ⊆ flatHull (insert c A) :=
        flatHull_minimal (isFlat_flatHull _) (Set.insert_subset hb_in
          ((Set.subset_insert c A).trans (subset_flatHull _)))
      exact Set.inter_subset_right.trans hsub
  tfae_have 2 → 3 := by
    intro h2
    obtain ⟨b, hb⟩ := hBne
    exact ⟨B ∩ flatHull (insert b A), isFlat_inter hB (isFlat_flatHull _),
      Set.inter_subset_left, h2 b hb⟩
  tfae_have 3 → 1 := by
    rintro ⟨C, _, hCB, hpar⟩ a ha
    exact (hpar.1 a ha).trans (flatHull_mono (Set.insert_subset_insert hCB))
  tfae_finish

end Liner
