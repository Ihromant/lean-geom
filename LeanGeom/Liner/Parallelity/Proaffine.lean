import LeanGeom.Liner.Parallelity.Modular
import LeanGeom.Liner.Axioms

/-!
# Parallelity in Proaffine Regular Liners (§6.5)

Formalization of Chapter 6, Section 6.5 (Parallelity in proaffine regular liners):
- Theorem 6.5.1 (`isProaffine_tfae_of_isRegular`)
- Theorem 6.5.2 (`isParallel_trans_lines_of_isProaffine_of_isRegular`)
- Corollary 6.5.4 (`isSubparallel_trans_of_isProaffine_of_isRegular`)
- Corollary 6.5.6 (`isParallel_trans_of_isProaffine_of_isRegular`)
- Theorem 6.5.8 (`exists_unique_inter_of_isParallel_of_isProaffine_of_isRegular`)
- Lemma 6.5.10 (`isSubparallel_union_line_of_rank_lt_aleph0`)
- Lemma 6.5.11 (`isSubparallel_union_line`)
- Theorem 6.5.9 (`isSubparallel_iff_exists_generating_lines`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

private theorem isWeaklyModular_of_isRegular (hReg : IsRegular X) : IsWeaklyModular X := by
  have ⟨hPro, hWR⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have hR : IsRanked X := (isRanked_and_hasExchange_of_isProregular hPro).1
  have hiff := (weaklyModular_char_tfae (X := X)).out 1 3
  rw [hiff]
  exact ⟨hR, hWR⟩

private theorem isRanked_of_isRegular (hReg : IsRegular X) : IsRanked X :=
  (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1

private theorem isProclus_of_isProaffine_of_isRegular (hPA : IsProaffine X) (hReg : IsRegular X) :
    IsProclus X := by
  have hiff := (proclus_tfae (X := X)).out 1 2
  rw [hiff]
  exact ⟨hPA, isProregular_iff_forall_isKProregular.mp
    (isProregular_and_isWeaklyRegular_of_isRegular hReg).1 3⟩

private theorem isFlat_inter' {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) : IsFlat (A ∩ B) :=
  fun _ hx _ hy _ hz => ⟨hA _ hx.1 _ hy.1 hz, hB _ hx.2 _ hy.2 hz⟩

/-- **Theorem 6.5.1.** For a regular liner `X`, the following are equivalent:
(1) `X` is proaffine;
(2) for every flat `A`, `a ∈ A`, `b ∉ A`, `p ∈ flatHull (insert b A) \ A`, there exists
    `u ∈ line a b` such that `∀ v ∈ line a b \ {u}`, `(line v p ∩ A).Nonempty`;
(3) for every flat `A` and `b ∉ A`, there is at most one flat `B` with `b ∈ B` and
    `IsParallel B A`. -/
theorem isProaffine_tfae_of_isRegular (hReg : IsRegular X) :
    List.TFAE [
      IsProaffine X,
      ∀ A : Set X, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, ∀ p ∈ flatHull (insert b A) \ A,
        ∃ u ∈ line a b, ∀ v ∈ line a b, v ≠ u → (line v p ∩ A).Nonempty,
      ∀ A : Set X, IsFlat A → ∀ b ∉ A, ∀ B B', IsFlat B → IsFlat B' →
        b ∈ B → b ∈ B' → IsParallel B A → IsParallel B' A → B = B'
    ] := by
  have hWM : IsWeaklyModular X := isWeaklyModular_of_isRegular hReg
  have hR : IsRanked X := isRanked_of_isRegular hReg
  tfae_have 1 → 2 := by
    intro hPA A hA a ha b hb p ⟨hp, hpA⟩
    rw [hReg A hA a ha b hb, mem_lineUnion] at hp
    obtain ⟨x, hxA, y, hyab, hpxy⟩ := hp
    have hpx_not : p ∉ line a x := fun h => hpA (hA a ha x hxA h)
    obtain ⟨u, hu, hvu⟩ := hPA a x y p ⟨hpxy, hpx_not⟩
    have huy_sub : line a y ⊆ line a b :=
      isFlat_line a b a (pair_subset_line a b (Or.inl rfl)) y hyab
    have hya : y ≠ a := by
      rintro rfl
      exact hpx_not (by simpa [line_comm] using hpxy)
    have hline_ay : line a y = line a b :=
      IsLine.line_eq ⟨a, b, fun h => hb (h ▸ ha), rfl⟩
        (pair_subset_line a b (Or.inl rfl)) hyab hya.symm
    refine ⟨u, hline_ay ▸ hu, fun v hv hvu' => ?_⟩
    obtain ⟨w, hw1, hw2⟩ := hvu v ⟨hline_ay.symm ▸ hv, hvu'⟩
    exact ⟨w, hw1, hA a ha x hxA hw2⟩
  tfae_have 2 → 1 := by
    intro h2 o x y p ⟨hpyx, hpox⟩
    have hyox : y ∉ line o x := by
      intro hy
      exact hpox (isFlat_line o x x (pair_subset_line o x (Or.inr rfl)) y hy hpyx)
    have hp_hull : p ∈ flatHull (insert y (line o x)) := by
      have hsub : line x y ⊆ flatHull (insert y (line o x)) :=
        isFlat_flatHull _ x (subset_flatHull _
          (Set.mem_insert_of_mem y (pair_subset_line o x (Or.inr rfl))))
          y (subset_flatHull _ (Set.mem_insert y _))
      exact hsub hpyx
    obtain ⟨u, hu, hvu⟩ := h2 (line o x) (isFlat_line o x) o
      (pair_subset_line o x (Or.inl rfl)) y hyox p ⟨hp_hull, hpox⟩
    exact ⟨u, hu, fun v ⟨hv, hne⟩ => hvu v hv hne⟩
  tfae_have 1 → 3 := by
    intro hPA A hA b hb B B' hB hB' hbB hbB' hBA hB'A
    have hPro : IsProclus X := isProclus_of_isProaffine_of_isRegular hPA hReg
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have hBeq : B = {b} := Set.Subset.antisymm
        (by simpa [flatHull_singleton] using hBA.1 b hbB) (Set.singleton_subset_iff.mpr hbB)
      have hB'eq : B' = {b} := Set.Subset.antisymm
        (by simpa [flatHull_singleton] using hB'A.1 b hbB') (Set.singleton_subset_iff.mpr hbB')
      exact hBeq.trans hB'eq.symm
    · have hsub : ∀ U V, IsFlat U → IsFlat V → b ∈ U → b ∈ V →
          IsParallel U A → IsParallel V A → U ⊆ V := by
        intro U V hU hV hbU hbV hUA hVA y hyU
        by_cases hyb : y = b
        · exact hyb ▸ hbV
        · have hdisjUA : U ∩ A = ∅ := by
            by_contra hne
            have hEq := (isParallel_iff_eq_of_inter_nonempty hU hA
              (Set.nonempty_iff_ne_empty.mpr hne)).mp hUA
            exact hb (hEq ▸ hbU)
          have hdisjAV : A ∩ V = ∅ := by
            by_contra hne
            have hEq := (isParallel_iff_eq_of_inter_nonempty hA hV
              (Set.nonempty_iff_ne_empty.mpr hne)).mp (isParallel_symm hVA)
            exact hb (hEq.symm ▸ hbV)
          have h4U :=
            ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hU hA hdisjUA ⟨a, ha⟩).out
            1 4).mp hUA.1
          obtain ⟨x, hxA, hpar1⟩ := h4U b hbU y hyU a ha
          have hline_by : IsLine (line b y) := ⟨b, y, Ne.symm hyb, rfl⟩
          have hrk_ax : rank (line a x) = 2 := by
            have hpos : 0 < min (rank (line b y)) (rank (line a x)) := by
              rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
              refine lt_min (by norm_num) ?_
              exact lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
                (rank_singleton a ▸ rank_mono (Set.singleton_subset_iff.mpr
                  (pair_subset_line a x (Or.inl rfl))))
            have hlt : min (rank (line b y)) (rank (line a x)) < 3 := by
              rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
              exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_line b y) (isFlat_line a x)
              hpos hlt hpar1
            rw [← heq, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
          have hline_ax : IsLine (line a x) :=
            (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_line a x, hrk_ax⟩
          have h4V :=
            ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hA hV hdisjAV ⟨b, hbV⟩).out
            1 4).mp hVA.2
          obtain ⟨y', hy'V, hpar2⟩ := h4V a ha x hxA b hbV
          have hline_by' : IsLine (line b y') := by
            have hpos : 0 < min (rank (line a x)) (rank (line b y')) := by
              rw [hrk_ax]
              refine lt_min (by norm_num) ?_
              exact lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
                (rank_singleton b ▸ rank_mono (Set.singleton_subset_iff.mpr
                  (pair_subset_line b y' (Or.inl rfl))))
            have hlt : min (rank (line a x)) (rank (line b y')) < 3 := by
              rw [hrk_ax]
              exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
            have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_line a x) (isFlat_line b y')
              hpos hlt hpar2
            exact (isLine_iff_isFlat_and_rank_eq_two _).mpr
              ⟨isFlat_line b y', heq.symm.trans hrk_ax⟩
          have hb_not_ax : b ∉ line a x := fun h => hb (hA a ha x hxA h)
          have hPl : IsPlane (flatHull (insert b (line a x))) :=
            isPlane_flatHull_insert hline_ax hb_not_ax
          have hby_mem : line b y ∈ parallelLines (flatHull (insert b (line a x))) (line a x) b :=
            ⟨hline_by, pair_subset_line b y (Or.inl rfl), fun z hz =>
              ⟨hpar1.1 b (pair_subset_line b y (Or.inl rfl)) hz,
                fun hz' => Set.notMem_empty z (hdisjUA ▸ ⟨hU b hbU y hyU hz, hA a ha x hxA hz'⟩)⟩⟩
          have hby'_mem : line b y' ∈ parallelLines (flatHull (insert b (line a x))) (line a x) b :=
            ⟨hline_by', pair_subset_line b y' (Or.inl rfl), fun z hz =>
              ⟨hpar2.2 b (pair_subset_line b y' (Or.inl rfl)) hz,
                fun hz' => Set.notMem_empty z (hdisjAV ▸ ⟨hA a ha x hxA hz', hV b hbV y' hy'V hz⟩)⟩⟩
          have heq : line b y = line b y' :=
            hPro _ (line a x) hPl hline_ax ((Set.subset_insert b _).trans (subset_flatHull _)) b
              ⟨subset_flatHull _ (Set.mem_insert b _), hb_not_ax⟩ hby_mem hby'_mem
          have hy_in : y ∈ line b y' := heq ▸ pair_subset_line b y (Or.inr rfl)
          exact hV b hbV y' hy'V hy_in
      exact Set.Subset.antisymm (hsub B B' hB hB' hbB hbB' hBA hB'A)
        (hsub B' B hB' hB hbB' hbB hB'A hBA)
  tfae_have 3 → 1 := by
    intro h3
    have hPro : IsProclus X := by
      intro P L hP hL hLP p ⟨hpP, hpL⟩ A hA B hB
      have hAL : IsParallel A L := (isParallel_lines_iff (hR.isKRanked 3) hA.1 hL).mpr
        ⟨(rank_mono (Set.union_subset (hA.2.2.trans Set.sdiff_subset) hLP)).trans_eq hP.2,
          Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzA, hzL⟩ => (hA.2.2 hzA).2 hzL)⟩
      have hBL : IsParallel B L := (isParallel_lines_iff (hR.isKRanked 3) hB.1 hL).mpr
        ⟨(rank_mono (Set.union_subset (hB.2.2.trans Set.sdiff_subset) hLP)).trans_eq hP.2,
          Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzB, hzL⟩ => (hB.2.2 hzB).2 hzL)⟩
      exact h3 L (isFlat_of_isLine hL) p hpL A B (isFlat_of_isLine hA.1) (isFlat_of_isLine hB.1)
        hA.2.1 hB.2.1 hAL hBL
    exact isProaffine_of_isProclus hPro
  tfae_finish

/-- **Theorem 6.5.2.** For any lines `A, B, C` in a proaffine regular liner `X`,
`IsParallel A B → IsParallel B C → IsParallel A C`. -/
theorem isParallel_trans_lines_of_isProaffine_of_isRegular (hPA : IsProaffine X)
    (hReg : IsRegular X) {A B C : Set X} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C := by
  have hR : IsRanked X := isRanked_of_isRegular hReg
  have hWM : IsWeaklyModular X := isWeaklyModular_of_isRegular hReg
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hR
  have h3 : IsKRanked X 3 := hR.isKRanked 3
  have hAf := isFlat_of_isLine hA
  have hBf := isFlat_of_isLine hB
  have hCf := isFlat_of_isLine hC
  have hUniq := ((isProaffine_tfae_of_isRegular hReg).out 1 3).mp hPA
  by_cases hABeq : A = B
  · exact hABeq ▸ hBC
  · by_cases hBCeq : B = C
    · exact hBCeq ▸ hAB
    · have hABd : A ∩ B = ∅ := by
        by_contra hne
        exact hABeq ((isParallel_iff_eq_of_inter_nonempty hAf hBf
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hAB)
      have hBCd : B ∩ C = ∅ := by
        by_contra hne
        exact hBCeq ((isParallel_iff_eq_of_inter_nonempty hBf hCf
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hBC)
      by_cases hACi : (A ∩ C).Nonempty
      · obtain ⟨x, hxA, hxC⟩ := hACi
        have hxB : x ∉ B := fun hxB => Set.notMem_empty x (hABd ▸ ⟨hxA, hxB⟩)
        have hEq : A = C := hUniq B hBf x hxB A C hAf hCf hxA hxC hAB (isParallel_symm hBC)
        exact hEq ▸ isParallel_refl A
      · rw [Set.not_nonempty_iff_eq_empty] at hACi
        have hrkBC : rank (B ∪ C) = 3 := by
          have h1 := ((isParallel_lines_iff h3 hB hC).mp hBC).1
          have hgt : (2 : Cardinal.{u}) < rank (B ∪ C) := by
            by_contra hle
            rw [not_lt] at hle
            have hBrk : rank B = 2 := ((isLine_iff_isFlat_and_rank_eq_two B).mp hB).2
            have heq : rank B = rank (flatHull (B ∪ C)) := by
              rw [rank_flatHull]
              exact le_antisymm (rank_mono Set.subset_union_left) (hBrk ▸ hle)
            have hBeq : B = flatHull (B ∪ C) := h3 B (flatHull (B ∪ C)) hBf (isFlat_flatHull _)
              (Set.subset_union_left.trans (subset_flatHull _)) heq
              (by rw [hBrk]; simp)
              (by rw [hBrk]; norm_num)
            obtain ⟨c, hc, _⟩ := hC.exists_two_ne
            exact Set.notMem_empty c (hBCd ▸ ⟨hBeq ▸ subset_flatHull _ (Or.inr hc), hc⟩)
          exact cardinal_eq_succ_of_lt_of_le (n := 2) hgt h1
        by_cases hA_in : (A ∩ flatHull (B ∪ C)).Nonempty
        · obtain ⟨a, haA, haBC⟩ := hA_in
          have hAsub : A ⊆ flatHull (B ∪ C) :=
            (hAB.1 a haA).trans (flatHull_minimal (isFlat_flatHull _)
              (Set.insert_subset haBC (Set.subset_union_left.trans (subset_flatHull _))))
          have hACsub : A ∪ C ⊆ flatHull (B ∪ C) :=
            Set.union_subset hAsub (Set.subset_union_right.trans (subset_flatHull _))
          have hrkAC : rank (A ∪ C) ≤ 3 := by
            calc rank (A ∪ C) ≤ rank (flatHull (B ∪ C)) := rank_mono hACsub
              _ = rank (B ∪ C) := rank_flatHull _
              _ = 3 := hrkBC
          exact (isParallel_lines_iff h3 hA hC).mpr ⟨hrkAC, Or.inr hACi⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hA_in
          obtain ⟨a, haA, _⟩ := hA.exists_two_ne
          have ha_not_BC : a ∉ flatHull (B ∪ C) := fun h =>
            Set.notMem_empty a (hA_in ▸ ⟨haA, h⟩)
          have haB : a ∉ B := fun h => ha_not_BC (subset_flatHull _ (Or.inl h))
          have haC : a ∉ C := fun h => ha_not_BC (subset_flatHull _ (Or.inr h))
          set PB := flatHull (insert a B)
          set PC := flatHull (insert a C)
          have hPB : IsPlane PB := isPlane_flatHull_insert hB haB
          have hPC : IsPlane PC := isPlane_flatHull_insert hC haC
          have hU_eq : flatHull (PB ∪ PC) = flatHull (insert a (flatHull (B ∪ C))) := by
            apply Set.Subset.antisymm
            · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
              · exact flatHull_minimal (isFlat_flatHull _)
                  (Set.insert_subset (subset_flatHull _ (Set.mem_insert a _))
                    ((Set.subset_union_left.trans (subset_flatHull _)).trans
                      ((Set.subset_insert a _).trans (subset_flatHull _))))
              · exact flatHull_minimal (isFlat_flatHull _)
                  (Set.insert_subset (subset_flatHull _ (Set.mem_insert a _))
                    ((Set.subset_union_right.trans (subset_flatHull _)).trans
                      ((Set.subset_insert a _).trans (subset_flatHull _))))
            · refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
                (subset_flatHull _ (Or.inl (subset_flatHull _ (Set.mem_insert a B)))) ?_)
              refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
              · exact ((Set.subset_insert a B).trans (subset_flatHull _)).trans
                  (Set.subset_union_left.trans (subset_flatHull _))
              · exact ((Set.subset_insert a C).trans (subset_flatHull _)).trans
                  (Set.subset_union_right.trans (subset_flatHull _))
          have hrkU : rank (PB ∪ PC) = 4 := by
            rw [← rank_flatHull (PB ∪ PC), hU_eq, rank_flatHull]
            have hBCfin : rank (flatHull (B ∪ C)) < Cardinal.aleph0 := by
              rw [rank_flatHull, hrkBC]; simp
            have h1 : rank (insert a (flatHull (B ∪ C))) = rank (flatHull (B ∪ C)) + 1 := by
              apply le_antisymm
              · obtain ⟨S, hS, hSmk⟩ := exists_set_mk_eq_rank (flatHull (B ∪ C))
                calc rank (insert a (flatHull (B ∪ C))) ≤ #(insert a S : Set X) :=
                      rank_le_mk_of_subset_flatHull (Set.insert_subset
                        (subset_flatHull _ (Set.mem_insert a S))
                        (hS.trans (flatHull_mono (Set.subset_insert a S))))
                  _ ≤ #S + 1 := by
                      rw [← Set.union_singleton]
                      exact (Cardinal.mk_union_le S {a}).trans (by simp)
                  _ = rank (flatHull (B ∪ C)) + 1 := by rw [hSmk]
              · apply cardinal_add_one_le_of_lt hBCfin
                refine lt_of_le_of_ne (rank_mono (Set.subset_insert a _)) ?_
                intro heq
                have hEq := hR (flatHull (B ∪ C)) (flatHull (insert a (flatHull (B ∪ C))))
                  (isFlat_flatHull _) (isFlat_flatHull _)
                  ((Set.subset_insert a _).trans (subset_flatHull _))
                  (by rw [heq, rank_flatHull]) hBCfin
                exact ha_not_BC (hEq ▸ subset_flatHull _ (Set.mem_insert a _))
            rw [h1, rank_flatHull, hrkBC]; norm_num
          set Λ := PB ∩ PC
          have haΛ : a ∈ Λ :=
            ⟨subset_flatHull _ (Set.mem_insert a B), subset_flatHull _ (Set.mem_insert a C)⟩
          have hmod := hWM PB PC (isFlat_flatHull _) (isFlat_flatHull _) ⟨a, haΛ⟩
          unfold IsModularPair at hmod
          rw [hrkU, hPB.2, hPC.2] at hmod
          have hrkΛ : rank Λ = 2 := by
            have h46 : (4 : Cardinal.{u}) + 2 = 3 + 3 := by norm_num
            rw [← h46] at hmod
            exact cardinal_add_left_cancel hmod (Or.inl (by simp))
          have hΛ : IsLine Λ :=
            (isLine_iff_isFlat_and_rank_eq_two Λ).mpr
              ⟨isFlat_inter' (isFlat_flatHull _) (isFlat_flatHull _), hrkΛ⟩
          have hΛB_disj : Λ ∩ B = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hzΛ hzB
            have hzC : z ∉ C := fun hzC => Set.notMem_empty z (hBCd ▸ ⟨hzB, hzC⟩)
            have ha_in : a ∈ flatHull (insert z C) := hEx C hCf a haC z hzΛ.2 hzC
            have hsub : flatHull (insert z C) ⊆ flatHull (B ∪ C) :=
              flatHull_minimal (isFlat_flatHull _)
                (Set.insert_subset (subset_flatHull _ (Or.inl hzB))
                  (Set.subset_union_right.trans (subset_flatHull _)))
            exact ha_not_BC (hsub ha_in)
          have hΛC_disj : Λ ∩ C = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hzΛ hzC
            have hzB : z ∉ B := fun hzB => Set.notMem_empty z (hBCd ▸ ⟨hzB, hzC⟩)
            have ha_in : a ∈ flatHull (insert z B) := hEx B hBf a haB z hzΛ.1 hzB
            have hsub : flatHull (insert z B) ⊆ flatHull (B ∪ C) :=
              flatHull_minimal (isFlat_flatHull _)
                (Set.insert_subset (subset_flatHull _ (Or.inr hzC))
                  (Set.subset_union_left.trans (subset_flatHull _)))
            exact ha_not_BC (hsub ha_in)
          have hΛB : IsParallel Λ B := (isParallel_lines_iff h3 hΛ hB).mpr
            ⟨(rank_mono (Set.union_subset Set.inter_subset_left
              ((Set.subset_insert a B).trans (subset_flatHull _)))).trans_eq hPB.2,
              Or.inr hΛB_disj⟩
          have hΛC : IsParallel Λ C := (isParallel_lines_iff h3 hΛ hC).mpr
            ⟨(rank_mono (Set.union_subset Set.inter_subset_right
              ((Set.subset_insert a C).trans (subset_flatHull _)))).trans_eq hPC.2,
              Or.inr hΛC_disj⟩
          have hAeqΛ : A = Λ := hUniq B hBf a haB A Λ hAf (isFlat_of_isLine hΛ) haA haΛ hAB hΛB
          exact hAeqΛ ▸ hΛC

/-- **Corollary 6.5.4.** For any flats `A, B, C` in a proaffine regular liner `X`,
`IsSubparallel A B → IsSubparallel B C → IsSubparallel A C`. -/
theorem isSubparallel_trans_of_isProaffine_of_isRegular (hPA : IsProaffine X)
    (hReg : IsRegular X) {A B C : Set X} (hA : IsFlat A) (hB : IsFlat B) (hC : IsFlat C)
    (hAB : IsSubparallel A B) (hBC : IsSubparallel B C) : IsSubparallel A C := by
  have hWM : IsWeaklyModular X := isWeaklyModular_of_isRegular hReg
  have hR : IsRanked X := isRanked_of_isRegular hReg
  by_cases hABi : (A ∩ B).Nonempty
  · have hsub : A ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB hABi).mp hAB
    intro a ha
    exact hsub.trans (hBC a (hsub ha))
  · rw [Set.not_nonempty_iff_eq_empty] at hABi
    by_cases hBCi : (B ∩ C).Nonempty
    · have hsub : B ⊆ C := (isSubparallel_iff_subset_of_inter_nonempty hC hBCi).mp hBC
      intro a ha
      exact (hAB a ha).trans (flatHull_mono (Set.insert_subset_insert hsub))
    · rw [Set.not_nonempty_iff_eq_empty] at hBCi
      rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
      · intro a ha
        exact (hAB a ha).trans (flatHull_mono (Set.insert_subset_insert (Set.empty_subset C)))
      · rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
        · have hBsub : ∀ x ∈ B, B ⊆ {x} := fun x hx => by
            simpa [flatHull_singleton] using hBC x hx
          have hBeq : B = {b} := Set.Subset.antisymm (hBsub b hb) (Set.singleton_subset_iff.mpr hb)
          have h4 := ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hA hB hABi ⟨b, hb⟩).out
            1 4).mp hAB
          intro a ha x hx
          obtain ⟨y, hyB, hpar⟩ := h4 a ha x hx b hb
          have hyb : y = b := Set.mem_singleton_iff.mp (hBeq ▸ hyB)
          rw [hyb, line_self] at hpar
          have hxa : x = a := by
            by_contra hne
            have hline_ax : IsLine (line a x) := ⟨a, x, Ne.symm hne, rfl⟩
            have hpos : 0 < min (rank (line a x)) (rank ({b} : Set X)) := by
              rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_ax).2, rank_singleton]
              norm_num
            have hlt : min (rank (line a x)) (rank ({b} : Set X)) < 3 := by
              rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_ax).2, rank_singleton]
              norm_num
            have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_line a x)
              (isFlat_singleton b) hpos hlt hpar
            rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_ax).2, rank_singleton] at heq
            norm_num at heq
          rw [hxa]
          exact subset_flatHull _ (Set.mem_insert a ∅)
        · have hclaim : ∀ a ∈ A, ∀ x ∈ A, ∀ c ∈ C, ∃ z ∈ C, IsParallel (line a x) (line c z) := by
            have h4AB :=
              ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hA hB hABi ⟨b, hb⟩).out
              1 4).mp hAB
            have h4BC :=
              ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hB hC hBCi ⟨c₀, hc₀⟩).out
              1 4).mp hBC
            intro a ha x hx c hc
            obtain ⟨y, hyB, hpar1⟩ := h4AB a ha x hx b hb
            obtain ⟨z, hzC, hpar2⟩ := h4BC b hb y hyB c hc
            refine ⟨z, hzC, ?_⟩
            by_cases hxa : x = a
            · rw [hxa, line_self] at hpar1 ⊢
              have hyb : y = b := by
                by_contra hne
                have hline_by : IsLine (line b y) := ⟨b, y, Ne.symm hne, rfl⟩
                have hpos : 0 < min (rank ({a} : Set X)) (rank (line b y)) := by
                  rw [rank_singleton, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
                  norm_num
                have hlt : min (rank ({a} : Set X)) (rank (line b y)) < 3 := by
                  rw [rank_singleton, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
                  norm_num
                have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_singleton a)
                  (isFlat_line b y) hpos hlt hpar1
                rw [rank_singleton, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2] at heq
                norm_num at heq
              rw [hyb, line_self] at hpar2
              have hzc : z = c := by
                by_contra hne
                have hline_cz : IsLine (line c z) := ⟨c, z, Ne.symm hne, rfl⟩
                have hpos : 0 < min (rank ({b} : Set X)) (rank (line c z)) := by
                  rw [rank_singleton, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_cz).2]
                  norm_num
                have hlt : min (rank ({b} : Set X)) (rank (line c z)) < 3 := by
                  rw [rank_singleton, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_cz).2]
                  norm_num
                have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_singleton b)
                  (isFlat_line c z) hpos hlt hpar2
                rw [rank_singleton, ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_cz).2] at heq
                norm_num at heq
              rw [hzc, line_self]
              exact isParallel_singleton a c
            · have hline_ax : IsLine (line a x) := ⟨a, x, Ne.symm hxa, rfl⟩
              have hline_by : IsLine (line b y) := by
                have hpos : 0 < min (rank (line a x)) (rank (line b y)) := by
                  rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_ax).2]
                  exact lt_min (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
                    (rank_singleton b ▸ rank_mono (Set.singleton_subset_iff.mpr
                      (pair_subset_line b y (Or.inl rfl)))))
                have hlt : min (rank (line a x)) (rank (line b y)) < 3 := by
                  rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_ax).2]
                  exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
                have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_line a x)
                  (isFlat_line b y) hpos hlt hpar1
                exact (isLine_iff_isFlat_and_rank_eq_two _).mpr
                  ⟨isFlat_line b y, heq.symm.trans
                  ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_ax).2⟩
              have hline_cz : IsLine (line c z) := by
                have hpos : 0 < min (rank (line b y)) (rank (line c z)) := by
                  rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
                  exact lt_min (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
                    (rank_singleton c ▸ rank_mono (Set.singleton_subset_iff.mpr
                      (pair_subset_line c z (Or.inl rfl)))))
                have hlt : min (rank (line b y)) (rank (line c z)) < 3 := by
                  rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2]
                  exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
                have heq := rank_eq_of_isParallel (hR.isKRanked 3) (isFlat_line b y)
                  (isFlat_line c z) hpos hlt hpar2
                exact (isLine_iff_isFlat_and_rank_eq_two _).mpr
                  ⟨isFlat_line c z, heq.symm.trans
                  ((isLine_iff_isFlat_and_rank_eq_two _).mp hline_by).2⟩
              exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
                hline_ax hline_by hline_cz hpar1 hpar2
          by_cases hACi : (A ∩ C).Nonempty
          · obtain ⟨a, haA, haC⟩ := hACi
            have hAsubC : A ⊆ C := by
              intro x hxA
              obtain ⟨z, hzC, hpar⟩ := hclaim a haA x hxA a haC
              have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a x) (isFlat_line a z)
                ⟨a, pair_subset_line a x (Or.inl rfl), pair_subset_line a z (Or.inl rfl)⟩).mp hpar
              exact hC a haC z hzC (heq ▸ pair_subset_line a x (Or.inr rfl))
            exact isSubparallel_of_subset hAsubC
          · rw [Set.not_nonempty_iff_eq_empty] at hACi
            exact ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hA hC hACi ⟨c₀, hc₀⟩).out
              1 4).mpr hclaim

/-- **Corollary 6.5.6.** For any flats `A, B, C` in a proaffine regular liner `X`,
`IsParallel A B → IsParallel B C → IsParallel A C`. -/
theorem isParallel_trans_of_isProaffine_of_isRegular (hPA : IsProaffine X)
    (hReg : IsRegular X) {A B C : Set X} (hA : IsFlat A) (hB : IsFlat B) (hC : IsFlat C)
    (hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C :=
  ⟨isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg hA hB hC hAB.1 hBC.1,
    isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg hC hB hA hBC.2 hAB.2⟩

/-- **Theorem 6.5.8.** Let `A, B` be parallel flats in a proaffine regular liner `X` and
`L` be a line in `flatHull (A ∪ B)`. If `∃! a, a ∈ L ∩ A`, then `∃! b, b ∈ L ∩ B`. -/
theorem exists_unique_inter_of_isParallel_of_isProaffine_of_isRegular (hPA : IsProaffine X)
    (hReg : IsRegular X) {A B L : Set X} (hA : IsFlat A) (hB : IsFlat B) (hL : IsLine L)
    (hpar : IsParallel A B) (hLsub : L ⊆ flatHull (A ∪ B)) (hLA : ∃! a, a ∈ L ∩ A) :
    ∃! b, b ∈ L ∩ B := by
  have hR : IsRanked X := isRanked_of_isRegular hReg
  have hWM : IsWeaklyModular X := isWeaklyModular_of_isRegular hReg
  have hUniq := ((isProaffine_tfae_of_isRegular hReg).out 1 3).mp hPA
  obtain ⟨a, ⟨haL, haA⟩, ha_uniq⟩ := hLA
  have hL_not_sub_A : ¬ L ⊆ A := by
    intro hsub
    obtain ⟨c, hcL, hca⟩ := hL.exists_ne a
    exact hca (ha_uniq c ⟨hcL, hsub hcL⟩)
  have hdisj : A ∩ B = ∅ := by
    by_contra hne
    have hEq := (isParallel_iff_eq_of_inter_nonempty hA hB
      (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar
    rw [hEq, Set.union_self, flatHull_eq_self hB] at hLsub
    exact hL_not_sub_A (hEq ▸ hLsub)
  have hBne : B.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.union_empty, flatHull_eq_self hA] at hLsub
    exact hL_not_sub_A hLsub
  have hLB_ne : (L ∩ B).Nonempty := by
    by_contra hLB_empty
    rw [Set.not_nonempty_iff_eq_empty] at hLB_empty
    obtain ⟨b, hbB⟩ := hBne
    have hbL : b ∉ L := fun h => Set.notMem_empty b (hLB_empty ▸ ⟨h, hbB⟩)
    set P := flatHull (insert b L)
    have hP : IsPlane P := isPlane_flatHull_insert hL hbL
    have hL_in_aB : L ⊆ flatHull (insert a B) :=
      hLsub.trans (flatHull_minimal (isFlat_flatHull _)
        (Set.union_subset (hpar.1 a haA) ((Set.subset_insert a B).trans (subset_flatHull _))))
    obtain ⟨c, hcL, hca⟩ := hL.exists_ne a
    obtain ⟨F₀, hF₀sub, hcF₀⟩ := mem_flatHull_iff_exists_finset.mp (hL_in_aB hcL)
    classical
    set F : Finset X := insert b (F₀.erase a)
    have hFB : (F : Set X) ⊆ B := by
      intro z hz
      simp only [F, Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
        Set.mem_sdiff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | ⟨hz₀, hza⟩
      · exact hbB
      · exact (Set.mem_insert_iff.mp (hF₀sub hz₀)).resolve_left hza
    have hF₀_in : (F₀ : Set X) ⊆ insert a (F : Set X) := by
      intro z hz
      by_cases hza : z = a
      · exact Set.mem_insert_iff.mpr (Or.inl hza)
      · exact Set.mem_insert_of_mem a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hza, hz⟩))
    set Q := flatHull (F : Set X)
    have hQB : Q ⊆ B := flatHull_minimal hB hFB
    have haQ : a ∉ Q := fun ha' => Set.notMem_empty a (hdisj ▸ ⟨haA, hQB ha'⟩)
    have hbQ : b ∈ Q := subset_flatHull _ (Finset.mem_insert_self b _)
    have hbP : b ∈ P := subset_flatHull _ (Set.mem_insert b L)
    have hc_in_aQ : c ∈ flatHull (insert a Q) := by
      have h1 : flatHull (F₀ : Set X) ⊆ flatHull (insert a (F : Set X)) := flatHull_mono hF₀_in
      rw [← flatHull_insert_flatHull (F : Set X) a] at h1
      exact h1 hcF₀
    have hPQ_eq : flatHull (P ∪ Q) = flatHull (insert a Q) := by
      apply Set.Subset.antisymm
      · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
        · refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
            (subset_flatHull _ (Set.mem_insert_of_mem a hbQ)) ?_)
          rw [← hL.line_eq haL hcL hca.symm]
          exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert a Q)) c hc_in_aQ
        · exact (Set.subset_insert a Q).trans (subset_flatHull _)
      · refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
          (subset_flatHull _ (Or.inl (subset_flatHull _ (Set.mem_insert_of_mem b haL))))
          (Set.subset_union_right.trans (subset_flatHull _)))
    have hQfin : rank Q < Cardinal.aleph0 := by
      rw [rank_flatHull]
      exact (rank_le_mk (F : Set X)).trans_lt (Cardinal.lt_aleph0_of_finite _)
    have hrk_PQ : rank (P ∪ Q) = rank Q + 1 := by
      rw [← rank_flatHull (P ∪ Q), hPQ_eq, rank_flatHull]
      apply le_antisymm
      · obtain ⟨S, hQS, hSmk⟩ := exists_set_mk_eq_rank Q
        calc rank (insert a Q) ≤ #(insert a S : Set X) :=
              rank_le_mk_of_subset_flatHull (Set.insert_subset
                (subset_flatHull _ (Set.mem_insert a S))
                (hQS.trans (flatHull_mono (Set.subset_insert a S))))
          _ ≤ #S + 1 := by
              rw [← Set.union_singleton]
              exact (Cardinal.mk_union_le S {a}).trans (by simp)
          _ = rank Q + 1 := by rw [hSmk]
      · apply cardinal_add_one_le_of_lt hQfin
        refine lt_of_le_of_ne (rank_mono (Set.subset_insert a Q)) ?_
        intro heq
        have hEq := hR Q (flatHull (insert a Q)) (isFlat_flatHull _) (isFlat_flatHull _)
          ((Set.subset_insert a Q).trans (subset_flatHull _)) (by rw [heq, rank_flatHull]) hQfin
        exact haQ (hEq ▸ subset_flatHull _ (Set.mem_insert a Q))
    have hmod := hWM P Q (isFlat_flatHull _) (isFlat_flatHull _) ⟨b, hbP, hbQ⟩
    unfold IsModularPair at hmod
    rw [hrk_PQ, hP.2] at hmod
    have heq1 : rank Q + (1 + rank (P ∩ Q)) = rank Q + 3 := by
      calc rank Q + (1 + rank (P ∩ Q)) = (rank Q + 1) + rank (P ∩ Q) := (add_assoc _ _ _).symm
        _ = 3 + rank Q := hmod
        _ = rank Q + 3 := add_comm _ _
    have heq2 : 1 + rank (P ∩ Q) = 3 := cardinal_add_left_cancel heq1 (Or.inl hQfin)
    have hrk_inter : rank (P ∩ Q) = 2 := by
      have h13 : (1 : Cardinal.{u}) + 2 = 3 := by norm_num
      rw [← h13] at heq2
      exact cardinal_add_left_cancel heq2 (Or.inl Cardinal.one_lt_aleph0)
    have hΛ : IsLine (P ∩ Q) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr
        ⟨isFlat_inter' (isFlat_flatHull _) (isFlat_flatHull _), hrk_inter⟩
    have hΛL_disj : (P ∩ Q) ∩ L = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzPQ hzL
      exact Set.notMem_empty z (hLB_empty ▸ ⟨hzL, hQB hzPQ.2⟩)
    have hΛL : IsParallel (P ∩ Q) L := (isParallel_lines_iff (hR.isKRanked 3) hΛ hL).mpr
      ⟨(rank_mono (Set.union_subset Set.inter_subset_left
        ((Set.subset_insert b L).trans (subset_flatHull _)))).trans_eq hP.2, Or.inr hΛL_disj⟩
    obtain ⟨y, hyPQ, hyb⟩ := hΛ.exists_ne b
    have h4BA := ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hB hA
      (Set.inter_comm A B ▸ hdisj) ⟨a, haA⟩).out 1 4).mp hpar.2
    obtain ⟨x, hxA, hpar_by⟩ := h4BA b hbB y (hQB hyPQ.2) a haA
    rw [hΛ.line_eq ⟨hbP, hbQ⟩ hyPQ hyb.symm] at hpar_by
    have hL_eq : L = line a x :=
      hUniq (P ∩ Q) (isFlat_of_isLine hΛ) a
      (fun ha' => Set.notMem_empty a (hdisj ▸ ⟨haA, hQB ha'.2⟩))
        L (line a x) (isFlat_of_isLine hL) (isFlat_line a x) haL
        (pair_subset_line a x (Or.inl rfl)) (isParallel_symm hΛL) (isParallel_symm hpar_by)
    exact hL_not_sub_A (hL_eq ▸ hA a haA x hxA)
  obtain ⟨b, hbL, hbB⟩ := hLB_ne
  refine ⟨b, ⟨hbL, hbB⟩, fun b' ⟨hb'L, hb'B⟩ => ?_⟩
  by_contra hne
  have hLeq : L = line b b' := (hL.line_eq hbL hb'L (Ne.symm hne)).symm
  have hLsubB : L ⊆ B := hLeq ▸ hB b hbB b' hb'B
  exact Set.notMem_empty a (hdisj ▸ ⟨haA, hLsubB haL⟩)

/-- **Lemma 6.5.10.** Let `X` be a proaffine regular liner, `A, B` flats with `IsSubparallel A B`
and `rank A < ℵ₀`, and `L` a line with `(L ∩ A).Nonempty` and `IsSubparallel L B`.
Then `IsSubparallel (flatHull (A ∪ L)) B`. -/
theorem isSubparallel_union_line_of_rank_lt_aleph0 (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B L : Set X} (hA : IsFlat A) (hB : IsFlat B) (hL : IsLine L)
    (hAfin : rank A < Cardinal.aleph0) (hAB : IsSubparallel A B) (hLB : IsSubparallel L B)
    (hLA : (L ∩ A).Nonempty) : IsSubparallel (flatHull (A ∪ L)) B := by
  have hR : IsRanked X := isRanked_of_isRegular hReg
  have hWM : IsWeaklyModular X := isWeaklyModular_of_isRegular hReg
  have hLf := isFlat_of_isLine hL
  obtain ⟨a, haL, haA⟩ := hLA
  by_cases haB : a ∈ B
  · have hAsub : A ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB ⟨a, haA, haB⟩).mp hAB
    have hLsub : L ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB ⟨a, haL, haB⟩).mp hLB
    exact isSubparallel_of_subset (flatHull_minimal hB (Set.union_subset hAsub hLsub))
  · have hABd : A ∩ B = ∅ := by
      by_contra hne
      exact haB ((isSubparallel_iff_subset_of_inter_nonempty hB
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hAB haA)
    have hLBd : L ∩ B = ∅ := by
      by_contra hne
      exact haB ((isSubparallel_iff_subset_of_inter_nonempty hB
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hLB haL)
    by_cases hLsubA : L ⊆ A
    · rw [Set.union_eq_left.mpr hLsubA, flatHull_eq_self hA]
      exact hAB
    · have hBne : B.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty.mp h] at hLB
        obtain ⟨c, hcL, hca⟩ := hL.exists_ne a
        have hc : c ∈ ({a} : Set X) := by simpa [flatHull_singleton] using hLB a haL hcL
        exact hca (Set.mem_singleton_iff.mp hc)
      obtain ⟨b, hbB⟩ := hBne
      set A' := B ∩ flatHull (insert b A)
      set L' := B ∩ flatHull (insert b L)
      have hA'f : IsFlat A' := isFlat_inter' hB (isFlat_flatHull _)
      have hL'f : IsFlat L' := isFlat_inter' hB (isFlat_flatHull _)
      have h2A :=
        ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hA hB hABd ⟨b, hbB⟩).out 1 2).mp hAB
      have hAA' : IsParallel A A' := h2A b hbB
      have h2L :=
        ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hLf hB hLBd ⟨b, hbB⟩).out 1 2).mp hLB
      have hLL' : IsParallel L L' := h2L b hbB
      obtain ⟨c, hcL, hcA⟩ := Set.not_subset.mp hLsubA
      have hca : c ≠ a := fun h => hcA (h ▸ haA)
      have hAL_eq : flatHull (A ∪ L) = flatHull (insert c A) := by
        apply Set.Subset.antisymm
        · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset
            ((Set.subset_insert c A).trans (subset_flatHull _)) ?_)
          rw [← hL.line_eq haL hcL hca.symm]
          exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem c haA))
            c (subset_flatHull _ (Set.mem_insert c A))
        · exact flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (Or.inr hcL))
              (Set.subset_union_left.trans (subset_flatHull _)))
      have hrkAL : rank (flatHull (A ∪ L)) = rank A + 1 := by
        rw [hAL_eq, rank_flatHull]
        apply le_antisymm
        · obtain ⟨S, hAS, hSmk⟩ := exists_set_mk_eq_rank A
          calc rank (insert c A) ≤ #(insert c S : Set X) :=
                rank_le_mk_of_subset_flatHull (Set.insert_subset
                  (subset_flatHull _ (Set.mem_insert c S))
                  (hAS.trans (flatHull_mono (Set.subset_insert c S))))
            _ ≤ #S + 1 := by
                rw [← Set.union_singleton]
                exact (Cardinal.mk_union_le S {c}).trans (by simp)
            _ = rank A + 1 := by rw [hSmk]
        · apply cardinal_add_one_le_of_lt hAfin
          refine lt_of_le_of_ne (rank_mono (Set.subset_insert c A)) ?_
          intro heq
          have hEq := hR A (flatHull (insert c A)) hA (isFlat_flatHull _)
            ((Set.subset_insert c A).trans (subset_flatHull _)) (by rw [rank_flatHull, heq]) hAfin
          exact hcA (hEq ▸ subset_flatHull _ (Set.mem_insert c A))
      have hA'rk : rank A' = rank A := by
        have hpos : 0 < min (rank A) (rank A') := by
          refine lt_min ?_ ?_
          · exact lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
              (rank_singleton a ▸ rank_mono (Set.singleton_subset_iff.mpr haA))
          · exact lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
              (rank_singleton b ▸ rank_mono (Set.singleton_subset_iff.mpr
                ⟨hbB, subset_flatHull _ (Set.mem_insert b A)⟩))
        have hlt : min (rank A) (rank A') < Cardinal.aleph0 :=
          lt_of_le_of_lt (min_le_left _ _) hAfin
        exact (rank_eq_of_isParallel (hR.isKRanked Cardinal.aleph0) hA hA'f hpos hlt hAA').symm
      have hL'line : IsLine L' := by
        have hLrk : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
        have hpos : 0 < min (rank L) (rank L') := by
          rw [hLrk]
          exact lt_min (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : Cardinal.{u}) < 1)
            (rank_singleton b ▸ rank_mono (Set.singleton_subset_iff.mpr
              ⟨hbB, subset_flatHull _ (Set.mem_insert b L)⟩)))
        have hlt : min (rank L) (rank L') < 3 := by
          rw [hLrk]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have heq := rank_eq_of_isParallel (hR.isKRanked 3) hLf hL'f hpos hlt hLL'
        exact (isLine_iff_isFlat_and_rank_eq_two L').mpr ⟨hL'f, heq.symm.trans hLrk⟩
      have hbL' : b ∈ L' := ⟨hbB, subset_flatHull _ (Set.mem_insert b L)⟩
      obtain ⟨c', hc'L', hc'b⟩ := hL'line.exists_ne b
      have hc'A' : c' ∉ A' := by
        intro hc'in
        have hA'Ad : A' ∩ A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ =>
          Set.notMem_empty z (hABd ▸ ⟨hz2, hz1.1⟩)
        have h4 := ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hA'f hA hA'Ad ⟨a, haA⟩).out
          1 4).mp hAA'.2
        obtain ⟨c'', hc''A, hpar_c⟩ :=
          h4 b ⟨hbB, subset_flatHull _ (Set.mem_insert b A)⟩ c' hc'in a haA
        rw [hL'line.line_eq hbL' hc'L' hc'b.symm] at hpar_c
        have hpar_ac : IsParallel (line a c'') L :=
          isParallel_trans_of_isProaffine_of_isRegular hPA hReg (isFlat_line a c'') hL'f hLf
            (isParallel_symm hpar_c) (isParallel_symm hLL')
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c'') hLf
          ⟨a, pair_subset_line a c'' (Or.inl rfl), haL⟩).mp hpar_ac
        exact hcA (hA a haA c'' hc''A (heq.symm ▸ hcL))
      have hA'L'_eq : flatHull (A' ∪ L') = flatHull (insert c' A') := by
        apply Set.Subset.antisymm
        · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset
            ((Set.subset_insert c' A').trans (subset_flatHull _)) ?_)
          rw [← hL'line.line_eq hbL' hc'L' hc'b.symm]
          exact isFlat_flatHull _ b (subset_flatHull (insert c' A') (Set.mem_insert_of_mem c'
            ⟨hbB, subset_flatHull _ (Set.mem_insert b A)⟩))
            c' (subset_flatHull _ (Set.mem_insert c' A'))
        · exact flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (Or.inr hc'L'))
              (Set.subset_union_left.trans (subset_flatHull _)))
      have hrkA'L' : rank (flatHull (A' ∪ L')) = rank A + 1 := by
        rw [hA'L'_eq, rank_flatHull, ← hA'rk]
        have hA'fin : rank A' < Cardinal.aleph0 := hA'rk.symm ▸ hAfin
        apply le_antisymm
        · obtain ⟨S, hS, hSmk⟩ := exists_set_mk_eq_rank A'
          calc rank (insert c' A') ≤ #(insert c' S : Set X) :=
                rank_le_mk_of_subset_flatHull (Set.insert_subset
                  (subset_flatHull _ (Set.mem_insert c' S))
                  (hS.trans (flatHull_mono (Set.subset_insert c' S))))
            _ ≤ #S + 1 := by
                rw [← Set.union_singleton]
                exact (Cardinal.mk_union_le S {c'}).trans (by simp)
            _ = rank A' + 1 := by rw [hSmk]
        · apply cardinal_add_one_le_of_lt hA'fin
          refine lt_of_le_of_ne (rank_mono (Set.subset_insert c' A')) ?_
          intro heq
          have hEq := hR A' (flatHull (insert c' A')) hA'f (isFlat_flatHull _)
            ((Set.subset_insert c' A').trans (subset_flatHull _))
            (by rw [rank_flatHull, heq]) hA'fin
          exact hc'A' (hEq ▸ subset_flatHull _ (Set.mem_insert c' A'))
      have hU_sub : flatHull (A ∪ L) ∪ flatHull (A' ∪ L') ⊆ flatHull
        (insert b (flatHull (A ∪ L))) := by
        refine Set.union_subset ((Set.subset_insert b _).trans (subset_flatHull _)) ?_
        refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
        · exact Set.inter_subset_right.trans (flatHull_mono (Set.insert_subset_insert
            (Set.subset_union_left.trans (subset_flatHull _))))
        · exact Set.inter_subset_right.trans (flatHull_mono (Set.insert_subset_insert
            (Set.subset_union_right.trans (subset_flatHull _))))
      have hrkU_le : rank (flatHull (A ∪ L) ∪ flatHull (A' ∪ L')) ≤ rank A + 2 := by
        calc rank (flatHull (A ∪ L) ∪ flatHull (A' ∪ L'))
            ≤ rank (flatHull (insert b (flatHull (A ∪ L)))) := rank_mono hU_sub
          _ = rank (insert b (flatHull (A ∪ L))) := rank_flatHull _
          _ ≤ rank (flatHull (A ∪ L)) + 1 := by
              obtain ⟨S, hS, hSmk⟩ := exists_set_mk_eq_rank (flatHull (A ∪ L))
              calc rank (insert b (flatHull (A ∪ L))) ≤ #(insert b S : Set X) :=
                    rank_le_mk_of_subset_flatHull (Set.insert_subset
                      (subset_flatHull _ (Set.mem_insert b S))
                      (hS.trans (flatHull_mono (Set.subset_insert b S))))
                _ ≤ #S + 1 := by
                    rw [← Set.union_singleton]
                    exact (Cardinal.mk_union_le S {b}).trans (by simp)
                _ = rank (flatHull (A ∪ L)) + 1 := by rw [hSmk]
          _ = rank A + 2 := by rw [hrkAL, add_assoc]; norm_num
      have hI_empty : flatHull (A ∪ L) ∩ flatHull (A' ∪ L') = ∅ := by
        by_contra hIne
        set I := flatHull (A ∪ L) ∩ flatHull (A' ∪ L')
        have hIf : IsFlat I := isFlat_inter' (isFlat_flatHull _) (isFlat_flatHull _)
        have hIB : I ⊆ B := Set.inter_subset_right.trans
          (flatHull_minimal hB (Set.union_subset Set.inter_subset_left Set.inter_subset_left))
        have hmod := hWM (flatHull (A ∪ L)) (flatHull (A' ∪ L'))
          (isFlat_flatHull _) (isFlat_flatHull _) (Set.nonempty_iff_ne_empty.mpr hIne)
        unfold IsModularPair at hmod
        rw [hrkAL, hrkA'L'] at hmod
        have hle1 : (rank A + 2) + rank A ≤ (rank A + 2) + rank I := by
          calc (rank A + 2) + rank A = (rank A + 1) + (rank A + 1) := by ring
            _ = rank (flatHull (A ∪ L) ∪ flatHull (A' ∪ L')) + rank I := hmod.symm
            _ ≤ (rank A + 2) + rank I := add_le_add hrkU_le le_rfl
        have hArk_le_I : rank A ≤ rank I := by
          obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hAfin
          rw [hn] at hle1 ⊢
          by_contra hlt
          rw [not_le] at hlt
          obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hlt.trans (Cardinal.natCast_lt_aleph0 (n := n)))
          rw [hm] at hle1 hlt
          norm_cast at hle1 hlt
          omega
        have hI_le_AL : rank I ≤ rank A + 1 := (rank_mono Set.inter_subset_left).trans_eq hrkAL
        have hI_lt_AL : rank I < rank A + 1 := by
          refine lt_of_le_of_ne hI_le_AL ?_
          intro heq
          have hALfin : rank (flatHull (A ∪ L)) < Cardinal.aleph0 := by
            rw [hrkAL]; exact Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0
          have hEq := hR I (flatHull (A ∪ L)) hIf (isFlat_flatHull _)
            Set.inter_subset_left (by rw [hrkAL, heq]) (by rw [heq, ← hrkAL]; exact hALfin)
          exact haB (hIB (hEq ▸ subset_flatHull _ (Or.inl haA)))
        have hrkI : rank I = rank A := by
          obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hAfin
          obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hI_lt_AL.trans
            (Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0))
          rw [hn, hm] at hArk_le_I hI_lt_AL ⊢
          norm_cast at hArk_le_I hI_lt_AL ⊢
          omega
        have hAI_disj : A ∩ I = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzA, hzI⟩ =>
          Set.notMem_empty z (hABd ▸ ⟨hzA, hIB hzI⟩)
        have hAI_rk : rank (A ∪ I) = rank A + 1 := by
          apply le_antisymm
          · exact (rank_mono (Set.union_subset (Set.subset_union_left.trans (subset_flatHull _))
              Set.inter_subset_left)).trans_eq hrkAL
          · apply cardinal_add_one_le_of_lt hAfin
            refine lt_of_le_of_ne (rank_mono Set.subset_union_left) ?_
            intro heq
            have hEq := hR A (flatHull (A ∪ I)) hA (isFlat_flatHull _)
              (Set.subset_union_left.trans (subset_flatHull _)) (by rw [rank_flatHull, heq]) hAfin
            obtain ⟨z, hzI⟩ := Set.nonempty_iff_ne_empty.mpr hIne
            exact Set.notMem_empty z (hAI_disj ▸ ⟨hEq ▸ subset_flatHull _ (Or.inr hzI), hzI⟩)
        have hAI_par : IsParallel A I := by
          have hiff := (isParallel_tfae_finite (hR.isKRanked Cardinal.aleph0) hA hIf ⟨a, haA⟩
            (Set.nonempty_iff_ne_empty.mpr hIne)
            (by rw [hrkI, max_self]; exact hAfin) (by rw [hrkI, min_self]; exact hAfin)).out 1 4
          rw [hiff]
          exact Or.inr ⟨hAI_disj, hAI_rk.symm, by rw [hAI_rk, hrkI]⟩
        have hL_in_AI : L ⊆ flatHull (A ∪ I) := by
          have hEq := hR (flatHull (A ∪ I)) (flatHull (A ∪ L)) (isFlat_flatHull _)
            (isFlat_flatHull _)
            (flatHull_minimal (isFlat_flatHull _) (Set.union_subset
              (Set.subset_union_left.trans (subset_flatHull _)) Set.inter_subset_left))
            (by rw [rank_flatHull, hAI_rk, hrkAL])
            (by rw [rank_flatHull,
            hAI_rk]; exact Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0)
          exact (Set.subset_union_right.trans (subset_flatHull _)).trans hEq.symm.subset
        have hLA_uniq : ∃! z, z ∈ L ∩ A := by
          refine ⟨a, ⟨haL, haA⟩, fun z ⟨hzL, hzA⟩ => ?_⟩
          by_contra hne
          exact hLsubA ((hL.line_eq haL hzL (Ne.symm hne)).symm ▸ hA a haA z hzA)
        obtain ⟨z, ⟨hzL, hzI⟩, _⟩ :=
          exists_unique_inter_of_isParallel_of_isProaffine_of_isRegular hPA hReg hA hIf hL
            hAI_par hL_in_AI hLA_uniq
        exact Set.notMem_empty z (hLBd ▸ ⟨hzL, hIB hzI⟩)
      have hAL_par_A'L' : IsParallel (flatHull (A ∪ L)) (flatHull (A' ∪ L')) := by
        have hALfin : rank (flatHull (A ∪ L)) < Cardinal.aleph0 := by
          rw [hrkAL]; exact Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0
        have hiff := (isParallel_tfae_finite (hR.isKRanked Cardinal.aleph0)
          (isFlat_flatHull (A ∪ L)) (isFlat_flatHull (A' ∪ L'))
          ⟨a, subset_flatHull _ (Or.inl haA)⟩
          ⟨b, subset_flatHull _ (Or.inr hbL')⟩
          (by rw [hrkAL, hrkA'L',
          max_self]; exact Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0)
          (by rw [hrkAL, hrkA'L',
          min_self]; exact Cardinal.add_lt_aleph0 hAfin Cardinal.one_lt_aleph0)).out 1 4
        rw [hiff]
        have hrkU_eq : rank (flatHull (A ∪ L) ∪ flatHull (A' ∪ L')) = rank A + 2 := by
          apply le_antisymm hrkU_le
          have h1 : rank (flatHull (A ∪ L)) + 1 ≤ rank (flatHull (A ∪ L) ∪ flatHull (A' ∪ L')) := by
            apply cardinal_add_one_le_of_lt hALfin
            refine lt_of_le_of_ne (rank_mono Set.subset_union_left) ?_
            intro heq
            have hEq := hR (flatHull (A ∪ L)) (flatHull (flatHull (A ∪ L) ∪ flatHull (A' ∪ L')))
              (isFlat_flatHull _) (isFlat_flatHull _)
              (Set.subset_union_left.trans (subset_flatHull _)) (by rw [heq, rank_flatHull]) hALfin
            have hb_in : b ∈ flatHull (A ∪ L) :=
              hEq ▸ subset_flatHull _ (Or.inr (subset_flatHull _ (Or.inr hbL')))
            exact Set.notMem_empty b (hI_empty ▸ ⟨hb_in, subset_flatHull _ (Or.inr hbL')⟩)
          rwa [hrkAL, add_assoc, (by norm_num : (1 : Cardinal.{u}) + 1 = 2)] at h1
        refine Or.inr ⟨hI_empty, ?_, ?_⟩
        · rw [hrkAL, hrkU_eq, add_assoc]; norm_num
        · rw [hrkA'L', hrkU_eq, add_assoc]; norm_num
      have hA'L'_sub_B : flatHull (A' ∪ L') ⊆ B :=
        flatHull_minimal hB (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      intro x hx
      exact (hAL_par_A'L'.1 x hx).trans (flatHull_mono (Set.insert_subset_insert hA'L'_sub_B))

/-- **Lemma 6.5.11.** Let `A, B` be flats in a proaffine regular liner `X`, and `L` a line
with `(A ∩ L).Nonempty`. If `IsSubparallel A B` and `IsSubparallel L B`, then
`IsSubparallel (flatHull (A ∪ L)) B`. -/
theorem isSubparallel_union_line (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B L : Set X} (hA : IsFlat A) (hB : IsFlat B) (hL : IsLine L)
    (hAB : IsSubparallel A B) (hLB : IsSubparallel L B) (hAL : (A ∩ L).Nonempty) :
    IsSubparallel (flatHull (A ∪ L)) B := by
  have hR : IsRanked X := isRanked_of_isRegular hReg
  obtain ⟨a, haA, haL⟩ := hAL
  by_cases haB : a ∈ B
  · have hAsub : A ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB ⟨a, haA, haB⟩).mp hAB
    have hLsub : L ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB ⟨a, haL, haB⟩).mp hLB
    exact isSubparallel_of_subset (flatHull_minimal hB (Set.union_subset hAsub hLsub))
  · have hsub_aB : flatHull (A ∪ L) ⊆ flatHull (insert a B) :=
      flatHull_minimal (isFlat_flatHull _) (Set.union_subset (hAB a haA) (hLB a haL))
    have hdisj : flatHull (A ∪ L) ∩ B = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzAL hzB
      obtain ⟨F₀, hF₀sub, hzF₀⟩ := mem_flatHull_iff_exists_finset.mp hzAL
      classical
      set F : Finset X := insert a (F₀.filter (· ∈ A))
      have hFA : (F : Set X) ⊆ A := by
        intro w hw
        simp only [F, Finset.coe_insert, Finset.coe_filter, Set.mem_insert_iff,
          Set.mem_ofPred_eq] at hw
        rcases hw with rfl | ⟨_, hwA⟩
        · exact haA
        · exact hwA
      have hF₀_in : (F₀ : Set X) ⊆ flatHull (F : Set X) ∪ L := by
        intro w hw
        rcases hF₀sub hw with hwA | hwL
        · exact Or.inl (subset_flatHull _
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hw, hwA⟩)))
        · exact Or.inr hwL
      have hFsub : IsSubparallel (flatHull (F : Set X)) B := by
        have hsubA : flatHull (F : Set X) ⊆ A := flatHull_minimal hA hFA
        intro w hw
        exact hsubA.trans (hAB w (hsubA hw))
      have hFfin : rank (flatHull (F : Set X)) < Cardinal.aleph0 := by
        rw [rank_flatHull]
        exact (rank_le_mk (F : Set X)).trans_lt (Cardinal.lt_aleph0_of_finite _)
      have hFL_sub : IsSubparallel (flatHull (flatHull (F : Set X) ∪ L)) B :=
        isSubparallel_union_line_of_rank_lt_aleph0 hPA hReg (isFlat_flatHull _) hB hL hFfin
          hFsub hLB ⟨a, haL, subset_flatHull _ (Finset.mem_insert_self a _)⟩
      have hzFL : z ∈ flatHull (flatHull (F : Set X) ∪ L) := flatHull_mono hF₀_in hzF₀
      have hsubB := (isSubparallel_iff_subset_of_inter_nonempty hB ⟨z, hzFL, hzB⟩).mp hFL_sub
      exact haB (hsubB (subset_flatHull _ (Or.inr haL)))
    have hEx := isRanked_iff_hasExchange.mp hR
    intro x hx
    have hxB : x ∉ B := fun h => Set.notMem_empty x (hdisj ▸ ⟨hx, h⟩)
    have ha_in : a ∈ flatHull (insert x B) := hEx B hB a haB x (hsub_aB hx) hxB
    exact hsub_aB.trans (flatHull_minimal (isFlat_flatHull _)
      (Set.insert_subset ha_in ((Set.subset_insert x B).trans (subset_flatHull _))))

/-- **Theorem 6.5.9.** A nonempty flat `A` in a proaffine regular liner `X` is subparallel
to a flat `B` if and only if there exist `a ∈ A` and `Λ ⊆ A` such that `A = flatHull Λ`
and `∀ x ∈ Λ, IsSubparallel (line a x) B`. -/
theorem isSubparallel_iff_exists_generating_lines (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAne : A.Nonempty) :
    IsSubparallel A B ↔
      ∃ a ∈ A, ∃ Λ ⊆ A, A = flatHull Λ ∧ ∀ x ∈ Λ, IsSubparallel (line a x) B := by
  constructor
  · intro hAB
    obtain ⟨a, ha⟩ := hAne
    refine ⟨a, ha, A, Set.Subset.rfl, (flatHull_eq_self hA).symm, fun x hx y hy => ?_⟩
    exact (hA a ha x hx).trans (hAB y (hA a ha x hx hy))
  · rintro ⟨a, haA, Λ, hΛA, rfl, hlines⟩
    by_cases haB : a ∈ B
    · have hΛB : Λ ⊆ B := fun x hx =>
        (isSubparallel_iff_subset_of_inter_nonempty hB
          ⟨a, pair_subset_line a x (Or.inl rfl), haB⟩).mp (hlines x hx)
          (pair_subset_line a x (Or.inr rfl))
      exact isSubparallel_of_subset (flatHull_minimal hB hΛB)
    · have hfin : ∀ F : Finset X, (F : Set X) ⊆ Λ →
          IsSubparallel (flatHull (insert a (F : Set X))) B := by
        intro F
        classical
        induction F using Finset.induction with
        | empty =>
          intro _
          have h : insert a (↑(∅ : Finset X) : Set X) = {a} := by ext; simp
          rw [h, flatHull_singleton]
          intro x hx
          rw [Set.mem_singleton_iff.mp hx]
          exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert a B))
        | @insert x F hxF ih =>
          intro hsub
          have hxΛ : x ∈ Λ := hsub (Finset.mem_insert_self x F)
          have hFΛ : (F : Set X) ⊆ Λ :=
            (Finset.coe_subset.mpr (Finset.subset_insert x F)).trans hsub
          have hFsub := ih hFΛ
          by_cases hxa : x = a
          · subst hxa
            have heq : insert x (insert x (F : Set X)) = insert x (F : Set X) := by simp
            simpa [heq] using hFsub
          · have hline_ax : IsLine (line a x) := ⟨a, x, Ne.symm hxa, rfl⟩
            have hFfin : rank (flatHull (insert a (F : Set X))) < Cardinal.aleph0 := by
              rw [rank_flatHull]
              exact (rank_le_mk (insert a (F : Set X))).trans_lt
                (F.finite_toSet.insert a).lt_aleph0
            have hU := isSubparallel_union_line_of_rank_lt_aleph0 hPA hReg (isFlat_flatHull _) hB
              hline_ax hFfin hFsub (hlines x hxΛ)
              ⟨a, pair_subset_line a x (Or.inl rfl), subset_flatHull _ (Set.mem_insert a _)⟩
            have hEq : flatHull (insert a (insert x (F : Set X))) =
                flatHull (flatHull (insert a (F : Set X)) ∪ line a x) := by
              apply Set.Subset.antisymm
              · refine flatHull_minimal (isFlat_flatHull _) ?_
                rw [Set.insert_subset_iff, Set.insert_subset_iff]
                refine ⟨subset_flatHull _ (Or.inr (pair_subset_line a x (Or.inl rfl))),
                  subset_flatHull _ (Or.inr (pair_subset_line a x (Or.inr rfl))),
                  ((Set.subset_insert a (F : Set X)).trans (subset_flatHull _)).trans
                    (Set.subset_union_left.trans (subset_flatHull _))⟩
              · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
                · exact flatHull_mono (Set.insert_subset_insert (Set.subset_insert x _))
                · exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert a _))
                    x (subset_flatHull _ (Set.mem_insert_of_mem a (Set.mem_insert x _)))
            simpa [Finset.coe_insert, hEq] using hU
      have hR : IsRanked X := isRanked_of_isRegular hReg
      have hEx := isRanked_iff_hasExchange.mp hR
      have hsub_aB : flatHull Λ ⊆ flatHull (insert a B) := by
        intro z hz
        obtain ⟨F, hFΛ, hzF⟩ := mem_flatHull_iff_exists_finset.mp hz
        have hFsub := hfin F hFΛ a (subset_flatHull _ (Set.mem_insert a _))
        exact hFsub (flatHull_mono (Set.subset_insert a (F : Set X)) hzF)
      have hdisj : flatHull Λ ∩ B = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz hzB
        obtain ⟨F, hFΛ, hzF⟩ := mem_flatHull_iff_exists_finset.mp hz
        have hFsub := hfin F hFΛ
        have hz' : z ∈ flatHull (insert a (F : Set X)) :=
          flatHull_mono (Set.subset_insert a (F : Set X)) hzF
        have hsubB := (isSubparallel_iff_subset_of_inter_nonempty hB ⟨z, hz', hzB⟩).mp hFsub
        exact haB (hsubB (subset_flatHull _ (Set.mem_insert a _)))
      intro x hx
      have hxB : x ∉ B := fun h => Set.notMem_empty x (hdisj ▸ ⟨hx, h⟩)
      have ha_in : a ∈ flatHull (insert x B) := hEx B hB a haB x (hsub_aB hx) hxB
      exact hsub_aB.trans (flatHull_minimal (isFlat_flatHull _)
        (Set.insert_subset ha_in ((Set.subset_insert x B).trans (subset_flatHull _))))

end Liner
