import LeanGeom.Liner.Desargues.Inverse

/-!
# Parallel Desargues Theorems (Chapter 10, §10.8)

This file proves the Parallel Desargues Theorems for Desarguesian proaffine regular liners
(Theorems 10.8.1, 10.8.2, 10.8.5 and Corollary 10.8.13).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Plane-section helper: if `u, w, u', w' ∈ P` and `v, v' ∉ P` for a flat `P`, with
`u ≠ w`, `u' ≠ w'`, `line u v ∥ line u' v'`, and `line v w ∥ line v' w'`, then
`line u w ∥ line u' w'`. -/
private lemma isParallel_line_of_parallel_sides'
    (hPA : IsProaffine X) (hReg : IsRegular X) {P : Set X} (hP : IsFlat P)
    {u v w u' v' w' : X}
    (huP : u ∈ P) (hwP : w ∈ P) (hvP : v ∉ P) (huw : u ≠ w)
    (hu'P : u' ∈ P) (hw'P : w' ∈ P) (hv'P : v' ∉ P) (hu'w' : u' ≠ w')
    (huv : IsParallel (line u v) (line u' v'))
    (hvw : IsParallel (line v w) (line v' w')) :
    IsParallel (line u w) (line u' w') := by
  have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have hWM : IsWeaklyModular X :=
    ((weaklyModular_char_tfae (X := X)).out 3 1).mp (And.intro hRank hW)
  have hsub_gen : ∀ {a b c a' b' c' : X},
      IsSubparallel (line a b) (line a' b') →
      IsSubparallel (line b c) (line b' c') →
      IsSubparallel (flatHull ({a, b, c} : Set X)) (flatHull ({a', b', c'} : Set X)) := by
    intro a b c a' b' c' hab hbc
    rw [isSubparallel_iff_exists_generating_lines hPA hReg
      (isFlat_flatHull _) (isFlat_flatHull _) ⟨b, subset_flatHull _ (by simp)⟩]
    refine ⟨b, subset_flatHull _ (by simp), {a, b, c}, subset_flatHull _, rfl, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [line_comm]
      have hinc : line a' b' ⊆ flatHull ({a', b', c'} : Set X) :=
        isFlat_flatHull _ a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp))
      exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line x b) (isFlat_line a' b') (isFlat_flatHull _)
        hab (isSubparallel_of_subset hinc)
    · rw [line_self]
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst hy
      exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
    · have hinc : line b' c' ⊆ flatHull ({a', b', c'} : Set X) :=
        isFlat_flatHull _ b' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp))
      exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_line b x) (isFlat_line b' c') (isFlat_flatHull _)
        hbc (isSubparallel_of_subset hinc)
  have hparF : IsParallel (flatHull ({u, v, w} : Set X)) (flatHull ({u', v', w'} : Set X)) :=
    ⟨hsub_gen huv.1 hvw.1, hsub_gen huv.2 hvw.2⟩
  have hinter_eq : ∀ {a b c : X}, a ∈ P → c ∈ P → b ∉ P → a ≠ c →
      flatHull ({a, b, c} : Set X) ∩ P = line a c := by
    intro a b c haP hcP hbP hac
    have hLine : IsLine (line a c) := ⟨a, c, hac, rfl⟩
    have hb_not : b ∉ line a c := fun hb => hbP (hP a haP c hcP hb)
    have hPl : IsPlane (flatHull (insert b (line a c))) := isPlane_flatHull_insert hLine hb_not
    have hF_eq : flatHull (insert b (line a c)) = flatHull ({a, b, c} : Set X) := by
      rw [← flatHull_pair a c, flatHull_insert_flatHull]
      congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hF_rk : rank (flatHull ({a, b, c} : Set X)) = 3 := hF_eq ▸ hPl.2
    let I : Set X := flatHull ({a, b, c} : Set X) ∩ P
    have hI_flat : IsFlat I := fun x hx y hy z hz =>
      ⟨isFlat_flatHull _ x hx.1 y hy.1 hz, hP x hx.2 y hy.2 hz⟩
    have hLI : line a c ⊆ I := fun z hz =>
      ⟨isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hz,
        hP a haP c hcP hz⟩
    have hI_ne : I ≠ flatHull ({a, b, c} : Set X) := fun h =>
      hbP ((h.symm ▸ subset_flatHull _ (by simp : b ∈ ({a, b, c} : Set X)) : b ∈ I).2)
    have hI_lt : rank I < (3 : Cardinal.{u}) :=
      lt_of_le_of_ne (hF_rk ▸ rank_mono Set.inter_subset_left) fun h =>
        hI_ne (hRank I _ hI_flat (isFlat_flatHull _) Set.inter_subset_left
          (h.trans hF_rk.symm) (by rw [h]; exact Cardinal.ofNat_lt_aleph0))
    have hL_rk : rank (line a c) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLine).2
    have hI_rk : rank I = 2 := by
      have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank I := by
        rw [Nat.cast_ofNat, ← hL_rk]; exact rank_mono hLI
      have h2 : rank I < ((2 + 1 : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hI_lt
      simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
    exact (hRank (line a c) I (isFlat_line a c) hI_flat hLI (hL_rk.trans hI_rk.symm)
      (by rw [hL_rk]; exact Cardinal.ofNat_lt_aleph0)).symm
  have h1 := hinter_eq huP hwP hvP huw
  have h2 := hinter_eq hu'P hw'P hv'P hu'w'
  have hres := isParallel_inter_of_isWeaklyModular hWM
    (isFlat_flatHull _) (isFlat_flatHull _) hP
    ⟨u, subset_flatHull _ (by simp), huP⟩
    ⟨u', subset_flatHull _ (by simp), hu'P⟩ hparF
  rwa [h1, h2] at hres

/-- **Theorem 10.8.1.** Let `A, B, C` be three distinct parallel lines in a Desarguesian
proaffine regular liner `X` and `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`. If
`line a b ∥ line a' b'` and `line b c ∥ line b' c'`, then `line a c ∥ line a' c'`. -/
theorem parallel_desargues_sides
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    {a a' b b' c c' : X}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)
    (hab : IsParallel (line a b) (line a' b'))
    (hbc : IsParallel (line b c) (line b' c')) :
    IsParallel (line a c) (line a' c') := by
  have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have hA : IsLine A := hpar.1 A (by simp)
  have hB : IsLine B := hpar.1 B (by simp)
  have hC : IsLine C := hpar.1 C (by simp)
  have hAB_emp : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
  have hAC_emp : A ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAC
  have hBC_emp : B ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hBC
  have hab_ne : a ≠ b := fun h => Set.notMem_empty a (hAB_emp ▸ ⟨ha, h ▸ hb⟩)
  have hbc_ne : b ≠ c := fun h => Set.notMem_empty b (hBC_emp ▸ ⟨hb, h ▸ hc⟩)
  have hac_ne : a ≠ c := fun h => Set.notMem_empty a (hAC_emp ▸ ⟨ha, h ▸ hc⟩)
  have ha'b'_ne : a' ≠ b' := fun h => Set.notMem_empty a' (hAB_emp ▸ ⟨ha', h ▸ hb'⟩)
  have hb'c'_ne : b' ≠ c' := fun h => Set.notMem_empty b' (hBC_emp ▸ ⟨hb', h ▸ hc'⟩)
  have ha'c'_ne : a' ≠ c' := fun h => Set.notMem_empty a' (hAC_emp ▸ ⟨ha', h ▸ hc'⟩)
  -- Degenerate cases: b ∈ line a c or b' ∈ line a' c'
  by_cases hb_ac : b ∈ line a c
  · have hEq1 : line a b = line a c :=
      line_eq_of_mem (pair_subset_line a c (by simp)) hb_ac hab_ne
    have hEq2 : line b c = line a c :=
      line_eq_of_mem hb_ac (pair_subset_line a c (by simp)) hbc_ne
    have hpar_eq : IsParallel (line a' b') (line b' c') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨a', b', ha'b'_ne, rfl⟩ ⟨a, c, hac_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩
        (hEq1 ▸ hab).symm (hEq2 ▸ hbc)
    have hEq3 : line a' b' = line b' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b') (isFlat_line b' c')
        ⟨b', pair_subset_line a' b' (by simp), pair_subset_line b' c' (by simp)⟩).mp hpar_eq
    have hEq4 : line a' c' = line a' b' :=
      line_eq_of_mem (pair_subset_line a' b' (by simp))
        (hEq3 ▸ pair_subset_line b' c' (by simp)) ha'c'_ne
    rw [← hEq1, hEq4]; exact hab
  by_cases hb'_a'c' : b' ∈ line a' c'
  · have hEq1 : line a' b' = line a' c' :=
      line_eq_of_mem (pair_subset_line a' c' (by simp)) hb'_a'c' ha'b'_ne
    have hEq2 : line b' c' = line a' c' :=
      line_eq_of_mem hb'_a'c' (pair_subset_line a' c' (by simp)) hb'c'_ne
    have hpar_eq : IsParallel (line a b) (line b c) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨a, b, hab_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩
        (hEq1 ▸ hab) (hEq2 ▸ hbc).symm
    have hEq3 : line a b = line b c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line b c)
        ⟨b, pair_subset_line a b (by simp), pair_subset_line b c (by simp)⟩).mp hpar_eq
    have hEq4 : line a c = line a b :=
      line_eq_of_mem (pair_subset_line a b (by simp))
        (hEq3 ▸ pair_subset_line b c (by simp)) hac_ne
    rw [hEq4, ← hEq1]; exact hab
  -- Non-degenerate: abc and a'b'c' are triangles
  let P : Set X := flatHull (A ∪ C)
  have hP : IsPlane P := ⟨isFlat_flatHull _, by
    rw [rank_flatHull]
    exact AreParaconcurrent.rank_union_eq_three h3rk (Or.inl hpar) (by simp) (by simp) hAC⟩
  by_cases hBsub : B ⊆ P
  · -- Coplanar case: B ⊆ P
    by_cases hbb' : b = b'
    · subst hbb'
      have hab_eq : line a b = line a' b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b)
          ⟨b, pair_subset_line a b (by simp), pair_subset_line a' b (by simp)⟩).mp hab
      have hbc_eq : line b c = line b c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b c')
          ⟨b, pair_subset_line b c (by simp), pair_subset_line b c' (by simp)⟩).mp hbc
      have haa' : a = a' := by
        by_contra hne
        have hEq : A = line a b :=
          hA.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ha ha'
            (pair_subset_line a b (by simp)) (hab_eq ▸ pair_subset_line a' b (by simp)) hne
        exact Set.notMem_empty b (hAB_emp ▸ ⟨hEq ▸ pair_subset_line a b (by simp), hb⟩)
      have hcc' : c = c' := by
        by_contra hne
        have hEq : C = line b c :=
          hC.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ hc hc'
            (pair_subset_line b c (by simp)) (hbc_eq ▸ pair_subset_line b c' (by simp)) hne
        exact Set.notMem_empty b (hBC_emp ▸ ⟨hb, hEq ▸ pair_subset_line b c (by simp)⟩)
      subst haa' hcc'
      exact isParallel_refl _
    · -- b ≠ b', so line a b ∩ line a' b' = ∅ and line b c ∩ line b' c' = ∅
      have hab_disj : line a b ∩ line a' b' = ∅ := by
        by_contra hne
        have hEq : line a b = line a' b' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp hab
        have hEqB : B = line a b :=
          hB.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ hb hb'
            (pair_subset_line a b (by simp)) (hEq ▸ pair_subset_line a' b' (by simp)) hbb'
        exact Set.notMem_empty a (hAB_emp ▸ ⟨ha, hEqB ▸ pair_subset_line a b (by simp)⟩)
      have hbc_disj : line b c ∩ line b' c' = ∅ := by
        by_contra hne
        have hEq : line b c = line b' c' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b' c')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp hbc
        have hEqB : B = line b c :=
          hB.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ hb hb'
            (pair_subset_line b c (by simp)) (hEq ▸ pair_subset_line b' c' (by simp)) hbb'
        exact Set.notMem_empty c (hBC_emp ▸ ⟨hEqB ▸ pair_subset_line b c (by simp), hc⟩)
      have haa' : a ≠ a' := fun h =>
        Set.notMem_empty a (hab_disj ▸ ⟨pair_subset_line a b (by simp),
          by rw [h]; exact pair_subset_line a' b' (by simp)⟩)
      have hcc' : c ≠ c' := fun h =>
        Set.notMem_empty c (hbc_disj ▸ ⟨pair_subset_line b c (by simp),
          by rw [h]; exact pair_subset_line b' c' (by simp)⟩)
      have hCR : IsCompletelyRegular X :=
        isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
      obtain ⟨_, hPP, hBB⟩ := isCompletelyRegular_iff.mp hCR
      have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
        hP.2 ▸ rank_mono (Set.subset_univ P)
      have hB_ab : IsBolyaiLine (line a b) :=
        (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk3
          ⟨a, b, hab_ne, rfl⟩).mpr
          ⟨line a' b', ⟨a', b', ha'b'_ne, rfl⟩, hab_disj,
            ⟨⟨a, b, hab_ne, rfl⟩, ⟨a', b', ha'b'_ne, rfl⟩,
              ((isParallel_lines_iff h3rk ⟨a, b, hab_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩).mp hab).1⟩⟩
      have hB_bc : IsBolyaiLine (line b c) :=
        (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk3
          ⟨b, c, hbc_ne, rfl⟩).mpr
          ⟨line b' c', ⟨b', c', hb'c'_ne, rfl⟩, hbc_disj,
            ⟨⟨b, c, hbc_ne, rfl⟩, ⟨b', c', hb'c'_ne, rfl⟩,
              ((isParallel_lines_iff h3rk ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩).mp hbc).1⟩⟩
      have hab_ne_bc : line a b ≠ line b c := fun h =>
        hb_ac (by
          have hc_ab : c ∈ line a b := h ▸ pair_subset_line b c (by simp)
          have hEq : line a c = line a b :=
            line_eq_of_mem (pair_subset_line a b (by simp)) hc_ab hac_ne
          exact hEq ▸ pair_subset_line a b (by simp))
      have hconc : Concurrent (line a b) (line b c) :=
        Concurrent.of_inter_nonempty_ne ⟨a, b, hab_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩ hab_ne_bc
          ⟨b, pair_subset_line a b (by simp), pair_subset_line b c (by simp)⟩
      have hB_ac : IsBolyaiLine (line a c) :=
        hBB (line a b) (line b c) hconc hB_ab hB_bc (line a c) ⟨a, c, hac_ne, rfl⟩
          (isFlat_flatHull _ a (subset_flatHull _ (Or.inl (pair_subset_line a b (by simp))))
            c (subset_flatHull _ (Or.inr (pair_subset_line b c (by simp)))))
      have ha'_not_ac : a' ∉ line a c := fun h => by
        have hEq : A = line a c :=
          hA.eq_of_mem_two ⟨a, c, hac_ne, rfl⟩ ha ha' (pair_subset_line a c (by simp)) h haa'
        exact Set.notMem_empty c (hAC_emp ▸ ⟨hEq ▸ pair_subset_line a c (by simp), hc⟩)
      have haP : a ∈ P := subset_flatHull _ (Or.inl ha)
      have ha'P : a' ∈ P := subset_flatHull _ (Or.inl ha')
      have hbP : b ∈ P := hBsub hb
      have hb'P : b' ∈ P := hBsub hb'
      have hcP : c ∈ P := subset_flatHull _ (Or.inr hc)
      have hc'P : c' ∈ P := subset_flatHull _ (Or.inr hc')
      obtain ⟨L, hL, ha'L, hLP, hL_disj⟩ :=
        (isBolyaiLine_iff_planes ⟨a, c, hac_ne, rfl⟩).mp hB_ac P hP (hP.1 a haP c hcP) a'
          ⟨ha'P, ha'_not_ac⟩
      -- line b c meets line a c at c, so line b c meets L at a unique point
      have hbc_ne_ac : line b c ≠ line a c := fun h =>
        hb_ac (h ▸ pair_subset_line b c (by simp))
      obtain ⟨p, hp, _⟩ := proclus_postulate hProcl hP ⟨a, c, hac_ne, rfl⟩ hL ⟨b, c, hbc_ne, rfl⟩
        (hP.1 a haP c hcP) hLP (hP.1 b hbP c hcP)
        (Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm _ _ ▸ hL_disj))
        ⟨c, ⟨pair_subset_line b c (by simp), pair_subset_line a c (by simp)⟩, fun z hz => by
          by_contra hzc
          exact hbc_ne_ac (IsLine.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ ⟨a, c, hac_ne, rfl⟩
            hz.1 (pair_subset_line b c (by simp)) hz.2 (pair_subset_line a c (by simp)) hzc)⟩
      -- L meets line b c at p, so L meets line b' c' at a unique point c''
      have hL_ne_bc : L ≠ line b c := fun h =>
        Set.notMem_empty c (hL_disj ▸ ⟨h ▸ pair_subset_line b c (by simp),
          pair_subset_line a c (by simp)⟩)
      obtain ⟨c'', ⟨hc''L, hc''_b'c'⟩, _⟩ := proclus_postulate hProcl hP
        ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩ hL
        (hP.1 b hbP c hcP) (hP.1 b' hb'P c' hc'P) hLP
        (Set.disjoint_iff_inter_eq_empty.mpr hbc_disj)
        ⟨p, ⟨hp.2, hp.1⟩, fun z hz => by
          by_contra hzp
          exact hL_ne_bc (IsLine.eq_of_mem_two hL ⟨b, c, hbc_ne, rfl⟩ hz.1 hp.2 hz.2 hp.1 hzp)⟩
      have hc''a' : c'' ≠ a' := fun h => hb'_a'c' (by
        have ha'_b'c' : a' ∈ line b' c' := h ▸ hc''_b'c'
        have hEq : line a' c' = line b' c' :=
          line_eq_of_mem ha'_b'c' (pair_subset_line b' c' (by simp)) ha'c'_ne
        exact hEq ▸ pair_subset_line b' c' (by simp))
      have hL_eq : L = line a' c'' := (hL.line_eq ha'L hc''L hc''a'.symm).symm
      have hL_par : IsParallel (line a c) (line a' c'') :=
        (isParallel_lines_iff h3rk ⟨a, c, hac_ne, rfl⟩ ⟨a', c'', hc''a'.symm, rfl⟩).mpr
          ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 a haP c hcP) (hL_eq ▸ hLP)),
            Or.inr (Set.inter_comm _ _ ▸ hL_eq ▸ hL_disj)⟩
      have hc''b' : c'' ≠ b' := fun h => by
        have hpar_ac_ab : IsParallel (line a c) (line a b) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨a, c, hac_ne, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩ ⟨a, b, hab_ne, rfl⟩
            (h ▸ hL_par) hab.symm
        have hEq : line a c = line a b :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a b)
            ⟨a, pair_subset_line a c (by simp), pair_subset_line a b (by simp)⟩).mp hpar_ac_ab
        exact hb_ac (hEq ▸ pair_subset_line a b (by simp))
      have hb'c''_eq : line b' c'' = line b' c' :=
        line_eq_of_mem (pair_subset_line b' c' (by simp)) hc''_b'c' hc''b'.symm
      -- Show c'' ∉ {a, b, c} and apply Corollary 10.7.5 to abc and a'b'c''
      have hT1 : IsTriangle a b c := by
        have hpl := isPlane_flatHull_insert ⟨a, c, hac_ne, rfl⟩ hb_ac
        rw [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
        have hset : ({b, a, c} : Set X) = {a, b, c} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({a, b, c} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
      have hT2 : IsTriangle a' b' c'' := by
        have hb'_not : b' ∉ line a' c'' := fun h => hb'_a'c' (by
          have hEq : line a' c'' = line b' c' :=
            IsLine.eq_of_mem_two ⟨a', c'', hc''a'.symm, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩
              h (pair_subset_line a' c'' (by simp)) (pair_subset_line b' c' (by simp))
              hc''_b'c' hc''b'.symm
          have ha'_b'c' : a' ∈ line b' c' := hEq ▸ pair_subset_line a' c'' (by simp)
          have hEq2 : line a' c' = line b' c' :=
            line_eq_of_mem ha'_b'c' (pair_subset_line b' c' (by simp)) ha'c'_ne
          exact hEq2 ▸ pair_subset_line b' c' (by simp))
        have hpl := isPlane_flatHull_insert ⟨a', c'', hc''a'.symm, rfl⟩ hb'_not
        rw [← flatHull_pair a' c'', flatHull_insert_flatHull] at hpl
        have hset : ({b', a', c''} : Set X) = {a', b', c''} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({a', b', c''} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
      have hdj : DisjointTriangles a b c a' b' c'' := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro t ⟨ht1, ht2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
        rcases ht1 with rfl | rfl | rfl
        · rcases ht2 with rfl | rfl | rfl
          · exact haa' rfl
          · exact Set.notMem_empty t (hAB_emp ▸ ⟨ha, hb'⟩)
          · exact Set.notMem_empty t (hL_disj ▸ ⟨hc''L, pair_subset_line t c (by simp)⟩)
        · rcases ht2 with rfl | rfl | rfl
          · exact Set.notMem_empty t (hAB_emp ▸ ⟨ha', hb⟩)
          · exact hbb' rfl
          · exact Set.notMem_empty t (hbc_disj ▸ ⟨pair_subset_line t c (by simp), hc''_b'c'⟩)
        · rcases ht2 with rfl | rfl | rfl
          · exact Set.notMem_empty t (hAC_emp ▸ ⟨ha', hc⟩)
          · exact Set.notMem_empty t (hBC_emp ▸ ⟨hb', hc⟩)
          · exact Set.notMem_empty t (hL_disj ▸ ⟨hc''L, pair_subset_line a t (by simp)⟩)
      have hcc'' : c ≠ c'' := fun h =>
        Set.notMem_empty c (hL_disj ▸ ⟨h ▸ hc''L, pair_subset_line a c (by simp)⟩)
      have hA_eq : line a a' = A := hA.line_eq ha ha' haa'
      have hB_eq : line b b' = B := hB.line_eq hb hb' hbb'
      have hAC'' : line a a' ≠ line c c'' := fun h =>
        Set.notMem_empty c (hAC_emp ▸ ⟨hA_eq ▸ h ▸ pair_subset_line c c'' (by simp), hc⟩)
      have hBC'' : line b b' ≠ line c c'' := fun h =>
        Set.notMem_empty c (hBC_emp ▸ ⟨hB_eq ▸ h ▸ pair_subset_line c c'' (by simp), hc⟩)
      have hpara := areParaperspective_of_parallel_sides_of_isDesarguesian hDes hPA hReg
        hT1 hT2 hdj (by rw [hA_eq, hB_eq]; exact hAB) hAC'' hBC'' hab
        (hb'c''_eq.symm ▸ hbc) hL_par
      rw [areParaperspective_iff_of_disjoint hT1 hT2 hdj] at hpara
      have hcc''_par_A : IsParallel (line c c'') A := by
        rcases hpara.2.2.2 with hpar' | hconc'
        · exact hA_eq ▸ hpar'.2 (line c c'') (by simp) (line a a') (by simp)
        · exfalso
          obtain ⟨o, ho, _⟩ := hconc'.2
          exact Set.notMem_empty o (hAB_emp ▸
            ⟨hA_eq ▸ ho (line a a') (by simp), hB_eq ▸ ho (line b b') (by simp)⟩)
      have hcc''_eq_C : line c c'' = C := by
        have hpar_C : IsParallel (line c c'') C :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨c, c'', hcc'', rfl⟩ hA hC hcc''_par_A (hpar.2 A (by simp) C (by simp))
        exact (isParallel_iff_eq_of_inter_nonempty (isFlat_line c c'') (isFlat_of_isLine hC)
          ⟨c, pair_subset_line c c'' (by simp), hc⟩).mp hpar_C
      have hc''C : c'' ∈ C := hcc''_eq_C ▸ pair_subset_line c c'' (by simp)
      have hc''_eq_c' : c'' = c' := by
        by_contra hne
        have hEq : C = line b' c' :=
          hC.eq_of_mem_two ⟨b', c', hb'c'_ne, rfl⟩ hc''C hc' hc''_b'c'
            (pair_subset_line b' c' (by simp)) hne
        exact Set.notMem_empty b' (hBC_emp ▸ ⟨hb', hEq ▸ pair_subset_line b' c' (by simp)⟩)
      exact hc''_eq_c' ▸ hL_par
  · -- Non-coplanar case: ¬ B ⊆ P, so b, b' ∉ P
    have hB_not_P : ∀ u ∈ B, u ∉ P := fun u huB huP => by
      have h1 : B ⊆ flatHull (insert u A) := (hpar.2 B (by simp) A (by simp)).1 u huB
      have h2 : flatHull (insert u A) ⊆ P := flatHull_minimal (isFlat_flatHull _)
        (Set.insert_subset huP (Set.subset_union_left.trans (subset_flatHull _)))
      exact hBsub (h1.trans h2)
    exact isParallel_line_of_parallel_sides' hPA hReg (isFlat_flatHull (A ∪ C))
      (subset_flatHull _ (Or.inl ha)) (subset_flatHull _ (Or.inr hc)) (hB_not_P b hb) hac_ne
      (subset_flatHull _ (Or.inl ha')) (subset_flatHull _ (Or.inr hc')) (hB_not_P b' hb') ha'c'_ne
      hab hbc

/-- **Theorem 10.8.2.** Let `A, B, C` be three distinct parallel lines in a Desarguesian
proaffine regular liner `X` and `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`. If
`line a c ∥ line a' c'` and `line a b ∩ line a' b' = {x}`, then there exists a unique point
`y : X` such that `line b c ∩ line b' c' = {y}` and `IsSubparallel (line x y) (line a c)`. -/
theorem parallel_desargues_axis
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    {a a' b b' c c' x : X}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)
    (hac : IsParallel (line a c) (line a' c'))
    (hab : line a b ∩ line a' b' = {x}) :
    ∃! y : X, line b c ∩ line b' c' = {y} ∧ IsSubparallel (line x y) (line a c) := by
  have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have hA : IsLine A := hpar.1 A (by simp)
  have hB : IsLine B := hpar.1 B (by simp)
  have hC : IsLine C := hpar.1 C (by simp)
  have hAB_emp : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
  have hAC_emp : A ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAC
  have hBC_emp : B ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hBC
  have hab_ne : a ≠ b := fun h => Set.notMem_empty a (hAB_emp ▸ ⟨ha, h ▸ hb⟩)
  have hbc_ne : b ≠ c := fun h => Set.notMem_empty b (hBC_emp ▸ ⟨hb, h ▸ hc⟩)
  have hac_ne : a ≠ c := fun h => Set.notMem_empty a (hAC_emp ▸ ⟨ha, h ▸ hc⟩)
  have ha'b'_ne : a' ≠ b' := fun h => Set.notMem_empty a' (hAB_emp ▸ ⟨ha', h ▸ hb'⟩)
  have hb'c'_ne : b' ≠ c' := fun h => Set.notMem_empty b' (hBC_emp ▸ ⟨hb', h ▸ hc'⟩)
  have ha'c'_ne : a' ≠ c' := fun h => Set.notMem_empty a' (hAC_emp ▸ ⟨ha', h ▸ hc'⟩)
  have hx_m : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  have hab_ne_line : line a b ≠ line a' b' := fun h => by
    have h1 : a = x := Set.mem_singleton_iff.mp
      (hab ▸ ⟨pair_subset_line a b (by simp), h ▸ pair_subset_line a b (by simp)⟩)
    have h2 : b = x := Set.mem_singleton_iff.mp
      (hab ▸ ⟨pair_subset_line a b (by simp), h ▸ pair_subset_line a b (by simp)⟩)
    exact hab_ne (h1.trans h2.symm)
  -- Step 1: line b c ∩ line b' c' = {y}
  have hbc_ne_emp : (line b c ∩ line b' c').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hbc_cop : rank (line b c ∪ line b' c') ≤ 3 := by
      have hle : rank (B ∪ C) = 3 :=
        AreParaconcurrent.rank_union_eq_three h3rk (Or.inl hpar) (by simp) (by simp) hBC
      have hsub : line b c ∪ line b' c' ⊆ flatHull (B ∪ C) := Set.union_subset
        (isFlat_flatHull _ b (subset_flatHull _ (Or.inl hb)) c (subset_flatHull _ (Or.inr hc)))
        (isFlat_flatHull _ b' (subset_flatHull _ (Or.inl hb')) c' (subset_flatHull _ (Or.inr hc')))
      exact (rank_mono hsub).trans ((rank_flatHull _).trans_le hle.le)
    have hbc_par : IsParallel (line b c) (line b' c') :=
      (isParallel_lines_iff h3rk ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩).mpr
        ⟨hbc_cop, Or.inr hemp⟩
    have hpar_ACB : AreParallel ({A, C, B} : Set (Set X)) := by
      have hset : ({A, C, B} : Set (Set X)) = {A, B, C} := by ext L; simp; tauto
      rwa [hset]
    have hab_par := parallel_desargues_sides hDes hPA hReg hpar_ACB hAC hAB hBC.symm
      ha ha' hc hc' hb hb' hac (by rw [line_comm c b, line_comm c' b']; exact hbc_par)
    exact hab_ne_line ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b')
      ⟨x, hx_m⟩).mp hab_par)
  obtain ⟨y, hy_bc, hy_b'c'⟩ := hbc_ne_emp
  have hbc_ne_line : line b c ≠ line b' c' := fun h => by
    have hbb' : b = b' := by
      by_contra hne
      have hEq : B = line b c :=
        hB.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ hb hb'
          (pair_subset_line b c (by simp)) (h ▸ pair_subset_line b' c' (by simp)) hne
      exact Set.notMem_empty c (hBC_emp ▸ ⟨hEq ▸ pair_subset_line b c (by simp), hc⟩)
    have hcc' : c = c' := by
      by_contra hne
      have hEq : C = line b c :=
        hC.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ hc hc'
          (pair_subset_line b c (by simp)) (h ▸ pair_subset_line b' c' (by simp)) hne
      exact Set.notMem_empty b (hBC_emp ▸ ⟨hb, hEq ▸ pair_subset_line b c (by simp)⟩)
    subst hbb' hcc'
    have hac_eq : line a c = line a' c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a' c)
        ⟨c, pair_subset_line a c (by simp), pair_subset_line a' c (by simp)⟩).mp hac
    have haa' : a = a' := by
      by_contra hne
      have hEq : A = line a c :=
        hA.eq_of_mem_two ⟨a, c, hac_ne, rfl⟩ ha ha'
          (pair_subset_line a c (by simp)) (hac_eq ▸ pair_subset_line a' c (by simp)) hne
      exact Set.notMem_empty c (hAC_emp ▸ ⟨hEq ▸ pair_subset_line a c (by simp), hc⟩)
    subst haa'
    exact hab_ne_line rfl
  have hy_eq : line b c ∩ line b' c' = {y} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hy_bc, hy_b'c'⟩, fun z hz => by
      by_contra hzy
      exact hbc_ne_line (IsLine.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ ⟨b', c', hb'c'_ne, rfl⟩
        hz.1 hy_bc hz.2 hy_b'c' hzy)⟩
  refine ⟨y, ⟨hy_eq, ?_⟩, fun y' hy' => Set.singleton_eq_singleton_iff.mp (hy'.1.symm.trans hy_eq)⟩
  -- Step 2: IsSubparallel (line x y) (line a c)
  by_cases hxy : x = y
  · rw [hxy, line_self]
    intro z hz; simp only [Set.mem_singleton_iff] at hz; subst hz
    exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
  have hbb' : b ≠ b' := fun h => by
    subst h
    have hxb : x = b := (Set.mem_singleton_iff.mp
      (hab ▸ ⟨pair_subset_line a b (by simp), pair_subset_line a' b (by simp)⟩)).symm
    have hyb : y = b := (Set.mem_singleton_iff.mp
      (hy_eq ▸ ⟨pair_subset_line b c (by simp), pair_subset_line b c' (by simp)⟩)).symm
    exact hxy (hxb.trans hyb.symm)
  let P : Set X := flatHull (A ∪ C)
  have hP : IsPlane P := ⟨isFlat_flatHull _, by
    rw [rank_flatHull]
    exact AreParaconcurrent.rank_union_eq_three h3rk (Or.inl hpar) (by simp) (by simp) hAC⟩
  by_cases hac_inter : (line a c ∩ line a' c').Nonempty
  · have hac_eq : line a c = line a' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a' c') hac_inter).mp hac
    have haa' : a = a' := by
      by_contra hne
      have hEq : A = line a c :=
        hA.eq_of_mem_two ⟨a, c, hac_ne, rfl⟩ ha ha'
          (pair_subset_line a c (by simp)) (hac_eq ▸ pair_subset_line a' c' (by simp)) hne
      exact Set.notMem_empty c (hAC_emp ▸ ⟨hEq ▸ pair_subset_line a c (by simp), hc⟩)
    have hcc' : c = c' := by
      by_contra hne
      have hEq : C = line a c :=
        hC.eq_of_mem_two ⟨a, c, hac_ne, rfl⟩ hc hc'
          (pair_subset_line a c (by simp)) (hac_eq ▸ pair_subset_line a' c' (by simp)) hne
      exact Set.notMem_empty a (hAC_emp ▸ ⟨ha, hEq ▸ pair_subset_line a c (by simp)⟩)
    subst haa' hcc'
    have hxa : x = a := (Set.mem_singleton_iff.mp
      (hab ▸ ⟨pair_subset_line a b (by simp), pair_subset_line a b' (by simp)⟩)).symm
    have hyc : y = c := (Set.mem_singleton_iff.mp
      (hy_eq ▸ ⟨pair_subset_line b c (by simp), pair_subset_line b' c (by simp)⟩)).symm
    rw [hxa, hyc]; exact (isParallel_refl _).1
  rw [Set.not_nonempty_iff_eq_empty] at hac_inter
  by_cases hBsub : B ⊆ P
  · -- Coplanar case: B ⊆ P
    by_cases hb_ac : b ∈ line a c
    · have hx_ac : x ∈ line a c :=
        (line_eq_of_mem (pair_subset_line a c (by simp)) hb_ac hab_ne) ▸ hx_m.1
      have hy_ac : y ∈ line a c :=
        (line_eq_of_mem hb_ac (pair_subset_line a c (by simp)) hbc_ne) ▸ hy_bc
      rw [line_eq_of_mem hx_ac hy_ac hxy]; exact (isParallel_refl _).1
    by_cases hb'_a'c' : b' ∈ line a' c'
    · have hx_a'c' : x ∈ line a' c' :=
        (line_eq_of_mem (pair_subset_line a' c' (by simp)) hb'_a'c' ha'b'_ne) ▸ hx_m.2
      have hy_a'c' : y ∈ line a' c' :=
        (line_eq_of_mem hb'_a'c' (pair_subset_line a' c' (by simp)) hb'c'_ne) ▸ hy_b'c'
      rw [line_eq_of_mem hx_a'c' hy_a'c' hxy]; exact hac.2
    -- Main coplanar case: abc and a'b'c' are disjoint triangles in P
    have haa' : a ≠ a' := fun h =>
      Set.notMem_empty a (hac_inter ▸ ⟨pair_subset_line a c (by simp),
        by rw [h]; exact pair_subset_line a' c' (by simp)⟩)
    have hcc' : c ≠ c' := fun h =>
      Set.notMem_empty c (hac_inter ▸ ⟨pair_subset_line a c (by simp),
        by rw [h]; exact pair_subset_line a' c' (by simp)⟩)
    have haP : a ∈ P := subset_flatHull _ (Or.inl ha)
    have ha'P : a' ∈ P := subset_flatHull _ (Or.inl ha')
    have hbP : b ∈ P := hBsub hb
    have hb'P : b' ∈ P := hBsub hb'
    have hcP : c ∈ P := subset_flatHull _ (Or.inr hc)
    have hc'P : c' ∈ P := subset_flatHull _ (Or.inr hc')
    have hxP : x ∈ P := hP.1 a haP b hbP hx_m.1
    have hx_not_ac : x ∉ line a c := fun hx_ac => by
      have hxa : x ≠ a := fun h => by
        have ha_a'b' : a ∈ line a' b' := h ▸ hx_m.2
        have hEq : A = line a' b' :=
          hA.eq_of_mem_two ⟨a', b', ha'b'_ne, rfl⟩ ha ha' ha_a'b'
            (pair_subset_line a' b' (by simp)) haa'
        exact Set.notMem_empty b' (hAB_emp ▸ ⟨hEq ▸ pair_subset_line a' b' (by simp), hb'⟩)
      have hEq : line a b = line a c :=
        IsLine.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ⟨a, c, hac_ne, rfl⟩
          (pair_subset_line a b (by simp)) hx_m.1 (pair_subset_line a c (by simp)) hx_ac hxa.symm
      exact hb_ac (hEq ▸ pair_subset_line a b (by simp))
    have hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
    obtain ⟨_, hPP, _⟩ := isCompletelyRegular_iff.mp hCR
    obtain ⟨Lx, hLx, _⟩ := hPP P (line a c) (line a' c') hP
      ⟨a, c, hac_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩ (hP.1 a haP c hcP) (hP.1 a' ha'P c' hc'P)
      (Set.disjoint_iff_inter_eq_empty.mpr hac_inter) x ⟨hxP, hx_not_ac⟩
    have hLx_disj_ac : Lx ∩ line a c = ∅ := parallelLines.inter_eq_empty hLx
    have hLx_sub_P : Lx ⊆ P := fun z hz => (hLx.2.2 hz).1
    have hLx_par_ac : IsParallel Lx (line a c) :=
      (isParallel_lines_iff h3rk hLx.1 ⟨a, c, hac_ne, rfl⟩).mpr
        ⟨hP.2 ▸ rank_mono (Set.union_subset hLx_sub_P (hP.1 a haP c hcP)), Or.inr hLx_disj_ac⟩
    have hbc_ne_ac : line b c ≠ line a c := fun h => hb_ac (h ▸ pair_subset_line b c (by simp))
    obtain ⟨y', ⟨hy'_bc, hy'_Lx⟩, _⟩ := proclus_postulate hProcl hP
      ⟨a, c, hac_ne, rfl⟩ hLx.1 ⟨b, c, hbc_ne, rfl⟩
      (hP.1 a haP c hcP) hLx_sub_P (hP.1 b hbP c hcP)
      (Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm _ _ ▸ hLx_disj_ac))
      ⟨c, ⟨pair_subset_line b c (by simp), pair_subset_line a c (by simp)⟩, fun z hz => by
        by_contra hzc
        exact hbc_ne_ac (IsLine.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ ⟨a, c, hac_ne, rfl⟩
          hz.1 (pair_subset_line b c (by simp)) hz.2 (pair_subset_line a c (by simp)) hzc)⟩
    have hy'x : y' ≠ x := fun h => by
      have hx_bc : x ∈ line b c := h ▸ hy'_bc
      have hxb : x = b := by
        by_contra hne
        have hEq : line a b = line b c :=
          IsLine.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩
            hx_m.1 (pair_subset_line a b (by simp)) hx_bc (pair_subset_line b c (by simp)) hne
        exact hb_ac (by
          have hc_ab : c ∈ line a b := hEq ▸ pair_subset_line b c (by simp)
          exact (line_eq_of_mem (pair_subset_line a b (by simp)) hc_ab hac_ne) ▸
            pair_subset_line a b (by simp))
      have hEq : B = line a' b' :=
        hB.eq_of_mem_two ⟨a', b', ha'b'_ne, rfl⟩ hb hb' (hxb ▸ hx_m.2)
          (pair_subset_line a' b' (by simp)) hbb'
      exact Set.notMem_empty a' (hAB_emp ▸ ⟨ha', hEq ▸ pair_subset_line a' b' (by simp)⟩)
    have hLx_eq : Lx = line x y' := (hLx.1.line_eq hLx.2.1 hy'_Lx hy'x.symm).symm
    have hxy'_par_ac : IsParallel (line x y') (line a c) := hLx_eq ▸ hLx_par_ac
    have hxy'_par_a'c' : IsParallel (line x y') (line a' c') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨x, y', hy'x.symm, rfl⟩ ⟨a, c, hac_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩ hxy'_par_ac hac
    have hy'_not_B : y' ∉ B := fun hy'B => by
      have hy'b : y' = b := by
        by_contra hne
        have hEq : B = line b c :=
          hB.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ hy'B hb hy'_bc (pair_subset_line b c (by simp)) hne
        exact Set.notMem_empty c (hBC_emp ▸ ⟨hEq ▸ pair_subset_line b c (by simp), hc⟩)
      have hEq : line x y' = line a b :=
        IsLine.eq_of_mem_two ⟨x, y', hy'x.symm, rfl⟩ ⟨a, b, hab_ne, rfl⟩
          (pair_subset_line x y' (by simp)) (pair_subset_line x y' (by simp))
          hx_m.1 (by rw [hy'b]; exact pair_subset_line a b (by simp)) hy'x.symm
      have hEq2 : line x y' = line a c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y') (isFlat_line a c)
          ⟨a, hEq ▸ pair_subset_line a b (by simp), pair_subset_line a c (by simp)⟩).mp hxy'_par_ac
      exact hb_ac (hEq2 ▸ hy'b ▸ pair_subset_line x y' (by simp))
    have hb'_not_xy' : b' ∉ line x y' := fun hb'_xy' => by
      have hxb' : x ≠ b' := fun h => by
        have hb'_ab : b' ∈ line a b := h ▸ hx_m.1
        have hEq : B = line a b :=
          hB.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ hb hb' (pair_subset_line a b (by simp)) hb'_ab hbb'
        exact Set.notMem_empty a (hAB_emp ▸ ⟨ha, hEq ▸ pair_subset_line a b (by simp)⟩)
      have hEq : line x y' = line a' b' :=
        IsLine.eq_of_mem_two ⟨x, y', hy'x.symm, rfl⟩ ⟨a', b', ha'b'_ne, rfl⟩
          (pair_subset_line x y' (by simp)) hb'_xy' hx_m.2 (pair_subset_line a' b' (by simp)) hxb'
      have hEq2 : line x y' = line a' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y') (isFlat_line a' c')
          ⟨a', hEq ▸ pair_subset_line a' b' (by simp), pair_subset_line a' c' (by simp)⟩).mp
          hxy'_par_a'c'
      exact hb'_a'c' (hEq2 ▸ hb'_xy')
    have hy'b' : y' ≠ b' := fun h => hy'_not_B (h ▸ hb')
    have hxy'_disj_a'c' : line x y' ∩ line a' c' = ∅ := by
      by_contra hne
      have hEq : line x y' = line a' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y') (isFlat_line a' c')
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hxy'_par_a'c'
      have hx_a'c' : x ∈ line a' c' := hEq ▸ pair_subset_line x y' (by simp)
      have hxa' : x ≠ a' := fun h => by
        have ha'_ab : a' ∈ line a b := h ▸ hx_m.1
        have hEq2 : A = line a b :=
          hA.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ha ha'
            (pair_subset_line a b (by simp)) ha'_ab haa'
        exact Set.notMem_empty b (hAB_emp ▸ ⟨hEq2 ▸ pair_subset_line a b (by simp), hb⟩)
      have hEq2 : line a' b' = line a' c' :=
        IsLine.eq_of_mem_two ⟨a', b', ha'b'_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩
          (pair_subset_line a' b' (by simp)) hx_m.2
          (pair_subset_line a' c' (by simp)) hx_a'c' hxa'.symm
      exact hb'_a'c' (hEq2 ▸ pair_subset_line a' b' (by simp))
    have hy'P : y' ∈ P := hLx_sub_P hy'_Lx
    obtain ⟨c'', ⟨hc''_y'b', hc''_a'c'⟩, _⟩ := proclus_postulate hProcl hP
      ⟨x, y', hy'x.symm, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩ ⟨y', b', hy'b', rfl⟩
      (hLx_eq ▸ hLx_sub_P) (hP.1 a' ha'P c' hc'P) (hP.1 y' hy'P b' hb'P)
      (Set.disjoint_iff_inter_eq_empty.mpr hxy'_disj_a'c')
      ⟨y', ⟨pair_subset_line y' b' (by simp), pair_subset_line x y' (by simp)⟩, fun z hz => by
        by_contra hzy'
        have hEq : line y' b' = line x y' :=
          IsLine.eq_of_mem_two ⟨y', b', hy'b', rfl⟩ ⟨x, y', hy'x.symm, rfl⟩
            hz.1 (pair_subset_line y' b' (by simp)) hz.2 (pair_subset_line x y' (by simp)) hzy'
        exact hb'_not_xy' (hEq ▸ pair_subset_line y' b' (by simp))⟩
    have hc''_ne_a : c'' ≠ a := fun h =>
      Set.notMem_empty a (hac_inter ▸ ⟨pair_subset_line a c (by simp), h ▸ hc''_a'c'⟩)
    have hc''_ne_c : c'' ≠ c := fun h =>
      Set.notMem_empty c (hac_inter ▸ ⟨pair_subset_line a c (by simp), h ▸ hc''_a'c'⟩)
    have hc''_ne_b' : c'' ≠ b' := fun h => hb'_a'c' (h ▸ hc''_a'c')
    have hc''_ne_b : c'' ≠ b := fun h => by
      have hEq : B = line y' b' :=
        hB.eq_of_mem_two ⟨y', b', hy'b', rfl⟩ hb hb' (h ▸ hc''_y'b')
          (pair_subset_line y' b' (by simp)) hbb'
      exact hy'_not_B (hEq ▸ pair_subset_line y' b' (by simp))
    have hc''_ne_a' : c'' ≠ a' := fun h => by
      have hEq : line a' b' = line y' b' :=
        IsLine.eq_of_mem_two ⟨a', b', ha'b'_ne, rfl⟩ ⟨y', b', hy'b', rfl⟩
          (pair_subset_line a' b' (by simp)) (pair_subset_line a' b' (by simp))
          (h ▸ hc''_y'b') (pair_subset_line y' b' (by simp)) ha'b'_ne
      have hx_y'b' : x ∈ line y' b' := hEq ▸ hx_m.2
      have hEq2 : line x y' = line y' b' :=
        IsLine.eq_of_mem_two ⟨x, y', hy'x.symm, rfl⟩ ⟨y', b', hy'b', rfl⟩
          (pair_subset_line x y' (by simp)) (pair_subset_line x y' (by simp))
          hx_y'b' (pair_subset_line y' b' (by simp)) hy'x.symm
      exact hb'_not_xy' (hEq2 ▸ pair_subset_line y' b' (by simp))
    have hT1 : IsTriangle a b c := by
      have hpl := isPlane_flatHull_insert ⟨a, c, hac_ne, rfl⟩ hb_ac
      rw [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
      have hset : ({b, a, c} : Set X) = {a, b, c} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      change rank ({a, b, c} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
    have ha'c''_eq : line a' c'' = line a' c' :=
      line_eq_of_mem (pair_subset_line a' c' (by simp)) hc''_a'c' hc''_ne_a'.symm
    have hT2 : IsTriangle a' b' c'' := by
      have hpl :=
        isPlane_flatHull_insert ⟨a', c'', hc''_ne_a'.symm, rfl⟩ (ha'c''_eq.symm ▸ hb'_a'c')
      rw [← flatHull_pair a' c'', flatHull_insert_flatHull] at hpl
      have hset : ({b', a', c''} : Set X) = {a', b', c''} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      change rank ({a', b', c''} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
    have hdj : DisjointTriangles a b c a' b' c'' := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ⟨ht1, ht2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
      rcases ht1 with rfl | rfl | rfl
      · rcases ht2 with rfl | rfl | rfl
        · exact haa' rfl
        · exact Set.notMem_empty t (hAB_emp ▸ ⟨ha, hb'⟩)
        · exact hc''_ne_a rfl
      · rcases ht2 with rfl | rfl | rfl
        · exact Set.notMem_empty t (hAB_emp ▸ ⟨ha', hb⟩)
        · exact hbb' rfl
        · exact hc''_ne_b rfl
      · rcases ht2 with rfl | rfl | rfl
        · exact Set.notMem_empty t (hAC_emp ▸ ⟨ha', hc⟩)
        · exact Set.notMem_empty t (hBC_emp ▸ ⟨hb', hc⟩)
        · exact hc''_ne_c rfl
    have hA_eq : line a a' = A := hA.line_eq ha ha' haa'
    have hB_eq : line b b' = B := hB.line_eq hb hb' hbb'
    have hAC'' : line a a' ≠ line c c'' := fun h =>
      Set.notMem_empty c (hAC_emp ▸ ⟨hA_eq ▸ h ▸ pair_subset_line c c'' (by simp), hc⟩)
    have hb'c''_eq : line b' c'' = line y' b' :=
      line_eq_of_mem (pair_subset_line y' b' (by simp)) hc''_y'b' hc''_ne_b'.symm
    have hbc_b'c'' : line b c ∩ line b' c'' = {y'} :=
      Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨hy'_bc, hb'c''_eq.symm ▸ pair_subset_line y' b' (by simp)⟩, fun z hz => by
          by_contra hzy'
          have hEq : line b c = line y' b' :=
            IsLine.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ ⟨y', b', hy'b', rfl⟩
              hz.1 hy'_bc (hb'c''_eq ▸ hz.2) (pair_subset_line y' b' (by simp)) hzy'
          have hb'_bc : b' ∈ line b c := hEq ▸ pair_subset_line y' b' (by simp)
          have hEq2 : B = line b c :=
            hB.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ hb hb' (pair_subset_line b c (by simp)) hb'_bc hbb'
          exact Set.notMem_empty c (hBC_emp ▸ ⟨hEq2 ▸ pair_subset_line b c (by simp), hc⟩)⟩
    have hpara := areParaperspective_of_parallel_axis hDes hPA hReg hT1 hT2 hdj hAC''
      (ha'c''_eq.symm ▸ hac) hab hbc_b'c'' hxy'_par_ac
    rw [areParaperspective_iff_of_disjoint hT1 hT2 hdj] at hpara
    have hcc''_par_A : IsParallel (line c c'') A := by
      rcases hpara.2.2.2 with hpar' | hconc'
      · exact hA_eq ▸ hpar'.2 (line c c'') (by simp) (line a a') (by simp)
      · exfalso
        obtain ⟨o, ho, _⟩ := hconc'.2
        exact Set.notMem_empty o (hAB_emp ▸
          ⟨hA_eq ▸ ho (line a a') (by simp), hB_eq ▸ ho (line b b') (by simp)⟩)
    have hcc''_eq_C : line c c'' = C := by
      have hpar_C : IsParallel (line c c'') C :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨c, c'', hc''_ne_c.symm, rfl⟩ hA hC hcc''_par_A (hpar.2 A (by simp) C (by simp))
      exact (isParallel_iff_eq_of_inter_nonempty (isFlat_line c c'') (isFlat_of_isLine hC)
        ⟨c, pair_subset_line c c'' (by simp), hc⟩).mp hpar_C
    have hc''C : c'' ∈ C := hcc''_eq_C ▸ pair_subset_line c c'' (by simp)
    have hc''_eq_c' : c'' = c' := by
      by_contra hne
      have hEq : C = line a' c' :=
        hC.eq_of_mem_two ⟨a', c', ha'c'_ne, rfl⟩ hc''C hc' hc''_a'c'
          (pair_subset_line a' c' (by simp)) hne
      exact Set.notMem_empty a' (hAC_emp ▸ ⟨ha', hEq ▸ pair_subset_line a' c' (by simp)⟩)
    have hy'_eq_y : y' = y := Set.singleton_eq_singleton_iff.mp
      ((hc''_eq_c' ▸ hbc_b'c'').symm.trans hy_eq)
    exact (hy'_eq_y ▸ hxy'_par_ac).1
  · -- Non-coplanar case: ¬ B ⊆ P, so b, b' ∉ P
    have hB_not_P : ∀ u ∈ B, u ∉ P := fun u huB huP => by
      have h1 : B ⊆ flatHull (insert u A) := (hpar.2 B (by simp) A (by simp)).1 u huB
      have h2 : flatHull (insert u A) ⊆ P := flatHull_minimal (isFlat_flatHull _)
        (Set.insert_subset huP (Set.subset_union_left.trans (subset_flatHull _)))
      exact hBsub (h1.trans h2)
    have hbP : b ∉ P := hB_not_P b hb
    have hb'P : b' ∉ P := hB_not_P b' hb'
    have hinter_P : ∀ {u v w : X}, u ∈ P → w ∈ P → v ∉ P → u ≠ w →
        flatHull ({u, v, w} : Set X) ∩ P = line u w := by
      intro u v w huP hwP hvP huw
      have hLine : IsLine (line u w) := ⟨u, w, huw, rfl⟩
      have hv_not : v ∉ line u w := fun hv => hvP (hP.1 u huP w hwP hv)
      have hPl : IsPlane (flatHull (insert v (line u w))) := isPlane_flatHull_insert hLine hv_not
      have hF_eq : flatHull (insert v (line u w)) = flatHull ({u, v, w} : Set X) := by
        rw [← flatHull_pair u w, flatHull_insert_flatHull]
        congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hF_rk : rank (flatHull ({u, v, w} : Set X)) = 3 := hF_eq ▸ hPl.2
      let I : Set X := flatHull ({u, v, w} : Set X) ∩ P
      have hI_flat : IsFlat I := fun r hr s hs t ht =>
        ⟨isFlat_flatHull _ r hr.1 s hs.1 ht, hP.1 r hr.2 s hs.2 ht⟩
      have hLI : line u w ⊆ I := fun t ht =>
        ⟨isFlat_flatHull _ u (subset_flatHull _ (by simp)) w (subset_flatHull _ (by simp)) ht,
          hP.1 u huP w hwP ht⟩
      have hI_ne : I ≠ flatHull ({u, v, w} : Set X) := fun h =>
        hvP ((h.symm ▸ subset_flatHull _ (by simp : v ∈ ({u, v, w} : Set X)) : v ∈ I).2)
      have hI_lt : rank I < (3 : Cardinal.{u}) :=
        lt_of_le_of_ne (hF_rk ▸ rank_mono Set.inter_subset_left) fun h =>
          hI_ne (hRank I _ hI_flat (isFlat_flatHull _) Set.inter_subset_left
            (h.trans hF_rk.symm) (by rw [h]; exact Cardinal.ofNat_lt_aleph0))
      have hL_rk : rank (line u w) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLine).2
      have hI_rk : rank I = 2 := by
        have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank I := by
          rw [Nat.cast_ofNat, ← hL_rk]; exact rank_mono hLI
        have h2 : rank I < ((2 + 1 : ℕ) : Cardinal.{u}) := by
          simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hI_lt
        simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
      exact (hRank (line u w) I (isFlat_line u w) hI_flat hLI (hL_rk.trans hI_rk.symm)
        (by rw [hL_rk]; exact Cardinal.ofNat_lt_aleph0)).symm
    have h2 :=
      hinter_P (subset_flatHull _ (Or.inl ha')) (subset_flatHull _ (Or.inr hc')) hb'P ha'c'_ne
    have hP1 : IsPlane (flatHull ({a, b, c} : Set X)) := by
      have hb_not : b ∉ line a c := fun h =>
        hbP (hP.1 a (subset_flatHull _ (Or.inl ha)) c (subset_flatHull _ (Or.inr hc)) h)
      have hpl := isPlane_flatHull_insert ⟨a, c, hac_ne, rfl⟩ hb_not
      rw [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
      have hset : ({b, a, c} : Set X) = {a, b, c} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at hpl
    have hP2 : IsPlane (flatHull ({a', b', c'} : Set X)) := by
      have hb'_not : b' ∉ line a' c' := fun h =>
        hb'P (hP.1 a' (subset_flatHull _ (Or.inl ha')) c' (subset_flatHull _ (Or.inr hc')) h)
      have hpl := isPlane_flatHull_insert ⟨a', c', ha'c'_ne, rfl⟩ hb'_not
      rw [← flatHull_pair a' c', flatHull_insert_flatHull] at hpl
      have hset : ({b', a', c'} : Set X) = {a', b', c'} := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at hpl
    have hxy_sub : line x y ⊆ flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X) := by
      have hflat : IsFlat (flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X)) :=
        fun r hr s hs => Set.subset_inter (hP1.1 r hr.1 s hs.1) (hP2.1 r hr.2 s hs.2)
      exact hflat x
        ⟨hP1.1 a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)) hx_m.1,
         hP2.1 a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp)) hx_m.2⟩
        y
        ⟨hP1.1 b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hy_bc,
         hP2.1 b' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hy_b'c'⟩
    have hxy_disj_ac : line x y ∩ line a c = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z ⟨hz_xy, hz_ac⟩
      have hz_P : z ∈ P :=
        hP.1 a (subset_flatHull _ (Or.inl ha)) c (subset_flatHull _ (Or.inr hc)) hz_ac
      have hz_a'c' : z ∈ line a' c' := h2 ▸ ⟨(hxy_sub hz_xy).2, hz_P⟩
      exact Set.notMem_empty z (hac_inter ▸ ⟨hz_ac, hz_a'c'⟩)
    have hpar_xy_ac : IsParallel (line x y) (line a c) :=
      (isParallel_lines_iff h3rk ⟨x, y, hxy, rfl⟩ ⟨a, c, hac_ne, rfl⟩).mpr
        ⟨hP1.2 ▸ rank_mono (Set.union_subset (hxy_sub.trans Set.inter_subset_left)
          (hP1.1 a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)))),
          Or.inr hxy_disj_ac⟩
    exact hpar_xy_ac.1

/-- Case 1 of Theorem 10.8.5: `(line a z' ∩ line b c).Nonempty`. -/
private lemma parallel_desargues_collinear_case1
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    {a a' b b' c c' x y z z' c'' : X}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)
    (haa' : a ≠ a') (hbb' : b ≠ b') (hcc' : c ≠ c')
    (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hab : line a b ∩ line a' b' = {x})
    (hbc : line b c ∩ line b' c' = {y})
    (hac : line a c ∩ line a' c' = {z})
    (hTxyz : IsTriangle x y z)
    (hx_not : x ∉ A ∧ x ∉ B) (hy_not : y ∉ B ∧ y ∉ C)
    (hnot_xy : ∀ u ∈ ({a, a', b, b', c, c'} : Set X), u ∉ line x y)
    (hz'_a'c' : z' ∈ line a' c') (hz'_xy : z' ∈ line x y)
    (hz'_notA : z' ∉ A) (hz'_notC : z' ∉ C)
    (hc''_az' : c'' ∈ line a z') (hc''_bc : c'' ∈ line b c) : False := by
  have hA : IsLine A := hpar.1 A (by simp)
  have hB : IsLine B := hpar.1 B (by simp)
  have hC : IsLine C := hpar.1 C (by simp)
  have hAB_emp : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
  have hAC_emp : A ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAC
  have hBC_emp : B ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hBC
  have hx_m : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  have hy_m : y ∈ line b c ∧ y ∈ line b' c' := by
    rw [← Set.mem_inter_iff, hbc]; exact Set.mem_singleton y
  have haz' : a ≠ z' := fun h => hz'_notA (h ▸ ha)
  have hc''_notA : c'' ∉ A := fun hc''A => by
    have hc''a : c'' = a := by
      by_contra hne
      have hEq : A = line a z' :=
        hA.eq_of_mem_two ⟨a, z', haz', rfl⟩ hc''A ha hc''_az'
          (pair_subset_line a z' (by simp)) hne
      exact hz'_notA (hEq ▸ pair_subset_line a z' (by simp))
    exact hT1.not_mem_line_bc (hc''a ▸ hc''_bc)
  have hc''_notB : c'' ∉ B := fun hc''B => by
    have hc''b : c'' = b := by
      by_contra hne
      have hEq : B = line b c :=
        hB.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ hc''B hb hc''_bc
          (pair_subset_line b c (by simp)) hne
      exact Set.notMem_empty c (hBC_emp ▸ ⟨hEq ▸ pair_subset_line b c (by simp), hc⟩)
    have hEq : line a z' = line a b :=
      (line_eq_of_mem (pair_subset_line a z' (by simp)) (hc''b ▸ hc''_az') hT1.ne_ab).symm
    have hz'_x : z' = x := by
      by_contra hne
      have hEq2 : line a b = line x y :=
        IsLine.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ ⟨x, y, hTxyz.ne_ab, rfl⟩
          (hEq ▸ pair_subset_line a z' (by simp)) hx_m.1 hz'_xy
          (pair_subset_line x y (by simp)) hne
      exact hnot_xy a (by simp) (hEq2 ▸ pair_subset_line a b (by simp))
    have hx_a'c' : x ∈ line a' c' := hz'_x ▸ hz'_a'c'
    have hxa' : x ≠ a' := fun h => hx_not.1 (h ▸ ha')
    have hEq2 : line a' b' = line a' c' :=
      IsLine.eq_of_mem_two ⟨a', b', hT2.ne_ab, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩
        (pair_subset_line a' b' (by simp)) hx_m.2 (pair_subset_line a' c' (by simp)) hx_a'c'
        hxa'.symm
    exact hT2.not_mem_line_ab (hEq2 ▸ pair_subset_line a' c' (by simp))
  have hc''_ne_c' : c'' ≠ c' := fun h => by
    have hc'_bc : c' ∈ line b c := h ▸ hc''_bc
    have hEq : C = line b c :=
      hC.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ hc hc' (pair_subset_line b c (by simp)) hc'_bc hcc'
    exact Set.notMem_empty b (hBC_emp ▸ ⟨hb, hEq ▸ pair_subset_line b c (by simp)⟩)
  have hc''_not_ab : c'' ∉ line a b := fun hc''_ab => by
    have hc''b : c'' = b := by
      by_contra hne
      have hEq : line a b = line b c :=
        IsLine.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ ⟨b, c, hT1.ne_bc, rfl⟩
          hc''_ab (pair_subset_line a b (by simp)) hc''_bc (pair_subset_line b c (by simp)) hne
      exact hT1.not_mem_line_ab (hEq ▸ pair_subset_line b c (by simp))
    exact hc''_notB (hc''b ▸ hb)
  have hc''_ne_x : c'' ≠ x := fun h => hc''_not_ab (h ▸ hx_m.1)
  have hc''_ne_y : c'' ≠ y := fun h => by
    have hy_az' : y ∈ line a z' := h ▸ hc''_az'
    have hya : y ≠ a := fun h2 => hnot_xy a (by simp) (h2 ▸ pair_subset_line x y (by simp))
    have hEq : line a z' = line a y :=
      (line_eq_of_mem (pair_subset_line a z' (by simp)) hy_az' hya.symm).symm
    have hz'_y : z' = y := by
      by_contra hne
      have hEq2 : line a y = line x y :=
        IsLine.eq_of_mem_two ⟨a, y, hya.symm, rfl⟩ ⟨x, y, hTxyz.ne_ab, rfl⟩
          (hEq ▸ pair_subset_line a z' (by simp)) (pair_subset_line a y (by simp))
          hz'_xy (pair_subset_line x y (by simp)) hne
      exact hnot_xy a (by simp) (hEq2 ▸ pair_subset_line a y (by simp))
    have hy_a'c' : y ∈ line a' c' := hz'_y ▸ hz'_a'c'
    have hyc' : y ≠ c' := fun h2 => hy_not.2 (h2 ▸ hc')
    have hEq2 : line b' c' = line a' c' :=
      IsLine.eq_of_mem_two ⟨b', c', hT2.ne_bc, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩
        hy_m.2 (pair_subset_line b' c' (by simp)) hy_a'c' (pair_subset_line a' c' (by simp)) hyc'
    exact hT2.not_mem_line_ac (hEq2 ▸ pair_subset_line b' c' (by simp))
  have hc''_ne_z' : c'' ≠ z' := fun h => by
    have hz'_bc : z' ∈ line b c := h ▸ hc''_bc
    have hz'_y : z' = y := by
      by_contra hne
      have hEq : line b c = line x y :=
        IsLine.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ ⟨x, y, hTxyz.ne_ab, rfl⟩
          hz'_bc hy_m.1 hz'_xy (pair_subset_line x y (by simp)) hne
      exact hnot_xy b (by simp) (hEq ▸ pair_subset_line b c (by simp))
    exact hc''_ne_y (h.trans hz'_y)
  have hT_abc'' : IsTriangle a b c'' := by
    have hpl := isPlane_flatHull_insert ⟨a, b, hT1.ne_ab, rfl⟩ hc''_not_ab
    rw [← flatHull_pair a b, flatHull_insert_flatHull] at hpl
    have hset : ({c'', a, b} : Set X) = {a, b, c''} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({a, b, c''} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hdj : DisjointTriangles a' b' c' a b c'' := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl
    · rcases ht2 with rfl | rfl | rfl
      · exact haa' rfl
      · exact Set.notMem_empty t (hAB_emp ▸ ⟨ha', hb⟩)
      · exact hc''_notA ha'
    · rcases ht2 with rfl | rfl | rfl
      · exact Set.notMem_empty t (hAB_emp ▸ ⟨ha, hb'⟩)
      · exact hbb' rfl
      · exact hc''_notB hb'
    · rcases ht2 with rfl | rfl | rfl
      · exact Set.notMem_empty t (hAC_emp ▸ ⟨ha, hc'⟩)
      · exact Set.notMem_empty t (hBC_emp ▸ ⟨hb, hc'⟩)
      · exact hc''_ne_c' rfl
  have hA_eq : line a' a = A := hA.line_eq ha' ha haa'.symm
  have hB_eq : line b' b = B := hB.line_eq hb' hb hbb'.symm
  have hAC'' : line a' a ≠ line c' c'' := fun h =>
    Set.notMem_empty c' (hAC_emp ▸ ⟨hA_eq ▸ h ▸ pair_subset_line c' c'' (by simp), hc'⟩)
  have hBC'' : line b' b ≠ line c' c'' := fun h =>
    Set.notMem_empty c' (hBC_emp ▸ ⟨hB_eq ▸ h ▸ pair_subset_line c' c'' (by simp), hc'⟩)
  have hbc''_eq : line b c'' = line b c :=
    line_eq_of_mem (pair_subset_line b c (by simp)) hc''_bc (fun h => hc''_notB (h ▸ hb))
  have hac''_eq : line a c'' = line a z' :=
    line_eq_of_mem (pair_subset_line a z' (by simp)) hc''_az' (fun h => hc''_notA (h ▸ ha))
  have ha'c'_ac'' : line a' c' ∩ line a c'' = {z'} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hz'_a'c', hac''_eq.symm ▸ pair_subset_line a z' (by simp)⟩, fun t ht => by
        by_contra htz'
        have hEq : line a' c' = line a z' :=
          IsLine.eq_of_mem_two ⟨a', c', hT2.ne_ac, rfl⟩ ⟨a, z', haz', rfl⟩
            ht.1 hz'_a'c' (hac''_eq ▸ ht.2) (pair_subset_line a z' (by simp)) htz'
        have ha_a'c' : a ∈ line a' c' := hEq ▸ pair_subset_line a z' (by simp)
        have hEq2 : A = line a' c' :=
          hA.eq_of_mem_two ⟨a', c', hT2.ne_ac, rfl⟩ ha ha' ha_a'c'
            (pair_subset_line a' c' (by simp)) haa'
        exact Set.notMem_empty c' (hAC_emp ▸ ⟨hEq2 ▸ pair_subset_line a' c' (by simp), hc'⟩)⟩
  have hcol_xyz' : rank ({x, y, z'} : Set X) ≤ 2 := by
    have hsub : ({x, y, z'} : Set X) ⊆ line x y := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact pair_subset_line t y (by simp)
      · exact pair_subset_line x t (by simp)
      · exact hz'_xy
    exact (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hTxyz.ne_ab, rfl⟩).2) ▸ rank_mono hsub
  have hpara := areParaperspective_of_collinear_axis hDes hPA hReg hT2 hT_abc'' hdj
    (by rw [hA_eq, hB_eq]; exact hAB) hAC'' hBC''
    (Set.inter_comm _ _ ▸ hab) (by rw [hbc''_eq, Set.inter_comm]; exact hbc) ha'c'_ac''
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hx_not.1 (h ▸ ha'), fun h => hx_not.1 (h ▸ ha),
          fun h => hx_not.2 (h ▸ hb'), fun h => hx_not.2 (h ▸ hb),
          fun h => hnot_xy c' (by simp) (h ▸ pair_subset_line x y (by simp)), hc''_ne_x.symm⟩)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hnot_xy a' (by simp) (h ▸ pair_subset_line x y (by simp)),
          fun h => hnot_xy a (by simp) (h ▸ pair_subset_line x y (by simp)),
          fun h => hy_not.1 (h ▸ hb'), fun h => hy_not.1 (h ▸ hb),
          fun h => hy_not.2 (h ▸ hc'), hc''_ne_y.symm⟩)
    (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h => hz'_notA (h ▸ ha'), fun h => hz'_notA (h ▸ ha),
          fun h => hnot_xy b' (by simp) (h ▸ hz'_xy), fun h => hnot_xy b (by simp) (h ▸ hz'_xy),
          fun h => hz'_notC (h ▸ hc'), hc''_ne_z'.symm⟩)
    hcol_xyz'
  rw [areParaperspective_iff_of_disjoint hT2 hT_abc'' hdj] at hpara
  have hc'c''_par_A : IsParallel (line c' c'') A := by
    rcases hpara.2.2.2 with hpar' | hconc'
    · exact hA_eq ▸ hpar'.2 (line c' c'') (by simp) (line a' a) (by simp)
    · exfalso
      obtain ⟨o, ho, _⟩ := hconc'.2
      exact Set.notMem_empty o (hAB_emp ▸
        ⟨hA_eq ▸ ho (line a' a) (by simp), hB_eq ▸ ho (line b' b) (by simp)⟩)
  have hc'c''_eq_C : line c' c'' = C := by
    have hpar_C : IsParallel (line c' c'') C :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨c', c'', hc''_ne_c'.symm, rfl⟩ hA hC hc'c''_par_A (hpar.2 A (by simp) C (by simp))
    exact (isParallel_iff_eq_of_inter_nonempty (isFlat_line c' c'') (isFlat_of_isLine hC)
      ⟨c', pair_subset_line c' c'' (by simp), hc'⟩).mp hpar_C
  have hc''C : c'' ∈ C := hc'c''_eq_C ▸ pair_subset_line c' c'' (by simp)
  have hc''_eq_c : c'' = c := by
    by_contra hne
    have hEq : C = line b c :=
      hC.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ hc''C hc hc''_bc
        (pair_subset_line b c (by simp)) hne
    exact Set.notMem_empty b (hBC_emp ▸ ⟨hb, hEq ▸ pair_subset_line b c (by simp)⟩)
  have hz'_ac : z' ∈ line a c := hc''_eq_c ▸ hac''_eq ▸ pair_subset_line a z' (by simp)
  have hz'_eq_z : z' = z := Set.mem_singleton_iff.mp (hac ▸ ⟨hz'_ac, hz'_a'c'⟩)
  exact hTxyz.not_mem_line_ab (hz'_eq_z ▸ hz'_xy)

/-- Case 2 core of Theorem 10.8.5: given `c'' ∈ C` with `line a c'' ∥ line a' c'` and
`b ∉ line a c''`, derive a contradiction. -/
private lemma parallel_desargues_collinear_case2_core
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hProcl : IsProclus X) (h3rk : IsKRanked X 3)
    {A B C P : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hP : IsPlane P) (hAP : A ⊆ P) (hBP : B ⊆ P) (hCP : C ⊆ P)
    {a a' b b' c c' x y z c'' : X}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)
    (haa' : a ≠ a') (hbb' : b ≠ b') (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hab : line a b ∩ line a' b' = {x})
    (hbc : line b c ∩ line b' c' = {y})
    (hac : line a c ∩ line a' c' = {z})
    (hTxyz : IsTriangle x y z)
    (hnot_yz : ∀ u ∈ ({a, a', b, b', c, c'} : Set X), u ∉ line y z)
    (hc''C : c'' ∈ C) (hac''_par : IsParallel (line a c'') (line a' c'))
    (hb_not_ac'' : b ∉ line a c'') : False := by
  have hA : IsLine A := hpar.1 A (by simp)
  have hC : IsLine C := hpar.1 C (by simp)
  have hAB_emp : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
  have hAC_emp : A ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAC
  have hBC_emp : B ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hBC
  have hx_m : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  have hy_m : y ∈ line b c ∧ y ∈ line b' c' := by
    rw [← Set.mem_inter_iff, hbc]; exact Set.mem_singleton y
  have hz_m : z ∈ line a c ∧ z ∈ line a' c' := by
    rw [← Set.mem_inter_iff, hac]; exact Set.mem_singleton z
  have hac''_ne : a ≠ c'' := fun h => Set.notMem_empty a (hAC_emp ▸ ⟨ha, h ▸ hc''C⟩)
  have hbc''_ne : b ≠ c'' := fun h => Set.notMem_empty b (hBC_emp ▸ ⟨hb, h ▸ hc''C⟩)
  have hc''c : c'' ≠ c := fun h => by
    have hEq : line a c = line a' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a' c')
        ⟨z, hz_m⟩).mp (h ▸ hac''_par)
    have h1 : a = z := Set.mem_singleton_iff.mp
      (hac ▸ ⟨pair_subset_line a c (by simp), hEq ▸ pair_subset_line a c (by simp)⟩)
    have h2 : c = z := Set.mem_singleton_iff.mp
      (hac ▸ ⟨pair_subset_line a c (by simp), hEq ▸ pair_subset_line a c (by simp)⟩)
    exact hT1.ne_ac (h1.trans h2.symm)
  have hac''_disj : line a c'' ∩ line a' c' = ∅ := by
    by_contra hne
    have hEq : line a c'' = line a' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c'') (isFlat_line a' c')
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hac''_par
    have hEqA : A = line a' c' :=
      hA.eq_of_mem_two ⟨a', c', hT2.ne_ac, rfl⟩ ha ha'
        (hEq ▸ pair_subset_line a c'' (by simp)) (pair_subset_line a' c' (by simp)) haa'
    exact Set.notMem_empty c' (hAC_emp ▸ ⟨hEqA ▸ pair_subset_line a' c' (by simp), hc'⟩)
  obtain ⟨y', ⟨hy'_eq, hsub_xy'⟩, _⟩ := parallel_desargues_axis hDes hPA hReg hpar hAB hAC hBC
    ha' ha hb' hb hc' hc''C hac''_par.symm (Set.inter_comm _ _ ▸ hab)
  have hy'_m : y' ∈ line b' c' ∧ y' ∈ line b c'' := by
    rw [← Set.mem_inter_iff, hy'_eq]; exact Set.mem_singleton y'
  have hxy' : x ≠ y' := fun h => by
    have hxb' : x = b' := by
      by_contra hne
      have hEq : line a' b' = line b' c' :=
        IsLine.eq_of_mem_two ⟨a', b', hT2.ne_ab, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩
          hx_m.2 (pair_subset_line a' b' (by simp))
          (h ▸ hy'_m.1) (pair_subset_line b' c' (by simp)) hne
      exact hT2.not_mem_line_ab (hEq ▸ pair_subset_line b' c' (by simp))
    have hB : IsLine B := hpar.1 B (by simp)
    have hEq : B = line a b :=
      hB.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ hb hb' (pair_subset_line a b (by simp))
        (hxb' ▸ hx_m.1) hbb'
    exact Set.notMem_empty a (hAB_emp ▸ ⟨ha, hEq ▸ pair_subset_line a b (by simp)⟩)
  have hpar_xy'_a'c' : IsParallel (line x y') (line a' c') := by
    have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
      (isFlat_line x y') (isFlat_line a' c')
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y', hxy', rfl⟩).2,
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a', c', hT2.ne_ac, rfl⟩).2])
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a', c', hT2.ne_ac, rfl⟩).2]; norm_num)
    exact ⟨hsub_xy', hcomm.mp hsub_xy'⟩
  have hT_c''ba : IsTriangle c'' b a := by
    have hpl := isPlane_flatHull_insert ⟨a, c'', hac''_ne, rfl⟩ hb_not_ac''
    rw [← flatHull_pair a c'', flatHull_insert_flatHull] at hpl
    have hset : ({b, a, c''} : Set X) = {c'', b, a} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({c'', b, a} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hT_c'yz : IsTriangle c' y z := by
    have hpl := isPlane_flatHull_insert ⟨y, z, hTxyz.ne_bc, rfl⟩ (hnot_yz c' (by simp))
    rw [← flatHull_pair y z, flatHull_insert_flatHull] at hpl
    change rank ({c', y, z} : Set X) = 3
    rw [← rank_flatHull]
    exact hpl.2
  have hdj : DisjointTriangles c'' b a c' y z := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl
    · rcases ht2 with rfl | rfl | rfl
      · exact Set.notMem_empty t (hac''_disj ▸ ⟨pair_subset_line a t (by simp),
          pair_subset_line a' t (by simp)⟩)
      · have hEq : C = line b c :=
          hC.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ hc''C hc hy_m.1
            (pair_subset_line b c (by simp)) hc''c
        exact Set.notMem_empty b (hBC_emp ▸ ⟨hb, hEq ▸ pair_subset_line b c (by simp)⟩)
      · exact Set.notMem_empty t (hac''_disj ▸ ⟨pair_subset_line a t (by simp), hz_m.2⟩)
    · rcases ht2 with rfl | rfl | rfl
      · exact Set.notMem_empty t (hBC_emp ▸ ⟨hb, hc'⟩)
      · exact hnot_yz t (by simp) (pair_subset_line t z (by simp))
      · exact hnot_yz t (by simp) (pair_subset_line y t (by simp))
    · rcases ht2 with rfl | rfl | rfl
      · exact Set.notMem_empty t (hAC_emp ▸ ⟨ha, hc'⟩)
      · exact hnot_yz t (by simp) (pair_subset_line t z (by simp))
      · exact hnot_yz t (by simp) (pair_subset_line y t (by simp))
  have hcy : c ≠ y := fun h => hnot_yz c (by simp) (by rw [h]; exact pair_subset_line y z (by simp))
  have hcz : c ≠ z := fun h => hnot_yz c (by simp) (by rw [h]; exact pair_subset_line y z (by simp))
  have hcc' : c ≠ c' := fun h => by
    have hEq : line b c = line b' c' :=
      IsLine.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩
        (pair_subset_line b c (by simp)) hy_m.1
        (by rw [h]; exact pair_subset_line b' c' (by simp)) hy_m.2 hcy
    exact hnot_yz c (by simp) (by
      have hc_y : c = y := Set.mem_singleton_iff.mp
        (hbc ▸ ⟨pair_subset_line b c (by simp), hEq ▸ pair_subset_line b c (by simp)⟩)
      rw [hc_y]; exact pair_subset_line y z (by simp))
  have hpersp : AreCentrallyPerspective c'' b a c' y z :=
    ⟨c, hT_c''ba, hT_c'yz, ⟨c, c'', hc''c.symm, rfl⟩, ⟨c, b, hT1.ne_bc.symm, rfl⟩,
      ⟨c, a, hT1.ne_ac.symm, rfl⟩,
      (hC.line_eq hc hc''C hc''c.symm).trans (hC.line_eq hc hc' hcc').symm,
      (line_eq_of_mem (pair_subset_line c b (by simp)) (line_comm b c ▸ hy_m.1) hcy).symm,
      (line_eq_of_mem (pair_subset_line c a (by simp)) (line_comm a c ▸ hz_m.1) hcz).symm,
      fun h => Set.notMem_empty b (hBC_emp ▸ ⟨hb, (hC.line_eq hc hc''C hc''c.symm) ▸ h ▸
        pair_subset_line c b (by simp)⟩),
      fun h => Set.notMem_empty a (hAC_emp ▸ ⟨ha, (hC.line_eq hc hc''C hc''c.symm) ▸ h ▸
        pair_subset_line c a (by simp)⟩),
      fun h => hT1.not_mem_line_bc (line_comm c b ▸ h ▸ pair_subset_line c a (by simp))⟩
  have hc'z_eq : line c' z = line a' c' :=
    line_eq_of_mem (pair_subset_line a' c' (by simp)) hz_m.2
      (fun h => hnot_yz c' (by simp) (by rw [h]; exact pair_subset_line y z (by simp)))
  have hc'y_eq : line c' y = line b' c' :=
    line_eq_of_mem (pair_subset_line b' c' (by simp)) hy_m.2
      (fun h => hnot_yz c' (by simp) (by rw [h]; exact pair_subset_line y z (by simp)))
  obtain ⟨x', hx'y', hx'_eq, _, hx'y'_disj⟩ := theorem_10_7_1_in_plane hDes hProcl hP
    (hCP hc''C) (hBP hb) (hAP ha) (hCP hc')
    (hP.1 b (hBP hb) c (hCP hc) hy_m.1) (hP.1 a (hAP ha) c (hCP hc) hz_m.1)
    hdj hpersp (by rw [line_comm c'' a, hc'z_eq]; exact hac''_disj)
    (by rw [line_comm c'' b, hc'y_eq, Set.inter_comm]; exact hy'_eq)
  have hx'_m : x' ∈ line b a ∧ x' ∈ line y z := by
    rw [← Set.mem_inter_iff, hx'_eq]; exact Set.mem_singleton x'
  have hx'P : x' ∈ P := hP.1 b (hBP hb) a (hAP ha) hx'_m.1
  have hy'P : y' ∈ P := hP.1 b' (hBP hb') c' (hCP hc') hy'_m.1
  have hpar_x'y'_a'c' : IsParallel (line y' x') (line a' c') :=
    (isParallel_lines_iff h3rk ⟨y', x', hx'y'.symm, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩).mpr
      ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 y' hy'P x' hx'P)
        (hP.1 a' (hAP ha') c' (hCP hc'))), Or.inr (hc'z_eq ▸ hx'y'_disj)⟩
  have hpar_eq : IsParallel (line x y') (line y' x') :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, y', hxy', rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩ ⟨y', x', hx'y'.symm, rfl⟩
      hpar_xy'_a'c' hpar_x'y'_a'c'.symm
  have hEq_xy' : line x y' = line y' x' :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y') (isFlat_line y' x')
      ⟨y', pair_subset_line x y' (by simp), pair_subset_line y' x' (by simp)⟩).mp hpar_eq
  have hxx' : x = x' := by
    by_contra hne
    have hEq : line a b = line x y' :=
      IsLine.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ ⟨x, y', hxy', rfl⟩
        hx_m.1 (line_comm b a ▸ hx'_m.1) (pair_subset_line x y' (by simp))
        (hEq_xy' ▸ pair_subset_line y' x' (by simp)) hne
    have hy'_ab : y' ∈ line a b := hEq ▸ pair_subset_line x y' (by simp)
    have hy'b : y' ≠ b := fun h => by
      have hB : IsLine B := hpar.1 B (by simp)
      have hEq2 : B = line b' c' :=
        hB.eq_of_mem_two ⟨b', c', hT2.ne_bc, rfl⟩ hb hb' (h ▸ hy'_m.1)
          (pair_subset_line b' c' (by simp)) hbb'
      exact Set.notMem_empty c' (hBC_emp ▸ ⟨hEq2 ▸ pair_subset_line b' c' (by simp), hc'⟩)
    have hEq2 : line a b = line b c'' :=
      IsLine.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ ⟨b, c'', hbc''_ne, rfl⟩
        (pair_subset_line a b (by simp)) hy'_ab (pair_subset_line b c'' (by simp))
        hy'_m.2 hy'b.symm
    have hc''_ab : c'' ∈ line a b := hEq2 ▸ pair_subset_line b c'' (by simp)
    have hEq3 : line a b = line a c'' :=
      (line_eq_of_mem (pair_subset_line a b (by simp)) hc''_ab hac''_ne).symm
    exact hb_not_ac'' (hEq3 ▸ pair_subset_line a b (by simp))
  exact hTxyz.not_mem_line_bc (hxx' ▸ hx'_m.2)

private lemma parallel_desargues_collinear_finish
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hProcl : IsProclus X) (hRank : IsRanked X) (h3rk : IsKRanked X 3)
    {A B C P : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hP : IsPlane P) (hAP : A ⊆ P) (hBsub : B ⊆ P) (hCP : C ⊆ P)
    {x y z u u' v v' w w' z' : X}
    (hxP : x ∈ P) (hyP : y ∈ P) (hTxyz : IsTriangle x y z)
    (hx_notA : x ∉ A) (hx_notB : x ∉ B) (hy_notB : y ∉ B) (hy_notC : y ∉ C)
    (hu : u ∈ A) (hu' : u' ∈ A) (hv : v ∈ B) (hv' : v' ∈ B) (hw : w ∈ C) (hw' : w' ∈ C)
    (huu' : u ≠ u') (hvv' : v ≠ v') (hww' : w ≠ w')
    (hTu : IsTriangle u v w) (hTu' : IsTriangle u' v' w')
    (huv : line u v ∩ line u' v' = {x}) (hvw : line v w ∩ line v' w' = {y})
    (huw : line u w ∩ line u' w' = {z})
    (hnxy : ∀ t ∈ ({u, u', v, v', w, w'} : Set X), t ∉ line x y)
    (hnyz : ∀ t ∈ ({u, u', v, v', w, w'} : Set X), t ∉ line y z)
    (hnxz : ∀ t ∈ ({u, u', v, v', w, w'} : Set X), t ∉ line x z)
    (hz'_u'w' : z' ∈ line u' w') (hz'_xy : z' ∈ line x y) : False := by
  have hA : IsLine A := hpar.1 A (by simp)
  have hC : IsLine C := hpar.1 C (by simp)
  have hAC_emp : A ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAC
  have hz'_notA : z' ∉ A := fun hz'A => by
    have hz'u' : z' = u' := by
      by_contra hne
      have hEq : A = line u' w' :=
        hA.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ hz'A hu' hz'_u'w'
          (pair_subset_line u' w' (by simp)) hne
      exact Set.notMem_empty w' (hAC_emp ▸ ⟨hEq ▸ pair_subset_line u' w' (by simp), hw'⟩)
    exact hnxy u' (by simp) (hz'u' ▸ hz'_xy)
  have hz'_notC : z' ∉ C := fun hz'C => by
    have hz'w' : z' = w' := by
      by_contra hne
      have hEq : C = line u' w' :=
        hC.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ hz'C hw' hz'_u'w'
          (pair_subset_line u' w' (by simp)) hne
      exact Set.notMem_empty u' (hAC_emp ▸ ⟨hu', hEq ▸ pair_subset_line u' w' (by simp)⟩)
    exact hnxy w' (by simp) (hz'w' ▸ hz'_xy)
  by_cases hcase1 : (line u z' ∩ line v w).Nonempty
  · obtain ⟨c'', hc''_uz', hc''_vw⟩ := hcase1
    exact parallel_desargues_collinear_case1 hDes hPA hReg hpar hAB hAC hBC
      hu hu' hv hv' hw hw' huu' hvv' hww' hTu hTu' huv hvw huw hTxyz
      ⟨hx_notA, hx_notB⟩ ⟨hy_notB, hy_notC⟩ hnxy hz'_u'w' hz'_xy hz'_notA hz'_notC
      hc''_uz' hc''_vw
  · rw [Set.not_nonempty_iff_eq_empty] at hcase1
    have hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
    obtain ⟨_, hPP, hBB⟩ := isCompletelyRegular_iff.mp hCR
    have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
      hP.2 ▸ rank_mono (Set.subset_univ P)
    have hB_A : IsBolyaiLine A :=
      (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk3 hA).mpr
        ⟨C, hC, hAC_emp, ⟨hA, hC, hP.2 ▸ rank_mono (Set.union_subset hAP hCP)⟩⟩
    have huz' : u ≠ z' := fun h => hz'_notA (h ▸ hu)
    have hB_uz' : IsBolyaiLine (line u z') :=
      (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk3
        ⟨u, z', huz', rfl⟩).mpr
        ⟨line v w, ⟨v, w, hTu.ne_bc, rfl⟩, hcase1,
          ⟨⟨u, z', huz', rfl⟩, ⟨v, w, hTu.ne_bc, rfl⟩,
            hP.2 ▸ rank_mono (Set.union_subset
              (hP.1 u (hAP hu) z' (hP.1 x hxP y hyP hz'_xy))
              (hP.1 v (hBsub hv) w (hCP hw)))⟩⟩
    have hA_ne_uz' : A ≠ line u z' := fun h => hz'_notA (h ▸ pair_subset_line u z' (by simp))
    have hconc : Concurrent A (line u z') :=
      Concurrent.of_inter_nonempty_ne hA ⟨u, z', huz', rfl⟩ hA_ne_uz'
        ⟨u, hu, pair_subset_line u z' (by simp)⟩
    have hflat_P : flatHull (A ∪ line u z') = P :=
      hRank _ P (isFlat_flatHull _) hP.1
        (flatHull_minimal hP.1 (Set.union_subset hAP
          (hP.1 u (hAP hu) z' (hP.1 x hxP y hyP hz'_xy))))
        (hconc.isPlane_flatHull_union.2.trans hP.2.symm)
        (by rw [hconc.isPlane_flatHull_union.2]; exact Cardinal.ofNat_lt_aleph0)
    have hB_u'w' : IsBolyaiLine (line u' w') :=
      hBB A (line u z') hconc hB_A hB_uz' (line u' w') ⟨u', w', hTu'.ne_ac, rfl⟩
        (hflat_P.symm ▸ hP.1 u' (hAP hu') w' (hCP hw'))
    have hu_not_u'w' : u ∉ line u' w' := fun h => by
      have hEq : A = line u' w' :=
        hA.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ hu hu' h
          (pair_subset_line u' w' (by simp)) huu'
      exact Set.notMem_empty w' (hAC_emp ▸ ⟨hEq ▸ pair_subset_line u' w' (by simp), hw'⟩)
    have hw_not_u'w' : w ∉ line u' w' := fun h => by
      have hEq : C = line u' w' :=
        hC.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ hw hw' h
          (pair_subset_line u' w' (by simp)) hww'
      exact Set.notMem_empty u' (hAC_emp ▸ ⟨hu', hEq ▸ pair_subset_line u' w' (by simp)⟩)
    obtain ⟨L₁, hL₁, huL₁, hL₁P, hL₁_disj⟩ :=
      (isBolyaiLine_iff_planes ⟨u', w', hTu'.ne_ac, rfl⟩).mp hB_u'w' P hP
        (hP.1 u' (hAP hu') w' (hCP hw')) u ⟨hAP hu, hu_not_u'w'⟩
    obtain ⟨L₂, hL₂, hwL₂, hL₂P, hL₂_disj⟩ :=
      (isBolyaiLine_iff_planes ⟨u', w', hTu'.ne_ac, rfl⟩).mp hB_u'w' P hP
        (hP.1 u' (hAP hu') w' (hCP hw')) w ⟨hCP hw, hw_not_u'w'⟩
    have hC_ne : C ≠ line u' w' := fun h =>
      Set.notMem_empty u' (hAC_emp ▸ ⟨hu', h ▸ pair_subset_line u' w' (by simp)⟩)
    obtain ⟨c'', ⟨hc''C, hc''L₁⟩, _⟩ := proclus_postulate hProcl hP
      ⟨u', w', hTu'.ne_ac, rfl⟩ hL₁ hC (hP.1 u' (hAP hu') w' (hCP hw')) hL₁P hCP
      (Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm _ _ ▸ hL₁_disj))
      ⟨w', ⟨hw', pair_subset_line u' w' (by simp)⟩, fun t ht => by
        by_contra htw'
        exact hC_ne (hC.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ ht.1 hw' ht.2
          (pair_subset_line u' w' (by simp)) htw')⟩
    have hA_ne : A ≠ line u' w' := fun h =>
      Set.notMem_empty w' (hAC_emp ▸ ⟨h ▸ pair_subset_line u' w' (by simp), hw'⟩)
    obtain ⟨a'', ⟨ha''A, ha''L₂⟩, _⟩ := proclus_postulate hProcl hP
      ⟨u', w', hTu'.ne_ac, rfl⟩ hL₂ hA (hP.1 u' (hAP hu') w' (hCP hw')) hL₂P hAP
      (Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm _ _ ▸ hL₂_disj))
      ⟨u', ⟨hu', pair_subset_line u' w' (by simp)⟩, fun t ht => by
        by_contra htu'
        exact hA_ne (hA.eq_of_mem_two ⟨u', w', hTu'.ne_ac, rfl⟩ ht.1 hu' ht.2
          (pair_subset_line u' w' (by simp)) htu')⟩
    have huc'' : u ≠ c'' := fun h => Set.notMem_empty u (hAC_emp ▸ ⟨hu, h ▸ hc''C⟩)
    have ha''w : a'' ≠ w := fun h => Set.notMem_empty w (hAC_emp ▸ ⟨h ▸ ha''A, hw⟩)
    have hL₁_eq : L₁ = line u c'' := (hL₁.line_eq huL₁ hc''L₁ huc'').symm
    have hL₂_eq : L₂ = line a'' w := (hL₂.line_eq ha''L₂ hwL₂ ha''w).symm
    have hL₁_par : IsParallel (line u c'') (line u' w') :=
      (isParallel_lines_iff h3rk ⟨u, c'', huc'', rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩).mpr
        ⟨hP.2 ▸ rank_mono (Set.union_subset (hL₁_eq ▸ hL₁P) (hP.1 u' (hAP hu') w' (hCP hw'))),
          Or.inr (hL₁_eq ▸ hL₁_disj)⟩
    have hL₂_par : IsParallel (line a'' w) (line u' w') :=
      (isParallel_lines_iff h3rk ⟨a'', w, ha''w, rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩).mpr
        ⟨hP.2 ▸ rank_mono (Set.union_subset (hL₂_eq ▸ hL₂P) (hP.1 u' (hAP hu') w' (hCP hw'))),
          Or.inr (hL₂_eq ▸ hL₂_disj)⟩
    by_cases hv_not : v ∉ line u c''
    · exact parallel_desargues_collinear_case2_core hDes hPA hReg hProcl h3rk hpar
        hAB hAC hBC hP hAP hBsub hCP hu hu' hv hv' hw hw' huu' hvv' hTu hTu' huv hvw huw
        hTxyz hnyz hc''C hL₁_par hv_not
    · push Not at hv_not
      have hv_not2 : v ∉ line a'' w := fun hv_in2 => by
        have hpar12 : IsParallel (line u c'') (line a'' w) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
            ⟨u, c'', huc'', rfl⟩ ⟨u', w', hTu'.ne_ac, rfl⟩ ⟨a'', w, ha''w, rfl⟩
            hL₁_par hL₂_par.symm
        have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line u c'') (isFlat_line a'' w)
          ⟨v, hv_not, hv_in2⟩).mp hpar12
        have hw_in : w ∈ line u c'' := hEq ▸ pair_subset_line a'' w (by simp)
        have hEq2 : line u w = line u c'' :=
          line_eq_of_mem (pair_subset_line u c'' (by simp)) hw_in hTu.ne_ac
        exact hTu.not_mem_line_ac (hEq2 ▸ hv_not)
      have hpar_CBA : AreParallel ({C, B, A} : Set (Set X)) := by
        have h : ({C, B, A} : Set (Set X)) = {A, B, C} := by
          ext L; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [h]
      have hTu_sw : IsTriangle w v u := by
        unfold IsTriangle at hTu ⊢
        have h : ({w, v, u} : Set X) = {u, v, w} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [h]
      have hTu'_sw : IsTriangle w' v' u' := by
        unfold IsTriangle at hTu' ⊢
        have h : ({w', v', u'} : Set X) = {u', v', w'} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [h]
      have hT_yxz : IsTriangle y x z := by
        unfold IsTriangle at hTxyz ⊢
        have h : ({y, x, z} : Set X) = {x, y, z} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rwa [h]
      exact parallel_desargues_collinear_case2_core hDes hPA hReg hProcl h3rk hpar_CBA
        hBC.symm hAC.symm hAB.symm hP hCP hBsub hAP hw hw' hv hv' hu hu' hww' hvv'
        hTu_sw hTu'_sw (by rw [line_comm w v, line_comm w' v']; exact hvw)
        (by rw [line_comm v u, line_comm v' u']; exact huv)
        (by rw [line_comm w u, line_comm w' u']; exact huw)
        hT_yxz
        (fun t ht => hnxz t (by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
        ha''A
        (by rw [line_comm w a'', line_comm w' u']; exact hL₂_par)
        (by rwa [line_comm w a''])

private lemma not_mem_line_of_triangle_sides {u v w p q : X}
    (hT : IsTriangle u v w) (hpq : p ≠ q)
    (hp_uv : p ∈ line u v) (hq_vw : q ∈ line v w)
    (hpu : p ≠ u) (hpv : p ≠ v) (hqv : q ≠ v) (hqw : q ≠ w) :
    u ∉ line p q ∧ v ∉ line p q ∧ w ∉ line p q := by
  have hu : u ∉ line p q := fun hu_pq => by
    have hv_pq : v ∈ line p q :=
      (line_eq_of_mem (pair_subset_line p q (by simp)) hu_pq hpu).symm.trans
        (line_eq_of_mem hp_uv (pair_subset_line u v (by simp)) hpu) ▸
        pair_subset_line u v (by simp)
    have hw_pq : w ∈ line p q :=
      (line_eq_of_mem (pair_subset_line p q (by simp)) hv_pq hqv).symm.trans
        (line_eq_of_mem hq_vw (pair_subset_line v w (by simp)) hqv) ▸
        pair_subset_line v w (by simp)
    have hsub : ({u, v, w} : Set X) ⊆ line p q := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have h3le2 : (3 : Cardinal.{u}) ≤ 2 :=
      hT ▸ (rank_mono hsub).trans
        (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq, rfl⟩).2).le
    exact not_lt_of_ge h3le2 (by norm_num)
  have hv : v ∉ line p q := fun hv_pq =>
    hu ((line_eq_of_mem (pair_subset_line p q (by simp)) hv_pq hpv).symm.trans
      (line_eq_of_mem hp_uv (pair_subset_line u v (by simp)) hpv) ▸
      pair_subset_line u v (by simp))
  have hw : w ∉ line p q := fun hw_pq =>
    hv ((line_eq_of_mem (pair_subset_line p q (by simp)) hw_pq hqw).symm.trans
      (line_eq_of_mem hq_vw (pair_subset_line v w (by simp)) hqw) ▸
      pair_subset_line v w (by simp))
  exact ⟨hu, hv, hw⟩

/-- **Theorem 10.8.5.** Let `A, B, C` be three distinct parallel lines in a Desarguesian
proaffine regular liner `X`, and let `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`, `x, y, z ∈ X`
be points such that `line a b ∩ line a' b' = {x}`, `line b c ∩ line b' c' = {y}`, and
`line a c ∩ line a' c' = {z}`. Then `x, y, z` are collinear (`rank {x, y, z} ≤ 2`). -/
theorem parallel_desargues_collinear
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B C : Set X} (hpar : AreParallel ({A, B, C} : Set (Set X)))
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    {a a' b b' c c' x y z : X}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hc : c ∈ C) (hc' : c' ∈ C)
    (hab : line a b ∩ line a' b' = {x})
    (hbc : line b c ∩ line b' c' = {y})
    (hac : line a c ∩ line a' c' = {z}) :
    rank ({x, y, z} : Set X) ≤ 2 := by
  by_contra hnot_col
  push Not at hnot_col
  have hTxyz : IsTriangle x y z :=
    le_antisymm ((rank_le_mk _).trans (mk_triple_le_three x y z))
      (by
        have h1 : ((2 : ℕ) : Cardinal.{u}) < rank ({x, y, z} : Set X) := by
          simpa only [Nat.cast_ofNat] using hnot_col
        have h2 : rank ({x, y, z} : Set X) ≤ ((2 + 1 : ℕ) : Cardinal.{u}) := by
          simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
            (rank_le_mk ({x, y, z} : Set X)).trans (mk_triple_le_three x y z)
        exact (cardinal_eq_succ_of_lt_of_le h1 h2).ge)
  have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have hA : IsLine A := hpar.1 A (by simp)
  have hB : IsLine B := hpar.1 B (by simp)
  have hC : IsLine C := hpar.1 C (by simp)
  have hAB_emp : A ∩ B = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAB
  have hAC_emp : A ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hAC
  have hBC_emp : B ∩ C = ∅ := hpar.inter_eq_empty_of_ne (by simp) (by simp) hBC
  have hab_ne : a ≠ b := fun h => Set.notMem_empty a (hAB_emp ▸ ⟨ha, h ▸ hb⟩)
  have hbc_ne : b ≠ c := fun h => Set.notMem_empty b (hBC_emp ▸ ⟨hb, h ▸ hc⟩)
  have hac_ne : a ≠ c := fun h => Set.notMem_empty a (hAC_emp ▸ ⟨ha, h ▸ hc⟩)
  have ha'b'_ne : a' ≠ b' := fun h => Set.notMem_empty a' (hAB_emp ▸ ⟨ha', h ▸ hb'⟩)
  have hb'c'_ne : b' ≠ c' := fun h => Set.notMem_empty b' (hBC_emp ▸ ⟨hb', h ▸ hc'⟩)
  have ha'c'_ne : a' ≠ c' := fun h => Set.notMem_empty a' (hAC_emp ▸ ⟨ha', h ▸ hc'⟩)
  have hx_m : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  have hy_m : y ∈ line b c ∧ y ∈ line b' c' := by
    rw [← Set.mem_inter_iff, hbc]; exact Set.mem_singleton y
  have hz_m : z ∈ line a c ∧ z ∈ line a' c' := by
    rw [← Set.mem_inter_iff, hac]; exact Set.mem_singleton z
  have haa' : a ≠ a' := fun h => by
    subst h
    have hxa : x = a := (Set.mem_singleton_iff.mp
      (hab ▸ ⟨pair_subset_line a b (by simp), pair_subset_line a b' (by simp)⟩)).symm
    have hza : z = a := (Set.mem_singleton_iff.mp
      (hac ▸ ⟨pair_subset_line a c (by simp), pair_subset_line a c' (by simp)⟩)).symm
    exact hTxyz.ne_ac (hxa.trans hza.symm)
  have hbb' : b ≠ b' := fun h => by
    subst h
    have hxb : x = b := (Set.mem_singleton_iff.mp
      (hab ▸ ⟨pair_subset_line a b (by simp), pair_subset_line a' b (by simp)⟩)).symm
    have hyb : y = b := (Set.mem_singleton_iff.mp
      (hbc ▸ ⟨pair_subset_line b c (by simp), pair_subset_line b c' (by simp)⟩)).symm
    exact hTxyz.ne_ab (hxb.trans hyb.symm)
  have hcc' : c ≠ c' := fun h => by
    subst h
    have hyc : y = c := (Set.mem_singleton_iff.mp
      (hbc ▸ ⟨pair_subset_line b c (by simp), pair_subset_line b' c (by simp)⟩)).symm
    have hzc : z = c := (Set.mem_singleton_iff.mp
      (hac ▸ ⟨pair_subset_line a c (by simp), pair_subset_line a' c (by simp)⟩)).symm
    exact hTxyz.ne_bc (hyc.trans hzc.symm)
  have hnot_on : ∀ {L M : Set X} {u u' v v' p : X}, IsLine L → L ∩ M = ∅ →
      u ∈ L → u' ∈ L → v ∈ M → v' ∈ M → u ≠ u' → line u v ∩ line u' v' = {p} → p ∉ L := by
    intro L M u u' v v' p hL hLM hu hu' hv hv' huu' hp hpL
    have hp_m : p ∈ line u v ∧ p ∈ line u' v' := by
      rw [← Set.mem_inter_iff, hp]; exact Set.mem_singleton p
    have huv : u ≠ v := fun h => Set.notMem_empty u (hLM ▸ ⟨hu, h ▸ hv⟩)
    have hu'v' : u' ≠ v' := fun h => Set.notMem_empty u' (hLM ▸ ⟨hu', h ▸ hv'⟩)
    have hpu : p = u := by
      by_contra hne
      have hEq : L = line u v := hL.eq_of_mem_two ⟨u, v, huv, rfl⟩ hpL hu hp_m.1
        (pair_subset_line u v (by simp)) hne
      exact Set.notMem_empty v (hLM ▸ ⟨hEq ▸ pair_subset_line u v (by simp), hv⟩)
    have hpu' : p = u' := by
      by_contra hne
      have hEq : L = line u' v' := hL.eq_of_mem_two ⟨u', v', hu'v', rfl⟩ hpL hu' hp_m.2
        (pair_subset_line u' v' (by simp)) hne
      exact Set.notMem_empty v' (hLM ▸ ⟨hEq ▸ pair_subset_line u' v' (by simp), hv'⟩)
    exact huu' (hpu.symm.trans hpu')
  have hx_notA : x ∉ A := hnot_on hA hAB_emp ha ha' hb hb' haa' hab
  have hx_notB : x ∉ B := hnot_on hB (Set.inter_comm _ _ ▸ hAB_emp) hb hb' ha ha' hbb'
    (by rw [line_comm b a, line_comm b' a']; exact hab)
  have hy_notB : y ∉ B := hnot_on hB hBC_emp hb hb' hc hc' hbb' hbc
  have hy_notC : y ∉ C := hnot_on hC (Set.inter_comm _ _ ▸ hBC_emp) hc hc' hb hb' hcc'
    (by rw [line_comm c b, line_comm c' b']; exact hbc)
  have hz_notA : z ∉ A := hnot_on hA hAC_emp ha ha' hc hc' haa' hac
  have hz_notC : z ∉ C := hnot_on hC (Set.inter_comm _ _ ▸ hAC_emp) hc hc' ha ha' hcc'
    (by rw [line_comm c a, line_comm c' a']; exact hac)
  have hb_not_ac : b ∉ line a c := fun hb_ac => by
    have hsub : ({x, y, z} : Set X) ⊆ line a c := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact (line_eq_of_mem (pair_subset_line a c (by simp)) hb_ac hab_ne) ▸ hx_m.1
      · exact (line_eq_of_mem hb_ac (pair_subset_line a c (by simp)) hbc_ne) ▸ hy_m.1
      · exact hz_m.1
    exact not_lt_of_ge ((((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, hac_ne, rfl⟩).2) ▸
      rank_mono hsub) hnot_col
  have hb'_not_a'c' : b' ∉ line a' c' := fun hb'_a'c' => by
    have hsub : ({x, y, z} : Set X) ⊆ line a' c' := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact (line_eq_of_mem (pair_subset_line a' c' (by simp)) hb'_a'c' ha'b'_ne) ▸ hx_m.2
      · exact (line_eq_of_mem hb'_a'c' (pair_subset_line a' c' (by simp)) hb'c'_ne) ▸ hy_m.2
      · exact hz_m.2
    exact not_lt_of_ge ((((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a', c', ha'c'_ne, rfl⟩).2) ▸
      rank_mono hsub) hnot_col
  have hT1 : IsTriangle a b c := by
    have hpl := isPlane_flatHull_insert ⟨a, c, hac_ne, rfl⟩ hb_not_ac
    rw [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
    have hset : ({b, a, c} : Set X) = {a, b, c} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({a, b, c} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hT2 : IsTriangle a' b' c' := by
    have hpl := isPlane_flatHull_insert ⟨a', c', ha'c'_ne, rfl⟩ hb'_not_a'c'
    rw [← flatHull_pair a' c', flatHull_insert_flatHull] at hpl
    have hset : ({b', a', c'} : Set X) = {a', b', c'} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({a', b', c'} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hxy1 := not_mem_line_of_triangle_sides hT1 hTxyz.ne_ab hx_m.1 hy_m.1
    (fun h => hx_notA (h ▸ ha)) (fun h => hx_notB (h ▸ hb))
    (fun h => hy_notB (h ▸ hb)) (fun h => hy_notC (h ▸ hc))
  have hxy2 := not_mem_line_of_triangle_sides hT2 hTxyz.ne_ab hx_m.2 hy_m.2
    (fun h => hx_notA (h ▸ ha')) (fun h => hx_notB (h ▸ hb'))
    (fun h => hy_notB (h ▸ hb')) (fun h => hy_notC (h ▸ hc'))
  have hT1_bca : IsTriangle b c a := by
    unfold IsTriangle at hT1 ⊢
    have h : ({b, c, a} : Set X) = {a, b, c} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [h]
  have hT2_bca : IsTriangle b' c' a' := by
    unfold IsTriangle at hT2 ⊢
    have h : ({b', c', a'} : Set X) = {a', b', c'} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [h]
  have hyz1 := not_mem_line_of_triangle_sides hT1_bca hTxyz.ne_bc hy_m.1 (line_comm a c ▸ hz_m.1)
    (fun h => hy_notB (h ▸ hb)) (fun h => hy_notC (h ▸ hc))
    (fun h => hz_notC (h ▸ hc)) (fun h => hz_notA (h ▸ ha))
  have hyz2 := not_mem_line_of_triangle_sides hT2_bca hTxyz.ne_bc hy_m.2 (line_comm a' c' ▸ hz_m.2)
    (fun h => hy_notB (h ▸ hb')) (fun h => hy_notC (h ▸ hc'))
    (fun h => hz_notC (h ▸ hc')) (fun h => hz_notA (h ▸ ha'))
  have hT1_bac : IsTriangle b a c := by
    unfold IsTriangle at hT1 ⊢
    have h : ({b, a, c} : Set X) = {a, b, c} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [h]
  have hT2_bac : IsTriangle b' a' c' := by
    unfold IsTriangle at hT2 ⊢
    have h : ({b', a', c'} : Set X) = {a', b', c'} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [h]
  have hxz1 := not_mem_line_of_triangle_sides hT1_bac hTxyz.ne_ac (line_comm a b ▸ hx_m.1) hz_m.1
    (fun h => hx_notB (h ▸ hb)) (fun h => hx_notA (h ▸ ha))
    (fun h => hz_notA (h ▸ ha)) (fun h => hz_notC (h ▸ hc))
  have hxz2 := not_mem_line_of_triangle_sides hT2_bac hTxyz.ne_ac (line_comm a' b' ▸ hx_m.2) hz_m.2
    (fun h => hx_notB (h ▸ hb')) (fun h => hx_notA (h ▸ ha'))
    (fun h => hz_notA (h ▸ ha')) (fun h => hz_notC (h ▸ hc'))
  have hnot_xy : ∀ u ∈ ({a, a', b, b', c, c'} : Set X), u ∉ line x y := by
    intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hxy1.1
    · exact hxy2.1
    · exact hxy1.2.1
    · exact hxy2.2.1
    · exact hxy1.2.2
    · exact hxy2.2.2
  have hnot_yz : ∀ u ∈ ({a, a', b, b', c, c'} : Set X), u ∉ line y z := by
    intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hyz1.2.2
    · exact hyz2.2.2
    · exact hyz1.1
    · exact hyz2.1
    · exact hyz1.2.1
    · exact hyz2.2.1
  have hnot_xz : ∀ u ∈ ({a, a', b, b', c, c'} : Set X), u ∉ line x z := by
    intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hxz1.2.1
    · exact hxz2.2.1
    · exact hxz1.1
    · exact hxz2.1
    · exact hxz1.2.2
    · exact hxz2.2.2
  let P : Set X := flatHull (A ∪ C)
  have hP : IsPlane P := ⟨isFlat_flatHull _, by
    rw [rank_flatHull]
    exact AreParaconcurrent.rank_union_eq_three h3rk (Or.inl hpar) (by simp) (by simp) hAC⟩
  have hBsub : B ⊆ P := by
    by_contra hBnot
    have hB_not_P : ∀ u ∈ B, u ∉ P := fun u huB huP => by
      have h1 : B ⊆ flatHull (insert u A) := (hpar.2 B (by simp) A (by simp)).1 u huB
      have h2 : flatHull (insert u A) ⊆ P := flatHull_minimal (isFlat_flatHull _)
        (Set.insert_subset huP (Set.subset_union_left.trans (subset_flatHull _)))
      exact hBnot (h1.trans h2)
    have hP1 : IsPlane (flatHull ({a, b, c} : Set X)) :=
      ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT1⟩
    have hP2 : IsPlane (flatHull ({a', b', c'} : Set X)) :=
      ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT2⟩
    have hP1_ne_P2 : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X) := fun hEq => by
      have ha'_in : a' ∈ flatHull ({a, b, c} : Set X) := hEq ▸ subset_flatHull _ (by simp)
      have hP_sub : P ⊆ flatHull ({a, b, c} : Set X) := by
        have hA_sub : A ⊆ flatHull ({a, b, c} : Set X) := by
          rw [← hA.line_eq ha ha' haa']
          exact hP1.1 a (subset_flatHull _ (by simp)) a' ha'_in
        have hC_sub : C ⊆ flatHull ({a, b, c} : Set X) :=
          ((hpar.2 C (by simp) A (by simp)).1 c hc).trans
            (flatHull_minimal hP1.1 (Set.insert_subset (subset_flatHull _ (by simp)) hA_sub))
        exact flatHull_minimal hP1.1 (Set.union_subset hA_sub hC_sub)
      have hPEq : P = flatHull ({a, b, c} : Set X) :=
        hRank P _ hP.1 hP1.1 hP_sub (hP.2.trans hP1.2.symm)
          (by rw [hP.2]; exact Cardinal.ofNat_lt_aleph0)
      exact hB_not_P b hb (hPEq.symm ▸ subset_flatHull _ (by simp))
    have hI_flat : IsFlat (flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X)) :=
      fun r hr s hs => Set.subset_inter (hP1.1 r hr.1 s hs.1) (hP2.1 r hr.2 s hs.2)
    have hI_lt : rank (flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X)) < 3 := by
      by_contra hge; push Not at hge
      have hrk : rank (flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X)) = 3 :=
        le_antisymm ((rank_mono Set.inter_subset_left).trans hP1.2.le) hge
      have h1 := hRank _ _ hI_flat hP1.1 Set.inter_subset_left (hrk.trans hP1.2.symm)
        (by rw [hrk]; exact Cardinal.ofNat_lt_aleph0)
      have h2 := hRank _ _ hI_flat hP2.1 Set.inter_subset_right (hrk.trans hP2.2.symm)
        (by rw [hrk]; exact Cardinal.ofNat_lt_aleph0)
      exact hP1_ne_P2 (h1.symm.trans h2)
    have hsub : ({x, y, z} : Set X) ⊆
        flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X) := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨hP1.1 a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)) hx_m.1,
         hP2.1 a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp)) hx_m.2⟩
      · exact ⟨hP1.1 b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hy_m.1,
         hP2.1 b' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hy_m.2⟩
      · exact ⟨hP1.1 a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hz_m.1,
         hP2.1 a' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hz_m.2⟩
    exact not_lt_of_ge (hTxyz ▸ rank_mono hsub) hI_lt
  have hAP : A ⊆ P := Set.subset_union_left.trans (subset_flatHull _)
  have hCP : C ⊆ P := Set.subset_union_right.trans (subset_flatHull _)
  have hxP : x ∈ P := hP.1 a (hAP ha) b (hBsub hb) hx_m.1
  have hyP : y ∈ P := hP.1 b (hBsub hb) c (hCP hc) hy_m.1
  have hzP : z ∈ P := hP.1 a (hAP ha) c (hCP hc) hz_m.1
  have hmeet_xy : (line a' c' ∩ line x y).Nonempty ∨ (line a c ∩ line x y).Nonempty := by
    by_contra hboth; push Not at hboth
    have h1 : line a' c' ∈ parallelLines P (line x y) z :=
      ⟨⟨a', c', ha'c'_ne, rfl⟩, hz_m.2, fun t ht =>
        ⟨hP.1 a' (hAP ha') c' (hCP hc') ht, fun hxy => Set.notMem_empty t (hboth.1 ▸ ⟨ht, hxy⟩)⟩⟩
    have h2 : line a c ∈ parallelLines P (line x y) z :=
      ⟨⟨a, c, hac_ne, rfl⟩, hz_m.1, fun t ht =>
        ⟨hP.1 a (hAP ha) c (hCP hc) ht, fun hxy => Set.notMem_empty t (hboth.2 ▸ ⟨ht, hxy⟩)⟩⟩
    have hEq := hProcl P (line x y) hP ⟨x, y, hTxyz.ne_ab, rfl⟩ (hP.1 x hxP y hyP) z
      ⟨hzP, hTxyz.not_mem_line_ab⟩ h1 h2
    have h1' : a = z := Set.mem_singleton_iff.mp
      (hac ▸ ⟨pair_subset_line a c (by simp), hEq ▸ pair_subset_line a c (by simp)⟩)
    exact hz_notA (h1' ▸ ha)
  rcases hmeet_xy with ⟨z', hz'_a'c', hz'_xy⟩ | ⟨z', hz'_ac, hz'_xy⟩
  · exact parallel_desargues_collinear_finish hDes hPA hReg hProcl hRank h3rk hpar hAB hAC hBC
      hP hAP hBsub hCP hxP hyP hTxyz hx_notA hx_notB hy_notB hy_notC
      ha ha' hb hb' hc hc' haa' hbb' hcc' hT1 hT2 hab hbc hac hnot_xy hnot_yz hnot_xz
      hz'_a'c' hz'_xy
  · exact parallel_desargues_collinear_finish hDes hPA hReg hProcl hRank h3rk hpar hAB hAC hBC
      hP hAP hBsub hCP hxP hyP hTxyz hx_notA hx_notB hy_notB hy_notC
      ha' ha hb' hb hc' hc haa'.symm hbb'.symm hcc'.symm hT2 hT1
      (Set.inter_comm _ _ ▸ hab) (Set.inter_comm _ _ ▸ hbc) (Set.inter_comm _ _ ▸ hac)
      (fun t ht => hnot_xy t (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      (fun t ht => hnot_yz t (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      (fun t ht => hnot_xz t (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      hz'_ac hz'_xy

/-- **Corollary 10.8.13.** Let `a b c` and `a' b' c'` be two disjoint triangles in a Desarguesian
proaffine regular liner `X` such that `line a a'`, `line b b'`, `line c c'` are distinct, and
`line a b ∩ line a' b' = {x}`, `line b c ∩ line b' c' = {y}`, `line a c ∩ line a' c' = {z}`
with `x, y, z ∉ {a, a', b, b', c, c'}`. Then `x, y, z` are collinear (`rank {x, y, z} ≤ 2`)
if and only if `a b c` and `a' b' c'` are paraperspective. -/
theorem collinear_axis_iff_areParaperspective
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
    (hz_not : z ∉ ({a, a', b, b', c, c'} : Set X)) :
    rank ({x, y, z} : Set X) ≤ 2 ↔ AreParaperspective a b c a' b' c' := by
  constructor
  · exact areParaperspective_of_collinear_axis hDes hPA hReg hT1 hT2 hdisj hAB hAC hBC
      hab hbc hac hx_not hy_not hz_not
  · intro hpara
    rw [areParaperspective_iff_of_disjoint hT1 hT2 hdisj] at hpara
    rcases hpara.2.2.2 with hpar | hconc
    · exact parallel_desargues_collinear hDes hPA hReg hpar hAB hAC hBC
        (pair_subset_line a a' (by simp)) (pair_subset_line a a' (by simp))
        (pair_subset_line b b' (by simp)) (pair_subset_line b b' (by simp))
        (pair_subset_line c c' (by simp)) (pair_subset_line c c' (by simp)) hab hbc hac
    · have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
      have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
      have hProcl : IsProclus X :=
        ((proclus_tfae (X := X)).out 2 1).mp
          (And.intro hPA (isKProregular_of_isKRegular
          ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
      have hWM : IsWeaklyModular X :=
        ((weaklyModular_char_tfae (X := X)).out 3 1).mp (And.intro hRank hW)
      obtain ⟨o, ho, _⟩ := hconc.2
      have hpersp : AreCentrallyPerspective a b c a' b' c' := by
        have haa' : a ≠ a' := fun h =>
          not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
        have hbb' : b ≠ b' := fun h =>
          not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
        have hcc' : c ≠ c' := fun h =>
          not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
        have hoA : o ∈ line a a' := ho (line a a') (by simp)
        have hoB : o ∈ line b b' := ho (line b b') (by simp)
        have hoC : o ∈ line c c' := ho (line c c') (by simp)
        have hA_ne : ∀ {u v u' v' p : X}, u ≠ u' → v ≠ v' → u ≠ v → u' ≠ v' →
            line u u' ≠ line v v' → line u v ∩ line u' v' = {p} → p ≠ v' → u ∉ line v v' := by
          intro u v u' v' p huu' hvv' huv hu'v' hUV hp hpv' huV
          have hu'_not_V : u' ∉ line v v' := fun hu'V =>
            hUV (IsLine.eq_of_mem_two ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩
              (pair_subset_line u u' (by simp)) (pair_subset_line u u' (by simp)) huV hu'V huu')
          have huv_eq : line u v = line v v' :=
            line_eq_of_mem huV (pair_subset_line v v' (by simp)) huv
          have hp_m : p ∈ line u v ∧ p ∈ line u' v' := by
            rw [← Set.mem_inter_iff, hp]; exact Set.mem_singleton p
          exact hpv' (by
            by_contra hne
            have hEq : line u' v' = line v v' :=
              IsLine.eq_of_mem_two ⟨u', v', hu'v', rfl⟩ ⟨v, v', hvv', rfl⟩
                hp_m.2 (pair_subset_line u' v' (by simp))
                (huv_eq ▸ hp_m.1) (pair_subset_line v v' (by simp)) hne
            exact hu'_not_V (hEq ▸ pair_subset_line u' v' (by simp)))
        have hoa : o ≠ a := fun h => hA_ne haa' hbb' hT1.ne_ab hT2.ne_ab hAB hab
          (fun h2 => hx_not (by simp [h2])) (h ▸ hoB)
        have hoa' : o ≠ a' := fun h => by
          have : a' ∉ line b' b := hA_ne haa'.symm hbb'.symm hT2.ne_ab hT1.ne_ab
            (by rw [line_comm a' a, line_comm b' b]; exact hAB) (Set.inter_comm _ _ ▸ hab)
            (fun h2 => hx_not (by simp [h2]))
          exact this (line_comm b b' ▸ h ▸ hoB)
        have hob : o ≠ b := fun h => hA_ne hbb' haa' hT1.ne_ab.symm hT2.ne_ab.symm hAB.symm
          (by rw [line_comm b a, line_comm b' a']; exact hab)
          (fun h2 => hx_not (by simp [h2])) (h ▸ hoA)
        have hob' : o ≠ b' := fun h => by
          have : b' ∉ line a' a := hA_ne hbb'.symm haa'.symm hT2.ne_ab.symm hT1.ne_ab.symm
            (by rw [line_comm b' b, line_comm a' a]; exact hAB.symm)
            (by rw [line_comm b' a', line_comm b a, Set.inter_comm]; exact hab)
            (fun h2 => hx_not (by simp [h2]))
          exact this (line_comm a a' ▸ h ▸ hoA)
        have hoc : o ≠ c := fun h => hA_ne hcc' haa' hT1.ne_ac.symm hT2.ne_ac.symm hAC.symm
          (by rw [line_comm c a, line_comm c' a']; exact hac)
          (fun h2 => hz_not (by simp [h2])) (h ▸ hoA)
        have hoc' : o ≠ c' := fun h => by
          have : c' ∉ line a' a := hA_ne hcc'.symm haa'.symm hT2.ne_ac.symm hT1.ne_ac.symm
            (by rw [line_comm c' c, line_comm a' a]; exact hAC.symm)
            (by rw [line_comm c' a', line_comm c a, Set.inter_comm]; exact hac)
            (fun h2 => hz_not (by simp [h2]))
          exact this (line_comm a a' ▸ h ▸ hoA)
        have h1 : line o a = line a a' := line_eq_of_mem hoA (pair_subset_line a a' (by simp)) hoa
        have h1' : line o a' = line a a' :=
          line_eq_of_mem hoA (pair_subset_line a a' (by simp)) hoa'
        have h2 : line o b = line b b' := line_eq_of_mem hoB (pair_subset_line b b' (by simp)) hob
        have h2' : line o b' = line b b' :=
          line_eq_of_mem hoB (pair_subset_line b b' (by simp)) hob'
        have h3 : line o c = line c c' := line_eq_of_mem hoC (pair_subset_line c c' (by simp)) hoc
        have h3' : line o c' = line c c' :=
          line_eq_of_mem hoC (pair_subset_line c c' (by simp)) hoc'
        exact ⟨o, hT1, hT2, ⟨o, a, hoa, rfl⟩, ⟨o, b, hob, rfl⟩, ⟨o, c, hoc, rfl⟩,
          h1.trans h1'.symm, h2.trans h2'.symm, h3.trans h3'.symm,
          by rw [h1, h2]; exact hAB, by rw [h1, h3]; exact hAC, by rw [h2, h3]; exact hBC⟩
      have hT_rk := (isDesarguesian_iff_of_isProclus_isWeaklyModular hProcl hWM).mp hDes
        a b c a' b' c' hdisj hpersp
      change rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪
        (line a c ∩ line a' c')) = 0 ∨ _ at hT_rk
      rw [hab, hbc, hac] at hT_rk
      have hset : ({x} ∪ {y} ∪ {z} : Set X) = {x, y, z} := by
        ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
      rw [hset] at hT_rk
      rcases hT_rk with h0 | h2
      · rw [h0]; norm_num
      · exact h2.le

end Liner
