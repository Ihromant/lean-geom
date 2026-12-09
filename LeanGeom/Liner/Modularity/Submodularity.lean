import LeanGeom.Liner.Foundations.Independence
import LeanGeom.Liner.Axioms.Regularity

/-!
# Submodularity of Rank and Modular Pairs (Chapter 5, §5.1–5.2)

This file formalizes:
- §5.1: Theorem 5.1.1 (submodularity of rank in ranked liners, and equality in the infinite case).
- §5.2: Definition 5.2.1 (`IsModularPair`), Lemma 5.2.2, Lemma 5.2.3, and Proposition 5.2.4.
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

/-! ### §5.1. The submodularity of the rank in liners -/

/-- **Theorem 5.1.1 (1)** (Submodularity of rank): For any sets `A, B` in a ranked liner `X`,
`rank (A ∩ B) + rank (A ∪ B) ≤ rank A + rank B`. -/
theorem rank_submodular (hX : IsRanked X) (A B : Set X) :
    rank (A ∩ B) + rank (A ∪ B) ≤ rank A + rank B := by
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hX
  have hIndEmpty : ∀ S : Set X, IsRelIndependent S (∅ : Set X) :=
    fun _ _ h => h.elim
  obtain ⟨M, _, hM⟩ :=
    exists_maximal_relIndependent (∅ : Set X) (A ∩ B) (Set.empty_subset _) (hIndEmpty ∅)
  have hM_mk : #M = rank (A ∩ B) := by
    have h := mk_eq_relRank_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM
    rwa [relRank_empty_eq_rank] at h
  have hAB_sub : A ∩ B ⊆ flatHull M := by
    have h := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hM
    rwa [Set.empty_union] at h
  have hM_rank : rank M = #M := by
    rw [hM_mk]
    apply le_antisymm
    · exact rank_mono hM.1
    · calc rank (A ∩ B) ≤ rank (flatHull M) := rank_mono hAB_sub
        _ = rank M := rank_flatHull M
  obtain ⟨I, _, hI⟩ :=
    exists_maximal_relIndependent M A (Set.empty_subset _) (hIndEmpty M)
  obtain ⟨J, _, hJ⟩ :=
    exists_maximal_relIndependent M B (Set.empty_subset _) (hIndEmpty M)
  have hI_mk : #I = relRank M A :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hI
  have hJ_mk : #J = relRank M B :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hJ
  have hI_disj_fM : Disjoint I (flatHull M) := disjoint_flatHull_of_isRelIndependent hI.2.1
  have hJ_disj_fM : Disjoint J (flatHull M) := disjoint_flatHull_of_isRelIndependent hJ.2.1
  have hI_disj_M : Disjoint I M := hI_disj_fM.mono_right (subset_flatHull M)
  have hJ_disj_M : Disjoint J M := hJ_disj_fM.mono_right (subset_flatHull M)
  have hI_disj_J : Disjoint I J := by
    rw [Set.disjoint_left]
    intro x hxI hxJ
    exact Set.disjoint_left.mp hI_disj_fM hxI (hAB_sub ⟨hI.1 hxI, hJ.1 hxJ⟩)
  have hA_sub : A ⊆ flatHull (M ∪ I) :=
    subset_flatHull_union_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hI
  have hB_sub : B ⊆ flatHull (M ∪ J) :=
    subset_flatHull_union_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hJ
  have hUnion_sub : A ∪ B ⊆ flatHull (I ∪ M ∪ J) := by
    refine Set.union_subset ?_ ?_
    · exact hA_sub.trans (flatHull_mono (by intro x hx; rcases hx with h | h <;> simp [h]))
    · exact hB_sub.trans (flatHull_mono (by intro x hx; rcases hx with h | h <;> simp [h]))
  have hUnion_rk : rank (A ∪ B) ≤ #I + #M + #J := by
    calc rank (A ∪ B) ≤ #(I ∪ M ∪ J : Set X) := rank_le_mk_of_subset_flatHull hUnion_sub
      _ = #(I ∪ M : Set X) + #J :=
          Cardinal.mk_union_of_disjoint (Disjoint.union_left hI_disj_J hJ_disj_M.symm)
      _ = #I + #M + #J := by rw [Cardinal.mk_union_of_disjoint hI_disj_M]
  have hMA : M ⊆ A := hM.1.trans Set.inter_subset_left
  have hMB : M ⊆ B := hM.1.trans Set.inter_subset_right
  have hA_rk : rank A = #M + #I := by
    rw [rank_eq_add_relRank (flatHull_mono hMA) (hasKExchange_of_hasExchange hEx _), hM_rank, hI_mk]
  have hB_rk : rank B = #M + #J := by
    rw [rank_eq_add_relRank (flatHull_mono hMB) (hasKExchange_of_hasExchange hEx _), hM_rank, hJ_mk]
  calc rank (A ∩ B) + rank (A ∪ B)
      = #M + rank (A ∪ B) := by rw [hM_mk]
    _ ≤ #M + (#I + #M + #J) := add_le_add le_rfl hUnion_rk
    _ = (#M + #I) + (#M + #J) := by
        rw [← add_assoc #M (#I + #M) #J, ← add_assoc #M #I #M, add_assoc (#M + #I) #M #J]
    _ = rank A + rank B := by rw [hA_rk, hB_rk]

/-- **Theorem 5.1.1 (2)**: If `rank (A ∪ B)` is infinite in a ranked liner `X`, then
`rank (A ∩ B) + rank (A ∪ B) = rank A + rank B`. -/
theorem rank_submodular_of_infinite (hX : IsRanked X) {A B : Set X}
    (hInf : ℵ₀ ≤ rank (A ∪ B)) :
    rank (A ∩ B) + rank (A ∪ B) = rank A + rank B := by
  apply le_antisymm (rank_submodular hX A B)
  calc rank A + rank B
      ≤ rank (A ∪ B) + rank (A ∪ B) :=
        add_le_add (rank_mono Set.subset_union_left) (rank_mono Set.subset_union_right)
    _ = rank (A ∪ B) := Cardinal.add_eq_self hInf
    _ ≤ rank (A ∩ B) + rank (A ∪ B) := le_add_self

/-! ### §5.2. Modular pairs of flats in liners -/

/-- **Definition 5.2.1**: A pair `(A, B)` of flats in a liner `X` is *modular* if
`rank (A ∪ B) + rank (A ∩ B) = rank A + rank B`. -/
def IsModularPair (A B : Set X) : Prop :=
  rank (A ∪ B) + rank (A ∩ B) = rank A + rank B

/-- **Lemma 5.2.2**: A pair `(A, B)` of flats in a ranked liner `X` is modular if
`A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C)` for all `C ⊆ A` and
`flatHull (D ∪ A) ∩ B = flatHull (D ∪ (A ∩ B))` for all `D ⊆ B`. -/
lemma isModularPair_of_flatHull_inter (hX : IsRanked X) {A B : Set X}
    (hAC : ∀ C ⊆ A, A ∩ flatHull (B ∪ C) = flatHull ((A ∩ B) ∪ C))
    (hBD : ∀ D ⊆ B, flatHull (D ∪ A) ∩ B = flatHull (D ∪ (A ∩ B))) :
    IsModularPair A B := by
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hX
  have hIndEmpty : IsRelIndependent (A ∩ B) (∅ : Set X) := fun _ h => h.elim
  obtain ⟨I, _, hI⟩ :=
    exists_maximal_relIndependent (A ∩ B) A (Set.empty_subset _) hIndEmpty
  obtain ⟨J, _, hJ⟩ :=
    exists_maximal_relIndependent (A ∩ B) B (Set.empty_subset _) hIndEmpty
  have hI_mk : #I = relRank (A ∩ B) A :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hI
  have hJ_mk : #J = relRank (A ∩ B) B :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hJ
  have hI_disj_AB : Disjoint I (A ∩ B) :=
    (disjoint_flatHull_of_isRelIndependent hI.2.1).mono_right (subset_flatHull _)
  have hI_disj_J : Disjoint I J := by
    rw [Set.disjoint_left]
    intro x hxI hxJ
    exact Set.disjoint_left.mp hI_disj_AB hxI ⟨hI.1 hxI, hJ.1 hxJ⟩
  have hIJ_ind : IsRelIndependent (A ∩ B) (I ∪ J) := by
    intro x hx hx_mem
    rcases hx with hxI | hxJ
    · have hxJ : x ∉ J := Set.disjoint_left.mp hI_disj_J hxI
      have hsub : (A ∩ B) ∪ ((I ∪ J) \ {x}) ⊆ B ∪ (I \ {x}) := by
        intro y hy
        rcases hy with ⟨_, hyB⟩ | ⟨hyI | hyJ, hyx⟩
        · exact Or.inl hyB
        · exact Or.inr ⟨hyI, hyx⟩
        · exact Or.inl (hJ.1 hyJ)
      have hx_in : x ∈ A ∩ flatHull (B ∪ (I \ {x})) :=
        ⟨hI.1 hxI, flatHull_mono hsub hx_mem⟩
      rw [hAC (I \ {x}) (Set.sdiff_subset.trans hI.1)] at hx_in
      exact hI.2.1 x hxI hx_in
    · have hxI : x ∉ I := Set.disjoint_right.mp hI_disj_J hxJ
      have hsub : (A ∩ B) ∪ ((I ∪ J) \ {x}) ⊆ (J \ {x}) ∪ A := by
        intro y hy
        rcases hy with ⟨hyA, _⟩ | ⟨hyI | hyJ, hyx⟩
        · exact Or.inr hyA
        · exact Or.inr (hI.1 hyI)
        · exact Or.inl ⟨hyJ, hyx⟩
      have hx_in : x ∈ flatHull ((J \ {x}) ∪ A) ∩ B :=
        ⟨flatHull_mono hsub hx_mem, hJ.1 hxJ⟩
      rw [hBD (J \ {x}) (Set.sdiff_subset.trans hJ.1), Set.union_comm] at hx_in
      exact hJ.2.1 x hxJ hx_in
  obtain ⟨K, hIJK, hK⟩ := exists_maximal_relIndependent (A ∩ B) (A ∪ B)
    (Set.union_subset (hI.1.trans Set.subset_union_left) (hJ.1.trans Set.subset_union_right))
    hIJ_ind
  have hK_mk : #K = relRank (A ∩ B) (A ∪ B) :=
    mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hK
  have hIJ_le : #(I ∪ J : Set X) ≤ relRank (A ∩ B) (A ∪ B) :=
    hK_mk ▸ Cardinal.mk_le_mk_of_subset hIJK
  have hA_rk : rank A = rank (A ∩ B) + #I := by
    rw [rank_eq_add_relRank (flatHull_mono Set.inter_subset_left)
      (hasKExchange_of_hasExchange hEx _), hI_mk]
  have hB_rk : rank B = rank (A ∩ B) + #J := by
    rw [rank_eq_add_relRank (flatHull_mono Set.inter_subset_right)
      (hasKExchange_of_hasExchange hEx _), hJ_mk]
  have hAB_rk : rank (A ∪ B) = rank (A ∩ B) + relRank (A ∩ B) (A ∪ B) :=
    rank_eq_add_relRank (flatHull_mono (Set.inter_subset_left.trans Set.subset_union_left))
      (hasKExchange_of_hasExchange hEx _)
  unfold IsModularPair
  apply le_antisymm
  · rw [add_comm]
    exact rank_submodular hX A B
  · calc rank A + rank B
        = rank (A ∩ B) + #I + (rank (A ∩ B) + #J) := by rw [hA_rk, hB_rk]
      _ = rank (A ∩ B) + (#I + #J) + rank (A ∩ B) := by ac_rfl
      _ = rank (A ∩ B) + #(I ∪ J : Set X) + rank (A ∩ B) := by
          rw [Cardinal.mk_union_of_disjoint hI_disj_J]
      _ ≤ rank (A ∩ B) + relRank (A ∩ B) (A ∪ B) + rank (A ∩ B) :=
          add_le_add (add_le_add le_rfl hIJ_le) le_rfl
      _ = rank (A ∪ B) + rank (A ∩ B) := by rw [hAB_rk]

/-- **Lemma 5.2.3**: Let `A, B` be intersecting flats in a weakly regular liner `X` with the
Exchange Property. For every finite set `F ⊆ B`,
`flatHull (F ∪ A) ∩ B ⊆ flatHull (F ∪ (A ∩ B))`. -/
lemma flatHull_union_inter_subset_of_finite (hW : IsWeaklyRegular X) (hEx : HasExchange X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAB : (A ∩ B).Nonempty)
    (F : Finset X) (hFB : (F : Set X) ⊆ B) :
    flatHull ((F : Set X) ∪ A) ∩ B ⊆ flatHull ((F : Set X) ∪ (A ∩ B)) := by
  classical
  suffices ∀ n : ℕ, ∀ F : Finset X, F.card ≤ n → (F : Set X) ⊆ B →
      flatHull ((F : Set X) ∪ A) ∩ B ⊆ flatHull ((F : Set X) ∪ (A ∩ B)) from
    this F.card F le_rfl hFB
  intro n
  induction n with
  | zero =>
    intro F hF _ x ⟨hxA, hxB⟩
    have hFe : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    subst hFe
    simp only [Finset.coe_empty, Set.empty_union, flatHull_eq_self hA] at hxA ⊢
    exact subset_flatHull _ ⟨hxA, hxB⟩
  | succ n ih =>
    intro F hF hFB x ⟨hxFA, hxB⟩
    by_cases hprop : ∃ E : Finset X, E ⊂ F ∧ x ∈ flatHull ((E : Set X) ∪ A)
    · obtain ⟨E, hEF, hxE⟩ := hprop
      have hEc : E.card ≤ n := Nat.lt_succ_iff.mp ((Finset.card_lt_card hEF).trans_le hF)
      have hEB : (E : Set X) ⊆ B := (Finset.coe_subset.mpr hEF.1).trans hFB
      have hx_in := ih E hEc hEB ⟨hxE, hxB⟩
      exact flatHull_mono (Set.union_subset_union_left _ (Finset.coe_subset.mpr hEF.1)) hx_in
    · push Not at hprop
      by_cases hFe : F = ∅
      · subst hFe
        simp only [Finset.coe_empty, Set.empty_union, flatHull_eq_self hA] at hxFA ⊢
        exact subset_flatHull _ ⟨hxFA, hxB⟩
      · obtain ⟨y, hyF⟩ := Finset.nonempty_iff_ne_empty.mpr hFe
        let E : Finset X := F.erase y
        have hEF : E ⊂ F := Finset.erase_ssubset hyF
        have hEc : E.card ≤ n := Nat.lt_succ_iff.mp ((Finset.card_lt_card hEF).trans_le hF)
        have hEB : (E : Set X) ⊆ B := (Finset.coe_subset.mpr hEF.1).trans hFB
        let Λ : Set X := flatHull ((E : Set X) ∪ A)
        have hΛ : IsFlat Λ := isFlat_flatHull _
        have hxΛ : x ∉ Λ := hprop E hEF
        have hFE : (F : Set X) ∪ A = insert y ((E : Set X) ∪ A) := by
          ext z; simp only [E, Set.mem_union, Finset.mem_coe, Finset.mem_erase, Set.mem_insert_iff]
          by_cases hzy : z = y
          · subst hzy; simp [hyF]
          · simp [hzy]
        have hx_ins : x ∈ flatHull (insert y Λ) := by
          rw [hFE] at hxFA
          exact flatHull_mono (Set.insert_subset_insert (subset_flatHull _)) hxFA
        have hyΛ : y ∉ Λ := by
          intro hy
          apply hxΛ
          have hsub : insert y Λ ⊆ Λ := Set.insert_subset hy Set.Subset.rfl
          exact (flatHull_minimal hΛ hsub) hx_ins
        have hy_ins : y ∈ flatHull (insert x Λ) := hEx Λ hΛ y hyΛ x hx_ins hxΛ
        obtain ⟨o, hoA, hoB⟩ := hAB
        have hoΛ : o ∈ Λ := subset_flatHull _ (Or.inr hoA)
        rw [hW Λ hΛ o hoΛ x hxΛ] at hy_ins
        simp only [Set.mem_iUnion] at hy_ins
        obtain ⟨lam, hlamΛ, hy_oxl⟩ := hy_ins
        have hol_sub_Λ : flatHull ({o, lam} : Set X) ⊆ Λ :=
          flatHull_minimal hΛ (Set.insert_subset hoΛ (Set.singleton_subset_iff.mpr hlamΛ))
        have hy_not_ol : y ∉ flatHull ({o, lam} : Set X) := fun h => hyΛ (hol_sub_Λ h)
        have hx_not_ol : x ∉ flatHull ({o, lam} : Set X) := fun h => hxΛ (hol_sub_Λ h)
        have hy_ins_ol : y ∈ flatHull (insert x (flatHull ({o, lam} : Set X))) := by
          refine flatHull_mono ?_ hy_oxl
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl | rfl
          · exact Or.inr (subset_flatHull _ (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (subset_flatHull _ (Or.inr rfl))
        have hx_y_ol : x ∈ flatHull (insert y (flatHull ({o, lam} : Set X))) :=
          hEx _ (isFlat_flatHull _) x hx_not_ol y hy_ins_ol hy_not_ol
        have hx_yol : x ∈ flatHull ({y, o, lam} : Set X) := by
          have hsub : insert y (flatHull ({o, lam} : Set X)) ⊆ flatHull ({y, o, lam} : Set X) :=
            Set.insert_subset (subset_flatHull _ (Or.inl rfl))
              (flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp))
          exact flatHull_minimal (isFlat_flatHull _) hsub hx_y_ol
        by_cases hx_oy : x ∈ line o y
        · rw [← flatHull_pair] at hx_oy
          refine flatHull_mono ?_ hx_oy
          intro z hz
          rcases hz with rfl | rfl
          · exact Or.inr ⟨hoA, hoB⟩
          · exact Or.inl hyF
        · have hx_ins_oy : x ∈ flatHull (insert lam (line o y)) := by
            refine flatHull_mono ?_ hx_yol
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · exact Or.inr (pair_subset_line o z (Or.inr rfl))
            · exact Or.inr (pair_subset_line z y (Or.inl rfl))
            · exact Or.inl rfl
          have hlam_not_oy : lam ∉ line o y := by
            intro h
            apply hx_oy
            exact flatHull_minimal (isFlat_line o y) (Set.insert_subset h Set.Subset.rfl) hx_ins_oy
          have hlam_ins : lam ∈ flatHull (insert x (line o y)) :=
            hEx (line o y) (isFlat_line o y) lam hlam_not_oy x hx_ins_oy hx_oy
          have hlamB : lam ∈ B := by
            have hsub : insert x (line o y) ⊆ B :=
              Set.insert_subset hxB (hB o hoB y (hFB hyF))
            exact flatHull_minimal hB hsub hlam_ins
          have hlam_in : lam ∈ flatHull ((F : Set X) ∪ (A ∩ B)) :=
            flatHull_mono (Set.union_subset_union_left _ (Finset.coe_subset.mpr hEF.1))
              (ih E hEc hEB ⟨hlamΛ, hlamB⟩)
          have hsub : ({y, o, lam} : Set X) ⊆ flatHull ((F : Set X) ∪ (A ∩ B)) := by
            intro z hz
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · exact subset_flatHull _ (Or.inl hyF)
            · exact subset_flatHull _ (Or.inr ⟨hoA, hoB⟩)
            · exact hlam_in
          exact flatHull_minimal (isFlat_flatHull _) hsub hx_yol

/-- Helper for Proposition 5.2.4: `flatHull (E ∪ A) ∩ B = flatHull (E ∪ (A ∩ B))` for any
`E ⊆ B` when `A, B` are intersecting flats in a weakly regular liner with the Exchange Property. -/
lemma flatHull_union_inter_eq_of_isWeaklyRegular (hW : IsWeaklyRegular X) (hEx : HasExchange X)
    {A B E : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAB : (A ∩ B).Nonempty) (hEB : E ⊆ B) :
    flatHull (E ∪ A) ∩ B = flatHull (E ∪ (A ∩ B)) := by
  classical
  apply le_antisymm
  · intro x ⟨hxEA, hxB⟩
    obtain ⟨G, hGsub, hxG⟩ := mem_flatHull_iff_exists_finset.mp hxEA
    let F : Finset X := G.filter (· ∈ E)
    have hFE : (F : Set X) ⊆ E := fun z hz => (Finset.mem_filter.mp hz).2
    have hG_sub_FA : (G : Set X) ⊆ (F : Set X) ∪ A := by
      intro z hz
      rcases hGsub hz with hzE | hzA
      · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hzE⟩)
      · exact Or.inr hzA
    have hxFA : x ∈ flatHull ((F : Set X) ∪ A) := flatHull_mono hG_sub_FA hxG
    have hx_in := flatHull_union_inter_subset_of_finite hW hEx hA hB hAB F (hFE.trans hEB)
      ⟨hxFA, hxB⟩
    exact flatHull_mono (Set.union_subset_union_left _ hFE) hx_in
  · refine flatHull_minimal ?_ ?_
    · intro x hx y hy z hz
      exact ⟨isFlat_flatHull _ x hx.1 y hy.1 hz, hB x hx.2 y hy.2 hz⟩
    · intro z hz
      rcases hz with hzE | ⟨hzA, hzB⟩
      · exact ⟨subset_flatHull _ (Or.inl hzE), hEB hzE⟩
      · exact ⟨subset_flatHull _ (Or.inr hzA), hzB⟩

/-- **Proposition 5.2.4**: Every pair of intersecting flats in a weakly regular ranked liner is
modular. -/
theorem isModularPair_of_isWeaklyRegular_of_isRanked (hW : IsWeaklyRegular X) (hR : IsRanked X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hAB : (A ∩ B).Nonempty) :
    IsModularPair A B := by
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hR
  refine isModularPair_of_flatHull_inter hR ?_ ?_
  · intro C hCA
    have hBA : (B ∩ A).Nonempty := by rwa [Set.inter_comm]
    have h := flatHull_union_inter_eq_of_isWeaklyRegular hW hEx hB hA hBA hCA
    rwa [Set.inter_comm (flatHull _), Set.union_comm C B, Set.union_comm C, Set.inter_comm B A] at h
  · intro D hDB
    exact flatHull_union_inter_eq_of_isWeaklyRegular hW hEx hA hB hAB hDB

end Liner
