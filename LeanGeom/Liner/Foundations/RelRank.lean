import LeanGeom.Liner.Foundations.Rank

/-!
# Relative Rank and Codimension (§2.4)

Relative rank (`relRank`) and codimension (`codim`), bimonotonicity (`relRank_mono`),
flat-hull invariance, and simultaneous rank/relative-rank basis extraction
(`exists_subsets_mk_eq_rank_and_relRank`).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 2.4. The relative rank and codimension of sets in liners -/

/-- Definition 2.4.1: The `B`-relative rank `‖A‖_B` of `A` in `X`. -/
noncomputable def relRank (B A : Set X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ C : Set X, A ⊆ flatHull (B ∪ C) ∧ #C = κ}

/-- Definition 2.4.1: Codimension of `B` in `A`. -/
noncomputable abbrev codim (B A : Set X) : Cardinal.{u} :=
  relRank B A

lemma relRank_empty_eq_rank (A : Set X) : relRank ∅ A = rank A := by
  simp [relRank, rank]

lemma relRank_le_mk_of_subset {B A C : Set X} (h : A ⊆ flatHull (B ∪ C)) :
    relRank B A ≤ #C :=
  csInf_le (OrderBot.bddBelow _) ⟨C, h, rfl⟩

lemma exists_set_mk_eq_relRank (B A : Set X) :
    ∃ C : Set X, A ⊆ flatHull (B ∪ C) ∧ #C = relRank B A := by
  have hne : {κ : Cardinal.{u} | ∃ C : Set X, A ⊆ flatHull (B ∪ C) ∧ #C = κ}.Nonempty :=
    ⟨#A, A, subset_union_right.trans (subset_flatHull _), rfl⟩
  exact csInf_mem hne

/-- Exercise 2.4.2: Relative rank is bimonotone. -/
lemma relRank_mono {A B C D : Set X} (hAB : A ⊆ B) (hDC : D ⊆ C) :
    relRank C A ≤ relRank D B := by
  rcases exists_set_mk_eq_relRank D B with ⟨E, hBE, hE⟩
  rw [← hE]
  exact relRank_le_mk_of_subset
    (hAB.trans (hBE.trans (flatHull_mono (union_subset_union_left E hDC))))

lemma relRank_flatHull_left (B A : Set X) : relRank (flatHull B) A = relRank B A := by
  apply le_antisymm
  · exact relRank_mono Subset.rfl (subset_flatHull B)
  · rcases exists_set_mk_eq_relRank (flatHull B) A with ⟨C, hAC, hC⟩
    rw [← hC]
    rw [flatHull_union_flatHull_left] at hAC
    exact relRank_le_mk_of_subset hAC

lemma relRank_flatHull_right (B A : Set X) : relRank B (flatHull A) = relRank B A := by
  apply le_antisymm
  · rcases exists_set_mk_eq_relRank B A with ⟨C, hAC, hC⟩
    rw [← hC]
    exact relRank_le_mk_of_subset (flatHull_minimal (isFlat_flatHull _) hAC)
  · exact relRank_mono (subset_flatHull A) Subset.rfl

lemma exists_set_mk_eq_relRank_disjoint (B A : Set X) :
    ∃ C : Set X, C ⊆ (flatHull B)ᶜ ∧ A ⊆ flatHull (B ∪ C) ∧ #C = relRank B A := by
  rcases exists_set_mk_eq_relRank B A with ⟨C₀, hAC₀, hC₀⟩
  let C : Set X := C₀ \ flatHull B
  have hsub : A ⊆ flatHull (B ∪ C) := by
    refine hAC₀.trans ?_
    rw [← flatHull_union_flatHull_left B C₀, ← flatHull_union_flatHull_left B C]
    refine flatHull_mono ?_
    intro z hz
    rcases hz with hzB | hzC₀
    · exact Or.inl hzB
    · by_cases h : z ∈ flatHull B
      · exact Or.inl h
      · exact Or.inr ⟨hzC₀, h⟩
  refine ⟨C, fun _ hz => hz.2, hsub, le_antisymm ?_ (relRank_le_mk_of_subset hsub)⟩
  rw [← hC₀]
  exact Cardinal.mk_le_mk_of_subset sdiff_subset

/-- Claim 2.4.4 (finite relative rank case of Proposition 2.4.3). -/
lemma exists_subsets_mk_eq_rank_and_relRank_of_lt_aleph0 {κ : Cardinal.{u}} (hX : HasKExchange X κ)
    {A B : Set X} (hAB : rank (A ∪ B) ≤ κ) (hfin : relRank A B < ℵ₀) :
    ∃ A' B' : Set X, A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧
      A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧
      #(A' ∪ B' : Set X) = rank (A ∪ B) ∧ #B' = relRank A B := by
  classical
  rcases exists_subsets_mk_eq_rank_union hX hAB with
    ⟨A', B', hA'A, hB'B, hA_hull, hB_hull, hA'B'_card⟩
  have hdisj : Disjoint A' B' :=
    Set.disjoint_left.mpr fun z hzA' hzB' => (hB'B hzB').2 (subset_flatHull A (hA'A hzA'))
  have hrel_le_B' : relRank A B ≤ #B' :=
    relRank_le_mk_of_subset (hB_hull.trans (flatHull_mono (union_subset_union_left B' hA'A)))
  let S : Set ℕ :=
    {n : ℕ | ∃ C : Set X, C ⊆ (flatHull A)ᶜ ∧ #C = relRank A B ∧
      B ⊆ flatHull (A ∪ C) ∧ #(C \ B' : Set X) = n}
  have hSne : S.Nonempty := by
    rcases exists_set_mk_eq_relRank_disjoint A B with ⟨C, hCdisj, hBC, hCcard⟩
    have hCB'_lt : #(C \ B' : Set X) < ℵ₀ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset) (hCcard ▸ hfin)
    rcases Cardinal.lt_aleph0.mp hCB'_lt with ⟨n, hn⟩
    exact ⟨n, C, hCdisj, hCcard, hBC, hn⟩
  let n := Nat.find hSne
  rcases Nat.find_spec hSne with ⟨C, hCdisj, hCcard, hBC, hCB'⟩
  have hC_fin : C.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hCcard ▸ hfin)
  have hC_sub_B' : C ⊆ B' := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨c, hcC, hcB'⟩
    have hC'_lt : #(C \ {c} : Set X) < #C := mk_diff_singleton_lt hcC hC_fin
    have hnotB' : ¬ B' ⊆ flatHull (A ∪ (C \ {c})) := by
      intro hsub
      have hB_sub : B ⊆ flatHull (A ∪ (C \ {c})) := by
        refine hB_hull.trans (flatHull_minimal (isFlat_flatHull _) ?_)
        exact union_subset (hA'A.trans (subset_union_left.trans (subset_flatHull _))) hsub
      exact not_lt_of_ge (relRank_le_mk_of_subset hB_sub) (hCcard ▸ hC'_lt)
    rw [Set.not_subset] at hnotB'
    rcases hnotB' with ⟨b, hbB', hb_not⟩
    have hb_in : b ∈ flatHull (A' ∪ C) := by
      have hbAC : b ∈ flatHull (A ∪ C) := hBC (hB'B hbB').1
      have hEq : flatHull (A ∪ C) = flatHull (A' ∪ C) := by
        rw [← flatHull_union_flatHull_left A C, ← flatHull_union_flatHull_left A' C]
        congr 2
        exact Subset.antisymm (flatHull_minimal (isFlat_flatHull A') hA_hull) (flatHull_mono hA'A)
      rwa [← hEq]
    rw [mem_flatHull_iff_exists_finset] at hb_in
    rcases hb_in with ⟨G, hG, hbG⟩
    let F : Finset X := G.erase c
    have hc_not_F : c ∉ (F : Set X) := by simp [F]
    have hF_sub : (F : Set X) ⊆ A' ∪ (C \ {c}) := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_erase] at hz
      rcases hG hz.2 with hzA' | hzC
      · exact Or.inl hzA'
      · exact Or.inr ⟨hzC, hz.1⟩
    have hb_in_Fc : b ∈ flatHull (insert c (F : Set X)) := by
      refine flatHull_mono ?_ hbG
      intro z hz
      by_cases hzc : z = c
      · exact Or.inl hzc
      · exact mem_insert_of_mem c (Finset.mem_erase.mpr ⟨hzc, hz⟩)
    have hb_not_F : b ∉ flatHull (F : Set X) := by
      intro hbF
      exact hb_not (flatHull_mono (hF_sub.trans (union_subset_union_left (C \ {c}) hA'A)) hbF)
    have hFc_sub : insert c (F : Set X) ⊆ A' ∪ C :=
      insert_subset (Or.inr hcC) (hF_sub.trans (union_subset_union_right A' sdiff_subset))
    have hF_lt_k : #(F : Set X) < κ := by
      have h1 : #(F : Set X) < #(insert c (F : Set X) : Set X) := by
        rw [Cardinal.mk_insert hc_not_F]
        have hFcard : #(F : Set X) = (F.card : Cardinal.{u}) := by simp
        rw [hFcard]
        exact_mod_cast Nat.lt_succ_self F.card
      have h2 : #(insert c (F : Set X) : Set X) ≤ #(A' ∪ C : Set X) :=
        Cardinal.mk_le_mk_of_subset hFc_sub
      have h3 : #(A' ∪ C : Set X) ≤ #A' + #C := Cardinal.mk_union_le A' C
      have h4 : #A' + #C ≤ #A' + #B' := add_le_add le_rfl (hCcard ▸ hrel_le_B')
      have h5 : #A' + #B' = #(A' ∪ B' : Set X) := (Cardinal.mk_union_of_disjoint hdisj).symm
      exact lt_of_lt_of_le h1
        (h2.trans (h3.trans (h4.trans (h5.le.trans (hA'B'_card.le.trans hAB)))))
    have hc_in : c ∈ flatHull (insert b (F : Set X)) :=
      hX (F : Set X) hF_lt_k c b hb_in_Fc hb_not_F
    let C' : Set X := insert b (C \ {c})
    have hb_not_C : b ∉ C := by
      intro hbC
      have hbc : b ≠ c := fun h => hcB' (h ▸ hbB')
      exact hb_not (subset_flatHull _ (Or.inr ⟨hbC, hbc⟩))
    have hC'_disj : C' ⊆ (flatHull A)ᶜ := insert_subset (hB'B hbB').2 (sdiff_subset.trans hCdisj)
    have hC'_card : #C' = relRank A B := by
      rw [← hCcard]
      have h1 : #C' = #(C \ {c} : Set X) + 1 := Cardinal.mk_insert (fun h => hb_not_C h.1)
      have h2 : #C = #(C \ {c} : Set X) + 1 := by
        have := Cardinal.mk_insert (fun h => h.2 rfl : c ∉ C \ {c})
        rwa [insert_sdiff_singleton, insert_eq_of_mem hcC] at this
      rw [h1, h2]
    have hBC' : B ⊆ flatHull (A ∪ C') := by
      refine hBC.trans (flatHull_minimal (isFlat_flatHull _) ?_)
      refine union_subset (subset_union_left.trans (subset_flatHull _)) ?_
      intro z hzC
      by_cases hzc : z = c
      · subst hzc
        have hsub : insert b (F : Set X) ⊆ A ∪ C' :=
          insert_subset (Or.inr (mem_insert b _))
            (hF_sub.trans (union_subset_union hA'A (subset_insert b _)))
        exact flatHull_mono hsub hc_in
      · exact subset_flatHull _ (Or.inr (mem_insert_of_mem b ⟨hzC, hzc⟩))
    have hdiff_eq : C' \ B' = (C \ B') \ {c} := by
      ext z
      simp only [C', mem_sdiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | ⟨hzC, hzc⟩, hzB'⟩
        · exact (hzB' hbB').elim
        · exact ⟨⟨hzC, hzB'⟩, hzc⟩
      · rintro ⟨⟨hzC, hzB'⟩, hzc⟩
        exact ⟨Or.inr ⟨hzC, hzc⟩, hzB'⟩
    have hdiff_lt : #(C' \ B' : Set X) < #(C \ B' : Set X) := by
      rw [hdiff_eq]
      exact mk_diff_singleton_lt ⟨hcC, hcB'⟩ (hC_fin.subset sdiff_subset)
    rw [hCB'] at hdiff_lt
    rcases Cardinal.lt_aleph0.mp (lt_trans hdiff_lt Cardinal.natCast_lt_aleph0) with ⟨k, hk⟩
    have hk_lt : k < n := by
      rw [hk] at hdiff_lt
      exact_mod_cast hdiff_lt
    exact Nat.find_min hSne hk_lt ⟨C', hC'_disj, hC'_card, hBC', hk⟩
  have hB_hull' : B ⊆ flatHull (A' ∪ C) := by
    have hEq : flatHull (A ∪ C) = flatHull (A' ∪ C) := by
      rw [← flatHull_union_flatHull_left A C, ← flatHull_union_flatHull_left A' C]
      congr 2
      exact Subset.antisymm (flatHull_minimal (isFlat_flatHull A') hA_hull) (flatHull_mono hA'A)
    rwa [← hEq]
  have hAB_hull' : A ∪ B ⊆ flatHull (A' ∪ C) :=
    union_subset (hA_hull.trans (flatHull_mono subset_union_left)) hB_hull'
  refine ⟨A', C, hA'A, hC_sub_B'.trans hB'B, hA_hull, hB_hull', ?_, hCcard⟩
  exact le_antisymm
    ((Cardinal.mk_le_mk_of_subset (union_subset_union_right A' hC_sub_B')).trans hA'B'_card.le)
    (rank_le_mk_of_subset_flatHull hAB_hull')

/-- Proposition 2.4.3 (Claims 2.4.4 & 2.4.5). -/
theorem exists_subsets_mk_eq_rank_and_relRank {κ : Cardinal.{u}} (hX : HasKExchange X κ)
    {A B : Set X} (hAB : rank (A ∪ B) ≤ κ) :
    ∃ A' B' : Set X, A' ⊆ A ∧ B' ⊆ B \ flatHull A ∧
      A ⊆ flatHull A' ∧ B ⊆ flatHull (A' ∪ B') ∧
      #(A' ∪ B' : Set X) = rank (A ∪ B) ∧ #B' = relRank A B := by
  by_cases hfin : relRank A B < ℵ₀
  · exact exists_subsets_mk_eq_rank_and_relRank_of_lt_aleph0 hX hAB hfin
  · classical
    push Not at hfin
    rcases exists_subsets_mk_eq_rank_union hX hAB with
      ⟨A'', B'', hA''A, hB''B, hA_hull, hB_hull, hA''B''_card⟩
    rcases exists_set_mk_eq_relRank A B with ⟨D, hBD, hDcard⟩
    have hD_inf : ℵ₀ ≤ #D := hDcard ▸ hfin
    have : Infinite D := Cardinal.infinite_iff.mpr hD_inf
    let imgF (F : Finset D) : Set X := Subtype.val '' (F : Set D)
    let BF (F : Finset D) : Set X := B'' ∩ flatHull (A ∪ imgF F)
    have hflatA'' : flatHull A'' = flatHull A :=
      Subset.antisymm (flatHull_mono hA''A) (flatHull_minimal (isFlat_flatHull A'') hA_hull)
    have hF_rel_lt : ∀ F : Finset D, relRank A'' (BF F) < ℵ₀ := by
      intro F
      calc relRank A'' (BF F)
          = relRank A (BF F) := by rw [← relRank_flatHull_left, hflatA'', relRank_flatHull_left]
        _ ≤ #(imgF F) := relRank_le_mk_of_subset inter_subset_right
        _ = #(F : Set D) := Cardinal.mk_image_eq Subtype.val_injective
        _ = (F.card : Cardinal.{u}) := by simp
        _ < ℵ₀ := Cardinal.natCast_lt_aleph0
    have hF_exists : ∀ F : Finset D,
        ∃ A' B' : Set X, A' ⊆ A'' ∧ B' ⊆ BF F \ flatHull A'' ∧
          A'' ⊆ flatHull A' ∧ BF F ⊆ flatHull (A' ∪ B') ∧
          #(A' ∪ B' : Set X) = rank (A'' ∪ BF F) ∧ #B' = relRank A'' (BF F) := by
      intro F
      have hle : rank (A'' ∪ BF F) ≤ κ :=
        (rank_mono (union_subset_union hA''A
          (inter_subset_left.trans (hB''B.trans sdiff_subset)))).trans hAB
      exact exists_subsets_mk_eq_rank_and_relRank_of_lt_aleph0 hX hle (hF_rel_lt F)
    choose A'F B'F hA'F_sub hB'F_sub hA''_hull hBF_hull _ hB'F_card using hF_exists
    let A' : Set X := ⋃ F : Finset D, A'F F
    let B' : Set X := ⋃ F : Finset D, B'F F
    have hA'_sub'' : A' ⊆ A'' := iUnion_subset hA'F_sub
    have hB'_sub'' : B' ⊆ B'' :=
      iUnion_subset fun F => (hB'F_sub F).trans (sdiff_subset.trans inter_subset_left)
    have hA''_hull' : A'' ⊆ flatHull A' :=
      (hA''_hull ∅).trans (flatHull_mono (subset_iUnion A'F ∅))
    have hA_hull' : A ⊆ flatHull A' :=
      hA_hull.trans (flatHull_minimal (isFlat_flatHull A') hA''_hull')
    have hB''_hull' : B'' ⊆ flatHull (A' ∪ B') := by
      intro b hb
      have hbD : b ∈ flatHull (A ∪ D) := hBD (hB''B hb).1
      rw [mem_flatHull_iff_exists_finset] at hbD
      rcases hbD with ⟨G, hG, hbG⟩
      let GD : Finset X := G.filter (· ∈ D)
      let F : Finset D := GD.attach.map
        ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      have hGF : (G : Set X) ⊆ A ∪ imgF F := by
        intro z hzG
        rcases hG hzG with hzA | hzD
        · exact Or.inl hzA
        · refine Or.inr ⟨⟨z, hzD⟩, ?_, rfl⟩
          simp only [Finset.mem_coe, F, GD, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_filter]
          exact ⟨z, ⟨hzG, hzD⟩, rfl⟩
      have hbF : b ∈ BF F := ⟨hb, flatHull_mono hGF hbG⟩
      exact flatHull_mono (union_subset_union (subset_iUnion A'F F) (subset_iUnion B'F F))
        (hBF_hull F hbF)
    have hB_hull' : B ⊆ flatHull (A' ∪ B') := by
      refine hB_hull.trans (flatHull_minimal (isFlat_flatHull _) ?_)
      exact union_subset (hA''_hull'.trans (flatHull_mono subset_union_left)) hB''_hull'
    have hAB_hull' : A ∪ B ⊆ flatHull (A' ∪ B') :=
      union_subset (hA_hull'.trans (flatHull_mono subset_union_left)) hB_hull'
    have hA'B'_card : #(A' ∪ B' : Set X) = rank (A ∪ B) :=
      le_antisymm
        ((Cardinal.mk_le_mk_of_subset
          (union_subset_union hA'_sub'' hB'_sub'')).trans hA''B''_card.le)
        (rank_le_mk_of_subset_flatHull hAB_hull')
    have hB'_card : #B' = relRank A B := by
      apply le_antisymm
      · calc #B' ≤ Cardinal.sum (fun F : Finset D => #(B'F F)) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : Finset D => (ℵ₀ : Cardinal.{u})) := by
              refine Cardinal.sum_le_sum _ _ fun F => ?_
              rw [hB'F_card F]
              exact (hF_rel_lt F).le
          _ = #(Finset D) * ℵ₀ := Cardinal.sum_const' (Finset D) ℵ₀
          _ = #D * ℵ₀ := by rw [Cardinal.mk_finset_of_infinite]
          _ = #D := Cardinal.mul_eq_left hD_inf hD_inf Cardinal.aleph0_ne_zero
          _ = relRank A B := hDcard
      · exact relRank_le_mk_of_subset
          (hB_hull'.trans (flatHull_mono (union_subset_union_left B' (hA'_sub''.trans hA''A))))
    exact ⟨A', B', hA'_sub''.trans hA''A, hB'_sub''.trans hB''B,
      hA_hull', hB_hull', hA'B'_card, hB'_card⟩

end Liner
