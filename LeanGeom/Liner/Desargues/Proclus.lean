import LeanGeom.Liner.Desargues.Affine

/-!
# Desargues' Theorem for Proclus Liners (Chapter 10, §10.2)

This file proves Desargues' Theorem for Proclus weakly modular liners (Theorem 10.2.1)
and its corollary for proaffine regular liners (Corollary 10.2.3).

## Main results
* `Liner.claim_10_2_2`: disjointness of the vertices of two distinct planes spanned by
  points on three paraconcurrent lines.
* `Liner.desargues_proclus`: Desargues' Theorem for Proclus weakly modular liners
  (Theorem 10.2.1).
* `Liner.desargues_proaffine`: Desargues' Theorem for proaffine regular liners
  (Corollary 10.2.3).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Claim 10.2.2.** Under the hypotheses of Theorem 10.2.1, the vertices `a, b, c` lie
outside `flatHull {a', b', c'}` and `a', b', c'` lie outside `flatHull {a, b, c}`. -/
theorem claim_10_2_2 (hRank : IsRanked X)
    {A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))
    {a a' b b' c c' : X}
    (ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C)) (haa' : a ≠ a')
    (hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C)) (hbb' : b ≠ b')
    (hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B)) (hcc' : c ≠ c')
    (hP : IsPlane (flatHull ({a, b, c} : Set X)))
    (hQ : IsPlane (flatHull ({a', b', c'} : Set X)))
    (hPQ : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X)) :
    ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X) = ∅ ∧
      ({a', b', c'} : Set X) ∩ flatHull ({a, b, c} : Set X) = ∅ := by
  have hnot_mem : ∀ {L₁ L₂ L₃ : Set X}, AreParaconcurrent ({L₁, L₂, L₃} : Set (Set X)) →
      ∀ {u u' v v' w w' : X},
        u ∈ L₁ \ (L₂ ∪ L₃) → u' ∈ L₁ \ (L₂ ∪ L₃) → u ≠ u' →
        v ∈ L₂ \ (L₁ ∪ L₃) → v' ∈ L₂ \ (L₁ ∪ L₃) →
        w ∈ L₃ \ (L₁ ∪ L₂) → w' ∈ L₃ \ (L₁ ∪ L₂) →
        IsPlane (flatHull ({u, v, w} : Set X)) →
        IsPlane (flatHull ({u', v', w'} : Set X)) →
        flatHull ({u, v, w} : Set X) ≠ flatHull ({u', v', w'} : Set X) →
        u ∉ flatHull ({u', v', w'} : Set X) := by
    intro L₁ L₂ L₃ hp u u' v v' w w' hu hu' huu' hv hv' hw hw' hPl hQl hne huQ
    have hL₁ : IsLine L₁ := hp.isLine (by simp)
    have hL₂ : IsLine L₂ := hp.isLine (by simp)
    have hL₃ : IsLine L₃ := hp.isLine (by simp)
    have hL₁_sub : L₁ ⊆ flatHull ({u', v', w'} : Set X) := by
      rw [← hL₁.line_eq hu.1 hu'.1 huu']
      exact isFlat_flatHull _ u huQ u' (subset_flatHull _ (by simp))
    have hL₂_sub : L₂ ⊆ flatHull ({u', v', w'} : Set X) := by
      rcases hp with hpar | hconc
      · have h1 : L₂ ⊆ flatHull (insert v' L₁) := (hpar.2 L₂ (by simp) L₁ (by simp)).1 v' hv'.1
        exact h1.trans (flatHull_minimal (isFlat_flatHull _)
          (Set.insert_subset (subset_flatHull _ (by simp)) hL₁_sub))
      · obtain ⟨o, ho, _⟩ := hconc.2
        have ho₁ : o ∈ L₁ := ho L₁ (by simp)
        have ho₂ : o ∈ L₂ := ho L₂ (by simp)
        have hov' : o ≠ v' := fun h => hv'.2 (Or.inl (h ▸ ho₁))
        rw [← hL₂.line_eq ho₂ hv'.1 hov']
        exact isFlat_flatHull _ o (hL₁_sub ho₁) v' (subset_flatHull _ (by simp))
    have hL₃_sub : L₃ ⊆ flatHull ({u', v', w'} : Set X) := by
      rcases hp with hpar | hconc
      · have h1 : L₃ ⊆ flatHull (insert w' L₁) := (hpar.2 L₃ (by simp) L₁ (by simp)).1 w' hw'.1
        exact h1.trans (flatHull_minimal (isFlat_flatHull _)
          (Set.insert_subset (subset_flatHull _ (by simp)) hL₁_sub))
      · obtain ⟨o, ho, _⟩ := hconc.2
        have ho₁ : o ∈ L₁ := ho L₁ (by simp)
        have ho₃ : o ∈ L₃ := ho L₃ (by simp)
        have how' : o ≠ w' := fun h => hw'.2 (Or.inl (h ▸ ho₁))
        rw [← hL₃.line_eq ho₃ hw'.1 how']
        exact isFlat_flatHull _ o (hL₁_sub ho₁) w' (subset_flatHull _ (by simp))
    have hsub : flatHull ({u, v, w} : Set X) ⊆ flatHull ({u', v', w'} : Set X) :=
      flatHull_minimal (isFlat_flatHull _) (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact huQ
        · exact hL₂_sub hv.1
        · exact hL₃_sub hw.1)
    exact hne (hRank _ _ hPl.1 hQl.1 hsub (hPl.2.trans hQl.2.symm)
      (by rw [hPl.2]; exact Cardinal.ofNat_lt_aleph0))
  have hpara_BAC : AreParaconcurrent ({B, A, C} : Set (Set X)) := by
    have hset : ({B, A, C} : Set (Set X)) = {A, B, C} := by
      ext L; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hpara_CAB : AreParaconcurrent ({C, A, B} : Set (Set X)) := by
    have hset : ({C, A, B} : Set (Set X)) = {A, B, C} := by
      ext L; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hP_bac : flatHull ({b, a, c} : Set X) = flatHull ({a, b, c} : Set X) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hQ_bac : flatHull ({b', a', c'} : Set X) = flatHull ({a', b', c'} : Set X) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hP_cab : flatHull ({c, a, b} : Set X) = flatHull ({a, b, c} : Set X) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hQ_cab : flatHull ({c', a', b'} : Set X) = flatHull ({a', b', c'} : Set X) := by
    congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have haQ : a ∉ flatHull ({a', b', c'} : Set X) :=
    hnot_mem hpara ha ha' haa' hb hb' hc hc' hP hQ hPQ
  have hbQ : b ∉ flatHull ({a', b', c'} : Set X) := by
    rw [← hQ_bac]
    exact hnot_mem hpara_BAC hb hb' hbb' ha ha' (by rwa [Set.union_comm])
      (by rwa [Set.union_comm]) (hP_bac.symm ▸ hP) (hQ_bac.symm ▸ hQ) (by rwa [hP_bac, hQ_bac])
  have hcQ : c ∉ flatHull ({a', b', c'} : Set X) := by
    rw [← hQ_cab]
    exact hnot_mem hpara_CAB hc hc' hcc' (by rwa [Set.union_comm]) (by rwa [Set.union_comm])
      (by rwa [Set.union_comm]) (by rwa [Set.union_comm])
      (hP_cab.symm ▸ hP) (hQ_cab.symm ▸ hQ) (by rwa [hP_cab, hQ_cab])
  have ha'P : a' ∉ flatHull ({a, b, c} : Set X) :=
    hnot_mem hpara ha' ha haa'.symm hb' hb hc' hc hQ hP hPQ.symm
  have hb'P : b' ∉ flatHull ({a, b, c} : Set X) := by
    rw [← hP_bac]
    exact hnot_mem hpara_BAC hb' hb hbb'.symm ha' ha (by rwa [Set.union_comm])
      (by rwa [Set.union_comm]) (hQ_bac.symm ▸ hQ) (hP_bac.symm ▸ hP)
      (by rw [hP_bac, hQ_bac]; exact hPQ.symm)
  have hc'P : c' ∉ flatHull ({a, b, c} : Set X) := by
    rw [← hP_cab]
    exact hnot_mem hpara_CAB hc' hc hcc'.symm (by rwa [Set.union_comm]) (by rwa [Set.union_comm])
      (by rwa [Set.union_comm]) (by rwa [Set.union_comm])
      (hQ_cab.symm ▸ hQ) (hP_cab.symm ▸ hP) (by rw [hP_cab, hQ_cab]; exact hPQ.symm)
  constructor <;> apply Set.eq_empty_iff_forall_notMem.mpr <;> intro x hx
  · rcases hx with ⟨hx1, hx2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1
    rcases hx1 with rfl | rfl | rfl
    · exact haQ hx2
    · exact hbQ hx2
    · exact hcQ hx2
  · rcases hx with ⟨hx1, hx2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1
    rcases hx1 with rfl | rfl | rfl
    · exact ha'P hx2
    · exact hb'P hx2
    · exact hc'P hx2

/-- **Theorem 10.2.1.** Let `A, B, C` be three paraconcurrent lines in a Proclus weakly
modular liner `X`, and `a, a' ∈ A \ (B ∪ C)`, `b, b' ∈ B \ (A ∪ C)`, `c, c' ∈ C \ (A ∪ B)`
with `a ≠ a'`, `b ≠ b'`, `c ≠ c'`. If `flatHull {a, b, c}` and `flatHull {a', b', c'}` are
distinct planes, then
`T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')`
has `rank T = 0 ∨ rank T = 2`. -/
theorem desargues_proclus (hProclus : IsProclus X) (hWM : IsWeaklyModular X)
    {A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))
    {a a' b b' c c' : X}
    (ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C)) (haa' : a ≠ a')
    (hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C)) (hbb' : b ≠ b')
    (hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B)) (hcc' : c ≠ c')
    (hP : IsPlane (flatHull ({a, b, c} : Set X)))
    (hQ : IsPlane (flatHull ({a', b', c'} : Set X)))
    (hPQ : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X)) :
    let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
    rank T = 0 ∨ rank T = 2 := by
  intro T
  have hWM2 : IsRanked X ∧ ∀ P Q : Set X, IsPlane P → IsPlane Q → rank (P ∪ Q) = 4 →
      ∀ x : X, P ∩ Q ≠ {x} :=
    ((weaklyModular_char_tfae (X := X)).out 1 2).mp hWM
  obtain ⟨hRank, hPlaneInter⟩ := hWM2
  have h3rk : IsKRanked X 3 := hRank.isKRanked 3
  let P : Set X := flatHull ({a, b, c} : Set X)
  let Q : Set X := flatHull ({a', b', c'} : Set X)
  let L : Set X := P ∩ Q
  have hL_flat : IsFlat L := fun u hu v hv z hz =>
    ⟨hP.1 u hu.1 v hv.1 hz, hQ.1 u hu.2 v hv.2 hz⟩
  have hTL : T ⊆ L := by
    intro x hx
    rcases hx with (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩) | ⟨hx1, hx2⟩
    · exact ⟨hP.1 a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)) hx1,
        hQ.1 a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp)) hx2⟩
    · exact ⟨hP.1 b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hx1,
        hQ.1 b' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hx2⟩
    · exact ⟨hP.1 a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hx1,
        hQ.1 a' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hx2⟩
  by_cases hT_emp : T = ∅
  · left; rw [hT_emp, rank_empty]
  · right
    have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr hT_emp
    have hL_ne : L.Nonempty := hT_ne.mono hTL
    have ⟨hdisjP, hdisjQ⟩ :=
      claim_10_2_2 hRank hpara ha ha' haa' hb hb' hbb' hc hc' hcc' hP hQ hPQ
    have haQ : a ∉ Q := fun h => Set.notMem_empty a (hdisjP ▸ ⟨by simp, h⟩)
    have hbQ : b ∉ Q := fun h => Set.notMem_empty b (hdisjP ▸ ⟨by simp, h⟩)
    have hcQ : c ∉ Q := fun h => Set.notMem_empty c (hdisjP ▸ ⟨by simp, h⟩)
    have ha'P : a' ∉ P := fun h => Set.notMem_empty a' (hdisjQ ▸ ⟨by simp, h⟩)
    have hb'P : b' ∉ P := fun h => Set.notMem_empty b' (hdisjQ ▸ ⟨by simp, h⟩)
    have hc'P : c' ∉ P := fun h => Set.notMem_empty c' (hdisjQ ▸ ⟨by simp, h⟩)
    have hA : IsLine A := hpara.isLine (by simp)
    have hB : IsLine B := hpara.isLine (by simp)
    have hC : IsLine C := hpara.isLine (by simp)
    -- Show rank (P ∪ Q) = 4
    have hPQ_sub : P ∪ Q ⊆ flatHull (insert a' P) := by
      have hA_sub : A ⊆ flatHull (insert a' P) := by
        rw [← hA.line_eq ha.1 ha'.1 haa']
        exact isFlat_flatHull _ a
          (subset_flatHull _ (Set.mem_insert_of_mem _ (subset_flatHull _ (by simp))))
          a' (subset_flatHull _ (Set.mem_insert _ _))
      have hB_sub : B ⊆ flatHull (insert a' P) := by
        rcases hpara with hpar | hconc
        · exact ((hpar.2 B (by simp) A (by simp)).1 b hb.1).trans
            (flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
              (subset_flatHull _ (Set.mem_insert_of_mem _ (subset_flatHull _ (by simp)))) hA_sub))
        · obtain ⟨o, ho, _⟩ := hconc.2
          have hoA : o ∈ A := ho A (by simp)
          have hoB : o ∈ B := ho B (by simp)
          have hob : o ≠ b := fun h => hb.2 (Or.inl (h ▸ hoA))
          rw [← hB.line_eq hoB hb.1 hob]
          exact isFlat_flatHull _ o (hA_sub hoA) b
            (subset_flatHull _ (Set.mem_insert_of_mem _ (subset_flatHull _ (by simp))))
      have hC_sub : C ⊆ flatHull (insert a' P) := by
        rcases hpara with hpar | hconc
        · exact ((hpar.2 C (by simp) A (by simp)).1 c hc.1).trans
            (flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
              (subset_flatHull _ (Set.mem_insert_of_mem _ (subset_flatHull _ (by simp)))) hA_sub))
        · obtain ⟨o, ho, _⟩ := hconc.2
          have hoA : o ∈ A := ho A (by simp)
          have hoC : o ∈ C := ho C (by simp)
          have hoc : o ≠ c := fun h => hc.2 (Or.inl (h ▸ hoA))
          rw [← hC.line_eq hoC hc.1 hoc]
          exact isFlat_flatHull _ o (hA_sub hoA) c
            (subset_flatHull _ (Set.mem_insert_of_mem _ (subset_flatHull _ (by simp))))
      refine Set.union_subset (fun x hx => subset_flatHull _ (Set.mem_insert_of_mem _ hx)) ?_
      exact flatHull_minimal (isFlat_flatHull _) (by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact subset_flatHull _ (Set.mem_insert _ _)
        · exact hB_sub hb'.1
        · exact hC_sub hc'.1)
    have hPQ_le4 : rank (P ∪ Q) ≤ 4 := by
      have h1 : rank (insert a' P) ≤ 4 := by
        calc rank (insert a' P) = rank (P ∪ {a'}) := by rw [Set.union_singleton]
          _ ≤ rank P + relRank P (P ∪ {a'}) := rank_le_add_relRank P (P ∪ {a'})
          _ ≤ 3 + 1 := by
              rw [hP.2]
              have hrel : relRank P (P ∪ {a'}) ≤ 1 :=
                (relRank_le_mk_of_subset (C := {a'}) (subset_flatHull _)).trans_eq
                  (Cardinal.mk_singleton a')
              exact add_le_add le_rfl hrel
          _ = 4 := by norm_num
      calc rank (P ∪ Q) ≤ rank (flatHull (insert a' P)) := rank_mono hPQ_sub
        _ = rank (insert a' P) := rank_flatHull _
        _ ≤ 4 := h1
    have h3_lt_PQ : (3 : Cardinal.{u}) < rank (P ∪ Q) := by
      refine lt_of_le_of_ne (hP.2 ▸ rank_mono Set.subset_union_left) fun h => ?_
      have hEq : P = flatHull (P ∪ Q) :=
        hRank P (flatHull (P ∪ Q)) hP.1 (isFlat_flatHull _)
          (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
          (by rw [rank_flatHull (P ∪ Q), hP.2, h]) (by rw [hP.2]; exact Cardinal.ofNat_lt_aleph0)
      exact ha'P (hEq ▸ subset_flatHull _ (Set.mem_union_right _ (subset_flatHull _ (by simp))))
    have hPQ_rk4 : rank (P ∪ Q) = 4 := by
      have h1 : ((3 : ℕ) : Cardinal.{u}) < rank (P ∪ Q) := by
        simpa only [Nat.cast_ofNat] using h3_lt_PQ
      have h2 : rank (P ∪ Q) ≤ ((3 + 1 : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hPQ_le4
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using cardinal_eq_succ_of_lt_of_le h1 h2
    -- L = P ∩ Q is a line
    have hL_lt3 : rank L < 3 := by
      refine lt_of_le_of_ne (hP.2 ▸ rank_mono Set.inter_subset_left) fun h => ?_
      have hLP : L = P := hRank L P hL_flat hP.1 Set.inter_subset_left (h.trans hP.2.symm)
        (by rw [h]; exact Cardinal.ofNat_lt_aleph0)
      have hPQ_sub' : P ⊆ Q := hLP ▸ Set.inter_subset_right
      exact hPQ (hRank P Q hP.1 hQ.1 hPQ_sub' (hP.2.trans hQ.2.symm)
        (by rw [hP.2]; exact Cardinal.ofNat_lt_aleph0))
    have hL_two : ∃ u ∈ L, ∃ v ∈ L, u ≠ v := by
      obtain ⟨u, hu⟩ := hL_ne
      have hne_sing : L ≠ {u} := hPlaneInter P Q hP hQ hPQ_rk4 u
      have hnot_sub : ¬ L ⊆ {u} := fun h =>
        hne_sing (Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hu))
      obtain ⟨v, hvL, hvu⟩ := Set.not_subset.mp hnot_sub
      exact ⟨u, hu, v, hvL, fun h => hvu (h ▸ Set.mem_singleton u)⟩
    obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := hL_two
    have hL_ge2 : (2 : Cardinal.{u}) ≤ rank L := by
      have hline_sub : line u₀ v₀ ⊆ L := hL_flat u₀ hu₀ v₀ hv₀
      have hline_rk : rank (line u₀ v₀) = 2 :=
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u₀, v₀, huv₀, rfl⟩).2
      exact hline_rk ▸ rank_mono hline_sub
    have hL_rk2 : rank L = 2 := by
      have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank L := by simpa only [Nat.cast_ofNat] using hL_ge2
      have h2 : rank L < ((2 + 1 : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hL_lt3
      simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
    have hL_line : IsLine L := (isLine_iff_isFlat_and_rank_eq_two L).mpr ⟨hL_flat, hL_rk2⟩
    -- Helper: any intersection point of a side of abc with L
    -- lies in the corresponding side of a'b'c'
    have hside_mem : ∀ {L₁ L₂ : Set X}, L₁ ∈ ({A, B, C} : Set (Set X)) →
        L₂ ∈ ({A, B, C} : Set (Set X)) → L₁ ≠ L₂ →
        ∀ {u u' v v' : X}, u ∈ L₁ → u' ∈ L₁ → v ∈ L₂ → v' ∈ L₂ → u ≠ v → u' ≠ v' →
        u ∈ P → v ∈ P → u' ∈ Q → v' ∈ Q → u ∉ Q → u' ∉ P →
        ∀ x ∈ line u v ∩ L, x ∈ line u' v' := by
      intro L₁ L₂ hL₁m hL₂m hL₁₂ u u' v v' hu₁ hu'₁ hv₂ hv'₂ huv hu'v' huP hvP hu'Q hv'Q huQ' hu'P'
        x ⟨hxuv, hxL⟩
      have hPl12_rk : rank (flatHull (L₁ ∪ L₂)) = 3 := by
        rw [rank_flatHull]
        exact hpara.rank_union_eq_three h3rk hL₁m hL₂m hL₁₂
      have hPl12_Q : flatHull (L₁ ∪ L₂) ∩ Q = line u' v' := by
        let J : Set X := flatHull (L₁ ∪ L₂) ∩ Q
        have hJ_flat : IsFlat J := fun r hr s hs t ht =>
          ⟨isFlat_flatHull _ r hr.1 s hs.1 ht, hQ.1 r hr.2 s hs.2 ht⟩
        have hsub : line u' v' ⊆ J := fun t ht =>
          ⟨isFlat_flatHull _ u' (subset_flatHull _ (Set.mem_union_left _ hu'₁))
            v' (subset_flatHull _ (Set.mem_union_right _ hv'₂)) ht, hQ.1 u' hu'Q v' hv'Q ht⟩
        have hJ_ne : J ≠ flatHull (L₁ ∪ L₂) := fun h =>
          huQ' ((h.symm ▸ subset_flatHull _ (Set.mem_union_left _ hu₁) : u ∈ J).2)
        have hJ_lt3 : rank J < 3 :=
          lt_of_le_of_ne (hPl12_rk ▸ rank_mono Set.inter_subset_left) fun h =>
            hJ_ne (hRank J _ hJ_flat (isFlat_flatHull _) Set.inter_subset_left
              (h.trans hPl12_rk.symm) (by rw [h]; exact Cardinal.ofNat_lt_aleph0))
        have hline_rk : rank (line u' v') = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u', v', hu'v', rfl⟩).2
        have hJ_rk2 : rank J = 2 := by
          have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank J := by
            rw [Nat.cast_ofNat, ← hline_rk]; exact rank_mono hsub
          have h2 : rank J < ((2 + 1 : ℕ) : Cardinal.{u}) := by
            simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hJ_lt3
          simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
        exact (hRank (line u' v') J (isFlat_line u' v') hJ_flat hsub
          (hline_rk.trans hJ_rk2.symm)
          (by rw [hline_rk]; exact Cardinal.ofNat_lt_aleph0)).symm
      have hx_in : x ∈ flatHull (L₁ ∪ L₂) :=
        isFlat_flatHull _ u (subset_flatHull _ (Set.mem_union_left _ hu₁))
          v (subset_flatHull _ (Set.mem_union_right _ hv₂)) hxuv
      exact hPl12_Q ▸ ⟨hx_in, hxL.2⟩
    -- Distinctness of A, B, C and of a, b, c and a', b', c'
    have hAB : A ≠ B := fun h => ha.2 (Or.inl (h ▸ ha.1))
    have hAC : A ≠ C := fun h => ha.2 (Or.inr (h ▸ ha.1))
    have hBC : B ≠ C := fun h => hb.2 (Or.inr (h ▸ hb.1))
    have hab_ne : a ≠ b := fun h => ha.2 (Or.inl (h ▸ hb.1))
    have hbc_ne : b ≠ c := fun h => hb.2 (Or.inr (h ▸ hc.1))
    have hac_ne : a ≠ c := fun h => ha.2 (Or.inr (h ▸ hc.1))
    have ha'b'_ne : a' ≠ b' := fun h => ha'.2 (Or.inl (h ▸ hb'.1))
    have hb'c'_ne : b' ≠ c' := fun h => hb'.2 (Or.inr (h ▸ hc'.1))
    have ha'c'_ne : a' ≠ c' := fun h => ha'.2 (Or.inr (h ▸ hc'.1))
    -- Triangle non-collinearity in P
    have hc_not_ab : c ∉ line a b := fun h => by
      have hP_sub : P ⊆ line a b := flatHull_minimal (isFlat_line a b) (by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact pair_subset_line z b (by simp)
        · exact pair_subset_line a z (by simp)
        · exact h)
      have h3le2 : (3 : Cardinal.{u}) ≤ 2 := by
        calc (3 : Cardinal.{u}) = rank P := hP.2.symm
          _ ≤ rank (line a b) := rank_mono hP_sub
          _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab_ne, rfl⟩).2
      exact not_lt_of_ge h3le2 (by norm_num)
    -- By Proclus, at least two sides of triangle abc meet L
    have htwo_meet : ∃ x ∈ T, ∃ y ∈ T, x ≠ y := by
      by_cases habL : (line a b ∩ L).Nonempty
      · obtain ⟨x, hxab, hxL⟩ := habL
        have hxT : x ∈ T := Or.inl (Or.inl ⟨hxab, hside_mem (by simp) (by simp) hAB ha.1 ha'.1
          hb.1 hb'.1 hab_ne ha'b'_ne (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
          (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) haQ ha'P x ⟨hxab, hxL⟩⟩)
        by_cases hbcL : (line b c ∩ L).Nonempty
        · obtain ⟨y, hxbc, hyL⟩ := hbcL
          have hyT : y ∈ T := Or.inl (Or.inr ⟨hxbc, hside_mem (by simp) (by simp) hBC hb.1 hb'.1
            hc.1 hc'.1 hbc_ne hb'c'_ne (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
            (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hbQ hb'P y ⟨hxbc, hyL⟩⟩)
          have hxy : x ≠ y := fun h => by
            subst h
            have hxb : x = b := by
              by_contra hne
              have hEq : line a b = line b c :=
                IsLine.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩
                  (pair_subset_line a b (by simp)) hxab
                  (pair_subset_line b c (by simp)) hxbc (Ne.symm hne)
              exact hc_not_ab (hEq ▸ pair_subset_line b c (by simp))
            exact hbQ (hxb ▸ hxL.2)
          exact ⟨x, hxT, y, hyT, hxy⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hbcL
          have hacL : (line a c ∩ L).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have hpar1 : line b c ∈ parallelLines P L c :=
              line_mem_parallelLines hP (subset_flatHull _ (by simp))
                (subset_flatHull _ (by simp)) hbc_ne hbcL
            have hpar2 : line a c ∈ parallelLines P L c :=
              line_mem_parallelLines hP (subset_flatHull _ (by simp))
                (subset_flatHull _ (by simp)) hac_ne hemp
            have hEq : line b c = line a c :=
              hProclus P L hP hL_line Set.inter_subset_left c
                ⟨subset_flatHull _ (by simp), fun h => hcQ h.2⟩ hpar1 hpar2
            have ha_bc : a ∈ line b c := hEq ▸ pair_subset_line a c (by simp)
            have hEq2 : line a b = line b c :=
              IsLine.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩
                (pair_subset_line a b (by simp)) (pair_subset_line a b (by simp))
                ha_bc (pair_subset_line b c (by simp)) hab_ne
            exact hc_not_ab (hEq2 ▸ pair_subset_line b c (by simp))
          obtain ⟨y, hxac, hyL⟩ := hacL
          have hyT : y ∈ T := Or.inr ⟨hxac, hside_mem (by simp) (by simp) hAC ha.1 ha'.1
            hc.1 hc'.1 hac_ne ha'c'_ne (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
            (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) haQ ha'P y ⟨hxac, hyL⟩⟩
          have hxy : x ≠ y := fun h => by
            subst h
            have hxa : x = a := by
              by_contra hne
              have hEq : line a b = line a c :=
                IsLine.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ⟨a, c, hac_ne, rfl⟩
                  (pair_subset_line a b (by simp)) hxab
                  (pair_subset_line a c (by simp)) hxac (Ne.symm hne)
              exact hc_not_ab (hEq ▸ pair_subset_line a c (by simp))
            exact haQ (hxa ▸ hxL.2)
          exact ⟨x, hxT, y, hyT, hxy⟩
      · rw [Set.not_nonempty_iff_eq_empty] at habL
        -- line a b is parallel to L, so both line b c and line a c meet L
        have hbcL : (line b c ∩ L).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hpar1 : line a b ∈ parallelLines P L b :=
            line_mem_parallelLines hP (subset_flatHull _ (by simp))
              (subset_flatHull _ (by simp)) hab_ne habL
          have hpar2 : line c b ∈ parallelLines P L b :=
            line_mem_parallelLines hP (subset_flatHull _ (by simp))
              (subset_flatHull _ (by simp)) hbc_ne.symm (by rwa [line_comm])
          have hEq : line a b = line c b :=
            hProclus P L hP hL_line Set.inter_subset_left b
              ⟨subset_flatHull _ (by simp), fun h => hbQ h.2⟩ hpar1 hpar2
          exact hc_not_ab (hEq ▸ pair_subset_line c b (by simp))
        have hacL : (line a c ∩ L).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hpar1 : line b a ∈ parallelLines P L a :=
            line_mem_parallelLines hP (subset_flatHull _ (by simp))
              (subset_flatHull _ (by simp)) hab_ne.symm (by rwa [line_comm])
          have hpar2 : line c a ∈ parallelLines P L a :=
            line_mem_parallelLines hP (subset_flatHull _ (by simp))
              (subset_flatHull _ (by simp)) hac_ne.symm (by rwa [line_comm])
          have hEq : line b a = line c a :=
            hProclus P L hP hL_line Set.inter_subset_left a
              ⟨subset_flatHull _ (by simp), fun h => haQ h.2⟩ hpar1 hpar2
          exact hc_not_ab (line_comm b a ▸ hEq ▸ pair_subset_line c a (by simp))
        obtain ⟨x, hxbc, hxL⟩ := hbcL
        obtain ⟨y, hyac, hyL⟩ := hacL
        have hxT : x ∈ T := Or.inl (Or.inr ⟨hxbc, hside_mem (by simp) (by simp) hBC hb.1 hb'.1
          hc.1 hc'.1 hbc_ne hb'c'_ne (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
          (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hbQ hb'P x ⟨hxbc, hxL⟩⟩)
        have hyT : y ∈ T := Or.inr ⟨hyac, hside_mem (by simp) (by simp) hAC ha.1 ha'.1
          hc.1 hc'.1 hac_ne ha'c'_ne (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
          (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) haQ ha'P y ⟨hyac, hyL⟩⟩
        have hxy : x ≠ y := fun h => by
          subst h
          have hxc : x = c := by
            by_contra hne
            have hEq : line b c = line a c :=
              IsLine.eq_of_mem_two ⟨b, c, hbc_ne, rfl⟩ ⟨a, c, hac_ne, rfl⟩
                (pair_subset_line b c (by simp)) hxbc
                (pair_subset_line a c (by simp)) hyac (Ne.symm hne)
            have ha_bc : a ∈ line b c := hEq ▸ pair_subset_line a c (by simp)
            have hEq2 : line a b = line b c :=
              IsLine.eq_of_mem_two ⟨a, b, hab_ne, rfl⟩ ⟨b, c, hbc_ne, rfl⟩
                (pair_subset_line a b (by simp)) (pair_subset_line a b (by simp))
                ha_bc (pair_subset_line b c (by simp)) hab_ne
            exact hc_not_ab (hEq2 ▸ pair_subset_line b c (by simp))
          exact hcQ (hxc ▸ hxL.2)
        exact ⟨x, hxT, y, hyT, hxy⟩
    obtain ⟨x, hxT, y, hyT, hxy⟩ := htwo_meet
    have hT_le2 : rank T ≤ 2 := hL_rk2 ▸ rank_mono hTL
    have hT_ge2 : (2 : Cardinal.{u}) ≤ rank T := by
      have hpair_sub : ({x, y} : Set X) ⊆ T :=
        Set.insert_subset hxT (Set.singleton_subset_iff.mpr hyT)
      have hpair_rk : rank ({x, y} : Set X) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2
      exact hpair_rk ▸ rank_mono hpair_sub
    exact le_antisymm hT_le2 hT_ge2

/-- **Corollary 10.2.3.** Desargues' Theorem for proaffine regular liners. -/
theorem desargues_proaffine (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B C : Set X} (hpara : AreParaconcurrent ({A, B, C} : Set (Set X)))
    {a a' b b' c c' : X}
    (ha : a ∈ A \ (B ∪ C)) (ha' : a' ∈ A \ (B ∪ C)) (haa' : a ≠ a')
    (hb : b ∈ B \ (A ∪ C)) (hb' : b' ∈ B \ (A ∪ C)) (hbb' : b ≠ b')
    (hc : c ∈ C \ (A ∪ B)) (hc' : c' ∈ C \ (A ∪ B)) (hcc' : c ≠ c')
    (hP : IsPlane (flatHull ({a, b, c} : Set X)))
    (hQ : IsPlane (flatHull ({a', b', c'} : Set X)))
    (hPQ : flatHull ({a, b, c} : Set X) ≠ flatHull ({a', b', c'} : Set X)) :
    let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
    rank T = 0 ∨ rank T = 2 := by
  have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have hProclus : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
  have hWM : IsWeaklyModular X :=
    ((weaklyModular_char_tfae (X := X)).out 3 1).mp (And.intro hRank hW)
  exact desargues_proclus hProclus hWM hpara ha ha' haa' hb hb' hbb' hc hc' hcc' hP hQ hPQ

end Liner
