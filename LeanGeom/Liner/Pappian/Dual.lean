import LeanGeom.Liner.Pappian.Basic

/-!
# The Dual Pappus Axiom (Chapter 21, §21.8)

This file formalizes Section 21.8 of *Liner Geometry*:
* `HasDualPappus` (Def 21.8.1)
* `isPappian_iff_hasDualPappus_of_isProjective` (Thm 21.8.2)
-/

universe u

namespace Liner

open Cardinal

section Section21_8

variable {X : Type u} [Liner X]

/-- **Definition 21.8.1.** A liner `X` satisfies the *Dual Pappus Axiom* if for any six distinct
coplanar lines `A, B, C, A', B', C'` with
`((A ∩ B ∩ C) \ (A' ∪ B' ∪ C')).Nonempty` and `((A' ∩ B' ∩ C') \ (A ∪ B ∪ C)).Nonempty`, the
intersection
`flatHull ((A ∩ B') ∪ (A' ∩ B)) ∩ flatHull ((A ∩ C') ∪ (A' ∩ C)) ∩ flatHull ((B ∩ C') ∪ (B' ∩ C))`
is nonempty. -/
def HasDualPappus (X : Type u) [Liner X] : Prop :=
  ∀ (A B C A' B' C' : Set X),
    IsLine A → IsLine B → IsLine C → IsLine A' → IsLine B' → IsLine C' →
    A ≠ B → A ≠ C → A ≠ A' → A ≠ B' → A ≠ C' →
    B ≠ C → B ≠ A' → B ≠ B' → B ≠ C' →
    C ≠ A' → C ≠ B' → C ≠ C' →
    A' ≠ B' → A' ≠ C' → B' ≠ C' →
    rank (A ∪ B ∪ C ∪ A' ∪ B' ∪ C') ≤ 3 →
    ((A ∩ B ∩ C) \ (A' ∪ B' ∪ C')).Nonempty →
    ((A' ∩ B' ∩ C') \ (A ∪ B ∪ C)).Nonempty →
    (flatHull ((A ∩ B') ∪ (A' ∩ B)) ∩ flatHull ((A ∩ C') ∪ (A' ∩ C)) ∩
      flatHull ((B ∩ C') ∪ (B' ∩ C))).Nonempty

/-- **Theorem 21.8.2.** A projective liner `X` is Pappian if and only if `X` satisfies the Dual
Pappus Axiom. -/
theorem isPappian_iff_hasDualPappus_of_isProjective (hProj : IsProjective X) :
    IsPappian X ↔ HasDualPappus X := by
  constructor
  · intro hPap A B C A' B' C' hA hB hC hA' hB' hC'
      hAB hAC hAA' hAB' hAC' hBC hBA' hBB' hBC' hCA' hCB' hCC' hA'B' hA'C' hB'C'
      hcop ⟨b, ⟨⟨hbA, hbB⟩, hbC⟩, hb_not⟩ ⟨b', ⟨⟨hb'A', hb'B'⟩, hb'C'⟩, hb'_not⟩
    have hb_notA' : b ∉ A' := fun h => hb_not (Or.inl (Or.inl h))
    have hb_notB' : b ∉ B' := fun h => hb_not (Or.inl (Or.inr h))
    have hb_notC' : b ∉ C' := fun h => hb_not (Or.inr h)
    have hb'_notA : b' ∉ A := fun h => hb'_not (Or.inl (Or.inl h))
    have hb'_notB : b' ∉ B := fun h => hb'_not (Or.inl (Or.inr h))
    have hb'_notC : b' ∉ C := fun h => hb'_not (Or.inr h)
    let P : Set X := flatHull (A ∪ B ∪ C ∪ A' ∪ B' ∪ C')
    have hAP : A ⊆ P :=
      fun u hu => subset_flatHull _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hu)))))
    have hBP : B ⊆ P :=
      fun u hu => subset_flatHull _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hu)))))
    have hCP : C ⊆ P := fun u hu => subset_flatHull _ (Or.inl (Or.inl (Or.inl (Or.inr hu))))
    have hA'P : A' ⊆ P := fun u hu => subset_flatHull _ (Or.inl (Or.inl (Or.inr hu)))
    have hB'P : B' ⊆ P := fun u hu => subset_flatHull _ (Or.inl (Or.inr hu))
    have hC'P : C' ⊆ P := fun u hu => subset_flatHull _ (Or.inr hu)
    have hP : IsPlane P := by
      have hP1 : IsPlane (flatHull (insert b' A)) := isPlane_flatHull_insert hA hb'_notA
      have hsub : flatHull (insert b' A) ⊆ P :=
        flatHull_minimal (isFlat_flatHull _) (Set.insert_subset (hA'P hb'A') hAP)
      exact ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop)
        (by rw [← hP1.2]; exact rank_mono hsub)⟩
    have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
    obtain ⟨a, ha_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hA hC' hAP hC'P hAC'
    obtain ⟨c, hc_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hA hB' hAP hB'P hAB'
    obtain ⟨a', ha'_eq⟩ :=
      projective_inter_unique_of_subset_plane hProj hP hA' hB hA'P hBP hBA'.symm
    obtain ⟨c', hc'_eq⟩ :=
      projective_inter_unique_of_subset_plane hProj hP hA' hC hA'P hCP hCA'.symm
    obtain ⟨x, hx_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hB' hC hB'P hCP hCB'.symm
    obtain ⟨z, hz_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hB hC' hBP hC'P hBC'
    obtain ⟨o, ho_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hA hA' hAP hA'P hAA'
    have ha_mem : a ∈ A ∩ C' := ha_eq ▸ Set.mem_singleton a
    have hc_mem : c ∈ A ∩ B' := hc_eq ▸ Set.mem_singleton c
    have ha'_mem : a' ∈ A' ∩ B := ha'_eq ▸ Set.mem_singleton a'
    have hc'_mem : c' ∈ A' ∩ C := hc'_eq ▸ Set.mem_singleton c'
    have hx_mem : x ∈ B' ∩ C := hx_eq ▸ Set.mem_singleton x
    have hz_mem : z ∈ B ∩ C' := hz_eq ▸ Set.mem_singleton z
    have hconc : Concurrent A A' :=
      Concurrent.of_inter_nonempty_ne hA hA' hAA' ⟨o, ho_eq ▸ Set.mem_singleton o⟩
    have ha_notA' : a ∉ A' := fun haA' => by
      have hab' : a = b' := by
        by_contra hne
        exact hA'C' (hA'.eq_of_mem_two hC' haA' hb'A' ha_mem.2 hb'C' hne)
      exact hb'_notA (hab' ▸ ha_mem.1)
    have hc_notA' : c ∉ A' := fun hcA' => by
      have hcb' : c = b' := by
        by_contra hne
        exact hA'B' (hA'.eq_of_mem_two hB' hcA' hb'A' hc_mem.2 hb'B' hne)
      exact hb'_notA (hcb' ▸ hc_mem.1)
    have ha'_notA : a' ∉ A := fun ha'A => by
      have ha'b : a' = b := by
        by_contra hne
        exact hAB (hA.eq_of_mem_two hB ha'A hbA ha'_mem.2 hbB hne)
      exact hb_notA' (ha'b ▸ ha'_mem.1)
    have hc'_notA : c' ∉ A := fun hc'A => by
      have hc'b : c' = b := by
        by_contra hne
        exact hAC (hA.eq_of_mem_two hC hc'A hbA hc'_mem.2 hbC hne)
      exact hb_notA' (hc'b ▸ hc'_mem.1)
    have hab : a ≠ b := fun h => hb_notC' (h ▸ ha_mem.2)
    have hbc : b ≠ c := fun h => hb_notB' (h ▸ hc_mem.2)
    have hac : a ≠ c := fun h => by
      have hab' : a = b' := by
        by_contra hne
        exact hB'C' (hB'.eq_of_mem_two hC' (h ▸ hc_mem.2) hb'B' ha_mem.2 hb'C' hne)
      exact hb'_notA (hab' ▸ ha_mem.1)
    have ha'b' : a' ≠ b' := fun h => hb'_notB (h ▸ ha'_mem.2)
    have hb'c' : b' ≠ c' := fun h => hb'_notC (h ▸ hc'_mem.2)
    have ha'c' : a' ≠ c' := fun h => by
      have ha'b : a' = b := by
        by_contra hne
        exact hBC (hB.eq_of_mem_two hC ha'_mem.2 hbB (h ▸ hc'_mem.2) hbC hne)
      exact hb_notA' (ha'b ▸ ha'_mem.1)
    have hab'_eq : line a b' = C' := hC'.line_eq ha_mem.2 hb'C' (fun h => hb'_notA (h ▸ ha_mem.1))
    have ha'b_eq : line a' b = B := hB.line_eq ha'_mem.2 hbB (fun h => hb_notA' (h ▸ ha'_mem.1))
    have hbc'_eq : line b c' = C := hC.line_eq hbC hc'_mem.2 (fun h => hb_notA' (h ▸ hc'_mem.1))
    have hb'c_eq : line b' c = B' := hB'.line_eq hb'B' hc_mem.2 (fun h => hb'_notA (h ▸ hc_mem.1))
    have hac'_ne_a'c : line a c' ≠ line a' c := fun heq => by
      have hLeq : line a' c = A :=
        (line_eq_of_mem (heq ▸ refl_left a c') (refl_right a' c) hac).symm.trans
          (hA.line_eq ha_mem.1 hc_mem.1 hac)
      exact ha'_notA (hLeq ▸ refl_left a' c)
    obtain ⟨y, hy_eq⟩ := projective_inter_unique_of_subset_plane hProj hP
      ⟨a, c', fun h => ha_notA' (h ▸ hc'_mem.1), rfl⟩
      ⟨a', c, fun h => ha'_notA (h ▸ hc_mem.1), rfl⟩
      (hsubP (hAP ha_mem.1) (hA'P hc'_mem.1))
      (hsubP (hA'P ha'_mem.1) (hAP hc_mem.1))
      hac'_ne_a'c
    have hy_mem : y ∈ line a c' ∩ line a' c := hy_eq ▸ Set.mem_singleton y
    have hPap1 := hPap A A' hconc a b c a' b' c'
      ⟨ha_mem.1, ha_notA'⟩ ⟨hbA, hb_notA'⟩ ⟨hc_mem.1, hc_notA'⟩ hab hac hbc
      ⟨ha'_mem.1, ha'_notA⟩ ⟨hb'A', hb'_notA⟩ ⟨hc'_mem.1, hc'_notA⟩ ha'b' ha'c' hb'c'
    have hzx_ne : z ≠ x := fun h => by
      have hzb : z = b := by
        by_contra hne
        exact hBC (hB.eq_of_mem_two hC hz_mem.1 hbB (h ▸ hx_mem.2) hbC hne)
      exact hb_notC' (hzb ▸ hz_mem.2)
    have hT_eq : (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
        (line b c' ∩ line b' c) = {z, y, x} := by
      rw [hab'_eq, ha'b_eq, Set.inter_comm C' B, hz_eq, hy_eq,
        hbc'_eq, hb'c_eq, Set.inter_comm C B', hx_eq]
      ext u; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
    dsimp only at hPap1
    rw [hT_eq] at hPap1
    have hrk2 : rank ({z, y, x} : Set X) = 2 :=
      hPap1.resolve_left (rank_ne_zero_of_nonempty ⟨z, by simp⟩)
    obtain ⟨S, hSsub, hSmk⟩ := exists_set_mk_eq_rank ({z, y, x} : Set X)
    rw [hrk2] at hSmk
    obtain ⟨u, v, huv, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
      (le_of_eq hSmk.symm) (by rw [hSmk]; norm_num)
    rw [flatHull_pair] at hSsub
    have hy_zx : y ∈ line z x := by
      have h1 : line u v = line z x :=
        (line_eq_of_mem (hSsub (by simp)) (hSsub (by simp)) hzx_ne).symm
      exact h1 ▸ hSsub (by simp)
    refine ⟨y, ⟨?_, ?_⟩, ?_⟩
    · rw [hc_eq, ha'_eq, Set.singleton_union, flatHull_pair, line_comm]
      exact hy_mem.2
    · rw [ha_eq, hc'_eq, Set.singleton_union, flatHull_pair]
      exact hy_mem.1
    · rw [hz_eq, hx_eq, Set.singleton_union, flatHull_pair]
      exact hy_zx
  · intro hDual A A' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    have hA : IsLine A := hconc.1
    have hA' : IsLine A' := hconc.2.1
    have hAA' : A ≠ A' := fun h => ha.2 (h ▸ ha.1)
    let P : Set X := flatHull (A ∪ A')
    have hP : IsPlane P := hconc.isPlane_flatHull_union
    have hAP : A ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
    have hA'P : A' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
    have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
    have hne_cross : ∀ {u v : X}, u ∈ A \ A' → v ∈ A' \ A → u ≠ v :=
      fun hu hv h => hu.2 (h ▸ hv.1)
    let B : Set X := line a' b
    let C : Set X := line b c'
    let B' : Set X := line b' c
    let C' : Set X := line a b'
    have hB : IsLine B := ⟨a', b, (hne_cross hb ha').symm, rfl⟩
    have hC : IsLine C := ⟨b, c', hne_cross hb hc', rfl⟩
    have hB' : IsLine B' := ⟨b', c, (hne_cross hc hb').symm, rfl⟩
    have hC' : IsLine C' := ⟨a, b', hne_cross ha hb', rfl⟩
    have hBP : B ⊆ P := hsubP (hA'P ha'.1) (hAP hb.1)
    have hCP : C ⊆ P := hsubP (hAP hb.1) (hA'P hc'.1)
    have hB'P : B' ⊆ P := hsubP (hA'P hb'.1) (hAP hc.1)
    have hC'P : C' ⊆ P := hsubP (hAP ha.1) (hA'P hb'.1)
    have hAB : A ≠ B := fun h => ha'.2 (h ▸ refl_left a' b)
    have hAC : A ≠ C := fun h => hc'.2 (h ▸ refl_right b c')
    have hAB' : A ≠ B' := fun h => hb'.2 (h ▸ refl_left b' c)
    have hAC' : A ≠ C' := fun h => hb'.2 (h ▸ refl_right a b')
    have hBA' : B ≠ A' := fun h => hb.2 (h ▸ refl_right a' b)
    have hCA' : C ≠ A' := fun h => hb.2 (h ▸ refl_left b c')
    have hA'B' : A' ≠ B' := fun h => hc.2 (h ▸ refl_right b' c)
    have hA'C' : A' ≠ C' := fun h => ha.2 (h ▸ refl_left a b')
    have hBC : B ≠ C := fun h => by
      have ha'_in : a' ∈ C := by rw [← h]; exact refl_left a' b
      have hL'eq : C = A' :=
        (line_eq_of_mem ha'_in (refl_right b c') ha'c').symm.trans
          (hA'.line_eq ha'.1 hc'.1 ha'c')
      exact hb.2 (hL'eq ▸ refl_left b c')
    have hB'C' : B' ≠ C' := fun h => by
      have hc_in : c ∈ C' := by rw [← h]; exact refl_right b' c
      have hLeq : C' = A :=
        (line_eq_of_mem (refl_left a b') hc_in hac).symm.trans
          (hA.line_eq ha.1 hc.1 hac)
      exact hb'.2 (hLeq ▸ refl_right a b')
    have hBB' : B ≠ B' := fun h => by
      have hc_in : c ∈ B := by rw [h]; exact refl_right b' c
      have hLeq : B = A :=
        (line_eq_of_mem (refl_right a' b) hc_in hbc).symm.trans
          (hA.line_eq hb.1 hc.1 hbc)
      exact ha'.2 (hLeq ▸ refl_left a' b)
    have hBC' : B ≠ C' := fun h => by
      have ha_in : a ∈ B := by rw [h]; exact refl_left a b'
      have hLeq : B = A :=
        (line_eq_of_mem ha_in (refl_right a' b) hab).symm.trans
          (hA.line_eq ha.1 hb.1 hab)
      exact ha'.2 (hLeq ▸ refl_left a' b)
    have hCB' : C ≠ B' := fun h => by
      have hc_in : c ∈ C := by rw [h]; exact refl_right b' c
      have hLeq : C = A :=
        (line_eq_of_mem (refl_left b c') hc_in hbc).symm.trans
          (hA.line_eq hb.1 hc.1 hbc)
      exact hc'.2 (hLeq ▸ refl_right b c')
    have hCC' : C ≠ C' := fun h => by
      have ha_in : a ∈ C := by rw [h]; exact refl_left a b'
      have hLeq : C = A :=
        (line_eq_of_mem ha_in (refl_left b c') hab).symm.trans
          (hA.line_eq ha.1 hb.1 hab)
      exact hc'.2 (hLeq ▸ refl_right b c')
    have hcop : rank (A ∪ B ∪ C ∪ A' ∪ B' ∪ C') ≤ 3 := by
      rw [← hP.2]
      exact rank_mono (Set.union_subset (Set.union_subset (Set.union_subset
        (Set.union_subset (Set.union_subset hAP hBP) hCP) hA'P) hB'P) hC'P)
    have hb_in : b ∈ (A ∩ B ∩ C) \ (A' ∪ B' ∪ C') := by
      refine ⟨⟨⟨hb.1, refl_right a' b⟩, refl_left b c'⟩, ?_⟩
      rintro ((h | h) | h)
      · exact hb.2 h
      · exact hb'.2 ((by rw [← hA.line_eq hb.1 hc.1 hbc]; exact
          (line_eq_of_mem h (refl_right b' c) hbc).symm : B' = A) ▸ refl_left b' c)
      · exact hb'.2 ((by rw [← hA.line_eq ha.1 hb.1 hab]; exact
          (line_eq_of_mem (refl_left a b') h hab).symm : C' = A) ▸ refl_right a b')
    have hb'_in : b' ∈ (A' ∩ B' ∩ C') \ (A ∪ B ∪ C) := by
      refine ⟨⟨⟨hb'.1, refl_left b' c⟩, refl_right a b'⟩, ?_⟩
      rintro ((h | h) | h)
      · exact hb'.2 h
      · exact hb.2 ((by rw [← hA'.line_eq ha'.1 hb'.1 ha'b']; exact
          (line_eq_of_mem (refl_left a' b) h ha'b').symm : B = A') ▸ refl_right a' b)
      · exact hb.2 ((by rw [← hA'.line_eq hb'.1 hc'.1 hb'c']; exact
          (line_eq_of_mem h (refl_right b c') hb'c').symm : C = A') ▸ refl_left b c')
    have huniq_pt : ∀ {M N : Set X} {p : X}, IsLine M → IsLine N → M ≠ N → p ∈ M → p ∈ N →
        M ∩ N = {p} := fun hM hN hMN hpM hpN => by
      ext u; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨huM, huN⟩; by_contra hup; exact hMN (hM.eq_of_mem_two hN huM hpM huN hpN hup)
      · rintro rfl; exact ⟨hpM, hpN⟩
    have hAB'_eq : A ∩ B' = {c} := huniq_pt hA hB' hAB' hc.1 (refl_right b' c)
    have hA'B_eq : A' ∩ B = {a'} := huniq_pt hA' hB hBA'.symm ha'.1 (refl_left a' b)
    have hAC'_eq : A ∩ C' = {a} := huniq_pt hA hC' hAC' ha.1 (refl_left a b')
    have hA'C_eq : A' ∩ C = {c'} := huniq_pt hA' hC hCA'.symm hc'.1 (refl_right b c')
    obtain ⟨z, hz_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hB hC' hBP hC'P hBC'
    obtain ⟨x, hx_eq⟩ := projective_inter_unique_of_subset_plane hProj hP hB' hC hB'P hCP hCB'.symm
    have hac'_ne_a'c : line a c' ≠ line a' c := fun heq => by
      have hLeq : line a' c = A :=
        (line_eq_of_mem (heq ▸ refl_left a c') (refl_right a' c) hac).symm.trans
          (hA.line_eq ha.1 hc.1 hac)
      exact ha'.2 (hLeq ▸ refl_left a' c)
    obtain ⟨y, hy_eq⟩ := projective_inter_unique_of_subset_plane hProj hP
      ⟨a, c', hne_cross ha hc', rfl⟩ ⟨a', c, (hne_cross hc ha').symm, rfl⟩
      (hsubP (hAP ha.1) (hA'P hc'.1)) (hsubP (hA'P ha'.1) (hAP hc.1)) hac'_ne_a'c
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ :=
      hDual A B C A' B' C' hA hB hC hA' hB' hC'
        hAB hAC hAA' hAB' hAC' hBC hBA' hBB' hBC' hCA' hCB' hCC' hA'B' hA'C' hB'C'
        hcop ⟨b, hb_in⟩ ⟨b', hb'_in⟩
    rw [hAB'_eq, hA'B_eq, Set.singleton_union, flatHull_pair, line_comm] at hw1
    rw [hAC'_eq, hA'C_eq, Set.singleton_union, flatHull_pair] at hw2
    rw [hz_eq, hx_eq, Set.singleton_union, flatHull_pair] at hw3
    have hwy : w = y := Set.mem_singleton_iff.mp (hy_eq ▸ ⟨hw2, hw1⟩)
    have hy_zx : y ∈ line z x := hwy ▸ hw3
    have hzx_ne : z ≠ x := fun h => by
      have hz_mem : z ∈ B ∩ C' := hz_eq ▸ Set.mem_singleton z
      have hx_mem : x ∈ B' ∩ C := hx_eq ▸ Set.mem_singleton x
      have hzb : z = b := by
        by_contra hne
        exact hBC (hB.eq_of_mem_two hC hz_mem.1 (refl_right a' b) (h ▸ hx_mem.2)
          (refl_left b c') hne)
      exact hb_in.2 (Or.inr (hzb ▸ hz_mem.2))
    right
    have hT_eq : (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
        (line b c' ∩ line b' c) = {z, y, x} := by
      have h1 : line a b' ∩ line a' b = {z} := by rw [Set.inter_comm]; exact hz_eq
      have h2 : line b c' ∩ line b' c = {x} := by rw [Set.inter_comm]; exact hx_eq
      rw [h1, hy_eq, h2]
      ext u; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
    rw [hT_eq]
    have hfh : flatHull ({z, y, x} : Set X) = line z x :=
      Set.Subset.antisymm
        (flatHull_minimal (isFlat_line z x) (by
          rintro u (rfl | rfl | rfl)
          · exact refl_left u x
          · exact hy_zx
          · exact refl_right z u))
        (isFlat_flatHull _ z (subset_flatHull _ (by simp)) x (subset_flatHull _ (by simp)))
    rw [← rank_flatHull, hfh]
    exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨z, x, hzx_ne, rfl⟩).2

end Section21_8

end Liner
