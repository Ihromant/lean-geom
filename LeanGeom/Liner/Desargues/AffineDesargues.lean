import LeanGeom.Liner.Desargues.Basic

/-!
# Desarguesian Affine Liners (Chapter 10, §10.5)

This file defines the Affine Desargues Axiom (ADA) and proves Prażmowska's characterization
that an affine liner is Desarguesian if and only if it satisfies ADA (Theorem 10.5.1).

## Main definitions
* `Liner.HasAffineDesargues`: the Affine Desargues Axiom (ADA) (§10.5).

## Main results
* `Liner.hasAffineDesargues_of_isDesarguesian`: Lemma 10.5.2.
* `Liner.hasAffineDesargues_iff_parallel_of_isKRanked_three`: Lemma 10.5.3.
* `Liner.lemma_10_5_4_in_plane` / `Liner.lemma_10_5_4`: Lemma 10.5.4.
* `Liner.isDesarguesian_of_isAffine_hasAffineDesargues`: Lemma 10.5.5.
* `Liner.isDesarguesian_iff_hasAffineDesargues_of_isAffine`: Theorem 10.5.1 (Prażmowska).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Affine Desargues Axiom (ADA)** (§10.5): for every plane `P ⊆ X` and centrally
perspective triangles `a b c` and `a' b' c'` in `P`, if `line a b ∩ line a' b' = ∅` and
`line b c ∩ line b' c' = ∅`, then `line a c ∩ line a' c' = ∅`. -/
def HasAffineDesargues (X : Type u) [Liner X] : Prop :=
  ∀ (P : Set X), IsPlane P →
    ∀ (a b c a' b' c' : X),
      a ∈ P → b ∈ P → c ∈ P → a' ∈ P → b' ∈ P → c' ∈ P →
      AreCentrallyPerspective a b c a' b' c' →
      line a b ∩ line a' b' = ∅ →
      line b c ∩ line b' c' = ∅ →
      line a c ∩ line a' c' = ∅

/-- **Lemma 10.5.2.** Every Desarguesian liner `X` satisfies the Affine Desargues Axiom. -/
theorem hasAffineDesargues_of_isDesarguesian (hDes : IsDesarguesian X) :
    HasAffineDesargues X := by
  intro P hP a b c a' b' c' ha hb hc ha' hb' hc' hpersp hab hbc
  obtain ⟨o, ho⟩ := hpersp
  have hdisj : DisjointTriangles a b c a' b' c' := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x ⟨hx1, hx2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl
    · rcases hx2 with rfl | rfl | rfl
      · exact not_mem_of_inter_eq_empty hab
          (pair_subset_line x b (Set.mem_insert x _))
          (pair_subset_line x b' (Set.mem_insert x _))
      · exact not_mem_of_inter_eq_empty hab
          (pair_subset_line x b (Set.mem_insert x _))
          (pair_subset_line a' x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
      · exact ho.2.2.2.2.2.2.2.2.2.1 (by rw [ho.2.2.2.2.2.2.2.1])
    · rcases hx2 with rfl | rfl | rfl
      · exact not_mem_of_inter_eq_empty hab
          (pair_subset_line a x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
          (pair_subset_line x b' (Set.mem_insert x _))
      · exact not_mem_of_inter_eq_empty hab
          (pair_subset_line a x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
          (pair_subset_line a' x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
      · exact not_mem_of_inter_eq_empty hbc
          (pair_subset_line x c (Set.mem_insert x _))
          (pair_subset_line b' x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
    · rcases hx2 with rfl | rfl | rfl
      · exact ho.2.2.2.2.2.2.2.2.2.1 (by rw [ho.2.2.2.2.2.1])
      · exact not_mem_of_inter_eq_empty hbc
          (pair_subset_line b x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
          (pair_subset_line x c' (Set.mem_insert x _))
      · exact not_mem_of_inter_eq_empty hbc
          (pair_subset_line b x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
          (pair_subset_line b' x (Set.mem_insert_of_mem _ (Set.mem_singleton x)))
  have hrk := hDes P hP a b c a' b' c' ha hb hc ha' hb' hc' hdisj ⟨o, ho⟩
  change rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 0 ∨
    rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 2 at hrk
  rw [hab, hbc, Set.empty_union, Set.empty_union] at hrk
  have hac_ne : line a c ≠ line a' c' := fun h => by
    have haa' : a ≠ a' := fun heq =>
      not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (heq ▸ by simp)
    have hA : line o a = line a a' :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
    have hEq : line o a = line a c := by
      rw [hA]
      exact line_eq_of_mem (pair_subset_line a c (by simp))
        (h ▸ pair_subset_line a' c' (by simp)) haa'
    exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o a (by simp))
  have hsubsing : (line a c ∩ line a' c').Subsingleton := fun u hu v hv => by
    by_contra huv
    exact hac_ne (IsLine.eq_of_mem_two ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
      hu.1 hv.1 hu.2 hv.2 huv)
  rcases hrk with h0 | h2
  · by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact rank_ne_zero_of_nonempty ⟨x, hx⟩ h0
  · exfalso
    have hle1 : rank (line a c ∩ line a' c') ≤ 1 :=
      (rank_le_mk _).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsubsing)
    have h2le1 : (2 : Cardinal.{u}) ≤ 1 := h2 ▸ hle1
    exact not_lt_of_ge h2le1 (by norm_num)

/-- **Lemma 10.5.3.** In a 3-ranked liner `X`, `HasAffineDesargues X` holds if and only if
for any coplanar concurrent lines `A, B, C` and triangles `a b c`, `a' b' c'` with
`a, a' ∈ A \ (B ∪ C)`, `b, b' ∈ B \ (A ∪ C)`, `c, c' ∈ C \ (A ∪ B)`,
`line a b ∥ line a' b'` and `line b c ∥ line b' c'` imply `line a c ∥ line a' c'`. -/
theorem hasAffineDesargues_iff_parallel_of_isKRanked_three (h3rk : IsKRanked X 3) :
    HasAffineDesargues X ↔
      ∀ (P A B C : Set X), IsPlane P → AreConcurrent ({A, B, C} : Set (Set X)) →
        A ⊆ P → B ⊆ P → C ⊆ P →
        ∀ (a a' b b' c c' : X),
          a ∈ A \ (B ∪ C) → a' ∈ A \ (B ∪ C) →
          b ∈ B \ (A ∪ C) → b' ∈ B \ (A ∪ C) →
          c ∈ C \ (A ∪ B) → c' ∈ C \ (A ∪ B) →
          IsTriangle a b c → IsTriangle a' b' c' →
          IsParallel (line a b) (line a' b') →
          IsParallel (line b c) (line b' c') →
          IsParallel (line a c) (line a' c') := by
  constructor
  · intro hADA P A B C hP hconc hAP hBP hCP a a' b b' c c' ha ha' hb hb' hc hc'
      hT1 hT2 hab hbc
    have hA : IsLine A := hconc.1 A (by simp)
    have hB : IsLine B := hconc.1 B (by simp)
    have hC : IsLine C := hconc.1 C (by simp)
    obtain ⟨o, ho, _⟩ := hconc.2
    have hoA : o ∈ A := ho A (by simp)
    have hoB : o ∈ B := ho B (by simp)
    have hoC : o ∈ C := ho C (by simp)
    have hAB : A ≠ B := fun h => ha.2 (Or.inl (h ▸ ha.1))
    have hAC : A ≠ C := fun h => ha.2 (Or.inr (h ▸ ha.1))
    have hBC : B ≠ C := fun h => hb.2 (Or.inr (h ▸ hb.1))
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
          hA.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ ha.1 ha'.1
            (pair_subset_line a b (by simp)) (hab_eq ▸ pair_subset_line a' b (by simp)) hne
        exact hb.2 (Or.inl (hEq ▸ pair_subset_line a b (by simp)))
      have hcc' : c = c' := by
        by_contra hne
        have hEq : C = line b c :=
          hC.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ hc.1 hc'.1
            (pair_subset_line b c (by simp)) (hbc_eq ▸ pair_subset_line b c' (by simp)) hne
        exact hb.2 (Or.inr (hEq ▸ pair_subset_line b c (by simp)))
      subst haa' hcc'
      exact isParallel_refl _
    · have hab_disj : line a b ∩ line a' b' = ∅ := by
        by_contra hne
        have hab_eq : line a b = line a' b' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp hab
        have hEq : B = line a b :=
          hB.eq_of_mem_two ⟨a, b, hT1.ne_ab, rfl⟩ hb.1 hb'.1
            (pair_subset_line a b (by simp)) (hab_eq ▸ pair_subset_line a' b' (by simp)) hbb'
        exact ha.2 (Or.inl (hEq ▸ pair_subset_line a b (by simp)))
      have hbc_disj : line b c ∩ line b' c' = ∅ := by
        by_contra hne
        have hbc_eq : line b c = line b' c' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b' c')
            (Set.nonempty_iff_ne_empty.mpr hne)).mp hbc
        have hEq : B = line b c :=
          hB.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ hb.1 hb'.1
            (pair_subset_line b c (by simp)) (hbc_eq ▸ pair_subset_line b' c' (by simp)) hbb'
        exact hc.2 (Or.inr (hEq ▸ pair_subset_line b c (by simp)))
      have hOA : line o a = A := hA.line_eq hoA ha.1 (fun h => ha.2 (Or.inl (h ▸ hoB)))
      have hOA' : line o a' = A := hA.line_eq hoA ha'.1 (fun h => ha'.2 (Or.inl (h ▸ hoB)))
      have hOB : line o b = B := hB.line_eq hoB hb.1 (fun h => hb.2 (Or.inl (h ▸ hoA)))
      have hOB' : line o b' = B := hB.line_eq hoB hb'.1 (fun h => hb'.2 (Or.inl (h ▸ hoA)))
      have hOC : line o c = C := hC.line_eq hoC hc.1 (fun h => hc.2 (Or.inl (h ▸ hoA)))
      have hOC' : line o c' = C := hC.line_eq hoC hc'.1 (fun h => hc'.2 (Or.inl (h ▸ hoA)))
      have hpersp : AreCentrallyPerspective a b c a' b' c' :=
        ⟨o, hT1, hT2, hOA ▸ hA, hOB ▸ hB, hOC ▸ hC,
          hOA.trans hOA'.symm, hOB.trans hOB'.symm, hOC.trans hOC'.symm,
          by rw [hOA, hOB]; exact hAB, by rw [hOA, hOC]; exact hAC,
          by rw [hOB, hOC]; exact hBC⟩
      have hac_disj : line a c ∩ line a' c' = ∅ :=
        hADA P hP a b c a' b' c' (hAP ha.1) (hBP hb.1) (hCP hc.1)
          (hAP ha'.1) (hBP hb'.1) (hCP hc'.1) hpersp hab_disj hbc_disj
      have hle3 : rank (line a c ∪ line a' c') ≤ 3 :=
        hP.2 ▸ rank_mono (Set.union_subset (hP.1 _ (hAP ha.1) _ (hCP hc.1))
          (hP.1 _ (hAP ha'.1) _ (hCP hc'.1)))
      exact (isParallel_lines_iff h3rk ⟨a, c, hT1.ne_ac, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩).mpr
        ⟨hle3, Or.inr hac_disj⟩
  · intro h P hP a b c a' b' c' ha hb hc ha' hb' hc' hpersp hab hbc
    obtain ⟨o, ho⟩ := hpersp
    let A := line o a
    let B := line o b
    let C := line o c
    have hAB : A ≠ B := ho.2.2.2.2.2.2.2.2.1
    have hAC : A ≠ C := ho.2.2.2.2.2.2.2.2.2.1
    have hBC : B ≠ C := ho.2.2.2.2.2.2.2.2.2.2
    have hconc : AreConcurrent ({A, B, C} : Set (Set X)) := by
      refine ⟨?_, o, ?_, ?_⟩
      · intro L hL
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
        rcases hL with rfl | rfl | rfl
        · exact ho.2.2.1
        · exact ho.2.2.2.1
        · exact ho.2.2.2.2.1
      · intro L hL
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
        rcases hL with rfl | rfl | rfl <;> exact pair_subset_line _ _ (by simp)
      · intro x hx
        by_contra hxo
        exact hAB (ho.2.2.1.eq_of_mem_two ho.2.2.2.1 (hx A (by simp))
          (pair_subset_line o a (by simp)) (hx B (by simp))
          (pair_subset_line o b (by simp)) hxo)
    have haa' : a ≠ a' := fun heq =>
      not_mem_of_inter_eq_empty hab
        (pair_subset_line a b (Set.mem_insert a _))
        (heq ▸ pair_subset_line a' b' (Set.mem_insert a' _))
    have hA_aa' : A = line a a' :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
    have hoP : o ∈ P := hP.1 a ha a' ha' (hA_aa' ▸ pair_subset_line o a (by simp))
    have hAP : A ⊆ P := hP.1 o hoP a ha
    have hBP : B ⊆ P := hP.1 o hoP b hb
    have hCP : C ⊆ P := hP.1 o hoP c hc
    have hmem_diff : ∀ {L₁ L₂ : Set X} {u : X}, IsLine L₁ → IsLine L₂ → L₁ ≠ L₂ →
        o ∈ L₁ → o ∈ L₂ → u ∈ L₁ → o ≠ u → u ∉ L₂ := fun hL₁ hL₂ hne ho₁ ho₂ hu₁ hou hu₂ =>
      hne (hL₁.eq_of_mem_two hL₂ ho₁ hu₁ ho₂ hu₂ hou)
    have haA : a ∈ A \ (B ∪ C) := ⟨pair_subset_line o a (by simp), by
      rintro (h1 | h1)
      · exact hmem_diff ho.2.2.1 ho.2.2.2.1 hAB (pair_subset_line o a (by simp))
          (pair_subset_line o b (by simp)) (pair_subset_line o a (by simp)) ho.ne_oa h1
      · exact hmem_diff ho.2.2.1 ho.2.2.2.2.1 hAC (pair_subset_line o a (by simp))
          (pair_subset_line o c (by simp)) (pair_subset_line o a (by simp)) ho.ne_oa h1⟩
    have ha'A_mem : a' ∈ A := by
      change a' ∈ line o a; rw [ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)
    have ha'A : a' ∈ A \ (B ∪ C) := ⟨ha'A_mem, by
      rintro (h1 | h1)
      · exact hmem_diff ho.2.2.1 ho.2.2.2.1 hAB (pair_subset_line o a (by simp))
          (pair_subset_line o b (by simp)) ha'A_mem ho.ne_oa' h1
      · exact hmem_diff ho.2.2.1 ho.2.2.2.2.1 hAC (pair_subset_line o a (by simp))
          (pair_subset_line o c (by simp)) ha'A_mem ho.ne_oa' h1⟩
    have hbB : b ∈ B \ (A ∪ C) := ⟨pair_subset_line o b (by simp), by
      rintro (h1 | h1)
      · exact hmem_diff ho.2.2.2.1 ho.2.2.1 hAB.symm (pair_subset_line o b (by simp))
          (pair_subset_line o a (by simp)) (pair_subset_line o b (by simp)) ho.ne_ob h1
      · exact hmem_diff ho.2.2.2.1 ho.2.2.2.2.1 hBC (pair_subset_line o b (by simp))
          (pair_subset_line o c (by simp)) (pair_subset_line o b (by simp)) ho.ne_ob h1⟩
    have hb'B_mem : b' ∈ B := by
      change b' ∈ line o b; rw [ho.2.2.2.2.2.2.1]; exact pair_subset_line o b' (by simp)
    have hb'B : b' ∈ B \ (A ∪ C) := ⟨hb'B_mem, by
      rintro (h1 | h1)
      · exact hmem_diff ho.2.2.2.1 ho.2.2.1 hAB.symm (pair_subset_line o b (by simp))
          (pair_subset_line o a (by simp)) hb'B_mem ho.ne_ob' h1
      · exact hmem_diff ho.2.2.2.1 ho.2.2.2.2.1 hBC (pair_subset_line o b (by simp))
          (pair_subset_line o c (by simp)) hb'B_mem ho.ne_ob' h1⟩
    have hcC : c ∈ C \ (A ∪ B) := ⟨pair_subset_line o c (by simp), by
      rintro (h1 | h1)
      · exact hmem_diff ho.2.2.2.2.1 ho.2.2.1 hAC.symm (pair_subset_line o c (by simp))
          (pair_subset_line o a (by simp)) (pair_subset_line o c (by simp)) ho.ne_oc h1
      · exact hmem_diff ho.2.2.2.2.1 ho.2.2.2.1 hBC.symm (pair_subset_line o c (by simp))
          (pair_subset_line o b (by simp)) (pair_subset_line o c (by simp)) ho.ne_oc h1⟩
    have hc'C_mem : c' ∈ C := by
      change c' ∈ line o c; rw [ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp)
    have hc'C : c' ∈ C \ (A ∪ B) := ⟨hc'C_mem, by
      rintro (h1 | h1)
      · exact hmem_diff ho.2.2.2.2.1 ho.2.2.1 hAC.symm (pair_subset_line o c (by simp))
          (pair_subset_line o a (by simp)) hc'C_mem ho.ne_oc' h1
      · exact hmem_diff ho.2.2.2.2.1 ho.2.2.2.1 hBC.symm (pair_subset_line o c (by simp))
          (pair_subset_line o b (by simp)) hc'C_mem ho.ne_oc' h1⟩
    have hab_par : IsParallel (line a b) (line a' b') :=
      (isParallel_lines_iff h3rk ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a', b', ho.2.1.ne_ab, rfl⟩).mpr
        ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 a ha b hb) (hP.1 a' ha' b' hb')), Or.inr hab⟩
    have hbc_par : IsParallel (line b c) (line b' c') :=
      (isParallel_lines_iff h3rk ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩).mpr
        ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 b hb c hc) (hP.1 b' hb' c' hc')), Or.inr hbc⟩
    have hac_par : IsParallel (line a c) (line a' c') :=
      h P A B C hP hconc hAP hBP hCP a a' b b' c c' haA ha'A hbB hb'B hcC hc'C
        ho.1 ho.2.1 hab_par hbc_par
    by_contra hne
    have hac_eq : line a c = line a' c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a' c')
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hac_par
    have hEq : A = line a c :=
      ho.2.2.1.eq_of_mem_two ⟨a, c, ho.1.ne_ac, rfl⟩ haA.1 ha'A.1
        (pair_subset_line a c (by simp)) (hac_eq ▸ pair_subset_line a' c' (by simp)) haa'
    exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o a (by simp))

/-- Helper: in an affine liner, if `o, a, b, a', b'` satisfy `line o a = line o a'`,
`line o b = line o b'`, `line o a ≠ line o b`, `a ≠ a'`, `b ≠ b'`, and
`(line a b ∩ line a' b').Nonempty`, then `X` is 4-long (hence Playfair and regular). -/
private lemma isLong_four_of_isAffine_inter_nonempty (hAff : IsAffine X)
    {o a b a' b' : X} (hOA : line o a = line o a') (hOB : line o b = line o b')
    (hAB : line o a ≠ line o b) (hoa : o ≠ a) (hoa' : o ≠ a') (haa' : a ≠ a')
    (hob : o ≠ b) (hob' : o ≠ b') (hbb' : b ≠ b')
    (hinter : (line a b ∩ line a' b').Nonempty) : IsLong X 4 := by
  obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isAffine hAff
  have h3le : (3 : Cardinal.{u}) ≤ μ := by
    have hsub : ({o, a, a'} : Set X) ⊆ line o a := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact pair_subset_line z a (by simp)
      · exact pair_subset_line o z (by simp)
      · rw [hOA]; exact pair_subset_line o z (by simp)
    calc (3 : Cardinal.{u}) = #({o, a, a'} : Set X) := (mk_triple_eq_three hoa hoa' haa').symm
      _ ≤ #(line o a) := Cardinal.mk_le_mk_of_subset hsub
      _ = μ := h2μ.mk_line_pair hoa
  have hne3 : μ ≠ 3 := by
    intro hμ3
    have hOB_eq : line o b = {o, b, b'} := by
      have hsub : ({o, b, b'} : Set X) ⊆ line o b := by
        intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact pair_subset_line z b (by simp)
        · exact pair_subset_line o z (by simp)
        · rw [hOB]; exact pair_subset_line o z (by simp)
      by_contra hne
      obtain ⟨z, hzL, hznot⟩ := Set.not_subset.mp (fun h => hne (Set.Subset.antisymm h hsub))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hznot
      have h4 : (4 : Cardinal.{u}) ≤ 3 := by
        calc (4 : Cardinal.{u}) = #({z, o, b, b'} : Set X) :=
              (mk_quad_eq_four hznot.1 hznot.2.1 hznot.2.2 hob hob' hbb').symm
          _ ≤ #(line o b) := Cardinal.mk_le_mk_of_subset (Set.insert_subset hzL hsub)
          _ = 3 := hμ3 ▸ h2μ.mk_line_pair hob
      exact not_lt_of_ge h4 (by norm_num)
    have ha'_not_ab : a' ∉ line a b := fun h => by
      have hEq : line o a = line a b := by
        have h1 : line a a' = line a b := line_eq_of_mem (pair_subset_line a b (by simp)) h haa'
        have h2 : line o a = line a a' :=
          (line_eq_of_mem (pair_subset_line o a (by simp))
            (hOA ▸ pair_subset_line o a' (by simp)) haa').symm
        exact h2.trans h1
      have hb_oa : b ∈ line o a := hEq ▸ pair_subset_line a b (by simp)
      exact hAB (line_eq_of_mem (pair_subset_line o a (by simp)) hb_oa hob).symm
    obtain ⟨u, huB, hu_iff⟩ := hAff b a o a'
      ⟨by rw [line_comm, hOA]; exact pair_subset_line o a' (by simp), by rwa [line_comm]⟩
    have hu_disj : line u a' ∩ line b a = ∅ := (hu_iff u huB).mp rfl
    rw [line_comm, hOB_eq] at huB
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huB
    rcases huB with hu | hu | hu
    · rw [hu] at hu_disj
      have hmem : a ∈ line o a' ∩ line b a :=
        ⟨hOA ▸ pair_subset_line o a (by simp), pair_subset_line b a (by simp)⟩
      exact Set.notMem_empty a (hu_disj ▸ hmem)
    · rw [hu] at hu_disj
      have hmem : b ∈ line b a' ∩ line b a :=
        ⟨pair_subset_line b a' (by simp), pair_subset_line b a (by simp)⟩
      exact Set.notMem_empty b (hu_disj ▸ hmem)
    · rw [hu] at hu_disj
      obtain ⟨x, hx1, hx2⟩ := hinter
      rw [line_comm a b] at hx1
      rw [line_comm a' b'] at hx2
      exact Set.notMem_empty x (hu_disj ▸ ⟨hx2, hx1⟩)
  have h3lt : (3 : Cardinal.{u}) < μ := lt_of_le_of_ne h3le hne3.symm
  intro L hL
  rw [h2μ.mk_line hL]
  exact (by norm_num : (4 : Cardinal.{u}) ≤ 3 + 1).trans (Cardinal.add_one_le_of_lt h3lt)

/-- **Lemma 10.5.4 (in-plane version).** Let `X` be an affine liner satisfying `HasAffineDesargues`,
`P` a plane in `X`, and `a b c`, `a' b' c'` centrally perspective triangles in `P` such that
`line a c ∩ line a' c' = ∅` and `line a b ∩ line a' b' = {x}`. Then there exists `y : X`
such that `line b c ∩ line b' c' = {y}` and `IsSubparallel (line x y) (line a c)`. -/
theorem lemma_10_5_4_in_plane (hAff : IsAffine X) (hADA : HasAffineDesargues X)
    {P : Set X} (hP : IsPlane P) {a b c a' b' c' x : X}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (ha' : a' ∈ P) (hb' : b' ∈ P) (hc' : c' ∈ P)
    (hpersp : AreCentrallyPerspective a b c a' b' c')
    (hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :
    ∃ y : X, line b c ∩ line b' c' = {y} ∧ IsSubparallel (line x y) (line a c) := by
  obtain ⟨o, ho⟩ := hpersp
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hac
      (pair_subset_line a c (Set.mem_insert a _))
      (h ▸ pair_subset_line a' c' (Set.mem_insert a' _))
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hac
      (pair_subset_line a c (Set.mem_insert_of_mem _ (Set.mem_singleton c)))
      (h ▸ pair_subset_line a' c' (Set.mem_insert_of_mem _ (Set.mem_singleton c')))
  have hx_mem : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  by_cases hbb' : b = b'
  · subst hbb'
    have hxb : x = b := by
      have hb_in : b ∈ ({x} : Set X) :=
        hab ▸ ⟨pair_subset_line a b (by simp), pair_subset_line a' b (by simp)⟩
      exact (Set.mem_singleton_iff.mp hb_in).symm
    have hbc_ne : line b c ≠ line b c' := fun h => by
      have hC_cc' : line o c = line c c' :=
        (line_eq_of_mem (pair_subset_line o c (by simp))
          (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)) hcc').symm
      have hEq : line o c = line b c := by
        rw [hC_cc']
        exact line_eq_of_mem (pair_subset_line b c (by simp))
          (h ▸ pair_subset_line b c' (by simp)) hcc'
      exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o c (by simp))
    refine ⟨b, ?_, ?_⟩
    · apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨⟨pair_subset_line b c (by simp), pair_subset_line b c' (by simp)⟩, fun z hz => ?_⟩
      by_contra hzb
      exact hbc_ne (IsLine.eq_of_mem_two ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b, c', ho.2.1.ne_bc, rfl⟩
        hz.1 (pair_subset_line b c (by simp)) hz.2 (pair_subset_line b c' (by simp)) hzb)
    · rw [hxb, line_self]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
  · -- Non-degenerate case b ≠ b'
    have h4 : IsLong X 4 :=
      isLong_four_of_isAffine_inter_nonempty hAff ho.2.2.2.2.2.1 ho.2.2.2.2.2.2.1
        ho.2.2.2.2.2.2.2.2.1 ho.ne_oa ho.ne_oa' haa' ho.ne_ob ho.ne_ob' hbb'
        ⟨x, hx_mem⟩
    obtain ⟨hPlay, hReg⟩ := isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff
    have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
    have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
    have h3rk : IsKRanked X 3 := hRank.isKRanked 3
    -- Show line b c ∩ line b' c' is a singleton {y}
    have hbc_ne_emp : (line b c ∩ line b' c').Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hpersp_swap : AreCentrallyPerspective a c b a' c' b' :=
        ⟨o, by
            have hset : ({a, c, b} : Set X) = {a, b, c} := by
              ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            change rank ({a, c, b} : Set X) = 3; rw [hset]; exact ho.1,
          by
            have hset : ({a', c', b'} : Set X) = {a', b', c'} := by
              ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            change rank ({a', c', b'} : Set X) = 3; rw [hset]; exact ho.2.1,
          ho.2.2.1, ho.2.2.2.2.1, ho.2.2.2.1,
          ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.1,
          ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.symm⟩
      have hab_emp := hADA P hP a c b a' c' b' ha hc hb ha' hc' hb' hpersp_swap hac
        (by rw [line_comm c b, line_comm c' b']; exact hemp)
      exact Set.notMem_empty x (hab_emp ▸ hx_mem)
    obtain ⟨y, hybc, hyb'c'⟩ := hbc_ne_emp
    have hbc_ne : line b c ≠ line b' c' := fun h => by
      have hC_cc' : line o c = line c c' :=
        (line_eq_of_mem (pair_subset_line o c (by simp))
          (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)) hcc').symm
      have hEq : line o c = line b c := by
        rw [hC_cc']
        exact line_eq_of_mem (pair_subset_line b c (by simp))
          (h ▸ pair_subset_line b' c' (by simp)) hcc'
      exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o c (by simp))
    have hy_eq : line b c ∩ line b' c' = {y} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨⟨hybc, hyb'c'⟩, fun z hz => ?_⟩
      by_contra hzy
      exact hbc_ne (IsLine.eq_of_mem_two ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩
        hz.1 hybc hz.2 hyb'c' hzy)
    -- Construct b'' ∈ line o b with line a b'' ∩ line a' b' = ∅
    have ha_not_a'b' : a ∉ line a' b' := fun h => by
      have hA_aa' : line o a = line a a' :=
        (line_eq_of_mem (pair_subset_line o a (by simp))
          (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
      have hEq : line o a = line a' b' := by
        rw [hA_aa']; exact line_eq_of_mem h (pair_subset_line a' b' (by simp)) haa'
      exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o a (by simp))
    obtain ⟨b'', hb''B, hb''_iff⟩ := hAff b' a' o a
      ⟨by rw [line_comm, ← ho.2.2.2.2.2.1]; exact pair_subset_line o a (by simp),
        by rwa [line_comm]⟩
    have hab''_disj : line a b'' ∩ line a' b' = ∅ := by
      rw [line_comm a b'', line_comm a' b']
      exact (hb''_iff b'' hb''B).mp rfl
    rw [line_comm, ← ho.2.2.2.2.2.2.1] at hb''B
    have hb''_ne_o : b'' ≠ o := fun h => by
      subst h
      have ha_in : a' ∈ line a b'' ∩ line a' b' :=
        ⟨by rw [line_comm, ho.2.2.2.2.2.1]; exact pair_subset_line b'' a' (by simp),
          pair_subset_line a' b' (by simp)⟩
      exact Set.notMem_empty a' (hab''_disj ▸ ha_in)
    have hb''_ne_b : b'' ≠ b := fun h =>
      Set.notMem_empty x (hab''_disj ▸ ⟨h ▸ hx_mem.1, hx_mem.2⟩)
    have hb''_ne_b' : b'' ≠ b' := fun h =>
      Set.notMem_empty b' (hab''_disj ▸ ⟨h ▸ pair_subset_line a b'' (by simp),
        pair_subset_line a' b' (by simp)⟩)
    -- Helpers for membership in A, B, C and P
    let A := line o a
    let B := line o b
    let C := line o c
    have hAB : A ≠ B := ho.2.2.2.2.2.2.2.2.1
    have hAC : A ≠ C := ho.2.2.2.2.2.2.2.2.2.1
    have hBC : B ≠ C := ho.2.2.2.2.2.2.2.2.2.2
    have hA_aa' : A = line a a' :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
    have hoP : o ∈ P := hP.1 a ha a' ha' (hA_aa' ▸ pair_subset_line o a (by simp))
    have hb''P : b'' ∈ P := hP.1 o hoP b hb hb''B
    have hxP : x ∈ P := hP.1 a ha b hb hx_mem.1
    have hyP : y ∈ P := hP.1 b hb c hc hybc
    have hmem_diff : ∀ {L₁ L₂ : Set X} {u : X}, IsLine L₁ → IsLine L₂ → L₁ ≠ L₂ →
        o ∈ L₁ → o ∈ L₂ → u ∈ L₁ → o ≠ u → u ∉ L₂ := fun hL₁ hL₂ hne ho₁ ho₂ hu₁ hou hu₂ =>
      hne (hL₁.eq_of_mem_two hL₂ ho₁ hu₁ ho₂ hu₂ hou)
    have hb''_not_ac : b'' ∉ line a c := fun h => by
      have hab''_ne : a ≠ b'' := fun heq =>
        hmem_diff ho.2.2.1 ho.2.2.2.1 hAB (pair_subset_line o a (by simp))
          (pair_subset_line o b (by simp)) (pair_subset_line o a (by simp)) ho.ne_oa
          (heq ▸ hb''B)
      have h1 : line a b'' = line a c :=
        line_eq_of_mem (pair_subset_line a c (by simp)) h hab''_ne
      have hpar1 : IsParallel (line a' b') (line a c) := by
        rw [← h1]
        exact (isParallel_lines_iff h3rk ⟨a', b', ho.2.1.ne_ab, rfl⟩
          ⟨a, b'', hab''_ne, rfl⟩).mpr
          ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 a' ha' b' hb') (hP.1 a ha b'' hb''P)),
            Or.inr (Set.inter_comm _ _ ▸ hab''_disj)⟩
      have hpar2 : IsParallel (line a c) (line a' c') :=
        (isParallel_lines_iff h3rk ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩).mpr
          ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 a ha c hc) (hP.1 a' ha' c' hc')), Or.inr hac⟩
      have hpar3 : IsParallel (line a' b') (line a' c') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular (isProaffine_of_isAffine hAff) hReg
          ⟨a', b', ho.2.1.ne_ab, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
          hpar1 hpar2
      have hEq : line a' b' = line a' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b') (isFlat_line a' c')
          ⟨a', pair_subset_line a' b' (by simp), pair_subset_line a' c' (by simp)⟩).mp hpar3
      exact ho.2.1.not_mem_line_ab (hEq ▸ pair_subset_line a' c' (by simp))
    have hT_acb'' : IsTriangle a c b'' := by
      have hpl := isPlane_flatHull_insert ⟨a, c, ho.1.ne_ac, rfl⟩ hb''_not_ac
      rw [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
      have hset : ({b'', a, c} : Set X) = {a, c, b''} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      change rank ({a, c, b''} : Set X) = 3
      rw [← rank_flatHull, ← hset]
      exact hpl.2
    -- Apply ADA to (c, a, b'') and (c', a', b') to get line c b'' ∩ line c' b' = ∅
    have hpersp_cab'' : AreCentrallyPerspective c a b'' c' a' b' := by
      have hT1 : IsTriangle c a b'' := by
        have hset : ({c, a, b''} : Set X) = {a, c, b''} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({c, a, b''} : Set X) = 3; rw [hset]; exact hT_acb''
      have hT2 : IsTriangle c' a' b' := by
        have hset : ({c', a', b'} : Set X) = {a', b', c'} := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({c', a', b'} : Set X) = 3; rw [hset]; exact ho.2.1
      have hOB'' : line o b'' = B :=
        line_eq_of_mem (pair_subset_line o b (by simp)) hb''B hb''_ne_o.symm
      exact ⟨o, hT1, hT2, ho.2.2.2.2.1, ho.2.2.1, hOB'' ▸ ho.2.2.2.1,
        ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.1, hOB''.trans ho.2.2.2.2.2.2.1,
        hAC.symm, by rw [hOB'']; exact hBC.symm, by rw [hOB'']; exact hAB⟩
    have hb''c_disj : line c b'' ∩ line c' b' = ∅ :=
      hADA P hP c a b'' c' a' b' hc ha hb''P hc' ha' hb' hpersp_cab''
        (by rw [line_comm c a, line_comm c' a']; exact hac) hab''_disj
    -- Now apply ADA to triangles (a, b'', c) and (x, b', y) perspective from b!
    have hbx : b ≠ x := fun h => by
      have hb_a'b' : b ∈ line a' b' := h ▸ hx_mem.2
      have hB_bb' : B = line b b' :=
        (line_eq_of_mem (pair_subset_line o b (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
      have hEq : B = line a' b' := by
        rw [hB_bb']; exact line_eq_of_mem hb_a'b' (pair_subset_line a' b' (by simp)) hbb'
      exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o b (by simp))
    have hby : b ≠ y := fun h => by
      have hb_b'c' : b ∈ line b' c' := h ▸ hyb'c'
      have hB_bb' : B = line b b' :=
        (line_eq_of_mem (pair_subset_line o b (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
      have hEq : B = line b' c' := by
        rw [hB_bb']; exact line_eq_of_mem hb_b'c' (pair_subset_line b' c' (by simp)) hbb'
      exact ho.o_not_mem_b'c' (hEq ▸ pair_subset_line o b (by simp))
    have hxb' : x ≠ b' := fun h => by
      have hb'_ab : b' ∈ line a b := h ▸ hx_mem.1
      have hB_bb' : B = line b b' :=
        (line_eq_of_mem (pair_subset_line o b (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
      have hEq : B = line a b := by
        rw [hB_bb']; exact line_eq_of_mem (pair_subset_line a b (by simp)) hb'_ab hbb'
      exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o b (by simp))
    have hyb' : y ≠ b' := fun h => by
      have hb'_bc : b' ∈ line b c := h ▸ hybc
      have hB_bb' : B = line b b' :=
        (line_eq_of_mem (pair_subset_line o b (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
      have hEq : B = line b c := by
        rw [hB_bb']; exact line_eq_of_mem (pair_subset_line b c (by simp)) hb'_bc hbb'
      exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o b (by simp))
    have hxy : x ≠ y := fun h => by
      have hEq : line a b = line b c :=
        IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨b, c, ho.1.ne_bc, rfl⟩
          hx_mem.1 (pair_subset_line a b (by simp)) (h ▸ hybc)
          (pair_subset_line b c (by simp)) hbx.symm
      exact ho.1.not_mem_line_ab (hEq ▸ pair_subset_line b c (by simp))
    have hba_eq_bx : line b a = line b x :=
      (line_eq_of_mem (pair_subset_line b a (by simp)) (line_comm a b ▸ hx_mem.1) hbx).symm
    have hbc_eq_by : line b c = line b y :=
      (line_eq_of_mem (pair_subset_line b c (by simp)) hybc hby).symm
    have hbb''_eq_bb' : line b b'' = line b b' := by
      have h1 : line b b'' = B :=
        line_eq_of_mem (pair_subset_line o b (by simp)) hb''B hb''_ne_b.symm
      have h2 : line b b' = B :=
        line_eq_of_mem (pair_subset_line o b (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb'
      exact h1.trans h2.symm
    have hxb'_eq : line x b' = line a' b' :=
      line_eq_of_mem hx_mem.2 (pair_subset_line a' b' (by simp)) hxb'
    have hyb'_eq : line b' y = line b' c' :=
      line_eq_of_mem (pair_subset_line b' c' (by simp)) hyb'c' hyb'.symm
    have hT_xb'y : IsTriangle x b' y := by
      have hy_not_xb' : y ∉ line x b' := fun h => by
        rw [hxb'_eq] at h
        have hEq : line a' b' = line b' c' :=
          IsLine.eq_of_mem_two ⟨a', b', ho.2.1.ne_ab, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩
            h (pair_subset_line a' b' (by simp)) hyb'c' (pair_subset_line b' c' (by simp)) hyb'
        exact ho.2.1.not_mem_line_ab (hEq ▸ pair_subset_line b' c' (by simp))
      have hpl := isPlane_flatHull_insert ⟨x, b', hxb', rfl⟩ hy_not_xb'
      rw [← flatHull_pair x b', flatHull_insert_flatHull] at hpl
      have hset : ({y, x, b'} : Set X) = {x, b', y} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      change rank ({x, b', y} : Set X) = 3
      rw [← rank_flatHull, ← hset]
      exact hpl.2
    have hT_ab''c : IsTriangle a b'' c := by
      have hset : ({a, b'', c} : Set X) = {a, c, b''} := by
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      change rank ({a, b'', c} : Set X) = 3; rw [hset]; exact hT_acb''
    have hpersp_b : AreCentrallyPerspective a b'' c x b' y := by
      refine ⟨b, hT_ab''c, hT_xb'y, ⟨b, a, ho.1.ne_ab.symm, rfl⟩,
        ⟨b, b'', hb''_ne_b.symm, rfl⟩, ⟨b, c, ho.1.ne_bc, rfl⟩,
        hba_eq_bx, hbb''_eq_bb', hbc_eq_by, ?_, ?_, ?_⟩
      · intro h
        have hb''_ab : b'' ∈ line a b := line_comm b a ▸ h ▸ pair_subset_line b b'' (by simp)
        have hEq : B = line a b :=
          (line_eq_of_mem (pair_subset_line o b (by simp)) hb''B hb''_ne_b.symm).symm.trans
            (line_eq_of_mem (pair_subset_line a b (by simp)) hb''_ab hb''_ne_b.symm)
        exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o b (by simp))
      · intro h
        exact ho.1.not_mem_line_ab (line_comm b a ▸ h ▸ pair_subset_line b c (by simp))
      · intro h
        have hb''_bc : b'' ∈ line b c := h ▸ pair_subset_line b b'' (by simp)
        have hEq : B = line b c :=
          (line_eq_of_mem (pair_subset_line o b (by simp)) hb''B hb''_ne_b.symm).symm.trans
            (line_eq_of_mem (pair_subset_line b c (by simp)) hb''_bc hb''_ne_b.symm)
        exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o b (by simp))
    have hac_xy_disj : line a c ∩ line x y = ∅ :=
      hADA P hP a b'' c x b' y ha hb''P hc hxP hb' hyP hpersp_b
        (hxb'_eq ▸ hab''_disj)
        (by rw [hyb'_eq, line_comm b'' c, line_comm b' c']; exact hb''c_disj)
    have hpar_xy_ac : IsParallel (line x y) (line a c) :=
      (isParallel_lines_iff h3rk ⟨x, y, hxy, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩).mpr
        ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 x hxP y hyP) (hP.1 a ha c hc)),
          Or.inr (Set.inter_comm _ _ ▸ hac_xy_disj)⟩
    exact ⟨y, hy_eq, hpar_xy_ac.1⟩

/-- **Lemma 10.5.4.** Let `X` be an affine plane satisfying `HasAffineDesargues X`, and let
`a b c`, `a' b' c'` be centrally perspective triangles in `X` such that
`line a c ∩ line a' c' = ∅` and `line a b ∩ line a' b' = {x}`. Then there exists `y : X`
such that `line b c ∩ line b' c' = {y}` and `IsSubparallel (line x y) (line a c)`. -/
theorem lemma_10_5_4 (hAff : IsAffine X) (hPlane : IsPlaneLiner X)
    (hADA : HasAffineDesargues X) {a b c a' b' c' x : X}
    (hpersp : AreCentrallyPerspective a b c a' b' c')
    (hac : line a c ∩ line a' c' = ∅) (hab : line a b ∩ line a' b' = {x}) :
    ∃ y : X, line b c ∩ line b' c' = {y} ∧ IsSubparallel (line x y) (line a c) :=
  lemma_10_5_4_in_plane hAff hADA ⟨isFlat_univ, hPlane⟩
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hpersp hac hab

/-- Core step of Lemma 10.5.5: given `w'' ∈ line o w` with `line u' w'' ∩ line u w = ∅`
and `v' ∉ line u' w''`, the three side-intersection points `p, q, r` have rank `2`. -/
private lemma lemma_10_5_5_main (hAff : IsAffine X) (hADA : HasAffineDesargues X)
    (hReg : IsRegular X) (h3rk : IsKRanked X 3)
    {P : Set X} (hP : IsPlane P) {o u v w u' v' w' p q r w'' : X}
    (hoP : o ∈ P) (hu : u ∈ P) (hv : v ∈ P) (hw : w ∈ P)
    (hu' : u' ∈ P) (hv' : v' ∈ P)
    (hdj : DisjointTriangles u v w u' v' w')
    (hp : ArePerspectiveFrom o u v w u' v' w')
    (hpx : line u v ∩ line u' v' = {p})
    (hqy : line v w ∩ line v' w' = {q})
    (hrz : line u w ∩ line u' w' = {r})
    (hw''C : w'' ∈ line o w) (hu'w''_disj : line u' w'' ∩ line u w = ∅)
    (hv'_not : v' ∉ line u' w'') :
    rank ({p, q, r} : Set X) = 2 := by
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have hp_mem : p ∈ line u v ∧ p ∈ line u' v' := by
    rw [← Set.mem_inter_iff, hpx]; exact Set.mem_singleton p
  have hq_mem : q ∈ line v w ∧ q ∈ line v' w' := by
    rw [← Set.mem_inter_iff, hqy]; exact Set.mem_singleton q
  have hr_mem : r ∈ line u w ∧ r ∈ line u' w' := by
    rw [← Set.mem_inter_iff, hrz]; exact Set.mem_singleton r
  have huu' : u ≠ u' := fun h =>
    not_mem_of_inter_eq_empty hdj (by simp : u ∈ ({u, v, w} : Set X)) (h ▸ by simp)
  have hvv' : v ≠ v' := fun h =>
    not_mem_of_inter_eq_empty hdj (by simp : v ∈ ({u, v, w} : Set X)) (h ▸ by simp)
  have hww' : w ≠ w' := fun h =>
    not_mem_of_inter_eq_empty hdj (by simp : w ∈ ({u, v, w} : Set X)) (h ▸ by simp)
  have hU_uu' : line o u = line u u' :=
    (line_eq_of_mem (pair_subset_line o u (by simp))
      (hp.2.2.2.2.2.1 ▸ pair_subset_line o u' (by simp)) huu').symm
  have hW_ww' : line o w = line w w' :=
    (line_eq_of_mem (pair_subset_line o w (by simp))
      (hp.2.2.2.2.2.2.2.1 ▸ pair_subset_line o w' (by simp)) hww').symm
  have hw''P : w'' ∈ P := hP.1 o hoP w hw hw''C
  have hpP : p ∈ P := hP.1 u hu v hv hp_mem.1
  have hqP : q ∈ P := hP.1 v hv w hw hq_mem.1
  have hrP : r ∈ P := hP.1 u hu w hw hr_mem.1
  have hw''_ne_o : w'' ≠ o := fun h => by
    subst h
    have : u ∈ line u' w'' ∩ line u w :=
      ⟨by rw [line_comm, ← hp.2.2.2.2.2.1]; exact pair_subset_line w'' u (by simp),
        pair_subset_line u w (by simp)⟩
    exact Set.notMem_empty u (hu'w''_disj ▸ this)
  have hw''_ne_w : w'' ≠ w := fun h =>
    Set.notMem_empty w (hu'w''_disj ▸ ⟨h ▸ pair_subset_line u' w'' (by simp),
      pair_subset_line u w (by simp)⟩)
  have hw''_ne_w' : w'' ≠ w' := fun h =>
    Set.notMem_empty r (hu'w''_disj ▸ ⟨h ▸ hr_mem.2, hr_mem.1⟩)
  have hu'w'' : u' ≠ w'' := fun h => by
    have : u' ∈ line o w := h ▸ hw''C
    exact hp.2.2.2.2.2.2.2.2.2.1 (by
      rw [hp.2.2.2.2.2.1]
      exact line_eq_of_mem (pair_subset_line o w (by simp)) this hp.ne_oa')
  have hT_u'v'w'' : IsTriangle u' v' w'' := by
    have hpl := isPlane_flatHull_insert ⟨u', w'', hu'w'', rfl⟩ hv'_not
    rw [← flatHull_pair u' w'', flatHull_insert_flatHull] at hpl
    have hset : ({v', u', w''} : Set X) = {u', v', w''} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({u', v', w''} : Set X) = 3
    rw [← rank_flatHull, ← hset]; exact hpl.2
  -- Apply Lemma 10.5.4 to (u, v, w) and (u', v', w'')
  have hpersp1 : AreCentrallyPerspective u v w u' v' w'' :=
    ⟨o, hp.1, hT_u'v'w'', hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      (line_eq_of_mem (pair_subset_line o w (by simp)) hw''C hw''_ne_o.symm).symm,
      hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨q', hq'_eq, hsub_pq'⟩ := lemma_10_5_4_in_plane hAff hADA hP
    hu hv hw hu' hv' hw''P hpersp1 (Set.inter_comm _ _ ▸ hu'w''_disj) hpx
  have hq'_mem : q' ∈ line v w ∧ q' ∈ line v' w'' := by
    rw [← Set.mem_inter_iff, hq'_eq]; exact Set.mem_singleton q'
  have hpq' : p ≠ q' := fun h => by
    have hpv : p = v := by
      by_contra hne
      have hEq : line u v = line v w :=
        IsLine.eq_of_mem_two ⟨u, v, hp.1.ne_ab, rfl⟩ ⟨v, w, hp.1.ne_bc, rfl⟩
          hp_mem.1 (pair_subset_line u v (by simp))
          (h ▸ hq'_mem.1) (pair_subset_line v w (by simp)) hne
      exact hp.1.not_mem_line_ab (hEq ▸ pair_subset_line v w (by simp))
    have hV_vv' : line o v = line v v' :=
      (line_eq_of_mem (pair_subset_line o v (by simp))
        (hp.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp)) hvv').symm
    have hEq : line o v = line u' v' := by
      rw [hV_vv']
      exact line_eq_of_mem (hpv ▸ hp_mem.2) (pair_subset_line u' v' (by simp)) hvv'
    exact hp.o_not_mem_a'b' (hEq ▸ pair_subset_line o v (by simp))
  have hpar_pq'_uw : IsParallel (line p q') (line u w) := by
    have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
      (isFlat_line p q') (isFlat_line u w)
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q', hpq', rfl⟩).2,
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, w, hp.1.ne_ac, rfl⟩).2])
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, w, hp.1.ne_ac, rfl⟩).2]
          norm_num)
    exact ⟨hsub_pq', hcomm.mp hsub_pq'⟩
  -- Now apply Lemma 10.5.4 to (u', v', w'') and (r, q, w) perspective from w'
  have hw'r : w' ≠ r := fun h => by
    have hw'_uw : w' ∈ line u w := h ▸ hr_mem.1
    have hEq : line o w = line u w := by
      rw [hW_ww']; exact line_eq_of_mem (pair_subset_line u w (by simp)) hw'_uw hww'
    exact hp.o_not_mem_ac (hEq ▸ pair_subset_line o w (by simp))
  have hw'q : w' ≠ q := fun h => by
    have hw'_vw : w' ∈ line v w := h ▸ hq_mem.1
    have hEq : line o w = line v w := by
      rw [hW_ww']; exact line_eq_of_mem (pair_subset_line v w (by simp)) hw'_vw hww'
    exact hp.o_not_mem_bc (hEq ▸ pair_subset_line o w (by simp))
  have hrw : r ≠ w := fun h => by
    have hw_u'w' : w ∈ line u' w' := h ▸ hr_mem.2
    have hEq : line o w = line u' w' := by
      rw [hW_ww']; exact line_eq_of_mem hw_u'w' (pair_subset_line u' w' (by simp)) hww'
    exact hp.o_not_mem_a'c' (hEq ▸ pair_subset_line o w (by simp))
  have hqw : q ≠ w := fun h => by
    have hw_v'w' : w ∈ line v' w' := h ▸ hq_mem.2
    have hEq : line o w = line v' w' := by
      rw [hW_ww']; exact line_eq_of_mem hw_v'w' (pair_subset_line v' w' (by simp)) hww'
    exact hp.o_not_mem_b'c' (hEq ▸ pair_subset_line o w (by simp))
  have hrq : r ≠ q := fun h => by
    have hEq : line u w = line v w :=
      IsLine.eq_of_mem_two ⟨u, w, hp.1.ne_ac, rfl⟩ ⟨v, w, hp.1.ne_bc, rfl⟩
        hr_mem.1 (pair_subset_line u w (by simp))
        (h ▸ hq_mem.1) (pair_subset_line v w (by simp)) hrw
    exact hp.1.not_mem_line_ac (hEq ▸ pair_subset_line v w (by simp))
  have hT_rqw : IsTriangle r q w := by
    have hq_not_rw : q ∉ line r w := fun h => by
      have hEq : line r w = line u w :=
        line_eq_of_mem hr_mem.1 (pair_subset_line u w (by simp)) hrw
      rw [hEq] at h
      have hEq2 : line v w = line u w :=
        IsLine.eq_of_mem_two ⟨v, w, hp.1.ne_bc, rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩
          hq_mem.1 (pair_subset_line v w (by simp)) h
          (pair_subset_line u w (by simp)) hqw
      exact hp.1.not_mem_line_ac (hEq2 ▸ pair_subset_line v w (by simp))
    have hpl := isPlane_flatHull_insert ⟨r, w, hrw, rfl⟩ hq_not_rw
    rw [← flatHull_pair r w, flatHull_insert_flatHull] at hpl
    have hset : ({q, r, w} : Set X) = {r, q, w} := by
      ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({r, q, w} : Set X) = 3
    rw [← rank_flatHull, ← hset]; exact hpl.2
  have hpersp2 : AreCentrallyPerspective u' v' w'' r q w := by
    have h1 : line w' u' = line w' r :=
      (line_eq_of_mem (pair_subset_line w' u' (by simp))
        (line_comm u' w' ▸ hr_mem.2) hw'r).symm
    have h2 : line w' v' = line w' q :=
      (line_eq_of_mem (pair_subset_line w' v' (by simp))
        (line_comm v' w' ▸ hq_mem.2) hw'q).symm
    have h3 : line w' w'' = line w' w := by
      have ha1 : line w' w'' = line o w :=
        line_eq_of_mem (hp.2.2.2.2.2.2.2.1 ▸ pair_subset_line o w' (by simp))
          hw''C hw''_ne_w'.symm
      exact ha1.trans (hW_ww'.trans (line_comm w w'))
    refine ⟨w', hT_u'v'w'', hT_rqw, ⟨w', u', hp.2.1.ne_ac.symm, rfl⟩,
      ⟨w', v', hp.2.1.ne_bc.symm, rfl⟩, ⟨w', w'', hw''_ne_w'.symm, rfl⟩,
      h1, h2, h3, ?_, ?_, ?_⟩
    · intro h; exact hp.2.1.not_mem_line_ac (line_comm w' u' ▸ h ▸
        pair_subset_line w' v' (by simp))
    · intro h
      have hw_u'w' : w ∈ line u' w' :=
        line_comm w' u' ▸ h ▸ h3 ▸ pair_subset_line w' w (by simp)
      have hEq : line o w = line u' w' := by
        rw [hW_ww']; exact line_eq_of_mem hw_u'w' (pair_subset_line u' w' (by simp)) hww'
      exact hp.o_not_mem_a'c' (hEq ▸ pair_subset_line o w (by simp))
    · intro h
      have hw_v'w' : w ∈ line v' w' :=
        line_comm w' v' ▸ h ▸ h3 ▸ pair_subset_line w' w (by simp)
      have hEq : line o w = line v' w' := by
        rw [hW_ww']; exact line_eq_of_mem hw_v'w' (pair_subset_line v' w' (by simp)) hww'
      exact hp.o_not_mem_b'c' (hEq ▸ pair_subset_line o w (by simp))
  have hrw_eq : line r w = line u w :=
    line_eq_of_mem hr_mem.1 (pair_subset_line u w (by simp)) hrw
  have hqw_eq : line q w = line v w :=
    line_eq_of_mem hq_mem.1 (pair_subset_line v w (by simp)) hqw
  have hpersp2_swap : AreCentrallyPerspective w'' v' u' w q r :=
    ⟨hpersp2.choose, by
        have hset : ({w'', v', u'} : Set X) = {u', v', w''} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({w'', v', u'} : Set X) = 3; rw [hset]; exact hT_u'v'w'',
      by
        have hset : ({w, q, r} : Set X) = {r, q, w} := by
          ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        change rank ({w, q, r} : Set X) = 3; rw [hset]; exact hT_rqw,
      hpersp2.choose_spec.2.2.2.2.1, hpersp2.choose_spec.2.2.2.1,
      hpersp2.choose_spec.2.2.1,
      hpersp2.choose_spec.2.2.2.2.2.2.2.1, hpersp2.choose_spec.2.2.2.2.2.2.1,
      hpersp2.choose_spec.2.2.2.2.2.1,
      hpersp2.choose_spec.2.2.2.2.2.2.2.2.2.2.symm,
      hpersp2.choose_spec.2.2.2.2.2.2.2.2.2.1.symm,
      hpersp2.choose_spec.2.2.2.2.2.2.2.2.1.symm⟩
  -- Note: w' is the perspector of hpersp2;
  -- apply lemma_10_5_4_in_plane to (w'', v', u') and (w, q, r)
  obtain ⟨p', hp'_eq, hsub_q'p'⟩ := lemma_10_5_4_in_plane hAff hADA hP
    hw''P hv' hu' hw hqP hrP hpersp2_swap
    (by rw [line_comm w'' u', line_comm w r, hrw_eq]; exact hu'w''_disj)
    (by rw [line_comm w'' v', line_comm w q, hqw_eq, Set.inter_comm]; exact hq'_eq)
  have hp'_mem : p' ∈ line v' u' ∧ p' ∈ line q r := by
    rw [← Set.mem_inter_iff, hp'_eq]; exact Set.mem_singleton p'
  have hq'p' : q' ≠ p' := fun h => by
    have hq'v' : q' = v' := by
      by_contra hne
      have hEq : line v' w'' = line u' v' :=
        IsLine.eq_of_mem_two ⟨v', w'', hT_u'v'w''.ne_bc, rfl⟩
          ⟨u', v', hp.2.1.ne_ab, rfl⟩
          hq'_mem.2 (pair_subset_line v' w'' (by simp))
          (h ▸ line_comm v' u' ▸ hp'_mem.1) (pair_subset_line u' v' (by simp)) hne
      exact hT_u'v'w''.not_mem_line_ab (hEq ▸ pair_subset_line v' w'' (by simp))
    have hV_vv' : line o v = line v v' :=
      (line_eq_of_mem (pair_subset_line o v (by simp))
        (hp.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp)) hvv').symm
    have hEq : line o v = line v w := by
      rw [hV_vv']
      exact line_eq_of_mem (pair_subset_line v w (by simp)) (hq'v' ▸ hq'_mem.1) hvv'
    exact hp.o_not_mem_bc (hEq ▸ pair_subset_line o v (by simp))
  have hpar_q'p'_u'w'' : IsParallel (line q' p') (line u' w'') := by
    rw [line_comm u' w'']
    have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
      (isFlat_line q' p') (isFlat_line w'' u')
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨q', p', hq'p', rfl⟩).2,
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨w'', u', hu'w''.symm, rfl⟩).2])
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨w'', u', hu'w''.symm, rfl⟩).2]
          norm_num)
    exact ⟨hsub_q'p', hcomm.mp hsub_q'p'⟩
  have hpar_u'w''_uw : IsParallel (line u' w'') (line u w) :=
    (isParallel_lines_iff h3rk ⟨u', w'', hu'w'', rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩).mpr
      ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 u' hu' w'' hw''P) (hP.1 u hu w hw)),
        Or.inr hu'w''_disj⟩
  have hpar_q'p'_uw : IsParallel (line q' p') (line u w) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨q', p', hq'p', rfl⟩ ⟨u', w'', hu'w'', rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩
      hpar_q'p'_u'w'' hpar_u'w''_uw
  have hpar_pq'_q'p' : IsParallel (line p q') (line q' p') :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨p, q', hpq', rfl⟩ ⟨u, w, hp.1.ne_ac, rfl⟩ ⟨q', p', hq'p', rfl⟩
      hpar_pq'_uw hpar_q'p'_uw.symm
  have hEq_pq' : line p q' = line q' p' :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line p q') (isFlat_line q' p')
      ⟨q', pair_subset_line p q' (by simp), pair_subset_line q' p' (by simp)⟩).mp
      hpar_pq'_q'p'
  have hpp' : p = p' := by
    by_contra hne
    have hEq_u'v' : line u' v' = line p q' :=
      IsLine.eq_of_mem_two ⟨u', v', hp.2.1.ne_ab, rfl⟩ ⟨p, q', hpq', rfl⟩
        hp_mem.2 (line_comm v' u' ▸ hp'_mem.1)
        (pair_subset_line p q' (by simp))
        (hEq_pq' ▸ pair_subset_line q' p' (by simp)) hne
    have hq'_u'v' : q' ∈ line u' v' := hEq_u'v' ▸ pair_subset_line p q' (by simp)
    have hq'v' : q' = v' := by
      by_contra hne2
      have hEq2 : line v' w'' = line u' v' :=
        IsLine.eq_of_mem_two ⟨v', w'', hT_u'v'w''.ne_bc, rfl⟩ ⟨u', v', hp.2.1.ne_ab, rfl⟩
          hq'_mem.2 (pair_subset_line v' w'' (by simp))
          hq'_u'v' (pair_subset_line u' v' (by simp)) hne2
      exact hT_u'v'w''.not_mem_line_ab (hEq2 ▸ pair_subset_line v' w'' (by simp))
    have hV_vv' : line o v = line v v' :=
      (line_eq_of_mem (pair_subset_line o v (by simp))
        (hp.2.2.2.2.2.2.1 ▸ pair_subset_line o v' (by simp)) hvv').symm
    have hEq3 : line o v = line v w := by
      rw [hV_vv']
      exact line_eq_of_mem (pair_subset_line v w (by simp)) (hq'v' ▸ hq'_mem.1) hvv'
    exact hp.o_not_mem_bc (hEq3 ▸ pair_subset_line o v (by simp))
  have hp_qr : p ∈ line q r := hpp' ▸ hp'_mem.2
  have hsub_qr : ({p, q, r} : Set X) ⊆ line q r := by
    intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hp_qr
    · exact pair_subset_line t r (by simp)
    · exact pair_subset_line q t (by simp)
  have hle2 : rank ({p, q, r} : Set X) ≤ 2 :=
    (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨q, r, hrq.symm, rfl⟩).2) ▸ rank_mono hsub_qr
  have hge2 : (2 : Cardinal.{u}) ≤ rank ({p, q, r} : Set X) := by
    have hpair : ({q, r} : Set X) ⊆ {p, q, r} := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
    have hrk2 : rank ({q, r} : Set X) = 2 := by
      rw [← rank_flatHull, flatHull_pair]
      exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨q, r, hrq.symm, rfl⟩).2
    exact hrk2 ▸ rank_mono hpair
  exact le_antisymm hle2 hge2

/-- **Lemma 10.5.5.** If an affine liner `X` satisfies the Affine Desargues Axiom, then
`X` is Desarguesian. -/
theorem isDesarguesian_of_isAffine_hasAffineDesargues (hAff : IsAffine X)
    (hADA : HasAffineDesargues X) : IsDesarguesian X := by
  intro P hP a b c a' b' c' ha hb hc ha' hb' hc' hdisj hpersp
  obtain ⟨o, ho⟩ := hpersp
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hA_aa' : line o a = line a a' :=
    (line_eq_of_mem (pair_subset_line o a (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
  have hB_bb' : line o b = line b b' :=
    (line_eq_of_mem (pair_subset_line o b (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
  have hC_cc' : line o c = line c c' :=
    (line_eq_of_mem (pair_subset_line o c (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)) hcc').symm
  have hab_ne : line a b ≠ line a' b' := fun h => by
    have hEq : line o a = line a b := by
      rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a b (by simp))
        (h ▸ pair_subset_line a' b' (by simp)) haa'
    exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o a (by simp))
  have hbc_ne : line b c ≠ line b' c' := fun h => by
    have hEq : line o b = line b c := by
      rw [hB_bb']; exact line_eq_of_mem (pair_subset_line b c (by simp))
        (h ▸ pair_subset_line b' c' (by simp)) hbb'
    exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o b (by simp))
  have hac_ne : line a c ≠ line a' c' := fun h => by
    have hEq : line o a = line a c := by
      rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a c (by simp))
        (h ▸ pair_subset_line a' c' (by simp)) haa'
    exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o a (by simp))
  have hsing_of_ne : ∀ {L₁ L₂ : Set X}, IsLine L₁ → IsLine L₂ → L₁ ≠ L₂ →
      (L₁ ∩ L₂).Nonempty → ∃ u : X, L₁ ∩ L₂ = {u} := by
    rintro L₁ L₂ hL₁ hL₂ hne ⟨u, hu1, hu2⟩
    refine ⟨u, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hu1, hu2⟩, fun v ⟨hv1, hv2⟩ => ?_⟩⟩
    by_contra hvu
    exact hne (hL₁.eq_of_mem_two hL₂ hv1 hu1 hv2 hu2 hvu)
  let T : Set X := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
  change rank T = 0 ∨ rank T = 2
  by_cases hab_emp : line a b ∩ line a' b' = ∅
  · by_cases hbc_emp : line b c ∩ line b' c' = ∅
    · left
      have hac_emp : line a c ∩ line a' c' = ∅ :=
        hADA P hP a b c a' b' c' ha hb hc ha' hb' hc' ⟨o, ho⟩ hab_emp hbc_emp
      have hT_emp : T = ∅ := by
        change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = ∅
        rw [hab_emp, hbc_emp, hac_emp, Set.empty_union, Set.empty_union]
      rw [hT_emp, rank_empty]
    · by_cases hac_emp : line a c ∩ line a' c' = ∅
      · exfalso
        have hpersp_swap : AreCentrallyPerspective b a c b' a' c' :=
          ⟨o, by
              have hset : ({b, a, c} : Set X) = {a, b, c} := by
                ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              change rank ({b, a, c} : Set X) = 3; rw [hset]; exact ho.1,
            by
              have hset : ({b', a', c'} : Set X) = {a', b', c'} := by
                ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              change rank ({b', a', c'} : Set X) = 3; rw [hset]; exact ho.2.1,
            ho.2.2.2.1, ho.2.2.1, ho.2.2.2.2.1,
            ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1,
            ho.2.2.2.2.2.2.2.2.1.symm, ho.2.2.2.2.2.2.2.2.2.2, ho.2.2.2.2.2.2.2.2.2.1⟩
        exact hbc_emp (hADA P hP b a c b' a' c' hb ha hc hb' ha' hc' hpersp_swap
          (by rw [line_comm b a, line_comm b' a']; exact hab_emp) hac_emp)
      · right
        obtain ⟨y, hy⟩ := hsing_of_ne ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩
          hbc_ne (Set.nonempty_iff_ne_empty.mpr hbc_emp)
        obtain ⟨z, hz⟩ := hsing_of_ne ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
          hac_ne (Set.nonempty_iff_ne_empty.mpr hac_emp)
        have hy_mem : y ∈ line b c ∧ y ∈ line b' c' := by
          rw [← Set.mem_inter_iff, hy]; exact Set.mem_singleton y
        have hz_mem : z ∈ line a c ∧ z ∈ line a' c' := by
          rw [← Set.mem_inter_iff, hz]; exact Set.mem_singleton z
        have hyz : y ≠ z := fun h => by
          have hyc : y = c := by
            by_contra hne
            have hEq : line b c = line a c :=
              IsLine.eq_of_mem_two ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩
                hy_mem.1 (pair_subset_line b c (by simp))
                (h ▸ hz_mem.1) (pair_subset_line a c (by simp)) hne
            exact ho.1.not_mem_line_ac (hEq ▸ pair_subset_line b c (by simp))
          have hEq : line o c = line a' c' := by
            rw [hC_cc']
            exact line_eq_of_mem (hyc ▸ h ▸ hz_mem.2) (pair_subset_line a' c' (by simp)) hcc'
          exact ho.o_not_mem_a'c' (hEq ▸ pair_subset_line o c (by simp))
        have hT_eq : T = {y, z} := by
          change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = _
          rw [hab_emp, hy, hz, Set.empty_union]; rfl
        rw [hT_eq, ← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨y, z, hyz, rfl⟩).2
  · by_cases hbc_emp : line b c ∩ line b' c' = ∅
    · by_cases hac_emp : line a c ∩ line a' c' = ∅
      · exfalso
        have hpersp_swap : AreCentrallyPerspective a c b a' c' b' :=
          ⟨o, by
              have hset : ({a, c, b} : Set X) = {a, b, c} := by
                ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              change rank ({a, c, b} : Set X) = 3; rw [hset]; exact ho.1,
            by
              have hset : ({a', c', b'} : Set X) = {a', b', c'} := by
                ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
              change rank ({a', c', b'} : Set X) = 3; rw [hset]; exact ho.2.1,
            ho.2.2.1, ho.2.2.2.2.1, ho.2.2.2.1,
            ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.1,
            ho.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.symm⟩
        exact hab_emp (hADA P hP a c b a' c' b' ha hc hb ha' hc' hb' hpersp_swap hac_emp
          (by rw [line_comm c b, line_comm c' b']; exact hbc_emp))
      · right
        obtain ⟨x, hx⟩ := hsing_of_ne ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a', b', ho.2.1.ne_ab, rfl⟩
          hab_ne (Set.nonempty_iff_ne_empty.mpr hab_emp)
        obtain ⟨z, hz⟩ := hsing_of_ne ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
          hac_ne (Set.nonempty_iff_ne_empty.mpr hac_emp)
        have hx_mem : x ∈ line a b ∧ x ∈ line a' b' := by
          rw [← Set.mem_inter_iff, hx]; exact Set.mem_singleton x
        have hz_mem : z ∈ line a c ∧ z ∈ line a' c' := by
          rw [← Set.mem_inter_iff, hz]; exact Set.mem_singleton z
        have hxz : x ≠ z := fun h => by
          have hxa : x = a := by
            by_contra hne
            have hEq : line a b = line a c :=
              IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩
                hx_mem.1 (pair_subset_line a b (by simp))
                (h ▸ hz_mem.1) (pair_subset_line a c (by simp)) hne
            exact ho.1.not_mem_line_ab (hEq ▸ pair_subset_line a c (by simp))
          have hEq : line o a = line a' c' := by
            rw [hA_aa']
            exact line_eq_of_mem (hxa ▸ h ▸ hz_mem.2) (pair_subset_line a' c' (by simp)) haa'
          exact ho.o_not_mem_a'c' (hEq ▸ pair_subset_line o a (by simp))
        have hT_eq : T = {x, z} := by
          change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = _
          rw [hx, hbc_emp, hz, Set.union_empty]; rfl
        rw [hT_eq, ← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, z, hxz, rfl⟩).2
    · by_cases hac_emp : line a c ∩ line a' c' = ∅
      · right
        obtain ⟨x, hx⟩ := hsing_of_ne ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a', b', ho.2.1.ne_ab, rfl⟩
          hab_ne (Set.nonempty_iff_ne_empty.mpr hab_emp)
        obtain ⟨y, hy⟩ := hsing_of_ne ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩
          hbc_ne (Set.nonempty_iff_ne_empty.mpr hbc_emp)
        have hx_mem : x ∈ line a b ∧ x ∈ line a' b' := by
          rw [← Set.mem_inter_iff, hx]; exact Set.mem_singleton x
        have hy_mem : y ∈ line b c ∧ y ∈ line b' c' := by
          rw [← Set.mem_inter_iff, hy]; exact Set.mem_singleton y
        have hxy : x ≠ y := fun h => by
          have hxb : x = b := by
            by_contra hne
            have hEq : line a b = line b c :=
              IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨b, c, ho.1.ne_bc, rfl⟩
                hx_mem.1 (pair_subset_line a b (by simp))
                (h ▸ hy_mem.1) (pair_subset_line b c (by simp)) hne
            exact ho.1.not_mem_line_ab (hEq ▸ pair_subset_line b c (by simp))
          have hEq : line o b = line b' c' := by
            rw [hB_bb']
            exact line_eq_of_mem (hxb ▸ h ▸ hy_mem.2) (pair_subset_line b' c' (by simp)) hbb'
          exact ho.o_not_mem_b'c' (hEq ▸ pair_subset_line o b (by simp))
        have hT_eq : T = {x, y} := by
          change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = _
          rw [hx, hy, hac_emp, Set.union_empty]; rfl
        rw [hT_eq, ← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2
      · -- Main case: all three side intersections are singletons {x}, {y}, {z}
        right
        obtain ⟨x, hx⟩ := hsing_of_ne ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a', b', ho.2.1.ne_ab, rfl⟩
          hab_ne (Set.nonempty_iff_ne_empty.mpr hab_emp)
        obtain ⟨y, hy⟩ := hsing_of_ne ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩
          hbc_ne (Set.nonempty_iff_ne_empty.mpr hbc_emp)
        obtain ⟨z, hz⟩ := hsing_of_ne ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩
          hac_ne (Set.nonempty_iff_ne_empty.mpr hac_emp)
        have hx_mem : x ∈ line a b ∧ x ∈ line a' b' := by
          rw [← Set.mem_inter_iff, hx]; exact Set.mem_singleton x
        have hy_mem : y ∈ line b c ∧ y ∈ line b' c' := by
          rw [← Set.mem_inter_iff, hy]; exact Set.mem_singleton y
        have hz_mem : z ∈ line a c ∧ z ∈ line a' c' := by
          rw [← Set.mem_inter_iff, hz]; exact Set.mem_singleton z
        have h4 : IsLong X 4 :=
          isLong_four_of_isAffine_inter_nonempty hAff ho.2.2.2.2.2.1 ho.2.2.2.2.2.2.1
            ho.2.2.2.2.2.2.2.2.1 ho.ne_oa ho.ne_oa' haa' ho.ne_ob ho.ne_ob' hbb' ⟨x, hx_mem⟩
        obtain ⟨_, hReg⟩ := isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff
        have ⟨hPro, _⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
        have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProregular hPro
        have h3rk : IsKRanked X 3 := hRank.isKRanked 3
        have hPA : IsProaffine X := isProaffine_of_isAffine hAff
        have hoP : o ∈ P := hP.1 a ha a' ha' (hA_aa' ▸ pair_subset_line o a (by simp))
        -- Construct a'' ∈ line o a with line a'' c' ∩ line a c = ∅
        -- and c'' ∈ line o c with line c'' a' ∩ line a c = ∅
        have ha'_not_ac : a' ∉ line a c := fun h => by
          have hEq : line o a = line a c := by
            rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a c (by simp)) h haa'
          exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o a (by simp))
        have hc'_not_ac : c' ∉ line a c := fun h => by
          have hEq : line o c = line a c := by
            rw [hC_cc']; exact line_eq_of_mem (pair_subset_line a c (by simp)) h hcc'
          exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o c (by simp))
        obtain ⟨c'', hc''C, hc''_iff⟩ := hAff c a o a'
          ⟨by rw [line_comm, ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp),
            by rwa [line_comm]⟩
        have ha'c''_disj : line a' c'' ∩ line a c = ∅ := by
          rw [line_comm a' c'', line_comm a c]
          exact (hc''_iff c'' hc''C).mp rfl
        rw [line_comm] at hc''C
        obtain ⟨a'', ha''A, ha''_iff⟩ := hAff a c o c'
          ⟨by rw [line_comm, ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp),
            hc'_not_ac⟩
        have hc'a''_disj : line c' a'' ∩ line a c = ∅ := by
          rw [line_comm c' a'']
          exact (ha''_iff a'' ha''A).mp rfl
        rw [line_comm] at ha''A
        have hT_eq : T = {x, y, z} := by
          change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = _
          rw [hx, hy, hz]
          ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
        rw [hT_eq]
        by_cases hb'_not : b' ∉ line a' c''
        · exact lemma_10_5_5_main hAff hADA hReg h3rk hP hoP ha hb hc ha' hb'
            hdisj ho hx hy hz hc''C ha'c''_disj hb'_not
        · push Not at hb'_not
          have hb'_not2 : b' ∉ line c' a'' := fun hb'_in2 => by
            have ha'c''_ne : a' ≠ c'' := fun h => by
              have : a' ∈ line o c := h ▸ hc''C
              exact ho.2.2.2.2.2.2.2.2.2.1 (by
                rw [ho.2.2.2.2.2.1]
                exact line_eq_of_mem (pair_subset_line o c (by simp)) this ho.ne_oa')
            have hc'a''_ne : c' ≠ a'' := fun h => by
              have : c' ∈ line o a := h ▸ ha''A
              exact ho.2.2.2.2.2.2.2.2.2.1 (by
                rw [ho.2.2.2.2.2.2.2.1]
                exact (line_eq_of_mem (pair_subset_line o a (by simp)) this ho.ne_oc').symm)
            have hc''P : c'' ∈ P := hP.1 o hoP c hc hc''C
            have ha''P : a'' ∈ P := hP.1 o hoP a ha ha''A
            have hpar1 : IsParallel (line a' c'') (line a c) :=
              (isParallel_lines_iff h3rk ⟨a', c'', ha'c''_ne, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩).mpr
                ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 a' ha' c'' hc''P) (hP.1 a ha c hc)),
                  Or.inr ha'c''_disj⟩
            have hpar2 : IsParallel (line a c) (line c' a'') :=
              ((isParallel_lines_iff h3rk ⟨c', a'', hc'a''_ne, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩).mpr
                ⟨hP.2 ▸ rank_mono (Set.union_subset (hP.1 c' hc' a'' ha''P) (hP.1 a ha c hc)),
                  Or.inr hc'a''_disj⟩).symm
            have hpar3 : IsParallel (line a' c'') (line c' a'') :=
              isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
                ⟨a', c'', ha'c''_ne, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨c', a'', hc'a''_ne, rfl⟩
                hpar1 hpar2
            have hEq : line a' c'' = line c' a'' :=
              (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' c'') (isFlat_line c' a'')
                ⟨b', hb'_not, hb'_in2⟩).mp hpar3
            have hc'_in : c' ∈ line a' c'' := hEq ▸ pair_subset_line c' a'' (by simp)
            have hEq2 : line a' c' = line a' c'' :=
              line_eq_of_mem (pair_subset_line a' c'' (by simp)) hc'_in ho.2.1.ne_ac
            exact ho.2.1.not_mem_line_ac (hEq2 ▸ hb'_not)
          have hdisj_swap : DisjointTriangles c b a c' b' a' := by
            have h1 : ({c, b, a} : Set X) = {a, b, c} := by
              ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have h2 : ({c', b', a'} : Set X) = {a', b', c'} := by
              ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            change ({c, b, a} : Set X) ∩ {c', b', a'} = ∅; rw [h1, h2]; exact hdisj
          have ho_swap : ArePerspectiveFrom o c b a c' b' a' :=
            ⟨by
                have h1 : ({c, b, a} : Set X) = {a, b, c} := by
                  ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                change rank ({c, b, a} : Set X) = 3; rw [h1]; exact ho.1,
              by
                have h2 : ({c', b', a'} : Set X) = {a', b', c'} := by
                  ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
                change rank ({c', b', a'} : Set X) = 3; rw [h2]; exact ho.2.1,
              ho.2.2.2.2.1, ho.2.2.2.1, ho.2.2.1,
              ho.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.1, ho.2.2.2.2.2.1,
              ho.2.2.2.2.2.2.2.2.2.2.symm, ho.2.2.2.2.2.2.2.2.2.1.symm,
              ho.2.2.2.2.2.2.2.2.1.symm⟩
          have hset : ({y, x, z} : Set X) = {x, y, z} := by
            ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [← hset]
          exact lemma_10_5_5_main hAff hADA hReg h3rk hP hoP hc hb ha hc' hb'
            hdisj_swap ho_swap
            (by rw [line_comm c b, line_comm c' b']; exact hy)
            (by rw [line_comm b a, line_comm b' a']; exact hx)
            (by rw [line_comm c a, line_comm c' a']; exact hz)
            ha''A (by rw [line_comm c a]; exact hc'a''_disj) hb'_not2

/-- **Theorem 10.5.1 (Prażmowska, 2004).** An affine liner `X` is Desarguesian if and only
if it satisfies the Affine Desargues Axiom (`HasAffineDesargues X`). -/
theorem isDesarguesian_iff_hasAffineDesargues_of_isAffine (hAff : IsAffine X) :
    IsDesarguesian X ↔ HasAffineDesargues X :=
  ⟨hasAffineDesargues_of_isDesarguesian, isDesarguesian_of_isAffine_hasAffineDesargues hAff⟩

end Liner
