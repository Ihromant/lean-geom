import LeanGeom.Liner.Desargues.Moufang
import LeanGeom.Liner.Desargues.Parallel
import LeanGeom.Liner.Completion

/-!
# Completions of Desarguesian Proaffine Liners (Chapter 10, §10.9)

This file proves that the spread completion of a Desarguesian completely regular liner is a
Desarguesian projective liner (Theorem 10.9.1) and derives its consequences for projective
completions and everywhere/somewhere Desarguesian liners (Corollaries 10.9.5–10.9.10).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

section SpreadCompletionBridge

private lemma inl_mem_line_iff (h3rk : IsKRanked X 3) (a b c : X) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl c : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl b) ↔ c ∈ line a b := by
  let := spreadCompletionLiner h3rk
  rfl

private lemma inl_preimage_line (h3rk : IsKRanked X 3) (a b : X) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl : X → SpreadCompletion X) ⁻¹' line (Sum.inl a) (Sum.inl b) = line a b := by
  ext c; exact inl_mem_line_iff h3rk a b c

private lemma line_inl_ne_of_ne (h3rk : IsKRanked X 3) {a b c d : X}
    (h : line a b ≠ line c d) :
    letI := spreadCompletionLiner h3rk
    line (Sum.inl a : SpreadCompletion X) (Sum.inl b) ≠ line (Sum.inl c) (Sum.inl d) := by
  let := spreadCompletionLiner h3rk
  intro heq
  apply h
  rw [← inl_preimage_line h3rk a b, ← inl_preimage_line h3rk c d, heq]

private lemma isTriangle_of_inl (h3rk : IsKRanked X 3) {a b c : X}
    (hT : @IsTriangle (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl a) (Sum.inl b) (Sum.inl c)) : IsTriangle a b c := by
  let := spreadCompletionLiner h3rk
  have hab : a ≠ b := fun h => hT.ne_ab (congrArg Sum.inl h)
  have hc_not : c ∉ line a b := fun h => hT.not_mem_line_ab ((inl_mem_line_iff h3rk a b c).mpr h)
  have hpl := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hc_not
  rw [← flatHull_pair a b, flatHull_insert_flatHull] at hpl
  have hset : ({c, a, b} : Set X) = {a, b, c} := by
    ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  change rank ({a, b, c} : Set X) = 3
  rw [← rank_flatHull, ← hset]; exact hpl.2

private lemma inter_line_inl_eq_singleton (h3rk : IsKRanked X 3) {a b c d p : X}
    (h : @line (SpreadCompletion X) (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line (SpreadCompletion X) (spreadCompletionLiner h3rk) (Sum.inl c) (Sum.inl d) =
      {Sum.inl p}) :
    line a b ∩ line c d = {p} := by
  let := spreadCompletionLiner h3rk
  ext t
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, ← inl_mem_line_iff h3rk]
  constructor
  · intro ht
    have : (Sum.inl t : SpreadCompletion X) ∈ ({Sum.inl p} : Set (SpreadCompletion X)) :=
      h ▸ ht
    exact Sum.inl.inj (Set.mem_singleton_iff.mp this)
  · rintro rfl
    exact (Set.mem_inter_iff _ _ _).mp (h ▸ Set.mem_singleton (Sum.inl t))

private lemma inter_line_inl_eq_empty_of_inr (h3rk : IsKRanked X 3) {a b c d : X}
    {q : Boundary X}
    (h : @line (SpreadCompletion X) (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line (SpreadCompletion X) (spreadCompletionLiner h3rk) (Sum.inl c) (Sum.inl d) =
      {Sum.inr q}) :
    line a b ∩ line c d = ∅ := by
  let := spreadCompletionLiner h3rk
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ⟨ht1, ht2⟩
  have hmem : (Sum.inl t : SpreadCompletion X) ∈ ({Sum.inr q} : Set (SpreadCompletion X)) :=
    h ▸ ⟨(inl_mem_line_iff h3rk a b t).mpr ht1, (inl_mem_line_iff h3rk c d t).mpr ht2⟩
  cases hmem

private lemma areParallel_of_concurrent_boundary (h3rk : IsKRanked X 3)
    (hPlane : IsPlaneLiner X) {d : Boundary X} {a a' b b' c c' : X}
    (haa' : a ≠ a') (hbb' : b ≠ b') (hcc' : c ≠ c')
    (hd_a : (Sum.inr d : SpreadCompletion X) ∈
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl a'))
    (hd_b : (Sum.inr d : SpreadCompletion X) ∈
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl b'))
    (hd_c : (Sum.inr d : SpreadCompletion X) ∈
      @line _ (spreadCompletionLiner h3rk) (Sum.inl c) (Sum.inl c'))
    (hAB : line a a' ≠ line b b') (hAC : line a a' ≠ line c c') (hBC : line b b' ≠ line c c') :
    AreParallel ({line a a', line b b', line c c'} : Set (Set X)) := by
  let := spreadCompletionLiner h3rk
  have hpar_pair : ∀ {u u' v v' : X}, u ≠ u' → v ≠ v' →
      (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl u) (Sum.inl u') →
      (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl v) (Sum.inl v') →
      line u u' ≠ line v v' → IsParallel (line u u') (line v v') := by
    intro u u' v v' huu' hvv' hdu hdv hne
    have hdisj : line u u' ∩ line v v' = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ⟨ht1, ht2⟩
      have hEq : line (Sum.inl u : SpreadCompletion X) (Sum.inl u') =
          line (Sum.inl v) (Sum.inl v') :=
        IsLine.eq_of_mem_two ⟨Sum.inl u, Sum.inl u', fun h => huu' (Sum.inl.inj h), rfl⟩
          ⟨Sum.inl v, Sum.inl v', fun h => hvv' (Sum.inl.inj h), rfl⟩
          ((inl_mem_line_iff h3rk u u' t).mpr ht1) hdu
          ((inl_mem_line_iff h3rk v v' t).mpr ht2) hdv (by simp)
      exact line_inl_ne_of_ne h3rk hne hEq
    exact (isParallel_lines_iff h3rk ⟨u, u', huu', rfl⟩ ⟨v, v', hvv', rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj⟩
  refine ⟨?_, ?_⟩
  · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
    rcases hL with rfl | rfl | rfl
    · exact ⟨a, a', haa', rfl⟩
    · exact ⟨b, b', hbb', rfl⟩
    · exact ⟨c, c', hcc', rfl⟩
  · intro L hL M hM; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL hM
    rcases hL with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl
    all_goals first
      | exact isParallel_refl _
      | exact hpar_pair haa' hbb' hd_a hd_b hAB
      | exact (hpar_pair haa' hbb' hd_a hd_b hAB).symm
      | exact hpar_pair haa' hcc' hd_a hd_c hAC
      | exact (hpar_pair haa' hcc' hd_a hd_c hAC).symm
      | exact hpar_pair hbb' hcc' hd_b hd_c hBC
      | exact (hpar_pair hbb' hcc' hd_b hd_c hBC).symm

/-- **Claims 10.9.2–10.9.4.** Basic incidence properties of the 10-point Desargues configuration
in a projective plane. -/
private lemma desargues_config_props {Y : Type u} [Liner Y]
    {o a b c a' b' c' x y z : Y}
    (hdisj : DisjointTriangles a b c a' b' c')
    (ho : ArePerspectiveFrom o a b c a' b' c')
    (hab : line a b ∩ line a' b' = {x})
    (hbc : line b c ∩ line b' c' = {y})
    (hac : line a c ∩ line a' c' = {z}) :
    (x ∉ line o a ∧ x ∉ line o b ∧ y ∉ line o b ∧ y ∉ line o c ∧
      z ∉ line o a ∧ z ∉ line o c) ∧
    (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
    (∀ u ∈ ({a, b, c, a', b', c'} : Set Y),
      u ∉ line x y ∧ u ∉ line y z ∧ u ∉ line x z) := by
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set Y)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set Y)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set Y)) (h ▸ by simp)
  have hx_m : x ∈ line a b ∧ x ∈ line a' b' := by
    rw [← Set.mem_inter_iff, hab]; exact Set.mem_singleton x
  have hy_m : y ∈ line b c ∧ y ∈ line b' c' := by
    rw [← Set.mem_inter_iff, hbc]; exact Set.mem_singleton y
  have hz_m : z ∈ line a c ∧ z ∈ line a' c' := by
    rw [← Set.mem_inter_iff, hac]; exact Set.mem_singleton z
  have hnot_ray : ∀ {u v u' v' p : Y}, IsLine (line o u) → line o u = line o u' →
      u ≠ u' → u ≠ v → u' ≠ v' → o ∉ line u v → o ∉ line u' v' →
      p ∈ line u v → p ∈ line u' v' → p ∉ line o u := by
    intro u v u' v' p hLu heq huu' huv hu'v' ho1 ho2 hp1 hp2 hpL
    have hpu : p = u := by
      by_contra hne
      have hEq : line o u = line u v :=
        hLu.eq_of_mem_two ⟨u, v, huv, rfl⟩ hpL (pair_subset_line o u (by simp))
          hp1 (pair_subset_line u v (by simp)) hne
      exact ho1 (hEq ▸ pair_subset_line o u (by simp))
    have hpu' : p = u' := by
      by_contra hne
      have hEq : line o u' = line u' v' :=
        (heq ▸ hLu).eq_of_mem_two ⟨u', v', hu'v', rfl⟩ (heq ▸ hpL)
          (pair_subset_line o u' (by simp)) hp2 (pair_subset_line u' v' (by simp)) hne
      exact ho2 (hEq ▸ pair_subset_line o u' (by simp))
    exact huu' (hpu.symm.trans hpu')
  have hx_oa : x ∉ line o a := hnot_ray ho.2.2.1 ho.2.2.2.2.2.1 haa' ho.1.ne_ab ho.2.1.ne_ab
    ho.o_not_mem_ab ho.o_not_mem_a'b' hx_m.1 hx_m.2
  have hx_ob : x ∉ line o b := hnot_ray ho.2.2.2.1 ho.2.2.2.2.2.2.1 hbb' ho.1.ne_ab.symm
    ho.2.1.ne_ab.symm (line_comm a b ▸ ho.o_not_mem_ab) (line_comm a' b' ▸ ho.o_not_mem_a'b')
    (line_comm a b ▸ hx_m.1) (line_comm a' b' ▸ hx_m.2)
  have hy_ob : y ∉ line o b := hnot_ray ho.2.2.2.1 ho.2.2.2.2.2.2.1 hbb' ho.1.ne_bc ho.2.1.ne_bc
    ho.o_not_mem_bc ho.o_not_mem_b'c' hy_m.1 hy_m.2
  have hy_oc : y ∉ line o c := hnot_ray ho.2.2.2.2.1 ho.2.2.2.2.2.2.2.1 hcc' ho.1.ne_bc.symm
    ho.2.1.ne_bc.symm (line_comm b c ▸ ho.o_not_mem_bc) (line_comm b' c' ▸ ho.o_not_mem_b'c')
    (line_comm b c ▸ hy_m.1) (line_comm b' c' ▸ hy_m.2)
  have hz_oa : z ∉ line o a := hnot_ray ho.2.2.1 ho.2.2.2.2.2.1 haa' ho.1.ne_ac ho.2.1.ne_ac
    ho.o_not_mem_ac ho.o_not_mem_a'c' hz_m.1 hz_m.2
  have hz_oc : z ∉ line o c := hnot_ray ho.2.2.2.2.1 ho.2.2.2.2.2.2.2.1 hcc' ho.1.ne_ac.symm
    ho.2.1.ne_ac.symm (line_comm a c ▸ ho.o_not_mem_ac) (line_comm a' c' ▸ ho.o_not_mem_a'c')
    (line_comm a c ▸ hz_m.1) (line_comm a' c' ▸ hz_m.2)
  have hxy : x ≠ y := fun h => by
    have hxb : x ≠ b := fun h2 => hx_ob (by rw [h2]; exact pair_subset_line o b (by simp))
    have hEq : line a b = line b c :=
      IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨b, c, ho.1.ne_bc, rfl⟩
        hx_m.1 (pair_subset_line a b (by simp)) (h ▸ hy_m.1) (pair_subset_line b c (by simp)) hxb
    exact ho.1.not_mem_line_ab (hEq ▸ pair_subset_line b c (by simp))
  have hxz : x ≠ z := fun h => by
    have hxa : x ≠ a := fun h2 => hx_oa (by rw [h2]; exact pair_subset_line o a (by simp))
    have hEq : line a b = line a c :=
      IsLine.eq_of_mem_two ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩
        hx_m.1 (pair_subset_line a b (by simp)) (h ▸ hz_m.1) (pair_subset_line a c (by simp)) hxa
    exact ho.1.not_mem_line_ab (hEq ▸ pair_subset_line a c (by simp))
  have hyz : y ≠ z := fun h => by
    have hyc : y ≠ c := fun h2 => hy_oc (by rw [h2]; exact pair_subset_line o c (by simp))
    have hEq : line b c = line a c :=
      IsLine.eq_of_mem_two ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨a, c, ho.1.ne_ac, rfl⟩
        hy_m.1 (pair_subset_line b c (by simp)) (h ▸ hz_m.1) (pair_subset_line a c (by simp)) hyc
    exact ho.1.not_mem_line_ac (hEq ▸ pair_subset_line b c (by simp))
  have hnot_line : ∀ {u v w p q : Y}, IsTriangle u v w → p ≠ q →
      p ∈ line u v → q ∈ line v w → p ≠ u → p ≠ v → q ≠ v → q ≠ w →
      u ∉ line p q ∧ v ∉ line p q ∧ w ∉ line p q := by
    intro u v w p q hT hpq hp_uv hq_vw hpu hpv hqv hqw
    have hu : u ∉ line p q := fun hu_pq => by
      have hv_pq : v ∈ line p q :=
        (line_eq_of_mem (pair_subset_line p q (by simp)) hu_pq hpu).symm.trans
          (line_eq_of_mem hp_uv (pair_subset_line u v (by simp)) hpu) ▸
          pair_subset_line u v (by simp)
      have hw_pq : w ∈ line p q :=
        (line_eq_of_mem (pair_subset_line p q (by simp)) hv_pq hqv).symm.trans
          (line_eq_of_mem hq_vw (pair_subset_line v w (by simp)) hqv) ▸
          pair_subset_line v w (by simp)
      have hsub : ({u, v, w} : Set Y) ⊆ line p q := by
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
  have hxy1 := hnot_line ho.1 hxy hx_m.1 hy_m.1
    (fun h => hx_oa (by rw [h]; exact pair_subset_line o a (by simp)))
    (fun h => hx_ob (by rw [h]; exact pair_subset_line o b (by simp)))
    (fun h => hy_ob (by rw [h]; exact pair_subset_line o b (by simp)))
    (fun h => hy_oc (by rw [h]; exact pair_subset_line o c (by simp)))
  have hxy2 := hnot_line ho.2.1 hxy hx_m.2 hy_m.2
    (fun h => hx_oa (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)))
    (fun h => hx_ob (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line o b' (by simp)))
    (fun h => hy_ob (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line o b' (by simp)))
    (fun h => hy_oc (by rw [h, ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp)))
  have hT1_bca : IsTriangle b c a := by
    unfold IsTriangle
    have h : ({b, c, a} : Set Y) = {a, b, c} := by ext t; simp; tauto
    rw [h]; exact ho.1
  have hT2_bca : IsTriangle b' c' a' := by
    unfold IsTriangle
    have h : ({b', c', a'} : Set Y) = {a', b', c'} := by ext t; simp; tauto
    rw [h]; exact ho.2.1
  have hyz1 := hnot_line hT1_bca hyz hy_m.1 (line_comm a c ▸ hz_m.1)
    (fun h => hy_ob (by rw [h]; exact pair_subset_line o b (by simp)))
    (fun h => hy_oc (by rw [h]; exact pair_subset_line o c (by simp)))
    (fun h => hz_oc (by rw [h]; exact pair_subset_line o c (by simp)))
    (fun h => hz_oa (by rw [h]; exact pair_subset_line o a (by simp)))
  have hyz2 := hnot_line hT2_bca hyz hy_m.2 (line_comm a' c' ▸ hz_m.2)
    (fun h => hy_ob (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line o b' (by simp)))
    (fun h => hy_oc (by rw [h, ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp)))
    (fun h => hz_oc (by rw [h, ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp)))
    (fun h => hz_oa (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)))
  have hT1_bac : IsTriangle b a c := by
    unfold IsTriangle
    have h : ({b, a, c} : Set Y) = {a, b, c} := by ext t; simp; tauto
    rw [h]; exact ho.1
  have hT2_bac : IsTriangle b' a' c' := by
    unfold IsTriangle
    have h : ({b', a', c'} : Set Y) = {a', b', c'} := by ext t; simp; tauto
    rw [h]; exact ho.2.1
  have hxz1 := hnot_line hT1_bac hxz (line_comm a b ▸ hx_m.1) hz_m.1
    (fun h => hx_ob (by rw [h]; exact pair_subset_line o b (by simp)))
    (fun h => hx_oa (by rw [h]; exact pair_subset_line o a (by simp)))
    (fun h => hz_oa (by rw [h]; exact pair_subset_line o a (by simp)))
    (fun h => hz_oc (by rw [h]; exact pair_subset_line o c (by simp)))
  have hxz2 := hnot_line hT2_bac hxz (line_comm a' b' ▸ hx_m.2) hz_m.2
    (fun h => hx_ob (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line o b' (by simp)))
    (fun h => hx_oa (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)))
    (fun h => hz_oa (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)))
    (fun h => hz_oc (by rw [h, ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp)))
  refine ⟨⟨hx_oa, hx_ob, hy_ob, hy_oc, hz_oa, hz_oc⟩, ⟨hxy, hxz, hyz⟩, ?_⟩
  intro u hu; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hxy1.1, hyz1.2.2, hxz1.2.1⟩
  · exact ⟨hxy1.2.1, hyz1.1, hxz1.1⟩
  · exact ⟨hxy1.2.2, hyz1.2.1, hxz1.2.2⟩
  · exact ⟨hxy2.1, hyz2.2.2, hxz2.2.1⟩
  · exact ⟨hxy2.2.1, hyz2.1, hxz2.1⟩
  · exact ⟨hxy2.2.2, hyz2.2.1, hxz2.2.2⟩

/-- Case 0 of Theorem 10.9.1: all 10 points lie in `X`. -/
private lemma spreadCompletion_desargues_case0 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPlane : IsPlaneLiner X)
    {o a b c a' b' c' x y z : X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inl c') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl z : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have hdjX : DisjointTriangles a b c a' b' c' := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    refine not_mem_of_inter_eq_empty hdisj (x := Sum.inl t) ?_ ?_
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ⊢
      rcases ht1 with rfl | rfl | rfl <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2 ⊢
      rcases ht2 with rfl | rfl | rfl <;> simp
  have hperspX : AreCentrallyPerspective a b c a' b' c' :=
    ⟨o, isTriangle_of_inl h3rk ho.1, isTriangle_of_inl h3rk ho.2.1,
      ⟨o, a, fun h => ho.ne_oa (congrArg Sum.inl h), rfl⟩,
      ⟨o, b, fun h => ho.ne_ob (congrArg Sum.inl h), rfl⟩,
      ⟨o, c, fun h => ho.ne_oc (congrArg Sum.inl h), rfl⟩,
      by rw [← inl_preimage_line h3rk o a, ← inl_preimage_line h3rk o a', ho.2.2.2.2.2.1],
      by rw [← inl_preimage_line h3rk o b, ← inl_preimage_line h3rk o b', ho.2.2.2.2.2.2.1],
      by rw [← inl_preimage_line h3rk o c, ← inl_preimage_line h3rk o c', ho.2.2.2.2.2.2.2.1],
      fun h => ho.2.2.2.2.2.2.2.2.1 (by
        have haa' : a ≠ a' := fun h2 =>
          not_mem_of_inter_eq_empty hdjX (by simp : a ∈ ({a, b, c} : Set X)) (h2 ▸ by simp)
        exact IsLine.eq_of_mem_two ho.2.2.1 ho.2.2.2.1
          (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
          (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
          (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
          ((inl_mem_line_iff h3rk o b a).mpr (h ▸ pair_subset_line o a (by simp))) ho.ne_oa),
      fun h => ho.2.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two ho.2.2.1 ho.2.2.2.2.1
        (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        ((inl_mem_line_iff h3rk o c a).mpr (h ▸ pair_subset_line o a (by simp))) ho.ne_oa),
      fun h => ho.2.2.2.2.2.2.2.2.2.2 (IsLine.eq_of_mem_two ho.2.2.2.1 ho.2.2.2.2.1
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        ((inl_mem_line_iff h3rk o c b).mpr (h ▸ pair_subset_line o b (by simp))) ho.ne_ob)⟩
  have hT_rk := hDes Set.univ ⟨isFlat_univ, hPlane⟩ a b c a' b' c'
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hdjX hperspX
  change rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 0 ∨
    _ at hT_rk
  rw [inter_line_inl_eq_singleton h3rk hab, inter_line_inl_eq_singleton h3rk hbc,
    inter_line_inl_eq_singleton h3rk hac] at hT_rk
  have hset : ({x} ∪ {y} ∪ {z} : Set X) = {x, y, z} := by
    ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  rw [hset] at hT_rk
  have hrk2 : rank ({x, y, z} : Set X) = 2 := by
    rcases hT_rk with h0 | h2
    · exfalso; exact rank_ne_zero_of_nonempty ⟨x, by simp⟩ h0
    · exact h2
  have hL : IsLine (flatHull ({x, y, z} : Set X)) :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hrk2]⟩
  have hz_xy : z ∈ line x y := by
    rw [hL.line_eq (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hxy]
    exact subset_flatHull _ (by simp)
  exact (inl_mem_line_iff h3rk x y z).mpr hz_xy

/-- Case 1.1 of Theorem 10.9.1: `o ∈ Boundary X`, all other 9 points in `X`. -/
private lemma spreadCompletion_desargues_case1_1 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {d : Boundary X} {a b c a' b' c' x y z : X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inr d) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inl c') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl z : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl a : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl b : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl c : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hda : (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl a') := by
    have hEq : line (Sum.inr d : SpreadCompletion X) (Sum.inl a) = line (Sum.inl a) (Sum.inl a') :=
      (line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl a) (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl a') (by simp))
        (fun h => haa' (Sum.inl.inj h))).symm
    exact hEq ▸ pair_subset_line (Sum.inr d) (Sum.inl a) (by simp)
  have hdb : (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl b) (Sum.inl b') := by
    have hEq : line (Sum.inr d : SpreadCompletion X) (Sum.inl b) = line (Sum.inl b) (Sum.inl b') :=
      (line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl b) (by simp))
        (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl b') (by simp))
        (fun h => hbb' (Sum.inl.inj h))).symm
    exact hEq ▸ pair_subset_line (Sum.inr d) (Sum.inl b) (by simp)
  have hdc : (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl c) (Sum.inl c') := by
    have hEq : line (Sum.inr d : SpreadCompletion X) (Sum.inl c) = line (Sum.inl c) (Sum.inl c') :=
      (line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl c) (by simp))
        (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl c') (by simp))
        (fun h => hcc' (Sum.inl.inj h))).symm
    exact hEq ▸ pair_subset_line (Sum.inr d) (Sum.inl c) (by simp)
  have hAB : line a a' ≠ line b b' := fun h => ho.2.2.2.2.2.2.2.2.1 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl a') (by simp))
      (fun h2 => haa' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl b') (by simp))
      (fun h2 => hbb' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl a', fun h2 => haa' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl b, Sum.inl b', fun h2 => hbb' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      ((inl_mem_line_iff h3rk b b' a).mpr (h ▸ pair_subset_line a a' (by simp)))
      ((inl_mem_line_iff h3rk b b' a').mpr (h ▸ pair_subset_line a a' (by simp)))
      (fun h2 => haa' (Sum.inl.inj h2)))
  have hAC : line a a' ≠ line c c' := fun h => ho.2.2.2.2.2.2.2.2.2.1 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl a') (by simp))
      (fun h2 => haa' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl c') (by simp))
      (fun h2 => hcc' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl a', fun h2 => haa' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl c, Sum.inl c', fun h2 => hcc' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      ((inl_mem_line_iff h3rk c c' a).mpr (h ▸ pair_subset_line a a' (by simp)))
      ((inl_mem_line_iff h3rk c c' a').mpr (h ▸ pair_subset_line a a' (by simp)))
      (fun h2 => haa' (Sum.inl.inj h2)))
  have hBC : line b b' ≠ line c c' := fun h => ho.2.2.2.2.2.2.2.2.2.2 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl b') (by simp))
      (fun h2 => hbb' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr d) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr d) (Sum.inl c') (by simp))
      (fun h2 => hcc' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl b, Sum.inl b', fun h2 => hbb' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl c, Sum.inl c', fun h2 => hcc' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl b) (Sum.inl b') (by simp))
      (pair_subset_line (Sum.inl b) (Sum.inl b') (by simp))
      ((inl_mem_line_iff h3rk c c' b).mpr (h ▸ pair_subset_line b b' (by simp)))
      ((inl_mem_line_iff h3rk c c' b').mpr (h ▸ pair_subset_line b b' (by simp)))
      (fun h2 => hbb' (Sum.inl.inj h2)))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane haa' hbb' hcc' hda hdb hdc hAB hAC hBC
  have hcol := parallel_desargues_collinear hDes hPA hReg hpar hAB hAC hBC
    (pair_subset_line a a' (by simp)) (pair_subset_line a a' (by simp))
    (pair_subset_line b b' (by simp)) (pair_subset_line b b' (by simp))
    (pair_subset_line c c' (by simp)) (pair_subset_line c c' (by simp))
    (inter_line_inl_eq_singleton h3rk hab) (inter_line_inl_eq_singleton h3rk hbc)
    (inter_line_inl_eq_singleton h3rk hac)
  have hrk2 : rank ({x, y, z} : Set X) = 2 := by
    apply le_antisymm hcol
    have hsub : ({x, y} : Set X) ⊆ {x, y, z} := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
    have h2 : rank ({x, y} : Set X) = 2 := by
      rw [← rank_flatHull, flatHull_pair]
      exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2
    exact h2 ▸ rank_mono hsub
  have hL : IsLine (flatHull ({x, y, z} : Set X)) :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hrk2]⟩
  have hz_xy : z ∈ line x y := by
    rw [hL.line_eq (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hxy]
    exact subset_flatHull _ (by simp)
  exact (inl_mem_line_iff h3rk x y z).mpr hz_xy

/-- Case 1.2 of Theorem 10.9.1: `z ∈ Boundary X`, all other 9 points in `X`. -/
private lemma spreadCompletion_desargues_case1_2 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {o a b c a' b' c' x y : X} {dz : Boundary X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inl c') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hdjX : DisjointTriangles a b c a' b' c' := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    refine not_mem_of_inter_eq_empty hdisj (x := Sum.inl t) ?_ ?_
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ⊢
      rcases ht1 with rfl | rfl | rfl <;> simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht2 ⊢
      rcases ht2 with rfl | rfl | rfl <;> simp
  have hperspX : AreCentrallyPerspective a b c a' b' c' :=
    ⟨o, isTriangle_of_inl h3rk ho.1, isTriangle_of_inl h3rk ho.2.1,
      ⟨o, a, fun h => ho.ne_oa (congrArg Sum.inl h), rfl⟩,
      ⟨o, b, fun h => ho.ne_ob (congrArg Sum.inl h), rfl⟩,
      ⟨o, c, fun h => ho.ne_oc (congrArg Sum.inl h), rfl⟩,
      by rw [← inl_preimage_line h3rk o a, ← inl_preimage_line h3rk o a', ho.2.2.2.2.2.1],
      by rw [← inl_preimage_line h3rk o b, ← inl_preimage_line h3rk o b', ho.2.2.2.2.2.2.1],
      by rw [← inl_preimage_line h3rk o c, ← inl_preimage_line h3rk o c', ho.2.2.2.2.2.2.2.1],
      fun h => ho.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two ho.2.2.1 ho.2.2.2.1
        (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        ((inl_mem_line_iff h3rk o b a).mpr (h ▸ pair_subset_line o a (by simp))) ho.ne_oa),
      fun h => ho.2.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two ho.2.2.1 ho.2.2.2.2.1
        (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        ((inl_mem_line_iff h3rk o c a).mpr (h ▸ pair_subset_line o a (by simp))) ho.ne_oa),
      fun h => ho.2.2.2.2.2.2.2.2.2.2 (IsLine.eq_of_mem_two ho.2.2.2.1 ho.2.2.2.2.1
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        ((inl_mem_line_iff h3rk o c b).mpr (h ▸ pair_subset_line o b (by simp))) ho.ne_ob)⟩
  obtain ⟨y', hy'x, hy'_eq, hxy'_ac, _⟩ := theorem_10_7_1 hDes hProcl hPlane hdjX hperspX
    (inter_line_inl_eq_empty_of_inr h3rk hac) (inter_line_inl_eq_singleton h3rk hab)
  have hy'y : y' = y := Set.singleton_eq_singleton_iff.mp
    (hy'_eq.symm.trans (inter_line_inl_eq_singleton h3rk hbc))
  rw [hy'y] at hxy'_ac hy'x
  obtain ⟨p, hp_xy, hp_ac⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlaneS⟩
    ⟨Sum.inl x, Sum.inl y, fun h => hy'x (Sum.inl.inj h).symm, rfl⟩
    ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
  cases p with
  | inl t =>
    exfalso
    exact Set.notMem_empty t (hxy'_ac ▸
      ⟨(inl_mem_line_iff h3rk x y t).mp hp_xy, (inl_mem_line_iff h3rk a c t).mp hp_ac⟩)
  | inr d =>
    have hdz_ac : (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl c) :=
      ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).1
    have hd_eq_dz : d = dz := by
      have h1 := (spreadCompletion_line_inter_carrier h3rk ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩
        ⟨a, Set.mem_preimage.mpr
          (pair_subset_line (Sum.inl a) (Sum.inl c) (Set.mem_insert _ _))⟩).2 dz hdz_ac
      have hp_mem : (Sum.inr d : SpreadCompletion X) ∈
          insert (Sum.inr dz) (Sum.inl '' (Sum.inl ⁻¹' line (Sum.inl a) (Sum.inl c))) :=
        h1.2 ▸ hp_ac
      simp only [Set.mem_insert_iff, Set.mem_image] at hp_mem
      rcases hp_mem with heq | ⟨_, _, hcontra⟩
      · exact Sum.inr.inj heq
      · cases hcontra
    exact hd_eq_dz ▸ hp_xy

/-- Case 1.3 of Theorem 10.9.1: `c' ∈ Boundary X`, all other 9 points in `X`. -/
private lemma spreadCompletion_desargues_case1_3 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {o a b c a' b' x y z : X} {dc' : Boundary X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inr dc'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inr dc'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inr dc') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inr dc') = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl z : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have hxz : x ≠ z := fun h => hprops.2.1.2.1 (congrArg Sum.inl h)
  have hyz : y ≠ z := fun h => hprops.2.1.2.2 (congrArg Sum.inl h)
  have hza' : z ≠ a' := fun h =>
    hprops.1.2.2.2.2.1 (h ▸ ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inl o) (Sum.inl a') (by simp))
  have hyb' : y ≠ b' := fun h =>
    hprops.1.2.2.1 (h ▸ ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inl o) (Sum.inl b') (by simp))
  have hoc : o ≠ c := fun h => ho.ne_oc (congrArg Sum.inl h)
  have hza'_eq : line (Sum.inl z : SpreadCompletion X) (Sum.inl a') =
      line (Sum.inl a') (Sum.inr dc') :=
    line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inl z))).2
      (pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp)) (fun h => hza' (Sum.inl.inj h))
  have hyb'_eq : line (Sum.inl y : SpreadCompletion X) (Sum.inl b') =
      line (Sum.inl b') (Sum.inr dc') :=
    line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
      (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)) (fun h => hyb' (Sum.inl.inj h))
  have hdc'_a : (Sum.inr dc' : SpreadCompletion X) ∈ line (Sum.inl z) (Sum.inl a') :=
    hza'_eq.symm ▸ pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp)
  have hdc'_b : (Sum.inr dc' : SpreadCompletion X) ∈ line (Sum.inl y) (Sum.inl b') :=
    hyb'_eq.symm ▸ pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)
  have hdc'_c : (Sum.inr dc' : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inl c) :=
    ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp)
  have hAB : line z a' ≠ line y b' := fun h => by
    have hEq : line (Sum.inl a' : SpreadCompletion X) (Sum.inr dc') =
        line (Sum.inl b') (Sum.inr dc') := by
      rw [← hza'_eq, ← hyb'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl z, Sum.inl a', fun h2 => hza' (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl y, Sum.inl b', fun h2 => hyb' (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl z) (Sum.inl a') (by simp))
        (pair_subset_line (Sum.inl z) (Sum.inl a') (by simp))
        ((inl_mem_line_iff h3rk y b' z).mpr (h ▸ pair_subset_line z a' (by simp)))
        ((inl_mem_line_iff h3rk y b' a').mpr (h ▸ pair_subset_line z a' (by simp)))
        (fun h2 => hza' (Sum.inl.inj h2))
    exact ho.2.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp))
  have hAC : line z a' ≠ line o c := fun h => by
    have hEq : line (Sum.inl a' : SpreadCompletion X) (Sum.inr dc') =
        line (Sum.inl o) (Sum.inl c) := by
      rw [← hza'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl z, Sum.inl a', fun h2 => hza' (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl o, Sum.inl c, ho.ne_oc, rfl⟩
        (pair_subset_line (Sum.inl z) (Sum.inl a') (by simp))
        (pair_subset_line (Sum.inl z) (Sum.inl a') (by simp))
        ((inl_mem_line_iff h3rk o c z).mpr (h ▸ pair_subset_line z a' (by simp)))
        ((inl_mem_line_iff h3rk o c a').mpr (h ▸ pair_subset_line z a' (by simp)))
        (fun h2 => hza' (Sum.inl.inj h2))
    exact ho.o_not_mem_a'c' (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
  have hBC : line y b' ≠ line o c := fun h => by
    have hEq : line (Sum.inl b' : SpreadCompletion X) (Sum.inr dc') =
        line (Sum.inl o) (Sum.inl c) := by
      rw [← hyb'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl y, Sum.inl b', fun h2 => hyb' (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl o, Sum.inl c, ho.ne_oc, rfl⟩
        (pair_subset_line (Sum.inl y) (Sum.inl b') (by simp))
        (pair_subset_line (Sum.inl y) (Sum.inl b') (by simp))
        ((inl_mem_line_iff h3rk o c y).mpr (h ▸ pair_subset_line y b' (by simp)))
        ((inl_mem_line_iff h3rk o c b').mpr (h ▸ pair_subset_line y b' (by simp)))
        (fun h2 => hyb' (Sum.inl.inj h2))
    exact ho.o_not_mem_b'c' (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane hza' hyb' hoc
    hdc'_a hdc'_b hdc'_c hAB hAC hBC
  -- Triangles a' o b' and z c y on parallel lines A = line z a', C = line o c, B = line y b'
  have hpar_ACB : AreParallel ({line z a', line o c, line y b'} : Set (Set X)) := by
    have hset : ({line z a', line o c, line y b'} : Set (Set X)) =
        {line z a', line y b', line o c} := by ext L; simp; tauto
    rwa [hset]
  have ha'_o_zc : line a' o ∩ line z c = {a} := by
    apply inter_line_inl_eq_singleton h3rk
    have h1 : line (Sum.inl a' : SpreadCompletion X) (Sum.inl o) =
        line (Sum.inl o) (Sum.inl a) := by
      rw [line_comm, ho.2.2.2.2.2.1]
    have h2 : line (Sum.inl z : SpreadCompletion X) (Sum.inl c) =
        line (Sum.inl a) (Sum.inl c) :=
      line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inl z))).1
        (pair_subset_line (Sum.inl a) (Sum.inl c) (by simp))
        (fun h => hprops.1.2.2.2.2.2
        (by rw [h]; exact pair_subset_line (Sum.inl o) (Sum.inl c) (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inl a) (by simp),
        pair_subset_line (Sum.inl a) (Sum.inl c) (by simp)⟩, fun t ht => by
        by_contra hta
        have hEq := IsLine.eq_of_mem_two ho.2.2.1 ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
          ht.2 (pair_subset_line (Sum.inl a) (Sum.inl c) (by simp)) hta
        exact ho.o_not_mem_ac (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))⟩
  have ho_b'_cy : line o b' ∩ line c y = {b} := by
    apply inter_line_inl_eq_singleton h3rk
    have h1 : line (Sum.inl o : SpreadCompletion X) (Sum.inl b') =
        line (Sum.inl o) (Sum.inl b) := ho.2.2.2.2.2.2.1.symm
    have h2 : line (Sum.inl c : SpreadCompletion X) (Sum.inl y) =
        line (Sum.inl b) (Sum.inl c) :=
      line_eq_of_mem (pair_subset_line (Sum.inl b) (Sum.inl c) (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1
        (fun h => hprops.1.2.2.2.1 (h ▸ pair_subset_line (Sum.inl o) (Sum.inl c) (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inl b) (by simp),
        pair_subset_line (Sum.inl b) (Sum.inl c) (by simp)⟩, fun t ht => by
        by_contra htb
        have hEq := IsLine.eq_of_mem_two ho.2.2.2.1 ⟨Sum.inl b, Sum.inl c, ho.1.ne_bc, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
          ht.2 (pair_subset_line (Sum.inl b) (Sum.inl c) (by simp)) htb
        exact ho.o_not_mem_bc (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))⟩
  have hab_X : line a b ∩ line a' b' = {x} := inter_line_inl_eq_singleton h3rk hab
  have ha'b'_ne_zy : line a' b' ≠ line z y := fun h =>
    (hprops.2.2 (Sum.inl a') (by simp)).2.1
      ((inl_mem_line_iff h3rk y z a').mpr (by
        rw [line_comm, ← h]; exact pair_subset_line a' b' (by simp)))
  have hne_emp : (line a' b' ∩ line z y).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpar_side : IsParallel (line a' b') (line z y) :=
      (isParallel_lines_iff h3rk ⟨a', b', fun h => ho.2.1.ne_ab (congrArg Sum.inl h), rfl⟩
        ⟨z, y, hyz.symm, rfl⟩).mpr ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hemp⟩
    obtain ⟨b'', ⟨hb''_eq, hsub⟩, _⟩ := parallel_desargues_axis hDes hPA hReg hpar_ACB
      hAC hAB hBC.symm (pair_subset_line z a' (by simp)) (pair_subset_line z a' (by simp))
      (pair_subset_line o c (by simp)) (pair_subset_line o c (by simp))
      (pair_subset_line y b' (by simp)) (pair_subset_line y b' (by simp))
      hpar_side ha'_o_zc
    have hb''b : b'' = b := Set.singleton_eq_singleton_iff.mp (hb''_eq.symm.trans ho_b'_cy)
    rw [hb''b] at hsub
    have hpar_ab : IsParallel (line a b) (line a' b') := by
      have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
        (isFlat_line a b) (isFlat_line a' b')
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
              ⟨a, b, fun h => ho.1.ne_ab (congrArg Sum.inl h), rfl⟩).2,
            ((isLine_iff_isFlat_and_rank_eq_two _).mp
              ⟨a', b', fun h => ho.2.1.ne_ab (congrArg Sum.inl h), rfl⟩).2])
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
              ⟨a', b', fun h => ho.2.1.ne_ab (congrArg Sum.inl h), rfl⟩).2]; norm_num)
      exact ⟨hsub, hcomm.mp hsub⟩
    have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b')
      (hab_X ▸ Set.singleton_nonempty x)).mp hpar_ab
    have h1 : a = x := Set.mem_singleton_iff.mp
      (hab_X ▸ ⟨pair_subset_line a b (by simp), hEq ▸ pair_subset_line a b (by simp)⟩)
    exact hprops.1.1 (h1 ▸ pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
  obtain ⟨x', hx'_a'b', hx'_zy⟩ := hne_emp
  have hx'_eq : line a' b' ∩ line z y = {x'} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hx'_a'b', hx'_zy⟩, fun t ht => by
      by_contra htx'
      exact ha'b'_ne_zy (IsLine.eq_of_mem_two
        ⟨a', b', fun h => ho.2.1.ne_ab (congrArg Sum.inl h), rfl⟩ ⟨z, y, hyz.symm, rfl⟩
        ht.1 hx'_a'b' ht.2 hx'_zy htx')⟩
  have hcol := parallel_desargues_collinear hDes hPA hReg hpar_ACB hAC hAB hBC.symm
    (pair_subset_line z a' (by simp)) (pair_subset_line z a' (by simp))
    (pair_subset_line o c (by simp)) (pair_subset_line o c (by simp))
    (pair_subset_line y b' (by simp)) (pair_subset_line y b' (by simp))
    ha'_o_zc ho_b'_cy hx'_eq
  have hab_ne : a ≠ b := fun h => ho.1.ne_ab (congrArg Sum.inl h)
  have hrk2 : rank ({a, b, x'} : Set X) = 2 := by
    apply le_antisymm hcol
    have hsub : ({a, b} : Set X) ⊆ {a, b, x'} := by
      intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
    have h2 : rank ({a, b} : Set X) = 2 := by
      rw [← rank_flatHull, flatHull_pair]
      exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab_ne, rfl⟩).2
    exact h2 ▸ rank_mono hsub
  have hL : IsLine (flatHull ({a, b, x'} : Set X)) :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hrk2]⟩
  have hx'_ab : x' ∈ line a b := by
    rw [hL.line_eq (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hab_ne]
    exact subset_flatHull _ (by simp)
  have hx'_x : x' = x := Set.mem_singleton_iff.mp (hab_X ▸ ⟨hx'_ab, hx'_a'b'⟩)
  have hz_xy : z ∈ line x y := by
    have hx_zy : x ∈ line z y := hx'_x ▸ hx'_zy
    have hEq : line x y = line z y :=
      line_eq_of_mem hx_zy (pair_subset_line z y (by simp)) hxy
    exact hEq ▸ pair_subset_line z y (by simp)
  exact (inl_mem_line_iff h3rk x y z).mpr hz_xy

private lemma boundary_eq_of_mem_line (h3rk : IsKRanked X 3) {u v : X} (huv : u ≠ v)
    {d₁ d₂ : Boundary X}
    (h₁ : (Sum.inr d₁ : SpreadCompletion X) ∈
      @line _ (spreadCompletionLiner h3rk) (Sum.inl u) (Sum.inl v))
    (h₂ : (Sum.inr d₂ : SpreadCompletion X) ∈
      @line _ (spreadCompletionLiner h3rk) (Sum.inl u) (Sum.inl v)) : d₁ = d₂ := by
  let := spreadCompletionLiner h3rk
  have h1 := (spreadCompletion_line_inter_carrier h3rk
    ⟨Sum.inl u, Sum.inl v, fun h => huv (Sum.inl.inj h), rfl⟩
    ⟨u, Set.mem_preimage.mpr
      (pair_subset_line (Sum.inl u) (Sum.inl v) (Set.mem_insert _ _))⟩).2 d₁ h₁
  have hmem : (Sum.inr d₂ : SpreadCompletion X) ∈
      insert (Sum.inr d₁) (Sum.inl '' (Sum.inl ⁻¹' line (Sum.inl u) (Sum.inl v))) :=
    h1.2 ▸ h₂
  simp only [Set.mem_insert_iff, Set.mem_image] at hmem
  rcases hmem with heq | ⟨_, _, hcontra⟩
  · exact (Sum.inr.inj heq).symm
  · cases hcontra

/-- Case 2.1 of Theorem 10.9.1: `I = {o, z}`. -/
private lemma spreadCompletion_desargues_case2_1 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {do_ dz : Boundary X} {a b c a' b' c' x y : X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inr do_) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inl c') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl a : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl b : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl c : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hda : (Sum.inr do_ : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl a') :=
    (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
      (fun h => haa' (Sum.inl.inj h))).symm ▸ pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp)
  have hdb : (Sum.inr do_ : SpreadCompletion X) ∈ line (Sum.inl b) (Sum.inl b') :=
    (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
      (fun h => hbb' (Sum.inl.inj h))).symm ▸ pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp)
  have hdc : (Sum.inr do_ : SpreadCompletion X) ∈ line (Sum.inl c) (Sum.inl c') :=
    (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
      (fun h => hcc' (Sum.inl.inj h))).symm ▸ pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp)
  have hAB : line a a' ≠ line b b' := fun h => ho.2.2.2.2.2.2.2.2.1 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
      (fun h2 => haa' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
      (fun h2 => hbb' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl a', fun h2 => haa' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl b, Sum.inl b', fun h2 => hbb' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      ((inl_mem_line_iff h3rk b b' a).mpr (h ▸ pair_subset_line a a' (by simp)))
      ((inl_mem_line_iff h3rk b b' a').mpr (h ▸ pair_subset_line a a' (by simp)))
      (fun h2 => haa' (Sum.inl.inj h2)))
  have hAC : line a a' ≠ line c c' := fun h => ho.2.2.2.2.2.2.2.2.2.1 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
      (fun h2 => haa' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
      (fun h2 => hcc' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl a', fun h2 => haa' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl c, Sum.inl c', fun h2 => hcc' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      ((inl_mem_line_iff h3rk c c' a).mpr (h ▸ pair_subset_line a a' (by simp)))
      ((inl_mem_line_iff h3rk c c' a').mpr (h ▸ pair_subset_line a a' (by simp)))
      (fun h2 => haa' (Sum.inl.inj h2)))
  have hBC : line b b' ≠ line c c' := fun h => ho.2.2.2.2.2.2.2.2.2.2 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
      (fun h2 => hbb' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
      (fun h2 => hcc' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl b, Sum.inl b', fun h2 => hbb' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl c, Sum.inl c', fun h2 => hcc' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl b) (Sum.inl b') (by simp))
      (pair_subset_line (Sum.inl b) (Sum.inl b') (by simp))
      ((inl_mem_line_iff h3rk c c' b).mpr (h ▸ pair_subset_line b b' (by simp)))
      ((inl_mem_line_iff h3rk c c' b').mpr (h ▸ pair_subset_line b b' (by simp)))
      (fun h2 => hbb' (Sum.inl.inj h2)))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane haa' hbb' hcc' hda hdb hdc hAB hAC hBC
  have hac_ne : a ≠ c := fun h => ho.1.ne_ac (congrArg Sum.inl h)
  have ha'c'_ne : a' ≠ c' := fun h => ho.2.1.ne_ac (congrArg Sum.inl h)
  have hac_par : IsParallel (line a c) (line a' c') :=
    (isParallel_lines_iff h3rk ⟨a, c, hac_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr (inter_line_inl_eq_empty_of_inr h3rk hac)⟩
  obtain ⟨y', ⟨hy'_eq, hsub⟩, _⟩ := parallel_desargues_axis hDes hPA hReg hpar hAB hAC hBC
    (pair_subset_line a a' (by simp)) (pair_subset_line a a' (by simp))
    (pair_subset_line b b' (by simp)) (pair_subset_line b b' (by simp))
    (pair_subset_line c c' (by simp)) (pair_subset_line c c' (by simp))
    hac_par (inter_line_inl_eq_singleton h3rk hab)
  have hy'y : y' = y := Set.singleton_eq_singleton_iff.mp
    (hy'_eq.symm.trans (inter_line_inl_eq_singleton h3rk hbc))
  rw [hy'y] at hsub
  have hpar_xy_ac : IsParallel (line x y) (line a c) := by
    have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
      (isFlat_line x y) (isFlat_line a c)
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2,
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, hac_ne, rfl⟩).2])
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, hac_ne, rfl⟩).2]; norm_num)
    exact ⟨hsub, hcomm.mp hsub⟩
  obtain ⟨p, hp_xy, hp_ac⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlaneS⟩
    ⟨Sum.inl x, Sum.inl y, hprops.2.1.1, rfl⟩
    ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
  cases p with
  | inl t =>
    exfalso
    have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y) (isFlat_line a c)
      ⟨t, (inl_mem_line_iff h3rk x y t).mp hp_xy, (inl_mem_line_iff h3rk a c t).mp hp_ac⟩).mp
      hpar_xy_ac
    exact (hprops.2.2 (Sum.inl a) (by simp)).1
      ((inl_mem_line_iff h3rk x y a).mpr (hEq ▸ pair_subset_line a c (by simp)))
  | inr d =>
    have hdz_ac : (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl c) :=
      ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).1
    exact (boundary_eq_of_mem_line h3rk hac_ne hp_ac hdz_ac) ▸ hp_xy

/-- Case 2.2 of Theorem 10.9.1: `I = {b, c'}`. -/
private lemma spreadCompletion_desargues_case2_2 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {o a c a' b' x y z : X} {db dc' : Boundary X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inr db) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inr dc'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inr db) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inr dc'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inr db) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inr db) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inr dc') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inr dc') = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl z : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have hyz : y ≠ z := fun h => hprops.2.1.2.2 (congrArg Sum.inl h)
  have hza' : z ≠ a' := fun h =>
    hprops.1.2.2.2.2.1
    (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl a') (by simp))
  have hyb' : y ≠ b' := fun h =>
    hprops.1.2.2.1
    (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp))
  have hoc : o ≠ c := fun h => ho.ne_oc (congrArg Sum.inl h)
  have hza'_eq : line (Sum.inl z : SpreadCompletion X) (Sum.inl a') =
      line (Sum.inl a') (Sum.inr dc') :=
    line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inl z))).2
      (pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp)) (fun h => hza' (Sum.inl.inj h))
  have hyb'_eq : line (Sum.inl y : SpreadCompletion X) (Sum.inl b') =
      line (Sum.inl b') (Sum.inr dc') :=
    line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
      (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)) (fun h => hyb' (Sum.inl.inj h))
  have hdc'_a : (Sum.inr dc' : SpreadCompletion X) ∈ line (Sum.inl z) (Sum.inl a') :=
    hza'_eq.symm ▸ pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp)
  have hdc'_b : (Sum.inr dc' : SpreadCompletion X) ∈ line (Sum.inl y) (Sum.inl b') :=
    hyb'_eq.symm ▸ pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)
  have hdc'_c : (Sum.inr dc' : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inl c) :=
    ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp)
  have hAB : line o c ≠ line z a' := fun h => by
    have hEq : line (Sum.inl o : SpreadCompletion X) (Sum.inl c) =
        line (Sum.inl a') (Sum.inr dc') := by
      rw [← hza'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl o, Sum.inl c, ho.ne_oc, rfl⟩
        ⟨Sum.inl z, Sum.inl a', fun h2 => hza' (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        ((inl_mem_line_iff h3rk z a' o).mpr (h ▸ pair_subset_line o c (by simp)))
        ((inl_mem_line_iff h3rk z a' c).mpr (h ▸ pair_subset_line o c (by simp))) ho.ne_oc
    exact ho.o_not_mem_a'c' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
  have hAC : line o c ≠ line y b' := fun h => by
    have hEq : line (Sum.inl o : SpreadCompletion X) (Sum.inl c) =
        line (Sum.inl b') (Sum.inr dc') := by
      rw [← hyb'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl o, Sum.inl c, ho.ne_oc, rfl⟩
        ⟨Sum.inl y, Sum.inl b', fun h2 => hyb' (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
        ((inl_mem_line_iff h3rk y b' o).mpr (h ▸ pair_subset_line o c (by simp)))
        ((inl_mem_line_iff h3rk y b' c).mpr (h ▸ pair_subset_line o c (by simp))) ho.ne_oc
    exact ho.o_not_mem_b'c' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
  have hBC : line z a' ≠ line y b' := fun h => by
    have hEq : line (Sum.inl a' : SpreadCompletion X) (Sum.inr dc') =
        line (Sum.inl b') (Sum.inr dc') := by
      rw [← hza'_eq, ← hyb'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl z, Sum.inl a', fun h2 => hza' (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl y, Sum.inl b', fun h2 => hyb' (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl z) (Sum.inl a') (by simp))
        (pair_subset_line (Sum.inl z) (Sum.inl a') (by simp))
        ((inl_mem_line_iff h3rk y b' z).mpr (h ▸ pair_subset_line z a' (by simp)))
        ((inl_mem_line_iff h3rk y b' a').mpr (h ▸ pair_subset_line z a' (by simp)))
        (fun h2 => hza' (Sum.inl.inj h2))
    exact ho.2.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane hoc hza' hyb'
    hdc'_c hdc'_a hdc'_b hAB hAC hBC
  have ho_a'_cz : line o a' ∩ line c z = {a} := by
    apply inter_line_inl_eq_singleton h3rk
    have h1 : line (Sum.inl o : SpreadCompletion X) (Sum.inl a') =
        line (Sum.inl o) (Sum.inl a) := ho.2.2.2.2.2.1.symm
    have h2 : line (Sum.inl c : SpreadCompletion X) (Sum.inl z) =
        line (Sum.inl a) (Sum.inl c) :=
      line_eq_of_mem (pair_subset_line (Sum.inl a) (Sum.inl c) (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inl z))).1
        (fun h => hprops.1.2.2.2.2.2
        (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl c) (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inl a) (by simp),
        pair_subset_line (Sum.inl a) (Sum.inl c) (by simp)⟩, fun t ht => by
        by_contra hta
        have hEq := IsLine.eq_of_mem_two ho.2.2.1 ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
          ht.2 (pair_subset_line (Sum.inl a) (Sum.inl c) (by simp)) hta
        exact ho.o_not_mem_ac (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))⟩
  have hob'_ne : o ≠ b' := fun h => ho.ne_ob' (congrArg Sum.inl h)
  have hcy_ne : c ≠ y := fun h =>
    hprops.1.2.2.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
  have hob'_cy_disj : line o b' ∩ line c y = ∅ := by
    apply inter_line_inl_eq_empty_of_inr h3rk (q := db)
    have h1 : line (Sum.inl o : SpreadCompletion X) (Sum.inl b') =
        line (Sum.inl o) (Sum.inr db) := ho.2.2.2.2.2.2.1.symm
    have h2 : line (Sum.inl c : SpreadCompletion X) (Sum.inl y) =
        line (Sum.inr db) (Sum.inl c) :=
      line_eq_of_mem (pair_subset_line (Sum.inr db) (Sum.inl c) (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1
        (fun h => hcy_ne (Sum.inl.inj h))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inr db) (by simp),
        pair_subset_line (Sum.inr db) (Sum.inl c) (by simp)⟩, fun t ht => by
        by_contra htdb
        have hEq := IsLine.eq_of_mem_two ho.2.2.2.1 ⟨Sum.inr db, Sum.inl c, ho.1.ne_bc, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inr db) (by simp))
          ht.2 (pair_subset_line (Sum.inr db) (Sum.inl c) (by simp)) htdb
        exact ho.o_not_mem_bc (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inr db) (by simp))⟩
  have hob'_cy_par : IsParallel (line o b') (line c y) :=
    (isParallel_lines_iff h3rk ⟨o, b', hob'_ne, rfl⟩ ⟨c, y, hcy_ne, rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hob'_cy_disj⟩
  obtain ⟨x', ⟨hx'_eq, hsub⟩, _⟩ := parallel_desargues_axis hDes hPA hReg hpar hAB hAC hBC
    (pair_subset_line o c (by simp)) (pair_subset_line o c (by simp))
    (pair_subset_line z a' (by simp)) (pair_subset_line z a' (by simp))
    (pair_subset_line y b' (by simp)) (pair_subset_line y b' (by simp))
    hob'_cy_par ho_a'_cz
  have hax_ne : a ≠ x := fun h =>
    hprops.1.1 (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
  have hax_disj : line a x ∩ line o b' = ∅ := by
    apply inter_line_inl_eq_empty_of_inr h3rk (q := db)
    have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl x) =
        line (Sum.inl a) (Sum.inr db) :=
      line_eq_of_mem (pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).1
        (fun h => hax_ne (Sum.inl.inj h))
    have h2 : line (Sum.inl o : SpreadCompletion X) (Sum.inl b') =
        line (Sum.inl o) (Sum.inr db) := ho.2.2.2.2.2.2.1.symm
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl a) (Sum.inr db) (by simp),
        pair_subset_line (Sum.inl o) (Sum.inr db) (by simp)⟩, fun t ht => by
        by_contra htdb
        have hEq := IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inr db, ho.1.ne_ab, rfl⟩ ho.2.2.2.1
          ht.1 (pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
          ht.2 (pair_subset_line (Sum.inl o) (Sum.inr db) (by simp)) htdb
        exact ho.o_not_mem_ab (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr db) (by simp))⟩
  have hax_par : IsParallel (line a x) (line o b') :=
    (isParallel_lines_iff h3rk ⟨a, x, hax_ne, rfl⟩ ⟨o, b', hob'_ne, rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hax_disj⟩
  have hx'_m : x' ∈ line a' b' ∧ x' ∈ line z y := by
    rw [← Set.mem_inter_iff, hx'_eq]; exact Set.mem_singleton x'
  have hax'_ne : a ≠ x' := fun h => by
    have ha_zy : a ∈ line z y := h ▸ hx'_m.2
    exact (hprops.2.2 (Sum.inl a) (by simp)).2.1
      ((inl_mem_line_iff h3rk y z a).mpr (line_comm z y ▸ ha_zy))
  have hax'_par : IsParallel (line a x') (line o b') := by
    have hcomm := isSubparallel_comm_of_rank_eq h3rk Cardinal.ofNat_lt_aleph0
      (isFlat_line a x') (isFlat_line o b')
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, x', hax'_ne, rfl⟩).2,
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, b', hob'_ne, rfl⟩).2])
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, b', hob'_ne, rfl⟩).2]; norm_num)
    exact ⟨hsub, hcomm.mp hsub⟩
  have hax_eq_ax' : line a x = line a x' :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line a x) (isFlat_line a x')
      ⟨a, pair_subset_line a x (by simp), pair_subset_line a x' (by simp)⟩).mp
      (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨a, x, hax_ne, rfl⟩ ⟨o, b', hob'_ne, rfl⟩ ⟨a, x', hax'_ne, rfl⟩ hax_par hax'_par.symm)
  have hx'_ab : (Sum.inl x' : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inr db) := by
    have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl x) =
        line (Sum.inl a) (Sum.inr db) :=
      line_eq_of_mem (pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).1
        (fun h => hax_ne (Sum.inl.inj h))
    rw [← h1]
    exact (inl_mem_line_iff h3rk a x x').mpr (hax_eq_ax' ▸ pair_subset_line a x' (by simp))
  have hx'_x : x' = x := Sum.inl.inj (Set.mem_singleton_iff.mp
    (hab ▸ Set.mem_inter hx'_ab ((inl_mem_line_iff h3rk a' b' x').mpr hx'_m.1)))
  have hz_xy : z ∈ line x y := by
    have hEq : line x y = line z y :=
      line_eq_of_mem (hx'_x ▸ hx'_m.2) (pair_subset_line z y (by simp)) hxy
    exact hEq ▸ pair_subset_line z y (by simp)
  exact (inl_mem_line_iff h3rk x y z).mpr hz_xy

/-- Case 2.3 of Theorem 10.9.1: `I = {b', z}`. -/
private lemma spreadCompletion_desargues_case2_3 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {o a b c a' c' x y : X} {db' dz : Boundary X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inr db') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inr db') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inr db') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inr db') (Sum.inl c') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxa' : x ≠ a' := fun h => hprops.1.1
    (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl a') (by simp))
  have hob : o ≠ b := fun h => ho.ne_ob (congrArg Sum.inl h)
  have hyc' : y ≠ c' := fun h => hprops.1.2.2.2.1
    (by rw [h, ho.2.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl c') (by simp))
  have hxa'_eq : line (Sum.inl x : SpreadCompletion X) (Sum.inl a') =
      line (Sum.inl a') (Sum.inr db') :=
    line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).2
      (pair_subset_line (Sum.inl a') (Sum.inr db') (by simp)) (fun h => hxa' (Sum.inl.inj h))
  have hyc'_eq : line (Sum.inl y : SpreadCompletion X) (Sum.inl c') =
      line (Sum.inr db') (Sum.inl c') :=
    line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
      (pair_subset_line (Sum.inr db') (Sum.inl c') (by simp)) (fun h => hyc' (Sum.inl.inj h))
  have hdb'_a : (Sum.inr db' : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl a') :=
    hxa'_eq.symm ▸ pair_subset_line (Sum.inl a') (Sum.inr db') (by simp)
  have hdb'_b : (Sum.inr db' : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inl b) :=
    ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inl o) (Sum.inr db') (by simp)
  have hdb'_c : (Sum.inr db' : SpreadCompletion X) ∈ line (Sum.inl y) (Sum.inl c') :=
    hyc'_eq.symm ▸ pair_subset_line (Sum.inr db') (Sum.inl c') (by simp)
  have hAB : line x a' ≠ line o b := fun h => by
    have hEq : line (Sum.inl a' : SpreadCompletion X) (Sum.inr db') =
        line (Sum.inl o) (Sum.inl b) := by
      rw [← hxa'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl x, Sum.inl a', fun h2 => hxa' (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl o, Sum.inl b, ho.ne_ob, rfl⟩
        (pair_subset_line (Sum.inl x) (Sum.inl a') (by simp))
        (pair_subset_line (Sum.inl x) (Sum.inl a') (by simp))
        ((inl_mem_line_iff h3rk o b x).mpr (h ▸ pair_subset_line x a' (by simp)))
        ((inl_mem_line_iff h3rk o b a').mpr (h ▸ pair_subset_line x a' (by simp)))
        (fun h2 => hxa' (Sum.inl.inj h2))
    exact ho.o_not_mem_a'b' (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
  have hAC : line x a' ≠ line y c' := fun h => by
    have hEq : line (Sum.inl a' : SpreadCompletion X) (Sum.inr db') =
        line (Sum.inr db') (Sum.inl c') := by
      rw [← hxa'_eq, ← hyc'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl x, Sum.inl a', fun h2 => hxa' (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl y, Sum.inl c', fun h2 => hyc' (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl x) (Sum.inl a') (by simp))
        (pair_subset_line (Sum.inl x) (Sum.inl a') (by simp))
        ((inl_mem_line_iff h3rk y c' x).mpr (h ▸ pair_subset_line x a' (by simp)))
        ((inl_mem_line_iff h3rk y c' a').mpr (h ▸ pair_subset_line x a' (by simp)))
        (fun h2 => hxa' (Sum.inl.inj h2))
    exact ho.2.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a') (Sum.inr db') (by simp))
  have hBC : line o b ≠ line y c' := fun h => by
    have hEq : line (Sum.inl o : SpreadCompletion X) (Sum.inl b) =
        line (Sum.inr db') (Sum.inl c') := by
      rw [← hyc'_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl o, Sum.inl b, ho.ne_ob, rfl⟩
        ⟨Sum.inl y, Sum.inl c', fun h2 => hyc' (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        ((inl_mem_line_iff h3rk y c' o).mpr (h ▸ pair_subset_line o b (by simp)))
        ((inl_mem_line_iff h3rk y c' b).mpr (h ▸ pair_subset_line o b (by simp))) ho.ne_ob
    exact ho.o_not_mem_b'c' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane hxa' hob hyc'
    hdb'_a hdb'_b hdb'_c hAB hAC hBC
  have ha'_o_xb : line a' o ∩ line x b = {a} := by
    apply inter_line_inl_eq_singleton h3rk
    have h1 : line (Sum.inl a' : SpreadCompletion X) (Sum.inl o) =
        line (Sum.inl o) (Sum.inl a) := by rw [line_comm, ho.2.2.2.2.2.1]
    have h2 : line (Sum.inl x : SpreadCompletion X) (Sum.inl b) =
        line (Sum.inl a) (Sum.inl b) :=
      line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).1
        (pair_subset_line (Sum.inl a) (Sum.inl b) (by simp))
        (fun h => hprops.1.2.1
        (by rw [h]; exact pair_subset_line (Sum.inl o) (Sum.inl b) (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inl a) (by simp),
        pair_subset_line (Sum.inl a) (Sum.inl b) (by simp)⟩, fun t ht => by
        by_contra hta
        have hEq := IsLine.eq_of_mem_two ho.2.2.1 ⟨Sum.inl a, Sum.inl b, ho.1.ne_ab, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
          ht.2 (pair_subset_line (Sum.inl a) (Sum.inl b) (by simp)) hta
        exact ho.o_not_mem_ab (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))⟩
  have ho_c'_by : line o c' ∩ line b y = {c} := by
    apply inter_line_inl_eq_singleton h3rk
    have h1 : line (Sum.inl o : SpreadCompletion X) (Sum.inl c') =
        line (Sum.inl o) (Sum.inl c) := ho.2.2.2.2.2.2.2.1.symm
    have h2 : line (Sum.inl b : SpreadCompletion X) (Sum.inl y) =
        line (Sum.inl b) (Sum.inl c) :=
      line_eq_of_mem (pair_subset_line (Sum.inl b) (Sum.inl c) (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1
        (fun h => hprops.1.2.2.1
        (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl b) (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inl c) (by simp),
        pair_subset_line (Sum.inl b) (Sum.inl c) (by simp)⟩, fun t ht => by
        by_contra htc
        have hEq := IsLine.eq_of_mem_two ho.2.2.2.2.1 ⟨Sum.inl b, Sum.inl c, ho.1.ne_bc, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
          ht.2 (pair_subset_line (Sum.inl b) (Sum.inl c) (by simp)) htc
        exact ho.o_not_mem_bc (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))⟩
  obtain ⟨p, hp_a'c', hp_xy⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlaneS⟩
    ⟨Sum.inl a', Sum.inl c', ho.2.1.ne_ac, rfl⟩
    ⟨Sum.inl x, Sum.inl y, hprops.2.1.1, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
  cases p with
  | inl w =>
    exfalso
    have ha'c'_ne : a' ≠ c' := fun h => ho.2.1.ne_ac (congrArg Sum.inl h)
    have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
    have ha'c'_ne_xy : line a' c' ≠ line x y := fun h =>
      (hprops.2.2 (Sum.inl a') (by simp)).1
        ((inl_mem_line_iff h3rk x y a').mpr (h ▸ pair_subset_line a' c' (by simp)))
    have hw_eq : line a' c' ∩ line x y = {w} :=
      Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨(inl_mem_line_iff h3rk a' c' w).mp hp_a'c', (inl_mem_line_iff h3rk x y w).mp hp_xy⟩,
          fun t ht => by
            by_contra htw
            exact ha'c'_ne_xy (IsLine.eq_of_mem_two ⟨a', c', ha'c'_ne, rfl⟩ ⟨x, y, hxy, rfl⟩
              ht.1 ((inl_mem_line_iff h3rk a' c' w).mp hp_a'c')
              ht.2 ((inl_mem_line_iff h3rk x y w).mp hp_xy) htw)⟩
    have hcol := parallel_desargues_collinear hDes hPA hReg hpar hAB hAC hBC
      (pair_subset_line x a' (by simp)) (pair_subset_line x a' (by simp))
      (pair_subset_line o b (by simp)) (pair_subset_line o b (by simp))
      (pair_subset_line y c' (by simp)) (pair_subset_line y c' (by simp))
      ha'_o_xb ho_c'_by hw_eq
    have hac_ne : a ≠ c := fun h => ho.1.ne_ac (congrArg Sum.inl h)
    have hrk2 : rank ({a, c, w} : Set X) = 2 := by
      apply le_antisymm hcol
      have hsub : ({a, c} : Set X) ⊆ {a, c, w} := by
        intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
      have h2 : rank ({a, c} : Set X) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, c, hac_ne, rfl⟩).2
      exact h2 ▸ rank_mono hsub
    have hL : IsLine (flatHull ({a, c, w} : Set X)) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hrk2]⟩
    have hw_ac : w ∈ line a c := by
      rw [hL.line_eq (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) hac_ne]
      exact subset_flatHull _ (by simp)
    exact Set.notMem_empty w (inter_line_inl_eq_empty_of_inr h3rk hac ▸
      ⟨hw_ac, (inl_mem_line_iff h3rk a' c' w).mp hp_a'c'⟩)
  | inr d =>
    have hdz_a'c' : (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl a') (Sum.inl c') :=
      ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).2
    have ha'c'_ne : a' ≠ c' := fun h => ho.2.1.ne_ac (congrArg Sum.inl h)
    exact (boundary_eq_of_mem_line h3rk ha'c'_ne hp_a'c' hdz_a'c') ▸ hp_xy

/-- Case 3.1 of Theorem 10.9.1: `I = {o, c, c'}`. -/
private lemma spreadCompletion_desargues_case3_1 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {do_ dc dc' : Boundary X} {a b a' b' x y z : X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inr dc)
      (Sum.inl a') (Sum.inl b') (Sum.inr dc'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inr do_) (Sum.inl a) (Sum.inl b) (Sum.inr dc) (Sum.inl a') (Sum.inl b') (Sum.inr dc'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inr dc) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inr dc') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inr dc) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inr dc') = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inl z : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have hyz : y ≠ z := fun h => hprops.2.1.2.2 (congrArg Sum.inl h)
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl a : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl b : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have haz : a ≠ z := fun h =>
    hprops.1.2.2.2.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
  have hza' : z ≠ a' := fun h => hprops.1.2.2.2.2.1
    (by rw [h, ho.2.2.2.2.2.1]; exact pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
  have hby : b ≠ y := fun h =>
    hprops.1.2.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
  have hyb' : y ≠ b' := fun h => hprops.1.2.2.1
    (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
  have hT1 : IsTriangle a z a' := by
    have hz_not : z ∉ line a a' := fun hz => by
      have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inl a) =
          line (Sum.inl a) (Sum.inl a') :=
        (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
          (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
          (fun h => haa' (Sum.inl.inj h))).symm
      exact hprops.1.2.2.2.2.1 (hEq ▸ (inl_mem_line_iff h3rk a a' z).mpr hz)
    have hpl := isPlane_flatHull_insert ⟨a, a', haa', rfl⟩ hz_not
    rw [← flatHull_pair a a', flatHull_insert_flatHull] at hpl
    have hset : ({z, a, a'} : Set X) = {a, z, a'} := by ext t; simp; tauto
    change rank ({a, z, a'} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hT2 : IsTriangle b y b' := by
    have hy_not : y ∉ line b b' := fun hy => by
      have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inl b) =
          line (Sum.inl b) (Sum.inl b') :=
        (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
          (fun h => hbb' (Sum.inl.inj h))).symm
      exact hprops.1.2.2.1 (hEq ▸ (inl_mem_line_iff h3rk b b' y).mpr hy)
    have hpl := isPlane_flatHull_insert ⟨b, b', hbb', rfl⟩ hy_not
    rw [← flatHull_pair b b', flatHull_insert_flatHull] at hpl
    have hset : ({y, b, b'} : Set X) = {b, y, b'} := by ext t; simp; tauto
    change rank ({b, y, b'} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hdj : DisjointTriangles a z a' b y b' := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h
    · exact ho.1.ne_ab (congrArg Sum.inl h)
    · exact (hprops.2.2 (Sum.inl t) (by simp)).2.1
        (by rw [h]; exact pair_subset_line (Sum.inl y) (Sum.inl z) (by simp))
    · exact not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl t : SpreadCompletion X) ∈ _)
        (by rw [h]; simp)
    · exact (hprops.2.2 (Sum.inl b) (by simp)).2.1
        (by rw [← h]; exact pair_subset_line (Sum.inl y) (Sum.inl t) (by simp))
    · exact hyz h.symm
    · exact (hprops.2.2 (Sum.inl b') (by simp)).2.1
        (by rw [← h]; exact pair_subset_line (Sum.inl y) (Sum.inl t) (by simp))
    · exact not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl b : SpreadCompletion X) ∈ _)
        (by rw [← h]; simp)
    · exact (hprops.2.2 (Sum.inl t) (by simp)).2.1
        (by rw [h]; exact pair_subset_line (Sum.inl y) (Sum.inl z) (by simp))
    · exact ho.2.1.ne_ab (congrArg Sum.inl h)
  have hAB : line a b ≠ line z y := fun h =>
    (hprops.2.2 (Sum.inl a) (by simp)).2.1
      ((inl_mem_line_iff h3rk y z a).mpr (line_comm z y ▸ h ▸ pair_subset_line a b (by simp)))
  have hAC : line a b ≠ line a' b' := fun h => by
    have h1 : a = x := Set.mem_singleton_iff.mp
      (inter_line_inl_eq_singleton h3rk hab ▸
        ⟨pair_subset_line a b (by simp), h ▸ pair_subset_line a b (by simp)⟩)
    exact hprops.1.1 (by rw [← h1]; exact pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
  have hBC : line z y ≠ line a' b' := fun h =>
    (hprops.2.2 (Sum.inl a') (by simp)).2.1
      ((inl_mem_line_iff h3rk y z a').mpr
      (line_comm z y ▸ h.symm ▸ pair_subset_line a' b' (by simp)))
  have haz_by : IsParallel (line a z) (line b y) := by
    have hdisj' : line a z ∩ line b y = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := dc)
      have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl z) =
          line (Sum.inl a) (Sum.inr dc) :=
        line_eq_of_mem (pair_subset_line (Sum.inl a) (Sum.inr dc) (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inl z))).1
          (fun h => haz (Sum.inl.inj h))
      have h2 : line (Sum.inl b : SpreadCompletion X) (Sum.inl y) =
          line (Sum.inl b) (Sum.inr dc) :=
        line_eq_of_mem (pair_subset_line (Sum.inl b) (Sum.inr dc) (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1
          (fun h => hby (Sum.inl.inj h))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inl a) (Sum.inr dc) (by simp),
          pair_subset_line (Sum.inl b) (Sum.inr dc) (by simp)⟩, fun t ht => by
          by_contra htdc
          have hEq := IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inr dc, ho.1.ne_ac, rfl⟩
            ⟨Sum.inl b, Sum.inr dc, ho.1.ne_bc, rfl⟩
            ht.1 (pair_subset_line (Sum.inl a) (Sum.inr dc) (by simp))
            ht.2 (pair_subset_line (Sum.inl b) (Sum.inr dc) (by simp)) htdc
          exact ho.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a) (Sum.inr dc) (by simp))⟩
    exact (isParallel_lines_iff h3rk ⟨a, z, haz, rfl⟩ ⟨b, y, hby, rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have hza'_yb' : IsParallel (line z a') (line y b') := by
    have hdisj' : line z a' ∩ line y b' = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := dc')
      have h1 : line (Sum.inl z : SpreadCompletion X) (Sum.inl a') =
          line (Sum.inl a') (Sum.inr dc') :=
        line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inl z))).2
          (pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp)) (fun h => hza' (Sum.inl.inj h))
      have h2 : line (Sum.inl y : SpreadCompletion X) (Sum.inl b') =
          line (Sum.inl b') (Sum.inr dc') :=
        line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
          (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)) (fun h => hyb' (Sum.inl.inj h))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp),
          pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)⟩, fun t ht => by
          by_contra htdc'
          have hEq := IsLine.eq_of_mem_two ⟨Sum.inl a', Sum.inr dc', ho.2.1.ne_ac, rfl⟩
            ⟨Sum.inl b', Sum.inr dc', ho.2.1.ne_bc, rfl⟩
            ht.1 (pair_subset_line (Sum.inl a') (Sum.inr dc') (by simp))
            ht.2 (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)) htdc'
          exact ho.2.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a')
          (Sum.inr dc') (by simp))⟩
    exact (isParallel_lines_iff h3rk ⟨z, a', hza', rfl⟩ ⟨y, b', hyb', rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have haa'_bb' : IsParallel (line a a') (line b b') := by
    have hdisj' : line a a' ∩ line b b' = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := do_)
      have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl a') =
          line (Sum.inr do_) (Sum.inl a) :=
        line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
          (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
          (fun h => haa' (Sum.inl.inj h))
      have h2 : line (Sum.inl b : SpreadCompletion X) (Sum.inl b') =
          line (Sum.inr do_) (Sum.inl b) :=
        line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
          (fun h => hbb' (Sum.inl.inj h))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp),
          pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp)⟩, fun t ht => by
          by_contra htdo
          exact ho.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two ho.2.2.1 ho.2.2.2.1
            ht.1 (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
            ht.2 (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp)) htdo)⟩
    exact (isParallel_lines_iff h3rk ⟨a, a', haa', rfl⟩ ⟨b, b', hbb', rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have hpara := areParaperspective_of_parallel_sides_of_isDesarguesian hDes hPA hReg
    hT1 hT2 hdj hAB hAC hBC haz_by hza'_yb' haa'_bb'
  rw [areParaperspective_iff_of_disjoint hT1 hT2 hdj] at hpara
  have hab_X : line a b ∩ line a' b' = {x} := inter_line_inl_eq_singleton h3rk hab
  rcases hpara.2.2.2 with hpar' | hconc'
  · exfalso
    have hdisj_ab : line a b ∩ line a' b' = ∅ :=
      hpar'.inter_eq_empty_of_ne (by simp) (by simp) hAC
    exact Set.notMem_empty x (hdisj_ab ▸ hab_X ▸ Set.mem_singleton x)
  · obtain ⟨w, hw, _⟩ := hconc'.2
    have hwx : w = x := Set.mem_singleton_iff.mp
      (hab_X ▸ ⟨hw (line a b) (by simp), hw (line a' b') (by simp)⟩)
    have hx_zy : x ∈ line z y := hwx ▸ hw (line z y) (by simp)
    have hz_xy : z ∈ line x y := by
      have hEq : line x y = line z y :=
        line_eq_of_mem hx_zy (pair_subset_line z y (by simp)) hxy
      exact hEq ▸ pair_subset_line z y (by simp)
    exact (inl_mem_line_iff h3rk x y z).mpr hz_xy

/-- Case 3.2 of Theorem 10.9.1: `I = {o, x, y}` is impossible. -/
private lemma spreadCompletion_desargues_case3_2 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {do_ dx dy : Boundary X} {a b c a' b' c' z : X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inr do_) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inl a') (Sum.inl b') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl b') = {Sum.inr dx})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inl c') = {Sum.inr dy})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inl z}) : False := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl a : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl b : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl c : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hda : (Sum.inr do_ : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl a') :=
    (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
      (fun h => haa' (Sum.inl.inj h))).symm ▸ pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp)
  have hdb : (Sum.inr do_ : SpreadCompletion X) ∈ line (Sum.inl b) (Sum.inl b') :=
    (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
      (fun h => hbb' (Sum.inl.inj h))).symm ▸ pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp)
  have hdc : (Sum.inr do_ : SpreadCompletion X) ∈ line (Sum.inl c) (Sum.inl c') :=
    (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
      (fun h => hcc' (Sum.inl.inj h))).symm ▸ pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp)
  have hAB : line a a' ≠ line b b' := fun h => ho.2.2.2.2.2.2.2.2.1 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
      (fun h2 => haa' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
      (fun h2 => hbb' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl a', fun h2 => haa' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl b, Sum.inl b', fun h2 => hbb' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      ((inl_mem_line_iff h3rk b b' a).mpr (h ▸ pair_subset_line a a' (by simp)))
      ((inl_mem_line_iff h3rk b b' a').mpr (h ▸ pair_subset_line a a' (by simp)))
      (fun h2 => haa' (Sum.inl.inj h2)))
  have hAC : line a a' ≠ line c c' := fun h => ho.2.2.2.2.2.2.2.2.2.1 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
      (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
      (fun h2 => haa' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
      (fun h2 => hcc' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl a', fun h2 => haa' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl c, Sum.inl c', fun h2 => hcc' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      (pair_subset_line (Sum.inl a) (Sum.inl a') (by simp))
      ((inl_mem_line_iff h3rk c c' a).mpr (h ▸ pair_subset_line a a' (by simp)))
      ((inl_mem_line_iff h3rk c c' a').mpr (h ▸ pair_subset_line a a' (by simp)))
      (fun h2 => haa' (Sum.inl.inj h2)))
  have hBC : line b b' ≠ line c c' := fun h => ho.2.2.2.2.2.2.2.2.2.2 (by
    have h1 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl b) (by simp))
      (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl b') (by simp))
      (fun h2 => hbb' (Sum.inl.inj h2))
    have h2 := line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
      (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
      (fun h2 => hcc' (Sum.inl.inj h2))
    rw [← h1, ← h2]
    exact IsLine.eq_of_mem_two ⟨Sum.inl b, Sum.inl b', fun h2 => hbb' (Sum.inl.inj h2), rfl⟩
      ⟨Sum.inl c, Sum.inl c', fun h2 => hcc' (Sum.inl.inj h2), rfl⟩
      (pair_subset_line (Sum.inl b) (Sum.inl b') (by simp))
      (pair_subset_line (Sum.inl b) (Sum.inl b') (by simp))
      ((inl_mem_line_iff h3rk c c' b).mpr (h ▸ pair_subset_line b b' (by simp)))
      ((inl_mem_line_iff h3rk c c' b').mpr (h ▸ pair_subset_line b b' (by simp)))
      (fun h2 => hbb' (Sum.inl.inj h2)))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane haa' hbb' hcc' hda hdb hdc hAB hAC hBC
  have hab_par : IsParallel (line a b) (line a' b') :=
    (isParallel_lines_iff h3rk ⟨a, b, fun h => ho.1.ne_ab (congrArg Sum.inl h), rfl⟩
      ⟨a', b', fun h => ho.2.1.ne_ab (congrArg Sum.inl h), rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr (inter_line_inl_eq_empty_of_inr h3rk hab)⟩
  have hbc_par : IsParallel (line b c) (line b' c') :=
    (isParallel_lines_iff h3rk ⟨b, c, fun h => ho.1.ne_bc (congrArg Sum.inl h), rfl⟩
      ⟨b', c', fun h => ho.2.1.ne_bc (congrArg Sum.inl h), rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr (inter_line_inl_eq_empty_of_inr h3rk hbc)⟩
  have hac_par := parallel_desargues_sides hDes hPA hReg hpar hAB hAC hBC
    (pair_subset_line a a' (by simp)) (pair_subset_line a a' (by simp))
    (pair_subset_line b b' (by simp)) (pair_subset_line b b' (by simp))
    (pair_subset_line c c' (by simp)) (pair_subset_line c c' (by simp)) hab_par hbc_par
  have hac_X : line a c ∩ line a' c' = {z} := inter_line_inl_eq_singleton h3rk hac
  have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a' c')
    (hac_X ▸ Set.singleton_nonempty z)).mp hac_par
  have h1 : a = z := Set.mem_singleton_iff.mp
    (hac_X ▸ ⟨pair_subset_line a c (by simp), hEq ▸ pair_subset_line a c (by simp)⟩)
  exact hprops.1.2.2.2.2.1
    (by rw [← h1]; exact pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))

/-- Case 3.4 of Theorem 10.9.1: `I = {a', c', z}`. -/
private lemma spreadCompletion_desargues_case3_4 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {o a b c b' x y : X} {da' dc' dz : Boundary X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inl b) (Sum.inl c)
      (Sum.inr da') (Sum.inl b') (Sum.inr dc'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inl b) (Sum.inl c) (Sum.inr da') (Sum.inl b') (Sum.inr dc'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl b) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inr da') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inl b) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inr dc') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inr da') (Sum.inr dc') = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have hba : b ≠ a := fun h => ho.1.ne_ab (congrArg Sum.inl h.symm)
  have hbo : b ≠ o := fun h => ho.ne_ob (congrArg Sum.inl h.symm)
  have hbc_ne : b ≠ c := fun h => ho.1.ne_bc (congrArg Sum.inl h)
  have hbx : b ≠ x := fun h =>
    hprops.1.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl b : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hby : b ≠ y := fun h =>
    hprops.1.2.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
  have hT_aoc : IsTriangle a o c := by
    have ho_not : o ∉ line a c := fun h => ho.o_not_mem_ac ((inl_mem_line_iff h3rk a c o).mpr h)
    have hpl := isPlane_flatHull_insert ⟨a, c, fun h => ho.1.ne_ac (congrArg Sum.inl h), rfl⟩ ho_not
    rw [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
    have hset : ({o, a, c} : Set X) = {a, o, c} := by ext t; simp; tauto
    change rank ({a, o, c} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hT_xb'y : IsTriangle x b' y := by
    have hb'_not : b' ∉ line x y := fun h =>
      (hprops.2.2 (Sum.inl b') (by simp)).1 ((inl_mem_line_iff h3rk x y b').mpr h)
    have hpl := isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hb'_not
    rw [← flatHull_pair x y, flatHull_insert_flatHull] at hpl
    have hset : ({b', x, y} : Set X) = {x, b', y} := by ext t; simp; tauto
    change rank ({x, b', y} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hba_bx : line b a = line b x :=
    (line_eq_of_mem (pair_subset_line b a (by simp))
      ((inl_mem_line_iff h3rk a b x).mp
        ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).1 |>
        fun h => line_comm a b ▸ h) hbx).symm
  have hbo_bb' : line b o = line b b' := by
    rw [line_comm b o]
    have hEq : line (Sum.inl o : SpreadCompletion X) (Sum.inl b) = line (Sum.inl b) (Sum.inl b') :=
      (line_eq_of_mem (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
        (ho.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inl o) (Sum.inl b') (by simp))
        (fun h => hbb' (Sum.inl.inj h))).symm
    rw [← inl_preimage_line h3rk o b, ← inl_preimage_line h3rk b b', hEq]
  have hbc_by : line b c = line b y :=
    (line_eq_of_mem (pair_subset_line b c (by simp))
      ((inl_mem_line_iff h3rk b c y).mp
        ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1) hby).symm
  have hpersp : AreCentrallyPerspective a o c x b' y :=
    ⟨b, hT_aoc, hT_xb'y, ⟨b, a, hba, rfl⟩, ⟨b, o, hbo, rfl⟩, ⟨b, c, hbc_ne, rfl⟩,
      hba_bx, hbo_bb', hbc_by,
      fun h => ho.o_not_mem_ab ((inl_mem_line_iff h3rk a b o).mpr
        (line_comm b a ▸ h ▸ pair_subset_line b o (by simp))),
      fun h => ho.1.not_mem_line_ab ((inl_mem_line_iff h3rk a b c).mpr
        (line_comm b a ▸ h ▸ pair_subset_line b c (by simp))),
      fun h => ho.o_not_mem_bc ((inl_mem_line_iff h3rk b c o).mpr
        (h.symm ▸ pair_subset_line b o (by simp)))⟩
  have hao_xb' : line a o ∩ line x b' = ∅ := by
    apply inter_line_inl_eq_empty_of_inr h3rk (q := da')
    have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl o) =
        line (Sum.inl o) (Sum.inr da') := by rw [line_comm, ho.2.2.2.2.2.1]
    have h2 : line (Sum.inl x : SpreadCompletion X) (Sum.inl b') =
        line (Sum.inr da') (Sum.inl b') :=
      line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).2
        (pair_subset_line (Sum.inr da') (Sum.inl b') (by simp))
        (fun h => hprops.1.2.1
        (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inr da') (by simp),
        pair_subset_line (Sum.inr da') (Sum.inl b') (by simp)⟩, fun t ht => by
        by_contra htda'
        have hEq := IsLine.eq_of_mem_two (ho.2.2.2.2.2.1 ▸ ho.2.2.1)
          ⟨Sum.inr da', Sum.inl b', ho.2.1.ne_ab, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inr da') (by simp))
          ht.2 (pair_subset_line (Sum.inr da') (Sum.inl b') (by simp)) htda'
        exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inr da') (by simp))⟩
  have hoc_b'y : line o c ∩ line b' y = ∅ := by
    apply inter_line_inl_eq_empty_of_inr h3rk (q := dc')
    have h1 : line (Sum.inl o : SpreadCompletion X) (Sum.inl c) =
        line (Sum.inl o) (Sum.inr dc') := ho.2.2.2.2.2.2.2.1
    have h2 : line (Sum.inl b' : SpreadCompletion X) (Sum.inl y) =
        line (Sum.inl b') (Sum.inr dc') :=
      line_eq_of_mem (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp))
        ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
        (fun h => hprops.1.2.2.1
        (by rw [h.symm,
          ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp)))
    rw [h1, h2]
    exact Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp),
        pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)⟩, fun t ht => by
        by_contra htdc'
        have hEq := IsLine.eq_of_mem_two (ho.2.2.2.2.2.2.2.1 ▸ ho.2.2.2.2.1)
          ⟨Sum.inl b', Sum.inr dc', ho.2.1.ne_bc, rfl⟩
          ht.1 (pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp))
          ht.2 (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)) htdc'
        exact ho.o_not_mem_b'c' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp))⟩
  have hac_xy_emp : line a c ∩ line x y = ∅ :=
    hasAffineDesargues_of_isDesarguesian hDes Set.univ ⟨isFlat_univ, hPlane⟩ a o c x b' y
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hpersp hao_xb' hoc_b'y
  obtain ⟨p, hp_ac, hp_xy⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlaneS⟩
    ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩
    ⟨Sum.inl x, Sum.inl y, hprops.2.1.1, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
  cases p with
  | inl t =>
    exfalso
    exact Set.notMem_empty t (hac_xy_emp ▸
      ⟨(inl_mem_line_iff h3rk a c t).mp hp_ac, (inl_mem_line_iff h3rk x y t).mp hp_xy⟩)
  | inr d =>
    have hdz_ac : (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl c) :=
      ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).1
    have hac_ne : a ≠ c := fun h => ho.1.ne_ac (congrArg Sum.inl h)
    exact (boundary_eq_of_mem_line h3rk hac_ne hp_ac hdz_ac) ▸ hp_xy

/-- Case 4 of Theorem 10.9.1: `I = {z, a', c', b}`. -/
private lemma spreadCompletion_desargues_case4 (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {o a c b' x y : X} {db da' dc' dz : Boundary X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inr db) (Sum.inl c)
      (Sum.inr da') (Sum.inl b') (Sum.inr dc'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) (Sum.inr db) (Sum.inl c) (Sum.inr da') (Sum.inl b') (Sum.inr dc'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inr db) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inr da') (Sum.inl b') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inr db) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl b') (Sum.inr dc') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inr da') (Sum.inr dc') = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hax : a ≠ x := fun h =>
    hprops.1.1 (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
  have hob' : o ≠ b' := fun h => ho.ne_ob' (congrArg Sum.inl h)
  have hcy : c ≠ y := fun h =>
    hprops.1.2.2.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
  have hax_eq : line (Sum.inl a : SpreadCompletion X) (Sum.inl x) =
      line (Sum.inl a) (Sum.inr db) :=
    line_eq_of_mem (pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
      ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).1
      (fun h => hax (Sum.inl.inj h))
  have hcy_eq : line (Sum.inl c : SpreadCompletion X) (Sum.inl y) =
      line (Sum.inr db) (Sum.inl c) :=
    line_eq_of_mem (pair_subset_line (Sum.inr db) (Sum.inl c) (by simp))
      ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1
      (fun h => hcy (Sum.inl.inj h))
  have hdb_a : (Sum.inr db : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl x) :=
    hax_eq.symm ▸ pair_subset_line (Sum.inl a) (Sum.inr db) (by simp)
  have hdb_b : (Sum.inr db : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inl b') :=
    ho.2.2.2.2.2.2.1.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr db) (by simp)
  have hdb_c : (Sum.inr db : SpreadCompletion X) ∈ line (Sum.inl c) (Sum.inl y) :=
    hcy_eq.symm ▸ pair_subset_line (Sum.inr db) (Sum.inl c) (by simp)
  have hAB : line a x ≠ line o b' := fun h => by
    have hEq : line (Sum.inl a : SpreadCompletion X) (Sum.inr db) =
        line (Sum.inl o) (Sum.inr db) := by
      rw [← hax_eq, ho.2.2.2.2.2.2.1]
      exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl x, fun h2 => hax (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl o, Sum.inl b', ho.ne_ob', rfl⟩
        (pair_subset_line (Sum.inl a) (Sum.inl x) (by simp))
        (pair_subset_line (Sum.inl a) (Sum.inl x) (by simp))
        ((inl_mem_line_iff h3rk o b' a).mpr (h ▸ pair_subset_line a x (by simp)))
        ((inl_mem_line_iff h3rk o b' x).mpr (h ▸ pair_subset_line a x (by simp)))
        (fun h2 => hax (Sum.inl.inj h2))
    exact ho.o_not_mem_ab (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr db) (by simp))
  have hAC : line a x ≠ line c y := fun h => by
    have hEq : line (Sum.inl a : SpreadCompletion X) (Sum.inr db) =
        line (Sum.inr db) (Sum.inl c) := by
      rw [← hax_eq, ← hcy_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inl x, fun h2 => hax (Sum.inl.inj h2), rfl⟩
        ⟨Sum.inl c, Sum.inl y, fun h2 => hcy (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl a) (Sum.inl x) (by simp))
        (pair_subset_line (Sum.inl a) (Sum.inl x) (by simp))
        ((inl_mem_line_iff h3rk c y a).mpr (h ▸ pair_subset_line a x (by simp)))
        ((inl_mem_line_iff h3rk c y x).mpr (h ▸ pair_subset_line a x (by simp)))
        (fun h2 => hax (Sum.inl.inj h2))
    exact ho.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
  have hBC : line o b' ≠ line c y := fun h => by
    have hEq : line (Sum.inl o : SpreadCompletion X) (Sum.inr db) =
        line (Sum.inr db) (Sum.inl c) := by
      rw [ho.2.2.2.2.2.2.1, ← hcy_eq]
      exact IsLine.eq_of_mem_two ⟨Sum.inl o, Sum.inl b', ho.ne_ob', rfl⟩
        ⟨Sum.inl c, Sum.inl y, fun h2 => hcy (Sum.inl.inj h2), rfl⟩
        (pair_subset_line (Sum.inl o) (Sum.inl b') (by simp))
        (pair_subset_line (Sum.inl o) (Sum.inl b') (by simp))
        ((inl_mem_line_iff h3rk c y o).mpr (h ▸ pair_subset_line o b' (by simp)))
        ((inl_mem_line_iff h3rk c y b').mpr (h ▸ pair_subset_line o b' (by simp))) ho.ne_ob'
    exact ho.o_not_mem_bc (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inr db) (by simp))
  have hpar := areParallel_of_concurrent_boundary h3rk hPlane hax hob' hcy
    hdb_a hdb_b hdb_c hAB hAC hBC
  have hao_xb' : IsParallel (line a o) (line x b') := by
    have hdisj' : line a o ∩ line x b' = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := da')
      have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl o) =
          line (Sum.inl o) (Sum.inr da') := by rw [line_comm, ho.2.2.2.2.2.1]
      have h2 : line (Sum.inl x : SpreadCompletion X) (Sum.inl b') =
          line (Sum.inr da') (Sum.inl b') :=
        line_eq_of_mem ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).2
          (pair_subset_line (Sum.inr da') (Sum.inl b') (by simp))
          (fun h => hprops.1.2.1
          (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp)))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inl o) (Sum.inr da') (by simp),
          pair_subset_line (Sum.inr da') (Sum.inl b') (by simp)⟩, fun t ht => by
          by_contra htda'
          have hEq := IsLine.eq_of_mem_two (ho.2.2.2.2.2.1 ▸ ho.2.2.1)
            ⟨Sum.inr da', Sum.inl b', ho.2.1.ne_ab, rfl⟩
            ht.1 (pair_subset_line (Sum.inl o) (Sum.inr da') (by simp))
            ht.2 (pair_subset_line (Sum.inr da') (Sum.inl b') (by simp)) htda'
          exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inr da') (by simp))⟩
    exact (isParallel_lines_iff h3rk ⟨a, o, fun h => ho.ne_oa (congrArg Sum.inl h.symm), rfl⟩
      ⟨x, b', fun h => hprops.1.2.1
        (by rw [h, ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp)),
        rfl⟩).mpr ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have hoc_b'y : IsParallel (line o c) (line b' y) := by
    have hdisj' : line o c ∩ line b' y = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := dc')
      have h1 : line (Sum.inl o : SpreadCompletion X) (Sum.inl c) =
          line (Sum.inl o) (Sum.inr dc') := ho.2.2.2.2.2.2.2.1
      have h2 : line (Sum.inl b' : SpreadCompletion X) (Sum.inl y) =
          line (Sum.inl b') (Sum.inr dc') :=
        line_eq_of_mem (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
          (fun h => hprops.1.2.2.1
          (by rw [h.symm,
            ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp)))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp),
          pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)⟩, fun t ht => by
          by_contra htdc'
          have hEq := IsLine.eq_of_mem_two (ho.2.2.2.2.2.2.2.1 ▸ ho.2.2.2.2.1)
            ⟨Sum.inl b', Sum.inr dc', ho.2.1.ne_bc, rfl⟩
            ht.1 (pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp))
            ht.2 (pair_subset_line (Sum.inl b') (Sum.inr dc') (by simp)) htdc'
          exact ho.o_not_mem_b'c' (hEq ▸ pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp))⟩
    exact (isParallel_lines_iff h3rk ⟨o, c, fun h => ho.ne_oc (congrArg Sum.inl h), rfl⟩
      ⟨b', y, fun h => hprops.1.2.2.1
        (by rw [h.symm,
          ho.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inl o) (Sum.inl b') (by simp)),
        rfl⟩).mpr ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have hac_xy_par := parallel_desargues_sides hDes hPA hReg hpar hAB hAC hBC
    (pair_subset_line a x (by simp)) (pair_subset_line a x (by simp))
    (pair_subset_line o b' (by simp)) (pair_subset_line o b' (by simp))
    (pair_subset_line c y (by simp)) (pair_subset_line c y (by simp)) hao_xb' hoc_b'y
  obtain ⟨p, hp_ac, hp_xy⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlaneS⟩
    ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩
    ⟨Sum.inl x, Sum.inl y, hprops.2.1.1, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
  cases p with
  | inl t =>
    exfalso
    have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line x y)
      ⟨t, (inl_mem_line_iff h3rk a c t).mp hp_ac, (inl_mem_line_iff h3rk x y t).mp hp_xy⟩).mp
      hac_xy_par
    exact (hprops.2.2 (Sum.inl a) (by simp)).1
      ((inl_mem_line_iff h3rk x y a).mpr (hEq ▸ pair_subset_line a c (by simp)))
  | inr d =>
    have hdz_ac : (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl c) :=
      ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).1
    have hac_ne : a ≠ c := fun h => ho.1.ne_ac (congrArg Sum.inl h)
    exact (boundary_eq_of_mem_line h3rk hac_ne hp_ac hdz_ac) ▸ hp_xy

/-- Case 4b of Theorem 10.9.1 (subcase omitted in the book): `I = {o, b, b', z}`. -/
private lemma spreadCompletion_desargues_case4_b (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {do_ db db' dz : Boundary X} {a c a' c' x y : X}
    (hdisj : DisjointTriangles (Sum.inl a : SpreadCompletion X) (Sum.inr db) (Sum.inl c)
      (Sum.inl a') (Sum.inr db') (Sum.inl c'))
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inr do_) (Sum.inl a) (Sum.inr db) (Sum.inl c) (Sum.inl a') (Sum.inr db') (Sum.inl c'))
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inr db) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inr db') = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) (Sum.inr db) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inr db') (Sum.inl c') = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) (Sum.inl c) ∩
      @line _ (spreadCompletionLiner h3rk) (Sum.inl a') (Sum.inl c') = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hxy : x ≠ y := fun h => hprops.2.1.1 (congrArg Sum.inl h)
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl a : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl c : SpreadCompletion X) ∈ _)
      (by rw [h]; simp)
  have hax : a ≠ x := fun h =>
    hprops.1.1 (by rw [h.symm]; exact pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
  have ha'x : a' ≠ x := fun h =>
    hprops.1.1 (by rw [h.symm,
    ho.2.2.2.2.2.1]; exact pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
  have hcy : c ≠ y := fun h =>
    hprops.1.2.2.2.1 (by rw [h.symm]; exact pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
  have hc'y : c' ≠ y := fun h =>
    hprops.1.2.2.2.1 (by rw [h.symm,
    ho.2.2.2.2.2.2.2.1]; exact pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
  have hac_ne : a ≠ c := fun h => ho.1.ne_ac (congrArg Sum.inl h)
  have ha'c'_ne : a' ≠ c' := fun h => ho.2.1.ne_ac (congrArg Sum.inl h)
  -- Triangles a a' x and c c' y in X
  have hT1 : IsTriangle a a' x := by
    have hx_not : x ∉ line a a' := fun hx => by
      have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inl a) =
          line (Sum.inl a) (Sum.inl a') :=
        (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
          (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
          (fun h => haa' (Sum.inl.inj h))).symm
      exact hprops.1.1 (hEq ▸ (inl_mem_line_iff h3rk a a' x).mpr hx)
    have hpl := isPlane_flatHull_insert ⟨a, a', haa', rfl⟩ hx_not
    rw [← flatHull_pair a a', flatHull_insert_flatHull] at hpl
    have hset : ({x, a, a'} : Set X) = {a, a', x} := by ext t; simp; tauto
    change rank ({a, a', x} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hT2 : IsTriangle c c' y := by
    have hy_not : y ∉ line c c' := fun hy => by
      have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inl c) =
          line (Sum.inl c) (Sum.inl c') :=
        (line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
          (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
          (fun h => hcc' (Sum.inl.inj h))).symm
      exact hprops.1.2.2.2.1 (hEq ▸ (inl_mem_line_iff h3rk c c' y).mpr hy)
    have hpl := isPlane_flatHull_insert ⟨c, c', hcc', rfl⟩ hy_not
    rw [← flatHull_pair c c', flatHull_insert_flatHull] at hpl
    have hset : ({y, c, c'} : Set X) = {c, c', y} := by ext t; simp; tauto
    change rank ({c, c', y} : Set X) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hdj : DisjointTriangles a a' x c c' y := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ⟨ht1, ht2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl <;> rcases ht2 with h | h | h
    · exact hac_ne h
    · exact not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl t : SpreadCompletion X) ∈ _)
        (by rw [h]; simp)
    · exact (hprops.2.2 (Sum.inl t) (by simp)).1
        (by rw [h]; exact pair_subset_line (Sum.inl x) (Sum.inl y) (by simp))
    · exact not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inl c : SpreadCompletion X) ∈ _)
        (by rw [← h]; simp)
    · exact ha'c'_ne h
    · exact (hprops.2.2 (Sum.inl t) (by simp)).1
        (by rw [h]; exact pair_subset_line (Sum.inl x) (Sum.inl y) (by simp))
    · exact (hprops.2.2 (Sum.inl c) (by simp)).1
        (by rw [← h]; exact pair_subset_line (Sum.inl t) (Sum.inl y) (by simp))
    · exact (hprops.2.2 (Sum.inl c') (by simp)).1
        (by rw [← h]; exact pair_subset_line (Sum.inl t) (Sum.inl y) (by simp))
    · exact hxy h
  have hac_a'c'_disj : line a c ∩ line a' c' = ∅ := inter_line_inl_eq_empty_of_inr h3rk hac
  have hAB : line a c ≠ line a' c' := fun h =>
    Set.notMem_empty a (hac_a'c'_disj ▸ ⟨pair_subset_line a c (by simp),
      h ▸ pair_subset_line a c (by simp)⟩)
  have hAC : line a c ≠ line x y := fun h =>
    (hprops.2.2 (Sum.inl a) (by simp)).1
      ((inl_mem_line_iff h3rk x y a).mpr (h ▸ pair_subset_line a c (by simp)))
  have hBC : line a' c' ≠ line x y := fun h =>
    (hprops.2.2 (Sum.inl a') (by simp)).1
      ((inl_mem_line_iff h3rk x y a').mpr (h ▸ pair_subset_line a' c' (by simp)))
  have haa'_cc' : IsParallel (line a a') (line c c') := by
    have hdisj' : line a a' ∩ line c c' = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := do_)
      have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl a') =
          line (Sum.inr do_) (Sum.inl a) :=
        line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
          (ho.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl a') (by simp))
          (fun h => haa' (Sum.inl.inj h))
      have h2 : line (Sum.inl c : SpreadCompletion X) (Sum.inl c') =
          line (Sum.inr do_) (Sum.inl c) :=
        line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp))
          (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line (Sum.inr do_) (Sum.inl c') (by simp))
          (fun h => hcc' (Sum.inl.inj h))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp),
          pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp)⟩, fun t ht => by
          by_contra htdo
          exact ho.2.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two ho.2.2.1 ho.2.2.2.2.1
            ht.1 (pair_subset_line (Sum.inr do_) (Sum.inl a) (by simp))
            ht.2 (pair_subset_line (Sum.inr do_) (Sum.inl c) (by simp)) htdo)⟩
    exact (isParallel_lines_iff h3rk ⟨a, a', haa', rfl⟩ ⟨c, c', hcc', rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have ha'x_c'y : IsParallel (line a' x) (line c' y) := by
    have hdisj' : line a' x ∩ line c' y = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := db')
      have h1 : line (Sum.inl a' : SpreadCompletion X) (Sum.inl x) =
          line (Sum.inl a') (Sum.inr db') :=
        line_eq_of_mem (pair_subset_line (Sum.inl a') (Sum.inr db') (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).2
          (fun h => ha'x (Sum.inl.inj h))
      have h2 : line (Sum.inl c' : SpreadCompletion X) (Sum.inl y) =
          line (Sum.inr db') (Sum.inl c') :=
        line_eq_of_mem (pair_subset_line (Sum.inr db') (Sum.inl c') (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).2
          (fun h => hc'y (Sum.inl.inj h))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inl a') (Sum.inr db') (by simp),
          pair_subset_line (Sum.inr db') (Sum.inl c') (by simp)⟩, fun t ht => by
          by_contra htdb'
          have hEq := IsLine.eq_of_mem_two ⟨Sum.inl a', Sum.inr db', ho.2.1.ne_ab, rfl⟩
            ⟨Sum.inr db', Sum.inl c', ho.2.1.ne_bc, rfl⟩
            ht.1 (pair_subset_line (Sum.inl a') (Sum.inr db') (by simp))
            ht.2 (pair_subset_line (Sum.inr db') (Sum.inl c') (by simp)) htdb'
          exact ho.2.1.not_mem_line_bc
            (hEq ▸ pair_subset_line (Sum.inl a') (Sum.inr db') (by simp))⟩
    exact (isParallel_lines_iff h3rk ⟨a', x, ha'x, rfl⟩ ⟨c', y, hc'y, rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have hax_cy : IsParallel (line a x) (line c y) := by
    have hdisj' : line a x ∩ line c y = ∅ := by
      apply inter_line_inl_eq_empty_of_inr h3rk (q := db)
      have h1 : line (Sum.inl a : SpreadCompletion X) (Sum.inl x) =
          line (Sum.inl a) (Sum.inr db) :=
        line_eq_of_mem (pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hab ▸ Set.mem_singleton (Sum.inl x))).1
          (fun h => hax (Sum.inl.inj h))
      have h2 : line (Sum.inl c : SpreadCompletion X) (Sum.inl y) =
          line (Sum.inr db) (Sum.inl c) :=
        line_eq_of_mem (pair_subset_line (Sum.inr db) (Sum.inl c) (by simp))
          ((Set.mem_inter_iff _ _ _).mp (hbc ▸ Set.mem_singleton (Sum.inl y))).1
          (fun h => hcy (Sum.inl.inj h))
      rw [h1, h2]
      exact Set.eq_singleton_iff_unique_mem.mpr
        ⟨⟨pair_subset_line (Sum.inl a) (Sum.inr db) (by simp),
          pair_subset_line (Sum.inr db) (Sum.inl c) (by simp)⟩, fun t ht => by
          by_contra htdb
          have hEq := IsLine.eq_of_mem_two ⟨Sum.inl a, Sum.inr db, ho.1.ne_ab, rfl⟩
            ⟨Sum.inr db, Sum.inl c, ho.1.ne_bc, rfl⟩
            ht.1 (pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))
            ht.2 (pair_subset_line (Sum.inr db) (Sum.inl c) (by simp)) htdb
          exact ho.1.not_mem_line_bc (hEq ▸ pair_subset_line (Sum.inl a) (Sum.inr db) (by simp))⟩
    exact (isParallel_lines_iff h3rk ⟨a, x, hax, rfl⟩ ⟨c, y, hcy, rfl⟩).mpr
      ⟨hPlane ▸ rank_mono (Set.subset_univ _), Or.inr hdisj'⟩
  have hpara := areParaperspective_of_parallel_sides_of_isDesarguesian hDes hPA hReg
    hT1 hT2 hdj hAB hAC hBC haa'_cc' ha'x_c'y hax_cy
  rw [areParaperspective_iff_of_disjoint hT1 hT2 hdj] at hpara
  have hpar_ac_xy : IsParallel (line a c) (line x y) := by
    rcases hpara.2.2.2 with hpar' | hconc'
    · exact hpar'.2 (line a c) (by simp) (line x y) (by simp)
    · exfalso
      obtain ⟨w, hw, _⟩ := hconc'.2
      exact Set.notMem_empty w
        (hac_a'c'_disj ▸ ⟨hw (line a c) (by simp), hw (line a' c') (by simp)⟩)
  obtain ⟨p, hp_ac, hp_xy⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlaneS⟩
    ⟨Sum.inl a, Sum.inl c, ho.1.ne_ac, rfl⟩
    ⟨Sum.inl x, Sum.inl y, hprops.2.1.1, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
  cases p with
  | inl t =>
    exfalso
    have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line x y)
      ⟨t, (inl_mem_line_iff h3rk a c t).mp hp_ac, (inl_mem_line_iff h3rk x y t).mp hp_xy⟩).mp
      hpar_ac_xy
    exact (hprops.2.2 (Sum.inl a) (by simp)).1
      ((inl_mem_line_iff h3rk x y a).mpr (hEq ▸ pair_subset_line a c (by simp)))
  | inr d =>
    have hdz_ac : (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl c) :=
      ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).1
    exact (boundary_eq_of_mem_line h3rk hac_ne hp_ac hdz_ac) ▸ hp_xy

/-- Dispatch helper: handles the case `x, y ∈ X, z ∈ Boundary X`. -/
private lemma spreadCompletion_desargues_one_xyz_boundary (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    (hProj : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hPlaneS : @IsPlaneLiner (SpreadCompletion X) (spreadCompletionLiner h3rk))
    {o a b c a' b' c' : SpreadCompletion X} {x y : X} {dz : Boundary X}
    (hdisj : DisjointTriangles a b c a' b' c')
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk) o a b c a' b' c')
    (hab : @line _ (spreadCompletionLiner h3rk) a b ∩
      @line _ (spreadCompletionLiner h3rk) a' b' = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) b c ∩
      @line _ (spreadCompletionLiner h3rk) b' c' = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) a c ∩
      @line _ (spreadCompletionLiner h3rk) a' c' = {Sum.inr dz}) :
    letI := spreadCompletionLiner h3rk
    (Sum.inr dz : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inl y) := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hBflat : IsFlat (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) :=
    isFlat_boundary h3rk
  have hnot_B : ∀ {u : X}, (Sum.inl u : SpreadCompletion X) ∉
      (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) := by
    rintro u ⟨_, _, h⟩; cases h
  have hswap : ∀ {o a b c a' b' c' : SpreadCompletion X},
      DisjointTriangles a b c a' b' c' →
      ArePerspectiveFrom o a b c a' b' c' →
      DisjointTriangles a' b' c' a b c ∧ ArePerspectiveFrom o a' b' c' a b c := by
    intro o a b c a' b' c' hdj hp
    refine ⟨by unfold DisjointTriangles at hdj ⊢; rwa [Set.inter_comm], ?_⟩
    rcases hp with ⟨h1, h2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
    exact ⟨h2, h1, hea ▸ hLa, heb ▸ hLb, hec ▸ hLc, hea.symm, heb.symm, hec.symm,
      by rwa [← hea, ← heb], by rwa [← hea, ← hec], by rwa [← heb, ← hec]⟩
  have hdz_ac : (Sum.inr dz : SpreadCompletion X) ∈ line a c :=
    ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).1
  have hdz_a'c' : (Sum.inr dz : SpreadCompletion X) ∈ line a' c' :=
    ((Set.mem_inter_iff _ _ _).mp (hac ▸ Set.mem_singleton (Sum.inr dz))).2
  rcases o with o | do_
  · rcases a with a | da
    · rcases c with c | dc
      · rcases a' with a' | da'
        · rcases c' with c' | dc'
          · rcases b with b | db <;> rcases b' with b' | db'
            · exact spreadCompletion_desargues_case1_2 h3rk hDes hProcl hPlane hProj hPlaneS
                hdisj ho hab hbc hac
            · exact spreadCompletion_desargues_case2_3 h3rk hDes hPA hReg hPlane hProj hPlaneS
                hdisj ho hab hbc hac
            · have ⟨hdj', ho'⟩ := hswap hdisj ho
              exact spreadCompletion_desargues_case2_3 h3rk hDes hPA hReg hPlane hProj hPlaneS
                hdj' ho' (Set.inter_comm _ _ ▸ hab) (Set.inter_comm _ _ ▸ hbc)
                (Set.inter_comm _ _ ▸ hac)
            · exfalso
              have hEq : line (Sum.inr db : SpreadCompletion X) (Sum.inr db') =
                  line (Sum.inl o) (Sum.inr db) :=
                line_eq_of_mem
                  (pair_subset_line (Sum.inl o) (Sum.inr db) (Set.mem_insert_of_mem _ rfl))
                  (ho.2.2.2.2.2.2.1 ▸
                    pair_subset_line (Sum.inl o) (Sum.inr db') (Set.mem_insert_of_mem _ rfl))
                  (fun h => not_mem_of_inter_eq_empty hdisj
                    (by simp : (Sum.inr db : SpreadCompletion X) ∈ _) (by rw [h]; simp))
              exact hnot_B (hBflat _ ⟨db, Set.mem_univ _, rfl⟩ _ ⟨db', Set.mem_univ _, rfl⟩
                (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr db) (Set.mem_insert _ _)))
          · exfalso
            have hEq : line (Sum.inr dc' : SpreadCompletion X) (Sum.inr dz) =
                line (Sum.inl a') (Sum.inr dc') :=
              line_eq_of_mem
                (pair_subset_line (Sum.inl a') (Sum.inr dc') (Set.mem_insert_of_mem _ rfl))
                hdz_a'c'
                (fun h => hprops.1.2.2.2.2.2 (by
                  rw [← h, ho.2.2.2.2.2.2.2.1]
                  exact pair_subset_line (Sum.inl o) (Sum.inr dc') (by simp)))
            exact hnot_B (hBflat _ ⟨dc', Set.mem_univ _, rfl⟩ _ ⟨dz, Set.mem_univ _, rfl⟩
              (hEq.symm ▸ pair_subset_line (Sum.inl a') (Sum.inr dc') (Set.mem_insert _ _)))
        · rcases c' with c' | dc'
          · exfalso
            have hEq : line (Sum.inr da' : SpreadCompletion X) (Sum.inr dz) =
                line (Sum.inr da') (Sum.inl c') :=
              line_eq_of_mem
                (pair_subset_line (Sum.inr da') (Sum.inl c') (Set.mem_insert _ _))
                hdz_a'c'
                (fun h => hprops.1.2.2.2.2.1 (by
                  rw [← h, ho.2.2.2.2.2.1]
                  exact pair_subset_line (Sum.inl o) (Sum.inr da') (by simp)))
            exact hnot_B (hBflat _ ⟨da', Set.mem_univ _, rfl⟩ _ ⟨dz, Set.mem_univ _, rfl⟩
              (hEq.symm ▸
                pair_subset_line (Sum.inr da') (Sum.inl c') (Set.mem_insert_of_mem _ rfl)))
          · rcases b' with b' | db'
            · rcases b with b | db
              · exact spreadCompletion_desargues_case3_4 h3rk hDes hPlane hProj hPlaneS
                  hdisj ho hab hbc hac
              · exact spreadCompletion_desargues_case4 h3rk hDes hPA hReg hPlane hProj hPlaneS
                  hdisj ho hab hbc hac
            · exfalso
              have hsub : ({Sum.inr da', Sum.inr db', Sum.inr dc'} : Set (SpreadCompletion X)) ⊆
                  Sum.inr '' (Set.univ : Set (Boundary X)) := by
                intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
                rcases ht with rfl | rfl | rfl <;> exact ⟨_, Set.mem_univ _, rfl⟩
              have hRankS : IsRanked (SpreadCompletion X) :=
                (isRanked_and_hasExchange_of_isProjective hProj).1
              have hrk3 :
                  rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) = 3 :=
                le_antisymm (hPlaneS ▸ rank_mono (Set.subset_univ _)) (ho.2.1 ▸ rank_mono hsub)
              have hEq : (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) =
                  Set.univ :=
                hRankS _ Set.univ hBflat isFlat_univ (Set.subset_univ _)
                  (hrk3.trans hPlaneS.symm) (by rw [hrk3]; exact Cardinal.ofNat_lt_aleph0)
              exact hnot_B (u := o) (hEq.symm ▸ Set.mem_univ _)
      · exfalso
        have hEq : line (Sum.inr dc : SpreadCompletion X) (Sum.inr dz) =
            line (Sum.inl a) (Sum.inr dc) :=
          line_eq_of_mem
            (pair_subset_line (Sum.inl a) (Sum.inr dc) (Set.mem_insert_of_mem _ rfl))
            hdz_ac
            (fun h => hprops.1.2.2.2.2.2 (by
              rw [← h]; exact pair_subset_line (Sum.inl o) (Sum.inr dc) (by simp)))
        exact hnot_B (hBflat _ ⟨dc, Set.mem_univ _, rfl⟩ _ ⟨dz, Set.mem_univ _, rfl⟩
          (hEq.symm ▸ pair_subset_line (Sum.inl a) (Sum.inr dc) (Set.mem_insert _ _)))
    · rcases c with c | dc
      · exfalso
        have hEq : line (Sum.inr da : SpreadCompletion X) (Sum.inr dz) =
            line (Sum.inr da) (Sum.inl c) :=
          line_eq_of_mem
            (pair_subset_line (Sum.inr da) (Sum.inl c) (Set.mem_insert _ _))
            hdz_ac
            (fun h => hprops.1.2.2.2.2.1 (by
              rw [← h]; exact pair_subset_line (Sum.inl o) (Sum.inr da) (by simp)))
        exact hnot_B (hBflat _ ⟨da, Set.mem_univ _, rfl⟩ _ ⟨dz, Set.mem_univ _, rfl⟩
          (hEq.symm ▸ pair_subset_line (Sum.inr da) (Sum.inl c) (Set.mem_insert_of_mem _ rfl)))
      · rcases a' with a' | da'
        · rcases c' with c' | dc'
          · rcases b with b | db
            · have ⟨hdj', ho'⟩ := hswap hdisj ho
              rcases b' with b' | db'
              · exact spreadCompletion_desargues_case3_4 h3rk hDes hPlane hProj hPlaneS
                  hdj' ho' (Set.inter_comm _ _ ▸ hab) (Set.inter_comm _ _ ▸ hbc)
                  (Set.inter_comm _ _ ▸ hac)
              · exact spreadCompletion_desargues_case4 h3rk hDes hPA hReg hPlane hProj hPlaneS
                  hdj' ho' (Set.inter_comm _ _ ▸ hab) (Set.inter_comm _ _ ▸ hbc)
                  (Set.inter_comm _ _ ▸ hac)
            · exfalso
              have hsub : ({Sum.inr da, Sum.inr db, Sum.inr dc} : Set (SpreadCompletion X)) ⊆
                  Sum.inr '' (Set.univ : Set (Boundary X)) := by
                intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
                rcases ht with rfl | rfl | rfl <;> exact ⟨_, Set.mem_univ _, rfl⟩
              have hRankS : IsRanked (SpreadCompletion X) :=
                (isRanked_and_hasExchange_of_isProjective hProj).1
              have hrk3 :
                  rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) = 3 :=
                le_antisymm (hPlaneS ▸ rank_mono (Set.subset_univ _)) (ho.1 ▸ rank_mono hsub)
              have hEq : (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) =
                  Set.univ :=
                hRankS _ Set.univ hBflat isFlat_univ (Set.subset_univ _)
                  (hrk3.trans hPlaneS.symm) (by rw [hrk3]; exact Cardinal.ofNat_lt_aleph0)
              exact hnot_B (u := o) (hEq.symm ▸ Set.mem_univ _)
          · exfalso
            have hEq : line (Sum.inr dc : SpreadCompletion X) (Sum.inr dc') =
                line (Sum.inl o) (Sum.inr dc) :=
              line_eq_of_mem
                (pair_subset_line (Sum.inl o) (Sum.inr dc) (Set.mem_insert_of_mem _ rfl))
                (ho.2.2.2.2.2.2.2.1 ▸
                  pair_subset_line (Sum.inl o) (Sum.inr dc') (Set.mem_insert_of_mem _ rfl))
                (fun h => not_mem_of_inter_eq_empty hdisj
                  (by simp : (Sum.inr dc : SpreadCompletion X) ∈ _) (by rw [h]; simp))
            exact hnot_B (hBflat _ ⟨dc, Set.mem_univ _, rfl⟩ _ ⟨dc', Set.mem_univ _, rfl⟩
              (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr dc) (Set.mem_insert _ _)))
        · exfalso
          have hEq : line (Sum.inr da : SpreadCompletion X) (Sum.inr da') =
              line (Sum.inl o) (Sum.inr da) :=
            line_eq_of_mem
              (pair_subset_line (Sum.inl o) (Sum.inr da) (Set.mem_insert_of_mem _ rfl))
              (ho.2.2.2.2.2.1 ▸
                pair_subset_line (Sum.inl o) (Sum.inr da') (Set.mem_insert_of_mem _ rfl))
              (fun h => not_mem_of_inter_eq_empty hdisj
                (by simp : (Sum.inr da : SpreadCompletion X) ∈ _) (by rw [h]; simp))
          exact hnot_B (hBflat _ ⟨da, Set.mem_univ _, rfl⟩ _ ⟨da', Set.mem_univ _, rfl⟩
            (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr da) (Set.mem_insert _ _)))
  · have hB_eq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inr dz) =
        Sum.inr '' (Set.univ : Set (Boundary X)) := by
      have hdo_dz : (Sum.inr do_ : SpreadCompletion X) ≠ Sum.inr dz := fun h =>
        hprops.1.2.2.2.2.1 (by rw [← h]; exact pair_subset_line (Sum.inr do_) a (by simp))
      have hsub : line (Sum.inr do_ : SpreadCompletion X) (Sum.inr dz) ⊆
          Sum.inr '' (Set.univ : Set (Boundary X)) :=
        hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨dz, Set.mem_univ _, rfl⟩
      have hne_univ : (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) ≠
          Set.univ := fun h => hnot_B (u := x) (h.symm ▸ Set.mem_univ _)
      have hRankS : IsRanked (SpreadCompletion X) :=
        (isRanked_and_hasExchange_of_isProjective hProj).1
      have hlt3 : rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) < 3 :=
        lt_of_le_of_ne (hPlaneS ▸ rank_mono (Set.subset_univ _)) fun hrk3 =>
          hne_univ (hRankS _ Set.univ hBflat isFlat_univ (Set.subset_univ _)
            (hrk3.trans hPlaneS.symm) (by rw [hrk3]; exact Cardinal.ofNat_lt_aleph0))
      have hrk2 : rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) = 2 :=
        le_antisymm
          (cardinal_le_nat_of_lt_succ (k := 2) (by
            have h21 : ((2 + 1 : ℕ) : Cardinal.{u}) = 3 := by norm_num
            rwa [h21]))
          ((((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hdo_dz, rfl⟩).2) ▸ rank_mono hsub)
      exact hRankS _ _ (isFlat_line _ _) hBflat hsub
        (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hdo_dz, rfl⟩).2, hrk2])
        (by
          rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hdo_dz, rfl⟩).2]
          exact Cardinal.ofNat_lt_aleph0)
    rcases a with a | da
    · rcases a' with a' | da'
      · rcases c with c | dc
        · rcases c' with c' | dc'
          · rcases b with b | db <;> rcases b' with b' | db'
            · exact spreadCompletion_desargues_case2_1 h3rk hDes hPA hReg hPlane hProj hPlaneS
                hdisj ho hab hbc hac
            · exfalso
              exact hnot_B (u := b)
                (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨db', Set.mem_univ _, rfl⟩
                  (ho.2.2.2.2.2.2.1.symm ▸
                    pair_subset_line (Sum.inr do_) (Sum.inl b) (Set.mem_insert_of_mem _ rfl)))
            · exfalso
              exact hnot_B (u := b')
                (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨db, Set.mem_univ _, rfl⟩
                  (ho.2.2.2.2.2.2.1 ▸
                    pair_subset_line (Sum.inr do_) (Sum.inl b') (Set.mem_insert_of_mem _ rfl)))
            · exact spreadCompletion_desargues_case4_b h3rk hDes hPA hReg hPlane hProj hPlaneS
                hdisj ho hab hbc hac
          · exfalso
            have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inr dc') =
                line (Sum.inr do_) (Sum.inr dz) :=
              line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
                (hB_eq ▸ ⟨dc', Set.mem_univ _, rfl⟩) ho.ne_oc'
            exact hprops.1.2.2.2.2.2
              (ho.2.2.2.2.2.2.2.1 ▸ hEq ▸ pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
        · exfalso
          have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inr dc) =
              line (Sum.inr do_) (Sum.inr dz) :=
            line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
              (hB_eq ▸ ⟨dc, Set.mem_univ _, rfl⟩) ho.ne_oc
          exact hprops.1.2.2.2.2.2 (hEq ▸ pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
      · exfalso
        have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inr da') =
            line (Sum.inr do_) (Sum.inr dz) :=
          line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
            (hB_eq ▸ ⟨da', Set.mem_univ _, rfl⟩) ho.ne_oa'
        exact hprops.1.2.2.2.2.1
          (ho.2.2.2.2.2.1 ▸ hEq ▸ pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
    · exfalso
      have hEq : line (Sum.inr do_ : SpreadCompletion X) (Sum.inr da) =
          line (Sum.inr do_) (Sum.inr dz) :=
        line_eq_of_mem (pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))
          (hB_eq ▸ ⟨da, Set.mem_univ _, rfl⟩) ho.ne_oa
      exact hprops.1.2.2.2.2.1 (hEq ▸ pair_subset_line (Sum.inr do_) (Sum.inr dz) (by simp))

private lemma spreadCompletion_rank_triple_two (h3rk : IsKRanked X 3) {p q r : SpreadCompletion X}
    (hpq : p ≠ q) (hr : r ∈ @line _ (spreadCompletionLiner h3rk) p q) :
    letI := spreadCompletionLiner h3rk
    rank ({p, q, r} : Set (SpreadCompletion X)) = 2 := by
  let := spreadCompletionLiner h3rk
  have hsub1 : ({p, q} : Set (SpreadCompletion X)) ⊆ {p, q, r} := by
    intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
  have hsub2 : ({p, q, r} : Set (SpreadCompletion X)) ⊆ line p q := by
    intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact pair_subset_line t q (by simp)
    · exact pair_subset_line p t (by simp)
    · exact hr
  have h2 : rank (line p q) = 2 :=
    ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq, rfl⟩).2
  exact le_antisymm (h2 ▸ rank_mono hsub2)
    ((by rw [← rank_flatHull, flatHull_pair]; exact h2 : rank ({p, q} : Set _) = 2) ▸
      rank_mono hsub1)

private lemma desargues_swap {Y : Type u} [Liner Y] {o a b c a' b' c' : Y}
    (hdj : DisjointTriangles a b c a' b' c') (hp : ArePerspectiveFrom o a b c a' b' c') :
    DisjointTriangles a' b' c' a b c ∧ ArePerspectiveFrom o a' b' c' a b c := by
  refine ⟨by unfold DisjointTriangles at hdj ⊢; rwa [Set.inter_comm], ?_⟩
  rcases hp with ⟨h1, h2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
  exact ⟨h2, h1, hea ▸ hLa, heb ▸ hLb, hec ▸ hLc, hea.symm, heb.symm, hec.symm,
    by rwa [← hea, ← heb], by rwa [← hea, ← hec], by rwa [← heb, ← hec]⟩

private lemma desargues_perm_ab {Y : Type u} [Liner Y] {o a b c a' b' c' : Y}
    (hdj : DisjointTriangles a b c a' b' c') (hp : ArePerspectiveFrom o a b c a' b' c') :
    DisjointTriangles b a c b' a' c' ∧ ArePerspectiveFrom o b a c b' a' c' := by
  have h1 : ({b, a, c} : Set Y) = {a, b, c} := by ext t; simp; tauto
  have h2 : ({b', a', c'} : Set Y) = {a', b', c'} := by ext t; simp; tauto
  refine ⟨by unfold DisjointTriangles at hdj ⊢; rwa [h1, h2], ?_⟩
  rcases hp with ⟨hT1, hT2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
  exact ⟨by unfold IsTriangle; rwa [h1], by unfold IsTriangle; rwa [h2],
    hLb, hLa, hLc, heb, hea, hec, hab'.symm, hbc', hac'⟩

private lemma desargues_perm_bc {Y : Type u} [Liner Y] {o a b c a' b' c' : Y}
    (hdj : DisjointTriangles a b c a' b' c') (hp : ArePerspectiveFrom o a b c a' b' c') :
    DisjointTriangles a c b a' c' b' ∧ ArePerspectiveFrom o a c b a' c' b' := by
  have h1 : ({a, c, b} : Set Y) = {a, b, c} := by ext t; simp; tauto
  have h2 : ({a', c', b'} : Set Y) = {a', b', c'} := by ext t; simp; tauto
  refine ⟨by unfold DisjointTriangles at hdj ⊢; rwa [h1, h2], ?_⟩
  rcases hp with ⟨hT1, hT2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
  exact ⟨by unfold IsTriangle; rwa [h1], by unfold IsTriangle; rwa [h2],
    hLa, hLc, hLb, hea, hec, heb, hac', hab', hbc'.symm⟩

private lemma desargues_perm_ac {Y : Type u} [Liner Y] {o a b c a' b' c' : Y}
    (hdj : DisjointTriangles a b c a' b' c') (hp : ArePerspectiveFrom o a b c a' b' c') :
    DisjointTriangles c b a c' b' a' ∧ ArePerspectiveFrom o c b a c' b' a' := by
  have h1 : ({c, b, a} : Set Y) = {a, b, c} := by ext t; simp; tauto
  have h2 : ({c', b', a'} : Set Y) = {a', b', c'} := by ext t; simp; tauto
  refine ⟨by unfold DisjointTriangles at hdj ⊢; rwa [h1, h2], ?_⟩
  rcases hp with ⟨hT1, hT2, hLa, hLb, hLc, hea, heb, hec, hab', hac', hbc'⟩
  exact ⟨by unfold IsTriangle; rwa [h1], by unfold IsTriangle; rwa [h2],
    hLc, hLb, hLa, hec, heb, hea, hbc'.symm, hac'.symm, hab'.symm⟩

private lemma spreadCompletion_contra_side (h3rk : IsKRanked X 3)
    {d₁ d₂ : Boundary X} {p : X} {L' : Set (SpreadCompletion X)}
    (heq : @line _ (spreadCompletionLiner h3rk) (Sum.inr d₁) (Sum.inr d₂) ∩ L' = {Sum.inl p}) :
    False := by
  let := spreadCompletionLiner h3rk
  have hmem := isFlat_boundary h3rk _ ⟨d₁, Set.mem_univ _, rfl⟩ _ ⟨d₂, Set.mem_univ _, rfl⟩
    ((Set.mem_inter_iff _ _ _).mp (heq ▸ Set.mem_singleton (Sum.inl p))).1
  rcases hmem with ⟨_, _, h⟩; cases h

private lemma spreadCompletion_contra_ray (h3rk : IsKRanked X 3)
    {o : X} {d₁ d₂ : Boundary X}
    (heq : @line _ (spreadCompletionLiner h3rk) (Sum.inl o) (Sum.inr d₁) =
      @line _ (spreadCompletionLiner h3rk) (Sum.inl o) (Sum.inr d₂))
    (hne : d₁ ≠ d₂) : False := by
  let := spreadCompletionLiner h3rk
  have hEq : line (Sum.inr d₁ : SpreadCompletion X) (Sum.inr d₂) =
      line (Sum.inl o) (Sum.inr d₁) :=
    line_eq_of_mem
      (pair_subset_line (Sum.inl o) (Sum.inr d₁) (Set.mem_insert_of_mem _ rfl))
      (heq ▸ pair_subset_line (Sum.inl o) (Sum.inr d₂) (Set.mem_insert_of_mem _ rfl))
      (fun h => hne (Sum.inr.inj h))
  have hmem := isFlat_boundary h3rk _ ⟨d₁, Set.mem_univ _, rfl⟩ _ ⟨d₂, Set.mem_univ _, rfl⟩
    (hEq.symm ▸ pair_subset_line (Sum.inl o) (Sum.inr d₁) (Set.mem_insert _ _))
  rcases hmem with ⟨_, _, h⟩; cases h

private lemma spreadCompletion_desargues_zero_xyz_o_inr (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {do_ : Boundary X} {a b c a' b' c' : SpreadCompletion X} {x y z : X}
    (hdisj : DisjointTriangles a b c a' b' c')
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inr do_) a b c a' b' c')
    (hab : @line _ (spreadCompletionLiner h3rk) a b ∩
      @line _ (spreadCompletionLiner h3rk) a' b' = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) b c ∩
      @line _ (spreadCompletionLiner h3rk) b' c' = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) a c ∩
      @line _ (spreadCompletionLiner h3rk) a' c' = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    rank ({Sum.inl x, Sum.inl y, Sum.inl z} : Set (SpreadCompletion X)) = 2 := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  have hnot_B : ∀ {u : X}, (Sum.inl u : SpreadCompletion X) ∉
      (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) := by
    rintro u ⟨_, _, h⟩; cases h
  have hBflat := isFlat_boundary h3rk
  rcases a with a | da
  · rcases a' with a' | da'
    · rcases b with b | db
      · rcases b' with b' | db'
        · rcases c with c | dc
          · rcases c' with c' | dc'
            · exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1
                (spreadCompletion_desargues_case1_1 h3rk hDes hPA hReg hPlane hdisj ho hab hbc hac)
            · exfalso
              exact hnot_B (u := c)
                (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨dc', Set.mem_univ _, rfl⟩
                  (ho.2.2.2.2.2.2.2.1.symm ▸
                    pair_subset_line (Sum.inr do_) (Sum.inl c) (Set.mem_insert_of_mem _ rfl)))
          · rcases c' with c' | dc'
            · exfalso
              exact hnot_B (u := c')
                (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨dc, Set.mem_univ _, rfl⟩
                  (ho.2.2.2.2.2.2.2.1 ▸
                    pair_subset_line (Sum.inr do_) (Sum.inl c') (Set.mem_insert_of_mem _ rfl)))
            · exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1
                (spreadCompletion_desargues_case3_1 h3rk hDes hPA hReg hPlane hdisj ho hab hbc hac)
        · exfalso
          exact hnot_B (u := b)
            (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨db', Set.mem_univ _, rfl⟩
              (ho.2.2.2.2.2.2.1.symm ▸
                pair_subset_line (Sum.inr do_) (Sum.inl b) (Set.mem_insert_of_mem _ rfl)))
      · rcases b' with b' | db'
        · exfalso
          exact hnot_B (u := b')
            (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨db, Set.mem_univ _, rfl⟩
              (ho.2.2.2.2.2.2.1 ▸
                pair_subset_line (Sum.inr do_) (Sum.inl b') (Set.mem_insert_of_mem _ rfl)))
        · rcases c with c | dc
          · rcases c' with c' | dc'
            · have ⟨hdj', ho'⟩ := desargues_perm_bc hdisj ho
              have hset : ({Sum.inl z, Sum.inl y, Sum.inl x} : Set (SpreadCompletion X)) =
                  {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
              rw [← hset]
              exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.2.symm
                (spreadCompletion_desargues_case3_1 h3rk hDes hPA hReg hPlane hdj' ho'
                  hac (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hbc) hab)
            · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hbc))
          · exact False.elim (spreadCompletion_contra_side h3rk hbc)
    · exfalso
      exact hnot_B (u := a)
        (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨da', Set.mem_univ _, rfl⟩
          (ho.2.2.2.2.2.1.symm ▸
            pair_subset_line (Sum.inr do_) (Sum.inl a) (Set.mem_insert_of_mem _ rfl)))
  · rcases a' with a' | da'
    · exfalso
      exact hnot_B (u := a')
        (hBflat _ ⟨do_, Set.mem_univ _, rfl⟩ _ ⟨da, Set.mem_univ _, rfl⟩
          (ho.2.2.2.2.2.1 ▸
            pair_subset_line (Sum.inr do_) (Sum.inl a') (Set.mem_insert_of_mem _ rfl)))
    · rcases b with b | db
      · rcases b' with b' | db'
        · rcases c with c | dc
          · rcases c' with c' | dc'
            · have ⟨hdj', ho'⟩ := desargues_perm_ac hdisj ho
              have hset : ({Sum.inl y, Sum.inl x, Sum.inl z} : Set (SpreadCompletion X)) =
                  {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
              rw [← hset]
              exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1.symm
                (spreadCompletion_desargues_case3_1 h3rk hDes hPA hReg hPlane hdj' ho'
                  (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hbc)
                  (by rw [line_comm (Sum.inl b), line_comm (Sum.inl b')]; exact hab)
                  (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hac))
            · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hac))
          · exact False.elim (spreadCompletion_contra_side h3rk hac)
        · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hab))
      · exact False.elim (spreadCompletion_contra_side h3rk hab)

private lemma spreadCompletion_desargues_zero_xyz_o_inl_a_inr (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {o : X} {da : Boundary X} {b c a' b' c' : SpreadCompletion X} {x y z : X}
    (hdisj : DisjointTriangles (Sum.inr da) b c a' b' c')
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inr da) b c a' b' c')
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inr da) b ∩
      @line _ (spreadCompletionLiner h3rk) a' b' = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) b c ∩
      @line _ (spreadCompletionLiner h3rk) b' c' = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inr da) c ∩
      @line _ (spreadCompletionLiner h3rk) a' c' = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    rank ({Sum.inl x, Sum.inl y, Sum.inl z} : Set (SpreadCompletion X)) = 2 := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  rcases b with b | db
  · rcases c with c | dc
    · rcases a' with a' | da'
      · rcases b' with b' | db'
        · rcases c' with c' | dc'
          · have ⟨hdj1, ho1⟩ := desargues_swap hdisj ho
            have ⟨hdj2, ho2⟩ := desargues_perm_ac hdj1 ho1
            have hset : ({Sum.inl y, Sum.inl x, Sum.inl z} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1.symm
              (spreadCompletion_desargues_case1_3 h3rk hDes hPA hReg hPlane hdj2 ho2
                (by
                  rw [line_comm (Sum.inl c'), line_comm (Sum.inl c), Set.inter_comm]
                  exact hbc)
                (by
                  rw [line_comm (Sum.inl b'), line_comm (Sum.inl b), Set.inter_comm]
                  exact hab)
                (by
                  rw [line_comm (Sum.inl c'), line_comm (Sum.inl c), Set.inter_comm]
                  exact hac))
          · have ⟨hdj1, ho1⟩ := desargues_perm_ab hdisj ho
            have hset : ({Sum.inl x, Sum.inl z, Sum.inl y} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.1
              (spreadCompletion_desargues_case2_2 h3rk hDes hPA hReg hPlane hdj1 ho1
                (by rw [line_comm (Sum.inl b), line_comm (Sum.inl b')]; exact hab) hac hbc)
        · rcases c' with c' | dc'
          · have ⟨hdj3, ho3⟩ := desargues_perm_bc hdisj ho
            have ⟨hdj4, ho4⟩ := desargues_perm_ab hdj3 ho3
            have hset : ({Sum.inl z, Sum.inl x, Sum.inl y} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.1.symm
              (spreadCompletion_desargues_case2_2 h3rk hDes hPA hReg hPlane hdj4 ho4
                (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hac)
                hab
                (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hbc))
          · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hbc))
      · exact False.elim (spreadCompletion_contra_ray h3rk ho.2.2.2.2.2.1 (fun h =>
          not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inr da : SpreadCompletion X) ∈ _)
            (by rw [h]; simp)))
    · exact False.elim (spreadCompletion_contra_side h3rk hac)
  · exact False.elim (spreadCompletion_contra_side h3rk hab)

private lemma spreadCompletion_desargues_zero_xyz_o_inl_a_inl (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {o a : X} {b c a' b' c' : SpreadCompletion X} {x y z : X}
    (hdisj : DisjointTriangles (Sum.inl a) b c a' b' c')
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk)
      (Sum.inl o) (Sum.inl a) b c a' b' c')
    (hab : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) b ∩
      @line _ (spreadCompletionLiner h3rk) a' b' = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) b c ∩
      @line _ (spreadCompletionLiner h3rk) b' c' = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) (Sum.inl a) c ∩
      @line _ (spreadCompletionLiner h3rk) a' c' = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    rank ({Sum.inl x, Sum.inl y, Sum.inl z} : Set (SpreadCompletion X)) = 2 := by
  let := spreadCompletionLiner h3rk
  have hprops := desargues_config_props hdisj ho hab hbc hac
  rcases b with b | db
  · rcases c with c | dc
    · rcases a' with a' | da'
      · rcases b' with b' | db'
        · rcases c' with c' | dc'
          · exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1
              (spreadCompletion_desargues_case0 h3rk hDes hPlane hdisj ho hab hbc hac)
          · exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1
              (spreadCompletion_desargues_case1_3 h3rk hDes hPA hReg hPlane hdisj ho hab hbc hac)
        · rcases c' with c' | dc'
          · have ⟨hdj1, ho1⟩ := desargues_perm_bc hdisj ho
            have hset : ({Sum.inl z, Sum.inl y, Sum.inl x} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.2.symm
              (spreadCompletion_desargues_case1_3 h3rk hDes hPA hReg hPlane hdj1 ho1
                hac (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hbc) hab)
          · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hbc))
      · rcases b' with b' | db'
        · rcases c' with c' | dc'
          · have ⟨hdj1, ho1⟩ := desargues_perm_ac hdisj ho
            have hset : ({Sum.inl y, Sum.inl x, Sum.inl z} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1.symm
              (spreadCompletion_desargues_case1_3 h3rk hDes hPA hReg hPlane hdj1 ho1
                (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hbc)
                (by rw [line_comm (Sum.inl b), line_comm (Sum.inl b')]; exact hab)
                (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hac))
          · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hac))
        · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hab))
    · rcases c' with c' | dc'
      · rcases a' with a' | da'
        · rcases b' with b' | db'
          · have ⟨hdj1, ho1⟩ := desargues_swap hdisj ho
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1
              (spreadCompletion_desargues_case1_3 h3rk hDes hPA hReg hPlane hdj1 ho1
                (Set.inter_comm _ _ ▸ hab) (Set.inter_comm _ _ ▸ hbc)
                (Set.inter_comm _ _ ▸ hac))
          · have ⟨hdj1, ho1⟩ := desargues_perm_bc hdisj ho
            have hset : ({Sum.inl z, Sum.inl y, Sum.inl x} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.2.symm
              (spreadCompletion_desargues_case2_2 h3rk hDes hPA hReg hPlane hdj1 ho1
                hac (by rw [line_comm (Sum.inr dc), line_comm (Sum.inl c')]; exact hbc) hab)
        · rcases b' with b' | db'
          · have ⟨hdj1, ho1⟩ := desargues_perm_bc hdisj ho
            have ⟨hdj2, ho2⟩ := desargues_perm_ac hdj1 ho1
            have hset : ({Sum.inl y, Sum.inl z, Sum.inl x} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.2
              (spreadCompletion_desargues_case2_2 h3rk hDes hPA hReg hPlane hdj2 ho2
                hbc
                (by rw [line_comm (Sum.inr dc), line_comm (Sum.inl c')]; exact hac)
                (by rw [line_comm (Sum.inl b), line_comm (Sum.inl b')]; exact hab))
          · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hab))
      · exact False.elim (spreadCompletion_contra_ray h3rk ho.2.2.2.2.2.2.2.1 (fun h =>
          not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inr dc : SpreadCompletion X) ∈ _)
            (by rw [h]; simp)))
  · rcases c with c | dc
    · rcases b' with b' | db'
      · rcases a' with a' | da'
        · rcases c' with c' | dc'
          · have ⟨hdj1, ho1⟩ := desargues_swap hdisj ho
            have ⟨hdj2, ho2⟩ := desargues_perm_bc hdj1 ho1
            have hset : ({Sum.inl z, Sum.inl y, Sum.inl x} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.2.2.symm
              (spreadCompletion_desargues_case1_3 h3rk hDes hPA hReg hPlane hdj2 ho2
                (Set.inter_comm _ _ ▸ hac)
                (by
                  rw [line_comm (Sum.inl c'), line_comm (Sum.inl c), Set.inter_comm]
                  exact hbc)
                (Set.inter_comm _ _ ▸ hab))
          · exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1
              (spreadCompletion_desargues_case2_2 h3rk hDes hPA hReg hPlane hdisj ho hab hbc hac)
        · rcases c' with c' | dc'
          · have ⟨hdj1, ho1⟩ := desargues_perm_ac hdisj ho
            have hset : ({Sum.inl y, Sum.inl x, Sum.inl z} : Set (SpreadCompletion X)) =
                {Sum.inl x, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
            rw [← hset]
            exact spreadCompletion_rank_triple_two h3rk hprops.2.1.1.symm
              (spreadCompletion_desargues_case2_2 h3rk hDes hPA hReg hPlane hdj1 ho1
                (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hbc)
                (by rw [line_comm (Sum.inr db), line_comm (Sum.inl b')]; exact hab)
                (by rw [line_comm (Sum.inl c), line_comm (Sum.inl c')]; exact hac))
          · exact False.elim (spreadCompletion_contra_side h3rk (Set.inter_comm _ _ ▸ hac))
      · exact False.elim (spreadCompletion_contra_ray h3rk ho.2.2.2.2.2.2.1 (fun h =>
          not_mem_of_inter_eq_empty hdisj (by simp : (Sum.inr db : SpreadCompletion X) ∈ _)
            (by rw [h]; simp)))
    · exact False.elim (spreadCompletion_contra_side h3rk hbc)

/-- Dispatch helper: handles the case `x, y, z ∈ X`. -/
private lemma spreadCompletion_desargues_zero_xyz_boundary (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X)
    {o a b c a' b' c' : SpreadCompletion X} {x y z : X}
    (hdisj : DisjointTriangles a b c a' b' c')
    (ho : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk) o a b c a' b' c')
    (hab : @line _ (spreadCompletionLiner h3rk) a b ∩
      @line _ (spreadCompletionLiner h3rk) a' b' = {Sum.inl x})
    (hbc : @line _ (spreadCompletionLiner h3rk) b c ∩
      @line _ (spreadCompletionLiner h3rk) b' c' = {Sum.inl y})
    (hac : @line _ (spreadCompletionLiner h3rk) a c ∩
      @line _ (spreadCompletionLiner h3rk) a' c' = {Sum.inl z}) :
    letI := spreadCompletionLiner h3rk
    rank ({Sum.inl x, Sum.inl y, Sum.inl z} : Set (SpreadCompletion X)) = 2 := by
  rcases o with o | do_
  · rcases a with a | da
    · exact spreadCompletion_desargues_zero_xyz_o_inl_a_inl h3rk hDes hPA hReg hPlane
        hdisj ho hab hbc hac
    · exact spreadCompletion_desargues_zero_xyz_o_inl_a_inr h3rk hDes hPA hReg hPlane
        hdisj ho hab hbc hac
  · exact spreadCompletion_desargues_zero_xyz_o_inr h3rk hDes hPA hReg hPlane
      hdisj ho hab hbc hac

private lemma spreadCompletion_desargues_contra_two_bd (h3rk : IsKRanked X 3)
    (hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hPlaneX : IsPlaneLiner X)
    (hProjS : @IsProjective (SpreadCompletion X) (spreadCompletionLiner h3rk))
    (hrk3 : @rank (SpreadCompletion X) (spreadCompletionLiner h3rk) Set.univ = 3)
    (hXne : Nonempty X)
    {o a b c a' b' c' : SpreadCompletion X} {dx dy : Boundary X} {z : X}
    (hdj : DisjointTriangles a b c a' b' c')
    (hp : @ArePerspectiveFrom (SpreadCompletion X) (spreadCompletionLiner h3rk) o a b c a' b' c')
    (h1 : @line _ (spreadCompletionLiner h3rk) a b ∩
      @line _ (spreadCompletionLiner h3rk) a' b' = {Sum.inr dx})
    (h2 : @line _ (spreadCompletionLiner h3rk) b c ∩
      @line _ (spreadCompletionLiner h3rk) b' c' = {Sum.inr dy})
    (h3 : @line _ (spreadCompletionLiner h3rk) a c ∩
      @line _ (spreadCompletionLiner h3rk) a' c' = {Sum.inl z}) : False := by
  let := spreadCompletionLiner h3rk
  have hBflat : IsFlat (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) :=
    isFlat_boundary h3rk
  have hRankS : IsRanked (SpreadCompletion X) :=
    (isRanked_and_hasExchange_of_isProjective hProjS).1
  have hnot_B : ∀ {u : X}, (Sum.inl u : SpreadCompletion X) ∉
      (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) := by
    rintro u ⟨_, _, h⟩; cases h
  have hB_lt3 : rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) < 3 := by
    have hne_univ : (Sum.inr '' (Set.univ : Set (Boundary X)) :
      Set (SpreadCompletion X)) ≠ Set.univ := by
      intro h; obtain ⟨x₀⟩ := hXne; exact hnot_B (h ▸ Set.mem_univ (Sum.inl x₀))
    exact lt_of_le_of_ne (hrk3 ▸ rank_mono (Set.subset_univ _)) fun h3' =>
      hne_univ (hRankS _ Set.univ hBflat isFlat_univ (Set.subset_univ _) (h3'.trans hrk3.symm)
        (by rw [h3']; exact Cardinal.ofNat_lt_aleph0))
  have hp' := desargues_config_props hdj hp h1 h2 h3
  have hsub : line (Sum.inr dx : SpreadCompletion X) (Sum.inr dy) ⊆
      Sum.inr '' (Set.univ : Set (Boundary X)) :=
    hBflat _ ⟨dx, Set.mem_univ _, rfl⟩ _ ⟨dy, Set.mem_univ _, rfl⟩
  have hrk2 : rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) = 2 :=
    le_antisymm
      (cardinal_le_nat_of_lt_succ (k := 2) (by
        have h21 : ((2 + 1 : ℕ) : Cardinal.{u}) = 3 := by norm_num
        rwa [h21]))
      ((((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hp'.2.1.1, rfl⟩).2) ▸ rank_mono hsub)
  have hB_eq : line (Sum.inr dx : SpreadCompletion X) (Sum.inr dy) =
      Sum.inr '' (Set.univ : Set (Boundary X)) :=
    hRankS _ _ (isFlat_line _ _) hBflat hsub
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hp'.2.1.1, rfl⟩).2, hrk2])
      (by
        rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hp'.2.1.1, rfl⟩).2]
        exact Cardinal.ofNat_lt_aleph0)
  have hnot_inr : ∀ u ∈ ({a, b, c, a', b', c'} : Set (SpreadCompletion X)),
      ∀ d : Boundary X, u ≠ Sum.inr d := fun u hu d heq =>
    (hp'.2.2 u hu).1 (hB_eq.symm ▸ heq ▸ ⟨d, Set.mem_univ _, rfl⟩)
  rcases a with a | da
  · rcases b with b | db
    · rcases c with c | dc
      · rcases a' with a' | da'
        · rcases b' with b' | db'
          · rcases c' with c' | dc'
            · rcases o with o | do_
              · have hperspX : AreCentrallyPerspective a b c a' b' c' :=
                  ⟨o, isTriangle_of_inl h3rk hp.1, isTriangle_of_inl h3rk hp.2.1,
                    ⟨o, a, fun h => hp.ne_oa (congrArg Sum.inl h), rfl⟩,
                    ⟨o, b, fun h => hp.ne_ob (congrArg Sum.inl h), rfl⟩,
                    ⟨o, c, fun h => hp.ne_oc (congrArg Sum.inl h), rfl⟩,
                    by rw [← inl_preimage_line h3rk o a, ← inl_preimage_line h3rk o a',
                      hp.2.2.2.2.2.1],
                    by rw [← inl_preimage_line h3rk o b, ← inl_preimage_line h3rk o b',
                      hp.2.2.2.2.2.2.1],
                    by rw [← inl_preimage_line h3rk o c, ← inl_preimage_line h3rk o c',
                      hp.2.2.2.2.2.2.2.1],
                    fun h => hp.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two hp.2.2.1 hp.2.2.2.1
                      (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
                      (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
                      (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
                      ((inl_mem_line_iff h3rk o b a).mpr (h ▸ pair_subset_line o a (by simp)))
                      hp.ne_oa),
                    fun h => hp.2.2.2.2.2.2.2.2.2.1 (IsLine.eq_of_mem_two hp.2.2.1 hp.2.2.2.2.1
                      (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
                      (pair_subset_line (Sum.inl o) (Sum.inl a) (by simp))
                      (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
                      ((inl_mem_line_iff h3rk o c a).mpr (h ▸ pair_subset_line o a (by simp)))
                      hp.ne_oa),
                    fun h => hp.2.2.2.2.2.2.2.2.2.2 (IsLine.eq_of_mem_two hp.2.2.2.1 hp.2.2.2.2.1
                      (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
                      (pair_subset_line (Sum.inl o) (Sum.inl b) (by simp))
                      (pair_subset_line (Sum.inl o) (Sum.inl c) (by simp))
                      ((inl_mem_line_iff h3rk o c b).mpr (h ▸ pair_subset_line o b (by simp)))
                      hp.ne_ob)⟩
                have hemp := hasAffineDesargues_of_isDesarguesian hDes Set.univ
                  ⟨isFlat_univ, hPlaneX⟩ a b c a' b' c'
                  (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
                  (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hperspX
                  (inter_line_inl_eq_empty_of_inr h3rk h1)
                  (inter_line_inl_eq_empty_of_inr h3rk h2)
                exact Set.notMem_empty z
                  (hemp ▸ (inter_line_inl_eq_singleton h3rk h3 ▸ Set.mem_singleton z))
              · exact spreadCompletion_desargues_case3_2 h3rk hDes hPA hReg hPlaneX
                  hdj hp h1 h2 h3
            · exact hnot_inr _ (by simp) dc' rfl
          · exact hnot_inr _ (by simp) db' rfl
        · exact hnot_inr _ (by simp) da' rfl
      · exact hnot_inr _ (by simp) dc rfl
    · exact hnot_inr _ (by simp) db rfl
  · exact hnot_inr _ (by simp) da rfl

/-- **Theorem 10.9.1.** The spread completion of any Desarguesian completely regular liner is
a Desarguesian projective liner. -/
theorem isDesarguesian_spreadCompletion (hDes : IsDesarguesian X) (hCR : IsCompletelyRegular X) :
    letI := spreadCompletionLiner hCR.1
    IsDesarguesian (SpreadCompletion X) := by
  let := spreadCompletionLiner hCR.1
  by_cases hrk2 : rank (Set.univ : Set (SpreadCompletion X)) ≤ 2
  · exact isDesarguesian_of_rank_univ_le_two hrk2
  by_cases hProjX : IsProjective X
  · by_cases hne2 : rank (Set.univ : Set X) ≠ 2
    · have : IsEmpty (Boundary X) := isEmpty_boundary_of_isProjective_of_rank_ne_two hProjX hne2
      exact (spreadCompletionEquivSelfOfIsEmpty hCR.1).isDesarguesian_iff.mp hDes
    · push Not at hne2
      exfalso
      have hLineX : IsLine (Set.univ : Set X) :=
        (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, hne2⟩
      obtain ⟨u, _, v, _, huv⟩ := hLineX.exists_two_ne
      have hsub : (Set.univ : Set (SpreadCompletion X)) ⊆
          line (Sum.inl u : SpreadCompletion X) (Sum.inl v) := by
        intro p _
        cases p with
        | inl w =>
          exact (inl_mem_line_iff hCR.1 u v w).mpr
            ((hLineX.line_eq (Set.mem_univ u) (Set.mem_univ v) huv).symm ▸ Set.mem_univ w)
        | inr d =>
          have hL_univ : (Set.univ : Set X) ∈ d.1 := by
            obtain ⟨L, hLd, _⟩ := d.existsUnique_line u
            have hL_eq : L = Set.univ := by
              obtain ⟨a, haL, b, hbL, hab⟩ := (d.isSpread.1 L hLd.1).exists_two_ne
              exact (hLineX.eq_of_mem_two (d.isSpread.1 L hLd.1)
                (Set.mem_univ a) (Set.mem_univ b) haL hbL hab).symm
            exact hL_eq ▸ hLd.1
          have hL_sp : IsSpreadingLine (Set.univ : Set X) := d.isSpreadingLine_of_mem hL_univ
          have hd_eq : d = Boundary.ofSpreading hL_sp :=
            Boundary.eq_of_mem_mem hL_univ (Boundary.mem_ofSpreading hL_sp)
          rw [hd_eq]
          have hLineS := spreadCompletion_line_of_isSpreadingLine hCR.1 hL_sp
          rw [hLineS.line_eq (Or.inr ⟨u, Set.mem_univ _, rfl⟩)
            (Or.inr ⟨v, Set.mem_univ _, rfl⟩) (fun h => huv (Sum.inl.inj h))]
          exact Or.inl rfl
      exact hrk2 ((rank_mono hsub).trans
        (((isLine_iff_isFlat_and_rank_eq_two _).mp
          ⟨Sum.inl u, Sum.inl v, fun h => huv (Sum.inl.inj h), rfl⟩).2).le)
  obtain ⟨h3rk', hProjS, h3S⟩ :=
    spreadCompletion_isProjective_and_three_long_of_not_isProjective hCR hProjX
  have hEqInst : h3rk' = hCR.1 := Subsingleton.elim _ _
  subst hEqInst
  by_cases hrk3 : rank (Set.univ : Set (SpreadCompletion X)) ≠ 3
  · intro P _ a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
    exact Or.inr (desargues_projective h3S hProjS hrk3 hdisj hpersp).2
  push Not at hrk3
  obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3S hProjS
  by_cases hμ3 : μ = 3
  · have hS : IsSteiner (SpreadCompletion X) := by
      intro L hL hrk
      rw [h2μ L hL hrk, hμ3]
    exact isDesarguesian_of_isSteiner_isKRegular_three hS
      ((isRegular_iff_forall_isKRegular.mp
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjS))) 3)
  have hμ4 : (4 : Cardinal.{u}) ≤ μ := by
    have hμ3_ge : (3 : Cardinal.{u}) ≤ μ := by
      obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3.ge
      obtain ⟨L, hL, _, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
      exact h2μ.mk_line hL ▸ h3S L hL
    have hgt3 : (3 : Cardinal.{u}) < μ := lt_of_le_of_ne hμ3_ge (Ne.symm hμ3)
    exact (by norm_num : (4 : Cardinal.{u}) ≤ 3 + 1).trans (Cardinal.add_one_le_of_lt hgt3)
  have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
  have hPP : IsParaPlayfair X := isParaPlayfair_of_isCompletelyRegular hCR
  have hProcl : IsProclus X := isProclus_of_isParaPlayfair hPP
  have hPA : IsProaffine X := isProaffine_of_isProclus hProcl
  have h3X : IsLong X 3 := by
    intro L hL
    obtain ⟨u, v, huv, rfl⟩ := hL
    have hL' : IsLine (line (Sum.inl u : SpreadCompletion X) (Sum.inl v)) :=
      ⟨Sum.inl u, Sum.inl v, fun h => huv (Sum.inl.inj h), rfl⟩
    have hmk4 : (4 : Cardinal.{u}) ≤ #(line (Sum.inl u : SpreadCompletion X) (Sum.inl v)) :=
      h2μ.mk_line hL' ▸ hμ4
    have hsub : line (Sum.inl u : SpreadCompletion X) (Sum.inl v) ⊆
        (Sum.inl '' line u v) ∪
          (line (Sum.inl u : SpreadCompletion X) (Sum.inl v) ∩ Sum.inr '' Set.univ) := by
      intro p hp
      cases p with
      | inl w => exact Or.inl ⟨w, (inl_mem_line_iff hCR.1 u v w).mp hp, rfl⟩
      | inr d => exact Or.inr ⟨hp, d, Set.mem_univ _, rfl⟩
    have hbd_sub : (line (Sum.inl u : SpreadCompletion X) (Sum.inl v) ∩
        Sum.inr '' Set.univ).Subsingleton := by
      rintro _ ⟨h1, d₁, _, rfl⟩ _ ⟨h2, d₂, _, rfl⟩
      exact congrArg Sum.inr (boundary_eq_of_mem_line hCR.1 huv h1 h2)
    have hle : #(line (Sum.inl u : SpreadCompletion X) (Sum.inl v)) ≤ #(line u v) + 1 := by
      let S₁ : Set (SpreadCompletion X) := Sum.inl '' line u v
      let S₂ : Set (SpreadCompletion X) :=
        line (Sum.inl u : SpreadCompletion X) (Sum.inl v) ∩ Sum.inr '' Set.univ
      calc #(line (Sum.inl u : SpreadCompletion X) (Sum.inl v))
          ≤ #(S₁ ∪ S₂ : Set (SpreadCompletion X)) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #S₁ + #S₂ := Cardinal.mk_union_le S₁ S₂
        _ ≤ #(line u v) + 1 := add_le_add (Cardinal.mk_image_eq Sum.inl_injective).le
            (Cardinal.mk_le_one_iff_set_subsingleton.mpr hbd_sub)
    by_contra hlt3; push Not at hlt3
    have hle2 : #(line u v) ≤ 2 := cardinal_le_nat_of_lt_succ (k := 2) (by norm_num; exact hlt3)
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
      (hmk4.trans hle).trans ((add_le_add hle2 le_rfl).trans
      (by norm_num : (2 : Cardinal.{u}) + 1 ≤ 3))
    exact not_lt_of_ge h4le3 (by norm_num)
  have hXne : Nonempty X := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hProjX (fun o => hemp.elim o)
  have hPC := isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3X)
  let e : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
      map_L_iff := by intro a b c; rfl }
  have h3rng : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := fun L hL => by
    rw [← Cardinal.mk_image_eq e.symm.injective]
    exact h3X (e.symm '' L) ((e.symm.isLine_image_iff L).mpr hL)
  have hPlaneX : IsPlaneLiner X := by
    change rank (Set.univ : Set X) = 3
    have huniv : (Set.univ : Set (Set.range (Sum.inl : X → SpreadCompletion X))) =
        e '' Set.univ := by
      ext y; simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]; exact e.surjective y
    rw [← e.rank_image, ← huniv, rank_eq_of_isProjectiveCompletion hPC h3rng, hrk3]
  intro P hP a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
  right
  obtain ⟨o, ho⟩ := hpersp
  have hPlS : IsPlane (Set.univ : Set (SpreadCompletion X)) := ⟨isFlat_univ, hrk3⟩
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set _)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set _)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set _)) (h ▸ by simp)
  have hab_ne : line a b ≠ line a' b' := fun h => by
    have hA : line o a = line a a' :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
    have hEq : line o a = line a b := by
      rw [hA]; exact line_eq_of_mem (pair_subset_line a b (by simp))
        (h ▸ pair_subset_line a' b' (by simp)) haa'
    exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o a (by simp))
  have hbc_ne : line b c ≠ line b' c' := fun h => by
    have hB : line o b = line b b' :=
      (line_eq_of_mem (pair_subset_line o b (by simp))
        (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
    have hEq : line o b = line b c := by
      rw [hB]; exact line_eq_of_mem (pair_subset_line b c (by simp))
        (h ▸ pair_subset_line b' c' (by simp)) hbb'
    exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o b (by simp))
  have hac_ne : line a c ≠ line a' c' := fun h => by
    have hA : line o a = line a a' :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
    have hEq : line o a = line a c := by
      rw [hA]; exact line_eq_of_mem (pair_subset_line a c (by simp))
        (h ▸ pair_subset_line a' c' (by simp)) haa'
    exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o a (by simp))
  obtain ⟨x, hab⟩ := projective_inter_unique_of_subset_plane hProjS hPlS
    ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a', b', ho.2.1.ne_ab, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
    hab_ne
  obtain ⟨y, hbc⟩ := projective_inter_unique_of_subset_plane hProjS hPlS
    ⟨b, c, ho.1.ne_bc, rfl⟩ ⟨b', c', ho.2.1.ne_bc, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
    hbc_ne
  obtain ⟨z, hac⟩ := projective_inter_unique_of_subset_plane hProjS hPlS
    ⟨a, c, ho.1.ne_ac, rfl⟩ ⟨a', c', ho.2.1.ne_ac, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
    hac_ne
  change rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 2
  rw [hab, hbc, hac]
  have hset : ({x} ∪ {y} ∪ {z} : Set (SpreadCompletion X)) = {x, y, z} := by
    ext t; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  rw [hset]
  have hprops := desargues_config_props hdisj ho hab hbc hac
  rcases x with x | dx
  · rcases y with y | dy
    · rcases z with z | dz
      · exact spreadCompletion_desargues_zero_xyz_boundary hCR.1 hDes hPA hReg hPlaneX
          hdisj ho hab hbc hac
      · exact spreadCompletion_rank_triple_two hCR.1 hprops.2.1.1
          (spreadCompletion_desargues_one_xyz_boundary hCR.1 hDes hPA hReg hProcl hPlaneX
            hProjS hrk3 hdisj ho hab hbc hac)
    · rcases z with z | dz
      · have ⟨hdj1, ho1⟩ := desargues_perm_ab hdisj ho
        have hset' : ({Sum.inl x, Sum.inl z, Sum.inr dy} : Set (SpreadCompletion X)) =
            {Sum.inl x, Sum.inr dy, Sum.inl z} := by ext t; simp; tauto
        rw [← hset']
        exact spreadCompletion_rank_triple_two hCR.1 hprops.2.1.2.1
          (spreadCompletion_desargues_one_xyz_boundary hCR.1 hDes hPA hReg hProcl hPlaneX
            hProjS hrk3 hdj1 ho1
            (by rw [line_comm b a, line_comm b' a']; exact hab) hac hbc)
      · have ⟨hdj1, ho1⟩ := desargues_perm_bc hdisj ho
        exact False.elim (spreadCompletion_desargues_contra_two_bd hCR.1 hDes hPA hReg
          hPlaneX hProjS hrk3 hXne hdj1 ho1 hac
          (by rw [line_comm c b, line_comm c' b']; exact hbc) hab)
  · rcases y with y | dy
    · rcases z with z | dz
      · have ⟨hdj1, ho1⟩ := desargues_perm_bc hdisj ho
        have hset' : ({Sum.inl z, Sum.inl y, Sum.inr dx} : Set (SpreadCompletion X)) =
            {Sum.inr dx, Sum.inl y, Sum.inl z} := by ext t; simp; tauto
        rw [← hset']
        exact spreadCompletion_rank_triple_two hCR.1 hprops.2.1.2.2.symm
          (spreadCompletion_desargues_one_xyz_boundary hCR.1 hDes hPA hReg hProcl hPlaneX
            hProjS hrk3 hdj1 ho1 hac
            (by rw [line_comm c b, line_comm c' b']; exact hbc) hab)
      · have ⟨hdj1, ho1⟩ := desargues_perm_ab hdisj ho
        exact False.elim (spreadCompletion_desargues_contra_two_bd hCR.1 hDes hPA hReg
          hPlaneX hProjS hrk3 hXne hdj1 ho1
          (by rw [line_comm b a, line_comm b' a']; exact hab) hac hbc)
    · rcases z with z | dz
      · exact False.elim (spreadCompletion_desargues_contra_two_bd hCR.1 hDes hPA hReg
          hPlaneX hProjS hrk3 hXne hdisj ho hab hbc hac)
      · have hBflat : IsFlat (Sum.inr '' (Set.univ : Set (Boundary X)) :
        Set (SpreadCompletion X)) :=
          isFlat_boundary hCR.1
        have hRankS : IsRanked (SpreadCompletion X) :=
          (isRanked_and_hasExchange_of_isProjective hProjS).1
        have hB_lt3 : rank (Sum.inr '' (Set.univ : Set (Boundary X)) :
          Set (SpreadCompletion X)) < 3 := by
          have hne : (Sum.inr '' (Set.univ : Set (Boundary X)) :
            Set (SpreadCompletion X)) ≠ Set.univ := by
            intro h; obtain ⟨x₀⟩ := hXne
            rcases (h ▸ Set.mem_univ (Sum.inl x₀)) with ⟨_, _, hc⟩; cases hc
          exact lt_of_le_of_ne (hrk3 ▸ rank_mono (Set.subset_univ _)) fun h3 =>
            hne (hRankS _ Set.univ hBflat isFlat_univ (Set.subset_univ _) (h3.trans hrk3.symm)
              (by rw [h3]; exact Cardinal.ofNat_lt_aleph0))
        have hsub : ({Sum.inr dx, Sum.inr dy, Sum.inr dz} : Set (SpreadCompletion X)) ⊆
            Sum.inr '' (Set.univ : Set (Boundary X)) := by
          intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl <;> exact ⟨_, Set.mem_univ _, rfl⟩
        have hle2 : rank ({Sum.inr dx, Sum.inr dy, Sum.inr dz} : Set (SpreadCompletion X)) ≤ 2 :=
          cardinal_le_nat_of_lt_succ (k := 2) (by norm_num; exact (rank_mono hsub).trans_lt hB_lt3)
        have hge2 : (2 : Cardinal.{u}) ≤
            rank ({Sum.inr dx, Sum.inr dy, Sum.inr dz} : Set (SpreadCompletion X)) := by
          have hsub2 : ({Sum.inr dx, Sum.inr dy} : Set (SpreadCompletion X)) ⊆
              {Sum.inr dx, Sum.inr dy, Sum.inr dz} := by
            intro t ht; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢; tauto
          have h2 : rank ({Sum.inr dx, Sum.inr dy} : Set (SpreadCompletion X)) = 2 := by
            rw [← rank_flatHull, flatHull_pair]
            exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨_, _, hprops.2.1.1, rfl⟩).2
          exact h2 ▸ rank_mono hsub2
        exact le_antisymm hle2 hge2

/-- **Corollary 10.9.5.** Any projective completion of a Desarguesian liner is a
Desarguesian projective liner. -/
theorem isDesarguesian_of_isProjectiveCompletion {Y : Type u} [Liner Y] {S : Set Y}
    (hPC : IsProjectiveCompletion S) (hDes : IsDesarguesian S) : IsDesarguesian Y := by
  have hProj : IsProjective Y := hPC.2.1
  have h3Y : IsLong Y 3 := hPC.1.1
  obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3Y hProj
  by_cases hμ3 : μ = 3
  · have hS : IsSteiner Y := fun L hL hrk => by rw [h2μ L hL hrk, hμ3]
    exact isDesarguesian_of_isSteiner_isKRegular_three hS
      ((isRegular_iff_forall_isKRegular.mp
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProj))) 3)
  have h4Y : IsLong Y 4 := by
    intro L hL
    have hge3 : (3 : Cardinal.{u}) ≤ μ := h2μ.mk_line hL ▸ h3Y L hL
    have hgt3 : (3 : Cardinal.{u}) < μ := lt_of_le_of_ne hge3 (Ne.symm hμ3)
    rw [h2μ.mk_line hL]
    exact (by norm_num : (4 : Cardinal.{u}) ≤ 3 + 1).trans (Cardinal.add_one_le_of_lt hgt3)
  have hHflat : IsFlat (Set.univ \ S : Set Y) :=
    isFlat_horizon_of_isLong_four_isMoufang hPC h4Y (isMoufang_of_isDesarguesian hDes)
  have h3S : IsLong S 3 := by
    intro L hL
    obtain ⟨u, v, huv, rfl⟩ := hL
    have hL' : IsLine (line u.1 v.1) := ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, rfl⟩
    have hmk4 : (4 : Cardinal.{u}) ≤ #(line u.1 v.1) := h4Y _ hL'
    have hsub : line u.1 v.1 ⊆
        (Subtype.val '' (line u v : Set S)) ∪ (line u.1 v.1 ∩ (Set.univ \ S)) := by
      intro p hp
      by_cases hpS : p ∈ S
      · exact Or.inl ⟨⟨p, hpS⟩, by rwa [line_subliner_eq_preimage], rfl⟩
      · exact Or.inr ⟨hp, trivial, hpS⟩
    have hbd_sub : (line u.1 v.1 ∩ (Set.univ \ S)).Subsingleton :=
      inter_subsingleton_of_isProflat (isProflat_of_isFlat hHflat)
        (fun h => h.2 u.2) (fun h => h.2 v.2)
    have hle : #(line u.1 v.1) ≤ #(line u v : Set S) + 1 := by
      let S₁ : Set Y := Subtype.val '' (line u v : Set S)
      let S₂ : Set Y := line u.1 v.1 ∩ (Set.univ \ S)
      calc #(line u.1 v.1)
          ≤ #(S₁ ∪ S₂ : Set Y) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #S₁ + #S₂ := Cardinal.mk_union_le S₁ S₂
        _ ≤ #(line u v : Set S) + 1 := add_le_add (Cardinal.mk_image_eq Subtype.val_injective).le
            (Cardinal.mk_le_one_iff_set_subsingleton.mpr hbd_sub)
    by_contra hlt3; push Not at hlt3
    have hle2 : #(line u v : Set S) ≤ 2 :=
      cardinal_le_nat_of_lt_succ (k := 2) (by norm_num; exact hlt3)
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
      (hmk4.trans hle).trans
        ((add_le_add hle2 le_rfl).trans (by norm_num : (2 : Cardinal.{u}) + 1 ≤ 3))
    exact not_lt_of_ge h4le3 (by norm_num)
  have hPA : IsProaffine S :=
    ((isProclus_tfae_of_isProjectiveCompletion hPC).out 3 2).mp (isProflat_of_isFlat hHflat)
  have hReg : IsRegular S := (flat_horizon_props hPC h3S hHflat).2.1
  have hCR : IsCompletelyRegular S :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  let eId : LinerEquiv S S := { toEquiv := Equiv.refl S, map_L_iff := by intro _ _ _; rfl }
  obtain ⟨F, _, _⟩ := existsUnique_linerEquiv_spreadCompletion hCR h3S hPC eId
  let := spreadCompletionLiner hCR.1
  exact F.isDesarguesian_iff.mpr (isDesarguesian_spreadCompletion hDes hCR)

/-- **Theorem 10.9.6.** Characterization of Desarguesian proaffine regular liners via
their spread completion. -/
theorem desarguesian_spreadCompletion_tfae :
    List.TFAE [
      IsDesarguesian X ∧ IsProaffine X ∧ IsRegular X,
      IsCompletely IsDesarguesian X,
      ∃ h3rk : IsKRanked X 3,
        letI := spreadCompletionLiner h3rk
        IsDesarguesian (SpreadCompletion X) ∧ IsProjective (SpreadCompletion X)
    ] := by
  tfae_have 1 → 3 := by
    rintro ⟨hDes, hPA, hReg⟩
    have hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
    let := spreadCompletionLiner hCR.1
    have hProjS : IsProjective (SpreadCompletion X) :=
      ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
    exact ⟨hCR.1, isDesarguesian_spreadCompletion hDes hCR, hProjS⟩
  tfae_have 3 → 2 := by
    rintro ⟨h3rk, hDesS, hProjS⟩
    let := spreadCompletionLiner h3rk
    exact ⟨⟨h3rk, isStronglyRegular_of_isProjective hProjS⟩, hDesS⟩
  tfae_have 2 → 1 := by
    rintro ⟨hCR, hDesS⟩
    let := spreadCompletionLiner hCR.1
    have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
    have hPA : IsProaffine X :=
      isProaffine_of_isProclus (isProclus_of_isParaPlayfair
      (isParaPlayfair_of_isCompletelyRegular hCR))
    have hProjS : IsProjective (SpreadCompletion X) :=
      ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
    let S : Set (SpreadCompletion X) := Set.range Sum.inl
    have hHflat : IsFlat (Set.univ \ S : Set (SpreadCompletion X)) := by
      have hset : (Set.univ \ S : Set (SpreadCompletion X)) = Sum.inr '' Set.univ := by
        ext p; cases p <;> simp [S]
      rw [hset]; exact isFlat_boundary hCR.1
    have hDes_sub : IsDesarguesian ((Set.univ \ (Set.univ \ S) : Set (SpreadCompletion X))) :=
      isDesarguesian_sdiff_of_isProjective hProjS hDesS hHflat
    have hss : (Set.univ \ (Set.univ \ S) : Set (SpreadCompletion X)) = S := by ext p; simp
    rw [hss] at hDes_sub
    let e : LinerEquiv X S :=
      { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
        map_L_iff := by intro _ _ _; rfl }
    exact ⟨e.isDesarguesian_iff.mpr hDes_sub, hPA, hReg⟩
  tfae_finish

/-- **Corollary 10.9.7.** A liner is completely Desarguesian if and only if it is
Desarguesian, proaffine, and regular. -/
theorem isCompletely_isDesarguesian_iff :
    IsCompletely IsDesarguesian X ↔ IsDesarguesian X ∧ IsProaffine X ∧ IsRegular X :=
  (desarguesian_spreadCompletion_tfae (X := X)).out 2 1

/-- **Corollary 10.9.8.** The property of being Desarguesian is complete. -/
theorem isCompleteProperty_isDesarguesian : IsCompleteProperty IsDesarguesian := by
  intro Y _ hCR
  let := spreadCompletionLiner hCR.1
  constructor
  · intro hDes; exact isDesarguesian_spreadCompletion hDes hCR
  · intro hDesS
    exact (isCompletely_isDesarguesian_iff.mp ⟨hCR, hDesS⟩).1

/-- Any flat subliner of a Desarguesian liner is Desarguesian. -/
private lemma isDesarguesian_of_isFlat {Y : Type u} [Liner Y] (hDes : IsDesarguesian Y)
    {F : Set Y} (hF : IsFlat F) : IsDesarguesian F := by
  intro Q hQ a b c a' b' c' ha hb hc ha' hb' hc' hdisj hpersp
  obtain ⟨o, ho⟩ := hpersp
  have hQ_flat : IsFlat (Subtype.val '' Q) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ z hz
    rw [← val_image_line_of_isFlat hF u v] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, hQ.1 u hu v hv hw, rfl⟩
  have hQ_plane : IsPlane (Subtype.val '' Q) := by
    obtain ⟨L₀, hL₀, hL₀Q, p₀, hp₀Q, hp₀L₀⟩ := exists_line_and_point_not_mem_of_isPlane hQ
    obtain ⟨q₁, q₂, hq₁₂, rfl⟩ := hL₀
    have hpl := isPlane_flatHull_insert ⟨q₁.1, q₂.1, Subtype.coe_ne_coe.mpr hq₁₂, rfl⟩
      (fun h => hp₀L₀ (by rwa [line_subliner_eq_preimage]))
    have hsub3 : flatHull (insert p₀.1 (line q₁.1 q₂.1)) ⊆ Subtype.val '' Q :=
      flatHull_minimal hQ_flat (Set.insert_subset ⟨p₀, hp₀Q, rfl⟩ (by
        rw [← val_image_line_of_isFlat hF q₁ q₂]; exact Set.image_mono hL₀Q))
    have hle3 : rank (Subtype.val '' Q) ≤ 3 := by
      obtain ⟨B, hQB, hBk⟩ := exists_set_mk_eq_rank Q
      calc rank (Subtype.val '' Q) ≤ #(Subtype.val '' B) :=
            rank_le_mk_of_subset_flatHull ((Set.image_mono hQB).trans
              (image_flatHull_subset_flatHull_image B))
        _ = #B := Cardinal.mk_image_eq Subtype.val_injective
        _ = rank Q := hBk
        _ = 3 := hQ.2
    exact ⟨hQ_flat, le_antisymm hle3 (hpl.2 ▸ rank_mono hsub3)⟩
  have hdisjY : DisjointTriangles a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y ⟨hy1, hy2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1 hy2
    rcases hy1 with rfl | rfl | rfl
    · rcases hy2 with h | h | h <;>
        exact not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set F))
          (by simp [Subtype.ext h])
    · rcases hy2 with h | h | h <;>
        exact not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set F))
          (by simp [Subtype.ext h])
    · rcases hy2 with h | h | h <;>
        exact not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set F))
          (by simp [Subtype.ext h])
  have hT_lift : ∀ {u v w : F}, IsTriangle u v w → IsTriangle u.1 v.1 w.1 := by
    intro u v w hT
    have hw_not : w.1 ∉ line u.1 v.1 := fun h =>
      hT.not_mem_line_ab (by rwa [line_subliner_eq_preimage])
    have hpl := isPlane_flatHull_insert ⟨u.1, v.1, Subtype.coe_ne_coe.mpr hT.ne_ab, rfl⟩ hw_not
    rw [← flatHull_pair u.1 v.1, flatHull_insert_flatHull] at hpl
    have hset : ({w.1, u.1, v.1} : Set Y) = {u.1, v.1, w.1} := by ext z; simp; tauto
    change rank ({u.1, v.1, w.1} : Set Y) = 3; rw [← rank_flatHull, ← hset]; exact hpl.2
  have hperspY : AreCentrallyPerspective a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
    refine ⟨o.1, hT_lift ho.1, hT_lift ho.2.1,
      ⟨o.1, a.1, Subtype.coe_ne_coe.mpr ho.ne_oa, rfl⟩,
      ⟨o.1, b.1, Subtype.coe_ne_coe.mpr ho.ne_ob, rfl⟩,
      ⟨o.1, c.1, Subtype.coe_ne_coe.mpr ho.ne_oc, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← val_image_line_of_isFlat hF o a, ← val_image_line_of_isFlat hF o a', ho.2.2.2.2.2.1]
    · rw [← val_image_line_of_isFlat hF o b, ← val_image_line_of_isFlat hF o b', ho.2.2.2.2.2.2.1]
    · rw [← val_image_line_of_isFlat hF o c, ← val_image_line_of_isFlat hF o c', ho.2.2.2.2.2.2.2.1]
    · intro h; apply ho.2.2.2.2.2.2.2.2.1
      rw [← val_image_line_of_isFlat hF o a, ← val_image_line_of_isFlat hF o b] at h
      exact Subtype.val_injective.image_injective h
    · intro h; apply ho.2.2.2.2.2.2.2.2.2.1
      rw [← val_image_line_of_isFlat hF o a, ← val_image_line_of_isFlat hF o c] at h
      exact Subtype.val_injective.image_injective h
    · intro h; apply ho.2.2.2.2.2.2.2.2.2.2
      rw [← val_image_line_of_isFlat hF o b, ← val_image_line_of_isFlat hF o c] at h
      exact Subtype.val_injective.image_injective h
  have hres := hDes (Subtype.val '' Q) hQ_plane a.1 b.1 c.1 a'.1 b'.1 c'.1
    ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩ ⟨c', hc', rfl⟩
    hdisjY hperspY
  let TF : Set F := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
  have hT_img : Subtype.val '' TF =
      (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
      (line a.1 c.1 ∩ line a'.1 c'.1) := by
    simp only [TF, Set.image_union, Set.image_inter Subtype.val_injective,
      val_image_line_of_isFlat hF]
  rcases hres with h0 | h2
  · left
    have hemp : TF = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun u hu =>
      rank_ne_zero_of_nonempty ⟨u.1, hT_img ▸ ⟨u, hu, rfl⟩⟩ h0
    change rank TF = 0; rw [hemp, rank_empty]
  · right
    have hLine : IsLine (flatHull (Subtype.val '' TF)) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr
        ⟨isFlat_flatHull _, by rw [rank_flatHull, hT_img]; exact h2⟩
    have hnot_sub : ¬ TF.Subsingleton := fun hsub => by
      have hle1 : rank (Subtype.val '' TF) ≤ 1 :=
        (rank_le_mk _).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr (hsub.image _))
      rw [hT_img, h2] at hle1
      exact not_lt_of_ge hle1 (by norm_num)
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨u, hu, v, hv, huv⟩ := hnot_sub
    have hEq : line u.1 v.1 = flatHull (Subtype.val '' TF) :=
      hLine.line_eq (subset_flatHull _ ⟨u, hu, rfl⟩) (subset_flatHull _ ⟨v, hv, rfl⟩)
        (Subtype.coe_ne_coe.mpr huv)
    have hsub : TF ⊆ line u v := fun w hw => by
      rw [line_subliner_eq_preimage, hEq]; exact subset_flatHull _ ⟨w, hw, rfl⟩
    have hle2 : rank TF ≤ 2 :=
      (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2) ▸ rank_mono hsub
    have hge2 : (2 : Cardinal.{u}) ≤ rank TF := by
      have hpair : ({u, v} : Set F) ⊆ TF := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
      have hrk2 : rank ({u, v} : Set F) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2
      exact hrk2 ▸ rank_mono hpair
    exact le_antisymm hle2 hge2

/-- **Theorem 10.9.9 (Part 1).** For a projective liner `X`, being Desarguesian is
equivalent to every flat complement (or every hyperplane complement) being Desarguesian. -/
theorem isDesarguesian_projective_tfae (hProj : IsProjective X) :
    List.TFAE [
      IsDesarguesian X,
      ∀ H : Set X, IsFlat H → IsDesarguesian ((Set.univ \ H : Set X)),
      ∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsDesarguesian ((Set.univ \ H : Set X))
    ] := by
  tfae_have 1 → 2 := fun hDes H hH => isDesarguesian_sdiff_of_isProjective hProj hDes hH
  tfae_have 2 → 3 := fun h H hH => h H hH.1
  tfae_have 3 → 1 := by
    intro hHyp
    have hProcl : IsProclus X :=
      isProclus_of_isKHypoparallel_zero
        (isKHypoparallel_zero_of_isStronglyRegular (isStronglyRegular_of_isProjective hProj))
    rw [isDesarguesian_iff_forall_threeLong_plane_of_isProclus hProcl]
    intro P hP h3P
    have hProjP : IsProjective P := hProj.subliner hP.1
    obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3P hProjP
    by_cases hμ3 : μ = 3
    · have hS : IsSteiner P := fun L hL hrk => by rw [h2μ L hL hrk, hμ3]
      exact isDesarguesian_of_isSteiner_isKRegular_three hS
        ((isRegular_iff_forall_isKRegular.mp
          (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjP))) 3)
    have ⟨hRankX, hExX⟩ := isRanked_and_hasExchange_of_isProjective hProj
    obtain ⟨L, hL, hLP, a, haP, haL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    obtain ⟨b, hbL, c, hcL, hbc⟩ := hL.exists_two_ne
    have hI0 : IsRelIndependent (∅ : Set X) ({a, b, c} : Set X) := by
      intro x hx hx_mem
      rw [Set.empty_union] at hx_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have hsub : ({x, b, c} \ {x} : Set X) ⊆ L := by
          intro u ⟨hu1, hu2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1
          rcases hu1 with rfl | rfl | rfl
          · exact absurd rfl hu2
          · exact hbL
          · exact hcL
        exact haL (flatHull_minimal (isFlat_of_isLine hL) hsub hx_mem)
      · have hsub : ({a, x, c} \ {x} : Set X) ⊆ line a c := by
          intro u ⟨hu1, hu2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1
          rcases hu1 with rfl | rfl | rfl
          · exact pair_subset_line u c (by simp)
          · exact absurd rfl hu2
          · exact pair_subset_line a u (by simp)
        have hbx : x ∈ line a c := flatHull_minimal (isFlat_line a c) hsub hx_mem
        have hEq : line x c = line a c :=
          line_eq_of_mem hbx (pair_subset_line a c (by simp)) hbc
        exact haL (hL.line_eq hbL hcL hbc ▸ hEq ▸ pair_subset_line a c (by simp))
      · have hsub : ({a, b, x} \ {x} : Set X) ⊆ line a b := by
          intro u ⟨hu1, hu2⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1
          rcases hu1 with rfl | rfl | rfl
          · exact pair_subset_line u b (by simp)
          · exact pair_subset_line a u (by simp)
          · exact absurd rfl hu2
        have hcx : x ∈ line a b := flatHull_minimal (isFlat_line a b) hsub hx_mem
        have hEq : line b x = line a b :=
          line_eq_of_mem (pair_subset_line a b (by simp)) hcx hbc
        exact haL (hL.line_eq hbL hcL hbc ▸ hEq ▸ pair_subset_line a b (by simp))
    obtain ⟨I, hsubI, hMaxI⟩ :=
      exists_maximal_relIndependent (∅ : Set X) Set.univ (Set.subset_univ _) hI0
    let H : Set X := flatHull (I \ {a})
    have haI : a ∈ I := hsubI (by simp)
    have ha_not_H : a ∉ H := by
      have := hMaxI.2.1 a haI
      rwa [Set.empty_union] at this
    have hH_hyp : IsHyperplane H Set.univ := by
      have hrel1 : relRank H Set.univ = 1 := by
        apply le_antisymm
        · have hcov : (Set.univ : Set X) ⊆ flatHull (H ∪ {a}) := by
            have h1 : (Set.univ : Set X) ⊆ flatHull (∅ ∪ I) :=
              subset_flatHull_union_of_isMaximalRelIndependent
                (hasKExchange_of_hasExchange hExX _) hMaxI
            rw [Set.empty_union] at h1
            refine h1.trans (flatHull_minimal (isFlat_flatHull _) ?_)
            intro u hu
            by_cases hua : u = a
            · exact subset_flatHull _ (Or.inr hua)
            · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hu, hua⟩))
          exact (relRank_le_mk_of_subset hcov).trans (Cardinal.mk_singleton a).le
        · by_contra hlt1; push Not at hlt1
          have h0 : relRank H Set.univ = 0 := by
            have := cardinal_le_nat_of_lt_succ (k := 0) (by simpa using hlt1)
            exact le_antisymm (by simpa using this) zero_le
          obtain ⟨C, hcov, hC0⟩ := exists_set_mk_eq_relRank H Set.univ
          rw [h0] at hC0
          have hCemp : C = ∅ := Cardinal.mk_eq_zero_iff.mp hC0 |> fun h =>
            Set.eq_empty_iff_forall_notMem.mpr fun u hu => h.elim ⟨u, hu⟩
          rw [hCemp, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hcov
          exact ha_not_H (hcov (Set.mem_univ a))
      exact isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
        (hRankX.isKRanked _) hrel1
    have hDes_XH : IsDesarguesian ((Set.univ \ H : Set X)) := hHyp H hH_hyp
    let S : Set P := (Subtype.val : P → X) ⁻¹' (Set.univ \ H)
    have hDes_S : IsDesarguesian S := by
      let S' : Set ((Set.univ \ H : Set X)) := (Subtype.val : (Set.univ \ H : Set X) → X) ⁻¹' P
      have hDes_S' : IsDesarguesian S' :=
        isDesarguesian_of_isFlat hDes_XH (isFlat_preimage_of_isFlat hP.1)
      let eSS' : LinerEquiv S S' :=
        { toEquiv :=
            { toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
              invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_L_iff := by intro _ _ _; rfl }
      exact eSS'.isDesarguesian_iff.mpr hDes_S'
    have hPC_S : IsProjectiveCompletion S := by
      have hSH : (Set.univ \ S : Set P) = (Subtype.val : P → X) ⁻¹' H := by
        ext p; simp [S]
      have hSH_flat : IsFlat (Set.univ \ S : Set P) := hSH ▸ isFlat_preimage_of_isFlat hH_hyp.1
      refine ⟨⟨h3P, ?_⟩, hProjP, fun _ => ?_⟩
      · rw [flatHull_eq_self hSH_flat, hSH]
        intro heq
        have : (⟨a, haP⟩ : P) ∈ (Subtype.val : P → X) ⁻¹' H := heq ▸ Set.mem_univ _
        exact ha_not_H this
      · rw [hSH]
        have hbH : b ∈ H := subset_flatHull _ ⟨hsubI (by simp), fun h => haL (h ▸ hbL)⟩
        exact ⟨⟨b, hLP hbL⟩, hbH⟩
    exact isDesarguesian_of_isProjectiveCompletion hPC_S hDes_S
  tfae_finish

/-- **Theorem 10.9.9 (Part 2).** For a nonempty 3-long projective liner `X`, being
Desarguesian is also equivalent to some hyperplane complement or proper flat complement
being Desarguesian. -/
theorem isDesarguesian_projective_threeLong_tfae (hProj : IsProjective X) (h3 : IsLong X 3)
    [Nonempty X] :
    List.TFAE [
      IsDesarguesian X,
      ∀ H : Set X, IsFlat H → IsDesarguesian ((Set.univ \ H : Set X)),
      ∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsDesarguesian ((Set.univ \ H : Set X)),
      ∃ H : Set X, IsHyperplane H (Set.univ : Set X) ∧ IsDesarguesian ((Set.univ \ H : Set X)),
      ∃ H : Set X, IsFlat H ∧ H ≠ Set.univ ∧ IsDesarguesian ((Set.univ \ H : Set X))
    ] := by
  tfae_have 1 ↔ 2 := (isDesarguesian_projective_tfae hProj).out 1 2
  tfae_have 2 ↔ 3 := (isDesarguesian_projective_tfae hProj).out 2 3
  tfae_have 3 → 4 := by
    intro hHyp
    have ⟨hRankX, hExX⟩ := isRanked_and_hasExchange_of_isProjective hProj
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hI0 : IsRelIndependent (∅ : Set X) ({x₀} : Set X) := by
      intro u hu hu_mem
      rw [Set.mem_singleton_iff.mp hu, Set.sdiff_self, Set.empty_union, flatHull_empty] at hu_mem
      exact Set.notMem_empty _ hu_mem
    obtain ⟨I, hsubI, hMaxI⟩ :=
      exists_maximal_relIndependent (∅ : Set X) Set.univ (Set.subset_univ _) hI0
    let H : Set X := flatHull (I \ {x₀})
    have hx₀_not_H : x₀ ∉ H := by
      have := hMaxI.2.1 x₀ (hsubI rfl)
      rwa [Set.empty_union] at this
    have hH_hyp : IsHyperplane H Set.univ := by
      have hrel1 : relRank H Set.univ = 1 := by
        apply le_antisymm
        · have hcov : (Set.univ : Set X) ⊆ flatHull (H ∪ {x₀}) := by
            have h1 : (Set.univ : Set X) ⊆ flatHull (∅ ∪ I) :=
              subset_flatHull_union_of_isMaximalRelIndependent
                (hasKExchange_of_hasExchange hExX _) hMaxI
            rw [Set.empty_union] at h1
            refine h1.trans (flatHull_minimal (isFlat_flatHull _) ?_)
            intro u hu
            by_cases hux : u = x₀
            · exact subset_flatHull _ (Or.inr hux)
            · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hu, hux⟩))
          exact (relRank_le_mk_of_subset hcov).trans (Cardinal.mk_singleton x₀).le
        · by_contra hlt1; push Not at hlt1
          have h0 : relRank H Set.univ = 0 := by
            have := cardinal_le_nat_of_lt_succ (k := 0) (by simpa using hlt1)
            exact le_antisymm (by simpa using this) zero_le
          obtain ⟨C, hcov, hC0⟩ := exists_set_mk_eq_relRank H Set.univ
          rw [h0] at hC0
          have hCemp : C = ∅ := Cardinal.mk_eq_zero_iff.mp hC0 |> fun h =>
            Set.eq_empty_iff_forall_notMem.mpr fun u hu => h.elim ⟨u, hu⟩
          rw [hCemp, Set.union_empty, flatHull_eq_self (isFlat_flatHull _)] at hcov
          exact hx₀_not_H (hcov (Set.mem_univ x₀))
      exact isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_flatHull _) (Set.subset_univ _)
        (hRankX.isKRanked _) hrel1
    exact ⟨H, hH_hyp, hHyp H hH_hyp⟩
  tfae_have 4 → 5 := by
    rintro ⟨H, hH, hDesH⟩
    exact ⟨H, hH.1, hH.2.2.1.ne, hDesH⟩
  tfae_have 5 → 1 := by
    rintro ⟨H, hH, hHne, hDesH⟩
    by_cases hHemp : H = ∅
    · let e : LinerEquiv X ((Set.univ \ H : Set X)) :=
        { toEquiv :=
            { toFun := fun x => ⟨x, trivial, by rw [hHemp]; exact Set.notMem_empty x⟩
              invFun := Subtype.val
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_L_iff := by intro _ _ _; rfl }
      exact e.isDesarguesian_iff.mpr hDesH
    · have hPC : IsProjectiveCompletion (Set.univ \ H : Set X) := by
        have hss : (Set.univ : Set X) \ (Set.univ \ H) = H := by ext x; simp
        refine ⟨⟨h3, ?_⟩, hProj, fun _ => ?_⟩
        · rw [hss, flatHull_eq_self hH]; exact hHne
        · rw [hss]; exact Set.nonempty_iff_ne_empty.mpr hHemp
      exact isDesarguesian_of_isProjectiveCompletion hPC hDesH
  tfae_finish

/-- **Corollary 10.9.10 (Part 1).** A projective liner is Desarguesian if and only if
it is everywhere Desarguesian. -/
theorem isDesarguesian_iff_isEverywhere_of_isProjective (hProj : IsProjective X) :
    IsDesarguesian X ↔ IsEverywhere IsDesarguesian X := by
  constructor
  · intro hDes; exact ⟨hProj, ((isDesarguesian_projective_tfae hProj).out 1 3).mp hDes⟩
  · intro hEv; exact ((isDesarguesian_projective_tfae hProj).out 1 3).mpr hEv.2

/-- **Corollary 10.9.10 (Part 2).** A nonempty 3-long projective liner is Desarguesian if
and only if it is somewhere Desarguesian. -/
theorem isDesarguesian_iff_isSomewhere_of_isProjective (hProj : IsProjective X) (h3 : IsLong X 3)
    [Nonempty X] :
    IsDesarguesian X ↔ IsSomewhere IsDesarguesian X := by
  constructor
  · intro hDes; exact ⟨hProj, ((isDesarguesian_projective_threeLong_tfae hProj h3).out 1 4).mp hDes⟩
  · intro hSw; exact ((isDesarguesian_projective_threeLong_tfae hProj h3).out 1 4).mpr hSw.2
end SpreadCompletionBridge

end Liner
