import Mathlib.Data.Fintype.Card
import LeanGeom.Liner.Modularity.Modular
import LeanGeom.Liner.Axioms.Balanced

/-!
# Disjoint Line/Plane Partitions in Weakly Modular Liners (Chapter 5, §5.6, Part 1)

This file formalizes the geometric partition and counting lemmas of §5.6:
- Claim 5.6.2 and Lemma 5.6.1 (covering a plane with pairwise disjoint lines).
- Corollary 5.6.3 (`|X|₃ = |X|₂ · κ` for non-projective balanced weakly modular liners of rank ≥ 4).
- Lemma 5.6.4 (existence of a disjoint plane in a rank-4 flat).
- Claim 5.6.6 and Lemma 5.6.5 (covering a rank-4 flat with pairwise disjoint planes).
- Corollary 5.6.7 (`|X|₄ = |X|₃ · κ` for non-projective balanced weakly modular liners of rank ≥ 5).
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

private lemma isFlat_inter' {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) : IsFlat (A ∩ B) :=
  fun x hx y hy _ hz => ⟨hA x hx.1 y hy.1 hz, hB x hx.2 y hy.2 hz⟩

omit [Liner X] in
private lemma mk_biUnion_eq_sum {ι : Type u} {S : Set ι} {f : ι → Set X}
    (hdisj : S.PairwiseDisjoint f) :
    #(⋃ i ∈ S, f i) = Cardinal.sum (fun i : S => #(f i.1)) := by
  classical
  have e : (⋃ i ∈ S, f i) ≃ Σ i : S, f i.1 :=
    { toFun := fun ⟨x, hx⟩ =>
        let h := Set.mem_iUnion₂.mp hx
        ⟨⟨h.choose, h.choose_spec.choose⟩, ⟨x, h.choose_spec.choose_spec⟩⟩
      invFun := fun ⟨⟨i, hi⟩, ⟨x, hx⟩⟩ => ⟨x, Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨i, hi⟩, ⟨x, hx⟩⟩ => by
        dsimp only
        have hx' : x ∈ ⋃ j ∈ S, f j := Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩
        set h := Set.mem_iUnion₂.mp hx'
        have heq : h.choose = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj h.choose_spec.choose hi hne)
            h.choose_spec.choose_spec hx
        refine Sigma.ext (Subtype.ext heq) ?_
        cases heq
        rfl }
  rw [Cardinal.mk_congr e, Cardinal.mk_sigma]

omit [Liner X] in
private lemma mk_sUnion_eq_sum {ℱ : Set (Set X)} (hdisj : ℱ.PairwiseDisjoint id) :
    #(⋃₀ ℱ) = Cardinal.sum (fun M : ℱ => #(M : Set X)) := by
  rw [Set.sUnion_eq_biUnion]
  exact mk_biUnion_eq_sum hdisj

private lemma rank_flatHull_insert_le_add_one (A : Set X) (x : X) :
    rank (flatHull (insert x A)) ≤ rank A + 1 := by
  rw [rank_flatHull]
  obtain ⟨B, hAB, hBmk⟩ := exists_set_mk_eq_rank A
  have hsub : insert x A ⊆ flatHull (insert x B) :=
    Set.insert_subset (subset_flatHull _ (Or.inl rfl))
      (hAB.trans (flatHull_mono (Set.subset_insert _ _)))
  calc rank (insert x A) ≤ #(insert x B : Set X) := rank_le_mk_of_subset_flatHull hsub
    _ ≤ #B + 1 := Cardinal.mk_insert_le
    _ = rank A + 1 := by rw [hBmk]

private lemma rank_flatHull_insert_eq_add_one (hR : IsRanked X) {A : Set X} (hA : IsFlat A)
    (hfin : rank A < ℵ₀) {x : X} (hx : x ∉ A) :
    rank (flatHull (insert x A)) = rank A + 1 := by
  have hle : rank (flatHull (insert x A)) ≤ rank A + 1 := rank_flatHull_insert_le_add_one A x
  have hge : rank A ≤ rank (flatHull (insert x A)) :=
    rank_mono ((Set.subset_insert x A).trans (subset_flatHull _))
  have hne : rank A ≠ rank (flatHull (insert x A)) := by
    intro heq
    have hEq := hR A (flatHull (insert x A)) hA (isFlat_flatHull _)
      ((Set.subset_insert x A).trans (subset_flatHull _)) heq hfin
    exact hx (hEq ▸ subset_flatHull _ (Or.inl rfl))
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
  rw [hn] at hle hge hne ⊢
  rw [← Nat.cast_succ] at hle ⊢
  exact cardinal_eq_succ_of_lt_of_le (lt_of_le_of_ne hge hne) hle

/-! ### Lemma 5.6.1 & Corollary 5.6.3 -/

/-- **Claim 5.6.2**: In a ranked liner `X`, if `P` is a plane, `o ∉ P`, and `Λ ⊆ P` is a line,
then `flatHull (insert o Λ) ∩ P = Λ`. -/
lemma flatHull_insert_inter_plane_eq_line (hR : IsRanked X) {P Λ : Set X}
    (hP : IsPlane P) (hΛ : IsLine Λ) (hΛP : Λ ⊆ P) {o : X} (ho : o ∉ P) :
    flatHull (insert o Λ) ∩ P = Λ := by
  have hΛ_rk : rank Λ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ).2
  have hQ : IsPlane (flatHull (insert o Λ)) := isPlane_flatHull_insert hΛ (fun h => ho (hΛP h))
  have hsub : Λ ⊆ flatHull (insert o Λ) ∩ P :=
    fun x hx => ⟨subset_flatHull _ (Or.inr hx), hΛP hx⟩
  by_contra hne
  have hge : 2 ≤ rank (flatHull (insert o Λ) ∩ P) := hΛ_rk ▸ rank_mono hsub
  have hlt : 2 < rank (flatHull (insert o Λ) ∩ P) := by
    refine lt_of_le_of_ne hge (fun heq => hne ?_)
    exact (hR Λ (flatHull (insert o Λ) ∩ P) (isFlat_of_isLine hΛ)
      (isFlat_inter' hQ.1 hP.1) hsub (hΛ_rk.trans heq)
      (by rw [hΛ_rk]; exact Cardinal.lt_aleph0.mpr ⟨2, by norm_cast⟩)).symm
  have hle : rank (flatHull (insert o Λ) ∩ P) ≤ 3 :=
    hQ.2 ▸ rank_mono Set.inter_subset_left
  have hrk3 : rank (flatHull (insert o Λ) ∩ P) = 3 := cardinal_eq_succ_of_lt_of_le hlt hle
  have hEq := hR (flatHull (insert o Λ) ∩ P) (flatHull (insert o Λ))
    (isFlat_inter' hQ.1 hP.1) hQ.1 Set.inter_subset_left (hrk3.trans hQ.2.symm)
    (by rw [hrk3]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
  exact ho (hEq ▸ subset_flatHull _ (Or.inl rfl)).2

/-- **Lemma 5.6.1**: Let `X` be a weakly modular liner of rank `≥ 4`. If a plane `P ⊆ X` contains
two disjoint lines, then `P` is the union of a family of pairwise disjoint lines. -/
theorem exists_disjoint_lines_covering_plane (hWM : IsWeaklyModular X)
    (hrk4 : 4 ≤ rank (Set.univ : Set X)) {P L L' : Set X}
    (hP : IsPlane P) (hL : IsLine L) (hL' : IsLine L') (hLP : L ⊆ P) (hL'P : L' ⊆ P)
    (hdisj : Disjoint L L') :
    ∃ ℱ : Set (Set X), (∀ M ∈ ℱ, IsLine M) ∧ ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = P := by
  have hR : IsRanked X :=
    (((weaklyModular_char_tfae (X := X)).out 1 3 :
      IsWeaklyModular X ↔ IsRanked X ∧ IsWeaklyRegular X).mp hWM).1
  have ho_ex : ∃ o : X, o ∉ P := by
    by_contra hall
    push Not at hall
    have hPu : P = Set.univ := Set.eq_univ_of_forall hall
    rw [← hPu, hP.2] at hrk4
    norm_cast at hrk4
  obtain ⟨o, hoP⟩ := ho_ex
  let Q : Set X := flatHull (insert o L)
  let Q' : Set X := flatHull (insert o L')
  have hQ : IsPlane Q := isPlane_flatHull_insert hL (fun h => hoP (hLP h))
  have hQ' : IsPlane Q' := isPlane_flatHull_insert hL' (fun h => hoP (hL'P h))
  have hQP : Q ∩ P = L := flatHull_insert_inter_plane_eq_line hR hP hL hLP hoP
  have hQ'P : Q' ∩ P = L' := flatHull_insert_inter_plane_eq_line hR hP hL' hL'P hoP
  let Λ : Set X := Q ∩ Q'
  have hΛ_flat : IsFlat Λ := isFlat_inter' hQ.1 hQ'.1
  have hoΛ : o ∈ Λ := ⟨subset_flatHull _ (Or.inl rfl), subset_flatHull _ (Or.inl rfl)⟩
  have hQQ'_le : rank (Q ∪ Q') ≤ 4 := by
    have hsub : Q ∪ Q' ⊆ flatHull (insert o P) :=
      Set.union_subset (flatHull_mono (Set.insert_subset_insert hLP))
        (flatHull_mono (Set.insert_subset_insert hL'P))
    calc rank (Q ∪ Q') ≤ rank (flatHull (insert o P)) := rank_mono hsub
      _ ≤ rank P + 1 := rank_flatHull_insert_le_add_one P o
      _ = 4 := by rw [hP.2]; norm_num
  have hΛ_le : rank Λ ≤ 3 := hQ.2 ▸ rank_mono Set.inter_subset_left
  have hΛ_ge : 2 ≤ rank Λ := by
    have hMod := hWM Q Q' hQ.1 hQ'.1 ⟨o, hoΛ⟩
    unfold IsModularPair at hMod
    obtain ⟨nU, hnU⟩ := Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt hQQ'_le (Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩))
    obtain ⟨nΛ, hnΛ⟩ := Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt hΛ_le (Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩))
    rw [hnU, hnΛ, hQ.2, hQ'.2] at hMod
    rw [hnU] at hQQ'_le
    rw [hnΛ]
    norm_cast at hMod hQQ'_le ⊢
    omega
  have hΛ_rk : rank Λ = 2 := by
    apply le_antisymm _ hΛ_ge
    by_contra hgt
    have h3 : rank Λ = 3 := cardinal_eq_succ_of_lt_of_le (lt_of_not_ge hgt) hΛ_le
    have hΛQ := hR Λ Q hΛ_flat hQ.1 Set.inter_subset_left (h3.trans hQ.2.symm)
      (by rw [h3]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
    have hΛQ' := hR Λ Q' hΛ_flat hQ'.1 Set.inter_subset_right (h3.trans hQ'.2.symm)
      (by rw [h3]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
    have hLL' : L = L' := by rw [← hQP, ← hQ'P, ← hΛQ, hΛQ']
    obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
    exact Set.disjoint_left.mp hdisj haL (hLL' ▸ haL)
  have hΛ_line : IsLine Λ := (isLine_iff_isFlat_and_rank_eq_two Λ).mpr ⟨hΛ_flat, hΛ_rk⟩
  have hΛP_disj : Λ ∩ P = ∅ := by
    calc Λ ∩ P = (Q ∩ P) ∩ (Q' ∩ P) := by ext x; simp [Λ, and_left_comm, and_assoc]
      _ = L ∩ L' := by rw [hQP, hQ'P]
      _ = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  let Lp : X → Set X := fun p => flatHull (insert p Λ) ∩ P
  have hLp_line : ∀ p ∈ P, IsLine (Lp p) := by
    intro p hpP
    have hpΛ : p ∉ Λ := fun hp => not_mem_of_inter_eq_empty hΛP_disj hp hpP
    have hQp : IsPlane (flatHull (insert p Λ)) := isPlane_flatHull_insert hΛ_line hpΛ
    have hU_le : rank (flatHull (insert p Λ) ∪ P) ≤ 4 := by
      have hsub : flatHull (insert p Λ) ∪ P ⊆ flatHull (insert o P) := by
        refine Set.union_subset (flatHull_minimal (isFlat_flatHull _) ?_)
          ((Set.subset_insert o P).trans (subset_flatHull _))
        refine Set.insert_subset (subset_flatHull _ (Or.inr hpP)) ?_
        exact Set.inter_subset_left.trans (flatHull_mono (Set.insert_subset_insert hLP))
      calc rank (flatHull (insert p Λ) ∪ P) ≤ rank (flatHull (insert o P)) := rank_mono hsub
        _ ≤ rank P + 1 := rank_flatHull_insert_le_add_one P o
        _ = 4 := by rw [hP.2]; norm_num
    have hU_gt : 3 < rank (flatHull (insert p Λ) ∪ P) := by
      refine lt_of_le_of_ne (hP.2 ▸ rank_mono Set.subset_union_right) (fun heq => ?_)
      have hEq := hR P (flatHull (flatHull (insert p Λ) ∪ P)) hP.1 (isFlat_flatHull _)
        (Set.subset_union_right.trans (subset_flatHull _))
        (by rw [hP.2, rank_flatHull, ← heq])
        (by rw [hP.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
      exact hoP (hEq ▸ subset_flatHull _ (Or.inl (subset_flatHull _ (Or.inr hoΛ))))
    have hU_eq : rank (flatHull (insert p Λ) ∪ P) = 4 :=
      cardinal_eq_succ_of_lt_of_le hU_gt hU_le
    have hMod := hWM (flatHull (insert p Λ)) P hQp.1 hP.1
      ⟨p, subset_flatHull _ (Or.inl rfl), hpP⟩
    unfold IsModularPair at hMod
    have hLp_le : rank (Lp p) ≤ 3 := hP.2 ▸ rank_mono Set.inter_subset_right
    obtain ⟨nL, hnL⟩ := Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt hLp_le (Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩))
    rw [hU_eq, hnL, hQp.2, hP.2] at hMod
    norm_cast at hMod
    have hrk2 : rank (Lp p) = 2 := by rw [hnL]; norm_cast; omega
    exact (isLine_iff_isFlat_and_rank_eq_two (Lp p)).mpr ⟨isFlat_inter' hQp.1 hP.1, hrk2⟩
  have hLp_eq : ∀ p ∈ P, ∀ x ∈ Lp p, Lp x = Lp p := by
    intro p hpP x hx
    have hxP : x ∈ P := hx.2
    have hsub : Lp x ⊆ Lp p := by
      refine Set.inter_subset_inter_left P (flatHull_minimal (isFlat_flatHull _) ?_)
      exact Set.insert_subset hx.1 (Set.subset_insert p Λ |>.trans (subset_flatHull _))
    have hLx := hLp_line x hxP
    have hLp' := hLp_line p hpP
    have hrk_x : rank (Lp x) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLx).2
    have hrk_p : rank (Lp p) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLp').2
    exact hR (Lp x) (Lp p) (isFlat_of_isLine hLx) (isFlat_of_isLine hLp') hsub
      (hrk_x.trans hrk_p.symm) (by rw [hrk_x]; exact Cardinal.lt_aleph0.mpr ⟨2, by norm_cast⟩)
  refine ⟨Lp '' P, ?_, ?_, ?_⟩
  · rintro M ⟨p, hpP, rfl⟩
    exact hLp_line p hpP
  · rintro M₁ ⟨p, hpP, rfl⟩ M₂ ⟨q, hqP, rfl⟩ hne
    rw [Function.onFun, id_eq, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((hLp_eq p hpP x hx₁).symm.trans (hLp_eq q hqP x hx₂))
  · ext x
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, _, hx⟩; exact hx.2
    · intro hxP; exact ⟨x, hxP, subset_flatHull _ (Or.inl rfl), hxP⟩

/-- **Corollary 5.6.3**: Let `X` be a balanced weakly modular liner of rank `≥ 4`. If `X` is not
projective, then `|X|₃ = |X|₂ · κ` for some cardinal `κ ≥ |X|₂`. -/
theorem mk_plane_eq_mul_of_not_isProjective (hWM : IsWeaklyModular X)
    (hrk4 : 4 ≤ rank (Set.univ : Set X)) (hNotProj : ¬ IsProjective X)
    {μ ν : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (h3 : IsKBalancedWith X 3 ν) :
    ∃ κ : Cardinal.{u}, μ ≤ κ ∧ ν = μ * κ := by
  have h3rk : 3 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk4
  obtain ⟨P₀, hP₀⟩ := exists_plane_of_three_le_rank_univ h3rk
  obtain ⟨L₀, hL₀, hL₀P₀, _⟩ := exists_line_and_point_not_mem_of_isPlane hP₀
  have hμ_ge2 : 2 ≤ μ := two_le_of_isKBalancedWith_two_of_isLine h2 hL₀
  have hμ_le_ν : μ ≤ ν := by
    rw [← h2.mk_line hL₀, ← h3 P₀ hP₀.1 hP₀.2]
    exact Cardinal.mk_le_mk_of_subset hL₀P₀
  by_cases hInf : ℵ₀ ≤ ν
  · refine ⟨ν, hμ_le_ν, ?_⟩
    exact (Cardinal.mul_eq_right hInf hμ_le_ν (ne_of_gt (lt_of_lt_of_le (by norm_num) hμ_ge2))).symm
  · have hNotPar0 : ¬ IsKParallel X 0 := fun h => hNotProj (isKParallel_zero_iff_isProjective.mp h)
    unfold IsKParallel at hNotPar0
    push Not at hNotPar0
    obtain ⟨P, L, hP, hL, hLP, x, hxPL, hne0⟩ := hNotPar0
    have hpar_ne : (parallelLines P L x).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hne0 (by simp [hempty])
    obtain ⟨L', hL'par⟩ := hpar_ne
    have hL'_line : IsLine L' := hL'par.1
    have hL'P : L' ⊆ P := hL'par.2.2.trans Set.sdiff_subset
    have hdisj : Disjoint L L' :=
      Set.disjoint_left.mpr fun _ hzL hzL' => (hL'par.2.2 hzL').2 hzL
    obtain ⟨ℱ, hℱ_line, hℱ_disj, hℱ_union⟩ :=
      exists_disjoint_lines_covering_plane hWM hrk4 hP hL hL'_line hLP hL'P hdisj
    have hP_card : #P = μ * #ℱ := by
      rw [← hℱ_union, mk_sUnion_eq_sum hℱ_disj]
      have hconst : ∀ M : ℱ, #(M : Set X) = μ := fun M => h2.mk_line (hℱ_line M.1 M.2)
      simp only [hconst, Cardinal.sum_const, Cardinal.lift_id]
      exact mul_comm #ℱ μ
    refine ⟨#ℱ, ?_, by rw [← h3 P hP.1 hP.2, hP_card]⟩
    have hℱ_ne : ℱ.Nonempty := by
      obtain ⟨a, haL, _, _, _⟩ := hL.exists_two_ne
      have haP : a ∈ ⋃₀ ℱ := hℱ_union.symm ▸ hLP haL
      obtain ⟨M, hMℱ, _⟩ := Set.mem_sUnion.mp haP
      exact ⟨M, hMℱ⟩
    obtain ⟨M₀, hM₀ℱ⟩ := hℱ_ne
    have hM₀P : M₀ ⊆ P := fun z hz => hℱ_union ▸ Set.mem_sUnion.mpr ⟨M₀, hM₀ℱ, hz⟩
    have hM₀_ss : M₀ ≠ P := by
      intro heq
      have h23 : (2 : Cardinal.{u}) = 3 := by
        rw [← ((isLine_iff_isFlat_and_rank_eq_two M₀).mp (hℱ_line M₀ hM₀ℱ)).2, heq, hP.2]
      norm_cast at h23
    obtain ⟨a, haM₀, _, _, _⟩ := (hℱ_line M₀ hM₀ℱ).exists_two_ne
    obtain ⟨b, hbP, hbM₀⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hM₀P hM₀_ss)
    have hab : a ≠ b := fun h => hbM₀ (h ▸ haM₀)
    have hline_sub : line a b ⊆ P := hP.1 a (hM₀P haM₀) b hbP
    have hmem_ex : ∀ z : line a b, ∃ M : ℱ, (z : X) ∈ (M : Set X) := fun z => by
      have hz : (z : X) ∈ ⋃₀ ℱ := hℱ_union.symm ▸ hline_sub z.2
      obtain ⟨M, hMℱ, hzM⟩ := Set.mem_sUnion.mp hz
      exact ⟨⟨M, hMℱ⟩, hzM⟩
    choose f hf using hmem_ex
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ hfeq
      by_contra hne
      have hM_line : IsLine (f z₁ : Set X) := hℱ_line _ (f z₁).2
      have hline_eq : line a b = (f z₁ : Set X) := by
        have h1 : (z₁ : X) ∈ (f z₁ : Set X) := hf z₁
        have h2' : (z₂ : X) ∈ (f z₁ : Set X) := hfeq ▸ hf z₂
        rw [← line_eq_of_mem z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)]
        exact hM_line.line_eq h1 h2' (Subtype.coe_ne_coe.mpr hne)
      have ha_in : a ∈ (f z₁ : Set X) := hline_eq ▸ pair_subset_line a b (Or.inl rfl)
      have hb_in : b ∈ (f z₁ : Set X) := hline_eq ▸ pair_subset_line a b (Or.inr rfl)
      have hfeq_M₀ : (f z₁ : Set X) = M₀ := by
        by_contra hneM
        exact Set.disjoint_left.mp (hℱ_disj (f z₁).2 hM₀ℱ hneM) ha_in haM₀
      exact hbM₀ (hfeq_M₀ ▸ hb_in)
    calc μ = #(line a b) := (h2.mk_line_pair hab).symm
      _ ≤ #ℱ := Cardinal.mk_le_of_injective hf_inj

/-! ### Lemma 5.6.4 (Counting in rank-4 flats) -/

/-- Exact cardinality of a rank-4 flat in a weakly regular ranked liner with finite line size `m₂`
and `p`-parallelism (`l = m₂ + p - 1`). -/
lemma mk_rank_four_eq_of_isWeaklyRegular (hR : IsRanked X) (hW : IsWeaklyRegular X)
    {m₂ m₃ p : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃)
    (hm₃_eq : m₃ = 1 + (m₂ - 1) * (m₂ + p))
    {Y : Set X} (hY_flat : IsFlat Y) (hY_rk : rank Y = 4) :
    #Y = ((1 + (m₂ - 1) * (1 + (m₂ + p - 1) + (m₂ + p - 1) ^ 2) : ℕ) : Cardinal.{u}) := by
  classical
  have hY3 : 3 ≤ rank Y := by rw [hY_rk]; norm_num
  obtain ⟨L₀, hL₀, hL₀Y, x₀, hx₀Y, hx₀L₀⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank hY_flat hY3
  have hm₂_ge2 : 2 ≤ m₂ := by
    have h := two_le_of_isKBalancedWith_two_of_isLine h2 hL₀
    exact_mod_cast h
  let P : Set X := flatHull (insert x₀ L₀)
  have hP : IsPlane P := isPlane_flatHull_insert hL₀ hx₀L₀
  have hPY : P ⊆ Y := flatHull_minimal hY_flat (Set.insert_subset hx₀Y hL₀Y)
  have hPY_ne : P ≠ Y := by
    intro heq
    have h34 : (3 : Cardinal.{u}) = 4 := by rw [← hP.2, heq, hY_rk]
    norm_cast at h34
  obtain ⟨y, hyY, hyP⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hPY hPY_ne)
  obtain ⟨o, hoL₀, _, _, _⟩ := hL₀.exists_two_ne
  have hoP : o ∈ P := subset_flatHull _ (Or.inr hoL₀)
  have hoy : o ≠ y := fun h => hyP (h ▸ hoP)
  have hY_eq : flatHull (insert y P) = Y := by
    have hsub : flatHull (insert y P) ⊆ Y := flatHull_minimal hY_flat (Set.insert_subset hyY hPY)
    have hrk : rank (flatHull (insert y P)) = 4 := by
      rw [rank_flatHull_insert_eq_add_one hR hP.1
        (by rw [hP.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩) hyP, hP.2]
      norm_num
    exact hR _ Y (isFlat_flatHull _) hY_flat hsub (hrk.trans hY_rk.symm)
      (by rw [hrk]; exact Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩)
  let ℒ := linesInThrough P o
  have hℒ_card : #ℒ = ((m₂ + p : ℕ) : Cardinal.{u}) := by
    have hpart := mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hoP
    rw [h3 P hP.1 hP.2, cardSubOne_nat] at hpart
    have h1 : ((m₃ : ℕ) : Cardinal.{u}) =
        1 + ((m₂ - 1 : ℕ) : Cardinal.{u}) * ((m₂ + p : ℕ) : Cardinal.{u}) := by
      exact_mod_cast hm₃_eq
    rw [h1] at hpart
    have hne0 : ((m₂ - 1 : ℕ) : Cardinal.{u}) ≠ 0 := by
      have : 0 < m₂ - 1 := by omega
      exact_mod_cast this.ne'
    exact (cardinal_one_add_mul_left_cancel hne0
      (hpart.trans (congrArg (1 + ·) (mul_comm _ _)))
      (Or.inl (Cardinal.lt_aleph0.mpr ⟨m₂ - 1, by norm_cast⟩))).symm
  let Q : Set X → Set X := fun L => flatHull (insert y L) \ line o y
  have hQ_card : ∀ L ∈ ℒ, #(Q L) = ((m₃ - m₂ : ℕ) : Cardinal.{u}) := by
    intro L hL
    have hQL : IsPlane (flatHull (insert y L)) :=
      isPlane_flatHull_insert hL.1 (fun hy => hyP (hL.2.2 hy))
    have hoy_sub : line o y ⊆ flatHull (insert y L) :=
      hQL.1 o (subset_flatHull _ (Or.inr hL.2.1)) y (subset_flatHull _ (Or.inl rfl))
    have hadd := Cardinal.mk_sum_compl (s := {z : flatHull (insert y L) | (z : X) ∈ line o y})
    have hdiff : #(Q L) + #(line o y) = #(flatHull (insert y L)) := by
      have hdisj : Disjoint (Q L) (line o y) := Set.disjoint_sdiff_left
      have hunion : Q L ∪ line o y = flatHull (insert y L) := Set.sdiff_union_of_subset hoy_sub
      rw [← Cardinal.mk_union_of_disjoint hdisj, hunion]
    rw [h2.mk_line_pair hoy, h3 _ hQL.1 hQL.2] at hdiff
    have hfin : #(Q L) < ℵ₀ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset Set.sdiff_subset)
        (by rw [h3 _ hQL.1 hQL.2]; exact Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩)
    obtain ⟨q, hq⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hq] at hdiff ⊢
    norm_cast at hdiff ⊢
    omega
  have hQ_disj : ℒ.PairwiseDisjoint Q := by
    intro L₁ hL₁ L₂ hL₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hQ₁ : IsPlane (flatHull (insert y L₁)) :=
      isPlane_flatHull_insert hL₁.1 (fun hy => hyP (hL₁.2.2 hy))
    have hQ₂ : IsPlane (flatHull (insert y L₂)) :=
      isPlane_flatHull_insert hL₂.1 (fun hy => hyP (hL₂.2.2 hy))
    have hP_oz : IsPlane (flatHull (insert z (line o y))) :=
      isPlane_flatHull_insert ⟨o, y, hoy, rfl⟩ hz₁.2
    have hsub₁ : flatHull (insert z (line o y)) ⊆ flatHull (insert y L₁) :=
      flatHull_minimal hQ₁.1 (Set.insert_subset hz₁.1
        (hQ₁.1 o (subset_flatHull _ (Or.inr hL₁.2.1)) y (subset_flatHull _ (Or.inl rfl))))
    have hsub₂ : flatHull (insert z (line o y)) ⊆ flatHull (insert y L₂) :=
      flatHull_minimal hQ₂.1 (Set.insert_subset hz₂.1
        (hQ₂.1 o (subset_flatHull _ (Or.inr hL₂.2.1)) y (subset_flatHull _ (Or.inl rfl))))
    have hEq₁ := hR _ _ hP_oz.1 hQ₁.1 hsub₁ (hP_oz.2.trans hQ₁.2.symm)
      (by rw [hP_oz.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
    have hEq₂ := hR _ _ hP_oz.1 hQ₂.1 hsub₂ (hP_oz.2.trans hQ₂.2.symm)
      (by rw [hP_oz.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
    have hL₁_eq : flatHull (insert y L₁) ∩ P = L₁ :=
      flatHull_insert_inter_plane_eq_line hR hP hL₁.1 hL₁.2.2 hyP
    have hL₂_eq : flatHull (insert y L₂) ∩ P = L₂ :=
      flatHull_insert_inter_plane_eq_line hR hP hL₂.1 hL₂.2.2 hyP
    exact hne (by rw [← hL₁_eq, ← hL₂_eq, ← hEq₁, hEq₂])
  have hQ_union : (⋃ L ∈ ℒ, Q L) = Y \ line o y := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_sdiff, Q]
    constructor
    · rintro ⟨L, hL, hzL, hzoy⟩
      exact ⟨flatHull_minimal hY_flat (Set.insert_subset hyY (hL.2.2.trans hPY)) hzL, hzoy⟩
    · rintro ⟨hzY, hzoy⟩
      rw [← hY_eq, hW P hP.1 o hoP y hyP] at hzY
      obtain ⟨x, hxP, hzx⟩ := Set.mem_iUnion₂.mp hzY
      have hxo : x ≠ o := by
        intro h
        subst h
        apply hzoy
        rw [← flatHull_pair]
        exact flatHull_mono (by intro w hw; rcases hw with rfl | rfl | rfl <;> simp) hzx
      refine ⟨line o x, ⟨⟨o, x, hxo.symm, rfl⟩, pair_subset_line o x (Or.inl rfl),
        hP.1 o hoP x hxP⟩, ?_, hzoy⟩
      refine flatHull_mono ?_ hzx
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact Or.inr (pair_subset_line w x (Or.inl rfl))
      · exact Or.inl rfl
      · exact Or.inr (pair_subset_line o w (Or.inr rfl))
  have hoy_sub_Y : line o y ⊆ Y := hY_flat o (hPY hoP) y hyY
  have hY_mk : #Y = #(Y \ line o y : Set X) + #(line o y) := by
    rw [← Cardinal.mk_union_of_disjoint Set.disjoint_sdiff_left,
      Set.sdiff_union_of_subset hoy_sub_Y]
  have hdiff_mk : #(Y \ line o y : Set X) = ((m₂ + p : ℕ) : Cardinal.{u}) * ((m₃ - m₂ : ℕ) :
    Cardinal.{u}) := by
    rw [← hQ_union, mk_biUnion_eq_sum hQ_disj]
    have hconst : ∀ L : ℒ, #(Q L.1) = ((m₃ - m₂ : ℕ) : Cardinal.{u}) := fun L => hQ_card L.1 L.2
    simp only [hconst, Cardinal.sum_const, Cardinal.lift_id, hℒ_card]
  rw [hY_mk, hdiff_mk, h2.mk_line_pair hoy]
  norm_cast
  have hm₂_le_m₃ : m₂ ≤ m₃ := by
    rw [hm₃_eq]
    have hsub : m₂ - 1 + 1 = m₂ := by omega
    nlinarith
  have hm₃_z : (m₃ : ℤ) = 1 + ((m₂ : ℤ) - 1) * ((m₂ : ℤ) + (p : ℤ)) := by
    zify [show 1 ≤ m₂ by omega] at hm₃_eq
    exact hm₃_eq
  zify [show 1 ≤ m₂ by omega, show 1 ≤ m₂ + p by omega, hm₂_le_m₃]
  rw [hm₃_z]
  ring

/-- **Lemma 5.6.4**: Let `X` be a weakly modular liner with finite line size `m₂` and plane size
`m₃`. If `X` is not projective, then for every rank-4 flat `Y ⊆ X`, every plane `P ⊆ Y`, and
every `y ∈ Y \ P`, there exists a plane `Q ⊆ Y` with `y ∈ Q` and `Disjoint Q P`. -/
theorem exists_disjoint_plane_in_rank_four (hWM : IsWeaklyModular X) (hNotProj : ¬ IsProjective X)
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃)
    {Y P : Set X} (hY_flat : IsFlat Y) (hY_rk : rank Y = 4)
    (hP : IsPlane P) (hPY : P ⊆ Y) {y : X} (hyY : y ∈ Y) (hyP : y ∉ P) :
    ∃ Q : Set X, IsPlane Q ∧ Q ⊆ Y ∧ y ∈ Q ∧ Disjoint Q P := by
  classical
  have ⟨hR, hW⟩ : IsRanked X ∧ IsWeaklyRegular X :=
    ((weaklyModular_char_tfae (X := X)).out 1 3).mp hWM
  have h3rk : 3 ≤ rank (Set.univ : Set X) :=
    le_trans (by rw [hY_rk]; norm_num) (rank_mono (Set.subset_univ Y))
  obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
  have hm₂_ge2 : 2 ≤ m₂ := by
    exact_mod_cast two_le_of_isKBalancedWith_two_of_isLine h2 hL
  have hm₂_lt_m₃ : (m₂ : Cardinal.{u}) < (m₃ : Cardinal.{u}) := by
    have hle : (m₂ : Cardinal.{u}) + 1 ≤ (m₃ : Cardinal.{u}) := by
      rw [← h2.mk_line hL, ← Cardinal.mk_insert hxL, ← h3 P hP.1 hP.2]
      exact Cardinal.mk_le_mk_of_subset (Set.insert_subset hxP hLP)
    have hnat : m₂ + 1 ≤ m₃ := by exact_mod_cast hle
    exact_mod_cast Nat.lt_of_succ_le hnat
  obtain ⟨_, hpar_imp, _⟩ := balanced2_balanced3_structure h3rk h2 h3
  obtain ⟨p_card, ⟨hPar, hm₃_card⟩, _⟩ := hpar_imp hm₂_lt_m₃
  have hp_fin : p_card < ℵ₀ := by
    by_contra hInf
    rw [not_lt] at hInf
    have hm₃_inf : ℵ₀ ≤ ((m₃ : ℕ) : Cardinal.{u}) := by
      rw [hm₃_card, cardSubOne_nat]
      have hle : p_card ≤ (p_card + ((m₂ : ℕ) : Cardinal.{u})) * ((m₂ - 1 : ℕ) : Cardinal.{u}) := by
        calc p_card = p_card * 1 := (mul_one _).symm
          _ ≤ (p_card + ((m₂ : ℕ) : Cardinal.{u})) * ((m₂ - 1 : ℕ) : Cardinal.{u}) := by
              refine mul_le_mul' le_self_add ?_
              have : 1 ≤ m₂ - 1 := by omega
              exact_mod_cast this
      exact hInf.trans (hle.trans le_add_self)
    exact not_lt_of_ge hm₃_inf (Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩)
  obtain ⟨p, rfl⟩ := Cardinal.lt_aleph0.mp hp_fin
  have hm₃_eq : m₃ = 1 + (m₂ - 1) * (m₂ + p) := by
    rw [cardSubOne_nat] at hm₃_card
    have h : m₃ = 1 + (p + m₂) * (m₂ - 1) := by exact_mod_cast hm₃_card
    rw [h]; ring
  have hm₄_card := mk_rank_four_eq_of_isWeaklyRegular hR hW h2 h3 hm₃_eq hY_flat hY_rk
  set l : ℕ := m₂ + p - 1
  set m₄ : ℕ := 1 + (m₂ - 1) * (1 + l + l ^ 2)
  have hY_fin : Y.Finite := Cardinal.lt_aleph0_iff_set_finite.mp
    (by rw [hm₄_card]; exact Cardinal.lt_aleph0.mpr ⟨m₄, by norm_cast⟩)
  have hP_fin : P.Finite := hY_fin.subset hPY
  let : Fintype Y := hY_fin.fintype
  let : Fintype P := hP_fin.fintype
  have hY_fcard : Fintype.card Y = m₄ := by
    have h := Cardinal.mk_fintype Y
    rw [hm₄_card] at h
    exact_mod_cast h.symm
  have hP_fcard : Fintype.card P = m₃ := by
    have h := Cardinal.mk_fintype P
    rw [h3 P hP.1 hP.2] at h
    exact_mod_cast h.symm
  by_contra hAllInter
  push Not at hAllInter
  let 𝒫y : Set (Set X) := {Q | IsPlane Q ∧ Q ⊆ Y ∧ y ∈ Q}
  let ℒP : Set (Set X) := {L | IsLine L ∧ L ⊆ P}
  have hbij : #𝒫y = #ℒP := by
    refine mk_eq_of_rel_bijection (fun Q L => Q = flatHull (insert y L)) ?_ ?_
    · intro Q hQ
      have hne : (Q ∩ P).Nonempty := Set.not_disjoint_iff.mp (hAllInter Q hQ.1 hQ.2.1 hQ.2.2)
      have hU_le : rank (Q ∪ P) ≤ 4 := hY_rk ▸ rank_mono (Set.union_subset hQ.2.1 hPY)
      have hU_gt : 3 < rank (Q ∪ P) := by
        refine lt_of_le_of_ne (hP.2 ▸ rank_mono Set.subset_union_right) (fun heq => ?_)
        have hEq := hR P (flatHull (Q ∪ P)) hP.1 (isFlat_flatHull _)
          (Set.subset_union_right.trans (subset_flatHull _))
          (by rw [hP.2, rank_flatHull, ← heq])
          (by rw [hP.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
        exact hyP (hEq ▸ subset_flatHull _ (Or.inl hQ.2.2))
      have hU_eq : rank (Q ∪ P) = 4 := cardinal_eq_succ_of_lt_of_le hU_gt hU_le
      have hMod := hWM Q P hQ.1.1 hP.1 hne
      unfold IsModularPair at hMod
      have hI_le : rank (Q ∩ P) ≤ 3 := hP.2 ▸ rank_mono Set.inter_subset_right
      obtain ⟨nI, hnI⟩ := Cardinal.lt_aleph0.mp
        (lt_of_le_of_lt hI_le (Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩))
      rw [hU_eq, hnI, hQ.1.2, hP.2] at hMod
      norm_cast at hMod
      have hI_line : IsLine (Q ∩ P) := (isLine_iff_isFlat_and_rank_eq_two _).mpr
        ⟨isFlat_inter' hQ.1.1 hP.1, by rw [hnI]; norm_cast; omega⟩
      have hQ_eq : Q = flatHull (insert y (Q ∩ P)) := by
        have hP' : IsPlane (flatHull (insert y (Q ∩ P))) :=
          isPlane_flatHull_insert hI_line (fun hy => hyP hy.2)
        have hsub : flatHull (insert y (Q ∩ P)) ⊆ Q :=
          flatHull_minimal hQ.1.1 (Set.insert_subset hQ.2.2 Set.inter_subset_left)
        exact (hR _ Q hP'.1 hQ.1.1 hsub (hP'.2.trans hQ.1.2.symm)
          (by rw [hP'.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)).symm
      refine ⟨Q ∩ P, ⟨⟨hI_line, Set.inter_subset_right⟩, hQ_eq⟩, fun L ⟨hL, hQL⟩ => ?_⟩
      rw [hQL]
      exact (flatHull_insert_inter_plane_eq_line hR hP hL.1 hL.2 hyP).symm
    · intro L hL
      have hQL : IsPlane (flatHull (insert y L)) :=
        isPlane_flatHull_insert hL.1 (fun hy => hyP (hL.2 hy))
      refine ⟨flatHull (insert y L), ⟨⟨hQL, flatHull_minimal hY_flat
        (Set.insert_subset hyY (hL.2.trans hPY)), subset_flatHull _ (Or.inl rfl)⟩, rfl⟩,
        fun _ ⟨_, h⟩ => h⟩
  -- Count ordered pairs `(x, z)` in `Y` generating a plane in `𝒫y`:
  let S_Y : Set (X × X) := {xz | xz.1 ∈ Y ∧ xz.1 ≠ y ∧ xz.2 ∈ Y ∧ xz.2 ∉ line y xz.1}
  have hSY_card : #S_Y = (((m₄ - 1) * (m₄ - m₂) : ℕ) : Cardinal.{u}) := by
    have hfib : ∀ x : ({x ∈ Y | x ≠ y} : Set X),
        #({z : X | z ∈ Y ∧ z ∉ line y x.1} : Set X) = ((m₄ - m₂ : ℕ) : Cardinal.{u}) := by
      intro x
      have hsub : line y x.1 ⊆ Y := hY_flat y hyY x.1 x.2.1
      have hdisj : Disjoint {z : X | z ∈ Y ∧ z ∉ line y x.1} (line y x.1) := by
        rw [Set.disjoint_left]; intro z hz hzl; exact hz.2 hzl
      have hunion : {z : X | z ∈ Y ∧ z ∉ line y x.1} ∪ line y x.1 = Y := by
        ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]
        by_cases h : z ∈ line y x.1
        · exact ⟨fun _ => hsub h, fun _ => Or.inr h⟩
        · exact ⟨fun hz => hz.elim And.left (fun h' => (h h').elim), fun hz => Or.inl ⟨hz, h⟩⟩
      have hsum := Cardinal.mk_union_of_disjoint hdisj
      rw [hunion, hm₄_card, h2.mk_line_pair x.2.2.symm] at hsum
      have hfin : #({z : X | z ∈ Y ∧ z ∉ line y x.1} : Set X) < ℵ₀ :=
        lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (fun z hz => hz.1))
          (by rw [hm₄_card]; exact Cardinal.lt_aleph0.mpr ⟨m₄, by norm_cast⟩)
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hk] at hsum ⊢
      norm_cast at hsum ⊢
      omega
    have heq : S_Y ≃ Σ x : ({x ∈ Y | x ≠ y} : Set X), {z : X | z ∈ Y ∧ z ∉ line y x.1} :=
      { toFun := fun ⟨⟨x, z⟩, hxY, hxy, hzY, hzl⟩ => ⟨⟨x, hxY, hxy⟩, ⟨z, hzY, hzl⟩⟩
        invFun := fun ⟨⟨x, hxY, hxy⟩, ⟨z, hzY, hzl⟩⟩ => ⟨⟨x, z⟩, hxY, hxy, hzY, hzl⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Cardinal.mk_congr heq, Cardinal.mk_sigma]
    simp only [hfib, Cardinal.sum_const, Cardinal.lift_id]
    have hbase : #({x ∈ Y | x ≠ y} : Set X) = ((m₄ - 1 : ℕ) : Cardinal.{u}) := by
      have h := mk_sdiff_singleton_eq_sub_one hyY
      rw [hm₄_card, cardSubOne_nat] at h
      exact h
    rw [hbase]
    norm_cast
  have hSY_fib : #S_Y = #𝒫y * (((m₃ - 1) * (m₃ - m₂) : ℕ) : Cardinal.{u}) := by
    let f : S_Y → 𝒫y := fun ⟨⟨x, z⟩, hxY, hxy, hzY, hzl⟩ =>
      ⟨flatHull (insert z (line y x)),
        isPlane_flatHull_insert ⟨y, x, hxy.symm, rfl⟩ hzl,
        flatHull_minimal hY_flat (Set.insert_subset hzY (hY_flat y hyY x hxY)),
        subset_flatHull _ (Or.inr (pair_subset_line y x (Or.inl rfl)))⟩
    have hfib : ∀ Q : 𝒫y, #(f ⁻¹' {Q}) = (((m₃ - 1) * (m₃ - m₂) : ℕ) : Cardinal.{u}) := by
      intro Q
      let S_Q : Set (X × X) := {xz | xz.1 ∈ Q.1 ∧ xz.1 ≠ y ∧ xz.2 ∈ Q.1 ∧ xz.2 ∉ line y xz.1}
      have hQ_eq : (f ⁻¹' {Q} : Set S_Y) ≃ S_Q :=
        { toFun := fun ⟨⟨⟨x, z⟩, hxY, hxy, hzY, hzl⟩, hQeq⟩ => by
            have hEq : flatHull (insert z (line y x)) = Q.1 := congrArg Subtype.val hQeq
            refine ⟨⟨x, z⟩, ?_, hxy, ?_, hzl⟩
            · rw [← hEq]; exact subset_flatHull _ (Or.inr (pair_subset_line y x (Or.inr rfl)))
            · rw [← hEq]; exact subset_flatHull _ (Or.inl rfl)
          invFun := fun ⟨⟨x, z⟩, hxQ, hxy, hzQ, hzl⟩ => by
            refine ⟨⟨⟨x, z⟩, Q.2.2.1 hxQ, hxy, Q.2.2.1 hzQ, hzl⟩, ?_⟩
            apply Subtype.ext
            exact (plane_eq_flatHull_insert_of_isKRanked_three (hR.isKRanked 3) Q.2.1
              ⟨y, x, hxy.symm, rfl⟩ (Q.2.1.1 y Q.2.2.2 x hxQ) hzQ hzl).symm
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Cardinal.mk_congr hQ_eq]
      have hfibQ : ∀ x : ({x ∈ Q.1 | x ≠ y} : Set X),
          #({z : X | z ∈ Q.1 ∧ z ∉ line y x.1} : Set X) = ((m₃ - m₂ : ℕ) : Cardinal.{u}) := by
        intro x
        have hsub : line y x.1 ⊆ Q.1 := Q.2.1.1 y Q.2.2.2 x.1 x.2.1
        have hdisj : Disjoint {z : X | z ∈ Q.1 ∧ z ∉ line y x.1} (line y x.1) := by
          rw [Set.disjoint_left]; intro z hz hzl; exact hz.2 hzl
        have hunion : {z : X | z ∈ Q.1 ∧ z ∉ line y x.1} ∪ line y x.1 = Q.1 := by
          ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]
          by_cases h : z ∈ line y x.1
          · exact ⟨fun _ => hsub h, fun _ => Or.inr h⟩
          · exact ⟨fun hz => hz.elim And.left (fun h' => (h h').elim), fun hz => Or.inl ⟨hz, h⟩⟩
        have hsum := Cardinal.mk_union_of_disjoint hdisj
        rw [hunion, h3 Q.1 Q.2.1.1 Q.2.1.2, h2.mk_line_pair x.2.2.symm] at hsum
        have hfin : #({z : X | z ∈ Q.1 ∧ z ∉ line y x.1} : Set X) < ℵ₀ :=
          lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (fun z hz => hz.1))
            (by rw [h3 Q.1 Q.2.1.1 Q.2.1.2]; exact Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩)
        obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
        rw [hk] at hsum ⊢
        norm_cast at hsum ⊢
        omega
      have heqQ : S_Q ≃ Σ x : ({x ∈ Q.1 | x ≠ y} : Set X), {z : X | z ∈ Q.1 ∧ z ∉ line y x.1} :=
        { toFun := fun ⟨⟨x, z⟩, hxQ, hxy, hzQ, hzl⟩ => ⟨⟨x, hxQ, hxy⟩, ⟨z, hzQ, hzl⟩⟩
          invFun := fun ⟨⟨x, hxQ, hxy⟩, ⟨z, hzQ, hzl⟩⟩ => ⟨⟨x, z⟩, hxQ, hxy, hzQ, hzl⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Cardinal.mk_congr heqQ, Cardinal.mk_sigma]
      simp only [hfibQ, Cardinal.sum_const, Cardinal.lift_id]
      have hbase : #({x ∈ Q.1 | x ≠ y} : Set X) = ((m₃ - 1 : ℕ) : Cardinal.{u}) := by
        have h := mk_sdiff_singleton_eq_sub_one Q.2.2.2
        rw [h3 Q.1 Q.2.1.1 Q.2.1.2, cardSubOne_nat] at h
        exact h
      rw [hbase]
      norm_cast
    have heq_tot : S_Y ≃ Σ Q : 𝒫y, (f ⁻¹' {Q} : Set S_Y) :=
      { toFun := fun s => ⟨f s, s, rfl⟩
        invFun := fun ⟨_, s, _⟩ => s
        left_inv := fun _ => rfl
        right_inv := fun ⟨Q, s, hs⟩ => by subst hs; rfl }
    rw [Cardinal.mk_congr heq_tot, Cardinal.mk_sigma]
    simp only [hfib, Cardinal.sum_const, Cardinal.lift_id]
  -- Count ordered distinct pairs in `P` to get `#ℒP * m₂ * (m₂ - 1) = m₃ * (m₃ - 1)`:
  have hℒP_eq : #ℒP * ((m₂ * (m₂ - 1) : ℕ) : Cardinal.{u}) =
      ((m₃ * (m₃ - 1) : ℕ) : Cardinal.{u}) := by
    let D_P : Set (X × X) := {ab | ab.1 ∈ P ∧ ab.2 ∈ P ∧ ab.1 ≠ ab.2}
    have hDP_card : #D_P = ((m₃ * (m₃ - 1) : ℕ) : Cardinal.{u}) := by
      have heq : D_P ≃ Σ a : P, {b : X | b ∈ P ∧ b ≠ a.1} :=
        { toFun := fun ⟨⟨a, b⟩, ha, hb, hab⟩ => ⟨⟨a, ha⟩, ⟨b, hb, hab.symm⟩⟩
          invFun := fun ⟨⟨a, ha⟩, ⟨b, hb, hba⟩⟩ => ⟨⟨a, b⟩, ha, hb, hba.symm⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Cardinal.mk_congr heq, Cardinal.mk_sigma]
      have hfib : ∀ a : P, #({b : X | b ∈ P ∧ b ≠ a.1} : Set X) =
          ((m₃ - 1 : ℕ) : Cardinal.{u}) := fun a => by
        have h := mk_sdiff_singleton_eq_sub_one a.2
        rw [h3 P hP.1 hP.2, cardSubOne_nat] at h
        exact h
      simp only [hfib, Cardinal.sum_const, Cardinal.lift_id, h3 P hP.1 hP.2]
      norm_cast
    let g : D_P → ℒP := fun ⟨⟨a, b⟩, ha, hb, hab⟩ =>
      ⟨line a b, ⟨a, b, hab, rfl⟩, hP.1 a ha b hb⟩
    have hfib_g : ∀ L : ℒP, #(g ⁻¹' {L}) = ((m₂ * (m₂ - 1) : ℕ) : Cardinal.{u}) := by
      intro L
      let D_L : Set (X × X) := {ab | ab.1 ∈ L.1 ∧ ab.2 ∈ L.1 ∧ ab.1 ≠ ab.2}
      have hL_eq : (g ⁻¹' {L} : Set D_P) ≃ D_L :=
        { toFun := fun ⟨⟨⟨a, b⟩, _, _, hab⟩, hLeq⟩ => by
            have hEq : line a b = L.1 := congrArg Subtype.val hLeq
            exact ⟨⟨a, b⟩, hEq ▸ pair_subset_line a b (Or.inl rfl),
              hEq ▸ pair_subset_line a b (Or.inr rfl), hab⟩
          invFun := fun ⟨⟨a, b⟩, haL, hbL, hab⟩ =>
            ⟨⟨⟨a, b⟩, L.2.2 haL, L.2.2 hbL, hab⟩,
              Subtype.ext (L.2.1.line_eq haL hbL hab)⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      rw [Cardinal.mk_congr hL_eq]
      have heqL : D_L ≃ Σ a : L.1, {b : X | b ∈ L.1 ∧ b ≠ a.1} :=
        { toFun := fun ⟨⟨a, b⟩, ha, hb, hab⟩ => ⟨⟨a, ha⟩, ⟨b, hb, hab.symm⟩⟩
          invFun := fun ⟨⟨a, ha⟩, ⟨b, hb, hba⟩⟩ => ⟨⟨a, b⟩, ha, hb, hba.symm⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [Cardinal.mk_congr heqL, Cardinal.mk_sigma]
      have hfibL : ∀ a : L.1, #({b : X | b ∈ L.1 ∧ b ≠ a.1} : Set X) =
          ((m₂ - 1 : ℕ) : Cardinal.{u}) := fun a => by
        have h := mk_sdiff_singleton_eq_sub_one a.2
        rw [h2.mk_line L.2.1, cardSubOne_nat] at h
        exact h
      simp only [hfibL, Cardinal.sum_const, Cardinal.lift_id, h2.mk_line L.2.1]
      norm_cast
    have heq_tot : D_P ≃ Σ L : ℒP, (g ⁻¹' {L} : Set D_P) :=
      { toFun := fun d => ⟨g d, d, rfl⟩
        invFun := fun ⟨_, d, _⟩ => d
        left_inv := fun _ => rfl
        right_inv := fun ⟨L, d, hd⟩ => by subst hd; rfl }
    rw [← hDP_card, Cardinal.mk_congr heq_tot, Cardinal.mk_sigma]
    simp only [hfib_g, Cardinal.sum_const, Cardinal.lift_id]
  -- Combine the two equations to derive `p = 0`, contradicting `¬ IsProjective X`:
  have h𝒫y_fin : #𝒫y < ℵ₀ := by
    rw [hbij]
    have hmul : #ℒP ≤ #ℒP * ((m₂ * (m₂ - 1) : ℕ) : Cardinal.{u}) := by
      have hpos : 1 ≤ m₂ * (m₂ - 1) := by
        have : 1 ≤ m₂ - 1 := by omega
        nlinarith
      calc #ℒP = #ℒP * 1 := (mul_one _).symm
        _ ≤ #ℒP * ((m₂ * (m₂ - 1) : ℕ) : Cardinal.{u}) :=
            mul_le_mul' le_rfl (by exact_mod_cast hpos)
    exact lt_of_le_of_lt (hmul.trans_eq hℒP_eq)
      (Cardinal.lt_aleph0.mpr ⟨m₃ * (m₃ - 1), by norm_cast⟩)
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp h𝒫y_fin
  have heq1 : k * ((m₃ - 1) * (m₃ - m₂)) = (m₄ - 1) * (m₄ - m₂) := by
    have h := hSY_fib.symm.trans hSY_card
    rw [hk] at h
    exact_mod_cast h
  have heq2 : k * (m₂ * (m₂ - 1)) = m₃ * (m₃ - 1) := by
    rw [← hbij, hk] at hℒP_eq
    exact_mod_cast hℒP_eq
  have hp0 : p = 0 := by
    have h1 : 1 ≤ m₂ + p := by omega
    have hm₂_le_m₃ : m₂ ≤ m₃ := Nat.le_of_lt (by exact_mod_cast hm₂_lt_m₃)
    have hm₂_le_m₄ : m₂ ≤ m₄ := by
      dsimp only [m₄]
      have hsub : m₂ - 1 + 1 = m₂ := by omega
      nlinarith
    have hcross : (m₄ - 1) * (m₄ - m₂) * (m₂ * (m₂ - 1)) =
        m₃ * (m₃ - 1) * ((m₃ - 1) * (m₃ - m₂)) := by
      calc (m₄ - 1) * (m₄ - m₂) * (m₂ * (m₂ - 1))
          = k * ((m₃ - 1) * (m₃ - m₂)) * (m₂ * (m₂ - 1)) := by rw [heq1]
        _ = k * (m₂ * (m₂ - 1)) * ((m₃ - 1) * (m₃ - m₂)) := by ring
        _ = m₃ * (m₃ - 1) * ((m₃ - 1) * (m₃ - m₂)) := by rw [heq2]
    have hcross_z : ((m₄ - 1 : ℕ) : ℤ) * ((m₄ - m₂ : ℕ) : ℤ) * ((m₂ : ℤ) * ((m₂ - 1 : ℕ) : ℤ)) =
        (m₃ : ℤ) * ((m₃ - 1 : ℕ) : ℤ) * (((m₃ - 1 : ℕ) : ℤ) * ((m₃ - m₂ : ℕ) : ℤ)) := by
      exact_mod_cast hcross
    have hfac : ((m₂ : ℤ) - 1) ^ 3 * (l : ℤ) ^ 2 * ((l : ℤ) + 1) * (p : ℤ) = 0 := by
      have hm₂_ge1 : 1 ≤ m₂ := by omega
      have hm₃_z : (m₃ : ℤ) = 1 + ((m₂ : ℤ) - 1) * ((m₂ : ℤ) + (p : ℤ)) := by
        zify [hm₂_ge1] at hm₃_eq; exact hm₃_eq
      have hm₄_z : (m₄ : ℤ) = 1 + ((m₂ : ℤ) - 1) * (1 + (l : ℤ) + (l : ℤ) ^ 2) := by
        dsimp only [m₄]; zify [hm₂_ge1]
      have hl_z : (l : ℤ) = (m₂ : ℤ) + (p : ℤ) - 1 := by
        dsimp only [l]; zify [h1]
      zify [hm₂_ge1, hm₂_le_m₃, hm₂_le_m₄,
        show 1 ≤ m₃ by omega, show 1 ≤ m₄ by omega] at hcross_z
      rw [hm₃_z, hm₄_z, hl_z] at hcross_z
      have hdiff := sub_eq_zero.mpr hcross_z
      rw [← hdiff, hl_z]
      ring
    have hpos1 : (0 : ℤ) < (m₂ : ℤ) - 1 := by omega
    have hpos2 : (0 : ℤ) < (l : ℤ) := by omega
    have hpos3 : (0 : ℤ) < (l : ℤ) + 1 := by omega
    have hpz : (p : ℤ) = 0 := (mul_eq_zero.mp hfac).resolve_left (by positivity)
    exact_mod_cast hpz
  subst hp0
  exact hNotProj (isKParallel_zero_iff_isProjective.mp hPar)

/-! ### Lemma 5.6.5 & Corollary 5.6.7 -/

/-- **Claim 5.6.6**: In a ranked liner `X`, if `Y` is a rank-4 flat, `o ∉ Y`, and `Q ⊆ Y` is a
plane, then `flatHull (insert o Q) ∩ Y = Q`. -/
lemma flatHull_insert_inter_rank_four_eq_plane (hR : IsRanked X) {Y Q : Set X}
    (hY_flat : IsFlat Y) (hQ : IsPlane Q) (hQY : Q ⊆ Y) {o : X} (ho : o ∉ Y) :
    flatHull (insert o Q) ∩ Y = Q := by
  have hQ_fin : rank Q < ℵ₀ := by rw [hQ.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩
  have hZ_rk : rank (flatHull (insert o Q)) = 4 := by
    rw [rank_flatHull_insert_eq_add_one hR hQ.1 hQ_fin (fun h => ho (hQY h)), hQ.2]
    norm_num
  have hsub : Q ⊆ flatHull (insert o Q) ∩ Y :=
    fun x hx => ⟨subset_flatHull _ (Or.inr hx), hQY hx⟩
  by_contra hne
  have hge : 3 ≤ rank (flatHull (insert o Q) ∩ Y) := hQ.2 ▸ rank_mono hsub
  have hlt : 3 < rank (flatHull (insert o Q) ∩ Y) := by
    refine lt_of_le_of_ne hge (fun heq => hne ?_)
    exact (hR Q (flatHull (insert o Q) ∩ Y) hQ.1 (isFlat_inter' (isFlat_flatHull _) hY_flat)
      hsub (hQ.2.trans heq) hQ_fin).symm
  have hle : rank (flatHull (insert o Q) ∩ Y) ≤ 4 :=
    hZ_rk ▸ rank_mono Set.inter_subset_left
  have hrk4 : rank (flatHull (insert o Q) ∩ Y) = 4 := cardinal_eq_succ_of_lt_of_le hlt hle
  have hEq := hR (flatHull (insert o Q) ∩ Y) (flatHull (insert o Q))
    (isFlat_inter' (isFlat_flatHull _) hY_flat) (isFlat_flatHull _) Set.inter_subset_left
    (hrk4.trans hZ_rk.symm) (by rw [hrk4]; exact Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩)
  exact ho (hEq ▸ subset_flatHull _ (Or.inl rfl)).2

/-- **Lemma 5.6.5**: Let `X` be a weakly modular liner of rank `≥ 5`. If a rank-4 flat `Y ⊆ X`
contains two disjoint planes, then `Y` is the union of a family of pairwise disjoint planes. -/
theorem exists_disjoint_planes_covering_rank_four (hWM : IsWeaklyModular X)
    (hrk5 : 5 ≤ rank (Set.univ : Set X)) {Y P P' : Set X}
    (hY_flat : IsFlat Y) (hY_rk : rank Y = 4)
    (hP : IsPlane P) (hP' : IsPlane P') (hPY : P ⊆ Y) (hP'Y : P' ⊆ Y)
    (hdisj : Disjoint P P') :
    ∃ ℱ : Set (Set X), (∀ Q ∈ ℱ, IsPlane Q) ∧ ℱ.PairwiseDisjoint id ∧ ⋃₀ ℱ = Y := by
  have hR : IsRanked X := (((weaklyModular_char_tfae (X := X)).out 1 3 rfl rfl).mp hWM).1
  have ho_ex : ∃ o : X, o ∉ Y := by
    by_contra hall
    push Not at hall
    have hYu : Y = Set.univ := Set.eq_univ_of_forall hall
    rw [← hYu, hY_rk] at hrk5
    norm_cast at hrk5
  obtain ⟨o, hoY⟩ := ho_ex
  have hY_fin : rank Y < ℵ₀ := by rw [hY_rk]; exact Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩
  have hP_fin : rank P < ℵ₀ := by rw [hP.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩
  have hP'_fin : rank P' < ℵ₀ := by rw [hP'.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩
  have hPP'_rk : rank (P ∪ P') = 4 := by
    have hle : rank (P ∪ P') ≤ 4 := hY_rk ▸ rank_mono (Set.union_subset hPY hP'Y)
    have hlt : 3 < rank (P ∪ P') := by
      refine lt_of_le_of_ne (hP.2 ▸ rank_mono Set.subset_union_left) (fun heq => ?_)
      have hEq := hR P (flatHull (P ∪ P')) hP.1 (isFlat_flatHull _)
        (Set.subset_union_left.trans (subset_flatHull _))
        (by rw [hP.2, rank_flatHull, ← heq]) hP_fin
      obtain ⟨L', hL', hL'P', _⟩ := exists_line_and_point_not_mem_of_isPlane hP'
      obtain ⟨a, haL', _, _, _⟩ := hL'.exists_two_ne
      exact Set.disjoint_left.mp hdisj
        (hEq ▸ subset_flatHull _ (Or.inr (hL'P' haL'))) (hL'P' haL')
    exact cardinal_eq_succ_of_lt_of_le hlt hle
  have hPP'_hull : flatHull (P ∪ P') = Y :=
    hR _ Y (isFlat_flatHull _) hY_flat (flatHull_minimal hY_flat (Set.union_subset hPY hP'Y))
      (by rw [rank_flatHull, hPP'_rk, hY_rk])
      (by rw [rank_flatHull, hPP'_rk]; exact Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩)
  let Z : Set X := flatHull (insert o P)
  let Z' : Set X := flatHull (insert o P')
  have hZ_rk : rank Z = 4 := by
    rw [rank_flatHull_insert_eq_add_one hR hP.1 hP_fin (fun h => hoY (hPY h)), hP.2]; norm_num
  have hZ'_rk : rank Z' = 4 := by
    rw [rank_flatHull_insert_eq_add_one hR hP'.1 hP'_fin (fun h => hoY (hP'Y h)), hP'.2]; norm_num
  have hZY : Z ∩ Y = P := flatHull_insert_inter_rank_four_eq_plane hR hY_flat hP hPY hoY
  have hZ'Y : Z' ∩ Y = P' := flatHull_insert_inter_rank_four_eq_plane hR hY_flat hP' hP'Y hoY
  have hYo_rk : rank (flatHull (insert o Y)) = 5 := by
    rw [rank_flatHull_insert_eq_add_one hR hY_flat hY_fin hoY, hY_rk]; norm_num
  have hZZ'_rk : rank (Z ∪ Z') = 5 := by
    rw [← rank_flatHull (Z ∪ Z'), ← hYo_rk]
    congr 1
    apply le_antisymm
    · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
      · exact flatHull_mono (Set.insert_subset_insert hPY)
      · exact flatHull_mono (Set.insert_subset_insert hP'Y)
    · refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
        (subset_flatHull _ (Or.inl (subset_flatHull _ (Or.inl rfl)))) ?_)
      rw [← hPP'_hull]
      refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
      · exact (Set.subset_insert o P |>.trans (subset_flatHull _)).trans
          (Set.subset_union_left.trans (subset_flatHull _))
      · exact (Set.subset_insert o P' |>.trans (subset_flatHull _)).trans
          (Set.subset_union_right.trans (subset_flatHull _))
  let Q : Set X := Z ∩ Z'
  have hQ_flat : IsFlat Q := isFlat_inter' (isFlat_flatHull _) (isFlat_flatHull _)
  have hoQ : o ∈ Q := ⟨subset_flatHull _ (Or.inl rfl), subset_flatHull _ (Or.inl rfl)⟩
  have hQ_rk : rank Q = 3 := by
    have hMod := hWM Z Z' (isFlat_flatHull _) (isFlat_flatHull _) ⟨o, hoQ⟩
    unfold IsModularPair at hMod
    have hQ_le : rank Q ≤ 4 := hZ_rk ▸ rank_mono Set.inter_subset_left
    obtain ⟨nQ, hnQ⟩ := Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt hQ_le (Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩))
    rw [hZZ'_rk, hnQ, hZ_rk, hZ'_rk] at hMod
    norm_cast at hMod
    rw [hnQ]; norm_cast; omega
  have hQ_plane : IsPlane Q := ⟨hQ_flat, hQ_rk⟩
  have hQY_disj : Q ∩ Y = ∅ := by
    calc Q ∩ Y = (Z ∩ Y) ∩ (Z' ∩ Y) := by ext x; simp [Q, and_left_comm, and_assoc]
      _ = P ∩ P' := by rw [hZY, hZ'Y]
      _ = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  have hQY_rk : rank (Q ∪ Y) = 5 := by
    have hle : rank (Q ∪ Y) ≤ 5 := hYo_rk ▸ rank_mono (Set.union_subset
      (Set.inter_subset_left.trans (flatHull_mono (Set.insert_subset_insert hPY)))
      ((Set.subset_insert o Y).trans (subset_flatHull _)))
    have hlt : 4 < rank (Q ∪ Y) := by
      refine lt_of_le_of_ne (hY_rk ▸ rank_mono Set.subset_union_right) (fun heq => ?_)
      have hEq := hR Y (flatHull (Q ∪ Y)) hY_flat (isFlat_flatHull _)
        (Set.subset_union_right.trans (subset_flatHull _))
        (by rw [hY_rk, rank_flatHull, ← heq]) hY_fin
      exact hoY (hEq ▸ subset_flatHull _ (Or.inl hoQ))
    exact cardinal_eq_succ_of_lt_of_le hlt hle
  let Py : X → Set X := fun y => flatHull (insert y Q) ∩ Y
  have hPy_plane : ∀ y ∈ Y, IsPlane (Py y) := by
    intro y hyY
    have hyQ : y ∉ Q := fun hy => not_mem_of_inter_eq_empty hQY_disj hy hyY
    have hQy_rk : rank (flatHull (insert y Q)) = 4 := by
      rw [rank_flatHull_insert_eq_add_one hR hQ_flat
        (by rw [hQ_rk]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩) hyQ, hQ_rk]
      norm_num
    have hU_eq : rank (flatHull (insert y Q) ∪ Y) = 5 := by
      rw [← rank_flatHull (flatHull (insert y Q) ∪ Y), ← hQY_rk, ← rank_flatHull (Q ∪ Y)]
      congr 1
      apply le_antisymm
      · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
        · refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
            (subset_flatHull _ (Or.inr hyY)) (Set.subset_union_left.trans (subset_flatHull _)))
        · exact Set.subset_union_right.trans (subset_flatHull _)
      · exact flatHull_mono (Set.union_subset_union_left Y
          ((Set.subset_insert y Q).trans (subset_flatHull _)))
    have hMod := hWM (flatHull (insert y Q)) Y (isFlat_flatHull _) hY_flat
      ⟨y, subset_flatHull _ (Or.inl rfl), hyY⟩
    unfold IsModularPair at hMod
    have hPy_le : rank (Py y) ≤ 4 := hY_rk ▸ rank_mono Set.inter_subset_right
    obtain ⟨nP, hnP⟩ := Cardinal.lt_aleph0.mp
      (lt_of_le_of_lt hPy_le (Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩))
    rw [hU_eq, hnP, hQy_rk, hY_rk] at hMod
    norm_cast at hMod
    exact ⟨isFlat_inter' (isFlat_flatHull _) hY_flat, by rw [hnP]; norm_cast; omega⟩
  have hPy_eq : ∀ y ∈ Y, ∀ x ∈ Py y, Py x = Py y := by
    intro y hyY x hx
    have hsub : Py x ⊆ Py y :=
      Set.inter_subset_inter_left Y (flatHull_minimal (isFlat_flatHull _)
        (Set.insert_subset hx.1 ((Set.subset_insert y Q).trans (subset_flatHull _))))
    have hPx := hPy_plane x hx.2
    have hPy' := hPy_plane y hyY
    exact hR (Py x) (Py y) hPx.1 hPy'.1 hsub (hPx.2.trans hPy'.2.symm)
      (by rw [hPx.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
  refine ⟨Py '' Y, ?_, ?_, ?_⟩
  · rintro R ⟨y, hyY, rfl⟩
    exact hPy_plane y hyY
  · rintro R₁ ⟨y, hyY, rfl⟩ R₂ ⟨z, hzY, rfl⟩ hne
    rw [Function.onFun, id_eq, Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((hPy_eq y hyY x hx₁).symm.trans (hPy_eq z hzY x hx₂))
  · ext x
    simp only [Set.mem_sUnion, Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, _, hx⟩; exact hx.2
    · intro hxY; exact ⟨x, hxY, subset_flatHull _ (Or.inl rfl), hxY⟩

/-- **Corollary 5.6.7**: Let `X` be a balanced weakly modular liner of rank `≥ 5`. If `X` is not
projective, then `|X|₄ = |X|₃ · κ` for some cardinal `κ ≥ |X|₂`. -/
theorem mk_rank_four_eq_mul_of_not_isProjective (hWM : IsWeaklyModular X)
    (hrk5 : 5 ≤ rank (Set.univ : Set X)) (hNotProj : ¬ IsProjective X)
    {μ ν ξ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (h3 : IsKBalancedWith X 3 ν)
    (h4 : IsKBalancedWith X 4 ξ) :
    ∃ κ : Cardinal.{u}, μ ≤ κ ∧ ξ = ν * κ := by
  have hR : IsRanked X := (((weaklyModular_char_tfae (X := X)).out 1 3 rfl rfl).mp hWM).1
  have h3rk : 3 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk5
  obtain ⟨P₀, hP₀⟩ := exists_plane_of_three_le_rank_univ h3rk
  obtain ⟨L₀, hL₀, hL₀P₀, _⟩ := exists_line_and_point_not_mem_of_isPlane hP₀
  have hP₀_ne : P₀ ≠ Set.univ := by
    intro heq; rw [← heq, hP₀.2] at hrk5; norm_cast at hrk5
  obtain ⟨y₀, _, hy₀P₀⟩ := Set.exists_of_ssubset (lt_of_le_of_ne (Set.subset_univ P₀) hP₀_ne)
  let Y : Set X := flatHull (insert y₀ P₀)
  have hY_flat : IsFlat Y := isFlat_flatHull _
  have hY_rk : rank Y = 4 := by
    rw [rank_flatHull_insert_eq_add_one hR hP₀.1
      (by rw [hP₀.2]; exact Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩) hy₀P₀, hP₀.2]
    norm_num
  have hP₀Y : P₀ ⊆ Y := (Set.subset_insert y₀ P₀).trans (subset_flatHull _)
  have hμ_ge2 : 2 ≤ μ := two_le_of_isKBalancedWith_two_of_isLine h2 hL₀
  have hμ_le_ν : μ ≤ ν := by
    rw [← h2.mk_line hL₀, ← h3 P₀ hP₀.1 hP₀.2]
    exact Cardinal.mk_le_mk_of_subset hL₀P₀
  have hν_le_ξ : ν ≤ ξ := by
    rw [← h3 P₀ hP₀.1 hP₀.2, ← h4 Y hY_flat hY_rk]
    exact Cardinal.mk_le_mk_of_subset hP₀Y
  by_cases hInf : ℵ₀ ≤ ξ
  · refine ⟨ξ, hμ_le_ν.trans hν_le_ξ, ?_⟩
    have hν_ne0 : ν ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (hμ_ge2.trans hμ_le_ν))
    exact (Cardinal.mul_eq_right hInf hν_le_ξ hν_ne0).symm
  · have hν_fin : ν < ℵ₀ := lt_of_le_of_lt hν_le_ξ (lt_of_not_ge hInf)
    have hμ_fin : μ < ℵ₀ := lt_of_le_of_lt hμ_le_ν hν_fin
    obtain ⟨m₂, rfl⟩ := Cardinal.lt_aleph0.mp hμ_fin
    obtain ⟨m₃, rfl⟩ := Cardinal.lt_aleph0.mp hν_fin
    obtain ⟨Q, hQ, hQY, _, hdisj⟩ := exists_disjoint_plane_in_rank_four hWM hNotProj h2 h3
      hY_flat hY_rk hP₀ hP₀Y (subset_flatHull _ (Or.inl rfl)) hy₀P₀
    obtain ⟨ℱ, hℱ_plane, hℱ_disj, hℱ_union⟩ :=
      exists_disjoint_planes_covering_rank_four hWM hrk5 hY_flat hY_rk hP₀ hQ hP₀Y hQY hdisj.symm
    have hY_card : #Y = m₃ * #ℱ := by
      rw [← hℱ_union, mk_sUnion_eq_sum hℱ_disj]
      have hconst : ∀ R : ℱ, #(R : Set X) = m₃ :=
        fun R => h3 R.1 (hℱ_plane R.1 R.2).1 (hℱ_plane R.1 R.2).2
      simp only [hconst, Cardinal.sum_const, Cardinal.lift_id]
      exact mul_comm #ℱ _
    refine ⟨#ℱ, ?_, by rw [← h4 Y hY_flat hY_rk, hY_card]⟩
    have hℱ_ne : ℱ.Nonempty := by
      obtain ⟨a, haL₀, _, _, _⟩ := hL₀.exists_two_ne
      obtain ⟨R, hRℱ, _⟩ := Set.mem_sUnion.mp (hℱ_union.symm ▸ hP₀Y (hL₀P₀ haL₀))
      exact ⟨R, hRℱ⟩
    obtain ⟨R₀, hR₀ℱ⟩ := hℱ_ne
    have hR₀Y : R₀ ⊆ Y := fun z hz => hℱ_union ▸ Set.mem_sUnion.mpr ⟨R₀, hR₀ℱ, hz⟩
    have hR₀_ne : R₀ ≠ Y := by
      intro heq
      have h34 : (3 : Cardinal.{u}) = 4 := by rw [← (hℱ_plane R₀ hR₀ℱ).2, heq, hY_rk]
      norm_cast at h34
    obtain ⟨L₁, hL₁, hL₁R₀, _⟩ := exists_line_and_point_not_mem_of_isPlane (hℱ_plane R₀ hR₀ℱ)
    obtain ⟨a, haL₁, _, _, _⟩ := hL₁.exists_two_ne
    have haR₀ : a ∈ R₀ := hL₁R₀ haL₁
    obtain ⟨b, hbY, hbR₀⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hR₀Y hR₀_ne)
    have hab : a ≠ b := fun h => hbR₀ (h ▸ haR₀)
    have hline_sub : line a b ⊆ Y := hY_flat a (hR₀Y haR₀) b hbY
    have hmem_ex : ∀ z : line a b, ∃ R : ℱ, (z : X) ∈ (R : Set X) := fun z => by
      obtain ⟨R, hRℱ, hzR⟩ := Set.mem_sUnion.mp (hℱ_union.symm ▸ hline_sub z.2)
      exact ⟨⟨R, hRℱ⟩, hzR⟩
    choose f hf using hmem_ex
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ hfeq
      by_contra hne
      have hR_flat : IsFlat (f z₁ : Set X) := (hℱ_plane _ (f z₁).2).1
      have hline_sub_R : line a b ⊆ (f z₁ : Set X) := by
        rw [← line_eq_of_mem z₁.2 z₂.2 (Subtype.coe_ne_coe.mpr hne)]
        exact hR_flat z₁.1 (hf z₁) z₂.1 (hfeq ▸ hf z₂)
      have ha_in : a ∈ (f z₁ : Set X) := hline_sub_R (pair_subset_line a b (Or.inl rfl))
      have hb_in : b ∈ (f z₁ : Set X) := hline_sub_R (pair_subset_line a b (Or.inr rfl))
      have hfeq_R₀ : (f z₁ : Set X) = R₀ := by
        by_contra hneR
        exact Set.disjoint_left.mp (hℱ_disj (f z₁).2 hR₀ℱ hneR) ha_in haR₀
      exact hbR₀ (hfeq_R₀ ▸ hb_in)
    calc (m₂ : Cardinal.{u}) = #(line a b) := (h2.mk_line_pair hab).symm
      _ ≤ #ℱ := Cardinal.mk_le_of_injective hf_inj

end Liner
