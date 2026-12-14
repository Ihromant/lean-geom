import LeanGeom.Liner.Completion

/-!
# Chapter 8 Exercises

- Exercise 8.1.4 (`exercise_8_1_4`): A projective completion of a 3-long projective liner of rank
  `≠ 2` coincides with it. (Note: the book omits `3-long`, which is necessary as shown by
  Exercise 8.1.6.)
- Exercise 8.1.6 (`exercise_8_1_6`): Fano plane minus a line gives a non-normal projective
  completion.
- Exercise 8.3.3 (`exercise_8_3_3`): For an ascending sequence of flats `(A_n)`,
  `⋃ n, (A (2 * n + 1) \ A (2 * n))` is proflat.
-/

open Cardinal

namespace Liner

/-- **Exercise 8.1.4**: A projective completion `Y` of a 3-long projective liner `X` of rank `≠ 2`
coincides with `X`. (The 3-long hypothesis is required: without it, Exercise 8.1.6 is a
counterexample with `rank X = 4 ≠ 2`.) -/
theorem exercise_8_1_4 {Y : Type u} [Liner Y] {X : Set Y}
    (hPC : IsProjectiveCompletion X) (hProjX : IsProjective X) (h3X : IsLong X 3)
    (hne2 : rank (Set.univ : Set X) ≠ 2) : X = Set.univ := by
  by_cases hrk1 : rank (Set.univ : Set X) ≤ 1
  · exact eq_univ_of_isProjectiveCompletion_of_rank_le_one hPC hrk1
  · have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      by_contra hlt; push Not at hlt
      have hle2 : rank (Set.univ : Set X) ≤ 2 :=
        cardinal_le_nat_of_lt_succ (by simpa using hlt)
      have hlt2 : rank (Set.univ : Set X) < 2 := lt_of_le_of_ne hle2 hne2
      exact hrk1 (cardinal_le_nat_of_lt_succ (by simpa using hlt2))
    by_contra hne
    have hHne : (Set.univ \ X).Nonempty := by
      rw [Set.sdiff_nonempty]; intro h; exact hne (Set.eq_univ_of_univ_subset h)
    obtain ⟨y, _, hyX⟩ := hHne
    obtain ⟨o, honot⟩ : ∃ o : Y, o ∉ flatHull (Set.univ \ X) := by
      by_contra h; push Not at h; exact hPC.1.2 (Set.eq_univ_of_forall h)
    have hoX : o ∈ X := by
      by_contra h; exact honot (subset_flatHull _ ⟨Set.mem_univ o, h⟩)
    have hoy : o ≠ y := fun h => hyX (h ▸ hoX)
    have hLoy_ne : line o y ≠ Set.univ := by
      intro hEq
      have hrkY2 : rank (Set.univ : Set Y) = 2 :=
        hEq ▸ ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, y, hoy, rfl⟩).2
      have h3le2 : (3 : Cardinal.{u}) ≤ 2 :=
        hrk3.trans ((rank_eq_of_isProjectiveCompletion hPC h3X).trans hrkY2).le
      exact absurd h3le2 (by norm_num)
    obtain ⟨a, hanotH, haoy⟩ := exists_not_mem_two_proper_flats hPC.1.1
      (isFlat_flatHull (Set.univ \ X)) (isFlat_line o y) hPC.1.2 hLoy_ne
    have haX : a ∈ X := by
      by_contra h; exact hanotH (subset_flatHull _ ⟨Set.mem_univ a, h⟩)
    have hay : a ≠ y := fun h => hyX (h ▸ haX)
    let P : Set Y := flatHull (insert a (line o y))
    have hP : IsPlane P := isPlane_flatHull_insert ⟨o, y, hoy, rfl⟩ haoy
    have hPnot : ¬ P ⊆ flatHull (Set.univ \ X) :=
      fun h => honot (h (subset_flatHull _ (Set.mem_insert_of_mem _
        (pair_subset_line o y (Or.inl rfl)))))
    have hNorm : IsNormalCompletion X := isNormalCompletion_of_isLong_three hPC h3X
    have hPX : IsPlane ((Subtype.val : X → Y) ⁻¹' P) := hNorm.2 P hP hPnot
    have hL1 : IsLine ((Subtype.val : X → Y) ⁻¹' line o y) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨o, y, hoy, rfl⟩
        (fun h => honot (h (pair_subset_line o y (Or.inl rfl))))
    have hL2 : IsLine ((Subtype.val : X → Y) ⁻¹' line a y) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨a, y, hay, rfl⟩
        (fun h => hanotH (h (pair_subset_line a y (Or.inl rfl))))
    have hL1_sub : (Subtype.val : X → Y) ⁻¹' line o y ⊆ (Subtype.val : X → Y) ⁻¹' P :=
      Set.preimage_mono ((Set.subset_insert _ _).trans (subset_flatHull _))
    have hL2_sub : (Subtype.val : X → Y) ⁻¹' line a y ⊆ (Subtype.val : X → Y) ⁻¹' P :=
      Set.preimage_mono (isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert _ _))
        y (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o y (Or.inr rfl)))))
    obtain ⟨z, hz1, hz2⟩ := hProjX.inter_nonempty_of_subset_plane hPX hL1 hL2 hL1_sub hL2_sub
    have hzy : z.1 ≠ y := fun h => hyX (h ▸ z.2)
    have hEq : line a y = line o y :=
      (line_eq_of_mem hz2 (pair_subset_line a y (Or.inr rfl)) hzy).symm.trans
        (line_eq_of_mem hz1 (pair_subset_line o y (Or.inr rfl)) hzy)
    exact haoy (hEq ▸ pair_subset_line a y (Or.inl rfl))

/-- **Exercise 8.1.6**: Removing a line `L` from the Fano plane yields a projective completion
that is not normal (the ambient plane `Set.univ` intersects `X` in a 4-element liner of rank 4). -/
theorem exercise_8_1_6 :
    letI := fanoLiner.{u}
    ∃ X : Set FanoPt.{u}, IsProjectiveCompletion X ∧ ¬ IsNormalCompletion X := by
  let := fanoLiner.{u}
  have h01 : (⟨0⟩ : FanoPt.{u}) ≠ ⟨1⟩ := by decide
  let L : Set FanoPt.{u} := line (⟨0⟩ : FanoPt.{u}) ⟨1⟩
  have hL : IsLine L := ⟨⟨0⟩, ⟨1⟩, h01, rfl⟩
  let X : Set FanoPt.{u} := Set.univ \ L
  have hL_ne : L ≠ Set.univ := by
    intro hEq
    have h2 : rank (Set.univ : Set FanoPt.{u}) = 2 :=
      hEq ▸ ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    rw [fano_isPlaneLiner] at h2; norm_num at h2
  have hpairX : ∀ a b : X, line a b = {a, b} := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [line_self, Set.pair_eq_singleton]
    · apply Set.Subset.antisymm _ (pair_subset_line a b)
      intro c hc
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      obtain ⟨q, hqab, hqL⟩ := fano_isProjective.inter_nonempty_of_subset_plane
        ⟨isFlat_univ, fano_isPlaneLiner⟩ ⟨a.1, b.1, hab', rfl⟩ hL
        (Set.subset_univ _) (Set.subset_univ _)
      have hqa : q ≠ a.1 := fun h => a.2.2 (h ▸ hqL)
      have hqb : q ≠ b.1 := fun h => b.2.2 (h ▸ hqL)
      have hqc : q ≠ c.1 := fun h => c.2.2 (h ▸ hqL)
      by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have hca : c.1 ≠ a.1 := fun h => hnot.1 (Subtype.ext h)
      have hcb : c.1 ≠ b.1 := fun h => hnot.2 (Subtype.ext h)
      have h4 : ({a.1, b.1, c.1, q} : Set FanoPt.{u}) ⊆ line a.1 b.1 := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact pair_subset_line _ _ (Or.inl rfl)
        · exact pair_subset_line _ _ (Or.inr rfl)
        · exact hc
        · exact hqab
      have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
        mk_quad_eq_four hab' hca.symm hqa.symm hcb.symm hqb.symm hqc.symm ▸
          (Cardinal.mk_le_mk_of_subset h4).trans (fano_isSteiner.mk_line ⟨a.1, b.1, hab', rfl⟩).le
      exact absurd h4le3 (by norm_num)
  have hrkX : rank (Set.univ : Set X) = 4 := by
    have hflat_all : ∀ B : Set X, IsFlat B := isFlat_of_forall_line_eq_pair hpairX
    have hX4 : #X = 4 := by
      have h1 : #X + #L = #(Set.univ : Set FanoPt.{u}) := by
        have hdisj : Disjoint X L := disjoint_sdiff_self_left
        have hunion : X ∪ L = Set.univ := Set.sdiff_union_of_subset (Set.subset_univ L)
        rw [← hunion, Cardinal.mk_union_of_disjoint hdisj]
      have hL3 : #L = 3 := fano_isSteiner.mk_line hL
      have hU7 : #(Set.univ : Set FanoPt.{u}) = 7 := by
        rw [Cardinal.mk_univ, Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin]; simp
      rw [hL3, hU7] at h1
      exact cardinal_add_right_cancel (h1.trans (by norm_num : (7 : Cardinal.{u}) = 4 + 3))
        (Or.inl (by norm_num))
    obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set X)
    rw [flatHull_eq_self (hflat_all B)] at hBspan
    have hBeq : B = Set.univ := Set.eq_univ_of_univ_subset hBspan
    rw [← hBmk, hBeq, Cardinal.mk_univ]
    exact hX4
  refine ⟨X, ⟨⟨fun S hS => (fano_isSteiner.mk_line hS).ge, ?_⟩, fano_isProjective, ?_⟩, ?_⟩
  · have hdiff : (Set.univ : Set FanoPt.{u}) \ X = L := by ext p; simp [X]
    rw [hdiff, flatHull_eq_self (isFlat_of_isLine hL)]
    exact hL_ne
  · intro h2; rw [hrkX] at h2; norm_num at h2
  · intro hNorm
    have hdiff : (Set.univ : Set FanoPt.{u}) \ X = L := by ext p; simp [X]
    have hPnot : ¬ (Set.univ : Set FanoPt.{u}) ⊆ flatHull (Set.univ \ X) := by
      rw [hdiff, flatHull_eq_self (isFlat_of_isLine hL)]
      exact fun h => hL_ne (Set.eq_univ_of_univ_subset h)
    have hPl := hNorm.2 Set.univ ⟨isFlat_univ, fano_isPlaneLiner⟩ hPnot
    rw [Set.preimage_univ] at hPl
    have h43 : (4 : Cardinal.{u}) = 3 := hrkX.symm.trans hPl.2
    norm_num at h43

/-- **Exercise 8.3.3**: For an ascending sequence of flats `(A_n)_{n ∈ ℕ}` in a liner `X`,
the set `⋃ n : ℕ, A (2 * n + 1) \ A (2 * n)` is proflat in `X`. -/
theorem exercise_8_3_3 {X : Type u} [Liner X] (A : ℕ → Set X)
    (hflat : ∀ n, IsFlat (A n)) (hmono : ∀ n, A n ⊆ A (n + 1)) :
    IsProflat (⋃ n : ℕ, A (2 * n + 1) \ A (2 * n)) := by
  have hle : ∀ {m n : ℕ}, m ≤ n → A m ⊆ A n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hmono _)
  intro x hx y hy u hu v hv
  by_contra huv
  rw [Set.mem_iUnion] at hx hy
  obtain ⟨m, hxm1, hxm0⟩ := hx
  obtain ⟨n, hyn1, hyn0⟩ := hy
  let k : ℕ := max m n
  have hx_k : x ∈ A (2 * k + 1) := hle (by omega) hxm1
  have hy_k : y ∈ A (2 * k + 1) := hle (by omega) hyn1
  have hu_k1 : u ∈ A (2 * k + 1) := hflat (2 * k + 1) x hx_k y hy_k hu.1
  have hv_k1 : v ∈ A (2 * k + 1) := hflat (2 * k + 1) x hx_k y hy_k hv.1
  have hu_k0 : u ∈ A (2 * k) := by
    by_contra h; exact hu.2 (Set.mem_iUnion.mpr ⟨k, hu_k1, h⟩)
  have hv_k0 : v ∈ A (2 * k) := by
    by_contra h; exact hv.2 (Set.mem_iUnion.mpr ⟨k, hv_k1, h⟩)
  have hEq : line u v = line x y := line_eq_of_mem hu.1 hv.1 huv
  have hsub : line x y ⊆ A (2 * k) := hEq ▸ hflat (2 * k) u hu_k0 v hv_k0
  rcases le_total m n with hmn | hnm
  · have hk : k = n := max_eq_right hmn
    exact hyn0 (hk ▸ hsub (pair_subset_line x y (Or.inr rfl)))
  · have hk : k = m := max_eq_left hnm
    exact hxm0 (hk ▸ hsub (pair_subset_line x y (Or.inl rfl)))

end Liner
