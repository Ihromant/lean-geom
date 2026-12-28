import LeanGeom.Liner.Proscalars.Addition

/-!
# Permutations of Pappian Line Quadruples (Chapter 24, §24.8)

Formalizes Lemma 24.8.2 (with a simplified vector proof of Claim 24.8.3),
Theorem 24.8.1, Lemma 24.8.5, and Corollary 24.8.6 (the 6 proscalars of
the 24 permutations of a 4-element Pappian line quadruple).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Helper: hyperplane containing a given line and missing a point off it -/

private lemma exists_hyperplane_containing_line_not_mem (hPS : IsProjectiveSpace X)
    {z i j : X} (hij : i ≠ j) (hz : z ∉ line i j) :
    ∃ H : Set X, IsHyperplane H Set.univ ∧ line i j ⊆ H ∧ z ∉ H := by
  have hind : IsRelIndependent (∅ : Set X) ({z, i, j} : Set X) := by
    intro a ha
    rw [Set.empty_union]
    rcases ha with rfl | rfl | rfl
    · have hsd : ({a, i, j} : Set X) \ {a} = {i, j} := by
        ext t; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact absurd rfl hne
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inl rfl), fun h => hz (h ▸ refl_left t j)⟩
          · exact ⟨Or.inr (Or.inr rfl), fun h => hz (h ▸ refl_right i t)⟩
      rw [hsd, flatHull_pair]; exact hz
    · have hsd : ({z, a, j} : Set X) \ {a} = {z, j} := by
        ext t; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact absurd rfl hne
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun h => hz (h.symm ▸ refl_left a j)⟩
          · exact ⟨Or.inr (Or.inr rfl), hij.symm⟩
      rw [hsd, flatHull_pair]
      intro ha_zj
      exact hz (line_comm j a ▸ mem_line_left_of_mem ha_zj hij.symm)
    · have hsd : ({z, i, a} : Set X) \ {a} = {z, i} := by
        ext t; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun h => hz (h.symm ▸ refl_right i a)⟩
          · exact ⟨Or.inr (Or.inl rfl), hij⟩
      rw [hsd, flatHull_pair]
      intro ha_zi
      exact hz (mem_line_left_of_mem ha_zi hij)
  obtain ⟨M, hsubM, hM⟩ := exists_maximal_relIndependent ∅ Set.univ (Set.subset_univ _) hind
  have hzM : z ∈ M := hsubM (by simp)
  have hiM : i ∈ M := hsubM (by simp)
  have hjM : j ∈ M := hsubM (by simp)
  set H : Set X := flatHull (M \ {z})
  have hH_flat : IsFlat H := isFlat_flatHull _
  have hz_not_H : z ∉ H := by
    have h1 := hM.2.1 z hzM
    rwa [Set.empty_union] at h1
  have hcov : (Set.univ : Set X) ⊆ flatHull (H ∪ {z}) := by
    have hsub := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hPS.hasExchange _) hM
    rw [Set.empty_union] at hsub
    refine hsub.trans (flatHull_minimal (isFlat_flatHull _) ?_)
    intro x hxM
    by_cases hxz : x = z
    · exact subset_flatHull _ (Or.inr hxz)
    · exact subset_flatHull _ (Or.inl (subset_flatHull _ ⟨hxM, hxz⟩))
  have hrel_le : relRank H Set.univ ≤ 1 := by
    calc relRank H Set.univ ≤ #({z} : Set X) := relRank_le_mk_of_subset hcov
      _ = 1 := Cardinal.mk_singleton z
  have hrel_ne0 : relRank H Set.univ ≠ 0 := by
    intro h0
    obtain ⟨C, hCsub, hCmk⟩ := exists_set_mk_eq_relRank H Set.univ
    rw [h0, Cardinal.mk_eq_zero_iff] at hCmk
    have hCempty : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hCmk.false ⟨x, hx⟩)
    rw [hCempty, Set.union_empty, flatHull_eq_self hH_flat] at hCsub
    exact hz_not_H (hCsub trivial)
  have hrel1 : relRank H Set.univ = 1 :=
    le_antisymm hrel_le (Cardinal.one_le_iff_ne_zero.mpr hrel_ne0)
  have hij_H : line i j ⊆ H :=
    hH_flat i (subset_flatHull _ ⟨hiM, fun h => hz (h ▸ refl_left i j)⟩)
      j (subset_flatHull _ ⟨hjM, fun h => hz (h ▸ refl_right i j)⟩)
  exact ⟨H, isHyperplane_of_relRank_eq_one isFlat_univ hH_flat (Set.subset_univ H)
    (hPS.isRanked.isKRanked _) hrel1, hij_H, hz_not_H⟩

/-! ### Lemma 24.8.2 -/

/-- Lemma 24.8.2: For every collinear triple `z u i` in a projective space `X`,
there exists a line projectivity `P` mapping `z ↦ i`, `u ↦ u`, `i ↦ z` such that
for every `v ∈ line z i` with `IsPappianQuad z v u i` and `w = P(v)`,
`proportion z w u i = proportionInv (proportion z v u i)`. -/
theorem exists_lineProjectivity_swap_zi_inv (hPS : IsProjectiveSpace X) {z u i : X}
    (ht : IsCollinearTriple z u i) :
    ∃ P : Set (X × X), IsLineProjectivity P ∧
      (z, i) ∈ P ∧ (u, u) ∈ P ∧ (i, z) ∈ P ∧
      ∀ v w : X, v ∈ line z i → IsPappianQuad z v u i → (v, w) ∈ P →
        proportion z w u i = proportionInv (proportion z v u i) := by
  have hzi : z ≠ i := ht.2.1
  have hzu : z ≠ u := ht.1
  have hui : u ≠ i := ht.2.2.1
  have hLzi : IsLine (line z i) := ⟨z, i, hzi, rfl⟩
  have hline_zu : line z u = line z i :=
    (line_eq_of_mem (refl_left z u) (isCollinearTriple_iff_mem_line.mp ht).2.2.2 hzi).symm
  have hu_zi : u ∈ line z i := hline_zu ▸ refl_right z u
  -- Pick `o ∉ line z i` and `j ∈ line u o \ {u, o}`.
  have hne_univ : line z i ≠ Set.univ := by
    intro hEq
    have h2 : rank (Set.univ : Set X) = 2 := by
      rw [← hEq]; exact ((isLine_iff_isFlat_and_rank_eq_two (line z i)).mp hLzi).2
    have h3 : (3 : Cardinal.{u}) ≤ 2 := h2 ▸ hPS.three_le_rank
    norm_num at h3
  obtain ⟨o, ho_not_zi⟩ : ∃ o : X, o ∉ line z i := by
    by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_of_forall hall)
  have huo : u ≠ o := fun h => ho_not_zi (h ▸ hu_zi)
  have hzo : z ≠ o := fun h => ho_not_zi (h ▸ refl_left z i)
  have hio : i ≠ o := fun h => ho_not_zi (h ▸ refl_right z i)
  obtain ⟨j, hj_uo, hju, hjo⟩ := hPS.isLong_three.exists_third_point huo
  have hj_not_zi : j ∉ line z i := fun hj_zi =>
    ho_not_zi (line_eq_of_mem hu_zi hj_zi hju.symm ▸ mem_line_right_of_mem hj_uo hju.symm)
  have hzj : z ≠ j := fun h => hj_not_zi (h ▸ refl_left z i)
  have hij : i ≠ j := fun h => hj_not_zi (h ▸ refl_right z i)
  -- Plane `P₀ = flatHull (insert o (line z i))`.
  set P₀ : Set X := flatHull (insert o (line z i))
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hLzi ho_not_zi
  have hzi_sub : line z i ⊆ P₀ := (Set.subset_insert o _).trans (subset_flatHull _)
  have ho_P₀ : o ∈ P₀ := subset_flatHull _ (Set.mem_insert o _)
  have huo_sub : line u o ⊆ P₀ := hP₀.1 u (hzi_sub hu_zi) o ho_P₀
  have hj_P₀ : j ∈ P₀ := huo_sub hj_uo
  have hzj_sub : line z j ⊆ P₀ := hP₀.1 z (hzi_sub (refl_left z i)) j hj_P₀
  have hio_sub : line i o ⊆ P₀ := hP₀.1 i (hzi_sub (refl_right z i)) o ho_P₀
  have hzo_sub : line z o ⊆ P₀ := hP₀.1 z (hzi_sub (refl_left z i)) o ho_P₀
  have hij_sub : line i j ⊆ P₀ := hP₀.1 i (hzi_sub (refl_right z i)) j hj_P₀
  have hP₀_eq : flatHull (line z i ∪ line u o) = P₀ := by
    apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hzi_sub huo_sub))
    refine flatHull_minimal (isFlat_flatHull _) ?_
    rintro t (rfl | ht)
    · exact subset_flatHull _ (Or.inr (refl_right u t))
    · exact subset_flatHull _ (Or.inl ht)
  -- Unique intersections `c ∈ line j z ∩ line i o` and `k ∈ line z o ∩ line i j`.
  have hzj_ne_io : line z j ≠ line i o := fun hEq => by
    have hi_zj : i ∈ line z j := hEq ▸ refl_left i o
    exact hj_not_zi (line_eq_of_mem (refl_left z j) hi_zj hzi ▸ refl_right z j)
  obtain ⟨c, hc_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨z, j, hzj, rfl⟩ ⟨i, o, hio, rfl⟩ hzj_sub hio_sub hzj_ne_io
  have hc_zj : c ∈ line z j := (hc_inter ▸ Set.mem_singleton c).1
  have hc_io : c ∈ line i o := (hc_inter ▸ Set.mem_singleton c).2
  have hzo_ne_ij : line z o ≠ line i j := fun hEq => by
    have hi_zo : i ∈ line z o := hEq ▸ refl_left i j
    exact ho_not_zi (line_eq_of_mem (refl_left z o) hi_zo hzi ▸ refl_right z o)
  obtain ⟨k, hk_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨z, o, hzo, rfl⟩ ⟨i, j, hij, rfl⟩ hzo_sub hij_sub hzo_ne_ij
  have hk_zo : k ∈ line z o := (hk_inter ▸ Set.mem_singleton k).1
  have hk_ij : k ∈ line i j := (hk_inter ▸ Set.mem_singleton k).2
  have hc_not_zi : c ∉ line z i := fun hc_zi => by
    have hci : c ≠ i := fun h => hj_not_zi (line_eq_of_mem (refl_left z j) (h ▸ hc_zj) hzi ▸
      refl_right z j)
    exact ho_not_zi (line_eq_of_mem (refl_right z i) hc_zi hci.symm ▸
      mem_line_right_of_mem hc_io hci.symm)
  have hc_not_uo : c ∉ line u o := fun hc_uo => by
    have hco : c ≠ o := fun h => by
      have ho_zj : o ∈ line z j := h ▸ hc_zj
      have hz_uo : z ∈ line u o :=
        line_eq_of_mem hj_uo (refl_right u o) hjo ▸ mem_line_left_of_mem ho_zj hjo
      exact ho_not_zi (line_eq_of_mem hu_zi (refl_left z i) hzu.symm ▸
        mem_line_right_of_mem hz_uo hzu.symm)
    exact ho_not_zi (by
      have hi_uo : i ∈ line u o :=
        line_eq_of_mem (refl_right u o) hc_uo hco.symm ▸ mem_line_left_of_mem hc_io hco.symm
      exact line_eq_of_mem hu_zi (refl_right z i) hui ▸
        mem_line_right_of_mem hi_uo hui)
  have hk_not_zi : k ∉ line z i := fun hk_zi => by
    have hkz : k ≠ z := fun h => hj_not_zi (line_eq_of_mem (h ▸ hk_ij) (refl_left i j) hzi ▸
      refl_right i j)
    exact ho_not_zi (line_eq_of_mem (refl_left z i) hk_zi hkz.symm ▸
      mem_line_right_of_mem hk_zo hkz.symm)
  have hk_not_uo : k ∉ line u o := fun hk_uo => by
    have hko : k ≠ o := fun h => hj_not_zi (by
      have ho_ij : o ∈ line i j := h ▸ hk_ij
      have hi_uo : i ∈ line u o :=
        line_eq_of_mem hj_uo (refl_right u o) hjo ▸ mem_line_left_of_mem ho_ij hjo
      have hEq : line u o = line z i :=
        (line_eq_of_mem (refl_left u o) hi_uo hui).symm.trans
          (line_eq_of_mem hu_zi (refl_right z i) hui)
      exact hEq ▸ hj_uo)
    exact ho_not_zi (by
      have hz_uo : z ∈ line u o :=
        line_eq_of_mem (refl_right u o) hk_uo hko.symm ▸ mem_line_left_of_mem hk_zo hko.symm
      exact line_eq_of_mem hu_zi (refl_left z i) hzu.symm ▸
        mem_line_right_of_mem hz_uo hzu.symm)
  have hcop1 : Coplanar (line z i) (line u o) :=
    ⟨hLzi, ⟨u, o, huo, rfl⟩, by rw [← rank_flatHull, hP₀_eq]; exact le_of_eq hP₀.2⟩
  have hcop2 : Coplanar (line u o) (line z i) :=
    ⟨⟨u, o, huo, rfl⟩, hLzi, Set.union_comm (line u o) (line z i) ▸ hcop1.2.2⟩
  -- Line perspectivities `C` (center `c`) and `K` (center `k`), and `P = K ∘ C`.
  set C := centralProjRel (line z i) (line u o) c
  set K := centralProjRel (line u o) (line z i) k
  set P := relComp K C
  obtain ⟨hC, hC_dom, hC_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop1
    (hP₀_eq.symm ▸ hzj_sub hc_zj) hc_not_zi hc_not_uo
  obtain ⟨hK, hK_dom, hK_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop2
    (by rw [Set.union_comm, hP₀_eq]; exact hij_sub hk_ij) hk_not_uo hk_not_zi
  have hP : IsLineProjectivity P :=
    hK.isLinePerspectivity.isLineProjectivity.comp hC.isLinePerspectivity.isLineProjectivity
      (hC_rng.trans hK_dom.symm)
  have hCz : (z, j) ∈ C := ⟨refl_left z i, hj_uo, by
    have hcz : c ≠ z := fun h => hc_not_zi (h ▸ refl_left z i)
    rw [line_comm]; exact mem_line_right_of_mem hc_zj hcz.symm⟩
  have hCu : (u, u) ∈ C := centralProjRel_self_of_mem_inter ⟨hu_zi, refl_left u o⟩
  have hCi : (i, o) ∈ C := ⟨refl_right z i, refl_right u o, by
    have hci : c ≠ i := fun h => hc_not_zi (h ▸ refl_right z i)
    rw [line_comm]; exact mem_line_right_of_mem hc_io hci.symm⟩
  have hKj : (j, i) ∈ K := ⟨hj_uo, refl_right z i, by
    have hkj : k ≠ j := fun h => hk_not_uo (h ▸ hj_uo)
    exact mem_line_left_of_mem' hk_ij hkj⟩
  have hKu : (u, u) ∈ K := centralProjRel_self_of_mem_inter ⟨refl_left u o, hu_zi⟩
  have hKo : (o, z) ∈ K := ⟨refl_right u o, refl_left z i, by
    have hko : k ≠ o := fun h => hk_not_uo (h ▸ refl_right u o)
    exact mem_line_left_of_mem' hk_zo hko⟩
  have hPz : (z, i) ∈ P := ⟨j, hCz, hKj⟩
  have hPu : (u, u) ∈ P := ⟨u, hCu, hKu⟩
  have hPi : (i, z) ∈ P := ⟨o, hCi, hKo⟩
  refine ⟨P, hP, hPz, hPu, hPi, ?_⟩
  intro v w hv_zi hPap hPvw
  have hq_v : IsProjQuad z v u i := hPap.1
  have hq_w : IsProjQuad z w u i :=
    ⟨ht, hline_zu ▸ (hP.rng_eq_line hzi hPi hPz ▸ ⟨(v, w), hPvw, rfl⟩)⟩
  -- Degenerate cases `v ∈ {z, u, i}`.
  by_cases hvz : v = z
  · subst hvz
    have hwi : w = i := hP.1.1 v w i hPvw hPz
    rw [hwi, (inftyProscalar_eq_proportion hPS ht).symm,
        (zeroProscalar_eq_proportion hPS ht).symm, proportionInv_zero]
  by_cases hvu : v = u
  · subst hvu
    have hwu : w = v := hP.1.1 v w v hPvw hPu
    rw [hwu, (oneProscalar_eq_proportion hPS ht).symm,
        oneProscalar_eq_proportion hPS ht, proportionInv_proportion hPS hq_v hvz hui]
  by_cases hvi : v = i
  · subst hvi
    have hwz : w = z := hP.1.1 v w z hPvw hPi
    rw [hwz, (zeroProscalar_eq_proportion hPS ht).symm,
        (inftyProscalar_eq_proportion hPS ht).symm, proportionInv_infty hPS]
  -- Non-degenerate case: `v ∉ {z, u, i}`.
  rcases hPvw with ⟨x, hCvx, hKxw⟩
  have hx_uo : x ∈ line u o := hC_rng ▸ ⟨(v, x), hCvx, rfl⟩
  have hw_zi : w ∈ line z i := hK_rng ▸ ⟨(x, w), hKxw, rfl⟩
  have hxj : x ≠ j := fun h => hvz (hC.props.1.2 v z j (h ▸ hCvx) hCz)
  have hxu : x ≠ u := fun h => by rw [h] at hCvx; exact hvu (hC.props.1.2 v u u hCvx hCu)
  have hxo : x ≠ o := fun h => by rw [h] at hCvx; exact hvi (hC.props.1.2 v i o hCvx hCi)
  have hwz : w ≠ z := fun h => by rw [h] at hKxw; exact hxo (hK.props.1.2 x o z hKxw hKo)
  have hwi : w ≠ i := fun h => by rw [h] at hKxw; exact hxj (hK.props.1.2 x j i hKxw hKj)
  -- `X` is 4-long since `proportion z v u i ∉ {0, 1, ∞}`.
  have hα_fin : proportion z v u i ∈ finiteProscalarSet X :=
    ⟨⟨z, v, u, i, hPap, rfl⟩, mt (proportion_eq_inftyProscalar_iff hPS hq_v).mp hvi⟩
  have hα_ne0 : proportion z v u i ≠ zeroProscalar X :=
    mt (proportion_eq_zeroProscalar_iff hPS hq_v).mp hvz
  have hα_ne1 : proportion z v u i ≠ oneProscalar X :=
    mt (proportion_eq_oneProscalar_iff hPS hq_v).mp hvu
  have h4 : IsLong X 4 :=
    isLong_four_of_exists_finiteProscalar_ne_zero_ne_one hPS
      ⟨⟨proportion z v u i, hα_fin⟩, hα_ne0, hα_ne1⟩
  -- Take a hyperplane `H ⊇ line i j` with `z ∉ H`, and set `A = Set.univ \ H`.
  have hz_not_ij : z ∉ line i j := fun hz_ij =>
    hj_not_zi (line_eq_of_mem hz_ij (refl_left i j) hzi ▸ refl_right i j)
  obtain ⟨H, hH, hij_H, hz_not_H⟩ := exists_hyperplane_containing_line_not_mem hPS hij hz_not_ij
  set A : Set X := Set.univ \ H
  have ⟨hPC, hAffSp⟩ := isProjectiveCompletion_and_isAffineSpace_sdiff_hyperplane hPS h4 hH
  have hTh : IsThalesian A :=
    isThalesian_of_exists_finiteProscalar_ne_zero_ne_one hPC hAffSp
      ⟨⟨proportion z v u i, hα_fin⟩, hα_ne0, hα_ne1⟩
  -- `P₀ ∩ H = line i j`, so every point of `P₀ \ line i j` lies in `A`.
  have hP₀_inter_H : P₀ ∩ H = line i j := by
    have hflat : IsFlat (P₀ ∩ H) :=
      fun a ha b hb _ t => ⟨hP₀.1 a ha.1 b hb.1 t, hH.1 a ha.2 b hb.2 t⟩
    have hsub : line i j ⊆ P₀ ∩ H := fun t ht => ⟨hij_sub ht, hij_H ht⟩
    have hlt : rank (P₀ ∩ H) < 3 := by
      by_contra hge; push Not at hge
      have hEq_rk : rank (P₀ ∩ H) = rank P₀ :=
        le_antisymm (rank_mono Set.inter_subset_left) (hP₀.2 ▸ hge)
      have hEq := hPS.isRanked _ _ hflat hP₀.1 Set.inter_subset_left hEq_rk
        (by rw [hEq_rk, hP₀.2]; exact Cardinal.natCast_lt_aleph0)
      exact hz_not_H (hEq ▸ hzi_sub (refl_left z i)).2
    have hrk : rank (P₀ ∩ H) = 2 := by
      have h2 : (2 : Cardinal.{u}) ≤ rank (P₀ ∩ H) := by
        rw [← ((isLine_iff_isFlat_and_rank_eq_two (line i j)).mp ⟨i, j, hij, rfl⟩).2]
        exact rank_mono hsub
      exact cardinal_eq_nat_of_le_of_lt (n := 2) (by simpa using h2) (by simpa using hlt)
    exact (hPS.isRanked _ _ (isFlat_line i j) hflat hsub
      (by rw [((isLine_iff_isFlat_and_rank_eq_two (line i j)).mp ⟨i, j, hij, rfl⟩).2, hrk])
      (by rw [((isLine_iff_isFlat_and_rank_eq_two (line i j)).mp ⟨i, j, hij, rfl⟩).2]
          exact Cardinal.natCast_lt_aleph0)).symm
  have mem_A : ∀ t ∈ P₀, t ∉ line i j → t ∈ A := fun t htP htij =>
    ⟨trivial, fun htH => htij (hP₀_inter_H ▸ ⟨htP, htH⟩)⟩
  have not_ij_of_zi : ∀ t ∈ line z i, t ≠ i → t ∉ line i j := fun t ht hti ht_ij =>
    hj_not_zi (line_eq_of_mem (refl_right z i) ht hti.symm ▸
      line_eq_of_mem (refl_left i j) ht_ij hti.symm ▸ refl_right i j)
  have not_ij_of_uo : ∀ t ∈ line u o, t ≠ j → t ∉ line i j := fun t ht htj ht_ij =>
    not_ij_of_zi u hu_zi hui (line_eq_of_mem (refl_right i j) ht_ij htj.symm ▸
      line_eq_of_mem hj_uo ht htj.symm ▸ refl_left u o)
  have hc_not_ij : c ∉ line i j := fun hc_ij => by
    have hci : c ≠ i := fun h => hc_not_zi (h ▸ refl_right z i)
    exact not_ij_of_uo o (refl_right u o) hjo.symm
      (line_eq_of_mem (refl_left i j) hc_ij hci.symm ▸ mem_line_right_of_mem hc_io hci.symm)
  set zA : A := ⟨z, mem_A z (hzi_sub (refl_left z i)) hz_not_ij⟩
  set uA : A := ⟨u, mem_A u (hzi_sub hu_zi) (not_ij_of_zi u hu_zi hui)⟩
  set vA : A := ⟨v, mem_A v (hzi_sub hq_v.mem_line_zi) (not_ij_of_zi v hq_v.mem_line_zi hvi)⟩
  set oA : A := ⟨o, mem_A o ho_P₀ (not_ij_of_uo o (refl_right u o) hjo.symm)⟩
  set cA : A := ⟨c, mem_A c (hzj_sub hc_zj) hc_not_ij⟩
  set xA : A := ⟨x, mem_A x (huo_sub hx_uo) (not_ij_of_uo x hx_uo hxj)⟩
  have hi_not_A : i ∉ A := fun h => h.2 (hij_H (refl_left i j))
  have hj_not_A : j ∉ A := fun h => h.2 (hij_H (refl_right i j))
  -- `K` maps `(o, u, x, j) ↦ (z, u, w, i)` and `C` maps `(i, u, v, z) ↦ (o, u, x, j)`.
  have hq_ouxj : IsProjQuad o u x j := by
    have ht_oxj : IsCollinearTriple o x j :=
      isCollinearTriple_iff_mem_line.mpr ⟨hxo.symm, hjo.symm, hxj, by
        rw [line_eq_of_mem (refl_right u o) hx_uo hxo.symm]; exact hj_uo⟩
    exact ⟨ht_oxj, line_eq_of_mem (refl_right u o) hx_uo hxo.symm ▸ refl_left u o⟩
  have hq_iuvz : IsProjQuad i u v z := by
    have ht_ivz : IsCollinearTriple i v z :=
      isCollinearTriple_iff_mem_line.mpr ⟨Ne.symm hvi, hzi.symm, hvz, by
        rw [line_eq_of_mem (refl_right z i) hq_v.mem_line_zi (Ne.symm hvi)]; exact refl_left z i⟩
    exact ⟨ht_ivz, line_eq_of_mem (refl_right z i) hq_v.mem_line_zi (Ne.symm hvi) ▸ hu_zi⟩
  have hPap_iuvz : IsPappianQuad i u v z :=
    hPap.perm_four hPS hvz hvu hvi hq_iuvz (by ext t; simp; tauto)
  have hPap_ouxj : IsPappianQuad o u x j :=
    hPap_iuvz.of_projEquiv hPS
      ⟨C, hC.isLinePerspectivity.isLineProjectivity, hCi, hCu, hCvx, hCz⟩ hq_ouxj
  have hβ_fin : proportion o u x j ∈ finiteProscalarSet X :=
    ⟨⟨o, u, x, j, hPap_ouxj, rfl⟩, mt
    (proportion_eq_inftyProscalar_iff hPS hq_ouxj).mp (Ne.symm hju)⟩
  -- Work in the `Scalar A`-module `FunVector A`.
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have hall : ∀ a b : A, IsFunVector (vec a b) := fun a b =>
    ((isThalesian_vectors_tfae hAffSp).out 1 2 rfl rfl).mp hTh (vec a b) ⟨a, b, rfl⟩
  let V : A → A → FunVector A := fun a b => ⟨vec a b, hall a b⟩
  have hV_add : ∀ a b d : A, V a b + V b d = V a d := fun a b d =>
    Subtype.ext (vecAdd_vec hAffSp (hall a b) (hall b d))
  have hV_sub : ∀ a b d : A, V a d - V a b = V b d := fun a b d => by
    rw [sub_eq_iff_eq_add, add_comm, hV_add]
  have hV_eq_zero : ∀ a b : A, V a b = 0 → a = b := fun a b h => by
    have hmem : (a, b) ∈ (V a b).1 := mem_vec_self hAffSp a b
    rw [h] at hmem; exact hmem
  -- Parallelogram `zA uA oA cA`: `V zA cA = V uA oA`.
  have hzc_ne : zA ≠ cA := fun h =>
    hc_not_zi ((show z = c from congrArg Subtype.val h) ▸ refl_left z i)
  have hco_ne : cA ≠ oA := fun h =>
    hc_not_uo ((show c = o from congrArg Subtype.val h) ▸ refl_right u o)
  have hzuA : zA ≠ uA := Subtype.coe_ne_coe.mp hzu
  have huoA : uA ≠ oA := Subtype.coe_ne_coe.mp huo
  have hpar_of_H : ∀ {a₁ a₂ b₁ b₂ : A} {hpt : X}, hpt ∉ A →
      a₁ ≠ a₂ → b₁ ≠ b₂ → a₁.1 ∈ P₀ → a₂.1 ∈ P₀ → b₁.1 ∈ P₀ → b₂.1 ∈ P₀ →
      hpt ∈ line a₁.1 a₂.1 → hpt ∈ line b₁.1 b₂.1 → IsParallel (line a₁ a₂) (line b₁ b₂) := by
    intro a₁ a₂ b₁ b₂ hpt hhpt ha₁₂ hb₁₂ ha₁P ha₂P hb₁P hb₂P h1 h2
    set PA : Set A := (Subtype.val : A → X) ⁻¹' P₀
    have hPA : IsPlane PA :=
      (isNormalCompletion_of_isLong_three hPC hAffSp.isLong_three).2 P₀ hP₀ (fun hsub => by
        have hzH : z ∈ flatHull (Set.univ \ A) := hsub (hzi_sub (refl_left z i))
        have hSdiff : (Set.univ : Set X) \ A = H := by ext t; simp [A]
        rw [hSdiff, flatHull_eq_self hH.1] at hzH; exact hz_not_H hzH)
    rw [isParallel_lines_iff hAffSp.isKRanked_three ⟨a₁, a₂, ha₁₂, rfl⟩ ⟨b₁, b₂, hb₁₂, rfl⟩]
    refine ⟨hPA.2 ▸ rank_mono (Set.union_subset (hPA.1 a₁ ha₁P a₂ ha₂P)
      (hPA.1 b₁ hb₁P b₂ hb₂P)), ?_⟩
    by_cases hEq : line a₁ a₂ = line b₁ b₂
    · exact Or.inl hEq
    · refine Or.inr ?_
      ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hta, htb⟩
      rw [line_subliner_eq_preimage] at hta htb
      simp only [Set.mem_preimage] at hta htb
      have hth : t.1 ≠ hpt := fun h => hhpt (h ▸ t.2)
      have hEq_amb : line a₁.1 a₂.1 = line b₁.1 b₂.1 :=
        (line_eq_of_mem hta h1 hth).symm.trans (line_eq_of_mem htb h2 hth)
      exact hEq (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, hEq_amb])
  have hpar_zc_uo : IsParallel (line zA cA) (line uA oA) :=
    hpar_of_H hj_not_A hzc_ne huoA (hzi_sub (refl_left z i)) (hzj_sub hc_zj)
      (hzi_sub hu_zi) ho_P₀
      (mem_line_right_of_mem hc_zj (Subtype.coe_ne_coe.mpr hzc_ne)) hj_uo
  have hpar_co_zu : IsParallel (line cA oA) (line zA uA) :=
    hpar_of_H hi_not_A hco_ne hzuA (hzj_sub hc_zj) ho_P₀
      (hzi_sub (refl_left z i)) (hzi_sub hu_zi)
      (by rw [line_comm]; exact mem_line_left_of_mem hc_io (Subtype.coe_ne_coe.mpr hco_ne.symm))
      (hline_zu.symm ▸ refl_right z i)
  have hV_zc : V zA cA = V uA oA := by
    have hsp := (lineSubmoduleSpread_isSpread hAffSp hTh).1
    set M₁ := flatSubmodule hAffSp hTh (isFlat_line zA uA)
    set M₂ := flatSubmodule hAffSp hTh (isFlat_line uA oA)
    have hM₁ : M₁ ∈ lineSubmoduleSpread hAffSp hTh := ⟨line zA uA, ⟨zA, uA, hzuA, rfl⟩, rfl⟩
    have hM₂ : M₂ ∈ lineSubmoduleSpread hAffSp hTh := ⟨line uA oA, ⟨uA, oA, huoA, rfl⟩, rfl⟩
    have hM_ne : M₁ ≠ M₂ := fun hEq => by
      have hmem : V uA oA ∈ M₁ := by
        rw [hEq]
        exact (vecSubparallelFlat_iff_exists hAffSp ⟨uA, oA, rfl⟩ (isFlat_line uA oA)).mpr
          ⟨(uA, oA), mem_vec_self hAffSp uA oA, isSubparallel_of_subset subset_rfl⟩
      have hpar : IsSubparallel (line uA oA) (line zA uA) :=
        hmem (uA, oA) (mem_vec_self hAffSp uA oA)
      have hsub : line uA oA ⊆ line zA uA :=
        (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line zA uA)
          ⟨uA, refl_left uA oA, refl_right zA uA⟩).mp hpar
      have ho_zu : oA ∈ line zA uA := hsub (refl_right uA oA)
      rw [line_subliner_eq_preimage, hline_zu] at ho_zu
      exact ho_not_zi ho_zu
    have hdiff_M₁ : V zA uA - V cA oA ∈ M₁ := M₁.sub_mem
      ((vecSubparallelFlat_iff_exists hAffSp ⟨zA, uA, rfl⟩ (isFlat_line zA uA)).mpr
        ⟨(zA, uA), mem_vec_self hAffSp zA uA, isSubparallel_of_subset subset_rfl⟩)
      ((vecSubparallelFlat_iff_exists hAffSp ⟨cA, oA, rfl⟩ (isFlat_line zA uA)).mpr
        ⟨(cA, oA), mem_vec_self hAffSp cA oA, hpar_co_zu.1⟩)
    have hdiff_M₂ : V zA cA - V uA oA ∈ M₂ := M₂.sub_mem
      ((vecSubparallelFlat_iff_exists hAffSp ⟨zA, cA, rfl⟩ (isFlat_line uA oA)).mpr
        ⟨(zA, cA), mem_vec_self hAffSp zA cA, hpar_zc_uo.1⟩)
      ((vecSubparallelFlat_iff_exists hAffSp ⟨uA, oA, rfl⟩ (isFlat_line uA oA)).mpr
        ⟨(uA, oA), mem_vec_self hAffSp uA oA, isSubparallel_of_subset subset_rfl⟩)
    have hEq_diff : V zA cA - V uA oA = V zA uA - V cA oA := by
      have hsum : V zA cA + V cA oA = V zA uA + V uA oA := by rw [hV_add, hV_add]
      rw [sub_eq_sub_iff_add_eq_add, hsum]
    have h0 : V zA cA - V uA oA = 0 := by
      have hmem : V zA cA - V uA oA ∈ M₁ ⊓ M₂ := ⟨hEq_diff.symm ▸ hdiff_M₁, hdiff_M₂⟩
      rw [hsp.2 M₁ hM₁ M₂ hM₂ hM_ne] at hmem
      exact hmem
    exact sub_eq_zero.mp h0
  -- Scalars `α = Ψ_A(proportion z v u i)` and `β = Ψ_A(proportion o u x j)`.
  set α : Scalar A := psiA hPC hAffSp ⟨proportion z v u i, hα_fin⟩
  set β : Scalar A := psiA hPC hAffSp ⟨proportion o u x j, hβ_fin⟩
  have hα_mem : (zA, vA, uA) ∈ α.1 := by
    rw [psiA_eq_portion hPC hAffSp (z := zA) (v := vA) (u := uA) _ hi_not_A
      (mem_proportion_self hPS hq_v)]
    exact mem_portion_self hAffSp ⟨hzuA, (line_subliner_eq_preimage zA uA).symm ▸ hq_v.2⟩
  have hβ_mem : (oA, uA, xA) ∈ β.1 := by
    rw [psiA_eq_portion hPC hAffSp (z := oA) (v := uA) (u := xA) _ hj_not_A
      (mem_proportion_self hPS hq_ouxj)]
    exact mem_portion_self hAffSp ⟨Subtype.coe_ne_coe.mp hxo.symm,
      (line_subliner_eq_preimage oA xA).symm ▸ hq_ouxj.2⟩
  have hβ_ne0 : β ≠ 0 := by
    intro h0
    have hEq := congrArg Subtype.val h0
    rw [psiA_eq_portion hPC hAffSp _ hj_not_A (z := oA) (v := uA) (u := xA)
      (mem_proportion_self hPS hq_ouxj)] at hEq
    exact huo ((portion_eq_zeroScalar_iff hAffSp ⟨Subtype.coe_ne_coe.mp hxo.symm,
      (line_subliner_eq_preimage oA xA).symm ▸ hq_ouxj.2⟩).mp hEq |> congrArg Subtype.val)
  have hV_zv : V zA vA = α • V zA uA :=
    Subtype.ext (scalarVecMul_vec hAffSp α.2 (Or.inr hα_mem)).symm
  have hV_ou : V oA uA = β • V oA xA :=
    Subtype.ext (scalarVecMul_vec hAffSp β.2 (Or.inr hβ_mem)).symm
  have hV_ox : V oA xA = (-β⁻¹) • V uA oA := by
    have hneg : V oA uA = -(V uA oA) := by
      rw [eq_neg_iff_add_eq_zero, hV_add]; exact Subtype.ext (zeroVec_eq_vec hAffSp oA).symm
    have := congrArg (fun f : FunVector A => β⁻¹ • f) hV_ou
    simp only [smul_smul, inv_mul_cancel₀ hβ_ne0, one_smul] at this
    rw [← this, hneg, smul_neg, neg_smul]
  -- `AffEquiv xA uA oA xA vA cA` via horizon center `i ∉ A` gives `V xA vA = (1 - β) • V xA cA`.
  have hAff_x : AffEquiv xA uA oA xA vA cA := by
    refine affEquiv_of_horizon_center hPC hAffSp hi_not_A
      (Subtype.coe_ne_coe.mp hxo) (fun h => hc_not_uo
      ((show x = c from congrArg Subtype.val h) ▸ hx_uo))
      ((line_subliner_eq_preimage xA oA).symm ▸
        (line_eq_of_mem hx_uo (refl_right u o) hxo ▸ refl_left u o))
      ((line_subliner_eq_preimage xA cA).symm ▸ (by
        have hcx : c ≠ x := fun h => hc_not_uo (h ▸ hx_uo)
        have hcv : c ≠ v := fun h => hc_not_zi (h ▸ hq_v.mem_line_zi)
        change v ∈ line x c
        rw [line_comm]
        exact mem_line_right_of_mem hCvx.2.2 hcx))
      (fun hEq => by
        have hc_xo : cA ∈ line xA oA := hEq.symm ▸ refl_right xA cA
        rw [line_subliner_eq_preimage, line_eq_of_mem hx_uo (refl_right u o) hxo] at hc_xo
        exact hc_not_uo hc_xo)
      (line_eq_of_mem hu_zi hq_v.mem_line_zi (Ne.symm hvu) ▸ refl_right z i)
      (mem_line_left_of_mem hc_io (Subtype.coe_ne_coe.mpr hco_ne.symm))
  have h1subβ_mem : (xA, vA, cA) ∈ (1 - β).1 := by
    have hsub : (1 - β).1 = portionSubOne β.1 := by
      have h1 : β + (1 - β) = 1 := add_sub_cancel β 1
      have h2 : thalesianScalarAdd β.1 (portionSubOne β.1) = oneScalar A :=
        thalesianScalarAdd_subOne hAffSp hTh β.2
      have h3 : β + ⟨portionSubOne β.1, β.2.subOne hAffSp⟩ = 1 := Subtype.ext h2
      exact congrArg Subtype.val (add_left_cancel (h1.trans h3.symm))
    rw [hsub, psiA_eq_portion hPC hAffSp (z := oA) (v := uA) (u := xA) _ hj_not_A
        (mem_proportion_self hPS hq_ouxj), portionSubOne_portion]
    exact ⟨⟨fun h => hc_not_uo ((show x = c from congrArg Subtype.val h) ▸ hx_uo),
      (line_subliner_eq_preimage xA cA).symm ▸ (by
        have hcx : c ≠ x := fun h => hc_not_uo (h ▸ hx_uo)
        change v ∈ line x c
        rw [line_comm]
        exact mem_line_right_of_mem hCvx.2.2 hcx)⟩,
      hAff_x.symm hAffSp⟩
  have hV_xv : V xA vA = (1 - β) • V xA cA :=
    Subtype.ext (scalarVecMul_vec hAffSp (1 - β).2 (Or.inr h1subβ_mem)).symm
  -- Expand `V xA vA` and `(1 - β) • V xA cA` in terms of `V zA uA` and `V uA oA`.
  have hV_zx : V zA xA = V zA uA + (1 - β⁻¹) • V uA oA := by
    rw [← hV_add zA uA xA, ← hV_add uA oA xA, hV_ox, sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  have hLHS : V xA vA = (α - 1) • V zA uA + (β⁻¹ - 1) • V uA oA := by
    rw [← hV_sub zA xA vA, hV_zv, hV_zx]
    simp only [sub_smul, one_smul]
    abel
  have hRHS : (1 - β) • V xA cA = (β - 1) • V zA uA + (β⁻¹ - 1) • V uA oA := by
    have hV_xc : V xA cA = -(V zA uA) + β⁻¹ • V uA oA := by
      rw [← hV_sub zA xA cA, hV_zc, hV_zx, sub_smul, one_smul]; abel
    rw [hV_xc, smul_add, smul_neg, smul_smul, sub_mul, one_mul, mul_inv_cancel₀ hβ_ne0]
    have hneg : -((1 - β) • V zA uA) = (β - 1) • V zA uA := by
      rw [← neg_smul, neg_sub]
    rw [hneg]
  have hαβ : α = β := by
    have hEq0 : (α - β) • V zA uA = 0 := by
      have h := hLHS.symm.trans (hV_xv.trans hRHS)
      have h1 : (α - 1) • V zA uA = (β - 1) • V zA uA := add_right_cancel h
      have h2 : ((α - 1) - (β - 1)) • V zA uA = 0 := by rw [sub_smul, h1, sub_self]
      have h3 : (α - 1) - (β - 1) = α - β := by abel
      exact h3 ▸ h2
    by_contra hne
    have hsub_ne : α - β ≠ 0 := sub_ne_zero.mpr hne
    have hzu0 : V zA uA = 0 := by
      have := congrArg (fun f : FunVector A => (α - β)⁻¹ • f) hEq0
      simp only [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul, smul_zero] at this
      exact this
    exact hzuA (hV_eq_zero zA uA hzu0)
  -- Conclude `proportion z w u i = proportionInv (proportion z v u i)`.
  have hprop_eq : proportion z v u i = proportion o u x j :=
    congrArg Subtype.val (psiA_injective hPC hAffSp hαβ)
  have hprop_ouxj : proportion o u x j = proportion z u w i :=
    (proportion_eq_proportion_iff hPS hq_ouxj (hq_w.swap_vu hwz hwi)).mpr
      ⟨K, hK.isLinePerspectivity.isLineProjectivity, hKo, hKu, hKxw, hKj⟩
  have hinv_eq : proportionInv (proportion z w u i) = proportion z v u i := by
    rw [proportionInv_proportion hPS hq_w hwz hwi, ← hprop_ouxj, ← hprop_eq]
  rw [← hinv_eq, proportionInv_inv hPS ⟨z, w, u, i, hq_w, rfl⟩]

/-! ### Theorem 24.8.1 -/

/-- Theorem 24.8.1: For every Pappian line quadruple `z v u i` with `v ∉ {z, i}`,
the quadruples `u v z i`, `z u v i`, and `i u v z` are Pappian, and
`proportion u v z i = 1 - proportion z v u i`,
`proportion z u v i = (proportion z v u i)⁻¹`, and
`proportion i u v z = proportion z v u i`. -/
theorem pappianQuad_transpositions (hPS : IsProjectiveSpace X) {z v u i : X}
    (h : IsPappianQuad z v u i) (hvz : v ≠ z) (hvi : v ≠ i) :
    letI := proscalarField hPS
    IsPappianQuad u v z i ∧ IsPappianQuad z u v i ∧ IsPappianQuad i u v z ∧
    proportion u v z i = proportionSubOne (proportion z v u i) ∧
    proportion z u v i = proportionInv (proportion z v u i) ∧
    proportion i u v z = proportion z v u i := by
  have h_uvzi : IsPappianQuad u v z i := h.swap_zu hPS
  have h_zuvi : IsPappianQuad z u v i := h.swap_vu hPS hvz hvi
  have hq_iuvz : IsProjQuad i u v z := by
    have ht_ivz : IsCollinearTriple i v z :=
      isCollinearTriple_iff_mem_line.mpr ⟨hvi.symm, h.1.ne_zi.symm, hvz, by
        rw [line_eq_of_mem (refl_right z i) h.1.mem_line_zi hvi.symm]; exact refl_left z i⟩
    exact ⟨ht_ivz, line_eq_of_mem (refl_right z i) h.1.mem_line_zi hvi.symm ▸
      (h.1.line_zi_eq_zu ▸ refl_right z u)⟩
  have h_iuvz : IsPappianQuad i u v z := by
    by_cases hvu : v = u
    · subst hvu; exact isPappianQuad_of_mem_triple hPS hq_iuvz.1 (Or.inr (Or.inl rfl))
    · exact h.perm_four hPS hvz hvu hvi hq_iuvz (by ext t; simp; tauto)
  refine ⟨h_uvzi, h_zuvi, h_iuvz, proportionSubOne_proportion.symm,
    (proportionInv_proportion hPS h.1 hvz hvi).symm, ?_⟩
  obtain ⟨P, hP, hPz, hPu, hPi, hPinv⟩ := exists_lineProjectivity_swap_zi_inv hPS h.1.1
  have hv_dom : v ∈ Prod.fst '' P := hP.dom_eq_line h.1.ne_zi hPz hPi ▸ h.1.mem_line_zi
  rcases hv_dom with ⟨⟨v', w⟩, hPvw, rfl⟩
  have hw_zi : w ∈ line z i := hP.rng_eq_line h.1.ne_zi hPi hPz ▸ ⟨(v', w), hPvw, rfl⟩
  have hwz : w ≠ z := fun hEq => hvi (hP.1.2 v' i z (hEq ▸ hPvw) hPi)
  have hwi : w ≠ i := fun hEq => hvz (hP.1.2 v' z i (hEq ▸ hPvw) hPz)
  have hq_zwui : IsProjQuad z w u i := ⟨h.1.1, h.1.line_zi_eq_zu ▸ hw_zi⟩
  have h1 : proportion i u v' z = proportion z u w i :=
    (proportion_eq_proportion_iff hPS hq_iuvz (hq_zwui.swap_vu hwz hwi)).mpr
      ⟨P, hP, hPi, hPu, hPvw, hPz⟩
  rw [h1, ← proportionInv_proportion hPS hq_zwui hwz hwi,
      hPinv v' w h.1.mem_line_zi h hPvw,
      proportionInv_inv hPS ⟨z, v', u, i, h.1, rfl⟩]

/-! ### Lemma 24.8.5 and Corollary 24.8.6 -/

/-- Lemma 24.8.5: In any field `F`, for `λ ∉ {0, 1}`, `(1 - λ⁻¹)⁻¹ = 1 - (1 - λ)⁻¹`. -/
lemma field_inv_one_sub_inv {F : Type*} [Field F] {lam : F} (h0 : lam ≠ 0) (h1 : lam ≠ 1) :
    (1 - lam⁻¹)⁻¹ = 1 - (1 - lam)⁻¹ := by
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
  have h1inv : 1 - lam⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => h1 (inv_eq_one.mp h.symm))
  field_simp [h0, h1lam, h1inv]
  ring

/-- Helper: packaging a 4-element Pappian quadruple's proportion as a `FiniteProscalar X`. -/
private def finProscalarOfQuad (hPS : IsProjectiveSpace X) {a b c d : X}
    (h : IsPappianQuad a b c d) (hbd : b ≠ d) : FiniteProscalar X :=
  ⟨proportion a b c d, ⟨⟨a, b, c, d, h, rfl⟩,
    mt (proportion_eq_inftyProscalar_iff hPS h.1).mp hbd⟩⟩

/-- Corollary 24.8.6: The 24 permutations of a 4-element Pappian line quadruple `a b c d`
yield the 6 proscalars `λ, λ⁻¹, 1 - λ, 1 - λ⁻¹, (1 - λ⁻¹)⁻¹, (1 - λ)⁻¹` in `𝔽_X`. -/
theorem pappianQuad_24_permutations (hPS : IsProjectiveSpace X) {a b c d : X}
    (h : IsPappianQuad a b c d) (hab : a ≠ b) (hbc : b ≠ c) (hbd : b ≠ d) :
    letI := proscalarField hPS
    let lam : FiniteProscalar X := finProscalarOfQuad hPS h hbd
    -- Orbit 1 (`λ`): `abcd, badc, cdab, dcba`
    (proportion a b c d = lam.1 ∧ proportion b a d c = lam.1 ∧
     proportion c d a b = lam.1 ∧ proportion d c b a = lam.1) ∧
    -- Orbit 2 (`λ⁻¹`): `acbd, bdac, cadb, dbca`
    (proportion a c b d = (lam⁻¹).1 ∧ proportion b d a c = (lam⁻¹).1 ∧
     proportion c a d b = (lam⁻¹).1 ∧ proportion d b c a = (lam⁻¹).1) ∧
    -- Orbit 3 (`1 - λ`): `cbad, dabc, adcb, bcda`
    (proportion c b a d = (1 - lam).1 ∧ proportion d a b c = (1 - lam).1 ∧
     proportion a d c b = (1 - lam).1 ∧ proportion b c d a = (1 - lam).1) ∧
    -- Orbit 4 (`1 - λ⁻¹`): `bcad, adbc, dacb, cbda`
    (proportion b c a d = (1 - lam⁻¹).1 ∧ proportion a d b c = (1 - lam⁻¹).1 ∧
     proportion d a c b = (1 - lam⁻¹).1 ∧ proportion c b d a = (1 - lam⁻¹).1) ∧
    -- Orbit 5 (`(1 - λ⁻¹)⁻¹`): `bacd, abdc, dcab, cdba`
    (proportion b a c d = ((1 - lam⁻¹)⁻¹).1 ∧ proportion a b d c = ((1 - lam⁻¹)⁻¹).1 ∧
     proportion d c a b = ((1 - lam⁻¹)⁻¹).1 ∧ proportion c d b a = ((1 - lam⁻¹)⁻¹).1) ∧
    -- Orbit 6 (`(1 - λ)⁻¹`): `cabd, dbac, acdb, bdca`
    (proportion c a b d = ((1 - lam)⁻¹).1 ∧ proportion d b a c = ((1 - lam)⁻¹).1 ∧
     proportion a c d b = ((1 - lam)⁻¹).1 ∧ proportion b d c a = ((1 - lam)⁻¹).1) := by
  let := proscalarField hPS
  have h1sub : ∀ (x : FiniteProscalar X), (1 - x).1 = proportionSubOne x.1 := fun x =>
    congrArg Subtype.val (proscalarField_one_sub hPS x)
  have hinv : ∀ (x : FiniteProscalar X), x.1 ≠ zeroProscalar X →
      (x⁻¹).1 = proportionInv x.1 := fun x hx0 => by
    change (finiteProscalarInv hPS x).1 = proportionInv x.1
    simp [finiteProscalarInv, hx0]
  have h_sub : ∀ {x y z w : X}, IsPappianQuad x y z w →
      proportion z y x w = proportionSubOne (proportion x y z w) := fun _ =>
    proportionSubOne_proportion.symm
  have h_inv : ∀ {x y z w : X}, IsPappianQuad x y z w → y ≠ x → y ≠ w →
      proportion x z y w = proportionInv (proportion x y z w) := fun hq hyx hyw =>
    (proportionInv_proportion hPS hq.1 hyx hyw).symm
  have h_rev : ∀ {x y z w : X}, IsPappianQuad x y z w → y ≠ x → y ≠ w →
      proportion w z y x = proportion x y z w := fun hq hyx hyw =>
    (pappianQuad_transpositions hPS hq hyx hyw).2.2.2.2.2
  have h_v4 : ∀ {x y z w : X}, IsPappianQuad x y z w → y ≠ x → y ≠ z → y ≠ w →
      proportion y x w z = proportion x y z w ∧
      proportion z w x y = proportion x y z w ∧
      proportion w z y x = proportion x y z w := by
    intro x y z w hq hyx hyz hyw
    have h1 := pappianQuad_transpositions hPS hq hyx hyw
    have h_wz : proportion w z y x = proportion x y z w := h1.2.2.2.2.2
    have h_zw : proportion z w x y = proportion x y z w := by
      have hA : proportion y z w x = proportionSubOne (proportion w z y x) :=
        h_sub h1.2.2.1
      have h_yzwx_pap : IsPappianQuad y z w x := h1.2.2.1.swap_zu hPS
      have hB : proportion x w z y = proportion y z w x :=
        h_rev h_yzwx_pap hyz.symm hq.1.ne_zu.symm
      have h_xwzy_pap : IsPappianQuad x w z y :=
        (pappianQuad_transpositions hPS h_yzwx_pap hyz.symm hq.1.ne_zu.symm).2.2.1
      have hC : proportion z w x y = proportionSubOne (proportion x w z y) :=
        h_sub h_xwzy_pap
      rw [hC, hB, hA, proportionSubOne_subOne, h_wz]
    have h_yx : proportion y x w z = proportion x y z w := by
      -- Apply `h_rev` to `z w x y`!
      have h_zwxy_pap : IsPappianQuad z w x y := by
        have h_yzwx_pap : IsPappianQuad y z w x := h1.2.2.1.swap_zu hPS
        have h_xwzy_pap : IsPappianQuad x w z y :=
          (pappianQuad_transpositions hPS h_yzwx_pap hyz.symm hq.1.ne_zu.symm).2.2.1
        exact h_xwzy_pap.swap_zu hPS
      exact (h_rev h_zwxy_pap hq.1.ne_ui.symm hyw.symm).trans h_zw
    exact ⟨h_yx, h_zw, h_wz⟩
  set lam : FiniteProscalar X := finProscalarOfQuad hPS h hbd
  have hlam0 : lam.1 ≠ zeroProscalar X :=
    mt (proportion_eq_zeroProscalar_iff hPS h.1).mp hab.symm
  have hlam1 : lam.1 ≠ oneProscalar X :=
    mt (proportion_eq_oneProscalar_iff hPS h.1).mp hbc
  have hlam0' : lam ≠ 0 := fun hEq => hlam0 (congrArg Subtype.val hEq)
  have hlam1' : lam ≠ 1 := fun hEq => hlam1 (congrArg Subtype.val hEq)
  have h1sub_ne0 : (1 - lam).1 ≠ zeroProscalar X := fun h0 =>
    hlam1' (sub_eq_zero.mp (Subtype.ext h0)).symm
  have h1subInv_ne0 : (1 - lam⁻¹).1 ≠ zeroProscalar X := fun h0 =>
    hlam1' (inv_eq_one.mp (sub_eq_zero.mp (Subtype.ext h0)).symm)
  -- Orbit 1 (`λ`): `a b c d`
  have ho1 := h_v4 h hab.symm hbc hbd
  -- Orbit 2 (`λ⁻¹`): `a c b d`
  have h_acbd : IsPappianQuad a c b d := h.swap_vu hPS hab.symm hbd
  have h_acbd_eq : proportion a c b d = (lam⁻¹).1 :=
    (h_inv h hab.symm hbd).trans (hinv lam hlam0).symm
  have ho2 := h_v4 h_acbd h.1.ne_zu.symm hbc.symm h.1.ne_ui
  -- Orbit 3 (`1 - λ`): `c b a d`
  have h_cbad : IsPappianQuad c b a d := h.swap_zu hPS
  have h_cbad_eq : proportion c b a d = (1 - lam).1 :=
    (h_sub h).trans (h1sub lam).symm
  have ho3 := h_v4 h_cbad hbc hab.symm hbd
  -- Orbit 4 (`1 - λ⁻¹`): `b c a d`
  have h_bcad : IsPappianQuad b c a d := h_acbd.swap_zu hPS
  have h_bcad_eq : proportion b c a d = (1 - lam⁻¹).1 := by
    rw [h_sub h_acbd, h_acbd_eq, ← h1sub lam⁻¹]
  have ho4 := h_v4 h_bcad hbc.symm h.1.ne_zu.symm h.1.ne_ui
  -- Orbit 5 (`(1 - λ⁻¹)⁻¹`): `b a c d`
  have h_bacd : IsPappianQuad b a c d := h_bcad.swap_vu hPS hbc.symm h.1.ne_ui
  have h_bacd_eq : proportion b a c d = ((1 - lam⁻¹)⁻¹).1 := by
    rw [h_inv h_bcad hbc.symm h.1.ne_ui, h_bcad_eq, ← hinv (1 - lam⁻¹) h1subInv_ne0]
  have ho5 := h_v4 h_bacd hab h.1.ne_zu h.1.ne_zi
  -- Orbit 6 (`(1 - λ)⁻¹`): `c a b d`
  have h_cabd : IsPappianQuad c a b d := h_cbad.swap_vu hPS hbc hbd
  have h_cabd_eq : proportion c a b d = ((1 - lam)⁻¹).1 := by
    rw [h_inv h_cbad hbc hbd, h_cbad_eq, ← hinv (1 - lam) h1sub_ne0]
  have ho6 := h_v4 h_cabd h.1.ne_zu hab h.1.ne_zi
  exact ⟨⟨rfl, ho1.1, ho1.2.1, ho1.2.2⟩,
    ⟨h_acbd_eq, ho2.2.1.trans h_acbd_eq, ho2.1.trans h_acbd_eq, ho2.2.2.trans h_acbd_eq⟩,
    ⟨h_cbad_eq, ho3.2.2.trans h_cbad_eq, ho3.2.1.trans h_cbad_eq, ho3.1.trans h_cbad_eq⟩,
    ⟨h_bcad_eq, ho4.2.1.trans h_bcad_eq, ho4.2.2.trans h_bcad_eq, ho4.1.trans h_bcad_eq⟩,
    ⟨h_bacd_eq, ho5.1.trans h_bacd_eq, ho5.2.2.trans h_bacd_eq, ho5.2.1.trans h_bacd_eq⟩,
    ⟨h_cabd_eq, ho6.2.2.trans h_cabd_eq, ho6.1.trans h_cabd_eq, ho6.2.1.trans h_cabd_eq⟩⟩

end Liner
