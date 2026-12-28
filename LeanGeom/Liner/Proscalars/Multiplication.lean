import LeanGeom.Liner.Proscalars.Proportions

/-!
# Multiplication of Proportions and Proscalars (Chapter 24, §24.5)

Formalizes multiplication of nonzero finite proportions and proscalars,
the commutative group `NonzeroFiniteProscalar X` (`𝔽_X^*`), and its extensions
to `FiniteProscalar X` (`𝔽_X`) and `Proscalar X` (`𝔽̄_X`)
(Theorem 24.5.1, Corollary 24.5.2).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### §24.5. Multiplication of proportions and proscalars -/

/-- Theorem 24.5.1: Multiplication of nonzero finite proportions. -/
def proportionMul (α β : Set (X × X × X × X)) : Set (X × X × X × X) :=
  {q | ∃ b : X, (q.1, q.2.1, b, q.2.2.2) ∈ α ∧ (q.1, b, q.2.2.1, q.2.2.2) ∈ β}

/-- Theorem 24.5.1(1): `(proportion z a b i) · (proportion z b u i) = proportion z a u i`
whenever one of the factors is a proscalar. -/
theorem proportionMul_eq_proportion (hPS : IsProjectiveSpace X)
    {α β : Set (X × X × X × X)}
    (hα : α ∈ nonzeroFiniteProportionSet X) (hβ : β ∈ nonzeroFiniteProportionSet X)
    (hPro : IsProscalar α ∨ IsProscalar β) {z a b u i : X}
    (hab : (z, a, b, i) ∈ α) (hbu : (z, b, u, i) ∈ β) :
    proportionMul α β = proportion z a u i := by
  have hq1 : IsProjQuad z a b i := hα.1.isProjQuad_of_mem hab
  have hq2 : IsProjQuad z b u i := hβ.1.isProjQuad_of_mem hbu
  have hα_eq : proportion z a b i = α := hα.1.proportion_eq_of_mem hPS hab
  have hβ_eq : proportion z b u i = β := hβ.1.proportion_eq_of_mem hPS hbu
  have hPap : IsPappianQuad z a b i ∨ IsPappianQuad z b u i :=
    hPro.imp (fun h => h.isPappianQuad_of_mem hPS hab) (fun h => h.isPappianQuad_of_mem hPS hbu)
  ext ⟨o, x, e, j⟩
  constructor
  · rintro ⟨y, hoxy, hoye⟩
    have hq3 : IsProjQuad o x y j := hα.1.isProjQuad_of_mem hoxy
    have hq4 : IsProjQuad o y e j := hβ.1.isProjQuad_of_mem hoye
    have heq1 : ProjEquiv z a b i o x y j :=
      ((proportion_eq_proportion_iff hPS hq1 hq3).mp
        (hα_eq.trans (hα.1.proportion_eq_of_mem hPS hoxy).symm))
    have heq2 : ProjEquiv z b u i o y e j :=
      ((proportion_eq_proportion_iff hPS hq2 hq4).mp
        (hβ_eq.trans (hβ.1.proportion_eq_of_mem hPS hoye).symm))
    have ⟨_, hq_oxej, heq⟩ := projEquiv_trans_mid hPS hq1 hq2 hq3 hq4 heq1 heq2 hPap
    exact ⟨hq_oxej, heq.symm⟩
  · rintro ⟨hq_oxej, ⟨P, hP, h1, h2, h3, h4⟩⟩
    have hb_rng : b ∈ Prod.snd '' P := by
      rw [hP.rng_eq_line hq2.ne_zu h1 h3]
      exact hq2.2
    rcases hb_rng with ⟨⟨y, b'⟩, hyb, rfl⟩
    have hy_oe : y ∈ line o e := hP.dom_eq_line hq_oxej.ne_zu h1 h3 ▸ ⟨(y, b'), hyb, rfl⟩
    have hoy : o ≠ y := fun hEq => hq1.ne_zu (hP.1.1 o z b' h1 (hEq ▸ hyb))
    have hyj : y ≠ j := fun hEq => hq1.ne_ui (hP.1.1 y b' i hyb (hEq ▸ h4))
    have hline_oy : line o y = line o e := line_eq_of_mem (refl_left o e) hy_oe hoy
    have hq3 : IsProjQuad o x y j := by
      refine ⟨isCollinearTriple_iff_mem_line.mpr ⟨hoy, hq_oxej.ne_zi, hyj, ?_⟩, ?_⟩
      · rw [hline_oy]; exact hq_oxej.i_mem_line_zu
      · rw [hline_oy]; exact hq_oxej.2
    have hq4 : IsProjQuad o y e j := ⟨hq_oxej.1, hy_oe⟩
    refine ⟨y, ?_, ?_⟩
    · rw [← hα_eq]; exact ⟨hq3, ⟨P, hP, h1, h2, hyb, h4⟩⟩
    · rw [← hβ_eq]; exact ⟨hq4, ⟨P, hP, h1, hyb, h3, h4⟩⟩

/-- Theorem 24.5.1 (closure in `nonzeroFiniteProportionSet`). -/
theorem proportionMul_mem_nonzeroFiniteProportionSet (hPS : IsProjectiveSpace X)
    {α β : Set (X × X × X × X)}
    (hα : α ∈ nonzeroFiniteProportionSet X) (hβ : β ∈ nonzeroFiniteProportionSet X)
    (hPro : IsProscalar α ∨ IsProscalar β) :
    proportionMul α β ∈ nonzeroFiniteProportionSet X := by
  obtain ⟨z, b, u, i, hq2, hβ_eq⟩ := hβ.1
  have hbz : b ≠ z := by
    intro hEq
    exact hβ.2 (Or.inl (hβ_eq.trans ((proportion_eq_zeroProscalar_iff hPS hq2).mpr hEq)))
  have hbi : b ≠ i := by
    intro hEq
    exact hβ.2 (Or.inr (hβ_eq.trans ((proportion_eq_inftyProscalar_iff hPS hq2).mpr hEq)))
  have ht_zbi : IsCollinearTriple z b i := (hq2.swap_vu hbz hbi).1
  obtain ⟨a, ha_zb, hab_mem⟩ := exists_mem_proportion hPS ht_zbi hα.1
  have hq1 : IsProjQuad z a b i := ⟨ht_zbi, ha_zb⟩
  have hbu_mem : (z, b, u, i) ∈ β := hβ_eq ▸ mem_proportion_self hPS hq2
  rw [proportionMul_eq_proportion hPS hα hβ hPro hab_mem hbu_mem]
  have ha_zu : a ∈ line z u := by
    rw [← hq2.line_zi_eq_zu]
    exact hq1.mem_line_zi
  have hq3 : IsProjQuad z a u i := ⟨hq2.1, ha_zu⟩
  refine ⟨⟨z, a, u, i, hq3, rfl⟩, ?_⟩
  have haz : a ≠ z := by
    intro hEq
    have hα0 : α = zeroProscalar X :=
      (hα.1.proportion_eq_of_mem hPS hab_mem).symm.trans
        ((proportion_eq_zeroProscalar_iff hPS hq1).mpr hEq)
    exact hα.2 (Or.inl hα0)
  have hai : a ≠ i := by
    intro hEq
    have hαInf : α = inftyProscalar X :=
      (hα.1.proportion_eq_of_mem hPS hab_mem).symm.trans
        ((proportion_eq_inftyProscalar_iff hPS hq1).mpr hEq)
    exact hα.2 (Or.inr hαInf)
  rintro (h0 | hInf)
  · exact haz ((proportion_eq_zeroProscalar_iff hPS hq3).mp h0)
  · exact hai ((proportion_eq_inftyProscalar_iff hPS hq3).mp hInf)

/-- Theorem 24.5.1(2): `1 · α = α` and `α · 1 = α`. -/
theorem oneProscalar_proportionMul (hPS : IsProjectiveSpace X)
    {α : Set (X × X × X × X)} (hα : α ∈ nonzeroFiniteProportionSet X) :
    proportionMul (oneProscalar X) α = α := by
  obtain ⟨z, b, u, i, hq, hα_eq⟩ := hα.1
  have hbz : b ≠ z := fun hEq =>
    hα.2 (Or.inl (hα_eq.trans ((proportion_eq_zeroProscalar_iff hPS hq).mpr hEq)))
  have hbi : b ≠ i := fun hEq =>
    hα.2 (Or.inr (hα_eq.trans ((proportion_eq_inftyProscalar_iff hPS hq).mpr hEq)))
  have h1_mem : oneProscalar X ∈ nonzeroFiniteProportionSet X :=
    ⟨(oneProscalar_isProscalar hPS).isProportion, by
      rintro (h | h)
      · exact (zeroProscalar_ne_oneProscalar hPS).symm h
      · exact oneProscalar_ne_inftyProscalar hPS h⟩
  have hbb : (z, b, b, i) ∈ oneProscalar X := ⟨⟨(hq.swap_vu hbz hbi).1, refl_right z b⟩, rfl⟩
  have hbu : (z, b, u, i) ∈ α := hα_eq ▸ mem_proportion_self hPS hq
  rw [proportionMul_eq_proportion hPS h1_mem hα (Or.inl (oneProscalar_isProscalar hPS)) hbb hbu,
      hα_eq]

theorem proportionMul_oneProscalar (hPS : IsProjectiveSpace X)
    {α : Set (X × X × X × X)} (hα : α ∈ nonzeroFiniteProportionSet X) :
    proportionMul α (oneProscalar X) = α := by
  obtain ⟨z, b, u, i, hq, hα_eq⟩ := hα.1
  have h1_mem : oneProscalar X ∈ nonzeroFiniteProportionSet X :=
    ⟨(oneProscalar_isProscalar hPS).isProportion, by
      rintro (h | h)
      · exact (zeroProscalar_ne_oneProscalar hPS).symm h
      · exact oneProscalar_ne_inftyProscalar hPS h⟩
  have hbu : (z, b, u, i) ∈ α := hα_eq ▸ mem_proportion_self hPS hq
  have huu : (z, u, u, i) ∈ oneProscalar X := ⟨⟨hq.1, refl_right z u⟩, rfl⟩
  rw [proportionMul_eq_proportion hPS hα h1_mem (Or.inr (oneProscalar_isProscalar hPS)) hbu huu,
      hα_eq]

/-- Helper: in a projective space, there exists a triangle `z, i, j`. -/
private lemma exists_triangle_of_isProjectiveSpace (hPS : IsProjectiveSpace X) :
    ∃ z i j : X, z ≠ i ∧ j ∉ line z i := by
  obtain ⟨Λ, hΛ, _, j, _, hjΛ⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hPS.three_le_rank
  obtain ⟨z, hz, i, hi, hzi⟩ := hΛ.exists_two_ne
  rw [← hΛ.line_eq hz hi hzi] at hjΛ
  exact ⟨z, i, j, hzi, hjΛ⟩

/-- Theorem 24.5.1(3): If `α ∈ 𝔽_X^*` and `β ∈ Ẋ_π^*`, then `α · β = β · α`. -/
theorem proportionMul_comm (hPS : IsProjectiveSpace X)
    {α β : Set (X × X × X × X)}
    (hα : α ∈ nonzeroFiniteProscalarSet X) (hβ : β ∈ nonzeroFiniteProportionSet X) :
    proportionMul α β = proportionMul β α := by
  have hα_prop : α ∈ nonzeroFiniteProportionSet X :=
    ⟨hα.1.1.isProportion, fun h => h.elim hα.2 hα.1.2⟩
  by_cases hα1 : α = oneProscalar X
  · rw [hα1, oneProscalar_proportionMul hPS hβ, proportionMul_oneProscalar hPS hβ]
  by_cases hβ1 : β = oneProscalar X
  · rw [hβ1, proportionMul_oneProscalar hPS hα_prop, oneProscalar_proportionMul hPS hα_prop]
  obtain ⟨z, i, j, hzi, hj_not_zi⟩ := exists_triangle_of_isProjectiveSpace hPS
  have hzj : z ≠ j := fun hEq => hj_not_zi (hEq ▸ refl_left z i)
  have hij : i ≠ j := fun hEq => hj_not_zi (hEq ▸ refl_right z i)
  have hLzi : IsLine (line z i) := ⟨z, i, hzi, rfl⟩
  have hLzj : IsLine (line z j) := ⟨z, j, hzj, rfl⟩
  have hLij : IsLine (line i j) := ⟨i, j, hij, rfl⟩
  -- Plane `P₀` containing the triangle `z, i, j`.
  set P₀ : Set X := flatHull (insert j (line z i))
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hLzi hj_not_zi
  have hzi_sub : line z i ⊆ P₀ := (Set.subset_insert j (line z i)).trans (subset_flatHull _)
  have hj_P₀ : j ∈ P₀ := subset_flatHull _ (Set.mem_insert j _)
  have hzj_sub : line z j ⊆ P₀ := hP₀.1 z (hzi_sub (refl_left z i)) j hj_P₀
  have hij_sub : line i j ⊆ P₀ := hP₀.1 i (hzi_sub (refl_right z i)) j hj_P₀
  have hcop_zi_zj : Coplanar (line z i) (line z j) := ⟨hLzi, hLzj, by
    calc rank (line z i ∪ line z j) ≤ rank P₀ := rank_mono (Set.union_subset hzi_sub hzj_sub)
    _ = 3 := hP₀.2⟩
  have hcop_zj_zi : Coplanar (line z j) (line z i) :=
    ⟨hLzj, hLzi, Set.union_comm (line z j) (line z i) ▸ hcop_zi_zj.2.2⟩
  have hcop_ij_zj : Coplanar (line i j) (line z j) := ⟨hLij, hLzj, by
    calc rank (line i j ∪ line z j) ≤ rank P₀ := rank_mono (Set.union_subset hij_sub hzj_sub)
    _ = 3 := hP₀.2⟩
  have hcop_zi_ij : Coplanar (line z i) (line i j) := ⟨hLzi, hLij, by
    calc rank (line z i ∪ line i j) ≤ rank P₀ := rank_mono (Set.union_subset hzi_sub hij_sub)
    _ = 3 := hP₀.2⟩
  -- Pairwise intersections of the three sides of triangle `z i j`.
  have hzi_inter_zj : line z i ∩ line z j = {z} := by
    ext t; constructor
    · rintro ⟨ht1, ht2⟩; by_contra htz
      have hEq : line z i = line z j := by
        rw [← line_eq_of_mem (refl_left z i) ht1 (Ne.symm htz),
            line_eq_of_mem (refl_left z j) ht2 (Ne.symm htz)]
      exact hj_not_zi (hEq ▸ refl_right z j)
    · rintro rfl; exact ⟨refl_left t i, refl_left t j⟩
  have hzi_inter_ij : line z i ∩ line i j = {i} := by
    ext t; constructor
    · rintro ⟨ht1, ht2⟩; by_contra hti
      have hEq : line z i = line i j := by
        rw [← line_eq_of_mem (refl_right z i) ht1 (Ne.symm hti),
            line_eq_of_mem (refl_left i j) ht2 (Ne.symm hti)]
      exact hj_not_zi (hEq ▸ refl_right i j)
    · rintro rfl; exact ⟨refl_right z t, refl_left t j⟩
  have hzj_inter_ij : line z j ∩ line i j = {j} := by
    ext t; constructor
    · rintro ⟨ht1, ht2⟩; by_contra htj
      have hEq : line z j = line i j := by
        rw [← line_eq_of_mem (refl_right z j) ht1 (Ne.symm htj),
            line_eq_of_mem (refl_right i j) ht2 (Ne.symm htj)]
      have hi_zj : i ∈ line z i ∩ line z j := ⟨refl_right z i, hEq ▸ refl_left i j⟩
      rw [hzi_inter_zj] at hi_zj
      exact hzi (Set.mem_singleton_iff.mp hi_zj).symm
    · rintro rfl; exact ⟨refl_right z t, refl_right i t⟩
  -- Plane hull equalities for the pairs of lines.
  have hP₀_zi_zj : flatHull (line z i ∪ line z j) = P₀ := by
    apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hzi_sub hzj_sub))
    refine flatHull_minimal (isFlat_flatHull _) ?_
    rintro t (rfl | ht)
    · exact subset_flatHull _ (Or.inr (refl_right z t))
    · exact subset_flatHull _ (Or.inl ht)
  have hP₀_ij_zj : flatHull (line i j ∪ line z j) = P₀ := by
    apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hij_sub hzj_sub))
    refine flatHull_minimal (isFlat_flatHull _) ?_
    rintro t (rfl | ht)
    · exact subset_flatHull _ (Or.inr (refl_right z t))
    · exact (isFlat_flatHull _) z (subset_flatHull _ (Or.inr (refl_left z j)))
        i (subset_flatHull _ (Or.inl (refl_left i j))) ht
  have hP₀_zi_ij : flatHull (line z i ∪ line i j) = P₀ := by
    apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hzi_sub hij_sub))
    refine flatHull_minimal (isFlat_flatHull _) ?_
    rintro t (rfl | ht)
    · exact subset_flatHull _ (Or.inr (refl_right i t))
    · exact subset_flatHull _ (Or.inl ht)
  -- Pick `u ∈ line z i \ {z, i}` and `v ∈ line z j \ {z, j}`.
  obtain ⟨u, hu_zi, huz, hui⟩ := hPS.isLong_three.exists_third_point hzi
  obtain ⟨v, hv_zj, hvz, hvj⟩ := hPS.isLong_three.exists_third_point hzj
  have ht_zui : IsCollinearTriple z u i :=
    isCollinearTriple_iff_mem_line.mpr ⟨huz.symm, hzi, hui, by
      rw [line_eq_of_mem (refl_left z i) hu_zi huz.symm]; exact refl_right z i⟩
  have ht_zvj : IsCollinearTriple z v j :=
    isCollinearTriple_iff_mem_line.mpr ⟨hvz.symm, hzj, hvj, by
      rw [line_eq_of_mem (refl_left z j) hv_zj hvz.symm]; exact refl_right z j⟩
  obtain ⟨a, ha_zu, ha_mem⟩ := exists_mem_proportion hPS ht_zui hα_prop.1
  obtain ⟨b, hb_zv, hb_mem⟩ := exists_mem_proportion hPS ht_zvj hβ.1
  have hq_a : IsProjQuad z a u i := ⟨ht_zui, ha_zu⟩
  have hq_b : IsProjQuad z b v j := ⟨ht_zvj, hb_zv⟩
  have ha_zi : a ∈ line z i := hq_a.mem_line_zi
  have hb_zj : b ∈ line z j := hq_b.mem_line_zi
  have hα_eq : proportion z a u i = α := hα_prop.1.proportion_eq_of_mem hPS ha_mem
  have hβ_eq : proportion z b v j = β := hβ.1.proportion_eq_of_mem hPS hb_mem
  have haz : a ≠ z :=
    fun hEq => hα.2 (hα_eq.symm.trans ((proportion_eq_zeroProscalar_iff hPS hq_a).mpr hEq))
  have hau : a ≠ u :=
    fun hEq => hα1 (hα_eq.symm.trans ((proportion_eq_oneProscalar_iff hPS hq_a).mpr hEq))
  have hai : a ≠ i :=
    fun hEq => hα.1.2 (hα_eq.symm.trans ((proportion_eq_inftyProscalar_iff hPS hq_a).mpr hEq))
  have hbz : b ≠ z :=
    fun hEq => hβ.2 (Or.inl (hβ_eq.symm.trans ((proportion_eq_zeroProscalar_iff hPS hq_b).mpr hEq)))
  have hbv : b ≠ v :=
    fun hEq => hβ1 (hβ_eq.symm.trans ((proportion_eq_oneProscalar_iff hPS hq_b).mpr hEq))
  have hbj : b ≠ j := fun hEq =>
    hβ.2 (Or.inr (hβ_eq.symm.trans ((proportion_eq_inftyProscalar_iff hPS hq_b).mpr hEq)))
  -- Helper: a point on `line z i \ {z, i}` is not on `line z j` or `line i j`.
  have not_zj_of_zi : ∀ t ∈ line z i, t ≠ z → t ∉ line z j := fun t ht htz ht' => by
    have : t ∈ line z i ∩ line z j := ⟨ht, ht'⟩
    rw [hzi_inter_zj] at this; exact htz (Set.mem_singleton_iff.mp this)
  have not_ij_of_zi : ∀ t ∈ line z i, t ≠ i → t ∉ line i j := fun t ht hti ht' => by
    have : t ∈ line z i ∩ line i j := ⟨ht, ht'⟩
    rw [hzi_inter_ij] at this; exact hti (Set.mem_singleton_iff.mp this)
  have not_zi_of_zj : ∀ t ∈ line z j, t ≠ z → t ∉ line z i := fun t ht htz ht' => by
    have : t ∈ line z i ∩ line z j := ⟨ht', ht⟩
    rw [hzi_inter_zj] at this; exact htz (Set.mem_singleton_iff.mp this)
  have not_ij_of_zj : ∀ t ∈ line z j, t ≠ j → t ∉ line i j := fun t ht htj ht' => by
    have : t ∈ line z j ∩ line i j := ⟨ht, ht'⟩
    rw [hzj_inter_ij] at this; exact htj (Set.mem_singleton_iff.mp this)
  have not_zi_of_ij : ∀ t ∈ line i j, t ≠ i → t ∉ line z i := fun t ht hti ht' => by
    have : t ∈ line z i ∩ line i j := ⟨ht', ht⟩
    rw [hzi_inter_ij] at this; exact hti (Set.mem_singleton_iff.mp this)
  have not_zj_of_ij : ∀ t ∈ line i j, t ≠ j → t ∉ line z j := fun t ht htj ht' => by
    have : t ∈ line z j ∩ line i j := ⟨ht', ht⟩
    rw [hzj_inter_ij] at this; exact htj (Set.mem_singleton_iff.mp this)
  -- Construct `c ∈ line a v ∩ line i j`, `p ∈ line c b ∩ line z i`,
  -- `d ∈ line u b ∩ line i j`, `q ∈ line a d ∩ line z j`.
  have hav : a ≠ v := fun hEq => not_zj_of_zi a ha_zi haz (hEq ▸ hv_zj)
  have hav_ne_ij : line a v ≠ line i j := fun hEq => not_ij_of_zi a ha_zi hai (hEq ▸ refl_left a v)
  obtain ⟨c, hc_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨a, v, hav, rfl⟩ hLij (hP₀.1 a (hzi_sub ha_zi) v (hzj_sub hv_zj)) hij_sub hav_ne_ij
  have hc_av : c ∈ line a v := (hc_inter ▸ Set.mem_singleton c).1
  have hc_ij : c ∈ line i j := (hc_inter ▸ Set.mem_singleton c).2
  have hci : c ≠ i := fun hEq => by
    have hi_av : i ∈ line a v := hEq ▸ hc_av
    have hEq2 : line a i = line z i := line_eq_of_mem ha_zi (refl_right z i) hai
    exact not_zi_of_zj v hv_zj hvz (hEq2 ▸ mem_line_right_of_mem hi_av hai)
  have hcj : c ≠ j := fun hEq => by
    have hj_av : j ∈ line a v := hEq ▸ hc_av
    have hEq2 : line v j = line z j := line_eq_of_mem hv_zj (refl_right z j) hvj
    exact not_zj_of_zi a ha_zi haz (hEq2 ▸ mem_line_left_of_mem hj_av hvj)
  have hcb : c ≠ b := fun hEq => not_zj_of_ij c hc_ij hcj (hEq ▸ hb_zj)
  have hcb_ne_zi : line c b ≠ line z i := fun hEq => not_zi_of_ij c hc_ij hci (hEq ▸ refl_left c b)
  obtain ⟨p, hp_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨c, b, hcb, rfl⟩ hLzi (hP₀.1 c (hij_sub hc_ij) b (hzj_sub hb_zj)) hzi_sub hcb_ne_zi
  have hp_cb : p ∈ line c b := (hp_inter ▸ Set.mem_singleton p).1
  have hp_zi : p ∈ line z i := (hp_inter ▸ Set.mem_singleton p).2
  have hpz : p ≠ z := fun hEq => by
    have hz_cb : z ∈ line c b := hEq ▸ hp_cb
    have hEq2 : line b z = line z j := line_eq_of_mem hb_zj (refl_left z j) hbz
    exact not_zj_of_ij c hc_ij hcj (hEq2 ▸ mem_line_left_of_mem hz_cb hbz)
  have hpi : p ≠ i := fun hEq => by
    have hi_cb : i ∈ line c b := hEq ▸ hp_cb
    have hEq2 : line c i = line i j := line_eq_of_mem hc_ij (refl_left i j) hci
    exact not_ij_of_zj b hb_zj hbj (hEq2 ▸ mem_line_right_of_mem hi_cb hci)
  have hub : u ≠ b := fun hEq => not_zj_of_zi u hu_zi huz (hEq ▸ hb_zj)
  have hub_ne_ij : line u b ≠ line i j := fun hEq => not_ij_of_zi u hu_zi hui (hEq ▸ refl_left u b)
  obtain ⟨d, hd_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨u, b, hub, rfl⟩ hLij (hP₀.1 u (hzi_sub hu_zi) b (hzj_sub hb_zj)) hij_sub hub_ne_ij
  have hd_ub : d ∈ line u b := (hd_inter ▸ Set.mem_singleton d).1
  have hd_ij : d ∈ line i j := (hd_inter ▸ Set.mem_singleton d).2
  have hdi : d ≠ i := fun hEq => by
    have hi_ub : i ∈ line u b := hEq ▸ hd_ub
    have hEq2 : line u i = line z i := line_eq_of_mem hu_zi (refl_right z i) hui
    exact not_zi_of_zj b hb_zj hbz (hEq2 ▸ mem_line_right_of_mem hi_ub hui)
  have hdj : d ≠ j := fun hEq => by
    have hj_ub : j ∈ line u b := hEq ▸ hd_ub
    have hEq2 : line b j = line z j := line_eq_of_mem hb_zj (refl_right z j) hbj
    exact not_zj_of_zi u hu_zi huz (hEq2 ▸ mem_line_left_of_mem hj_ub hbj)
  have had : a ≠ d := fun hEq => not_ij_of_zi a ha_zi hai (hEq ▸ hd_ij)
  have had_ne_zj : line a d ≠ line z j := fun hEq => not_zj_of_zi a ha_zi haz (hEq ▸ refl_left a d)
  obtain ⟨q, hq_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨a, d, had, rfl⟩ hLzj (hP₀.1 a (hzi_sub ha_zi) d (hij_sub hd_ij)) hzj_sub had_ne_zj
  have hq_ad : q ∈ line a d := (hq_inter ▸ Set.mem_singleton q).1
  have hq_zj : q ∈ line z j := (hq_inter ▸ Set.mem_singleton q).2
  have hqz : q ≠ z := fun hEq => by
    have hz_ad : z ∈ line a d := hEq ▸ hq_ad
    have hEq2 : line a z = line z i := line_eq_of_mem ha_zi (refl_left z i) haz
    exact not_zi_of_ij d hd_ij hdi (hEq2 ▸ mem_line_right_of_mem hz_ad haz)
  have hqj : q ≠ j := fun hEq => by
    have hj_ad : j ∈ line a d := hEq ▸ hq_ad
    have hEq2 : line d j = line i j := line_eq_of_mem hd_ij (refl_right i j) hdj
    exact not_ij_of_zi a ha_zi hai (hEq2 ▸ mem_line_left_of_mem hj_ad hdj)
  -- The 6 line perspectivities `C, D, U, V, P, Q`.
  set C := centralProjRel (line z j) (line z i) c
  set D := centralProjRel (line z i) (line z j) d
  set U := centralProjRel (line i j) (line z j) u
  set V := centralProjRel (line z i) (line i j) v
  set P := centralProjRel (line i j) (line z j) p
  set Q := centralProjRel (line z i) (line i j) q
  obtain ⟨hC, _, _⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zj_zi
    (by rw [Set.union_comm, hP₀_zi_zj]; exact hij_sub hc_ij)
    (not_zj_of_ij c hc_ij hcj) (not_zi_of_ij c hc_ij hci)
  obtain ⟨hD, _, _⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zi_zj
    (hP₀_zi_zj.symm ▸ hij_sub hd_ij)
    (not_zi_of_ij d hd_ij hdi) (not_zj_of_ij d hd_ij hdj)
  obtain ⟨hU, hU_dom, hU_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_ij_zj
    (hP₀_ij_zj.symm ▸ hzi_sub hu_zi)
    (not_ij_of_zi u hu_zi hui) (not_zj_of_zi u hu_zi huz)
  obtain ⟨hV, hV_dom, hV_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zi_ij
    (hP₀_zi_ij.symm ▸ hzj_sub hv_zj)
    (not_zi_of_zj v hv_zj hvz) (not_ij_of_zj v hv_zj hvj)
  obtain ⟨hP, hP_dom, hP_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_ij_zj
    (hP₀_ij_zj.symm ▸ hzi_sub hp_zi)
    (not_ij_of_zi p hp_zi hpi) (not_zj_of_zi p hp_zi hpz)
  obtain ⟨hQ, hQ_dom, hQ_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zi_ij
    (hP₀_zi_ij.symm ▸ hzj_sub hq_zj)
    (not_zi_of_zj q hq_zj hqz) (not_ij_of_zj q hq_zj hqj)
  -- `D` maps `(z, a, u, i) ↦ (z, q, b, j)` and `C` maps `(z, b, v, j) ↦ (z, p, a, i)`.
  have hDz : (z, z) ∈ D := centralProjRel_self_of_mem_inter ⟨refl_left z i, refl_left z j⟩
  have hDa : (a, q) ∈ D := ⟨ha_zi, hq_zj, line_comm a d ▸ hq_ad⟩
  have hDu : (u, b) ∈ D := ⟨hu_zi, hb_zj, by
    have hdu : d ≠ u := fun hEq => not_ij_of_zi u hu_zi hui (hEq ▸ hd_ij)
    rw [line_comm]; exact mem_line_right_of_mem hd_ub hdu.symm⟩
  have hDi : (i, j) ∈ D := ⟨refl_right z i, refl_right z j, by
    rw [line_comm]; exact mem_line_right_of_mem hd_ij hdi.symm⟩
  have hCz : (z, z) ∈ C := centralProjRel_self_of_mem_inter ⟨refl_left z j, refl_left z i⟩
  have hCb : (b, p) ∈ C := ⟨hb_zj, hp_zi, hp_cb⟩
  have hCv : (v, a) ∈ C := ⟨hv_zj, ha_zi, by
    have hcv : c ≠ v := fun hEq => not_ij_of_zj v hv_zj hvj (hEq ▸ hc_ij)
    exact mem_line_left_of_mem' hc_av hcv⟩
  have hCj : (j, i) ∈ C := ⟨refl_right z j, refl_right z i, mem_line_left_of_mem' hc_ij hcj⟩
  have hq_zqb : IsProjQuad z q b j := by
    refine ⟨isCollinearTriple_iff_mem_line.mpr ⟨hbz.symm, hzj, hbj, ?_⟩, ?_⟩
    · rw [line_eq_of_mem (refl_left z j) hb_zj hbz.symm]; exact refl_right z j
    · rw [line_eq_of_mem (refl_left z j) hb_zj hbz.symm]; exact hq_zj
  have hq_zpa : IsProjQuad z p a i := by
    refine ⟨isCollinearTriple_iff_mem_line.mpr ⟨haz.symm, hzi, hai, ?_⟩, ?_⟩
    · rw [line_eq_of_mem (refl_left z i) ha_zi haz.symm]; exact refl_right z i
    · rw [line_eq_of_mem (refl_left z i) ha_zi haz.symm]; exact hp_zi
  have hzqbj_mem : (z, q, b, j) ∈ α := by
    rw [← hα_eq]
    exact ⟨hq_zqb, ProjEquiv.symm
      ⟨D, hD.isLinePerspectivity.isLineProjectivity, hDz, hDa, hDu, hDi⟩⟩
  have hzpai_mem : (z, p, a, i) ∈ β := by
    rw [← hβ_eq]
    exact ⟨hq_zpa, ProjEquiv.symm
      ⟨C, hC.isLinePerspectivity.isLineProjectivity, hCz, hCb, hCv, hCj⟩⟩
  rw [proportionMul_eq_proportion hPS hα_prop hβ (Or.inl hα.1.1) hzqbj_mem hb_mem,
      proportionMul_eq_proportion hPS hβ hα_prop (Or.inr hα.1.1) hzpai_mem ha_mem]
  -- Now compare `P ∘ V` and `U ∘ Q` on `(z, a, i)`.
  have hPV : IsLineProjectivity (relComp P V) :=
    hP.isLinePerspectivity.isLineProjectivity.comp
      hV.isLinePerspectivity.isLineProjectivity (hV_rng.trans hP_dom.symm)
  have hUQ : IsLineProjectivity (relComp U Q) :=
    hU.isLinePerspectivity.isLineProjectivity.comp
      hQ.isLinePerspectivity.isLineProjectivity (hQ_rng.trans hU_dom.symm)
  have hVz : (z, j) ∈ V := ⟨refl_left z i, refl_right i j,
    by rw [line_comm]; exact mem_line_right_of_mem hv_zj hvz.symm⟩
  have hVa : (a, c) ∈ V := ⟨ha_zi, hc_ij, line_comm a v ▸ hc_av⟩
  have hVi : (i, i) ∈ V := centralProjRel_self_of_mem_inter ⟨refl_right z i, refl_left i j⟩
  have hPj : (j, j) ∈ P := centralProjRel_self_of_mem_inter ⟨refl_right i j, refl_right z j⟩
  have hPc : (c, b) ∈ P := ⟨hc_ij, hb_zj, by
    have hpc : p ≠ c := fun hEq => not_zi_of_ij c hc_ij hci (hEq ▸ hp_zi)
    rw [line_comm]; exact mem_line_right_of_mem hp_cb hpc.symm⟩
  have hPi : (i, z) ∈ P := ⟨refl_left i j, refl_left z j, mem_line_left_of_mem' hp_zi hpi⟩
  have hQz : (z, j) ∈ Q := ⟨refl_left z i, refl_right i j,
    by rw [line_comm]; exact mem_line_right_of_mem hq_zj hqz.symm⟩
  have hQa : (a, d) ∈ Q := ⟨ha_zi, hd_ij, by
    have hqa : q ≠ a := fun hEq => not_zj_of_zi a ha_zi haz (hEq ▸ hq_zj)
    rw [line_comm]; exact mem_line_right_of_mem hq_ad hqa.symm⟩
  have hQi : (i, i) ∈ Q := centralProjRel_self_of_mem_inter ⟨refl_right z i, refl_left i j⟩
  have hUj : (j, j) ∈ U := centralProjRel_self_of_mem_inter ⟨refl_right i j, refl_right z j⟩
  have hUd : (d, b) ∈ U := ⟨hd_ij, hb_zj, by
    have hud : u ≠ d := fun hEq => not_ij_of_zi u hu_zi hui (hEq ▸ hd_ij)
    exact mem_line_right_of_mem hd_ub hud⟩
  have hUi : (i, z) ∈ U := ⟨refl_left i j, refl_left z j, mem_line_left_of_mem' hu_zi hui⟩
  -- Form `R = (U ∘ Q)⁻¹ ∘ (P ∘ V)`, fixing `z, a, i`.
  have hPV_rng : Prod.snd '' relComp P V = line z j :=
    hPV.rng_eq_line hzj ⟨i, hVi, hPi⟩ ⟨j, hVz, hPj⟩
  have hUQ_rng : Prod.snd '' relComp U Q = line z j :=
    hUQ.rng_eq_line hzj ⟨i, hQi, hUi⟩ ⟨j, hQz, hUj⟩
  have hmid : Prod.snd '' relComp P V = Prod.fst '' relInv (relComp U Q) := by
    have hInvDom : Prod.fst '' relInv (relComp U Q) = Prod.snd '' relComp U Q := by
      ext t; simp only [Set.mem_image, relInv, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨s, r, h, hEq⟩ => ⟨r, s, h, hEq⟩, fun ⟨r, s, h, hEq⟩ => ⟨s, r, h, hEq⟩⟩
    rw [hInvDom, hPV_rng, hUQ_rng]
  have hR : IsLineProjectivity (relComp (relInv (relComp U Q)) (relComp P V)) :=
    hUQ.relInv.comp hPV hmid
  have hPap_zuai : IsPappianQuad z u a i :=
    (hα.1.1.isPappianQuad_of_mem hPS ha_mem).swap_vu hPS haz hai
  have hRu : (u, u) ∈ relComp (relInv (relComp U Q)) (relComp P V) :=
    (isPappianQuad_iff_fix hPS hPap_zuai.1).mp hPap_zuai _ hR
      ⟨j, ⟨j, hVz, hPj⟩, ⟨j, hQz, hUj⟩⟩
      ⟨b, ⟨c, hVa, hPc⟩, ⟨d, hQa, hUd⟩⟩
      ⟨z, ⟨i, hVi, hPi⟩, ⟨i, hQi, hUi⟩⟩
  -- Compute `(U ∘ Q)(u) = q`.
  obtain ⟨⟨u₁, r⟩, hQu, rfl⟩ : u ∈ Prod.fst '' Q := hQ_dom ▸ hu_zi
  have hr_ij : r ∈ line i j := hQ_rng ▸ ⟨(u₁, r), hQu, rfl⟩
  have hUr : (r, q) ∈ U := ⟨hr_ij, hq_zj, by
    have hru : r ≠ u₁ := fun hEq => not_ij_of_zi u₁ hu_zi hui (hEq ▸ hr_ij)
    exact mem_line_left_of_mem hQu.2.2 hru.symm⟩
  -- Extract `w = V(u₁)` and show `(w, q) ∈ P`.
  rcases hRu with ⟨y, ⟨w, hVw, hPw⟩, hUQy⟩
  have hyq : y = q := hUQ.1.1 u₁ y q hUQy ⟨r, hQu, hUr⟩
  have hPwq : (w, q) ∈ P := hyq ▸ hPw
  have hw_ij : w ∈ line i j := hV_rng ▸ ⟨(u₁, w), hVw, rfl⟩
  have hwi : w ≠ i := by
    intro hEq
    change (u₁, w) ∈ V at hVw
    rw [hEq] at hVw
    exact hui (hV.props.1.2 u₁ i i hVw hVi)
  have hwj : w ≠ j := by
    intro hEq
    change (u₁, w) ∈ V at hVw
    rw [hEq] at hVw
    exact huz (hV.props.1.2 u₁ z j hVw hVz)
  -- Perspectivity `W` with center `w` maps `(z, p, u₁, i) ↦ (z, q, v, j)`.
  set W := centralProjRel (line z i) (line z j) w
  obtain ⟨hW, _, _⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zi_zj
    (hP₀_zi_zj.symm ▸ hij_sub hw_ij)
    (not_zi_of_ij w hw_ij hwi) (not_zj_of_ij w hw_ij hwj)
  have hWz : (z, z) ∈ W := centralProjRel_self_of_mem_inter ⟨refl_left z i, refl_left z j⟩
  have hWp : (p, q) ∈ W := ⟨hp_zi, hq_zj, line_comm p w ▸ hPwq.2.2⟩
  have hWu : (u₁, v) ∈ W := ⟨hu_zi, hv_zj, by
    have hwu : w ≠ u₁ := fun hEq => not_ij_of_zi u₁ hu_zi hui (hEq ▸ hw_ij)
    exact mem_line_left_of_mem' hVw.2.2 hwu⟩
  have hWi : (i, j) ∈ W := ⟨refl_right z i, refl_right z j,
    by rw [line_comm]; exact mem_line_right_of_mem hw_ij hwi.symm⟩
  have hq_zqv : IsProjQuad z q v j := ⟨ht_zvj, hq_b.line_zi_eq_zu ▸ hq_zj⟩
  have hq_zpu : IsProjQuad z p u₁ i := ⟨ht_zui, hq_a.line_zi_eq_zu ▸ hp_zi⟩
  exact (proportion_eq_proportion_iff hPS hq_zqv hq_zpu).mpr
    (ProjEquiv.symm ⟨W, hW.isLinePerspectivity.isLineProjectivity, hWz, hWp, hWu, hWi⟩)

/-- Theorem 24.5.1(4): `α · α⁻¹ = 1 = α⁻¹ · α` for `α ∈ 𝔽_X^*`. -/
theorem proportionMul_inv_self (hPS : IsProjectiveSpace X)
    {α : Set (X × X × X × X)} (hα : α ∈ nonzeroFiniteProscalarSet X) :
    proportionMul α (proportionInv α) = oneProscalar X ∧
    proportionMul (proportionInv α) α = oneProscalar X := by
  have hα_prop : α ∈ nonzeroFiniteProportionSet X :=
    ⟨hα.1.1.isProportion, fun h => h.elim hα.2 hα.1.2⟩
  have hα_inv_prop : proportionInv α ∈ nonzeroFiniteProportionSet X :=
    (proportionInv_mem_nonzeroFiniteProportionSet_iff hPS hα.1.1.isProportion).mpr hα_prop
  obtain ⟨z, a, u, i, hPap, hα_eq⟩ := hα.1.1
  have haz : a ≠ z := fun hEq =>
    hα.2 (hα_eq.trans ((proportion_eq_zeroProscalar_iff hPS hPap.1).mpr hEq))
  have hai : a ≠ i := fun hEq =>
    hα.1.2 (hα_eq.trans ((proportion_eq_inftyProscalar_iff hPS hPap.1).mpr hEq))
  have hinv_eq : proportionInv α = proportion z u a i := by
    rw [hα_eq, proportionInv_proportion hPS hPap.1 haz hai]
  have ha_mem : (z, a, u, i) ∈ α := hα_eq ▸ mem_proportion_self hPS hPap.1
  have hinv_mem : (z, u, a, i) ∈ proportionInv α :=
    hinv_eq ▸ mem_proportion_self hPS (hPap.1.swap_vu haz hai)
  constructor
  · rw [proportionMul_eq_proportion hPS hα_prop hα_inv_prop (Or.inl hα.1.1) ha_mem hinv_mem]
    exact (oneProscalar_eq_proportion hPS (hPap.1.swap_vu haz hai).1).symm
  · rw [proportionMul_eq_proportion hPS hα_inv_prop hα_prop (Or.inr hα.1.1) hinv_mem ha_mem]
    exact (oneProscalar_eq_proportion hPS hPap.1.1).symm

/-- Theorem 24.5.1(5): `α · β ∈ 𝔽_X^*` for `α, β ∈ 𝔽_X^*`. -/
theorem proportionMul_mem_nonzeroFiniteProscalarSet (hPS : IsProjectiveSpace X)
    {α β : Set (X × X × X × X)}
    (hα : α ∈ nonzeroFiniteProscalarSet X) (hβ : β ∈ nonzeroFiniteProscalarSet X) :
    proportionMul α β ∈ nonzeroFiniteProscalarSet X := by
  have hα_prop : α ∈ nonzeroFiniteProportionSet X :=
    ⟨hα.1.1.isProportion, fun h => h.elim hα.2 hα.1.2⟩
  have hβ_prop : β ∈ nonzeroFiniteProportionSet X :=
    ⟨hβ.1.1.isProportion, fun h => h.elim hβ.2 hβ.1.2⟩
  have hmem := proportionMul_mem_nonzeroFiniteProportionSet hPS hα_prop hβ_prop (Or.inl hα.1.1)
  refine ⟨⟨?_, fun h => hmem.2 (Or.inr h)⟩, fun h => hmem.2 (Or.inl h)⟩
  obtain ⟨z, b, u, i, hPap2, hβ_eq⟩ := hβ.1.1
  have hbz : b ≠ z := fun hEq =>
    hβ.2 (hβ_eq.trans ((proportion_eq_zeroProscalar_iff hPS hPap2.1).mpr hEq))
  have hbi : b ≠ i := fun hEq =>
    hβ.1.2 (hβ_eq.trans ((proportion_eq_inftyProscalar_iff hPS hPap2.1).mpr hEq))
  have ht_zbi : IsCollinearTriple z b i := (hPap2.1.swap_vu hbz hbi).1
  obtain ⟨a, ha_zb, hab_mem⟩ := exists_mem_proportion hPS ht_zbi hα.1.1.isProportion
  have hPap1 : IsPappianQuad z a b i := hα.1.1.isPappianQuad_of_mem hPS hab_mem
  have hbu_mem : (z, b, u, i) ∈ β := hβ_eq ▸ mem_proportion_self hPS hPap2.1
  rw [proportionMul_eq_proportion hPS hα_prop hβ_prop (Or.inl hα.1.1) hab_mem hbu_mem]
  have hq3 : IsProjQuad z a u i :=
    ⟨hPap2.1.1, by rw [← hPap2.1.line_zi_eq_zu]; exact hPap1.1.mem_line_zi⟩
  refine ⟨z, a, u, i, ?_, rfl⟩
  rw [isPappianQuad_iff_fix hPS hq3]
  intro P hP hz hu hi
  have hb : (b, b) ∈ P := (isPappianQuad_iff_fix hPS hPap2.1).mp hPap2 P hP hz hu hi
  exact (isPappianQuad_iff_fix hPS hPap1.1).mp hPap1 P hP hz hb hi

/-- Theorem 24.5.1(6): `(α · β) · γ = α · (β · γ)` for `α, β ∈ 𝔽_X^*` and `γ ∈ Ẋ_π^*`. -/
theorem proportionMul_assoc (hPS : IsProjectiveSpace X)
    {α β γ : Set (X × X × X × X)}
    (hα : α ∈ nonzeroFiniteProscalarSet X) (hβ : β ∈ nonzeroFiniteProscalarSet X)
    (hγ : γ ∈ nonzeroFiniteProportionSet X) :
    proportionMul (proportionMul α β) γ = proportionMul α (proportionMul β γ) := by
  have hα_prop : α ∈ nonzeroFiniteProportionSet X :=
    ⟨hα.1.1.isProportion, fun h => h.elim hα.2 hα.1.2⟩
  have hβ_prop : β ∈ nonzeroFiniteProportionSet X :=
    ⟨hβ.1.1.isProportion, fun h => h.elim hβ.2 hβ.1.2⟩
  have hαβ : proportionMul α β ∈ nonzeroFiniteProscalarSet X :=
    proportionMul_mem_nonzeroFiniteProscalarSet hPS hα hβ
  have hαβ_prop : proportionMul α β ∈ nonzeroFiniteProportionSet X :=
    ⟨hαβ.1.1.isProportion, fun h => h.elim hαβ.2 hαβ.1.2⟩
  have hβγ_prop : proportionMul β γ ∈ nonzeroFiniteProportionSet X :=
    proportionMul_mem_nonzeroFiniteProportionSet hPS hβ_prop hγ (Or.inl hβ.1.1)
  obtain ⟨z, c, u, i, hq_c, hγ_eq⟩ := hγ.1
  have hcz : c ≠ z := fun hEq =>
    hγ.2 (Or.inl (hγ_eq.trans ((proportion_eq_zeroProscalar_iff hPS hq_c).mpr hEq)))
  have hci : c ≠ i := fun hEq =>
    hγ.2 (Or.inr (hγ_eq.trans ((proportion_eq_inftyProscalar_iff hPS hq_c).mpr hEq)))
  obtain ⟨b, hb_zc, hbc_mem⟩ := exists_mem_proportion hPS (hq_c.swap_vu hcz hci).1 hβ_prop.1
  have hq_b : IsProjQuad z b c i := ⟨(hq_c.swap_vu hcz hci).1, hb_zc⟩
  have hbz : b ≠ z := fun hEq =>
    hβ.2 ((hβ_prop.1.proportion_eq_of_mem hPS hbc_mem).symm.trans
      ((proportion_eq_zeroProscalar_iff hPS hq_b).mpr hEq))
  have hbi : b ≠ i := fun hEq =>
    hβ.1.2 ((hβ_prop.1.proportion_eq_of_mem hPS hbc_mem).symm.trans
      ((proportion_eq_inftyProscalar_iff hPS hq_b).mpr hEq))
  obtain ⟨a, ha_zb, hab_mem⟩ := exists_mem_proportion hPS (hq_b.swap_vu hbz hbi).1 hα_prop.1
  have hcu_mem : (z, c, u, i) ∈ γ := hγ_eq ▸ mem_proportion_self hPS hq_c
  have hbu_eq : proportionMul β γ = proportion z b u i :=
    proportionMul_eq_proportion hPS hβ_prop hγ (Or.inl hβ.1.1) hbc_mem hcu_mem
  have hac_eq : proportionMul α β = proportion z a c i :=
    proportionMul_eq_proportion hPS hα_prop hβ_prop (Or.inl hα.1.1) hab_mem hbc_mem
  have hbu_mem : (z, b, u, i) ∈ proportionMul β γ := by
    rw [hbu_eq]
    exact mem_proportion_self hPS ⟨hq_c.1, by rw [← hq_c.line_zi_eq_zu]; exact hq_b.mem_line_zi⟩
  have hac_mem : (z, a, c, i) ∈ proportionMul α β := by
    rw [hac_eq]
    have hq_a : IsProjQuad z a b i := ⟨(hq_b.swap_vu hbz hbi).1, ha_zb⟩
    exact mem_proportion_self hPS ⟨hq_b.1, by rw [← hq_b.line_zi_eq_zu]; exact hq_a.mem_line_zi⟩
  rw [proportionMul_eq_proportion hPS hαβ_prop hγ (Or.inl hαβ.1.1) hac_mem hcu_mem,
      proportionMul_eq_proportion hPS hα_prop hβγ_prop (Or.inl hα.1.1) hab_mem hbu_mem]

/-! ### Corollary 24.5.2 and extensions to `𝔽_X` and `𝔽̄_X` -/

abbrev NonzeroFiniteProscalar (X : Type u) [Liner X] :=
  {p : Set (X × X × X × X) // p ∈ nonzeroFiniteProscalarSet X}

abbrev FiniteProscalar (X : Type u) [Liner X] :=
  {p : Set (X × X × X × X) // p ∈ finiteProscalarSet X}

abbrev Proscalar (X : Type u) [Liner X] :=
  {p : Set (X × X × X × X) // IsProscalar p}

/-- Corollary 24.5.2: `𝔽_X^*` is a commutative group under `proportionMul`. -/
@[instance_reducible]
noncomputable def nonzeroFiniteProscalarCommGroup (hPS : IsProjectiveSpace X) :
    CommGroup (NonzeroFiniteProscalar X) where
  mul a b := ⟨proportionMul a.1 b.1,
    proportionMul_mem_nonzeroFiniteProscalarSet hPS a.2 b.2⟩
  one := ⟨oneProscalar X, ⟨⟨oneProscalar_isProscalar hPS,
    oneProscalar_ne_inftyProscalar hPS⟩, (zeroProscalar_ne_oneProscalar hPS).symm⟩⟩
  inv a := ⟨proportionInv a.1,
    (proportionInv_mem_nonzeroFiniteProscalarSet_iff hPS a.2.1.1).mpr a.2⟩
  mul_assoc a b c := Subtype.ext (proportionMul_assoc hPS a.2 b.2
    ⟨c.2.1.1.isProportion, fun h => h.elim c.2.2 c.2.1.2⟩)
  one_mul a := Subtype.ext (oneProscalar_proportionMul hPS
    ⟨a.2.1.1.isProportion, fun h => h.elim a.2.2 a.2.1.2⟩)
  mul_one a := Subtype.ext (proportionMul_oneProscalar hPS
    ⟨a.2.1.1.isProportion, fun h => h.elim a.2.2 a.2.1.2⟩)
  inv_mul_cancel a := Subtype.ext (proportionMul_inv_self hPS a.2).2
  mul_comm a b := Subtype.ext (proportionMul_comm hPS a.2
    ⟨b.2.1.1.isProportion, fun h => h.elim b.2.2 b.2.1.2⟩)

/-- Extended multiplication on `𝔽̄_X` (and by restriction on `𝔽_X`):
`0 · ∞ = ∞ · 0 = 1`, `α · ∞ = ∞ · α = ∞` for `α ≠ 0`, `0 · α = α · 0 = 0` for `α ≠ ∞`,
and `proportionMul` on `𝔽_X^*`. -/
noncomputable def proscalarMul (α β : Set (X × X × X × X)) : Set (X × X × X × X) :=
  by
    classical
    exact if α = inftyProscalar X then
        if β = zeroProscalar X then oneProscalar X else inftyProscalar X
      else if β = inftyProscalar X then
        if α = zeroProscalar X then oneProscalar X else inftyProscalar X
      else if α = zeroProscalar X ∨ β = zeroProscalar X then zeroProscalar X
      else proportionMul α β

lemma proscalarMul_eq_proportionMul {α β : Set (X × X × X × X)}
    (hα0 : α ≠ zeroProscalar X) (hαInf : α ≠ inftyProscalar X)
    (hβ0 : β ≠ zeroProscalar X) (hβInf : β ≠ inftyProscalar X) :
    proscalarMul α β = proportionMul α β := by
  simp [proscalarMul, hα0, hαInf, hβ0, hβInf]

lemma proscalarMul_zero_left {α : Set (X × X × X × X)} (hPS : IsProjectiveSpace X)
    (hαInf : α ≠ inftyProscalar X) : proscalarMul (zeroProscalar X) α = zeroProscalar X := by
  simp [proscalarMul, zeroProscalar_ne_inftyProscalar hPS, hαInf]

lemma proscalarMul_zero_right {α : Set (X × X × X × X)} (hPS : IsProjectiveSpace X)
    (hαInf : α ≠ inftyProscalar X) : proscalarMul α (zeroProscalar X) = zeroProscalar X := by
  simp [proscalarMul, zeroProscalar_ne_inftyProscalar hPS, hαInf]

lemma proscalarMul_mem_finiteProscalarSet (hPS : IsProjectiveSpace X)
    {α β : Set (X × X × X × X)}
    (hα : α ∈ finiteProscalarSet X) (hβ : β ∈ finiteProscalarSet X) :
    proscalarMul α β ∈ finiteProscalarSet X := by
  by_cases hα0 : α = zeroProscalar X
  · rw [hα0, proscalarMul_zero_left hPS hβ.2]
    exact ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩
  by_cases hβ0 : β = zeroProscalar X
  · rw [hβ0, proscalarMul_zero_right hPS hα.2]
    exact ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩
  rw [proscalarMul_eq_proportionMul hα0 hα.2 hβ0 hβ.2]
  exact (proportionMul_mem_nonzeroFiniteProscalarSet hPS ⟨hα, hα0⟩ ⟨hβ, hβ0⟩).1

/-- `𝔽_X` is a commutative monoid with zero under `proscalarMul`. -/
@[instance_reducible]
noncomputable def finiteProscalarCommMonoidWithZero (hPS : IsProjectiveSpace X) :
    CommMonoidWithZero (FiniteProscalar X) where
  mul a b := ⟨proscalarMul a.1 b.1, proscalarMul_mem_finiteProscalarSet hPS a.2 b.2⟩
  one := ⟨oneProscalar X, ⟨oneProscalar_isProscalar hPS, oneProscalar_ne_inftyProscalar hPS⟩⟩
  zero := ⟨zeroProscalar X, ⟨zeroProscalar_isProscalar hPS, zeroProscalar_ne_inftyProscalar hPS⟩⟩
  zero_mul a := Subtype.ext (proscalarMul_zero_left hPS a.2.2)
  mul_zero a := Subtype.ext (proscalarMul_zero_right hPS a.2.2)
  one_mul a := Subtype.ext (by
    change proscalarMul (oneProscalar X) a.1 = a.1
    by_cases ha0 : a.1 = zeroProscalar X
    · rw [ha0, proscalarMul_zero_right hPS (oneProscalar_ne_inftyProscalar hPS)]
    · rw [proscalarMul_eq_proportionMul (zeroProscalar_ne_oneProscalar hPS).symm
        (oneProscalar_ne_inftyProscalar hPS) ha0 a.2.2]
      exact oneProscalar_proportionMul hPS
        ⟨a.2.1.isProportion, fun h => h.elim ha0 a.2.2⟩)
  mul_one a := Subtype.ext (by
    change proscalarMul a.1 (oneProscalar X) = a.1
    by_cases ha0 : a.1 = zeroProscalar X
    · rw [ha0, proscalarMul_zero_left hPS (oneProscalar_ne_inftyProscalar hPS)]
    · rw [proscalarMul_eq_proportionMul ha0 a.2.2
        (zeroProscalar_ne_oneProscalar hPS).symm (oneProscalar_ne_inftyProscalar hPS)]
      exact proportionMul_oneProscalar hPS
        ⟨a.2.1.isProportion, fun h => h.elim ha0 a.2.2⟩)
  mul_comm a b := Subtype.ext (by
    change proscalarMul a.1 b.1 = proscalarMul b.1 a.1
    by_cases ha0 : a.1 = zeroProscalar X
    · rw [ha0, proscalarMul_zero_left hPS b.2.2, proscalarMul_zero_right hPS b.2.2]
    by_cases hb0 : b.1 = zeroProscalar X
    · rw [hb0, proscalarMul_zero_right hPS a.2.2, proscalarMul_zero_left hPS a.2.2]
    rw [proscalarMul_eq_proportionMul ha0 a.2.2 hb0 b.2.2,
        proscalarMul_eq_proportionMul hb0 b.2.2 ha0 a.2.2]
    exact proportionMul_comm hPS ⟨a.2, ha0⟩ ⟨b.2.1.isProportion, fun h => h.elim hb0 b.2.2⟩)
  mul_assoc a b c := Subtype.ext (by
    change proscalarMul (proscalarMul a.1 b.1) c.1 = proscalarMul a.1 (proscalarMul b.1 c.1)
    by_cases ha0 : a.1 = zeroProscalar X
    · simp only [ha0, proscalarMul_zero_left hPS b.2.2, proscalarMul_zero_left hPS c.2.2,
        proscalarMul_zero_left hPS (proscalarMul_mem_finiteProscalarSet hPS b.2 c.2).2]
    by_cases hb0 : b.1 = zeroProscalar X
    · simp only [hb0, proscalarMul_zero_left hPS c.2.2,
        proscalarMul_zero_right hPS a.2.2]
    by_cases hc0 : c.1 = zeroProscalar X
    · simp only [hc0, proscalarMul_zero_right hPS b.2.2, proscalarMul_zero_right hPS a.2.2,
        proscalarMul_zero_right hPS (proscalarMul_mem_finiteProscalarSet hPS a.2 b.2).2]
    have hab := proportionMul_mem_nonzeroFiniteProscalarSet hPS ⟨a.2, ha0⟩ ⟨b.2, hb0⟩
    have hbc := proportionMul_mem_nonzeroFiniteProscalarSet hPS ⟨b.2, hb0⟩ ⟨c.2, hc0⟩
    rw [proscalarMul_eq_proportionMul ha0 a.2.2 hb0 b.2.2,
        proscalarMul_eq_proportionMul hab.2 hab.1.2 hc0 c.2.2,
        proscalarMul_eq_proportionMul hb0 b.2.2 hc0 c.2.2,
        proscalarMul_eq_proportionMul ha0 a.2.2 hbc.2 hbc.1.2]
    exact proportionMul_assoc hPS ⟨a.2, ha0⟩ ⟨b.2, hb0⟩
      ⟨c.2.1.isProportion, fun h => h.elim hc0 c.2.2⟩)

end Liner
