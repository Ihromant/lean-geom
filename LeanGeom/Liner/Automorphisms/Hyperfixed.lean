import LeanGeom.Liner.Automorphisms.Central

/-!
# Hyperfixed Automorphisms of Liners (Chapter 12, §12.5)

Formalizes §12.5:
- `IsHyperfixed` (Def 12.5.1)
- `isHyperfixed_one` (Ex 12.5.2)
- `IsHyperfixed.fixSet_sdiff_subsingleton`, `IsHyperfixed.hyperplane_unique`
  (Prop 12.5.4, Claim 12.5.5)
- `IsHyperfixed.isCentral_of_not_isHyperplane` (Prop 12.5.6)
- `IsHyperfixed.isCentral_or_isParacentral` (Thm 12.5.7, Claims 12.5.8–12.5.12)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 12.5.1: An automorphism `A` of a liner `X` is hyperfixed if `fixSet A`
contains a hyperplane of `X`. -/
def IsHyperfixed (A : LinerEquiv X X) : Prop :=
  ∃ H : Set X, IsHyperplane H Set.univ ∧ H ⊆ fixSet A

/-- Example 12.5.2: The identity automorphism is hyperfixed whenever `X` has a hyperplane. -/
theorem isHyperfixed_one (hH : ∃ H : Set X, IsHyperplane H Set.univ) :
    IsHyperfixed (1 : LinerEquiv X X) := by
  obtain ⟨H, hHyp⟩ := hH
  exact ⟨H, hHyp, fun _ _ => rfl⟩

/-- Helper: if `H` is a hyperplane of `X` and `x ∉ H`, then `flatHull (insert x H) = Set.univ`. -/
private theorem flatHull_insert_hyperplane {H : Set X} (hH : IsHyperplane H Set.univ)
    {x : X} (hx : x ∉ H) : flatHull (insert x H) = Set.univ := by
  have hsub : H ⊆ flatHull (insert x H) :=
    (Set.subset_insert x H).trans (subset_flatHull _)
  rcases hH.2.2.2 (flatHull (insert x H)) (isFlat_flatHull _) hsub (Set.subset_univ _) with h | h
  · exact absurd (h ▸ subset_flatHull _ (Set.mem_insert x H)) hx
  · exact h

/-- Helper: if `H` is a hyperplane of `X` with `3 ≤ rank Set.univ`, then `H` is not contained
in any line. -/
private theorem exists_mem_hyperplane_not_mem_line
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {H : Set X} (hH : IsHyperplane H Set.univ) {a b : X} (ha : a ∉ H) :
    ∃ o ∈ H, o ∉ line a b := by
  by_contra hall
  push Not at hall
  have hsub : insert a H ⊆ line a b :=
    Set.insert_subset (pair_subset_line a b (Or.inl rfl)) hall
  have huniv : (Set.univ : Set X) ⊆ line a b :=
    flatHull_insert_hyperplane hH ha ▸ flatHull_minimal (isFlat_line a b) hsub
  have hle : rank (Set.univ : Set X) ≤ 2 := by
    refine (rank_mono huniv).trans ?_
    by_cases hab : a = b
    · subst hab; rw [line_self, rank_singleton]; norm_num
    · rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab, rfl⟩).2]
  exact absurd (hrk.trans hle) (by norm_num)

/-- Claim 12.5.5: In a proaffine regular liner, if `H ⊆ fixSet A` is a hyperplane and
`a, b ∈ fixSet A \ H` are distinct, then `line o a ⊆ fixSet A` for every `o ∈ H \ line a b`. -/
private theorem claim_12_5_5 (hPA : IsProaffine X) (hReg : IsRegular X)
    {A : LinerEquiv X X} {H : Set X} (hH : IsHyperplane H Set.univ) (hHfix : H ⊆ fixSet A)
    {a b : X} (hab : a ≠ b) (ha : a ∈ fixSet A) (haH : a ∉ H) (hb : b ∈ fixSet A) (hbH : b ∉ H)
    {o : X} (hoH : o ∈ H) (ho_ab : o ∉ line a b) : line o a ⊆ fixSet A := by
  have hb_mem : b ∈ lineUnion H (line o a) := by
    rw [← hReg H hH.1 o hoH a haH, flatHull_insert_hyperplane hH haH]
    exact Set.mem_univ b
  obtain ⟨v, hvH, u, hu_oa, hb_vu⟩ := mem_lineUnion.mp hb_mem
  have huo : u ≠ o := fun h => hbH (hH.1 v hvH o hoH (h ▸ hb_vu))
  have hline_ou : line o u = line o a :=
    line_eq_of_mem (pair_subset_line o a (Or.inl rfl)) hu_oa huo.symm
  have hb_not_ov : b ∉ line o v := fun h => hbH (hH.1 o hoH v hvH h)
  have hb_vu' : b ∈ line v u := hb_vu
  obtain ⟨z, hz_ou, hPA_z⟩ := hPA o v u b ⟨hb_vu', hb_not_ov⟩
  have hfix_ne : ∀ x ∈ line o a, x ≠ z → A x = x := by
    intro x hx hxz
    obtain ⟨y, hy_xb, hy_ov⟩ := hPA_z x ⟨hline_ou.symm ▸ hx, hxz⟩
    have hyH : y ∈ H := hH.1 o hoH v hvH hy_ov
    have hy_fix : A y = y := hHfix hyH
    have ho_fix : A o = o := hHfix hoH
    have hA_oa : A '' line o a = line o a := by rw [A.image_line o a, ho_fix, ha]
    have hA_by : A '' line b y = line b y := by rw [A.image_line b y, hb, hy_fix]
    have hby : b ≠ y := fun h => hbH (h ▸ hyH)
    have hx_by : x ∈ line b y := mem_line_left_of_mem hy_xb hby
    have hAx_oa : A x ∈ line o a := hA_oa ▸ ⟨x, hx, rfl⟩
    have hAx_by : A x ∈ line b y := hA_by ▸ ⟨x, hx_by, rfl⟩
    by_contra hne
    have hline : line o a = line b y := by
      rw [← line_eq_of_mem hx hAx_oa (Ne.symm hne), line_eq_of_mem hx_by hAx_by (Ne.symm hne)]
    have hb_oa : b ∈ line o a := hline ▸ pair_subset_line b y (Or.inl rfl)
    exact ho_ab (mem_line_left_of_mem hb_oa hab)
  intro x hx
  by_cases hxz : x = z
  · subst hxz
    by_contra hne
    have hA_oa : A '' line o a = line o a := by rw [A.image_line o a, hHfix hoH, ha]
    have hAx_oa : A x ∈ line o a := hA_oa ▸ ⟨x, hx, rfl⟩
    have hAAx : A (A x) = A x := hfix_ne (A x) hAx_oa hne
    exact hne (A.injective hAAx)
  · exact hfix_ne x hx hxz

/-- Helper for Prop 12.5.4: under the hypotheses of Claim 12.5.5 in a 3-long space of
rank `≥ 3`, the line `line a b` is also contained in `fixSet A`. -/
private theorem line_subset_fixSet_of_mem_sdiff (h3 : IsLong X 3) (hPA : IsProaffine X)
    (hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} {H : Set X} (hH : IsHyperplane H Set.univ) (hHfix : H ⊆ fixSet A)
    {a b : X} (hab : a ≠ b) (ha : a ∈ fixSet A) (haH : a ∉ H) (hb : b ∈ fixSet A) (hbH : b ∉ H) :
    line a b ⊆ fixSet A := by
  have hProcl : IsProclus X := (proclus_tfae.out 2 1).mp
    (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
  obtain ⟨o, hoH, ho_ab⟩ := exists_mem_hyperplane_not_mem_line hrk hH (b := b) haH
  have h_oa : line o a ⊆ fixSet A := claim_12_5_5 hPA hReg hH hHfix hab ha haH hb hbH hoH ho_ab
  have h_ob : line o b ⊆ fixSet A :=
    claim_12_5_5 hPA hReg hH hHfix hab.symm hb hbH ha haH hoH (line_comm a b ▸ ho_ab)
  have hob : o ≠ b := fun h => hbH (h ▸ hoH)
  have hoa : o ≠ a := fun h => haH (h ▸ hoH)
  obtain ⟨y, hy_ob, hyo, hyb⟩ := h3.exists_third_point hob
  have hy_fix : A y = y := h_ob hy_ob
  have hy_not_ab : y ∉ line a b := by
    intro hmem
    have hline : line o b = line a b := by
      rw [← line_eq_of_mem hy_ob (pair_subset_line o b (Or.inr rfl)) hyb]
      exact line_eq_of_mem hmem (pair_subset_line a b (Or.inr rfl)) hyb
    exact ho_ab (hline ▸ pair_subset_line o b (Or.inl rfl))
  have hy_not_oa : y ∉ line o a := by
    intro hmem
    have hline : line o b = line o a := by
      rw [← line_eq_of_mem (pair_subset_line o b (Or.inl rfl)) hy_ob hyo.symm]
      exact line_eq_of_mem (pair_subset_line o a (Or.inl rfl)) hmem hyo.symm
    have hb_oa : b ∈ line o a := hline ▸ pair_subset_line o b (Or.inr rfl)
    exact ho_ab (mem_line_left_of_mem hb_oa hab)
  intro x hx
  by_cases hxa : x = a
  · subst hxa; exact ha
  by_cases hxb : x = b
  · subst hxb; exact hb
  have hxy : x ≠ y := fun h => hy_not_ab (h ▸ hx)
  have hA_ab : A '' line a b = line a b := by rw [A.image_line a b, ha, hb]
  have hAx_ab : A x ∈ line a b := hA_ab ▸ ⟨x, hx, rfl⟩
  by_cases hinter : (line y x ∩ line o a).Nonempty
  · obtain ⟨z, hz_yx, hz_oa⟩ := hinter
    have hz_fix : A z = z := h_oa hz_oa
    have hyz : y ≠ z := fun h => hy_not_oa (h ▸ hz_oa)
    have hline_yz : line y z = line y x :=
      line_eq_of_mem (pair_subset_line y x (Or.inl rfl)) hz_yx hyz
    have hA_yx : A '' line y x = line y x := by
      rw [← hline_yz, A.image_line y z, hy_fix, hz_fix]
    have hAx_yx : A x ∈ line y x := hA_yx ▸ ⟨x, pair_subset_line y x (Or.inr rfl), rfl⟩
    by_contra hne
    have hline : line y x = line a b := by
      rw [← line_eq_of_mem (pair_subset_line y x (Or.inr rfl)) hAx_yx (Ne.symm hne)]
      exact line_eq_of_mem hx hAx_ab (Ne.symm hne)
    exact hy_not_ab (hline ▸ pair_subset_line y x (Or.inl rfl))
  · have hdisj : line y x ∩ line o a = ∅ := Set.not_nonempty_iff_eq_empty.mp hinter
    have hA_oa : A '' line o a = line o a := by rw [A.image_line o a, hHfix hoH, ha]
    have hdisj' : line y (A x) ∩ line o a = ∅ := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      have hp1' : p ∈ A '' line y x := by rw [A.image_line y x, hy_fix]; exact hp1
      have hp2' : p ∈ A '' line o a := hA_oa.symm ▸ hp2
      obtain ⟨q1, hq1, rfl⟩ := hp1'
      obtain ⟨q2, hq2, hqeq⟩ := hp2'
      exact not_mem_of_inter_eq_empty hdisj hq1 (A.injective hqeq.symm ▸ hq2)
    have hb_not_oa : b ∉ line o a := fun h => ho_ab (mem_line_left_of_mem h hab)
    let P := flatHull (insert b (line o a))
    have hP : IsPlane P := isPlane_flatHull_insert ⟨o, a, hoa, rfl⟩ hb_not_oa
    have hyP : y ∈ P := isFlat_flatHull _ o (subset_flatHull _
      (Or.inr (pair_subset_line o a (Or.inl rfl))))
      b (subset_flatHull _ (Or.inl rfl)) hy_ob
    have hxP : x ∈ P :=
      isFlat_flatHull _ a (subset_flatHull _ (Or.inr (pair_subset_line o a (Or.inr rfl))))
      b (subset_flatHull _ (Or.inl rfl)) hx
    have hAxP : A x ∈ P :=
      isFlat_flatHull _ a (subset_flatHull _ (Or.inr (pair_subset_line o a (Or.inr rfl))))
      b (subset_flatHull _ (Or.inl rfl)) hAx_ab
    have hAxy : y ≠ A x := fun h => hy_not_ab (h ▸ hAx_ab)
    have hline_eq : line y x = line y (A x) := by
      refine hProcl P (line o a) hP ⟨o, a, hoa, rfl⟩ (fun z hz => subset_flatHull _ (Or.inr hz))
        y ⟨hyP, hy_not_oa⟩ ?_ ?_
      · exact ⟨⟨y, x, hxy.symm, rfl⟩, pair_subset_line y x (Or.inl rfl), fun z hz =>
          ⟨isFlat_flatHull _ y hyP x hxP hz, fun hz' => not_mem_of_inter_eq_empty hdisj hz hz'⟩⟩
      · exact ⟨⟨y, A x, hAxy, rfl⟩, pair_subset_line y (A x) (Or.inl rfl), fun z hz =>
          ⟨isFlat_flatHull _ y hyP (A x) hAxP hz,
          fun hz' => not_mem_of_inter_eq_empty hdisj' hz hz'⟩⟩
    have hAx_yx : A x ∈ line y x := hline_eq ▸ pair_subset_line y (A x) (Or.inr rfl)
    by_contra hne
    have hline : line y x = line a b := by
      rw [← line_eq_of_mem (pair_subset_line y x (Or.inr rfl)) hAx_yx (Ne.symm hne)]
      exact line_eq_of_mem hx hAx_ab (Ne.symm hne)
    exact hy_not_ab (hline ▸ pair_subset_line y x (Or.inl rfl))

/-- Proposition 12.5.4 (part 1): If a non-identity automorphism `A` of a proaffine space `X`
fixes a hyperplane `H`, then `(fixSet A \ H).Subsingleton`. -/
theorem IsHyperfixed.fixSet_sdiff_subsingleton (h3 : IsLong X 3) (hPA : IsProaffine X)
    (hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hne : A ≠ 1) {H : Set X} (hH : IsHyperplane H Set.univ)
    (hHfix : H ⊆ fixSet A) : (fixSet A \ H).Subsingleton := by
  intro a ⟨ha, haH⟩ b ⟨hb, hbH⟩
  by_contra hab
  apply hne
  ext x
  obtain ⟨o, hoH, ho_ab⟩ := exists_mem_hyperplane_not_mem_line hrk hH (b := b) haH
  have h_oa : line o a ⊆ fixSet A := claim_12_5_5 hPA hReg hH hHfix hab ha haH hb hbH hoH ho_ab
  have h_ab : line a b ⊆ fixSet A :=
    line_subset_fixSet_of_mem_sdiff h3 hPA hReg hrk hH hHfix hab ha haH hb hbH
  by_cases hxH : x ∈ H
  · exact hHfix hxH
  by_cases hx_oa : x ∈ line o a
  · exact h_oa hx_oa
  have ha_mem : a ∈ lineUnion H (line o x) := by
    rw [← hReg H hH.1 o hoH x hxH, flatHull_insert_hyperplane hH hxH]
    exact Set.mem_univ a
  obtain ⟨v, hvH, u, hu_ox, ha_vu⟩ := mem_lineUnion.mp ha_mem
  have huH : u ∉ H := fun h => haH (hH.1 v hvH u h ha_vu)
  have hva : v ≠ a := fun h => haH (h ▸ hvH)
  have hu_va : u ∈ line v a := mem_line_right_of_mem ha_vu hva
  have hu_fix : u ∈ fixSet A := by
    by_cases hv_ab : v ∈ line a b
    · exact h_ab ((line_eq_of_mem hv_ab (pair_subset_line a b (Or.inl rfl)) hva) ▸ hu_va)
    · exact claim_12_5_5 hPA hReg hH hHfix hab ha haH hb hbH hvH hv_ab hu_va
  have huo : u ≠ o := fun h => huH (h ▸ hoH)
  have hline_ou : line o u = line o x :=
    line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) hu_ox huo.symm
  have hua : u ≠ a := by
    rintro rfl
    exact hx_oa (hline_ou.symm ▸ pair_subset_line o x (Or.inr rfl))
  have ho_ua : o ∉ line u a := by
    intro hmem
    have ha_ou : a ∈ line o u := line_comm u o ▸ mem_line_left_of_mem (line_comm u a ▸ hmem) huo
    have hoa : o ≠ a := fun h => haH (h ▸ hoH)
    exact hx_oa ((line_eq_of_mem (pair_subset_line o x (Or.inl rfl))
      (hline_ou ▸ ha_ou) hoa).symm ▸ pair_subset_line o x (Or.inr rfl))
  exact claim_12_5_5 hPA hReg hH hHfix hua hu_fix huH ha haH hoH ho_ua
    (hline_ou ▸ pair_subset_line o x (Or.inr rfl))

/-- Proposition 12.5.4 (part 2): If a non-identity automorphism `A` of a proaffine space `X`
is hyperfixed, then `fixSet A` contains a unique hyperplane. -/
theorem IsHyperfixed.hyperplane_unique (h3 : IsLong X 3) (hPA : IsProaffine X)
    (hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hne : A ≠ 1) {H H' : Set X}
    (hH : IsHyperplane H Set.univ) (hHfix : H ⊆ fixSet A)
    (hH' : IsHyperplane H' Set.univ) (hH'fix : H' ⊆ fixSet A) : H = H' := by
  have hsub_sdiff : (H' \ H).Subsingleton := fun _ ⟨hx1, hx2⟩ _ ⟨hy1, hy2⟩ =>
    IsHyperfixed.fixSet_sdiff_subsingleton h3 hPA hReg hrk hne hH hHfix
      ⟨hH'fix hx1, hx2⟩ ⟨hH'fix hy1, hy2⟩
  have hH'_sub_H : H' ⊆ H := by
    intro x hxH'
    by_contra hxH
    have hex_H' : ∃ y ∈ H', y ≠ x := by
      by_contra hall; push Not at hall
      have hH'_eq : H' ⊆ {x} := fun y hy => hall y hy
      have hle : rank (Set.univ : Set X) ≤ 2 := by
        obtain ⟨z, hz⟩ : ∃ z : X, z ∉ H' := by
          by_contra h; push Not at h
          exact hH'.2.2.1.2 (Set.eq_univ_iff_forall.mpr h).symm.subset
        rw [← flatHull_insert_hyperplane hH' hz, rank_flatHull]
        exact (rank_le_mk _).trans ((Cardinal.mk_le_mk_of_subset
          (Set.insert_subset_insert (a := z) hH'_eq)).trans (mk_pair_le_two z x))
      exact absurd (hrk.trans hle) (by norm_num)
    obtain ⟨y, hyH', hyx⟩ := hex_H'
    obtain ⟨z, hz_xy, hzx, hzy⟩ := h3.exists_third_point hyx.symm
    have hzH' : z ∈ H' := hH'.1 x hxH' y hyH' hz_xy
    have hzH : z ∈ H := by
      by_contra hznot
      exact hzx (hsub_sdiff ⟨hzH', hznot⟩ ⟨hxH', hxH⟩)
    have hyH : y ∈ H := by
      by_contra hynot
      exact hyx (hsub_sdiff ⟨hyH', hynot⟩ ⟨hxH', hxH⟩)
    exact hxH (hH.1 y hyH z hzH (mem_line_left_of_mem hz_xy hzy.symm))
  rcases hH'.2.2.2 H hH.1 hH'_sub_H (Set.subset_univ H) with h | h
  · exact h
  · exact absurd h hH.2.2.1.ne

/-- Proposition 12.5.6: Let `A` be a hyperfixed automorphism of a proaffine regular liner `X`.
If `fixSet A` is not a hyperplane in `X`, then `A` is central. -/
theorem IsHyperfixed.isCentral_of_not_isHyperplane (hPA : IsProaffine X) (hReg : IsRegular X)
    {A : LinerEquiv X X} (hHyp : IsHyperfixed A)
    (hnot : ¬ IsHyperplane (fixSet A) Set.univ) : IsCentral A := by
  obtain ⟨H, hH, hHfix⟩ := hHyp
  have hne : H ≠ fixSet A := fun h => hnot (h ▸ hH)
  obtain ⟨c, hc_fix, hcH⟩ : ∃ c ∈ fixSet A, c ∉ H := by
    by_contra hall; push Not at hall
    exact hne (Set.Subset.antisymm hHfix hall)
  refine ⟨c, fun x => ?_⟩
  by_cases hxc : x = c
  · subst hxc; rw [line_self, Set.image_singleton, hc_fix]
  by_cases hrk2 : rank (Set.univ : Set X) ≤ 2
  · have hL : IsLine (line x c) := ⟨x, c, hxc, rfl⟩
    have h2 : rank (line x c) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
    have huniv : line x c = Set.univ :=
      isKRanked_two (line x c) Set.univ (isFlat_line x c) isFlat_univ (Set.subset_univ _)
        (le_antisymm (rank_mono (Set.subset_univ _)) (hrk2.trans h2.symm.le))
        (by rw [h2]; norm_num) (by rw [h2])
    rw [huniv, Set.image_univ_of_surjective A.surjective]
  · have hProcl : IsProclus X := (proclus_tfae.out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
    by_cases hinter : (line x c ∩ H).Nonempty
    · obtain ⟨o, ho_xc, hoH⟩ := hinter
      have hoc : o ≠ c := fun h => hcH (h ▸ hoH)
      rw [← line_eq_of_mem ho_xc (pair_subset_line x c (Or.inr rfl)) hoc,
        A.image_line o c, hHfix hoH, hc_fix]
    · have hdisj_H : line x c ∩ H = ∅ := Set.not_nonempty_iff_eq_empty.mp hinter
      have hHne : H.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have huniv : (Set.univ : Set X) = {c} := by
          simpa [hemp, flatHull_singleton] using (flatHull_insert_hyperplane hH hcH).symm
        apply hrk2
        rw [huniv, rank_singleton]; norm_num
      obtain ⟨o, hoH⟩ := hHne
      have hx_mem : x ∈ lineUnion H (line o c) := by
        rw [← hReg H hH.1 o hoH c hcH, flatHull_insert_hyperplane hH hcH]
        exact Set.mem_univ x
      obtain ⟨v, hvH, u, hu_oc, hx_vu⟩ := mem_lineUnion.mp hx_mem
      have hvo : v ≠ o := by
        rintro rfl
        have hx_vc : x ∈ line v c :=
          isFlat_line v c v (pair_subset_line v c (Or.inl rfl)) u hu_oc hx_vu
        exact not_mem_of_inter_eq_empty hdisj_H
          (line_comm c x ▸ mem_line_left_of_mem hx_vc (Ne.symm hxc)) hvH
      have hc_not_ov : c ∉ line o v := fun h => hcH (hH.1 o hoH v hvH h)
      let P := flatHull (insert c (line o v))
      have hP : IsPlane P := isPlane_flatHull_insert ⟨o, v, hvo.symm, rfl⟩ hc_not_ov
      have hAP : A '' P = P := by
        have h1 : A '' line o v = line o v := by rw [A.image_line o v, hHfix hoH, hHfix hvH]
        rw [image_flatHull, Set.image_insert_eq, hc_fix, h1]
      have hxP : x ∈ P := by
        have huP : u ∈ P := isFlat_flatHull _ o
          (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inl rfl))))
          c (subset_flatHull _ (Or.inl rfl)) hu_oc
        exact isFlat_flatHull _ v
          (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inr rfl)))) u huP hx_vu
      have hxcP : line x c ⊆ P := isFlat_flatHull _ x hxP c (subset_flatHull _ (Or.inl rfl))
      have hAxcP : A '' line x c ⊆ P := hAP ▸ Set.image_mono hxcP
      have hdisj_ov : line x c ∩ line o v = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2; exact not_mem_of_inter_eq_empty hdisj_H hz1 (hH.1 o hoH v hvH hz2)
      have hdisj_Aov : (A '' line x c) ∩ line o v = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨w, hw, rfl⟩ hz2
        have hw_ov : w ∈ line o v := by
          have : A w ∈ A '' line o v := by rw [A.image_line o v, hHfix hoH, hHfix hvH]; exact hz2
          obtain ⟨q, hq, hqeq⟩ := this
          exact A.injective hqeq ▸ hq
        exact not_mem_of_inter_eq_empty hdisj_ov hw hw_ov
      have hL_xc : IsLine (line x c) := ⟨x, c, hxc, rfl⟩
      refine hProcl P (line o v) hP ⟨o, v, hvo.symm, rfl⟩
        (fun z hz => subset_flatHull _ (Or.inr hz)) c ⟨subset_flatHull _ (Or.inl rfl), hc_not_ov⟩
        ?_ ?_
      · exact ⟨(A.isLine_image_iff _).mpr hL_xc,
          ⟨c, pair_subset_line x c (Or.inr rfl), hc_fix⟩,
          fun z hz => ⟨hAxcP hz, fun hz' => not_mem_of_inter_eq_empty hdisj_Aov hz hz'⟩⟩
      · exact ⟨hL_xc, pair_subset_line x c (Or.inr rfl),
          fun z hz => ⟨hxcP hz, fun hz' => not_mem_of_inter_eq_empty hdisj_ov hz hz'⟩⟩

/-! ### Theorem 12.5.7 (Claims 12.5.8–12.5.12) -/

/-- Claim 12.5.8: If `fixSet A` is a hyperplane in a proaffine regular liner, then
`A '' line x (A x) = line x (A x)` for every `x : X`. -/
private theorem claim_12_5_8 (hPA : IsProaffine X) (hReg : IsRegular X)
    {A : LinerEquiv X X} (hH : IsHyperplane (fixSet A) Set.univ) (x : X) :
    A '' line x (A x) = line x (A x) := by
  by_cases hx : x ∈ fixSet A
  · have hAx : A x = x := hx
    rw [hAx, line_self, Set.image_singleton, hAx]
  · have hAx_ne : A x ≠ x := hx
    by_cases hinter : (line x (A x) ∩ fixSet A).Nonempty
    · obtain ⟨o, ho_line, ho_fix⟩ := hinter
      have hxo : x ≠ o := fun h => hx (h ▸ ho_fix)
      have hAxo : A x ≠ o := fun h => hx (h.trans (A.injective (h.trans ho_fix.symm)).symm)
      rw [← line_eq_of_mem (pair_subset_line x (A x) (Or.inl rfl)) ho_line hxo,
        A.image_line x o, ho_fix,
        line_eq_of_mem (pair_subset_line x (A x) (Or.inr rfl)) ho_line hAxo]
      exact (line_eq_of_mem (pair_subset_line x (A x) (Or.inl rfl)) ho_line hxo).symm
    · have hdisj_H : line x (A x) ∩ fixSet A = ∅ := Set.not_nonempty_iff_eq_empty.mp hinter
      have hProcl : IsProclus X := (proclus_tfae.out 2 1).mp
        (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
      have hRk : IsRanked X :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
      have hHne : (fixSet A).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have huniv : (Set.univ : Set X) = {x} := by
          have h1 := (flatHull_insert_hyperplane hH hx).symm
          rw [hemp] at h1
          simpa [flatHull_singleton] using h1
        exact hAx_ne (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ (A x)))
      obtain ⟨o, hoH⟩ := hHne
      have hAx_mem : A x ∈ lineUnion (fixSet A) (line o x) := by
        rw [← hReg (fixSet A) hH.1 o hoH x hx, flatHull_insert_hyperplane hH hx]
        exact Set.mem_univ (A x)
      obtain ⟨v, hvH, u, hu_ox, hAx_vu⟩ := mem_lineUnion.mp hAx_mem
      have hvo : v ≠ o := by
        rintro rfl
        have hAx_vx : A x ∈ line v x :=
          isFlat_line v x v (pair_subset_line v x (Or.inl rfl)) u hu_ox hAx_vu
        exact not_mem_of_inter_eq_empty hdisj_H
          (mem_line_left_of_mem hAx_vx hAx_ne.symm) hoH
      have hx_not_ov : x ∉ line o v := fun h => hx (hH.1 o hoH v hvH h)
      have hAx_not_ov : A x ∉ line o v := fun h =>
        hx (A.injective (hH.1 o hoH v hvH h))
      let P := flatHull (insert x (line o v))
      have hP : IsPlane P := isPlane_flatHull_insert ⟨o, v, hvo.symm, rfl⟩ hx_not_ov
      have hAxP : A x ∈ P := by
        have huP : u ∈ P := isFlat_flatHull _ o
          (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inl rfl))))
          x (subset_flatHull _ (Or.inl rfl)) hu_ox
        exact isFlat_flatHull _ v
          (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inr rfl)))) u huP hAx_vu
      have hAP : A '' P = P := by
        have hAP_plane : IsPlane (A '' P) := (A.isPlane_image_iff P).mpr hP
        refine hRk (A '' P) P hAP_plane.1 hP.1 ?_ (hAP_plane.2.trans hP.2.symm)
          (by rw [hAP_plane.2]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
        have h1 : A '' line o v = line o v := by rw [A.image_line o v, hoH, hvH]
        rw [image_flatHull, Set.image_insert_eq, h1]
        exact flatHull_minimal hP.1 (Set.insert_subset hAxP
        (fun z hz => subset_flatHull _ (Or.inr hz)))
      have hL : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hAx_ne, rfl⟩
      have hLsub : line x (A x) ⊆ P :=
        isFlat_flatHull _ x (subset_flatHull _ (Or.inl rfl)) (A x) hAxP
      have hALsub : A '' line x (A x) ⊆ P := hAP ▸ Set.image_mono hLsub
      have hdisj_ov : line x (A x) ∩ line o v = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2; exact not_mem_of_inter_eq_empty hdisj_H hz1 (hH.1 o hoH v hvH hz2)
      have hdisj_Aov : (A '' line x (A x)) ∩ line o v = ∅ := by
        ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨w, hw, rfl⟩ hz2
        have hw_ov : w ∈ line o v := by
          have : A w ∈ A '' line o v := by rw [A.image_line o v, hoH, hvH]; exact hz2
          obtain ⟨q, hq, hqeq⟩ := this
          exact A.injective hqeq ▸ hq
        exact not_mem_of_inter_eq_empty hdisj_ov hw hw_ov
      refine hProcl P (line o v) hP ⟨o, v, hvo.symm, rfl⟩
        (fun z hz => subset_flatHull _ (Or.inr hz)) (A x) ⟨hAxP, hAx_not_ov⟩ ?_ ?_
      · exact ⟨(A.isLine_image_iff _).mpr hL,
          ⟨x, pair_subset_line x (A x) (Or.inl rfl), rfl⟩,
          fun z hz => ⟨hALsub hz, fun hz' => not_mem_of_inter_eq_empty hdisj_Aov hz hz'⟩⟩
      · exact ⟨hL, pair_subset_line x (A x) (Or.inr rfl),
          fun z hz => ⟨hLsub hz, fun hz' => not_mem_of_inter_eq_empty hdisj_ov hz hz'⟩⟩

/-- Claim 12.5.9: If `H = fixSet A` is a hyperplane in a regular liner and `x ∉ H` with
`(line x y ∩ H).Nonempty`, then `line x (A x)` and `line y (A y)` are coplanar
(note: `y ∉ H` is not needed for the rank bound, as `y ∈ H` makes `line y (A y) = {y}`). -/
private theorem claim_12_5_9 (hReg : IsRegular X) {A : LinerEquiv X X}
    (hH : IsHyperplane (fixSet A) Set.univ) {x y : X} (hx : x ∉ fixSet A)
    (hxy : (line x y ∩ fixSet A).Nonempty) : rank (line x (A x) ∪ line y (A y)) ≤ 3 := by
  obtain ⟨o, ho_xy, hoH⟩ := hxy
  have hxo : x ≠ o := fun h => hx (h ▸ hoH)
  have hy_xo : y ∈ line x o := mem_line_right_of_mem ho_xy hxo
  by_cases hAx_xo : A x ∈ line x o
  · have hA_xo : A '' line x o = line x o := by
      rw [A.image_line x o, hoH]
      exact line_eq_of_mem hAx_xo (pair_subset_line x o (Or.inr rfl))
        (fun h => hx (h.trans (A.injective (h.trans hoH.symm)).symm))
    have hAy_xo : A y ∈ line x o := hA_xo ▸ ⟨y, hy_xo, rfl⟩
    have hsub : line x (A x) ∪ line y (A y) ⊆ line x o := Set.union_subset
      (isFlat_line x o x (pair_subset_line x o (Or.inl rfl)) (A x) hAx_xo)
      (isFlat_line x o y hy_xo (A y) hAy_xo)
    have h2 : rank (line x o) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, o, hxo, rfl⟩).2
    exact (rank_mono hsub).trans (by rw [h2]; norm_num)
  · have hRk : IsRanked X :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
    have hAx_mem : A x ∈ lineUnion (fixSet A) (line o x) := by
      rw [← hReg (fixSet A) hH.1 o hoH x hx, flatHull_insert_hyperplane hH hx]
      exact Set.mem_univ (A x)
    obtain ⟨v, hvH, u, hu_ox, hAx_vu⟩ := mem_lineUnion.mp hAx_mem
    have hvo : v ≠ o := fun h => hAx_xo (line_comm o x ▸
      isFlat_line o x o (pair_subset_line o x (Or.inl rfl)) u hu_ox (h ▸ hAx_vu))
    let P := flatHull (insert x (line o v))
    have hP : IsPlane P :=
      isPlane_flatHull_insert ⟨o, v, hvo.symm, rfl⟩ (fun h => hx (hH.1 o hoH v hvH h))
    have hAxP : A x ∈ P := by
      have huP : u ∈ P := isFlat_flatHull _ o
        (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inl rfl))))
        x (subset_flatHull _ (Or.inl rfl)) hu_ox
      exact isFlat_flatHull _ v
        (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inr rfl)))) u huP hAx_vu
    have hAP : A '' P = P := by
      have hAP_plane : IsPlane (A '' P) := (A.isPlane_image_iff P).mpr hP
      refine hRk (A '' P) P hAP_plane.1 hP.1 ?_ (hAP_plane.2.trans hP.2.symm)
        (by rw [hAP_plane.2]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
      have h1 : A '' line o v = line o v := by rw [A.image_line o v, hoH, hvH]
      rw [image_flatHull, Set.image_insert_eq, h1]
      exact flatHull_minimal hP.1 (Set.insert_subset hAxP
        (fun z hz => subset_flatHull _ (Or.inr hz)))
    have hyP : y ∈ P := isFlat_flatHull _ x (subset_flatHull _ (Or.inl rfl))
      o (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inl rfl)))) hy_xo
    have hAyP : A y ∈ P := hAP ▸ ⟨y, hyP, rfl⟩
    have hsub : line x (A x) ∪ line y (A y) ⊆ P := Set.union_subset
      (isFlat_flatHull _ x (subset_flatHull _ (Or.inl rfl)) (A x) hAxP)
      (isFlat_flatHull _ y hyP (A y) hAyP)
    exact (rank_mono hsub).trans hP.2.le

/-- Claim 12.5.10: If `H = fixSet A` is a hyperplane in a proaffine regular liner, `x, y ∉ H`,
`line x (A x) ∩ H = ∅`, and `(line x y ∩ H).Nonempty`,
then `IsParallel (line x (A x)) (line y (A y))`. -/
private theorem claim_12_5_10 (hPA : IsProaffine X) (hReg : IsRegular X)
    {A : LinerEquiv X X} (hH : IsHyperplane (fixSet A) Set.univ)
    {x y : X} (hx : x ∉ fixSet A) (hy : y ∉ fixSet A)
    (hdisj_x : line x (A x) ∩ fixSet A = ∅) (hxy : (line x y ∩ fixSet A).Nonempty) :
    IsParallel (line x (A x)) (line y (A y)) := by
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  have hcop := claim_12_5_9 hReg hH hx hxy
  have hLx : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hx, rfl⟩
  have hLy : IsLine (line y (A y)) := ⟨y, A y, Ne.symm hy, rfl⟩
  rw [isParallel_lines_iff h3rk hLx hLy]
  refine ⟨hcop, ?_⟩
  by_cases heq : line x (A x) = line y (A y)
  · exact Or.inl heq
  · right
    ext c; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hc1 hc2
    have hAc1 : A c ∈ line x (A x) := claim_12_5_8 hPA hReg hH x ▸ ⟨c, hc1, rfl⟩
    have hAc2 : A c ∈ line y (A y) := claim_12_5_8 hPA hReg hH y ▸ ⟨c, hc2, rfl⟩
    have hAc : A c = c := by
      by_contra hne
      exact heq (by rw [← line_eq_of_mem hc1 hAc1 (Ne.symm hne),
        line_eq_of_mem hc2 hAc2 (Ne.symm hne)])
    exact not_mem_of_inter_eq_empty hdisj_x hc1 hAc

/-- Claim 12.5.11: If `H = fixSet A` is a hyperplane in a proaffine regular liner, `x, y ∉ H`,
and `line x (A x) ∩ H = ∅`, then `IsParallel (line x (A x)) (line y (A y))`. -/
private theorem claim_12_5_11 (hPA : IsProaffine X) (hReg : IsRegular X)
    {A : LinerEquiv X X} (hH : IsHyperplane (fixSet A) Set.univ)
    {x y : X} (hx : x ∉ fixSet A) (hy : y ∉ fixSet A)
    (hdisj_x : line x (A x) ∩ fixSet A = ∅) :
    IsParallel (line x (A x)) (line y (A y)) := by
  by_cases hxy_eq : x = y
  · subst hxy_eq; exact isParallel_refl _
  by_cases hxy : (line x y ∩ fixSet A).Nonempty
  · exact claim_12_5_10 hPA hReg hH hx hy hdisj_x hxy
  · have hHne : (fixSet A).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have huniv : (Set.univ : Set X) = {x} := by
        have h1 := (flatHull_insert_hyperplane hH hx).symm
        rw [hemp] at h1
        simpa [flatHull_singleton] using h1
      exact hxy_eq (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm
    obtain ⟨o, hoH⟩ := hHne
    have hy_mem : y ∈ lineUnion (fixSet A) (line o x) := by
      rw [← hReg (fixSet A) hH.1 o hoH x hx, flatHull_insert_hyperplane hH hx]
      exact Set.mem_univ y
    obtain ⟨v, hvH, u, hu_ox, hy_vu⟩ := mem_lineUnion.mp hy_mem
    have huH : u ∉ fixSet A := fun h => hy (hH.1 v hvH u h hy_vu)
    have hux : u ≠ x := fun h => hxy ⟨v, mem_line_left_of_mem (h ▸ hy_vu) hxy_eq, hvH⟩
    have huy : u ≠ y := fun h => hxy ⟨o, mem_line_left_of_mem (h ▸ hu_ox) hxy_eq, hoH⟩
    have hxu_H : (line x u ∩ fixSet A).Nonempty :=
      ⟨o, mem_line_left_of_mem hu_ox hux.symm, hoH⟩
    have huy_H : (line u y ∩ fixSet A).Nonempty :=
      ⟨v, mem_line_left_of_mem hy_vu huy, hvH⟩
    have hpar1 : IsParallel (line x (A x)) (line u (A u)) :=
      claim_12_5_10 hPA hReg hH hx huH hdisj_x hxu_H
    have hdisj_u : line u (A u) ∩ fixSet A = ∅ := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      -- Show `line u (A u) ∩ H = ∅` via Proclus in the plane
      -- `P = flatHull (insert u (line x (A x)))`.
      have hProcl : IsProclus X := (proclus_tfae.out 2 1).mp
        (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
      have h3rk : IsKRanked X 3 :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
      have hLx : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hx, rfl⟩
      have hLu : IsLine (line u (A u)) := ⟨u, A u, Ne.symm huH, rfl⟩
      have hdisj_xu : line x (A x) ∩ line u (A u) = ∅ :=
        ((isParallel_lines_iff h3rk hLx hLu).mp hpar1).2.resolve_left
          (fun heq => not_mem_of_inter_eq_empty hdisj_x (heq ▸ hz1) hz2)
      have hzo : z ≠ o := by
        rintro rfl
        have huz : u ≠ z := fun h => huH (h ▸ hoH)
        have hline : line u (A u) = line z x := by
          rw [← line_eq_of_mem (pair_subset_line u (A u) (Or.inl rfl)) hz1 huz]
          exact line_eq_of_mem hu_ox (pair_subset_line z x (Or.inl rfl)) huz
        exact not_mem_of_inter_eq_empty hdisj_xu (pair_subset_line x (A x) (Or.inl rfl))
          (hline ▸ pair_subset_line z x (Or.inr rfl))
      let P := flatHull (insert u (line x (A x)))
      have hu_not_x : u ∉ line x (A x) := fun h =>
        not_mem_of_inter_eq_empty hdisj_xu h (pair_subset_line u (A u) (Or.inl rfl))
      have hP : IsPlane P := isPlane_flatHull_insert hLx hu_not_x
      have hLuP : line u (A u) ⊆ P := hpar1.2 u (pair_subset_line u (A u) (Or.inl rfl))
      have hoP : o ∈ P := isFlat_flatHull _ x (subset_flatHull _
        (Or.inr (pair_subset_line x (A x) (Or.inl rfl))))
        u (subset_flatHull _ (Or.inl rfl)) (mem_line_left_of_mem hu_ox hux.symm)
      have hzP : z ∈ P := hLuP hz1
      have hLozP : line o z ⊆ P := isFlat_flatHull _ o hoP z hzP
      have hinter_oz_u : ∃! p : X, p ∈ line o z ∩ line u (A u) := by
        refine ⟨z, ⟨pair_subset_line o z (Or.inr rfl), hz1⟩, fun p ⟨hp1, hp2⟩ => ?_⟩
        by_contra hpz
        have hline : line o z = line u (A u) := by
          rw [← line_eq_of_mem hp1 (pair_subset_line o z (Or.inr rfl)) hpz]
          exact line_eq_of_mem hp2 hz1 hpz
        have ho_u : o ∈ line u (A u) := hline ▸ pair_subset_line o z (Or.inl rfl)
        have huo : u ≠ o := fun h => huH (h ▸ hoH)
        have hline2 : line u (A u) = line o x := by
          rw [← line_eq_of_mem (pair_subset_line u (A u) (Or.inl rfl)) ho_u huo]
          exact line_eq_of_mem hu_ox (pair_subset_line o x (Or.inl rfl)) huo
        exact not_mem_of_inter_eq_empty hdisj_xu (pair_subset_line x (A x) (Or.inl rfl))
          (hline2 ▸ pair_subset_line o x (Or.inr rfl))
      obtain ⟨w, ⟨hw1, hw2⟩, _⟩ := proclus_postulate hProcl hP hLu hLx ⟨o, z, hzo.symm, rfl⟩
        hLuP (fun p hp => subset_flatHull _ (Or.inr hp)) hLozP
        (Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact hdisj_xu)) hinter_oz_u
      exact not_mem_of_inter_eq_empty hdisj_x hw2 (hH.1 o hoH z hz2 hw1)
    have hpar2 : IsParallel (line u (A u)) (line y (A y)) :=
      claim_12_5_10 hPA hReg hH huH hy hdisj_u huy_H
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, A x, Ne.symm hx, rfl⟩ ⟨u, A u, Ne.symm huH, rfl⟩ ⟨y, A y, Ne.symm hy, rfl⟩ hpar1 hpar2

/-- Claim 12.5.12: If `H = fixSet A` is a hyperplane in a regular liner, `x, y ∉ H`, and
`(line x (A x) ∩ H).Nonempty`, then `line x (A x)` and `line y (A y)` are coplanar. -/
private theorem claim_12_5_12 (hReg : IsRegular X) {A : LinerEquiv X X}
    (hH : IsHyperplane (fixSet A) Set.univ) {x y : X} (hx : x ∉ fixSet A)
    (hx_H : (line x (A x) ∩ fixSet A).Nonempty) : rank (line x (A x) ∪ line y (A y)) ≤ 3 := by
  obtain ⟨o, ho_line, hoH⟩ := hx_H
  have hxo : x ≠ o := fun h => hx (h ▸ hoH)
  have hAxo : A x ≠ o := fun h => hx (h.trans (A.injective (h.trans hoH.symm)).symm)
  have hline_x : line x (A x) = line x o :=
    (line_eq_of_mem (pair_subset_line x (A x) (Or.inl rfl)) ho_line hxo).symm
  have hA_xo : A '' line x o = line x o := by
    rw [A.image_line x o, hoH]
    exact line_eq_of_mem (hline_x ▸ pair_subset_line x (A x) (Or.inr rfl))
      (pair_subset_line x o (Or.inr rfl)) hAxo
  by_cases hy_xo : y ∈ line x o
  · have hAy_xo : A y ∈ line x o := hA_xo ▸ ⟨y, hy_xo, rfl⟩
    have hsub : line x (A x) ∪ line y (A y) ⊆ line x o := Set.union_subset
      (hline_x ▸ Set.Subset.rfl) (isFlat_line x o y hy_xo (A y) hAy_xo)
    have h2 : rank (line x o) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, o, hxo, rfl⟩).2
    exact (rank_mono hsub).trans (by rw [h2]; norm_num)
  · have hRk : IsRanked X :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
    have hy_mem : y ∈ lineUnion (fixSet A) (line o x) := by
      rw [← hReg (fixSet A) hH.1 o hoH x hx, flatHull_insert_hyperplane hH hx]
      exact Set.mem_univ y
    obtain ⟨v, hvH, u, hu_ox, hy_vu⟩ := mem_lineUnion.mp hy_mem
    have hvo : v ≠ o := fun h => hy_xo (line_comm o x ▸
      isFlat_line o x o (pair_subset_line o x (Or.inl rfl)) u hu_ox (h ▸ hy_vu))
    let P := flatHull (insert x (line o v))
    have hP : IsPlane P :=
      isPlane_flatHull_insert ⟨o, v, hvo.symm, rfl⟩ (fun h => hx (hH.1 o hoH v hvH h))
    have hAxP : A x ∈ P := isFlat_flatHull _ x (subset_flatHull _ (Or.inl rfl))
      o (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inl rfl))))
      (hline_x ▸ pair_subset_line x (A x) (Or.inr rfl))
    have hAP : A '' P = P := by
      have hAP_plane : IsPlane (A '' P) := (A.isPlane_image_iff P).mpr hP
      refine hRk (A '' P) P hAP_plane.1 hP.1 ?_ (hAP_plane.2.trans hP.2.symm)
        (by rw [hAP_plane.2]; exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3))
      have h1 : A '' line o v = line o v := by rw [A.image_line o v, hoH, hvH]
      rw [image_flatHull, Set.image_insert_eq, h1]
      exact flatHull_minimal hP.1 (Set.insert_subset hAxP
        (fun z hz => subset_flatHull _ (Or.inr hz)))
    have hyP : y ∈ P := by
      have huP : u ∈ P := isFlat_flatHull _ o
        (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inl rfl))))
        x (subset_flatHull _ (Or.inl rfl)) hu_ox
      exact isFlat_flatHull _ v
        (subset_flatHull _ (Or.inr (pair_subset_line o v (Or.inr rfl)))) u huP hy_vu
    have hAyP : A y ∈ P := hAP ▸ ⟨y, hyP, rfl⟩
    have hsub : line x (A x) ∪ line y (A y) ⊆ P := Set.union_subset
      (isFlat_flatHull _ x (subset_flatHull _ (Or.inl rfl)) (A x) hAxP)
      (isFlat_flatHull _ y hyP (A y) hAyP)
    exact (rank_mono hsub).trans hP.2.le

/-- Theorem 12.5.7: Every hyperfixed automorphism of a proaffine regular liner is central
or paracentral. -/
theorem IsHyperfixed.isCentral_or_isParacentral (hPA : IsProaffine X) (hReg : IsRegular X)
    {A : LinerEquiv X X} (hHyp : IsHyperfixed A) : IsCentral A ∨ IsParacentral A := by
  by_cases hCen : IsCentral A
  · exact Or.inl hCen
  · right
    have hH : IsHyperplane (fixSet A) Set.univ := by
      by_contra hnot
      exact hCen (hHyp.isCentral_of_not_isHyperplane hPA hReg hnot)
    have h3rk : IsKRanked X 3 :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
    intro L₁ hL₁ L₂ hL₂
    obtain ⟨x, hx, rfl⟩ := hL₁
    obtain ⟨y, hy, rfl⟩ := hL₂
    by_cases hex_disj : ∃ z : X, z ∉ fixSet A ∧ line z (A z) ∩ fixSet A = ∅
    · obtain ⟨z, hz, hz_disj⟩ := hex_disj
      have h1 : IsParallel (line z (A z)) (line x (A x)) :=
        claim_12_5_11 hPA hReg hH hz hx hz_disj
      have h2 : IsParallel (line z (A z)) (line y (A y)) :=
        claim_12_5_11 hPA hReg hH hz hy hz_disj
      exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
        ⟨x, A x, Ne.symm hx, rfl⟩ ⟨z, A z, Ne.symm hz, rfl⟩ ⟨y, A y, Ne.symm hy, rfl⟩
        (isParallel_symm h1) h2
    · push Not at hex_disj
      have hall_inter : ∀ z : X, z ∉ fixSet A → (line z (A z) ∩ fixSet A).Nonempty := hex_disj
      have hcop := claim_12_5_12 hReg hH hx (hall_inter x hx) (y := y)
      have hLx : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hx, rfl⟩
      have hLy : IsLine (line y (A y)) := ⟨y, A y, Ne.symm hy, rfl⟩
      by_cases heq : line x (A x) = line y (A y)
      · rw [heq]; exact isParallel_refl _
      by_cases hdisj : line x (A x) ∩ line y (A y) = ∅
      · exact (isParallel_lines_iff h3rk hLx hLy).mpr ⟨hcop, Or.inr hdisj⟩
      · obtain ⟨c, hc1, hc2⟩ := Set.nonempty_iff_ne_empty.mpr hdisj
        have hAc1 : A c ∈ line x (A x) := claim_12_5_8 hPA hReg hH x ▸ ⟨c, hc1, rfl⟩
        have hAc2 : A c ∈ line y (A y) := claim_12_5_8 hPA hReg hH y ▸ ⟨c, hc2, rfl⟩
        have hcH : c ∈ fixSet A := by
          by_contra hne
          exact heq (by rw [← line_eq_of_mem hc1 hAc1 (Ne.symm hne),
            line_eq_of_mem hc2 hAc2 (Ne.symm hne)])
        have hex_z : ∃ z : X, A '' line z c ≠ line z c := by
          by_contra hall; push Not at hall; exact hCen ⟨c, hall⟩
        obtain ⟨z, hz_ne⟩ := hex_z
        have hz : z ∉ fixSet A := fun hz_fix => hz_ne (by rw [A.image_line z c, hz_fix, hcH])
        have hLz : IsLine (line z (A z)) := ⟨z, A z, Ne.symm hz, rfl⟩
        have hpar_zx : IsParallel (line z (A z)) (line x (A x)) := by
          have hcop_zx := claim_12_5_12 hReg hH hz (hall_inter z hz) (y := x)
          rw [isParallel_lines_iff h3rk hLz hLx]
          refine ⟨hcop_zx, ?_⟩
          by_cases heq_zx : line z (A z) = line x (A x)
          · exact Or.inl heq_zx
          · right
            ext o; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro ho1 ho2
            have hAo1 : A o ∈ line z (A z) := claim_12_5_8 hPA hReg hH z ▸ ⟨o, ho1, rfl⟩
            have hAo2 : A o ∈ line x (A x) := claim_12_5_8 hPA hReg hH x ▸ ⟨o, ho2, rfl⟩
            have hoH : o ∈ fixSet A := by
              by_contra hne
              exact heq_zx (by rw [← line_eq_of_mem ho1 hAo1 (Ne.symm hne),
                line_eq_of_mem ho2 hAo2 (Ne.symm hne)])
            have hoc : o = c := by
              by_contra hne
              exact hx (hH.1 o hoH c hcH ((line_eq_of_mem ho2 hc1 hne) ▸
                pair_subset_line x (A x) (Or.inl rfl)))
            subst hoc
            have hzc : z ≠ o := fun h => hz (h ▸ hoH)
            have hline_zc : line z o = line z (A z) :=
              line_eq_of_mem (pair_subset_line z (A z) (Or.inl rfl)) ho1 hzc
            exact hz_ne (hline_zc ▸ claim_12_5_8 hPA hReg hH z)
        have hpar_zy : IsParallel (line z (A z)) (line y (A y)) := by
          have hcop_zy := claim_12_5_12 hReg hH hz (hall_inter z hz) (y := y)
          rw [isParallel_lines_iff h3rk hLz hLy]
          refine ⟨hcop_zy, ?_⟩
          by_cases heq_zy : line z (A z) = line y (A y)
          · exact Or.inl heq_zy
          · right
            ext o; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro ho1 ho2
            have hAo1 : A o ∈ line z (A z) := claim_12_5_8 hPA hReg hH z ▸ ⟨o, ho1, rfl⟩
            have hAo2 : A o ∈ line y (A y) := claim_12_5_8 hPA hReg hH y ▸ ⟨o, ho2, rfl⟩
            have hoH : o ∈ fixSet A := by
              by_contra hne
              exact heq_zy (by rw [← line_eq_of_mem ho1 hAo1 (Ne.symm hne),
                line_eq_of_mem ho2 hAo2 (Ne.symm hne)])
            have hoc : o = c := by
              by_contra hne
              exact hy (hH.1 o hoH c hcH ((line_eq_of_mem ho2 hc2 hne) ▸
                pair_subset_line y (A y) (Or.inl rfl)))
            subst hoc
            have hzc : z ≠ o := fun h => hz (h ▸ hoH)
            have hline_zc : line z o = line z (A z) :=
              line_eq_of_mem (pair_subset_line z (A z) (Or.inl rfl)) ho1 hzc
            exact hz_ne (hline_zc ▸ claim_12_5_8 hPA hReg hH z)
        exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLx hLz hLy
          (isParallel_symm hpar_zx) hpar_zy

end Liner
