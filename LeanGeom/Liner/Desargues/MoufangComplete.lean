import LeanGeom.Liner.Desargues.Moufang

/-!
# Completeness of Moufang Proaffine Regular Liners (Chapter 10, §10.6)

Formalizes Theorem 10.6.8, Claims 10.6.9–10.6.10, 10.6.12–10.6.13,
Lemmas 10.6.11 and 10.6.14, and Corollary 10.6.15.
-/

universe u

open scoped Cardinal

namespace Liner

section MoufangCompleteHelpers

variable {X : Type u} [Liner X]

private lemma exists_mem_line_not_mem_finite (hInf : IsLong X ℵ₀) {a b : X} (hab : a ≠ b)
    {S : Set X} (hS : S.Finite) : ∃ p ∈ line a b, p ∉ S := by
  have hline_inf : (line a b).Infinite := by
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff]
    exact hInf (line a b) ⟨a, b, hab, rfl⟩
  exact (hline_inf.sdiff hS).nonempty

private lemma exists_inter_of_two_lines_through_not_mem (hProcl : IsProclus X)
    (hPlane : IsPlaneLiner X) {L M₁ M₂ : Set X} (hL : IsLine L) (hM₁ : IsLine M₁)
    (hM₂ : IsLine M₂) {p : X} (hpL : p ∉ L) (hpM₁ : p ∈ M₁) (hpM₂ : p ∈ M₂) (hne : M₁ ≠ M₂) :
    (M₁ ∩ L).Nonempty ∨ (M₂ ∩ L).Nonempty := by
  by_contra h
  push Not at h
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
  have h1 : M₁ ∈ parallelLines Set.univ L p :=
    ⟨hM₁, hpM₁, fun z hz => ⟨trivial, fun hzL => Set.notMem_empty z (h.1 ▸ ⟨hz, hzL⟩)⟩⟩
  have h2 : M₂ ∈ parallelLines Set.univ L p :=
    ⟨hM₂, hpM₂, fun z hz => ⟨trivial, fun hzL => Set.notMem_empty z (h.2 ▸ ⟨hz, hzL⟩)⟩⟩
  exact hne (hProcl Set.univ L hP hL (Set.subset_univ _) p ⟨trivial, hpL⟩ h1 h2)

private lemma proclus_plane_inter (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    {L L' Λ : Set X} (hL : IsLine L) (hL' : IsLine L') (hΛ : IsLine Λ)
    (hdisj : Disjoint L L') {o : X} (ho : o ∈ Λ ∩ L) (hne : Λ ≠ L) :
    ∃! y : X, y ∈ Λ ∩ L' := by
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
  have hinter : ∃! u : X, u ∈ Λ ∩ L :=
    ⟨o, ho, fun u hu => by
      by_contra huo
      exact hne (IsLine.eq_of_mem_two hΛ hL hu.1 ho.1 hu.2 ho.2 huo)⟩
  exact proclus_postulate hProcl hP hL hL' hΛ
    (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _) hdisj hinter

private lemma isTriangle_of_not_mem_line {a b c : X} (hab : a ≠ b) (hc : c ∉ line a b) :
    IsTriangle a b c := by
  unfold IsTriangle
  have hL : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hpl := isPlane_flatHull_insert hL hc
  have heq : insert c (line a b) ⊆ flatHull ({a, b, c} : Set X) := by
    intro z hz
    rcases hz with rfl | hz
    · exact subset_flatHull _ (by simp)
    · exact isFlat_flatHull ({a, b, c} : Set X) a (subset_flatHull _ (by simp))
        b (subset_flatHull _ (by simp)) hz
  have hsub : flatHull ({a, b, c} : Set X) = flatHull (insert c (line a b)) := by
    apply le_antisymm
    · exact flatHull_minimal (isFlat_flatHull _) (by
        rintro u (rfl | rfl | rfl)
        · exact subset_flatHull _ (Or.inr (pair_subset_line u b (by simp)))
        · exact subset_flatHull _ (Or.inr (pair_subset_line a u (by simp)))
        · exact subset_flatHull _ (Or.inl rfl))
    · exact flatHull_minimal (isFlat_flatHull _) heq
  rw [← rank_flatHull, hsub]
  exact hpl.2

private lemma ArePerspectiveFrom.symm {o a b c a' b' c' : X}
    (ho : ArePerspectiveFrom o a b c a' b' c') :
    ArePerspectiveFrom o a' b' c' a b c := by
  rcases ho with ⟨h1, h2, hLa, hLb, hLc, hea, heb, hec, hab, hac, hbc⟩
  exact ⟨h2, h1, hea ▸ hLa, heb ▸ hLb, hec ▸ hLc, hea.symm, heb.symm, hec.symm,
    by rwa [← hea, ← heb], by rwa [← hea, ← hec], by rwa [← heb, ← hec]⟩

private lemma moufang_disjoint_of_two_disjoint (hM : IsMoufang X)
    {a b c a' b' c' o : X} (hdisj : DisjointTriangles a b c a' b' c')
    (ho : ArePerspectiveFrom o a b c a' b' c') (hb : b ∈ line a' c')
    (h1 : line a b ∩ line a' b' = ∅) (h2 : line b c ∩ line b' c' = ∅) :
    line a c ∩ line a' c' = ∅ := by
  have hdisj' : DisjointTriangles a' b' c' a b c := by
    unfold DisjointTriangles at hdisj ⊢; rwa [Set.inter_comm]
  have ho' := ho.symm
  have hT := hM a' b' c' a b c hdisj' ⟨o, ho'⟩ hb
  have h1' : line a' b' ∩ line a b = ∅ := by rwa [Set.inter_comm]
  have h2' : line b' c' ∩ line b c = ∅ := by rwa [Set.inter_comm]
  rw [h1', h2', Set.empty_union, Set.empty_union] at hT
  have haa' : a ≠ a' := fun h => Set.notMem_empty a (hdisj ▸ ⟨by simp, by simp [h]⟩)
  have hcc' : c ≠ c' := fun h => Set.notMem_empty c (hdisj ▸ ⟨by simp, by simp [h]⟩)
  have hac : a ≠ c := fun h => by
    have hle : rank ({a, b, c} : Set X) ≤ 2 := by
      rw [h]
      exact (rank_mono (by intro u hu; simp at hu ⊢; tauto)).trans
        ((rank_le_mk ({c, b} : Set X)).trans (mk_pair_le_two c b))
    exact not_lt_of_ge hle (by rw [ho.1]; norm_num)
  have ha'c' : a' ≠ c' := fun h => by
    have hle : rank ({a', b', c'} : Set X) ≤ 2 := by
      rw [h]
      exact (rank_mono (by intro u hu; simp at hu ⊢; tauto)).trans
        ((rank_le_mk ({c', b'} : Set X)).trans (mk_pair_le_two c' b'))
    exact not_lt_of_ge hle (by rw [ho.2.1]; norm_num)
  have hne : line a' c' ≠ line a c := by
    intro heq
    rcases ho with ⟨_, _, _, _, _, hea, _, hec, _, hne_ac, _⟩
    have hOA : line o a = line a c :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (hea.symm ▸ pair_subset_line o a' (by simp)) haa').symm.trans
        (line_eq_of_mem (pair_subset_line a c (by simp))
          (heq ▸ pair_subset_line a' c' (by simp)) haa')
    have hOC : line o c = line a c :=
      (line_eq_of_mem (pair_subset_line o c (by simp))
        (hec.symm ▸ pair_subset_line o c' (by simp)) hcc').symm.trans
        (line_eq_of_mem (pair_subset_line a c (by simp))
          (heq ▸ pair_subset_line a' c' (by simp)) hcc')
    exact hne_ac (hOA.trans hOC.symm)
  rcases hT with h0 | h2rk
  · rw [Set.inter_comm]
    refine Set.eq_empty_iff_forall_notMem.mpr fun u hu => ?_
    have h1 : (1 : Cardinal.{u}) ≤ rank (line a' c' ∩ line a c) := by
      rw [← rank_singleton u]; exact rank_mono (Set.singleton_subset_iff.mpr hu)
    rw [h0] at h1; exact not_lt_of_ge h1 (by norm_num)
  · exfalso
    have hsub : (line a' c' ∩ line a c).Subsingleton := fun u hu v hv => by
      by_contra huv
      exact hne (IsLine.eq_of_mem_two ⟨a', c', ha'c', rfl⟩ ⟨a, c, hac, rfl⟩
        hu.1 hv.1 hu.2 hv.2 huv)
    have hle1 : rank (line a' c' ∩ line a c) ≤ 1 := by
      rcases hsub.eq_empty_or_singleton with hE | ⟨p, hp⟩
      · rw [hE, rank_empty]; norm_num
      · rw [hp, rank_singleton]
    rw [h2rk] at hle1
    exact not_lt_of_ge hle1 (by norm_num)

private lemma moufang_third_inter_subset_line (hM : IsMoufang X)
    {a b c a' b' c' o x y : X} (hdisj : DisjointTriangles a b c a' b' c')
    (ho : ArePerspectiveFrom o a b c a' b' c') (hb : b ∈ line a' c')
    (hx : x ∈ line a b ∩ line a' b') (hy : y ∈ line b c ∩ line b' c') (hxy : x ≠ y) :
    line a c ∩ line a' c' ⊆ line x y := by
  have hdisj' : DisjointTriangles a' b' c' a b c := by
    unfold DisjointTriangles at hdisj ⊢; rwa [Set.inter_comm]
  have ho' := ho.symm
  set T : Set X :=
    (line a' b' ∩ line a b) ∪ (line b' c' ∩ line b c) ∪ (line a' c' ∩ line a c)
  have hT_rk := hM a' b' c' a b c hdisj' ⟨o, ho'⟩ hb
  have hxT : x ∈ T := Or.inl (Or.inl ⟨hx.2, hx.1⟩)
  have hyT : y ∈ T := Or.inl (Or.inr ⟨hy.2, hy.1⟩)
  have hT2 : rank T = 2 := by
    rcases hT_rk with h0 | h2
    · exfalso
      have h1 : (1 : Cardinal.{u}) ≤ rank T := by
        rw [← rank_singleton x]; exact rank_mono (Set.singleton_subset_iff.mpr hxT)
      rw [h0] at h1; exact not_lt_of_ge h1 (by norm_num)
    · exact h2
  have hFT : IsLine (flatHull T) :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull T, by rw [rank_flatHull, hT2]⟩
  have hEq : line x y = flatHull T :=
    hFT.line_eq (subset_flatHull T hxT) (subset_flatHull T hyT) hxy
  intro z hz
  rw [hEq]
  exact subset_flatHull T (Or.inr ⟨hz.2, hz.1⟩)

/-- **Claim 10.6.9**: Every infinite 3-long Proclus regular plane is `ℵ₀`-long. -/
theorem isLong_aleph0_of_infinite_proclus_regular_plane [Infinite X]
    (h3 : IsLong X 3) (hProcl : IsProclus X) (hReg : IsRegular X) (hPlane : IsPlaneLiner X) :
    IsLong X ℵ₀ := by
  by_contra hnot
  unfold IsLong at hnot
  push Not at hnot
  obtain ⟨L, hL, hLfin⟩ := hnot
  have hL_fin : L.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hLfin)
  have hall_fin : ∀ M : Set X, IsLine M → M.Finite := fun M hM => by
    rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite]
    calc #M ≤ 1 + #L := mk_line_le_one_add_of_isProclus h3 hProcl hM hL
      _ < ℵ₀ := Cardinal.add_lt_aleph0 (by norm_num) hLfin
  obtain ⟨u, _, _, _⟩ := hL.exists_two_ne
  have hL_ne_univ : L ≠ Set.univ := by
    intro heq
    have h2 : rank (Set.univ : Set X) = 2 := heq ▸ ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    rw [hPlane] at h2; norm_num at h2
  obtain ⟨v, hvL⟩ : ∃ v : X, v ∉ L := by
    by_contra h; push Not at h; exact hL_ne_univ (Set.eq_univ_iff_forall.mpr h)
  have huv : u ≠ v := fun h => hvL (h ▸ ‹u ∈ L›)
  have h3rk : IsKRanked X 3 := (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
  have huniv_eq : (Set.univ : Set X) = lineUnion L (line u v) := by
    rw [plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL (Set.subset_univ _) trivial hvL]
    exact hReg L (isFlat_of_isLine hL) u ‹u ∈ L› v hvL
  have hΛ_fin : (line u v).Finite := hall_fin (line u v) ⟨u, v, huv, rfl⟩
  have hfin_univ : (Set.univ : Set X).Finite := by
    rw [huniv_eq]
    have hsub : lineUnion L (line u v) = ⋃ a ∈ L, ⋃ b ∈ line u v, line a b := by
      ext z; simp [mem_lineUnion]
    rw [hsub]
    refine hL_fin.biUnion fun a _ => hΛ_fin.biUnion fun b _ => ?_
    by_cases hab : a = b
    · rw [hab, line_self]; exact Set.finite_singleton b
    · exact hall_fin (line a b) ⟨a, b, hab, rfl⟩
  exact Set.infinite_univ hfin_univ

/-- **Claim 10.6.10**: For any disjoint lines `L, L'` in an `ℵ₀`-long Moufang Proclus plane `X`,
the set `{x ∈ X \ L' | ∀ y ≠ x, (line x y ∩ L').Nonempty}` has at most one point. -/
theorem subsingleton_all_intersecting_of_isMoufang (hInf : IsLong X ℵ₀)
    (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) (hM : IsMoufang X)
    {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L') :
    {x : X | x ∉ L' ∧ ∀ y : X, y ≠ x → (line x y ∩ L').Nonempty}.Subsingleton := by
  intro a ha α hα
  by_contra haα
  have hL_not_a : a ∉ L := fun haL => by
    obtain ⟨u, huL, hua⟩ := hL.exists_ne a
    have hEq : line a u = L := hL.line_eq haL huL hua.symm
    obtain ⟨w, hw1, hw2⟩ := ha.2 u hua
    exact hdisj.le_bot ⟨hEq ▸ hw1, hw2⟩
  have hL_not_α : α ∉ L := fun hαL => by
    obtain ⟨u, huL, huα⟩ := hL.exists_ne α
    have hEq : line α u = L := hL.line_eq hαL huL huα.symm
    obtain ⟨w, hw1, hw2⟩ := hα.2 u huα
    exact hdisj.le_bot ⟨hEq ▸ hw1, hw2⟩
  have hline_aα : IsLine (line a α) := ⟨a, α, haα, rfl⟩
  obtain ⟨b, hb_aα, hbL'⟩ := ha.2 α (Ne.symm haα)
  have hba : b ≠ a := fun h => ha.1 (h ▸ hbL')
  have hbα : b ≠ α := fun h => hα.1 (h ▸ hbL')
  have haα_ne_L' : line a α ≠ L' := fun h => ha.1 (h ▸ pair_subset_line a α (by simp))
  obtain ⟨x, ⟨hx_aα, hxL⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL' hL hline_aα hdisj.symm ⟨hb_aα, hbL'⟩ haα_ne_L'
  have hxb : x ≠ b := fun h => hdisj.le_bot ⟨hxL, h ▸ hbL'⟩
  have hxa : x ≠ a := fun h => hL_not_a (h ▸ hxL)
  have hxα : x ≠ α := fun h => hL_not_α (h ▸ hxL)
  obtain ⟨a', ha'L', ha'b⟩ := hL'.exists_ne b
  have ha'x : a' ≠ x := fun h => hdisj.le_bot ⟨h ▸ hxL, ha'L'⟩
  have ha'a : a' ≠ a := fun h => ha.1 (h ▸ ha'L')
  have ha'α : a' ≠ α := fun h => hα.1 (h ▸ ha'L')
  have hb_not_xa' : b ∉ line x a' := fun hb_xa' => by
    have h1 : line x b = line x a' :=
      line_eq_of_mem (pair_subset_line x a' (by simp)) hb_xa' hxb
    have h2 : line x b = line a α := hline_aα.line_eq hx_aα hb_aα hxb
    have ha'_aα : a' ∈ line a α := h2 ▸ h1 ▸ pair_subset_line x a' (by simp)
    exact haα_ne_L' (IsLine.eq_of_mem_two hline_aα hL' hb_aα ha'_aα hbL' ha'L' ha'b.symm)
  -- At most one u ∈ line x a' has line b u disjoint from line a a', and at most one from line α a'.
  have hS1 : {u : X | u ∈ line x a' ∧ line b u ∩ line a a' = ∅}.Subsingleton := by
    intro u₁ hu₁ u₂ hu₂
    by_contra hne
    have hbu₁ : b ≠ u₁ := fun h => hb_not_xa' (h ▸ hu₁.1)
    have hbu₂ : b ≠ u₂ := fun h => hb_not_xa' (h ▸ hu₂.1)
    have hneL : line b u₁ ≠ line b u₂ := fun heq => by
      have h1 : line u₁ u₂ = line b u₁ :=
        line_eq_of_mem (pair_subset_line b u₁ (by simp)) (heq ▸ pair_subset_line b u₂ (by simp)) hne
      have h2 : line u₁ u₂ = line x a' :=
        IsLine.line_eq ⟨x, a', ha'x.symm, rfl⟩ hu₁.1 hu₂.1 hne
      exact hb_not_xa' (h2 ▸ h1 ▸ pair_subset_line b u₁ (by simp))
    have hb_not_aa' : b ∉ line a a' := fun h => by
      have h1 : line a b = line a a' :=
        line_eq_of_mem (pair_subset_line a a' (by simp)) h hba.symm
      have h2 : line a b = line a α :=
        hline_aα.line_eq (pair_subset_line a α (by simp)) hb_aα hba.symm
      exact haα_ne_L' (IsLine.eq_of_mem_two hline_aα hL' hb_aα
        (h2 ▸ h1 ▸ pair_subset_line a a' (by simp)) hbL' ha'L' ha'b.symm)
    rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨a, a', ha'a.symm, rfl⟩
      ⟨b, u₁, hbu₁, rfl⟩ ⟨b, u₂, hbu₂, rfl⟩ hb_not_aa'
      (pair_subset_line b u₁ (by simp)) (pair_subset_line b u₂ (by simp)) hneL with h | h
    · exact Set.notMem_empty h.choose (hu₁.2 ▸ h.choose_spec)
    · exact Set.notMem_empty h.choose (hu₂.2 ▸ h.choose_spec)
  have hS2 : {u : X | u ∈ line x a' ∧ line b u ∩ line α a' = ∅}.Subsingleton := by
    intro u₁ hu₁ u₂ hu₂
    by_contra hne
    have hbu₁ : b ≠ u₁ := fun h => hb_not_xa' (h ▸ hu₁.1)
    have hbu₂ : b ≠ u₂ := fun h => hb_not_xa' (h ▸ hu₂.1)
    have hneL : line b u₁ ≠ line b u₂ := fun heq => by
      have h1 : line u₁ u₂ = line b u₁ :=
        line_eq_of_mem (pair_subset_line b u₁ (by simp)) (heq ▸ pair_subset_line b u₂ (by simp)) hne
      have h2 : line u₁ u₂ = line x a' :=
        IsLine.line_eq ⟨x, a', ha'x.symm, rfl⟩ hu₁.1 hu₂.1 hne
      exact hb_not_xa' (h2 ▸ h1 ▸ pair_subset_line b u₁ (by simp))
    have hb_not_αa' : b ∉ line α a' := fun h => by
      have h1 : line α b = line α a' :=
        line_eq_of_mem (pair_subset_line α a' (by simp)) h hbα.symm
      have h2 : line α b = line a α :=
        hline_aα.line_eq (pair_subset_line a α (by simp)) hb_aα hbα.symm
      exact haα_ne_L' (IsLine.eq_of_mem_two hline_aα hL' hb_aα
        (h2 ▸ h1 ▸ pair_subset_line α a' (by simp)) hbL' ha'L' ha'b.symm)
    rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨α, a', ha'α.symm, rfl⟩
      ⟨b, u₁, hbu₁, rfl⟩ ⟨b, u₂, hbu₂, rfl⟩ hb_not_αa'
      (pair_subset_line b u₁ (by simp)) (pair_subset_line b u₂ (by simp)) hneL with h | h
    · exact Set.notMem_empty h.choose (hu₁.2 ▸ h.choose_spec)
    · exact Set.notMem_empty h.choose (hu₂.2 ▸ h.choose_spec)
  have hForb : ({x, a'} ∪ {u : X | u ∈ line x a' ∧ line b u ∩ line a a' = ∅} ∪
      {u : X | u ∈ line x a' ∧ line b u ∩ line α a' = ∅}).Finite :=
    ((Set.finite_singleton x).union (Set.finite_singleton a') |>.union hS1.finite).union hS2.finite
  obtain ⟨b', hb'_xa', hb'_not⟩ := exists_mem_line_not_mem_finite hInf ha'x.symm hForb
  have hb'x : b' ≠ x := fun h => hb'_not (Or.inl (Or.inl (Or.inl h)))
  have hb'a' : b' ≠ a' := fun h => hb'_not (Or.inl (Or.inl (Or.inr h)))
  have hbb' : b ≠ b' := fun h => hb_not_xa' (h ▸ hb'_xa')
  have ho_ex : (line b b' ∩ line a a').Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hb'_not (Or.inl (Or.inr ⟨hb'_xa', h⟩))
  have ho'_ex : (line b b' ∩ line α a').Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hb'_not (Or.inr ⟨hb'_xa', h⟩)
  obtain ⟨o, ho_bb', ho_aa'⟩ := ho_ex
  obtain ⟨o', ho'_bb', ho'_αa'⟩ := ho'_ex
  -- Choose y ∈ L \ ({x} ∪ line b b')
  have hL_inter_bb' : (L ∩ line b b').Subsingleton := fun u hu v hv => by
    by_contra huv
    have hEq : L = line b b' :=
      IsLine.eq_of_mem_two hL ⟨b, b', hbb', rfl⟩ hu.1 hv.1 hu.2 hv.2 huv
    exact hdisj.le_bot ⟨hEq ▸ pair_subset_line b b' (by simp), hbL'⟩
  obtain ⟨x₁, hx₁L, x₂, hx₂L, hx₁₂⟩ := hL.exists_two_ne
  have hL_eq : L = line x₁ x₂ := (hL.line_eq hx₁L hx₂L hx₁₂).symm
  obtain ⟨y, hyL', hy_not⟩ := exists_mem_line_not_mem_finite hInf hx₁₂
    ((Set.finite_singleton x).union hL_inter_bb'.finite)
  have hyL : y ∈ L := hL_eq ▸ hyL'
  have hyx : y ≠ x := fun h => hy_not (Or.inl h)
  have hy_not_bb' : y ∉ line b b' := fun h => hy_not (Or.inr ⟨hyL, h⟩)
  have hyb' : y ≠ b' := fun h => hy_not_bb' (by rw [h]; exact pair_subset_line b b' (by simp))
  have hyb : y ≠ b := fun h => hdisj.le_bot ⟨hyL, h ▸ hbL'⟩
  have hyb'_ne_L : line y b' ≠ L := fun h =>
    hb'_xa' |> fun _ => by
      have hb'L : b' ∈ L := h ▸ pair_subset_line y b' (by simp)
      have h1 : line x b' = L := hL.line_eq hxL hb'L hb'x.symm
      have h2 : line x b' = line x a' :=
        line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'x.symm
      exact hdisj.le_bot ⟨h1 ▸ h2 ▸ pair_subset_line x a' (by simp), ha'L'⟩
  obtain ⟨c', ⟨hc'_yb', hc'L'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL hL' ⟨y, b', hyb', rfl⟩ hdisj
      ⟨pair_subset_line y b' (by simp), hyL⟩ hyb'_ne_L
  have hc'_not_bb' : c' ∉ line b b' := fun hc'_bb' => by
    have hb'c' : b' ≠ c' := fun h => by
      have hb'L' : b' ∈ L' := h ▸ hc'L'
      have h1 : line a' b' = L' := hL'.line_eq ha'L' hb'L' hb'a'.symm
      have h2 : line a' b' = line x a' :=
        line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'a'.symm
      exact hdisj.le_bot ⟨hxL, h1 ▸ h2 ▸ pair_subset_line x a' (by simp)⟩
    have hEq : line b' c' = line b b' :=
      line_eq_of_mem (pair_subset_line b b' (by simp)) hc'_bb' hb'c'
    have hEq2 : line b' c' = line y b' :=
      line_eq_of_mem (pair_subset_line y b' (by simp)) hc'_yb' hb'c'
    exact hy_not_bb' (by rw [← hEq, hEq2]; exact pair_subset_line y b' (by simp))
  have hoo' : o ≠ o' := fun h => by
    have ho_αa' : o ∈ line α a' := h ▸ ho'_αa'
    have hoa' : o ≠ a' := fun h2 => by
      have ha'_bb' : a' ∈ line b b' := h2 ▸ ho_bb'
      have h1 : line b' a' = line b b' :=
        line_eq_of_mem (pair_subset_line b b' (by simp)) ha'_bb' hb'a'
      have h2' : line b' a' = line x a' :=
        line_eq_of_mem hb'_xa' (pair_subset_line x a' (by simp)) hb'a'
      exact hb_not_xa' (h2' ▸ h1 ▸ pair_subset_line b b' (by simp))
    have hEq : line a a' = line α a' :=
      IsLine.eq_of_mem_two ⟨a, a', ha'a.symm, rfl⟩ ⟨α, a', ha'α.symm, rfl⟩
        ho_aa' (pair_subset_line a a' (by simp)) ho_αa' (pair_subset_line α a' (by simp)) hoa'
    have hα_aa' : α ∈ line a a' := hEq ▸ pair_subset_line α a' (by simp)
    have h1 : line a α = line a a' :=
      line_eq_of_mem (pair_subset_line a a' (by simp)) hα_aa' haα
    exact haα_ne_L' (IsLine.eq_of_mem_two hline_aα hL' hb_aα
      (h1 ▸ pair_subset_line a a' (by simp)) hbL' ha'L' ha'b.symm)
  have hoc' : o ≠ c' := fun h => hc'_not_bb' (h ▸ ho_bb')
  have ho'c' : o' ≠ c' := fun h => hc'_not_bb' (h ▸ ho'_bb')
  have hlines_ne : line c' o ≠ line c' o' := fun heq => by
    have h1 : line o o' = line c' o :=
      line_eq_of_mem (pair_subset_line c' o (by simp)) (heq ▸ pair_subset_line c' o' (by simp)) hoo'
    have h2 : line o o' = line b b' :=
      line_eq_of_mem ho_bb' ho'_bb' hoo'
    exact hc'_not_bb' (h2 ▸ h1 ▸ pair_subset_line c' o (by simp))
  have hc'_not_by : c' ∉ line b y := fun hc'_by => by
    have h1 : line b c' = L' :=
      hL'.line_eq hbL' hc'L' (fun h => hc'_not_bb' (h ▸ pair_subset_line b b' (by simp)))
    have h2 : line b c' = line b y :=
      line_eq_of_mem (pair_subset_line b y (by simp)) hc'_by
        (fun h => hc'_not_bb' (h ▸ pair_subset_line b b' (by simp)))
    exact hdisj.le_bot ⟨hyL, h1 ▸ h2 ▸ pair_subset_line b y (by simp)⟩
  -- WLOG (line o c' ∩ line b y).Nonempty (otherwise swap (a, o) with (α, o')).
  have hsymm : ∀ (p q : X), p ∉ L' → (∀ w, w ≠ p → (line p w ∩ L').Nonempty) →
      p ∈ line a α → p ≠ b → p ≠ x → p ≠ a' →
      q ∈ line b b' → q ∈ line p a' → q ≠ c' → (line q c' ∩ line b y).Nonempty → False := by
    intro p q hpL' hpI hp_aα hpb hpx hpa' hq_bb' hq_pa' hqc' ⟨c, hc_qc', hc_by⟩
    have hpb_eq : line p b = line a α := hline_aα.line_eq hp_aα hb_aα hpb
    have hxb_p : x ∈ line p b := hpb_eq ▸ hx_aα
    have hpa'_not_b : b ∉ line p a' := fun h => by
      have h1 : line p b = line p a' := line_eq_of_mem (pair_subset_line p a' (by simp)) h hpb
      exact haα_ne_L' (IsLine.eq_of_mem_two hline_aα hL' hb_aα
        (hpb_eq ▸ h1 ▸ pair_subset_line p a' (by simp)) hbL' ha'L' ha'b.symm)
    have hqp : q ≠ p := fun h => by
      have hp_bb' : p ∈ line b b' := h ▸ hq_bb'
      have h1 : line p b = line b b' := line_eq_of_mem hp_bb' (pair_subset_line b b' (by simp)) hpb
      exact hb_not_xa' (by
        have hx_bb' : x ∈ line b b' := h1 ▸ hxb_p
        have h2 : line x b' = line b b' :=
          line_eq_of_mem hx_bb' (pair_subset_line b b' (by simp)) hb'x.symm
        have h3 : line x b' = line x a' :=
          line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'x.symm
        exact h3 ▸ h2 ▸ pair_subset_line b b' (by simp))
    have hqa' : q ≠ a' := fun h => by
      have ha'_bb' : a' ∈ line b b' := h ▸ hq_bb'
      have h1 : line b' a' = line b b' :=
        line_eq_of_mem (pair_subset_line b b' (by simp)) ha'_bb' hb'a'
      have h2 : line b' a' = line x a' :=
        line_eq_of_mem hb'_xa' (pair_subset_line x a' (by simp)) hb'a'
      exact hb_not_xa' (h2 ▸ h1 ▸ pair_subset_line b b' (by simp))
    have hqb : q ≠ b := fun h => hpa'_not_b (h ▸ hq_pa')
    have hqb' : q ≠ b' := fun h => by
      have hb'_pa' : b' ∈ line p a' := h ▸ hq_pa'
      have h1 : line a' b' = line p a' :=
        line_eq_of_mem (pair_subset_line p a' (by simp)) hb'_pa' hb'a'.symm
      have h2 : line a' b' = line x a' :=
        line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'a'.symm
      have hx_pa' : x ∈ line p a' := h1 ▸ h2 ▸ pair_subset_line x a' (by simp)
      have h3 : line p x = line p a' := line_eq_of_mem (pair_subset_line p a' (by simp)) hx_pa' hpx
      have h4 : line p x = line p b := line_eq_of_mem (pair_subset_line p b (by simp)) hxb_p hpx
      exact hpa'_not_b (h3 ▸ h4 ▸ pair_subset_line p b (by simp))
    have hc'b : c' ≠ b := fun h => hc'_not_bb' (by rw [h]; exact pair_subset_line b b' (by simp))
    have hc'a' : c' ≠ a' := fun h => by
      have ha'_yb' : a' ∈ line y b' := h ▸ hc'_yb'
      have h1 : line b' a' = line y b' :=
        line_eq_of_mem (pair_subset_line y b' (by simp)) ha'_yb' hb'a'
      have h2 : line b' a' = line x a' :=
        line_eq_of_mem hb'_xa' (pair_subset_line x a' (by simp)) hb'a'
      exact hyb'_ne_L (IsLine.eq_of_mem_two ⟨y, b', hyb', rfl⟩ hL
        (pair_subset_line y b' (by simp)) (h1 ▸ h2 ▸ pair_subset_line x a' (by simp)) hyL hxL hyx)
    have hcb : c ≠ b := fun h => hc'_not_bb' (by
      have hb_qc' : b ∈ line q c' := h ▸ hc_qc'
      have h1 : line q b = line q c' := line_eq_of_mem (pair_subset_line q c' (by simp)) hb_qc' hqb
      have h2 : line q b = line b b' := line_eq_of_mem hq_bb' (pair_subset_line b b' (by simp)) hqb
      exact h2 ▸ h1 ▸ pair_subset_line q c' (by simp))
    have hcp : c ≠ p := fun h => by
      have hp_by : p ∈ line b y := h ▸ hc_by
      have h1 : line p b = line b y := line_eq_of_mem hp_by (pair_subset_line b y (by simp)) hpb
      exact hyx (by
        have hy_aα : y ∈ line a α := hpb_eq ▸ h1 ▸ pair_subset_line b y (by simp)
        by_contra hne
        exact haα_ne_L' (by
          have hEqL : line a α = L :=
            IsLine.eq_of_mem_two hline_aα hL hx_aα hy_aα hxL hyL (Ne.symm hne)
          exact absurd (hEqL ▸ hb_aα) (fun hbL => hdisj.le_bot ⟨hbL, hbL'⟩)))
    have hcq : c ≠ q := fun h => hy_not_bb' (by
      have hq_by : q ∈ line b y := h ▸ hc_by
      have h1 : line b q = line b y :=
        line_eq_of_mem (pair_subset_line b y (by simp)) hq_by hqb.symm
      have h2 : line b q = line b b' :=
        line_eq_of_mem (pair_subset_line b b' (by simp)) hq_bb' hqb.symm
      exact h2 ▸ h1 ▸ pair_subset_line b y (by simp))
    have hcc' : c ≠ c' := fun h => hc'_not_by (h ▸ hc_by)
    have hc_not_pb : c ∉ line p b := fun hc_pb => by
      have h1 : line b c = line p b :=
        line_eq_of_mem (pair_subset_line p b (by simp)) hc_pb hcb.symm
      have h2 : line b c = line b y :=
        line_eq_of_mem (pair_subset_line b y (by simp)) hc_by hcb.symm
      have hy_aα : y ∈ line a α := hpb_eq ▸ h1 ▸ h2 ▸ pair_subset_line b y (by simp)
      have hEqL : line a α = L := IsLine.eq_of_mem_two hline_aα hL hx_aα hy_aα hxL hyL hyx.symm
      exact hdisj.le_bot ⟨hEqL ▸ hb_aα, hbL'⟩
    have hT1 : IsTriangle p b c := isTriangle_of_not_mem_line hpb hc_not_pb
    have hb'_not_a'c' : b' ∉ line a' c' := fun h => by
      have ha'c'_L' : line a' c' = L' := hL'.line_eq ha'L' hc'L' hc'a'.symm
      have hb'L' : b' ∈ L' := ha'c'_L' ▸ h
      have h1 : line a' b' = L' := hL'.line_eq ha'L' hb'L' hb'a'.symm
      have h2 : line a' b' = line x a' :=
        line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'a'.symm
      exact hdisj.le_bot ⟨hxL, h1 ▸ h2 ▸ pair_subset_line x a' (by simp)⟩
    have hT2 : IsTriangle a' b' c' := isTriangle_of_not_mem_line hb'a'.symm (fun h =>
      hb'_not_a'c' (by
        have h1 : line a' c' = line a' b' :=
          line_eq_of_mem (pair_subset_line a' b' (by simp)) h hc'a'.symm
        rw [h1]; exact pair_subset_line a' b' (by simp)))
    have hdisjT : DisjointTriangles p b c a' b' c' := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u ⟨hu1, hu2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
      rcases hu1 with rfl | rfl | rfl
      · rcases hu2 with rfl | rfl | rfl
        · exact hpa' rfl
        · exact hb_not_xa' (by
            have h2 : line x u = line x a' :=
              line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'x.symm
            have h3 : line x u = line a α :=
              hline_aα.line_eq hx_aα hp_aα hb'x.symm
            exact h2 ▸ h3 ▸ hb_aα)
        · exact hpL' hc'L'
      · rcases hu2 with rfl | rfl | rfl
        · exact ha'b rfl
        · exact hbb' rfl
        · exact hc'b rfl
      · rcases hu2 with rfl | rfl | rfl
        · exact hdisj.le_bot ⟨hyL, by
            have h1 : line b u = L' := hL'.line_eq hbL' ha'L' ha'b.symm
            have h2 : line b u = line b y :=
              line_eq_of_mem (pair_subset_line b y (by simp)) hc_by ha'b.symm
            rw [← h1, h2]; exact pair_subset_line b y (by simp)⟩
        · exact hy_not_bb' (by
            have h1 : line b u = line b y :=
              line_eq_of_mem (pair_subset_line b y (by simp)) hc_by hbb'
            rw [h1]; exact pair_subset_line b y (by simp))
        · exact hcc' rfl
    have hq_pa'_eq : line q p = line q a' :=
      (line_eq_of_mem hq_pa' (pair_subset_line p a' (by simp)) hqp).trans
        (line_eq_of_mem hq_pa' (pair_subset_line p a' (by simp)) hqa').symm
    have hq_bb'_eq : line q b = line q b' :=
      (line_eq_of_mem hq_bb' (pair_subset_line b b' (by simp)) hqb).trans
        (line_eq_of_mem hq_bb' (pair_subset_line b b' (by simp)) hqb').symm
    have hq_cc'_eq : line q c = line q c' :=
      line_eq_of_mem (pair_subset_line q c' (by simp)) hc_qc' hcq.symm
    have hpersp : ArePerspectiveFrom q p b c a' b' c' :=
      ⟨hT1, hT2, ⟨q, p, hqp, rfl⟩, ⟨q, b, hqb, rfl⟩, ⟨q, c, hcq.symm, rfl⟩,
       hq_pa'_eq, hq_bb'_eq, hq_cc'_eq,
       fun heq => hpa'_not_b (by
         have hb_qp : b ∈ line q p := by rw [heq]; exact pair_subset_line q b (by simp)
         have h1 : line q p = line p a' :=
           line_eq_of_mem hq_pa' (pair_subset_line p a' (by simp)) hqp
         exact h1 ▸ hb_qp),
       fun heq => hpL' (by
         have h1 : line q p = line p a' :=
           line_eq_of_mem hq_pa' (pair_subset_line p a' (by simp)) hqp
         have hc'_pa' : c' ∈ line p a' := by
           rw [← h1, heq, hq_cc'_eq]; exact pair_subset_line q c' (by simp)
         have h2 : line a' c' = line p a' :=
           line_eq_of_mem (pair_subset_line p a' (by simp)) hc'_pa' hc'a'.symm
         have h3 : line a' c' = L' := hL'.line_eq ha'L' hc'L' hc'a'.symm
         rw [← h3, h2]; exact pair_subset_line p a' (by simp)),
       fun heq => hc'_not_bb' (by
         have hc'_qb : c' ∈ line q b := by
           rw [heq, hq_cc'_eq]; exact pair_subset_line q c' (by simp)
         have h1 : line q b = line b b' :=
           line_eq_of_mem hq_bb' (pair_subset_line b b' (by simp)) hqb
         exact h1 ▸ hc'_qb)⟩
    have hb_a'c' : b ∈ line a' c' := (hL'.line_eq ha'L' hc'L' hc'a'.symm).symm ▸ hbL'
    have hx_in : x ∈ line p b ∩ line a' b' :=
      ⟨hxb_p, (line_eq_of_mem (pair_subset_line x a' (by simp)) hb'_xa' hb'a'.symm).symm ▸
        pair_subset_line x a' (by simp)⟩
    have hy_in : y ∈ line b c ∩ line b' c' := by
      have hb'c' : b' ≠ c' := fun h =>
        hc'_not_bb' (by rw [← h]; exact pair_subset_line b b' (by simp))
      have hbc : line b c = line b y :=
        line_eq_of_mem (pair_subset_line b y (by simp)) hc_by hcb.symm
      have hb'c'_eq : line b' c' = line y b' :=
        line_eq_of_mem (pair_subset_line y b' (by simp)) hc'_yb' hb'c'
      exact ⟨by rw [hbc]; exact pair_subset_line b y (by simp),
             by rw [hb'c'_eq]; exact pair_subset_line y b' (by simp)⟩
    have hsub := moufang_third_inter_subset_line hM hdisjT hpersp hb_a'c' hx_in hy_in hyx.symm
    obtain ⟨w, hw_pc, hwL'⟩ := hpI c hcp
    have hw_a'c' : w ∈ line a' c' := (hL'.line_eq ha'L' hc'L' hc'a'.symm).symm ▸ hwL'
    have hw_xy : w ∈ line x y := hsub ⟨hw_pc, hw_a'c'⟩
    have hxy_L : line x y = L := hL.line_eq hxL hyL hyx.symm
    exact hdisj.le_bot ⟨hxy_L ▸ hw_xy, hwL'⟩
  rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨b, y, hyb.symm, rfl⟩
    ⟨c', o, hoc'.symm, rfl⟩ ⟨c', o', ho'c'.symm, rfl⟩ hc'_not_by
    (pair_subset_line c' o (by simp)) (pair_subset_line c' o' (by simp)) hlines_ne with h | h
  · rw [line_comm] at h
    exact hsymm a o ha.1 ha.2 (pair_subset_line a α (by simp)) hba.symm hxa.symm ha'a.symm
      ho_bb' ho_aa' hoc' h
  · rw [line_comm] at h
    exact hsymm α o' hα.1 hα.2 (pair_subset_line a α (by simp)) hbα.symm hxα.symm ha'α.symm
      ho'_bb' ho'_αa' ho'c' h

/-- **Claim 10.6.12**: Under the hypotheses of Lemma 10.6.11 (disjoint lines `L, L'` and a point
`a ∉ L ∪ L'` whose lines all meet `L'`), for any `b ∈ L'` and `y ∈ L \ line a b`, the set
`{z ∈ L' \ {b} | ∀ w ≠ z, (line w z ∩ line b y).Nonempty}` has at most one point. -/
theorem claim_10_6_12 (hInf : IsLong X ℵ₀) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    (hM : IsMoufang X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L')
    {a : X} (haL : a ∉ L) (haL' : a ∉ L')
    (haI : ∀ w : X, w ≠ a → (line a w ∩ L').Nonempty)
    {b y : X} (hbL' : b ∈ L') (hyL : y ∈ L) (hy_ab : y ∉ line a b) :
    {z : X | z ∈ L' ∧ z ≠ b ∧ ∀ w : X, w ≠ z → (line w z ∩ line b y).Nonempty}.Subsingleton := by
  intro c' hc' c'' hc''
  by_contra hc'c''
  have hab : a ≠ b := fun h => haL' (h ▸ hbL')
  have hab_ne_L' : line a b ≠ L' := fun h => haL' (h ▸ pair_subset_line a b (by simp))
  obtain ⟨x, ⟨hx_ab, hxL⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL' hL ⟨a, b, hab, rfl⟩ hdisj.symm
      ⟨pair_subset_line a b (by simp), hbL'⟩ hab_ne_L'
  have hxy : x ≠ y := fun h => hy_ab (h ▸ hx_ab)
  have hxb : x ≠ b := fun h => hdisj.le_bot ⟨hxL, h ▸ hbL'⟩
  have hyb : y ≠ b := fun h => hdisj.le_bot ⟨hyL, h ▸ hbL'⟩
  have hxa : x ≠ a := fun h => haL (h ▸ hxL)
  have hyc' : y ≠ c' := fun h => hdisj.le_bot ⟨hyL, h ▸ hc'.1⟩
  have hyc'' : y ≠ c'' := fun h => hdisj.le_bot ⟨hyL, h ▸ hc''.1⟩
  have hb_not_yc' : b ∉ line y c' := fun h => by
    have h1 : line b c' = L' := hL'.line_eq hbL' hc'.1 hc'.2.1.symm
    have h2 : line b c' = line y c' :=
      line_eq_of_mem h (pair_subset_line y c' (by simp)) hc'.2.1.symm
    exact hdisj.le_bot ⟨hyL, h1 ▸ h2 ▸ pair_subset_line y c' (by simp)⟩
  have hb_not_yc'' : b ∉ line y c'' := fun h => by
    have h1 : line b c'' = L' := hL'.line_eq hbL' hc''.1 hc''.2.1.symm
    have h2 : line b c'' = line y c'' :=
      line_eq_of_mem h (pair_subset_line y c'' (by simp)) hc''.2.1.symm
    exact hdisj.le_bot ⟨hyL, h1 ▸ h2 ▸ pair_subset_line y c'' (by simp)⟩
  -- Pick p ∈ L \ {x, y} such that line b p meets both line y c' and line y c''
  have hBad1 : {p : X | p ∈ L ∧ line b p ∩ line y c' = ∅}.Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hbp₁ : b ≠ p₁ := fun h => hdisj.le_bot ⟨hp₁.1, h ▸ hbL'⟩
    have hbp₂ : b ≠ p₂ := fun h => hdisj.le_bot ⟨hp₂.1, h ▸ hbL'⟩
    have hneL : line b p₁ ≠ line b p₂ := fun heq => by
      have h1 : line p₁ p₂ = line b p₁ :=
        line_eq_of_mem (pair_subset_line b p₁ (by simp))
          (heq ▸ pair_subset_line b p₂ (by simp)) hne
      have h2 : line p₁ p₂ = L := hL.line_eq hp₁.1 hp₂.1 hne
      exact hdisj.le_bot ⟨h2 ▸ h1 ▸ pair_subset_line b p₁ (by simp), hbL'⟩
    rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨y, c', hyc', rfl⟩
      ⟨b, p₁, hbp₁, rfl⟩ ⟨b, p₂, hbp₂, rfl⟩ hb_not_yc'
      (pair_subset_line b p₁ (by simp)) (pair_subset_line b p₂ (by simp)) hneL with h | h
    · exact Set.notMem_empty h.choose (hp₁.2 ▸ h.choose_spec)
    · exact Set.notMem_empty h.choose (hp₂.2 ▸ h.choose_spec)
  have hBad2 : {p : X | p ∈ L ∧ line b p ∩ line y c'' = ∅}.Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hbp₁ : b ≠ p₁ := fun h => hdisj.le_bot ⟨hp₁.1, h ▸ hbL'⟩
    have hbp₂ : b ≠ p₂ := fun h => hdisj.le_bot ⟨hp₂.1, h ▸ hbL'⟩
    have hneL : line b p₁ ≠ line b p₂ := fun heq => by
      have h1 : line p₁ p₂ = line b p₁ :=
        line_eq_of_mem (pair_subset_line b p₁ (by simp))
          (heq ▸ pair_subset_line b p₂ (by simp)) hne
      have h2 : line p₁ p₂ = L := hL.line_eq hp₁.1 hp₂.1 hne
      exact hdisj.le_bot ⟨h2 ▸ h1 ▸ pair_subset_line b p₁ (by simp), hbL'⟩
    rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨y, c'', hyc'', rfl⟩
      ⟨b, p₁, hbp₁, rfl⟩ ⟨b, p₂, hbp₂, rfl⟩ hb_not_yc''
      (pair_subset_line b p₁ (by simp)) (pair_subset_line b p₂ (by simp)) hneL with h | h
    · exact Set.notMem_empty h.choose (hp₁.2 ▸ h.choose_spec)
    · exact Set.notMem_empty h.choose (hp₂.2 ▸ h.choose_spec)
  have hL_eq : L = line x y := (hL.line_eq hxL hyL hxy).symm
  have hForb : ({x, y} ∪ {p : X | p ∈ L ∧ line b p ∩ line y c' = ∅} ∪
      {p : X | p ∈ L ∧ line b p ∩ line y c'' = ∅}).Finite :=
    ((Set.finite_singleton x).union (Set.finite_singleton y) |>.union hBad1.finite).union
      hBad2.finite
  obtain ⟨p, hp_xy, hp_not⟩ := exists_mem_line_not_mem_finite hInf hxy hForb
  have hpL : p ∈ L := hL_eq ▸ hp_xy
  have hpx : p ≠ x := fun h => hp_not (Or.inl (Or.inl (Or.inl h)))
  have hpy : p ≠ y := fun h => hp_not (Or.inl (Or.inl (Or.inr h)))
  have hbp : b ≠ p := fun h => hdisj.le_bot ⟨hpL, h ▸ hbL'⟩
  let Λ : Set X := line b p
  have hΛ : IsLine Λ := ⟨b, p, hbp, rfl⟩
  have hbΛ : b ∈ Λ := pair_subset_line b p (by simp)
  have hpΛ : p ∈ Λ := pair_subset_line b p (by simp)
  have hΛ_ne_L : Λ ≠ L := fun h => hdisj.le_bot ⟨h ▸ hbΛ, hbL'⟩
  have hΛ_ne_L' : Λ ≠ L' := fun h => hdisj.le_bot ⟨hpL, h ▸ hpΛ⟩
  have hx_not_Λ : x ∉ Λ := fun hxΛ =>
    hpx (by
      by_contra hne
      exact hΛ_ne_L (IsLine.eq_of_mem_two hΛ hL hpΛ hxΛ hpL hxL hne))
  have hy_not_Λ : y ∉ Λ := fun hyΛ =>
    hpy (by
      by_contra hne
      exact hΛ_ne_L (IsLine.eq_of_mem_two hΛ hL hpΛ hyΛ hpL hyL hne))
  have ha_not_Λ : a ∉ Λ := fun haΛ =>
    hx_not_Λ (by
      have hEq : Λ = line a b := IsLine.eq_of_mem_two hΛ ⟨a, b, hab, rfl⟩
        haΛ hbΛ (pair_subset_line a b (by simp)) (pair_subset_line a b (by simp)) hab
      exact hEq ▸ hx_ab)
  have hb'_ex : (Λ ∩ line y c').Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hp_not (Or.inl (Or.inr ⟨hpL, h⟩))
  have hb''_ex : (Λ ∩ line y c'').Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hp_not (Or.inr ⟨hpL, h⟩)
  obtain ⟨b', hb'Λ, hb'_yc'⟩ := hb'_ex
  obtain ⟨b'', hb''Λ, hb''_yc''⟩ := hb''_ex
  have hb'_not_L : b' ∉ L := fun hb'L => by
    have hb'y : b' = y := by
      by_contra hne
      have hEq : L = line y c' :=
        IsLine.eq_of_mem_two hL ⟨y, c', hyc', rfl⟩ hb'L hyL hb'_yc'
          (pair_subset_line y c' (by simp)) hne
      exact hdisj.le_bot ⟨hEq ▸ pair_subset_line y c' (by simp), hc'.1⟩
    exact hy_not_Λ (hb'y ▸ hb'Λ)
  have hb''_not_L : b'' ∉ L := fun hb''L => by
    have hb''y : b'' = y := by
      by_contra hne
      have hEq : L = line y c'' :=
        IsLine.eq_of_mem_two hL ⟨y, c'', hyc'', rfl⟩ hb''L hyL hb''_yc''
          (pair_subset_line y c'' (by simp)) hne
      exact hdisj.le_bot ⟨hEq ▸ pair_subset_line y c'' (by simp), hc''.1⟩
    exact hy_not_Λ (hb''y ▸ hb''Λ)
  have hb'b'' : b' ≠ b'' := fun h => by
    have hb'y : b' = y := by
      by_contra hne
      have hEq : line y c' = line y c'' :=
        IsLine.eq_of_mem_two ⟨y, c', hyc', rfl⟩ ⟨y, c'', hyc'', rfl⟩
          hb'_yc' (pair_subset_line y c' (by simp))
          (h ▸ hb''_yc'') (pair_subset_line y c'' (by simp)) hne
      have hc''_in : c'' ∈ line y c' := hEq ▸ pair_subset_line y c'' (by simp)
      have hEq2 : L' = line y c' :=
        IsLine.eq_of_mem_two hL' ⟨y, c', hyc', rfl⟩ hc'.1 hc''.1
          (pair_subset_line y c' (by simp)) hc''_in hc'c''
      exact hdisj.le_bot ⟨hyL, hEq2 ▸ pair_subset_line y c' (by simp)⟩
    exact hy_not_Λ (hb'y ▸ hb'Λ)
  have hxb' : x ≠ b' := fun h => hb'_not_L (h ▸ hxL)
  have hxb'' : x ≠ b'' := fun h => hb''_not_L (h ▸ hxL)
  obtain ⟨a', ⟨ha'_xb', ha'L'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL hL' ⟨x, b', hxb', rfl⟩ hdisj
      ⟨pair_subset_line x b' (by simp), hxL⟩
      (fun h => hb'_not_L (h ▸ pair_subset_line x b' (by simp)))
  obtain ⟨a'', ⟨ha''_xb'', ha''L'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL hL' ⟨x, b'', hxb'', rfl⟩ hdisj
      ⟨pair_subset_line x b'' (by simp), hxL⟩
      (fun h => hb''_not_L (h ▸ pair_subset_line x b'' (by simp)))
  have ha'a'' : a' ≠ a'' := fun h => by
    have ha'x : a' ≠ x := fun h2 => hdisj.le_bot ⟨h2 ▸ hxL, ha'L'⟩
    have hEq : line x b' = line x b'' :=
      IsLine.eq_of_mem_two ⟨x, b', hxb', rfl⟩ ⟨x, b'', hxb'', rfl⟩
        (pair_subset_line x b' (by simp)) ha'_xb'
        (pair_subset_line x b'' (by simp)) (h ▸ ha''_xb'') ha'x.symm
    have hEq2 : line x b' = Λ :=
      IsLine.eq_of_mem_two ⟨x, b', hxb', rfl⟩ hΛ
        (pair_subset_line x b' (by simp)) (hEq ▸ pair_subset_line x b'' (by simp))
        hb'Λ hb''Λ hb'b''
    exact hx_not_Λ (hEq2 ▸ pair_subset_line x b' (by simp))
  have haa' : a ≠ a' := fun h => haL' (h ▸ ha'L')
  have haa'' : a ≠ a'' := fun h => haL' (h ▸ ha''L')
  have haa'_ne : line a a' ≠ line a a'' := fun heq => by
    have ha''_in : a'' ∈ line a a' := heq ▸ pair_subset_line a a'' (by simp)
    have hEq : L' = line a a' :=
      IsLine.eq_of_mem_two hL' ⟨a, a', haa', rfl⟩ ha'L' ha''L'
        (pair_subset_line a a' (by simp)) ha''_in ha'a''
    exact haL' (hEq ▸ pair_subset_line a a' (by simp))
  -- Symmetric finish once (line a a₀ ∩ Λ).Nonempty for (c₀, b₀, a₀)
  have hfinish : ∀ (c₀ b₀ a₀ : X),
      c₀ ∈ L' → c₀ ≠ b → (∀ w : X, w ≠ c₀ → (line w c₀ ∩ line b y).Nonempty) →
      b₀ ∈ Λ → b₀ ∈ line y c₀ → b₀ ∉ L →
      a₀ ∈ line x b₀ → a₀ ∈ L' →
      (line a a₀ ∩ Λ).Nonempty → False := by
    intro c₀ b₀ a₀ hc₀L' hc₀b hc₀I hb₀Λ hb₀_yc₀ hb₀_not_L ha₀_xb₀ ha₀L' ⟨o, ho_aa₀, hoΛ⟩
    have hb₀b : b₀ ≠ b := fun h => by
      have hb_yc₀ : b ∈ line y c₀ := h ▸ hb₀_yc₀
      have hEq : L' = line y c₀ :=
        IsLine.eq_of_mem_two hL' ⟨y, c₀, fun h2 => hdisj.le_bot ⟨hyL, h2 ▸ hc₀L'⟩, rfl⟩
          hbL' hc₀L' hb_yc₀ (pair_subset_line y c₀ (by simp)) hc₀b.symm
      exact hdisj.le_bot ⟨hyL, hEq ▸ pair_subset_line y c₀ (by simp)⟩
    have ha₀b : a₀ ≠ b := fun h => by
      have hxb₀ : x ≠ b₀ := fun h2 => hb₀_not_L (h2 ▸ hxL)
      have hEq : line x b₀ = Λ :=
        IsLine.eq_of_mem_two ⟨x, b₀, hxb₀, rfl⟩ hΛ
          (h ▸ ha₀_xb₀) (pair_subset_line x b₀ (by simp)) hbΛ hb₀Λ hb₀b.symm
      exact hx_not_Λ (hEq ▸ pair_subset_line x b₀ (by simp))
    have ha₀c₀ : a₀ ≠ c₀ := fun h => by
      have hxb₀ : x ≠ b₀ := fun h2 => hb₀_not_L (h2 ▸ hxL)
      have hyc₀ : y ≠ c₀ := fun h2 => hdisj.le_bot ⟨hyL, h2 ▸ hc₀L'⟩
      have hb₀c₀ : b₀ ≠ c₀ := fun h2 =>
        hc₀b (by
          by_contra hne
          exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h2 ▸ hb₀Λ) hbΛ hc₀L' hbL' hne))
      have hEq : line x b₀ = line y c₀ :=
        IsLine.eq_of_mem_two ⟨x, b₀, hxb₀, rfl⟩ ⟨y, c₀, hyc₀, rfl⟩
          (pair_subset_line x b₀ (by simp)) (h ▸ ha₀_xb₀)
          hb₀_yc₀ (pair_subset_line y c₀ (by simp)) hb₀c₀
      have hEq2 : L = line x b₀ :=
        IsLine.eq_of_mem_two hL ⟨x, b₀, hxb₀, rfl⟩ hxL hyL
          (pair_subset_line x b₀ (by simp)) (hEq ▸ pair_subset_line y c₀ (by simp)) hxy
      exact hb₀_not_L (hEq2 ▸ pair_subset_line x b₀ (by simp))
    have hoc₀ : o ≠ c₀ := fun h =>
      hc₀b (by
        by_contra hne
        exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h ▸ hoΛ) hbΛ hc₀L' hbL' hne))
    obtain ⟨c, hc_oc₀, hc_by⟩ := hc₀I o hoc₀
    have haa₀ : a ≠ a₀ := fun h => haL' (h ▸ ha₀L')
    have hoa : o ≠ a := fun h => ha_not_Λ (h ▸ hoΛ)
    have hoa₀ : o ≠ a₀ := fun h => ha₀b (by
      by_contra hne
      exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h ▸ hoΛ) hbΛ ha₀L' hbL' hne))
    have hob : o ≠ b := fun h => by
      have hb_aa₀ : b ∈ line a a₀ := h ▸ ho_aa₀
      have hEq : L' = line a a₀ :=
        IsLine.eq_of_mem_two hL' ⟨a, a₀, haa₀, rfl⟩ hbL' ha₀L'
          hb_aa₀ (pair_subset_line a a₀ (by simp)) ha₀b.symm
      exact haL' (hEq ▸ pair_subset_line a a₀ (by simp))
    have hob₀ : o ≠ b₀ := fun h => by
      have hxb₀ : x ≠ b₀ := fun h2 => hb₀_not_L (h2 ▸ hxL)
      have hb₀a₀ : b₀ ≠ a₀ := fun h2 => ha₀b (by
        by_contra hne
        exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h2 ▸ hb₀Λ) hbΛ ha₀L' hbL' hne))
      have hEq : line a a₀ = line x b₀ :=
        IsLine.eq_of_mem_two ⟨a, a₀, haa₀, rfl⟩ ⟨x, b₀, hxb₀, rfl⟩
          (h ▸ ho_aa₀) (pair_subset_line a a₀ (by simp))
          (pair_subset_line x b₀ (by simp)) ha₀_xb₀ hb₀a₀
      have hEq2 : line a b = line a a₀ :=
        IsLine.eq_of_mem_two ⟨a, b, hab, rfl⟩ ⟨a, a₀, haa₀, rfl⟩
          (pair_subset_line a b (by simp)) hx_ab
          (pair_subset_line a a₀ (by simp)) (hEq ▸ pair_subset_line x b₀ (by simp)) hxa.symm
      exact ha₀b (by
        by_contra hne
        exact hab_ne_L' (IsLine.eq_of_mem_two ⟨a, b, hab, rfl⟩ hL'
          (pair_subset_line a b (by simp)) (hEq2 ▸ pair_subset_line a a₀ (by simp))
          hbL' ha₀L' (Ne.symm hne)))
    have hoc : o ≠ c := fun h => hy_not_Λ (by
      have ho_by : o ∈ line b y := h ▸ hc_by
      have hEq : line b y = Λ :=
        IsLine.eq_of_mem_two ⟨b, y, hyb.symm, rfl⟩ hΛ
          (pair_subset_line b y (by simp)) ho_by hbΛ hoΛ hob.symm
      exact hEq ▸ pair_subset_line b y (by simp))
    have hcb : c ≠ b := fun h => by
      have hb_oc₀ : b ∈ line o c₀ := h ▸ hc_oc₀
      have hEq : Λ = line o c₀ :=
        IsLine.eq_of_mem_two hΛ ⟨o, c₀, hoc₀, rfl⟩ hoΛ hbΛ
          (pair_subset_line o c₀ (by simp)) hb_oc₀ hob
      exact hc₀b (by
        by_contra hne
        exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL'
          (hEq ▸ pair_subset_line o c₀ (by simp)) hbΛ hc₀L' hbL' hne))
    have hc_not_ab : c ∉ line a b := fun hc_ab => by
      have hEq : line a b = line b y :=
        IsLine.eq_of_mem_two ⟨a, b, hab, rfl⟩ ⟨b, y, hyb.symm, rfl⟩
          (pair_subset_line a b (by simp)) hc_ab (pair_subset_line b y (by simp)) hc_by hcb.symm
      exact hy_ab (hEq ▸ pair_subset_line b y (by simp))
    have hT1 : IsTriangle a b c := isTriangle_of_not_mem_line hab hc_not_ab
    have hb₀_not_L' : b₀ ∉ L' := fun hb₀L' =>
      hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' hbΛ hb₀Λ hbL' hb₀L' hb₀b.symm)
    have hT2 : IsTriangle a₀ b₀ c₀ :=
      isTriangle_of_not_mem_line (fun h => hb₀_not_L' (h ▸ ha₀L')) (fun hc₀_a₀b₀ => by
        have hEq : L' = line a₀ b₀ :=
          IsLine.eq_of_mem_two hL' ⟨a₀, b₀, fun h => hb₀_not_L' (h ▸ ha₀L'), rfl⟩
            ha₀L' hc₀L' (pair_subset_line a₀ b₀ (by simp)) hc₀_a₀b₀ ha₀c₀
        exact hb₀_not_L' (hEq ▸ pair_subset_line a₀ b₀ (by simp)))
    have hdisjT : DisjointTriangles a b c a₀ b₀ c₀ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u ⟨hu1, hu2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
      rcases hu1 with rfl | rfl | rfl
      · rcases hu2 with rfl | rfl | rfl
        · exact haa₀ rfl
        · exact ha_not_Λ hb₀Λ
        · exact haL' hc₀L'
      · rcases hu2 with rfl | rfl | rfl
        · exact ha₀b rfl
        · exact hb₀b rfl
        · exact hc₀b rfl
      · rcases hu2 with rfl | rfl | rfl
        · exact ha₀b (by
            have hEq : L' = line b y :=
              IsLine.eq_of_mem_two hL' ⟨b, y, hyb.symm, rfl⟩ hbL' ha₀L'
                (pair_subset_line b y (by simp)) hc_by hcb.symm
            exact absurd (hEq ▸ pair_subset_line b y (by simp))
              (fun hyL' => hdisj.le_bot ⟨hyL, hyL'⟩))
        · exact hy_not_Λ (by
            have hEq : Λ = line b y :=
              IsLine.eq_of_mem_two hΛ ⟨b, y, hyb.symm, rfl⟩ hbΛ hb₀Λ
                (pair_subset_line b y (by simp)) hc_by hcb.symm
            exact hEq ▸ pair_subset_line b y (by simp))
        · exact hc₀b (by
            have hEq : L' = line b y :=
              IsLine.eq_of_mem_two hL' ⟨b, y, hyb.symm, rfl⟩ hbL' hc₀L'
                (pair_subset_line b y (by simp)) hc_by hcb.symm
            exact absurd (hEq ▸ pair_subset_line b y (by simp))
              (fun hyL' => hdisj.le_bot ⟨hyL, hyL'⟩))
    have ho_aa₀_eq : line o a = line o a₀ :=
      (line_eq_of_mem ho_aa₀ (pair_subset_line a a₀ (by simp)) hoa).trans
        (line_eq_of_mem ho_aa₀ (pair_subset_line a a₀ (by simp)) hoa₀).symm
    have ho_bb₀_eq : line o b = line o b₀ :=
      (hΛ.line_eq hoΛ hbΛ hob).trans (hΛ.line_eq hoΛ hb₀Λ hob₀).symm
    have ho_cc₀_eq : line o c = line o c₀ :=
      line_eq_of_mem (pair_subset_line o c₀ (by simp)) hc_oc₀ hoc
    have hpersp : ArePerspectiveFrom o a b c a₀ b₀ c₀ :=
      ⟨hT1, hT2, ⟨o, a, hoa, rfl⟩, ⟨o, b, hob, rfl⟩, ⟨o, c, hoc, rfl⟩,
       ho_aa₀_eq, ho_bb₀_eq, ho_cc₀_eq,
       fun heq => ha_not_Λ (by
         have h1 : line o b = Λ := hΛ.line_eq hoΛ hbΛ hob
         rw [← h1, ← heq]; exact pair_subset_line o a (by simp)),
       fun heq => haL' (by
         have h1 : line o a = line a a₀ :=
           line_eq_of_mem ho_aa₀ (pair_subset_line a a₀ (by simp)) hoa
         have hc₀_aa₀ : c₀ ∈ line a a₀ := by
           rw [← h1, heq, ho_cc₀_eq]; exact pair_subset_line o c₀ (by simp)
         have hEq : L' = line a a₀ :=
           IsLine.eq_of_mem_two hL' ⟨a, a₀, haa₀, rfl⟩ ha₀L' hc₀L'
             (pair_subset_line a a₀ (by simp)) hc₀_aa₀ ha₀c₀
         rw [hEq]; exact pair_subset_line a a₀ (by simp)),
       fun heq => hc₀b (by
         have h1 : line o b = Λ := hΛ.line_eq hoΛ hbΛ hob
         have hc₀Λ : c₀ ∈ Λ := by
           rw [← h1, heq, ho_cc₀_eq]; exact pair_subset_line o c₀ (by simp)
         by_contra hne
         exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' hc₀Λ hbΛ hc₀L' hbL' hne))⟩
    have hb_a₀c₀ : b ∈ line a₀ c₀ := (hL'.line_eq ha₀L' hc₀L' ha₀c₀).symm ▸ hbL'
    have hx_in : x ∈ line a b ∩ line a₀ b₀ := by
      have hEq : line a₀ b₀ = line x b₀ :=
        line_eq_of_mem ha₀_xb₀ (pair_subset_line x b₀ (by simp))
          (fun h => hb₀_not_L' (h ▸ ha₀L'))
      exact ⟨hx_ab, hEq ▸ pair_subset_line x b₀ (by simp)⟩
    have hy_in : y ∈ line b c ∩ line b₀ c₀ := by
      have hEq1 : line b c = line b y :=
        line_eq_of_mem (pair_subset_line b y (by simp)) hc_by hcb.symm
      have hEq2 : line b₀ c₀ = line y c₀ :=
        line_eq_of_mem hb₀_yc₀ (pair_subset_line y c₀ (by simp))
          (fun h => hb₀_not_L' (h ▸ hc₀L'))
      exact ⟨hEq1 ▸ pair_subset_line b y (by simp), hEq2 ▸ pair_subset_line y c₀ (by simp)⟩
    have hsub := moufang_third_inter_subset_line hM hdisjT hpersp hb_a₀c₀ hx_in hy_in hxy
    have hca : c ≠ a := hT1.ne_ac.symm
    obtain ⟨w, hw_ac, hwL'⟩ := haI c hca
    have hw_a₀c₀ : w ∈ line a₀ c₀ := (hL'.line_eq ha₀L' hc₀L' ha₀c₀).symm ▸ hwL'
    exact hdisj.le_bot ⟨hL_eq.symm ▸ hsub ⟨hw_ac, hw_a₀c₀⟩, hwL'⟩
  rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane hΛ
    ⟨a, a', haa', rfl⟩ ⟨a, a'', haa'', rfl⟩ ha_not_Λ
    (pair_subset_line a a' (by simp)) (pair_subset_line a a'' (by simp)) haa'_ne with h | h
  · exact hfinish c' b' a' hc'.1 hc'.2.1 hc'.2.2 hb'Λ hb'_yc' hb'_not_L ha'_xb' ha'L' h
  · exact hfinish c'' b'' a'' hc''.1 hc''.2.1 hc''.2.2 hb''Λ hb''_yc'' hb''_not_L ha''_xb'' ha''L' h

/-- **Claim 10.6.13**: Under the hypotheses of Lemma 10.6.11, for any `b ∈ L'`, the set
`{z ∈ L' \ {b} | ∀ w ≠ z, (line w z ∩ line a b).Nonempty}` has at most one point. -/
theorem claim_10_6_13 (hInf : IsLong X ℵ₀) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X)
    (hM : IsMoufang X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L')
    {a : X} (haL : a ∉ L) (haL' : a ∉ L')
    (haI : ∀ w : X, w ≠ a → (line a w ∩ L').Nonempty)
    {b : X} (hbL' : b ∈ L') :
    {z : X | z ∈ L' ∧ z ≠ b ∧ ∀ w : X, w ≠ z → (line w z ∩ line a b).Nonempty}.Subsingleton := by
  intro a' ha' a'' ha''
  by_contra ha'a''
  have hab : a ≠ b := fun h => haL' (h ▸ hbL')
  have hab_ne_L' : line a b ≠ L' := fun h => haL' (h ▸ pair_subset_line a b (by simp))
  obtain ⟨x, ⟨hx_ab, hxL⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL' hL ⟨a, b, hab, rfl⟩ hdisj.symm
      ⟨pair_subset_line a b (by simp), hbL'⟩ hab_ne_L'
  -- Pick α ∈ line a b \ {a, b, x}
  obtain ⟨α, hα_ab, hα_not⟩ := exists_mem_line_not_mem_finite hInf hab
    (((Set.finite_singleton a).union (Set.finite_singleton b)).union (Set.finite_singleton x))
  have hαa : α ≠ a := fun h => hα_not (Or.inl (Or.inl h))
  have hαb : α ≠ b := fun h => hα_not (Or.inl (Or.inr h))
  have hαx : α ≠ x := fun h => hα_not (Or.inr h)
  have hα_not_L' : α ∉ L' := fun hαL' =>
    hab_ne_L' (IsLine.eq_of_mem_two ⟨a, b, hab, rfl⟩ hL' hα_ab
      (pair_subset_line a b (by simp)) hαL' hbL' hαb)
  have hα_ab_eq : line α b = line a b :=
    line_eq_of_mem hα_ab (pair_subset_line a b (by simp)) hαb
  -- By Claim 10.6.10, α has a line L'' disjoint from L'
  have hL''_ex : ∃ u : X, u ≠ α ∧ line α u ∩ L' = ∅ := by
    by_contra hall
    push Not at hall
    have hsub := subsingleton_all_intersecting_of_isMoufang hInf hProcl hPlane hM hL hL' hdisj
    have hα_in : α ∈ {u : X | u ∉ L' ∧ ∀ w : X, w ≠ u → (line u w ∩ L').Nonempty} :=
      ⟨hα_not_L', hall⟩
    have ha_in : a ∈ {u : X | u ∉ L' ∧ ∀ w : X, w ≠ u → (line u w ∩ L').Nonempty} :=
      ⟨haL', haI⟩
    exact hαa (hsub hα_in ha_in)
  obtain ⟨u₀, hu₀α, hL''_disj_eq⟩ := hL''_ex
  let L'' : Set X := line α u₀
  have hL'' : IsLine L'' := ⟨α, u₀, hu₀α.symm, rfl⟩
  have hαL'' : α ∈ L'' := pair_subset_line α u₀ (by simp)
  have hL''_disj : Disjoint L'' L' := Set.disjoint_iff_inter_eq_empty.mpr hL''_disj_eq
  have hαa' : α ≠ a' := fun h => hα_not_L' (h ▸ ha'.1)
  have hαa'' : α ≠ a'' := fun h => hα_not_L' (h ▸ ha''.1)
  have hb_not_αa' : b ∉ line α a' := fun h => by
    have hEq : L' = line α a' :=
      IsLine.eq_of_mem_two hL' ⟨α, a', hαa', rfl⟩ hbL' ha'.1 h
        (pair_subset_line α a' (by simp)) ha'.2.1.symm
    exact hα_not_L' (hEq ▸ pair_subset_line α a' (by simp))
  have hb_not_αa'' : b ∉ line α a'' := fun h => by
    have hEq : L' = line α a'' :=
      IsLine.eq_of_mem_two hL' ⟨α, a'', hαa'', rfl⟩ hbL' ha''.1 h
        (pair_subset_line α a'' (by simp)) ha''.2.1.symm
    exact hα_not_L' (hEq ▸ pair_subset_line α a'' (by simp))
  -- Pick p ∈ L'' \ {α} such that line b p meets both line α a' and line α a''
  have hBad1 : {p : X | p ∈ L'' ∧ line b p ∩ line α a' = ∅}.Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hbp₁ : b ≠ p₁ := fun h => hL''_disj.le_bot ⟨hp₁.1, h ▸ hbL'⟩
    have hbp₂ : b ≠ p₂ := fun h => hL''_disj.le_bot ⟨hp₂.1, h ▸ hbL'⟩
    have hneL : line b p₁ ≠ line b p₂ := fun heq => by
      have h1 : line p₁ p₂ = line b p₁ :=
        line_eq_of_mem (pair_subset_line b p₁ (by simp))
          (heq ▸ pair_subset_line b p₂ (by simp)) hne
      have h2 : line p₁ p₂ = L'' := hL''.line_eq hp₁.1 hp₂.1 hne
      exact hL''_disj.le_bot ⟨h2 ▸ h1 ▸ pair_subset_line b p₁ (by simp), hbL'⟩
    rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨α, a', hαa', rfl⟩
      ⟨b, p₁, hbp₁, rfl⟩ ⟨b, p₂, hbp₂, rfl⟩ hb_not_αa'
      (pair_subset_line b p₁ (by simp)) (pair_subset_line b p₂ (by simp)) hneL with h | h
    · exact Set.notMem_empty h.choose (hp₁.2 ▸ h.choose_spec)
    · exact Set.notMem_empty h.choose (hp₂.2 ▸ h.choose_spec)
  have hBad2 : {p : X | p ∈ L'' ∧ line b p ∩ line α a'' = ∅}.Subsingleton := by
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hbp₁ : b ≠ p₁ := fun h => hL''_disj.le_bot ⟨hp₁.1, h ▸ hbL'⟩
    have hbp₂ : b ≠ p₂ := fun h => hL''_disj.le_bot ⟨hp₂.1, h ▸ hbL'⟩
    have hneL : line b p₁ ≠ line b p₂ := fun heq => by
      have h1 : line p₁ p₂ = line b p₁ :=
        line_eq_of_mem (pair_subset_line b p₁ (by simp))
          (heq ▸ pair_subset_line b p₂ (by simp)) hne
      have h2 : line p₁ p₂ = L'' := hL''.line_eq hp₁.1 hp₂.1 hne
      exact hL''_disj.le_bot ⟨h2 ▸ h1 ▸ pair_subset_line b p₁ (by simp), hbL'⟩
    rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨α, a'', hαa'', rfl⟩
      ⟨b, p₁, hbp₁, rfl⟩ ⟨b, p₂, hbp₂, rfl⟩ hb_not_αa''
      (pair_subset_line b p₁ (by simp)) (pair_subset_line b p₂ (by simp)) hneL with h | h
    · exact Set.notMem_empty h.choose (hp₁.2 ▸ h.choose_spec)
    · exact Set.notMem_empty h.choose (hp₂.2 ▸ h.choose_spec)
  have hForb : ({α} ∪ {p : X | p ∈ L'' ∧ line b p ∩ line α a' = ∅} ∪
      {p : X | p ∈ L'' ∧ line b p ∩ line α a'' = ∅}).Finite :=
    ((Set.finite_singleton α).union hBad1.finite).union hBad2.finite
  obtain ⟨p, hpL'', hp_not⟩ := exists_mem_line_not_mem_finite hInf hu₀α.symm hForb
  have hpα : p ≠ α := fun h => hp_not (Or.inl (Or.inl h))
  have hbp : b ≠ p := fun h => hL''_disj.le_bot ⟨hpL'', h ▸ hbL'⟩
  let Λ : Set X := line b p
  have hΛ : IsLine Λ := ⟨b, p, hbp, rfl⟩
  have hbΛ : b ∈ Λ := pair_subset_line b p (by simp)
  have hpΛ : p ∈ Λ := pair_subset_line b p (by simp)
  have hΛ_ne_L' : Λ ≠ L' := fun h => hL''_disj.le_bot ⟨hpL'', h ▸ hpΛ⟩
  have hΛ_ne_L'' : Λ ≠ L'' := fun h => hL''_disj.le_bot ⟨h ▸ hbΛ, hbL'⟩
  have hα_not_Λ : α ∉ Λ := fun hαΛ =>
    hpα (by
      by_contra hne
      exact hΛ_ne_L'' (IsLine.eq_of_mem_two hΛ hL'' hpΛ hαΛ hpL'' hαL'' hne))
  have ho'_ex : (Λ ∩ line α a').Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hp_not (Or.inl (Or.inr ⟨hpL'', h⟩))
  have ho''_ex : (Λ ∩ line α a'').Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact hp_not (Or.inr ⟨hpL'', h⟩)
  obtain ⟨o', ho'Λ, ho'_αa'⟩ := ho'_ex
  obtain ⟨o'', ho''Λ, ho''_αa''⟩ := ho''_ex
  have ho'o'' : o' ≠ o'' := fun h => by
    have ho'α : o' = α := by
      by_contra hne
      have hEq : line α a' = line α a'' :=
        IsLine.eq_of_mem_two ⟨α, a', hαa', rfl⟩ ⟨α, a'', hαa'', rfl⟩
          ho'_αa' (pair_subset_line α a' (by simp))
          (h ▸ ho''_αa'') (pair_subset_line α a'' (by simp)) hne
      have hEq2 : L' = line α a' :=
        IsLine.eq_of_mem_two hL' ⟨α, a', hαa', rfl⟩ ha'.1 ha''.1
          (pair_subset_line α a' (by simp)) (hEq ▸ pair_subset_line α a'' (by simp)) ha'a''
      exact hα_not_L' (hEq2 ▸ pair_subset_line α a' (by simp))
    exact hα_not_Λ (ho'α ▸ ho'Λ)
  have ho'_not_L'' : o' ∉ L'' := fun ho'L'' => by
    have ho'α : o' = α := by
      by_contra hne
      have hEq : L'' = line α a' :=
        IsLine.eq_of_mem_two hL'' ⟨α, a', hαa', rfl⟩ ho'L'' hαL'' ho'_αa'
          (pair_subset_line α a' (by simp)) hne
      exact hL''_disj.le_bot ⟨hEq ▸ pair_subset_line α a' (by simp), ha'.1⟩
    exact hα_not_Λ (ho'α ▸ ho'Λ)
  have ho''_not_L'' : o'' ∉ L'' := fun ho''L'' => by
    have ho''α : o'' = α := by
      by_contra hne
      have hEq : L'' = line α a'' :=
        IsLine.eq_of_mem_two hL'' ⟨α, a'', hαa'', rfl⟩ ho''L'' hαL'' ho''_αa''
          (pair_subset_line α a'' (by simp)) hne
      exact hL''_disj.le_bot ⟨hEq ▸ pair_subset_line α a'' (by simp), ha''.1⟩
    exact hα_not_Λ (ho''α ▸ ho''Λ)
  -- Pick γ ∈ L'' \ {α, p}
  obtain ⟨γ, hγL'', hγ_not⟩ := exists_mem_line_not_mem_finite hInf hu₀α.symm
    ((Set.finite_singleton α).union (Set.finite_singleton p))
  have hγα : γ ≠ α := fun h => hγ_not (Or.inl h)
  have hγp : γ ≠ p := fun h => hγ_not (Or.inr h)
  have hγ_not_Λ : γ ∉ Λ := fun hγΛ =>
    hγp (by
      by_contra hne
      exact hΛ_ne_L'' (IsLine.eq_of_mem_two hΛ hL'' hγΛ hpΛ hγL'' hpL'' hne))
  have hbγ : b ≠ γ := fun h => hL''_disj.le_bot ⟨hγL'', h ▸ hbL'⟩
  have hbγ_ne_L' : line b γ ≠ L' :=
    fun h => hL''_disj.le_bot ⟨hγL'', h ▸ pair_subset_line b γ (by simp)⟩
  obtain ⟨y, ⟨hy_bγ, hyL⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL' hL ⟨b, γ, hbγ, rfl⟩ hdisj.symm
      ⟨pair_subset_line b γ (by simp), hbL'⟩ hbγ_ne_L'
  have hy_not_ab : y ∉ line a b := fun hy_ab => by
    have hyb : y ≠ b := fun h => hdisj.le_bot ⟨hyL, h ▸ hbL'⟩
    have hEq : line b γ = line a b :=
      IsLine.eq_of_mem_two ⟨b, γ, hbγ, rfl⟩ ⟨a, b, hab, rfl⟩
        (pair_subset_line b γ (by simp)) hy_bγ (pair_subset_line a b (by simp)) hy_ab hyb.symm
    have hEq2 : L'' = line a b :=
      IsLine.eq_of_mem_two hL'' ⟨a, b, hab, rfl⟩ hαL'' hγL'' hα_ab
        (hEq ▸ pair_subset_line b γ (by simp)) hγα.symm
    exact hL''_disj.le_bot ⟨hEq2 ▸ pair_subset_line a b (by simp), hbL'⟩
  have ho'γ : o' ≠ γ := fun h => ho'_not_L'' (h ▸ hγL'')
  have ho''γ : o'' ≠ γ := fun h => ho''_not_L'' (h ▸ hγL'')
  obtain ⟨c', ⟨hc'_o'γ, hc'L'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL'' hL' ⟨o', γ, ho'γ, rfl⟩ hL''_disj
      ⟨pair_subset_line o' γ (by simp), hγL''⟩
      (fun h => ho'_not_L'' (h ▸ pair_subset_line o' γ (by simp)))
  obtain ⟨c'', ⟨hc''_o''γ, hc''L'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL'' hL' ⟨o'', γ, ho''γ, rfl⟩ hL''_disj
      ⟨pair_subset_line o'' γ (by simp), hγL''⟩
      (fun h => ho''_not_L'' (h ▸ pair_subset_line o'' γ (by simp)))
  have hc'c'' : c' ≠ c'' := fun h => by
    have hc'γ : c' ≠ γ := fun h2 => hL''_disj.le_bot ⟨h2 ▸ hγL'', hc'L'⟩
    have hEq : line o' γ = line o'' γ :=
      IsLine.eq_of_mem_two ⟨o', γ, ho'γ, rfl⟩ ⟨o'', γ, ho''γ, rfl⟩
        hc'_o'γ (pair_subset_line o' γ (by simp))
        (h ▸ hc''_o''γ) (pair_subset_line o'' γ (by simp)) hc'γ
    have hEq2 : line o' γ = Λ :=
      IsLine.eq_of_mem_two ⟨o', γ, ho'γ, rfl⟩ hΛ
        (pair_subset_line o' γ (by simp)) (hEq ▸ pair_subset_line o'' γ (by simp))
        ho'Λ ho''Λ ho'o''
    exact hγ_not_Λ (hEq2 ▸ pair_subset_line o' γ (by simp))
  have hc'b : c' ≠ b := fun h => hγ_not_Λ (by
    have ho'b : o' ≠ b := fun h2 => hb_not_αa' (h2 ▸ ho'_αa')
    have hEq : Λ = line o' γ :=
      IsLine.eq_of_mem_two hΛ ⟨o', γ, ho'γ, rfl⟩ ho'Λ hbΛ
        (pair_subset_line o' γ (by simp)) (h ▸ hc'_o'γ) ho'b
    exact hEq ▸ pair_subset_line o' γ (by simp))
  have hc''b : c'' ≠ b := fun h => hγ_not_Λ (by
    have ho''b : o'' ≠ b := fun h2 => hb_not_αa'' (h2 ▸ ho''_αa'')
    have hEq : Λ = line o'' γ :=
      IsLine.eq_of_mem_two hΛ ⟨o'', γ, ho''γ, rfl⟩ ho''Λ hbΛ
        (pair_subset_line o'' γ (by simp)) (h ▸ hc''_o''γ) ho''b
    exact hEq ▸ pair_subset_line o'' γ (by simp))
  -- By Claim 10.6.12, at least one of c', c'' has a line disjoint from line b y = line b γ
  have hsubI := claim_10_6_12 hInf hProcl hPlane hM hL hL' hdisj haL haL' haI hbL' hyL hy_not_ab
  have hnot_both : ¬ ((∀ w, w ≠ c' → (line w c' ∩ line b y).Nonempty) ∧
      (∀ w, w ≠ c'' → (line w c'' ∩ line b y).Nonempty)) := fun ⟨h1, h2⟩ =>
    hc'c'' (hsubI ⟨hc'L', hc'b, h1⟩ ⟨hc''L', hc''b, h2⟩)
  have hfinish : ∀ (a₀ o₀ c₀ : X),
      a₀ ∈ L' → a₀ ≠ b → (∀ w : X, w ≠ a₀ → (line w a₀ ∩ line a b).Nonempty) →
      o₀ ∈ Λ → o₀ ∈ line α a₀ → o₀ ∉ L'' →
      c₀ ∈ L' → c₀ ≠ b → c₀ ∈ line o₀ γ →
      (∃ z : X, z ≠ c₀ ∧ line z c₀ ∩ line b y = ∅) → False := by
    intro a₀ o₀ c₀ ha₀L' ha₀b ha₀I ho₀Λ ho₀_αa₀ ho₀_not_L'' hc₀L' hc₀b hc₀_o₀γ ⟨z, hzc₀, hdisj_zc₀⟩
    have hby_eq_bγ : line b y = line b γ :=
      line_eq_of_mem (pair_subset_line b γ (by simp)) hy_bγ
        (fun h => hdisj.le_bot ⟨h ▸ hyL, hbL'⟩)
    have hdisj_bγ : Disjoint (line b γ) (line z c₀) :=
      Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm, ← hby_eq_bγ]; exact hdisj_zc₀)
    have hΛ_ne_bγ : Λ ≠ line b γ := fun h => hγ_not_Λ (h ▸ pair_subset_line b γ (by simp))
    obtain ⟨b', ⟨hb'Λ, hb'_zc₀⟩, _⟩ :=
      proclus_plane_inter hProcl hPlane ⟨b, γ, hbγ, rfl⟩ ⟨z, c₀, hzc₀, rfl⟩ hΛ hdisj_bγ
        ⟨hbΛ, pair_subset_line b γ (by simp)⟩ hΛ_ne_bγ
    have hb'c₀ : b' ≠ c₀ := fun h => by
      have hc₀Λ : c₀ ∈ Λ := h ▸ hb'Λ
      exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' hc₀Λ hbΛ hc₀L' hbL' hc₀b)
    have hb'_not_L' : b' ∉ L' := fun hb'L' => by
      have hb'b : b' = b := by
        by_contra hne
        exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' hb'Λ hbΛ hb'L' hbL' hne)
      exact hdisj_bγ.le_bot ⟨pair_subset_line b γ (by simp), hb'b ▸ hb'_zc₀⟩
    have hb'b : b' ≠ b := fun h => hb'_not_L' (h ▸ hbL')
    have ha₀c₀ : a₀ ≠ c₀ := fun h => by
      have hαa₀ : α ≠ a₀ := fun h2 => hα_not_L' (h2 ▸ ha₀L')
      have ho₀γ : o₀ ≠ γ := fun h2 => ho₀_not_L'' (h2 ▸ hγL'')
      have ho₀c₀ : o₀ ≠ c₀ := fun h2 =>
        hc₀b (by
          by_contra hne
          exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h2 ▸ ho₀Λ) hbΛ hc₀L' hbL' hne))
      have hEq : line α a₀ = line o₀ γ :=
        IsLine.eq_of_mem_two ⟨α, a₀, hαa₀, rfl⟩ ⟨o₀, γ, ho₀γ, rfl⟩
          ho₀_αa₀ (pair_subset_line α a₀ (by simp))
          (pair_subset_line o₀ γ (by simp)) (h ▸ hc₀_o₀γ) (h ▸ ho₀c₀)
      have hEq2 : L'' = line α a₀ :=
        IsLine.eq_of_mem_two hL'' ⟨α, a₀, hαa₀, rfl⟩ hαL'' hγL''
          (pair_subset_line α a₀ (by simp)) (hEq ▸ pair_subset_line o₀ γ (by simp)) hγα.symm
      exact hL''_disj.le_bot ⟨hEq2 ▸ pair_subset_line α a₀ (by simp), ha₀L'⟩
    have ho₀b : o₀ ≠ b := fun h => by
      have hαa₀ : α ≠ a₀ := fun h2 => hα_not_L' (h2 ▸ ha₀L')
      have hEq : L' = line α a₀ :=
        IsLine.eq_of_mem_two hL' ⟨α, a₀, hαa₀, rfl⟩ hbL' ha₀L'
          (h ▸ ho₀_αa₀) (pair_subset_line α a₀ (by simp)) ha₀b.symm
      exact hα_not_L' (hEq ▸ pair_subset_line α a₀ (by simp))
    have ho₀b' : o₀ ≠ b' := fun h => by
      have ho₀γ : o₀ ≠ γ := fun h2 => ho₀_not_L'' (h2 ▸ hγL'')
      have hEq : line z c₀ = line o₀ γ :=
        IsLine.eq_of_mem_two ⟨z, c₀, hzc₀, rfl⟩ ⟨o₀, γ, ho₀γ, rfl⟩
          (h ▸ hb'_zc₀) (pair_subset_line z c₀ (by simp))
          (pair_subset_line o₀ γ (by simp)) hc₀_o₀γ (h ▸ hb'c₀)
      exact hdisj_bγ.le_bot ⟨(pair_subset_line b γ (by simp) : γ ∈ line b γ),
        hEq ▸ (pair_subset_line o₀ γ (by simp) : γ ∈ line o₀ γ)⟩
    have ho₀α : o₀ ≠ α := fun h => hα_not_Λ (h ▸ ho₀Λ)
    have ho₀γ : o₀ ≠ γ := fun h => ho₀_not_L'' (h ▸ hγL'')
    have ho₀a₀ : o₀ ≠ a₀ := fun h =>
      ha₀b (by
        by_contra hne
        exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h ▸ ho₀Λ) hbΛ ha₀L' hbL' hne))
    have ho₀c₀ : o₀ ≠ c₀ := fun h =>
      hc₀b (by
        by_contra hne
        exact hΛ_ne_L' (IsLine.eq_of_mem_two hΛ hL' (h ▸ ho₀Λ) hbΛ hc₀L' hbL' hne))
    have hT1 : IsTriangle α b γ :=
      isTriangle_of_not_mem_line hαb (fun hγ_αb => by
        have hEq : L'' = line α b :=
          IsLine.eq_of_mem_two hL'' ⟨α, b, hαb, rfl⟩ hαL'' hγL''
            (pair_subset_line α b (by simp)) hγ_αb hγα.symm
        exact hL''_disj.le_bot ⟨hEq ▸ pair_subset_line α b (by simp), hbL'⟩)
    have hT2 : IsTriangle a₀ b' c₀ :=
      isTriangle_of_not_mem_line (fun h => hb'_not_L' (h ▸ ha₀L')) (fun hc₀_a₀b' => by
        have hEq : L' = line a₀ b' :=
          IsLine.eq_of_mem_two hL' ⟨a₀, b', fun h => hb'_not_L' (h ▸ ha₀L'), rfl⟩
            ha₀L' hc₀L' (pair_subset_line a₀ b' (by simp)) hc₀_a₀b' ha₀c₀
        exact hb'_not_L' (hEq ▸ pair_subset_line a₀ b' (by simp)))
    have hdisjT : DisjointTriangles α b γ a₀ b' c₀ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w ⟨hw1, hw2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl
      · rcases hw2 with rfl | rfl | rfl
        · exact hα_not_L' ha₀L'
        · exact hα_not_Λ hb'Λ
        · exact hα_not_L' hc₀L'
      · rcases hw2 with rfl | rfl | rfl
        · exact ha₀b rfl
        · exact hb'b rfl
        · exact hc₀b rfl
      · rcases hw2 with rfl | rfl | rfl
        · exact hL''_disj.le_bot ⟨hγL'', ha₀L'⟩
        · exact hγ_not_Λ hb'Λ
        · exact hL''_disj.le_bot ⟨hγL'', hc₀L'⟩
    have ho₀_αa₀_eq : line o₀ α = line o₀ a₀ :=
      (line_eq_of_mem ho₀_αa₀ (pair_subset_line α a₀ (by simp)) ho₀α).trans
        (line_eq_of_mem ho₀_αa₀ (pair_subset_line α a₀ (by simp)) ho₀a₀).symm
    have ho₀_bb'_eq : line o₀ b = line o₀ b' :=
      (hΛ.line_eq ho₀Λ hbΛ ho₀b).trans (hΛ.line_eq ho₀Λ hb'Λ ho₀b').symm
    have ho₀_γc₀_eq : line o₀ γ = line o₀ c₀ :=
      (line_eq_of_mem (pair_subset_line o₀ γ (by simp)) hc₀_o₀γ ho₀c₀).symm
    have hpersp : ArePerspectiveFrom o₀ α b γ a₀ b' c₀ :=
      ⟨hT1, hT2, ⟨o₀, α, ho₀α, rfl⟩, ⟨o₀, b, ho₀b, rfl⟩, ⟨o₀, γ, ho₀γ, rfl⟩,
       ho₀_αa₀_eq, ho₀_bb'_eq, ho₀_γc₀_eq,
       fun heq => hα_not_Λ (by
         have h1 : line o₀ b = Λ := hΛ.line_eq ho₀Λ hbΛ ho₀b
         rw [← h1, ← heq]; exact pair_subset_line o₀ α (by simp)),
       fun heq => hL''_disj.le_bot ⟨hαL'', by
         have h1 : line o₀ α = line α a₀ :=
           line_eq_of_mem ho₀_αa₀ (pair_subset_line α a₀ (by simp)) ho₀α
         have hγ_αa₀ : γ ∈ line α a₀ := by
           rw [← h1, heq]; exact pair_subset_line o₀ γ (by simp)
         have hEq : L'' = line α a₀ :=
           IsLine.eq_of_mem_two hL'' ⟨α, a₀, fun h => hα_not_L' (h ▸ ha₀L'), rfl⟩
             hαL'' hγL'' (pair_subset_line α a₀ (by simp)) hγ_αa₀ hγα.symm
         exact absurd (hEq ▸ pair_subset_line α a₀ (by simp))
           (fun ha₀L'' => hL''_disj.le_bot ⟨ha₀L'', ha₀L'⟩)⟩,
       fun heq => hγ_not_Λ (by
         have h1 : line o₀ b = Λ := hΛ.line_eq ho₀Λ hbΛ ho₀b
         rw [← h1, heq]; exact pair_subset_line o₀ γ (by simp))⟩
    -- Swap α and γ so the two known disjoint pairs are (γ, b)/(c₀, b') and (γ, α)/(c₀, a₀)
    have hb_c₀a₀ : b ∈ line c₀ a₀ := (hL'.line_eq hc₀L' ha₀L' ha₀c₀.symm).symm ▸ hbL'
    have h1_disj : line γ b ∩ line c₀ b' = ∅ := by
      rw [line_comm γ b, line_comm c₀ b',
        line_eq_of_mem hb'_zc₀ (pair_subset_line z c₀ (by simp)) hb'c₀]
      exact Set.disjoint_iff_inter_eq_empty.mp hdisj_bγ
    have hdisj' : DisjointTriangles a₀ b' c₀ α b γ := by
      unfold DisjointTriangles at hdisjT ⊢; rwa [Set.inter_comm]
    have hT := hM a₀ b' c₀ α b γ hdisj' ⟨o₀, hpersp.symm⟩
      ((hL'.line_eq ha₀L' hc₀L' ha₀c₀).symm ▸ hbL')
    have hbc_emp : line b' c₀ ∩ line b γ = ∅ := by
      rw [line_eq_of_mem hb'_zc₀ (pair_subset_line z c₀ (by simp)) hb'c₀, Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp hdisj_bγ
    have hac_emp : line a₀ c₀ ∩ line α γ = ∅ := by
      rw [hL'.line_eq ha₀L' hc₀L' ha₀c₀, hL''.line_eq hαL'' hγL'' hγα.symm, Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp hL''_disj
    rw [hbc_emp, hac_emp, Set.union_empty, Set.union_empty] at hT
    have hba₀ : b' ≠ a₀ := fun h => hb'_not_L' (h ▸ ha₀L')
    have hneL : line a₀ b' ≠ line α b := fun heq =>
      hα_not_L' (by
        have h1 : line a₀ b' = line a b := heq.trans hα_ab_eq
        exact absurd (h1 ▸ pair_subset_line a₀ b' (by simp)) (fun ha₀_ab =>
          hab_ne_L' (IsLine.eq_of_mem_two ⟨a, b, hab, rfl⟩ hL'
            ha₀_ab (pair_subset_line a b (by simp)) ha₀L' hbL' ha₀b)))
    have hab_emp : line a₀ b' ∩ line α b = ∅ := by
      rcases hT with h0 | h2rk
      · refine Set.eq_empty_iff_forall_notMem.mpr fun w hw => ?_
        have h1 : (1 : Cardinal.{u}) ≤ rank (line a₀ b' ∩ line α b) := by
          rw [← rank_singleton w]; exact rank_mono (Set.singleton_subset_iff.mpr hw)
        rw [h0] at h1; exact not_lt_of_ge h1 (by norm_num)
      · exfalso
        have hsub : (line a₀ b' ∩ line α b).Subsingleton := fun u hu v hv => by
          by_contra huv
          exact hneL (IsLine.eq_of_mem_two ⟨a₀, b', hba₀.symm, rfl⟩ ⟨α, b, hαb, rfl⟩
            hu.1 hv.1 hu.2 hv.2 huv)
        have hle1 : rank (line a₀ b' ∩ line α b) ≤ 1 := by
          rcases hsub.eq_empty_or_singleton with hE | ⟨q, hq⟩
          · rw [hE, rank_empty]; norm_num
          · rw [hq, rank_singleton]
        rw [h2rk] at hle1; exact not_lt_of_ge hle1 (by norm_num)
    obtain ⟨w, hw1, hw2⟩ := ha₀I b' hba₀
    rw [hα_ab_eq, line_comm a₀ b'] at hab_emp
    exact Set.notMem_empty w (hab_emp ▸ ⟨hw1, hw2⟩)
  by_cases h1 : ∀ w : X, w ≠ c' → (line w c' ∩ line b y).Nonempty
  · have h2 : ¬ ∀ w : X, w ≠ c'' → (line w c'' ∩ line b y).Nonempty := fun h => hnot_both ⟨h1, h⟩
    push Not at h2
    obtain ⟨z, hzc'', hz_emp⟩ := h2
    exact hfinish a'' o'' c'' ha''.1 ha''.2.1 ha''.2.2 ho''Λ ho''_αa'' ho''_not_L''
      hc''L' hc''b hc''_o''γ ⟨z, hzc'', hz_emp⟩
  · push Not at h1
    obtain ⟨z, hzc', hz_emp⟩ := h1
    exact hfinish a' o' c' ha'.1 ha'.2.1 ha'.2.2 ho'Λ ho'_αa' ho'_not_L''
      hc'L' hc'b hc'_o'γ ⟨z, hzc', hz_emp⟩

/-- **Lemma 10.6.11**: Every `ℵ₀`-long Moufang Proclus plane is para-Playfair. -/
theorem isParaPlayfair_of_aleph0_proclus_plane_isMoufang (hInf : IsLong X ℵ₀)
    (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) (hM : IsMoufang X) :
    IsParaPlayfair X := by
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  intro P L L' hP hL hL' _ _ hdisj a ha
  have hP_univ : P = Set.univ :=
    h3rk P Set.univ hP.1 isFlat_univ (Set.subset_univ P) (hP.2.trans hPlane.symm)
      (by rw [hP.2]; exact Cardinal.ofNat_lt_aleph0) (by rw [hP.2])
  subst hP_univ
  have haL : a ∉ L := ha.2
  refine existsUnique_of_exists_of_unique ?_ (fun Λ₁ Λ₂ h₁ h₂ =>
    hProcl Set.univ L hP hL (Set.subset_univ _) a ha h₁ h₂)
  by_cases haL' : a ∈ L'
  · exact ⟨L', hL', haL', fun z hz => ⟨trivial, fun hzL => hdisj.le_bot ⟨hzL, hz⟩⟩⟩
  by_contra hno_par
  have haI_L : ∀ w : X, w ≠ a → (line a w ∩ L).Nonempty := fun w hwa => by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hno_par ⟨line a w, ⟨a, w, hwa.symm, rfl⟩, pair_subset_line a w (by simp),
      fun z hz => ⟨trivial, fun hzL => Set.notMem_empty z (hemp ▸ ⟨hz, hzL⟩)⟩⟩
  have haI : ∀ w : X, w ≠ a → (line a w ∩ L').Nonempty := fun w hwa => by
    obtain ⟨u, hu_aw, huL⟩ := haI_L w hwa
    have hneL : line a w ≠ L := fun h => haL (h ▸ pair_subset_line a w (by simp))
    obtain ⟨v, hv, _⟩ :=
      proclus_plane_inter hProcl hPlane hL hL' ⟨a, w, hwa.symm, rfl⟩ hdisj ⟨hu_aw, huL⟩ hneL
    exact ⟨v, hv⟩
  obtain ⟨b, hbL', b₁, hb₁L', hbb₁⟩ := hL'.exists_two_ne
  have hL'_eq : L' = line b b₁ := (hL'.line_eq hbL' hb₁L' hbb₁).symm
  have hab : a ≠ b := fun h => haL' (h ▸ hbL')
  have hab_ne_L' : line a b ≠ L' := fun h => haL' (h ▸ pair_subset_line a b (by simp))
  -- Choose a' ∈ L' \ ({b} ∪ J) via Claim 10.6.13
  have hJ_sub := claim_10_6_13 hInf hProcl hPlane hM hL hL' hdisj haL haL' haI hbL'
  obtain ⟨a', ha'_bb₁, ha'_not⟩ := exists_mem_line_not_mem_finite hInf hbb₁
    ((Set.finite_singleton b).union hJ_sub.finite)
  have ha'L' : a' ∈ L' := hL'_eq ▸ ha'_bb₁
  have ha'b : a' ≠ b := fun h => ha'_not (Or.inl h)
  have hLa'_ex : ∃ u : X, u ≠ a' ∧ line u a' ∩ line a b = ∅ := by
    by_contra hall
    push Not at hall
    exact ha'_not (Or.inr ⟨ha'L', ha'b, hall⟩)
  obtain ⟨uₐ, huₐa', hLa'_disj_eq⟩ := hLa'_ex
  let La' : Set X := line uₐ a'
  have hLa' : IsLine La' := ⟨uₐ, a', huₐa', rfl⟩
  have ha'La' : a' ∈ La' := pair_subset_line uₐ a' (by simp)
  have hLa'_disj : Disjoint La' (line a b) := Set.disjoint_iff_inter_eq_empty.mpr hLa'_disj_eq
  -- Choose y ∈ L \ line a b
  obtain ⟨x, ⟨hx_ab, hxL⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hL' hL ⟨a, b, hab, rfl⟩ hdisj.symm
      ⟨pair_subset_line a b (by simp), hbL'⟩ hab_ne_L'
  obtain ⟨y, hyL, hyx⟩ := hL.exists_ne x
  have hy_not_ab : y ∉ line a b := fun hy_ab =>
    haL (by
      have hEq : L = line a b :=
        IsLine.eq_of_mem_two hL ⟨a, b, hab, rfl⟩ hyL hxL hy_ab hx_ab hyx
      exact hEq ▸ pair_subset_line a b (by simp))
  have hyb : y ≠ b := fun h => hdisj.le_bot ⟨hyL, h ▸ hbL'⟩
  -- Choose distinct c', c'' ∈ L' \ ({b, a'} ∪ I) via Claim 10.6.12
  have hI_sub := claim_10_6_12 hInf hProcl hPlane hM hL hL' hdisj haL haL' haI hbL' hyL hy_not_ab
  obtain ⟨c', hc'_bb₁, hc'_not⟩ := exists_mem_line_not_mem_finite hInf hbb₁
    (((Set.finite_singleton b).union (Set.finite_singleton a')).union hI_sub.finite)
  have hc'L' : c' ∈ L' := hL'_eq ▸ hc'_bb₁
  have hc'b : c' ≠ b := fun h => hc'_not (Or.inl (Or.inl h))
  have hc'a' : c' ≠ a' := fun h => hc'_not (Or.inl (Or.inr h))
  obtain ⟨c'', hc''_bb₁, hc''_not⟩ := exists_mem_line_not_mem_finite hInf hbb₁
    ((((Set.finite_singleton b).union (Set.finite_singleton a')).union
      (Set.finite_singleton c')).union hI_sub.finite)
  have hc''L' : c'' ∈ L' := hL'_eq ▸ hc''_bb₁
  have hc''b : c'' ≠ b := fun h => hc''_not (Or.inl (Or.inl (Or.inl h)))
  have hc''a' : c'' ≠ a' := fun h => hc''_not (Or.inl (Or.inl (Or.inr h)))
  have hc''c' : c'' ≠ c' := fun h => hc''_not (Or.inl (Or.inr h))
  have hLc'_ex : ∃ u : X, u ≠ c' ∧ line u c' ∩ line b y = ∅ := by
    by_contra hall; push Not at hall; exact hc'_not (Or.inr ⟨hc'L', hc'b, hall⟩)
  have hLc''_ex : ∃ u : X, u ≠ c'' ∧ line u c'' ∩ line b y = ∅ := by
    by_contra hall; push Not at hall; exact hc''_not (Or.inr ⟨hc''L', hc''b, hall⟩)
  obtain ⟨u₁, hu₁c', hLc'_disj_eq⟩ := hLc'_ex
  obtain ⟨u₂, hu₂c'', hLc''_disj_eq⟩ := hLc''_ex
  let Lc' : Set X := line u₁ c'
  let Lc'' : Set X := line u₂ c''
  have hLc' : IsLine Lc' := ⟨u₁, c', hu₁c', rfl⟩
  have hLc'' : IsLine Lc'' := ⟨u₂, c'', hu₂c'', rfl⟩
  have hc'Lc' : c' ∈ Lc' := pair_subset_line u₁ c' (by simp)
  have hc''Lc'' : c'' ∈ Lc'' := pair_subset_line u₂ c'' (by simp)
  have hLc'_disj : Disjoint Lc' (line b y) := Set.disjoint_iff_inter_eq_empty.mpr hLc'_disj_eq
  have hLc''_disj : Disjoint Lc'' (line b y) := Set.disjoint_iff_inter_eq_empty.mpr hLc''_disj_eq
  -- line b y meets La' at a unique point, hence La' meets Lc' and Lc'' at b', b''
  have hby_ne_ab : line b y ≠ line a b := fun h => hy_not_ab (h ▸ pair_subset_line b y (by simp))
  obtain ⟨p₀, hp₀, _⟩ :=
    proclus_plane_inter hProcl hPlane ⟨a, b, hab, rfl⟩ hLa' ⟨b, y, hyb.symm, rfl⟩ hLa'_disj.symm
      (o := b) ⟨pair_subset_line b y (by simp), pair_subset_line a b (by simp)⟩ hby_ne_ab
  have hLa'_ne_by : La' ≠ line b y := fun h =>
    hLa'_disj.le_bot ⟨h ▸ (pair_subset_line b y (by simp) : b ∈ line b y),
      (pair_subset_line a b (by simp) : b ∈ line a b)⟩
  obtain ⟨b', ⟨hb'La', hb'Lc'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane ⟨b, y, hyb.symm, rfl⟩ hLc' hLa' hLc'_disj.symm
      ⟨hp₀.2, hp₀.1⟩ hLa'_ne_by
  obtain ⟨b'', ⟨hb''La', hb''Lc''⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane ⟨b, y, hyb.symm, rfl⟩ hLc'' hLa' hLc''_disj.symm
      ⟨hp₀.2, hp₀.1⟩ hLa'_ne_by
  have hb'b'' : b' ≠ b'' := fun h => by
    have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
    have h1 : Lc' ∈ parallelLines Set.univ (line b y) b' :=
      ⟨hLc', hb'Lc', fun z hz => ⟨trivial, fun hzy => hLc'_disj.le_bot ⟨hz, hzy⟩⟩⟩
    have h2 : Lc'' ∈ parallelLines Set.univ (line b y) b' :=
      ⟨hLc'', h ▸ hb''Lc'', fun z hz => ⟨trivial, fun hzy => hLc''_disj.le_bot ⟨hz, hzy⟩⟩⟩
    have hEq : Lc' = Lc'' :=
      hProcl Set.univ (line b y) hP ⟨b, y, hyb.symm, rfl⟩ (Set.subset_univ _) b'
        ⟨trivial, fun hby => hLc'_disj.le_bot ⟨hb'Lc', hby⟩⟩ h1 h2
    have hEqL' : L' = Lc' :=
      IsLine.eq_of_mem_two hL' hLc' hc'L' hc''L' hc'Lc' (hEq ▸ hc''Lc'') hc''c'.symm
    exact hLc'_disj.le_bot ⟨hEqL' ▸ hbL', pair_subset_line b y (by simp)⟩
  have hb_not_La' : b ∉ La' := fun h => hLa'_disj.le_bot ⟨h, pair_subset_line a b (by simp)⟩
  have hbb' : b ≠ b' := fun h => hb_not_La' (h ▸ hb'La')
  have hbb'' : b ≠ b'' := fun h => hb_not_La' (h ▸ hb''La')
  have hbb'_ne : line b b' ≠ line b b'' := fun heq => by
    have h1 : line b' b'' = line b b' :=
      line_eq_of_mem (pair_subset_line b b' (by simp))
        (heq ▸ pair_subset_line b b'' (by simp)) hb'b''
    have h2 : line b' b'' = La' := hLa'.line_eq hb'La' hb''La' hb'b''
    exact hb_not_La' (h2 ▸ h1 ▸ pair_subset_line b b' (by simp))
  have haa' : a ≠ a' := fun h => haL' (h ▸ ha'L')
  have hb_not_aa' : b ∉ line a a' := fun h => by
    have hEq : L' = line a a' :=
      IsLine.eq_of_mem_two hL' ⟨a, a', haa', rfl⟩ hbL' ha'L' h
        (pair_subset_line a a' (by simp)) ha'b.symm
    exact haL' (hEq ▸ pair_subset_line a a' (by simp))
  -- Symmetric finish once (line b b₀ ∩ line a a').Nonempty
  have hfinish : ∀ (c₀ b₀ : X) (Lc₀ : Set X),
      IsLine Lc₀ → c₀ ∈ L' → c₀ ≠ b → c₀ ≠ a' → c₀ ∈ Lc₀ →
      Disjoint Lc₀ (line b y) → b₀ ∈ La' → b₀ ∈ Lc₀ →
      (line b b₀ ∩ line a a').Nonempty → False := by
    intro c₀ b₀ Lc₀ hLc₀ hc₀L' hc₀b hc₀a' hc₀Lc₀ hLc₀_disj hb₀La' hb₀Lc₀ ⟨o, ho_bb₀, ho_aa'⟩
    have hbb₀ : b ≠ b₀ := fun h => hb_not_La' (h ▸ hb₀La')
    have hb₀_not_L' : b₀ ∉ L' := fun hb₀L' => by
      by_cases hb₀a' : b₀ = a'
      · have hEq : L' = Lc₀ :=
          IsLine.eq_of_mem_two hL' hLc₀ ha'L' hc₀L' (hb₀a' ▸ hb₀Lc₀) hc₀Lc₀ hc₀a'.symm
        exact hLc₀_disj.le_bot ⟨hEq ▸ hbL', pair_subset_line b y (by simp)⟩
      · have hEq : L' = La' :=
          IsLine.eq_of_mem_two hL' hLa' hb₀L' ha'L' hb₀La' ha'La' hb₀a'
        exact hb_not_La' (hEq ▸ hbL')
    have hb₀a' : b₀ ≠ a' := fun h => hb₀_not_L' (h ▸ ha'L')
    have hb₀c₀ : b₀ ≠ c₀ := fun h => hb₀_not_L' (h ▸ hc₀L')
    have hoa : o ≠ a := fun h => hb_not_La' (by
      have ha_bb₀ : a ∈ line b b₀ := h ▸ ho_bb₀
      have hEq : line a b = line b b₀ :=
        IsLine.eq_of_mem_two ⟨a, b, hab, rfl⟩ ⟨b, b₀, hbb₀, rfl⟩
          (pair_subset_line a b (by simp)) (pair_subset_line a b (by simp))
          ha_bb₀ (pair_subset_line b b₀ (by simp)) hab
      exact hLa'_disj.le_bot ⟨hb₀La', hEq ▸ pair_subset_line b b₀ (by simp)⟩ |> False.elim)
    have hoa' : o ≠ a' := fun h => hb_not_La' (by
      have ha'_bb₀ : a' ∈ line b b₀ := h ▸ ho_bb₀
      have hEq : La' = line b b₀ :=
        IsLine.eq_of_mem_two hLa' ⟨b, b₀, hbb₀, rfl⟩ hb₀La' ha'La'
          (pair_subset_line b b₀ (by simp)) ha'_bb₀ hb₀a'
      exact hEq ▸ pair_subset_line b b₀ (by simp))
    have hob : o ≠ b := fun h => hb_not_aa' (h ▸ ho_aa')
    have hob₀ : o ≠ b₀ := fun h => hoa' (by
      by_contra hne
      have hEq : La' = line a a' :=
        IsLine.eq_of_mem_two hLa' ⟨a, a', haa', rfl⟩ (h ▸ hb₀La') ha'La'
          ho_aa' (pair_subset_line a a' (by simp)) hne
      exact hLa'_disj.le_bot ⟨hEq ▸ (pair_subset_line a a' (by simp) : a ∈ line a a'),
        (pair_subset_line a b (by simp) : a ∈ line a b)⟩)
    have hoc₀ : o ≠ c₀ := fun h => by
      have hc₀_aa' : c₀ ∈ line a a' := h ▸ ho_aa'
      have hEq : L' = line a a' :=
        IsLine.eq_of_mem_two hL' ⟨a, a', haa', rfl⟩ ha'L' hc₀L'
          (pair_subset_line a a' (by simp)) hc₀_aa' hc₀a'.symm
      exact haL' (hEq ▸ pair_subset_line a a' (by simp))
    have hoc₀_ne_Lc₀ : line o c₀ ≠ Lc₀ := fun h => by
      have hoLc₀ : o ∈ Lc₀ := h ▸ pair_subset_line o c₀ (by simp)
      have hEq : Lc₀ = line b b₀ :=
        IsLine.eq_of_mem_two hLc₀ ⟨b, b₀, hbb₀, rfl⟩ hoLc₀ hb₀Lc₀
          ho_bb₀ (pair_subset_line b b₀ (by simp)) hob₀
      exact hLc₀_disj.le_bot ⟨hEq ▸ (pair_subset_line b b₀ (by simp) : b ∈ line b b₀),
        (pair_subset_line b y (by simp) : b ∈ line b y)⟩
    obtain ⟨c, ⟨hc_oc₀, hc_by⟩, _⟩ :=
      proclus_plane_inter hProcl hPlane hLc₀ ⟨b, y, hyb.symm, rfl⟩ ⟨o, c₀, hoc₀, rfl⟩ hLc₀_disj
        ⟨pair_subset_line o c₀ (by simp), hc₀Lc₀⟩ hoc₀_ne_Lc₀
    have hcb : c ≠ b := fun h => by
      have hb_oc₀ : b ∈ line o c₀ := h ▸ hc_oc₀
      have hEq : line b b₀ = line o c₀ :=
        IsLine.eq_of_mem_two ⟨b, b₀, hbb₀, rfl⟩ ⟨o, c₀, hoc₀, rfl⟩
          ho_bb₀ (pair_subset_line b b₀ (by simp)) (pair_subset_line o c₀ (by simp)) hb_oc₀ hob
      have hc₀_bb₀ : c₀ ∈ line b b₀ := hEq ▸ pair_subset_line o c₀ (by simp)
      have hEq2 : Lc₀ = line b b₀ :=
        IsLine.eq_of_mem_two hLc₀ ⟨b, b₀, hbb₀, rfl⟩ hb₀Lc₀ hc₀Lc₀
          (pair_subset_line b b₀ (by simp)) hc₀_bb₀ hb₀c₀
      exact hLc₀_disj.le_bot ⟨hEq2 ▸ (pair_subset_line b b₀ (by simp) : b ∈ line b b₀),
        (pair_subset_line b y (by simp) : b ∈ line b y)⟩
    have hoc : o ≠ c := fun h => by
      have ho_by : o ∈ line b y := h ▸ hc_by
      have hEq : line b b₀ = line b y :=
        IsLine.eq_of_mem_two ⟨b, b₀, hbb₀, rfl⟩ ⟨b, y, hyb.symm, rfl⟩
          (pair_subset_line b b₀ (by simp)) ho_bb₀ (pair_subset_line b y (by simp)) ho_by hob.symm
      exact hLc₀_disj.le_bot ⟨hb₀Lc₀, hEq ▸ pair_subset_line b b₀ (by simp)⟩
    have hc_not_ab : c ∉ line a b := fun hc_ab =>
      hby_ne_ab (IsLine.eq_of_mem_two ⟨b, y, hyb.symm, rfl⟩ ⟨a, b, hab, rfl⟩
        (pair_subset_line b y (by simp)) hc_by (pair_subset_line a b (by simp)) hc_ab hcb.symm)
    have hT1 : IsTriangle a b c := isTriangle_of_not_mem_line hab hc_not_ab
    have hT2 : IsTriangle a' b₀ c₀ :=
      isTriangle_of_not_mem_line hb₀a'.symm (fun hc₀_a'b₀ => by
        have hEq : L' = line a' b₀ :=
          IsLine.eq_of_mem_two hL' ⟨a', b₀, hb₀a'.symm, rfl⟩ ha'L' hc₀L'
            (pair_subset_line a' b₀ (by simp)) hc₀_a'b₀ hc₀a'.symm
        exact hb₀_not_L' (hEq ▸ pair_subset_line a' b₀ (by simp)))
    have hdisjT : DisjointTriangles a b c a' b₀ c₀ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w ⟨hw1, hw2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl
      · rcases hw2 with rfl | rfl | rfl
        · exact haa' rfl
        · exact hLa'_disj.le_bot ⟨hb₀La', pair_subset_line w b (by simp)⟩
        · exact haL' hc₀L'
      · rcases hw2 with rfl | rfl | rfl
        · exact ha'b rfl
        · exact hbb₀ rfl
        · exact hc₀b rfl
      · rcases hw2 with rfl | rfl | rfl
        · exact hdisj.le_bot ⟨hyL, by
            have hEq : L' = line b y :=
              IsLine.eq_of_mem_two hL' ⟨b, y, hyb.symm, rfl⟩ hbL' ha'L'
                (pair_subset_line b y (by simp)) hc_by hcb.symm
            exact hEq ▸ pair_subset_line b y (by simp)⟩
        · exact hLc₀_disj.le_bot ⟨hb₀Lc₀, hc_by⟩
        · exact hLc₀_disj.le_bot ⟨hc₀Lc₀, hc_by⟩
    have ho_aa'_eq : line o a = line o a' :=
      (line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa).trans
        (line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa').symm
    have ho_bb₀_eq : line o b = line o b₀ :=
      (line_eq_of_mem ho_bb₀ (pair_subset_line b b₀ (by simp)) hob).trans
        (line_eq_of_mem ho_bb₀ (pair_subset_line b b₀ (by simp)) hob₀).symm
    have ho_cc₀_eq : line o c = line o c₀ :=
      line_eq_of_mem (pair_subset_line o c₀ (by simp)) hc_oc₀ hoc
    have hpersp : ArePerspectiveFrom o a b c a' b₀ c₀ :=
      ⟨hT1, hT2, ⟨o, a, hoa, rfl⟩, ⟨o, b, hob, rfl⟩, ⟨o, c, hoc, rfl⟩,
       ho_aa'_eq, ho_bb₀_eq, ho_cc₀_eq,
       fun heq => hb_not_aa' (by
         have h1 : line o a = line a a' :=
           line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa
         rw [← h1, heq]; exact pair_subset_line o b (by simp)),
       fun heq => haL' (by
         have h1 : line o a = line a a' :=
           line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa
         have hc₀_aa' : c₀ ∈ line a a' := by
           rw [← h1, heq, ho_cc₀_eq]; exact pair_subset_line o c₀ (by simp)
         have hEq : L' = line a a' :=
           IsLine.eq_of_mem_two hL' ⟨a, a', haa', rfl⟩ ha'L' hc₀L'
             (pair_subset_line a a' (by simp)) hc₀_aa' hc₀a'.symm
         rw [hEq]; exact pair_subset_line a a' (by simp)),
       fun heq => by
         have h1 : line o b = line b b₀ :=
           line_eq_of_mem ho_bb₀ (pair_subset_line b b₀ (by simp)) hob
         have hc₀_bb₀ : c₀ ∈ line b b₀ := by
           rw [← h1, heq, ho_cc₀_eq]; exact pair_subset_line o c₀ (by simp)
         have hEq : Lc₀ = line b b₀ :=
           IsLine.eq_of_mem_two hLc₀ ⟨b, b₀, hbb₀, rfl⟩ hb₀Lc₀ hc₀Lc₀
             (pair_subset_line b b₀ (by simp)) hc₀_bb₀ hb₀c₀
         exact hLc₀_disj.le_bot ⟨hEq ▸ (pair_subset_line b b₀ (by simp) : b ∈ line b b₀),
           (pair_subset_line b y (by simp) : b ∈ line b y)⟩⟩
    have hb_a'c₀ : b ∈ line a' c₀ := (hL'.line_eq ha'L' hc₀L' hc₀a'.symm).symm ▸ hbL'
    have h1_emp : line a b ∩ line a' b₀ = ∅ := by
      rw [hLa'.line_eq ha'La' hb₀La' hb₀a'.symm, Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp hLa'_disj
    have h2_emp : line b c ∩ line b₀ c₀ = ∅ := by
      rw [line_eq_of_mem (pair_subset_line b y (by simp)) hc_by hcb.symm,
        hLc₀.line_eq hb₀Lc₀ hc₀Lc₀ hb₀c₀, Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp hLc₀_disj
    have hac_emp := moufang_disjoint_of_two_disjoint hM hdisjT hpersp hb_a'c₀ h1_emp h2_emp
    rw [hL'.line_eq ha'L' hc₀L' hc₀a'.symm] at hac_emp
    obtain ⟨w, hw1, hw2⟩ := haI c hT1.ne_ac.symm
    exact Set.notMem_empty w (hac_emp ▸ ⟨hw1, hw2⟩)
  rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨a, a', haa', rfl⟩
    ⟨b, b', hbb', rfl⟩ ⟨b, b'', hbb'', rfl⟩ hb_not_aa'
    (pair_subset_line b b' (by simp)) (pair_subset_line b b'' (by simp)) hbb'_ne with h | h
  · exact hfinish c' b' Lc' hLc' hc'L' hc'b hc'a' hc'Lc' hLc'_disj hb'La' hb'Lc' h
  · exact hfinish c'' b'' Lc'' hLc'' hc''L' hc''b hc''a' hc''Lc'' hLc''_disj hb''La' hb''Lc'' h

/-- **Lemma 10.6.14**: Every `ℵ₀`-long Moufang Proclus plane is bi-Bolyai. -/
theorem isBiBolyai_of_aleph0_proclus_plane_isMoufang (hInf : IsLong X ℵ₀)
    (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) (hM : IsMoufang X) :
    IsBiBolyai X := by
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hPlane⟩
  intro A₀ B₀ hconc hBA₀ hBB₀ L hL _
  refine ⟨hL, fun a haL => ?_⟩
  -- Helper: given a Bolyai line M and a point p,
  -- get a line M' through p with M' = M ∨ Disjoint M' M
  have hbol_thru : ∀ {M : Set X}, IsBolyaiLine M → ∀ p : X,
      ∃ M' : Set X, IsLine M' ∧ p ∈ M' ∧ (M' = M ∨ Disjoint M' M) := by
    intro M hBM p
    by_cases hpM : p ∈ M
    · exact ⟨M, hBM.1, hpM, Or.inl rfl⟩
    · obtain ⟨M', hM', hpM', _, hM'_disj⟩ :=
        (isBolyaiLine_iff_planes hBM.1).mp hBM Set.univ hP (Set.subset_univ _) p ⟨trivial, hpM⟩
      exact ⟨M', hM', hpM', Or.inr (Set.disjoint_iff_inter_eq_empty.mpr hM'_disj)⟩
  obtain ⟨A, hA, haA, hAA₀⟩ := hbol_thru hBA₀ a
  by_cases hAL_disj : Disjoint A L
  · exact ⟨A, hA, haA, fun z hz =>
      ⟨by rw [← plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL (Set.subset_univ _)
            trivial haL]
          trivial,
        fun hzL => hAL_disj.le_bot ⟨hz, hzL⟩⟩⟩
  rw [Set.not_disjoint_iff] at hAL_disj
  obtain ⟨b, hbA, hbL⟩ := hAL_disj
  have hab : a ≠ b := fun h => haL (h ▸ hbL)
  obtain ⟨B, hB, hbB, hBB₀'⟩ := hbol_thru hBB₀ b
  -- If B = L, then since B is Bolyai, L is Bolyai and we are done
  by_cases hBL : B = L
  · have hBL_bol : IsBolyaiLine L := by
      rcases hBB₀' with rfl | hdisj_B
      · rwa [← hBL]
      · refine (isBolyaiLine_iff_planes hL).mpr fun Q hQ _ x hx => ?_
        have hQ_univ : Q = Set.univ :=
          h3rk Q Set.univ hQ.1 isFlat_univ (Set.subset_univ Q) (hQ.2.trans hPlane.symm)
            (by rw [hQ.2]; exact Cardinal.ofNat_lt_aleph0) (by rw [hQ.2])
        subst hQ_univ
        have hPP := isParaPlayfair_of_aleph0_proclus_plane_isMoufang hInf hProcl hPlane hM
        obtain ⟨Λ, hΛ, _⟩ := hPP Set.univ L B₀ hP hL hBB₀.1 (Set.subset_univ _) (Set.subset_univ _)
          (hBL ▸ hdisj_B) x hx
        exact ⟨Λ, hΛ.1, hΛ.2.1, Set.subset_univ _, parallelLines.inter_eq_empty hΛ⟩
    exact hBL_bol.2 a haL
  -- Also if A = B, impossible since A₀, B₀ are concurrent and A ∥ A₀, B ∥ B₀
  have hA_ne_B : A ≠ B := by
    intro hAB
    obtain ⟨o₀, ⟨ho₀A₀, ho₀B₀⟩, _⟩ := hconc.2.2
    rcases hAA₀ with rfl | hdisjA
    · rcases hBB₀' with rfl | hdisjB
      · exact hconc.ne hAB
      · exact hdisjB.le_bot ⟨hAB ▸ ho₀A₀, ho₀B₀⟩
    · rcases hBB₀' with rfl | hdisjB
      · exact hdisjA.le_bot ⟨hAB ▸ ho₀B₀, ho₀A₀⟩
      · have hEq : A₀ = B₀ := by
          have h1 : A₀ ∈ parallelLines Set.univ A o₀ :=
            ⟨hconc.1, ho₀A₀, fun z hz => ⟨trivial, fun hzA => hdisjA.le_bot ⟨hzA, hz⟩⟩⟩
          have h2 : B₀ ∈ parallelLines Set.univ A o₀ :=
            ⟨hconc.2.1, ho₀B₀, fun z hz => ⟨trivial, fun hzA => hdisjB.le_bot ⟨hAB ▸ hzA, hz⟩⟩⟩
          exact hProcl Set.univ A hP hA (Set.subset_univ _) o₀
            ⟨trivial, fun ho₀A => hdisjA.le_bot ⟨ho₀A, ho₀A₀⟩⟩ h1 h2
        exact hconc.ne hEq
  -- Note: A and B are Bolyai lines (being parallel to Bolyai lines in a para-Playfair plane)
  have hPP := isParaPlayfair_of_aleph0_proclus_plane_isMoufang hInf hProcl hPlane hM
  have hA_bol : ∀ x : X, x ∉ A → ∃ A' : Set X, IsLine A' ∧ x ∈ A' ∧ Disjoint A' A := by
    intro x hxA
    rcases hAA₀ with rfl | hdisjA
    · obtain ⟨A', hA', hxA', _, hA'_disj⟩ :=
        (isBolyaiLine_iff_planes hA).mp hBA₀ Set.univ hP (Set.subset_univ _) x ⟨trivial, hxA⟩
      exact ⟨A', hA', hxA', Set.disjoint_iff_inter_eq_empty.mpr hA'_disj⟩
    · obtain ⟨A', hA', _⟩ := hPP Set.univ A A₀ hP hA hBA₀.1 (Set.subset_univ _) (Set.subset_univ _)
        hdisjA x ⟨trivial, hxA⟩
      exact ⟨A', hA'.1, hA'.2.1, Set.disjoint_iff_inter_eq_empty.mpr
        (parallelLines.inter_eq_empty hA')⟩
  have hB_bol : ∀ x : X, x ∉ B → ∃ B' : Set X, IsLine B' ∧ x ∈ B' ∧ Disjoint B' B := by
    intro x hxB
    rcases hBB₀' with rfl | hdisjB
    · obtain ⟨B', hB', hxB', _, hB'_disj⟩ :=
        (isBolyaiLine_iff_planes hB).mp hBB₀ Set.univ hP (Set.subset_univ _) x ⟨trivial, hxB⟩
      exact ⟨B', hB', hxB', Set.disjoint_iff_inter_eq_empty.mpr hB'_disj⟩
    · obtain ⟨B', hB', _⟩ := hPP Set.univ B B₀ hP hB hBB₀.1 (Set.subset_univ _) (Set.subset_univ _)
        hdisjB x ⟨trivial, hxB⟩
      exact ⟨B', hB'.1, hB'.2.1,
        Set.disjoint_iff_inter_eq_empty.mpr (parallelLines.inter_eq_empty hB')⟩
  -- Pick a' ∈ L \ {b}, and distinct c', c'' ∈ L \ {a', b}
  obtain ⟨a', ha'L, ha'b⟩ := hL.exists_ne b
  have hL_eq : L = line b a' := (hL.line_eq hbL ha'L ha'b.symm).symm
  obtain ⟨c', hc'_ba', hc'_not⟩ := exists_mem_line_not_mem_finite hInf ha'b.symm
    ((Set.finite_singleton b).union (Set.finite_singleton a'))
  have hc'L : c' ∈ L := hL_eq ▸ hc'_ba'
  have hc'b : c' ≠ b := fun h => hc'_not (Or.inl h)
  have hc'a' : c' ≠ a' := fun h => hc'_not (Or.inr h)
  obtain ⟨c'', hc''_ba', hc''_not⟩ := exists_mem_line_not_mem_finite hInf ha'b.symm
    (((Set.finite_singleton b).union (Set.finite_singleton a')).union (Set.finite_singleton c'))
  have hc''L : c'' ∈ L := hL_eq ▸ hc''_ba'
  have hc''b : c'' ≠ b := fun h => hc''_not (Or.inl (Or.inl h))
  have hc''a' : c'' ≠ a' := fun h => hc''_not (Or.inl (Or.inr h))
  have hc''c' : c'' ≠ c' := fun h => hc''_not (Or.inr h)
  have ha'_not_A : a' ∉ A := fun ha'A =>
    haL (IsLine.eq_of_mem_two hA hL hbA ha'A hbL ha'L ha'b.symm ▸ haA)
  have hc'_not_B : c' ∉ B := fun hc'B =>
    hBL (IsLine.eq_of_mem_two hB hL hbB hc'B hbL hc'L hc'b.symm)
  have hc''_not_B : c'' ∉ B := fun hc''B =>
    hBL (IsLine.eq_of_mem_two hB hL hbB hc''B hbL hc''L hc''b.symm)
  obtain ⟨A', hA', ha'A', hA'_disj⟩ := hA_bol a' ha'_not_A
  obtain ⟨B', hB', hc'B', hB'_disj⟩ := hB_bol c' hc'_not_B
  obtain ⟨B'', hB'', hc''B'', hB''_disj⟩ := hB_bol c'' hc''_not_B
  -- B meets A' at a unique point, hence A' meets B' and B'' at b', b''
  obtain ⟨p₀, hp₀, _⟩ :=
    proclus_plane_inter hProcl hPlane hA hA' hB hA'_disj.symm ⟨hbB, hbA⟩ hA_ne_B.symm
  have hA'_ne_B : A' ≠ B := fun h => hA'_disj.le_bot ⟨h ▸ hbB, hbA⟩
  obtain ⟨b', ⟨hb'A', hb'B'⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hB hB' hA' hB'_disj.symm ⟨hp₀.2, hp₀.1⟩ hA'_ne_B
  obtain ⟨b'', ⟨hb''A', hb''B''⟩, _⟩ :=
    proclus_plane_inter hProcl hPlane hB hB'' hA' hB''_disj.symm ⟨hp₀.2, hp₀.1⟩ hA'_ne_B
  have hb'b'' : b' ≠ b'' := fun h => by
    have h1 : B' ∈ parallelLines Set.univ B b' :=
      ⟨hB', hb'B', fun z hz => ⟨trivial, fun hzB => hB'_disj.le_bot ⟨hz, hzB⟩⟩⟩
    have h2 : B'' ∈ parallelLines Set.univ B b' :=
      ⟨hB'', h ▸ hb''B'', fun z hz => ⟨trivial, fun hzB => hB''_disj.le_bot ⟨hz, hzB⟩⟩⟩
    have hEq : B' = B'' :=
      hProcl Set.univ B hP hB (Set.subset_univ _) b'
        ⟨trivial, fun hb'B => hB'_disj.le_bot ⟨hb'B', hb'B⟩⟩ h1 h2
    have hEqL : L = B' :=
      IsLine.eq_of_mem_two hL hB' hc'L hc''L hc'B' (hEq ▸ hc''B'') hc''c'.symm
    exact hB'_disj.le_bot ⟨hEqL ▸ hbL, hbB⟩
  have hb_not_A' : b ∉ A' := fun h => hA'_disj.le_bot ⟨h, hbA⟩
  have hbb' : b ≠ b' := fun h => hb_not_A' (h ▸ hb'A')
  have hbb'' : b ≠ b'' := fun h => hb_not_A' (h ▸ hb''A')
  have hbb'_ne : line b b' ≠ line b b'' := fun heq => by
    have h1 : line b' b'' = line b b' :=
      line_eq_of_mem (pair_subset_line b b' (by simp))
        (heq ▸ pair_subset_line b b'' (by simp)) hb'b''
    have h2 : line b' b'' = A' := hA'.line_eq hb'A' hb''A' hb'b''
    exact hb_not_A' (h2 ▸ h1 ▸ pair_subset_line b b' (by simp))
  have haa' : a ≠ a' := fun h => haL (h ▸ ha'L)
  have hb_not_aa' : b ∉ line a a' := fun h => by
    have hEq : L = line a a' :=
      IsLine.eq_of_mem_two hL ⟨a, a', haa', rfl⟩ hbL ha'L h
        (pair_subset_line a a' (by simp)) ha'b.symm
    exact haL (hEq ▸ pair_subset_line a a' (by simp))
  -- Symmetric finish once (line b b₀ ∩ line a a').Nonempty
  have hfinish : ∀ (c₀ b₀ : X) (B₀' : Set X),
      IsLine B₀' → c₀ ∈ L → c₀ ≠ b → c₀ ≠ a' → c₀ ∈ B₀' →
      Disjoint B₀' B → b₀ ∈ A' → b₀ ∈ B₀' →
      (line b b₀ ∩ line a a').Nonempty →
      ∃ Λ : Set X, IsLine Λ ∧ a ∈ Λ ∧ Λ ⊆ flatHull (insert a L) \ L := by
    intro c₀ b₀ B₀' hB₀' hc₀L hc₀b hc₀a' hc₀B₀' hB₀'_disj hb₀A' hb₀B₀' ⟨o, ho_bb₀, ho_aa'⟩
    have hbb₀ : b ≠ b₀ := fun h => hb_not_A' (h ▸ hb₀A')
    have hb₀_not_L : b₀ ∉ L := fun hb₀L => by
      by_cases hb₀a' : b₀ = a'
      · have hEq : L = B₀' :=
          IsLine.eq_of_mem_two hL hB₀' ha'L hc₀L (hb₀a' ▸ hb₀B₀') hc₀B₀' hc₀a'.symm
        exact hB₀'_disj.le_bot ⟨hEq ▸ hbL, hbB⟩
      · have hEq : L = A' :=
          IsLine.eq_of_mem_two hL hA' hb₀L ha'L hb₀A' ha'A' hb₀a'
        exact hb_not_A' (hEq ▸ hbL)
    have hb₀a' : b₀ ≠ a' := fun h => hb₀_not_L (h ▸ ha'L)
    have hb₀c₀ : b₀ ≠ c₀ := fun h => hb₀_not_L (h ▸ hc₀L)
    have hoa : o ≠ a := fun h => by
      have ha_bb₀ : a ∈ line b b₀ := h ▸ ho_bb₀
      have hEq : A = line b b₀ :=
        IsLine.eq_of_mem_two hA ⟨b, b₀, hbb₀, rfl⟩ haA hbA ha_bb₀
          (pair_subset_line b b₀ (by simp)) hab
      exact hA'_disj.le_bot ⟨hb₀A', hEq ▸ pair_subset_line b b₀ (by simp)⟩
    have hoa' : o ≠ a' := fun h => hb_not_A' (by
      have ha'_bb₀ : a' ∈ line b b₀ := h ▸ ho_bb₀
      have hEq : A' = line b b₀ :=
        IsLine.eq_of_mem_two hA' ⟨b, b₀, hbb₀, rfl⟩ hb₀A' ha'A'
          (pair_subset_line b b₀ (by simp)) ha'_bb₀ hb₀a'
      exact hEq ▸ pair_subset_line b b₀ (by simp))
    have hob : o ≠ b := fun h => hb_not_aa' (h ▸ ho_aa')
    have hob₀ : o ≠ b₀ := fun h => hoa' (by
      by_contra hne
      have hEq : A' = line a a' :=
        IsLine.eq_of_mem_two hA' ⟨a, a', haa', rfl⟩ (h ▸ hb₀A') ha'A'
          ho_aa' (pair_subset_line a a' (by simp)) hne
      exact hA'_disj.le_bot ⟨hEq ▸ pair_subset_line a a' (by simp), haA⟩)
    have hoc₀ : o ≠ c₀ := fun h => by
      have hc₀_aa' : c₀ ∈ line a a' := h ▸ ho_aa'
      have hEq : L = line a a' :=
        IsLine.eq_of_mem_two hL ⟨a, a', haa', rfl⟩ ha'L hc₀L
          (pair_subset_line a a' (by simp)) hc₀_aa' hc₀a'.symm
      exact haL (hEq ▸ pair_subset_line a a' (by simp))
    have hoc₀_ne_B₀' : line o c₀ ≠ B₀' := fun h => by
      have hoB₀' : o ∈ B₀' := h ▸ pair_subset_line o c₀ (by simp)
      have hEq : B₀' = line b b₀ :=
        IsLine.eq_of_mem_two hB₀' ⟨b, b₀, hbb₀, rfl⟩ hoB₀' hb₀B₀'
          ho_bb₀ (pair_subset_line b b₀ (by simp)) hob₀
      exact hB₀'_disj.le_bot ⟨hEq ▸ pair_subset_line b b₀ (by simp), hbB⟩
    obtain ⟨c, ⟨hc_oc₀, hcB⟩, _⟩ :=
      proclus_plane_inter hProcl hPlane hB₀' hB ⟨o, c₀, hoc₀, rfl⟩ hB₀'_disj
        ⟨pair_subset_line o c₀ (by simp), hc₀B₀'⟩ hoc₀_ne_B₀'
    have hcb : c ≠ b := fun h => by
      have hb_oc₀ : b ∈ line o c₀ := h ▸ hc_oc₀
      have hEq : line b b₀ = line o c₀ :=
        IsLine.eq_of_mem_two ⟨b, b₀, hbb₀, rfl⟩ ⟨o, c₀, hoc₀, rfl⟩
          ho_bb₀ (pair_subset_line b b₀ (by simp)) (pair_subset_line o c₀ (by simp)) hb_oc₀ hob
      have hc₀_bb₀ : c₀ ∈ line b b₀ := hEq ▸ pair_subset_line o c₀ (by simp)
      have hEq2 : B₀' = line b b₀ :=
        IsLine.eq_of_mem_two hB₀' ⟨b, b₀, hbb₀, rfl⟩ hb₀B₀' hc₀B₀'
          (pair_subset_line b b₀ (by simp)) hc₀_bb₀ hb₀c₀
      exact hB₀'_disj.le_bot ⟨hEq2 ▸ pair_subset_line b b₀ (by simp), hbB⟩
    have hoc : o ≠ c := fun h => by
      have hoB : o ∈ B := h ▸ hcB
      have hEq : line b b₀ = B :=
        IsLine.eq_of_mem_two ⟨b, b₀, hbb₀, rfl⟩ hB
          (pair_subset_line b b₀ (by simp)) ho_bb₀ hbB hoB hob.symm
      exact hB₀'_disj.le_bot ⟨hb₀B₀', hEq ▸ pair_subset_line b b₀ (by simp)⟩
    have hc_not_ab : c ∉ line a b := fun hc_ab =>
      hA_ne_B (IsLine.eq_of_mem_two hA hB hbA (hA.line_eq haA hbA hab ▸ hc_ab) hbB hcB hcb.symm)
    have hT1 : IsTriangle a b c := isTriangle_of_not_mem_line hab hc_not_ab
    have hT2 : IsTriangle a' b₀ c₀ :=
      isTriangle_of_not_mem_line hb₀a'.symm (fun hc₀_a'b₀ => by
        have hEq : L = line a' b₀ :=
          IsLine.eq_of_mem_two hL ⟨a', b₀, hb₀a'.symm, rfl⟩ ha'L hc₀L
            (pair_subset_line a' b₀ (by simp)) hc₀_a'b₀ hc₀a'.symm
        exact hb₀_not_L (hEq ▸ pair_subset_line a' b₀ (by simp)))
    have hdisjT : DisjointTriangles a b c a' b₀ c₀ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w ⟨hw1, hw2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl
      · rcases hw2 with rfl | rfl | rfl
        · exact haa' rfl
        · exact hA'_disj.le_bot ⟨hb₀A', haA⟩
        · exact haL hc₀L
      · rcases hw2 with rfl | rfl | rfl
        · exact ha'b rfl
        · exact hbb₀ rfl
        · exact hc₀b rfl
      · rcases hw2 with rfl | rfl | rfl
        · exact hBL (IsLine.eq_of_mem_two hB hL hbB hcB hbL ha'L hcb.symm)
        · exact hB₀'_disj.le_bot ⟨hb₀B₀', hcB⟩
        · exact hB₀'_disj.le_bot ⟨hc₀B₀', hcB⟩
    have ho_aa'_eq : line o a = line o a' :=
      (line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa).trans
        (line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa').symm
    have ho_bb₀_eq : line o b = line o b₀ :=
      (line_eq_of_mem ho_bb₀ (pair_subset_line b b₀ (by simp)) hob).trans
        (line_eq_of_mem ho_bb₀ (pair_subset_line b b₀ (by simp)) hob₀).symm
    have ho_cc₀_eq : line o c = line o c₀ :=
      line_eq_of_mem (pair_subset_line o c₀ (by simp)) hc_oc₀ hoc
    have hpersp : ArePerspectiveFrom o a b c a' b₀ c₀ :=
      ⟨hT1, hT2, ⟨o, a, hoa, rfl⟩, ⟨o, b, hob, rfl⟩, ⟨o, c, hoc, rfl⟩,
       ho_aa'_eq, ho_bb₀_eq, ho_cc₀_eq,
       fun heq => hb_not_aa' (by
         have h1 : line o a = line a a' :=
           line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa
         rw [← h1, heq]; exact pair_subset_line o b (by simp)),
       fun heq => haL (by
         have h1 : line o a = line a a' :=
           line_eq_of_mem ho_aa' (pair_subset_line a a' (by simp)) hoa
         have hc₀_aa' : c₀ ∈ line a a' := by
           rw [← h1, heq, ho_cc₀_eq]; exact pair_subset_line o c₀ (by simp)
         have hEq : L = line a a' :=
           IsLine.eq_of_mem_two hL ⟨a, a', haa', rfl⟩ ha'L hc₀L
             (pair_subset_line a a' (by simp)) hc₀_aa' hc₀a'.symm
         rw [hEq]; exact pair_subset_line a a' (by simp)),
       fun heq => hB₀'_disj.le_bot ⟨hc₀B₀', by
         have h1 : line o b = line b b₀ :=
           line_eq_of_mem ho_bb₀ (pair_subset_line b b₀ (by simp)) hob
         have hc₀_bb₀ : c₀ ∈ line b b₀ := by
           rw [← h1, heq, ho_cc₀_eq]; exact pair_subset_line o c₀ (by simp)
         have hEq : B₀' = line b b₀ :=
           IsLine.eq_of_mem_two hB₀' ⟨b, b₀, hbb₀, rfl⟩ hb₀B₀' hc₀B₀'
             (pair_subset_line b b₀ (by simp)) hc₀_bb₀ hb₀c₀
         exact absurd (hEq ▸ pair_subset_line b b₀ (by simp))
           (fun hbB₀' => hB₀'_disj.le_bot ⟨hbB₀', hbB⟩)⟩⟩
    have hb_a'c₀ : b ∈ line a' c₀ := (hL.line_eq ha'L hc₀L hc₀a'.symm).symm ▸ hbL
    have h1_emp : line a b ∩ line a' b₀ = ∅ := by
      rw [hA.line_eq haA hbA hab, hA'.line_eq ha'A' hb₀A' hb₀a'.symm, Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp hA'_disj
    have h2_emp : line b c ∩ line b₀ c₀ = ∅ := by
      rw [hB.line_eq hbB hcB hcb.symm, hB₀'.line_eq hb₀B₀' hc₀B₀' hb₀c₀, Set.inter_comm]
      exact Set.disjoint_iff_inter_eq_empty.mp hB₀'_disj
    have hac_emp := moufang_disjoint_of_two_disjoint hM hdisjT hpersp hb_a'c₀ h1_emp h2_emp
    rw [hL.line_eq ha'L hc₀L hc₀a'.symm] at hac_emp
    refine ⟨line a c, ⟨a, c, hT1.ne_ac, rfl⟩, pair_subset_line a c (by simp), fun z hz => ?_⟩
    rw [← plane_eq_flatHull_insert_of_isKRanked_three h3rk hP hL (Set.subset_univ _) trivial haL]
    exact ⟨trivial, fun hzL => Set.notMem_empty z (hac_emp ▸ ⟨hz, hzL⟩)⟩
  rcases exists_inter_of_two_lines_through_not_mem hProcl hPlane ⟨a, a', haa', rfl⟩
    ⟨b, b', hbb', rfl⟩ ⟨b, b'', hbb'', rfl⟩ hb_not_aa'
    (pair_subset_line b b' (by simp)) (pair_subset_line b b'' (by simp)) hbb'_ne with h | h
  · exact hfinish c' b' B' hB' hc'L hc'b hc'a' hc'B' hB'_disj hb'A' hb'B' h
  · exact hfinish c'' b'' B'' hB'' hc''L hc''b hc''a' hc''B'' hB''_disj hb''A' hb''B'' h

/-- **Theorem 10.6.8**: Every Moufang proaffine regular liner is completely regular. -/
theorem isCompletelyRegular_of_isMoufang_isProaffine_isRegular (hM : IsMoufang X)
    (hPA : IsProaffine X) (hReg : IsRegular X) : IsCompletelyRegular X := by
  by_cases hrk3 : rank (Set.univ : Set X) = 3
  · by_cases hProj : IsProjective X
    · rw [isCompletelyRegular_iff]
      refine ⟨hReg, fun P L L' hP hL hL' hLP hL'P hdisj => ?_,
        fun L Λ hconc hBL _ => ?_⟩
      · exfalso
        obtain ⟨x, hx1, hx2⟩ := hProj.inter_nonempty_of_subset_plane hP hL hL' hLP hL'P
        exact hdisj.le_bot ⟨hx1, hx2⟩
      · exfalso
        obtain ⟨L', hL', hdisj, hcop⟩ :=
          exists_disjoint_coplanar_of_isBolyaiLine (hrk3 ▸ le_rfl) hBL
        obtain ⟨x, hx1, hx2⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hrk3⟩
          hBL.1 hL' (Set.subset_univ _) (Set.subset_univ _)
        exact Set.notMem_empty x (hdisj ▸ ⟨hx1, hx2⟩)
    · have hProcl : IsProclus X :=
        ((proclus_tfae (X := X)).out 2 1).mp
          (And.intro hPA (isKProregular_of_isKRegular
          ((isRegular_iff_forall_isKRegular.mp hReg) 3)))
      by_cases h3 : IsLong X 3
      · by_cases hFin : Finite X
        · obtain ⟨Y, instY, S, ⟨e⟩, hPC⟩ :=
            hasProjectiveCompletion_of_finite_proaffine_regular hProj hPA hReg
          have h3S : IsLong S 3 := fun L hL => by
            rw [← Cardinal.mk_image_eq e.symm.injective]
            exact h3 (e.symm '' L) ((e.symm.isLine_image_iff L).mpr hL)
          have hMS : IsMoufang S := by
            intro a b c a' b' c' hdisj hpersp hb'
            let e' := e.symm
            have hdisjX : DisjointTriangles (e' a) (e' b) (e' c) (e' a') (e' b') (e' c') := by
              apply Set.eq_empty_iff_forall_notMem.mpr
              intro x ⟨hx1, hx2⟩
              have hfx1 : e x ∈ ({a, b, c} : Set S) := by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
                rcases hx1 with rfl | rfl | rfl <;> simp [e', LinerEquiv.symm]
              have hfx2 : e x ∈ ({a', b', c'} : Set S) := by
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2 ⊢
                rcases hx2 with rfl | rfl | rfl <;> simp [e', LinerEquiv.symm]
              exact Set.notMem_empty (e x) (hdisj ▸ ⟨hfx1, hfx2⟩)
            have hperspX : AreCentrallyPerspective
              (e' a) (e' b) (e' c) (e' a') (e' b') (e' c') := by
              obtain ⟨o, hT1, hT2, hLoa, hLob, hLoc, hoa, hob, hoc, hab, hac, hbc⟩ := hpersp
              refine ⟨e' o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · have h : ({e' a, e' b, e' c} : Set X) = e' '' {a, b, c} := by
                  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨a, Or.inl rfl, rfl⟩
                    · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
                    · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
                  · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp
                change rank ({e' a, e' b, e' c} : Set X) = 3; rw [h, e'.rank_image]; exact hT1
              · have h : ({e' a', e' b', e' c'} : Set X) = e' '' {a', b', c'} := by
                  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
                  constructor
                  · rintro (rfl | rfl | rfl)
                    · exact ⟨a', Or.inl rfl, rfl⟩
                    · exact ⟨b', Or.inr (Or.inl rfl), rfl⟩
                    · exact ⟨c', Or.inr (Or.inr rfl), rfl⟩
                  · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp
                change rank ({e' a', e' b', e' c'} : Set X) = 3; rw [h, e'.rank_image]; exact hT2
              · rw [← e'.image_line]; exact (e'.isLine_image_iff _).mpr hLoa
              · rw [← e'.image_line]; exact (e'.isLine_image_iff _).mpr hLob
              · rw [← e'.image_line]; exact (e'.isLine_image_iff _).mpr hLoc
              · rw [← e'.image_line, ← e'.image_line, hoa]
              · rw [← e'.image_line, ← e'.image_line, hob]
              · rw [← e'.image_line, ← e'.image_line, hoc]
              · intro h; apply hab
                rw [← e'.image_line, ← e'.image_line] at h; exact e'.injective.image_injective h
              · intro h; apply hac
                rw [← e'.image_line, ← e'.image_line] at h; exact e'.injective.image_injective h
              · intro h; apply hbc
                rw [← e'.image_line, ← e'.image_line] at h; exact e'.injective.image_injective h
            have hb'X : e' b' ∈ line (e' a) (e' c) := by
              rw [← e'.image_line]; exact ⟨b', hb', rfl⟩
            have hres := hM (e' a) (e' b) (e' c) (e' a') (e' b') (e' c') hdisjX hperspX hb'X
            have hT_img : e' '' ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪
                (line a c ∩ line a' c')) =
                (line (e' a) (e' b) ∩ line (e' a') (e' b')) ∪
                (line (e' b) (e' c) ∩ line (e' b') (e' c')) ∪
                (line (e' a) (e' c) ∩ line (e' a') (e' c')) := by
              simp only [Set.image_union, Set.image_inter e'.injective, e'.image_line]
            change rank _ = 0 ∨ rank _ = 2
            rw [← e'.rank_image, hT_img]
            exact hres
          have hHflat := (isFlat_horizon_and_isCompletelyRegular_of_isMoufang hPC h3S hMS).1
          have hiff := (isCompletelyRegular_tfae hProj).out 3 1
          exact hiff.mp ⟨hReg, Y, instY, S, ⟨e⟩, hPC, hHflat⟩
        · have : Infinite X := not_finite_iff_infinite.mp hFin
          have hInf : IsLong X ℵ₀ :=
            isLong_aleph0_of_infinite_proclus_regular_plane h3 hProcl hReg hrk3
          exact isCompletelyRegular_iff.mpr
            ⟨hReg, isParaPlayfair_of_aleph0_proclus_plane_isMoufang hInf hProcl hrk3 hM,
              isBiBolyai_of_aleph0_proclus_plane_isMoufang hInf hProcl hrk3 hM⟩
      · obtain ⟨_, _, H, _, hH1, hEquiv⟩ :=
          small_proclus_plane_structure hProcl hrk3 hProj h3
        let : Liner FanoPt.{u} := fanoLiner.{u}
        obtain ⟨hHcard, _⟩ := hH1 (Or.inl hReg)
        have hHne : H.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hHcard
          simp at hHcard
        obtain ⟨p, hp⟩ := hHne
        have hHsub : H.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hHcard.le
        have hH_eq : H = {p} := hHsub.eq_singleton_of_mem hp
        have hHflat : IsFlat H := hH_eq ▸ isFlat_singleton p
        have hS_sdiff : (Set.univ : Set FanoPt.{u}) \ (Set.univ \ H) = H := by
          ext x; simp
        have hPC : IsProjectiveCompletion (Set.univ \ H : Set FanoPt.{u}) := by
          refine ⟨⟨?_, ?_⟩, fano_isProjective, fun hrk2 => ?_⟩
          · intro L hL; rw [fano_isSteiner.mk_line hL]
          · rw [hS_sdiff, flatHull_eq_self hHflat, hH_eq]
            intro heq
            have h7le1 : (7 : Cardinal.{u}) ≤ 1 := by
              have hmk : #(Set.univ : Set FanoPt.{u}) = 7 := by
                rw [Cardinal.mk_univ, Cardinal.mk_fintype]
                simp [FanoPt]
              rw [← hmk, ← heq, Cardinal.mk_singleton]
            exact not_lt_of_ge h7le1 (by norm_num)
          · rw [hS_sdiff, hH_eq]; exact ⟨p, rfl⟩
        have hiff := (isCompletelyRegular_tfae hProj).out 3 1
        exact hiff.mp
          ⟨hReg, FanoPt.{u}, fanoLiner.{u}, Set.univ \ H, hEquiv, hPC, hS_sdiff.symm ▸ hHflat⟩
  · exact isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk3

/-- **Corollary 10.6.15**: Every Desarguesian proaffine regular liner is completely regular. -/
theorem isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular (hDes : IsDesarguesian X)
    (hPA : IsProaffine X) (hReg : IsRegular X) : IsCompletelyRegular X :=
  isCompletelyRegular_of_isMoufang_isProaffine_isRegular
    (isMoufang_of_isDesarguesian hDes) hPA hReg

end MoufangCompleteHelpers

end Liner
