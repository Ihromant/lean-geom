import LeanGeom.Liner.Desargues.Proclus

/-!
# Desargues' Theorem for Projective Liners (Chapter 10, §10.3)

This file defines disjoint and centrally perspective triangles (Definition 10.3.2) and proves
Desargues' Theorem for 3-long projective liners of rank ≠ 3 (Theorem 10.3.3).

## Main definitions
* `Liner.DisjointTriangles`: two triangles with disjoint vertex sets.
* `Liner.ArePerspectiveFrom`: two triangles perspective from a point `o`.
* `Liner.AreCentrallyPerspective`: two triangles perspective from some point.

## Main results
* `Liner.desargues_projective`: Desargues' Theorem for 3-long projective liners of rank ≠ 3
  (Theorem 10.3.3).
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Two triangles `a b c` and `a' b' c'` are *disjoint* if their vertex sets are disjoint
(Definition 10.3.2). -/
def DisjointTriangles (a b c a' b' c' : X) : Prop :=
  ({a, b, c} : Set X) ∩ {a', b', c'} = ∅

/-- Two triangles `a b c` and `a' b' c'` are *perspective from a point `o`* if
`line o a = line o a'`, `line o b = line o b'`, and `line o c = line o c'` are three
pairwise distinct lines (Definition 10.3.2). -/
def ArePerspectiveFrom (o a b c a' b' c' : X) : Prop :=
  IsTriangle a b c ∧ IsTriangle a' b' c' ∧
    IsLine (line o a) ∧ IsLine (line o b) ∧ IsLine (line o c) ∧
    line o a = line o a' ∧ line o b = line o b' ∧ line o c = line o c' ∧
    line o a ≠ line o b ∧ line o a ≠ line o c ∧ line o b ≠ line o c

/-- Two triangles `a b c` and `a' b' c'` are *centrally perspective* if they are perspective
from some point `o` (Definition 10.3.2). -/
def AreCentrallyPerspective (a b c a' b' c' : X) : Prop :=
  ∃ o : X, ArePerspectiveFrom o a b c a' b' c'

namespace ArePerspectiveFrom

variable {o a b c a' b' c' : X}

lemma ne_oa (h : ArePerspectiveFrom o a b c a' b' c') : o ≠ a := fun heq => by
  have hL := h.2.2.1
  rw [heq, line_self] at hL
  have hrk := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  rw [rank_singleton] at hrk
  norm_num at hrk

lemma ne_ob (h : ArePerspectiveFrom o a b c a' b' c') : o ≠ b := fun heq => by
  have hL := h.2.2.2.1
  rw [heq, line_self] at hL
  have hrk := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  rw [rank_singleton] at hrk
  norm_num at hrk

lemma ne_oc (h : ArePerspectiveFrom o a b c a' b' c') : o ≠ c := fun heq => by
  have hL := h.2.2.2.2.1
  rw [heq, line_self] at hL
  have hrk := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  rw [rank_singleton] at hrk
  norm_num at hrk

lemma ne_oa' (h : ArePerspectiveFrom o a b c a' b' c') : o ≠ a' := fun heq => by
  have hL : IsLine (line o a') := h.2.2.2.2.2.1 ▸ h.2.2.1
  rw [heq, line_self] at hL
  have hrk := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  rw [rank_singleton] at hrk
  norm_num at hrk

lemma ne_ob' (h : ArePerspectiveFrom o a b c a' b' c') : o ≠ b' := fun heq => by
  have hL : IsLine (line o b') := h.2.2.2.2.2.2.1 ▸ h.2.2.2.1
  rw [heq, line_self] at hL
  have hrk := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  rw [rank_singleton] at hrk
  norm_num at hrk

lemma ne_oc' (h : ArePerspectiveFrom o a b c a' b' c') : o ≠ c' := fun heq => by
  have hL : IsLine (line o c') := h.2.2.2.2.2.2.2.1 ▸ h.2.2.2.2.1
  rw [heq, line_self] at hL
  have hrk := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  rw [rank_singleton] at hrk
  norm_num at hrk

lemma o_not_mem_ab (h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a b := fun ho => by
  have h1 : line o a = line a b :=
    line_eq_of_mem ho (pair_subset_line a b (by simp)) h.ne_oa
  have hb_oa : b ∈ line o a := h1 ▸ pair_subset_line a b (by simp)
  exact h.2.2.2.2.2.2.2.2.1
    (line_eq_of_mem (pair_subset_line o a (by simp)) hb_oa h.ne_ob).symm

lemma o_not_mem_bc (h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line b c := fun ho => by
  have h1 : line o b = line b c :=
    line_eq_of_mem ho (pair_subset_line b c (by simp)) h.ne_ob
  have hc_ob : c ∈ line o b := h1 ▸ pair_subset_line b c (by simp)
  exact h.2.2.2.2.2.2.2.2.2.2
    (line_eq_of_mem (pair_subset_line o b (by simp)) hc_ob h.ne_oc).symm

lemma o_not_mem_ac (h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a c := fun ho => by
  have h1 : line o a = line a c :=
    line_eq_of_mem ho (pair_subset_line a c (by simp)) h.ne_oa
  have hc_oa : c ∈ line o a := h1 ▸ pair_subset_line a c (by simp)
  exact h.2.2.2.2.2.2.2.2.2.1
    (line_eq_of_mem (pair_subset_line o a (by simp)) hc_oa h.ne_oc).symm

lemma o_not_mem_a'b' (h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a' b' := fun ho => by
  have h1 : line o a' = line a' b' :=
    line_eq_of_mem ho (pair_subset_line a' b' (by simp)) h.ne_oa'
  have hb'_oa : b' ∈ line o a' := h1 ▸ pair_subset_line a' b' (by simp)
  have hEq : line o b' = line o a' :=
    line_eq_of_mem (pair_subset_line o a' (by simp)) hb'_oa h.ne_ob'
  exact h.2.2.2.2.2.2.2.2.1 (by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hEq])

lemma o_not_mem_b'c' (h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line b' c' := fun ho => by
  have h1 : line o b' = line b' c' :=
    line_eq_of_mem ho (pair_subset_line b' c' (by simp)) h.ne_ob'
  have hc'_ob : c' ∈ line o b' := h1 ▸ pair_subset_line b' c' (by simp)
  have hEq : line o c' = line o b' :=
    line_eq_of_mem (pair_subset_line o b' (by simp)) hc'_ob h.ne_oc'
  exact h.2.2.2.2.2.2.2.2.2.2 (by rw [h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hEq])

lemma o_not_mem_a'c' (h : ArePerspectiveFrom o a b c a' b' c') : o ∉ line a' c' := fun ho => by
  have h1 : line o a' = line a' c' :=
    line_eq_of_mem ho (pair_subset_line a' c' (by simp)) h.ne_oa'
  have hc'_oa : c' ∈ line o a' := h1 ▸ pair_subset_line a' c' (by simp)
  have hEq : line o c' = line o a' :=
    line_eq_of_mem (pair_subset_line o a' (by simp)) hc'_oa h.ne_oc'
  exact h.2.2.2.2.2.2.2.2.2.1 (by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, hEq])

end ArePerspectiveFrom

/-- Helper: in a projective liner, two distinct lines in a plane meet in a singleton. -/
lemma projective_inter_unique_of_subset_plane (hProj : IsProjective X)
    {P L₁ L₂ : Set X} (hP : IsPlane P) (hL₁ : IsLine L₁) (hL₂ : IsLine L₂)
    (h₁P : L₁ ⊆ P) (h₂P : L₂ ⊆ P) (hne : L₁ ≠ L₂) :
    ∃ t : X, L₁ ∩ L₂ = {t} := by
  obtain ⟨t, ht₁, ht₂⟩ := hProj.inter_nonempty_of_subset_plane hP hL₁ hL₂ h₁P h₂P
  refine ⟨t, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨ht₁, ht₂⟩, fun x ⟨hx₁, hx₂⟩ => ?_⟩⟩
  by_contra hxt
  exact hne (hL₁.eq_of_mem_two hL₂ hx₁ ht₁ hx₂ ht₂ hxt)

/-- **Claim 10.3.4.** Under the setup of Theorem 10.3.3, the intersection of the planes
`flatHull {a, b, d}` and `flatHull {a', b', d'}` has rank at most `2`. -/
private lemma claim_10_3_4 (hRank : IsRanked X) {F : Set X} (hF : IsFlat F)
    {a b d a' b' d' : X} (ha : a ∈ F) (hb : b ∈ F) (ha' : a' ∈ F) (hb' : b' ∈ F)
    (hd_not : d ∉ F) (hab : a ≠ b) (ha'b' : a' ≠ b') (hab_ne : line a b ≠ line a' b') :
    rank (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) ≤ 2 := by
  have hP_abd : IsPlane (flatHull ({a, b, d} : Set X)) := by
    have hd_not_ab : d ∉ line a b := fun h => hd_not (hF a ha b hb h)
    have h := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hd_not_ab
    rw [← flatHull_pair a b, flatHull_insert_flatHull] at h
    have hset : ({d, a, b} : Set X) = {a, b, d} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at h
  by_contra hgt2
  push Not at hgt2
  have hI_flat : IsFlat (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) :=
    fun u hu v hv z hz => ⟨isFlat_flatHull _ u hu.1 v hv.1 hz,
      isFlat_flatHull _ u hu.2 v hv.2 hz⟩
  have hI_le3 : rank (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) ≤ 3 :=
    hP_abd.2 ▸ rank_mono Set.inter_subset_left
  have hI_rk3 : rank (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) = 3 := by
    have h1 : ((2 : ℕ) : Cardinal.{u}) <
        rank (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) := by
      simpa only [Nat.cast_ofNat] using hgt2
    have h2 : rank (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) ≤
        ((2 + 1 : ℕ) : Cardinal.{u}) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hI_le3
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using cardinal_eq_succ_of_lt_of_le h1 h2
  have hEq_abd : flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X) =
      flatHull ({a, b, d} : Set X) :=
    hRank _ _ hI_flat hP_abd.1 Set.inter_subset_left (hI_rk3.trans hP_abd.2.symm)
      (by rw [hI_rk3]; exact Cardinal.ofNat_lt_aleph0)
  have ha'b'_in : line a' b' ⊆ flatHull ({a, b, d} : Set X) := by
    have hsub : flatHull ({a, b, d} : Set X) ⊆ flatHull ({a', b', d'} : Set X) :=
      hEq_abd ▸ Set.inter_subset_right
    have hP2_le3 : rank (flatHull ({a', b', d'} : Set X)) ≤ 3 := by
      rw [rank_flatHull]; exact (rank_le_mk _).trans (mk_triple_le_three a' b' d')
    have hP2_rk3 : rank (flatHull ({a', b', d'} : Set X)) = 3 :=
      le_antisymm hP2_le3 (hP_abd.2 ▸ rank_mono hsub)
    have hEq2 : flatHull ({a, b, d} : Set X) = flatHull ({a', b', d'} : Set X) :=
      hRank _ _ hP_abd.1 (isFlat_flatHull _) hsub (hP_abd.2.trans hP2_rk3.symm)
        (by rw [hP_abd.2]; exact Cardinal.ofNat_lt_aleph0)
    rw [hEq2]
    exact isFlat_flatHull _ a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp))
  have hab_in : line a b ⊆ flatHull ({a, b, d} : Set X) :=
    isFlat_flatHull _ a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp))
  have hU_sub : line a b ∪ line a' b' ⊆ F ∩ flatHull ({a, b, d} : Set X) :=
    Set.union_subset
      (fun x hx => ⟨hF a ha b hb hx, hab_in hx⟩)
      (fun x hx => ⟨hF a' ha' b' hb' hx, ha'b'_in hx⟩)
  obtain ⟨p, hp1, hp2⟩ :=
    IsLine.exists_mem_not_mem_of_ne ⟨a', b', ha'b', rfl⟩ ⟨a, b, hab, rfl⟩ hab_ne.symm
  have hU_ge3 : (3 : Cardinal.{u}) ≤ rank (F ∩ flatHull ({a, b, d} : Set X)) := by
    have hpl := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hp2
    calc (3 : Cardinal.{u}) = rank (flatHull (insert p (line a b))) := hpl.2.symm
      _ = rank (insert p (line a b)) := rank_flatHull _
      _ ≤ rank (line a b ∪ line a' b') :=
          rank_mono (Set.insert_subset (Or.inr hp1) Set.subset_union_left)
      _ ≤ rank (F ∩ flatHull ({a, b, d} : Set X)) := rank_mono hU_sub
  have hJ_flat : IsFlat (F ∩ flatHull ({a, b, d} : Set X)) :=
    fun u hu v hv z hz => ⟨hF u hu.1 v hv.1 hz, isFlat_flatHull _ u hu.2 v hv.2 hz⟩
  have hJ_rk3 : rank (F ∩ flatHull ({a, b, d} : Set X)) = 3 :=
    le_antisymm (hP_abd.2 ▸ rank_mono Set.inter_subset_right) hU_ge3
  have hJ_eq : F ∩ flatHull ({a, b, d} : Set X) = flatHull ({a, b, d} : Set X) :=
    hRank _ _ hJ_flat hP_abd.1 Set.inter_subset_right (hJ_rk3.trans hP_abd.2.symm)
      (by rw [hJ_rk3]; exact Cardinal.ofNat_lt_aleph0)
  exact hd_not ((hJ_eq.symm ▸ subset_flatHull _ (by simp : d ∈ ({a, b, d} : Set X))).1)

/-- Helper for Theorem 10.3.3: projection from `o'` sends `line u c ∩ line u' c'` into
`line o' s`. -/
private lemma desargues_proj_line (hRank : IsRanked X) {F : Set X} (hF : IsFlat F)
    {o o' c c' d d' u u' s : X}
    (hoF : o ∈ F) (hcF : c ∈ F) (hc'F : c' ∈ F) (huF : u ∈ F) (hu'F : u' ∈ F)
    (ho'_not : o' ∉ F) (hd_not : d ∉ F)
    (hdo' : d ≠ o') (hd_o'c : d ∈ line o' c) (hd'_o'c' : d' ∈ line o' c')
    (huc : u ≠ c) (hu'c' : u' ≠ c') (huc_ne : line u c ≠ line u' c')
    (hs_ud : s ∈ line u d) (hs_u'd' : s ∈ line u' d')
    (hP_oud : IsPlane (flatHull ({o, u, d} : Set X)))
    (hP_ouc : IsPlane (flatHull ({o, u, c} : Set X))) :
    line u c ∩ line u' c' ⊆ line o' s := by
  have ho'_ne_s : o' ≠ s := fun heq => by
    have ho'_oud : o' ∈ flatHull ({o, u, d} : Set X) :=
      heq ▸ isFlat_flatHull _ u (subset_flatHull _ (by simp)) d (subset_flatHull _ (by simp))
        hs_ud
    have hc_oud : c ∈ flatHull ({o, u, d} : Set X) :=
      isFlat_flatHull _ o' ho'_oud d (subset_flatHull _ (by simp))
        (mem_line_right_of_mem hd_o'c hdo'.symm)
    have hsub : flatHull ({o, u, c} : Set X) ⊆ flatHull ({o, u, d} : Set X) :=
      flatHull_minimal hP_oud.1 (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact subset_flatHull _ (by simp)
        · exact subset_flatHull _ (by simp)
        · exact hc_oud)
    have hEq : flatHull ({o, u, c} : Set X) = flatHull ({o, u, d} : Set X) :=
      hRank _ _ hP_ouc.1 hP_oud.1 hsub (hP_ouc.2.trans hP_oud.2.symm)
        (by rw [hP_ouc.2]; exact Cardinal.ofNat_lt_aleph0)
    have hd_in : d ∈ flatHull ({o, u, c} : Set X) := hEq ▸ subset_flatHull _ (by simp)
    exact hd_not (flatHull_minimal hF (by
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hd_in)
  have hP_uco' : IsPlane (flatHull ({u, c, o'} : Set X)) := by
    have ho'_not_uc : o' ∉ line u c := fun h => ho'_not (hF u huF c hcF h)
    have h := isPlane_flatHull_insert ⟨u, c, huc, rfl⟩ ho'_not_uc
    rw [← flatHull_pair u c, flatHull_insert_flatHull] at h
    have hset : ({o', u, c} : Set X) = {u, c, o'} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at h
  have hP_u'c'o' : IsPlane (flatHull ({u', c', o'} : Set X)) := by
    have ho'_not_u'c' : o' ∉ line u' c' := fun h => ho'_not (hF u' hu'F c' hc'F h)
    have h := isPlane_flatHull_insert ⟨u', c', hu'c', rfl⟩ ho'_not_u'c'
    rw [← flatHull_pair u' c', flatHull_insert_flatHull] at h
    have hset : ({o', u', c'} : Set X) = {u', c', o'} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at h
  let K : Set X := flatHull ({u, c, o'} : Set X) ∩ flatHull ({u', c', o'} : Set X)
  have hK_flat : IsFlat K := fun x hx y hy z hz =>
    ⟨hP_uco'.1 x hx.1 y hy.1 hz, hP_u'c'o'.1 x hx.2 y hy.2 hz⟩
  have hs_K : s ∈ K :=
    ⟨isFlat_flatHull _ u (subset_flatHull _ (by simp))
        d (isFlat_flatHull _ o' (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp))
          hd_o'c) hs_ud,
      isFlat_flatHull _ u' (subset_flatHull _ (by simp))
        d' (isFlat_flatHull _ o' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp))
          hd'_o'c') hs_u'd'⟩
  have hline_K : line o' s ⊆ K :=
    hK_flat o' ⟨subset_flatHull _ (by simp), subset_flatHull _ (by simp)⟩ s hs_K
  have hK_lt3 : rank K < 3 := by
    refine lt_of_le_of_ne (hP_uco'.2 ▸ rank_mono Set.inter_subset_left) fun h => ?_
    have hK_eq1 : K = flatHull ({u, c, o'} : Set X) :=
      hRank K _ hK_flat hP_uco'.1 Set.inter_subset_left (h.trans hP_uco'.2.symm)
        (by rw [h]; exact Cardinal.ofNat_lt_aleph0)
    have hK_eq2 : K = flatHull ({u', c', o'} : Set X) :=
      hRank K _ hK_flat hP_u'c'o'.1 Set.inter_subset_right (h.trans hP_u'c'o'.2.symm)
        (by rw [h]; exact Cardinal.ofNat_lt_aleph0)
    have hU_sub : line u c ∪ line u' c' ⊆ F ∩ K :=
      Set.union_subset
        (fun x hx => ⟨hF u huF c hcF hx,
          hK_eq1.symm ▸ isFlat_flatHull _ u (subset_flatHull _ (by simp))
            c (subset_flatHull _ (by simp)) hx⟩)
        (fun x hx => ⟨hF u' hu'F c' hc'F hx,
          hK_eq2.symm ▸ isFlat_flatHull _ u' (subset_flatHull _ (by simp))
            c' (subset_flatHull _ (by simp)) hx⟩)
    obtain ⟨p, hp1, hp2⟩ :=
      IsLine.exists_mem_not_mem_of_ne ⟨u', c', hu'c', rfl⟩ ⟨u, c, huc, rfl⟩ huc_ne.symm
    have hTK_ge3 : (3 : Cardinal.{u}) ≤ rank (F ∩ K) := by
      have hpl := isPlane_flatHull_insert ⟨u, c, huc, rfl⟩ hp2
      calc (3 : Cardinal.{u}) = rank (flatHull (insert p (line u c))) := hpl.2.symm
        _ = rank (insert p (line u c)) := rank_flatHull _
        _ ≤ rank (line u c ∪ line u' c') :=
            rank_mono (Set.insert_subset (Or.inr hp1) Set.subset_union_left)
        _ ≤ rank (F ∩ K) := rank_mono hU_sub
    have hTK_flat : IsFlat (F ∩ K) := fun x hx y hy z hz =>
      ⟨hF x hx.1 y hy.1 hz, hK_flat x hx.2 y hy.2 hz⟩
    have hTK_rk3 : rank (F ∩ K) = 3 :=
      le_antisymm (h ▸ rank_mono Set.inter_subset_right) hTK_ge3
    have hTK_eq : F ∩ K = K :=
      hRank _ K hTK_flat hK_flat Set.inter_subset_right (hTK_rk3.trans h.symm)
        (by rw [hTK_rk3]; exact Cardinal.ofNat_lt_aleph0)
    exact ho'_not ((hTK_eq.symm ▸ ⟨subset_flatHull _ (by simp),
      subset_flatHull _ (by simp)⟩ : o' ∈ F ∩ K).1)
  have hline_rk : rank (line o' s) = 2 :=
    ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o', s, ho'_ne_s, rfl⟩).2
  have hK_rk2 : rank K = 2 := by
    have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank K := by
      rw [Nat.cast_ofNat, ← hline_rk]; exact rank_mono hline_K
    have h2 : rank K < ((2 + 1 : ℕ) : Cardinal.{u}) := by
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hK_lt3
    simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
  have hEq : line o' s = K :=
    hRank (line o' s) K (isFlat_line o' s) hK_flat hline_K (hline_rk.trans hK_rk2.symm)
      (by rw [hline_rk]; exact Cardinal.ofNat_lt_aleph0)
  intro x ⟨hx1, hx2⟩
  rw [hEq]
  exact ⟨isFlat_flatHull _ u (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hx1,
    isFlat_flatHull _ u' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hx2⟩

/-- **Theorem 10.3.3 (Desargues' Theorem for projective liners).** If `abc` and `a'b'c'` are
two disjoint centrally perspective triangles in a 3-long projective liner `X` of rank `≠ 3`,
then `T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')` has
cardinality `#T = 3` and `rank T = 2`. -/
theorem desargues_projective (h3long : IsLong X 3) (hProj : IsProjective X)
    (hrk_ne3 : rank (Set.univ : Set X) ≠ 3)
    {a b c a' b' c' : X}
    (hdisj : DisjointTriangles a b c a' b' c')
    (hpersp : AreCentrallyPerspective a b c a' b' c') :
    let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
    #T = 3 ∧ rank T = 2 := by
  intro T
  have ⟨hRank, _⟩ := isRanked_and_hasExchange_of_isProjective hProj
  obtain ⟨o, ho⟩ := hpersp
  have hT1 := ho.1
  have hT2 := ho.2.1
  have hOA_eq : line o a = line o a' := ho.2.2.2.2.2.1
  have hOB_eq : line o b = line o b' := ho.2.2.2.2.2.2.1
  have hOC_eq : line o c = line o c' := ho.2.2.2.2.2.2.2.1
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hA_aa' : line o a = line a a' :=
    (line_eq_of_mem (pair_subset_line o a (by simp))
      (hOA_eq ▸ pair_subset_line o a' (by simp)) haa').symm
  have hB_bb' : line o b = line b b' :=
    (line_eq_of_mem (pair_subset_line o b (by simp))
      (hOB_eq ▸ pair_subset_line o b' (by simp)) hbb').symm
  have hC_cc' : line o c = line c c' :=
    (line_eq_of_mem (pair_subset_line o c (by simp))
      (hOC_eq ▸ pair_subset_line o c' (by simp)) hcc').symm
  -- Side intersections are singletons
  have hab_ne_a'b' : line a b ≠ line a' b' := fun h => by
    have ha'_ab : a' ∈ line a b := h ▸ pair_subset_line a' b' (by simp)
    have hEq : line o a = line a b := by
      rw [hA_aa']
      exact line_eq_of_mem (pair_subset_line a b (by simp)) ha'_ab haa'
    exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o a (by simp))
  have hbc_ne_b'c' : line b c ≠ line b' c' := fun h => by
    have hb'_bc : b' ∈ line b c := h ▸ pair_subset_line b' c' (by simp)
    have hEq : line o b = line b c := by
      rw [hB_bb']
      exact line_eq_of_mem (pair_subset_line b c (by simp)) hb'_bc hbb'
    exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o b (by simp))
  have hac_ne_a'c' : line a c ≠ line a' c' := fun h => by
    have ha'_ac : a' ∈ line a c := h ▸ pair_subset_line a' c' (by simp)
    have hEq : line o a = line a c := by
      rw [hA_aa']
      exact line_eq_of_mem (pair_subset_line a c (by simp)) ha'_ac haa'
    exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o a (by simp))
  have hP_oab : IsPlane (flatHull ({o, a, b} : Set X)) := by
    have h := isPlane_flatHull_insert ⟨a, b, hT1.ne_ab, rfl⟩ ho.o_not_mem_ab
    rwa [← flatHull_pair a b, flatHull_insert_flatHull] at h
  have hP_obc : IsPlane (flatHull ({o, b, c} : Set X)) := by
    have h := isPlane_flatHull_insert ⟨b, c, hT1.ne_bc, rfl⟩ ho.o_not_mem_bc
    rwa [← flatHull_pair b c, flatHull_insert_flatHull] at h
  have hP_oac : IsPlane (flatHull ({o, a, c} : Set X)) := by
    have h := isPlane_flatHull_insert ⟨a, c, hT1.ne_ac, rfl⟩ ho.o_not_mem_ac
    rwa [← flatHull_pair a c, flatHull_insert_flatHull] at h
  have ha'_oab : a' ∈ flatHull ({o, a, b} : Set X) :=
    isFlat_flatHull _ o (subset_flatHull _ (by simp)) a (subset_flatHull _ (by simp))
      (hOA_eq ▸ pair_subset_line o a' (by simp))
  have hb'_oab : b' ∈ flatHull ({o, a, b} : Set X) :=
    isFlat_flatHull _ o (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp))
      (hOB_eq ▸ pair_subset_line o b' (by simp))
  have hb'_obc : b' ∈ flatHull ({o, b, c} : Set X) :=
    isFlat_flatHull _ o (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp))
      (hOB_eq ▸ pair_subset_line o b' (by simp))
  have hc'_obc : c' ∈ flatHull ({o, b, c} : Set X) :=
    isFlat_flatHull _ o (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp))
      (hOC_eq ▸ pair_subset_line o c' (by simp))
  have ha'_oac : a' ∈ flatHull ({o, a, c} : Set X) :=
    isFlat_flatHull _ o (subset_flatHull _ (by simp)) a (subset_flatHull _ (by simp))
      (hOA_eq ▸ pair_subset_line o a' (by simp))
  have hc'_oac : c' ∈ flatHull ({o, a, c} : Set X) :=
    isFlat_flatHull _ o (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp))
      (hOC_eq ▸ pair_subset_line o c' (by simp))
  obtain ⟨tc, htc⟩ := projective_inter_unique_of_subset_plane hProj hP_oab
    ⟨a, b, hT1.ne_ab, rfl⟩ ⟨a', b', hT2.ne_ab, rfl⟩
    (isFlat_flatHull _ a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)))
    (isFlat_flatHull _ a' ha'_oab b' hb'_oab) hab_ne_a'b'
  obtain ⟨ta, hta⟩ := projective_inter_unique_of_subset_plane hProj hP_obc
    ⟨b, c, hT1.ne_bc, rfl⟩ ⟨b', c', hT2.ne_bc, rfl⟩
    (isFlat_flatHull _ b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)))
    (isFlat_flatHull _ b' hb'_obc c' hc'_obc) hbc_ne_b'c'
  obtain ⟨tb, htb⟩ := projective_inter_unique_of_subset_plane hProj hP_oac
    ⟨a, c, hT1.ne_ac, rfl⟩ ⟨a', c', hT2.ne_ac, rfl⟩
    (isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)))
    (isFlat_flatHull _ a' ha'_oac c' hc'_oac) hac_ne_a'c'
  have htc_mem : tc ∈ line a b ∧ tc ∈ line a' b' := by
    rw [← Set.mem_inter_iff, htc]; exact Set.mem_singleton tc
  have hta_mem : ta ∈ line b c ∧ ta ∈ line b' c' := by
    rw [← Set.mem_inter_iff, hta]; exact Set.mem_singleton ta
  have htb_mem : tb ∈ line a c ∧ tb ∈ line a' c' := by
    rw [← Set.mem_inter_iff, htb]; exact Set.mem_singleton tb
  -- Pairwise distinctness of ta, tb, tc
  have htab : ta ≠ tb := fun h => by
    have hta_c : ta = c := by
      by_contra hne
      have hEq : line b c = line a c :=
        IsLine.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ ⟨a, c, hT1.ne_ac, rfl⟩
          hta_mem.1 (pair_subset_line b c (by simp))
          (h ▸ htb_mem.1) (pair_subset_line a c (by simp)) hne
      exact hT1.not_mem_line_ac (hEq ▸ pair_subset_line b c (by simp))
    have hc_a'c' : c ∈ line a' c' := hta_c ▸ h ▸ htb_mem.2
    have hEq : line o c = line a' c' := by
      rw [hC_cc']
      exact line_eq_of_mem hc_a'c' (pair_subset_line a' c' (by simp)) hcc'
    exact ho.o_not_mem_a'c' (hEq ▸ pair_subset_line o c (by simp))
  have htac : ta ≠ tc := fun h => by
    have hta_b : ta = b := by
      by_contra hne
      have hEq : line b c = line a b :=
        IsLine.eq_of_mem_two ⟨b, c, hT1.ne_bc, rfl⟩ ⟨a, b, hT1.ne_ab, rfl⟩
          hta_mem.1 (pair_subset_line b c (by simp))
          (h ▸ htc_mem.1) (pair_subset_line a b (by simp)) hne
      exact hT1.not_mem_line_ab (hEq ▸ pair_subset_line b c (by simp))
    have hb_a'b' : b ∈ line a' b' := hta_b ▸ h ▸ htc_mem.2
    have hEq : line o b = line a' b' := by
      rw [hB_bb']
      exact line_eq_of_mem hb_a'b' (pair_subset_line a' b' (by simp)) hbb'
    exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o b (by simp))
  have htbc : tb ≠ tc := fun h => by
    have htb_a : tb = a := by
      by_contra hne
      have hEq : line a c = line a b :=
        IsLine.eq_of_mem_two ⟨a, c, hT1.ne_ac, rfl⟩ ⟨a, b, hT1.ne_ab, rfl⟩
          htb_mem.1 (pair_subset_line a c (by simp))
          (h ▸ htc_mem.1) (pair_subset_line a b (by simp)) hne
      exact hT1.not_mem_line_ab (hEq ▸ pair_subset_line a c (by simp))
    have ha_a'b' : a ∈ line a' b' := htb_a ▸ h ▸ htc_mem.2
    have hEq : line o a = line a' b' := by
      rw [hA_aa']
      exact line_eq_of_mem ha_a'b' (pair_subset_line a' b' (by simp)) haa'
    exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o a (by simp))
  have hT_eq : T = {tc, ta, tb} := by
    change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = _
    rw [htc, hta, htb]
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  have hT_card : #T = 3 := hT_eq ▸ mk_triple_eq_three htac.symm htbc.symm htab
  refine ⟨hT_card, ?_⟩
  have hT_ge2 : (2 : Cardinal.{u}) ≤ rank T := by
    have hsub : ({tc, ta} : Set X) ⊆ T := by
      rw [hT_eq]; intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
    have hrk : rank ({tc, ta} : Set X) = 2 := by
      rw [← rank_flatHull, flatHull_pair]
      exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨tc, ta, htac.symm, rfl⟩).2
    exact hrk ▸ rank_mono hsub
  have hT_le2 : rank T ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hT_sub1 : T ⊆ flatHull ({a, b, c} : Set X) := by
      intro x hx
      rcases hx with (⟨hx1, _⟩ | ⟨hx1, _⟩) | ⟨hx1, _⟩
      · exact isFlat_flatHull _ a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp)) hx1
      · exact isFlat_flatHull _ b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hx1
      · exact isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hx1
    have hT_sub2 : T ⊆ flatHull ({a', b', c'} : Set X) := by
      intro x hx
      rcases hx with (⟨_, hx2⟩ | ⟨_, hx2⟩) | ⟨_, hx2⟩
      · exact isFlat_flatHull _ a' (subset_flatHull _ (by simp)) b'
          (subset_flatHull _ (by simp)) hx2
      · exact isFlat_flatHull _ b' (subset_flatHull _ (by simp)) c'
          (subset_flatHull _ (by simp)) hx2
      · exact isFlat_flatHull _ a' (subset_flatHull _ (by simp)) c'
          (subset_flatHull _ (by simp)) hx2
    have hT_le3 : rank T ≤ 3 := by
      calc rank T ≤ rank (flatHull ({a, b, c} : Set X)) := rank_mono hT_sub1
        _ = rank ({a, b, c} : Set X) := rank_flatHull _
        _ = 3 := hT1
    have hT_rk3 : rank T = 3 := by
      have h1 : ((2 : ℕ) : Cardinal.{u}) < rank T := by simpa only [Nat.cast_ofNat] using hgt
      have h2 : rank T ≤ ((2 + 1 : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hT_le3
      simpa only [Nat.reduceAdd, Nat.cast_ofNat] using cardinal_eq_succ_of_lt_of_le h1 h2
    have hFT_eq1 : flatHull T = flatHull ({a, b, c} : Set X) :=
      hRank (flatHull T) (flatHull ({a, b, c} : Set X)) (isFlat_flatHull _) (isFlat_flatHull _)
        (flatHull_minimal (isFlat_flatHull _) hT_sub1)
        (by rw [rank_flatHull, rank_flatHull, hT_rk3, hT1])
        (by rw [rank_flatHull, hT_rk3]; exact Cardinal.ofNat_lt_aleph0)
    have hFT_eq2 : flatHull T = flatHull ({a', b', c'} : Set X) :=
      hRank (flatHull T) (flatHull ({a', b', c'} : Set X)) (isFlat_flatHull _) (isFlat_flatHull _)
        (flatHull_minimal (isFlat_flatHull _) hT_sub2)
        (by rw [rank_flatHull, rank_flatHull, hT_rk3, hT2])
        (by rw [rank_flatHull, hT_rk3]; exact Cardinal.ofNat_lt_aleph0)
    have ha_FT : a ∈ flatHull T := hFT_eq1 ▸ subset_flatHull _ (by simp)
    have hb_FT : b ∈ flatHull T := hFT_eq1 ▸ subset_flatHull _ (by simp)
    have hc_FT : c ∈ flatHull T := hFT_eq1 ▸ subset_flatHull _ (by simp)
    have ha'_FT : a' ∈ flatHull T := hFT_eq2 ▸ subset_flatHull _ (by simp)
    have hb'_FT : b' ∈ flatHull T := hFT_eq2 ▸ subset_flatHull _ (by simp)
    have hc'_FT : c' ∈ flatHull T := hFT_eq2 ▸ subset_flatHull _ (by simp)
    have ho_FT : o ∈ flatHull T :=
      isFlat_flatHull _ a ha_FT a' ha'_FT (hA_aa' ▸ pair_subset_line o a (by simp))
    -- Pick o' ∉ flatHull T
    have ho'_ex : ∃ o' : X, o' ∉ flatHull T := by
      by_contra hall
      push Not at hall
      have hEq : flatHull T = Set.univ := Set.eq_univ_iff_forall.mpr hall
      exact hrk_ne3 (by rw [← hEq, rank_flatHull, hT_rk3])
    obtain ⟨o', ho'_not⟩ := ho'_ex
    have ho'c : o' ≠ c := fun h => ho'_not (h ▸ hc_FT)
    obtain ⟨d, hd_o'c, hdo', hdc⟩ := h3long.exists_third_point ho'c
    have ho'_dc : o' ∈ line d c := line_comm c d ▸ mem_line_left_of_mem hd_o'c hdc.symm
    have hd_not : d ∉ flatHull T := fun hd_in =>
      ho'_not (isFlat_flatHull _ d hd_in c hc_FT ho'_dc)
    have hdo : d ≠ o := fun h => hd_not (h ▸ ho_FT)
    -- Construct d' ∈ line o d ∩ line o' c'
    have hP_oco' : IsPlane (flatHull ({o, c, o'} : Set X)) := by
      have ho'_not_oc : o' ∉ line o c := fun h =>
        ho'_not (isFlat_flatHull _ o ho_FT c hc_FT h)
      have h := isPlane_flatHull_insert ⟨o, c, ho.ne_oc, rfl⟩ ho'_not_oc
      rw [← flatHull_pair o c, flatHull_insert_flatHull] at h
      have hset : ({o', o, c} : Set X) = {o, c, o'} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at h
    have hd_oco' : d ∈ flatHull ({o, c, o'} : Set X) :=
      isFlat_flatHull _ o' (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hd_o'c
    have hc'_oco' : c' ∈ flatHull ({o, c, o'} : Set X) :=
      isFlat_flatHull _ o (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp))
        (hOC_eq ▸ pair_subset_line o c' (by simp))
    have ho'c' : o' ≠ c' := fun h => ho'_not (h ▸ hc'_FT)
    obtain ⟨d', hd'_od, hd'_o'c'⟩ := hProj.inter_nonempty_of_subset_plane hP_oco'
      ⟨o, d, hdo.symm, rfl⟩ ⟨o', c', ho'c', rfl⟩
      (isFlat_flatHull _ o (subset_flatHull _ (by simp)) d hd_oco')
      (isFlat_flatHull _ o' (subset_flatHull _ (by simp)) c' hc'_oco')
    -- Claim 10.3.4
    have hClaim : rank (flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X)) ≤ 2 :=
      claim_10_3_4 hRank (isFlat_flatHull T) ha_FT hb_FT ha'_FT hb'_FT hd_not
        hT1.ne_ab hT2.ne_ab hab_ne_a'b'
    let T' : Set X :=
      (line a b ∩ line a' b') ∪ (line a d ∩ line a' d') ∪ (line b d ∩ line b' d')
    have hT'_sub : T' ⊆ flatHull ({a, b, d} : Set X) ∩ flatHull ({a', b', d'} : Set X) := by
      intro x hx
      rcases hx with (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩) | ⟨hx1, hx2⟩
      · exact ⟨isFlat_flatHull _ a (subset_flatHull _ (by simp)) b
          (subset_flatHull _ (by simp)) hx1,
          isFlat_flatHull _ a' (subset_flatHull _ (by simp)) b' (subset_flatHull _ (by simp)) hx2⟩
      · exact ⟨isFlat_flatHull _ a (subset_flatHull _ (by simp)) d
          (subset_flatHull _ (by simp)) hx1,
          isFlat_flatHull _ a' (subset_flatHull _ (by simp)) d' (subset_flatHull _ (by simp)) hx2⟩
      · exact ⟨isFlat_flatHull _ b (subset_flatHull _ (by simp)) d
          (subset_flatHull _ (by simp)) hx1,
          isFlat_flatHull _ b' (subset_flatHull _ (by simp)) d' (subset_flatHull _ (by simp)) hx2⟩
    have hT'_le2 : rank T' ≤ 2 := (rank_mono hT'_sub).trans hClaim
    -- Construct sa ∈ line a d ∩ line a' d' and sb ∈ line b d ∩ line b' d'
    have had : a ≠ d := fun h => hd_not (h ▸ ha_FT)
    have hbd : b ≠ d := fun h => hd_not (h ▸ hb_FT)
    have ha'd' : a' ≠ d' := fun h => by
      have ha'_o'c' : a' ∈ line o' c' := h ▸ hd'_o'c'
      have ho'_a'c' : o' ∈ line a' c' :=
        line_comm c' a' ▸ mem_line_left_of_mem ha'_o'c' hT2.ne_ac.symm
      exact ho'_not (isFlat_flatHull _ a' ha'_FT c' hc'_FT ho'_a'c')
    have hb'd' : b' ≠ d' := fun h => by
      have hb'_o'c' : b' ∈ line o' c' := h ▸ hd'_o'c'
      have ho'_b'c' : o' ∈ line b' c' :=
        line_comm c' b' ▸ mem_line_left_of_mem hb'_o'c' hT2.ne_bc.symm
      exact ho'_not (isFlat_flatHull _ b' hb'_FT c' hc'_FT ho'_b'c')
    have hP_oad : IsPlane (flatHull ({o, a, d} : Set X)) := by
      have hd_not_oa : d ∉ line o a := fun h => hd_not (isFlat_flatHull _ o ho_FT a ha_FT h)
      have h := isPlane_flatHull_insert ⟨o, a, ho.ne_oa, rfl⟩ hd_not_oa
      rw [← flatHull_pair o a, flatHull_insert_flatHull] at h
      have hset : ({d, o, a} : Set X) = {o, a, d} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at h
    have hP_obd : IsPlane (flatHull ({o, b, d} : Set X)) := by
      have hd_not_ob : d ∉ line o b := fun h => hd_not (isFlat_flatHull _ o ho_FT b hb_FT h)
      have h := isPlane_flatHull_insert ⟨o, b, ho.ne_ob, rfl⟩ hd_not_ob
      rw [← flatHull_pair o b, flatHull_insert_flatHull] at h
      have hset : ({d, o, b} : Set X) = {o, b, d} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rwa [hset] at h
    obtain ⟨sa, hsa_ad, hsa_a'd'⟩ := hProj.inter_nonempty_of_subset_plane hP_oad
      ⟨a, d, had, rfl⟩ ⟨a', d', ha'd', rfl⟩
      (isFlat_flatHull _ a (subset_flatHull _ (by simp)) d (subset_flatHull _ (by simp)))
      (isFlat_flatHull _ a' (isFlat_flatHull _ o (subset_flatHull _ (by simp))
          a (subset_flatHull _ (by simp)) (hOA_eq ▸ pair_subset_line o a' (by simp)))
        d' (isFlat_flatHull _ o (subset_flatHull _ (by simp))
          d (subset_flatHull _ (by simp)) hd'_od))
    obtain ⟨sb, hsb_bd, hsb_b'd'⟩ := hProj.inter_nonempty_of_subset_plane hP_obd
      ⟨b, d, hbd, rfl⟩ ⟨b', d', hb'd', rfl⟩
      (isFlat_flatHull _ b (subset_flatHull _ (by simp)) d (subset_flatHull _ (by simp)))
      (isFlat_flatHull _ b' (isFlat_flatHull _ o (subset_flatHull _ (by simp))
          b (subset_flatHull _ (by simp)) (hOB_eq ▸ pair_subset_line o b' (by simp)))
        d' (isFlat_flatHull _ o (subset_flatHull _ (by simp))
          d (subset_flatHull _ (by simp)) hd'_od))
    have htb_in : tb ∈ line o' sa :=
      desargues_proj_line hRank (isFlat_flatHull T) ho_FT hc_FT hc'_FT ha_FT ha'_FT
        ho'_not hd_not hdo' hd_o'c hd'_o'c' hT1.ne_ac hT2.ne_ac hac_ne_a'c'
        hsa_ad hsa_a'd' hP_oad hP_oac htb_mem
    have hta_in : ta ∈ line o' sb :=
      desargues_proj_line hRank (isFlat_flatHull T) ho_FT hc_FT hc'_FT hb_FT hb'_FT
        ho'_not hd_not hdo' hd_o'c hd'_o'c' hT1.ne_bc hT2.ne_bc hbc_ne_b'c'
        hsb_bd hsb_b'd' hP_obd hP_obc hta_mem
    have hT_sub_ins : T ⊆ flatHull (insert o' T') := by
      rw [hT_eq]
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact subset_flatHull _ (Set.mem_insert_of_mem _ (Or.inl (Or.inl htc_mem)))
      · exact isFlat_flatHull _ o' (subset_flatHull _ (Set.mem_insert _ _))
          sb (subset_flatHull _ (Set.mem_insert_of_mem _ (Or.inr ⟨hsb_bd, hsb_b'd'⟩))) hta_in
      · exact isFlat_flatHull _ o' (subset_flatHull _ (Set.mem_insert _ _))
          sa (subset_flatHull _ (Set.mem_insert_of_mem _ (Or.inl (Or.inr ⟨hsa_ad, hsa_a'd'⟩))))
          htb_in
    have hins_le3 : rank (flatHull (insert o' T')) ≤ 3 := by
      rw [rank_flatHull, ← Set.union_singleton]
      calc rank (T' ∪ {o'}) ≤ rank T' + relRank T' (T' ∪ {o'}) := rank_le_add_relRank T' _
        _ ≤ 2 + 1 := by
            have hrel : relRank T' (T' ∪ {o'}) ≤ 1 :=
              (relRank_le_mk_of_subset (C := {o'}) (subset_flatHull _)).trans_eq
                (Cardinal.mk_singleton o')
            exact add_le_add hT'_le2 hrel
        _ = 3 := by norm_num
    have hins_rk3 : rank (flatHull (insert o' T')) = 3 :=
      le_antisymm hins_le3 (hT_rk3 ▸ rank_mono hT_sub_ins)
    have hFT_eq_ins : flatHull T = flatHull (insert o' T') :=
      hRank (flatHull T) (flatHull (insert o' T')) (isFlat_flatHull _) (isFlat_flatHull _)
        (flatHull_minimal (isFlat_flatHull _) hT_sub_ins)
        (by rw [rank_flatHull, hT_rk3, hins_rk3])
        (by rw [rank_flatHull, hT_rk3]; exact Cardinal.ofNat_lt_aleph0)
    exact ho'_not (hFT_eq_ins ▸ subset_flatHull _ (Set.mem_insert _ _))
  exact le_antisymm hT_le2 hT_ge2

end Liner
