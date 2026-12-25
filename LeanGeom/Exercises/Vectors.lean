import LeanGeom.Liner.Vectors.Vections

/-!
# Exercises 14.7.1 & 14.7.2 (*Liner Geometry*, Chapter 14, §14.7)

- Exercise 14.7.1 (`funVectorLiner`): The relation
  `L x y z := VecSubparallel (vecAdd (relInv x.1) y.1) (vecAdd (relInv x.1) z.1)`
  defines a `Liner` structure on `funVectorSet X` in any affine space `X`.
- Exercise 14.7.2 (`funVectorOrbitEquiv`, `three_le_rank_funVectorSet_iff`):
  For every `o : X`, `v ↦ v(o)` is a `LinerEquiv` from `funVectorSet X` onto the subliner
  `funVecOrbit X o`, and `3 ≤ rank (Set.univ : Set (funVectorSet X)) ↔ 3 ≤ rank (funVecOrbit X o)`.
-/

namespace Liner

universe u

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- Helper: `VecSubparallel (y - x) (z - x)` is equivalent to collinearity of `x(o), y(o), z(o)`. -/
lemma vecSubparallel_sub_iff_L (hAffSp : IsAffineSpace X) (o : X)
    (x y z : funVectorSet X) :
    VecSubparallel (vecAdd (relInv x.1) y.1) (vecAdd (relInv x.1) z.1) ↔
      L (funVecApply x.2 o) (funVecApply y.2 o) (funVecApply z.2 o) := by
  set xo := funVecApply x.2 o
  set yo := funVecApply y.2 o
  set zo := funVecApply z.2 o
  have hx_eq : vec o xo = x.1 := vec_funVecApply hAffSp x.2 o
  have hy_eq : vec o yo = y.1 := vec_funVecApply hAffSp y.2 o
  have hz_eq : vec o zo = z.1 := vec_funVecApply hAffSp z.2 o
  have hinv_x : relInv x.1 = vec xo o := by rw [← hx_eq, relInv_vec]
  have hxy_eq : vecAdd (relInv x.1) y.1 = vec xo yo := by
    rw [hinv_x, ← hy_eq]
    exact vecAdd_vec hAffSp (hinv_x ▸ x.2.relInv hAffSp) (hy_eq.symm ▸ y.2)
  have hxz_eq : vecAdd (relInv x.1) z.1 = vec xo zo := by
    rw [hinv_x, ← hz_eq]
    exact vecAdd_vec hAffSp (hinv_x ▸ x.2.relInv hAffSp) (hz_eq.symm ▸ z.2)
  rw [hxy_eq, hxz_eq]
  constructor
  · intro hsub
    have hline_sub : IsSubparallel (line xo yo) (line xo zo) :=
      hsub (xo, yo) (mem_vec_self hAffSp xo yo) (xo, zo) (mem_vec_self hAffSp xo zo)
    have hss : line xo yo ⊆ line xo zo :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line xo zo)
        ⟨xo, refl_left xo yo, refl_left xo zo⟩).mp hline_sub
    exact hss (refl_right xo yo)
  · intro hL
    have hss : line xo yo ⊆ line xo zo :=
      isFlat_line xo zo xo (refl_left xo zo) yo hL
    exact (vecSubparallel_iff_exists hAffSp ⟨xo, yo, rfl⟩ ⟨xo, zo, rfl⟩).mpr
      ⟨(xo, yo), mem_vec_self hAffSp xo yo, (xo, zo), mem_vec_self hAffSp xo zo,
        isSubparallel_of_subset hss⟩

/-- Exercise 14.7.1: The natural `Liner` structure on the set `funVectorSet X` of functional
vectors in an affine space `X`. -/
@[instance_reducible]
def funVectorLiner (hAffSp : IsAffineSpace X) : Liner (funVectorSet X) where
  L x y z := VecSubparallel (vecAdd (relInv x.1) y.1) (vecAdd (relInv x.1) z.1)
  identity := by
    intro x y h
    obtain ⟨o⟩ := hAffSp.nonempty
    have hL : L (funVecApply x.2 o) (funVecApply y.2 o) (funVecApply x.2 o) :=
      (vecSubparallel_sub_iff_L hAffSp o x y x).mp h
    have heq : funVecApply x.2 o = funVecApply y.2 o := Liner.identity hL
    apply Subtype.ext
    exact funVector_eval_injective hAffSp o x.2 y.2
      (funVecApply_mem x.2 o) (heq ▸ funVecApply_mem y.2 o)
  refl := by
    intro x y
    obtain ⟨o⟩ := hAffSp.nonempty
    rw [vecSubparallel_sub_iff_L hAffSp o, vecSubparallel_sub_iff_L hAffSp o]
    exact Liner.refl (funVecApply x.2 o) (funVecApply y.2 o)
  exchange := by
    intro a b x y h1 h2 hne
    obtain ⟨o⟩ := hAffSp.nonempty
    rw [vecSubparallel_sub_iff_L hAffSp o] at h1 h2
    rw [vecSubparallel_sub_iff_L hAffSp o, vecSubparallel_sub_iff_L hAffSp o]
    have hne_o : funVecApply x.2 o ≠ funVecApply y.2 o := by
      intro heq
      apply hne
      apply Subtype.ext
      exact funVector_eval_injective hAffSp o x.2 y.2
        (funVecApply_mem x.2 o) (heq ▸ funVecApply_mem y.2 o)
    exact Liner.exchange h1 h2 hne_o

/-- Exercise 14.7.2 (1): For any point `o : X` in an affine space `X`, the evaluation map
`v ↦ v(o)` is a liner isomorphism from `funVectorSet X` onto the subliner `funVecOrbit X o`. -/
noncomputable def funVectorOrbitEquiv (hAffSp : IsAffineSpace X) (o : X) :
    letI : Liner (funVectorSet X) := funVectorLiner hAffSp
    LinerEquiv (funVectorSet X) (funVecOrbit X o) :=
  letI : Liner (funVectorSet X) := funVectorLiner hAffSp
  let f : funVectorSet X → funVecOrbit X o :=
    fun v => ⟨funVecApply v.2 o, v.1, v.2, funVecApply_mem v.2 o⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro u v huv
      have heq : funVecApply u.2 o = funVecApply v.2 o := congr_arg Subtype.val huv
      apply Subtype.ext
      exact funVector_eval_injective hAffSp o u.2 v.2
        (funVecApply_mem u.2 o) (heq ▸ funVecApply_mem v.2 o)
    · rintro ⟨y, v, hv, hoy⟩
      refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
      exact ((mem_funVector_iff hv).mp hoy).symm
  { Equiv.ofBijective f hbij with
    map_L_iff := fun {x y z} => (vecSubparallel_sub_iff_L hAffSp o x y z).symm }

/-- Helper: for any subliner `Y : Set X`, `rank (Set.univ : Set Y) ≤ 2 ↔ rank Y ≤ 2`. -/
private lemma rank_univ_subliner_le_two_iff (Y : Set X) :
    rank (Set.univ : Set Y) ≤ 2 ↔ rank Y ≤ 2 := by
  by_cases hsub : Y.Subsingleton
  · have h1 : rank (Set.univ : Set Y) ≤ 2 := by
      have hcard : #(Set.univ : Set Y) ≤ 1 := by
        rw [Cardinal.mk_le_one_iff_set_subsingleton]
        intro a _ b _
        exact Subtype.ext (hsub a.2 b.2)
      exact (rank_le_mk _).trans (hcard.trans (by norm_num))
    have h2 : rank Y ≤ 2 := by
      have hcard : #Y ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
      exact (rank_le_mk Y).trans (hcard.trans (by norm_num))
    exact ⟨fun _ => h2, fun _ => h1⟩
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    constructor
    · intro hle
      obtain ⟨B, hBcov, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set Y)
      have hB2 : #B ≤ 2 := hBmk.symm ▸ hle
      have h2leB : (2 : Cardinal.{u}) ≤ #B := by
        by_contra hlt
        push Not at hlt
        have hB1 : #B ≤ 1 := cardinal_le_nat_of_lt_succ (by norm_num at hlt ⊢; exact hlt)
        rw [Cardinal.mk_le_one_iff_set_subsingleton] at hB1
        have hfh_sub : (flatHull B : Set Y).Subsingleton := by
          rcases B.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
          · rw [flatHull_empty]; exact Set.subsingleton_empty
          · have hBp : B = {p} := hB1.eq_singleton_of_mem hp
            rw [hBp, flatHull_singleton]; exact Set.subsingleton_singleton
        have h_eq : (⟨a, ha⟩ : Y) = ⟨b, hb⟩ := hfh_sub (hBcov trivial) (hBcov trivial)
        exact hab (congr_arg Subtype.val h_eq)
      obtain ⟨p, q, _, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three h2leB
        (lt_of_le_of_lt hB2 (by norm_num))
      rw [flatHull_pair] at hBcov
      have hYsub : Y ⊆ flatHull ({p.1, q.1} : Set X) := by
        intro y hy
        rw [flatHull_pair]
        exact hBcov (show (⟨y, hy⟩ : Y) ∈ Set.univ from trivial)
      exact (rank_le_mk_of_subset_flatHull hYsub).trans (mk_pair_le_two p.1 q.1)
    · intro hle
      obtain ⟨B, hBcov, hBmk⟩ := exists_set_mk_eq_rank Y
      have hB2 : #B ≤ 2 := hBmk.symm ▸ hle
      have h2leB : (2 : Cardinal.{u}) ≤ #B := by
        by_contra hlt
        push Not at hlt
        have hB1 : #B ≤ 1 := cardinal_le_nat_of_lt_succ (by norm_num at hlt ⊢; exact hlt)
        rw [Cardinal.mk_le_one_iff_set_subsingleton] at hB1
        have hfh_sub : (flatHull B : Set X).Subsingleton := by
          rcases B.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
          · rw [flatHull_empty]; exact Set.subsingleton_empty
          · have hBp : B = {p} := hB1.eq_singleton_of_mem hp
            rw [hBp, flatHull_singleton]; exact Set.subsingleton_singleton
        exact hab (hfh_sub (hBcov ha) (hBcov hb))
      obtain ⟨p, q, _, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three h2leB
        (lt_of_le_of_lt hB2 (by norm_num))
      rw [flatHull_pair] at hBcov
      have hline_eq : line a b = line p q := line_eq_of_mem (hBcov ha) (hBcov hb) hab
      have hUsub : (Set.univ : Set Y) ⊆ flatHull ({⟨a, ha⟩, ⟨b, hb⟩} : Set Y) := by
        intro y _
        rw [flatHull_pair]
        change y.1 ∈ line a b
        rw [hline_eq]
        exact hBcov y.2
      exact (rank_le_mk_of_subset_flatHull hUsub).trans (mk_pair_le_two _ _)

/-- Exercise 14.7.2 (2): `3 ≤ rank (Set.univ : Set (funVectorSet X)) ↔ 3 ≤ rank (funVecOrbit X o)`
for every point `o : X` in an affine space `X`. -/
theorem three_le_rank_funVectorSet_iff (hAffSp : IsAffineSpace X) (o : X) :
    letI : Liner (funVectorSet X) := funVectorLiner hAffSp
    (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (funVectorSet X)) ↔
      (3 : Cardinal.{u}) ≤ rank (funVecOrbit X o) := by
  let : Liner (funVectorSet X) := funVectorLiner hAffSp
  let e := funVectorOrbitEquiv hAffSp o
  have hrk_eq : rank (Set.univ : Set (funVectorSet X)) =
      rank (Set.univ : Set (funVecOrbit X o)) := by
    have h1 := e.rank_image (Set.univ : Set (funVectorSet X))
    rw [Set.image_univ, e.surjective.range_eq] at h1
    exact h1.symm
  rw [hrk_eq]
  have hiff : ∀ c : Cardinal.{u}, (3 : Cardinal.{u}) ≤ c ↔ ¬ c ≤ 2 := fun c =>
    ⟨fun h3 h2 => by have := h3.trans h2; norm_num at this,
     fun hnot => by
       have hlt : (2 : Cardinal.{u}) < c := lt_of_not_ge hnot
       have h := cardinal_add_one_le_of_lt (by norm_num : (2 : Cardinal.{u}) < Cardinal.aleph0) hlt
       norm_num at h; exact h⟩
  rw [hiff, hiff, rank_univ_subliner_le_two_iff]

end Liner
