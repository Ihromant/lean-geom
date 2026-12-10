import LeanGeom.Liner.Parallelity.Parallel
import LeanGeom.Liner.Playfair.FourLongAffine
import LeanGeom.Liner.Playfair.Hall

/-!
# Triangles and Parallelograms in Liners (§6.7)

Formalization of Chapter 6, Section 6.7 (Triangles and parallelograms in liners):
- Definition 6.7.1 (`IsTriangle`)
- Exercise 6.7.2 (`IsTriangle.mk_eq_three`)
- Definition 6.7.3 (`IsParallelogram`)
- Proposition 6.7.4 (`isParallelogram_iff_of_isKRanked_three`)
- Exercise 6.7.5 (`IsParallelogram` symmetries)
- Exercise 6.7.6 (`IsParallelogram.isTriangle_abc`, etc.)
- Proposition 6.7.7 (`exists_parallelogram_of_isKParallel_finite`)
- Claims 6.7.9–6.7.10 & Theorem 6.7.8 (`isPlayfair_iff_unique_parallelogram`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 6.7.1.** A triple of points `a, b, c` in a liner is a *triangle* if
`rank {a, b, c} = 3`. -/
def IsTriangle (a b c : X) : Prop :=
  rank ({a, b, c} : Set X) = 3

/-- **Exercise 6.7.2.** Every triangle `a b c` has `#{a, b, c} = rank {a, b, c} = 3`. -/
theorem IsTriangle.mk_eq_three {a b c : X} (h : IsTriangle a b c) :
    #({a, b, c} : Set X) = 3 :=
  le_antisymm (mk_triple_le_three a b c) (h ▸ rank_le_mk _)

theorem IsTriangle.ne_ab {a b c : X} (h : IsTriangle a b c) : a ≠ b := by
  rintro rfl
  have hle : rank ({a, a, c} : Set X) ≤ 2 := by
    have : ({a, a, c} : Set X) = {a, c} := by ext x; simp
    rw [this]
    exact (rank_le_mk _).trans (mk_pair_le_two a c)
  have : (3 : Cardinal.{u}) ≤ 2 := h ▸ hle
  norm_num at this

theorem IsTriangle.ne_bc {a b c : X} (h : IsTriangle a b c) : b ≠ c := by
  rintro rfl
  have hle : rank ({a, b, b} : Set X) ≤ 2 := by
    have : ({a, b, b} : Set X) = {a, b} := by ext x; simp
    rw [this]
    exact (rank_le_mk _).trans (mk_pair_le_two a b)
  have : (3 : Cardinal.{u}) ≤ 2 := h ▸ hle
  norm_num at this

theorem IsTriangle.ne_ac {a b c : X} (h : IsTriangle a b c) : a ≠ c := by
  rintro rfl
  have hle : rank ({a, b, a} : Set X) ≤ 2 := by
    have : ({a, b, a} : Set X) = {a, b} := by ext x; simp [or_comm]
    rw [this]
    exact (rank_le_mk _).trans (mk_pair_le_two a b)
  have : (3 : Cardinal.{u}) ≤ 2 := h ▸ hle
  norm_num at this

theorem IsTriangle.not_mem_line_ab {a b c : X} (h : IsTriangle a b c) : c ∉ line a b := by
  intro hc
  have hsub : ({a, b, c} : Set X) ⊆ line a b := by
    rintro x (rfl | rfl | rfl)
    · exact (pair_subset_line x b) (Set.mem_insert x {b})
    · exact (pair_subset_line a x) (Set.mem_insert_of_mem a (Set.mem_singleton x))
    · exact hc
  have hle : rank ({a, b, c} : Set X) ≤ 2 := by
    calc rank ({a, b, c} : Set X) ≤ rank (line a b) := rank_mono hsub
      _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, h.ne_ab, rfl⟩).2
  have : (3 : Cardinal.{u}) ≤ 2 := h ▸ hle
  norm_num at this

theorem IsTriangle.not_mem_line_bc {a b c : X} (h : IsTriangle a b c) : a ∉ line b c := by
  have h' : IsTriangle b c a := by
    unfold IsTriangle at h ⊢
    have : ({b, c, a} : Set X) = {a, b, c} := by ext x; simp [or_comm, or_left_comm]
    rwa [this]
  exact h'.not_mem_line_ab

theorem IsTriangle.not_mem_line_ac {a b c : X} (h : IsTriangle a b c) : b ∉ line a c := by
  have h' : IsTriangle a c b := by
    unfold IsTriangle at h ⊢
    have : ({a, c, b} : Set X) = {a, b, c} := by ext x; simp [or_comm]
    rwa [this]
  exact h'.not_mem_line_ab

/-- **Definition 6.7.3.** A quadruple of points `a, b, c, d` in a liner is a *parallelogram*
if `line a b ∥ line c d ≠ line a b` and `line b c ∥ line a d ≠ line b c`. -/
def IsParallelogram (a b c d : X) : Prop :=
  IsParallel (line a b) (line c d) ∧ line a b ≠ line c d ∧
  IsParallel (line b c) (line a d) ∧ line b c ≠ line a d

theorem IsParallelogram.inter_ab_cd {a b c d : X} (h : IsParallelogram a b c d) :
    line a b ∩ line c d = ∅ := by
  by_contra hne
  exact h.2.1 ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line c d)
    (Set.nonempty_iff_ne_empty.mpr hne)).mp h.1)

theorem IsParallelogram.inter_bc_ad {a b c d : X} (h : IsParallelogram a b c d) :
    line b c ∩ line a d = ∅ := by
  by_contra hne
  exact h.2.2.2 ((isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line a d)
    (Set.nonempty_iff_ne_empty.mpr hne)).mp h.2.2.1)

theorem IsParallelogram.rank_le_three {a b c d : X} (h : IsParallelogram a b c d) :
    rank ({a, b, c, d} : Set X) ≤ 3 := by
  have hsub : ({a, b, c, d} : Set X) ⊆ flatHull {a, b, c} := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact subset_flatHull _ (by simp)
    · exact subset_flatHull _ (by simp)
    · exact subset_flatHull _ (by simp)
    · have hd : x ∈ flatHull (insert c (line a b)) :=
        h.1.2 c ((pair_subset_line c x) (Set.mem_insert c {x}))
          ((pair_subset_line c x) (Set.mem_insert_of_mem c (Set.mem_singleton x)))
      have hinc : insert c (line a b) ⊆ flatHull {a, b, c} := by
        rintro y (rfl | hy)
        · exact subset_flatHull _ (by simp)
        · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
            (flatHull_pair a b ▸ hy)
      exact flatHull_minimal (isFlat_flatHull _) hinc hd
  exact (rank_mono hsub).trans ((rank_flatHull _).le.trans
    ((rank_le_mk _).trans (mk_triple_le_three a b c)))

/-- **Proposition 6.7.4.** In a 3-ranked liner, `a b c d` is a parallelogram if and only if
`line a b ∩ line c d = ∅`, `line b c ∩ line a d = ∅`, and `rank {a, b, c, d} ≤ 3`. -/
theorem isParallelogram_iff_of_isKRanked_three (h3 : IsKRanked X 3) (a b c d : X) :
    IsParallelogram a b c d ↔
      line a b ∩ line c d = ∅ ∧ line b c ∩ line a d = ∅ ∧ rank ({a, b, c, d} : Set X) ≤ 3 := by
  constructor
  · intro h
    exact ⟨h.inter_ab_cd, h.inter_bc_ad, h.rank_le_three⟩
  · rintro ⟨habcd, hbcad, hrk⟩
    have hab : a ≠ b := by
      rintro rfl
      exact Set.notMem_empty a
        (hbcad ▸ ⟨(pair_subset_line a c) (by simp), (pair_subset_line a d) (by simp)⟩)
    have hcd : c ≠ d := by
      rintro rfl
      exact Set.notMem_empty c
        (hbcad ▸ ⟨(pair_subset_line b c) (by simp), (pair_subset_line a c) (by simp)⟩)
    have hbc : b ≠ c := by
      rintro rfl
      exact Set.notMem_empty b
        (habcd ▸ ⟨(pair_subset_line a b) (by simp), (pair_subset_line b d) (by simp)⟩)
    have had : a ≠ d := by
      rintro rfl
      exact Set.notMem_empty a
        (habcd ▸ ⟨(pair_subset_line a b) (by simp), (pair_subset_line c a) (by simp)⟩)
    have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    have hLcd : IsLine (line c d) := ⟨c, d, hcd, rfl⟩
    have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
    have hLad : IsLine (line a d) := ⟨a, d, had, rfl⟩
    have hsub1 : line a b ∪ line c d ⊆ flatHull {a, b, c, d} := by
      rintro x (hx | hx)
      · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
          (flatHull_pair a b ▸ hx)
      · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
          (flatHull_pair c d ▸ hx)
    have hsub2 : line b c ∪ line a d ⊆ flatHull {a, b, c, d} := by
      rintro x (hx | hx)
      · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
          (flatHull_pair b c ▸ hx)
      · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
          (flatHull_pair a d ▸ hx)
    refine ⟨(isParallel_lines_iff h3 hLab hLcd).mpr
        ⟨(rank_mono hsub1).trans ((rank_flatHull _).le.trans hrk), Or.inr habcd⟩,
      fun heq => Set.notMem_empty a
        (habcd ▸ ⟨(pair_subset_line a b) (by simp), heq ▸ (pair_subset_line a b) (by simp)⟩),
      (isParallel_lines_iff h3 hLbc hLad).mpr
        ⟨(rank_mono hsub2).trans ((rank_flatHull _).le.trans hrk), Or.inr hbcad⟩,
      fun heq => Set.notMem_empty b
        (hbcad ▸ ⟨(pair_subset_line b c) (by simp), heq ▸ (pair_subset_line b c) (by simp)⟩)⟩

/-- **Exercise 6.7.5.** Symmetries of a parallelogram `a b c d`. -/
theorem IsParallelogram.adcb {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram a d c b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [line_comm c b]; exact isParallel_symm h.2.2.1
  · rw [line_comm c b]; exact h.2.2.2.symm
  · rw [line_comm d c]; exact isParallel_symm h.1
  · rw [line_comm d c]; exact h.2.1.symm

theorem IsParallelogram.badc {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram b a d c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [line_comm b a, line_comm d c]; exact h.1
  · rw [line_comm b a, line_comm d c]; exact h.2.1
  · exact isParallel_symm h.2.2.1
  · exact h.2.2.2.symm

theorem IsParallelogram.bcda {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram b c d a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [line_comm d a]; exact h.2.2.1
  · rw [line_comm d a]; exact h.2.2.2
  · rw [line_comm b a]; exact isParallel_symm h.1
  · rw [line_comm b a]; exact h.2.1.symm

theorem IsParallelogram.cbad {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram c b a d :=
  h.bcda.bcda.adcb

theorem IsParallelogram.cdab {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram c d a b :=
  h.bcda.bcda

theorem IsParallelogram.dabc {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram d a b c :=
  h.cdab.bcda

theorem IsParallelogram.dcba {a b c d : X} (h : IsParallelogram a b c d) :
    IsParallelogram d c b a :=
  h.cdab.badc

/-- **Exercise 6.7.6.** Any three vertices of a parallelogram form a triangle. -/
theorem IsParallelogram.isTriangle_abc {a b c d : X} (h : IsParallelogram a b c d) :
    IsTriangle a b c := by
  have hab : a ≠ b := by
    rintro rfl
    exact Set.notMem_empty a
      (h.inter_bc_ad ▸ ⟨(pair_subset_line a c) (by simp), (pair_subset_line a d) (by simp)⟩)
  have hgt : (2 : Cardinal.{u}) < rank ({a, b, c} : Set X) := by
    by_contra hle
    rw [not_lt] at hle
    have hLrk : rank (line a b) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab, rfl⟩).2
    have hsub : line a b ⊆ flatHull {a, b, c} :=
      flatHull_pair a b ▸ flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
    have heq : rank (line a b) = rank (flatHull {a, b, c}) :=
      le_antisymm (rank_mono hsub) (by rw [rank_flatHull]; exact hLrk ▸ hle)
    have hLeq : line a b = flatHull {a, b, c} :=
      isKRanked_two (line a b) (flatHull {a, b, c}) (isFlat_line a b) (isFlat_flatHull _) hsub heq
        (by rw [hLrk]; simp) (by rw [hLrk])
    have hc : c ∈ line a b := hLeq ▸ subset_flatHull _ (by simp)
    exact Set.notMem_empty c (h.inter_ab_cd ▸ ⟨hc, (pair_subset_line c d) (by simp)⟩)
  exact cardinal_eq_succ_of_lt_of_le (n := 2) hgt
    ((rank_le_mk _).trans (mk_triple_le_three a b c))

theorem IsParallelogram.isTriangle_abd {a b c d : X} (h : IsParallelogram a b c d) :
    IsTriangle a b d := by
  have ht := h.badc.isTriangle_abc
  unfold IsTriangle at ht ⊢
  have : ({a, b, d} : Set X) = {b, a, d} := by ext x; simp [or_left_comm]
  rwa [this]

theorem IsParallelogram.isTriangle_acd {a b c d : X} (h : IsParallelogram a b c d) :
    IsTriangle a c d := by
  have ht := h.cdab.isTriangle_abc
  unfold IsTriangle at ht ⊢
  have : ({a, c, d} : Set X) = {c, d, a} := by ext x; simp [or_comm, or_left_comm]
  rwa [this]

theorem IsParallelogram.isTriangle_bcd {a b c d : X} (h : IsParallelogram a b c d) :
    IsTriangle b c d :=
  h.bcda.isTriangle_abc

/-- **Proposition 6.7.7.** If a liner `X` is `κ`-parallel for a finite nonzero cardinal `κ`,
then every triangle `a b c` can be completed to a parallelogram `a b c d`. -/
theorem exists_parallelogram_of_isKParallel_finite {κ : Cardinal.{u}}
    (hPar : IsKParallel X κ) (hpos : 0 < κ) (hfin : κ < Cardinal.aleph0)
    {a b c : X} (ht : IsTriangle a b c) :
    ∃ d : X, IsParallelogram a b c d := by
  have h3rk : IsKRanked X 3 := isKRanked_three_of_isKParallel_finite hPar hfin
  set P : Set X := flatHull {a, b, c}
  have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ht⟩
  set H : Set X := line a b
  set V : Set X := line b c
  have hH : IsLine H := ⟨a, b, ht.ne_ab, rfl⟩
  have hV : IsLine V := ⟨b, c, ht.ne_bc, rfl⟩
  have hHP : H ⊆ P := by
    rw [show H = flatHull {a, b} from (flatHull_pair a b).symm]
    exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
  have hVP : V ⊆ P := by
    rw [show V = flatHull {b, c} from (flatHull_pair b c).symm]
    exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
  have hcP : c ∈ P := subset_flatHull _ (by simp)
  have haP : a ∈ P := subset_flatHull _ (by simp)
  have hH'ne : (parallelLines P H c).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcard := hPar P H hP hH hHP c ⟨hcP, ht.not_mem_line_ab⟩
    rw [hemp] at hcard
    simp only [Cardinal.mk_eq_zero] at hcard
    exact hpos.ne hcard
  obtain ⟨H', hH'mem⟩ := hH'ne
  obtain ⟨hH'line, hcH', hH'sub⟩ := hH'mem
  have hH'P : H' ⊆ P := fun x hx => (hH'sub hx).1
  have hHH' : H ∩ H' = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxH hxH'; exact (hH'sub hxH').2 hxH
  have haH' : a ∉ H' := fun ha' =>
    Set.notMem_empty a (hHH' ▸ ⟨(pair_subset_line a b) (by simp), ha'⟩)
  have hcard1 : #(parallelLines P H' a) = κ := hPar P H' hP hH'line hH'P a ⟨haP, haH'⟩
  have hcard2 : #(parallelLines P V a) = κ :=
    hPar P V hP hV hVP a ⟨haP, ht.not_mem_line_bc⟩
  have hH_in1 : H ∈ parallelLines P H' a :=
    ⟨hH, (pair_subset_line a b) (by simp), fun x hx =>
      ⟨hHP hx, fun hx' => Set.notMem_empty x (hHH' ▸ ⟨hx, hx'⟩)⟩⟩
  have hH_not2 : H ∉ parallelLines P V a := fun hmem =>
    (hmem.2.2 (show b ∈ H from pair_subset_line a b (by simp))).2
      (show b ∈ V from pair_subset_line b c (by simp))
  have hexV' : ∃ V' ∈ parallelLines P V a, V' ∉ parallelLines P H' a := by
    by_contra hall
    push Not at hall
    have hfin1 : (parallelLines P H' a).Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (hcard1 ▸ hfin)
    have hfin1 : (parallelLines P H' a).Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (hcard1 ▸ hfin)
    have hfin2 : (parallelLines P V a).Finite := hfin1.subset hall
    have hlt_nat : hfin2.toFinset.card < hfin1.toFinset.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun x hx => hfin1.mem_toFinset.mpr (hall x (hfin2.mem_toFinset.mp hx)),
         fun heq => hH_not2 (hfin2.mem_toFinset.mp (heq ▸ hfin1.mem_toFinset.mpr hH_in1))⟩)
    have hlt : #(parallelLines P V a) < #(parallelLines P H' a) := by
      rw [← hfin2.coe_toFinset, ← hfin1.coe_toFinset,
        Finset.coe_sort_coe, Finset.coe_sort_coe,
        Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
      exact Nat.cast_lt.mpr hlt_nat
    rw [hcard1, hcard2] at hlt
    exact lt_irrefl κ hlt
  obtain ⟨V', hV'2, hV'not1⟩ := hexV'
  obtain ⟨hV'line, haV', hV'sub⟩ := hV'2
  have hV'P : V' ⊆ P := fun x hx => (hV'sub hx).1
  have hVV' : V ∩ V' = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxV hxV'; exact (hV'sub hxV').2 hxV
  have hV'H' : (V' ∩ H').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hV'not1 ⟨hV'line, haV', fun x hx =>
      ⟨hV'P hx, fun hx' => Set.notMem_empty x (hemp ▸ ⟨hx, hx'⟩)⟩⟩
  obtain ⟨d, hdV', hdH'⟩ := hV'H'
  have hdc : c ≠ d := by
    rintro rfl
    exact Set.notMem_empty c (hVV' ▸ ⟨(pair_subset_line b c) (by simp), hdV'⟩)
  have hda : a ≠ d := by
    rintro rfl
    exact haH' hdH'
  have hcd_eq : line c d = H' := hH'line.line_eq hcH' hdH' hdc
  have had_eq : line a d = V' := hV'line.line_eq haV' hdV' hda
  refine ⟨d, (isParallelogram_iff_of_isKRanked_three h3rk a b c d).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [hcd_eq]; exact hHH'
  · rw [had_eq]; exact hVV'
  · have hsub : ({a, b, c, d} : Set X) ⊆ P := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact haP
      · exact subset_flatHull _ (by simp)
      · exact hcP
      · exact hH'P hdH'
    exact (rank_mono hsub).trans hP.2.le

/-- **Claim 6.7.9** (helper for Theorem 6.7.8). -/
private theorem claim_6_7_9 (hS : IsSteiner X) (hAff : IsAffine X) (h3rk : IsKRanked X 3)
    {x o y : X} (ht : IsTriangle x o y) :
    IsParallelogram x o y (midpoint hS o (midpoint hS x y)) := by
  set z := midpoint hS x y
  set u := midpoint hS o z
  have hxy : x ≠ y := ht.ne_ac
  have hzx : z ≠ x := midpoint_ne_left hS hxy
  have hzy : z ≠ y := midpoint_ne_right hS hxy
  have hz_mem : z ∈ line x y := midpoint_mem_line hS x y
  have hoz : o ≠ z := by
    rintro rfl
    exact ht.not_mem_line_ac hz_mem
  have hu_mem : u ∈ line o z := midpoint_mem_line hS o z
  have huo : u ≠ o := midpoint_ne_left hS hoz
  have huz : u ≠ z := midpoint_ne_right hS hoz
  have hu_not_xo : u ∉ line x o := by
    intro hu
    have hz_xo : z ∈ line x o := by
      have : line o u = line x o :=
        IsLine.line_eq ⟨x, o, ht.ne_ab, rfl⟩
          ((pair_subset_line x o) (by simp)) hu huo.symm
      rw [← this]
      exact mem_line_right_of_mem hu_mem huo.symm
    have hy_xo : y ∈ line x o := by
      have : line x z = line x o :=
        IsLine.line_eq ⟨x, o, ht.ne_ab, rfl⟩
          ((pair_subset_line x o) (by simp)) hz_xo hzx.symm
      rw [← this]
      exact mem_line_right_of_mem hz_mem hzx.symm
    exact ht.not_mem_line_ab hy_xo
  have h_disj : ∀ (a b : X), IsTriangle a o b →
      line a o ∩ line b (midpoint hS o (midpoint hS a b)) = ∅ := by
    intro a b hab
    set z' := midpoint hS a b
    set u' := midpoint hS o z'
    have hab_ne : a ≠ b := hab.ne_ac
    have hz'a : z' ≠ a := midpoint_ne_left hS hab_ne
    have hz'b : z' ≠ b := midpoint_ne_right hS hab_ne
    have hz'_mem : z' ∈ line a b := midpoint_mem_line hS a b
    have hoz' : o ≠ z' := fun h => hab.not_mem_line_ac (h ▸ hz'_mem)
    have hu'_mem : u' ∈ line o z' := midpoint_mem_line hS o z'
    have hu'o : u' ≠ o := midpoint_ne_left hS hoz'
    have hu'_not_ao : u' ∉ line a o := by
      intro hu'
      have hz'_ao : z' ∈ line a o := by
        have h1 : line o u' = line a o :=
          IsLine.line_eq ⟨a, o, hab.ne_ab, rfl⟩
            ((pair_subset_line a o) (by simp)) hu' hu'o.symm
        rw [← h1]
        exact mem_line_right_of_mem hu'_mem hu'o.symm
      have hb_ao : b ∈ line a o := by
        have h2 : line a z' = line a o :=
          IsLine.line_eq ⟨a, o, hab.ne_ab, rfl⟩
            ((pair_subset_line a o) (by simp)) hz'_ao hz'a.symm
        rw [← h2]
        exact mem_line_right_of_mem hz'_mem hz'a.symm
      exact hab.not_mem_line_ab hb_ao
    obtain ⟨w, hw_az', hw_iff⟩ := hAff a o z' u' ⟨hu'_mem, hu'_not_ao⟩
    have hw_disj : line w u' ∩ line a o = ∅ := (hw_iff w hw_az').mp rfl
    have hline_az' : line a z' = line a b :=
      line_eq_of_mem ((pair_subset_line a b) (by simp)) hz'_mem hz'a.symm
    rw [hline_az', line_eq_triple_midpoint hS a b] at hw_az'
    rcases hw_az' with rfl | rfl | rfl
    · exfalso
      exact Set.notMem_empty w
        (hw_disj ▸ ⟨(pair_subset_line w u') (by simp), (pair_subset_line w o) (by simp)⟩)
    · rw [Set.inter_comm]; exact hw_disj
    · exfalso
      exact Set.notMem_empty o
        (hw_disj ▸ ⟨mem_line_left_of_mem hu'_mem (midpoint_ne_right hS hoz').symm,
          (pair_subset_line a o) (by simp)⟩)
  have h1 : line x o ∩ line y u = ∅ := h_disj x y ht
  have ht_sym : IsTriangle y o x := by
    unfold IsTriangle at ht ⊢
    have : ({y, o, x} : Set X) = {x, o, y} := by ext p; simp [or_comm, or_left_comm]
    rwa [this]
  have h2 : line o y ∩ line x u = ∅ := by
    have h2' := h_disj y x ht_sym
    rw [midpoint_comm hS y x, line_comm y o] at h2'
    exact h2'
  have hrk : rank ({x, o, y, u} : Set X) ≤ 3 := by
    have hsub : ({x, o, y, u} : Set X) ⊆ flatHull {x, o, y} := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · have hz_in : z ∈ flatHull {x, o, y} :=
          flatHull_mono (by intro q hq; rcases hq with rfl | rfl <;> simp)
            (flatHull_pair x y ▸ hz_mem)
        exact isFlat_flatHull _ o (subset_flatHull _ (by simp)) z hz_in hu_mem
    exact (rank_mono hsub).trans ((rank_flatHull _).le.trans
      ((rank_le_mk _).trans (mk_triple_le_three x o y)))
  exact (isParallelogram_iff_of_isKRanked_three h3rk x o y u).mpr ⟨h1, h2, hrk⟩

/-- **Claim 6.7.10** (helper for Theorem 6.7.8). -/
private theorem claim_6_7_10 (hS : IsSteiner X) (hAff : IsAffine X) (h3rk : IsKRanked X 3)
    {x o y : X} (ht : IsTriangle x o y) :
    IsParallelogram x o y (midpoint hS (midpoint hS o x) (midpoint hS o y)) := by
  have h_disj : ∀ (a b : X), IsTriangle a o b →
      line a o ∩ line b (midpoint hS (midpoint hS o a) (midpoint hS o b)) = ∅ := by
    intro a b hab
    set a₀ := midpoint hS o a
    set b₀ := midpoint hS o b
    set v' := midpoint hS a₀ b₀
    have hoa : o ≠ a := hab.ne_ab.symm
    have hob : o ≠ b := hab.ne_bc
    have ha₀_mem : a₀ ∈ line o a := midpoint_mem_line hS o a
    have hb₀_mem : b₀ ∈ line o b := midpoint_mem_line hS o b
    have ha₀_ne_o : a₀ ≠ o := midpoint_ne_left hS hoa
    have hb₀_ne_o : b₀ ≠ o := midpoint_ne_left hS hob
    have hline_a₀o : line a₀ o = line a o := by
      rw [line_comm a o]
      exact line_eq_of_mem ha₀_mem ((pair_subset_line o a) (by simp)) ha₀_ne_o
    have hb_in_ob₀ : b ∈ line o b₀ := mem_line_right_of_mem hb₀_mem hb₀_ne_o.symm
    have hb_not_a₀o : b ∉ line a₀ o := by
      rw [hline_a₀o]; exact hab.not_mem_line_ab
    obtain ⟨w, hw_a₀b₀, hw_iff⟩ := hAff a₀ o b₀ b ⟨hb_in_ob₀, hb_not_a₀o⟩
    have hw_disj : line w b ∩ line a₀ o = ∅ := (hw_iff w hw_a₀b₀).mp rfl
    rw [line_eq_triple_midpoint hS a₀ b₀] at hw_a₀b₀
    rcases hw_a₀b₀ with rfl | rfl | rfl
    · exact absurd (Set.notMem_empty a₀
        (hw_disj ▸ ⟨(pair_subset_line a₀ b) (by simp), (pair_subset_line a₀ o) (by simp)⟩))
        not_false
    · exfalso
      have ho_mem : o ∈ line b₀ b := by
        rw [line_comm]
        exact mem_line_left_of_mem hb₀_mem (midpoint_ne_right hS hob).symm
      exact Set.notMem_empty o (hw_disj ▸ ⟨ho_mem, (pair_subset_line a₀ o) (by simp)⟩)
    · rw [hline_a₀o, Set.inter_comm, line_comm v' b] at hw_disj
      exact hw_disj
  set v := midpoint hS (midpoint hS o x) (midpoint hS o y)
  have h1 : line x o ∩ line y v = ∅ := h_disj x y ht
  have ht_sym : IsTriangle y o x := by
    unfold IsTriangle at ht ⊢
    have : ({y, o, x} : Set X) = {x, o, y} := by ext p; simp [or_comm, or_left_comm]
    rwa [this]
  have h2 : line o y ∩ line x v = ∅ := by
    have h2' := h_disj y x ht_sym
    rw [midpoint_comm hS (midpoint hS o y) (midpoint hS o x), line_comm y o] at h2'
    exact h2'
  have hrk : rank ({x, o, y, v} : Set X) ≤ 3 := by
    have hsub : ({x, o, y, v} : Set X) ⊆ flatHull {x, o, y} := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · have hx₀ : midpoint hS o x ∈ flatHull {x, o, y} :=
          isFlat_flatHull _ o (subset_flatHull _ (by simp)) x (subset_flatHull _ (by simp))
            (midpoint_mem_line hS o x)
        have hy₀ : midpoint hS o y ∈ flatHull {x, o, y} :=
          isFlat_flatHull _ o (subset_flatHull _ (by simp)) y (subset_flatHull _ (by simp))
            (midpoint_mem_line hS o y)
        exact isFlat_flatHull _ _ hx₀ _ hy₀ (midpoint_mem_line hS _ _)
    exact (rank_mono hsub).trans ((rank_flatHull _).le.trans
      ((rank_le_mk _).trans (mk_triple_le_three x o y)))
  exact (isParallelogram_iff_of_isKRanked_three h3rk x o y v).mpr ⟨h1, h2, hrk⟩

/-- **Theorem 6.7.8.** A liner `X` is Playfair if and only if `X` is affine, 3-ranked,
and every triangle `a b c` can be completed to a unique parallelogram `a b c d`. -/
theorem isPlayfair_iff_unique_parallelogram :
    IsPlayfair X ↔ IsAffine X ∧ IsKRanked X 3 ∧ ∀ a b c : X, IsTriangle a b c → ∃! d,
      IsParallelogram a b c d := by
  constructor
  · intro hPlay
    have hPar1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
    have hAff : IsAffine X := isAffine_of_isKParallel_one hPar1
    have h3rk : IsKRanked X 3 :=
      isKRanked_three_of_isKParallel_finite hPar1 Cardinal.one_lt_aleph0
    refine ⟨hAff, h3rk, fun a b c ht => ?_⟩
    obtain ⟨d, hd⟩ := exists_parallelogram_of_isKParallel_finite hPar1 zero_lt_one
      Cardinal.one_lt_aleph0 ht
    refine ⟨d, hd, fun d' hd' => ?_⟩
    set P : Set X := flatHull {a, b, c}
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ht⟩
    have hLab : IsLine (line a b) := ⟨a, b, ht.ne_ab, rfl⟩
    have hLbc : IsLine (line b c) := ⟨b, c, ht.ne_bc, rfl⟩
    have hLabP : line a b ⊆ P :=
      flatHull_pair a b ▸ flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
    have hLbcP : line b c ⊆ P :=
      flatHull_pair b c ▸ flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
    have hcd_eq : line c d = line c d' := by
      have hmem : ∀ x, IsParallelogram a b c x → line c x ∈ parallelLines P (line a b) c := by
        intro x hx
        have hcx : c ≠ x := by
          rintro rfl
          exact Set.notMem_empty c
            (hx.inter_bc_ad ▸ ⟨(pair_subset_line b c) (by simp), (pair_subset_line a c) (by simp)⟩)
        refine ⟨⟨c, x, hcx, rfl⟩, (pair_subset_line c x) (by simp), fun y hy => ⟨?_, ?_⟩⟩
        · have hy' : y ∈ flatHull (insert c (line a b)) :=
            hx.1.2 c ((pair_subset_line c x) (by simp)) hy
          exact flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (by simp)) hLabP) hy'
        · intro hyab
          exact Set.notMem_empty y (hx.inter_ab_cd ▸ ⟨hyab, hy⟩)
      exact (isProclus_of_isPlayfair hPlay) P (line a b) hP hLab hLabP c
        ⟨subset_flatHull _ (by simp), ht.not_mem_line_ab⟩ (hmem d hd) (hmem d' hd')
    have had_eq : line a d = line a d' := by
      have hmem : ∀ x, IsParallelogram a b c x → line a x ∈ parallelLines P (line b c) a := by
        intro x hx
        have hax : a ≠ x := by
          rintro rfl
          exact Set.notMem_empty a
            (hx.inter_ab_cd ▸ ⟨(pair_subset_line a b) (by simp), (pair_subset_line c a) (by simp)⟩)
        refine ⟨⟨a, x, hax, rfl⟩, (pair_subset_line a x) (by simp), fun y hy => ⟨?_, ?_⟩⟩
        · have hy' : y ∈ flatHull (insert a (line b c)) :=
            hx.2.2.1.2 a ((pair_subset_line a x) (by simp)) hy
          exact flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (by simp)) hLbcP) hy'
        · intro hybc
          exact Set.notMem_empty y (hx.inter_bc_ad ▸ ⟨hybc, hy⟩)
      exact (isProclus_of_isPlayfair hPlay) P (line b c) hP hLbc hLbcP a
        ⟨subset_flatHull _ (by simp), ht.not_mem_line_bc⟩ (hmem d hd) (hmem d' hd')
    by_contra hne
    have hd_cd : d ∈ line c d' := hcd_eq ▸ (pair_subset_line c d) (by simp)
    have hd_ad : d ∈ line a d' := had_eq ▸ (pair_subset_line a d) (by simp)
    have heq1 : line d d' = line c d' :=
      line_eq_of_mem hd_cd ((pair_subset_line c d') (by simp)) (Ne.symm hne)
    have heq2 : line d d' = line a d' :=
      line_eq_of_mem hd_ad ((pair_subset_line a d') (by simp)) (Ne.symm hne)
    have ha_cd' : a ∈ line c d' := heq1 ▸ heq2.symm ▸ (pair_subset_line a d') (by simp)
    exact Set.notMem_empty a (hd'.inter_ab_cd ▸ ⟨(pair_subset_line a b) (by simp), ha_cd'⟩)
  · rintro ⟨hAff, h3rk, huniq⟩
    by_cases htri : ∃ a b c : X, IsTriangle a b c
    · obtain ⟨a, b, c, ht⟩ := htri
      obtain ⟨d, hd, _⟩ := huniq a b c ht
      obtain ⟨μ, h2⟩ := isKBalanced_two_of_isAffine hAff
      have h3le : 3 ≤ μ := by
        by_contra hlt
        rw [not_le] at hlt
        have hall : ∀ x y : X, line x y = {x, y} := fun x y =>
          line_eq_pair_of_isKBalancedWith_two_lt_three h2 hlt x y
        have hflat : IsFlat ({a, b, c} : Set X) := isFlat_of_forall_line_eq_pair hall {a, b, c}
        have hd_in : d ∈ ({a, b, c} : Set X) := by
          have hd' : d ∈ flatHull (insert c (line a b)) :=
            hd.1.2 c ((pair_subset_line c d) (by simp)) ((pair_subset_line c d) (by simp))
          have hsub : insert c (line a b) ⊆ {a, b, c} := by
            rw [hall a b]; rintro z (rfl | rfl | rfl) <;> simp
          exact flatHull_minimal hflat hsub hd'
        rcases hd_in with rfl | rfl | rfl
        · exact Set.notMem_empty d
            (hd.inter_ab_cd ▸ ⟨(pair_subset_line d b) (by simp), (pair_subset_line c d) (by simp)⟩)
        · exact Set.notMem_empty d
            (hd.inter_ab_cd ▸ ⟨(pair_subset_line a d) (by simp), (pair_subset_line c d) (by simp)⟩)
        · exact Set.notMem_empty d
            (hd.inter_bc_ad ▸ ⟨(pair_subset_line b d) (by simp), (pair_subset_line a d) (by simp)⟩)
      by_cases h4 : 4 ≤ μ
      · have h4long : IsLong X 4 := fun S hS => h4.trans (h2.mk_line hS).symm.le
        exact (isPlayfair_and_isRegular_of_isLong_four_isAffine h4long hAff).1
      · rw [not_le] at h4
        have hμ3 : μ = 3 := cardinal_eq_nat_of_le_of_lt (n := 3) h3le (by norm_num; exact h4)
        have hS : IsSteiner X := by rwa [hμ3] at h2
        have hSD : IsSelfDistribOp (midpoint hS) := by
          intro o x y
          by_cases hxy : x = y
          · subst hxy; simp [midpoint_self]
          · by_cases hox : o = x
            · subst hox; simp [midpoint_self]
            · by_cases hoy : o = y
              · subst hoy; rw [midpoint_self, midpoint_comm hS o x, midpoint_comm hS
                (midpoint hS x o) o]
              · by_cases hcol : y ∈ line x o
                · have hline : line x o = {x, o, y} := by
                    have h3 := line_eq_triple_midpoint hS x o
                    have heq : midpoint hS x o = y :=
                      midpoint_eq_of_mem hS hcol (Ne.symm hxy) (Ne.symm hoy)
                    rw [heq] at h3; exact h3
                  have h1 : midpoint hS x y = o := by
                    have ho_xy : o ∈ line x y := mem_line_right_of_mem hcol hxy
                    exact midpoint_eq_of_mem hS ho_xy hox hoy
                  have h2' : midpoint hS o x = y := by
                    rw [midpoint_comm hS o x]
                    exact midpoint_eq_of_mem hS hcol (Ne.symm hxy) (Ne.symm hoy)
                  have h3' : midpoint hS o y = x := by
                    have hx_oy : x ∈ line o y := by
                      rw [line_comm x o] at hcol
                      exact mem_line_right_of_mem hcol hoy
                    exact midpoint_eq_of_mem hS hx_oy (Ne.symm hox) hxy
                  rw [h1, h2', h3', midpoint_self, midpoint_comm hS y x, h1]
                · have htri_xoy : IsTriangle x o y := by
                    have hgt : (2 : Cardinal.{u}) < rank ({x, o, y} : Set X) := by
                      by_contra hle
                      rw [not_lt] at hle
                      have hLrk : rank (line x o) = 2 :=
                        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, o, Ne.symm hox, rfl⟩).2
                      have hsub : line x o ⊆ flatHull {x, o, y} :=
                        flatHull_pair x o ▸ flatHull_mono
                          (by intro z hz; rcases hz with rfl | rfl <;> simp)
                      have heq : rank (line x o) = rank (flatHull {x, o, y}) :=
                        le_antisymm (rank_mono hsub) (by rw [rank_flatHull]; exact hLrk ▸ hle)
                      have hLeq : line x o = flatHull {x, o, y} :=
                        isKRanked_two _ _ (isFlat_line x o) (isFlat_flatHull _) hsub heq
                          (by rw [hLrk]; simp) (by rw [hLrk])
                      exact hcol (hLeq ▸ subset_flatHull _ (by simp))
                    exact cardinal_eq_succ_of_lt_of_le (n := 2) hgt
                      ((rank_le_mk _).trans (mk_triple_le_three x o y))
                  obtain ⟨p, _, hp_uniq⟩ := huniq x o y htri_xoy
                  have hu : midpoint hS o (midpoint hS x y) = p :=
                    hp_uniq _ (claim_6_7_9 hS hAff h3rk htri_xoy)
                  have hv : midpoint hS (midpoint hS o x) (midpoint hS o y) = p :=
                    hp_uniq _ (claim_6_7_10 hS hAff h3rk htri_xoy)
                  exact hu.trans hv.symm
        have hHall : IsHall X := ((hall_steiner_tfae hS).out 1 2).mpr hSD
        exact (isHall_iff_isSteiner_and_isPlayfair.mp hHall).2
    · intro P L hP _ _ _ _
      obtain ⟨a, b, c, hab, hc, hPeq⟩ := (isPlane_iff_exists_triple h3rk P).mp hP
      exact absurd ⟨a, b, c, by unfold IsTriangle; rw [← rank_flatHull, ← hPeq]; exact hP.2⟩ htri

end Liner
