import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import LeanGeom.Liner.Pappian.Basic
import LeanGeom.Liner.Completion
import LeanGeom.Liner.Spread

/-!
# 10-Point Counterexample to Lemma 21.4.6 (4-long) and Theorem 21.4.7

We construct `PG(2, 3)` on `Fin 13` using the Singer difference set `{0, 1, 3, 9}` and remove
three collinear points `H = {0, 1, 3}` (leaving `o = 9` on that line). The resulting 10-point
subliner `pg23Ten := Set.univ \ {0, 1, 3}` is:
* Pappian (`pg23Ten_isPappian`), because its only 4-point lines are the three lines through `9`,
  whose Pappus axis in `PG(2, 3)` misses `9` and therefore retains at least two points in `X`;
* Proaffine, Proclus, and regular (`pg23Ten_isProaffine`, `pg23Ten_isProclus`, `pg23Ten_isRegular`);
* NOT completely regular (`pg23Ten_not_isCompletelyRegular`), because its horizon `{0, 1, 3}` in
  the 4-long projective completion `PG(2, 3)` is not flat (`pg23Ten_horizon_not_isFlat`).
-/

namespace Liner

open Cardinal

section PG23

/-- Point type of the projective plane `PG(2, 3)` of order `3`. -/
abbrev PG23Pt : Type := Fin 13

/-- Indicator of the Singer difference set `{0, 1, 3, 9}` in `Fin 13`. -/
private def singerSet (x : Fin 13) : Bool :=
  x == 0 || x == 1 || x == 3 || x == 9

/-- Three points in `Fin 13` are collinear in `PG(2, 3)` iff they lie in a common translate of
`{0, 1, 3, 9}`. -/
private def pg23Collinear (x y z : Fin 13) : Bool :=
  (List.finRange 13).any fun k =>
    singerSet (x - k) && singerSet (y - k) && singerSet (z - k)

/-- Strict collinearity relation on `PG(2, 3)` for `ofStrictCollinear`. -/
private def pg23Strict (x y z : Fin 13) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ pg23Collinear x y z = true

private lemma pg23_unique_diff :
    ∀ d : Fin 13, d ≠ 0 → ∃! x : Fin 13, singerSet x = true ∧ singerSet (x + d) = true := by
  simp only [ExistsUnique]
  decide

private lemma pg23_unique_k {a b : Fin 13} (hab : a ≠ b) :
    ∃! k : Fin 13, singerSet (a - k) = true ∧ singerSet (b - k) = true := by
  revert a b
  simp only [ExistsUnique]
  decide

/-- The `Liner` instance on `PG(2, 3)`. -/
@[instance_reducible]
def pg23Liner : Liner PG23Pt :=
  ofStrictCollinear pg23Strict
    (by
      intro x y z ⟨hxy, hxz, hyz, hcol⟩
      have h1 : pg23Collinear x z y = true := by
        simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true] at hcol ⊢
        obtain ⟨k, hk, ⟨hx, hy⟩, hz⟩ := hcol
        exact ⟨k, hk, ⟨hx, hz⟩, hy⟩
      have h2 : pg23Collinear y x z = true := by
        simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true] at hcol ⊢
        obtain ⟨k, hk, ⟨hx, hy⟩, hz⟩ := hcol
        exact ⟨k, hk, ⟨hy, hx⟩, hz⟩
      exact ⟨⟨hxz, hxy, hyz.symm, h1⟩, ⟨hxy.symm, hyz, hxz, h2⟩⟩)
    (by
      intro a b x y hab hxy ⟨hax, _, hxb, hcol1⟩ ⟨hay, _, hyb, hcol2⟩
      simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true] at hcol1 hcol2
      obtain ⟨k₁, _, ⟨ha1, hx1⟩, hb1⟩ := hcol1
      obtain ⟨k₂, _, ⟨ha2, hy2⟩, hb2⟩ := hcol2
      obtain ⟨k, _, huniq⟩ := pg23_unique_k hab
      have hk1 : k₁ = k := huniq k₁ ⟨ha1, hb1⟩
      have hk2 : k₂ = k := huniq k₂ ⟨ha2, hb2⟩
      subst hk1; subst hk2
      have hmem : ∀ u v w : Fin 13,
          singerSet (u - k₂) = true → singerSet (v - k₂) = true → singerSet (w - k₂) = true →
          pg23Collinear u v w = true := fun u v w hu hv hw => by
        simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true]
        exact ⟨k₂, List.mem_finRange k₂, ⟨hu, hv⟩, hw⟩
      exact ⟨⟨hax.symm, hxy, hay, hmem x a y hx1 ha1 hy2⟩,
        ⟨hxb, hxy, hyb.symm, hmem x b y hx1 hb1 hy2⟩⟩)

local instance : Liner PG23Pt := pg23Liner

private lemma pg23_mem_line_iff {a b x : PG23Pt} (hab : a ≠ b) :
    x ∈ line a b ↔ pg23Collinear a x b = true := by
  dsimp only [line, Set.mem_ofPred_eq, L, pg23Liner, ofStrictCollinear]
  constructor
  · rintro (h | h | ⟨_, _, _, h⟩)
    · subst h
      obtain ⟨k, ⟨ha, hb⟩, _⟩ := pg23_unique_k hab
      simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true]
      exact ⟨k, List.mem_finRange k, ⟨ha, ha⟩, hb⟩
    · subst h
      obtain ⟨k, ⟨ha, hb⟩, _⟩ := pg23_unique_k hab
      simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true]
      exact ⟨k, List.mem_finRange k, ⟨ha, hb⟩, hb⟩
    · exact h.2
  · intro h
    by_cases hxa : x = a
    · simp [hxa]
    by_cases hxb : x = b
    · simp [hxb]
    exact Or.inr (Or.inr ⟨hab, Ne.symm hxa, hab, hxb, h⟩)

private lemma pg23_line_eq_translate {a b k : PG23Pt} (hab : a ≠ b)
    (ha : singerSet (a - k) = true) (hb : singerSet (b - k) = true) :
    line a b = {x : PG23Pt | singerSet (x - k) = true} := by
  ext x
  rw [pg23_mem_line_iff hab]
  simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k', _, ⟨ha', hx'⟩, hb'⟩
    obtain ⟨k₀, _, huniq⟩ := pg23_unique_k hab
    have hk : k' = k := (huniq k' ⟨ha', hb'⟩).trans (huniq k ⟨ha, hb⟩).symm
    exact hk ▸ hx'
  · intro hx
    exact ⟨k, List.mem_finRange k, ⟨ha, hx⟩, hb⟩

private lemma pg23_translate_card :
    ∀ k : Fin 13, (Finset.univ.filter fun x : Fin 13 => singerSet (x - k) = true).card = 4 := by
  decide

private lemma pg23_mk_line {a b : PG23Pt} (hab : a ≠ b) : #(line a b) = 4 := by
  obtain ⟨k, ⟨ha, hb⟩, _⟩ := pg23_unique_k hab
  rw [pg23_line_eq_translate hab ha hb]
  have hset : {x : PG23Pt | singerSet (x - k) = true} =
      ↑(Finset.univ.filter fun x : Fin 13 => singerSet (x - k) = true) := by
    ext x; simp
  rw [hset, Finset.coe_sort_coe, Cardinal.mk_coe_finset, pg23_translate_card k]
  norm_num

/-- `PG(2, 3)` is 4-long. -/
theorem pg23_isLong_four : IsLong PG23Pt 4 := by
  rintro L ⟨a, b, hab, rfl⟩
  rw [pg23_mk_line hab]

/-- `PG(2, 3)` is a projective liner. -/
theorem pg23_isProjective : IsProjective PG23Pt := by
  intro o x y p hp v hv
  by_cases hov : v = o
  · exact ⟨o, hov ▸ refl_left v p, refl_left o x⟩
  by_cases hox : o = x
  · subst hox
    by_cases hoy : o = y
    · subst hoy
      rw [line_self] at hp
      exact ⟨o, hp ▸ refl_right v p, refl_left o o⟩
    · have hline : line v p = line o y := line_eq_of_mem hv.1 hp hv.2
      exact ⟨o, hline ▸ refl_left o y, refl_left o o⟩
  obtain ⟨k₁, ⟨hv1, hp1⟩, _⟩ := pg23_unique_k hv.2
  obtain ⟨k₂, ⟨ho2, hx2⟩, _⟩ := pg23_unique_k hox
  by_cases hk : k₁ = k₂
  · subst hk
    exact ⟨o, (pg23_line_eq_translate hv.2 hv1 hp1).symm ▸ ho2, refl_left o x⟩
  · obtain ⟨u, ⟨hu1, hu2⟩, _⟩ := pg23_unique_diff (k₂ - k₁) (sub_ne_zero.mpr (Ne.symm hk))
    refine ⟨u + k₂, ?_, ?_⟩
    · rw [pg23_line_eq_translate hv.2 hv1 hp1]
      simp only [Set.mem_ofPred_eq]
      have h : ∀ a b c : Fin 13, a + b - c = a + (b - c) := by decide
      rw [h]; exact hu2
    · rw [pg23_line_eq_translate hox ho2 hx2]
      simp only [Set.mem_ofPred_eq]
      have h : ∀ a b : Fin 13, a + b - b = a := by decide
      rw [h]; exact hu1

private lemma pg23_cover_from_two :
    ∀ p : Fin 13, ∃ q : Fin 13, pg23Collinear 0 q 1 = true ∧ pg23Collinear 2 p q = true := by
  decide

/-- `PG(2, 3)` is a plane liner (`rank Set.univ = 3`). -/
theorem pg23_isPlaneLiner : IsPlaneLiner PG23Pt := by
  have h01 : (0 : PG23Pt) ≠ 1 := by decide
  have h2_not : (2 : PG23Pt) ∉ line (0 : PG23Pt) 1 := by
    rw [pg23_mem_line_iff h01]; decide
  have hP : IsPlane (flatHull (insert (2 : PG23Pt) (line 0 1))) :=
    isPlane_flatHull_insert ⟨0, 1, h01, rfl⟩ h2_not
  have huniv : flatHull (insert (2 : PG23Pt) (line 0 1)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨q, hq01, hp2q⟩ := pg23_cover_from_two p
    have hq_in : q ∈ flatHull (insert (2 : PG23Pt) (line 0 1)) :=
      subset_flatHull _ (Set.mem_insert_of_mem 2 ((pg23_mem_line_iff h01).mpr hq01))
    have h2_in : (2 : PG23Pt) ∈ flatHull (insert (2 : PG23Pt) (line 0 1)) :=
      subset_flatHull _ (Set.mem_insert 2 _)
    by_cases h2q : (2 : PG23Pt) = q
    · subst h2q
      exact absurd ((pg23_mem_line_iff h01).mpr hq01) h2_not
    · exact isFlat_flatHull _ 2 h2_in q hq_in ((pg23_mem_line_iff h2q).mpr hp2q)
  rw [IsPlaneLiner, ← huniv]
  exact hP.2

end PG23

section Counterexample10

local instance : Liner PG23Pt := pg23Liner

/-- The non-flat horizon `H = {0, 1, 3}` (three of the four points of `line 0 1`). -/
def pg23Horizon : Set PG23Pt := {0, 1, 3}

/-- The 10-point subliner `PG(2, 3) \ {0, 1, 3}`. -/
def pg23Ten : Set PG23Pt := Set.univ \ pg23Horizon

private lemma pg23_line01_eq : line (0 : PG23Pt) 1 = {0, 1, 3, 9} := by
  rw [pg23_line_eq_translate (k := 0) (by decide) (by decide) (by decide)]
  ext x
  simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- `pg23Ten` has cardinality `10`. -/
theorem pg23Ten_mk : #pg23Ten = 10 := by
  have hset : pg23Ten = ↑(Finset.univ.filter fun x : Fin 13 => x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3) := by
    ext x
    simp only [pg23Ten, pg23Horizon, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ]
  have hcard : (Finset.univ.filter fun x : Fin 13 => x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3).card = 10 := by decide
  rw [hset, Finset.coe_sort_coe, Cardinal.mk_coe_finset, hcard]
  norm_num

/-- `PG(2, 3)` is a projective completion of `pg23Ten`. -/
theorem pg23Ten_isProjectiveCompletion : IsProjectiveCompletion pg23Ten := by
  have hss : Set.univ \ pg23Ten = pg23Horizon := by
    ext x; simp [pg23Ten]
  refine ⟨⟨fun L hL => le_trans (by norm_num) (pg23_isLong_four L hL), ?_⟩, pg23_isProjective, ?_⟩
  · rw [hss]
    intro heq
    have hsub : flatHull pg23Horizon ⊆ line (0 : PG23Pt) 1 := by
      apply flatHull_minimal (isFlat_line 0 1)
      rw [pg23_line01_eq]
      rintro x (rfl | rfl | rfl) <;> simp
    have h2 : (2 : PG23Pt) ∈ line (0 : PG23Pt) 1 := hsub (heq ▸ Set.mem_univ 2)
    rw [pg23_line01_eq] at h2
    revert h2; decide
  · intro _
    rw [hss]
    exact ⟨0, Or.inl rfl⟩

/-- The horizon `PG(2, 3) \ pg23Ten` is NOT flat in `PG(2, 3)` (counterexample to Lem 21.4.6
for 4-long completions). -/
theorem pg23Ten_horizon_not_isFlat : ¬ IsFlat (Set.univ \ pg23Ten : Set PG23Pt) := by
  intro hfl
  have h0 : (0 : PG23Pt) ∈ Set.univ \ pg23Ten := by simp [pg23Ten, pg23Horizon]
  have h1 : (1 : PG23Pt) ∈ Set.univ \ pg23Ten := by simp [pg23Ten, pg23Horizon]
  have h9_on : (9 : PG23Pt) ∈ line (0 : PG23Pt) 1 := by rw [pg23_line01_eq]; simp
  have h9_in := hfl 0 h0 1 h1 h9_on
  simp [pg23Ten, pg23Horizon] at h9_in

/-- The horizon `PG(2, 3) \ pg23Ten` is proflat in `PG(2, 3)`. -/
theorem pg23Ten_horizon_isProflat : IsProflat (Set.univ \ pg23Ten : Set PG23Pt) := by
  have hss : Set.univ \ pg23Ten = pg23Horizon := by ext x; simp [pg23Ten]
  rw [hss]
  intro x hx y hy u hu v hv
  by_cases hxy : x = y
  · subst hxy
    rw [line_self] at hu hv
    exact hu.1.trans hv.1.symm
  · have hx01 : x ∈ line (0 : PG23Pt) 1 := by
      rw [pg23_line01_eq]; rcases hx with rfl | rfl | rfl <;> simp
    have hy01 : y ∈ line (0 : PG23Pt) 1 := by
      rw [pg23_line01_eq]; rcases hy with rfl | rfl | rfl <;> simp
    have hline : line x y = {0, 1, 3, 9} :=
      (line_eq_of_mem hx01 hy01 hxy).trans pg23_line01_eq
    have hu9 : u = 9 := by
      rw [hline] at hu
      rcases hu.1 with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hu.2
      · exact absurd (Or.inr (Or.inl rfl)) hu.2
      · exact absurd (Or.inr (Or.inr rfl)) hu.2
      · rfl
    have hv9 : v = 9 := by
      rw [hline] at hv
      rcases hv.1 with rfl | rfl | rfl | rfl
      · exact absurd (Or.inl rfl) hv.2
      · exact absurd (Or.inr (Or.inl rfl)) hv.2
      · exact absurd (Or.inr (Or.inr rfl)) hv.2
      · rfl
    exact hu9.trans hv9.symm

/-- `pg23Ten` is proaffine. -/
theorem pg23Ten_isProaffine : IsProaffine pg23Ten :=
  ((isProclus_tfae_of_isProjectiveCompletion pg23Ten_isProjectiveCompletion).out 3 2).mp
    pg23Ten_horizon_isProflat

/-- `pg23Ten` is Proclus. -/
theorem pg23Ten_isProclus : IsProclus pg23Ten :=
  ((isProclus_tfae_of_isProjectiveCompletion pg23Ten_isProjectiveCompletion).out 3 1).mp
    pg23Ten_horizon_isProflat

/-- `pg23Ten` is 3-long. -/
theorem pg23Ten_isLong_three : IsLong pg23Ten 3 := by
  rintro L ⟨a, b, hab, rfl⟩
  have hab' : a.1 ≠ b.1 := Subtype.val_injective.ne hab
  obtain ⟨k, ⟨ha, hb⟩, _⟩ := pg23_unique_k hab'
  have hk0 : k ≠ 0 := by
    intro hk0; subst hk0
    have hline := pg23_line_eq_translate hab' ha hb
    have ha01 : a.1 ∈ line (0 : PG23Pt) 1 := by
      rw [pg23_line_eq_translate (k := 0) (by decide) (by decide) (by decide)]; exact ha
    have hb01 : b.1 ∈ line (0 : PG23Pt) 1 := by
      rw [pg23_line_eq_translate (k := 0) (by decide) (by decide) (by decide)]; exact hb
    rw [pg23_line01_eq] at ha01 hb01
    have ha9 : a.1 = 9 := by
      rcases ha01 with h | h | h | h
      · exact absurd (h ▸ Or.inl rfl) a.2.2
      · exact absurd (h ▸ Or.inr (Or.inl rfl)) a.2.2
      · exact absurd (h ▸ Or.inr (Or.inr rfl)) a.2.2
      · exact h
    have hb9 : b.1 = 9 := by
      rcases hb01 with h | h | h | h
      · exact absurd (h ▸ Or.inl rfl) b.2.2
      · exact absurd (h ▸ Or.inr (Or.inl rfl)) b.2.2
      · exact absurd (h ▸ Or.inr (Or.inr rfl)) b.2.2
      · exact h
    exact hab' (ha9.trans hb9.symm)
  have hcard : ∀ k' : Fin 13, k' ≠ 0 →
      3 ≤ (Finset.univ.filter fun x : Fin 13 =>
        singerSet (x - k') = true ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3).card := by decide
  let S : Finset PG23Pt := Finset.univ.filter fun x : Fin 13 =>
    singerSet (x - k) = true ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3
  have himg : Subtype.val '' (line a b : Set pg23Ten) = ↑S := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u.1 ∈ line a.1 b.1 := hu
      rw [pg23_line_eq_translate hab' ha hb] at hu'
      refine ⟨hu', fun h => u.2.2 (h ▸ Or.inl rfl), fun h => u.2.2 (h ▸ Or.inr (Or.inl rfl)),
        fun h => u.2.2 (h ▸ Or.inr (Or.inr rfl))⟩
    · rintro ⟨hxk, h0, h1, h3⟩
      have hxX : x ∈ pg23Ten := ⟨trivial, by
        rintro (rfl | rfl | rfl)
        · exact h0 rfl
        · exact h1 rfl
        · exact h3 rfl⟩
      refine ⟨⟨x, hxX⟩, ?_, rfl⟩
      change x ∈ line a.1 b.1
      rw [pg23_line_eq_translate hab' ha hb]
      exact hxk
  rw [← Cardinal.mk_image_eq Subtype.val_injective, himg, Finset.coe_sort_coe,
    Cardinal.mk_coe_finset]
  exact_mod_cast hcard k hk0

/-- `pg23Ten` is regular. -/
theorem pg23Ten_isRegular : IsRegular pg23Ten :=
  isRegular_of_isProjectiveCompletion_of_rank_le_three pg23Ten_isProjectiveCompletion
    pg23Ten_isLong_three
    (le_of_eq ((rank_eq_of_isProjectiveCompletion pg23Ten_isProjectiveCompletion
      pg23Ten_isLong_three).trans pg23_isPlaneLiner))

/-- `pg23Ten` is NOT completely regular (counterexample to Thm 21.4.7 for `#X = 10`). -/
theorem pg23Ten_not_isCompletelyRegular : ¬ IsCompletelyRegular pg23Ten := fun hCR =>
  pg23Ten_horizon_not_isFlat
    ((isParaPlayfair_iff_isFlat_horizon pg23Ten_isProjectiveCompletion).mp
      (isParaPlayfair_of_isCompletelyRegular hCR))

private lemma pg23_four_mem_k_through_nine :
    ∀ k : Fin 13, k ≠ 0 →
      (Finset.univ.filter fun x : Fin 13 =>
        singerSet (x - k) = true ∧ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 3).card = 4 →
      singerSet (9 - k) = true := by decide

private def pg23LineK (a b : Fin 13) : Fin 13 :=
  (List.finRange 13).find?
    (fun k => singerSet (a - k) && singerSet (b - k)) |>.getD 0

private def pg23Meet (k₁ k₂ : Fin 13) : Fin 13 :=
  (List.finRange 13).find?
    (fun p => singerSet (p - k₁) && singerSet (p - k₂)) |>.getD 0

private def pg23LinePts (k : Fin 13) : List (Fin 13) :=
  (List.finRange 13).filter fun x => singerSet (x - k) && x != 9

private lemma pg23_mem_linePts {k x : Fin 13} (hx : singerSet (x - k) = true) (hx9 : x ≠ 9) :
    x ∈ pg23LinePts k := by
  simp [pg23LinePts, hx, hx9]

private def pg23PappusCheck : Bool :=
  ([6, 8, 9] : List (Fin 13)).all fun k₁ =>
  ([6, 8, 9] : List (Fin 13)).all fun k₂ =>
  k₁ == k₂ ||
  (pg23LinePts k₁).all fun a =>
  (pg23LinePts k₁).all fun b =>
  (pg23LinePts k₁).all fun c =>
  a == b || a == c || b == c ||
  (pg23LinePts k₂).all fun a' =>
  (pg23LinePts k₂).all fun b' =>
  (pg23LinePts k₂).all fun c' =>
  a' == b' || a' == c' || b' == c' ||
  let x := pg23Meet (pg23LineK a b') (pg23LineK a' b)
  let y := pg23Meet (pg23LineK a c') (pg23LineK a' c)
  let z := pg23Meet (pg23LineK b c') (pg23LineK b' c)
  pg23Collinear x y z &&
  x != 9 && y != 9 && z != 9 &&
  x != y && x != z && y != z &&
  pg23Collinear a x b' && pg23Collinear a' x b &&
  pg23Collinear a y c' && pg23Collinear a' y c &&
  pg23Collinear b z c' && pg23Collinear b' z c

private lemma pg23PappusCheck_true : pg23PappusCheck = true := by decide

private lemma pg23_pappus_through_nine :
    ∀ k₁ ∈ ([6, 8, 9] : List (Fin 13)),
    ∀ k₂ ∈ ([6, 8, 9] : List (Fin 13)), k₁ ≠ k₂ →
    ∀ a ∈ pg23LinePts k₁, ∀ b ∈ pg23LinePts k₁, ∀ c ∈ pg23LinePts k₁,
      a ≠ b → a ≠ c → b ≠ c →
    ∀ a' ∈ pg23LinePts k₂, ∀ b' ∈ pg23LinePts k₂, ∀ c' ∈ pg23LinePts k₂,
      a' ≠ b' → a' ≠ c' → b' ≠ c' →
      let x := pg23Meet (pg23LineK a b') (pg23LineK a' b)
      let y := pg23Meet (pg23LineK a c') (pg23LineK a' c)
      let z := pg23Meet (pg23LineK b c') (pg23LineK b' c)
      pg23Collinear x y z = true ∧
      x ≠ 9 ∧ y ≠ 9 ∧ z ≠ 9 ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      pg23Collinear a x b' = true ∧ pg23Collinear a' x b = true ∧
      pg23Collinear a y c' = true ∧ pg23Collinear a' y c = true ∧
      pg23Collinear b z c' = true ∧ pg23Collinear b' z c = true := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂ a ha b hb c hc hab hac hbc a' ha' b' hb' c' hc' ha'b' ha'c' hb'c'
  have h := pg23PappusCheck_true
  simp only [pg23PappusCheck, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne] at h
  have h1 := (h k₁ hk₁ k₂ hk₂).resolve_left hk₁₂ a ha b hb c hc
  have hnot1 : ¬ ((a = b ∨ a = c) ∨ b = c) := by
    rintro ((h | h) | h)
    · exact hab h
    · exact hac h
    · exact hbc h
  have hnot2 : ¬ ((a' = b' ∨ a' = c') ∨ b' = c') := by
    rintro ((h | h) | h)
    · exact ha'b' h
    · exact ha'c' h
    · exact hb'c' h
  have h2 := (h1.resolve_left hnot1 a' ha' b' hb' c' hc').resolve_left hnot2
  rcases h2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcol, hx9⟩, hy9⟩, hz9⟩, hxy⟩, hxz⟩, hyz⟩, hx1⟩, hx2⟩, hy1⟩, hy2⟩,
    hz1⟩, hz2⟩
  exact ⟨hcol, hx9, hy9, hz9, hxy, hxz, hyz, hx1, hx2, hy1, hy2, hz1, hz2⟩

private lemma pg23_k_through_nine_mem :
    ∀ k : Fin 13, k ≠ 0 → singerSet (9 - k) = true → k ∈ ([6, 8, 9] : List (Fin 13)) := by
  decide

/-- `pg23Ten` is Pappian. -/
theorem pg23Ten_isPappian : IsPappian pg23Ten := by
  intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
  obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
  have hab' : a.1 ≠ b.1 := Subtype.val_injective.ne hab
  have hac' : a.1 ≠ c.1 := Subtype.val_injective.ne hac
  have hbc' : b.1 ≠ c.1 := Subtype.val_injective.ne hbc
  have ha'b'' : a'.1 ≠ b'.1 := Subtype.val_injective.ne ha'b'
  have ha'c'' : a'.1 ≠ c'.1 := Subtype.val_injective.ne ha'c'
  have hb'c'' : b'.1 ≠ c'.1 := Subtype.val_injective.ne hb'c'
  obtain ⟨k₁, ⟨ha1, hb1⟩, _⟩ := pg23_unique_k hab'
  obtain ⟨k₂, ⟨ha'2, hb'2⟩, _⟩ := pg23_unique_k ha'b''
  have hL_eq : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
  have hL'_eq : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
  have hlineL : line a.1 b.1 = {u : PG23Pt | singerSet (u - k₁) = true} :=
    pg23_line_eq_translate hab' ha1 hb1
  have hlineL' : line a'.1 b'.1 = {u : PG23Pt | singerSet (u - k₂) = true} :=
    pg23_line_eq_translate ha'b'' ha'2 hb'2
  have hc1 : singerSet (c.1 - k₁) = true := by
    have : c.1 ∈ line a.1 b.1 := by rw [hL_eq] at hc; exact hc.1
    rwa [hlineL] at this
  have hc'2 : singerSet (c'.1 - k₂) = true := by
    have : c'.1 ∈ line a'.1 b'.1 := by rw [hL'_eq] at hc'; exact hc'.1
    rwa [hlineL'] at this
  have ho1 : singerSet (o.1 - k₁) = true := by
    have : o.1 ∈ line a.1 b.1 := by rw [hL_eq] at hoL; exact hoL
    rwa [hlineL] at this
  have ho2 : singerSet (o.1 - k₂) = true := by
    have : o.1 ∈ line a'.1 b'.1 := by rw [hL'_eq] at hoL'; exact hoL'
    rwa [hlineL'] at this
  -- Both L and L' have 4 points in pg23Ten, so k₁, k₂ ∈ [6, 8, 9] and o.1 = 9
  have hk_in : ∀ (M : Set pg23Ten) (k : Fin 13) (p q r s : pg23Ten),
      M = line p q → p.1 ≠ q.1 →
      line p.1 q.1 = {u : PG23Pt | singerSet (u - k) = true} →
      r ∈ M → s ∈ M → p ≠ r → p ≠ s → q ≠ r → q ≠ s → r ≠ s →
      k ∈ ([6, 8, 9] : List (Fin 13)) := by
    intro M k p q r s hM hpq htr hr hs hpr hps hqr hqs hrs
    have hk0 : k ≠ 0 := by
      intro hk0; subst hk0
      have h01 : line p.1 q.1 = {0, 1, 3, 9} := by
        rw [htr]; ext u; simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_insert_iff,
          Set.mem_singleton_iff]; revert u; decide
      have hp9 : p.1 = 9 := by
        have hp' : p.1 ∈ ({0, 1, 3, 9} : Set PG23Pt) := h01 ▸ refl_left p.1 q.1
        rcases hp' with h | h | h | h
        · exact absurd (h ▸ Or.inl rfl) p.2.2
        · exact absurd (h ▸ Or.inr (Or.inl rfl)) p.2.2
        · exact absurd (h ▸ Or.inr (Or.inr rfl)) p.2.2
        · exact h
      have hq9 : q.1 = 9 := by
        have hq' : q.1 ∈ ({0, 1, 3, 9} : Set PG23Pt) := h01 ▸ refl_right p.1 q.1
        rcases hq' with h | h | h | h
        · exact absurd (h ▸ Or.inl rfl) q.2.2
        · exact absurd (h ▸ Or.inr (Or.inl rfl)) q.2.2
        · exact absurd (h ▸ Or.inr (Or.inr rfl)) q.2.2
        · exact h
      exact hpq (hp9.trans hq9.symm)
    let F : Finset PG23Pt := Finset.univ.filter fun u : Fin 13 =>
      singerSet (u - k) = true ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 3
    have hmemF : ∀ u : pg23Ten, u ∈ M → u.1 ∈ F := by
      intro u hu
      have hu' : u.1 ∈ line p.1 q.1 := by rw [hM] at hu; exact hu
      rw [htr] at hu'
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hu', fun h => u.2.2 (h ▸ Or.inl rfl), fun h => u.2.2 (h ▸ Or.inr (Or.inl rfl)),
        fun h => u.2.2 (h ▸ Or.inr (Or.inr rfl))⟩
    have hge4 : 4 ≤ F.card := by
      have hsub : ({p.1, q.1, r.1, s.1} : Finset PG23Pt) ⊆ F := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact hmemF p (hM ▸ refl_left p q)
        · exact hmemF q (hM ▸ refl_right p q)
        · exact hmemF r hr
        · exact hmemF s hs
      have hcard4 : ({p.1, q.1, r.1, s.1} : Finset PG23Pt).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.val_injective.ne hrs]
        · simp [Subtype.val_injective.ne hqr, Subtype.val_injective.ne hqs]
        · simp [hpq, Subtype.val_injective.ne hpr, Subtype.val_injective.ne hps]
      exact hcard4 ▸ Finset.card_le_card hsub
    have hle4 : F.card ≤ 4 := by
      have hsub : F ⊆ Finset.univ.filter fun u : Fin 13 => singerSet (u - k) = true := by
        intro u hu
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact hu.1
      exact le_trans (Finset.card_le_card hsub) (le_of_eq (pg23_translate_card k))
    exact pg23_k_through_nine_mem k hk0 (pg23_four_mem_k_through_nine k hk0 (le_antisymm hle4 hge4))
  have hoa : a ≠ o := fun h => ha.2 (h ▸ hoL')
  have hob : b ≠ o := fun h => hb.2 (h ▸ hoL')
  have hoc : c ≠ o := fun h => hc.2 (h ▸ hoL')
  have hoa' : a' ≠ o := fun h => ha'.2 (h ▸ hoL)
  have hob' : b' ≠ o := fun h => hb'.2 (h ▸ hoL)
  have hoc' : c' ≠ o := fun h => hc'.2 (h ▸ hoL)
  have hk1_mem : k₁ ∈ ([6, 8, 9] : List (Fin 13)) :=
    hk_in L k₁ a b c o hL_eq hab' hlineL hc.1 hoL hac hoa hbc hob hoc
  have hk2_mem : k₂ ∈ ([6, 8, 9] : List (Fin 13)) :=
    hk_in L' k₂ a' b' c' o hL'_eq ha'b'' hlineL' hc'.1 hoL' ha'c' hoa' hb'c' hob' hoc'
  have hk12 : k₁ ≠ k₂ := by
    intro h; subst h
    exact ha.2 (by
      rw [hL'_eq]; change a.1 ∈ line a'.1 b'.1; rw [hlineL']; exact ha1)
  have ho9 : o.1 = 9 := by
    have h9 : ∀ k₁' ∈ ([6, 8, 9] : List (Fin 13)), ∀ k₂' ∈ ([6, 8, 9] : List (Fin 13)),
        k₁' ≠ k₂' → ∀ u : Fin 13,
        singerSet (u - k₁') = true → singerSet (u - k₂') = true → u = 9 := by decide
    exact h9 k₁ hk1_mem k₂ hk2_mem hk12 o.1 ho1 ho2
  have ha9 : a.1 ≠ 9 := ho9 ▸ Subtype.val_injective.ne hoa
  have hb9 : b.1 ≠ 9 := ho9 ▸ Subtype.val_injective.ne hob
  have hc9 : c.1 ≠ 9 := ho9 ▸ Subtype.val_injective.ne hoc
  have ha'9 : a'.1 ≠ 9 := ho9 ▸ Subtype.val_injective.ne hoa'
  have hb'9 : b'.1 ≠ 9 := ho9 ▸ Subtype.val_injective.ne hob'
  have hc'9 : c'.1 ≠ 9 := ho9 ▸ Subtype.val_injective.ne hoc'
  obtain ⟨hcol, hx9, hy9, hz9, hxy, hxz, hyz, hx1, hx2, hy1, hy2, hz1, hz2⟩ :=
    pg23_pappus_through_nine k₁ hk1_mem k₂ hk2_mem hk12
      a.1 (pg23_mem_linePts ha1 ha9) b.1 (pg23_mem_linePts hb1 hb9)
      c.1 (pg23_mem_linePts hc1 hc9) hab' hac' hbc'
      a'.1 (pg23_mem_linePts ha'2 ha'9) b'.1 (pg23_mem_linePts hb'2 hb'9)
      c'.1 (pg23_mem_linePts hc'2 hc'9) ha'b'' ha'c'' hb'c''
  set x := pg23Meet (pg23LineK a.1 b'.1) (pg23LineK a'.1 b.1)
  set y := pg23Meet (pg23LineK a.1 c'.1) (pg23LineK a'.1 c.1)
  set z := pg23Meet (pg23LineK b.1 c'.1) (pg23LineK b'.1 c.1)
  -- At most one of x, y, z can lie in pg23Horizon (else line x y = line 0 1, contradicting 9 ∉ x y)
  have hcol_line : z ∈ line x y := (pg23_mem_line_iff hxy).mpr (by
    simp only [pg23Collinear, List.any_eq_true, Bool.and_eq_true] at hcol ⊢
    obtain ⟨k, hk, ⟨h1, h2⟩, h3⟩ := hcol
    exact ⟨k, hk, ⟨h1, h3⟩, h2⟩)
  -- Characterize T in pg23Ten
  let T : Set pg23Ten := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
    (line b c' ∩ line b' c)
  have hne_cross : ∀ (u : pg23Ten) (v : pg23Ten), u ∈ L \ L' → v ∈ L' \ L → u.1 ≠ v.1 :=
    fun u v hu hv h => hu.2 (Subtype.ext h ▸ hv.1)
  have hT_mem : ∀ w : pg23Ten, w ∈ T ↔ w.1 = x ∨ w.1 = y ∨ w.1 = z := by
    intro w
    have huniq_inter : ∀ (u v u' v' : pg23Ten) (t : PG23Pt),
        u ∈ L \ L' → v ∈ L \ L' → u ≠ v → u' ∈ L' \ L → v' ∈ L' \ L →
        pg23Collinear u.1 t v'.1 = true → pg23Collinear u'.1 t v.1 = true →
        ((w ∈ line u v' ∧ w ∈ line u' v) ↔ w.1 = t) := by
      intro u v u' v' t hu hv huv hu' hv' ht1 ht2
      have h1 : t ∈ line u.1 v'.1 := (pg23_mem_line_iff (hne_cross u v' hu hv')).mpr ht1
      have h2 : t ∈ line u'.1 v.1 := (pg23_mem_line_iff (hne_cross v u' hv hu').symm).mpr ht2
      constructor
      · rintro ⟨hw1, hw2⟩
        by_contra hwt
        have hw1' : w.1 ∈ line u.1 v'.1 := hw1
        have hw2' : w.1 ∈ line u'.1 v.1 := hw2
        have hline_eq : line u.1 v'.1 = line u'.1 v.1 :=
          (line_eq_of_mem hw1' h1 hwt).symm.trans (line_eq_of_mem hw2' h2 hwt)
        have hu_in : u.1 ∈ line u'.1 v.1 := hline_eq ▸ refl_left u.1 v'.1
        have hLeq : line u'.1 v.1 = line a.1 b.1 := by
          have huL : u.1 ∈ line a.1 b.1 := by
            have := hu.1; rw [hL_eq] at this; exact this
          have hvL : v.1 ∈ line a.1 b.1 := by
            have := hv.1; rw [hL_eq] at this; exact this
          exact (line_eq_of_mem hu_in (refl_right u'.1 v.1)
            (Subtype.val_injective.ne huv)).symm.trans
            (line_eq_of_mem huL hvL (Subtype.val_injective.ne huv))
        have hu'L : u' ∈ L := by
          rw [hL_eq]; change u'.1 ∈ line a.1 b.1; rw [← hLeq]; exact refl_left u'.1 v.1
        exact hu'.2 hu'L
      · intro hwt
        change w.1 ∈ line u.1 v'.1 ∧ w.1 ∈ line u'.1 v.1
        rw [hwt]
        exact ⟨h1, h2⟩
    have h1 := huniq_inter a b a' b' x ha hb hab ha' hb' hx1 hx2
    have h2 := huniq_inter a c a' c' y ha hc hac ha' hc' hy1 hy2
    have h3 := huniq_inter b c b' c' z hb hc hbc hb' hc' hz1 hz2
    change ((w ∈ line a b' ∧ w ∈ line a' b) ∨ (w ∈ line a c' ∧ w ∈ line a' c)) ∨
      (w ∈ line b c' ∧ w ∈ line b' c) ↔ _
    rw [h1, h2, h3, or_assoc]
  -- At least two of x, y, z lie in pg23Ten
  have hrank2 : ∀ (p q : pg23Ten), p ∈ T → q ∈ T → p ≠ q → rank T = 2 := by
    intro p q hp hq hpq
    have hp_xy : p.1 ∈ line x y := by
      rcases (hT_mem p).mp hp with h | h | h
      · exact h ▸ refl_left x y
      · exact h ▸ refl_right x y
      · exact h ▸ hcol_line
    have hq_xy : q.1 ∈ line x y := by
      rcases (hT_mem q).mp hq with h | h | h
      · exact h ▸ refl_left x y
      · exact h ▸ refl_right x y
      · exact h ▸ hcol_line
    have hline_eq : line p.1 q.1 = line x y :=
      line_eq_of_mem hp_xy hq_xy (Subtype.val_injective.ne hpq)
    have hsub : T ⊆ line p q := fun w hw => by
      change w.1 ∈ line p.1 q.1; rw [hline_eq]
      rcases (hT_mem w).mp hw with h | h | h
      · exact h ▸ refl_left x y
      · exact h ▸ refl_right x y
      · exact h ▸ hcol_line
    have hle2 : rank T ≤ 2 :=
      le_trans (rank_mono hsub) (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
      ⟨p, q, hpq, rfl⟩).2)
    have hge2 : (2 : Cardinal.{0}) ≤ rank T := by
      have hpair : ({p, q} : Set pg23Ten) ⊆ T := by rintro w (rfl | rfl) <;> assumption
      have hr2 : rank ({p, q} : Set pg23Ten) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq, rfl⟩).2
      rw [← hr2]; exact rank_mono hpair
    exact le_antisymm hle2 hge2
  have hH_sub : ∀ u ∈ pg23Horizon, u ∈ line (0 : PG23Pt) 1 := by
    intro u hu
    rw [pg23_line01_eq]
    rcases hu with rfl | rfl | rfl <;> simp
  have hmem_H : ∀ u ∈ ({0, 1, 3, 9} : Set PG23Pt), u ≠ 9 → u ∈ pg23Horizon := by
    intro u hu hu9
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact absurd rfl hu9
  change rank T = 0 ∨ rank T = 2
  by_cases hxH : x ∈ pg23Horizon
  · by_cases hyH : y ∈ pg23Horizon
    · have hzH : z ∈ pg23Horizon :=
        hmem_H z (((line_eq_of_mem (hH_sub x hxH) (hH_sub y hyH) hxy).trans pg23_line01_eq) ▸
          hcol_line) hz9
      left
      have hempty : T = ∅ := by
        ext w; simp only [Set.mem_empty_iff_false, iff_false]
        intro hw
        rcases (hT_mem w).mp hw with h | h | h
        · exact w.2.2 (h ▸ hxH)
        · exact w.2.2 (h ▸ hyH)
        · exact w.2.2 (h ▸ hzH)
      rw [hempty, rank_empty]
    · by_cases hzH : z ∈ pg23Horizon
      · have hyH' : y ∈ pg23Horizon :=
          hmem_H y (((line_eq_of_mem (hH_sub x hxH) (hH_sub z hzH) hxz).trans pg23_line01_eq) ▸
            mem_line_right_of_mem hcol_line hxz) hy9
        exact absurd hyH' hyH
      · right
        exact hrank2 ⟨y, trivial, hyH⟩ ⟨z, trivial, hzH⟩
          ((hT_mem _).mpr (Or.inr (Or.inl rfl))) ((hT_mem _).mpr (Or.inr (Or.inr rfl)))
          (fun h => hyz (congrArg Subtype.val h))
  · by_cases hyH : y ∈ pg23Horizon
    · by_cases hzH : z ∈ pg23Horizon
      · have hxH' : x ∈ pg23Horizon :=
          hmem_H x (((line_eq_of_mem (hH_sub y hyH) (hH_sub z hzH) hyz).trans pg23_line01_eq) ▸
            mem_line_left_of_mem hcol_line hyz) hx9
        exact absurd hxH' hxH
      · right
        exact hrank2 ⟨x, trivial, hxH⟩ ⟨z, trivial, hzH⟩
          ((hT_mem _).mpr (Or.inl rfl)) ((hT_mem _).mpr (Or.inr (Or.inr rfl)))
          (fun h => hxz (congrArg Subtype.val h))
    · right
      exact hrank2 ⟨x, trivial, hxH⟩ ⟨y, trivial, hyH⟩
        ((hT_mem _).mpr (Or.inl rfl)) ((hT_mem _).mpr (Or.inr (Or.inl rfl)))
        (fun h => hxy (congrArg Subtype.val h))

end Counterexample10

end Liner
