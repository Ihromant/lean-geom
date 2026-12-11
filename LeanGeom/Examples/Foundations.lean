import LeanGeom.Liner.Foundations
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Liner Models (Chapters 1–2)

Reusable concrete liner constructions from Chapters 1 and 2 of *Liner Geometry*:
- `deltaLiner` — the 6-element Pasch liner `Δ` (Example 2.1.7)
- `line3Liner` — the 3-element single-line liner
- `ratPlaneLiner` — the rational affine plane `ℚ × ℚ`
-/

open Set Cardinal

namespace Liner

/-! ## The 6-Element Pasch Liner `Δ` (Example 2.1.7) -/

/-- The 6-element Pasch liner `Δ` with 3-point lines `{0,3,4}`, `{1,3,5}`, `{2,4,5}`. -/
def deltaLines : Set (Set (Fin 6)) :=
  {{0, 3, 4}, {1, 3, 5}, {2, 4, 5}} ∪
  {{x, y} | (x : Fin 6) (y : Fin 6) (_ : x ≠ y)
    (_ : ¬ ({x, y} ⊆ ({0, 3, 4} : Set (Fin 6))))
    (_ : ¬ ({x, y} ⊆ ({1, 3, 5} : Set (Fin 6))))
    (_ : ¬ ({x, y} ⊆ ({2, 4, 5} : Set (Fin 6))))}

abbrev inTriple (a b c x : Fin 6) : Prop := x = a ∨ x = b ∨ x = c

abbrev sameTriple (x y z : Fin 6) : Prop :=
  (inTriple 0 3 4 x ∧ inTriple 0 3 4 y ∧ inTriple 0 3 4 z) ∨
  (inTriple 1 3 5 x ∧ inTriple 1 3 5 y ∧ inTriple 1 3 5 z) ∨
  (inTriple 2 4 5 x ∧ inTriple 2 4 5 y ∧ inTriple 2 4 5 z)

abbrev deltaL (x y z : Fin 6) : Prop :=
  y = x ∨ y = z ∨ (x ≠ z ∧ sameTriple x y z)

lemma sameTriple_trans {a b x y : Fin 6} (hab : a ≠ b)
    (h1 : sameTriple a x b) (h2 : sameTriple a y b) :
    sameTriple x a y ∧ sameTriple x b y := by
  rcases h1 with ⟨ha1, hx1, hb1⟩ | ⟨ha1, hx1, hb1⟩ | ⟨ha1, hx1, hb1⟩ <;>
  rcases h2 with ⟨ha2, hy2, hb2⟩ | ⟨ha2, hy2, hb2⟩ | ⟨ha2, hy2, hb2⟩
  · exact ⟨Or.inl ⟨hx1, ha1, hy2⟩, Or.inl ⟨hx1, hb1, hy2⟩⟩
  · exfalso; rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;> omega
  · exfalso; rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;> omega
  · exfalso; rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;> omega
  · exact ⟨Or.inr (Or.inl ⟨hx1, ha1, hy2⟩), Or.inr (Or.inl ⟨hx1, hb1, hy2⟩)⟩
  · exfalso; rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;> omega
  · exfalso; rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;> omega
  · exfalso; rcases ha1 with rfl | rfl | rfl <;> rcases hb1 with rfl | rfl | rfl <;> omega
  · exact ⟨Or.inr (Or.inr ⟨hx1, ha1, hy2⟩), Or.inr (Or.inr ⟨hx1, hb1, hy2⟩)⟩

@[instance_reducible]
def deltaLiner : Liner (Fin 6) where
  L := deltaL
  identity {x y} h := by
    rcases h with rfl | rfl | ⟨hne, _⟩
    · rfl
    · rfl
    · exact (hne rfl).elim
  refl x y := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange {a b x y} h1 h2 hne := by
    rcases h1 with rfl | rfl | ⟨hab, h1⟩ <;> rcases h2 with rfl | rfl | ⟨hab', h2⟩
    · exact (hne rfl).elim
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨hne, by
        rcases h2 with ⟨ha, hy, hb⟩ | ⟨ha, hy, hb⟩ | ⟨ha, hy, hb⟩
        · exact Or.inl ⟨ha, hb, hy⟩
        · exact Or.inr (Or.inl ⟨ha, hb, hy⟩)
        · exact Or.inr (Or.inr ⟨ha, hb, hy⟩)⟩)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
    · exact (hne rfl).elim
    · exact ⟨Or.inr (Or.inr ⟨hne, by
        rcases h2 with ⟨ha, hy, hb⟩ | ⟨ha, hy, hb⟩ | ⟨ha, hy, hb⟩
        · exact Or.inl ⟨hb, ha, hy⟩
        · exact Or.inr (Or.inl ⟨hb, ha, hy⟩)
        · exact Or.inr (Or.inr ⟨hb, ha, hy⟩)⟩), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hne, by
        rcases h1 with ⟨ha, hx, hb⟩ | ⟨ha, hx, hb⟩ | ⟨ha, hx, hb⟩
        · exact Or.inl ⟨hx, hb, ha⟩
        · exact Or.inr (Or.inl ⟨hx, hb, ha⟩)
        · exact Or.inr (Or.inr ⟨hx, hb, ha⟩)⟩)⟩
    · exact ⟨Or.inr (Or.inr ⟨hne, by
        rcases h1 with ⟨ha, hx, hb⟩ | ⟨ha, hx, hb⟩ | ⟨ha, hx, hb⟩
        · exact Or.inl ⟨hx, ha, hb⟩
        · exact Or.inr (Or.inl ⟨hx, ha, hb⟩)
        · exact Or.inr (Or.inr ⟨hx, ha, hb⟩)⟩), Or.inr (Or.inl rfl)⟩
    · rcases sameTriple_trans hab h1 h2 with ⟨hxa, hxb⟩
      exact ⟨Or.inr (Or.inr ⟨hne, hxa⟩), Or.inr (Or.inr ⟨hne, hxb⟩)⟩

section DeltaHelpers
local instance : Liner (Fin 6) := deltaLiner

lemma delta_isFlat_012 : IsFlat ({0, 1, 2} : Set (Fin 6)) := by
  intro a ha b hb z hz
  rcases hz with rfl | rfl | ⟨hab, h⟩
  · exact ha
  · exact hb
  · exfalso
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;> omega

lemma delta_flatHull_013 : flatHull ({0, 1, 3} : Set (Fin 6)) = Set.univ := by
  have h0 : (0 : Fin 6) ∈ flatHull ({0, 1, 3} : Set (Fin 6)) := subset_flatHull _ (by simp)
  have h1 : (1 : Fin 6) ∈ flatHull ({0, 1, 3} : Set (Fin 6)) := subset_flatHull _ (by simp)
  have h3 : (3 : Fin 6) ∈ flatHull ({0, 1, 3} : Set (Fin 6)) := subset_flatHull _ (by simp)
  have h4 : (4 : Fin 6) ∈ flatHull ({0, 1, 3} : Set (Fin 6)) :=
    isFlat_flatHull _ 0 h0 3 h3 (by change deltaL 0 4 3; simp [deltaL, sameTriple, inTriple])
  have h5 : (5 : Fin 6) ∈ flatHull ({0, 1, 3} : Set (Fin 6)) :=
    isFlat_flatHull _ 1 h1 3 h3 (by change deltaL 1 5 3; simp [deltaL, sameTriple, inTriple])
  have h2 : (2 : Fin 6) ∈ flatHull ({0, 1, 3} : Set (Fin 6)) :=
    isFlat_flatHull _ 4 h4 5 h5 (by change deltaL 4 2 5; simp [deltaL, sameTriple, inTriple])
  ext x
  simp only [mem_univ, iff_true]
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4
  | ⟨5, _⟩ => exact h5
  | ⟨_ + 6, h⟩ => omega

lemma delta_rank_012 : rank ({0, 1, 2} : Set (Fin 6)) = 3 := by
  apply le_antisymm
  · calc rank ({0, 1, 2} : Set (Fin 6)) ≤ #({0, 1, 2} : Set (Fin 6)) := rank_le_mk _
      _ ≤ #({1, 2} : Set (Fin 6)) + 1 := Cardinal.mk_insert_le
      _ ≤ (#({2} : Set (Fin 6)) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
      _ = 3 := by
        rw [Cardinal.mk_singleton, one_add_one_eq_two]
        exact_mod_cast (rfl : 2 + 1 = 3)
  · have hline01 : line (0 : Fin 6) 1 ⊆ ({0, 1, 2} : Set (Fin 6)) :=
      delta_isFlat_012 0 (by simp) 1 (by simp)
    have h2 : rank (line (0 : Fin 6) 1) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two (line (0 : Fin 6) 1)).mp ⟨0, 1, by decide, rfl⟩).2
    have hge2 : (2 : Cardinal.{0}) ≤ rank ({0, 1, 2} : Set (Fin 6)) :=
      h2 ▸ rank_mono hline01
    have hne2 : rank ({0, 1, 2} : Set (Fin 6)) ≠ 2 := by
      intro hEq
      rcases (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨delta_isFlat_012, hEq⟩ with
        ⟨u, v, _, huv⟩
      have h0 : (0 : Fin 6) ∈ line u v := by rw [← huv]; simp
      have h1 : (1 : Fin 6) ∈ line u v := by rw [← huv]; simp
      have h01 : line (0 : Fin 6) 1 = line u v := line_eq_of_mem h0 h1 (by decide)
      have h2m : (2 : Fin 6) ∈ line (0 : Fin 6) 1 := by rw [h01, ← huv]; simp
      have : deltaL 0 2 1 := h2m
      simp [deltaL, sameTriple, inTriple] at this
    have hgt2 : (2 : Cardinal.{0}) < rank ({0, 1, 2} : Set (Fin 6)) :=
      lt_of_le_of_ne hge2 hne2.symm
    have h := cardinal_add_one_le_of_lt
      (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)) hgt2
    have h21 : (2 : Cardinal.{0}) + 1 = 3 := by exact_mod_cast (rfl : 2 + 1 = 3)
    rwa [h21] at h

lemma delta_rank_univ : rank (Set.univ : Set (Fin 6)) = 3 := by
  apply le_antisymm
  · have hsub : (Set.univ : Set (Fin 6)) ⊆ flatHull ({0, 1, 3} : Set (Fin 6)) := by
      rw [delta_flatHull_013]
    calc rank (Set.univ : Set (Fin 6)) ≤ #({0, 1, 3} : Set (Fin 6)) :=
          rank_le_mk_of_subset_flatHull hsub
      _ ≤ #({1, 3} : Set (Fin 6)) + 1 := Cardinal.mk_insert_le
      _ ≤ (#({3} : Set (Fin 6)) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
      _ = 3 := by
        rw [Cardinal.mk_singleton, one_add_one_eq_two]
        exact_mod_cast (rfl : 2 + 1 = 3)
  · rw [← delta_rank_012]
    exact rank_mono (subset_univ _)

lemma delta_relRank_eq_one {B : Set (Fin 6)} (hB : IsFlat B)
    (h0 : (0 : Fin 6) ∈ B) (h1 : (1 : Fin 6) ∈ B) (hne : B ≠ Set.univ) :
    relRank B (Set.univ : Set (Fin 6)) = 1 := by
  apply le_antisymm
  · have hsub : (Set.univ : Set (Fin 6)) ⊆ flatHull (B ∪ {3}) := by
      rw [← delta_flatHull_013]
      refine flatHull_mono ?_
      rintro x (rfl | rfl | rfl)
      · exact Or.inl h0
      · exact Or.inl h1
      · exact Or.inr rfl
    calc relRank B (Set.univ : Set (Fin 6)) ≤ #({3} : Set (Fin 6)) :=
          relRank_le_mk_of_subset hsub
      _ = 1 := Cardinal.mk_singleton 3
  · rcases exists_set_mk_eq_relRank B (Set.univ : Set (Fin 6)) with ⟨C, hCsub, hCcard⟩
    rw [← hCcard]
    have hCne : C.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      subst hempty
      rw [union_empty, flatHull_eq_self hB] at hCsub
      exact hne (Subset.antisymm (subset_univ B) hCsub)
    exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hCne.to_subtype)

end DeltaHelpers

/-! ## The 3-Element Single-Line Liner -/

/-- A single-line liner on `Fin 3` (all 3 points collinear). -/
@[instance_reducible]
def line3Liner : Liner (Fin 3) where
  L x y z := x = z → y = x
  identity h := (h rfl).symm
  refl _ _ := ⟨fun _ => rfl, fun h => h.symm⟩
  exchange _ _ hne := ⟨fun h => (hne h).elim, fun h => (hne h).elim⟩

/-! ## The Rational Affine Plane `ℚ × ℚ` -/

/-- Canonical ternary line relation on `ℚ × ℚ`. -/
def ratPlaneL (p q r : ℚ × ℚ) : Prop :=
  (p = r → q = p) ∧ (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

private lemma ratPlaneL_exchange_left {a b x y : ℚ × ℚ}
    (h1 : ratPlaneL a x b) (h2 : ratPlaneL a y b) (hne : x ≠ y) :
    ratPlaneL x a y := by
  refine ⟨fun h => (hne h).elim, ?_⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hne ((h1.1 rfl).trans (h2.1 rfl).symm)
  have hdx : (b.1 - a.1) * ((a.1 - x.1) * (y.2 - x.2) - (a.2 - x.2) * (y.1 - x.1)) = 0 := by
    linear_combination (x.1 - a.1) * h2.2 - (y.1 - a.1) * h1.2
  have hdy : (b.2 - a.2) * ((a.1 - x.1) * (y.2 - x.2) - (a.2 - x.2) * (y.1 - x.1)) = 0 := by
    linear_combination (x.2 - a.2) * h2.2 - (y.2 - a.2) * h1.2
  have hzero : (a.1 - x.1) * (y.2 - x.2) - (a.2 - x.2) * (y.1 - x.1) = 0 := by
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 :=
        fun hy => hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      exact (mul_eq_zero.mp hdy).resolve_left hy
    · exact (mul_eq_zero.mp hdx).resolve_left hx
  linarith

/-- The rational affine plane `ℚ × ℚ` as a liner. -/
@[instance_reducible]
def ratPlaneLiner : Liner (ℚ × ℚ) where
  L := ratPlaneL
  identity h := (h.1 rfl).symm
  refl x y := ⟨⟨fun _ => rfl, by ring⟩, ⟨fun h => h.symm, by ring⟩⟩
  exchange {a b x y} h1 h2 hne := by
    have h1' : ratPlaneL b x a :=
      ⟨fun h => h1.1 h.symm |>.trans h.symm, by linear_combination -h1.2⟩
    have h2' : ratPlaneL b y a :=
      ⟨fun h => h2.1 h.symm |>.trans h.symm, by linear_combination -h2.2⟩
    exact ⟨ratPlaneL_exchange_left h1 h2 hne, ratPlaneL_exchange_left h1' h2' hne⟩

section RatPlaneHelpers
local instance : Liner (ℚ × ℚ) := ratPlaneLiner

lemma mem_closed_of_inter_ratPlane {C : Set (ℚ × ℚ)} (hC : IsClosed C)
    {a b c d p : ℚ × ℚ} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C)
    (hdet : (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1))
    (hp1 : (p.1 - a.1) * (b.2 - a.2) = (p.2 - a.2) * (b.1 - a.1))
    (hp2 : (p.1 - c.1) * (d.2 - c.2) = (p.2 - c.2) * (d.1 - c.1)) :
    p ∈ C := by
  have hab : a ≠ b := by
    rintro rfl; apply hdet; ring
  have hcd : c ≠ d := by
    rintro rfl; apply hdet; ring
  have hne : line a b ≠ line c d := by
    intro hEq
    have hc_ab : c ∈ line a b := hEq ▸ refl_left c d
    have hd_ab : d ∈ line a b := hEq ▸ refl_right c d
    apply hdet
    linear_combination hc_ab.2 - hd_ab.2
  exact hC a ha b hb c hc d hd hab hcd hne ⟨⟨fun h => (hab h).elim, hp1⟩,
    ⟨fun h => (hcd h).elim, hp2⟩⟩

end RatPlaneHelpers

end Liner
