import LeanGeom.Liner.Foundations

/-!
# Counterexamples and Existence Exercises (Chapters 1–2)

Concrete liner constructions (`deltaLiner`, `line3Liner`) and existence/counterexample
exercises from Chapters 1 and 2 of *Liner Geometry*.
-/

open Set Cardinal

namespace Liner

/-! ## Chapter 1 Counterexamples -/

/-- Exercise 1.1.7: Independence of `(IL)`, `(RL)`, and `(EL)`. -/
theorem axioms_independent :
    (∃ (Y : Type) (L : Y → Y → Y → Prop),
      (∀ x y, L x x y ∧ L x y y) ∧
      (∀ {a b x y}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y) ∧
      ¬ (∀ {x y}, L x y x → x = y)) ∧
    (∃ (Y : Type) (L : Y → Y → Y → Prop),
      (∀ {x y}, L x y x → x = y) ∧
      (∀ {a b x y}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y) ∧
      ¬ (∀ x y, L x x y ∧ L x y y)) ∧
    (∃ (Y : Type) (L : Y → Y → Y → Prop),
      (∀ {x y}, L x y x → x = y) ∧
      (∀ x y, L x x y ∧ L x y y) ∧
      ¬ (∀ {a b x y}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (RL) + (EL), not (IL)
    refine ⟨Fin 2, fun _ _ _ => True, fun _ _ => ⟨trivial, trivial⟩,
      fun _ _ _ => ⟨trivial, trivial⟩, fun h => ?_⟩
    exact absurd (@h 0 1 trivial) (by decide)
  · -- (IL) + (EL), not (RL)
    refine ⟨Fin 2, fun _ _ _ => False, fun h => h.elim,
      fun h _ _ => h.elim, fun h => (h 0 0).1⟩
  · -- (IL) + (RL), not (EL)
    refine ⟨Fin 3, fun x y z => y = x ∨ y = z ∨ (x = 0 ∧ y = 1 ∧ z = 2), ?_, ?_, ?_⟩
    · rintro x y (rfl | rfl | ⟨h0, _, h2⟩)
      · rfl
      · rfl
      · exact absurd (h0.symm.trans h2) (by decide)
    · intro x y
      exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · intro hEL
      have h := @hEL 0 2 1 2 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) (Or.inr (Or.inl rfl)) (by decide)
      rcases h.1 with h1 | h1 | ⟨h1, _, _⟩ <;> exact absurd h1 (by decide)

/-- Exercise 1.2.5: An infinite line-finite liner (all lines have size 2 on `ℕ`). -/
theorem exists_infinite_lineFinite :
    ∃ (Y : Type) (_ : Liner Y), Infinite Y ∧ LineFinite Y := by
  let inst : Liner ℕ :=
    { L := fun x y z => y = x ∨ y = z
      identity := by rintro x y (rfl | rfl) <;> rfl
      refl := fun _ _ => ⟨Or.inl rfl, Or.inr rfl⟩
      exchange := by
        rintro a b x y (rfl | rfl) (rfl | rfl) hne
        · exact (hne rfl).elim
        · exact ⟨Or.inl rfl, Or.inr rfl⟩
        · exact ⟨Or.inr rfl, Or.inl rfl⟩
        · exact (hne rfl).elim }
  refine ⟨ℕ, inst, inferInstance, ?_⟩
  rintro S ⟨x, y, _, rfl⟩
  have hEq : line x y = ({x, y} : Set ℕ) := by
    ext z; rfl
  rw [hEq]
  exact (Set.finite_singleton y).insert x

/-- Exercise 1.4.5: A liner containing no hyperplanes (the empty liner). -/
theorem exists_liner_no_hyperplanes :
    ∃ (Y : Type) (_ : Liner Y), ∀ A B : Set Y, ¬ IsHyperplane A B := by
  let inst : Liner Empty :=
    { L := fun x _ _ => x.elim
      identity := fun {x} _ => x.elim
      refl := fun x _ => x.elim
      exchange := fun {a} _ => a.elim }
  refine ⟨Empty, inst, fun A B h => ?_⟩
  rcases exists_of_ssubset h.2.2.1 with ⟨x, _, _⟩
  exact x.elim

/-! ## The 6-Element Pasch Liner `Δ` -/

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

/-! ## Chapter 2 Counterexamples -/

/-- Exercise 2.1.7: A 6-element liner without the 3-Exchange Property. -/
theorem exists_not_hasKExchange_three :
    ∃ (Y : Type) (_ : Liner Y), ¬ HasKExchange Y 3 := by
  let : Liner (Fin 6) := deltaLiner
  refine ⟨Fin 6, deltaLiner, fun h3 => ?_⟩
  have hcard : #({0, 1} : Set (Fin 6)) < (3 : Cardinal.{0}) := by
    calc #({0, 1} : Set (Fin 6)) ≤ #({1} : Set (Fin 6)) + 1 := Cardinal.mk_insert_le
      _ = 2 := by rw [Cardinal.mk_singleton, one_add_one_eq_two]
      _ < 3 := by exact_mod_cast Nat.lt_succ_self 2
  have h2_not : (2 : Fin 6) ∉ flatHull ({0, 1} : Set (Fin 6)) := by
    rw [flatHull_pair]
    change ¬ deltaL 0 2 1
    simp [deltaL, sameTriple, inTriple]
  have h2_in : (2 : Fin 6) ∈ flatHull (insert (3 : Fin 6) {0, 1}) := by
    have h0 : (0 : Fin 6) ∈ flatHull (insert 3 {0, 1}) := subset_flatHull _ (by simp)
    have h1 : (1 : Fin 6) ∈ flatHull (insert 3 {0, 1}) := subset_flatHull _ (by simp)
    have h3m : (3 : Fin 6) ∈ flatHull (insert 3 {0, 1}) := subset_flatHull _ (by simp)
    have h4 : (4 : Fin 6) ∈ flatHull (insert 3 {0, 1}) :=
      isFlat_flatHull _ 0 h0 3 h3m (by change deltaL 0 4 3; simp [deltaL, sameTriple, inTriple])
    have h5 : (5 : Fin 6) ∈ flatHull (insert 3 {0, 1}) :=
      isFlat_flatHull _ 1 h1 3 h3m (by change deltaL 1 5 3; simp [deltaL, sameTriple, inTriple])
    exact isFlat_flatHull _ 4 h4 5 h5 (by change deltaL 4 2 5; simp [deltaL, sameTriple, inTriple])
  have h3_in : (3 : Fin 6) ∈ flatHull (insert (2 : Fin 6) {0, 1}) :=
    h3 {0, 1} hcard 3 2 h2_in h2_not
  have hsub : insert (2 : Fin 6) ({0, 1} : Set (Fin 6)) ⊆ {0, 1, 2} := by
    rintro z (rfl | rfl | rfl) <;> simp
  have h3_012 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) :=
    flatHull_minimal delta_isFlat_012 hsub h3_in
  simp at h3_012

/-- Exercise 2.3.9: A liner `X` containing a plane `A ≠ univ` with `rank A = 3 = rank univ`. -/
theorem exists_plane_ne_univ_rank_three :
    ∃ (Y : Type) (_ : Liner Y) (A : Set Y),
      IsPlane A ∧ A ≠ Set.univ ∧ rank A = 3 ∧ rank (Set.univ : Set Y) = 3 := by
  let : Liner (Fin 6) := deltaLiner
  refine ⟨Fin 6, deltaLiner, {0, 1, 2}, ⟨delta_isFlat_012, delta_rank_012⟩, ?_,
    delta_rank_012, delta_rank_univ⟩
  intro hEq
  have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hEq ▸ trivial
  simp at h3

/-- A single-line liner on `Fin 3` (all 3 points collinear). -/
@[instance_reducible]
def line3Liner : Liner (Fin 3) where
  L x y z := x = z → y = x
  identity h := (h rfl).symm
  refl _ _ := ⟨fun _ => rfl, fun h => h.symm⟩
  exchange _ _ hne := ⟨fun h => (hne h).elim, fun h => (hne h).elim⟩

/-- Exercise 2.5.3: Two independent sets whose union is not independent. -/
theorem exists_independent_union_not_independent :
    ∃ (Y : Type) (_ : Liner Y) (A B : Set Y),
      IsIndependent A ∧ IsIndependent B ∧ ¬ IsIndependent (A ∪ B) := by
  let : Liner (Fin 3) := line3Liner
  refine ⟨Fin 3, line3Liner, {0, 1}, {2}, ?_, ?_, ?_⟩
  · intro a ha hmem
    rcases ha with rfl | rfl
    · have hsub : ({0, 1} : Set (Fin 3)) \ {0} ⊆ {1} := by
        rintro x ⟨rfl | rfl, hne⟩
        · exact (hne rfl).elim
        · rfl
      have h0 := flatHull_mono hsub hmem
      rw [flatHull_singleton] at h0; exact absurd h0 (by decide)
    · have hsub : ({0, 1} : Set (Fin 3)) \ {1} ⊆ {0} := by
        rintro x ⟨rfl | rfl, hne⟩
        · rfl
        · exact (hne rfl).elim
      have h1 := flatHull_mono hsub hmem
      rw [flatHull_singleton] at h1; exact absurd h1 (by decide)
  · intro a ha hmem
    rw [mem_singleton_iff] at ha; subst ha
    rw [sdiff_self, flatHull_empty] at hmem
    exact hmem
  · intro hind
    have h2 : (2 : Fin 3) ∈ ({0, 1} ∪ {2} : Set (Fin 3)) := Or.inr rfl
    apply hind 2 h2
    have hsub : ({0, 1} : Set (Fin 3)) ⊆ ({0, 1} ∪ {2}) \ {2} := by
      rintro x (rfl | rfl) <;> refine ⟨Or.inl (by simp), by decide⟩
    exact flatHull_mono hsub (by rw [flatHull_pair]; intro h; exact absurd h (by decide))

/-- Exercise 2.5.4 (converse is false): A subliner `Y` and `A ⊆ Y` independent in `Y`
    but not independent in `X`. -/
theorem exists_subliner_independent_not_independent :
    ∃ (X : Type) (_ : Liner X) (Y : Set X) (A : Set Y),
      IsIndependent A ∧ ¬ IsIndependent (Subtype.val '' A) := by
  let : Liner (Fin 6) := deltaLiner
  let Y : Set (Fin 6) := {0, 1, 2, 3}
  refine ⟨Fin 6, deltaLiner, Y, Set.univ, ?_, ?_⟩
  · have h45 : ∀ w : Y, w.1 ≠ 4 ∧ w.1 ≠ 5 := by
      intro w
      rcases w.2 with h | h | h | h <;> rw [h] <;> decide
    have hflat : ∀ S : Set Y, IsFlat S := by
      intro S u hu v hv z hz
      by_cases hzu : z = u
      · exact hzu ▸ hu
      by_cases hzv : z = v
      · exact hzv ▸ hv
      rcases hz with h | h | ⟨hne, htriple⟩
      · exact (hzu (Subtype.ext h)).elim
      · exact (hzv (Subtype.ext h)).elim
      · exfalso
        have hzu' : z.1 ≠ u.1 := fun h => hzu (Subtype.ext h)
        have hzv' : z.1 ≠ v.1 := fun h => hzv (Subtype.ext h)
        simp only [sameTriple, inTriple, (h45 u).1, (h45 u).2, (h45 v).1, (h45 v).2,
          (h45 z).1, (h45 z).2, or_false] at htriple
        rcases htriple with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, _, h3⟩
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            first | exact hne (h1.trans h3.symm) | exact hzu' (h2.trans h1.symm)
                  | exact hzv' (h2.trans h3.symm)
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
            first | exact hne (h1.trans h3.symm) | exact hzu' (h2.trans h1.symm)
                  | exact hzv' (h2.trans h3.symm)
        · exact hne (h1.trans h3.symm)
    intro a _ hmem
    rw [flatHull_eq_self (hflat _)] at hmem
    exact hmem.2 rfl
  · intro hInd
    have h2Y : (2 : Fin 6) ∈ Subtype.val '' (Set.univ : Set Y) :=
      ⟨⟨2, by simp [Y]⟩, trivial, rfl⟩
    apply hInd 2 h2Y
    have hsub : ({0, 1, 3} : Set (Fin 6)) ⊆ (Subtype.val '' (Set.univ : Set Y)) \ {2} := by
      rintro x (rfl | rfl | rfl)
      · exact ⟨⟨⟨0, by simp [Y]⟩, trivial, rfl⟩, by decide⟩
      · exact ⟨⟨⟨1, by simp [Y]⟩, trivial, rfl⟩, by decide⟩
      · exact ⟨⟨⟨3, by simp [Y]⟩, trivial, rfl⟩, by decide⟩
    exact flatHull_mono hsub (by rw [delta_flatHull_013]; trivial)

/-- Exercise 2.5.18: Two flats `A ⊆ B` with `rank B < rank A + relRank A B`. -/
theorem exists_flat_rank_lt_add_relRank :
    ∃ (Y : Type) (_ : Liner Y) (A B : Set Y),
      IsFlat A ∧ IsFlat B ∧ A ⊆ B ∧ rank B < rank A + relRank A B := by
  let : Liner (Fin 6) := deltaLiner
  have hne : ({0, 1, 2} : Set (Fin 6)) ≠ Set.univ := by
    intro hEq
    have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hEq ▸ trivial
    simp at h3
  have hrel : relRank ({0, 1, 2} : Set (Fin 6)) (Set.univ : Set (Fin 6)) = 1 :=
    delta_relRank_eq_one delta_isFlat_012 (by simp) (by simp) hne
  refine ⟨Fin 6, deltaLiner, {0, 1, 2}, Set.univ, delta_isFlat_012,
    fun _ _ _ _ _ _ => trivial, subset_univ _, ?_⟩
  rw [delta_rank_univ, delta_rank_012, hrel]
  exact_mod_cast Nat.lt_succ_self 3

/-- Exercise 2.5.20: A liner `X` and a flat `B` with `relRank B univ = 1` that is not a
    hyperplane in `univ`. -/
theorem exists_relRank_eq_one_not_hyperplane :
    ∃ (Y : Type) (_ : Liner Y) (B : Set Y),
      IsFlat B ∧ relRank B (Set.univ : Set Y) = 1 ∧ ¬ IsHyperplane B (Set.univ : Set Y) := by
  let : Liner (Fin 6) := deltaLiner
  have hflat01 : IsFlat ({0, 1} : Set (Fin 6)) := by
    intro a ha b hb z hz
    rcases hz with rfl | rfl | ⟨hab, h⟩
    · exact ha
    · exact hb
    · exfalso
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases h with ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩ <;> omega
  have hne : ({0, 1} : Set (Fin 6)) ≠ Set.univ := by
    intro hEq
    have h2 : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := hEq ▸ trivial
    simp at h2
  refine ⟨Fin 6, deltaLiner, {0, 1}, hflat01,
    delta_relRank_eq_one hflat01 (by simp) (by simp) hne, ?_⟩
  rintro ⟨_, _, _, hmax⟩
  have h01_sub : ({0, 1} : Set (Fin 6)) ⊆ {0, 1, 2} := by
    rintro x (rfl | rfl) <;> simp
  rcases hmax ({0, 1, 2} : Set (Fin 6)) delta_isFlat_012 h01_sub (subset_univ _) with hEq | hEq
  · have h2 : (2 : Fin 6) ∈ ({0, 1} : Set (Fin 6)) := by rw [← hEq]; simp
    simp at h2
  · have h3 : (3 : Fin 6) ∈ ({0, 1, 2} : Set (Fin 6)) := hEq ▸ trivial
    simp at h3

end Liner
