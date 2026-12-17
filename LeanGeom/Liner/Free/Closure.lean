import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms.Helpers
import Mathlib.Data.Set.Card

/-!
# The Free Closure of a Liner (Chapter 9, §9.1)

Formalizes the free closure `FreeClosure X` of a liner `X`, preclosed subliners (Def 9.1.1),
universality and functoriality (Prop 9.1.2–Cor 9.1.4), 3-wide liners (Def 9.1.5–Cor 9.1.8),
automorphism group isomorphism (Thm 9.1.9), and rigidity preservation (Cor 9.1.10).
-/

universe u

namespace Liner

open scoped Cardinal

section FreeClosureDef

variable (X : Type u) [Liner X]

/-- The type of unordered pairs `{A, B}` of disjoint lines in `X`. -/
def DisjointPair : Type u :=
  {d : Set (Set X) // ∃ A B : Set X, IsLine A ∧ IsLine B ∧ A ∩ B = ∅ ∧ d = {A, B}}

/-- The free closure `X̂` of a liner `X`, obtained by adjoining a new point `p_{A,B}` for each
unordered pair `{A, B}` of disjoint lines in `X` (§9.1). -/
abbrev FreeClosure : Type u := X ⊕ DisjointPair X

end FreeClosureDef

namespace FreeClosure

variable {X : Type u} [Liner X]

/-- Construct a `DisjointPair X` from two disjoint lines `A` and `B`. -/
def mkPair {A B : Set X} (hA : IsLine A) (hB : IsLine B) (hdisj : A ∩ B = ∅) :
    DisjointPair X :=
  ⟨{A, B}, A, B, hA, hB, hdisj, rfl⟩

lemma mkPair_comm {A B : Set X} (hA : IsLine A) (hB : IsLine B) (hdisj : A ∩ B = ∅) :
    mkPair hA hB hdisj = mkPair hB hA (by rw [Set.inter_comm]; exact hdisj) :=
  Subtype.ext (Set.pair_comm A B)

lemma isLine_of_mem_pair {d : DisjointPair X} {C : Set X} (hC : C ∈ d.1) : IsLine C := by
  rcases d.2 with ⟨A, B, hA, hB, _, hd⟩
  rw [hd] at hC
  rcases hC with rfl | rfl <;> assumption

lemma eq_of_mem_pair_of_mem {d : DisjointPair X} {C₁ C₂ : Set X}
    (h₁ : C₁ ∈ d.1) (h₂ : C₂ ∈ d.1) {x : X} (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) : C₁ = C₂ := by
  rcases d.2 with ⟨A, B, _, _, hdisj, hd⟩
  rw [hd] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exact (not_mem_of_inter_eq_empty hdisj hx₁ hx₂).elim
  · exact (not_mem_of_inter_eq_empty hdisj hx₂ hx₁).elim
  · rfl

lemma eq_of_mem_inter_pairs {d₁ d₂ : DisjointPair X} (hne : d₁ ≠ d₂) {C₁ C₂ : Set X}
    (h₁₁ : C₁ ∈ d₁.1) (h₁₂ : C₁ ∈ d₂.1) (h₂₁ : C₂ ∈ d₁.1) (h₂₂ : C₂ ∈ d₂.1) : C₁ = C₂ := by
  by_contra hC
  apply hne
  apply Subtype.ext
  rcases d₁.2 with ⟨A₁, B₁, _, _, _, hd₁⟩
  rcases d₂.2 with ⟨A₂, B₂, _, _, _, hd₂⟩
  rw [hd₁] at h₁₁ h₂₁ ⊢
  rw [hd₂] at h₁₂ h₂₂ ⊢
  rcases h₁₁ with rfl | rfl <;> rcases h₂₁ with rfl | rfl
  · exact (hC rfl).elim
  · rcases h₁₂ with rfl | rfl <;> rcases h₂₂ with rfl | rfl
    · exact (hC rfl).elim
    · rfl
    · exact Set.pair_comm _ _
    · exact (hC rfl).elim
  · rcases h₁₂ with rfl | rfl <;> rcases h₂₂ with rfl | rfl
    · exact (hC rfl).elim
    · exact Set.pair_comm _ _
    · rfl
    · exact (hC rfl).elim
  · exact (hC rfl).elim

/-- The extension `Ā = A ∪ {p_{A,B} : B ∈ ℒ ∧ A ∩ B = ∅}`
    of a line `A` in `X` to `FreeClosure X`. -/
def extLine (A : Set X) : Set (FreeClosure X) :=
  (Sum.inl '' A) ∪ (Sum.inr '' {d : DisjointPair X | A ∈ d.1})

@[simp] lemma inl_mem_extLine {A : Set X} {x : X} : Sum.inl x ∈ extLine A ↔ x ∈ A := by
  simp [extLine]

@[simp] lemma inr_mem_extLine {A : Set X} {d : DisjointPair X} :
    Sum.inr d ∈ extLine A ↔ A ∈ d.1 := by
  simp [extLine]

lemma extLine_unique {A₁ A₂ : Set X} (hA₁ : IsLine A₁) (hA₂ : IsLine A₂)
    {x y : FreeClosure X} (hxy : x ≠ y)
    (hx₁ : x ∈ extLine A₁) (hy₁ : y ∈ extLine A₁)
    (hx₂ : x ∈ extLine A₂) (hy₂ : y ∈ extLine A₂) : A₁ = A₂ := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      rw [inl_mem_extLine] at hx₁ hy₁ hx₂ hy₂
      exact IsLine.eq_of_mem_two hA₁ hA₂ hx₁ hy₁ hx₂ hy₂ (fun h => hxy (congrArg Sum.inl h))
    | inr d =>
      rw [inl_mem_extLine] at hx₁ hx₂
      rw [inr_mem_extLine] at hy₁ hy₂
      exact eq_of_mem_pair_of_mem hy₁ hy₂ hx₁ hx₂
  | inr d =>
    cases y with
    | inl b =>
      rw [inr_mem_extLine] at hx₁ hx₂
      rw [inl_mem_extLine] at hy₁ hy₂
      exact eq_of_mem_pair_of_mem hx₁ hx₂ hy₁ hy₂
    | inr d' =>
      rw [inr_mem_extLine] at hx₁ hy₁ hx₂ hy₂
      exact eq_of_mem_inter_pairs (fun h => hxy (congrArg Sum.inr h)) hx₁ hy₁ hx₂ hy₂

/-- The family of lines of `FreeClosure X`: extended lines `extLine A` for `A ∈ ℒ`, plus
doubletons `{x, y}` not contained in any extended line. -/
def lineFamily (X : Type u) [Liner X] : Set (Set (FreeClosure X)) :=
  {S | (∃ A : Set X, IsLine A ∧ S = extLine A) ∨
    (∃ x y : FreeClosure X, x ≠ y ∧
      (∀ A : Set X, IsLine A → ¬ (x ∈ extLine A ∧ y ∈ extLine A)) ∧ S = {x, y})}

lemma lineFamily_ax1 (x y : FreeClosure X) (hxy : x ≠ y) :
    ∃! S, S ∈ lineFamily X ∧ x ∈ S ∧ y ∈ S := by
  by_cases h : ∃ A : Set X, IsLine A ∧ x ∈ extLine A ∧ y ∈ extLine A
  · rcases h with ⟨A, hA, hxA, hyA⟩
    refine ⟨extLine A, ⟨Or.inl ⟨A, hA, rfl⟩, hxA, hyA⟩, ?_⟩
    rintro S ⟨hS, hxS, hyS⟩
    rcases hS with ⟨B, hB, rfl⟩ | ⟨u, v, _, hno, rfl⟩
    · exact congrArg extLine (extLine_unique hB hA hxy hxS hyS hxA hyA)
    · exfalso
      rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
      · exact hxy rfl
      · exact hno A hA ⟨hxA, hyA⟩
      · exact hno A hA ⟨hyA, hxA⟩
      · exact hxy rfl
  · push Not at h
    refine ⟨{x, y}, ⟨Or.inr ⟨x, y, hxy, fun A hA ⟨hx, hy⟩ => h A hA hx hy, rfl⟩,
      Or.inl rfl, Or.inr rfl⟩, ?_⟩
    rintro S ⟨hS, hxS, hyS⟩
    rcases hS with ⟨A, hA, rfl⟩ | ⟨u, v, _, _, rfl⟩
    · exact (h A hA hxS hyS).elim
    · rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
      · exact (hxy rfl).elim
      · rfl
      · exact Set.pair_comm _ _
      · exact (hxy rfl).elim

lemma lineFamily_ax2 (S : Set (FreeClosure X)) (hS : S ∈ lineFamily X) :
    ∃ x y : FreeClosure X, x ≠ y ∧ x ∈ S ∧ y ∈ S := by
  rcases hS with ⟨A, hA, rfl⟩ | ⟨x, y, hxy, _, rfl⟩
  · rcases hA.exists_two_ne with ⟨a, ha, b, hb, hab⟩
    exact ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h),
      inl_mem_extLine.mpr ha, inl_mem_extLine.mpr hb⟩
  · exact ⟨x, y, hxy, Or.inl rfl, Or.inr rfl⟩

/-- The `Liner` instance on `FreeClosure X` (§9.1). -/
@[instance_reducible]
def instLiner : Liner (FreeClosure X) :=
  ofLineFamily (lineFamily X) lineFamily_ax1 lineFamily_ax2

local instance : Liner (FreeClosure X) := instLiner

lemma isLine_iff (S : Set (FreeClosure X)) : IsLine S ↔ S ∈ lineFamily X :=
  ofLineFamily_isLine_iff (lineFamily X) lineFamily_ax1 lineFamily_ax2 S

lemma isLine_extLine {A : Set X} (hA : IsLine A) : IsLine (extLine A) :=
  (isLine_iff _).mpr (Or.inl ⟨A, hA, rfl⟩)

lemma line_inl_inl {a b : X} (hab : a ≠ b) :
    line (Sum.inl a : FreeClosure X) (Sum.inl b) = extLine (line a b) := by
  have hL : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  exact (isLine_extLine hL).line_eq
    (inl_mem_extLine.mpr (pair_subset_line a b (Or.inl rfl)))
    (inl_mem_extLine.mpr (pair_subset_line a b (Or.inr rfl)))
    (fun h => hab (Sum.inl.inj h))

lemma inl_L_iff (a b c : X) :
    L (Sum.inl a : FreeClosure X) (Sum.inl b) (Sum.inl c) ↔ L a b c := by
  by_cases hac : a = c
  · subst hac
    constructor
    · intro h
      have := Liner.identity h
      rw [Sum.inl.inj this]
      exact refl_left b b
    · intro h
      rw [Liner.identity h]
      exact refl_left _ _
  · change Sum.inl b ∈ line (Sum.inl a : FreeClosure X) (Sum.inl c) ↔ b ∈ line a c
    rw [line_inl_inl hac, inl_mem_extLine]

/-- The canonical embedding of `X` into `FreeClosure X` as a subliner equivalence onto
`Set.range Sum.inl`. -/
noncomputable def inlEquiv (X : Type u) [Liner X] :
    LinerEquiv X (Set.range (Sum.inl : X → FreeClosure X)) where
  toFun x := ⟨Sum.inl x, x, rfl⟩
  invFun y := Classical.choose y.2
  left_inv x := Sum.inl.inj (Classical.choose_spec (⟨x, rfl⟩ : ∃ a, Sum.inl a = Sum.inl x))
  right_inv y := Subtype.ext (Classical.choose_spec y.2)
  map_L_iff := fun {x y z} => inl_L_iff x y z

lemma flatHull_inl_line {A : Set X} (hA : IsLine A) :
    flatHull (Sum.inl '' A : Set (FreeClosure X)) = extLine A := by
  apply Set.Subset.antisymm
  · refine flatHull_minimal (isFlat_of_isLine (isLine_extLine hA)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact inl_mem_extLine.mpr ha
  · rcases hA.exists_two_ne with ⟨a, ha, b, hb, hab⟩
    have hsub : ({Sum.inl a, Sum.inl b} : Set (FreeClosure X)) ⊆ Sum.inl '' A := by
      rintro _ (rfl | rfl)
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
    have h := flatHull_mono hsub
    rw [flatHull_pair, line_inl_inl hab, hA.line_eq ha hb hab] at h
    exact h

lemma isEmpty_disjointPair_iff :
    IsEmpty (DisjointPair X) ↔ ∀ A B : Set X, IsLine A → IsLine B → (A ∩ B).Nonempty := by
  constructor
  · intro hempty A B hA hB
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hempty.false (mkPair hA hB h)
  · intro hall
    refine ⟨fun d => ?_⟩
    rcases d.2 with ⟨A, B, hA, hB, hdisj, _⟩
    rcases hall A B hA hB with ⟨x, hx⟩
    rw [hdisj] at hx
    exact hx

lemma line_eq_pair_of_no_extLine {x y : FreeClosure X} (hxy : x ≠ y)
    (hno : ∀ A : Set X, IsLine A → ¬ (x ∈ extLine A ∧ y ∈ extLine A)) :
    line x y = {x, y} :=
  ((isLine_iff _).mpr (Or.inr ⟨x, y, hxy, hno, rfl⟩)).line_eq (Or.inl rfl) (Or.inr rfl) hxy

end FreeClosure

/-! ### Definition 9.1.1: Preclosed subliners -/

/-- Definition 9.1.1: A subliner `X` of a liner `Y` is *preclosed* in `Y` if for any two lines
`A, B` in `X`, their flat hulls in `Y` have a common point. -/
def IsPreclosed {Y : Type u} [Liner Y] (X : Set Y) : Prop :=
  ∀ A B : Set X, IsLine A → IsLine B →
    (flatHull (Subtype.val '' A : Set Y) ∩ flatHull (Subtype.val '' B : Set Y)).Nonempty

section FreeClosureProps

variable {X : Type u} [Liner X]

local instance : Liner (FreeClosure X) := FreeClosure.instLiner

/-- Every liner is preclosed in its free closure (§9.1). -/
lemma isPreclosed_range_inl :
    IsPreclosed (Set.range (Sum.inl : X → FreeClosure X)) := by
  intro A B hA hB
  let e := FreeClosure.inlEquiv X
  have hA' : IsLine (e.symm '' A) := (e.symm.isLine_image_iff A).mpr hA
  have hB' : IsLine (e.symm '' B) := (e.symm.isLine_image_iff B).mpr hB
  have himg : ∀ S : Set (Set.range (Sum.inl : X → FreeClosure X)),
      (Subtype.val '' S : Set (FreeClosure X)) = Sum.inl '' (e.symm '' S) := by
    intro S
    ext z
    constructor
    · rintro ⟨⟨z, hz⟩, hS, rfl⟩
      refine ⟨e.symm ⟨z, hz⟩, ⟨⟨z, hz⟩, hS, rfl⟩, ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    · rintro ⟨a, ⟨⟨z, hz⟩, hS, rfl⟩, rfl⟩
      refine ⟨⟨z, hz⟩, hS, ?_⟩
      exact (congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)).symm
  rw [himg A, himg B, FreeClosure.flatHull_inl_line hA', FreeClosure.flatHull_inl_line hB']
  by_cases hinter : (e.symm '' A ∩ e.symm '' B).Nonempty
  · rcases hinter with ⟨x, hxA, hxB⟩
    exact ⟨Sum.inl x, FreeClosure.inl_mem_extLine.mpr hxA, FreeClosure.inl_mem_extLine.mpr hxB⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    let d := FreeClosure.mkPair hA' hB' hinter
    exact ⟨Sum.inr d, FreeClosure.inr_mem_extLine.mpr (Or.inl rfl),
      FreeClosure.inr_mem_extLine.mpr (Or.inr rfl)⟩

/-- Helper: given disjoint lines `A, B` in `X` and `a, a' ∈ A`, `b, b' ∈ B`, the point
`p = p_{A,B}` and the intersection `y` of `extLine (line a b')` and `extLine (line a' b)` form
a doubleton line `{p, y}` in `FreeClosure X` disjoint from `extLine (line a b)`. -/
private lemma exists_disjoint_doubleton_in_freeClosure {A B : Set X} (hA : IsLine A) (hB : IsLine B)
    (hdisj : A ∩ B = ∅) {a a' b b' : X} (ha : a ∈ A) (ha' : a' ∈ A) (haa' : a ≠ a')
    (hb : b ∈ B) (hb' : b' ∈ B) (hbb' : b ≠ b') :
    let p : FreeClosure X := Sum.inr (FreeClosure.mkPair hA hB hdisj)
    ∃ y : FreeClosure X, p ≠ y ∧ IsLine ({p, y} : Set (FreeClosure X)) ∧
      ({p, y} : Set (FreeClosure X)) ∩ FreeClosure.extLine (line a b) = ∅ := by
  intro p
  have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisj ha (h ▸ hb)
  have hab' : a ≠ b' := fun h => not_mem_of_inter_eq_empty hdisj ha (h ▸ hb')
  have ha'b : a' ≠ b := fun h => not_mem_of_inter_eq_empty hdisj ha' (h ▸ hb)
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hLab' : IsLine (line a b') := ⟨a, b', hab', rfl⟩
  have hLa'b : IsLine (line a' b) := ⟨a', b, ha'b, rfl⟩
  have hLab'_ne_A : line a b' ≠ A := fun h =>
    not_mem_of_inter_eq_empty hdisj (h ▸ pair_subset_line a b' (Or.inr rfl)) hb'
  have hLab'_ne_B : line a b' ≠ B := fun h =>
    not_mem_of_inter_eq_empty hdisj ha (h ▸ pair_subset_line a b' (Or.inl rfl))
  have hLa'b_ne_A : line a' b ≠ A := fun h =>
    not_mem_of_inter_eq_empty hdisj (h ▸ pair_subset_line a' b (Or.inr rfl)) hb
  have hLa'b_ne_B : line a' b ≠ B := fun h =>
    not_mem_of_inter_eq_empty hdisj ha' (h ▸ pair_subset_line a' b (Or.inl rfl))
  have hLab_ne_A : line a b ≠ A := fun h =>
    not_mem_of_inter_eq_empty hdisj (h ▸ pair_subset_line a b (Or.inr rfl)) hb
  have hLab_ne_B : line a b ≠ B := fun h =>
    not_mem_of_inter_eq_empty hdisj ha (h ▸ pair_subset_line a b (Or.inl rfl))
  have hLab'_ne_Lab : line a b' ≠ line a b := by
    intro h
    have hb'_in : b' ∈ line a b := h ▸ pair_subset_line a b' (Or.inr rfl)
    exact hLab_ne_B (hLab.eq_of_mem_two hB (pair_subset_line a b (Or.inr rfl)) hb'_in hb hb' hbb')
  have hLa'b_ne_Lab : line a' b ≠ line a b := by
    intro h
    have ha'_in : a' ∈ line a b := h ▸ pair_subset_line a' b (Or.inl rfl)
    exact hLab_ne_A (hLab.eq_of_mem_two hA (pair_subset_line a b (Or.inl rfl)) ha'_in ha ha' haa')
  have hLab'_ne_La'b : line a b' ≠ line a' b := by
    intro h
    have ha'_in : a' ∈ line a b' := h ▸ pair_subset_line a' b (Or.inl rfl)
    exact hLab'_ne_A (hLab'.eq_of_mem_two hA (pair_subset_line a b' (Or.inl rfl))
      ha'_in ha ha' haa')
  have hy_ex : (FreeClosure.extLine (line a b') ∩ FreeClosure.extLine (line a' b)).Nonempty := by
    by_cases h : (line a b' ∩ line a' b).Nonempty
    · rcases h with ⟨x, hx1, hx2⟩
      exact ⟨Sum.inl x, FreeClosure.inl_mem_extLine.mpr hx1, FreeClosure.inl_mem_extLine.mpr hx2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at h
      exact ⟨Sum.inr (FreeClosure.mkPair hLab' hLa'b h),
        FreeClosure.inr_mem_extLine.mpr (Or.inl rfl),
        FreeClosure.inr_mem_extLine.mpr (Or.inr rfl)⟩
  rcases hy_ex with ⟨y, hy1, hy2⟩
  have hy_not_A : y ∉ FreeClosure.extLine A := by
    intro hyA
    cases y with
    | inl x =>
      rw [FreeClosure.inl_mem_extLine] at hy1 hy2 hyA
      have hxa : x = a := by
        by_contra hne
        exact hLab'_ne_A (hLab'.eq_of_mem_two hA (pair_subset_line a b' (Or.inl rfl)) hy1 ha hyA
          (Ne.symm hne))
      have hxa' : x = a' := by
        by_contra hne
        exact hLa'b_ne_A (hLa'b.eq_of_mem_two hA (pair_subset_line a' b (Or.inl rfl)) hy2 ha' hyA
          (Ne.symm hne))
      exact haa' (hxa.symm.trans hxa')
    | inr d =>
      rw [FreeClosure.inr_mem_extLine] at hy1 hy2 hyA
      rcases d.2 with ⟨C, D, _, _, _, hd⟩
      rw [hd] at hy1 hy2 hyA
      rcases hyA with rfl | rfl <;> rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
      all_goals first | exact hLab'_ne_A h1 | exact hLa'b_ne_A h2 |
      exact hLab'_ne_La'b (h1.trans h2.symm)
  have hy_not_B : y ∉ FreeClosure.extLine B := by
    intro hyB
    cases y with
    | inl x =>
      rw [FreeClosure.inl_mem_extLine] at hy1 hy2 hyB
      have hxb' : x = b' := by
        by_contra hne
        exact hLab'_ne_B (hLab'.eq_of_mem_two hB (pair_subset_line a b' (Or.inr rfl)) hy1 hb' hyB
          (Ne.symm hne))
      have hxb : x = b := by
        by_contra hne
        exact hLa'b_ne_B (hLa'b.eq_of_mem_two hB (pair_subset_line a' b (Or.inr rfl)) hy2 hb hyB
          (Ne.symm hne))
      exact hbb' (hxb.symm.trans hxb')
    | inr d =>
      rw [FreeClosure.inr_mem_extLine] at hy1 hy2 hyB
      rcases d.2 with ⟨C, D, _, _, _, hd⟩
      rw [hd] at hy1 hy2 hyB
      rcases hyB with rfl | rfl <;> rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
      all_goals first | exact hLab'_ne_B h1 | exact hLa'b_ne_B h2 |
      exact hLab'_ne_La'b (h1.trans h2.symm)
  have hpy : p ≠ y := by
    rintro rfl
    exact hy_not_A (FreeClosure.inr_mem_extLine.mpr (Or.inl rfl))
  have hno : ∀ C : Set X, IsLine C →
      ¬ (p ∈ FreeClosure.extLine C ∧ y ∈ FreeClosure.extLine C) := by
    rintro C _ ⟨hpC, hyC⟩
    rw [FreeClosure.inr_mem_extLine] at hpC
    rcases hpC with rfl | rfl
    · exact hy_not_A hyC
    · exact hy_not_B hyC
  have hp_not_Lab : p ∉ FreeClosure.extLine (line a b) := by
    rw [FreeClosure.inr_mem_extLine]
    rintro (h | h)
    · exact hLab_ne_A h
    · exact hLab_ne_B h
  have hy_not_Lab : y ∉ FreeClosure.extLine (line a b) := by
    intro hyLab
    cases y with
    | inl x =>
      rw [FreeClosure.inl_mem_extLine] at hy1 hy2 hyLab
      have hxa : x = a := by
        by_contra hne
        exact hLab'_ne_Lab (hLab'.eq_of_mem_two hLab (pair_subset_line a b' (Or.inl rfl)) hy1
          (pair_subset_line a b (Or.inl rfl)) hyLab (Ne.symm hne))
      have hxb : x = b := by
        by_contra hne
        exact hLa'b_ne_Lab (hLa'b.eq_of_mem_two hLab (pair_subset_line a' b (Or.inr rfl)) hy2
          (pair_subset_line a b (Or.inr rfl)) hyLab (Ne.symm hne))
      exact hab (hxa.symm.trans hxb)
    | inr d =>
      rw [FreeClosure.inr_mem_extLine] at hy1 hy2 hyLab
      rcases d.2 with ⟨C, D, _, _, _, hd⟩
      rw [hd] at hy1 hy2 hyLab
      rcases hyLab with rfl | rfl <;> rcases hy1 with h1 | h1 <;> rcases hy2 with h2 | h2
      all_goals first
        | exact hLab'_ne_Lab h1 | exact hLa'b_ne_Lab h2 | exact hLab'_ne_La'b (h1.trans h2.symm)
  refine ⟨y, hpy, (FreeClosure.isLine_iff _).mpr (Or.inr ⟨p, y, hpy, hno, rfl⟩), ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro (rfl | rfl)
  · exact hp_not_Lab
  · exact hy_not_Lab

/-- Proposition 9.1.2 (1): If `X` has disjoint lines (i.e. `X ≠ X̂`), then `X̂` also has disjoint
lines (i.e. `X̂ ≠ X̂̂`). -/
theorem nonempty_disjointPair_freeClosure (hX : Nonempty (DisjointPair X)) :
    Nonempty (DisjointPair (FreeClosure X)) := by
  rcases hX with ⟨d⟩
  rcases d.2 with ⟨A, B, hA, hB, hdisj, _⟩
  rcases hA.exists_two_ne with ⟨a, ha, a', ha', haa'⟩
  rcases hB.exists_two_ne with ⟨b, hb, b', hb', hbb'⟩
  have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisj ha (h ▸ hb)
  rcases exists_disjoint_doubleton_in_freeClosure hA hB hdisj ha ha' haa' hb hb' hbb' with
    ⟨y, _, hline, hdisj'⟩
  exact ⟨FreeClosure.mkPair hline (FreeClosure.isLine_extLine ⟨a, b, hab, rfl⟩) hdisj'⟩

/-- Proposition 9.1.2 (2): If `X` has disjoint lines, then no line `L` in `X` remains a line
in `FreeClosure (FreeClosure X)`. -/
theorem not_isLine_in_double_freeClosure (hX : Nonempty (DisjointPair X))
    {L : Set X} (hL : IsLine L) :
    ¬ @IsLine (FreeClosure (FreeClosure X)) FreeClosure.instLiner
      (Sum.inl '' (Sum.inl '' L)) := by
  let : Liner (FreeClosure (FreeClosure X)) := FreeClosure.instLiner
  intro hLZ
  rcases hL.exists_two_ne with ⟨u, hu, v, hv, huv⟩
  have hL_eq : line u v = L := hL.line_eq hu hv huv
  have hlinZ : line (Sum.inl (Sum.inl u) : FreeClosure (FreeClosure X))
      (Sum.inl (Sum.inl v)) = Sum.inl '' (Sum.inl '' L) :=
    hLZ.line_eq ⟨Sum.inl u, ⟨u, hu, rfl⟩, rfl⟩ ⟨Sum.inl v, ⟨v, hv, rfl⟩, rfl⟩
      (fun h => huv (Sum.inl.inj (Sum.inl.inj h)))
  have hL_ext : Sum.inl '' L = FreeClosure.extLine L := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact FreeClosure.inl_mem_extLine.mpr hx
    · intro w hw
      have hin : Sum.inl w ∈
          FreeClosure.extLine (line (Sum.inl u : FreeClosure X) (Sum.inl v)) := by
        rw [FreeClosure.inl_mem_extLine, FreeClosure.line_inl_inl huv, hL_eq]
        exact hw
      rw [← FreeClosure.line_inl_inl (fun h => huv (Sum.inl.inj h)), hlinZ] at hin
      rcases hin with ⟨_, ⟨x, hx, rfl⟩, h⟩
      exact Sum.inl.inj h ▸ ⟨x, hx, rfl⟩
  have hLY : IsLine (Sum.inl '' L : Set (FreeClosure X)) := by
    rw [hL_ext]; exact FreeClosure.isLine_extLine hL
  have hL_inter_X : ∀ M : Set X, IsLine M → (L ∩ M).Nonempty := by
    intro M hM
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    let d := FreeClosure.mkPair hL hM h
    have h1 : Sum.inr d ∈ FreeClosure.extLine L := FreeClosure.inr_mem_extLine.mpr (Or.inl rfl)
    rw [← hL_ext] at h1
    rcases h1 with ⟨x, _, h2⟩
    exact Sum.inl_ne_inr h2
  have hL_inter_Y : ∀ M : Set (FreeClosure X), IsLine M → ((Sum.inl '' L) ∩ M).Nonempty := by
    intro M hM
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    let d := FreeClosure.mkPair hLY hM h
    have h1 : Sum.inr d ∈ FreeClosure.extLine (Sum.inl '' L) :=
      FreeClosure.inr_mem_extLine.mpr (Or.inl rfl)
    rw [← FreeClosure.flatHull_inl_line hLY, flatHull_eq_self (isFlat_of_isLine hLZ)] at h1
    rcases h1 with ⟨y, _, h2⟩
    exact Sum.inl_ne_inr h2
  rcases hX with ⟨d₀⟩
  rcases d₀.2 with ⟨A, B, hA, hB, hdisj, _⟩
  rcases hL_inter_X A hA with ⟨a, haL, haA⟩
  rcases hL_inter_X B hB with ⟨b, hbL, hbB⟩
  have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisj haA (h ▸ hbB)
  have hL_eq' : line a b = L := hL.line_eq haL hbL hab
  rcases hA.exists_ne a with ⟨a', ha'A, ha'a⟩
  rcases hB.exists_ne b with ⟨b', hb'B, hb'b⟩
  rcases exists_disjoint_doubleton_in_freeClosure hA hB hdisj haA ha'A (Ne.symm ha'a)
    hbB hb'B (Ne.symm hb'b) with ⟨y, _, hpy_line, hpy_disj⟩
  rw [hL_eq'] at hpy_disj
  rcases hL_inter_Y _ hpy_line with ⟨z, hzL, hzpy⟩
  have hz_ext : z ∈ FreeClosure.extLine L := by
    rcases hzL with ⟨x, hx, rfl⟩
    exact FreeClosure.inl_mem_extLine.mpr hx
  exact not_mem_of_inter_eq_empty hpy_disj hzpy hz_ext

/-! ### Proposition 9.1.3 (versions 9.1.3a and 9.1.3b) -/

/-- Helper for Proposition 9.1.3: for a liner embedding `Φ : X → Y` with preclosed range, each
line `A` in `X` has `flatHull (Φ '' A)` a line in `Y`, and each `d : DisjointPair X` has a unique
common point of `flatHull (Φ '' C)` for `C ∈ d.1`. -/
private lemma preclosed_embedding_props {Y : Type u} [Liner Y] (Φ : X → Y)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_L : ∀ a b c : X, L (Φ a) (Φ b) (Φ c) ↔ L a b c)
    (hpre : IsPreclosed (Set.range Φ)) :
    (∀ {A : Set X}, IsLine A → IsLine (flatHull (Φ '' A : Set Y))) ∧
    (∀ d : DisjointPair X, ∃! y : Y, ∀ C ∈ d.1, y ∈ flatHull (Φ '' C : Set Y)) := by
  have hΦ_line : ∀ {A : Set X}, IsLine A →
      IsLine (flatHull (Φ '' A : Set Y)) ∧ ∀ {a b : X}, a ∈ A → b ∈ A → a ≠ b →
        flatHull (Φ '' A : Set Y) = line (Φ a) (Φ b) := by
    intro A hA
    rcases hA.exists_two_ne with ⟨a, ha, b, hb, hab⟩
    have hAB : flatHull (Φ '' A : Set Y) = line (Φ a) (Φ b) := by
      apply Set.Subset.antisymm
      · refine flatHull_minimal (isFlat_line (Φ a) (Φ b)) ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [← hA.line_eq ha hb hab] at hx
        exact (hΦ_L a x b).mpr hx
      · rw [← flatHull_pair]
        refine flatHull_mono ?_
        rintro _ (rfl | rfl)
        · exact ⟨a, ha, rfl⟩
        · exact ⟨b, hb, rfl⟩
    refine ⟨⟨Φ a, Φ b, fun h => hab (hΦ_inj h), hAB⟩, ?_⟩
    intro u v hu hv huv
    have hL : IsLine (flatHull (Φ '' A : Set Y)) := ⟨Φ a, Φ b, fun h => hab (hΦ_inj h), hAB⟩
    exact (hL.line_eq (subset_flatHull _ ⟨u, hu, rfl⟩) (subset_flatHull _ ⟨v, hv, rfl⟩)
      (fun h => huv (hΦ_inj h))).symm
  refine ⟨fun hA => (hΦ_line hA).1, fun d => ?_⟩
  rcases d.2 with ⟨A, B, hA, hB, hdisj, hd⟩
  let A' : Set (Set.range Φ) := (Subtype.val : Set.range Φ → Y) ⁻¹' (Φ '' A)
  let B' : Set (Set.range Φ) := (Subtype.val : Set.range Φ → Y) ⁻¹' (Φ '' B)
  have hA'_img : Subtype.val '' A' = Φ '' A := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, A']
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, x, hx, rfl⟩
  have hB'_img : Subtype.val '' B' = Φ '' B := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, B']
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, x, hx, rfl⟩
  have hA'_line : IsLine A' := by
    rcases hA.exists_two_ne with ⟨a, ha, a', ha', haa'⟩
    refine ⟨⟨Φ a, a, rfl⟩, ⟨Φ a', a', rfl⟩, fun h => haa' (hΦ_inj (congrArg Subtype.val h)), ?_⟩
    ext ⟨y, x, rfl⟩
    simp only [A', Set.mem_preimage, Set.mem_image, hΦ_inj.eq_iff, exists_eq_right]
    change x ∈ A ↔ L (Φ a) (Φ x) (Φ a')
    rw [hΦ_L, ← hA.line_eq ha ha' haa']
    rfl
  have hB'_line : IsLine B' := by
    rcases hB.exists_two_ne with ⟨b, hb, b', hb', hbb'⟩
    refine ⟨⟨Φ b, b, rfl⟩, ⟨Φ b', b', rfl⟩, fun h => hbb' (hΦ_inj (congrArg Subtype.val h)), ?_⟩
    ext ⟨y, x, rfl⟩
    simp only [B', Set.mem_preimage, Set.mem_image, hΦ_inj.eq_iff, exists_eq_right]
    change x ∈ B ↔ L (Φ b) (Φ x) (Φ b')
    rw [hΦ_L, ← hB.line_eq hb hb' hbb']
    rfl
  have hinter := hpre A' B' hA'_line hB'_line
  rw [hA'_img, hB'_img] at hinter
  rcases hinter with ⟨y, hyA, hyB⟩
  have hne_lines : flatHull (Φ '' A : Set Y) ≠ flatHull (Φ '' B : Set Y) := by
    intro heq
    rcases hA.exists_two_ne with ⟨a, ha, _, _, _⟩
    rcases hB.exists_two_ne with ⟨b, hb, b', hb', hbb'⟩
    have ha_in : Φ a ∈ flatHull (Φ '' B : Set Y) := heq ▸ subset_flatHull _ ⟨a, ha, rfl⟩
    rw [(hΦ_line hB).2 hb hb' hbb'] at ha_in
    have haB : a ∈ B := by
      rw [← hB.line_eq hb hb' hbb']
      exact (hΦ_L b a b').mp ha_in
    exact not_mem_of_inter_eq_empty hdisj ha haB
  refine ⟨y, ?_, ?_⟩
  · intro C hC
    rw [hd] at hC
    rcases hC with rfl | rfl <;> assumption
  · intro y' hy'
    have hy'A : y' ∈ flatHull (Φ '' A : Set Y) := hy' A (hd ▸ Or.inl rfl)
    have hy'B : y' ∈ flatHull (Φ '' B : Set Y) := hy' B (hd ▸ Or.inr rfl)
    by_contra hne
    exact hne_lines ((hΦ_line hA).1.eq_of_mem_two (hΦ_line hB).1 hyA hy'A hyB hy'B (Ne.symm hne))

/-- Proposition 9.1.3b: For any liner embedding `Φ : X → Y` with preclosed range, there exists a
unique function `f : FreeClosure X → Y` extending `Φ` such that `f` maps every extended line
`extLine A` into `flatHull (Φ '' A)`. Moreover, `f` preserves collinearity of points with
distinct endpoints (`L x y z → f x ≠ f z → L (f x) (f y) (f z)`). -/
theorem existsUnique_extLine_map_freeClosure {Y : Type u} [Liner Y] (Φ : X → Y)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_L : ∀ a b c : X, L (Φ a) (Φ b) (Φ c) ↔ L a b c)
    (hpre : IsPreclosed (Set.range Φ)) :
    ∃! f : FreeClosure X → Y, (∀ x : X, f (Sum.inl x) = Φ x) ∧
      (∀ A : Set X, IsLine A → ∀ z ∈ FreeClosure.extLine A, f z ∈ flatHull (Φ '' A : Set Y)) ∧
      (∀ x y z : FreeClosure X, L x y z → f x ≠ f z → L (f x) (f y) (f z)) := by
  have ⟨hΦ_line, huniq_pt⟩ := preclosed_embedding_props Φ hΦ_inj hΦ_L hpre
  let f : FreeClosure X → Y := fun z =>
    match z with
    | Sum.inl x => Φ x
    | Sum.inr d => Classical.choose (huniq_pt d)
  have hf_ext : ∀ A : Set X, IsLine A → ∀ z ∈ FreeClosure.extLine A,
      f z ∈ flatHull (Φ '' A : Set Y) := by
    intro A _ z hz
    cases z with
    | inl x =>
      rw [FreeClosure.inl_mem_extLine] at hz
      exact subset_flatHull _ ⟨x, hz, rfl⟩
    | inr d =>
      rw [FreeClosure.inr_mem_extLine] at hz
      exact (Classical.choose_spec (huniq_pt d)).1 A hz
  refine ⟨f, ⟨fun _ => rfl, hf_ext, ?_⟩, ?_⟩
  · intro x y z hxyz hfxz
    have hxz : x ≠ z := fun h => hfxz (congrArg f h)
    have hline : IsLine (line x z) := ⟨x, z, hxz, rfl⟩
    rw [FreeClosure.isLine_iff] at hline
    rcases hline with ⟨A, hA, hAeq⟩ | ⟨u, v, _, _, huveq⟩
    · have hfx := hf_ext A hA x (hAeq ▸ pair_subset_line x z (Or.inl rfl))
      have hfy := hf_ext A hA y (hAeq ▸ hxyz)
      have hfz := hf_ext A hA z (hAeq ▸ pair_subset_line x z (Or.inr rfl))
      rw [← (hΦ_line hA).line_eq hfx hfz hfxz] at hfy
      exact hfy
    · have hyuv : y ∈ ({u, v} : Set (FreeClosure X)) := huveq ▸ hxyz
      have hxuv : x ∈ ({u, v} : Set (FreeClosure X)) := huveq ▸ pair_subset_line x z (Or.inl rfl)
      have hzuv : z ∈ ({u, v} : Set (FreeClosure X)) := huveq ▸ pair_subset_line x z (Or.inr rfl)
      rcases hxuv with rfl | rfl <;> rcases hzuv with rfl | rfl
      · exact (hxz rfl).elim
      · rcases hyuv with rfl | rfl
        · exact refl_left _ _
        · exact refl_right _ _
      · rcases hyuv with rfl | rfl
        · exact refl_right _ _
        · exact refl_left _ _
      · exact (hxz rfl).elim
  · rintro g ⟨hg_inl, hg_ext, _⟩
    funext z
    cases z with
    | inl x => exact hg_inl x
    | inr d =>
      exact (Classical.choose_spec (huniq_pt d)).2 (g (Sum.inr d)) (fun C hC =>
        hg_ext C (FreeClosure.isLine_of_mem_pair hC) (Sum.inr d)
          (FreeClosure.inr_mem_extLine.mpr hC))

/-- Proposition 9.1.3a (uniqueness): Any `LinerHom (FreeClosure X) Y` extending a liner embedding
`Φ : X → Y` with preclosed range is unique. -/
theorem linerHom_freeClosure_unique {Y : Type u} [Liner Y] (Φ : X → Y)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_L : ∀ a b c : X, L (Φ a) (Φ b) (Φ c) ↔ L a b c)
    (hpre : IsPreclosed (Set.range Φ))
    {Ψ₁ Ψ₂ : LinerHom (FreeClosure X) Y}
    (h₁ : ∀ x : X, Ψ₁.toFun (Sum.inl x) = Φ x)
    (h₂ : ∀ x : X, Ψ₂.toFun (Sum.inl x) = Φ x) : Ψ₁ = Ψ₂ := by
  have ⟨hΦ_line, huniq_pt⟩ := preclosed_embedding_props Φ hΦ_inj hΦ_L hpre
  have hmem : ∀ (Ψ : LinerHom (FreeClosure X) Y), (∀ x, Ψ.toFun (Sum.inl x) = Φ x) →
      ∀ (d : DisjointPair X) (C : Set X), C ∈ d.1 →
        Ψ.toFun (Sum.inr d) ∈ flatHull (Φ '' C : Set Y) := by
    intro Ψ hΨ d C hC
    have hCL : IsLine C := FreeClosure.isLine_of_mem_pair hC
    rcases hCL.exists_two_ne with ⟨a, ha, b, hb, hab⟩
    have hLab : L (Sum.inl a : FreeClosure X) (Sum.inr d) (Sum.inl b) := by
      change Sum.inr d ∈ line (Sum.inl a : FreeClosure X) (Sum.inl b)
      rw [FreeClosure.line_inl_inl hab, hCL.line_eq ha hb hab, FreeClosure.inr_mem_extLine]
      exact hC
    have hY := Ψ.map_L hLab
    rw [hΨ a, hΨ b] at hY
    have hline_eq : line (Φ a) (Φ b) = flatHull (Φ '' C : Set Y) :=
      (hΦ_line hCL).line_eq (subset_flatHull _ ⟨a, ha, rfl⟩) (subset_flatHull _ ⟨b, hb, rfl⟩)
        (fun h => hab (hΦ_inj h))
    rw [← hline_eq]
    exact hY
  cases Ψ₁ with | mk f₁ hf₁ =>
  cases Ψ₂ with | mk f₂ hf₂ =>
  congr
  funext z
  cases z with
  | inl x => exact (h₁ x).trans (h₂ x).symm
  | inr d =>
    have h1 := (Classical.choose_spec (huniq_pt d)).2 (f₁ (Sum.inr d)) (hmem ⟨f₁, hf₁⟩ h₁ d)
    have h2 := (Classical.choose_spec (huniq_pt d)).2 (f₂ (Sum.inr d)) (hmem ⟨f₂, hf₂⟩ h₂ d)
    exact h1.trans h2.symm

/-- Proposition 9.1.3a (existence and uniqueness): Under the non-collapsing hypothesis (no two
distinct pairs `d₁, d₂` sharing a line `A` map to the same point in `Y`, and no new point maps
onto `Φ '' A`), there exists a unique `LinerHom (FreeClosure X) Y` extending `Φ`. -/
theorem existsUnique_linerHom_freeClosure {Y : Type u} [Liner Y] (Φ : X → Y)
    (hΦ_inj : Function.Injective Φ)
    (hΦ_L : ∀ a b c : X, L (Φ a) (Φ b) (Φ c) ↔ L a b c)
    (hpre : IsPreclosed (Set.range Φ))
    (hnoncoll : ∀ {A : Set X}, IsLine A → ∀ {x z : FreeClosure X},
      x ∈ FreeClosure.extLine A → z ∈ FreeClosure.extLine A → x ≠ z →
      (Classical.choose (existsUnique_extLine_map_freeClosure Φ hΦ_inj hΦ_L hpre)) x ≠
      (Classical.choose (existsUnique_extLine_map_freeClosure Φ hΦ_inj hΦ_L hpre)) z) :
    ∃! Ψ : LinerHom (FreeClosure X) Y, ∀ x : X, Ψ.toFun (Sum.inl x) = Φ x := by
  let f := Classical.choose (existsUnique_extLine_map_freeClosure Φ hΦ_inj hΦ_L hpre)
  have hf := (Classical.choose_spec (existsUnique_extLine_map_freeClosure Φ hΦ_inj hΦ_L hpre)).1
  refine ⟨⟨f, ?_⟩, hf.1, ?_⟩
  · intro x y z hxyz
    by_cases hxz : x = z
    · subst hxz
      rw [Liner.identity hxyz]
      exact refl_left _ _
    · have hline : IsLine (line x z) := ⟨x, z, hxz, rfl⟩
      rw [FreeClosure.isLine_iff] at hline
      rcases hline with ⟨A, hA, hAeq⟩ | ⟨u, v, _, _, huveq⟩
      · exact hf.2.2 x y z hxyz (hnoncoll hA (hAeq ▸ pair_subset_line x z (Or.inl rfl))
          (hAeq ▸ pair_subset_line x z (Or.inr rfl)) hxz)
      · have hyuv : y ∈ ({u, v} : Set (FreeClosure X)) := huveq ▸ hxyz
        have hxuv : x ∈ ({u, v} : Set (FreeClosure X)) := huveq ▸ pair_subset_line x z (Or.inl rfl)
        have hzuv : z ∈ ({u, v} : Set (FreeClosure X)) := huveq ▸ pair_subset_line x z (Or.inr rfl)
        rcases hxuv with rfl | rfl <;> rcases hzuv with rfl | rfl
        · exact (hxz rfl).elim
        · rcases hyuv with rfl | rfl
          · exact refl_left _ _
          · exact refl_right _ _
        · rcases hyuv with rfl | rfl
          · exact refl_right _ _
          · exact refl_left _ _
        · exact (hxz rfl).elim
  · intro Ψ hΨ
    exact linerHom_freeClosure_unique Φ hΦ_inj hΦ_L hpre hΨ hf.1

/-! ### Corollary 9.1.4: Functoriality on isomorphisms -/

/-- Map a `DisjointPair X` along a `LinerEquiv X Y`. -/
def FreeClosure.mapPair {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (d : DisjointPair X) :
    DisjointPair Y :=
  ⟨(fun S => e '' S) '' d.1, by
    rcases d.2 with ⟨A, B, hA, hB, hdisj, hd⟩
    refine ⟨e '' A, e '' B, (e.isLine_image_iff A).mpr hA, (e.isLine_image_iff B).mpr hB, ?_, ?_⟩
    · rw [← Set.image_inter e.injective, hdisj, Set.image_empty]
    · rw [hd, Set.image_pair]⟩

private lemma symm_image_image {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (T : Set X) :
    e.symm '' (e '' T) = T := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change e.invFun (e.toFun y) ∈ T
    rwa [e.left_inv]
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.left_inv x⟩

lemma FreeClosure.mem_mapPair_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y)
    (d : DisjointPair X) (S : Set Y) :
    S ∈ (FreeClosure.mapPair e d).1 ↔ e.symm '' S ∈ d.1 := by
  simp only [FreeClosure.mapPair, Set.mem_image]
  constructor
  · rintro ⟨T, hT, rfl⟩
    rw [symm_image_image]
    exact hT
  · intro h
    refine ⟨e.symm '' S, h, ?_⟩
    exact e.image_symm_image S

/-- The canonical extension of a liner isomorphism `e : LinerEquiv X Y` to
`LinerEquiv (FreeClosure X) (FreeClosure Y)`. -/
def FreeClosure.mapEquiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    LinerEquiv (FreeClosure X) (FreeClosure Y) where
  toFun := Sum.map e (FreeClosure.mapPair e)
  invFun := Sum.map e.symm (FreeClosure.mapPair e.symm)
  left_inv z := by
    cases z with
    | inl x => exact congrArg Sum.inl (e.left_inv x)
    | inr d =>
      apply congrArg Sum.inr
      apply Subtype.ext
      ext S
      simp only [FreeClosure.mapPair, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        rwa [symm_image_image]
      · intro hS
        exact ⟨e '' S, ⟨S, hS, rfl⟩, symm_image_image e S⟩
  right_inv z := by
    cases z with
    | inl y => exact congrArg Sum.inl (e.right_inv y)
    | inr d =>
      apply congrArg Sum.inr
      apply Subtype.ext
      ext S
      simp only [FreeClosure.mapPair, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        have : e '' (e.symm '' T) = T := e.image_symm_image T
        rwa [this]
      · intro hS
        refine ⟨e.symm '' S, ⟨S, hS, rfl⟩, e.image_symm_image S⟩
  map_L_iff := by
    let f : FreeClosure X ≃ FreeClosure Y :=
      { toFun := Sum.map e (FreeClosure.mapPair e)
        invFun := Sum.map e.symm (FreeClosure.mapPair e.symm)
        left_inv := fun z => by
          cases z with
          | inl x => exact congrArg Sum.inl (e.left_inv x)
          | inr d =>
            apply congrArg Sum.inr; apply Subtype.ext; ext S
            simp only [FreeClosure.mapPair, Set.mem_image]
            constructor
            · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩; rwa [symm_image_image]
            · intro hS; exact ⟨e '' S, ⟨S, hS, rfl⟩, symm_image_image e S⟩
        right_inv := fun z => by
          cases z with
          | inl y => exact congrArg Sum.inl (e.right_inv y)
          | inr d =>
            apply congrArg Sum.inr; apply Subtype.ext; ext S
            simp only [FreeClosure.mapPair, Set.mem_image]
            constructor
            · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩; rwa [e.image_symm_image]
            · intro hS; exact ⟨e.symm '' S, ⟨S, hS, rfl⟩, e.image_symm_image S⟩ }
    have hmem_ext : ∀ (A : Set X) (z : FreeClosure X),
        f z ∈ FreeClosure.extLine (e '' A) ↔ z ∈ FreeClosure.extLine A := by
      intro A z
      cases z with
      | inl x =>
        change Sum.inl (e x) ∈ FreeClosure.extLine (e '' A) ↔ Sum.inl x ∈ FreeClosure.extLine A
        rw [FreeClosure.inl_mem_extLine, FreeClosure.inl_mem_extLine, e.injective.mem_set_image]
      | inr d =>
        change Sum.inr (FreeClosure.mapPair e d) ∈ FreeClosure.extLine (e '' A) ↔
          Sum.inr d ∈ FreeClosure.extLine A
        rw [FreeClosure.inr_mem_extLine, FreeClosure.inr_mem_extLine,
          FreeClosure.mem_mapPair_iff]
        rw [symm_image_image]
    have himg_ext : ∀ (A : Set X), f '' FreeClosure.extLine A = FreeClosure.extLine (e '' A) := by
      intro A
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmem_ext A z).mpr hz
      · intro hw
        refine ⟨f.symm w, (hmem_ext A (f.symm w)).mp ?_, f.apply_symm_apply w⟩
        rwa [f.apply_symm_apply]
    have hlines : ∀ S : Set (FreeClosure X), IsLine S → IsLine (f '' S) := by
      intro S hS
      rw [FreeClosure.isLine_iff] at hS ⊢
      rcases hS with ⟨A, hA, rfl⟩ | ⟨x, y, hxy, hno, rfl⟩
      · left
        exact ⟨e '' A, (e.isLine_image_iff A).mpr hA, himg_ext A⟩
      · right
        refine ⟨f x, f y, fun h => hxy (f.injective h), ?_, Set.image_pair f x y⟩
        intro B hB ⟨hfx, hfy⟩
        have hB' : IsLine (e.symm '' B) := (e.symm.isLine_image_iff B).mpr hB
        rw [← e.image_symm_image B] at hfx hfy
        exact hno (e.symm '' B) hB' ⟨(hmem_ext _ x).mp hfx, (hmem_ext _ y).mp hfy⟩
    have hiff : ∀ x y z : FreeClosure X, L (f x) (f y) (f z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective f.bijective).out 3 2).mp hlines
    exact fun {x y z} => hiff x y z

/-- Corollary 9.1.4: For every isomorphism `e : LinerEquiv X Y`, there exists a unique isomorphism
`E : LinerEquiv (FreeClosure X) (FreeClosure Y)` extending `e`. -/
theorem existsUnique_linerEquiv_freeClosure {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    ∃! E : LinerEquiv (FreeClosure X) (FreeClosure Y),
      ∀ x : X, E (Sum.inl x) = Sum.inl (e x) := by
  refine ⟨FreeClosure.mapEquiv e, fun _ => rfl, ?_⟩
  intro E hE
  have hΦ_inj : Function.Injective (fun x : X => (Sum.inl (e x) : FreeClosure Y)) :=
    Sum.inl_injective.comp e.injective
  have hΦ_L : ∀ a b c : X,
      L (Sum.inl (e a) : FreeClosure Y) (Sum.inl (e b)) (Sum.inl (e c)) ↔ L a b c := fun a b c =>
    (FreeClosure.inl_L_iff (e a) (e b) (e c)).trans e.map_L_iff
  have hrange : Set.range (fun x : X => (Sum.inl (e x) : FreeClosure Y)) =
      Set.range (Sum.inl : Y → FreeClosure Y) := by
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨e x, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨e.symm y, congrArg Sum.inl (e.apply_symm_apply y)⟩
  have hpre : IsPreclosed (Set.range (fun x : X => (Sum.inl (e x) : FreeClosure Y))) := by
    rw [hrange]; exact isPreclosed_range_inl
  let Ψ₁ : LinerHom (FreeClosure X) (FreeClosure Y) := ⟨E, fun h => E.map_L_iff.mpr h⟩
  let Ψ₂ : LinerHom (FreeClosure X) (FreeClosure Y) :=
    ⟨FreeClosure.mapEquiv e, fun h => (FreeClosure.mapEquiv e).map_L_iff.mpr h⟩
  have heq := linerHom_freeClosure_unique (fun x => Sum.inl (e x)) hΦ_inj hΦ_L hpre hE
    (fun _ => rfl) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
  cases E with | mk eE heE =>
  congr
  exact Equiv.ext (congrFun (congrArg LinerHom.toFun heq))

/-! ### Definition 9.1.5–Corollary 9.1.10: 3-wide liners and rigidity -/

/-- Definition 9.1.5: A liner `X` is *3-wide* if every point `x ∈ X` lies on three distinct lines
each of cardinality at least `3`. -/
def IsThreeWide (X : Type u) [Liner X] : Prop :=
  ∀ x : X, ∃ A B C : Set X, IsLine A ∧ IsLine B ∧ IsLine C ∧
    A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ x ∈ A ∧ x ∈ B ∧ x ∈ C ∧
    (3 : Cardinal.{u}) ≤ #A ∧ (3 : Cardinal.{u}) ≤ #B ∧ (3 : Cardinal.{u}) ≤ #C

/-- Exercise 9.1.6: Every 3-long liner of rank at least `3` is 3-wide. -/
theorem isThreeWide_of_isLong_three_of_three_le_rank (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : IsThreeWide X := by
  intro x
  rcases exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hrk with
    ⟨L, hL, _, p, _, hpL⟩
  by_cases hxL : x ∈ L
  · rcases hL.exists_ne x with ⟨a, haL, hax⟩
    have hap : a ≠ p := fun h => hpL (h ▸ haL)
    have hxp : x ≠ p := fun h => hpL (h ▸ hxL)
    rcases h3.exists_third_point hap with ⟨q, hqap, hqa, hqp⟩
    have hqL : q ∉ L := by
      intro hqL
      have h1 : line a p = L := (IsLine.eq_of_mem_two ⟨a, p, hap, rfl⟩ hL
        (pair_subset_line a p (Or.inl rfl)) hqap haL hqL (Ne.symm hqa))
      exact hpL (h1 ▸ pair_subset_line a p (Or.inr rfl))
    have hxq : x ≠ q := fun h => hqL (h ▸ hxL)
    have hqxp : q ∉ line x p := by
      intro hqxp
      have h1 : line a p = line x p := IsLine.eq_of_mem_two ⟨a, p, hap, rfl⟩ ⟨x, p, hxp, rfl⟩
        hqap (pair_subset_line a p (Or.inr rfl)) hqxp (pair_subset_line x p (Or.inr rfl)) hqp
      have ha_xp : a ∈ line x p := h1 ▸ pair_subset_line a p (Or.inl rfl)
      have h2 : L = line x p := hL.eq_of_mem_two ⟨x, p, hxp, rfl⟩ hxL haL
        (pair_subset_line x p (Or.inl rfl)) ha_xp (Ne.symm hax)
      exact hpL (h2 ▸ pair_subset_line x p (Or.inr rfl))
    have hLxp : IsLine (line x p) := ⟨x, p, hxp, rfl⟩
    have hLxq : IsLine (line x q) := ⟨x, q, hxq, rfl⟩
    refine ⟨L, line x p, line x q, hL, hLxp, hLxq, ?_, ?_, ?_,
      hxL, pair_subset_line x p (Or.inl rfl), pair_subset_line x q (Or.inl rfl),
      h3 L hL, h3 _ hLxp, h3 _ hLxq⟩
    · intro h; exact hpL (h ▸ pair_subset_line x p (Or.inr rfl))
    · intro h; exact hqL (h ▸ pair_subset_line x q (Or.inr rfl))
    · intro h; exact hqxp (h ▸ pair_subset_line x q (Or.inr rfl))
  · rcases hL.exists_two_ne with ⟨a, haL, b, hbL, hab⟩
    have hLab : line a b = L := hL.line_eq haL hbL hab
    rcases h3.exists_third_point hab with ⟨c, hcL, hca, hcb⟩
    rw [hLab] at hcL
    have hxa : x ≠ a := fun h => hxL (h ▸ haL)
    have hxb : x ≠ b := fun h => hxL (h ▸ hbL)
    have hxc : x ≠ c := fun h => hxL (h ▸ hcL)
    have hLa : IsLine (line x a) := ⟨x, a, hxa, rfl⟩
    have hLb : IsLine (line x b) := ⟨x, b, hxb, rfl⟩
    have hLc : IsLine (line x c) := ⟨x, c, hxc, rfl⟩
    refine ⟨line x a, line x b, line x c, hLa, hLb, hLc, ?_, ?_, ?_,
      pair_subset_line x a (Or.inl rfl), pair_subset_line x b (Or.inl rfl),
      pair_subset_line x c (Or.inl rfl), h3 _ hLa, h3 _ hLb, h3 _ hLc⟩
    · intro h
      have hb_in : b ∈ line x a := h ▸ pair_subset_line x b (Or.inr rfl)
      have h1 : line x a = L := hLa.eq_of_mem_two hL (pair_subset_line x a (Or.inr rfl)) hb_in
        haL hbL hab
      exact hxL (h1 ▸ pair_subset_line x a (Or.inl rfl))
    · intro h
      have hc_in : c ∈ line x a := h ▸ pair_subset_line x c (Or.inr rfl)
      have h1 : line x a = L := hLa.eq_of_mem_two hL (pair_subset_line x a (Or.inr rfl)) hc_in
        haL hcL (Ne.symm hca)
      exact hxL (h1 ▸ pair_subset_line x a (Or.inl rfl))
    · intro h
      have hc_in : c ∈ line x b := h ▸ pair_subset_line x c (Or.inr rfl)
      have h1 : line x b = L := hLb.eq_of_mem_two hL (pair_subset_line x b (Or.inr rfl)) hc_in
        hbL hcL (Ne.symm hcb)
      exact hxL (h1 ▸ pair_subset_line x b (Or.inl rfl))

/-- Proposition 9.1.7: Any 3-wide subliner `S` of `FreeClosure X` is contained in `X`
(i.e. `Set.range Sum.inl`). -/
theorem subset_range_inl_of_isThreeWide {S : Set (FreeClosure X)} (hS : IsThreeWide S) :
    S ⊆ Set.range (Sum.inl : X → FreeClosure X) := by
  intro s hs
  cases s with
  | inl x => exact ⟨x, rfl⟩
  | inr d =>
    exfalso
    rcases hS ⟨Sum.inr d, hs⟩ with ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, h12, h13, h23,
      hs₁, hs₂, hs₃, hm₁, hm₂, hm₃⟩
    have ambient : ∀ A : Set S, IsLine A → ⟨Sum.inr d, hs⟩ ∈ A → (3 : Cardinal.{u}) ≤ #A →
        ∃ M : Set X, M ∈ d.1 ∧ Subtype.val '' A ⊆ FreeClosure.extLine M := by
      intro A hA hsA h3A
      rcases hA.exists_two_ne with ⟨u, hu, v, hv, huv⟩
      have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
      have hL : IsLine (line u.1 v.1) := ⟨u.1, v.1, huv', rfl⟩
      have hsub : Subtype.val '' A ⊆ line u.1 v.1 := by
        rintro _ ⟨w, hw, rfl⟩
        rw [← hA.line_eq hu hv huv] at hw
        exact hw
      have h3L : (3 : Cardinal.{u}) ≤ #(line u.1 v.1) := by
        calc (3 : Cardinal.{u}) ≤ #A := h3A
          _ = #(Subtype.val '' A : Set (FreeClosure X)) :=
              (Cardinal.mk_image_eq Subtype.val_injective).symm
          _ ≤ #(line u.1 v.1) := Cardinal.mk_le_mk_of_subset hsub
      rw [FreeClosure.isLine_iff] at hL
      rcases hL with ⟨M, hM, hMeq⟩ | ⟨x, y, _, _, hxy⟩
      · have hdM : Sum.inr d ∈ FreeClosure.extLine M := hMeq ▸ hsub ⟨⟨Sum.inr d, hs⟩, hsA, rfl⟩
        exact ⟨M, FreeClosure.inr_mem_extLine.mp hdM, hMeq ▸ hsub⟩
      · exfalso
        have hle2 : #(line u.1 v.1) ≤ 2 := hxy ▸ mk_pair_le_two x y
        exact not_lt_of_ge (h3L.trans hle2) (by norm_num)
    rcases ambient A₁ hA₁ hs₁ hm₁ with ⟨M₁, hM₁, hsub₁⟩
    rcases ambient A₂ hA₂ hs₂ hm₂ with ⟨M₂, hM₂, hsub₂⟩
    rcases ambient A₃ hA₃ hs₃ hm₃ with ⟨M₃, hM₃, hsub₃⟩
    have heq_of_M : ∀ {B C : Set S} {M : Set X}, IsLine B → IsLine C → IsLine M →
        Subtype.val '' B ⊆ FreeClosure.extLine M → Subtype.val '' C ⊆ FreeClosure.extLine M →
        B = C := by
      intro B C M hB hC hM hBM hCM
      rcases hB.exists_two_ne with ⟨u, hu, v, hv, huv⟩
      have h1 : line u.1 v.1 = FreeClosure.extLine M :=
        (FreeClosure.isLine_extLine hM).line_eq (hBM ⟨u, hu, rfl⟩) (hBM ⟨v, hv, rfl⟩)
          (fun h => huv (Subtype.ext h))
      ext w
      constructor
      · intro hw
        rcases hC.exists_two_ne with ⟨p, hp, q, hq, hpq⟩
        have h2 : line p.1 q.1 = FreeClosure.extLine M :=
          (FreeClosure.isLine_extLine hM).line_eq (hCM ⟨p, hp, rfl⟩) (hCM ⟨q, hq, rfl⟩)
            (fun h => hpq (Subtype.ext h))
        rw [← hC.line_eq hp hq hpq]
        change w.1 ∈ line p.1 q.1
        rw [h2]
        exact hBM ⟨w, hw, rfl⟩
      · intro hw
        rw [← hB.line_eq hu hv huv]
        change w.1 ∈ line u.1 v.1
        rw [h1]
        exact hCM ⟨w, hw, rfl⟩
    rcases d.2 with ⟨A, B, hA, hB, _, hd⟩
    rw [hd] at hM₁ hM₂ hM₃
    rcases hM₁ with rfl | rfl <;> rcases hM₂ with rfl | rfl <;> rcases hM₃ with rfl | rfl
    · exact h12 (heq_of_M hA₁ hA₂ hA hsub₁ hsub₂)
    · exact h12 (heq_of_M hA₁ hA₂ hA hsub₁ hsub₂)
    · exact h13 (heq_of_M hA₁ hA₃ hA hsub₁ hsub₃)
    · exact h23 (heq_of_M hA₂ hA₃ hB hsub₂ hsub₃)
    · exact h23 (heq_of_M hA₂ hA₃ hA hsub₂ hsub₃)
    · exact h13 (heq_of_M hA₁ hA₃ hB hsub₁ hsub₃)
    · exact h12 (heq_of_M hA₁ hA₂ hB hsub₁ hsub₂)
    · exact h12 (heq_of_M hA₁ hA₂ hB hsub₁ hsub₂)

lemma LinerEquiv.isThreeWide_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsThreeWide X ↔ IsThreeWide Y := by
  have fwd : ∀ {A B : Type u} [Liner A] [Liner B] (f : LinerEquiv A B),
      IsThreeWide A → IsThreeWide B := by
    intro A B _ _ f hA y
    rcases hA (f.symm y) with ⟨L₁, L₂, L₃, hL₁, hL₂, hL₃, h12, h13, h23,
      hy₁, hy₂, hy₃, hm₁, hm₂, hm₃⟩
    refine ⟨f '' L₁, f '' L₂, f '' L₃, (f.isLine_image_iff L₁).mpr hL₁,
      (f.isLine_image_iff L₂).mpr hL₂, (f.isLine_image_iff L₃).mpr hL₃,
      fun h => h12 (f.injective.image_injective h),
      fun h => h13 (f.injective.image_injective h),
      fun h => h23 (f.injective.image_injective h),
      ⟨f.symm y, hy₁, f.apply_symm_apply y⟩,
      ⟨f.symm y, hy₂, f.apply_symm_apply y⟩,
      ⟨f.symm y, hy₃, f.apply_symm_apply y⟩, ?_, ?_, ?_⟩
    · rwa [Cardinal.mk_image_eq f.injective]
    · rwa [Cardinal.mk_image_eq f.injective]
    · rwa [Cardinal.mk_image_eq f.injective]
  exact ⟨fwd e, fwd e.symm⟩

/-- Corollary 9.1.8: Any isomorphism `E : LinerEquiv (FreeClosure X) (FreeClosure Y)` between
free closures of 3-wide liners restricts to an isomorphism `LinerEquiv X Y`. -/
lemma freeClosure_equiv_image_range_inl {Y : Type u} [Liner Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y)
    (E : LinerEquiv (FreeClosure X) (FreeClosure Y)) :
    E '' Set.range (Sum.inl : X → FreeClosure X) = Set.range (Sum.inl : Y → FreeClosure Y) := by
  have hX' : IsThreeWide (Set.range (Sum.inl : X → FreeClosure X)) :=
    (LinerEquiv.isThreeWide_iff (FreeClosure.inlEquiv X)).mp hX
  have hY' : IsThreeWide (Set.range (Sum.inl : Y → FreeClosure Y)) :=
    (LinerEquiv.isThreeWide_iff (FreeClosure.inlEquiv Y)).mp hY
  have hEX_equiv : LinerEquiv (Set.range (Sum.inl : X → FreeClosure X))
      (E '' Set.range (Sum.inl : X → FreeClosure X)) :=
    { toFun := fun x => ⟨E x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨E.symm y.1, by
        rcases y.2 with ⟨x, hx, hy⟩
        rw [← hy]
        change E.invFun (E.toFun x) ∈ Set.range Sum.inl
        rwa [E.left_inv]⟩
      left_inv := fun x => Subtype.ext (E.left_inv x.1)
      right_inv := fun y => Subtype.ext (E.right_inv y.1)
      map_L_iff := E.map_L_iff }
  have hEY_equiv : LinerEquiv (Set.range (Sum.inl : Y → FreeClosure Y))
      (E.symm '' Set.range (Sum.inl : Y → FreeClosure Y)) :=
    { toFun := fun y => ⟨E.symm y.1, y.1, y.2, rfl⟩
      invFun := fun x => ⟨E x.1, by
        rcases x.2 with ⟨y, hy, hx⟩
        rw [← hx]
        change E.toFun (E.invFun y) ∈ Set.range Sum.inl
        rwa [E.right_inv]⟩
      left_inv := fun y => Subtype.ext (E.right_inv y.1)
      right_inv := fun x => Subtype.ext (E.left_inv x.1)
      map_L_iff := E.symm.map_L_iff }
  have hsub₁ : E '' Set.range (Sum.inl : X → FreeClosure X) ⊆
      Set.range (Sum.inl : Y → FreeClosure Y) :=
    subset_range_inl_of_isThreeWide ((LinerEquiv.isThreeWide_iff hEX_equiv).mp hX')
  have hsub₂ : E.symm '' Set.range (Sum.inl : Y → FreeClosure Y) ⊆
      Set.range (Sum.inl : X → FreeClosure X) :=
    subset_range_inl_of_isThreeWide ((LinerEquiv.isThreeWide_iff hEY_equiv).mp hY')
  apply Set.Subset.antisymm hsub₁
  rintro _ ⟨y, rfl⟩
  have hx : E.symm (Sum.inl y) ∈ Set.range (Sum.inl : X → FreeClosure X) :=
    hsub₂ ⟨Sum.inl y, ⟨y, rfl⟩, rfl⟩
  exact ⟨E.symm (Sum.inl y), hx, E.apply_symm_apply (Sum.inl y)⟩

/-- Restrict an isomorphism `LinerEquiv (FreeClosure X) (FreeClosure Y)` between free closures of
3-wide liners to `LinerEquiv X Y` (Corollary 9.1.8). -/
noncomputable def FreeClosure.restrictEquiv {Y : Type u} [Liner Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y)
    (E : LinerEquiv (FreeClosure X) (FreeClosure Y)) : LinerEquiv X Y :=
  have hImg := freeClosure_equiv_image_range_inl hX hY E
  have hfwd : ∀ x : X, ∃ y : Y, E (Sum.inl x) = Sum.inl y := fun x => by
    have : E (Sum.inl x) ∈ Set.range (Sum.inl : Y → FreeClosure Y) :=
      hImg ▸ ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
    rcases this with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  have hbwd : ∀ y : Y, ∃ x : X, E.symm (Sum.inl y) = Sum.inl x := fun y => by
    have : Sum.inl y ∈ E '' Set.range (Sum.inl : X → FreeClosure X) := hImg.symm ▸ ⟨y, rfl⟩
    rcases this with ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨x, by rw [← hx]; exact E.left_inv (Sum.inl x)⟩
  { toFun := fun x => Classical.choose (hfwd x)
    invFun := fun y => Classical.choose (hbwd y)
    left_inv := fun x => Sum.inl.inj (by
      rw [← Classical.choose_spec (hbwd (Classical.choose (hfwd x))),
        ← Classical.choose_spec (hfwd x)]
      exact E.left_inv (Sum.inl x))
    right_inv := fun y => Sum.inl.inj (by
      rw [← Classical.choose_spec (hfwd (Classical.choose (hbwd y))),
        ← Classical.choose_spec (hbwd y)]
      exact E.right_inv (Sum.inl y))
    map_L_iff := fun {a b c} => by
      rw [← FreeClosure.inl_L_iff, ← Classical.choose_spec (hfwd a),
        ← Classical.choose_spec (hfwd b), ← Classical.choose_spec (hfwd c),
        E.map_L_iff, FreeClosure.inl_L_iff] }

lemma FreeClosure.restrictEquiv_spec {Y : Type u} [Liner Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y)
    (E : LinerEquiv (FreeClosure X) (FreeClosure Y)) (x : X) :
    Sum.inl (FreeClosure.restrictEquiv hX hY E x) = E (Sum.inl x) :=
  (Classical.choose_spec (show ∃ y : Y, E (Sum.inl x) = Sum.inl y from by
    have := freeClosure_equiv_image_range_inl hX hY E
    have hmem : E (Sum.inl x) ∈ Set.range (Sum.inl : Y → FreeClosure Y) :=
      this ▸ ⟨Sum.inl x, ⟨x, rfl⟩, rfl⟩
    rcases hmem with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩)).symm

/-- Theorem 9.1.9: For every 3-wide liner `X`, `FreeClosure.mapEquiv` induces a bijection
`LinerEquiv X X ≃ LinerEquiv (FreeClosure X) (FreeClosure X)` whose inverse is restriction,
preserving composition. -/
noncomputable def autEquivFreeClosure (hX : IsThreeWide X) :
    LinerEquiv X X ≃ LinerEquiv (FreeClosure X) (FreeClosure X) where
  toFun := FreeClosure.mapEquiv
  invFun := FreeClosure.restrictEquiv hX hX
  left_inv e := by
    have h : (FreeClosure.restrictEquiv hX hX (FreeClosure.mapEquiv e)).toEquiv = e.toEquiv := by
      apply Equiv.ext
      intro x
      apply Sum.inl.inj
      exact FreeClosure.restrictEquiv_spec hX hX (FreeClosure.mapEquiv e) x
    cases e
    cases h' : FreeClosure.restrictEquiv hX hX (FreeClosure.mapEquiv _)
    rw [h'] at h
    cases h
    rfl
  right_inv E := by
    apply (existsUnique_linerEquiv_freeClosure (FreeClosure.restrictEquiv hX hX E)).unique
    · intro _; rfl
    · intro x; exact (FreeClosure.restrictEquiv_spec hX hX E x).symm

lemma autEquivFreeClosure_comp (hX : IsThreeWide X) (e₁ e₂ : LinerEquiv X X) (z : FreeClosure X) :
    autEquivFreeClosure hX
      { toEquiv := e₁.toEquiv.trans e₂.toEquiv
        map_L_iff := e₂.map_L_iff.trans e₁.map_L_iff } z =
    autEquivFreeClosure hX e₂ (autEquivFreeClosure hX e₁ z) := by
  let e₁₂ : LinerEquiv X X :=
    { toEquiv := e₁.toEquiv.trans e₂.toEquiv
      map_L_iff := e₂.map_L_iff.trans e₁.map_L_iff }
  let E₁₂ : LinerEquiv (FreeClosure X) (FreeClosure X) :=
    { toEquiv := (FreeClosure.mapEquiv e₁).toEquiv.trans (FreeClosure.mapEquiv e₂).toEquiv
      map_L_iff := (FreeClosure.mapEquiv e₂).map_L_iff.trans (FreeClosure.mapEquiv e₁).map_L_iff }
  have huniq := existsUnique_linerEquiv_freeClosure e₁₂
  have heq : FreeClosure.mapEquiv e₁₂ = E₁₂ :=
    huniq.unique (fun _ => rfl) (fun _ => rfl)
  exact congrFun (congrArg (fun E : LinerEquiv (FreeClosure X) (FreeClosure X) => E.toFun) heq) z

/-- Corollary 9.1.10: A 3-wide liner is rigid if and only if its free closure is rigid. -/
theorem isRigid_iff_isRigid_freeClosure (hX : IsThreeWide X) :
    IsRigid X ↔ IsRigid (FreeClosure X) :=
  (autEquivFreeClosure hX).subsingleton_congr

end FreeClosureProps

end Liner
