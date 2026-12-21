import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import LeanGeom.Liner.Foundations.Basic

/-!
# Base Blocks and Difference Families on Finite G-Spaces (§3)

Formalization of Section 3 of I. Hetman, T. Banakh, A. Ravsky,
*Algorithms for constructing Steiner systems on finite G-spaces*.
-/

namespace GSpace

section SmulBlock

variable {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]

/-- Translate `g • B = {g • b | b ∈ B}` of a finite subset `B ⊆ X`. -/
def smulBlock (g : G) (B : Finset X) : Finset X :=
  B.image (g • ·)

@[simp]
lemma mem_smulBlock {g : G} {x : X} {B : Finset X} :
    x ∈ smulBlock g B ↔ g⁻¹ • x ∈ B := by
  simp only [smulBlock, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [inv_smul_smul] using hb
  · intro h
    exact ⟨g⁻¹ • x, h, smul_inv_smul g x⟩

@[simp]
lemma smulBlock_one (B : Finset X) : smulBlock (1 : G) B = B := by
  ext x
  simp

lemma smulBlock_mul (g h : G) (B : Finset X) :
    smulBlock (g * h) B = smulBlock g (smulBlock h B) := by
  ext x
  simp [mul_smul]

@[simp]
lemma card_smulBlock (g : G) (B : Finset X) : (smulBlock g B).card = B.card :=
  Finset.card_image_of_injective B (MulAction.injective g)

lemma smulBlock_inter (g : G) (A B : Finset X) :
    smulBlock g (A ∩ B) = smulBlock g A ∩ smulBlock g B := by
  ext x
  simp

lemma smulBlock_subset_iff {g : G} {A B : Finset X} :
    smulBlock g A ⊆ smulBlock g B ↔ A ⊆ B := by
  constructor
  · intro h x hx
    have : g • x ∈ smulBlock g A := by rw [mem_smulBlock, inv_smul_smul]; exact hx
    have := h this
    rwa [mem_smulBlock, inv_smul_smul] at this
  · intro h x hx
    rw [mem_smulBlock] at hx ⊢
    exact h hx

end SmulBlock

section BaseBlock

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [DecidableEq X]

/-- A subset `B ⊆ X` is a base block if `|B ∩ g • B| > 1 → g • B = B`. -/
def IsBaseBlock (B : Finset X) : Prop :=
  ∀ g : G, 1 < (B ∩ smulBlock g B).card → smulBlock g B = B

lemma isBaseBlock_univ [Fintype X] : IsBaseBlock G (Finset.univ : Finset X) := by
  intro g _
  ext x
  simp

lemma IsBaseBlock.map_smul {G : Type*} [Group G] [MulAction G X] {B : Finset X}
    (hB : IsBaseBlock G B) (g : G) :
    IsBaseBlock G (smulBlock g B) := by
  intro h hh
  have hcard : (smulBlock g B ∩ smulBlock h (smulBlock g B)).card =
      (B ∩ smulBlock (g⁻¹ * h * g) B).card := by
    rw [← smulBlock_mul, show h * g = g * (g⁻¹ * h * g) by group,
      smulBlock_mul g (g⁻¹ * h * g) B, ← smulBlock_inter, card_smulBlock]
  rw [hcard] at hh
  have heq := hB (g⁻¹ * h * g) hh
  calc smulBlock h (smulBlock g B)
      = smulBlock (h * g) B := (smulBlock_mul h g B).symm
    _ = smulBlock (g * (g⁻¹ * h * g)) B := by group
    _ = smulBlock g (smulBlock (g⁻¹ * h * g) B) := smulBlock_mul g _ B
    _ = smulBlock g B := by rw [heq]

/-- Intersection of any nonempty finite family of base blocks is a base block. -/
theorem isBaseBlock_inf' {ℱ : Finset (Finset X)} (hne : ℱ.Nonempty)
    (hℱ : ∀ F ∈ ℱ, IsBaseBlock G F) :
    IsBaseBlock G (ℱ.inf' hne id) := by
  intro g hg
  have hsub : ∀ F ∈ ℱ, ℱ.inf' hne id ⊆ F := fun F hF => Finset.inf'_le id hF
  have hgF : ∀ F ∈ ℱ, smulBlock g F = F := by
    intro F hF
    have hinter : ℱ.inf' hne id ∩ smulBlock g (ℱ.inf' hne id) ⊆ F ∩ smulBlock g F := by
      intro x hx
      rw [Finset.mem_inter, mem_smulBlock] at hx ⊢
      exact ⟨hsub F hF hx.1, hsub F hF hx.2⟩
    exact hℱ F hF g (lt_of_lt_of_le hg (Finset.card_le_card hinter))
  ext x
  simp only [mem_smulBlock, Finset.mem_inf', id_eq]
  constructor
  · intro hx F hF
    have : x ∈ smulBlock g F := by rw [mem_smulBlock]; exact hx F hF
    rwa [hgF F hF] at this
  · intro hx F hF
    have : x ∈ smulBlock g F := by rw [hgF F hF]; exact hx F hF
    rwa [mem_smulBlock] at this

/-- The stabilizer subgroup `G_B = {g ∈ G | g • B = B}`. -/
def stabilizer (B : Finset X) : Subgroup G where
  carrier := {g : G | smulBlock g B = B}
  one_mem' := smulBlock_one B
  mul_mem' {a b} ha hb := by
    change smulBlock (a * b) B = B
    rw [smulBlock_mul, hb, ha]
  inv_mem' {a} ha := by
    change smulBlock a⁻¹ B = B
    calc smulBlock a⁻¹ B
        = smulBlock a⁻¹ (smulBlock a B) := by rw [ha]
      _ = smulBlock (a⁻¹ * a) B := (smulBlock_mul _ _ _).symm
      _ = B := by rw [inv_mul_cancel, smulBlock_one]

@[simp]
lemma mem_stabilizer {G : Type*} [Group G] [MulAction G X] {g : G} {B : Finset X} :
    g ∈ stabilizer G B ↔ smulBlock g B = B :=
  Iff.rfl

/-- A base block `B` is full if its stabilizer is trivial. -/
def IsFull (B : Finset X) : Prop :=
  stabilizer G B = ⊥

/-- Lemma `substab` (with explicit hypothesis `2 ≤ B.card`):
if `B ⊆ B'`, `|B| ≥ 2`, and `B'` is a base block, then `G_B ≤ G_{B'}`. -/
theorem stabilizer_mono {B B' : Finset X}
    (hsub : B ⊆ B') (hcard : 2 ≤ B.card) (hB' : IsBaseBlock G B') :
    stabilizer G B ≤ stabilizer G B' := by
  intro g hg
  rw [mem_stabilizer] at hg ⊢
  have h1 : 1 < B.card := by omega
  rcases Finset.one_lt_card.mp h1 with ⟨a, ha, b, hb, hab⟩
  have hga : g • a ∈ B' ∩ smulBlock g B' := by
    rw [Finset.mem_inter, mem_smulBlock, inv_smul_smul]
    refine ⟨hsub ?_, hsub ha⟩
    rw [← hg, mem_smulBlock, inv_smul_smul]
    exact ha
  have hgb : g • b ∈ B' ∩ smulBlock g B' := by
    rw [Finset.mem_inter, mem_smulBlock, inv_smul_smul]
    refine ⟨hsub ?_, hsub hb⟩
    rw [← hg, mem_smulBlock, inv_smul_smul]
    exact hb
  have hne : g • a ≠ g • b := fun h => hab (MulAction.injective g h)
  exact hB' g (Finset.one_lt_card.mpr ⟨g • a, hga, g • b, hgb, hne⟩)

/-- Every subset of cardinality at most 2 is already a base block. -/
theorem isBaseBlock_of_card_le_two {B : Finset X} (hcard : B.card ≤ 2) :
    IsBaseBlock G B := by
  intro g hgt
  have hle : (smulBlock g B).card ≤ (B ∩ smulBlock g B).card := by
    rw [card_smulBlock]; omega
  have h1 : B ∩ smulBlock g B = smulBlock g B :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right hle
  have h2 : B ∩ smulBlock g B = B :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact h1.symm.trans h2

end BaseBlock

section BaseHull

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [DecidableEq X]

instance instDecidableIsBaseBlock (B : Finset X) : Decidable (IsBaseBlock G B) :=
  Fintype.decidableForallFintype

/-- All base blocks containing `A`. -/
def baseBlocksContaining (A : Finset X) : Finset (Finset X) :=
  Finset.univ.filter (fun B => A ⊆ B ∧ IsBaseBlock G B)

lemma univ_mem_baseBlocksContaining (A : Finset X) :
    Finset.univ ∈ baseBlocksContaining G A :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_univ A, isBaseBlock_univ G⟩

lemma baseBlocksContaining_nonempty (A : Finset X) :
    (baseBlocksContaining G A).Nonempty :=
  ⟨Finset.univ, univ_mem_baseBlocksContaining G A⟩

/-- The base hull `⟨A⟩`: smallest base block containing `A`. -/
def baseHull (A : Finset X) : Finset X :=
  (baseBlocksContaining G A).inf' (baseBlocksContaining_nonempty G A) id

lemma subset_baseHull (A : Finset X) : A ⊆ baseHull G A := by
  intro x hx
  rw [baseHull, Finset.mem_inf']
  intro B hB
  exact (Finset.mem_filter.mp hB).2.1 hx

theorem isBaseBlock_baseHull (A : Finset X) : IsBaseBlock G (baseHull G A) := by
  apply isBaseBlock_inf'
  intro B hB
  exact (Finset.mem_filter.mp hB).2.2

theorem baseHull_min {A B : Finset X} (hAB : A ⊆ B) (hB : IsBaseBlock G B) :
    baseHull G A ⊆ B :=
  Finset.inf'_le id (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB, hB⟩)

lemma baseHull_mono {A₁ A₂ : Finset X} (h : A₁ ⊆ A₂) : baseHull G A₁ ⊆ baseHull G A₂ :=
  baseHull_min G (h.trans (subset_baseHull G A₂)) (isBaseBlock_baseHull G A₂)

lemma baseHull_eq_self {B : Finset X} (hB : IsBaseBlock G B) : baseHull G B = B :=
  Finset.Subset.antisymm (baseHull_min G Finset.Subset.rfl hB) (subset_baseHull G B)

/-- Two points cannot generate additional points: `⟨{a, b}⟩ = {a, b}`. -/
@[simp]
theorem baseHull_pair (a b : X) : baseHull G ({a, b} : Finset X) = {a, b} :=
  baseHull_eq_self G (isBaseBlock_of_card_le_two G (by
    have := Finset.card_insert_le a ({b} : Finset X)
    simp only [Finset.card_singleton] at this
    omega))

/-- One constructive step `A_{i+1} = A_i ∪ ⋃_{g ∈ S_i} g • A_i`,
where `S_i = {g ∈ G | |g • A_i ∩ A_i| > 1}`. -/
def hullStep (A : Finset X) : Finset X :=
  A ∪ (Finset.univ.filter (fun g : G => 1 < (A ∩ smulBlock g A).card)).biUnion
    (fun g => smulBlock g A)

/-- `n`-fold iteration of `hullStep`. -/
def hullIter : ℕ → Finset X → Finset X
  | 0, A => A
  | n + 1, A => hullIter n (hullStep G A)

omit [Fintype X] in
lemma subset_hullStep (A : Finset X) : A ⊆ hullStep G A :=
  Finset.subset_union_left

omit [Fintype X] in
lemma hullStep_subset_of_isBaseBlock {A B : Finset X} (hAB : A ⊆ B) (hB : IsBaseBlock G B) :
    hullStep G A ⊆ B := by
  intro x hx
  rcases Finset.mem_union.mp hx with hxA | hxS
  · exact hAB hxA
  · rw [Finset.mem_biUnion] at hxS
    rcases hxS with ⟨g, hg, hxg⟩
    have hgCard : 1 < (A ∩ smulBlock g A).card := (Finset.mem_filter.mp hg).2
    have hinter : A ∩ smulBlock g A ⊆ B ∩ smulBlock g B := by
      intro y hy
      rw [Finset.mem_inter, mem_smulBlock] at hy ⊢
      exact ⟨hAB hy.1, hAB hy.2⟩
    have hgB : smulBlock g B = B := hB g (lt_of_lt_of_le hgCard (Finset.card_le_card hinter))
    rw [← hgB, mem_smulBlock]
    rw [mem_smulBlock] at hxg
    exact hAB hxg

omit [Fintype X] in
lemma hullStep_eq_self_iff (A : Finset X) : hullStep G A = A ↔ IsBaseBlock G A := by
  constructor
  · intro heq g hg
    have hsub : smulBlock g A ⊆ A := by
      intro x hx
      rw [← heq]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hx⟩)
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_smulBlock])
  · intro hA
    exact Finset.Subset.antisymm (hullStep_subset_of_isBaseBlock G Finset.Subset.rfl hA)
      (subset_hullStep G A)

lemma hullIter_subset_baseHull (n : ℕ) (A : Finset X) : hullIter G n A ⊆ baseHull G A := by
  induction n generalizing A with
  | zero => exact subset_baseHull G A
  | succ n ih =>
    have hstep : hullStep G A ⊆ baseHull G A :=
      hullStep_subset_of_isBaseBlock G (subset_baseHull G A) (isBaseBlock_baseHull G A)
    exact (ih (hullStep G A)).trans (baseHull_min G hstep (isBaseBlock_baseHull G A))

lemma hullIter_stabilizes (A : Finset X) :
    ∀ n, Fintype.card X - A.card ≤ n → IsBaseBlock G (hullIter G n A) := by
  intro n
  induction n generalizing A with
  | zero =>
    intro hle
    have hA : A = Finset.univ := Finset.eq_univ_of_card A (by
      have := Finset.card_le_univ A; omega)
    simpa [hullIter, hA] using isBaseBlock_univ G
  | succ n ih =>
    intro hle
    by_cases hfix : hullStep G A = A
    · have hbase : IsBaseBlock G A := (hullStep_eq_self_iff G A).mp hfix
      have hiter : hullIter G (n + 1) A = A := by
        clear ih hle
        induction n with
        | zero => exact hfix
        | succ m ihm =>
          change hullIter G (m + 1) (hullStep G A) = A
          rwa [hfix]
      rwa [hiter]
    · have hlt : A.card < (hullStep G A).card := by
        apply Finset.card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_hullStep G A, Ne.symm hfix⟩
      exact ih (hullStep G A) (by omega)

/-- Constructive characterization of `baseHull` on a finite `G`-space:
iterating `hullStep` at most `|X|` times yields `baseHull G A`. -/
theorem baseHull_eq_hullIter (A : Finset X) :
    baseHull G A = hullIter G (Fintype.card X) A := by
  have hbase : IsBaseBlock G (hullIter G (Fintype.card X) A) :=
    hullIter_stabilizes G A (Fintype.card X) (Nat.sub_le _ _)
  have hsub : A ⊆ hullIter G (Fintype.card X) A := by
    have : ∀ (n : ℕ) (B : Finset X), B ⊆ hullIter G n B := by
      intro n
      induction n with
      | zero => intro B; exact Finset.Subset.rfl
      | succ n ih => intro B; exact (subset_hullStep G B).trans (ih (hullStep G B))
    exact this (Fintype.card X) A
  exact Finset.Subset.antisymm (baseHull_min G hsub hbase)
    (hullIter_subset_baseHull G (Fintype.card X) A)

end BaseHull

section DifferenceFamily

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X] [Fintype X] [DecidableEq X]

/-- The difference set `ΔB = {(g • x, g • y) | g ∈ G, (x, y) ∈ B²_≠}` on a `G`-space `X`. -/
def diffSet (B : Finset X) : Finset (X × X) :=
  (Finset.univ : Finset G).biUnion fun g => B.offDiag.image fun p => (g • p.1, g • p.2)

omit [Fintype X] in
lemma mem_diffSet {p : X × X} {B : Finset X} :
    p ∈ diffSet G B ↔ ∃ g : G, ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ g • x = p.1 ∧ g • y = p.2 := by
  simp only [diffSet, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨g, x, y, ⟨hx, hy, hne⟩, heq⟩
    exact ⟨g, x, hx, y, hy, hne, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨g, x, hx, y, hy, hne, h1, h2⟩
    exact ⟨g, x, y, ⟨hx, hy, hne⟩, Prod.ext h1 h2⟩

omit [Fintype X] in
theorem diffSet_smulBlock {G : Type*} [Group G] [Fintype G] [MulAction G X]
    (g : G) (B : Finset X) :
    diffSet G (smulBlock g B) = diffSet G B := by
  ext ⟨a, b⟩
  simp only [mem_diffSet, mem_smulBlock]
  constructor
  · rintro ⟨h, x, hx, y, hy, hne, rfl, rfl⟩
    refine ⟨h * g, g⁻¹ • x, hx, g⁻¹ • y, hy, fun heq => hne (MulAction.injective g⁻¹ heq), ?_, ?_⟩
    · rw [mul_smul, smul_inv_smul]
    · rw [mul_smul, smul_inv_smul]
  · rintro ⟨h, x, hx, y, hy, hne, rfl, rfl⟩
    refine ⟨h * g⁻¹, g • x, by simpa using hx, g • y, by simpa using hy,
      fun heq => hne (MulAction.injective g heq), ?_, ?_⟩
    · rw [mul_smul, inv_smul_smul]
    · rw [mul_smul, inv_smul_smul]

omit [Fintype X] in
lemma diffSet_mono {A B : Finset X} (h : A ⊆ B) : diffSet G A ⊆ diffSet G B := by
  intro p hp
  rcases (mem_diffSet G).mp hp with ⟨g, x, hx, y, hy, hne, h1, h2⟩
  exact (mem_diffSet G).mpr ⟨g, x, h hx, y, h hy, hne, h1, h2⟩

omit [Fintype X] in
/-- Lemma `uni-diff`: `ΔB ∩ ΔC = ∅ ↔ ∀ g ∈ G, |g • B ∩ C| ≤ 1`. -/
theorem disjoint_diffSet_iff (B C : Finset X) :
    Disjoint (diffSet G B) (diffSet G C) ↔ ∀ g : G, (smulBlock g B ∩ C).card ≤ 1 := by
  constructor
  · intro hdisj g
    by_contra hgt
    push Not at hgt
    rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_inter, mem_smulBlock] at hx hy
    have hdB : (x, y) ∈ diffSet G B :=
      (mem_diffSet G).mpr ⟨g, g⁻¹ • x, hx.1, g⁻¹ • y, hy.1,
        fun h => hxy (MulAction.injective g⁻¹ h), smul_inv_smul g x, smul_inv_smul g y⟩
    have hdC : (x, y) ∈ diffSet G C :=
      (mem_diffSet G).mpr ⟨1, x, hx.2, y, hy.2, hxy, one_smul G x, one_smul G y⟩
    exact Finset.disjoint_left.mp hdisj hdB hdC
  · intro hle
    rw [Finset.disjoint_left]
    rintro ⟨u, v⟩ hdB hdC
    rcases (mem_diffSet G).mp hdB with ⟨gB, a, ha, b, hb, hab, h1B, h2B⟩
    rcases (mem_diffSet G).mp hdC with ⟨gC, x, hx, y, hy, hxy, h1C, h2C⟩
    set g := gC⁻¹ * gB
    have hga : g • a = x := by
      change (gC⁻¹ * gB) • a = x
      rw [mul_smul, h1B, ← h1C, inv_smul_smul]
    have hgb : g • b = y := by
      change (gC⁻¹ * gB) • b = y
      rw [mul_smul, h2B, ← h2C, inv_smul_smul]
    have hx' : x ∈ smulBlock g B ∩ C :=
      Finset.mem_inter.mpr ⟨by rw [mem_smulBlock, ← hga, inv_smul_smul]; exact ha, hx⟩
    have hy' : y ∈ smulBlock g B ∩ C :=
      Finset.mem_inter.mpr ⟨by rw [mem_smulBlock, ← hgb, inv_smul_smul]; exact hb, hy⟩
    have hgt : 1 < (smulBlock g B ∩ C).card :=
      Finset.one_lt_card.mpr ⟨x, hx', y, hy', hxy⟩
    exact absurd (hle g) (not_le.mpr hgt)

/-- Difference set `Δℬ = ⋃_{B ∈ ℬ} ΔB` of a family of subsets. -/
def familyDiffSet (ℱ : Finset (Finset X)) : Finset (X × X) :=
  ℱ.biUnion (diffSet G)

/-- A predifference family on a `G`-space `X`. -/
def IsPrediffFamily (ℱ : Finset (Finset X)) : Prop :=
  (∀ B ∈ ℱ, IsBaseBlock G B) ∧ (ℱ : Set (Finset X)).PairwiseDisjoint (diffSet G)

/-- A difference family on a `G`-space `X`: a predifference family whose differences
cover `X²_≠`. -/
def IsDiffFamily (ℱ : Finset (Finset X)) : Prop :=
  IsPrediffFamily G ℱ ∧ familyDiffSet G ℱ = (Finset.univ : Finset X).offDiag

/-- The orbit `Orb(B) = {g • B | g ∈ G}` of a base block `B`. -/
def blockOrbit (B : Finset X) : Set (Set X) :=
  {S | ∃ g : G, S = (smulBlock g B : Set X)}

/-- The line family `⋃_{B ∈ ℱ} Orb(B)` generated by a difference family `ℱ`. -/
def lineFamily (ℱ : Finset (Finset X)) : Set (Set X) :=
  ⋃ B ∈ ℱ, blockOrbit G B

/-- Theorem `to-des`: Every difference family `ℱ` on a finite `G`-space `X` whose blocks
have size at least 2 generates a `Liner X` with lines `⋃_{B ∈ ℱ} Orb(B)`. -/
@[instance_reducible]
noncomputable def toLiner (ℱ : Finset (Finset X)) (hℱ : IsDiffFamily G ℱ)
    (hcard : ∀ B ∈ ℱ, 2 ≤ B.card) : Liner X :=
  Liner.ofLineFamily (lineFamily G ℱ)
    (by
      intro a c hac
      have hd_mem : (a, c) ∈ familyDiffSet G ℱ := by
        rw [hℱ.2, Finset.mem_offDiag]
        exact ⟨Finset.mem_univ a, Finset.mem_univ c, hac⟩
      rw [familyDiffSet, Finset.mem_biUnion] at hd_mem
      rcases hd_mem with ⟨B, hBℱ, hdB⟩
      rcases (mem_diffSet G).mp hdB with ⟨g, b₁, hb₁, b₂, hb₂, _, hg1, hg2⟩
      dsimp only at hg1 hg2
      refine ⟨(smulBlock g B : Set X), ⟨?_, ?_, ?_⟩, ?_⟩
      · exact Set.mem_iUnion₂.mpr ⟨B, hBℱ, ⟨g, rfl⟩⟩
      · rw [Finset.mem_coe, mem_smulBlock, ← hg1, inv_smul_smul]
        exact hb₁
      · rw [Finset.mem_coe, mem_smulBlock, ← hg2, inv_smul_smul]
        exact hb₂
      · rintro S ⟨hS, haS, hcS⟩
        rcases Set.mem_iUnion₂.mp hS with ⟨C, hCℱ, ⟨h, rfl⟩⟩
        rw [Finset.mem_coe, mem_smulBlock] at haS hcS
        have hdC : (a, c) ∈ diffSet G C :=
          (mem_diffSet G).mpr ⟨h, h⁻¹ • a, haS, h⁻¹ • c, hcS,
            fun heq => hac (MulAction.injective h⁻¹ heq),
            smul_inv_smul h a, smul_inv_smul h c⟩
        have hCB : C = B := by
          by_contra hne
          exact Finset.disjoint_left.mp (hℱ.1.2 hCℱ hBℱ hne) hdC hdB
        subst hCB
        have hB' : IsBaseBlock G (smulBlock g C) := (hℱ.1.1 C hCℱ).map_smul g
        have ha' : a ∈ smulBlock g C := by
          rw [mem_smulBlock, ← hg1, inv_smul_smul]; exact hb₁
        have hc' : c ∈ smulBlock g C := by
          rw [mem_smulBlock, ← hg2, inv_smul_smul]; exact hb₂
        have ha_h : a ∈ smulBlock h C := mem_smulBlock.mpr haS
        have hc_h : c ∈ smulBlock h C := mem_smulBlock.mpr hcS
        have hgt : 1 < (smulBlock g C ∩ smulBlock (h * g⁻¹) (smulBlock g C)).card := by
          rw [← smulBlock_mul, inv_mul_cancel_right]
          exact Finset.one_lt_card.mpr
            ⟨a, Finset.mem_inter.mpr ⟨ha', ha_h⟩, c, Finset.mem_inter.mpr ⟨hc', hc_h⟩, hac⟩
        have heq := hB' (h * g⁻¹) hgt
        rw [← smulBlock_mul, inv_mul_cancel_right] at heq
        exact congrArg (fun T : Finset X => (T : Set X)) heq)
    (by
      intro S hS
      rcases Set.mem_iUnion₂.mp hS with ⟨B, hBℱ, ⟨g, rfl⟩⟩
      have h2 : 1 < (smulBlock g B).card := by
        rw [card_smulBlock]
        exact lt_of_lt_of_le Nat.one_lt_two (hcard B hBℱ)
      rcases Finset.one_lt_card.mp h2 with ⟨x, hx, y, hy, hxy⟩
      exact ⟨x, y, hxy, hx, hy⟩)

/-- Lines of `toLiner G ℱ` are precisely the translates in `lineFamily G ℱ`. -/
theorem toLiner_isLine_iff (ℱ : Finset (Finset X)) (hℱ : IsDiffFamily G ℱ)
    (hcard : ∀ B ∈ ℱ, 2 ≤ B.card) (S : Set X) :
    @Liner.IsLine X (toLiner G ℱ hℱ hcard) S ↔ S ∈ lineFamily G ℱ :=
  Liner.ofLineFamily_isLine_iff _ _ _ S

end DifferenceFamily

end GSpace
