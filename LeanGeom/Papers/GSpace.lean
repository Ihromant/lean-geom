import LeanGeom.Papers.GSpace.BaseBlock
import LeanGeom.Papers.GSpace.Minimality
import LeanGeom.Papers.GSpace.Completeness
import LeanGeom.Papers.GSpace.Aut
import LeanGeom.Papers.GSpace.Equiv

/-!
# Difference Families on Finite G-Spaces (Barrel)

Re-exports all formalization modules for I. Hetman, T. Banakh, A. Ravsky,
*Algorithms for constructing Steiner systems on finite G-spaces*.

## API Index

### `LeanGeom.Papers.GSpace.BaseBlock` (`namespace GSpace`)
- `smulBlock (g : G) (B : Finset X) : Finset X := B.image (g • ·)`
- `@[simp] mem_smulBlock {g : G} {x : X} {B : Finset X} : x ∈ smulBlock g B ↔ g⁻¹ • x ∈ B`
- `@[simp] smulBlock_one (B : Finset X) : smulBlock (1 : G) B = B`
- `smulBlock_mul (g h : G) (B : Finset X) :`
  `smulBlock (g * h) B = smulBlock g (smulBlock h B)`
- `@[simp] card_smulBlock (g : G) (B : Finset X) : (smulBlock g B).card = B.card`
- `smulBlock_inter (g : G) (A B : Finset X) :`
  `smulBlock g (A ∩ B) = smulBlock g A ∩ smulBlock g B`
- `smulBlock_subset_iff {g : G} {A B : Finset X} : smulBlock g A ⊆ smulBlock g B ↔ A ⊆ B`
- `IsBaseBlock (G : Type*) (B : Finset X) : Prop :=`
  `∀ g : G, 1 < (B ∩ smulBlock g B).card → smulBlock g B = B`
- `isBaseBlock_univ [Fintype X] : IsBaseBlock G (Finset.univ : Finset X)`
- `IsBaseBlock.map_smul {B : Finset X} (hB : IsBaseBlock G B) (g : G) :`
  `IsBaseBlock G (smulBlock g B)`
- `isBaseBlock_inf' {ℱ : Finset (Finset X)} (hne : ℱ.Nonempty)`
  `(hℱ : ∀ F ∈ ℱ, IsBaseBlock G F) : IsBaseBlock G (ℱ.inf' hne id)`
- `stabilizer (G : Type*) (B : Finset X) : Subgroup G` with `carrier := {g : G | smulBlock g B = B}`
- `@[simp] mem_stabilizer {g : G} {B : Finset X} : g ∈ stabilizer G B ↔ smulBlock g B = B`
- `IsFull (G : Type*) (B : Finset X) : Prop := stabilizer G B = ⊥`
- `stabilizer_mono {B B' : Finset X} (hsub : B ⊆ B') (hcard : 2 ≤ B.card)`
  `(hB' : IsBaseBlock G B') : stabilizer G B ≤ stabilizer G B'` (Lemma `substab`)
- `isBaseBlock_of_card_le_two {B : Finset X} (hcard : B.card ≤ 2) :`
  `IsBaseBlock G B` (Lemma `pair-base`)
- `baseBlocksContaining (G : Type*) (A : Finset X) : Finset (Finset X)`
- `univ_mem_baseBlocksContaining (A : Finset X) : Finset.univ ∈ baseBlocksContaining G A`
- `baseBlocksContaining_nonempty (A : Finset X) : (baseBlocksContaining G A).Nonempty`
- `baseHull (G : Type*) (A : Finset X) : Finset X :=`
  `(baseBlocksContaining G A).inf' (baseBlocksContaining_nonempty G A) id`
- `subset_baseHull (A : Finset X) : A ⊆ baseHull G A`
- `isBaseBlock_baseHull (A : Finset X) : IsBaseBlock G (baseHull G A)`
- `baseHull_min {A B : Finset X} (hAB : A ⊆ B) (hB : IsBaseBlock G B) : baseHull G A ⊆ B`
- `baseHull_mono {A₁ A₂ : Finset X} (h : A₁ ⊆ A₂) : baseHull G A₁ ⊆ baseHull G A₂`
- `baseHull_eq_self {B : Finset X} (hB : IsBaseBlock G B) : baseHull G B = B`
- `@[simp] baseHull_pair (a b : X) : baseHull G ({a, b} : Finset X) = {a, b}`
- `hullStep (G : Type*) (A : Finset X) : Finset X`
- `hullIter (G : Type*) : ℕ → Finset X → Finset X`
- `subset_hullStep (A : Finset X) : A ⊆ hullStep G A`
- `hullStep_subset_of_isBaseBlock {A B : Finset X} (hAB : A ⊆ B) (hB : IsBaseBlock G B) :`
  `hullStep G A ⊆ B`
- `hullStep_eq_self_iff (A : Finset X) : hullStep G A = A ↔ IsBaseBlock G A`
- `hullIter_subset_baseHull (n : ℕ) (A : Finset X) : hullIter G n A ⊆ baseHull G A`
- `hullIter_stabilizes (A : Finset X) :`
  `∀ n, Fintype.card X - A.card ≤ n → IsBaseBlock G (hullIter G n A)`
- `baseHull_eq_hullIter (A : Finset X) : baseHull G A = hullIter G (Fintype.card X) A`
- `diffSet (G : Type*) (B : Finset X) : Finset (X × X)`
- `mem_diffSet {p : X × X} {B : Finset X} :`
  `p ∈ diffSet G B ↔ ∃ g : G, ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ g • x = p.1 ∧ g • y = p.2`
- `diffSet_smulBlock (g : G) (B : Finset X) : diffSet G (smulBlock g B) = diffSet G B`
- `diffSet_mono {A B : Finset X} (h : A ⊆ B) : diffSet G A ⊆ diffSet G B`
- `disjoint_diffSet_iff (B C : Finset X) :` (Lemma `uni-diff`)
  `Disjoint (diffSet G B) (diffSet G C) ↔ ∀ g : G, (smulBlock g B ∩ C).card ≤ 1`
- `familyDiffSet (G : Type*) (ℱ : Finset (Finset X)) : Finset (X × X) := ℱ.biUnion (diffSet G)`
- `IsPrediffFamily (G : Type*) (ℱ : Finset (Finset X)) : Prop :=`
  `(∀ B ∈ ℱ, IsBaseBlock G B) ∧ (ℱ : Set (Finset X)).PairwiseDisjoint (diffSet G)`
- `IsDiffFamily (G : Type*) (ℱ : Finset (Finset X)) : Prop :=`
  `IsPrediffFamily G ℱ ∧ familyDiffSet G ℱ = (Finset.univ : Finset X).offDiag`
- `blockOrbit (G : Type*) (B : Finset X) : Set (Set X) := {S | ∃ g : G,`
  `S = (smulBlock g B : Set X)}`
- `lineFamily (G : Type*) (ℱ : Finset (Finset X)) : Set (Set X) := ⋃ B ∈ ℱ, blockOrbit G B`
- `toLiner (G : Type*) (ℱ : Finset (Finset X)) (hℱ : IsDiffFamily G ℱ)`
  `(hcard : ∀ B ∈ ℱ, 2 ≤ B.card) : Liner X` (Thm `to-des`)
- `toLiner_isLine_iff (ℱ : Finset (Finset X)) (hℱ : IsDiffFamily G ℱ)`
  `(hcard : ∀ B ∈ ℱ, 2 ≤ B.card) (S : Set X) :`
  `@Liner.IsLine X (toLiner G ℱ hℱ hcard) S ↔ S ∈ lineFamily G ℱ`

### `LeanGeom.Papers.GSpace.Minimality` (`namespace GSpace`)
- `structure GSpaceAut (G X : Type*) [Group G] [MulAction G X]` with fields
  `toEquiv : X ≃ X`, `autG : G ≃* G`, `map_smul'`
- `GSpaceAut.map_smul (φ : GSpaceAut G X) (g : G) (x : X) :`
  `φ.toEquiv (g • x) = φ.autG g • φ.toEquiv x`
- `GSpaceAut.symm_map_smul (φ : GSpaceAut G X) (g : G) (x : X) :`
  `φ.toEquiv.symm (g • x) = φ.autG.symm g • φ.toEquiv.symm x`
- `mapBlock (φ : GSpaceAut G X) (B : Finset X) : Finset X := B.image φ.toEquiv`
- `mapFamily (φ : GSpaceAut G X) (ℱ : Finset (Finset X)) : Finset (Finset X) :=`
  `ℱ.image (mapBlock φ)`
- `@[simp] mem_mapBlock {φ : GSpaceAut G X} {B : Finset X} {x : X} :`
  `x ∈ mapBlock φ B ↔ φ.toEquiv.symm x ∈ B`
- `@[simp] card_mapBlock (φ : GSpaceAut G X) (B : Finset X) : (mapBlock φ B).card = B.card`
- `mapBlock_smulBlock (φ : GSpaceAut G X) (g : G) (B : Finset X) :`
  `mapBlock φ (smulBlock g B) = smulBlock (φ.autG g) (mapBlock φ B)`
- `IsBaseBlock.map_aut {B : Finset X} (hB : IsBaseBlock G B) (φ : GSpaceAut G X) :`
  `IsBaseBlock G (mapBlock φ B)`
- `diffSet_mapBlock (φ : GSpaceAut G X) (B : Finset X) :`
  `diffSet G (mapBlock φ B) = (diffSet G B).image (fun p => (φ.toEquiv p.1, φ.toEquiv p.2))`
- `IsDiffFamily.map_aut {ℱ : Finset (Finset X)} (hℱ : IsDiffFamily G ℱ) (φ : GSpaceAut G X) :`
  `IsDiffFamily G (mapFamily φ ℱ)`
- `IsMinimal (G : Type*) (B : Finset X) : Prop := ∀ g : G, DiffFamily.finsetLexLe B (smulBlock g B)`
- `IsMinimized (G : Type*) (ℱ : Finset (Finset X)) : Prop := ∀ B ∈ ℱ, IsMinimal G B`
- `toLinerEquivOfLineFamilyEq {ℱ₁ ℱ₂ : Finset (Finset X)}`
  `(hℱ₁ : IsDiffFamily G ℱ₁) (hc₁ : ∀ B ∈ ℱ₁, 2 ≤ B.card)`
  `(hℱ₂ : IsDiffFamily G ℱ₂) (hc₂ : ∀ B ∈ ℱ₂, 2 ≤ B.card)`
  `(hline : lineFamily G ℱ₁ = lineFamily G ℱ₂) :`
  `@Liner.LinerEquiv X X (toLiner G ℱ₁ hℱ₁ hc₁) (toLiner G ℱ₂ hℱ₂ hc₂)`
- `toLinerEquivMapAut {ℱ : Finset (Finset X)} (hℱ : IsDiffFamily G ℱ)`
  `(hc : ∀ B ∈ ℱ, 2 ≤ B.card) (φ : GSpaceAut G X) :` (Thm `iso-min`)
  `@Liner.LinerEquiv X X (toLiner G ℱ hℱ hc) (toLiner G (mapFamily φ ℱ) (hℱ.map_aut φ) _)`

### `LeanGeom.Papers.GSpace.Completeness` (`namespace GSpace`)
- `exists_minimal_smulBlock [Finite G] (B : Finset X) : ∃ g : G, IsMinimal G (smulBlock g B)`
- `pairLexLe (p q : X × X) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)`
- `minPairFst (S : Finset (X × X)) (hS : S.Nonempty) : X`
- `minPairFst_filter_nonempty (S : Finset (X × X)) (hS : S.Nonempty) :`
  `(S.filter (fun p => p.1 = minPairFst S hS)).Nonempty`
- `minPairLex (S : Finset (X × X)) (hS : S.Nonempty) : X × X`
- `minPairLex_mem (S : Finset (X × X)) (hS : S.Nonempty) : minPairLex S hS ∈ S`
- `minPairLex_le (S : Finset (X × X)) (hS : S.Nonempty) {p : X × X} (hp : p ∈ S) :`
  `pairLexLe (minPairLex S hS) p`
- `min_pair_mem_minimal {Δ : Finset (X × X)} {B : Finset X} {a b : X}`
  `(hsymm : ∀ u v : X, (u, v) ∈ Δ → (v, u) ∈ Δ) (hab_ne : a ≠ b) (hab_notΔ : (a, b) ∉ Δ)`
  `(hab_min : ∀ u v : X, u ≠ v → (u, v) ∉ Δ → pairLexLe (a, b) (u, v))`
  `(hcard : 2 ≤ B.card) (hmin : IsMinimal G B) (hdisj : Disjoint (diffSet G B) Δ)`
  `(hab_diff : (a, b) ∈ diffSet G B) : a < b ∧ a ∈ B ∧ b ∈ B ∧ ∀ x ∈ B, x ≠ a → b ≤ x`
- `searchBlock (G : Type*) (k : ℕ) (Δ : Finset (X × X)) : ℕ → Finset X → X → Finset (Finset X)`
- `searchBlock_complete {k : ℕ} {Δ : Finset (X × X)} {B_target : Finset X}`
  `(hB_base : IsBaseBlock G B_target) (hB_card : B_target.card = k)`
  `(hdisj : Disjoint (diffSet G B_target) Δ) :`
  `∀ (fuel : ℕ) (B : Finset X) (prev : X), B ⊆ B_target → (B_target \ B).card ≤ fuel →`
  `(∀ r ∈ B_target \ B, prev < r) → B_target ∈ searchBlock G k Δ fuel B prev`
- `searchFamily (G : Type*) (k : ℕ) : ℕ → Finset (X × X) → Finset (Finset (Finset X))`
- `searchFamily_complete {k : ℕ} (hk : 2 ≤ k) {ℱ : Finset (Finset X)}`
  `(hℱ : IsDiffFamily G ℱ) (hcard : ∀ B ∈ ℱ, B.card = k) :`
  `∃ ℱ_found ∈ searchFamily G k ℱ.card ∅,`
  `∃ (hℱ' : IsDiffFamily G ℱ_found) (hc' : ∀ B ∈ ℱ_found, 2 ≤ B.card),`
  `Nonempty (@Liner.LinerEquiv X X (toLiner G ℱ hℱ _) (toLiner G ℱ_found hℱ' hc'))`

### `LeanGeom.Papers.GSpace.Aut` (`namespace GSpace`)
- `GSpaceAut.map_stabilizer (φ : GSpaceAut G X) (x : X) :`
  `(MulAction.stabilizer G x).map φ.autG.toMonoidHom = MulAction.stabilizer G (φ.toEquiv x)`
- `smul_eq_iff_of_map_stabilizer {x y : X} {α : G ≃* G}`
  `(hstab : (MulAction.stabilizer G x).map α.toMonoidHom = MulAction.stabilizer G y)`
  `(g₁ g₂ : G) : g₁ • x = g₂ • x ↔ α g₁ • y = α g₂ • y`
- `exists_gSpaceAut_of_orbit_reps {ι : Type*} (h : ι → X)`
  `(hcover : ∀ x : X, ∃ i : ι, ∃ g : G, g • h i = x)`
  `(hdisj : ∀ i j : ι, ∀ g : G, g • h i = h j → i = j)`
  `(α : G ≃* G) (π : ι ≃ ι) (f : ι → X)`
  `(hf_orb : ∀ i : ι, ∃ g : G, g • h (π i) = f i)`
  `(hstab : ∀ i : ι, (MulAction.stabilizer G (h i)).map α.toMonoidHom =`
  `MulAction.stabilizer G (f i)) :`
  `∃ φ : GSpaceAut G X, φ.autG = α ∧ (∀ i : ι, φ.toEquiv (h i) = f i) ∧`
  `∀ ψ : GSpaceAut G X, ψ.autG = α → (∀ i : ι, ψ.toEquiv (h i) = f i) → ψ.toEquiv = φ.toEquiv`
-/
