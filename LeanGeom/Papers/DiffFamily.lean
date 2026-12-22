import LeanGeom.Papers.DiffFamily.BaseBlock
import LeanGeom.Papers.DiffFamily.Minimality
import LeanGeom.Papers.DiffFamily.Search
import LeanGeom.Papers.DiffFamily.Completeness
import LeanGeom.Papers.DiffFamily.CyclicSearch
import LeanGeom.Papers.DiffFamily.AbelianSearch
import LeanGeom.Papers.DiffFamily.NonAbelianSearch
import LeanGeom.Papers.DiffFamily.MultiOrbit

/-!
# Difference Families on Finite Groups (Barrel)

Re-exports all formalization modules for I. Hetman,
*Algorithms for constructing difference families and Steiner systems S(2,k,v) on finite groups*,
together with verified pruning optimizations for cyclic, Abelian, non-Abelian, and multi-orbit
backtracking search.

## API Index

### `LeanGeom.Papers.DiffFamily.BaseBlock` (`namespace DiffFamily`)

Assumes `{G : Type*} [Group G] [DecidableEq G]` unless otherwise noted.

- `leftTrans (g : G) (B : Finset G) : Finset G := B.image (g * ·)`
- `rightTrans (B : Finset G) (g : G) : Finset G := B.image (· * g)`
- `@[simp] mem_leftTrans {g x : G} {B : Finset G} : x ∈ leftTrans g B ↔ g⁻¹ * x ∈ B`
- `@[simp] mem_rightTrans {g x : G} {B : Finset G} : x ∈ rightTrans B g ↔ x * g⁻¹ ∈ B`
- `@[simp] leftTrans_one (B : Finset G) : leftTrans (1 : G) B = B`
- `leftTrans_mul (g h : G) (B : Finset G) : leftTrans (g * h) B = leftTrans g (leftTrans h B)`
- `@[simp] card_leftTrans (g : G) (B : Finset G) : (leftTrans g B).card = B.card`
- `@[simp] card_rightTrans (B : Finset G) (g : G) : (rightTrans B g).card = B.card`
- `leftTrans_inter (g : G) (A B : Finset G) :`
  `leftTrans g (A ∩ B) = leftTrans g A ∩ leftTrans g B`
- `rightTrans_inter (A B : Finset G) (g : G) :`
  `rightTrans (A ∩ B) g = rightTrans A g ∩ rightTrans B g`
- `leftTrans_rightTrans (g h : G) (B : Finset G) :`
  `leftTrans g (rightTrans B h) = rightTrans (leftTrans g B) h`
- `leftTrans_nonempty {g : G} {B : Finset G} (hB : B.Nonempty) : (leftTrans g B).Nonempty`
- `rightTrans_nonempty {g : G} {B : Finset G} (hB : B.Nonempty) : (rightTrans B g).Nonempty`
- `IsBaseBlock (B : Finset G) : Prop :=`
  `B.Nonempty ∧ ∀ g : G, 1 < (B ∩ leftTrans g B).card → B = leftTrans g B` (Def 2.14)
- `IsBaseBlock.map_leftTrans {B : Finset G} (hB : IsBaseBlock B) (g : G) :`
  `IsBaseBlock (leftTrans g B)` (Prop 2.15)
- `IsBaseBlock.map_rightTrans {B : Finset G} (hB : IsBaseBlock B) (g : G) :`
  `IsBaseBlock (rightTrans B g)` (Prop 2.15)
- `stabilizer (B : Finset G) : Subgroup G` with `carrier := {g : G | leftTrans g B = B}` (Def 2.16)
- `@[simp] mem_stabilizer {g : G} {B : Finset G} : g ∈ stabilizer B ↔ leftTrans g B = B`
- `IsFull (B : Finset G) : Prop := stabilizer B = ⊥` (Def 2.16)
- `IsShort (B : Finset G) : Prop := stabilizer B ≠ ⊥` (Def 2.16)
- `IsCoset [Fintype G] (B : Finset G) : Prop := Fintype.card (stabilizer B) = B.card` (Def 2.16)
- `diffSet (B : Finset G) : Finset G := B.offDiag.image fun p => p.1⁻¹ * p.2` (Def 2.18)
- `mem_diffSet {d : G} {B : Finset G} :`
  `d ∈ diffSet B ↔ ∃ a ∈ B, ∃ c ∈ B, a ≠ c ∧ a⁻¹ * c = d`
- `one_not_mem_diffSet (B : Finset G) : (1 : G) ∉ diffSet B`
- `diffSet_leftTrans (g : G) (B : Finset G) : diffSet (leftTrans g B) = diffSet B` (Thm 2.19(1))
- `stabFinset [Fintype G] (B : Finset G) : Finset G :=`
  `Finset.univ.filter (fun g => leftTrans g B = B)`
- `card_stabFinset [Fintype G] (B : Finset G) :`
  `(stabFinset B).card = Fintype.card (stabilizer B)`
- `rightTrans_stabFinset_subset [Fintype G] {B : Finset G} {b : G} (hb : b ∈ B) :`
  `rightTrans (stabFinset B) b ⊆ B`
- `card_stabilizer_dvd [Fintype G] (B : Finset G) :`
  `Fintype.card (stabilizer B) ∣ B.card` (Thm 2.19(2))
- `IsBaseBlock.card_diffSet_of_isFull {B : Finset G} (hB : IsBaseBlock B) (hfull : IsFull B) :`
  `(diffSet B).card = B.card * (B.card - 1)` (Thm 2.19(4))
- `IsBaseBlock.card_diffSet_of_isCoset [Fintype G] {B : Finset G}`
  `(hB : IsBaseBlock B) (hcoset : IsCoset B) : (diffSet B).card = B.card - 1` (Thm 2.19(5))
- `IsBaseBlock.card_diffSet_mul_card_stabilizer [Fintype G] {B : Finset G} (hB : IsBaseBlock B) :`
  `(diffSet B).card * Fintype.card (stabilizer B) = B.card * (B.card - 1)`
- `IsBaseBlock.card_diffSet [Fintype G] {B : Finset G} (hB : IsBaseBlock B) :`
  `(diffSet B).card = B.card * (B.card - 1) / Fintype.card (stabilizer B)`
- `IsBaseBlock.conj_mem_stabilizer_of_sq_eq_one {B : Finset G} (hB : IsBaseBlock B)`
  `{g : G} (hg : g ∈ diffSet B) (hsq : g * g = 1) :`
  `∃ a ∈ B, a * g * a⁻¹ ∈ stabilizer B` (Thm 2.19(6))
- `IsBaseBlock.sq_ne_one_of_mem_diffSet_of_isFull {B : Finset G}`
  `(hB : IsBaseBlock B) (hfull : IsFull B) {g : G} (hg : g ∈ diffSet B) : g * g ≠ 1`
- `disjoint_diffSet_iff (B C : Finset G) :`
  `Disjoint (diffSet B) (diffSet C) ↔ ∀ g : G, (leftTrans g B ∩ C).card ≤ 1` (Thm 2.19(7))
- `IsBaseBlock.isFull_or_isCoset_of_comm [CommGroup G] [Fintype G] {B : Finset G}`
  `(hB : IsBaseBlock B) : IsFull B ∨ IsCoset B` (Thm 2.19(3))
- `IsBaseBlock.mem_stabilizer_of_sq_eq_one_of_comm [CommGroup G] {B : Finset G}`
  `(hB : IsBaseBlock B) {g : G} (hg : g ∈ diffSet B) (hsq : g * g = 1) :`
  `g ∈ stabilizer B` (Thm 2.19(6) Abelian)
- `familyDiffSet [Fintype G] (ℱ : Finset (Finset G)) : Finset G := ℱ.biUnion diffSet` (Def 2.20)
- `IsPrediffFamily [Fintype G] (ℱ : Finset (Finset G)) : Prop :=`
  `(∀ B ∈ ℱ, IsBaseBlock B) ∧ (ℱ : Set (Finset G)).PairwiseDisjoint diffSet` (Def 2.21)
- `IsDiffFamily [Fintype G] (ℱ : Finset (Finset G)) : Prop :=`
  `IsPrediffFamily ℱ ∧ familyDiffSet ℱ = Finset.univ.erase 1` (Def 2.21)
- `blockOrbit [Fintype G] (B : Finset G) : Set (Set G) :=`
  `{S | ∃ g : G, S = (leftTrans g B : Set G)}` (Def 2.22)
- `lineFamily [Fintype G] (ℱ : Finset (Finset G)) : Set (Set G) :=`
  `⋃ B ∈ ℱ, blockOrbit B` (Def 2.22)
- `toLiner [Fintype G] (ℱ : Finset (Finset G)) (hℱ : IsDiffFamily ℱ)`
  `(hcard : ∀ B ∈ ℱ, 2 ≤ B.card) : Liner G` (Thm 2.23)
- `toLiner_isLine_iff [Fintype G] (ℱ : Finset (Finset G)) (hℱ : IsDiffFamily ℱ)`
  `(hcard : ∀ B ∈ ℱ, 2 ≤ B.card) (S : Set G) :`
  `@Liner.IsLine G (toLiner ℱ hℱ hcard) S ↔ S ∈ lineFamily ℱ`

### `LeanGeom.Papers.DiffFamily.Minimality` (`namespace DiffFamily`)

- `invSet [Group G] [DecidableEq G] (B : Finset G) : Finset G := B.image Inv.inv`
- `@[simp] mem_invSet {x : G} {B : Finset G} : x ∈ invSet B ↔ x⁻¹ ∈ B`
- `@[simp] card_invSet (B : Finset G) : (invSet B).card = B.card`
- `@[simp] invSet_invSet (B : Finset G) : invSet (invSet B) = B`
- `invSet_nonempty {B : Finset G} (hB : B.Nonempty) : (invSet B).Nonempty`
- `invSet_leftTrans (g : G) (B : Finset G) :`
  `invSet (leftTrans g B) = rightTrans (invSet B) g⁻¹`
- `diffSet_invSet [CommGroup G] [DecidableEq G] (B : Finset G) :`
  `diffSet (invSet B) = diffSet B` (Prop 2.24)
- `IsBaseBlock.map_invSet [CommGroup G] [DecidableEq G] {B : Finset G}`
  `(hB : IsBaseBlock B) : IsBaseBlock (invSet B)`
- `finsetLexLt [LinearOrder G] (A B : Finset G) : Prop :=`
  `∃ x, x ∈ A ∧ x ∉ B ∧ ∀ y < x, (y ∈ A ↔ y ∈ B)`
- `finsetLexLe [LinearOrder G] (A B : Finset G) : Prop := A = B ∨ finsetLexLt A B`
- `finsetLexLe_refl (A : Finset G) : finsetLexLe A A`
- `finsetLexLt_irrefl (A : Finset G) : ¬ finsetLexLt A A`
- `finsetLexLt_asymm {A B : Finset G} (h : finsetLexLt A B) : ¬ finsetLexLt B A`
- `finsetLexLt_trans {A B C : Finset G}`
  `(hAB : finsetLexLt A B) (hBC : finsetLexLt B C) : finsetLexLt A C`
- `IsMinimalNonAbelian [LinearOrder G] [Group G] [DecidableEq G] (B : Finset G) : Prop :=`
  `∀ g : G, finsetLexLe B (leftTrans g B)` (Def 2.26)
- `IsMinimalAbelian [LinearOrder G] [CommGroup G] [DecidableEq G] (B : Finset G) : Prop :=`
  `∀ g : G, finsetLexLe B (leftTrans g B) ∧ finsetLexLe B (leftTrans g (invSet B))` (Def 2.25)
- `mapBlockAut [Group G] [DecidableEq G] (α : G ≃* G) (B : Finset G) : Finset G := B.image α`
- `mapFamilyAut [Group G] [DecidableEq G] (α : G ≃* G) (ℱ : Finset (Finset G)) :`
  `Finset (Finset G) := ℱ.image (mapBlockAut α)`
- `@[simp] mem_mapBlockAut {α : G ≃* G} {B : Finset G} {x : G} :`
  `x ∈ mapBlockAut α B ↔ α.symm x ∈ B`
- `@[simp] card_mapBlockAut (α : G ≃* G) (B : Finset G) : (mapBlockAut α B).card = B.card`
- `mapBlockAut_leftTrans (α : G ≃* G) (g : G) (B : Finset G) :`
  `mapBlockAut α (leftTrans g B) = leftTrans (α g) (mapBlockAut α B)`
- `diffSet_mapBlockAut (α : G ≃* G) (B : Finset G) :`
  `diffSet (mapBlockAut α B) = (diffSet B).image α`
- `IsBaseBlock.map_aut {B : Finset G} (hB : IsBaseBlock B) (α : G ≃* G) :`
  `IsBaseBlock (mapBlockAut α B)`
- `IsDiffFamily.map_aut [Fintype G] {ℱ : Finset (Finset G)} (hℱ : IsDiffFamily ℱ) (α : G ≃* G) :`
  `IsDiffFamily (mapFamilyAut α ℱ)`
- `lineFamily_leftTrans_replace [Fintype G] {ℱ : Finset (Finset G)} (g : Finset G → G) :`
  `lineFamily (ℱ.image (fun B => leftTrans (g B) B)) = lineFamily ℱ`
- `toLinerEquivOfLineFamilyEq [Fintype G] {ℱ₁ ℱ₂ : Finset (Finset G)}`
  `(hℱ₁ : IsDiffFamily ℱ₁) (hc₁ : ∀ B ∈ ℱ₁, 2 ≤ B.card)`
  `(hℱ₂ : IsDiffFamily ℱ₂) (hc₂ : ∀ B ∈ ℱ₂, 2 ≤ B.card)`
  `(hline : lineFamily ℱ₁ = lineFamily ℱ₂) :`
  `@Liner.LinerEquiv G G (toLiner ℱ₁ hℱ₁ hc₁) (toLiner ℱ₂ hℱ₂ hc₂)`
- `toLinerEquivMapAut [Fintype G] {ℱ : Finset (Finset G)} (hℱ : IsDiffFamily ℱ)`
  `(hc : ∀ B ∈ ℱ, 2 ≤ B.card) (α : G ≃* G) :`
  `@Liner.LinerEquiv G G (toLiner ℱ hℱ hc) (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) _)` (Thm 2.30)
- `IsMirror [CommGroup G] [Fintype G] [DecidableEq G] (ℱ ℱ' : Finset (Finset G)) : Prop :=`
  `∃ μ : Finset G → Bool, ℱ' = ℱ.image (fun B => if μ B then invSet B else B)` (Def 2.28)
- `IsDiffFamily.of_mirror [CommGroup G] [Fintype G] [DecidableEq G]`
  `{ℱ ℱ' : Finset (Finset G)} (hℱ : IsDiffFamily ℱ) (hm : IsMirror ℱ ℱ') : IsDiffFamily ℱ'`

### `LeanGeom.Papers.DiffFamily.Search` (`namespace DiffFamily`)

Assumes `{G : Type*} [Group G] [Fintype G] [DecidableEq G]` unless otherwise noted.

- `sqrtSet (A : Finset G) : Finset G := Finset.univ.filter (fun g => g * g ∈ A)`
- `@[simp] mem_sqrtSet {g : G} {A : Finset G} : g ∈ sqrtSet A ↔ g * g ∈ A`
- `setMul (A B : Finset G) : Finset G := A.biUnion (fun a => B.image (a * ·))`
- `@[simp] mem_setMul {y : G} {A B : Finset G} : y ∈ setMul A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = y`
- `structure SearchState (G : Type*)` with fields `B : Finset G`, `Δ : Finset G`, `W : Finset G`
- `accept (st : SearchState G) (x : G) : SearchState G` (Algorithm 1):
  `⟨insert x st.B, Δ', st.W \ forbidden⟩`
- `IsValidExt (B Δ : Finset G) (y : G) : Prop :=`
  `(∀ b ∈ B, b⁻¹ * y ∉ Δ) ∧ (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁⁻¹ * y ≠ y⁻¹ * b₂)`
- `structure SearchInv (st : SearchState G) : Prop` with fields:
  - `one_mem_Δ : (1 : G) ∈ st.Δ`
  - `Δ_symm : ∀ g ∈ st.Δ, g⁻¹ ∈ st.Δ`
  - `involution_mem_Δ : ∀ g : G, g * g = 1 → g ∈ st.Δ`
  - `diffSet_subset_Δ : diffSet st.B ⊆ st.Δ`
  - `W_eq : ∀ y : G, y ∈ st.W ↔ IsValidExt st.B st.Δ y`
- `mem_leftTrans_sqrtSet_singleton {a b y : G} :`
  `y ∈ leftTrans a (sqrtSet {a⁻¹ * b}) ↔ a⁻¹ * y = y⁻¹ * b`
- `mem_sqrtSet_singleton_iff {a b y : G} :`
  `a⁻¹ * y ∈ sqrtSet {a⁻¹ * b} ↔ a⁻¹ * y = y⁻¹ * b`
- `accept_preserves_inv {st : SearchState G} (hst : SearchInv st) {x : G} (hx : x ∈ st.W) :`
  `SearchInv (accept st x)`
- `isBaseBlock_and_isFull_of_card_diffSet {B : Finset G} (hB : B.Nonempty)`
  `(hcard : (diffSet B).card = B.card * (B.card - 1)) : IsBaseBlock B ∧ IsFull B`

### `LeanGeom.Papers.DiffFamily.Completeness` (`namespace DiffFamily`)

- `finsetLexLe_total [LinearOrder G] (A B : Finset G) : finsetLexLe A B ∨ finsetLexLe B A`
- `finsetLexLe_trans [LinearOrder G] {A B C : Finset G}`
  `(hAB : finsetLexLe A B) (hBC : finsetLexLe B C) : finsetLexLe A C`
- `exists_finsetLexLe_min [LinearOrder G] (S : Finset (Finset G)) (hS : S.Nonempty) :`
  `∃ M ∈ S, ∀ A ∈ S, finsetLexLe M A`
- `exists_minimal_leftTrans [LinearOrder G] [Group G] [Finite G] [DecidableEq G] (B : Finset G) :`
  `∃ g : G, IsMinimalNonAbelian (leftTrans g B)`
- `one_mem_of_isMinimalNonAbelian [LinearOrder G] [Group G] [DecidableEq G]`
  `(h1 : ∀ x : G, (1 : G) ≤ x) {B : Finset G} (hB : B.Nonempty)`
  `(hmin : IsMinimalNonAbelian B) : (1 : G) ∈ B`
- `initBlockState [Group G] [Fintype G] [DecidableEq G] (Δ : Finset G) : SearchState G :=`
  `⟨{1}, Δ, Finset.univ.filter (fun y => y ∉ Δ)⟩`
- `initBlockState_inv [Group G] [Fintype G] [DecidableEq G] {Δ : Finset G}`
  `(h1 : (1 : G) ∈ Δ) (hsymm : ∀ g ∈ Δ, g⁻¹ ∈ Δ)`
  `(hinv : ∀ g : G, g * g = 1 → g ∈ Δ) : SearchInv (initBlockState Δ)`
- `searchBlock [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `(st : SearchState G) (prev : G) : ℕ → Finset (SearchState G)` (Algorithm 2):
  `| 0 => {st} | n + 1 =>`
  `(st.W.filter (fun x => prev < x)).biUnion (fun x => searchBlock (accept st x) x n)`
- `diffSet_insert_of_not_mem [Group G] [DecidableEq G] {x : G} {B : Finset G} (hx : x ∉ B) :`
  `diffSet (insert x B) =`
  `diffSet B ∪ (B.image (fun val => val⁻¹ * x) ∪ B.image (fun val => x⁻¹ * val))`
- `full_baseBlock_diff_inj [Group G] [DecidableEq G] {B : Finset G}`
  `(hB : IsBaseBlock B) (hfull : IsFull B) {a b c d : G}`
  `(ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)`
  `(hab : a ≠ b) (heq : a⁻¹ * b = c⁻¹ * d) : a = c ∧ b = d`
- `searchBlock_complete_aux [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `{B Δ₀ : Finset G} (hB : IsBaseBlock B) (hfull : IsFull B) (hdisj : Disjoint (diffSet B) Δ₀) :`
  `∀ (n : ℕ) (st : SearchState G) (prev : G), SearchInv st → st.B ⊆ B →`
  `st.Δ = Δ₀ ∪ diffSet st.B → (B \ st.B).card = n → (∀ r ∈ B \ st.B, prev < r) →`
  `∃ st' ∈ searchBlock st prev n, st'.B = B ∧ st'.Δ = Δ₀ ∪ diffSet B`
- `searchBlock_complete [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `(h1min : ∀ x : G, (1 : G) ≤ x) {Δ B : Finset G} (h1Δ : (1 : G) ∈ Δ)`
  `(hsymm : ∀ g ∈ Δ, g⁻¹ ∈ Δ) (hinv : ∀ g : G, g * g = 1 → g ∈ Δ)`
  `(hB : IsBaseBlock B) (hfull : IsFull B) (h1B : (1 : G) ∈ B) (hdisj : Disjoint (diffSet B) Δ) :`
  `∃ st ∈ searchBlock (initBlockState Δ) 1 (B.card - 1), st.B = B ∧ st.Δ = Δ ∪ diffSet B`
- `searchFamily [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `(k : ℕ) (Δ : Finset G) : ℕ → Finset (Finset (Finset G))` (Algorithm 3):
  `| 0 => if Δ = Finset.univ then {∅} else ∅`
  `| m + 1 => (searchBlock (initBlockState Δ) 1 (k - 1)).biUnion`
  `(fun st => (searchFamily k st.Δ m).image (insert st.B))`
- `searchFamily_complete_aux [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `(h1min : ∀ x : G, (1 : G) ≤ x) {k : ℕ} : ∀ (m : ℕ) (Δ : Finset G) (ℱ_rem : Finset (Finset G)),`
  `ℱ_rem.card = m → (1 : G) ∈ Δ → (∀ g ∈ Δ, g⁻¹ ∈ Δ) → (∀ g : G, g * g = 1 → g ∈ Δ) →`
  `(∀ B ∈ ℱ_rem, IsBaseBlock B ∧ IsFull B ∧ (1 : G) ∈ B ∧ B.card = k) →`
  `(ℱ_rem : Set (Finset G)).Pairwise (fun B₁ B₂ => Disjoint (diffSet B₁) (diffSet B₂)) →`
  `Disjoint (familyDiffSet ℱ_rem) Δ → Δ ∪ familyDiffSet ℱ_rem = Finset.univ →`
  `ℱ_rem ∈ searchFamily k Δ m`
- `searchFamily_complete [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `(h1min : ∀ x : G, (1 : G) ≤ x) {k : ℕ} (hk : 2 ≤ k) {ℱ₀ ℱ_full : Finset (Finset G)}`
  `(hdisjℱ : Disjoint ℱ₀ ℱ_full) (hℱ : IsDiffFamily (ℱ₀ ∪ ℱ_full))`
  `(hc : ∀ B ∈ ℱ₀ ∪ ℱ_full, 2 ≤ B.card) (hfull : ∀ B ∈ ℱ_full, IsFull B ∧ B.card = k)`
  `(hinv : ∀ g : G, g * g = 1 → g ∈ insert 1 (familyDiffSet ℱ₀)) :`
  `∃ ℱ_found ∈ searchFamily k (insert 1 (familyDiffSet ℱ₀)) ℱ_full.card,`
  `∃ (hℱ' : IsDiffFamily (ℱ₀ ∪ ℱ_found)) (hc' : ∀ B ∈ ℱ₀ ∪ ℱ_found, 2 ≤ B.card),`
  `Nonempty (@Liner.LinerEquiv G G (toLiner (ℱ₀ ∪ ℱ_full) hℱ hc) (toLiner (ℱ₀ ∪ ℱ_found) hℱ' hc'))`

### `LeanGeom.Papers.DiffFamily.CyclicSearch` (`namespace DiffFamily.Cyclic`)

- `cycDiff (v a b : ℕ) : ℕ := if b ≤ a then a - b else a + v - b`
- `HasDistinctCycDiffs (v : ℕ) {k : ℕ} (b : Fin k → ℕ) : Prop :=`
  `∀ i j i' j' : Fin k, i ≠ j → i' ≠ j' →`
  `cycDiff v (b j) (b i) = cycDiff v (b j') (b i') → i = i' ∧ j = j'`
- `cyclic_mirror_ne {v k : ℕ} (hk : 3 ≤ k) {b : Fin k → ℕ}`
  `(hb0 : b ⟨0, by omega⟩ = 0) (hmono : StrictMono b) (hdist : HasDistinctCycDiffs v b) :`
  `b ⟨2, by omega⟩ ≠ b ⟨1, by omega⟩ + v - b ⟨k - 1, by omega⟩`
- `cyclic_mirror_bound {v k : ℕ} (hk : 3 ≤ k) {b : Fin k → ℕ}`
  `(hb0 : b ⟨0, by omega⟩ = 0) (hmono : StrictMono b) (hlt : ∀ i, b i < v)`
  `(hdist : HasDistinctCycDiffs v b)`
  `(hmir : b ⟨2, by omega⟩ ≤ b ⟨1, by omega⟩ + v - b ⟨k - 1, by omega⟩) :`
  `b ⟨k - 1, by omega⟩ < v - b ⟨2, by omega⟩ + b ⟨1, by omega⟩`
- `sum_smallest_le_sum {A M S : Finset ℕ} (hSA : S ⊆ A) (hcard : M.card = S.card)`
  `(hmin : ∀ x ∈ M, ∀ y ∈ A \ M, x ≤ y) : ∑ x ∈ M, x ≤ ∑ y ∈ S, y`
- `sum_smallest_mono {A A' M M' : Finset ℕ} {r : ℕ} (hA'A : A' ⊆ A) (hM'A' : M' ⊆ A')`
  `(hMcard : M.card = r) (hM'card : M'.card = r) (hmin : ∀ x ∈ M, ∀ y ∈ A \ M, x ≤ y) :`
  `∑ x ∈ M, x ≤ ∑ y ∈ M', y`
- `sum_consecutive_gaps {r : ℕ} {f : ℕ → ℕ} (hmono : ∀ i < r, f i < f (i + 1)) :`
  `∑ i ∈ Finset.range r, (f (i + 1) - f i) = f r - f 0`
- `minMidSpace_le_gap {A M : Finset ℕ} {r : ℕ} {f : ℕ → ℕ}`
  `(hMcard : M.card = r) (hmin : ∀ x ∈ M, ∀ y ∈ A \ M, x ≤ y)`
  `(hmono : ∀ i < r, f i < f (i + 1)) (hgapMem : ∀ i < r, f (i + 1) - f i ∈ A)`
  `(hgapInj : ∀ i < r, ∀ j < r, f (i + 1) - f i = f (j + 1) - f j → i = j) :`
  `∑ x ∈ M, x ≤ f r - f 0`
- `cyclic_idx2_upper_bound {v b1 el bLast minMidSpace : ℕ}`
  `(hMir : bLast < v - el + b1) (hGap : minMidSpace ≤ bLast - el)`
  `(hElLt : el ≤ bLast) (hElV : el < v) : el < (v + (b1 + 1) - minMidSpace) / 2`
- `cyclic_general_upper_bound {el bLast lastEl minMidSpace : ℕ}`
  `(hLast : bLast ≤ lastEl) (hGap : minMidSpace ≤ bLast - el) (hElLt : el ≤ bLast) :`
  `el ≤ lastEl - minMidSpace`
- `cyclic_lookahead_bound {el limit r : ℕ} {blackList filter : Finset ℕ} {y : Fin r → ℕ}`
  `(hmono : StrictMono y) (hgt : ∀ j, el < y j) (hlt : ∀ j, y j < limit)`
  `(hbl : ∀ j, y j ∉ blackList) (hfl : ∀ j, y j - el ∉ filter) :`
  `r ≤ ((Finset.Ioo el limit).filter (fun x => x ∉ blackList ∧ x - el ∉ filter)).card`
- `cyclic_midpoint_iff {v val el y : ℕ} (hval : val < el) (hy : el < y) (hyv : y < v) :`
  `cycDiff v y val = cycDiff v el y ↔ 2 * y = el + val + v`
- `cyclic_outDiff_symm (v el bi bj : ℕ) : bj + (v - el + bi) = bi + (v - el + bj)`
- `cyclic_forward_diff_iff {v bi bj el y : ℕ}`
  `(hbi : bi < v) (hbj : bj < v) (hel : el < v) (hy : y < v) :`
  `cycDiff v y bj = cycDiff v el bi ↔ cycDiff v y el = cycDiff v bj bi`
- `cyclic_accept_diff_conflict {v el bi bj y : ℕ}`
  `(hbi : bi < el) (hbj : bj < el) (hy : el < y) (hyv : y < v) :`
  `(cycDiff v y bj = cycDiff v el bi → bi < bj ∧ y - el = bj - bi) ∧`
  `(cycDiff v y bj = cycDiff v bi el → y = bj + (v - el + bi))`
- `not_dvd_cycDiff_of_mod_inj {v d a b : ℕ} (hdv : d ∣ v) (hbv : b < v) (hmod : a % d ≠ b % d) :`
  `¬ (d ∣ cycDiff v a b)`
- `multiOrbit_unmerged_obstruction {v d : ℕ} (hd : 0 < d) (hdv : d ∣ v)`
  `{H : Finset ℕ} {ℱ : Finset (Finset ℕ)} (hHcard : H.card ≤ d - 1)`
  `(hBlt : ∀ B ∈ ℱ, ∀ x ∈ B, x < v) (hBmod : ∀ B ∈ ℱ, Set.InjOn (· % d) (B : Set ℕ))`
  `(hcover : ∀ x, 0 < x → x < v → d ∣ x →`
  `  x ∈ H ∨ ∃ B ∈ ℱ, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ cycDiff v a b = x) : v ≤ d * d`

### `LeanGeom.Papers.DiffFamily.AbelianSearch` (`namespace DiffFamily.Abelian`)

- `exists_leftTrans_min_unused [Group G] [LinearOrder G] [DecidableEq G]`
  `{Δ B : Finset G} {m : G} (hmMin : ∀ x : G, x ∉ Δ → m ≤ x)`
  `(hdisj : Disjoint (diffSet B) Δ) (hmDiff : m ∈ diffSet B) :`
  `∃ g : G, (1 : G) ∈ leftTrans g B ∧ m ∈ leftTrans g B ∧ ∀ x ∈ leftTrans g B, x ≠ 1 → m ≤ x`
- `abelianMirror [CommGroup G] [DecidableEq G] (b1 : G) (B : Finset G) : Finset G :=`
  `leftTrans b1 (invSet B)`
- `@[simp] mem_abelianMirror {b1 x : G} {B : Finset G} :`
  `x ∈ abelianMirror b1 B ↔ b1 * x⁻¹ ∈ B`
- `diffSet_abelianMirror (b1 : G) (B : Finset G) : diffSet (abelianMirror b1 B) = diffSet B`
- `abelianMirror_invol (b1 : G) (B : Finset G) : abelianMirror b1 (abelianMirror b1 B) = B`
- `one_mem_abelianMirror {b1 : G} {B : Finset G} (hb1 : b1 ∈ B) : (1 : G) ∈ abelianMirror b1 B`
- `b1_mem_abelianMirror {b1 : G} {B : Finset G} (h1 : (1 : G) ∈ B) : b1 ∈ abelianMirror b1 B`
- `abelian_mirror_ne [CommGroup G] [DecidableEq G] {B : Finset G}`
  `(hB : IsBaseBlock B) (hfull : IsFull B) {b1 b2 : G}`
  `(h1 : (1 : G) ∈ B) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B) (h12 : (1 : G) ≠ b2) : b2 ≠ b1 * b2⁻¹`
- `mirrorMask [CommGroup G] [LinearOrder G] [Fintype G] (b1 el : G) : Finset G :=`
  `Finset.univ.filter (fun y => b1 < b1 * y⁻¹ ∧ b1 * y⁻¹ < el)`
- `@[simp] mem_mirrorMask {b1 el y : G} : y ∈ mirrorMask b1 el ↔ b1 < b1 * y⁻¹ ∧ b1 * y⁻¹ < el`
- `not_mem_mirrorMask_of_lexLe [CommGroup G] [LinearOrder G] [Fintype G] [DecidableEq G]`
  `{B : Finset G} {b1 b2 : G} (h1 : (1 : G) ∈ B) (hb1 : b1 ∈ B) (h1lt : (1 : G) < b1)`
  `(hb2min : ∀ x ∈ B, x ≠ 1 → x ≠ b1 → b2 ≤ x)`
  `(hlex : finsetLexLe B (abelianMirror b1 B)) : ∀ y ∈ B, y ∉ mirrorMask b1 b2`
- `abelian_lookahead_bound [Group G] [LinearOrder G] [DecidableEq G]`
  `{st : SearchState G} {el : G} {mask S : Finset G} {r : ℕ}`
  `(hScard : S.card = r) (hSW : S ⊆ st.W) (hSgt : ∀ y ∈ S, el < y)`
  `(hSdiff : ∀ y ∈ S, el⁻¹ * y ∉ st.Δ) (hSmask : ∀ y ∈ S, y ∉ mask) :`
  `r ≤ (st.W.filter (fun y => el < y ∧ el⁻¹ * y ∉ st.Δ ∧ y ∉ mask)).card`
- `shortBlock_orbit_equiv [Group G] [Fintype G] [DecidableEq G]`
  `{ℱ : Finset (Finset G)} {H : Finset G} (hℱ : IsDiffFamily ℱ)`
  `(hc : ∀ B ∈ ℱ, 2 ≤ B.card) (hH : H ∈ ℱ) (α : G ≃* G) :`
  `mapBlockAut α H ∈ mapFamilyAut α ℱ ∧`
  `Nonempty (@Liner.LinerEquiv G G (toLiner ℱ hℱ hc) (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) _))`
- `mapFamilyAut_insert_of_stab [Group G] [DecidableEq G]`
  `{H : Finset G} {ℱ_full : Finset (Finset G)} {α : G ≃* G} (hstab : mapBlockAut α H = H) :`
  `mapFamilyAut α (insert H ℱ_full) = insert H (mapFamilyAut α ℱ_full)`
- `finsetLexLt_of_prefix [LinearOrder G] [DecidableEq G] {P B Q C : Finset G}`
  `(hPB : P ⊆ B) (hQC : Q ⊆ C) (hcard : Q.card = P.card)`
  `(hpref : ∀ p ∈ P, ∀ b ∈ B \ P, p < b) (hlt : finsetLexLt Q P) : finsetLexLt C B`
- `isMinimalPrefix_pruning [LinearOrder G] [DecidableEq G] [Group G] {P B : Finset G}`
  `(hPB : P ⊆ B) (hpref : ∀ p ∈ P, ∀ b ∈ B \ P, p < b) (α : G ≃* G) (s : G)`
  `(hlt : finsetLexLt (mapBlockAut α (leftTrans s⁻¹ P)) P) :`
  `finsetLexLt (mapBlockAut α (leftTrans s⁻¹ B)) B`

### `LeanGeom.Papers.DiffFamily.NonAbelianSearch` (`namespace DiffFamily.NonAbelian`)

- `isBaseBlock_and_stabilizer_eq_of_card_diffSet [Group G] [Fintype G] [DecidableEq G]`
  `{H : Subgroup G} [DecidablePred (· ∈ H)] {B : Finset G} (hBne : B.Nonempty)`
  `(hH : ∀ h ∈ H, leftTrans h B = B)`
  `(hcard : (diffSet B).card * Fintype.card H = B.card * (B.card - 1)) :`
  `IsBaseBlock B ∧ stabilizer B = H`
- `IsBaseBlock.sub_coset_union [Group G] [Fintype G] [DecidableEq G] {B B' : Finset G}`
  `(hB : IsBaseBlock B) (hsub : B' ⊆ B) (hcard : 2 ≤ B'.card)`
  `(hinv : ∀ h ∈ stabilizer B, leftTrans h B' = B') :`
  `IsBaseBlock B' ∧ stabilizer B' = stabilizer B ∧`
  `(diffSet B').card * Fintype.card (stabilizer B) = B'.card * (B'.card - 1)`
- `clique_fast_reject [LinearOrder α] [DecidableEq α] {C : Finset α} (hC : C.Nonempty)`
  `(π : α ≃ α) {x : α} (hx : x ∈ C) (hlt : π x < C.min' hC) : finsetLexLt (C.image π) C`
- `clique_fstStab_minimal [LinearOrder α] [DecidableEq α] {C : Finset α} {c0 c1 : α}`
  `(hc0 : c0 ∈ C) (hc1 : c1 ∈ C) (h01 : c0 < c1) (hmin : ∀ x ∈ C, x ≠ c0 → c1 ≤ x)`
  `(π : α ≃ α) (hfix : π c0 = c0) (hlt : π c1 < c1) : finsetLexLt (C.image π) C`
- `dfsCliques_involution_bound [LinearOrder α] [DecidableEq α]`
  `{C avail coversInv : Finset α} (hC : C.Nonempty) (hsub : C ⊆ avail)`
  `{j : α} (hjC : j ∈ C) (hjCov : j ∈ coversInv) :`
  `C.min' hC ≤ (avail ∩ coversInv).max' ⟨j, Finset.mem_inter.mpr ⟨hsub hjC, hjCov⟩⟩`

### `LeanGeom.Papers.DiffFamily.MultiOrbit` (`namespace DiffFamily.MultiOrbit`)

- `infLine (L : Set Ω) : Set (G ⊕ Ω) := Sum.inr '' L`
- `@[simp] inl_not_mem_infLine {x : G} {L : Set Ω} : (Sum.inl x : G ⊕ Ω) ∉ infLine L`
- `@[simp] inr_mem_infLine {ω : Ω} {L : Set Ω} : (Sum.inr ω : G ⊕ Ω) ∈ infLine L ↔ ω ∈ L`
- `finiteLine [Group G] [DecidableEq G] (g : G) (B : Finset G) : Set (G ⊕ Ω) :=`
  `Sum.inl '' (leftTrans g B : Set G)`
- `@[simp] inl_mem_finiteLine {g x : G} {B : Finset G} :`
  `(Sum.inl x : G ⊕ Ω) ∈ finiteLine g B ↔ g⁻¹ * x ∈ B`
- `@[simp] inr_not_mem_finiteLine {g : G} {B : Finset G} {ω : Ω} :`
  `(Sum.inr ω : G ⊕ Ω) ∉ finiteLine g B`
- `mixedLine [Group G] [DecidableEq G] [MulAction G Ω]`
  `(g : G) (B : Finset G) (ω : Ω) : Set (G ⊕ Ω) :=`
  `Sum.inl '' (leftTrans g B : Set G) ∪ {Sum.inr (g • ω)}`
- `@[simp] inl_mem_mixedLine {g x : G} {B : Finset G} {ω : Ω} :`
  `(Sum.inl x : G ⊕ Ω) ∈ mixedLine g B ω ↔ g⁻¹ * x ∈ B`
- `@[simp] inr_mem_mixedLine {g : G} {B : Finset G} {ω ω' : Ω} :`
  `(Sum.inr ω' : G ⊕ Ω) ∈ mixedLine g B ω ↔ ω' = g • ω`
- `multiOrbitLineFamily [Group G] [DecidableEq G] [MulAction G Ω]`
  `(ℱ : Finset (Finset G)) (ℳ : Finset (Finset G × Ω)) (linesΩ : Set (Set Ω)) :`
  `Set (Set (G ⊕ Ω)) :=`
  `(⋃ B ∈ ℱ, {S | ∃ g : G, S = finiteLine g B}) ∪`
  `(⋃ p ∈ ℳ, {S | ∃ g : G, S = mixedLine g p.1 p.2}) ∪ (⋃ L ∈ linesΩ, {infLine L})`
- `infResidues [Group G] [DecidableEq Ω] [MulAction G Ω] (B : Finset G) (ω : Ω) : Finset Ω :=`
  `B.image (fun b => b⁻¹ • ω)`
- `@[simp] mem_infResidues {ω' : Ω} {B : Finset G} {ω : Ω} :`
  `ω' ∈ infResidues B ω ↔ ∃ b ∈ B, b⁻¹ • ω = ω'`
- `structure IsMultiOrbitDiffFamily [Group G] [Fintype G] [DecidableEq G]`
  `[Fintype Ω] [DecidableEq Ω] [MulAction G Ω]`
  `(ℱ : Finset (Finset G)) (ℳ : Finset (Finset G × Ω)) : Prop` with fields:
  - `fin_base : ∀ B ∈ ℱ, IsBaseBlock B`
  - `fin_card : ∀ B ∈ ℱ, 2 ≤ B.card`
  - `mix_base : ∀ p ∈ ℳ, IsBaseBlock p.1`
  - `mix_stab : ∀ p ∈ ℳ, ∀ g ∈ stabilizer p.1, g • p.2 = p.2`
  - `mix_fiber : ∀ p ∈ ℳ, ∀ b₁ ∈ p.1, ∀ b₂ ∈ p.1, b₁⁻¹ • p.2 =`
     `b₂⁻¹ • p.2 → b₁ * b₂⁻¹ ∈ stabilizer p.1`
  - `fin_disj : (ℱ : Set (Finset G)).PairwiseDisjoint diffSet`
  - `mix_disj : (ℳ : Set (Finset G × Ω)).PairwiseDisjoint (fun p => diffSet p.1)`
  - `cross_disj : ∀ B ∈ ℱ, ∀ p ∈ ℳ, Disjoint (diffSet B) (diffSet p.1)`
  - `diff_cover : familyDiffSet ℱ ∪ ℳ.biUnion (fun p => diffSet p.1) = Finset.univ.erase 1`
  - `inf_disj : (ℳ : Set (Finset G × Ω)).PairwiseDisjoint (fun p => infResidues p.1 p.2)`
  - `inf_cover : ℳ.biUnion (fun p => infResidues p.1 p.2) = Finset.univ`
- `toLiner [Group G] [Fintype G] [DecidableEq G] [Fintype Ω] [DecidableEq Ω] [MulAction G Ω]`
  `(ℱ : Finset (Finset G)) (ℳ : Finset (Finset G × Ω)) (linesΩ : Set (Set Ω))`
  `(hℱℳ : IsMultiOrbitDiffFamily ℱ ℳ)`
  `(hΩ_unique : ∀ ω₁ ω₂ : Ω, ω₁ ≠ ω₂ → ∃! L, L ∈ linesΩ ∧ ω₁ ∈ L ∧ ω₂ ∈ L)`
  `(hΩ_card : ∀ L ∈ linesΩ, ∃ ω₁ ω₂ : Ω, ω₁ ≠ ω₂ ∧ ω₁ ∈ L ∧ ω₂ ∈ L) : Liner (G ⊕ Ω)`
- `toLiner_isLine_iff` (same binders + `(S : Set (G ⊕ Ω))`):
  `@Liner.IsLine (G ⊕ Ω) (toLiner ℱ ℳ linesΩ hℱℳ hΩ_unique hΩ_card) S ↔`
  `S ∈ multiOrbitLineFamily ℱ ℳ linesΩ`
- `toOneRotationalLiner [Group G] [Fintype G] [DecidableEq G]`
  `(ℱ : Finset (Finset G)) (H : Finset G) (hℱ : IsPrediffFamily ℱ)`
  `(hcard : ∀ B ∈ ℱ, 2 ≤ B.card) (hH : IsBaseBlock H)`
  `(hHfib : ∀ b₁ ∈ H, ∀ b₂ ∈ H, b₁ * b₂⁻¹ ∈ stabilizer H)`
  `(hcross : ∀ B ∈ ℱ, Disjoint (diffSet B) (diffSet H))`
  `(hcover : familyDiffSet ℱ ∪ diffSet H = Finset.univ.erase 1) : Liner (G ⊕ Unit)`
-/
