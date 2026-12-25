import LeanGeom.Liner.Scalars.AffineEquiv
import LeanGeom.Liner.Scalars.Portions
import LeanGeom.Liner.Scalars.Homotheties
import LeanGeom.Liner.Scalars.ScalarCorps

/-!
# Portions and Scalars in Affine Spaces (Chapter 16)

Topic barrel re-exporting Chapter 16 (§16.1–16.11) of *Liner Geometry*.
All declarations below live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted.

## `LeanGeom.Liner.Scalars.AffineEquiv` (§16.1–16.2)

### §16.1. Affine equivalence of line triples in affine spaces
* `def IsLineTriple (a b c : X) : Prop := a ≠ c ∧ b ∈ line a c`
* `lemma IsLineTriple.ne {a b c : X} (h : IsLineTriple a b c) : a ≠ c`
* `lemma IsLineTriple.mem {a b c : X} (h : IsLineTriple a b c) : b ∈ line a c`
* `lemma IsLineTriple.isLine {a b c : X} (h : IsLineTriple a b c) : IsLine (line a c)`
* `lemma IsLineTriple.reverse {a b c : X} (h : IsLineTriple a b c) : IsLineTriple c b a`
* `lemma IsLineTriple.left_self {a c : X} (hac : a ≠ c) : IsLineTriple a a c`
* `lemma IsLineTriple.right_self {a c : X} (hac : a ≠ c) : IsLineTriple a c c`
* `lemma IsLineTriple.swap_right {a b c : X} (h : IsLineTriple a b c) (hab : a ≠ b) :`
    `IsLineTriple a c b`
* `def AffEquiv (a b c x y z : X) : Prop :=` (Def 16.1.1)
    `∃ A : Set (X × X), IsLineAffinity A ∧ (a, x) ∈ A ∧ (b, y) ∈ A ∧ (c, z) ∈ A`
* `lemma IsLineAffinity.dom_eq_line {A : Set (X × X)} (hA : IsLineAffinity A)`
    `{a c x z : X} (hac : a ≠ c) (hax : (a, x) ∈ A) (hcz : (c, z) ∈ A) :`
    `Prod.fst '' A = line a c`
* `lemma IsLineAffinity.rng_eq_line {A : Set (X × X)} (hA : IsLineAffinity A)`
    `{a c x z : X} (hac : a ≠ c) (hax : (a, x) ∈ A) (hcz : (c, z) ∈ A) :`
    `Prod.snd '' A = line x z`
* `lemma IsLineAffinity.relInv (hAffSp : IsAffineSpace X) {A : Set (X × X)}`
    `(hA : IsLineAffinity A) : IsLineAffinity (relInv A)`
* `lemma IsLineAffinity.comp {A B : Set (X × X)} (hA : IsLineAffinity A)`
    `(hB : IsLineAffinity B) (hmid : Prod.snd '' A = Prod.fst '' B) :`
    `IsLineAffinity (relComp B A)`
* `lemma idRel_isLineAffinity (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :`
    `IsLineAffinity (idRel L)`
* `lemma AffEquiv.isLineTriple_right {a b c x y z : X} (habc : IsLineTriple a b c)`
    `(h : AffEquiv a b c x y z) : IsLineTriple x y z`
* `theorem AffEquiv.refl (hAffSp : IsAffineSpace X) {a b c : X}` (Prop 16.1.2 (1))
    `(h : IsLineTriple a b c) : AffEquiv a b c a b c`
* `theorem AffEquiv.symm (hAffSp : IsAffineSpace X) {a b c u v w : X}` (Prop 16.1.2 (2))
    `(h : AffEquiv a b c u v w) : AffEquiv u v w a b c`
* `theorem AffEquiv.trans {a b c u v w x y z : X} (huw : u ≠ w)` (Prop 16.1.2 (3))
    `(h₁ : AffEquiv a b c u v w) (h₂ : AffEquiv u v w x y z) : AffEquiv a b c x y z`
* `theorem AffEquiv.reverse {a b c u v w : X}` (Prop 16.1.2 (4))
    `(h : AffEquiv a b c u v w) : AffEquiv c b a w v u`
* `theorem AffEquiv.left_eq (hAffSp : IsAffineSpace X) {a c u w : X}` (Prop 16.1.2 (5a))
    `(hac : a ≠ c) (huw : u ≠ w) : AffEquiv a a c u u w`
* `theorem AffEquiv.right_eq (hAffSp : IsAffineSpace X) {a c u w : X}` (Prop 16.1.2 (5b))
    `(hac : a ≠ c) (huw : u ≠ w) : AffEquiv a c c u w w`
* `theorem AffEquiv.eq_iff {a b c u v w : X} (h : AffEquiv a b c u v w) :` (Prop 16.1.2 (6))
    `(a = b ↔ u = v) ∧ (b = c ↔ v = w)`
* `def AffChain (n : ℕ) (a b c u v w : X) : Prop :=`
    `∃ (x y z : ℕ → X) (Λ : ℕ → Set X),`
      `x 0 = a ∧ y 0 = b ∧ z 0 = c ∧ x n = u ∧ y n = v ∧ z n = w ∧`
      `(∀ i ≤ n, IsLineTriple (x i) (y i) (z i)) ∧`
      `∀ i : ℕ, 0 < i → i ≤ n →`
        `IsLine (Λ i) ∧`
        `IsSubparallel (line (x (i - 1)) (x i)) (Λ i) ∧`
        `IsSubparallel (line (y (i - 1)) (y i)) (Λ i) ∧`
        `IsSubparallel (line (z (i - 1)) (z i)) (Λ i) ∧`
        `line (x (i - 1)) (z (i - 1)) ≠ line (x i) (z i)`
* `lemma claim_16_1_5 (hAffSp : IsAffineSpace X) {x₀ z₀ x₁ z₁ : X} {Λ : Set X}` (Claim 16.1.5)
    `(hx₀z₀ : x₀ ≠ z₀) (hx₁z₁ : x₁ ≠ z₁) (hΛ : IsLine Λ)`
    `(hx : IsSubparallel (line x₀ x₁) Λ) (hz : IsSubparallel (line z₀ z₁) Λ)`
    `(hne : line x₀ z₀ ≠ line x₁ z₁) :`
    `¬ IsParallel (line x₀ z₀) Λ ∧ ¬ IsParallel (line x₁ z₁) Λ`
* `theorem affEquiv_iff_affChain (hAffSp : IsAffineSpace X) {a b c u v w : X}` (Thm 16.1.4)
    `(habc : IsLineTriple a b c) (huvw : IsLineTriple u v w) :`
    `AffEquiv a b c u v w ↔ ∃ n : ℕ, AffChain n a b c u v w`
* `theorem affEquiv_iff_affChain_le_two (hAffSp : IsAffineSpace X)` (Thm 16.1.4, Desarguesian)
    `(hDes : IsDesarguesian X) {a b c u v w : X}`
    `(habc : IsLineTriple a b c) (huvw : IsLineTriple u v w) :`
    `AffEquiv a b c u v w ↔ ∃ n ≤ 2, AffChain n a b c u v w`

### §16.2. Desarguesian triples in affine spaces
* `theorem exists_affEquiv (hAffSp : IsAffineSpace X) {a b c x z : X}` (Prop 16.2.1)
    `(habc : IsLineTriple a b c) (hxz : x ≠ z) : ∃ y ∈ line x z, AffEquiv a b c x y z`
* `theorem isDesarguesian_iff_existsUnique_affEquiv (hAffSp : IsAffineSpace X) :` (Thm 16.2.2)
    `IsDesarguesian X ↔`
      `∀ a b c x z : X, IsLineTriple a b c → x ≠ z →`
        `∃! y : X, y ∈ line x z ∧ AffEquiv x y z a b c`
* `def IsDesarguesianTriple (a b c : X) : Prop :=` (Def 16.2.3)
    `IsLineTriple a b c ∧ ∀ x z : X, x ≠ z → ∃! y : X, y ∈ line x z ∧ AffEquiv x y z a b c`
* `theorem isDesarguesianTriple_left (hAffSp : IsAffineSpace X) {a c : X}` (Ex 16.2.4)
    `(hac : a ≠ c) : IsDesarguesianTriple a a c`
* `theorem isDesarguesianTriple_right (hAffSp : IsAffineSpace X) {a c : X}` (Ex 16.2.4)
    `(hac : a ≠ c) : IsDesarguesianTriple a c c`
* `theorem isDesarguesian_iff_forall_isDesarguesianTriple (hAffSp : IsAffineSpace X) :`
    (Thm 16.2.5)
    `IsDesarguesian X ↔ ∀ a b c : X, IsLineTriple a b c → IsDesarguesianTriple a b c`
* `theorem isDesarguesianTriple_iff_fix (hAffSp : IsAffineSpace X) {a b c : X}` (Prop 16.2.6)
    `(habc : IsLineTriple a b c) :`
    `IsDesarguesianTriple a b c ↔`
      `∀ A : Set (X × X), IsLineAffinity A → (a, a) ∈ A → (c, c) ∈ A → (b, b) ∈ A`
* `lemma IsDesarguesianTriple.of_affEquiv (hAffSp : IsAffineSpace X) {a b c x y z : X}`
    `(hDes : IsDesarguesianTriple a b c) (heq : AffEquiv a b c x y z) :`
    `IsDesarguesianTriple x y z`
* `theorem IsDesarguesianTriple.reverse (hAffSp : IsAffineSpace X) {a b c : X}` (Prop 16.2.7 (1))
    `(h : IsDesarguesianTriple a b c) : IsDesarguesianTriple c b a`
* `theorem IsDesarguesianTriple.swap_right (hAffSp : IsAffineSpace X) {a b c : X}`
    (Prop 16.2.7 (2))
    `(h : IsDesarguesianTriple a b c) (hab : a ≠ b) : IsDesarguesianTriple a c b`
* `theorem IsDesarguesianTriple.trans (hAffSp : IsAffineSpace X) {a b c d : X}` (Prop 16.2.7 (3))
    `(h₁ : IsDesarguesianTriple a b c) (h₂ : IsDesarguesianTriple a c d) :`
    `IsDesarguesianTriple a b d`
* `def IsLineQuadruple (a b c d : X) : Prop :=`
    `a ≠ c ∧ a ≠ d ∧ c ≠ d ∧ b ∈ line a c ∧ c ∈ line a d`
* `theorem affEquiv_of_lineQuadruple (hAffSp : IsAffineSpace X) {a b c d x y z w : X}` (Lem 16.2.8)
    `(hq₁ : IsLineQuadruple a b c d) (hq₂ : IsLineQuadruple x y z w)`
    `(h₁ : AffEquiv a b c x y z) (h₂ : AffEquiv a c d x z w)`
    `(hDes : IsDesarguesianTriple a b c ∨ IsDesarguesianTriple a c d) :`
    `AffEquiv a b d x y w`

## `LeanGeom.Liner.Scalars.Portions` (§16.3–16.6)

### §16.3. Portions and scalars in affine spaces
* `def portion (z v u : X) : Set (X × X × X) :=` (Def 16.3.1)
    `{t | IsLineTriple t.1 t.2.1 t.2.2 ∧ AffEquiv t.1 t.2.1 t.2.2 z v u}`
* `def IsPortion (p : Set (X × X × X)) : Prop :=`
    `∃ z v u : X, IsLineTriple z v u ∧ p = portion z v u`
* `def IsScalar (s : Set (X × X × X)) : Prop :=`
    `∃ z v u : X, IsDesarguesianTriple z v u ∧ s = portion z v u`
* `def portionSet (X : Type u) [Liner X] : Set (Set (X × X × X)) := {p | IsPortion p}`
* `def scalarSet (X : Type u) [Liner X] : Set (Set (X × X × X)) := {s | IsScalar s}`
* `def zeroScalar (X : Type u) [Liner X] : Set (X × X × X) := {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}`
* `def oneScalar (X : Type u) [Liner X] : Set (X × X × X) := {t | t.1 ≠ t.2.1 ∧ t.2.1 = t.2.2}`
* `lemma IsAffineSpace.exists_two_ne (hAffSp : IsAffineSpace X) : ∃ x y : X, x ≠ y`
* `lemma mem_portion_self (hAffSp : IsAffineSpace X) {z v u : X} (h : IsLineTriple z v u) :`
    `(z, v, u) ∈ portion z v u`
* `lemma portion_eq_portion_iff (hAffSp : IsAffineSpace X) {a b c z v u : X}`
    `(habc : IsLineTriple a b c) (hzvu : IsLineTriple z v u) :`
    `portion a b c = portion z v u ↔ AffEquiv a b c z v u`
* `lemma IsScalar.isPortion {s : Set (X × X × X)} (hs : IsScalar s) : IsPortion s`
* `lemma IsScalar.isDesarguesianTriple_of_mem (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}`
    `(hs : IsScalar s) {a b c : X} (hmem : (a, b, c) ∈ s) : IsDesarguesianTriple a b c`
* `lemma IsPortion.portion_eq_of_mem (hAffSp : IsAffineSpace X) {p : Set (X × X × X)}`
    `(hp : IsPortion p) {a b c : X} (hmem : (a, b, c) ∈ p) : portion a b c = p`
* `lemma isDesarguesian_iff_scalarSet_eq_portionSet (hAffSp : IsAffineSpace X) :`
    `IsDesarguesian X ↔ scalarSet X = portionSet X`
* `lemma zeroScalar_eq_portion (hAffSp : IsAffineSpace X) {a c : X} (hac : a ≠ c) :`
    `zeroScalar X = portion a a c`
* `lemma oneScalar_eq_portion (hAffSp : IsAffineSpace X) {a c : X} (hac : a ≠ c) :`
    `oneScalar X = portion a c c`
* `lemma zeroScalar_isScalar (hAffSp : IsAffineSpace X) : IsScalar (zeroScalar X)`
* `lemma oneScalar_isScalar (hAffSp : IsAffineSpace X) : IsScalar (oneScalar X)`
* `lemma zeroScalar_ne_oneScalar (hAffSp : IsAffineSpace X) : zeroScalar X ≠ oneScalar X`
* `theorem portion_eq_zeroScalar_iff (hAffSp : IsAffineSpace X) {z v u : X}` (Prop 16.3.2 (1))
    `(h : IsLineTriple z v u) : portion z v u = zeroScalar X ↔ v = z`
* `theorem portion_eq_oneScalar_iff (hAffSp : IsAffineSpace X) {z v u : X}` (Prop 16.3.2 (2))
    `(h : IsLineTriple z v u) : portion z v u = oneScalar X ↔ v = u`

### §16.4. Unary operations on portions
* `def portionInv (p : Set (X × X × X)) : Set (X × X × X) :=` (Prop 16.4.1 / Def 16.4.2)
    `{t | (t.1, t.2.2, t.2.1) ∈ p}`
* `theorem portionInv_portion {z v u : X} (h : IsLineTriple z v u) (hvz : v ≠ z) :` (Prop 16.4.1)
    `portionInv (portion z v u) = portion z u v`
* `lemma IsPortion.inv (hAffSp : IsAffineSpace X) {p : Set (X × X × X)}`
    `(hp : IsPortion p) (hne : p ≠ zeroScalar X) :`
    `IsPortion (portionInv p) ∧ portionInv p ≠ zeroScalar X`
* `theorem portionInv_inv (p : Set (X × X × X)) :` (Cor 16.4.3 (1), no `[Liner X]` needed)
    `portionInv (portionInv p) = p`
* `theorem IsScalar.inv (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}` (Cor 16.4.3 (2))
    `(hs : IsScalar s) (hne : s ≠ zeroScalar X) :`
    `IsScalar (portionInv s) ∧ portionInv s ≠ zeroScalar X`
* `def portionSubOne (p : Set (X × X × X)) : Set (X × X × X) :=` (Prop 16.4.5)
    `{t | (t.2.2, t.2.1, t.1) ∈ p}`
* `theorem portionSubOne_portion {z v u : X} :` (Prop 16.4.5)
    `portionSubOne (portion z v u) = portion u v z`
* `lemma IsPortion.subOne {p : Set (X × X × X)} (hp : IsPortion p) : IsPortion (portionSubOne p)`
* `theorem portionSubOne_subOne (p : Set (X × X × X)) :` (Prop 16.4.6 (1), no `[Liner X]` needed)
    `portionSubOne (portionSubOne p) = p`
* `theorem portionSubOne_zeroScalar : portionSubOne (zeroScalar X) = oneScalar X` (Prop 16.4.6 (2a))
* `theorem portionSubOne_oneScalar : portionSubOne (oneScalar X) = zeroScalar X` (Prop 16.4.6 (2b))
* `theorem IsScalar.subOne (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}` (Prop 16.4.6 (3))
    `(hs : IsScalar s) : IsScalar (portionSubOne s)`

### §16.5. Scaling vectors by scalars
* `lemma IsScalar.existsUnique_mem {s : Set (X × X × X)} (hs : IsScalar s)`
    `{x z : X} (hxz : x ≠ z) : ∃! y : X, (x, y, z) ∈ s`
* `noncomputable def scalarPairMul {s : Set (X × X × X)} (hs : IsScalar s) (p : X × X) : X × X :=`
    `if h : p.1 = p.2 then (p.1, p.1) else (p.1, Classical.choose (hs.existsUnique_mem h))`
* `lemma scalarPairMul_spec {s : Set (X × X × X)} (hs : IsScalar s) (x z : X) :`
    `(scalarPairMul hs (x, z)).1 = x ∧`
      `((x = z ∧ (scalarPairMul hs (x, z)).2 = x) ∨ (x, (scalarPairMul hs (x, z)).2, z) ∈ s)`
* `lemma IsPortion.isLineTriple_of_mem {p : Set (X × X × X)} (hp : IsPortion p)`
    `{a b c : X} (hmem : (a, b, c) ∈ p) : IsLineTriple a b c`
* `lemma IsPortion.affEquiv_of_mem_mem (hAffSp : IsAffineSpace X) {p : Set (X × X × X)}`
    `(hp : IsPortion p) {a b c x y z : X} (h1 : (a, b, c) ∈ p) (h2 : (x, y, z) ∈ p) :`
    `AffEquiv a b c x y z`
* `lemma scalarPairMul_eq_of_mem (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}`
    `(hs : IsScalar s) {x y z : X} (hmem : (x = y ∧ x = z) ∨ (x, y, z) ∈ s) :`
    `scalarPairMul hs (x, z) = (x, y)`
* `def scalarVecMul (s : Set (X × X × X)) (v : Set (X × X)) : Set (X × X) :=` (Thm 16.5.1)
    `{p | ∃ z : X, (p.1, z) ∈ v ∧ ((p.1 = p.2 ∧ p.1 = z) ∨ (p.1, p.2, z) ∈ s)}`
* `theorem scalarVecMul_vec (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}` (Thm 16.5.1)
    `(hs : IsScalar s) {x y z : X} (hmem : (x = y ∧ x = z) ∨ (x, y, z) ∈ s) :`
    `scalarVecMul s (vec x z) = vec x y`
* `theorem scalarVecMul_unique (hAffSp : IsAffineSpace X)` (Thm 16.5.1, uniqueness)
    `(op : Set (X × X × X) → Set (X × X) → Set (X × X))`
    `(hop : ∀ s : Set (X × X × X), IsScalar s → ∀ x y z : X,`
      `((x = y ∧ x = z) ∨ (x, y, z) ∈ s) → op s (vec x z) = vec x y)`
    `{s : Set (X × X × X)} (hs : IsScalar s) {v : Set (X × X)} (hv : IsVector v) :`
    `op s v = scalarVecMul s v`
* `theorem scalarVecMul_zeroVec (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}` (Prop 16.5.2 (1))
    `(hs : IsScalar s) : scalarVecMul s (zeroVec X) = zeroVec X`
* `theorem zeroScalar_scalarVecMul (hAffSp : IsAffineSpace X) {v : Set (X × X)}` (Prop 16.5.2 (2))
    `(hv : IsVector v) : scalarVecMul (zeroScalar X) v = zeroVec X`
* `theorem oneScalar_scalarVecMul (hAffSp : IsAffineSpace X) {v : Set (X × X)}` (Prop 16.5.2 (3))
    `(hv : IsVector v) : scalarVecMul (oneScalar X) v = v`
* `theorem IsFunVector.scalarVecMul (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}`
    (Prop 16.5.2 (4))
    `(hs : IsScalar s) {v : Set (X × X)} (hv : IsFunVector v) : IsFunVector (scalarVecMul s v)`

### §16.6. Multiplication of scalars and portions
* `noncomputable def portionMul (α β : Set (X × X × X)) : Set (X × X × X) :=`
    (Thm 16.6.1 / Def 16.6.2)
    `if β = zeroScalar X then zeroScalar X`
    `else {t | ∃ y : X, (t.1, t.2.1, y) ∈ α ∧ (t.1, y, t.2.2) ∈ β}`
* `theorem portionMul_zeroScalar (α : Set (X × X × X)) :` (Thm 16.6.1 (1))
    `portionMul α (zeroScalar X) = zeroScalar X`
* `theorem portionMul_eq_portion (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}`
    (Thm 16.6.1 (2))
    `(hα : IsPortion α) (hβ : IsPortion β) (hSc : IsScalar α ∨ IsScalar β)`
    `{o x y u : X} (hoxy : (o, x, y) ∈ α) (hoyu : (o, y, u) ∈ β) :`
    `portionMul α β = portion o x u`
* `theorem portionMul_zero_and_zero_mul (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}`
    (Thm 16.6.3 (1))
    `(hα : IsPortion α) :`
    `portionMul α (zeroScalar X) = zeroScalar X ∧ portionMul (zeroScalar X) α = zeroScalar X`
* `theorem portionMul_one_and_one_mul (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}`
    (Thm 16.6.3 (2))
    `(hα : IsPortion α) : portionMul α (oneScalar X) = α ∧ portionMul (oneScalar X) α = α`
* `theorem portionMul_inv_self (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}` (Thm 16.6.3 (3))
    `(hα : IsScalar α) (hne : α ≠ zeroScalar X) :`
    `portionMul α (portionInv α) = oneScalar X ∧ portionMul (portionInv α) α = oneScalar X`
* `theorem IsScalar.mul (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}` (Thm 16.6.3 (4))
    `(hα : IsScalar α) (hβ : IsScalar β) : IsScalar (portionMul α β)`
* `theorem portionMul_assoc_left (hAffSp : IsAffineSpace X) {α β γ : Set (X × X × X)}`
    (Thm 16.6.3 (5))
    `(hα : IsScalar α) (hβ : IsScalar β) (hγ : IsPortion γ) :`
    `portionMul (portionMul α β) γ = portionMul α (portionMul β γ)`
* `theorem portionMul_assoc_right (hAffSp : IsAffineSpace X) {α β γ : Set (X × X × X)}`
    (Thm 16.6.3 (6))
    `(hα : IsPortion α) (hβ : IsScalar β) (hγ : IsScalar γ) :`
    `portionMul (portionMul α β) γ = portionMul α (portionMul β γ)`
* `theorem scalarPairMul_self (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}` (Thm 16.6.5 (1))
    `(hα : IsScalar α) (x : X) : scalarPairMul hα (x, x) = (x, x)`
* `theorem zeroScalar_scalarPairMul (hAffSp : IsAffineSpace X) (x y : X) :` (Thm 16.6.5 (2))
    `scalarPairMul (zeroScalar_isScalar hAffSp) (x, y) = (x, x)`
* `theorem oneScalar_scalarPairMul (hAffSp : IsAffineSpace X) (x y : X) :` (Thm 16.6.5 (3))
    `scalarPairMul (oneScalar_isScalar hAffSp) (x, y) = (x, y)`
* `theorem scalarPairMul_mul (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}` (Thm 16.6.5 (4a))
    `(hα : IsScalar α) (hβ : IsScalar β) (x y : X) :`
    `scalarPairMul hα (scalarPairMul hβ (x, y)) = scalarPairMul (hα.mul hAffSp hβ) (x, y)`
* `theorem scalarVecMul_mul (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}` (Thm 16.6.5 (4b))
    `(hα : IsScalar α) (hβ : IsScalar β) {v : Set (X × X)} (hv : IsVector v) :`
    `scalarVecMul α (scalarVecMul β v) = scalarVecMul (portionMul α β) v`

## `LeanGeom.Liner.Scalars.Homotheties` (§16.7–16.8)

### §16.7. The commutativity of multiplication of scalars
* `lemma lineShear_isParallel {R : Set (X × X)} (hR : IsLineShear R) {a a' b b' : X}`
    `(haa' : (a, a') ∈ R) (hbb' : (b, b') ∈ R) (ha : a ≠ a') (hb : b ≠ b') :`
    `IsParallel (line a a') (line b b')`
* `theorem portionMul_comm_iff (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}` (Lem 16.7.1)
    `(hα : IsScalar α) (hβ : IsScalar β) :`
    `portionMul α β = portionMul β α ↔`
      `∀ (L L' : Set X), Concurrent L L' →`
        `∀ (o a b c a' b' c' : X),`
          `o ∈ L ∩ L' → a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →`
          `a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →`
          `(o, b, a) ∈ α → (o, c, b) ∈ β →`
          `IsParallel (line a b') (line a' b) → IsParallel (line b c') (line b' c) →`
          `IsParallel (line a c') (line a' c)`
* `theorem scalarMul_comm_iff (hAffSp : IsAffineSpace X) :` (Thm 16.7.2)
    `(∀ α β : Set (X × X × X), IsScalar α → IsScalar β → portionMul α β = portionMul β α) ↔`
      `∀ (L L' : Set X), Concurrent L L' →`
        `∀ (o a b c a' b' c' : X),`
          `o ∈ L ∩ L' → a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →`
          `a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →`
          `IsParallel (line a' b) (line a b') → IsParallel (line b c') (line b' c) →`
          `IsDesarguesianTriple o b a → IsDesarguesianTriple o c b →`
          `IsParallel (line a c') (line a' c)`

### §16.8. Scalars and homotheties in affine spaces
* `noncomputable def scalarHomothetyFun {s : Set (X × X × X)} (hs : IsScalar s) (o x : X) : X :=`
    `(scalarPairMul hs (o, x)).2`
* `lemma scalarHomothetyFun_self (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}`
    `(hs : IsScalar s) (o : X) : scalarHomothetyFun hs o o = o`
* `lemma scalarHomothetyFun_eq_of_mem (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}`
    `(hs : IsScalar s) {o y x : X} (hmem : (o = y ∧ o = x) ∨ (o, y, x) ∈ s) :`
    `scalarHomothetyFun hs o x = y`
* `lemma scalarHomothetyFun_mem {s : Set (X × X × X)} (hs : IsScalar s)`
    `{o x : X} (hox : o ≠ x) : (o, scalarHomothetyFun hs o x, x) ∈ s`
* `lemma scalarHomothetyFun_mul (hAffSp : IsAffineSpace X) {s t : Set (X × X × X)}`
    `(hs : IsScalar s) (ht : IsScalar t) (o x : X) :`
    `scalarHomothetyFun hs o (scalarHomothetyFun ht o x) =`
      `scalarHomothetyFun (hs.mul hAffSp ht) o x`
* `lemma scalarHomothetyFun_one (hAffSp : IsAffineSpace X) (o x : X) :`
    `scalarHomothetyFun (oneScalar_isScalar hAffSp) o x = x`
* `noncomputable def scalarHomothety (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}` (Prop 16.8.1)
    `(hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o : X) : LinerEquiv X X`
    (`toFun := scalarHomothetyFun hs o`, `invFun := scalarHomothetyFun (hs.inv hAffSp hs0).1 o`)
* `theorem scalarHomothety_isHomothety (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}`
    (Prop 16.8.1)
    `(hs : IsScalar s) (hs0 : s ≠ zeroScalar X) (o : X) :`
    `IsHomothety (scalarHomothety hAffSp hs hs0 o) ∧ scalarHomothety hAffSp hs hs0 o o = o`
* `abbrev NonzeroScalar (X : Type u) [Liner X] :=`
    `{s : Set (X × X × X) // IsScalar s ∧ s ≠ zeroScalar X}`
* `noncomputable def nonzeroScalarGroup (hAffSp : IsAffineSpace X) : Group (NonzeroScalar X)`
    (`@[instance_reducible]`; Thm 16.6.3 / Rem 16.6.4;
    `mul := portionMul`, `one := oneScalar X`, `inv := portionInv`)
* `noncomputable def scalarHomothetyHom (hAffSp : IsAffineSpace X) (o : X) :` (Thm 16.8.2 (1))
    `letI := nonzeroScalarGroup hAffSp`
    `NonzeroScalar X →* dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o`
* `theorem scalarHomothetyHom_injective (hAffSp : IsAffineSpace X) (o : X) :` (Thm 16.8.2 (1))
    `Function.Injective (scalarHomothetyHom hAffSp o)`
* `theorem scalarHomothetyHom_surjective (hAffSp : IsAffineSpace X)` (Thm 16.8.2 (2))
    `(hTh : IsThalesian X) (o : X) : Function.Surjective (scalarHomothetyHom hAffSp o)`
* `noncomputable def scalarHomothetyEquiv (hAffSp : IsAffineSpace X)` (Thm 16.8.2 (3))
    `(hTh : IsThalesian X) (o : X) :`
    `letI := nonzeroScalarGroup hAffSp`
    `NonzeroScalar X ≃* dilPointSubgroup hAffSp.isProaffine hAffSp.isRegular o`
* `theorem isThalesian_of_exists_scalar_ne_zero_ne_one (hAffSp : IsAffineSpace X)` (Thm 16.8.4)
    `(h : ∃ s : Set (X × X × X), IsScalar s ∧ s ≠ zeroScalar X ∧ s ≠ oneScalar X) :`
    `IsThalesian X`
* `theorem isDesarguesian_iff_isDilationLiner (hAffSp : IsAffineSpace X) :` (Thm 16.8.5)
    `IsDesarguesian X ↔ IsDilationLiner X`
* `noncomputable def traEquivFunVector (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
    `letI := funVectorGroup hAffSp`
    `traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank ≃* FunVector X`
* `noncomputable def scalarVecMulAut (hAffSp : IsAffineSpace X) :`
    `letI := funVectorGroup hAffSp`
    `letI := nonzeroScalarGroup hAffSp`
    `NonzeroScalar X →* MulAut (FunVector X)`
* `noncomputable def dilEquivSemidirectProduct (hAffSp : IsAffineSpace X)` (Cor 16.8.3)
    `(hTh : IsThalesian X) (o : X) :`
    `letI := funVectorGroup hAffSp`
    `letI := nonzeroScalarGroup hAffSp`
    `dilSubgroup hAffSp.isProaffine hAffSp.isRegular ≃*`
      `SemidirectProduct (FunVector X) (NonzeroScalar X) (scalarVecMulAut hAffSp)`
* `theorem exists_isHomothety_apply_iff (hAffSp : IsAffineSpace X)` (Thm 16.8.6)
    `{o a a' : X} (hoa : o ≠ a) (hoa' : o ≠ a') (ha' : a' ∈ line o a) :`
    `(∃ H : LinerEquiv X X, IsHomothety H ∧ H o = o ∧ H a = a') ↔`
      `∀ b c b' c' : X, b ≠ o → c ≠ o → b' ∈ line o b → c' ∈ line o c →`
        `IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →`
        `line o a ∩ line o b = {o} → line o b ∩ line o c = {o} →`
        `IsParallel (line a c) (line a' c')`

## `LeanGeom.Liner.Scalars.Corps` (§16.9–16.11)

### §16.9. Scalars in Thalesian affine spaces
* `abbrev Scalar (X : Type u) [Liner X] := {s : Set (X × X × X) // IsScalar s}`
* `def thalesianScalarAdd (α β : Set (X × X × X)) : Set (X × X × X) :=` (Thm 16.9.1)
    `{t | IsLineTriple t.1 t.2.1 t.2.2 ∧`
      `∃ x y : X, (t.1, x, t.2.2) ∈ α ∧ (t.1, y, t.2.2) ∈ β ∧`
        `vecAdd (vec t.1 x) (vec t.1 y) = vec t.1 t.2.1}`
* `theorem thalesianScalarAdd_eq_portion (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    (Thm 16.9.1)
    `{α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β)`
    `{o x y z e : X} (hoe : o ≠ e) (hx : (o, x, e) ∈ α) (hy : (o, y, e) ∈ β)`
    `(hsum : vecAdd (vec o x) (vec o y) = vec o z) :`
    `thalesianScalarAdd α β = portion o z e ∧ IsScalar (thalesianScalarAdd α β)`
* `lemma IsScalar.thalesianAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    `{α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) :`
    `IsScalar (thalesianScalarAdd α β)`
* `theorem thalesianScalarAdd_assoc (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    (Thm 16.9.2 (1))
    `{α β γ : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) (hγ : IsScalar γ) :`
    `thalesianScalarAdd (thalesianScalarAdd α β) γ =`
      `thalesianScalarAdd α (thalesianScalarAdd β γ)`
* `theorem thalesianScalarAdd_comm (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    (Thm 16.9.2 (2))
    `{α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) :`
    `thalesianScalarAdd α β = thalesianScalarAdd β α`
* `theorem thalesianScalarAdd_zero (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    (Thm 16.9.2 (3))
    `{α : Set (X × X × X)} (hα : IsScalar α) : thalesianScalarAdd α (zeroScalar X) = α`
* `theorem exists_thalesianScalarAdd_eq_zero (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    (Thm 16.9.2 (4))
    `{α : Set (X × X × X)} (hα : IsScalar α) :`
    `∃ β : Set (X × X × X), IsScalar β ∧ thalesianScalarAdd α β = zeroScalar X`
* `theorem thalesianScalarAdd_mul (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
    (Thm 16.9.3 / Lem 16.9.4)
    `{α β σ : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) (hσ : IsScalar σ) :`
    `portionMul (thalesianScalarAdd α β) σ =`
      `thalesianScalarAdd (portionMul α σ) (portionMul β σ)`
* `theorem mul_thalesianScalarAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)` (Thm 16.9.3)
    `{σ α β : Set (X × X × X)} (hσ : IsScalar σ) (hα : IsScalar α) (hβ : IsScalar β) :`
    `portionMul σ (thalesianScalarAdd α β) =`
      `thalesianScalarAdd (portionMul σ α) (portionMul σ β)`
* `theorem divisionRing_neg_and_add_from_mul_subOne {R : Type*} [DivisionRing R] :` (Thm 16.9.9)
    `(∀ y : R, y ≠ 1 → -y = (1 - y) * (1 - (1 - y)⁻¹)) ∧`
      `({v : R | v ∉ {w : R | ∃ x : R, x ≠ 0 ∧ w = x * (1 - x⁻¹)}} = {(-1 : R)}) ∧`
      `(∀ x y : R, x ≠ 0 → x + y = x * (1 - x⁻¹ * (-y)))`
* `noncomputable def thalesianScalarDivisionRing (hAffSp : IsAffineSpace X)` (Thm 16.9.10)
    `(hTh : IsThalesian X) : DivisionRing (Scalar X)`
    (`@[instance_reducible]`; `add := thalesianScalarAdd`, `zero := zeroScalar X`,
    `one := oneScalar X`, `mul := portionMul`, `inv := portionInv` on nonzero / `zeroScalar X`)
* `theorem thalesianScalarAdd_subOne (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)` (Thm 16.9.11)
    `{s : Set (X × X × X)} (hs : IsScalar s) :`
    `thalesianScalarAdd s (portionSubOne s) = oneScalar X`

### §16.10. The scalar corps of an affine space
* `theorem existsUnique_negOneScalar (hAffSp : IsAffineSpace X) :` (Lem 16.10.1)
    `∃! v : Scalar X, ∀ y : Scalar X, (hy : y.1 ≠ zeroScalar X) →`
      `v.1 ≠ portionMul y.1 (portionSubOne (portionInv y.1))`
* `noncomputable def scalarDivisionRing (hAffSp : IsAffineSpace X) : DivisionRing (Scalar X)`
    (`@[instance_reducible]`; Thm 16.10.2 / Def 16.10.3; equals `thalesianScalarDivisionRing`
    when `IsThalesian X`, else the 2-element field on `{zeroScalar X, oneScalar X}`)

### §16.11. The scalar corps of an affine liner
* `def BijAffEquiv (a b c x y z : X) : Prop :=`
    `∃ (hxyz : IsLineTriple x y z) (B : line x z ≃ line a c),`
      `(B ⟨x, refl_left x z⟩ : X) = a ∧`
      `(B ⟨y, hxyz.2⟩ : X) = b ∧`
      `(B ⟨z, refl_right x z⟩ : X) = c`
* `def IsBijDesarguesianTriple (z v u : X) : Prop :=`
    `∃ h : IsLineTriple z v u, ∀ B : line z u ≃ line z u,`
      `(B ⟨z, refl_left z u⟩ : X) = z → (B ⟨u, refl_right z u⟩ : X) = u → (B ⟨v, h.2⟩ : X) = v`
* `def bijPortion (z v u : X) : Set (X × X × X) := {t | BijAffEquiv t.1 t.2.1 t.2.2 z v u}`
* `def twoScalar (X : Type u) [Liner X] : Set (X × X × X) :=`
    `{t | IsLineTriple t.1 t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2}`
* `theorem affEquiv_iff_bijAffEquiv_of_steiner (hAffSp : IsAffineSpace X)` (Prop 16.11.1)
    `(hSt : ∀ a c : X, a ≠ c → Cardinal.mk (line a c) = 3)`
    `{a b c x y z : X} (habc : IsLineTriple a b c) (hxyz : IsLineTriple x y z) :`
    `AffEquiv a b c x y z ↔ BijAffEquiv a b c x y z`
* `theorem isBijDesarguesianTriple_iff {z v u : X} (h : IsLineTriple z v u) :`
    (Prop 16.11.2 / Ex 16.11.3)
    `IsBijDesarguesianTriple z v u ↔ v = z ∨ v = u ∨ Cardinal.mk (line z u) = 3`
* `theorem bijPortion_eq_zero_or_one_of_mk_eq_two` (Prop 16.11.4 (1))
    `(h2 : ∀ a c : X, a ≠ c → Cardinal.mk (line a c) = 2)`
    `{z v u : X} (h : IsLineTriple z v u) :`
    `bijPortion z v u = zeroScalar X ∨ bijPortion z v u = oneScalar X`
* `theorem bijPortion_eq_zero_one_or_two_of_mk_eq_three` (Prop 16.11.4 (2))
    `(h3 : ∀ a c : X, a ≠ c → Cardinal.mk (line a c) = 3)`
    `{z v u : X} (h : IsLineTriple z v u) :`
    `IsBijDesarguesianTriple z v u ∧`
      `(bijPortion z v u = zeroScalar X ∨`
       `bijPortion z v u = oneScalar X ∨`
       `bijPortion z v u = twoScalar X)`
-/
