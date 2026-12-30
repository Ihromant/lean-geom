import LeanGeom.Liner.AlternativeRings.Basic
import LeanGeom.Liner.AlternativeRings.Artin
import LeanGeom.Liner.AlternativeRings.LeftBol
import LeanGeom.Liner.AlternativeRings.Division
import LeanGeom.Liner.AlternativeRings.Commutative

/-!
# Alternative Rings (Chapter 30)

Barrel file re-exporting all submodules of `LeanGeom/Liner/AlternativeRings/`.
All declarations live in namespace `Liner` (specifically `Liner.NARing` after `NARing`).

## API Index

### `AlternativeRings.Basic` (§30.1–30.2)

- `structure Liner.NARing (R : Type u)` (Def 30.1.1):
  - `add : R → R → R`
  - `mul : R → R → R`
  - `zero : R`
  - `one : R`
  - `zero_ne_one : zero ≠ one`
  - `add_assoc : ∀ x y z : R, add x (add y z) = add (add x y) z`
  - `add_zero : ∀ x : R, add x zero = x`
  - `zero_add : ∀ x : R, add zero x = x`
  - `exists_add_inv : ∀ x : R, ∃ y : R, add x y = zero ∧ add y x = zero`
  - `mul_one : ∀ x : R, mul x one = x`
  - `one_mul : ∀ x : R, mul one x = x`
  - `left_distrib : ∀ a x y : R, mul a (add x y) = add (mul a x) (mul a y)`
  - `right_distrib : ∀ x y b : R, mul (add x y) b = add (mul x b) (mul y b)`
- `noncomputable def NARing.neg {R : Type u} (A : NARing R) (x : R) : R :=`
  `Classical.choose (A.exists_add_inv x)`
- `lemma NARing.add_neg_cancel {R : Type u} (A : NARing R) (x : R) :`
  `A.add x (A.neg x) = A.zero`
- `lemma NARing.neg_add_cancel {R : Type u} (A : NARing R) (x : R) :`
  `A.add (A.neg x) x = A.zero`
- `noncomputable def NARing.sub {R : Type u} (A : NARing R) (x y : R) : R :=`
  `A.add x (A.neg y)`
- `lemma NARing.add_left_cancel {R : Type u} (A : NARing R) {a x y : R}`
  `(h : A.add a x = A.add a y) : x = y`
- `lemma NARing.add_right_cancel {R : Type u} (A : NARing R) {a x y : R}`
  `(h : A.add x a = A.add y a) : x = y`
- `theorem NARing.add_comm {R : Type u} (A : NARing R) (x y : R) :`
  `A.add x y = A.add y x` (Thm 30.1.2, Hankel)
- `noncomputable def NARing.toAddCommGroup {R : Type u} (A : NARing R) : AddCommGroup R`
- `lemma NARing.mul_zero {R : Type u} (A : NARing R) (x : R) : A.mul x A.zero = A.zero`
- `lemma NARing.zero_mul {R : Type u} (A : NARing R) (x : R) : A.mul A.zero x = A.zero`
- `lemma NARing.neg_unique {R : Type u} (A : NARing R) {x y : R}`
  `(h : A.add x y = A.zero) : y = A.neg x`
- `lemma NARing.mul_neg {R : Type u} (A : NARing R) (x y : R) :`
  `A.mul x (A.neg y) = A.neg (A.mul x y)`
- `lemma NARing.neg_mul {R : Type u} (A : NARing R) (x y : R) :`
  `A.mul (A.neg x) y = A.neg (A.mul x y)`
- `lemma NARing.mul_sub {R : Type u} (A : NARing R) (a x y : R) :`
  `A.mul a (A.sub x y) = A.sub (A.mul a x) (A.mul a y)`
- `lemma NARing.sub_mul {R : Type u} (A : NARing R) (x y b : R) :`
  `A.mul (A.sub x y) b = A.sub (A.mul x b) (A.mul y b)`
- `lemma NARing.sub_eq_zero {R : Type u} (A : NARing R) {x y : R} :`
  `A.sub x y = A.zero ↔ x = y`
- `def NARing.op {R : Type u} (A : NARing R) : NARing R` (opposite ring `x * y := A.mul y x`)
- `def NARing.IsComm {R : Type u} (A : NARing R) : Prop := IsCommOp A.mul` (Def 30.1.3)
- `def NARing.IsAssoc {R : Type u} (A : NARing R) : Prop := IsAssocOp A.mul` (Def 30.1.3)
- `def NARing.IsAlt {R : Type u} (A : NARing R) : Prop := IsAltOp A.mul` (Def 30.1.3)
- `def NARing.IsFlexible {R : Type u} (A : NARing R) : Prop := IsFlexibleOp A.mul` (Def 30.1.3)
- `def NARing.IsMonoAssoc {R : Type u} (A : NARing R) : Prop := IsMonoAssocOp A.mul` (Def 30.1.3)
- `def NARing.IsDivision {R : Type u} (A : NARing R) : Prop :=`
  `∀ a : R, a ≠ A.zero → ∀ b : R, (∃! x : R, A.mul a x = b) ∧ (∃! y : R, A.mul y a = b)`
  (Def 30.1.3)
- `def NARing.IsInversive {R : Type u} (A : NARing R) : Prop :=`
  `∀ x : R, x ≠ A.zero → ∃ y : R, ∀ a : R, A.mul y (A.mul x a) = a ∧ A.mul (A.mul a x) y = a`
  (Def 30.1.3)
- `def NARing.IsInvertible {R : Type u} (A : NARing R) : Prop :=`
  `∀ a : R, a ≠ A.zero → ∃ b : R, A.mul a b = A.one ∧ A.mul b a = A.one` (Def 30.1.3)
- `def NARing.IsUniquelyInvertible {R : Type u} (A : NARing R) : Prop :=`
  `∀ a : R, a ≠ A.zero → ∃! b : R, A.mul a b = A.one ∧ A.mul b a = A.one` (Def 30.1.3)
- `noncomputable def NARing.mulInv {R : Type u} (A : NARing R) (hUI : A.IsUniquelyInvertible)`
  `{a : R} (ha : a ≠ A.zero) : R := Classical.choose (hUI a ha).exists`
- `lemma NARing.mul_mulInv {R : Type u} (A : NARing R) (hUI : A.IsUniquelyInvertible)`
  `{a : R} (ha : a ≠ A.zero) : A.mul a (A.mulInv hUI ha) = A.one`
- `lemma NARing.mulInv_mul {R : Type u} (A : NARing R) (hUI : A.IsUniquelyInvertible)`
  `{a : R} (ha : a ≠ A.zero) : A.mul (A.mulInv hUI ha) a = A.one`
- `lemma NARing.mulInv_unique {R : Type u} (A : NARing R) (hUI : A.IsUniquelyInvertible)`
  `{a b : R} (ha : a ≠ A.zero) (h1 : A.mul a b = A.one) (h2 : A.mul b a = A.one) :`
  `b = A.mulInv hUI ha`
- `def NARing.IsReversive {R : Type u} (A : NARing R) : Prop :=`
  `∃ hUI : A.IsUniquelyInvertible, ∀ x y : R, (hxy : A.mul x y ≠ A.zero) →`
  `A.mulInv hUI hxy = A.mul (A.mulInv hUI (a := y) (fun hy => hxy (by rw [hy, A.mul_zero])))`
  `(A.mulInv hUI (a := x) (fun hx => hxy (by rw [hx, A.zero_mul])))` (Def 30.1.3)
- `def NARing.IsZeroDivisor {R : Type u} (A : NARing R) (z : R) : Prop :=`
  `∃ a : R, a ≠ A.zero ∧ (A.mul a z = A.zero ∨ A.mul z a = A.zero)`
- `def NARing.HasNoZeroDivisors {R : Type u} (A : NARing R) : Prop :=`
  `∀ z : R, A.IsZeroDivisor z → z = A.zero`
- `lemma NARing.hasNoZeroDivisors_iff {R : Type u} (A : NARing R) :`
  `A.HasNoZeroDivisors ↔ ∀ a b : R, A.mul a b = A.zero → a = A.zero ∨ b = A.zero`
- `theorem NARing.IsDivision.hasNoZeroDivisors {R : Type u} {A : NARing R}`
  `(hD : A.IsDivision) : A.HasNoZeroDivisors` (Prop 30.1.6 (1))
- `theorem NARing.IsInversive.isDivision_and_isReversive {R : Type u} {A : NARing R}`
  `(hInv : A.IsInversive) : A.IsDivision ∧ A.IsReversive` (Prop 30.1.6 (2))
- `def NARing.IsNatAssoc {R : Type u} (A : NARing R) : Prop := IsNatAssocOp A.mul` (Def 30.1.7)
- `def NARing.IsIntAssoc {R : Type u} (A : NARing R) : Prop := IsIntAssocOp A.mul` (Def 30.1.7)
- `noncomputable def NARing.comm {R : Type u} (A : NARing R) (x y : R) : R :=`
  `A.sub (A.mul x y) (A.mul y x)` (Def 30.2.1)
- `lemma NARing.comm_eq_zero_iff {R : Type u} (A : NARing R) (x y : R) :`
  `A.comm x y = A.zero ↔ A.mul x y = A.mul y x` (Prop 30.2.2 (1))
- `lemma NARing.comm_add_comm {R : Type u} (A : NARing R) (x y : R) :`
  `A.add (A.comm x y) (A.comm y x) = A.zero` (Prop 30.2.2 (2))
- `lemma NARing.comm_add_left {R : Type u} (A : NARing R) (x y z : R) :`
  `A.comm (A.add x y) z = A.add (A.comm x z) (A.comm y z)` (Prop 30.2.2 (3a))
- `lemma NARing.comm_add_right {R : Type u} (A : NARing R) (x y z : R) :`
  `A.comm x (A.add y z) = A.add (A.comm x y) (A.comm x z)` (Prop 30.2.2 (3b))
- `noncomputable def NARing.assoc {R : Type u} (A : NARing R) (x y z : R) : R :=`
  `A.sub (A.mul (A.mul x y) z) (A.mul x (A.mul y z))` (Def 30.2.3)
- `lemma NARing.assoc_eq_zero_iff {R : Type u} (A : NARing R) (x y z : R) :`
  `A.assoc x y z = A.zero ↔ A.mul (A.mul x y) z = A.mul x (A.mul y z)`
- `lemma NARing.assoc_add_left {R : Type u} (A : NARing R) (x y a b : R) :`
  `A.assoc (A.add x y) a b = A.add (A.assoc x a b) (A.assoc y a b)` (Lem 30.2.4 (1))
- `lemma NARing.assoc_add_mid {R : Type u} (A : NARing R) (a x y b : R) :`
  `A.assoc a (A.add x y) b = A.add (A.assoc a x b) (A.assoc a y b)` (Lem 30.2.4 (2))
- `lemma NARing.assoc_add_right {R : Type u} (A : NARing R) (a b x y : R) :`
  `A.assoc a b (A.add x y) = A.add (A.assoc a b x) (A.assoc a b y)` (Lem 30.2.4 (3))
- `lemma NARing.teichmuller {R : Type u} (A : NARing R) (a b c d : R) :`
  `A.add (A.sub (A.add (A.sub (A.mul a (A.assoc b c d)) (A.assoc (A.mul a b) c d))`
  `(A.assoc a (A.mul b c) d)) (A.assoc a b (A.mul c d))) (A.mul (A.assoc a b c) d) = A.zero`
  (Lem 30.2.5)
- `lemma NARing.IsFlexible.assoc_self {R : Type u} {A : NARing R} (hF : A.IsFlexible)`
  `(x y : R) : A.assoc x y x = A.zero` (Prop 30.2.6 (1))
- `lemma NARing.IsFlexible.assoc_add_swap {R : Type u} {A : NARing R} (hF : A.IsFlexible)`
  `(x y z : R) : A.add (A.assoc x y z) (A.assoc z y x) = A.zero` (Prop 30.2.6 (2))
- `lemma NARing.IsAlt.assoc_swap_left {R : Type u} {A : NARing R} (hA : A.IsAlt)`
  `(x y z : R) : A.assoc x y z = A.neg (A.assoc y x z)` (Prop 30.2.7 (1a))
- `lemma NARing.IsAlt.assoc_swap_right {R : Type u} {A : NARing R} (hA : A.IsAlt)`
  `(x y z : R) : A.assoc x y z = A.neg (A.assoc x z y)` (Prop 30.2.7 (1b))
- `lemma NARing.IsAlt.assoc_self {R : Type u} {A : NARing R} (hA : A.IsAlt)`
  `(x y : R) : A.assoc x y x = A.zero` (Prop 30.2.7 (2))
- `lemma NARing.IsAlt.isFlexible {R : Type u} {A : NARing R} (hA : A.IsAlt) : A.IsFlexible`
- `lemma NARing.IsAlt.assoc_mul_self {R : Type u} {A : NARing R} (hA : A.IsAlt)`
  `(x y : R) : A.assoc x (A.mul x y) y = A.zero` (Prop 30.2.7 (3))
- `lemma NARing.IsAlt.assoc_mul_left_add {R : Type u} {A : NARing R} (hA : A.IsAlt)`
  `(x y z : R) : A.add (A.assoc x (A.mul x y) z) (A.assoc x (A.mul x z) y) = A.zero`
  (Prop 30.2.7 (4))
- `lemma NARing.IsAlt.assoc_mul_right_add {R : Type u} {A : NARing R} (hA : A.IsAlt)`
  `(x y z : R) : A.add (A.assoc x (A.mul y z) z) (A.assoc y (A.mul x z) z) = A.zero`
  (Prop 30.2.7 (5))
- `lemma NARing.IsAlt.isLeftBol {R : Type u} {A : NARing R} (hA : A.IsAlt) :`
  `IsLeftBolOp A.mul` (Prop 30.2.7 (6))
- `lemma NARing.IsAlt.isRightBol {R : Type u} {A : NARing R} (hA : A.IsAlt) :`
  `IsRightBolOp A.mul` (Prop 30.2.7 (7))
- `lemma NARing.IsAlt.isMoufang {R : Type u} {A : NARing R} (hA : A.IsAlt) :`
  `IsMoufangOp A.mul` (Prop 30.2.7 (8))
- `def NARing.IsLeftBol {R : Type u} (A : NARing R) : Prop := IsLeftBolOp A.mul` (Def 30.2.8)
- `def NARing.IsRightBol {R : Type u} (A : NARing R) : Prop := IsRightBolOp A.mul` (Def 30.2.8)
- `def NARing.IsBol {R : Type u} (A : NARing R) : Prop := IsBolOp A.mul` (Def 30.2.8)
- `theorem NARing.isAlt_iff_isBol {R : Type u} (A : NARing R) : A.IsAlt ↔ A.IsBol` (Prop 30.2.10)
- `lemma NARing.IsLeftBol.assoc_self_left {R : Type u} {A : NARing R} (hLB : A.IsLeftBol)`
  `(a b : R) : A.assoc a a b = A.zero` (Prop 30.2.11 (1))
- `lemma NARing.IsLeftBol.assoc_add_swap_left {R : Type u} {A : NARing R} (hLB : A.IsLeftBol)`
  `(a b c : R) : A.add (A.assoc a b c) (A.assoc b a c) = A.zero` (Prop 30.2.11 (2))
- `lemma NARing.IsLeftBol.mul_assoc_add {R : Type u} {A : NARing R} (hLB : A.IsLeftBol)`
  `(a b d : R) : A.add (A.mul a (A.assoc b a d)) (A.assoc a (A.mul b a) d) = A.zero`
  (Prop 30.2.11 (3))
- `lemma NARing.IsLeftBol.mul_assoc_add_symm {R : Type u} {A : NARing R} (hLB : A.IsLeftBol)`
  `(a b c d : R) :`
  `A.add (A.add (A.add (A.mul a (A.assoc b c d)) (A.mul c (A.assoc b a d)))`
  `(A.assoc a (A.mul b c) d)) (A.assoc c (A.mul b a) d) = A.zero` (Prop 30.2.11 (4))
- `lemma NARing.IsLeftBol.assoc_mul_right {R : Type u} {A : NARing R} (hLB : A.IsLeftBol)`
  `(a b c d : R) :`
  `A.add (A.sub (A.sub (A.assoc a b (A.mul c d)) (A.mul (A.assoc a b c) d))`
  `(A.mul c (A.assoc a b d))) (A.assoc (A.comm a b) c d) = A.zero` (Prop 30.2.11 (5))

### `AlternativeRings.Artin` (§30.3)

- `def NARing.nucleus {R : Type u} (A : NARing R) : Set R :=`
  `{a | ∀ x y : R, A.assoc a x y = A.zero ∧ A.assoc x a y = A.zero ∧ A.assoc x y a = A.zero}`
- `lemma NARing.zero_mem_nucleus {R : Type u} (A : NARing R) : A.zero ∈ A.nucleus`
- `lemma NARing.one_mem_nucleus {R : Type u} (A : NARing R) : A.one ∈ A.nucleus`
- `lemma NARing.neg_mem_nucleus {R : Type u} (A : NARing R) {a : R} (ha : a ∈ A.nucleus) :`
  `A.neg a ∈ A.nucleus`
- `def NARing.IsSubring {R : Type u} (A : NARing R) (S : Set R) : Prop :=`
  `A.zero ∈ S ∧ A.one ∈ S ∧ (∀ x ∈ S, A.neg x ∈ S) ∧`
  `(∀ x ∈ S, ∀ y ∈ S, A.add x y ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, A.mul x y ∈ S)`
- `def NARing.subringClosure {R : Type u} (A : NARing R) (G : Set R) : Set R :=`
  `⋂₀ {S : Set R | A.IsSubring S ∧ G ⊆ S}`
- `lemma NARing.subset_subringClosure {R : Type u} (A : NARing R) (G : Set R) :`
  `G ⊆ A.subringClosure G`
- `lemma NARing.subringClosure_isSubring {R : Type u} (A : NARing R) (G : Set R) :`
  `A.IsSubring (A.subringClosure G)`
- `lemma NARing.subringClosure_min {R : Type u} (A : NARing R) {G S : Set R}`
  `(hS : A.IsSubring S) (hGS : G ⊆ S) : A.subringClosure G ⊆ S`
- `def NARing.monomials {R : Type u} (A : NARing R) (G : Set R) : ℕ → Set R`
  (`0 => ∅`, `1 => G`, `n + 2 => {z | ∃ i : Fin (n + 1), ∃ x ∈ monomials G (i.1 + 1),`
  `∃ y ∈ monomials G (n + 1 - i.1), A.mul x y = z}`)
- `lemma NARing.mul_mem_monomials {R : Type u} (A : NARing R) {G : Set R} {d1 d2 : ℕ}`
  `(hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) {x y : R} (hx : x ∈ A.monomials G d1)`
  `(hy : y ∈ A.monomials G d2) : A.mul x y ∈ A.monomials G (d1 + d2)`
- `lemma NARing.mem_monomials_ge_two {R : Type u} (A : NARing R) {G : Set R} {d : ℕ}`
  `(hd : 2 ≤ d) {m : R} (hm : m ∈ A.monomials G d) :`
  `∃ d1 d2 : ℕ, 1 ≤ d1 ∧ 1 ≤ d2 ∧ d1 + d2 = d ∧`
  `∃ x ∈ A.monomials G d1, ∃ y ∈ A.monomials G d2, A.mul x y = m`
- `theorem NARing.IsAlt.subringClosure_nucleus_pair_assoc {R : Type u} {A : NARing R}`
  `(hA : A.IsAlt) (a b : R) :`
  `∀ x ∈ A.subringClosure (A.nucleus ∪ {a, b}), ∀ y ∈ A.subringClosure (A.nucleus ∪ {a, b}),`
  `∀ z ∈ A.subringClosure (A.nucleus ∪ {a, b}), A.assoc x y z = A.zero` (Thm 30.3.1, Artin)
- `def NARing.subringNARing {R : Type u} (A : NARing R) {S : Set R} (hS : A.IsSubring S) :`
  `NARing S`
- `noncomputable def NARing.toDivisionRing {R : Type u} (A : NARing R)`
  `(hAssoc : A.IsAssoc) (hDiv : A.IsDivision) : DivisionRing R`
- `theorem NARing.IsAlt.isAssoc_and_isComm_of_finite_isDivision {R : Type u} [Finite R]`
  `{A : NARing R} (hA : A.IsAlt) (hDiv : A.IsDivision) : A.IsAssoc ∧ A.IsComm`
  (Thm 30.3.3, Artin–Zorn)

### `AlternativeRings.LeftBol` (§30.4)

- `noncomputable def NARing.leftMulEnd {R : Type u} (A : NARing R) (a : R) :`
  `@AddMonoid.End R A.toAddCommGroup.toAddZero` (`x ↦ A.mul a x`)
- `theorem NARing.IsLeftBol.mikheev {R : Type u} {A : NARing R} (hLB : A.IsLeftBol)`
  `(a b c : R) :`
  `A.assoc a b (A.assoc a b c) = A.mul (A.comm a b) (A.assoc a b c) ∧`
  `A.mul (A.assoc a b (A.comm a b)) (A.assoc a b (A.comm a b)) = A.zero ∧`
  `A.mul (A.mul (A.assoc a b a) (A.assoc a b a)) (A.mul (A.assoc a b a) (A.assoc a b a)) = A.zero`
  (Thm 30.4.1, Mikheev)
- `def NARing.IsLeftInversive {R : Type u} (A : NARing R) : Prop :=`
  `∀ a : R, a ≠ A.zero → ∃ b : R, ∀ x : R, A.mul b (A.mul a x) = x` (Def 30.4.2)
- `def NARing.IsRightInversive {R : Type u} (A : NARing R) : Prop :=`
  `∀ a : R, a ≠ A.zero → ∃ b : R, ∀ x : R, A.mul (A.mul x a) b = x` (Def 30.4.2)
- `theorem NARing.IsLeftBol.hasNoZeroDivisors_and_isLeftInversive {R : Type u} {A : NARing R}`
  `(hInv : A.IsInvertible) (hLB : A.IsLeftBol) :`
  `A.HasNoZeroDivisors ∧`
  `(∀ a b : R, A.mul a b = A.one → A.mul b a = A.one → ∀ x : R, A.mul b (A.mul a x) = x)`
  (Cor 30.4.3)
- `lemma NARing.IsLeftBol.isLeftInversive {R : Type u} {A : NARing R}`
  `(hInv : A.IsInvertible) (hLB : A.IsLeftBol) : A.IsLeftInversive` (Cor 30.4.3)
- `theorem NARing.IsRightBol.hasNoZeroDivisors_and_isRightInversive {R : Type u} {A : NARing R}`
  `(hInv : A.IsInvertible) (hRB : A.IsRightBol) :`
  `A.HasNoZeroDivisors ∧`
  `(∀ a b : R, A.mul a b = A.one → A.mul b a = A.one → ∀ x : R, A.mul (A.mul x a) b = x)`
  (Cor 30.4.4)
- `lemma NARing.IsRightBol.isRightInversive {R : Type u} {A : NARing R}`
  `(hInv : A.IsInvertible) (hRB : A.IsRightBol) : A.IsRightInversive` (Cor 30.4.4)
- `theorem NARing.IsAlt.division_tfae {R : Type u} {A : NARing R} (hA : A.IsAlt) :`
  `List.TFAE [1: A.IsDivision, 2: A.IsUniquelyInvertible, 3: A.IsInvertible]` (Thm 30.4.5)
- `def NARing.IsReduced {R : Type u} (A : NARing R) : Prop :=`
  `∀ a : R, a = A.zero ↔ A.mul a a = A.zero`
- `lemma NARing.HasNoZeroDivisors.isReduced {R : Type u} {A : NARing R}`
  `(hNZD : A.HasNoZeroDivisors) : A.IsReduced`
- `theorem NARing.isAlt_iff_isLeftBol_of_isReduced {R : Type u} {A : NARing R}`
  `(hRed : A.IsReduced) : A.IsAlt ↔ A.IsLeftBol` (Thm 30.4.7)
- `theorem NARing.isAlt_iff_isRightBol_of_isReduced {R : Type u} {A : NARing R}`
  `(hRed : A.IsReduced) : A.IsAlt ↔ A.IsRightBol` (Cor 30.4.8)
- `theorem NARing.isAlt_tfae_of_isInvertible {R : Type u} {A : NARing R}`
  `(hInv : A.IsInvertible) :`
  `List.TFAE [1: A.IsAlt, 2: A.IsBol, 3: A.IsLeftBol, 4: A.IsRightBol]` (Cor 30.4.9)

### `AlternativeRings.Division` (§30.5)

- `def NARing.IsInvertibleElem {R : Type u} (A : NARing R) (a : R) : Prop :=`
  `∃ b : R, A.mul a b = A.one ∧ A.mul b a = A.one`
- `lemma NARing.IsAssoc.inv_unique {R : Type u} {A : NARing R} (hAssoc : A.IsAssoc)`
  `{a b c : R} (hb : A.mul a b = A.one) (hc : A.mul c a = A.one) : b = c` (Ex 30.5.1)
- `theorem NARing.IsAssoc.hua {R : Type u} {A : NARing R} (hAssoc : A.IsAssoc)`
  `{a b a' b' c' : R} (haa' : A.mul a a' = A.one) (ha'a : A.mul a' a = A.one)`
  `(hbb' : A.mul b b' = A.one) (hb'b : A.mul b' b = A.one)`
  `(hcc' : A.mul (A.sub a b') c' = A.one) (hc'c : A.mul c' (A.sub a b') = A.one) :`
  `A.mul (A.sub a' c') (A.sub a (A.mul (A.mul a b) a)) = A.one ∧`
  `A.mul (A.sub a (A.mul (A.mul a b) a)) (A.sub a' c') = A.one` (Lem 30.5.2, Hua)
- `noncomputable def NARing.endNARing {R : Type u} (A : NARing R) :`
  `NARing (@AddMonoid.End R A.toAddCommGroup.toAddZero)`
- `lemma NARing.endNARing_isAssoc {R : Type u} (A : NARing R) : A.endNARing.IsAssoc`
- `noncomputable def NARing.rLeftDiv {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) (b : R) : R := Classical.choose (hD a ha b).1.exists`
- `noncomputable def NARing.rRightDiv {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `(b : R) {a : R} (ha : a ≠ A.zero) : R := Classical.choose (hD a ha b).2.exists`
- `lemma NARing.mul_rLeftDiv {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) (b : R) : A.mul a (A.rLeftDiv hD ha b) = b`
- `lemma NARing.rLeftDiv_unique {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a x b : R} (ha : a ≠ A.zero) (h : A.mul a x = b) : x = A.rLeftDiv hD ha b`
- `lemma NARing.rRightDiv_mul {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `(b : R) {a : R} (ha : a ≠ A.zero) : A.mul (A.rRightDiv hD b ha) a = b`
- `lemma NARing.rRightDiv_unique {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a y b : R} (ha : a ≠ A.zero) (h : A.mul y a = b) : y = A.rRightDiv hD b ha`
- `lemma NARing.rLeftDiv_zero {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) : A.rLeftDiv hD ha A.zero = A.zero`
- `lemma NARing.rLeftDiv_add {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) (x y : R) :`
  `A.rLeftDiv hD ha (A.add x y) = A.add (A.rLeftDiv hD ha x) (A.rLeftDiv hD ha y)`
- `lemma NARing.rLeftDiv_neg_left {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) (hna : A.neg a ≠ A.zero) (x : R) :`
  `A.rLeftDiv hD hna x = A.neg (A.rLeftDiv hD ha x)`
- `noncomputable def NARing.leftDivEnd {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) : @AddMonoid.End R A.toAddCommGroup.toAddZero`
  (`x ↦ A.rLeftDiv hD ha x`)
- `lemma NARing.leftMulEnd_mul_leftDivEnd {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) :`
  `A.endNARing.mul (A.leftMulEnd a) (A.leftDivEnd hD ha) = A.endNARing.one`
- `lemma NARing.leftDivEnd_mul_leftMulEnd {R : Type u} (A : NARing R) (hD : A.IsDivision)`
  `{a : R} (ha : a ≠ A.zero) :`
  `A.endNARing.mul (A.leftDivEnd hD ha) (A.leftMulEnd a) = A.endNARing.one`
- `theorem NARing.IsDivision.alt_left_tfae {R : Type u} {A : NARing R} (hD : A.IsDivision) :`
  `List.TFAE` (Thm 30.5.3):
  1. `A.IsAlt`
  2. `A.IsLeftBol`
  3. `A.IsLeftInversive`
  4. `∀ (a b : R) (ha : a ≠ A.zero) (hb : b ≠ A.zero),`
     `A.add (A.rLeftDiv hD ha A.one) (A.rLeftDiv hD hb A.one) ≠ A.zero →`
     `∃ (c : R) (hc : c ≠ A.zero),`
     `∀ x : R, A.add (A.rLeftDiv hD ha x) (A.rLeftDiv hD hb x) = A.rLeftDiv hD hc x`
- `theorem NARing.IsDivision.alt_right_tfae {R : Type u} {A : NARing R} (hD : A.IsDivision) :`
  `List.TFAE` (Thm 30.5.4):
  1. `A.IsAlt`
  2. `A.IsRightBol`
  3. `A.IsRightInversive`
  4. `∀ (a b : R) (ha : a ≠ A.zero) (hb : b ≠ A.zero), a ≠ b →`
     `∃ (c : R) (hc : c ≠ A.zero),`
     `∀ x : R, A.sub (A.rRightDiv hD x ha) (A.rRightDiv hD x hb) = A.rRightDiv hD x hc`
- `def NARing.centre {R : Type u} (A : NARing R) : Set R :=`
  `{a | a ∈ A.nucleus ∧ ∀ x : R, A.comm a x = A.zero}`
- `lemma NARing.nucleus_isSubring {R : Type u} (A : NARing R) : A.IsSubring A.nucleus`
  (Ex 30.5.5 (1))
- `lemma NARing.nucleus_isAssoc {R : Type u} (A : NARing R) :`
  `(A.subringNARing A.nucleus_isSubring).IsAssoc` (Ex 30.5.5 (1))
- `lemma NARing.centre_isSubring {R : Type u} (A : NARing R) : A.IsSubring A.centre`
  (Ex 30.5.5 (2))
- `lemma NARing.centre_isAssoc {R : Type u} (A : NARing R) :`
  `(A.subringNARing A.centre_isSubring).IsAssoc` (Ex 30.5.5 (2))
- `lemma NARing.centre_isComm {R : Type u} (A : NARing R) :`
  `(A.subringNARing A.centre_isSubring).IsComm` (Ex 30.5.5 (2))
- `theorem NARing.IsAlt.nucleus_and_centre_division {R : Type u} {A : NARing R}`
  `(hA : A.IsAlt) (hD : A.IsDivision) :`
  `(A.subringNARing A.nucleus_isSubring).IsDivision ∧`
  `(A.subringNARing A.centre_isSubring).IsDivision` (Prop 30.5.6)

### `AlternativeRings.Commutative` (§30.6)

- `lemma NARing.comm_assoc_identity {R : Type u} (A : NARing R) (a b c : R) :`
  `A.add (A.sub (A.mul (A.comm a b) c) (A.comm a (A.mul b c))) (A.mul b (A.comm a c)) =`
  `A.add (A.sub (A.assoc a b c) (A.assoc b a c)) (A.assoc b c a)` (Lem 30.6.1)
- `theorem NARing.IsComm.three_mul_assoc_and_assoc_sq_eq_zero {R : Type u} {A : NARing R}`
  `(hC : A.IsComm) (hA : A.IsAlt) (a b c : R) :`
  `A.add (A.add (A.assoc a b c) (A.assoc a b c)) (A.assoc a b c) = A.zero ∧`
  `A.mul (A.assoc a b c) (A.assoc a b c) = A.zero` (Thm 30.6.2)
- `theorem NARing.IsComm.isAssoc_of_isReduced {R : Type u} {A : NARing R}`
  `(hC : A.IsComm) (hA : A.IsAlt) (hRed : A.IsReduced) : A.IsAssoc` (Cor 30.6.3)
- `theorem NARing.IsComm.isAssoc_of_isDivision {R : Type u} {A : NARing R}`
  `(hC : A.IsComm) (hA : A.IsAlt) (hD : A.IsDivision) : A.IsAssoc` (Cor 30.6.4)
-/
