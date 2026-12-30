import LeanGeom.Liner.Loops.Alternative
import LeanGeom.Liner.Loops.Inversive
import LeanGeom.Liner.Loops.Bol
import LeanGeom.Liner.Loops.Moufang
import LeanGeom.Liner.Loops.Autotopism
import LeanGeom.Liner.Loops.MoufangTheorem
import LeanGeom.Liner.Loops.NormalSubloop
import LeanGeom.Liner.Loops.ConjugacyClosed

/-!
# Inversive, Bol, Moufang, and Conjugacy Closed Loops (Chapter 29)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/Loops/` (Chapter 29, §29.1–29.12).
All declarations live in `namespace Liner` with `{M : Type u}`.

## `LeanGeom.Liner.Loops.Alternative` (§29.1–29.2)

### Definitions
- `leftShift (op : M → M → M) (a : M) : M → M := fun x => op a x` (Def 29.1.1)
- `rightShift (op : M → M → M) (a : M) : M → M := fun x => op x a` (Def 29.1.1)
- `IsLeftAltOp (op : M → M → M) : Prop := ∀ x y : M, op (op x x) y = op x (op x y)` (Def 29.1.1)
- `IsRightAltOp (op : M → M → M) : Prop := ∀ x y : M, op x (op y y) = op (op x y) y` (Def 29.1.1)
- `IsAltOp (op : M → M → M) : Prop := IsLeftAltOp op ∧ IsRightAltOp op` (Def 29.1.1)
- `IsFlexibleOp (op : M → M → M) : Prop := ∀ x y : M, op (op x y) x = op x (op y x)` (Def 29.1.1)
- `HasOrderTwo (op : M → M → M) (e a : M) : Prop := a ≠ e ∧ op a a = e` (§29.1)
- `IsMonoAssocOp (op : M → M → M) : Prop := ∀ x : M, op (op x x) x = op x (op x x)` (Def 29.1.5)
- `IsNatAssocOp (op : M → M → M) : Prop :=`
    `∀ x : M, ∃ p : ℕ → M, p 1 = x ∧ ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)`
    (Def 29.1.5)
- `IsIntAssocOp (op : M → M → M) : Prop :=`
    `∀ x : M, ∃ p : ℤ → M, p 1 = x ∧ ∀ n m : ℤ, op (p n) (p m) = p (n + m)` (Def 29.1.5)
- `IsSubgroupOp (op : M → M → M) (e : M) (H : Set M) : Prop :=`
    `IsSubloop op H ∧ e ∈ H ∧ ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, op (op x y) z = op x (op y z)` (§29.1)
- `IsCyclicSubgroupOp (op : M → M → M) (e : M) (H : Set M) : Prop :=`
    `IsSubgroupOp op e H ∧ ∃ p : ℤ → M, (∀ m n : ℤ, op (p m) (p n) = p (m + n)) ∧ H = Set.range p`
    (§29.1)
- `IsDivisibleOp (op : M → M → M) (d : ℕ) : Prop :=`
    `0 < d ∧ ∀ x : M, ∃ p : ℕ → M,`
    `(∀ m n : ℕ, 0 < m → 0 < n → op (p m) (p n) = p (m + n)) ∧ p d = x` (§29.1)
- `IsLocallyCyclicOp (op : M → M → M) (e : M) : Prop :=`
    `∀ F : Finset M, ∃ H : Set M, IsCyclicSubgroupOp op e H ∧ (F : Set M) ⊆ H` (§29.1)
- `IsLeftCancelOp (op : M → M → M) : Prop := ∀ a : M, Function.Injective (leftShift op a)`
    (Def 29.2.1)
- `IsRightCancelOp (op : M → M → M) : Prop := ∀ a : M, Function.Injective (rightShift op a)`
    (Def 29.2.1)
- `IsCancelOp (op : M → M → M) : Prop := IsLeftCancelOp op ∧ IsRightCancelOp op` (Def 29.2.1)
- `IsSemiCancelOp (op : M → M → M) : Prop :=`
    `∀ a : M, Function.Injective (leftShift op a) ∨ Function.Injective (rightShift op a)`
    (Def 29.2.1)

### Theorems and Lemmas
- `isCommOp_iff_leftShift_eq_rightShift (op : M → M → M) :`
    `IsCommOp op ↔ ∀ x : M, leftShift op x = rightShift op x` (Prop 29.1.2 (1))
- `isLeftAltOp_iff_leftShift_comp (op : M → M → M) :`
    `IsLeftAltOp op ↔ ∀ x : M, leftShift op x ∘ leftShift op x = leftShift op (op x x)`
    (Prop 29.1.2 (2))
- `isRightAltOp_iff_rightShift_comp (op : M → M → M) :`
    `IsRightAltOp op ↔ ∀ x : M, rightShift op x ∘ rightShift op x = rightShift op (op x x)`
    (Prop 29.1.2 (3))
- `isAltOp_iff_shift_comp (op : M → M → M) :`
    `IsAltOp op ↔ ∀ x : M, leftShift op x ∘ leftShift op x = leftShift op (op x x) ∧`
    `rightShift op x ∘ rightShift op x = rightShift op (op x x)` (Prop 29.1.2 (4))
- `isFlexibleOp_iff_shift_comm (op : M → M → M) :`
    `IsFlexibleOp op ↔ ∀ x : M, rightShift op x ∘ leftShift op x = leftShift op x ∘ rightShift op x`
    (Prop 29.1.2 (5))
- `isAssocOp_iff_shift_comp (op : M → M → M) :`
    `IsAssocOp op ↔ ∀ x y : M, leftShift op x ∘ leftShift op y = leftShift op (op x y) ∧`
    `rightShift op x ∘ rightShift op y = rightShift op (op y x)` (Prop 29.1.2 (6))
- `left_comm_of_isCommOp_isAssocOp {op : M → M → M} (hC : IsCommOp op) (hA : IsAssocOp op)`
    `(x y z : M) : op x (op y z) = op y (op x z)` (Prop 29.1.3)
- `isCommOp_and_isAssocOp_iff_left_comm {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :`
    `(IsCommOp op ∧ IsAssocOp op) ↔ ∀ x y z : M, op x (op y z) = op y (op x z)` (Prop 29.1.3)
- `even_card_of_hasOrderTwo_of_alt [Finite M] {op : M → M → M} {e a : M} (hL : IsLoopOp op e)`
    `(hAlt : IsLeftAltOp op ∨ IsRightAltOp op) (ha : HasOrderTwo op e a) : Even (Nat.card M)`
    (Prop 29.1.4)
- `IsAssocOp.isAltOp {op : M → M → M} (h : IsAssocOp op) : IsAltOp op` (Ex 29.1.6)
- `IsAltOp.isLeftAltOp {op : M → M → M} (h : IsAltOp op) : IsLeftAltOp op` (Ex 29.1.6)
- `IsAltOp.isRightAltOp {op : M → M → M} (h : IsAltOp op) : IsRightAltOp op` (Ex 29.1.6)
- `IsLeftAltOp.isMonoAssocOp {op : M → M → M} (h : IsLeftAltOp op) : IsMonoAssocOp op` (Ex 29.1.6)
- `IsRightAltOp.isMonoAssocOp {op : M → M → M} (h : IsRightAltOp op) : IsMonoAssocOp op`
    (Ex 29.1.6)
- `IsFlexibleOp.isMonoAssocOp {op : M → M → M} (h : IsFlexibleOp op) : IsMonoAssocOp op`
    (Ex 29.1.6)
- `IsNatAssocOp.isMonoAssocOp {op : M → M → M} (h : IsNatAssocOp op) : IsMonoAssocOp op`
    (Ex 29.1.6)
- `IsIntAssocOp.isNatAssocOp {op : M → M → M} (h : IsIntAssocOp op) : IsNatAssocOp op` (Ex 29.1.6)
- `isCommOp_and_isAssocOp_of_isLocallyCyclicOp {op : M → M → M} {e : M}`
    `(hLC : IsLocallyCyclicOp op e) : IsCommOp op ∧ IsAssocOp op` (Ex 29.1.7)
- `intPower_zero_eq_e {op : M → M → M} {e : M} (hL : IsLoopOp op e) {p : ℤ → M}`
    `(hpm : ∀ m n : ℤ, op (p m) (p n) = p (m + n)) : p 0 = e`
- `natPower_unique {op : M → M → M} {p q : ℕ → M}`
    `(hp : ∀ m n : ℕ, 0 < m → 0 < n → op (p m) (p n) = p (m + n))`
    `(hq : ∀ m n : ℕ, 0 < m → 0 < n → op (q m) (q n) = q (m + n))`
    `(h1 : p 1 = q 1) : ∀ n : ℕ, 0 < n → p n = q n`
- `isCyclicSubgroupOp_range {op : M → M → M} {e : M} (hL : IsLoopOp op e) {p : ℤ → M}`
    `(hpm : ∀ m n : ℤ, op (p m) (p n) = p (m + n)) : IsCyclicSubgroupOp op e (Set.range p)`
- `exists_divisible_locallyCyclic_subgroup {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hZ : IsIntAssocOp op) {d : ℕ} (hD : IsDivisibleOp op d) (x : M) :`
    `∃ C : Set M, x ∈ C ∧ IsSubgroupOp op e C ∧`
    `(∀ y ∈ C, ∃ p : ℕ → M, (∀ n, 0 < n → p n ∈ C) ∧`
    `(∀ m n : ℕ, 0 < m → 0 < n → op (p m) (p n) = p (m + n)) ∧ p d = y) ∧`
    `(∀ F : Finset M, (F : Set M) ⊆ C → ∃ H : Set M, H ⊆ C ∧ IsCyclicSubgroupOp op e H ∧`
    `(F : Set M) ⊆ H)` (Prop 29.1.8)
- `IsQuasigroupOp.isCancelOp {op : M → M → M} (hQ : IsQuasigroupOp op) : IsCancelOp op`
- `IsCancelOp.isSemiCancelOp {op : M → M → M} (hC : IsCancelOp op) : IsSemiCancelOp op`
- `isQuasigroupOp_iff_isCancelOp_of_finite [Finite M] (op : M → M → M) :`
    `IsQuasigroupOp op ↔ IsCancelOp op` (Ex 29.2.2)
- `isNatAssocOp_iff_isIntAssocOp_of_finite_semiCancel [Finite M] {op : M → M → M}`
    `(hSC : IsSemiCancelOp op) : IsNatAssocOp op ↔ IsIntAssocOp op` (Prop 29.2.3)
- `isIntAssocOp_iff_isNatAssocOp_of_finite_quasigroup [Finite M] {op : M → M → M}`
    `(hQ : IsQuasigroupOp op) : IsIntAssocOp op ↔ IsNatAssocOp op` (Cor 29.2.4)

## `LeanGeom.Liner.Loops.Inversive` (§29.3)

### Definitions
- `IsLeftInversiveOp (op : M → M → M) : Prop := ∀ a : M, ∃ b : M, ∀ x : M, op b (op a x) = x`
    (Def 29.3.1)
- `IsRightInversiveOp (op : M → M → M) : Prop := ∀ a : M, ∃ b : M, ∀ x : M, op (op x a) b = x`
    (Def 29.3.1)
- `IsInversiveOp (op : M → M → M) : Prop :=`
    `∀ a : M, ∃ b : M, ∀ x : M, op b (op a x) = x ∧ op (op x a) b = x` (Def 29.3.1)
- `noncomputable leftShiftEquiv {op : M → M → M} (hQ : IsQuasigroupOp op) (a : M) : M ≃ M :=`
    `Equiv.ofBijective (leftShift op a)`
    `⟨fun _ _ h => (hQ a _).1.unique h rfl, fun b => (hQ a b).1.exists⟩`
- `noncomputable rightShiftEquiv {op : M → M → M} (hQ : IsQuasigroupOp op) (a : M) : M ≃ M :=`
    `Equiv.ofBijective (rightShift op a)`
    `⟨fun _ _ h => (hQ a _).2.unique h rfl, fun b => (hQ a b).2.exists⟩`
- `IsBooleanOp (op : M → M → M) (e : M) : Prop := ∀ x : M, op x x = e` (Def 29.3.4)
- `IsInvertibleOp (op : M → M → M) (e : M) : Prop := ∀ a : M, ∃ b : M, op a b = e ∧ op b a = e`
    (Def 29.3.4)
- `IsUniquelyInvertibleOp (op : M → M → M) (e : M) : Prop :=`
    `∀ a : M, ∃! b : M, op b a = e ∧ op a b = e` (Def 29.3.4)
- `noncomputable twoSidedInv {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e)`
    `(x : M) : M := Classical.choose (hUI x).exists` (§29.3)
- `IsReversiveOp (op : M → M → M) (e : M) : Prop :=`
    `∃ hUI : IsUniquelyInvertibleOp op e,`
    `∀ x y : M, twoSidedInv hUI (op x y) = op (twoSidedInv hUI y) (twoSidedInv hUI x)` (Def 29.3.8)

### Theorems and Lemmas
- `isInversiveOp_iff_left_and_right {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :`
    `IsInversiveOp op ↔ IsLeftInversiveOp op ∧ IsRightInversiveOp op` (Prop 29.3.2)
- `isLeftInversiveOp_iff_leftShiftEquiv_symm {op : M → M → M} (hQ : IsQuasigroupOp op) :`
    `IsLeftInversiveOp op ↔ ∀ a : M, ∃ b : M, (leftShiftEquiv hQ a).symm = leftShiftEquiv hQ b`
    (Prop 29.3.3 (1))
- `isRightInversiveOp_iff_rightShiftEquiv_symm {op : M → M → M} (hQ : IsQuasigroupOp op) :`
    `IsRightInversiveOp op ↔ ∀ a : M, ∃ b : M, (rightShiftEquiv hQ a).symm = rightShiftEquiv hQ b`
    (Prop 29.3.3 (2))
- `isInversiveOp_iff_shiftEquiv_symm {op : M → M → M} (hQ : IsQuasigroupOp op) :`
    `IsInversiveOp op ↔ ∀ a : M, ∃ b : M, (leftShiftEquiv hQ a).symm = leftShiftEquiv hQ b ∧`
    `(rightShiftEquiv hQ a).symm = rightShiftEquiv hQ b` (Prop 29.3.3 (3))
- `IsBooleanOp.isInvertibleOp {op : M → M → M} {e : M} (hB : IsBooleanOp op e) :`
    `IsInvertibleOp op e`
- `isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp {op : M → M → M} {e : M}`
    `(hL : IsLoopOp op e) : IsInvertibleOp op e ↔ IsUniquelyInvertibleOp op e`
- `IsFlexibleOp.isInvertibleOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hF : IsFlexibleOp op) : IsInvertibleOp op e` (Prop 29.3.5)
- `isInvertibleOp_of_left_or_right_inversive {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hInv : IsLeftInversiveOp op ∨ IsRightInversiveOp op) : IsInvertibleOp op e` (Prop 29.3.6)
- `isLoopOp_of_isInversiveOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hInv : IsInversiveOp op) : IsLoopOp op e` (Prop 29.3.7)
- `twoSidedInv_mul {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) (x : M) :`
    `op (twoSidedInv hUI x) x = e`
- `mul_twoSidedInv {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) (x : M) :`
    `op x (twoSidedInv hUI x) = e`
- `twoSidedInv_unique {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) {x y : M}`
    `(h1 : op y x = e) (h2 : op x y = e) : y = twoSidedInv hUI x`
- `twoSidedInv_twoSidedInv {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) (x : M) :`
    `twoSidedInv hUI (twoSidedInv hUI x) = x`
- `twoSidedInv_e {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hUI : IsUniquelyInvertibleOp op e) : twoSidedInv hUI e = e`
- `leftInversive_twoSidedInv {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hLI : IsLeftInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) (a x : M) :`
    `op (twoSidedInv hUI a) (op a x) = x`
- `rightInversive_twoSidedInv {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hRI : IsRightInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) (a x : M) :`
    `op (op x a) (twoSidedInv hUI a) = x`
- `IsInversiveOp.isReversiveOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hInv : IsInversiveOp op) : IsReversiveOp op e` (Prop 29.3.9)
- `isCommOp_of_isBooleanOp_isReversiveOp {op : M → M → M} {e : M} (hB : IsBooleanOp op e)`
    `(hR : IsReversiveOp op e) : IsCommOp op` (Prop 29.3.10)
- `isCommOp_of_isInversiveOp_isBooleanOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hInv : IsInversiveOp op) (hB : IsBooleanOp op e) : IsCommOp op` (Cor 29.3.11)
- `exists_hasOrderTwo_of_even_card [Finite M] {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hInv : IsInvertibleOp op e) (heven : Even (Nat.card M)) : ∃ a : M, HasOrderTwo op e a`
    (Prop 29.3.12)
- `exists_hasOrderTwo_iff_even_card [Finite M] {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hInv : IsLeftInversiveOp op ∨ IsRightInversiveOp op) :`
    `(∃ a : M, HasOrderTwo op e a) ↔ Even (Nat.card M)` (Prop 29.3.13)
- `not_even_subloop_of_odd_card [Finite M] {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hInv : IsLeftInversiveOp op ∨ IsRightInversiveOp op) (hodd : Odd (Nat.card M))`
    `{S : Set M} (hS : IsSubloop op S) (heS : e ∈ S) : ¬ Even (Nat.card S)` (Cor 29.3.14)

## `LeanGeom.Liner.Loops.Bol` (§29.4–29.5)

### Definitions
- `mirrorOp (op : M → M → M) : M → M → M := fun x y => op y x`
- `IsLeftBolOp (op : M → M → M) : Prop := ∀ a b x : M, op a (op b (op a x)) = op (op a (op b a)) x`
    (Def 29.4.1)
- `IsRightBolOp (op : M → M → M) : Prop := ∀ x a b : M, op (op (op x a) b) a = op x (op (op a b) a)`
    (Def 29.4.1)
- `IsBolOp (op : M → M → M) : Prop := IsLeftBolOp op ∧ IsRightBolOp op` (Def 29.4.1)
- `rightCoset (op : M → M → M) (C : Set M) (x : M) : Set M := (fun c => op c x) '' C` (§29.5)

### Theorems and Lemmas
- `isUnitalOp_mirrorOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e) : IsUnitalOp (mirrorOp op) e`
- `isQuasigroupOp_mirrorOp {op : M → M → M} (hQ : IsQuasigroupOp op) : IsQuasigroupOp (mirrorOp op)`
- `isLoopOp_mirrorOp {op : M → M → M} {e : M} (hL : IsLoopOp op e) : IsLoopOp (mirrorOp op) e`
- `isLeftBolOp_mirrorOp_iff (op : M → M → M) : IsLeftBolOp (mirrorOp op) ↔ IsRightBolOp op`
- `isRightBolOp_mirrorOp_iff (op : M → M → M) : IsRightBolOp (mirrorOp op) ↔ IsLeftBolOp op`
- `isBolOp_mirrorOp_iff (op : M → M → M) : IsBolOp (mirrorOp op) ↔ IsBolOp op`
- `isLeftBolOp_iff_leftShift_comp (op : M → M → M) :`
    `IsLeftBolOp op ↔ ∀ a b : M,`
    `leftShift op a ∘ leftShift op b ∘ leftShift op a = leftShift op (op a (op b a))`
    (Prop 29.4.2 (1))
- `isRightBolOp_iff_rightShift_comp (op : M → M → M) :`
    `IsRightBolOp op ↔ ∀ a b : M,`
    `rightShift op a ∘ rightShift op b ∘ rightShift op a = rightShift op (op (op a b) a)`
    (Prop 29.4.2 (2))
- `IsLeftBolOp.isLeftAltOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hLB : IsLeftBolOp op) : IsLeftAltOp op` (Prop 29.4.3)
- `IsRightBolOp.isRightAltOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hRB : IsRightBolOp op) : IsRightAltOp op` (Prop 29.4.4)
- `IsBolOp.isAltOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (hB : IsBolOp op) : IsAltOp op`
    (Cor 29.4.5)
- `leftBol_natPower_add {op : M → M → M} (hLB : IsLeftBolOp op) (p : ℕ → M)`
    `(hstep : ∀ n : ℕ, 0 < n → p (n + 1) = op (p n) (p 1))`
    `(h3 : p 3 = op (p 1) (p 2)) (h4 : p 4 = op (p 2) (p 2)) (h5 : p 5 = op (p 2) (p 3)) :`
    `∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)` (Lem 29.4.6)
- `IsLeftBolOp.isNatAssocOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hLB : IsLeftBolOp op) : IsNatAssocOp op` (Thm 29.4.8)
- `IsRightBolOp.isNatAssocOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hRB : IsRightBolOp op) : IsNatAssocOp op` (Cor 29.4.9)
- `leftBol_natPower_shift {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (hLB : IsLeftBolOp op)`
    `{p : ℕ → M} (hpm : ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)) :`
    `∀ (y : M) (n m : ℕ), 0 < n → 0 < m → op (p n) (op (p m) y) = op (p (n + m)) y` (Prop 29.4.10)
- `rightBol_natPower_shift {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (hRB : IsRightBolOp op)`
    `{p : ℕ → M} (hpm : ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)) :`
    `∀ (y : M) (n m : ℕ), 0 < n → 0 < m → op (op y (p n)) (p m) = op y (p (n + m))` (Prop 29.4.11)
- `IsLeftBolOp.isLeftInversiveOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hLB : IsLeftBolOp op) : IsLeftInversiveOp op` (Prop 29.5.1)
- `IsRightBolOp.isRightInversiveOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hRB : IsRightBolOp op) : IsRightInversiveOp op` (Prop 29.5.2)
- `IsBolOp.isInversiveOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hB : IsBolOp op) : IsInversiveOp op` (Cor 29.5.3)
- `bol_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) : List.TFAE [...]` (Thm 29.5.4)
  1. `IsBolOp op`
  2. `IsInversiveOp op ∧ IsLeftBolOp op`
  3. `IsInversiveOp op ∧ IsRightBolOp op`
  4. `IsRightInversiveOp op ∧ IsLeftBolOp op`
  5. `IsLeftInversiveOp op ∧ IsRightBolOp op`
  6. `IsFlexibleOp op ∧ IsLeftBolOp op`
  7. `IsFlexibleOp op ∧ IsRightBolOp op`
  8. `IsReversiveOp op e ∧ IsLeftBolOp op`
  9. `IsReversiveOp op e ∧ IsRightBolOp op`
- `leftBol_intPower_shift {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hLB : IsLeftBolOp op)`
    `(x : M) : ∃ p : ℤ → M, p 1 = x ∧ ∀ (y : M) (n m : ℤ), op (p n) (op (p m) y) = op (p (n + m)) y`
    (Thm 29.5.5)
- `IsLeftBolOp.isIntAssocOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hLB : IsLeftBolOp op) : IsIntAssocOp op` (Cor 29.5.8)
- `leftBol_cyclic_cosets {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hLB : IsLeftBolOp op)`
    `{C : Set M} (hC : IsCyclicSubgroupOp op e C) :`
    `(∀ x z : M, z ∈ rightCoset op C x → rightCoset op C z = rightCoset op C x) ∧`
    `(∀ x y : M, rightCoset op C x = rightCoset op C y ∨`
    `Disjoint (rightCoset op C x) (rightCoset op C y)) ∧`
    `(∃ κ : Cardinal.{u}, #M = #C * κ)` (Prop 29.5.9)
- `bol_cyclic_card_dvd {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hB : IsLeftBolOp op ∨ IsRightBolOp op) {C : Set M} (hC : IsCyclicSubgroupOp op e C) :`
    `∃ κ : Cardinal.{u}, #M = #C * κ` (Cor 29.5.10)
- `bol_cyclic_natCard_dvd [Finite M] {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hB : IsLeftBolOp op ∨ IsRightBolOp op) {C : Set M} (hC : IsCyclicSubgroupOp op e C) :`
    `Nat.card C ∣ Nat.card M` (Cor 29.5.10)
- `isCyclicSubgroupOp_univ_of_prime_order [Finite M] {op : M → M → M} {e : M}`
    `(hL : IsLoopOp op e) (hLB : IsLeftBolOp op) (hprime : Nat.Prime (Nat.card M)) :`
    `IsCyclicSubgroupOp op e Set.univ` (Cor 29.5.11)

## `LeanGeom.Liner.Loops.Moufang` (§29.6)

### Definitions
- `IsMoufangOp2 (op : M → M → M) : Prop := ∀ x y z : M, op (op x y) (op z x) = op x (op (op y z) x)`
    (Def 29.6.1)
- `IsMoufangMagmaOp (op : M → M → M) : Prop := IsMoufangOp op ∧ IsMoufangOp2 op` (Def 29.6.1)

### Theorems and Lemmas
- `isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hM : IsMoufangOp op ∨ IsMoufangOp2 op) : IsFlexibleOp op` (Prop 29.6.2)
- `isMoufangOp_iff_isMoufangOp2 {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :`
    `IsMoufangOp op ↔ IsMoufangOp2 op` (Cor 29.6.3)
- `isMoufangOp_iff_isMoufangOp2_of_isLoopOp {op : M → M → M} {e : M} (hL : IsLoopOp op e) :`
    `IsMoufangOp op ↔ IsMoufangOp2 op` (Cor 29.6.4)
- `isMoufangMagmaOp_iff_isMoufangOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :`
    `IsMoufangMagmaOp op ↔ IsMoufangOp op`
- `IsMoufangOp.isInversiveOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) : IsInversiveOp op` (Prop 29.6.5)
- `isMoufangOp_mirrorOp_iff {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :`
    `IsMoufangOp (mirrorOp op) ↔ IsMoufangOp op`
- `moufang_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) : List.TFAE [...]` (Thm 29.6.6)
  1. `IsMoufangOp op`
  2. `∀ x y z : M, op x (op y (op x z)) = op (op (op x y) x) z`
  3. `∀ x y z : M, op (op (op z x) y) x = op z (op x (op y x))`
  4. `∀ x y : M, leftShift op x ∘ leftShift op y ∘ leftShift op x = leftShift op (op (op x y) x)`
  5. `∀ x y : M, rightShift op x ∘ rightShift op y ∘ rightShift op x =`
      `rightShift op (op x (op y x))`
  6. `IsFlexibleOp op ∧ IsLeftBolOp op`
  7. `IsFlexibleOp op ∧ IsRightBolOp op`
  8. `IsBolOp op`
- `isCommOp_and_isAssocOp_of_isBooleanOp_isMoufangOp {op : M → M → M} {e : M}`
    `(hL : IsLoopOp op e) (hBool : IsBooleanOp op e) (hM : IsMoufangOp op) :`
    `IsCommOp op ∧ IsAssocOp op` (Prop 29.6.7)

## `LeanGeom.Liner.Loops.Autotopism` (§29.7)

### Definitions
- `IsAutotopism (op : M → M → M) (α β γ : Equiv.Perm M) : Prop :=`
    `∀ x y : M, op (α x) (β y) = γ (op x y)` (Def 29.7.1)
- `autotopismSubgroup (op : M → M → M) : Subgroup (Equiv.Perm M × Equiv.Perm M × Equiv.Perm M)`
    with `carrier := {t | IsAutotopism op t.1 t.2.1 t.2.2}` (Cor 29.7.4)
- `noncomputable twoSidedInvEquiv {op : M → M → M} {e : M} (hUI : IsUniquelyInvertibleOp op e) :`
    `Equiv.Perm M` with `toFun := twoSidedInv hUI`, `invFun := twoSidedInv hUI`
- `noncomputable multGroup {op : M → M → M} (hQ : IsQuasigroupOp op) : Subgroup (Equiv.Perm M) :=`
    `Subgroup.closure (Set.range (leftShiftEquiv hQ) ∪ Set.range (rightShiftEquiv hQ))` (Def 29.7.9)
- `noncomputable innerMappingSubgroup {op : M → M → M} {e : M} (hL : IsLoopOp op e) :`
    `Subgroup (Equiv.Perm M)` with `carrier := {t | t ∈ multGroup hL.2 ∧ t e = e}` (Def 29.7.9)
- `IsPseudoAut (op : M → M → M) (e : M) (α : Equiv.Perm M) : Prop :=`
    `α e = e ∧ ∃ β γ : Equiv.Perm M, IsAutotopism op α β γ` (Def 29.7.13)
- `IsPseudoAutWithCompanion {op : M → M → M} (e : M) (hQ : IsQuasigroupOp op)`
    `(α : Equiv.Perm M) (c : M) : Prop :=`
    `α e = e ∧ IsAutotopism op α (rightShiftEquiv hQ c * α) (rightShiftEquiv hQ c * α)`
    (Def 29.7.13)
- `pseudoAutSubgroup (op : M → M → M) (e : M) : Subgroup (Equiv.Perm M)`
    with `carrier := {α | IsPseudoAut op e α}` (Cor 29.7.15)
- `IsSemiEndo (op : M → M → M) (e : M) (α : M → M) : Prop :=`
    `α e = e ∧ ∀ x y : M, α (op x (op y x)) = op (α x) (op (α y) (α x))` (Def 29.7.17)
- `IsSemiAut (op : M → M → M) (e : M) (α : Equiv.Perm M) : Prop := IsSemiEndo op e α` (Def 29.7.17)
- `noncomputable loopConj {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hUI : IsUniquelyInvertibleOp op e) (a : M) : Equiv.Perm M :=`
    `leftShiftEquiv hL.2 (twoSidedInv hUI a) * rightShiftEquiv hL.2 a` (§29.7)

### Theorems and Lemmas
- `isAut_iff_isAutotopism (op : M → M → M) (α : Equiv.Perm M) :`
    `(∀ x y : M, op (α x) (α y) = α (op x y)) ↔ IsAutotopism op α α α` (Rem 29.7.2)
- `IsAutotopism.mul {op : M → M → M} {α β γ α' β' γ' : Equiv.Perm M}`
    `(h1 : IsAutotopism op α β γ) (h2 : IsAutotopism op α' β' γ') :`
    `IsAutotopism op (α * α') (β * β') (γ * γ')` (Lem 29.7.3)
- `IsAutotopism.inv {op : M → M → M} {α β γ : Equiv.Perm M} (h : IsAutotopism op α β γ) :`
    `IsAutotopism op α⁻¹ β⁻¹ γ⁻¹` (Lem 29.7.3)
- `leftInversive_twoSidedInv_unital {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hLI : IsLeftInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) (a x : M) :`
    `op (twoSidedInv hUI a) (op a x) = x`
- `rightInversive_twoSidedInv_unital {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hRI : IsRightInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) (a x : M) :`
    `op (op x a) (twoSidedInv hUI a) = x`
- `IsAutotopism.rightInversive_derived {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hRI : IsRightInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) {α β γ : Equiv.Perm M}`
    `(h : IsAutotopism op α β γ) :`
    `IsAutotopism op γ (twoSidedInvEquiv hUI * β * twoSidedInvEquiv hUI) α` (Thm 29.7.5 (1))
- `IsAutotopism.leftInversive_derived {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hLI : IsLeftInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) {α β γ : Equiv.Perm M}`
    `(h : IsAutotopism op α β γ) :`
    `IsAutotopism op (twoSidedInvEquiv hUI * α * twoSidedInvEquiv hUI) γ β` (Thm 29.7.5 (2))
- `IsAutotopism.inversive_derived {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `(hInv : IsInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) {α β γ : Equiv.Perm M}`
    `(h : IsAutotopism op α β γ) :`
    `IsAutotopism op β (twoSidedInvEquiv hUI * γ * twoSidedInvEquiv hUI)`
    `(twoSidedInvEquiv hUI * α * twoSidedInvEquiv hUI)` (Thm 29.7.5 (3))
- `isMoufangMagmaOp_iff_shift_autotopism {op : M → M → M} (hQ : IsQuasigroupOp op) :`
    `IsMoufangMagmaOp op ↔ ∀ a : M,`
    `IsAutotopism op (leftShiftEquiv hQ a) (rightShiftEquiv hQ a)`
    `(rightShiftEquiv hQ a * leftShiftEquiv hQ a) ∧`
    `IsAutotopism op (leftShiftEquiv hQ a) (rightShiftEquiv hQ a)`
    `(leftShiftEquiv hQ a * rightShiftEquiv hQ a)` (Prop 29.7.10)
- `autotopism_fix_e {op : M → M → M} {e : M} (hU : IsUnitalOp op e) {α β γ : Equiv.Perm M}`
    `(h : IsAutotopism op α β γ) (hαe : α e = e) : β = γ ∧ ∀ x : M, γ x = op (α x) (β e)`
    (Lem 29.7.11)
- `pseudoAut_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) (α : Equiv.Perm M)`
    `(hαe : α e = e) : List.TFAE [...]` (Prop 29.7.12)
  1. `∃ β γ : Equiv.Perm M, IsAutotopism op α β γ`
  2. `∃ β : Equiv.Perm M, IsAutotopism op α β β`
  3. `∃ c : M, IsAutotopism op α (rightShiftEquiv hL.2 c * α) (rightShiftEquiv hL.2 c * α)`
- `isPseudoAut_iff_exists_companion {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(α : Equiv.Perm M) : IsPseudoAut op e α ↔ ∃ c : M, IsPseudoAutWithCompanion e hL.2 α c`
    (Cor 29.7.14)
- `twoSidedInvEquiv_isSemiAut {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hF : IsFlexibleOp op)`
    `(hInv : IsInversiveOp op) (hUI : IsUniquelyInvertibleOp op e) :`
    `IsSemiAut op e (twoSidedInvEquiv hUI)` (Ex 29.7.18)
- `IsSemiEndo.map_natPower {op : M → M → M} {e : M} (hU : IsUnitalOp op e) {α : M → M}`
    `(hα : IsSemiEndo op e α) {p q : ℕ → M}`
    `(hp : ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m))`
    `(hq : ∀ n m : ℕ, 0 < n → 0 < m → op (q n) (q m) = q (n + m))`
    `(h1 : α (p 1) = q 1) : ∀ n : ℕ, 0 < n → α (p n) = q n` (Prop 29.7.19)
- `IsSemiEndo.map_intPower {op : M → M → M} {e : M} (hL : IsLoopOp op e) {α : M → M}`
    `(hα : IsSemiEndo op e α) {p q : ℤ → M}`
    `(hp : ∀ n m : ℤ, op (p n) (p m) = p (n + m)) (hq : ∀ n m : ℤ, op (q n) (q m) = q (n + m))`
    `(h1 : α (p 1) = q 1) : ∀ n : ℤ, α (p n) = q n` (Prop 29.7.19)
- `IsPseudoAut.isSemiAut_of_isMoufangOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) {α : Equiv.Perm M} (hPA : IsPseudoAut op e α) : IsSemiAut op e α`
    (Thm 29.7.20)
- `innerMapping_isPseudoAut_and_isSemiAut {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) {α : Equiv.Perm M} (hα : α ∈ innerMappingSubgroup hL) :`
    `IsPseudoAut op e α ∧ IsSemiAut op e α` (Thm 29.7.21)
- `loopConj_isPseudoAutWithCompanion {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e) (a : M) :`
    `IsPseudoAutWithCompanion e hL.2 (loopConj hL hUI a)`
    `(op (op (twoSidedInv hUI a) (twoSidedInv hUI a)) (twoSidedInv hUI a))` (Thm 29.7.22)
- `loopConj_isAut_of_cube_eq_e {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e) {a : M} (ha3 : op (op a a) a = e) :`
    `∀ x y : M, op (loopConj hL hUI a x) (loopConj hL hUI a y) = loopConj hL hUI a (op x y)`
    (Cor 29.7.23)
- `IsSemiEndo.map_inv_of_fix {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hUI : IsUniquelyInvertibleOp op e) {α : M → M} (hα : IsSemiEndo op e α) {x : M}`
    `(hx : α x = x) : α (twoSidedInv hUI x) = twoSidedInv hUI x` (Lem 29.7.24)
- `moufang_shift_commutator {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `(hUI : IsUniquelyInvertibleOp op e) (x y : M) :`
    `(leftShiftEquiv hL.2 (op x y))⁻¹ * leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 y =`
    `  rightShiftEquiv hL.2 x * (leftShiftEquiv hL.2 y)⁻¹ * (rightShiftEquiv hL.2 x)⁻¹ *`
    `    leftShiftEquiv hL.2 y ∧`
    `(rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y =`
    `  leftShiftEquiv hL.2 x * (rightShiftEquiv hL.2 y)⁻¹ * (leftShiftEquiv hL.2 x)⁻¹ *`
    `    rightShiftEquiv hL.2 y ∧`
    `(rightShiftEquiv hL.2 (op y x))⁻¹ * rightShiftEquiv hL.2 x * rightShiftEquiv hL.2 y =`
    `  leftShiftEquiv hL.2 x * leftShiftEquiv hL.2 (op (twoSidedInv hUI x) y) *`
    `    (leftShiftEquiv hL.2 y)⁻¹` (Prop 29.7.25)
- `moufang_assoc_inv_right {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `(hUI : IsUniquelyInvertibleOp op e) {x y z : M} (h : op (op x y) z = op x (op y z)) :`
    `op (op x y) (twoSidedInv hUI z) = op x (op y (twoSidedInv hUI z))` (Lem 29.7.27)
- `moufang_assoc_cycle_inv {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `(hUI : IsUniquelyInvertibleOp op e) {x y z : M} (h : op (op x y) z = op x (op y z)) :`
    `op (op y z) (twoSidedInv hUI x) = op y (op z (twoSidedInv hUI x))` (Lem 29.7.28)
- `moufang_assoc_perms {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `{x y z : M} (h : op (op x y) z = op x (op y z)) :`
    `op (op y z) x = op y (op z x) ∧ op (op z x) y = op z (op x y) ∧`
    `op (op y x) z = op y (op x z) ∧ op (op z y) x = op z (op y x) ∧`
    `op (op x z) y = op x (op z y)` (Lem 29.7.29)
- `moufang_assoc_triple_set {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `{x y z : M} (h : op (op x y) z = op x (op y z)) {a b c : M}`
    `(ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z) :`
    `op (op a b) c = op a (op b c)` (Lem 29.7.30)
- `moufang_assoc_pm_triple {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `(hUI : IsUniquelyInvertibleOp op e) {x y z : M} (h : op (op x y) z = op x (op y z))`
    `{a b c : M}`
    `(ha : a = x ∨ a = y ∨ a = z ∨ a = twoSidedInv hUI x ∨ a = twoSidedInv hUI y ∨`
    `  a = twoSidedInv hUI z)`
    `(hb : b = x ∨ b = y ∨ b = z ∨ b = twoSidedInv hUI x ∨ b = twoSidedInv hUI y ∨`
    `  b = twoSidedInv hUI z)`
    `(hc : c = x ∨ c = y ∨ c = z ∨ c = twoSidedInv hUI x ∨ c = twoSidedInv hUI y ∨`
    `  c = twoSidedInv hUI z) : op (op a b) c = op a (op b c)` (Thm 29.7.26)
- `moufang_assoc_pm_pair {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `(hUI : IsUniquelyInvertibleOp op e) (x y : M) {a b c : M}`
    `(ha : a = x ∨ a = y ∨ a = twoSidedInv hUI x ∨ a = twoSidedInv hUI y)`
    `(hb : b = x ∨ b = y ∨ b = twoSidedInv hUI x ∨ b = twoSidedInv hUI y)`
    `(hc : c = x ∨ c = y ∨ c = twoSidedInv hUI x ∨ c = twoSidedInv hUI y) :`
    `op (op a b) c = op a (op b c)` (Cor 29.7.31)

## `LeanGeom.Liner.Loops.MoufangTheorem` (§29.8–29.9)

### Definitions
- `leftProd (op : M → M → M) (e : M) (L : List M) : M := L.foldr op e` (§29.8)
- `rightProd (op : M → M → M) (e : M) (L : List M) : M := L.foldl op e` (§29.8)
- `IsDiassocOp (op : M → M → M) (e : M) : Prop :=`
    `∀ x y : M, ∃ H : Set M, IsSubgroupOp op e H ∧ x ∈ H ∧ y ∈ H` (Def 29.9.1)
- `leftCoset (op : M → M → M) (x : M) (C : Set M) : Set M := (fun c => op x c) '' C` (§29.9)

### Theorems and Lemmas
- `leftProd_nil (op : M → M → M) (e : M) : leftProd op e [] = e`
- `leftProd_cons (op : M → M → M) (e : M) (a : M) (L : List M) :`
    `leftProd op e (a :: L) = op a (leftProd op e L)`
- `leftProd_singleton {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (a : M) :`
    `leftProd op e [a] = a`
- `rightProd_nil (op : M → M → M) (e : M) : rightProd op e [] = e`
- `rightProd_singleton {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (a : M) :`
    `rightProd op e [a] = a`
- `rightProd_append_singleton (op : M → M → M) (e : M) (L : List M) (a : M) :`
    `rightProd op e (L ++ [a]) = op (rightProd op e L) a`
- `moufang_subgroup_of_leftProd_eq_rightProd {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e) {S : Set M}`
    `(hSinv : ∀ u ∈ S, twoSidedInv hUI u ∈ S)`
    `(hlr : ∀ L : List M, (∀ u ∈ L, u ∈ S) → leftProd op e L = rightProd op e L) :`
    `∃ H : Set M, IsSubgroupOp op e H ∧ S ⊆ H` (Lem 29.8.2)
- `moufang_drapal_lemma {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `(hUI : IsUniquelyInvertibleOp op e) {x y z : M} (hxyz : op (op x y) z = op x (op y z)) :`
    `let S : Set M := {u | u = x ∨ u = y ∨ u = z ∨ u = twoSidedInv hUI x ∨`
    `  u = twoSidedInv hUI y ∨ u = twoSidedInv hUI z}`
    `(∀ L : List M, (∀ u ∈ L, u ∈ S) → ∀ a ∈ S, ∀ b ∈ S,`
    `  op a (op (leftProd op e L) b) = op (op a (leftProd op e L)) b) ∧`
    `(∀ L : List M, (∀ u ∈ L, u ∈ S) → leftProd op e L = rightProd op e L)` (Lem 29.8.3)
- `moufang_theorem_general {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hM : IsMoufangOp op)`
    `{x y z : M} (hxyz : op (op x y) z = op x (op y z)) :`
    `∃ H : Set M, IsSubgroupOp op e H ∧ x ∈ H ∧ y ∈ H ∧ z ∈ H` (Thm 29.8.1)
- `IsMoufangOp.isDiassocOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) : IsDiassocOp op e` (Cor 29.9.2)
- `IsDiassocOp.isInversiveOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hD : IsDiassocOp op e) : IsInversiveOp op`
- `diassoc_cyclic_cosets {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hD : IsDiassocOp op e)`
    `{C : Set M} (hC : IsCyclicSubgroupOp op e C) :`
    `(∀ x y : M, leftCoset op x C = leftCoset op y C ∨`
    `  Disjoint (leftCoset op x C) (leftCoset op y C)) ∧`
    `(∃ κ : Cardinal.{u}, #M = #C * κ)` (Prop 29.9.3)

## `LeanGeom.Liner.Loops.NormalSubloop` (§29.10–29.11)

### Definitions
- `setMul (op : M → M → M) (A B : Set M) : Set M := {z | ∃ a ∈ A, ∃ b ∈ B, op a b = z}`
- `IsNormalMagmaSubset (op : M → M → M) (A : Set M) : Prop :=`
    `∀ x y : M, rightCoset op A (op x y) = rightCoset op (rightCoset op A x) y ∧`
    `  rightCoset op (leftCoset op x A) y = leftCoset op x (rightCoset op A y) ∧`
    `  leftCoset op x (leftCoset op y A) = leftCoset op (op x y) A ∧`
    `  leftCoset op x A = rightCoset op A x` (§29.11)
- `normalSubloopSetoid {op : M → M → M} {H : Set M} : Setoid M`
    with `r x y := leftCoset op x H = leftCoset op y H` (§29.11)
- `normalQuotientOp {op : M → M → M} {e : M} (hL : IsLoopOp op e) {H : Set M}`
    `(hH : IsSubloop op H) (heH : e ∈ H) (hN : IsNormalMagmaSubset op H) :`
    `Quotient (@normalSubloopSetoid M op H) → Quotient (@normalSubloopSetoid M op H) →`
    `  Quotient (@normalSubloopSetoid M op H)` (§29.11)
- `IsCharSubset (op : M → M → M) (S : Set M) : Prop :=`
    `∀ α : Equiv.Perm M, (∀ x y : M, op (α x) (α y) = α (op x y)) → α '' S = S` (Def 29.11.5)
- `involutions (op : M → M → M) (e : M) : Set M := {x | HasOrderTwo op e x}` (Ex 29.11.8)

### Theorems and Lemmas
- `cube_mem_loopCentre_of_commMoufang {op : M → M → M} {e : M} (hC : IsCommOp op)`
    `(hL : IsLoopOp op e) (hM : IsMoufangOp op) (a : M) : op (op a a) a ∈ loopCentre op`
    (Thm 29.10.1)
- `isNormalSubset_iff_three (op : M → M → M) (A : Set M) :`
    `IsNormalMagmaSubset op A ↔ ∀ x y : M,`
    `  rightCoset op (leftCoset op x A) y = leftCoset op x (rightCoset op A y) ∧`
    `  leftCoset op x (leftCoset op y A) = leftCoset op (op x y) A ∧`
    `  leftCoset op x A = rightCoset op A x` (Ex 29.11.1)
- `leftCoset_eq_self_of_isSubloop {op : M → M → M} {H : Set M} (hH : IsSubloop op H)`
    `{h : M} (hh : h ∈ H) : leftCoset op h H = H`
- `setMul_self_of_isSubloop {op : M → M → M} {e : M} (hU : IsUnitalOp op e)`
    `{H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) : setMul op H H = H`
- `normalSubloop_cosets {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `{H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hN : IsNormalMagmaSubset op H) :`
    `(∀ x y : M, y ∈ leftCoset op x H → leftCoset op x H = leftCoset op y H) ∧`
    `(∀ x y : M, leftCoset op x H = leftCoset op y H ∨`
    `  Disjoint (leftCoset op x H) (leftCoset op y H)) ∧`
    `(∀ x y : M, setMul op (leftCoset op x H) (leftCoset op y H) = leftCoset op (op x y) H) ∧`
    `(∀ a x y : M, leftCoset op a (leftCoset op x H) = leftCoset op a (leftCoset op y H) ∨`
    `  rightCoset op (leftCoset op x H) a = rightCoset op (leftCoset op y H) a →`
    `  leftCoset op x H = leftCoset op y H)` (Prop 29.11.2)
- `normalQuotientOp_isLoopOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `{H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) (hN : IsNormalMagmaSubset op H) :`
    `IsLoopOp (normalQuotientOp hL hH heH hN) (Quotient.mk (@normalSubloopSetoid M op H) e)`
    (§29.11)
- `isNormalSubset_iff_exists_hom_kernel {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `{H : Set M} (hH : IsSubloop op H) (heH : e ∈ H) :`
    `IsNormalMagmaSubset op H ↔`
    `  ∃ (N : Type u) (opN : N → N → N) (eN : N) (_ : IsLoopOp opN eN) (f : M → N),`
    `    (∀ x y : M, f (op x y) = opN (f x) (f y)) ∧ H = {x | f x = eN}` (Prop 29.11.3)
- `isNormalSubset_of_index_two [Finite M] {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hInv : IsInversiveOp op) {H : Set M} (hH : IsSubloop op H) (heH : e ∈ H)`
    `(hcard : Nat.card M = 2 * Nat.card H) : IsNormalMagmaSubset op H` (Prop 29.11.4)
- `isNormalSubset_of_isCharSubset_of_group {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hA : IsAssocOp op) {S : Set M} (hC : IsCharSubset op S) : IsNormalMagmaSubset op S` (Ex 29.11.6)
- `involutions_isCharSubset {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :`
    `IsCharSubset op (involutions op e)` (Ex 29.11.8)
- `involutions_isNormalSubset_of_isMoufangOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hM : IsMoufangOp op) : IsNormalMagmaSubset op (involutions op e)` (Prop 29.11.9)

## `LeanGeom.Liner.Loops.ConjugacyClosed` (§29.12)

### Definitions
- `IsLCCOp (op : M → M → M) : Prop := ∀ a b : M, ∃ c : M, ∀ x : M, op a (op b x) = op c (op a x)`
    (Def 29.12.1)
- `IsRCCOp (op : M → M → M) : Prop := ∀ a b : M, ∃ c : M, ∀ x : M, op (op x b) a = op (op x a) c`
    (Def 29.12.1)
- `IsCCOp (op : M → M → M) : Prop := IsLCCOp op ∧ IsRCCOp op` (Def 29.12.1)
- `IsExtraOp (op : M → M → M) : Prop := ∀ x y z : M, op x (op y (op z x)) = op (op (op x y) z) x`
    (Def 29.12.7)
- `noncomputable leftDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (x y : M) : M :=`
    `(leftShiftEquiv hQ x)⁻¹ y` (§29.12)
- `noncomputable rightDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (y x : M) : M :=`
    `(rightShiftEquiv hQ x)⁻¹ y` (§29.12)
- `noncomputable lccConj {op : M → M → M} (hQ : IsQuasigroupOp op) (a : M) : Equiv.Perm M :=`
    `(rightShiftEquiv hQ a)⁻¹ * leftShiftEquiv hQ a` (§29.12)
- `leftNucleus (op : M → M → M) : Set M := {x | ∀ a b : M, op x (op a b) = op (op x a) b}` (§29.12)
- `middleNucleus (op : M → M → M) : Set M := {x | ∀ a b : M, op a (op x b) = op (op a x) b}`
    (§29.12)
- `rightNucleus (op : M → M → M) : Set M := {x | ∀ a b : M, op a (op b x) = op (op a b) x}` (§29.12)
- `nucleus (op : M → M → M) : Set M := leftNucleus op ∩ middleNucleus op ∩ rightNucleus op` (§29.12)

### Theorems and Lemmas
- `isLCCOp_mirrorOp_iff (op : M → M → M) : IsLCCOp (mirrorOp op) ↔ IsRCCOp op`
- `isRCCOp_mirrorOp_iff (op : M → M → M) : IsRCCOp (mirrorOp op) ↔ IsLCCOp op`
- `isCCOp_mirrorOp_iff (op : M → M → M) : IsCCOp (mirrorOp op) ↔ IsCCOp op`
- `reversive_cc_tfae {op : M → M → M} {e : M} (hR : IsReversiveOp op e) : List.TFAE [...]`
    (Prop 29.12.2)
  1. `IsLCCOp op`
  2. `IsRCCOp op`
  3. `IsCCOp op`
- `isFlexibleOp_iff_isRightInversiveOp_of_isLCCOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hLCC : IsLCCOp op) : IsFlexibleOp op ↔ IsRightInversiveOp op` (Prop 29.12.3)
- `isFlexibleOp_iff_isLeftInversiveOp_of_isRCCOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hRCC : IsRCCOp op) : IsFlexibleOp op ↔ IsLeftInversiveOp op` (Prop 29.12.4)
- `cc_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hCC : IsCCOp op) : List.TFAE [...]`
    (Thm 29.12.5)
  1. `IsFlexibleOp op`
  2. `IsInversiveOp op`
  3. `IsMoufangOp op`
  4. `IsDiassocOp op e`
- `extra_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) : List.TFAE [...]` (Thm 29.12.8)
  1. `IsExtraOp op`
  2. `IsFlexibleOp op ∧ IsCCOp op`
  3. `IsInversiveOp op ∧ IsCCOp op`
  4. `IsMoufangOp op ∧ IsCCOp op`
  5. `IsDiassocOp op e ∧ IsCCOp op`
  6. `IsFlexibleOp op ∧ IsRightBolOp op ∧ IsLCCOp op`
- `IsExtraOp.isMoufangOp_and_isDiassocOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hEx : IsExtraOp op) : IsMoufangOp op ∧ IsDiassocOp op e` (Cor 29.12.9 (1))
- `isExtraOp_iff_isDiassocOp_of_isCCOp {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hCC : IsCCOp op) : IsExtraOp op ↔ IsDiassocOp op e` (Cor 29.12.9 (2))
- `mul_leftDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (x y : M) : op x (leftDiv hQ x y) = y`
- `leftDiv_mul {op : M → M → M} (hQ : IsQuasigroupOp op) (x y : M) : leftDiv hQ x (op x y) = y`
- `rightDiv_mul {op : M → M → M} (hQ : IsQuasigroupOp op) (y x : M) : op (rightDiv hQ y x) x = y`
- `mul_rightDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (y x : M) : rightDiv hQ (op y x) x = y`
- `lcc_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) : List.TFAE [...]` (Prop 29.12.10)
  1. `IsLCCOp op`
  2. `∀ a b x : M, op a (op b x) = op (lccConj hL.2 a b) (op a x)`
  3. `∀ a : M, IsAutotopism op (lccConj hL.2 a) (leftShiftEquiv hL.2 a) (leftShiftEquiv hL.2 a)`
- `lcc_leftNucleus_props {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hLCC : IsLCCOp op)`
    `(x a : M) :`
    `((x ∈ leftNucleus op ∨ lccConj hL.2 a x ∈ leftNucleus op) →`
    `  ∀ y : M, lccConj hL.2 a (op x y) = op (lccConj hL.2 a x) (lccConj hL.2 a y)) ∧`
    `(x ∈ leftNucleus op →`
    `  ∀ y z : M, op (lccConj hL.2 a (op x y)) z =`
    `    op (lccConj hL.2 a x) (op (lccConj hL.2 a y) z)) ∧`
    `(x ∈ leftNucleus op ↔ lccConj hL.2 a x ∈ leftNucleus op) ∧`
    `(x ∈ leftNucleus op ↔ x ∈ middleNucleus op)` (Lem 29.12.12)
- `lcc_leftNucleus_eq_middleNucleus_normalSubgroup {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hLCC : IsLCCOp op) :`
    `leftNucleus op = middleNucleus op ∧ IsSubgroupOp op e (leftNucleus op) ∧`
    `IsNormalMagmaSubset op (leftNucleus op)` (Thm 29.12.11)
- `autotopism_mid_id {op : M → M → M} {e : M} (hL : IsLoopOp op e) {α γ : Equiv.Perm M}`
    `(h : IsAutotopism op α 1 γ) :`
    `α = γ ∧ α = leftShiftEquiv hL.2 (α e) ∧ α e ∈ leftNucleus op` (Lem 29.12.14)
- `cc_div_identity {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hCC : IsCCOp op)`
    `(x y z v : M) :`
    `op x (leftDiv hL.2 v (op y z)) =`
    `  op (rightDiv hL.2 (op x (leftDiv hL.2 v y)) (leftDiv hL.2 v x))`
    `    (leftDiv hL.2 v (op x z))` (Lem 29.12.15)
- `cc_div_mem_leftNucleus {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hCC : IsCCOp op)`
    `(x v : M) : rightDiv hL.2 (op x (leftDiv hL.2 v e)) (leftDiv hL.2 v x) ∈ leftNucleus op`
    (Lem 29.12.16)
- `cc_nucleus_normalSubgroup_and_quotient_abelian {op : M → M → M} {e : M} (hL : IsLoopOp op e)`
    `(hCC : IsCCOp op) :`
    `(nucleus op = leftNucleus op ∧ leftNucleus op = middleNucleus op ∧`
    `  middleNucleus op = rightNucleus op) ∧`
    `∃ (hSG : IsSubgroupOp op e (nucleus op)) (hN : IsNormalMagmaSubset op (nucleus op)),`
    `  IsCommOp (normalQuotientOp hL hSG.1 hSG.2.1 hN) ∧`
    `  IsAssocOp (normalQuotientOp hL hSG.1 hSG.2.1 hN)` (Thm 29.12.13)
-/
