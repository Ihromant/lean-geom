import LeanGeom.Liner.PulsAffine.Invertible
import LeanGeom.Liner.PulsAffine.Inversive
import LeanGeom.Liner.PulsAffine.Associative
import LeanGeom.Liner.PulsAffine.Commutative
import LeanGeom.Liner.PulsAffine.Boolean
import LeanGeom.Liner.PulsAffine.Prime

/-!
# Puls Properties of Affine Spaces (Chapter 37, §37.1–37.6) — Topic Barrel

Re-exports all submodules of `LeanGeom/Liner/PulsAffine/`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` (universe `u`).

---

## 1. `LeanGeom.Liner.PulsAffine.Invertible` (§37.1)

* `def IsInvertiblePuls (X : Type u) [Liner X] : Prop :=` (Def 37.1.1)
  `∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →`
  `∀ (a b c a' b' c' : X), a ∈ L → b ∈ L → c ∈ L → a' ∈ L' → b' ∈ L' → c' ∈ L' →`
  `IsParallel (line a a') (line b b') → IsParallel (line b b') (line c c') →`
  `IsParallel (line a b') (line b c') → IsParallel (line a' b) (line b' c)`
* `lemma IsInvertiblePuls.subliner_of_isFlat (hInv : IsInvertiblePuls X)`
  `{F : Set X} (hF : IsFlat F) : IsInvertiblePuls F`
* `theorem isInvertiblePuls_iff_forall_ternar_isInvertible (hAffSp : IsAffineSpace X) :`
  `IsInvertiblePuls X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsInvertibleOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
  `(B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))` (Thm 37.1.2)
* `theorem isInvertiblePuls_iff_forall_ternar_isIntAssoc (hAffSp : IsAffineSpace X) :`
  `IsInvertiblePuls X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsIntAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls` (Thm 37.1.3)

---

## 2. `LeanGeom.Liner.PulsAffine.Inversive` (§37.2)

* `def IsLeftInversivePuls (X : Type u) [Liner X] : Prop :=` (Def 37.2.1)
  `∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →`
  `∀ (a b α β a' b' α' β' : X),`
  `a ∈ L → b ∈ L → α ∈ L → β ∈ L → a' ∈ L' → b' ∈ L' → α' ∈ L' → β' ∈ L' →`
  `IsParallel (line a a') (line b b') → IsParallel (line b b') (line α α') →`
  `IsParallel (line α α') (line β β') → IsParallel (line a b') (line α β') →`
  `IsParallel (line a' b) (line α' β)`
* `lemma IsLeftInversivePuls.subliner_of_isFlat (hInv : IsLeftInversivePuls X)`
  `{F : Set X} (hF : IsFlat F) : IsLeftInversivePuls F`
* `theorem leftInversivePuls_tfae (hAffSp : IsAffineSpace X) : List.TFAE` (Thm 37.2.2, 1-based):
  1. `IsLeftInversivePuls X`
  2. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
  3. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
* `theorem isCyclicSubgroupOp_puls_of_isLeftInversivePuls_prime_order` (Cor 37.2.3)
  `(hAffSp : IsAffineSpace X) (hLI : IsLeftInversivePuls X)`
  `{p : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 (p : Cardinal.{u}))`
  `(P : Set X) (hP : IsPlane P) (B : AffineBase P) :`
  `let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP;`
  `IsCyclicSubgroupOp (B.toTernar hAP).puls (B.oDiag hAP) Set.univ`
* `def IsRightInversivePuls (X : Type u) [Liner X] : Prop :=` (Def 37.2.5)
  `∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →`
  `∀ (x y z a b a' b' : X),`
  `x ∈ L → y ∈ L → z ∈ L → a ∈ L' → b ∈ L' → a' ∈ L' → b' ∈ L' →`
  `IsParallel (line x a) (line y b) → IsParallel (line y a) (line z b) →`
  `IsParallel (line x a') (line y b') → IsParallel (line y a') (line z b')`
* `lemma IsRightInversivePuls.subliner_of_isFlat (hInv : IsRightInversivePuls X)`
  `{F : Set X} (hF : IsFlat F) : IsRightInversivePuls F`
* `theorem isRightInversivePuls_iff_forall_ternar_isRightInversive (hAffSp : IsAffineSpace X) :`
  `IsRightInversivePuls X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
  (Thm 37.2.6)
* `def IsInversivePuls (X : Type u) [Liner X] : Prop :=` (Def 37.2.7)
  `IsLeftInversivePuls X ∧ IsRightInversivePuls X`
* `theorem inversivePuls_tfae (hAffSp : IsAffineSpace X) : List.TFAE` (Thm 37.2.8, 1-based):
  1. `IsInversivePuls X`
  2. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
  3. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
  4. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsMoufangOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`

---

## 3. `LeanGeom.Liner.PulsAffine.Associative` (§37.3)

* `def IsAssociativePuls (X : Type u) [Liner X] : Prop :=` (Def 37.3.1)
  `∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →`
  `∀ (a b α β a' b' α' β' : X),`
  `a ∈ L → b ∈ L → α ∈ L → β ∈ L → a' ∈ L' → b' ∈ L' → α' ∈ L' → β' ∈ L' →`
  `IsParallel (line a a') (line α α') → IsParallel (line a b') (line α β') →`
  `IsParallel (line a' b) (line α' β) → IsParallel (line b b') (line β β')`
* `lemma IsAssociativePuls.subliner_of_isFlat (hAssoc : IsAssociativePuls X)`
  `{F : Set X} (hF : IsFlat F) : IsAssociativePuls F`
* `lemma IsAssociativePuls.puls_isAssocOp (hAP : IsAffinePlane X) (hAssoc : IsAssociativePuls X)`
  `(B : AffineBase X) : IsAssocOp (B.toTernar hAP).puls`
* `theorem isAssociativePuls_iff_forall_ternar_isAssoc (hAffSp : IsAffineSpace X) :`
  `IsAssociativePuls X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls` (Thm 37.3.2)
* `theorem isDirTranslation_of_isAssociativePuls_prime_pow (hAffSp : IsAffineSpace X)`
  `(hAssoc : IsAssociativePuls X) {p n : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u})) : IsDirTranslation X` (Thm 37.3.3)

---

## 4. `LeanGeom.Liner.PulsAffine.Commutative` (§37.4)

* `def IsCommutativePuls (X : Type u) [Liner X] : Prop :=` (Def 37.4.1)
  `∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →`
  `∀ (a b c a' b' c' : X), a ∈ L → b ∈ L → c ∈ L → a' ∈ L' → b' ∈ L' → c' ∈ L' →`
  `IsParallel (line a b') (line a' b) → IsParallel (line b c') (line b' c) →`
  `IsParallel (line a c') (line a' c)`
* `lemma IsCommutativePuls.subliner_of_isFlat (hComm : IsCommutativePuls X)`
  `{F : Set X} (hF : IsFlat F) : IsCommutativePuls F`
* `theorem isCommutativePuls_iff_forall_ternar_isComm (hAffSp : IsAffineSpace X) :`
  `IsCommutativePuls X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsCommOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls` (Thm 37.4.2)
* `theorem isAssociativePuls_of_isCommutativePuls (hAffSp : IsAffineSpace X)`
  `(hComm : IsCommutativePuls X) : IsAssociativePuls X` (Thm 37.4.3)
* `theorem isCommutativePuls_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `IsCommutativePuls X` (Cor 37.4.4)

---

## 5. `LeanGeom.Liner.PulsAffine.Boolean` (§37.5)

* `theorem isBoolean_iff_forall_ternar_puls_isBoolean (hAffSp : IsAffineSpace X) :` (Thm 37.5.1)
  `IsBoolean X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsBooleanOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls`
  `(B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))`
* `theorem isCommutativePuls_of_isBoolean (hAffSp : IsAffineSpace X) (hBool : IsBoolean X) :`
  `IsCommutativePuls X` (Thm 37.5.2)
* `theorem exists_booleanParallelogram_of_isInvertiblePuls_even (hAffSp : IsAffineSpace X)`
  `(hInv : IsInvertiblePuls X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}`
  `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (heven : Even k) :`
  `∃ a b c d : X, IsBooleanParallelogram a b c d` (Cor 37.5.3)
* `theorem exists_booleanParallelogram_iff_even_of_isInversivePuls (hAffSp : IsAffineSpace X)`
  `(hInv : IsInversivePuls X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}`
  `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :`
  `(∃ a b c d : X, IsBooleanParallelogram a b c d) ↔ Even k` (Prop 37.5.4)

---

## 6. `LeanGeom.Liner.PulsAffine.Prime` (§37.6)

* `theorem isInversivePuls_of_isAssociativePuls (hAffSp : IsAffineSpace X)`
  `(hAssoc : IsAssociativePuls X) : IsInversivePuls X`
* `theorem prime_affineSpace_puls_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) : List.TFAE` (Thm 37.6.1, 1-based):
  1. `IsPappian X`
  2. `IsDesarguesian X`
  3. `IsThalesian X`
  4. `IsTranslationLiner X`
  5. `IsDirTranslation X`
  6. `IsCommutativePlus X`
  7. `IsAssociativePlus X`
  8. `IsInversivePlus X`
  9. `IsCommutativePuls X`
  10. `IsAssociativePuls X`
  11. `IsInversivePuls X`
  12. `IsLeftInversivePuls X`
-/
