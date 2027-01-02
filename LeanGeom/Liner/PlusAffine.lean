import LeanGeom.Liner.PlusAffine.Invertible
import LeanGeom.Liner.PlusAffine.Inversive
import LeanGeom.Liner.PlusAffine.Associative
import LeanGeom.Liner.PlusAffine.Commutative
import LeanGeom.Liner.PlusAffine.Boolean
import LeanGeom.Liner.PlusAffine.Prime

/-!
# Plus Properties of Affine Spaces (Chapter 36, §36.1–36.6) — Topic Barrel

Re-exports all submodules of `LeanGeom/Liner/PlusAffine/`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` (universe `u`).

---

## 1. `LeanGeom.Liner.PlusAffine.Invertible` (§36.1)

* `def IsInvertiblePlus (X : Type u) [Liner X] : Prop :=` (Def 36.1.1)
  `∀ (a b c α β γ o : X), o ∈ line a α → o ∈ line b β → o ∈ line c γ →`
  `IsParallel (line a c) (line o b) → IsParallel (line o b) (line o β) →`
  `IsParallel (line o β) (line α γ) → ¬ IsParallel (line α γ) (line b γ) →`
  `IsParallel (line b γ) (line o α) → IsParallel (line o α) (line o a) →`
  `IsParallel (line o a) (line c β) → IsParallel (line a b) (line c o) →`
  `IsParallel (line c o) (line o γ) → IsParallel (line c o) (line α β)`
* `lemma isAffinePlane_of_isAffineSpace_isPlane (hAffSp : IsAffineSpace X)`
  `{P : Set X} (hP : IsPlane P) : IsAffinePlane P`
* `lemma isParallel_subliner_iff {F : Set X} (hF : IsFlat F) (a b c d : F) :`
  `IsParallel (line a b : Set F) (line c d : Set F) ↔`
  `IsParallel (line a.1 b.1 : Set X) (line c.1 d.1 : Set X)`
* `lemma IsInvertiblePlus.subliner_of_isFlat (hInv : IsInvertiblePlus X)`
  `{F : Set X} (hF : IsFlat F) : IsInvertiblePlus F`
* `theorem isInvertiblePlus_iff_forall_ternar_isInvertible (hAffSp : IsAffineSpace X) :`
  `IsInvertiblePlus X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsInvertibleOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  `(B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))` (Thm 36.1.2)
* `theorem isInvertiblePlus_iff_forall_ternar_isIntAssoc (hAffSp : IsAffineSpace X) :`
  `IsInvertiblePlus X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsIntAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus` (Thm 36.1.3)

---

## 2. `LeanGeom.Liner.PlusAffine.Inversive` (§36.2)

* `def IsInversivePlus (X : Type u) [Liner X] : Prop :=` (Def 36.2.1)
  `∀ (D : Set X) (_hD : IsLine D) (a d α δ b c β γ : X),`
  `a ∈ D → d ∈ D → α ∈ D → δ ∈ D → b ∉ D → c ∉ D → β ∉ D → γ ∉ D →`
  `IsParallel (line a b) (line c d) → IsParallel (line c d) (line α β) →`
  `IsParallel (line α β) (line γ δ) → ¬ IsParallel (line γ δ) (line a c) →`
  `IsParallel (line a c) (line b d) → IsParallel (line b d) (line α γ) →`
  `IsParallel (line α γ) (line β δ) → IsSubparallel (line b β) D →`
  `IsSubparallel (line c γ) D`
* `lemma IsInversivePlus.subliner_of_isFlat (hInv : IsInversivePlus X)`
  `{F : Set X} (hF : IsFlat F) : IsInversivePlus F`
* `theorem inversivePlus_tfae (hAffSp : IsAffineSpace X) : List.TFAE` (Thm 36.2.2, 1-based):
  1. `IsInversivePlus X`
  2. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  3. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  4. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  5. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  6. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsRightBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  7. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  8. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `IsMoufangOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
* `theorem isCyclicSubgroupOp_plus_of_isInversivePlus_prime_order` (Cor 36.2.3)
  `(hAffSp : IsAffineSpace X) (hInv : IsInversivePlus X)`
  `{p : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 (p : Cardinal.{u}))`
  `(P : Set X) (hP : IsPlane P) (B : AffineBase P) :`
  `let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP;`
  `IsCyclicSubgroupOp (B.toTernar hAP).plus (B.oDiag hAP) Set.univ`

---

## 3. `LeanGeom.Liner.PlusAffine.Associative` (§36.3)

* `def IsAssociativePlus (X : Type u) [Liner X] : Prop :=` (Def 36.3.1)
  `∀ (a b c d α β γ δ : X),`
  `IsParallel (line a b) (line c d) → IsParallel (line c d) (line α β) →`
  `IsParallel (line α β) (line γ δ) → ¬ IsParallel (line γ δ) (line b c) →`
  `IsParallel (line b c) (line a d) → IsParallel (line a d) (line β γ) →`
  `IsParallel (line β γ) (line α δ) → IsParallel (line a α) (line b β) →`
  `IsParallel (line b β) (line c γ) → IsParallel (line d δ) (line a α)`
* `lemma IsAssociativePlus.subliner_of_isFlat (hAssoc : IsAssociativePlus X)`
  `{F : Set X} (hF : IsFlat F) : IsAssociativePlus F`
* `lemma isAssociativePlus_degenerate (hAffSp : IsAffineSpace X)` (Lem 36.3.3)
  `{a b c d α β γ δ : X}`
  `(h1 : IsParallel (line a b) (line c d)) (h2 : IsParallel (line c d) (line α β))`
  `(h3 : IsParallel (line α β) (line γ δ)) (h4 : ¬ IsParallel (line γ δ) (line b c))`
  `(h5 : IsParallel (line b c) (line a d)) (h6 : IsParallel (line a d) (line β γ))`
  `(h7 : IsParallel (line β γ) (line α δ)) (h8 : IsParallel (line a α) (line b β))`
  `(h9 : IsParallel (line b β) (line c γ))`
  `(hdeg : IsSubparallel (line a b) (line a α) ∨ IsSubparallel (line a α) (line a b) ∨`
  `IsSubparallel (line a d) (line a α) ∨ IsSubparallel (line a α) (line a d)) :`
  `IsParallel (line d δ) (line a α)`
* `lemma isAssociativePlus_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `IsAssociativePlus X`
* `theorem isAssociativePlus_iff_forall_ternar_isAssoc (hAffSp : IsAffineSpace X) :`
  `IsAssociativePlus X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus` (Thm 36.3.2)
* `theorem isDirTranslation_of_isAssociativePlus_prime_pow (hAffSp : IsAffineSpace X)`
  `(hAssoc : IsAssociativePlus X) {p n : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u})) : IsDirTranslation X` (Thm 36.3.8)

---

## 4. `LeanGeom.Liner.PlusAffine.Commutative` (§36.4)

* `def IsCommutativePlus (X : Type u) [Liner X] : Prop :=` (Def 36.4.1)
  `∀ (a b c α β γ : X),`
  `IsParallel (line a b) (line α c) → IsParallel (line α c) (line β γ) →`
  `¬ IsParallel (line β γ) (line α β) → IsParallel (line α β) (line a γ) →`
  `IsParallel (line a γ) (line b c) → IsParallel (line a α) (line b β) →`
  `IsParallel (line b β) (line c γ)`
* `lemma IsCommutativePlus.subliner_of_isFlat (hComm : IsCommutativePlus X)`
  `{F : Set X} (hF : IsFlat F) : IsCommutativePlus F`
* `theorem isCommutativePlus_iff_forall_ternar_isComm (hAffSp : IsAffineSpace X) :`
  `IsCommutativePlus X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsCommOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus` (Thm 36.4.2)
* `lemma isCommutativePlus_subparallel (hAffSp : IsAffineSpace X) (hComm : IsCommutativePlus X)`
  `{a b c α β γ : X}`
  `(h1 : IsParallel (line a b) (line α c)) (h2 : IsParallel (line α c) (line β γ))`
  `(h3 : ¬ IsParallel (line β γ) (line α β)) (h4 : IsParallel (line α β) (line a γ))`
  `(h5 : IsParallel (line a γ) (line b c))`
  `(hsub : IsSubparallel (line a α) (line b β) ∨ IsSubparallel (line b β) (line a α)) :`
  `IsSubparallel (line c γ) (line a α) ∨ IsSubparallel (line c γ) (line b β)` (Lem 36.4.3)
* `theorem isAssociativePlus_of_isCommutativePlus (hAffSp : IsAffineSpace X)`
  `(hComm : IsCommutativePlus X) : IsAssociativePlus X` (Thm 36.4.4)
* `theorem isCommutativePlus_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `IsCommutativePlus X` (Cor 36.4.9)

---

## 5. `LeanGeom.Liner.PlusAffine.Boolean` (§36.5)

* `theorem isBoolean_iff_forall_ternar_isBoolean (hAffSp : IsAffineSpace X) :` (Thm 36.5.1)
  `IsBoolean X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsBooleanOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).plus`
  `(B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))`
* `theorem isCommutativePlus_of_isBoolean (hAffSp : IsAffineSpace X) (hBool : IsBoolean X) :`
  `IsCommutativePlus X` (Thm 36.5.2)
* `theorem exists_order_two_pow_of_isBoolean_finite (hAffSp : IsAffineSpace X)` (Cor 36.5.3)
  `(hBool : IsBoolean X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}`
  `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) : ∃ n : ℕ, 2 ≤ n ∧ k = 2 ^ n`
* `theorem exists_booleanParallelogram_of_isInvertiblePlus_even (hAffSp : IsAffineSpace X)`
  `(hInv : IsInvertiblePlus X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}`
  `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (heven : Even k) :`
  `∃ a b c d : X, IsBooleanParallelogram a b c d` (Cor 36.5.4)
* `theorem exists_booleanParallelogram_iff_even_of_isInversivePlus (hAffSp : IsAffineSpace X)`
  `(hInv : IsInversivePlus X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}`
  `(h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :`
  `(∃ a b c d : X, IsBooleanParallelogram a b c d) ↔ Even k` (Prop 36.5.5)

---

## 6. `LeanGeom.Liner.PlusAffine.Prime` (§36.6)

* `theorem isInversivePlus_of_isAssociativePlus (hAffSp : IsAffineSpace X)`
  `(hAssoc : IsAssociativePlus X) : IsInversivePlus X`
* `theorem prime_affineSpace_plus_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) : List.TFAE` (Thm 36.6.1, 1-based):
  1. `IsPappian X`
  2. `IsDesarguesian X`
  3. `IsThalesian X`
  4. `IsTranslationLiner X`
  5. `IsDirTranslation X`
  6. `IsCommutativePlus X`
  7. `IsAssociativePlus X`
  8. `IsInversivePlus X`
-/
