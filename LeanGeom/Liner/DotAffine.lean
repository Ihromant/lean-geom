import LeanGeom.Liner.DotAffine.Invertible
import LeanGeom.Liner.DotAffine.Inversive
import LeanGeom.Liner.DotAffine.Associative
import LeanGeom.Liner.DotAffine.Commutative
import LeanGeom.Liner.DotAffine.Boolean
import LeanGeom.Liner.DotAffine.Finite

/-!
# Dot Properties of Affine Spaces (Chapter 38, §38.1–38.6) — Topic Barrel

Re-exports all submodules of `LeanGeom/Liner/DotAffine/`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` (universe `u`)
unless noted otherwise.

> **BOOK CORRECTIONS:**
> - **Definition 38.2.1 (`IsLeftInversiveDot`):** Requires `o ∉ line a b` to exclude degenerate
>   configurations.
> - **Definition 38.3.1 (`IsAssociativeDot`):** Requires `o ∉ line a b` and `o ∉ line b c` to
>   exclude degenerate configurations.
> - **Theorem 38.2.11 (finite order, `inversiveDot_iff_exists_finite_moufang`):** Parameterized
>   by the Bruck–Slaby hypothesis `hBS` for finite commutative Moufang loops of exponent 3.

---

## 1. `LeanGeom.Liner.DotAffine.Invertible` (§38.1)

* `def IsInvertibleDot (X : Type u) [Liner X] : Prop :=` (Def 38.1.1)
  `∀ (o a b d β γ δ : X),`
  `IsParallel (line a b) (line d β) → IsParallel (line d β) (line δ γ) →`
  `¬ IsParallel (line δ γ) (line a d) → IsParallel (line a d) (line b δ) →`
  `IsParallel (line b δ) (line β γ) → (line b δ ∩ line d β ∩ line a γ).Nonempty →`
  `o ∈ line a γ → o ∈ line b β → o ∈ line d δ`
* `lemma IsInvertibleDot.subliner_of_isFlat (hInv : IsInvertibleDot X)`
  `{F : Set X} (hF : IsFlat F) : IsInvertibleDot F`
* `theorem isInvertibleDot_iff_forall_ternar_isInvertible (hAffSp : IsAffineSpace X) :`
  `IsInvertibleDot X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsInvertibleOp (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))`
  `(B.eDiagUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))` (Thm 38.1.2)
* `theorem isInvertiblePlus_of_isInvertibleDot (hAffSp : IsAffineSpace X)`
  `(hInv : IsInvertibleDot X) : IsInvertiblePlus X` (Prop 38.1.3)

---

## 2. `LeanGeom.Liner.DotAffine.Inversive` (§38.2)

* `def IsLeftInversiveDot (X : Type u) [Liner X] : Prop :=` (Def 38.2.1, corrected)
  `∀ (o a b c d α β γ δ : X),`
  `IsParallel (line a b) (line c d) → IsParallel (line c d) (line α β) →`
  `IsParallel (line α β) (line γ δ) → ¬ IsParallel (line γ δ) (line a d) →`
  `IsParallel (line a d) (line b c) → IsParallel (line b c) (line β γ) →`
  `IsParallel (line β γ) (line α δ) → line b c = line α δ → o ∉ line a b →`
  `o ∈ line a α → o ∈ line b β → o ∈ line c γ → o ∈ line d δ`
* `lemma IsLeftInversiveDot.subliner_of_isFlat (hLI : IsLeftInversiveDot X)`
  `{F : Set X} (hF : IsFlat F) : IsLeftInversiveDot F`
* `theorem isLeftInversiveDot_iff_forall_ternar_isLeftInversive (hAffSp : IsAffineSpace X) :`
  `IsLeftInversiveDot X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsLeftInversiveOp (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))` (Thm 38.2.2)
* `theorem isInvertibleDot_of_isLeftInversiveDot (hAffSp : IsAffineSpace X)`
  `(hLI : IsLeftInversiveDot X) : IsInvertibleDot X` (Cor 38.2.4)
* `def IsRightInversiveDot (X : Type u) [Liner X] : Prop :=` (Def 38.2.5)
  `∀ (D : Set X) (_hD : IsLine D) (o a c α γ b d β δ : X),`
  `o ∈ D → a ∈ D → c ∈ D → α ∈ D → γ ∈ D →`
  `b ∉ D → d ∉ D → β ∉ D → δ ∉ D →`
  `IsParallel (line a b) (line c d) → IsParallel (line c d) (line α β) →`
  `IsParallel (line α β) (line γ δ) → ¬ IsParallel (line γ δ) (line a d) →`
  `IsParallel (line a d) (line b c) → IsParallel (line b c) (line β γ) →`
  `IsParallel (line β γ) (line α δ) → o ∈ line b β → o ∈ line d δ`
* `lemma IsRightInversiveDot.subliner_of_isFlat (hRI : IsRightInversiveDot X)`
  `{F : Set X} (hF : IsFlat F) : IsRightInversiveDot F`
* `theorem isRightInversiveDot_iff_forall_ternar_isRightInversive (hAffSp : IsAffineSpace X) :`
  `IsRightInversiveDot X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `IsRightInversiveOp (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))` (Thm 38.2.6)
* `theorem isInversivePlus_of_isRightInversiveDot (hAffSp : IsAffineSpace X)`
  `(hRI : IsRightInversiveDot X) : IsInversivePlus X` (Prop 38.2.8)
* `theorem isHypersymmetric_of_isRightInversiveDot (hAffSp : IsAffineSpace X)`
  `(hRI : IsRightInversiveDot X) : IsHypersymmetric X` (Prop 38.2.9)
* `def IsInversiveDot (X : Type u) [Liner X] : Prop :=` (Def 38.2.10)
  `IsRightInversiveDot X ∧ IsLeftInversiveDot X`
* `theorem inversiveDot_tfae (hAffSp : IsAffineSpace X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : List.TFAE` (Thm 38.2.11, 1-based):
  1. `IsInversiveDot X`
  2. `IsRightInversiveDot X`
  3. `IsHypersymmetric X`
  4. `IsShearLiner X`
  5. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
     `M.IsLinear ∧ M.IsDistrib ∧ M.IsCommPlus ∧ M.IsAltDot`
  6. `∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
     `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus ∧ M.IsAltDot`
  7. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `(B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufang`
  8. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `(B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsMoufangDot`
  9. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `(B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop.IsInversiveDot`
* `theorem inversiveDot_iff_exists_finite_moufang (hAffSp : IsAffineSpace X)` (Thm 38.2.11, finite)
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (_hFin : LineFinite X)`
  `(hBS : ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
    `let bl := (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).toBiloop;`
    `bl.IsCommPlus → bl.IsMoufangPlus → HasExpThreeOp bl.add bl.zero →`
    `loopCentre bl.add = {bl.zero} → False) :`
  `IsInversiveDot X ↔ ∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
  `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
  `M.IsLinear ∧ M.IsDistrib ∧ M.toBiloop.IsMoufang`

---

## 3. `LeanGeom.Liner.DotAffine.Associative` (§38.3)

* `def IsAssociativeDot (X : Type u) [Liner X] : Prop :=` (Def 38.3.1, corrected)
  `∀ (o a b c d α β γ δ : X),`
  `IsParallel (line a b) (line c d) → IsParallel (line c d) (line α β) →`
  `IsParallel (line α β) (line γ δ) → ¬ IsParallel (line γ δ) (line a d) →`
  `IsParallel (line a d) (line b c) → IsParallel (line b c) (line β γ) →`
  `IsParallel (line β γ) (line α δ) → o ∉ line a b → o ∉ line b c →`
  `o ∈ line a α → o ∈ line b β → o ∈ line c γ → o ∈ line d δ`
* `lemma IsAssociativeDot.subliner_of_isFlat (hAD : IsAssociativeDot X)`
  `{F : Set X} (hF : IsFlat F) : IsAssociativeDot F`
* `theorem associativeDot_tfae (hAffSp : IsAffineSpace X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : List.TFAE`
  (Thm 38.3.2, Klingenberg, 1955, 1-based):
  1. `IsAssociativeDot X`
  2. `IsDesarguesian X`
  3. `IsDilationLiner X`
  4. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `(B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsAssocDot`
  5. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
     `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc`
  6. `∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
     `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc`

---

## 4. `LeanGeom.Liner.DotAffine.Commutative` (§38.4)

* `def IsCommutativeDot (X : Type u) [Liner X] : Prop :=` (Def 38.4.1)
  `∀ (a b c α β γ : X),`
  `IsParallel (line a b) (line α c) → IsParallel (line α c) (line β γ) →`
  `¬ IsParallel (line β γ) (line b c) → IsParallel (line b c) (line a γ) →`
  `IsParallel (line a γ) (line α β) →`
  `AreParaconcurrent ({line a α, line b β, line c γ} : Set (Set X))`
* `lemma IsCommutativeDot.subliner_of_isFlat (hCD : IsCommutativeDot X)`
  `{F : Set X} (hF : IsFlat F) : IsCommutativeDot F`
* `theorem isRightInversiveDot_of_isCommutativeDot (hAffSp : IsAffineSpace X)`
  `(hCD : IsCommutativeDot X) : IsRightInversiveDot X` (Lem 38.4.3)
* `theorem commutativeDot_tfae (hAffSp : IsAffineSpace X)`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : List.TFAE` (Thm 38.4.4, 1-based):
  1. `IsCommutativeDot X`
  2. `IsPappian X`
  3. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `(B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).IsCommDot`
  4. `∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
     `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm`
  5. `∃ (P : Set X) (hP : IsPlane P) (B : AffineBase P),`
     `let M := B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP);`
     `M.IsLinear ∧ M.IsDistrib ∧ M.IsAssoc ∧ M.IsComm`

---

## 5. `LeanGeom.Liner.DotAffine.Boolean` (§38.5)

* `def IsInvolutiveElem {M : Type u} (op : M → M → M) (e x : M) : Prop :=` (Def 38.5.1)
  `op x x = e ∧ x ≠ e`
* `theorem isBoolean_iff_forall_ternar_no_involutive_dot (hAffSp : IsAffineSpace X) :`
  `IsBoolean X ↔ ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P)`
  `(a : B.diagUnits (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)),`
  `¬ IsInvolutiveElem (B.dotUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP))`
  `(B.eDiagUnit (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) a` (Thm 38.5.2)

---

## 6. `LeanGeom.Liner.DotAffine.Finite` (§38.6)

* `theorem finite_affineSpace_dot_tfae (hAffSp : IsAffineSpace X) (hFin : LineFinite X) :`
  `List.TFAE` (Thm 38.6.1, Part 1, 1-based):
  1. `IsCommutativeDot X`
  2. `IsAssociativeDot X`
  3. `IsInversiveDot X`
  4. `IsPappian X`
  5. `IsDesarguesian X`
  6. `IsDilationLiner X`
  7. `IsShearLiner X`
* `theorem prime_affineSpace_dot_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) : List.TFAE` (Thm 38.6.1, Part 2, 1-based):
  1. `IsCommutativeDot X`
  2. `IsAssociativeDot X`
  3. `IsInversiveDot X`
  4. `IsPappian X`
  5. `IsDesarguesian X`
  6. `IsDilationLiner X`
  7. `IsShearLiner X`
  8. `IsThalesian X`
  9. `IsTranslationLiner X`
  10. `IsDirTranslation X`
  11. `IsCommutativePlus X`
  12. `IsAssociativePlus X`
  13. `IsInversivePlus X`
  14. `IsCommutativePuls X`
  15. `IsAssociativePuls X`
  16. `IsInversivePuls X`
  17. `IsLeftInversivePuls X`
* `theorem isPappian_and_isDesarguesian_of_order_le_six (hAffSp : IsAffineSpace X) {n : ℕ}`
  `(h2 : IsKBalancedWith X 2 (n : Cardinal.{u})) (hn : n ≤ 6) :`
  `IsPappian X ∧ IsDesarguesian X` (Cor 38.6.2)
* `theorem isPappian_and_isDesarguesian_projective_of_order_le_six {Y : Type u} [Liner Y] {n : ℕ}`
  `(hOrd : HasProjectiveOrder Y n) (hn : n ≤ 6) :`
  `IsPappian Y ∧ IsDesarguesian Y` (Cor 38.6.3)
-/
