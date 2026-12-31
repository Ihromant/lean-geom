import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.LinearTernars
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.BasedPlanes.Shears
import LeanGeom.Liner.BasedPlanes.Scales
import LeanGeom.Liner.BasedPlanes.Homotheties
import LeanGeom.Liner.BasedPlanes.Kernel
import LeanGeom.Liner.BasedPlanes.Summary

/-!
# Affine Transformations of Based Affine Planes (Chapter 32)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/BasedPlanes/` (Sections 32.1–32.8).

## API Index

### 1. Algebraic Properties of Biloops (`LeanGeom.Liner.BasedPlanes.Biloops`, Section 32.1)
- `Biloop.isLoopOp_add (B : Biloop R) : IsLoopOp B.add B.zero`
- `Biloop.mul_ne_zero (B : Biloop R) {x y : R} (hx : x ≠ B.zero) (hy : y ≠ B.zero) :`
  `B.mul x y ≠ B.zero`
- `Biloop.mulUnits (B : Biloop R) (x y : {z : R // z ≠ B.zero}) : {z : R // z ≠ B.zero} :=`
  `⟨B.mul x.1 y.1, B.mul_ne_zero x.2 y.2⟩`
- `Biloop.oneUnit (B : Biloop R) : {z : R // z ≠ B.zero} := ⟨B.one, B.zero_ne_one.symm⟩`
- `Biloop.isLoopOp_mulUnits (B : Biloop R) : IsLoopOp B.mulUnits B.oneUnit`
- `Biloop.IsCommPlus (B : Biloop R) : Prop := IsCommOp B.add` (Def 32.1.1–32.1.2)
- `Biloop.IsCommDot (B : Biloop R) : Prop := IsCommOp B.mul`
- `Biloop.IsComm (B : Biloop R) : Prop := B.IsCommPlus ∧ B.IsCommDot`
- `Biloop.IsAssocPlus (B : Biloop R) : Prop := IsAssocOp B.add`
- `Biloop.IsAssocDot (B : Biloop R) : Prop := IsAssocOp B.mul`
- `Biloop.IsAssoc (B : Biloop R) : Prop := B.IsAssocPlus ∧ B.IsAssocDot`
- `Biloop.IsMoufangPlus (B : Biloop R) : Prop := IsMoufangOp B.add`
- `Biloop.IsMoufangDot (B : Biloop R) : Prop := IsMoufangOp B.mul`
- `Biloop.IsMoufang (B : Biloop R) : Prop := B.IsMoufangPlus ∧ B.IsMoufangDot`
- `Biloop.IsAltPlus (B : Biloop R) : Prop := IsAltOp B.add`
- `Biloop.IsAltDot (B : Biloop R) : Prop := IsAltOp B.mul`
- `Biloop.IsAlt (B : Biloop R) : Prop := B.IsAltPlus ∧ B.IsAltDot`
- `Biloop.IsInversivePlus (B : Biloop R) : Prop := IsInversiveOp B.add`
- `Biloop.IsInversiveDot (B : Biloop R) : Prop := ∀ x : R, x ≠ B.zero → ∃ y : R, y ≠ B.zero ∧`
  `∀ z : R, B.mul y (B.mul x z) = z ∧ B.mul (B.mul z x) y = z`
- `Biloop.IsInversive (B : Biloop R) : Prop := B.IsInversivePlus ∧ B.IsInversiveDot`
- `Biloop.IsInvertiblePlus (B : Biloop R) : Prop := IsInvertibleOp B.add B.zero`
- `Biloop.IsInvertibleDot (B : Biloop R) : Prop := ∀ x : R, x ≠ B.zero → ∃ y : R, y ≠ B.zero ∧`
  `B.mul x y = B.one ∧ B.mul y x = B.one`
- `Biloop.IsInvertible (B : Biloop R) : Prop := B.IsInvertiblePlus ∧ B.IsInvertibleDot`
- `Biloop.IsLeftDistrib (B : Biloop R) : Prop := ∀ a x y : R,`
  `B.mul a (B.add x y) = B.add (B.mul a x) (B.mul a y)`
- `Biloop.IsRightDistrib (B : Biloop R) : Prop := ∀ x y b : R,`
  `B.mul (B.add x y) b = B.add (B.mul x b) (B.mul y b)`
- `Biloop.IsDistrib (B : Biloop R) : Prop := B.IsLeftDistrib ∧ B.IsRightDistrib`
- `Biloop.IsCorps (B : Biloop R) : Prop := B.IsDistrib ∧ B.IsAssoc`
- `Biloop.IsField (B : Biloop R) : Prop := B.IsComm ∧ B.IsCorps`
- `Biloop.isCommPlus_of_isDistrib_isMoufangPlus (B : Biloop R) (hD : B.IsDistrib)`
  `(hM : B.IsMoufangPlus) : B.IsCommPlus` (Prop 32.1.3)
- `Biloop.comm_exp3_trivialCentre_of_not_isAssocPlus (B : Biloop R) (hD : B.IsDistrib)`
  `(hM : B.IsMoufangPlus) (hNA : ¬ B.IsAssocPlus) :`
  `B.IsCommPlus ∧ loopCentre B.add = {B.zero} ∧ HasExpThreeOp B.add B.zero` (Prop 32.1.5)
- `Biloop.toNARing (B : Biloop R) (hD : B.IsDistrib) (hA : B.IsAssocPlus) : NARing R`
- `Biloop.toNARing_isDivision (B : Biloop R) (hD : B.IsDistrib) (hA : B.IsAssocPlus) :`
  `(B.toNARing hD hA).IsDivision`
- `Biloop.isAltDot_of_isMoufangDot (B : Biloop R) (hM : B.IsMoufangDot) : B.IsAltDot`
- `Biloop.isField_of_finite_isDistrib_isMoufang [Finite R] (B : Biloop R) (hD : B.IsDistrib)`
  `(hM : B.IsMoufang) (hBS : B.IsCommPlus → B.IsMoufangPlus → HasExpThreeOp B.add B.zero →`
  `loopCentre B.add = {B.zero} → False) : B.IsField` (Cor 32.1.6)
- `Biloop.isLinear_iff_of_isRightDistrib_isAssocPlus (B : Biloop R) (hRD : B.IsRightDistrib)`
  `(hA : B.IsAssocPlus) :`
  `B.IsLinear ↔ ∀ a b c : R, a ≠ c → ∃! x : R, B.mul x a = B.add (B.mul x c) b` (Prop 32.1.8)
- `Biloop.isLinear_of_isDistrib_isAssocPlus (B : Biloop R) (hD : B.IsDistrib)`
  `(hA : B.IsAssocPlus) : B.IsLinear` (Prop 32.1.9)
- `Biloop.isLinear_of_finite_isRightDistrib_isAssocPlus [Finite R] (B : Biloop R)`
  `(hRD : B.IsRightDistrib) (hA : B.IsAssocPlus) : B.IsLinear` (Prop 32.1.10)
- `Biloop.IsCartesianGroup (B : Biloop R) : Prop := B.IsLinear ∧ B.IsAssocPlus` (Def 32.1.11)
- `Biloop.IsQuasiField (B : Biloop R) : Prop := B.IsLinear ∧ B.IsRightDistrib ∧ B.IsAssocPlus`
- `Biloop.IsSemiField (B : Biloop R) : Prop := B.IsDistrib ∧ B.IsAssocPlus`
- `Biloop.IsNearField (B : Biloop R) : Prop := B.IsRightDistrib ∧ B.IsAssoc`
- `Biloop.IsSemiField.isQuasiField {B : Biloop R} (h : B.IsSemiField) : B.IsQuasiField`
- `Biloop.IsNearField.isQuasiField_of_finite [Finite R] {B : Biloop R} (h : B.IsNearField) :`
  `B.IsQuasiField`
- `Ternar.IsCommPlus`, `IsCommDot`, `IsComm`, `IsAssocPlus`, `IsAssocDot`, `IsAssoc`, `IsAltDot`,
  `IsLeftDistrib`, `IsRightDistrib`, `IsDistrib`, `IsCorps`, `IsField`, `IsQuasiField`,
  `IsSemiField`, `IsNearField` (Def 32.1.14, `abbrev`s lifting `M.toBiloop.<Prop>`)

### 2. Linear Ternars (`LeanGeom.Liner.BasedPlanes.LinearTernars`, Section 32.2)
- `AffineBase.IsLinear (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=`
  `∀ A B' : Set X, IsLine A → IsLine B' → A ≠ B' → A ≠ line B.o B.w → B' ≠ line B.o B.w →`
  `IsParallel A (line B.o B.w) → IsParallel B' (line B.o B.w) →`
  `∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ b ∈ B', ∀ b' ∈ B', b ≠ b' →`
  `∀ c ∈ line B.o B.w, ∀ c' ∈ line B.o B.w, c ≠ c' →`
  `IsParallel (line a b) (line B.o B.u) → IsParallel (line a' b') (line B.o B.u) →`
  `IsParallel (line b c) (B.diag hAP) → IsParallel (line b' c') (B.diag hAP) →`
  `IsParallel (line a c) (line a' c')` (Def 32.2.1)
- `AffineBase.isLinear_iff_ternar_isLinear (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsLinear hAP ↔ (B.toTernar hAP).IsLinear` (Thm 32.2.2)
- `isThalesian_iff_forall_affineBase_isLinear (hAP : IsAffinePlane X) :`
  `IsThalesian X ↔ ∀ B : AffineBase X, B.IsLinear hAP` (Thm 32.2.3)
- `isThalesian_iff_forall_ternar_isPlusEqPuls (hPf : IsPlayfair X) :`
  `IsThalesian X ↔ ∀ (u o w : X) (h : IsPlayfairTriangle u o w), h.toTernar.IsPlusEqPuls`
  (Thm 32.2.4)

### 3. Translations of Based Affine Planes (`LeanGeom.Liner.BasedPlanes.Translations`, Section 32.3)
- `AffineBase.IsHorizTranslationMap (B : AffineBase X) (T : LinerEquiv X X) : Prop :=`
  `IsTranslation T ∧ T B.o ∈ line B.o B.u` (Def 32.3.1)
- `AffineBase.IsVertTranslationMap (B : AffineBase X) (T : LinerEquiv X X) : Prop :=`
  `IsTranslation T ∧ T B.o ∈ line B.o B.w`
- `AffineBase.IsDiagTranslationMap (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(T : LinerEquiv X X) : Prop := IsTranslation T ∧ T B.o ∈ B.diag hAP`
- `AffineBase.IsHorizTranslation (B : AffineBase X) : Prop :=`
  `∀ x ∈ line B.o B.u, ∃ T : LinerEquiv X X, IsTranslation T ∧ T B.o = x` (Def 32.3.2)
- `AffineBase.IsVertTranslation (B : AffineBase X) : Prop :=`
  `∀ y ∈ line B.o B.w, ∃ T : LinerEquiv X X, IsTranslation T ∧ T B.o = y`
- `AffineBase.IsDiagTranslation (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=`
  `∀ z ∈ B.diag hAP, ∃ T : LinerEquiv X X, IsTranslation T ∧ T B.o = z`
- `AffineBase.isHorizTranslation_iff_funVector (B : AffineBase X) (hAffSp : IsAffineSpace X) :`
  `B.IsHorizTranslation ↔ ∀ x ∈ line B.o B.u, IsFunVector (vec B.o x)` (Ex 32.3.3)
- `AffineBase.isVertTranslation_iff_funVector (B : AffineBase X) (hAffSp : IsAffineSpace X) :`
  `B.IsVertTranslation ↔ ∀ y ∈ line B.o B.w, IsFunVector (vec B.o y)`
- `AffineBase.isDiagTranslation_iff_funVector (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) :`
  `B.IsDiagTranslation hAP ↔ ∀ z ∈ B.diag hAP, IsFunVector (vec B.o z)`
- `AffineBase.isTranslationLiner_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :` (Prop 32.3.4)
  `List.TFAE [`
  `  1: IsTranslationLiner X,`
  `  2: B.IsHorizTranslation ∧ B.IsVertTranslation,`
  `  3: B.IsHorizTranslation ∧ B.IsDiagTranslation hAP,`
  `  4: B.IsVertTranslation ∧ B.IsDiagTranslation hAP ]`
- `Ternar.vertTranslation_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (s : R) :`
  (Prop 32.3.5)
  `List.TFAE [`
  `  1: ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     IsTranslation S ∧ S (M.zero, M.zero) = (M.zero, s),`
  `  2: ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     IsTranslation S ∧ ∀ p : TernarPlane M, S p = (p.1, M.plus p.2 s),`
  `  3: ∀ x a b : R, M.T x a (M.plus b s) = M.plus (M.T x a b) s ]`
- `Ternar.puls_eq_plus_of_vertTranslation (M : Ternar R) {s : R}`
  `(h : ∀ x a b : R, M.T x a (M.plus b s) = M.plus (M.T x a b) s) (x : R) :`
  `M.puls x s = M.plus x s` (Prop 32.3.5(4))
- `Ternar.horizTranslation_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (s : R) :`
  (Prop 32.3.6)
  `List.TFAE [`
  `  1: ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     IsTranslation S ∧ S (M.zero, M.zero) = (s, M.zero),`
  `  2: ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     IsTranslation S ∧ ∀ p : TernarPlane M, S p = (M.plus p.1 s, p.2),`
  `  3: ∀ x a b : R, M.T (M.plus x s) a b = M.T x a (M.T s a b) ]`
- `Ternar.IsVertTranslation (M : Ternar R) : Prop :=`
  `∀ x a b s : R, M.T x a (M.plus b s) = M.plus (M.T x a b) s` (Def 32.3.7)
- `Ternar.IsHorizTranslation (M : Ternar R) : Prop :=`
  `∀ x a b s : R, M.T (M.plus x s) a b = M.T x a (M.T s a b)`
- `Ternar.IsTranslation (M : Ternar R) : Prop := M.IsVertTranslation ∧ M.IsHorizTranslation`
- `Ternar.IsVertTranslation.isLinear_and_isPlusEqPuls {M : Ternar R} (h : M.IsVertTranslation) :`
  `M.IsLinear ∧ M.IsPlusEqPuls` (Prop 32.3.8)
- `Ternar.IsHorizTranslation.isAssocPlus {M : Ternar R} (h : M.IsHorizTranslation) :`
  `M.IsAssocPlus` (Prop 32.3.11)
- `Ternar.isHorizTranslation_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :`
  `M.IsHorizTranslation ↔ M.IsRightDistrib ∧ M.IsAssocPlus` (Prop 32.3.12)
- `AffineBase.isVertTranslation_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :` (Thm 32.3.9)
  `List.TFAE [`
  `  1: B.IsVertTranslation,`
  `  2: (B.toTernar hAP).IsVertTranslation,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocPlus,`
  `  4: (B.toTernar hAP).IsLinear ∧ IsAssocOp (B.toTernar hAP).puls ]`
- `AffineBase.isHorizTranslation_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHorizTranslation ↔ (B.toTernar hAP).IsHorizTranslation` (Thm 32.3.10)
- `AffineBase.isTranslationLiner_ternar_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Thm 32.3.13, Veblen–Wedderburn)
  `List.TFAE [`
  `  1: IsTranslationLiner X,`
  `  2: B.IsHorizTranslation ∧ B.IsVertTranslation,`
  `  3: (B.toTernar hAP).IsTranslation,`
  `  4: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsHorizTranslation,`
  `  5: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧`
  `     (B.toTernar hAP).IsAssocPlus,`
  `  6: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsQuasiField ]`
- `Ternar.isTranslation_iff_of_isTranslation (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (hTr : M.IsTranslation)`
  `(F : LinerEquiv (TernarPlane M) (TernarPlane M)) :`
  `Liner.IsTranslation F ↔ ∃ s t : R, ∀ p : TernarPlane M, F p = (M.plus p.1 s, M.plus p.2 t)`
  (Prop 32.3.14)
- `Ternar.planeAddGroup (M : Ternar R) (hTr : M.IsTranslation) : Group (TernarPlane M)`
- `Ternar.traSubgroupEquivPlane (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `(hTr : M.IsTranslation) :` (Cor 32.3.15)
  `let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1`
  `letI : Group (TernarPlane M) := M.planeAddGroup hTr`
  `traSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hAP.isPlaneLiner.ge ≃*`
  `  TernarPlane M`
- `AffineBase.vec_eq_of_plus_eq (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) {x y z : B.diag hAP} (hz : z = (B.toTernar hAP).plus x y) :`
  `vec B.o x.1 = vec y.1 z.1` (Lem 32.3.17(1))
- `AffineBase.plus_eq_of_vec_eq_funVector (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) {x y z : B.diag hAP} (hvec : vec B.o x.1 = vec y.1 z.1)`
  `(hfun : IsFunVector (vec y.1 z.1)) : z = (B.toTernar hAP).plus x y` (Lem 32.3.17(2))
- `AffineBase.plus_eq_iff_vecAdd (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) {x y z : B.diag hAP} (hx : IsFunVector (vec B.o x.1))`
  `(hy : IsFunVector (vec B.o y.1)) :`
  `z = (B.toTernar hAP).plus x y ↔ vec B.o z.1 = vecAdd (vec B.o y.1) (vec B.o x.1)`
  (Lem 32.3.17(3))
- `AffineBase.isAssocPlus_of_isDiagTranslation (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) (hD : B.IsDiagTranslation hAP) : (B.toTernar hAP).IsAssocPlus`
  (Thm 32.3.18)
- `AffineBase.isCommPlus_of_isTranslationLiner (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) (hTr : IsTranslationLiner X) : (B.toTernar hAP).IsCommPlus`
  (Thm 32.3.18)
- `Biloop.IsOneComm (B : Biloop R) : Prop := ∀ x : R, B.add B.one x = B.add x B.one` (Def 32.3.19)
- `Biloop.add_eq_of_mul_eq_oneSub_eq (B₁ B₂ : Biloop R)`
  `(hRD₁ : B₁.IsRightDistrib) (hRD₂ : B₂.IsRightDistrib)`
  `(h1C₁ : B₁.IsOneComm) (h1C₂ : B₂.IsOneComm)`
  `(hRI₁ : IsRightInversiveOp B₁.add) (hRI₂ : IsRightInversiveOp B₂.add)`
  `(hzero : B₁.zero = B₂.zero) (hone : B₁.one = B₂.one) (hmul : B₁.mul = B₂.mul)`
  `(honeSub : ∀ x y : R, B₁.add y x = B₁.one ↔ B₂.add y x = B₂.one) : B₁.add = B₂.add`
  (Thm 32.3.20)
- `Biloop.add_eq_of_mul_eq_oneSub_eq_of_isAssocPlus (B₁ B₂ : Biloop R)`
  `(hRD₁ : B₁.IsRightDistrib) (hRD₂ : B₂.IsRightDistrib)`
  `(hA₁ : B₁.IsAssocPlus) (hA₂ : B₂.IsAssocPlus)`
  `(h1C₁ : B₁.IsOneComm) (h1C₂ : B₂.IsOneComm)`
  `(hzero : B₁.zero = B₂.zero) (hone : B₁.one = B₂.one) (hmul : B₁.mul = B₂.mul)`
  `(honeSub : ∀ x y : R, B₁.add y x = B₁.one ↔ B₂.add y x = B₂.one) : B₁.add = B₂.add`
  (Cor 32.3.21)

### 4. Shears of Based Affine Planes (`LeanGeom.Liner.BasedPlanes.Shears`, Section 32.4)
- `AffineBase.IsHorizShearMap (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(A : LinerEquiv X X) : Prop := line B.o B.u ⊆ fixSet A ∧ A B.w ∈ line B.w (B.diunit hAP)`
  (Def 32.4.1)
- `AffineBase.IsVertShearMap (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(A : LinerEquiv X X) : Prop := line B.o B.w ⊆ fixSet A ∧ A B.u ∈ line B.u (B.diunit hAP)`
- `AffineBase.IsHorizShear (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=`
  `∀ x ∈ line B.w (B.diunit hAP), ∃ A : LinerEquiv X X, B.IsHorizShearMap hAP A ∧ A B.w = x`
  (Def 32.4.2)
- `AffineBase.IsVertShear (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=`
  `∀ y ∈ line B.u (B.diunit hAP), ∃ A : LinerEquiv X X, B.IsVertShearMap hAP A ∧ A B.u = y`
- `Ternar.vertShear_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (c : R) :`
  (Prop 32.4.3)
  `List.TFAE [`
  `  1: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     TernarPlane.vertLine M M.zero ⊆ fixSet A ∧ A (M.one, M.zero) = (M.one, c),`
  `  2: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     ∀ p : TernarPlane M, A p = (p.1, M.T p.1 c p.2),`
  `  3: ∀ x a b : R, M.T x c (M.T x a b) = M.T x (M.T M.one c a) b ]`
- `Ternar.IsVertShear (M : Ternar R) : Prop :=`
  `∀ x a b c : R, M.T x c (M.T x a b) = M.T x (M.T M.one c a) b` (Def 32.4.4)
- `Ternar.isVertShear_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :`
  `M.IsVertShear ↔ M.IsLeftDistrib ∧ M.IsAssocPlus` (Prop 32.4.6)
- `AffineBase.isVertShear_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsVertShear hAP ↔ (B.toTernar hAP).IsVertShear` (Thm 32.4.5)
- `AffineBase.isVertTranslation_and_isVertShear_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Thm 32.4.7)
  `List.TFAE [`
  `  1: B.IsVertTranslation ∧ B.IsVertShear hAP,`
  `  2: (B.toTernar hAP).IsVertTranslation ∧ (B.toTernar hAP).IsVertShear,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧`
  `     (B.toTernar hAP).IsAssocPlus,`
  `  4: ∀ L : Set X, IsLine L → IsParallel L (line B.o B.w) →`
  `     ∀ x y : X, x ∉ L → y ∉ L → line x y ∩ L = ∅ →`
  `     ∃ A : LinerEquiv X X, IsHypershear A ∧ A x = y ∧ L ⊆ fixSet A,`
  `  5: B.IsVertShear hAP ∧ ∀ y ∈ line B.o B.w, y ≠ B.o →`
  `     ∃ A : LinerEquiv X X, A B.o = y ∧ line B.u (B.diunit hAP) ⊆ fixSet A ]`
- `AffineBase.isTranslation_and_isVertShear_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Thm 32.4.8)
  `List.TFAE [`
  `  1: (B.toTernar hAP).IsTranslation ∧ (B.toTernar hAP).IsVertShear,`
  `  2: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsHorizTranslation ∧`
  `     (B.toTernar hAP).IsVertShear,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssocPlus,`
  `  4: IsTranslationLiner X ∧ B.IsVertShear hAP,`
  `  5: B.IsHorizTranslation ∧ B.IsVertShear hAP ]`
- `Ternar.rDiv (M : Ternar R) (y : R) {a : R} (ha : a ≠ M.zero) : R`
- `Ternar.rDiv_mul (M : Ternar R) (y : R) {a : R} (ha : a ≠ M.zero) : M.dot (M.rDiv y ha) a = y`
- `Ternar.rDiv_unique (M : Ternar R) {y q a : R} (ha : a ≠ M.zero) (h : M.dot q a = y) :`
  `q = M.rDiv y ha`
- `Ternar.rDiv_zero (M : Ternar R) {a : R} (ha : a ≠ M.zero) : M.rDiv M.zero ha = M.zero`
- `Ternar.horizShear_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `(hTr : M.IsTranslation) {c : R} (hc : c ≠ M.zero) :` (Prop 32.4.9)
  `List.TFAE [`
  `  1: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     TernarPlane.nonVertLine M M.zero M.zero ⊆ fixSet A ∧`
  `     A (M.zero, M.one) = (M.rDiv M.one hc, M.one),`
  `  2: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     ∀ p : TernarPlane M, A p = (M.plus p.1 (M.rDiv p.2 hc), p.2),`
  `  3: ∀ (a : R) (ha : a ≠ M.zero),`
  `     (∀ y : R, M.plus (M.rDiv y ha) (M.rDiv y hc) = M.zero) ∨`
  `     ∃ (b : R) (hb : b ≠ M.zero), ∀ y : R, M.plus (M.rDiv y ha) (M.rDiv y hc) = M.rDiv y hb ]`
- `AffineBase.exists_hypershear_through_o (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hVS : B.IsVertShear hAP) (hHS : B.IsHorizShear hAP) {L : Set X} (hL : IsLine L)`
  `(hoL : B.o ∈ L) {x y : X} (hdisj : line x y ∩ L = ∅) :`
  `∃ S : LinerEquiv X X, IsHypershear S ∧ S x = y ∧ L ⊆ fixSet S` (Lem 32.4.11)
- `AffineBase.isShearLiner_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :` (Thm 32.4.10)
  `List.TFAE [`
  `  1: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧`
  `     (B.toTernar hAP).IsAssocPlus ∧ (B.toTernar hAP).IsAltDot,`
  `  2: B.IsVertShear hAP ∧ B.IsHorizShear hAP ∧ IsTranslationLiner X,`
  `  3: B.IsVertShear hAP ∧ B.IsHorizShear hAP ∧ ∃ A : LinerEquiv X X, A B.o ≠ B.o,`
  `  4: IsShearLiner X ]`

### 5. Hyperscales of Based Affine Planes (`LeanGeom.Liner.BasedPlanes.Scales`, Section 32.5)
- `AffineBase.IsHorizScaleMap (B : AffineBase X) (A : LinerEquiv X X) : Prop :=`
  `A B.u ∈ line B.o B.u ∧ line B.o B.w ⊆ fixSet A` (Def 32.5.1)
- `AffineBase.IsVertScaleMap (B : AffineBase X) (A : LinerEquiv X X) : Prop :=`
  `A B.w ∈ line B.o B.w ∧ line B.o B.u ⊆ fixSet A`
- `AffineBase.IsDiagScaleMap (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(A : LinerEquiv X X) : Prop := A B.o ∈ B.diag hAP ∧ line B.u (B.diunit hAP) ⊆ fixSet A`
- `AffineBase.IsHorizScale (B : AffineBase X) : Prop :=`
  `∀ x ∈ line B.o B.u, x ≠ B.o → ∃ A : LinerEquiv X X, B.IsHorizScaleMap A ∧ A B.u = x`
  (Def 32.5.2)
- `AffineBase.IsVertScale (B : AffineBase X) : Prop :=`
  `∀ y ∈ line B.o B.w, y ≠ B.o → ∃ A : LinerEquiv X X, B.IsVertScaleMap A ∧ A B.w = y`
- `AffineBase.IsDiagScale (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=`
  `∀ z ∈ B.diag hAP, z ≠ B.diunit hAP → ∃ A : LinerEquiv X X, B.IsDiagScaleMap hAP A ∧ A B.o = z`
- `Ternar.vertScale_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `{c : R} (hc : c ≠ M.zero) :` (Prop 32.5.3)
  `List.TFAE [`
  `  1: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     TernarPlane.nonVertLine M M.zero M.zero ⊆ fixSet A ∧ A (M.zero, M.one) = (M.zero, c),`
  `  2: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     ∀ p : TernarPlane M, A p = (p.1, M.dot p.2 c),`
  `  3: ∀ x a b : R, M.dot (M.T x a b) c = M.T x (M.dot a c) (M.dot b c) ]`
- `Ternar.horizScale_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `{c : R} (hc : c ≠ M.zero) :` (Prop 32.5.4)
  `List.TFAE [`
  `  1: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     TernarPlane.vertLine M M.zero ⊆ fixSet A ∧ A (M.rDiv M.one hc, M.zero) = (M.one, M.zero),`
  `  2: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     ∀ p : TernarPlane M, A p = (M.dot p.1 c, p.2),`
  `  3: ∀ x a b : R, M.T x (M.dot c a) b = M.T (M.dot x c) a b ]`
- `Ternar.IsVertScale (M : Ternar R) : Prop :=`
  `∀ x a b c : R, M.dot (M.T x a b) c = M.T x (M.dot a c) (M.dot b c)` (Def 32.5.5)
- `Ternar.IsHorizScale (M : Ternar R) : Prop :=`
  `∀ x a b c : R, M.T x (M.dot c a) b = M.T (M.dot x c) a b`
- `Ternar.IsVertScale.isAssocDot {M : Ternar R} (h : M.IsVertScale) : M.IsAssocDot` (Prop 32.5.7)
- `Ternar.isVertScale_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :`
  `M.IsVertScale ↔ M.IsRightDistrib ∧ M.IsAssocDot` (Prop 32.5.8)
- `AffineBase.isVertScale_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsVertScale ↔ (B.toTernar hAP).IsVertScale` (Thm 32.5.6)
- `AffineBase.isHorizScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :` (Thm 32.5.9)
  `List.TFAE [`
  `  1: B.IsHorizScale,`
  `  2: (B.toTernar hAP).IsHorizScale,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocDot ]`
- `AffineBase.isHorizScale_and_isVertScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Cor 32.5.10)
  `List.TFAE [`
  `  1: B.IsHorizScale ∧ B.IsVertScale,`
  `  2: (B.toTernar hAP).IsHorizScale ∧ (B.toTernar hAP).IsVertScale,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧`
  `     (B.toTernar hAP).IsAssocDot ]`
- `AffineBase.isVertTranslation_and_isVertScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Cor 32.5.11)
  `List.TFAE [`
  `  1: B.IsVertTranslation ∧ B.IsVertScale,`
  `  2: (B.toTernar hAP).IsVertTranslation ∧ (B.toTernar hAP).IsVertScale,`
  `  3: (B.toTernar hAP).IsTranslation ∧ (B.toTernar hAP).IsHorizScale ∧`
  `     (B.toTernar hAP).IsVertScale,`
  `  4: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssoc ]`
- `AffineBase.isVertShear_and_isHorizScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Cor 32.5.12)
  `List.TFAE [`
  `  1: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssoc,`
  `  2: (B.toTernar hAP).IsVertShear ∧ (B.toTernar hAP).IsHorizScale,`
  `  3: B.IsVertShear hAP ∧ B.IsHorizScale ]`
- `AffineBase.isCorps_scales_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :` (Cor 32.5.13)
  `List.TFAE [`
  `  1: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssoc,`
  `  2: B.IsHorizScale ∧ B.IsVertShear hAP ∧ B.IsVertScale,`
  `  3: B.IsHorizScale ∧ B.IsVertShear hAP ∧ B.IsHorizTranslation ]`
- `Ternar.lSub (M : Ternar R) (x y : R) : R`, `plus_lSub`, `lSub_unique`, `lSub_plus`,
  `lSub_zero_left`, `lSub_self`
- `Ternar.dit (M : Ternar R) (x y : R) : R := M.plus x (M.lSub (M.dot y x) y)`,
  `dit_zero_right`, `dit_zero_left`, `dit_one_right`, `dit_one_left`
- `Ternar.diagScale_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `(hLin : M.IsLinear) {c : R} (hc : c ≠ M.one) :` (Prop 32.5.14)
  `List.TFAE [`
  `  1: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     TernarPlane.vertLine M M.one ⊆ fixSet A ∧ A (M.zero, M.zero) = (c, c),`
  `  2: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M), ∀ p : TernarPlane M,`
  `     A p = (M.plus c (M.lSub (M.dot p.1 c) p.1), M.plus c (M.lSub (M.dot p.1 c) p.2)),`
  `  3: ∀ a b x : R, M.plus c (M.lSub (M.dot x c)`
  `       (M.plus (M.dot x (M.plus a (M.lSub (M.dot c a) c))) b)) =`
  `     M.plus (M.dot (M.plus c (M.lSub (M.dot x c) x)) a) (M.lSub (M.dot c a) (M.plus c b)) ]`
- `Ternar.IsDiagScale (M : Ternar R) : Prop := ∀ a b c x : R,`
  `M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x (M.plus a (M.lSub (M.dot c a) c))) b)) =`
  `M.plus (M.dot (M.plus c (M.lSub (M.dot x c) x)) a) (M.lSub (M.dot c a) (M.plus c b))`
  (Def 32.5.15)
- `Ternar.IsAssocDit (M : Ternar R) : Prop :=`
  `∀ x y z : R, M.dit (M.dit x y) z = M.dit x (M.dit y z)`
  (Def 32.5.17)
- `Ternar.IsDiagScale.isAssocDit {M : Ternar R} (hLin : M.IsLinear) (hDS : M.IsDiagScale) :`
  `M.IsAssocDit` (Thm 32.5.18)
- `Ternar.isDiagScale_of_isAssocPlus_isAssocDit {M : Ternar R} (hAP : M.IsAssocPlus)`
  `(hAD : M.IsAssocDit) : M.IsDiagScale` (Thm 32.5.18)
- `AffineBase.isHorizScale_and_isDiagScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Thm 32.5.16)
  `List.TFAE [`
  `  1: B.IsHorizScale ∧ B.IsDiagScale hAP,`
  `  2: (B.toTernar hAP).IsHorizScale ∧ (B.toTernar hAP).IsDiagScale,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocDot ∧ (B.toTernar hAP).IsDiagScale ]`

### 6. Central Homotheties (`LeanGeom.Liner.BasedPlanes.Homotheties`, Section 32.6)
- `AffineBase.IsCentralHomothety (B : AffineBase X) (A : LinerEquiv X X) : Prop :=`
  `IsDilation A ∧ A B.o = B.o` (Def 32.6.1)
- `AffineBase.IsHomocentral (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=`
  `∀ x ∈ B.diag hAP, x ≠ B.o → ∃ A : LinerEquiv X X, B.IsCentralHomothety A ∧ A (B.diunit hAP) = x`
  (Def 32.6.3)
- `IsCentralPoint (c : X) : Prop := ∀ x : X, x ≠ c → ∀ y ∈ line c x, y ≠ c →`
  `∃ H : LinerEquiv X X, IsDilation H ∧ H c = c ∧ H x = y` (Def 32.6.8)
- `isDilationLiner_iff_forall_isCentralPoint : IsDilationLiner X ↔ ∀ c : X, IsCentralPoint c`
- `AffineBase.isHomocentral_iff_isCentralPoint_o (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHomocentral hAP ↔ IsCentralPoint B.o`
- `Ternar.centralHomothety_tfae (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `{c : R} (hc : c ≠ M.zero) :` (Prop 32.6.2)
  `List.TFAE [`
  `  1: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     IsDilation A ∧ A (M.zero, M.zero) = (M.zero, M.zero) ∧ A (M.one, M.one) = (c, c),`
  `  2: ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),`
  `     IsDilation A ∧ A (M.zero, M.zero) = (M.zero, M.zero) ∧`
  `     ∀ p : TernarPlane M, A p = (M.dot c p.1, M.dot c p.2),`
  `  3: ∀ x a b : R, M.dot c (M.T x a b) = M.T (M.dot c x) a (M.dot c b) ]`
- `Ternar.IsHomocentral (M : Ternar R) : Prop :=`
  `∀ x a b c : R, M.dot c (M.T x a b) = M.T (M.dot c x) a (M.dot c b)` (Def 32.6.4)
- `Ternar.IsHomocentral.isLeftDistrib_and_isAssocDot {M : Ternar R} (h : M.IsHomocentral) :`
  `M.IsLeftDistrib ∧ M.IsAssocDot` (Prop 32.6.6)
- `Ternar.isHomocentral_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :`
  `M.IsHomocentral ↔ M.IsLeftDistrib ∧ M.IsAssocDot` (Prop 32.6.6)
- `AffineBase.isHomocentral_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `B.IsHomocentral hAP ↔ (B.toTernar hAP).IsHomocentral` (Thm 32.6.5)
- `AffineBase.isHorizScale_and_isHomocentral_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Thm 32.6.7)
  `List.TFAE [`
  `  1: B.IsHorizScale ∧ B.IsHomocentral hAP,`
  `  2: (B.toTernar hAP).IsHorizScale ∧ (B.toTernar hAP).IsHomocentral,`
  `  3: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssocDot ]`
- `AffineBase.isVertTranslation_and_isHomocentral_tfae (B : AffineBase X)`
  `(hAP : IsAffinePlane X) :` (Thm 32.6.9)
  `List.TFAE [`
  `  1: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssoc,`
  `  2: B.IsVertTranslation ∧ B.IsHomocentral hAP,`
  `  3: B.IsVertShear hAP ∧ B.IsHorizScale,`
  `  4: ∀ c ∈ line B.o B.w, IsCentralPoint c,`
  `  5: IsCentralPoint B.o ∧ IsCentralPoint B.w ]`
- `AffineBase.isDesarguesian_ternar_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :`
  (Thm 32.6.10)
  `List.TFAE [`
  `  1: IsDesarguesian X,`
  `  2: IsDilationLiner X,`
  `  3: ∀ c : X, IsCentralPoint c,`
  `  4: IsCentralPoint B.o ∧ IsCentralPoint B.u ∧ IsCentralPoint B.w,`
  `  5: IsTranslationLiner X ∧ B.IsHomocentral hAP,`
  `  6: (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssoc ]`

### 7. Ternars of Thalesian Affine Planes (`LeanGeom.Liner.BasedPlanes.Kernel`, Section 32.7)
- `Ternar.kernel (M : Ternar R) : Set R :=`
  `{s : R | ∀ x a b : R, M.dot s (M.T x a b) = M.T (M.dot s x) a (M.dot s b)}`
- `Ternar.kernelUnits (M : Ternar R) : Set R := M.kernel \ {M.zero}`
- `Ternar.Kernel (M : Ternar R) : Type u := {s : R // s ∈ M.kernel}`
- `Ternar.KernelUnits (M : Ternar R) : Type u := {s : R // s ∈ M.kernelUnits}`
- `Ternar.kernel_mul_assoc (M : Ternar R) {s : R} (hs : s ∈ M.kernel) (x a : R) :`
  `M.dot s (M.dot x a) = M.dot (M.dot s x) a` (Prop 32.7.1(1))
- `Ternar.kernel_left_distrib (M : Ternar R) {s : R} (hs : s ∈ M.kernel) (x b : R) :`
  `M.dot s (M.plus x b) = M.plus (M.dot s x) (M.dot s b)` (Prop 32.7.1(2))
- `Ternar.kernel_mul_mem (M : Ternar R) {s t : R} (hs : s ∈ M.kernel) (ht : t ∈ M.kernel) :`
  `M.dot s t ∈ M.kernel` (Prop 32.7.1(3))
- `Ternar.zero_mem_kernel (M : Ternar R) : M.zero ∈ M.kernel` (Prop 32.7.1(4))
- `Ternar.one_mem_kernel (M : Ternar R) : M.one ∈ M.kernel` (Prop 32.7.1(4))
- `Ternar.mem_kernel_iff_of_isLinear (M : Ternar R) (hLin : M.IsLinear) (s : R) :`
  `s ∈ M.kernel ↔ (∀ x y : R, M.dot s (M.dot x y) = M.dot (M.dot s x) y) ∧`
  `(∀ x y : R, M.dot s (M.plus x y) = M.plus (M.dot s x) (M.dot s y))` (Cor 32.7.2)
- `Ternar.mem_kernel_iff_homothety (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `{s : R} (hs : s ≠ M.zero) :`
  `s ∈ M.kernel ↔ ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M), IsDilation A ∧`
  `A (M.zero, M.zero) = (M.zero, M.zero) ∧ ∀ p : TernarPlane M, A p = (M.dot s p.1, M.dot s p.2)`
  (Prop 32.7.3)
- `Ternar.kernelHomothety (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `(s : M.KernelUnits) :`
  `let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1`
  `dilPointSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular (M.zero, M.zero)`
- `Ternar.kernelHomothety_apply (M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)`
  `(s : M.KernelUnits) (p : TernarPlane M) :`
  `(M.kernelHomothety h3 s).1 p = (M.dot s.1 p.1, M.dot s.1 p.2)`
- `Ternar.kernelUnitsEquivDilFun`, `Ternar.kernelUnitsGroup`, `Ternar.kernelUnitsEquivDil`
  `(M : Ternar R) (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :`
  `M.KernelUnits ≃* dilPointSubgroup ... (M.zero, M.zero)` (Thm 32.7.4)
- `Ternar.kernel_add_mem_of_isTranslation (M : Ternar R)`
  `(h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (hTr : M.IsTranslation)`
  `{s t : R} (hs : s ∈ M.kernel) (ht : t ∈ M.kernel) : M.plus s t ∈ M.kernel` (Lem 32.7.5)
- `AffineBase.isScalar_portion_of_mem_kernel (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) {s : B.diag hAP}`
  `(hs : s ∈ (B.toTernar hAP).kernel) : IsScalar (portion B.o s.1 (B.diunit hAP))`
- `AffineBase.kernelEquivScalarFun`, `kernelEquivScalarFun_mul`, `kernelEquivScalarFun_add`,
  `kernelDivisionRing`, `kernelRingEquivScalar` `(B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) : (B.toTernar hAP).Kernel ≃+* Scalar X`
  (Thm 32.7.6)
- `AffineBase.kernel_eq_univ_of_isDesarguesian (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hDes : IsDesarguesian X) : (B.toTernar hAP).kernel = Set.univ` (Cor 32.7.7)
- `AffineBase.vec_eq_scalarVecMul_add (B : AffineBase X) (hAP : IsAffinePlane X)`
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X) (p : X)`
  `(hx : B.coordX hAP p ∈ (B.toTernar hAP).kernel)`
  `(hy : B.coordY hAP p ∈ (B.toTernar hAP).kernel) :`
  `vec B.o p = vecAdd (scalarVecMul (portion B.o (B.coordX hAP p).1 (B.diunit hAP))`
  `(vec B.o B.u)) (scalarVecMul (portion B.o (B.coordY hAP p).1 (B.diunit hAP)) (vec B.o B.w))`
  (Cor 32.7.8)
- `AffineBase.isPappian_iff_ternar_isField (B : AffineBase X) (hAP : IsAffinePlane X) :`
  `IsPappian X ↔ (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsField` (Thm 32.7.9)
- `IsPlayfairTriangle.ternarEquivScalarCorps (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{u o w : X} (h : IsPlayfairTriangle u o w) :`
  `TernarEquiv h.toTernar (Ternar.ofDivisionRing (K := Scalar X))` (Thm 32.7.10)

### 8. Algebra versus Geometry Summary (`LeanGeom.Liner.BasedPlanes.Summary`, Section 32.8)
- `AffineBase.ternar_isLinear_isAssocPlus_iff` (Cor 32.8.1(1))
- `AffineBase.ternar_isLinear_isRightDistrib_isAssocPlus_iff` (Cor 32.8.1(2))
- `AffineBase.ternar_isLinear_isLeftDistrib_isAssocPlus_iff` (Cor 32.8.1(3))
- `AffineBase.ternar_isLinear_isDistrib_isAssocPlus_iff` (Cor 32.8.1(4))
- `AffineBase.ternar_isLinear_isAssocDot_iff` (Cor 32.8.1(5))
- `AffineBase.ternar_isLinear_isRightDistrib_isAssocDot_iff` (Cor 32.8.1(6))
- `AffineBase.ternar_isLinear_isAssocDot_isDiagScale_iff` (Cor 32.8.1(7))
- `AffineBase.ternar_isLinear_isLeftDistrib_isAssocDot_iff` (Cor 32.8.1(8))
- `AffineBase.ternar_isLinear_isDistrib_isAssocDot_iff` (Cor 32.8.1(9))
- `AffineBase.ternar_isLinear_isAssoc_iff` (Cor 32.8.1(10))
- `AffineBase.ternar_isLinear_isLeftDistrib_isAssoc_tfae` (Cor 32.8.1(11))
- `AffineBase.ternar_isLinear_isRightDistrib_isAssoc_tfae` (Cor 32.8.1(12))
- `AffineBase.ternar_isCorps_summary_tfae` (Cor 32.8.1(13))
- `AffineBase.ternar_isShear_summary_tfae` (Cor 32.8.1(14))
- `AffineBase.ternar_isField_summary_iff` (Cor 32.8.1(15))
-/
