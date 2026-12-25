import LeanGeom.Liner.Vectors.TranslationEquiv
import LeanGeom.Liner.Vectors.ThalesianPairs
import LeanGeom.Liner.Vectors.Vectors
import LeanGeom.Liner.Vectors.FunVectorsTranslations
import LeanGeom.Liner.Vectors.VectorAddition
import LeanGeom.Liner.Vectors.VectorSubparallel
import LeanGeom.Liner.Vectors.Vections

/-!
# Vectors in Affine Spaces (Chapter 14, §14.1–14.7)

Barrel module re-exporting `LeanGeom.Liner.Vectors.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.

## `TranslationEquiv` (§14.1)
- `TraEquiv (a b x y : X) : Prop :=`
  `∃ T : Set (X × X), IsLineTranslation T ∧ (a, x) ∈ T ∧ (b, y) ∈ T` (Def 14.1.1)
- `exists_line_containing_two (hAffSp : IsAffineSpace X) (a b : X) :`
  `∃ L : Set X, IsLine L ∧ a ∈ L ∧ b ∈ L`
- `IsLineShift.isLineTranslation (hAffSp : IsAffineSpace X) {S : Set (X × X)}`
  `(hS : IsLineShift S) : IsLineTranslation S`
- `idRel_isLineTranslation (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :`
  `IsLineTranslation (idRel L)`
- `IsLineTranslation.relInv (hAffSp : IsAffineSpace X) {T : Set (X × X)}`
  `(hT : IsLineTranslation T) : IsLineTranslation (relInv T)`
- `TraEquiv.refl (hAffSp : IsAffineSpace X) (a b : X) : TraEquiv a b a b` (Prop 14.1.2 (1))
- `TraEquiv.symm (hAffSp : IsAffineSpace X) {a b u v : X} (h : TraEquiv a b u v) :`
  `TraEquiv u v a b` (Prop 14.1.2 (2))
- `TraEquiv.trans (hAffSp : IsAffineSpace X) {a b u v x y : X} (h₁ : TraEquiv a b u v)`
  `(h₂ : TraEquiv u v x y) : TraEquiv a b x y` (Prop 14.1.2 (3))
- `TraEquiv.swap {a b u v : X} (h : TraEquiv a b u v) : TraEquiv b a v u` (Prop 14.1.2 (4))
- `TraEquiv.diag (hAffSp : IsAffineSpace X) (a x : X) : TraEquiv a a x x` (Prop 14.1.2 (5))
- `TraEquiv.eq_of_eq {a b u v : X} (h : TraEquiv a b u v) (hab : a = b) : u = v`
  (Prop 14.1.2 (6))
- `TraChain (n : ℕ) (a b u v : X) : Prop :=`
  `∃ x y : ℕ → X, x 0 = a ∧ y 0 = b ∧ x n = u ∧ y n = v ∧ ∀ i : ℕ, 0 < i → i ≤ n →`
  `IsParallel (line (x (i - 1)) (x i)) (line (y (i - 1)) (y i)) ∧`
  `line (x (i - 1)) (y (i - 1)) ∩ line (x i) (y i) = ∅`
- `claim_14_1_5 {x₀ y₀ x₁ y₁ : X} (hpar : IsParallel (line x₀ x₁) (line y₀ y₁))`
  `(hdisj : line x₀ y₀ ∩ line x₁ y₁ = ∅) : x₀ = y₀ ↔ x₁ = y₁` (Claim 14.1.5)
- `traEquiv_iff_traChain (hAffSp : IsAffineSpace X) (a b u v : X) :`
  `TraEquiv a b u v ↔ ∃ n : ℕ, TraChain n a b u v` (Thm 14.1.4)
- `traEquiv_iff_traChain_le_two (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) (a b u v : X) :`
  `TraEquiv a b u v ↔ ∃ n ≤ 2, TraChain n a b u v` (Thm 14.1.4, Thalesian)
- `LinerEquiv.isLineTranslation_relConj {Y : Type u} [Liner Y] (e : LinerEquiv X Y)`
  `{T : Set (X × X)} (hT : IsLineTranslation T) : IsLineTranslation (relConj e T)`
- `LinerEquiv.traEquiv_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (a b u v : X) :`
  `TraEquiv (e a) (e b) (e u) (e v) ↔ TraEquiv a b u v` (Ex 14.1.6)

## `ThalesianPairs` (§14.2)
- `IsLineTranslation.isParallel_dom_rng (hAffSp : IsAffineSpace X) {T : Set (X × X)}`
  `(hT : IsLineTranslation T) : IsParallel (Prod.fst '' T) (Prod.snd '' T)`
- `exists_traEquiv (hAffSp : IsAffineSpace X) (x y a : X) : ∃ b : X, TraEquiv a b x y` (Cor 14.2.1)
- `existsUnique_traEquiv_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `(x y a : X) : ∃! b : X, TraEquiv a b x y` (Cor 14.2.1)
- `IsThalesianPair (x y : X) : Prop := ∀ a : X, ∃! b : X, TraEquiv a b x y` (Def 14.2.2)
- `isThalesianPair_self (hAffSp : IsAffineSpace X) (x : X) : IsThalesianPair x x` (Ex 14.2.3)
- `isThalesian_iff_forall_isThalesianPair (hAffSp : IsAffineSpace X) :`
  `IsThalesian X ↔ ∀ x y : X, IsThalesianPair x y` (Cor 14.2.4)
- `IsThalesianPair.of_traEquiv (hAffSp : IsAffineSpace X) {a b x y : X}`
  `(heq : TraEquiv a b x y) (h : IsThalesianPair a b) : IsThalesianPair x y` (Ex 14.2.5)
- `IsThalesianPair.of_unique_at_left (hAffSp : IsAffineSpace X) {x y : X}`
  `(huniq : ∀ y' : X, TraEquiv x y' x y → y' = y) : IsThalesianPair x y`
- `IsThalesianPair.swap (hAffSp : IsAffineSpace X) {x y : X} (h : IsThalesianPair x y) :`
  `IsThalesianPair y x` (Prop 14.2.6)
- `isThalesianPair_iff_parallel_chain (hAffSp : IsAffineSpace X) (a a' : X) :`
  `IsThalesianPair a a' ↔ ∀ b b' c c' : X,`
  `IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →`
  `line a a' ∩ line b b' = ∅ → line b b' ∩ line c c' = ∅ →`
  `IsParallel (line a c) (line a' c')` (Thm 14.2.7)

## `Vectors` (§14.3)
- `vec (x y : X) : Set (X × X) := {p : X × X | TraEquiv p.1 p.2 x y}` (Def 14.3.1)
- `IsVector (v : Set (X × X)) : Prop := ∃ x y : X, v = vec x y` (Def 14.3.1)
- `vectorSet (X : Type u) [Liner X] : Set (Set (X × X)) := {v | IsVector v}` (Def 14.3.1)
- `IsFunVector (v : Set (X × X)) : Prop := IsVector v ∧ ∀ x : X, ∃! y : X, (x, y) ∈ v`
  (Def 14.3.2)
- `funVectorSet (X : Type u) [Liner X] : Set (Set (X × X)) := {v | IsFunVector v}` (Def 14.3.2)
- `mem_vec_self (hAffSp : IsAffineSpace X) (x y : X) : (x, y) ∈ vec x y`
- `vec_eq_vec_iff (hAffSp : IsAffineSpace X) (a b x y : X) : vec a b = vec x y ↔ TraEquiv a b x y`
- `isFunVector_vec_iff (x y : X) : IsFunVector (vec x y) ↔ IsThalesianPair x y`
- `IsAffineSpace.nonempty (hAffSp : IsAffineSpace X) : Nonempty X`
- `isFunVector_tfae (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsVector v) :`
  `List.TFAE` (Prop 14.3.3):
  1. `IsFunVector v`
  2. `∀ p ∈ v, IsThalesianPair p.1 p.2`
  3. `∃ p ∈ v, IsThalesianPair p.1 p.2`
- `isThalesian_vectors_tfae (hAffSp : IsAffineSpace X) : List.TFAE` (Cor 14.3.4):
  1. `IsThalesian X`
  2. `∀ v : Set (X × X), IsVector v → IsFunVector v`
  3. `funVectorSet X = vectorSet X`
  4. `∀ (x : X) (v : Set (X × X)), IsVector v → ∃! y : X, v = vec x y`
- `zeroVec (X : Type u) [Liner X] : Set (X × X) := {p : X × X | p.1 = p.2}`
- `zeroVec_eq_vec (hAffSp : IsAffineSpace X) (x : X) : zeroVec X = vec x x`
- `zeroVec_isFunVector (hAffSp : IsAffineSpace X) : IsFunVector (zeroVec X)`
- `relInv_vec (x y : X) : relInv (vec x y) = vec y x`
- `IsVector.relInv {v : Set (X × X)} (hv : IsVector v) : IsVector (relInv v)`
- `IsFunVector.relInv (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsFunVector v) :`
  `IsFunVector (relInv v)`
- `relInv_zeroVec : relInv (zeroVec X) = zeroVec X`
- `relInv_relInv (v : Set (X × X)) : relInv (relInv v) = v`
- `vec_eq_imp_isParallel (hAffSp : IsAffineSpace X) {x y u v : X} (heq : vec x y = vec u v) :`
  `IsParallel (line x y) (line u v)` (Prop 14.3.6 (1))
- `funVector_vec_eq_imp_isParallel_ends (hAffSp : IsAffineSpace X) {x y u v : X}`
  `(heq : vec x y = vec u v) (hfun : IsFunVector (vec x y)) : IsParallel (line x u) (line y v)`
  (Prop 14.3.6 (2))
- `vec_eq_of_isParallel_of_disjoint (hAffSp : IsAffineSpace X) {p q u v : X}`
  `(hpar : IsParallel (line p u) (line q v)) (hdisj : line p q ∩ line u v = ∅) :`
  `vec p q = vec u v` (Prop 14.3.7)
- `funVector_eval_injective (hAffSp : IsAffineSpace X) (o : X) {v w : Set (X × X)}`
  `(hv : IsFunVector v) (hw : IsFunVector w) {x : X} (hvx : (o, x) ∈ v) (hwx : (o, x) ∈ w) :`
  `v = w` (Rem 14.3.8 (1))
- `radiusVec_surjective (hAffSp : IsAffineSpace X) (o : X) :`
  `∀ v ∈ vectorSet X, ∃ x : X, vec o x = v` (Rem 14.3.8 (2))

## `FunVectorsTranslations` (§14.4)
- `funVecApply {v : Set (X × X)} (hv : IsFunVector v) (x : X) : X := Classical.choose (hv.2 x)`
- `funVecApply_mem {v : Set (X × X)} (hv : IsFunVector v) (x : X) : (x, funVecApply hv x) ∈ v`
- `mem_funVector_iff {v : Set (X × X)} (hv : IsFunVector v) {x y : X} :`
  `(x, y) ∈ v ↔ y = funVecApply hv x`
- `vec_funVecApply (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsFunVector v) (x : X) :`
  `vec x (funVecApply hv x) = v`
- `funVecApply_bijective (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsFunVector v) :`
  `Function.Bijective (funVecApply hv)` (Claim 14.4.2)
- `IsFunVector.exists_isTranslation (hAffSp : IsAffineSpace X) {v : Set (X × X)}`
  `(hv : IsFunVector v) : ∃ T : LinerEquiv X X, IsTranslation T ∧ funGraph T = v`
- `IsTranslation.traEquiv_apply (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}`
  `(hT : IsTranslation T) (x x' : X) : TraEquiv x (T x) x' (T x')` (Lem 14.4.4)
- `IsTranslation.funGraph_eq_vec (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}`
  `(hT : IsTranslation T) (x : X) : funGraph T = vec x (T x)` (Claim 14.4.6)
- `IsTranslation.funGraph_isFunVector (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}`
  `(hT : IsTranslation T) : IsFunVector (funGraph T)`
- `isFunVector_iff_exists_isTranslation (hAffSp : IsAffineSpace X) (v : Set (X × X)) :`
  `IsFunVector v ↔ ∃ T : LinerEquiv X X, IsTranslation T ∧ funGraph T = v` (Thm 14.4.1)
- `funVectorSet_eq_translations (hAffSp : IsAffineSpace X) :`
  `funVectorSet X = {v : Set (X × X) | ∃ T : LinerEquiv X X, IsTranslation T ∧ funGraph T = v}`
  (Thm 14.4.1)
- `isThalesian_iff_isTranslationLiner (h3 : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X) :`
  `IsThalesian X ↔ IsTranslationLiner X` (Thm 14.4.8)
- `exists_isTranslation_apply_iff (hAffSp : IsAffineSpace X) (a a' : X) :`
  `(∃ T : LinerEquiv X X, IsTranslation T ∧ T a = a') ↔ ∀ b b' c c' : X,`
  `IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →`
  `line a a' ∩ line b b' = ∅ → line b b' ∩ line c c' = ∅ →`
  `IsParallel (line a c) (line a' c')` (Thm 14.4.9)

## `VectorAddition` (§14.5)
- `vecAdd (u v : Set (X × X)) : Set (X × X) := relComp v u` (Thm 14.5.1)
- `funGraph_mul (T₁ T₂ : LinerEquiv X X) :`
  `funGraph (T₂ * T₁) = relComp (funGraph T₂) (funGraph T₁)`
- `funGraph_one : funGraph (1 : LinerEquiv X X) = zeroVec X`
- `funGraph_inv (T : LinerEquiv X X) : funGraph (T⁻¹ : LinerEquiv X X) = relInv (funGraph T)`
- `IsFunVector.vecAdd (hAffSp : IsAffineSpace X) {u v : Set (X × X)}`
  `(hu : IsFunVector u) (hv : IsFunVector v) : IsFunVector (vecAdd u v)` (Thm 14.5.1)
- `vecAdd_vec (hAffSp : IsAffineSpace X) {x y z : X}`
  `(hxy : IsFunVector (vec x y)) (hyz : IsFunVector (vec y z)) :`
  `vecAdd (vec x y) (vec y z) = vec x z` (Thm 14.5.1)
- `vecAdd_unique (hAffSp : IsAffineSpace X) (op : Set (X × X) → Set (X × X) → Set (X × X))`
  `(hop_vec : ∀ x y z : X, IsFunVector (vec x y) → IsFunVector (vec y z) →`
  `op (vec x y) (vec y z) = vec x z)`
  `{u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v) : op u v = vecAdd u v`
  (Thm 14.5.1)
- `vecAdd_assoc (u v w : Set (X × X)) : vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w)`
  (Thm 14.5.1 (2))
- `vecAdd_zero (u : Set (X × X)) : vecAdd u (zeroVec X) = u` (Thm 14.5.1 (3a))
- `zero_vecAdd (u : Set (X × X)) : vecAdd (zeroVec X) u = u` (Thm 14.5.1 (3b))
- `vecAdd_neg (hAffSp : IsAffineSpace X) {u : Set (X × X)} (hu : IsFunVector u) :`
  `vecAdd u (relInv u) = zeroVec X` (Thm 14.5.1 (4a))
- `neg_vecAdd (hAffSp : IsAffineSpace X) {u : Set (X × X)} (hu : IsFunVector u) :`
  `vecAdd (relInv u) u = zeroVec X` (Thm 14.5.1 (4b))
- `vecAdd_comm (hAffSp : IsAffineSpace X) {o : X}`
  `(hrk : rank {y : X | ∃ v : Set (X × X), IsFunVector v ∧ (o, y) ∈ v} ≠ 2)`
  `{u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v) : vecAdd u v = vecAdd v u`
  (Thm 14.5.1)
- `vecAdd_comm_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{u v : Set (X × X)} (hu : IsVector u) (hv : IsVector v) : vecAdd u v = vecAdd v u` (Cor 14.5.2)
- `vec_eq_swap_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{a b x y : X} (heq : vec a b = vec x y) : vec a x = vec b y` (Cor 14.5.3)
- `funVecApply_vec (hAffSp : IsAffineSpace X) {x y : X} (hxy : IsFunVector (vec x y)) :`
  `funVecApply hxy x = y` (Cor 14.5.4 (1))
- `funVecApply_zeroVec (hAffSp : IsAffineSpace X) (x : X) :`
  `funVecApply (zeroVec_isFunVector hAffSp) x = x` (Cor 14.5.4 (2))
- `funVecApply_vecAdd (hAffSp : IsAffineSpace X) {u v : Set (X × X)}`
  `(hu : IsFunVector u) (hv : IsFunVector v) (x : X) :`
  `funVecApply (hu.vecAdd hAffSp hv) x = funVecApply hv (funVecApply hu x)` (Cor 14.5.4 (3))
- `abbrev FunVector (X : Type u) [Liner X] := {v : Set (X × X) // IsFunVector v}`
- `noncomputable def funVectorGroup (hAffSp : IsAffineSpace X) : Group (FunVector X)`
  (`@[instance_reducible]`; Thm 14.5.1; `mul := vecAdd`, `one := zeroVec X`, `inv := relInv`)
- `noncomputable def traEquivFunVector (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `letI := funVectorGroup hAffSp`
  `traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank ≃* FunVector X`
  (Thm 14.4.1 / Cor 14.5.2)

## `VectorSubparallel` (§14.6)
- `VecSubparallelFlat (v : Set (X × X)) (A : Set X) : Prop :=`
  `∀ p ∈ v, IsSubparallel (line p.1 p.2) A` (Def 14.6.1)
- `vecSubparallelFlat_iff_exists (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsVector v)`
  `{A : Set X} (hA : IsFlat A) :`
  `VecSubparallelFlat v A ↔ ∃ p ∈ v, IsSubparallel (line p.1 p.2) A` (Prop 14.6.2)
- `VecSubparallelFlat.vecAdd (hAffSp : IsAffineSpace X) {A : Set X} (hA : IsFlat A)`
  `{u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v)`
  `(huA : VecSubparallelFlat u A) (hvA : VecSubparallelFlat v A) :`
  `VecSubparallelFlat (vecAdd v u) A` (Prop 14.6.3)
- `mem_flat_of_vecAdd_eq (hAffSp : IsAffineSpace X) {A : Set X} (hA : IsFlat A)`
  `{o x y z : X} (ho : o ∈ A) (hx : x ∈ A) (hy : y ∈ A)`
  `(hox : IsFunVector (vec o x)) (hoy : IsFunVector (vec o y))`
  `(hsum : vecAdd (vec o x) (vec o y) = vec o z) : z ∈ A` (Cor 14.6.4)
- `InLineAffMonoid.map_vecAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{F : Set (X × X)} (hF : InLineAffMonoid F) : ∀ {o x y z o' x' y' z' : X},`
  `(o, o') ∈ F → (x, x') ∈ F → (y, y') ∈ F → (z, z') ∈ F →`
  `vecAdd (vec o x) (vec o y) = vec o z → vecAdd (vec o' x') (vec o' y') = vec o' z'` (Thm 14.6.5)
- `IsLineAffinity.map_vecAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{F : Set (X × X)} (hF : IsLineAffinity F) {o x y z o' x' y' z' : X}`
  `(ho : (o, o') ∈ F) (hx : (x, x') ∈ F) (hy : (y, y') ∈ F) (hz : (z, z') ∈ F)`
  `(hsum : vecAdd (vec o x) (vec o y) = vec o z) : vecAdd (vec o' x') (vec o' y') = vec o' z'`
  (Thm 14.6.5)
- `VecSubparallel (v u : Set (X × X)) : Prop :=`
  `∀ p ∈ v, ∀ q ∈ u, IsSubparallel (line p.1 p.2) (line q.1 q.2)` (Def 14.6.6 (1))
- `VecParallel (v u : Set (X × X)) : Prop :=`
  `∀ p ∈ v, ∀ q ∈ u, IsParallel (line p.1 p.2) (line q.1 q.2)` (Def 14.6.6 (2))
- `vecSubparallel_iff_exists (hAffSp : IsAffineSpace X) {v u : Set (X × X)}`
  `(hv : IsVector v) (hu : IsVector u) :`
  `VecSubparallel v u ↔ ∃ p ∈ v, ∃ q ∈ u, IsSubparallel (line p.1 p.2) (line q.1 q.2)`
  (Cor 14.6.7 (1))
- `vecParallel_iff_exists (hAffSp : IsAffineSpace X) {v u : Set (X × X)}`
  `(hv : IsVector v) (hu : IsVector u) :`
  `VecParallel v u ↔ ∃ p ∈ v, ∃ q ∈ u, IsParallel (line p.1 p.2) (line q.1 q.2)`
  (Cor 14.6.7 (2))

## `Vections` (§14.7)
- `funVecOrbit (X : Type u) [Liner X] (o : X) : Set X :=`
  `{y : X | ∃ v : Set (X × X), IsFunVector v ∧ (o, y) ∈ v}`
- `restrGraph (A : LinerEquiv X X) (L : Set X) : Set (X × X) :=`
  `{p : X × X | p.1 ∈ L ∧ p.2 = A p.1}`
- `IsLinevection (A : LinerEquiv X X) : Prop :=`
  `∀ L : Set X, IsLine L → IsLineTranslation (restrGraph A L)` (Def 14.7.4 (1))
- `IsVection (A : LinerEquiv X X) : Prop := ∀ x y : X, TraEquiv (A x) (A y) x y` (Def 14.7.4 (2))
- `IsFunvection (A : LinerEquiv X X) : Prop :=`
  `∀ x y : X, IsThalesianPair x y → TraEquiv (A x) (A y) x y` (Def 14.7.4 (3))
- `IsLinevection.isVection (hAffSp : IsAffineSpace X) {A : LinerEquiv X X}`
  `(hA : IsLinevection A) : IsVection A` (Prop 14.7.5 (1))
- `IsVection.isFunvection {A : LinerEquiv X X} (hA : IsVection A) : IsFunvection A`
  (Prop 14.7.5 (2))
- `IsVection.isDilation (hAffSp : IsAffineSpace X) {A : LinerEquiv X X}`
  `(hA : IsVection A) : IsDilation A` (Prop 14.7.5 (3))
- `isFunvection_iff_comm_tra (hAffSp : IsAffineSpace X) (A : LinerEquiv X X) :`
  `IsFunvection A ↔ ∀ T : LinerEquiv X X, IsTranslation T → A * T = T * A` (Prop 14.7.5 (4))
- `isTranslation_of_isFunvection_of_isDilation (hAffSp : IsAffineSpace X) {o : X}`
  `(hrk : (2 : Cardinal.{u}) ≤ rank (funVecOrbit X o)) {A : LinerEquiv X X}`
  `(hfun : IsFunvection A) (hdil : IsDilation A) : IsTranslation A` (Prop 14.7.5 (5))
- `IsTranslation.isLinevection (hAffSp : IsAffineSpace X) {o : X}`
  `(hrk : rank (funVecOrbit X o) ≠ 2) {A : LinerEquiv X X} (hA : IsTranslation A) :`
  `IsLinevection A` (Prop 14.7.5 (6))
- `vection_tfae (hAffSp : IsAffineSpace X) {o : X}`
  `(hrk : (3 : Cardinal.{u}) ≤ rank (funVecOrbit X o)) (A : LinerEquiv X X) : List.TFAE`
  (Prop 14.7.5 (7)):
  1. `IsTranslation A`
  2. `IsLinevection A`
  3. `IsVection A`
  4. `IsFunvection A ∧ IsDilation A`
- `isDilation_of_isFunvection_of_union_lines (hAffSp : IsAffineSpace X) {o : X}`
  `(hcov : ∀ u : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ u ∈ line o (T o))`
  `{A : LinerEquiv X X} (hA : IsFunvection A) : IsDilation A` (Prop 14.7.5 (8))
- `vection_tfae_of_union_lines (hAffSp : IsAffineSpace X) {o : X}`
  `(hcov : ∀ u : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ u ∈ line o (T o))`
  `(A : LinerEquiv X X) : List.TFAE` (Cor 14.7.7):
  1. `IsTranslation A`
  2. `IsLinevection A`
  3. `IsVection A`
  4. `IsFunvection A`
- `vection_tfae_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `(A : LinerEquiv X X) : List.TFAE` (Cor 14.7.8):
  1. `IsTranslation A`
  2. `IsLinevection A`
  3. `IsVection A`
  4. `IsFunvection A`
-/
