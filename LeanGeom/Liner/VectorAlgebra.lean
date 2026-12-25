import LeanGeom.Liner.VectorAlgebra.VectorSpace
import LeanGeom.Liner.VectorAlgebra.LinesAndFlats
import LeanGeom.Liner.VectorAlgebra.MinimalField
import LeanGeom.Liner.VectorAlgebra.Andre
import LeanGeom.Liner.VectorAlgebra.AndrePlanes

/-!
# Vector Algebra in Affine Spaces (Chapter 17, §17.1–17.5)

Barrel module re-exporting `LeanGeom.Liner.VectorAlgebra.*`.
All declarations live in `namespace Liner` with `universe u`.
Unless noted otherwise, declarations take `{X : Type u} [Liner X]`.

## `VectorSpace` (§17.1)
- `scalarVecMul_vecAdd (hAffSp : IsAffineSpace X) {σ : Set (X × X × X)} (hσ : IsScalar σ)`
  `{u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v) :`
  `scalarVecMul σ (vecAdd u v) = vecAdd (scalarVecMul σ u) (scalarVecMul σ v)`
  (Claims 17.1.4–17.1.5 / Thm 17.1.3 (6))
- `thalesianScalarAdd_scalarVecMul (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β)`
  `{v : Set (X × X)} (hv : IsFunVector v) :`
  `scalarVecMul (thalesianScalarAdd α β) v = vecAdd (scalarVecMul α v) (scalarVecMul β v)`
  (Thm 17.1.3 (5))
- `funVectorAddCommGroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `AddCommGroup (FunVector X)` (`@[instance_reducible]`, `noncomputable`):
  `0 := ⟨zeroVec X, zeroVec_isFunVector hAffSp⟩`,
  `u + v := ⟨vecAdd u.1 v.1, u.2.vecAdd hAffSp v.2⟩`,
  `-u := ⟨relInv u.1, u.2.relInv hAffSp⟩`, `nsmul := nsmulRec`, `zsmul := zsmulRec`
- `funVectorModule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `letI := thalesianScalarDivisionRing hAffSp hTh`
  `letI := funVectorAddCommGroup hAffSp hTh`
  `Module (Scalar X) (FunVector X)` (`@[instance_reducible]`, `noncomputable`, Thm 17.1.3):
  `s • v := ⟨scalarVecMul s.1 v.1, v.2.scalarVecMul hAffSp s.2⟩`

## `LinesAndFlats` (§17.2)
- `L_of_eq_scalarVecMul (hAffSp : IsAffineSpace X) {x y z : X} {α : Set (X × X × X)}`
  `(hα : IsScalar α) (heq : vec x y = scalarVecMul α (vec x z)) : L x y z` (Prop 17.2.1)
- `isDesarguesian_iff_L_eq_scalarVecMul (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `IsDesarguesian X ↔ ∀ x y z : X, L x y z ↔`
  `∃ α : Set (X × X × X), IsScalar α ∧ vec x y = scalarVecMul α (vec x z)` (Thm 17.2.2)
- `line_eq_scalarVecMul (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {o e : X} :`
  `line o e = {x : X | ∃ α : Set (X × X × X), IsScalar α ∧ vec o x = scalarVecMul α (vec o e)}`
  (Ex 17.2.3)
- `flatSubmodule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) {A : Set X} (hA : IsFlat A) :`
  `letI := thalesianScalarDivisionRing hAffSp hTh`
  `letI := funVectorAddCommGroup hAffSp hTh`
  `letI := funVectorModule hAffSp hTh`
  `Submodule (Scalar X) (FunVector X)` (`noncomputable`, Prop 17.2.7):
  `carrier := {v : FunVector X | VecSubparallelFlat v.1 A}`
- `flatSubmodule_eq_radiusVec (hAffSp : IsAffineSpace X) {A : Set X} (hA : IsFlat A)`
  `{o : X} (ho : o ∈ A) :`
  `{v : FunVector X | VecSubparallelFlat v.1 A} = {v : FunVector X | ∃ x ∈ A, v.1 = vec o x}`
- `isFlat_iff_radiusVec_isSubmodule (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{A : Set X} {o : X} (ho : o ∈ A) :`
  `let hTh : IsThalesian X :=`
  `  isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)`
  `letI := thalesianScalarDivisionRing hAffSp hTh`
  `letI := funVectorAddCommGroup hAffSp hTh`
  `letI := funVectorModule hAffSp hTh`
  `IsFlat A ↔ ∃ M : Submodule (Scalar X) (FunVector X),`
  `  (M : Set (FunVector X)) = {v : FunVector X | ∃ x ∈ A, v.1 = vec o x}`
  (Thm 17.2.8, corrected)

## `MinimalField` (§17.3)
- `finite_line_order_prime_pow_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `(hLFin : LineFinite X) :`
  `∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u}) ∧`
  `(n = 1 → IsDesarguesian X)`
- `finite_thalesian_order_and_card [Finite X] (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
  `∃ p n d : ℕ, Nat.Prime p ∧ 0 < n ∧ IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u}) ∧`
  `dim (Set.univ : Set X) = (d : Cardinal.{u}) ∧`
  `#X = (((p ^ n) ^ d : ℕ) : Cardinal.{u}) ∧ (n = 1 → IsDesarguesian X)` (Thm 17.3.1)
- `IsPrimeLiner (X : Type u) [Liner X] : Prop :=`
  `∃ (hCR : IsCompletelyRegular X) (p : ℕ), Nat.Prime p ∧`
  `  letI := spreadCompletionLiner hCR.1`
  `  IsKBalancedWith (SpreadCompletion X) 2 ((p + 1 : ℕ) : Cardinal.{u})` (Def 17.3.2)
- `IsPrimePowerLiner (X : Type u) [Liner X] : Prop :=`
  `∃ (hCR : IsCompletelyRegular X) (p n : ℕ), Nat.Prime p ∧ 0 < n ∧`
  `  letI := spreadCompletionLiner hCR.1`
  `  IsKBalancedWith (SpreadCompletion X) 2 ((p ^ n + 1 : ℕ) : Cardinal.{u})` (Def 17.3.5)
- `prime_affineSpace_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)`
  `(h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) : List.TFAE` (Thm 17.3.3):
  1. `IsDesarguesian X`
  2. `IsThalesian X`
  3. `IsTranslationLiner X`
  4. `IsDirTranslation X`

## `Andre` (§17.4)
- Spreads (`{R M : Type u} [DivisionRing R] [AddCommGroup M] [Module R M]`):
  - `IsSubmoduleSpread (𝒮 : Set (Submodule R M)) : Prop :=`
    `(∀ x : M, ∃ A ∈ 𝒮, x ∈ A) ∧ ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ⊓ B = ⊥` (Def 17.4.1 (1))
  - `IsDirectSubmoduleSpread (𝒮 : Set (Submodule R M)) : Prop :=`
    `IsSubmoduleSpread 𝒮 ∧ (3 : Cardinal.{u}) ≤ #𝒮 ∧ ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → A ⊔ B = ⊤`
    (Def 17.4.1 (2))
  - `IsDirectSubmoduleSpread.equiv_and_ne_bot_top {𝒮 : Set (Submodule R M)}`
    `(h𝒮 : IsDirectSubmoduleSpread 𝒮) :`
    `(∀ A ∈ 𝒮, ∀ B ∈ 𝒮, Nonempty (A ≃ₗ[R] B)) ∧ (∀ S ∈ 𝒮, S ≠ ⊥ ∧ S ≠ ⊤)` (Lem 17.4.2)
  - `IsSubmoduleSpread.parallelogram_eq {𝒮 : Set (Submodule R M)} (h𝒮 : IsSubmoduleSpread 𝒮)`
    `{A B : Submodule R M} (hA : A ∈ 𝒮) (hB : B ∈ 𝒮) (hAB : A ≠ B) {a b c d : M}`
    `(hba : b - a ∈ A) (hcd : c - d ∈ A) (hcb : c - b ∈ B) (hda : d - a ∈ B) :`
    `b - a = c - d ∧ d - a = c - b` (Lem 17.4.4)
- Forward André (`{X : Type u} [Liner X]`):
  - `lineSubmoduleSpread (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `letI := funVectorAddCommGroup hAffSp hTh`
    `letI := funVectorModule hAffSp hTh`
    `Set (Submodule (Scalar X) (FunVector X)) :=`
    `{M | ∃ (L : Set X) (hL : IsLine L), M = flatSubmodule hAffSp hTh (isFlat_of_isLine hL)}`
    (Thm 17.4.3)
  - `lineSubmoduleSpread_isSpread (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `letI := funVectorAddCommGroup hAffSp hTh`
    `letI := funVectorModule hAffSp hTh`
    `IsSubmoduleSpread (lineSubmoduleSpread hAffSp hTh) ∧`
    `  (IsPlaneLiner X → IsDirectSubmoduleSpread (lineSubmoduleSpread hAffSp hTh))` (Thm 17.4.3)
- Inverse André (`{R M : Type u} [DivisionRing R] [AddCommGroup M] [Module R M]`):
  - `andreLines (𝒮 : Set (Submodule R M)) : Set (Set M) :=`
    `{L | ∃ S ∈ 𝒮, ∃ x : M, L = (fun s : M => s + x) '' (S : Set M)}` (Thm 17.4.5)
  - `andreLiner {𝒮 : Set (Submodule R M)} (h𝒮 : IsDirectSubmoduleSpread 𝒮)`
    `(hcard : ∀ S ∈ 𝒮, (3 : Cardinal.{u}) ≤ #(S : Set M)) : Liner M :=`
    `ofLineFamily (andreLines 𝒮) _ _` (`@[instance_reducible]`, `noncomputable`, Thm 17.4.5)
  - `andreLiner_isThalesian_playfair_plane {𝒮 : Set (Submodule R M)}`
    `(h𝒮 : IsDirectSubmoduleSpread 𝒮)`
    `(hcard : ∀ S ∈ 𝒮, (3 : Cardinal.{u}) ≤ #(S : Set M)) :`
    `letI := andreLiner h𝒮 hcard`
    `IsThalesian M ∧ IsPlayfair M ∧ IsPlaneLiner M ∧`
    `  {L : Set M | IsLine L ∧ (0 : M) ∈ L} = (fun S : Submodule R M => (S : Set M)) '' 𝒮`
    (Thm 17.4.5)

## `AndrePlanes` (§17.5)
All declarations take `{F R : Type u} [Field F] [DivisionRing R] [Module F R]`
(with `[IsScalarTower F R R]` except on `andreVertSubmodule`, `andreHorizSubmodule`,
`andreVertEquiv`, `andreHorizEquiv`).
- `andreSubmodule (σ : Rˣ → (R ≃ₗ[F] R)) (a : Rˣ) : Submodule F (R × R)`
  (`carrier := {p : R × R | p.2 = σ a p.1 * (a : R)}`)
- `andreVertSubmodule (F R : Type u) [Field F] [DivisionRing R] [Module F R] :`
  `Submodule F (R × R)` (`carrier := {p : R × R | p.1 = 0}`)
- `andreHorizSubmodule (F R : Type u) [Field F] [DivisionRing R] [Module F R] :`
  `Submodule F (R × R)` (`carrier := {p : R × R | p.2 = 0}`)
- `andreSpread (σ : Rˣ → (R ≃ₗ[F] R)) : Set (Submodule F (R × R)) :=`
  `Set.range (andreSubmodule σ) ∪ {andreVertSubmodule F R, andreHorizSubmodule F R}`
- `andreSubmoduleEquiv (σ : Rˣ → (R ≃ₗ[F] R)) (a : Rˣ) : R ≃ₗ[F] andreSubmodule σ a`
  (`toFun x := ⟨(x, σ a x * (a : R)), rfl⟩`, `invFun p := p.1.1`)
- `andreVertEquiv (F R : Type u) [Field F] [DivisionRing R] [Module F R] :`
  `R ≃ₗ[F] andreVertSubmodule F R` (`toFun y := ⟨(0, y), rfl⟩`, `invFun p := p.1.2`)
- `andreHorizEquiv (F R : Type u) [Field F] [DivisionRing R] [Module F R] :`
  `R ≃ₗ[F] andreHorizSubmodule F R` (`toFun x := ⟨(x, 0), rfl⟩`, `invFun p := p.1.1`)
- `andreSpread_isDirect [Module.Finite F R] (H : Subgroup Rˣ) [H.Normal]`
  `(σ : Rˣ → (R ≃ₗ[F] R))`
  `(hσ_mem : ∀ (a x : Rˣ), ∃ h ∈ H, σ a (x : R) = (h : R) * (x : R))`
  `(hσ_const : ∀ (a : Rˣ), ∀ h ∈ H, σ (h * a) = σ a) :`
  `IsDirectSubmoduleSpread (andreSpread σ)` (Prop 17.5.1)
- `andrePlane_isThalesian_playfair [Module.Finite F R] (hR3 : (3 : Cardinal.{u}) ≤ #R)`
  `(H : Subgroup Rˣ) [H.Normal] (σ : Rˣ → (R ≃ₗ[F] R))`
  `(hσ_mem : ∀ (a x : Rˣ), ∃ h ∈ H, σ a (x : R) = (h : R) * (x : R))`
  `(hσ_const : ∀ (a : Rˣ), ∀ h ∈ H, σ (h * a) = σ a) :`
  `let hdir := andreSpread_isDirect H σ hσ_mem hσ_const`
  `have hcard : ∀ S ∈ andreSpread σ, (3 : Cardinal.{u}) ≤ #(S : Set (R × R))`
  `letI := andreLiner hdir hcard`
  `IsThalesian (R × R) ∧ IsPlayfair (R × R) ∧ IsPlaneLiner (R × R)` (Prop 17.5.1)
-/
