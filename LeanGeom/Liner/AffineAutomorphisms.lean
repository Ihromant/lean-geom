import LeanGeom.Liner.AffineAutomorphisms.Charts
import LeanGeom.Liner.AffineAutomorphisms.Affinities
import LeanGeom.Liner.AffineAutomorphisms.DesarguesianAut
import LeanGeom.Liner.AffineAutomorphisms.FiniteFieldAut
import LeanGeom.Liner.AffineAutomorphisms.FiniteDesarguesianAut

/-!
# Automorphisms of Affine Spaces (Chapter 19)

Barrel file re-exporting all submodules of `LeanGeom/Liner/AffineAutomorphisms/`.

## API Index (all in `namespace Liner`, `{X : Type u} [Liner X]`)

### `Charts.lean` (§19.1 — Coordinate charts on lines in Desarguesian affine spaces)
- `isThalesian_of_isDesarguesian_affineSpace (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) : IsThalesian X`
- `coordChart (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) :
    L ≃ Scalar X`
    — bijective map `x ↦ ⟨portion z x.1 u, ...⟩`
- `coordChart_val (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) (x : L) :
    (coordChart hAffSp hDes hL hz hu hzu x).1 = portion z x.1 u`
- `coordChart_symm_mem (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u)
    (s : Scalar X) :
    (z, ((coordChart hAffSp hDes hL hz hu hzu).symm s).1, u) ∈ s.1`
- `coordChart_left (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    coordChart hAffSp hDes hL hz hu hzu ⟨z, hz⟩ = 0`
- `coordChart_right (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    coordChart hAffSp hDes hL hz hu hzu ⟨u, hu⟩ = 1`
- `coordChart_trans_add_tfae` (Lem 19.1.1)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {L : Set X} (hL : IsLine L)`
    `{z u o e : X} (hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ L) (he : e ∈ L)`
    `(hzu : z ≠ u) (hoe : o ≠ e) :`
    `let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `let φzu := coordChart hAffSp hDes hL hz hu hzu`
    `let φoe := coordChart hAffSp hDes hL ho he hoe`
    `List.TFAE` (1-based):
    1. `vec z u = vec o e`
    2. `∀ s : Scalar X, φzu (φoe.symm s) = s + φzu ⟨o, ho⟩`
    3. `∃ b : Scalar X, ∀ s : Scalar X, φzu (φoe.symm s) = s + b`
- `coordChart_trans_mul` (Lem 19.1.2)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {L : Set X} (hL : IsLine L)`
    `{o u e : X} (ho : o ∈ L) (hu : u ∈ L) (he : e ∈ L) (hou : o ≠ u) (hoe : o ≠ e)`
    `(s : Scalar X) :`
    `let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `coordChart hAffSp hDes hL ho hu hou ((coordChart hAffSp hDes hL ho he hoe).symm s) =`
    `  s * coordChart hAffSp hDes hL ho hu hou ⟨e, he⟩`
- `coordChart_trans_affine` (Thm 19.1.3)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {L : Set X} (hL : IsLine L)`
    `{z u o e : X} (hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ L) (he : e ∈ L)`
    `(hzu : z ≠ u) (hoe : o ≠ e) (s : Scalar X) :`
    `let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `let φzu := coordChart hAffSp hDes hL hz hu hzu`
    `let φoe := coordChart hAffSp hDes hL ho he hoe`
    `φzu (φoe.symm s) = s * (φzu ⟨e, he⟩ - φzu ⟨o, ho⟩) + φzu ⟨o, ho⟩`
- `isLineAffinity_iff_coordChart_eq_id` (Lem 19.1.4)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {L L' : Set X}`
    `(hL : IsLine L) (hL' : IsLine L') (F : L ≃ L')`
    `{o u : X} (ho : o ∈ L) (hu : u ∈ L) (hou : o ≠ u) :`
    `let o' := (F ⟨o, ho⟩).1; let u' := (F ⟨u, hu⟩).1`
    `have ho' : o' ∈ L' := (F ⟨o, ho⟩).2; have hu' : u' ∈ L' := (F ⟨u, hu⟩).2`
    `have ho'u' : o' ≠ u' := ...`
    `let φou := coordChart hAffSp hDes hL ho hu hou`
    `let φo'u' := coordChart hAffSp hDes hL' ho' hu' ho'u'`
    `IsLineAffinity (equivGraph F) ↔ ∀ s : Scalar X, φo'u' (F (φou.symm s)) = s`
- `isLineAffinity_iff_coordChart_affine` (Thm 19.1.5)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {L Λ : Set X}`
    `(hL : IsLine L) (hΛ : IsLine Λ) {z u o e : X} (hz : z ∈ L) (hu : u ∈ L)`
    `(ho : o ∈ Λ) (he : e ∈ Λ) (hzu : z ≠ u) (hoe : o ≠ e) (F : L → Λ) :`
    `let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `let φzu := coordChart hAffSp hDes hL hz hu hzu`
    `let φoe := coordChart hAffSp hDes hΛ ho he hoe`
    `(∃ eF : L ≃ Λ, (∀ x : L, eF x = F x) ∧ IsLineAffinity (equivGraph eF)) ↔`
    `  ∃ a b : Scalar X, a ≠ 0 ∧ ∀ s : Scalar X, φoe (F (φzu.symm s)) = s * a + b`

### `Affinities.lean` (§19.2 — Affinities, portionalities, and scalarities)
- `IsAffinity (A : LinerEquiv X X) : Prop :=` (Def 19.2.1 (1) & 19.2.5)
    `∀ L : Set X, IsLine L → IsLineAffinity (equivRestrict A L)`
- `IsPortionality (A : LinerEquiv X X) : Prop :=` (Def 19.2.1 (2))
    `∀ x y z : X, IsLineTriple x y z → AffEquiv (A x) (A y) (A z) x y z`
- `IsScalarity (A : LinerEquiv X X) : Prop :=` (Def 19.2.1 (3))
    `∀ x y z : X, IsDesarguesianTriple x y z → AffEquiv (A x) (A y) (A z) x y z`
- `IsParacentral.isAffinity` (Prop 19.2.2 (1))
    `(hAffSp : IsAffineSpace X) {A : LinerEquiv X X} (hA : IsParacentral A) : IsAffinity A`
- `IsAffinity.isPortionality` (Prop 19.2.2 (2))
    `(hAffSp : IsAffineSpace X) {A : LinerEquiv X X} (hA : IsAffinity A) : IsPortionality A`
- `IsPortionality.isScalarity` (Prop 19.2.2 (3))
    `{A : LinerEquiv X X} (hA : IsPortionality A) : IsScalarity A`
- `isAffinity_tfae_of_isDesarguesian` (Thm 19.2.3)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) (A : LinerEquiv X X) :`
    `List.TFAE` (1-based):
    1. `IsAffinity A`
    2. `IsPortionality A`
    3. `IsScalarity A`
- `affSubgroup (hAffSp : IsAffineSpace X) : Subgroup (LinerEquiv X X)` (Prop 19.2.6)
    — carrier `{A | IsAffinity A}`
- `affSubgroup_normal (hAffSp : IsAffineSpace X) : (affSubgroup hAffSp).Normal` (Prop 19.2.6)
- `affPSubgroup (hAffSp : IsAffineSpace X) : Subgroup (LinerEquiv X X)` (Prop 19.2.6)
    — carrier `{A | IsPortionality A}`
- `affPSubgroup_normal (hAffSp : IsAffineSpace X) : (affPSubgroup hAffSp).Normal` (Prop 19.2.6)
- `affSSubgroup (hAffSp : IsAffineSpace X) : Subgroup (LinerEquiv X X)` (Prop 19.2.6)
    — carrier `{A | IsScalarity A}`
- `affSSubgroup_normal (hAffSp : IsAffineSpace X) : (affSSubgroup hAffSp).Normal` (Prop 19.2.6)
- `affSubgroup_le_and_eq` (Prop 19.2.6)
    `(hAffSp : IsAffineSpace X) :`
    `affSubgroup hAffSp ≤ affPSubgroup hAffSp ∧`
    `affPSubgroup hAffSp ≤ affSSubgroup hAffSp ∧`
    `(IsDesarguesian X →`
    `  affSubgroup hAffSp = affPSubgroup hAffSp ∧ affPSubgroup hAffSp = affSSubgroup hAffSp)`
- `LinerEquiv.mapScalarRingAut (hAffSp : IsAffineSpace X) (A : LinerEquiv X X) :`
    `letI := scalarDivisionRing hAffSp; RingAut (Scalar X)`
    — ring automorphism with underlying equiv `A.mapScalar`
- `LinerEquiv.mapScalarRingAut_apply (hAffSp : IsAffineSpace X) (A : LinerEquiv X X)`
    `(s : Scalar X) : (A.mapScalarRingAut hAffSp s).1 = tripleConj A s.1`
- `scalarAutHom (hAffSp : IsAffineSpace X) :` (Prop 19.2.12)
    `letI := scalarDivisionRing hAffSp; LinerEquiv X X →* RingAut (Scalar X)`
    — `toFun := fun A => A.mapScalarRingAut hAffSp`
- `scalarAutHom_ker (hAffSp : IsAffineSpace X) :` (Prop 19.2.12)
    `(scalarAutHom hAffSp).ker = affSSubgroup hAffSp`

### `DesarguesianAut.lean` (§19.3 — Affine automorphisms of Desarguesian affine spaces)
- `isAffinity_iff_mapScalar_eq_refl (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
    `(A : LinerEquiv X X) : IsAffinity A ↔ A.mapScalar = Equiv.refl (Scalar X)`
- `isAffinity_iff_mapScalarRingEquiv_eq_refl (hAffSp : IsAffineSpace X)`
    `(hDes : IsDesarguesian X) (A : LinerEquiv X X) :`
    `let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `IsAffinity A ↔ A.mapScalarRingEquiv hAffSp hAffSp hTh = RingEquiv.refl (Scalar X)`
- `exists_affine_linerEquiv_iff_of_isDesarguesian` (Cor 19.3.1)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) (F : X → X) :`
    `let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes`
    `letI := thalesianScalarDivisionRing hAffSp hTh`
    `letI := funVectorAddCommGroup hAffSp hTh`
    `letI := funVectorModule hAffSp hTh`
    `(∃ A : LinerEquiv X X, IsAffinity A ∧ (A : X → X) = F) ↔`
    `  ∃ Fvec : FunVector X ≃ FunVector X,`
    `    (∀ u v : FunVector X, Fvec (u + v) = Fvec u + Fvec v) ∧`
    `    (∀ (s : Scalar X) (v : FunVector X), Fvec (s • v) = s • Fvec v) ∧`
    `    ∃ o : X, ∀ v : FunVector X, F (funVecApply v.2 o) = funVecApply (Fvec v).2 (F o)`
- `existsUnique_affine_linerEquiv_of_maximalIndependent_equiv` (Cor 19.3.2)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {M M' : Set X}`
    `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)`
    `(hM' : IsMaximalRelIndependent ∅ (Set.univ : Set X) M') (B : M ≃ M') :`
    `∃! F : LinerEquiv X X, IsAffinity F ∧ ∀ x : M, F x.1 = (B x).1`
- `autFixSubgroup (M : Set X) : Subgroup (LinerEquiv X X)` (Thm 19.3.3)
    — carrier `{A | ∀ x ∈ M, A x = x}`
- `autFixSubgroup_inf_affSubgroup` (Thm 19.3.3)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {M : Set X}`
    `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :`
    `autFixSubgroup M ⊓ affSubgroup hAffSp = ⊥`
- `aut_eq_affSubgroup_mul_autFixSubgroup` (Thm 19.3.3)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {M : Set X}`
    `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) (A : LinerEquiv X X) :`
    `∃ B ∈ affSubgroup hAffSp, ∃ C ∈ autFixSubgroup M, A = B * C`
- `autFixSubgroupEquivScalarAut` (Thm 19.3.3)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {M : Set X}`
    `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :`
    `letI := scalarDivisionRing hAffSp; autFixSubgroup M ≃* RingAut (Scalar X)`
    — restriction of `scalarAutHom hAffSp` to `autFixSubgroup M`
- `autConjAction (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {M : Set X}`
    `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :`
    `letI := scalarDivisionRing hAffSp; RingAut (Scalar X) →* MulAut (affSubgroup hAffSp)`
    — conjugation action `σ ↦ (a ↦ (e.symm σ).1 * a.1 * (e.symm σ).1⁻¹)`
- `autEquivSemidirectProduct` (Cor 19.3.4)
    `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {M : Set X}`
    `(hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M) :`
    `letI := scalarDivisionRing hAffSp`
    `SemidirectProduct (affSubgroup hAffSp) (RingAut (Scalar X))`
    `  (autConjAction hAffSp hDes hM) ≃* LinerEquiv X X`

### `FiniteFieldAut.lean` (§19.4 — Automorphisms of finite fields)
- `add_pow_char_finiteField` (Lem 19.4.1)
    `{F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (x y : F) :`
    `(x + y) ^ p = x ^ p + y ^ p`
- `frobeniusRingAut (F : Type u) [Field F] [Finite F] (p : ℕ)`
    `[Fact p.Prime] [CharP F p] : RingAut F`
    — `RingEquiv.ofBijective (frobenius F p) ...`
- `frobeniusRingAut_apply {F : Type u} [Field F] [Finite F] (p : ℕ)`
    `[Fact p.Prime] [CharP F p] (x : F) : frobeniusRingAut F p x = x ^ p`
- `frobeniusRingAut_pow_apply {F : Type u} [Field F] [Finite F] (p : ℕ)`
    `[Fact p.Prime] [CharP F p] (k : ℕ) (x : F) :`
    `((frobeniusRingAut F p) ^ k) x = x ^ (p ^ k)`
- `finiteField_ringAut_cyclic` (Thm 19.4.2)
    `(F : Type u) [Field F] [Finite F] (p n : ℕ) [Fact p.Prime] [CharP F p]`
    `(hcard : Nat.card F = p ^ n) :`
    `Nat.card (RingAut F) = n ∧`
    `orderOf (frobeniusRingAut F p) = n ∧`
    `Subgroup.zpowers (frobeniusRingAut F p) = ⊤`

### `FiniteDesarguesianAut.lean` (§19.5 — Automorphisms of finite Desarguesian affine spaces)
- `finite_scalar_and_isKBalancedWith_two [Finite X] (hAffSp : IsAffineSpace X)`
    `(hDes : IsDesarguesian X) :`
    `Finite (Scalar X) ∧ IsKBalancedWith X 2 (Nat.card (Scalar X) : Cardinal.{u})`
- `isKBalancedWith_pow_of_finite_desarguesian [Finite X] (hAffSp : IsAffineSpace X)`
    `(hDes : IsDesarguesian X) {k : ℕ} (hk : 1 ≤ k) :`
    `IsKBalancedWith X (k : Cardinal.{u})`
    `  (((Nat.card (Scalar X)) ^ (k - 1) : ℕ) : Cardinal.{u})`
- `card_affSubgroup_finite_desarguesian` (Thm 19.5.1)
    `[Finite X] (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {d : ℕ}`
    `(hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u})) :`
    `Nat.card (affSubgroup hAffSp) =`
    `  (Nat.card (Scalar X)) ^ d *`
    `    ∏ k ∈ Finset.range d, ((Nat.card (Scalar X)) ^ d - (Nat.card (Scalar X)) ^ k)`
- `card_aut_finite_desarguesian` (Thm 19.5.2)
    `[Finite X] (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X) {d : ℕ}`
    `(hrank : rank (Set.univ : Set X) = ((d + 1 : ℕ) : Cardinal.{u})) :`
    `∃ p n : ℕ, p.Prime ∧ Nat.card (Scalar X) = p ^ n ∧`
    `  Nat.card (LinerEquiv X X) =`
    `    n * ((Nat.card (Scalar X)) ^ d *`
    `      ∏ k ∈ Finset.range d, ((Nat.card (Scalar X)) ^ d - (Nat.card (Scalar X)) ^ k))`
-/
