import LeanGeom.Liner.ProjectiveAutomorphisms.Profields
import LeanGeom.Liner.ProjectiveAutomorphisms.Mobius
import LeanGeom.Liner.ProjectiveAutomorphisms.Charts
import LeanGeom.Liner.ProjectiveAutomorphisms.Projectivities
import LeanGeom.Liner.ProjectiveAutomorphisms.Repers
import LeanGeom.Liner.ProjectiveAutomorphisms.AutGroup
import LeanGeom.Liner.ProjectiveAutomorphisms.FiniteAut
import LeanGeom.Liner.ProjectiveAutomorphisms.ProaffineAut

/-!
# Automorphisms of Projective Spaces (Chapter 25, §25.1–§25.8)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/ProjectiveAutomorphisms/`.

## API Index

All declarations live in `namespace Liner` with `{X Y : Type u} [Liner X] [Liner Y]` unless noted.

---
### §25.1 Procorps and Profields (`ProjectiveAutomorphisms/Profields.lean`)

* `class Procorps (F : Type u) extends Add F, Mul F, Zero F, One F` (Def 25.1.1)
  Fields:
  - `infty : F`
  - `zero_ne_one : (0 : F) ≠ 1`
  - `zero_ne_infty : (0 : F) ≠ infty`
  - `one_ne_infty : (1 : F) ≠ infty`
  - `add_assoc' : ∀ x y z : F, y ≠ infty → x + (y + z) = (x + y) + z`
  - `add_zero : ∀ x : F, x + 0 = x`
  - `zero_add : ∀ x : F, 0 + x = x`
  - `exists_add_inv : ∀ x : F, ∃ y : F, x + y = 0 ∧ y + x = 0`
  - `mul_assoc' : ∀ x y z : F, y ≠ 0 → y ≠ infty → x * (y * z) = (x * y) * z`
  - `mul_one : ∀ x : F, x * 1 = x`
  - `one_mul : ∀ x : F, 1 * x = x`
  - `exists_mul_inv : ∀ x : F, ∃ y : F, x * y = 1 ∧ y * x = 1`
  - `left_distrib' : ∀ a x y : F, a ≠ 0 → a ≠ infty → a * (x + y) = a * x + a * y`
  - `right_distrib' : ∀ x y b : F, b ≠ 0 → b ≠ infty → (x + y) * b = x * b + y * b`
  - `zero_mul_zero : (0 : F) * 0 = 0`
  - `one_add_infty : (1 : F) + infty = infty`
  - `infty_add_one : infty + (1 : F) = infty`
  - `infty_mul_infty : infty * infty = infty`
* `class Profield (F : Type u) extends Procorps F` (Def 25.1.1)
  Field: `mul_comm : ∀ x y : F, x * y = y * x`
* In `namespace Procorps` with `{F : Type u} [Procorps F]`:
  - `add_left_cancel {x y z : F} (hx : x ≠ infty) (h : x + y = x + z) : y = z` (Claim 25.1.5)
  - `add_right_cancel {x y z : F} (hz : z ≠ infty) (h : x + z = y + z) : x = y` (Claim 25.1.6)
  - `eq_zero_or_infty_of_add_self {x : F} (h : x + x = x) : x = 0 ∨ x = infty` (Claim 25.1.7)
  - `mul_zero_eq_zero_or_infty {x : F} (hx : x ≠ infty) :`
    `(x * 0 = 0 ∨ x * 0 = infty) ∧ (0 * x = 0 ∨ 0 * x = infty)` (Claim 25.1.8)
  - `zero_mul_infty : (0 : F) * infty = 1` (Claim 25.1.9)
  - `infty_mul_zero : (infty : F) * 0 = 1` (Claim 25.1.9)
  - `mul_infty_ne_one_of_mul_zero_eq_infty {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty)`
    `(h : a * 0 = infty) : a * infty ≠ 1` (Claim 25.1.10)
  - `infty_mul_ne_one_of_zero_mul_eq_infty {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty)`
    `(h : 0 * a = infty) : infty * a ≠ 1` (Claim 25.1.10)
  - `mul_zero {a : F} (ha : a ≠ infty) : a * 0 = 0` (Claim 25.1.11)
  - `zero_mul {a : F} (ha : a ≠ infty) : 0 * a = 0` (Claim 25.1.11)
  - `eq_zero_iff_mul_infty_eq_one {a : F} : a = 0 ↔ a * infty = 1 ∨ infty * a = 1` (Claim 25.1.12)
  - `mul_infty {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty) : a * infty = infty` (Claim 25.1.13)
  - `infty_mul {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty) : infty * a = infty` (Claim 25.1.13)
  - `mul_ne_infty {x y : F} (hx : x ≠ infty) (hy : y ≠ infty) : x * y ≠ infty` (Claim 25.1.14)
  - `add_infty {x : F} (hx : x ≠ infty) : x + infty = infty` (Claim 25.1.15)
  - `infty_add {x : F} (hx : x ≠ infty) : infty + x = infty` (Claim 25.1.15)
  - `infty_add_infty : (infty : F) + infty = 0` (Claim 25.1.16)
  - `add_ne_infty {x y : F} (hx : x ≠ infty) (hy : y ≠ infty) : x + y ≠ infty` (Claim 25.1.17)
  - `add_comm (x y : F) : x + y = y + x` (Claim 25.1.18)
  - `abbrev FinitePart (F : Type u) [Procorps F] := {x : F // x ≠ infty}`
  - `@[instance_reducible] noncomputable def divisionRing (F : Type u) [Procorps F] :`
    `DivisionRing (FinitePart F)` (Thm 25.1.4)
  - `@[instance_reducible] noncomputable def field (F : Type u) [Profield F] :`
    `Field (FinitePart F)`
* `abbrev ProjExt (K : Type u) := Option K` (Ex 25.1.3)
* `def projExtAdd {K : Type u} [Add K] [Zero K] : ProjExt K → ProjExt K → ProjExt K`
  (`none, none ↦ some 0`; `none, some _ ↦ none`; `some _, none ↦ none`;
  `some a, some b ↦ some (a + b)`)
* `noncomputable def projExtMul {K : Type u} [Mul K] [Zero K] [One K] :`
  `ProjExt K → ProjExt K → ProjExt K`
  (`none, none ↦ none`; `none, some b ↦ if b = 0 then some 1 else none`;
  `some a, none ↦ if a = 0 then some 1 else none`; `some a, some b ↦ some (a * b)`)
* `@[instance_reducible] noncomputable def projExtProcorps (K : Type u) [DivisionRing K] :`
  `Procorps (ProjExt K)` (Ex 25.1.3)
* `@[instance_reducible] noncomputable def projExtProfield (K : Type u) [Field K] :`
  `Profield (ProjExt K)` (Ex 25.1.3)
* `noncomputable def procorpsEquivProjExt (F : Type u) [Procorps F] :`
  `F ≃ ProjExt (Procorps.FinitePart F)` (Thm 25.1.4)
* `procorpsEquivProjExt_add (F : Type u) [Procorps F] (x y : F) :`
  `letI := Procorps.divisionRing F; letI := projExtProcorps (Procorps.FinitePart F);`
  `procorpsEquivProjExt F (x + y) = procorpsEquivProjExt F x + procorpsEquivProjExt F y`
* `procorpsEquivProjExt_mul (F : Type u) [Procorps F] (x y : F) :`
  `letI := Procorps.divisionRing F; letI := projExtProcorps (Procorps.FinitePart F);`
  `procorpsEquivProjExt F (x * y) = procorpsEquivProjExt F x * procorpsEquivProjExt F y`
* `noncomputable def proscalarEquivProjExt (hPS : IsProjectiveSpace X) :`
  `Proscalar X ≃ ProjExt (FiniteProscalar X)`
* `@[instance_reducible] def Profield.ofEquiv {α β : Type u} [Profield β] (e : α ≃ β) :`
  `Profield α`
* `@[instance_reducible] noncomputable def proscalarProfield (hPS : IsProjectiveSpace X) :`
  `Profield (Proscalar X)` (Ex 25.1.2)
* `theorem procorps_add_unique {F : Type u} (P₁ P₂ : Procorps F)`
  `(h0 : P₁.zero = P₂.zero) (h1 : P₁.one = P₂.one) (hi : P₁.infty = P₂.infty)`
  `(hmul : ∀ x y : F, x ≠ P₁.zero → x ≠ P₁.infty → y ≠ P₁.zero → y ≠ P₁.infty →`
  `  P₁.mul x y = P₂.mul x y)`
  `(hsub : ∀ x y : F, x ≠ P₁.infty → y ≠ P₁.infty →`
  `  (P₁.add x y = P₁.one ↔ P₂.add x y = P₂.one)) : P₁.add = P₂.add` (Thm 25.1.22)

---
### §25.2 Möbius Transformations of Profields (`ProjectiveAutomorphisms/Mobius.lean`)

* In `namespace Procorps` with `{F : Type u} [Procorps F]`:
  - `mul_left_cancel {a x y : F} (ha0 : a ≠ 0) (hai : a ≠ infty) (h : a * x = a * y) : x = y`
  - `mul_right_cancel {b x y : F} (hb0 : b ≠ 0) (hbi : b ≠ infty) (h : x * b = y * b) : x = y`
  - `noncomputable def mulInv (x : F) : F := Classical.choose (exists_mul_inv x)`
  - `mul_mulInv (x : F) : x * mulInv x = 1`
  - `mulInv_mul (x : F) : mulInv x * x = 1`
  - `mulInv_unique {x y : F} (h1 : x * y = 1) (h2 : y * x = 1) : y = mulInv x`
  - `mulInv_zero : mulInv (0 : F) = infty`
  - `mulInv_infty : mulInv (infty : F) = 0`
  - `mulInv_one : mulInv (1 : F) = 1`
  - `mulInv_mulInv (x : F) : mulInv (mulInv x) = x`
  - `mulInv_ne_zero {x : F} (hx : x ≠ infty) : mulInv x ≠ 0`
  - `mulInv_ne_infty {x : F} (hx : x ≠ 0) : mulInv x ≠ infty`
  - `theorem mulInv_mul_eq (x y : F) : mulInv (x * y) = mulInv y * mulInv x` (Ex 25.2.2)
  - `noncomputable def addInv (x : F) : F := Classical.choose (exists_add_inv x)`
  - `add_addInv (x : F) : x + addInv x = 0`
  - `addInv_add (x : F) : addInv x + x = 0`
  - `addInv_unique {x y : F} (h : x + y = 0) : y = addInv x`
  - `addInv_zero : addInv (0 : F) = 0`
  - `addInv_infty : addInv (infty : F) = infty`
  - `addInv_addInv (x : F) : addInv (addInv x) = x`
  - `addInv_ne_infty {x : F} (hx : x ≠ infty) : addInv x ≠ infty`
  - `addInv_ne_zero {x : F} (hx0 : x ≠ 0) : addInv x ≠ 0`
  - `mul_addInv {a x : F} (ha0 : a ≠ 0) (hai : a ≠ infty) : a * addInv x = addInv (a * x)`
  - `addInv_mul {a x : F} (ha0 : a ≠ 0) (hai : a ≠ infty) : addInv x * a = addInv (x * a)`
* With `{F : Type u} [Profield F]`:
  - `noncomputable def mobiusFun (a b c : F) (inv : Bool) (x : F) : F :=`
    `a * (if inv then Procorps.mulInv (x + b) else x + b) + c` (Def 25.2.1)
  - `def IsMobius (μ : F → F) : Prop :=`
    `∃ (a b c : F) (inv : Bool), a ≠ 0 ∧ a ≠ Procorps.infty ∧ b ≠ Procorps.infty ∧`
    `  c ≠ Procorps.infty ∧ ∀ x : F, μ x = mobiusFun a b c inv x` (Def 25.2.1)
  - `isMobius_id : IsMobius (id : F → F)`
  - `mobiusFun_left_inv {a b c : F} (ha0 : a ≠ 0) (hai : a ≠ Procorps.infty)`
    `(hb : b ≠ Procorps.infty) (hc : c ≠ Procorps.infty) (inv : Bool) (x : F) :`
    `mobiusFun (if inv then a else Procorps.mulInv a) (Procorps.addInv c)`
    `  (Procorps.addInv b) inv (mobiusFun a b c inv x) = x`
  - `mobiusFun_right_inv {a b c : F} (ha0 : a ≠ 0) (hai : a ≠ Procorps.infty)`
    `(hb : b ≠ Procorps.infty) (hc : c ≠ Procorps.infty) (inv : Bool) (y : F) :`
    `mobiusFun a b c inv (mobiusFun (if inv then a else Procorps.mulInv a)`
    `  (Procorps.addInv c) (Procorps.addInv b) inv y) = y`
  - `noncomputable def IsMobius.toPerm {μ : F → F} (hμ : IsMobius μ) : Equiv.Perm F`
  - `IsMobius.bijective {μ : F → F} (hμ : IsMobius μ) : Function.Bijective μ`
  - `IsMobius.inv_perm {μ : Equiv.Perm F} (hμ : IsMobius (μ : F → F)) :`
    `IsMobius ((μ⁻¹ : Equiv.Perm F) : F → F)`
  - `IsMobius.comp {μ η : F → F} (hμ : IsMobius μ) (hη : IsMobius η) : IsMobius (μ ∘ η)`
  - `def mobiusSubgroup (F : Type u) [Profield F] : Subgroup (Equiv.Perm F)`
    (`carrier := {μ | IsMobius (μ : F → F)}`) (Prop 25.2.3)
  - `theorem isMobius_eq_of_eq_zero_one_infty {μ η : F → F} (hμ : IsMobius μ) (hη : IsMobius η)`
    `(h0 : μ 0 = η 0) (h1 : μ 1 = η 1) (hi : μ Procorps.infty = η Procorps.infty) : μ = η`
    (Thm 25.2.4)
  - `theorem existsUnique_isMobius_zero_one_infty {z u i : F}`
    `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :`
    `∃! μ : F → F, IsMobius μ ∧ μ 0 = z ∧ μ 1 = u ∧ μ Procorps.infty = i` (Thm 25.2.5)

---
### §25.3 Coordinate Charts on Lines in Pappian Projective Spaces
(`ProjectiveAutomorphisms/Charts.lean`)

* `noncomputable def projCoordChart (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{L : Set X} (hL : IsLine L) {z u i : X} (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L)`
  `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) : L ≃ Proscalar X` (§25.3)
* `projCoordChart_val ... (x : L) :`
  `(projCoordChart hPS hPap hL hz hu hi hzu hzi hui x).1 = proportion z x.1 u i`
* `projCoordChart_symm_mem ... (p : Proscalar X) :`
  `(z, ((projCoordChart hPS hPap hL hz hu hi hzu hzi hui).symm p).1, u, i) ∈ p.1`
* `projCoordChart_zero ... : letI := proscalarProfield hPS;`
  `projCoordChart hPS hPap hL hz hu hi hzu hzi hui ⟨z, hz⟩ = 0`
* `projCoordChart_one ... : letI := proscalarProfield hPS;`
  `projCoordChart hPS hPap hL hz hu hi hzu hzi hui ⟨u, hu⟩ = 1`
* `projCoordChart_infty ... : letI := proscalarProfield hPS;`
  `projCoordChart hPS hPap hL hz hu hi hzu hzi hui ⟨i, hi⟩ = Procorps.infty`
* `proscalarProfield_mulInv_val (hPS : IsProjectiveSpace X) (p : Proscalar X) :`
  `letI := proscalarProfield hPS; (Procorps.mulInv p).1 = proportionInv p.1`
* `theorem projCoordChart_trans_same_infty (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{L : Set X} (hL : IsLine L) {z u o e i : X}`
  `(hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ L) (he : e ∈ L) (hi : i ∈ L)`
  `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoi : o ≠ i) (hei : e ≠ i) :`
  `letI := proscalarProfield hPS;`
  `let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui;`
  `let φoei := projCoordChart hPS hPap hL ho he hi hoe hoi hei;`
  `(∀ p : Proscalar X, φzui (φoei.symm p) =`
  `  p * (φzui ⟨e, he⟩ + Procorps.addInv (φzui ⟨o, ho⟩)) + φzui ⟨o, ho⟩) ∧`
  `IsMobius (fun p : Proscalar X => φzui (φoei.symm p))` (Lem 25.3.1)
* `theorem projCoordChart_trans_inv (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{L : Set X} (hL : IsLine L) {z u i : X}`
  `(hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :`
  `letI := proscalarProfield hPS;`
  `let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui;`
  `let φiuz := projCoordChart hPS hPap hL hi hu hz hui.symm hzi.symm hzu.symm;`
  `(∀ p : Proscalar X, φzui (φiuz.symm p) = Procorps.mulInv p) ∧`
  `IsMobius (fun p : Proscalar X => φzui (φiuz.symm p))` (Lem 25.3.2)
* `theorem isMobius_projCoordChart_trans (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{L : Set X} (hL : IsLine L) {z u i o e j : X}`
  `(hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (ho : o ∈ L) (he : e ∈ L) (hj : j ∈ L)`
  `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoj : o ≠ j) (hej : e ≠ j) :`
  `letI := proscalarProfield hPS;`
  `let φzui := projCoordChart hPS hPap hL hz hu hi hzu hzi hui;`
  `let φoej := projCoordChart hPS hPap hL ho he hj hoe hoj hej;`
  `IsMobius (fun p : Proscalar X => φoej (φzui.symm p))` (Thm 25.3.3)
* `theorem isLineProjectivity_iff_projCoordChart_eq_id (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (F : L ≃ Λ)`
  `{z u i : X} (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L)`
  `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) :`
  `IsLineProjectivity (equivGraph F) ↔ ∀ p : Proscalar X, φoej (F (φzui.symm p)) = p`
  (where `o, e, j` are the images of `z, u, i` under `F`) (Lem 25.3.4)
* `lemma isMobius_projCoordChart_of_isLineProjectivity (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (F : L ≃ Λ)`
  `(hF : IsLineProjectivity (equivGraph F)) {z u i o e j : X}`
  `(hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L) (ho : o ∈ Λ) (he : e ∈ Λ) (hj : j ∈ Λ)`
  `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoj : o ≠ j) (hej : e ≠ j) :`
  `letI := proscalarProfield hPS; IsMobius (fun p : Proscalar X => φoej (F (φzui.symm p)))`
  (Lem 25.3.6)
* `theorem isLineProjectivity_iff_projCoordChart_isMobius (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)`
  `{z u i o e j : X} (hz : z ∈ L) (hu : u ∈ L) (hi : i ∈ L)`
  `(ho : o ∈ Λ) (he : e ∈ Λ) (hj : j ∈ Λ)`
  `(hzu : z ≠ u) (hzi : z ≠ i) (hui : u ≠ i) (hoe : o ≠ e) (hoj : o ≠ j) (hej : e ≠ j)`
  `(F : L → Λ) : letI := proscalarProfield hPS;`
  `(∃ eF : L ≃ Λ, (∀ x : L, eF x = F x) ∧ IsLineProjectivity (equivGraph eF)) ↔`
  `  IsMobius (fun p : Proscalar X => φoej (F (φzui.symm p)))` (Thm 25.3.5)

---
### §25.4 Projectivities, Proportionalities, and Proscalarities
(`ProjectiveAutomorphisms/Projectivities.lean`)

* `structure ProcorpsEquiv (F : Type u) (G : Type v) [Procorps F] [Procorps G] extends F ≃ G`
  Fields: `map_add'`, `map_mul'`, `map_zero'`, `map_one'`, `map_infty'`
* `abbrev ProcorpsAut (F : Type u) [Procorps F] := ProcorpsEquiv F F` (with `Group` instance)
* `ProcorpsEquiv.ext`, `map_add`, `map_mul`, `map_zero`, `map_one`, `map_infty`,
  `refl`, `symm`, `trans`, `one_apply`, `mul_apply`, `inv_apply`
* `LinerEquiv.isCentralProjWith_relConj`, `isLinePerspectivity_relConj`,
  `inLineProjMonoid_relConj`, `isLineProjectivity_relConj`, `isCollinearTriple_map`,
  `isProjQuad_map`, `projEquiv_map`, `isPappianQuad_map`
* `def IsProjectivity (A : LinerEquiv X X) : Prop :=`
  `∀ L : Set X, IsLine L → IsLineProjectivity (equivRestrict A L)` (Def 25.4.1 (1), Def 25.4.4)
* `def IsProportionality (A : LinerEquiv X X) : Prop :=`
  `∀ z v u i : X, IsProjQuad z v u i → ProjEquiv (A z) (A v) (A u) (A i) z v u i`
  (Def 25.4.1 (2))
* `def IsProscalarity (A : LinerEquiv X X) : Prop :=`
  `∀ z v u i : X, IsPappianQuad z v u i → ProjEquiv (A z) (A v) (A u) (A i) z v u i`
  (Def 25.4.1 (3))
* `theorem IsProjectivity.isProportionality {A : LinerEquiv X X} (hA : IsProjectivity A) :`
  `IsProportionality A` (Prop 25.4.2 (1))
* `theorem IsProportionality.isProscalarity {A : LinerEquiv X X} (hA : IsProportionality A) :`
  `IsProscalarity A` (Prop 25.4.2 (2))
* `theorem isProjectivity_tfae_of_isPappian (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `(A : LinerEquiv X X) : List.TFAE [...]` (Thm 25.4.3, 1-based):
  1. `IsProjectivity A`
  2. `IsProportionality A`
  3. `IsProscalarity A`
* `def projSubgroup (hPS : IsProjectiveSpace X) : Subgroup (LinerEquiv X X)`
  (`carrier := {A | IsProjectivity A}`) (Cor 25.4.5)
* `projSubgroup_normal (hPS : IsProjectiveSpace X) : (projSubgroup hPS).Normal`
* `def projPSubgroup (hPS : IsProjectiveSpace X) : Subgroup (LinerEquiv X X)`
  (`carrier := {A | IsProportionality A}`) (Cor 25.4.5)
* `projPSubgroup_normal (hPS : IsProjectiveSpace X) : (projPSubgroup hPS).Normal`
* `def projSSubgroup (hPS : IsProjectiveSpace X) : Subgroup (LinerEquiv X X)`
  (`carrier := {A | IsProscalarity A}`) (Cor 25.4.5)
* `projSSubgroup_normal (hPS : IsProjectiveSpace X) : (projSSubgroup hPS).Normal`
* `theorem projSubgroup_le_and_eq (hPS : IsProjectiveSpace X) :`
  `projSubgroup hPS ≤ projPSubgroup hPS ∧ projPSubgroup hPS ≤ projSSubgroup hPS ∧`
  `  (IsPappian X → projSubgroup hPS = projPSubgroup hPS ∧ projPSubgroup hPS = projSSubgroup hPS)`
  (Cor 25.4.5)
* `def quadConj (e : LinerEquiv X Y) (p : Set (X × X × X × X)) : Set (Y × Y × Y × Y) :=`
  `{q | (e.symm q.1, e.symm q.2.1, e.symm q.2.2.1, e.symm q.2.2.2) ∈ p}`
* `quadConj_proportion (e : LinerEquiv X Y) {z v u i : X} :`
  `quadConj e (proportion z v u i) = proportion (e z) (e v) (e u) (e i)`
* `noncomputable def LinerEquiv.mapProscalarEquiv (hPSX : IsProjectiveSpace X)`
  `(hPSY : IsProjectiveSpace Y) (e : LinerEquiv X Y) :`
  `letI := proscalarProfield hPSX; letI := proscalarProfield hPSY;`
  `ProcorpsEquiv (Proscalar X) (Proscalar Y)` (§25.4)
* `LinerEquiv.mapProscalarEquiv_apply (hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)`
  `(e : LinerEquiv X Y) (p : Proscalar X) :`
  `(e.mapProscalarEquiv hPSX hPSY p).1 = quadConj e p.1`
* `noncomputable def proscalarAutHom (hPS : IsProjectiveSpace X) :`
  `letI := proscalarProfield hPS; LinerEquiv X X →* ProcorpsAut (Proscalar X)` (Prop 25.4.7)
* `theorem proscalarAutHom_ker (hPS : IsProjectiveSpace X) :`
  `letI := proscalarProfield hPS; (proscalarAutHom hPS).ker = projSSubgroup hPS` (Prop 25.4.7)

---
### §25.5 Projective Repers and Frames in Pappian Projective Spaces
(`ProjectiveAutomorphisms/Repers.lean`)

* `theorem eq_one_iff_fix_reper_of_isProjectivity (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `(r : ProjectiveReper X) {A : LinerEquiv X X} (hA : IsProjectivity A) :`
  `A = 1 ↔ ∀ x ∈ r.dom ∪ r.rng, A x = x` (Lem 25.5.1)
* `theorem linerEquiv_eq_iff_mapProscalarEquiv_and_eq_on_reper`
  `(hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y) (hPap : IsPappian X)`
  `(r : ProjectiveReper X) (A B : LinerEquiv X Y) :`
  `A = B ↔ A.mapProscalarEquiv hPSX hPSY = B.mapProscalarEquiv hPSX hPSY ∧`
  `  ∀ x ∈ r.dom ∪ r.rng, A x = B x` (Cor 25.5.2)
* `theorem existsUnique_linerEquiv_of_reper_equiv_pappian`
  `(hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)`
  `(hPapX : IsPappian X) (hPapY : IsPappian Y)`
  `(r : ProjectiveReper X) (r' : ProjectiveReper Y)`
  `(I : letI := proscalarProfield hPSX; letI := proscalarProfield hPSY;`
  `  ProcorpsEquiv (Proscalar X) (Proscalar Y))`
  `(ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set Y))`
  `(hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)`
  `(hψ_comm : ∀ x : r.dom, (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =`
  `  r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :`
  `∃! Φ : LinerEquiv X Y, (∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1) ∧`
  `  Φ.mapProscalarEquiv hPSX hPSY = I` (Thm 25.5.3)
* `theorem existsUnique_projectivity_of_reper_equiv (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) (r r' : ProjectiveReper X)`
  `(ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X))`
  `(hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom)`
  `(hψ_comm : ∀ x : r.dom, (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 =`
  `  r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩) :`
  `∃! Φ : LinerEquiv X X, IsProjectivity Φ ∧ ∀ x : (r.dom ∪ r.rng : Set X), Φ x.1 = (ψ x).1`
  (Cor 25.5.4)
* `theorem eq_one_iff_fix_frame_of_isProjectivity (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{M : Set X} (hM : IsProjectiveFrame M) {A : LinerEquiv X X} (hA : IsProjectivity A) :`
  `A = 1 ↔ ∀ x ∈ M, A x = x` (Lem 25.5.5)
* `theorem existsUnique_linerEquiv_of_frame_equiv_pappian`
  `(hPSX : IsProjectiveSpace X) (hPSY : IsProjectiveSpace Y)`
  `(hPapX : IsPappian X) (hPapY : IsPappian Y)`
  `{M : Set X} {M' : Set Y} (hM : IsProjectiveFrame M) (hM' : IsProjectiveFrame M')`
  `(I : letI := proscalarProfield hPSX; letI := proscalarProfield hPSY;`
  `  ProcorpsEquiv (Proscalar X) (Proscalar Y)) (φ : M ≃ M') :`
  `∃! Φ : LinerEquiv X Y, (∀ x : M, Φ x.1 = (φ x).1) ∧ Φ.mapProscalarEquiv hPSX hPSY = I`
  (Thm 25.5.6)
* `theorem existsUnique_projectivity_of_frame_equiv (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {M M' : Set X} (hM : IsProjectiveFrame M) (hM' : IsProjectiveFrame M')`
  `(φ : M ≃ M') : ∃! Φ : LinerEquiv X X, IsProjectivity Φ ∧ ∀ x : M, Φ x.1 = (φ x).1`
  (Cor 25.5.7)

---
### §25.6 The Automorphism Groups of Pappian Projective Spaces
(`ProjectiveAutomorphisms/AutGroup.lean`)

* `def autReperSubgroup (r : ProjectiveReper X) : Subgroup (LinerEquiv X X)`
  (`carrier := {A | ∀ x ∈ r.dom ∪ r.rng, A x = x}`) (Thm 25.6.1)
* `theorem autReperSubgroup_inf_projSubgroup (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `(r : ProjectiveReper X) : autReperSubgroup r ⊓ projSubgroup hPS = ⊥` (Thm 25.6.1)
* `theorem aut_eq_projSubgroup_mul_autReperSubgroup (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) (r : ProjectiveReper X) (A : LinerEquiv X X) :`
  `∃ B ∈ projSubgroup hPS, ∃ C ∈ autReperSubgroup r, A = B * C` (Thm 25.6.1)
* `noncomputable def autReperSubgroupEquivProscalarAut (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) (r : ProjectiveReper X) :`
  `letI := proscalarProfield hPS; autReperSubgroup r ≃* ProcorpsAut (Proscalar X)` (Thm 25.6.1)
* `noncomputable def projAutConjAction (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `(r : ProjectiveReper X) :`
  `letI := proscalarProfield hPS; ProcorpsAut (Proscalar X) →* MulAut (projSubgroup hPS)`
  (Cor 25.6.2)
* `noncomputable def projAutEquivSemidirectProduct (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) (r : ProjectiveReper X) :`
  `letI := proscalarProfield hPS;`
  `SemidirectProduct (projSubgroup hPS) (ProcorpsAut (Proscalar X))`
  `  (projAutConjAction hPS hPap r) ≃* LinerEquiv X X` (Cor 25.6.2)

---
### §25.7 Automorphisms of Finite Pappian Projective Spaces
(`ProjectiveAutomorphisms/FiniteAut.lean`)

* `theorem finite_proscalar_and_hasProjectiveOrder [Finite X] (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) : Finite (FiniteProscalar X) ∧ 2 ≤ Nat.card (FiniteProscalar X) ∧`
  `  HasProjectiveOrder X (Nat.card (FiniteProscalar X))`
* `theorem card_projSubgroup_finite_pappian [Finite X] (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {r : ℕ} (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u})) :`
  `let l := Nat.card (FiniteProscalar X);`
  `(l - 1) * Nat.card (projSubgroup hPS) = ∏ k ∈ Finset.range r, (l ^ r - l ^ k)` (Thm 25.7.1)
* `noncomputable def procorpsAutEquivFiniteRingAut (hPS : IsProjectiveSpace X) :`
  `letI := proscalarProfield hPS; letI := proscalarField hPS;`
  `ProcorpsAut (Proscalar X) ≃* RingAut (FiniteProscalar X)`
* `theorem card_aut_finite_pappian [Finite X] (hPS : IsProjectiveSpace X) (hPap : IsPappian X)`
  `{r : ℕ} (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u})) :`
  `let l := Nat.card (FiniteProscalar X);`
  `∃ p n : ℕ, p.Prime ∧ l = p ^ n ∧`
  `  (l - 1) * Nat.card (LinerEquiv X X) = n * ∏ k ∈ Finset.range r, (l ^ r - l ^ k)` (Thm 25.7.2)

---
### §25.8 Automorphisms of Finite Desarguesian Proaffine Spaces
(`ProjectiveAutomorphisms/ProaffineAut.lean`)

* `def stabAut {Y : Type u} [Liner Y] (B : Set Y) : Subgroup (LinerEquiv Y Y)`
  (`carrier := {A | A '' B = B}`) (§25.8)
* `def stabProj {Y : Type u} [Liner Y] (hPS : IsProjectiveSpace Y) (B : Set Y) :`
  `Subgroup (LinerEquiv Y Y) := projSubgroup hPS ⊓ stabAut B` (§25.8)
* `theorem card_proj_stabilizer_flat_finite_pappian {Y : Type u} [Liner Y] [Finite Y]`
  `(hPS : IsProjectiveSpace Y) (hPap : IsPappian Y) {B : Set Y} (hB : IsFlat B)`
  `(hBne : B ≠ Set.univ) {r b : ℕ} (hrank : rank (Set.univ : Set Y) = (r : Cardinal.{u}))`
  `(hrankB : rank B = (b : Cardinal.{u})) :`
  `let l := Nat.card (FiniteProscalar Y);`
  `(l - 1) * Nat.card (stabProj hPS B) =`
  `  (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) * (∏ k ∈ Finset.Ico b r, (l ^ r - l ^ k))` (§25.8)
* `theorem card_aut_stabilizer_flat_finite_pappian {Y : Type u} [Liner Y] [Finite Y]`
  `(hPS : IsProjectiveSpace Y) (hPap : IsPappian Y) {B : Set Y} (hB : IsFlat B)`
  `(hBne : B ≠ Set.univ) {r b : ℕ} (hrank : rank (Set.univ : Set Y) = (r : Cardinal.{u}))`
  `(hrankB : rank B = (b : Cardinal.{u})) :`
  `let l := Nat.card (FiniteProscalar Y);`
  `∃ p n : ℕ, p.Prime ∧ l = p ^ n ∧`
  `  (l - 1) * Nat.card (stabAut B) = n * (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) *`
  `    (∏ k ∈ Finset.Ico b r, (l ^ r - l ^ k))` (§25.8)
* `theorem card_aut_finite_desarguesian_proaffine [Finite X]`
  `(h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X) (hDes : IsDesarguesian X)`
  `{r b : ℕ} (h3r : 3 ≤ r) (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u}))`
  `(hCR : IsCompletelyRegular X :=`
  `  isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg)`
  `(hrankB : letI := spreadCompletionLiner hCR.1;`
  `  rank (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) =`
  `    (b : Cardinal.{u})) :`
  `letI := spreadCompletionLiner hCR.1;`
  `let l := Nat.card (FiniteProscalar (SpreadCompletion X));`
  `∃ p n : ℕ, p.Prime ∧ l = p ^ n ∧`
  `  (l - 1) * Nat.card (LinerEquiv X X) = n * (∏ k ∈ Finset.range b, (l ^ b - l ^ k)) *`
  `    (∏ k ∈ Finset.Ico b r, (l ^ r - l ^ k))` (Thm 25.8.1)
-/
