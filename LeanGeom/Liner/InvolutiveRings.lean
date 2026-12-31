import LeanGeom.Liner.InvolutiveRings.Basic
import LeanGeom.Liner.InvolutiveRings.CayleyDickson
import LeanGeom.Liner.InvolutiveRings.Properties
import LeanGeom.Liner.InvolutiveRings.Classification
import LeanGeom.Liner.InvolutiveRings.RationalFunctions
import LeanGeom.Liner.InvolutiveRings.Skornyakov
import LeanGeom.Liner.InvolutiveRings.Orderable
import LeanGeom.Liner.InvolutiveRings.Isotopy
import LeanGeom.Liner.InvolutiveRings.CharTwo

/-!
# Involutive Rings & Cayley-Dickson Algebras (Chapter 31)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/InvolutiveRings/` covering
Chapter 31 (§§31.1–31.10): involutive rings, the Cayley-Dickson process, classification of
involutive alternative division rings (real fields, complex fields, quaternion corps, octonion
algebras), rational-function models including sedenions, the Skornyakov–Bruck–Kleinfeld theorem,
orderable alternative division rings, Schafer's isotopism theorem, and Boolean octonion algebras.

---

## §31.1–31.2 `LeanGeom.Liner.InvolutiveRings.Basic`

### Namespace `Liner`

- `structure InvolutiveRing (R : Type u) extends NARing R where` (Def 31.1.1–31.1.3)
  - `inv : R → R`
  - `inv_add : ∀ x y : R, inv (add x y) = add (inv x) (inv y)`
  - `inv_mul : ∀ x y : R, inv (mul x y) = mul (inv y) (inv x)`
  - `inv_inv : ∀ x : R, inv (inv x) = x`
  - `norm_mem_centre : ∀ x : R, mul x (inv x) ∈ toNARing.centre`
  - `trace_mem_centre : ∀ x : R, add x (inv x) ∈ toNARing.centre`

### Namespace `Liner.InvolutiveRing` (`{R : Type u}`)

- `def norm (I : InvolutiveRing R) (x : R) : R := I.mul x (I.inv x)` (Def 31.1.2)
- `def trace (I : InvolutiveRing R) (x : R) : R := I.add x (I.inv x)` (Def 31.1.2)
- `def realAxis (I : InvolutiveRing R) : Set R :=` (Def 31.1.4)
    `{x | x ∈ I.toNARing.centre ∧ I.inv x = x}`
- `lemma centre_mul_comm (A : NARing R) {z : R} (hz : z ∈ A.centre) (x : R) :`
    `A.mul z x = A.mul x z`
- `lemma centre_mul_assoc_left (A : NARing R) {z : R} (hz : z ∈ A.centre) (x y : R) :`
    `A.mul (A.mul z x) y = A.mul z (A.mul x y)`
- `lemma centre_mul_assoc_mid (A : NARing R) {z : R} (hz : z ∈ A.centre) (x y : R) :`
    `A.mul (A.mul x z) y = A.mul x (A.mul z y)`
- `lemma centre_mul_assoc_right (A : NARing R) {z : R} (hz : z ∈ A.centre) (x y : R) :`
    `A.mul (A.mul x y) z = A.mul x (A.mul y z)`
- `lemma inv_zero (I : InvolutiveRing R) : I.inv I.zero = I.zero`
- `lemma inv_one (I : InvolutiveRing R) : I.inv I.one = I.one`
- `lemma inv_neg (I : InvolutiveRing R) (x : R) :`
    `I.inv (I.toNARing.neg x) = I.toNARing.neg (I.inv x)`
- `lemma inv_sub (I : InvolutiveRing R) (x y : R) :`
    `I.inv (I.toNARing.sub x y) = I.toNARing.sub (I.inv x) (I.inv y)`
- `lemma inv_eq_sub_trace (I : InvolutiveRing R) (x : R) :`
    `I.inv x = I.toNARing.sub (I.trace x) x`
- `lemma trace_add (I : InvolutiveRing R) (x y : R) :`
    `I.trace (I.add x y) = I.add (I.trace x) (I.trace y)`
- `lemma trace_zero (I : InvolutiveRing R) : I.trace I.zero = I.zero`
- `lemma trace_neg (I : InvolutiveRing R) (x : R) :`
    `I.trace (I.toNARing.neg x) = I.toNARing.neg (I.trace x)`
- `lemma trace_sub (I : InvolutiveRing R) (x y : R) :`
    `I.trace (I.toNARing.sub x y) = I.toNARing.sub (I.trace x) (I.trace y)`
- `lemma norm_zero (I : InvolutiveRing R) : I.norm I.zero = I.zero`
- `lemma norm_one (I : InvolutiveRing R) : I.norm I.one = I.one`
- `lemma norm_neg (I : InvolutiveRing R) (x : R) : I.norm (I.toNARing.neg x) = I.norm x`
- `lemma realAxis_isSubring (I : InvolutiveRing R) : I.toNARing.IsSubring I.realAxis`
    (Prop 31.1.5)
- `lemma realAxis_isComm (I : InvolutiveRing R) :`
    `(I.toNARing.subringNARing I.realAxis_isSubring).IsComm` (Prop 31.1.5)
- `lemma realAxis_isAssoc (I : InvolutiveRing R) :`
    `(I.toNARing.subringNARing I.realAxis_isSubring).IsAssoc` (Prop 31.1.5)
- `theorem realAxis_isDivision (I : InvolutiveRing R)`
    `(hA : I.toNARing.IsAlt) (hD : I.toNARing.IsDivision) :`
    `(I.toNARing.subringNARing I.realAxis_isSubring).IsDivision` (Prop 31.1.5)
- `lemma inv_trace (I : InvolutiveRing R) (x : R) : I.inv (I.trace x) = I.trace x`
    (Prop 31.1.6)
- `lemma trace_inv (I : InvolutiveRing R) (x : R) : I.trace (I.inv x) = I.trace x`
    (Prop 31.1.6)
- `lemma trace_mem_realAxis (I : InvolutiveRing R) (x : R) : I.trace x ∈ I.realAxis`
    (Prop 31.1.6)
- `lemma norm_inv (I : InvolutiveRing R) (x : R) : I.norm (I.inv x) = I.norm x`
    (Prop 31.1.6)
- `lemma inv_norm (I : InvolutiveRing R) (x : R) : I.inv (I.norm x) = I.norm x`
    (Prop 31.1.6)
- `lemma norm_mem_realAxis (I : InvolutiveRing R) (x : R) : I.norm x ∈ I.realAxis`
    (Prop 31.1.6)
- `theorem cor_31_1_7 (I : InvolutiveRing R) (a b c : R) :` (Cor 31.1.7)
    `I.add (I.mul a (I.mul (I.inv b) c)) (I.mul (I.mul b (I.inv a)) c) =`
    `I.add (I.mul (I.inv a) (I.mul b c)) (I.mul (I.mul (I.inv b) a) c)`
- `theorem trace_mul_comm (I : InvolutiveRing R) (x y : R) :` (Prop 31.1.8)
    `I.trace (I.mul x y) = I.trace (I.mul y x)`
- `lemma mul_self_eq (I : InvolutiveRing R) (x : R) :`
    `I.mul x x = I.toNARing.sub (I.mul x (I.trace x)) (I.norm x)`
- `def adjSubring (I : InvolutiveRing R) (Z : Set R) (x : R) : Set R :=`
    `{r | ∃ a ∈ Z, ∃ b ∈ Z, r = I.add a (I.mul x b)}`
- `lemma adjSubring_isSubring (I : InvolutiveRing R) {Z : Set R}`
    `(hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre)`
    `(hRZ : I.realAxis ⊆ Z) (x : R) :`
    `I.toNARing.IsSubring (I.adjSubring Z x)` (Prop 31.1.9)
- `lemma adjSubring_isComm (I : InvolutiveRing R) {Z : Set R}`
    `(hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre)`
    `(hRZ : I.realAxis ⊆ Z) (x : R) :`
    `(I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsComm` (Prop 31.1.9)
- `lemma mul_self_mul_eq (I : InvolutiveRing R) (x : R) :`
    `I.mul (I.mul x x) x = I.mul x (I.mul x x)`
- `lemma adjSubring_isAssoc (I : InvolutiveRing R) {Z : Set R}`
    `(hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre)`
    `(hRZ : I.realAxis ⊆ Z) (x : R) :`
    `(I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsAssoc` (Prop 31.1.9)
- `theorem isNatAssoc (I : InvolutiveRing R) : I.toNARing.IsNatAssoc` (Prop 31.1.9)
- `theorem adjSubring_isDivision_and_isIntAssoc (I : InvolutiveRing R) {Z : Set R}`
    `(hZ : I.toNARing.IsSubring Z) (hZC : Z ⊆ I.toNARing.centre) (hRZ : I.realAxis ⊆ Z)`
    `(hNinv : ∀ y : R, y ≠ I.zero → ∃ u ∈ Z, I.mul u (I.norm y) = I.one) :` (Prop 31.1.9)
    `(∀ x : R, (I.toNARing.subringNARing (I.adjSubring_isSubring hZ hZC hRZ x)).IsDivision) ∧`
    `I.toNARing.IsInvertible ∧ I.toNARing.IsIntAssoc ∧`
    `(∀ x u : R, u ∈ Z → I.mul u (I.norm x) = I.one →`
    `  I.mul (I.mul u (I.inv x)) x = I.one ∧ I.mul x (I.mul u (I.inv x)) = I.one)`
- `def IsIso {S : Type v} (I : InvolutiveRing R) (J : InvolutiveRing S) : Prop :=` (Def 31.1.10)
    `∃ F : R ≃ S,`
    `  (∀ x y : R, F (I.add x y) = J.add (F x) (F y)) ∧`
    `  (∀ x y : R, F (I.mul x y) = J.mul (F x) (F y)) ∧`
    `  (∀ x : R, F (I.inv x) = J.inv (F x))`
- `def IsBoolean (I : InvolutiveRing R) : Prop := ∀ x : R, I.add x x = I.zero` (Def 31.2.1)
- `def HasTrivialInv (I : InvolutiveRing R) : Prop := ∀ x : R, I.inv x = x` (Def 31.2.1)
- `lemma isBoolean_iff_one_add_one (I : InvolutiveRing R) :` (Ex 31.2.2)
    `I.IsBoolean ↔ I.add I.one I.one = I.zero`
- `def IsAnisotropic (I : InvolutiveRing R) : Prop :=` (Def 31.2.3)
    `∀ x : R, x ≠ I.zero → I.norm x ≠ I.zero`
- `lemma isAnisotropic_of_hasNoZeroDivisors (I : InvolutiveRing R)`
    `(hNZD : I.toNARing.HasNoZeroDivisors) : I.IsAnisotropic` (Prop 31.2.4)
- `def IsInvolutiveAlgebra (I : InvolutiveRing R) : Prop :=` (Def 31.2.5)
    `(I.toNARing.subringNARing I.realAxis_isSubring).IsDivision`
- `lemma isInvolutiveAlgebra_of_isAlt_isDivision (I : InvolutiveRing R)`
    `(hA : I.toNARing.IsAlt) (hD : I.toNARing.IsDivision) : I.IsInvolutiveAlgebra` (Cor 31.2.6)
- `theorem isInvertible_and_isIntAssoc_of_isAnisotropic (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) (hAniso : I.IsAnisotropic) :` (Prop 31.2.7)
    `I.toNARing.IsInvertible ∧ I.toNARing.IsIntAssoc`
- `noncomputable def realAxisField (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) :`
    `Field I.realAxis :=`
    `{ ‹DivisionRing I.realAxis› with mul_comm := fun a b => I.realAxis_isComm a b }`
    (where `DivisionRing I.realAxis` is
    `(I.toNARing.subringNARing I.realAxis_isSubring).toDivisionRing I.realAxis_isAssoc hAlg`)
- `noncomputable def realAxisModule (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) :`
    `@Module I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid`
    (with `smul := fun r x => I.mul r.1 x`)
- `def IsFiniteDim (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) : Prop :=` (Def 31.2.8)
    `@Module.Finite I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg)`
- `theorem isDivision_iff_hasNoZeroDivisors_of_isFiniteDim (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) (hFD : I.IsFiniteDim hAlg) :` (Prop 31.2.9)
    `I.toNARing.IsDivision ↔ I.toNARing.HasNoZeroDivisors`
- `def IsNormMult (I : InvolutiveRing R) : Prop :=` (Def 31.2.10)
    `∀ x y : R, I.norm (I.mul x y) = I.mul (I.norm x) (I.norm y)`
- `theorem isNormMult_of_isAlt (I : InvolutiveRing R) (hA : I.toNARing.IsAlt) : I.IsNormMult`
    (Prop 31.2.11)
- `theorem isNormMult_iff_isReversive (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) (hNZD : I.toNARing.HasNoZeroDivisors) :` (Prop 31.2.12)
    `I.IsNormMult ↔ I.toNARing.IsReversive`
- `def normImage (I : InvolutiveRing R) : Set R := {r | ∃ x : R, I.norm x = r}` (§31.2)
- `def pmNormImage (I : InvolutiveRing R) : Set R :=` (§31.2)
    `{r | ∃ x : R, r = I.norm x ∨ r = I.toNARing.neg (I.norm x)}`
- `def normDivImage (I : InvolutiveRing R) : Set R :=` (§31.2)
    `{z | ∃ a ∈ I.normImage, a ≠ I.zero ∧ I.mul a z ∈ I.normImage}`
- `lemma normImage_subset_normDivImage (I : InvolutiveRing R) : I.normImage ⊆ I.normDivImage`
- `lemma normImage_eq_normDivImage (I : InvolutiveRing R)`
    `(hInv : I.toNARing.IsInvertible) (hNM : I.IsNormMult) :` (Lem 31.2.14)
    `I.normImage = I.normDivImage`
- `lemma flexible_assoc_add_swap (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible)`
    `(x y z : R) : I.add (I.toNARing.assoc x y z) (I.toNARing.assoc z y x) = I.zero`
    (Prop 31.2.15 (1))
- `lemma flexible_trace_assoc (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible)`
    `(x y z : R) : I.trace (I.toNARing.assoc x y z) = I.zero` (Prop 31.2.15 (2))
- `lemma flexible_sq_comm (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y : R) :`
    `I.toNARing.sub (I.mul x (I.mul x y)) (I.mul (I.mul y x) x) =`
    `I.mul (I.trace x) (I.toNARing.comm x y)` (Prop 31.2.15 (3))
- `lemma flexible_mul_inv (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y : R) :`
    `I.mul (I.mul y x) (I.inv x) = I.mul x (I.mul (I.inv x) y)` (Prop 31.2.15 (4))
- `lemma flexible_five (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) (x y z : R) :`
    `I.add (I.mul (I.mul x y) (I.inv z)) (I.mul x (I.mul z (I.inv y))) =`
    `I.add (I.mul (I.mul y (I.inv z)) x) (I.mul z (I.mul (I.inv y) x))` (Prop 31.2.15 (5))

---

## §31.3 `LeanGeom.Liner.InvolutiveRings.CayleyDickson`

### Namespace `Liner.InvolutiveRing` (`{R : Type u}`)

- `def cdNARing (I : InvolutiveRing R) (z : R) : NARing (R × R)`
    with `add p q := (I.add p.1 q.1, I.add p.2 q.2)`,
    `mul p q := (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2))),`
    `I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2))`,
    `zero := (I.zero, I.zero)`, `one := (I.one, I.zero)`
- `lemma realAxis_fst_mem_cd_centre (I : InvolutiveRing R) {z c : R} (hc : c ∈ I.realAxis) :`
    `(c, I.zero) ∈ (I.cdNARing z).centre`
- `noncomputable def cd (I : InvolutiveRing R) (z : R) (hz : z ∈ I.realAxis) :` (Thm 31.3.1)
    `InvolutiveRing (R × R)`
    with `toNARing := I.cdNARing z`, `inv p := (I.inv p.1, I.toNARing.neg p.2)`
- `lemma cd_norm (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) (p : R × R) :`
    `(I.cd z hz).norm p = (I.toNARing.sub (I.norm p.1) (I.mul z (I.norm p.2)), I.zero)`
- `lemma cd_trace (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) (p : R × R) :`
    `(I.cd z hz).trace p = (I.trace p.1, I.zero)`
- `def cdRealSecond (I : InvolutiveRing R) (z : R) : Set R :=` (Thm 31.3.1, `S(R)`)
    `{y | I.add y y = I.zero ∧ (∀ a : R, I.mul (I.inv a) y = I.mul a y) ∧`
    `  (∀ a b : R, I.mul a (I.mul b y) = I.mul (I.mul a b) y) ∧`
    `  (∀ a : R, I.mul z (I.mul a y) = I.mul z (I.mul (I.inv y) a))}`
- `lemma cd_realAxis_subset (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).realAxis ⊆ I.realAxis ×ˢ I.cdRealSecond z` (Claim 31.3.2)
- `lemma cdRealSecond_assoc (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)`
    `{y : R} (hy : y ∈ I.cdRealSecond z) (a b : R) :` (Claim 31.3.3)
    `I.mul z (I.mul (I.mul y a) b) = I.mul z (I.mul y (I.mul a b)) ∧`
    `I.mul z (I.mul y (I.mul a b)) = I.mul z (I.mul a (I.mul y b)) ∧`
    `I.mul z (I.mul a (I.mul y b)) = I.mul z (I.mul (I.mul a y) b)`
- `lemma subset_cd_realAxis (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `I.realAxis ×ˢ I.cdRealSecond z ⊆ (I.cd z hz).realAxis` (Claim 31.3.4)
- `theorem cd_realAxis_eq (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :` (Thm 31.3.1)
    `(I.cd z hz).realAxis = I.realAxis ×ˢ I.cdRealSecond z`
- `lemma mem_realAxis_iff_of_mem_cdRealSecond (I : InvolutiveRing R) {z y : R}`
    `(hy : y ∈ I.cdRealSecond z) :` (Claim 31.3.5)
    `y ∈ I.realAxis ↔ ∀ a : R, I.mul (I.inv y) a = I.mul a y`
- `lemma cdRealSecond_subset_realAxis (I : InvolutiveRing R) {z : R}`
    `(hz0 : ¬ I.toNARing.IsZeroDivisor z) : I.cdRealSecond z ⊆ I.realAxis` (Claim 31.3.6)
- `theorem cdRealSecond_eq (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)`
    `(hcond : I.toNARing.HasNoZeroDivisors ∨`
    `  (z ≠ I.zero ∧ ∀ r ∈ I.realAxis, I.toNARing.IsZeroDivisor r → r = I.zero)) :`
    `(I.IsBoolean ∧ I.HasTrivialInv → I.cdRealSecond z = I.realAxis) ∧`
    `(¬ (I.IsBoolean ∧ I.HasTrivialInv) → I.cdRealSecond z = {I.zero})` (Claim 31.3.7)
- `theorem cd_embed_in_alt {S : Type u} (A : NARing S) (hAlt : A.IsAlt)`
    `{R : Set S} (hR : A.IsSubring R) (I : InvolutiveRing R)`
    `(hI : I.toNARing = A.subringNARing hR) {s : S} (hs_inv : A.IsInvertibleElem s)`
    `(hzR : A.mul s s ∈ R) (hzN : (⟨A.mul s s, hzR⟩ : R) ∈ I.toNARing.nucleus)`
    `(hconj : ∀ x : R, A.mul x.1 s = A.mul s (I.inv x).1)`
    `(hdisj : ∀ x y : R, A.add x.1 (A.mul s y.1) = A.zero → x.1 = A.zero ∧ y.1 = A.zero) :`
    `let z : R := ⟨A.mul s s, hzR⟩`
    `∃ hz : z ∈ I.realAxis,`
    `  (∀ x y : R, A.mul x.1 (A.mul s y.1) = A.mul s (I.mul (I.inv x) y).1) ∧`
    `  (∀ x y : R, A.mul (A.mul s x.1) y.1 = A.mul s (I.mul y x).1) ∧`
    `  (∀ x y : R, A.mul (A.mul s x.1) (A.mul s y.1) =`
    `    A.mul (A.mul s s) (I.mul y (I.inv x)).1) ∧`
    `  ∃ (hSR : A.IsSubring {w | ∃ x y : R, w = A.add x.1 (A.mul s y.1)})`
    `    (F : (R × R) ≃ {w | ∃ x y : R, w = A.add x.1 (A.mul s y.1)}),`
    `  (∀ p q, F ((I.cd z hz).add p q) = (A.subringNARing hSR).add (F p) (F q)) ∧`
    `  (∀ p q, F ((I.cd z hz).mul p q) = (A.subringNARing hSR).mul (F p) (F q)) ∧`
    `  (∀ x y : R, (F (x, y)).1 = A.add x.1 (A.mul s y.1))` (Prop 31.3.8)

---

## §31.4 `LeanGeom.Liner.InvolutiveRings.Properties`

### Namespace `Liner.InvolutiveRing` (`{R : Type u}`)

- `lemma cd_flexible_fst (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) {z : R}`
    `(a α b : R) :` (Claim 31.4.2)
    `(I.cdNARing z).mul ((I.cdNARing z).mul (a, α) (b, I.zero)) (a, α) =`
    `(I.cdNARing z).mul (a, α) ((I.cdNARing z).mul (b, I.zero) (a, α))`
- `lemma cd_flexible_snd (I : InvolutiveRing R) (hF : I.toNARing.IsFlexible) {z : R}`
    `(hz : z ∈ I.realAxis) (a α β : R) :` (Claim 31.4.3)
    `(I.cdNARing z).mul ((I.cdNARing z).mul (a, α) (I.zero, β)) (a, α) =`
    `(I.cdNARing z).mul (a, α) ((I.cdNARing z).mul (I.zero, β) (a, α))`
- `theorem cd_isFlexible_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).toNARing.IsFlexible ↔ I.toNARing.IsFlexible` (Thm 31.4.1 (1))
- `theorem cd_isAlt_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).toNARing.IsAlt ↔ I.toNARing.IsAssoc` (Thm 31.4.1 (2))
- `theorem cd_isAssoc_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).toNARing.IsAssoc ↔ I.toNARing.IsAssoc ∧ I.toNARing.IsComm` (Thm 31.4.1 (3))
- `theorem cd_isComm_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).toNARing.IsComm ↔ I.HasTrivialInv` (Thm 31.4.1 (4))
- `theorem cd_isAnisotropic_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).IsAnisotropic ↔ I.IsAnisotropic ∧ z ∉ I.normDivImage` (Thm 31.4.1 (5))
- `lemma realAxis_mul_mem_cdRealSecond (I : InvolutiveRing R) {z c y : R}`
    `(hc : c ∈ I.realAxis) (hy : y ∈ I.cdRealSecond z) : I.mul c y ∈ I.cdRealSecond z`
- `lemma realAxis_not_isZeroDivisor (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `{c : R} (hc : c ∈ I.realAxis) (hc0 : c ≠ I.zero) : ¬ I.toNARing.IsZeroDivisor c`
- `theorem cd_isInvolutiveAlgebra_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `(I.cd z hz).IsInvolutiveAlgebra ↔`
    `I.IsInvolutiveAlgebra ∧`
    `  (∀ y ∈ I.cdRealSecond z, y ≠ I.zero →`
    `    I.mul z (I.norm y) ≠ I.zero ∧ I.mul z (I.norm y) ≠ I.one)` (Thm 31.4.1 (6))
- `lemma cd_isInvolutiveAlgebra_of_not_mem_realAxis_norm (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) {z : R} (hz : z ∈ I.realAxis)`
    `(hzR : ¬ ∃ x ∈ I.realAxis, I.norm x = z) : (I.cd z hz).IsInvolutiveAlgebra` (Claim 31.4.6)
- `theorem cd_isInvertible_and_isIntAssoc (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) (hAniso : I.IsAnisotropic) {z : R} (hz : z ∈ I.realAxis)`
    `(hzdiv : z ∉ I.normDivImage) :` (Thm 31.4.1 (7))
    `(I.cd z hz).IsInvolutiveAlgebra ∧ (I.cd z hz).IsAnisotropic ∧`
    `(I.cd z hz).toNARing.IsInvertible ∧ (I.cd z hz).toNARing.IsIntAssoc`
- `theorem cd_isAlt_and_isDivision_iff (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :`
    `((I.cd z hz).toNARing.IsAlt ∧ (I.cd z hz).toNARing.IsDivision) ↔`
    `(I.toNARing.IsAssoc ∧ I.toNARing.IsDivision ∧ z ∉ I.normImage)` (Thm 31.4.1 (8))
- `theorem cd_hasNoZeroDivisors (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) (hAniso : I.IsAnisotropic) (hNM : I.IsNormMult)`
    `{z : R} (hz : z ∈ I.realAxis) (hzpm : z ∉ I.pmNormImage) :` (Thm 31.4.1 (9))
    `(I.cd z hz).toNARing.HasNoZeroDivisors`
- `theorem cd_isDivision_of_isFiniteDim (I : InvolutiveRing R)`
    `(hAlg : I.IsInvolutiveAlgebra) (hFD : I.IsFiniteDim hAlg)`
    `(hAniso : I.IsAnisotropic) (hNM : I.IsNormMult)`
    `{z : R} (hz : z ∈ I.realAxis) (hzpm : z ∉ I.pmNormImage) :` (Thm 31.4.1 (10))
    `∃ hAlg' : (I.cd z hz).IsInvolutiveAlgebra,`
    `  (I.cd z hz).IsFiniteDim hAlg' ∧ (I.cd z hz).toNARing.IsDivision`
- `theorem isDivision_of_cd_isDivision (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)`
    `(hDiv' : (I.cd z hz).toNARing.IsDivision) : I.toNARing.IsDivision` (Thm 31.4.1 (12))
- `lemma cd_norm_mul_sub (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)`
    `(hNM : I.IsNormMult ∨ (I.cd z hz).IsNormMult) :` (Claim 31.4.9)
    `I.IsNormMult ∧`
    `∀ (a α b β : R),`
    `  (I.cd z hz).toNARing.sub ((I.cd z hz).norm ((I.cd z hz).mul (a, α) (b, β)))`
    `    ((I.cd z hz).mul ((I.cd z hz).norm (a, α)) ((I.cd z hz).norm (b, β))) =`
    `  (I.mul z (I.trace (I.toNARing.sub`
    `    (I.mul (I.mul a b) (I.mul α (I.inv β)))`
    `    (I.mul (I.mul (I.inv β) a) (I.mul b α)))), I.zero)`
- `theorem cd_isNormMult_of (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)`
    `(hNM : I.IsNormMult)`
    `(hcond : I.toNARing.IsAssoc ∨ (I.IsBoolean ∧ I.HasTrivialInv) ∨ z = I.zero) :`
    `(I.cd z hz).IsNormMult` (Thm 31.4.8)
- `theorem cd_isNormMult_iff_of_isDivision (I : InvolutiveRing R)`
    `(hDiv : I.toNARing.IsDivision) {z : R} (hz : z ∈ I.realAxis) :` (Thm 31.4.8)
    `(I.cd z hz).IsNormMult ↔`
    `I.IsNormMult ∧ (I.toNARing.IsAssoc ∨ (I.IsBoolean ∧ I.HasTrivialInv) ∨ z = I.zero)`
- `theorem cd_division_tfae (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `(hNotBT : ¬ (I.IsBoolean ∧ I.HasTrivialInv)) {z : R} (hz : z ∈ I.realAxis) :`
    `List.TFAE [...]` (Cor 31.4.12; 1-based):
    1. `I.toNARing.IsAssoc ∧ I.toNARing.IsDivision ∧ z ∉ I.normImage`
    2. `(I.cd z hz).toNARing.IsAlt ∧ (I.cd z hz).toNARing.IsDivision`
    3. `(I.cd z hz).toNARing.IsInversive`
    4. `(I.cd z hz).toNARing.IsReversive ∧ (I.cd z hz).toNARing.IsDivision`
    5. `(I.cd z hz).IsNormMult ∧ (I.cd z hz).toNARing.IsDivision`

---

## §31.5 `LeanGeom.Liner.InvolutiveRings.Classification`

### Namespace `Liner.InvolutiveRing` (`{R : Type u}`)

- `def IsRealField (I : InvolutiveRing R) : Prop :=` (Def 31.5.1)
    `I.toNARing.IsDivision ∧ I.toNARing.IsAssoc ∧ I.HasTrivialInv`
- `def IsComplexField (I : InvolutiveRing R) : Prop :=` (Def 31.5.1)
    `I.toNARing.IsDivision ∧ I.toNARing.IsComm ∧ I.toNARing.IsAssoc ∧ ¬ I.HasTrivialInv`
- `def IsQuaternionCorps (I : InvolutiveRing R) : Prop :=` (Def 31.5.1)
    `I.toNARing.IsDivision ∧ ¬ I.toNARing.IsComm ∧ I.toNARing.IsAssoc`
- `def IsOctonionAlgebra (I : InvolutiveRing R) : Prop :=` (Def 31.5.1)
    `I.toNARing.IsDivision ∧ ¬ I.toNARing.IsAssoc ∧ I.toNARing.IsAlt`
- `lemma IsRealField.isComm {I : InvolutiveRing R} (h : I.IsRealField) : I.toNARing.IsComm`
    (Ex 31.5.2)
- `lemma IsOctonionAlgebra.isInvolutiveAlgebra {I : InvolutiveRing R}`
    `(h : I.IsOctonionAlgebra) : I.IsInvolutiveAlgebra` (Ex 31.5.2)
- `def subringInvolutiveRing (I : InvolutiveRing R) {S : Set R} (hS : I.toNARing.IsSubring S)`
    `(hSinv : ∀ x ∈ S, I.inv x ∈ S) : InvolutiveRing S`
    with `toNARing := I.toNARing.subringNARing hS`, `inv x := ⟨I.inv x.1, hSinv x.1 x.2⟩`
- `noncomputable def subringSubmodule (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `{A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A) :`
    `@Submodule I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg)` (carrier `A`)
- `noncomputable def IsSubringFiniteDim (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `{A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A) : Prop :=`
    `Module.Finite I.realAxis (I.subringSubmodule hAlg hA hRA)`
- `noncomputable def subringFinrank (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `{A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A) : ℕ :=`
    `Module.finrank I.realAxis (I.subringSubmodule hAlg hA hRA)`
- `lemma subring_inter_mul_eq_zero (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `(hNZD : I.toNARing.HasNoZeroDivisors) {A : Set R} (hA : I.toNARing.IsSubring A)`
    `(hRA : I.realAxis ⊆ A) (hAFD : I.IsSubringFiniteDim hAlg hA hRA)`
    `{b : R} (hb : b ∉ A) {x y : R} (hx : x ∈ A) (hy : y ∈ A)`
    `(hxy : I.add x (I.mul b y) = I.zero) : x = I.zero ∧ y = I.zero`
- `theorem exists_orth_elem (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `(hNZD : I.toNARing.HasNoZeroDivisors) {A : Set R} (hA : I.toNARing.IsSubring A)`
    `(hRA : I.realAxis ⊆ A) (hAne : A ≠ Set.univ) (hAFD : I.IsSubringFiniteDim hAlg hA hRA)`
    `(hcond : ¬ I.IsBoolean ∨ ∃ a ∈ A, I.inv a ≠ a) :` (Lem 31.5.5)
    `∃ d : R, d ∉ A ∧ I.mul d d ∈ I.realAxis ∧ I.inv d = I.toNARing.neg d ∧`
    `  (∀ x ∈ A, I.add (I.mul x (I.inv d)) (I.mul d (I.inv x)) = I.zero) ∧`
    `  (∀ x ∈ A, I.mul x d = I.mul d (I.inv x))`
- `lemma cd_doubling_subring (I : InvolutiveRing R) (hAlt : I.toNARing.IsAlt)`
    `(hDiv : I.toNARing.IsDivision) {A : Set R} (hA : I.toNARing.IsSubring A)`
    `(hAinv : ∀ x ∈ A, I.inv x ∈ A) (hRA : I.realAxis ⊆ A)`
    `(hAFD : I.IsSubringFiniteDim (I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv) hA hRA)`
    `{d : R} (hdA : d ∉ A) (hd_sq : I.mul d d ∈ I.realAxis)`
    `(hd_inv : I.inv d = I.toNARing.neg d)`
    `(hconj : ∀ x ∈ A, I.mul x d = I.mul d (I.inv x)) :`
    `let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv`
    `let IA := I.subringInvolutiveRing hA hAinv`
    `let z : A := ⟨I.mul d d, hRA hd_sq⟩`
    `let AdA : Set R := {w | ∃ x y : A, w = I.add x.1 (I.mul d y.1)}`
    `∃ (hz : z ∈ IA.realAxis) (hAdA : I.toNARing.IsSubring AdA)`
    `  (hAdA_inv : ∀ w ∈ AdA, I.inv w ∈ AdA) (hRAdA : I.realAxis ⊆ AdA),`
    `  (IA.cd z hz).IsIso (I.subringInvolutiveRing hAdA hAdA_inv) ∧`
    `  I.IsSubringFiniteDim hAlg hAdA hRAdA ∧`
    `  I.subringFinrank hAlg hAdA hRAdA = 2 * I.subringFinrank hAlg hA hRA`
- `lemma adjSubring_realAxis_props (I : InvolutiveRing R) (hAlt : I.toNARing.IsAlt)`
    `(hDiv : I.toNARing.IsDivision) {c : R} (hc : c ∉ I.realAxis) :`
    `let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv`
    `let C := I.adjSubring I.realAxis c`
    `∃ (hC : I.toNARing.IsSubring C) (hCinv : ∀ x ∈ C, I.inv x ∈ C) (hRC : I.realAxis ⊆ C),`
    `  (I.subringInvolutiveRing hC hCinv).toNARing.IsDivision ∧`
    `  (I.subringInvolutiveRing hC hCinv).toNARing.IsComm ∧`
    `  (I.subringInvolutiveRing hC hCinv).toNARing.IsAssoc ∧`
    `  I.IsSubringFiniteDim hAlg hC hRC ∧ I.subringFinrank hAlg hC hRC = 2`
- `lemma realAxisSubmodule_finrank (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra) :`
    `I.IsSubringFiniteDim hAlg I.realAxis_isSubring subset_rfl ∧`
    `I.subringFinrank hAlg I.realAxis_isSubring subset_rfl = 1`
- `lemma finrank_eq_of_subring_eq_univ (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra)`
    `{A : Set R} (hA : I.toNARing.IsSubring A) (hRA : I.realAxis ⊆ A)`
    `(hAFD : I.IsSubringFiniteDim hAlg hA hRA) (hAuniv : A = Set.univ) :`
    `I.IsFiniteDim hAlg ∧`
    `@Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) =`
    `I.subringFinrank hAlg hA hRA`
- `lemma subringInvolutiveRing_iso_self (I : InvolutiveRing R) {S : Set R}`
    `(hS : I.toNARing.IsSubring S) (hSinv : ∀ x ∈ S, I.inv x ∈ S) (hSuniv : S = Set.univ) :`
    `(I.subringInvolutiveRing hS hSinv).IsIso I`
- `lemma IsIso.trans {S T : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}`
    `{K : InvolutiveRing T} (h1 : I.IsIso J) (h2 : J.IsIso K) : I.IsIso K`
- `lemma IsIso.isComm_iff {S : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}`
    `(h : I.IsIso J) : I.toNARing.IsComm ↔ J.toNARing.IsComm`
- `lemma IsIso.isAssoc_iff {S : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}`
    `(h : I.IsIso J) : I.toNARing.IsAssoc ↔ J.toNARing.IsAssoc`
- `lemma IsIso.isAlt_iff {S : Type u} {I : InvolutiveRing R} {J : InvolutiveRing S}`
    `(h : I.IsIso J) : I.toNARing.IsAlt ↔ J.toNARing.IsAlt`
- `theorem classification_complex (I : InvolutiveRing R) (hC : I.IsComplexField) :`
    `let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hC.2.2.1.isAltOp hC.1`
    `I.IsFiniteDim hAlg ∧`
    `@Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 2 ∧`
    `(¬ I.IsBoolean →`
    `  let IR := I.subringInvolutiveRing I.realAxis_isSubring (fun _ h => h.2.symm ▸ h)`
    `  ∃ (z : I.realAxis) (hz : z ∈ IR.realAxis), (IR.cd z hz).IsIso I)` (Thm 31.5.6 (1))
- `theorem classification_quaternion (I : InvolutiveRing R) (hQ : I.IsQuaternionCorps) :`
    `let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hQ.2.2.isAltOp hQ.1`
    `I.IsFiniteDim hAlg ∧`
    `@Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 4 ∧`
    `∃ (C : Set R) (hC : I.toNARing.IsSubring C) (hCinv : ∀ x ∈ C, I.inv x ∈ C),`
    `  (I.subringInvolutiveRing hC hCinv).IsComplexField ∧`
    `  ∃ (z : C) (hz : z ∈ (I.subringInvolutiveRing hC hCinv).realAxis),`
    `    ((I.subringInvolutiveRing hC hCinv).cd z hz).IsIso I` (Thm 31.5.6 (2))
- `theorem classification_octonion (I : InvolutiveRing R) (hO : I.IsOctonionAlgebra) :`
    `let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hO.2.2 hO.1`
    `I.IsFiniteDim hAlg ∧`
    `@Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 8 ∧`
    `∃ (Q : Set R) (hQ : I.toNARing.IsSubring Q) (hQinv : ∀ x ∈ Q, I.inv x ∈ Q),`
    `  (I.subringInvolutiveRing hQ hQinv).IsQuaternionCorps ∧`
    `  ∃ (z : Q) (hz : z ∈ (I.subringInvolutiveRing hQ hQinv).realAxis),`
    `    ((I.subringInvolutiveRing hQ hQinv).cd z hz).IsIso I` (Thm 31.5.6 (3))
- `theorem finrank_classification (I : InvolutiveRing R) (hAlt : I.toNARing.IsAlt)`
    `(hDiv : I.toNARing.IsDivision) :` (Cor 31.5.7)
    `let hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv`
    `let d := @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring`
    `  I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg)`
    `I.IsFiniteDim hAlg ∧ (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) ∧`
    `(d = 1 ↔ I.IsRealField) ∧ (d = 2 ↔ I.IsComplexField) ∧`
    `(d = 4 ↔ I.IsQuaternionCorps) ∧ (d = 8 ↔ I.IsOctonionAlgebra)`
- `theorem cd_isDivision_of_isAlt_isDivision (I : InvolutiveRing R)`
    `(hAlt : I.toNARing.IsAlt) (hDiv : I.toNARing.IsDivision)`
    `{z : R} (hz : z ∈ I.realAxis) (hzpm : z ∉ I.pmNormImage) :` (Thm 31.4.1 (11))
    `∃ hAlg' : (I.cd z hz).IsInvolutiveAlgebra,`
    `  (I.cd z hz).IsFiniteDim hAlg' ∧ (I.cd z hz).toNARing.IsDivision`
- `theorem cd_example_31_5_3 (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)`
    `(hzN : z ∉ I.normImage) :` (Ex 31.5.3)
    `(I.IsRealField ∧ I.IsBoolean → (I.cd z hz).IsRealField ∧ (I.cd z hz).IsBoolean) ∧`
    `(I.IsRealField ∧ ¬ I.IsBoolean → (I.cd z hz).IsComplexField) ∧`
    `(I.IsComplexField → (I.cd z hz).IsQuaternionCorps) ∧`
    `(I.IsQuaternionCorps → (I.cd z hz).IsOctonionAlgebra) ∧`
    `(I.IsOctonionAlgebra ∧ z ∉ I.pmNormImage →`
    `  (I.cd z hz).toNARing.IsIntAssoc ∧ (I.cd z hz).toNARing.IsFlexible ∧`
    `  (I.cd z hz).toNARing.IsDivision ∧ (I.cd z hz).IsInvolutiveAlgebra ∧`
    `  ¬ (I.cd z hz).toNARing.IsAlt ∧ ¬ (I.cd z hz).toNARing.IsInversive ∧`
    `  ¬ (I.cd z hz).toNARing.IsReversive ∧ ¬ (I.cd z hz).IsNormMult)`

---

## §31.6 `LeanGeom.Liner.InvolutiveRings.RationalFunctions`

### Namespace `Liner.RatFunc` (`(F : Type u) [Field F]` or `{F : Type u} [Field F]`)

- `abbrev Poly1 (F : Type u) [Field F] := Polynomial F`
- `abbrev Poly2 (F : Type u) [Field F] := Polynomial (Poly1 F)`
- `abbrev Poly3 (F : Type u) [Field F] := Polynomial (Poly2 F)`
- `abbrev Poly4 (F : Type u) [Field F] := Polynomial (Poly3 F)`
- `abbrev RatFunc4 (F : Type u) [Field F] := FractionRing (Poly4 F)`
- `abbrev emb01 (F : Type u) [Field F] (c : F) : Poly1 F := Polynomial.C c`
- `abbrev emb12 (F : Type u) [Field F] (p : Poly1 F) : Poly2 F := Polynomial.C p`
- `abbrev emb23 (F : Type u) [Field F] (p : Poly2 F) : Poly3 F := Polynomial.C p`
- `abbrev emb34 (F : Type u) [Field F] (p : Poly3 F) : Poly4 F := Polynomial.C p`
- `def x1_1 (F : Type u) [Field F] : Poly1 F := Polynomial.X`
- `def x1_2 (F : Type u) [Field F] : Poly2 F := Polynomial.C (x1_1 F)`
- `def x1_3 (F : Type u) [Field F] : Poly3 F := Polynomial.C (x1_2 F)`
- `def x1_4 (F : Type u) [Field F] : Poly4 F := Polynomial.C (x1_3 F)`
- `def x2_2 (F : Type u) [Field F] : Poly2 F := Polynomial.X`
- `def x2_3 (F : Type u) [Field F] : Poly3 F := Polynomial.C (x2_2 F)`
- `def x2_4 (F : Type u) [Field F] : Poly4 F := Polynomial.C (x2_3 F)`
- `def x3_3 (F : Type u) [Field F] : Poly3 F := Polynomial.X`
- `def x3_4 (F : Type u) [Field F] : Poly4 F := Polynomial.C (x3_3 F)`
- `def x4_4 (F : Type u) [Field F] : Poly4 F := Polynomial.X`
- `noncomputable def rx1 (F : Type u) [Field F] : RatFunc4 F :=`
    `algebraMap (Poly4 F) (RatFunc4 F) (x1_4 F)`
- `noncomputable def rx2 (F : Type u) [Field F] : RatFunc4 F :=`
    `algebraMap (Poly4 F) (RatFunc4 F) (x2_4 F)`
- `noncomputable def rx3 (F : Type u) [Field F] : RatFunc4 F :=`
    `algebraMap (Poly4 F) (RatFunc4 F) (x3_4 F)`
- `noncomputable def rx4 (F : Type u) [Field F] : RatFunc4 F :=`
    `algebraMap (Poly4 F) (RatFunc4 F) (x4_4 F)`
- `noncomputable def rC (F : Type u) [Field F] (c : F) : RatFunc4 F :=`
    `algebraMap (Poly4 F) (RatFunc4 F)`
    `(Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C c))))`
- `lemma pfister1_poly1_eq_zero {F : Type u} [Field F] (τ : F) {a b : Poly1 F}`
    `(h : a * a + Polynomial.C τ * a * b - Polynomial.X * (b * b) = 0) : a = 0 ∧ b = 0`
- `lemma pfister1_poly2_eq_zero {F : Type u} [Field F] (τ : F) {a b : Poly2 F}`
    `(h : a * a + Polynomial.C (Polynomial.C τ) * a * b - x1_2 F * (b * b) = 0) : a = 0 ∧ b = 0`
- `lemma pfister1_poly3_eq_zero {F : Type u} [Field F] (τ : F) {a b : Poly3 F}`
    `(h : a * a + Polynomial.C (Polynomial.C (Polynomial.C τ)) * a * b - x1_3 F * (b * b) = 0) :`
    `a = 0 ∧ b = 0`
- `lemma pfister1_eq_zero {F : Type u} [Field F] (τ : F) {a b : Poly4 F}`
    `(h : a * a + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * a * b -`
    `  x1_4 F * (b * b) = 0) : a = 0 ∧ b = 0` (Lem 31.6.1 (1))
- `lemma pfister2_poly2_eq_zero {F : Type u} [Field F] (τ : F) {a b c d : Poly2 F}`
    `(h : (a * a + Polynomial.C (Polynomial.C τ) * a * b - x1_2 F * (b * b)) -`
    `  x2_2 F * (c * c + Polynomial.C (Polynomial.C τ) * c * d - x1_2 F * (d * d)) = 0) :`
    `a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0`
- `lemma pfister2_poly3_eq_zero {F : Type u} [Field F] (τ : F) {a b c d : Poly3 F}`
    `(h : (a * a + Polynomial.C (Polynomial.C (Polynomial.C τ)) * a * b - x1_3 F * (b * b)) -`
    `  x2_3 F * (c * c + Polynomial.C (Polynomial.C (Polynomial.C τ)) * c * d -`
    `    x1_3 F * (d * d)) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0`
- `lemma pfister2_eq_zero {F : Type u} [Field F] (τ : F) {a b c d : Poly4 F}`
    `(h : (a * a + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * a * b -`
    `    x1_4 F * (b * b)) -`
    `  x2_4 F * (c * c + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * c * d -`
    `    x1_4 F * (d * d)) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0` (Lem 31.6.1 (2))
- `lemma pfister3_poly3_eq_zero {F : Type u} [Field F] (τ : F) {a b c d e f g h : Poly3 F}`
    `(h0 : ((a * a + Polynomial.C (Polynomial.C (Polynomial.C τ)) * a * b - x1_3 F * (b * b)) -`
    `    x2_3 F * (c * c + Polynomial.C (Polynomial.C (Polynomial.C τ)) * c * d -`
    `      x1_3 F * (d * d))) -`
    `  x3_3 F * ((e * e + Polynomial.C (Polynomial.C (Polynomial.C τ)) * e * f -`
    `      x1_3 F * (f * f)) -`
    `    x2_3 F * (g * g + Polynomial.C (Polynomial.C (Polynomial.C τ)) * g * h -`
    `      x1_3 F * (h * h))) = 0) :`
    `a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0`
- `lemma pfister3_eq_zero {F : Type u} [Field F] (τ : F) {a b c d e f g h : Poly4 F}`
    `(h0 : ((a * a + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * a * b -`
    `      x1_4 F * (b * b)) -`
    `    x2_4 F * (c * c + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * c * d -`
    `      x1_4 F * (d * d))) -`
    `  x3_4 F * ((e * e + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * e * f -`
    `      x1_4 F * (f * f)) -`
    `    x2_4 F * (g * g + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * g * h -`
    `      x1_4 F * (h * h))) = 0) :` (Lem 31.6.1 (3))
    `a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0`
- `lemma pfister1_sub_x2_ne_zero {F : Type u} [Field F] (τ : F) {a b q : Poly4 F} (hq : q ≠ 0) :`
    `(a * a + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * a * b -`
    `  x1_4 F * (b * b)) - x2_4 F * (q * q) ≠ 0` (Lem 31.6.2 (1))
- `lemma pfister2_sub_x3_ne_zero {F : Type u} [Field F] (τ : F) {a b c d q : Poly4 F}`
    `(hq : q ≠ 0) :` (Lem 31.6.2 (2))
    `((a * a + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * a * b -`
    `    x1_4 F * (b * b)) -`
    `  x2_4 F * (c * c + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * c * d -`
    `    x1_4 F * (d * d))) - x3_4 F * (q * q) ≠ 0`
- `lemma pfister3_sub_x4_ne_zero {F : Type u} [Field F] (τ : F) {ε : F}`
    `(hε : ε = 1 ∨ ε = -1) {a b c d e f g h q : Poly4 F} (hq : q ≠ 0) :` (Lem 31.6.2 (3))
    `(((a * a + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * a * b -`
    `      x1_4 F * (b * b)) -`
    `    x2_4 F * (c * c + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * c * d -`
    `      x1_4 F * (d * d))) -`
    `  x3_4 F * ((e * e + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * e * f -`
    `      x1_4 F * (f * f)) -`
    `    x2_4 F * (g * g + Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C τ))) * g * h -`
    `      x1_4 F * (h * h)))) -`
    `Polynomial.C (Polynomial.C (Polynomial.C (Polynomial.C ε))) * x4_4 F * (q * q) ≠ 0`
- `lemma pfister1_rat_eq_zero {F : Type u} [Field F] (τ : F) {a b : RatFunc4 F}`
    `(h : a * a + rC F τ * a * b - rx1 F * (b * b) = 0) : a = 0 ∧ b = 0` (Claim 31.6.5)
- `lemma x2_ne_pfister1 {F : Type u} [Field F] (τ : F) (a b : RatFunc4 F) :` (Lem 31.6.3 (1))
    `rx2 F ≠ a * a + rC F τ * a * b - rx1 F * (b * b)`
- `lemma x3_ne_pfister2 {F : Type u} [Field F] (τ : F) (a b c d : RatFunc4 F) :`
    `rx3 F ≠ (a * a + rC F τ * a * b - rx1 F * (b * b)) -`
    `  rx2 F * (c * c + rC F τ * c * d - rx1 F * (d * d))` (Lem 31.6.3 (2))
- `lemma eps_x4_ne_pfister3 {F : Type u} [Field F] (τ : F) {ε : F} (hε : ε = 1 ∨ ε = -1)`
    `(a b c d e f g h : RatFunc4 F) :` (Lem 31.6.3 (3))
    `rC F ε * rx4 F ≠`
    `  ((a * a + rC F τ * a * b - rx1 F * (b * b)) -`
    `    rx2 F * (c * c + rC F τ * c * d - rx1 F * (d * d))) -`
    `  rx3 F * ((e * e + rC F τ * e * f - rx1 F * (f * f)) -`
    `    rx2 F * (g * g + rC F τ * g * h - rx1 F * (h * h)))`
- `noncomputable def complexField (F : Type u) [Field F] (τ : F) :` (§31.6.1)
    `InvolutiveRing (RatFunc4 F × RatFunc4 F)`
    with `add p q := (p.1 + q.1, p.2 + q.2)`,
    `mul p q := (p.1 * q.1 + rx1 F * p.2 * q.2, rC F τ * p.2 * q.2 + p.1 * q.2 + q.1 * p.2)`,
    `zero := (0, 0)`, `one := (1, 0)`, `inv p := (p.1 + rC F τ * p.2, -p.2)`
- `lemma complexField_norm (F : Type u) [Field F] (τ : F) (p : RatFunc4 F × RatFunc4 F) :`
    `(complexField F τ).norm p = (p.1 * p.1 + rC F τ * p.1 * p.2 - rx1 F * (p.2 * p.2), 0)`
- `lemma complexField_isComm (F : Type u) [Field F] (τ : F) : (complexField F τ).toNARing.IsComm`
- `lemma complexField_isAssoc (F : Type u) [Field F] (τ : F) :`
    `(complexField F τ).toNARing.IsAssoc`
- `theorem complexField_isComplexField (F : Type u) [Field F] {τ : F} (hτ : τ ≠ 1 + 1) :`
    `(complexField F τ).IsComplexField` (§31.6.1, Claim 31.6.5)
- `lemma fst_mem_complexField_realAxis (F : Type u) [Field F] (τ : F) (r : RatFunc4 F) :`
    `(r, 0) ∈ (complexField F τ).realAxis`
- `noncomputable def quaternionCorps (F : Type u) [Field F] (τ : F) :=` (§31.6.2)
    `(complexField F τ).cd (rx2 F, 0) (fst_mem_complexField_realAxis F τ (rx2 F))`
- `theorem quaternionCorps_isQuaternionCorps (F : Type u) [Field F] {τ : F} (hτ : τ ≠ 1 + 1) :`
    `(quaternionCorps F τ).IsQuaternionCorps` (§31.6.2)
- `lemma x3_mem_quaternionCorps_realAxis (F : Type u) [Field F] (τ : F) :`
    `((rx3 F, 0), (0, 0)) ∈ (quaternionCorps F τ).realAxis`
- `noncomputable def octonionAlgebra (F : Type u) [Field F] (τ : F) :=` (§31.6.3)
    `(quaternionCorps F τ).cd ((rx3 F, 0), (0, 0)) (x3_mem_quaternionCorps_realAxis F τ)`
- `theorem octonionAlgebra_isOctonionAlgebra (F : Type u) [Field F] {τ : F} (hτ : τ ≠ 1 + 1) :`
    `(octonionAlgebra F τ).IsOctonionAlgebra` (§31.6.3)
- `lemma x4_mem_octonionAlgebra_realAxis (F : Type u) [Field F] (τ : F) :`
    `(((rx4 F, 0), (0, 0)), ((0, 0), (0, 0))) ∈ (octonionAlgebra F τ).realAxis`
- `noncomputable def sedenionAlgebra (F : Type u) [Field F] (τ : F) :=` (§31.6.4)
    `(octonionAlgebra F τ).cd (((rx4 F, 0), (0, 0)), ((0, 0), (0, 0)))`
    `  (x4_mem_octonionAlgebra_realAxis F τ)`
- `theorem sedenionAlgebra_props (F : Type u) [Field F] {τ : F} (hτ : τ ≠ 1 + 1) :` (§31.6.4)
    `(sedenionAlgebra F τ).toNARing.IsIntAssoc ∧`
    `(sedenionAlgebra F τ).toNARing.IsFlexible ∧`
    `(sedenionAlgebra F τ).toNARing.IsDivision ∧`
    `(sedenionAlgebra F τ).IsInvolutiveAlgebra ∧`
    `¬ (sedenionAlgebra F τ).toNARing.IsAlt ∧`
    `¬ (sedenionAlgebra F τ).toNARing.IsInversive ∧`
    `¬ (sedenionAlgebra F τ).toNARing.IsReversive ∧`
    `¬ (sedenionAlgebra F τ).IsNormMult`

---

## §31.7 `LeanGeom.Liner.InvolutiveRings.Skornyakov`

### Namespace `Liner.NARing` (`{R : Type u}`)

- `theorem skornyakov_bruck_kleinfeld (A : NARing R) (hAlt : A.IsAlt) (hD : A.IsDivision)`
    `(hNA : ¬ A.IsAssoc) :` (Thm 31.7.1)
    `∃ I : InvolutiveRing R, I.toNARing = A ∧ I.IsOctonionAlgebra ∧`
    `  I.realAxis = A.centre ∧ A.centre = A.nucleus`
- `theorem nonassoc_alt_division_finrank_eight (A : NARing R) (hAlt : A.IsAlt)`
    `(hD : A.IsDivision) (hNA : ¬ A.IsAssoc) :` (Cor 31.7.9)
    `∃ (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra),`
    `  I.toNARing = A ∧ I.realAxis = A.centre ∧ I.IsFiniteDim hAlg ∧`
    `  @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring`
    `    I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 8`

---

## §31.8 `LeanGeom.Liner.InvolutiveRings.Orderable`

### Namespace `Liner.NARing` (`{R : Type u}`)

- `def IsOrderable (A : NARing R) : Prop :=` (Def 31.8.1)
    `∃ P : Set R,`
    `  (∀ x ∈ P, ∀ y ∈ P, A.add x y ∈ P) ∧ (∀ x ∈ P, ∀ y ∈ P, A.mul x y ∈ P) ∧`
    `  (∀ x : R, x ∈ P ∨ A.neg x ∈ P) ∧ (∀ x : R, x ∈ P → A.neg x ∈ P → x = A.zero)`
- `theorem isAssoc_of_isOrderable (A : NARing R) (hAlt : A.IsAlt) (hDiv : A.IsDivision)`
    `(hOrd : A.IsOrderable) : A.IsAssoc` (Cor 31.8.4)

### Namespace `Liner.InvolutiveRing` (`{R : Type u}`)

- `theorem exists_anticomm_and_not_isOrderable (I : InvolutiveRing R)`
    `(hAlt : I.toNARing.IsAlt) (hDiv : I.toNARing.IsDivision) (hNC : ¬ I.toNARing.IsComm) :`
    `(∃ a b : R, I.mul a b = I.toNARing.neg (I.mul b a) ∧ I.mul a b ≠ I.zero) ∧`
    `¬ I.toNARing.IsOrderable` (Thm 31.8.2)
- `theorem isComm_and_isAssoc_of_isOrderable (I : InvolutiveRing R)`
    `(hAlt : I.toNARing.IsAlt) (hDiv : I.toNARing.IsDivision) (hOrd : I.toNARing.IsOrderable) :`
    `I.toNARing.IsComm ∧ I.toNARing.IsAssoc` (Cor 31.8.3)

---

## §31.9 `LeanGeom.Liner.InvolutiveRings.Isotopy`

### Namespace `Liner.NARing` (`{X Y : Type u}`)

- `def toBiloop (A : NARing X) (hD : A.IsDivision) : Biloop X`
    (with `add := A.add`, `mul := A.mul`, `zero := A.zero`, `one := A.one`)
- `def IsRingIso (AX : NARing X) (AY : NARing Y) : Prop :=`
    `∃ Ψ : X ≃ Y,`
    `  (∀ x y : X, Ψ (AX.add x y) = AY.add (Ψ x) (Ψ y)) ∧`
    `  (∀ x y : X, Ψ (AX.mul x y) = AY.mul (Ψ x) (Ψ y))`
- `theorem isotopic_iff_isRingIso_of_isAlt_isDivision {AX : NARing X} {AY : NARing Y}`
    `(hAltX : AX.IsAlt) (hDX : AX.IsDivision) (hAltY : AY.IsAlt) (hDY : AY.IsDivision) :`
    `Nonempty (BiloopIsotopism (AX.toBiloop hDX) (AY.toBiloop hDY)) ↔ AX.IsRingIso AY`
    (Thm 31.9.3, Schafer)

### Namespace `Liner` (`{X Y : Type u}`)

- `theorem BiloopIsotopism.exists_normalized {BX : Biloop X} {BY : Biloop Y}`
    `(hYadd : ∀ a b c : Y, BY.add a (BY.add b c) = BY.add (BY.add a b) c)`
    `(iso : BiloopIsotopism BX BY) :` (Prop 31.9.1)
    `∃ iso' : BiloopIsotopism BX BY,`
    `  (∀ x y : X, iso'.H (BX.mul x y) = BY.mul (iso'.F x) (iso'.G y)) ∧`
    `  (∀ x y : X, iso'.H (BX.add x y) = BY.add (iso'.H x) (iso'.H y)) ∧`
    `  iso'.F BX.zero = BY.zero ∧ iso'.G BX.zero = BY.zero ∧ iso'.H BX.zero = BY.zero`
- `theorem BiloopIsotopism.exists_normalized_alt_division {BX : Biloop X} {AY : NARing Y}`
    `(hAltY : AY.IsAlt) (hDY : AY.IsDivision)`
    `(iso : BiloopIsotopism BX (AY.toBiloop hDY)) :` (Prop 31.9.2)
    `∃ (H G : X ≃ Y),`
    `  G BX.zero = AY.zero ∧ H BX.zero = AY.zero ∧ G BX.one = AY.one ∧`
    `  (∀ x y : X, H (BX.mul x y) = AY.mul (H x) (G y)) ∧`
    `  (∀ x y : X, H (BX.add x y) = AY.add (H x) (H y))`

---

## §31.10 `LeanGeom.Liner.InvolutiveRings.CharTwo`

### Namespace `Liner.InvolutiveRing` (`{X : Type u}`)

- `structure BooleanOctonionDecomp (I : InvolutiveRing X) where` (Prop 31.10.1)
  - `hOct : I.IsOctonionAlgebra`
  - `hBool : I.IsBoolean`
  - `a : X`, `b : X`, `c : X`
  - `inv_a : I.inv a = a`, `inv_b : I.inv b = b`
  - `trace_c : I.add c (I.inv c) = I.one`
  - `a_sq : I.mul a a ∈ I.realAxis`, `b_sq : I.mul b b ∈ I.realAxis`
  - `C : Set X`, `hC : I.toNARing.IsSubring C`, `hCinv : ∀ x ∈ C, I.inv x ∈ C`
  - `hC_eq : C = I.adjSubring I.realAxis c`
  - `hC_complex : (I.subringInvolutiveRing hC hCinv).IsComplexField`
  - `Q : Set X`, `hQ : I.toNARing.IsSubring Q`, `hQinv : ∀ x ∈ Q, I.inv x ∈ Q`
  - `hQ_eq : Q = {w | ∃ x y : C, w = I.add x.1 (I.mul b y.1)}`
  - `hQ_quat : (I.subringInvolutiveRing hQ hQinv).IsQuaternionCorps`
  - `A : Set X`, `hA : I.toNARing.IsSubring A`, `hAinv : ∀ x ∈ A, I.inv x ∈ A`
  - `hA_eq : A = {w | ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,`
    `w = I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃)}`
  - `hA_real : (I.subringInvolutiveRing hA hAinv).IsRealField`
  - `conj_b : ∀ x ∈ C, I.mul b x = I.mul (I.inv x) b`
  - `conj_a : ∀ x ∈ Q, I.mul a x = I.mul (I.inv x) a`
  - `QaQ_univ : ∀ w : X, ∃ x y : Q, w = I.add x.1 (I.mul a y.1)`
  - `AcA_univ : ∀ w : X, ∃ x y : A, w = I.add x.1 (I.mul c y.1)`
  - `a_cd_left : ∀ x y : Q, I.mul x.1 (I.mul a y.1) = I.mul a (I.mul (I.inv x.1) y.1)`
  - `a_cd_right : ∀ x y : Q, I.mul (I.mul a x.1) y.1 = I.mul a (I.mul y.1 x.1)`
  - `a_cd_both : ∀ x y : Q, I.mul (I.mul a x.1) (I.mul a y.1) =`
    `I.mul (I.mul a a) (I.mul y.1 (I.inv x.1))`
  - `basis_unique : ∀ r₀ ∈ I.realAxis, ∀ r₁ ∈ I.realAxis, ∀ r₂ ∈ I.realAxis, ∀ r₃ ∈ I.realAxis,`
    `I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃) = I.zero → r₀`
    `= I.zero ∧ r₁ = I.zero ∧ r₂ = I.zero ∧ r₃ = I.zero`
- `theorem exists_booleanOctonionDecomp (I : InvolutiveRing X)`
    `(hOct : I.IsOctonionAlgebra) (hBool : I.IsBoolean) :` (Prop 31.10.1)
    `Nonempty (BooleanOctonionDecomp I)`

### Namespace `Liner.InvolutiveRing.BooleanOctonionDecomp`
(`{I : InvolutiveRing X} (D : BooleanOctonionDecomp I)`)

- `lemma neg_eq (x : X) : I.toNARing.neg x = x`
- `lemma sub_eq_add (x y : X) : I.toNARing.sub x y = I.add x y`
- `lemma inv_c_eq : I.inv D.c = I.add D.c I.one`
- `lemma a_mem_A : D.a ∈ D.A`
- `lemma b_mem_A : D.b ∈ D.A`
- `lemma ab_mem_A : I.mul D.a D.b ∈ D.A`
- `lemma c_mem_C : D.c ∈ D.C`
- `lemma c_mem_Q : D.c ∈ D.Q`
- `lemma b_mem_Q : D.b ∈ D.Q`
- `lemma ab_comm : I.mul D.a D.b = I.mul D.b D.a`
- `lemma A_comm {x y : X} (hx : x ∈ D.A) (hy : y ∈ D.A) : I.mul x y = I.mul y x`
- `lemma A_assoc {x y z : X} (hx : x ∈ D.A) (hy : y ∈ D.A) (hz : z ∈ D.A) :`
    `I.mul (I.mul x y) z = I.mul x (I.mul y z)`
- `lemma mem_A_decomp (x : D.A) :`
    `∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,`
    `  x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂)) (I.mul (I.mul D.a D.b) r₃)`
- `noncomputable def realPart (x : D.A) : X := Classical.choose (D.mem_A_decomp x)` (§31.10)
- `lemma realPart_mem_realAxis (x : D.A) : D.realPart x ∈ I.realAxis`
- `lemma realPart_eq_of_decomp (x : D.A) {r₀ r₁ r₂ r₃ : X}`
    `(hr₀ : r₀ ∈ I.realAxis) (hr₁ : r₁ ∈ I.realAxis)`
    `(hr₂ : r₂ ∈ I.realAxis) (hr₃ : r₃ ∈ I.realAxis)`
    `(hx : x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂))`
    `  (I.mul (I.mul D.a D.b) r₃)) : D.realPart x = r₀`
- `lemma realPart_add (x y : D.A) :`
    `D.realPart ⟨I.add x.1 y.1, D.hA.2.2.2.1 _ x.2 _ y.2⟩ = I.add (D.realPart x) (D.realPart y)`
- `lemma realPart_smul {r : X} (hr : r ∈ I.realAxis) (x : D.A) :`
    `D.realPart ⟨I.mul r x.1, _⟩ = I.mul r (D.realPart x)`
- `lemma realPart_one : D.realPart ⟨I.one, D.hA.2.1⟩ = I.one`
- `lemma realPart_a : D.realPart ⟨D.a, D.a_mem_A⟩ = I.zero`
- `lemma realPart_b : D.realPart ⟨D.b, D.b_mem_A⟩ = I.zero`
- `lemma realPart_ab : D.realPart ⟨I.mul D.a D.b, D.ab_mem_A⟩ = I.zero`
- `noncomputable def vecProd (x y : D.A) : X :=` (§31.10)
    `I.add (I.add (I.add (I.mul x.1 y.1)`
    `  (D.realPart ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩))`
    `  (I.mul x.1 (D.realPart y))) (I.mul (D.realPart x) y.1)`
- `lemma vecProd_comm (x y : D.A) : D.vecProd x y = D.vecProd y x`
- `lemma vecProd_self (x : D.A) : D.vecProd x x = I.zero`
- `lemma vecProd_one_left (y : D.A) : D.vecProd ⟨I.one, D.hA.2.1⟩ y = I.zero`
- `lemma vecProd_basis :` (Ex 31.10.2)
    `D.vecProd ⟨D.a, D.a_mem_A⟩ ⟨D.b, D.b_mem_A⟩ = I.mul D.a D.b ∧`
    `D.vecProd ⟨D.a, D.a_mem_A⟩ ⟨I.mul D.a D.b, D.ab_mem_A⟩ = I.mul D.a (I.mul D.a D.b) ∧`
    `D.vecProd ⟨D.b, D.b_mem_A⟩ ⟨I.mul D.a D.b, D.ab_mem_A⟩ = I.mul D.b (I.mul D.a D.b)`
- `theorem comm_c (x : D.A) : I.toNARing.comm D.c x.1 = I.add x.1 (D.realPart x)` (Prop 31.10.3)
- `theorem assoc_c (x y : D.A) : I.toNARing.assoc D.c x.1 y.1 = D.vecProd x y` (Prop 31.10.4)
- `theorem mul_c_rules (x y : D.A) :` (Prop 31.10.5)
    `I.mul (I.mul D.c x.1) y.1 = I.add (I.mul D.c (I.mul x.1 y.1)) (D.vecProd x y) ∧`
    `I.mul x.1 (I.mul D.c y.1) =`
    `  I.add (I.add (I.mul D.c (I.mul x.1 y.1)) (I.mul x.1 y.1)) (I.mul (D.realPart x) y.1) ∧`
    `I.mul (I.mul D.c x.1) (I.mul D.c y.1) =`
    `  I.add (I.add (I.mul (I.mul x.1 y.1) (I.norm D.c)) (D.vecProd x y))`
    `    (I.mul D.c (I.add (D.vecProd x y) (I.mul (D.realPart x) y.1)))`
-/
