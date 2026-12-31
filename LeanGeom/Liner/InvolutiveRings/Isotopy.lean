import LeanGeom.Liner.InvolutiveRings.Skornyakov
import LeanGeom.Liner.Ternar

/-!
# Isotopic Alternative Division Rings (§31.9)

This file formalizes Propositions 31.9.1 and 31.9.2 on normalizing isotopisms of associative-plus
biloops and alternative division rings, and Theorem 31.9.3 (Schafer, 1943): two alternative
division rings are isotopic if and only if they are isomorphic.

## Main Definitions
- `Liner.NARing.toBiloop`
- `Liner.NARing.IsRingIso`

## Main Results
- `Liner.BiloopIsotopism.exists_normalized` (Prop 31.9.1)
- `Liner.BiloopIsotopism.exists_normalized_alt_division` (Prop 31.9.2)
- `Liner.NARing.isotopic_iff_isRingIso_of_isAlt_isDivision` (Thm 31.9.3, Schafer)
-/

namespace Liner

universe u

variable {X Y : Type u}

/-! ### Bridge between division `NARing` and `Biloop` -/

namespace NARing

/-- A division `NARing` is a `Biloop`. -/
def toBiloop (A : NARing X) (hD : A.IsDivision) : Biloop X where
  add := A.add
  mul := A.mul
  zero := A.zero
  one := A.one
  zero_ne_one := A.zero_ne_one
  bl0 x := ⟨A.add_zero x, A.zero_add x⟩
  bl1 a b := by
    let := A.toAddCommGroup
    refine ⟨⟨A.sub b a, ?_, ?_⟩, ⟨A.sub b a, ?_, ?_⟩⟩
    · change (b - a) + a = b; abel
    · intro x hx
      have h : x + a = b := hx
      calc x = (x + a) - a := by abel
        _ = b - a := by rw [h]
    · change a + (b - a) = b; abel
    · intro y hy
      have h : a + y = b := hy
      calc y = (a + y) - a := by abel
        _ = b - a := by rw [h]
  bl2 x := ⟨A.mul_zero x, A.zero_mul x, A.mul_one x, A.one_mul x⟩
  bl3 a ha b := ⟨(hD a ha b).2, (hD a ha b).1⟩

/-- Ring isomorphism between two `NARing`s. -/
def IsRingIso (AX : NARing X) (AY : NARing Y) : Prop :=
  ∃ Ψ : X ≃ Y,
    (∀ x y : X, Ψ (AX.add x y) = AY.add (Ψ x) (Ψ y)) ∧
    (∀ x y : X, Ψ (AX.mul x y) = AY.mul (Ψ x) (Ψ y))

end NARing

/-! ### Proposition 31.9.1 -/

/-- Proposition 31.9.1: For any isotopic associative-plus biloops `X, Y`, there exists an
isotopism `(F, G, H) : X → Y` such that `H(x · y) = F(x) · G(y)`, `H(x + y) = H(x) + H(y)`,
and `F(0) = G(0) = H(0) = 0`. -/
theorem BiloopIsotopism.exists_normalized {BX : Biloop X} {BY : Biloop Y}
    (hYadd : ∀ a b c : Y, BY.add a (BY.add b c) = BY.add (BY.add a b) c)
    (iso : BiloopIsotopism BX BY) :
    ∃ iso' : BiloopIsotopism BX BY,
      (∀ x y : X, iso'.H (BX.mul x y) = BY.mul (iso'.F x) (iso'.G y)) ∧
      (∀ x y : X, iso'.H (BX.add x y) = BY.add (iso'.H x) (iso'.H y)) ∧
      iso'.F BX.zero = BY.zero ∧ iso'.G BX.zero = BY.zero ∧ iso'.H BX.zero = BY.zero := by
  let b : Y := iso.H BX.zero
  have hRb_bij : Function.Bijective (fun y : Y => BY.add y b) :=
    ⟨fun y₁ y₂ h => (BY.bl1 b (BY.add y₂ b)).1.unique h rfl, fun y => (BY.bl1 b y).1.exists⟩
  let Rb : Y ≃ Y := Equiv.ofBijective (fun y : Y => BY.add y b) hRb_bij
  let H : X ≃ Y := iso.H.trans Rb.symm
  have hRb_apply : ∀ y : Y, Rb y = BY.add y b := fun _ => rfl
  have hH0 : H BX.zero = BY.zero := by
    apply Rb.injective
    rw [show Rb (H BX.zero) = iso.H BX.zero from Rb.apply_symm_apply (iso.H BX.zero)]
    change b = BY.add BY.zero b
    exact (BY.bl0 b).2.symm
  have hmap : ∀ x y z : X,
      H (BX.add (BX.mul x y) z) = BY.add (BY.mul (iso.F x) (iso.G y)) (H z) := by
    intro x y z
    apply Rb.injective
    rw [show Rb (H (BX.add (BX.mul x y) z)) = iso.H (BX.add (BX.mul x y) z) from
      Rb.apply_symm_apply _, iso.map_op x y z]
    change BY.add (BY.mul (iso.F x) (iso.G y)) (iso.H z) =
      BY.add (BY.add (BY.mul (iso.F x) (iso.G y)) (H z)) b
    rw [← hYadd, show BY.add (H z) b = Rb (H z) from rfl,
      show Rb (H z) = iso.H z from Rb.apply_symm_apply (iso.H z)]
  have hmul : ∀ x y : X, H (BX.mul x y) = BY.mul (iso.F x) (iso.G y) := by
    intro x y
    have h := hmap x y BX.zero
    rw [(BX.bl0 _).1, hH0, (BY.bl0 _).1] at h
    exact h
  have hadd : ∀ x y : X, H (BX.add x y) = BY.add (H x) (H y) := by
    intro x y
    calc H (BX.add x y) = H (BX.add (BX.mul x BX.one) y) := by rw [(BX.bl2 x).2.2.1]
      _ = BY.add (BY.mul (iso.F x) (iso.G BX.one)) (H y) := hmap x BX.one y
      _ = BY.add (H (BX.mul x BX.one)) (H y) := by rw [hmul x BX.one]
      _ = BY.add (H x) (H y) := by rw [(BX.bl2 x).2.2.1]
  have hF0 : iso.F BX.zero = BY.zero := by
    by_contra hne
    have h1 : BY.mul (iso.F BX.zero) (iso.G BX.zero) = BY.mul (iso.F BX.zero) (iso.G BX.one) := by
      rw [← hmul BX.zero BX.zero, ← hmul BX.zero BX.one, (BX.bl2 BX.zero).2.1, (BX.bl2 BX.one).2.1]
    have h2 : iso.G BX.zero = iso.G BX.one := (BY.bl3 (iso.F BX.zero) hne _).2.unique h1 rfl
    exact BX.zero_ne_one (iso.G.injective h2)
  have hG0 : iso.G BX.zero = BY.zero := by
    by_contra hne
    have h1 : BY.mul (iso.F BX.zero) (iso.G BX.zero) = BY.mul (iso.F BX.one) (iso.G BX.zero) := by
      rw [← hmul BX.zero BX.zero, ← hmul BX.one BX.zero, (BX.bl2 BX.zero).1, (BX.bl2 BX.one).1]
    have h2 : iso.F BX.zero = iso.F BX.one := (BY.bl3 (iso.G BX.zero) hne _).1.unique h1 rfl
    exact BX.zero_ne_one (iso.F.injective h2)
  exact ⟨⟨iso.F, iso.G, H, hmap⟩, hmul, hadd, hF0, hG0, hH0⟩

/-! ### Proposition 31.9.2 -/

/-- Proposition 31.9.2: If `X` is a biloop and `Y` is an alternative division ring such that
`X` and `Y` are isotopic, then there exists an isotopism `(H, G, H) : X → Y` such that
`G(0) = H(0) = 0`, `G(1) = 1`, `H(x · y) = H(x) · G(y)`, and `H(x + y) = H(x) + H(y)`. -/
theorem BiloopIsotopism.exists_normalized_alt_division {BX : Biloop X} {AY : NARing Y}
    (hAltY : AY.IsAlt) (hDY : AY.IsDivision) (iso : BiloopIsotopism BX (AY.toBiloop hDY)) :
    ∃ (H G : X ≃ Y),
      G BX.zero = AY.zero ∧ H BX.zero = AY.zero ∧ G BX.one = AY.one ∧
      (∀ x y : X, H (BX.mul x y) = AY.mul (H x) (G y)) ∧
      (∀ x y : X, H (BX.add x y) = AY.add (H x) (H y)) := by
  obtain ⟨iso', hmul', hadd', hF0', hG0', hH0'⟩ := iso.exists_normalized AY.add_assoc
  have hG1_ne : iso'.G BX.one ≠ AY.zero := fun h =>
    BX.zero_ne_one (iso'.G.injective (hG0'.trans h.symm))
  obtain ⟨g, hg, _⟩ := (hDY (iso'.G BX.one) hG1_ne AY.one).1
  have hg0 : g ≠ AY.zero := fun h => AY.zero_ne_one (by rw [h, AY.mul_zero] at hg; exact hg)
  have hLg_bij : Function.Bijective (fun y : Y => AY.mul g y) :=
    ⟨fun y₁ y₂ h => (hDY g hg0 _).1.unique h rfl, fun b => (hDY g hg0 b).1.exists⟩
  have hRg_bij : Function.Bijective (fun y : Y => AY.mul y g) :=
    ⟨fun y₁ y₂ h => (hDY g hg0 _).2.unique h rfl, fun b => (hDY g hg0 b).2.exists⟩
  let Lg : Y ≃ Y := Equiv.ofBijective (fun y : Y => AY.mul g y) hLg_bij
  let Rg : Y ≃ Y := Equiv.ofBijective (fun y : Y => AY.mul y g) hRg_bij
  let F : X ≃ Y := iso'.F.trans Lg
  let G : X ≃ Y := iso'.G.trans Rg
  let H : X ≃ Y := (iso'.H.trans Lg).trans Rg
  have hH_mul : ∀ x y : X, H (BX.mul x y) = AY.mul (F x) (G y) := by
    intro x y
    change AY.mul (AY.mul g (iso'.H (BX.mul x y))) g =
      AY.mul (AY.mul g (iso'.F x)) (AY.mul (iso'.G y) g)
    rw [hmul' x y]
    exact (hAltY.isMoufang g (iso'.F x) (iso'.G y)).symm
  have hH_add : ∀ x y : X, H (BX.add x y) = AY.add (H x) (H y) := by
    intro x y
    change AY.mul (AY.mul g (iso'.H (BX.add x y))) g =
      AY.add (AY.mul (AY.mul g (iso'.H x)) g) (AY.mul (AY.mul g (iso'.H y)) g)
    rw [hadd' x y]
    change AY.mul (AY.mul g (AY.add (iso'.H x) (iso'.H y))) g = _
    rw [AY.left_distrib, AY.right_distrib]
  have hG0 : G BX.zero = AY.zero := by
    change AY.mul (iso'.G BX.zero) g = AY.zero
    rw [hG0']; exact AY.zero_mul g
  have hH0 : H BX.zero = AY.zero := by
    change AY.mul (AY.mul g (iso'.H BX.zero)) g = AY.zero
    rw [hH0']
    change AY.mul (AY.mul g AY.zero) g = AY.zero
    rw [AY.mul_zero, AY.zero_mul]
  have hG1 : G BX.one = AY.one := hg
  have hFH : ∀ x : X, F x = H x := by
    intro x
    calc F x = AY.mul (F x) AY.one := (AY.mul_one _).symm
      _ = AY.mul (F x) (G BX.one) := by rw [hG1]
      _ = H (BX.mul x BX.one) := (hH_mul x BX.one).symm
      _ = H x := by rw [(BX.bl2 x).2.2.1]
  refine ⟨H, G, hG0, hH0, hG1, fun x y => ?_, hH_add⟩
  rw [← hFH x]; exact hH_mul x y

/-! ### Theorem 31.9.3 (Schafer, 1943) -/

namespace NARing

/-- Helper: in an involutive octonion algebra `I`, any element `e` is contained in a
finite-dimensional quaternion subcorps `Q` (Claim 31.9.7). -/
private lemma exists_quaternion_subcorps_containing {I : InvolutiveRing X}
    (hOct : I.IsOctonionAlgebra) (e : X) :
    let hAlg := hOct.isInvolutiveAlgebra
    ∃ (Q : Set X) (hQ : I.toNARing.IsSubring Q) (hQinv : ∀ x ∈ Q, I.inv x ∈ Q)
      (hRQ : I.realAxis ⊆ Q),
      e ∈ Q ∧ I.IsSubringFiniteDim hAlg hQ hRQ ∧
      (I.subringInvolutiveRing hQ hQinv).IsQuaternionCorps := by
  intro hAlg
  have hAlt : I.toNARing.IsAlt := hOct.2.2
  have hDiv : I.toNARing.IsDivision := hOct.1
  have hFD_X : I.IsFiniteDim hAlg := (I.finrank_classification hAlt hDiv).1
  have hNotComm : ¬ I.toNARing.IsComm := fun hC =>
    hOct.2.1 (hC.isAssoc_of_isDivision hAlt hDiv)
  have hNotTriv : ¬ I.HasTrivialInv := fun hTriv => by
    apply hNotComm
    intro x y
    calc I.mul x y = I.inv (I.mul x y) := (hTriv _).symm
      _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
      _ = I.mul y x := by rw [hTriv, hTriv]
  obtain ⟨a, ha_inv⟩ : ∃ a : X, I.inv a ≠ a := by
    by_contra hall; push Not at hall; exact hNotTriv hall
  -- A = subringClosure (nucleus ∪ {e, a})
  let G : Set X := I.toNARing.nucleus ∪ {e, a}
  let A : Set X := I.toNARing.subringClosure G
  have hA : I.toNARing.IsSubring A := I.toNARing.subringClosure_isSubring G
  have hRA : I.realAxis ⊆ A := fun r hr =>
    I.toNARing.subset_subringClosure G (Or.inl hr.1.1)
  have heA : e ∈ A := I.toNARing.subset_subringClosure G (Or.inr (Or.inl rfl))
  have haA : a ∈ A := I.toNARing.subset_subringClosure G (Or.inr (Or.inr rfl))
  have hAinv : ∀ x ∈ A, I.inv x ∈ A := by
    intro x hx
    rw [I.inv_eq_sub_trace x]
    exact hA.2.2.2.1 _ (hRA (I.trace_mem_realAxis x)) _ (hA.2.2.1 _ hx)
  have hAassoc : (I.subringInvolutiveRing hA hAinv).toNARing.IsAssoc := by
    intro x y z
    exact Subtype.ext ((I.toNARing.assoc_eq_zero_iff x.1 y.1 z.1).mp
      (hAlt.subringClosure_nucleus_pair_assoc e a x.1 x.2 y.1 y.2 z.1 z.2))
  have hAdiv : (I.subringInvolutiveRing hA hAinv).toNARing.IsDivision := by
    have hAinv_ring : (I.subringInvolutiveRing hA hAinv).toNARing.IsInvertible := by
      intro x hx
      have hx0 : x.1 ≠ I.zero := fun h => hx (Subtype.ext h)
      have hnx : I.norm x.1 ≠ I.zero :=
        I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors x.1 hx0
      have hnxR : (⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ : I.realAxis) ≠
          (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
        fun h => hnx (congrArg Subtype.val h)
      obtain ⟨u, hu, _⟩ := (hAlg ⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ hnxR
        (I.toNARing.subringNARing I.realAxis_isSubring).one).2
      have hun : I.mul u.1 (I.norm x.1) = I.one := congrArg Subtype.val hu
      refine ⟨⟨I.mul u.1 (I.inv x.1), hA.2.2.2.2 _ (hRA u.2) _ (hAinv x.1 x.2)⟩,
        Subtype.ext ?_, Subtype.ext ?_⟩
      · change I.mul x.1 (I.mul u.1 (I.inv x.1)) = I.one
        rw [← InvolutiveRing.centre_mul_assoc_mid I.toNARing u.2.1 x.1 (I.inv x.1),
          ← InvolutiveRing.centre_mul_comm I.toNARing u.2.1 x.1,
          InvolutiveRing.centre_mul_assoc_left I.toNARing u.2.1 x.1 (I.inv x.1)]
        exact hun
      · change I.mul (I.mul u.1 (I.inv x.1)) x.1 = I.one
        have hni : I.mul (I.inv x.1) x.1 = I.norm x.1 := by
          simpa only [InvolutiveRing.norm, I.inv_inv] using I.norm_inv x.1
        rw [InvolutiveRing.centre_mul_assoc_left I.toNARing u.2.1 (I.inv x.1) x.1, hni, hun]
    exact ((NARing.IsAlt.division_tfae hAassoc.isAltOp).out 3 1).mp hAinv_ring
  have hAFD : I.IsSubringFiniteDim hAlg hA hRA := by
    let := I.realAxisField hAlg
    let := I.toNARing.toAddCommGroup
    let := I.realAxisModule hAlg
    have : Module.Finite I.realAxis X := hFD_X
    exact Module.Finite.of_injective (I.subringSubmodule hAlg hA hRA).subtype Subtype.val_injective
  by_cases hAcomm : (I.subringInvolutiveRing hA hAinv).toNARing.IsComm
  · -- A is commutative, so double A to get Q = A + q · A
    have hAne : A ≠ Set.univ := fun huniv =>
      hNotComm (fun x y => congrArg Subtype.val
        (hAcomm ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩))
    obtain ⟨q, hqA, hq_sq, hq_inv, _, hq_conj⟩ :=
      I.exists_orth_elem hAlg hDiv.hasNoZeroDivisors hA hRA hAne hAFD
        (Or.inr ⟨a, haA, ha_inv⟩)
    obtain ⟨hzq, hQ, hQinv, hRQ, hIsoQ, hQFD, _⟩ :=
      I.cd_doubling_subring hAlt hDiv hA hAinv hRA hAFD hqA hq_sq hq_inv hq_conj
    have heQ : e ∈ {w | ∃ x y : A, w = I.add x.1 (I.mul q y.1)} :=
      ⟨⟨e, heA⟩, ⟨I.zero, hA.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
    have hQassoc : (I.subringInvolutiveRing hQ hQinv).toNARing.IsAssoc :=
      (hIsoQ.isAssoc_iff).mp
        (((I.subringInvolutiveRing hA hAinv).cd_isAssoc_iff hzq).mpr ⟨hAassoc, hAcomm⟩)
    have hQnotComm : ¬ (I.subringInvolutiveRing hQ hQinv).toNARing.IsComm := by
      intro hC
      have hTriv := ((I.subringInvolutiveRing hA hAinv).cd_isComm_iff hzq).mp
        ((hIsoQ.isComm_iff).mpr hC)
      exact ha_inv (congrArg Subtype.val (hTriv ⟨a, haA⟩))
    have hQdiv : (I.subringInvolutiveRing hQ hQinv).toNARing.IsDivision := by
      have hQinv_ring : (I.subringInvolutiveRing hQ hQinv).toNARing.IsInvertible := by
        intro x hx
        have hx0 : x.1 ≠ I.zero := fun h => hx (Subtype.ext h)
        have hnx : I.norm x.1 ≠ I.zero :=
          I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors x.1 hx0
        have hnxR : (⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ : I.realAxis) ≠
            (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
          fun h => hnx (congrArg Subtype.val h)
        obtain ⟨u, hu, _⟩ := (hAlg ⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ hnxR
          (I.toNARing.subringNARing I.realAxis_isSubring).one).2
        have hun : I.mul u.1 (I.norm x.1) = I.one := congrArg Subtype.val hu
        refine ⟨⟨I.mul u.1 (I.inv x.1), hQ.2.2.2.2 _ (hRQ u.2) _ (hQinv x.1 x.2)⟩,
          Subtype.ext ?_, Subtype.ext ?_⟩
        · change I.mul x.1 (I.mul u.1 (I.inv x.1)) = I.one
          rw [← InvolutiveRing.centre_mul_assoc_mid I.toNARing u.2.1 x.1 (I.inv x.1),
            ← InvolutiveRing.centre_mul_comm I.toNARing u.2.1 x.1,
            InvolutiveRing.centre_mul_assoc_left I.toNARing u.2.1 x.1 (I.inv x.1)]
          exact hun
        · change I.mul (I.mul u.1 (I.inv x.1)) x.1 = I.one
          have hni : I.mul (I.inv x.1) x.1 = I.norm x.1 := by
            simpa only [InvolutiveRing.norm, I.inv_inv] using I.norm_inv x.1
          rw [InvolutiveRing.centre_mul_assoc_left I.toNARing u.2.1 (I.inv x.1) x.1, hni, hun]
      exact ((NARing.IsAlt.division_tfae hQassoc.isAltOp).out 3 1).mp hQinv_ring
    exact ⟨_, hQ, hQinv, hRQ, heQ, hQFD, ⟨hQdiv, hQnotComm, hQassoc⟩⟩
  · exact ⟨A, hA, hAinv, hRA, heA, hAFD, ⟨hAdiv, hAcomm, hAassoc⟩⟩

/-- Theorem 31.9.3 (Schafer, 1943): Two alternative division rings are isotopic if and only if
they are isomorphic. -/
theorem isotopic_iff_isRingIso_of_isAlt_isDivision {AX : NARing X} {AY : NARing Y}
    (hAltX : AX.IsAlt) (hDX : AX.IsDivision) (hAltY : AY.IsAlt) (hDY : AY.IsDivision) :
    Nonempty (BiloopIsotopism (AX.toBiloop hDX) (AY.toBiloop hDY)) ↔ AX.IsRingIso AY := by
  constructor
  · rintro ⟨iso⟩
    obtain ⟨H, G, hG0, hH0, hG1, hHmul, hHadd⟩ :=
      iso.exists_normalized_alt_division hAltY hDY
    change G AX.zero = AY.zero at hG0
    change H AX.zero = AY.zero at hH0
    change G AX.one = AY.one at hG1
    change ∀ x y : X, H (AX.mul x y) = AY.mul (H x) (G y) at hHmul
    change ∀ x y : X, H (AX.add x y) = AY.add (H x) (H y) at hHadd
    let e : X := H.symm AY.one
    have hHe : H e = AY.one := H.apply_symm_apply AY.one
    have he0 : e ≠ AX.zero := fun h =>
      AY.zero_ne_one (by rw [← hH0, ← h, hHe])
    have hInvX : AX.IsInvertible := (hAltX.division_tfae.out 1 3).mp hDX
    have hLIX := IsLeftBol.hasNoZeroDivisors_and_isLeftInversive hInvX hAltX.isLeftBol
    have hRIX := IsRightBol.hasNoZeroDivisors_and_isRightInversive hInvX hAltX.isRightBol
    obtain ⟨einv, heeinv, heinve⟩ := hInvX e he0
    -- Claim 31.9.4
    have hC4_1 : ∀ x y : X, H (AX.mul x y) = AY.mul (H x) (H (AX.mul e y)) := by
      intro x y
      have hGy : H (AX.mul e y) = G y := by rw [hHmul e y, hHe, AY.one_mul]
      rw [hGy, hHmul x y]
    have hC4_2 : ∀ x y : X, AY.mul (H x) (H y) = H (AX.mul x (AX.mul einv y)) := by
      intro x y
      rw [hC4_1 x (AX.mul einv y), hLIX.2 einv e heinve heeinv y]
    -- Bijection Φ(x) = H(x · e)
    have hRe_bij : Function.Bijective (fun x : X => AX.mul x e) :=
      ⟨fun x₁ x₂ h => (hDX e he0 _).2.unique h rfl, fun b => (hDX e he0 b).2.exists⟩
    let Φ : X ≃ Y := (Equiv.ofBijective (fun x : X => AX.mul x e) hRe_bij).trans H
    have hΦ_apply : ∀ x : X, Φ x = H (AX.mul x e) := fun _ => rfl
    -- Claim 31.9.5: Φ is additive
    have hΦ_add : ∀ x y : X, Φ (AX.add x y) = AY.add (Φ x) (Φ y) := by
      intro x y
      simp only [hΦ_apply, AX.right_distrib, hHadd]
    -- Claim 31.9.6: Φ is multiplicative on any associative subring containing e and e⁻¹
    have hΦ_mul_assoc : ∀ (A : Set X) (hA : AX.IsSubring A), (AX.subringNARing hA).IsAssoc →
        e ∈ A → einv ∈ A → ∀ x ∈ A, ∀ y ∈ A, Φ (AX.mul x y) = AY.mul (Φ x) (Φ y) := by
      intro A hA hAass heA heinvA x hx y hy
      have hass : ∀ u ∈ A, ∀ v ∈ A, ∀ w ∈ A, AX.mul (AX.mul u v) w = AX.mul u (AX.mul v w) :=
        fun u hu v hv w hw => congrArg Subtype.val (hAass ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩)
      rw [hΦ_apply, hΦ_apply, hΦ_apply, hC4_2]
      congr 1
      calc AX.mul (AX.mul x y) e
          = AX.mul (AX.mul (AX.mul x AX.one) y) e := by rw [AX.mul_one]
        _ = AX.mul (AX.mul (AX.mul x (AX.mul e einv)) y) e := by rw [heeinv]
        _ = AX.mul (AX.mul (AX.mul (AX.mul x e) einv) y) e := by
            rw [hass x hx e heA einv heinvA]
        _ = AX.mul (AX.mul (AX.mul x e) (AX.mul einv y)) e := by
            rw [hass _ (hA.2.2.2.2 _ hx _ heA) einv heinvA y hy]
        _ = AX.mul (AX.mul x e) (AX.mul (AX.mul einv y) e) :=
            hass _ (hA.2.2.2.2 _ hx _ heA) _ (hA.2.2.2.2 _ heinvA _ hy) e heA
        _ = AX.mul (AX.mul x e) (AX.mul einv (AX.mul y e)) := by
            rw [hass einv heinvA y hy e heA]
    -- Case 1: X is associative
    by_cases hAssX : AX.IsAssoc
    · have huniv : AX.IsSubring (Set.univ : Set X) :=
        ⟨trivial, trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩
      have huniv_ass : (AX.subringNARing huniv).IsAssoc :=
        fun x y z => Subtype.ext (hAssX x.1 y.1 z.1)
      exact ⟨Φ, hΦ_add, fun x y => hΦ_mul_assoc Set.univ huniv huniv_ass trivial trivial x trivial
        y trivial⟩
    -- Case 2: X is non-associative
    obtain ⟨I, hIA, hOct, _, _⟩ := AX.skornyakov_bruck_kleinfeld hAltX hDX hAssX
    subst hIA
    have hAlg := hOct.isInvolutiveAlgebra
    -- Claim 31.9.7: e ∈ Q for a quaternion subcorps Q
    obtain ⟨Q, hQ, hQinv, hRQ, heQ, hQFD, hQquat⟩ :=
      exists_quaternion_subcorps_containing hOct e
    have heinvQ : einv ∈ Q := by
      have hne : (⟨e, heQ⟩ : Q) ≠ (I.toNARing.subringNARing hQ).zero :=
        fun h => he0 (congrArg Subtype.val h)
      obtain ⟨u, hu, _⟩ := (hQquat.1 ⟨e, heQ⟩ hne (I.toNARing.subringNARing hQ).one).1
      have heu : I.mul e u.1 = I.one := congrArg Subtype.val hu
      have hu_eq : u.1 = einv := (hDX e he0 I.one).1.unique heu heeinv
      exact hu_eq ▸ u.2
    -- Find i ∈ X \ Q with X = Q + i · Q and CD identities (Claim 31.9.8)
    have hQne : Q ≠ Set.univ := fun huniv =>
      hAssX (fun x y z => congrArg Subtype.val
        (hQquat.2.2 ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩
          ⟨z, huniv ▸ Set.mem_univ z⟩))
    have hQnotTriv : ∃ a ∈ Q, I.inv a ≠ a := by
      by_contra hall
      push Not at hall
      apply hQquat.2.1
      intro x y
      apply Subtype.ext
      calc I.mul x.1 y.1 = I.inv (I.mul x.1 y.1) := (hall _ (hQ.2.2.2.2 _ x.2 _ y.2)).symm
        _ = I.mul (I.inv y.1) (I.inv x.1) := I.inv_mul x.1 y.1
        _ = I.mul y.1 x.1 := by rw [hall y.1 y.2, hall x.1 x.2]
    obtain ⟨i, hiQ, hi_sq, hi_inv, _, hi_conj⟩ :=
      I.exists_orth_elem hAlg hDX.hasNoZeroDivisors hQ hRQ hQne hQFD (Or.inr hQnotTriv)
    obtain ⟨hzi, hQiQ, hQiQ_inv, hRQiQ, hIsoQiQ, hQiQ_FD, _⟩ :=
      I.cd_doubling_subring hAltX hDX hQ hQinv hRQ hQFD hiQ hi_sq hi_inv hi_conj
    have hQiQ_univ : {w | ∃ x y : Q, w = I.add x.1 (I.mul i y.1)} = Set.univ := by
      by_contra hne
      have hQiQ_notAssoc : ¬ (I.subringInvolutiveRing hQiQ hQiQ_inv).toNARing.IsAssoc := by
        intro hA
        exact hQquat.2.1
          (((I.subringInvolutiveRing hQ hQinv).cd_isAssoc_iff hzi).mp
            ((hIsoQiQ.isAssoc_iff).mpr hA)).2
      obtain ⟨a, haQ, ha_inv⟩ := hQnotTriv
      have haQiQ : a ∈ {w | ∃ x y : Q, w = I.add x.1 (I.mul i y.1)} :=
        ⟨⟨a, haQ⟩, ⟨I.zero, hQ.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
      obtain ⟨b, hbQiQ, hb_sq, hb_inv, _, hb_conj⟩ :=
        I.exists_orth_elem hAlg hDX.hasNoZeroDivisors hQiQ hRQiQ hne hQiQ_FD
          (Or.inr ⟨a, haQiQ, ha_inv⟩)
      obtain ⟨hzb, hB, hBinv, _, hIsoB, _, _⟩ :=
        I.cd_doubling_subring hAltX hDX hQiQ hQiQ_inv hRQiQ hQiQ_FD hbQiQ hb_sq hb_inv hb_conj
      have hB_alt : (I.subringInvolutiveRing hB hBinv).toNARing.IsAlt :=
        ⟨fun x y => Subtype.ext (hAltX.1 x.1 y.1), fun x y => Subtype.ext (hAltX.2 x.1 y.1)⟩
      exact hQiQ_notAssoc
        (((I.subringInvolutiveRing hQiQ hQiQ_inv).cd_isAlt_iff hzb).mp
          ((hIsoB.isAlt_iff).mpr hB_alt))
    -- Extract Claim 31.9.8 identities via cd_embed_in_alt
    have hi0 : i ≠ I.zero := fun h => hiQ (h ▸ hQ.1)
    let IQ := I.subringInvolutiveRing hQ hQinv
    have hziN : (⟨I.mul i i, hRQ hi_sq⟩ : Q) ∈ IQ.toNARing.nucleus :=
      fun u v => ⟨(IQ.toNARing.assoc_eq_zero_iff _ _ _).mpr (hQquat.2.2 _ _ _),
        (IQ.toNARing.assoc_eq_zero_iff _ _ _).mpr (hQquat.2.2 _ _ _),
        (IQ.toNARing.assoc_eq_zero_iff _ _ _).mpr (hQquat.2.2 _ _ _)⟩
    have hdisjQ : ∀ x y : Q, I.add x.1 (I.mul i y.1) = I.zero → x.1 = I.zero ∧ y.1 = I.zero :=
      fun x y hxy => I.subring_inter_mul_eq_zero hAlg hDX.hasNoZeroDivisors hQ hRQ hQFD hiQ
        x.2 y.2 hxy
    obtain ⟨_, hid1, hid2, hid3, _, Fcd, _, _, hFcd_apply⟩ :=
      InvolutiveRing.cd_embed_in_alt I.toNARing hAltX hQ IQ rfl (hInvX i hi0) (hRQ hi_sq) hziN
        (fun x => hi_conj x.1 x.2) hdisjQ
    -- Unpack Fcd to an equivalence Q × Q ≃ X
    let decomp : (Q × Q) ≃ X := Fcd.trans
      { toFun := Subtype.val
        invFun := fun x => ⟨x, hQiQ_univ ▸ Set.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hdecomp_apply : ∀ x y : Q, decomp (x, y) = I.add x.1 (I.mul i y.1) :=
      fun x y => hFcd_apply x y
    have hC8_1 : ∀ x y : Q, I.mul (I.mul i x.1) y.1 = I.mul i (I.mul y.1 x.1) :=
      fun x y => hid2 x y
    have hC8_2 : ∀ x y : Q, I.mul x.1 (I.mul i y.1) = I.mul i (I.mul (I.inv x.1) y.1) :=
      fun x y => hid1 x y
    have hC8_3 : ∀ x y : Q,
        I.mul (I.mul i x.1) (I.mul i y.1) = I.mul (I.mul i i) (I.mul y.1 (I.inv x.1)) :=
      fun x y => hid3 x y
    have hQass : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, I.mul (I.mul a b) c = I.mul a (I.mul b c) :=
      fun a ha b hb c hc => congrArg Subtype.val (hQquat.2.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩)
    -- Define Ψ(x₁ + i · x₂) = Φ(x₁) + Φ(i) · Φ(x₂)
    let Ψfun : X → Y := fun x =>
      let p := decomp.symm x
      AY.add (Φ p.1.1) (AY.mul (Φ i) (Φ p.2.1))
    have hΨ_decomp : ∀ x y : Q,
        Ψfun (I.add x.1 (I.mul i y.1)) = AY.add (Φ x.1) (AY.mul (Φ i) (Φ y.1)) := by
      intro x y
      have h : decomp.symm (I.add x.1 (I.mul i y.1)) = (x, y) := by
        rw [← hdecomp_apply x y, decomp.symm_apply_apply]
      simp only [Ψfun, h]
    -- Claim 31.9.10: Ψ is additive
    have hΨ_add : ∀ x y : X, Ψfun (I.add x y) = AY.add (Ψfun x) (Ψfun y) := by
      intro x y
      let p := decomp.symm x
      let q := decomp.symm y
      have hx : x = I.add p.1.1 (I.mul i p.2.1) :=
        (decomp.apply_symm_apply x).symm.trans (hdecomp_apply p.1 p.2)
      have hy : y = I.add q.1.1 (I.mul i q.2.1) :=
        (decomp.apply_symm_apply y).symm.trans (hdecomp_apply q.1 q.2)
      rw [hx, hy]
      have hsum : I.add (I.add p.1.1 (I.mul i p.2.1)) (I.add q.1.1 (I.mul i q.2.1)) =
          I.add (I.add p.1.1 q.1.1) (I.mul i (I.add p.2.1 q.2.1)) := by
        let := I.toNARing.toAddCommGroup
        rw [I.left_distrib]
        change (p.1.1 + I.mul i p.2.1) + (q.1.1 + I.mul i q.2.1) =
          (p.1.1 + q.1.1) + (I.mul i p.2.1 + I.mul i q.2.1)
        abel
      rw [hsum, hΨ_decomp ⟨_, hQ.2.2.2.1 _ p.1.2 _ q.1.2⟩ ⟨_, hQ.2.2.2.1 _ p.2.2 _ q.2.2⟩,
        hΨ_decomp p.1 p.2, hΨ_decomp q.1 q.2, hΦ_add, hΦ_add, AY.left_distrib]
      let := AY.toAddCommGroup
      change (Φ p.1.1 + Φ q.1.1) + (AY.mul (Φ i) (Φ p.2.1) + AY.mul (Φ i) (Φ q.2.1)) =
        (Φ p.1.1 + AY.mul (Φ i) (Φ p.2.1)) + (Φ q.1.1 + AY.mul (Φ i) (Φ q.2.1))
      abel
    -- Claim 31.9.11: Ψ is injective
    have hΦ0 : Φ I.zero = AY.zero := by
      rw [hΦ_apply, I.toNARing.zero_mul, hH0]
    have hΨ_inj : Function.Injective Ψfun := by
      intro x y hxy
      have hsub : Ψfun (I.toNARing.sub x y) = AY.zero := by
        have hneg : Ψfun (I.toNARing.neg y) = AY.neg (Ψfun y) :=
          AY.neg_unique (by rw [← hΨ_add, I.toNARing.add_neg_cancel,
            show I.zero = I.add (⟨I.zero, hQ.1⟩ : Q).1 (I.mul i (⟨I.zero, hQ.1⟩ : Q).1) by
              simp [I.toNARing.mul_zero, I.add_zero],
            hΨ_decomp, hΦ0, AY.mul_zero, AY.add_zero])
        rw [NARing.sub, hΨ_add, hneg, hxy, AY.add_neg_cancel]
      suffices hz : ∀ w : X, Ψfun w = AY.zero → w = I.zero from
        I.toNARing.sub_eq_zero.mp (hz _ hsub)
      intro w hw
      let p := decomp.symm w
      have hw_eq : w = I.add p.1.1 (I.mul i p.2.1) :=
        (decomp.apply_symm_apply w).symm.trans (hdecomp_apply p.1 p.2)
      rw [hw_eq, hΨ_decomp] at hw
      by_cases hp2 : p.2.1 = I.zero
      · rw [hp2, hΦ0, AY.mul_zero, AY.add_zero] at hw
        have hp1 : p.1.1 = I.zero := Φ.injective (hw.trans hΦ0.symm)
        rw [hw_eq, hp1, hp2, I.toNARing.mul_zero, I.add_zero]
      · exfalso
        have hp2_ne : p.2 ≠ (I.toNARing.subringNARing hQ).zero :=
          fun h => hp2 (congrArg Subtype.val h)
        obtain ⟨u, hu, _⟩ := (hQquat.1 p.2 hp2_ne ⟨I.toNARing.neg p.1.1, hQ.2.2.1 _ p.1.2⟩).2
        have hup : I.mul u.1 p.2.1 = I.toNARing.neg p.1.1 := congrArg Subtype.val hu
        have hΦQ : ∀ a ∈ Q, ∀ b ∈ Q, Φ (I.mul a b) = AY.mul (Φ a) (Φ b) :=
          hΦ_mul_assoc Q hQ hQquat.2.2 heQ heinvQ
        have hΦneg : Φ (I.toNARing.neg p.1.1) = AY.neg (Φ p.1.1) :=
          AY.neg_unique (by rw [← hΦ_add, I.toNARing.add_neg_cancel, hΦ0])
        have h1 : AY.mul (Φ i) (Φ p.2.1) = AY.mul (Φ u.1) (Φ p.2.1) := by
          rw [← hΦQ u.1 u.2 p.2.1 p.2.2, hup, hΦneg]
          exact AY.neg_unique hw
        have hΦp2_ne : Φ p.2.1 ≠ AY.zero := fun h => hp2 (Φ.injective (h.trans hΦ0.symm))
        have h2 : Φ i = Φ u.1 := (hDY (Φ p.2.1) hΦp2_ne _).2.unique h1 rfl
        exact hiQ (Φ.injective h2 ▸ u.2)
    -- Claim 31.9.12: Ψ is surjective
    have hΨ_surj : Function.Surjective Ψfun := by
      intro y
      let w := Φ.symm y
      let p := decomp.symm w
      have hw : w = I.add p.1.1 (I.mul i p.2.1) :=
        (decomp.apply_symm_apply w).symm.trans (hdecomp_apply p.1 p.2)
      let a : Q := ⟨I.mul (I.mul e p.2.1) einv,
        hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heQ _ p.2.2) _ heinvQ⟩
      let b : Q := ⟨I.mul (I.mul e a.1) einv,
        hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heQ _ a.2) _ heinvQ⟩
      have hia : I.mul (I.mul i e) a.1 = I.mul (I.mul i p.2.1) e := by
        rw [hC8_1 ⟨e, heQ⟩ a, hC8_1 p.2 ⟨e, heQ⟩]
        congr 1
        change I.mul (I.mul (I.mul e p.2.1) einv) e = I.mul e p.2.1
        rw [hQass _ (hQ.2.2.2.2 _ heQ _ p.2.2) einv heinvQ e heQ, heinve, I.mul_one]
      have hΦip2 : Φ (I.mul i p.2.1) = AY.mul (Φ i) (Φ b.1) := by
        rw [hΦ_apply, ← hia, hC4_1, ← hΦ_apply, hΦ_apply b.1]
        congr 2
        change I.mul e a.1 = I.mul (I.mul (I.mul e a.1) einv) e
        rw [hQass _ (hQ.2.2.2.2 _ heQ _ a.2) einv heinvQ e heQ, heinve, I.mul_one]
      refine ⟨I.add p.1.1 (I.mul i b.1), ?_⟩
      rw [hΨ_decomp p.1 b, ← hΦip2, ← hΦ_add, ← hw, Φ.apply_symm_apply]
    -- Claim 31.9.13: (Φ(i) · Φ(x)) · Φ(y) = Φ(i) · Φ(y · x) for x, y ∈ Q
    have hC13 : ∀ x y : Q,
        AY.mul (AY.mul (Φ i) (Φ x.1)) (Φ y.1) = AY.mul (Φ i) (Φ (I.mul y.1 x.1)) := by
      intro x y
      have h1 : AY.mul (Φ i) (Φ x.1) =
          H (I.mul i (I.mul (I.mul (I.mul einv x.1) e) e)) := by
        rw [hΦ_apply, hΦ_apply, hC4_2,
          hC8_1 ⟨e, heQ⟩ ⟨I.mul einv (I.mul x.1 e),
            hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ x.2 _ heQ)⟩,
          hQass einv heinvQ x.1 x.2 e heQ]
      have h2 : AY.mul (H (I.mul i (I.mul (I.mul (I.mul einv x.1) e) e))) (Φ y.1) =
          H (I.mul i (I.mul (I.mul (I.mul einv (I.mul y.1 x.1)) e) e)) := by
        rw [hΦ_apply, hC4_2,
          hC8_1 ⟨_, hQ.2.2.2.2 _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heinvQ _ x.2) _ heQ) _ heQ⟩
            ⟨_, hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ y.2 _ heQ)⟩]
        congr 2
        calc I.mul (I.mul einv (I.mul y.1 e)) (I.mul (I.mul (I.mul einv x.1) e) e)
            = I.mul (I.mul (I.mul einv y.1) e) (I.mul (I.mul (I.mul einv x.1) e) e) := by
              rw [hQass einv heinvQ y.1 y.2 e heQ]
          _ = I.mul (I.mul einv y.1) (I.mul e (I.mul (I.mul (I.mul einv x.1) e) e)) :=
              hQass _ (hQ.2.2.2.2 _ heinvQ _ y.2) e heQ _
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heinvQ _ x.2) _ heQ) _ heQ)
          _ = I.mul (I.mul einv y.1) (I.mul (I.mul (I.mul e einv) x.1) (I.mul e e)) := by
              rw [hQass (I.mul einv x.1) (hQ.2.2.2.2 _ heinvQ _ x.2) e heQ e heQ,
                ← hQass e heQ (I.mul einv x.1) (hQ.2.2.2.2 _ heinvQ _ x.2) (I.mul e e)
                  (hQ.2.2.2.2 _ heQ _ heQ),
                ← hQass e heQ einv heinvQ x.1 x.2]
          _ = I.mul (I.mul einv y.1) (I.mul x.1 (I.mul e e)) := by rw [heeinv, I.one_mul]
          _ = I.mul (I.mul (I.mul einv (I.mul y.1 x.1)) e) e := by
              rw [← hQass (I.mul einv y.1) (hQ.2.2.2.2 _ heinvQ _ y.2) x.1 x.2 (I.mul e e)
                (hQ.2.2.2.2 _ heQ _ heQ),
                hQass einv heinvQ y.1 y.2 x.1 x.2,
                ← hQass (I.mul einv (I.mul y.1 x.1))
                  (hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ y.2 _ x.2)) e heQ e heQ]
      rw [h1, h2, hΦ_apply, hΦ_apply, hC4_2,
        hC8_1 ⟨e, heQ⟩ ⟨_, hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ x.2) _ heQ)⟩,
        hQass einv heinvQ (I.mul y.1 x.1) (hQ.2.2.2.2 _ y.2 _ x.2) e heQ]
    -- Helper: e⁻¹̄ * e⁻¹ = n(e⁻¹) ∈ Z(X), and ē * e⁻¹̄ = 1
    have heinv_bar : I.mul (I.inv e) (I.inv einv) = I.one ∧
        I.mul (I.inv einv) (I.inv e) = I.one := by
      refine ⟨?_, ?_⟩
      · rw [← I.inv_mul, heinve, I.inv_one]
      · rw [← I.inv_mul, heeinv, I.inv_one]
    have hneinv_Z : I.mul (I.inv einv) einv ∈ I.toNARing.centre := by
      have h : I.mul (I.inv einv) einv = I.norm (I.inv einv) := by
        simp only [InvolutiveRing.norm, I.inv_inv]
      rw [h]; exact I.norm_mem_centre _
    -- Claim 31.9.14: Φ(x) · (Φ(i) · Φ(y)) = Φ(i) · Φ(x̄ · y) for x, y ∈ Q
    have hC14 : ∀ x y : Q,
        AY.mul (Φ x.1) (AY.mul (Φ i) (Φ y.1)) = AY.mul (Φ i) (Φ (I.mul (I.inv x.1) y.1)) := by
      intro x y
      have h1 : AY.mul (Φ i) (Φ y.1) =
          H (I.mul i (I.mul (I.mul (I.mul einv y.1) e) e)) := by
        rw [hΦ_apply, hΦ_apply, hC4_2,
          hC8_1 ⟨e, heQ⟩ ⟨_, hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ y.2 _ heQ)⟩,
          hQass einv heinvQ y.1 y.2 e heQ]
      rw [h1, hΦ_apply, hC4_2]
      let u : Q := ⟨I.mul (I.mul (I.mul einv y.1) e) e,
        hQ.2.2.2.2 _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heinvQ _ y.2) _ heQ) _ heQ⟩
      rw [hC8_2 ⟨einv, heinvQ⟩ u,
        hC8_2 ⟨I.mul x.1 e, hQ.2.2.2.2 _ x.2 _ heQ⟩ ⟨_, hQ.2.2.2.2 _ (hQinv einv heinvQ) _ u.2⟩,
        hΦ_apply, hΦ_apply, hC4_2,
        hC8_1 ⟨e, heQ⟩
        ⟨_, hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ (hQinv x.1 x.2) _ y.2) _ heQ)⟩]
      congr 2
      have hye : I.mul (I.mul einv y.1) e ∈ Q := hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heinvQ _ y.2) _ heQ
      have hxb : I.inv x.1 ∈ Q := hQinv x.1 x.2
      have heb : I.inv e ∈ Q := hQinv e heQ
      have heib : I.inv einv ∈ Q := hQinv einv heinvQ
      rw [I.inv_mul]
      calc I.mul (I.mul (I.inv e) (I.inv x.1)) (I.mul (I.inv einv)
        (I.mul (I.mul (I.mul einv y.1) e) e))
          = I.mul (I.inv e) (I.mul (I.inv x.1)
              (I.mul (I.mul (I.inv einv) einv) (I.mul (I.mul y.1 e) e))) := by
            rw [hQass (I.inv e) heb (I.inv x.1) hxb _ (hQ.2.2.2.2 _ heib _ u.2)]
            dsimp only [u]
            rw [hQass einv heinvQ y.1 y.2 e heQ,
              hQass einv heinvQ (I.mul y.1 e) (hQ.2.2.2.2 _ y.2 _ heQ) e heQ,
              ← hQass (I.inv einv) heib einv heinvQ (I.mul (I.mul y.1 e) e)
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ)]
        _ = I.mul (I.inv e) (I.mul (I.mul (I.inv einv) einv)
              (I.mul (I.inv x.1) (I.mul (I.mul y.1 e) e))) := by
            rw [← hQass (I.inv x.1) hxb _ (hQ.2.2.2.2 _ heib _ heinvQ) _
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ),
              ← InvolutiveRing.centre_mul_comm I.toNARing hneinv_Z (I.inv x.1),
              hQass _ (hQ.2.2.2.2 _ heib _ heinvQ) (I.inv x.1) hxb _
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ)]
        _ = I.mul (I.mul (I.mul (I.inv e) (I.inv einv)) einv)
              (I.mul (I.inv x.1) (I.mul (I.mul y.1 e) e)) := by
            rw [← hQass (I.inv e) heb _ (hQ.2.2.2.2 _ heib _ heinvQ) _
                (hQ.2.2.2.2 _ hxb _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ)),
              ← hQass (I.inv e) heb (I.inv einv) heib einv heinvQ]
        _ = I.mul (I.mul einv (I.mul (I.mul (I.inv x.1) y.1) e)) e := by
            rw [heinv_bar.1, I.one_mul,
              ← hQass (I.inv x.1) hxb (I.mul y.1 e) (hQ.2.2.2.2 _ y.2 _ heQ) e heQ,
              ← hQass (I.inv x.1) hxb y.1 y.2 e heQ,
              ← hQass einv heinvQ (I.mul (I.mul (I.inv x.1) y.1) e)
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ hxb _ y.2) _ heQ) e heQ]
    -- Claim 31.9.15: (Φ(i) · Φ(x)) · (Φ(i) · Φ(y)) = Φ(i² · y · x̄) for x, y ∈ Q
    have hC15 : ∀ x y : Q,
        AY.mul (AY.mul (Φ i) (Φ x.1)) (AY.mul (Φ i) (Φ y.1)) =
        Φ (I.mul (I.mul i i) (I.mul y.1 (I.inv x.1))) := by
      intro x y
      have hL : AY.mul (Φ i) (Φ x.1) =
          H (I.mul i (I.mul (I.mul (I.mul einv x.1) e) e)) := by
        rw [hΦ_apply, hΦ_apply, hC4_2,
          hC8_1 ⟨e, heQ⟩ ⟨_, hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ x.2 _ heQ)⟩,
          hQass einv heinvQ x.1 x.2 e heQ]
      have hR : AY.mul (Φ i) (Φ y.1) =
          H (I.mul i (I.mul (I.mul (I.mul einv y.1) e) e)) := by
        rw [hΦ_apply, hΦ_apply, hC4_2,
          hC8_1 ⟨e, heQ⟩ ⟨_, hQ.2.2.2.2 _ heinvQ _ (hQ.2.2.2.2 _ y.2 _ heQ)⟩,
          hQass einv heinvQ y.1 y.2 e heQ]
      rw [hL, hR, hC4_2, hΦ_apply]
      let ux : Q := ⟨I.mul (I.mul (I.mul einv x.1) e) e,
        hQ.2.2.2.2 _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heinvQ _ x.2) _ heQ) _ heQ⟩
      let uy : Q := ⟨I.mul (I.mul (I.mul einv y.1) e) e,
        hQ.2.2.2.2 _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heinvQ _ y.2) _ heQ) _ heQ⟩
      rw [hC8_2 ⟨einv, heinvQ⟩ uy,
        hC8_3 ux ⟨_, hQ.2.2.2.2 _ (hQinv einv heinvQ) _ uy.2⟩]
      congr 1
      have hxb : I.inv x.1 ∈ Q := hQinv x.1 x.2
      have heb : I.inv e ∈ Q := hQinv e heQ
      have heib : I.inv einv ∈ Q := hQinv einv heinvQ
      have hux_inv : I.inv ux.1 = I.mul (I.inv e) (I.mul (I.inv e)
        (I.mul (I.inv x.1) (I.inv einv))) := by
        change I.inv (I.mul (I.mul (I.mul einv x.1) e) e) = _
        rw [I.inv_mul, I.inv_mul, I.inv_mul]
      rw [InvolutiveRing.centre_mul_assoc_left I.toNARing hi_sq.1 _ e]
      congr 1
      rw [hux_inv]
      have hstep1 : I.mul (I.inv einv) uy.1 =
          I.mul (I.mul (I.inv einv) einv) (I.mul (I.mul y.1 e) e) := by
        change I.mul (I.inv einv) (I.mul (I.mul (I.mul einv y.1) e) e) = _
        rw [hQass einv heinvQ y.1 y.2 e heQ,
          hQass einv heinvQ (I.mul y.1 e) (hQ.2.2.2.2 _ y.2 _ heQ) e heQ,
          ← hQass (I.inv einv) heib einv heinvQ (I.mul (I.mul y.1 e) e)
            (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ)]
      dsimp only
      rw [hstep1]
      have hne_Z : I.mul e (I.inv e) ∈ I.toNARing.centre := I.norm_mem_centre e
      have hne_inv : I.mul (I.mul (I.inv einv) einv) (I.mul e (I.inv e)) = I.one := by
        rw [hQass (I.inv einv) heib einv heinvQ (I.mul e (I.inv e)) (hQ.2.2.2.2 _ heQ _ heb),
          ← hQass einv heinvQ e heQ (I.inv e) heb, heinve, I.one_mul, heinv_bar.2]
      calc I.mul (I.mul (I.mul (I.inv einv) einv) (I.mul (I.mul y.1 e) e))
              (I.mul (I.inv e) (I.mul (I.inv e) (I.mul (I.inv x.1) (I.inv einv))))
          = I.mul (I.mul (I.inv einv) einv)
              (I.mul (I.mul y.1 (I.mul e (I.mul e (I.inv e))))
                (I.mul (I.inv e) (I.mul (I.inv x.1) (I.inv einv)))) := by
            rw [hQass _ (hQ.2.2.2.2 _ heib _ heinvQ) _
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ) _
                (hQ.2.2.2.2 _ heb _ (hQ.2.2.2.2 _ heb _ (hQ.2.2.2.2 _ hxb _ heib))),
              ← hQass _ (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _ heQ) (I.inv e) heb _
                (hQ.2.2.2.2 _ heb _ (hQ.2.2.2.2 _ hxb _ heib)),
              hQass (I.mul y.1 e) (hQ.2.2.2.2 _ y.2 _ heQ) e heQ (I.inv e) heb,
              hQass y.1 y.2 e heQ (I.mul e (I.inv e)) (hQ.2.2.2.2 _ heQ _ heb)]
        _ = I.mul (I.mul (I.mul (I.inv einv) einv) (I.mul e (I.inv e)))
              (I.mul (I.mul y.1 e) (I.mul (I.inv e) (I.mul (I.inv x.1) (I.inv einv)))) := by
            rw [← InvolutiveRing.centre_mul_comm I.toNARing hne_Z e,
              ← hQass y.1 y.2 (I.mul e (I.inv e)) (hQ.2.2.2.2 _ heQ _ heb) e heQ,
              ← InvolutiveRing.centre_mul_comm I.toNARing hne_Z y.1,
              hQass _ (hQ.2.2.2.2 _ heQ _ heb) y.1 y.2 e heQ,
              hQass _ (hQ.2.2.2.2 _ heQ _ heb) (I.mul y.1 e) (hQ.2.2.2.2 _ y.2 _ heQ) _
                (hQ.2.2.2.2 _ heb _ (hQ.2.2.2.2 _ hxb _ heib)),
              ← hQass _ (hQ.2.2.2.2 _ heib _ heinvQ) _ (hQ.2.2.2.2 _ heQ _ heb) _
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ y.2 _ heQ) _
                  (hQ.2.2.2.2 _ heb _ (hQ.2.2.2.2 _ hxb _ heib)))]
        _ = I.mul (I.mul y.1 (I.mul e (I.inv e))) (I.mul (I.inv x.1) (I.inv einv)) := by
            rw [hne_inv, I.one_mul,
              ← hQass (I.mul y.1 e) (hQ.2.2.2.2 _ y.2 _ heQ) (I.inv e) heb _
                (hQ.2.2.2.2 _ hxb _ heib),
              hQass y.1 y.2 e heQ (I.inv e) heb]
        _ = I.mul (I.mul y.1 (I.inv x.1)) (I.mul (I.mul e (I.inv e)) (I.inv einv)) := by
            rw [hQass y.1 y.2 (I.mul e (I.inv e)) (hQ.2.2.2.2 _ heQ _ heb) _
                (hQ.2.2.2.2 _ hxb _ heib),
              ← hQass (I.mul e (I.inv e)) (hQ.2.2.2.2 _ heQ _ heb)
              (I.inv x.1) hxb (I.inv einv) heib,
              InvolutiveRing.centre_mul_comm I.toNARing hne_Z (I.inv x.1),
              hQass (I.inv x.1) hxb (I.mul e (I.inv e)) (hQ.2.2.2.2 _ heQ _ heb) (I.inv einv) heib,
              ← hQass y.1 y.2 (I.inv x.1) hxb _
                (hQ.2.2.2.2 _ (hQ.2.2.2.2 _ heQ _ heb) _ heib)]
        _ = I.mul (I.mul y.1 (I.inv x.1)) e := by
            rw [hQass e heQ (I.inv e) heb (I.inv einv) heib, heinv_bar.1, I.mul_one]
    -- Claim 31.9.16: Ψ(x · y) = Ψ(x) · Ψ(y) for all x, y ∈ X
    have hΨ_mul : ∀ x y : X, Ψfun (I.mul x y) = AY.mul (Ψfun x) (Ψfun y) := by
      intro x y
      let p := decomp.symm x
      let q := decomp.symm y
      have hx : x = I.add p.1.1 (I.mul i p.2.1) :=
        (decomp.apply_symm_apply x).symm.trans (hdecomp_apply p.1 p.2)
      have hy : y = I.add q.1.1 (I.mul i q.2.1) :=
        (decomp.apply_symm_apply y).symm.trans (hdecomp_apply q.1 q.2)
      rw [hx, hy]
      have hprod : I.mul (I.add p.1.1 (I.mul i p.2.1)) (I.add q.1.1 (I.mul i q.2.1)) =
          I.add (I.add (I.mul p.1.1 q.1.1) (I.mul (I.mul i i) (I.mul q.2.1 (I.inv p.2.1))))
            (I.mul i (I.add (I.mul q.1.1 p.2.1) (I.mul (I.inv p.1.1) q.2.1))) := by
        let := I.toNARing.toAddCommGroup
        rw [I.left_distrib, I.right_distrib, I.right_distrib,
          hC8_1 p.2 q.1, hC8_2 p.1 q.2, hC8_3 p.2 q.2, I.left_distrib]
        change (I.mul p.1.1 q.1.1 + I.mul i (I.mul q.1.1 p.2.1)) +
            (I.mul i (I.mul (I.inv p.1.1) q.2.1) +
              I.mul (I.mul i i) (I.mul q.2.1 (I.inv p.2.1))) =
          (I.mul p.1.1 q.1.1 + I.mul (I.mul i i) (I.mul q.2.1 (I.inv p.2.1))) +
            (I.mul i (I.mul q.1.1 p.2.1) + I.mul i (I.mul (I.inv p.1.1) q.2.1))
        abel
      have hΦQ : ∀ a ∈ Q, ∀ b ∈ Q, Φ (I.mul a b) = AY.mul (Φ a) (Φ b) :=
        hΦ_mul_assoc Q hQ hQquat.2.2 heQ heinvQ
      rw [hprod,
        hΨ_decomp
          ⟨_, hQ.2.2.2.1 _ (hQ.2.2.2.2 _ p.1.2 _ q.1.2) _
            (hQ.2.2.2.2 _ (hRQ hi_sq) _ (hQ.2.2.2.2 _ q.2.2 _ (hQinv p.2.1 p.2.2)))⟩
          ⟨_, hQ.2.2.2.1 _ (hQ.2.2.2.2 _ q.1.2 _ p.2.2) _
            (hQ.2.2.2.2 _ (hQinv p.1.1 p.1.2) _ q.2.2)⟩,
        hΨ_decomp p.1 p.2, hΨ_decomp q.1 q.2,
        hΦ_add, hΦ_add, AY.left_distrib, AY.left_distrib, AY.right_distrib, AY.right_distrib,
        hΦQ p.1.1 p.1.2 q.1.1 q.1.2, ← hC15 p.2 q.2, ← hC13 p.2 q.1, ← hC14 p.1 q.2]
      let := AY.toAddCommGroup
      change (AY.mul (Φ p.1.1) (Φ q.1.1) +
            AY.mul (AY.mul (Φ i) (Φ p.2.1)) (AY.mul (Φ i) (Φ q.2.1))) +
          (AY.mul (AY.mul (Φ i) (Φ p.2.1)) (Φ q.1.1) +
            AY.mul (Φ p.1.1) (AY.mul (Φ i) (Φ q.2.1))) =
        (AY.mul (Φ p.1.1) (Φ q.1.1) + AY.mul (AY.mul (Φ i) (Φ p.2.1)) (Φ q.1.1)) +
          (AY.mul (Φ p.1.1) (AY.mul (Φ i) (Φ q.2.1)) +
            AY.mul (AY.mul (Φ i) (Φ p.2.1)) (AY.mul (Φ i) (Φ q.2.1)))
      abel
    exact ⟨Equiv.ofBijective Ψfun ⟨hΨ_inj, hΨ_surj⟩, hΨ_add, hΨ_mul⟩
  · rintro ⟨Ψ, hΨa, hΨm⟩
    exact ⟨⟨Ψ, Ψ, Ψ, fun x y z => by
      change Ψ (AX.add (AX.mul x y) z) = AY.add (AY.mul (Ψ x) (Ψ y)) (Ψ z)
      rw [hΨa, hΨm]⟩⟩

end NARing

end Liner
