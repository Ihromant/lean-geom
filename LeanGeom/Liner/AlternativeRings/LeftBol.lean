import Mathlib.Data.List.TFAE
import LeanGeom.Liner.AlternativeRings.Artin

/-!
# Alternativity of Left-Bol Rings (§30.4)

Formalization of Chapter 30, Section 30.4:
- Theorem 30.4.1 (Mikheev): `[a, b, [a, b, c]] = [a, b] · [a, b, c]`,
  `[a, b, [a, b]]² = 0`, and `[a, b, a]⁴ = 0` in every left-Bol ring
- Left-inversive and right-inversive rings (Def 30.4.2)
- Corollaries 30.4.3 and 30.4.4: invertible left-(right-)Bol rings have no zero divisors
  and are left-(right-)inversive
- Theorem 30.4.5: for an alternative ring, division ↔ uniquely invertible ↔ invertible
- Reduced rings, Theorem 30.4.7, Corollary 30.4.8, and Corollary 30.4.9
-/

universe u

namespace Liner

namespace NARing

variable {R : Type u} (A : NARing R)

/-! ### Mikheev's Theorem 30.4.1 -/

/-- Left multiplication by `a` as an additive endomorphism of `(R, +)`. -/
noncomputable def leftMulEnd (a : R) : @AddMonoid.End R A.toAddCommGroup.toAddZero :=
  letI : AddCommGroup R := A.toAddCommGroup
  { toFun := fun x => A.mul a x
    map_zero' := A.mul_zero a
    map_add' := fun x y => A.left_distrib a x y }

private lemma leftMulEnd_apply (a x : R) : A.leftMulEnd a x = A.mul a x := rfl

private lemma leftMulEnd_one_apply (a : R) : A.leftMulEnd a A.one = a :=
  A.mul_one a

private lemma leftMulEnd_zero :
    A.leftMulEnd A.zero = @Zero.zero (@AddMonoid.End R A.toAddCommGroup.toAddZero) _ := by
  let : AddCommGroup R := A.toAddCommGroup
  ext x
  exact A.zero_mul x

private lemma leftMulEnd_one :
    A.leftMulEnd A.one = @One.one (@AddMonoid.End R A.toAddCommGroup.toAddZero) _ := by
  let : AddCommGroup R := A.toAddCommGroup
  ext x
  exact A.one_mul x

private lemma leftMulEnd_add (a b : R) :
    A.leftMulEnd (A.add a b) =
      @HAdd.hAdd (@AddMonoid.End R A.toAddCommGroup.toAddZero) _ _ _
        (A.leftMulEnd a) (A.leftMulEnd b) := by
  let : AddCommGroup R := A.toAddCommGroup
  ext x
  exact A.right_distrib a b x

private lemma leftMulEnd_sub (a b : R) :
    A.leftMulEnd (A.sub a b) =
      @HSub.hSub (@AddMonoid.End R A.toAddCommGroup.toAddZero) _ _ _
        (A.leftMulEnd a) (A.leftMulEnd b) := by
  let : AddCommGroup R := A.toAddCommGroup
  ext x
  exact A.sub_mul a b x

private lemma eq_leftMulEnd_apply_one
    {T : @AddMonoid.End R A.toAddCommGroup.toAddZero}
    (hT : T ∈ Set.range A.leftMulEnd) : T = A.leftMulEnd (T A.one) := by
  obtain ⟨c, rfl⟩ := hT
  rw [A.leftMulEnd_one_apply]

/-- **Theorem 30.4.1 (Mikheev, 1969).** Every elements `a, b, c` of a left-Bol ring `A` satisfy:
1. `[a, b, [a, b, c]] = [a, b] · [a, b, c]`,
2. `[a, b, [a, b]]² = 0`,
3. `([a, b, a] · [a, b, a]) · ([a, b, a] · [a, b, a]) = 0`. -/
theorem IsLeftBol.mikheev {A : NARing R} (hLB : A.IsLeftBol) (a b c : R) :
    A.assoc a b (A.assoc a b c) = A.mul (A.comm a b) (A.assoc a b c) ∧
    A.mul (A.assoc a b (A.comm a b)) (A.assoc a b (A.comm a b)) = A.zero ∧
    A.mul (A.mul (A.assoc a b a) (A.assoc a b a))
          (A.mul (A.assoc a b a) (A.assoc a b a)) = A.zero := by
  let : AddCommGroup R := A.toAddCommGroup
  have hadd_mul : ∀ f g h : AddMonoid.End R, (f + g) * h = f * h + g * h := fun _ _ _ => rfl
  have hmul_add : ∀ f g h : AddMonoid.End R, f * (g + h) = f * g + f * h := fun f g h => by
    ext u; exact map_add f (g u) (h u)
  have hsub_mul : ∀ f g h : AddMonoid.End R, (f - g) * h = f * h - g * h := fun _ _ _ => rfl
  have hmul_sub : ∀ f g h : AddMonoid.End R, f * (g - h) = f * g - f * h := fun f g h => by
    ext u; exact map_sub f (g u) (h u)
  have hmul_assoc : ∀ f g h : AddMonoid.End R, f * g * h = f * (g * h) := fun _ _ _ => rfl
  have hmul_zero : ∀ f : AddMonoid.End R, f * 0 = 0 := fun f => by ext u; exact map_zero f
  have hzero_mul : ∀ f : AddMonoid.End R, 0 * f = 0 := fun _ => rfl
  have hmul_neg : ∀ f g : AddMonoid.End R, f * (-g) = -(f * g) := fun f g => by
    ext u; exact map_neg f (g u)
  have hneg_mul : ∀ f g : AddMonoid.End R, (-f) * g = -(f * g) := fun _ _ => rfl
  let S : Set (AddMonoid.End R) := Set.range A.leftMulEnd
  have hS_one : (1 : AddMonoid.End R) ∈ S := ⟨A.one, A.leftMulEnd_one⟩
  have hS_add : ∀ {X Y : AddMonoid.End R}, X ∈ S → Y ∈ S → X + Y ∈ S := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨A.add x y, A.leftMulEnd_add x y⟩
  have hS_sub : ∀ {X Y : AddMonoid.End R}, X ∈ S → Y ∈ S → X - Y ∈ S := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨A.sub x y, A.leftMulEnd_sub x y⟩
  have hS_jordan : ∀ {X Y : AddMonoid.End R}, X ∈ S → Y ∈ S → X * Y * X ∈ S := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨A.mul x (A.mul y x), ?_⟩
    ext z
    exact (hLB x y z).symm
  have hS_triple : ∀ {X Y Z : AddMonoid.End R}, X ∈ S → Y ∈ S → Z ∈ S →
      X * Y * Z + Z * Y * X ∈ S := by
    intro X Y Z hX hY hZ
    have heq : X * Y * Z + Z * Y * X =
        (X + Z) * Y * (X + Z) - X * Y * X - Z * Y * Z := by
      simp only [add_mul, mul_add, mul_assoc]
      abel
    rw [heq]
    exact hS_sub (hS_sub (hS_jordan (hS_add hX hZ) hY) (hS_jordan hX hY)) (hS_jordan hZ hY)
  have hS_sq : ∀ {X : AddMonoid.End R}, X ∈ S → X * X ∈ S := by
    intro X hX
    have heq : X * X = X * 1 * X := rfl
    rw [heq]
    exact hS_jordan hX hS_one
  have hS_anti : ∀ {X Y : AddMonoid.End R}, X ∈ S → Y ∈ S → X * Y + Y * X ∈ S := by
    intro X Y hX hY
    have heq : X * Y + Y * X = (X + Y) * (X + Y) - X * X - Y * Y := by
      simp only [add_mul, mul_add]
      abel
    rw [heq]
    exact hS_sub (hS_sub (hS_sq (hS_add hX hY)) (hS_sq hX)) (hS_sq hY)
  have hS_p : ∀ {X Y Z : AddMonoid.End R}, X ∈ S → Y ∈ S → Z ∈ S →
      (Z - X * Y) * (Z - Y * X) ∈ S := by
    intro X Y Z hX hY hZ
    have heq : (Z - X * Y) * (Z - Y * X) =
        Z * Z - (X * Y * Z + Z * Y * X) + X * (Y * Y) * X := by
      simp only [hsub_mul, hmul_sub, hmul_assoc]
      abel
    rw [heq]
    exact hS_add (hS_sub (hS_sq hZ) (hS_triple hX hY hZ)) (hS_jordan hX (hS_sq hY))
  have hS_q : ∀ {X Y Z : AddMonoid.End R}, X ∈ S → Y ∈ S → Z ∈ S →
      (Z - X * Y) * X * (Z - Y * X) ∈ S := by
    intro X Y Z hX hY hZ
    have heq : (Z - X * Y) * X * (Z - Y * X) =
        Z * X * Z - ((X * Y * X) * Z + Z * (X * Y * X)) + X * (Y * X * Y) * X := by
      simp only [hsub_mul, hmul_sub, hmul_assoc]
      abel
    rw [heq]
    exact hS_add (hS_sub (hS_jordan hZ hX) (hS_anti (hS_jordan hX hY) hZ))
      (hS_jordan hX (hS_jordan hY hX))
  have hS_r : ∀ {X Y Z W : AddMonoid.End R}, X ∈ S → Y ∈ S → Z ∈ S → W ∈ S →
      (Z - X * Y) * W + W * (Z - Y * X) ∈ S := by
    intro X Y Z W hX hY hZ hW
    have heq : (Z - X * Y) * W + W * (Z - Y * X) =
        (Z * W + W * Z) - (X * Y * W + W * Y * X) := by
      simp only [hsub_mul, hmul_sub, hmul_assoc]
      abel
    rw [heq]
    exact hS_sub (hS_anti hZ hW) (hS_triple hX hY hW)
  have hS_s : ∀ {X Y Z W : AddMonoid.End R}, X ∈ S → Y ∈ S → Z ∈ S → W ∈ S →
      X * (Z - Y * X) * W + W * (Z - X * Y) * X ∈ S := by
    intro X Y Z W hX hY hZ hW
    have heq : X * (Z - Y * X) * W + W * (Z - X * Y) * X =
        (X * Z * W + W * Z * X) - ((X * Y * X) * W + W * (X * Y * X)) := by
      simp only [hsub_mul, hmul_sub, hmul_assoc]
      abel
    rw [heq]
    exact hS_sub (hS_triple hX hZ hW) (hS_anti (hS_jordan hX hY) hW)
  let La : AddMonoid.End R := A.leftMulEnd a
  let Lb : AddMonoid.End R := A.leftMulEnd b
  let Lab : AddMonoid.End R := A.leftMulEnd (A.mul a b)
  let Lba : AddMonoid.End R := A.leftMulEnd (A.mul b a)
  have hLa : La ∈ S := ⟨a, rfl⟩
  have hLb : Lb ∈ S := ⟨b, rfl⟩
  have hLab : Lab ∈ S := ⟨A.mul a b, rfl⟩
  let F : AddMonoid.End R := Lab - La * Lb
  let G : AddMonoid.End R := Lab - Lb * La
  have hF_apply : ∀ x : R, F x = A.assoc a b x := fun _ => rfl
  have hF_one : F A.one = A.zero := by
    rw [hF_apply, A.assoc_eq_zero_iff, A.mul_one, A.mul_one]
  have hG_one : G A.one = A.comm a b := by
    change A.sub (A.mul (A.mul a b) A.one) (A.mul b (A.mul a A.one)) = A.comm a b
    rw [A.mul_one, A.mul_one, comm]
  have hF_eq_neg : F = -(Lba - Lb * La) := by
    ext x
    have h := hLB.assoc_add_swap_left a b x
    exact eq_neg_of_add_eq_zero_left h
  have hFG_add : F + G = A.leftMulEnd (A.comm a b) := by
    rw [hF_eq_neg]
    have h1 : -(Lba - Lb * La) + (Lab - Lb * La) = Lab - Lba := by abel
    rw [h1]
    exact (A.leftMulEnd_sub (A.mul a b) (A.mul b a)).symm
  have hGF_mem : G * F ∈ S := hS_p hLb hLa hLab
  have hGF_zero : G * F = 0 := by
    rw [A.eq_leftMulEnd_apply_one hGF_mem]
    change A.leftMulEnd (G (F A.one)) = 0
    rw [hF_one]
    change A.leftMulEnd (G 0) = 0
    rw [map_zero]
    exact A.leftMulEnd_zero
  -- (1) [a, b, [a, b, c]] = [a, b] · [a, b, c]
  have h1 : A.assoc a b (A.assoc a b c) = A.mul (A.comm a b) (A.assoc a b c) := by
    have hFF : A.leftMulEnd (A.comm a b) * F - F * F = 0 := by
      have heq : A.leftMulEnd (A.comm a b) * F - F * F = G * F := by
        rw [← hFG_add, hadd_mul]
        abel
      rw [heq, hGF_zero]
    have hFF_eq : F * F = A.leftMulEnd (A.comm a b) * F :=
      (_root_.sub_eq_zero.mp hFF).symm
    exact congrArg (fun T : AddMonoid.End R => T c) hFF_eq
  -- (2) [a, b, [a, b]]² = 0
  have hFG_mem : F * G ∈ S := hS_p hLa hLb hLab
  have hFG_eq : F * G = A.leftMulEnd (A.assoc a b (A.comm a b)) := by
    rw [A.eq_leftMulEnd_apply_one hFG_mem]
    change A.leftMulEnd (F (G A.one)) = _
    rw [hG_one, hF_apply]
  have h2 : A.mul (A.assoc a b (A.comm a b)) (A.assoc a b (A.comm a b)) = A.zero := by
    have hsq : (F * G) * (F * G) = 0 := by
      calc (F * G) * (F * G) = F * (G * F) * G := by simp only [hmul_assoc]
        _ = F * 0 * G := by rw [hGF_zero]
        _ = 0 := by simp only [hmul_zero, hzero_mul]
    have hval := congrArg (fun T : AddMonoid.End R => T A.one) hsq
    rw [hFG_eq] at hval
    change A.mul (A.assoc a b (A.comm a b)) (A.mul (A.assoc a b (A.comm a b)) A.one) = A.zero
      at hval
    rw [A.mul_one] at hval
    exact hval
  -- (3) ([a, b, a] · [a, b, a]) · ([a, b, a] · [a, b, a]) = 0
  let d : R := A.assoc a b a
  let Ld : AddMonoid.End R := A.leftMulEnd d
  have hLd : Ld ∈ S := ⟨d, rfl⟩
  have hGd : G d = A.zero := by
    have h := congrArg (fun T : AddMonoid.End R => T a) hGF_zero
    exact h
  have hi : G * Ld + Ld * F = 0 := by
    have hmem : G * Ld + Ld * F ∈ S := hS_r hLb hLa hLab hLd
    rw [A.eq_leftMulEnd_apply_one hmem]
    have hval : (G * Ld + Ld * F) A.one = A.zero := by
      change A.add (G (Ld A.one)) (Ld (F A.one)) = A.zero
      rw [A.leftMulEnd_one_apply, hGd, hF_one, A.leftMulEnd_apply, A.mul_zero, A.add_zero]
    rw [hval]
    exact A.leftMulEnd_zero
  have hii : Ld * F * G * Ld = 0 := by
    have hmem : Ld * (F * G) * Ld ∈ S := hS_jordan hLd hFG_mem
    have hmem' : Ld * F * G * Ld ∈ S := by simpa only [mul_assoc] using hmem
    rw [A.eq_leftMulEnd_apply_one hmem']
    have hval : (Ld * F * G * Ld) A.one = A.zero := by
      change Ld (F (G (Ld A.one))) = A.zero
      rw [A.leftMulEnd_one_apply, hGd]
      change Ld (F 0) = 0
      rw [map_zero, map_zero]
    rw [hval]
    exact A.leftMulEnd_zero
  have hiii : Ld * F * La * G * Ld = 0 := by
    have hmem : Ld * (F * La * G) * Ld ∈ S := hS_jordan hLd (hS_q hLa hLb hLab)
    have hmem' : Ld * F * La * G * Ld ∈ S := by simpa only [mul_assoc] using hmem
    rw [A.eq_leftMulEnd_apply_one hmem']
    have hval : (Ld * F * La * G * Ld) A.one = A.zero := by
      change Ld (F (La (G (Ld A.one)))) = A.zero
      rw [A.leftMulEnd_one_apply, hGd]
      change Ld (F (La 0)) = 0
      rw [map_zero, map_zero, map_zero]
    rw [hval]
    exact A.leftMulEnd_zero
  have hiv : La * G * Ld + Ld * F * La = Ld * Ld := by
    have hmem : La * G * Ld + Ld * F * La ∈ S := hS_s hLa hLb hLab hLd
    rw [A.eq_leftMulEnd_apply_one hmem]
    have hval : (La * G * Ld + Ld * F * La) A.one = A.mul d d := by
      change A.add (La (G (Ld A.one))) (Ld (F (La A.one))) = A.mul d d
      rw [A.leftMulEnd_one_apply, hGd, A.leftMulEnd_apply, A.mul_zero, A.zero_add,
          A.leftMulEnd_one_apply, hF_apply, A.leftMulEnd_apply]
    rw [hval]
    ext x
    exact (A.assoc_eq_zero_iff d d x).mp (hLB.assoc_self_left d x)
  have hLd3F : Ld * Ld * Ld * F = 0 := by
    have hLdF : Ld * F = -(G * Ld) := eq_neg_of_add_eq_zero_right hi
    have hGLd : G * Ld = -(Ld * F) := eq_neg_of_add_eq_zero_left hi
    calc Ld * Ld * Ld * F
        = (Ld * Ld) * (Ld * F) := by simp only [hmul_assoc]
      _ = (Ld * Ld) * (-(G * Ld)) := by rw [hLdF]
      _ = -((La * G * Ld + Ld * F * La) * G * Ld) := by
            rw [← hiv, hmul_neg]
            simp only [hmul_assoc]
      _ = -(La * (G * Ld) * G * Ld) - (Ld * F * La * G * Ld) := by
            simp only [hadd_mul, hmul_assoc]
            abel
      _ = -(La * (-(Ld * F)) * G * Ld) - 0 := by rw [hGLd, hiii]
      _ = La * (Ld * F * G * Ld) := by simp only [hmul_neg, hneg_mul, neg_neg, sub_zero, hmul_assoc]
      _ = 0 := by rw [hii, hmul_zero]
  have h3 : A.mul (A.mul d d) (A.mul d d) = A.zero := by
    have hval := congrArg (fun T : AddMonoid.End R => T a) hLd3F
    change A.mul d (A.mul d (A.mul d d)) = A.zero at hval
    have hdd : A.mul (A.mul d d) (A.mul d d) = A.mul d (A.mul d (A.mul d d)) :=
      (A.assoc_eq_zero_iff d d (A.mul d d)).mp (hLB.assoc_self_left d (A.mul d d))
    rw [hdd]
    exact hval
  exact ⟨h1, h2, h3⟩

/-! ### Left-(Right-)inversive rings and Corollaries 30.4.3–30.4.4 -/

/-- A ring is left-inversive if every `a ≠ 0` has `b` with `b · (a · x) = x` for all `x`
(Def 30.4.2). -/
def IsLeftInversive : Prop :=
  ∀ a : R, a ≠ A.zero → ∃ b : R, ∀ x : R, A.mul b (A.mul a x) = x

/-- A ring is right-inversive if every `a ≠ 0` has `b` with `(x · a) · b = x` for all `x`
(Def 30.4.2). -/
def IsRightInversive : Prop :=
  ∀ a : R, a ≠ A.zero → ∃ b : R, ∀ x : R, A.mul (A.mul x a) b = x

/-- **Corollary 30.4.3.** If an invertible ring `A` is left-Bol, then `A` has no zero divisors
and is left-inversive (with any two-sided inverse acting as a left inverse). -/
theorem IsLeftBol.hasNoZeroDivisors_and_isLeftInversive {A : NARing R}
    (hInv : A.IsInvertible) (hLB : A.IsLeftBol) :
    A.HasNoZeroDivisors ∧
    (∀ a b : R, A.mul a b = A.one → A.mul b a = A.one → ∀ x : R, A.mul b (A.mul a x) = x) := by
  have hNZD : A.HasNoZeroDivisors := by
    rw [A.hasNoZeroDivisors_iff]
    intro b c hbc
    by_contra h
    push Not at h
    obtain ⟨hb, hc⟩ := h
    obtain ⟨a, hab, hba⟩ := hInv b hb
    have hcomm : A.comm a b = A.zero := by
      rw [A.comm_eq_zero_iff, hab, hba]
    have hassoc : A.assoc a b c = c := by
      let : AddCommGroup R := A.toAddCommGroup
      rw [assoc, hba, A.one_mul, hbc, A.mul_zero]
      exact sub_zero c
    have hM := (hLB.mikheev a b c).1
    rw [hassoc, hassoc, hcomm, A.zero_mul] at hM
    exact hc hM
  refine ⟨hNZD, ?_⟩
  intro a b hab hba x
  have ha : a ≠ A.zero := fun h0 => A.zero_ne_one (by rw [← hab, h0, A.zero_mul])
  have hL : A.mul a (A.mul b (A.mul a x)) = A.mul a x := by
    rw [hLB a b x, hba, A.mul_one]
  have hsub : A.mul a (A.sub (A.mul b (A.mul a x)) x) = A.zero := by
    rw [A.mul_sub, hL]
    exact A.sub_eq_zero.mpr rfl
  exact A.sub_eq_zero.mp (((A.hasNoZeroDivisors_iff.mp hNZD) _ _ hsub).resolve_left ha)

lemma IsLeftBol.isLeftInversive {A : NARing R} (hInv : A.IsInvertible) (hLB : A.IsLeftBol) :
    A.IsLeftInversive := by
  have h := (hLB.hasNoZeroDivisors_and_isLeftInversive hInv).2
  intro a ha
  obtain ⟨b, hab, hba⟩ := hInv a ha
  exact ⟨b, h a b hab hba⟩

/-- **Corollary 30.4.4.** If an invertible ring `A` is right-Bol, then `A` has no zero divisors
and is right-inversive (with any two-sided inverse acting as a right inverse). -/
theorem IsRightBol.hasNoZeroDivisors_and_isRightInversive {A : NARing R}
    (hInv : A.IsInvertible) (hRB : A.IsRightBol) :
    A.HasNoZeroDivisors ∧
    (∀ a b : R, A.mul a b = A.one → A.mul b a = A.one → ∀ x : R, A.mul (A.mul x a) b = x) := by
  have hInvOp : A.op.IsInvertible := fun a ha => by
    obtain ⟨b, hab, hba⟩ := hInv a ha
    exact ⟨b, hba, hab⟩
  have hLBOp : A.op.IsLeftBol := fun a b x => hRB x a b
  obtain ⟨hNZDOp, hRight⟩ := hLBOp.hasNoZeroDivisors_and_isLeftInversive hInvOp
  refine ⟨?_, fun a b hab hba x => hRight a b hba hab x⟩
  rw [A.hasNoZeroDivisors_iff]
  intro x y hxy
  exact ((A.op.hasNoZeroDivisors_iff.mp hNZDOp) y x hxy).symm

lemma IsRightBol.isRightInversive {A : NARing R} (hInv : A.IsInvertible) (hRB : A.IsRightBol) :
    A.IsRightInversive := by
  have h := (hRB.hasNoZeroDivisors_and_isRightInversive hInv).2
  intro a ha
  obtain ⟨b, hab, hba⟩ := hInv a ha
  exact ⟨b, h a b hab hba⟩

/-! ### Theorem 30.4.5 -/

/-- **Theorem 30.4.5.** For an alternative ring `A`, the following are equivalent:
1. `A` is a division ring;
2. `A` is uniquely invertible;
3. `A` is invertible. -/
theorem IsAlt.division_tfae {A : NARing R} (hA : A.IsAlt) :
    List.TFAE [A.IsDivision, A.IsUniquelyInvertible, A.IsInvertible] := by
  tfae_have 1 → 2 := by
    intro hDiv a ha
    obtain ⟨b, hab, hb_u⟩ := (hDiv a ha A.one).1
    have hb0 : b ≠ A.zero := fun h0 => A.zero_ne_one (by rw [← hab, h0, A.mul_zero])
    have hassoc : A.mul (A.mul b a) b = A.mul b (A.mul a b) :=
      (A.assoc_eq_zero_iff b a b).mp (hA.subringClosure_nucleus_pair_assoc a b
        b (A.subset_subringClosure _ (Or.inr (Or.inr rfl)))
        a (A.subset_subringClosure _ (Or.inr (Or.inl rfl)))
        b (A.subset_subringClosure _ (Or.inr (Or.inr rfl))))
    rw [hab, A.mul_one] at hassoc
    have hba : A.mul b a = A.one :=
      (hDiv b hb0 b).2.unique hassoc (A.one_mul b)
    exact ⟨b, ⟨hab, hba⟩, fun c ⟨hc1, _⟩ => hb_u c hc1⟩
  tfae_have 2 → 3 := fun hUI a ha => (hUI a ha).exists
  tfae_have 3 → 1 := by
    intro hInv
    have hL := (IsLeftBol.hasNoZeroDivisors_and_isLeftInversive hInv hA.isLeftBol).2
    have hR := (IsRightBol.hasNoZeroDivisors_and_isRightInversive hInv hA.isRightBol).2
    have hInversive : A.IsInversive := fun a ha => by
      obtain ⟨b, hab, hba⟩ := hInv a ha
      exact ⟨b, fun x => ⟨hL a b hab hba x, hR a b hab hba x⟩⟩
    exact hInversive.isDivision_and_isReversive.1
  tfae_finish

/-! ### Reduced rings, Theorem 30.4.7, and Corollaries 30.4.8–30.4.9 -/

/-- A ring `A` is reduced if `a = 0 ↔ a · a = 0` for all `a` (§30.4). -/
def IsReduced : Prop :=
  ∀ a : R, a = A.zero ↔ A.mul a a = A.zero

lemma HasNoZeroDivisors.isReduced {A : NARing R} (hNZD : A.HasNoZeroDivisors) : A.IsReduced := by
  intro a
  constructor
  · intro h
    rw [h, A.zero_mul]
  · intro h
    rcases (A.hasNoZeroDivisors_iff.mp hNZD) a a h with h0 | h0 <;> exact h0

/-- **Theorem 30.4.7.** A reduced ring is alternative if and only if it is left-Bol. -/
theorem isAlt_iff_isLeftBol_of_isReduced {A : NARing R} (hRed : A.IsReduced) :
    A.IsAlt ↔ A.IsLeftBol := by
  constructor
  · exact IsAlt.isLeftBol
  · intro hLB
    refine ⟨fun a b => (A.assoc_eq_zero_iff a a b).mp (hLB.assoc_self_left a b), ?_⟩
    intro b a
    have h4 := (hLB.mikheev a b a).2.2
    have h2 : A.mul (A.assoc a b a) (A.assoc a b a) = A.zero := (hRed _).mpr h4
    have h0 : A.assoc a b a = A.zero := (hRed _).mpr h2
    have hswap := hLB.assoc_add_swap_left a b a
    rw [h0, A.zero_add] at hswap
    exact ((A.assoc_eq_zero_iff b a a).mp hswap).symm

/-- **Corollary 30.4.8.** A reduced ring is alternative if and only if it is right-Bol. -/
theorem isAlt_iff_isRightBol_of_isReduced {A : NARing R} (hRed : A.IsReduced) :
    A.IsAlt ↔ A.IsRightBol := by
  constructor
  · exact IsAlt.isRightBol
  · intro hRB
    have hRedOp : A.op.IsReduced := fun a => hRed a
    have hLBOp : A.op.IsLeftBol := fun a b x => hRB x a b
    have hAltOp : A.op.IsAlt := (isAlt_iff_isLeftBol_of_isReduced hRedOp).mpr hLBOp
    exact ⟨fun a b => hAltOp.2 b a, fun a b => hAltOp.1 b a⟩

/-- **Corollary 30.4.9.** For an invertible ring `A`, the following are equivalent:
1. `A` is alternative;
2. `A` is Bol;
3. `A` is left-Bol;
4. `A` is right-Bol. -/
theorem isAlt_tfae_of_isInvertible {A : NARing R} (hInv : A.IsInvertible) :
    List.TFAE [A.IsAlt, A.IsBol, A.IsLeftBol, A.IsRightBol] := by
  tfae_have 1 ↔ 2 := A.isAlt_iff_isBol
  tfae_have 2 → 3 := fun hB => hB.1
  tfae_have 2 → 4 := fun hB => hB.2
  tfae_have 3 → 1 := fun hLB =>
    (isAlt_iff_isLeftBol_of_isReduced
      (hLB.hasNoZeroDivisors_and_isLeftInversive hInv).1.isReduced).mpr hLB
  tfae_have 4 → 1 := fun hRB =>
    (isAlt_iff_isRightBol_of_isReduced
      (hRB.hasNoZeroDivisors_and_isRightInversive hInv).1.isReduced).mpr hRB
  tfae_finish

end NARing

end Liner
