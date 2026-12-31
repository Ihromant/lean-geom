import LeanGeom.Liner.InvolutiveRings.Basic

/-!
# The Cayley-Dickson Process (§31.3)

This file formalizes the Cayley-Dickson doubling construction `cd I z hz` over an arbitrary
involutive ring `I` and real element `z ∈ I.realAxis` (Theorem 31.3.1, Claims 31.3.2–31.3.7),
and proves that Cayley-Dickson multiplication arises naturally inside any alternative ring
(Proposition 31.3.8).

## Main Definitions
- `Liner.InvolutiveRing.cd` (Thm 31.3.1)
- `Liner.InvolutiveRing.cdRealSecond` (Thm 31.3.1, `S(R)`)
-/

namespace Liner

universe u

namespace InvolutiveRing

variable {R : Type u}

/-! ### §31.3 Theorem 31.3.1: The Cayley-Dickson extension -/

/-- The underlying non-associative ring of the Cayley-Dickson extension `CD(R, z)`. -/
def cdNARing (I : InvolutiveRing R) (z : R) : NARing (R × R) where
  add p q := (I.add p.1 q.1, I.add p.2 q.2)
  mul p q := (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2))),
    I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2))
  zero := (I.zero, I.zero)
  one := (I.one, I.zero)
  zero_ne_one h := I.zero_ne_one (congrArg Prod.fst h)
  add_assoc p q r := Prod.ext (I.add_assoc p.1 q.1 r.1) (I.add_assoc p.2 q.2 r.2)
  add_zero p := Prod.ext (I.add_zero p.1) (I.add_zero p.2)
  zero_add p := Prod.ext (I.zero_add p.1) (I.zero_add p.2)
  exists_add_inv p :=
    ⟨(I.toNARing.neg p.1, I.toNARing.neg p.2),
      Prod.ext (I.toNARing.add_neg_cancel p.1) (I.toNARing.add_neg_cancel p.2),
      Prod.ext (I.toNARing.neg_add_cancel p.1) (I.toNARing.neg_add_cancel p.2)⟩
  mul_one p := Prod.ext
    (by simp [I.mul_one, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero])
    (by simp [I.toNARing.mul_zero, I.one_mul, I.zero_add])
  one_mul p := Prod.ext
    (by simp [I.one_mul, I.inv_zero, I.toNARing.mul_zero, I.add_zero])
    (by simp [I.inv_one, I.one_mul, I.toNARing.mul_zero, I.add_zero])
  left_distrib a p q := by
    let := I.toNARing.toAddCommGroup
    apply Prod.ext
    · simp only [I.left_distrib, I.right_distrib]
      change (I.mul a.1 p.1 + I.mul a.1 q.1) +
          (I.mul z (I.mul p.2 (I.inv a.2)) + I.mul z (I.mul q.2 (I.inv a.2))) =
        (I.mul a.1 p.1 + I.mul z (I.mul p.2 (I.inv a.2))) +
          (I.mul a.1 q.1 + I.mul z (I.mul q.2 (I.inv a.2)))
      abel
    · simp only [I.left_distrib, I.right_distrib]
      change (I.mul (I.inv a.1) p.2 + I.mul (I.inv a.1) q.2) +
          (I.mul p.1 a.2 + I.mul q.1 a.2) =
        (I.mul (I.inv a.1) p.2 + I.mul p.1 a.2) +
          (I.mul (I.inv a.1) q.2 + I.mul q.1 a.2)
      abel
  right_distrib p q b := by
    let := I.toNARing.toAddCommGroup
    apply Prod.ext
    · simp only [I.inv_add, I.left_distrib, I.right_distrib]
      change (I.mul p.1 b.1 + I.mul q.1 b.1) +
          (I.mul z (I.mul b.2 (I.inv p.2)) + I.mul z (I.mul b.2 (I.inv q.2))) =
        (I.mul p.1 b.1 + I.mul z (I.mul b.2 (I.inv p.2))) +
          (I.mul q.1 b.1 + I.mul z (I.mul b.2 (I.inv q.2)))
      abel
    · simp only [I.inv_add, I.left_distrib, I.right_distrib]
      change (I.mul (I.inv p.1) b.2 + I.mul (I.inv q.1) b.2) +
          (I.mul b.1 p.2 + I.mul b.1 q.2) =
        (I.mul (I.inv p.1) b.2 + I.mul b.1 p.2) +
          (I.mul (I.inv q.1) b.2 + I.mul b.1 q.2)
      abel

/-- Helper: `(c, 0)` lies in the centre of `CD(R, z)` whenever `c ∈ ℝ(R)`. -/
lemma realAxis_fst_mem_cd_centre (I : InvolutiveRing R) {z c : R}
    (hc : c ∈ I.realAxis) :
    (c, I.zero) ∈ (I.cdNARing z).centre := by
  have hcZ := hc.1
  have hcI := hc.2
  have hmulL : ∀ p : R × R, (I.cdNARing z).mul (c, I.zero) p = (I.mul c p.1, I.mul c p.2) := by
    intro p
    exact Prod.ext
      (by simp [cdNARing, I.inv_zero, I.toNARing.mul_zero, I.add_zero])
      (by simp [cdNARing, hcI, I.toNARing.mul_zero, I.add_zero])
  have hmulR : ∀ p : R × R, (I.cdNARing z).mul p (c, I.zero) = (I.mul p.1 c, I.mul c p.2) := by
    intro p
    exact Prod.ext
      (by simp [cdNARing, I.toNARing.zero_mul, I.toNARing.mul_zero, I.add_zero])
      (by simp [cdNARing, I.toNARing.mul_zero, I.zero_add])
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [(I.cdNARing z).assoc_eq_zero_iff]
      simp only [hmulL]
      apply Prod.ext
      · change I.add (I.mul (I.mul c p.1) q.1)
            (I.mul z (I.mul q.2 (I.inv (I.mul c p.2)))) =
          I.mul c (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2))))
        rw [I.left_distrib, I.inv_mul, hcI,
          centre_mul_assoc_left I.toNARing hcZ,
          ← centre_mul_assoc_right I.toNARing hcZ,
          ← centre_mul_assoc_right I.toNARing hcZ,
          centre_mul_comm I.toNARing hcZ (I.mul z (I.mul q.2 (I.inv p.2)))]
      · change I.add (I.mul (I.inv (I.mul c p.1)) q.2) (I.mul q.1 (I.mul c p.2)) =
          I.mul c (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2))
        rw [I.left_distrib, I.inv_mul, hcI,
          ← centre_mul_comm I.toNARing hcZ (I.inv p.1),
          centre_mul_assoc_left I.toNARing hcZ,
          ← centre_mul_assoc_mid I.toNARing hcZ q.1 p.2,
          ← centre_mul_comm I.toNARing hcZ q.1,
          centre_mul_assoc_left I.toNARing hcZ]
    · rw [(I.cdNARing z).assoc_eq_zero_iff]
      simp only [hmulR, hmulL]
      apply Prod.ext
      · change I.add (I.mul (I.mul p.1 c) q.1)
            (I.mul z (I.mul q.2 (I.inv (I.mul c p.2)))) =
          I.add (I.mul p.1 (I.mul c q.1))
            (I.mul z (I.mul (I.mul c q.2) (I.inv p.2)))
        rw [centre_mul_assoc_mid I.toNARing hcZ, I.inv_mul, hcI,
          centre_mul_assoc_left I.toNARing hcZ,
          ← centre_mul_assoc_right I.toNARing hcZ,
          centre_mul_comm I.toNARing hcZ (I.mul q.2 (I.inv p.2)),
          ← centre_mul_comm I.toNARing hcZ]
      · change I.add (I.mul (I.inv (I.mul p.1 c)) q.2) (I.mul q.1 (I.mul c p.2)) =
          I.add (I.mul (I.inv p.1) (I.mul c q.2)) (I.mul (I.mul c q.1) p.2)
        rw [I.inv_mul, hcI,
          centre_mul_comm I.toNARing hcZ (I.inv p.1),
          centre_mul_assoc_mid I.toNARing hcZ (I.inv p.1) q.2,
          ← centre_mul_assoc_mid I.toNARing hcZ q.1 p.2,
          ← centre_mul_comm I.toNARing hcZ q.1]
    · rw [(I.cdNARing z).assoc_eq_zero_iff]
      simp only [hmulR]
      apply Prod.ext
      · change I.mul (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))) c =
          I.add (I.mul p.1 (I.mul q.1 c))
            (I.mul z (I.mul (I.mul c q.2) (I.inv p.2)))
        rw [I.right_distrib, centre_mul_assoc_right I.toNARing hcZ,
          centre_mul_assoc_left I.toNARing hcZ,
          centre_mul_comm I.toNARing hcZ (I.mul q.2 (I.inv p.2)),
          centre_mul_assoc_right I.toNARing hcZ]
      · change I.mul c (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)) =
          I.add (I.mul (I.inv p.1) (I.mul c q.2)) (I.mul (I.mul q.1 c) p.2)
        rw [I.left_distrib, ← centre_mul_assoc_mid I.toNARing hcZ,
          ← centre_mul_comm I.toNARing hcZ (I.inv p.1),
          centre_mul_assoc_left I.toNARing hcZ,
          ← centre_mul_comm I.toNARing hcZ q.1,
          centre_mul_assoc_left I.toNARing hcZ]
  · rw [(I.cdNARing z).comm_eq_zero_iff, hmulL, hmulR]
    exact Prod.ext (centre_mul_comm I.toNARing hcZ p.1) rfl

/-- Theorem 31.3.1 (part 1): The Cayley-Dickson extension `CD(R, z)` is an involutive ring. -/
noncomputable def cd (I : InvolutiveRing R) (z : R) (hz : z ∈ I.realAxis) :
    InvolutiveRing (R × R) where
  toNARing := I.cdNARing z
  inv p := (I.inv p.1, I.toNARing.neg p.2)
  inv_add p q := by
    let := I.toNARing.toAddCommGroup
    exact Prod.ext (I.inv_add p.1 q.1) (neg_add p.2 q.2)
  inv_mul p q := by
    let := I.toNARing.toAddCommGroup
    apply Prod.ext
    · change I.inv (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))) =
        I.add (I.mul (I.inv q.1) (I.inv p.1))
          (I.mul z (I.mul (I.toNARing.neg p.2) (I.inv (I.toNARing.neg q.2))))
      rw [I.inv_add, I.inv_mul, I.inv_mul, I.inv_mul, I.inv_inv, hz.2,
        centre_mul_comm I.toNARing hz.1, I.inv_neg, I.toNARing.mul_neg,
        I.toNARing.neg_mul, I.toNARing.neg_mul, I.toNARing.neg_mul]
      have hnn : I.toNARing.neg (I.toNARing.neg (I.mul (I.mul p.2 (I.inv q.2)) z)) =
          I.mul (I.mul p.2 (I.inv q.2)) z := neg_neg _
      rw [hnn]
    · change I.toNARing.neg (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)) =
        I.add (I.mul (I.inv (I.inv q.1)) (I.toNARing.neg p.2))
          (I.mul (I.inv p.1) (I.toNARing.neg q.2))
      rw [I.inv_inv, I.toNARing.mul_neg, I.toNARing.mul_neg]
      change -(I.mul (I.inv p.1) q.2 + I.mul q.1 p.2) =
        -I.mul q.1 p.2 + -I.mul (I.inv p.1) q.2
      abel
  inv_inv p := by
    let := I.toNARing.toAddCommGroup
    exact Prod.ext (I.inv_inv p.1) (neg_neg p.2)
  norm_mem_centre p := by
    have hnorm : (I.cdNARing z).mul p (I.inv p.1, I.toNARing.neg p.2) =
        (I.toNARing.sub (I.norm p.1) (I.mul z (I.norm p.2)), I.zero) := by
      apply Prod.ext
      · change I.add (I.mul p.1 (I.inv p.1)) (I.mul z (I.mul (I.toNARing.neg p.2) (I.inv p.2))) =
          I.toNARing.sub (I.norm p.1) (I.mul z (I.norm p.2))
        rw [I.toNARing.neg_mul, I.toNARing.mul_neg]
        rfl
      · change I.add (I.mul (I.inv p.1) (I.toNARing.neg p.2)) (I.mul (I.inv p.1) p.2) = I.zero
        rw [I.toNARing.mul_neg, I.toNARing.neg_add_cancel]
    rw [hnorm]
    exact I.realAxis_fst_mem_cd_centre
      (I.realAxis_isSubring.2.2.2.1 _ (I.norm_mem_realAxis p.1) _
        (I.realAxis_isSubring.2.2.1 _
          (I.realAxis_isSubring.2.2.2.2 _ hz _ (I.norm_mem_realAxis p.2))))
  trace_mem_centre p := by
    have htr : (I.cdNARing z).add p (I.inv p.1, I.toNARing.neg p.2) = (I.trace p.1, I.zero) :=
      Prod.ext rfl (I.toNARing.add_neg_cancel p.2)
    rw [htr]
    exact I.realAxis_fst_mem_cd_centre (I.trace_mem_realAxis p.1)

lemma cd_norm (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) (p : R × R) :
    (I.cd z hz).norm p = (I.toNARing.sub (I.norm p.1) (I.mul z (I.norm p.2)), I.zero) := by
  apply Prod.ext
  · change I.add (I.mul p.1 (I.inv p.1)) (I.mul z (I.mul (I.toNARing.neg p.2) (I.inv p.2))) =
      I.toNARing.sub (I.norm p.1) (I.mul z (I.norm p.2))
    rw [I.toNARing.neg_mul, I.toNARing.mul_neg]; rfl
  · change I.add (I.mul (I.inv p.1) (I.toNARing.neg p.2)) (I.mul (I.inv p.1) p.2) = I.zero
    rw [I.toNARing.mul_neg, I.toNARing.neg_add_cancel]

lemma cd_trace (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) (p : R × R) :
    (I.cd z hz).trace p = (I.trace p.1, I.zero) :=
  Prod.ext rfl (I.toNARing.add_neg_cancel p.2)

/-- The set `S(R)` characterizing the second coordinate of `ℝ(CD(R, z))` (Theorem 31.3.1). -/
def cdRealSecond (I : InvolutiveRing R) (z : R) : Set R :=
  {y | I.add y y = I.zero ∧
    (∀ a : R, I.mul (I.inv a) y = I.mul a y) ∧
    (∀ a b : R, I.mul a (I.mul b y) = I.mul (I.mul a b) y) ∧
    (∀ a : R, I.mul z (I.mul a y) = I.mul z (I.mul (I.inv y) a))}

/-- Claim 31.3.2: Every element `(x, y) ∈ ℝ(CD(R, z))` belongs to `ℝ(R) × S(R)`. -/
lemma cd_realAxis_subset (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).realAxis ⊆ I.realAxis ×ˢ I.cdRealSecond z := by
  rintro ⟨x, y⟩ ⟨hC, hInv⟩
  have h1 : I.inv x = x := congrArg Prod.fst hInv
  have h2 : I.add y y = I.zero := by
    have hneg : I.toNARing.neg y = y := congrArg Prod.snd hInv
    simpa [hneg] using I.toNARing.neg_add_cancel y
  have hC1 : ∀ a b : R,
      I.mul (I.mul a b) x = I.mul a (I.mul b x) ∧
      I.mul (I.mul a x) b = I.mul a (I.mul x b) ∧
      I.mul (I.mul x a) b = I.mul x (I.mul a b) := by
    intro a b
    have hR := ((I.cdNARing z).assoc_eq_zero_iff (a, I.zero) (b, I.zero) (x, y)).mp
      (hC.1 (a, I.zero) (b, I.zero)).2.2
    have hM := ((I.cdNARing z).assoc_eq_zero_iff (a, I.zero) (x, y) (b, I.zero)).mp
      (hC.1 (a, I.zero) (b, I.zero)).2.1
    have hL := ((I.cdNARing z).assoc_eq_zero_iff (x, y) (a, I.zero) (b, I.zero)).mp
      (hC.1 (a, I.zero) (b, I.zero)).1
    exact ⟨by simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero] using congrArg Prod.fst hR,
      by simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero] using congrArg Prod.fst hM,
      by simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero] using congrArg Prod.fst hL⟩
  have hcomm_a : ∀ a : R, I.mul x a = I.mul a x ∧ I.mul (I.inv a) y = I.mul a y := by
    intro a
    have hc := ((I.cdNARing z).comm_eq_zero_iff (x, y) (a, I.zero)).mp (hC.2 (a, I.zero))
    exact ⟨by simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero] using congrArg Prod.fst hc,
      by simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero, I.zero_add] using (congrArg Prod.snd hc).symm⟩
  have hxR : x ∈ I.realAxis := by
    refine ⟨⟨fun a b => ?_, fun a => ?_⟩, h1⟩
    · exact ⟨(I.toNARing.assoc_eq_zero_iff x a b).mpr (hC1 a b).2.2,
        (I.toNARing.assoc_eq_zero_iff a x b).mpr (hC1 a b).2.1,
        (I.toNARing.assoc_eq_zero_iff a b x).mpr (hC1 a b).1⟩
    · exact (I.toNARing.comm_eq_zero_iff x a).mpr (hcomm_a a).1
  have hay : ∀ a : R, I.mul (I.inv a) y = I.mul a y := fun a => (hcomm_a a).2
  have haby : ∀ a b : R, I.mul a (I.mul b y) = I.mul (I.mul a b) y := by
    intro a b
    have hL' := ((I.cdNARing z).assoc_eq_zero_iff (x, y) (a, I.zero) (b, I.zero)).mp
      (hC.1 (a, I.zero) (b, I.zero)).1
    have hsndL : I.mul b (I.mul a y) = I.mul (I.mul a b) y := by
      simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero, I.zero_add] using congrArg Prod.snd hL'
    have hM' := ((I.cdNARing z).assoc_eq_zero_iff (I.inv a, I.zero) (x, y) (b, I.zero)).mp
      (hC.1 (I.inv a, I.zero) (b, I.zero)).2.1
    have hsndM : I.mul b (I.mul a y) = I.mul a (I.mul b y) := by
      simpa [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
        I.add_zero, I.zero_add, I.inv_inv] using congrArg Prod.snd hM'
    exact hsndM.symm.trans hsndL
  have hzy : I.mul z y = I.mul z (I.inv y) := by
    have hc := ((I.cdNARing z).comm_eq_zero_iff (x, y) (I.zero, I.one)).mp (hC.2 (I.zero, I.one))
    have hfst := congrArg Prod.fst hc
    simp only [cdNARing, I.toNARing.mul_zero, I.toNARing.zero_mul, I.zero_add,
      I.one_mul, I.inv_one, I.mul_one] at hfst
    exact hfst.symm
  have hzay : ∀ a : R, I.mul z (I.mul a y) = I.mul z (I.mul (I.inv y) a) := by
    intro a
    have hA := ((I.cdNARing z).assoc_eq_zero_iff (a, I.zero) (I.zero, I.one) (x, y)).mp
      (hC.1 (a, I.zero) (I.zero, I.one)).2.2
    have hfst := congrArg Prod.fst hA
    simp only [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.toNARing.mul_zero,
      I.add_zero, I.zero_add, I.inv_one, I.mul_one, I.inv_inv] at hfst
    have hzy_a : I.mul a (I.mul z y) = I.mul z (I.mul a y) := by
      rw [← centre_mul_assoc_mid I.toNARing hz.1, ← centre_mul_comm I.toNARing hz.1 a,
        centre_mul_assoc_left I.toNARing hz.1]
    rw [hzy_a] at hfst
    have hzy2 : I.mul z (I.mul y a) = I.mul z (I.mul (I.inv y) a) := by
      rw [← centre_mul_assoc_left I.toNARing hz.1, hzy,
        centre_mul_assoc_left I.toNARing hz.1]
    exact hfst.symm.trans hzy2
  exact ⟨hxR, h2, hay, haby, hzay⟩

/-- Claim 31.3.3: Associativity identities for `z` and `y ∈ S(R)`. -/
lemma cdRealSecond_assoc (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)
    {y : R} (hy : y ∈ I.cdRealSecond z) (a b : R) :
    I.mul z (I.mul (I.mul y a) b) = I.mul z (I.mul y (I.mul a b)) ∧
    I.mul z (I.mul y (I.mul a b)) = I.mul z (I.mul a (I.mul y b)) ∧
    I.mul z (I.mul a (I.mul y b)) = I.mul z (I.mul (I.mul a y) b) := by
  have hy_one : I.mul z y = I.mul z (I.inv y) := by
    simpa [I.one_mul, I.mul_one] using hy.2.2.2 I.one
  have hy_comm : ∀ c : R, I.mul z (I.mul c y) = I.mul z (I.mul y c) := by
    intro c
    rw [hy.2.2.2 c, ← centre_mul_assoc_left I.toNARing hz.1, ← hy_one,
      centre_mul_assoc_left I.toNARing hz.1]
  have hinv_assoc : ∀ u v : R, I.mul (I.inv y) (I.mul u v) = I.mul (I.mul (I.inv y) u) v := by
    intro u v
    have h := hy.2.2.1 (I.inv v) (I.inv u)
    have h' := congrArg I.inv h
    simp only [I.inv_mul, I.inv_inv] at h'
    exact h'.symm
  have h1 : I.mul z (I.mul (I.mul y a) b) = I.mul z (I.mul y (I.mul a b)) := by
    calc I.mul z (I.mul (I.mul y a) b)
        = I.mul (I.mul z (I.mul y a)) b := (centre_mul_assoc_left I.toNARing hz.1 _ _).symm
      _ = I.mul (I.mul z (I.mul (I.inv y) a)) b := by rw [← hy_comm a, hy.2.2.2 a]
      _ = I.mul z (I.mul (I.mul (I.inv y) a) b) := centre_mul_assoc_left I.toNARing hz.1 _ _
      _ = I.mul z (I.mul (I.inv y) (I.mul a b)) := by rw [hinv_assoc a b]
      _ = I.mul z (I.mul y (I.mul a b)) := by rw [← hy.2.2.2 (I.mul a b), hy_comm]
  have h2 : I.mul z (I.mul y (I.mul a b)) = I.mul z (I.mul a (I.mul y b)) := by
    calc I.mul z (I.mul y (I.mul a b))
        = I.mul z (I.mul (I.mul a b) y) := (hy_comm (I.mul a b)).symm
      _ = I.mul z (I.mul a (I.mul b y)) := by rw [hy.2.2.1 a b]
      _ = I.mul a (I.mul z (I.mul b y)) := by
            rw [← centre_mul_assoc_left I.toNARing hz.1, centre_mul_comm I.toNARing hz.1 a,
              centre_mul_assoc_mid I.toNARing hz.1]
      _ = I.mul a (I.mul z (I.mul y b)) := by rw [hy_comm b]
      _ = I.mul z (I.mul a (I.mul y b)) := by
            rw [← centre_mul_assoc_mid I.toNARing hz.1, ← centre_mul_comm I.toNARing hz.1 a,
              centre_mul_assoc_left I.toNARing hz.1]
  have h3 : I.mul z (I.mul a (I.mul y b)) = I.mul z (I.mul (I.mul a y) b) := by
    calc I.mul z (I.mul a (I.mul y b))
        = I.mul z (I.mul (I.mul y a) b) := (h1.trans h2).symm
      _ = I.mul (I.mul z (I.mul y a)) b := (centre_mul_assoc_left I.toNARing hz.1 _ _).symm
      _ = I.mul (I.mul z (I.mul a y)) b := by rw [← hy_comm a]
      _ = I.mul z (I.mul (I.mul a y) b) := centre_mul_assoc_left I.toNARing hz.1 _ _
  exact ⟨h1, h2, h3⟩

/-- Claim 31.3.4: `ℝ(R) × S(R) ⊆ ℝ(CD(R, z))`. -/
lemma subset_cd_realAxis (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    I.realAxis ×ˢ I.cdRealSecond z ⊆ (I.cd z hz).realAxis := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hneg_y : I.toNARing.neg y = y := (I.toNARing.neg_unique hy.1).symm
  have hinv_xy : (I.cd z hz).inv (x, y) = (x, y) := Prod.ext hx.2 hneg_y
  have hy_one : I.mul z y = I.mul z (I.inv y) := by
    simpa [I.one_mul, I.mul_one] using hy.2.2.2 I.one
  have hy_comm : ∀ c : R, I.mul z (I.mul c y) = I.mul z (I.mul y c) := by
    intro c
    rw [hy.2.2.2 c, ← centre_mul_assoc_left I.toNARing hz.1, ← hy_one,
      centre_mul_assoc_left I.toNARing hz.1]
  have hy_inv_r : ∀ c : R, I.mul z (I.mul c (I.inv y)) = I.mul z (I.mul c y) := by
    intro c
    rw [← centre_mul_assoc_left I.toNARing hz.1 c (I.inv y),
      centre_mul_comm I.toNARing hz.1 c,
      centre_mul_assoc_mid I.toNARing hz.1 c (I.inv y), ← hy_one,
      ← centre_mul_assoc_mid I.toNARing hz.1 c y,
      ← centre_mul_comm I.toNARing hz.1 c,
      centre_mul_assoc_left I.toNARing hz.1 c y]
  have hy_inv_l : ∀ c : R, I.mul z (I.mul (I.inv y) c) = I.mul z (I.mul y c) := by
    intro c
    rw [← centre_mul_assoc_left I.toNARing hz.1, ← hy_one,
      centre_mul_assoc_left I.toNARing hz.1]
  have hy_mul_comm : ∀ a b : R, I.mul (I.mul a b) y = I.mul (I.mul b a) y := by
    intro a b
    calc I.mul (I.mul a b) y = I.mul (I.inv (I.mul a b)) y := (hy.2.1 _).symm
      _ = I.mul (I.mul (I.inv b) (I.inv a)) y := by rw [I.inv_mul]
      _ = I.mul (I.inv b) (I.mul (I.inv a) y) := (hy.2.2.1 _ _).symm
      _ = I.mul (I.inv b) (I.mul a y) := by rw [hy.2.1]
      _ = I.mul (I.mul (I.inv b) a) y := hy.2.2.1 _ _
      _ = I.mul (I.inv (I.mul (I.inv b) a)) y := (hy.2.1 _).symm
      _ = I.mul (I.mul (I.inv a) b) y := by rw [I.inv_mul, I.inv_inv]
      _ = I.mul (I.inv a) (I.mul b y) := (hy.2.2.1 _ _).symm
      _ = I.mul (I.inv a) (I.mul (I.inv b) y) := by rw [hy.2.1]
      _ = I.mul (I.mul (I.inv a) (I.inv b)) y := hy.2.2.1 _ _
      _ = I.mul (I.inv (I.mul b a)) y := by rw [I.inv_mul]
      _ = I.mul (I.mul b a) y := hy.2.1 _
  have hy_z_assoc := I.cdRealSecond_assoc hz hy
  have h0y_centre : (I.zero, y) ∈ (I.cdNARing z).centre := by
    have hmulL : ∀ p : R × R, (I.cdNARing z).mul (I.zero, y) p =
        (I.mul z (I.mul p.2 (I.inv y)), I.mul p.1 y) := by
      intro p
      exact Prod.ext
        (by simp [cdNARing, I.toNARing.zero_mul, I.zero_add])
        (by simp [cdNARing, I.inv_zero, I.toNARing.zero_mul, I.zero_add])
    have hmulR : ∀ p : R × R, (I.cdNARing z).mul p (I.zero, y) =
        (I.mul z (I.mul y (I.inv p.2)), I.mul p.1 y) := by
      intro p
      exact Prod.ext
        (by simp [cdNARing, I.toNARing.mul_zero, I.zero_add])
        (by simp [cdNARing, I.toNARing.zero_mul, I.add_zero, hy.2.1])
    refine ⟨fun p q => ?_, fun p => ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [(I.cdNARing z).assoc_eq_zero_iff]
        simp only [hmulL]
        apply Prod.ext
        · change I.add (I.mul (I.mul z (I.mul p.2 (I.inv y))) q.1)
              (I.mul z (I.mul q.2 (I.inv (I.mul p.1 y)))) =
            I.mul z (I.mul (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)) (I.inv y))
          rw [I.right_distrib, I.left_distrib, hy_inv_r, hy_inv_r, I.inv_mul]
          have hs1 : I.mul (I.mul z (I.mul p.2 (I.inv y))) q.1 =
              I.mul z (I.mul (I.mul q.1 p.2) y) := by
            rw [hy_inv_r, centre_mul_assoc_left I.toNARing hz.1,
              ← (hy_z_assoc p.2 q.1).2.2, ← (hy_z_assoc p.2 q.1).2.1,
              ← hy_comm, hy_mul_comm p.2 q.1]
          have hs2 : I.mul z (I.mul q.2 (I.mul (I.inv y) (I.inv p.1))) =
              I.mul z (I.mul (I.mul (I.inv p.1) q.2) y) := by
            have hstep : I.mul z (I.mul q.2 (I.mul (I.inv y) (I.inv p.1))) =
                I.mul z (I.mul q.2 (I.mul y (I.inv p.1))) := by
              rw [← centre_mul_assoc_left I.toNARing hz.1 q.2 (I.mul (I.inv y) (I.inv p.1)),
                centre_mul_comm I.toNARing hz.1 q.2,
                centre_mul_assoc_mid I.toNARing hz.1 q.2 (I.mul (I.inv y) (I.inv p.1)),
                hy_inv_l (I.inv p.1),
                ← centre_mul_assoc_mid I.toNARing hz.1 q.2 (I.mul y (I.inv p.1)),
                ← centre_mul_comm I.toNARing hz.1 q.2,
                centre_mul_assoc_left I.toNARing hz.1 q.2 (I.mul y (I.inv p.1))]
            rw [hstep, ← (hy_z_assoc q.2 (I.inv p.1)).2.1,
              ← hy_comm, hy_mul_comm q.2 (I.inv p.1)]
          rw [← hy_inv_r p.2, hs1, hs2, hy_inv_r, I.toNARing.add_comm]
        · change I.add (I.mul (I.inv (I.mul z (I.mul p.2 (I.inv y)))) q.2)
              (I.mul q.1 (I.mul p.1 y)) =
            I.mul (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))) y
          rw [I.right_distrib, I.inv_mul, I.inv_mul, I.inv_inv, hz.2,
            hy.2.2.1 q.1 p.1, hy_mul_comm q.1 p.1,
            centre_mul_assoc_left I.toNARing hz.1,
            ← centre_mul_comm I.toNARing hz.1 (I.mul y (I.inv p.2)),
            centre_mul_assoc_left I.toNARing hz.1,
            (hy_z_assoc (I.inv p.2) q.2).1, ← hy_comm, hy_mul_comm (I.inv p.2) q.2,
            I.toNARing.add_comm]
      · rw [(I.cdNARing z).assoc_eq_zero_iff]
        simp only [hmulR, hmulL]
        apply Prod.ext
        · change I.add (I.mul (I.mul z (I.mul y (I.inv p.2))) q.1)
              (I.mul z (I.mul q.2 (I.inv (I.mul p.1 y)))) =
            I.add (I.mul p.1 (I.mul z (I.mul q.2 (I.inv y))))
              (I.mul z (I.mul (I.mul q.1 y) (I.inv p.2)))
          rw [centre_mul_assoc_left I.toNARing hz.1,
            (hy_z_assoc (I.inv p.2) q.1).1, ← hy_comm,
            hy_mul_comm (I.inv p.2) q.1, (hy_z_assoc q.1 (I.inv p.2)).2.2.symm,
            (hy_z_assoc q.1 (I.inv p.2)).2.1.symm, hy_comm,
            I.inv_mul, hy_inv_r q.2,
            ← centre_mul_assoc_mid I.toNARing hz.1 p.1,
            ← centre_mul_comm I.toNARing hz.1 p.1,
            centre_mul_assoc_left I.toNARing hz.1]
          have hstep : I.mul z (I.mul q.2 (I.mul (I.inv y) (I.inv p.1))) =
              I.mul z (I.mul p.1 (I.mul q.2 y)) := by
            have h1 : I.mul z (I.mul q.2 (I.mul (I.inv y) (I.inv p.1))) =
                I.mul z (I.mul q.2 (I.mul y (I.inv p.1))) := by
              rw [← centre_mul_assoc_left I.toNARing hz.1 q.2 (I.mul (I.inv y) (I.inv p.1)),
                centre_mul_comm I.toNARing hz.1 q.2,
                centre_mul_assoc_mid I.toNARing hz.1 q.2 (I.mul (I.inv y) (I.inv p.1)),
                hy_inv_l (I.inv p.1),
                ← centre_mul_assoc_mid I.toNARing hz.1 q.2 (I.mul y (I.inv p.1)),
                ← centre_mul_comm I.toNARing hz.1 q.2,
                centre_mul_assoc_left I.toNARing hz.1 q.2 (I.mul y (I.inv p.1))]
            rw [h1, ← (hy_z_assoc q.2 (I.inv p.1)).2.1, ← hy_comm,
              ← hy.2.2.1 q.2 (I.inv p.1), hy.2.1 p.1, hy.2.2.1 q.2 p.1,
              hy_mul_comm q.2 p.1, ← hy.2.2.1 p.1 q.2]
          rw [hstep, I.toNARing.add_comm]
        · change I.add (I.mul (I.inv (I.mul z (I.mul y (I.inv p.2)))) q.2)
              (I.mul q.1 (I.mul p.1 y)) =
            I.add (I.mul (I.inv p.1) (I.mul q.1 y))
              (I.mul (I.mul z (I.mul q.2 (I.inv y))) p.2)
          rw [I.inv_mul, I.inv_mul, I.inv_inv, hz.2,
            ← centre_mul_comm I.toNARing hz.1 (I.mul p.2 (I.inv y)),
            hy.2.2.1 (I.inv p.1) q.1, hy_mul_comm (I.inv p.1) q.1,
            ← hy.2.2.1 q.1 (I.inv p.1), hy.2.1 p.1,
            hy_inv_r p.2, centre_mul_assoc_left I.toNARing hz.1,
            ← (hy_z_assoc p.2 q.2).2.2, ← (hy_z_assoc p.2 q.2).2.1,
            ← hy_comm, hy_mul_comm p.2 q.2, hy_comm,
            (hy_z_assoc q.2 p.2).2.1, (hy_z_assoc q.2 p.2).2.2,
            ← centre_mul_assoc_left I.toNARing hz.1, ← hy_inv_r q.2,
            I.toNARing.add_comm]
      · rw [(I.cdNARing z).assoc_eq_zero_iff]
        simp only [hmulR]
        apply Prod.ext
        · change I.mul z (I.mul y (I.inv (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)))) =
            I.add (I.mul p.1 (I.mul z (I.mul y (I.inv q.2))))
              (I.mul z (I.mul (I.mul q.1 y) (I.inv p.2)))
          rw [I.inv_add, I.left_distrib, I.left_distrib, I.inv_mul, I.inv_mul, I.inv_inv,
            ← centre_mul_assoc_mid I.toNARing hz.1 p.1,
            ← centre_mul_comm I.toNARing hz.1 p.1,
            centre_mul_assoc_left I.toNARing hz.1,
            ← (hy_z_assoc p.1 (I.inv q.2)).2.1,
            ← hy_comm (I.mul p.1 (I.inv q.2)),
            hy_mul_comm p.1 (I.inv q.2),
            hy_comm (I.mul (I.inv q.2) p.1),
            ← (hy_z_assoc q.1 (I.inv p.2)).2.2,
            ← (hy_z_assoc q.1 (I.inv p.2)).2.1,
            ← hy_comm (I.mul q.1 (I.inv p.2)),
            hy_mul_comm q.1 (I.inv p.2),
            ← hy.2.2.1 (I.inv p.2) q.1,
            ← hy.2.1 q.1,
            hy.2.2.1 (I.inv p.2) (I.inv q.1),
            hy_comm (I.mul (I.inv p.2) (I.inv q.1))]
        · change I.mul (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))) y =
            I.add (I.mul (I.inv p.1) (I.mul q.1 y))
              (I.mul (I.mul z (I.mul y (I.inv q.2))) p.2)
          rw [I.right_distrib,
            hy.2.2.1 (I.inv p.1) q.1, hy_mul_comm (I.inv p.1) q.1,
            ← hy.2.2.1 q.1 (I.inv p.1), hy.2.1 p.1,
            hy.2.2.1 q.1 p.1, hy_mul_comm q.1 p.1,
            centre_mul_assoc_left I.toNARing hz.1,
            centre_mul_assoc_left I.toNARing hz.1,
            (hy_z_assoc (I.inv q.2) p.2).1, ← hy_comm (I.mul (I.inv q.2) p.2),
            ← hy.2.2.1 (I.inv q.2) p.2, ← hy.2.1 p.2,
            hy.2.2.1 (I.inv q.2) (I.inv p.2), hy_mul_comm (I.inv q.2) (I.inv p.2),
            ← hy.2.2.1 (I.inv p.2) (I.inv q.2), hy.2.1 q.2,
            hy.2.2.1 (I.inv p.2) q.2, hy_mul_comm (I.inv p.2) q.2]
    · rw [(I.cdNARing z).comm_eq_zero_iff, hmulL, hmulR]
      refine Prod.ext ?_ rfl
      rw [hy_inv_r, ← hy_comm (I.inv p.2), hy.2.1]
  have hxy_split : (x, y) = (I.cdNARing z).add (x, I.zero) (I.zero, y) :=
    Prod.ext (I.add_zero x).symm (I.zero_add y).symm
  have hxy_centre : (x, y) ∈ (I.cdNARing z).centre := by
    rw [hxy_split]
    exact (I.cdNARing z).centre_isSubring.2.2.2.1 _ (I.realAxis_fst_mem_cd_centre hx) _ h0y_centre
  exact ⟨hxy_centre, hinv_xy⟩

/-- Theorem 31.3.1 (part 2): `ℝ(CD(R, z)) = ℝ(R) × S(R)`. -/
theorem cd_realAxis_eq (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis) :
    (I.cd z hz).realAxis = I.realAxis ×ˢ I.cdRealSecond z :=
  Set.Subset.antisymm (I.cd_realAxis_subset hz) (I.subset_cd_realAxis hz)

/-- Claim 31.3.5: `y ∈ S(R)` belongs to `ℝ(R)` iff `ȳ · a = a · y` for all `a ∈ R`. -/
lemma mem_realAxis_iff_of_mem_cdRealSecond (I : InvolutiveRing R) {z y : R}
    (hy : y ∈ I.cdRealSecond z) :
    y ∈ I.realAxis ↔ ∀ a : R, I.mul (I.inv y) a = I.mul a y := by
  constructor
  · intro hyR a
    rw [hyR.2]
    exact centre_mul_comm I.toNARing hyR.1 a
  · intro hcomm
    have hybar : I.inv y = y := by
      simpa [I.mul_one, I.one_mul] using hcomm I.one
    have hyc : ∀ a : R, I.mul y a = I.mul a y := fun a => by
      simpa [hybar] using hcomm a
    have hyL : ∀ a b : R, I.mul (I.mul y a) b = I.mul y (I.mul a b) := by
      intro a b
      have h := congrArg I.inv (hy.2.2.1 (I.inv b) (I.inv a))
      simp only [I.inv_mul, I.inv_inv, hybar] at h
      exact h
    have hyR : ∀ a b : R, I.mul (I.mul a b) y = I.mul a (I.mul b y) :=
      fun a b => (hy.2.2.1 a b).symm
    have hyM : ∀ a b : R, I.mul (I.mul a y) b = I.mul a (I.mul y b) := by
      intro a b
      rw [← hyc a, hyL a b, hyc (I.mul a b), hyR a b, hyc b]
    refine ⟨⟨fun a b => ?_, fun a => (I.toNARing.comm_eq_zero_iff y a).mpr (hyc a)⟩, hybar⟩
    exact ⟨(I.toNARing.assoc_eq_zero_iff y a b).mpr (hyL a b),
      (I.toNARing.assoc_eq_zero_iff a y b).mpr (hyM a b),
      (I.toNARing.assoc_eq_zero_iff a b y).mpr (hyR a b)⟩

/-- Claim 31.3.6: If `z` is not a zero divisor, then `S(R) ⊆ ℝ(R)`. -/
lemma cdRealSecond_subset_realAxis (I : InvolutiveRing R) {z : R}
    (hz0 : ¬ I.toNARing.IsZeroDivisor z) :
    I.cdRealSecond z ⊆ I.realAxis := by
  intro y hy
  rw [I.mem_realAxis_iff_of_mem_cdRealSecond hy]
  intro a
  have h0 : I.mul z (I.toNARing.sub (I.mul (I.inv y) a) (I.mul a y)) = I.zero := by
    rw [I.toNARing.mul_sub, (hy.2.2.2 a).symm, I.toNARing.sub_eq_zero]
  by_contra hne
  have hsub : I.toNARing.sub (I.mul (I.inv y) a) (I.mul a y) ≠ I.zero :=
    fun h => hne (I.toNARing.sub_eq_zero.mp h)
  exact hz0 ⟨_, hsub, Or.inr h0⟩

/-- Claim 31.3.7: Exact characterization of `S(R)` when `R` has no zero divisors or
`z ∉ {0} = ℝ(R) ∩ R°`. -/
theorem cdRealSecond_eq (I : InvolutiveRing R) {z : R} (hz : z ∈ I.realAxis)
    (hcond : I.toNARing.HasNoZeroDivisors ∨
      (z ≠ I.zero ∧ ∀ r ∈ I.realAxis, I.toNARing.IsZeroDivisor r → r = I.zero)) :
    (I.IsBoolean ∧ I.HasTrivialInv → I.cdRealSecond z = I.realAxis) ∧
    (¬ (I.IsBoolean ∧ I.HasTrivialInv) → I.cdRealSecond z = {I.zero}) := by
  constructor
  · rintro ⟨hBool, hTriv⟩
    have hcomm : I.toNARing.IsComm := by
      intro x y
      calc I.mul x y = I.inv (I.mul x y) := (hTriv _).symm
        _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
        _ = I.mul y x := by rw [hTriv, hTriv]
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      rw [I.mem_realAxis_iff_of_mem_cdRealSecond hy]
      intro a
      rw [hTriv, hcomm]
    · intro y hy
      refine ⟨hBool y, fun a => by rw [hTriv],
        fun a b => (centre_mul_assoc_right I.toNARing hy.1 a b).symm,
        fun a => by rw [hTriv, hcomm a y]⟩
  · intro hnot
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      change y = I.zero
      by_contra hy0
      have hy_nzd : ¬ I.toNARing.IsZeroDivisor y := by
        intro hyzd
        rcases hcond with hNZD | ⟨hz0, hR0⟩
        · exact hy0 (hNZD y hyzd)
        · have hz_nzd : ¬ I.toNARing.IsZeroDivisor z := fun h => hz0 (hR0 z hz h)
          have hyR : y ∈ I.realAxis := I.cdRealSecond_subset_realAxis hz_nzd hy
          exact hy0 (hR0 y hyR hyzd)
      have hBool : I.IsBoolean := by
        rw [I.isBoolean_iff_one_add_one]
        by_contra h11
        have h0 : I.mul (I.add I.one I.one) y = I.zero := by
          rw [I.right_distrib, I.one_mul, hy.1]
        exact hy_nzd ⟨_, h11, Or.inl h0⟩
      have hTriv : I.HasTrivialInv := by
        intro a
        by_contra ha
        have hsub : I.toNARing.sub (I.inv a) a ≠ I.zero :=
          fun h => ha (I.toNARing.sub_eq_zero.mp h)
        have h0 : I.mul (I.toNARing.sub (I.inv a) a) y = I.zero := by
          rw [I.toNARing.sub_mul, hy.2.1 a, I.toNARing.sub_eq_zero]
        exact hy_nzd ⟨_, hsub, Or.inl h0⟩
      exact hnot ⟨hBool, hTriv⟩
    · rintro y rfl
      exact ⟨I.add_zero I.zero,
        fun a => by simp [I.toNARing.mul_zero],
        fun a b => by simp [I.toNARing.mul_zero],
        fun a => by simp [I.inv_zero, I.toNARing.mul_zero, I.toNARing.zero_mul]⟩

/-! ### §31.3 Proposition 31.3.8: Cayley-Dickson inside an alternative ring -/

/-- Proposition 31.3.8: If `R` is an involutive subring of an alternative ring `S` and `s ∈ S`
is invertible with `s² ∈ N(R)`, `x · s = s · x̄` for all `x ∈ R`, and `R ∩ sR = {0}`, then
`R + sR` is a subring of `S` isomorphic to `CD(R, s²)`, and the three Cayley-Dickson product
identities hold. -/
theorem cd_embed_in_alt {S : Type u} (A : NARing S) (hAlt : A.IsAlt)
    {R : Set S} (hR : A.IsSubring R) (I : InvolutiveRing R)
    (hI : I.toNARing = A.subringNARing hR)
    {s : S} (hs_inv : A.IsInvertibleElem s)
    (hzR : A.mul s s ∈ R)
    (hzN : (⟨A.mul s s, hzR⟩ : R) ∈ I.toNARing.nucleus)
    (hconj : ∀ x : R, A.mul x.1 s = A.mul s (I.inv x).1)
    (hdisj : ∀ x y : R, A.add x.1 (A.mul s y.1) = A.zero → x.1 = A.zero ∧ y.1 = A.zero) :
    let z : R := ⟨A.mul s s, hzR⟩
    ∃ hz : z ∈ I.realAxis,
      (∀ x y : R, A.mul x.1 (A.mul s y.1) = A.mul s (I.mul (I.inv x) y).1) ∧
      (∀ x y : R, A.mul (A.mul s x.1) y.1 = A.mul s (I.mul y x).1) ∧
      (∀ x y : R, A.mul (A.mul s x.1) (A.mul s y.1) =
        A.mul (A.mul s s) (I.mul y (I.inv x)).1) ∧
      ∃ (hSR : A.IsSubring {w | ∃ x y : R, w = A.add x.1 (A.mul s y.1)})
        (F : (R × R) ≃ {w | ∃ x y : R, w = A.add x.1 (A.mul s y.1)}),
      (∀ p q, F ((I.cd z hz).add p q) = (A.subringNARing hSR).add (F p) (F q)) ∧
      (∀ p q, F ((I.cd z hz).mul p q) = (A.subringNARing hSR).mul (F p) (F q)) ∧
      (∀ x y : R, (F (x, y)).1 = A.add x.1 (A.mul s y.1)) := by
  intro z
  have hLB : A.IsLeftBol := hAlt.isLeftBol
  have hRB : A.IsRightBol := hAlt.isRightBol
  have hM := hAlt.isMoufang
  obtain ⟨s', hss', hs's⟩ := hs_inv
  have hs_cancel_l : ∀ u v : S, A.mul s u = A.mul s v → u = v := by
    intro u v huv
    have h := congrArg (fun t => A.mul s' t) huv
    have hd : A.mul s (A.sub u v) = A.zero := by
      rw [A.mul_sub, huv, A.sub_eq_zero]
    have hcomm_ss' : A.comm s' s = A.zero := by
      rw [A.comm_eq_zero_iff, hs's, hss']
    have hass_d : A.assoc s' s (A.sub u v) = A.sub u v := by
      simp only [NARing.assoc, hs's, A.one_mul, hd, A.mul_zero]
      let := A.toAddCommGroup
      exact sub_zero (A.sub u v)
    have hmik := (hLB.mikheev s' s (A.sub u v)).1
    rw [hass_d, hass_d, hcomm_ss', A.zero_mul] at hmik
    exact A.sub_eq_zero.mp hmik
  have hs_cancel_r : ∀ u v : S, A.mul u s = A.mul v s → u = v := by
    intro u v huv
    have hd : A.mul (A.sub u v) s = A.zero := by
      rw [A.sub_mul, huv, A.sub_eq_zero]
    have hLB_op : A.op.IsLeftBol := (isLeftBolOp_mirrorOp_iff A.mul).mpr hRB
    have hcomm_op : A.op.comm s' s = A.op.zero := by
      rw [A.op.comm_eq_zero_iff]; exact hss'.trans hs's.symm
    have hass_d : A.op.assoc s' s (A.sub u v) = A.sub u v := by
      change A.sub (A.mul (A.sub u v) (A.mul s s')) (A.mul (A.mul (A.sub u v) s) s') = A.sub u v
      rw [hss', A.mul_one, hd, A.zero_mul]
      let := A.toAddCommGroup
      exact sub_zero (A.sub u v)
    have hmik := (hLB_op.mikheev s' s (A.sub u v)).1
    rw [hass_d, hass_d, hcomm_op, A.op.zero_mul] at hmik
    exact A.sub_eq_zero.mp hmik
  have hdiassoc : ∀ a b : S,
      A.mul (A.mul a b) b = A.mul a (A.mul b b) ∧
      A.mul (A.mul a a) b = A.mul a (A.mul a b) ∧
      A.mul (A.mul a b) a = A.mul a (A.mul b a) :=
    fun a b => ⟨(hAlt.2 a b).symm, hAlt.1 a b, hAlt.isFlexible a b⟩
  -- z ∈ ℝ(R)
  have hz_comm : ∀ x : R, A.mul x.1 (A.mul s s) = A.mul (A.mul s s) x.1 := by
    intro x
    calc A.mul x.1 (A.mul s s) = A.mul (A.mul x.1 s) s := (hAlt.2 x.1 s)
      _ = A.mul (A.mul s (I.inv x).1) s := by rw [hconj x]
      _ = A.mul s (A.mul (I.inv x).1 s) := hAlt.isFlexible s (I.inv x).1
      _ = A.mul s (A.mul s (I.inv (I.inv x)).1) := by rw [hconj (I.inv x)]
      _ = A.mul s (A.mul s x.1) := by rw [I.inv_inv]
      _ = A.mul (A.mul s s) x.1 := (hAlt.1 s x.1).symm
  have hz_inv : I.inv z = z := by
    apply Subtype.ext
    apply hs_cancel_l
    calc A.mul s (I.inv z).1 = A.mul z.1 s := (hconj z).symm
      _ = A.mul (A.mul s s) s := rfl
      _ = A.mul s (A.mul s s) := hAlt.isFlexible s s
  have hz_real : z ∈ I.realAxis := by
    refine ⟨⟨hzN, fun x => ?_⟩, hz_inv⟩
    rw [I.toNARing.comm_eq_zero_iff]
    apply Subtype.ext
    rw [hI]
    exact (hz_comm x).symm
  -- Identity 1: x * (s * y) = s * (x̄ * y)
  have hid1 : ∀ x y : R, A.mul x.1 (A.mul s y.1) = A.mul s (I.mul (I.inv x) y).1 := by
    intro x y
    apply hs_cancel_l
    have hmul_sub : ∀ a b : R, (I.mul a b).1 = A.mul a.1 b.1 := by
      intro a b
      rw [hI]; rfl
    have hz_assoc_R : A.mul (A.mul (A.mul s s) (I.inv x).1) y.1 =
        A.mul (A.mul s s) (A.mul (I.inv x).1 y.1) := by
      have h := (I.toNARing.assoc_eq_zero_iff z (I.inv x) y).mp (hzN (I.inv x) y).1
      have hval := congrArg Subtype.val h
      simpa only [hmul_sub] using hval
    calc A.mul s (A.mul x.1 (A.mul s y.1))
        = A.mul (A.mul s (A.mul x.1 s)) y.1 := hLB s x.1 y.1
      _ = A.mul (A.mul s (A.mul s (I.inv x).1)) y.1 := by rw [hconj x]
      _ = A.mul (A.mul (A.mul s s) (I.inv x).1) y.1 := by rw [hAlt.1 s (I.inv x).1]
      _ = A.mul (A.mul s s) (A.mul (I.inv x).1 y.1) := hz_assoc_R
      _ = A.mul s (A.mul s (A.mul (I.inv x).1 y.1)) := hAlt.1 s _
      _ = A.mul s (A.mul s (I.mul (I.inv x) y).1) := by rw [hmul_sub]
  -- Identity 2: (s * x) * y = s * (y * x)
  have hid2 : ∀ x y : R, A.mul (A.mul s x.1) y.1 = A.mul s (I.mul y x).1 := by
    intro x y
    apply hs_cancel_r
    have hmul_sub : ∀ a b : R, (I.mul a b).1 = A.mul a.1 b.1 := by
      intro a b
      rw [hI]; rfl
    have hz_assoc_R : A.mul (I.inv x).1 (A.mul (I.inv y).1 (A.mul s s)) =
        A.mul (A.mul (I.inv x).1 (I.inv y).1) (A.mul s s) := by
      have h :=
        (I.toNARing.assoc_eq_zero_iff (I.inv x) (I.inv y) z).mp (hzN (I.inv x) (I.inv y)).2.2
      have hval := congrArg Subtype.val h
      simpa only [hmul_sub] using hval.symm
    calc A.mul (A.mul (A.mul s x.1) y.1) s
        = A.mul (A.mul (A.mul (I.inv x).1 s) y.1) s := by rw [hconj (I.inv x), I.inv_inv]
      _ = A.mul (I.inv x).1 (A.mul (A.mul s y.1) s) := hRB (I.inv x).1 s y.1
      _ = A.mul (I.inv x).1 (A.mul (A.mul (I.inv y).1 s) s) := by rw [hconj (I.inv y), I.inv_inv]
      _ = A.mul (I.inv x).1 (A.mul (I.inv y).1 (A.mul s s)) := by rw [hAlt.2 (I.inv y).1 s]
      _ = A.mul (A.mul (I.inv x).1 (I.inv y).1) (A.mul s s) := hz_assoc_R
      _ = A.mul (A.mul (A.mul (I.inv x).1 (I.inv y).1) s) s := hAlt.2 _ s
      _ = A.mul (A.mul (I.inv (I.mul y x)).1 s) s := by rw [I.inv_mul, hmul_sub]
      _ = A.mul (A.mul s (I.mul y x).1) s := by rw [hconj (I.inv (I.mul y x)), I.inv_inv]
  -- Identity 3: (s * x) * (s * y) = s² * (y * x̄)
  have hid3 : ∀ x y : R,
      A.mul (A.mul s x.1) (A.mul s y.1) = A.mul (A.mul s s) (I.mul y (I.inv x)).1 := by
    intro x y
    have hmul_sub : ∀ a b : R, (I.mul a b).1 = A.mul a.1 b.1 := by
      intro a b
      rw [hI]; rfl
    calc A.mul (A.mul s x.1) (A.mul s y.1)
        = A.mul (A.mul s x.1) (A.mul (I.inv y).1 s) := by rw [hconj (I.inv y), I.inv_inv]
      _ = A.mul (A.mul s (A.mul x.1 (I.inv y).1)) s := hM s x.1 (I.inv y).1
      _ = A.mul (A.mul s (I.mul x (I.inv y)).1) s := by rw [hmul_sub]
      _ = A.mul (A.mul (I.inv (I.mul x (I.inv y))).1 s) s := by rw [hconj (I.inv _), I.inv_inv]
      _ = A.mul (I.inv (I.mul x (I.inv y))).1 (A.mul s s) := (hAlt.2 _ s).symm
      _ = A.mul (A.mul s s) (I.inv (I.mul x (I.inv y))).1 := hz_comm _
      _ = A.mul (A.mul s s) (I.mul y (I.inv x)).1 := by rw [I.inv_mul, I.inv_inv]
  -- Subring and isomorphism
  let SR : Set S := {w | ∃ x y : R, w = A.add x.1 (A.mul s y.1)}
  have hmul_sub : ∀ a b : R, (I.mul a b).1 = A.mul a.1 b.1 := by
    intro a b; rw [hI]; rfl
  have hadd_sub : ∀ a b : R, (I.add a b).1 = A.add a.1 b.1 := by
    intro a b; rw [hI]; rfl
  have hneg_sub : ∀ a : R, (I.toNARing.neg a).1 = A.neg a.1 := by
    intro a
    apply A.neg_unique
    rw [← hadd_sub, I.toNARing.add_neg_cancel]
    rw [hI]; rfl
  have hzero_sub : I.zero.1 = A.zero := by
    rw [hI]; rfl
  have hone_sub : I.one.1 = A.one := by
    rw [hI]; rfl
  have hSR : A.IsSubring SR := by
    let := A.toAddCommGroup
    refine ⟨⟨I.zero, I.zero, by simp [hzero_sub, A.mul_zero, A.add_zero]⟩,
      ⟨I.one, I.zero, by simp [hone_sub, hzero_sub, A.mul_zero, A.add_zero]⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨x, y, rfl⟩
      refine ⟨I.toNARing.neg x, I.toNARing.neg y, ?_⟩
      rw [hneg_sub, hneg_sub, A.mul_neg]
      exact neg_add x.1 (A.mul s y.1)
    · rintro _ ⟨a, α, rfl⟩ _ ⟨b, β, rfl⟩
      refine ⟨I.add a b, I.add α β, ?_⟩
      rw [hadd_sub, hadd_sub, A.left_distrib]
      change (a.1 + A.mul s α.1) + (b.1 + A.mul s β.1) =
        (a.1 + b.1) + (A.mul s α.1 + A.mul s β.1)
      abel
    · rintro _ ⟨a, α, rfl⟩ _ ⟨b, β, rfl⟩
      refine ⟨I.add (I.mul a b) (I.mul z (I.mul β (I.inv α))),
        I.add (I.mul (I.inv a) β) (I.mul b α), ?_⟩
      rw [A.left_distrib, A.right_distrib, A.right_distrib, hid1, hid2, hid3,
        hadd_sub, hadd_sub, hmul_sub, hmul_sub, A.left_distrib,
        hmul_sub a b, hmul_sub z (I.mul β (I.inv α))]
      change (A.mul a.1 b.1 + A.mul s (A.mul b.1 α.1)) +
          (A.mul s (A.mul (I.inv a).1 β.1) + A.mul (A.mul s s) (I.mul β (I.inv α)).1) =
        (A.mul a.1 b.1 + A.mul (A.mul s s) (I.mul β (I.inv α)).1) +
          (A.mul s (A.mul (I.inv a).1 β.1) + A.mul s (A.mul b.1 α.1))
      abel
  have hF_inj : Function.Injective (fun p : R × R =>
      (⟨A.add p.1.1 (A.mul s p.2.1), ⟨p.1, p.2, rfl⟩⟩ : SR)) := by
    intro p q hpq
    have hval : A.add p.1.1 (A.mul s p.2.1) = A.add q.1.1 (A.mul s q.2.1) :=
      congrArg Subtype.val hpq
    have hsub : A.add (I.toNARing.sub p.1 q.1).1 (A.mul s (I.toNARing.sub p.2 q.2).1) = A.zero := by
      let := A.toAddCommGroup
      simp only [NARing.sub, hadd_sub, hneg_sub, A.left_distrib, A.mul_neg]
      change (p.1.1 + -q.1.1) + (A.mul s p.2.1 + -A.mul s q.2.1) = 0
      have h0 : (p.1.1 + A.mul s p.2.1) - (q.1.1 + A.mul s q.2.1) = 0 := sub_eq_zero.mpr hval
      calc (p.1.1 + -q.1.1) + (A.mul s p.2.1 + -A.mul s q.2.1)
          = (p.1.1 + A.mul s p.2.1) - (q.1.1 + A.mul s q.2.1) := by abel
        _ = 0 := h0
    obtain ⟨h1, h2⟩ := hdisj _ _ hsub
    have hp1 : p.1 = q.1 := I.toNARing.sub_eq_zero.mp (Subtype.ext (h1.trans hzero_sub.symm))
    have hp2 : p.2 = q.2 := I.toNARing.sub_eq_zero.mp (Subtype.ext (h2.trans hzero_sub.symm))
    exact Prod.ext hp1 hp2
  have hF_surj : Function.Surjective (fun p : R × R =>
      (⟨A.add p.1.1 (A.mul s p.2.1), ⟨p.1, p.2, rfl⟩⟩ : SR)) := by
    rintro ⟨w, x, y, rfl⟩
    exact ⟨(x, y), rfl⟩
  let F : (R × R) ≃ SR := Equiv.ofBijective _ ⟨hF_inj, hF_surj⟩
  refine ⟨hz_real, hid1, hid2, hid3, hSR, F, ?_, ?_, fun _ _ => rfl⟩
  · intro p q
    apply Subtype.ext
    let := A.toAddCommGroup
    change A.add (I.add p.1 q.1).1 (A.mul s (I.add p.2 q.2).1) =
      A.add (A.add p.1.1 (A.mul s p.2.1)) (A.add q.1.1 (A.mul s q.2.1))
    rw [hadd_sub, hadd_sub, A.left_distrib]
    change (p.1.1 + q.1.1) + (A.mul s p.2.1 + A.mul s q.2.1) =
      (p.1.1 + A.mul s p.2.1) + (q.1.1 + A.mul s q.2.1)
    abel
  · intro p q
    apply Subtype.ext
    let := A.toAddCommGroup
    change A.add (I.add (I.mul p.1 q.1) (I.mul z (I.mul q.2 (I.inv p.2)))).1
        (A.mul s (I.add (I.mul (I.inv p.1) q.2) (I.mul q.1 p.2)).1) =
      A.mul (A.add p.1.1 (A.mul s p.2.1)) (A.add q.1.1 (A.mul s q.2.1))
    rw [A.left_distrib, A.right_distrib, A.right_distrib, hid1, hid2, hid3,
      hadd_sub, hadd_sub, hmul_sub, hmul_sub, A.left_distrib]
    change (A.mul p.1.1 q.1.1 + A.mul (A.mul s s) (I.mul q.2 (I.inv p.2)).1) +
        (A.mul s (I.mul (I.inv p.1) q.2).1 + A.mul s (I.mul q.1 p.2).1) =
      (A.mul p.1.1 q.1.1 + A.mul s (I.mul q.1 p.2).1) +
        (A.mul s (I.mul (I.inv p.1) q.2).1 + A.mul (A.mul s s) (I.mul q.2 (I.inv p.2)).1)
    abel

end InvolutiveRing

end Liner
