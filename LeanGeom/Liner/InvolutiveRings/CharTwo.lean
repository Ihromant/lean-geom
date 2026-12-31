import LeanGeom.Liner.InvolutiveRings.Classification

/-!
# Cayley-Dickson Octonion Rings of Characteristic 2 (§31.10)

This file formalizes Proposition 31.10.1 (decomposition `X = Q + aQ = A + cA` of a Boolean
octonion algebra over a 4-dimensional real subfield `A = R + aR + bR + abR` and a trace-1
element `c`), the real-part and vector-product calculus on `A`, Exercise 31.10.2, and
Propositions 31.10.3–31.10.5 (commutator, associator, and multiplication formulas in `A + cA`).

## Main Definitions
- `Liner.InvolutiveRing.BooleanOctonionDecomp` (Prop 31.10.1)
- `Liner.InvolutiveRing.BooleanOctonionDecomp.realPart` (§31.10)
- `Liner.InvolutiveRing.BooleanOctonionDecomp.vecProd` (§31.10)

## Main Results
- `Liner.InvolutiveRing.exists_booleanOctonionDecomp` (Prop 31.10.1)
- `Liner.InvolutiveRing.BooleanOctonionDecomp.vecProd_basis` (Ex 31.10.2)
- `Liner.InvolutiveRing.BooleanOctonionDecomp.comm_c` (Prop 31.10.3)
- `Liner.InvolutiveRing.BooleanOctonionDecomp.assoc_c` (Prop 31.10.4)
- `Liner.InvolutiveRing.BooleanOctonionDecomp.mul_c_rules` (Prop 31.10.5)
-/

namespace Liner

universe u

namespace InvolutiveRing

variable {X : Type u}

/-! ### Proposition 31.10.1: Decomposition of a Boolean octonion ring -/

/-- The decomposition data of a Boolean octonion algebra `X` with real axis `R` (Prop 31.10.1):
elements `a, b, c ∈ X` with `ā = a`, `b̄ = b`, `c + c̄ = 1`, `C = R + cR` a complex subfield,
`Q = C + bC` a quaternion subcorps, `A = R + aR + bR + abR` a real subfield, `b x = x̄ b` on `C`,
`a x = x̄ a` on `Q`, and `Q + aQ = X = A + cA`. -/
structure BooleanOctonionDecomp (I : InvolutiveRing X) where
  hOct : I.IsOctonionAlgebra
  hBool : I.IsBoolean
  a : X
  b : X
  c : X
  inv_a : I.inv a = a
  inv_b : I.inv b = b
  trace_c : I.add c (I.inv c) = I.one
  a_sq : I.mul a a ∈ I.realAxis
  b_sq : I.mul b b ∈ I.realAxis
  C : Set X
  hC : I.toNARing.IsSubring C
  hCinv : ∀ x ∈ C, I.inv x ∈ C
  hC_eq : C = I.adjSubring I.realAxis c
  hC_complex : (I.subringInvolutiveRing hC hCinv).IsComplexField
  Q : Set X
  hQ : I.toNARing.IsSubring Q
  hQinv : ∀ x ∈ Q, I.inv x ∈ Q
  hQ_eq : Q = {w | ∃ x y : C, w = I.add x.1 (I.mul b y.1)}
  hQ_quat : (I.subringInvolutiveRing hQ hQinv).IsQuaternionCorps
  A : Set X
  hA : I.toNARing.IsSubring A
  hAinv : ∀ x ∈ A, I.inv x ∈ A
  hA_eq : A = {w | ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
    w = I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃)}
  hA_real : (I.subringInvolutiveRing hA hAinv).IsRealField
  conj_b : ∀ x ∈ C, I.mul b x = I.mul (I.inv x) b
  conj_a : ∀ x ∈ Q, I.mul a x = I.mul (I.inv x) a
  QaQ_univ : ∀ w : X, ∃ x y : Q, w = I.add x.1 (I.mul a y.1)
  AcA_univ : ∀ w : X, ∃ x y : A, w = I.add x.1 (I.mul c y.1)
  a_cd_left : ∀ x y : Q, I.mul x.1 (I.mul a y.1) = I.mul a (I.mul (I.inv x.1) y.1)
  a_cd_right : ∀ x y : Q, I.mul (I.mul a x.1) y.1 = I.mul a (I.mul y.1 x.1)
  a_cd_both : ∀ x y : Q,
    I.mul (I.mul a x.1) (I.mul a y.1) = I.mul (I.mul a a) (I.mul y.1 (I.inv x.1))
  basis_unique : ∀ r₀ ∈ I.realAxis, ∀ r₁ ∈ I.realAxis, ∀ r₂ ∈ I.realAxis, ∀ r₃ ∈ I.realAxis,
    I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃) = I.zero →
    r₀ = I.zero ∧ r₁ = I.zero ∧ r₂ = I.zero ∧ r₃ = I.zero

/-- Proposition 31.10.1: Every Boolean octonion algebra admits a `BooleanOctonionDecomp`. -/
theorem exists_booleanOctonionDecomp (I : InvolutiveRing X)
    (hOct : I.IsOctonionAlgebra) (hBool : I.IsBoolean) :
    Nonempty (BooleanOctonionDecomp I) := by
  have hAlt : I.toNARing.IsAlt := hOct.2.2
  have hDiv : I.toNARing.IsDivision := hOct.1
  have hAlg : I.IsInvolutiveAlgebra := hOct.isInvolutiveAlgebra
  have hClass := I.finrank_classification hAlt hDiv
  have hFD : I.IsFiniteDim hAlg := hClass.1
  have hFin8 : @Module.finrank I.realAxis X (I.realAxisField hAlg).toSemiring
      I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 8 :=
    hClass.2.2.2.2.2.mpr hOct
  have hNeg : ∀ x : X, I.toNARing.neg x = x := fun x => (I.toNARing.neg_unique (hBool x)).symm
  have hNotComm : ¬ I.toNARing.IsComm := fun hC =>
    hOct.2.1 (hC.isAssoc_of_isDivision hAlt hDiv)
  have hNotTriv : ¬ I.HasTrivialInv := fun hTriv => by
    apply hNotComm
    intro x y
    calc I.mul x y = I.inv (I.mul x y) := (hTriv _).symm
      _ = I.mul (I.inv y) (I.inv x) := I.inv_mul x y
      _ = I.mul y x := by rw [hTriv, hTriv]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : X, I.inv c₀ ≠ c₀ := by
    by_contra hall; push Not at hall; exact hNotTriv hall
  have htc₀_ne : I.trace c₀ ≠ I.zero := fun h =>
    hc₀ (I.toNARing.add_left_cancel (h.trans (hBool c₀).symm))
  have htc₀R_ne : (⟨I.trace c₀, I.trace_mem_realAxis c₀⟩ : I.realAxis) ≠
      (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
    fun h => htc₀_ne (congrArg Subtype.val h)
  obtain ⟨u, hu, _⟩ := (hAlg ⟨I.trace c₀, I.trace_mem_realAxis c₀⟩ htc₀R_ne
    (I.toNARing.subringNARing I.realAxis_isSubring).one).2
  have hu_eq : I.mul u.1 (I.trace c₀) = I.one := congrArg Subtype.val hu
  let c : X := I.mul u.1 c₀
  have htr_c : I.add c (I.inv c) = I.one := by
    change I.add (I.mul u.1 c₀) (I.inv (I.mul u.1 c₀)) = I.one
    rw [I.inv_mul, u.2.2, ← centre_mul_comm I.toNARing u.2.1 (I.inv c₀), ← I.left_distrib]
    exact hu_eq
  have hc_inv : I.inv c ≠ c := fun h => by
    rw [h, hBool c] at htr_c; exact I.zero_ne_one htr_c
  have hc_notR : c ∉ I.realAxis := fun h => hc_inv h.2
  -- C = R + cR
  obtain ⟨hC, hCinv, hRC, hCdiv, hCcomm, hCassoc, hCFD, hCfin⟩ :=
    I.adjSubring_realAxis_props hAlt hDiv hc_notR
  have hc_mem : c ∈ I.adjSubring I.realAxis c :=
    ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
      by rw [I.mul_one, I.zero_add]⟩
  have hC_complex : (I.subringInvolutiveRing hC hCinv).IsComplexField :=
    ⟨hCdiv, hCcomm, hCassoc, fun hT => hc_inv (congrArg Subtype.val (hT ⟨c, hc_mem⟩))⟩
  have hC_ne : I.adjSubring I.realAxis c ≠ Set.univ := fun huniv =>
    hNotComm (fun x y => congrArg Subtype.val
      (hCcomm ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩))
  -- b ∈ X \ C
  obtain ⟨b, hbC, hb_sq, hb_inv', _, hb_conj'⟩ :=
    I.exists_orth_elem hAlg hDiv.hasNoZeroDivisors hC hRC hC_ne hCFD
      (Or.inr ⟨c, hc_mem, hc_inv⟩)
  have hb_inv : I.inv b = b := hb_inv'.trans (hNeg b)
  have hb_conj : ∀ x ∈ I.adjSubring I.realAxis c, I.mul b x = I.mul (I.inv x) b := by
    intro x hx
    have h := hb_conj' (I.inv x) (hCinv x hx)
    rw [I.inv_inv] at h
    exact h.symm
  -- Q = C + bC
  obtain ⟨hzb, hQ, hQinv, hRQ, hIsoQ, hQFD, hQfin⟩ :=
    I.cd_doubling_subring hAlt hDiv hC hCinv hRC hCFD hbC hb_sq hb_inv' hb_conj'
  have hQ_assoc : (I.subringInvolutiveRing hQ hQinv).toNARing.IsAssoc :=
    (hIsoQ.isAssoc_iff).mp
      (((I.subringInvolutiveRing hC hCinv).cd_isAssoc_iff hzb).mpr ⟨hCassoc, hCcomm⟩)
  have hQ_notComm : ¬ (I.subringInvolutiveRing hQ hQinv).toNARing.IsComm := by
    intro hComm
    have hTriv := ((I.subringInvolutiveRing hC hCinv).cd_isComm_iff hzb).mp
      ((hIsoQ.isComm_iff).mpr hComm)
    exact hc_inv (congrArg Subtype.val (hTriv ⟨c, hc_mem⟩))
  have hQ_div : (I.subringInvolutiveRing hQ hQinv).toNARing.IsDivision := by
    have hQinv_ring : (I.subringInvolutiveRing hQ hQinv).toNARing.IsInvertible := by
      intro x hx
      have hx0 : x.1 ≠ I.zero := fun h => hx (Subtype.ext h)
      have hnx : I.norm x.1 ≠ I.zero :=
        I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors x.1 hx0
      have hnxR : (⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ : I.realAxis) ≠
          (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
        fun h => hnx (congrArg Subtype.val h)
      obtain ⟨v, hv, _⟩ := (hAlg ⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ hnxR
        (I.toNARing.subringNARing I.realAxis_isSubring).one).2
      have hvn : I.mul v.1 (I.norm x.1) = I.one := congrArg Subtype.val hv
      refine ⟨⟨I.mul v.1 (I.inv x.1), hQ.2.2.2.2 _ (hRQ v.2) _ (hQinv x.1 x.2)⟩,
        Subtype.ext ?_, Subtype.ext ?_⟩
      · change I.mul x.1 (I.mul v.1 (I.inv x.1)) = I.one
        rw [← centre_mul_assoc_mid I.toNARing v.2.1 x.1 (I.inv x.1),
          ← centre_mul_comm I.toNARing v.2.1 x.1,
          centre_mul_assoc_left I.toNARing v.2.1 x.1 (I.inv x.1)]
        exact hvn
      · change I.mul (I.mul v.1 (I.inv x.1)) x.1 = I.one
        have hni : I.mul (I.inv x.1) x.1 = I.norm x.1 := by
          simpa only [norm, I.inv_inv] using I.norm_inv x.1
        rw [centre_mul_assoc_left I.toNARing v.2.1 (I.inv x.1) x.1, hni, hvn]
    exact ((NARing.IsAlt.division_tfae hQ_assoc.isAltOp).out 3 1).mp hQinv_ring
  have hQ_quat : (I.subringInvolutiveRing hQ hQinv).IsQuaternionCorps :=
    ⟨hQ_div, hQ_notComm, hQ_assoc⟩
  let Q := {w | ∃ x y : I.adjSubring I.realAxis c, w = I.add x.1 (I.mul b y.1)}
  have hQ_ne : Q ≠ Set.univ := fun huniv =>
    hOct.2.1 (fun x y z => congrArg Subtype.val
      (hQ_assoc ⟨x, show x ∈ Q from huniv ▸ Set.mem_univ x⟩
        ⟨y, show y ∈ Q from huniv ▸ Set.mem_univ y⟩
        ⟨z, show z ∈ Q from huniv ▸ Set.mem_univ z⟩))
  have hc_in_Q : c ∈ Q :=
    ⟨⟨c, hc_mem⟩, ⟨I.zero, hC.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩
  have hb_in_Q : b ∈ Q :=
    ⟨⟨I.zero, hC.1⟩, ⟨I.one, hC.2.1⟩, by rw [I.mul_one, I.zero_add]⟩
  -- a ∈ X \ Q
  obtain ⟨a, haQ, ha_sq, ha_inv', _, ha_conj'⟩ :=
    I.exists_orth_elem hAlg hDiv.hasNoZeroDivisors hQ hRQ hQ_ne hQFD
      (Or.inr ⟨c, hc_in_Q, hc_inv⟩)
  have ha_inv : I.inv a = a := ha_inv'.trans (hNeg a)
  have ha_conj : ∀ x ∈ Q, I.mul a x = I.mul (I.inv x) a := by
    intro x hx
    have h := ha_conj' (I.inv x) (hQinv x hx)
    rw [I.inv_inv] at h
    exact h.symm
  have hab_comm : I.mul a b = I.mul b a := by
    rw [ha_conj b hb_in_Q, hb_inv]
  -- Q + aQ = X and CD identities for a
  obtain ⟨hza, hQaQ, hQaQ_inv, hRQaQ, _, hQaQ_FD, hQaQ_fin⟩ :=
    I.cd_doubling_subring hAlt hDiv hQ hQinv hRQ hQFD haQ ha_sq ha_inv' ha_conj'
  have hQaQ_univ : ∀ w : X, ∃ x y : Q, w = I.add x.1 (I.mul a y.1) := by
    let := I.realAxisField hAlg
    let := I.toNARing.toAddCommGroup
    let := I.realAxisModule hAlg
    have : Module.Finite I.realAxis X := hFD
    have htop : I.subringSubmodule hAlg hQaQ hRQaQ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        change I.subringFinrank hAlg hQaQ hRQaQ = Module.finrank I.realAxis X
        rw [hQaQ_fin, hQfin, hCfin, hFin8])
    intro w
    have hw : w ∈ I.subringSubmodule hAlg hQaQ hRQaQ := by rw [htop]; trivial
    exact hw
  have ha0 : a ≠ I.zero := fun h => haQ (h ▸ hQ.1)
  have hInv : I.toNARing.IsInvertible := (hAlt.division_tfae.out 1 3).mp hDiv
  let IQ := I.subringInvolutiveRing hQ hQinv
  have hzaN : (⟨I.mul a a, hRQ ha_sq⟩ : Q) ∈ IQ.toNARing.nucleus :=
    fun u v => ⟨(IQ.toNARing.assoc_eq_zero_iff _ _ _).mpr (hQ_assoc _ _ _),
      (IQ.toNARing.assoc_eq_zero_iff _ _ _).mpr (hQ_assoc _ _ _),
      (IQ.toNARing.assoc_eq_zero_iff _ _ _).mpr (hQ_assoc _ _ _)⟩
  have hdisjQ : ∀ x y : Q, I.add x.1 (I.mul a y.1) = I.zero → x.1 = I.zero ∧ y.1 = I.zero :=
    fun x y hxy => I.subring_inter_mul_eq_zero hAlg hDiv.hasNoZeroDivisors hQ hRQ hQFD haQ
      x.2 y.2 hxy
  obtain ⟨_, ha_cd1, ha_cd2, ha_cd3, _, _, _, _, _⟩ :=
    cd_embed_in_alt I.toNARing hAlt hQ IQ rfl (hInv a ha0) (hRQ ha_sq) hzaN
      (fun x => ha_conj' x.1 x.2) hdisjQ
  -- A = R + aR + bR + abR
  let A : Set X := {w | ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
    w = I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃)}
  -- Artin's theorem on {a, b} ∪ nucleus gives associativity for all products of a, b, and R
  let S_ab := I.toNARing.subringClosure (I.toNARing.nucleus ∪ {a, b})
  have hSab := I.toNARing.subringClosure_isSubring (I.toNARing.nucleus ∪ {a, b})
  have haS : a ∈ S_ab := I.toNARing.subset_subringClosure _ (Or.inr (Or.inl rfl))
  have hbS : b ∈ S_ab := I.toNARing.subset_subringClosure _ (Or.inr (Or.inr rfl))
  have hRS : ∀ r ∈ I.realAxis, r ∈ S_ab := fun r hr =>
    I.toNARing.subset_subringClosure _ (Or.inl hr.1.1)
  have hass_ab : ∀ u ∈ S_ab, ∀ v ∈ S_ab, ∀ w ∈ S_ab,
      I.mul (I.mul u v) w = I.mul u (I.mul v w) :=
    fun u hu v hv w hw =>
      (I.toNARing.assoc_eq_zero_iff u v w).mp
      (hAlt.subringClosure_nucleus_pair_assoc a b u hu v hv w hw)
  have hA_sub_Sab : A ⊆ S_ab := by
    rintro _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
    exact hSab.2.2.2.1 _ (hSab.2.2.2.1 _ (hSab.2.2.2.1 _ (hRS r₀ hr₀) _
      (hSab.2.2.2.2 _ haS _ (hRS r₁ hr₁))) _ (hSab.2.2.2.2 _ hbS _ (hRS r₂ hr₂))) _
      (hSab.2.2.2.2 _ (hSab.2.2.2.2 _ haS _ hbS) _ (hRS r₃ hr₃))
  have hA_zero : I.zero ∈ A :=
    ⟨I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
      I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
      by simp [I.toNARing.mul_zero, I.add_zero]⟩
  have hA_one : I.one ∈ A :=
    ⟨I.one, I.realAxis_isSubring.2.1, I.zero, I.realAxis_isSubring.1,
      I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
      by simp [I.toNARing.mul_zero, I.add_zero]⟩
  have hA_add : ∀ x ∈ A, ∀ y ∈ A, I.add x y ∈ A := by
    rintro _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
      _ ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, s₃, hs₃, rfl⟩
    refine ⟨I.add r₀ s₀, I.realAxis_isSubring.2.2.2.1 _ hr₀ _ hs₀,
      I.add r₁ s₁, I.realAxis_isSubring.2.2.2.1 _ hr₁ _ hs₁,
      I.add r₂ s₂, I.realAxis_isSubring.2.2.2.1 _ hr₂ _ hs₂,
      I.add r₃ s₃, I.realAxis_isSubring.2.2.2.1 _ hr₃ _ hs₃, ?_⟩
    let := I.toNARing.toAddCommGroup
    simp only [I.left_distrib]
    change (((r₀ + I.mul a r₁) + I.mul b r₂) + I.mul (I.mul a b) r₃) +
        (((s₀ + I.mul a s₁) + I.mul b s₂) + I.mul (I.mul a b) s₃) =
      (((r₀ + s₀) + (I.mul a r₁ + I.mul a s₁)) + (I.mul b r₂ + I.mul b s₂)) +
        (I.mul (I.mul a b) r₃ + I.mul (I.mul a b) s₃)
    abel
  have hA_smul : ∀ r ∈ I.realAxis, ∀ x ∈ A, I.mul r x ∈ A := by
    rintro r hr _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
    refine ⟨I.mul r r₀, I.realAxis_isSubring.2.2.2.2 _ hr _ hr₀,
      I.mul r r₁, I.realAxis_isSubring.2.2.2.2 _ hr _ hr₁,
      I.mul r r₂, I.realAxis_isSubring.2.2.2.2 _ hr _ hr₂,
      I.mul r r₃, I.realAxis_isSubring.2.2.2.2 _ hr _ hr₃, ?_⟩
    simp only [I.left_distrib]
    have hpull : ∀ u : X, ∀ s ∈ I.realAxis, I.mul r (I.mul u s) = I.mul u (I.mul r s) := by
      intro u s hs
      rw [← centre_mul_assoc_left I.toNARing hr.1 u s, centre_mul_comm I.toNARing hr.1 u,
        centre_mul_assoc_mid I.toNARing hr.1 u s]
    rw [hpull a r₁ hr₁, hpull b r₂ hr₂, hpull (I.mul a b) r₃ hr₃]
  have hA_mul_a : ∀ x ∈ A, I.mul a x ∈ A := by
    rintro _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
    have h1 : I.mul a (I.mul a r₁) = I.mul (I.mul a a) r₁ :=
      (hass_ab a haS a haS r₁ (hRS r₁ hr₁)).symm
    have h2 : I.mul a (I.mul b r₂) = I.mul (I.mul a b) r₂ :=
      (hass_ab a haS b hbS r₂ (hRS r₂ hr₂)).symm
    have h3 : I.mul a (I.mul (I.mul a b) r₃) = I.mul b (I.mul (I.mul a a) r₃) := by
      rw [← hass_ab a haS (I.mul a b) (hSab.2.2.2.2 _ haS _ hbS) r₃ (hRS r₃ hr₃),
        ← hass_ab a haS a haS b hbS,
        centre_mul_comm I.toNARing ha_sq.1 b,
        centre_mul_assoc_mid I.toNARing ha_sq.1 b r₃]
    refine ⟨I.mul (I.mul a a) r₁, I.realAxis_isSubring.2.2.2.2 _ ha_sq _ hr₁,
      r₀, hr₀, I.mul (I.mul a a) r₃, I.realAxis_isSubring.2.2.2.2 _ ha_sq _ hr₃, r₂, hr₂, ?_⟩
    simp only [I.left_distrib, h1, h2, h3]
    let := I.toNARing.toAddCommGroup
    change (((I.mul a r₀ + I.mul (I.mul a a) r₁) + I.mul (I.mul a b) r₂) +
        I.mul b (I.mul (I.mul a a) r₃)) =
      (((I.mul (I.mul a a) r₁ + I.mul a r₀) + I.mul b (I.mul (I.mul a a) r₃)) +
        I.mul (I.mul a b) r₂)
    abel
  have hA_mul_b : ∀ x ∈ A, I.mul b x ∈ A := by
    rintro _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
    have h1 : I.mul b (I.mul a r₁) = I.mul (I.mul a b) r₁ := by
      rw [← hass_ab b hbS a haS r₁ (hRS r₁ hr₁), hab_comm]
    have h2 : I.mul b (I.mul b r₂) = I.mul (I.mul b b) r₂ :=
      (hass_ab b hbS b hbS r₂ (hRS r₂ hr₂)).symm
    have h3 : I.mul b (I.mul (I.mul a b) r₃) = I.mul a (I.mul (I.mul b b) r₃) := by
      rw [← hass_ab b hbS (I.mul a b) (hSab.2.2.2.2 _ haS _ hbS) r₃ (hRS r₃ hr₃),
        hab_comm, ← hass_ab b hbS b hbS a haS,
        centre_mul_comm I.toNARing hb_sq.1 a,
        centre_mul_assoc_mid I.toNARing hb_sq.1 a r₃]
    refine ⟨I.mul (I.mul b b) r₂, I.realAxis_isSubring.2.2.2.2 _ hb_sq _ hr₂,
      I.mul (I.mul b b) r₃, I.realAxis_isSubring.2.2.2.2 _ hb_sq _ hr₃, r₀, hr₀, r₁, hr₁, ?_⟩
    simp only [I.left_distrib, h1, h2, h3]
    let := I.toNARing.toAddCommGroup
    change (((I.mul b r₀ + I.mul (I.mul a b) r₁) + I.mul (I.mul b b) r₂) +
        I.mul a (I.mul (I.mul b b) r₃)) =
      (((I.mul (I.mul b b) r₂ + I.mul a (I.mul (I.mul b b) r₃)) + I.mul b r₀) +
        I.mul (I.mul a b) r₁)
    abel
  have hA_mul : ∀ x ∈ A, ∀ y ∈ A, I.mul x y ∈ A := by
    rintro _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩ y hy
    have hyS : y ∈ S_ab := hA_sub_Sab hy
    have h1 : I.mul (I.mul a r₁) y = I.mul r₁ (I.mul a y) := by
      rw [← centre_mul_comm I.toNARing hr₁.1 a, centre_mul_assoc_left I.toNARing hr₁.1 a y]
    have h2 : I.mul (I.mul b r₂) y = I.mul r₂ (I.mul b y) := by
      rw [← centre_mul_comm I.toNARing hr₂.1 b, centre_mul_assoc_left I.toNARing hr₂.1 b y]
    have h3 : I.mul (I.mul (I.mul a b) r₃) y = I.mul r₃ (I.mul a (I.mul b y)) := by
      rw [← centre_mul_comm I.toNARing hr₃.1 (I.mul a b),
        centre_mul_assoc_left I.toNARing hr₃.1 (I.mul a b) y,
        hass_ab a haS b hbS y hyS]
    simp only [I.right_distrib, h1, h2, h3]
    exact hA_add _ (hA_add _ (hA_add _ (hA_smul r₀ hr₀ y hy) _
      (hA_smul r₁ hr₁ _ (hA_mul_a y hy))) _ (hA_smul r₂ hr₂ _ (hA_mul_b y hy))) _
      (hA_smul r₃ hr₃ _ (hA_mul_a _ (hA_mul_b y hy)))
  have hA : I.toNARing.IsSubring A :=
    ⟨hA_zero, hA_one, fun x hx => (hNeg x).symm ▸ hx, hA_add, hA_mul⟩
  have hA_triv : ∀ x ∈ A, I.inv x = x := by
    rintro _ ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
    simp only [I.inv_add, I.inv_mul, hr₀.2, hr₁.2, hr₂.2, hr₃.2, ha_inv, hb_inv,
      centre_mul_comm I.toNARing hr₁.1 a, centre_mul_comm I.toNARing hr₂.1 b,
      centre_mul_comm I.toNARing hr₃.1 (I.mul b a), hab_comm]
  have hAinv : ∀ x ∈ A, I.inv x ∈ A := fun x hx => (hA_triv x hx).symm ▸ hx
  have hRA : I.realAxis ⊆ A := fun r hr =>
    ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
      I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩
  have hA_assoc : (I.subringInvolutiveRing hA hAinv).toNARing.IsAssoc := fun x y z =>
    Subtype.ext (hass_ab x.1 (hA_sub_Sab x.2) y.1 (hA_sub_Sab y.2) z.1 (hA_sub_Sab z.2))
  have hA_div : (I.subringInvolutiveRing hA hAinv).toNARing.IsDivision := by
    have hAinv_ring : (I.subringInvolutiveRing hA hAinv).toNARing.IsInvertible := by
      intro x hx
      have hx0 : x.1 ≠ I.zero := fun h => hx (Subtype.ext h)
      have hnx : I.norm x.1 ≠ I.zero :=
        I.isAnisotropic_of_hasNoZeroDivisors hDiv.hasNoZeroDivisors x.1 hx0
      have hnxR : (⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ : I.realAxis) ≠
          (I.toNARing.subringNARing I.realAxis_isSubring).zero :=
        fun h => hnx (congrArg Subtype.val h)
      obtain ⟨v, hv, _⟩ := (hAlg ⟨I.norm x.1, I.norm_mem_realAxis x.1⟩ hnxR
        (I.toNARing.subringNARing I.realAxis_isSubring).one).2
      have hvn : I.mul v.1 (I.norm x.1) = I.one := congrArg Subtype.val hv
      refine ⟨⟨I.mul v.1 (I.inv x.1), hA.2.2.2.2 _ (hRA v.2) _ (hAinv x.1 x.2)⟩,
        Subtype.ext ?_, Subtype.ext ?_⟩
      · change I.mul x.1 (I.mul v.1 (I.inv x.1)) = I.one
        rw [← centre_mul_assoc_mid I.toNARing v.2.1 x.1 (I.inv x.1),
          ← centre_mul_comm I.toNARing v.2.1 x.1,
          centre_mul_assoc_left I.toNARing v.2.1 x.1 (I.inv x.1)]
        exact hvn
      · change I.mul (I.mul v.1 (I.inv x.1)) x.1 = I.one
        have hni : I.mul (I.inv x.1) x.1 = I.norm x.1 := by
          simpa only [norm, I.inv_inv] using I.norm_inv x.1
        rw [centre_mul_assoc_left I.toNARing v.2.1 (I.inv x.1) x.1, hni, hvn]
    exact ((NARing.IsAlt.division_tfae hA_assoc.isAltOp).out 3 1).mp hAinv_ring
  have hA_real : (I.subringInvolutiveRing hA hAinv).IsRealField :=
    ⟨hA_div, hA_assoc, fun x => Subtype.ext (hA_triv x.1 x.2)⟩
  -- Uniqueness of {1, a, b, ab} coordinates
  have hbasis_unique : ∀ r₀ ∈ I.realAxis, ∀ r₁ ∈ I.realAxis, ∀ r₂ ∈ I.realAxis, ∀ r₃ ∈ I.realAxis,
      I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃) = I.zero →
      r₀ = I.zero ∧ r₁ = I.zero ∧ r₂ = I.zero ∧ r₃ = I.zero := by
    intro r₀ hr₀ r₁ hr₁ r₂ hr₂ r₃ hr₃ h0
    have hsplit : I.add (I.add (I.add r₀ (I.mul a r₁)) (I.mul b r₂)) (I.mul (I.mul a b) r₃) =
        I.add (I.add r₀ (I.mul b r₂)) (I.mul a (I.add r₁ (I.mul b r₃))) := by
      let := I.toNARing.toAddCommGroup
      rw [I.left_distrib, hass_ab a haS b hbS r₃ (hRS r₃ hr₃)]
      change ((r₀ + I.mul a r₁) + I.mul b r₂) + I.mul a (I.mul b r₃) =
        (r₀ + I.mul b r₂) + (I.mul a r₁ + I.mul a (I.mul b r₃))
      abel
    rw [hsplit] at h0
    have hmemQ : ∀ s₀ ∈ I.realAxis, ∀ s₂ ∈ I.realAxis, I.add s₀ (I.mul b s₂) ∈ Q :=
      fun s₀ hs₀ s₂ hs₂ => ⟨⟨s₀, hRC hs₀⟩, ⟨s₂, hRC hs₂⟩, rfl⟩
    obtain ⟨hQ0, hQ1⟩ := hdisjQ ⟨_, hmemQ r₀ hr₀ r₂ hr₂⟩ ⟨_, hmemQ r₁ hr₁ r₃ hr₃⟩ h0
    have hdisjC : ∀ x y : I.adjSubring I.realAxis c,
        I.add x.1 (I.mul b y.1) = I.zero → x.1 = I.zero ∧ y.1 = I.zero :=
      fun x y hxy => I.subring_inter_mul_eq_zero hAlg hDiv.hasNoZeroDivisors hC hRC hCFD hbC
        x.2 y.2 hxy
    obtain ⟨h00, h20⟩ := hdisjC ⟨r₀, hRC hr₀⟩ ⟨r₂, hRC hr₂⟩ hQ0
    obtain ⟨h10, h30⟩ := hdisjC ⟨r₁, hRC hr₁⟩ ⟨r₃, hRC hr₃⟩ hQ1
    exact ⟨h00, h10, h20, h30⟩
  -- A + cA = X (by dimension 4 + 4 = 8)
  have hAcA_univ : ∀ w : X, ∃ x y : A, w = I.add x.1 (I.mul c y.1) := by
    let := I.realAxisField hAlg
    let := I.toNARing.toAddCommGroup
    let := I.realAxisModule hAlg
    have : Module.Finite I.realAxis X := hFD
    let Asub := I.subringSubmodule hAlg hA hRA
    let f : (Fin 4 → I.realAxis) →ₗ[I.realAxis] Asub :=
      { toFun := fun v => ⟨I.add (I.add (I.add (v 0).1 (I.mul a (v 1).1)) (I.mul b (v 2).1))
            (I.mul (I.mul a b) (v 3).1),
          ⟨(v 0).1, (v 0).2, (v 1).1, (v 1).2, (v 2).1, (v 2).2, (v 3).1, (v 3).2, rfl⟩⟩
        map_add' := fun v w => by
          apply Subtype.ext
          change I.add (I.add (I.add (I.add (v 0).1 (w 0).1)
                (I.mul a (I.add (v 1).1 (w 1).1)))
              (I.mul b (I.add (v 2).1 (w 2).1)))
              (I.mul (I.mul a b) (I.add (v 3).1 (w 3).1)) =
            I.add (I.add (I.add (I.add (v 0).1 (I.mul a (v 1).1)) (I.mul b (v 2).1))
                (I.mul (I.mul a b) (v 3).1))
              (I.add (I.add (I.add (w 0).1 (I.mul a (w 1).1)) (I.mul b (w 2).1))
                (I.mul (I.mul a b) (w 3).1))
          simp only [I.left_distrib]
          change (((v 0).1 + (w 0).1) + (I.mul a (v 1).1 + I.mul a (w 1).1) +
              (I.mul b (v 2).1 + I.mul b (w 2).1)) +
              (I.mul (I.mul a b) (v 3).1 + I.mul (I.mul a b) (w 3).1) =
            ((((v 0).1 + I.mul a (v 1).1) + I.mul b (v 2).1) + I.mul (I.mul a b) (v 3).1) +
              ((((w 0).1 + I.mul a (w 1).1) + I.mul b (w 2).1) + I.mul (I.mul a b) (w 3).1)
          abel
        map_smul' := fun r v => by
          apply Subtype.ext
          have hpull : ∀ u : X, ∀ s ∈ I.realAxis,
              I.mul u (I.mul r.1 s) = I.mul r.1 (I.mul u s) := fun u s hs => by
            rw [← centre_mul_assoc_mid I.toNARing r.2.1 u s,
              ← centre_mul_comm I.toNARing r.2.1 u,
              centre_mul_assoc_left I.toNARing r.2.1 u s]
          change I.add (I.add (I.add (I.mul r.1 (v 0).1) (I.mul a (I.mul r.1 (v 1).1)))
              (I.mul b (I.mul r.1 (v 2).1))) (I.mul (I.mul a b) (I.mul r.1 (v 3).1)) =
            I.mul r.1 (I.add (I.add (I.add (v 0).1 (I.mul a (v 1).1)) (I.mul b (v 2).1))
              (I.mul (I.mul a b) (v 3).1))
          simp only [I.left_distrib, hpull a _ (v 1).2, hpull b _ (v 2).2,
            hpull (I.mul a b) _ (v 3).2] }
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro v w hvw
        have hval := congrArg Subtype.val hvw
        have h0 : I.add (I.add (I.add (I.add (v 0).1 (w 0).1)
              (I.mul a (I.add (v 1).1 (w 1).1)))
            (I.mul b (I.add (v 2).1 (w 2).1)))
            (I.mul (I.mul a b) (I.add (v 3).1 (w 3).1)) = I.zero := by
          have hsum := congrArg (fun t => I.add t (f w).1) hval
          rw [hBool] at hsum
          have hfadd := congrArg Subtype.val (f.map_add v w)
          exact hfadd.trans hsum
        obtain ⟨h0', h1', h2', h3'⟩ := hbasis_unique
          _ (I.realAxis_isSubring.2.2.2.1 _ (v 0).2 _ (w 0).2)
          _ (I.realAxis_isSubring.2.2.2.1 _ (v 1).2 _ (w 1).2)
          _ (I.realAxis_isSubring.2.2.2.1 _ (v 2).2 _ (w 2).2)
          _ (I.realAxis_isSubring.2.2.2.1 _ (v 3).2 _ (w 3).2) h0
        ext i
        fin_cases i
        · exact I.toNARing.add_left_cancel (h0'.trans (hBool (v 0).1).symm) |>.symm
        · exact I.toNARing.add_left_cancel (h1'.trans (hBool (v 1).1).symm) |>.symm
        · exact I.toNARing.add_left_cancel (h2'.trans (hBool (v 2).1).symm) |>.symm
        · exact I.toNARing.add_left_cancel (h3'.trans (hBool (v 3).1).symm) |>.symm
      · rintro ⟨_, r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, rfl⟩
        exact ⟨![⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨r₃, hr₃⟩], Subtype.ext rfl⟩
    let eA : (Fin 4 → I.realAxis) ≃ₗ[I.realAxis] Asub := LinearEquiv.ofBijective f hf_bij
    have hAfin : Module.finrank I.realAxis Asub = 4 := by
      rw [← eA.finrank_eq, Module.finrank_fin_fun]
    have : Module.Finite I.realAxis Asub := Module.Finite.equiv eA
    let Lc : Asub →ₗ[I.realAxis] X :=
      { toFun := fun x => I.mul c x.1
        map_add' := fun x y => I.left_distrib c x.1 y.1
        map_smul' := fun r x => by
          change I.mul c (I.mul r.1 x.1) = I.mul r.1 (I.mul c x.1)
          rw [← centre_mul_assoc_mid I.toNARing r.2.1 c x.1,
            ← centre_mul_comm I.toNARing r.2.1 c,
            centre_mul_assoc_left I.toNARing r.2.1 c x.1] }
    have hc0 : c ≠ I.zero := fun h => hc_inv (by rw [h, I.inv_zero])
    have hLc_inj : Function.Injective Lc := by
      intro x y hxy
      have h0 : I.mul c (I.toNARing.sub x.1 y.1) = I.zero := by
        rw [I.toNARing.mul_sub, I.toNARing.sub_eq_zero]; exact hxy
      exact Subtype.ext (I.toNARing.sub_eq_zero.mp
        ((I.toNARing.hasNoZeroDivisors_iff.mp hDiv.hasNoZeroDivisors _ _ h0).resolve_left hc0))
    have hcA_disj : Asub ⊓ LinearMap.range Lc = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨hxA, ⟨y, rfl⟩⟩
      by_cases hy0 : y.1 = I.zero
      · change I.mul c y.1 = I.zero; rw [hy0, I.toNARing.mul_zero]
      · exfalso
        have hy_ne : y ≠ (I.toNARing.subringNARing hA).zero := fun h => hy0 (congrArg Subtype.val h)
        obtain ⟨z, hz, _⟩ := (hA_div y hy_ne ⟨I.mul c y.1, hxA⟩).2
        have hzy : I.mul z.1 y.1 = I.mul c y.1 := congrArg Subtype.val hz
        have hcz : c = z.1 := (hDiv y.1 hy0 (I.mul c y.1)).2.unique rfl hzy
        exact hc_inv (by rw [hcz, hA_triv z.1 z.2])
    have : Module.Finite I.realAxis (LinearMap.range Lc) := Module.Finite.range Lc
    have hsup_fin : Module.finrank I.realAxis ↥(Asub ⊔ LinearMap.range Lc) = 8 := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq Asub (LinearMap.range Lc)
      rw [hcA_disj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hLc_inj, hAfin] at hsup
      omega
    have htop : Asub ⊔ LinearMap.range Lc = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hsup_fin.trans hFin8.symm)
    intro w
    have hw : w ∈ Asub ⊔ LinearMap.range Lc := by rw [htop]; trivial
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨x, hx, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨⟨x, hx⟩, y, rfl⟩
  exact ⟨⟨hOct, hBool, a, b, c, ha_inv, hb_inv, htr_c, ha_sq, hb_sq,
    I.adjSubring I.realAxis c, hC, hCinv, rfl, hC_complex,
    Q, hQ, hQinv, rfl, hQ_quat,
    A, hA, hAinv, rfl, hA_real,
    hb_conj, ha_conj, hQaQ_univ, hAcA_univ,
    fun x y => ha_cd1 x y, fun x y => ha_cd2 x y, fun x y => ha_cd3 x y,
    hbasis_unique⟩⟩

/-! ### Real part, vector product, Exercise 31.10.2, and Propositions 31.10.3–31.10.5 -/

namespace BooleanOctonionDecomp

variable {I : InvolutiveRing X} (D : BooleanOctonionDecomp I)
include D

/-- Helper: `-x = x` in a Boolean ring. -/
lemma neg_eq (x : X) : I.toNARing.neg x = x := (I.toNARing.neg_unique (D.hBool x)).symm

/-- Helper: `x - y = x + y` in a Boolean ring. -/
lemma sub_eq_add (x y : X) : I.toNARing.sub x y = I.add x y := by
  simp only [NARing.sub, D.neg_eq]

/-- Helper: `c̄ = c + 1`. -/
lemma inv_c_eq : I.inv D.c = I.add D.c I.one := by
  let := I.toNARing.toAddCommGroup
  have h : I.add D.c (I.inv D.c) = I.one := D.trace_c
  have h1 := congrArg (fun t => I.add D.c t) h
  rw [I.add_assoc, D.hBool D.c, I.zero_add] at h1
  exact h1

/-- Helper: `a, b, ab ∈ A`, `1 ∈ A`, `c ∈ C ⊆ Q`, `b ∈ Q`. -/
lemma a_mem_A : D.a ∈ D.A := by
  rw [D.hA_eq]
  exact ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
    I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
    by simp [I.mul_one, I.toNARing.mul_zero, I.add_zero, I.zero_add]⟩

lemma b_mem_A : D.b ∈ D.A := by
  rw [D.hA_eq]
  exact ⟨I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
    I.one, I.realAxis_isSubring.2.1, I.zero, I.realAxis_isSubring.1,
    by simp [I.mul_one, I.toNARing.mul_zero, I.add_zero, I.zero_add]⟩

lemma ab_mem_A : I.mul D.a D.b ∈ D.A := D.hA.2.2.2.2 _ D.a_mem_A _ D.b_mem_A

lemma c_mem_C : D.c ∈ D.C := by
  rw [D.hC_eq]
  exact ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
    by rw [I.mul_one, I.zero_add]⟩

lemma c_mem_Q : D.c ∈ D.Q := by
  rw [D.hQ_eq]
  exact ⟨⟨D.c, D.c_mem_C⟩, ⟨I.zero, D.hC.1⟩, by rw [I.toNARing.mul_zero, I.add_zero]⟩

lemma b_mem_Q : D.b ∈ D.Q := by
  rw [D.hQ_eq]
  exact ⟨⟨I.zero, D.hC.1⟩, ⟨I.one, D.hC.2.1⟩, by rw [I.mul_one, I.zero_add]⟩

lemma ab_comm : I.mul D.a D.b = I.mul D.b D.a := by
  rw [D.conj_a D.b D.b_mem_Q, D.inv_b]

/-- Helper: `A` is commutative and associative. -/
lemma A_comm {x y : X} (hx : x ∈ D.A) (hy : y ∈ D.A) : I.mul x y = I.mul y x :=
  congrArg Subtype.val (D.hA_real.isComm ⟨x, hx⟩ ⟨y, hy⟩)

lemma A_assoc {x y z : X} (hx : x ∈ D.A) (hy : y ∈ D.A) (hz : z ∈ D.A) :
    I.mul (I.mul x y) z = I.mul x (I.mul y z) :=
  congrArg Subtype.val (D.hA_real.2.1 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩)

lemma mem_A_decomp (x : D.A) :
    ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
      x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂)) (I.mul (I.mul D.a D.b) r₃) := by
  rcases x with ⟨y, hy⟩
  rw [D.hA_eq] at hy
  exact hy

/-- The real part `ℝ(x) ∈ ℝ(X)` of an element `x ∈ A` (§31.10): the coefficient of `1` in the
unique decomposition `x = r₀ + a r₁ + b r₂ + (ab) r₃`. -/
noncomputable def realPart (x : D.A) : X :=
  Classical.choose (D.mem_A_decomp x)

lemma realPart_mem_realAxis (x : D.A) : D.realPart x ∈ I.realAxis :=
  (Classical.choose_spec (D.mem_A_decomp x)).1

lemma realPart_eq_of_decomp (x : D.A) {r₀ r₁ r₂ r₃ : X}
    (hr₀ : r₀ ∈ I.realAxis) (hr₁ : r₁ ∈ I.realAxis) (hr₂ : r₂ ∈ I.realAxis) (hr₃ : r₃ ∈ I.realAxis)
    (hx : x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂))
      (I.mul (I.mul D.a D.b) r₃)) :
    D.realPart x = r₀ := by
  have hspec := Classical.choose_spec (D.mem_A_decomp x :
    ∃ s₀ ∈ I.realAxis, ∃ s₁ ∈ I.realAxis, ∃ s₂ ∈ I.realAxis, ∃ s₃ ∈ I.realAxis,
      x.1 = I.add (I.add (I.add s₀ (I.mul D.a s₁)) (I.mul D.b s₂))
        (I.mul (I.mul D.a D.b) s₃))
  obtain ⟨hs₀, s₁, hs₁, s₂, hs₂, s₃, hs₃, hsx⟩ := hspec
  have h0 : I.add (I.add (I.add (I.add (D.realPart x) r₀) (I.mul D.a (I.add s₁ r₁)))
      (I.mul D.b (I.add s₂ r₂))) (I.mul (I.mul D.a D.b) (I.add s₃ r₃)) = I.zero := by
    let := I.toNARing.toAddCommGroup
    simp only [I.left_distrib]
    have hsum : I.add x.1 x.1 = I.zero := D.hBool x.1
    calc ((D.realPart x + r₀) + (I.mul D.a s₁ + I.mul D.a r₁) +
            (I.mul D.b s₂ + I.mul D.b r₂)) +
            (I.mul (I.mul D.a D.b) s₃ + I.mul (I.mul D.a D.b) r₃)
        = ((((D.realPart x + I.mul D.a s₁) + I.mul D.b s₂) + I.mul (I.mul D.a D.b) s₃)) +
            ((((r₀ + I.mul D.a r₁) + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃)) := by abel
      _ = I.add x.1 x.1 := congrArg₂ I.add hsx.symm hx.symm
      _ = I.zero := hsum
  have h00 := (D.basis_unique _ (I.realAxis_isSubring.2.2.2.1 _ hs₀ _ hr₀)
    _ (I.realAxis_isSubring.2.2.2.1 _ hs₁ _ hr₁)
    _ (I.realAxis_isSubring.2.2.2.1 _ hs₂ _ hr₂)
    _ (I.realAxis_isSubring.2.2.2.1 _ hs₃ _ hr₃) h0).1
  exact (I.toNARing.add_left_cancel (h00.trans (D.hBool (D.realPart x)).symm)).symm

lemma realPart_add (x y : D.A) :
    D.realPart ⟨I.add x.1 y.1, D.hA.2.2.2.1 _ x.2 _ y.2⟩ = I.add (D.realPart x) (D.realPart y) := by
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, hx⟩ :
      ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
        x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂))
          (I.mul (I.mul D.a D.b) r₃) := D.mem_A_decomp x
  obtain ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, s₃, hs₃, hy⟩ :
      ∃ s₀ ∈ I.realAxis, ∃ s₁ ∈ I.realAxis, ∃ s₂ ∈ I.realAxis, ∃ s₃ ∈ I.realAxis,
        y.1 = I.add (I.add (I.add s₀ (I.mul D.a s₁)) (I.mul D.b s₂))
          (I.mul (I.mul D.a D.b) s₃) := D.mem_A_decomp y
  rw [D.realPart_eq_of_decomp x hr₀ hr₁ hr₂ hr₃ hx, D.realPart_eq_of_decomp y hs₀ hs₁ hs₂ hs₃ hy]
  refine D.realPart_eq_of_decomp ⟨I.add x.1 y.1, D.hA.2.2.2.1 _ x.2 _ y.2⟩
    (I.realAxis_isSubring.2.2.2.1 _ hr₀ _ hs₀) (I.realAxis_isSubring.2.2.2.1 _ hr₁ _ hs₁)
    (I.realAxis_isSubring.2.2.2.1 _ hr₂ _ hs₂) (I.realAxis_isSubring.2.2.2.1 _ hr₃ _ hs₃) ?_
  dsimp only
  rw [hx, hy]
  let := I.toNARing.toAddCommGroup
  simp only [I.left_distrib]
  change (((r₀ + I.mul D.a r₁) + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃) +
      (((s₀ + I.mul D.a s₁) + I.mul D.b s₂) + I.mul (I.mul D.a D.b) s₃) =
    (((r₀ + s₀) + (I.mul D.a r₁ + I.mul D.a s₁)) + (I.mul D.b r₂ + I.mul D.b s₂)) +
      (I.mul (I.mul D.a D.b) r₃ + I.mul (I.mul D.a D.b) s₃)
  abel

lemma realPart_smul {r : X} (hr : r ∈ I.realAxis) (x : D.A) :
    D.realPart ⟨I.mul r x.1, D.hA.2.2.2.2 _ (by
      rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
        I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩) _ x.2⟩ =
    I.mul r (D.realPart x) := by
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, hx⟩ :
      ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
        x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂))
          (I.mul (I.mul D.a D.b) r₃) := D.mem_A_decomp x
  rw [D.realPart_eq_of_decomp x hr₀ hr₁ hr₂ hr₃ hx]
  refine D.realPart_eq_of_decomp _
    (I.realAxis_isSubring.2.2.2.2 _ hr _ hr₀) (I.realAxis_isSubring.2.2.2.2 _ hr _ hr₁)
    (I.realAxis_isSubring.2.2.2.2 _ hr _ hr₂) (I.realAxis_isSubring.2.2.2.2 _ hr _ hr₃) ?_
  change I.mul r x.1 = _
  rw [hx]
  have hpull : ∀ u : X, ∀ s ∈ I.realAxis, I.mul r (I.mul u s) = I.mul u (I.mul r s) := by
    intro u s hs
    rw [← centre_mul_assoc_left I.toNARing hr.1 u s, centre_mul_comm I.toNARing hr.1 u,
      centre_mul_assoc_mid I.toNARing hr.1 u s]
  simp only [I.left_distrib, hpull D.a r₁ hr₁, hpull D.b r₂ hr₂, hpull (I.mul D.a D.b) r₃ hr₃]

lemma realPart_one : D.realPart ⟨I.one, D.hA.2.1⟩ = I.one :=
  D.realPart_eq_of_decomp ⟨I.one, D.hA.2.1⟩ I.realAxis_isSubring.2.1 I.realAxis_isSubring.1
    I.realAxis_isSubring.1 I.realAxis_isSubring.1 (by simp [I.toNARing.mul_zero, I.add_zero])

lemma realPart_a : D.realPart ⟨D.a, D.a_mem_A⟩ = I.zero :=
  D.realPart_eq_of_decomp ⟨D.a, D.a_mem_A⟩ I.realAxis_isSubring.1 I.realAxis_isSubring.2.1
    I.realAxis_isSubring.1 I.realAxis_isSubring.1
    (by simp [I.mul_one, I.toNARing.mul_zero, I.add_zero, I.zero_add])

lemma realPart_b : D.realPart ⟨D.b, D.b_mem_A⟩ = I.zero :=
  D.realPart_eq_of_decomp ⟨D.b, D.b_mem_A⟩ I.realAxis_isSubring.1 I.realAxis_isSubring.1
    I.realAxis_isSubring.2.1 I.realAxis_isSubring.1
    (by simp [I.mul_one, I.toNARing.mul_zero, I.add_zero, I.zero_add])

lemma realPart_ab : D.realPart ⟨I.mul D.a D.b, D.ab_mem_A⟩ = I.zero :=
  D.realPart_eq_of_decomp ⟨I.mul D.a D.b, D.ab_mem_A⟩ I.realAxis_isSubring.1
    I.realAxis_isSubring.1 I.realAxis_isSubring.1 I.realAxis_isSubring.2.1
    (by simp [I.mul_one, I.toNARing.mul_zero, I.add_zero, I.zero_add])

/-- The vector product `x × y := x · y + ℝ(x · y) + x · ℝ(y) + ℝ(x) · y` on `A` (§31.10). -/
noncomputable def vecProd (x y : D.A) : X :=
  I.add (I.add (I.add (I.mul x.1 y.1)
    (D.realPart ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩))
    (I.mul x.1 (D.realPart y)))
    (I.mul (D.realPart x) y.1)

lemma vecProd_comm (x y : D.A) : D.vecProd x y = D.vecProd y x := by
  let := I.toNARing.toAddCommGroup
  simp only [vecProd]
  have hxy : (⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩ : D.A) =
      ⟨I.mul y.1 x.1, D.hA.2.2.2.2 _ y.2 _ x.2⟩ := Subtype.ext (D.A_comm x.2 y.2)
  rw [hxy, D.A_comm x.2 y.2,
    centre_mul_comm I.toNARing (D.realPart_mem_realAxis y).1 x.1,
    centre_mul_comm I.toNARing (D.realPart_mem_realAxis x).1 y.1]
  change ((I.mul y.1 x.1 + D.realPart ⟨I.mul y.1 x.1, _⟩) + I.mul x.1 (D.realPart y)) +
      I.mul y.1 (D.realPart x) =
    ((I.mul y.1 x.1 + D.realPart ⟨I.mul y.1 x.1, _⟩) + I.mul y.1 (D.realPart x)) +
      I.mul x.1 (D.realPart y)
  abel

lemma vecProd_self (x : D.A) : D.vecProd x x = I.zero := by
  let := I.toNARing.toAddCommGroup
  -- x² = x · x̄ = n(x) ∈ R, so realPart(x²) = x²
  have hsqR : I.mul x.1 x.1 ∈ I.realAxis := by
    have htriv : I.inv x.1 = x.1 := congrArg Subtype.val (D.hA_real.2.2 x)
    have hn : I.mul x.1 x.1 = I.norm x.1 := by simp only [norm, htriv]
    rw [hn]; exact I.norm_mem_realAxis x.1
  have hrx2 : D.realPart ⟨I.mul x.1 x.1, D.hA.2.2.2.2 _ x.2 _ x.2⟩ = I.mul x.1 x.1 :=
    D.realPart_eq_of_decomp _ hsqR I.realAxis_isSubring.1 I.realAxis_isSubring.1
      I.realAxis_isSubring.1 (by simp [I.toNARing.mul_zero, I.add_zero])
  simp only [vecProd, hrx2, D.hBool (I.mul x.1 x.1), I.zero_add,
    centre_mul_comm I.toNARing (D.realPart_mem_realAxis x).1 x.1]
  exact D.hBool _

lemma vecProd_one_left (y : D.A) : D.vecProd ⟨I.one, D.hA.2.1⟩ y = I.zero := by
  simp only [vecProd, I.one_mul, D.realPart_one]
  let := I.toNARing.toAddCommGroup
  calc ((y.1 + D.realPart y) + D.realPart y) + y.1
      = (y.1 + y.1) + (D.realPart y + D.realPart y) := by abel
    _ = I.zero := by
        change I.add (I.add y.1 y.1) (I.add (D.realPart y) (D.realPart y)) = I.zero
        rw [D.hBool, D.hBool, I.add_zero]

/-- Exercise 31.10.2: For distinct basis vectors `x, y ∈ {a, b, ab}`, `x × y = x · y`. -/
lemma vecProd_basis :
    D.vecProd ⟨D.a, D.a_mem_A⟩ ⟨D.b, D.b_mem_A⟩ = I.mul D.a D.b ∧
    D.vecProd ⟨D.a, D.a_mem_A⟩ ⟨I.mul D.a D.b, D.ab_mem_A⟩ = I.mul D.a (I.mul D.a D.b) ∧
    D.vecProd ⟨D.b, D.b_mem_A⟩ ⟨I.mul D.a D.b, D.ab_mem_A⟩ = I.mul D.b (I.mul D.a D.b) := by
  have h1 : D.vecProd ⟨D.a, D.a_mem_A⟩ ⟨D.b, D.b_mem_A⟩ = I.mul D.a D.b := by
    simp only [vecProd, D.realPart_a, D.realPart_b, D.realPart_ab,
      I.toNARing.mul_zero, I.toNARing.zero_mul, I.add_zero]
  have h2 : D.vecProd ⟨D.a, D.a_mem_A⟩ ⟨I.mul D.a D.b, D.ab_mem_A⟩ =
      I.mul D.a (I.mul D.a D.b) := by
    have hr : D.realPart ⟨I.mul D.a (I.mul D.a D.b), D.hA.2.2.2.2 _ D.a_mem_A _ D.ab_mem_A⟩ =
        I.zero := by
      refine D.realPart_eq_of_decomp _ I.realAxis_isSubring.1 I.realAxis_isSubring.1 D.a_sq
        I.realAxis_isSubring.1 ?_
      simp only [I.toNARing.mul_zero, I.add_zero, I.zero_add]
      rw [← D.A_assoc D.a_mem_A D.a_mem_A D.b_mem_A, centre_mul_comm I.toNARing D.a_sq.1 D.b]
    simp only [vecProd, D.realPart_a, D.realPart_ab, hr,
      I.toNARing.mul_zero, I.toNARing.zero_mul, I.add_zero]
  have h3 : D.vecProd ⟨D.b, D.b_mem_A⟩ ⟨I.mul D.a D.b, D.ab_mem_A⟩ =
      I.mul D.b (I.mul D.a D.b) := by
    have hr : D.realPart ⟨I.mul D.b (I.mul D.a D.b), D.hA.2.2.2.2 _ D.b_mem_A _ D.ab_mem_A⟩ =
        I.zero := by
      refine D.realPart_eq_of_decomp _ I.realAxis_isSubring.1 D.b_sq I.realAxis_isSubring.1
        I.realAxis_isSubring.1 ?_
      simp only [I.toNARing.mul_zero, I.add_zero, I.zero_add]
      rw [D.ab_comm, ← D.A_assoc D.b_mem_A D.b_mem_A D.a_mem_A,
        centre_mul_comm I.toNARing D.b_sq.1 D.a]
    simp only [vecProd, D.realPart_b, D.realPart_ab, hr,
      I.toNARing.mul_zero, I.toNARing.zero_mul, I.add_zero]
  exact ⟨h1, h2, h3⟩

/-- Proposition 31.10.3: `[c, x] = x + ℝ(x)` for all `x ∈ A`. -/
theorem comm_c (x : D.A) :
    I.toNARing.comm D.c x.1 = I.add x.1 (D.realPart x) := by
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, hx⟩ :
      ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
        x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂))
          (I.mul (I.mul D.a D.b) r₃) := D.mem_A_decomp x
  rw [D.realPart_eq_of_decomp x hr₀ hr₁ hr₂ hr₃ hx, hx]
  have hca : I.toNARing.comm D.c D.a = D.a := by
    rw [NARing.comm, D.sub_eq_add]
    have h1 : I.mul D.c D.a = I.add (I.mul D.a D.c) D.a := by
      have h'' : I.mul D.c D.a = I.mul D.a (I.add D.c I.one) := by
        rw [← D.inv_c_eq, D.conj_a (I.inv D.c) (D.hQinv D.c D.c_mem_Q), I.inv_inv]
      rw [h'', I.left_distrib, I.mul_one]
    rw [h1, ← I.add_assoc, I.toNARing.add_comm D.a (I.mul D.a D.c), I.add_assoc,
      D.hBool, I.zero_add]
  have hcb : I.toNARing.comm D.c D.b = D.b := by
    rw [NARing.comm, D.sub_eq_add]
    have h1 : I.mul D.c D.b = I.add (I.mul D.b D.c) D.b := by
      have h : I.mul D.c D.b = I.mul D.b (I.inv D.c) := by
        rw [D.conj_b (I.inv D.c) (D.hCinv D.c D.c_mem_C), I.inv_inv]
      rw [h, D.inv_c_eq, I.left_distrib, I.mul_one]
    rw [h1, ← I.add_assoc, I.toNARing.add_comm D.b (I.mul D.b D.c), I.add_assoc,
      D.hBool, I.zero_add]
  have hcab : I.toNARing.comm D.c (I.mul D.a D.b) = I.mul D.a D.b := by
    rw [NARing.comm, D.sub_eq_add]
    have h1 : I.mul D.c (I.mul D.a D.b) = I.add (I.mul (I.mul D.a D.b) D.c) (I.mul D.a D.b) := by
      rw [D.a_cd_left ⟨D.c, D.c_mem_Q⟩ ⟨D.b, D.b_mem_Q⟩, D.inv_c_eq, I.right_distrib,
        I.one_mul, I.left_distrib, D.a_cd_right ⟨D.b, D.b_mem_Q⟩ ⟨D.c, D.c_mem_Q⟩]
    rw [h1, ← I.add_assoc, I.toNARing.add_comm (I.mul D.a D.b) (I.mul (I.mul D.a D.b) D.c),
      I.add_assoc, D.hBool, I.zero_add]
  have hcomm_r : ∀ u : X, ∀ r ∈ I.realAxis,
      I.toNARing.comm D.c (I.mul u r) = I.mul (I.toNARing.comm D.c u) r := by
    intro u r hr
    simp only [NARing.comm, D.sub_eq_add, I.right_distrib,
      centre_mul_assoc_right I.toNARing hr.1 D.c u,
      centre_mul_assoc_mid I.toNARing hr.1 u D.c,
      centre_mul_comm I.toNARing hr.1 D.c,
      ← centre_mul_assoc_right I.toNARing hr.1 u D.c]
  simp only [I.toNARing.comm_add_right, hcomm_r D.a r₁ hr₁, hcomm_r D.b r₂ hr₂,
    hcomm_r (I.mul D.a D.b) r₃ hr₃, hca, hcb, hcab]
  have hcr₀ : I.toNARing.comm D.c r₀ = I.zero := by
    rw [I.toNARing.comm_eq_zero_iff]; exact (centre_mul_comm I.toNARing hr₀.1 D.c).symm
  rw [hcr₀, I.zero_add]
  let := I.toNARing.toAddCommGroup
  calc (I.mul D.a r₁ + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃
      = (((r₀ + I.mul D.a r₁) + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃) + r₀ := by
        have h : r₀ + r₀ = 0 := D.hBool r₀
        calc (I.mul D.a r₁ + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃
            = (r₀ + r₀) + ((I.mul D.a r₁ + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃) := by
              rw [h, zero_add]
          _ = (((r₀ + I.mul D.a r₁) + I.mul D.b r₂) + I.mul (I.mul D.a D.b) r₃) + r₀ := by abel

/-- Proposition 31.10.4: `[c, x, y] = x × y` for all `x, y ∈ A`. -/
theorem assoc_c (x y : D.A) :
    I.toNARing.assoc D.c x.1 y.1 = D.vecProd x y := by
  -- Bilinearity of both sides over R reduces to basis pairs in {1, a, b, ab}
  have hvp_add_l : ∀ u v w : D.A,
      D.vecProd ⟨I.add u.1 v.1, D.hA.2.2.2.1 _ u.2 _ v.2⟩ w =
      I.add (D.vecProd u w) (D.vecProd v w) := by
    intro u v w
    let := I.toNARing.toAddCommGroup
    simp only [vecProd, I.right_distrib, D.realPart_add]
    have hmul : (⟨I.mul (I.add u.1 v.1) w.1, D.hA.2.2.2.2 _ (D.hA.2.2.2.1 _ u.2 _ v.2) _ w.2⟩ :
        D.A) = ⟨I.add (I.mul u.1 w.1) (I.mul v.1 w.1),
          D.hA.2.2.2.1 _ (D.hA.2.2.2.2 _ u.2 _ w.2) _ (D.hA.2.2.2.2 _ v.2 _ w.2)⟩ :=
      Subtype.ext (I.right_distrib u.1 v.1 w.1)
    rw [D.realPart_add ⟨I.mul u.1 w.1, D.hA.2.2.2.2 _ u.2 _ w.2⟩
      ⟨I.mul v.1 w.1, D.hA.2.2.2.2 _ v.2 _ w.2⟩]
    change (((I.mul u.1 w.1 + I.mul v.1 w.1) +
        (D.realPart ⟨I.mul u.1 w.1, _⟩ + D.realPart ⟨I.mul v.1 w.1, _⟩)) +
        (I.mul u.1 (D.realPart w) + I.mul v.1 (D.realPart w))) +
        (I.mul (D.realPart u) w.1 + I.mul (D.realPart v) w.1) =
      (((I.mul u.1 w.1 + D.realPart ⟨I.mul u.1 w.1, _⟩) + I.mul u.1 (D.realPart w)) +
        I.mul (D.realPart u) w.1) +
      (((I.mul v.1 w.1 + D.realPart ⟨I.mul v.1 w.1, _⟩) + I.mul v.1 (D.realPart w)) +
        I.mul (D.realPart v) w.1)
    abel
  have hvp_smul_l : ∀ r : X, (hr : r ∈ I.realAxis) → ∀ u w : D.A,
      D.vecProd ⟨I.mul r u.1, D.hA.2.2.2.2 _ (by
        rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
          I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩) _ u.2⟩ w =
      I.mul r (D.vecProd u w) := by
    intro r hr u w
    simp only [vecProd, I.left_distrib, centre_mul_assoc_left I.toNARing hr.1]
    rw [D.realPart_smul hr ⟨I.mul u.1 w.1, D.hA.2.2.2.2 _ u.2 _ w.2⟩,
      D.realPart_smul hr, centre_mul_assoc_left I.toNARing hr.1]
  have hass_smul_mid : ∀ r : X, (hr : r ∈ I.realAxis) → ∀ u v : X,
      I.toNARing.assoc D.c (I.mul r u) v = I.mul r (I.toNARing.assoc D.c u v) := by
    intro r hr u v
    simp only [NARing.assoc, D.sub_eq_add, I.left_distrib,
      ← centre_mul_assoc_mid I.toNARing hr.1 D.c,
      ← centre_mul_comm I.toNARing hr.1 D.c,
      centre_mul_assoc_left I.toNARing hr.1]
  have hass_smul_right : ∀ r : X, (hr : r ∈ I.realAxis) → ∀ u v : X,
      I.toNARing.assoc D.c u (I.mul r v) = I.mul r (I.toNARing.assoc D.c u v) := by
    intro r hr u v
    simp only [NARing.assoc, D.sub_eq_add, I.left_distrib,
      ← centre_mul_assoc_mid I.toNARing hr.1 (I.mul D.c u) v,
      ← centre_mul_comm I.toNARing hr.1 (I.mul D.c u),
      ← centre_mul_assoc_mid I.toNARing hr.1 u v,
      ← centre_mul_comm I.toNARing hr.1 u,
      ← centre_mul_assoc_mid I.toNARing hr.1 D.c (I.mul u v),
      ← centre_mul_comm I.toNARing hr.1 D.c,
      centre_mul_assoc_left I.toNARing hr.1]
  have hass_symm : ∀ u v : X, I.toNARing.assoc D.c u v = I.toNARing.assoc D.c v u := by
    intro u v
    rw [D.hOct.2.2.assoc_swap_right D.c u v, D.neg_eq]
  -- Check the 3 nontrivial basis pairs: (a, b), (a, ab), (b, ab)
  have h_ab : I.toNARing.assoc D.c D.a D.b = I.mul D.a D.b := by
    rw [NARing.assoc, D.sub_eq_add]
    have hca : I.mul D.c D.a = I.mul D.a (I.inv D.c) := by
      rw [D.conj_a (I.inv D.c) (D.hQinv D.c D.c_mem_Q), I.inv_inv]
    have hcb : I.mul (I.inv D.c) D.b = I.mul D.b D.c := by
      rw [D.conj_b D.c D.c_mem_C]
    rw [hca, D.a_cd_right ⟨I.inv D.c, D.hQinv D.c D.c_mem_Q⟩ ⟨D.b, D.b_mem_Q⟩,
      D.a_cd_left ⟨D.c, D.c_mem_Q⟩ ⟨D.b, D.b_mem_Q⟩, hcb, ← I.left_distrib, ← I.left_distrib,
      I.toNARing.add_comm (I.inv D.c) D.c, D.trace_c, I.mul_one]
  have h_aab : I.toNARing.assoc D.c D.a (I.mul D.a D.b) = I.mul D.a (I.mul D.a D.b) := by
    rw [NARing.assoc, D.sub_eq_add]
    have hca : I.mul D.c D.a = I.mul D.a (I.inv D.c) := by
      rw [D.conj_a (I.inv D.c) (D.hQinv D.c D.c_mem_Q), I.inv_inv]
    have h1 : I.mul (I.mul D.c D.a) (I.mul D.a D.b) = I.mul (I.mul D.a D.a) (I.mul D.b D.c) := by
      rw [hca, D.a_cd_both ⟨I.inv D.c, D.hQinv D.c D.c_mem_Q⟩ ⟨D.b, D.b_mem_Q⟩, I.inv_inv]
    have h2 : I.mul D.c (I.mul D.a (I.mul D.a D.b)) =
        I.mul (I.mul D.a D.a) (I.mul D.b (I.inv D.c)) := by
      rw [← D.A_assoc D.a_mem_A D.a_mem_A D.b_mem_A,
        ← centre_mul_assoc_mid I.toNARing D.a_sq.1 D.c D.b,
        ← centre_mul_comm I.toNARing D.a_sq.1 D.c,
        centre_mul_assoc_left I.toNARing D.a_sq.1 D.c D.b,
        D.conj_b (I.inv D.c) (D.hCinv D.c D.c_mem_C), I.inv_inv]
    rw [h1, h2, ← I.left_distrib, ← I.left_distrib, D.trace_c, I.mul_one,
      D.A_assoc D.a_mem_A D.a_mem_A D.b_mem_A]
  have h_bab : I.toNARing.assoc D.c D.b (I.mul D.a D.b) = I.mul D.b (I.mul D.a D.b) := by
    rw [NARing.assoc, D.sub_eq_add]
    have hcbQ : I.mul D.c D.b ∈ D.Q := D.hQ.2.2.2.2 _ D.c_mem_Q _ D.b_mem_Q
    have hcb_inv : I.inv (I.mul D.c D.b) = I.mul D.c D.b := by
      rw [I.inv_mul, D.inv_b, D.conj_b (I.inv D.c) (D.hCinv D.c D.c_mem_C), I.inv_inv]
    have h1 : I.mul (I.mul D.c D.b) (I.mul D.a D.b) =
        I.mul (I.mul D.b D.b) (I.mul (I.inv D.c) D.a) := by
      rw [D.a_cd_left ⟨I.mul D.c D.b, hcbQ⟩ ⟨D.b, D.b_mem_Q⟩, hcb_inv,
        ← D.hOct.2.2.2 D.c D.b,
        ← centre_mul_assoc_right I.toNARing D.b_sq.1 D.a D.c,
        ← centre_mul_comm I.toNARing D.b_sq.1 (I.mul D.a D.c),
        D.conj_a D.c D.c_mem_Q]
    have h2 : I.mul D.c (I.mul D.b (I.mul D.a D.b)) =
        I.mul (I.mul D.b D.b) (I.mul D.c D.a) := by
      rw [D.ab_comm, ← D.A_assoc D.b_mem_A D.b_mem_A D.a_mem_A,
        ← centre_mul_assoc_mid I.toNARing D.b_sq.1 D.c D.a,
        ← centre_mul_comm I.toNARing D.b_sq.1 D.c,
        centre_mul_assoc_left I.toNARing D.b_sq.1 D.c D.a]
    rw [h1, h2, ← I.left_distrib, ← I.right_distrib, I.toNARing.add_comm (I.inv D.c) D.c,
      D.trace_c, I.one_mul, D.ab_comm, ← D.A_assoc D.b_mem_A D.b_mem_A D.a_mem_A]
  -- Now prove the general case by decomposing x and y into {1, a, b, ab}
  have hbasis_all : ∀ u v : D.A,
      (u.1 = I.one ∨ u.1 = D.a ∨ u.1 = D.b ∨ u.1 = I.mul D.a D.b) →
      (v.1 = I.one ∨ v.1 = D.a ∨ v.1 = D.b ∨ v.1 = I.mul D.a D.b) →
      I.toNARing.assoc D.c u.1 v.1 = D.vecProd u v := by
    intro u v hu hv
    rcases hu with hu | hu | hu | hu
    · have : u = ⟨I.one, D.hA.2.1⟩ := Subtype.ext hu
      rw [this, D.vecProd_one_left]
      simp only [NARing.assoc, I.mul_one, I.one_mul, D.sub_eq_add]; exact D.hBool _
    · rcases hv with hv | hv | hv | hv
      · have : v = ⟨I.one, D.hA.2.1⟩ := Subtype.ext hv
        rw [this, D.vecProd_comm, D.vecProd_one_left]
        simp only [NARing.assoc, I.mul_one, D.sub_eq_add]; exact D.hBool _
      · have : u = v := Subtype.ext (hu.trans hv.symm)
        rw [this, D.vecProd_self]
        exact (I.toNARing.assoc_eq_zero_iff D.c v.1 v.1).mpr (D.hOct.2.2.2 D.c v.1).symm
      · have hu' : u = ⟨D.a, D.a_mem_A⟩ := Subtype.ext hu
        have hv' : v = ⟨D.b, D.b_mem_A⟩ := Subtype.ext hv
        rw [hu', hv', D.vecProd_basis.1]; exact h_ab
      · have hu' : u = ⟨D.a, D.a_mem_A⟩ := Subtype.ext hu
        have hv' : v = ⟨I.mul D.a D.b, D.ab_mem_A⟩ := Subtype.ext hv
        rw [hu', hv', D.vecProd_basis.2.1]; exact h_aab
    · rcases hv with hv | hv | hv | hv
      · have : v = ⟨I.one, D.hA.2.1⟩ := Subtype.ext hv
        rw [this, D.vecProd_comm, D.vecProd_one_left]
        simp only [NARing.assoc, I.mul_one, D.sub_eq_add]; exact D.hBool _
      · have hu' : u = ⟨D.b, D.b_mem_A⟩ := Subtype.ext hu
        have hv' : v = ⟨D.a, D.a_mem_A⟩ := Subtype.ext hv
        rw [hu', hv', hass_symm, D.vecProd_comm, D.vecProd_basis.1]; exact h_ab
      · have : u = v := Subtype.ext (hu.trans hv.symm)
        rw [this, D.vecProd_self]
        exact (I.toNARing.assoc_eq_zero_iff D.c v.1 v.1).mpr (D.hOct.2.2.2 D.c v.1).symm
      · have hu' : u = ⟨D.b, D.b_mem_A⟩ := Subtype.ext hu
        have hv' : v = ⟨I.mul D.a D.b, D.ab_mem_A⟩ := Subtype.ext hv
        rw [hu', hv', D.vecProd_basis.2.2]; exact h_bab
    · rcases hv with hv | hv | hv | hv
      · have : v = ⟨I.one, D.hA.2.1⟩ := Subtype.ext hv
        rw [this, D.vecProd_comm, D.vecProd_one_left]
        simp only [NARing.assoc, I.mul_one, D.sub_eq_add]; exact D.hBool _
      · have hu' : u = ⟨I.mul D.a D.b, D.ab_mem_A⟩ := Subtype.ext hu
        have hv' : v = ⟨D.a, D.a_mem_A⟩ := Subtype.ext hv
        rw [hu', hv', hass_symm, D.vecProd_comm, D.vecProd_basis.2.1]; exact h_aab
      · have hu' : u = ⟨I.mul D.a D.b, D.ab_mem_A⟩ := Subtype.ext hu
        have hv' : v = ⟨D.b, D.b_mem_A⟩ := Subtype.ext hv
        rw [hu', hv', hass_symm, D.vecProd_comm, D.vecProd_basis.2.2]; exact h_bab
      · have : u = v := Subtype.ext (hu.trans hv.symm)
        rw [this, D.vecProd_self]
        exact (I.toNARing.assoc_eq_zero_iff D.c v.1 v.1).mpr (D.hOct.2.2.2 D.c v.1).symm
  -- Extend from basis pairs to arbitrary x, y ∈ A by bilinearity
  have hleft : ∀ u : D.A,
      (u.1 = I.one ∨ u.1 = D.a ∨ u.1 = D.b ∨ u.1 = I.mul D.a D.b) →
      ∀ v : D.A, I.toNARing.assoc D.c u.1 v.1 = D.vecProd u v := by
    intro u hu v
    obtain ⟨s₀, hs₀, s₁, hs₁, s₂, hs₂, s₃, hs₃, hv⟩ :
        ∃ s₀ ∈ I.realAxis, ∃ s₁ ∈ I.realAxis, ∃ s₂ ∈ I.realAxis, ∃ s₃ ∈ I.realAxis,
          v.1 = I.add (I.add (I.add s₀ (I.mul D.a s₁)) (I.mul D.b s₂))
            (I.mul (I.mul D.a D.b) s₃) := D.mem_A_decomp v
    have hsmul_r : ∀ (r : X) (hr : r ∈ I.realAxis) (w : D.A),
        (w.1 = I.one ∨ w.1 = D.a ∨ w.1 = D.b ∨ w.1 = I.mul D.a D.b) →
        I.toNARing.assoc D.c u.1 (I.mul w.1 r) =
        D.vecProd u ⟨I.mul w.1 r, D.hA.2.2.2.2 _ w.2 _ (by
          rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero,
            I.realAxis_isSubring.1,
            I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩)⟩ := by
      intro r hr w hw
      have hcomm : I.mul w.1 r = I.mul r w.1 := (centre_mul_comm I.toNARing hr.1 w.1).symm
      have hrA : r ∈ D.A := by
        rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
          I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩
      have hsub : (⟨I.mul w.1 r, D.hA.2.2.2.2 _ w.2 _ hrA⟩ : D.A) =
          ⟨I.mul r w.1, D.hA.2.2.2.2 _ hrA _ w.2⟩ := Subtype.ext hcomm
      rw [hsub, D.vecProd_comm u, hvp_smul_l r hr w u, D.vecProd_comm w u,
        ← hbasis_all u w hu hw, ← hass_smul_right r hr u.1 w.1, ← hcomm]
    have hrA : ∀ r ∈ I.realAxis, r ∈ D.A := fun r hr => by
      rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
        I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩
    let t₀ : D.A := ⟨I.mul I.one s₀, D.hA.2.2.2.2 _ D.hA.2.1 _ (hrA s₀ hs₀)⟩
    let t₁ : D.A := ⟨I.mul D.a s₁, D.hA.2.2.2.2 _ D.a_mem_A _ (hrA s₁ hs₁)⟩
    let t₂ : D.A := ⟨I.mul D.b s₂, D.hA.2.2.2.2 _ D.b_mem_A _ (hrA s₂ hs₂)⟩
    let t₃ : D.A := ⟨I.mul (I.mul D.a D.b) s₃, D.hA.2.2.2.2 _ D.ab_mem_A _ (hrA s₃ hs₃)⟩
    let t₀₁ : D.A := ⟨I.add t₀.1 t₁.1, D.hA.2.2.2.1 _ t₀.2 _ t₁.2⟩
    let t₀₁₂ : D.A := ⟨I.add t₀₁.1 t₂.1, D.hA.2.2.2.1 _ t₀₁.2 _ t₂.2⟩
    let t₀₁₂₃ : D.A := ⟨I.add t₀₁₂.1 t₃.1, D.hA.2.2.2.1 _ t₀₁₂.2 _ t₃.2⟩
    have hv_eq : v = t₀₁₂₃ :=
      Subtype.ext (by dsimp only [t₀₁₂₃, t₀₁₂, t₀₁, t₀, t₁, t₂, t₃]; rw [I.one_mul]; exact hv)
    rw [hv_eq, D.vecProd_comm u, hvp_add_l t₀₁₂ t₃ u, hvp_add_l t₀₁ t₂ u, hvp_add_l t₀ t₁ u,
      D.vecProd_comm t₀ u, D.vecProd_comm t₁ u, D.vecProd_comm t₂ u, D.vecProd_comm t₃ u]
    dsimp only [t₀₁₂₃, t₀₁₂, t₀₁, t₀, t₁, t₂, t₃]
    simp only [I.toNARing.assoc_add_right]
    rw [hsmul_r s₀ hs₀ ⟨I.one, D.hA.2.1⟩ (Or.inl rfl),
      hsmul_r s₁ hs₁ ⟨D.a, D.a_mem_A⟩ (Or.inr (Or.inl rfl)),
      hsmul_r s₂ hs₂ ⟨D.b, D.b_mem_A⟩ (Or.inr (Or.inr (Or.inl rfl))),
      hsmul_r s₃ hs₃ ⟨I.mul D.a D.b, D.ab_mem_A⟩ (Or.inr (Or.inr (Or.inr rfl)))]
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, r₃, hr₃, hx⟩ :
      ∃ r₀ ∈ I.realAxis, ∃ r₁ ∈ I.realAxis, ∃ r₂ ∈ I.realAxis, ∃ r₃ ∈ I.realAxis,
        x.1 = I.add (I.add (I.add r₀ (I.mul D.a r₁)) (I.mul D.b r₂))
          (I.mul (I.mul D.a D.b) r₃) := D.mem_A_decomp x
  have hsmul_l : ∀ (r : X) (hr : r ∈ I.realAxis) (u : D.A),
      (u.1 = I.one ∨ u.1 = D.a ∨ u.1 = D.b ∨ u.1 = I.mul D.a D.b) →
      I.toNARing.assoc D.c (I.mul u.1 r) y.1 =
      D.vecProd ⟨I.mul u.1 r, D.hA.2.2.2.2 _ u.2 _ (by
        rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
          I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩)⟩ y := by
    intro r hr u hu
    have hcomm : I.mul u.1 r = I.mul r u.1 := (centre_mul_comm I.toNARing hr.1 u.1).symm
    have hrA : r ∈ D.A := by
      rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
        I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩
    have hsub : (⟨I.mul u.1 r, D.hA.2.2.2.2 _ u.2 _ hrA⟩ : D.A) =
        ⟨I.mul r u.1, D.hA.2.2.2.2 _ hrA _ u.2⟩ := Subtype.ext hcomm
    rw [hsub, hvp_smul_l r hr u y, ← hleft u hu y, ← hass_smul_mid r hr u.1 y.1, ← hcomm]
  have hrA : ∀ r ∈ I.realAxis, r ∈ D.A := fun r hr => by
    rw [D.hA_eq]; exact ⟨r, hr, I.zero, I.realAxis_isSubring.1, I.zero, I.realAxis_isSubring.1,
      I.zero, I.realAxis_isSubring.1, by simp [I.toNARing.mul_zero, I.add_zero]⟩
  let t₀ : D.A := ⟨I.mul I.one r₀, D.hA.2.2.2.2 _ D.hA.2.1 _ (hrA r₀ hr₀)⟩
  let t₁ : D.A := ⟨I.mul D.a r₁, D.hA.2.2.2.2 _ D.a_mem_A _ (hrA r₁ hr₁)⟩
  let t₂ : D.A := ⟨I.mul D.b r₂, D.hA.2.2.2.2 _ D.b_mem_A _ (hrA r₂ hr₂)⟩
  let t₃ : D.A := ⟨I.mul (I.mul D.a D.b) r₃, D.hA.2.2.2.2 _ D.ab_mem_A _ (hrA r₃ hr₃)⟩
  let t₀₁ : D.A := ⟨I.add t₀.1 t₁.1, D.hA.2.2.2.1 _ t₀.2 _ t₁.2⟩
  let t₀₁₂ : D.A := ⟨I.add t₀₁.1 t₂.1, D.hA.2.2.2.1 _ t₀₁.2 _ t₂.2⟩
  let t₀₁₂₃ : D.A := ⟨I.add t₀₁₂.1 t₃.1, D.hA.2.2.2.1 _ t₀₁₂.2 _ t₃.2⟩
  have hx_eq : x = t₀₁₂₃ :=
    Subtype.ext (by dsimp only [t₀₁₂₃, t₀₁₂, t₀₁, t₀, t₁, t₂, t₃]; rw [I.one_mul]; exact hx)
  rw [hx_eq, hvp_add_l t₀₁₂ t₃ y, hvp_add_l t₀₁ t₂ y, hvp_add_l t₀ t₁ y]
  dsimp only [t₀₁₂₃, t₀₁₂, t₀₁, t₀, t₁, t₂, t₃]
  simp only [I.toNARing.assoc_add_mid]
  rw [hsmul_l r₀ hr₀ ⟨I.one, D.hA.2.1⟩ (Or.inl rfl),
    hsmul_l r₁ hr₁ ⟨D.a, D.a_mem_A⟩ (Or.inr (Or.inl rfl)),
    hsmul_l r₂ hr₂ ⟨D.b, D.b_mem_A⟩ (Or.inr (Or.inr (Or.inl rfl))),
    hsmul_l r₃ hr₃ ⟨I.mul D.a D.b, D.ab_mem_A⟩ (Or.inr (Or.inr (Or.inr rfl)))]

/-- Proposition 31.10.5: Multiplication rules in `X = A + cA`:
1. `(c · x) · y = c · (x · y) + (x × y)`;
2. `x · (c · y) = c · (x · y) + x · y + ℝ(x) · y`;
3. `(c · x) · (c · y) = (x · y · n(c) + x × y) + c · (x × y + ℝ(x) · y)`. -/
theorem mul_c_rules (x y : D.A) :
    I.mul (I.mul D.c x.1) y.1 = I.add (I.mul D.c (I.mul x.1 y.1)) (D.vecProd x y) ∧
    I.mul x.1 (I.mul D.c y.1) =
      I.add (I.add (I.mul D.c (I.mul x.1 y.1)) (I.mul x.1 y.1)) (I.mul (D.realPart x) y.1) ∧
    I.mul (I.mul D.c x.1) (I.mul D.c y.1) =
      I.add (I.add (I.mul (I.mul x.1 y.1) (I.norm D.c)) (D.vecProd x y))
        (I.mul D.c (I.add (D.vecProd x y) (I.mul (D.realPart x) y.1))) := by
  let := I.toNARing.toAddCommGroup
  -- (1) (c x) y = c(xy) + x × y
  have h1 : I.mul (I.mul D.c x.1) y.1 = I.add (I.mul D.c (I.mul x.1 y.1)) (D.vecProd x y) := by
    have hass := D.assoc_c x y
    rw [NARing.assoc, D.sub_eq_add] at hass
    have h := congrArg (fun t => I.add (I.mul D.c (I.mul x.1 y.1)) t) hass
    calc I.mul (I.mul D.c x.1) y.1
        = I.mul D.c (I.mul x.1 y.1) + (I.mul (I.mul D.c x.1) y.1 + I.mul D.c (I.mul x.1 y.1)) := by
          have hb : I.mul D.c (I.mul x.1 y.1) + I.mul D.c (I.mul x.1 y.1) = 0 := D.hBool _
          calc I.mul (I.mul D.c x.1) y.1
              = (I.mul D.c (I.mul x.1 y.1) + I.mul D.c (I.mul x.1 y.1)) +
                  I.mul (I.mul D.c x.1) y.1 := by rw [hb, zero_add]
            _ = I.mul D.c (I.mul x.1 y.1) +
                  (I.mul (I.mul D.c x.1) y.1 + I.mul D.c (I.mul x.1 y.1)) := by abel
      _ = I.add (I.mul D.c (I.mul x.1 y.1)) (D.vecProd x y) := h
  -- (2) x(cy) = c(xy) + xy + ℝ(x)y
  have h2 : I.mul x.1 (I.mul D.c y.1) =
      I.add (I.add (I.mul D.c (I.mul x.1 y.1)) (I.mul x.1 y.1)) (I.mul (D.realPart x) y.1) := by
    have hass : I.toNARing.assoc x.1 D.c y.1 = D.vecProd x y := by
      rw [D.hOct.2.2.assoc_swap_left x.1 D.c y.1, D.neg_eq]; exact D.assoc_c x y
    rw [NARing.assoc, D.sub_eq_add] at hass
    have hxc : I.mul x.1 D.c = I.add (I.add (I.mul D.c x.1) x.1) (D.realPart x) := by
      have hc := D.comm_c x
      rw [NARing.comm, D.sub_eq_add] at hc
      have h := congrArg (fun t => I.add (I.mul D.c x.1) t) hc
      calc I.mul x.1 D.c
          = I.mul D.c x.1 + (I.mul D.c x.1 + I.mul x.1 D.c) := by
            have hb : I.mul D.c x.1 + I.mul D.c x.1 = 0 := D.hBool _
            calc I.mul x.1 D.c = (I.mul D.c x.1 + I.mul D.c x.1) + I.mul x.1 D.c := by
                  rw [hb, zero_add]
              _ = I.mul D.c x.1 + (I.mul D.c x.1 + I.mul x.1 D.c) := by abel
        _ = I.mul D.c x.1 + (x.1 + D.realPart x) := h
        _ = (I.mul D.c x.1 + x.1) + D.realPart x := by abel
    have hxcy : I.mul x.1 (I.mul D.c y.1) = I.add (I.mul (I.mul x.1 D.c) y.1) (D.vecProd x y) := by
      have h := congrArg (fun t => I.add (I.mul (I.mul x.1 D.c) y.1) t) hass
      calc I.mul x.1 (I.mul D.c y.1)
          = I.mul (I.mul x.1 D.c) y.1 +
              (I.mul (I.mul x.1 D.c) y.1 + I.mul x.1 (I.mul D.c y.1)) := by
            have hb : I.mul (I.mul x.1 D.c) y.1 + I.mul (I.mul x.1 D.c) y.1 = 0 := D.hBool _
            calc I.mul x.1 (I.mul D.c y.1)
                = (I.mul (I.mul x.1 D.c) y.1 + I.mul (I.mul x.1 D.c) y.1) +
                    I.mul x.1 (I.mul D.c y.1) := by rw [hb, zero_add]
              _ = I.mul (I.mul x.1 D.c) y.1 +
                    (I.mul (I.mul x.1 D.c) y.1 + I.mul x.1 (I.mul D.c y.1)) := by abel
        _ = I.add (I.mul (I.mul x.1 D.c) y.1) (D.vecProd x y) := h
    rw [hxcy, hxc, I.right_distrib, I.right_distrib, h1]
    have hvp : D.vecProd x y + D.vecProd x y = 0 := D.hBool _
    calc (((I.mul D.c (I.mul x.1 y.1) + D.vecProd x y) + I.mul x.1 y.1) +
            I.mul (D.realPart x) y.1) + D.vecProd x y
        = ((I.mul D.c (I.mul x.1 y.1) + I.mul x.1 y.1) + I.mul (D.realPart x) y.1) +
            (D.vecProd x y + D.vecProd x y) := by abel
      _ = (I.mul D.c (I.mul x.1 y.1) + I.mul x.1 y.1) + I.mul (D.realPart x) y.1 := by
            rw [hvp, add_zero]
  -- (3) (cx)(cy) = (xy · n(c) + x × y) + c(x × y + ℝ(x)y)
  have h3 : I.mul (I.mul D.c x.1) (I.mul D.c y.1) =
      I.add (I.add (I.mul (I.mul x.1 y.1) (I.norm D.c)) (D.vecProd x y))
        (I.mul D.c (I.add (D.vecProd x y) (I.mul (D.realPart x) y.1))) := by
    have hcy : I.mul D.c y.1 = I.add (I.add (I.mul y.1 D.c) y.1) (D.realPart y) := by
      have hc := D.comm_c y
      rw [NARing.comm, D.sub_eq_add] at hc
      have h := congrArg (fun t => I.add (I.mul y.1 D.c) t) hc
      calc I.mul D.c y.1
          = I.mul y.1 D.c + (I.mul D.c y.1 + I.mul y.1 D.c) := by
            have hb : I.mul y.1 D.c + I.mul y.1 D.c = 0 := D.hBool _
            calc I.mul D.c y.1 = (I.mul y.1 D.c + I.mul y.1 D.c) + I.mul D.c y.1 := by
                  rw [hb, zero_add]
              _ = I.mul y.1 D.c + (I.mul D.c y.1 + I.mul y.1 D.c) := by abel
        _ = I.mul y.1 D.c + (y.1 + D.realPart y) := h
        _ = (I.mul y.1 D.c + y.1) + D.realPart y := by abel
    have hxyc : I.add (I.mul (I.mul x.1 y.1) D.c) (I.mul x.1 y.1) =
        I.add (I.mul D.c (I.mul x.1 y.1))
          (D.realPart ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩) := by
      have hc := D.comm_c ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩
      rw [NARing.comm, D.sub_eq_add] at hc
      have h := congrArg (fun t => I.add (I.add (I.mul D.c (I.mul x.1 y.1)) (I.mul x.1 y.1)) t) hc
      have hb1 : I.mul D.c (I.mul x.1 y.1) + I.mul D.c (I.mul x.1 y.1) = 0 := D.hBool _
      have hb2 : I.mul x.1 y.1 + I.mul x.1 y.1 = 0 := D.hBool _
      calc I.mul (I.mul x.1 y.1) D.c + I.mul x.1 y.1
          = (I.mul D.c (I.mul x.1 y.1) + I.mul x.1 y.1) +
              (I.mul D.c (I.mul x.1 y.1) + I.mul (I.mul x.1 y.1) D.c) := by
            calc I.mul (I.mul x.1 y.1) D.c + I.mul x.1 y.1
                = (I.mul D.c (I.mul x.1 y.1) + I.mul D.c (I.mul x.1 y.1)) +
                    (I.mul (I.mul x.1 y.1) D.c + I.mul x.1 y.1) := by rw [hb1, zero_add]
              _ = (I.mul D.c (I.mul x.1 y.1) + I.mul x.1 y.1) +
                    (I.mul D.c (I.mul x.1 y.1) + I.mul (I.mul x.1 y.1) D.c) := by abel
        _ = (I.mul D.c (I.mul x.1 y.1) + I.mul x.1 y.1) +
              (I.mul x.1 y.1 + D.realPart ⟨I.mul x.1 y.1, _⟩) := h
        _ = I.mul D.c (I.mul x.1 y.1) + D.realPart ⟨I.mul x.1 y.1, _⟩ := by
            calc (I.mul D.c (I.mul x.1 y.1) + I.mul x.1 y.1) +
                  (I.mul x.1 y.1 + D.realPart ⟨I.mul x.1 y.1, _⟩)
                = (I.mul x.1 y.1 + I.mul x.1 y.1) +
                    (I.mul D.c (I.mul x.1 y.1) + D.realPart ⟨I.mul x.1 y.1, _⟩) := by abel
              _ = I.mul D.c (I.mul x.1 y.1) + D.realPart ⟨I.mul x.1 y.1, _⟩ := by
                    rw [hb2, zero_add]
    have hc2 : I.mul D.c D.c = I.add (I.norm D.c) D.c := by
      have h : I.mul D.c (I.add (I.inv D.c) I.one) = I.add (I.norm D.c) D.c := by
        rw [I.left_distrib, I.mul_one]; rfl
      have hinv : I.add (I.inv D.c) I.one = D.c := by
        rw [D.inv_c_eq, ← I.add_assoc, D.hBool I.one, I.add_zero]
      rw [hinv] at h; exact h
    have hcxry : I.mul (I.mul D.c x.1) (D.realPart y) = I.mul D.c (I.mul x.1 (D.realPart y)) :=
      centre_mul_assoc_right I.toNARing (D.realPart_mem_realAxis y).1 D.c x.1
    have hflex : ∀ z : X, I.mul (I.mul D.c z) D.c = I.mul D.c (I.mul z D.c) := by
      intro z
      have h1 : I.toNARing.assoc (I.add D.c z) (I.add D.c z) D.c = I.zero := by
        rw [NARing.assoc, D.hOct.2.2.1, D.sub_eq_add, D.hBool]
      have hcc : I.toNARing.assoc D.c D.c D.c = I.zero := by
        rw [NARing.assoc, D.hOct.2.2.1, D.sub_eq_add, D.hBool]
      have hzz : I.toNARing.assoc z z D.c = I.zero := by
        rw [NARing.assoc, D.hOct.2.2.1, D.sub_eq_add, D.hBool]
      have hzc : I.toNARing.assoc z D.c D.c = I.zero := by
        rw [NARing.assoc, D.hOct.2.2.2, D.sub_eq_add, D.hBool]
      rw [I.toNARing.assoc_add_left, I.toNARing.assoc_add_mid, I.toNARing.assoc_add_mid,
        hcc, hzz, hzc, I.zero_add, I.add_zero, I.add_zero, NARing.assoc] at h1
      exact sub_eq_zero.mp h1
    calc I.mul (I.mul D.c x.1) (I.mul D.c y.1)
        = I.add (I.add (I.mul (I.mul D.c x.1) (I.mul y.1 D.c))
            (I.mul (I.mul D.c x.1) y.1))
            (I.mul (I.mul D.c x.1) (D.realPart y)) := by
          rw [hcy, I.left_distrib, I.left_distrib]
      _ = I.add (I.add (I.mul D.c (I.mul (I.mul x.1 y.1) D.c))
            (I.add (I.mul D.c (I.mul x.1 y.1)) (D.vecProd x y)))
            (I.mul D.c (I.mul x.1 (D.realPart y))) := by
          rw [D.hOct.2.2.isMoufang D.c x.1 y.1, hflex (I.mul x.1 y.1), h1, hcxry]
      _ = I.add (I.add (I.mul D.c (I.add (I.mul (I.mul x.1 y.1) D.c) (I.mul x.1 y.1)))
            (D.vecProd x y)) (I.mul D.c (I.mul x.1 (D.realPart y))) := by
          rw [I.left_distrib]
          change (I.mul D.c (I.mul (I.mul x.1 y.1) D.c) +
              (I.mul D.c (I.mul x.1 y.1) + D.vecProd x y)) +
              I.mul D.c (I.mul x.1 (D.realPart y)) =
            ((I.mul D.c (I.mul (I.mul x.1 y.1) D.c) + I.mul D.c (I.mul x.1 y.1)) +
              D.vecProd x y) + I.mul D.c (I.mul x.1 (D.realPart y))
          abel
      _ = I.add (I.add (I.mul D.c (I.add (I.mul D.c (I.mul x.1 y.1))
            (D.realPart ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩)))
            (D.vecProd x y)) (I.mul D.c (I.mul x.1 (D.realPart y))) := by
          rw [hxyc]
      _ = I.add (I.add (I.mul (I.mul D.c D.c) (I.mul x.1 y.1)) (D.vecProd x y))
            (I.mul D.c (I.add (D.realPart ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩)
              (I.mul x.1 (D.realPart y)))) := by
          rw [I.left_distrib, I.left_distrib, ← D.hOct.2.2.1 D.c (I.mul x.1 y.1)]
          change ((I.mul (I.mul D.c D.c) (I.mul x.1 y.1) +
              I.mul D.c (D.realPart ⟨I.mul x.1 y.1, _⟩)) + D.vecProd x y) +
              I.mul D.c (I.mul x.1 (D.realPart y)) =
            (I.mul (I.mul D.c D.c) (I.mul x.1 y.1) + D.vecProd x y) +
              (I.mul D.c (D.realPart ⟨I.mul x.1 y.1, _⟩) + I.mul D.c (I.mul x.1 (D.realPart y)))
          abel
      _ = I.add (I.add (I.mul (I.mul x.1 y.1) (I.norm D.c)) (D.vecProd x y))
            (I.mul D.c (I.add (D.vecProd x y) (I.mul (D.realPart x) y.1))) := by
          rw [hc2, I.right_distrib,
            centre_mul_comm I.toNARing (I.norm_mem_realAxis D.c).1 (I.mul x.1 y.1)]
          have hvp_eq : I.add (D.vecProd x y) (I.mul (D.realPart x) y.1) =
              I.add (I.mul x.1 y.1)
                (I.add (D.realPart ⟨I.mul x.1 y.1, D.hA.2.2.2.2 _ x.2 _ y.2⟩)
                  (I.mul x.1 (D.realPart y))) := by
            simp only [vecProd]
            have hb : I.mul (D.realPart x) y.1 + I.mul (D.realPart x) y.1 = 0 := D.hBool _
            calc (((I.mul x.1 y.1 + D.realPart ⟨I.mul x.1 y.1, _⟩) + I.mul x.1 (D.realPart y)) +
                  I.mul (D.realPart x) y.1) + I.mul (D.realPart x) y.1
                = (I.mul x.1 y.1 + (D.realPart ⟨I.mul x.1 y.1, _⟩ + I.mul x.1 (D.realPart y))) +
                    (I.mul (D.realPart x) y.1 + I.mul (D.realPart x) y.1) := by abel
              _ = I.mul x.1 y.1 + (D.realPart ⟨I.mul x.1 y.1, _⟩ + I.mul x.1 (D.realPart y)) := by
                    rw [hb, add_zero]
          rw [hvp_eq, I.left_distrib]
          rw [I.left_distrib, I.left_distrib]
          change ((I.mul (I.mul x.1 y.1) (I.norm D.c) + I.mul D.c (I.mul x.1 y.1)) +
              D.vecProd x y) +
              (I.mul D.c (D.realPart ⟨I.mul x.1 y.1, _⟩) + I.mul D.c (I.mul x.1 (D.realPart y))) =
            (I.mul (I.mul x.1 y.1) (I.norm D.c) + D.vecProd x y) +
              (I.mul D.c (I.mul x.1 y.1) +
                (I.mul D.c (D.realPart ⟨I.mul x.1 y.1, _⟩) + I.mul D.c (I.mul x.1 (D.realPart y))))
          abel
  exact ⟨h1, h2, h3⟩

end BooleanOctonionDecomp

end InvolutiveRing

end Liner
