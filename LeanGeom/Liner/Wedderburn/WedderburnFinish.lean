import LeanGeom.Liner.Wedderburn.Wedderburn
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer

universe u

namespace Liner

section PartA_HolderBurnside

/-- Burnside's normal `p`-complement theorem for an abelian Sylow `p`-subgroup `P`
lying in the center of its normalizer: there is a normal subgroup `N` of `G`
with `N ⊓ P = ⊥` and `|G| = |N| * |P|`. -/
lemma exists_normal_complement_of_abelian_sylow_le_center_normalizer
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : Nat.Prime p)
    (P : Sylow p G)
    (hP_comm : ∀ x y : P, x * y = y * x)
    (hP_z : ∀ g : G, (∀ x ∈ P.toSubgroup, g * x * g⁻¹ ∈ P.toSubgroup) →
      ∀ x ∈ P.toSubgroup, g * x = x * g) :
    ∃ N : Subgroup G, N.Normal ∧ N ⊓ P.toSubgroup = ⊥ ∧
      Nat.card G = Nat.card N * Nat.card P.toSubgroup := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype G := Fintype.ofFinite G
  -- Abelianize P via CommGroup instance so we can use MonoidHom.transfer
  let : CommGroup P.toSubgroup :=
    { (inferInstance : Group P.toSubgroup) with mul_comm := hP_comm }
  -- The transfer homomorphism V : G →* P.toSubgroup
  let V : G →* P.toSubgroup := MonoidHom.transfer (MonoidHom.id P.toSubgroup)
  -- Key property: for x ∈ P, V(x) = x ^ [G : P]
  -- (since every cycle of x on G/P gives a conjugate of x^r in P, which equals x^r
  -- because P is abelian and P ≤ Z(N_G(P))!)
  have hfusion : ∀ (x y : P.toSubgroup) (g : G), g * x.1 * g⁻¹ = y.1 → x = y := by
    intro x y g hconj
    let C : Subgroup G := Subgroup.centralizer {y.1}
    have hP_le_C : P.toSubgroup ≤ C := by
      intro z hz
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact congrArg Subtype.val (hP_comm y ⟨z, hz⟩)
    let gP : Subgroup G := P.toSubgroup.map (MulAut.conj g).toMonoidHom
    have hgP_le_C : gP ≤ C := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff.mp hw, ← hconj]
      change g * x.1 * g⁻¹ * (g * z * g⁻¹) = g * z * g⁻¹ * (g * x.1 * g⁻¹)
      have hxz : x.1 * z = z * x.1 := congrArg Subtype.val (hP_comm x ⟨z, hz⟩)
      calc g * x.1 * g⁻¹ * (g * z * g⁻¹) = g * (x.1 * z) * g⁻¹ := by group
        _ = g * (z * x.1) * g⁻¹ := by rw [hxz]
        _ = g * z * g⁻¹ * (g * x.1 * g⁻¹) := by group
    -- Lift P and gP to Sylow p-subgroups of C
    have hP_sub_p : IsPGroup p (P.toSubgroup.subgroupOf C) := by
      intro z
      obtain ⟨k, hk⟩ := P.2.1 ⟨z.1.1, z.2⟩
      exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
    obtain ⟨S₁, hS₁⟩ := hP_sub_p.exists_le_sylow
    have hS₁_eq : S₁.toSubgroup.map C.subtype = P.toSubgroup := by
      have hle : P.toSubgroup ≤ S₁.toSubgroup.map C.subtype := by
        intro z hz
        exact ⟨⟨z, hP_le_C hz⟩, hS₁ hz, rfl⟩
      exact le_antisymm (P.2.2 (S₁.2.1.map C.subtype) hle) hle
    have hgP_p : IsPGroup p gP := P.2.1.map (MulAut.conj g).toMonoidHom
    have hgP_sub_p : IsPGroup p (gP.subgroupOf C) := by
      intro z
      obtain ⟨k, hk⟩ := hgP_p ⟨z.1.1, z.2⟩
      exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
    obtain ⟨S₂, hS₂⟩ := hgP_sub_p.exists_le_sylow
    have hS₂_eq : S₂.toSubgroup.map C.subtype = gP := by
      have hle : gP ≤ S₂.toSubgroup.map C.subtype := by
        intro z hz
        exact ⟨⟨z, hgP_le_C hz⟩, hS₂ hz, rfl⟩
      have hcard_gP : Nat.card gP = Nat.card P.toSubgroup := by
        exact Nat.card_congr ((MulAut.conj g).toEquiv.subtypeEquiv (fun _ => by simp [gP])).symm
      have hcard_S₂ : Nat.card (S₂.toSubgroup.map C.subtype) = Nat.card S₂.toSubgroup :=
        Nat.card_congr
        (S₂.toSubgroup.equivMapOfInjective C.subtype C.subtype_injective).toEquiv.symm
      -- S₂ is conjugate to S₁ in C, so |S₂| = |S₁| = |P| = |gP|
      obtain ⟨c₀, hc₀⟩ := MulAction.exists_smul_eq C S₂ S₁
      have hcard_eq : Nat.card S₂.toSubgroup = Nat.card S₁.toSubgroup := by
        rw [S₂.card_eq_multiplicity, S₁.card_eq_multiplicity]
      have hcard_S₁ : Nat.card (S₁.toSubgroup.map C.subtype) = Nat.card S₁.toSubgroup :=
        Nat.card_congr
        (S₁.toSubgroup.equivMapOfInjective C.subtype C.subtype_injective).toEquiv.symm
      symm
      apply Subgroup.eq_of_le_of_card_ge hle
      rw [hcard_S₂, hcard_eq, ← hcard_S₁, hS₁_eq, hcard_gP]
    -- Conjugate S₂ to S₁ by some c ∈ C
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C S₂ S₁
    have hcg_norm : ∀ z ∈ P.toSubgroup, (c.1 * g) * z * (c.1 * g)⁻¹ ∈ P.toSubgroup := by
      intro z hz
      have hgz : g * z * g⁻¹ ∈ gP := ⟨z, hz, rfl⟩
      have hgz' : (⟨g * z * g⁻¹, hgP_le_C hgz⟩ : C) ∈ S₂.toSubgroup := hS₂ hgz
      have hcg_in : c * ⟨g * z * g⁻¹, hgP_le_C hgz⟩ * c⁻¹ ∈ S₁.toSubgroup := by
        rw [← hc]
        exact ⟨⟨g * z * g⁻¹, hgP_le_C hgz⟩, hgz', rfl⟩
      have hmem : (c * ⟨g * z * g⁻¹, hgP_le_C hgz⟩ * c⁻¹ : C).1 ∈ S₁.toSubgroup.map C.subtype :=
        ⟨_, hcg_in, rfl⟩
      rw [hS₁_eq] at hmem
      convert hmem using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have hcomm_cg : (c.1 * g) * x.1 = x.1 * (c.1 * g) := hP_z (c.1 * g) hcg_norm x.1 x.2
    have hc_y : c.1 * y.1 = y.1 * c.1 := (Subgroup.mem_centralizer_iff.mp c.2 y.1 rfl).symm
    apply Subtype.ext
    calc x.1 = (c.1 * g) * x.1 * (c.1 * g)⁻¹ := by rw [hcomm_cg, mul_inv_cancel_right]
      _ = c.1 * (g * x.1 * g⁻¹) * c.1⁻¹ := by group
      _ = c.1 * y.1 * c.1⁻¹ := by rw [hconj]
      _ = y.1 := by rw [hc_y, mul_inv_cancel_right]
  have hV_on_P : ∀ x : P.toSubgroup, V x.1 = x ^ P.toSubgroup.index := by
    intro x
    dsimp only [V]
    rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
    trans ∏ q : Quotient (MulAction.orbitRel (Subgroup.zpowers x.1) (G ⧸ P.toSubgroup)),
        x ^ Function.minimalPeriod (x.1 • ·) q.out
    · refine Finset.prod_congr rfl fun q _ => ?_
      dsimp only [MonoidHom.id_apply]
      symm
      exact hfusion (x ^ Function.minimalPeriod (x.1 • ·) q.out) _ q.out.out⁻¹
        (by simp [mul_assoc])
    · rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      let r := MulAction.orbitRel (Subgroup.zpowers x.1) (G ⧸ P.toSubgroup)
      have hidx : P.toSubgroup.index = Fintype.card (G ⧸ P.toSubgroup) := by
        rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [hidx, ← Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)), Fintype.card_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      let m := Function.minimalPeriod (x.1 • ·) q.out
      have hiter : ∀ n : ℕ, (x.1 • ·)^[n] q.out = (x.1 ^ n) • q.out := by
        intro n
        induction n with
        | zero => simp
        | succ n ihn => rw [Function.iterate_succ_apply', ihn, pow_succ', mul_smul]
      have hper_ord : Function.IsPeriodicPt (x.1 • ·) (orderOf x.1) q.out := by
        change (x.1 • ·)^[orderOf x.1] q.out = q.out
        rw [hiter, pow_orderOf_eq_one, one_smul]
      have hm_pos : 0 < m := hper_ord.minimalPeriod_pos (orderOf_pos x.1)
      have hm_per : (x.1 ^ m) • q.out = q.out := by
        rw [← hiter]; exact Function.iterate_minimalPeriod
      let f : Fin m → {y : G ⧸ P.toSubgroup // Quotient.mk r y = q} :=
        fun i => ⟨(x.1 ^ i.1) • q.out,
          (Quotient.sound (s := r)
            ⟨⟨x.1 ^ i.1, Subgroup.pow_mem _ (Subgroup.mem_zpowers x.1) _⟩, rfl⟩).trans
            (Quotient.out_eq q)⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hval : (x.1 ^ i.1) • q.out = (x.1 ^ j.1) • q.out := congrArg Subtype.val hij
        by_contra hne
        have hlt : ∀ a b : Fin m, a.1 < b.1 → (x.1 ^ a.1) • q.out =
          (x.1 ^ b.1) • q.out → False := by
          intro a b hab heq
          have hsub : (x.1 ^ (b.1 - a.1)) • q.out = q.out := by
            have h1 : (x.1 ^ a.1) • ((x.1 ^ (b.1 - a.1)) • q.out) = (x.1 ^ a.1) • q.out := by
              rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hab.le, heq]
            exact MulAction.injective (x.1 ^ a.1) h1
          have hdvd : m ∣ b.1 - a.1 :=
            Function.IsPeriodicPt.minimalPeriod_dvd
            (by change (x.1 • ·)^[_] _ = _; rw [hiter, hsub])
          have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hdvd
          omega
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact hlt i j h hval
        · exact hlt j i h hval.symm
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        rw [← Quotient.out_eq q] at hy
        obtain ⟨⟨g, hg⟩, hgy⟩ := Quotient.exact hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        -- g • q.out = y (or g • y = q.out depending on orbitRel orientation)
        have hsmul_zpow : ∀ n : ℤ, (x.1 ^ (n * (m : ℤ))) • q.out = q.out := by
          intro n
          have h1 : ∀ t : ℕ, (x.1 ^ (t * m)) • q.out = q.out := by
            intro t
            induction t with
            | zero => simp
            | succ t iht => rw [Nat.succ_mul, pow_add, mul_smul, hm_per, iht]
          rcases Int.natAbs_eq n with hn | hn
          · rw [hn, ← Nat.cast_mul, zpow_natCast, h1]
          · have : n * (m : ℤ) = -((n.natAbs * m : ℕ) : ℤ) := by
              rw [Nat.cast_mul, ← neg_mul, ← hn]
            rw [this, zpow_neg, zpow_natCast]
            exact inv_smul_eq_iff.mpr (h1 n.natAbs).symm
        let k' : ℤ := -k
        have hy_eq : y = (x.1 ^ k) • q.out := hgy.symm
        let idx : ℕ := (k % (m : ℤ)).toNat
        have hidx_lt : idx < m := by
          have h1 : k % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos k (by exact_mod_cast hm_pos)
          have h2 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg k (by exact_mod_cast hm_pos.ne')
          omega
        refine ⟨⟨idx, hidx_lt⟩, Subtype.ext ?_⟩
        dsimp only [f]
        rw [hy_eq, ← zpow_natCast]
        have hmod : (idx : ℤ) = k % (m : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hm_pos.ne'))
        rw [hmod]
        conv_rhs => rw [← Int.mul_ediv_add_emod k (m : ℤ)]
        rw [add_comm, zpow_add, mul_comm (m : ℤ), mul_smul, hsmul_zpow]
      exact (Fintype.card_fin m).symm.trans
        (Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩))
  -- Since gcd([G : P], |P|) = 1, the map x ↦ x ^ [G : P] is bijective on P
  have hcop : Nat.Coprime P.toSubgroup.index (Nat.card P.toSubgroup) := by
    have hndvd : ¬ p ∣ P.toSubgroup.index := P.not_dvd_index
    obtain ⟨k, hk⟩ := P.2.1.exists_card_eq
    rw [hk]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hV_inj_P : Function.Injective (V.comp P.toSubgroup.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    change V x.1 = 1 at hx
    rw [hV_on_P] at hx
    have h1 : orderOf x ∣ P.toSubgroup.index := orderOf_dvd_of_pow_eq_one hx
    have h2 : orderOf x ∣ Nat.card P.toSubgroup := orderOf_dvd_natCard x
    have h3 : orderOf x = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    exact orderOf_eq_one_iff.mp h3
  have hV_surj : Function.Surjective V := by
    have hsurj_P : Function.Surjective (V.comp P.toSubgroup.subtype) :=
      Finite.surjective_of_injective hV_inj_P
    intro y
    obtain ⟨x, hx⟩ := hsurj_P y
    exact ⟨x.1, hx⟩
  refine ⟨V.ker, V.normal_ker, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x ⟨hxK, hxP⟩
    have h1 : (V.comp P.toSubgroup.subtype) ⟨x, hxP⟩ = 1 := hxK
    have h2 : (⟨x, hxP⟩ : P.toSubgroup) = 1 := hV_inj_P (h1.trans (map_one _).symm)
    exact congrArg Subtype.val h2
  · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup V.ker
    have e := QuotientGroup.quotientKerEquivOfSurjective V hV_surj
    rw [Nat.card_congr e.toEquiv, mul_comm] at h1
    exact h1

/-- If `K` is a central subgroup of `H` and `H ⧸ K` is cyclic, then `H` is abelian. -/
private lemma comm_of_central_quotient_isCyclic
    {H : Type*} [Group H] (K : Subgroup H) [K.Normal]
    (hK : K ≤ Subgroup.center H) (hQ : IsCyclic (H ⧸ K)) :
    ∀ x y : H, x * y = y * x := by
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  intro x y
  obtain ⟨m, hm⟩ := hq (QuotientGroup.mk x)
  obtain ⟨n, hn⟩ := hq (QuotientGroup.mk y)
  dsimp only at hm hn
  have hxm : (g ^ m)⁻¹ * x ∈ K := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_zpow, hm, inv_mul_cancel]
  have hyn : (g ^ n)⁻¹ * y ∈ K := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_zpow, hn, inv_mul_cancel]
  set a := (g ^ m)⁻¹ * x
  set b := (g ^ n)⁻¹ * y
  have hx : x = g ^ m * a := by simp [a]
  have hy : y = g ^ n * b := by simp [b]
  have ha_comm : ∀ z : H, z * a = a * z := fun z => Subgroup.mem_center_iff.mp (hK hxm) z
  have hb_comm : ∀ z : H, z * b = b * z := fun z => Subgroup.mem_center_iff.mp (hK hyn) z
  rw [hx, hy]
  calc g ^ m * a * (g ^ n * b)
      = g ^ m * (a * g ^ n) * b := by simp [mul_assoc]
    _ = g ^ m * (g ^ n * a) * b := by rw [← ha_comm]
    _ = (g ^ m * g ^ n) * (a * b) := by simp [mul_assoc]
    _ = (g ^ n * g ^ m) * (b * a) := by rw [← zpow_add, add_comm m n, zpow_add, ha_comm b]
    _ = g ^ n * (g ^ m * b) * a := by simp [mul_assoc]
    _ = g ^ n * (b * g ^ m) * a := by rw [hb_comm]
    _ = g ^ n * b * (g ^ m * a) := by simp [mul_assoc]

/-- A finite abelian group whose Sylow subgroups are all cyclic is cyclic. -/
private lemma isCyclic_of_comm_of_all_sylow_cyclic
    {G : Type*} [Group G] [Finite G]
    (hcomm : ∀ x y : G, x * y = y * x)
    (hsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    IsCyclic G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  -- For each prime p, pick a generator g_p of a Sylow p-subgroup
  have hex : ∀ p : ℕ, ∃ g : G,
      (p.Prime → orderOf g = p ^ (Fintype.card G).factorization p) := by
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
      obtain ⟨g, hg⟩ := hsylow p P
      refine ⟨g.1, fun _ => ?_⟩
      have hcard : Nat.card P.toSubgroup = p ^ (Fintype.card G).factorization p := by
        rw [P.card_eq_multiplicity, Nat.card_eq_fintype_card]
      have hgen : Subgroup.zpowers g.1 = P.toSubgroup := by
        ext x
        constructor
        · rintro ⟨m, rfl⟩; exact P.toSubgroup.zpow_mem g.2 m
        · intro hx
          obtain ⟨m, hm⟩ := hg ⟨x, hx⟩
          exact ⟨m, congrArg Subtype.val hm⟩
      rw [← hcard, ← Nat.card_zpowers, hgen]
    · exact ⟨1, fun h => absurd h hp⟩
  choose g hg using hex
  -- Product over primeFactors of |G| has order |G|
  let : CommMonoid G := { (inferInstance : Monoid G) with mul_comm := hcomm }
  have hprod_ord : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      orderOf (∏ p ∈ s, g p) = ∏ p ∈ s, p ^ (Fintype.card G).factorization p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hp_not ih =>
      intro hs
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not]
      have hcop : Nat.Coprime (orderOf (g p)) (orderOf (∏ q ∈ s, g q)) := by
        rw [hg p hp, ih hs']
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_prime : q.Prime := hs' q hq
        have hpq : p ≠ q := fun h => hp_not (h ▸ hq)
        exact ((hp.coprime_iff_not_dvd.mpr
          (fun hd => hpq ((hq_prime.dvd_iff_eq hp.ne_one).mp hd).symm)).pow_left _).pow_right _
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (hcomm (g p) _) hcop, hg p hp, ih hs']
  let a : G := ∏ p ∈ (Fintype.card G).primeFactors, g p
  have ha_ord : orderOf a = Fintype.card G := by
    rw [hprod_ord _ (fun p hp => Nat.prime_of_mem_primeFactors hp)]
    simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (Fintype.card_ne_zero (α := G))
  have htop : Subgroup.zpowers a = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, ha_ord, Nat.card_eq_fintype_card]
  refine ⟨a, fun x => ?_⟩
  have hx : x ∈ Subgroup.zpowers a := by rw [htop]; trivial
  exact Subgroup.mem_zpowers_iff.mp hx

/-- The automorphism group of a cyclic group is abelian. -/
private lemma mulAut_comm_of_isCyclic {K : Type*} [Group K] [IsCyclic K]
    (f g : MulAut K) : f * g = g * f := by
  obtain ⟨a, ha⟩ := ‹IsCyclic K›
  obtain ⟨m, hm⟩ := ha (f a)
  obtain ⟨n, hn⟩ := ha (g a)
  ext x
  obtain ⟨k, rfl⟩ := ha x
  simp only [MulAut.mul_apply, map_zpow]
  dsimp only at hm hn
  simp only [map_zpow, ← hm, ← hn, ← zpow_mul]
  congr 1
  ring

/-- Hölder–Burnside: if all Sylow subgroups of a finite group `G` are cyclic,
then its commutator subgroup `commutator G` is cyclic. -/
theorem isCyclic_commutator_of_all_sylow_cyclic
    {G : Type*} [Group G] [Finite G]
    (hsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    IsCyclic (commutator G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  induction hn : Fintype.card G using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    by_cases hle1 : Fintype.card G ≤ 1
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hle1
      exact ⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩
    have hgt1 : 1 < Fintype.card G := by omega
    -- Let p be the smallest prime dividing |G|
    let p := (Fintype.card G).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd : p ∣ Fintype.card G := Nat.minFac_dvd _
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hP_cyc : IsCyclic P.toSubgroup := hsylow p P
    have hP_comm : ∀ x y : P.toSubgroup, x * y = y * x := by
      obtain ⟨a, ha⟩ := hP_cyc
      intro x y
      obtain ⟨m, rfl⟩ := ha x
      obtain ⟨k, rfl⟩ := ha y
      rw [← zpow_add, add_comm, zpow_add]
    -- Show P ≤ Z(N_G(P)) using minimality of p
    have hP_z : ∀ g : G, (∀ x ∈ P.toSubgroup, g * x * g⁻¹ ∈ P.toSubgroup) →
        ∀ x ∈ P.toSubgroup, g * x = x * g := by
      -- Conjugation by N_G(P) gives a homomorphism N_G(P) →* MulAut P
      -- whose image has order dividing both |G : P| and |MulAut P| = p^(k-1)*(p-1).
      obtain ⟨a, ha⟩ := hP_cyc
      have hPa_gen : ∀ x ∈ P.toSubgroup, ∃ m : ℤ, a.1 ^ m = x := by
        intro x hx
        obtain ⟨m, hm⟩ := ha ⟨x, hx⟩
        exact ⟨m, congrArg Subtype.val hm⟩
      obtain ⟨k, hk⟩ := P.2.1.exists_card_eq
      have hord_a : orderOf a.1 = p ^ k := by
        have hgen : Subgroup.zpowers a.1 = P.toSubgroup := by
          ext x
          exact ⟨fun ⟨m, hm⟩ => hm ▸ P.toSubgroup.zpow_mem a.2 m, fun hx => hPa_gen x hx⟩
        rw [← hk, ← Nat.card_zpowers, hgen]
      intro g hg
      -- Build the conjugation automorphism φ : MulAut P induced by g
      let φ : MulAut P.toSubgroup :=
        { toFun := fun x => ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩
          invFun := fun x => ⟨g⁻¹ * x.1 * g, by
            -- Since g normalizes finite P, g⁻¹ also normalizes P
            have hinj : Function.Injective (fun y : P.toSubgroup =>
                (⟨g * y.1 * g⁻¹, hg y.1 y.2⟩ : P.toSubgroup)) := by
              intro y₁ y₂ h
              have h1 : g * y₁.1 * g⁻¹ = g * y₂.1 * g⁻¹ := congrArg Subtype.val h
              exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
            obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj x
            have h1 : g * y.1 * g⁻¹ = x.1 := congrArg Subtype.val hy
            have h2 : g⁻¹ * x.1 * g = y.1 := by rw [← h1]; group
            rw [h2]; exact y.2⟩
          left_inv := fun x => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (by group)
          map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      -- Show φ = 1 by showing orderOf φ = 1
      have hφ_ord_dvd_G : orderOf φ ∣ Fintype.card G := by
        have h1 : φ ^ orderOf g = 1 := by
          ext x
          have hiter : ∀ m : ℕ, ((φ ^ m) x).1 = g ^ m * x.1 * (g ^ m)⁻¹ := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [pow_succ', MulAut.mul_apply]
              change g * ((φ ^ m) x).1 * g⁻¹ = _
              rw [ihm, pow_succ', mul_inv_rev]
              group
          rw [hiter, pow_orderOf_eq_one]
          simp
        exact dvd_trans (orderOf_dvd_of_pow_eq_one h1) orderOf_dvd_card
      have hφ_ord_dvd_aut : orderOf φ ∣ Nat.card (MulAut P.toSubgroup) := orderOf_dvd_natCard φ
      -- |MulAut P| divides φ(p^k) = p^(k-1) * (p - 1) via injection into (ZMod (p^k))ˣ
      have hcard_aut : Nat.card (MulAut P.toSubgroup) ∣ Nat.card (ZMod (p ^ k))ˣ := by
        -- Actually φ(a) = a^r with r ∈ (ZMod (p^k))ˣ
        -- gives an injective MonoidHom MulAut P →* (ZMod (p^k))ˣ
        have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
        have : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
        have hap : a ^ (p ^ k) = 1 := by
          apply Subtype.ext
          rw [Subgroup.coe_pow, Subgroup.coe_one, ← hord_a, pow_orderOf_eq_one]
        have hpow_mod : ∀ m : ℤ, a ^ m = a ^ (m % (p ^ k : ℤ)).toNat := by
          intro m
          have h1 : ((m % (p ^ k : ℤ)).toNat : ℤ) = m % (p ^ k : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hpk_pos.ne'))
          rw [← zpow_natCast, h1]
          conv_lhs => rw [← Int.mul_ediv_add_emod m (p ^ k : ℤ)]
          rw [zpow_add, zpow_mul, ← Nat.cast_pow, zpow_natCast, hap, one_zpow, one_mul]
        let toZMod : MulAut P.toSubgroup →* (ZMod (p ^ k))ˣ :=
          { toFun := fun ψ =>
              let r := (Classical.choose (ha (ψ a)) % (p ^ k : ℤ)).toNat
              let r' := (Classical.choose (ha (ψ⁻¹ a)) % (p ^ k : ℤ)).toNat
              have hr : ψ a = a ^ r := (Classical.choose_spec (ha (ψ a))).symm.trans (hpow_mod _)
              have hr' : ψ⁻¹ a = a ^ r' := (Classical.choose_spec (ha (ψ⁻¹ a))).symm.trans (hpow_mod _)
              have hrr' : (r : ZMod (p ^ k)) * (r' : ZMod (p ^ k)) = 1 := by
                have h1 : a ^ (r * r') = a := by
                  rw [pow_mul, ← hr, ← map_pow, ← hr', MulAut.apply_inv_self]
                have h2 : a.1 ^ (r * r') = a.1 ^ 1 := by
                  simpa using congrArg Subtype.val h1
                have h3 : r * r' ≡ 1 [MOD p ^ k] := by
                  rw [← hord_a]; exact pow_eq_pow_iff_modEq.mp h2
                exact_mod_cast (ZMod.natCast_eq_natCast_iff (r * r') 1 (p ^ k)).mpr h3
              ⟨r, r', hrr', by rw [mul_comm]; exact hrr'⟩
            map_one' := by
              apply Units.ext
              dsimp only [Units.val_one]
              set r := (Classical.choose (ha ((1 : MulAut P.toSubgroup) a)) % (p ^ k : ℤ)).toNat
              have hr : a ^ r = a :=
                (hpow_mod _).symm.trans (Classical.choose_spec (ha ((1 : MulAut P.toSubgroup) a)))
              have h3 : r ≡ 1 [MOD p ^ k] := by
                rw [← hord_a]
                exact pow_eq_pow_iff_modEq.mp (by simpa using congrArg Subtype.val hr)
              exact_mod_cast (ZMod.natCast_eq_natCast_iff r 1 (p ^ k)).mpr h3
            map_mul' := fun ψ₁ ψ₂ => by
              apply Units.ext
              dsimp only [Units.val_mul]
              have hval : ∀ ψ : MulAut P.toSubgroup,
                  ψ a = a ^ (Classical.choose (ha (ψ a)) % (p ^ k : ℤ)).toNat :=
                fun ψ => (Classical.choose_spec (ha (ψ a))).symm.trans (hpow_mod _)
              set r₁₂ := (Classical.choose (ha ((ψ₁ * ψ₂) a)) % (p ^ k : ℤ)).toNat
              set r₁ := (Classical.choose (ha (ψ₁ a)) % (p ^ k : ℤ)).toNat
              set r₂ := (Classical.choose (ha (ψ₂ a)) % (p ^ k : ℤ)).toNat
              have h1 : a ^ r₁₂ = a ^ (r₁ * r₂) := by
                rw [← hval (ψ₁ * ψ₂), MulAut.mul_apply, hval ψ₂, map_pow, hval ψ₁, ← pow_mul]
              have h3 : r₁₂ ≡ r₁ * r₂ [MOD p ^ k] := by
                rw [← hord_a]
                exact pow_eq_pow_iff_modEq.mp (by simpa using congrArg Subtype.val h1)
              exact_mod_cast (ZMod.natCast_eq_natCast_iff r₁₂ (r₁ * r₂) (p ^ k)).mpr h3 }
        have hinj : Function.Injective toZMod := by
          rw [injective_iff_map_eq_one]
          intro ψ hψ
          have h1 : ((Classical.choose (ha (ψ a)) % (p ^ k : ℤ)).toNat : ZMod (p ^ k)) = 1 :=
            congrArg Units.val hψ
          have h2 : (Classical.choose (ha (ψ a)) % (p ^ k : ℤ)).toNat ≡ 1 [MOD p ^ k] :=
            (ZMod.natCast_eq_natCast_iff _ 1 (p ^ k)).mp (by simpa using h1)
          have hψa : ψ a = a := by
            have hspec : ψ a = a ^ (Classical.choose (ha (ψ a)) % (p ^ k : ℤ)).toNat :=
              (Classical.choose_spec (ha (ψ a))).symm.trans (hpow_mod _)
            rw [hspec]
            apply Subtype.ext
            rw [Subgroup.coe_pow]
            exact (pow_eq_pow_iff_modEq.mpr (hord_a ▸ h2)).trans (pow_one a.1)
          ext x
          obtain ⟨m, rfl⟩ := ha x
          rw [map_zpow, hψa, MulAut.one_apply]
        have h := Subgroup.card_subgroup_dvd_card toZMod.range
        have e : MulAut P.toSubgroup ≃ toZMod.range :=
          Equiv.ofBijective toZMod.rangeRestrict
            ⟨fun _ _ h => hinj (congrArg Subtype.val h), toZMod.rangeRestrict_surjective⟩
        rwa [← Nat.card_congr e] at h
      -- Now orderOf φ divides both |G| and |(ZMod (p^k))ˣ| = p^(k-1) * (p - 1)
      have hcard_units : Nat.card (ZMod (p ^ k))ˣ = Nat.totient (p ^ k) := by
        have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      rw [hcard_units] at hcard_aut
      have hord_dvd_tot : orderOf φ ∣ Nat.totient (p ^ k) := dvd_trans hφ_ord_dvd_aut hcard_aut
      -- Every prime q dividing orderOf φ satisfies q ≥ p (since q ∣ |G|),
      -- while q ∣ p^(k-1)*(p-1) forces q = p or q ≤ p - 1.
      -- Wait: could p ∣ orderOf φ?
      -- If p ∣ orderOf φ, then g has a power of order p normalizing P, so ⟨P, g'⟩ is a p-group strictly larger than P!
      -- Easier: g acts on P, and we only need orderOf φ = 1; let's check p ∤ orderOf φ!
      have hp_ndvd_ord : ¬ p ∣ orderOf φ := by
        intro hpdvd
        -- Let H = N_G(P) / C_G(P), actually just consider the subgroup K = ⟨P, g⟩ ≤ N_G(P)
        -- Its Sylow p-subgroup contains P, hence equals P!
        -- Wait: g' = g^(orderOf g / p^(v_p(orderOf g))) has p-power order, so ⟨P, g'⟩ is a p-group, hence g' ∈ P,
        -- so g' acts trivially on P (since P is abelian)!
        -- Hence orderOf φ divides orderOf g / p^(v_p(orderOf g)), which is coprime to p!
        let m := (orderOf g).factorization p
        let r := orderOf g / p ^ m
        have hpm_dvd : p ^ m ∣ orderOf g := Nat.ordProj_dvd (orderOf g) p
        have hr_cop : Nat.Coprime p r := by
          have h1 : p ^ m * r = orderOf g := Nat.mul_div_cancel' hpm_dvd
          have h2 : ¬ p ∣ r := by
            intro hpr
            have h3 : p ^ (m + 1) ∣ orderOf g := by
              rw [← h1, pow_succ]
              exact mul_dvd_mul_left (p ^ m) hpr
            have h4 := (hp.pow_dvd_iff_le_factorization (orderOf_pos g).ne').mp h3
            omega
          exact hp.coprime_iff_not_dvd.mpr h2
        -- g^r has order p^m, so ⟨g^r⟩ is a p-group normalizing P; hence P ⊔ ⟨g^r⟩ is a p-group, so g^r ∈ P!
        have hgr_in_P : g ^ r ∈ P.toSubgroup := by
          let Q : Subgroup G := Subgroup.zpowers (g ^ r)
          have hQ_p : IsPGroup p Q := by
            intro y
            obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp y.2
            refine ⟨m, Subtype.ext ?_⟩
            rw [Subgroup.coe_pow, Subgroup.coe_one, ← ht, ← zpow_natCast, ← zpow_mul,
              mul_comm t, zpow_mul, zpow_natCast, ← pow_mul, mul_comm r,
              Nat.mul_div_cancel' hpm_dvd, pow_orderOf_eq_one, one_zpow]
          let K : Subgroup G := P.toSubgroup ⊔ Q
          have hPQ_p : IsPGroup p K := by
            -- Both P and Q normalize P, so K ≤ normalizer P
            have hg_norm : g ∈ Subgroup.normalizer (P.toSubgroup : Set G) := by
              intro x
              constructor
              · intro hx; exact hg x hx
              · intro hx
                have hinv := (φ.symm ⟨g * x * g⁻¹, hx⟩).2
                change g⁻¹ * (g * x * g⁻¹) * g ∈ P.toSubgroup at hinv
                have hxP : x ∈ P.toSubgroup := by simpa [mul_assoc] using hinv
                exact hxP
            have hK_norm : K ≤ Subgroup.normalizer (P.toSubgroup : Set G) :=
              sup_le Subgroup.le_normalizer
                (Subgroup.zpowers_le.mpr ((Subgroup.normalizer (P.toSubgroup : Set G)).pow_mem hg_norm r))
            let P' : Subgroup K := P.toSubgroup.subgroupOf K
            have : P'.Normal := ⟨fun x hx z => (hK_norm z.2 x.1).mp hx⟩
            let π : K →* K ⧸ P' := QuotientGroup.mk' P'
            let f : Q →* K ⧸ P' := π.comp (Subgroup.inclusion (le_sup_right : Q ≤ K))
            -- Show π(K) ≤ f.range by showing K ≤ (f.range.comap π).map K.subtype
            have hK_le : K ≤ (f.range.comap π).map K.subtype := by
              refine sup_le ?_ ?_
              · intro x hx
                refine ⟨⟨x, (le_sup_left : P.toSubgroup ≤ K) hx⟩, ?_, rfl⟩
                change π ⟨x, _⟩ ∈ f.range
                have : π ⟨x, (le_sup_left : P.toSubgroup ≤ K) hx⟩ = 1 :=
                  (QuotientGroup.eq_one_iff _).mpr hx
                rw [this]; exact f.range.one_mem
              · intro y hy
                refine ⟨⟨y, (le_sup_right : Q ≤ K) hy⟩, ?_, rfl⟩
                exact ⟨⟨y, hy⟩, rfl⟩
            intro z
            obtain ⟨z', hz', hzz'⟩ := hK_le z.2
            have hzeq : z' = z := Subtype.ext hzz'
            subst hzeq
            obtain ⟨y, hy⟩ := hz'
            obtain ⟨n, hn⟩ := hQ_p y
            have hzpn : z' ^ p ^ n ∈ P' := by
              rw [← QuotientGroup.eq_one_iff]
              change π (z' ^ p ^ n) = 1
              rw [map_pow, ← hy, ← map_pow, hn, map_one]
            obtain ⟨j, hj⟩ := P.2.1 ⟨(z' ^ p ^ n).1, hzpn⟩
            refine ⟨n + j, Subtype.ext ?_⟩
            rw [pow_add, pow_mul, Subgroup.coe_pow]
            exact congrArg Subtype.val hj
          have hle : K ≤ P.toSubgroup := P.2.2 hPQ_p le_sup_left
          exact hle ((le_sup_right : Q ≤ K) (Subgroup.mem_zpowers (g ^ r)))
        -- Since g^r ∈ P and P is abelian, φ^r = 1!
        have hφr : φ ^ r = 1 := by
          ext x
          have hiter : ∀ t : ℕ, ((φ ^ t) x).1 = g ^ t * x.1 * (g ^ t)⁻¹ := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              rw [pow_succ', MulAut.mul_apply]
              change g * ((φ ^ t) x).1 * g⁻¹ = _
              rw [iht, pow_succ', mul_inv_rev]
              group
          rw [hiter]
          have hcomm_gr : g ^ r * x.1 = x.1 * g ^ r :=
            congrArg Subtype.val (hP_comm ⟨g ^ r, hgr_in_P⟩ x)
          rw [hcomm_gr, mul_inv_cancel_right]
          rfl
        have hdvd_r : orderOf φ ∣ r := orderOf_dvd_of_pow_eq_one hφr
        exact hp.not_dvd_one (hr_cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_trans hpdvd hdvd_r))
      have hφ_eq1 : φ = 1 := by
        by_contra hne
        have hord_gt1 : 1 < orderOf φ := by
          have hpos := orderOf_pos φ
          have hne1 : orderOf φ ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
          omega
        let q := (orderOf φ).minFac
        have hq : q.Prime := Nat.minFac_prime (by omega)
        have hq_dvd_ord : q ∣ orderOf φ := Nat.minFac_dvd _
        have hq_ge_p : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (dvd_trans hq_dvd_ord hφ_ord_dvd_G)
        have hq_ne_p : q ≠ p := fun h => hp_ndvd_ord (by rw [h] at hq_dvd_ord; exact hq_dvd_ord)
        have hq_dvd_tot : q ∣ Nat.totient (p ^ k) := dvd_trans hq_dvd_ord hord_dvd_tot
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [pow_zero, Nat.totient_one, Nat.dvd_one] at hq_dvd_tot
          exact hq.ne_one hq_dvd_tot
        · rw [Nat.totient_prime_pow hp hk_pos] at hq_dvd_tot
          rcases hq.dvd_mul.mp hq_dvd_tot with h1 | h2
          · have : q ∣ p := hq.dvd_of_dvd_pow h1
            exact hq_ne_p ((hp.dvd_iff_eq hq.ne_one).mp this).symm
          · have hp2 : 2 ≤ p := hp.two_le
            have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) h2
            omega
      intro x hx
      have h1 : φ ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [hφ_eq1, MulAut.one_apply]
      have h2 : g * x * g⁻¹ = x := congrArg Subtype.val h1
      exact eq_mul_of_mul_inv_eq h2
    -- Apply Burnside's normal p-complement theorem!
    obtain ⟨N, hN_norm, hNP_bot, hG_card⟩ :=
      exists_normal_complement_of_abelian_sylow_le_center_normalizer hp P hP_comm hP_z
    have hP_gt1 : 1 < Nat.card P.toSubgroup := by
      obtain ⟨k, hk⟩ := P.2.1.exists_card_eq
      rw [hk]
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · exfalso
          have h1 : P.toSubgroup.index = Fintype.card G := by
            have := Subgroup.card_mul_index P.toSubgroup
            rw [hk, pow_zero, one_mul, Nat.card_eq_fintype_card] at this
            exact this
          exact P.not_dvd_index (h1 ▸ hp_dvd)
        · exact hpos
      exact one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hN_card_lt : Fintype.card N < n := by
      rw [← hn]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hG_card
      have hN_pos : 0 < Fintype.card N := Fintype.card_pos
      nlinarith
    -- Every Sylow subgroup of N is cyclic (embeds into a Sylow subgroup of G)
    have hN_sylow : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q N), IsCyclic Q := by
      intro q _ Q
      have hQ_p : IsPGroup q (Q.toSubgroup.map N.subtype) := Q.2.1.map N.subtype
      obtain ⟨S, hS⟩ := hQ_p.exists_le_sylow
      have : IsCyclic S.toSubgroup := hsylow q S
      let f : Q.toSubgroup →* S.toSubgroup :=
        { toFun := fun x => ⟨x.1.1, hS ⟨x.1, x.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      have hf : Function.Injective f := fun _ _ h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
      exact isCyclic_of_injective f hf
    have hN'_cyc : IsCyclic (commutator N) := ih (Fintype.card N) hN_card_lt hN_sylow inferInstance rfl
    -- Let K = map N.subtype (commutator N) ≤ G
    let K : Subgroup G := (commutator N).map N.subtype
    have hK_cyc : IsCyclic K := by
      have e := (commutator N).equivMapOfInjective N.subtype N.subtype_injective
      exact isCyclic_of_surjective e.toMonoidHom e.surjective
    have hK_norm : K.Normal := by
      constructor
      intro x hx g
      rcases hx with ⟨y, hy, rfl⟩
      -- Conjugation by g restricts to an automorphism of N, which preserves commutator N
      let ψ : MulAut N :=
        { toFun := fun z => ⟨g * z.1 * g⁻¹, hN_norm.conj_mem z.1 z.2 g⟩
          invFun := fun z => ⟨g⁻¹ * z.1 * g, by simpa using hN_norm.conj_mem z.1 z.2 g⁻¹⟩
          left_inv := fun z => Subtype.ext (by group)
          right_inv := fun z => Subtype.ext (by group)
          map_mul' := fun z₁ z₂ => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      have hmem : ψ y ∈ commutator N := by
        have hmap : (commutator N).map ψ.toMonoidHom = commutator N :=
          Subgroup.characteristic_iff_map_eq.mp inferInstance ψ
        rw [← hmap]; exact ⟨y, hy, rfl⟩
      exact ⟨ψ y, hmem, rfl⟩
    -- commutator G ≤ N (since G ⧸ N ≅ P is abelian)
    have hG'_le_N : commutator G ≤ N := by
      rw [commutator_eq_closure]
      rw [Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
      -- G ⧸ N is isomorphic to P (since N ⊓ P = ⊥ and |G| = |N| * |P|), hence abelian
      have hQ_comm : ∀ x y : G ⧸ N, x * y = y * x := by
        let φ : P.toSubgroup →* G ⧸ N := (QuotientGroup.mk' N).comp P.toSubgroup.subtype
        have hφ_inj : Function.Injective φ := by
          rw [injective_iff_map_eq_one]
          intro x hx
          have hxN : x.1 ∈ N := (QuotientGroup.eq_one_iff x.1).mp hx
          have hx_bot : x.1 ∈ N ⊓ P.toSubgroup := ⟨hxN, x.2⟩
          rw [hNP_bot, Subgroup.mem_bot] at hx_bot
          exact Subtype.ext hx_bot
        have hcard_eq : Nat.card P.toSubgroup = Nat.card (G ⧸ N) := by
          have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
          rw [hG_card, mul_comm] at h1
          exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
        have hφ_surj : Function.Surjective φ :=
          (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq
            (by simpa [Nat.card_eq_fintype_card] using hcard_eq))).mp hφ_inj
        intro x y
        obtain ⟨u, rfl⟩ := hφ_surj x
        obtain ⟨v, rfl⟩ := hφ_surj y
        rw [← map_mul, ← map_mul, hP_comm u v]
      change QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) = 1
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hQ_comm (QuotientGroup.mk a) (QuotientGroup.mk b)]
      group
    -- K ≤ commutator G
    have hK_le_G' : K ≤ commutator G := by
      rintro _ ⟨y, hy, rfl⟩
      have h1 : (commutator N).map N.subtype ≤ commutator G := by
        rw [commutator_eq_closure, MonoidHom.map_closure]
        rw [Subgroup.closure_le]
        rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
        rw [commutator_eq_closure]
        exact Subgroup.subset_closure ⟨a.1, b.1, rfl⟩
      exact h1 ⟨y, hy, rfl⟩
    -- commutator G centralizes K (since G →* MulAut K has abelian codomain)
    have hG'_centralizes_K : ∀ x ∈ commutator G, ∀ y ∈ K, x * y = y * x := by
      let act : G →* MulAut K :=
        { toFun := fun g =>
            { toFun := fun y => ⟨g * y.1 * g⁻¹, hK_norm.conj_mem y.1 y.2 g⟩
              invFun := fun y => ⟨g⁻¹ * y.1 * g, by simpa using hK_norm.conj_mem y.1 y.2 g⁻¹⟩
              left_inv := fun y => Subtype.ext (by group)
              right_inv := fun y => Subtype.ext (by group)
              map_mul' := fun z₁ z₂ => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
          map_one' := by ext y; simp
          map_mul' := fun g₁ g₂ => by ext y; simp [mul_assoc] }
      have hG'_le_ker : commutator G ≤ act.ker := by
        rw [commutator_eq_closure]
        rw [Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker, commutatorElement_def,
          map_mul, map_mul, map_mul, map_inv, map_inv,
          mulAut_comm_of_isCyclic (act a) (act b)]
        group
      intro x hx y hy
      have h1 : act x = 1 := hG'_le_ker hx
      have h2 : (act x) ⟨y, hy⟩ = ⟨y, hy⟩ := by rw [h1, MulAut.one_apply]
      exact eq_mul_of_mul_inv_eq (congrArg Subtype.val h2)
    -- Therefore K.subgroupOf (commutator G) is central in commutator G
    let K' : Subgroup (commutator G) := K.subgroupOf (commutator G)
    have hK'_norm : K'.Normal := hK_norm.subgroupOf (commutator G)
    have hK'_cent : K' ≤ Subgroup.center (commutator G) := by
      intro y hy
      rw [Subgroup.mem_center_iff]
      intro x
      exact Subtype.ext (hG'_centralizes_K x.1 x.2 y.1 hy)
    -- And (commutator G) ⧸ K' embeds into N ⧸ commutator N, which is abelian with all Sylows cyclic, hence cyclic!
    have hN_ab_cyc : IsCyclic (N ⧸ commutator N) := by
      apply isCyclic_of_comm_of_all_sylow_cyclic
      · intro x y
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        have hcomm_ab : a * b * a⁻¹ * b⁻¹ ∈ commutator N := by
          rw [commutator_eq_closure]; exact Subgroup.subset_closure ⟨a, b, rfl⟩
        have h1 : (QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) : N ⧸ commutator N) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hcomm_ab
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
        exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
      · intro q _ Q
        obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow q N))
        have hS_cyc : IsCyclic S.toSubgroup := hN_sylow q S
        let π := QuotientGroup.mk' (commutator N)
        have hS_img_p : IsPGroup q (S.toSubgroup.map π) := S.2.1.map π
        obtain ⟨Q', hQ'⟩ := hS_img_p.exists_le_sylow
        -- Index of S.map π divides index of S, which is not divisible by q
        have hidx_dvd : (S.toSubgroup.map π).index ∣ S.toSubgroup.index := by
          rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
          exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map π S.toSubgroup)
        have hq_ndvd_S : ¬ q ∣ S.toSubgroup.index := by
          intro hdvd
          have hcard := S.card_eq_multiplicity
          have hmul := S.toSubgroup.card_mul_index
          have hpow : q ^ ((Nat.card N).factorization q + 1) ∣ Nat.card N :=
            calc q ^ ((Nat.card N).factorization q + 1)
                = q ^ (Nat.card N).factorization q * q := pow_succ _ _
              _ ∣ q ^ (Nat.card N).factorization q * S.toSubgroup.index :=
                  mul_dvd_mul_left _ hdvd
              _ = Nat.card S.toSubgroup * S.toSubgroup.index := by rw [hcard]
              _ = Nat.card N := hmul
          have hle := ((Fact.out : Nat.Prime q).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hpow
          omega
        have hq_ndvd_img : ¬ q ∣ (S.toSubgroup.map π).index :=
          fun h => hq_ndvd_S (h.trans hidx_dvd)
        -- Since Q' is a q-group containing S.map π, [Q' : S.map π] is a q-power dividing [N/N' : S.map π], hence 1
        have hcard_eq : Nat.card (S.toSubgroup.map π) = Nat.card Q'.toSubgroup := by
          have hdvd_card : Nat.card (S.toSubgroup.map π) ∣ Nat.card Q'.toSubgroup :=
            Subgroup.card_dvd_of_le hQ'
          obtain ⟨d, hd⟩ := hdvd_card
          have hd_dvd_idx : d ∣ (S.toSubgroup.map π).index := by
            refine ⟨Q'.toSubgroup.index, ?_⟩
            have h1 := (S.toSubgroup.map π).card_mul_index
            have h2 := Q'.toSubgroup.card_mul_index
            rw [hd, mul_assoc] at h2
            exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
          have hd_dvd_pow : d ∣ q ^ (Nat.card (N ⧸ commutator N)).factorization q := by
            rw [← Q'.card_eq_multiplicity, hd]
            exact dvd_mul_left d _
          have hd_one : d = 1 := by
            rcases (Nat.dvd_prime_pow Fact.out).mp hd_dvd_pow with ⟨j, _, rfl⟩
            cases j with
            | zero => simp
            | succ j => exact absurd (dvd_trans (dvd_pow_self q (Nat.succ_ne_zero j)) hd_dvd_idx) hq_ndvd_img
          rw [hd, hd_one, mul_one]
        have heq : S.toSubgroup.map π = Q'.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hQ' hcard_eq.ge
        -- S.map π is a homomorphic image of the cyclic group S, hence cyclic
        have hQ'_cyc : IsCyclic Q'.toSubgroup := by
          rw [← heq]
          exact isCyclic_of_surjective (π.subgroupMap S.toSubgroup) (fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩)
        -- Q is conjugate to Q', hence isomorphic to Q' and therefore cyclic
        obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (N ⧸ commutator N) Q' Q
        exact isCyclic_of_surjective (Sylow.equivSMul Q' g) (Sylow.equivSMul Q' g).surjective
    have hQ_cyc : IsCyclic ((commutator G) ⧸ K') := by
      -- Embed (commutator G) ⧸ K' into N ⧸ commutator N
      let f : (commutator G) →* N ⧸ commutator N :=
        (QuotientGroup.mk' (commutator N)).comp
          { toFun := fun x => ⟨x.1, hG'_le_N x.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
      have hker : f.ker = K' := by
        ext x
        simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, K', Subgroup.mem_subgroupOf, K, Subgroup.mem_map]
        constructor
        · intro hx; exact ⟨⟨x.1, hG'_le_N x.2⟩, hx, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          have : y = ⟨x.1, hG'_le_N x.2⟩ := Subtype.ext hyx
          change (⟨x.1, hG'_le_N x.2⟩ : N) ∈ commutator N
          rwa [← this]
      have hinj : Function.Injective (QuotientGroup.lift K' f (by rw [← hker])) := by
        rw [injective_iff_map_eq_one]
        intro q hq
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rw [QuotientGroup.lift_mk] at hq
        rw [QuotientGroup.eq_one_iff, ← hker]
        exact hq
      exact isCyclic_of_injective _ hinj
    -- Therefore commutator G is abelian!
    have hG'_comm : ∀ x y : commutator G, x * y = y * x :=
      comm_of_central_quotient_isCyclic K' hK'_cent hQ_cyc
    -- And all Sylow subgroups of commutator G are cyclic
    have hG'_sylow : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q (commutator G)), IsCyclic Q := by
      intro q _ Q
      obtain ⟨S, hS⟩ := (Q.2.1.map (commutator G).subtype).exists_le_sylow
      have : IsCyclic S.toSubgroup := hsylow q S
      let f : Q.toSubgroup →* S.toSubgroup :=
        { toFun := fun x => ⟨x.1.1, hS ⟨x.1, x.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact isCyclic_of_injective f (fun _ _ h => by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h'))
    exact isCyclic_of_comm_of_all_sylow_cyclic hG'_comm hG'_sylow
end PartA_HolderBurnside

section PartB_NormalCentralizer

/-- If all Sylow subgroups of a finite group `G` are cyclic, then `G ⧸ commutator G` is cyclic. -/
theorem isCyclic_abelianization_of_all_sylow_cyclic
    {G : Type*} [Group G] [Finite G]
    (hsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    IsCyclic (G ⧸ commutator G) := by
  classical
  apply isCyclic_of_comm_of_all_sylow_cyclic
  · intro x y
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have hcomm_ab : a * b * a⁻¹ * b⁻¹ ∈ commutator G := by
      rw [commutator_eq_closure]; exact Subgroup.subset_closure ⟨a, b, rfl⟩
    have h1 : (QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) : G ⧸ commutator G) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hcomm_ab
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using h1)
  · intro q _ Q
    obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow q G))
    have hS_cyc : IsCyclic S.toSubgroup := hsylow q S
    let π := QuotientGroup.mk' (commutator G)
    have hS_img_p : IsPGroup q (S.toSubgroup.map π) := S.2.1.map π
    obtain ⟨Q', hQ'⟩ := hS_img_p.exists_le_sylow
    have hidx_dvd : (S.toSubgroup.map π).index ∣ S.toSubgroup.index := by
      rw [← Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map π S.toSubgroup)
    have hq_ndvd_S : ¬ q ∣ S.toSubgroup.index := by
      intro hdvd
      have hcard := S.card_eq_multiplicity
      have hmul := S.toSubgroup.card_mul_index
      have hpow : q ^ ((Nat.card G).factorization q + 1) ∣ Nat.card G :=
        calc q ^ ((Nat.card G).factorization q + 1)
            = q ^ (Nat.card G).factorization q * q := pow_succ _ _
          _ ∣ q ^ (Nat.card G).factorization q * S.toSubgroup.index :=
              mul_dvd_mul_left _ hdvd
          _ = Nat.card S.toSubgroup * S.toSubgroup.index := by rw [hcard]
          _ = Nat.card G := hmul
      have hle := ((Fact.out : Nat.Prime q).pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hpow
      omega
    have hq_ndvd_img : ¬ q ∣ (S.toSubgroup.map π).index :=
      fun h => hq_ndvd_S (h.trans hidx_dvd)
    have hcard_eq : Nat.card (S.toSubgroup.map π) = Nat.card Q'.toSubgroup := by
      have hdvd_card : Nat.card (S.toSubgroup.map π) ∣ Nat.card Q'.toSubgroup :=
        Subgroup.card_dvd_of_le hQ'
      obtain ⟨d, hd⟩ := hdvd_card
      have hd_dvd_idx : d ∣ (S.toSubgroup.map π).index := by
        refine ⟨Q'.toSubgroup.index, ?_⟩
        have h1 := (S.toSubgroup.map π).card_mul_index
        have h2 := Q'.toSubgroup.card_mul_index
        rw [hd, mul_assoc] at h2
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1.trans h2.symm)
      have hd_dvd_pow : d ∣ q ^ (Nat.card (G ⧸ commutator G)).factorization q := by
        rw [← Q'.card_eq_multiplicity, hd]
        exact dvd_mul_left d _
      have hd_one : d = 1 := by
        rcases (Nat.dvd_prime_pow Fact.out).mp hd_dvd_pow with ⟨j, _, rfl⟩
        cases j with
        | zero => simp
        | succ j => exact absurd (dvd_trans (dvd_pow_self q (Nat.succ_ne_zero j)) hd_dvd_idx) hq_ndvd_img
      rw [hd, hd_one, mul_one]
    have heq : S.toSubgroup.map π = Q'.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge hQ' hcard_eq.ge
    have hQ'_cyc : IsCyclic Q'.toSubgroup := by
      rw [← heq]
      exact isCyclic_of_surjective (π.subgroupMap S.toSubgroup) (fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (G ⧸ commutator G) Q' Q
    exact isCyclic_of_surjective (Sylow.equivSMul Q' g) (Sylow.equivSMul Q' g).surjective

/-- In a finite cyclic group `C`, any element whose `d`-th power is `1` lies in `⟨x⟩`
whenever `orderOf x = d`. -/
private lemma mem_zpowers_of_pow_eq_one_of_isCyclic
    {C : Type*} [Group C] [Finite C] [IsCyclic C]
    {x y : C} (hy : y ^ orderOf x = 1) :
    y ∈ Subgroup.zpowers x := by
  obtain ⟨a, ha⟩ := ‹IsCyclic C›
  let m := orderOf a
  let d := orderOf x
  have hd_pos : 0 < d := orderOf_pos x
  have hd_dvd_m : d ∣ m := by
    obtain ⟨k, hk⟩ := ha x
    have h1 : x ^ m = 1 := by
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
    exact orderOf_dvd_of_pow_eq_one h1
  let u : C := a ^ (m / d)
  have hall_in_u : ∀ z : C, z ^ d = 1 → z ∈ Subgroup.zpowers u := by
    intro z hz
    obtain ⟨j, hj⟩ := ha z
    dsimp only at hj
    have h1 : a ^ (j * (d : ℤ)) = 1 := by
      rw [zpow_mul, hj, zpow_natCast, hz]
    have hm_dvd : (m : ℤ) ∣ j * (d : ℤ) := orderOf_dvd_iff_zpow_eq_one.mpr h1
    have hmd : (m : ℤ) = ((m / d : ℕ) : ℤ) * (d : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd_m).symm
    rw [hmd] at hm_dvd
    have hdiv : ((m / d : ℕ) : ℤ) ∣ j :=
      (mul_dvd_mul_iff_right (by exact_mod_cast hd_pos.ne')).mp hm_dvd
    obtain ⟨q, rfl⟩ := hdiv
    refine ⟨q, ?_⟩
    dsimp only [u]
    rw [← zpow_natCast, ← zpow_mul, hj]
  have hx_le_u : Subgroup.zpowers x ≤ Subgroup.zpowers u :=
    Subgroup.zpowers_le.mpr (hall_in_u x (pow_orderOf_eq_one x))
  have hu_ord_le : orderOf u ≤ d := by
    have hu_pow : u ^ d = 1 := by
      dsimp only [u]
      rw [← pow_mul, Nat.div_mul_cancel hd_dvd_m, pow_orderOf_eq_one]
    exact Nat.le_of_dvd hd_pos (orderOf_dvd_of_pow_eq_one hu_pow)
  have heq : Subgroup.zpowers x = Subgroup.zpowers u := by
    apply Subgroup.eq_of_le_of_card_ge hx_le_u
    rw [Nat.card_zpowers, Nat.card_zpowers]
    exact hu_ord_le
  rw [heq]
  exact hall_in_u y hy

/-- If `G` is a finite non-abelian group whose Sylow subgroups are all cyclic,
then there exists a non-central element `x ∈ G` whose centralizer is normal in `G`. -/
theorem exists_noncentral_normal_centralizer_of_all_sylow_cyclic
    {G : Type*} [Group G] [Finite G]
    (hsylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P)
    (hnonab : ¬ ∀ x y : G, x * y = y * x) :
    ∃ x : G, x ∉ Subgroup.center G ∧ (Subgroup.centralizer ({x} : Set G)).Normal := by
  have : IsCyclic (commutator G) := isCyclic_commutator_of_all_sylow_cyclic hsylow
  have hQ_cyc : IsCyclic (G ⧸ commutator G) := isCyclic_abelianization_of_all_sylow_cyclic hsylow
  have hnot_le : ¬ commutator G ≤ Subgroup.center G := fun hle =>
    hnonab (comm_of_central_quotient_isCyclic (commutator G) hle hQ_cyc)
  rw [IsConcreteLE.not_le_iff_exists] at hnot_le
  obtain ⟨x, hxG', hxZ⟩ := hnot_le
  refine ⟨x, hxZ, ?_⟩
  have hconj_in : ∀ g : G, g * x * g⁻¹ ∈ Subgroup.zpowers x := by
    intro g
    have hgxG' : g * x * g⁻¹ ∈ commutator G :=
      (inferInstance : (commutator G).Normal).conj_mem x hxG' g
    let x' : commutator G := ⟨x, hxG'⟩
    let y' : commutator G := ⟨g * x * g⁻¹, hgxG'⟩
    have hy_pow : y' ^ orderOf x' = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_pow, Subgroup.coe_one, ← Subgroup.orderOf_coe]
      change (g * x * g⁻¹) ^ orderOf x = 1
      rw [conj_pow, pow_orderOf_eq_one]
      group
    obtain ⟨m, hm⟩ := mem_zpowers_of_pow_eq_one_of_isCyclic hy_pow
    exact ⟨m, congrArg Subtype.val hm⟩
  constructor
  intro h hh g
  rw [Subgroup.mem_centralizer_iff] at hh ⊢
  intro y hy
  rw [Set.mem_singleton_iff.mp hy]
  have hxh : x * h = h * x := hh x rfl
  obtain ⟨m, hm⟩ := hconj_in g⁻¹
  have hcomm_m : (g⁻¹ * x * g) * h = h * (g⁻¹ * x * g) := by
    have h1 : x ^ m = g⁻¹ * x * g := by simpa using hm
    rw [← h1]
    exact (Commute.zpow_left hxh m).eq
  calc x * (g * h * g⁻¹) = g * ((g⁻¹ * x * g) * h) * g⁻¹ := by group
    _ = g * (h * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm_m]
    _ = g * h * g⁻¹ * x := by group

end PartB_NormalCentralizer

section PartC1_CountingAndRoots

/-- Elementary additive counting lemma (no `Module`): if `Z₀ ⊆ S` is a finite subfield-like subset
acting by left multiplication on a finite `AddCommGroup S`, then any `Z₀`-closed `AddSubgroup W`
has cardinality `|Z₀| ^ k` for some `k : ℕ`. -/
lemma card_eq_pow_of_closed_add_mul
    {S : Type*} [AddCommGroup S] [Finite S]
    (mul : S → S → S)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (mul_add : ∀ a b c, mul a (b + c) = mul a b + mul a c)
    (add_mul : ∀ a b c, mul (a + b) c = mul a c + mul b c)
    (mul_zero : ∀ a, mul a 0 = 0)
    (one : S) (one_mul : ∀ a, mul one a = a)
    (Z₀ : Finset S)
    (hZ₀_zero : (0 : S) ∈ Z₀) (hZ₀_one : one ∈ Z₀)
    (hZ₀_add : ∀ a ∈ Z₀, ∀ b ∈ Z₀, a + b ∈ Z₀)
    (hZ₀_neg : ∀ a ∈ Z₀, -a ∈ Z₀)
    (hZ₀_mul : ∀ a ∈ Z₀, ∀ b ∈ Z₀, mul a b ∈ Z₀)
    (hZ₀_inv : ∀ a ∈ Z₀, a ≠ 0 → ∃ b ∈ Z₀, mul b a = one)
    (W : AddSubgroup S)
    (hW_mul : ∀ z ∈ Z₀, ∀ w ∈ W, mul z w ∈ W) :
    ∃ k : ℕ, Nat.card W = Z₀.card ^ k := by
  classical
  have := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card]
  have hneg_mul : ∀ a b : S, mul (-a) b = -mul a b := fun a b => by
    apply add_right_cancel (b := mul a b)
    rw [← add_mul, neg_add_cancel, neg_add_cancel]
    have h0 : mul 0 b = 0 := by
      have := add_mul 0 0 b
      rw [add_zero] at this
      exact add_left_cancel (this.symm.trans (add_zero _).symm)
    exact h0
  -- Induct on `Fintype.card W - Fintype.card U` for Z₀-closed `U ≤ W`
  suffices h : ∀ m : ℕ, ∀ U : AddSubgroup S, U ≤ W →
      (∀ z ∈ Z₀, ∀ u ∈ U, mul z u ∈ U) →
      (∃ k : ℕ, Fintype.card U = Z₀.card ^ k) →
      Fintype.card W - Fintype.card U = m →
      ∃ k : ℕ, Fintype.card W = Z₀.card ^ k by
    refine h (Fintype.card W - Fintype.card (⊥ : AddSubgroup S)) ⊥ bot_le ?_ ⟨0, ?_⟩ (by convert rfl)
    · intro z _ u hu
      rw [AddSubgroup.mem_bot.mp hu, mul_zero]
      exact AddSubgroup.zero_mem _
    · rw [pow_zero]
      convert Fintype.card_eq_one_iff.mpr ⟨0, fun x => Subtype.ext (AddSubgroup.mem_bot.mp x.2)⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro U hUW hU_mul ⟨k, hk⟩ hm
    by_cases heq : U = W
    · exact ⟨k, by rw [← heq, hk]⟩
    have hlt : ∃ v ∈ W, v ∉ U := by
      by_contra hall
      push Not at hall
      exact heq (le_antisymm hUW hall)
    obtain ⟨v, hvW, hvU⟩ := hlt
    -- Define U' = { u + z * v | u ∈ U, z ∈ Z₀ }
    let carrier : Set S := { s | ∃ u ∈ U, ∃ z ∈ Z₀, s = u + mul z v }
    let U' : AddSubgroup S :=
      { carrier := carrier
        zero_mem' := ⟨0, U.zero_mem, 0, hZ₀_zero, by
          have h0 : mul 0 v = 0 := by
            have := add_mul 0 0 v
            rw [add_zero] at this
            exact add_left_cancel (this.symm.trans (add_zero _).symm)
          simp [h0]⟩
        add_mem' := by
          rintro _ _ ⟨u₁, hu₁, z₁, hz₁, rfl⟩ ⟨u₂, hu₂, z₂, hz₂, rfl⟩
          refine ⟨u₁ + u₂, U.add_mem hu₁ hu₂, z₁ + z₂, hZ₀_add z₁ hz₁ z₂ hz₂, ?_⟩
          rw [add_mul]; abel
        neg_mem' := by
          rintro _ ⟨u, hu, z, hz, rfl⟩
          refine ⟨-u, U.neg_mem hu, -z, hZ₀_neg z hz, ?_⟩
          rw [hneg_mul]; abel }
    have hU'_le_W : U' ≤ W := by
      rintro _ ⟨u, hu, z, hz, rfl⟩
      exact W.add_mem (hUW hu) (hW_mul z hz v hvW)
    have hU'_mul : ∀ z ∈ Z₀, ∀ x ∈ U', mul z x ∈ U' := by
      rintro z hz _ ⟨u, hu, z', hz', rfl⟩
      refine ⟨mul z u, hU_mul z hz u hu, mul z z', hZ₀_mul z hz z' hz', ?_⟩
      rw [mul_add, mul_assoc]
    -- Bijection U × Z₀ ≃ U'
    let f : U × Z₀ → U' := fun p => ⟨p.1.1 + mul p.2.1 v, ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
    have hf_inj : Function.Injective f := by
      intro ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h
      have hval : u₁.1 + mul z₁.1 v = u₂.1 + mul z₂.1 v := congrArg Subtype.val h
      have hdiff : mul (z₁.1 + -z₂.1) v = u₂.1 + -u₁.1 := by
        rw [add_mul, hneg_mul]
        apply add_right_cancel (b := mul z₂.1 v + u₁.1)
        calc mul z₁.1 v + -mul z₂.1 v + (mul z₂.1 v + u₁.1)
            = u₁.1 + mul z₁.1 v := by abel
          _ = u₂.1 + mul z₂.1 v := hval
          _ = u₂.1 + -u₁.1 + (mul z₂.1 v + u₁.1) := by abel
      have hz_eq : z₁ = z₂ := by
        by_contra hne
        have hsub_ne : z₁.1 + -z₂.1 ≠ 0 := fun h0 =>
          hne (Subtype.ext (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)))
        obtain ⟨w, hwZ, hwm⟩ := hZ₀_inv (z₁.1 + -z₂.1) (hZ₀_add _ z₁.2 _ (hZ₀_neg _ z₂.2)) hsub_ne
        have hv_in : v ∈ U := by
          have h1 : v = mul w (u₂.1 + -u₁.1) := by
            rw [← hdiff, ← mul_assoc, hwm, one_mul]
          rw [h1]
          exact hU_mul w hwZ _ (U.add_mem u₂.2 (U.neg_mem u₁.2))
        exact hvU hv_in
      subst hz_eq
      have hu_eq : u₁ = u₂ := Subtype.ext (add_right_cancel hval)
      rw [hu_eq]
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, u, hu, z, hz, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨z, hz⟩), rfl⟩
    have hU'_card : Fintype.card U' = Z₀.card ^ (k + 1) := by
      rw [← Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩),
        Fintype.card_prod, hk, Fintype.card_coe, pow_succ]
    have hU_lt_U' : Fintype.card U < Fintype.card U' := by
      rw [hk, hU'_card, pow_succ]
      have hZ_gt1 : 1 < Z₀.card := by
        have h01 : (0 : S) ≠ one := by
          intro h0
          apply hvU
          have h1 : v = 0 := by
            rw [← one_mul v, ← h0]
            have := add_mul 0 0 v
            rw [add_zero] at this
            exact add_left_cancel (this.symm.trans (add_zero _).symm)
          rw [h1]; exact U.zero_mem
        have hsub : ({0, one} : Finset S) ⊆ Z₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hZ₀_zero
          · exact hZ₀_one
        have hcard2 : ({0, one} : Finset S).card = 2 := Finset.card_pair h01
        have := Finset.card_le_card hsub
        omega
      have hpos : 0 < Z₀.card ^ k := pow_pos (by omega) k
      nlinarith
    have hU'_le_card : Fintype.card U' ≤ Fintype.card W :=
      Fintype.card_le_of_injective (fun x => ⟨x.1, hU'_le_W x.2⟩)
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : W → S) h))
    have hm' : Fintype.card W - Fintype.card U' < m := by omega
    exact ih (Fintype.card W - Fintype.card U') hm' U' hU'_le_W hU'_mul ⟨k + 1, hU'_card⟩ rfl

/-- Elementary root-count bound (no `Polynomial`): in a commutative field-like type `K`,
a nonzero `K`-linear combination `∑ i : Fin (d + 1), c i * x ^ i` has at most `d` roots. -/
lemma card_roots_le_deg
    {K : Type*} [CommRing K] [IsDomain K] [Fintype K] [DecidableEq K]
    (d : ℕ) (c : Fin (d + 1) → K) (hc : ∃ i, c i ≠ 0) :
    (Finset.univ.filter (fun x : K => ∑ i : Fin (d + 1), c i * x ^ i.1 = 0)).card ≤ d := by
  classical
  induction d with
  | zero =>
    obtain ⟨i, hi⟩ := hc
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    have hempty : Finset.univ.filter (fun x : K => ∑ i : Fin 1, c i * x ^ i.1 = 0) = ∅ := by
      ext x
      simp [hi]
    rw [hempty, Finset.card_empty]
  | succ d ih =>
    set S := Finset.univ.filter (fun x : K => ∑ i : Fin (d + 2), c i * x ^ i.1 = 0)
    by_cases hemp : S = ∅
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hr_root : ∑ i : Fin (d + 2), c i * r ^ i.1 = 0 := (Finset.mem_filter.mp hr).2
    -- Factor out (x - r):
    -- ∑_{i=0}^{d+1} c_i x^i = ∑_{i=0}^{d+1} c_i (x^i - r^i) = (x - r) * ∑_{j=0}^{d} b_j x^j
    -- where b_j = ∑_{k=j+1}^{d+1} c_k * r^(k - 1 - j)
    let b : Fin (d + 1) → K := fun j =>
      ∑ k : Fin (d + 2), if j.1 < k.1 then c k * r ^ (k.1 - 1 - j.1) else 0
    have hfac : ∀ x : K, ∑ i : Fin (d + 2), c i * x ^ i.1 =
        (x - r) * ∑ j : Fin (d + 1), b j * x ^ j.1 := by
      intro x
      have hsub : ∑ i : Fin (d + 2), c i * x ^ i.1 =
          ∑ i : Fin (d + 2), c i * (x ^ i.1 - r ^ i.1) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hr_root, sub_zero]
      rw [hsub]
      -- Expand (x - r) * ∑ j, b j * x^j
      rw [Finset.mul_sum]
      trans ∑ i : Fin (d + 2), c i * ((x - r) * ∑ j : Fin (d + 1),
          if j.1 < i.1 then r ^ (i.1 - 1 - j.1) * x ^ j.1 else 0)
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        -- Geometric sum identity: x^n - r^n = (x - r) * ∑_{j < n} r^(n - 1 - j) * x^j
        have hgeom : ∀ n : ℕ, n ≤ d + 1 →
            x ^ n - r ^ n = (x - r) * ∑ j : Fin (d + 1),
              if j.1 < n then r ^ (n - 1 - j.1) * x ^ j.1 else 0 := by
          intro n hn
          induction n with
          | zero => simp
          | succ n ihn =>
            have hlt : n < d + 1 := hn
            have hsplit : (∑ j : Fin (d + 1),
                if j.1 < n + 1 then r ^ (n - j.1) * x ^ j.1 else 0) =
                x ^ n + r * ∑ j : Fin (d + 1),
                  if j.1 < n then r ^ (n - 1 - j.1) * x ^ j.1 else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hlt⟩ : Fin (d + 1)))]
              simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, Nat.sub_self, pow_zero,
                one_mul]
              congr 1
              rw [Finset.mul_sum]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨n, hlt⟩ : Fin (d + 1)))]
              simp only [lt_self_iff_false, ↓reduceIte, mul_zero, zero_add]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hne : j.1 ≠ n := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
              by_cases hjn : j.1 < n
              · have hjn1 : j.1 < n + 1 := Nat.lt_succ_of_lt hjn
                simp only [hjn, hjn1, ↓reduceIte]
                have hsub1 : n - j.1 = n - 1 - j.1 + 1 := by omega
                rw [hsub1, pow_succ']; ring
              · have hjn1 : ¬ (j.1 < n + 1) := by omega
                simp [hjn, hjn1]
            simp only [Nat.add_sub_cancel]
            rw [hsplit, mul_add, ← mul_assoc, mul_comm (x - r) r, mul_assoc,
              ← ihn (Nat.le_of_lt hlt)]
            ring
        exact hgeom i.1 (Nat.le_of_lt_succ i.2)
      · -- Swap the double sum
        simp only [mul_left_comm (c _), Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [b]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    -- Show b ≠ 0 (if all b_j = 0, then c_k = 0 for all k ≥ 1, hence c_0 = 0 from hr_root)
    have hb_ne : ∃ j, b j ≠ 0 := by
      by_contra hball
      push Not at hball
      have hc_eq0 : ∀ i : Fin (d + 2), c i = 0 := by
        -- Induct downward from d+1 to 1, then use hr_root for 0
        have hpos : ∀ m : ℕ, ∀ i : Fin (d + 2), d + 1 - i.1 = m → 0 < i.1 → c i = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ihm =>
            intro i him hi_pos
            have hj_lt : i.1 - 1 < d + 1 := by omega
            have hbj := hball ⟨i.1 - 1, hj_lt⟩
            dsimp only [b] at hbj
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hbj
            have hsum0 : ∑ k ∈ Finset.univ.erase i,
                (if i.1 - 1 < k.1 then c k * r ^ (k.1 - 1 - (i.1 - 1)) else 0) = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              split_ifs with hlt
              · have hki : i.1 < k.1 := by
                  have hne : k.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
                  omega
                rw [ihm (d + 1 - k.1) (by omega) k rfl (by omega), zero_mul]
              · rfl
            rw [hsum0, add_zero] at hbj
            have hlt_i : i.1 - 1 < i.1 := by omega
            simp only [hlt_i, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at hbj
            exact hbj
        intro i
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
        · have hi_eq : i = 0 := Fin.ext hi0
          subst hi_eq
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 2)))] at hr_root
          have hsum0 : ∑ k ∈ Finset.univ.erase (0 : Fin (d + 2)), c k * r ^ k.1 = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h))
            rw [hpos (d + 1 - k.1) k rfl hk_pos, zero_mul]
          simpa [hsum0] using hr_root
        · exact hpos (d + 1 - i.1) i rfl hi_pos
      obtain ⟨i, hi⟩ := hc
      exact hi (hc_eq0 i)
    -- Every root x ∈ S.erase r is a root of b
    have hsub : S.erase r ⊆ Finset.univ.filter (fun x : K => ∑ j : Fin (d + 1), b j * x ^ j.1 = 0) := by
      intro x hx
      rw [Finset.mem_erase] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hroot : ∑ i : Fin (d + 2), c i * x ^ i.1 = 0 := (Finset.mem_filter.mp hx.2).2
      rw [hfac x] at hroot
      exact (mul_eq_zero.mp hroot).resolve_left (sub_ne_zero.mpr hx.1)
    have hcard_erase : (S.erase r).card ≤ d := le_trans (Finset.card_le_card hsub) (ih b hb_ne)
    rw [Finset.card_erase_of_mem hr] at hcard_erase
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega

end PartC1_CountingAndRoots

section PartC2_WedderburnFinish

/-- A subset `S ⊆ Scalar X` closed under `0`, `1`, `thalesianScalarAdd`, additive inverse
(multiplication by `negOne`), `portionMul`, and `portionInv`. -/
private structure ScalarSubsys {X : Type u} [Liner X]
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (negOne : Set (X × X × X)) where
  carrier : Set (Scalar X)
  zero_mem : ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩ ∈ carrier
  one_mem : ⟨oneScalar X, oneScalar_isScalar hAffSp⟩ ∈ carrier
  add_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier →
    ⟨thalesianScalarAdd a.1 b.1, a.2.thalesianAdd hAffSp hTh b.2⟩ ∈ carrier
  neg_mem : ∀ {a}, a ∈ carrier → ∀ (hneg1 : IsScalar negOne),
    ⟨portionMul negOne a.1, hneg1.mul hAffSp a.2⟩ ∈ carrier
  mul_mem : ∀ {a b}, a ∈ carrier → b ∈ carrier →
    ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩ ∈ carrier
  inv_mem : ∀ {a}, a ∈ carrier → ∀ (ha0 : a.1 ≠ zeroScalar X),
    ⟨portionInv a.1, (a.2.inv hAffSp ha0).1⟩ ∈ carrier

/-- Wedderburn's Little Theorem for `Scalar X` (no `DivisionRing`, no `Module`, no `Polynomial`):
in a finite Thalesian affine space, scalar multiplication `portionMul` is commutative. -/
theorem scalar_mul_comm_of_finite
    {X : Type u} [Liner X] [Finite X]
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {negOne : Set (X × X × X)} (hneg1 : IsScalar negOne)
    (hneg1_add : thalesianScalarAdd (oneScalar X) negOne = zeroScalar X) :
    ∀ α β : Set (X × X × X), IsScalar α → IsScalar β → portionMul α β = portionMul β α := by
  classical
  -- Finiteness of Scalar X
  haveI : Finite (Scalar X) := by
    obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
    refine Finite.of_injective (fun s : Scalar X => scalarHomothetyFun s.2 o e) ?_
    intro s₁ s₂ hval
    dsimp only at hval
    apply Subtype.ext
    have h1 := scalarHomothetyFun_mem s₁.2 hoe
    have h2 := scalarHomothetyFun_mem s₂.2 hoe
    rw [hval] at h1
    exact (s₁.2.isPortion.portion_eq_of_mem hAffSp h1).symm.trans
      (s₂.2.isPortion.portion_eq_of_mem hAffSp h2)
  haveI : Fintype (Scalar X) := Fintype.ofFinite (Scalar X)
  let zeroS : Scalar X := ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩
  let oneS : Scalar X := ⟨oneScalar X, oneScalar_isScalar hAffSp⟩
  let negOneS : Scalar X := ⟨negOne, hneg1⟩
  let addS : Scalar X → Scalar X → Scalar X :=
    fun a b => ⟨thalesianScalarAdd a.1 b.1, a.2.thalesianAdd hAffSp hTh b.2⟩
  let mulS : Scalar X → Scalar X → Scalar X :=
    fun a b => ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩
  have addS_zero : ∀ a, addS a zeroS = a := fun a =>
    Subtype.ext (thalesianScalarAdd_zero hAffSp hTh a.2)
  have addS_comm : ∀ a b, addS a b = addS b a := fun a b =>
    Subtype.ext (thalesianScalarAdd_comm hAffSp hTh a.2 b.2)
  have addS_assoc : ∀ a b c, addS (addS a b) c = addS a (addS b c) := fun a b c =>
    Subtype.ext (thalesianScalarAdd_assoc hAffSp hTh a.2 b.2 c.2)
  have mulS_assoc : ∀ a b c, mulS (mulS a b) c = mulS a (mulS b c) := fun a b c =>
    Subtype.ext (portionMul_assoc_left hAffSp a.2 b.2 c.2.isPortion)
  have mulS_zero : ∀ a, mulS a zeroS = zeroS := fun a =>
    Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).1
  have zero_mulS : ∀ a, mulS zeroS a = zeroS := fun a =>
    Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).2
  have mulS_one : ∀ a, mulS a oneS = a := fun a =>
    Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).1
  have one_mulS : ∀ a, mulS oneS a = a := fun a =>
    Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).2
  have addS_mulS : ∀ a b c, mulS (addS a b) c = addS (mulS a c) (mulS b c) := fun a b c =>
    Subtype.ext (thalesianScalarAdd_mul hAffSp hTh a.2 b.2 c.2)
  have mulS_addS : ∀ a b c, mulS a (addS b c) = addS (mulS a b) (mulS a c) := fun a b c =>
    Subtype.ext (mul_thalesianScalarAdd hAffSp hTh a.2 b.2 c.2)
  have addS_neg : ∀ a, addS (mulS negOneS a) a = zeroS := fun a => by
    rw [addS_comm]
    calc addS a (mulS negOneS a)
        = addS (mulS oneS a) (mulS negOneS a) := by rw [one_mulS]
      _ = mulS (addS oneS negOneS) a := (addS_mulS oneS negOneS a).symm
      _ = zeroS := by
          have h0 : addS oneS negOneS = zeroS := Subtype.ext hneg1_add
          rw [h0, zero_mulS]
  have mulS_eq_zero : ∀ a b, mulS a b = zeroS → a = zeroS ∨ b = zeroS := by
    intro a b hab
    by_cases ha : a = zeroS
    · exact Or.inl ha
    · right
      have ha0 : a.1 ≠ zeroScalar X := fun h => ha (Subtype.ext h)
      let ainv : Scalar X := ⟨portionInv a.1, (a.2.inv hAffSp ha0).1⟩
      have h1 : mulS ainv a = oneS := Subtype.ext (portionMul_inv_self hAffSp a.2 ha0).2
      calc b = mulS oneS b := (one_mulS b).symm
        _ = mulS (mulS ainv a) b := by rw [h1]
        _ = mulS ainv (mulS a b) := mulS_assoc ainv a b
        _ = mulS ainv zeroS := by rw [hab]
        _ = zeroS := mulS_zero ainv
  -- Suppose for contradiction that Scalar X is non-commutative
  by_contra hnot
  push Not at hnot
  obtain ⟨α₀, β₀, hα₀, hβ₀, hne₀⟩ := hnot
  -- Existence of a non-commutative ScalarSubsys (namely Set.univ)
  let topSys : ScalarSubsys hAffSp hTh negOne :=
    { carrier := Set.univ
      zero_mem := trivial
      one_mem := trivial
      add_mem := fun _ _ => trivial
      neg_mem := fun _ _ => trivial
      mul_mem := fun _ _ => trivial
      inv_mem := fun _ _ => trivial }
  have hex_noncomm : ∃ n : ℕ, ∃ S : ScalarSubsys hAffSp hTh negOne,
      Nat.card S.carrier = n ∧ ∃ a ∈ S.carrier, ∃ b ∈ S.carrier, mulS a b ≠ mulS b a :=
    ⟨Nat.card topSys.carrier, topSys, rfl, ⟨α₀, hα₀⟩, trivial, ⟨β₀, hβ₀⟩, trivial,
      fun h => hne₀ (congrArg Subtype.val h)⟩
  -- Pick a minimal non-commutative subsystem S
  let nMin := Nat.find hex_noncomm
  obtain ⟨S, hS_card, a₀, ha₀, b₀, hb₀, hab₀⟩ := Nat.find_spec hex_noncomm
  have hS_min : ∀ T : ScalarSubsys hAffSp hTh negOne,
      Nat.card T.carrier < Nat.card S.carrier →
      ∀ a ∈ T.carrier, ∀ b ∈ T.carrier, mulS a b = mulS b a := by
    intro T hTlt a ha b hb
    by_contra hne
    have hlt : Nat.card T.carrier < Nat.find hex_noncomm := by rw [← hS_card]; exact hTlt
    exact Nat.find_min hex_noncomm hlt ⟨T, rfl, a, ha, b, hb, hne⟩
  -- Equip S.carrier with AddCommGroup and its nonzero elements G with Group
  letI : Zero S.carrier := ⟨⟨zeroS, S.zero_mem⟩⟩
  letI : Add S.carrier := ⟨fun x y => ⟨addS x.1 y.1, S.add_mem x.2 y.2⟩⟩
  letI : Neg S.carrier := ⟨fun x => ⟨mulS negOneS x.1, S.neg_mem x.2 hneg1⟩⟩
  letI : AddCommGroup S.carrier :=
    { add := fun x y => ⟨addS x.1 y.1, S.add_mem x.2 y.2⟩
      add_assoc := fun x y z => Subtype.ext (addS_assoc x.1 y.1 z.1)
      zero := ⟨zeroS, S.zero_mem⟩
      zero_add := fun x => Subtype.ext ((addS_comm zeroS x.1).trans (addS_zero x.1))
      add_zero := fun x => Subtype.ext (addS_zero x.1)
      add_comm := fun x y => Subtype.ext (addS_comm x.1 y.1)
      neg := fun x => ⟨mulS negOneS x.1, S.neg_mem x.2 hneg1⟩
      neg_add_cancel := fun x => Subtype.ext (addS_neg x.1)
      nsmul := nsmulRec
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl
      zsmul := zsmulRec
      zsmul_zero' := fun _ => rfl
      zsmul_succ' := fun _ _ => rfl
      zsmul_neg' := fun _ _ => rfl
      sub := fun x y => ⟨addS x.1 (mulS negOneS y.1), S.add_mem x.2 (S.neg_mem y.2 hneg1)⟩
      sub_eq_add_neg := fun _ _ => rfl }
  let mulT : S.carrier → S.carrier → S.carrier := fun x y => ⟨mulS x.1 y.1, S.mul_mem x.2 y.2⟩
  let oneT : S.carrier := ⟨oneS, S.one_mem⟩
  -- Nonzero elements G of S
  let G := { x : S.carrier // x.1 ≠ zeroS }
  letI : Group (NonzeroScalar X) := nonzeroScalarGroup hAffSp
  let toNZ : G → NonzeroScalar X :=
    fun g => ⟨g.1.1.1, g.1.1.2, fun h => g.2 (Subtype.ext h)⟩
  have htoNZ_inj : Function.Injective toNZ := fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (Subtype.val : NonzeroScalar X → _) h)))
  letI : Group G :=
    { mul := fun g h => ⟨mulT g.1 h.1, fun h0 => by
        rcases mulS_eq_zero g.1.1 h.1.1 h0 with hg | hh
        · exact g.2 hg
        · exact h.2 hh⟩
      mul_assoc := fun g h k => Subtype.ext (Subtype.ext (mulS_assoc g.1.1 h.1.1 k.1.1))
      one := ⟨oneT, fun h => zeroScalar_ne_oneScalar hAffSp (congrArg Subtype.val h).symm⟩
      one_mul := fun g => Subtype.ext (Subtype.ext (one_mulS g.1.1))
      mul_one := fun g => Subtype.ext (Subtype.ext (mulS_one g.1.1))
      inv := fun g =>
        let hg0 : g.1.1.1 ≠ zeroScalar X := fun h => g.2 (Subtype.ext h)
        ⟨⟨⟨portionInv g.1.1.1, (g.1.1.2.inv hAffSp hg0).1⟩, S.inv_mem g.1.2 hg0⟩,
          fun h => (g.1.1.2.inv hAffSp hg0).2 (congrArg Subtype.val h)⟩
      inv_mul_cancel := fun g => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        exact (portionMul_inv_self hAffSp g.1.1.2 (fun h => g.2 (Subtype.ext h))).2 }
  let toNZHom : G →* NonzeroScalar X :=
    { toFun := toNZ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  -- Every Sylow subgroup of G is cyclic (via Wedderburn.lean!)
  have hG_sylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P := by
    intro p _ P
    apply isCyclic_of_isPGroup_of_no_elem_ab_of_no_q8 Fact.out P.2.1
    · intro f hf
      exact nonzeroScalar_no_zmod_prod_zmod hAffSp hTh hneg1 hneg1_add Fact.out
        (toNZHom.comp (P.toSubgroup.subtype.comp f))
        (htoNZ_inj.comp (P.toSubgroup.subtype_injective.comp hf))
    · intro i j hij hi2 hi4 hconj
      exact nonzeroScalar_no_q8 hAffSp hTh hneg1 hneg1_add
        (toNZHom i.1) (toNZHom j.1)
        (by rw [← map_mul, ← map_mul]; exact congrArg (toNZHom ∘ Subtype.val) hij)
        (fun h => hi2 (Subtype.ext (htoNZ_inj (by rw [← map_mul] at h; exact h))))
        (by rw [← map_mul, ← map_mul]; exact (congrArg (toNZHom ∘ Subtype.val) hi4).trans (map_one _))
        (by rw [← map_mul, ← map_inv, ← map_mul, ← map_inv]; exact congrArg (toNZHom ∘ Subtype.val) hconj)
  -- G is non-abelian
  have hG_nonab : ¬ ∀ g h : G, g * h = h * g := by
    intro hcomm
    have ha₀_ne : a₀ ≠ zeroS := fun h => by
      rw [h, zero_mulS, mulS_zero] at hab₀; exact hab₀ rfl
    have hb₀_ne : b₀ ≠ zeroS := fun h => by
      rw [h, zero_mulS, mulS_zero] at hab₀; exact hab₀ rfl
    have h1 := hcomm ⟨⟨a₀, ha₀⟩, ha₀_ne⟩ ⟨⟨b₀, hb₀⟩, hb₀_ne⟩
    exact hab₀ (congrArg (fun x : G => x.1.1) h1)
  -- By Part B, there is a non-central x ∈ G whose centralizer C_G(x) is normal in G
  obtain ⟨x, hxZ, hCx_norm⟩ := exists_noncentral_normal_centralizer_of_all_sylow_cyclic hG_sylow hG_nonab
  let Cx : Subgroup G := Subgroup.centralizer ({x} : Set G)
  -- Form the subsystem C₀(x) = {s ∈ S | s * x = x * s}
  let C₀_set : Set (Scalar X) := { s | ∃ hs : s ∈ S.carrier, mulS s x.1.1 = mulS x.1.1 s }
  let hC₀_sys : ScalarSubsys hAffSp hTh negOne :=
    { carrier := C₀_set
      zero_mem := ⟨S.zero_mem, by rw [zero_mulS, mulS_zero]⟩
      one_mem := ⟨S.one_mem, by rw [one_mulS, mulS_one]⟩
      add_mem := fun ⟨ha, hax⟩ ⟨hb, hbx⟩ =>
        ⟨S.add_mem ha hb, by rw [addS_mulS, mulS_addS, hax, hbx]⟩
      neg_mem := fun ⟨ha, hax⟩ _ => by
        refine ⟨S.neg_mem ha hneg1, ?_⟩
        have hneg_comm : ∀ s : Scalar X, mulS negOneS s = mulS s negOneS := by
          intro s
          have h1 : addS (mulS negOneS s) s = zeroS := addS_neg s
          have h2 : addS (mulS s negOneS) s = zeroS := by
            rw [addS_comm]
            calc addS s (mulS s negOneS)
                = addS (mulS s oneS) (mulS s negOneS) := by rw [mulS_one]
              _ = mulS s (addS oneS negOneS) := (mulS_addS s oneS negOneS).symm
              _ = zeroS := by
                  have h0 : addS oneS negOneS = zeroS := Subtype.ext hneg1_add
                  rw [h0, mulS_zero]
          have h3 : addS (mulS negOneS s) s = addS (mulS s negOneS) s := h1.trans h2.symm
          calc mulS negOneS s = addS (mulS negOneS s) zeroS := (addS_zero _).symm
            _ = addS (mulS negOneS s) (addS s (mulS negOneS s)) := by rw [addS_comm s, addS_neg]
            _ = addS (addS (mulS negOneS s) s) (mulS negOneS s) := (addS_assoc _ _ _).symm
            _ = addS (addS (mulS s negOneS) s) (mulS negOneS s) := by rw [h3]
            _ = addS (mulS s negOneS) (addS s (mulS negOneS s)) := addS_assoc _ _ _
            _ = addS (mulS s negOneS) zeroS := by rw [addS_comm s, addS_neg]
            _ = mulS s negOneS := addS_zero _
        change mulS (mulS negOneS _) x.1.1 = mulS x.1.1 (mulS negOneS _)
        rw [mulS_assoc, hax, ← mulS_assoc, hneg_comm x.1.1, mulS_assoc]
      mul_mem := fun ⟨ha, hax⟩ ⟨hb, hbx⟩ =>
        ⟨S.mul_mem ha hb, by rw [mulS_assoc, hbx, ← mulS_assoc, hax, mulS_assoc]⟩
      inv_mem := fun {a} ⟨ha, hax⟩ ha0 => by
        refine ⟨S.inv_mem ha ha0, ?_⟩
        let ainv : Scalar X := ⟨portionInv a.1, (a.2.inv hAffSp ha0).1⟩
        have h1 : mulS ainv a = oneS := Subtype.ext (portionMul_inv_self hAffSp a.2 ha0).2
        have h2 : mulS a ainv = oneS := Subtype.ext (portionMul_inv_self hAffSp a.2 ha0).1
        calc mulS ainv x.1.1 = mulS ainv (mulS x.1.1 oneS) := by rw [mulS_one]
          _ = mulS ainv (mulS x.1.1 (mulS a ainv)) := by rw [h2]
          _ = mulS ainv (mulS (mulS x.1.1 a) ainv) := by rw [mulS_assoc]
          _ = mulS ainv (mulS (mulS a x.1.1) ainv) := by rw [hax]
          _ = mulS (mulS ainv a) (mulS x.1.1 ainv) := by simp only [mulS_assoc]
          _ = mulS x.1.1 ainv := by rw [h1, one_mulS] }
  -- C₀(x) is strictly smaller than S (since x ∉ Z(G))
  have hC₀_lt : Nat.card hC₀_sys.carrier < Nat.card S.carrier := by
    have hsub : hC₀_sys.carrier ⊆ S.carrier := fun _ h => h.1
    have hne : hC₀_sys.carrier ≠ S.carrier := by
      intro heq
      apply hxZ
      rw [Subgroup.mem_center_iff]
      intro g
      have hg_in : g.1.1 ∈ hC₀_sys.carrier := heq.symm ▸ g.1.2
      exact Subtype.ext (Subtype.ext hg_in.2)
    have hssub : hC₀_sys.carrier ⊂ S.carrier := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    haveI : Fintype hC₀_sys.carrier := Fintype.ofFinite _
    haveI : Fintype S.carrier := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card hssub
  -- By minimality of S, C₀(x) is commutative!
  have hC₀_comm : ∀ a ∈ hC₀_sys.carrier, ∀ b ∈ hC₀_sys.carrier, mulS a b = mulS b a :=
    hS_min hC₀_sys hC₀_lt
  -- Center Z₀ of S as a Finset of S.carrier
  haveI : Fintype S.carrier := Fintype.ofFinite S.carrier
  let Z₀ : Finset S.carrier := Finset.univ.filter (fun z => ∀ t : S.carrier, mulT z t = mulT t z)
  have hZ₀_zero : (0 : S.carrier) ∈ Z₀ := by
    simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t; exact Subtype.ext ((zero_mulS t.1).trans (mulS_zero t.1).symm)
  have hZ₀_one : oneT ∈ Z₀ := by
    simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t; exact Subtype.ext ((one_mulS t.1).trans (mulS_one t.1).symm)
  have hZ₀_add : ∀ a ∈ Z₀, ∀ b ∈ Z₀, a + b ∈ Z₀ := by
    intro a ha b hb
    simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    intro t
    apply Subtype.ext
    change mulS (addS a.1 b.1) t.1 = mulS t.1 (addS a.1 b.1)
    have hat : mulS a.1 t.1 = mulS t.1 a.1 := congrArg Subtype.val (ha t)
    have hbt : mulS b.1 t.1 = mulS t.1 b.1 := congrArg Subtype.val (hb t)
    rw [addS_mulS, mulS_addS, hat, hbt]
  have hZ₀_neg : ∀ a ∈ Z₀, -a ∈ Z₀ := by
    intro a ha
    simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro t
    apply Subtype.ext
    change mulS (mulS negOneS a.1) t.1 = mulS t.1 (mulS negOneS a.1)
    have hneg_comm : ∀ s : Scalar X, mulS negOneS s = mulS s negOneS := by
      intro s
      have h1 : addS (mulS negOneS s) s = zeroS := addS_neg s
      have h2 : addS (mulS s negOneS) s = zeroS := by
        rw [addS_comm]
        calc addS s (mulS s negOneS)
            = addS (mulS s oneS) (mulS s negOneS) := by rw [mulS_one]
          _ = mulS s (addS oneS negOneS) := (mulS_addS s oneS negOneS).symm
          _ = zeroS := by
              have h0 : addS oneS negOneS = zeroS := Subtype.ext hneg1_add
              rw [h0, mulS_zero]
      have h3 : addS (mulS negOneS s) s = addS (mulS s negOneS) s := h1.trans h2.symm
      calc mulS negOneS s = addS (mulS negOneS s) zeroS := (addS_zero _).symm
        _ = addS (mulS negOneS s) (addS s (mulS negOneS s)) := by rw [addS_comm s, addS_neg]
        _ = addS (addS (mulS negOneS s) s) (mulS negOneS s) := (addS_assoc _ _ _).symm
        _ = addS (addS (mulS s negOneS) s) (mulS negOneS s) := by rw [h3]
        _ = addS (mulS s negOneS) (addS s (mulS negOneS s)) := addS_assoc _ _ _
        _ = addS (mulS s negOneS) zeroS := by rw [addS_comm s, addS_neg]
        _ = mulS s negOneS := addS_zero _
    have hat : mulS a.1 t.1 = mulS t.1 a.1 := congrArg Subtype.val (ha t)
    rw [mulS_assoc, hat, ← mulS_assoc, hneg_comm t.1, mulS_assoc]
  have hZ₀_mul : ∀ a ∈ Z₀, ∀ b ∈ Z₀, mulT a b ∈ Z₀ := by
    intro a ha b hb
    simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    intro t
    apply Subtype.ext
    change mulS (mulS a.1 b.1) t.1 = mulS t.1 (mulS a.1 b.1)
    have hat : mulS a.1 t.1 = mulS t.1 a.1 := congrArg Subtype.val (ha t)
    have hbt : mulS b.1 t.1 = mulS t.1 b.1 := congrArg Subtype.val (hb t)
    rw [mulS_assoc, hbt, ← mulS_assoc, hat, mulS_assoc]
  have hZ₀_inv : ∀ a ∈ Z₀, a ≠ 0 → ∃ b ∈ Z₀, mulT b a = oneT := by
    intro a ha ha0
    have ha0' : a.1.1 ≠ zeroScalar X := fun h => ha0 (Subtype.ext (Subtype.ext h))
    let b : S.carrier := ⟨⟨portionInv a.1.1, (a.1.2.inv hAffSp ha0').1⟩, S.inv_mem a.2 ha0'⟩
    have hba : mulT b a = oneT := Subtype.ext (Subtype.ext (portionMul_inv_self hAffSp a.1.2 ha0').2)
    have hab : mulT a b = oneT := Subtype.ext (Subtype.ext (portionMul_inv_self hAffSp a.1.2 ha0').1)
    refine ⟨b, ?_, hba⟩
    simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    intro t
    apply Subtype.ext
    have hab' : mulS a.1 b.1 = oneS := congrArg Subtype.val hab
    have hba' : mulS b.1 a.1 = oneS := congrArg Subtype.val hba
    have hat : mulS a.1 t.1 = mulS t.1 a.1 := congrArg Subtype.val (ha t)
    calc mulS b.1 t.1 = mulS b.1 (mulS t.1 oneS) := by rw [mulS_one]
      _ = mulS b.1 (mulS t.1 (mulS a.1 b.1)) := by rw [← hab']
      _ = mulS b.1 (mulS (mulS t.1 a.1) b.1) := by rw [mulS_assoc]
      _ = mulS b.1 (mulS (mulS a.1 t.1) b.1) := by rw [← hat]
      _ = mulS (mulS b.1 a.1) (mulS t.1 b.1) := by simp only [mulS_assoc]
      _ = mulS t.1 b.1 := by rw [hba', one_mulS]
  -- q₀ = |Z₀| ≥ 2
  let q₀ := Z₀.card
  have hq₀_ge2 : 2 ≤ q₀ := by
    have h01 : (0 : S.carrier) ≠ oneT := fun h =>
      zeroScalar_ne_oneScalar hAffSp (congrArg (fun u : S.carrier => u.1.1) h)
    have hsub : ({0, oneT} : Finset S.carrier) ⊆ Z₀ := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hZ₀_zero
      · exact hZ₀_one
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair h01] at h2
    exact h2
  -- Apply Part C.1 counting lemma to ⊤ and C₀(x) as AddSubgroups of S.carrier
  let W_C₀ : AddSubgroup S.carrier :=
    { carrier := { s | s.1 ∈ hC₀_sys.carrier }
      zero_mem' := hC₀_sys.zero_mem
      add_mem' := fun ha hb => hC₀_sys.add_mem ha hb
      neg_mem' := fun ha => hC₀_sys.neg_mem ha hneg1 }
  obtain ⟨n, hn⟩ := card_eq_pow_of_closed_add_mul mulT
    (fun a b c => Subtype.ext (mulS_assoc a.1 b.1 c.1))
    (fun a b c => Subtype.ext (mulS_addS a.1 b.1 c.1))
    (fun a b c => Subtype.ext (addS_mulS a.1 b.1 c.1))
    (fun a => Subtype.ext (mulS_zero a.1))
    oneT (fun a => Subtype.ext (one_mulS a.1))
    Z₀ hZ₀_zero hZ₀_one hZ₀_add hZ₀_neg hZ₀_mul hZ₀_inv ⊤ (fun _ _ _ _ => trivial)
  obtain ⟨d, hd⟩ := card_eq_pow_of_closed_add_mul mulT
    (fun a b c => Subtype.ext (mulS_assoc a.1 b.1 c.1))
    (fun a b c => Subtype.ext (mulS_addS a.1 b.1 c.1))
    (fun a b c => Subtype.ext (addS_mulS a.1 b.1 c.1))
    (fun a => Subtype.ext (mulS_zero a.1))
    oneT (fun a => Subtype.ext (one_mulS a.1))
    Z₀ hZ₀_zero hZ₀_one hZ₀_add hZ₀_neg hZ₀_mul hZ₀_inv W_C₀
    (fun z hz w hw => hC₀_sys.mul_mem ⟨z.2, congrArg Subtype.val ((Finset.mem_filter.mp hz).2 x.1)⟩ hw)
  have hcard_S : Nat.card S.carrier = q₀ ^ n := by
    have e : (⊤ : AddSubgroup S.carrier) ≃ S.carrier :=
      { toFun := Subtype.val, invFun := fun s => ⟨s, trivial⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [← Nat.card_congr e, hn]
  have hcard_C₀ : Nat.card W_C₀ = q₀ ^ d := hd
  have hcard_G : Nat.card G = q₀ ^ n - 1 := by
    haveI : Fintype G := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card, ← hcard_S, Nat.card_eq_fintype_card]
    have h1 : Fintype.card G = (Finset.univ.erase (0 : S.carrier)).card := by
      have e : G ≃ { s : S.carrier // s ≠ 0 } :=
        { toFun := fun g => ⟨g.1, fun h => g.2 (congrArg Subtype.val h)⟩
          invFun := fun s => ⟨s.1, fun h => s.2 (Subtype.ext h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_subtype]
      congr 1; ext s; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ (0 : S.carrier)), Finset.card_univ]
  have hcard_Cx : Nat.card Cx = q₀ ^ d - 1 := by
    haveI : Fintype W_C₀ := Fintype.ofFinite W_C₀
    haveI : Fintype Cx := Fintype.ofFinite Cx
    rw [Nat.card_eq_fintype_card, ← hcard_C₀, Nat.card_eq_fintype_card]
    have h1 : Fintype.card Cx = (Finset.univ.erase (0 : W_C₀)).card := by
      have e : Cx ≃ { s : W_C₀ // s ≠ 0 } :=
        { toFun := fun g =>
            ⟨⟨g.1.1, ⟨g.1.1.2, (congrArg (fun u : G => u.1.1) (Subgroup.mem_centralizer_iff.mp g.2 x rfl)).symm⟩⟩,
              fun h => g.1.2 (congrArg (fun u : W_C₀ => u.1.1) h)⟩
          invFun := fun s =>
            ⟨⟨s.1.1, fun h => s.2 (Subtype.ext (Subtype.ext h))⟩, by
              rw [Subgroup.mem_centralizer_iff]
              intro y hy
              rw [Set.mem_singleton_iff.mp hy]
              exact Subtype.ext (Subtype.ext s.1.2.2.symm)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_subtype]
      congr 1; ext s; simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ (0 : W_C₀)), Finset.card_univ]
  -- Deduce 1 ≤ d and 2 * d ≤ n from (q₀^d - 1) ∣ (q₀^n - 1) and |C₀| < |S|
  have hdn : d < n := by
    have hlt : q₀ ^ d < q₀ ^ n := by
      rw [← hcard_C₀, ← hcard_S]
      have e : W_C₀ ≃ hC₀_sys.carrier :=
        { toFun := fun w => ⟨w.1.1, w.2⟩
          invFun := fun w => ⟨⟨w.1, w.2.1⟩, w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e]
      exact hC₀_lt
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < q₀)).mp hlt
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at hcard_C₀
    have h01 : (0 : W_C₀) ≠ ⟨oneT, hC₀_sys.one_mem⟩ := fun h =>
      zeroScalar_ne_oneScalar hAffSp (congrArg (fun u : W_C₀ => u.1.1.1) h)
    haveI : Fintype W_C₀ := Fintype.ofFinite W_C₀
    rw [Nat.card_eq_fintype_card] at hcard_C₀
    have : 1 < Fintype.card W_C₀ := Fintype.one_lt_card_iff.mpr ⟨_, _, h01⟩
    omega
  have hdvd_G : q₀ ^ d - 1 ∣ q₀ ^ n - 1 := by
    rw [← hcard_Cx, ← hcard_G]
    exact Subgroup.card_subgroup_dvd_card Cx
  have h2d_le_n : 2 * d ≤ n := by
    have hq_pos : 1 ≤ q₀ ^ d := Nat.one_le_pow d q₀ (by omega)
    have hq_n_pos : 1 ≤ q₀ ^ n := Nat.one_le_pow n q₀ (by omega)
    have hsub_dvd : q₀ ^ d - 1 ∣ q₀ ^ d * (q₀ ^ (n - d) - 1) := by
      have heq : q₀ ^ d * (q₀ ^ (n - d) - 1) = (q₀ ^ n - 1) - (q₀ ^ d - 1) := by
        have h1 : q₀ ^ d * q₀ ^ (n - d) = q₀ ^ n := by rw [← pow_add, Nat.add_sub_of_le hdn.le]
        rw [Nat.mul_sub_left_distrib, mul_one, h1]
        omega
      rw [heq]
      exact Nat.dvd_sub hdvd_G (dvd_refl _)
    have hcop : Nat.Coprime (q₀ ^ d - 1) (q₀ ^ d) := by
      have : q₀ ^ d = (q₀ ^ d - 1) + 1 := (Nat.sub_add_cancel hq_pos).symm
      rw [this]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hdvd_rem : q₀ ^ d - 1 ∣ q₀ ^ (n - d) - 1 := hcop.dvd_of_dvd_mul_left hsub_dvd
    have hrem_pos : 0 < q₀ ^ (n - d) - 1 := by
      have : 1 < q₀ ^ (n - d) := one_lt_pow₀ (by omega) (by omega)
      omega
    have hle : q₀ ^ d - 1 ≤ q₀ ^ (n - d) - 1 := Nat.le_of_dvd hrem_pos hdvd_rem
    have hle' : q₀ ^ d ≤ q₀ ^ (n - d) := by omega
    have := (Nat.pow_le_pow_iff_right (by omega : 1 < q₀)).mp hle'
    omega
  -- Equip W_C₀ with CommRing + IsDomain so we can use card_roots_le_deg!
  letI : CommRing W_C₀ :=
    { (inferInstance : AddCommGroup W_C₀) with
      mul := fun a b => ⟨mulT a.1 b.1, hC₀_sys.mul_mem a.2 b.2⟩
      mul_assoc := fun a b c => Subtype.ext (Subtype.ext (mulS_assoc a.1.1 b.1.1 c.1.1))
      one := ⟨oneT, hC₀_sys.one_mem⟩
      one_mul := fun a => Subtype.ext (Subtype.ext (one_mulS a.1.1))
      mul_one := fun a => Subtype.ext (Subtype.ext (mulS_one a.1.1))
      left_distrib := fun a b c => Subtype.ext (Subtype.ext (mulS_addS a.1.1 b.1.1 c.1.1))
      right_distrib := fun a b c => Subtype.ext (Subtype.ext (addS_mulS a.1.1 b.1.1 c.1.1))
      zero_mul := fun a => Subtype.ext (Subtype.ext (zero_mulS a.1.1))
      mul_zero := fun a => Subtype.ext (Subtype.ext (mulS_zero a.1.1))
      mul_comm := fun a b => Subtype.ext (Subtype.ext (hC₀_comm a.1.1 a.2 b.1.1 b.2)) }
  haveI : Nontrivial W_C₀ :=
    ⟨⟨0, 1, fun h => zeroScalar_ne_oneScalar hAffSp (congrArg (fun u : W_C₀ => u.1.1.1) h)⟩⟩
  haveI : NoZeroDivisors W_C₀ :=
    ⟨fun {a b} hab => by
      rcases mulS_eq_zero a.1.1 b.1.1 (congrArg (fun u : W_C₀ => u.1.1) hab) with ha | hb
      · exact Or.inl (Subtype.ext (Subtype.ext ha))
      · exact Or.inr (Subtype.ext (Subtype.ext hb))⟩
  haveI : IsDomain W_C₀ := NoZeroDivisors.to_isDomain W_C₀
  -- Cx is abelian with all Sylows cyclic, hence cyclic! Pick a generator α ∈ Cx.
  have hCx_cyc : IsCyclic Cx := by
    apply isCyclic_of_comm_of_all_sylow_cyclic
    · intro a b
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      have ha : a.1.1.1 ∈ hC₀_sys.carrier :=
        ⟨a.1.1.2, (congrArg (fun u : G => u.1.1) (Subgroup.mem_centralizer_iff.mp a.2 x rfl)).symm⟩
      have hb : b.1.1.1 ∈ hC₀_sys.carrier :=
        ⟨b.1.1.2, (congrArg (fun u : G => u.1.1) (Subgroup.mem_centralizer_iff.mp b.2 x rfl)).symm⟩
      exact hC₀_comm _ ha _ hb
    · intro p _ P
      obtain ⟨S', hS'⟩ := (P.2.1.map Cx.subtype).exists_le_sylow
      haveI : IsCyclic S'.toSubgroup := hG_sylow p S'
      let f : P.toSubgroup →* S'.toSubgroup :=
        { toFun := fun y => ⟨y.1.1, hS' ⟨y.1, y.2, rfl⟩⟩
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      exact isCyclic_of_injective f (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (Subtype.val : S'.toSubgroup → G) h)))
  obtain ⟨αG, hαG⟩ := hCx_cyc
  let α : W_C₀ := ⟨αG.1.1, ⟨αG.1.1.2,
    (congrArg (fun u : G => u.1.1) (Subgroup.mem_centralizer_iff.mp αG.2 x rfl)).symm⟩⟩
  -- Pigeonhole on Z₀^{d+1} → W_C₀ gives a nonzero Z₀-linear dependence ∑_{i=0}^d c_i * α^i = 0
  haveI : Fintype W_C₀ := Fintype.ofFinite W_C₀
  let evalZ : (Fin (d + 1) → Z₀) → W_C₀ := fun f =>
    ∑ i : Fin (d + 1),
      (⟨(f i).1, ⟨(f i).1.2, congrArg Subtype.val ((Finset.mem_filter.mp (f i).2).2 x.1)⟩⟩ : W_C₀) * α ^ i.1
  have hcard_lt : Fintype.card W_C₀ < Fintype.card (Fin (d + 1) → Z₀) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← Nat.card_eq_fintype_card, hcard_C₀]
    exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self d)
  obtain ⟨f₁, f₂, hf_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt evalZ hcard_lt
  let c : Fin (d + 1) → W_C₀ := fun i =>
    (⟨(f₁ i).1, ⟨(f₁ i).1.2, congrArg Subtype.val ((Finset.mem_filter.mp (f₁ i).2).2 x.1)⟩⟩ : W_C₀) -
    (⟨(f₂ i).1, ⟨(f₂ i).1.2, congrArg Subtype.val ((Finset.mem_filter.mp (f₂ i).2).2 x.1)⟩⟩ : W_C₀)
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hf_ne
    funext i
    have hi := sub_eq_zero.mp (hall i)
    exact Subtype.ext (congrArg (fun u : W_C₀ => u.1) hi)
  have hc_root : ∑ i : Fin (d + 1), c i * α ^ i.1 = 0 := by
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hf_eq
  -- Conjugation by g ∈ G sends α to a root of c in W_C₀, and factors injectively through G ⧸ Cx
  let R : Finset W_C₀ := Finset.univ.filter (fun y : W_C₀ => ∑ i : Fin (d + 1), c i * y ^ i.1 = 0)
  have hR_card : R.card ≤ d := card_roots_le_deg d c hc_ne
  -- Map G ⧸ Cx → R via g ↦ g * α * g⁻¹
  have hconj_in_R : ∀ g : G,
      (⟨(g * αG.1 * g⁻¹).1,
        ⟨(g * αG.1 * g⁻¹).1.2,
          (congrArg (fun u : G => u.1.1)
            (Subgroup.mem_centralizer_iff.mp (hCx_norm.conj_mem αG.1 αG.2 g) x rfl)).symm⟩⟩ : W_C₀) ∈ R := by
    intro g
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    -- Conjugation by g fixes Z₀ and respects +, *, pow
    have hpow : ∀ k : ℕ,
        ((⟨(g * αG.1 * g⁻¹).1,
          ⟨(g * αG.1 * g⁻¹).1.2,
            (congrArg (fun u : G => u.1.1)
              (Subgroup.mem_centralizer_iff.mp (hCx_norm.conj_mem αG.1 αG.2 g) x rfl)).symm⟩⟩ : W_C₀) ^ k).1.1 =
        mulS g.1.1 (mulS (α ^ k).1.1 (g⁻¹).1.1) := by
      intro k
      induction k with
      | zero =>
        change oneS = mulS g.1.1 (mulS oneS (g⁻¹).1.1)
        rw [one_mulS]
        exact (congrArg (fun u : G => u.1.1) (mul_inv_cancel g)).symm
      | succ k ihk =>
        rw [pow_succ, pow_succ]
        change mulS _ (mulS (mulS g.1.1 αG.1.1.1) (g⁻¹).1.1) = _
        rw [ihk]
        have hgi : mulS (g⁻¹).1.1 g.1.1 = oneS := congrArg (fun u : G => u.1.1) (inv_mul_cancel g)
        calc mulS (mulS g.1.1 (mulS (α ^ k).1.1 (g⁻¹).1.1)) (mulS (mulS g.1.1 αG.1.1.1) (g⁻¹).1.1)
            = mulS g.1.1 (mulS (α ^ k).1.1 (mulS (mulS (g⁻¹).1.1 g.1.1) (mulS αG.1.1.1 (g⁻¹).1.1))) := by
              simp only [mulS_assoc]
          _ = mulS g.1.1 (mulS (mulS (α ^ k).1.1 αG.1.1.1) (g⁻¹).1.1) := by
              rw [hgi, one_mulS, mulS_assoc]
    have hterm : ∀ i : Fin (d + 1),
        (c i * (⟨(g * αG.1 * g⁻¹).1,
          ⟨(g * αG.1 * g⁻¹).1.2,
            (congrArg (fun u : G => u.1.1)
              (Subgroup.mem_centralizer_iff.mp (hCx_norm.conj_mem αG.1 αG.2 g) x rfl)).symm⟩⟩ : W_C₀) ^ i.1).1.1 =
        mulS g.1.1 (mulS (c i * α ^ i.1).1.1 (g⁻¹).1.1) := by
      intro i
      have hci_Z : (c i).1 ∈ Z₀ :=
        hZ₀_add _ (f₁ i).2 _ (hZ₀_neg _ (f₂ i).2)
      have hci_comm : mulS g.1.1 (c i).1.1 = mulS (c i).1.1 g.1.1 :=
        congrArg Subtype.val ((Finset.mem_filter.mp hci_Z).2 g.1).symm
      change mulS (c i).1.1 _ = _
      rw [hpow i.1, ← mulS_assoc, ← hci_comm, mulS_assoc]
      exact congrArg (mulS g.1.1) (mulS_assoc (c i).1.1 (α ^ i.1).1.1 (g⁻¹).1.1).symm
    apply Subtype.ext; apply Subtype.ext
    -- Easier: prove conjugation preserves sums directly by induction on Finset
    have hconj_sum : ∀ (s : Finset (Fin (d + 1))) (F : Fin (d + 1) → W_C₀) (F' : Fin (d + 1) → W_C₀),
        (∀ i ∈ s, (F' i).1.1 = mulS g.1.1 (mulS (F i).1.1 (g⁻¹).1.1)) →
        (∑ i ∈ s, F' i).1.1 = mulS g.1.1 (mulS (∑ i ∈ s, F i).1.1 (g⁻¹).1.1) := by
      intro s F F' hF
      induction s using Finset.induction_on with
      | empty =>
        change zeroS = mulS g.1.1 (mulS zeroS (g⁻¹).1.1)
        rw [zero_mulS, mulS_zero]
      | @insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change addS (F' a).1.1 (∑ i ∈ s, F' i).1.1 =
          mulS g.1.1 (mulS (addS (F a).1.1 (∑ i ∈ s, F i).1.1) (g⁻¹).1.1)
        rw [hF a (Finset.mem_insert_self a s),
          ihs (fun i hi => hF i (Finset.mem_insert_of_mem hi)),
          addS_mulS, mulS_addS]
    rw [hconj_sum Finset.univ (fun i => c i * α ^ i.1) _ (fun i _ => hterm i),
      hc_root]
    change mulS g.1.1 (mulS zeroS (g⁻¹).1.1) = zeroS
    rw [zero_mulS, mulS_zero]
  -- Define the injective map G ⧸ Cx → R
  let φ : G ⧸ Cx → R := Quotient.lift
    (fun g => ⟨⟨(g * αG.1 * g⁻¹).1,
      ⟨(g * αG.1 * g⁻¹).1.2,
        (congrArg (fun u : G => u.1.1)
          (Subgroup.mem_centralizer_iff.mp (hCx_norm.conj_mem αG.1 αG.2 g) x rfl)).symm⟩⟩,
      hconj_in_R g⟩)
    (fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ Cx := (QuotientGroup.leftRel_apply).mp hrel
      -- Since Cx is abelian and αG ∈ Cx, g₁⁻¹ * g₂ commutes with αG
      have hcomm_α : (g₁⁻¹ * g₂) * αG.1 = αG.1 * (g₁⁻¹ * g₂) := by
        have h1 : (⟨g₁⁻¹ * g₂, hmem⟩ : Cx) * αG = αG * ⟨g₁⁻¹ * g₂, hmem⟩ := by
          obtain ⟨m, hm⟩ := hαG ⟨g₁⁻¹ * g₂, hmem⟩
          rw [← hm, ← zpow_add_one, add_comm, zpow_one_add]
        exact congrArg Subtype.val h1
      apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
      have heq : g₁ * αG.1 * g₁⁻¹ = g₂ * αG.1 * g₂⁻¹ := by
        calc g₁ * αG.1 * g₁⁻¹ = g₁ * ((g₁⁻¹ * g₂) * αG.1 * (g₁⁻¹ * g₂)⁻¹) * g₁⁻¹ := by
              rw [hcomm_α, mul_inv_cancel_right]
          _ = g₂ * αG.1 * g₂⁻¹ := by group
      exact congrArg (fun u : G => u.1.1) heq)
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hq
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have heq : g₁ * αG.1 * g₁⁻¹ = g₂ * αG.1 * g₂⁻¹ :=
      Subtype.ext (Subtype.ext (congrArg (fun r : R => r.1.1.1) hq))
    have hcomm_α : (g₁⁻¹ * g₂) * αG.1 = αG.1 * (g₁⁻¹ * g₂) := by
      have h1 : (g₁⁻¹ * g₂) * αG.1 * (g₁⁻¹ * g₂)⁻¹ = αG.1 := by
        calc (g₁⁻¹ * g₂) * αG.1 * (g₁⁻¹ * g₂)⁻¹ = g₁⁻¹ * (g₂ * αG.1 * g₂⁻¹) * g₁ := by group
          _ = g₁⁻¹ * (g₁ * αG.1 * g₁⁻¹) * g₁ := by rw [← heq]
          _ = αG.1 := by group
      exact eq_mul_of_mul_inv_eq h1
    -- Since αG generates Cx and x ∈ Cx, g₁⁻¹ * g₂ commutes with x, so g₁⁻¹ * g₂ ∈ Cx!
    have hx_in_Cx : x ∈ Cx := by
      rw [Subgroup.mem_centralizer_iff]; intro y hy; rw [Set.mem_singleton_iff.mp hy]
    obtain ⟨m, hm⟩ := hαG ⟨x, hx_in_Cx⟩
    have hx_eq : x = αG.1 ^ m := (congrArg Subtype.val hm).symm
    have hmem_Cx : g₁⁻¹ * g₂ ∈ Cx := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, hx_eq]
      exact (Commute.zpow_left hcomm_α.symm m).eq
    exact Quotient.sound ((QuotientGroup.leftRel_apply).mpr hmem_Cx)
  -- Card bound: |G ⧸ Cx| ≤ |R| ≤ d
  have hidx_le_d : Nat.card (G ⧸ Cx) ≤ d := by
    haveI : Fintype (G ⧸ Cx) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_trans (Fintype.card_le_of_injective φ hφ_inj) (by simpa using hR_card)
  -- Final arithmetic contradiction: |G ⧸ Cx| * (q₀^d - 1) = q₀^n - 1 ≥ (q₀^d + 1) * (q₀^d - 1)
  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Cx
  rw [hcard_G, hcard_Cx] at hmul
  have hq_d_ge2 : 2 ≤ q₀ ^ d := by
    calc 2 ≤ q₀ := hq₀_ge2
      _ = q₀ ^ 1 := (pow_one q₀).symm
      _ ≤ q₀ ^ d := Nat.pow_le_pow_right (by omega) hd_pos
  have h2d_pow : q₀ ^ (2 * d) ≤ q₀ ^ n := Nat.pow_le_pow_right (by omega) h2d_le_n
  have hprod_ge : (q₀ ^ d + 1) * (q₀ ^ d - 1) ≤ q₀ ^ n - 1 := by
    have hsq : (q₀ ^ d + 1) * (q₀ ^ d - 1) = q₀ ^ (2 * d) - 1 := by
      zify [Nat.one_le_pow d q₀ (by omega), Nat.one_le_pow (2 * d) q₀ (by omega)]
      rw [two_mul, pow_add]
      ring
    rw [hsq]
    omega
  have hidx_ge : q₀ ^ d + 1 ≤ Nat.card (G ⧸ Cx) := by
    rw [hmul] at hprod_ge
    exact Nat.le_of_mul_le_mul_right hprod_ge (by omega)
  have hd_lt_pow : d < q₀ ^ d :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq₀_ge2 d)
  omega

end PartC2_WedderburnFinish

end Liner
