import LeanGeom.Liner.InvolutiveRings.Classification

/-!
# The Skornyakov–Bruck–Kleinfeld Theorem (§31.7)

This file formalizes Theorem 31.7.1 (Skornyakov 1950; Bruck–Kleinfeld 1951): every
non-associative alternative division ring `R` admits a central involution turning `R` into an
octonion algebra with real axis `ℝ(R) = Z(R) = N(R)`. As an immediate consequence, `R` is
8-dimensional over its centre `Z(R)` (Corollary 31.7.9).

## Main Results
- `Liner.NARing.skornyakov_bruck_kleinfeld` (Thm 31.7.1)
- `Liner.NARing.nonassoc_alt_division_finrank_eight` (Cor 31.7.9)
-/

namespace Liner

namespace NARing

universe u

variable {R : Type u}

/-! ### Operators `A_{a,b}` and `B_{a,b}` and Claim 31.7.2 -/

/-- The associator operator `A_{a,b}(x) = [a, b, x]`. -/
private noncomputable def assocOp (A : NARing R) (a b x : R) : R := A.assoc a b x

/-- The complementary operator `B_{a,b}(x) = [a, b] · x - [a, b, x]`. -/
private noncomputable def compOp (A : NARing R) (a b x : R) : R :=
  A.sub (A.mul (A.comm a b) x) (A.assoc a b x)

/-- Claim 31.7.2 (1): `a · [a, b, x] = [a, b · a, x]`. -/
private lemma sbk_claim_2_1 {A : NARing R} (hAlt : A.IsAlt) (a b x : R) :
    A.mul a (A.assoc a b x) = A.assoc a (A.mul b a) x := by
  let := A.toAddCommGroup
  have hLB : A.IsLeftBol := hAlt.isLeftBol
  have h1 := hLB.mul_assoc_add a b x
  have h2 := hLB.assoc_add_swap_left a b x
  have hswap : A.assoc a b x = A.neg (A.assoc b a x) :=
    A.neg_unique ((A.add_comm _ _).trans h2)
  have hneg : A.assoc a (A.mul b a) x = A.neg (A.mul a (A.assoc b a x)) :=
    A.neg_unique h1
  rw [hswap, A.mul_neg, hneg]

/-- Claim 31.7.2 (2): `[a, b, x · y] = [a, b, x] · y + x · [a, b, y] - [[a, b], x, y]`. -/
private lemma sbk_claim_2_2 {A : NARing R} (hAlt : A.IsAlt) (a b x y : R) :
    A.assoc a b (A.mul x y) =
    A.sub (A.add (A.mul (A.assoc a b x) y) (A.mul x (A.assoc a b y)))
      (A.assoc (A.comm a b) x y) := by
  let := A.toAddCommGroup
  have h5 := NARing.IsLeftBol.assoc_mul_right hAlt.isLeftBol a b x y
  have h5' : ((A.assoc a b (A.mul x y) - A.mul (A.assoc a b x) y) - A.mul x (A.assoc a b y)) +
      A.assoc (A.comm a b) x y = 0 := h5
  calc A.assoc a b (A.mul x y)
      = (((A.assoc a b (A.mul x y) - A.mul (A.assoc a b x) y) - A.mul x (A.assoc a b y)) +
          A.assoc (A.comm a b) x y) +
        ((A.mul (A.assoc a b x) y + A.mul x (A.assoc a b y)) - A.assoc (A.comm a b) x y) := by
        abel
    _ = (A.mul (A.assoc a b x) y + A.mul x (A.assoc a b y)) - A.assoc (A.comm a b) x y := by
        rw [h5', _root_.zero_add]

/-- Claim 31.7.2 (3): `[a, b, [a, b, x]] = [a, b] · [a, b, x]`. -/
private lemma sbk_claim_2_3 {A : NARing R} (hAlt : A.IsAlt) (a b x : R) :
    A.assoc a b (A.assoc a b x) = A.mul (A.comm a b) (A.assoc a b x) :=
  (NARing.IsLeftBol.mikheev hAlt.isLeftBol a b x).1

/-- Claim 31.7.2 (4): `B_{a,b}(x · y) = B_{a,b}(x) · y - x · A_{a,b}(y)`. -/
private lemma sbk_claim_2_4 {A : NARing R} (hAlt : A.IsAlt) (a b x y : R) :
    A.compOp a b (A.mul x y) =
    A.sub (A.mul (A.compOp a b x) y) (A.mul x (A.assoc a b y)) := by
  let := A.toAddCommGroup
  simp only [compOp, sbk_claim_2_2 hAlt, A.sub_mul]
  rw [show A.assoc (A.comm a b) x y =
    A.sub (A.mul (A.mul (A.comm a b) x) y) (A.mul (A.comm a b) (A.mul x y)) from rfl]
  change A.mul (A.comm a b) (A.mul x y) -
      ((A.mul (A.assoc a b x) y + A.mul x (A.assoc a b y)) -
        (A.mul (A.mul (A.comm a b) x) y - A.mul (A.comm a b) (A.mul x y))) =
    (A.mul (A.mul (A.comm a b) x) y - A.mul (A.assoc a b x) y) - A.mul x (A.assoc a b y)
  abel

/-- Claim 31.7.2 (5): `[a, b · a] = [a, b] · a`. -/
private lemma sbk_claim_2_5 {A : NARing R} (hAlt : A.IsAlt) (a b : R) :
    A.comm a (A.mul b a) = A.mul (A.comm a b) a := by
  simp only [comm, A.sub_mul, ← hAlt.isFlexible a b]

/-! ### Claims 31.7.3–31.7.5: Nucleus equals centre -/

/-- Helper: in an alternative ring, `[x, y, z] = 0` for all `y, z` implies `x ∈ nucleus`. -/
private lemma mem_nucleus_of_assoc_left {A : NARing R} (hAlt : A.IsAlt) {a : R}
    (h : ∀ x y : R, A.assoc a x y = A.zero) : a ∈ A.nucleus := by
  intro x y
  refine ⟨h x y, ?_, ?_⟩
  · rw [hAlt.assoc_swap_left x a y, h x y]
    exact (A.neg_unique (A.add_zero A.zero)).symm
  · rw [hAlt.assoc_swap_right x y a, hAlt.assoc_swap_left x a y, h x y]
    let := A.toAddCommGroup
    exact neg_neg 0

/-- Claim 31.7.3: If `A_{a,b} = 0`, then `[a, b] = 0` or `a ∈ N(R)`. -/
private lemma sbk_claim_3 {A : NARing R} (hAlt : A.IsAlt) (hD : A.IsDivision) {a b : R}
    (h0 : ∀ x : R, A.assoc a b x = A.zero) :
    A.comm a b = A.zero ∨ a ∈ A.nucleus := by
  by_cases hcomm : A.comm a b = A.zero
  · exact Or.inl hcomm
  right
  have hcommN : A.comm a b ∈ A.nucleus := by
    apply mem_nucleus_of_assoc_left hAlt
    intro x y
    have h2 := sbk_claim_2_2 hAlt a b x y
    rw [h0 (A.mul x y), h0 x, h0 y, A.zero_mul, A.mul_zero, A.add_zero] at h2
    have h3 : A.neg (A.assoc (A.comm a b) x y) = A.zero := by
      simpa only [NARing.sub, A.zero_add] using h2.symm
    let := A.toAddCommGroup
    exact neg_eq_zero.mp h3
  have hba0 : ∀ x : R, A.assoc a (A.mul b a) x = A.zero := fun x => by
    rw [← sbk_claim_2_1 hAlt a b x, h0 x, A.mul_zero]
  have hbaN : A.comm a (A.mul b a) ∈ A.nucleus := by
    apply mem_nucleus_of_assoc_left hAlt
    intro x y
    have h2 := sbk_claim_2_2 hAlt a (A.mul b a) x y
    rw [hba0 (A.mul x y), hba0 x, hba0 y, A.zero_mul, A.mul_zero, A.add_zero] at h2
    have h3 : A.neg (A.assoc (A.comm a (A.mul b a)) x y) = A.zero := by
      simpa only [NARing.sub, A.zero_add] using h2.symm
    let := A.toAddCommGroup
    exact neg_eq_zero.mp h3
  have hNdiv := (hAlt.nucleus_and_centre_division hD).1
  have hcommN_ne : (⟨A.comm a b, hcommN⟩ : A.nucleus) ≠
      (A.subringNARing A.nucleus_isSubring).zero :=
    fun h => hcomm (congrArg Subtype.val h)
  obtain ⟨u, hu, _⟩ := (hNdiv ⟨A.comm a b, hcommN⟩ hcommN_ne
    (A.subringNARing A.nucleus_isSubring).one).2
  have hu_eq : A.mul u.1 (A.comm a b) = A.one := congrArg Subtype.val hu
  have ha_eq : a = A.mul u.1 (A.comm a (A.mul b a)) := by
    rw [sbk_claim_2_5 hAlt a b,
      ← (A.assoc_eq_zero_iff u.1 (A.comm a b) a).mp (u.2 (A.comm a b) a).1,
      hu_eq, A.one_mul]
  rw [ha_eq]
  exact A.nucleus_isSubring.2.2.2.2 _ u.2 _ hbaN

/-- Claim 31.7.4: In a non-associative alternative division ring, `N(R) = Z(R)`. -/
private lemma sbk_claim_4 {A : NARing R} (hAlt : A.IsAlt) (hD : A.IsDivision)
    (hNA : ¬ A.IsAssoc) : A.nucleus = A.centre := by
  refine Set.Subset.antisymm ?_ (fun _ h => h.1)
  intro b hb
  refine ⟨hb, fun a => ?_⟩
  have hba : A.comm b a = A.neg (A.comm a b) :=
    A.neg_unique ((A.add_comm _ _).trans (A.comm_add_comm b a))
  have h0 : A.comm a b = A.zero := by
    by_cases ha : a ∈ A.nucleus
    · obtain ⟨c, hc⟩ : ∃ c : R, c ∉ A.nucleus := by
        by_contra hall
        push Not at hall
        exact hNA (fun x y z => (A.assoc_eq_zero_iff x y z).mp (hall x y z).1)
      have hac : A.add a c ∉ A.nucleus := by
        intro hmem
        apply hc
        have hsub : c = A.sub (A.add a c) a := by
          let := A.toAddCommGroup
          change c = (a + c) - a; abel
        rw [hsub]
        exact A.nucleus_isSubring.2.2.2.1 _ hmem _ (A.nucleus_isSubring.2.2.1 _ ha)
      have h1 : A.comm (A.add a c) b = A.zero :=
        (sbk_claim_3 hAlt hD (fun x => (hb (A.add a c) x).2.1)).resolve_right hac
      have h2 : A.comm c b = A.zero :=
        (sbk_claim_3 hAlt hD (fun x => (hb c x).2.1)).resolve_right hc
      rw [A.comm_add_left, h2, A.add_zero] at h1
      exact h1
    · exact (sbk_claim_3 hAlt hD (fun x => (hb a x).2.1)).resolve_right ha
  rw [hba, h0]
  exact (A.neg_unique (A.add_zero A.zero)).symm

/-- Claim 31.7.5: In a non-associative alternative division ring, `A_{a,b} = 0 → [a, b] = 0`. -/
private lemma sbk_claim_5 {A : NARing R} (hAlt : A.IsAlt) (hD : A.IsDivision)
    (hNA : ¬ A.IsAssoc) {a b : R} (h0 : ∀ x : R, A.assoc a b x = A.zero) :
    A.comm a b = A.zero := by
  rcases sbk_claim_3 hAlt hD h0 with h | haN
  · exact h
  · rw [sbk_claim_4 hAlt hD hNA] at haN
    exact haN.2 b

/-! ### Claim 31.7.6: Eigenspace decomposition `R = A_{a,b} ⊕ B_{a,b}` -/

/-- Helper: `A_{a,b}` is additive. -/
private lemma assocOp_add (A : NARing R) (a b x y : R) :
    A.assoc a b (A.add x y) = A.add (A.assoc a b x) (A.assoc a b y) :=
  A.assoc_add_right a b x y

/-- Helper: `B_{a,b}` is additive. -/
private lemma compOp_add (A : NARing R) (a b x y : R) :
    A.compOp a b (A.add x y) = A.add (A.compOp a b x) (A.compOp a b y) := by
  let := A.toAddCommGroup
  simp only [compOp, A.left_distrib, A.assoc_add_right]
  change (A.mul (A.comm a b) x + A.mul (A.comm a b) y) -
      (A.assoc a b x + A.assoc a b y) =
    (A.mul (A.comm a b) x - A.assoc a b x) + (A.mul (A.comm a b) y - A.assoc a b y)
  abel

/-- Helper: `A_{a,b}(0) = 0` and `B_{a,b}(0) = 0`. -/
private lemma assocOp_zero (A : NARing R) (a b : R) : A.assoc a b A.zero = A.zero := by
  simp [NARing.assoc, A.mul_zero, A.sub_eq_zero]

private lemma compOp_zero (A : NARing R) (a b : R) : A.compOp a b A.zero = A.zero := by
  simp [compOp, A.mul_zero, assocOp_zero, A.sub_eq_zero]

/-- Helper: `A_{a,b}(x) = 0 → A_{a,b}(-x) = 0`. -/
private lemma assocOp_neg (A : NARing R) (a b x : R) :
    A.assoc a b (A.neg x) = A.neg (A.assoc a b x) :=
  A.neg_unique (by rw [← A.assoc_add_right, A.add_neg_cancel, assocOp_zero])

/-- Helper: `[a, b, [a, b]] = 0` by Artin's theorem. -/
private lemma assoc_comm_self {A : NARing R} (hAlt : A.IsAlt) (a b : R) :
    A.assoc a b (A.comm a b) = A.zero := by
  let G := A.nucleus ∪ {a, b}
  have hS := A.subringClosure_isSubring G
  have ha : a ∈ A.subringClosure G := A.subset_subringClosure G (Or.inr (Or.inl rfl))
  have hb : b ∈ A.subringClosure G := A.subset_subringClosure G (Or.inr (Or.inr rfl))
  have hc : A.comm a b ∈ A.subringClosure G :=
    hS.2.2.2.1 _ (hS.2.2.2.2 _ ha _ hb) _ (hS.2.2.1 _ (hS.2.2.2.2 _ hb _ ha))
  exact hAlt.subringClosure_nucleus_pair_assoc a b a ha b hb (A.comm a b) hc

/-- Claim 31.7.6 (1)–(9): Structure of `KerA = {x | [a,b,x] = 0}` and `KerB = {x | B_{a,b}(x) = 0}`
when `[a, b] ≠ 0`. -/
private lemma sbk_claim_6 {A : NARing R} (hAlt : A.IsAlt) (hD : A.IsDivision)
    (hNA : ¬ A.IsAssoc) {a b : R} (hab : A.comm a b ≠ A.zero) :
    let KerA : Set R := {x | A.assoc a b x = A.zero}
    let KerB : Set R := {x | A.compOp a b x = A.zero}
    -- (1) Direct sum R = KerA ⊕ KerB
    (∀ x : R, ∃ u ∈ KerA, ∃ v ∈ KerB, x = A.add u v) ∧
    (∀ x : R, x ∈ KerA → x ∈ KerB → x = A.zero) ∧
    -- (2)-(3) Ranges and non-triviality
    (KerA = Set.range (A.compOp a b)) ∧
    (KerB = Set.range (A.assoc a b)) ∧
    (∃ v ∈ KerB, v ≠ A.zero) ∧
    -- (4) KerA is a division subring
    (∃ hKA : A.IsSubring KerA, (A.subringNARing hKA).IsDivision) ∧
    -- (5) KerB * KerA ⊆ KerB and KerA * KerB ⊆ KerB
    (∀ x ∈ KerB, ∀ y ∈ KerA, A.mul x y ∈ KerB) ∧
    (∀ x ∈ KerA, ∀ y ∈ KerB, A.mul x y ∈ KerB) ∧
    -- (6) KerB * KerB ⊆ KerA
    (∀ x ∈ KerB, ∀ y ∈ KerB, A.mul x y ∈ KerA) ∧
    -- (7) v * KerA = KerB for nonzero v ∈ KerB
    (∀ v ∈ KerB, v ≠ A.zero → ∀ x ∈ KerB, ∃ y ∈ KerA, x = A.mul v y) ∧
    -- (8) u ∈ N(KerA) and [u, v, KerA] = 0 → u ∈ N(R)
    (∀ (hKA : A.IsSubring KerA) (u : KerA) (v : R),
      u ∈ (A.subringNARing hKA).nucleus → v ∈ KerB → v ≠ A.zero →
      (∀ w ∈ KerA, A.assoc u.1 v w = A.zero) → u.1 ∈ A.nucleus) ∧
    -- (9) s ∈ KerB and s² ∈ N(KerA) → s² ∈ N(R)
    (∀ (hKA : A.IsSubring KerA) (s : R), s ∈ KerB → ∀ (hs2 : A.mul s s ∈ KerA),
      (⟨A.mul s s, hs2⟩ : KerA) ∈ (A.subringNARing hKA).nucleus → A.mul s s ∈ A.nucleus) := by
  intro KerA KerB
  let := A.toAddCommGroup
  have hInv : A.IsInvertible := (hAlt.division_tfae.out 1 3).mp hD
  have hLI := IsLeftBol.hasNoZeroDivisors_and_isLeftInversive hInv hAlt.isLeftBol
  have hRI := IsRightBol.hasNoZeroDivisors_and_isRightInversive hInv hAlt.isRightBol
  -- A_{a,b} commutes with l_{[a,b]}
  have hcomm_Al : ∀ y : R, A.assoc a b (A.mul (A.comm a b) y) =
      A.mul (A.comm a b) (A.assoc a b y) := by
    intro y
    rw [sbk_claim_2_2 hAlt a b (A.comm a b) y, assoc_comm_self hAlt a b, A.zero_mul, A.zero_add,
      NARing.IsLeftBol.assoc_self_left hAlt.isLeftBol (A.comm a b) y]
    exact sub_zero _
  -- Projection P x = l_{[a,b]}⁻¹ (A_{a,b}(x))
  let P : R → R := fun x => A.rLeftDiv hD hab (A.assoc a b x)
  have hP_mul : ∀ x : R, A.mul (A.comm a b) (P x) = A.assoc a b x :=
    fun x => A.mul_rLeftDiv hD hab (A.assoc a b x)
  have hAP : ∀ x : R, A.assoc a b (P x) = A.assoc a b x := by
    intro x
    have h1 : A.mul (A.comm a b) (A.assoc a b (P x)) = A.mul (A.comm a b) (A.assoc a b x) := by
      rw [← hcomm_Al (P x), hP_mul x, sbk_claim_2_3 hAlt a b x]
    have h0 : A.mul (A.comm a b) (A.sub (A.assoc a b (P x)) (A.assoc a b x)) = A.zero := by
      rw [A.mul_sub, h1, A.sub_eq_zero]
    exact A.sub_eq_zero.mp
      ((A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0).resolve_left hab)
  have hP_in_KerB : ∀ x : R, P x ∈ KerB := by
    intro x
    change A.sub (A.mul (A.comm a b) (P x)) (A.assoc a b (P x)) = A.zero
    rw [hP_mul x, hAP x, A.sub_eq_zero]
  have hsubP_in_KerA : ∀ x : R, A.sub x (P x) ∈ KerA := by
    intro x
    change A.assoc a b (A.sub x (P x)) = A.zero
    rw [NARing.sub, A.assoc_add_right, assocOp_neg, hAP x, A.add_neg_cancel]
  have hsum : ∀ x : R, ∃ u ∈ KerA, ∃ v ∈ KerB, x = A.add u v := fun x =>
    ⟨A.sub x (P x), hsubP_in_KerA x, P x, hP_in_KerB x, by change x = (x - P x) + P x; abel⟩
  have hdisj : ∀ x : R, x ∈ KerA → x ∈ KerB → x = A.zero := by
    intro x hxA hxB
    have h1 : A.mul (A.comm a b) x = A.zero := by
      have : A.sub (A.mul (A.comm a b) x) (A.assoc a b x) = A.zero := hxB
      rw [hxA] at this
      simpa only [NARing.sub, (A.neg_unique (A.add_zero A.zero)).symm, A.add_zero] using this
    exact (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h1).resolve_left hab
  have hKerA_eq : KerA = Set.range (A.compOp a b) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      refine ⟨A.rLeftDiv hD hab u, ?_⟩
      change A.sub (A.mul (A.comm a b) (A.rLeftDiv hD hab u))
        (A.assoc a b (A.rLeftDiv hD hab u)) = u
      rw [A.mul_rLeftDiv hD hab u]
      have h0 : A.mul (A.comm a b) (A.assoc a b (A.rLeftDiv hD hab u)) = A.zero := by
        rw [← hcomm_Al, A.mul_rLeftDiv hD hab u]; exact hu
      have h1 : A.assoc a b (A.rLeftDiv hD hab u) = A.zero :=
        (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0).resolve_left hab
      rw [h1]
      exact sub_zero u
    · rintro _ ⟨x, rfl⟩
      change A.assoc a b (A.sub (A.mul (A.comm a b) x) (A.assoc a b x)) = A.zero
      rw [NARing.sub, A.assoc_add_right, assocOp_neg, hcomm_Al x, sbk_claim_2_3 hAlt a b x,
        A.add_neg_cancel]
  have hKerB_eq : KerB = Set.range (A.assoc a b) := by
    refine Set.Subset.antisymm ?_ ?_
    · intro v hv
      refine ⟨A.rLeftDiv hD hab v, ?_⟩
      have h1 : A.mul (A.comm a b) (A.assoc a b (A.rLeftDiv hD hab v)) =
          A.mul (A.comm a b) v := by
        rw [← hcomm_Al, A.mul_rLeftDiv hD hab v]
        exact (A.sub_eq_zero.mp hv).symm
      have h0 : A.mul (A.comm a b) (A.sub (A.assoc a b (A.rLeftDiv hD hab v)) v) = A.zero := by
        rw [A.mul_sub, h1, A.sub_eq_zero]
      exact A.sub_eq_zero.mp
        ((A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0).resolve_left hab)
    · rintro _ ⟨x, rfl⟩
      change A.sub (A.mul (A.comm a b) (A.assoc a b x)) (A.assoc a b (A.assoc a b x)) = A.zero
      rw [sbk_claim_2_3 hAlt a b x, A.sub_eq_zero]
  have hKerB_ne : ∃ v ∈ KerB, v ≠ A.zero := by
    by_contra hall
    push Not at hall
    have h0 : ∀ x : R, A.assoc a b x = A.zero := fun x => hall _ (hKerB_eq.symm ▸ ⟨x, rfl⟩)
    exact hab (sbk_claim_5 hAlt hD hNA h0)
  -- (4) KerA is a division subring
  have hKA : A.IsSubring KerA := by
    refine ⟨assocOp_zero A a b, ?_, ?_, ?_, ?_⟩
    · change A.assoc a b A.one = A.zero
      simp [NARing.assoc, A.mul_one, A.sub_eq_zero]
    · intro x hx
      change A.assoc a b (A.neg x) = A.zero
      rw [assocOp_neg, hx]
      exact (A.neg_unique (A.add_zero A.zero)).symm
    · intro x hx y hy
      change A.assoc a b (A.add x y) = A.zero
      rw [A.assoc_add_right, hx, hy, A.add_zero]
    · intro z hz y hy
      obtain ⟨x, rfl⟩ : z ∈ Set.range (A.compOp a b) := hKerA_eq ▸ hz
      have h4 := sbk_claim_2_4 hAlt a b x y
      rw [hy, A.mul_zero] at h4
      have hmul : A.mul (A.compOp a b x) y = A.compOp a b (A.mul x y) := by
        have : A.compOp a b (A.mul x y) = A.mul (A.compOp a b x) y - 0 := h4
        simpa only [sub_zero] using this.symm
      rw [hmul]
      exact hKerA_eq.symm ▸ ⟨A.mul x y, rfl⟩
  have hKA_div : (A.subringNARing hKA).IsDivision := by
    have hKA_alt : (A.subringNARing hKA).IsAlt :=
      ⟨fun x y => Subtype.ext (hAlt.1 x.1 y.1), fun x y => Subtype.ext (hAlt.2 x.1 y.1)⟩
    have hKA_inv : (A.subringNARing hKA).IsInvertible := by
      intro x hx
      have hx0 : x.1 ≠ A.zero := fun h => hx (Subtype.ext h)
      obtain ⟨x', hxx', hx'x⟩ := hInv x.1 hx0
      have hx'_mem : x' ∈ KerA := by
        change A.assoc a b x' = A.zero
        have h1 := sbk_claim_2_2 hAlt a b x.1 x'
        rw [hxx', x.2, A.zero_mul, A.zero_add] at h1
        have h1_assoc : A.assoc a b A.one = A.zero := hKA.2.1
        have hcomm_assoc : A.assoc (A.comm a b) x.1 x' = A.zero := by
          rw [A.assoc_eq_zero_iff, hxx', A.mul_one, hRI.2 x.1 x' hxx' hx'x (A.comm a b)]
        rw [h1_assoc, hcomm_assoc] at h1
        have hmul0 : A.mul x.1 (A.assoc a b x') = A.zero := by
          simpa only [NARing.sub, (A.neg_unique (A.add_zero A.zero)).symm, A.add_zero] using h1.symm
        exact (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ hmul0).resolve_left hx0
      exact ⟨⟨x', hx'_mem⟩, Subtype.ext hxx', Subtype.ext hx'x⟩
    exact (hKA_alt.division_tfae.out 3 1).mp hKA_inv
  -- (5) KerB * KerA ⊆ KerB and KerA * KerB ⊆ KerB
  have hBA : ∀ x ∈ KerB, ∀ y ∈ KerA, A.mul x y ∈ KerB := by
    intro x hx y hy
    change A.compOp a b (A.mul x y) = A.zero
    rw [sbk_claim_2_4 hAlt a b x y, hx, hy, A.zero_mul, A.mul_zero, A.sub_eq_zero]
  have hAB : ∀ x ∈ KerA, ∀ y ∈ KerB, A.mul x y ∈ KerB := by
    -- Pass to the opposite ring A.op
    have hop_assoc : ∀ u v w : R, A.op.assoc u v w = A.assoc u v w := by
      intro u v w
      change A.sub (A.mul w (A.mul v u)) (A.mul (A.mul w v) u) =
        A.sub (A.mul (A.mul u v) w) (A.mul u (A.mul v w))
      have h1 := hAlt.assoc_swap_left u v w
      have h2 := hAlt.assoc_swap_right v u w
      have h3 := hAlt.assoc_swap_left v w u
      have h4 : A.assoc w v u = A.neg (A.assoc u v w) := by
        rw [hAlt.assoc_swap_left w v u, hAlt.assoc_swap_right v w u, hAlt.assoc_swap_left v u w]
        change -(-(-(A.assoc u v w))) = -(A.assoc u v w); abel
      have h5 : A.sub (A.mul w (A.mul v u)) (A.mul (A.mul w v) u) = A.neg (A.assoc w v u) := by
        simp only [NARing.assoc]
        change A.mul w (A.mul v u) - A.mul (A.mul w v) u =
          -(A.mul (A.mul w v) u - A.mul w (A.mul v u)); abel
      rw [h5, h4]; exact neg_neg _
    have hop_alt : A.op.IsAlt := ⟨fun u v => hAlt.2 v u, fun u v => hAlt.1 v u⟩
    have hop_div : A.op.IsDivision := fun u hu v => ⟨(hD u hu v).2, (hD u hu v).1⟩
    have hop_comm : A.op.comm a b = A.neg (A.comm a b) := by
      change A.sub (A.mul b a) (A.mul a b) = A.neg (A.sub (A.mul a b) (A.mul b a))
      change A.mul b a - A.mul a b = -(A.mul a b - A.mul b a); abel
    have hop_comp : ∀ u : R, A.op.compOp a b u = A.zero ↔ u ∈ KerB := by
      intro u
      have hrange : ∀ w : R, (∃ t : R, A.assoc a b t = w) ↔ A.op.compOp a b w = A.zero := by
        intro w
        constructor
        · rintro ⟨t, rfl⟩
          change A.sub (A.mul (A.assoc a b t) (A.op.comm a b))
            (A.op.assoc a b (A.assoc a b t)) = A.zero
          rw [hop_assoc]
          have hmik := (NARing.IsLeftBol.mikheev hop_alt.isLeftBol a b t).1
          rw [hop_assoc, hop_assoc] at hmik
          change A.sub (A.op.mul (A.op.comm a b) (A.assoc a b t))
            (A.assoc a b (A.assoc a b t)) = A.zero
          rw [← hmik, A.sub_eq_zero]
        · intro hw
          have hne_op : A.op.comm a b ≠ A.op.zero := by
            rw [hop_comm]; intro h; exact hab (neg_eq_zero.mp h)
          have hcomm_op : ∀ y : R, A.op.assoc a b (A.op.mul (A.op.comm a b) y) =
              A.op.mul (A.op.comm a b) (A.op.assoc a b y) := by
            intro y
            rw [sbk_claim_2_2 hop_alt a b (A.op.comm a b) y, assoc_comm_self hop_alt a b,
              A.op.zero_mul, A.op.zero_add,
              NARing.IsLeftBol.assoc_self_left hop_alt.isLeftBol (A.op.comm a b) y]
            exact sub_zero _
          refine ⟨A.op.rLeftDiv hop_div hne_op w, ?_⟩
          have h1 : A.op.mul (A.op.comm a b) (A.op.assoc a b (A.op.rLeftDiv hop_div hne_op w)) =
              A.op.mul (A.op.comm a b) w := by
            rw [← hcomm_op, A.op.mul_rLeftDiv hop_div hne_op w]
            exact (A.op.sub_eq_zero.mp hw).symm
          have h0 : A.op.mul (A.op.comm a b)
              (A.op.sub (A.op.assoc a b (A.op.rLeftDiv hop_div hne_op w)) w) = A.op.zero := by
            rw [A.op.mul_sub, h1, A.op.sub_eq_zero]
          have heq := A.op.sub_eq_zero.mp
            ((A.op.hasNoZeroDivisors_iff.mp hop_div.hasNoZeroDivisors _ _ h0).resolve_left hne_op)
          rwa [hop_assoc] at heq
      rw [← hrange u]
      rw [hKerB_eq]; rfl
    intro x hx y hy
    rw [← hop_comp]
    have h4 := sbk_claim_2_4 hop_alt a b y x
    rw [(hop_comp y).mpr hy, hop_assoc, hx] at h4
    change A.op.compOp a b (A.mul x y) =
      A.op.sub (A.op.mul A.op.zero x) (A.op.mul y A.op.zero) at h4
    rw [A.op.zero_mul, A.op.mul_zero, A.op.sub_eq_zero.mpr rfl] at h4
    exact h4
  -- (6) KerB * KerB ⊆ KerA
  have hBB : ∀ x ∈ KerB, ∀ z ∈ KerB, A.mul x z ∈ KerA := by
    intro x hx z hz
    obtain ⟨y, rfl⟩ : z ∈ Set.range (A.assoc a b) := hKerB_eq ▸ hz
    have h4 := sbk_claim_2_4 hAlt a b x y
    rw [hx, A.zero_mul] at h4
    have hmul : A.mul x (A.assoc a b y) = A.neg (A.compOp a b (A.mul x y)) := by
      have : A.compOp a b (A.mul x y) = 0 - A.mul x (A.assoc a b y) := h4
      have h' : A.compOp a b (A.mul x y) = -(A.mul x (A.assoc a b y)) := by
        simpa only [zero_sub] using this
      rw [h']
      exact (neg_neg _).symm
    rw [hmul]
    exact hKA.2.2.1 _ (hKerA_eq.symm ▸ ⟨A.mul x y, rfl⟩)
  -- (7) v * KerA = KerB for nonzero v ∈ KerB
  have h7 : ∀ v ∈ KerB, v ≠ A.zero → ∀ x ∈ KerB, ∃ y ∈ KerA, x = A.mul v y := by
    intro v hv hv0 x hx
    obtain ⟨y, hy, z, hz, hyz⟩ := hsum (A.rLeftDiv hD hv0 x)
    have hvzB : A.mul v z ∈ KerB := by
      have heq : A.mul v z = A.sub x (A.mul v y) := by
        have h1 : A.add (A.mul v y) (A.mul v z) = x := by
          rw [← A.left_distrib, ← hyz, A.mul_rLeftDiv hD hv0 x]
        calc A.mul v z = (A.mul v y + A.mul v z) - A.mul v y := by abel
          _ = x - A.mul v y := congrArg (· - A.mul v y) h1
      rw [heq]
      change A.compOp a b (A.sub x (A.mul v y)) = A.zero
      have hvy : A.mul v y ∈ KerB := hBA v hv y hy
      rw [NARing.sub, compOp_add, hx, A.zero_add]
      have hneg : A.compOp a b (A.neg (A.mul v y)) = A.neg (A.compOp a b (A.mul v y)) :=
        A.neg_unique (by rw [← compOp_add, A.add_neg_cancel, compOp_zero])
      rw [hneg, hvy]
      exact (A.neg_unique (A.add_zero A.zero)).symm
    have hvzA : A.mul v z ∈ KerA := hBB v hv z hz
    have hvz0 : A.mul v z = A.zero := hdisj _ hvzA hvzB
    refine ⟨y, hy, ?_⟩
    calc x = A.mul v (A.rLeftDiv hD hv0 x) := (A.mul_rLeftDiv hD hv0 x).symm
      _ = A.add (A.mul v y) (A.mul v z) := by rw [hyz, A.left_distrib]
      _ = A.mul v y := by rw [hvz0, A.add_zero]
  -- (8) u ∈ N(KerA) and [u, v, KerA] = 0 → u ∈ N(R)
  have h8 : ∀ (hKA' : A.IsSubring KerA) (u : KerA) (v : R),
      u ∈ (A.subringNARing hKA').nucleus → v ∈ KerB → v ≠ A.zero →
      (∀ w ∈ KerA, A.assoc u.1 v w = A.zero) → u.1 ∈ A.nucleus := by
    intro hKA' u v hu hv hv0 huv
    have hsub_all : ∀ p q : R, (∀ w ∈ KerA, A.assoc p q w = A.zero) →
        A.assoc p q v = A.zero → ∀ x : R, A.assoc p q x = A.zero := by
      intro p q hK hpqv x
      by_cases hpq : A.comm p q = A.zero
      · obtain ⟨xA, hxA, xB, hxB, rfl⟩ := hsum x
        obtain ⟨y, hy, rfl⟩ := h7 v hv hv0 xB hxB
        rw [A.assoc_add_right, hK xA hxA, A.zero_add, sbk_claim_2_2 hAlt p q v y,
          hpqv, hK y hy, A.zero_mul, A.mul_zero, A.add_zero, hpq]
        simp [NARing.assoc, A.zero_mul, A.sub_eq_zero.mpr rfl]
      · -- A_{p,q} = KerA_{p,q} is a subring containing KerA and v, hence KerA + v*KerA = R
        obtain ⟨xA, hxA, xB, hxB, rfl⟩ := hsum x
        obtain ⟨y, hy, rfl⟩ := h7 v hv hv0 xB hxB
        rw [A.assoc_add_right, hK xA hxA, A.zero_add]
        -- Since [p, q, v] = 0 and [p, q, y] = 0 and [p, q] ≠ 0, use KerA_{p,q} closure under mul
        have hP_mul' : ∀ t : R, A.mul (A.comm p q) (A.rLeftDiv hD hpq (A.assoc p q t)) =
            A.assoc p q t := fun t => A.mul_rLeftDiv hD hpq (A.assoc p q t)
        have hcomm_pq : ∀ t : R, A.assoc p q (A.mul (A.comm p q) t) =
            A.mul (A.comm p q) (A.assoc p q t) := by
          intro t
          rw [sbk_claim_2_2 hAlt p q (A.comm p q) t, assoc_comm_self hAlt p q, A.zero_mul,
            A.zero_add, NARing.IsLeftBol.assoc_self_left hAlt.isLeftBol (A.comm p q) t]
          exact sub_zero _
        have hv_rng : ∃ t : R, A.compOp p q t = v := by
          refine ⟨A.rLeftDiv hD hpq v, ?_⟩
          change A.sub (A.mul (A.comm p q) (A.rLeftDiv hD hpq v))
            (A.assoc p q (A.rLeftDiv hD hpq v)) = v
          rw [A.mul_rLeftDiv hD hpq v]
          have h0 : A.mul (A.comm p q) (A.assoc p q (A.rLeftDiv hD hpq v)) = A.zero := by
            rw [← hcomm_pq, A.mul_rLeftDiv hD hpq v]; exact hpqv
          have h1 := (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0).resolve_left hpq
          rw [h1]; exact sub_zero v
        obtain ⟨t, ht⟩ := hv_rng
        have h4 := sbk_claim_2_4 hAlt p q t y
        rw [ht, hK y hy, A.mul_zero] at h4
        have hmul : A.mul v y = A.compOp p q (A.mul t y) := by
          have : A.compOp p q (A.mul t y) = A.mul v y - 0 := h4
          simpa only [sub_zero] using this.symm
        rw [hmul]
        change A.assoc p q (A.sub (A.mul (A.comm p q) (A.mul t y))
          (A.assoc p q (A.mul t y))) = A.zero
        rw [NARing.sub, A.assoc_add_right, assocOp_neg, hcomm_pq, sbk_claim_2_3 hAlt p q,
          A.add_neg_cancel]
    have hu_KA_R : ∀ w ∈ KerA, ∀ x : R, A.assoc u.1 w x = A.zero := by
      intro w hw
      refine hsub_all u.1 w (fun y hy => ?_) ?_
      · exact (A.assoc_eq_zero_iff u.1 w y).mpr
          (congrArg Subtype.val
            (((A.subringNARing hKA').assoc_eq_zero_iff u ⟨w, hw⟩ ⟨y, hy⟩).mp
              (hu ⟨w, hw⟩ ⟨y, hy⟩).1))
      · rw [hAlt.assoc_swap_right u.1 w v, huv w hw]
        exact (A.neg_unique (A.add_zero A.zero)).symm
    have hu_R_KA : ∀ x : R, ∀ w ∈ KerA, A.assoc u.1 x w = A.zero := by
      intro x w hw
      rw [hAlt.assoc_swap_right u.1 x w, hu_KA_R w hw x]
      exact (A.neg_unique (A.add_zero A.zero)).symm
    apply mem_nucleus_of_assoc_left hAlt
    intro x y
    obtain ⟨xA, hxA, xB, hxB, rfl⟩ := hsum x
    rw [A.assoc_add_mid, hu_KA_R xA hxA y, A.zero_add]
    by_cases hxB0 : xB = A.zero
    · rw [hxB0]; simp [NARing.assoc, A.zero_mul, A.mul_zero, A.sub_eq_zero]
    · have hsub_all_xB : ∀ p q : R, (∀ w ∈ KerA, A.assoc p q w = A.zero) →
          A.assoc p q xB = A.zero → ∀ t : R, A.assoc p q t = A.zero := by
        intro p q hK hpqxB t
        obtain ⟨tA, htA, tB, htB, rfl⟩ := hsum t
        obtain ⟨y', hy', rfl⟩ := h7 xB hxB hxB0 tB htB
        rw [A.assoc_add_right, hK tA htA, A.zero_add]
        by_cases hpq : A.comm p q = A.zero
        · rw [sbk_claim_2_2 hAlt p q xB y', hpqxB, hK y' hy', A.zero_mul, A.mul_zero,
            A.add_zero, hpq]
          simp [NARing.assoc, A.zero_mul, A.sub_eq_zero.mpr rfl]
        · have hcomm_pq : ∀ s : R, A.assoc p q (A.mul (A.comm p q) s) =
              A.mul (A.comm p q) (A.assoc p q s) := by
            intro s
            rw [sbk_claim_2_2 hAlt p q (A.comm p q) s, assoc_comm_self hAlt p q, A.zero_mul,
              A.zero_add, NARing.IsLeftBol.assoc_self_left hAlt.isLeftBol (A.comm p q) s]
            exact sub_zero _
          have hxB_rng : ∃ s : R, A.compOp p q s = xB := by
            refine ⟨A.rLeftDiv hD hpq xB, ?_⟩
            change A.sub (A.mul (A.comm p q) (A.rLeftDiv hD hpq xB))
              (A.assoc p q (A.rLeftDiv hD hpq xB)) = xB
            rw [A.mul_rLeftDiv hD hpq xB]
            have h0 : A.mul (A.comm p q) (A.assoc p q (A.rLeftDiv hD hpq xB)) = A.zero := by
              rw [← hcomm_pq, A.mul_rLeftDiv hD hpq xB]; exact hpqxB
            have h1 := (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0).resolve_left hpq
            rw [h1]; exact sub_zero xB
          obtain ⟨s, hs⟩ := hxB_rng
          have h4 := sbk_claim_2_4 hAlt p q s y'
          rw [hs, hK y' hy', A.mul_zero] at h4
          have hmul : A.mul xB y' = A.compOp p q (A.mul s y') := by
            have : A.compOp p q (A.mul s y') = A.mul xB y' - 0 := h4
            simpa only [sub_zero] using this.symm
          rw [hmul]
          change A.assoc p q (A.sub (A.mul (A.comm p q) (A.mul s y'))
            (A.assoc p q (A.mul s y'))) = A.zero
          rw [NARing.sub, A.assoc_add_right, assocOp_neg, hcomm_pq, sbk_claim_2_3 hAlt p q,
            A.add_neg_cancel]
      exact hsub_all_xB u.1 xB (hu_R_KA xB)
        ((A.assoc_eq_zero_iff u.1 xB xB).mpr (hAlt.2 u.1 xB).symm) y
  -- (9) s ∈ KerB and s² ∈ N(KerA) → s² ∈ N(R)
  have h9 : ∀ (hKA' : A.IsSubring KerA) (s : R) (hs : s ∈ KerB) (hs2 : A.mul s s ∈ KerA),
      (⟨A.mul s s, hs2⟩ : KerA) ∈ (A.subringNARing hKA').nucleus → A.mul s s ∈ A.nucleus := by
    intro hKA' s hs hs2 hs2N
    by_cases hs0 : s = A.zero
    · rw [hs0, A.zero_mul]; exact A.zero_mem_nucleus
    · refine h8 hKA' ⟨A.mul s s, hs2⟩ s hs2N hs hs0 (fun w _ => ?_)
      let G := A.nucleus ∪ {s, w}
      have hS := A.subringClosure_isSubring G
      have hsG : s ∈ A.subringClosure G := A.subset_subringClosure G (Or.inr (Or.inl rfl))
      have hwG : w ∈ A.subringClosure G := A.subset_subringClosure G (Or.inr (Or.inr rfl))
      exact hAlt.subringClosure_nucleus_pair_assoc s w _ (hS.2.2.2.2 _ hsG _ hsG) _ hsG _ hwG
  exact ⟨hsum, hdisj, hKerA_eq, hKerB_eq, hKerB_ne, ⟨hKA, hKA_div⟩, hBA, hAB, hBB, h7, h8, h9⟩

/-! ### Claim 31.7.7 and Claim 31.7.8 -/

/-- Claim 31.7.7: In a non-associative alternative division ring, there exist `a, b` with
`[a, b] ∉ Z(R)`. -/
private lemma sbk_claim_7 {A : NARing R} (hAlt : A.IsAlt) (hD : A.IsDivision)
    (hNA : ¬ A.IsAssoc) : ∃ a b : R, A.comm a b ∉ A.centre := by
  have hNC : ¬ A.IsComm := fun hC => hNA (hC.isAssoc_of_isDivision hAlt hD)
  obtain ⟨p, q, hpq⟩ : ∃ p q : R, A.comm p q ≠ A.zero := by
    by_contra hall
    push Not at hall
    exact hNC (fun x y => (A.comm_eq_zero_iff x y).mp (hall x y))
  by_cases hmem : A.comm p q ∈ A.centre
  · refine ⟨p, A.mul q p, fun hmem2 => ?_⟩
    rw [sbk_claim_2_5 hAlt p q] at hmem2
    have hCdiv := (hAlt.nucleus_and_centre_division hD).2
    have hpq_ne : (⟨A.comm p q, hmem⟩ : A.centre) ≠
        (A.subringNARing A.centre_isSubring).zero :=
      fun h => hpq (congrArg Subtype.val h)
    obtain ⟨u, hu, _⟩ := (hCdiv ⟨A.comm p q, hmem⟩ hpq_ne
      (A.subringNARing A.centre_isSubring).one).2
    have hu_eq : A.mul u.1 (A.comm p q) = A.one := congrArg Subtype.val hu
    have hpC : p ∈ A.centre := by
      have hp_eq : p = A.mul u.1 (A.mul (A.comm p q) p) := by
        rw [← (A.assoc_eq_zero_iff u.1 (A.comm p q) p).mp (u.2.1 (A.comm p q) p).1,
          hu_eq, A.one_mul]
      rw [hp_eq]
      exact A.centre_isSubring.2.2.2.2 _ u.2 _ hmem2
    exact hpq (hpC.2 q)
  · exact ⟨p, q, hmem⟩

/-! ### Theorem 31.7.1: Skornyakov–Bruck–Kleinfeld -/

/-- Theorem 31.7.1 (Skornyakov 1950; Bruck–Kleinfeld 1951): Every non-associative alternative
division ring `R` admits a central involution turning `R` into an octonion algebra with real
axis `ℝ(R) = Z(R) = N(R)`. -/
theorem skornyakov_bruck_kleinfeld (A : NARing R) (hAlt : A.IsAlt) (hD : A.IsDivision)
    (hNA : ¬ A.IsAssoc) :
    ∃ I : InvolutiveRing R, I.toNARing = A ∧ I.IsOctonionAlgebra ∧
      I.realAxis = A.centre ∧ A.centre = A.nucleus := by
  let := A.toAddCommGroup
  have hN_eq_Z : A.nucleus = A.centre := sbk_claim_4 hAlt hD hNA
  obtain ⟨a, b, habZ⟩ := sbk_claim_7 hAlt hD hNA
  have hab : A.comm a b ≠ A.zero := fun h => habZ (h ▸ A.centre_isSubring.1)
  let KerA : Set R := {x | A.assoc a b x = A.zero}
  let KerB : Set R := {x | A.compOp a b x = A.zero}
  obtain ⟨hsum, hdisj, hKerA_eq, hKerB_eq, ⟨s, hsB, hs0⟩, ⟨hKA, hKA_div⟩,
    hBA, hAB, hBB, h7, h8, h9⟩ := sbk_claim_6 hAlt hD hNA hab
  let SA := A.subringNARing hKA
  have hSA_alt : SA.IsAlt :=
    ⟨fun x y => Subtype.ext (hAlt.1 x.1 y.1), fun x y => Subtype.ext (hAlt.2 x.1 y.1)⟩
  -- Claim 31.7.8: SA = KerA is associative
  have hSA_assoc : SA.IsAssoc := by
    by_contra hSA_NA
    have hcomm_mem : A.comm a b ∈ KerA := assoc_comm_self hAlt a b
    have hcomm_N : (⟨A.comm a b, hcomm_mem⟩ : KerA) ∈ SA.nucleus := by
      apply mem_nucleus_of_assoc_left hSA_alt
      intro x y
      rw [SA.assoc_eq_zero_iff]
      apply Subtype.ext
      have h2 := sbk_claim_2_2 hAlt a b x.1 y.1
      rw [(hKA.2.2.2.2 _ x.2 _ y.2), x.2, y.2, A.zero_mul, A.mul_zero, A.add_zero] at h2
      have h3 : A.neg (A.assoc (A.comm a b) x.1 y.1) = A.zero := by
        simpa only [NARing.sub, A.zero_add] using h2.symm
      exact (A.assoc_eq_zero_iff _ _ _).mp (neg_eq_zero.mp h3)
    have hcomm_Z : (⟨A.comm a b, hcomm_mem⟩ : KerA) ∈ SA.centre := by
      rwa [← sbk_claim_4 hSA_alt hKA_div hSA_NA]
    have hcomm_N_R : A.comm a b ∈ A.nucleus := by
      refine h8 hKA ⟨A.comm a b, hcomm_mem⟩ s hcomm_N hsB hs0 (fun w hw => ?_)
      have h4 := sbk_claim_2_4 hAlt a b w s
      have hwsB : A.mul w s ∈ KerB := hAB w hw s hsB
      have hBws : A.compOp a b (A.mul w s) = A.zero := hwsB
      have hBw : A.compOp a b w = A.mul (A.comm a b) w := by
        simp only [compOp, show A.assoc a b w = A.zero from hw]
        exact sub_zero (A.mul (A.comm a b) w)
      have hAs : A.assoc a b s = A.mul (A.comm a b) s := (A.sub_eq_zero.mp hsB).symm
      rw [hBws, hBw, hAs] at h4
      have hcw : A.mul (A.comm a b) w = A.mul w (A.comm a b) :=
        congrArg Subtype.val ((SA.comm_eq_zero_iff _ _).mp (hcomm_Z.2 ⟨w, hw⟩))
      rw [hcw] at h4
      have h5 : A.assoc w (A.comm a b) s = A.zero := h4.symm
      rw [hAlt.assoc_swap_left (A.comm a b) s w, hAlt.assoc_swap_right s (A.comm a b) w,
        hAlt.assoc_swap_left s w (A.comm a b), hAlt.assoc_swap_right w s (A.comm a b), h5]
      change -(-(-(-(0 : R)))) = 0; abel
    exact habZ (hN_eq_Z ▸ hcomm_N_R)
  -- s² ∈ Z(R)
  have hs2A : A.mul s s ∈ KerA := hBB s hsB s hsB
  have hs2N_KA : (⟨A.mul s s, hs2A⟩ : KerA) ∈ SA.nucleus :=
    fun x y => ⟨(SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
      (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
      (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _)⟩
  have hs2Z : A.mul s s ∈ A.centre := hN_eq_Z ▸ h9 hKA s hsB hs2A hs2N_KA
  have hs2_ne : A.mul s s ≠ A.zero := fun h =>
    (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors s s h).elim hs0 hs0
  have hCdiv := (hAlt.nucleus_and_centre_division hD).2
  have hs2Z_ne : (⟨A.mul s s, hs2Z⟩ : A.centre) ≠ (A.subringNARing A.centre_isSubring).zero :=
    fun h => hs2_ne (congrArg Subtype.val h)
  obtain ⟨zinv, hzinv, _⟩ := (hCdiv ⟨A.mul s s, hs2Z⟩ hs2Z_ne
    (A.subringNARing A.centre_isSubring).one).2
  have hzinv_eq : A.mul zinv.1 (A.mul s s) = A.one := congrArg Subtype.val hzinv
  have hzinv_eq' : A.mul (A.mul s s) zinv.1 = A.one := by
    rw [InvolutiveRing.centre_mul_comm A hs2Z zinv.1, hzinv_eq]
  -- s⁻¹ = z⁻¹ · s
  let sinv : R := A.mul zinv.1 s
  have hssinv : A.mul s sinv = A.one := by
    change A.mul s (A.mul zinv.1 s) = A.one
    rw [← InvolutiveRing.centre_mul_assoc_mid A zinv.2 s s,
      ← InvolutiveRing.centre_mul_comm A zinv.2 s,
      InvolutiveRing.centre_mul_assoc_left A zinv.2 s s, hzinv_eq]
  have hsinvs : A.mul sinv s = A.one := by
    change A.mul (A.mul zinv.1 s) s = A.one
    rw [InvolutiveRing.centre_mul_assoc_left A zinv.2 s s, hzinv_eq]
  -- Define j(x) = s · (x · s⁻¹) on R
  let j : R → R := fun x => A.mul s (A.mul x sinv)
  have hdiass : ∀ x : R,
      let S := A.subringClosure (A.nucleus ∪ {x, s})
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, A.mul (A.mul u v) w = A.mul u (A.mul v w) :=
    fun x u hu v hv w hw =>
      (A.assoc_eq_zero_iff u v w).mp (hAlt.subringClosure_nucleus_pair_assoc x s u hu v hv w hw)
  have hjs : ∀ x : R, A.mul (j x) s = A.mul s x := by
    intro x
    let S := A.subringClosure (A.nucleus ∪ {x, s})
    have hS := A.subringClosure_isSubring (A.nucleus ∪ {x, s})
    have hxS : x ∈ S := A.subset_subringClosure _ (Or.inr (Or.inl rfl))
    have hsS : s ∈ S := A.subset_subringClosure _ (Or.inr (Or.inr rfl))
    have hsinvS : sinv ∈ S :=
      hS.2.2.2.2 _ (A.subset_subringClosure _ (Or.inl zinv.2.1)) _ hsS
    calc A.mul (A.mul s (A.mul x sinv)) s
        = A.mul s (A.mul (A.mul x sinv) s) :=
          hdiass x s hsS _ (hS.2.2.2.2 _ hxS _ hsinvS) s hsS
      _ = A.mul s (A.mul x (A.mul sinv s)) := by rw [hdiass x x hxS sinv hsinvS s hsS]
      _ = A.mul s x := by rw [hsinvs, A.mul_one]
  have hsj : ∀ x : R, A.mul x s = A.mul s (j x) → False → True := fun _ _ _ => trivial
  have hjj_clean : ∀ x : R, j (j x) = x := by
    intro x
    let S := A.subringClosure (A.nucleus ∪ {x, s})
    have hS := A.subringClosure_isSubring (A.nucleus ∪ {x, s})
    have hxS : x ∈ S := A.subset_subringClosure _ (Or.inr (Or.inl rfl))
    have hsS : s ∈ S := A.subset_subringClosure _ (Or.inr (Or.inr rfl))
    have hsinvS : sinv ∈ S :=
      hS.2.2.2.2 _ (A.subset_subringClosure _ (Or.inl zinv.2.1)) _ hsS
    have hass := hdiass x
    have hsinv2 : A.mul sinv sinv = zinv.1 := by
      calc A.mul (A.mul zinv.1 s) (A.mul zinv.1 s)
          = A.mul zinv.1 (A.mul s (A.mul zinv.1 s)) :=
            InvolutiveRing.centre_mul_assoc_left A zinv.2 s _
        _ = A.mul zinv.1 (A.mul zinv.1 (A.mul s s)) := by
            rw [← InvolutiveRing.centre_mul_assoc_mid A zinv.2 s s,
              ← InvolutiveRing.centre_mul_comm A zinv.2 s,
              InvolutiveRing.centre_mul_assoc_left A zinv.2 s s]
        _ = zinv.1 := by rw [hzinv_eq, A.mul_one]
    calc j (j x) = A.mul s (A.mul (A.mul s (A.mul x sinv)) sinv) := rfl
      _ = A.mul s (A.mul s (A.mul (A.mul x sinv) sinv)) := by
          rw [hass s hsS _ (hS.2.2.2.2 _ hxS _ hsinvS) sinv hsinvS]
      _ = A.mul (A.mul s s) (A.mul (A.mul x sinv) sinv) :=
          (hass s hsS s hsS _ (hS.2.2.2.2 _ (hS.2.2.2.2 _ hxS _ hsinvS) _ hsinvS)).symm
      _ = A.mul (A.mul s s) (A.mul x (A.mul sinv sinv)) := by
          rw [hass x hxS sinv hsinvS sinv hsinvS]
      _ = A.mul (A.mul s s) (A.mul x zinv.1) := by rw [hsinv2]
      _ = A.mul (A.mul s s) (A.mul zinv.1 x) := by
          rw [InvolutiveRing.centre_mul_comm A zinv.2 x]
      _ = A.mul (A.mul (A.mul s s) zinv.1) x :=
          (InvolutiveRing.centre_mul_assoc_left A hs2Z zinv.1 x).symm
      _ = x := by rw [hzinv_eq', A.one_mul]
  -- Norm n(x) = x · j(x) ∈ Z(R) for x ∈ KerA
  have hj_norm_Z : ∀ x ∈ KerA, A.mul x (j x) ∈ A.centre := by
    intro x hx
    have hxsB : A.mul x s ∈ KerB := hAB x hx s hsB
    have hxs2A : A.mul (A.mul x s) (A.mul x s) ∈ KerA := hBB _ hxsB _ hxsB
    have hxs2N_KA : (⟨A.mul (A.mul x s) (A.mul x s), hxs2A⟩ : KerA) ∈ SA.nucleus :=
      fun u v => ⟨(SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
        (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
        (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _)⟩
    have hxs2Z : A.mul (A.mul x s) (A.mul x s) ∈ A.centre :=
      hN_eq_Z ▸ h9 hKA (A.mul x s) hxsB hxs2A hxs2N_KA
    let S := A.subringClosure (A.nucleus ∪ {x, s})
    have hS := A.subringClosure_isSubring (A.nucleus ∪ {x, s})
    have hxS : x ∈ S := A.subset_subringClosure _ (Or.inr (Or.inl rfl))
    have hsS : s ∈ S := A.subset_subringClosure _ (Or.inr (Or.inr rfl))
    have hzinvS : zinv.1 ∈ S := A.subset_subringClosure _ (Or.inl zinv.2.1)
    have hsinvS : sinv ∈ S := hS.2.2.2.2 _ hzinvS _ hsS
    have hass := hdiass x
    have heq : A.mul x (j x) = A.mul zinv.1 (A.mul (A.mul x s) (A.mul x s)) := by
      calc A.mul x (A.mul s (A.mul x (A.mul zinv.1 s)))
          = A.mul x (A.mul s (A.mul (A.mul x zinv.1) s)) := by
            rw [hass x hxS zinv.1 hzinvS s hsS]
        _ = A.mul x (A.mul s (A.mul (A.mul zinv.1 x) s)) := by
            rw [InvolutiveRing.centre_mul_comm A zinv.2 x]
        _ = A.mul x (A.mul s (A.mul zinv.1 (A.mul x s))) := by
            rw [InvolutiveRing.centre_mul_assoc_left A zinv.2 x s]
        _ = A.mul x (A.mul zinv.1 (A.mul s (A.mul x s))) := by
            rw [← InvolutiveRing.centre_mul_assoc_mid A zinv.2 s _,
              ← InvolutiveRing.centre_mul_comm A zinv.2 s,
              InvolutiveRing.centre_mul_assoc_left A zinv.2 s _]
        _ = A.mul zinv.1 (A.mul x (A.mul s (A.mul x s))) := by
            rw [← InvolutiveRing.centre_mul_assoc_mid A zinv.2 x _,
              ← InvolutiveRing.centre_mul_comm A zinv.2 x,
              InvolutiveRing.centre_mul_assoc_left A zinv.2 x _]
        _ = A.mul zinv.1 (A.mul (A.mul x s) (A.mul x s)) := by
            rw [hass x hxS s hsS _ (hS.2.2.2.2 _ hxS _ hsS)]
    rw [heq]
    exact A.centre_isSubring.2.2.2.2 _ zinv.2 _ hxs2Z
  -- Trace t(x) = x + j(x) ∈ Z(R) for x ∈ KerA
  have hj_add : ∀ x y : R, j (A.add x y) = A.add (j x) (j y) := fun x y => by
    simp only [j, A.right_distrib, A.left_distrib]
  have hj_one : j A.one = A.one := by simp only [j, A.one_mul, hssinv]
  have hj_trace_Z : ∀ x ∈ KerA, A.add x (j x) ∈ A.centre := by
    intro x hx
    have h1 : A.mul (A.add x A.one) (j (A.add x A.one)) =
        A.add (A.add (A.mul x (j x)) (A.add x (j x))) A.one := by
      rw [hj_add, hj_one, A.left_distrib, A.right_distrib, A.right_distrib,
        A.mul_one, A.one_mul, A.one_mul]
      change (A.mul x (j x) + j x) + (x + A.one) = (A.mul x (j x) + (x + j x)) + A.one
      abel
    have h2 : A.add x (j x) =
        A.sub (A.sub (A.mul (A.add x A.one) (j (A.add x A.one))) (A.mul x (j x))) A.one := by
      rw [h1]
      change x + j x = ((A.mul x (j x) + (x + j x)) + A.one - A.mul x (j x)) - A.one
      abel
    rw [h2]
    exact A.centre_isSubring.2.2.2.1 _
      (A.centre_isSubring.2.2.2.1 _ (hj_norm_Z _ (hKA.2.2.2.1 _ hx _ hKA.2.1)) _
        (A.centre_isSubring.2.2.1 _ (hj_norm_Z x hx))) _
      (A.centre_isSubring.2.2.1 _ A.centre_isSubring.2.1)
  -- j maps KerA into KerA
  have hj_mem_KerA : ∀ x ∈ KerA, j x ∈ KerA := by
    intro x hx
    have htx : A.add x (j x) ∈ A.centre := hj_trace_Z x hx
    have htxA : A.add x (j x) ∈ KerA := (htx.1 a b).2.2
    have heq : j x = A.sub (A.add x (j x)) x := by change j x = (x + j x) - x; abel
    rw [heq]
    exact hKA.2.2.2.1 _ htxA _ (hKA.2.2.1 _ hx)
  -- x · (s · y) = s · (j(x) · y) for x, y ∈ KerA
  have hxsy : ∀ x ∈ KerA, ∀ y ∈ KerA, A.mul x (A.mul s y) = A.mul s (A.mul (j x) y) := by
    intro x hx y hy
    have htx : A.add x (j x) ∈ A.centre := hj_trace_Z x hx
    have hass_sum : A.add (A.assoc x s y) (A.assoc (j x) s y) = A.zero := by
      rw [← A.assoc_add_left]; exact (htx.1 s y).1
    have hass_eq : A.assoc x s y = A.assoc s (j x) y := by
      rw [hAlt.assoc_swap_left s (j x) y]
      exact A.neg_unique ((A.add_comm _ _).trans hass_sum)
    have hxs : A.mul x s = A.mul s (j x) := by
      have h := hjs (j x)
      rwa [hjj_clean x] at h
    have h1 : A.sub (A.mul (A.mul x s) y) (A.mul x (A.mul s y)) =
        A.sub (A.mul (A.mul s (j x)) y) (A.mul s (A.mul (j x) y)) := hass_eq
    rw [hxs] at h1
    have h2 : A.neg (A.mul x (A.mul s y)) = A.neg (A.mul s (A.mul (j x) y)) :=
      A.add_left_cancel h1
    exact neg_injective h2
  -- j is a Jordan homomorphism on KerA: j(x · y · x) = j(x) · j(y) · j(x)
  have hj_jordan_clean : ∀ x ∈ KerA, ∀ y ∈ KerA,
      j (A.mul (A.mul x y) x) = A.mul (A.mul (j x) (j y)) (j x) := by
    intro x hx y hy
    have hmul_s : ∀ u : R, A.mul u s = A.mul s (j u) := fun u => by
      have h := hjs (j u); rwa [hjj_clean u] at h
    have h1 : A.mul s (j (A.mul (A.mul x y) x)) =
        A.mul s (A.mul (A.mul (j x) (j y)) (j x)) := by
      rw [← hmul_s]
      calc A.mul (A.mul (A.mul x y) x) s
          = A.mul (A.mul x (A.mul y x)) s := by rw [hAlt.isFlexible x y]
        _ = A.mul x (A.mul y (A.mul x s)) := (hAlt.isLeftBol x y s).symm
        _ = A.mul x (A.mul y (A.mul s (j x))) := by rw [hmul_s x]
        _ = A.mul x (A.mul s (A.mul (j y) (j x))) := by rw [hxsy y hy (j x) (hj_mem_KerA x hx)]
        _ = A.mul s (A.mul (j x) (A.mul (j y) (j x))) :=
            hxsy x hx _ (hKA.2.2.2.2 _ (hj_mem_KerA y hy) _ (hj_mem_KerA x hx))
        _ = A.mul s (A.mul (A.mul (j x) (j y)) (j x)) := by rw [← hAlt.isFlexible (j x) (j y)]
    have h0 : A.mul s (A.sub (j (A.mul (A.mul x y) x)) (A.mul (A.mul (j x) (j y)) (j x))) =
        A.zero := by rw [A.mul_sub, h1, A.sub_eq_zero]
    exact A.sub_eq_zero.mp
      ((A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0).resolve_left hs0)
  -- j is an anti-homomorphism on KerA: j(x · y) = j(y) · j(x)
  have hj_mul : ∀ x ∈ KerA, ∀ y ∈ KerA, j (A.mul x y) = A.mul (j y) (j x) := by
    intro x hx y hy
    let : DivisionRing KerA := SA.toDivisionRing hSA_assoc hKA_div
    let jA : KerA → KerA := fun u => ⟨j u.1, hj_mem_KerA u.1 u.2⟩
    have hjA_add : ∀ u v : KerA, jA (u + v) = jA u + jA v :=
      fun u v => Subtype.ext (hj_add u.1 v.1)
    have hjA_one : jA 1 = 1 := Subtype.ext hj_one
    have hjA_zero : jA 0 = 0 := Subtype.ext (by
      change A.mul s (A.mul A.zero sinv) = A.zero
      rw [A.zero_mul, A.mul_zero])
    have hjA_neg : ∀ u : KerA, jA (-u) = -jA u := fun u => by
      have h : jA u + jA (-u) = 0 := by rw [← hjA_add, _root_.add_neg_cancel, hjA_zero]
      exact eq_neg_of_add_eq_zero_right h
    have hjA_sub : ∀ u v : KerA, jA (u - v) = jA u - jA v := fun u v => by
      rw [sub_eq_add_neg, hjA_add, hjA_neg, ← sub_eq_add_neg]
    have hjA_jordan : ∀ u v : KerA, jA (u * v * u) = jA u * jA v * jA u :=
      fun u v => Subtype.ext (hj_jordan_clean u.1 u.2 v.1 v.2)
    -- Jordan polynomial p(u, v, w) = (w - u*v)*(w - v*u)
    have hp : ∀ u v w : KerA,
        (w - u * v) * (w - v * u) =
        w * 1 * w - (u + w) * v * (u + w) + u * v * u + w * v * w + u * (v * 1 * v) * u := by
      intro u v w; noncomm_ring
    let u : KerA := ⟨x, hx⟩
    let v : KerA := ⟨y, hy⟩
    have h0 : (jA (u * v) - jA u * jA v) * (jA (u * v) - jA v * jA u) = 0 := by
      rw [hp (jA u) (jA v) (jA (u * v))]
      have h1 : jA (u * v) * 1 * jA (u * v) - (jA u + jA (u * v)) * jA v * (jA u + jA (u * v)) +
            jA u * jA v * jA u + jA (u * v) * jA v * jA (u * v) +
            jA u * (jA v * 1 * jA v) * jA u =
          jA ((u * v) * 1 * (u * v) - (u + u * v) * v * (u + u * v) +
            u * v * u + (u * v) * v * (u * v) + u * (v * 1 * v) * u) := by
        simp only [hjA_add, hjA_sub, hjA_jordan, hjA_one]
      rw [h1, ← hp u v (u * v), sub_self, MulZeroClass.zero_mul, hjA_zero]
    rcases mul_eq_zero.mp h0 with h | h
    · have heq : j (A.mul x y) = A.mul (j x) (j y) := congrArg Subtype.val (_root_.sub_eq_zero.mp h)
      have hass0 : A.assoc x y s = A.zero := by
        have hmul_s : ∀ w : R, A.mul w s = A.mul s (j w) := fun w => by
          have h' := hjs (j w); rwa [hjj_clean w] at h'
        rw [A.assoc_eq_zero_iff, hmul_s (A.mul x y), heq,
          hmul_s y, hxsy x hx (j y) (hj_mem_KerA y hy)]
      have hall0 : ∀ t : R, A.assoc x y t = A.zero := by
        intro t
        obtain ⟨tA, htA, tB, htB, rfl⟩ := hsum t
        obtain ⟨w, hw, rfl⟩ := h7 s hsB hs0 tB htB
        rw [A.assoc_add_right,
          (A.assoc_eq_zero_iff x y tA).mpr
          (congrArg Subtype.val (hSA_assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨tA, htA⟩)),
          A.zero_add]
        by_cases hxy : A.comm x y = A.zero
        · rw [sbk_claim_2_2 hAlt x y s w, hass0,
            (A.assoc_eq_zero_iff x y w).mpr
            (congrArg Subtype.val (hSA_assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨w, hw⟩)),
            A.zero_mul, A.mul_zero, A.add_zero, hxy]
          simp [NARing.assoc, A.zero_mul, A.sub_eq_zero.mpr rfl]
        · have hcomm_xy : ∀ r : R, A.assoc x y (A.mul (A.comm x y) r) =
              A.mul (A.comm x y) (A.assoc x y r) := by
            intro r
            rw [sbk_claim_2_2 hAlt x y (A.comm x y) r, assoc_comm_self hAlt x y, A.zero_mul,
              A.zero_add, (A.assoc_eq_zero_iff (A.comm x y) (A.comm x y) r).mpr (hAlt.1 _ _)]
            exact sub_zero _
          have hs_rng : ∃ r : R, A.compOp x y r = s := by
            refine ⟨A.rLeftDiv hD hxy s, ?_⟩
            change A.sub (A.mul (A.comm x y) (A.rLeftDiv hD hxy s))
              (A.assoc x y (A.rLeftDiv hD hxy s)) = s
            rw [A.mul_rLeftDiv hD hxy s]
            have h0' : A.mul (A.comm x y) (A.assoc x y (A.rLeftDiv hD hxy s)) = A.zero := by
              rw [← hcomm_xy, A.mul_rLeftDiv hD hxy s]; exact hass0
            have h1' := (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors _ _ h0').resolve_left hxy
            rw [h1']; exact sub_zero s
          obtain ⟨r, hr⟩ := hs_rng
          have h4 := sbk_claim_2_4 hAlt x y r w
          rw [hr,
            (A.assoc_eq_zero_iff x y w).mpr (congrArg Subtype.val
            (hSA_assoc ⟨x, hx⟩ ⟨y, hy⟩ ⟨w, hw⟩)),
            A.mul_zero] at h4
          have hmul : A.mul s w = A.compOp x y (A.mul r w) := by
            have : A.compOp x y (A.mul r w) = A.mul s w - 0 := h4
            simpa only [sub_zero] using this.symm
          rw [hmul]
          change A.assoc x y (A.sub (A.mul (A.comm x y) (A.mul r w))
            (A.assoc x y (A.mul r w))) = A.zero
          rw [NARing.sub, A.assoc_add_right, assocOp_neg, hcomm_xy, sbk_claim_2_3 hAlt x y,
            A.add_neg_cancel]
      have hcomm0 : A.comm x y = A.zero := sbk_claim_5 hAlt hD hNA hall0
      have hxy_comm : A.mul x y = A.mul y x := (A.comm_eq_zero_iff x y).mp hcomm0
      -- Simpler: j(x) = t(x) - x and j(y) = t(y) - y with t(x), t(y) ∈ Z(R),
      -- so x*y = y*x → j(x)*j(y) = j(y)*j(x)!
      have hjx_eq : j x = A.sub (A.add x (j x)) x := by change j x = (x + j x) - x; abel
      have hjy_eq : j y = A.sub (A.add y (j y)) y := by change j y = (y + j y) - y; abel
      have htxZ := hj_trace_Z x hx
      have htyZ := hj_trace_Z y hy
      rw [heq, hjx_eq, hjy_eq, A.sub_mul, A.mul_sub, A.mul_sub, A.sub_mul, A.mul_sub, A.mul_sub,
        hxy_comm, InvolutiveRing.centre_mul_comm A htxZ (A.add y (j y)),
        InvolutiveRing.centre_mul_comm A htxZ y, InvolutiveRing.centre_mul_comm A htyZ x]
      change (A.mul (A.add y (j y)) (A.add x (j x)) - A.mul y (A.add x (j x))) -
          (A.mul x (A.add y (j y)) - A.mul y x) =
        (A.mul (A.add y (j y)) (A.add x (j x)) - A.mul x (A.add y (j y))) -
          (A.mul y (A.add x (j x)) - A.mul y x)
      abel
    · exact congrArg Subtype.val (_root_.sub_eq_zero.mp h)
  -- Build InvolutiveRing structure on KerA
  let IKerA : InvolutiveRing KerA :=
    { toNARing := SA
      inv := fun x => ⟨j x.1, hj_mem_KerA x.1 x.2⟩
      inv_add := fun x y => Subtype.ext (hj_add x.1 y.1)
      inv_mul := fun x y => Subtype.ext (hj_mul x.1 x.2 y.1 y.2)
      inv_inv := fun x => Subtype.ext (hjj_clean x.1)
      norm_mem_centre := fun x => by
        have hz := hj_norm_Z x.1 x.2
        refine ⟨fun u v => ⟨(SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
          (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
          (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _)⟩,
          fun u => (SA.comm_eq_zero_iff _ _).mpr
            (Subtype.ext (InvolutiveRing.centre_mul_comm A hz u.1))⟩
      trace_mem_centre := fun x => by
        have hz := hj_trace_Z x.1 x.2
        refine ⟨fun u v => ⟨(SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
          (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _),
          (SA.assoc_eq_zero_iff _ _ _).mpr (hSA_assoc _ _ _)⟩,
          fun u => (SA.comm_eq_zero_iff _ _).mpr
            (Subtype.ext (InvolutiveRing.centre_mul_comm A hz u.1))⟩ }
  -- Apply Proposition 31.3.8 (cd_embed_in_alt)
  have hconj : ∀ x : KerA, A.mul x.1 s = A.mul s (IKerA.inv x).1 := fun x => by
    have h := hjs (j x.1); rwa [hjj_clean x.1] at h
  have hdisj_cd : ∀ x y : KerA, A.add x.1 (A.mul s y.1) = A.zero → x.1 = A.zero ∧ y.1 = A.zero := by
    intro x y hxy
    have hsyB : A.mul s y.1 ∈ KerB := hBA s hsB y.1 y.2
    have hxB : x.1 ∈ KerB := by
      have heq : x.1 = A.neg (A.mul s y.1) := A.neg_unique ((A.add_comm _ _).trans hxy)
      rw [heq]
      change A.compOp a b (A.neg (A.mul s y.1)) = A.zero
      have hneg : A.compOp a b (A.neg (A.mul s y.1)) = A.neg (A.compOp a b (A.mul s y.1)) :=
        A.neg_unique (by rw [← compOp_add, A.add_neg_cancel, compOp_zero])
      rw [hneg, hsyB]
      exact (A.neg_unique (A.add_zero A.zero)).symm
    have hx0 : x.1 = A.zero := hdisj x.1 x.2 hxB
    rw [hx0, A.zero_add] at hxy
    exact ⟨hx0, (A.hasNoZeroDivisors_iff.mp hD.hasNoZeroDivisors s y.1 hxy).resolve_left hs0⟩
  obtain ⟨hzR, _, _, _, hSR, F, hF_add, hF_mul, hF_apply⟩ :=
    InvolutiveRing.cd_embed_in_alt A hAlt hKA IKerA rfl ⟨sinv, hssinv, hsinvs⟩ hs2A hs2N_KA
      hconj hdisj_cd
  -- Show SR = Set.univ (since R = KerA + KerB = KerA + s * KerA)
  have hSR_univ : ∀ w : R, w ∈ {w | ∃ x y : KerA, w = A.add x.1 (A.mul s y.1)} := by
    intro w
    obtain ⟨u, hu, v, hv, rfl⟩ := hsum w
    obtain ⟨y, hy, rfl⟩ := h7 s hsB hs0 v hv
    exact ⟨⟨u, hu⟩, ⟨y, hy⟩, rfl⟩
  let G : (KerA × KerA) ≃ R := F.trans
    { toFun := Subtype.val
      invFun := fun w => ⟨w, hSR_univ w⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hG_add : ∀ p q, G ((IKerA.cd ⟨A.mul s s, hs2A⟩ hzR).add p q) = A.add (G p) (G q) :=
    fun p q => congrArg Subtype.val (hF_add p q)
  have hG_mul : ∀ p q, G ((IKerA.cd ⟨A.mul s s, hs2A⟩ hzR).mul p q) = A.mul (G p) (G q) :=
    fun p q => congrArg Subtype.val (hF_mul p q)
  -- Transport central involution from CD(KerA, s²) to A via G
  let ICD := IKerA.cd ⟨A.mul s s, hs2A⟩ hzR
  let invR : R → R := fun x => G (ICD.inv (G.symm x))
  have hG_symm_add : ∀ x y : R, G.symm (A.add x y) = ICD.add (G.symm x) (G.symm y) :=
    fun x y => G.injective
    (by rw [G.apply_symm_apply, hG_add, G.apply_symm_apply, G.apply_symm_apply])
  have hG_symm_mul : ∀ x y : R, G.symm (A.mul x y) = ICD.mul (G.symm x) (G.symm y) :=
    fun x y => G.injective
    (by rw [G.apply_symm_apply, hG_mul, G.apply_symm_apply, G.apply_symm_apply])
  have hG_centre : ∀ p : KerA × KerA, p ∈ ICD.toNARing.centre → G p ∈ A.centre := by
    intro p hp
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · refine ⟨(A.assoc_eq_zero_iff _ _ _).mpr ?_,
        (A.assoc_eq_zero_iff _ _ _).mpr ?_,
        (A.assoc_eq_zero_iff _ _ _).mpr ?_⟩
      · have := (ICD.toNARing.assoc_eq_zero_iff p (G.symm x) (G.symm y)).mp (hp.1 _ _).1
        have h := congrArg G this
        rw [hG_mul, hG_mul, hG_mul, hG_mul, G.apply_symm_apply, G.apply_symm_apply] at h
        exact h
      · have := (ICD.toNARing.assoc_eq_zero_iff (G.symm x) p (G.symm y)).mp (hp.1 _ _).2.1
        have h := congrArg G this
        rw [hG_mul, hG_mul, hG_mul, hG_mul, G.apply_symm_apply, G.apply_symm_apply] at h
        exact h
      · have := (ICD.toNARing.assoc_eq_zero_iff (G.symm x) (G.symm y) p).mp (hp.1 _ _).2.2
        have h := congrArg G this
        rw [hG_mul, hG_mul, hG_mul, hG_mul, G.apply_symm_apply, G.apply_symm_apply] at h
        exact h
    · rw [A.comm_eq_zero_iff]
      have := (ICD.toNARing.comm_eq_zero_iff p (G.symm x)).mp (hp.2 _)
      have h := congrArg G this
      rw [hG_mul, hG_mul, G.apply_symm_apply] at h
      exact h
  let I : InvolutiveRing R :=
    { toNARing := A
      inv := invR
      inv_add := fun x y => by
        dsimp only [invR]
        rw [hG_symm_add, ICD.inv_add, hG_add]
      inv_mul := fun x y => by
        dsimp only [invR]
        rw [hG_symm_mul, ICD.inv_mul, hG_mul]
      inv_inv := fun x => by simp only [invR, G.symm_apply_apply, ICD.inv_inv, G.apply_symm_apply]
      norm_mem_centre := fun x => by
        have h : A.mul x (invR x) = G (ICD.norm (G.symm x)) := by
          dsimp only [invR, InvolutiveRing.norm]
          rw [hG_mul, G.apply_symm_apply]
        rw [h]
        exact hG_centre _ (ICD.norm_mem_centre (G.symm x))
      trace_mem_centre := fun x => by
        have h : A.add x (invR x) = G (ICD.trace (G.symm x)) := by
          dsimp only [invR, InvolutiveRing.trace]
          rw [hG_add, G.apply_symm_apply]
        rw [h]
        exact hG_centre _ (ICD.trace_mem_centre (G.symm x)) }
  have hreal_eq : I.realAxis = A.centre := by
    refine Set.Subset.antisymm (fun _ h => h.1) (fun z hz => ⟨hz, ?_⟩)
    have hzK : z ∈ KerA := (hz.1 a b).2.2
    have hGz : G (⟨z, hzK⟩, IKerA.zero) = z := by
      change (F (⟨z, hzK⟩, IKerA.zero)).1 = z
      rw [hF_apply]
      change A.add z (A.mul s A.zero) = z
      rw [A.mul_zero, A.add_zero]
    have hGsymm_z : G.symm z = (⟨z, hzK⟩, IKerA.zero) :=
      G.injective (by rw [G.apply_symm_apply, hGz])
    have hjz : j z = z := by
      change A.mul s (A.mul z sinv) = z
      rw [InvolutiveRing.centre_mul_comm A hz sinv,
        ← InvolutiveRing.centre_mul_assoc_right A hz s sinv, hssinv, A.one_mul]
    change G (ICD.inv (G.symm z)) = z
    rw [hGsymm_z]
    have hinv0 : ICD.inv (⟨z, hzK⟩, IKerA.zero) = (⟨z, hzK⟩, IKerA.zero) :=
      Prod.ext (Subtype.ext hjz) (IKerA.toNARing.neg_unique (IKerA.add_zero IKerA.zero)).symm
    rw [hinv0, hGz]
  exact ⟨I, rfl, ⟨hD, hNA, hAlt⟩, hreal_eq, hN_eq_Z.symm⟩

/-- Corollary 31.7.9: Every non-associative alternative division ring `R` is an 8-dimensional
vector space over its centre `Z(R)`. -/
theorem nonassoc_alt_division_finrank_eight (A : NARing R) (hAlt : A.IsAlt) (hD : A.IsDivision)
    (hNA : ¬ A.IsAssoc) :
    ∃ (I : InvolutiveRing R) (hAlg : I.IsInvolutiveAlgebra),
      I.toNARing = A ∧ I.realAxis = A.centre ∧ I.IsFiniteDim hAlg ∧
      @Module.finrank I.realAxis R (I.realAxisField hAlg).toSemiring
        I.toNARing.toAddCommGroup.toAddCommMonoid (I.realAxisModule hAlg) = 8 := by
  obtain ⟨I, hIA, hOct, hRZ, _⟩ := skornyakov_bruck_kleinfeld A hAlt hD hNA
  have hAltI : I.toNARing.IsAlt := hIA ▸ hAlt
  have hDivI : I.toNARing.IsDivision := hIA ▸ hD
  have hAlg : I.IsInvolutiveAlgebra := I.isInvolutiveAlgebra_of_isAlt_isDivision hAltI hDivI
  have hclass := I.finrank_classification hAltI hDivI
  exact ⟨I, hAlg, hIA, hRZ, hclass.1, hclass.2.2.2.2.2.mpr hOct⟩

end NARing

end Liner
