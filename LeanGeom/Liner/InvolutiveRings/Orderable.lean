import LeanGeom.Liner.InvolutiveRings.Skornyakov

/-!
# Orderable Alternative Division Rings (§31.8)

This file formalizes Definition 31.8.1 (orderable rings), Theorem 31.8.2 (non-commutative
involutive alternative division rings contain anti-commuting nonzero elements and cannot be
orderable), Corollary 31.8.3 (orderable involutive alternative division rings are fields),
and Corollary 31.8.4 (Skornyakov 1950; Bruck–Kleinfeld 1951: every orderable alternative
division ring is associative).

## Main Definitions
- `Liner.NARing.IsOrderable` (Def 31.8.1)

## Main Results
- `Liner.InvolutiveRing.exists_anticomm_and_not_isOrderable` (Thm 31.8.2)
- `Liner.InvolutiveRing.isComm_and_isAssoc_of_isOrderable` (Cor 31.8.3)
- `Liner.NARing.isAssoc_of_isOrderable` (Cor 31.8.4)
-/

namespace Liner

universe u

variable {R : Type u}

namespace NARing

/-- Definition 31.8.1: A ring `R` is orderable if there exists a subset `P ⊆ R` such that
`(P + P) ∪ (P · P) ⊆ P`, `R = (-P) ∪ P`, and `P ∩ (-P) = {0}`. -/
def IsOrderable (A : NARing R) : Prop :=
  ∃ P : Set R,
    (∀ x ∈ P, ∀ y ∈ P, A.add x y ∈ P) ∧
    (∀ x ∈ P, ∀ y ∈ P, A.mul x y ∈ P) ∧
    (∀ x : R, x ∈ P ∨ A.neg x ∈ P) ∧
    (∀ x : R, x ∈ P → A.neg x ∈ P → x = A.zero)

end NARing

namespace InvolutiveRing

/-- Theorem 31.8.2: Every non-commutative involutive alternative division ring `D` contains
two elements `a, b ∈ D` with `a · b = -(b · a) ≠ 0`, and hence `D` cannot be orderable. -/
theorem exists_anticomm_and_not_isOrderable (I : InvolutiveRing R)
    (hAlt : I.toNARing.IsAlt) (hDiv : I.toNARing.IsDivision) (hNC : ¬ I.toNARing.IsComm) :
    (∃ a b : R, I.mul a b = I.toNARing.neg (I.mul b a) ∧ I.mul a b ≠ I.zero) ∧
    ¬ I.toNARing.IsOrderable := by
  let := I.toNARing.toAddCommGroup
  have hex : ∃ a b : R, I.mul a b = I.toNARing.neg (I.mul b a) ∧ I.mul a b ≠ I.zero := by
    by_cases hBool : I.IsBoolean
    · refine ⟨I.one, I.one, ?_, ?_⟩
      · rw [I.mul_one]
        exact I.toNARing.neg_unique (hBool I.one)
      · rw [I.mul_one]; exact I.zero_ne_one.symm
    · have hAlg := I.isInvolutiveAlgebra_of_isAlt_isDivision hAlt hDiv
      have hR_ne : I.realAxis ≠ Set.univ := by
        intro huniv
        apply hNC
        intro x y
        exact centre_mul_comm I.toNARing (huniv ▸ Set.mem_univ x).1 y
      obtain ⟨a, haR, _, ha_inv, _, _⟩ :=
        I.exists_orth_elem hAlg hDiv.hasNoZeroDivisors I.realAxis_isSubring subset_rfl hR_ne
          (I.realAxisSubmodule_finrank hAlg).1 (Or.inl hBool)
      obtain ⟨hC, _, hRC, _, hCcomm, _, hCFD, _⟩ :=
        I.adjSubring_realAxis_props hAlt hDiv haR
      have hC_ne : I.adjSubring I.realAxis a ≠ Set.univ := by
        intro huniv
        apply hNC
        intro x y
        exact congrArg Subtype.val
          (hCcomm ⟨x, huniv ▸ Set.mem_univ x⟩ ⟨y, huniv ▸ Set.mem_univ y⟩)
      obtain ⟨b, hbC, _, _, _, hb_conj⟩ :=
        I.exists_orth_elem hAlg hDiv.hasNoZeroDivisors hC hRC hC_ne hCFD (Or.inl hBool)
      have haC : a ∈ I.adjSubring I.realAxis a :=
        ⟨I.zero, I.realAxis_isSubring.1, I.one, I.realAxis_isSubring.2.1,
          by rw [I.mul_one, I.zero_add]⟩
      have ha0 : a ≠ I.zero := fun h => haR (h ▸ I.realAxis_isSubring.1)
      have hb0 : b ≠ I.zero := fun h => hbC (h ▸ hC.1)
      refine ⟨a, b, ?_, ?_⟩
      · rw [hb_conj a haC, ha_inv, I.toNARing.mul_neg]
      · intro h0
        exact (I.toNARing.hasNoZeroDivisors_iff.mp hDiv.hasNoZeroDivisors a b h0).elim ha0 hb0
  refine ⟨hex, ?_⟩
  rintro ⟨P, _, hPmul, hPcov, hPinter⟩
  obtain ⟨a, b, hab, hab0⟩ := hex
  have hnegL : ∀ x y : R, I.mul x y = I.toNARing.neg (I.mul y x) → I.mul x y ≠ I.zero →
      I.mul (I.toNARing.neg x) y = I.toNARing.neg (I.mul y (I.toNARing.neg x)) ∧
      I.mul (I.toNARing.neg x) y ≠ I.zero := by
    intro x y hxy hxy0
    rw [I.toNARing.neg_mul, I.toNARing.mul_neg, hxy]
    exact ⟨rfl, fun h => hxy0 (by rw [hxy]; exact neg_eq_zero.mp h)⟩
  have hnegR : ∀ x y : R, I.mul x y = I.toNARing.neg (I.mul y x) → I.mul x y ≠ I.zero →
      I.mul x (I.toNARing.neg y) = I.toNARing.neg (I.mul (I.toNARing.neg y) x) ∧
      I.mul x (I.toNARing.neg y) ≠ I.zero := by
    intro x y hxy hxy0
    rw [I.toNARing.mul_neg, I.toNARing.neg_mul, hxy]
    exact ⟨rfl, fun h => hxy0 (by rw [hxy]; exact neg_eq_zero.mp h)⟩
  obtain ⟨a', ha'P, ha'b, ha'b0⟩ :
      ∃ a' ∈ P, I.mul a' b = I.toNARing.neg (I.mul b a') ∧ I.mul a' b ≠ I.zero := by
    rcases hPcov a with ha | ha
    · exact ⟨a, ha, hab, hab0⟩
    · exact ⟨I.toNARing.neg a, ha, hnegL a b hab hab0⟩
  obtain ⟨b', hb'P, ha'b', ha'b'0⟩ :
      ∃ b' ∈ P, I.mul a' b' = I.toNARing.neg (I.mul b' a') ∧ I.mul a' b' ≠ I.zero := by
    rcases hPcov b with hb | hb
    · exact ⟨b, hb, ha'b, ha'b0⟩
    · exact ⟨I.toNARing.neg b, hb, hnegR a' b ha'b ha'b0⟩
  have h1 : I.mul a' b' ∈ P := hPmul a' ha'P b' hb'P
  have h2 : I.toNARing.neg (I.mul a' b') ∈ P := by
    rw [ha'b']
    change -(-(I.mul b' a')) ∈ P
    rw [neg_neg]
    exact hPmul b' hb'P a' ha'P
  exact ha'b'0 (hPinter (I.mul a' b') h1 h2)

/-- Corollary 31.8.3 (Bruck–Kleinfeld, 1951): Every orderable involutive alternative division
ring is a field (commutative and associative). -/
theorem isComm_and_isAssoc_of_isOrderable (I : InvolutiveRing R)
    (hAlt : I.toNARing.IsAlt) (hDiv : I.toNARing.IsDivision) (hOrd : I.toNARing.IsOrderable) :
    I.toNARing.IsComm ∧ I.toNARing.IsAssoc := by
  have hComm : I.toNARing.IsComm := by
    by_contra hNC
    exact (I.exists_anticomm_and_not_isOrderable hAlt hDiv hNC).2 hOrd
  exact ⟨hComm, hComm.isAssoc_of_isDivision hAlt hDiv⟩

end InvolutiveRing

namespace NARing

/-- Corollary 31.8.4 (Skornyakov, 1950; Bruck–Kleinfeld, 1951): Every orderable alternative
division ring is associative. -/
theorem isAssoc_of_isOrderable (A : NARing R) (hAlt : A.IsAlt) (hDiv : A.IsDivision)
    (hOrd : A.IsOrderable) : A.IsAssoc := by
  by_contra hNA
  obtain ⟨I, hIA, _, _, _⟩ := A.skornyakov_bruck_kleinfeld hAlt hDiv hNA
  have hAltI : I.toNARing.IsAlt := hIA ▸ hAlt
  have hDivI : I.toNARing.IsDivision := hIA ▸ hDiv
  have hOrdI : I.toNARing.IsOrderable := hIA ▸ hOrd
  have hAssocI : I.toNARing.IsAssoc := (I.isComm_and_isAssoc_of_isOrderable hAltI hDivI hOrdI).2
  exact hNA (hIA ▸ hAssocI)

end NARing

end Liner
