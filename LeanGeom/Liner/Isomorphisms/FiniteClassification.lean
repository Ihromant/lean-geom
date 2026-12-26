import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.LittleWedderburn
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Completion
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces
import LeanGeom.Liner.Isomorphisms.ProjectiveAutomorphisms
import LeanGeom.Liner.Isomorphisms.ProaffineClassification

/-!
# Isomorphic Classification of Finite Corps and Finite Desarguesian Proaffine Spaces
(Chapter 18, §18.6–§18.7)

This file formalizes §18.6 and §18.7 of *Liner Geometry*:
- **Theorem 18.6.1** (Wedderburn): every finite division ring is a field.
- **Theorem 18.6.6** (Moore) and finite corps classification: two finite division rings are
  isomorphic iff they have the same cardinality.
- **Proposition 18.7.1**: cardinality formula for a 3-long finite completely regular liner.
- **Proposition 18.7.2**: cardinality formula for a 3-long finite Desarguesian proaffine space.
- **Theorem 18.7.3**: two 3-long finite Desarguesian proaffine regular liners are isomorphic
  iff they have the same cardinality and the same rank.
-/

namespace Liner

universe u

open scoped Cardinal

section FiniteCorps

/-- **Theorem 18.6.1** (Wedderburn). Every finite division ring is commutative (a field). -/
theorem finite_divisionRing_mul_comm {R : Type u} [DivisionRing R] [Finite R] (a b : R) :
    a * b = b * a :=
  mul_comm a b

/-- **Theorem 18.6.6** (Moore) combined with **Theorem 18.6.1** (Wedderburn):
two finite division rings are ring-isomorphic if and only if they have the same cardinality. -/
theorem finite_divisionRing_nonempty_ringEquiv_iff {R S : Type u}
    [DivisionRing R] [DivisionRing S] [Finite R] [Finite S] :
    Nonempty (R ≃+* S) ↔ Nat.card R = Nat.card S := by
  constructor
  · rintro ⟨e⟩
    exact Nat.card_congr e.toEquiv
  · intro hcard
    have : Fintype R := Fintype.ofFinite R
    have : Fintype S := Fintype.ofFinite S
    have hfc : Fintype.card R = Fintype.card S := by
      rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact ⟨FiniteField.ringEquivOfCardEq hfc⟩

end FiniteCorps

section FiniteCardinality

variable {X : Type u} [Liner X]

/-- Helper: in `ProjSpace R V`, every line has cardinality `#R + 1`. -/
lemma projSpace_mk_line {R V : Type u} [DivisionRing R] [AddCommGroup V] [Module R V]
    {A B : ProjSpace R V} (hAB : A ≠ B) :
    letI := projSpaceLiner R V
    #(line A B) = #R + 1 := by
  let := projSpaceLiner R V
  rcases A.2 with ⟨a, ha0, hA⟩
  rcases B.2 with ⟨b, hb0, hB⟩
  have haA : a ∈ A.1 := hA ▸ Submodule.subset_span (Set.mem_singleton a)
  have hbB : b ∈ B.1 := hB ▸ Submodule.subset_span (Set.mem_singleton b)
  have hba_ne : ∀ r : R, b + r • a ≠ 0 := by
    intro r h
    have hb_eq : b = (-r) • a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
    have hbA : b ∈ A.1 := hb_eq ▸ A.1.smul_mem (-r) haA
    exact hAB ((projLine_eq_of_mem hbA hb0).trans (Subtype.ext hB.symm))
  let f : Option R → (line A B : Set (ProjSpace R V)) := fun o =>
    match o with
    | none => ⟨A, refl_left A B⟩
    | some r => ⟨projLine (R := R) (b + r • a) (hba_ne r), by
        rw [mem_line_projSpace_iff, projLine_eq_span, Submodule.span_singleton_le_iff_mem]
        exact Submodule.add_mem_sup (A.1.smul_mem r haA) hbB |> fun h => by
          rwa [add_comm] at h⟩
  have hfinj : Function.Injective f := by
    intro o₁ o₂ h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some r =>
        exfalso
        have h1 : A = projLine (R := R) (b + r • a) (hba_ne r) := congrArg Subtype.val h
        have hmem : b + r • a ∈ A.1 := by
          rw [h1]; exact Submodule.subset_span (Set.mem_singleton _)
        have hbA : b ∈ A.1 := by
          have := A.1.sub_mem hmem (A.1.smul_mem r haA)
          simpa using this
        exact hAB ((projLine_eq_of_mem hbA hb0).trans (Subtype.ext hB.symm))
    | some r₁ =>
      cases o₂ with
      | none =>
        exfalso
        have h1 : projLine (R := R) (b + r₁ • a) (hba_ne r₁) = A := congrArg Subtype.val h
        have hmem : b + r₁ • a ∈ A.1 := by
          rw [← h1]; exact Submodule.subset_span (Set.mem_singleton _)
        have hbA : b ∈ A.1 := by
          have := A.1.sub_mem hmem (A.1.smul_mem r₁ haA)
          simpa using this
        exact hAB ((projLine_eq_of_mem hbA hb0).trans (Subtype.ext hB.symm))
      | some r₂ =>
        congr 1
        have h1 : projLine (R := R) (b + r₁ • a) (hba_ne r₁) =
            projLine (R := R) (b + r₂ • a) (hba_ne r₂) := congrArg Subtype.val h
        rcases (projLine_eq_iff (hba_ne r₁) (hba_ne r₂)).mp h1 with ⟨c, hc⟩
        by_cases hc1 : c = 1
        · subst hc1
          rw [one_smul] at hc
          have hsub : (r₂ - r₁) • a = 0 := by
            rw [sub_smul]
            have := congrArg (· - b) hc
            simp only [add_sub_cancel_left] at this
            rw [this, sub_self]
          rcases smul_eq_zero.mp hsub with h0 | h0
          · exact (sub_eq_zero.mp h0).symm
          · exact (ha0 h0).elim
        · exfalso
          have h1c : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
          have hbA : b ∈ A.1 := by
            have h2 : (c - 1) • b = (r₁ - c * r₂) • a := by
              rw [smul_add, smul_smul] at hc
              rw [sub_smul, one_smul, sub_smul]
              have h3 : (c • b + (c * r₂) • a) - (b + (c * r₂) • a) =
                  (b + r₁ • a) - (b + (c * r₂) • a) :=
                congrArg (· - (b + (c * r₂) • a)) hc
              calc c • b - b = (c • b + (c * r₂) • a) - (b + (c * r₂) • a) := by abel
                _ = (b + r₁ • a) - (b + (c * r₂) • a) := h3
                _ = r₁ • a - (c * r₂) • a := by abel
            have h3 : b = ((c - 1)⁻¹ * (r₁ - c * r₂)) • a := by
              rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ h1c, one_smul]
            exact h3 ▸ A.1.smul_mem _ haA
          exact hAB ((projLine_eq_of_mem hbA hb0).trans (Subtype.ext hB.symm))
  have hfsurj : Function.Surjective f := by
    rintro ⟨Z, hZ⟩
    rcases Z.2 with ⟨z, hz0, hZeq⟩
    have hz : z ∈ A.1 ⊔ B.1 := hZ (hZeq ▸ Submodule.subset_span (Set.mem_singleton z))
    rw [hA, hB, Submodule.mem_sup] at hz
    simp only [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, hzeq⟩
    by_cases hs0 : s = 0
    · subst hs0
      rw [zero_smul, add_zero] at hzeq
      refine ⟨none, Subtype.ext ?_⟩
      exact (projLine_eq_of_mem (hzeq ▸ A.1.smul_mem r haA) hz0).trans (Subtype.ext hZeq.symm)
    · refine ⟨some (s⁻¹ * r), Subtype.ext ?_⟩
      have h1 : s⁻¹ • z = b + (s⁻¹ * r) • a := by
        rw [← hzeq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs0, one_smul, add_comm]
      have h2 : Z = projLine (R := R) (b + (s⁻¹ * r) • a) (hba_ne (s⁻¹ * r)) := by
        apply projLine_eq_of_mem
        rw [← h1, hZeq]
        exact Submodule.mem_span_singleton.mpr ⟨s⁻¹, rfl⟩
      exact h2.symm
  have hcard := Cardinal.mk_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)
  rw [Cardinal.mk_option] at hcard
  exact hcard.symm

/-- **Proposition 18.7.1.** Every 3-long finite completely regular liner `X` with
`3 ≤ rank Set.univ` has finite spread completion with projective order `l = |X̄|₂ - 1 ≥ 2`,
finite ranks `r = rank X` and `h = rank ∂X`, and `(l - 1) * Nat.card X = l ^ r - l ^ h`. -/
theorem finite_completelyRegular_card [Finite X] (h3 : IsLong X 3)
    (hCR : IsCompletelyRegular X) (hrk : 3 ≤ rank (Set.univ : Set X)) :
    letI := spreadCompletionLiner hCR.1
    ∃ l r h : ℕ, 2 ≤ l ∧ h < r ∧
      HasProjectiveOrder (SpreadCompletion X) l ∧
      rank (Set.univ : Set X) = (r : Cardinal.{u}) ∧
      rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) = (h : Cardinal.{u}) ∧
      (l - 1) * Nat.card X = l ^ r - l ^ h := by
  let := spreadCompletionLiner hCR.1
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hempty, rank_empty] at hrk
    norm_num at hrk
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3)
  have hProj : IsProjective (SpreadCompletion X) := hPC.2.1
  have h3sc : IsLong (SpreadCompletion X) 3 := hPC.1.1
  obtain ⟨μ, hμ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3sc hProj
  have : Finite (Boundary X) := Subtype.finite
  have : Finite (SpreadCompletion X) := inferInstance
  have hSC_lt : #(SpreadCompletion X) < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have hX_lt : #X < ℵ₀ := Cardinal.lt_aleph0_of_finite _
  have eInl : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
        ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
      map_L_iff := fun {_ _ _} => Iff.rfl }
  have h3_rng : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
    rintro S ⟨a, b, hab, rfl⟩
    have h1 := h3 _ ⟨eInl.symm a, eInl.symm b, fun h => hab (eInl.symm.injective h), rfl⟩
    have h2 : #(eInl '' line (eInl.symm a) (eInl.symm b)) =
        #(line (eInl.symm a) (eInl.symm b)) := Cardinal.mk_image_eq eInl.injective
    rw [eInl.image_line, eInl.apply_symm_apply, eInl.apply_symm_apply] at h2
    exact h1.trans h2.symm.le
  have hrk_eq : rank (Set.univ : Set X) = rank (Set.univ : Set (SpreadCompletion X)) := by
    rw [← rank_eq_of_isProjectiveCompletion hPC h3_rng]
    have h1 := eInl.rank_image Set.univ
    rw [Set.image_univ, eInl.surjective.range_eq] at h1
    exact h1.symm
  have hrk_lt : rank (Set.univ : Set X) < ℵ₀ :=
    (rank_le_mk _).trans_lt (by simpa only [Cardinal.mk_univ] using hX_lt)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hrk_lt
  set bd : Set (SpreadCompletion X) := Set.range (Sum.inr : Boundary X → SpreadCompletion X)
  have hbd_flat : IsFlat bd := by
    have h := isFlat_boundary hCR.1
    rwa [Set.image_univ] at h
  have hbd_lt : rank bd < ℵ₀ :=
    (rank_mono (Set.subset_univ bd)).trans_lt (hrk_eq ▸ hrk_lt)
  obtain ⟨h, hh⟩ := Cardinal.lt_aleph0.mp hbd_lt
  have hhr : h < r := by
    have hle : rank bd ≤ rank (Set.univ : Set (SpreadCompletion X)) :=
      rank_mono (Set.subset_univ bd)
    have hne : rank bd ≠ rank (Set.univ : Set (SpreadCompletion X)) := by
      intro heq
      have hRk : IsRanked (SpreadCompletion X) :=
        (isRanked_and_hasExchange_of_isProjective hProj).1
      have hbd_univ : bd = Set.univ := hRk bd Set.univ hbd_flat isFlat_univ (Set.subset_univ _)
        heq hbd_lt
      rcases hXne with ⟨x⟩
      have : (Sum.inl x : SpreadCompletion X) ∈ bd := hbd_univ.symm ▸ Set.mem_univ _
      rcases this with ⟨d, hd⟩
      exact Sum.inr_ne_inl hd
    have hlt : rank bd < rank (Set.univ : Set (SpreadCompletion X)) := lt_of_le_of_ne hle hne
    rw [hh, ← hrk_eq, hr] at hlt
    exact Nat.cast_lt.mp hlt
  have hexL : ∃ L : Set (SpreadCompletion X), IsLine L := by
    have h2 : (2 : Cardinal.{u}) ≤ rank (Set.univ : Set (SpreadCompletion X)) :=
      le_trans (by norm_num) (hrk_eq ▸ hrk)
    obtain ⟨a, _, b, _, hab⟩ := exists_pair_ne_of_two_le_mk (h2.trans (rank_le_mk _))
    exact ⟨line a b, a, b, hab, rfl⟩
  rcases hexL with ⟨L, hL⟩
  have hμ_lt : μ < ℵ₀ := by
    rw [← hμ.mk_line hL]
    exact (Cardinal.mk_le_mk_of_subset (Set.subset_univ L)).trans_lt
      (by simpa only [Cardinal.mk_univ] using hSC_lt)
  obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hμ_lt
  have hk3 : 3 ≤ k := by
    have h3le : (3 : Cardinal.{u}) ≤ k := by
      rw [← hk, ← hμ.mk_line hL]
      exact h3sc L hL
    exact Nat.cast_le.mp h3le
  set l : ℕ := k - 1
  have hl2 : 2 ≤ l := by omega
  have hk_eq : k = l + 1 := by omega
  have hOrd : HasProjectiveOrder (SpreadCompletion X) l :=
    ⟨hProj, by rw [← hk_eq, ← hk]; exact hμ⟩
  have hSC_card := mk_eq_geom_sum_of_hasProjectiveOrder hOrd (hrk_eq.symm.trans hr)
  have hbd_ord : HasProjectiveOrder bd l :=
    ⟨hProj.subliner hbd_flat, by
      have h2 := hμ.subliner_two hbd_flat
      rwa [hk, hk_eq] at h2⟩
  have hExSC : HasExchange (SpreadCompletion X) :=
    (isRanked_and_hasExchange_of_isProjective hProj).2
  have hbd_rk : rank (Set.univ : Set bd) = (h : Cardinal.{u}) := by
    rw [rank_univ_subliner_of_isFlat hbd_flat (hasKExchange_of_hasExchange hExSC _), hh]
  have hbd_card := mk_eq_geom_sum_of_hasProjectiveOrder hbd_ord hbd_rk
  have hSC_nat : (l - 1) * Nat.card (SpreadCompletion X) = l ^ r - 1 := by
    have h1 : Nat.card (SpreadCompletion X) = ∑ i ∈ Finset.range r, l ^ i := by
      rw [Nat.card, Cardinal.toNat_eq_iff (by
        have hpos : 0 < ∑ i ∈ Finset.range r, l ^ i := by
          have hrpos : 0 < r := by omega
          exact Finset.sum_pos (fun i _ => Nat.pow_pos (by omega))
            (Finset.nonempty_range_iff.mpr (by omega))
        omega)]
      exact hSC_card.1
    rw [h1]
    exact hSC_card.2
  have hbd_nat : (l - 1) * Nat.card bd = l ^ h - 1 := by
    by_cases hh0 : h = 0
    · subst hh0
      have hbd_empty : bd = ∅ := by
        by_contra hne
        exact rank_ne_zero_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) (by simpa using hh)
      have hcard0 : Nat.card bd = 0 := by
        have : IsEmpty bd := Set.isEmpty_coe_sort.mpr hbd_empty
        simp
      simp [hcard0]
    · have h1 : Nat.card bd = ∑ i ∈ Finset.range h, l ^ i := by
        rw [Nat.card, Cardinal.toNat_eq_iff (by
          have hpos : 0 < ∑ i ∈ Finset.range h, l ^ i :=
            Finset.sum_pos (fun i _ => Nat.pow_pos (by omega))
              (Finset.nonempty_range_iff.mpr hh0)
          omega)]
        exact hbd_card.1
      rw [h1]
      exact hbd_card.2
  have hsum_card : Nat.card (SpreadCompletion X) = Nat.card X + Nat.card bd := by
    have eB : Boundary X ≃ bd :=
      Equiv.ofBijective (fun d => ⟨Sum.inr d, d, rfl⟩)
        ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h), fun ⟨_, d, rfl⟩ => ⟨d, rfl⟩⟩
    have : Fintype X := Fintype.ofFinite X
    have : Fintype (Boundary X) := Fintype.ofFinite (Boundary X)
    have : Fintype bd := Fintype.ofFinite bd
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_congr eB]
  have hmul : (l - 1) * Nat.card X = l ^ r - l ^ h := by
    have hpow_le : l ^ h ≤ l ^ r := Nat.pow_le_pow_right (by omega) hhr.le
    have h1le : 1 ≤ l ^ h := Nat.one_le_pow h l (by omega)
    have h1ler : 1 ≤ l ^ r := Nat.one_le_pow r l (by omega)
    have hadd : (l - 1) * Nat.card X + (l - 1) * Nat.card bd = l ^ r - 1 := by
      rw [← mul_add, ← hsum_card, hSC_nat]
    rw [hbd_nat] at hadd
    omega
  exact ⟨l, r, h, hl2, hhr, hOrd, hr, hh, hmul⟩

/-- **Proposition 18.7.2.** Every 3-long finite Desarguesian proaffine regular space `X`
has finite scalar division ring `R = ProjScalar (SpreadCompletion X)` and
`(Nat.card R - 1) * Nat.card X = (Nat.card R) ^ r - (Nat.card R) ^ h`. -/
theorem finite_desarguesian_proaffine_card [Finite X]
    (h3 : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : 3 ≤ rank (Set.univ : Set X)) (hDes : IsDesarguesian X) :
    have hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
    letI := spreadCompletionLiner hCR.1
    Finite (ProjScalar (SpreadCompletion X)) ∧
    ∃ r h : ℕ, h < r ∧
      rank (Set.univ : Set X) = (r : Cardinal.{u}) ∧
      rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) = (h : Cardinal.{u}) ∧
      2 ≤ Nat.card (ProjScalar (SpreadCompletion X)) ∧
      (Nat.card (ProjScalar (SpreadCompletion X)) - 1) * Nat.card X =
        (Nat.card (ProjScalar (SpreadCompletion X))) ^ r -
          (Nat.card (ProjScalar (SpreadCompletion X))) ^ h := by
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDes hPA hReg
  let := spreadCompletionLiner hCR.1
  obtain ⟨l, r, h, hl2, hhr, hOrd, hr, hh, hmul⟩ := finite_completelyRegular_card h3 hCR hrk
  have hXne : Nonempty X := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hempty, rank_empty] at hrk
    norm_num at hrk
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3)
  have hDesSC : IsDesarguesian (SpreadCompletion X) := isDesarguesian_spreadCompletion hDes hCR
  have eInl : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
        ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
      map_L_iff := fun {_ _ _} => Iff.rfl }
  have h3_rng : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
    rintro S ⟨a, b, hab, rfl⟩
    have h1 := h3 _ ⟨eInl.symm a, eInl.symm b, fun h => hab (eInl.symm.injective h), rfl⟩
    have h2 : #(eInl '' line (eInl.symm a) (eInl.symm b)) =
        #(line (eInl.symm a) (eInl.symm b)) := Cardinal.mk_image_eq eInl.injective
    rw [eInl.image_line, eInl.apply_symm_apply, eInl.apply_symm_apply] at h2
    exact h1.trans h2.symm.le
  have hrkSC : 3 ≤ rank (Set.univ : Set (SpreadCompletion X)) := by
    rw [← rank_eq_of_isProjectiveCompletion hPC h3_rng]
    have h1 := eInl.rank_image Set.univ
    rw [Set.image_univ, eInl.surjective.range_eq] at h1
    rwa [h1]
  let := projScalarDivisionRing (SpreadCompletion X)
  obtain ⟨B, hB, ⟨eP⟩⟩ :=
    exists_equiv_projSpace_finsupp_of_isDesarguesian hPC.1.1 hPC.2.1 hrkSC hDesSC
  let := projSpaceLiner (ProjScalar (SpreadCompletion X))
    (B →₀ ProjScalar (SpreadCompletion X))
  have h2 : (2 : Cardinal.{u}) ≤ rank (Set.univ : Set (SpreadCompletion X)) :=
    le_trans (by norm_num) hrkSC
  obtain ⟨a, _, b, _, hab⟩ := exists_pair_ne_of_two_le_mk (h2.trans (rank_le_mk _))
  have hline_eq : #(line (eP a) (eP b)) = #(line a b) := by
    rw [← eP.image_line]
    exact Cardinal.mk_image_eq eP.injective
  have hmkR : #(ProjScalar (SpreadCompletion X)) + 1 = ((l + 1 : ℕ) : Cardinal.{u}) := by
    rw [← projSpace_mk_line (fun h => hab (eP.injective h)), hline_eq, hOrd.2.mk_line_pair hab]
  have hmkR_eq : #(ProjScalar (SpreadCompletion X)) = (l : Cardinal.{u}) :=
    cardinal_add_right_cancel (c := 1) (by simpa using hmkR) (Or.inl (by norm_num))
  have hFinR : Finite (ProjScalar (SpreadCompletion X)) :=
    Cardinal.lt_aleph0_iff_finite.mp (Cardinal.lt_aleph0.mpr ⟨l, hmkR_eq⟩)
  have hcardR : Nat.card (ProjScalar (SpreadCompletion X)) = l := by
    rw [Nat.card, hmkR_eq, Cardinal.toNat_natCast]
  refine ⟨hFinR, r, h, hhr, hr, hh, hcardR ▸ hl2, hcardR ▸ hmul⟩

/-- Helper for **Theorem 18.7.3**: any bijection between liners of rank `≤ 2` is a liner
isomorphism. -/
private lemma linerEquiv_of_rank_le_two {Y : Type u} [Liner Y]
    (hrkX : rank (Set.univ : Set X) ≤ 2) (hrkY : rank (Set.univ : Set Y) ≤ 2)
    (e : X ≃ Y) : Nonempty (LinerEquiv X Y) := by
  have hL_of_le2 : ∀ {Z : Type u} [Liner Z], rank (Set.univ : Set Z) ≤ 2 →
      ∀ a b c : Z, L a b c ↔ (a = c → b = a) := by
    intro Z _ hrk a b c
    constructor
    · intro h rfl; exact (Liner.identity h).symm
    · intro h
      by_cases hac : a = c
      · subst hac; rw [h rfl]; exact refl_left a a
      · obtain ⟨S, hSsub, hSmk⟩ := exists_set_mk_eq_rank (Set.univ : Set Z)
        have hS2 : #S ≤ 2 := hSmk ▸ hrk
        by_cases hS1 : #S ≤ 1
        · exfalso
          have hsub : (Set.univ : Set Z).Subsingleton := by
            have hSs : S.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp hS1
            have hflatS : IsFlat S := by
              intro u hu v hv z hz
              have huv : u = v := hSs hu hv
              subst huv; rw [line_self] at hz; exact hz ▸ hu
            have : Set.univ ⊆ S := by rwa [flatHull_eq_self hflatS] at hSsub
            exact hSs.anti this
          exact hac (hsub (Set.mem_univ a) (Set.mem_univ c))
        · push Not at hS1
          have hS_eq2 : #S = 2 :=
            le_antisymm hS2 (by
              have h := cardinal_add_one_le_of_lt (by norm_num) hS1
              norm_num at h
              exact h)
          obtain ⟨u, v, huv, rfl⟩ :=
            exists_pair_eq_of_two_le_mk_lt_three hS_eq2.ge (hS_eq2 ▸ by norm_num)
          rw [flatHull_pair] at hSsub
          have hline : line a c = line u v :=
            line_eq_of_mem (hSsub (Set.mem_univ a)) (hSsub (Set.mem_univ c)) hac
          change b ∈ line a c
          rw [hline]
          exact hSsub (Set.mem_univ b)
  refine ⟨{ toEquiv := e, map_L_iff := fun {a b c} => ?_ }⟩
  rw [hL_of_le2 hrkX, hL_of_le2 hrkY]
  simp [e.injective.eq_iff]

/-- **Theorem 18.7.3.** Two 3-long finite Desarguesian proaffine regular liners `X, Y` are
isomorphic if and only if `#X = #Y` and `rank Set.univ = rank Set.univ`. -/
theorem nonempty_linerEquiv_iff_card_rank_of_finite_desarguesian_proaffine
    {Y : Type u} [Liner Y] [Finite X] [Finite Y]
    (h3X : IsLong X 3) (hPAX : IsProaffine X) (hRegX : IsRegular X) (hDesX : IsDesarguesian X)
    (h3Y : IsLong Y 3) (hPAY : IsProaffine Y) (hRegY : IsRegular Y) (hDesY : IsDesarguesian Y) :
    Nonempty (LinerEquiv X Y) ↔
      Nat.card X = Nat.card Y ∧ rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Nat.card_congr e.toEquiv, ?_⟩
    have h1 := e.rank_image Set.univ
    rw [Set.image_univ, e.surjective.range_eq] at h1
    exact h1.symm
  · rintro ⟨hcard, hrk⟩
    by_cases hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
    · have hrk3Y : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set Y) := hrk ▸ hrk3
      have hCRX : IsCompletelyRegular X :=
        isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDesX hPAX hRegX
      have hCRY : IsCompletelyRegular Y :=
        isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDesY hPAY hRegY
      let := spreadCompletionLiner hCRX.1
      let := spreadCompletionLiner hCRY.1
      let := projScalarDivisionRing (SpreadCompletion X)
      let := projScalarDivisionRing (SpreadCompletion Y)
      obtain ⟨hFinRX, rX, hX, hhXrX, hrX, hhX, hlX2, hmulX⟩ :=
        finite_desarguesian_proaffine_card h3X hPAX hRegX hrk3 hDesX
      obtain ⟨hFinRY, rY, hY, hhYrY, hrY, hhY, hlY2, hmulY⟩ :=
        finite_desarguesian_proaffine_card h3Y hPAY hRegY hrk3Y hDesY
      have hrEq : rX = rY := Nat.cast_injective (hrX.symm.trans (hrk.trans hrY))
      subst hrEq
      have hr3 : 3 ≤ rX := Nat.cast_le.mp (hrX ▸ hrk3)
      set lX := Nat.card (ProjScalar (SpreadCompletion X))
      set lY := Nat.card (ProjScalar (SpreadCompletion Y))
      have hstrict : ∀ a b : ℕ, 2 ≤ a → a < b → ∀ r h1 h2 : ℕ, 3 ≤ r → h1 < r → h2 < r →
          ∀ n : ℕ, (a - 1) * n = a ^ r - a ^ h1 → (b - 1) * n = b ^ r - b ^ h2 → False := by
        intro a b ha2 hab r h1 h2 hr3' hh1 hh2 n hn1 hn2
        have hb : a + 1 ≤ b := hab
        have hpow_h2 : b ^ h2 ≤ b ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hstep1 : (a + 1) ^ (r - 1) ≤ n := by
          have h1 : (b - 1) * b ^ (r - 1) ≤ (b - 1) * n := by
            rw [hn2]
            have hmul_b : (b - 1) * b ^ (r - 1) = b ^ r - b ^ (r - 1) := by
              have hbr : b * b ^ (r - 1) = b ^ r := by
                rw [← Nat.pow_succ']
                congr 1
                omega
              rw [Nat.sub_mul, one_mul, hbr]
            rw [hmul_b]
            exact Nat.sub_le_sub_left hpow_h2 (b ^ r)
          have hb_le : b ^ (r - 1) ≤ n := Nat.le_of_mul_le_mul_left h1 (by omega)
          exact (Nat.pow_le_pow_left hb (r - 1)).trans hb_le
        have hstep2 : (a - 1) * n ≤ a ^ r - 1 := by
          rw [hn1]
          exact Nat.sub_le_sub_left (Nat.one_le_pow h1 a (by omega)) (a ^ r)
        have hcomb : (a - 1) * (a + 1) ^ (r - 1) ≤ a ^ r - 1 :=
          (Nat.mul_le_mul_left (a - 1) hstep1).trans hstep2
        have hstrict_ineq : a ^ r < (a - 1) * (a + 1) ^ (r - 1) := by
          have hr_eq : r - 1 = (r - 3) + 2 := by omega
          have hpow_ge : a ^ (r - 3) ≤ (a + 1) ^ (r - 3) := Nat.pow_le_pow_left (by omega) _
          have hbase : a ^ 3 < (a - 1) * (a + 1) ^ 2 := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha2
            have hsub : 2 + m - 1 = m + 1 := by omega
            rw [hsub]
            nlinarith
          calc a ^ r = a ^ (r - 3) * a ^ 3 := by
                rw [← Nat.pow_add]; congr 1; omega
            _ < (a + 1) ^ (r - 3) * ((a - 1) * (a + 1) ^ 2) := by
                have hpos : 0 < a ^ (r - 3) := Nat.pow_pos (by omega)
                exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hpow_ge)
                  (Nat.mul_lt_mul_of_pos_left hbase (Nat.pow_pos (by omega)))
            _ = (a - 1) * (a + 1) ^ (r - 1) := by
                rw [hr_eq, pow_add]; ring
        omega
      have hlEq : lX = lY := by
        rcases lt_trichotomy lX lY with hlt | heq | hgt
        · exact False.elim (hstrict lX lY hlX2 hlt rX hX hY hr3 hhXrX hhYrY
            (Nat.card X) hmulX (hcard ▸ hmulY))
        · exact heq
        · exact False.elim (hstrict lY lX hlY2 hgt rX hY hX hr3 hhYrY hhXrX
            (Nat.card X) (hcard ▸ hmulY) hmulX)
      have hsc_equiv :
          Nonempty (ProjScalar (SpreadCompletion X) ≃+* ProjScalar (SpreadCompletion Y)) :=
        finite_divisionRing_nonempty_ringEquiv_iff.mpr hlEq
      have hhEq : hX = hY := by
        have hsub : lX ^ rX - lX ^ hX = lX ^ rX - lX ^ hY := by
          rw [← hmulX, hcard, hlEq, hmulY]
        have hle1 : lX ^ hX ≤ lX ^ rX := Nat.pow_le_pow_right (by omega) hhXrX.le
        have hle2 : lX ^ hY ≤ lX ^ rX := Nat.pow_le_pow_right (by omega) hhYrY.le
        have hpowEq : lX ^ hX = lX ^ hY := by omega
        exact Nat.pow_right_injective (by omega : 2 ≤ lX) hpowEq
      have hrk_bd :
          rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) =
            rank (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)) := by
        rw [hhX, hhY, hhEq]
      have hXne : Nonempty X := by
        by_contra h; rw [not_nonempty_iff] at h
        have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
        rw [hempty, rank_empty] at hrk3; norm_num at hrk3
      have hYne : Nonempty Y := by
        by_contra h; rw [not_nonempty_iff] at h
        have hempty : (Set.univ : Set Y) = ∅ := Set.eq_empty_of_isEmpty _
        rw [hempty, rank_empty] at hrk3Y; norm_num at hrk3Y
      have hPCX : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
        isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRX hXne (Or.inl h3X)
      have hPCY : IsProjectiveCompletion (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
        isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRY hYne (Or.inl h3Y)
      have hExX : HasExchange (SpreadCompletion X) :=
        (isRanked_and_hasExchange_of_isProjective hPCX.2.1).2
      have hExY : HasExchange (SpreadCompletion Y) :=
        (isRanked_and_hasExchange_of_isProjective hPCY.2.1).2
      have eInlX : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
        { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
            ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
          map_L_iff := fun {_ _ _} => Iff.rfl }
      have eInlY : LinerEquiv Y (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
        { toEquiv := Equiv.ofBijective (fun y => ⟨Sum.inl y, y, rfl⟩)
            ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ => ⟨y, rfl⟩⟩
          map_L_iff := fun {_ _ _} => Iff.rfl }
      have h3_rngX : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
        rintro S ⟨a, b, hab, rfl⟩
        have h1 := h3X _ ⟨eInlX.symm a, eInlX.symm b, fun h => hab (eInlX.symm.injective h), rfl⟩
        have h2 : #(eInlX '' line (eInlX.symm a) (eInlX.symm b)) =
            #(line (eInlX.symm a) (eInlX.symm b)) := Cardinal.mk_image_eq eInlX.injective
        rw [eInlX.image_line, eInlX.apply_symm_apply, eInlX.apply_symm_apply] at h2
        exact h1.trans h2.symm.le
      have h3_rngY : IsLong (Set.range (Sum.inl : Y → SpreadCompletion Y)) 3 := by
        rintro S ⟨a, b, hab, rfl⟩
        have h1 := h3Y _ ⟨eInlY.symm a, eInlY.symm b, fun h => hab (eInlY.symm.injective h), rfl⟩
        have h2 : #(eInlY '' line (eInlY.symm a) (eInlY.symm b)) =
            #(line (eInlY.symm a) (eInlY.symm b)) := Cardinal.mk_image_eq eInlY.injective
        rw [eInlY.image_line, eInlY.apply_symm_apply, eInlY.apply_symm_apply] at h2
        exact h1.trans h2.symm.le
      have hrkSCX : rank (Set.univ : Set (SpreadCompletion X)) = (rX : Cardinal.{u}) := by
        rw [← rank_eq_of_isProjectiveCompletion hPCX h3_rngX]
        have h1 := eInlX.rank_image Set.univ
        rw [Set.image_univ, eInlX.surjective.range_eq] at h1
        exact h1.trans hrX
      have hrkSCY : rank (Set.univ : Set (SpreadCompletion Y)) = (rX : Cardinal.{u}) := by
        rw [← rank_eq_of_isProjectiveCompletion hPCY h3_rngY]
        have h1 := eInlY.rank_image Set.univ
        rw [Set.image_univ, eInlY.surjective.range_eq] at h1
        exact h1.trans hrY
      have hrel_bd :
          relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) Set.univ =
            relRank (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)) Set.univ := by
        have h1 := rank_eq_add_relRank
          (flatHull_mono (Set.subset_univ (Set.range (Sum.inr : Boundary X → SpreadCompletion X))))
          (hasKExchange_of_hasExchange hExX _)
        have h2 := rank_eq_add_relRank
          (flatHull_mono (Set.subset_univ (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y))))
          (hasKExchange_of_hasExchange hExY _)
        rw [hrkSCX, hhX, hhEq] at h1
        rw [hrkSCY, hhY] at h2
        exact cardinal_add_left_cancel (h1.symm.trans h2)
          (Or.inl (Cardinal.lt_aleph0.mpr ⟨hY, rfl⟩))
      exact (nonempty_linerEquiv_iff_of_isDesarguesian_proaffine
        h3X hPAX hRegX hrk3 hDesX h3Y hPAY hRegY hrk3Y hDesY).mpr ⟨hrk_bd, hrel_bd, hsc_equiv⟩
    · push Not at hrk3
      have hrkX2 : rank (Set.univ : Set X) ≤ 2 :=
        cardinal_le_nat_of_lt_succ (by norm_num; exact hrk3)
      have hrkY2 : rank (Set.univ : Set Y) ≤ 2 := hrk ▸ hrkX2
      have : Fintype X := Fintype.ofFinite X
      have : Fintype Y := Fintype.ofFinite Y
      have hfc : Fintype.card X = Fintype.card Y := by
        rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact linerEquiv_of_rank_le_two hrkX2 hrkY2 (Fintype.equivOfCardEq hfc)

end FiniteCardinality

end Liner
