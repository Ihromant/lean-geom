import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.StdBasis
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces
import LeanGeom.Liner.Isomorphisms.ModuleGeometry

/-!
# Exercise 18.1.7

Counterexamples showing that Lemmas 18.1.4 and 18.1.6 fail for `R`-modules over the
two-element field `R = ZMod 2`:
- In `X = ZMod 2 × ZMod 2`, every line has 2 points, so every subset is flat.
- `A = {(0, 0), (1, 0), (0, 1)}` is a nonempty flat whose translate `(· - o) '' A` is not
  a `ZMod 2`-submodule for any `o ∈ A` (disproving Lemma 18.1.4 over `ZMod 2`).
- For `A = {(0, 0), (1, 0)}`, `o = (0, 0) ∈ A`, and `b = (0, 1) ∉ A`,
  `flatHull (insert b A) ≠ {z | ∃ a ∈ A, ∃ r : ZMod 2, z = a + r • (b - o)}`
  (disproving Lemma 18.1.6 over `ZMod 2`).
-/

namespace Liner

section Exercise_18_1_7

private abbrev V2 := ZMod 2 × ZMod 2

private lemma zmod2_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma moduleLiner_zmod2_isFlat (A : Set V2) :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := moduleLiner (ZMod 2) V2
    IsFlat A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := moduleLiner (ZMod 2) V2
  intro x hx y hy z hz
  rcases mem_line_module_iff.mp hz with ⟨r, rfl⟩
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · simpa using hx
  · simpa using hy

/-- **Exercise 18.1.7 (Lemma 18.1.4 counterexample).** Over `ZMod 2`, the 3-element set
`A = {(0, 0), (1, 0), (0, 1)} ⊆ ZMod 2 × ZMod 2` is nonempty and flat, yet `(· - o) '' A`
is not a `ZMod 2`-submodule for any `o ∈ A`. -/
theorem exercise_18_1_7_lemma_18_1_4 :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := moduleLiner (ZMod 2) V2
    ∃ A : Set V2, A.Nonempty ∧ IsFlat A ∧
      ∀ o ∈ A, ¬ ∃ M : Submodule (ZMod 2) V2, (M : Set V2) = (· - o) '' A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := moduleLiner (ZMod 2) V2
  let A : Set V2 := {(0, 0), (1, 0), (0, 1)}
  refine ⟨A, ⟨(0, 0), Or.inl rfl⟩, moduleLiner_zmod2_isFlat A, ?_⟩
  rintro o ho ⟨M, hM⟩
  have h11_not : ((1, 1) : V2) ∉ A := by
    simp [A]
  have hmem_of : ∀ x ∈ A, x - o ∈ M := fun x hx => by
    rw [← SetLike.mem_coe, hM]
    exact ⟨x, hx, rfl⟩
  rcases ho with rfl | rfl | rfl
  · have hsum : ((1, 0) - (0, 0) : V2) + ((0, 1) - (0, 0)) ∈ M :=
      M.add_mem (hmem_of (1, 0) (Or.inr (Or.inl rfl))) (hmem_of (0, 1) (Or.inr (Or.inr rfl)))
    rw [← SetLike.mem_coe, hM] at hsum
    rcases hsum with ⟨x, hxA, hx⟩
    have hx11 : x = (1, 1) := by
      have h1 : x = ((1, 0) - (0, 0)) + ((0, 1) - (0, 0)) + (0, 0) := eq_add_of_sub_eq hx
      rw [h1]
      rfl
    exact h11_not (hx11 ▸ hxA)
  · have hsum : ((0, 0) - (1, 0) : V2) + ((0, 1) - (1, 0)) ∈ M :=
      M.add_mem (hmem_of (0, 0) (Or.inl rfl)) (hmem_of (0, 1) (Or.inr (Or.inr rfl)))
    rw [← SetLike.mem_coe, hM] at hsum
    rcases hsum with ⟨x, hxA, hx⟩
    have hx11 : x = (1, 1) := by
      have h1 : x = ((0, 0) - (1, 0)) + ((0, 1) - (1, 0)) + (1, 0) := eq_add_of_sub_eq hx
      rw [h1]
      rfl
    exact h11_not (hx11 ▸ hxA)
  · have hsum : ((0, 0) - (0, 1) : V2) + ((1, 0) - (0, 1)) ∈ M :=
      M.add_mem (hmem_of (0, 0) (Or.inl rfl)) (hmem_of (1, 0) (Or.inr (Or.inl rfl)))
    rw [← SetLike.mem_coe, hM] at hsum
    rcases hsum with ⟨x, hxA, hx⟩
    have hx11 : x = (1, 1) := by
      have h1 : x = ((0, 0) - (0, 1)) + ((1, 0) - (0, 1)) + (0, 1) := eq_add_of_sub_eq hx
      rw [h1]
      rfl
    exact h11_not (hx11 ▸ hxA)

/-- **Exercise 18.1.7 (Lemma 18.1.6 counterexample).** Over `ZMod 2`, for the flat
`A = {(0, 0), (1, 0)} ⊆ ZMod 2 × ZMod 2`, `o = (0, 0) ∈ A`, and `b = (0, 1) ∉ A`,
`flatHull (insert b A)` is strictly smaller than `{z | ∃ a ∈ A, ∃ r, z = a + r • (b - o)}`. -/
theorem exercise_18_1_7_lemma_18_1_6 :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := moduleLiner (ZMod 2) V2
    ∃ (A : Set V2) (o b : V2), IsFlat A ∧ o ∈ A ∧ b ∉ A ∧
      flatHull (insert b A) ≠ {z : V2 | ∃ a ∈ A, ∃ r : ZMod 2, z = a + r • (b - o)} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := moduleLiner (ZMod 2) V2
  let A : Set V2 := {(0, 0), (1, 0)}
  refine ⟨A, (0, 0), (0, 1), moduleLiner_zmod2_isFlat A, Or.inl rfl, ?_, ?_⟩
  · simp [A]
  · intro hEq
    have h11_rhs : ((1, 1) : V2) ∈ {z : V2 | ∃ a ∈ A, ∃ r : ZMod 2,
      z = a + r • ((0, 1) - (0, 0))} := ⟨(1, 0), Or.inr rfl, 1, rfl⟩
    rw [← hEq, flatHull_eq_self (moduleLiner_zmod2_isFlat _)] at h11_rhs
    simp [A] at h11_rhs

end Exercise_18_1_7

/-!
# Exercise 18.7.4

Constructs two non-isomorphic finite 3-long Desarguesian regular proaffine spaces of the
same cardinality:
- `P2 := ProjSpace (ZMod 2) (Fin 5 → ZMod 2)` (rank 5, cardinality 31),
- `P5 := ProjSpace (ZMod 5) (Fin 3 → ZMod 5)` (rank 3, cardinality 31).

Both spaces are projective (hence regular and proaffine) and neither is affine,
which also disproves the second claim of Exercise 18.7.4 ("Show that such spaces
necessarily are affine").
-/

section Exercise_18_7_4

private lemma stdBasis_isRBase (R : Type) [DivisionRing R] (n : ℕ) :
    IsRBase (R := R) (Set.range (fun i : Fin n => Pi.single i (1 : R))) := by
  intro x
  let B : Set (Fin n → R) := Set.range (fun i : Fin n => Pi.single i (1 : R))
  let e : Fin n → B := fun i => ⟨Pi.single i (1 : R), i, rfl⟩
  have he_inj : Function.Injective e := by
    intro i j hij
    have h := congrFun (congrArg Subtype.val hij) i
    simpa [e, Pi.single_apply] using h
  refine ⟨∑ i : Fin n, Finsupp.single (e i) (x i), ?_, ?_⟩
  · have hsum : ∀ s : Finset (Fin n),
        (∑ i ∈ s, Finsupp.single (e i) (x i)).sum (fun b r => r • (b : Fin n → R)) =
          ∑ i ∈ s, x i • (e i : Fin n → R) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons,
          Finsupp.sum_add_index' (h := fun (b : B) (r : R) => r • (b : Fin n → R))
            (fun b => zero_smul R (b : Fin n → R))
            (fun b r₁ r₂ => add_smul r₁ r₂ (b : Fin n → R)),
          Finsupp.sum_single_index (h := fun (b : B) (r : R) => r • (b : Fin n → R))
            (zero_smul R (e a : Fin n → R)), ih]
    dsimp only
    rw [hsum]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ hij
      simp [e, Pi.single_eq_of_ne (Ne.symm hij)]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro f hf
    ext b
    rcases b with ⟨v, i, rfl⟩
    have hval := congrFun hf i
    rw [Finsupp.sum] at hval
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    have hfb : f (e i) = x i := by
      rw [Finset.sum_eq_single (e i)] at hval
      · simpa [e] using hval
      · intro c _ hci
        rcases c with ⟨w, j, rfl⟩
        have hji : j ≠ i := fun h => hci (by subst h; rfl)
        simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hnot
        simp [Finsupp.notMem_support_iff.mp hnot]
    have happly : ∀ (s : Finset (Fin n)) (b : B),
        (∑ j ∈ s, Finsupp.single (e j) (x j)) b = ∑ j ∈ s, Finsupp.single (e j) (x j) b := by
      intro s b
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    rw [happly, Finset.sum_eq_single i]
    · simpa [e] using hfb
    · intro j _ hji
      exact Finsupp.single_eq_of_ne (fun h => hji (he_inj h.symm))
    · intro h; exact absurd (Finset.mem_univ i) h

private lemma rank_projSpace_fin (R : Type) [DivisionRing R] (n : ℕ) :
    letI := projSpaceLiner R (Fin n → R)
    rank (Set.univ : Set (ProjSpace R (Fin n → R))) = (n : Cardinal.{0}) := by
  let := projSpaceLiner R (Fin n → R)
  have hB := stdBasis_isRBase R n
  rw [← mk_eq_rank_projSpace_of_isRBase hB]
  have hinj : Function.Injective (fun i : Fin n => Pi.single i (1 : R)) := by
    intro i j hij
    simpa [Pi.single_apply] using congrFun hij i
  rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_fintype, Fintype.card_fin]

private lemma natCard_projSpace_fin (R : Type) [Field R] [Fintype R] (n : ℕ) :
    (Fintype.card R - 1) * Nat.card (ProjSpace R (Fin n → R)) = (Fintype.card R) ^ n - 1 := by
  classical
  have : Finite (ProjSpace R (Fin n → R)) := by
    refine Finite.of_surjective
      (fun v : {v : Fin n → R // v ≠ 0} => projLine (R := R) v.1 v.2) ?_
    rintro ⟨L, b, hb, rfl⟩
    exact ⟨⟨b, hb⟩, rfl⟩
  let := Fintype.ofFinite (ProjSpace R (Fin n → R))
  rw [Nat.card_eq_fintype_card]
  let f : {v : Fin n → R // v ≠ 0} → ProjSpace R (Fin n → R) := fun v => projLine (R := R) v.1 v.2
  have hfib : ∀ L : ProjSpace R (Fin n → R),
      Fintype.card {v : {v : Fin n → R // v ≠ 0} // f v = L} = Fintype.card R - 1 := by
    intro L
    rcases L.2 with ⟨b, hb, hLb⟩
    let g : {r : R // r ≠ 0} → {v : {v : Fin n → R // v ≠ 0} // f v = L} :=
      fun ⟨r, hr⟩ =>
        ⟨⟨r • b, smul_ne_zero hr hb⟩, by
          apply Subtype.ext
          rw [hLb]
          exact le_antisymm
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
              (Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton b)))))
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
              (by
                have hmem : r⁻¹ • (r • b) ∈ Submodule.span R {r • b} :=
                  Submodule.smul_mem _ r⁻¹ (Submodule.subset_span (Set.mem_singleton _))
                rwa [inv_smul_smul₀ hr] at hmem)))⟩
    have hg : Function.Bijective g := by
      constructor
      · rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ h
        have hv : r₁ • b = r₂ • b := congrArg (fun x => x.1.1) h
        have hsub : (r₁ - r₂) • b = 0 := by rw [sub_smul, hv, sub_self]
        exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hb))
      · rintro ⟨⟨v, hv⟩, hfv⟩
        have hvL : v ∈ L.1 := by
          rw [← hfv]
          exact Submodule.subset_span (Set.mem_singleton v)
        rcases Submodule.mem_span_singleton.mp (hLb ▸ hvL) with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => hv (by rw [← hr, h0, zero_smul])
        exact ⟨⟨r, hr0⟩, Subtype.ext (Subtype.ext hr)⟩
    rw [← Fintype.card_congr (Equiv.ofBijective g hg), Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  have hsum : Fintype.card {v : Fin n → R // v ≠ 0} =
      ∑ L : ProjSpace R (Fin n → R), Fintype.card {v : {v : Fin n → R // v ≠ 0} // f v = L} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [mul_comm] at hsum
  rw [← hsum, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fun, Fintype.card_fin]

private lemma not_isAffine_of_isProjective_rank {X : Type} [Liner X]
    (hProj : IsProjective X) (h3 : IsLong X 3)
    (hrk : (3 : Cardinal.{0}) ≤ rank (Set.univ : Set X)) :
    ¬ IsAffine X := by
  intro hAff
  obtain ⟨Λ, hΛ, _, y, _, hyΛ⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hrk
  obtain ⟨o, x, hox, rfl⟩ := hΛ
  have hxy : x ≠ y := fun h =>
    hyΛ (h ▸ (pair_subset_line o x) (Set.mem_insert_of_mem _ rfl))
  obtain ⟨p, hpxy, hpx, hpy⟩ := h3.exists_third_point hxy
  have hpox : p ∉ line o x := by
    intro hp
    have hEq := line_eq_of_mem ((pair_subset_line o x) (Set.mem_insert_of_mem _ rfl)) hp hpx.symm
    have hy : y ∈ line x p := mem_line_right_of_mem hpxy hpx.symm
    exact hyΛ (hEq ▸ hy)
  obtain ⟨u, huoy, hu⟩ := hAff o x y p ⟨hpxy, hpox⟩
  have hdisj : line u p ∩ line o x = ∅ := (hu u huoy).mp rfl
  have hup : u ≠ p := by
    rintro rfl
    have hx : x ∈ line y u := mem_line_left_of_mem hpxy hpy.symm
    have hEq := line_eq_of_mem ((pair_subset_line o y) (Set.mem_insert_of_mem _ rfl)) huoy hpy.symm
    exact hyΛ (mem_line_right_of_mem (hEq ▸ hx) hox)
  have hne : (line u p ∩ line o x).Nonempty := hProj o x y p hpxy u ⟨huoy, hup⟩
  exact Set.not_nonempty_empty (hdisj ▸ hne)

/-- **Exercise 18.7.4.** `ProjSpace (ZMod 2) (Fin 5 → ZMod 2)` and
`ProjSpace (ZMod 5) (Fin 3 → ZMod 5)` are two non-isomorphic finite 3-long Desarguesian
regular proaffine spaces of the same cardinality `31`, and neither is affine (disproving
the second claim of Exercise 18.7.4). -/
theorem exercise_18_7_4 :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI := projSpaceLiner (ZMod 2) (Fin 5 → ZMod 2)
    letI := projSpaceLiner (ZMod 5) (Fin 3 → ZMod 5)
    let X := ProjSpace (ZMod 2) (Fin 5 → ZMod 2)
    let Y := ProjSpace (ZMod 5) (Fin 3 → ZMod 5)
    Finite X ∧ Finite Y ∧
    IsLong X 3 ∧ IsProaffine X ∧ IsRegular X ∧ IsDesarguesian X ∧
    IsLong Y 3 ∧ IsProaffine Y ∧ IsRegular Y ∧ IsDesarguesian Y ∧
    Nat.card X = 31 ∧ Nat.card Y = 31 ∧
    ¬ Nonempty (LinerEquiv X Y) ∧
    ¬ IsAffine X ∧ ¬ IsAffine Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let := projSpaceLiner (ZMod 2) (Fin 5 → ZMod 2)
  let := projSpaceLiner (ZMod 5) (Fin 3 → ZMod 5)
  let X := ProjSpace (ZMod 2) (Fin 5 → ZMod 2)
  let Y := ProjSpace (ZMod 5) (Fin 3 → ZMod 5)
  have hFinX : Finite X :=
    Finite.of_surjective (fun v : {v : Fin 5 → ZMod 2 // v ≠ 0} => projLine (R := ZMod 2) v.1 v.2)
      (fun ⟨_, b, hb, h⟩ => ⟨⟨b, hb⟩, Subtype.ext h.symm⟩)
  have hFinY : Finite Y :=
    Finite.of_surjective (fun v : {v : Fin 3 → ZMod 5 // v ≠ 0} => projLine (R := ZMod 5) v.1 v.2)
      (fun ⟨_, b, hb, h⟩ => ⟨⟨b, hb⟩, Subtype.ext h.symm⟩)
  have hProjX : IsProjective X := projSpaceLiner_isProjective (ZMod 2) (Fin 5 → ZMod 2)
  have hProjY : IsProjective Y := projSpaceLiner_isProjective (ZMod 5) (Fin 3 → ZMod 5)
  have hLongX : IsLong X 3 := projSpaceLiner_isLong_three (ZMod 2) (Fin 5 → ZMod 2)
  have hLongY : IsLong Y 3 := projSpaceLiner_isLong_three (ZMod 5) (Fin 3 → ZMod 5)
  have hrkX : rank (Set.univ : Set X) = (5 : Cardinal.{0}) := rank_projSpace_fin (ZMod 2) 5
  have hrkY : rank (Set.univ : Set Y) = (3 : Cardinal.{0}) := rank_projSpace_fin (ZMod 5) 3
  have hcardX : Nat.card X = 31 := by
    have h := natCard_projSpace_fin (ZMod 2) 5
    simp only [ZMod.card] at h
    norm_num at h
    omega
  have hcardY : Nat.card Y = 31 := by
    have h := natCard_projSpace_fin (ZMod 5) 3
    simp only [ZMod.card] at h
    norm_num at h
    dsimp only [Y]
    omega
  refine ⟨hFinX, hFinY,
    hLongX, isProaffine_of_isProjective hProjX,
    isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjX),
    projSpaceLiner_isDesarguesian _ _,
    hLongY, isProaffine_of_isProjective hProjY,
    isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProjY),
    projSpaceLiner_isDesarguesian _ _,
    hcardX, hcardY, ?_,
    not_isAffine_of_isProjective_rank hProjX hLongX (by rw [hrkX]; norm_num),
    not_isAffine_of_isProjective_rank hProjY hLongY (by rw [hrkY])⟩
  rintro ⟨e⟩
  have heq : rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
    simpa using (e.rank_image (Set.univ : Set X)).symm
  rw [hrkX, hrkY] at heq
  norm_num at heq

end Exercise_18_7_4

end Liner
