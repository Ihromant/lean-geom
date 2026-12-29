import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Playfair
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Completion
import LeanGeom.Liner.BruckRyser.Squares
import LeanGeom.Liner.BruckRyser.MatrixPerturb

/-!
# The Bruck–Ryser Theorem (Chapter 26, §26.5)

Formalization of:
- **Theorem 26.5.1 (Bruck–Ryser, 1949):** If `n ≡ 1` or `2 (mod 4)` is the order of a
  projective plane, then `n` is a sum of two integer squares.
- **Corollary 26.5.2:** If `n ≡ 1` or `2 (mod 4)` is the order of an affine liner of rank
  at least `3`, then `n` is a sum of two integer squares.
- **Corollary 26.5.3:** There is no affine or projective plane of order `6`.
-/

namespace Liner

open scoped Cardinal

/-- Block-diagonal `(4 * m) × (4 * m)` matrix built from `m` copies of `eulerFourMatrix b`. -/
private def blockEulerMatrix {R : Type*} [CommRing R] (m : ℕ) (b : Fin 4 → R) :
    Matrix (Fin (4 * m)) (Fin (4 * m)) R :=
  Matrix.of fun i j =>
    if i.1 / 4 = j.1 / 4 then
      eulerFourMatrix b ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩ ⟨j.1 % 4, Nat.mod_lt _ (by decide)⟩
    else 0

private lemma blockEulerMatrix_norm_sq {R : Type*} [CommRing R] (m : ℕ) (b : Fin 4 → R)
    (z : Fin (4 * m) → R) :
    ∑ j : Fin (4 * m), (Matrix.vecMul z (blockEulerMatrix m b) j) ^ 2 =
      (∑ k : Fin 4, b k ^ 2) * ∑ i : Fin (4 * m), z i ^ 2 := by
  let e : Fin m × Fin 4 ≃ Fin (4 * m) :=
    { toFun := fun p => ⟨4 * p.1.1 + p.2.1, by omega⟩
      invFun := fun i => (⟨i.1 / 4, by omega⟩, ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨⟨q, hq⟩, ⟨r, hr⟩⟩ => by
        ext <;> dsimp <;> omega
      right_inv := fun ⟨i, hi⟩ => by
        ext; dsimp; omega }
  have hvec : ∀ (q : Fin m) (r : Fin 4),
      Matrix.vecMul z (blockEulerMatrix m b) (e (q, r)) =
        Matrix.vecMul (fun k : Fin 4 => z (e (q, k))) (eulerFourMatrix b) r := by
    intro q r
    simp only [Matrix.vecMul, dotProduct]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hq_only : ∀ q' : Fin m,
        (∑ k : Fin 4, z (e (q', k)) * blockEulerMatrix m b (e (q', k)) (e (q, r))) =
          if q' = q then ∑ k : Fin 4, z (e (q, k)) * eulerFourMatrix b k r else 0 := by
      intro q'
      by_cases hqq : q' = q
      · subst hqq
        rw [ite_eq_left rfl]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdiv : (4 * q'.1 + k.1) / 4 = (4 * q'.1 + r.1) / 4 := by omega
        have hmod1 : (4 * q'.1 + k.1) % 4 = k.1 := by omega
        have hmod2 : (4 * q'.1 + r.1) % 4 = r.1 := by omega
        simp only [blockEulerMatrix, Matrix.of_apply, e, Equiv.coe_fn_mk, hdiv, ↓reduceIte]
        congr 2 <;> exact Fin.ext (by assumption)
      · rw [ite_eq_right hqq]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hdiv : (4 * q'.1 + k.1) / 4 ≠ (4 * q.1 + r.1) / 4 := by
          have hne : q'.1 ≠ q.1 := fun h => hqq (Fin.ext h)
          omega
        simp only [blockEulerMatrix, Matrix.of_apply, e, Equiv.coe_fn_mk, hdiv, ↓reduceIte,
          mul_zero]
    simp only [hq_only, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  calc ∑ j : Fin (4 * m), (Matrix.vecMul z (blockEulerMatrix m b) j) ^ 2
      = ∑ p : Fin m × Fin 4, (Matrix.vecMul z (blockEulerMatrix m b) (e p)) ^ 2 :=
        (e.sum_comp _).symm
    _ = ∑ q : Fin m, ∑ r : Fin 4,
          (Matrix.vecMul (fun k : Fin 4 => z (e (q, k))) (eulerFourMatrix b) r) ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        rw [hvec q r]
    _ = ∑ q : Fin m, (∑ k : Fin 4, z (e (q, k)) ^ 2) * (∑ k : Fin 4, b k ^ 2) := by
        refine Finset.sum_congr rfl fun q _ => eulerFourMatrix_norm_sq _ b
    _ = (∑ k : Fin 4, b k ^ 2) * ∑ q : Fin m, ∑ k : Fin 4, z (e (q, k)) ^ 2 := by
        rw [← Finset.sum_mul, mul_comm]
    _ = (∑ k : Fin 4, b k ^ 2) * ∑ i : Fin (4 * m), z i ^ 2 := by
        congr 1
        exact (Fintype.sum_prod_type (fun p => z (e p) ^ 2)).symm.trans
          (e.sum_comp (fun i => z i ^ 2))

/-- **Theorem 26.5.1 (Bruck–Ryser, 1949).**
If `n ≡ 1` or `2 (mod 4)` is the order of a projective plane, then `n` is a sum of
two integer squares. -/
theorem bruck_ryser {X : Type u} [Liner X] {n : ℕ}
    (hPlane : IsPlaneLiner X) (hOrd : HasProjectiveOrder X n)
    (hmod : n % 4 = 1 ∨ n % 4 = 2) : IsSumTwoSq n := by
  have hn_pos : 0 < n := by omega
  set v : ℕ := n ^ 2 + n + 1
  have hv_mod : (v + 1) % 4 = 0 := by
    set q := n / 4
    rcases hmod with h | h
    · have : v + 1 = 4 * (4 * q ^ 2 + 3 * q + 1) := by
        have hn : n = 4 * q + 1 := by omega
        dsimp only [v]; rw [hn]; ring
      omega
    · have : v + 1 = 4 * (4 * q ^ 2 + 5 * q + 2) := by
        have hn : n = 4 * q + 2 := by omega
        dsimp only [v]; rw [hn]; ring
      omega
  set m : ℕ := (v + 1) / 4
  have h4m : 4 * m = v + 1 := by omega
  have hmkX : #X = (v : Cardinal.{u}) := by
    have hgeom := (mk_eq_geom_sum_of_hasProjectiveOrder hOrd hPlane).1
    have hsum : ∑ k ∈ Finset.range 3, n ^ k = v := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, v]
      ring
    rwa [hsum] at hgeom
  have hlt : ((n + 1 : ℕ) : Cardinal.{u}) < #X := by
    rw [hmkX]
    exact_mod_cast (by dsimp only [v]; nlinarith : n + 1 < v)
  have hinc := balanced2_incidence_equations hOrd.2 hlt
  have hXne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h0 : #X = 0 := Cardinal.mk_eq_zero X
    rw [h0] at hmkX
    have hv0 : v = 0 := by exact_mod_cast hmkX.symm
    omega
  obtain ⟨x₀⟩ := hXne
  have hlines_through : #(linesInThrough Set.univ x₀) = ((n + 1 : ℕ) : Cardinal.{u}) := by
    have h1 := hinc.1 x₀
    rw [hmkX, cardSubOne_nat] at h1
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub] at h1
    have hEq : (1 : Cardinal.{u}) + (n : Cardinal.{u}) * #(linesInThrough Set.univ x₀) =
        1 + (n : Cardinal.{u}) * ((n + 1 : ℕ) : Cardinal.{u}) := by
      rw [← h1]
      exact_mod_cast (by dsimp only [v]; ring : v = 1 + n * (n + 1))
    exact cardinal_one_add_mul_left_cancel (by exact_mod_cast hn_pos.ne') hEq
      (Or.inl Cardinal.natCast_lt_aleph0)
  have hmkL : #(allLines X) = (v : Cardinal.{u}) := by
    have h3 := hinc.2.2 x₀
    rw [hmkX, hlines_through] at h3
    have hEq : #(allLines X) * ((n + 1 : ℕ) : Cardinal.{u}) =
        (v : Cardinal.{u}) * ((n + 1 : ℕ) : Cardinal.{u}) := by
      rw [mul_comm, h3]
    exact cardinal_mul_right_cancel (by exact_mod_cast (Nat.succ_ne_zero n)) hEq
      (Or.inl Cardinal.natCast_lt_aleph0)
  have hEquivP : Nonempty (Fin v ≃ X) := by
    have h : Nonempty (ULift.{u} (Fin v) ≃ X) := by
      rw [← Cardinal.eq, Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, hmkX]
    exact h.map fun e => Equiv.ulift.symm.trans e
  have hEquivL : Nonempty (Fin v ≃ allLines X) := by
    have h : Nonempty (ULift.{u} (Fin v) ≃ allLines X) := by
      rw [← Cardinal.eq, Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, hmkL]
    exact h.map fun e => Equiv.ulift.symm.trans e
  obtain ⟨eP⟩ := hEquivP
  obtain ⟨eL⟩ := hEquivL
  classical
  let A : Matrix (Fin v) (Fin v) ℚ :=
    Matrix.of fun i j => if eP j ∈ (eL i).1 then 1 else 0
  have hrow_dot : ∀ i k : Fin v,
      ∑ j : Fin v, A i j * A k j = if i = k then (n : ℚ) + 1 else 1 := by
    intro i k
    have hLi : IsLine (eL i).1 := (eL i).2
    have hLk : IsLine (eL k).1 := (eL k).2
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      have hsum : ∑ j : Fin v, A i j * A i j =
          ((Finset.univ.filter (fun j : Fin v => eP j ∈ (eL i).1)).card : ℚ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [A, Matrix.of_apply]
        split_ifs <;> norm_num
      rw [hsum]
      have hcard_eq : (Finset.univ.filter (fun j : Fin v => eP j ∈ (eL i).1)).card = n + 1 := by
        have hmk : #((eL i).1) = ((n + 1 : ℕ) : Cardinal.{u}) := hOrd.2.mk_line hLi
        have heq : Cardinal.lift.{u}
            #(Finset.univ.filter (fun j : Fin v => eP j ∈ (eL i).1)) =
            #((eL i).1) := by
          rw [← Cardinal.mk_uLift]
          refine Cardinal.mk_congr
            { toFun := fun j => ⟨eP j.down.1, (Finset.mem_filter.mp j.down.2).2⟩
              invFun := fun p => ⟨⟨eP.symm p.1,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩⟩
              left_inv := fun j => by ext; simp
              right_inv := fun p => by ext; simp }
        rw [Cardinal.mk_coe_finset, Cardinal.lift_natCast] at heq
        exact_mod_cast heq.trans hmk
      rw [hcard_eq]
      push_cast
      ring
    · rw [ite_eq_right hik]
      have hneL : (eL i).1 ≠ (eL k).1 := fun h => hik (eL.injective (Subtype.ext h))
      have hinter : ((eL i).1 ∩ (eL k).1).Nonempty :=
        hOrd.1.inter_nonempty_of_subset_plane ⟨isFlat_univ, hPlane⟩ hLi hLk
          (Set.subset_univ _) (Set.subset_univ _)
      rcases hinter with ⟨p, hp⟩
      let j₀ : Fin v := eP.symm p
      have hj₀ : eP j₀ ∈ (eL i).1 ∧ eP j₀ ∈ (eL k).1 := by
        simpa [j₀] using hp
      have huniq : ∀ j : Fin v, eP j ∈ (eL i).1 → eP j ∈ (eL k).1 → j = j₀ := by
        intro j hji hjk
        by_contra hjne
        have hpne : eP j ≠ eP j₀ := fun h => hjne (eP.injective h)
        exact hneL (hLi.eq_of_mem_two hLk hji hj₀.1 hjk hj₀.2 hpne)
      rw [Finset.sum_eq_single j₀]
      · simp only [A, Matrix.of_apply, hj₀.1, hj₀.2, ↓reduceIte, mul_one]
      · intro j _ hjne
        dsimp only [A, Matrix.of_apply]
        by_cases hji : eP j ∈ (eL i).1
        · have hjk : eP j ∉ (eL k).1 := fun h => hjne (huniq j hji h)
          simp only [hji, hjk, ↓reduceIte, mul_zero]
        · simp only [hji, ↓reduceIte, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  have hnormA : ∀ x : Fin v → ℚ,
      ∑ j : Fin v, (Matrix.vecMul x A j) ^ 2 =
        (n : ℚ) * (∑ i : Fin v, x i ^ 2) + (∑ i : Fin v, x i) ^ 2 := by
    intro x
    have h1 : ∑ j : Fin v, (Matrix.vecMul x A j) ^ 2 =
        ∑ i : Fin v, ∑ k : Fin v, x i * x k * (∑ j : Fin v, A i j * A k j) := by
      simp_rw [Matrix.vecMul, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    simp_rw [hrow_dot]
    have h2 : ∀ i k : Fin v,
        x i * x k * (if i = k then (n : ℚ) + 1 else 1) =
          (if i = k then (n : ℚ) * x i ^ 2 else 0) + x i * x k := by
      intro i k
      split_ifs with hik
      · subst hik; ring
      · ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Finset.mul_sum, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hAdet : A.det ≠ 0 := by
    let f : (Fin v → ℚ) →ₗ[ℚ] (Fin v → ℚ) := Matrix.toLin' A.transpose
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hvec0 : Matrix.vecMul x A = 0 := by
        ext j
        have := congrFun hx j
        simpa [f, Matrix.toLin'_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using
          this
      have hnorm0 : (n : ℚ) * (∑ i : Fin v, x i ^ 2) + (∑ i : Fin v, x i) ^ 2 = 0 := by
        rw [← hnormA x, hvec0]
        simp
      have hsum_nonneg : 0 ≤ ∑ i : Fin v, x i ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg (x i)
      have hsq_nonneg : 0 ≤ (∑ i : Fin v, x i) ^ 2 := sq_nonneg _
      have hn_qpos : (0 : ℚ) < n := Nat.cast_pos.mpr hn_pos
      have hsum0 : ∑ i : Fin v, x i ^ 2 = 0 := by nlinarith
      ext i
      have hi0 : x i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp hsum0 i
          (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi0
    have hf_bij : Function.Bijective f :=
      ⟨hf_inj, LinearMap.injective_iff_surjective.mp hf_inj⟩
    let e := LinearEquiv.ofBijective f hf_bij
    let Ainv : Matrix (Fin v) (Fin v) ℚ := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : Ainv * A.transpose = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      refine LinearMap.ext fun x => ?_
      change (Matrix.toLin' Ainv) (e x) = x
      rw [show Matrix.toLin' Ainv = e.symm.toLinearMap from Matrix.toLin'_toMatrix' _]
      exact e.symm_apply_apply x
    have hdet_mul : Ainv.det * A.det = 1 := by
      have := congrArg Matrix.det hmul
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one hdet_mul
  rcases lagrange_four_squares n with ⟨b₀, b₁, b₂, b₃, hb⟩
  let b : Fin 4 → ℚ := ![b₀, b₁, b₂, b₃]
  have hb_sum : ∑ k : Fin 4, b k ^ 2 = (n : ℚ) := by
    simp only [Fin.sum_univ_four, b, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact_mod_cast hb.symm
  let B : Matrix (Fin (v + 1)) (Fin (v + 1)) ℚ :=
    Matrix.reindex (finCongr h4m) (finCongr h4m) (blockEulerMatrix m b)
  have hnormB : ∀ z : Fin (v + 1) → ℚ,
      ∑ j : Fin (v + 1), (Matrix.vecMul z B j) ^ 2 = (n : ℚ) * ∑ i : Fin (v + 1), z i ^ 2 := by
    intro z
    let z' : Fin (4 * m) → ℚ := z ∘ finCongr h4m
    have h1 : ∀ j : Fin (4 * m),
        Matrix.vecMul z B (finCongr h4m j) = Matrix.vecMul z' (blockEulerMatrix m b) j := by
      intro j
      simp only [Matrix.vecMul, dotProduct, B, Matrix.reindex_apply, Matrix.submatrix_apply, z',
        Function.comp_apply]
      rw [← (finCongr h4m).sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    calc ∑ j : Fin (v + 1), (Matrix.vecMul z B j) ^ 2
        = ∑ j : Fin (4 * m), (Matrix.vecMul z B (finCongr h4m j)) ^ 2 :=
          ((finCongr h4m).sum_comp _).symm
      _ = ∑ j : Fin (4 * m), (Matrix.vecMul z' (blockEulerMatrix m b) j) ^ 2 :=
          Finset.sum_congr rfl fun j _ => by rw [h1 j]
      _ = (∑ k : Fin 4, b k ^ 2) * ∑ i : Fin (4 * m), z' i ^ 2 :=
          blockEulerMatrix_norm_sq m b z'
      _ = (n : ℚ) * ∑ i : Fin (v + 1), z i ^ 2 := by
          rw [hb_sum]
          congr 1
          exact (finCongr h4m).sum_comp (fun i => z i ^ 2)
  let B' : Matrix (Fin v) (Fin v) ℚ := Matrix.of fun i j => B i.castSucc j.castSucc
  rcases exists_sign_vec_det_sub_mul_ne_zero A B' hAdet with ⟨s, hs, hCdet⟩
  let C : Matrix (Fin v) (Fin v) ℚ := Matrix.of fun i j => A i j - s j * B' i j
  have hCunit : IsUnit C.det := isUnit_iff_ne_zero.mpr hCdet
  let y : Fin v → ℚ := fun j => s j * B (Fin.last v) j.castSucc
  let x : Fin v → ℚ := Matrix.vecMul y C⁻¹
  have hxC : Matrix.vecMul x C = y := by
    dsimp only [x]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul C hCunit, Matrix.vecMul_one]
  let z : Fin (v + 1) → ℚ := Fin.snoc x 1
  have hxA_eq : ∀ j : Fin v,
      Matrix.vecMul x A j = s j * Matrix.vecMul z B j.castSucc := by
    intro j
    have hj := congrFun hxC j
    have hsplit : Matrix.vecMul z B j.castSucc =
        (∑ i : Fin v, x i * B' i j) + B (Fin.last v) j.castSucc := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, z, Fin.snoc_castSucc,
        Fin.snoc_last, one_mul, B', Matrix.of_apply]
    have hsub : Matrix.vecMul x C j =
        Matrix.vecMul x A j - s j * ∑ i : Fin v, x i * B' i j := by
      simp only [Matrix.vecMul, dotProduct, C, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    dsimp only [y] at hj
    linarith
  have hsq_eq : ∑ j : Fin v, (Matrix.vecMul x A j) ^ 2 =
      ∑ j : Fin v, (Matrix.vecMul z B j.castSucc) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxA_eq j, mul_pow]
    have hs2 : s j ^ 2 = 1 := by
      rcases hs j with h | h <;> rw [h] <;> norm_num
    rw [hs2, one_mul]
  set q : ℚ := Matrix.vecMul z B (Fin.last v)
  have hB_split : ∑ j : Fin (v + 1), (Matrix.vecMul z B j) ^ 2 =
      (∑ j : Fin v, (Matrix.vecMul x A j) ^ 2) + q ^ 2 := by
    rw [Fin.sum_univ_castSucc, hsq_eq]
  have hz_norm : ∑ i : Fin (v + 1), z i ^ 2 = (∑ i : Fin v, x i ^ 2) + 1 := by
    simp only [Fin.sum_univ_castSucc, z, Fin.snoc_castSucc, Fin.snoc_last, one_pow]
  have hn_rat : (n : ℚ) = q ^ 2 + (∑ i : Fin v, x i) ^ 2 := by
    have h1 := hnormB z
    rw [hB_split, hz_norm, hnormA x] at h1
    linarith
  exact (isSumTwoSq_iff_rat n).mpr ⟨q, ∑ i : Fin v, x i, hn_rat⟩

/-- **Corollary 26.5.2.** If `n ≡ 1` or `2 (mod 4)` is the order of an affine liner `X`
of rank `≥ 3`, then `n` is a sum of two integer squares. -/
theorem bruck_ryser_affine {X : Type u} [Liner X] {n : ℕ}
    (hAff : IsAffine X) (hrank : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    (hOrd : IsKBalancedWith X 2 (n : Cardinal.{u}))
    (hmod : n % 4 = 1 ∨ n % 4 = 2) : IsSumTwoSq n := by
  by_cases hn5 : n < 5
  · have hcases : n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨1, 0, by norm_num⟩
    · exact ⟨1, 1, by norm_num⟩
  · have h4 : IsLong X 4 := fun L hL => by
      rw [hOrd.mk_line hL]
      exact_mod_cast (by omega : 4 ≤ n)
    have hPlayReg := isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff
    rcases exists_plane_of_three_le_rank_univ hrank with ⟨P, hP⟩
    have hP2 : IsKBalancedWith P 2 (n : Cardinal.{u}) := hOrd.subliner_two hP.1
    have hP4 : IsLong P 4 := fun L hL => by
      rw [hP2.mk_line hL]
      exact_mod_cast (by omega : 4 ≤ n)
    have hP3 : IsLong P 3 := fun L hL => le_trans (by norm_num) (hP4 L hL)
    have hPAff : IsAffine P := by
      intro o x y p hp
      have hp' : p.1 ∈ line x.1 y.1 \ line o.1 x.1 := by
        refine ⟨?_, ?_⟩
        · have : p.1 ∈ Subtype.val '' (line x y : Set P) := ⟨p, hp.1, rfl⟩
          rwa [val_image_line_of_isFlat hP.1] at this
        · intro hmem
          apply hp.2
          rw [← val_image_line_of_isFlat hP.1] at hmem
          rcases hmem with ⟨q, hq, hqp⟩
          exact Subtype.ext hqp ▸ hq
      rcases hAff o.1 x.1 y.1 p.1 hp' with ⟨u, hu, huniq⟩
      have huP : u ∈ P := hP.1 o.1 o.2 y.1 y.2 hu
      refine ⟨⟨u, huP⟩, ?_, ?_⟩
      · rw [← val_image_line_of_isFlat hP.1] at hu
        rcases hu with ⟨q, hq, hqu⟩
        have hq_eq : q = ⟨u, huP⟩ := Subtype.ext hqu
        exact hq_eq ▸ hq
      · intro v hv
        have hv' : v.1 ∈ line o.1 y.1 := by
          rw [← val_image_line_of_isFlat hP.1]
          exact ⟨v, hv, rfl⟩
        rw [Subtype.ext_iff]
        dsimp only
        rw [huniq v.1 hv']
        constructor
        · intro hdisj
          ext q
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hq1 hq2
          have hq1' : q.1 ∈ line v.1 p.1 := by
            rw [← val_image_line_of_isFlat hP.1]; exact ⟨q, hq1, rfl⟩
          have hq2' : q.1 ∈ line o.1 x.1 := by
            rw [← val_image_line_of_isFlat hP.1]; exact ⟨q, hq2, rfl⟩
          exact not_mem_of_inter_eq_empty hdisj hq1' hq2'
        · intro hdisj
          ext q
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hq1 hq2
          have hqP : q ∈ P := hP.1 o.1 o.2 x.1 x.2 hq2
          have hq1' : (⟨q, hqP⟩ : P) ∈ line v p := by
            rw [← val_image_line_of_isFlat hP.1] at hq1
            rcases hq1 with ⟨w, hw, hwq⟩
            have hw_eq : w = ⟨q, hqP⟩ := Subtype.ext hwq
            exact hw_eq ▸ hw
          have hq2' : (⟨q, hqP⟩ : P) ∈ line o x := by
            rw [← val_image_line_of_isFlat hP.1] at hq2
            rcases hq2 with ⟨w, hw, hwq⟩
            have hw_eq : w = ⟨q, hqP⟩ := Subtype.ext hwq
            exact hw_eq ▸ hw
          exact not_mem_of_inter_eq_empty hdisj hq1' hq2'
    have hPPlayReg := isPlayfair_and_isRegular_of_isLong_four_isAffine hP4 hPAff
    have hCR : IsCompletelyRegular P :=
      isCompletelyRegular_of_isAffine_of_isRegular hPAff hPPlayReg.2
    let : Liner (SpreadCompletion P) := spreadCompletionLiner hCR.1
    have hYProj : IsProjective (SpreadCompletion P) :=
      (projective_tfae.out 5 4).mp hCR.2
    have hPne : Nonempty P := by
      rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨_, _, _, x, hxP, _⟩
      exact ⟨⟨x, hxP⟩⟩
    have hPC : IsProjectiveCompletion (Set.range (Sum.inl : P → SpreadCompletion P)) :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hPne (Or.inl hP3)
    have hY3 : IsLong (SpreadCompletion P) 3 := hPC.1.1
    have hYBal : IsKBalanced (SpreadCompletion P) 2 :=
      isKBalanced_two_of_isLong_three_and_isProjective hY3 hYProj
    rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L₀, hL₀, hL₀P, _, _, _⟩
    let L : Set P := (Subtype.val : P → X) ⁻¹' L₀
    have hL : IsLine L := by
      rcases hL₀ with ⟨a, b, hab, rfl⟩
      have haP : a ∈ P := hL₀P (pair_subset_line a b (by simp))
      have hbP : b ∈ P := hL₀P (pair_subset_line a b (by simp))
      exact ⟨⟨a, haP⟩, ⟨b, hbP⟩, fun h => hab (congrArg Subtype.val h),
        (line_subliner_eq_preimage ⟨a, haP⟩ ⟨b, hbP⟩).symm⟩
    have hLspread : IsSpreadingLine L :=
      ((isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine).mp
        ⟨hPPlayReg.2, hPPlayReg.1⟩).2 L hL
    have hL' : IsLine (insert (Sum.inr (Boundary.ofSpreading hLspread) : SpreadCompletion P)
        (Sum.inl '' L)) :=
      spreadCompletion_line_of_isSpreadingLine hCR.1 hLspread
    have hL'_mk : #(insert (Sum.inr (Boundary.ofSpreading hLspread) : SpreadCompletion P)
        (Sum.inl '' L) : Set (SpreadCompletion P)) = ((n + 1 : ℕ) : Cardinal.{u}) := by
      have hnotmem : (Sum.inr (Boundary.ofSpreading hLspread) : SpreadCompletion P) ∉
          Sum.inl '' L := by
        rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr h
      rw [Cardinal.mk_insert hnotmem, Cardinal.mk_image_eq Sum.inl_injective, hP2.mk_line hL]
      push_cast
      rfl
    have hYOrd : HasProjectiveOrder (SpreadCompletion P) n := by
      refine ⟨hYProj, ?_⟩
      rcases hYBal with ⟨μ, hμ⟩
      have hμ_eq : μ = ((n + 1 : ℕ) : Cardinal.{u}) := (hμ.mk_line hL').symm.trans hL'_mk
      rwa [← hμ_eq]
    have hEx : HasExchange X :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hPlayReg.2).1).2
    have hPrank : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hEx _)]
      exact hP.2
    let eInl : LinerEquiv P (Set.range (Sum.inl : P → SpreadCompletion P)) :=
      { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
        invFun := fun y => y.2.choose
        left_inv := fun x =>
          Sum.inl_injective (Exists.choose_spec (⟨x, rfl⟩ : ∃ a : P,
          (Sum.inl a : SpreadCompletion P) = Sum.inl x))
        right_inv := fun y => Subtype.ext y.2.choose_spec
        map_L_iff := by
          intro a b c
          constructor
          · intro h
            by_cases hac : a = c
            · subst hac
              have : (Sum.inl a : SpreadCompletion P) = Sum.inl b :=
                congrArg Subtype.val (Liner.identity h)
              rw [← Sum.inl_injective this]
              exact refl_left a a
            · have hline : IsLine (line (Sum.inl a : SpreadCompletion P) (Sum.inl c)) :=
                ⟨Sum.inl a, Sum.inl c, fun hEq => hac (Sum.inl_injective hEq), rfl⟩
              have hne : ((Sum.inl : P → SpreadCompletion P) ⁻¹'
                  line (Sum.inl a) (Sum.inl c)).Nonempty :=
                ⟨a, refl_left _ _⟩
              have hpre := (spreadCompletion_line_inter_carrier hCR.1 hline hne).1
              have ha : a ∈ (Sum.inl : P → SpreadCompletion P) ⁻¹'
                  line (Sum.inl a) (Sum.inl c) := refl_left _ _
              have hc : c ∈ (Sum.inl : P → SpreadCompletion P) ⁻¹'
                  line (Sum.inl a) (Sum.inl c) := refl_right _ _
              have hb : b ∈ (Sum.inl : P → SpreadCompletion P) ⁻¹'
                  line (Sum.inl a) (Sum.inl c) := h
              rwa [← hpre.line_eq ha hc hac] at hb
          · intro h
            by_cases hac : a = c
            · subst hac
              rw [Liner.identity h]
              exact refl_left _ _
            · have hsp : IsSpreadingLine (line a c) :=
                ((isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine).mp
                  ⟨hPPlayReg.2, hPPlayReg.1⟩).2 (line a c) ⟨a, c, hac, rfl⟩
              have hline := spreadCompletion_line_of_isSpreadingLine hCR.1 hsp
              have ha : (Sum.inl a : SpreadCompletion P) ∈
                  insert (Sum.inr (Boundary.ofSpreading hsp)) (Sum.inl '' line a c) :=
                Set.mem_insert_of_mem _ ⟨a, refl_left a c, rfl⟩
              have hc : (Sum.inl c : SpreadCompletion P) ∈
                  insert (Sum.inr (Boundary.ofSpreading hsp)) (Sum.inl '' line a c) :=
                Set.mem_insert_of_mem _ ⟨c, refl_right a c, rfl⟩
              have hb : (Sum.inl b : SpreadCompletion P) ∈
                  insert (Sum.inr (Boundary.ofSpreading hsp)) (Sum.inl '' line a c) :=
                Set.mem_insert_of_mem _ ⟨b, h, rfl⟩
              have heq := hline.line_eq ha hc (fun hEq => hac (Sum.inl_injective hEq))
              rw [← heq] at hb
              exact hb }
    have hRange3 : IsLong (Set.range (Sum.inl : P → SpreadCompletion P)) 3 := by
      intro S hS
      have hpre : IsLine (eInl.symm '' S) := (eInl.symm.isLine_image_iff S).mpr hS
      have hmk : #S = #(eInl.symm '' S) := (Cardinal.mk_image_eq eInl.symm.injective).symm
      rw [hmk]
      exact hP3 _ hpre
    have hYPlane : IsPlaneLiner (SpreadCompletion P) := by
      unfold IsPlaneLiner
      rw [← rank_eq_of_isProjectiveCompletion hPC hRange3]
      have hEq : rank (Set.univ : Set (Set.range (Sum.inl : P → SpreadCompletion P))) =
          rank (Set.univ : Set P) := by
        have himg : eInl '' (Set.univ : Set P) = Set.univ :=
          Set.image_univ_of_surjective eInl.surjective
        rw [← himg, eInl.rank_image]
      rw [hEq, hPrank]
    exact bruck_ryser hYPlane hYOrd hmod

/-- `6` is not a sum of two integer squares. -/
lemma not_isSumTwoSq_six : ¬ IsSumTwoSq 6 := by
  rintro ⟨a, b, h⟩
  norm_num at h
  have ha1 : -2 ≤ a := by by_contra hc; have : a ≤ -3 := (by omega); nlinarith
  have ha2 : a ≤ 2 := by by_contra hc; have : 3 ≤ a := (by omega); nlinarith
  have hb1 : -2 ≤ b := by by_contra hc; have : b ≤ -3 := (by omega); nlinarith
  have hb2 : b ≤ 2 := by by_contra hc; have : 3 ≤ b := (by omega); nlinarith
  interval_cases a <;> interval_cases b <;> norm_num at h

/-- **Corollary 26.5.3.** There is no projective plane of order `6`, and no affine liner
of rank `≥ 3` and order `6`. -/
theorem no_plane_of_order_six {X : Type u} [Liner X] :
    ¬ (IsPlaneLiner X ∧ HasProjectiveOrder X 6) ∧
      ¬ (IsAffine X ∧ (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) ∧
        IsKBalancedWith X 2 (6 : Cardinal.{u})) :=
  ⟨fun ⟨hP, hO⟩ => not_isSumTwoSq_six (bruck_ryser hP hO (Or.inr rfl)),
   fun ⟨hA, hR, hO⟩ => not_isSumTwoSq_six (bruck_ryser_affine hA hR hO (Or.inr rfl))⟩

end Liner
