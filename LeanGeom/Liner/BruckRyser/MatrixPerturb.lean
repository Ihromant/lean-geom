import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Perturbations of Invertible Matrices (Chapter 26, §26.4)

Formalization of Lemma 26.4.1 (nonvanishing of multilinear polynomials on `{-1, 1}^v`)
and Theorem 26.4.2 (invertible sign-vector perturbations of matrices).
-/

namespace Liner

/-- **Lemma 26.4.1.** For any `v : ℕ` and family `c : Finset (Fin v) → K` with `c ∅ ≠ 0`,
there exists a sign vector `x : Fin v → K` with entries in `{-1, 1}` such that
`∑ S, c S * ∏ i ∈ S, x i ≠ 0`. -/
theorem exists_sign_vec_multilinear_ne_zero {K : Type*} [Field K] [CharZero K]
    {v : ℕ} (c : Finset (Fin v) → K) (hc0 : c ∅ ≠ 0) :
    ∃ x : Fin v → K, (∀ i, x i = 1 ∨ x i = -1) ∧
      ∑ S : Finset (Fin v), c S * ∏ i ∈ S, x i ≠ 0 := by
  induction v with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton, Finset.prod_empty, mul_one]
    exact hc0
  | succ v ih =>
    let c₀ : Finset (Fin v) → K := fun S => c (S.map Fin.castSuccEmb)
    let c₁ : Finset (Fin v) → K := fun S => c (insert (Fin.last v) (S.map Fin.castSuccEmb))
    have hc₀ : c₀ ∅ ≠ 0 := by
      dsimp only [c₀]
      rwa [Finset.map_empty]
    rcases ih c₀ hc₀ with ⟨x, hx, ha⟩
    set a : K := ∑ S : Finset (Fin v), c₀ S * ∏ i ∈ S, x i
    set b : K := ∑ S : Finset (Fin v), c₁ S * ∏ i ∈ S, x i
    have hxv_ex : ∃ xv : K, (xv = 1 ∨ xv = -1) ∧ a + xv * b ≠ 0 := by
      by_cases h1 : a + 1 * b ≠ 0
      · exact ⟨1, Or.inl rfl, h1⟩
      · refine ⟨-1, Or.inr rfl, ?_⟩
        push Not at h1
        intro h2
        have h2a : (2 : K) * a = 0 := by
          calc (2 : K) * a = (a + 1 * b) + (a + (-1) * b) := by ring
            _ = 0 + 0 := by rw [h1, h2]
            _ = 0 := add_zero 0
        have h2ne : (2 : K) ≠ 0 := two_ne_zero
        exact ha ((mul_eq_zero.mp h2a).resolve_left h2ne)
    rcases hxv_ex with ⟨xv, hxv, hab⟩
    let x' : Fin (v + 1) → K := Fin.snoc x xv
    refine ⟨x', ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [x', Fin.snoc_last]; exact hxv
      · intro j; simp only [x', Fin.snoc_castSucc]; exact hx j
    · have hnot_mem : ∀ S : Finset (Fin v), Fin.last v ∉ S.map Fin.castSuccEmb := by
        intro S hmem
        rcases Finset.mem_map.mp hmem with ⟨j, -, hj⟩
        exact Fin.castSucc_ne_last j hj
      have hsplit :=
        (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin (v + 1))))
          (fun S => Fin.last v ∈ S) (fun S => c S * ∏ i ∈ S, x' i)).symm
      have hsum0 :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (v + 1)) => Fin.last v ∉ S),
            c S * ∏ i ∈ S, x' i = a := by
        symm
        refine Finset.sum_nbij (fun S => S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_
        · intro S _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_mem S⟩
        · intro S₁ _ S₂ _ hEq
          exact Finset.map_injective Fin.castSuccEmb hEq
        · intro T hT
          have hTnot : Fin.last v ∉ T := (Finset.mem_filter.mp hT).2
          refine ⟨Finset.univ.filter (fun j : Fin v => j.castSucc ∈ T), Finset.mem_univ _, ?_⟩
          ext i
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨j, hj, rfl⟩; exact hj
          · intro hi
            refine Fin.lastCases ?_ ?_ i hi
            · intro hlast; exact absurd hlast hTnot
            · intro j hj; exact ⟨j, hj, rfl⟩
        · intro S _
          dsimp only [c₀, x']
          rw [Finset.prod_map]
          congr 1
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
      have hsum1 :
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (v + 1)) => Fin.last v ∈ S),
            c S * ∏ i ∈ S, x' i = xv * b := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun S => insert (Fin.last v) (S.map Fin.castSuccEmb)) ?_ ?_ ?_ ?_
        · intro S _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩
        · intro S₁ _ S₂ _ hEq
          have herase : (insert (Fin.last v) (S₁.map Fin.castSuccEmb)).erase (Fin.last v) =
              (insert (Fin.last v) (S₂.map Fin.castSuccEmb)).erase (Fin.last v) :=
            congrArg (fun T => T.erase (Fin.last v)) hEq
          rw [Finset.erase_insert (hnot_mem S₁), Finset.erase_insert (hnot_mem S₂)] at herase
          exact Finset.map_injective Fin.castSuccEmb herase
        · intro T hT
          have hTin : Fin.last v ∈ T := (Finset.mem_filter.mp hT).2
          refine ⟨Finset.univ.filter (fun j : Fin v => j.castSucc ∈ T), Finset.mem_univ _, ?_⟩
          ext i
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.castSuccEmb_apply]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact hTin
            · exact hj
          · intro hi
            refine Fin.lastCases ?_ ?_ i hi
            · intro _; exact Or.inl rfl
            · intro j hj; exact Or.inr ⟨j, hj, rfl⟩
        · intro S _
          dsimp only [c₁]
          rw [Finset.prod_insert (hnot_mem S), Finset.prod_map]
          have hlast : x' (Fin.last v) = xv := by simp only [x', Fin.snoc_last]
          have hprod : ∏ j ∈ S, x' (Fin.castSuccEmb j) = ∏ j ∈ S, x j :=
            Finset.prod_congr rfl fun j _ => by
              simp only [x', Fin.castSuccEmb_apply, Fin.snoc_castSucc]
          rw [hlast, hprod]
          ring
      rw [hsplit, hsum1, hsum0, add_comm]
      exact hab

/-- **Theorem 26.4.2.** For any `v : ℕ`, invertible matrix `A`, and matrix `B` over a
characteristic-zero field `K`, there exists a sign vector `x : Fin v → K` with entries in
`{-1, 1}` such that the perturbed matrix `(A i j - x j * B i j)` is invertible. -/
theorem exists_sign_vec_det_sub_mul_ne_zero {K : Type*} [Field K] [CharZero K]
    {v : ℕ} (A B : Matrix (Fin v) (Fin v) K) (hA : A.det ≠ 0) :
    ∃ x : Fin v → K, (∀ i, x i = 1 ∨ x i = -1) ∧
      (Matrix.of fun i j => A i j - x j * B i j).det ≠ 0 := by
  let c : Finset (Fin v) → K := fun S =>
    ∑ σ : Equiv.Perm (Fin v),
      Equiv.Perm.sign σ • ((∏ i ∈ S, (-B (σ i) i)) * (∏ i ∈ Finset.univ \ S, A (σ i) i))
  have hc0 : c ∅ ≠ 0 := by
    have hEq : c ∅ = A.det := by
      dsimp only [c]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.prod_empty, Finset.sdiff_empty, one_mul]
    rw [hEq]
    exact hA
  rcases exists_sign_vec_multilinear_ne_zero c hc0 with ⟨x, hx, hsum⟩
  refine ⟨x, hx, ?_⟩
  have hdet : (Matrix.of fun i j => A i j - x j * B i j).det =
      ∑ S : Finset (Fin v), c S * ∏ i ∈ S, x i := by
    rw [Matrix.det_apply]
    have hterm : ∀ σ : Equiv.Perm (Fin v),
        Equiv.Perm.sign σ • ∏ i : Fin v, (A (σ i) i - x i * B (σ i) i) =
          ∑ S : Finset (Fin v),
            (Equiv.Perm.sign σ •
              ((∏ i ∈ S, (-B (σ i) i)) * (∏ i ∈ Finset.univ \ S, A (σ i) i))) *
              ∏ i ∈ S, x i := by
      intro σ
      have hprod : ∏ i : Fin v, (A (σ i) i - x i * B (σ i) i) =
          ∏ i : Fin v, (x i * (-B (σ i) i) + A (σ i) i) :=
        Finset.prod_congr rfl fun i _ => by ring
      rw [hprod, Finset.prod_add, Finset.powerset_univ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, smul_mul_assoc]
      congr 1
      ring
    calc ∑ σ : Equiv.Perm (Fin v),
            Equiv.Perm.sign σ • ∏ i : Fin v, (Matrix.of fun i j => A i j - x j * B i j) (σ i) i
        = ∑ σ : Equiv.Perm (Fin v),
            ∑ S : Finset (Fin v),
              (Equiv.Perm.sign σ •
                ((∏ i ∈ S, (-B (σ i) i)) * (∏ i ∈ Finset.univ \ S, A (σ i) i))) *
                ∏ i ∈ S, x i := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          simpa only [Matrix.of_apply] using hterm σ
      _ = ∑ S : Finset (Fin v),
            ∑ σ : Equiv.Perm (Fin v),
              (Equiv.Perm.sign σ •
                ((∏ i ∈ S, (-B (σ i) i)) * (∏ i ∈ Finset.univ \ S, A (σ i) i))) *
                ∏ i ∈ S, x i := Finset.sum_comm
      _ = ∑ S : Finset (Fin v), c S * ∏ i ∈ S, x i := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_mul]
  rw [hdet]
  exact hsum

end Liner
