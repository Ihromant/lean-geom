import LeanGeom.Liner.Automorphisms
import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.VectorAlgebra

/-!
# Question 19.2.9

Formalization of Question 19.2.9 from *Liner Geometry*:
Let `L` be a line in an affine space `X`. Is there a line affinity `A : L → L` such that
`(A x, A y) ∈ vec y x` for every `x, y ∈ L`?

# Question 19.2.10 and Remark 19.2.11

Formalization of Question 19.2.10 and Remark 19.2.11 from *Liner Geometry*:
- **Question 19.2.10**: Let `X` be an affine space. Is there a dilation `A : X → X` such that
  `(A x, A y) ∈ vec y x` for every `x, y ∈ X`?
- **Remark 19.2.11**: The answer to Question 19.2.10 is affirmative in Thalesian affine spaces
  `X`, witnessed by the central symmetry `H_o : x ↦ o + (-1) · vec o x`.
-/

namespace Liner

universe u

/-- Question 19.2.9: For every line `L` in an affine space `X`, does there exist a line affinity
`A : L ≃ L` such that `(A x, A y) ∈ vec y x` for all `x, y ∈ L`? -/
def Question_19_2_9 : Prop :=
  ∀ (X : Type u) [Liner X], IsAffineSpace X → ∀ L : Set X, IsLine L →
    ∃ A : Equiv.Perm L, IsLineAffinity (equivGraph A) ∧
      ∀ x y : L, ((A x).1, (A y).1) ∈ vec y.1 x.1

/-- Question 19.2.10: For every affine space `X`, does there exist a dilation `A : LinerEquiv X X`
such that `(A x, A y) ∈ vec y x` for all `x, y ∈ X`? -/
def Question_19_2_10 : Prop :=
  ∀ (X : Type u) [Liner X], IsAffineSpace X →
    ∃ A : LinerEquiv X X, IsDilation A ∧ ∀ x y : X, (A x, A y) ∈ vec y x

/-- Remark 19.2.11: In a Thalesian affine space `X`, for any point `o ∈ X`, the homothety
`H_o` with ratio `-1 ∈ Scalar X` is a dilation satisfying `(H_o x, H_o y) ∈ vec y x` for all
`x, y ∈ X`. -/
theorem remark_19_2_11 {X : Type u} [Liner X] (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    ∃ A : LinerEquiv X X, IsDilation A ∧ ∀ x y : X, (A x, A y) ∈ vec y x := by
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  let s : Scalar X := -1
  have hs0 : s.1 ≠ zeroScalar X := by
    intro h
    have hs_eq : s = 0 := Subtype.ext h
    exact (neg_ne_zero.mpr (one_ne_zero (α := Scalar X))) hs_eq
  obtain ⟨o⟩ := hAffSp.nonempty
  let H : LinerEquiv X X := scalarHomothety hAffSp s.2 hs0 o
  have hfun : ∀ a b : X, IsFunVector (vec a b) := fun a b =>
    (isFunVector_vec_iff a b).mpr ((isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh a b)
  have hvec_o : ∀ x : X, vec o (H x) = vec x o := by
    intro x
    have hsmul : vec o (H x) = scalarVecMul s.1 (vec o x) := by
      by_cases hox : o = x
      · subst hox
        have hHo : H o = o := scalarHomothetyFun_self hAffSp s.2 o
        rw [hHo, ← zeroVec_eq_vec hAffSp o, scalarVecMul_zeroVec hAffSp s.2]
      · exact (scalarVecMul_vec hAffSp s.2 (Or.inr (scalarHomothetyFun_mem s.2 hox))).symm
    have hfv : (⟨vec o (H x), hfun o (H x)⟩ : FunVector X) =
        (-1 : Scalar X) • (⟨vec o x, hfun o x⟩ : FunVector X) := Subtype.ext hsmul
    rw [neg_one_smul] at hfv
    have hval : vec o (H x) = relInv (vec o x) := congrArg Subtype.val hfv
    rwa [relInv_vec] at hval
  refine ⟨H, (scalarHomothety_isHomothety hAffSp s.2 hs0 o).1.isDilation, fun x y => ?_⟩
  have hHx_o : vec (H x) o = vec o x := by
    rw [← relInv_vec, hvec_o x, relInv_vec]
  have hHxy : vec (H x) (H y) = vec y x := by
    rw [← vecAdd_vec hAffSp (hfun (H x) o) (hfun o (H y)), hHx_o, hvec_o y,
      vecAdd_comm_of_isThalesian hAffSp hTh ⟨o, x, rfl⟩ ⟨y, o, rfl⟩,
      vecAdd_vec hAffSp (hfun y o) (hfun o x)]
  rw [← hHxy]
  exact mem_vec_self hAffSp (H x) (H y)

end Liner
