import LeanGeom.Liner.PlusAffine.Boolean
import LeanGeom.Liner.Pappian
import LeanGeom.Liner.VectorAlgebra

/-!
# Plus Properties of Prime Affine Spaces (Chapter 36, §36.6)

Formalizes Theorem 36.6.1:
* `isInversivePlus_of_isAssociativePlus`
* `prime_affineSpace_plus_tfae` (Thm 36.6.1)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Every associative-plus affine space is inversive-plus. -/
theorem isInversivePlus_of_isAssociativePlus (hAffSp : IsAffineSpace X)
    (hAssoc : IsAssociativePlus X) : IsInversivePlus X := by
  have hall := (isAssociativePlus_iff_forall_ternar_isAssoc hAffSp).mp hAssoc
  refine ((inversivePlus_tfae hAffSp).out 3 1).mp ?_
  intro P hP B a
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hLoop := (B.toTernar hAP).operations_properties.1
  obtain ⟨b, hb, _⟩ := hLoop.2.1 a (B.oDiag hAP)
  refine ⟨b, fun x => ?_⟩
  rw [← hall P hP B b a x, hb]
  exact (hLoop.1 x).1

/-- Theorem 36.6.1: For every affine space `X` of prime order `p`, the following eight conditions
are equivalent:
1. `IsPappian X`
2. `IsDesarguesian X`
3. `IsThalesian X`
4. `IsTranslationLiner X`
5. `IsDirTranslation X`
6. `IsCommutativePlus X`
7. `IsAssociativePlus X`
8. `IsInversivePlus X` -/
theorem prime_affineSpace_plus_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) :
    List.TFAE
      [ IsPappian X,
        IsDesarguesian X,
        IsThalesian X,
        IsTranslationLiner X,
        IsDirTranslation X,
        IsCommutativePlus X,
        IsAssociativePlus X,
        IsInversivePlus X ] := by
  have hLF : LineFinite X := by
    intro L hL
    have hmk : #L = (p : Cardinal.{u}) := h2.mk_line hL
    exact Set.finite_coe_iff.mp
      (Cardinal.lt_aleph0_iff_finite.mp (by rw [hmk]; exact Cardinal.natCast_lt_aleph0))
  have hPrime := prime_affineSpace_tfae hAffSp hp h2
  tfae_have 1 ↔ 2 := isPappian_iff_isDesarguesian_of_lineFinite_isAffine hAffSp.isAffine hLF
  tfae_have 2 ↔ 3 := hPrime.out 1 2
  tfae_have 3 ↔ 4 := hPrime.out 2 3
  tfae_have 4 ↔ 5 := hPrime.out 3 4
  tfae_have 3 → 6 := isCommutativePlus_of_isThalesian hAffSp
  tfae_have 6 → 7 := isAssociativePlus_of_isCommutativePlus hAffSp
  tfae_have 7 → 8 := isInversivePlus_of_isAssociativePlus hAffSp
  tfae_have 8 → 5 := by
    intro hInv
    have hAssoc : IsAssociativePlus X := by
      rw [isAssociativePlus_iff_forall_ternar_isAssoc hAffSp]
      intro P hP B x y z
      have hCyc := isCyclicSubgroupOp_plus_of_isInversivePlus_prime_order hAffSp hInv hp h2 P hP B
      exact hCyc.1.2.2 x trivial y trivial z trivial
    have h2' : IsKBalancedWith X 2 ((p ^ 1 : ℕ) : Cardinal.{u}) := by simpa using h2
    exact isDirTranslation_of_isAssociativePlus_prime_pow hAffSp hAssoc hp h2'
  tfae_finish

end Liner
