import LeanGeom.Liner.PulsAffine.Commutative
import LeanGeom.Liner.PulsAffine.Inversive
import LeanGeom.Liner.PlusAffine.Prime

/-!
# Puls Properties of Prime Affine Spaces (Chapter 37, §37.6)

Formalization of Theorem 37.6.1.
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- Every associative-puls affine space is inversive-puls. -/
theorem isInversivePuls_of_isAssociativePuls (hAffSp : IsAffineSpace X)
    (hAssoc : IsAssociativePuls X) : IsInversivePuls X := by
  refine ((inversivePuls_tfae hAffSp).out 2 1).mp ?_
  intro P hP B
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hA : IsAssocOp (B.toTernar hAP).puls :=
    (isAssociativePuls_iff_forall_ternar_isAssoc hAffSp).mp hAssoc P hP B
  have hL := (B.toTernar hAP).operations_properties.2.1
  intro a
  obtain ⟨b, hba⟩ := (hL.2.1 a (B.toTernar hAP).zero).exists
  obtain ⟨c, hac⟩ := (hL.2.2 a (B.toTernar hAP).zero).exists
  have hbc : b = c := calc
    b = (B.toTernar hAP).puls b (B.toTernar hAP).zero := (hL.1 b).2.symm
    _ = (B.toTernar hAP).puls b ((B.toTernar hAP).puls a c) := by rw [hac]
    _ = (B.toTernar hAP).puls ((B.toTernar hAP).puls b a) c := (hA b a c).symm
    _ = (B.toTernar hAP).puls (B.toTernar hAP).zero c := by rw [hba]
    _ = c := (hL.1 c).1
  refine ⟨b, fun x => ⟨?_, ?_⟩⟩
  · rw [← hA b a x, hba, (hL.1 x).1]
  · rw [hA x a b, hbc, hac, (hL.1 x).2]

/-- **Theorem 37.6.1.** For every prime affine space `X`, the following twelve conditions
are equivalent:
1. `X` is Pappian;
2. `X` is Desarguesian;
3. `X` is Thalesian;
4. `X` is translation;
5. `X` is `∂`-translation;
6. `X` is commutative-plus;
7. `X` is associative-plus;
8. `X` is inversive-plus;
9. `X` is commutative-puls;
10. `X` is associative-puls;
11. `X` is inversive-puls;
12. `X` is left-inversive-puls. -/
theorem prime_affineSpace_puls_tfae (hAffSp : IsAffineSpace X) {p : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 (p : Cardinal.{u})) : List.TFAE [
      IsPappian X,
      IsDesarguesian X,
      IsThalesian X,
      IsTranslationLiner X,
      IsDirTranslation X,
      IsCommutativePlus X,
      IsAssociativePlus X,
      IsInversivePlus X,
      IsCommutativePuls X,
      IsAssociativePuls X,
      IsInversivePuls X,
      IsLeftInversivePuls X] := by
  have h8 := prime_affineSpace_plus_tfae hAffSp hp h2
  tfae_have 1 ↔ 2 := h8.out 1 2
  tfae_have 2 ↔ 3 := h8.out 2 3
  tfae_have 3 ↔ 4 := h8.out 3 4
  tfae_have 4 ↔ 5 := h8.out 4 5
  tfae_have 5 ↔ 6 := h8.out 5 6
  tfae_have 6 ↔ 7 := h8.out 6 7
  tfae_have 7 ↔ 8 := h8.out 7 8
  tfae_have 3 → 9 := isCommutativePuls_of_isThalesian hAffSp
  tfae_have 9 → 10 := isAssociativePuls_of_isCommutativePuls hAffSp
  tfae_have 10 → 11 := isInversivePuls_of_isAssociativePuls hAffSp
  tfae_have 11 → 12 := fun h => h.1
  tfae_have 12 → 5 := by
    intro hLI
    have hAssoc : IsAssociativePuls X := by
      rw [isAssociativePuls_iff_forall_ternar_isAssoc hAffSp]
      intro P hP B
      have hCyc := isCyclicSubgroupOp_puls_of_isLeftInversivePuls_prime_order
        hAffSp hLI hp h2 P hP B
      intro x y z
      exact hCyc.1.2.2 x (Set.mem_univ x) y (Set.mem_univ y) z (Set.mem_univ z)
    exact isDirTranslation_of_isAssociativePuls_prime_pow hAffSp hAssoc hp
      (by simpa [pow_one] using h2 : IsKBalancedWith X 2 ((p ^ 1 : ℕ) : Cardinal.{u}))
  tfae_finish

end Liner
