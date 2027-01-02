import LeanGeom.Liner.TernarGeom.PlusGeom
import LeanGeom.Liner.TernarGeom.PlusGroup
import LeanGeom.Liner.TernarGeom.PulsGeom
import LeanGeom.Liner.TernarGeom.PulsGroup
import LeanGeom.Liner.TernarGeom.DotGeom

/-!
# Geometry of Operations in Ternars (Chapter 35, §35.1–35.5) — Topic Barrel

Re-exports all submodules of `LeanGeom/Liner/TernarGeom/`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`.
Notation in statements below: `pt x y` abbreviates `(B.coordChart hAP).symm (x, y)`
(which is a `private abbrev` in each geometry file).

---

## 1. `LeanGeom.Liner.TernarGeom.PlusGeom` (§35.1)

* `lemma isSubparallel_line_diag_iff (hAP : IsAffinePlane X) (B : AffineBase X) (p q : X) :`
  `IsSubparallel (line p q) (B.diag hAP) ↔`
  `  parallelThrough hAP (B.isLine_diag hAP) p = parallelThrough hAP (B.isLine_diag hAP) q`
* `lemma line_mem_parallelClass_diag_iff (hAP : IsAffinePlane X) (B : AffineBase X) (p q : X) :`
  `line p q ∈ parallelClass (B.diag hAP) ↔ p ≠ q ∧ IsSubparallel (line p q) (B.diag hAP)`
* `lemma plus_eq_iff_isSubparallel (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a b c : B.diag hAP) :`
  `(B.toTernar hAP).plus a b = c ↔`
  `  IsSubparallel (line ((B.coordChart hAP).symm (a, c))`
  `    ((B.coordChart hAP).symm (B.oDiag hAP, b))) (B.diag hAP)`
* `theorem plus_isInvertible_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.1.1, 1-based):
  1. `IsInvertibleOp (B.toTernar hAP).plus (B.oDiag hAP)`
  2. `∀ x y : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `  ((B.coordChart hAP).symm (y, B.oDiag hAP))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))`
     `  ((B.coordChart hAP).symm (B.oDiag hAP, y))) (B.diag hAP)`
  3. `∀ x y : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `  ((B.coordChart hAP).symm (y, B.oDiag hAP))) (B.diag hAP) ↔`
     `IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))`
     `  ((B.coordChart hAP).symm (B.oDiag hAP, y))) (B.diag hAP)`
* `theorem plus_isRightInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.1.2, 1-based):
  1. `IsRightInversiveOp (B.toTernar hAP).plus`
  2. `∀ x s t : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `  ((B.coordChart hAP).symm (s, t))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))`
     `  ((B.coordChart hAP).symm (t, s))) (B.diag hAP)`
  3. `∀ x y s t : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (x, y))`
     `  ((B.coordChart hAP).symm (s, t))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (y, x))`
     `  ((B.coordChart hAP).symm (t, s))) (B.diag hAP)`
* `theorem plus_isLeftInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.1.3, 1-based):
  1. `IsLeftInversiveOp (B.toTernar hAP).plus`
  2. `∀ x y z s : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (x, B.oDiag hAP))`
     `  ((B.coordChart hAP).symm (B.oDiag hAP, y))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, z))`
     `  ((B.coordChart hAP).symm (y, s))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, s))`
     `  ((B.coordChart hAP).symm (x, z))) (B.diag hAP)`
  3. `∀ a b x y s t : B.diag hAP,`
     `line ((B.coordChart hAP).symm (a, x)) ((B.coordChart hAP).symm (B.oDiag hAP, y)) ∈`
     `  parallelClass (B.diag hAP) →`
     `line ((B.coordChart hAP).symm (B.oDiag hAP, x)) ((B.coordChart hAP).symm (b, y)) ∈`
     `  parallelClass (B.diag hAP) →`
     `line ((B.coordChart hAP).symm (B.oDiag hAP, s)) ((B.coordChart hAP).symm (b, t)) ∈`
     `  parallelClass (B.diag hAP) →`
     `line ((B.coordChart hAP).symm (a, s)) ((B.coordChart hAP).symm (B.oDiag hAP, t)) ∈`
     `  parallelClass (B.diag hAP)`
* `theorem plus_isAssoc_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.1.4, 1-based):
  1. `IsAssocOp (B.toTernar hAP).plus`
  2. `∀ x y p q s : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `  ((B.coordChart hAP).symm (x, p))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (y, q))`
     `  ((B.coordChart hAP).symm (p, s))) (B.diag hAP) →`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, q))`
     `  ((B.coordChart hAP).symm (x, s))) (B.diag hAP)`
  3. `∀ a b c d α β γ δ : B.diag hAP,`
     `line ((B.coordChart hAP).symm (a, c)) ((B.coordChart hAP).symm (α, γ)) ∈`
     `  parallelClass (B.diag hAP) →`
     `line ((B.coordChart hAP).symm (b, c)) ((B.coordChart hAP).symm (β, γ)) ∈`
     `  parallelClass (B.diag hAP) →`
     `line ((B.coordChart hAP).symm (b, d)) ((B.coordChart hAP).symm (β, δ)) ∈`
     `  parallelClass (B.diag hAP) →`
     `line ((B.coordChart hAP).symm (a, d)) ((B.coordChart hAP).symm (α, δ)) ∈`
     `  parallelClass (B.diag hAP)`
* `theorem plus_isComm_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.1.6, 1-based):
  1. `IsCommOp (B.toTernar hAP).plus`
  2. `∀ x y z : B.diag hAP,`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `  ((B.coordChart hAP).symm (y, z))) (B.diag hAP) ↔`
     `IsSubparallel (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `  ((B.coordChart hAP).symm (x, z))) (B.diag hAP)`
* `theorem plus_isBoolean_iff (hAP : IsAffinePlane X) (B : AffineBase X) :` (Prop 35.1.7)
  `IsBooleanOp (B.toTernar hAP).plus (B.oDiag hAP) ↔`
  `  ∀ x : B.diag hAP,`
  `    IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
  `        ((B.coordChart hAP).symm (x, B.oDiag hAP)))`
  `      (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
  `        ((B.coordChart hAP).symm (x, x)))`
* `theorem exists_booleanParallelogram_of_even_order_plus_invertible [Finite X]` (Cor 35.1.8)
  `(hAP : IsAffinePlane X) (B : AffineBase X) (heven : Even (Nat.card (B.diag hAP)))`
  `(hinv : IsInvertibleOp (B.toTernar hAP).plus (B.oDiag hAP)) :`
  `(∃ a : B.diag hAP, a ≠ B.oDiag hAP ∧ (B.toTernar hAP).plus a a = B.oDiag hAP) ∧`
  `  ∃ p q r s : X, IsBooleanParallelogram p q r s`

---

## 2. `LeanGeom.Liner.TernarGeom.PlusGroup` (§35.2)

* `noncomputable def AffineBase.horizDir (hAP : IsAffinePlane X) (B : AffineBase X) : Boundary X`
  (`Boundary.ofSpreading ((isAffineSpace_of_isPlayfair_isPlaneLiner ...).isSpreadingLine`
  `B.isLine_horizAxis)`)
* `noncomputable def AffineBase.vertDir (hAP : IsAffinePlane X) (B : AffineBase X) : Boundary X`
  (`Boundary.ofSpreading ((isAffineSpace_of_isPlayfair_isPlaneLiner ...).isSpreadingLine`
  `B.isLine_vertAxis)`)
* `lemma AffineBase.diag_not_mem_horizDir (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `B.diag hAP ∉ (B.horizDir hAP).1`
* `lemma AffineBase.diag_not_mem_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `B.diag hAP ∉ (B.vertDir hAP).1`
* `lemma AffineBase.horizDir_ne_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `B.horizDir hAP ≠ B.vertDir hAP`
* `lemma AffineBase.dirLine_horizDir (hAP : IsAffinePlane X) (B : AffineBase X) (p : X) :`
  `dirLine p (B.horizDir hAP) = B.horizLine hAP p`
* `lemma AffineBase.dirLine_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) (p : X) :`
  `dirLine p (B.vertDir hAP) = B.vertLine hAP p`
* `lemma AffineBase.plus_isQuasigroupOp (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `IsQuasigroupOp (B.toTernar hAP).plus`
* `noncomputable def AffineBase.plusRightShift (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a : B.diag hAP) : Equiv.Perm (B.diag hAP) := rightShiftEquiv (B.plus_isQuasigroupOp hAP) a`
* `@[simp] lemma AffineBase.plusRightShift_apply (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a x : B.diag hAP) : B.plusRightShift hAP a x = (B.toTernar hAP).plus x a`
* `theorem plusRightShift_eq_dirProj (hAP : IsAffinePlane X) (B : AffineBase X)` (Thm 35.2.1 (1))
  `(a : B.diag hAP) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let D := parallelThrough hAP (B.isLine_diag hAP) ((B.coordChart hAP).symm (B.oDiag hAP, a));`
  `B.plusRightShift hAP a =`
  `  (dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hD.1`
  `    (B.diag_not_mem_vertDir hAP) hDv).trans`
  `  (dirProjEquiv hAffSp hAP.isPlaneLiner hD.1 (B.isLine_diag hAP)`
  `    hDh (B.diag_not_mem_horizDir hAP))`
* `theorem dirProj_eq_plusRightShift (hAP : IsAffinePlane X) (B : AffineBase X)` (Thm 35.2.1 (2))
  `{L : Set X} (hL : L ∈ parallelClass (B.diag hAP)) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let T := (dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hL.1`
  `    (B.diag_not_mem_vertDir hAP) hLv).trans`
  `  (dirProjEquiv hAffSp hAP.isPlaneLiner hL.1 (B.isLine_diag hAP)`
  `    hLh (B.diag_not_mem_horizDir hAP));`
  `T = B.plusRightShift hAP (T (B.oDiag hAP))`
* `theorem symSharpUV_eq_range_plusRightShift (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `symSharpUV hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)`
  `  (B.diag_not_mem_horizDir hAP) (B.diag_not_mem_vertDir hAP) =`
  `Set.range (B.plusRightShift hAP)` (Thm 35.2.1 (3))
* `theorem plus_isRightInversive_iff_symSharpUV_inv (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let S := symSharpUV hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)`
  `  (B.diag_not_mem_horizDir hAP) (B.diag_not_mem_vertDir hAP);`
  `IsRightInversiveOp (B.toTernar hAP).plus ↔ S = S⁻¹` (Thm 35.2.1 (4))
* `theorem plus_isAssoc_tfae_symSharpUV (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let S := symSharpUV hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)`
  `  (B.diag_not_mem_horizDir hAP) (B.diag_not_mem_vertDir hAP);`
  `List.TFAE` (Thm 35.2.1 (5), 1-based):
  1. `IsAssocOp (B.toTernar hAP).plus`
  2. `∃ H : Subgroup (Equiv.Perm (B.diag hAP)), (H : Set (Equiv.Perm (B.diag hAP))) = S`
  3. `(∃ H : Subgroup (Equiv.Perm (B.diag hAP)), (H : Set (Equiv.Perm (B.diag hAP))) = S) ∧`
     `∀ a b : B.diag hAP,`
     `  (B.plusRightShift hAP ((B.toTernar hAP).plus a b))⁻¹ =`
     `    (B.plusRightShift hAP a)⁻¹ * (B.plusRightShift hAP b)⁻¹`

---

## 3. `LeanGeom.Liner.TernarGeom.PulsGeom` (§35.3)

* `lemma puls_eq_iff_isParallel (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a b c : B.diag hAP) :`
  `(B.toTernar hAP).puls a b = c ↔`
  `  IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
  `      ((B.coordChart hAP).symm (B.eDiag hAP, a)))`
  `    (line ((B.coordChart hAP).symm (B.oDiag hAP, b))`
  `      ((B.coordChart hAP).symm (B.eDiag hAP, c)))`
* `theorem puls_isInvertible_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.3.1, 1-based):
  1. `IsInvertibleOp (B.toTernar hAP).puls (B.oDiag hAP)`
  2. `∀ x y : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) ↔`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, y)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))`
  3. `∀ x y : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, y)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))`
* `theorem puls_isLeftInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.3.2, 1-based):
  1. `IsLeftInversiveOp (B.toTernar hAP).puls`
  2. `∀ x z s : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, z))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, s))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, s))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, z)))`
* `theorem puls_isRightInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.3.3, 1-based):
  1. `IsRightInversiveOp (B.toTernar hAP).puls`
  2. `∀ x y z s : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, z)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, s))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, s)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, z)))`
* `theorem puls_isAssoc_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.3.4, 1-based):
  1. `IsAssocOp (B.toTernar hAP).puls`
  2. `∀ x y a b c : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, y)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, a))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, b))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, c))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, a))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, y)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, c))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, b)))`
  3. `∀ a b c α β γ : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, a))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, b)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, α))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, β))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, c))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, a)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, γ))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, α))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, c))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, b)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, γ))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, β)))`
* `theorem puls_isComm_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.3.5, 1-based):
  1. `IsCommOp (B.toTernar hAP).puls`
  2. `∀ x y z : B.diag hAP,`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, y))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, z))) →`
     `IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, y)))`
     `  (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
     `    ((B.coordChart hAP).symm (B.eDiag hAP, z)))`
* `lemma puls_self_eq_zero_iff (hAP : IsAffinePlane X) (B : AffineBase X) (x : B.diag hAP) :`
  `(B.toTernar hAP).puls x x = B.oDiag hAP ↔`
  `  IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
  `      ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
  `    (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
  `      ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))` (Lem 35.3.6)
* `theorem puls_isBoolean_iff (hAP : IsAffinePlane X) (B : AffineBase X) :` (Prop 35.3.7)
  `IsBooleanOp (B.toTernar hAP).puls (B.oDiag hAP) ↔`
  `  ∀ x : B.diag hAP,`
  `    IsParallel (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))`
  `        ((B.coordChart hAP).symm (B.eDiag hAP, x)))`
  `      (line ((B.coordChart hAP).symm (B.oDiag hAP, x))`
  `        ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))`
* `theorem exists_booleanParallelogram_of_even_order_puls_invertible [Finite X]` (Cor 35.3.8)
  `(hAP : IsAffinePlane X) (B : AffineBase X) (heven : Even (Nat.card (B.diag hAP)))`
  `(hinv : IsInvertibleOp (B.toTernar hAP).puls (B.oDiag hAP)) :`
  `(∃ a : B.diag hAP, a ≠ B.oDiag hAP ∧ (B.toTernar hAP).puls a a = B.oDiag hAP) ∧`
  `  ∃ p q r s : X, IsBooleanParallelogram p q r s`

---

## 4. `LeanGeom.Liner.TernarGeom.PulsGroup` (§35.4)

* `lemma AffineBase.puls_isQuasigroupOp (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `IsQuasigroupOp (B.toTernar hAP).puls`
* `noncomputable def AffineBase.pulsLeftShift (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a : B.diag hAP) : Equiv.Perm (B.diag hAP) := leftShiftEquiv (B.puls_isQuasigroupOp hAP) a`
* `@[simp] lemma AffineBase.pulsLeftShift_apply (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a x : B.diag hAP) : B.pulsLeftShift hAP a x = (B.toTernar hAP).puls a x`
* `lemma AffineBase.vertAxis_mem_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `line B.o B.w ∈ (B.vertDir hAP).1`
* `lemma AffineBase.vertLine_e_mem_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `B.vertLine hAP (B.eDiag hAP).1 ∈ (B.vertDir hAP).1`
* `noncomputable def AffineBase.slopeDir (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a : B.diag hAP) : Boundary X`
  (`Boundary.ofSpreading ((isAffineSpace_of_isPlayfair_isPlaneLiner ...).isSpreadingLine`
  `(B.isLine_slopeLine hAP a))`)
* `lemma AffineBase.slopeDir_ne_vertDir (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a : B.diag hAP) : B.slopeDir hAP a ≠ B.vertDir hAP`
* `theorem pulsLeftShift_eq_dirProj (hAP : IsAffinePlane X) (B : AffineBase X)` (Thm 35.4.1 (1))
  `(a : B.diag hAP) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `B.pulsLeftShift hAP a =`
  `  ((dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)`
  `      (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh).trans`
  `    (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)`
  `      (boundary_isLine_of_mem hU) hVd hUd)).trans`
  `    (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)`
  `      (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP))`
* `theorem dirProj_eq_pulsLeftShift (hAP : IsAffinePlane X) (B : AffineBase X)` (Thm 35.4.1 (2))
  `{d : Boundary X} (hd : d ≠ B.vertDir hAP) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let T := ((dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)`
  `    (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh).trans`
  `  (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)`
  `    (boundary_isLine_of_mem hU) hVd hUd)).trans`
  `  (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)`
  `    (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP));`
  `T = B.pulsLeftShift hAP (T (B.oDiag hAP))`
* `theorem symDelta_eq_range_pulsLeftShift (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `symDelta hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP) (B.isLine_diag hAP)`
  `  (B.diag_not_mem_horizDir hAP) (B.vertLine_e_mem_vertDir hAP)`
  `  (B.vertAxis_mem_vertDir hAP) = Set.range (B.pulsLeftShift hAP)` (Thm 35.4.1 (3))
* `theorem puls_isLeftInversive_tfae_symDelta (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let SU := symSharpHL hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU) hVU hUh;`
  `let SΔ := symDelta hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP) (B.isLine_diag hAP)`
  `  (B.diag_not_mem_horizDir hAP) hU hV;`
  `List.TFAE` (Thm 35.4.1 (4), 1-based):
  1. `IsLeftInversiveOp (B.toTernar hAP).puls`
  2. `SU = SU⁻¹`
  3. `SΔ = SΔ⁻¹`
* `theorem puls_isAssoc_tfae_symDelta (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner;`
  `let SU := symSharpHL hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU) hVU hUh;`
  `let SΔ := symDelta hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP) (B.isLine_diag hAP)`
  `  (B.diag_not_mem_horizDir hAP) hU hV;`
  `List.TFAE` (Thm 35.4.1 (5), 1-based):
  1. `IsAssocOp (B.toTernar hAP).puls`
  2. `∃ H : Subgroup (Equiv.Perm (B.vertLine hAP (B.eDiag hAP).1)), (H : Set _) = SU`
  3. `∃ H : Subgroup (Equiv.Perm (B.diag hAP)), (H : Set _) = SΔ`

---

## 5. `LeanGeom.Liner.TernarGeom.DotGeom` (§35.5)

* `abbrev AffineBase.diagUnits (hAP : IsAffinePlane X) (B : AffineBase X) : Type u :=`
  `{x : B.diag hAP // x ≠ B.oDiag hAP}`
* `noncomputable def AffineBase.eDiagUnit (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `B.diagUnits hAP := ⟨B.eDiag hAP, (B.oDiag_ne_eDiag hAP).symm⟩`
* `noncomputable def AffineBase.dotUnit (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(x y : B.diagUnits hAP) : B.diagUnits hAP := ⟨(B.toTernar hAP).dot x.1 y.1, ...⟩`
* `lemma AffineBase.dotUnit_isLoop (hAP : IsAffinePlane X) (B : AffineBase X) :`
  `IsLoop (B.dotUnit hAP) (B.eDiagUnit hAP)`
* `lemma dot_eq_iff_mem_line (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(x y z : B.diag hAP) :`
  `(B.toTernar hAP).dot x y = z ↔`
  `  (B.coordChart hAP).symm (x, z) ∈ line B.o ((B.coordChart hAP).symm (B.eDiag hAP, y))`
* `lemma o_mem_line_pt_iff (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a c α γ : B.diagUnits hAP) :`
  `B.o ∈ line ((B.coordChart hAP).symm (a.1, c.1)) ((B.coordChart hAP).symm (α.1, γ.1)) ↔`
  `  a ≠ α ∧ ∃ k : B.diagUnits hAP, B.dotUnit hAP a k = c ∧ B.dotUnit hAP α k = γ`
* `lemma o_mem_line_pt_e_iff (hAP : IsAffinePlane X) (B : AffineBase X)`
  `(a c y : B.diagUnits hAP) :`
  `B.o ∈ line ((B.coordChart hAP).symm (a.1, c.1))`
  `    ((B.coordChart hAP).symm (B.eDiag hAP, y.1)) ↔`
  `  a ≠ B.eDiagUnit hAP ∧ B.dotUnit hAP a y = c`
* `theorem dot_isInvertible_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.5.1, 1-based):
  1. `IsInvertibleOp (B.dotUnit hAP) (B.eDiagUnit hAP)`
  2. `∀ x y : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (B.eDiag hAP, x.1))`
     `  ((B.coordChart hAP).symm (y.1, B.eDiag hAP)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, B.eDiag hAP))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, y.1))`
  3. `∀ x y : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, B.eDiag hAP))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, y.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (B.eDiag hAP, x.1))`
     `  ((B.coordChart hAP).symm (y.1, B.eDiag hAP))`
* `theorem dot_isRightInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.5.2, 1-based):
  1. `IsRightInversiveOp (B.dotUnit hAP)`
  2. `∀ x y z : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (B.eDiag hAP, x.1))`
     `  ((B.coordChart hAP).symm (y.1, z.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, B.eDiag hAP))`
     `  ((B.coordChart hAP).symm (z.1, y.1))`
  3. `∀ a b α β : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (a.1, b.1))`
     `  ((B.coordChart hAP).symm (α.1, β.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (b.1, a.1))`
     `  ((B.coordChart hAP).symm (β.1, α.1))`
* `theorem dot_isLeftInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.5.3, 1-based):
  1. `IsLeftInversiveOp (B.dotUnit hAP)`
  2. `∀ x x' y z : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (B.eDiag hAP, x.1))`
     `  ((B.coordChart hAP).symm (x'.1, B.eDiag hAP)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, z.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, y.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (x'.1, y.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, z.1))`
* `theorem dot_isAssoc_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.5.4, 1-based):
  1. `IsAssocOp (B.dotUnit hAP)`
  2. `∀ x y z p q s : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, p.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, y.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (y.1, q.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, z.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (p.1, s.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, z.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, s.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, q.1))`
  3. `∀ a b c d α β γ δ : B.diagUnits hAP,`
     `B.o ∈ line ((B.coordChart hAP).symm (a.1, c.1))`
     `  ((B.coordChart hAP).symm (α.1, γ.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (a.1, d.1))`
     `  ((B.coordChart hAP).symm (α.1, δ.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (b.1, c.1))`
     `  ((B.coordChart hAP).symm (β.1, γ.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (b.1, d.1))`
     `  ((B.coordChart hAP).symm (β.1, δ.1))`
* `theorem dot_isComm_tfae (hAP : IsAffinePlane X) (B : AffineBase X) : List.TFAE`
  (Prop 35.5.8, 1-based):
  1. `IsCommOp (B.dotUnit hAP)`
  2. `∀ x y z : B.diagUnits hAP,`
     `x ≠ B.eDiagUnit hAP → y ≠ B.eDiagUnit hAP → z ≠ B.eDiagUnit hAP →`
     `B.o ∈ line ((B.coordChart hAP).symm (x.1, z.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, y.1)) →`
     `B.o ∈ line ((B.coordChart hAP).symm (y.1, z.1))`
     `  ((B.coordChart hAP).symm (B.eDiag hAP, x.1))`
-/
