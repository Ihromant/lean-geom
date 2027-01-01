import LeanGeom.Liner.ProjectivePlanes.Duality
import LeanGeom.Liner.ProjectivePlanes.ProjectiveBase
import LeanGeom.Liner.ProjectivePlanes.PlusPulsDuality
import LeanGeom.Liner.ProjectivePlanes.CentralAxial
import LeanGeom.Liner.ProjectivePlanes.PointLineTransitivity
import LeanGeom.Liner.ProjectivePlanes.Transitivity
import LeanGeom.Liner.ProjectivePlanes.AlgebraGeometry
import LeanGeom.Liner.ProjectivePlanes.Moufang

/-!
# Projective Planes and Their Ternars (Chapter 34, §34.1–§34.7)

Topic barrel re-exporting projective planes, duality, projective bases, plus/puls duality,
central/axial automorphisms, `(p, L)`-transitivity, algebra-vs-geometry characterizations,
and Moufang projective planes.

## API Index

### `Duality.lean` (§34.1)
* `def IsProjectivePlane (P : Type u) [Liner P] : Prop :=`
    `IsLong P 3 ∧ IsProjective P ∧ IsPlaneLiner P` (Def 34.1.1)
* `lemma IsProjectivePlane.isLong_three {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : IsLong P 3`
* `lemma IsProjectivePlane.isProjective {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : IsProjective P`
* `lemma IsProjectivePlane.isPlaneLiner {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : IsPlaneLiner P`
* `lemma IsProjectivePlane.isPlane_univ {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : IsPlane (Set.univ : Set P)`
* `lemma IsProjectivePlane.isRanked {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : IsRanked P`
* `lemma IsProjectivePlane.hasExchange {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : HasExchange P`
* `lemma IsProjectivePlane.isKRanked_three {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : IsKRanked P 3`
* `lemma LinerEquiv.isProjectivePlane_iff {P Q : Type u} [Liner P] [Liner Q]`
    `(e : LinerEquiv P Q) : IsProjectivePlane P ↔ IsProjectivePlane Q`
* `lemma IsProjectivePlane.existsUnique_inter {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) {L₁ L₂ : Set P} (hL₁ : IsLine L₁)`
    `(hL₂ : IsLine L₂) (hne : L₁ ≠ L₂) : ∃! p : P, p ∈ L₁ ∩ L₂`
* `lemma IsProjectivePlane.exists_not_mem_line {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) {L : Set P} (hL : IsLine L) : ∃ p : P, p ∉ L`
* `lemma IsProjectivePlane.exists_line_not_mem {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) (p : P) : ∃ L : Set P, IsLine L ∧ p ∉ L`
* `lemma IsProjectivePlane.isHyperplane_iff_isLine {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) (L : Set P) : IsHyperplane L Set.univ ↔ IsLine L`
* `lemma IsProjectivePlane.nonempty {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : Nonempty P`
* `abbrev DualPlane (P : Type u) [Liner P] : Type u := {L : Set P // IsLine L}`
* `def dualPencil {P : Type u} [Liner P] (p : P) : Set (DualPlane P) :=`
    `{L : DualPlane P | p ∈ L.1}`
* `lemma mem_dualPencil_iff {P : Type u} [Liner P] {p : P} {L : DualPlane P} :`
    `L ∈ dualPencil p ↔ p ∈ L.1`
* `def dualLineFamily (P : Type u) [Liner P] : Set (Set (DualPlane P)) :=`
    `Set.range (dualPencil (P := P))`
* `lemma dualPencil_injective {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :`
    `Function.Injective (dualPencil (P := P))`
* `lemma dualLineFamily_hL1 {P : Type u} [Liner P] (hPP : IsProjectivePlane P)`
    `(L₁ L₂ : DualPlane P) (hne : L₁ ≠ L₂) :`
    `∃! S : Set (DualPlane P), S ∈ dualLineFamily P ∧ L₁ ∈ S ∧ L₂ ∈ S`
* `lemma dualLineFamily_hL2 {P : Type u} [Liner P] (hPP : IsProjectivePlane P)`
    `(S : Set (DualPlane P)) (hS : S ∈ dualLineFamily P) :`
    `∃ L₁ L₂ : DualPlane P, L₁ ≠ L₂ ∧ L₁ ∈ S ∧ L₂ ∈ S`
* `def dualLiner {P : Type u} [Liner P] (hPP : IsProjectivePlane P) :`
    `Liner (DualPlane P) :=`
    `ofLineFamily (dualLineFamily P) (dualLineFamily_hL1 hPP) (dualLineFamily_hL2 hPP)`
* `lemma dualLiner_isLine_iff {P : Type u} [Liner P] (hPP : IsProjectivePlane P)`
    `(S : Set (DualPlane P)) : letI := dualLiner hPP; IsLine S ↔ ∃ p : P, S = dualPencil p`
* `lemma dualLiner_isLine_dualPencil {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) (p : P) : letI := dualLiner hPP; IsLine (dualPencil p)`
* `lemma dualLiner_line_eq {P : Type u} [Liner P] (hPP : IsProjectivePlane P)`
    `{L₁ L₂ : DualPlane P} {p : P} (h1 : p ∈ L₁.1) (h2 : p ∈ L₂.1) (hne : L₁ ≠ L₂) :`
    `letI := dualLiner hPP; line L₁ L₂ = dualPencil p`
* `theorem dualLiner_isProjectivePlane {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) : letI := dualLiner hPP; IsProjectivePlane (DualPlane P)`
* `noncomputable def doubleDualEquiv {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) :`
    `letI := dualLiner hPP; letI := dualLiner (dualLiner_isProjectivePlane hPP);`
    `LinerEquiv P (DualPlane (DualPlane P))`
    (maps `p ↦ ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩`)
* `def IsSelfDual (P : Type u) [Liner P] (hPP : IsProjectivePlane P) : Prop :=`
    `letI := dualLiner hPP; Nonempty (LinerEquiv P (DualPlane P))` (Def 34.1.2 (1))
* `def IsSelfPolar (P : Type u) [Liner P] (hPP : IsProjectivePlane P) : Prop :=`
    `letI := dualLiner hPP;`
    `∃ F : LinerEquiv P (DualPlane P), ∀ x y : P, x ∈ (F y).1 ↔ y ∈ (F x).1` (Def 34.1.2 (2))
* `lemma IsSelfPolar.isSelfDual {P : Type u} [Liner P]`
    `{hPP : IsProjectivePlane P} (h : IsSelfPolar P hPP) : IsSelfDual P hPP`
* `lemma isSelfPolar_of_linerEquiv {P Q : Type u} [Liner P] [Liner Q]`
    `(hPP : IsProjectivePlane P) (hPQ : IsProjectivePlane Q)`
    `(e : LinerEquiv P Q) (hQ : IsSelfPolar Q hPQ) : IsSelfPolar P hPP`
* `theorem isSelfPolar_of_isPappian {P : Type u} [Liner P]`
    `(hPP : IsProjectivePlane P) (hPap : IsPappian P) :`
    `IsSelfPolar P hPP ∧ IsSelfDual P hPP` (Thm 34.1.3)

### `ProjectiveBase.lean` (§34.2)
* `structure ProjectiveBase (P : Type u) [Liner P]` (Def 34.2.1):
    `u : P`, `o : P`, `w : P`, `e : P`, `isTriangle : IsTriangle u o w`,
    `e_not_mem_uo : e ∉ line u o`, `e_not_mem_ow : e ∉ line o w`,
    `e_not_mem_uw : e ∉ line u w`
* `lemma ProjectiveBase.u_ne_o (B : ProjectiveBase P) : B.u ≠ B.o`
* `lemma ProjectiveBase.o_ne_u (B : ProjectiveBase P) : B.o ≠ B.u`
* `lemma ProjectiveBase.o_ne_w (B : ProjectiveBase P) : B.o ≠ B.w`
* `lemma ProjectiveBase.w_ne_o (B : ProjectiveBase P) : B.w ≠ B.o`
* `lemma ProjectiveBase.u_ne_w (B : ProjectiveBase P) : B.u ≠ B.w`
* `lemma ProjectiveBase.w_ne_u (B : ProjectiveBase P) : B.w ≠ B.u`
* `lemma ProjectiveBase.e_ne_u (B : ProjectiveBase P) : B.e ≠ B.u`
* `lemma ProjectiveBase.e_ne_o (B : ProjectiveBase P) : B.e ≠ B.o`
* `lemma ProjectiveBase.e_ne_w (B : ProjectiveBase P) : B.e ≠ B.w`
* `lemma ProjectiveBase.line_ou_ne_line_we (B : ProjectiveBase P) :`
    `line B.o B.u ≠ line B.w B.e`
* `lemma ProjectiveBase.line_ow_ne_line_ue (B : ProjectiveBase P) :`
    `line B.o B.w ≠ line B.u B.e`
* `noncomputable def ProjectiveBase.horizInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : P` (unique point in `line B.o B.u ∩ line B.w B.e`)
* `lemma ProjectiveBase.horizInf_spec (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) :`
    `B.horizInf hPP ∈ line B.o B.u ∧ B.horizInf hPP ∈ line B.w B.e`
* `lemma ProjectiveBase.horizInf_unique (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) {x : P} (h1 : x ∈ line B.o B.u)`
    `(h2 : x ∈ line B.w B.e) : x = B.horizInf hPP`
* `noncomputable def ProjectiveBase.vertInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : P` (unique point in `line B.o B.w ∩ line B.u B.e`)
* `lemma ProjectiveBase.vertInf_spec (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) :`
    `B.vertInf hPP ∈ line B.o B.w ∧ B.vertInf hPP ∈ line B.u B.e`
* `lemma ProjectiveBase.vertInf_unique (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) {x : P} (h1 : x ∈ line B.o B.w)`
    `(h2 : x ∈ line B.u B.e) : x = B.vertInf hPP`
* `lemma ProjectiveBase.horizInf_ne_o (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.horizInf hPP ≠ B.o`
* `lemma ProjectiveBase.vertInf_ne_o (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.vertInf hPP ≠ B.o`
* `lemma ProjectiveBase.horizInf_ne_u (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.horizInf hPP ≠ B.u`
* `lemma ProjectiveBase.vertInf_ne_w (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.vertInf hPP ≠ B.w`
* `lemma ProjectiveBase.horizInf_ne_vertInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.horizInf hPP ≠ B.vertInf hPP`
* `noncomputable def ProjectiveBase.infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : Set P := line (B.horizInf hPP) (B.vertInf hPP)`
* `lemma ProjectiveBase.isLine_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : IsLine (B.infLine hPP)`
* `lemma ProjectiveBase.isHyperplane_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : IsHyperplane (B.infLine hPP) Set.univ`
* `lemma ProjectiveBase.o_not_mem_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.o ∉ B.infLine hPP`
* `lemma ProjectiveBase.u_not_mem_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.u ∉ B.infLine hPP`
* `lemma ProjectiveBase.w_not_mem_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.w ∉ B.infLine hPP`
* `lemma ProjectiveBase.e_not_mem_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.e ∉ B.infLine hPP`
* `noncomputable def ProjectiveBase.affPlane (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : Set P := Set.univ \ B.infLine hPP`
* `lemma ProjectiveBase.sdiff_affPlane (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : Set.univ \ B.affPlane hPP = B.infLine hPP`
* `lemma ProjectiveBase.isProjectiveCompletion_affPlane (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : IsProjectiveCompletion (B.affPlane hPP)`
* `lemma ProjectiveBase.affPlane_isLong_three (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) : IsLong (B.affPlane hPP) 3`
* `lemma ProjectiveBase.affPlane_isAffinePlane (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) : IsAffinePlane (B.affPlane hPP)`
* `def ProjectiveBase.toAffineBase (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) : AffineBase (B.affPlane hPP)`
    (with `u := ⟨B.u, _⟩`, `o := ⟨B.o, _⟩`, `w := ⟨B.w, _⟩`)
* `lemma ProjectiveBase.toAffineBase_diunit (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `(B.toAffineBase hPP h4).diunit (B.affPlane_isAffinePlane hPP h4) =`
    `⟨B.e, Set.mem_univ _, B.e_not_mem_infLine hPP⟩`
* `noncomputable abbrev ProjectiveBase.toTernar (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) :=`
    `(B.toAffineBase hPP h4).toTernar (B.affPlane_isAffinePlane hPP h4)`
* `structure BasedProjectivePlaneEquiv {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]`
    `(B₁ : ProjectiveBase P₁) (B₂ : ProjectiveBase P₂) extends LinerEquiv P₁ P₂`
    (Def 34.2.2):
    `map_u : toFun B₁.u = B₂.u`, `map_o : toFun B₁.o = B₂.o`,
    `map_w : toFun B₁.w = B₂.w`, `map_e : toFun B₁.e = B₂.e`
* `lemma BasedProjectivePlaneEquiv.map_horizInf {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]`
    `{B₁ : ProjectiveBase P₁} {B₂ : ProjectiveBase P₂}`
    `(I : BasedProjectivePlaneEquiv B₁ B₂)`
    `(hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂) :`
    `I.toLinerEquiv (B₁.horizInf hPP₁) = B₂.horizInf hPP₂`
* `lemma BasedProjectivePlaneEquiv.map_vertInf {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]`
    `{B₁ : ProjectiveBase P₁} {B₂ : ProjectiveBase P₂}`
    `(I : BasedProjectivePlaneEquiv B₁ B₂)`
    `(hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂) :`
    `I.toLinerEquiv (B₁.vertInf hPP₁) = B₂.vertInf hPP₂`
* `def LinerEquiv.restrictSets {P₁ P₂ : Type u} [Liner P₁] [Liner P₂]`
    `(Φ : LinerEquiv P₁ P₂) {S₁ : Set P₁} {S₂ : Set P₂} (himg : Φ '' S₁ = S₂) :`
    `LinerEquiv S₁ S₂` (with `toFun x := ⟨Φ x.1, _⟩`)
* `theorem basedProjectivePlaneEquiv_iff_ternarEquiv {P₁ P₂ : Type u}`
    `[Liner P₁] [Liner P₂] (hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂)`
    `(h4₁ : IsLong P₁ 4) (h4₂ : IsLong P₂ 4)`
    `(B₁ : ProjectiveBase P₁) (B₂ : ProjectiveBase P₂) :`
    `Nonempty (BasedProjectivePlaneEquiv B₁ B₂) ↔`
    `Nonempty (TernarEquiv (B₁.toTernar hPP₁ h4₁) (B₂.toTernar hPP₂ h4₂))` (Thm 34.2.3)
* `theorem ternarIsotopism_iff_exists_linerEquiv {P₁ P₂ : Type u}`
    `[Liner P₁] [Liner P₂] (hPP₁ : IsProjectivePlane P₁) (hPP₂ : IsProjectivePlane P₂)`
    `(h4₁ : IsLong P₁ 4) (h4₂ : IsLong P₂ 4)`
    `(B₁ : ProjectiveBase P₁) (B₂ : ProjectiveBase P₂) :`
    `Nonempty (TernarIsotopism (B₁.toTernar hPP₁ h4₁) (B₂.toTernar hPP₂ h4₂)) ↔`
    `∃ Φ : LinerEquiv P₁ P₂, Φ (B₁.horizInf hPP₁) = B₂.horizInf hPP₂ ∧`
    `Φ (B₁.vertInf hPP₁) = B₂.vertInf hPP₂ ∧`
    `Φ B₁.o ∈ line B₂.o (B₂.vertInf hPP₂)` (Thm 34.2.4)

### `PlusPulsDuality.lean` (§34.3)
* `lemma dualLiner_isLong {P : Type u} [Liner P] (hPP : IsProjectivePlane P)`
    `{κ : Cardinal.{u}} (hκ : IsLong P κ) : letI := dualLiner hPP; IsLong (DualPlane P) κ`
* `noncomputable def ProjectiveBase.diagInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : P` (unique point in `line B.o B.e ∩ B.infLine hPP`)
* `lemma ProjectiveBase.diagInf_spec (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) :`
    `B.diagInf hPP ∈ line B.o B.e ∧ B.diagInf hPP ∈ B.infLine hPP`
* `lemma ProjectiveBase.diagInf_unique (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) {x : P} (h1 : x ∈ line B.o B.e)`
    `(h2 : x ∈ B.infLine hPP) : x = B.diagInf hPP`
* `lemma ProjectiveBase.diagInf_ne_horizInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.diagInf hPP ≠ B.horizInf hPP`
* `lemma ProjectiveBase.diagInf_ne_vertInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.diagInf hPP ≠ B.vertInf hPP`
* `lemma ProjectiveBase.diagInf_ne_u (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.diagInf hPP ≠ B.u`
* `lemma ProjectiveBase.e_ne_horizInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : B.e ≠ B.horizInf hPP`
* `noncomputable def ProjectiveBase.dualBase (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : letI := dualLiner hPP; ProjectiveBase (DualPlane P)`
    (`U = line d u`, `O = line o u`, `W = line e h`, `E = line o e`)
* `theorem ProjectiveBase.dualBase_plus_equiv_puls (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `letI := dualLiner hPP; let hPP' := dualLiner_isProjectivePlane hPP;`
    `let h4' := dualLiner_isLong hPP h4; let M := B.toTernar hPP h4;`
    `let M' := (B.dualBase hPP).toTernar hPP' h4';`
    `∃ φ : ((B.dualBase hPP).toAffineBase hPP' h4').diag`
    `((B.dualBase hPP).affPlane_isAffinePlane hPP' h4') ≃`
    `(B.toAffineBase hPP h4).diag (B.affPlane_isAffinePlane hPP h4),`
    `φ M'.zero = M.zero ∧ φ M'.one = M.one ∧`
    `∀ X Y, φ (M'.plus X Y) = M.puls (φ X) (φ Y)` (Thm 34.3.1)
* `def IsLoopPropPlus (Q : ∀ {R : Type u}, (R → R → R) → R → Prop)`
    `(P : Type u) [Liner P] (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : Prop :=`
    `∀ B : ProjectiveBase P, Q (B.toTernar hPP h4).plus (B.toTernar hPP h4).zero`
    (Def 34.3.2 (1))
* `def IsLoopPropPuls (Q : ∀ {R : Type u}, (R → R → R) → R → Prop)`
    `(P : Type u) [Liner P] (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : Prop :=`
    `∀ B : ProjectiveBase P, Q (B.toTernar hPP h4).puls (B.toTernar hPP h4).zero`
    (Def 34.3.2 (2))
* `lemma ProjectiveBase.exists_dualBase_eq (hPP : IsProjectivePlane P)`
    `(B' : letI := dualLiner hPP; ProjectiveBase (DualPlane P)) :`
    `∃ B : ProjectiveBase P, B.dualBase hPP = B'`
* `theorem isLoopPropPuls_iff_dual_isLoopPropPlus`
    `(Q : ∀ {R : Type u}, (R → R → R) → R → Prop)`
    `(hQ_iso : ∀ {R₁ R₂ : Type u} {op₁ : R₁ → R₁ → R₁} {op₂ : R₂ → R₂ → R₂}`
    `{e₁ : R₁} {e₂ : R₂} (e : R₁ ≃ R₂), e e₁ = e₂ →`
    `(∀ x y, e (op₁ x y) = op₂ (e x) (e y)) → Q op₁ e₁ → Q op₂ e₂)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `letI := dualLiner hPP;`
    `IsLoopPropPuls Q P hPP h4 ↔`
    `IsLoopPropPlus Q (DualPlane P) (dualLiner_isProjectivePlane hPP)`
    `(dualLiner_isLong hPP h4)` (Thm 34.3.3)

### `CentralAxial.lean` (§34.4)
* `def IsAxis (A : LinerEquiv P P) (L : Set P) : Prop := IsLine L ∧ L ⊆ fixSet A`
    (Def 34.4.1 (2))
* `def IsAxial (A : LinerEquiv P P) : Prop := ∃ L : Set P, IsAxis A L` (Def 34.4.1 (2))
* `lemma isAxial_iff_isHyperfixed (hPP : IsProjectivePlane P) (A : LinerEquiv P P) :`
    `IsAxial A ↔ IsHyperfixed A`
* `theorem isCentral_iff_isAxial (hPP : IsProjectivePlane P) (A : LinerEquiv P P) :`
    `IsCentral A ↔ IsAxial A` (Cor 34.4.2)
* `lemma IsProjectivePlane.centre_unique (hPP : IsProjectivePlane P)`
    `{A : LinerEquiv P P} (hne : A ≠ 1) {p q : P} (hp : IsCentre A p)`
    `(hq : IsCentre A q) : p = q`
* `lemma IsProjectivePlane.axis_unique (hPP : IsProjectivePlane P)`
    `{A : LinerEquiv P P} (hne : A ≠ 1) {L₁ L₂ : Set P}`
    `(h1 : IsAxis A L₁) (h2 : IsAxis A L₂) : L₁ = L₂`
* `def autCentralAxial (P : Type u) [Liner P] (p : P) (L : Set P) :`
    `Subgroup (LinerEquiv P P)`
    (carrier `{A : LinerEquiv P P | IsCentre A p ∧ L ⊆ fixSet A}`)
* `lemma mem_autCentralAxial_iff {p : P} {L : Set P} {A : LinerEquiv P P} :`
    `A ∈ autCentralAxial P p L ↔ IsCentre A p ∧ L ⊆ fixSet A`
* `lemma autCentralAxial_apply_ne_self (hPP : IsProjectivePlane P) {p : P}`
    `{L : Set P} (hL : IsLine L) {A : LinerEquiv P P} (hA : A ∈ autCentralAxial P p L)`
    `{a x : P} (ha : A a ≠ a) (hx : x ∉ insert p (L ∪ line a (A a))) : A x ≠ x`
    (Lem 34.4.4)
* `theorem autCentralAxial_fixSet (hPP : IsProjectivePlane P) {p : P} {L : Set P}`
    `(hL : IsLine L) {A : LinerEquiv P P} (hA : A ∈ autCentralAxial P p L)`
    `(hne : A ≠ 1) : fixSet A = insert p L` (Prop 34.4.3)

### `PointLineTransitivity.lean` (§34.5, Part 1)
* `def IsPointLineTransitive (P : Type u) [Liner P] (p : P) (L : Set P) : Prop :=`
    `∀ x y : P, x ∉ insert p L → y ∈ line p x → y ∉ insert p L →`
    `∃ A ∈ autCentralAxial P p L, A x = y` (Def 34.5.1)
* `theorem IsPointLineTransitive.map_equiv {p : P} {L : Set P}`
    `(h : IsPointLineTransitive P p L) (A : LinerEquiv P P) :`
    `IsPointLineTransitive P (A p) (A '' L)` (Prop 34.5.2)
* `def IsDesarguesianPair (P : Type u) [Liner P] (p : P) (L : Set P) : Prop :=`
    `∀ A B C : Set P, IsLine A → IsLine B → IsLine C →`
    `p ∈ A → p ∈ B → p ∈ C → A ≠ L → B ≠ L → C ≠ L →`
    `A ≠ B → A ≠ C → B ≠ C → ∀ a a' b b' c c' : P,`
    `a ∈ A → a' ∈ A → a ≠ a' → a ∉ insert p L → a' ∉ insert p L →`
    `b ∈ B → b' ∈ B → b ≠ b' → b ∉ insert p L → b' ∉ insert p L →`
    `c ∈ C → c' ∈ C → c ≠ c' → c ∉ insert p L → c' ∉ insert p L →`
    `line a b ∩ line a' b' ⊆ L → line b c ∩ line b' c' ⊆ L →`
    `line a c ∩ line a' c' ⊆ L` (Def 34.5.3)
* `lemma isPointLineTransitive_of_not_isLong_four (hPP : IsProjectivePlane P)`
    `(hnot4 : ¬ IsLong P 4) {p : P} {L : Set P} (hL : IsLine L) :`
    `IsPointLineTransitive P p L`
* `theorem isDesarguesianPair_iff_isPointLineTransitive (hPP : IsProjectivePlane P)`
    `{p : P} {L : Set P} (hL : IsLine L) :`
    `IsDesarguesianPair P p L ↔ IsPointLineTransitive P p L` (Thm 34.5.5, Baer)
* `def LinerEquiv.dualEquiv (hPP : IsProjectivePlane P) (F : LinerEquiv P P) :`
    `letI := dualLiner hPP; LinerEquiv (DualPlane P) (DualPlane P)`
    (maps `M ↦ ⟨F '' M.1, (F.isLine_image_iff M.1).mpr M.2⟩`)
* `lemma IsPointLineTransitive.dual (hPP : IsProjectivePlane P) {p : P} {L : Set P}`
    `(hL : IsLine L) (h : IsPointLineTransitive P p L) :`
    `letI := dualLiner hPP; IsPointLineTransitive (DualPlane P) ⟨L, hL⟩ (dualPencil p)`
* `theorem isPointLineTransitive_iff_dual (hPP : IsProjectivePlane P)`
    `{p : P} {L : Set P} (hL : IsLine L) : letI := dualLiner hPP;`
    `IsPointLineTransitive P p L ↔`
    `IsPointLineTransitive (DualPlane P) ⟨L, hL⟩ (dualPencil p)` (Thm 34.5.9)

### `Transitivity.lean` (§34.5, Part 2)
* `theorem IsPointLineTransitive.of_mem_line (hPP : IsProjectivePlane P)`
    `{p q c : P} {L : Set P} (hL : IsLine L) (hp : IsPointLineTransitive P p L)`
    `(hq : IsPointLineTransitive P q L) (hc : c ∈ line p q) :`
    `IsPointLineTransitive P c L` (Thm 34.5.10)
* `theorem IsPointLineTransitive.of_inter_line (hPP : IsProjectivePlane P)`
    `{p o : P} {L L' Λ : Set P} (hL : IsLine L) (hL' : IsLine L') (hΛ : IsLine Λ)`
    `(hne : L ≠ L') (hoL : o ∈ L) (hoL' : o ∈ L') (hoΛ : o ∈ Λ)`
    `(h1 : IsPointLineTransitive P p L) (h2 : IsPointLineTransitive P p L') :`
    `IsPointLineTransitive P p Λ` (Cor 34.5.14)
* `def IsPointPointTransitive (P : Type u) [Liner P] (p q : P) : Prop :=`
    `∀ L : Set P, IsLine L → q ∈ L → IsPointLineTransitive P p L` (Def 34.5.15 (1))
* `def IsLineLineTransitive (P : Type u) [Liner P] (Λ L : Set P) : Prop :=`
    `∀ p ∈ Λ, IsPointLineTransitive P p L` (Def 34.5.15 (2))
* `lemma exists_projectiveBase_of_triangle (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) {o h v : P} (hhv : h ≠ v) (hnot : o ∉ line h v) :`
    `∃ B : ProjectiveBase P, B.o = o ∧ B.horizInf hPP = h ∧ B.vertInf hPP = v`
* `lemma exists_projectiveBase_of_ne (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) {p q : P} (hpq : p ≠ q) :`
    `∃ B : ProjectiveBase P, B.vertInf hPP = p ∧ B.horizInf hPP = q`
* `lemma isPointLineTransitive_of_transitive_on_line (hPP : IsProjectivePlane P)`
    `{p a : P} {L : Set P} (hL : IsLine L) (ha : a ∉ insert p L)`
    `(htr : ∀ z ∈ line p a, z ∉ insert p L → ∃ A ∈ autCentralAxial P p L, A a = z) :`
    `IsPointLineTransitive P p L`
* `lemma ProjectiveBase.restrict_aut_infLine_isTranslation (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) {p : P} (hp : p ∈ B.infLine hPP)`
    `{A : LinerEquiv P P} (hA : A ∈ autCentralAxial P p (B.infLine hPP)) :`
    `IsTranslation (A.restrictSets haff)`
* `lemma ProjectiveBase.extend_translation_mem_autCentralAxial (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) {p : P} (hp : p ∈ B.infLine hPP)`
    `{T : LinerEquiv (B.affPlane hPP) (B.affPlane hPP)} (hTr : IsTranslation T)`
    `(hTo : (T (B.toAffineBase hPP h4).o).1 ∈ line B.o p) :`
    `∃ A ∈ autCentralAxial P p (B.infLine hPP), ∀ x : B.affPlane hPP, A x.1 = (T x).1`
* `lemma ProjectiveBase.extend_aff_mem_autCentralAxial (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) {p : P} (hp : p ∈ B.infLine hPP)`
    `{L : Set P} (hL : IsLine L) (hLne : L ≠ B.infLine hPP)`
    `{Φ : LinerEquiv (B.affPlane hPP) (B.affPlane hPP)}`
    `(hfix : ∀ x : B.affPlane hPP, x.1 ∈ L → Φ x = x)`
    `{a : B.affPlane hPP} (hΦa_ne : Φ a ≠ a) (hΦa : (Φ a).1 ∈ line p a.1) :`
    `∃ A ∈ autCentralAxial P p L, ∀ x : B.affPlane hPP, A x.1 = (Φ x).1`
* `theorem isPointPointTransitive_comm (hPP : IsProjectivePlane P)`
    `{p q : P} (hpq : p ≠ q) :`
    `IsPointPointTransitive P p q ↔ IsPointPointTransitive P q p` (Thm 34.5.16)
* `theorem isLineLineTransitive_comm (hPP : IsProjectivePlane P) {L Λ : Set P}`
    `(hL : IsLine L) (hΛ : IsLine Λ) (hne : L ≠ Λ) :`
    `IsLineLineTransitive P L Λ ↔ IsLineLineTransitive P Λ L` (Cor 34.5.17)
* `theorem IsPointLineTransitive.of_shears (hPP : IsProjectivePlane P)`
    `{h o v p : P} (hho : h ≠ o) (hvo : v ≠ o) (hhv : h ≠ v)`
    `(hh : IsPointLineTransitive P h (line o h))`
    `(hv : IsPointLineTransitive P v (line o v)) (hp : p ∈ line h v) (hpo : p ≠ o) :`
    `IsPointLineTransitive P p (line o p)` (Thm 34.5.18)

### `AlgebraGeometry.lean` (§34.6)
* `lemma ProjectiveBase.line_o_horizInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : line B.o (B.horizInf hPP) = line B.o B.u`
* `lemma ProjectiveBase.line_o_vertInf (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) : line B.o (B.vertInf hPP) = line B.o B.w`
* `lemma ProjectiveBase.image_affPlane_of_image_infLine (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) {A : LinerEquiv P P}`
    `(hAinf : A '' B.infLine hPP = B.infLine hPP) :`
    `A '' B.affPlane hPP = B.affPlane hPP`
* `lemma ProjectiveBase.image_infLine_of_fix (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) {A : LinerEquiv P P}`
    `(hfix : B.infLine hPP ⊆ fixSet A) : A '' B.infLine hPP = B.infLine hPP`
* `lemma ProjectiveBase.isPointLineTransitive_vertInf_infLine_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) ↔`
    `(B.toAffineBase hPP h4).IsVertTranslation`
* `lemma ProjectiveBase.isPointLineTransitive_horizInf_infLine_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) ↔`
    `(B.toAffineBase hPP h4).IsHorizTranslation`
* `lemma ProjectiveBase.isLineLineTransitive_infLine_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ↔`
    `IsTranslationLiner (B.affPlane hPP)`
* `lemma ProjectiveBase.isPointLineTransitive_vertInf_vertAxis_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP)) ↔`
    `(B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4)`
* `lemma ProjectiveBase.isPointLineTransitive_horizInf_horizAxis_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.horizInf hPP)) ↔`
    `(B.toAffineBase hPP h4).IsHorizShear (B.affPlane_isAffinePlane hPP h4)`
* `lemma ProjectiveBase.isPointLineTransitive_horizInf_vertAxis_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ↔`
    `(B.toAffineBase hPP h4).IsHorizScale`
* `lemma ProjectiveBase.isPointLineTransitive_vertInf_horizAxis_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP)) ↔`
    `(B.toAffineBase hPP h4).IsVertScale`
* `lemma ProjectiveBase.isPointLineTransitive_o_infLine_iff`
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P B.o (B.infLine hPP) ↔`
    `(B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4)`
* `theorem ProjectiveBase.ternar_isLinear_isAssocPlus_tfae` (Thm 34.6.1 (1))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocPlus`
    2. `IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP)`
    3. `(B.toAffineBase hPP h4).IsVertTranslation`
* `theorem ProjectiveBase.ternar_isLinear_isRightDistrib_isAssocPlus_tfae`
    (Thm 34.6.1 (2))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsRightDistrib ∧`
       `(B.toTernar hPP h4).IsAssocPlus`
    2. `IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP)`
    3. `IsTranslationLiner (B.affPlane hPP)`
* `theorem ProjectiveBase.ternar_isLinear_isLeftDistrib_isAssocPlus_tfae`
    (Thm 34.6.1 (3))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsLeftDistrib ∧`
       `(B.toTernar hPP h4).IsAssocPlus`
    2. `IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP)`
    3. `(B.toAffineBase hPP h4).IsVertTranslation ∧`
       `(B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4)`
* `theorem ProjectiveBase.ternar_isLinear_isDistrib_isAssocPlus_tfae`
    (Thm 34.6.1 (4))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧`
       `(B.toTernar hPP h4).IsAssocPlus`
    2. `IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧`
       `IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP)`
    3. `IsTranslationLiner (B.affPlane hPP) ∧`
       `(B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4)`
* `theorem ProjectiveBase.ternar_isLinear_isAssocDot_tfae` (Thm 34.6.1 (5))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocDot`
    2. `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP))`
    3. `(B.toAffineBase hPP h4).IsHorizScale`
* `theorem ProjectiveBase.ternar_isLinear_isRightDistrib_isAssocDot_tfae`
    (Thm 34.6.1 (6))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsRightDistrib ∧`
       `(B.toTernar hPP h4).IsAssocDot`
    2. `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧`
       `IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP))`
    3. `(B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsVertScale`
* `theorem ProjectiveBase.ternar_isLinear_isLeftDistrib_isAssocDot_tfae`
    (Thm 34.6.1 (7))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsLeftDistrib ∧`
       `(B.toTernar hPP h4).IsAssocDot`
    2. `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧`
       `IsPointLineTransitive P B.o (B.infLine hPP)`
    3. `(B.toAffineBase hPP h4).IsHorizScale ∧`
       `(B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4)`
* `theorem ProjectiveBase.ternar_isLinear_isDistrib_isAssocDot_tfae` (Thm 34.6.1 (8))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧`
       `(B.toTernar hPP h4).IsAssocDot`
    2. `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧`
       `IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP)) ∧`
       `IsPointLineTransitive P B.o (B.infLine hPP)`
    3. `(B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsVertScale ∧`
       `(B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4)`
* `theorem ProjectiveBase.ternar_isLinear_isAssoc_tfae` (Thm 34.6.1 (9))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssoc`
    2. `IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) ∧`
       `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP))`
    3. `(B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsHorizScale`
* `theorem ProjectiveBase.ternar_isLinear_isLeftDistrib_isAssoc_tfae`
    (Thm 34.6.1 (10))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsLeftDistrib ∧`
       `(B.toTernar hPP h4).IsAssoc`
    2. `IsLineLineTransitive P (line B.o (B.vertInf hPP)) (B.infLine hPP)`
    3. `IsLineLineTransitive P (B.infLine hPP) (line B.o (B.vertInf hPP))`
    4. `(B.toAffineBase hPP h4).IsVertTranslation ∧`
       `(B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4)`
    5. `(B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) ∧`
       `(B.toAffineBase hPP h4).IsHorizScale`
* `theorem ProjectiveBase.ternar_isLinear_isRightDistrib_isAssoc_tfae`
    (Thm 34.6.1 (11))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsRightDistrib ∧`
       `(B.toTernar hPP h4).IsAssoc`
    2. `IsPointPointTransitive P (B.vertInf hPP) (B.horizInf hPP)`
    3. `IsPointPointTransitive P (B.horizInf hPP) (B.vertInf hPP)`
    4. `(B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsVertScale`
    5. `(B.toAffineBase hPP h4).IsHorizTranslation ∧ (B.toAffineBase hPP h4).IsHorizScale`
    6. `IsTranslationLiner (B.affPlane hPP) ∧ (B.toAffineBase hPP h4).IsVertScale ∧`
       `(B.toAffineBase hPP h4).IsHorizScale`
* `theorem ProjectiveBase.ternar_isCorps_tfae` (Thm 34.6.1 (12))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧`
       `(B.toTernar hPP h4).IsAssoc`
    2. `IsPointLineTransitive P B.o (B.infLine hPP) ∧`
       `IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) ∧`
       `IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP)`
    3. `IsDesarguesian P`
    4. `IsDesarguesian (B.affPlane hPP)`
    5. `IsDilationLiner (B.affPlane hPP)`
* `theorem ProjectiveBase.ternar_isField_tfae` (Thm 34.6.1 (13))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsField`
    2. `IsPappian P`
    3. `IsPappian (B.affPlane hPP)`
* `theorem ProjectiveBase.ternar_isAlt_shears_tfae` (Thm 34.6.1 (14))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧`
       `(B.toTernar hPP h4).IsAssocPlus ∧ (B.toTernar hPP h4).IsAltDot`
    2. `IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧`
       `IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.horizInf hPP)) ∧`
       `IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP))`
    3. `IsTranslationLiner (B.affPlane hPP) ∧`
       `(B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) ∧`
       `(B.toAffineBase hPP h4).IsHorizShear (B.affPlane_isAffinePlane hPP h4)`
    4. `IsShearLiner (B.affPlane hPP)`
* `theorem ProjectiveBase.ternar_isAlt_trans_tfae` (Thm 34.6.1 (15))
    `(B : ProjectiveBase P) (hPP : IsProjectivePlane P) (h4 : IsLong P 4) : List.TFAE`
    1. `(B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧`
       `(B.toTernar hPP h4).IsAssocPlus ∧ (B.toTernar hPP h4).IsAltDot`
    2. `IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧`
       `IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP)) ∧`
       `IsPointLineTransitive P B.o (line B.o (B.vertInf hPP))`

### `Moufang.lean` (§34.7)
* `def IsTranslationLine (P : Type u) [Liner P] (L : Set P) : Prop :=`
    `IsLine L ∧ ∀ x y : P, x ∉ L → y ∉ L → x ≠ y →`
    `∃ A : LinerEquiv P P, A x = y ∧ fixSet A = L`
* `lemma isTranslationLine_iff_isLineLineTransitive (hPP : IsProjectivePlane P)`
    `{L : Set P} (hL : IsLine L) :`
    `IsTranslationLine P L ↔ IsLineLineTransitive P L L`
* `lemma IsTranslationLine.map_equiv {L : Set P} (h : IsTranslationLine P L)`
    `(A : LinerEquiv P P) : IsTranslationLine P (A '' L)`
* `lemma isDesarguesian_of_not_isLong_four (hPP : IsProjectivePlane P)`
    `(hnot4 : ¬ IsLong P 4) : IsDesarguesian P`
* `lemma exists_projectiveBase (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `Nonempty (ProjectiveBase P)`
* `theorem isMoufang_projectivePlane_ternar_tfae (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : List.TFAE` (Thm 34.7.1, 4-long)
    1. `IsMoufang P`
    2. `IsEverywhere IsThalesian P`
    3. `∀ L : Set P, IsLine L → IsTranslationLine P L`
    4. `∃ L₁ L₂ : Set P, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧`
       `IsTranslationLine P L₁ ∧ IsTranslationLine P L₂`
    5. `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
       `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus ∧`
       `(B.toTernar hPP h4).IsAltDot`
    6. `∀ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
       `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus ∧`
       `(B.toTernar hPP h4).IsAltDot`
* `theorem isMoufang_projectivePlane_tfae (hPP : IsProjectivePlane P) : List.TFAE`
    (Thm 34.7.1, general)
    1. `IsMoufang P`
    2. `IsEverywhere IsThalesian P`
    3. `∀ L : Set P, IsLine L → IsTranslationLine P L`
    4. `∃ L₁ L₂ : Set P, IsLine L₁ ∧ IsLine L₂ ∧ L₁ ≠ L₂ ∧`
       `IsTranslationLine P L₁ ∧ IsTranslationLine P L₂`
-/
