import LeanGeom.Liner.ProjectiveClassifications.Lenz
import LeanGeom.Liner.ProjectiveClassifications.LenzBarlotti
import LeanGeom.Liner.ProjectiveClassifications.LenzBarlottiClass
import LeanGeom.Liner.ProjectiveClassifications.CentralMatrix
import LeanGeom.Liner.ProjectiveClassifications.Gleason
import LeanGeom.Liner.ProjectiveClassifications.LenzWeight
import LeanGeom.Liner.ProjectiveClassifications.SpreadBridge
import LeanGeom.Liner.ProjectiveClassifications.INXTClassification

/-!
# Classifications of Projective Planes and INXT Classification (Ch. 34 §34.8–§34.10, Ch. 33 §33.8)

Topic barrel re-exporting the Lenz classification, Lenz–Barlotti classification, central matrix
and spectrum, Lenz graph and Gleason's theorem, Lenz/Lenz–Barlotti weights and norms, the
spread-completion bridge for affine planes, and the INXT classification (Theorem 33.8.2).

## API Index

### `Lenz.lean` (§34.8)
* `def lenzBarlottiFigure (P : Type u) [Liner P] : Set (P × DualPlane P) :=`
    `{x | IsPointLineTransitive P x.1 x.2.1}`
* `def lenzFigure (P : Type u) [Liner P] : Set (P × DualPlane P) :=`
    `{x | x.1 ∈ x.2.1 ∧ IsPointLineTransitive P x.1 x.2.1}`
* `lemma mem_lenzBarlottiFigure_iff {p : P} {L : DualPlane P} :`
    `(p, L) ∈ lenzBarlottiFigure P ↔ IsPointLineTransitive P p L.1`
* `lemma mem_lenzFigure_iff {p : P} {L : DualPlane P} :`
    `(p, L) ∈ lenzFigure P ↔ p ∈ L.1 ∧ IsPointLineTransitive P p L.1`
* `lemma lenzFigure_subset_lenzBarlottiFigure :`
    `lenzFigure P ⊆ lenzBarlottiFigure P`
* `inductive LenzType` (Thm 34.8.1, Def 34.8.5, `deriving DecidableEq`):
    `empty | pointLine | point | line | pointAndLine | star | full`
* `def HasLenzFigure (P : Type u) [Liner P] : LenzType → Prop` (Thm 34.8.1):
    * `.empty => lenzFigure P = ∅`
    * `.pointLine => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧ lenzFigure P = {(p, L)}`
    * `.point => ∃ p : P, lenzFigure P = {x | x.1 = p ∧ p ∈ x.2.1}`
    * `.line => ∃ L : DualPlane P, lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L}`
    * `.pointAndLine => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧`
        `lenzFigure P = {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)}`
    * `.star => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧`
        `lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p}`
    * `.full => lenzFigure P = {x | x.1 ∈ x.2.1}`
* `def HasLenzTypeAtLeast (P : Type u) [Liner P] : LenzType → Prop` (Def 34.8.5):
    * `.empty => True`
    * `.pointLine => (lenzFigure P).Nonempty`
    * `.point => ∃ p : P, {x | x.1 = p ∧ p ∈ x.2.1} ⊆ lenzFigure P`
    * `.line => ∃ L : DualPlane P, {x | x.1 ∈ L.1 ∧ x.2 = L} ⊆ lenzFigure P`
    * `.pointAndLine => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧`
        `{x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)} ⊆ lenzFigure P`
    * `.star => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧`
        `{x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p} ⊆ lenzFigure P`
    * `.full => lenzFigure P = {x | x.1 ∈ x.2.1}`
* `lemma lenzFigure_eq_full_of_translationLine (hPP : IsProjectivePlane P)`
    `(hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M)`
    `{Λ : Set P} (hΛ : IsTranslationLine P Λ) :`
    `lenzFigure P = {x | x.1 ∈ x.2.1}` (Claim 34.8.2)
* `lemma lenzFigure_eq_full_of_mem_line (hPP : IsProjectivePlane P)`
    `(hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M)`
    `{a b : P} (hab : a ≠ b) (ha : (a, ⟨line a b, ⟨a, b, hab, rfl⟩⟩) ∈ lenzFigure P)`
    `(hb : ∃ B : DualPlane P, (b, B) ∈ lenzFigure P) :`
    `lenzFigure P = {x | x.1 ∈ x.2.1}` (Claim 34.8.3)
* `lemma lenzFigure_eq_full_of_not_collinear (hPP : IsProjectivePlane P)`
    `(hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M) :`
    `lenzFigure P = {x | x.1 ∈ x.2.1}`
* `theorem lenz_classification (hPP : IsProjectivePlane P) :`
    `∃ t : LenzType, HasLenzFigure P t` (Thm 34.8.1, Lenz)
* `theorem hasLenzTypeAtLeast_pointLine_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `HasLenzTypeAtLeast P .pointLine ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocPlus`
    (Thm 34.8.6 (1))
* `theorem hasLenzTypeAtLeast_point_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `HasLenzTypeAtLeast P .point ↔ ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssocPlus` (Thm 34.8.6 (2))
* `theorem hasLenzTypeAtLeast_line_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `HasLenzTypeAtLeast P .line ↔ ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssocPlus` (Thm 34.8.6 (3))
* `theorem hasLenzTypeAtLeast_pointAndLine_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzTypeAtLeast P .pointAndLine ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus` (Thm 34.8.6 (4))
* `theorem hasLenzTypeAtLeast_full_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `HasLenzTypeAtLeast P .full ↔ ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus ∧`
    `(B.toTernar hPP h4).IsAltDot` (Thm 34.8.6 (5))

### `LenzBarlotti.lean` (§34.9, Part 1)
* `inductive LenzBarlottiType` (Thm 34.9.1, Def 34.9.13, `deriving DecidableEq`):
    `emptyEmpty | emptyPoint | emptyTwo | emptyTri | emptyDiag | pointLineEmpty |`
    `pointLinePoint | lineEmpty | lineParallel | lineInv | pointEmpty | pointEq |`
    `pointInv | plusEmpty | starEmpty | starPoint | fullEmpty | fullFull`
* `def HasLenzBarlottiFigure (P : Type u) [Liner P] : LenzBarlottiType → Prop` (Thm 34.9.1):
    * `.emptyEmpty => lenzBarlottiFigure P = ∅`
    * `.emptyPoint => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧ lenzBarlottiFigure P = {(p, L)}`
    * `.emptyTwo => ∃ (p q : P) (L Λ : DualPlane P),`
        `p ∈ Λ.1 ∧ p ∉ L.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧ lenzBarlottiFigure P = {(p, L), (q, Λ)}`
    * `.emptyTri => ∃ (a b c : P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c), c ∉ line a b ∧`
        `lenzBarlottiFigure P = {(a, ⟨line b c, ⟨b, c, hbc, rfl⟩⟩),`
        `(b, ⟨line a c, ⟨a, c, hac, rfl⟩⟩), (c, ⟨line a b, ⟨a, b, hab, rfl⟩⟩)}`
    * `.emptyDiag => ∃ (p : P) (L : DualPlane P) (_ : p ∈ L.1)`
        `(F : {x : P // x ∈ L.1 ∧ x ≠ p} ≃ {M : DualPlane P // p ∈ M.1 ∧ M ≠ L}),`
        `lenzBarlottiFigure P = {q | ∃ x : {x : P // x ∈ L.1 ∧ x ≠ p}, q = (x.1, (F x).1)}`
    * `.pointLineEmpty => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧`
        `lenzBarlottiFigure P = {(p, L)}`
    * `.pointLinePoint => ∃ (p q : P) (L Λ : DualPlane P),`
        `p ∈ L.1 ∧ p ∈ Λ.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧ lenzBarlottiFigure P = {(p, L), (q, Λ)}`
    * `.lineEmpty => ∃ L : DualPlane P, lenzBarlottiFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L}`
    * `.lineParallel => ∃ (L : DualPlane P) (p q : P), p ∈ L.1 ∧ q ∈ L.1 ∧ p ≠ q ∧`
        `lenzBarlottiFigure P =`
        `{x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ q ∈ x.2.1) ∨ (x.1 = q ∧ p ∈ x.2.1)}`
    * `.lineInv => ∃ (L : DualPlane P) (φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1}),`
        `Function.Involutive φ ∧ (∀ x, φ x ≠ x) ∧ IsKBalancedWith P 2 10 ∧`
        `lenzBarlottiFigure P =`
        `{x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ ∃ hx : x.1 ∈ L.1, (φ ⟨x.1, hx⟩).1 ∈ x.2.1}`
    * `.pointEmpty => ∃ p : P, lenzBarlottiFigure P = {x | x.1 = p ∧ p ∈ x.2.1}`
    * `.pointEq => ∃ (p : P) (L Λ : DualPlane P), p ∈ L.1 ∧ p ∈ Λ.1 ∧ L ≠ Λ ∧`
        `lenzBarlottiFigure P =`
        `{x | (x.1 = p ∧ p ∈ x.2.1) ∨ (x.1 ∈ L.1 ∧ x.2 = Λ) ∨ (x.1 ∈ Λ.1 ∧ x.2 = L)}`
    * `.pointInv => ∃ (p : P)`
        `(φ : {L : DualPlane P // p ∈ L.1} → {L : DualPlane P // p ∈ L.1}),`
        `Function.Involutive φ ∧ (∀ L, φ L ≠ L) ∧ IsKBalancedWith P 2 10 ∧`
        `lenzBarlottiFigure P = {x | (x.1 = p ∧ p ∈ x.2.1) ∨`
        `∃ L : {L : DualPlane P // p ∈ L.1}, x.1 ∈ L.1.1 ∧ x.2 = (φ L).1}`
    * `.plusEmpty => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧`
        `lenzBarlottiFigure P = {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)}`
    * `.starEmpty => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧`
        `lenzBarlottiFigure P = {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p}`
    * `.starPoint => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧`
        `lenzBarlottiFigure P = {x | (x.1 ∈ L.1 ∧ x.2.1 = line x.1 p) ∨ (x.1 = p ∧ x.2 = L)}`
    * `.fullEmpty => lenzBarlottiFigure P = {x | x.1 ∈ x.2.1}`
    * `.fullFull => lenzBarlottiFigure P = Set.univ`
* `def HasLenzBarlottiTypeAtLeast (P : Type u) [Liner P] : LenzBarlottiType → Prop`
    (Def 34.9.13; same witness shapes as `HasLenzBarlottiFigure` with `⊆ lenzBarlottiFigure P`
    instead of `=`, omitting `IsKBalancedWith P 2 10`, `.emptyEmpty => True`,
    `.fullFull => lenzBarlottiFigure P = Set.univ`)
* `lemma ProjectiveBase.isPointLineTransitive_diagInf_unitVert_iff (B : ProjectiveBase P)`
    `(hPP : IsProjectivePlane P) (h4 : IsLong P 4) :`
    `IsPointLineTransitive P (B.diagInf hPP) (line B.u B.e) ↔`
    `(B.toAffineBase hPP h4).IsDiagScale (B.affPlane_isAffinePlane hPP h4)`
* `theorem hasLenzBarlottiTypeAtLeast_emptyPoint_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .emptyPoint ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocDot`
    (Thm 34.9.14 `(∘•)`)
* `theorem hasLenzBarlottiTypeAtLeast_emptyTwo_tfae (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : List.TFAE` (Thm 34.9.14 `(∘·.·)`)
    1. `HasLenzBarlottiTypeAtLeast P .emptyTwo`
    2. `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
       `(B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssocDot`
    3. `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
       `(B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssocDot`
* `theorem hasLenzBarlottiTypeAtLeast_emptyTri_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .emptyTri ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocDot` (Thm 34.9.14 `(∘∴)`)
* `theorem hasLenzBarlottiTypeAtLeast_emptyDiag_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .emptyDiag ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsAssocDot ∧ (B.toTernar hPP h4).IsDiagScale` (Thm 34.9.14 `(∘\)`)
* `theorem hasLenzBarlottiTypeAtLeast_pointLineEmpty_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .pointLineEmpty ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocPlus`
    (Thm 34.9.14 `(•∘)`)
* `theorem hasLenzBarlottiTypeAtLeast_pointLinePoint_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .pointLinePoint ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssoc`
    (Thm 34.9.14 `(••)`)
* `theorem hasLenzBarlottiTypeAtLeast_lineEmpty_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .lineEmpty ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssocPlus`
    (Thm 34.9.14 `(-∘)`)
* `theorem hasLenzBarlottiTypeAtLeast_lineParallel_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .lineParallel ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssoc`
    (Thm 34.9.14 `(-‖)`)
* `theorem hasLenzBarlottiTypeAtLeast_pointEmpty_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .pointEmpty ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssocPlus`
    (Thm 34.9.14 `(|∘)`)
* `theorem hasLenzBarlottiTypeAtLeast_pointEq_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .pointEq ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssoc` (Thm 34.9.14 `(|=)`)
* `theorem hasLenzBarlottiTypeAtLeast_plusEmpty_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .plusEmpty ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus` (Thm 34.9.14 `(+∘)`)
* `theorem hasLenzBarlottiTypeAtLeast_fullEmpty_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .fullEmpty ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus ∧`
    `(B.toTernar hPP h4).IsAltDot` (Thm 34.9.14 `(□∘)`)
* `theorem hasLenzBarlottiTypeAtLeast_fullFull_iff (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) : HasLenzBarlottiTypeAtLeast P .fullFull ↔`
    `∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧`
    `(B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssoc` (Thm 34.9.14 `(□■)`)
* `theorem isDesarguesian_iff_dual_isDesarguesian (hPP : IsProjectivePlane P) :`
    `letI := dualLiner hPP; IsDesarguesian P ↔ IsDesarguesian (DualPlane P)` (Cor 34.9.15)

### `LenzBarlottiClass.lean` (§34.9, Theorem 34.9.1)
* `lemma mem_lenzBarlottiFigure_map_equiv {p : P} {L : DualPlane P}`
    `(h : (p, L) ∈ lenzBarlottiFigure P) (Φ : LinerEquiv P P) :`
    `(Φ p, ⟨Φ '' L.1, (Φ.isLine_image_iff L.1).mpr L.2⟩) ∈ lenzBarlottiFigure P`
* `lemma lenzBarlottiFigure_eq_univ_of_isDesarguesian (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) (hDes : IsDesarguesian P) : lenzBarlottiFigure P = Set.univ`
* `lemma mem_lenzBarlottiFigure_dual_iff (hPP : IsProjectivePlane P)`
    `(p : P) (L : DualPlane P) : letI := dualLiner hPP;`
    `(L, ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩) ∈`
    `lenzBarlottiFigure (DualPlane P) ↔ (p, L) ∈ lenzBarlottiFigure P`
* `lemma exists_aut_ne_of_mem_lenzBarlottiFigure (hPP : IsProjectivePlane P)`
    `(h4 : IsLong P 4) {p q : P} {M : DualPlane P} (hqM : q ∉ M.1)`
    `(htr : (q, M) ∈ lenzBarlottiFigure P) (hpq : p ≠ q) (hpM : p ∉ M.1) :`
    `∃ Φ : LinerEquiv P P, Φ p ≠ p`
* `lemma lenzBarlotti_of_lenz_full (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hLenz : HasLenzFigure P .full) :`
    `HasLenzBarlottiFigure P .fullEmpty ∨ HasLenzBarlottiFigure P .fullFull`
* `lemma aut_fixes_of_lenz_pointAndLine (hPP : IsProjectivePlane P) {p : P}`
    `{L : DualPlane P} (hpL : p ∈ L.1)`
    `(hfig : lenzFigure P = {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)})`
    `(Φ : LinerEquiv P P) : Φ p = p ∧ Φ '' L.1 = L.1`
* `lemma lenzBarlotti_of_lenz_pointAndLine (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hLenz : HasLenzFigure P .pointAndLine) : HasLenzBarlottiFigure P .plusEmpty`
* `lemma aut_fixes_of_lenz_line {L : DualPlane P}`
    `(hfig : lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L}) (Φ : LinerEquiv P P) :`
    `Φ '' L.1 = L.1`
* `lemma mem_line_and_ne_of_lenz_line (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `{L : DualPlane P} (hfig : lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L})`
    `{q : P} {M : DualPlane P} (hqM : q ∉ M.1) (htr : (q, M) ∈ lenzBarlottiFigure P) :`
    `q ∈ L.1 ∧ M ≠ L`
* `lemma isKBalancedWith_ten_of_involution (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hSmall8 : ¬ IsLong P 8 → IsDesarguesian P) {L : DualPlane P}`
    `(φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1})`
    `(hinv : Function.Involutive φ) (hirrefl : ∀ x, φ x ≠ x)`
    `(h_imp : ∀ (x : {x : P // x ∈ L.1}) (M : DualPlane P),`
    `M ≠ L → (x.1, M) ∈ lenzBarlottiFigure P → (φ x).1 ∈ M.1)`
    `(h_ex : ∀ x : {x : P // x ∈ L.1},`
    `∃ M : DualPlane P, M ≠ L ∧ (φ x).1 ∈ M.1 ∧ (x.1, M) ∈ lenzBarlottiFigure P) :`
    `IsKBalancedWith P 2 10`
* `lemma lenzBarlotti_of_lenz_line (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hSmall8 : ¬ IsLong P 8 → IsDesarguesian P) (hLenz : HasLenzFigure P .line) :`
    `HasLenzBarlottiFigure P .lineEmpty ∨ HasLenzBarlottiFigure P .lineParallel ∨`
    `HasLenzBarlottiFigure P .lineInv`
* `lemma lenzBarlotti_of_lenz_point (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hSmall8 : ¬ IsLong P 8 → IsDesarguesian P) (hLenz : HasLenzFigure P .point) :`
    `HasLenzBarlottiFigure P .pointEmpty ∨ HasLenzBarlottiFigure P .pointEq ∨`
    `HasLenzBarlottiFigure P .pointInv`
* `lemma lenzBarlotti_of_lenz_star (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hLenz : HasLenzFigure P .star) :`
    `HasLenzBarlottiFigure P .starEmpty ∨ HasLenzBarlottiFigure P .starPoint`
* `lemma lenzBarlotti_of_lenz_pointLine (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)`
    `(hTF : ∀ B : ProjectiveBase P, ¬ (B.toTernar hPP h4).IsCorps →`
    `∀ c, c ≠ (B.toTernar hPP h4).one → ∀ n : ℕ, 0 < n →`
    `(B.toTernar hPP h4).dotPow c n ≠ (B.toTernar hPP h4).one)`
    `(hLenz : HasLenzFigure P .pointLine) :`
    `HasLenzBarlottiFigure P .pointLineEmpty ∨ HasLenzBarlottiFigure P .pointLinePoint`
* `lemma lenzBarlotti_of_lenz_empty (hPP : IsProjectivePlane P) (h4 : IsLong P 4)`
    `(hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)`
    `(hOrder9 : IsKBalancedWith P 2 10 → lenzFigure P = ∅ → lenzBarlottiFigure P = ∅)`
    `(hLenz : HasLenzFigure P .empty) :`
    `HasLenzBarlottiFigure P .emptyEmpty ∨ HasLenzBarlottiFigure P .emptyPoint ∨`
    `HasLenzBarlottiFigure P .emptyTwo ∨ HasLenzBarlottiFigure P .emptyTri ∨`
    `HasLenzBarlottiFigure P .emptyDiag`
* `theorem lenzBarlotti_classification (hPP : IsProjectivePlane P)`
    `(hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)`
    `(hOrder9 : IsKBalancedWith P 2 10 → lenzFigure P = ∅ → lenzBarlottiFigure P = ∅)`
    `(hTF : ∀ (h4 : IsLong P 4) (B : ProjectiveBase P), ¬ (B.toTernar hPP h4).IsCorps →`
    `∀ c, c ≠ (B.toTernar hPP h4).one → ∀ n : ℕ, 0 < n →`
    `(B.toTernar hPP h4).dotPow c n ≠ (B.toTernar hPP h4).one) :`
    `∃ t : LenzBarlottiType, HasLenzBarlottiFigure P t` (Thm 34.9.1, Barlotti)

### `CentralMatrix.lean` (§34.10, Part 1)
* `def centralLevel (P : Type u) [Liner P] (κ : Cardinal.{u}) :`
    `Set (P × DualPlane P) := {x | #(autCentralAxial P x.1 x.2.1) = κ}` (Def 34.10.1)
* `def centralSpectrum (P : Type u) [Liner P] : Set Cardinal.{u} :=`
    `Set.range (fun x : P × DualPlane P => #(autCentralAxial P x.1 x.2.1))` (Def 34.10.1)
* `noncomputable def centralLevelNat (P : Type u) [Liner P] (n : ℕ) :`
    `Set (P × DualPlane P) := {x | Nat.card (autCentralAxial P x.1 x.2.1) = n}`
* `noncomputable def centralSpectrumNat (P : Type u) [Liner P] : Set ℕ :=`
    `Set.range (fun x : P × DualPlane P => Nat.card (autCentralAxial P x.1 x.2.1))`
* `noncomputable def centralLevelSize (P : Type u) [Liner P] (κ : Cardinal.{u}) :`
    `Cardinal.{u} := #(centralLevel P κ)` (Def 34.10.7 (1))
* `noncomputable def centralLevelRank (P : Type u) [Liner P]`
    `(hPP : IsProjectivePlane P) (κ : Cardinal.{u}) : Cardinal.{u} × Cardinal.{u} :=`
    `letI := dualLiner hPP;`
    `(rank (Prod.fst '' centralLevel P κ), rank (Prod.snd '' centralLevel P κ))`
    (Def 34.10.7 (2))
* `lemma mem_centralLevelNat_iff {n : ℕ} {x : P × DualPlane P} :`
    `x ∈ centralLevelNat P n ↔ Nat.card (autCentralAxial P x.1 x.2.1) = n`
* `lemma mem_centralSpectrumNat_iff {n : ℕ} :`
    `n ∈ centralSpectrumNat P ↔`
    `∃ (p : P) (L : DualPlane P), Nat.card (autCentralAxial P p L.1) = n`
* `theorem autCentralAxial_eval_injective (hPP : IsProjectivePlane P)`
    `{p : P} {L : Set P} (hL : IsLine L) {x : P} (hx : x ∉ insert p L) :`
    `Function.Injective (fun A : autCentralAxial P p L => A.1 x)` (Prop 34.10.2)
* `lemma IsProjectivePlane.exists_not_mem_insert_line (hPP : IsProjectivePlane P)`
    `(p : P) {L : Set P} (hL : IsLine L) : ∃ a : P, a ∉ insert p L`
* `lemma card_line_sdiff_insert (hPP : IsProjectivePlane P) [Fintype P] {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {p a : P} {L : Set P} (hL : IsLine L)`
    `(ha : a ∉ insert p L) :`
    `(Finset.univ.filter (fun x : P => x ∈ line p a ∧ x ∉ insert p L)).card =`
    `if p ∈ L then n else n - 1`
* `theorem card_autCentralAxial_dvd (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {p : P} {L : Set P} (hL : IsLine L) :`
    `Nat.card (autCentralAxial P p L) ∣ if p ∈ L then n else n - 1` (Cor 34.10.3)
* `theorem mem_centralSpectrumNat_dvd (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {k : ℕ} (hk : k ∈ centralSpectrumNat P) :`
    `k ∣ n ∨ k ∣ n - 1` (Cor 34.10.4)
* `theorem isPointLineTransitive_iff_card_autCentralAxial (hPP : IsProjectivePlane P)`
    `[Finite P] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {p : P} {L : Set P}`
    `(hL : IsLine L) : IsPointLineTransitive P p L ↔`
    `Nat.card (autCentralAxial P p L) = if p ∈ L then n else n - 1` (Rem 34.10.6)
* `lemma two_le_order_of_isProjectivePlane (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) : 2 ≤ n`
* `theorem isPappian_iff_centralSpectrumNat_eq (hPP : IsProjectivePlane P) [Finite P]`
    `{n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :`
    `IsPappian P ↔ centralSpectrumNat P = {n, n - 1}` (Prop 34.10.5)

### `Gleason.lean` (§34.10, Part 2)
* `noncomputable def lenzGraphVertices (P : Type u) [Liner P] : Set (P × DualPlane P) :=`
    `{x | x.1 ∈ x.2.1 ∧ 1 < Nat.card (autCentralAxial P x.1 x.2.1)}` (Def 34.10.11)
* `def lenzGraphAdj (x y : P × DualPlane P) : Prop :=`
    `x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)` (Def 34.10.11)
* `def IsLenzGraphLineWide (P : Type u) [Liner P] : Prop :=`
    `∀ L : DualPlane P, ∃ p q : P, p ≠ q ∧`
    `(p, L) ∈ lenzGraphVertices P ∧ (q, L) ∈ lenzGraphVertices P` (Def 34.10.11)
* `def IsLenzGraphPointWide (P : Type u) [Liner P] : Prop :=`
    `∀ p : P, ∃ L Λ : DualPlane P, L ≠ Λ ∧`
    `(p, L) ∈ lenzGraphVertices P ∧ (p, Λ) ∈ lenzGraphVertices P` (Def 34.10.11)
* `def IsLenzGraphWide (P : Type u) [Liner P] : Prop :=`
    `IsLenzGraphLineWide P ∧ IsLenzGraphPointWide P` (Def 34.10.11)
* `def IsLenzGraphConnected (P : Type u) [Liner P] : Prop :=`
    `∀ x ∈ lenzGraphVertices P, ∀ y ∈ lenzGraphVertices P,`
    `Relation.ReflTransGen (fun u v => u ∈ lenzGraphVertices P ∧`
    `v ∈ lenzGraphVertices P ∧ lenzGraphAdj u v) x y` (Def 34.10.11)
* `def autAxis (P : Type u) [Liner P] (hPP : IsProjectivePlane P) {L : Set P}`
    `(hL : IsLine L) : Subgroup (LinerEquiv P P)`
    (carrier `{A : LinerEquiv P P | ∃ x ∈ L, A ∈ autCentralAxial P x L}`)
* `lemma mem_autAxis_iff (hPP : IsProjectivePlane P) {L : Set P} (hL : IsLine L)`
    `{A : LinerEquiv P P} : A ∈ autAxis P hPP hL ↔ ∃ x ∈ L, A ∈ autCentralAxial P x L`
* `noncomputable def autCentralAxialDualEquiv (hPP : IsProjectivePlane P)`
    `(p : P) (L : DualPlane P) : letI := dualLiner hPP;`
    `autCentralAxial P p L.1 ≃* autCentralAxial (DualPlane P) L (dualPencil p)`
* `lemma natCard_autCentralAxial_dual (hPP : IsProjectivePlane P)`
    `(p : P) (L : DualPlane P) : letI := dualLiner hPP;`
    `Nat.card (autCentralAxial (DualPlane P) L (dualPencil p)) =`
    `Nat.card (autCentralAxial P p L.1)`
* `lemma fintype_card_points_of_order (hPP : IsProjectivePlane P) [Fintype P] {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) : Fintype.card P = n ^ 2 + n + 1`
* `lemma fintype_card_dualPlane_of_order (hPP : IsProjectivePlane P)`
    `[Fintype (DualPlane P)] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :`
    `Fintype.card (DualPlane P) = n ^ 2 + n + 1`
* `lemma card_incident_pairs_of_order (hPP : IsProjectivePlane P) [Fintype P]`
    `[Fintype (DualPlane P)] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :`
    `(Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1)).card =`
    `(n ^ 2 + n + 1) * (n + 1)`
* `lemma card_nonincident_pairs_of_order (hPP : IsProjectivePlane P) [Fintype P]`
    `[Fintype (DualPlane P)] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :`
    `(Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1)).card =`
    `(n ^ 2 + n + 1) * n ^ 2`
* `lemma natCard_autAxis_eq_one_add_sum (hPP : IsProjectivePlane P) [Fintype P]`
    `{L : Set P} (hL : IsLine L) : Nat.card (autAxis P hPP hL) =`
    `1 + ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ L),`
    `(Nat.card (autCentralAxial P x L) - 1)`
* `lemma natCard_autAxis_dvd (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {L : Set P} (hL : IsLine L) :`
    `Nat.card (autAxis P hPP hL) ∣ n ^ 2`
* `lemma exists_aut_fix_line_map_point (hPP : IsProjectivePlane P) [Finite P]`
    `(hPW : IsLenzGraphPointWide P) {p : ℕ} (hp : Nat.Prime p)`
    `(hdvd : ∀ x ∈ lenzGraphVertices P, p ∣ Nat.card (autCentralAxial P x.1 x.2.1))`
    `{L : Set P} (hL : IsLine L) {x y : P} (hxL : x ∈ L) (hyL : y ∈ L) :`
    `∃ A : LinerEquiv P P, A '' L = L ∧ A x = y` (Claim 34.10.13)
* `lemma natCard_autCentralAxial_eq_of_mem_line (hPP : IsProjectivePlane P) [Finite P]`
    `(hPW : IsLenzGraphPointWide P) {p : ℕ} (hp : Nat.Prime p)`
    `(hdvd : ∀ x ∈ lenzGraphVertices P, p ∣ Nat.card (autCentralAxial P x.1 x.2.1))`
    `{L : Set P} (hL : IsLine L) {x y : P} (hxL : x ∈ L) (hyL : y ∈ L) :`
    `Nat.card (autCentralAxial P x L) = Nat.card (autCentralAxial P y L)` (Claim 34.10.14)
* `theorem gleason_centralMatrix_tfae (hPP : IsProjectivePlane P) [Fintype P]`
    `[Fintype (DualPlane P)] {n : ℕ} (hn : 3 ≤ n)`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) : List.TFAE` (Thm 34.10.12, Gleason)
    1. `IsPappian P`
    2. `IsDesarguesian P`
    3. `centralSpectrumNat P = {n, n - 1}`
    4. `centralLevelNat P (n - 1) = {x : P × DualPlane P | x.1 ∉ x.2.1}`
    5. `(Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P (n - 1))).card =`
       `(n ^ 2 + n + 1) * n ^ 2`
    6. `centralLevelNat P n = {x : P × DualPlane P | x.1 ∈ x.2.1}`
    7. `(Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P n)).card =`
       `(n ^ 2 + n + 1) * (n + 1)`
    8. `∀ L : Set P, IsLine L → IsTranslationLine P L`
    9. `∀ (L : DualPlane P) (x : P), x ∈ L.1 → 1 < Nat.card (autCentralAxial P x L.1)`
    10. `IsLenzGraphWide P ∧ IsLenzGraphConnected P`
    11. `IsLenzGraphWide P ∧ ∃ p : ℕ, Nat.Prime p ∧`
        `∀ x ∈ lenzGraphVertices P, p ∣ Nat.card (autCentralAxial P x.1 x.2.1)`
    12. `IsLenzGraphWide P ∧ IsPrimePow n`

### `LenzWeight.lean` (§34.10, Part 3)
* `noncomputable def lenzWeight (P : Type u) [Liner P] [Fintype P]`
    `[Fintype (DualPlane P)] : ℕ :=`
    `∑ x ∈ Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1),`
    `(Nat.card (autCentralAxial P x.1 x.2.1) - 1)` (Def 34.10.15 (1))
* `noncomputable def lenzBarlottiWeight (P : Type u) [Liner P] [Fintype P]`
    `[Fintype (DualPlane P)] : ℕ :=`
    `∑ x : P × DualPlane P, (Nat.card (autCentralAxial P x.1 x.2.1) - 1)` (Def 34.10.15 (2))
* `noncomputable def lenzNorm (P : Type u) [Liner P] [Fintype P]`
    `[Fintype (DualPlane P)] (n : ℕ) : ℚ :=`
    `(lenzWeight P : ℚ) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1))` (Def 34.10.20 (1))
* `noncomputable def lenzBarlottiNorm (P : Type u) [Liner P] [Fintype P]`
    `[Fintype (DualPlane P)] (n : ℕ) : ℚ :=`
    `(lenzBarlottiWeight P : ℚ) /`
    `(((n : ℚ) ^ 2 + (n : ℚ) + 1) * ((n : ℚ) ^ 3 - (n : ℚ) ^ 2 - 1))` (Def 34.10.20 (2))
* `lemma one_le_natCard_autCentralAxial [Finite P] (p : P) (L : Set P) :`
    `1 ≤ Nat.card (autCentralAxial P p L)`
* `theorem lenzWeight_eq_zero_iff : lenzWeight P = 0 ↔`
    `∀ (p : P) (L : DualPlane P), p ∈ L.1 → Nat.card (autCentralAxial P p L.1) = 1`
    (Ex 34.10.18 (1))
* `theorem lenzBarlottiWeight_eq_zero_iff : lenzBarlottiWeight P = 0 ↔`
    `∀ (p : P) (L : DualPlane P), Nat.card (autCentralAxial P p L.1) = 1` (Ex 34.10.18 (2))
* `lemma lenzWeight_dual (hPP : IsProjectivePlane P)`
    `[Fintype (letI := dualLiner hPP; DualPlane (DualPlane P))] :`
    `letI := dualLiner hPP; lenzWeight (DualPlane P) = lenzWeight P`
* `lemma lenzNorm_dual (hPP : IsProjectivePlane P)`
    `[Fintype (letI := dualLiner hPP; DualPlane (DualPlane P))] (n : ℕ) :`
    `letI := dualLiner hPP; lenzNorm (DualPlane P) n = lenzNorm P n`
* `theorem lenzWeight_and_lenzBarlottiWeight_of_isPappian (hPP : IsProjectivePlane P)`
    `{n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hPap : IsPappian P) :`
    `lenzWeight P = (n + 1) * (n ^ 3 - 1) ∧`
    `lenzBarlottiWeight P = (n ^ 2 + n + 1) * (n ^ 3 - n ^ 2 - 1)` (Prop 34.10.17)
* `theorem isPappian_iff_lenzNorm_eq_one_and_lenzBarlottiNorm_eq_one`
    `(hPP : IsProjectivePlane P) {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :`
    `(IsPappian P ↔ lenzNorm P n = 1) ∧ (IsPappian P ↔ lenzBarlottiNorm P n = 1)`
    (Ex 34.10.22)
* `lemma exists_card_eq_order_or_forall_gt_one_of_autAxis_gt [Finite P]`
    `(hPP : IsProjectivePlane P) {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ))`
    `{L : Set P} (hL : IsLine L) (hpos : 0 < n * (n / n.minFac - 1))`
    `(hgt : n * (n / n.minFac - 1) < Nat.card (autAxis P hPP hL)) :`
    `(∃ x ∈ L, Nat.card (autCentralAxial P x L) = n) ∨`
    `∀ x ∈ L, 1 < Nat.card (autCentralAxial P x L)` (Lem 34.10.24)
* `theorem lenzNorm_lt_of_lenz_empty (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .empty) :`
    `lenzNorm P n < 1 / (n.minFac : ℚ)` (Prop 34.10.23 `(∘)`)
* `theorem lenzNorm_bounds_of_lenz_pointLine (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .pointLine) :`
    `let d := n / n.minFac;`
    `((n : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ≤ lenzNorm P n ∧`
    `lenzNorm P n ≤ (2 * (n : ℚ) * (d : ℚ) - (n : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) ∧`
    `(2 * (n : ℚ) * (d : ℚ) - (n : ℚ) - 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 3 - 1)) <`
    `2 / ((n : ℚ) * ((n : ℚ) + 1) * (n.minFac : ℚ))` (Prop 34.10.23 `(•)`)
* `theorem lenzNorm_bounds_of_lenz_line (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .line) :`
    `let d := n / n.minFac;`
    `1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) ≤ lenzNorm P n ∧`
    `lenzNorm P n ≤ ((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) ∧`
    `((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) < 1 / ((n : ℚ) * (n.minFac : ℚ))`
    (Prop 34.10.23 `(-)`)
* `theorem lenzNorm_bounds_of_lenz_point (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .point) :`
    `let d := n / n.minFac;`
    `1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) ≤ lenzNorm P n ∧`
    `lenzNorm P n ≤ ((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) ∧`
    `((n : ℚ) * (d : ℚ) - 1) / ((n : ℚ) ^ 3 - 1) < 1 / ((n : ℚ) * (n.minFac : ℚ))`
    (Prop 34.10.23 `(|)`)
* `theorem lenzNorm_eq_of_lenz_star (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .star) :`
    `lenzNorm P n = 1 / ((n : ℚ) ^ 2 + (n : ℚ) + 1) ∧ lenzNorm P n < 1 / (n : ℚ) ^ 2`
    (Prop 34.10.23 `(✳)`)
* `theorem lenzNorm_eq_of_lenz_pointAndLine (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .pointAndLine) :`
    `lenzNorm P n = (2 * (n : ℚ) + 1) / (((n : ℚ) + 1) * ((n : ℚ) ^ 2 + (n : ℚ) + 1)) ∧`
    `lenzNorm P n < 2 / (n : ℚ) ^ 2` (Prop 34.10.23 `(+)`)
* `theorem lenzNorm_eq_one_of_lenz_full (hPP : IsProjectivePlane P) {n : ℕ}`
    `(hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hLenz : HasLenzFigure P .full) :`
    `lenzNorm P n = 1` (Prop 34.10.23 `(□)`)
* `theorem lenzNorm_lt_inv_minFac_of_not_isDesarguesian (hPP : IsProjectivePlane P)`
    `{n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) (hNotDes : ¬ IsDesarguesian P) :`
    `lenzNorm P n < 1 / (n.minFac : ℚ)` (Cor 34.10.25)

### `SpreadBridge.lean` (§33.8)
* `lemma IsAffinePlane.isCompletelyRegular (hAP : IsAffinePlane X) : IsCompletelyRegular X`
* `lemma IsAffinePlane.nonempty (hAP : IsAffinePlane X) : Nonempty X`
* `lemma IsAffinePlane.spreadCompletion_L_inl_iff (hAP : IsAffinePlane X) (x y z : X) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `L (Sum.inl x : SpreadCompletion X) (Sum.inl y) (Sum.inl z) ↔ L x y z`
* `noncomputable def IsAffinePlane.inlEquiv (hAP : IsAffinePlane X) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X))`
* `theorem IsAffinePlane.spreadCompletion_isProjectivePlane (hAP : IsAffinePlane X) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `IsProjectivePlane (SpreadCompletion X)`
* `lemma IsAffinePlane.isLine_horizon (hAP : IsAffinePlane X) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `IsLine (Set.range (Sum.inr : Boundary X → SpreadCompletion X))`
* `def IsAffinePlane.horizonLine (hAP : IsAffinePlane X) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `DualPlane (SpreadCompletion X) := ⟨Set.range Sum.inr, hAP.isLine_horizon⟩`
* `noncomputable def IsAffinePlane.barLine (hAP : IsAffinePlane X) (L : Set X)`
    `(hL : IsLine L) : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `DualPlane (SpreadCompletion X) :=`
    `⟨insert (Sum.inr (hAP.direction hL)) (Sum.inl '' L),`
    `spreadCompletion_line_of_isSpreadingLine hAP.isKRanked_three (hAP.isSpreadingLine hL)⟩`
* `lemma IsAffinePlane.barLine_ne_horizon (hAP : IsAffinePlane X) {L : Set X}`
    `(hL : IsLine L) : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `hAP.barLine L hL ≠ hAP.horizonLine`
* `lemma IsAffinePlane.barLine_injective (hAP : IsAffinePlane X) {L₁ L₂ : Set X}`
    `(hL₁ : IsLine L₁) (hL₂ : IsLine L₂)`
    `(h : hAP.barLine L₁ hL₁ = hAP.barLine L₂ hL₂) : L₁ = L₂`
* `lemma IsAffinePlane.mem_barLine_inl_iff (hAP : IsAffinePlane X) {L : Set X}`
    `(hL : IsLine L) (x : X) : (Sum.inl x : SpreadCompletion X) ∈ (hAP.barLine L hL).1 ↔ x ∈ L`
* `lemma IsAffinePlane.mem_barLine_inr_iff (hAP : IsAffinePlane X) {L : Set X}`
    `(hL : IsLine L) (d : Boundary X) :`
    `(Sum.inr d : SpreadCompletion X) ∈ (hAP.barLine L hL).1 ↔ d = hAP.direction hL`
* `lemma IsAffinePlane.dualPlane_eq_horizon_or_barLine (hAP : IsAffinePlane X) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `∀ M : DualPlane (SpreadCompletion X),`
    `M = hAP.horizonLine ∨ ∃ (L : Set X) (hL : IsLine L), M = hAP.barLine L hL`
* `noncomputable def IsAffinePlane.restrictToAffine (hAP : IsAffinePlane X)`
    `(A : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `LinerEquiv (SpreadCompletion X) (SpreadCompletion X))`
    `(hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1) : LinerEquiv X X`
* `lemma IsAffinePlane.restrictToAffine_spec (hAP : IsAffinePlane X)`
    `(A : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `LinerEquiv (SpreadCompletion X) (SpreadCompletion X))`
    `(hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1) (x : X) :`
    `Sum.inl (hAP.restrictToAffine A hH x) = A (Sum.inl x)`
* `noncomputable def IsAffinePlane.extendToSpread (hAP : IsAffinePlane X)`
    `(Φ : LinerEquiv X X) : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `LinerEquiv (SpreadCompletion X) (SpreadCompletion X)`
* `lemma IsAffinePlane.extendToSpread_inl (hAP : IsAffinePlane X)`
    `(Φ : LinerEquiv X X) (x : X) : hAP.extendToSpread Φ (Sum.inl x) = Sum.inl (Φ x)`
* `lemma IsAffinePlane.extendToSpread_inr (hAP : IsAffinePlane X)`
    `(Φ : LinerEquiv X X) (d : Boundary X) :`
    `hAP.extendToSpread Φ (Sum.inr d) = Sum.inr (Φ.mapBoundary d)`
* `lemma IsAffinePlane.extendToSpread_horizon (hAP : IsAffinePlane X)`
    `(Φ : LinerEquiv X X) :`
    `hAP.extendToSpread Φ '' (hAP.horizonLine).1 = (hAP.horizonLine).1`
* `lemma IsAffinePlane.restrictToAffine_mapBoundary (hAP : IsAffinePlane X)`
    `(A : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `LinerEquiv (SpreadCompletion X) (SpreadCompletion X))`
    `(hH : A '' (hAP.horizonLine).1 = (hAP.horizonLine).1) (d : Boundary X) :`
    `A (Sum.inr d) = Sum.inr ((hAP.restrictToAffine A hH).mapBoundary d)`
* `theorem IsAffinePlane.mem_lenzBarlottiFigure_dir_horizon_iff (hAP : IsAffinePlane X)`
    `(d : Boundary X) : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `(Sum.inr d, hAP.horizonLine) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔`
    `d ∈ translationTrace X`
* `theorem IsAffinePlane.mem_lenzBarlottiFigure_dir_barLine_self_iff (hAP : IsAffinePlane X)`
    `{L : Set X} (hL : IsLine L) : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `(Sum.inr (hAP.direction hL), hAP.barLine L hL) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔`
    `L ∈ shearTrace X`
* `theorem IsAffinePlane.mem_lenzBarlottiFigure_pt_horizon_iff (hAP : IsAffinePlane X)`
    `(p : X) : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `(Sum.inl p, hAP.horizonLine) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔`
    `p ∈ centralTrace X`
* `theorem IsAffinePlane.mem_lenzBarlottiFigure_dir_barLine_ne_iff (hAP : IsAffinePlane X)`
    `{d : Boundary X} {L : Set X} (hL : IsLine L) (hLd : L ∉ d.1) :`
    `letI := spreadCompletionLiner hAP.isKRanked_three;`
    `(Sum.inr d, hAP.barLine L hL) ∈ lenzBarlottiFigure (SpreadCompletion X) ↔`
    `(d, L) ∈ hyperscaleTrace X`

### `INXTClassification.lean` (§33.8)
* `noncomputable def inxtRank (X : Type u) [Liner X] : ℕ × ℕ × ℕ × ℕ × ℕ :=`
    `(translationRank X, shearRank X, centralRank X,`
    `(hyperscaleTraceRank X).1, (hyperscaleTraceRank X).2)` (Def 33.8.1)
* `inductive INXTType` (Thm 33.8.2, 23 realizable types — cases 12 and 18 are impossible,
    `deriving DecidableEq`):
    `c01_00000 | c02_00011 | c03_00022_two | c04_00022_inv | c05_00022_diag | c06_00100 |`
    `c07_00111 | c08_00122 | c09_01000 | c10_01100 | c11_01112 | c13_02000 | c14_02100 |`
    `c15_10000 | c16_10011 | c17_12000 | c19_12221 | c20_20000 | c21_20023_grid |`
    `c22_20023_inv | c23_22000 | c24_23000 | c25_23323`
* `def HasINXTType (X : Type u) [Liner X] (hAP : IsAffinePlane X) : INXTType → Prop`
    (exact `inxtRank` and `translationTrace` / `shearTrace` / `centralTrace` /
    `hyperscaleTrace` shapes for each of the 23 realizable cases of Thm 33.8.2)
* `theorem inxt_classification (hAP : IsAffinePlane X)`
    `(hSmall8 : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `¬ IsLong (SpreadCompletion X) 8 → IsDesarguesian (SpreadCompletion X))`
    `(hOrder9 : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `IsKBalancedWith (SpreadCompletion X) 2 10 →`
    `lenzFigure (SpreadCompletion X) = ∅ → lenzBarlottiFigure (SpreadCompletion X) = ∅)`
    `(hTF : letI := spreadCompletionLiner hAP.isKRanked_three;`
    `∀ (h4 : IsLong (SpreadCompletion X) 4) (B : ProjectiveBase (SpreadCompletion X)),`
    `¬ (B.toTernar hAP.spreadCompletion_isProjectivePlane h4).IsCorps →`
    `∀ c, c ≠ (B.toTernar hAP.spreadCompletion_isProjectivePlane h4).one → ∀ n : ℕ, 0 < n →`
    `(B.toTernar hAP.spreadCompletion_isProjectivePlane h4).dotPow c n ≠`
    `(B.toTernar hAP.spreadCompletion_isProjectivePlane h4).one) :`
    `∃ t : INXTType, HasINXTType X hAP t` (Thm 33.8.2)
-/
