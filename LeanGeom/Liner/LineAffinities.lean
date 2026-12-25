import LeanGeom.Liner.LineAffinities.Affine
import LeanGeom.Liner.LineAffinities.Thalesian
import LeanGeom.Liner.LineAffinities.DesarguesianShears
import LeanGeom.Liner.LineAffinities.Desarguesian
import LeanGeom.Liner.LineAffinities.Homotheties

/-!
# Line Affinities and Homotheties in Affine Spaces (Chapter 15)

Topic barrel re-exporting Chapter 15 of *Liner Geometry* (`LeanGeom.Liner.LineAffinities.*`).
All declarations live in `namespace Liner` with `universe u` and `{X : Type u} [Liner X]`
(except `relCompAlt`, which only takes `{X : Type u}`).

---

## §15.1. Line Affinities in Affine Spaces (`LeanGeom.Liner.LineAffinities.Affine`)

- `def relCompAlt {X : Type u} (T₀ : Set (X × X)) :`
  `List (Set (X × X) × Set (X × X)) → Set (X × X)`
  - `| [] => T₀`
  - `| (T, R) :: l => relComp T (relComp R (relCompAlt T₀ l))`

- `lemma exists_mem_inter_dirLine_of_subset_plane`
  `(hAffSp : IsAffineSpace X) {P L : Set X} (hP : IsPlane P)`
  `(hL : IsLine L) (hLP : L ⊆ P)`
  `{d : Boundary X} (hdP : IsDirSubparallel d P) (hdL : ¬ IsDirSubparallel d L)`
  `{a : X} (ha : a ∈ P) :`
  `∃ b ∈ L, dirLine a d = dirLine b d`

- `theorem exists_lineShear_conj_shifts` **(Prop 15.1.1)**
  `(hAffSp : IsAffineSpace X) {R : Set (X × X)} (hR : IsLineShear R) (o' : X) :`
  `∃ S S' R' : Set (X × X),`
    `IsLineShift S ∧ IsLineShift S' ∧ IsLineShear R' ∧`
    `Prod.fst '' S = Prod.fst '' R ∧ Prod.snd '' S = Prod.fst '' R' ∧`
    `Prod.fst '' S' = Prod.snd '' R' ∧ Prod.snd '' S' = Prod.snd '' R ∧`
    `R = relComp S' (relComp R' S) ∧ (o', o') ∈ R'`

- `lemma isLineShift_eq_comp_two_shears`
  `(hAffSp : IsAffineSpace X) {S : Set (X × X)} (hS : IsLineShift S) :`
  `∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧`
    `Prod.fst '' R₁ = Prod.fst '' S ∧ Prod.snd '' R₁ = Prod.fst '' R₂ ∧`
    `Prod.snd '' R₂ = Prod.snd '' S ∧ S = relComp R₂ R₁`

- `lemma inLineAffMonoid_props`
  `(hAffSp : IsAffineSpace X) {F : Set (X × X)} (hF : InLineAffMonoid F) :`
  `IsPartialInj F ∧ IsFlatRel F ∧ (F = idRel Set.univ ∨ rank (Prod.fst '' F) ≤ 2)`

- `theorem exists_lineAffinity_alt_decomp` **(Cor 15.1.2)**
  `(hAffSp : IsAffineSpace X) {A : Set (X × X)} (hA : IsLineAffinity A) (o : X) :`
  `∃ (T₀ : Set (X × X)) (l : List (Set (X × X) × Set (X × X))),`
    `l ≠ [] ∧ IsLineTranslation T₀ ∧`
    `(∀ p ∈ l, IsLineTranslation p.1 ∧ IsLineShear p.2 ∧ (o, o) ∈ p.2) ∧`
    `A = relCompAlt T₀ l`

---

## §15.2. Line Affinities in Thalesian Affine Spaces (`LeanGeom.Liner.LineAffinities.Thalesian`)

- `theorem IsLineShear.conj_lineTranslation` **(Prop 15.2.1)**
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{R T : Set (X × X)} (hR : IsLineShear R) (hT : IsLineTranslation T)`
  `(hT_dom : Prod.fst '' T = Prod.fst '' R) (hT_rng : Prod.snd '' T = Prod.fst '' R) :`
  `IsLineTranslation (relComp R (relComp T (Liner.relInv R))) ∧`
  `Prod.fst '' relComp R (relComp T (Liner.relInv R)) = Prod.snd '' R ∧`
  `Prod.snd '' relComp R (relComp T (Liner.relInv R)) = Prod.snd '' R`

- `theorem exists_lineAffinity_thalesian_decomp` **(Thm 15.2.2)**
  `(hAffSp : IsAffineSpace X) (hTh : IsThalesian X)`
  `{A : Set (X × X)} (hA : IsLineAffinity A) (o : X) :`
  `∃ (T T' : Set (X × X)) (l : List (Set (X × X))),`
    `l ≠ [] ∧ IsLineTranslation T ∧ IsLineTranslation T' ∧`
    `(∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R) ∧`
    `A = relComp T' (relComp (l.foldr relComp (idRel Set.univ)) T) ∧`
    `(o ∈ Prod.fst '' A → T = idRel (Prod.fst '' A))`

---

## §15.3. Line Shears in Desarguesian Affine Spaces
(`LeanGeom.Liner.LineAffinities.DesarguesianShears`)

- `theorem isDesarguesian_iff_comp_lineShear` **(Thm 15.3.1)**
  `(hAffSp : IsAffineSpace X) :`
  `IsDesarguesian X ↔`
    `∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →`
      `Prod.snd '' P = Prod.fst '' R → Prod.fst '' P ≠ Prod.snd '' R →`
      `((Prod.fst '' P) ∩ (Prod.snd '' P) ∩ (Prod.snd '' R)).Nonempty →`
      `IsLineShear (relComp R P)`

- `lemma exists_lineShear_comp_eq` **(Lem 15.3.2)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{R R₁ : Set (X × X)} {o : X} (hR : IsLineShear R) (hR₁ : IsLineShear R₁)`
  `(hoR : (o, o) ∈ R) (hoR₁ : (o, o) ∈ R₁)`
  `(hdom : Prod.fst '' R₁ = Prod.fst '' R) (hrng_ne : Prod.snd '' R₁ ≠ Prod.snd '' R) :`
  `∃ R₂ : Set (X × X), IsLineShear R₂ ∧ (o, o) ∈ R₂ ∧`
    `Prod.fst '' R₂ = Prod.snd '' R₁ ∧ Prod.snd '' R₂ = Prod.snd '' R ∧`
    `R = relComp R₂ R₁`

- `lemma isLineShear_eq_comp_two_shears` **(Lem 15.3.3)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{R : Set (X × X)} {o : X} (hR : IsLineShear R) (hoR : (o, o) ∈ R) :`
  `∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧`
    `(o, o) ∈ R₁ ∧ (o, o) ∈ R₂ ∧ R = relComp R₂ R₁`

- `lemma comp_three_lineShears_eq_comp_two` **(Lem 15.3.4)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{P₁ P₂ P₃ : Set (X × X)} {o : X}`
  `(hP₁ : IsLineShear P₁) (hP₂ : IsLineShear P₂) (hP₃ : IsLineShear P₃)`
  `(ho₁ : (o, o) ∈ P₁) (ho₂ : (o, o) ∈ P₂) (ho₃ : (o, o) ∈ P₃) :`
  `∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧`
    `(o, o) ∈ R₁ ∧ (o, o) ∈ R₂ ∧ relComp P₃ (relComp P₂ P₁) = relComp R₂ R₁`

- `theorem foldr_lineShears_eq_comp_two` **(Cor 15.3.5)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{o : X} (l : List (Set (X × X))) (hl_ne : l ≠ [])`
  `(hl : ∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R) :`
  `∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧`
    `(o, o) ∈ R₁ ∧ (o, o) ∈ R₂ ∧`
    `l.foldr relComp (idRel Set.univ) = relComp R₂ R₁`

---

## §15.4. Line Affinities in Desarguesian Affine Spaces
(`LeanGeom.Liner.LineAffinities.Desarguesian`)

- `lemma exists_lineTranslation_comp_lineShear_of_not_isParallel` **(Lem 15.4.1)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{A : Set (X × X)} (hA : IsLineAffinity A)`
  `(hnpar : ¬ IsParallel (Prod.fst '' A) (Prod.snd '' A))`
  `{o : X} (ho : o ∈ Prod.fst '' A) :`
  `∃ T R : Set (X × X), IsLineTranslation T ∧ IsLineShear R ∧ (o, o) ∈ R ∧`
    `Prod.fst '' R = Prod.fst '' A ∧ Prod.snd '' R = Prod.fst '' T ∧`
    `Prod.snd '' T = Prod.snd '' A ∧ A = relComp T R`

- `lemma lineAffinity_eq_of_not_isParallel_of_two_points` **(Lem 15.4.2)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{F G : Set (X × X)} (hF : IsLineAffinity F) (hG : IsLineAffinity G)`
  `(hdom : Prod.fst '' F = Prod.fst '' G) (hrng : Prod.snd '' F = Prod.snd '' G)`
  `(hnpar : ¬ IsParallel (Prod.fst '' F) (Prod.snd '' F)) :`
  `F = G ↔ ∃ x y x' y' : X,`
    `x ≠ y ∧ (x, x') ∈ F ∧ (y, y') ∈ F ∧ (x, x') ∈ G ∧ (y, y') ∈ G`

- `theorem lineAffinity_eq_iff` **(Thm 15.4.3)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{F G : Set (X × X)} (hF : IsLineAffinity F) (hG : IsLineAffinity G) :`
  `F = G ↔ Prod.fst '' F = Prod.fst '' G ∧ Prod.snd '' F = Prod.snd '' G ∧`
    `∃ x y x' y' : X, x ≠ y ∧ (x, x') ∈ F ∧ (y, y') ∈ F ∧ (x, x') ∈ G ∧ (y, y') ∈ G`

- `theorem isDesarguesian_iff_existsUnique_lineAffinity` **(Cor 15.4.4)**
  `(hAffSp : IsAffineSpace X) :`
  `IsDesarguesian X ↔`
    `∀ x y x' y' : X, x ≠ y → x' ≠ y' →`
      `∃! A : Set (X × X), IsLineAffinity A ∧`
        `Prod.fst '' A = line x y ∧ Prod.snd '' A = line x' y' ∧`
        `(x, x') ∈ A ∧ (y, y') ∈ A`

- `theorem IsLineAffinity.eq_comp_two_shears_or_shifts` **(Cor 15.4.5)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{A : Set (X × X)} (hA : IsLineAffinity A) :`
  `∃ P₁ P₂ : Set (X × X),`
    `((IsLineShear P₁ ∧ IsLineShear P₂) ∨ (IsLineShift P₁ ∧ IsLineShift P₂)) ∧`
    `A = relComp P₂ P₁`

- `theorem IsLineAffinity.eq_comp_three_shears` **(Prop 15.4.6)**
  `(hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)`
  `{A : Set (X × X)} (hA : IsLineAffinity A) :`
  `∃ R₁ R₂ R₃ : Set (X × X),`
    `IsLineShear R₁ ∧ IsLineShear R₂ ∧ IsLineShear R₃ ∧`
    `A = relComp R₃ (relComp R₂ R₁)`

---

## §15.5. Homotheties versus Line Shears (`LeanGeom.Liner.LineAffinities.Homotheties`)

- `theorem IsHomothety.comm_lineShear` **(Thm 15.5.1)**
  `(hAffSp : IsAffineSpace X)`
  `{H : LinerEquiv X X} (hH : IsHomothety H) {o : X} (hHo : H o = o)`
  `{R : Set (X × X)} (hR : IsLineShear R) (hoR : (o, o) ∈ R) :`
  `relComp (funGraph H) R = relComp R (funGraph H)`

- `theorem homothety_restrict_tfae` **(Thm 15.5.2, Claims 15.5.3–15.5.4)**
  `(hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) {o : X} (hoL : o ∈ L)`
  `{A : Set (X × X)} (hA_inj : IsPartialInj A)`
  `(hA_dom : Prod.fst '' A = L) (hA_rng : Prod.snd '' A = L) (hoA : (o, o) ∈ A) :`
  `List.TFAE` (1-based):
  1. `∃ H : LinerEquiv X X, IsHomothety H ∧ equivRestrict H L = A`
  2. `∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →`
     `∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →`
       `Prod.fst '' P = L → Prod.snd '' P = Λ → Prod.fst '' R = Λ → Prod.snd '' R = L →`
       `relComp A (relComp R P) = relComp (relComp R P) A`
  3. `∀ (Λ : Set X), IsLine Λ → L ∩ Λ = {o} →`
     `∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →`
       `Prod.fst '' P = Λ → Prod.snd '' P = L → Prod.fst '' R = Λ → Prod.snd '' R = L →`
       `relComp (relInv P) (relComp A P) = relComp (relInv R) (relComp A R)`
-/
