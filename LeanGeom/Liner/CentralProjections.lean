import LeanGeom.Liner.CentralProjections.ProjectiveSpace
import LeanGeom.Liner.CentralProjections.CentralProj
import LeanGeom.Liner.CentralProjections.LineProj
import LeanGeom.Liner.CentralProjections.Desargues
import LeanGeom.Liner.CentralProjections.Hessenberg
import LeanGeom.Liner.CentralProjections.Pappian

/-!
# Central Projections in Projective Spaces (Chapter 23, §23.1–§23.5)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/CentralProjections/`.

## API Index

All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted.

---
### §23.1 Projective Spaces & Central Projection Relations
(`CentralProjections/ProjectiveSpace.lean`)

* `def IsProjectiveSpace (X : Type u) [Liner X] : Prop :=`
  `IsLong X 3 ∧ IsProjective X ∧ (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)` (Def 23.1.1)
* `lemma IsProjectiveSpace.isLong_three (h : IsProjectiveSpace X) : IsLong X 3`
* `lemma IsProjectiveSpace.isProjective (h : IsProjectiveSpace X) : IsProjective X`
* `lemma IsProjectiveSpace.three_le_rank (h : IsProjectiveSpace X) :`
  `(3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)`
* `lemma IsProjectiveSpace.isStronglyRegular (h : IsProjectiveSpace X) : IsStronglyRegular X`
* `lemma IsProjectiveSpace.isRanked (h : IsProjectiveSpace X) : IsRanked X`
* `lemma IsProjectiveSpace.hasExchange (h : IsProjectiveSpace X) : HasExchange X`
* `lemma IsProjectiveSpace.isKRanked_three (h : IsProjectiveSpace X) : IsKRanked X 3`
* `theorem exists_projectiveSpace_iff {Y : Type u} (R : Y → Y → Y → Prop) :`
  `(∃ inst : Liner Y, inst.L = R ∧ @IsProjectiveSpace Y inst) ↔`
  `(∀ x z : Y, x ≠ z ↔ ∃ y : Y, R x y z ∧ x ≠ y ∧ y ≠ z) ∧`
  `(∀ x y : Y, R x x y ∧ R x y y) ∧`
  `(∀ {a b x y : Y}, R a x b → R a y b → x ≠ y → R x a y ∧ R x b y) ∧`
  `(∀ o x y p u : Y, R x p y → R y u o → p ≠ u → ∃ v : Y, R o v x ∧ R u v p) ∧`
  `(∃ x y z : Y, x ≠ z ∧ ¬ R x y z)` (Thm 23.1.2)
* `def centralProjRel (A B : Set X) (o : X) : Set (X × X) :=`
  `{p : X × X | p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 ∈ line o p.1}` (Prop 23.1.3)
* `lemma relInv_centralProjRel {A B : Set X} {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :`
  `relInv (centralProjRel A B o) = centralProjRel B A o`
* `lemma centralProjRel_isPartialFun {A B : Set X} (hB : IsFlat B) {o : X} (hoB : o ∉ B) :`
  `IsPartialFun (centralProjRel A B o)`
* `theorem centralProjRel_isPartialInj {A B : Set X} (hA : IsFlat A) (hB : IsFlat B)`
  `{o : X} (hoA : o ∉ A) (hoB : o ∉ B) : IsPartialInj (centralProjRel A B o)` (Prop 23.1.3)
* `theorem centralProjRel_isFlatRel (hProj : IsProjective X) {A B : Set X}`
  `(hA : IsFlat A) (hB : IsFlat B) {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :`
  `IsFlatRel (centralProjRel A B o)` (Prop 23.1.3)
* `lemma centralProjRel_self_of_mem_inter {A B : Set X} {o x : X} (hx : x ∈ A ∩ B) :`
  `(x, x) ∈ centralProjRel A B o` (Prop 23.1.3(1))
* `theorem centralProjRel_dom_eq_iff (hProj : IsProjective X) {A B : Set X}`
  `(hB : IsFlat B) {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :`
  `Prod.fst '' centralProjRel A B o = A ↔ A ⊆ flatHull (insert o B)` (Prop 23.1.3(2))
* `theorem centralProjRel_rng_eq_iff (hProj : IsProjective X) {A B : Set X}`
  `(hA : IsFlat A) {o : X} (hoA : o ∉ A) (hoB : o ∉ B) :`
  `Prod.snd '' centralProjRel A B o = B ↔ B ⊆ flatHull (insert o A)` (Prop 23.1.3(3))
* `theorem centralProjRel_dom_rng_of_coplanar (hProj : IsProjective X) {A B : Set X}`
  `(hcop : Coplanar A B) {o : X} (hoAB : o ∈ flatHull (A ∪ B)) (hoA : o ∉ A) (hoB : o ∉ B) :`
  `Prod.fst '' centralProjRel A B o = A ∧ Prod.snd '' centralProjRel A B o = B` (Prop 23.1.3(4))

---
### §23.2 Central Projections in Liners (`CentralProjections/CentralProj.lean`)

* `def IsCentralProjWith (P : Set (X × X)) (o : X) : Prop :=`
  `IsPartialFun P ∧ P = centralProjRel (Prod.fst '' P) (Prod.snd '' P) o` (Def 23.2.1(1))
* `def IsCentralProj (P : Set (X × X)) : Prop := ∃ o : X, IsCentralProjWith P o` (Def 23.2.1(2))
* `def IsLinePerspectivityWith (P : Set (X × X)) (o : X) : Prop :=`
  `IsCentralProjWith P o ∧ IsLine (Prod.fst '' P) ∧ IsLine (Prod.snd '' P)` (Def 23.2.1(3a))
* `def IsLinePerspectivity (P : Set (X × X)) : Prop :=`
  `IsCentralProj P ∧ IsLine (Prod.fst '' P) ∧ IsLine (Prod.snd '' P)` (Def 23.2.1(3b))
* `lemma IsLinePerspectivityWith.isLinePerspectivity {P : Set (X × X)} {o : X}`
  `(h : IsLinePerspectivityWith P o) : IsLinePerspectivity P`
* `lemma isLinePerspectivity_iff_exists {P : Set (X × X)} :`
  `IsLinePerspectivity P ↔ ∃ o : X, IsLinePerspectivityWith P o`
* `theorem centralProjRel_isCentralProjWith {A B : Set X} (hB : IsFlat B) {o : X} (hoB : o ∉ B) :`
  `IsCentralProjWith (centralProjRel A B o) o` (Ex 23.2.2(1))
* `theorem centralProjRel_isLinePerspectivityWith (hProj : IsProjective X) {A B : Set X}`
  `(hcop : Coplanar A B) {o : X} (hoAB : o ∈ flatHull (A ∪ B)) (hoA : o ∉ A) (hoB : o ∉ B) :`
  `IsLinePerspectivityWith (centralProjRel A B o) o ∧`
  `Prod.fst '' centralProjRel A B o = A ∧ Prod.snd '' centralProjRel A B o = B` (Ex 23.2.2(2))
* `theorem idRel_isCentralProjWith {A : Set X} (hA : IsFlat A) {o : X} (hoA : o ∉ A) :`
  `IsCentralProjWith (idRel A) o` (Ex 23.2.3)
* `theorem idRel_isCentralProj {A : Set X} (hA : IsFlat A) (hne : A ≠ Set.univ) :`
  `IsCentralProj (idRel A)` (Ex 23.2.3)
* `theorem IsCentralProjWith.mem_union_iff_rng_eq_singleton {P : Set (X × X)} {o : X}`
  `(hP : IsCentralProjWith P o) :`
  `o ∈ Prod.fst '' P ∪ Prod.snd '' P ↔ Prod.snd '' P = {o}` (Prop 23.2.4(1))
* `theorem IsCentralProjWith.isPartialInj_and_relInv {P : Set (X × X)} {o : X}`
  `(hP : IsCentralProjWith P o) (hdom : IsFlat (Prod.fst '' P))`
  `(ho : o ∉ Prod.fst '' P ∪ Prod.snd '' P) :`
  `IsPartialInj P ∧ IsCentralProjWith (relInv P) o` (Prop 23.2.4(2))
* `lemma IsCentralProjWith.self_mem_of_mem_inter {P : Set (X × X)} {o : X}`
  `(hP : IsCentralProjWith P o) {x : X} (hx : x ∈ Prod.fst '' P ∩ Prod.snd '' P) :`
  `(x, x) ∈ P` (Prop 23.2.4(3b))
* `theorem IsCentralProjWith.isFlatRel (hProj : IsProjective X) {P : Set (X × X)} {o : X}`
  `(hP : IsCentralProjWith P o) (hdom : IsFlat (Prod.fst '' P)) (hrng : IsFlat (Prod.snd '' P)) :`
  `IsFlatRel P` (Prop 23.2.4(3a))
* `theorem IsCentralProjWith.center_unique (h3long : IsLong X 3) {P : Set (X × X)} {o o' : X}`
  `(hP : IsCentralProjWith P o) (hP' : IsCentralProjWith P o')`
  `(hdom : IsFlat (Prod.fst '' P)) (hrng : IsFlat (Prod.snd '' P))`
  `(h2 : (2 : Cardinal.{u}) ≤ #(Prod.fst '' P)) (hne : Prod.fst '' P ≠ Prod.snd '' P) :`
  `o = o'` (Prop 23.2.4(4))
* `theorem IsLinePerspectivityWith.props {P : Set (X × X)} {o : X}`
  `(hP : IsLinePerspectivityWith P o) :`
  `IsPartialInj P ∧ Coplanar (Prod.fst '' P) (Prod.snd '' P) ∧`
  `(∀ x ∈ Prod.fst '' P ∩ Prod.snd '' P, (x, x) ∈ P) ∧`
  `o ∉ Prod.fst '' P ∪ Prod.snd '' P ∧`
  `IsLinePerspectivityWith (relInv P) o ∧`
  `(Prod.fst '' P ≠ Prod.snd '' P → o ∈ flatHull (Prod.fst '' P ∪ Prod.snd '' P))` (Cor 23.2.5)
* `theorem IsLinePerspectivity.existsUnique_center (h3long : IsLong X 3) {P : Set (X × X)}`
  `(hP : IsLinePerspectivity P) (hne : Prod.fst '' P ≠ Prod.snd '' P) :`
  `∃! o : X, IsCentralProjWith P o ∧`
  `o ∈ flatHull (Prod.fst '' P ∪ Prod.snd '' P) \ (Prod.fst '' P ∪ Prod.snd '' P)` (Cor 23.2.5)
* `lemma IsLinePerspectivity.eq_idRel_of_dom_eq_rng {P : Set (X × X)}`
  `(hP : IsLinePerspectivity P) (heq : Prod.fst '' P = Prod.snd '' P) :`
  `P = idRel (Prod.fst '' P)` (Cor 23.2.5)
* `inductive InLineProjMonoid : Set (X × X) → Prop` (Def 23.2.6(1)):
  - `| id : InLineProjMonoid (idRel Set.univ)`
  - `| of_linePersp {P : Set (X × X)} (hP : IsLinePerspectivity P) : InLineProjMonoid P`
  - `| comp {F G : Set (X × X)} (hF : InLineProjMonoid F) (hG : InLineProjMonoid G) :`
    `InLineProjMonoid (relComp F G)`
* `def IsLineProjectivity (F : Set (X × X)) : Prop :=`
  `IsPartialInj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F) ∧ InLineProjMonoid F`
  (Def 23.2.6(2))
* `lemma IsLinePerspectivity.isLineProjectivity {P : Set (X × X)} (hP : IsLinePerspectivity P) :`
  `IsLineProjectivity P`
* `lemma IsLinePerspectivity.relInv {P : Set (X × X)} (hP : IsLinePerspectivity P) :`
  `IsLinePerspectivity (relInv P)`
* `lemma InLineProjMonoid.relInv {F : Set (X × X)} (hF : InLineProjMonoid F) :`
  `InLineProjMonoid (relInv F)`
* `lemma IsLineProjectivity.relInv {F : Set (X × X)} (hF : IsLineProjectivity F) :`
  `IsLineProjectivity (relInv F)`
* `lemma IsLineProjectivity.comp {F G : Set (X × X)}`
  `(hF : IsLineProjectivity F) (hG : IsLineProjectivity G)`
  `(hmid : Prod.snd '' G = Prod.fst '' F) : IsLineProjectivity (relComp F G)`

---
### §23.3 Line Projectivities in Projective Spaces (`CentralProjections/LineProj.lean`)

* `def IsCollinearTriple (x₁ x₂ x₃ : X) : Prop :=`
  `x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ rank ({x₁, x₂, x₃} : Set X) = 2` (§23.3)
* `lemma isCollinearTriple_iff_mem_line {x₁ x₂ x₃ : X} :`
  `IsCollinearTriple x₁ x₂ x₃ ↔ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ x₃ ∈ line x₁ x₂`
* `theorem exists_lineProjectivity_collinearTriple (hPS : IsProjectiveSpace X)`
  `{x₁ x₂ x₃ z₁ z₂ z₃ : X}`
  `(hx : IsCollinearTriple x₁ x₂ x₃) (hz : IsCollinearTriple z₁ z₂ z₃) :`
  `∃ P : Set (X × X), IsLineProjectivity P ∧`
  `Prod.fst '' P = line x₁ x₂ ∧ Prod.snd '' P = line z₁ z₂ ∧`
  `(x₁, z₁) ∈ P ∧ (x₂, z₂) ∈ P ∧ (x₃, z₃) ∈ P ∧`
  `((∃ P₁ P₂ : Set (X × X), IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧`
  `    P = relComp P₂ P₁) ∨`
  ` (∃ P₁ P₂ P₃ : Set (X × X), IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧`
  `    IsLinePerspectivity P₃ ∧ P = relComp P₃ (relComp P₂ P₁)))` (Thm 23.3.1)

---
### §23.4 Line Projectivities in Desarguesian Projective Spaces
(`Desargues.lean`, `Hessenberg.lean`)

* `theorem isDesarguesian_iff_comp_linePerspectivity (hPS : IsProjectiveSpace X) :`
  `IsDesarguesian X ↔`
  `∀ (A B C : Set X) (P R : Set (X × X)),`
  `  IsLine A → IsLine B → IsLine C → (A ∩ B ∩ C).Nonempty → A ≠ C →`
  `  IsLinePerspectivity P → IsLinePerspectivity R →`
  `  Prod.fst '' P = A → Prod.snd '' P = B →`
  `  Prod.fst '' R = B → Prod.snd '' R = C →`
  `  IsLinePerspectivity (relComp R P)` (Thm 23.4.1)
* `theorem exists_linePerspectivity_comp_eq_of_concurrent (hPS : IsProjectiveSpace X)`
  `(hDes : IsDesarguesian X) {A B C D : Set X}`
  `(hA : IsLine A) (hB : IsLine B) (hC : IsLine C) (hD : IsLine D)`
  `(hconc : (A ∩ B ∩ C ∩ D).Nonempty) (hAC : A ≠ C) (hCD : C ≠ D)`
  `{P P' : Set (X × X)} (hP : IsLinePerspectivity P) (hP' : IsLinePerspectivity P')`
  `(hPdom : Prod.fst '' P = A) (hPrng : Prod.snd '' P = B)`
  `(hP'dom : Prod.fst '' P' = B) (hP'rng : Prod.snd '' P' = C)`
  `{o : X} (hoA : o ∉ A) (hoD : o ∉ D) (ho_plane : A ≠ D → o ∈ flatHull (A ∪ D)) :`
  `∃ R R' : Set (X × X), IsLinePerspectivityWith R o ∧ IsLinePerspectivity R' ∧`
  `Prod.fst '' R = A ∧ Prod.snd '' R = D ∧ Prod.fst '' R' = D ∧ Prod.snd '' R' = C ∧`
  `relComp P' P = relComp R' R` (Lem 23.4.2)
* `theorem exists_linePerspectivity_change_mid_right (hPS : IsProjectiveSpace X)`
  `(hDes : IsDesarguesian X) {L Λ L' Λ' : Set X}`
  `(hL : IsLine L) (hΛ : IsLine Λ) (hL' : IsLine L') (hΛ' : IsLine Λ')`
  `(hdisj : L ∩ Λ ∩ L' = ∅) {P P' : Set (X × X)} {o : X}`
  `(hP : IsLinePerspectivityWith P o) (hP' : IsLinePerspectivity P')`
  `(hPdom : Prod.fst '' P = L) (hPrng : Prod.snd '' P = Λ)`
  `(hP'dom : Prod.fst '' P' = Λ) (hP'rng : Prod.snd '' P' = L')`
  `(hLΛ' : (L ∩ Λ').Nonempty) (hΛ'ΛL' : (Λ' ∩ Λ ∩ L').Nonempty)`
  `(hL_ne : L ≠ Λ') (hL'_ne : Λ' ≠ L') (hoΛ' : o ∉ Λ') :`
  `∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧`
  `Prod.fst '' R = L ∧ Prod.snd '' R = Λ' ∧ Prod.fst '' R' = Λ' ∧ Prod.snd '' R' = L' ∧`
  `relComp P' P = relComp R' R` (Lem 23.4.3)
* `theorem exists_linePerspectivity_change_mid_left (hPS : IsProjectiveSpace X)`
  `(hDes : IsDesarguesian X) {L Λ L' Λ' : Set X}`
  `(hL : IsLine L) (hΛ : IsLine Λ) (hL' : IsLine L') (hΛ' : IsLine Λ')`
  `(hdisj : L ∩ Λ ∩ L' = ∅) {P P' : Set (X × X)} {o' : X}`
  `(hP : IsLinePerspectivity P) (hP' : IsLinePerspectivityWith P' o')`
  `(hPdom : Prod.fst '' P = L) (hPrng : Prod.snd '' P = Λ)`
  `(hP'dom : Prod.fst '' P' = Λ) (hP'rng : Prod.snd '' P' = L')`
  `(hΛ'L' : (Λ' ∩ L').Nonempty) (hLΛΛ' : (L ∩ Λ ∩ Λ').Nonempty)`
  `(hL_ne : L ≠ Λ') (hL'_ne : Λ' ≠ L') (ho'Λ' : o' ∉ Λ') :`
  `∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧`
  `Prod.fst '' R = L ∧ Prod.snd '' R = Λ' ∧ Prod.fst '' R' = Λ' ∧ Prod.snd '' R' = L' ∧`
  `relComp P' P = relComp R' R` (Lem 23.4.4)
* `lemma inter_nonempty_of_isLinePerspectivity (hProj : IsProjective X)`
  `{P : Set (X × X)} (hP : IsLinePerspectivity P) : (Prod.fst '' P ∩ Prod.snd '' P).Nonempty`
* `theorem comp_three_eq_comp_two_of_concurrent (hPS : IsProjectiveSpace X)`
  `(hDes : IsDesarguesian X) {P₁ P₂ P₃ : Set (X × X)}`
  `(hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂) (hP₃ : IsLinePerspectivity P₃)`
  `(h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)`
  `(hinter : (Prod.fst '' P₁ ∩ Prod.fst '' P₂ ∩ Prod.fst '' P₃).Nonempty ∨`
  `          (Prod.snd '' P₁ ∩ Prod.snd '' P₂ ∩ Prod.snd '' P₃).Nonempty) :`
  `∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧`
  `Prod.fst '' R = Prod.fst '' P₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧`
  `Prod.snd '' R' = Prod.snd '' P₃ ∧`
  `relComp P₃ (relComp P₂ P₁) = relComp R' R` (Lem 23.4.5)
* `theorem comp_three_eq_comp_two_of_dom_ne_rng (hPS : IsProjectiveSpace X)`
  `(hDes : IsDesarguesian X) {P₁ P₂ P₃ : Set (X × X)}`
  `(hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂) (hP₃ : IsLinePerspectivity P₃)`
  `(h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)`
  `(h14 : Prod.fst '' P₁ ≠ Prod.snd '' P₃) :`
  `∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧`
  `Prod.fst '' R = Prod.fst '' P₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧`
  `Prod.snd '' R' = Prod.snd '' P₃ ∧`
  `relComp P₃ (relComp P₂ P₁) = relComp R' R` (Lem 23.4.6)
* `theorem hessenberg_lineProjectivity (hPS : IsProjectiveSpace X) (hDes : IsDesarguesian X)`
  `{P : Set (X × X)} (hP : IsLineProjectivity P) :`
  `(∃ P₁ P₂ P₃ : Set (X × X),`
  `  IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧ IsLinePerspectivity P₃ ∧`
  `  Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧`
  `  Prod.snd '' P₂ = Prod.fst '' P₃ ∧ Prod.snd '' P₃ = Prod.snd '' P ∧`
  `  P = relComp P₃ (relComp P₂ P₁)) ∧`
  `(Prod.fst '' P ≠ Prod.snd '' P →`
  `  ∃ P₁ P₂ : Set (X × X),`
  `    IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧`
  `    Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧`
  `    Prod.snd '' P₂ = Prod.snd '' P ∧ P = relComp P₂ P₁)` (Thm 23.4.7, Hessenberg)

---
### §23.5 Line Projectivities in Pappian Projective Spaces (`CentralProjections/Pappian.lean`)

* `theorem isLinePerspectivity_iff_fixes_inter_of_isPappian (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {P : Set (X × X)} (hP : IsLineProjectivity P) :`
  `IsLinePerspectivity P ↔`
  `(Prod.fst '' P ∩ Prod.snd '' P).Nonempty ∧`
  `∀ x ∈ Prod.fst '' P ∩ Prod.snd '' P, (x, x) ∈ P` (Thm 23.5.1, Pappus)
* `theorem exists_comp_two_linePerspectivity_of_isPappian (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {P : Set (X × X)} (hP : IsLineProjectivity P)`
  `(hne : Prod.fst '' P ≠ Prod.snd '' P) :`
  `∃ P₁ P₂ : Set (X × X), IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧`
  `Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧`
  `Prod.snd '' P₂ = Prod.snd '' P ∧ P = relComp P₂ P₁` (Cor 23.5.2, Pappus)
* `theorem eq_idRel_iff_three_le_mk_fix_of_isPappian (hPS : IsProjectiveSpace X)`
  `(hPap : IsPappian X) {P : Set (X × X)} (hP : IsLineProjectivity P) :`
  `P = idRel (Prod.fst '' P) ↔ (3 : Cardinal.{u}) ≤ #{x : X | (x, x) ∈ P}` (Cor 23.5.3)
* `theorem isPappian_iff_existsUnique_lineProjectivity_collinearTriple`
  `(hPS : IsProjectiveSpace X) :`
  `IsPappian X ↔`
  `∀ {x₁ x₂ x₃ z₁ z₂ z₃ : X},`
  `  IsCollinearTriple x₁ x₂ x₃ → IsCollinearTriple z₁ z₂ z₃ →`
  `  ∃! P : Set (X × X), IsLineProjectivity P ∧`
  `    (x₁, z₁) ∈ P ∧ (x₂, z₂) ∈ P ∧ (x₃, z₃) ∈ P` (Thm 23.5.4)
-/
