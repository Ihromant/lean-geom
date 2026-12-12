import LeanGeom.Liner.Spread.ParaPlayfair
import LeanGeom.Liner.Spread.BolyaiLines
import LeanGeom.Liner.Spread.BiBolyai
import LeanGeom.Liner.Spread.Spreading
import LeanGeom.Liner.Spread.Completion
import LeanGeom.Liner.Spread.CompletelyRegular

/-!
# Spread Completions of Liners (Chapter 7, §7.1–§7.7)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/Spread/`.

## API Index

All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted.

---
### §7.1 Para-Playfair Liners (`Spread/ParaPlayfair.lean`)

* `IsParaPlayfair (X : Type u) [Liner X] : Prop` (Def 7.1.1)
  `∀ P L L' : Set X, IsPlane P → IsLine L → IsLine L' → L ⊆ P → L' ⊆ P → Disjoint L L' →`
  `  ∀ x ∈ P \ L, ∃! Λ : Set X, Λ ∈ parallelLines P L x`
* `isParaPlayfair_of_isPlayfair (hPlay : IsPlayfair X) : IsParaPlayfair X` (Prop 7.1.2 (1))
* `isProclus_of_isParaPlayfair (hPP : IsParaPlayfair X) : IsProclus X` (Prop 7.1.2 (2))
* `LinerEquiv.isParaPlayfair_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsParaPlayfair X ↔ IsParaPlayfair Y`
* `exists_parallel_line_of_disjoint_coplanar_not_mem (hWM : IsWeaklyModular X)`
  `{L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : Disjoint L L')`
  `(hcop : rank (L ∪ L') ≤ 3) {x : X} (hx : x ∉ flatHull (L ∪ L')) :`
  `∃ Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ IsParallel Λ L` (Claim 7.1.4)
* `isParaPlayfair_of_isProaffine_of_isRegular_of_rank_ne_three (hPA : IsProaffine X)`
  `(hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3) : IsParaPlayfair X` (Thm 7.1.3)

---
### §7.2 Bolyai Lines in Liners (`Spread/BolyaiLines.lean`)

* `IsBolyaiLine (L : Set X) : Prop` (Def 7.2.1)
  `IsLine L ∧ ∀ x : X, x ∉ L → ∃ Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ flatHull (insert x L) \ L`
* `isBolyaiLine_iff_planes {L : Set X} (hL : IsLine L) :` (Ex 7.2.2)
  `IsBolyaiLine L ↔ ∀ P : Set X, IsPlane P → L ⊆ P → ∀ x ∈ P \ L,`
  `  ∃ Λ : Set X, IsLine Λ ∧ x ∈ Λ ∧ Λ ⊆ P ∧ Λ ∩ L = ∅`
* `isBolyai_iff_forall_isBolyaiLine : IsBolyai X ↔ ∀ L : Set X, IsLine L → IsBolyaiLine L`
* `playfair_bolyai_tfae : List.TFAE [...]` (Prop 7.2.3)
  1. `IsPlayfair X`
  2. `IsProclus X ∧ IsBolyai X`
  3. `IsProclus X ∧ ∀ L : Set X, IsLine L → IsBolyaiLine L`
* `exists_disjoint_coplanar_of_isBolyaiLine (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{L : Set X} (hB : IsBolyaiLine L) : ∃ Λ : Set X, IsLine Λ ∧ L ∩ Λ = ∅ ∧ Coplanar L Λ`
* `isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular (hPP : IsParaPlayfair X)`
  `(hReg : IsRegular X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{L : Set X} (hL : IsLine L) :` (Prop 7.2.4)
  `IsBolyaiLine L ↔ ∃ Λ : Set X, IsLine Λ ∧ L ∩ Λ = ∅ ∧ Coplanar L Λ`
* `isBolyaiLine_iff_exists_disjoint_coplanar_of_isLong_four (h4 : IsLong X 4)`
  `(hPP : IsParaPlayfair X) (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))`
  `{L : Set X} (hL : IsLine L) :` (Prop 7.2.5, 4-long version)
  `IsBolyaiLine L ↔ ∃ L' : Set X, IsLine L' ∧ L ∩ L' = ∅ ∧ Coplanar L L'`

---
### §7.3 Bi-Bolyai Liners (`Spread/BiBolyai.lean`)

* `IsBiBolyai (X : Type u) [Liner X] : Prop` (Def 7.3.1)
  `∀ L Λ : Set X, Concurrent L Λ → IsBolyaiLine L → IsBolyaiLine Λ →`
  `  ∀ M : Set X, IsLine M → M ⊆ flatHull (L ∪ Λ) → IsBolyaiLine M`
* `isBiBolyai_of_isBolyai (hB : IsBolyai X) : IsBiBolyai X`
* `isBiBolyai_of_isPlayfair (hPlay : IsPlayfair X) : IsBiBolyai X`
* `isRegular_of_isLong_four_isParaPlayfair_isBiBolyai (h4 : IsLong X 4)`
  `(hPP : IsParaPlayfair X) (hBB : IsBiBolyai X) : IsRegular X` (Thm 7.3.2)

---
### §7.4 Spreading Lines in Liners (`Spread/Spreading.lean`)

* `IsSpread (𝒮 : Set (Set X)) : Prop` (Def 7.4.1 (1))
  `(∀ L ∈ 𝒮, IsLine L) ∧ ∀ x : X, ∃! L : Set X, L ∈ 𝒮 ∧ x ∈ L`
* `parallelClass (L : Set X) : Set (Set X)` (Def 7.4.1 (2))
  `{Λ : Set X | IsLine Λ ∧ IsParallel Λ L}`
* `IsSpreadingLine (L : Set X) : Prop` (Def 7.4.1 (3))
  `IsLine L ∧ IsSpread (parallelClass L) ∧ ∀ Λ ∈ parallelClass L, parallelClass L = parallelClass Λ`
* `mem_parallelClass_self {L : Set X} (hL : IsLine L) : L ∈ parallelClass L`
* `isSpread_iff_sUnion_eq_univ_and_pairwiseDisjoint {𝒮 : Set (Set X)} (h𝒮 : ∀ L ∈ 𝒮, IsLine L) :`
  `IsSpread 𝒮 ↔ ⋃₀ 𝒮 = Set.univ ∧ 𝒮.PairwiseDisjoint id` (Ex 7.4.2)
* `spreadingLine_tfae (hPA : IsProaffine X) (hReg : IsRegular X) {L : Set X} (hL : IsLine L) :`
  `List.TFAE [...]` (Thm 7.4.3)
  1. `IsSpreadingLine L`
  2. `IsBolyaiLine L`
  3. `⋃₀ parallelClass L = Set.univ`
* `isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine :` (Thm 7.4.4)
  `(IsRegular X ∧ IsPlayfair X) ↔ IsKRanked X 3 ∧ ∀ L : Set X, IsLine L → IsSpreadingLine L`
* `parallelClass_eq_or_disjoint {A B : Set X} (hA : IsSpreadingLine A) (hB : IsSpreadingLine B) :`
  `parallelClass A = parallelClass B ∨ Disjoint (parallelClass A) (parallelClass B)` (Rem 7.4.5)
* `three_le_mk_of_not_mem_parallelClass (h3rk : IsKRanked X 3) {L Λ : Set X}`
  `(hL : IsSpreadingLine L) (hΛ : IsLine Λ) (hnot : Λ ∉ parallelClass L) :`
  `(3 : Cardinal.{u}) ≤ #Λ` (Prop 7.4.6)

---
### §7.5 The Spread Completion of a Liner (`Spread/Completion.lean`)

* `Boundary (X : Type u) [Liner X] : Type u`
  `{d : Set (Set X) // ∃ L : Set X, IsSpreadingLine L ∧ d = parallelClass L}`
* `abbrev SpreadCompletion (X : Type u) [Liner X] : Type u := X ⊕ Boundary X` (Def 7.5.2)
* `Boundary.isSpread (d : Boundary X) : IsSpread d.1`
* `Boundary.parallelClass_eq (d : Boundary X) {L : Set X} (hL : L ∈ d.1) : parallelClass L = d.1`
* `Boundary.isSpreadingLine_of_mem (d : Boundary X) {L : Set X} (hL : L ∈ d.1) : IsSpreadingLine L`
* `Boundary.eq_of_mem_mem {d₁ d₂ : Boundary X} {L : Set X} (h₁ : L ∈ d₁.1) (h₂ : L ∈ d₂.1) :`
  `d₁ = d₂`
* `Boundary.existsUnique_line (d : Boundary X) (x : X) : ∃! L : Set X, L ∈ d.1 ∧ x ∈ L`
* `Boundary.nonempty_carrier (d : Boundary X) : Nonempty X`
* `Boundary.ofSpreading {L : Set X} (hL : IsSpreadingLine L) : Boundary X`
* `Boundary.mem_ofSpreading {L : Set X} (hL : IsSpreadingLine L) : L ∈ (Boundary.ofSpreading hL).1`
* `spreadL : SpreadCompletion X → SpreadCompletion X → SpreadCompletion X → Prop`
* `@[instance_reducible] def spreadCompletionLiner (h3rk : IsKRanked X 3) :`
  `Liner (SpreadCompletion X)` (Lem 7.5.1, Def 7.5.2)
* `spreadCompletion_line_of_isSpreadingLine (h3rk : IsKRanked X 3) {L : Set X}`
  `(hL : IsSpreadingLine L) :` (Lem 7.5.3 (1))
  `letI := spreadCompletionLiner h3rk;`
  `IsLine (insert (Sum.inr (Boundary.ofSpreading hL) : SpreadCompletion X) (Sum.inl '' L))`
* `spreadCompletion_line_inter_carrier (h3rk : IsKRanked X 3) {Λ : Set (SpreadCompletion X)}`
  `(hΛ : @IsLine (SpreadCompletion X) (spreadCompletionLiner h3rk) Λ)`
  `(hne : (Sum.inl ⁻¹' Λ).Nonempty) :` (Lem 7.5.3 (2))
  `IsLine (Sum.inl ⁻¹' Λ) ∧ (∀ d : Boundary X, Sum.inr d ∈ Λ →`
  `  IsSpreadingLine (Sum.inl ⁻¹' Λ) ∧ Λ = insert (Sum.inr d) (Sum.inl '' (Sum.inl ⁻¹' Λ)))`
* `spreadCompletion_line_boundary (hPA : IsProaffine X) (hReg : IsRegular X)`
  `{Λ : Set (SpreadCompletion X)} (hΛ : @IsLine _ (spreadCompletionLiner _) Λ)`
  `{a b : Boundary X} (hab : a ≠ b) (haΛ : Sum.inr a ∈ Λ) (hbΛ : Sum.inr b ∈ Λ)`
  `{A B : Set X} (hAa : A ∈ a.1) (hBb : B ∈ b.1) (hAB : (A ∩ B).Nonempty) :` (Lem 7.5.3 (3))
  `Λ = Sum.inr '' {c : Boundary X | ∃ L ∈ c.1, L ⊆ flatHull (A ∪ B)}`
* `existsUnique_spreadCompletion_equiv {Y : Type u} [Liner Y] (hX : IsKRanked X 3)`
  `(hY : IsKRanked Y 3) (e : LinerEquiv X Y) :` (Prop 7.5.4, Def 7.5.5)
  `letI := spreadCompletionLiner hX; letI := spreadCompletionLiner hY;`
  `∃! E : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y), ∀ x : X,`
  `E (Sum.inl x) = Sum.inl (e x)`

---
### §7.6–§7.7 Completely Regular Liners & Complete Properties (`Spread/CompletelyRegular.lean`)

* `IsCompletelyRegular (X : Type u) [Liner X] : Prop` (Def 7.6.1)
  `∃ h3rk : IsKRanked X 3, @IsStronglyRegular (SpreadCompletion X) (spreadCompletionLiner h3rk)`
* `spreadBar (A : Set X) : Set (SpreadCompletion X)`
  `(Sum.inl '' A) ∪ (Sum.inr '' {d : Boundary X | ∃ L ∈ d.1, L ⊆ A})`
* `isFlat_boundary (h3rk : IsKRanked X 3) :`
  `letI := spreadCompletionLiner h3rk;`
  `IsFlat (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X))`
* `isFlat_spreadBar (h3rk : IsKRanked X 3) {A : Set X} (hA : IsFlat A) :`
  `letI := spreadCompletionLiner h3rk; IsFlat (spreadBar A)`
* `spreadCompletion_flatHull_inl_image (h3rk : IsKRanked X 3) {A : Set X} (hA : IsFlat A) :`
  `letI := spreadCompletionLiner h3rk; flatHull (Sum.inl '' A : Set (SpreadCompletion X)) =`
  `spreadBar A`
* `isRegular_of_isCompletelyRegular (hCR : IsCompletelyRegular X) : IsRegular X` (Claim 7.6.3)
* `isParaPlayfair_of_isCompletelyRegular (hCR : IsCompletelyRegular X) : IsParaPlayfair X`
  (Claim 7.6.4)
* `isBiBolyai_of_isCompletelyRegular (hCR : IsCompletelyRegular X) : IsBiBolyai X` (Claim 7.6.5)
* `isCompletelyRegular_iff :` (Thm 7.6.2)
  `IsCompletelyRegular X ↔ IsRegular X ∧ IsParaPlayfair X ∧ IsBiBolyai X`
* `isCompletelyRegular_iff_of_four_long (h4 : IsLong X 4) :` (Cor 7.6.8)
  `IsCompletelyRegular X ↔ IsParaPlayfair X ∧ IsBiBolyai X`
* `isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three (hPA : IsProaffine X)`
  `(hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3) : IsCompletelyRegular X` (Thm 7.6.9)
* `isCompletelyRegular_of_isAffine_of_isRegular (hAff : IsAffine X) (hReg : IsRegular X) :`
  `IsCompletelyRegular X` (Cor 7.6.10)
* `spreadCompletion_isProjective_and_three_long_of_not_isProjective (hCR : IsCompletelyRegular X)`
  `(hnotP : ¬ IsProjective X) :` (Prop 7.6.11)
  `∃ h3rk : IsKRanked X 3, letI := spreadCompletionLiner h3rk;`
  `  IsProjective (SpreadCompletion X) ∧ IsLong (SpreadCompletion X) 3`
* `spreadCompletion_isProjective_and_three_long_of_three_long (hCR : IsCompletelyRegular X)`
  `(h3 : IsLong X 3) :` (Cor 7.6.12)
  `∃ h3rk : IsKRanked X 3, letI := spreadCompletionLiner h3rk;`
  `  IsProjective (SpreadCompletion X) ∧ IsLong (SpreadCompletion X) 3`
* `IsLinerProperty (P : ∀ (X : Type u) [Liner X], Prop) : Prop` (Def 7.7.9)
  `∀ {X Y : Type u} [Liner X] [Liner Y], LinerEquiv X Y → (P X ↔ P Y)`
* `IsCompleteProperty (P : ∀ (X : Type u) [Liner X], Prop) : Prop` (Def 7.7.1)
  `∀ (X : Type u) [Liner X] (hCR : IsCompletelyRegular X),`
  `  letI : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1;`
  `  P X ↔ P (SpreadCompletion X)`
* `IsCompletely (P : ∀ (X : Type u) [Liner X], Prop) (X : Type u) [Liner X] : Prop` (Def 7.7.4)
  `∃ hCR : IsCompletelyRegular X,`
  `  letI : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1; P (SpreadCompletion X)`
* `IsEverywhere (P : ∀ (X : Type u) [Liner X], Prop) (X : Type u) [Liner X] : Prop` (Def 7.7.8 (1))
  `IsProjective X ∧ ∀ H : Set X, IsHyperplane H (Set.univ : Set X) → P ((Set.univ \ H : Set X))`
* `IsSomewhere (P : ∀ (X : Type u) [Liner X], Prop) (X : Type u) [Liner X] : Prop` (Def 7.7.8 (2))
  `IsProjective X ∧ ∃ H : Set X, IsHyperplane H (Set.univ : Set X) ∧ P ((Set.univ \ H : Set X))`
* `isEmpty_boundary_of_isProjective_of_rank_ne_two (hProj : IsProjective X)`
  `(hne2 : rank (Set.univ : Set X) ≠ 2) : IsEmpty (Boundary X)`
* `spreadCompletionEquivSelfOfIsEmpty [IsEmpty (Boundary X)] (h3rk : IsKRanked X 3) :`
  `letI : Liner (SpreadCompletion X) := spreadCompletionLiner h3rk;`
  `LinerEquiv X (SpreadCompletion X)`
* `isCompletely_iff_spreadCompletion {P : ∀ (X : Type u) [Liner X], Prop} (hP : IsLinerProperty P)`
  `(hCR : IsCompletelyRegular X) (hne2 : rank (Set.univ : Set X) ≠ 2) :` (Prop 7.7.5)
  `letI : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1;`
  `IsCompletely P X ↔ IsCompletely P (SpreadCompletion X)`
-/
