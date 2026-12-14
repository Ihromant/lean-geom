import LeanGeom.Liner.Completion.Normal
import LeanGeom.Liner.Completion.Uniqueness
import LeanGeom.Liner.Completion.Horizon
import LeanGeom.Liner.Completion.HorizonRegular
import LeanGeom.Liner.Completion.Existence
import LeanGeom.Liner.Completion.KuiperDembowski
import LeanGeom.Liner.Completion.CompletelyRegular

/-!
# Projective Completions of Liners (Chapter 8, §8.1–§8.6)

Topic barrel re-exporting all submodules of `LeanGeom/Liner/Completion/`.

## API Index

All declarations live in `namespace Liner` with `{X Y Z : Type u} [Liner X] [Liner Y] [Liner Z]`
unless noted.

---
### §8.1 Projective and Normal Completions (`Completion/Normal.lean`)

* `IsCompletion (X : Set Y) : Prop` (Def 8.1.1 (1))
  `IsLong Y 3 ∧ flatHull (Set.univ \ X) ≠ Set.univ`
* `IsProjectiveCompletion (X : Set Y) : Prop` (Def 8.1.1 (2))
  `IsCompletion X ∧ IsProjective Y ∧ (rank (Set.univ : Set X) = 2 → (Set.univ \ X).Nonempty)`
* `HasProjectiveCompletion (X : Type u) [Liner X] : Prop`
  `∃ (Y : Type u) (_ : Liner Y) (S : Set Y), Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S`
* `IsNormalCompletion (X : Set Y) : Prop` (Def 8.1.7)
  `IsCompletion X ∧ ∀ P : Set Y, IsPlane P → ¬ P ⊆ flatHull (Set.univ \ X) →`
  `  IsPlane ((Subtype.val : X → Y) ⁻¹' P)`
* `line_subliner_eq_preimage {X : Set Y} (a b : X) :`
  `(line a b : Set X) = (Subtype.val : X → Y) ⁻¹' line a.1 b.1`
* `isFlat_preimage_of_isFlat {X : Set Y} {F : Set Y} (hF : IsFlat F) :`
  `IsFlat ((Subtype.val : X → Y) ⁻¹' F)`
* `image_flatHull_subset_flatHull_image {X : Set Y} (A : Set X) :`
  `Subtype.val '' flatHull A ⊆ flatHull (Subtype.val '' A)`
* `isLine_preimage_of_isCompletion {X : Set Y} (hC : IsCompletion X) {L : Set Y} (hL : IsLine L)`
  `(hLnot : ¬ L ⊆ flatHull (Set.univ \ X)) : IsLine ((Subtype.val : X → Y) ⁻¹' L)` (Prop 8.1.5)
* `flatHull_eq_univ_of_isCompletion {X : Set Y} (hC : IsCompletion X) : flatHull X = Set.univ`
* `rank_univ_le_rank_subliner_of_isCompletion {X : Set Y} (hC : IsCompletion X) :`
  `rank (Set.univ : Set Y) ≤ rank (Set.univ : Set X)`
* `eq_univ_of_isCompletion_of_rank_le_one {X : Set Y} (hC : IsCompletion X)`
  `(hrk : rank (Set.univ : Set X) ≤ 1) : X = Set.univ` (Ex 8.1.3)
* `eq_univ_of_isProjectiveCompletion_of_rank_le_one {X : Set Y} (hPC : IsProjectiveCompletion X)`
  `(hrk : rank (Set.univ : Set X) ≤ 1) : X = Set.univ` (Ex 8.1.3)
* `isNormalCompletion_of_rank_le_three {X : Set Y} (hPC : IsProjectiveCompletion X)`
  `(hrk : rank (Set.univ : Set X) ≤ 3) : IsNormalCompletion X` (Prop 8.1.8)
* `preimage_flatHull_eq_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X)`
  `(h3X : IsLong X 3) {A : Set X} (hA : IsFlat A)`
  `(hAnot : ¬ Subtype.val '' A ⊆ flatHull (Set.univ \ X)) :`
  `(Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A) = A` (Lem 8.1.9)
* `isNormalCompletion_of_isLong_three {X : Set Y} (hPC : IsProjectiveCompletion X)`
  `(h3X : IsLong X 3) : IsNormalCompletion X` (Thm 8.1.10)
* `isFlat_preimage_inl_of_isFlat (h3rk : IsKRanked X 3) {F : Set (SpreadCompletion X)}`
  `(hF : @IsFlat (SpreadCompletion X) (spreadCompletionLiner h3rk) F) :`
  `IsFlat ((Sum.inl : X → SpreadCompletion X) ⁻¹' F)`
* `subset_spreadBar_preimage_inl (h3rk : IsKRanked X 3) {F : Set (SpreadCompletion X)}`
  `(hF : @IsFlat (SpreadCompletion X) (spreadCompletionLiner h3rk) F)`
  `(hne : (Sum.inl ⁻¹' F).Nonempty) : F ⊆ spreadBar (Sum.inl ⁻¹' F)`
* `isPlane_preimage_inl_of_isPlane_spreadCompletion (h3rk : IsKRanked X 3)`
  `{P : Set (SpreadCompletion X)}`
  `(hP : @IsPlane (SpreadCompletion X) (spreadCompletionLiner h3rk) P)`
  `(hne : (Sum.inl ⁻¹' P).Nonempty) : IsPlane ((Sum.inl : X → SpreadCompletion X) ⁻¹' P)`
  (Prop 8.1.11)
* `abbrev FanoPt : Type u := ULift.{u} (Fin 7)`
* `def fanoThirdFin (i j : Fin 7) : Fin 7`
* `def fanoThird (a b : FanoPt.{u}) : FanoPt.{u} := ⟨fanoThirdFin a.down b.down⟩`
* `@[instance_reducible] def fanoLiner : Liner FanoPt.{u}`
* `fano_isSteiner : @IsSteiner FanoPt.{u} fanoLiner`
* `fano_isProjective : @IsProjective FanoPt.{u} fanoLiner`
* `fano_isPlaneLiner : @IsPlaneLiner FanoPt.{u} fanoLiner`
* `small_proclus_plane_structure (hProclus : IsProclus X) (hPlane : IsPlaneLiner X)`
  `(hNotProj : ¬ IsProjective X) (hNot3 : ¬ IsLong X 3) :` (Thm 8.1.12)
  `HasProjectiveCompletion X ∧ #X ≤ 6 ∧`
  `  (∃ H : Set FanoPt.{u}, (#H = 1 ∨ #H = 2) ∧`
  `    ((IsRegular X ∨ IsParaPlayfair X) → #H = 1 ∧ #X = 6) ∧`
  `    letI := fanoLiner.{u}; Nonempty (LinerEquiv X (Set.univ \ H : Set FanoPt.{u})))`
* `isNormalCompletion_of_isProclus_plane {X : Set Y} (hPC : IsProjectiveCompletion X)`
  `(hPlane : IsPlaneLiner X) : IsNormalCompletion X` (Cor 8.1.13)

---
### §8.2 Uniqueness of Projective Completions (`Completion/Uniqueness.lean`)

* `exists_not_mem_two_proper_flats (h3 : IsLong X 3) {F₁ F₂ : Set X} (hF₁ : IsFlat F₁)`
  `(hF₂ : IsFlat F₂) (h1 : F₁ ≠ Set.univ) (h2 : F₂ ≠ Set.univ) : ∃ x : X, x ∉ F₁ ∧ x ∉ F₂`
* `ambient_line_of_subliner_line {X_Z : Set Z} {A : Set X_Z} (hA : IsLine A) :`
  `IsLine (flatHull (Subtype.val '' A : Set Z)) ∧`
  `  (Subtype.val : X_Z → Z) ⁻¹' flatHull (Subtype.val '' A : Set Z) = A`
* `existsUnique_inj_linerHom_of_isNormalCompletion {X_Y : Set Y} {X_Z : Set Z}`
  `(hNorm : IsNormalCompletion X_Y) (hPC : IsProjectiveCompletion X_Z) (h3X : IsLong X_Y 3)`
  `(e : LinerEquiv X_Y X_Z) :` (Thm 8.2.1)
  `(∃! F : LinerHom Y Z, Function.Injective F.toFun ∧ ∀ x : X_Y, F.toFun x.1 = (e x).1) ∧`
  `  (IsKRanked Y 3 → ∀ F : LinerHom Y Z, Function.Injective F.toFun →`
  `    (∀ x : X_Y, F.toFun x.1 = (e x).1) →`
  `    ∀ a b c : Y, L (F.toFun a) (F.toFun b) (F.toFun c) ↔ L a b c)`
* `existsUnique_linerEquiv_of_isProjectiveCompletion {X_Y : Set Y} {X_Z : Set Z}`
  `(hPCY : IsProjectiveCompletion X_Y) (hPCZ : IsProjectiveCompletion X_Z) (h3X : IsLong X_Y 3)`
  `(e : LinerEquiv X_Y X_Z) : ∃! F : LinerEquiv Y Z, ∀ x : X_Y, F x.1 = (e x).1`
  (Thm 8.2.9, Thm 8.2.11)
* `existsUnique_linerEquiv_spreadCompletion {X : Type u} [Liner X]`
  `(hCR : IsCompletelyRegular X) (h3X : IsLong X 3) {S : Set Y} (hPC : IsProjectiveCompletion S)`
  `(e : LinerEquiv X S) :` (Cor 8.2.10)
  `letI := spreadCompletionLiner hCR.1;`
  `∃! F : LinerEquiv Y (SpreadCompletion X), ∀ x : X, F (e x).1 = Sum.inl x`

---
### §8.3 Interplay Between a Liner and Its Horizon (`Completion/Horizon.lean`, `HorizonRegular.lean`)

* `IsProflat (A : Set Y) : Prop` (Def 8.3.1)
  `∀ x ∈ A, ∀ y ∈ A, (line x y \ A).Subsingleton`
* `isProflat_of_isFlat {A : Set Y} (hA : IsFlat A) : IsProflat A`
* `isProflat_sdiff_of_isFlat {A B : Set Y} (hA : IsFlat A) (hB : IsFlat B) : IsProflat (B \ A)`
  (Ex 8.3.2)
* `inter_subsingleton_of_isProflat {H : Set Y} (hH : IsProflat H) {x y : Y}`
  `(hx : x ∉ H) (hy : y ∉ H) : (line x y ∩ H).Subsingleton` (Ex 8.3.4)
* `isProclus_sdiff_of_isProflat (hProj : IsProjective Y) {H : Set Y} (hH : IsProflat H) :`
  `IsProclus (Set.univ \ H : Set Y)` (Prop 8.3.5)
* `isProclus_tfae_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X) :`
  `List.TFAE [...]` (Thm 8.3.6)
  1. `IsProclus X`
  2. `IsProaffine X`
  3. `IsProflat (Set.univ \ X)`
* `isParaPlayfair_iff_isFlat_horizon {X : Set Y} (hPC : IsProjectiveCompletion X) :`
  `IsParaPlayfair X ↔ IsFlat (Set.univ \ X)` (Thm 8.3.7)
* `flat_horizon_props {X : Set Y} (hPC : IsProjectiveCompletion X) (h3X : IsLong X 3)`
  `(hHflat : IsFlat (Set.univ \ X)) :` (Prop 8.3.8)
  `(∀ A : Set X, flatHull A = (Subtype.val : X → Y) ⁻¹' flatHull (Subtype.val '' A)) ∧`
  `  IsRegular X ∧ rank (Set.univ : Set X) = rank (Set.univ : Set Y)`
* `rank_eq_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X)`
  `(h3X : IsLong X 3) : rank (Set.univ : Set X) = rank (Set.univ : Set Y)` (Cor 8.3.9)
* `isRegular_of_isProjectiveCompletion_of_rank_le_three {X : Set Y}`
  `(hPC : IsProjectiveCompletion X) (h3X : IsLong X 3)`
  `(hrk : rank (Set.univ : Set X) ≤ 3) : IsRegular X` (Prop 8.3.11)
* `isRegular_tfae_of_isProaffine_of_four_le_rank {X : Set Y}`
  `(hPC : IsProjectiveCompletion X) (h3X : IsLong X 3) (hPA : IsProaffine X)`
  `(hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : List.TFAE [...]` (Thm 8.3.12)
  1. `IsRegular X`
  2. `IsWeaklyRegular X`
  3. `IsFlat (Set.univ \ X)`
* `isAffine_and_isRegular_sdiff_of_isHyperplane (hProj : IsProjective Y) {H : Set Y}`
  `(hH : IsHyperplane H Set.univ) :`
  `IsAffine (Set.univ \ H : Set Y) ∧ IsRegular (Set.univ \ H : Set Y)` (Prop 8.3.13)
* `plane_sdiff_eq_lineUnion_of_isSteiner_subsingleton (hProj : IsProjective Y) (hS : IsSteiner Y)`
  `{H : Set Y} (hH : H.Subsingleton) {P : Set Y} (hP : IsPlane P) {o a b : Y}`
  `(hoP : o ∈ P) (haP : a ∈ P) (hbP : b ∈ P) (hoH : o ∉ H) (hbH : b ∉ H)`
  `(hoa : o ≠ a) (hboa : b ∉ line o a) :` (Claim 8.3.15)
  `∀ c ∈ P, c ∉ H → ∃ x ∈ line o a, x ∉ H ∧ ∃ y ∈ line o b, y ∉ H ∧ c ∈ line x y`
* `isRegular_sdiff_of_isSteiner_subsingleton (hProj : IsProjective Y) (hS : IsSteiner Y)`
  `{H : Set Y} (hH : H.Subsingleton) : IsRegular (Set.univ \ H : Set Y)` (Claim 8.3.16)
* `isRegular_iff_subsingleton_or_isHyperplane_of_isSteiner {X : Set Y}`
  `(hPC : IsProjectiveCompletion X) (hS : IsSteiner Y) :` (Thm 8.3.14)
  `IsRegular X ↔ (Set.univ \ X).Subsingleton ∨ IsHyperplane (Set.univ \ X) Set.univ`
* `isAffine_tfae_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X) :`
  `List.TFAE [...]` (Thm 8.3.19)
  1. `IsAffine X ∧ IsRegular X`
  2. `IsAffine X`
  3. `IsHyperplane (Set.univ \ X) Set.univ`

---
### §8.4 The (Non)Existence of Projective Completions (`Completion/Existence.lean`)

* `isProjective_of_rank_univ_le_two (hrk : rank (Set.univ : Set X) ≤ 2) : IsProjective X`
* `isProjectiveCompletion_range_inl_of_isCompletelyRegular (hCR : IsCompletelyRegular X)`
  `(hXne : Nonempty X) (hcond : IsLong X 3 ∨ ¬ IsProjective X) :`
  `letI := spreadCompletionLiner hCR.1;`
  `IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X))`
* `hasProjectiveCompletion_of_isCompletelyRegular (hCR : IsCompletelyRegular X)`
  `(hNotProj : ¬ IsProjective X) : HasProjectiveCompletion X`
* `hasProjectiveCompletion_iff_exists_normalCompletion_affine (hNotProj : ¬ IsProjective X)`
  `(h3X : IsLong X 3) (h3rk : IsKRanked X 3) :` (Thm 8.4.1)
  `HasProjectiveCompletion X ↔`
  `  ∃ A : Set X, IsLong A 3 ∧ IsAffine A ∧ IsRegular A ∧ IsNormalCompletion A`
* `hasProjectiveCompletion_of_finite_proaffine_regular [Finite X] (hNotProj : ¬ IsProjective X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) : HasProjectiveCompletion X` (Thm 8.4.6)

---
### §8.5 The Kuiper–Dembowski Classification (`Completion/KuiperDembowski.lean`)

* `kuiper_dembowski [Finite X] (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) :` (Thm 8.5.1)
  `∃ (P : Type u) (_ : Liner P) (H : Set P), IsProjective P ∧ IsPlaneLiner P ∧ IsProflat H ∧`
  `  rank H ≤ 2 ∧ Nonempty (LinerEquiv X (Set.univ \ H : Set P)) ∧`
  `  (H = ∅ ∨ (∃ p : P, H = {p}) ∨ IsLine H ∨ (∃ L : Set P, ∃ o ∈ L, IsLine L ∧ H = L \ {o}))`
* `mk_line_le_one_add_of_isProclus (h3 : IsLong X 3) (hProcl : IsProclus X)`
  `{L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) : #L ≤ 1 + #Λ` (Thm 8.5.2)

---
### §8.6 Characterizing Completely Regular Liners (`Completion/CompletelyRegular.lean`)

* `isCompletelyRegular_tfae (hNotProj : ¬ IsProjective X) : List.TFAE [...]` (Thm 8.6.1)
  1. `IsCompletelyRegular X`
  2. `IsRegular X ∧ IsParaPlayfair X ∧ HasProjectiveCompletion X`
  3. `IsRegular X ∧ ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),`
     `Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S ∧ IsFlat (Set.univ \ S)`
* `isCompletelyRegular_tfae_of_finite [Finite X] (hNotProj : ¬ IsProjective X) :`
  `List.TFAE [...]` (Thm 8.6.1, finite)
  1. `IsCompletelyRegular X`
  2. `IsRegular X ∧ IsParaPlayfair X ∧ HasProjectiveCompletion X`
  3. `IsRegular X ∧ ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),`
     `Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S ∧ IsFlat (Set.univ \ S)`
  4. `IsRegular X ∧ IsParaPlayfair X`
* `isCompletelyRegular_tfae_of_finite_four_long [Finite X] (hNotProj : ¬ IsProjective X)`
  `(h4 : IsLong X 4) : List.TFAE [...]` (Thm 8.6.1, finite 4-long)
  1. `IsCompletelyRegular X`
  2. `IsRegular X ∧ IsParaPlayfair X ∧ HasProjectiveCompletion X`
  3. `IsRegular X ∧ ∃ (Y : Type u) (_ : Liner Y) (S : Set Y),`
     `Nonempty (LinerEquiv X S) ∧ IsProjectiveCompletion S ∧ IsFlat (Set.univ \ S)`
  4. `IsRegular X ∧ IsParaPlayfair X`
  5. `IsParaPlayfair X`
-/
