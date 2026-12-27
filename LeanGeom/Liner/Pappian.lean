import LeanGeom.Liner.Pappian.Basic
import LeanGeom.Liner.Pappian.Hessenberg
import LeanGeom.Liner.Pappian.Affine
import LeanGeom.Liner.Pappian.ParaPlayfair
import LeanGeom.Liner.Pappian.CompletelyRegular
import LeanGeom.Liner.Pappian.Completion
import LeanGeom.Liner.Pappian.Dual
import LeanGeom.Liner.Pappian.FourPappian

/-!
# Pappian Liners (Chapter 21, §21.1–21.9)

Barrel module re-exporting `LeanGeom.Liner.Pappian.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]` unless noted otherwise.

## `Basic` (§21.1)
- `IsPappian (X : Type u) [Liner X] : Prop :=`
  `∀ (L L' : Set X), Concurrent L L' → ∀ (a b c a' b' c' : X),`
  `a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' → a ≠ b → a ≠ c → b ≠ c →`
  `a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L → a' ≠ b' → a' ≠ c' → b' ≠ c' →`
  `let T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)`
  `rank T = 0 ∨ rank T = 2` (Def 21.1.1)
- `HasAffinePappus (X : Type u) [Liner X] : Prop :=`
  `∀ (L L' : Set X), Concurrent L L' → ∀ (a b c a' b' c' : X),`
  `a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' → a ≠ b → a ≠ c → b ≠ c →`
  `a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L → a' ≠ b' → a' ≠ c' → b' ≠ c' →`
  `line a b' ∩ line a' b = ∅ → line b c' ∩ line b' c = ∅ → line a c' ∩ line a' c = ∅` (§21.1)
- `IsPappian.subliner_of_isFlat (hPap : IsPappian X) {F : Set X} (hF : IsFlat F) : IsPappian F`
- `isPappian_iff_forall_fourLong_plane_of_isProjective (hProj : IsProjective X) :`
  `IsPappian X ↔ ∀ P : Set X, IsPlane P → IsLong P 4 → IsPappian P` (Prop 21.1.2)
- `isPappian_sdiff_of_isProjective {Y : Type u} [Liner Y] (hProj : IsProjective Y)`
  `(hPap : IsPappian Y) {H : Set Y} (hH : IsFlat H) :`
  `IsPappian ((Set.univ \ H : Set Y))` (Prop 21.1.3)
- `hasAffinePappus_of_isPappian (hPap : IsPappian X) : HasAffinePappus X` (Prop 21.1.4)
- `hasAffinePappus_iff_parallel_of_isAffine (hAff : IsAffine X) :`
  `HasAffinePappus X ↔ ∀ (L L' : Set X), Concurrent L L' → ∀ (a b c a' b' c' : X),`
  `a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' → a ≠ b → a ≠ c → b ≠ c →`
  `a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L → a' ≠ b' → a' ≠ c' → b' ≠ c' →`
  `IsParallel (line a b') (line a' b) → IsParallel (line b c') (line b' c) →`
  `IsParallel (line a c') (line a' c)` (Prop 21.1.5)
- `disjoint_of_hasAffinePappus_of_disjoint_lines (hPlay : IsPlayfair X) (hAP : HasAffinePappus X)`
  `{L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hdisj : L ∩ L' = ∅)`
  `{a b c a' b' c' : X} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)`
  `(hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)`
  `(ha' : a' ∈ L') (hb' : b' ∈ L') (hc' : c' ∈ L')`
  `(ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')`
  `(hab_disj : line a b' ∩ line a' b = ∅) (hbc_disj : line b c' ∩ line b' c = ∅) :`
  `line a c' ∩ line a' c = ∅` (Thm 21.1.6)
- `hasAffinePappus_iff_parallel_of_isPlayfair (hPlay : IsPlayfair X) :`
  `HasAffinePappus X ↔ ∀ (L L' : Set X), IsLine L → IsLine L' → ∀ (a b c a' b' c' : X),`
  `a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' → a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →`
  `IsParallel (line a b') (line a' b) → IsParallel (line b c') (line b' c) →`
  `IsParallel (line a c') (line a' c)` (Cor 21.1.9)

## `Hessenberg` (§21.2)
- `isDesarguesian_of_isAffine_hasAffinePappus (hAff : IsAffine X) (hAP : HasAffinePappus X) :`
  `IsDesarguesian X` (Thm 21.2.1)

## `Affine` (§21.3)
- `isPappian_iff_hasAffinePappus_of_isAffine (hAff : IsAffine X) :`
  `IsPappian X ↔ HasAffinePappus X` (Thm 21.3.1)
- `isPappian_iff_isDesarguesian_and_scalar_comm (hAffSp : IsAffineSpace X) :`
  `IsPappian X ↔ IsDesarguesian X ∧`
  `∀ α β : Set (X × X × X), IsScalar α → IsScalar β → portionMul α β = portionMul β α` (Thm 21.3.2)
- `isPappian_iff_isDesarguesian_of_lineFinite_isAffine (hAff : IsAffine X) (hLF : LineFinite X) :`
  `IsPappian X ↔ IsDesarguesian X` (Thm 21.3.3)
- `pappian_playfair_parallel_axis (hPlay : IsPlayfair X) (hPap : IsPappian X)`
  `{L L' : Set X} (hcop : Coplanar L L') {a b c a' b' c' x : X}`
  `(ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')`
  `(hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)`
  `(ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)`
  `(ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')`
  `(hac_disj : line a c' ∩ line a' c = ∅) (hab_inter : line a b' ∩ line a' b = {x}) :`
  `∃! y : X, line b c' ∩ line b' c = {y} ∧`
  `line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅` (Prop 21.3.4)
- `pappian_affine_parallel_axis (hAff : IsAffine X) (hPap : IsPappian X)`
  `{L L' : Set X} (hconc : Concurrent L L') {a b c a' b' c' x : X}`
  `(ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')`
  `(hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)`
  `(ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)`
  `(ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')`
  `(hac_disj : line a c' ∩ line a' c = ∅) (hab_inter : line a b' ∩ line a' b = {x}) :`
  `∃! y : X, line b c' ∩ line b' c = {y} ∧`
  `line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅` (Cor 21.3.5)

## `ParaPlayfair` (§21.4, Lemmas 21.4.1–21.4.5)
- `missingParallels (b b' : X) : Set (Set X) :=`
  `{L : Set X | IsLine L ∧ b ∈ L ∧ ∀ Λ : Set X, IsLine Λ → b' ∈ Λ → ¬ IsParallel Λ L}`
- `infinite_parallelClass_of_finite_missingParallels (hInf : IsLong X ℵ₀) (hPap : IsPappian X)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) {b b' : X} (hbb' : b ≠ b')`
  `(hfin : (missingParallels b b').Finite) {Λ : Set X} (hΛ : IsLine Λ)`
  `(hbΛ : b ∉ Λ) (hb'Λ : b' ∉ Λ) : (parallelClass Λ).Infinite` (Lem 21.4.1)
- `exists_parallel_through_of_finite_missingParallels (hInf : IsLong X ℵ₀) (hPap : IsPappian X)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) {b b' : X} (hbb' : b ≠ b')`
  `(hfin : (missingParallels b b').Finite) {Λ : Set X} (hΛ : IsLine Λ)`
  `(hbΛ : b ∉ Λ) (hb'Λ : b' ∉ Λ) {c' : X}`
  `(hc'_bb' : c' ∉ line b b') (hc'_F : c' ∉ ⋃₀ missingParallels b b') :`
  `∃ M ∈ parallelClass Λ, c' ∈ M` (Lem 21.4.2)
- `exists_parallel_through_of_finite_missingParallels' (hInf : IsLong X ℵ₀) (hPap : IsPappian X)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) {p p' : X} (hpp' : p ≠ p')`
  `(hfin : (missingParallels p p').Finite) {Λ : Set X} (hΛ : IsLine Λ)`
  `(hpΛ : p ∉ Λ) (hp'Λ : p' ∉ Λ) {c : X} (hcp : c ≠ p) (hcp' : c ≠ p') :`
  `∃ M ∈ parallelClass Λ, c ∈ M` (Lem 21.4.3)
- `isPlayfair_of_finite_missingParallels (hInf : IsLong X ℵ₀) (hPap : IsPappian X)`
  `(hProcl : IsProclus X) (hPlane : IsPlaneLiner X) {b b' : X} (hbb' : b ≠ b')`
  `(hfin : (missingParallels b b').Finite) : IsPlayfair X` (Lem 21.4.4)
- `isParaPlayfair_of_isLong_aleph0_isPappian_isProclus_plane (hInf : IsLong X ℵ₀)`
  `(hPap : IsPappian X) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) :`
  `IsParaPlayfair X` (Lem 21.4.5)

## `CompletelyRegular` (§21.4, Lemmas/Theorems 21.4.6–21.4.9)
- `LinerEquiv.isPappian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsPappian X ↔ IsPappian Y`
- `isFlat_horizon_of_isLong_five_isProjectiveCompletion_isPappian {Y : Type u} [Liner Y]`
  `{S : Set Y} (hPC : IsProjectiveCompletion S) (h5 : IsLong Y 5) (hPap : IsPappian S) :`
  `IsFlat (Set.univ \ S : Set Y)` (Lem 21.4.6, corrected to 5-long)
- `isCompletelyRegular_of_isPappian_isProaffine_isRegular (hPap : IsPappian X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X) (hnot10 : #X ≠ 10) :`
  `IsCompletelyRegular X` (Thm 21.4.7, excluding `#X = 10`)
- `pappian_proclus_parallel_axis_of_isCompletelyRegular (hProcl : IsProclus X)`
  `(hPap : IsPappian X) {L L' : Set X} (hcop : Coplanar L L')`
  `(hCR : IsCompletelyRegular (flatHull (L ∪ L'))) {a b c a' b' c' x : X}`
  `(ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')`
  `(hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)`
  `(ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)`
  `(ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')`
  `(hac_disj : line a c' ∩ line a' c = ∅) (hab_inter : line a b' ∩ line a' b = {x}) :`
  `∃! y : X, line b c' ∩ line b' c = {y} ∧`
  `line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅` (Thm 21.4.8, completely regular plane)
- `pappian_proclus_parallel_axis (hProcl : IsProclus X) (hPap : IsPappian X)`
  `{L L' : Set X} (hcop : Coplanar L L') (hnot10 : #(flatHull (L ∪ L')) ≠ 10)`
  `{a b c a' b' c' x : X} (ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')`
  `(hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)`
  `(ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)`
  `(ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')`
  `(hac_disj : line a c' ∩ line a' c = ∅) (hab_inter : line a b' ∩ line a' b = {x}) :`
  `∃! y : X, line b c' ∩ line b' c = {y} ∧`
  `line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅` (Thm 21.4.8, excluding 10-pt plane)
- `isPappian_sdiff_hyperplane_spreadCompletion (hPap : IsPappian X) (hCR : IsCompletelyRegular X)`
  `{H : Set (SpreadCompletion X)}`
  `(hH : @IsHyperplane (SpreadCompletion X) (spreadCompletionLiner hCR.1) H Set.univ)`
  `(hBsub : Set.range (Sum.inr : Boundary X → SpreadCompletion X) ⊆ H) :`
  `letI := spreadCompletionLiner hCR.1; IsPappian (Set.univ \ H : Set (SpreadCompletion X))`
  (Cor 21.4.9)

## `Completion` (§21.5–21.7)
- `isDesarguesian_of_isPappian_isCompletelyRegular (hPap : IsPappian X)`
  `(hCR : IsCompletelyRegular X) : IsDesarguesian X` (Thm 21.5.1, completely regular)
- `isDesarguesian_of_isPappian_isProaffine_isRegular (hPap : IsPappian X)`
  `(hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hnot10 : ∀ P : Set X, IsPlane P → #P ≠ 10) : IsDesarguesian X`
  (Thm 21.5.1, excluding 10-point planes)
- `isPappian_iff_spreadCompletion_of_isCompletelyRegular (hCR : IsCompletelyRegular X) :`
  `letI := spreadCompletionLiner hCR.1; IsPappian X ↔ IsPappian (SpreadCompletion X)` (Thm 21.7.1)
- `isPappian_of_finite_isDesarguesian_isProaffine_isRegular [Finite X]`
  `(hDes : IsDesarguesian X) (hPA : IsProaffine X) (hReg : IsRegular X) : IsPappian X`
  (Thm 21.6.1, `←`)
- `isPappian_iff_isDesarguesian_of_finite_isProaffine_isRegular [Finite X]`
  `(hPA : IsProaffine X) (hReg : IsRegular X)`
  `(hnot10 : ∀ P : Set X, IsPlane P → #P ≠ 10) : IsPappian X ↔ IsDesarguesian X` (Thm 21.6.1)
- `isPappian_of_isProjectiveCompletion {Y : Type u} [Liner Y] {S : Set Y}`
  `(hPC : IsProjectiveCompletion S) (hPap : IsPappian S) : IsPappian Y` (Cor 21.7.3)
- `isCompletely_isPappian_iff (hnot10 : #X ≠ 10) :`
  `IsCompletely IsPappian X ↔ IsPappian X ∧ IsProaffine X ∧ IsRegular X` (Cor 21.7.4)
- `isCompleteProperty_isPappian : IsCompleteProperty IsPappian` (Cor 21.7.5)
- `isPappian_projective_tfae (hProj : IsProjective X) : List.TFAE` (Thm 21.7.6, Part 1):
  1. `IsPappian X`
  2. `∀ H : Set X, IsFlat H → IsPappian ((Set.univ \ H : Set X))`
  3. `∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsPappian ((Set.univ \ H : Set X))`
- `isPappian_projective_threeLong_tfae (hProj : IsProjective X) (h3 : IsLong X 3) [Nonempty X] :`
  `List.TFAE` (Thm 21.7.6, Part 2):
  1. `IsPappian X`
  2. `∀ H : Set X, IsFlat H → IsPappian ((Set.univ \ H : Set X))`
  3. `∀ H : Set X, IsHyperplane H (Set.univ : Set X) → IsPappian ((Set.univ \ H : Set X))`
  4. `∃ H : Set X, IsHyperplane H (Set.univ : Set X) ∧ IsPappian ((Set.univ \ H : Set X))`
  5. `∃ H : Set X, IsFlat H ∧ H ≠ Set.univ ∧ IsPappian ((Set.univ \ H : Set X))`
- `isPappian_iff_isEverywhere_of_isProjective (hProj : IsProjective X) :`
  `IsPappian X ↔ IsEverywhere IsPappian X` (Cor 21.7.7, Part 1)
- `isPappian_iff_isSomewhere_of_isProjective (hProj : IsProjective X) (h3 : IsLong X 3)`
  `[Nonempty X] : IsPappian X ↔ IsSomewhere IsPappian X` (Cor 21.7.7, Part 2)

## `Dual` (§21.8)
- `HasDualPappus (X : Type u) [Liner X] : Prop :=`
  `∀ (A B C A' B' C' : Set X),`
  `IsLine A → IsLine B → IsLine C → IsLine A' → IsLine B' → IsLine C' →`
  `A ≠ B → A ≠ C → A ≠ A' → A ≠ B' → A ≠ C' →`
  `B ≠ C → B ≠ A' → B ≠ B' → B ≠ C' →`
  `C ≠ A' → C ≠ B' → C ≠ C' → A' ≠ B' → A' ≠ C' → B' ≠ C' →`
  `rank (A ∪ B ∪ C ∪ A' ∪ B' ∪ C') ≤ 3 →`
  `((A ∩ B ∩ C) \ (A' ∪ B' ∪ C')).Nonempty →`
  `((A' ∩ B' ∩ C') \ (A ∪ B ∪ C)).Nonempty →`
  `(flatHull ((A ∩ B') ∪ (A' ∩ B)) ∩ flatHull ((A ∩ C') ∪ (A' ∩ C)) ∩`
  `flatHull ((B ∩ C') ∪ (B' ∩ C))).Nonempty` (Def 21.8.1)
- `isPappian_iff_hasDualPappus_of_isProjective (hProj : IsProjective X) :`
  `IsPappian X ↔ HasDualPappus X` (Thm 21.8.2)

## `FourPappian` (§21.9)
- `IsPappian.subliner_of_isClosed (hPap : IsPappian X) {C : Set X} (hC : IsClosed C) :`
  `IsPappian C`
- `isPappian_tfae_closure : List.TFAE` (Prop 21.9.1):
  1. `IsPappian X`
  2. `∀ A : Set X, IsPappian (closure A)`
  3. `∀ A : Set X, #A = 5 → IsPappian (closure A)`
- `IsFourPappian (X : Type u) [Liner X] : Prop :=`
  `∀ A : Set X, #A = 4 → IsPappian (closure A)` (Def 21.9.2)
-/
