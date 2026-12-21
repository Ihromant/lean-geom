import LeanGeom.Liner.Thales.Basic
import LeanGeom.Liner.Thales.Desargues
import LeanGeom.Liner.Thales.Moufang
import LeanGeom.Liner.Thales.Moulton

/-!
# Thalesian Liners (Chapter 11, §11.1–11.3)

Barrel module re-exporting `LeanGeom.Liner.Thales.*`.
All declarations live in `namespace Liner` with `{X : Type u} [Liner X]`
(or `{Y : Type u} [Liner Y]` in `Moufang`) unless noted otherwise.

## `Basic` (§11.1)
- `IsThalesian (X : Type u) [Liner X] : Prop :=`
  `∀ (P A B C : Set X), IsPlane P → IsLine A → IsLine B → IsLine C →`
  `A ⊆ P → B ⊆ P → C ⊆ P → A ∩ B = ∅ → A ∩ C = ∅ → B ∩ C = ∅ →`
  `∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ C, ∀ c' ∈ C,`
  `line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ → line a c ∩ line a' c' = ∅`
  (Def 11.1.1)
- `LinerEquiv.isThalesian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :`
  `IsThalesian X ↔ IsThalesian Y`
- `isThalesian_iff_parallel_of_isKRanked_three (h3rk : IsKRanked X 3) :`
  `IsThalesian X ↔ ∀ (P A B C : Set X), IsPlane P → IsLine A → IsLine B → IsLine C →`
  `A ⊆ P → B ⊆ P → C ⊆ P → A ≠ B → A ≠ C → B ≠ C →`
  `IsParallel A B → IsParallel A C → IsParallel B C →`
  `∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ C, ∀ c' ∈ C,`
  `IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →`
  `IsParallel (line a c) (line a' c')` (Prop 11.1.2)
- `isThalesian_iff_forall_threeLong_plane_of_isProclus (hProcl : IsProclus X) :`
  `IsThalesian X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsThalesian P` (Prop 11.1.3)
- `isThalesian_iff_parallel_of_isProaffine_isRegular (hPA : IsProaffine X) (hReg : IsRegular X) :`
  `IsThalesian X ↔ ∀ (A B C : Set X), IsLine A → IsLine B → IsLine C →`
  `A ≠ B → A ≠ C → B ≠ C → IsParallel A B → IsParallel A C → IsParallel B C →`
  `∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ C, ∀ c' ∈ C,`
  `line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ → line a c ∩ line a' c' = ∅`
  (Prop 11.1.4)

## `Desargues` (§11.1)
- `isThalesian_of_isDesarguesian_isProclus (hDes : IsDesarguesian X) (hProcl : IsProclus X) :`
  `IsThalesian X` (Thm 11.1.5)
- `inverse_thales (hTh : IsThalesian X) (hPP : IsParaPlayfair X)`
  `{a b c a' b' c' : X} (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')`
  `(hdisj : DisjointTriangles a b c a' b' c')`
  `(hab_par : IsParallel (line a b) (line a' b'))`
  `(hbc_par : IsParallel (line b c) (line b' c'))`
  `(hac_par : IsParallel (line a c) (line a' c'))`
  `(haabb : line a a' ∩ line b b' = ∅) :`
  `IsParallel (line a a') (line c c') ∧ IsParallel (line c c') (line b b')` (Thm 11.1.7)

## `Moufang` (§11.2, `{Y : Type u} [Liner Y]`)
- `isThalesian_sdiff_of_isMoufang_isProjective (hProj : IsProjective Y) (hM : IsMoufang Y)`
  `{H : Set Y} (hH : IsHyperplane H (Set.univ : Set Y)) :`
  `IsThalesian ((Set.univ \ H : Set Y))` (Thm 11.2.1, forward)
- `isMoufang_of_isProjective_forall_hyperplane_isThalesian (hProj : IsProjective Y)`
  `(hAll : ∀ H : Set Y, IsHyperplane H (Set.univ : Set Y) →`
  `IsThalesian ((Set.univ \ H : Set Y))) : IsMoufang Y` (Thm 11.2.1, backward)
- `isMoufang_iff_forall_hyperplane_isThalesian (hProj : IsProjective Y) :`
  `IsMoufang Y ↔ ∀ H : Set Y, IsHyperplane H (Set.univ : Set Y) →`
  `IsThalesian ((Set.univ \ H : Set Y))` (Thm 11.2.1)
- `isMoufang_iff_isEverywhere_isThalesian (hProj : IsProjective Y) :`
  `IsMoufang Y ↔ IsEverywhere IsThalesian Y` (Rem 11.2.2)

## `Moulton` (§11.3)
- `structure GenMoultonPt (_f _g : ℝ ≃o ℝ)` (`@[ext]`): `fst : ℝ`, `snd : ℝ`
- `noncomputable def moultonNonVertLine (f g : ℝ ≃o ℝ) (a b : ℝ) : Set (GenMoultonPt f g) :=`
  `if 0 ≤ a then {p | p.2 = a * p.1 + b} else {p | ∃ t : ℝ, p = ⟨f t, g (a * t + b)⟩}`
- `def moultonVertLine (f g : ℝ ≃o ℝ) (c : ℝ) : Set (GenMoultonPt f g) := {p | p.1 = c}`
- `def moultonLines (f g : ℝ ≃o ℝ) : Set (Set (GenMoultonPt f g)) :=`
  `{L | (∃ a b : ℝ, L = moultonNonVertLine f g a b) ∨ (∃ c : ℝ, L = moultonVertLine f g c)}`
- `noncomputable instance instLinerGenMoulton (f g : ℝ ≃o ℝ) : Liner (GenMoultonPt f g)`
- `genMoulton_isPlayfair_and_isPlaneLiner (f g : ℝ ≃o ℝ) :`
  `IsPlayfair (GenMoultonPt f g) ∧ IsPlaneLiner (GenMoultonPt f g)` (Ex 11.3.3)
- `noncomputable def moultonF : ℝ ≃o ℝ`
  (`toFun x := if x ≤ 0 then 2 * x else x`, `invFun y := if y ≤ 0 then y / 2 else y`)
- `abbrev MoultonPt : Type := GenMoultonPt moultonF (OrderIso.refl ℝ)`
- `moulton_isAffine_isRegular_rank_three :`
  `IsAffine MoultonPt ∧ IsRegular MoultonPt ∧ rank (Set.univ : Set MoultonPt) = 3` (Ex 11.3.1)
- `moulton_not_isThalesian : ¬ IsThalesian MoultonPt` (Ex 11.3.2)
-/
