import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.BasedPlanes.Shears
import LeanGeom.Liner.BasedPlanes.Scales
import LeanGeom.Liner.BasedPlanes.Homotheties
import LeanGeom.Liner.BasedPlanes.Kernel

/-!
# Algebra versus Geometry in Based Affine Planes (Section 32.8)

Formalizes Corollary 32.8.1 (items 1–15), collecting the equivalences between geometric
properties of a based affine plane `(X, B)` and algebraic properties of its ternar `B.toTernar hAP`.
-/

namespace Liner

universe u

section AlgebraVsGeometry

variable {X : Type u} [Liner X]

/-- Corollary 32.8.1 (1): `M` is linear and associative-plus iff `(X, B)` is
vertical-translation. -/
theorem AffineBase.ternar_isLinear_isAssocPlus_iff (B : AffineBase X) (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocPlus ↔ B.IsVertTranslation :=
  (B.isVertTranslation_tfae hAP).out 3 1

/-- Corollary 32.8.1 (2): `M` is linear, right-distributive, and associative-plus iff `(X, B)` is
vertical-translation and horizontal-translation. -/
theorem AffineBase.ternar_isLinear_isRightDistrib_isAssocPlus_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssocPlus ↔
      B.IsVertTranslation ∧ B.IsHorizTranslation :=
  ((B.isTranslationLiner_ternar_tfae hAP).out 5 2).trans and_comm

/-- Corollary 32.8.1 (3): `M` is linear, left-distributive, and associative-plus iff `(X, B)` is
vertical-translation and vertical-shear. -/
theorem AffineBase.ternar_isLinear_isLeftDistrib_isAssocPlus_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssocPlus ↔
      B.IsVertTranslation ∧ B.IsVertShear hAP :=
  (B.isVertTranslation_and_isVertShear_tfae hAP).out 3 1

/-- Corollary 32.8.1 (4): `M` is linear, distributive, and associative-plus iff `(X, B)` is
vertical-translation, horizontal-translation, and vertical-shear. -/
theorem AffineBase.ternar_isLinear_isDistrib_isAssocPlus_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssocPlus ↔
      B.IsVertTranslation ∧ B.IsHorizTranslation ∧ B.IsVertShear hAP := by
  have h1 := (B.isTranslation_and_isVertShear_tfae hAP).out 3 4
  have h2 := (B.isTranslationLiner_tfae hAP).out 1 2
  rw [h1, h2]
  exact ⟨fun ⟨⟨hH, hV⟩, hS⟩ => ⟨hV, hH, hS⟩, fun ⟨hV, hH, hS⟩ => ⟨⟨hH, hV⟩, hS⟩⟩

/-- Corollary 32.8.1 (5): `M` is linear and associative-dot iff `(X, B)` is horizontal-scale. -/
theorem AffineBase.ternar_isLinear_isAssocDot_iff (B : AffineBase X) (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocDot ↔ B.IsHorizScale :=
  (B.isHorizScale_tfae hAP).out 3 1

/-- Corollary 32.8.1 (6): `M` is linear, right-distributive, and associative-dot iff `(X, B)` is
horizontal-scale and vertical-scale. -/
theorem AffineBase.ternar_isLinear_isRightDistrib_isAssocDot_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssocDot ↔
      B.IsHorizScale ∧ B.IsVertScale :=
  (B.isHorizScale_and_isVertScale_tfae hAP).out 3 1

/-- Corollary 32.8.1 (7): `M` is linear, associative-dot, and diagonal-scale iff `(X, B)` is
horizontal-scale and diagonal-scale. -/
theorem AffineBase.ternar_isLinear_isAssocDot_isDiagScale_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocDot ∧ (B.toTernar hAP).IsDiagScale ↔
      B.IsHorizScale ∧ B.IsDiagScale hAP :=
  (B.isHorizScale_and_isDiagScale_tfae hAP).out 3 1

/-- Corollary 32.8.1 (8): `M` is linear, left-distributive, and associative-dot iff `(X, B)` is
horizontal-scale and homocentral. -/
theorem AffineBase.ternar_isLinear_isLeftDistrib_isAssocDot_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssocDot ↔
      B.IsHorizScale ∧ B.IsHomocentral hAP :=
  (B.isHorizScale_and_isHomocentral_tfae hAP).out 3 1

/-- Corollary 32.8.1 (9): `M` is linear, distributive, and associative-dot iff `(X, B)` is
horizontal-scale, vertical-scale, and homocentral. -/
theorem AffineBase.ternar_isLinear_isDistrib_isAssocDot_iff (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssocDot ↔
      B.IsHorizScale ∧ B.IsVertScale ∧ B.IsHomocentral hAP := by
  constructor
  · rintro ⟨hLin, ⟨hLD, hRD⟩, hAD⟩
    have h6 := (B.ternar_isLinear_isRightDistrib_isAssocDot_iff hAP).mp ⟨hLin, hRD, hAD⟩
    have h8 := (B.ternar_isLinear_isLeftDistrib_isAssocDot_iff hAP).mp ⟨hLin, hLD, hAD⟩
    exact ⟨h6.1, h6.2, h8.2⟩
  · rintro ⟨hHS, hVS, hHC⟩
    obtain ⟨hLin, hRD, hAD⟩ := (B.ternar_isLinear_isRightDistrib_isAssocDot_iff hAP).mpr ⟨hHS, hVS⟩
    obtain ⟨_, hLD, _⟩ := (B.ternar_isLinear_isLeftDistrib_isAssocDot_iff hAP).mpr ⟨hHS, hHC⟩
    exact ⟨hLin, ⟨hLD, hRD⟩, hAD⟩

/-- Corollary 32.8.1 (10): `M` is linear and associative iff `(X, B)` is vertical-translation and
horizontal-scale. -/
theorem AffineBase.ternar_isLinear_isAssoc_iff (B : AffineBase X) (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssoc ↔
      B.IsVertTranslation ∧ B.IsHorizScale := by
  constructor
  · rintro ⟨hLin, hAP', hAD⟩
    exact ⟨(B.ternar_isLinear_isAssocPlus_iff hAP).mp ⟨hLin, hAP'⟩,
      (B.ternar_isLinear_isAssocDot_iff hAP).mp ⟨hLin, hAD⟩⟩
  · rintro ⟨hVT, hHS⟩
    obtain ⟨hLin, hAP'⟩ := (B.ternar_isLinear_isAssocPlus_iff hAP).mpr hVT
    obtain ⟨_, hAD⟩ := (B.ternar_isLinear_isAssocDot_iff hAP).mpr hHS
    exact ⟨hLin, hAP', hAD⟩

/-- Corollary 32.8.1 (11): Equivalences for linear, left-distributive, associative ternars. -/
theorem AffineBase.ternar_isLinear_isLeftDistrib_isAssoc_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssoc,
      B.IsVertShear hAP ∧ B.IsHorizScale,
      B.IsVertTranslation ∧ B.IsHomocentral hAP
    ] := by
  tfae_have 1 ↔ 2 := (B.isVertTranslation_and_isHomocentral_tfae hAP).out 1 3
  tfae_have 1 ↔ 3 := (B.isVertTranslation_and_isHomocentral_tfae hAP).out 1 2
  tfae_finish

/-- Corollary 32.8.1 (12): Equivalences for linear, right-distributive, associative ternars. -/
theorem AffineBase.ternar_isLinear_isRightDistrib_isAssoc_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssoc,
      B.IsVertTranslation ∧ B.IsVertScale,
      IsTranslationLiner X ∧ B.IsVertScale ∧ B.IsHorizScale
    ] := by
  tfae_have 1 ↔ 2 := (B.isVertTranslation_and_isVertScale_tfae hAP).out 4 1
  tfae_have 1 ↔ 3 := by
    have h1 := (B.isVertTranslation_and_isVertScale_tfae hAP).out 4 3
    have h2 := (B.isTranslationLiner_ternar_tfae hAP).out 1 3
    have h3 := (B.isHorizScale_tfae hAP).out 1 2
    rw [h1, ← h2, ← h3, ← B.isVertScale_iff_ternar hAP]
    exact ⟨fun ⟨hT, hHS, hVS⟩ => ⟨hT, hVS, hHS⟩, fun ⟨hT, hVS, hHS⟩ => ⟨hT, hHS, hVS⟩⟩
  tfae_finish

/-- Corollary 32.8.1 (13): Equivalences for linear, distributive, associative ternars (corps). -/
theorem AffineBase.ternar_isCorps_summary_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssoc,
      IsDesarguesian X,
      IsDilationLiner X,
      IsTranslationLiner X ∧ B.IsHomocentral hAP,
      B.IsVertTranslation ∧ B.IsVertShear hAP ∧ B.IsVertScale,
      B.IsHorizScale ∧ B.IsVertScale ∧ B.IsVertShear hAP,
      B.IsVertShear hAP ∧ B.IsHorizScale ∧ B.IsHorizTranslation,
      IsShearLiner X ∧ B.IsVertScale,
      IsShearLiner X ∧ B.IsHorizScale
    ] := by
  tfae_have 1 ↔ 2 := (B.isDesarguesian_ternar_tfae hAP).out 6 1
  tfae_have 2 ↔ 3 := (B.isDesarguesian_ternar_tfae hAP).out 1 2
  tfae_have 3 ↔ 4 := (B.isDesarguesian_ternar_tfae hAP).out 2 5
  tfae_have 1 ↔ 6 := by
    have h := (B.isCorps_scales_tfae hAP).out 1 2
    rw [h]
    exact ⟨fun ⟨hHS, hVSh, hVSc⟩ => ⟨hHS, hVSc, hVSh⟩,
      fun ⟨hHS, hVSc, hVSh⟩ => ⟨hHS, hVSh, hVSc⟩⟩
  tfae_have 1 ↔ 7 := by
    have h := (B.isCorps_scales_tfae hAP).out 1 3
    rw [h]
    exact ⟨fun ⟨hHS, hVSh, hHT⟩ => ⟨hVSh, hHS, hHT⟩,
      fun ⟨hVSh, hHS, hHT⟩ => ⟨hHS, hVSh, hHT⟩⟩
  tfae_have 1 → 5 := by
    rintro ⟨hLin, ⟨hLD, hRD⟩, ⟨hAP', hAD⟩⟩
    obtain ⟨hVT, hVSh⟩ := (B.ternar_isLinear_isLeftDistrib_isAssocPlus_iff hAP).mp ⟨hLin, hLD, hAP'⟩
    obtain ⟨_, hVSc⟩ := (B.ternar_isLinear_isRightDistrib_isAssocDot_iff hAP).mp ⟨hLin, hRD, hAD⟩
    exact ⟨hVT, hVSh, hVSc⟩
  tfae_have 5 → 1 := by
    rintro ⟨hVT, hVSh, hVSc⟩
    obtain ⟨hLin, hLD, _⟩ := (B.ternar_isLinear_isLeftDistrib_isAssocPlus_iff hAP).mpr ⟨hVT, hVSh⟩
    obtain ⟨_, hRD, hAssoc⟩ :=
      ((B.isVertTranslation_and_isVertScale_tfae hAP).out 1 4).mp (And.intro hVT hVSc)
    exact ⟨hLin, ⟨hLD, hRD⟩, hAssoc⟩
  tfae_have 1 → 8 := by
    rintro ⟨hLin, hDist, hAP', hAD⟩
    have hAlt : (B.toTernar hAP).IsAltDot := ⟨fun x y => by rw [hAD], fun x y => by rw [hAD]⟩
    have hSh : IsShearLiner X :=
      ((B.isShearLiner_tfae hAP).out 1 4).mp
      (And.intro hLin (And.intro hDist (And.intro hAP' hAlt)))
    have hVSc := ((B.ternar_isLinear_isRightDistrib_isAssocDot_iff hAP).mp ⟨hLin, hDist.2, hAD⟩).2
    exact ⟨hSh, hVSc⟩
  tfae_have 8 → 1 := by
    rintro ⟨hSh, hVSc⟩
    obtain ⟨hLin, hDist, hAP', _⟩ := ((B.isShearLiner_tfae hAP).out 4 1).mp hSh
    have hAD : (B.toTernar hAP).IsAssocDot := ((B.isVertScale_iff_ternar hAP).mp hVSc).isAssocDot
    exact ⟨hLin, hDist, hAP', hAD⟩
  tfae_have 1 → 9 := by
    rintro ⟨hLin, hDist, hAP', hAD⟩
    have hAlt : (B.toTernar hAP).IsAltDot := ⟨fun x y => by rw [hAD], fun x y => by rw [hAD]⟩
    have hSh : IsShearLiner X :=
      ((B.isShearLiner_tfae hAP).out 1 4).mp
      (And.intro hLin (And.intro hDist (And.intro hAP' hAlt)))
    have hHS := (B.ternar_isLinear_isAssocDot_iff hAP).mp ⟨hLin, hAD⟩
    exact ⟨hSh, hHS⟩
  tfae_have 9 → 1 := by
    rintro ⟨hSh, hHS⟩
    obtain ⟨hLin, hDist, hAP', _⟩ := ((B.isShearLiner_tfae hAP).out 4 1).mp hSh
    obtain ⟨_, hAD⟩ := (B.ternar_isLinear_isAssocDot_iff hAP).mpr hHS
    exact ⟨hLin, hDist, hAP', hAD⟩
  tfae_finish

/-- Corollary 32.8.1 (14): Equivalences for shear affine planes. -/
theorem AffineBase.ternar_isShear_summary_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧
        (B.toTernar hAP).IsAssocPlus ∧ (B.toTernar hAP).IsAltDot,
      IsShearLiner X,
      IsTranslationLiner X ∧ B.IsVertShear hAP ∧ B.IsHorizShear hAP
    ] := by
  tfae_have 1 ↔ 2 := (B.isShearLiner_tfae hAP).out 1 4
  tfae_have 1 ↔ 3 := by
    have h := (B.isShearLiner_tfae hAP).out 1 2
    rw [h]
    exact ⟨fun ⟨hVS, hHS, hTr⟩ => ⟨hTr, hVS, hHS⟩, fun ⟨hTr, hVS, hHS⟩ => ⟨hVS, hHS, hTr⟩⟩
  tfae_finish

/-- Corollary 32.8.1 (15): `M` is linear, distributive, associative, and commutative iff `X` is
Pappian. -/
theorem AffineBase.ternar_isField_summary_iff (B : AffineBase X) (hAP : IsAffinePlane X) :
    (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧
      (B.toTernar hAP).IsAssoc ∧ (B.toTernar hAP).IsComm ↔ IsPappian X := by
  rw [B.isPappian_iff_ternar_isField hAP]
  exact ⟨fun ⟨hLin, hDist, hAssoc, hComm⟩ => ⟨hLin, hComm, hDist, hAssoc⟩,
    fun ⟨hLin, hComm, hDist, hAssoc⟩ => ⟨hLin, hDist, hAssoc, hComm⟩⟩

end AlgebraVsGeometry

end Liner
