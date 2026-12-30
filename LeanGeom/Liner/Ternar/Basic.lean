import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Basic
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Parallelity

/-!
# Based Affine Planes and Ternars (Chapter 27, §27.1–27.2)

Formalizes affine planes, affine bases, coordinate charts, the ternary operation
`T_{uow}` of a based affine plane, abstract ternars, and the coordinate plane of a ternar.

## Main definitions
- `Liner.IsAffinePlane` (Def 27.1.1)
- `Liner.AffineBase` (Def 27.1.2)
- `Liner.coordChart` (§27.1)
- `Liner.baseTernarOp`, `Liner.baseTernar` (§27.1, Thm 27.1.6)
- `Liner.Ternar` (Def 27.2.1)
- `Liner.TernarPlane`, `Liner.instLinerTernarPlane` (§27.2)

## Main results
- `Liner.isAffinePlane_iff` (Def 27.1.1)
- `Liner.coordChart_image_horizAxis`, `Liner.coordChart_image_vertAxis`,
  `Liner.coordChart_image_diag` (Ex 27.1.4)
- `Liner.horizLine_eq_setOf_snd`, `Liner.vertLine_eq_setOf_fst` (Ex 27.1.5)
- `Liner.baseTernarOp_axioms` (Thm 27.1.6)
- `Liner.Ternar.zero_one_unique` (Prop 27.2.2)
- `Liner.Ternar.ofFinite` (Prop 27.2.4)
- `Liner.ternarPlane_isAffinePlane` (Thm 27.2.5)
- `Liner.coordChartEquiv` (Prop 27.2.6)
-/

universe u

namespace Liner

open Cardinal

/-! ### §27.1. Affine planes and affine bases -/

/-- Definition 27.1.1: An affine plane is a Playfair liner of rank 3. -/
def IsAffinePlane (X : Type u) [Liner X] : Prop :=
  IsPlayfair X ∧ IsPlaneLiner X

section AffinePlane

variable {X : Type u} [Liner X]

lemma IsAffinePlane.isPlayfair (hAP : IsAffinePlane X) : IsPlayfair X := hAP.1

lemma IsAffinePlane.isPlaneLiner (hAP : IsAffinePlane X) : IsPlaneLiner X := hAP.2

lemma IsAffinePlane.isProclus (hAP : IsAffinePlane X) : IsProclus X :=
  isProclus_of_isPlayfair hAP.1

lemma IsAffinePlane.two_lt_mk (hAP : IsAffinePlane X) : (2 : Cardinal.{u}) < #X := by
  have h1 : (3 : Cardinal.{u}) ≤ #X := by
    rw [← hAP.2]
    exact (rank_le_mk (Set.univ : Set X)).trans (by simp)
  exact lt_of_lt_of_le (by norm_num) h1

lemma IsAffinePlane.playfair_cond2 (hAP : IsAffinePlane X) :
    IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
  ((playfair_tfae hAP.two_lt_mk).out 1 2).mp hAP.1

lemma IsAffinePlane.isAffine (hAP : IsAffinePlane X) : IsAffine X :=
  hAP.playfair_cond2.1

lemma IsAffinePlane.isKRegular_three (hAP : IsAffinePlane X) : IsKRegular X 3 :=
  hAP.playfair_cond2.2.1

lemma IsAffinePlane.isRegular (hAP : IsAffinePlane X) : IsRegular X := by
  rw [isRegular_iff_isKRegular_rank_univ, hAP.2]
  exact hAP.isKRegular_three

lemma IsAffinePlane.isLong_three (hAP : IsAffinePlane X) : IsLong X 3 :=
  hAP.playfair_cond2.2.2

lemma IsAffinePlane.isKRanked_three (hAP : IsAffinePlane X) : IsKRanked X 3 :=
  (isKRanked_and_hasKExchange_of_isKProregular
    (isKProregular_of_isKRegular hAP.isKRegular_three)).1

/-- Definition 27.1.1 equivalence: affine planes are 3-long affine regular liners of rank 3. -/
theorem isAffinePlane_iff :
    IsAffinePlane X ↔
      IsLong X 3 ∧ IsAffine X ∧ IsRegular X ∧ rank (Set.univ : Set X) = 3 := by
  constructor
  · intro hAP
    exact ⟨hAP.isLong_three, hAP.isAffine, hAP.isRegular, hAP.2⟩
  · rintro ⟨h3, hAff, hReg, hrk⟩
    have hcard : (2 : Cardinal.{u}) < #X := by
      have h1 : (3 : Cardinal.{u}) ≤ #X := by
        rw [← hrk]
        exact (rank_le_mk (Set.univ : Set X)).trans (by simp)
      exact lt_of_lt_of_le (by norm_num) h1
    have h3reg : IsKRegular X 3 := by
      rw [← hrk]
      exact isRegular_iff_isKRegular_rank_univ.mp hReg
    exact ⟨((playfair_tfae hcard).out 2 1).mp (And.intro hAff (And.intro h3reg h3)), hrk⟩

/-- In an affine plane, parallelity of lines is transitive. -/
lemma IsAffinePlane.isParallel_trans (hAP : IsAffinePlane X) {A B C : Set X}
    (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : IsParallel A B) (hBC : IsParallel B C) : IsParallel A C :=
  isParallel_trans_lines_of_isProclus hAP.isProclus hA hB hC hAB hBC
    (by rw [← hAP.2]; exact rank_mono (Set.subset_univ _))

/-- In an affine plane, two lines are parallel iff they are equal or disjoint. -/
lemma IsAffinePlane.isParallel_iff (hAP : IsAffinePlane X) {L₁ L₂ : Set X}
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) :
    IsParallel L₁ L₂ ↔ L₁ = L₂ ∨ L₁ ∩ L₂ = ∅ := by
  rw [isParallel_lines_iff hAP.isKRanked_three hL₁ hL₂]
  have hle : rank (L₁ ∪ L₂) ≤ 3 := by
    rw [← hAP.2]
    exact rank_mono (Set.subset_univ _)
  exact and_iff_right hle

/-- In an affine plane, any two non-parallel lines meet in a unique point. -/
lemma IsAffinePlane.existsUnique_inter_of_not_isParallel (hAP : IsAffinePlane X)
    {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (hnot : ¬ IsParallel L₁ L₂) :
    ∃! p : X, p ∈ L₁ ∩ L₂ := by
  rw [hAP.isParallel_iff hL₁ hL₂, not_or] at hnot
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hnot.2
  refine ⟨p, hp, ?_⟩
  intro q hq
  by_contra hqp
  exact hnot.1 (hL₁.eq_of_mem_two hL₂ hq.1 hp.1 hq.2 hp.2 hqp)

/-- In an affine plane, through any point there is a unique line parallel to a given line. -/
lemma IsAffinePlane.existsUnique_parallel_line (hAP : IsAffinePlane X) {L : Set X}
    (hL : IsLine L) (p : X) : ∃! Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ IsParallel Λ L := by
  by_cases hp : p ∈ L
  · refine ⟨L, ⟨hL, hp, isParallel_refl L⟩, ?_⟩
    rintro Λ ⟨hΛ, hpΛ, hpar⟩
    exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hΛ)
      (isFlat_of_isLine hL) ⟨p, hpΛ, hp⟩).mp hpar
  · exact existsUnique_parallel_line_of_isPlayfair hAP.1 hL hp

/-- The unique line through `p` parallel to `L` in an affine plane. -/
noncomputable def parallelThrough (hAP : IsAffinePlane X) {L : Set X}
    (hL : IsLine L) (p : X) : Set X :=
  Classical.choose (hAP.existsUnique_parallel_line hL p).exists

lemma parallelThrough_spec (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L) (p : X) :
    IsLine (parallelThrough hAP hL p) ∧ p ∈ parallelThrough hAP hL p ∧
      IsParallel (parallelThrough hAP hL p) L :=
  Classical.choose_spec (hAP.existsUnique_parallel_line hL p).exists

lemma parallelThrough_unique (hAP : IsAffinePlane X) {L Λ : Set X} (hL : IsLine L) {p : X}
    (hΛ : IsLine Λ) (hp : p ∈ Λ) (hpar : IsParallel Λ L) :
    Λ = parallelThrough hAP hL p :=
  (hAP.existsUnique_parallel_line hL p).unique ⟨hΛ, hp, hpar⟩ (parallelThrough_spec hAP hL p)

lemma parallelThrough_eq_self (hAP : IsAffinePlane X) {L : Set X} (hL : IsLine L)
    {p : X} (hp : p ∈ L) : parallelThrough hAP hL p = L :=
  (parallelThrough_unique hAP hL hL hp (isParallel_refl L)).symm

/-- Definition 27.1.2: An affine base in an affine plane is a non-collinear triple `(u, o, w)`. -/
structure AffineBase (X : Type u) [Liner X] where
  u : X
  o : X
  w : X
  isTriangle : IsTriangle u o w

namespace AffineBase

variable (B : AffineBase X)

lemma isLine_horizAxis : IsLine (line B.o B.u) :=
  ⟨B.o, B.u, B.isTriangle.ne_ab.symm, rfl⟩

lemma isLine_vertAxis : IsLine (line B.o B.w) :=
  ⟨B.o, B.w, B.isTriangle.ne_bc, rfl⟩

lemma horizAxis_ne_vertAxis : line B.o B.u ≠ line B.o B.w := by
  intro h
  have hw : B.w ∈ line B.u B.o := by
    rw [line_comm, h]
    exact refl_right B.o B.w
  exact B.isTriangle.not_mem_line_ab hw

lemma not_isParallel_horizAxis_vertAxis : ¬ IsParallel (line B.o B.u) (line B.o B.w) := by
  intro hpar
  exact B.horizAxis_ne_vertAxis ((isParallel_iff_eq_of_inter_nonempty
    (isFlat_line B.o B.u) (isFlat_line B.o B.w)
    ⟨B.o, refl_left B.o B.u, refl_left B.o B.w⟩).mp hpar)

/-- Existence and uniqueness of the diunit `e` (Theorem 6.7.8). -/
lemma existsUnique_diunit (hAP : IsAffinePlane X) :
    ∃! e : X, IsParallelogram B.u B.o B.w e :=
  (isPlayfair_iff_unique_parallelogram.mp hAP.1).2.2 B.u B.o B.w B.isTriangle

/-- The diunit `e` of an affine base `B`. -/
noncomputable def diunit (hAP : IsAffinePlane X) : X :=
  Classical.choose (B.existsUnique_diunit hAP).exists

lemma isParallelogram_diunit (hAP : IsAffinePlane X) :
    IsParallelogram B.u B.o B.w (B.diunit hAP) :=
  Classical.choose_spec (B.existsUnique_diunit hAP).exists

lemma o_ne_diunit (hAP : IsAffinePlane X) : B.o ≠ B.diunit hAP :=
  (B.isParallelogram_diunit hAP).isTriangle_abd.ne_bc

/-- The diagonal `Δ = line o e` of a based affine plane. -/
noncomputable def diag (hAP : IsAffinePlane X) : Set X :=
  line B.o (B.diunit hAP)

lemma isLine_diag (hAP : IsAffinePlane X) : IsLine (B.diag hAP) :=
  ⟨B.o, B.diunit hAP, B.o_ne_diunit hAP, rfl⟩

lemma o_mem_diag (hAP : IsAffinePlane X) : B.o ∈ B.diag hAP :=
  refl_left B.o (B.diunit hAP)

lemma diunit_mem_diag (hAP : IsAffinePlane X) : B.diunit hAP ∈ B.diag hAP :=
  refl_right B.o (B.diunit hAP)

lemma not_isParallel_diag_horizAxis (hAP : IsAffinePlane X) :
    ¬ IsParallel (B.diag hAP) (line B.o B.u) := by
  intro hpar
  have heq : B.diag hAP = line B.o B.u :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨B.o, B.o_mem_diag hAP, refl_left B.o B.u⟩).mp hpar
  have he : B.diunit hAP ∈ line B.u B.o := by
    rw [line_comm, ← heq]
    exact B.diunit_mem_diag hAP
  have hdisj := (B.isParallelogram_diunit hAP).inter_ab_cd
  exact not_mem_of_inter_eq_empty hdisj he (refl_right B.w (B.diunit hAP))

lemma not_isParallel_diag_vertAxis (hAP : IsAffinePlane X) :
    ¬ IsParallel (B.diag hAP) (line B.o B.w) := by
  intro hpar
  have heq : B.diag hAP = line B.o B.w :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨B.o, B.o_mem_diag hAP, refl_left B.o B.w⟩).mp hpar
  have he : B.diunit hAP ∈ line B.o B.w := heq ▸ B.diunit_mem_diag hAP
  have hdisj := (B.isParallelogram_diunit hAP).inter_bc_ad
  exact not_mem_of_inter_eq_empty hdisj he (refl_right B.u (B.diunit hAP))

/-- The horizontal line through `p` (parallel to `line o u`). -/
noncomputable def horizLine (hAP : IsAffinePlane X) (p : X) : Set X :=
  parallelThrough hAP B.isLine_horizAxis p

/-- The vertical line through `p` (parallel to `line o w`). -/
noncomputable def vertLine (hAP : IsAffinePlane X) (p : X) : Set X :=
  parallelThrough hAP B.isLine_vertAxis p

lemma horizLine_spec (hAP : IsAffinePlane X) (p : X) :
    IsLine (B.horizLine hAP p) ∧ p ∈ B.horizLine hAP p ∧
      IsParallel (B.horizLine hAP p) (line B.o B.u) :=
  parallelThrough_spec hAP B.isLine_horizAxis p

lemma vertLine_spec (hAP : IsAffinePlane X) (p : X) :
    IsLine (B.vertLine hAP p) ∧ p ∈ B.vertLine hAP p ∧
      IsParallel (B.vertLine hAP p) (line B.o B.w) :=
  parallelThrough_spec hAP B.isLine_vertAxis p

lemma not_isParallel_diag_vertLine (hAP : IsAffinePlane X) (p : X) :
    ¬ IsParallel (B.diag hAP) (B.vertLine hAP p) := by
  intro hpar
  exact B.not_isParallel_diag_vertAxis hAP
    (hAP.isParallel_trans (B.isLine_diag hAP) (B.vertLine_spec hAP p).1
      B.isLine_vertAxis hpar (B.vertLine_spec hAP p).2.2)

lemma not_isParallel_diag_horizLine (hAP : IsAffinePlane X) (p : X) :
    ¬ IsParallel (B.diag hAP) (B.horizLine hAP p) := by
  intro hpar
  exact B.not_isParallel_diag_horizAxis hAP
    (hAP.isParallel_trans (B.isLine_diag hAP) (B.horizLine_spec hAP p).1
      B.isLine_horizAxis hpar (B.horizLine_spec hAP p).2.2)

lemma not_isParallel_vertLine_horizLine (hAP : IsAffinePlane X) (p q : X) :
    ¬ IsParallel (B.vertLine hAP p) (B.horizLine hAP q) := by
  intro hpar
  have h1 := hAP.isParallel_trans B.isLine_horizAxis (B.horizLine_spec hAP q).1
    (B.vertLine_spec hAP p).1 (isParallel_symm (B.horizLine_spec hAP q).2.2)
    (isParallel_symm hpar)
  exact B.not_isParallel_horizAxis_vertAxis
    (hAP.isParallel_trans B.isLine_horizAxis (B.vertLine_spec hAP p).1
      B.isLine_vertAxis h1 (B.vertLine_spec hAP p).2.2)

/-- Horizontal coordinate `p' ∈ Δ ∩ vertLine p` of a point `p`. -/
noncomputable def coordX (hAP : IsAffinePlane X) (p : X) : B.diag hAP :=
  let h := hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
    (B.vertLine_spec hAP p).1 (B.not_isParallel_diag_vertLine hAP p)
  ⟨Classical.choose h.exists, (Classical.choose_spec h.exists).1⟩

/-- Vertical coordinate `p'' ∈ Δ ∩ horizLine p` of a point `p`. -/
noncomputable def coordY (hAP : IsAffinePlane X) (p : X) : B.diag hAP :=
  let h := hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
    (B.horizLine_spec hAP p).1 (B.not_isParallel_diag_horizLine hAP p)
  ⟨Classical.choose h.exists, (Classical.choose_spec h.exists).1⟩

lemma coordX_mem_vertLine (hAP : IsAffinePlane X) (p : X) :
    (B.coordX hAP p).1 ∈ B.vertLine hAP p :=
  (Classical.choose_spec (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
    (B.vertLine_spec hAP p).1 (B.not_isParallel_diag_vertLine hAP p)).exists).2

lemma coordY_mem_horizLine (hAP : IsAffinePlane X) (p : X) :
    (B.coordY hAP p).1 ∈ B.horizLine hAP p :=
  (Classical.choose_spec (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
    (B.horizLine_spec hAP p).1 (B.not_isParallel_diag_horizLine hAP p)).exists).2

lemma coordX_eq_iff (hAP : IsAffinePlane X) (p : X) (x : B.diag hAP) :
    B.coordX hAP p = x ↔ x.1 ∈ B.vertLine hAP p := by
  constructor
  · rintro rfl; exact B.coordX_mem_vertLine hAP p
  · intro hx
    apply Subtype.ext
    exact (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
      (B.vertLine_spec hAP p).1 (B.not_isParallel_diag_vertLine hAP p)).unique
      ⟨(B.coordX hAP p).2, B.coordX_mem_vertLine hAP p⟩ ⟨x.2, hx⟩

lemma coordY_eq_iff (hAP : IsAffinePlane X) (p : X) (y : B.diag hAP) :
    B.coordY hAP p = y ↔ y.1 ∈ B.horizLine hAP p := by
  constructor
  · rintro rfl; exact B.coordY_mem_horizLine hAP p
  · intro hy
    apply Subtype.ext
    exact (hAP.existsUnique_inter_of_not_isParallel (B.isLine_diag hAP)
      (B.horizLine_spec hAP p).1 (B.not_isParallel_diag_horizLine hAP p)).unique
      ⟨(B.coordY hAP p).2, B.coordY_mem_horizLine hAP p⟩ ⟨y.2, hy⟩

lemma vertLine_eq_of_mem (hAP : IsAffinePlane X) {p q : X} (hq : q ∈ B.vertLine hAP p) :
    B.vertLine hAP q = B.vertLine hAP p :=
  (parallelThrough_unique hAP B.isLine_vertAxis (B.vertLine_spec hAP p).1 hq
    (B.vertLine_spec hAP p).2.2).symm

lemma horizLine_eq_of_mem (hAP : IsAffinePlane X) {p q : X} (hq : q ∈ B.horizLine hAP p) :
    B.horizLine hAP q = B.horizLine hAP p :=
  (parallelThrough_unique hAP B.isLine_horizAxis (B.horizLine_spec hAP p).1 hq
    (B.horizLine_spec hAP p).2.2).symm

/-- The unique point with coordinates `(x, y) ∈ Δ × Δ`. -/
noncomputable def fromCoord (hAP : IsAffinePlane X) (xy : B.diag hAP × B.diag hAP) : X :=
  Classical.choose (hAP.existsUnique_inter_of_not_isParallel
    (B.vertLine_spec hAP xy.1.1).1 (B.horizLine_spec hAP xy.2.1).1
    (B.not_isParallel_vertLine_horizLine hAP xy.1.1 xy.2.1)).exists

lemma fromCoord_spec (hAP : IsAffinePlane X) (xy : B.diag hAP × B.diag hAP) :
    B.fromCoord hAP xy ∈ B.vertLine hAP xy.1.1 ∧
      B.fromCoord hAP xy ∈ B.horizLine hAP xy.2.1 :=
  Classical.choose_spec (hAP.existsUnique_inter_of_not_isParallel
    (B.vertLine_spec hAP xy.1.1).1 (B.horizLine_spec hAP xy.2.1).1
    (B.not_isParallel_vertLine_horizLine hAP xy.1.1 xy.2.1)).exists

/-- The coordinate chart `C : X ≃ Δ × Δ` of a based affine plane. -/
noncomputable def coordChart (hAP : IsAffinePlane X) : X ≃ B.diag hAP × B.diag hAP where
  toFun p := (B.coordX hAP p, B.coordY hAP p)
  invFun := B.fromCoord hAP
  left_inv p := by
    have hpv : p ∈ B.vertLine hAP (B.coordX hAP p).1 := by
      rw [B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP p)]
      exact (B.vertLine_spec hAP p).2.1
    have hph : p ∈ B.horizLine hAP (B.coordY hAP p).1 := by
      rw [B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP p)]
      exact (B.horizLine_spec hAP p).2.1
    exact (hAP.existsUnique_inter_of_not_isParallel
      (B.vertLine_spec hAP (B.coordX hAP p).1).1
      (B.horizLine_spec hAP (B.coordY hAP p).1).1
      (B.not_isParallel_vertLine_horizLine hAP _ _)).unique
      (B.fromCoord_spec hAP (B.coordX hAP p, B.coordY hAP p)) ⟨hpv, hph⟩
  right_inv xy := by
    rcases xy with ⟨x, y⟩
    have hspec := B.fromCoord_spec hAP (x, y)
    have hx : B.coordX hAP (B.fromCoord hAP (x, y)) = x := by
      rw [B.coordX_eq_iff, B.vertLine_eq_of_mem hAP hspec.1]
      exact (B.vertLine_spec hAP x.1).2.1
    have hy : B.coordY hAP (B.fromCoord hAP (x, y)) = y := by
      rw [B.coordY_eq_iff, B.horizLine_eq_of_mem hAP hspec.2]
      exact (B.horizLine_spec hAP y.1).2.1
    exact Prod.ext hx hy

/-- Origin as an element of the diagonal `Δ`. -/
noncomputable def oDiag (hAP : IsAffinePlane X) : B.diag hAP :=
  ⟨B.o, B.o_mem_diag hAP⟩

/-- Diunit as an element of the diagonal `Δ`. -/
noncomputable def eDiag (hAP : IsAffinePlane X) : B.diag hAP :=
  ⟨B.diunit hAP, B.diunit_mem_diag hAP⟩

lemma oDiag_ne_eDiag (hAP : IsAffinePlane X) : B.oDiag hAP ≠ B.eDiag hAP := by
  intro h
  exact B.o_ne_diunit hAP (congrArg Subtype.val h)

lemma coordChart_diag (hAP : IsAffinePlane X) (x : B.diag hAP) :
    B.coordChart hAP x.1 = (x, x) := by
  apply Prod.ext
  · exact (B.coordX_eq_iff hAP x.1 x).mpr (B.vertLine_spec hAP x.1).2.1
  · exact (B.coordY_eq_iff hAP x.1 x).mpr (B.horizLine_spec hAP x.1).2.1

/-- Exercise 27.1.4 (1): `C[line o u] = {(x, o) : x ∈ Δ}`. -/
lemma coordChart_image_horizAxis (hAP : IsAffinePlane X) :
    B.coordChart hAP '' line B.o B.u = {xy | xy.2 = B.oDiag hAP} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hy : y = B.coordY hAP p := (Prod.mk.inj hpeq).2.symm
    rw [hy, B.coordY_eq_iff]
    have hhl : B.horizLine hAP p = line B.o B.u :=
      parallelThrough_eq_self hAP B.isLine_horizAxis hp
    rw [hhl]
    exact refl_left B.o B.u
  · intro hy
    subst hy
    refine ⟨(B.coordChart hAP).symm (x, B.oDiag hAP), ?_, (B.coordChart hAP).apply_symm_apply _⟩
    have hspec := (B.fromCoord_spec hAP (x, B.oDiag hAP)).2
    dsimp only [horizLine, oDiag] at hspec
    rwa [parallelThrough_eq_self hAP B.isLine_horizAxis (refl_left B.o B.u)] at hspec

/-- Exercise 27.1.4 (2): `C[line o w] = {(o, y) : y ∈ Δ}`. -/
lemma coordChart_image_vertAxis (hAP : IsAffinePlane X) :
    B.coordChart hAP '' line B.o B.w = {xy | xy.1 = B.oDiag hAP} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have hx : x = B.coordX hAP p := (Prod.mk.inj hpeq).1.symm
    rw [hx, B.coordX_eq_iff]
    have hvl : B.vertLine hAP p = line B.o B.w :=
      parallelThrough_eq_self hAP B.isLine_vertAxis hp
    rw [hvl]
    exact refl_left B.o B.w
  · intro hx
    subst hx
    refine ⟨(B.coordChart hAP).symm (B.oDiag hAP, y), ?_, (B.coordChart hAP).apply_symm_apply _⟩
    have hspec := (B.fromCoord_spec hAP (B.oDiag hAP, y)).1
    dsimp only [vertLine, oDiag] at hspec
    rwa [parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)] at hspec

/-- Exercise 27.1.4 (3): `C[Δ] = {(x, x) : x ∈ Δ}`. -/
lemma coordChart_image_diag (hAP : IsAffinePlane X) :
    B.coordChart hAP '' B.diag hAP = {xy | xy.1 = xy.2} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have h1 := B.coordChart_diag hAP ⟨p, hp⟩
    rw [hpeq] at h1
    exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h1).2.symm
  · intro hxy
    subst hxy
    exact ⟨x.1, x.2, B.coordChart_diag hAP x⟩

/-- Exercise 27.1.5 (1): Every horizontal line is `{p | coordY p = y}`. -/
lemma horizLine_eq_setOf_snd (hAP : IsAffinePlane X) (y : B.diag hAP) :
    B.horizLine hAP y.1 = {p | B.coordY hAP p = y} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    rw [B.coordY_eq_iff, B.horizLine_eq_of_mem hAP hp]
    exact (B.horizLine_spec hAP y.1).2.1
  · intro hp
    have hy : y.1 ∈ B.horizLine hAP p := (B.coordY_eq_iff hAP p y).mp hp
    rw [B.horizLine_eq_of_mem hAP hy]
    exact (B.horizLine_spec hAP p).2.1

/-- Exercise 27.1.5 (2): Every vertical line is `{p | coordX p = x}`. -/
lemma vertLine_eq_setOf_fst (hAP : IsAffinePlane X) (x : B.diag hAP) :
    B.vertLine hAP x.1 = {p | B.coordX hAP p = x} := by
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    rw [B.coordX_eq_iff, B.vertLine_eq_of_mem hAP hp]
    exact (B.vertLine_spec hAP x.1).2.1
  · intro hp
    have hx : x.1 ∈ B.vertLine hAP p := (B.coordX_eq_iff hAP p x).mp hp
    rw [B.vertLine_eq_of_mem hAP hx]
    exact (B.vertLine_spec hAP p).2.1

lemma coordChart_u (hAP : IsAffinePlane X) :
    B.coordChart hAP B.u = (B.eDiag hAP, B.oDiag hAP) := by
  apply Prod.ext
  · change B.coordX hAP B.u = B.eDiag hAP
    rw [B.coordX_eq_iff]
    have hpar : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hvl : line B.u (B.diunit hAP) = B.vertLine hAP B.u :=
      parallelThrough_unique hAP B.isLine_vertAxis
        ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
        (refl_left B.u (B.diunit hAP)) hpar
    rw [← hvl]
    exact refl_right B.u (B.diunit hAP)
  · change B.coordY hAP B.u = B.oDiag hAP
    rw [B.coordY_eq_iff]
    dsimp only [horizLine, oDiag]
    rw [parallelThrough_eq_self hAP B.isLine_horizAxis (refl_right B.o B.u)]
    exact refl_left B.o B.u

lemma coordChart_o (hAP : IsAffinePlane X) :
    B.coordChart hAP B.o = (B.oDiag hAP, B.oDiag hAP) :=
  B.coordChart_diag hAP (B.oDiag hAP)

lemma coordChart_w (hAP : IsAffinePlane X) :
    B.coordChart hAP B.w = (B.oDiag hAP, B.eDiag hAP) := by
  apply Prod.ext
  · change B.coordX hAP B.w = B.oDiag hAP
    rw [B.coordX_eq_iff]
    dsimp only [vertLine, oDiag]
    rw [parallelThrough_eq_self hAP B.isLine_vertAxis (refl_right B.o B.w)]
    exact refl_left B.o B.w
  · change B.coordY hAP B.w = B.eDiag hAP
    rw [B.coordY_eq_iff]
    have hpar : IsParallel (line B.w (B.diunit hAP)) (line B.o B.u) := by
      rw [line_comm B.o B.u]
      exact isParallel_symm (B.isParallelogram_diunit hAP).1
    have hhl : line B.w (B.diunit hAP) = B.horizLine hAP B.w :=
      parallelThrough_unique hAP B.isLine_horizAxis
        ⟨B.w, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_acd.ne_bc, rfl⟩
        (refl_left B.w (B.diunit hAP)) hpar
    rw [← hhl]
    exact refl_right B.w (B.diunit hAP)

/-! ### The ternary operation `T_{uow}` of a based affine plane -/

/-- The slope line `L_{a, o} = line (o, o) (e, a)`. -/
noncomputable def slopeLine (hAP : IsAffinePlane X) (a : B.diag hAP) : Set X :=
  line B.o ((B.coordChart hAP).symm (B.eDiag hAP, a))

lemma o_ne_fromCoord_e (hAP : IsAffinePlane X) (a : B.diag hAP) :
    B.o ≠ (B.coordChart hAP).symm (B.eDiag hAP, a) := by
  intro h
  have h1 := congrArg (B.coordChart hAP) h
  rw [B.coordChart_o hAP, (B.coordChart hAP).apply_symm_apply] at h1
  exact B.oDiag_ne_eDiag hAP (Prod.mk.inj h1).1

lemma isLine_slopeLine (hAP : IsAffinePlane X) (a : B.diag hAP) :
    IsLine (B.slopeLine hAP a) :=
  ⟨B.o, (B.coordChart hAP).symm (B.eDiag hAP, a), B.o_ne_fromCoord_e hAP a, rfl⟩

lemma not_isParallel_slopeLine_vertAxis (hAP : IsAffinePlane X) (a : B.diag hAP) :
    ¬ IsParallel (B.slopeLine hAP a) (line B.o B.w) := by
  intro hpar
  have heq : B.slopeLine hAP a = line B.o B.w :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨B.o, refl_left _ _, refl_left _ _⟩).mp hpar
  have hea : (B.coordChart hAP).symm (B.eDiag hAP, a) ∈ line B.o B.w :=
    heq ▸ refl_right _ _
  have hmem : (B.eDiag hAP, a) ∈ B.coordChart hAP '' line B.o B.w :=
    ⟨_, hea, (B.coordChart hAP).apply_symm_apply _⟩
  rw [B.coordChart_image_vertAxis hAP] at hmem
  exact B.oDiag_ne_eDiag hAP hmem.symm

/-- The line `L_{a, b}` through `(o, b)` parallel to `L_{a, o}`. -/
noncomputable def affineLine (hAP : IsAffinePlane X) (a b : B.diag hAP) : Set X :=
  parallelThrough hAP (B.isLine_slopeLine hAP a) ((B.coordChart hAP).symm (B.oDiag hAP, b))

lemma affineLine_spec (hAP : IsAffinePlane X) (a b : B.diag hAP) :
    IsLine (B.affineLine hAP a b) ∧
      (B.coordChart hAP).symm (B.oDiag hAP, b) ∈ B.affineLine hAP a b ∧
      IsParallel (B.affineLine hAP a b) (B.slopeLine hAP a) :=
  parallelThrough_spec hAP (B.isLine_slopeLine hAP a) _

lemma not_isParallel_affineLine_vertLine (hAP : IsAffinePlane X) (a b x : B.diag hAP) :
    ¬ IsParallel (B.affineLine hAP a b) (B.vertLine hAP x.1) := by
  intro hpar
  have h1 := hAP.isParallel_trans (B.isLine_slopeLine hAP a)
    (B.affineLine_spec hAP a b).1 (B.vertLine_spec hAP x.1).1
    (isParallel_symm (B.affineLine_spec hAP a b).2.2) hpar
  exact B.not_isParallel_slopeLine_vertAxis hAP a
    (hAP.isParallel_trans (B.isLine_slopeLine hAP a) (B.vertLine_spec hAP x.1).1
      B.isLine_vertAxis h1 (B.vertLine_spec hAP x.1).2.2)

/-- The ternary operation `T_{uow}(x, a, b)` of a based affine plane (§27.1). -/
noncomputable def baseTernarOp (hAP : IsAffinePlane X) (x a b : B.diag hAP) : B.diag hAP :=
  let h := hAP.existsUnique_inter_of_not_isParallel
    (B.affineLine_spec hAP a b).1 (B.vertLine_spec hAP x.1).1
    (B.not_isParallel_affineLine_vertLine hAP a b x)
  B.coordY hAP (Classical.choose h.exists)

lemma fromCoord_mem_affineLine_iff (hAP : IsAffinePlane X) (x a b y : B.diag hAP) :
    (B.coordChart hAP).symm (x, y) ∈ B.affineLine hAP a b ↔
      y = B.baseTernarOp hAP x a b := by
  set h := hAP.existsUnique_inter_of_not_isParallel
    (B.affineLine_spec hAP a b).1 (B.vertLine_spec hAP x.1).1
    (B.not_isParallel_affineLine_vertLine hAP a b x)
  set p := Classical.choose h.exists
  have hp : p ∈ B.affineLine hAP a b ∩ B.vertLine hAP x.1 := Classical.choose_spec h.exists
  have hpX : B.coordX hAP p = x := by
    rw [B.vertLine_eq_setOf_fst hAP x] at hp
    exact hp.2
  have hp_eq : p = (B.coordChart hAP).symm (x, B.coordY hAP p) := by
    apply (B.coordChart hAP).injective
    rw [(B.coordChart hAP).apply_symm_apply]
    exact Prod.ext hpX rfl
  constructor
  · intro hmem
    have hv : (B.coordChart hAP).symm (x, y) ∈ B.vertLine hAP x.1 :=
      (B.fromCoord_spec hAP (x, y)).1
    have hpeq : (B.coordChart hAP).symm (x, y) = p := h.unique ⟨hmem, hv⟩ hp
    have h2 := congrArg (B.coordChart hAP) hpeq
    rw [(B.coordChart hAP).apply_symm_apply] at h2
    exact (Prod.mk.inj h2).2
  · rintro rfl
    change (B.coordChart hAP).symm (x, B.coordY hAP p) ∈ B.affineLine hAP a b
    rw [← hp_eq]
    exact hp.1

lemma mem_affineLine_iff (hAP : IsAffinePlane X) (a b : B.diag hAP) (p : X) :
    p ∈ B.affineLine hAP a b ↔ B.coordY hAP p = B.baseTernarOp hAP (B.coordX hAP p) a b := by
  have h1 := B.fromCoord_mem_affineLine_iff hAP (B.coordX hAP p) a b (B.coordY hAP p)
  have h2 : (B.coordChart hAP).symm (B.coordX hAP p, B.coordY hAP p) = p :=
    (B.coordChart hAP).symm_apply_apply p
  rwa [h2] at h1

lemma slopeLine_o (hAP : IsAffinePlane X) :
    B.slopeLine hAP (B.oDiag hAP) = line B.o B.u := by
  have hu : (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) = B.u := by
    rw [← B.coordChart_u hAP, (B.coordChart hAP).symm_apply_apply]
  unfold slopeLine
  rw [hu]

lemma slopeLine_e (hAP : IsAffinePlane X) :
    B.slopeLine hAP (B.eDiag hAP) = B.diag hAP := by
  have he : (B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP) = B.diunit hAP := by
    rw [← B.coordChart_diag hAP (B.eDiag hAP), (B.coordChart hAP).symm_apply_apply]
    rfl
  unfold slopeLine
  rw [he]
  rfl

lemma affineLine_o (hAP : IsAffinePlane X) (b : B.diag hAP) :
    B.affineLine hAP (B.oDiag hAP) b = B.horizLine hAP b.1 := by
  apply parallelThrough_unique hAP B.isLine_horizAxis (B.affineLine_spec hAP _ _).1
  · have hspec := (B.affineLine_spec hAP (B.oDiag hAP) b).2.2
    rw [B.slopeLine_o hAP] at hspec
    have hmem := (B.affineLine_spec hAP (B.oDiag hAP) b).2.1
    have hhl : B.horizLine hAP ((B.coordChart hAP).symm (B.oDiag hAP, b)) =
        B.horizLine hAP b.1 :=
      B.horizLine_eq_of_mem hAP (B.fromCoord_spec hAP (B.oDiag hAP, b)).2
    have heq : B.affineLine hAP (B.oDiag hAP) b =
        B.horizLine hAP ((B.coordChart hAP).symm (B.oDiag hAP, b)) :=
      parallelThrough_unique hAP B.isLine_horizAxis (B.affineLine_spec hAP _ _).1 hmem hspec
    rw [heq, hhl]
    exact (B.horizLine_spec hAP b.1).2.1
  · have hspec := (B.affineLine_spec hAP (B.oDiag hAP) b).2.2
    rwa [B.slopeLine_o hAP] at hspec

lemma affineLine_e_o (hAP : IsAffinePlane X) :
    B.affineLine hAP (B.eDiag hAP) (B.oDiag hAP) = B.diag hAP := by
  have ho : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
    rw [← B.coordChart_o hAP, (B.coordChart hAP).symm_apply_apply]
  unfold affineLine
  rw [ho]
  have h1 := parallelThrough_eq_self hAP (B.isLine_slopeLine hAP (B.eDiag hAP))
    (refl_left B.o _)
  rw [h1, B.slopeLine_e hAP]

lemma not_isParallel_affineLine_of_ne (hAP : IsAffinePlane X) {a c : B.diag hAP}
    (hac : a ≠ c) (b d : B.diag hAP) :
    ¬ IsParallel (B.affineLine hAP a b) (B.affineLine hAP c d) := by
  intro hpar
  have h1 := hAP.isParallel_trans (B.isLine_slopeLine hAP a)
    (B.affineLine_spec hAP a b).1 (B.affineLine_spec hAP c d).1
    (isParallel_symm (B.affineLine_spec hAP a b).2.2) hpar
  have h2 := hAP.isParallel_trans (B.isLine_slopeLine hAP a)
    (B.affineLine_spec hAP c d).1 (B.isLine_slopeLine hAP c)
    h1 (B.affineLine_spec hAP c d).2.2
  have heq : B.slopeLine hAP a = B.slopeLine hAP c :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨B.o, refl_left _ _, refl_left _ _⟩).mp h2
  have hea : (B.coordChart hAP).symm (B.eDiag hAP, a) ∈ B.slopeLine hAP c :=
    heq ▸ refl_right _ _
  have hv : (B.coordChart hAP).symm (B.eDiag hAP, a) ∈ B.vertLine hAP (B.eDiag hAP).1 :=
    (B.fromCoord_spec hAP (B.eDiag hAP, a)).1
  have hv' : (B.coordChart hAP).symm (B.eDiag hAP, c) ∈ B.vertLine hAP (B.eDiag hAP).1 :=
    (B.fromCoord_spec hAP (B.eDiag hAP, c)).1
  have hnotv : ¬ IsParallel (B.slopeLine hAP c) (B.vertLine hAP (B.eDiag hAP).1) := by
    intro hp
    exact B.not_isParallel_slopeLine_vertAxis hAP c
      (hAP.isParallel_trans (B.isLine_slopeLine hAP c)
        (B.vertLine_spec hAP (B.eDiag hAP).1).1 B.isLine_vertAxis hp
        (B.vertLine_spec hAP (B.eDiag hAP).1).2.2)
  have huniq := (hAP.existsUnique_inter_of_not_isParallel (B.isLine_slopeLine hAP c)
    (B.vertLine_spec hAP (B.eDiag hAP).1).1 hnotv).unique ⟨hea, hv⟩ ⟨refl_right _ _, hv'⟩
  have h3 := congrArg (B.coordChart hAP) huniq
  rw [(B.coordChart hAP).apply_symm_apply, (B.coordChart hAP).apply_symm_apply] at h3
  exact hac (Prod.mk.inj h3).2

/-- Theorem 27.1.6: The ternary operation `T_{uow}` satisfies the four ternar axioms. -/
theorem baseTernarOp_axioms (hAP : IsAffinePlane X) :
    (∀ x b : B.diag hAP,
      B.baseTernarOp hAP x (B.oDiag hAP) b = b ∧
      B.baseTernarOp hAP (B.oDiag hAP) x b = b ∧
      B.baseTernarOp hAP x (B.eDiag hAP) (B.oDiag hAP) = x ∧
      B.baseTernarOp hAP (B.eDiag hAP) x (B.oDiag hAP) = x) ∧
    (∀ a x y : B.diag hAP, ∃! b : B.diag hAP, B.baseTernarOp hAP x a b = y) ∧
    (∀ a b c d : B.diag hAP, a ≠ c →
      ∃! x : B.diag hAP, B.baseTernarOp hAP x a b = B.baseTernarOp hAP x c d) ∧
    (∀ x₁ y₁ x₂ y₂ : B.diag hAP, x₁ ≠ x₂ →
      ∃! ab : B.diag hAP × B.diag hAP,
        B.baseTernarOp hAP x₁ ab.1 ab.2 = y₁ ∧ B.baseTernarOp hAP x₂ ab.1 ab.2 = y₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x b
    refine ⟨?_, ?_, ?_, ?_⟩
    · symm
      rw [← B.fromCoord_mem_affineLine_iff hAP, B.affineLine_o hAP b]
      exact (B.fromCoord_spec hAP (x, b)).2
    · symm
      rw [← B.fromCoord_mem_affineLine_iff hAP]
      exact (B.affineLine_spec hAP x b).2.1
    · symm
      rw [← B.fromCoord_mem_affineLine_iff hAP, B.affineLine_e_o hAP]
      have hx : (B.coordChart hAP).symm (x, x) = x.1 := by
        rw [← B.coordChart_diag hAP x, (B.coordChart hAP).symm_apply_apply]
      rw [hx]
      exact x.2
    · symm
      rw [← B.fromCoord_mem_affineLine_iff hAP]
      have ho : (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) = B.o := by
        rw [← B.coordChart_o hAP, (B.coordChart hAP).symm_apply_apply]
      have heq : B.affineLine hAP x (B.oDiag hAP) = B.slopeLine hAP x := by
        unfold affineLine
        rw [ho]
        exact parallelThrough_eq_self hAP (B.isLine_slopeLine hAP x) (refl_left B.o _)
      rw [heq]
      exact refl_right B.o _
  · intro a x y
    set p := (B.coordChart hAP).symm (x, y)
    set L := parallelThrough hAP (B.isLine_slopeLine hAP a) p
    have hL := parallelThrough_spec hAP (B.isLine_slopeLine hAP a) p
    have hnotv : ¬ IsParallel L (line B.o B.w) := by
      intro hpar
      exact B.not_isParallel_slopeLine_vertAxis hAP a
        (hAP.isParallel_trans (B.isLine_slopeLine hAP a) hL.1 B.isLine_vertAxis
          (isParallel_symm hL.2.2) hpar)
    obtain ⟨q, hq, _⟩ := hAP.existsUnique_inter_of_not_isParallel hL.1 B.isLine_vertAxis hnotv
    have hqX : B.coordX hAP q = B.oDiag hAP := by
      have hmem : B.coordChart hAP q ∈ B.coordChart hAP '' line B.o B.w := ⟨q, hq.2, rfl⟩
      rw [B.coordChart_image_vertAxis hAP] at hmem
      exact hmem
    set b := B.coordY hAP q
    have hq_eq : q = (B.coordChart hAP).symm (B.oDiag hAP, b) := by
      apply (B.coordChart hAP).injective
      rw [(B.coordChart hAP).apply_symm_apply]
      exact Prod.ext hqX rfl
    have hLeq : L = B.affineLine hAP a b :=
      parallelThrough_unique hAP (B.isLine_slopeLine hAP a) hL.1 (hq_eq ▸ hq.1) hL.2.2
    refine ⟨b, ?_, ?_⟩
    · dsimp only
      symm
      rw [← B.fromCoord_mem_affineLine_iff hAP, ← hLeq]
      exact hL.2.1
    · intro b' hb'
      have hp' : p ∈ B.affineLine hAP a b' :=
        (B.fromCoord_mem_affineLine_iff hAP x a b' y).mpr hb'.symm
      have heq' : B.affineLine hAP a b' = L :=
        parallelThrough_unique hAP (B.isLine_slopeLine hAP a)
          (B.affineLine_spec hAP a b').1 hp' (B.affineLine_spec hAP a b').2.2
      have hq' : (B.coordChart hAP).symm (B.oDiag hAP, b') ∈ L ∩ line B.o B.w := by
        refine ⟨heq' ▸ (B.affineLine_spec hAP a b').2.1, ?_⟩
        have hspec := (B.fromCoord_spec hAP (B.oDiag hAP, b')).1
        dsimp only [vertLine, oDiag] at hspec
        rwa [parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)] at hspec
      have hqq' := (hAP.existsUnique_inter_of_not_isParallel hL.1 B.isLine_vertAxis hnotv).unique
        hq' hq
      rw [hq_eq] at hqq'
      have h3 := congrArg (B.coordChart hAP) hqq'
      rw [(B.coordChart hAP).apply_symm_apply, (B.coordChart hAP).apply_symm_apply] at h3
      exact (Prod.mk.inj h3).2
  · intro a b c d hac
    obtain ⟨p, hp, hp_uniq⟩ := hAP.existsUnique_inter_of_not_isParallel
      (B.affineLine_spec hAP a b).1 (B.affineLine_spec hAP c d).1
      (B.not_isParallel_affineLine_of_ne hAP hac b d)
    refine ⟨B.coordX hAP p, ?_, ?_⟩
    · dsimp only
      rw [← (B.mem_affineLine_iff hAP a b p).mp hp.1,
          ← (B.mem_affineLine_iff hAP c d p).mp hp.2]
    · intro x hx
      set q := (B.coordChart hAP).symm (x, B.baseTernarOp hAP x a b)
      have hq1 : q ∈ B.affineLine hAP a b :=
        (B.fromCoord_mem_affineLine_iff hAP x a b _).mpr rfl
      have hq2 : q ∈ B.affineLine hAP c d :=
        (B.fromCoord_mem_affineLine_iff hAP x c d _).mpr hx
      have hqp : q = p := hp_uniq q ⟨hq1, hq2⟩
      have h3 := congrArg (B.coordChart hAP) hqp
      rw [(B.coordChart hAP).apply_symm_apply] at h3
      exact (Prod.mk.inj h3).1
  · intro x₁ y₁ x₂ y₂ hne
    set p₁ := (B.coordChart hAP).symm (x₁, y₁)
    set p₂ := (B.coordChart hAP).symm (x₂, y₂)
    have hp12 : p₁ ≠ p₂ := by
      intro h
      have h1 := congrArg (B.coordChart hAP) h
      rw [(B.coordChart hAP).apply_symm_apply, (B.coordChart hAP).apply_symm_apply] at h1
      exact hne (Prod.mk.inj h1).1
    set L := line p₁ p₂
    have hL : IsLine L := ⟨p₁, p₂, hp12, rfl⟩
    have hnotv : ¬ IsParallel L (line B.o B.w) := by
      intro hpar
      have hvl : L = B.vertLine hAP p₁ :=
        parallelThrough_unique hAP B.isLine_vertAxis hL (refl_left p₁ p₂) hpar
      have hp2v : p₂ ∈ B.vertLine hAP x₁.1 := by
        have h1 : B.vertLine hAP p₁ = B.vertLine hAP x₁.1 :=
          B.vertLine_eq_of_mem hAP (B.fromCoord_spec hAP (x₁, y₁)).1
        rw [← h1, ← hvl]
        exact refl_right p₁ p₂
      rw [B.vertLine_eq_setOf_fst hAP x₁] at hp2v
      have h3 : B.coordX hAP p₂ = x₂ := by
        have h4 := (B.coordChart hAP).apply_symm_apply (x₂, y₂)
        exact (Prod.mk.inj h4).1
      exact hne (h3.symm.trans hp2v).symm
    obtain ⟨q, hq, _⟩ := hAP.existsUnique_inter_of_not_isParallel hL B.isLine_vertAxis hnotv
    have hqX : B.coordX hAP q = B.oDiag hAP := by
      have hmem : B.coordChart hAP q ∈ B.coordChart hAP '' line B.o B.w := ⟨q, hq.2, rfl⟩
      rw [B.coordChart_image_vertAxis hAP] at hmem
      exact hmem
    set b := B.coordY hAP q
    have hq_eq : q = (B.coordChart hAP).symm (B.oDiag hAP, b) := by
      apply (B.coordChart hAP).injective
      rw [(B.coordChart hAP).apply_symm_apply]
      exact Prod.ext hqX rfl
    set L₀ := parallelThrough hAP hL B.o
    have hL₀ := parallelThrough_spec hAP hL B.o
    have hnotv0 : ¬ IsParallel L₀ (B.vertLine hAP (B.eDiag hAP).1) := by
      intro hpar
      have h1 := hAP.isParallel_trans hL hL₀.1 (B.vertLine_spec hAP (B.eDiag hAP).1).1
        (isParallel_symm hL₀.2.2) hpar
      exact hnotv (hAP.isParallel_trans hL (B.vertLine_spec hAP (B.eDiag hAP).1).1
        B.isLine_vertAxis h1 (B.vertLine_spec hAP (B.eDiag hAP).1).2.2)
    obtain ⟨r, hr, _⟩ := hAP.existsUnique_inter_of_not_isParallel hL₀.1
      (B.vertLine_spec hAP (B.eDiag hAP).1).1 hnotv0
    have hrX : B.coordX hAP r = B.eDiag hAP := by
      rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hr
      exact hr.2
    set a := B.coordY hAP r
    have hr_eq : r = (B.coordChart hAP).symm (B.eDiag hAP, a) := by
      apply (B.coordChart hAP).injective
      rw [(B.coordChart hAP).apply_symm_apply]
      exact Prod.ext hrX rfl
    have hL₀_eq : L₀ = B.slopeLine hAP a := by
      symm
      exact hL₀.1.line_eq hL₀.2.1 (hr_eq ▸ hr.1) (B.o_ne_fromCoord_e hAP a)
    have hLeq : L = B.affineLine hAP a b :=
      parallelThrough_unique hAP (B.isLine_slopeLine hAP a) hL (hq_eq ▸ hq.1)
        (hL₀_eq ▸ isParallel_symm hL₀.2.2)
    refine ⟨(a, b), ⟨?_, ?_⟩, ?_⟩
    · symm; rw [← B.fromCoord_mem_affineLine_iff hAP, ← hLeq]; exact refl_left p₁ p₂
    · symm; rw [← B.fromCoord_mem_affineLine_iff hAP, ← hLeq]; exact refl_right p₁ p₂
    · rintro ⟨a', b'⟩ ⟨h1, h2⟩
      have hp1' : p₁ ∈ B.affineLine hAP a' b' :=
        (B.fromCoord_mem_affineLine_iff hAP x₁ a' b' y₁).mpr h1.symm
      have hp2' : p₂ ∈ B.affineLine hAP a' b' :=
        (B.fromCoord_mem_affineLine_iff hAP x₂ a' b' y₂).mpr h2.symm
      have heq' : B.affineLine hAP a' b' = L :=
        ((B.affineLine_spec hAP a' b').1.line_eq hp1' hp2' hp12).symm
      have ha' : a' = a := by
        by_contra hne'
        exact B.not_isParallel_affineLine_of_ne hAP hne' b' b
          (by rw [heq', hLeq]; exact isParallel_refl _)
      subst ha'
      have hb' : b' = b := by
        have hq' : (B.coordChart hAP).symm (B.oDiag hAP, b') ∈ L ∩ line B.o B.w := by
          refine ⟨heq' ▸ (B.affineLine_spec hAP a b').2.1, ?_⟩
          have hspec := (B.fromCoord_spec hAP (B.oDiag hAP, b')).1
          dsimp only [vertLine, oDiag] at hspec
          rwa [parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)] at hspec
        have hqq' := (hAP.existsUnique_inter_of_not_isParallel hL B.isLine_vertAxis hnotv).unique
          hq' hq
        rw [hq_eq] at hqq'
        have h3 := congrArg (B.coordChart hAP) hqq'
        rw [(B.coordChart hAP).apply_symm_apply, (B.coordChart hAP).apply_symm_apply] at h3
        exact (Prod.mk.inj h3).2
      exact Prod.ext rfl hb'

end AffineBase

end AffinePlane

/-! ### §27.2. Ternars and their coordinate planes -/

/-- Definition 27.2.1 (Hall, 1943; Skornyakov, 1951): A ternar `(R, T, 0, 1)`. -/
structure Ternar (R : Type u) where
  T : R → R → R → R
  zero : R
  one : R
  zero_ne_one : zero ≠ one
  t1_zero_right : ∀ x b : R, T x zero b = b
  t1_zero_left : ∀ x b : R, T zero x b = b
  t1_one_right : ∀ x : R, T x one zero = x
  t1_one_left : ∀ x : R, T one x zero = x
  t2 : ∀ a x y : R, ∃! b : R, T x a b = y
  t3 : ∀ a b c d : R, a ≠ c → ∃! x : R, T x a b = T x c d
  t4 : ∀ x₁ y₁ x₂ y₂ : R, x₁ ≠ x₂ → ∃! ab : R × R, T x₁ ab.1 ab.2 = y₁ ∧ T x₂ ab.1 ab.2 = y₂

/-- The ternar `(Δ, T_{uow})` of a based affine plane `(X, B)` (Theorem 27.1.6). -/
noncomputable def AffineBase.toTernar {X : Type u} [Liner X] (hAP : IsAffinePlane X)
    (B : AffineBase X) : Ternar (B.diag hAP) where
  T := B.baseTernarOp hAP
  zero := B.oDiag hAP
  one := B.eDiag hAP
  zero_ne_one := B.oDiag_ne_eDiag hAP
  t1_zero_right x b := ((B.baseTernarOp_axioms hAP).1 x b).1
  t1_zero_left x b := ((B.baseTernarOp_axioms hAP).1 x b).2.1
  t1_one_right x := ((B.baseTernarOp_axioms hAP).1 x (B.oDiag hAP)).2.2.1
  t1_one_left x := ((B.baseTernarOp_axioms hAP).1 x (B.oDiag hAP)).2.2.2
  t2 := (B.baseTernarOp_axioms hAP).2.1
  t3 := (B.baseTernarOp_axioms hAP).2.2.1
  t4 := (B.baseTernarOp_axioms hAP).2.2.2

namespace Ternar

variable {R : Type u} (M : Ternar R)

/-- Proposition 27.2.2: The zero and unit of a ternar are uniquely determined by `T`. -/
theorem zero_one_unique {zero' one' : R}
    (hzr : ∀ x b : R, M.T x zero' b = b)
    (hor : ∀ x : R, M.T x one' zero' = x) :
    zero' = M.zero ∧ one' = M.one := by
  have hz : zero' = M.zero := by
    by_contra hne
    have huniq := M.t3 M.zero M.zero zero' M.zero (Ne.symm hne)
    have h0 : M.T M.zero M.zero M.zero = M.T M.zero zero' M.zero := by
      rw [M.t1_zero_right, hzr]
    have h1 : M.T M.one M.zero M.zero = M.T M.one zero' M.zero := by
      rw [M.t1_zero_right, hzr]
    exact M.zero_ne_one (huniq.unique h0 h1)
  subst hz
  refine ⟨rfl, ?_⟩
  by_contra hne
  have huniq := M.t3 M.one M.zero one' M.zero (Ne.symm hne)
  have h0 : M.T M.zero M.one M.zero = M.T M.zero one' M.zero := by
    rw [M.t1_one_right, hor]
  have h1 : M.T M.one M.one M.zero = M.T M.one one' M.zero := by
    rw [M.t1_one_right, hor]
  exact M.zero_ne_one (huniq.unique h0 h1)

/-- Proposition 27.2.4: For finite `R`, axiom (T4) follows from (T1)–(T3). -/
def ofFinite [Finite R] (T : R → R → R → R) (zero one : R) (h01 : zero ≠ one)
    (ht1_zr : ∀ x b : R, T x zero b = b)
    (ht1_zl : ∀ x b : R, T zero x b = b)
    (ht1_or : ∀ x : R, T x one zero = x)
    (ht1_ol : ∀ x : R, T one x zero = x)
    (ht2 : ∀ a x y : R, ∃! b : R, T x a b = y)
    (ht3 : ∀ a b c d : R, a ≠ c → ∃! x : R, T x a b = T x c d) : Ternar R where
  T := T
  zero := zero
  one := one
  zero_ne_one := h01
  t1_zero_right := ht1_zr
  t1_zero_left := ht1_zl
  t1_one_right := ht1_or
  t1_one_left := ht1_ol
  t2 := ht2
  t3 := ht3
  t4 x₁ y₁ x₂ y₂ hne := by
    let F : R × R → R × R := fun ab => (T x₁ ab.1 ab.2, T x₂ ab.1 ab.2)
    have hF_inj : Function.Injective F := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ heq
      have h1 : T x₁ a b = T x₁ a' b' := (Prod.mk.inj heq).1
      have h2 : T x₂ a b = T x₂ a' b' := (Prod.mk.inj heq).2
      have ha : a = a' := by
        by_contra hac
        exact hne ((ht3 a b a' b' hac).unique h1 h2)
      subst ha
      have hb : b = b' := (ht2 a x₁ (T x₁ a b)).unique rfl h1.symm
      exact Prod.ext rfl hb
    have hF_bij : Function.Bijective F := Finite.injective_iff_bijective.mp hF_inj
    obtain ⟨ab, hab⟩ := hF_bij.2 (y₁, y₂)
    refine ⟨ab, ⟨(Prod.mk.inj hab).1, (Prod.mk.inj hab).2⟩, ?_⟩
    rintro ab' ⟨h1, h2⟩
    exact hF_inj (by dsimp only [F]; rw [h1, h2, ← hab])

end Ternar

/-! ### The coordinate plane of a ternar -/

/-- The point type `R × R` of the coordinate plane of a ternar `M`. -/
def TernarPlane {R : Type u} (_M : Ternar R) : Type u := R × R

namespace TernarPlane

variable {R : Type u} (M : Ternar R)

/-- Vertical line `L_c = {(c, y) : y ∈ R}`. -/
def vertLine (c : R) : Set (TernarPlane M) :=
  {p | p.1 = c}

/-- Non-vertical line `L_{a, b} = {(x, T(x, a, b)) : x ∈ R}`. -/
def nonVertLine (a b : R) : Set (TernarPlane M) :=
  {p | p.2 = M.T p.1 a b}

/-- The family of lines `ℒ` of the coordinate plane of `M`. -/
def lineFamily : Set (Set (TernarPlane M)) :=
  {S | (∃ c : R, S = vertLine M c) ∨ (∃ a b : R, S = nonVertLine M a b)}

lemma lineFamily_hL1 (p q : TernarPlane M) (hpq : p ≠ q) :
    ∃! S : Set (TernarPlane M), S ∈ lineFamily M ∧ p ∈ S ∧ q ∈ S := by
  by_cases hx : p.1 = q.1
  · refine ⟨vertLine M p.1, ⟨Or.inl ⟨p.1, rfl⟩, rfl, hx.symm⟩, ?_⟩
    rintro S ⟨(⟨c, rfl⟩ | ⟨a, b, rfl⟩), hpS, hqS⟩
    · rw [← hpS]
    · exfalso
      have hy : p.2 = q.2 := by
        dsimp only [nonVertLine, Set.mem_ofPred_eq] at hpS hqS
        rw [hpS, hqS, hx]
      exact hpq (Prod.ext hx hy)
  · obtain ⟨⟨a, b⟩, ⟨h1, h2⟩, huniq⟩ := M.t4 p.1 p.2 q.1 q.2 hx
    refine ⟨nonVertLine M a b, ⟨Or.inr ⟨a, b, rfl⟩, h1.symm, h2.symm⟩, ?_⟩
    rintro S ⟨(⟨c, rfl⟩ | ⟨a', b', rfl⟩), hpS, hqS⟩
    · exact absurd (hpS.trans hqS.symm) hx
    · have heq : (a', b') = (a, b) := huniq (a', b') ⟨hpS.symm, hqS.symm⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl

lemma lineFamily_hL2 (S : Set (TernarPlane M)) (hS : S ∈ lineFamily M) :
    ∃ p q : TernarPlane M, p ≠ q ∧ p ∈ S ∧ q ∈ S := by
  rcases hS with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
  · refine ⟨(c, M.zero), (c, M.one), ?_, rfl, rfl⟩
    intro h
    exact M.zero_ne_one (Prod.mk.inj h).2
  · refine ⟨(M.zero, M.T M.zero a b), (M.one, M.T M.one a b), ?_, rfl, rfl⟩
    intro h
    exact M.zero_ne_one (Prod.mk.inj h).1

/-- Liner instance on `TernarPlane M` (Theorem 27.2.5, first part). -/
instance instLinerTernarPlane : Liner (TernarPlane M) :=
  ofLineFamily (lineFamily M) (lineFamily_hL1 M) (lineFamily_hL2 M)

lemma isLine_iff (S : Set (TernarPlane M)) :
    IsLine S ↔ S ∈ lineFamily M :=
  ofLineFamily_isLine_iff (lineFamily M) (lineFamily_hL1 M) (lineFamily_hL2 M) S

lemma isLine_vertLine (c : R) : IsLine (vertLine M c) :=
  (isLine_iff M _).mpr (Or.inl ⟨c, rfl⟩)

lemma isLine_nonVertLine (a b : R) : IsLine (nonVertLine M a b) :=
  (isLine_iff M _).mpr (Or.inr ⟨a, b, rfl⟩)

lemma line_eq_vertLine {c y₁ y₂ : R} (hy : y₁ ≠ y₂) :
    line (X := TernarPlane M) (c, y₁) (c, y₂) = vertLine M c :=
  ofLineFamily_line_eq (lineFamily M) (lineFamily_hL1 M) (lineFamily_hL2 M)
    (Or.inl ⟨c, rfl⟩) rfl rfl (fun h => hy (Prod.mk.inj h).2)

lemma line_eq_nonVertLine {a b x₁ x₂ : R} (hx : x₁ ≠ x₂) :
    line (X := TernarPlane M) (x₁, M.T x₁ a b) (x₂, M.T x₂ a b) = nonVertLine M a b :=
  ofLineFamily_line_eq (lineFamily M) (lineFamily_hL1 M) (lineFamily_hL2 M)
    (Or.inr ⟨a, b, rfl⟩) rfl rfl (fun h => hx (Prod.mk.inj h).1)

/-- The canonical affine base `((1, 0), (0, 0), (0, 1))` in `TernarPlane M`. -/
def canonU : TernarPlane M := (M.one, M.zero)
def canonO : TernarPlane M := (M.zero, M.zero)
def canonW : TernarPlane M := (M.zero, M.one)

lemma flatHull_canonBase_eq_univ (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    flatHull ({canonU M, canonO M, canonW M} : Set (TernarPlane M)) = Set.univ := by
  set F := flatHull ({canonU M, canonO M, canonW M} : Set (TernarPlane M))
  have hF : IsFlat F := isFlat_flatHull _
  have hu : canonU M ∈ F := subset_flatHull _ (by simp)
  have ho : canonO M ∈ F := subset_flatHull _ (by simp)
  have hw : canonW M ∈ F := subset_flatHull _ (by simp)
  have hhoriz : nonVertLine M M.zero M.zero ⊆ F := by
    have hline : line (canonO M) (canonU M) = nonVertLine M M.zero M.zero := by
      have h1 : canonO M = (M.zero, M.T M.zero M.zero M.zero) :=
        Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
      have h2 : canonU M = (M.one, M.T M.one M.zero M.zero) :=
        Prod.ext rfl (M.t1_zero_right M.one M.zero).symm
      rw [h1, h2]
      exact line_eq_nonVertLine M M.zero_ne_one
    rw [← hline]
    exact hF _ ho _ hu
  have hvert : vertLine M M.zero ⊆ F := by
    have hline : line (canonO M) (canonW M) = vertLine M M.zero :=
      line_eq_vertLine M M.zero_ne_one
    rw [← hline]
    exact hF _ ho _ hw
  refine Set.eq_univ_iff_forall.mpr fun p => ?_
  by_cases hx : p.1 = M.zero
  · exact hvert hx
  · by_cases hy : p.2 = M.zero
    · exact hhoriz (hy.trans (M.t1_zero_right p.1 M.zero).symm)
    · obtain ⟨c, hc0, hc1⟩ := h3
      have hex : ∃ x' : R, x' ≠ M.zero ∧ x' ≠ p.1 := by
        by_cases hxc : p.1 = c
        · exact ⟨M.one, M.zero_ne_one.symm, hxc ▸ hc1.symm⟩
        · exact ⟨c, hc0, Ne.symm hxc⟩
      obtain ⟨x', hx'0, hx'x⟩ := hex
      obtain ⟨⟨a, b⟩, ⟨h1, h2⟩, _⟩ := M.t4 p.1 p.2 x' M.zero (Ne.symm hx'x)
      have hu' : ((x', M.zero) : TernarPlane M) ∈ F :=
        hhoriz (M.t1_zero_right x' M.zero).symm
      have hw' : ((M.zero, b) : TernarPlane M) ∈ F := hvert rfl
      have hne' : ((x', M.zero) : TernarPlane M) ≠ (M.zero, b) :=
        fun h => hx'0 (Prod.mk.inj h).1
      have hline : line (X := TernarPlane M) (x', M.zero) (M.zero, b) = nonVertLine M a b :=
        ofLineFamily_line_eq (lineFamily M) (lineFamily_hL1 M) (lineFamily_hL2 M)
          (Or.inr ⟨a, b, rfl⟩) h2.symm (M.t1_zero_left a b).symm hne'
      have hsub : nonVertLine M a b ⊆ F := hline ▸ hF _ hu' _ hw'
      exact hsub h1.symm

/-- Theorem 27.2.5: For every ternar `M` with `R ≠ {0, 1}`, its coordinate plane is a
based affine plane. -/
theorem ternarPlane_isAffinePlane (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    IsAffinePlane (TernarPlane M) ∧ IsTriangle (canonU M) (canonO M) (canonW M) := by
  have hlong : IsLong (TernarPlane M) 3 := by
    intro S hS
    obtain ⟨c, hc0, hc1⟩ := h3
    rw [isLine_iff] at hS
    rcases hS with ⟨d, rfl⟩ | ⟨a, b, rfl⟩
    · have hsub : ({(d, M.zero), (d, M.one), (d, c)} : Set (TernarPlane M)) ⊆ vertLine M d := by
        intro p hp
        rcases hp with rfl | rfl | rfl <;> rfl
      have hmk : #({(d, M.zero), (d, M.one), (d, c)} : Set (TernarPlane M)) = 3 :=
        mk_triple_eq_three
          (fun h => M.zero_ne_one (Prod.mk.inj h).2)
          (fun h => hc0.symm (Prod.mk.inj h).2)
          (fun h => hc1.symm (Prod.mk.inj h).2)
      rw [← hmk]
      exact Cardinal.mk_le_mk_of_subset hsub
    · have hsub : ({(M.zero, M.T M.zero a b), (M.one, M.T M.one a b),
          (c, M.T c a b)} : Set (TernarPlane M)) ⊆ nonVertLine M a b := by
        intro p hp
        rcases hp with rfl | rfl | rfl <;> rfl
      have hmk : #({(M.zero, M.T M.zero a b), (M.one, M.T M.one a b),
          (c, M.T c a b)} : Set (TernarPlane M)) = 3 :=
        mk_triple_eq_three
          (fun h => M.zero_ne_one (Prod.mk.inj h).1)
          (fun h => hc0.symm (Prod.mk.inj h).1)
          (fun h => hc1.symm (Prod.mk.inj h).1)
      rw [← hmk]
      exact Cardinal.mk_le_mk_of_subset hsub
  have hrk_le : rank (Set.univ : Set (TernarPlane M)) ≤ 3 := by
    rw [← flatHull_canonBase_eq_univ M h3, rank_flatHull]
    exact (rank_le_mk _).trans (mk_triple_le_three _ _ _)
  have htwo_lt : (2 : Cardinal.{u}) < rank (Set.univ : Set (TernarPlane M)) := by
    by_contra hle
    push Not at hle
    obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank (Set.univ : Set (TernarPlane M))
    have hnot : ¬ (Set.univ : Set (TernarPlane M)) ⊆ flatHull B := by
      have hB2 : #B ≤ 2 := hBmk.le.trans hle
      by_cases hBne : B.Nonempty
      · obtain ⟨p, hpB⟩ := hBne
        by_cases hsub : B ⊆ {p}
        · have hflat : flatHull B ⊆ {p} := by
            rw [← flatHull_singleton p]
            exact flatHull_mono hsub
          intro hu
          have h1 : canonU M ∈ ({p} : Set (TernarPlane M)) := hflat (hu (Set.mem_univ _))
          have h2 : canonO M ∈ ({p} : Set (TernarPlane M)) := hflat (hu (Set.mem_univ _))
          exact M.zero_ne_one (Prod.mk.inj (h2.trans h1.symm)).1
        · obtain ⟨q, hqB, hqp⟩ := Set.not_subset.mp hsub
          have hBeq : B = {p, q} := by
            ext r
            constructor
            · intro hr
              by_contra hnotpq
              have h3le : (3 : Cardinal.{u}) ≤ #B := by
                rw [← mk_triple_eq_three (Ne.symm hqp)
                  (fun h => hnotpq (Or.inl h.symm)) (fun h => hnotpq (Or.inr h.symm))]
                exact Cardinal.mk_le_mk_of_subset (by
                  intro z hz; rcases hz with rfl | rfl | rfl <;> assumption)
              exact not_lt_of_ge hB2 (lt_of_lt_of_le (by norm_num) h3le)
            · rintro (rfl | rfl) <;> assumption
          have hline : flatHull B = line p q := by rw [hBeq, flatHull_pair]
          have hL : IsLine (line p q) := ⟨p, q, Ne.symm hqp, rfl⟩
          rw [isLine_iff] at hL
          intro hu
          rcases hL with ⟨c, hc⟩ | ⟨a, b, hab⟩
          · have h1 : ((M.zero, M.zero) : TernarPlane M) ∈ vertLine M c := by
              rw [← hc, ← hline]; exact hu (Set.mem_univ _)
            have h2 : ((M.one, M.zero) : TernarPlane M) ∈ vertLine M c := by
              rw [← hc, ← hline]; exact hu (Set.mem_univ _)
            exact M.zero_ne_one (h1.trans h2.symm)
          · have h1 : ((M.zero, M.zero) : TernarPlane M) ∈ nonVertLine M a b := by
              rw [← hab, ← hline]; exact hu (Set.mem_univ _)
            have h2 : ((M.zero, M.one) : TernarPlane M) ∈ nonVertLine M a b := by
              rw [← hab, ← hline]; exact hu (Set.mem_univ _)
            exact M.zero_ne_one (h1.trans h2.symm)
      · rw [Set.not_nonempty_iff_eq_empty] at hBne
        rw [hBne, flatHull_empty]
        intro hu
        exact Set.notMem_empty (canonO M) (hu (Set.mem_univ _))
    exact hnot hBsub
  have hplayfair_plane : IsPlayfair (TernarPlane M) ∧ IsPlaneLiner (TernarPlane M) := by
    rw [isPlayfair_and_isPlaneLiner_iff]
    refine ⟨hlong, htwo_lt, ?_⟩
    intro L hL p hpL
    rw [isLine_iff] at hL
    rcases hL with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
    · refine ⟨vertLine M p.1, ⟨isLine_vertLine M p.1, rfl, ?_⟩, ?_⟩
      · intro q hq
        refine ⟨Set.mem_univ q, ?_⟩
        intro hqc
        exact hpL (hq.symm.trans hqc)
      · rintro Λ ⟨hΛ, hpΛ, hΛsub⟩
        rw [isLine_iff] at hΛ
        rcases hΛ with ⟨c', rfl⟩ | ⟨a, b, rfl⟩
        · rw [hpΛ]
        · exfalso
          have hmem : ((c, M.T c a b) : TernarPlane M) ∈ nonVertLine M a b := rfl
          exact (hΛsub hmem).2 rfl
    · obtain ⟨β, hβ, hβ_uniq⟩ := M.t2 a p.1 p.2
      refine ⟨nonVertLine M a β, ⟨isLine_nonVertLine M a β, hβ.symm, ?_⟩, ?_⟩
      · intro q hq
        refine ⟨Set.mem_univ q, ?_⟩
        intro hqb
        have hβb : β = b := (M.t2 a q.1 q.2).unique hq.symm hqb.symm
        exact hpL (hβb ▸ hβ.symm)
      · rintro Λ ⟨hΛ, hpΛ, hΛsub⟩
        rw [isLine_iff] at hΛ
        rcases hΛ with ⟨c, rfl⟩ | ⟨a', b', rfl⟩
        · exfalso
          have hmem : ((c, M.T c a b) : TernarPlane M) ∈ vertLine M c := rfl
          exact (hΛsub hmem).2 rfl
        · have ha : a' = a := by
            by_contra hne
            obtain ⟨x, hx, _⟩ := M.t3 a' b' a b hne
            have hmem : ((x, M.T x a' b') : TernarPlane M) ∈ nonVertLine M a' b' := rfl
            exact (hΛsub hmem).2 hx
          subst ha
          have hb' : b' = β := hβ_uniq b' hpΛ.symm
          subst hb'
          rfl
  refine ⟨hplayfair_plane, ?_⟩
  change rank ({canonU M, canonO M, canonW M} : Set (TernarPlane M)) = 3
  rw [← rank_flatHull, flatHull_canonBase_eq_univ M h3]
  exact hplayfair_plane.2

end TernarPlane

/-! ### Proposition 27.2.6 -/

/-- Proposition 27.2.6: For every based affine plane `(X, B)`, its coordinate chart is a
liner isomorphism onto the coordinate plane of its ternar `B.toTernar hAP`. -/
noncomputable def AffineBase.coordChartEquiv {X : Type u} [Liner X] (hAP : IsAffinePlane X)
    (B : AffineBase X) : LinerEquiv X (TernarPlane (B.toTernar hAP)) := by
  let e : X ≃ TernarPlane (B.toTernar hAP) := B.coordChart hAP
  have hlines : ∀ S : Set X, IsLine S → IsLine (e '' S) := by
    intro S hS
    rw [TernarPlane.isLine_iff]
    by_cases hv : IsParallel S (line B.o B.w)
    · obtain ⟨p, hpS⟩ := (hS.exists_two_ne).imp (fun _ h => h.1)
      have hSeq : S = B.vertLine hAP p :=
        parallelThrough_unique hAP B.isLine_vertAxis hS hpS hv
      have hSeq' : S = B.vertLine hAP (B.coordX hAP p).1 :=
        hSeq.trans (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP p)).symm
      left
      refine ⟨B.coordX hAP p, ?_⟩
      ext ⟨x, y⟩
      simp only [TernarPlane.vertLine]
      constructor
      · rintro ⟨q, hqS, hqe⟩
        rw [hSeq', B.vertLine_eq_setOf_fst hAP] at hqS
        have h1 : x = B.coordX hAP q := (Prod.mk.inj hqe).1.symm
        exact h1.trans hqS
      · intro hx
        subst hx
        refine ⟨e.symm (B.coordX hAP p, y), ?_, e.apply_symm_apply _⟩
        rw [hSeq']
        exact (B.fromCoord_spec hAP (B.coordX hAP p, y)).1
    · obtain ⟨q, hq, _⟩ := hAP.existsUnique_inter_of_not_isParallel hS B.isLine_vertAxis hv
      have hqX : B.coordX hAP q = B.oDiag hAP := by
        have hmem : B.coordChart hAP q ∈ B.coordChart hAP '' line B.o B.w := ⟨q, hq.2, rfl⟩
        rw [B.coordChart_image_vertAxis hAP] at hmem
        exact hmem
      set b := B.coordY hAP q
      have hq_eq : q = (B.coordChart hAP).symm (B.oDiag hAP, b) := by
        apply (B.coordChart hAP).injective
        rw [(B.coordChart hAP).apply_symm_apply]
        exact Prod.ext hqX rfl
      set L₀ := parallelThrough hAP hS B.o
      have hL₀ := parallelThrough_spec hAP hS B.o
      have hnotv0 : ¬ IsParallel L₀ (B.vertLine hAP (B.eDiag hAP).1) := by
        intro hpar
        have h1 := hAP.isParallel_trans hS hL₀.1 (B.vertLine_spec hAP (B.eDiag hAP).1).1
          (isParallel_symm hL₀.2.2) hpar
        exact hv (hAP.isParallel_trans hS (B.vertLine_spec hAP (B.eDiag hAP).1).1
          B.isLine_vertAxis h1 (B.vertLine_spec hAP (B.eDiag hAP).1).2.2)
      obtain ⟨r, hr, _⟩ := hAP.existsUnique_inter_of_not_isParallel hL₀.1
        (B.vertLine_spec hAP (B.eDiag hAP).1).1 hnotv0
      have hrX : B.coordX hAP r = B.eDiag hAP := by
        rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hr
        exact hr.2
      set a := B.coordY hAP r
      have hr_eq : r = (B.coordChart hAP).symm (B.eDiag hAP, a) := by
        apply (B.coordChart hAP).injective
        rw [(B.coordChart hAP).apply_symm_apply]
        exact Prod.ext hrX rfl
      have hL₀_eq : L₀ = B.slopeLine hAP a := by
        symm
        exact hL₀.1.line_eq hL₀.2.1 (hr_eq ▸ hr.1) (B.o_ne_fromCoord_e hAP a)
      have hSeq : S = B.affineLine hAP a b :=
        parallelThrough_unique hAP (B.isLine_slopeLine hAP a) hS (hq_eq ▸ hq.1)
          (hL₀_eq ▸ isParallel_symm hL₀.2.2)
      right
      refine ⟨a, b, ?_⟩
      ext ⟨x, y⟩
      simp only [TernarPlane.nonVertLine]
      constructor
      · rintro ⟨p, hpS, hpe⟩
        rw [hSeq, B.mem_affineLine_iff hAP] at hpS
        rcases Prod.mk.inj hpe with ⟨rfl, rfl⟩
        exact hpS
      · intro hy
        refine ⟨e.symm (x, y), ?_, e.apply_symm_apply _⟩
        rw [hSeq]
        exact (B.fromCoord_mem_affineLine_iff hAP x a b y).mpr hy
  have hmap := ((isFlatFun_tfae_of_bijective e.bijective).out 3 2).mp hlines
  exact { e with map_L_iff := hmap _ _ _ }

end Liner
