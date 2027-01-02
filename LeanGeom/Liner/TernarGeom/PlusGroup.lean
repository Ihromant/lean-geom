import LeanGeom.Liner.TernarGeom.PlusGeom
import LeanGeom.Liner.ParallelProjections

/-!
# Group Properties of the Plus Operation (Chapter 35, §35.2)

Interplay between algebraic properties of the plus loop `(Δ, +)` of a based affine plane `(X, B)`
and the subset `Sym_Π^#[Δ; h, v]` of `Sym_Π^#(Δ)` (Theorem 35.2.1).
-/

namespace Liner

open scoped Pointwise

section PlusGroup

variable {X : Type u} [Liner X]

/-- Horizontal direction `h = (line o u)_∥` of an affine base in an affine plane. -/
noncomputable def AffineBase.horizDir (hAP : IsAffinePlane X) (B : AffineBase X) : Boundary X :=
  Boundary.ofSpreading
    ((isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner).isSpreadingLine
      B.isLine_horizAxis)

/-- Vertical direction `v = (line o w)_∥` of an affine base in an affine plane. -/
noncomputable def AffineBase.vertDir (hAP : IsAffinePlane X) (B : AffineBase X) : Boundary X :=
  Boundary.ofSpreading
    ((isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner).isSpreadingLine
      B.isLine_vertAxis)

lemma AffineBase.diag_not_mem_horizDir (hAP : IsAffinePlane X) (B : AffineBase X) :
    B.diag hAP ∉ (B.horizDir hAP).1 := by
  intro hm
  have hpar : IsParallel (B.diag hAP) (line B.o B.u) := by
    have hmem : line B.o B.u ∈ (B.horizDir hAP).1 := Boundary.mem_ofSpreading _
    rw [← (B.horizDir hAP).parallelClass_eq hmem] at hm
    exact hm.2
  exact B.not_isParallel_diag_horizAxis hAP hpar

lemma AffineBase.diag_not_mem_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :
    B.diag hAP ∉ (B.vertDir hAP).1 := by
  intro hm
  have hpar : IsParallel (B.diag hAP) (line B.o B.w) := by
    have hmem : line B.o B.w ∈ (B.vertDir hAP).1 := Boundary.mem_ofSpreading _
    rw [← (B.vertDir hAP).parallelClass_eq hmem] at hm
    exact hm.2
  exact B.not_isParallel_diag_vertAxis hAP hpar

lemma AffineBase.horizDir_ne_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :
    B.horizDir hAP ≠ B.vertDir hAP := by
  intro heq
  have hu : line B.o B.u ∈ (B.horizDir hAP).1 := Boundary.mem_ofSpreading _
  have hw : line B.o B.w ∈ (B.vertDir hAP).1 := Boundary.mem_ofSpreading _
  rw [heq, ← (B.vertDir hAP).parallelClass_eq hw] at hu
  exact B.not_isParallel_horizAxis_vertAxis hu.2

lemma AffineBase.dirLine_horizDir (hAP : IsAffinePlane X) (B : AffineBase X) (p : X) :
    dirLine p (B.horizDir hAP) = B.horizLine hAP p := by
  have hsp := B.horizLine_spec hAP p
  have hmem : B.horizLine hAP p ∈ (B.horizDir hAP).1 := by
    have hu : line B.o B.u ∈ (B.horizDir hAP).1 := Boundary.mem_ofSpreading _
    rw [← (B.horizDir hAP).parallelClass_eq hu]
    exact ⟨hsp.1, hsp.2.2⟩
  exact dirLine_eq_of_mem hmem hsp.2.1

lemma AffineBase.dirLine_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) (p : X) :
    dirLine p (B.vertDir hAP) = B.vertLine hAP p := by
  have hsp := B.vertLine_spec hAP p
  have hmem : B.vertLine hAP p ∈ (B.vertDir hAP).1 := by
    have hw : line B.o B.w ∈ (B.vertDir hAP).1 := Boundary.mem_ofSpreading _
    rw [← (B.vertDir hAP).parallelClass_eq hw]
    exact ⟨hsp.1, hsp.2.2⟩
  exact dirLine_eq_of_mem hmem hsp.2.1

/-- Quasigroup witness for the plus operation of a based affine plane's ternar. -/
lemma AffineBase.plus_isQuasigroupOp (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsQuasigroupOp (B.toTernar hAP).plus :=
  fun a b => ⟨(B.toTernar hAP).operations_properties.1.2.2 a b,
    (B.toTernar hAP).operations_properties.1.2.1 a b⟩

/-- Right shift `R_a : x ↦ x + a` as a permutation of `Δ`. -/
noncomputable def AffineBase.plusRightShift (hAP : IsAffinePlane X) (B : AffineBase X)
    (a : B.diag hAP) : Equiv.Perm (B.diag hAP) :=
  rightShiftEquiv (B.plus_isQuasigroupOp hAP) a

@[simp]
lemma AffineBase.plusRightShift_apply (hAP : IsAffinePlane X) (B : AffineBase X)
    (a x : B.diag hAP) :
    B.plusRightShift hAP a x = (B.toTernar hAP).plus x a := rfl

private lemma not_mem_dir_of_mem_parallelClass {L D : Set X}
    (hL : IsLine L) (hD : D ∈ parallelClass L) {d : Boundary X} (hdL : L ∉ d.1) :
    D ∉ d.1 := by
  intro hDd
  have hEq : parallelClass D = d.1 := d.parallelClass_eq hDd
  have hLD : L ∈ parallelClass D := ⟨hL, isParallel_symm hD.2⟩
  exact hdL (hEq ▸ hLD)

/-- **Theorem 35.2.1 (1)**: For every `a ∈ Δ`, `R_a = h_{Δ, D} ∘ v_{D, Δ}` where `D ∈ Δ_∥`
contains the point `(o, a) ∈ dirLine o v ∩ dirLine a h`. -/
theorem plusRightShift_eq_dirProj (hAP : IsAffinePlane X) (B : AffineBase X) (a : B.diag hAP) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let D := parallelThrough hAP (B.isLine_diag hAP) ((B.coordChart hAP).symm (B.oDiag hAP, a))
    let hD : D ∈ parallelClass (B.diag hAP) :=
      ⟨(parallelThrough_spec hAP (B.isLine_diag hAP) _).1,
       (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.2⟩
    let hDh : D ∉ (B.horizDir hAP).1 :=
      not_mem_dir_of_mem_parallelClass (B.isLine_diag hAP) hD (B.diag_not_mem_horizDir hAP)
    let hDv : D ∉ (B.vertDir hAP).1 :=
      not_mem_dir_of_mem_parallelClass (B.isLine_diag hAP) hD (B.diag_not_mem_vertDir hAP)
    B.plusRightShift hAP a =
      (dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hD.1
        (B.diag_not_mem_vertDir hAP) hDv).trans
      (dirProjEquiv hAffSp hAP.isPlaneLiner hD.1 (B.isLine_diag hAP)
        hDh (B.diag_not_mem_horizDir hAP)) := by
  intro hAffSp D hD hDh hDv
  ext x
  simp only [Equiv.trans_apply, AffineBase.plusRightShift_apply]
  set y := dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hD.1
    (B.diag_not_mem_vertDir hAP) hDv x
  set z := dirProjEquiv hAffSp hAP.isPlaneLiner hD.1 (B.isLine_diag hAP)
    hDh (B.diag_not_mem_horizDir hAP) y
  have hy_v : dirLine x.1 (B.vertDir hAP) = dirLine y.1 (B.vertDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hD.1
      (B.diag_not_mem_vertDir hAP) hDv x
  have hz_h : dirLine y.1 (B.horizDir hAP) = dirLine z.1 (B.horizDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner hD.1 (B.isLine_diag hAP)
      hDh (B.diag_not_mem_horizDir hAP) y
  rw [B.dirLine_vertDir hAP, B.dirLine_vertDir hAP] at hy_v
  rw [B.dirLine_horizDir hAP, B.dirLine_horizDir hAP] at hz_h
  have hcx : B.coordX hAP y.1 = x := by
    rw [B.coordX_eq_iff, ← hy_v]
    exact (B.vertLine_spec hAP x.1).2.1
  have hcy : B.coordY hAP y.1 = z := by
    rw [B.coordY_eq_iff, hz_h]
    exact (B.horizLine_spec hAP z.1).2.1
  have hy_pt : y.1 = (B.coordChart hAP).symm (x, z) := by
    have hc : B.coordChart hAP y.1 = (x, z) := Prod.ext hcx hcy
    rw [← hc, Equiv.symm_apply_apply]
  have hpar_eq : parallelThrough hAP (B.isLine_diag hAP) ((B.coordChart hAP).symm (x, z)) = D := by
    rw [← hy_pt]
    exact (parallelThrough_unique hAP (B.isLine_diag hAP) hD.1 y.2 hD.2).symm
  have hsub : IsSubparallel
      (line ((B.coordChart hAP).symm (x, z)) ((B.coordChart hAP).symm (B.oDiag hAP, a)))
      (B.diag hAP) := by
    rw [isSubparallel_line_diag_iff]
    exact hpar_eq
  exact congrArg Subtype.val ((plus_eq_iff_isSubparallel hAP B x a z).mpr hsub)

/-- **Theorem 35.2.1 (2)**: For every `L ∈ Δ_∥`, `h_{Δ, L} ∘ v_{L, Δ} = R_a` where
`a = (h_{Δ, L} ∘ v_{L, Δ})(o)`. -/
theorem dirProj_eq_plusRightShift (hAP : IsAffinePlane X) (B : AffineBase X)
    {L : Set X} (hL : L ∈ parallelClass (B.diag hAP)) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let hLh : L ∉ (B.horizDir hAP).1 :=
      not_mem_dir_of_mem_parallelClass (B.isLine_diag hAP) hL (B.diag_not_mem_horizDir hAP)
    let hLv : L ∉ (B.vertDir hAP).1 :=
      not_mem_dir_of_mem_parallelClass (B.isLine_diag hAP) hL (B.diag_not_mem_vertDir hAP)
    let T := (dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hL.1
        (B.diag_not_mem_vertDir hAP) hLv).trans
      (dirProjEquiv hAffSp hAP.isPlaneLiner hL.1 (B.isLine_diag hAP)
        hLh (B.diag_not_mem_horizDir hAP))
    T = B.plusRightShift hAP (T (B.oDiag hAP)) := by
  intro hAffSp hLh hLv T
  set a := T (B.oDiag hAP)
  set y₀ := dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hL.1
    (B.diag_not_mem_vertDir hAP) hLv (B.oDiag hAP)
  have hy₀_v : dirLine (B.oDiag hAP).1 (B.vertDir hAP) = dirLine y₀.1 (B.vertDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hL.1
      (B.diag_not_mem_vertDir hAP) hLv (B.oDiag hAP)
  have ha_h : dirLine y₀.1 (B.horizDir hAP) = dirLine a.1 (B.horizDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner hL.1 (B.isLine_diag hAP)
      hLh (B.diag_not_mem_horizDir hAP) y₀
  rw [B.dirLine_vertDir hAP, B.dirLine_vertDir hAP] at hy₀_v
  rw [B.dirLine_horizDir hAP, B.dirLine_horizDir hAP] at ha_h
  have hcx : B.coordX hAP y₀.1 = B.oDiag hAP := by
    rw [B.coordX_eq_iff, ← hy₀_v]
    exact (B.vertLine_spec hAP (B.oDiag hAP).1).2.1
  have hcy : B.coordY hAP y₀.1 = a := by
    rw [B.coordY_eq_iff, ha_h]
    exact (B.horizLine_spec hAP a.1).2.1
  have hy₀_pt : y₀.1 = (B.coordChart hAP).symm (B.oDiag hAP, a) := by
    have hc : B.coordChart hAP y₀.1 = (B.oDiag hAP, a) := Prod.ext hcx hcy
    rw [← hc, Equiv.symm_apply_apply]
  have hL_eq : L = parallelThrough hAP (B.isLine_diag hAP)
      ((B.coordChart hAP).symm (B.oDiag hAP, a)) := by
    rw [← hy₀_pt]
    exact parallelThrough_unique hAP (B.isLine_diag hAP) hL.1 y₀.2 hL.2
  ext x
  simp only [T, Equiv.trans_apply, AffineBase.plusRightShift_apply]
  set y := dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hL.1
    (B.diag_not_mem_vertDir hAP) hLv x
  set z := dirProjEquiv hAffSp hAP.isPlaneLiner hL.1 (B.isLine_diag hAP)
    hLh (B.diag_not_mem_horizDir hAP) y
  have hy_v : dirLine x.1 (B.vertDir hAP) = dirLine y.1 (B.vertDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (B.isLine_diag hAP) hL.1
      (B.diag_not_mem_vertDir hAP) hLv x
  have hz_h : dirLine y.1 (B.horizDir hAP) = dirLine z.1 (B.horizDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner hL.1 (B.isLine_diag hAP)
      hLh (B.diag_not_mem_horizDir hAP) y
  rw [B.dirLine_vertDir hAP, B.dirLine_vertDir hAP] at hy_v
  rw [B.dirLine_horizDir hAP, B.dirLine_horizDir hAP] at hz_h
  have hcx' : B.coordX hAP y.1 = x := by
    rw [B.coordX_eq_iff, ← hy_v]
    exact (B.vertLine_spec hAP x.1).2.1
  have hcy' : B.coordY hAP y.1 = z := by
    rw [B.coordY_eq_iff, hz_h]
    exact (B.horizLine_spec hAP z.1).2.1
  have hy_pt : y.1 = (B.coordChart hAP).symm (x, z) := by
    have hc : B.coordChart hAP y.1 = (x, z) := Prod.ext hcx' hcy'
    rw [← hc, Equiv.symm_apply_apply]
  have hsub : IsSubparallel
      (line ((B.coordChart hAP).symm (x, z)) ((B.coordChart hAP).symm (B.oDiag hAP, a)))
      (B.diag hAP) := by
    rw [isSubparallel_line_diag_iff, ← hy_pt, ← hL_eq]
    exact (parallelThrough_unique hAP (B.isLine_diag hAP) hL.1 y.2 hL.2).symm
  exact congrArg Subtype.val ((plus_eq_iff_isSubparallel hAP B x a z).mpr hsub).symm

/-- **Theorem 35.2.1 (3)**: `Sym_Π^#[Δ; h, v] = {R_a : a ∈ Δ}`. -/
theorem symSharpUV_eq_range_plusRightShift (hAP : IsAffinePlane X) (B : AffineBase X) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    symSharpUV hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
      (B.diag_not_mem_horizDir hAP) (B.diag_not_mem_vertDir hAP) =
    Set.range (B.plusRightShift hAP) := by
  intro hAffSp
  ext T
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨_, (dirProj_eq_plusRightShift hAP B hL).symm⟩
  · rintro ⟨a, rfl⟩
    set D := parallelThrough hAP (B.isLine_diag hAP) ((B.coordChart hAP).symm (B.oDiag hAP, a))
    have hD : D ∈ parallelClass (B.diag hAP) :=
      ⟨(parallelThrough_spec hAP (B.isLine_diag hAP) _).1,
       (parallelThrough_spec hAP (B.isLine_diag hAP) _).2.2⟩
    exact ⟨D, hD, plusRightShift_eq_dirProj hAP B a⟩

/-- **Theorem 35.2.1 (4)**: `(Δ, +)` is right-inversive iff
`Sym_Π^#[Δ; h, v] = Sym_Π^#[Δ; h, v]⁻¹` (which equals `Sym_Π^#[Δ; v, h]`). -/
theorem plus_isRightInversive_iff_symSharpUV_inv (hAP : IsAffinePlane X) (B : AffineBase X) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let S := symSharpUV hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
      (B.diag_not_mem_horizDir hAP) (B.diag_not_mem_vertDir hAP)
    IsRightInversiveOp (B.toTernar hAP).plus ↔ S = S⁻¹ := by
  intro hAffSp S
  have hS : S = Set.range (B.plusRightShift hAP) := symSharpUV_eq_range_plusRightShift hAP B
  rw [isRightInversiveOp_iff_rightShiftEquiv_symm (B.plus_isQuasigroupOp hAP)]
  change (∀ a : B.diag hAP, ∃ b : B.diag hAP,
    (B.plusRightShift hAP a)⁻¹ = B.plusRightShift hAP b) ↔ S = S⁻¹
  constructor
  · intro h
    rw [hS]
    ext f
    simp only [Set.mem_inv, Set.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨b, hb⟩ := h a
      exact ⟨b, hb.symm⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h a
      exact ⟨b, by rw [← hb, ha, inv_inv]⟩
  · intro heq a
    have hmem : (B.plusRightShift hAP a)⁻¹ ∈ S := by
      rw [heq, Set.mem_inv, inv_inv, hS]
      exact ⟨a, rfl⟩
    rw [hS] at hmem
    obtain ⟨b, hb⟩ := hmem
    exact ⟨b, hb.symm⟩

/-- **Theorem 35.2.1 (5)**: Associativity of `(Δ, +)` is equivalent to `Sym_Π^#[Δ; h, v]` being a
subgroup of `Sym_Π^#(Δ)`, and to `a ↦ R_a⁻¹` being an isomorphism `(Δ, +) → Sym_Π^#[Δ; h, v]`. -/
theorem plus_isAssoc_tfae_symSharpUV (hAP : IsAffinePlane X) (B : AffineBase X) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let S := symSharpUV hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
      (B.diag_not_mem_horizDir hAP) (B.diag_not_mem_vertDir hAP)
    List.TFAE [
      IsAssocOp (B.toTernar hAP).plus,
      ∃ H : Subgroup (Equiv.Perm (B.diag hAP)), (H : Set (Equiv.Perm (B.diag hAP))) = S,
      (∃ H : Subgroup (Equiv.Perm (B.diag hAP)), (H : Set (Equiv.Perm (B.diag hAP))) = S) ∧
        ∀ a b : B.diag hAP,
          (B.plusRightShift hAP ((B.toTernar hAP).plus a b))⁻¹ =
            (B.plusRightShift hAP a)⁻¹ * (B.plusRightShift hAP b)⁻¹
    ] := by
  intro hAffSp S
  have hS : S = Set.range (B.plusRightShift hAP) := symSharpUV_eq_range_plusRightShift hAP B
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  tfae_have 1 → 3 := by
    intro hassoc
    have hmul : ∀ a b : B.diag hAP,
        B.plusRightShift hAP b * B.plusRightShift hAP a =
          B.plusRightShift hAP ((B.toTernar hAP).plus a b) := by
      intro a b
      ext x
      simp only [Equiv.Perm.mul_apply, AffineBase.plusRightShift_apply]
      exact congrArg Subtype.val (hassoc x a b)
    have hhom : ∀ a b : B.diag hAP,
        (B.plusRightShift hAP ((B.toTernar hAP).plus a b))⁻¹ =
          (B.plusRightShift hAP a)⁻¹ * (B.plusRightShift hAP b)⁻¹ := by
      intro a b
      rw [← hmul a b, mul_inv_rev]
    have hri : IsRightInversiveOp (B.toTernar hAP).plus := by
      intro a
      obtain ⟨b, hab, _⟩ := hloop.2.2 a (B.oDiag hAP)
      refine ⟨b, fun x => ?_⟩
      rw [hassoc x a b, hab, (hloop.1 x).2]
    have hinv : S = S⁻¹ := (plus_isRightInversive_iff_symSharpUV_inv hAP B).mp hri
    refine ⟨⟨{
      carrier := S
      one_mem' := by
        rw [hS]
        refine ⟨B.oDiag hAP, ?_⟩
        ext x
        simp only [AffineBase.plusRightShift_apply, Equiv.Perm.one_apply]
        exact congrArg Subtype.val (hloop.1 x).2
      mul_mem' := by
        intro f g hf hg
        rw [hS] at hf hg ⊢
        obtain ⟨b, rfl⟩ := hf
        obtain ⟨a, rfl⟩ := hg
        exact ⟨(B.toTernar hAP).plus a b, (hmul a b).symm⟩
      inv_mem' := by
        intro f hf
        rw [hinv, Set.mem_inv, inv_inv]
        exact hf
    }, rfl⟩, hhom⟩
  tfae_have 3 → 2 := And.left
  tfae_have 2 → 1 := by
    rintro ⟨H, hH⟩ x a b
    have ha : B.plusRightShift hAP a ∈ H := by
      change B.plusRightShift hAP a ∈ (H : Set _)
      rw [hH, hS]; exact ⟨a, rfl⟩
    have hb : B.plusRightShift hAP b ∈ H := by
      change B.plusRightShift hAP b ∈ (H : Set _)
      rw [hH, hS]; exact ⟨b, rfl⟩
    have hba : B.plusRightShift hAP b * B.plusRightShift hAP a ∈ (H : Set _) :=
      H.mul_mem hb ha
    rw [hH, hS] at hba
    obtain ⟨c, hc⟩ := hba
    have hceq : ∀ y : B.diag hAP,
        (B.toTernar hAP).plus y c = (B.toTernar hAP).plus ((B.toTernar hAP).plus y a) b := by
      intro y
      have h := Equiv.congr_fun hc y
      simpa only [Equiv.Perm.mul_apply, AffineBase.plusRightShift_apply] using h
    have hc_val : c = (B.toTernar hAP).plus a b := by
      have h0 := hceq (B.oDiag hAP)
      rw [(hloop.1 c).1, (hloop.1 a).1] at h0
      exact h0
    rw [← hc_val]
    exact (hceq x).symm
  tfae_finish

end PlusGroup

end Liner
