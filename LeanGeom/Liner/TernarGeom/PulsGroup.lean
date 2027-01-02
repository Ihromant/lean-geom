import LeanGeom.Liner.TernarGeom.PlusGroup
import LeanGeom.Liner.TernarGeom.PulsGeom

/-!
# Group Properties of the Puls Operation (Chapter 35, §35.4)

Interplay between algebraic properties of the puls loop `(Δ, ♡)` of a based affine plane `(X, B)`
and the subsets `Sym_Π^#[U; h, V]` and `Sym[Δ; U, h, V]` (Theorem 35.4.1).
-/

namespace Liner

open scoped Pointwise

section PulsGroup

variable {X : Type u} [Liner X]

/-- Quasigroup witness for the puls operation of a based affine plane's ternar. -/
lemma AffineBase.puls_isQuasigroupOp (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsQuasigroupOp (B.toTernar hAP).puls :=
  fun a b => ⟨(B.toTernar hAP).operations_properties.2.1.2.2 a b,
    (B.toTernar hAP).operations_properties.2.1.2.1 a b⟩

/-- Left shift `L_a : x ↦ a ♡ x` as a permutation of `Δ`. -/
noncomputable def AffineBase.pulsLeftShift (hAP : IsAffinePlane X) (B : AffineBase X)
    (a : B.diag hAP) : Equiv.Perm (B.diag hAP) :=
  leftShiftEquiv (B.puls_isQuasigroupOp hAP) a

@[simp]
lemma AffineBase.pulsLeftShift_apply (hAP : IsAffinePlane X) (B : AffineBase X)
    (a x : B.diag hAP) :
    B.pulsLeftShift hAP a x = (B.toTernar hAP).puls a x := rfl

/-- The vertical line `V = line o w` belongs to `v`. -/
lemma AffineBase.vertAxis_mem_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :
    line B.o B.w ∈ (B.vertDir hAP).1 :=
  Boundary.mem_ofSpreading _

/-- The vertical line `U = vertLine e` belongs to `v`. -/
lemma AffineBase.vertLine_e_mem_vertDir (hAP : IsAffinePlane X) (B : AffineBase X) :
    B.vertLine hAP (B.eDiag hAP).1 ∈ (B.vertDir hAP).1 := by
  have hsp := B.vertLine_spec hAP (B.eDiag hAP).1
  have hw := B.vertAxis_mem_vertDir hAP
  rw [← (B.vertDir hAP).parallelClass_eq hw]
  exact ⟨hsp.1, hsp.2.2⟩

/-- Direction of the slope line `line o (e, a)`. -/
noncomputable def AffineBase.slopeDir (hAP : IsAffinePlane X) (B : AffineBase X)
    (a : B.diag hAP) : Boundary X :=
  Boundary.ofSpreading
    ((isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner).isSpreadingLine
      (B.isLine_slopeLine hAP a))

lemma AffineBase.slopeDir_ne_vertDir (hAP : IsAffinePlane X) (B : AffineBase X)
    (a : B.diag hAP) : B.slopeDir hAP a ≠ B.vertDir hAP := by
  intro heq
  have hs : B.slopeLine hAP a ∈ (B.slopeDir hAP a).1 := Boundary.mem_ofSpreading _
  have hw : line B.o B.w ∈ (B.vertDir hAP).1 := B.vertAxis_mem_vertDir hAP
  rw [heq, ← (B.vertDir hAP).parallelClass_eq hw] at hs
  exact B.not_isParallel_slopeLine_vertAxis hAP a hs.2

private lemma not_mem_of_ne_vertDir (hAP : IsAffinePlane X) (B : AffineBase X)
    {L : Set X} (hLv : L ∈ (B.vertDir hAP).1) {d : Boundary X} (hd : d ≠ B.vertDir hAP) :
    L ∉ d.1 :=
  fun hm => hd (Boundary.eq_of_mem_mem hm hLv)

/-- **Theorem 35.4.1 (1)**: For every `a ∈ Δ`, `L_a = h_{Δ, U} ∘ α_{U, V} ∘ h_{V, Δ}` where
`α = (line o (e, a))_∥`. -/
theorem pulsLeftShift_eq_dirProj (hAP : IsAffinePlane X) (B : AffineBase X) (a : B.diag hAP) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let hV := B.vertAxis_mem_vertDir hAP
    let hU := B.vertLine_e_mem_vertDir hAP
    let hVh := not_mem_of_ne_vertDir hAP B hV (B.horizDir_ne_vertDir hAP)
    let hUh := not_mem_of_ne_vertDir hAP B hU (B.horizDir_ne_vertDir hAP)
    let hVd := not_mem_of_ne_vertDir hAP B hV (B.slopeDir_ne_vertDir hAP a)
    let hUd := not_mem_of_ne_vertDir hAP B hU (B.slopeDir_ne_vertDir hAP a)
    B.pulsLeftShift hAP a =
      ((dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
          (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh).trans
        (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
          (boundary_isLine_of_mem hU) hVd hUd)).trans
        (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)
          (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP)) := by
  intro hAffSp hV hU hVh hUh hVd hUd
  ext x
  simp only [Equiv.trans_apply, AffineBase.pulsLeftShift_apply]
  set p := dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
    (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh x
  set q := dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
    (boundary_isLine_of_mem hU) hVd hUd p
  set z := dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)
    (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP) q
  have hp_h : dirLine x.1 (B.horizDir hAP) = dirLine p.1 (B.horizDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
      (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh x
  have hq_d : dirLine p.1 (B.slopeDir hAP a) = dirLine q.1 (B.slopeDir hAP a) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
      (boundary_isLine_of_mem hU) hVd hUd p
  have hz_h : dirLine q.1 (B.horizDir hAP) = dirLine z.1 (B.horizDir hAP) :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)
      (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP) q
  rw [B.dirLine_horizDir hAP, B.dirLine_horizDir hAP] at hp_h hz_h
  have hp_x : B.coordX hAP p.1 = B.oDiag hAP := by
    have hvo : B.vertLine hAP B.o = line B.o B.w :=
      parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
    have hp_v : p.1 ∈ B.vertLine hAP B.o := hvo.symm ▸ p.2
    rw [B.coordX_eq_iff, B.vertLine_eq_of_mem hAP hp_v, hvo]
    exact refl_left B.o B.w
  have hp_y : B.coordY hAP p.1 = x := by
    rw [B.coordY_eq_iff, ← hp_h]
    exact (B.horizLine_spec hAP x.1).2.1
  have hp_pt : p.1 = (B.coordChart hAP).symm (B.oDiag hAP, x) := by
    have hc : B.coordChart hAP p.1 = (B.oDiag hAP, x) := Prod.ext hp_x hp_y
    rw [← hc, Equiv.symm_apply_apply]
  have hq_x : B.coordX hAP q.1 = B.eDiag hAP := by
    rw [B.coordX_eq_iff, B.vertLine_eq_of_mem hAP q.2]
    exact (B.vertLine_spec hAP (B.eDiag hAP).1).2.1
  have hq_y : B.coordY hAP q.1 = z := by
    rw [B.coordY_eq_iff, hz_h]
    exact (B.horizLine_spec hAP z.1).2.1
  have hq_pt : q.1 = (B.coordChart hAP).symm (B.eDiag hAP, z) := by
    have hc : B.coordChart hAP q.1 = (B.eDiag hAP, z) := Prod.ext hq_x hq_y
    rw [← hc, Equiv.symm_apply_apply]
  have haff := B.affineLine_spec hAP a x
  have haff_mem : B.affineLine hAP a x ∈ (B.slopeDir hAP a).1 := by
    have hs : B.slopeLine hAP a ∈ (B.slopeDir hAP a).1 := Boundary.mem_ofSpreading _
    rw [← (B.slopeDir hAP a).parallelClass_eq hs]
    exact ⟨haff.1, haff.2.2⟩
  have hdir_eq : dirLine p.1 (B.slopeDir hAP a) = B.affineLine hAP a x :=
    dirLine_eq_of_mem haff_mem (hp_pt ▸ haff.2.1)
  have hq_mem : (B.coordChart hAP).symm (B.eDiag hAP, z) ∈ B.affineLine hAP a x := by
    rw [← hq_pt, ← hdir_eq, hq_d]
    exact mem_dirLine q.1 (B.slopeDir hAP a)
  exact congrArg Subtype.val
    ((B.fromCoord_mem_affineLine_iff hAP (B.eDiag hAP) a x z).mp hq_mem).symm

/-- **Theorem 35.4.1 (2)**: For every direction `d ≠ v`, `h_{Δ, U} ∘ d_{U, V} ∘ h_{V, Δ} = L_a`
where `a = (h_{Δ, U} ∘ d_{U, V})(o)`. -/
theorem dirProj_eq_pulsLeftShift (hAP : IsAffinePlane X) (B : AffineBase X)
    {d : Boundary X} (hd : d ≠ B.vertDir hAP) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let hV := B.vertAxis_mem_vertDir hAP
    let hU := B.vertLine_e_mem_vertDir hAP
    let hVh := not_mem_of_ne_vertDir hAP B hV (B.horizDir_ne_vertDir hAP)
    let hUh := not_mem_of_ne_vertDir hAP B hU (B.horizDir_ne_vertDir hAP)
    let hVd := not_mem_of_ne_vertDir hAP B hV hd
    let hUd := not_mem_of_ne_vertDir hAP B hU hd
    let T := ((dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
        (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh).trans
      (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
        (boundary_isLine_of_mem hU) hVd hUd)).trans
      (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)
        (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP))
    T = B.pulsLeftShift hAP (T (B.oDiag hAP)) := by
  intro hAffSp hV hU hVh hUh hVd hUd T
  set a := T (B.oDiag hAP)
  set oV : (line B.o B.w : Set X) := ⟨B.o, refl_left B.o B.w⟩
  have hp0 : dirProjEquiv hAffSp hAP.isPlaneLiner (B.isLine_diag hAP)
      (boundary_isLine_of_mem hV) (B.diag_not_mem_horizDir hAP) hVh (B.oDiag hAP) = oV := by
    rw [dirProjEquiv_eq_iff]
    rfl
  set α := dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
    (boundary_isLine_of_mem hU) hVd hUd oV
  have hα_d : dirLine B.o d = dirLine α.1 d :=
    dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
      (boundary_isLine_of_mem hU) hVd hUd oV
  have ha_eq : a = dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)
      (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP) α := by
    simp only [a, T, Equiv.trans_apply, hp0, α]
  have ha_h : dirLine α.1 (B.horizDir hAP) = dirLine a.1 (B.horizDir hAP) := by
    rw [ha_eq]
    exact dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU)
      (B.isLine_diag hAP) hUh (B.diag_not_mem_horizDir hAP) α
  rw [B.dirLine_horizDir hAP, B.dirLine_horizDir hAP] at ha_h
  have hα_x : B.coordX hAP α.1 = B.eDiag hAP := by
    rw [B.coordX_eq_iff, B.vertLine_eq_of_mem hAP α.2]
    exact (B.vertLine_spec hAP (B.eDiag hAP).1).2.1
  have hα_y : B.coordY hAP α.1 = a := by
    rw [B.coordY_eq_iff, ha_h]
    exact (B.horizLine_spec hAP a.1).2.1
  have hα_pt : α.1 = (B.coordChart hAP).symm (B.eDiag hAP, a) := by
    have hc : B.coordChart hAP α.1 = (B.eDiag hAP, a) := Prod.ext hα_x hα_y
    rw [← hc, Equiv.symm_apply_apply]
  have hslope_eq : dirLine B.o d = B.slopeLine hAP a := by
    have hα_mem : α.1 ∈ dirLine B.o d := hα_d ▸ mem_dirLine α.1 d
    rw [hα_pt] at hα_mem
    exact ((dirLine_isLine B.o d).line_eq (mem_dirLine B.o d) hα_mem
      (B.o_ne_fromCoord_e hAP a)).symm
  have hd_eq : d = B.slopeDir hAP a :=
    Boundary.eq_of_mem_mem (hslope_eq ▸ dirLine_mem B.o d) (Boundary.mem_ofSpreading _)
  rw [pulsLeftShift_eq_dirProj hAP B a]
  ext x
  simp only [T, Equiv.trans_apply]
  congr 2
  rw [dirProjEquiv_eq_iff, hd_eq]
  exact dirProjEquiv_dirLine hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hV)
    (boundary_isLine_of_mem hU)
    (not_mem_of_ne_vertDir hAP B hV (B.slopeDir_ne_vertDir hAP a))
    (not_mem_of_ne_vertDir hAP B hU (B.slopeDir_ne_vertDir hAP a)) _

/-- **Theorem 35.4.1 (3)**: `Sym[Δ; U, h, V] = {L_a : a ∈ Δ}`. -/
theorem symDelta_eq_range_pulsLeftShift (hAP : IsAffinePlane X) (B : AffineBase X) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    symDelta hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP) (B.isLine_diag hAP)
      (B.diag_not_mem_horizDir hAP) (B.vertLine_e_mem_vertDir hAP)
      (B.vertAxis_mem_vertDir hAP) =
    Set.range (B.pulsLeftShift hAP) := by
  intro hAffSp
  ext T
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, (dirProj_eq_pulsLeftShift hAP B hd).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨B.slopeDir hAP a, B.slopeDir_ne_vertDir hAP a, pulsLeftShift_eq_dirProj hAP B a⟩

/-- **Theorem 35.4.1 (4)**: Left-inversivity of `(Δ, ♡)` is equivalent to
`Sym_Π^#[U; h, V] = Sym_Π^#[U; h, V]⁻¹` and to `Sym[Δ; U, h, V] = Sym[Δ; U, h, V]⁻¹`. -/
theorem puls_isLeftInversive_tfae_symDelta (hAP : IsAffinePlane X) (B : AffineBase X) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let hU := B.vertLine_e_mem_vertDir hAP
    let hV := B.vertAxis_mem_vertDir hAP
    let hUh : B.vertLine hAP (B.eDiag hAP).1 ∉ (B.horizDir hAP).1 :=
      not_mem_of_ne_vertDir hAP B hU (B.horizDir_ne_vertDir hAP)
    let hVU : line B.o B.w ∈ parallelClass (B.vertLine hAP (B.eDiag hAP).1) :=
      (B.vertDir hAP).parallelClass_eq hU ▸ hV
    let SU := symSharpHL hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU) hVU hUh
    let SΔ := symDelta hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP) (B.isLine_diag hAP)
      (B.diag_not_mem_horizDir hAP) hU hV
    List.TFAE [
      IsLeftInversiveOp (B.toTernar hAP).puls,
      SU = SU⁻¹,
      SΔ = SΔ⁻¹
    ] := by
  intro hAffSp hU hV hUh hVU SU SΔ
  have hSΔ : SΔ = Set.range (B.pulsLeftShift hAP) := symDelta_eq_range_pulsLeftShift hAP B
  set e := permCongrMulEquiv
    (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU) (B.isLine_diag hAP)
      hUh (B.diag_not_mem_horizDir hAP))
  have hconj : SΔ = e '' SU :=
    symDelta_eq_permCongr_symSharpHL hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP)
      (B.isLine_diag hAP) (B.diag_not_mem_horizDir hAP) hU hV
  tfae_have 1 ↔ 3 := by
    rw [isLeftInversiveOp_iff_leftShiftEquiv_symm (B.puls_isQuasigroupOp hAP)]
    change (∀ a : B.diag hAP, ∃ b : B.diag hAP,
      (B.pulsLeftShift hAP a)⁻¹ = B.pulsLeftShift hAP b) ↔ SΔ = SΔ⁻¹
    constructor
    · intro h
      rw [hSΔ]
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
      have hmem : (B.pulsLeftShift hAP a)⁻¹ ∈ SΔ := by
        rw [heq, Set.mem_inv, inv_inv, hSΔ]
        exact ⟨a, rfl⟩
      rw [hSΔ] at hmem
      obtain ⟨b, hb⟩ := hmem
      exact ⟨b, hb.symm⟩
  tfae_have 2 ↔ 3 := by
    rw [hconj]
    have hinv_img : (e '' SU)⁻¹ = e '' SU⁻¹ := by
      ext g
      simp only [Set.mem_inv, Set.mem_image]
      constructor
      · rintro ⟨f, hf, hfg⟩
        exact ⟨f⁻¹, by rwa [inv_inv], by rw [map_inv, hfg, inv_inv]⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f⁻¹, hf, by rw [map_inv]⟩
    rw [hinv_img]
    exact e.injective.image_injective.eq_iff.symm
  tfae_finish

/-- **Theorem 35.4.1 (5)**: Associativity of `(Δ, ♡)` is equivalent to `Sym_Π^#[U; h, V]` being a
subgroup of `Sym(U)` and to `Sym[Δ; U, h, V]` being a subgroup of `Sym(Δ)`. -/
theorem puls_isAssoc_tfae_symDelta (hAP : IsAffinePlane X) (B : AffineBase X) :
    let hAffSp := isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    let hU := B.vertLine_e_mem_vertDir hAP
    let hV := B.vertAxis_mem_vertDir hAP
    let hUh : B.vertLine hAP (B.eDiag hAP).1 ∉ (B.horizDir hAP).1 :=
      not_mem_of_ne_vertDir hAP B hU (B.horizDir_ne_vertDir hAP)
    let hVU : line B.o B.w ∈ parallelClass (B.vertLine hAP (B.eDiag hAP).1) :=
      (B.vertDir hAP).parallelClass_eq hU ▸ hV
    let SU := symSharpHL hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU) hVU hUh
    let SΔ := symDelta hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP) (B.isLine_diag hAP)
      (B.diag_not_mem_horizDir hAP) hU hV
    List.TFAE [
      IsAssocOp (B.toTernar hAP).puls,
      ∃ H : Subgroup (Equiv.Perm (B.vertLine hAP (B.eDiag hAP).1)), (H : Set _) = SU,
      ∃ H : Subgroup (Equiv.Perm (B.diag hAP)), (H : Set _) = SΔ
    ] := by
  intro hAffSp hU hV hUh hVU SU SΔ
  have hSΔ : SΔ = Set.range (B.pulsLeftShift hAP) := symDelta_eq_range_pulsLeftShift hAP B
  have hloop : IsLoop (B.toTernar hAP).puls (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.2.1
  set e := permCongrMulEquiv
    (dirProjEquiv hAffSp hAP.isPlaneLiner (boundary_isLine_of_mem hU) (B.isLine_diag hAP)
      hUh (B.diag_not_mem_horizDir hAP))
  have hconj : SΔ = e '' SU :=
    symDelta_eq_permCongr_symSharpHL hAffSp hAP.isPlaneLiner (B.horizDir_ne_vertDir hAP)
      (B.isLine_diag hAP) (B.diag_not_mem_horizDir hAP) hU hV
  tfae_have 1 ↔ 3 := by
    constructor
    · intro hassoc
      have hmul : ∀ a b : B.diag hAP,
          B.pulsLeftShift hAP a * B.pulsLeftShift hAP b =
            B.pulsLeftShift hAP ((B.toTernar hAP).puls a b) := by
        intro a b
        ext x
        simp only [Equiv.Perm.mul_apply, AffineBase.pulsLeftShift_apply]
        exact congrArg Subtype.val (hassoc a b x).symm
      have hli : IsLeftInversiveOp (B.toTernar hAP).puls := by
        intro a
        obtain ⟨b, hba, _⟩ := hloop.2.1 a (B.oDiag hAP)
        refine ⟨b, fun x => ?_⟩
        rw [← hassoc b a x, hba, (hloop.1 x).1]
      have hinv : SΔ = SΔ⁻¹ :=
        ((puls_isLeftInversive_tfae_symDelta hAP B).out 1 3).mp hli
      refine ⟨{
        carrier := SΔ
        one_mem' := by
          rw [hSΔ]
          refine ⟨B.oDiag hAP, ?_⟩
          ext x
          simp only [AffineBase.pulsLeftShift_apply, Equiv.Perm.one_apply]
          exact congrArg Subtype.val (hloop.1 x).1
        mul_mem' := by
          intro f g hf hg
          rw [hSΔ] at hf hg ⊢
          obtain ⟨a, rfl⟩ := hf
          obtain ⟨b, rfl⟩ := hg
          exact ⟨(B.toTernar hAP).puls a b, (hmul a b).symm⟩
        inv_mem' := by
          intro f hf
          rw [hinv, Set.mem_inv, inv_inv]
          exact hf
      }, rfl⟩
    · rintro ⟨H, hH⟩ a b x
      have ha : B.pulsLeftShift hAP a ∈ H := by
        change B.pulsLeftShift hAP a ∈ (H : Set _)
        rw [hH, hSΔ]; exact ⟨a, rfl⟩
      have hb : B.pulsLeftShift hAP b ∈ H := by
        change B.pulsLeftShift hAP b ∈ (H : Set _)
        rw [hH, hSΔ]; exact ⟨b, rfl⟩
      have hab : B.pulsLeftShift hAP a * B.pulsLeftShift hAP b ∈ (H : Set _) :=
        H.mul_mem ha hb
      rw [hH, hSΔ] at hab
      obtain ⟨c, hc⟩ := hab
      have hceq : ∀ y : B.diag hAP,
          (B.toTernar hAP).puls c y = (B.toTernar hAP).puls a ((B.toTernar hAP).puls b y) := by
        intro y
        have h := Equiv.congr_fun hc y
        simpa only [Equiv.Perm.mul_apply, AffineBase.pulsLeftShift_apply] using h
      have hc_val : c = (B.toTernar hAP).puls a b := by
        have h0 := hceq (B.oDiag hAP)
        rw [(hloop.1 c).2, (hloop.1 b).2] at h0
        exact h0
      rw [← hc_val]
      exact hceq x
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨H, hH⟩
      refine ⟨H.map e.toMonoidHom, ?_⟩
      rw [Subgroup.coe_map, hH, hconj]
      rfl
    · rintro ⟨H, hH⟩
      refine ⟨H.map e.symm.toMonoidHom, ?_⟩
      rw [Subgroup.coe_map, hH, hconj]
      ext f
      simp only [MulEquiv.coe_toMonoidHom, Set.mem_image]
      constructor
      · rintro ⟨g, ⟨u, hu, rfl⟩, rfl⟩
        simpa only [MulEquiv.symm_apply_apply] using hu
      · intro hf
        exact ⟨e f, ⟨f, hf, rfl⟩, e.symm_apply_apply f⟩
  tfae_finish

end PulsGroup

end Liner
