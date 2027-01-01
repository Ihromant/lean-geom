import LeanGeom.Liner.ProjectivePlanes.Transitivity
import LeanGeom.Liner.AlternativeRings

/-!
# Algebra versus Geometry in Based Projective Planes (Chapter 34, §34.6)

Formalizes the bridge between point-line transitivity of a based projective plane `(P, B)` and
affine transformation properties of `(B.affPlane, B.toAffineBase)`, and proves Theorem 34.6.1.
-/

namespace Liner

open scoped Cardinal

universe u

section Bridge

variable {P : Type u} [Liner P] (B : ProjectiveBase P)
  (hPP : IsProjectivePlane P) (h4 : IsLong P 4)

lemma ProjectiveBase.line_o_horizInf :
    line B.o (B.horizInf hPP) = line B.o B.u :=
  line_eq_of_mem (refl_left B.o B.u) (B.horizInf_spec hPP).1 (B.horizInf_ne_o hPP).symm

lemma ProjectiveBase.line_o_vertInf :
    line B.o (B.vertInf hPP) = line B.o B.w :=
  line_eq_of_mem (refl_left B.o B.w) (B.vertInf_spec hPP).1 (B.vertInf_ne_o hPP).symm

/-- Helper: if `A ∈ autCentralAxial P p L` fixes `B.infLine hPP` setwise, then `A` preserves
`B.affPlane hPP`. -/
lemma ProjectiveBase.image_affPlane_of_image_infLine {A : LinerEquiv P P}
    (hAinf : A '' B.infLine hPP = B.infLine hPP) :
    A '' B.affPlane hPP = B.affPlane hPP := by
  unfold ProjectiveBase.affPlane
  ext z; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, rfl⟩ hz
    obtain ⟨u, hu, huw⟩ := hAinf.symm ▸ hz
    exact hw (A.injective huw ▸ hu)
  · intro hz; refine ⟨A.symm z, fun hw => hz ?_, A.apply_symm_apply z⟩
    exact hAinf ▸ ⟨A.symm z, hw, A.apply_symm_apply z⟩

/-- Helper: if `B.infLine hPP ⊆ fixSet A`, then `A '' B.infLine hPP = B.infLine hPP`. -/
lemma ProjectiveBase.image_infLine_of_fix {A : LinerEquiv P P}
    (hfix : B.infLine hPP ⊆ fixSet A) :
    A '' B.infLine hPP = B.infLine hPP := by
  ext z; simp only [Set.mem_image]
  exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, hfix hw], fun hz => ⟨z, hz, hfix hz⟩⟩

/-- Bridge (1): `(v, infLine)`-transitivity iff `AB.IsVertTranslation`. -/
lemma ProjectiveBase.isPointLineTransitive_vertInf_infLine_iff :
    IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) ↔
      (B.toAffineBase hPP h4).IsVertTranslation := by
  let AB := B.toAffineBase hPP h4
  constructor
  · intro htr y hy
    have hline_ov : line (B.vertInf hPP) B.o = line B.o B.w := by
      rw [line_comm]; exact B.line_o_vertInf hPP
    obtain ⟨A, hA, hAo⟩ := htr B.o y.1
      (fun | Or.inl h => B.vertInf_ne_o hPP h.symm | Or.inr h => B.o_not_mem_infLine hPP h)
      (hline_ov ▸ hy)
      (fun | Or.inl h => y.2.2 (h ▸ refl_right _ _) | Or.inr h => y.2.2 h)
    have haff := B.image_affPlane_of_image_infLine hPP (B.image_infLine_of_fix hPP hA.2)
    exact ⟨A.restrictSets haff,
      B.restrict_aut_infLine_isTranslation hPP h4 (refl_right _ _) hA, Subtype.ext hAo⟩
  · intro hVT
    apply isPointLineTransitive_of_transitive_on_line hPP (B.isLine_infLine hPP)
      (a := B.o) (fun | Or.inl h => B.vertInf_ne_o hPP h.symm
                      | Or.inr h => B.o_not_mem_infLine hPP h)
    intro z hz hz_out
    have hzI : z ∉ B.infLine hPP := fun h => hz_out (Or.inr h)
    have hz_ow : z ∈ line B.o B.w := by
      rw [← B.line_o_vertInf hPP, line_comm]; exact hz
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    obtain ⟨T, hT, hTo⟩ := hVT z' hz_ow
    obtain ⟨A, hA, hAext⟩ := B.extend_translation_mem_autCentralAxial hPP h4
      (refl_right _ _) hT (by rw [hTo, line_comm]; exact hz)
    exact ⟨A, hA, (hAext AB.o).trans (congrArg Subtype.val hTo)⟩

/-- Bridge (2): `(h, infLine)`-transitivity iff `AB.IsHorizTranslation`. -/
lemma ProjectiveBase.isPointLineTransitive_horizInf_infLine_iff :
    IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) ↔
      (B.toAffineBase hPP h4).IsHorizTranslation := by
  let AB := B.toAffineBase hPP h4
  constructor
  · intro htr x hx
    have hline_oh : line (B.horizInf hPP) B.o = line B.o B.u := by
      rw [line_comm]; exact B.line_o_horizInf hPP
    obtain ⟨A, hA, hAo⟩ := htr B.o x.1
      (fun | Or.inl h => B.horizInf_ne_o hPP h.symm | Or.inr h => B.o_not_mem_infLine hPP h)
      (hline_oh ▸ hx)
      (fun | Or.inl h => x.2.2 (h ▸ refl_left _ _) | Or.inr h => x.2.2 h)
    have haff := B.image_affPlane_of_image_infLine hPP (B.image_infLine_of_fix hPP hA.2)
    exact ⟨A.restrictSets haff,
      B.restrict_aut_infLine_isTranslation hPP h4 (refl_left _ _) hA, Subtype.ext hAo⟩
  · intro hHT
    apply isPointLineTransitive_of_transitive_on_line hPP (B.isLine_infLine hPP)
      (a := B.o) (fun | Or.inl h => B.horizInf_ne_o hPP h.symm
                      | Or.inr h => B.o_not_mem_infLine hPP h)
    intro z hz hz_out
    have hzI : z ∉ B.infLine hPP := fun h => hz_out (Or.inr h)
    have hz_ou : z ∈ line B.o B.u := by
      rw [← B.line_o_horizInf hPP, line_comm]; exact hz
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    obtain ⟨T, hT, hTo⟩ := hHT z' hz_ou
    obtain ⟨A, hA, hAext⟩ := B.extend_translation_mem_autCentralAxial hPP h4
      (refl_left _ _) hT (by rw [hTo, line_comm]; exact hz)
    exact ⟨A, hA, (hAext AB.o).trans (congrArg Subtype.val hTo)⟩

/-- Bridge (3): `[infLine, infLine)`-transitivity iff `IsTranslationLiner (B.affPlane hPP)`. -/
lemma ProjectiveBase.isLineLineTransitive_infLine_iff (h4 : IsLong P 4) :
    IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ↔
      IsTranslationLiner (B.affPlane hPP) := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  have hiff : IsTranslationLiner (B.affPlane hPP) ↔
      AB.IsHorizTranslation ∧ AB.IsVertTranslation :=
    (AB.isTranslationLiner_tfae hAP).out 1 2
  rw [hiff]
  rw [← B.isPointLineTransitive_horizInf_infLine_iff hPP h4,
      ← B.isPointLineTransitive_vertInf_infLine_iff hPP h4]
  exact ⟨fun h => ⟨h _ (refl_left _ _), h _ (refl_right _ _)⟩,
    fun ⟨hh, hv⟩ p hp => hh.of_mem_line hPP (B.isLine_infLine hPP) hv hp⟩

/-- Bridge (4): `(v, line o v)`-transitivity iff `AB.IsVertShear hAP`. -/
lemma ProjectiveBase.isPointLineTransitive_vertInf_vertAxis_iff :
    IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP)) ↔
      (B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  rw [B.line_o_vertInf hPP]
  constructor
  · intro hv y hy
    rw [B.toAffineBase_diunit hPP h4] at hy
    have hline_vu : line (B.vertInf hPP) B.u = line B.u B.e :=
      line_eq_of_mem (B.vertInf_spec hPP).2 (refl_left B.u B.e)
        (fun h1 => B.u_not_mem_infLine hPP (h1 ▸ refl_right _ _))
    have hy_ow : y.1 ∉ line B.o B.w := fun h1 =>
      y.2.2 (B.vertInf_unique hPP h1 hy ▸ refl_right _ _)
    obtain ⟨A, hA, hAu⟩ := hv B.u y.1
      (fun | Or.inl h1 => B.u_not_mem_infLine hPP (h1 ▸ refl_right _ _)
           | Or.inr h1 => B.isTriangle.not_mem_line_bc h1)
      (hline_vu ▸ hy)
      (fun | Or.inl h1 => y.2.2 (h1 ▸ refl_right _ _) | Or.inr h1 => hy_ow h1)
    have hAinf : A '' B.infLine hPP = B.infLine hPP := hA.1 (B.horizInf hPP)
    have haff := B.image_affPlane_of_image_infLine hPP hAinf
    refine ⟨A.restrictSets haff, ⟨fun z hz => Subtype.ext (hA.2 hz), ?_⟩, Subtype.ext hAu⟩
    rw [B.toAffineBase_diunit hPP h4]
    have heq : (A.restrictSets haff) AB.u = y := Subtype.ext hAu
    rw [heq]; exact hy
  · intro hVS
    apply isPointLineTransitive_of_transitive_on_line hPP ⟨B.o, B.w, B.o_ne_w, rfl⟩
      (a := B.u) (fun | Or.inl h => B.u_not_mem_infLine hPP (h ▸ refl_right _ _)
                      | Or.inr h => B.isTriangle.not_mem_line_bc h)
    intro z hz hz_out
    by_cases hzu : z = B.u
    · exact ⟨1, (autCentralAxial P _ _).one_mem, hzu.symm⟩
    have hline_vu : line (B.vertInf hPP) B.u = line B.u B.e :=
      line_eq_of_mem (B.vertInf_spec hPP).2 (refl_left B.u B.e)
        (fun h1 => B.u_not_mem_infLine hPP (h1 ▸ refl_right _ _))
    have hz_ue : z ∈ line B.u B.e := hline_vu ▸ hz
    have hzv : z ≠ B.vertInf hPP := fun h => hz_out (Or.inl h)
    have hzI : z ∉ B.infLine hPP := fun h => hzv ((hPP.existsUnique_inter
      ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩ (B.isLine_infLine hPP)
      (fun h1 => B.u_not_mem_infLine hPP (h1 ▸ refl_left B.u B.e))).unique
      ⟨hz_ue, h⟩ ⟨(B.vertInf_spec hPP).2, refl_right _ _⟩)
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    have hz'_in : z' ∈ line AB.u (AB.diunit hAP) := by
      rw [B.toAffineBase_diunit hPP h4]; exact hz_ue
    obtain ⟨Φ, hΦ, hΦu⟩ := hVS z' hz'_in
    obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 (refl_right _ _)
      ⟨B.o, B.w, B.o_ne_w, rfl⟩ (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.w))
      (fun w hw => hΦ.1 hw) (fun h => hzu (congrArg Subtype.val (hΦu.symm.trans h)))
      (by rw [hΦu]; exact hz)
    exact ⟨A, hA, (hAext AB.u).trans (congrArg Subtype.val hΦu)⟩

/-- Bridge (5): `(h, line o h)`-transitivity iff `AB.IsHorizShear hAP`. -/
lemma ProjectiveBase.isPointLineTransitive_horizInf_horizAxis_iff :
    IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.horizInf hPP)) ↔
      (B.toAffineBase hPP h4).IsHorizShear (B.affPlane_isAffinePlane hPP h4) := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  rw [B.line_o_horizInf hPP]
  constructor
  · intro hh x hx
    rw [B.toAffineBase_diunit hPP h4] at hx
    have hline_hw : line (B.horizInf hPP) B.w = line B.w B.e :=
      line_eq_of_mem (B.horizInf_spec hPP).2 (refl_left B.w B.e)
        (fun h1 => B.w_not_mem_infLine hPP (h1 ▸ refl_left _ _))
    have hx_ou : x.1 ∉ line B.o B.u := fun h1 =>
      x.2.2 (B.horizInf_unique hPP h1 hx ▸ refl_left _ _)
    obtain ⟨A, hA, hAw⟩ := hh B.w x.1
      (fun | Or.inl h1 => B.w_not_mem_infLine hPP (h1 ▸ refl_left _ _)
           | Or.inr h1 => B.isTriangle.not_mem_line_ab (by rwa [line_comm]))
      (hline_hw ▸ hx)
      (fun | Or.inl h1 => x.2.2 (h1 ▸ refl_left _ _) | Or.inr h1 => hx_ou h1)
    have hAinf : A '' B.infLine hPP = B.infLine hPP := by
      unfold ProjectiveBase.infLine; rw [line_comm]; exact hA.1 (B.vertInf hPP)
    have haff := B.image_affPlane_of_image_infLine hPP hAinf
    refine ⟨A.restrictSets haff, ⟨fun z hz => Subtype.ext (hA.2 hz), ?_⟩, Subtype.ext hAw⟩
    rw [B.toAffineBase_diunit hPP h4]
    have heq : (A.restrictSets haff) AB.w = x := Subtype.ext hAw
    rw [heq]; exact hx
  · intro hHS
    apply isPointLineTransitive_of_transitive_on_line hPP ⟨B.o, B.u, B.o_ne_u, rfl⟩
      (a := B.w) (fun | Or.inl h => B.w_not_mem_infLine hPP (h ▸ refl_left _ _)
                      | Or.inr h => B.isTriangle.not_mem_line_ab (by rwa [line_comm]))
    intro z hz hz_out
    by_cases hzw : z = B.w
    · exact ⟨1, (autCentralAxial P _ _).one_mem, hzw.symm⟩
    have hline_hw : line (B.horizInf hPP) B.w = line B.w B.e :=
      line_eq_of_mem (B.horizInf_spec hPP).2 (refl_left B.w B.e)
        (fun h1 => B.w_not_mem_infLine hPP (h1 ▸ refl_left _ _))
    have hz_we : z ∈ line B.w B.e := hline_hw ▸ hz
    have hzh : z ≠ B.horizInf hPP := fun h => hz_out (Or.inl h)
    have hzI : z ∉ B.infLine hPP := fun h => hzh ((hPP.existsUnique_inter
      ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ (B.isLine_infLine hPP)
      (fun h1 => B.w_not_mem_infLine hPP (h1 ▸ refl_left B.w B.e))).unique
      ⟨hz_we, h⟩ ⟨(B.horizInf_spec hPP).2, refl_left _ _⟩)
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    have hz'_in : z' ∈ line AB.w (AB.diunit hAP) := by
      rw [B.toAffineBase_diunit hPP h4]; exact hz_we
    obtain ⟨Φ, hΦ, hΦw⟩ := hHS z' hz'_in
    obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 (refl_left _ _)
      ⟨B.o, B.u, B.o_ne_u, rfl⟩ (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.u))
      (fun w hw => hΦ.1 hw) (fun h => hzw (congrArg Subtype.val (hΦw.symm.trans h)))
      (by rw [hΦw]; exact hz)
    exact ⟨A, hA, (hAext AB.w).trans (congrArg Subtype.val hΦw)⟩

/-- Bridge (6): `(h, line o v)`-transitivity iff `AB.IsHorizScale`. -/
lemma ProjectiveBase.isPointLineTransitive_horizInf_vertAxis_iff :
    IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ↔
      (B.toAffineBase hPP h4).IsHorizScale := by
  let AB := B.toAffineBase hPP h4
  rw [B.line_o_vertInf hPP]
  constructor
  · intro htr x hx hxo
    have hline_hu : line (B.horizInf hPP) B.u = line B.o B.u :=
      line_eq_of_mem (B.horizInf_spec hPP).1 (refl_right B.o B.u) (B.horizInf_ne_u hPP)
    have hx_ow : x.1 ∉ line B.o B.w := fun h => hxo (Subtype.ext (by
      have hne : line B.o B.u ≠ line B.o B.w := fun h1 =>
        B.isTriangle.not_mem_line_bc (h1 ▸ refl_right B.o B.u)
      exact (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩
        hne).unique ⟨hx, h⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩))
    obtain ⟨A, hA, hAu⟩ := htr B.u x.1
      (fun | Or.inl h => B.horizInf_ne_u hPP h.symm
           | Or.inr h => B.isTriangle.not_mem_line_bc h)
      (hline_hu ▸ hx)
      (fun | Or.inl h => x.2.2 (h ▸ refl_left _ _) | Or.inr h => hx_ow h)
    have hAinf : A '' B.infLine hPP = B.infLine hPP := by
      unfold ProjectiveBase.infLine; rw [line_comm]; exact hA.1 (B.vertInf hPP)
    have haff := B.image_affPlane_of_image_infLine hPP hAinf
    refine ⟨A.restrictSets haff, ⟨?_, fun w hw => Subtype.ext (hA.2 hw)⟩, Subtype.ext hAu⟩
    have heq : (A.restrictSets haff) AB.u = x := Subtype.ext hAu
    rw [heq]; exact hx
  · intro hHS
    apply isPointLineTransitive_of_transitive_on_line hPP ⟨B.o, B.w, B.o_ne_w, rfl⟩
      (a := B.u) (fun | Or.inl h => B.horizInf_ne_u hPP h.symm
                      | Or.inr h => B.isTriangle.not_mem_line_bc h)
    intro z hz hz_out
    by_cases hzu : z = B.u
    · exact ⟨1, (autCentralAxial P _ _).one_mem, hzu.symm⟩
    have hline_hu : line (B.horizInf hPP) B.u = line B.o B.u :=
      line_eq_of_mem (B.horizInf_spec hPP).1 (refl_right B.o B.u) (B.horizInf_ne_u hPP)
    have hz_ou : z ∈ line B.o B.u := hline_hu ▸ hz
    have hzo : z ≠ B.o := fun h => hz_out (Or.inr (h ▸ refl_left B.o B.w))
    have hzh : z ≠ B.horizInf hPP := fun h => hz_out (Or.inl h)
    have hzI : z ∉ B.infLine hPP := fun h => hzh ((hPP.existsUnique_inter
      ⟨B.o, B.u, B.o_ne_u, rfl⟩ (B.isLine_infLine hPP)
      (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o B.u))).unique
      ⟨hz_ou, h⟩ ⟨(B.horizInf_spec hPP).1, refl_left _ _⟩)
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    obtain ⟨Φ, hΦ, hΦu⟩ := hHS z' hz_ou (fun h => hzo (congrArg Subtype.val h))
    obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 (refl_left _ _)
      ⟨B.o, B.w, B.o_ne_w, rfl⟩ (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.w))
      (fun w hw => hΦ.2 hw) (fun h => hzu (congrArg Subtype.val (hΦu.symm.trans h)))
      (by rw [hΦu]; exact hz)
    exact ⟨A, hA, (hAext AB.u).trans (congrArg Subtype.val hΦu)⟩

/-- Bridge (7): `(v, line o h)`-transitivity iff `AB.IsVertScale`. -/
lemma ProjectiveBase.isPointLineTransitive_vertInf_horizAxis_iff :
    IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP)) ↔
      (B.toAffineBase hPP h4).IsVertScale := by
  let AB := B.toAffineBase hPP h4
  rw [B.line_o_horizInf hPP]
  constructor
  · intro htr y hy hyo
    have hline_vw : line (B.vertInf hPP) B.w = line B.o B.w :=
      line_eq_of_mem (B.vertInf_spec hPP).1 (refl_right B.o B.w) (B.vertInf_ne_w hPP)
    have hy_ou : y.1 ∉ line B.o B.u := fun h => hyo (Subtype.ext (by
      have hne : line B.o B.w ≠ line B.o B.u := fun h1 =>
        B.isTriangle.not_mem_line_ab (by rw [line_comm, ← h1]; exact refl_right B.o B.w)
      exact (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ ⟨B.o, B.u, B.o_ne_u, rfl⟩
        hne).unique ⟨hy, h⟩ ⟨refl_left B.o B.w, refl_left B.o B.u⟩))
    obtain ⟨A, hA, hAw⟩ := htr B.w y.1
      (fun | Or.inl h => B.vertInf_ne_w hPP h.symm
           | Or.inr h => B.isTriangle.not_mem_line_ab (by rwa [line_comm]))
      (hline_vw ▸ hy)
      (fun | Or.inl h => y.2.2 (h ▸ refl_right _ _) | Or.inr h => hy_ou h)
    have hAinf : A '' B.infLine hPP = B.infLine hPP := hA.1 (B.horizInf hPP)
    have haff := B.image_affPlane_of_image_infLine hPP hAinf
    refine ⟨A.restrictSets haff, ⟨?_, fun w hw => Subtype.ext (hA.2 hw)⟩, Subtype.ext hAw⟩
    have heq : (A.restrictSets haff) AB.w = y := Subtype.ext hAw
    rw [heq]; exact hy
  · intro hVS
    apply isPointLineTransitive_of_transitive_on_line hPP ⟨B.o, B.u, B.o_ne_u, rfl⟩
      (a := B.w) (fun | Or.inl h => B.vertInf_ne_w hPP h.symm
                      | Or.inr h => B.isTriangle.not_mem_line_ab (by rwa [line_comm]))
    intro z hz hz_out
    by_cases hzw : z = B.w
    · exact ⟨1, (autCentralAxial P _ _).one_mem, hzw.symm⟩
    have hline_vw : line (B.vertInf hPP) B.w = line B.o B.w :=
      line_eq_of_mem (B.vertInf_spec hPP).1 (refl_right B.o B.w) (B.vertInf_ne_w hPP)
    have hz_ow : z ∈ line B.o B.w := hline_vw ▸ hz
    have hzo : z ≠ B.o := fun h => hz_out (Or.inr (h ▸ refl_left B.o B.u))
    have hzv : z ≠ B.vertInf hPP := fun h => hz_out (Or.inl h)
    have hzI : z ∉ B.infLine hPP := fun h => hzv ((hPP.existsUnique_inter
      ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
      (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o B.w))).unique
      ⟨hz_ow, h⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩)
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    obtain ⟨Φ, hΦ, hΦw⟩ := hVS z' hz_ow (fun h => hzo (congrArg Subtype.val h))
    obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 (refl_right _ _)
      ⟨B.o, B.u, B.o_ne_u, rfl⟩ (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.u))
      (fun w hw => hΦ.2 hw) (fun h => hzw (congrArg Subtype.val (hΦw.symm.trans h)))
      (by rw [hΦw]; exact hz)
    exact ⟨A, hA, (hAext AB.w).trans (congrArg Subtype.val hΦw)⟩

/-- Bridge (8): `(o, infLine)`-transitivity iff `AB.IsHomocentral hAP`. -/
lemma ProjectiveBase.isPointLineTransitive_o_infLine_iff :
    IsPointLineTransitive P B.o (B.infLine hPP) ↔
      (B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4) := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  constructor
  · intro htr x hx hxo
    rw [AffineBase.diag, B.toAffineBase_diunit hPP h4] at hx
    obtain ⟨A, hA, hAe⟩ := htr B.e x.1
      (fun | Or.inl h => B.e_ne_o h | Or.inr h => B.e_not_mem_infLine hPP h)
      hx (fun | Or.inl h => hxo (Subtype.ext h) | Or.inr h => x.2.2 h)
    have haff := B.image_affPlane_of_image_infLine hPP (B.image_infLine_of_fix hPP hA.2)
    let T := A.restrictSets haff
    have hD : IsDilation T := by
      intro S hS
      obtain ⟨a, b, hab, rfl⟩ := hS
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      rw [T.image_line, hAP.isParallel_iff ⟨T a, T b, fun h => hab (T.injective h), rfl⟩
        ⟨a, b, hab, rfl⟩]
      by_cases heq : line (T a) (T b) = line a b
      · exact Or.inl heq
      · right
        ext ⟨z, hz⟩
        simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2
        have hne_L : line a.1 b.1 ≠ B.infLine hPP := fun h => a.2.2 (h ▸ refl_left a.1 b.1)
        obtain ⟨q, ⟨hq_ab, hq_inf⟩, -⟩ := hPP.existsUnique_inter ⟨a.1, b.1, hab', rfl⟩
          (B.isLine_infLine hPP) hne_L
        have hq_Tab : q ∈ line (A a.1) (A b.1) := by
          have := A.mem_line_iff.mpr hq_ab; rwa [hA.2 hq_inf] at this
        have hne_Tab : line (A a.1) (A b.1) ≠ line a.1 b.1 := by
          intro h; apply heq
          ext ⟨w, hw⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
          exact Set.ext_iff.mp h w
        have hzq := (hPP.existsUnique_inter ⟨A a.1, A b.1, fun h => hab' (A.injective h), rfl⟩
          ⟨a.1, b.1, hab', rfl⟩ hne_Tab).unique ⟨hz1, hz2⟩ ⟨hq_Tab, hq_ab⟩
        exact hz.2 (hzq ▸ hq_inf)
    refine ⟨T, ⟨hD, Subtype.ext hA.1.apply_self⟩, ?_⟩
    rw [B.toAffineBase_diunit hPP h4]
    exact Subtype.ext hAe
  · intro hHC
    apply isPointLineTransitive_of_transitive_on_line hPP (B.isLine_infLine hPP)
      (a := B.e) (fun | Or.inl h => B.e_ne_o h | Or.inr h => B.e_not_mem_infLine hPP h)
    intro z hz hz_out
    have hzo : z ≠ B.o := fun h => hz_out (Or.inl h)
    have hzI : z ∉ B.infLine hPP := fun h => hz_out (Or.inr h)
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    have hz'_diag : z' ∈ AB.diag hAP := by
      rw [AffineBase.diag, B.toAffineBase_diunit hPP h4]; exact hz
    obtain ⟨Φ, hΦ, hΦe⟩ := hHC z' hz'_diag (fun h => hzo (congrArg Subtype.val h))
    have hPC := B.isProjectiveCompletion_affPlane hPP
    have h3 := B.affPlane_isLong_three hPP h4
    obtain ⟨A, hA, -⟩ := existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 Φ
    have hA_inf : A '' B.infLine hPP = B.infLine hPP := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; by_contra hy
        let y' : B.affPlane hPP := ⟨A x, Set.mem_univ _, hy⟩
        have h1 := hA (Φ.symm y'); rw [Φ.apply_symm_apply] at h1
        exact (Φ.symm y').2.2 (A.injective h1 ▸ hx)
      · intro hy; refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩; by_contra hx
        let x' : B.affPlane hPP := ⟨A.symm y, Set.mem_univ _, hx⟩
        have h1 := hA x'; rw [A.apply_symm_apply] at h1
        exact (Φ x').2.2 (h1.symm ▸ hy)
    have hA_fix : B.infLine hPP ⊆ fixSet A := by
      intro q hq
      have hoq : B.o ≠ q := fun h => B.o_not_mem_infLine hPP (h ▸ hq)
      obtain ⟨r, hr_oq, hro, hrq⟩ := hPP.isLong_three.exists_third_point hoq
      have hr_inf : r ∉ B.infLine hPP := fun h => hrq ((hPP.existsUnique_inter ⟨B.o, q, hoq, rfl⟩
        (B.isLine_infLine hPP) (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left B.o q))).unique
        ⟨hr_oq, h⟩ ⟨refl_right B.o q, hq⟩)
      let r' : B.affPlane hPP := ⟨r, Set.mem_univ _, hr_inf⟩
      have hor' : AB.o ≠ r' := fun h => hro (congrArg Subtype.val h).symm
      have hpar : IsParallel (Φ '' line AB.o r') (line AB.o r') := hΦ.1 _ ⟨AB.o, r', hor', rfl⟩
      rw [Φ.image_line, hΦ.2] at hpar
      have heq_line : line AB.o (Φ r') = line AB.o r' := by
        rcases (hAP.isParallel_iff ⟨AB.o, Φ r', fun h => hor' (Φ.injective (hΦ.2.trans h)), rfl⟩
          ⟨AB.o, r', hor', rfl⟩).mp hpar with h | hdisj
        · exact h
        · exfalso; have : AB.o ∈ line AB.o (Φ r') ∩ line AB.o r' :=
            ⟨refl_left _ _, refl_left _ _⟩
          rw [hdisj] at this; exact this
      have hAq_inf : A q ∈ B.infLine hPP := hA_inf ▸ ⟨q, hq, rfl⟩
      have hAq_L : A q ∈ line B.o q := by
        have h1 : A q ∈ line (A B.o) (A r) := A.mem_line_iff.mpr (by
          rw [line_eq_of_mem (refl_left B.o q) hr_oq hro.symm]; exact refl_right B.o q)
        have hAo : A B.o = B.o := (hA AB.o).trans (congrArg Subtype.val hΦ.2)
        have hAr : A r = (Φ r').1 := hA r'
        rw [hAo, hAr] at h1
        have hΦr_mem : (Φ r').1 ∈ line B.o r := by
          have : Φ r' ∈ line AB.o r' := heq_line ▸ refl_right _ _; exact this
        have hΦr_ne : B.o ≠ (Φ r').1 := fun h => hor' (Φ.injective (hΦ.2.trans (Subtype.ext h)))
        rw [line_eq_of_mem (refl_left B.o r) hΦr_mem hΦr_ne,
            line_eq_of_mem (refl_left B.o q) hr_oq hro.symm] at h1
        exact h1
      exact (hPP.existsUnique_inter ⟨B.o, q, hoq, rfl⟩ (B.isLine_infLine hPP)
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o q))).unique
        ⟨hAq_L, hAq_inf⟩ ⟨refl_right B.o q, hq⟩
    have hAe : A B.e = z := by
      have h1 := hA (AB.diunit hAP)
      rw [B.toAffineBase_diunit hPP h4] at h1 hΦe
      exact h1.trans (congrArg Subtype.val hΦe)
    have hAo : A B.o = B.o := (hA AB.o).trans (congrArg Subtype.val hΦ.2)
    refine ⟨A, ⟨?_, hA_fix⟩, hAe⟩
    by_cases hA1 : A = 1
    · rw [hA1]; exact isCentre_one B.o
    · obtain ⟨c, hc⟩ :=
        (isCentral_iff_isAxial hPP A).mpr ⟨B.infLine hPP, B.isLine_infLine hPP, hA_fix⟩
      have hmem : B.o ∈ insert c (B.infLine hPP) :=
        (autCentralAxial_fixSet hPP (B.isLine_infLine hPP) ⟨hc, hA_fix⟩ hA1) ▸
          (show B.o ∈ fixSet A from hAo)
      rcases hmem with rfl | hoI
      · exact hc
      · exact absurd hoI (B.o_not_mem_infLine hPP)

end Bridge

section Theorem_34_6_1

variable {P : Type u} [Liner P] (B : ProjectiveBase P)
  (hPP : IsProjectivePlane P) (h4 : IsLong P 4)

/-- Theorem 34.6.1 (1). -/
theorem ProjectiveBase.ternar_isLinear_isAssocPlus_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocPlus
      , IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP)
      , (B.toAffineBase hPP h4).IsVertTranslation ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isVertTranslation_tfae hAP).out 3 1
  have h23 := B.isPointLineTransitive_vertInf_infLine_iff hPP h4
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (2). -/
theorem ProjectiveBase.ternar_isLinear_isRightDistrib_isAssocPlus_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsRightDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus
      , IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP)
      , IsTranslationLiner (B.affPlane hPP) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isTranslationLiner_ternar_tfae hAP).out 5 1
  have h23 := B.isLineLineTransitive_infLine_iff hPP h4
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (3). -/
theorem ProjectiveBase.ternar_isLinear_isLeftDistrib_isAssocPlus_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsLeftDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus
      , IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP)
      , (B.toAffineBase hPP h4).IsVertTranslation ∧
          (B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isVertTranslation_and_isVertShear_tfae hAP).out 3 1
  have h23 : IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP) ↔
      (B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsVertShear hAP := by
    rw [← B.isPointLineTransitive_vertInf_infLine_iff hPP h4,
        ← B.isPointLineTransitive_vertInf_vertAxis_iff hPP h4]
    refine ⟨fun h => ⟨h _ (B.isLine_infLine hPP) (refl_right _ _),
      h _ ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ (refl_right _ _)⟩,
      fun ⟨h1, h2⟩ L hL hvL => h1.of_inter_line hPP (B.isLine_infLine hPP)
        ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ hL
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))
        (refl_right _ _) (refl_right _ _) hvL h2⟩
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (4). -/
theorem ProjectiveBase.ternar_isLinear_isDistrib_isAssocPlus_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus
      , IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧
          IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP)
      , IsTranslationLiner (B.affPlane hPP) ∧
          (B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isTranslation_and_isVertShear_tfae hAP).out 3 4
  have h23 : (IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧
        IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP)) ↔
      (IsTranslationLiner (B.affPlane hPP) ∧ (B.toAffineBase hPP h4).IsVertShear hAP) := by
    have hpp_iff : IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP) ↔
        (B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsVertShear hAP :=
      (B.ternar_isLinear_isLeftDistrib_isAssocPlus_tfae hPP h4).out 2 3
    rw [B.isLineLineTransitive_infLine_iff hPP h4, hpp_iff]
    have hTr_iff : IsTranslationLiner (B.affPlane hPP) ↔
        (B.toAffineBase hPP h4).IsHorizTranslation ∧ (B.toAffineBase hPP h4).IsVertTranslation :=
      (B.toAffineBase hPP h4).isTranslationLiner_tfae hAP |>.out 1 2
    refine ⟨fun ⟨hTr, _, hVS⟩ => ⟨hTr, hVS⟩, fun ⟨hTr, hVS⟩ =>
      ⟨hTr, (hTr_iff.mp hTr).2, hVS⟩⟩
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (5). -/
theorem ProjectiveBase.ternar_isLinear_isAssocDot_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocDot
      , IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP))
      , (B.toAffineBase hPP h4).IsHorizScale ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isHorizScale_tfae hAP).out 3 1
  have h23 := B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (6). -/
theorem ProjectiveBase.ternar_isLinear_isRightDistrib_isAssocDot_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsRightDistrib ∧
          (B.toTernar hPP h4).IsAssocDot
      , IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧
          IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP))
      , (B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsVertScale ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isHorizScale_and_isVertScale_tfae hAP).out 3 1
  have h23 : (IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧
        IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP))) ↔
      ((B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsVertScale) := by
    rw [B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4,
        B.isPointLineTransitive_vertInf_horizAxis_iff hPP h4]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (7). -/
theorem ProjectiveBase.ternar_isLinear_isLeftDistrib_isAssocDot_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsLeftDistrib ∧
          (B.toTernar hPP h4).IsAssocDot
      , IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧
          IsPointLineTransitive P B.o (B.infLine hPP)
      , (B.toAffineBase hPP h4).IsHorizScale ∧
          (B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := ((B.toAffineBase hPP h4).isHorizScale_and_isHomocentral_tfae hAP).out 3 1
  have h23 : (IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧
        IsPointLineTransitive P B.o (B.infLine hPP)) ↔
      ((B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsHomocentral hAP) := by
    rw [B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4,
        B.isPointLineTransitive_o_infLine_iff hPP h4]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (8). -/
theorem ProjectiveBase.ternar_isLinear_isDistrib_isAssocDot_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssocDot
      , IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧
          IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP)) ∧
          IsPointLineTransitive P B.o (B.infLine hPP)
      , (B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsVertScale ∧
          (B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := (B.toAffineBase hPP h4).ternar_isLinear_isDistrib_isAssocDot_iff hAP
  have h23 : (IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) ∧
        IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.horizInf hPP)) ∧
        IsPointLineTransitive P B.o (B.infLine hPP)) ↔
      ((B.toAffineBase hPP h4).IsHorizScale ∧ (B.toAffineBase hPP h4).IsVertScale ∧
        (B.toAffineBase hPP h4).IsHomocentral hAP) := by
    rw [B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4,
        B.isPointLineTransitive_vertInf_horizAxis_iff hPP h4,
        B.isPointLineTransitive_o_infLine_iff hPP h4]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (9). -/
theorem ProjectiveBase.ternar_isLinear_isAssoc_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssoc
      , IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) ∧
          IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP))
      , (B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsHorizScale ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h13 := (B.toAffineBase hPP h4).ternar_isLinear_isAssoc_iff hAP
  have h23 : (IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) ∧
        IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP))) ↔
      ((B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsHorizScale) := by
    rw [B.isPointLineTransitive_vertInf_infLine_iff hPP h4,
        B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4]
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (10). -/
theorem ProjectiveBase.ternar_isLinear_isLeftDistrib_isAssoc_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsLeftDistrib ∧
          (B.toTernar hPP h4).IsAssoc
      , IsLineLineTransitive P (line B.o (B.vertInf hPP)) (B.infLine hPP)
      , IsLineLineTransitive P (B.infLine hPP) (line B.o (B.vertInf hPP))
      , (B.toAffineBase hPP h4).IsVertTranslation ∧
          (B.toAffineBase hPP h4).IsHomocentral (B.affPlane_isAffinePlane hPP h4)
      , (B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) ∧
          (B.toAffineBase hPP h4).IsHorizScale ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have h14 := ((B.toAffineBase hPP h4).isVertTranslation_and_isHomocentral_tfae hAP).out 1 2
  have h15 := ((B.toAffineBase hPP h4).isVertTranslation_and_isHomocentral_tfae hAP).out 1 3
  have h23 := isLineLineTransitive_comm hPP
    ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ (B.isLine_infLine hPP)
    (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))
  have h24 : IsLineLineTransitive P (line B.o (B.vertInf hPP)) (B.infLine hPP) ↔
      (B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsHomocentral hAP := by
    rw [← B.isPointLineTransitive_vertInf_infLine_iff hPP h4,
        ← B.isPointLineTransitive_o_infLine_iff hPP h4]
    exact ⟨fun h => ⟨h _ (refl_right _ _), h _ (refl_left _ _)⟩,
      fun ⟨hv, ho⟩ p hp => ho.of_mem_line hPP (B.isLine_infLine hPP) hv hp⟩
  tfae_have 1 ↔ 4 := h14
  tfae_have 1 ↔ 5 := h15
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Theorem 34.6.1 (11). -/
theorem ProjectiveBase.ternar_isLinear_isRightDistrib_isAssoc_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsRightDistrib ∧
          (B.toTernar hPP h4).IsAssoc
      , IsPointPointTransitive P (B.vertInf hPP) (B.horizInf hPP)
      , IsPointPointTransitive P (B.horizInf hPP) (B.vertInf hPP)
      , (B.toAffineBase hPP h4).IsVertTranslation ∧ (B.toAffineBase hPP h4).IsVertScale
      , (B.toAffineBase hPP h4).IsHorizTranslation ∧ (B.toAffineBase hPP h4).IsHorizScale
      , IsTranslationLiner (B.affPlane hPP) ∧ (B.toAffineBase hPP h4).IsVertScale ∧
          (B.toAffineBase hPP h4).IsHorizScale ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  have h14 := ((AB.isVertTranslation_and_isVertScale_tfae hAP).out 4 1)
  have h23 := isPointPointTransitive_comm hPP (B.horizInf_ne_vertInf hPP).symm
  have h24 : IsPointPointTransitive P (B.vertInf hPP) (B.horizInf hPP) ↔
      AB.IsVertTranslation ∧ AB.IsVertScale := by
    rw [← B.isPointLineTransitive_vertInf_infLine_iff hPP h4,
        ← B.isPointLineTransitive_vertInf_horizAxis_iff hPP h4]
    refine ⟨fun h => ⟨h _ (B.isLine_infLine hPP) (refl_left _ _),
      h _ ⟨B.o, B.horizInf hPP, (B.horizInf_ne_o hPP).symm, rfl⟩ (refl_right _ _)⟩,
      fun ⟨h1, h2⟩ L hL hhL => h1.of_inter_line hPP (B.isLine_infLine hPP)
        ⟨B.o, B.horizInf hPP, (B.horizInf_ne_o hPP).symm, rfl⟩ hL
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))
        (refl_left _ _) (refl_right _ _) hhL h2⟩
  have h35 : IsPointPointTransitive P (B.horizInf hPP) (B.vertInf hPP) ↔
      AB.IsHorizTranslation ∧ AB.IsHorizScale := by
    rw [← B.isPointLineTransitive_horizInf_infLine_iff hPP h4,
        ← B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4]
    refine ⟨fun h => ⟨h _ (B.isLine_infLine hPP) (refl_right _ _),
      h _ ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ (refl_right _ _)⟩,
      fun ⟨h1, h2⟩ L hL hvL => h1.of_inter_line hPP (B.isLine_infLine hPP)
        ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ hL
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))
        (refl_right _ _) (refl_right _ _) hvL h2⟩
  have h46 : (AB.IsVertTranslation ∧ AB.IsVertScale) ↔
      (IsTranslationLiner (B.affPlane hPP) ∧ AB.IsVertScale ∧ AB.IsHorizScale) := by
    constructor
    · intro h
      have h3 := ((AB.isVertTranslation_and_isVertScale_tfae hAP).out 1 3).mp h
      exact ⟨((AB.isTranslationLiner_ternar_tfae hAP).out 3 1).mp h3.1,
        h.2, ((AB.isHorizScale_tfae hAP).out 2 1).mp h3.2.1⟩
    · rintro ⟨hTr, hVS, -⟩
      have hTr_iff : IsTranslationLiner (B.affPlane hPP) ↔
          AB.IsHorizTranslation ∧ AB.IsVertTranslation :=
        (AB.isTranslationLiner_tfae hAP).out 1 2
      exact ⟨(hTr_iff.mp hTr).2, hVS⟩
  tfae_have 1 ↔ 4 := h14
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_have 3 ↔ 5 := h35
  tfae_have 4 ↔ 6 := h46
  tfae_finish

/-- Theorem 34.6.1 (12). -/
theorem ProjectiveBase.ternar_isCorps_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssoc
      , IsPointLineTransitive P B.o (B.infLine hPP) ∧
          IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) ∧
          IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP)
      , IsDesarguesian P
      , IsDesarguesian (B.affPlane hPP)
      , IsDilationLiner (B.affPlane hPP) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  have : Nonempty P := hPP.nonempty
  have h14 := ((AB.isDesarguesian_ternar_tfae hAP).out 6 1)
  have h45 := ((AB.isDesarguesian_ternar_tfae hAP).out 1 2)
  have h34 : IsDesarguesian P ↔ IsDesarguesian (B.affPlane hPP) := by
    have htf := isDesarguesian_projective_threeLong_tfae hPP.isProjective hPP.isLong_three
    have h13 : IsDesarguesian P ↔
        ∀ H : Set P, IsHyperplane H Set.univ → IsDesarguesian ((Set.univ \ H : Set P)) :=
      htf.out 1 3
    have h41 : (∃ H : Set P, IsHyperplane H Set.univ ∧
        IsDesarguesian ((Set.univ \ H : Set P))) ↔ IsDesarguesian P :=
      htf.out 4 1
    exact ⟨fun h => h13.mp h (B.infLine hPP) (B.isHyperplane_infLine hPP),
      fun h => h41.mp ⟨B.infLine hPP, B.isHyperplane_infLine hPP, h⟩⟩
  have h24 : (IsPointLineTransitive P B.o (B.infLine hPP) ∧
        IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) ∧
        IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP)) ↔
      IsDesarguesian (B.affPlane hPP) := by
    have hDes_iff : IsDesarguesian (B.affPlane hPP) ↔
        IsTranslationLiner (B.affPlane hPP) ∧ AB.IsHomocentral hAP :=
      (AB.isDesarguesian_ternar_tfae hAP).out 1 5
    have hTr_iff : IsTranslationLiner (B.affPlane hPP) ↔
        AB.IsHorizTranslation ∧ AB.IsVertTranslation :=
      (AB.isTranslationLiner_tfae hAP).out 1 2
    rw [B.isPointLineTransitive_o_infLine_iff hPP h4,
        B.isPointLineTransitive_horizInf_infLine_iff hPP h4,
        B.isPointLineTransitive_vertInf_infLine_iff hPP h4, hDes_iff, hTr_iff]
    tauto
  tfae_have 1 ↔ 4 := h14
  tfae_have 2 ↔ 4 := h24
  tfae_have 3 ↔ 4 := h34
  tfae_have 4 ↔ 5 := h45
  tfae_finish

/-- Theorem 34.6.1 (13). -/
theorem ProjectiveBase.ternar_isField_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsField
      , IsPappian P
      , IsPappian (B.affPlane hPP) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  have : Nonempty P := hPP.nonempty
  have h13 := ((B.toAffineBase hPP h4).isPappian_iff_ternar_isField hAP).symm
  have h23 : IsPappian P ↔ IsPappian (B.affPlane hPP) := by
    have htf := isPappian_projective_threeLong_tfae hPP.isProjective hPP.isLong_three
    have h13 : IsPappian P ↔
        ∀ H : Set P, IsHyperplane H Set.univ → IsPappian ((Set.univ \ H : Set P)) :=
      htf.out 1 3
    have h41 : (∃ H : Set P, IsHyperplane H Set.univ ∧
        IsPappian ((Set.univ \ H : Set P))) ↔ IsPappian P :=
      htf.out 4 1
    exact ⟨fun h => h13.mp h (B.infLine hPP) (B.isHyperplane_infLine hPP),
      fun h => h41.mp ⟨B.infLine hPP, B.isHyperplane_infLine hPP, h⟩⟩
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Theorem 34.6.1 (14). -/
theorem ProjectiveBase.ternar_isAlt_shears_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus ∧ (B.toTernar hPP h4).IsAltDot
      , IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧
          IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.horizInf hPP)) ∧
          IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP))
      , IsTranslationLiner (B.affPlane hPP) ∧
          (B.toAffineBase hPP h4).IsVertShear (B.affPlane_isAffinePlane hPP h4) ∧
          (B.toAffineBase hPP h4).IsHorizShear (B.affPlane_isAffinePlane hPP h4)
      , IsShearLiner (B.affPlane hPP) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  have h14 := (AB.isShearLiner_tfae hAP).out 1 4
  have h34 : (IsTranslationLiner (B.affPlane hPP) ∧ AB.IsVertShear hAP ∧ AB.IsHorizShear hAP) ↔
      IsShearLiner (B.affPlane hPP) := by
    have hsh_iff : (AB.IsVertShear hAP ∧ AB.IsHorizShear hAP ∧
        IsTranslationLiner (B.affPlane hPP)) ↔ IsShearLiner (B.affPlane hPP) :=
      (AB.isShearLiner_tfae hAP).out 2 4
    rw [← hsh_iff]
    tauto
  have h23 : (IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧
        IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.horizInf hPP)) ∧
        IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP))) ↔
      (IsTranslationLiner (B.affPlane hPP) ∧ AB.IsVertShear hAP ∧ AB.IsHorizShear hAP) := by
    rw [B.isLineLineTransitive_infLine_iff hPP h4,
        B.isPointLineTransitive_horizInf_horizAxis_iff hPP h4,
        B.isPointLineTransitive_vertInf_vertAxis_iff hPP h4]
    tauto
  tfae_have 1 ↔ 4 := h14
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_finish

private lemma NARing.IsDivision.mul_left_cancel {R : Type u} {A : NARing R} (hD : A.IsDivision)
    {a x y : R} (ha : a ≠ A.zero) (h : A.mul a x = A.mul a y) : x = y :=
  (hD a ha (A.mul a x)).1.unique rfl h.symm

private lemma NARing.IsAlt.inv_props {R : Type u} {A : NARing R} (hAlt : A.IsAlt)
    (hD : A.IsDivision) :
    ∃ hUI : A.IsUniquelyInvertible,
      (∀ (x : R) (hx : x ≠ A.zero), A.mulInv hUI hx ≠ A.zero) ∧
      (∀ (x : R) (hx : x ≠ A.zero) (y : R), A.mul (A.mulInv hUI hx) (A.mul x y) = y) ∧
      (∀ (x : R) (hx : x ≠ A.zero) (y : R), A.mul x (A.mul (A.mulInv hUI hx) y) = y) := by
  have hUI : A.IsUniquelyInvertible := ((hAlt.division_tfae).out 1 2).mp hD
  have hLI : A.IsLeftInversive := ((hD.alt_left_tfae).out 1 3).mp hAlt
  have hinv_ne : ∀ (x : R) (hx : x ≠ A.zero), A.mulInv hUI hx ≠ A.zero := by
    intro x hx h0
    have h1 := A.mul_mulInv hUI hx
    rw [h0, A.mul_zero] at h1
    exact A.zero_ne_one h1
  have hleft : ∀ (x : R) (hx : x ≠ A.zero) (y : R),
      A.mul (A.mulInv hUI hx) (A.mul x y) = y := by
    intro x hx y
    obtain ⟨b, hb⟩ := hLI x hx
    have hbx : A.mul b x = A.one := by simpa [A.mul_one] using hb A.one
    have hxb : A.mul x b = A.one := by
      apply hD.mul_left_cancel (a := b) (fun hb0 => A.zero_ne_one (by rw [← hbx, hb0, A.zero_mul]))
      rw [hb b, A.mul_one]
    have hbeq : b = A.mulInv hUI hx := A.mulInv_unique hUI hx hxb hbx
    rw [← hbeq]; exact hb y
  have hright : ∀ (x : R) (hx : x ≠ A.zero) (y : R),
      A.mul x (A.mul (A.mulInv hUI hx) y) = y := by
    intro x hx y
    have hinv_inv : A.mulInv hUI (hinv_ne x hx) = x :=
      (A.mulInv_unique hUI (hinv_ne x hx) (A.mulInv_mul hUI hx) (A.mul_mulInv hUI hx)).symm
    have := hleft (A.mulInv hUI hx) (hinv_ne x hx) y
    rwa [hinv_inv] at this
  exact ⟨hUI, hinv_ne, hleft, hright⟩

/-- Theorem 34.6.1 (15). -/
theorem ProjectiveBase.ternar_isAlt_trans_tfae :
    List.TFAE
      [ (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
          (B.toTernar hPP h4).IsAssocPlus ∧ (B.toTernar hPP h4).IsAltDot
      , IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) ∧
          IsPointLineTransitive P (B.vertInf hPP) (line B.o (B.vertInf hPP)) ∧
          IsPointLineTransitive P B.o (line B.o (B.vertInf hPP)) ] := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  let M := B.toTernar hPP h4
  let C := AB.coordChart hAP
  tfae_have 2 → 1 := by
    rintro ⟨hInf, hV_ov, hO_ov⟩
    have hTr : IsTranslationLiner (B.affPlane hPP) :=
      (B.isLineLineTransitive_infLine_iff hPP h4).mp hInf
    have hVS : AB.IsVertShear hAP :=
      (B.isPointLineTransitive_vertInf_vertAxis_iff hPP h4).mp hV_ov
    have hLDA : M.IsLinear ∧ M.IsDistrib ∧ M.IsAssocPlus :=
      ((AB.isTranslation_and_isVertShear_tfae hAP).out 4 3).mp (And.intro hTr hVS)
    refine ⟨hLDA.1, hLDA.2.1, hLDA.2.2, ?_⟩
    let A := M.toBiloop.toNARing hLDA.2.1 hLDA.2.2
    have hDiv : A.IsDivision := M.toBiloop.toNARing_isDivision hLDA.2.1 hLDA.2.2
    suffices hLI : A.IsLeftInversive by
      exact ((hDiv.alt_left_tfae).out 3 1).mp hLI
    let e' : AB.diag hAP := A.neg A.one
    let f : B.affPlane hPP := C.symm (e', A.zero)
    have hf_ou : f.1 ∈ line B.o B.u := by
      have h1 : C f ∈ C '' line AB.o AB.u := by
        rw [AB.coordChart_image_horizAxis hAP, C.apply_symm_apply]; rfl
      exact C.injective.mem_set_image.mp h1
    have he'_ne : e' ≠ A.zero := fun h => A.zero_ne_one (by
      have h1 := A.add_neg_cancel A.one
      rw [show A.neg A.one = A.zero from h, A.add_zero] at h1; exact h1.symm)
    have hf_ne_o : f.1 ≠ B.o := fun h => he'_ne (by
      have h1 : C f = C AB.o := congrArg C (Subtype.ext h)
      rw [C.apply_symm_apply, AB.coordChart_o hAP] at h1
      exact congrArg Prod.fst h1)
    have hline_oh : line B.o (B.horizInf hPP) = line B.o B.u := B.line_o_horizInf hPP
    have hline_ov : line B.o (B.vertInf hPP) = line B.o B.w := B.line_o_vertInf hPP
    have hf_oh : f.1 ∈ line B.o (B.horizInf hPP) := hline_oh ▸ hf_ou
    have hf_not_ov : f.1 ∉ line B.o (B.vertInf hPP) := fun h => hf_ne_o (by
      rw [hline_ov] at h
      have hne : line B.o B.u ≠ line B.o B.w := fun h1 =>
        B.isTriangle.not_mem_line_bc (h1 ▸ refl_right B.o B.u)
      exact (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne).unique
        ⟨hf_ou, h⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
    have hh_not_ov : B.horizInf hPP ∉ line B.o (B.vertInf hPP) := fun h =>
      B.horizInf_ne_o hPP (by
        rw [hline_ov] at h
        have hne : line B.o B.u ≠ line B.o B.w := fun h1 =>
          B.isTriangle.not_mem_line_bc (h1 ▸ refl_right B.o B.u)
        exact (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩
          hne).unique ⟨(B.horizInf_spec hPP).1, h⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
    obtain ⟨Φ, hΦ, hΦh⟩ := hO_ov (B.horizInf hPP) f.1
      (fun | Or.inl h => B.horizInf_ne_o hPP h | Or.inr h => hh_not_ov h)
      hf_oh (fun | Or.inl h => hf_ne_o h | Or.inr h => hf_not_ov h)
    have hΦ_vert_fix : ∀ b : AB.diag hAP, Φ (C.symm (A.zero, b)).1 = (C.symm (A.zero, b)).1 := by
      intro b
      apply hΦ.2
      rw [hline_ov]
      have h2 : C (C.symm (A.zero, b)) ∈ C '' line AB.o AB.w := by
        rw [AB.coordChart_image_vertAxis hAP, C.apply_symm_apply]; rfl
      exact C.injective.mem_set_image.mp h2
    have hmem_affLine : ∀ (a b x y : AB.diag hAP),
        C.symm (x, y) ∈ AB.affineLine hAP a b ↔ y = A.add (A.mul x a) b := by
      intro a b x y
      rw [AB.fromCoord_mem_affineLine_iff hAP]
      change y = M.T x a b ↔ y = M.plus (M.dot x a) b
      rw [(hLDA.1 x a b).1]
    have hmem_diag : ∀ p : B.affPlane hPP, p ∈ AB.diag hAP ↔ p.1 ∈ line B.o B.e := by
      intro p; unfold AffineBase.diag; rw [B.toAffineBase_diunit hPP h4]; rfl
    have hΦ_diag : ∀ (b : AB.diag hAP) (hb : b ≠ A.one),
        let q := A.rRightDiv hDiv b (fun h => hb (A.sub_eq_zero.mp h).symm)
        Φ (C.symm (b, b)).1 = (C.symm (q, q)).1 := by
      intro b hb q
      let b' : B.affPlane hPP := C.symm (A.zero, b)
      have hne_bf : b'.1 ≠ f.1 := fun h => he'_ne (by
        have h1 : C b' = C f := congrArg C (Subtype.ext h)
        rw [C.apply_symm_apply, C.apply_symm_apply] at h1
        exact (congrArg Prod.fst h1).symm)
      have hbf_eq : ∀ p : B.affPlane hPP, p.1 ∈ line b'.1 f.1 ↔ p ∈ AB.affineLine hAP b b := by
        have hb'_in : b' ∈ AB.affineLine hAP b b := by
          rw [hmem_affLine, A.zero_mul, A.zero_add]
        have hf_in : f ∈ AB.affineLine hAP b b := by
          rw [hmem_affLine]
          change A.zero = A.add (A.mul (A.neg A.one) b) b
          rw [A.neg_mul, A.one_mul, A.neg_add_cancel]
        have hL_eq : line b' f = AB.affineLine hAP b b :=
          (AB.affineLine_spec hAP b b).1.line_eq hb'_in hf_in
            (fun h => hne_bf (congrArg Subtype.val h))
        intro p; rw [← hL_eq]; rfl
      have hbb_bh : (C.symm (b, b)).1 ∈ line b'.1 (B.horizInf hPP) := by
        by_cases hb0 : b = A.zero
        · have hbb' : C.symm (b, b) = b' := congrArg C.symm (Prod.ext hb0 rfl)
          rw [hbb']; exact refl_left b'.1 (B.horizInf hPP)
        · have hne_b : b' ≠ C.symm (b, b) := fun h => hb0 (by
            have h1 := congrArg C h; rw [C.apply_symm_apply, C.apply_symm_apply] at h1
            exact (congrArg Prod.fst h1).symm)
          have hpar : IsParallel (line b' (C.symm (b, b))) (line AB.o AB.u) := by
            have hspec := AB.horizLine_spec hAP b.1
            have h1 : b' ∈ AB.horizLine hAP b.1 := by
              rw [AB.horizLine_eq_setOf_snd hAP]
              exact congrArg Prod.snd (C.apply_symm_apply (A.zero, b))
            have h2 : C.symm (b, b) ∈ AB.horizLine hAP b.1 := by
              rw [AB.horizLine_eq_setOf_snd hAP]
              exact congrArg Prod.snd (C.apply_symm_apply (b, b))
            rw [hspec.1.line_eq h1 h2 hne_b]; exact hspec.2.2
          have hdisj : line b' (C.symm (b, b)) ∩ line AB.o AB.u = ∅ := by
            rcases (hAP.isParallel_iff ⟨_, _, hne_b, rfl⟩ AB.isLine_horizAxis).mp hpar with heq | hd
            · exfalso
              have hb'_ou : b' ∈ line AB.o AB.u := heq ▸ refl_left _ _
              have h1 : C b' ∈ C '' line AB.o AB.u := ⟨b', hb'_ou, rfl⟩
              rw [AB.coordChart_image_horizAxis hAP, C.apply_symm_apply] at h1
              exact hb0 h1
            · exact hd
          have hne_L : line b'.1 (C.symm (b, b)).1 ≠ line B.o B.u := by
            intro h
            have : b' ∈ line b' (C.symm (b, b)) ∩ line AB.o AB.u :=
              ⟨refl_left _ _, by change b'.1 ∈ line B.o B.u; rw [← h]; exact refl_left _ _⟩
            rw [hdisj] at this; exact this
          obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP.existsUnique_inter
            ⟨b'.1, (C.symm (b, b)).1, fun h => hne_b (Subtype.ext h), rfl⟩
            ⟨B.o, B.u, B.o_ne_u, rfl⟩ hne_L
          have hzI : z ∈ B.infLine hPP := by
            by_contra hz
            have : (⟨z, Set.mem_univ _, hz⟩ : B.affPlane hPP) ∈
                line b' (C.symm (b, b)) ∩ line AB.o AB.u := ⟨hz1, hz2⟩
            rw [hdisj] at this; exact this
          have hzh := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ (B.isLine_infLine hPP)
            (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.u))).unique
            ⟨hz2, hzI⟩ ⟨(B.horizInf_spec hPP).1, refl_left _ _⟩
          have hne_bh : b'.1 ≠ B.horizInf hPP := fun h => b'.2.2 (h ▸ refl_left _ _)
          exact (line_eq_of_mem (refl_left _ _) (hzh ▸ hz1) hne_bh).symm ▸ refl_right _ _
      have hΦbb_bf : Φ (C.symm (b, b)).1 ∈ line b'.1 f.1 := by
        have h1 := Φ.mem_line_iff.mpr hbb_bh
        rwa [hΦ_vert_fix b, hΦh] at h1
      have hΦbb_oe : Φ (C.symm (b, b)).1 ∈ line B.o B.e := by
        have hbb_oe : (C.symm (b, b)).1 ∈ line B.o B.e := by
          have h1 : C.symm (b, b) ∈ AB.diag hAP := by
            have h2 : C (C.symm (b, b)) ∈ C '' AB.diag hAP := by
              rw [AB.coordChart_image_diag hAP, C.apply_symm_apply]; rfl
            exact C.injective.mem_set_image.mp h2
          exact (hmem_diag _).mp h1
        have h1 : Φ (C.symm (b, b)).1 ∈ Φ '' line B.e B.o := ⟨_, by rwa [line_comm], rfl⟩
        rw [hΦ.1 B.e, line_comm] at h1; exact h1
      have hqq_bf : (C.symm (q, q)).1 ∈ line b'.1 f.1 := by
        rw [hbf_eq, hmem_affLine]
        have hq_spec : A.mul q (A.sub A.one b) = b := A.rRightDiv_mul hDiv b _
        rw [A.mul_sub, A.mul_one] at hq_spec
        have h1 : A.add (A.sub q (A.mul q b)) (A.mul q b) = A.add b (A.mul q b) :=
          congrArg (fun z => A.add z (A.mul q b)) hq_spec
        unfold NARing.sub at h1
        rw [← A.add_assoc, A.neg_add_cancel, A.add_zero, A.add_comm] at h1
        exact h1
      have hqq_oe : (C.symm (q, q)).1 ∈ line B.o B.e := by
        have h1 : C.symm (q, q) ∈ AB.diag hAP := by
          have h2 : C (C.symm (q, q)) ∈ C '' AB.diag hAP := by
            rw [AB.coordChart_image_diag hAP, C.apply_symm_apply]; rfl
          exact C.injective.mem_set_image.mp h2
        exact (hmem_diag _).mp h1
      have hne_bf_oe : line b'.1 f.1 ≠ line B.o B.e := by
        intro h
        have hf_oe : f.1 ∈ line B.o B.e := h ▸ refl_right b'.1 f.1
        have hf_diag : f ∈ AB.diag hAP := by
          rw [AffineBase.diag, B.toAffineBase_diunit hPP h4]; exact hf_oe
        have h1 : C f ∈ C '' AB.diag hAP := ⟨f, hf_diag, rfl⟩
        rw [AB.coordChart_image_diag hAP, C.apply_symm_apply] at h1
        exact he'_ne h1
      exact (hPP.existsUnique_inter ⟨b'.1, f.1, hne_bf, rfl⟩ ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩
        hne_bf_oe).unique ⟨hΦbb_bf, hΦbb_oe⟩ ⟨hqq_bf, hqq_oe⟩
    have hΦ_xy : ∀ (x : AB.diag hAP) (hx0 : x ≠ A.zero) (hx1 : x ≠ A.one) (y : AB.diag hAP),
        let q := A.rRightDiv hDiv x (fun h => hx1 (A.sub_eq_zero.mp h).symm)
        Φ (C.symm (x, y)).1 = (C.symm (q, A.mul q (A.rLeftDiv hDiv hx0 y))).1 := by
      intro x hx0 hx1 y q
      let c := A.rLeftDiv hDiv hx0 y
      have hxc : A.mul x c = y := A.mul_rLeftDiv hDiv hx0 y
      have hΦ_vert : Φ (C.symm (x, y)).1 ∈ line (C.symm (q, q)).1 (B.vertInf hPP) := by
        have hxy_xv : (C.symm (x, y)).1 ∈ line (C.symm (x, x)).1 (B.vertInf hPP) := by
          by_cases hxy : y = x
          · rw [hxy]; exact refl_left _ _
          · have hne : C.symm (x, x) ≠ C.symm (x, y) := fun h => hxy (by
              have h1 := congrArg C h; rw [C.apply_symm_apply, C.apply_symm_apply] at h1
              exact (congrArg Prod.snd h1).symm)
            have hspec := AB.vertLine_spec hAP x.1
            have h1 : C.symm (x, x) ∈ AB.vertLine hAP x.1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]
              exact congrArg Prod.fst (C.apply_symm_apply (x, x))
            have h2 : C.symm (x, y) ∈ AB.vertLine hAP x.1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]
              exact congrArg Prod.fst (C.apply_symm_apply (x, y))
            have hpar : IsParallel (line (C.symm (x, x)) (C.symm (x, y))) (line AB.o AB.w) := by
              rw [hspec.1.line_eq h1 h2 hne]; exact hspec.2.2
            have hdisj : line (C.symm (x, x)) (C.symm (x, y)) ∩ line AB.o AB.w = ∅ := by
              rcases (hAP.isParallel_iff ⟨_, _, hne, rfl⟩ AB.isLine_vertAxis).mp hpar with heq | hd
              · exfalso
                have h3 : C.symm (x, x) ∈ line AB.o AB.w := heq ▸ refl_left _ _
                have h4' : C (C.symm (x, x)) ∈ C '' line AB.o AB.w := ⟨_, h3, rfl⟩
                rw [AB.coordChart_image_vertAxis hAP, C.apply_symm_apply] at h4'
                exact hx0 h4'
              · exact hd
            have hne_L : line (C.symm (x, x)).1 (C.symm (x, y)).1 ≠ line B.o B.w := by
              intro h
              have : C.symm (x, x) ∈ line (C.symm (x, x)) (C.symm (x, y)) ∩ line AB.o AB.w :=
                ⟨refl_left _ _, by
                  change (C.symm (x, x)).1 ∈ line B.o B.w; rw [← h]; exact refl_left _ _⟩
              rw [hdisj] at this; exact this
            obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP.existsUnique_inter
              ⟨_, _, fun h => hne (Subtype.ext h), rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne_L
            have hzI : z ∈ B.infLine hPP := by
              by_contra hz
              have : (⟨z, Set.mem_univ _, hz⟩ : B.affPlane hPP) ∈
                  line (C.symm (x, x)) (C.symm (x, y)) ∩ line AB.o AB.w := ⟨hz1, hz2⟩
              rw [hdisj] at this; exact this
            have hzv := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
              (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.w))).unique
              ⟨hz2, hzI⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩
            have hne_xv : (C.symm (x, x)).1 ≠ B.vertInf hPP :=
              fun h => (C.symm (x, x)).2.2 (h ▸ refl_right _ _)
            exact (line_eq_of_mem (refl_left _ _) (hzv ▸ hz1) hne_xv).symm ▸ refl_right _ _
        have h1 := Φ.mem_line_iff.mpr hxy_xv
        rw [hΦ_diag x hx1, hΦ.2 (refl_right B.o (B.vertInf hPP))] at h1
        exact h1
      have hΦ_op : Φ (C.symm (x, y)).1 ∈ line B.o (C.symm (x, y)).1 := by
        have h1 : Φ (C.symm (x, y)).1 ∈ Φ '' line (C.symm (x, y)).1 B.o := ⟨_, refl_left _ _, rfl⟩
        rw [hΦ.1 _, line_comm] at h1; exact h1
      let t : B.affPlane hPP := C.symm (q, A.mul q c)
      have hq0 : q ≠ A.zero := fun h => hx0 (by
        have h1 := A.rRightDiv_mul hDiv x (fun h1 => hx1 (A.sub_eq_zero.mp h1).symm)
        rw [show A.rRightDiv hDiv x _ = q from rfl, h, A.zero_mul] at h1; exact h1.symm)
      have ht_vert : t.1 ∈ line (C.symm (q, q)).1 (B.vertInf hPP) := by
        by_cases hqc : A.mul q c = q
        · have : t = C.symm (q, q) := by simp only [t, hqc]
          rw [this]; exact refl_left _ _
        · have hne : C.symm (q, q) ≠ t := fun h => hqc (by
            have h1 := congrArg C h; rw [C.apply_symm_apply, C.apply_symm_apply] at h1
            exact (congrArg Prod.snd h1).symm)
          have hspec := AB.vertLine_spec hAP q.1
          have h1 : C.symm (q, q) ∈ AB.vertLine hAP q.1 := by
            rw [AB.vertLine_eq_setOf_fst hAP]
            exact congrArg Prod.fst (C.apply_symm_apply (q, q))
          have h2 : t ∈ AB.vertLine hAP q.1 := by
            rw [AB.vertLine_eq_setOf_fst hAP]
            exact congrArg Prod.fst (C.apply_symm_apply (q, A.mul q c))
          have hpar : IsParallel (line (C.symm (q, q)) t) (line AB.o AB.w) := by
            rw [hspec.1.line_eq h1 h2 hne]; exact hspec.2.2
          have hdisj : line (C.symm (q, q)) t ∩ line AB.o AB.w = ∅ := by
            rcases (hAP.isParallel_iff ⟨_, _, hne, rfl⟩ AB.isLine_vertAxis).mp hpar with heq | hd
            · exfalso
              have h3 : C.symm (q, q) ∈ line AB.o AB.w := heq ▸ refl_left _ _
              have h4' : C (C.symm (q, q)) ∈ C '' line AB.o AB.w := ⟨_, h3, rfl⟩
              rw [AB.coordChart_image_vertAxis hAP, C.apply_symm_apply] at h4'
              exact hq0 h4'
            · exact hd
          have hne_L : line (C.symm (q, q)).1 t.1 ≠ line B.o B.w := by
            intro h
            have : C.symm (q, q) ∈ line (C.symm (q, q)) t ∩ line AB.o AB.w :=
              ⟨refl_left _ _, by
                change (C.symm (q, q)).1 ∈ line B.o B.w; rw [← h]; exact refl_left _ _⟩
            rw [hdisj] at this; exact this
          obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP.existsUnique_inter
            ⟨_, _, fun h => hne (Subtype.ext h), rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne_L
          have hzI : z ∈ B.infLine hPP := by
            by_contra hz
            have : (⟨z, Set.mem_univ _, hz⟩ : B.affPlane hPP) ∈
                line (C.symm (q, q)) t ∩ line AB.o AB.w := ⟨hz1, hz2⟩
            rw [hdisj] at this; exact this
          have hzv := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
            (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.w))).unique
            ⟨hz2, hzI⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩
          have hne_qv : (C.symm (q, q)).1 ≠ B.vertInf hPP :=
            fun h => (C.symm (q, q)).2.2 (h ▸ refl_right _ _)
          exact (line_eq_of_mem (refl_left _ _) (hzv ▸ hz1) hne_qv).symm ▸ refl_right _ _
      have ht_op : t.1 ∈ line B.o (C.symm (x, y)).1 := by
        have ho_in : AB.o ∈ AB.affineLine hAP c A.zero := by
          have : AB.o = C.symm (A.zero, A.zero) := by
            apply C.injective; rw [C.apply_symm_apply, AB.coordChart_o hAP]; rfl
          rw [this, hmem_affLine, A.zero_mul, A.add_zero]
        have hp_in : C.symm (x, y) ∈ AB.affineLine hAP c A.zero := by
          rw [hmem_affLine, hxc, A.add_zero]
        have ht_in : t ∈ AB.affineLine hAP c A.zero := by
          rw [hmem_affLine, A.add_zero]
        have hne_op : AB.o ≠ C.symm (x, y) := fun h => hx0 (by
          have h1 := congrArg C h; rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1
          exact (congrArg Prod.fst h1).symm)
        have hL_eq : line AB.o (C.symm (x, y)) = AB.affineLine hAP c A.zero :=
          (AB.affineLine_spec hAP c A.zero).1.line_eq ho_in hp_in hne_op
        rw [← hL_eq] at ht_in; exact ht_in
      have hne_qv_op : line (C.symm (q, q)).1 (B.vertInf hPP) ≠ line B.o (C.symm (x, y)).1 := by
        intro h
        have hv_op : B.vertInf hPP ∈ line B.o (C.symm (x, y)).1 := h ▸ refl_right _ _
        have hline_op : line B.o (C.symm (x, y)).1 = line B.o B.w := by
          rw [← hline_ov]
          exact (line_eq_of_mem (refl_left _ _) hv_op (B.vertInf_ne_o hPP).symm).symm
        have hp_ow : C.symm (x, y) ∈ line AB.o AB.w := by
          change (C.symm (x, y)).1 ∈ line B.o B.w
          rw [← hline_op]; exact refl_right _ _
        have h1 : C (C.symm (x, y)) ∈ C '' line AB.o AB.w := ⟨_, hp_ow, rfl⟩
        rw [AB.coordChart_image_vertAxis hAP, C.apply_symm_apply] at h1
        exact hx0 h1
      exact (hPP.existsUnique_inter
        ⟨(C.symm (q, q)).1, B.vertInf hPP, fun h => (C.symm (q, q)).2.2 (h ▸ refl_right _ _), rfl⟩
        ⟨B.o, _, fun h => hx0 (by
          have h1 := congrArg C (Subtype.ext h : AB.o = C.symm (x, y))
          rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1
          exact (congrArg Prod.fst h1).symm), rfl⟩ hne_qv_op).unique
        ⟨hΦ_vert, hΦ_op⟩ ⟨ht_vert, ht_op⟩
    have hkey : ∀ (x : AB.diag hAP) (hx0 : x ≠ A.zero) (hx1 : x ≠ A.one) (b : AB.diag hAP),
        let q := A.rRightDiv hDiv x (fun h => hx1 (A.sub_eq_zero.mp h).symm)
        A.mul q (A.rLeftDiv hDiv hx0 b) = A.add (A.mul q b) b := by
      intro x hx0 hx1 b q
      let b' : B.affPlane hPP := C.symm (A.zero, b)
      let a' : B.affPlane hPP := C.symm (A.one, A.add A.one b)
      let p : B.affPlane hPP := C.symm (x, A.add x b)
      have hΦe_inf : Φ B.e ∈ B.infLine hPP := by
        have he_wh : B.e ∈ line B.w (B.horizInf hPP) := by
          have h1 := (B.horizInf_spec hPP).2
          have hwh : B.w ≠ B.horizInf hPP := fun h => B.w_not_mem_infLine hPP (h ▸ refl_left _ _)
          exact (line_eq_of_mem (refl_left B.w B.e) h1 hwh).symm ▸ refl_right B.w B.e
        have hΦe_wf : Φ B.e ∈ line B.w f.1 := by
          have h1 := Φ.mem_line_iff.mpr he_wh
          have hΦw : Φ B.w = B.w := hΦ.2 (hline_ov ▸ refl_right B.o B.w)
          rwa [hΦw, hΦh] at h1
        have hΦe_oe : Φ B.e ∈ line B.o B.e := by
          have h1 : Φ B.e ∈ Φ '' line B.e B.o := ⟨B.e, refl_left B.e B.o, rfl⟩
          rw [hΦ.1 B.e, line_comm] at h1; exact h1
        by_contra hnot
        let r : B.affPlane hPP := ⟨Φ B.e, Set.mem_univ _, hnot⟩
        have hr_oe : r ∈ AB.affineLine hAP A.one A.zero := by
          change r ∈ AB.affineLine hAP (AB.eDiag hAP) (AB.oDiag hAP)
          rw [AB.affineLine_e_o hAP]
          exact (hmem_diag r).mpr hΦe_oe
        have hr_wf : r ∈ AB.affineLine hAP A.one A.one := by
          have hw_in : AB.w ∈ AB.affineLine hAP A.one A.one := by
            have : AB.w = C.symm (A.zero, A.one) := by
              apply C.injective; rw [C.apply_symm_apply, AB.coordChart_w hAP]; rfl
            rw [this, hmem_affLine, A.zero_mul, A.zero_add]
          have hf_in : f ∈ AB.affineLine hAP A.one A.one := by
            rw [hmem_affLine, A.mul_one, A.neg_add_cancel]
          have hwf : AB.w ≠ f := fun h => he'_ne (by
            have h1 := congrArg C h; rw [AB.coordChart_w hAP, C.apply_symm_apply] at h1
            exact (congrArg Prod.fst h1).symm)
          have hL : line AB.w f = AB.affineLine hAP A.one A.one :=
            (AB.affineLine_spec hAP A.one A.one).1.line_eq hw_in hf_in hwf
          exact hL ▸ hΦe_wf
        have hrx := (hmem_affLine A.one A.zero (C r).1 (C r).2).mp (by rwa [C.symm_apply_apply])
        have hrx2 := (hmem_affLine A.one A.one (C r).1 (C r).2).mp (by rwa [C.symm_apply_apply])
        rw [A.mul_one, A.add_zero] at hrx
        rw [A.mul_one] at hrx2
        have h1 : A.add (C r).1 A.zero = A.add (C r).1 A.one :=
          (A.add_zero (C r).1).trans (hrx.symm.trans hrx2)
        exact A.zero_ne_one (A.add_left_cancel h1)
      have hΦa'_inf : Φ a'.1 ∈ B.infLine hPP := by
        have ha'_ev : a'.1 ∈ line B.e (B.vertInf hPP) := by
          have ha'_ue : a'.1 ∈ line B.u B.e := by
            have hspec := AB.vertLine_spec hAP (A.one).1
            have hu_in : AB.u ∈ AB.vertLine hAP (A.one).1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]
              exact congrArg Prod.fst (AB.coordChart_u hAP)
            have he_in : AB.diunit hAP ∈ AB.vertLine hAP (A.one).1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]
              exact congrArg Prod.fst (AB.coordChart_diag hAP (AB.eDiag hAP))
            have ha'_in : a' ∈ AB.vertLine hAP (A.one).1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]
              exact congrArg Prod.fst (C.apply_symm_apply _)
            have hue : AB.u ≠ AB.diunit hAP := fun h =>
              B.e_ne_u (congrArg Subtype.val (B.toAffineBase_diunit hPP h4 ▸ h.symm))
            have hL : line AB.u (AB.diunit hAP) = AB.vertLine hAP (A.one).1 :=
              hspec.1.line_eq hu_in he_in hue
            have : a' ∈ line AB.u (AB.diunit hAP) := hL ▸ ha'_in
            rw [B.toAffineBase_diunit hPP h4] at this; exact this
          have hev : B.e ≠ B.vertInf hPP := fun h => B.e_not_mem_infLine hPP (h ▸ refl_right _ _)
          exact (line_eq_of_mem (refl_right B.u B.e) (B.vertInf_spec hPP).2 hev).symm ▸ ha'_ue
        have h1 := Φ.mem_line_iff.mpr ha'_ev
        rw [hΦ.2 (refl_right B.o (B.vertInf hPP))] at h1
        have hne_ev : Φ B.e ≠ B.vertInf hPP := fun h => B.e_not_mem_infLine hPP (by
          have h2 : Φ B.e = Φ (B.vertInf hPP) :=
            h.trans (hΦ.2 (refl_right B.o (B.vertInf hPP))).symm
          exact Φ.injective h2 ▸ refl_right _ _)
        rw [(B.isLine_infLine hPP).line_eq hΦe_inf (refl_right _ _) hne_ev] at h1
        exact h1
      have hΦa'_oa' : Φ a'.1 ∈ line B.o a'.1 := by
        have h1 : Φ a'.1 ∈ Φ '' line a'.1 B.o := ⟨a'.1, refl_left _ _, rfl⟩
        rw [hΦ.1 a'.1, line_comm] at h1; exact h1
      have hΦp_mem : Φ p.1 ∈ line b'.1 (Φ a'.1) := by
        have hp_ba' : p.1 ∈ line b'.1 a'.1 := by
          have hb'_in : b' ∈ AB.affineLine hAP A.one b := by
            rw [hmem_affLine, A.zero_mul, A.zero_add]
          have ha'_in : a' ∈ AB.affineLine hAP A.one b := by
            rw [hmem_affLine, A.one_mul]
          have hp_in : p ∈ AB.affineLine hAP A.one b := by
            rw [hmem_affLine, A.mul_one]
          have hne : b' ≠ a' := fun h => A.zero_ne_one (by
            have h1 := congrArg C h; rw [C.apply_symm_apply, C.apply_symm_apply] at h1
            exact congrArg Prod.fst h1)
          have hL : line b' a' = AB.affineLine hAP A.one b :=
            (AB.affineLine_spec hAP A.one b).1.line_eq hb'_in ha'_in hne
          rw [← hL] at hp_in; exact hp_in
        have h1 := Φ.mem_line_iff.mpr hp_ba'
        rwa [hΦ_vert_fix b] at h1
      have hΦp_aff : C.symm (q, A.mul q (A.rLeftDiv hDiv hx0 (A.add x b))) ∈
          AB.affineLine hAP (A.add A.one b) b := by
        let r : B.affPlane hPP := C.symm (q, A.mul q (A.rLeftDiv hDiv hx0 (A.add x b)))
        have hr_in : r.1 ∈ line b'.1 (Φ a'.1) := (hΦ_xy x hx0 hx1 (A.add x b)) ▸ hΦp_mem
        have hoa' : AB.o ≠ a' := fun h => A.zero_ne_one (by
          have h1 := congrArg C h; rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1
          exact congrArg Prod.fst h1)
        have hL0 : line AB.o a' = AB.affineLine hAP (A.add A.one b) A.zero := by
          have ho_in : AB.o ∈ AB.affineLine hAP (A.add A.one b) A.zero := by
            have : AB.o = C.symm (A.zero, A.zero) := by
              apply C.injective; rw [C.apply_symm_apply, AB.coordChart_o hAP]; rfl
            rw [this, hmem_affLine, A.zero_mul, A.add_zero]
          have ha'_in : a' ∈ AB.affineLine hAP (A.add A.one b) A.zero := by
            rw [hmem_affLine, A.one_mul, A.add_zero]
          exact (AB.affineLine_spec hAP (A.add A.one b) A.zero).1.line_eq ho_in ha'_in hoa'
        have hpar : IsParallel (AB.affineLine hAP (A.add A.one b) b) (line AB.o a') := by
          rw [hL0]
          exact hAP.isParallel_trans (AB.affineLine_spec hAP _ _).1 (AB.isLine_slopeLine hAP _)
            (AB.affineLine_spec hAP _ _).1 (AB.affineLine_spec hAP _ _).2.2
            (AB.affineLine_spec hAP _ _).2.2.symm
        by_cases hrb' : r = b'
        · change r ∈ _
          rw [hrb', hmem_affLine, A.zero_mul, A.zero_add]
        · have hpar2 : IsParallel (line b' r) (line AB.o a') := by
            rw [hAP.isParallel_iff ⟨b', r, Ne.symm hrb', rfl⟩ ⟨AB.o, a', hoa', rfl⟩]
            by_cases heq : line b' r = line AB.o a'
            · exact Or.inl heq
            · right
              ext ⟨z, hz⟩
              simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
                Set.mem_empty_iff_false, iff_false, not_and]
              intro hz1 hz2
              have hne_L : line b'.1 r.1 ≠ line B.o a'.1 := by
                intro h; apply heq
                ext ⟨w, hw⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
                exact Set.ext_iff.mp h w
              have hline_br : line b'.1 r.1 = line b'.1 (Φ a'.1) :=
                line_eq_of_mem (refl_left _ _) hr_in (fun h => hrb' (Subtype.ext h.symm))
              have hz_eq := (hPP.existsUnique_inter
                ⟨b'.1, r.1, fun h => hrb' (Subtype.ext h.symm), rfl⟩
                ⟨B.o, a'.1, fun h => hoa' (Subtype.ext h), rfl⟩ hne_L).unique
                ⟨hz1, hz2⟩ ⟨hline_br ▸ refl_right _ _, hΦa'_oa'⟩
              exact hz.2 (hz_eq ▸ hΦa'_inf)
          have hb'_in : b' ∈ AB.affineLine hAP (A.add A.one b) b := by
            rw [hmem_affLine, A.zero_mul, A.zero_add]
          have hL_eq : line b' r = AB.affineLine hAP (A.add A.one b) b := by
            have h1 := parallelThrough_unique hAP ⟨AB.o, a', hoa', rfl⟩
              ⟨b', r, Ne.symm hrb', rfl⟩ (refl_left b' r) hpar2
            have h2 := parallelThrough_unique hAP ⟨AB.o, a', hoa', rfl⟩
              (AB.affineLine_spec hAP _ _).1 hb'_in hpar
            exact h1.trans h2.symm
          exact hL_eq ▸ refl_right b' r
      rw [hmem_affLine] at hΦp_aff
      have hld : A.rLeftDiv hDiv hx0 (A.add x b) = A.add A.one (A.rLeftDiv hDiv hx0 b) := by
        rw [A.rLeftDiv_add hDiv hx0 x b, ← A.rLeftDiv_unique hDiv hx0 (A.mul_one x)]
      rw [hld, A.left_distrib, A.mul_one, A.left_distrib, A.mul_one, ← A.add_assoc] at hΦp_aff
      exact A.add_left_cancel hΦp_aff
    intro z hz
    by_cases hz1 : z = A.one
    · refine ⟨A.one, fun s => by rw [hz1, A.one_mul, A.one_mul]⟩
    · let z' := A.rRightDiv hDiv A.one hz
      refine ⟨z', fun s => ?_⟩
      let x := A.sub A.one z
      have hx0 : x ≠ A.zero := fun h => hz1 (A.sub_eq_zero.mp h).symm
      have hx1 : x ≠ A.one := fun h => hz (by
        have h1 : A.add (A.sub A.one z) z = A.add A.one z := congrArg (fun w => A.add w z) h
        unfold NARing.sub at h1
        rw [← A.add_assoc, A.neg_add_cancel, A.add_zero] at h1
        have h2 : A.add A.one A.zero = A.add A.one z := by rw [A.add_zero]; exact h1
        exact (A.add_left_cancel h2).symm)
      have h1x : A.sub A.one x = z := by
        simp only [x, NARing.sub]
        have hneg : A.neg (A.add A.one (A.neg z)) = A.add z (A.neg A.one) := by
          apply (A.neg_unique _).symm
          rw [A.add_comm z (A.neg A.one), A.add_assoc, ← A.add_assoc A.one,
              A.add_comm (A.neg z) (A.neg A.one), A.add_assoc A.one, A.add_neg_cancel,
              A.zero_add, A.neg_add_cancel]
        rw [hneg, A.add_comm z (A.neg A.one), A.add_assoc, A.add_neg_cancel, A.zero_add]
      let q := A.rRightDiv hDiv x (fun h => hx1 (A.sub_eq_zero.mp h).symm)
      have hq_eq : q = A.sub z' A.one :=
        (A.rRightDiv_unique hDiv (fun h => hx1 (A.sub_eq_zero.mp h).symm) (by
          rw [h1x, A.sub_mul, A.rRightDiv_mul hDiv A.one hz, A.one_mul])).symm
      have hk := hkey x hx0 hx1 (A.mul x s)
      have hld : A.rLeftDiv hDiv hx0 (A.mul x s) = s := (A.rLeftDiv_unique hDiv hx0 rfl).symm
      rw [hld] at hk
      change A.mul q s = A.add (A.mul q (A.mul x s)) (A.mul x s) at hk
      rw [hq_eq, A.sub_mul, A.one_mul, A.sub_mul, A.one_mul] at hk
      have hxs : A.mul x s = A.sub s (A.mul z s) := by
        unfold x; rw [A.sub_mul, A.one_mul]
      rw [hxs, A.mul_sub] at hk
      unfold NARing.sub at hk
      rw [← A.add_assoc, A.neg_add_cancel, A.add_zero] at hk
      have hneg_eq : A.neg s = A.neg (A.mul z' (A.mul z s)) := A.add_left_cancel hk
      have hadd1 : A.add s (A.neg (A.mul z' (A.mul z s))) = A.zero := by
        rw [← hneg_eq, A.add_neg_cancel]
      have hadd2 : A.add (A.mul z' (A.mul z s)) (A.neg (A.mul z' (A.mul z s))) = A.zero :=
        A.add_neg_cancel _
      exact A.add_right_cancel (hadd2.trans hadd1.symm)
  tfae_have 1 → 2 := by
    intro hAlt
    have h14 := ((B.ternar_isAlt_shears_tfae hPP h4).out 1 2).mp hAlt
    refine ⟨h14.1, h14.2.2, ?_⟩
    -- Build `Φ : LinerEquiv P P` with `Φ h = f` and `Φ v = v`, then conjugate `(h, infLine)`
    let A := M.toBiloop.toNARing hAlt.2.1 hAlt.2.2.1
    have hDiv : A.IsDivision := M.toBiloop.toNARing_isDivision hAlt.2.1 hAlt.2.2.1
    have hA_alt : A.IsAlt := hAlt.2.2.2
    obtain ⟨hUI, hinv_ne, hleft_inv, hright_inv⟩ := NARing.IsAlt.inv_props hA_alt hDiv
    let e' : AB.diag hAP := A.neg A.one
    let f : B.affPlane hPP := C.symm (e', A.zero)
    have hline_ov : line B.o (B.vertInf hPP) = line B.o B.w := B.line_o_vertInf hPP
    have hline_oh : line B.o (B.horizInf hPP) = line B.o B.u := B.line_o_horizInf hPP
    have he'_ne : e' ≠ A.zero := fun h => A.zero_ne_one (by
      have h1 := A.add_neg_cancel A.one
      rw [show A.neg A.one = A.zero from h, A.add_zero] at h1; exact h1.symm)
    have hmem_affLine : ∀ (a b x y : AB.diag hAP),
        C.symm (x, y) ∈ AB.affineLine hAP a b ↔ y = A.add (A.mul x a) b := by
      intro a b x y
      rw [AB.fromCoord_mem_affineLine_iff hAP]
      change y = M.T x a b ↔ y = M.plus (M.dot x a) b
      rw [(hAlt.1 x a b).1]
    have hfv_ne : f.1 ≠ B.vertInf hPP := fun h => f.2.2 (h ▸ refl_right _ _)
    have hev_ne : B.e ≠ B.vertInf hPP := fun h => B.e_not_mem_infLine hPP (h ▸ refl_right _ _)
    -- `g x = (1 - x)⁻¹ - 1` and `gInv y = 1 - (y + 1)⁻¹`
    let g : ∀ (x : AB.diag hAP), x ≠ A.one → AB.diag hAP := fun x hx1 =>
      A.sub (A.mulInv hUI (fun h => hx1 (A.sub_eq_zero.mp h).symm)) A.one
    let gInv : ∀ (y : AB.diag hAP), y ≠ e' → AB.diag hAP := fun y hye =>
      A.sub A.one (A.mulInv hUI (fun h => hye (A.neg_unique (A.add_comm y A.one ▸ h))))
    have hg_ne_zero : ∀ (x : AB.diag hAP) (hx0 : x ≠ A.zero) (hx1 : x ≠ A.one),
        g x hx1 ≠ A.zero := by
      intro x hx0 hx1 h0
      have h1 : A.mulInv hUI (fun h => hx1 (A.sub_eq_zero.mp h).symm) = A.one :=
        A.sub_eq_zero.mp h0
      have h2 := A.mul_mulInv hUI (fun h => hx1 (A.sub_eq_zero.mp h).symm)
      rw [h1, A.mul_one] at h2
      have h3 : A.add (A.sub A.one x) x = A.add A.one x := congrArg (fun z => A.add z x) h2
      unfold NARing.sub at h3
      rw [← A.add_assoc, A.neg_add_cancel, A.add_zero] at h3
      exact hx0 (A.add_left_cancel ((A.add_zero A.one).trans h3)).symm
    have hg_ne_e' : ∀ (x : AB.diag hAP) (hx1 : x ≠ A.one), g x hx1 ≠ e' := by
      intro x hx1 h0
      have h1 : A.add (g x hx1) A.one = A.add e' A.one := congrArg (fun z => A.add z A.one) h0
      unfold g NARing.sub e' at h1
      rw [← A.add_assoc, A.neg_add_cancel, A.add_zero] at h1
      exact hinv_ne _ _ h1
    have hgInv_ne_zero : ∀ (y : AB.diag hAP) (hy0 : y ≠ A.zero) (hye : y ≠ e'),
        gInv y hye ≠ A.zero := by
      intro y hy0 hye h0
      have h1 : A.one = A.mulInv hUI (fun h => hye (A.neg_unique (A.add_comm y A.one ▸ h))) :=
        A.sub_eq_zero.mp h0
      have h2 := A.mul_mulInv hUI (fun h => hye (A.neg_unique (A.add_comm y A.one ▸ h)))
      rw [← h1, A.mul_one] at h2
      exact hy0 (A.add_right_cancel (h2.trans (A.zero_add A.one).symm))
    have hgInv_ne_one : ∀ (y : AB.diag hAP) (hye : y ≠ e'), gInv y hye ≠ A.one := by
      intro y hye h0
      have hy1 : A.add y A.one ≠ A.zero := fun h => hye (A.neg_unique (A.add_comm y A.one ▸ h))
      have h1 : A.add (gInv y hye) (A.mulInv hUI hy1) = A.add A.one (A.mulInv hUI hy1) :=
        congrArg (fun z => A.add z (A.mulInv hUI hy1)) h0
      unfold gInv NARing.sub at h1
      rw [← A.add_assoc, A.neg_add_cancel, A.add_zero] at h1
      exact hinv_ne _ hy1 (A.add_left_cancel ((A.add_zero A.one).trans h1)).symm
    have hgInv_g : ∀ (x : AB.diag hAP) (hx1 : x ≠ A.one),
        gInv (g x hx1) (hg_ne_e' x hx1) = x := by
      intro x hx1
      have h1 : A.add (g x hx1) A.one = A.mulInv hUI (fun h => hx1 (A.sub_eq_zero.mp h).symm) := by
        unfold g NARing.sub; rw [← A.add_assoc, A.neg_add_cancel, A.add_zero]
      have h2 : A.mulInv hUI (fun h => hg_ne_e' x hx1 (A.neg_unique (A.add_comm _ A.one ▸ h))) =
          A.sub A.one x := by
        apply (A.mulInv_unique hUI _ _ _).symm
        · rw [h1]; exact A.mulInv_mul hUI _
        · rw [h1]; exact A.mul_mulInv hUI _
      unfold gInv; rw [h2]
      unfold NARing.sub
      have hneg : A.neg (A.add A.one (A.neg x)) = A.add x (A.neg A.one) := by
        apply (A.neg_unique _).symm
        rw [A.add_comm x (A.neg A.one), A.add_assoc, ← A.add_assoc A.one,
            A.add_comm (A.neg x) (A.neg A.one), A.add_assoc A.one, A.add_neg_cancel,
            A.zero_add, A.neg_add_cancel]
      rw [hneg, A.add_comm x (A.neg A.one), A.add_assoc, A.add_neg_cancel, A.zero_add]
    have hg_gInv : ∀ (y : AB.diag hAP) (hye : y ≠ e'),
        g (gInv y hye) (hgInv_ne_one y hye) = y := by
      intro y hye
      have hy1 : A.add y A.one ≠ A.zero := fun h => hye (A.neg_unique (A.add_comm y A.one ▸ h))
      have h1 : A.sub A.one (gInv y hye) = A.mulInv hUI hy1 := by
        let u := A.mulInv hUI hy1
        unfold gInv NARing.sub
        have hneg : A.neg (A.add A.one (A.neg u)) = A.add u (A.neg A.one) := by
          apply (A.neg_unique _).symm
          rw [A.add_comm u (A.neg A.one), A.add_assoc, ← A.add_assoc A.one,
              A.add_comm (A.neg u) (A.neg A.one), A.add_assoc A.one,
              A.add_neg_cancel, A.zero_add, A.neg_add_cancel]
        change A.add A.one (A.neg (A.add A.one (A.neg u))) = u
        rw [hneg, A.add_comm u (A.neg A.one), A.add_assoc, A.add_neg_cancel, A.zero_add]
      have h2 : A.mulInv hUI (fun h => hgInv_ne_one y hye (A.sub_eq_zero.mp h).symm) =
          A.add y A.one := by
        apply (A.mulInv_unique hUI _ _ _).symm
        · rw [h1]; exact A.mulInv_mul hUI _
        · rw [h1]; exact A.mul_mulInv hUI _
      unfold g; rw [h2]; unfold NARing.sub
      rw [← A.add_assoc, A.add_neg_cancel, A.add_zero]
    have hg_line : ∀ (x : AB.diag hAP) (hx0 : x ≠ A.zero) (hx1 : x ≠ A.one)
        (a b : AB.diag hAP),
        A.mul (g x hx1) (A.mul (A.mulInv hUI hx0) (A.add (A.mul x a) b)) =
          A.add (A.mul (g x hx1) (A.add a b)) b := by
      intro x hx0 hx1 a b
      have h1x : A.sub A.one x ≠ A.zero := fun h => hx1 (A.sub_eq_zero.mp h).symm
      have hstep : A.mul (A.mulInv hUI h1x) (A.mul (A.mulInv hUI hx0) b) =
          A.add (A.mul (A.mulInv hUI h1x) b) (A.mul (A.mulInv hUI hx0) b) := by
        apply hDiv.mul_left_cancel h1x
        rw [hright_inv _ h1x, A.left_distrib, hright_inv _ h1x, A.sub_mul, A.one_mul,
            hright_inv _ hx0]
        unfold NARing.sub
        rw [A.add_comm (A.mul (A.mulInv hUI hx0) b) (A.neg b), A.add_assoc, A.add_neg_cancel,
            A.zero_add]
      have hgb : A.mul (g x hx1) (A.mul (A.mulInv hUI hx0) b) =
          A.add (A.mul (g x hx1) b) b := by
        unfold g
        rw [A.sub_mul, A.one_mul, hstep, A.sub_mul, A.one_mul]
        unfold NARing.sub
        rw [← A.add_assoc, A.add_neg_cancel, A.add_zero, ← A.add_assoc, A.neg_add_cancel,
            A.add_zero]
      rw [A.left_distrib, hleft_inv x hx0 a, A.left_distrib, hgb, A.left_distrib, A.add_assoc]
    -- Helper: unique infinity point of a line `L ≠ infLine`,
    -- and unique intersection of `line o p` with `line f v`
    have ho_not_fv : B.o ∉ line f.1 (B.vertInf hPP) := by
      intro ho_fv
      have hne_ou_fv : line B.o B.u ≠ line f.1 (B.vertInf hPP) := fun h2 =>
        B.vertInf_ne_o hPP ((hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
          ⟨B.o, B.w, B.o_ne_w, rfl⟩ (fun h3 => B.isTriangle.not_mem_line_bc
            (h3 ▸ refl_right B.o B.u))).unique
          ⟨h2 ▸ refl_right _ _, (B.vertInf_spec hPP).1⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
      have hf_ou : f.1 ∈ line B.o B.u := by
        have h2 : C f ∈ C '' line AB.o AB.u := by
          rw [AB.coordChart_image_horizAxis hAP, C.apply_symm_apply]; rfl
        exact C.injective.mem_set_image.mp h2
      have hof : B.o = f.1 := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
        ⟨f.1, B.vertInf hPP, hfv_ne, rfl⟩ hne_ou_fv).unique
        ⟨refl_left B.o B.u, ho_fv⟩ ⟨hf_ou, refl_left _ _⟩
      exact he'_ne (by
        have h3 := congrArg C (Subtype.ext hof.symm : f = AB.o)
        rw [C.apply_symm_apply, AB.coordChart_o hAP] at h3; exact congrArg Prod.fst h3)
    have ho_not_ev : B.o ∉ line B.e (B.vertInf hPP) := fun ho_ev =>
      B.e_not_mem_ow (by
        have h1 : line B.e (B.vertInf hPP) = line B.o (B.vertInf hPP) :=
          line_eq_of_mem ho_ev (refl_right _ _) (B.vertInf_ne_o hPP).symm |>.symm
        rw [hline_ov] at h1; exact h1 ▸ refl_left _ _)
    -- Map `a : AB.diag hAP` to the infinity point `infPt a` of `L_{a, 0}`
    have hinfPt_ex : ∀ a : AB.diag hAP,
        ∃ z, z ∈ line B.o (C.symm (A.one, a)).1 ∧ z ∈ B.infLine hPP := fun a =>
      (hPP.existsUnique_inter
        ⟨B.o, (C.symm (A.one, a)).1, fun h => A.zero_ne_one (by
          have h1 := congrArg C (Subtype.ext h : AB.o = C.symm (A.one, a))
          rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1
          exact congrArg Prod.fst h1), rfl⟩
        (B.isLine_infLine hPP)
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))).exists
    let infPt : AB.diag hAP → P := fun a => Classical.choose (hinfPt_ex a)
    have hinfPt_spec : ∀ a : AB.diag hAP,
        infPt a ∈ line B.o (C.symm (A.one, a)).1 ∧ infPt a ∈ B.infLine hPP := fun a =>
      Classical.choose_spec (hinfPt_ex a)
    have hinfPt_ne_v : ∀ a : AB.diag hAP, infPt a ≠ B.vertInf hPP := by
      intro a h
      have hv_in : B.vertInf hPP ∈ line B.o (C.symm (A.one, a)).1 := h ▸ (hinfPt_spec a).1
      have h1 : line B.o (C.symm (A.one, a)).1 = line B.o B.w := by
        rw [← hline_ov]
        exact (line_eq_of_mem (refl_left _ _) hv_in (B.vertInf_ne_o hPP).symm).symm
      have h2 : C.symm (A.one, a) ∈ line AB.o AB.w := by
        change (C.symm (A.one, a)).1 ∈ line B.o B.w
        rw [← h1]; exact refl_right _ _
      have h3 : C (C.symm (A.one, a)) ∈ C '' line AB.o AB.w := ⟨_, h2, rfl⟩
      rw [AB.coordChart_image_vertAxis hAP, C.apply_symm_apply] at h3
      exact A.zero_ne_one h3.symm
    have hinfPt_inj : Function.Injective infPt := by
      intro a₁ a₂ h
      have h1 : infPt a₁ ∈ line B.o (C.symm (A.one, a₁)).1 := (hinfPt_spec a₁).1
      have h2 : infPt a₁ ∈ line B.o (C.symm (A.one, a₂)).1 := h ▸ (hinfPt_spec a₂).1
      have ho_ne : B.o ≠ infPt a₁ := fun h0 => B.o_not_mem_infLine hPP (h0 ▸ (hinfPt_spec a₁).2)
      have hL : line B.o (C.symm (A.one, a₁)).1 = line B.o (C.symm (A.one, a₂)).1 :=
        (line_eq_of_mem (refl_left _ _) h1 ho_ne).symm.trans
          (line_eq_of_mem (refl_left _ _) h2 ho_ne)
      have hmem : C.symm (A.one, a₁) ∈ AB.affineLine hAP a₂ A.zero := by
        have hL2 : line AB.o (C.symm (A.one, a₂)) = AB.affineLine hAP a₂ A.zero := by
          have ho_in : AB.o ∈ AB.affineLine hAP a₂ A.zero := by
            have : AB.o = C.symm (A.zero, A.zero) := by
              apply C.injective; rw [C.apply_symm_apply, AB.coordChart_o hAP]; rfl
            rw [this, hmem_affLine, A.zero_mul, A.add_zero]
          have ha_in : C.symm (A.one, a₂) ∈ AB.affineLine hAP a₂ A.zero := by
            rw [hmem_affLine, A.one_mul, A.add_zero]
          exact (AB.affineLine_spec hAP a₂ A.zero).1.line_eq ho_in ha_in
            (fun h0 => A.zero_ne_one (by
            have h3 := congrArg C h0; rw [AB.coordChart_o hAP, C.apply_symm_apply] at h3
            exact congrArg Prod.fst h3))
        have : C.symm (A.one, a₁) ∈ line AB.o (C.symm (A.one, a₂)) := by
          change (C.symm (A.one, a₁)).1 ∈ line B.o (C.symm (A.one, a₂)).1
          rw [← hL]; exact refl_right _ _
        rwa [hL2] at this
      rw [hmem_affLine, A.one_mul, A.add_zero] at hmem
      exact hmem
    have hinfPt_surj : ∀ p ∈ B.infLine hPP, p ≠ B.vertInf hPP → ∃ a : AB.diag hAP, infPt a = p := by
      intro p hpI hpv
      have hne : line B.o p ≠ line B.e (B.vertInf hPP) := fun h => ho_not_ev (h ▸ refl_left _ _)
      obtain ⟨q, ⟨hq_op, hq_ev⟩, -⟩ := hPP.existsUnique_inter
        ⟨B.o, p, fun h => B.o_not_mem_infLine hPP (h ▸ hpI), rfl⟩
        ⟨B.e, B.vertInf hPP, hev_ne, rfl⟩ hne
      have hqI : q ∉ B.infLine hPP := fun h => hpv (by
        have hqp := (hPP.existsUnique_inter
          ⟨B.o, p, fun h1 => B.o_not_mem_infLine hPP (h1 ▸ hpI), rfl⟩
          (B.isLine_infLine hPP) (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left _ _))).unique
          ⟨hq_op, h⟩ ⟨refl_right _ _, hpI⟩
        have hqv := (hPP.existsUnique_inter ⟨B.e, B.vertInf hPP, hev_ne, rfl⟩
          (B.isLine_infLine hPP) (fun h1 => B.e_not_mem_infLine hPP (h1 ▸ refl_left _ _))).unique
          ⟨hq_ev, h⟩ ⟨refl_right _ _, refl_right _ _⟩
        exact hqp.symm.trans hqv)
      let q' : B.affPlane hPP := ⟨q, Set.mem_univ _, hqI⟩
      have hqx : (C q').1 = A.one := by
        have hspec := AB.vertLine_spec hAP (A.one).1
        have hu_in : AB.u ∈ AB.vertLine hAP (A.one).1 := by
          rw [AB.vertLine_eq_setOf_fst hAP]; exact congrArg Prod.fst (AB.coordChart_u hAP)
        have he_in : AB.diunit hAP ∈ AB.vertLine hAP (A.one).1 := by
          rw [AB.vertLine_eq_setOf_fst hAP]
          exact congrArg Prod.fst (AB.coordChart_diag hAP (AB.eDiag hAP))
        have hue : AB.u ≠ AB.diunit hAP := fun h =>
          B.e_ne_u (congrArg Subtype.val (B.toAffineBase_diunit hPP h4 ▸ h.symm))
        have hL : line AB.u (AB.diunit hAP) = AB.vertLine hAP (A.one).1 :=
          hspec.1.line_eq hu_in he_in hue
        have hq_ue : q' ∈ line AB.u (AB.diunit hAP) := by
          rw [B.toAffineBase_diunit hPP h4]
          change q ∈ line B.u B.e
          rwa [← line_eq_of_mem (refl_right B.u B.e) (B.vertInf_spec hPP).2 hev_ne]
        rw [hL, AB.vertLine_eq_setOf_fst hAP] at hq_ue
        exact hq_ue
      refine ⟨(C q').2, ?_⟩
      have hq'_eq : C.symm (A.one, (C q').2) = q' := by
        rw [← hqx, C.symm_apply_apply]
      have hline_oq : line B.o (C.symm (A.one, (C q').2)).1 = line B.o p := by
        rw [hq'_eq]
        exact line_eq_of_mem (refl_left _ _) hq_op (fun h => A.zero_ne_one (by
          have h1 := congrArg C (Subtype.ext h : AB.o = q')
          rw [AB.coordChart_o hAP] at h1; exact (congrArg Prod.fst h1).trans hqx))
      exact (hPP.existsUnique_inter
        ⟨B.o, (C.symm (A.one, (C q').2)).1, fun h => A.zero_ne_one (by
          have h1 := congrArg C (Subtype.ext h : AB.o = C.symm (A.one, (C q').2))
          rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1; exact congrArg Prod.fst h1), rfl⟩
        (B.isLine_infLine hPP)
        (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))).unique
        (hinfPt_spec _) ⟨hline_oq ▸ refl_right _ _, hpI⟩
    -- Define `Φfun` and `Ψfun` using `infPt`
    let Φfun : P → P := fun p => by
      classical
      exact if hpI : p ∈ B.infLine hPP then
        if hpv : p = B.vertInf hPP then B.vertInf hPP
        else (C.symm (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv)))).1
      else
        let p' : B.affPlane hPP := ⟨p, Set.mem_univ _, hpI⟩
        if hx0 : (C p').1 = A.zero then p
        else if hx1 : (C p').1 = A.one then infPt (C p').2
        else (C.symm (g (C p').1 hx1,
          A.mul (g (C p').1 hx1) (A.mul (A.mulInv hUI hx0) (C p').2))).1
    let Ψfun : P → P := fun q => by
      classical
      exact if hqI : q ∈ B.infLine hPP then
        if hqv : q = B.vertInf hPP then B.vertInf hPP
        else (C.symm (A.one, Classical.choose (hinfPt_surj q hqI hqv))).1
      else
        let q' : B.affPlane hPP := ⟨q, Set.mem_univ _, hqI⟩
        if hx0 : (C q').1 = A.zero then q
        else if hxe : (C q').1 = e' then infPt (A.neg (C q').2)
        else (C.symm (gInv (C q').1 hxe,
          A.mul (gInv (C q').1 hxe) (A.mul (A.mulInv hUI hx0) (C q').2))).1
    -- Helper: `A.neg (A.neg z) = z`
    have hneg_neg : ∀ z : AB.diag hAP, A.neg (A.neg z) = z := fun z =>
      (A.neg_unique (A.neg_add_cancel z)).symm
    have hleft : Function.LeftInverse Ψfun Φfun := by
      intro p
      by_cases hpI : p ∈ B.infLine hPP
      · by_cases hpv : p = B.vertInf hPP
        · subst hpv; simp [Φfun, Ψfun, hpI]
        · have hΦp : Φfun p =
          (C.symm (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv)))).1 := by
            simp only [Φfun, hpI, hpv, ↓reduceDIte]
          rw [hΦp]
          have hnotI : (C.symm (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv)))).1 ∉
              B.infLine hPP := (C.symm _).2.2
          simp only [Ψfun, hnotI, ↓reduceDIte]
          have hC : C ⟨(C.symm (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv)))).1,
              Set.mem_univ _, hnotI⟩ = (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv))) :=
            C.apply_symm_apply _
          simp only [hC, he'_ne, ↓reduceDIte, hneg_neg]
          exact Classical.choose_spec (hinfPt_surj p hpI hpv)
      · let p' : B.affPlane hPP := ⟨p, Set.mem_univ _, hpI⟩
        by_cases hx0 : (C p').1 = A.zero
        · have hΦp : Φfun p = p := by simp only [Φfun, hpI, ↓reduceDIte]; exact dite_eq_left hx0
          rw [hΦp]; simp only [Ψfun, hpI, ↓reduceDIte]; exact dite_eq_left hx0
        · by_cases hx1 : (C p').1 = A.one
          · have hΦp : Φfun p = infPt (C p').2 := by
              simp only [Φfun, hpI, ↓reduceDIte]
              rw [dite_eq_right hx0, dite_eq_left hx1]
            rw [hΦp]
            have hI := (hinfPt_spec (C p').2).2
            have hnv := hinfPt_ne_v (C p').2
            simp only [Ψfun, hI, hnv, ↓reduceDIte]
            have hch : Classical.choose (hinfPt_surj (infPt (C p').2) hI hnv) = (C p').2 :=
              hinfPt_inj (Classical.choose_spec (hinfPt_surj (infPt (C p').2) hI hnv))
            rw [hch, ← hx1, C.symm_apply_apply]
          · let r := C.symm (g (C p').1 hx1,
              A.mul (g (C p').1 hx1) (A.mul (A.mulInv hUI hx0) (C p').2))
            have hΦp : Φfun p = r.1 := by
              simp only [Φfun, hpI, ↓reduceDIte]
              rw [dite_eq_right hx0, dite_eq_right hx1]
            rw [hΦp]
            have hrI : r.1 ∉ B.infLine hPP := r.2.2
            simp only [Ψfun, hrI, ↓reduceDIte]
            have hCr : C ⟨r.1, Set.mem_univ _, hrI⟩ =
                (g (C p').1 hx1, A.mul (g (C p').1 hx1) (A.mul (A.mulInv hUI hx0) (C p').2)) :=
              C.apply_symm_apply _
            have hgx0 := hg_ne_zero (C p').1 hx0 hx1
            have hgxe := hg_ne_e' (C p').1 hx1
            simp only [hCr, hgx0, hgxe, ↓reduceDIte]
            have hfst : gInv (g (C p').1 hx1) hgxe = (C p').1 := hgInv_g (C p').1 hx1
            have hsnd : A.mul (gInv (g (C p').1 hx1) hgxe)
                (A.mul (A.mulInv hUI hgx0)
                  (A.mul (g (C p').1 hx1) (A.mul (A.mulInv hUI hx0) (C p').2))) = (C p').2 := by
              rw [hfst, hleft_inv _ hgx0, hright_inv _ hx0]
            rw [hsnd, hfst, C.symm_apply_apply]
    have hright : Function.RightInverse Ψfun Φfun := by
      intro q
      by_cases hqI : q ∈ B.infLine hPP
      · by_cases hqv : q = B.vertInf hPP
        · subst hqv; simp [Φfun, Ψfun, hqI]
        · have hΨq : Ψfun q = (C.symm (A.one, Classical.choose (hinfPt_surj q hqI hqv))).1 := by
            simp only [Ψfun, hqI, hqv, ↓reduceDIte]
          rw [hΨq]
          have hnotI : (C.symm (A.one, Classical.choose (hinfPt_surj q hqI hqv))).1 ∉
              B.infLine hPP := (C.symm _).2.2
          simp only [Φfun, hnotI, ↓reduceDIte]
          have hC : C ⟨(C.symm (A.one, Classical.choose (hinfPt_surj q hqI hqv))).1,
              Set.mem_univ _, hnotI⟩ = (A.one, Classical.choose (hinfPt_surj q hqI hqv)) :=
            C.apply_symm_apply _
          simp only [hC, A.zero_ne_one.symm, ↓reduceDIte]
          exact Classical.choose_spec (hinfPt_surj q hqI hqv)
      · let q' : B.affPlane hPP := ⟨q, Set.mem_univ _, hqI⟩
        by_cases hx0 : (C q').1 = A.zero
        · have hΨq : Ψfun q = q := by simp only [Ψfun, hqI, ↓reduceDIte]; exact dite_eq_left hx0
          rw [hΨq]; simp only [Φfun, hqI, ↓reduceDIte]; exact dite_eq_left hx0
        · by_cases hxe : (C q').1 = e'
          · have hΨq : Ψfun q = infPt (A.neg (C q').2) := by
              simp only [Ψfun, hqI, ↓reduceDIte]
              rw [dite_eq_right hx0, dite_eq_left hxe]
            rw [hΨq]
            have hI := (hinfPt_spec (A.neg (C q').2)).2
            have hnv := hinfPt_ne_v (A.neg (C q').2)
            simp only [Φfun, hI, hnv, ↓reduceDIte]
            have hch : Classical.choose (hinfPt_surj (infPt (A.neg (C q').2)) hI hnv) =
                A.neg (C q').2 :=
              hinfPt_inj (Classical.choose_spec (hinfPt_surj (infPt (A.neg (C q').2)) hI hnv))
            rw [hch, hneg_neg, ← hxe, C.symm_apply_apply]
          · let r := C.symm (gInv (C q').1 hxe,
              A.mul (gInv (C q').1 hxe) (A.mul (A.mulInv hUI hx0) (C q').2))
            have hΨq : Ψfun q = r.1 := by
              simp only [Ψfun, hqI, ↓reduceDIte]
              rw [dite_eq_right hx0, dite_eq_right hxe]
            rw [hΨq]
            have hrI : r.1 ∉ B.infLine hPP := r.2.2
            simp only [Φfun, hrI, ↓reduceDIte]
            have hCr : C ⟨r.1, Set.mem_univ _, hrI⟩ =
                (gInv (C q').1 hxe, A.mul (gInv (C q').1 hxe)
                (A.mul (A.mulInv hUI hx0) (C q').2)) :=
              C.apply_symm_apply _
            have hgx0 := hgInv_ne_zero (C q').1 hx0 hxe
            have hgx1 := hgInv_ne_one (C q').1 hxe
            simp only [hCr, hgx0, hgx1, ↓reduceDIte]
            have hfst : g (gInv (C q').1 hxe) hgx1 = (C q').1 := hg_gInv (C q').1 hxe
            have hsnd : A.mul (g (gInv (C q').1 hxe) hgx1)
                (A.mul (A.mulInv hUI hgx0)
                  (A.mul (gInv (C q').1 hxe) (A.mul (A.mulInv hUI hx0) (C q').2))) = (C q').2 := by
              rw [hfst, hleft_inv _ hgx0, hright_inv _ hx0]
            rw [hsnd, hfst, C.symm_apply_apply]
    have hΦ_bij : Function.Bijective Φfun := ⟨hleft.injective, hright.surjective⟩
    -- Helper: vertical line `x = c` in `P` is `line (C.symm (c, 0)).1 v`
    have hmem_vert : ∀ (c : AB.diag hAP) (p : P),
        p ∈ line (C.symm (c, A.zero)).1 (B.vertInf hPP) ↔
          p = B.vertInf hPP ∨ ∃ hp : p ∉ B.infLine hPP, (C ⟨p, Set.mem_univ _, hp⟩).1 = c := by
      intro c p
      constructor
      · intro hp
        by_cases hpI : p ∈ B.infLine hPP
        · left
          exact (hPP.existsUnique_inter
            ⟨(C.symm (c, A.zero)).1, B.vertInf hPP,
              fun h => (C.symm (c, A.zero)).2.2 (h ▸ refl_right _ _), rfl⟩
            (B.isLine_infLine hPP)
            (fun h => (C.symm (c, A.zero)).2.2 (h ▸ refl_left _ _))).unique
            ⟨hp, hpI⟩ ⟨refl_right _ _, refl_right _ _⟩
        · right; refine ⟨hpI, ?_⟩
          let p' : B.affPlane hPP := ⟨p, Set.mem_univ _, hpI⟩
          by_cases hpc : p' = C.symm (c, A.zero)
          · change (C p').1 = c; rw [hpc, C.apply_symm_apply]
          · have hpar : IsParallel (line (C.symm (c, A.zero)) p') (line AB.o AB.w) := by
              rw [hAP.isParallel_iff ⟨_, _, Ne.symm hpc, rfl⟩ AB.isLine_vertAxis]
              by_cases heq : line (C.symm (c, A.zero)) p' = line AB.o AB.w
              · exact Or.inl heq
              · right
                ext ⟨z, hz⟩
                simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
                  Set.mem_empty_iff_false, iff_false, not_and]
                intro hz1 hz2
                have hne_L : line (C.symm (c, A.zero)).1 p'.1 ≠ line B.o B.w := by
                  intro h; apply heq
                  ext ⟨w, hw⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
                  exact Set.ext_iff.mp h w
                have hline_eq : line (C.symm (c, A.zero)).1 p'.1 =
                    line (C.symm (c, A.zero)).1 (B.vertInf hPP) :=
                  line_eq_of_mem (refl_left _ _) hp (fun h => hpc (Subtype.ext h.symm))
                have hzv := (hPP.existsUnique_inter
                  ⟨_, _, fun h => hpc (Subtype.ext h.symm), rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩
                  hne_L).unique ⟨hz1, hz2⟩ ⟨hline_eq ▸ refl_right _ _, (B.vertInf_spec hPP).1⟩
                exact hz.2 (hzv ▸ refl_right _ _)
            have hL := parallelThrough_unique hAP AB.isLine_vertAxis
              ⟨_, _, Ne.symm hpc, rfl⟩ (refl_left _ _) hpar
            have h2 := parallelThrough_unique hAP AB.isLine_vertAxis
              (AB.vertLine_spec hAP c.1).1 (by
                rw [AB.vertLine_eq_setOf_fst hAP]
                exact congrArg Prod.fst (C.apply_symm_apply (c, A.zero)))
              (AB.vertLine_spec hAP c.1).2.2
            have hp_in : p' ∈ AB.vertLine hAP c.1 := (hL.trans h2.symm) ▸ refl_right _ _
            rwa [AB.vertLine_eq_setOf_fst hAP] at hp_in
      · rintro (rfl | ⟨hpI, hpc⟩)
        · exact refl_right _ _
        · let p' : B.affPlane hPP := ⟨p, Set.mem_univ _, hpI⟩
          by_cases heq : p' = C.symm (c, A.zero)
          · have : p = (C.symm (c, A.zero)).1 := congrArg Subtype.val heq
            rw [this]; exact refl_left _ _
          · have hspec := AB.vertLine_spec hAP c.1
            have h1 : C.symm (c, A.zero) ∈ AB.vertLine hAP c.1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]
              exact congrArg Prod.fst (C.apply_symm_apply (c, A.zero))
            have h2 : p' ∈ AB.vertLine hAP c.1 := by
              rw [AB.vertLine_eq_setOf_fst hAP]; exact hpc
            have hpar : IsParallel (line (C.symm (c, A.zero)) p') (line AB.o AB.w) := by
              rw [hspec.1.line_eq h1 h2 (Ne.symm heq)]; exact hspec.2.2
            rcases (hAP.isParallel_iff ⟨_, _, Ne.symm heq, rfl⟩ AB.isLine_vertAxis).mp hpar with
              heqL | hdisj
            · have h3 : (C.symm (c, A.zero)).1 ∈ line B.o B.w :=
                show C.symm (c, A.zero) ∈ line AB.o AB.w from heqL ▸ refl_left _ _
              have h4' : p ∈ line B.o B.w :=
                show p' ∈ line AB.o AB.w from heqL ▸ refl_right _ _
              have hline : line (C.symm (c, A.zero)).1 (B.vertInf hPP) = line B.o B.w :=
                line_eq_of_mem h3 (B.vertInf_spec hPP).1
                  (fun h => (C.symm (c, A.zero)).2.2 (h ▸ refl_right _ _))
              rw [hline]; exact h4'
            · have hne_L : line (C.symm (c, A.zero)).1 p ≠ line B.o B.w := by
                intro h
                have : C.symm (c, A.zero) ∈ line (C.symm (c, A.zero)) p' ∩ line AB.o AB.w :=
                  ⟨refl_left _ _, by
                    change (C.symm (c, A.zero)).1 ∈ line B.o B.w; rw [← h]; exact refl_left _ _⟩
                rw [hdisj] at this; exact this
              obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP.existsUnique_inter
                ⟨_, _, fun h => heq (Subtype.ext h.symm), rfl⟩ ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne_L
              have hzI : z ∈ B.infLine hPP := by
                by_contra hz
                have : (⟨z, Set.mem_univ _, hz⟩ : B.affPlane hPP) ∈
                    line (C.symm (c, A.zero)) p' ∩ line AB.o AB.w := ⟨hz1, hz2⟩
                rw [hdisj] at this; exact this
              have hzv := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
                (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.w))).unique
                ⟨hz2, hzI⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩
              exact (line_eq_of_mem (refl_left _ _) (hzv ▸ hz1)
                (fun (h : (C.symm (c, A.zero)).1 = B.vertInf hPP) =>
                  (C.symm (c, A.zero)).2.2 (h ▸ refl_right _ _))).symm ▸ refl_right _ _
    -- Helper: non-vertical line `L_{a, b}` in `P` is `line (0, b) (infPt a)`
    have hmem_nonvert : ∀ (a b : AB.diag hAP) (p : P),
        p ∈ line (C.symm (A.zero, b)).1 (infPt a) ↔
          p = infPt a ∨ ∃ hp : p ∉ B.infLine hPP,
            (C ⟨p, Set.mem_univ _, hp⟩).2 = A.add (A.mul (C ⟨p, Set.mem_univ _, hp⟩).1 a) b := by
      intro a b p
      have hne_bi : (C.symm (A.zero, b)).1 ≠ infPt a :=
        fun h => (C.symm (A.zero, b)).2.2 (h ▸ (hinfPt_spec a).2)
      have hL0 : line AB.o (C.symm (A.one, a)) = AB.affineLine hAP a A.zero := by
        have ho_in : AB.o ∈ AB.affineLine hAP a A.zero := by
          have : AB.o = C.symm (A.zero, A.zero) := by
            apply C.injective; rw [C.apply_symm_apply, AB.coordChart_o hAP]; rfl
          rw [this, hmem_affLine, A.zero_mul, A.add_zero]
        have ha_in : C.symm (A.one, a) ∈ AB.affineLine hAP a A.zero := by
          rw [hmem_affLine, A.one_mul, A.add_zero]
        exact (AB.affineLine_spec hAP a A.zero).1.line_eq ho_in ha_in (fun h => A.zero_ne_one (by
          have h1 := congrArg C h; rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1
          exact congrArg Prod.fst h1))
      have hpar0 : IsParallel (AB.affineLine hAP a b) (line AB.o (C.symm (A.one, a))) := by
        rw [hL0]
        exact hAP.isParallel_trans (AB.affineLine_spec hAP a b).1 (AB.isLine_slopeLine hAP a)
          (AB.affineLine_spec hAP a A.zero).1 (AB.affineLine_spec hAP a b).2.2
          (AB.affineLine_spec hAP a A.zero).2.2.symm
      have hoa : AB.o ≠ C.symm (A.one, a) := fun h => A.zero_ne_one (by
        have h1 := congrArg C h; rw [AB.coordChart_o hAP, C.apply_symm_apply] at h1
        exact congrArg Prod.fst h1)
      constructor
      · intro hp
        by_cases hpI : p ∈ B.infLine hPP
        · left
          exact (hPP.existsUnique_inter ⟨_, _, hne_bi, rfl⟩ (B.isLine_infLine hPP)
            (fun h => (C.symm (A.zero, b)).2.2 (h ▸ refl_left _ _))).unique
            ⟨hp, hpI⟩ ⟨refl_right _ _, (hinfPt_spec a).2⟩
        · right; refine ⟨hpI, ?_⟩
          let p' : B.affPlane hPP := ⟨p, Set.mem_univ _, hpI⟩
          by_cases hpb : p' = C.symm (A.zero, b)
          · change (C p').2 = A.add (A.mul (C p').1 a) b
            rw [hpb, C.apply_symm_apply, A.zero_mul, A.zero_add]
          · have hpar : IsParallel (line (C.symm (A.zero, b)) p')
              (line AB.o (C.symm (A.one, a))) := by
              rw [hAP.isParallel_iff ⟨_, _, Ne.symm hpb, rfl⟩ ⟨_, _, hoa, rfl⟩]
              by_cases heq : line (C.symm (A.zero, b)) p' = line AB.o (C.symm (A.one, a))
              · exact Or.inl heq
              · right
                ext ⟨z, hz⟩
                simp only [Set.mem_inter_iff, line_subliner_eq_preimage, Set.mem_preimage,
                  Set.mem_empty_iff_false, iff_false, not_and]
                intro hz1 hz2
                have hne_L : line (C.symm (A.zero, b)).1 p ≠ line B.o (C.symm (A.one, a)).1 := by
                  intro h; apply heq
                  ext ⟨w, hw⟩; simp only [line_subliner_eq_preimage, Set.mem_preimage]
                  exact Set.ext_iff.mp h w
                have hline_eq : line (C.symm (A.zero, b)).1 p =
                    line (C.symm (A.zero, b)).1 (infPt a) :=
                  line_eq_of_mem (refl_left _ _) hp (fun h => hpb (Subtype.ext h.symm))
                have hzi := (hPP.existsUnique_inter ⟨_, _, fun h => hpb (Subtype.ext h.symm), rfl⟩
                  ⟨B.o, _, fun h => hoa (Subtype.ext h), rfl⟩ hne_L).unique
                  ⟨hz1, hz2⟩ ⟨hline_eq ▸ refl_right _ _, (hinfPt_spec a).1⟩
                exact hz.2 (hzi ▸ (hinfPt_spec a).2)
            have hL1 := parallelThrough_unique hAP ⟨_, _, hoa, rfl⟩
              ⟨_, _, Ne.symm hpb, rfl⟩ (refl_left _ _) hpar
            have hL2 := parallelThrough_unique hAP ⟨_, _, hoa, rfl⟩
              (AB.affineLine_spec hAP a b).1
              (by rw [hmem_affLine, A.zero_mul, A.zero_add]) hpar0
            have hp_in : p' ∈ AB.affineLine hAP a b := (hL1.trans hL2.symm) ▸ refl_right _ _
            have := (hmem_affLine a b (C p').1 (C p').2).mp (by rwa [C.symm_apply_apply])
            exact this
      · rintro (rfl | ⟨hpI, hpeq⟩)
        · exact refl_right _ _
        · let p' : B.affPlane hPP := ⟨p, Set.mem_univ _, hpI⟩
          by_cases hpb : p' = C.symm (A.zero, b)
          · have : p = (C.symm (A.zero, b)).1 := congrArg Subtype.val hpb
            rw [this]; exact refl_left _ _
          · have hb_in : C.symm (A.zero, b) ∈ AB.affineLine hAP a b := by
              rw [hmem_affLine, A.zero_mul, A.zero_add]
            have hp_in : p' ∈ AB.affineLine hAP a b := by
              have := (hmem_affLine a b (C p').1 (C p').2).mpr hpeq
              rwa [C.symm_apply_apply] at this
            have hL_eq : line (C.symm (A.zero, b)) p' = AB.affineLine hAP a b :=
              (AB.affineLine_spec hAP a b).1.line_eq hb_in hp_in (Ne.symm hpb)
            have hpar : IsParallel (line (C.symm (A.zero, b)) p') (line AB.o (C.symm (A.one, a))) :=
              hL_eq ▸ hpar0
            rcases (hAP.isParallel_iff ⟨_, _, Ne.symm hpb, rfl⟩ ⟨_, _, hoa, rfl⟩).mp hpar with
              heqL | hdisj
            · have h1 : (C.symm (A.zero, b)).1 ∈ line B.o (C.symm (A.one, a)).1 :=
                show C.symm (A.zero, b) ∈ line AB.o (C.symm (A.one, a)) from heqL ▸ refl_left _ _
              have h2 : p ∈ line B.o (C.symm (A.one, a)).1 :=
                show p' ∈ line AB.o (C.symm (A.one, a)) from heqL ▸ refl_right _ _
              have hline : line (C.symm (A.zero, b)).1 (infPt a) = line B.o (C.symm (A.one, a)).1 :=
                line_eq_of_mem h1 (hinfPt_spec a).1 hne_bi
              rw [hline]; exact h2
            · have hne_L : line (C.symm (A.zero, b)).1 p ≠ line B.o (C.symm (A.one, a)).1 := by
                intro h
                have : C.symm (A.zero, b) ∈
                    line (C.symm (A.zero, b)) p' ∩ line AB.o (C.symm (A.one, a)) :=
                  ⟨refl_left _ _, by
                    change (C.symm (A.zero, b)).1 ∈ line B.o (C.symm (A.one, a)).1
                    rw [← h]; exact refl_left _ _⟩
                rw [hdisj] at this; exact this
              obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := hPP.existsUnique_inter
                ⟨_, _, fun h => hpb (Subtype.ext h.symm), rfl⟩
                ⟨B.o, _, fun h => hoa (Subtype.ext h), rfl⟩ hne_L
              have hzI : z ∈ B.infLine hPP := by
                by_contra hz
                have : (⟨z, Set.mem_univ _, hz⟩ : B.affPlane hPP) ∈
                    line (C.symm (A.zero, b)) p' ∩ line AB.o (C.symm (A.one, a)) := ⟨hz1, hz2⟩
                rw [hdisj] at this; exact this
              have hzi := (hPP.existsUnique_inter
                ⟨B.o, _, fun h => hoa (Subtype.ext h), rfl⟩ (B.isLine_infLine hPP)
                (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left _ _))).unique
                ⟨hz2, hzI⟩ (hinfPt_spec a)
              exact (line_eq_of_mem (refl_left _ _) (hzi ▸ hz1) hne_bi).symm ▸ refl_right _ _
    -- Prove `Φfun` maps every line to a line
    have hΦ_lines : ∀ L : Set P, IsLine L → IsLine (Φfun '' L) := by
      intro L hL
      by_cases hL_inf : L = B.infLine hPP
      · rw [hL_inf]
        have himg : Φfun '' B.infLine hPP = line f.1 (B.vertInf hPP) := by
          ext q; rw [hmem_vert e' q]
          constructor
          · rintro ⟨p, hpI, rfl⟩
            by_cases hpv : p = B.vertInf hPP
            · subst hpv; left; simp [Φfun, hpI]
            · right
              have hΦp : Φfun p =
                (C.symm (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv)))).1 := by
                simp only [Φfun, hpI, hpv, ↓reduceDIte]
              refine ⟨by rw [hΦp]; exact (C.symm _).2.2, ?_⟩
              have h1 : (⟨Φfun p, Set.mem_univ _, by rw [hΦp]; exact (C.symm _).2.2⟩ :
                  B.affPlane hPP) = C.symm (e', A.neg (Classical.choose (hinfPt_surj p hpI hpv))) :=
                Subtype.ext hΦp
              rw [h1, C.apply_symm_apply]
          · rintro (rfl | ⟨hqI, hqe⟩)
            · exact ⟨B.vertInf hPP, refl_right _ _, by
                simp only [Φfun, show B.vertInf hPP ∈
                B.infLine hPP from refl_right _ _, ↓reduceDIte]⟩
            · refine ⟨Ψfun q, ?_, hright q⟩
              simp only [Ψfun, hqI, ↓reduceDIte, hqe, he'_ne]
              exact (hinfPt_spec _).2
        rw [himg]; exact ⟨f.1, B.vertInf hPP, hfv_ne, rfl⟩
      · by_cases hvL : B.vertInf hPP ∈ L
        · -- Vertical line `L`: pick `p ∈ L \ infLine`
          obtain ⟨p, hpL, hpv⟩ := hL.exists_ne (B.vertInf hPP)
          have hpI : p ∉ B.infLine hPP := fun h => hpv ((hPP.existsUnique_inter hL
            (B.isLine_infLine hPP) hL_inf).unique ⟨hpL, h⟩ ⟨hvL, refl_right _ _⟩)
          let c := (C ⟨p, Set.mem_univ _, hpI⟩).1
          have hL_eq : L = line (C.symm (c, A.zero)).1 (B.vertInf hPP) := by
            have hp_in : p ∈ line (C.symm (c, A.zero)).1 (B.vertInf hPP) :=
              (hmem_vert c p).mpr (Or.inr ⟨hpI, rfl⟩)
            exact (hL.line_eq hpL hvL hpv).symm.trans
              (line_eq_of_mem hp_in (refl_right _ _) hpv)
          rw [hL_eq]
          by_cases hc0 : c = A.zero
          · have hvI : B.vertInf hPP ∈ B.infLine hPP := refl_right _ _
            have himg : Φfun '' line (C.symm (c, A.zero)).1 (B.vertInf hPP) =
                line (C.symm (c, A.zero)).1 (B.vertInf hPP) := by
              ext q; constructor
              · rintro ⟨w, hw, rfl⟩
                rcases (hmem_vert c w).mp hw with rfl | ⟨hwI, hwc⟩
                · simp only [Φfun, hvI, ↓reduceDIte]; exact refl_right _ _
                · have hΦw : Φfun w = w := by simp only [Φfun, hwI, ↓reduceDIte, hwc, hc0]
                  rwa [hΦw]
              · intro hq
                refine ⟨q, hq, ?_⟩
                rcases (hmem_vert c q).mp hq with rfl | ⟨hqI, hqc⟩
                · simp only [Φfun, hvI, ↓reduceDIte]
                · simp only [Φfun, hqI, ↓reduceDIte, hqc, hc0]
            rw [himg]
            exact ⟨(C.symm (c, A.zero)).1, B.vertInf hPP,
              fun h => (C.symm (c, A.zero)).2.2 (h ▸ hvI), rfl⟩
          · by_cases hc1 : c = A.one
            · have himg : Φfun '' line (C.symm (c, A.zero)).1 (B.vertInf hPP) = B.infLine hPP := by
                have hvI : B.vertInf hPP ∈ B.infLine hPP := refl_right _ _
                ext q; constructor
                · rintro ⟨w, hw, rfl⟩
                  rcases (hmem_vert c w).mp hw with rfl | ⟨hwI, hwc⟩
                  · simp only [Φfun, hvI, ↓reduceDIte]
                  · have hΦw : Φfun w = infPt (C ⟨w, Set.mem_univ _, hwI⟩).2 := by
                      simp only [Φfun, hwI, ↓reduceDIte]
                      rw [dite_eq_right (hwc.trans_ne hc0), dite_eq_left (hwc.trans hc1)]
                    rw [hΦw]; exact (hinfPt_spec _).2
                · intro hqI
                  refine ⟨Ψfun q, (hmem_vert c (Ψfun q)).mpr ?_, hright q⟩
                  by_cases hqv : q = B.vertInf hPP
                  · subst hqv; left; simp [Ψfun, hqI]
                  · right
                    have hΨq : Ψfun q =
                      (C.symm (A.one, Classical.choose (hinfPt_surj q hqI hqv))).1 := by
                      simp only [Ψfun, hqI, hqv, ↓reduceDIte]
                    refine ⟨by rw [hΨq]; exact (C.symm _).2.2, ?_⟩
                    have h1 : (⟨Ψfun q, Set.mem_univ _, by rw [hΨq]; exact (C.symm _).2.2⟩ :
                        B.affPlane hPP) =
                        C.symm (A.one, Classical.choose (hinfPt_surj q hqI hqv)) :=
                      Subtype.ext hΨq
                    rw [h1, C.apply_symm_apply, hc1]
              rw [himg]; exact B.isLine_infLine hPP
            · have himg : Φfun '' line (C.symm (c, A.zero)).1 (B.vertInf hPP) =
                  line (C.symm (g c hc1, A.zero)).1 (B.vertInf hPP) := by
                ext q; rw [hmem_vert (g c hc1) q]
                constructor
                · rintro ⟨w, hw, rfl⟩
                  rcases (hmem_vert c w).mp hw with rfl | ⟨hwI, hwc⟩
                  · left; simp only [Φfun,
                    show B.vertInf hPP ∈ B.infLine hPP from refl_right _ _, ↓reduceDIte]
                  · right
                    have hΦw : Φfun w = (C.symm (g c hc1,
                        A.mul (g c hc1) (A.mul (A.mulInv hUI hc0)
                          (C ⟨w, Set.mem_univ _, hwI⟩).2))).1 := by
                      simp only [Φfun, hwI, ↓reduceDIte, hwc, hc0, hc1]
                    refine ⟨by rw [hΦw]; exact (C.symm _).2.2, ?_⟩
                    have h1 : (⟨Φfun w, Set.mem_univ _, by rw [hΦw]; exact (C.symm _).2.2⟩ :
                        B.affPlane hPP) = C.symm (g c hc1, _) := Subtype.ext hΦw
                    rw [h1, C.apply_symm_apply]
                · rintro (rfl | ⟨hqI, hqg⟩)
                  · exact ⟨B.vertInf hPP, refl_right _ _, by
                      simp only [Φfun,
                      show B.vertInf hPP ∈ B.infLine hPP from refl_right _ _, ↓reduceDIte]⟩
                  · refine ⟨Ψfun q, (hmem_vert c (Ψfun q)).mpr (Or.inr ?_), hright q⟩
                    have hgc0 := hg_ne_zero c hc0 hc1
                    have hgce := hg_ne_e' c hc1
                    have hΨq : Ψfun q = (C.symm (gInv (g c hc1) hgce,
                        A.mul (gInv (g c hc1) hgce) (A.mul (A.mulInv hUI hgc0)
                          (C ⟨q, Set.mem_univ _, hqI⟩).2))).1 := by
                      simp only [Ψfun, hqI, ↓reduceDIte, hqg, hgc0, hgce]
                    refine ⟨by rw [hΨq]; exact (C.symm _).2.2, ?_⟩
                    have h1 : (⟨Ψfun q, Set.mem_univ _, by rw [hΨq]; exact (C.symm _).2.2⟩ :
                        B.affPlane hPP) = C.symm (gInv (g c hc1) hgce, _) := Subtype.ext hΨq
                    rw [h1, C.apply_symm_apply, hgInv_g c hc1]
              rw [himg]
              exact ⟨(C.symm (g c hc1, A.zero)).1, B.vertInf hPP,
                fun h => (C.symm (g c hc1, A.zero)).2.2
                  (h ▸ (show B.vertInf hPP ∈ B.infLine hPP from refl_right _ _)), rfl⟩
        · -- Non-vertical line `L`: meets `infLine` at `infPt a` and `line o v` at `(0, b)`
          obtain ⟨qI, ⟨hqIL, hqII⟩, -⟩ := hPP.existsUnique_inter hL (B.isLine_infLine hPP) hL_inf
          have hqIv : qI ≠ B.vertInf hPP := fun h => hvL (h ▸ hqIL)
          obtain ⟨a, ha⟩ := hinfPt_surj qI hqII hqIv
          have hne_Lov : L ≠ line B.o (B.vertInf hPP) := fun h => hvL (h ▸ refl_right _ _)
          obtain ⟨qb, ⟨hqbL, hqbov⟩, -⟩ := hPP.existsUnique_inter hL
            ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ hne_Lov
          have hqbI : qb ∉ B.infLine hPP := fun h => hvL (by
            have := (hPP.existsUnique_inter
              ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩ (B.isLine_infLine hPP)
              (fun h1 => B.o_not_mem_infLine hPP (h1 ▸ refl_left _ _))).unique
              ⟨hqbov, h⟩ ⟨refl_right _ _, refl_right _ _⟩
            exact this ▸ hqbL)
          let b := (C ⟨qb, Set.mem_univ _, hqbI⟩).2
          have hqb_eq : qb = (C.symm (A.zero, b)).1 := by
            have h1 : (⟨qb, Set.mem_univ _, hqbI⟩ : B.affPlane hPP) ∈ line AB.o AB.w := by
              rw [hline_ov] at hqbov; exact hqbov
            have h2 : C ⟨qb, Set.mem_univ _, hqbI⟩ ∈ C '' line AB.o AB.w := ⟨_, h1, rfl⟩
            rw [AB.coordChart_image_vertAxis hAP] at h2
            have h3 : C ⟨qb, Set.mem_univ _, hqbI⟩ = (A.zero, b) := Prod.ext h2 rfl
            exact congrArg Subtype.val ((C.symm_apply_apply _).symm.trans (congrArg C.symm h3))
          have hL_eq : L = line (C.symm (A.zero, b)).1 (infPt a) :=
            (hL.line_eq (hqb_eq ▸ hqbL) (ha ▸ hqIL)
              (fun (h : (C.symm (A.zero, b)).1 = infPt a) =>
                (C.symm (A.zero, b)).2.2 (h ▸ (hinfPt_spec a).2))).symm
          rw [hL_eq]
          have himg : Φfun '' line (C.symm (A.zero, b)).1 (infPt a) =
              line (C.symm (A.zero, b)).1 (infPt (A.add a b)) := by
            ext q; rw [hmem_nonvert (A.add a b) b q]
            constructor
            · rintro ⟨w, hw, rfl⟩
              rcases (hmem_nonvert a b w).mp hw with rfl | ⟨hwI, hweq⟩
              · right
                have hI := (hinfPt_spec a).2
                have hnv := hinfPt_ne_v a
                have hΦi : Φfun (infPt a) = (C.symm (e', A.neg a)).1 := by
                  simp only [Φfun, hI, hnv, ↓reduceDIte]
                  have hch : Classical.choose (hinfPt_surj (infPt a) hI hnv) = a :=
                    hinfPt_inj (Classical.choose_spec (hinfPt_surj (infPt a) hI hnv))
                  rw [hch]
                refine ⟨by rw [hΦi]; exact (C.symm _).2.2, ?_⟩
                have h1 : (⟨Φfun (infPt a), Set.mem_univ _, by rw [hΦi]; exact (C.symm _).2.2⟩ :
                    B.affPlane hPP) = C.symm (e', A.neg a) := Subtype.ext hΦi
                rw [h1, C.apply_symm_apply]
                change A.neg a = A.add (A.mul (A.neg A.one) (A.add a b)) b
                simp only [A.left_distrib, A.neg_mul,
                  A.one_mul, ← A.add_assoc, A.neg_add_cancel, A.add_zero]
              · let w' : B.affPlane hPP := ⟨w, Set.mem_univ _, hwI⟩
                by_cases hx0 : (C w').1 = A.zero
                · right
                  have hΦw : Φfun w = w :=
                    by simp only [Φfun, hwI, ↓reduceDIte]; exact dite_eq_left hx0
                  refine ⟨by rw [hΦw]; exact hwI, ?_⟩
                  have h1 : (⟨Φfun w, Set.mem_univ _, by rw [hΦw]; exact hwI⟩ :
                      B.affPlane hPP) = w' := Subtype.ext hΦw
                  rw [h1, hx0, A.zero_mul, A.zero_add]
                  rw [hx0, A.zero_mul, A.zero_add] at hweq; exact hweq
                · by_cases hx1 : (C w').1 = A.one
                  · left
                    have hΦw : Φfun w = infPt (C w').2 := by
                      simp only [Φfun, hwI, ↓reduceDIte]
                      rw [dite_eq_right hx0, dite_eq_left hx1]
                    rw [hΦw, hweq, hx1, A.one_mul]
                  · right
                    let r := C.symm (g (C w').1 hx1,
                      A.mul (g (C w').1 hx1) (A.mul (A.mulInv hUI hx0) (C w').2))
                    have hΦw : Φfun w = r.1 := by
                      simp only [Φfun, hwI, ↓reduceDIte]
                      rw [dite_eq_right hx0, dite_eq_right hx1]
                    refine ⟨by rw [hΦw]; exact r.2.2, ?_⟩
                    have h1 : (⟨Φfun w, Set.mem_univ _, by rw [hΦw]; exact r.2.2⟩ :
                        B.affPlane hPP) = r := Subtype.ext hΦw
                    rw [h1, C.apply_symm_apply, hweq]
                    exact hg_line (C w').1 hx0 hx1 a b
            · rintro (rfl | ⟨hqI, hqeq⟩)
              · refine ⟨C.symm (A.one, A.add a b), (hmem_nonvert a b _).mpr
                  (Or.inr ⟨(C.symm _).2.2, ?_⟩), ?_⟩
                · have h1 : C ⟨(C.symm (A.one, A.add a b)).1, Set.mem_univ _, (C.symm _).2.2⟩ =
                      (A.one, A.add a b) := C.apply_symm_apply _
                  rw [h1, A.one_mul]
                · simp only [Φfun, (C.symm _).2.2, ↓reduceDIte]
                  have h1 : C ⟨(C.symm (A.one, A.add a b)).1, Set.mem_univ _, (C.symm _).2.2⟩ =
                      (A.one, A.add a b) := C.apply_symm_apply _
                  simp only [h1, A.zero_ne_one.symm, ↓reduceDIte]
              · refine ⟨Ψfun q, (hmem_nonvert a b (Ψfun q)).mpr ?_, hright q⟩
                let q' : B.affPlane hPP := ⟨q, Set.mem_univ _, hqI⟩
                by_cases hx0 : (C q').1 = A.zero
                · right
                  have hΨq : Ψfun q = q := by
                    simp only [Ψfun, hqI, ↓reduceDIte]
                    exact dite_eq_left hx0
                  refine ⟨by rw [hΨq]; exact hqI, ?_⟩
                  have h1 : (⟨Ψfun q, Set.mem_univ _, by rw [hΨq]; exact hqI⟩ :
                      B.affPlane hPP) = q' := Subtype.ext hΨq
                  rw [h1, hx0, A.zero_mul, A.zero_add]
                  rw [hx0, A.zero_mul, A.zero_add] at hqeq; exact hqeq
                · by_cases hxe : (C q').1 = e'
                  · left
                    have hΨq : Ψfun q = infPt (A.neg (C q').2) := by
                      simp only [Ψfun, hqI, ↓reduceDIte]
                      rw [dite_eq_right hx0, dite_eq_left hxe]
                    rw [hΨq]; congr 1
                    rw [hqeq, hxe]
                    change A.neg (A.add (A.mul (A.neg A.one) (A.add a b)) b) = a
                    rw [A.neg_mul, A.one_mul]
                    have hneg_add : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
                      apply (A.neg_unique _).symm
                      rw [A.add_assoc, ← A.add_assoc a b (A.neg a), A.add_comm b (A.neg a),
                          A.add_assoc, A.add_neg_cancel, A.zero_add, A.add_neg_cancel]
                    rw [hneg_add, ← A.add_assoc, A.neg_add_cancel, A.add_zero, hneg_neg]
                  · right
                    let x := gInv (C q').1 hxe
                    have hx0' := hgInv_ne_zero (C q').1 hx0 hxe
                    have hx1' := hgInv_ne_one (C q').1 hxe
                    let y := A.mul x (A.mul (A.mulInv hUI hx0) (C q').2)
                    have hΨq : Ψfun q = (C.symm (x, y)).1 := by
                      simp only [Ψfun, hqI, ↓reduceDIte]
                      rw [dite_eq_right hx0, dite_eq_right hxe]
                    refine ⟨by rw [hΨq]; exact (C.symm _).2.2, ?_⟩
                    have h1 : (⟨Ψfun q, Set.mem_univ _, by rw [hΨq]; exact (C.symm _).2.2⟩ :
                        B.affPlane hPP) = C.symm (x, y) := Subtype.ext hΨq
                    rw [h1, C.apply_symm_apply]
                    -- Show `y = x * a + b` by applying `g x * (x⁻¹ * ·)` to both sides
                    have hgx_eq : g x hx1' = (C q').1 := hg_gInv (C q').1 hxe
                    have hgx0 : g x hx1' ≠ A.zero := hgx_eq.symm ▸ hx0
                    apply hDiv.mul_left_cancel (a := A.mulInv hUI hx0') (hinv_ne x hx0')
                    apply hDiv.mul_left_cancel (a := g x hx1') hgx0
                    rw [hg_line x hx0' hx1' a b, hgx_eq, ← hqeq]
                    change A.mul (C q').1 (A.mul (A.mulInv hUI hx0')
                      (A.mul x (A.mul (A.mulInv hUI hx0) (C q').2))) = (C q').2
                    rw [hleft_inv x hx0', hright_inv (C q').1 hx0]
          rw [himg]; exact ⟨_, _, fun h => (C.symm _).2.2 (h ▸ (hinfPt_spec _).2), rfl⟩
    have hΦ_L : ∀ x y z : P, L (Φfun x) (Φfun y) (Φfun z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective hΦ_bij).out 3 2).mp hΦ_lines
    let Φ : LinerEquiv P P :=
      { Equiv.ofBijective Φfun hΦ_bij with map_L_iff := fun {x y z} => hΦ_L x y z }
    have hΦv : Φ (B.vertInf hPP) = B.vertInf hPP := by
      change Φfun (B.vertInf hPP) = B.vertInf hPP
      simp only [Φfun, show B.vertInf hPP ∈ B.infLine hPP from refl_right _ _, ↓reduceDIte]
    have hΦh : Φ (B.horizInf hPP) = f.1 := by
      change Φfun (B.horizInf hPP) = f.1
      have h0 : infPt A.zero = B.horizInf hPP := by
        have hspec := hinfPt_spec A.zero
        have hC : C.symm (A.one, A.zero) = AB.u := by
          apply C.injective; rw [C.apply_symm_apply, AB.coordChart_u hAP]; rfl
        rw [hC] at hspec
        exact (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩ (B.isLine_infLine hPP)
          (fun h => B.o_not_mem_infLine hPP (h ▸ refl_left B.o B.u))).unique
          hspec ⟨(B.horizInf_spec hPP).1, refl_left _ _⟩
      simp only [Φfun, ↓reduceDIte, B.horizInf_ne_vertInf hPP]
      rw [dite_eq_left (show B.horizInf hPP ∈ B.infLine hPP from refl_left _ _)]
      have hch : Classical.choose (hinfPt_surj (B.horizInf hPP) (refl_left _ _)
          (B.horizInf_ne_vertInf hPP)) = A.zero :=
        hinfPt_inj ((Classical.choose_spec (hinfPt_surj (B.horizInf hPP) (refl_left _ _)
          (B.horizInf_ne_vertInf hPP))).trans h0.symm)
      rw [hch]
      have hneg0 : A.neg A.zero = A.zero := (A.neg_unique (A.add_zero A.zero)).symm
      rw [hneg0]
    -- Transport `(h, infLine)`-transitivity via `Φ` to `(f, line f v)`-transitivity
    have hf_fv : IsPointLineTransitive P f.1 (line f.1 (B.vertInf hPP)) := by
      have h1 := (h14.1 (B.horizInf hPP) (refl_left _ _)).map_equiv Φ
      have h2 : Φ '' B.infLine hPP = line f.1 (B.vertInf hPP) := by
        unfold ProjectiveBase.infLine; rw [Φ.image_line, hΦh, hΦv]
      rwa [hΦh, h2] at h1
    -- Transport `(f, line f v)`-transitivity via `F ∈ autCentralAxial P h infLine` with `F f = o`
    have hf_ou : f.1 ∈ line B.o B.u := by
      have h2 : C f ∈ C '' line AB.o AB.u := by
        rw [AB.coordChart_image_horizAxis hAP, C.apply_symm_apply]; rfl
      exact C.injective.mem_set_image.mp h2
    have hhf : B.horizInf hPP ≠ f.1 := fun h => f.2.2 (h ▸ refl_left _ _)
    obtain ⟨F, hF, hFf⟩ := h14.1 (B.horizInf hPP) (refl_left _ _) f.1 B.o
      (fun | Or.inl h => hhf h.symm | Or.inr h => f.2.2 h)
      (by
        have h1 : line (B.horizInf hPP) f.1 = line B.o B.u :=
          line_eq_of_mem (B.horizInf_spec hPP).1 hf_ou hhf
        rw [h1]; exact refl_left B.o B.u)
      (fun | Or.inl h => B.horizInf_ne_o hPP h.symm | Or.inr h => B.o_not_mem_infLine hPP h)
    have h3 := hf_fv.map_equiv F
    have h4' : F '' line f.1 (B.vertInf hPP) = line B.o (B.vertInf hPP) := by
      rw [F.image_line, hFf, hF.2 (refl_right _ _)]
    rwa [hFf, h4'] at h3
  tfae_finish

end Theorem_34_6_1

end Liner
