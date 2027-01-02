import LeanGeom.Liner.PulsAffine.Invertible
import LeanGeom.Liner.TernarGeom.PulsGroup
import LeanGeom.Liner.Desargues.Basic
import LeanGeom.Liner.Thales.Desargues
import LeanGeom.Liner.Vectors.FunVectorsTranslations

/-!
# Associative-Puls Affine Spaces (Chapter 37, §37.3)

Formalization of Definition 37.3.1, Theorem 37.3.2, and Theorem 37.3.3.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- **Definition 37.3.1.** An affine liner `X` is *associative-puls* if for every distinct
parallel lines `L, L'` in `X` and points `a, b, α, β ∈ L` and `a', b', α', β' ∈ L'`,
`line a a' ∥ line α α'`, `line a b' ∥ line α β'`, and `line a' b ∥ line α' β` imply
`line b b' ∥ line β β'`. -/
def IsAssociativePuls (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →
  ∀ (a b α β a' b' α' β' : X),
  a ∈ L → b ∈ L → α ∈ L → β ∈ L → a' ∈ L' → b' ∈ L' → α' ∈ L' → β' ∈ L' →
  IsParallel (line a a') (line α α') → IsParallel (line a b') (line α β') →
  IsParallel (line a' b) (line α' β) → IsParallel (line b b') (line β β')

/-- `IsAssociativePuls` passes to flat subliners. -/
lemma IsAssociativePuls.subliner_of_isFlat (hAssoc : IsAssociativePuls X)
    {F : Set X} (hF : IsFlat F) : IsAssociativePuls F := by
  intro L L' hL hL' hne hpar a b α β a' b' α' β'
    ha hb hα hβ ha' hb' hα' hβ' h1 h2 h3
  rcases hL with ⟨p, q, hpq, rfl⟩
  rcases hL' with ⟨p', q', hp'q', rfl⟩
  have hL_X : IsLine (line p.1 q.1 : Set X) := ⟨p.1, q.1, fun h => hpq (Subtype.ext h), rfl⟩
  have hL'_X : IsLine (line p'.1 q'.1 : Set X) := ⟨p'.1, q'.1, fun h => hp'q' (Subtype.ext h), rfl⟩
  have hne_X : (line p.1 q.1 : Set X) ≠ line p'.1 q'.1 := by
    intro heq
    apply hne
    ext u
    have := Set.ext_iff.mp heq u.1
    simpa [← val_image_line_of_isFlat hF] using this
  have hpar_X : IsParallel (line p.1 q.1 : Set X) (line p'.1 q'.1 : Set X) :=
    (isParallel_subliner_iff hF p q p' q').mp hpar
  have mem_lift : ∀ {u v w : F}, w ∈ (line u v : Set F) → w.1 ∈ (line u.1 v.1 : Set X) := by
    intro u v w hw
    rw [← val_image_line_of_isFlat hF]
    exact ⟨w, hw, rfl⟩
  have hres := hAssoc (line p.1 q.1) (line p'.1 q'.1) hL_X hL'_X hne_X hpar_X
    a.1 b.1 α.1 β.1 a'.1 b'.1 α'.1 β'.1
    (mem_lift ha) (mem_lift hb) (mem_lift hα) (mem_lift hβ)
    (mem_lift ha') (mem_lift hb') (mem_lift hα') (mem_lift hβ')
    ((isParallel_subliner_iff hF a a' α α').mp h1)
    ((isParallel_subliner_iff hF a b' α β').mp h2)
    ((isParallel_subliner_iff hF a' b α' β).mp h3)
  exact (isParallel_subliner_iff hF b b' β β').mpr hres

/-- In an associative-puls affine plane, the puls loop of every affine base is associative. -/
lemma IsAssociativePuls.puls_isAssocOp (hAP : IsAffinePlane X) (hAssoc : IsAssociativePuls X)
    (B : AffineBase X) : IsAssocOp (B.toTernar hAP).puls := by
  refine ((puls_isAssoc_tfae hAP B).out 2 1).mp ?_
  intro x y p q r h1 h2
  let L := B.vertLine hAP (B.eDiag hAP).1
  let L' := line B.o B.w
  have hL : IsLine L := (B.vertLine_spec hAP (B.eDiag hAP).1).1
  have hL' : IsLine L' := B.isLine_vertAxis
  have hne : L ≠ L' := by
    intro heq
    have ho : B.o ∈ L := heq.symm ▸ refl_left B.o B.w
    change B.o ∈ B.vertLine hAP (B.eDiag hAP).1 at ho
    rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at ho
    exact B.oDiag_ne_eDiag hAP ((congrArg Prod.fst (B.coordChart_o hAP)).symm.trans ho)
  have hLL' : IsParallel L L' := (B.vertLine_spec hAP (B.eDiag hAP).1).2.2
  have hmemL : ∀ z : B.diag hAP, (B.coordChart hAP).symm (B.eDiag hAP, z) ∈ L := fun z =>
    (B.fromCoord_spec hAP (B.eDiag hAP, z)).1
  have hmemL' : ∀ z : B.diag hAP, (B.coordChart hAP).symm (B.oDiag hAP, z) ∈ L' := fun z => by
    have hv : B.vertLine hAP (B.oDiag hAP).1 = L' :=
      parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
    exact hv ▸ (B.fromCoord_spec hAP (B.oDiag hAP, z)).1
  have hhoriz : ∀ z : B.diag hAP,
      line ((B.coordChart hAP).symm (B.eDiag hAP, z))
        ((B.coordChart hAP).symm (B.oDiag hAP, z)) = B.horizLine hAP z.1 := by
    intro z
    have hne_pt : (B.coordChart hAP).symm (B.eDiag hAP, z) ≠
        (B.coordChart hAP).symm (B.oDiag hAP, z) := fun h =>
      (B.oDiag_ne_eDiag hAP).symm (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
    exact (B.horizLine_spec hAP z.1).1.line_eq
      (B.fromCoord_spec hAP (B.eDiag hAP, z)).2
      (B.fromCoord_spec hAP (B.oDiag hAP, z)).2 hne_pt
  have haa' : IsParallel
      (line ((B.coordChart hAP).symm (B.eDiag hAP, x))
        ((B.coordChart hAP).symm (B.oDiag hAP, x)))
      (line ((B.coordChart hAP).symm (B.eDiag hAP, p))
        ((B.coordChart hAP).symm (B.oDiag hAP, p))) := by
    rw [hhoriz x, hhoriz p]
    exact hAP.isParallel_trans (B.horizLine_spec hAP x.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP p.1).1 (B.horizLine_spec hAP x.1).2.2
      (isParallel_symm (B.horizLine_spec hAP p.1).2.2)
  have hab' : IsParallel
      (line ((B.coordChart hAP).symm (B.eDiag hAP, x))
        ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP)))
      (line ((B.coordChart hAP).symm (B.eDiag hAP, p))
        ((B.coordChart hAP).symm (B.oDiag hAP, r))) := by
    rw [line_comm, line_comm ((B.coordChart hAP).symm (B.eDiag hAP, p))]
    exact h2
  have hres := hAssoc L L' hL hL' hne hLL'
    ((B.coordChart hAP).symm (B.eDiag hAP, x))
    ((B.coordChart hAP).symm (B.eDiag hAP, y))
    ((B.coordChart hAP).symm (B.eDiag hAP, p))
    ((B.coordChart hAP).symm (B.eDiag hAP, q))
    ((B.coordChart hAP).symm (B.oDiag hAP, x))
    ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
    ((B.coordChart hAP).symm (B.oDiag hAP, p))
    ((B.coordChart hAP).symm (B.oDiag hAP, r))
    (hmemL x) (hmemL y) (hmemL p) (hmemL q)
    (hmemL' x) (hmemL' (B.oDiag hAP)) (hmemL' p) (hmemL' r)
    haa' hab' h1
  rwa [line_comm ((B.coordChart hAP).symm (B.eDiag hAP, y)),
    line_comm ((B.coordChart hAP).symm (B.eDiag hAP, q))] at hres

/-- **Theorem 37.3.2.** An affine space `X` is associative-puls if and only if for every
ternar of `X`, its puls loop is associative. -/
theorem isAssociativePuls_iff_forall_ternar_isAssoc (hAffSp : IsAffineSpace X) :
    IsAssociativePuls X ↔
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls := by
  constructor
  · intro hAssoc P hP B
    exact (hAssoc.subliner_of_isFlat hP.1).puls_isAssocOp
      (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP) B
  · intro hall L L' hL hL' hne hLL' a b α β a' b' α' β'
      ha hb hα hβ ha' hb' hα' hβ' h1 h2 h3
    have hdisj : L ∩ L' = ∅ := by
      by_contra hne_inter
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hL') (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp hLL')
    have hnot_mem : ∀ {p : X}, p ∈ L → p ∉ L' := fun hp hp' =>
      not_mem_of_inter_eq_empty hdisj hp hp'
    let P : Set X := flatHull (L ∪ L')
    have hP : IsPlane P := by
      have hP_eq : P = flatHull (insert b' L) := by
        have hsub1 : L ∪ L' ⊆ flatHull (insert b' L) :=
          Set.union_subset (fun x hx => subset_flatHull _ (Set.mem_insert_of_mem b' hx))
            (hLL'.2 b' hb')
        have hsub2 : insert b' L ⊆ flatHull (L ∪ L') :=
          Set.insert_subset (subset_flatHull _ (Or.inr hb'))
            (fun x hx => subset_flatHull _ (Or.inl hx))
        exact Set.Subset.antisymm (flatHull_minimal (isFlat_flatHull _) hsub1)
          (flatHull_minimal (isFlat_flatHull _) hsub2)
      rw [hP_eq]
      exact isPlane_flatHull_insert hL (fun h => hnot_mem h hb')
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have memP_L : ∀ {x : X}, x ∈ L → x ∈ P := fun hx => subset_flatHull _ (Or.inl hx)
    have memP_L' : ∀ {x : X}, x ∈ L' → x ∈ P := fun hx => subset_flatHull _ (Or.inr hx)
    obtain ⟨w, hwL', hwb'⟩ := hL'.exists_ne b'
    let pa : P := ⟨a, memP_L ha⟩
    let pb : P := ⟨b, memP_L hb⟩
    let pα : P := ⟨α, memP_L hα⟩
    let pβ : P := ⟨β, memP_L hβ⟩
    let pa' : P := ⟨a', memP_L' ha'⟩
    let pb' : P := ⟨b', memP_L' hb'⟩
    let pα' : P := ⟨α', memP_L' hα'⟩
    let pβ' : P := ⟨β', memP_L' hβ'⟩
    let pw : P := ⟨w, memP_L' hwL'⟩
    -- Choose `u ∈ L` such that `line b' u ∥ line a a'`
    have haa'_ne : pa ≠ pa' := fun h => by
      have heq : a = a' := congrArg Subtype.val h
      exact hnot_mem ha (heq ▸ ha')
    have hline_aa' : IsLine (line pa pa' : Set P) := ⟨pa, pa', haa'_ne, rfl⟩
    let H0 : Set P := parallelThrough hAP hline_aa' pb'
    have hH0_spec := parallelThrough_spec hAP hline_aa' pb'
    have hLP : IsLine (Subtype.val ⁻¹' L : Set P) := by
      rcases hL with ⟨x, y, hxy, rfl⟩
      refine ⟨⟨x, memP_L (refl_left x y)⟩, ⟨y, memP_L (refl_right x y)⟩,
        fun h => hxy (congrArg Subtype.val h), ?_⟩
      ext z
      simp only [Set.mem_preimage]
      rw [← val_image_line_of_isFlat hP.1 ⟨x, memP_L (refl_left x y)⟩ ⟨y, memP_L (refl_right x y)⟩]
      exact ⟨fun ⟨q, hq, hqval⟩ => (Subtype.ext hqval : q = z) ▸ hq, fun hz => ⟨z, hz, rfl⟩⟩
    have hnot_par_H0_L : ¬ IsParallel H0 (Subtype.val ⁻¹' L : Set P) := by
      intro hpar
      have hpar_aa'_L : IsParallel (line pa pa' : Set P) (Subtype.val ⁻¹' L : Set P) :=
        hAP.isParallel_trans hline_aa' hH0_spec.1 hLP (isParallel_symm hH0_spec.2.2) hpar
      have heq : (line pa pa' : Set P) = Subtype.val ⁻¹' L :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hline_aa')
          (isFlat_of_isLine hLP) ⟨pa, refl_left pa pa', ha⟩).mp hpar_aa'_L
      have ha'_in : pa' ∈ (Subtype.val ⁻¹' L : Set P) := heq ▸ refl_right pa pa'
      exact hnot_mem ha'_in ha'
    obtain ⟨pu, hu_H0, hu_L⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel hH0_spec.1 hLP hnot_par_H0_L).exists
    have htri : IsTriangle pu pb' pw := by
      have hne_b'w : pb' ≠ pw := fun h => hwb' (congrArg Subtype.val h).symm
      have hnot_u : pu ∉ (line pb' pw : Set P) := by
        intro hmem
        have hmemX : pu.1 ∈ line b' w := by
          rw [← val_image_line_of_isFlat hP.1 pb' pw]
          exact ⟨pu, hmem, rfl⟩
        rw [hL'.line_eq hb' hwL' hwb'.symm] at hmemX
        exact hnot_mem hu_L hmemX
      have hpl := isPlane_flatHull_insert ⟨pb', pw, hne_b'w, rfl⟩ hnot_u
      unfold IsTriangle
      rw [← rank_flatHull, ← flatHull_insert_flatHull ({pb', pw} : Set P) pu, flatHull_pair pb' pw]
      exact hpl.2
    let B : AffineBase P := ⟨pu, pb', pw, htri⟩
    have hAssocB := hall P hP B
    have hAssoc2 := ((puls_isAssoc_tfae hAP B).out 1 2).mp hAssocB
    have hline_ou_eq_H0 : (line B.o B.u : Set P) = H0 :=
      hH0_spec.1.line_eq hH0_spec.2.1 hu_H0 (fun h => by
        have heq : b' = pu.1 := congrArg Subtype.val h
        exact hnot_mem hu_L (heq ▸ hb'))
    have hcx_L' : ∀ (p : P), p.1 ∈ L' → B.coordX hAP p = B.oDiag hAP := by
      intro p hpL'
      have hp_in : p ∈ (line B.o B.w : Set P) := by
        have : p.1 ∈ line b' w := (hL'.line_eq hb' hwL' hwb'.symm).symm ▸ hpL'
        rw [← val_image_line_of_isFlat hP.1 pb' pw] at this
        rcases this with ⟨q, hq, hqval⟩
        have hq_eq : q = p := Subtype.ext hqval
        exact hq_eq ▸ hq
      have hmem := B.coordChart_image_vertAxis hAP
      have : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w := ⟨p, hp_in, rfl⟩
      rw [hmem] at this
      exact this
    have hcx_L : ∀ (p : P), p.1 ∈ L → B.coordX hAP p = B.eDiag hAP := by
      intro p hpL
      have hve : B.vertLine hAP (B.eDiag hAP).1 = B.vertLine hAP pu := by
        have hu_mem : B.u ∈ B.vertLine hAP (B.eDiag hAP).1 := by
          rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)]
          exact congrArg Prod.fst (B.coordChart_u hAP)
        exact (B.vertLine_eq_of_mem hAP hu_mem).symm
      have hp_in : p ∈ B.vertLine hAP (B.eDiag hAP).1 := by
        rw [hve]
        by_cases hpu : p = pu
        · exact hpu ▸ (B.vertLine_spec hAP pu).2.1
        · have hne_X : p.1 ≠ pu.1 := fun h => hpu (Subtype.ext h)
          have hpar_L : IsParallel (line p pu : Set P) (line B.o B.w : Set P) := by
            rw [isParallel_subliner_iff hP.1, hL.line_eq hpL hu_L hne_X,
              hL'.line_eq hb' hwL' hwb'.symm]
            exact hLL'
          have heq : line p pu = B.vertLine hAP pu :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨p, pu, hpu, rfl⟩ (refl_right p pu) hpar_L
          exact heq ▸ refl_left p pu
      rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hp_in
      exact hp_in
    have hcy_eq : ∀ (p p' : P), p.1 ∈ L → p'.1 ∈ L' →
        IsParallel (line p.1 p'.1) (line a a') → B.coordY hAP p' = B.coordY hAP p := by
      intro p p' hpL hp'L' hpar
      have hne_pp' : p ≠ p' := fun h => hnot_mem hpL (congrArg Subtype.val h ▸ hp'L')
      have hparP : IsParallel (line p p' : Set P) (line B.o B.u : Set P) := by
        rw [hline_ou_eq_H0]
        exact hAP.isParallel_trans ⟨p, p', hne_pp', rfl⟩ hline_aa' hH0_spec.1
          ((isParallel_subliner_iff hP.1 p p' pa pa').mpr hpar) (isParallel_symm hH0_spec.2.2)
      have heq : line p p' = B.horizLine hAP p :=
        parallelThrough_unique hAP B.isLine_horizAxis
          ⟨p, p', hne_pp', rfl⟩ (refl_left p p') hparP
      have hp'_in : p' ∈ B.horizLine hAP p := heq ▸ refl_right p p'
      have heq_h := B.horizLine_eq_of_mem hAP hp'_in
      exact (B.coordY_eq_iff hAP p' (B.coordY hAP p)).mpr
        (heq_h ▸ B.coordY_mem_horizLine hAP p)
    let x := B.coordY hAP pa
    let y := B.coordY hAP pb
    let p := B.coordY hAP pα
    let q := B.coordY hAP pβ
    let r := B.coordY hAP pβ'
    have hpb'_eq : pb' = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_o hAP
    have hpa_eq : pa = (B.coordChart hAP).symm (B.eDiag hAP, x) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pa ha) rfl
    have hpa'_eq : pa' = (B.coordChart hAP).symm (B.oDiag hAP, x) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pa' ha') (hcy_eq pa pa' ha ha' (isParallel_refl _))
    have hpb_eq : pb = (B.coordChart hAP).symm (B.eDiag hAP, y) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pb hb) rfl
    have hpα_eq : pα = (B.coordChart hAP).symm (B.eDiag hAP, p) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pα hα) rfl
    have hpα'_eq : pα' = (B.coordChart hAP).symm (B.oDiag hAP, p) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pα' hα') (hcy_eq pα pα' hα hα' (isParallel_symm h1))
    have hpβ_eq : pβ = (B.coordChart hAP).symm (B.eDiag hAP, q) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pβ hβ) rfl
    have hpβ'_eq : pβ' = (B.coordChart hAP).symm (B.oDiag hAP, r) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pβ' hβ') rfl
    have hhyp1 : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (B.eDiag hAP, y)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, p))
          ((B.coordChart hAP).symm (B.eDiag hAP, q))) := by
      rw [← hpa'_eq, ← hpb_eq, ← hpα'_eq, ← hpβ_eq, isParallel_subliner_iff hP.1]
      exact h3
    have hhyp2 : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, x)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, r))
          ((B.coordChart hAP).symm (B.eDiag hAP, p))) := by
      rw [← hpb'_eq, ← hpa_eq, ← hpβ'_eq, ← hpα_eq, line_comm pb' pa, line_comm pβ' pα,
        isParallel_subliner_iff hP.1]
      exact h2
    have hconc : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, y)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, r))
          ((B.coordChart hAP).symm (B.eDiag hAP, q))) :=
      hAssoc2 x y p q r hhyp1 hhyp2
    rw [← hpb'_eq, ← hpb_eq, ← hpβ'_eq, ← hpβ_eq, line_comm pb' pb, line_comm pβ' pβ] at hconc
    exact (isParallel_subliner_iff hP.1 pb pb' pβ pβ').mp hconc

/-- **Theorem 37.3.3.** Let `X` be an affine space of prime-power order `p ^ n`.
If `X` is associative-puls, then `X` is `∂`-translation. -/
theorem isDirTranslation_of_isAssociativePuls_prime_pow (hAffSp : IsAffineSpace X)
    (hAssoc : IsAssociativePuls X) {p n : ℕ} (hp : Nat.Prime p)
    (h2 : IsKBalancedWith X 2 ((p ^ n : ℕ) : Cardinal.{u})) : IsDirTranslation X := by
  by_cases hrk : rank (Set.univ : Set X) = 3
  · have hAP : IsAffinePlane X := ⟨hAffSp.isPlayfair, hrk⟩
    refine isDirTranslation_of_symSharpHL_subgroup hAffSp.isPlayfair hrk hp h2 ?_
    intro h v hhv L hLv Λ hΛL
    by_cases hLΛ : L = Λ
    · subst hLΛ
      refine ⟨⊥, ?_⟩
      have hself := symSharpHL_self
        (isAffineSpace_of_isPlayfair_isPlaneLiner hAffSp.isPlayfair hrk) hrk
        (boundary_isLine_of_mem hLv) (fun hm => hhv (Boundary.eq_of_mem_mem hm hLv))
      simpa using hself.symm
    · have hL : IsLine L := boundary_isLine_of_mem hLv
      have hΛ : IsLine Λ := hΛL.1
      obtain ⟨o, hoΛ, w, hwΛ, how⟩ := hΛ.exists_two_ne
      have hLh : L ∉ h.1 := fun hm => hhv (Boundary.eq_of_mem_mem hm hLv)
      obtain ⟨u, huL, hou_dir⟩ :=
        (existsUnique_inter_dirLine_of_isPlaneLiner hAffSp hrk hL hLh o).exists
      have hdisj : L ∩ Λ = ∅ := by
        by_contra hne_inter
        exact hLΛ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
          (isFlat_of_isLine hΛ) (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp
          (isParallel_symm hΛL.2))
      have huΛ : u ∉ Λ := fun hu' => not_mem_of_inter_eq_empty hdisj huL hu'
      have htri : IsTriangle u o w := by
        have hu_not : u ∉ line o w := by rwa [hΛ.line_eq hoΛ hwΛ how]
        have hpl := isPlane_flatHull_insert ⟨o, w, how, rfl⟩ hu_not
        unfold IsTriangle
        rw [← rank_flatHull, ← flatHull_insert_flatHull ({o, w} : Set X) u, flatHull_pair o w]
        exact hpl.2
      let B : AffineBase X := ⟨u, o, w, htri⟩
      have hB_vert : line B.o B.w = Λ := hΛ.line_eq hoΛ hwΛ how
      have hB_horiz : line B.o B.u = dirLine o h := by
        have hou_ne : o ≠ u := fun heq => huΛ (heq ▸ hoΛ)
        exact (dirLine_isLine o h).line_eq (mem_dirLine o h)
          (hou_dir.symm ▸ mem_dirLine u h) hou_ne
      have hB_hdir : B.horizDir hAP = h := by
        have h1 : line B.o B.u ∈ (B.horizDir hAP).1 :=
          Boundary.mem_ofSpreading (hAffSp.isSpreadingLine B.isLine_horizAxis)
        have h2' : line B.o B.u ∈ h.1 := hB_horiz ▸ dirLine_mem o h
        exact Boundary.eq_of_mem_mem h1 h2'
      have hB_vertLine : B.vertLine hAP (B.eDiag hAP).1 = L := by
        have hu_mem : B.u ∈ B.vertLine hAP (B.eDiag hAP).1 := by
          rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)]
          exact congrArg Prod.fst (B.coordChart_u hAP)
        have hve_eq : B.vertLine hAP (B.eDiag hAP).1 = B.vertLine hAP B.u :=
          (B.vertLine_eq_of_mem hAP hu_mem).symm
        rw [hve_eq]
        exact (parallelThrough_unique hAP B.isLine_vertAxis hL huL
          (hB_vert ▸ isParallel_symm hΛL.2)).symm
      have hAssocOp : IsAssocOp (B.toTernar hAP).puls := hAssoc.puls_isAssocOp hAP B
      have hsubB := ((puls_isAssoc_tfae_symDelta hAP B).out 1 2).mp hAssocOp
      rcases hsubB with ⟨H, hH⟩
      have hcast : ∀ {L₁ L₂ : Set X} {h₁ : IsLine L₁} {h₂ : IsLine L₂}
          {Λ₁ Λ₂ : Set X} {hΛ₁ : Λ₁ ∈ parallelClass L₁} {hΛ₂ : Λ₂ ∈ parallelClass L₂}
          {d₁ d₂ : Boundary X} {hd₁ : L₁ ∉ d₁.1} {hd₂ : L₂ ∉ d₂.1},
          L₁ = L₂ → Λ₁ = Λ₂ → d₁ = d₂ →
          (∃ K : Subgroup (Equiv.Perm L₁), (K : Set (Equiv.Perm L₁)) =
            symSharpHL (isAffineSpace_of_isPlayfair_isPlaneLiner hAffSp.isPlayfair hrk)
              hrk h₁ hΛ₁ hd₁) →
          ∃ K : Subgroup (Equiv.Perm L₂), (K : Set (Equiv.Perm L₂)) =
            symSharpHL (isAffineSpace_of_isPlayfair_isPlaneLiner hAffSp.isPlayfair hrk)
              hrk h₂ hΛ₂ hd₂ := by
        rintro L₁ _ h₁ h₂ Λ₁ _ hΛ₁ hΛ₂ d₁ _ hd₁ hd₂ rfl rfl rfl hK
        exact hK
      exact hcast hB_vertLine hB_vert hB_hdir ⟨H, hH⟩
  · have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_rank_ne_three hAffSp.isAffine hrk
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
    have hTr : IsTranslationLiner X :=
      (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine hAffSp.isRegular).mp
        hTh
    exact isDirTranslation_of_isTranslationLiner hAffSp hTr

end Liner
