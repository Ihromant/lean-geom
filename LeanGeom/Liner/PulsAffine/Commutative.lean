import LeanGeom.Liner.PulsAffine.Associative
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.Thales.Basic

/-!
# Commutative-Puls Affine Spaces (Chapter 37, §37.4)

Formalization of Definition 37.4.1, Theorems 37.4.2–37.4.3, and Corollary 37.4.4.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- **Definition 37.4.1.** An affine liner `X` is *commutative-puls* if for any distinct
parallel lines `L, L'` in `X` and points `a, b, c ∈ L` and `a', b', c' ∈ L'`,
`line a b' ∥ line a' b` and `line b c' ∥ line b' c` imply `line a c' ∥ line a' c`. -/
def IsCommutativePuls (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →
  ∀ (a b c a' b' c' : X), a ∈ L → b ∈ L → c ∈ L → a' ∈ L' → b' ∈ L' → c' ∈ L' →
  IsParallel (line a b') (line a' b) → IsParallel (line b c') (line b' c) →
  IsParallel (line a c') (line a' c)

/-- `IsCommutativePuls` passes to flat subliners. -/
lemma IsCommutativePuls.subliner_of_isFlat (hComm : IsCommutativePuls X)
    {F : Set X} (hF : IsFlat F) : IsCommutativePuls F := by
  intro L L' hL hL' hne hpar a b c a' b' c' ha hb hc ha' hb' hc' h1 h2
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
  have hres := hComm (line p.1 q.1) (line p'.1 q'.1) hL_X hL'_X hne_X hpar_X
    a.1 b.1 c.1 a'.1 b'.1 c'.1
    (mem_lift ha) (mem_lift hb) (mem_lift hc)
    (mem_lift ha') (mem_lift hb') (mem_lift hc')
    ((isParallel_subliner_iff hF a b' a' b).mp h1)
    ((isParallel_subliner_iff hF b c' b' c).mp h2)
  exact (isParallel_subliner_iff hF a c' a' c).mpr hres

/-- **Theorem 37.4.2.** An affine space `X` is commutative-puls if and only if for every
ternar of `X`, its puls loop is commutative. -/
theorem isCommutativePuls_iff_forall_ternar_isComm (hAffSp : IsAffineSpace X) :
    IsCommutativePuls X ↔
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsCommOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls := by
  constructor
  · intro hComm P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hCommP : IsCommutativePuls P := hComm.subliner_of_isFlat hP.1
    refine ((puls_isComm_tfae hAP B).out 2 1).mp ?_
    intro x y z hpar
    let L := line B.o B.w
    let L' := B.vertLine hAP (B.eDiag hAP).1
    have hL : IsLine L := B.isLine_vertAxis
    have hL' : IsLine L' := (B.vertLine_spec hAP (B.eDiag hAP).1).1
    have hne : L ≠ L' := by
      intro heq
      have ho : B.o ∈ L' := heq ▸ refl_left B.o B.w
      change B.o ∈ B.vertLine hAP (B.eDiag hAP).1 at ho
      rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at ho
      exact B.oDiag_ne_eDiag hAP ((congrArg Prod.fst (B.coordChart_o hAP)).symm.trans ho)
    have hLL' : IsParallel L L' := isParallel_symm (B.vertLine_spec hAP (B.eDiag hAP).1).2.2
    have hmemL : ∀ t : B.diag hAP, (B.coordChart hAP).symm (B.oDiag hAP, t) ∈ L := fun t => by
      have hv : B.vertLine hAP (B.oDiag hAP).1 = L :=
        parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
      exact hv ▸ (B.fromCoord_spec hAP (B.oDiag hAP, t)).1
    have hmemL' : ∀ t : B.diag hAP, (B.coordChart hAP).symm (B.eDiag hAP, t) ∈ L' := fun t =>
      (B.fromCoord_spec hAP (B.eDiag hAP, t)).1
    have hhoriz : ∀ t : B.diag hAP,
        line ((B.coordChart hAP).symm (B.oDiag hAP, t))
          ((B.coordChart hAP).symm (B.eDiag hAP, t)) = B.horizLine hAP t.1 := by
      intro t
      have hne_pt : (B.coordChart hAP).symm (B.oDiag hAP, t) ≠
          (B.coordChart hAP).symm (B.eDiag hAP, t) := fun h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
      exact (B.horizLine_spec hAP t.1).1.line_eq
        (B.fromCoord_spec hAP (B.oDiag hAP, t)).2
        (B.fromCoord_spec hAP (B.eDiag hAP, t)).2 hne_pt
    have h1 : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (B.eDiag hAP, x)))
        (line ((B.coordChart hAP).symm (B.eDiag hAP, y))
          ((B.coordChart hAP).symm (B.oDiag hAP, y))) := by
      rw [line_comm ((B.coordChart hAP).symm (B.eDiag hAP, y)), hhoriz x, hhoriz y]
      exact hAP.isParallel_trans (B.horizLine_spec hAP x.1).1 B.isLine_horizAxis
        (B.horizLine_spec hAP y.1).1 (B.horizLine_spec hAP x.1).2.2
        (isParallel_symm (B.horizLine_spec hAP y.1).2.2)
    have h2 : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, y))
          ((B.coordChart hAP).symm (B.eDiag hAP, z)))
        (line ((B.coordChart hAP).symm (B.eDiag hAP, x))
          ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))) := by
      rw [line_comm ((B.coordChart hAP).symm (B.eDiag hAP, x))]
      exact isParallel_symm hpar
    have hres := hCommP L L' hL hL' hne hLL'
      ((B.coordChart hAP).symm (B.oDiag hAP, x))
      ((B.coordChart hAP).symm (B.oDiag hAP, y))
      ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
      ((B.coordChart hAP).symm (B.eDiag hAP, y))
      ((B.coordChart hAP).symm (B.eDiag hAP, x))
      ((B.coordChart hAP).symm (B.eDiag hAP, z))
      (hmemL x) (hmemL y) (hmemL (B.oDiag hAP))
      (hmemL' y) (hmemL' x) (hmemL' z) h1 h2
    rw [line_comm ((B.coordChart hAP).symm (B.eDiag hAP, y))] at hres
    exact isParallel_symm hres
  · intro hall L L' hL hL' hne hLL' a b c a' b' c' ha hb hc ha' hb' hc' h1 h2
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
    obtain ⟨w, hwL, hwc⟩ := hL.exists_ne c
    let pa : P := ⟨a, memP_L ha⟩
    let pb : P := ⟨b, memP_L hb⟩
    let pc : P := ⟨c, memP_L hc⟩
    let pw : P := ⟨w, memP_L hwL⟩
    let pa' : P := ⟨a', memP_L' ha'⟩
    let pb' : P := ⟨b', memP_L' hb'⟩
    let pc' : P := ⟨c', memP_L' hc'⟩
    have hab'_ne : pa ≠ pb' := fun h =>
      have heq : a = b' := congrArg Subtype.val h
      hnot_mem ha (heq ▸ hb')
    have hline_ab' : IsLine (line pa pb' : Set P) := ⟨pa, pb', hab'_ne, rfl⟩
    let H0 : Set P := parallelThrough hAP hline_ab' pc
    have hH0_spec := parallelThrough_spec hAP hline_ab' pc
    have hL'P : IsLine (Subtype.val ⁻¹' L' : Set P) := by
      rcases hL' with ⟨x, y, hxy, rfl⟩
      refine ⟨⟨x, memP_L' (refl_left x y)⟩, ⟨y, memP_L' (refl_right x y)⟩,
        fun h => hxy (congrArg Subtype.val h), ?_⟩
      ext z
      simp only [Set.mem_preimage]
      rw [← val_image_line_of_isFlat hP.1 ⟨x, memP_L' (refl_left x y)⟩
        ⟨y, memP_L' (refl_right x y)⟩]
      exact ⟨fun ⟨q, hq, hqval⟩ => (Subtype.ext hqval : q = z) ▸ hq, fun hz => ⟨z, hz, rfl⟩⟩
    have hnot_par_H0_L' : ¬ IsParallel H0 (Subtype.val ⁻¹' L' : Set P) := by
      intro hpar
      have hpar_ab'_L' : IsParallel (line pa pb' : Set P) (Subtype.val ⁻¹' L' : Set P) :=
        hAP.isParallel_trans hline_ab' hH0_spec.1 hL'P (isParallel_symm hH0_spec.2.2) hpar
      have heq : (line pa pb' : Set P) = Subtype.val ⁻¹' L' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hline_ab')
          (isFlat_of_isLine hL'P) ⟨pb', refl_right pa pb', hb'⟩).mp hpar_ab'_L'
      have ha_in : pa ∈ (Subtype.val ⁻¹' L' : Set P) := heq ▸ refl_left pa pb'
      exact hnot_mem ha ha_in
    obtain ⟨pu, hu_H0, hu_L'⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel hH0_spec.1 hL'P hnot_par_H0_L').exists
    have htri : IsTriangle pu pc pw := by
      have hne_cw : pc ≠ pw := fun h => hwc (congrArg Subtype.val h).symm
      have hnot_u : pu ∉ (line pc pw : Set P) := by
        intro hmem
        have hmemX : pu.1 ∈ line c w := by
          rw [← val_image_line_of_isFlat hP.1 pc pw]
          exact ⟨pu, hmem, rfl⟩
        rw [hL.line_eq hc hwL hwc.symm] at hmemX
        exact hnot_mem hmemX hu_L'
      have hpl := isPlane_flatHull_insert ⟨pc, pw, hne_cw, rfl⟩ hnot_u
      unfold IsTriangle
      rw [← rank_flatHull, ← flatHull_insert_flatHull ({pc, pw} : Set P) pu, flatHull_pair pc pw]
      exact hpl.2
    let B : AffineBase P := ⟨pu, pc, pw, htri⟩
    have hCommB := hall P hP B
    have hComm2 := ((puls_isComm_tfae hAP B).out 1 2).mp hCommB
    have hline_ou_eq_H0 : (line B.o B.u : Set P) = H0 :=
      hH0_spec.1.line_eq hH0_spec.2.1 hu_H0 (fun h =>
        have heq : c = pu.1 := congrArg Subtype.val h
        hnot_mem hc (heq ▸ hu_L'))
    have hcx_L : ∀ (p : P), p.1 ∈ L → B.coordX hAP p = B.oDiag hAP := by
      intro p hpL
      have hp_in : p ∈ (line B.o B.w : Set P) := by
        have : p.1 ∈ line c w := (hL.line_eq hc hwL hwc.symm).symm ▸ hpL
        rw [← val_image_line_of_isFlat hP.1 pc pw] at this
        rcases this with ⟨q, hq, hqval⟩
        exact (Subtype.ext hqval : q = p) ▸ hq
      have hmem := B.coordChart_image_vertAxis hAP
      have : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w := ⟨p, hp_in, rfl⟩
      rw [hmem] at this
      exact this
    have hcx_L' : ∀ (p : P), p.1 ∈ L' → B.coordX hAP p = B.eDiag hAP := by
      intro p hpL'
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
          have hpar_L' : IsParallel (line p pu : Set P) (line B.o B.w : Set P) := by
            rw [isParallel_subliner_iff hP.1, hL'.line_eq hpL' hu_L' hne_X,
              hL.line_eq hc hwL hwc.symm]
            exact isParallel_symm hLL'
          have heq : line p pu = B.vertLine hAP pu :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨p, pu, hpu, rfl⟩ (refl_right p pu) hpar_L'
          exact heq ▸ refl_left p pu
      rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hp_in
      exact hp_in
    have hcy_eq : ∀ (p p' : P), p.1 ∈ L → p'.1 ∈ L' →
        IsParallel (line p.1 p'.1) (line a b') → B.coordY hAP p' = B.coordY hAP p := by
      intro p p' hpL hp'L' hpar
      have hne_pp' : p ≠ p' := fun h => hnot_mem hpL (congrArg Subtype.val h ▸ hp'L')
      have hparP : IsParallel (line p p' : Set P) (line B.o B.u : Set P) := by
        rw [hline_ou_eq_H0]
        exact hAP.isParallel_trans ⟨p, p', hne_pp', rfl⟩ hline_ab' hH0_spec.1
          ((isParallel_subliner_iff hP.1 p p' pa pb').mpr hpar) (isParallel_symm hH0_spec.2.2)
      have heq : line p p' = B.horizLine hAP p :=
        parallelThrough_unique hAP B.isLine_horizAxis
          ⟨p, p', hne_pp', rfl⟩ (refl_left p p') hparP
      have hp'_in : p' ∈ B.horizLine hAP p := heq ▸ refl_right p p'
      have heq_h := B.horizLine_eq_of_mem hAP hp'_in
      exact (B.coordY_eq_iff hAP p' (B.coordY hAP p)).mpr
        (heq_h ▸ B.coordY_mem_horizLine hAP p)
    let x := B.coordY hAP pa
    let y := B.coordY hAP pb
    let z := B.coordY hAP pc'
    have hpc_eq : pc = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_o hAP
    have hpa_eq : pa = (B.coordChart hAP).symm (B.oDiag hAP, x) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pa ha) rfl
    have hpb'_eq : pb' = (B.coordChart hAP).symm (B.eDiag hAP, x) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pb' hb') (hcy_eq pa pb' ha hb' (isParallel_refl _))
    have hpb_eq : pb = (B.coordChart hAP).symm (B.oDiag hAP, y) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pb hb) rfl
    have hpa'_eq : pa' = (B.coordChart hAP).symm (B.eDiag hAP, y) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pa' ha')
        (hcy_eq pb pa' hb ha' (line_comm b a' ▸ isParallel_symm h1))
    have hpc'_eq : pc' = (B.coordChart hAP).symm (B.eDiag hAP, z) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pc' hc') rfl
    have hhyp : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, x)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, y))
          ((B.coordChart hAP).symm (B.eDiag hAP, z))) := by
      rw [← hpc_eq, ← hpb'_eq, ← hpb_eq, ← hpc'_eq, line_comm pc pb',
        isParallel_subliner_iff hP.1]
      exact isParallel_symm h2
    have hconc : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, y)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (B.eDiag hAP, z))) :=
      hComm2 x y z hhyp
    rw [← hpc_eq, ← hpa'_eq, ← hpa_eq, ← hpc'_eq, line_comm pc pa'] at hconc
    exact isParallel_symm ((isParallel_subliner_iff hP.1 pa' pc pa pc').mp hconc)

/-- **Theorem 37.4.3.** Every commutative-puls affine space is associative-puls. -/
theorem isAssociativePuls_of_isCommutativePuls (hAffSp : IsAffineSpace X)
    (hComm : IsCommutativePuls X) : IsAssociativePuls X := by
  intro L L' hL hL' hne hLL' a b α β a' b' α' β' ha hb hα hβ ha' hb' hα' hβ' h1 h2 h3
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
  let pa : P := ⟨a, memP_L ha⟩
  let pb : P := ⟨b, memP_L hb⟩
  let pa' : P := ⟨a', memP_L' ha'⟩
  let pb' : P := ⟨b', memP_L' hb'⟩
  have hLP : IsLine (Subtype.val ⁻¹' L : Set P) := by
    rcases hL with ⟨x, y, hxy, rfl⟩
    refine ⟨⟨x, memP_L (refl_left x y)⟩, ⟨y, memP_L (refl_right x y)⟩,
      fun h => hxy (congrArg Subtype.val h), ?_⟩
    ext z; simp only [Set.mem_preimage]
    rw [← val_image_line_of_isFlat hP.1 ⟨x, memP_L (refl_left x y)⟩ ⟨y, memP_L (refl_right x y)⟩]
    exact ⟨fun ⟨q, hq, hqval⟩ => (Subtype.ext hqval : q = z) ▸ hq, fun hz => ⟨z, hz, rfl⟩⟩
  have hL'P : IsLine (Subtype.val ⁻¹' L' : Set P) := by
    rcases hL' with ⟨x, y, hxy, rfl⟩
    refine ⟨⟨x, memP_L' (refl_left x y)⟩, ⟨y, memP_L' (refl_right x y)⟩,
      fun h => hxy (congrArg Subtype.val h), ?_⟩
    ext z; simp only [Set.mem_preimage]
    rw [← val_image_line_of_isFlat hP.1 ⟨x, memP_L' (refl_left x y)⟩
      ⟨y, memP_L' (refl_right x y)⟩]
    exact ⟨fun ⟨q, hq, hqval⟩ => (Subtype.ext hqval : q = z) ▸ hq, fun hz => ⟨z, hz, rfl⟩⟩
  -- Choose `c ∈ L` with `line c b' ∥ line a a'`
  have hline_aa' : IsLine (line pa pa' : Set P) :=
    ⟨pa, pa', fun h =>
      have heq : a = a' := congrArg Subtype.val h
      hnot_mem ha (heq ▸ ha'), rfl⟩
  let H1 := parallelThrough hAP hline_aa' pb'
  have hH1_spec := parallelThrough_spec hAP hline_aa' pb'
  have hnot_par1 : ¬ IsParallel H1 (Subtype.val ⁻¹' L : Set P) := by
    intro hpar
    have hp := hAP.isParallel_trans hline_aa' hH1_spec.1 hLP (isParallel_symm hH1_spec.2.2) hpar
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hline_aa')
      (isFlat_of_isLine hLP) ⟨pa, refl_left pa pa', ha⟩).mp hp
    have ha'_in : pa' ∈ (Subtype.val ⁻¹' L : Set P) := heq ▸ refl_right pa pa'
    exact hnot_mem ha'_in ha'
  obtain ⟨pc, hc_H1, hcL⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hH1_spec.1 hLP hnot_par1).exists
  have hcb'_eq : (line pc pb' : Set P) = H1 :=
    hH1_spec.1.line_eq hc_H1 hH1_spec.2.1 (fun h => hnot_mem hcL (congrArg Subtype.val h ▸ hb'))
  have hcb'_par : IsParallel (line pc.1 b') (line a a') :=
    (isParallel_subliner_iff hP.1 pc pb' pa pa').mp (hcb'_eq.symm ▸ hH1_spec.2.2)
  -- Choose `c' ∈ L'` with `line c c' ∥ line b a'`
  have hline_ba' : IsLine (line pb pa' : Set P) :=
    ⟨pb, pa', fun h =>
      have heq : b = a' := congrArg Subtype.val h
      hnot_mem hb (heq ▸ ha'), rfl⟩
  let H2 := parallelThrough hAP hline_ba' pc
  have hH2_spec := parallelThrough_spec hAP hline_ba' pc
  have hnot_par2 : ¬ IsParallel H2 (Subtype.val ⁻¹' L' : Set P) := by
    intro hpar
    have hp := hAP.isParallel_trans hline_ba' hH2_spec.1 hL'P (isParallel_symm hH2_spec.2.2) hpar
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hline_ba')
      (isFlat_of_isLine hL'P) ⟨pa', refl_right pb pa', ha'⟩).mp hp
    have hb_in : pb ∈ (Subtype.val ⁻¹' L' : Set P) := heq ▸ refl_left pb pa'
    exact hnot_mem hb hb_in
  obtain ⟨pc', hc'_H2, hc'L'⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hH2_spec.1 hL'P hnot_par2).exists
  have hcc'_eq : (line pc pc' : Set P) = H2 :=
    hH2_spec.1.line_eq hH2_spec.2.1 hc'_H2 (fun h => hnot_mem hcL (congrArg Subtype.val h ▸ hc'L'))
  have hcc'_par : IsParallel (line pc.1 pc'.1) (line b a') :=
    (isParallel_subliner_iff hP.1 pc pc' pb pa').mp (hcc'_eq.symm ▸ hH2_spec.2.2)
  have hline_X : ∀ {u v : X}, u ∈ L → v ∈ L' → IsLine (line u v) := fun {u v} hu hv =>
    ⟨u, v, fun h => hnot_mem hu (h ▸ hv), rfl⟩
  have htrans : ∀ {A B C : Set X}, IsLine A → IsLine B → IsLine C →
      IsParallel A B → IsParallel B C → IsParallel A C :=
    fun hA hB hC hAB hBC =>
      isParallel_trans_lines_of_isProaffine_of_isRegular
        hAffSp.isProaffine hAffSp.isRegular hA hB hC hAB hBC
  -- Step 1: triples (a, c, b) and (b', a', c') → line a c' ∥ line b' b
  have hstep1 : IsParallel (line a pc'.1) (line b' b) :=
    hComm L L' hL hL' hne hLL' a pc.1 b b' a' pc'.1 ha hcL hb hb' ha' hc'L'
      (line_comm b' pc.1 ▸ isParallel_symm hcb'_par)
      (line_comm a' b ▸ hcc'_par)
  -- Step 2: triples (α, c, β) and (b', α', c') → line α c' ∥ line b' β
  have hαα'_cb' : IsParallel (line α α') (line b' pc.1) :=
    htrans (hline_X hα hα') (hline_X ha ha') (line_comm pc.1 b' ▸ hline_X hcL hb')
      (isParallel_symm h1) (line_comm b' pc.1 ▸ isParallel_symm hcb'_par)
  have hcc'_α'β : IsParallel (line pc.1 pc'.1) (line α' β) :=
    htrans (hline_X hcL hc'L') (hline_X hb ha')
      (line_comm β α' ▸ hline_X hβ hα') hcc'_par (line_comm a' b ▸ h3)
  have hstep2 : IsParallel (line α pc'.1) (line b' β) :=
    hComm L L' hL hL' hne hLL' α pc.1 β b' α' pc'.1 hα hcL hβ hb' hα' hc'L' hαα'_cb' hcc'_α'β
  -- Step 3: triples (a, α, β) and (β', b', c') → line a c' ∥ line β' β
  have hstep3 : IsParallel (line a pc'.1) (line β' β) :=
    hComm L L' hL hL' hne hLL' a α β β' b' pc'.1 ha hα hβ hβ' hb' hc'L'
      (line_comm α β' ▸ h2) hstep2
  -- Combine Steps 1 and 3
  have hfinal := htrans (line_comm b b' ▸ hline_X hb hb') (hline_X ha hc'L')
    (line_comm β β' ▸ hline_X hβ hβ') (isParallel_symm hstep1) hstep3
  rwa [line_comm b' b, line_comm β' β] at hfinal

/-- **Corollary 37.4.4.** Every Thalesian affine space is commutative-puls. -/
theorem isCommutativePuls_of_isThalesian (hAffSp : IsAffineSpace X)
    (hTh : IsThalesian X) : IsCommutativePuls X := by
  rw [isCommutativePuls_iff_forall_ternar_isComm hAffSp]
  intro P hP B
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  have hThP : IsThalesian P :=
    (isThalesian_iff_forall_threeLong_plane_of_isProclus
      (isProclus_of_isPlayfair hAffSp.isPlayfair)).mp hTh P hP hAP.isLong_three
  have hTrP : IsTranslationLiner P :=
    (isThalesian_iff_isTranslationLiner hAP.isLong_three hAP.isAffine hAP.isRegular).mp hThP
  have hAffSpP : IsAffineSpace P :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  have hCommPlus : (B.toTernar hAP).IsCommPlus :=
    B.isCommPlus_of_isTranslationLiner hAP hAffSpP hTrP
  have hTrTernar : (B.toTernar hAP).IsTranslation :=
    ((B.isTranslationLiner_ternar_tfae hAP).out 1 3).mp hTrP
  have hEq : (B.toTernar hAP).IsPlusEqPuls := hTrTernar.1.isLinear_and_isPlusEqPuls.2
  intro x y
  rw [← hEq x y, ← hEq y x]
  exact hCommPlus x y

end Liner
