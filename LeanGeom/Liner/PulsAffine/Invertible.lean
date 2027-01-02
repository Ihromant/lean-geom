import LeanGeom.Liner.TernarGeom.PulsGeom
import LeanGeom.Liner.PlusAffine.Invertible
import LeanGeom.Liner.Loops.Alternative

/-!
# Invertible-Puls Affine Spaces (Chapter 37, §37.1)

Formalization of Definition 37.1.1, Theorem 37.1.2, and Theorem 37.1.3
(including Claims 37.1.4–37.1.7).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- **Definition 37.1.1.** An affine liner `X` is *invertible-puls* if for any distinct
parallel lines `L, L'` in `X` and points `a, b, c ∈ L` and `a', b', c' ∈ L'`,
`line a a' ∥ line b b' ∥ line c c'` and `line a b' ∥ line b c'` imply
`line a' b ∥ line b' c`. -/
def IsInvertiblePuls (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →
  ∀ (a b c a' b' c' : X), a ∈ L → b ∈ L → c ∈ L → a' ∈ L' → b' ∈ L' → c' ∈ L' →
  IsParallel (line a a') (line b b') → IsParallel (line b b') (line c c') →
  IsParallel (line a b') (line b c') → IsParallel (line a' b) (line b' c)

/-- `IsInvertiblePuls` passes to flat subliners. -/
lemma IsInvertiblePuls.subliner_of_isFlat (hInv : IsInvertiblePuls X)
    {F : Set X} (hF : IsFlat F) : IsInvertiblePuls F := by
  intro L L' hL hL' hne hpar a b c a' b' c' ha hb hc ha' hb' hc' h1 h2 h3
  rcases hL with ⟨p, q, hpq, rfl⟩
  rcases hL' with ⟨p', q', hp'q', rfl⟩
  have hL_X : IsLine (line p.1 q.1 : Set X) := ⟨p.1, q.1, fun h => hpq (Subtype.ext h), rfl⟩
  have hL'_X : IsLine (line p'.1 q'.1 : Set X) := ⟨p'.1, q'.1, fun h => hp'q' (Subtype.ext h), rfl⟩
  have hne_X : (line p.1 q.1 : Set X) ≠ line p'.1 q'.1 := by
    intro heq
    apply hne
    ext x
    have := Set.ext_iff.mp heq x.1
    simpa [← val_image_line_of_isFlat hF] using this
  have hpar_X : IsParallel (line p.1 q.1 : Set X) (line p'.1 q'.1 : Set X) :=
    (isParallel_subliner_iff hF p q p' q').mp hpar
  have mem_lift : ∀ {u v w : F}, w ∈ (line u v : Set F) → w.1 ∈ (line u.1 v.1 : Set X) := by
    intro u v w hw
    rw [← val_image_line_of_isFlat hF]
    exact ⟨w, hw, rfl⟩
  have hres := hInv (line p.1 q.1) (line p'.1 q'.1) hL_X hL'_X hne_X hpar_X
    a.1 b.1 c.1 a'.1 b'.1 c'.1
    (mem_lift ha) (mem_lift hb) (mem_lift hc)
    (mem_lift ha') (mem_lift hb') (mem_lift hc')
    ((isParallel_subliner_iff hF a a' b b').mp h1)
    ((isParallel_subliner_iff hF b b' c c').mp h2)
    ((isParallel_subliner_iff hF a b' b c').mp h3)
  exact (isParallel_subliner_iff hF a' b b' c).mpr hres

/-- Helper: vertical axis `line B.o B.w` and `B.vertLine hAP (B.eDiag hAP).1` are distinct
parallel lines in `X`, and coordinate points `(o, y)` and `(e, y)` lie on them with
horizontal connecting lines. -/
private lemma vertAxis_ne_vertLine_e (hAP : IsAffinePlane X) (B : AffineBase X) :
    line B.o B.w ≠ B.vertLine hAP (B.eDiag hAP).1 := by
  intro heq
  have ho : B.o ∈ B.vertLine hAP (B.eDiag hAP).1 := heq ▸ refl_left B.o B.w
  have hcx : B.coordX hAP B.o = B.eDiag hAP := by
    rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at ho
    exact ho
  have ho_eq : B.coordX hAP B.o = B.oDiag hAP :=
    congrArg Prod.fst (B.coordChart_o hAP)
  exact B.oDiag_ne_eDiag hAP (ho_eq.symm.trans hcx)

private lemma fromCoord_o_mem_vertAxis (hAP : IsAffinePlane X) (B : AffineBase X)
    (y : B.diag hAP) : (B.coordChart hAP).symm (B.oDiag hAP, y) ∈ line B.o B.w := by
  have hspec := B.fromCoord_spec hAP (B.oDiag hAP, y)
  have hv : B.vertLine hAP (B.oDiag hAP).1 = line B.o B.w :=
    parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
  exact hv ▸ hspec.1

private lemma fromCoord_e_mem_vertLine_e (hAP : IsAffinePlane X) (B : AffineBase X)
    (y : B.diag hAP) :
    (B.coordChart hAP).symm (B.eDiag hAP, y) ∈ B.vertLine hAP (B.eDiag hAP).1 :=
  (B.fromCoord_spec hAP (B.eDiag hAP, y)).1

private lemma line_fromCoord_o_e_eq_horizLine (hAP : IsAffinePlane X) (B : AffineBase X)
    (y : B.diag hAP) :
    line ((B.coordChart hAP).symm (B.oDiag hAP, y))
      ((B.coordChart hAP).symm (B.eDiag hAP, y)) = B.horizLine hAP y.1 := by
  have hne : (B.coordChart hAP).symm (B.oDiag hAP, y) ≠
      (B.coordChart hAP).symm (B.eDiag hAP, y) := by
    intro h
    have := (B.coordChart hAP).symm.injective h
    exact B.oDiag_ne_eDiag hAP (congrArg Prod.fst this)
  exact (B.horizLine_spec hAP y.1).1.line_eq
    (B.fromCoord_spec hAP (B.oDiag hAP, y)).2
    (B.fromCoord_spec hAP (B.eDiag hAP, y)).2 hne

private lemma isParallel_horiz_fromCoord (hAP : IsAffinePlane X) (B : AffineBase X)
    (y₁ y₂ : B.diag hAP) :
    IsParallel
      (line ((B.coordChart hAP).symm (B.oDiag hAP, y₁))
        ((B.coordChart hAP).symm (B.eDiag hAP, y₁)))
      (line ((B.coordChart hAP).symm (B.oDiag hAP, y₂))
        ((B.coordChart hAP).symm (B.eDiag hAP, y₂))) := by
  rw [line_fromCoord_o_e_eq_horizLine, line_fromCoord_o_e_eq_horizLine]
  exact hAP.isParallel_trans (B.horizLine_spec hAP y₁.1).1 B.isLine_horizAxis
    (B.horizLine_spec hAP y₂.1).1 (B.horizLine_spec hAP y₁.1).2.2
    (isParallel_symm (B.horizLine_spec hAP y₂.1).2.2)

/-- **Theorem 37.1.2.** An affine space `X` is invertible-puls if and only if for every
ternar of `X` (i.e. every affine base in every plane of `X`), its puls loop is invertible. -/
theorem isInvertiblePuls_iff_forall_ternar_isInvertible (hAffSp : IsAffineSpace X) :
    IsInvertiblePuls X ↔
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsInvertibleOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls
        (B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hInv P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hInvP : IsInvertiblePuls P := hInv.subliner_of_isFlat hP.1
    refine ((puls_isInvertible_tfae hAP B).out 3 1).mp ?_
    intro x y hpar
    let L := line B.o B.w
    let L' := B.vertLine hAP (B.eDiag hAP).1
    have hL : IsLine L := B.isLine_vertAxis
    have hL' : IsLine L' := (B.vertLine_spec hAP (B.eDiag hAP).1).1
    have hne : L ≠ L' := vertAxis_ne_vertLine_e hAP B
    have hLL' : IsParallel L L' := isParallel_symm (B.vertLine_spec hAP (B.eDiag hAP).1).2.2
    have hres := hInvP L L' hL hL' hne hLL'
      ((B.coordChart hAP).symm (B.oDiag hAP, y))
      ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
      ((B.coordChart hAP).symm (B.oDiag hAP, x))
      ((B.coordChart hAP).symm (B.eDiag hAP, y))
      ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))
      ((B.coordChart hAP).symm (B.eDiag hAP, x))
      (fromCoord_o_mem_vertAxis hAP B y)
      (fromCoord_o_mem_vertAxis hAP B (B.oDiag hAP))
      (fromCoord_o_mem_vertAxis hAP B x)
      (fromCoord_e_mem_vertLine_e hAP B y)
      (fromCoord_e_mem_vertLine_e hAP B (B.oDiag hAP))
      (fromCoord_e_mem_vertLine_e hAP B x)
      (isParallel_horiz_fromCoord hAP B y (B.oDiag hAP))
      (isParallel_horiz_fromCoord hAP B (B.oDiag hAP) x)
      (isParallel_symm hpar)
    rwa [line_comm ((B.coordChart hAP).symm (B.eDiag hAP, y)),
      line_comm ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))] at hres
  · intro hall L L' hL hL' hne hLL' a b c a' b' c' ha hb hc ha' hb' hc' haa' hbb' hab'
    have hdisj : L ∩ L' = ∅ := by
      by_contra hne_inter
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hL') (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp hLL')
    have hnot_mem : ∀ {p : X}, p ∈ L → p ∉ L' := fun hp hp' =>
      not_mem_of_inter_eq_empty hdisj hp hp'
    by_cases hab : a = b
    · subst hab
      have hbb'_eq_bc' : line a b' = line a c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line a c')
          ⟨a, refl_left a b', refl_left a c'⟩).mp hab'
      have hne_b' : a ≠ b' := fun h => hnot_mem ha (h ▸ hb')
      have hne_L' : line a b' ≠ L' := fun h => hnot_mem ha (h ▸ refl_left a b')
      have hb'c' : b' = c' := by
        by_contra hbc'
        have heq : line b' c' = L' := hL'.line_eq hb' hc' hbc'
        have heq2 : line b' c' = line a b' :=
          line_eq_of_mem (refl_right a b') (hbb'_eq_bc' ▸ refl_right a c') hbc'
        exact hne_L' (heq2.symm.trans heq)
      have haa'_eq_ab' : line a a' = line a b' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a a') (isFlat_line a b')
          ⟨a, refl_left a a', refl_left a b'⟩).mp haa'
      have ha'b' : a' = b' := by
        by_contra hab'ne
        have heq : line a' b' = L' := hL'.line_eq ha' hb' hab'ne
        have heq2 : line a' b' = line a b' :=
          line_eq_of_mem (haa'_eq_ab' ▸ refl_right a a') (refl_right a b') hab'ne
        exact hne_L' (heq2.symm.trans heq)
      have hbb'_eq_cc' : line a b' = line c c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line c c')
          ⟨b', refl_right a b', hb'c' ▸ refl_right c c'⟩).mp hbb'
      have hac : a = c := by
        by_contra hac_ne
        have heq : line a c = L := hL.line_eq ha hc hac_ne
        have heq2 : line a c = line a b' :=
          line_eq_of_mem (refl_left a b') (hbb'_eq_cc' ▸ refl_left c c') hac_ne
        exact hnot_mem (heq ▸ heq2.symm ▸ refl_right a b') hb'
      subst ha'b'; subst hac
      exact isParallel_refl _
    · let P : Set X := flatHull (L ∪ L')
      have hP : IsPlane P := by
        have hP_eq : P = flatHull (insert b' L) := by
          have hb'L : b' ∉ L := fun h => hnot_mem h hb'
          have hsub1 : L ∪ L' ⊆ flatHull (insert b' L) := by
            refine Set.union_subset (fun x hx => subset_flatHull _ (Set.mem_insert_of_mem b' hx)) ?_
            exact hLL'.2 b' hb'
          have hsub2 : insert b' L ⊆ flatHull (L ∪ L') :=
            Set.insert_subset (subset_flatHull _ (Or.inr hb'))
              (fun x hx => subset_flatHull _ (Or.inl hx))
          exact Set.Subset.antisymm
            (flatHull_minimal (isFlat_flatHull _) hsub1)
            (flatHull_minimal (isFlat_flatHull _) hsub2)
        rw [hP_eq]
        exact isPlane_flatHull_insert hL (fun h => hnot_mem h hb')
      let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have memP_L : ∀ {x : X}, x ∈ L → x ∈ P := fun hx => subset_flatHull _ (Or.inl hx)
      have memP_L' : ∀ {x : X}, x ∈ L' → x ∈ P := fun hx => subset_flatHull _ (Or.inr hx)
      let pa : P := ⟨a, memP_L ha⟩
      let pb : P := ⟨b, memP_L hb⟩
      let pc : P := ⟨c, memP_L hc⟩
      let pa' : P := ⟨a', memP_L' ha'⟩
      let pb' : P := ⟨b', memP_L' hb'⟩
      let pc' : P := ⟨c', memP_L' hc'⟩
      have htri : IsTriangle pb' pb pa := by
        have hne_ba : pb ≠ pa := fun h => hab (congrArg Subtype.val h).symm
        have hnot_b' : pb' ∉ (line pb pa : Set P) := by
          intro hmem
          have hmemX : b' ∈ line b a := by
            rw [← val_image_line_of_isFlat hP.1 pb pa]
            exact ⟨pb', hmem, rfl⟩
          rw [hL.line_eq hb ha (Ne.symm hab)] at hmemX
          exact hnot_mem hmemX hb'
        have hline_ba : IsLine (line pb pa : Set P) := ⟨pb, pa, hne_ba, rfl⟩
        have hpl := isPlane_flatHull_insert hline_ba hnot_b'
        have hset : ({pb', pb, pa} : Set P) = insert pb' ({pb, pa} : Set P) := rfl
        unfold IsTriangle
        rw [← rank_flatHull, ← flatHull_insert_flatHull ({pb, pa} : Set P) pb',
          flatHull_pair pb pa]
        exact hpl.2
      let B : AffineBase P := ⟨pb', pb, pa, htri⟩
      have hinvB := hall P hP B
      have hpara_a' : IsParallelogram B.u B.o B.w pa' := by
        have h1 : IsParallel (line pb' pb : Set P) (line pa pa' : Set P) := by
          rw [isParallel_subliner_iff hP.1, line_comm b' b]
          exact isParallel_symm haa'
        have hne1 : (line pb' pb : Set P) ≠ line pa pa' := by
          intro heq
          have ha_in : pa ∈ (line pb' pb : Set P) := heq ▸ refl_left pa pa'
          have ha_inX : a ∈ line b' b := by
            rw [← val_image_line_of_isFlat hP.1 pb' pb]
            exact ⟨pa, ha_in, rfl⟩
          have hb_ne_b' : b ≠ b' := fun h => hnot_mem hb (h ▸ hb')
          have heqL : line b a = line b b' :=
            line_eq_of_mem (refl_left b b') (line_comm b' b ▸ ha_inX) (Ne.symm hab)
          rw [hL.line_eq hb ha (Ne.symm hab)] at heqL
          exact hnot_mem (heqL ▸ refl_right b b') hb'
        have ha'b'_ne : a' ≠ b' := by
          intro heq
          have h1X : IsParallel (line a b') (line b b') := heq ▸ haa'
          have heqL : line a b' = line b b' :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line b b')
              ⟨b', refl_right a b', refl_right b b'⟩).mp h1X
          have ha_in : a ∈ line b b' := heqL ▸ refl_left a b'
          have hb_ne_b' : b ≠ b' := fun h => hnot_mem hb (h ▸ hb')
          have hL_eq : line b a = line b b' :=
            line_eq_of_mem (refl_left b b') ha_in (Ne.symm hab)
          rw [hL.line_eq hb ha (Ne.symm hab)] at hL_eq
          exact hnot_mem (hL_eq ▸ refl_right b b') hb'
        have h2 : IsParallel (line pb pa : Set P) (line pb' pa' : Set P) := by
          rw [isParallel_subliner_iff hP.1, hL.line_eq hb ha (Ne.symm hab),
            hL'.line_eq hb' ha' (Ne.symm ha'b'_ne)]
          exact hLL'
        have hne2 : (line pb pa : Set P) ≠ line pb' pa' := by
          intro heq
          have hb'_in : pb' ∈ (line pb pa : Set P) := heq ▸ refl_left pb' pa'
          have hb'_inX : b' ∈ line b a := by
            rw [← val_image_line_of_isFlat hP.1 pb pa]
            exact ⟨pb', hb'_in, rfl⟩
          rw [hL.line_eq hb ha (Ne.symm hab)] at hb'_inX
          exact hnot_mem hb'_inX hb'
        exact ⟨h1, hne1, h2, hne2⟩
      have hdiunit : B.diunit hAP = pa' :=
        ((B.existsUnique_diunit hAP).unique (B.isParallelogram_diunit hAP) hpara_a')
      let x : B.diag hAP := B.coordY hAP pc
      have hcx_c : B.coordX hAP pc = B.oDiag hAP := by
        have hc_in : pc ∈ (line B.o B.w : Set P) := by
          have : c ∈ line b a := (hL.line_eq hb ha (Ne.symm hab)).symm ▸ hc
          rw [← val_image_line_of_isFlat hP.1 pb pa] at this
          rcases this with ⟨q, hq, hqval⟩
          have hq_eq : q = pc := Subtype.ext hqval
          exact hq_eq ▸ hq
        have hmem := B.coordChart_image_vertAxis hAP
        have : B.coordChart hAP pc ∈ B.coordChart hAP '' line B.o B.w := ⟨pc, hc_in, rfl⟩
        rw [hmem] at this
        exact this
      have hpc_eq : pc = (B.coordChart hAP).symm (B.oDiag hAP, x) := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hcx_c rfl
      have hcx_c' : B.coordX hAP pc' = B.eDiag hAP := by
        have hve : B.vertLine hAP (B.eDiag hAP).1 = line pb' pa' := by
          have ha'_ne_b' : pb' ≠ pa' := by
            intro h
            have heq : b' = a' := congrArg Subtype.val h
            have h1X : IsParallel (line a b') (line b b') := heq ▸ haa'
            have heqL : line a b' = line b b' :=
              (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line b b')
                ⟨b', refl_right a b', refl_right b b'⟩).mp h1X
            have hb_ne_b' : b ≠ b' := fun h => hnot_mem hb (h ▸ hb')
            have hL_eq : line b a = line b b' :=
              line_eq_of_mem (refl_left b b') (heqL ▸ refl_left a b') (Ne.symm hab)
            rw [hL.line_eq hb ha (Ne.symm hab)] at hL_eq
            exact hnot_mem (hL_eq ▸ refl_right b b') hb'
          have hpar_ve : IsParallel (line pb' pa' : Set P) (line B.o B.w : Set P) :=
            isParallel_symm hpara_a'.2.2.1
          exact (parallelThrough_unique hAP B.isLine_vertAxis
            ⟨pb', pa', ha'_ne_b', rfl⟩ (hdiunit ▸ refl_right pb' pa') hpar_ve).symm
        have hc'_in : pc' ∈ B.vertLine hAP (B.eDiag hAP).1 := by
          rw [hve]
          have ha'_ne_b' : b' ≠ a' := by
            intro h
            have h1X : IsParallel (line a b') (line b b') := h ▸ haa'
            have heqL : line a b' = line b b' :=
              (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line b b')
                ⟨b', refl_right a b', refl_right b b'⟩).mp h1X
            have hb_ne_b' : b ≠ b' := fun h => hnot_mem hb (h ▸ hb')
            have hL_eq : line b a = line b b' :=
              line_eq_of_mem (refl_left b b') (heqL ▸ refl_left a b') (Ne.symm hab)
            rw [hL.line_eq hb ha (Ne.symm hab)] at hL_eq
            exact hnot_mem (hL_eq ▸ refl_right b b') hb'
          have : c' ∈ line b' a' := (hL'.line_eq hb' ha' ha'_ne_b').symm ▸ hc'
          rw [← val_image_line_of_isFlat hP.1 pb' pa'] at this
          rcases this with ⟨q, hq, hqval⟩
          have hq_eq : q = pc' := Subtype.ext hqval
          exact hq_eq ▸ hq
        rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hc'_in
        exact hc'_in
      have hcy_c' : B.coordY hAP pc' = x := by
        have hcc'_ne : pc ≠ pc' := fun h => by
          have heq : c = c' := congrArg Subtype.val h
          exact hnot_mem hc (heq ▸ hc')
        have hpar_cc' : IsParallel (line pc pc' : Set P) (line B.o B.u : Set P) := by
          rw [isParallel_subliner_iff hP.1]
          exact isParallel_symm hbb'
        have heq_hc : line pc pc' = B.horizLine hAP pc :=
          parallelThrough_unique hAP B.isLine_horizAxis ⟨pc, pc', hcc'_ne, rfl⟩
            (refl_left pc pc') hpar_cc'
        have hc'_in : pc' ∈ B.horizLine hAP pc := heq_hc ▸ refl_right pc pc'
        have heq_h : B.horizLine hAP pc' = B.horizLine hAP pc :=
          B.horizLine_eq_of_mem hAP hc'_in
        have : x.1 ∈ B.horizLine hAP pc' := heq_h ▸ B.coordY_mem_horizLine hAP pc
        exact (B.coordY_eq_iff hAP pc' x).mpr this
      have hpc'_eq : pc' = (B.coordChart hAP).symm (B.eDiag hAP, x) := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext hcx_c' hcy_c'
      have hpb_eq : pb = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply]
        exact B.coordChart_o hAP
      have hpa_eq : pa = (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply]
        exact B.coordChart_w hAP
      have hpb'_eq : pb' = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply]
        exact B.coordChart_u hAP
      have hpa'_eq : pa' = (B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP) := by
        apply (B.coordChart hAP).injective
        rw [Equiv.apply_symm_apply]
        have := B.coordChart_diag hAP (B.eDiag hAP)
        simpa [AffineBase.eDiag, hdiunit] using this
      have hhyp : IsParallel
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, x)))
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) := by
        rw [← hpb_eq, ← hpc'_eq, ← hpa_eq, ← hpb'_eq, isParallel_subliner_iff hP.1]
        exact isParallel_symm hab'
      have hinv3 := ((puls_isInvertible_tfae hAP B).out 1 3).mp hinvB
      have hconc : IsParallel
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP)))
          (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
            ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) :=
        hinv3 x (B.eDiag hAP) hhyp
      rw [← hpb_eq, ← hpa'_eq, ← hpc_eq, ← hpb'_eq, line_comm pb pa', line_comm pc pb'] at hconc
      exact (isParallel_subliner_iff hP.1 pa' pb pb' pc).mp hconc

private def natPowSeq {R : Type u} (op : R → R → R) (o x : R) : ℕ → R
  | 0 => o
  | n + 1 => op x (natPowSeq op o x n)

/-- Auxiliary integer power sequence for Theorem 37.1.3. -/
private def intPowSeq {R : Type u} (op : R → R → R) (o x xinv : R) : ℤ → R
  | Int.ofNat n => natPowSeq op o x n
  | Int.negSucc n => natPowSeq op xinv xinv n

private lemma intPowSeq_zero {R : Type u} (op : R → R → R) (o x xinv : R) :
    intPowSeq op o x xinv 0 = o := rfl

private lemma intPowSeq_one {R : Type u} {op : R → R → R} {o : R}
    (hU : IsUnitalOp op o) (x xinv : R) :
    intPowSeq op o x xinv 1 = x := by
  change op x o = x
  exact (hU x).1

private lemma intPowSeq_neg_one {R : Type u} (op : R → R → R) (o x xinv : R) :
    intPowSeq op o x xinv (-1) = xinv := rfl

private lemma intPowSeq_succ_nat {R : Type u} (op : R → R → R) (o x xinv : R) (n : ℕ) :
    intPowSeq op o x xinv ((n + 1 : ℕ) : ℤ) = op x (intPowSeq op o x xinv (n : ℤ)) := rfl

private lemma intPowSeq_neg_succ_nat {R : Type u} {op : R → R → R} {o : R}
    (hU : IsUnitalOp op o) (x xinv : R) (n : ℕ) :
    intPowSeq op o x xinv (-((n + 1 : ℕ) : ℤ)) =
      op xinv (intPowSeq op o x xinv (-(n : ℤ))) := by
  cases n with
  | zero =>
    change xinv = op xinv o
    exact (hU xinv).1.symm
  | succ k => rfl

/-- **Theorem 37.1.3.** An affine space `X` is invertible-puls if and only if for every
ternar of `X`, its puls loop is power-associative (`IsIntAssocOp`). -/
theorem isInvertiblePuls_iff_forall_ternar_isIntAssoc (hAffSp : IsAffineSpace X) :
    IsInvertiblePuls X ↔
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsIntAssocOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls := by
  constructor
  · intro hInv P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let op := (B.toTernar hAP).puls
    let o := B.oDiag hAP
    let e := B.eDiag hAP
    have hLoop : IsLoopOp op o := by
      have hL := (B.toTernar hAP).operations_properties.2.1
      refine ⟨fun x => ⟨(hL.1 x).2, (hL.1 x).1⟩, fun a b => ⟨hL.2.2 a b, hL.2.1 a b⟩⟩
    have hU : IsUnitalOp op o := hLoop.1
    have hInvP : IsInvertiblePuls P := hInv.subliner_of_isFlat hP.1
    have hInvOp : IsInvertibleOp op o :=
      (isInvertiblePuls_iff_forall_ternar_isInvertible hAffSp).mp hInv P hP B
    intro x
    by_cases hxo : x = o
    · refine ⟨fun _ => o, hxo.symm, fun _ _ => (hU o).1⟩
    · rcases hInvOp x with ⟨xinv, hxxinv, hxinvx⟩
      let p : ℤ → B.diag hAP := intPowSeq op o x xinv
      let pt : B.diag hAP → B.diag hAP → P := fun a b => (B.coordChart hAP).symm (a, b)
      let L := line B.o B.w
      let L' := B.vertLine hAP e.1
      have hL : IsLine L := B.isLine_vertAxis
      have hL' : IsLine L' := (B.vertLine_spec hAP e.1).1
      have hneLL' : L ≠ L' := vertAxis_ne_vertLine_e hAP B
      have hLL' : IsParallel L L' := isParallel_symm (B.vertLine_spec hAP e.1).2.2
      have hpt_ne : ∀ a b : B.diag hAP, pt o a ≠ pt e b := fun a b h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
      have hisLine_oe : ∀ a b : B.diag hAP, IsLine (line (pt o a) (pt e b)) := fun a b =>
        ⟨pt o a, pt e b, hpt_ne a b, rfl⟩
      -- Claim 37.1.4
      have hclaim4 : ∀ m : ℤ,
          IsParallel (line (pt o (p m)) (pt e (p (m - 1)))) (line (pt o o) (pt e xinv)) := by
        intro m
        rcases le_or_gt m 0 with hm | hm
        · obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
          have hk : m = -(k : ℤ) := by omega
          have hstep : p (m - 1) = op xinv (p m) := by
            have hm1 : m - 1 = -((k + 1 : ℕ) : ℤ) := by omega
            rw [hm1, hk]
            exact intPowSeq_neg_succ_nat hU x xinv k
          exact isParallel_symm ((puls_eq_iff_isParallel hAP B xinv (p m) (p (m - 1))).mp
            hstep.symm)
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hm)
          induction k with
          | zero => omega
          | succ k ih =>
            cases k with
            | zero =>
              have hp1 : p 1 = x := intPowSeq_one hU x xinv
              have hp0 : p 0 = o := intPowSeq_zero op o x xinv
              have hpar := (puls_eq_iff_isParallel hAP B xinv x o).mp hxinvx
              simpa [hp1, hp0] using isParallel_symm hpar
            | succ k =>
              have hih := ih (by omega)
              have hm1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by omega
              have hm2 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
              have hs1 : IsParallel (line (pt o o) (pt e x))
                  (line (pt o (p (k + 1 : ℕ))) (pt e (p (k + 2 : ℕ)))) :=
                (puls_eq_iff_isParallel hAP B x (p (k + 1 : ℕ)) (p (k + 2 : ℕ))).mp
                  (intPowSeq_succ_nat op o x xinv (k + 1)).symm
              have hs2 : IsParallel (line (pt o o) (pt e x))
                  (line (pt o (p (k : ℕ))) (pt e (p (k + 1 : ℕ)))) :=
                (puls_eq_iff_isParallel hAP B x (p (k : ℕ)) (p (k + 1 : ℕ))).mp
                  (intPowSeq_succ_nat op o x xinv k).symm
              have hab' : IsParallel
                  (line (pt o (p (k : ℕ))) (pt e (p (k + 1 : ℕ))))
                  (line (pt o (p (k + 1 : ℕ))) (pt e (p (k + 2 : ℕ)))) :=
                hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
                  (isParallel_symm hs2) hs1
              have hres := hInvP L L' hL hL' hneLL' hLL'
                (pt o (p (k : ℕ))) (pt o (p (k + 1 : ℕ))) (pt o (p (k + 2 : ℕ)))
                (pt e (p (k : ℕ))) (pt e (p (k + 1 : ℕ))) (pt e (p (k + 2 : ℕ)))
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (isParallel_horiz_fromCoord hAP B _ _)
                (isParallel_horiz_fromCoord hAP B _ _)
                hab'
              rw [line_comm (pt e (p (k : ℕ))), line_comm (pt e (p (k + 1 : ℕ)))] at hres
              rw [hm1]
              rw [hm2] at hih
              exact hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
                (isParallel_symm hres) hih
      -- Claim 37.1.5
      have hclaim5 : ∀ m : ℤ,
          IsParallel (line (pt o (p m)) (pt e (p (m + 1)))) (line (pt o o) (pt e x)) := by
        intro m
        rcases le_or_gt 0 m with hm | hm
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
          have hstep : p ((k : ℤ) + 1) = op x (p (k : ℤ)) :=
            intPowSeq_succ_nat op o x xinv k
          exact isParallel_symm ((puls_eq_iff_isParallel hAP B x (p k) (p ((k : ℤ) + 1))).mp
            hstep.symm)
        · obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
          have hk : m = -(k : ℤ) := by omega
          rw [hk]
          cases k with
          | zero => omega
          | succ k =>
            clear hk' hk hm
            induction k with
            | zero =>
              have hpm1 : p (-1) = xinv := intPowSeq_neg_one op o x xinv
              have hp0 : p 0 = o := intPowSeq_zero op o x xinv
              have hpar := (puls_eq_iff_isParallel hAP B x xinv o).mp hxxinv
              simpa [hpm1, hp0] using isParallel_symm hpar
            | succ k hih =>
              have hs1 : IsParallel (line (pt o o) (pt e xinv))
                  (line (pt o (p (-((k + 1 : ℕ) : ℤ)))) (pt e (p (-((k + 2 : ℕ) : ℤ))))) :=
                (puls_eq_iff_isParallel hAP B xinv _ _).mp
                  (intPowSeq_neg_succ_nat hU x xinv (k + 1)).symm
              have hs2 : IsParallel (line (pt o o) (pt e xinv))
                  (line (pt o (p (-(k : ℤ)))) (pt e (p (-((k + 1 : ℕ) : ℤ))))) :=
                (puls_eq_iff_isParallel hAP B xinv _ _).mp
                  (intPowSeq_neg_succ_nat hU x xinv k).symm
              have hab' : IsParallel
                  (line (pt o (p (-(k : ℤ)))) (pt e (p (-((k + 1 : ℕ) : ℤ)))))
                  (line (pt o (p (-((k + 1 : ℕ) : ℤ)))) (pt e (p (-((k + 2 : ℕ) : ℤ))))) :=
                hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
                  (isParallel_symm hs2) hs1
              have hres := hInvP L L' hL hL' hneLL' hLL'
                (pt o (p (-(k : ℤ)))) (pt o (p (-((k + 1 : ℕ) : ℤ))))
                (pt o (p (-((k + 2 : ℕ) : ℤ))))
                (pt e (p (-(k : ℤ)))) (pt e (p (-((k + 1 : ℕ) : ℤ))))
                (pt e (p (-((k + 2 : ℕ) : ℤ))))
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (isParallel_horiz_fromCoord hAP B _ _)
                (isParallel_horiz_fromCoord hAP B _ _)
                hab'
              rw [line_comm (pt e (p (-(k : ℤ)))),
                line_comm (pt e (p (-((k + 1 : ℕ) : ℤ))))] at hres
              have heq1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by omega
              have heq2 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
              rw [heq1]
              rw [heq2] at hih
              exact hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
                (isParallel_symm hres) hih
      -- Claim 37.1.6
      have hclaim6 : ∀ n : ℕ, ∀ m : ℤ,
          IsParallel (line (pt o (p (m - 1))) (pt e (p (m - 1 + n))))
            (line (pt o (p m)) (pt e (p (m + n)))) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro m
          cases n with
          | zero =>
            simpa using isParallel_horiz_fromCoord hAP B (p (m - 1)) (p m)
          | succ n =>
            cases n with
            | zero =>
              have h1 := hclaim5 (m - 1)
              have h2 := hclaim5 m
              simpa using hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
                h1 (isParallel_symm h2)
            | succ k =>
              have h_n1 := ih (k + 1) (by omega)
              have h_n0 := ih k (by omega)
              have haa' : IsParallel
                  (line (pt e (p (m - 1 + (k + 1 : ℕ)))) (pt o (p (m - 1))))
                  (line (pt e (p (m + (k + 1 : ℕ)))) (pt o (p m))) := by
                rw [line_comm, line_comm (pt e (p (m + (k + 1 : ℕ))))]
                exact h_n1 m
              have hbb' : IsParallel
                  (line (pt e (p (m + (k + 1 : ℕ)))) (pt o (p m)))
                  (line (pt e (p (m + 1 + (k + 1 : ℕ)))) (pt o (p (m + 1)))) := by
                rw [line_comm, line_comm (pt e (p (m + 1 + (k + 1 : ℕ))))]
                have := h_n1 (m + 1)
                simpa [add_sub_cancel_right] using this
              have hab' : IsParallel
                  (line (pt e (p (m - 1 + (k + 1 : ℕ)))) (pt o (p m)))
                  (line (pt e (p (m + (k + 1 : ℕ)))) (pt o (p (m + 1)))) := by
                rw [line_comm, line_comm (pt e (p (m + (k + 1 : ℕ))))]
                have := h_n0 (m + 1)
                have heq1 : m - 1 + ((k + 1 : ℕ) : ℤ) = m + (k : ℤ) := by omega
                have heq2 : m + ((k + 1 : ℕ) : ℤ) = m + 1 + (k : ℤ) := by omega
                rw [heq1, heq2]
                simpa [add_sub_cancel_right] using this
              have hres := hInvP L' L hL' hL hneLL'.symm (isParallel_symm hLL')
                (pt e (p (m - 1 + (k + 1 : ℕ)))) (pt e (p (m + (k + 1 : ℕ))))
                (pt e (p (m + 1 + (k + 1 : ℕ))))
                (pt o (p (m - 1))) (pt o (p m)) (pt o (p (m + 1)))
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                haa' hbb' hab'
              have heq1 : m - 1 + ((k + 2 : ℕ) : ℤ) = m + ((k + 1 : ℕ) : ℤ) := by omega
              have heq2 : m + ((k + 2 : ℕ) : ℤ) = m + 1 + ((k + 1 : ℕ) : ℤ) := by omega
              rw [heq1, heq2]
              exact hres
      -- Claim 37.1.7
      have hclaim7 : ∀ n : ℕ, ∀ m : ℤ,
          IsParallel (line (pt o (p m)) (pt e (p (m - n))))
            (line (pt o (p (m + 1))) (pt e (p (m + 1 - n)))) := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro m
          cases n with
          | zero =>
            simpa using isParallel_horiz_fromCoord hAP B (p m) (p (m + 1))
          | succ n =>
            cases n with
            | zero =>
              have h1 := hclaim4 m
              have h2 := hclaim4 (m + 1)
              simpa using hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
                h1 (isParallel_symm h2)
            | succ k =>
              have h_n1 := ih (k + 1) (by omega)
              have h_n0 := ih k (by omega)
              have haa' := h_n1 (m - 1)
              have hbb' := h_n1 m
              have hab' : IsParallel
                  (line (pt o (p (m - 1))) (pt e (p (m - (k + 1 : ℕ)))))
                  (line (pt o (p m)) (pt e (p (m + 1 - (k + 1 : ℕ))))) := by
                have := h_n0 (m - 1)
                have heq1 : m - 1 - (k : ℤ) = m - ((k + 1 : ℕ) : ℤ) := by omega
                have heq2 : m - 1 + 1 - (k : ℤ) = m + 1 - ((k + 1 : ℕ) : ℤ) := by omega
                rw [← heq1, ← heq2]
                simpa [sub_add_cancel] using this
              have hres := hInvP L L' hL hL' hneLL' hLL'
                (pt o (p (m - 1))) (pt o (p m)) (pt o (p (m + 1)))
                (pt e (p (m - 1 - (k + 1 : ℕ)))) (pt e (p (m - (k + 1 : ℕ))))
                (pt e (p (m + 1 - (k + 1 : ℕ))))
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_o_mem_vertAxis hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (fromCoord_e_mem_vertLine_e hAP B _)
                (by simpa [sub_add_cancel] using haa') hbb' hab'
              rw [line_comm (pt e (p (m - 1 - (k + 1 : ℕ)))),
                line_comm (pt e (p (m - (k + 1 : ℕ))))] at hres
              have heq1 : m - ((k + 2 : ℕ) : ℤ) = m - 1 - ((k + 1 : ℕ) : ℤ) := by omega
              have heq2 : m + 1 - ((k + 2 : ℕ) : ℤ) = m - ((k + 1 : ℕ) : ℤ) := by omega
              rw [heq1, heq2]
              exact hres
      -- Combine Claims 37.1.6 and 37.1.7 to shift `m` to `0`
      have hstep_all : ∀ n m : ℤ,
          IsParallel (line (pt o (p m)) (pt e (p (n + m))))
            (line (pt o (p (m + 1))) (pt e (p (n + (m + 1))))) := by
        intro n m
        rcases le_or_gt 0 n with hn | hn
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
          have := hclaim6 k (m + 1)
          have heq1 : (k : ℤ) + m = m + 1 - 1 + (k : ℤ) := by omega
          have heq2 : (k : ℤ) + (m + 1) = m + 1 + (k : ℤ) := by omega
          rw [heq1, heq2]
          simpa [add_sub_cancel_right] using this
        · obtain ⟨k, hk⟩ := Int.exists_eq_neg_ofNat (Int.le_of_lt hn)
          rw [hk]
          have := hclaim7 k m
          have heq1 : -(k : ℤ) + m = m - (k : ℤ) := by omega
          have heq2 : -(k : ℤ) + (m + 1) = m + 1 - (k : ℤ) := by omega
          rw [heq1, heq2]
          exact this
      have hpar_all : ∀ n m : ℤ,
          IsParallel (line (pt o o) (pt e (p n)))
            (line (pt o (p m)) (pt e (p (n + m)))) := by
        intro n m
        rcases le_or_gt 0 m with hm | hm
        · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
          clear hm
          induction k with
          | zero =>
            simpa [p, intPowSeq_zero] using isParallel_refl (line (pt o o) (pt e (p n)))
          | succ k ih =>
            exact hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
              ih (hstep_all n (k : ℤ))
        · obtain ⟨k, hk'⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
          have hk : m = -(k : ℤ) := by omega
          rw [hk]
          clear hk' hk hm
          induction k with
          | zero =>
            simpa [p, intPowSeq_zero] using isParallel_refl (line (pt o o) (pt e (p n)))
          | succ k ih =>
            have hst := hstep_all n (-((k + 1 : ℕ) : ℤ))
            have heq : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by omega
            rw [heq] at hst
            exact hAP.isParallel_trans (hisLine_oe _ _) (hisLine_oe _ _) (hisLine_oe _ _)
              ih (isParallel_symm hst)
      refine ⟨p, intPowSeq_one hU x xinv, fun n m => ?_⟩
      exact (puls_eq_iff_isParallel hAP B (p n) (p m) (p (n + m))).mpr (hpar_all n m)
  · intro hall
    rw [isInvertiblePuls_iff_forall_ternar_isInvertible hAffSp]
    intro P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let op := (B.toTernar hAP).puls
    let o := B.oDiag hAP
    have hLoop : IsLoopOp op o := by
      have hL := (B.toTernar hAP).operations_properties.2.1
      refine ⟨fun x => ⟨(hL.1 x).2, (hL.1 x).1⟩, fun a b => ⟨hL.2.2 a b, hL.2.1 a b⟩⟩
    intro x
    rcases hall P hP B x with ⟨p, hp1, hpm⟩
    have hp0 : p 0 = o := intPower_zero_eq_e hLoop hpm
    refine ⟨p (-1), ?_, ?_⟩
    · rw [← hp1, hpm 1 (-1)]; simpa using hp0
    · rw [← hp1, hpm (-1) 1]; simpa using hp0

end Liner
