import LeanGeom.Liner.PulsAffine.Invertible
import LeanGeom.Liner.Loops.Bol
import LeanGeom.Liner.Loops.Moufang

/-!
# Inversive-Puls Affine Spaces (Chapter 37, §37.2)

Formalization of Definitions 37.2.1, 37.2.5, 37.2.7, Theorems 37.2.2, 37.2.6, 37.2.8,
and Corollary 37.2.3.
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 37.2.1.** An affine space `X` is *left-inversive-puls* if for all distinct
parallel lines `L, L'` in `X` and points `a, b, α, β ∈ L` and `a', b', α', β' ∈ L'`,
`line a a' ∥ line b b' ∥ line α α' ∥ line β β'` and `line a b' ∥ line α β'` imply
`line a' b ∥ line α' β`. -/
def IsLeftInversivePuls (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →
  ∀ (a b α β a' b' α' β' : X),
  a ∈ L → b ∈ L → α ∈ L → β ∈ L → a' ∈ L' → b' ∈ L' → α' ∈ L' → β' ∈ L' →
  IsParallel (line a a') (line b b') → IsParallel (line b b') (line α α') →
  IsParallel (line α α') (line β β') → IsParallel (line a b') (line α β') →
  IsParallel (line a' b) (line α' β)

/-- `IsLeftInversivePuls` passes to flat subliners. -/
lemma IsLeftInversivePuls.subliner_of_isFlat (hInv : IsLeftInversivePuls X)
    {F : Set X} (hF : IsFlat F) : IsLeftInversivePuls F := by
  intro L L' hL hL' hne hpar a b α β a' b' α' β'
    ha hb hα hβ ha' hb' hα' hβ' h1 h2 h3 h4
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
    a.1 b.1 α.1 β.1 a'.1 b'.1 α'.1 β'.1
    (mem_lift ha) (mem_lift hb) (mem_lift hα) (mem_lift hβ)
    (mem_lift ha') (mem_lift hb') (mem_lift hα') (mem_lift hβ')
    ((isParallel_subliner_iff hF a a' b b').mp h1)
    ((isParallel_subliner_iff hF b b' α α').mp h2)
    ((isParallel_subliner_iff hF α α' β β').mp h3)
    ((isParallel_subliner_iff hF a b' α β').mp h4)
  exact (isParallel_subliner_iff hF a' b α' β).mpr hres

private lemma vertAxis_ne_vertLine_e' (hAP : IsAffinePlane X) (B : AffineBase X) :
    line B.o B.w ≠ B.vertLine hAP (B.eDiag hAP).1 := by
  intro heq
  have ho : B.o ∈ B.vertLine hAP (B.eDiag hAP).1 := heq ▸ refl_left B.o B.w
  rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at ho
  exact B.oDiag_ne_eDiag hAP ((congrArg Prod.fst (B.coordChart_o hAP)).symm.trans ho)

private lemma fromCoord_o_mem_vertAxis' (hAP : IsAffinePlane X) (B : AffineBase X)
    (y : B.diag hAP) : (B.coordChart hAP).symm (B.oDiag hAP, y) ∈ line B.o B.w := by
  have hv : B.vertLine hAP (B.oDiag hAP).1 = line B.o B.w :=
    parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
  exact hv ▸ (B.fromCoord_spec hAP (B.oDiag hAP, y)).1

private lemma fromCoord_e_mem_vertLine_e' (hAP : IsAffinePlane X) (B : AffineBase X)
    (y : B.diag hAP) :
    (B.coordChart hAP).symm (B.eDiag hAP, y) ∈ B.vertLine hAP (B.eDiag hAP).1 :=
  (B.fromCoord_spec hAP (B.eDiag hAP, y)).1

private lemma isParallel_horiz_fromCoord' (hAP : IsAffinePlane X) (B : AffineBase X)
    (y₁ y₂ : B.diag hAP) :
    IsParallel
      (line ((B.coordChart hAP).symm (B.oDiag hAP, y₁))
        ((B.coordChart hAP).symm (B.eDiag hAP, y₁)))
      (line ((B.coordChart hAP).symm (B.oDiag hAP, y₂))
        ((B.coordChart hAP).symm (B.eDiag hAP, y₂))) := by
  have hline : ∀ y : B.diag hAP,
      line ((B.coordChart hAP).symm (B.oDiag hAP, y))
        ((B.coordChart hAP).symm (B.eDiag hAP, y)) = B.horizLine hAP y.1 := by
    intro y
    have hne : (B.coordChart hAP).symm (B.oDiag hAP, y) ≠
        (B.coordChart hAP).symm (B.eDiag hAP, y) := fun h =>
      B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
    exact (B.horizLine_spec hAP y.1).1.line_eq
      (B.fromCoord_spec hAP (B.oDiag hAP, y)).2
      (B.fromCoord_spec hAP (B.eDiag hAP, y)).2 hne
  rw [hline y₁, hline y₂]
  exact hAP.isParallel_trans (B.horizLine_spec hAP y₁.1).1 B.isLine_horizAxis
    (B.horizLine_spec hAP y₂.1).1 (B.horizLine_spec hAP y₁.1).2.2
    (isParallel_symm (B.horizLine_spec hAP y₂.1).2.2)

private lemma puls_isLoopOp (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsLoopOp (B.toTernar hAP).puls (B.oDiag hAP) := by
  have hL := (B.toTernar hAP).operations_properties.2.1
  exact ⟨fun x => ⟨(hL.1 x).2, (hL.1 x).1⟩, fun a b => ⟨hL.2.2 a b, hL.2.1 a b⟩⟩

/-- **Theorem 37.2.2.** For an affine space `X`, the following are equivalent:
1. `X` is left-inversive-puls;
2. for every ternar of `X`, its puls loop is left-inversive;
3. for every ternar of `X`, its puls loop is left-Bol. -/
theorem leftInversivePuls_tfae (hAffSp : IsAffineSpace X) : List.TFAE [
    IsLeftInversivePuls X,
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls,
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls] := by
  -- (1) → (3)
  have h13 : IsLeftInversivePuls X →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls := by
    intro hInv P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    let op := (B.toTernar hAP).puls
    let o := B.oDiag hAP
    let e := B.eDiag hAP
    let pt : B.diag hAP → B.diag hAP → P := fun u v => (B.coordChart hAP).symm (u, v)
    let L := line B.o B.w
    let L' := B.vertLine hAP e.1
    have hL : IsLine L := B.isLine_vertAxis
    have hL' : IsLine L' := (B.vertLine_spec hAP e.1).1
    have hneLL' : L ≠ L' := vertAxis_ne_vertLine_e' hAP B
    have hLL' : IsParallel L L' := isParallel_symm (B.vertLine_spec hAP e.1).2.2
    have hInvP : IsLeftInversivePuls P := hInv.subliner_of_isFlat hP.1
    have hisLine_oe : ∀ u v : B.diag hAP, IsLine (line (pt o u) (pt e v)) := fun u v =>
      ⟨pt o u, pt e v, fun h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)), rfl⟩
    intro x y z
    let a := op y x
    let b := op x a
    let c := op x z
    let d := op y c
    let s := op x d
    have ha_par : IsParallel (line (pt o o) (pt e y)) (line (pt o x) (pt e a)) :=
      (puls_eq_iff_isParallel hAP B y x a).mp rfl
    have hd_par : IsParallel (line (pt o o) (pt e y)) (line (pt o c) (pt e d)) :=
      (puls_eq_iff_isParallel hAP B y c d).mp rfl
    have hxa_cd : IsParallel (line (pt o x) (pt e a)) (line (pt o c) (pt e d)) :=
      hAP.isParallel_trans (hisLine_oe x a) (hisLine_oe o y) (hisLine_oe c d)
        (isParallel_symm ha_par) hd_par
    have hstep1 := hInvP L L' hL hL' hneLL' hLL'
      (pt o x) (pt o a) (pt o c) (pt o d)
      (pt e x) (pt e a) (pt e c) (pt e d)
      (fromCoord_o_mem_vertAxis' hAP B x) (fromCoord_o_mem_vertAxis' hAP B a)
      (fromCoord_o_mem_vertAxis' hAP B c) (fromCoord_o_mem_vertAxis' hAP B d)
      (fromCoord_e_mem_vertLine_e' hAP B x) (fromCoord_e_mem_vertLine_e' hAP B a)
      (fromCoord_e_mem_vertLine_e' hAP B c) (fromCoord_e_mem_vertLine_e' hAP B d)
      (isParallel_horiz_fromCoord' hAP B x a)
      (isParallel_horiz_fromCoord' hAP B a c)
      (isParallel_horiz_fromCoord' hAP B c d)
      hxa_cd
    rw [line_comm (pt e x) (pt o a), line_comm (pt e c) (pt o d)] at hstep1
    have hb_par : IsParallel (line (pt o o) (pt e x)) (line (pt o a) (pt e b)) :=
      (puls_eq_iff_isParallel hAP B x a b).mp rfl
    have hc_par : IsParallel (line (pt o o) (pt e x)) (line (pt o z) (pt e c)) :=
      (puls_eq_iff_isParallel hAP B x z c).mp rfl
    have hs_par : IsParallel (line (pt o o) (pt e x)) (line (pt o d) (pt e s)) :=
      (puls_eq_iff_isParallel hAP B x d s).mp rfl
    have hds_zc : IsParallel (line (pt o d) (pt e s)) (line (pt o z) (pt e c)) :=
      hAP.isParallel_trans (hisLine_oe d s) (hisLine_oe o x) (hisLine_oe z c)
        (isParallel_symm hs_par) hc_par
    have hstep2 := hInvP L L' hL hL' hneLL' hLL'
      (pt o a) (pt o o) (pt o d) (pt o z)
      (pt e b) (pt e x) (pt e s) (pt e c)
      (fromCoord_o_mem_vertAxis' hAP B a) (fromCoord_o_mem_vertAxis' hAP B o)
      (fromCoord_o_mem_vertAxis' hAP B d) (fromCoord_o_mem_vertAxis' hAP B z)
      (fromCoord_e_mem_vertLine_e' hAP B b) (fromCoord_e_mem_vertLine_e' hAP B x)
      (fromCoord_e_mem_vertLine_e' hAP B s) (fromCoord_e_mem_vertLine_e' hAP B c)
      (isParallel_symm hb_par) hs_par hds_zc hstep1
    rw [line_comm (pt e b) (pt o o), line_comm (pt e s) (pt o z)] at hstep2
    exact ((puls_eq_iff_isParallel hAP B b z s).mpr hstep2).symm
  -- (3) → (2)
  have h32 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls) →
      ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls :=
    fun hall P hP B =>
      (hall P hP B).isLeftInversiveOp (puls_isLoopOp _ B)
  -- (2) → (1)
  have h21 : (∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
        IsLeftInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls) →
      IsLeftInversivePuls X := by
    intro hall L L' hL hL' hne hLL' a b α β a' b' α' β'
      ha hb hα hβ ha' hb' hα' hβ' h1 h2 h3 h4
    have hdisj : L ∩ L' = ∅ := by
      by_contra hne_inter
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hL') (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp hLL')
    have hnot_mem : ∀ {p : X}, p ∈ L → p ∉ L' := fun hp hp' =>
      not_mem_of_inter_eq_empty hdisj hp hp'
    let P : Set X := flatHull (L ∪ L')
    have hP : IsPlane P := by
      have hP_eq : P = flatHull (insert a' L) := by
        have hsub1 : L ∪ L' ⊆ flatHull (insert a' L) :=
          Set.union_subset (fun x hx => subset_flatHull _ (Set.mem_insert_of_mem a' hx))
            (hLL'.2 a' ha')
        have hsub2 : insert a' L ⊆ flatHull (L ∪ L') :=
          Set.insert_subset (subset_flatHull _ (Or.inr ha'))
            (fun x hx => subset_flatHull _ (Or.inl hx))
        exact Set.Subset.antisymm (flatHull_minimal (isFlat_flatHull _) hsub1)
          (flatHull_minimal (isFlat_flatHull _) hsub2)
      rw [hP_eq]
      exact isPlane_flatHull_insert hL (fun h => hnot_mem h ha')
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have memP_L : ∀ {x : X}, x ∈ L → x ∈ P := fun hx => subset_flatHull _ (Or.inl hx)
    have memP_L' : ∀ {x : X}, x ∈ L' → x ∈ P := fun hx => subset_flatHull _ (Or.inr hx)
    obtain ⟨w, hwL, hwa⟩ := hL.exists_ne a
    let pa : P := ⟨a, memP_L ha⟩
    let pb : P := ⟨b, memP_L hb⟩
    let pα : P := ⟨α, memP_L hα⟩
    let pβ : P := ⟨β, memP_L hβ⟩
    let pw : P := ⟨w, memP_L hwL⟩
    let pa' : P := ⟨a', memP_L' ha'⟩
    let pb' : P := ⟨b', memP_L' hb'⟩
    let pα' : P := ⟨α', memP_L' hα'⟩
    let pβ' : P := ⟨β', memP_L' hβ'⟩
    have htri : IsTriangle pa' pa pw := by
      have hne_aw : pa ≠ pw := fun h => hwa (congrArg Subtype.val h).symm
      have hnot_a' : pa' ∉ (line pa pw : Set P) := by
        intro hmem
        have hmemX : a' ∈ line a w := by
          rw [← val_image_line_of_isFlat hP.1 pa pw]
          exact ⟨pa', hmem, rfl⟩
        rw [hL.line_eq ha hwL hwa.symm] at hmemX
        exact hnot_mem hmemX ha'
      have hpl := isPlane_flatHull_insert ⟨pa, pw, hne_aw, rfl⟩ hnot_a'
      unfold IsTriangle
      rw [← rank_flatHull, ← flatHull_insert_flatHull ({pa, pw} : Set P) pa', flatHull_pair pa pw]
      exact hpl.2
    let B : AffineBase P := ⟨pa', pa, pw, htri⟩
    have hLI := hall P hP B
    have hLI2 := ((puls_isLeftInversive_tfae hAP B).out 1 2).mp hLI
    have hcx_L : ∀ (p : P), p.1 ∈ L → B.coordX hAP p = B.oDiag hAP := by
      intro p hpL
      have hp_in : p ∈ (line B.o B.w : Set P) := by
        have : p.1 ∈ line a w := (hL.line_eq ha hwL hwa.symm).symm ▸ hpL
        rw [← val_image_line_of_isFlat hP.1 pa pw] at this
        rcases this with ⟨q, hq, hqval⟩
        have hq_eq : q = p := Subtype.ext hqval
        exact hq_eq ▸ hq
      have hmem := B.coordChart_image_vertAxis hAP
      have : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w := ⟨p, hp_in, rfl⟩
      rw [hmem] at this
      exact this
    have hcx_L' : ∀ (p : P), p.1 ∈ L' → B.coordX hAP p = B.eDiag hAP := by
      intro p hpL'
      have hve : B.vertLine hAP (B.eDiag hAP).1 = B.vertLine hAP pa' := by
        have hu_mem : B.u ∈ B.vertLine hAP (B.eDiag hAP).1 := by
          rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)]
          exact congrArg Prod.fst (B.coordChart_u hAP)
        exact (B.vertLine_eq_of_mem hAP hu_mem).symm
      have hp_in : p ∈ B.vertLine hAP (B.eDiag hAP).1 := by
        rw [hve]
        by_cases hpa' : p = pa'
        · exact hpa' ▸ (B.vertLine_spec hAP pa').2.1
        · have hne_X : p.1 ≠ a' := fun h => hpa' (Subtype.ext h)
          have hpar_L' : IsParallel (line p pa' : Set P) (line B.o B.w : Set P) := by
            rw [isParallel_subliner_iff hP.1, hL'.line_eq hpL' ha' hne_X,
              hL.line_eq ha hwL hwa.symm]
            exact isParallel_symm hLL'
          have heq : line p pa' = B.vertLine hAP pa' :=
            parallelThrough_unique hAP B.isLine_vertAxis
              ⟨p, pa', hpa', rfl⟩ (refl_right p pa') hpar_L'
          exact heq ▸ refl_left p pa'
      rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hp_in
      exact hp_in
    have hcy_eq : ∀ (p p' : P), p.1 ∈ L → p'.1 ∈ L' →
        IsParallel (line p.1 p'.1) (line a a') → B.coordY hAP p' = B.coordY hAP p := by
      intro p p' hpL hp'L' hpar
      have hne_pp' : p ≠ p' := fun h => hnot_mem hpL (congrArg Subtype.val h ▸ hp'L')
      have hparP : IsParallel (line p p' : Set P) (line B.o B.u : Set P) := by
        rw [isParallel_subliner_iff hP.1]
        exact hpar
      have heq : line p p' = B.horizLine hAP p :=
        parallelThrough_unique hAP B.isLine_horizAxis
          ⟨p, p', hne_pp', rfl⟩ (refl_left p p') hparP
      have hp'_in : p' ∈ B.horizLine hAP p := heq ▸ refl_right p p'
      have heq_h := B.horizLine_eq_of_mem hAP hp'_in
      exact (B.coordY_eq_iff hAP p' (B.coordY hAP p)).mpr
        (heq_h ▸ B.coordY_mem_horizLine hAP p)
    have hpar_aa' : IsParallel (line a a') (line a a') := isParallel_refl _
    have hpar_bb' : IsParallel (line b b') (line a a') := isParallel_symm h1
    have hpar_αα' : IsParallel (line α α') (line a a') :=
      hAffSp.isRegular |> fun hReg =>
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hReg
          ⟨α, α', fun h => hnot_mem hα (h ▸ hα'), rfl⟩
          ⟨b, b', fun h => hnot_mem hb (h ▸ hb'), rfl⟩
          ⟨a, a', fun h => hnot_mem ha (h ▸ ha'), rfl⟩
          (isParallel_symm h2) hpar_bb'
    have hpar_ββ' : IsParallel (line β β') (line a a') :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨β, β', fun h => hnot_mem hβ (h ▸ hβ'), rfl⟩
        ⟨α, α', fun h => hnot_mem hα (h ▸ hα'), rfl⟩
        ⟨a, a', fun h => hnot_mem ha (h ▸ ha'), rfl⟩
        (isParallel_symm h3) hpar_αα'
    let x := B.coordY hAP pb
    let z := B.coordY hAP pα
    let s := B.coordY hAP pβ
    have hpa_eq : pa = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_o hAP
    have hpa'_eq : pa' = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_u hAP
    have hpb_eq : pb = (B.coordChart hAP).symm (B.oDiag hAP, x) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pb hb) rfl
    have hpb'_eq : pb' = (B.coordChart hAP).symm (B.eDiag hAP, x) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pb' hb') (hcy_eq pb pb' hb hb' hpar_bb')
    have hpα_eq : pα = (B.coordChart hAP).symm (B.oDiag hAP, z) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pα hα) rfl
    have hpβ_eq : pβ = (B.coordChart hAP).symm (B.oDiag hAP, s) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L pβ hβ) rfl
    have hpβ'_eq : pβ' = (B.coordChart hAP).symm (B.eDiag hAP, s) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pβ' hβ') (hcy_eq pβ pβ' hβ hβ' hpar_ββ')
    have hpα'_eq : pα' = (B.coordChart hAP).symm (B.eDiag hAP, z) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      exact Prod.ext (hcx_L' pα' hα') (hcy_eq pα pα' hα hα' hpar_αα')
    have hhyp : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, x)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, z))
          ((B.coordChart hAP).symm (B.eDiag hAP, s))) := by
      rw [← hpa_eq, ← hpb'_eq, ← hpα_eq, ← hpβ'_eq, isParallel_subliner_iff hP.1]
      exact h4
    have hconc : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, x))
          ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, s))
          ((B.coordChart hAP).symm (B.eDiag hAP, z))) :=
      hLI2 x z s hhyp
    rw [← hpb_eq, ← hpa'_eq, ← hpβ_eq, ← hpα'_eq, line_comm pb pa', line_comm pβ pα'] at hconc
    exact (isParallel_subliner_iff hP.1 pa' pb pα' pβ).mp hconc
  tfae_have 1 → 3 := h13
  tfae_have 3 → 2 := h32
  tfae_have 2 → 1 := h21
  tfae_finish

/-- **Corollary 37.2.3.** If a left-inversive-puls affine space `X` has prime order `p`,
then for every ternar of `X`, its puls loop is a cyclic group of order `p`. -/
theorem isCyclicSubgroupOp_puls_of_isLeftInversivePuls_prime_order
    (hAffSp : IsAffineSpace X) (hLI : IsLeftInversivePuls X)
    {p : ℕ} (hp : Nat.Prime p) (h2 : IsKBalancedWith X 2 (p : Cardinal.{u}))
    (P : Set X) (hP : IsPlane P) (B : AffineBase P) :
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    IsCyclicSubgroupOp (B.toTernar hAP).puls (B.oDiag hAP) Set.univ := by
  intro hAP
  have hLB_all := ((leftInversivePuls_tfae hAffSp).out 1 3).mp hLI
  have hLB : IsLeftBolOp (B.toTernar hAP).puls := hLB_all P hP B
  have hmk : #(B.diag hAP) = (p : Cardinal.{u}) := by
    have h2P := h2.subliner_two hP.1
    exact h2P.mk_line (B.isLine_diag hAP)
  have hfin : Finite (B.diag hAP) := by
    rw [← Cardinal.lt_aleph0_iff_finite, hmk]
    exact Cardinal.natCast_lt_aleph0
  have hcard : Nat.card (B.diag hAP) = p := by
    rw [Nat.card, hmk, Cardinal.toNat_natCast]
  exact isCyclicSubgroupOp_univ_of_prime_order (puls_isLoopOp hAP B) hLB (hcard ▸ hp)

/-- **Definition 37.2.5.** An affine space `X` is *right-inversive-puls* if for all distinct
parallel lines `L, L'` in `X` and points `x, y, z ∈ L` and `a, b, a', b' ∈ L'`,
`line x a ∥ line y b`, `line y a ∥ line z b`, and `line x a' ∥ line y b'` imply
`line y a' ∥ line z b'`. -/
def IsRightInversivePuls (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), IsLine L → IsLine L' → L ≠ L' → IsParallel L L' →
  ∀ (x y z a b a' b' : X),
  x ∈ L → y ∈ L → z ∈ L → a ∈ L' → b ∈ L' → a' ∈ L' → b' ∈ L' →
  IsParallel (line x a) (line y b) → IsParallel (line y a) (line z b) →
  IsParallel (line x a') (line y b') → IsParallel (line y a') (line z b')

/-- `IsRightInversivePuls` passes to flat subliners. -/
lemma IsRightInversivePuls.subliner_of_isFlat (hInv : IsRightInversivePuls X)
    {F : Set X} (hF : IsFlat F) : IsRightInversivePuls F := by
  intro L L' hL hL' hne hpar x y z a b a' b' hx hy hz ha hb ha' hb' h1 h2 h3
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
  have hres := hInv (line p.1 q.1) (line p'.1 q'.1) hL_X hL'_X hne_X hpar_X
    x.1 y.1 z.1 a.1 b.1 a'.1 b'.1
    (mem_lift hx) (mem_lift hy) (mem_lift hz)
    (mem_lift ha) (mem_lift hb) (mem_lift ha') (mem_lift hb')
    ((isParallel_subliner_iff hF x a y b).mp h1)
    ((isParallel_subliner_iff hF y a z b).mp h2)
    ((isParallel_subliner_iff hF x a' y b').mp h3)
  exact (isParallel_subliner_iff hF y a' z b').mpr hres

/-- **Theorem 37.2.6.** An affine space `X` is right-inversive-puls if and only if for every
ternar of `X`, its puls loop is right-inversive. -/
theorem isRightInversivePuls_iff_forall_ternar_isRightInversive (hAffSp : IsAffineSpace X) :
    IsRightInversivePuls X ↔
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsRightInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls := by
  constructor
  · intro hRI P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have hRIP : IsRightInversivePuls P := hRI.subliner_of_isFlat hP.1
    refine ((puls_isRightInversive_tfae hAP B).out 2 1).mp ?_
    intro x y z s h1 h2
    let L := line B.o B.w
    let L' := B.vertLine hAP (B.eDiag hAP).1
    have hL : IsLine L := B.isLine_vertAxis
    have hL' : IsLine L' := (B.vertLine_spec hAP (B.eDiag hAP).1).1
    have hne : L ≠ L' := vertAxis_ne_vertLine_e' hAP B
    have hLL' : IsParallel L L' := isParallel_symm (B.vertLine_spec hAP (B.eDiag hAP).1).2.2
    exact hRIP L L' hL hL' hne hLL'
      ((B.coordChart hAP).symm (B.oDiag hAP, x))
      ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
      ((B.coordChart hAP).symm (B.oDiag hAP, y))
      ((B.coordChart hAP).symm (B.eDiag hAP, x))
      ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))
      ((B.coordChart hAP).symm (B.eDiag hAP, s))
      ((B.coordChart hAP).symm (B.eDiag hAP, z))
      (fromCoord_o_mem_vertAxis' hAP B x)
      (fromCoord_o_mem_vertAxis' hAP B (B.oDiag hAP))
      (fromCoord_o_mem_vertAxis' hAP B y)
      (fromCoord_e_mem_vertLine_e' hAP B x)
      (fromCoord_e_mem_vertLine_e' hAP B (B.oDiag hAP))
      (fromCoord_e_mem_vertLine_e' hAP B s)
      (fromCoord_e_mem_vertLine_e' hAP B z)
      (isParallel_horiz_fromCoord' hAP B x (B.oDiag hAP))
      h1 (isParallel_symm h2)
  · intro hall L L' hL hL' hne hLL' α β γ a b a' b' hα hβ hγ ha hb ha' hb' h1 h2 h3
    have hdisj : L ∩ L' = ∅ := by
      by_contra hne_inter
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hL') (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp hLL')
    have hnot_mem : ∀ {p : X}, p ∈ L → p ∉ L' := fun hp hp' =>
      not_mem_of_inter_eq_empty hdisj hp hp'
    by_cases hαβ : α = β
    · subst hαβ
      have hline_eq : line α a = line α b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line α a) (isFlat_line α b)
          ⟨α, refl_left α a, refl_left α b⟩).mp h1
      have hab : a = b := by
        by_contra hab_ne
        have h1' : line a b = L' := hL'.line_eq ha hb hab_ne
        have h2' : line a b = line α a :=
          line_eq_of_mem (refl_right α a) (hline_eq ▸ refl_right α b) hab_ne
        exact hnot_mem hα (h1' ▸ h2'.symm ▸ refl_left α a)
      subst hab
      have hline_eq2 : line α a = line γ a :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line α a) (isFlat_line γ a)
          ⟨a, refl_right α a, refl_right γ a⟩).mp h2
      have hαγ : α = γ := by
        by_contra hαγ_ne
        have h1' : line α γ = L := hL.line_eq hα hγ hαγ_ne
        have h2' : line α γ = line α a :=
          line_eq_of_mem (refl_left α a) (hline_eq2 ▸ refl_left γ a) hαγ_ne
        exact hnot_mem (h1' ▸ h2'.symm ▸ refl_right α a) ha
      subst hαγ
      exact h3
    · let P : Set X := flatHull (L ∪ L')
      have hP : IsPlane P := by
        have hP_eq : P = flatHull (insert b L) := by
          have hsub1 : L ∪ L' ⊆ flatHull (insert b L) :=
            Set.union_subset (fun x hx => subset_flatHull _ (Set.mem_insert_of_mem b hx))
              (hLL'.2 b hb)
          have hsub2 : insert b L ⊆ flatHull (L ∪ L') :=
            Set.insert_subset (subset_flatHull _ (Or.inr hb))
              (fun x hx => subset_flatHull _ (Or.inl hx))
          exact Set.Subset.antisymm (flatHull_minimal (isFlat_flatHull _) hsub1)
            (flatHull_minimal (isFlat_flatHull _) hsub2)
        rw [hP_eq]
        exact isPlane_flatHull_insert hL (fun h => hnot_mem h hb)
      let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have memP_L : ∀ {x : X}, x ∈ L → x ∈ P := fun hx => subset_flatHull _ (Or.inl hx)
      have memP_L' : ∀ {x : X}, x ∈ L' → x ∈ P := fun hx => subset_flatHull _ (Or.inr hx)
      let pα : P := ⟨α, memP_L hα⟩
      let pβ : P := ⟨β, memP_L hβ⟩
      let pγ : P := ⟨γ, memP_L hγ⟩
      let pa : P := ⟨a, memP_L' ha⟩
      let pb : P := ⟨b, memP_L' hb⟩
      let pa' : P := ⟨a', memP_L' ha'⟩
      let pb' : P := ⟨b', memP_L' hb'⟩
      have htri : IsTriangle pb pβ pα := by
        have hne_βα : pβ ≠ pα := fun h => hαβ (congrArg Subtype.val h).symm
        have hnot_b : pb ∉ (line pβ pα : Set P) := by
          intro hmem
          have hmemX : b ∈ line β α := by
            rw [← val_image_line_of_isFlat hP.1 pβ pα]
            exact ⟨pb, hmem, rfl⟩
          rw [hL.line_eq hβ hα (Ne.symm hαβ)] at hmemX
          exact hnot_mem hmemX hb
        have hpl := isPlane_flatHull_insert ⟨pβ, pα, hne_βα, rfl⟩ hnot_b
        unfold IsTriangle
        rw [← rank_flatHull, ← flatHull_insert_flatHull ({pβ, pα} : Set P) pb, flatHull_pair pβ pα]
        exact hpl.2
      let B : AffineBase P := ⟨pb, pβ, pα, htri⟩
      have hRI := hall P hP B
      have hRI2 := ((puls_isRightInversive_tfae hAP B).out 1 2).mp hRI
      have hab_ne : a ≠ b := by
        intro heq
        have h1' : IsParallel (line α b) (line β b) := heq ▸ h1
        have heqL : line α b = line β b :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line α b) (isFlat_line β b)
            ⟨b, refl_right α b, refl_right β b⟩).mp h1'
        have hL_eq : line β α = line β b :=
          line_eq_of_mem (refl_left β b) (heqL ▸ refl_left α b) (Ne.symm hαβ)
        rw [hL.line_eq hβ hα (Ne.symm hαβ)] at hL_eq
        exact hnot_mem (hL_eq ▸ refl_right β b) hb
      have hpara_a : IsParallelogram B.u B.o B.w pa := by
        have hp1 : IsParallel (line pb pβ : Set P) (line pα pa : Set P) := by
          rw [isParallel_subliner_iff hP.1, line_comm b β]
          exact isParallel_symm h1
        have hne1 : (line pb pβ : Set P) ≠ line pα pa := by
          intro heq
          have hα_in : pα ∈ (line pb pβ : Set P) := heq ▸ refl_left pα pa
          have hα_inX : α ∈ line b β := by
            rw [← val_image_line_of_isFlat hP.1 pb pβ]
            exact ⟨pα, hα_in, rfl⟩
          have hL_eq : line β α = line β b :=
            line_eq_of_mem (refl_left β b) (line_comm b β ▸ hα_inX) (Ne.symm hαβ)
          rw [hL.line_eq hβ hα (Ne.symm hαβ)] at hL_eq
          exact hnot_mem (hL_eq ▸ refl_right β b) hb
        have hp2 : IsParallel (line pβ pα : Set P) (line pb pa : Set P) := by
          rw [isParallel_subliner_iff hP.1, hL.line_eq hβ hα (Ne.symm hαβ),
            hL'.line_eq hb ha hab_ne.symm]
          exact hLL'
        have hne2 : (line pβ pα : Set P) ≠ line pb pa := by
          intro heq
          have hb_in : pb ∈ (line pβ pα : Set P) := heq ▸ refl_left pb pa
          have hb_inX : b ∈ line β α := by
            rw [← val_image_line_of_isFlat hP.1 pβ pα]
            exact ⟨pb, hb_in, rfl⟩
          rw [hL.line_eq hβ hα (Ne.symm hαβ)] at hb_inX
          exact hnot_mem hb_inX hb
        exact ⟨hp1, hne1, hp2, hne2⟩
      have hdiunit : B.diunit hAP = pa :=
        (B.existsUnique_diunit hAP).unique (B.isParallelogram_diunit hAP) hpara_a
      have hcx_L : ∀ (p : P), p.1 ∈ L → B.coordX hAP p = B.oDiag hAP := by
        intro p hpL
        have hp_in : p ∈ (line B.o B.w : Set P) := by
          have : p.1 ∈ line β α := (hL.line_eq hβ hα (Ne.symm hαβ)).symm ▸ hpL
          rw [← val_image_line_of_isFlat hP.1 pβ pα] at this
          rcases this with ⟨q, hq, hqval⟩
          have hq_eq : q = p := Subtype.ext hqval
          exact hq_eq ▸ hq
        have hmem := B.coordChart_image_vertAxis hAP
        have : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w := ⟨p, hp_in, rfl⟩
        rw [hmem] at this
        exact this
      have hcx_L' : ∀ (p : P), p.1 ∈ L' → B.coordX hAP p = B.eDiag hAP := by
        intro p hpL'
        have hve : B.vertLine hAP (B.eDiag hAP).1 = B.vertLine hAP pb := by
          have hu_mem : B.u ∈ B.vertLine hAP (B.eDiag hAP).1 := by
            rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)]
            exact congrArg Prod.fst (B.coordChart_u hAP)
          exact (B.vertLine_eq_of_mem hAP hu_mem).symm
        have hp_in : p ∈ B.vertLine hAP (B.eDiag hAP).1 := by
          rw [hve]
          by_cases hpb : p = pb
          · exact hpb ▸ (B.vertLine_spec hAP pb).2.1
          · have hne_X : p.1 ≠ b := fun h => hpb (Subtype.ext h)
            have hpar_L' : IsParallel (line p pb : Set P) (line B.o B.w : Set P) := by
              rw [isParallel_subliner_iff hP.1, hL'.line_eq hpL' hb hne_X,
                hL.line_eq hβ hα (Ne.symm hαβ)]
              exact isParallel_symm hLL'
            have heq : line p pb = B.vertLine hAP pb :=
              parallelThrough_unique hAP B.isLine_vertAxis
                ⟨p, pb, hpb, rfl⟩ (refl_right p pb) hpar_L'
            exact heq ▸ refl_left p pb
        rw [B.vertLine_eq_setOf_fst hAP (B.eDiag hAP)] at hp_in
        exact hp_in
      let y := B.coordY hAP pγ
      let z := B.coordY hAP pb'
      let s := B.coordY hAP pa'
      have hpβ_eq : pβ = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_o hAP
      have hpα_eq : pα = (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_w hAP
      have hpb_eq : pb = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_u hAP
      have hpa_eq : pa = (B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
        have := B.coordChart_diag hAP (B.eDiag hAP)
        simpa [AffineBase.eDiag, hdiunit] using this
      have hpγ_eq : pγ = (B.coordChart hAP).symm (B.oDiag hAP, y) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
        exact Prod.ext (hcx_L pγ hγ) rfl
      have hpb'_eq : pb' = (B.coordChart hAP).symm (B.eDiag hAP, z) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
        exact Prod.ext (hcx_L' pb' hb') rfl
      have hpa'_eq : pa' = (B.coordChart hAP).symm (B.eDiag hAP, s) := by
        apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
        exact Prod.ext (hcx_L' pa' ha') rfl
      have hhyp1 : IsParallel
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP)))
          (line ((B.coordChart hAP).symm (B.oDiag hAP, y))
            ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) := by
        rw [← hpβ_eq, ← hpa_eq, ← hpγ_eq, ← hpb_eq, isParallel_subliner_iff hP.1]
        exact h2
      have hhyp2 : IsParallel
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, z)))
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, s))) := by
        rw [← hpβ_eq, ← hpb'_eq, ← hpα_eq, ← hpa'_eq, isParallel_subliner_iff hP.1]
        exact isParallel_symm h3
      have hconc : IsParallel
          (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
            ((B.coordChart hAP).symm (B.eDiag hAP, s)))
          (line ((B.coordChart hAP).symm (B.oDiag hAP, y))
            ((B.coordChart hAP).symm (B.eDiag hAP, z))) :=
        hRI2 (B.eDiag hAP) y z s hhyp1 hhyp2
      rw [← hpβ_eq, ← hpa'_eq, ← hpγ_eq, ← hpb'_eq] at hconc
      exact (isParallel_subliner_iff hP.1 pβ pa' pγ pb').mp hconc

/-- **Definition 37.2.7.** An affine space `X` is *inversive-puls* if it is both
left-inversive-puls and right-inversive-puls. -/
def IsInversivePuls (X : Type u) [Liner X] : Prop :=
  IsLeftInversivePuls X ∧ IsRightInversivePuls X

/-- **Theorem 37.2.8.** For an affine space `X`, the following are equivalent:
1. `X` is inversive-puls;
2. for every ternar of `X`, its puls loop is inversive;
3. for every ternar of `X`, its puls loop is Bol;
4. for every ternar of `X`, its puls loop is Moufang. -/
theorem inversivePuls_tfae (hAffSp : IsAffineSpace X) : List.TFAE [
    IsInversivePuls X,
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsInversiveOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls,
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsBolOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls,
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsMoufangOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls] := by
  tfae_have 1 ↔ 2 := by
    unfold IsInversivePuls
    have h12 := (leftInversivePuls_tfae hAffSp).out 1 2
    rw [h12, isRightInversivePuls_iff_forall_ternar_isRightInversive hAffSp]
    constructor
    · rintro ⟨hL, hR⟩ P hP B
      exact (isInversiveOp_iff_left_and_right (puls_isLoopOp _ B).1).mpr ⟨hL P hP B, hR P hP B⟩
    · intro h
      refine ⟨fun P hP B => ((isInversiveOp_iff_left_and_right (puls_isLoopOp _ B).1).mp
        (h P hP B)).1, fun P hP B => ((isInversiveOp_iff_left_and_right (puls_isLoopOp _ B).1).mp
        (h P hP B)).2⟩
  tfae_have 1 → 3 := by
    rintro ⟨hL, hR⟩ P hP B
    have hLB_all := ((leftInversivePuls_tfae hAffSp).out 1 3).mp hL
    have hLB := hLB_all P hP B
    have hRI := (isRightInversivePuls_iff_forall_ternar_isRightInversive hAffSp).mp hR P hP B
    exact ((bol_loop_tfae (puls_isLoopOp _ B)).out 4 1).mp (And.intro hRI hLB)
  tfae_have 3 → 2 := fun h P hP B => (h P hP B).isInversiveOp (puls_isLoopOp _ B)
  tfae_have 3 ↔ 4 := by
    constructor
    · intro h P hP B
      exact ((moufang_loop_tfae (puls_isLoopOp _ B)).out 8 1).mp (h P hP B)
    · intro h P hP B
      exact ((moufang_loop_tfae (puls_isLoopOp _ B)).out 1 8).mp (h P hP B)
  tfae_finish

end Liner
