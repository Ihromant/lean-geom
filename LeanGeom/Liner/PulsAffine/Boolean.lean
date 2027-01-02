import LeanGeom.Liner.PulsAffine.Commutative
import LeanGeom.Liner.PulsAffine.Inversive

/-!
# Puls Loops of Boolean Affine Spaces (Chapter 37, §37.5)

Formalization of Theorems 37.5.1–37.5.2, Corollary 37.5.3, and Proposition 37.5.4.
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

private lemma puls_isLoopOp_bool (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsLoopOp (B.toTernar hAP).puls (B.oDiag hAP) := by
  have hL := (B.toTernar hAP).operations_properties.2.1
  exact ⟨fun x => ⟨(hL.1 x).2, (hL.1 x).1⟩, fun a b => ⟨hL.2.2 a b, hL.2.1 a b⟩⟩

/-- **Theorem 37.5.1.** An affine space `X` is Boolean if and only if for every ternar of `X`,
its puls loop is Boolean. -/
theorem isBoolean_iff_forall_ternar_puls_isBoolean (hAffSp : IsAffineSpace X) :
    IsBoolean X ↔
    ∀ (P : Set X) (hP : IsPlane P) (B : AffineBase P),
      IsBooleanOp (B.toTernar (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)).puls
        (B.oDiag (isAffinePlane_of_isAffineSpace_isPlane hAffSp hP)) := by
  constructor
  · intro hBool P hP B
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    rw [puls_isBoolean_iff hAP B]
    intro x
    let o := B.oDiag hAP
    let e := B.eDiag hAP
    let pt : B.diag hAP → B.diag hAP → P := fun u v => (B.coordChart hAP).symm (u, v)
    by_cases hxo : x = o
    · subst hxo
      exact isParallel_refl _
    · have hne_oo_ox : pt o o ≠ pt o x := fun h =>
        hxo (congrArg Prod.snd ((B.coordChart hAP).symm.injective h)).symm
      have hne_ex_eo : pt e x ≠ pt e o := fun h =>
        hxo (congrArg Prod.snd ((B.coordChart hAP).symm.injective h))
      have hne_ox_ex : pt o x ≠ pt e x := fun h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
      have hne_oo_eo : pt o o ≠ pt e o := fun h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
      have hne_oo_ex : pt o o ≠ pt e x := fun h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
      have hne_ox_eo : pt o x ≠ pt e o := fun h =>
        B.oDiag_ne_eDiag hAP (congrArg Prod.fst ((B.coordChart hAP).symm.injective h))
      have hv_o : (line (pt o o) (pt o x) : Set P) = B.vertLine hAP o.1 :=
        (B.vertLine_spec hAP o.1).1.line_eq (B.fromCoord_spec hAP (o, o)).1
          (B.fromCoord_spec hAP (o, x)).1 hne_oo_ox
      have hv_e : (line (pt e x) (pt e o) : Set P) = B.vertLine hAP e.1 :=
        (B.vertLine_spec hAP e.1).1.line_eq (B.fromCoord_spec hAP (e, x)).1
          (B.fromCoord_spec hAP (e, o)).1 hne_ex_eo
      have hh_x : (line (pt o x) (pt e x) : Set P) = B.horizLine hAP x.1 :=
        (B.horizLine_spec hAP x.1).1.line_eq (B.fromCoord_spec hAP (o, x)).2
          (B.fromCoord_spec hAP (e, x)).2 hne_ox_ex
      have hh_o : (line (pt o o) (pt e o) : Set P) = B.horizLine hAP o.1 :=
        (B.horizLine_spec hAP o.1).1.line_eq (B.fromCoord_spec hAP (o, o)).2
          (B.fromCoord_spec hAP (e, o)).2 hne_oo_eo
      have hdisj_v : (line (pt o o).1 (pt o x).1 : Set X) ∩ line (pt e x).1 (pt e o).1 = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        rw [← val_image_line_of_isFlat hP.1] at h1 h2
        rcases h1 with ⟨p1, hp1, rfl⟩
        rcases h2 with ⟨p2, hp2, hpval⟩
        have hp_eq : p2 = p1 := Subtype.ext hpval
        subst hp_eq
        rw [hv_o, B.vertLine_eq_setOf_fst hAP o] at hp1
        rw [hv_e, B.vertLine_eq_setOf_fst hAP e] at hp2
        exact B.oDiag_ne_eDiag hAP (hp1.symm.trans hp2)
      have hdisj_h : (line (pt o x).1 (pt e x).1 : Set X) ∩ line (pt o o).1 (pt e o).1 = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        rw [← val_image_line_of_isFlat hP.1] at h1 h2
        rcases h1 with ⟨p1, hp1, rfl⟩
        rcases h2 with ⟨p2, hp2, hpval⟩
        have hp_eq : p2 = p1 := Subtype.ext hpval
        subst hp_eq
        rw [hh_x, B.horizLine_eq_setOf_snd hAP x] at hp1
        rw [hh_o, B.horizLine_eq_setOf_snd hAP o] at hp2
        exact hxo (hp1.symm.trans hp2)
      have hdisj_diag_X :
          (line (pt o o).1 (pt e x).1 : Set X) ∩ line (pt o x).1 (pt e o).1 = ∅ :=
        hBool (pt o o).1 (pt o x).1 (pt e x).1 (pt e o).1 hdisj_v hdisj_h
      have hdisj_diag_P : (line (pt o o) (pt e x) : Set P) ∩ line (pt o x) (pt e o) = ∅ := by
        ext p
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        have h1X : p.1 ∈ line (pt o o).1 (pt e x).1 := by
          rw [← val_image_line_of_isFlat hP.1]; exact ⟨p, h1, rfl⟩
        have h2X : p.1 ∈ line (pt o x).1 (pt e o).1 := by
          rw [← val_image_line_of_isFlat hP.1]; exact ⟨p, h2, rfl⟩
        exact not_mem_of_inter_eq_empty hdisj_diag_X h1X h2X
      exact (hAP.isParallel_iff ⟨pt o o, pt e x, hne_oo_ex, rfl⟩
        ⟨pt o x, pt e o, hne_ox_eo, rfl⟩).mpr (Or.inr hdisj_diag_P)
  · intro hall
    rw [isBoolean_iff_forall_parallelogram_boolean hAffSp.isKRanked_three]
    intro a b c d hpara
    refine ⟨hpara, ?_⟩
    have htri : IsTriangle a b c := hpara.isTriangle_abc
    let P : Set X := flatHull ({a, b, c} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have haP : a ∈ P := subset_flatHull _ (by simp)
    have hbP : b ∈ P := subset_flatHull _ (by simp)
    have hcP : c ∈ P := subset_flatHull _ (by simp)
    have hdP : d ∈ P := by
      have hsub : line c d ⊆ flatHull (insert c (line a b)) :=
        hpara.1.2 c (refl_left c d)
      have heq : flatHull (insert c (line a b)) = P := by
        rw [← flatHull_pair a b, flatHull_insert_flatHull]
        congr 1; ext x; simp [or_comm, or_left_comm]
      exact heq ▸ hsub (refl_right c d)
    let pa : P := ⟨a, haP⟩
    let pb : P := ⟨b, hbP⟩
    let pc : P := ⟨c, hcP⟩
    let pd : P := ⟨d, hdP⟩
    have htriP : IsTriangle pa pb pc := by
      have hne_ab : pa ≠ pb := fun h => htri.ne_ab (congrArg Subtype.val h)
      have hnot_c : pc ∉ (line pa pb : Set P) := by
        intro hc'
        have hcX : c ∈ line a b := by
          rw [← val_image_line_of_isFlat hP.1 pa pb]; exact ⟨pc, hc', rfl⟩
        exact htri.not_mem_line_ab hcX
      have hpl := isPlane_flatHull_insert ⟨pa, pb, hne_ab, rfl⟩ hnot_c
      unfold IsTriangle
      have hset : ({pa, pb, pc} : Set P) = insert pc ({pa, pb} : Set P) := by
        ext x; simp [or_comm, or_assoc]
      rw [hset, ← rank_flatHull, ← flatHull_insert_flatHull ({pa, pb} : Set P) pc,
        flatHull_pair pa pb]
      exact hpl.2
    let B : AffineBase P := ⟨pa, pb, pc, htriP⟩
    have hparaP : IsParallelogram B.u B.o B.w pd := by
      refine ⟨(isParallel_subliner_iff hP.1 pa pb pc pd).mpr hpara.1, ?_,
        (isParallel_subliner_iff hP.1 pb pc pa pd).mpr hpara.2.2.1, ?_⟩
      · intro heq
        apply hpara.2.1
        rw [← val_image_line_of_isFlat hP.1 pa pb, ← val_image_line_of_isFlat hP.1 pc pd, heq]
      · intro heq
        apply hpara.2.2.2
        rw [← val_image_line_of_isFlat hP.1 pb pc, ← val_image_line_of_isFlat hP.1 pa pd, heq]
    have hdiunit : B.diunit hAP = pd :=
      (B.existsUnique_diunit hAP).unique (B.isParallelogram_diunit hAP) hparaP
    have hBoolB : IsBooleanOp (B.toTernar hAP).puls (B.oDiag hAP) := hall P hP B
    have hparP : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) :=
      (puls_isBoolean_iff hAP B).mp hBoolB (B.eDiag hAP)
    have hpb_eq : pb = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_o hAP
    have hpd_eq : pd = (B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      have := B.coordChart_diag hAP (B.eDiag hAP)
      simpa [AffineBase.eDiag, hdiunit] using this
    have hpc_eq : pc = (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_w hAP
    have hpa_eq : pa = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_u hAP
    rw [← hpb_eq, ← hpd_eq, ← hpc_eq, ← hpa_eq, line_comm pc pa] at hparP
    exact isParallel_symm ((isParallel_subliner_iff hP.1 pb pd pa pc).mp hparP)

/-- **Theorem 37.5.2.** Every Boolean affine space is commutative-puls. -/
theorem isCommutativePuls_of_isBoolean (hAffSp : IsAffineSpace X)
    (hBool : IsBoolean X) : IsCommutativePuls X := by
  intro L L' hL hL' hne hLL' a b c a' b' c' ha hb hc ha' hb' hc' h1 h2
  have hdisj : L ∩ L' = ∅ := by
    by_contra hne_inter
    exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
      (isFlat_of_isLine hL') (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp hLL')
  have hnot_mem : ∀ {p : X}, p ∈ L → p ∉ L' := fun hp hp' =>
    not_mem_of_inter_eq_empty hdisj hp hp'
  have hbool_para : ∀ {x y x' y' : X}, x ∈ L → y ∈ L → x' ∈ L' → y' ∈ L' →
      x ≠ y → IsParallel (line x y') (line x' y) → IsParallel (line x x') (line y y') := by
    intro x y x' y' hx hy hx' hy' hxy hpar
    have hx'y' : x' ≠ y' := by
      intro heq
      subst heq
      have hline_eq : line x x' = line x' y :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x x') (isFlat_line x' y)
          ⟨x', refl_right x x', refl_left x' y⟩).mp hpar
      have heqL : line x y = line x x' :=
        line_eq_of_mem (refl_left x x') (hline_eq ▸ refl_right x' y) hxy
      rw [hL.line_eq hx hy hxy] at heqL
      exact hnot_mem (heqL ▸ refl_right x x') hx'
    have hne1 : line x y' ≠ line y x' := by
      intro heq
      have hy_in : y ∈ line x y' := heq ▸ refl_left y x'
      have heqL : line x y = line x y' := line_eq_of_mem (refl_left x y') hy_in hxy
      rw [hL.line_eq hx hy hxy] at heqL
      exact hnot_mem (heqL ▸ refl_right x y') hy'
    have hpara : IsParallelogram x y' x' y := by
      refine ⟨hpar, line_comm x' y ▸ hne1, ?_, ?_⟩
      · rw [hL'.line_eq hy' hx' hx'y'.symm, hL.line_eq hx hy hxy]
        exact isParallel_symm hLL'
      · rw [hL'.line_eq hy' hx' hx'y'.symm, hL.line_eq hx hy hxy]
        exact hne.symm
    have hbp := (isBoolean_iff_forall_parallelogram_boolean hAffSp.isKRanked_three).mp
      hBool x y' x' y hpara
    rw [line_comm y y']
    exact hbp.2
  by_cases hab : a = b
  · subst hab
    have hline_eq : line a b' = line a' a :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line a' a)
        ⟨a, refl_left a b', refl_right a' a⟩).mp h1
    have ha'b' : a' = b' := by
      by_contra hne'
      have h1' : line a' b' = L' := hL'.line_eq ha' hb' hne'
      have h2' : line a' b' = line a b' :=
        line_eq_of_mem (hline_eq ▸ refl_left a' a) (refl_right a b') hne'
      exact hnot_mem ha (h1' ▸ h2'.symm ▸ refl_left a b')
    subst ha'b'
    exact h2
  · by_cases hbc : b = c
    · subst hbc
      have hline_eq : line b c' = line b' b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c') (isFlat_line b' b)
          ⟨b, refl_left b c', refl_right b' b⟩).mp h2
      have hb'c' : b' = c' := by
        by_contra hne'
        have h1' : line b' c' = L' := hL'.line_eq hb' hc' hne'
        have h2' : line b' c' = line b c' :=
          line_eq_of_mem (hline_eq ▸ refl_left b' b) (refl_right b c') hne'
        exact hnot_mem hb (h1' ▸ h2'.symm ▸ refl_left b c')
      subst hb'c'
      exact h1
    · have haa'_bb' : IsParallel (line a a') (line b b') := hbool_para ha hb ha' hb' hab h1
      have hbb'_cc' : IsParallel (line b b') (line c c') := hbool_para hb hc hb' hc' hbc h2
      have haa'_cc' : IsParallel (line a a') (line c c') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          ⟨a, a', fun h => hnot_mem ha (h ▸ ha'), rfl⟩
          ⟨b, b', fun h => hnot_mem hb (h ▸ hb'), rfl⟩
          ⟨c, c', fun h => hnot_mem hc (h ▸ hc'), rfl⟩
          haa'_bb' hbb'_cc'
      by_cases hac : a = c
      · subst hac
        have hline_eq : line a a' = line a c' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a a') (isFlat_line a c')
            ⟨a, refl_left a a', refl_left a c'⟩).mp haa'_cc'
        have ha'c' : a' = c' := by
          by_contra hne'
          have h1' : line a' c' = L' := hL'.line_eq ha' hc' hne'
          have h2' : line a' c' = line a a' :=
            line_eq_of_mem (refl_right a a') (hline_eq ▸ refl_right a c') hne'
          exact hnot_mem ha (h1' ▸ h2'.symm ▸ refl_left a a')
        subst ha'c'
        rw [line_comm a' a]
        exact isParallel_refl _
      · have ha'c' : a' ≠ c' := by
          intro heq
          subst heq
          have hline_eq : line a a' = line c a' :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line a a') (isFlat_line c a')
              ⟨a', refl_right a a', refl_right c a'⟩).mp haa'_cc'
          have heqL : line a c = line a a' :=
            line_eq_of_mem (refl_left a a') (hline_eq ▸ refl_left c a') hac
          rw [hL.line_eq ha hc hac] at heqL
          exact hnot_mem (heqL ▸ refl_right a a') ha'
        have hne1 : line a a' ≠ line c' c := by
          intro heq
          have hc_in : c ∈ line a a' := heq ▸ refl_right c' c
          have heqL : line a c = line a a' := line_eq_of_mem (refl_left a a') hc_in hac
          rw [hL.line_eq ha hc hac] at heqL
          exact hnot_mem (heqL ▸ refl_right a a') ha'
        have hpara : IsParallelogram a a' c' c := by
          refine ⟨line_comm c c' ▸ haa'_cc', hne1, ?_, ?_⟩
          · rw [hL'.line_eq ha' hc' ha'c', hL.line_eq ha hc hac]
            exact isParallel_symm hLL'
          · rw [hL'.line_eq ha' hc' ha'c', hL.line_eq ha hc hac]
            exact hne.symm
        exact ((isBoolean_iff_forall_parallelogram_boolean hAffSp.isKRanked_three).mp
          hBool a a' c' c hpara).2

/-- **Corollary 37.5.3.** Every invertible-puls affine space of even order contains a
Boolean parallelogram. -/
theorem exists_booleanParallelogram_of_isInvertiblePuls_even (hAffSp : IsAffineSpace X)
    (hInv : IsInvertiblePuls X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}
    (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (heven : Even k) :
    ∃ a b c d : X, IsBooleanParallelogram a b c d := by
  obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ h3
  let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
  obtain ⟨L, hL, hLP, u, huP, huL⟩ := exists_line_and_point_not_mem_of_isPlane hP
  obtain ⟨o, hoL, w, hwL, how⟩ := hL.exists_two_ne
  let pu : P := ⟨u, huP⟩
  let po : P := ⟨o, hLP hoL⟩
  let pw : P := ⟨w, hLP hwL⟩
  have htri : IsTriangle pu po pw := by
    have hne_ow : po ≠ pw := fun h => how (congrArg Subtype.val h)
    have hnot_u : pu ∉ (line po pw : Set P) := by
      intro hmem
      have hmemX : u ∈ line o w := by
        rw [← val_image_line_of_isFlat hP.1 po pw]; exact ⟨pu, hmem, rfl⟩
      rw [hL.line_eq hoL hwL how] at hmemX
      exact huL hmemX
    have hpl := isPlane_flatHull_insert ⟨po, pw, hne_ow, rfl⟩ hnot_u
    unfold IsTriangle
    rw [← rank_flatHull, ← flatHull_insert_flatHull ({po, pw} : Set P) pu, flatHull_pair po pw]
    exact hpl.2
  let B : AffineBase P := ⟨pu, po, pw, htri⟩
  have hmk : #(B.diag hAP) = (k : Cardinal.{u}) :=
    (h2.subliner_two hP.1).mk_line (B.isLine_diag hAP)
  have hfin_diag : Finite (B.diag hAP) := by
    rw [← Cardinal.lt_aleph0_iff_finite, hmk]
    exact Cardinal.natCast_lt_aleph0
  have : Finite P := Finite.of_equiv (B.diag hAP × B.diag hAP) (B.coordChart hAP).symm
  have hcard : Nat.card (B.diag hAP) = k := by
    rw [Nat.card, hmk, Cardinal.toNat_natCast]
  have hinv_puls : IsInvertibleOp (B.toTernar hAP).puls (B.oDiag hAP) :=
    (isInvertiblePuls_iff_forall_ternar_isInvertible hAffSp).mp hInv P hP B
  obtain ⟨_, p, q, r, s, hbp⟩ :=
    exists_booleanParallelogram_of_even_order_puls_invertible hAP B (hcard ▸ heven) hinv_puls
  refine ⟨p.1, q.1, r.1, s.1, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (isParallel_subliner_iff hP.1 p q r s).mp hbp.1.1
  · intro heq
    apply hbp.1.2.1
    ext x
    have := Set.ext_iff.mp heq x.1
    simpa [← val_image_line_of_isFlat hP.1] using this
  · exact (isParallel_subliner_iff hP.1 q r p s).mp hbp.1.2.2.1
  · intro heq
    apply hbp.1.2.2.2
    ext x
    have := Set.ext_iff.mp heq x.1
    simpa [← val_image_line_of_isFlat hP.1] using this
  · exact (isParallel_subliner_iff hP.1 p r q s).mp hbp.2

/-- **Proposition 37.5.4.** Let `X` be an inversive-puls affine space of finite order.
Then `X` contains a Boolean parallelogram if and only if its order is even. -/
theorem exists_booleanParallelogram_iff_even_of_isInversivePuls (hAffSp : IsAffineSpace X)
    (hInv : IsInversivePuls X) (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) {k : ℕ}
    (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :
    (∃ a b c d : X, IsBooleanParallelogram a b c d) ↔ Even k := by
  constructor
  · rintro ⟨u, o, w, e, hbp⟩
    have htri : IsTriangle u o w := hbp.1.isTriangle_abc
    let P : Set X := flatHull ({u, o, w} : Set X)
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact htri⟩
    let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
    have huP : u ∈ P := subset_flatHull _ (by simp)
    have hoP : o ∈ P := subset_flatHull _ (by simp)
    have hwP : w ∈ P := subset_flatHull _ (by simp)
    have heP : e ∈ P := by
      have hsub : line w e ⊆ flatHull (insert w (line u o)) :=
        hbp.1.1.2 w (refl_left w e)
      have heq : flatHull (insert w (line u o)) = P := by
        rw [← flatHull_pair u o, flatHull_insert_flatHull]
        congr 1; ext x; simp [or_comm, or_left_comm]
      exact heq ▸ hsub (refl_right w e)
    let pu : P := ⟨u, huP⟩
    let po : P := ⟨o, hoP⟩
    let pw : P := ⟨w, hwP⟩
    let pe : P := ⟨e, heP⟩
    have htriP : IsTriangle pu po pw := by
      have hne_uo : pu ≠ po := fun h => htri.ne_ab (congrArg Subtype.val h)
      have hnot_w : pw ∉ (line pu po : Set P) := by
        intro hw'
        have hwX : w ∈ line u o := by
          rw [← val_image_line_of_isFlat hP.1 pu po]; exact ⟨pw, hw', rfl⟩
        exact htri.not_mem_line_ab hwX
      have hpl := isPlane_flatHull_insert ⟨pu, po, hne_uo, rfl⟩ hnot_w
      unfold IsTriangle
      have hset : ({pu, po, pw} : Set P) = insert pw ({pu, po} : Set P) := by
        ext x; simp [or_comm, or_assoc]
      rw [hset, ← rank_flatHull, ← flatHull_insert_flatHull ({pu, po} : Set P) pw,
        flatHull_pair pu po]
      exact hpl.2
    let B : AffineBase P := ⟨pu, po, pw, htriP⟩
    have hparaP : IsParallelogram B.u B.o B.w pe := by
      refine ⟨(isParallel_subliner_iff hP.1 pu po pw pe).mpr hbp.1.1, ?_,
        (isParallel_subliner_iff hP.1 po pw pu pe).mpr hbp.1.2.2.1, ?_⟩
      · intro heq
        apply hbp.1.2.1
        rw [← val_image_line_of_isFlat hP.1 pu po, ← val_image_line_of_isFlat hP.1 pw pe, heq]
      · intro heq
        apply hbp.1.2.2.2
        rw [← val_image_line_of_isFlat hP.1 po pw, ← val_image_line_of_isFlat hP.1 pu pe, heq]
    have hdiunit : B.diunit hAP = pe :=
      (B.existsUnique_diunit hAP).unique (B.isParallelogram_diunit hAP) hparaP
    have hpo_eq : po = (B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_o hAP
    have hpe_eq : pe = (B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]
      have := B.coordChart_diag hAP (B.eDiag hAP)
      simpa [AffineBase.eDiag, hdiunit] using this
    have hpw_eq : pw = (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_w hAP
    have hpu_eq : pu = (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) := by
      apply (B.coordChart hAP).injective; rw [Equiv.apply_symm_apply]; exact B.coordChart_u hAP
    have hpar_diag : IsParallel
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.oDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, B.eDiag hAP)))
        (line ((B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP))
          ((B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP))) := by
      rw [← hpo_eq, ← hpe_eq, ← hpw_eq, ← hpu_eq, line_comm pw pu]
      exact isParallel_symm ((isParallel_subliner_iff hP.1 pu pw po pe).mpr hbp.2)
    have hee : (B.toTernar hAP).puls (B.eDiag hAP) (B.eDiag hAP) = B.oDiag hAP :=
      (puls_self_eq_zero_iff hAP B (B.eDiag hAP)).mpr hpar_diag
    have hord2 : HasOrderTwo (B.toTernar hAP).puls (B.oDiag hAP) (B.eDiag hAP) :=
      ⟨(B.oDiag_ne_eDiag hAP).symm, hee⟩
    have hLI_all := ((leftInversivePuls_tfae hAffSp).out 1 2).mp hInv.1
    have hLI : IsLeftInversiveOp (B.toTernar hAP).puls := hLI_all P hP B
    have hmk : #(B.diag hAP) = (k : Cardinal.{u}) :=
      (h2.subliner_two hP.1).mk_line (B.isLine_diag hAP)
    have : Finite (B.diag hAP) := by
      rw [← Cardinal.lt_aleph0_iff_finite, hmk]
      exact Cardinal.natCast_lt_aleph0
    have hcard : Nat.card (B.diag hAP) = k := by
      rw [Nat.card, hmk, Cardinal.toNat_natCast]
    have heven_diag : Even (Nat.card (B.diag hAP)) :=
      (exists_hasOrderTwo_iff_even_card (puls_isLoopOp_bool hAP B) (Or.inl hLI)).mp
        ⟨B.eDiag hAP, hord2⟩
    exact hcard ▸ heven_diag
  · intro heven
    have hInvPuls : IsInvertiblePuls X := by
      rw [isInvertiblePuls_iff_forall_ternar_isInvertible hAffSp]
      intro P hP B
      let hAP := isAffinePlane_of_isAffineSpace_isPlane hAffSp hP
      have hLI_all := ((leftInversivePuls_tfae hAffSp).out 1 2).mp hInv.1
      have hLI := hLI_all P hP B
      exact isInvertibleOp_of_left_or_right_inversive (puls_isLoopOp_bool hAP B).1 (Or.inl hLI)
    exact exists_booleanParallelogram_of_isInvertiblePuls_even hAffSp hInvPuls h3 h2 heven

end Liner
