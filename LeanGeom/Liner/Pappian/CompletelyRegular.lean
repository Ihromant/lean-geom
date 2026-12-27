import LeanGeom.Liner.Pappian.ParaPlayfair
import LeanGeom.Liner.Pappian.Affine
import LeanGeom.Liner.Completion

/-!
# Complete Regularity of Pappian Liners (Chapter 21, §21.4)

This file formalizes Lemmas 21.4.6–21.4.9 of *Liner Geometry*:
* `LinerEquiv.isPappian_iff`
* `isFlat_horizon_of_isLong_five_isProjectiveCompletion_isPappian` (Lem 21.4.6, corrected to 5-long)
* `isCompletelyRegular_of_isPappian_isProaffine_isRegular` (Thm 21.4.7, excluding `#X = 10`)
* `pappian_proclus_parallel_axis_of_isCompletelyRegular` (Thm 21.4.8, completely regular plane)
* `pappian_proclus_parallel_axis` (Thm 21.4.8, excluding `#(flatHull (L ∪ L')) = 10`)
* `isPappian_sdiff_hyperplane_spreadCompletion` (Cor 21.4.9)
-/

universe u

namespace Liner

open Cardinal

section Section21_4_Helpers

variable {X : Type u} [Liner X]

/-- `IsPappian` is preserved under liner isomorphisms. -/
theorem LinerEquiv.isPappian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsPappian X ↔ IsPappian Y := by
  have hfwd : ∀ {A B : Type u} [Liner A] [Liner B] (f : LinerEquiv A B),
      IsPappian A → IsPappian B := by
    intro A B _ _ f hPap L L' hconc a b c a' b' c' ha hb hc hab hac hbc
      ha' hb' hc' ha'b' ha'c' hb'c'
    have hL : IsLine (f.symm '' L) := (f.symm.isLine_image_iff L).mpr hconc.1
    have hL' : IsLine (f.symm '' L') := (f.symm.isLine_image_iff L').mpr hconc.2.1
    obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
    have hconc' : Concurrent (f.symm '' L) (f.symm '' L') :=
      Concurrent.of_inter_nonempty_ne hL hL'
        (fun h => ha.2 (by
          have : f.symm a ∈ f.symm '' L' := h ▸ ⟨a, ha.1, rfl⟩
          obtain ⟨u, hu, hu'⟩ := this
          exact f.symm.injective hu' ▸ hu))
        ⟨f.symm o, ⟨o, hoL, rfl⟩, ⟨o, hoL', rfl⟩⟩
    have hmem : ∀ {S T : Set B} {p : B}, p ∈ S \ T →
        f.symm p ∈ (f.symm '' S) \ (f.symm '' T) := fun hp =>
      ⟨⟨_, hp.1, rfl⟩, fun ⟨u, hu, hu'⟩ => hp.2 (f.symm.injective hu' ▸ hu)⟩
    have hres := hPap (f.symm '' L) (f.symm '' L') hconc'
      (f.symm a) (f.symm b) (f.symm c) (f.symm a') (f.symm b') (f.symm c')
      (hmem ha) (hmem hb) (hmem hc)
      (f.symm.injective.ne hab) (f.symm.injective.ne hac) (f.symm.injective.ne hbc)
      (hmem ha') (hmem hb') (hmem hc')
      (f.symm.injective.ne ha'b') (f.symm.injective.ne ha'c') (f.symm.injective.ne hb'c')
    have himg : f.symm '' ((line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
        (line b c' ∩ line b' c)) =
        (line (f.symm a) (f.symm b') ∩ line (f.symm a') (f.symm b)) ∪
        (line (f.symm a) (f.symm c') ∩ line (f.symm a') (f.symm c)) ∪
        (line (f.symm b) (f.symm c') ∩ line (f.symm b') (f.symm c)) := by
      simp only [Set.image_union, Set.image_inter f.symm.injective, f.symm.image_line]
    dsimp only at hres ⊢
    rw [← himg, f.symm.rank_image] at hres
    exact hres
  exact ⟨hfwd e, hfwd e.symm⟩

private lemma isLong_aleph0_of_infinite_threeLong_proclus_plane
    (hInf : Infinite X) (h3 : IsLong X 3) (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) :
    IsLong X ℵ₀ := by
  intro L hL
  by_contra hlt
  push Not at hlt
  have hLne_univ : L ≠ Set.univ := by
    intro h
    have hrk := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    rw [h, hPlane] at hrk
    exact absurd hrk (by norm_num)
  obtain ⟨p, hpL⟩ : ∃ p : X, p ∉ L := by
    by_contra hno; push Not at hno; exact hLne_univ (Set.eq_univ_of_forall hno)
  have hlines_mk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hL (Set.subset_univ _)
    trivial hpL
  have hpar_le : #(parallelLines Set.univ L p) ≤ 1 :=
    Cardinal.mk_le_one_iff_set_subsingleton.mpr
      (hProcl Set.univ L ⟨isFlat_univ, hPlane⟩ hL (Set.subset_univ _) p ⟨trivial, hpL⟩)
  have hlines_fin : (linesInThrough Set.univ p).Finite := by
    rw [← Cardinal.lt_aleph0_iff_set_finite, hlines_mk]
    exact Cardinal.add_lt_aleph0 (lt_of_le_of_lt hpar_le (by norm_num)) hlt
  have hcov : (Set.univ : Set X) ⊆ ⋃ M ∈ linesInThrough Set.univ p, M := by
    intro x _
    by_cases hxp : x = p
    · subst hxp
      obtain ⟨u, _, hup⟩ := hL.exists_ne x
      exact Set.mem_biUnion ⟨⟨x, u, hup.symm, rfl⟩, refl_left x u, Set.subset_univ _⟩
        (refl_left x u)
    · exact Set.mem_biUnion ⟨⟨p, x, Ne.symm hxp, rfl⟩, refl_left p x, Set.subset_univ _⟩
        (refl_right p x)
  have huniv_fin : (Set.univ : Set X).Finite := by
    refine (hlines_fin.biUnion fun M hM => ?_).subset hcov
    rw [← Cardinal.lt_aleph0_iff_set_finite]
    exact lt_of_le_of_lt (mk_line_le_one_add_of_isProclus h3 hProcl hM.1 hL)
      (Cardinal.add_lt_aleph0 (by norm_num) hlt)
  exact Set.infinite_univ huniv_fin

private lemma isBiBolyai_of_isLong_aleph0_isPappian_isProaffine_isRegular_plane
    (hInf : IsLong X ℵ₀) (hPap : IsPappian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) : IsBiBolyai X := by
  have hAP := hasAffinePappus_of_isPappian hPap
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hpar_iff : ∀ {M N : Set X}, IsLine M → IsLine N →
      (IsParallel M N ↔ M = N ∨ M ∩ N = ∅) := fun {M N} hM hN => by
    rw [isParallel_lines_iff h3rk hM hN]
    have hrk : rank (M ∪ N) ≤ 3 := by rw [← hPlane]; exact rank_mono (Set.subset_univ _)
    simp [hrk]
  have hpar_trans : ∀ {M N K : Set X}, IsLine M → IsLine N → IsLine K →
      IsParallel M N → IsParallel N K → IsParallel M K :=
    fun hM hN hK => isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hM hN hK
  have hinter_of_notpar : ∀ {M N : Set X}, IsLine M → IsLine N → ¬ IsParallel M N →
      (M ∩ N).Nonempty := fun hM hN hnot => by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hnot ((hpar_iff hM hN).mpr (Or.inr hempty))
  intro A B hconcAB hABol hBBol L hL _
  apply ((spreadingLine_tfae hPA hReg hL).out 2 3).mpr
  ext x; simp only [Set.mem_univ, iff_true, Set.mem_sUnion]
  by_cases hxL : x ∈ L
  · exact ⟨L, mem_parallelClass_self hL, hxL⟩
  · by_cases hLA : IsParallel L A
    · have hAsp := ((spreadingLine_tfae hPA hReg hconcAB.1).out 2 1).mp hABol
      obtain ⟨M, hM, hxM⟩ := (hAsp.2.1.2 x).exists
      exact ⟨M, ⟨hM.1, hpar_trans hM.1 hconcAB.1 hL hM.2 hLA.symm⟩, hxM⟩
    · by_cases hLB : IsParallel L B
      · have hBsp := ((spreadingLine_tfae hPA hReg hconcAB.2.1).out 2 1).mp hBBol
        obtain ⟨M, hM, hxM⟩ := (hBsp.2.1.2 x).exists
        exact ⟨M, ⟨hM.1, hpar_trans hM.1 hconcAB.2.1 hL hM.2 hLB.symm⟩, hxM⟩
      · have hAsp := ((spreadingLine_tfae hPA hReg hconcAB.1).out 2 1).mp hABol
        have hBsp := ((spreadingLine_tfae hPA hReg hconcAB.2.1).out 2 1).mp hBBol
        have hAB_notpar : ¬ IsParallel A B := fun hpar =>
          hconcAB.ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hconcAB.1)
            (isFlat_of_isLine hconcAB.2.1) hconcAB.2.2.exists).mp hpar)
        -- Pick z ∈ L such that line x z ∦ A and line x z ∦ B
        let IA : Set X := {z ∈ L | IsParallel (line x z) A}
        let IB : Set X := {z ∈ L | IsParallel (line x z) B}
        have hIA_sub : IA.Subsingleton := fun u hu v hv => by
          by_contra huv
          have hpar := hpar_trans ⟨x, u, fun h => hxL (h ▸ hu.1), rfl⟩ hconcAB.1
            ⟨x, v, fun h => hxL (h ▸ hv.1), rfl⟩ hu.2 hv.2.symm
          have heq : line x u = line x v :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line x u) (isFlat_line x v)
              ⟨x, refl_left x u, refl_left x v⟩).mp hpar
          have hLeq : line x u = L := by
            rw [← hL.line_eq hu.1 hv.1 huv]
            exact (line_eq_of_mem (refl_right x u) (heq ▸ refl_right x v) huv).symm
          exact hxL (hLeq ▸ refl_left x u)
        have hIB_sub : IB.Subsingleton := fun u hu v hv => by
          by_contra huv
          have hpar := hpar_trans ⟨x, u, fun h => hxL (h ▸ hu.1), rfl⟩ hconcAB.2.1
            ⟨x, v, fun h => hxL (h ▸ hv.1), rfl⟩ hu.2 hv.2.symm
          have heq : line x u = line x v :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line x u) (isFlat_line x v)
              ⟨x, refl_left x u, refl_left x v⟩).mp hpar
          have hLeq : line x u = L := by
            rw [← hL.line_eq hu.1 hv.1 huv]
            exact (line_eq_of_mem (refl_right x u) (heq ▸ refl_right x v) huv).symm
          exact hxL (hLeq ▸ refl_left x u)
        have hLinf : L.Infinite :=
          Set.infinite_coe_iff.mp (Cardinal.aleph0_le_mk_iff.mp (hInf L hL))
        obtain ⟨z, hzL, hznot⟩ := (hLinf.sdiff (hIA_sub.finite.union hIB_sub.finite)).nonempty
        have hxz_ne : x ≠ z := fun h => hxL (h ▸ hzL)
        have hLxz : IsLine (line x z) := ⟨x, z, hxz_ne, rfl⟩
        have hxz_notA : ¬ IsParallel (line x z) A := fun h => hznot (Or.inl ⟨hzL, h⟩)
        have hxz_notB : ¬ IsParallel (line x z) B := fun h => hznot (Or.inr ⟨hzL, h⟩)
        obtain ⟨Az, ⟨hAz, hAz_par⟩, hzAz⟩ := (hAsp.2.1.2 z).exists
        obtain ⟨Bx, ⟨hBx, hBx_par⟩, hxBx⟩ := (hBsp.2.1.2 x).exists
        have hAz_notpar_Bx : ¬ IsParallel Az Bx := fun hpar =>
          hAB_notpar (hpar_trans hconcAB.1 hAz hconcAB.2.1 hAz_par.symm
            (hpar_trans hAz hBx hconcAB.2.1 hpar hBx_par))
        obtain ⟨y', hy'Az, hy'Bx⟩ := hinter_of_notpar hAz hBx hAz_notpar_Bx
        have hy'x : y' ≠ x := fun h =>
          hxz_notA (hAz.eq_of_mem_two hLxz (h ▸ hy'Az) hzAz (refl_left x z) (refl_right x z)
            hxz_ne ▸ hAz_par)
        have hy'z : y' ≠ z := fun h =>
          hxz_notB (hBx.eq_of_mem_two hLxz hxBx (h ▸ hy'Bx) (refl_left x z) (refl_right x z)
            hxz_ne ▸ hBx_par)
        have hy'_not_xz : y' ∉ line x z := fun hy'_xz =>
          hxz_notB (hBx.eq_of_mem_two hLxz hxBx hy'Bx (refl_left x z) hy'_xz hy'x.symm ▸ hBx_par)
        have hy'_not_L : y' ∉ L := fun hy'L =>
          hLA (hAz.eq_of_mem_two hL hy'Az hzAz hy'L hzL hy'z ▸ hAz_par)
        -- Pick x' ∈ L \ ({z} ∪ Bx ∪ J) where J = {u ∈ L | line u y' ∥ line x z}
        let J : Set X := {u ∈ L | IsParallel (line u y') (line x z)}
        have hJ_sub : J.Subsingleton := fun u hu v hv => by
          by_contra huv
          have hpar := hpar_trans ⟨u, y', fun h => hy'_not_L (h ▸ hu.1), rfl⟩ hLxz
            ⟨v, y', fun h => hy'_not_L (h ▸ hv.1), rfl⟩ hu.2 hv.2.symm
          have heq : line u y' = line v y' :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line u y') (isFlat_line v y')
              ⟨y', refl_right u y', refl_right v y'⟩).mp hpar
          have hLeq : line u y' = L := by
            rw [← hL.line_eq hu.1 hv.1 huv]
            exact (line_eq_of_mem (refl_left u y') (heq ▸ refl_left v y') huv).symm
          exact hy'_not_L (hLeq ▸ refl_right u y')
        have hL_Bx : (L ∩ Bx).Subsingleton := fun u hu v hv => by
          by_contra huv
          exact hLB (hL.eq_of_mem_two hBx hu.1 hv.1 hu.2 hv.2 huv ▸ hBx_par)
        have hbad_x' : (({z} : Set X) ∪ (L ∩ Bx) ∪ J).Finite :=
          ((Set.finite_singleton z).union hL_Bx.finite).union hJ_sub.finite
        obtain ⟨x', hx'L, hx'not⟩ := (hLinf.sdiff hbad_x').nonempty
        have hx'z : x' ≠ z := fun h => hx'not (Or.inl (Or.inl h))
        have hx'_not_Bx : x' ∉ Bx := fun h => hx'not (Or.inl (Or.inr ⟨hx'L, h⟩))
        have hx'y' : x' ≠ y' := fun h => hy'_not_L (h ▸ hx'L)
        have hLx'y' : IsLine (line x' y') := ⟨x', y', hx'y', rfl⟩
        have hx'y'_notpar_xz : ¬ IsParallel (line x' y') (line x z) :=
          fun h => hx'not (Or.inr ⟨hx'L, h⟩)
        obtain ⟨o, ho_xz, ho_x'y'⟩ := hinter_of_notpar hLxz hLx'y' (fun h => hx'y'_notpar_xz h.symm)
        have hconc_oxz : Concurrent (line x z) (line x' y') :=
          Concurrent.of_inter_nonempty_ne hLxz hLx'y'
            (fun h => hy'_not_xz (h ▸ refl_right x' y')) ⟨o, ho_xz, ho_x'y'⟩
        have hx'x : x' ≠ x := fun h => hxL (h ▸ hx'L)
        have hx'_not_xz : x' ∉ line x z := fun hx'_xz =>
          hxL (hL.eq_of_mem_two hLxz hx'L hzL hx'_xz (refl_right x z) hx'z ▸ refl_left x z)
        have hox : o ≠ x := fun h =>
          hx'_not_Bx (hBx.eq_of_mem_two hLx'y' hxBx hy'Bx (h ▸ ho_x'y') (refl_right x' y')
            hy'x.symm ▸ refl_left x' y')
        have hoz : o ≠ z := fun h =>
          hy'_not_L (hL.eq_of_mem_two hLx'y' hx'L hzL (refl_left x' y') (h ▸ ho_x'y') hx'z ▸
            refl_right x' y')
        -- Bx' through x' parallel to B
        obtain ⟨Bx', ⟨hBx', hBx'_par⟩, hx'Bx'⟩ := (hBsp.2.1.2 x').exists
        have hBx'_notpar_xz : ¬ IsParallel Bx' (line x z) := fun hpar =>
          hxz_notB (hpar_trans hLxz hBx' hconcAB.2.1 hpar.symm hBx'_par)
        obtain ⟨y, hy_xz, hy_Bx'⟩ := hinter_of_notpar hLxz hBx' (fun h => hBx'_notpar_xz h.symm)
        have hBx'_disj_Bx : Bx' ∩ Bx = ∅ := by
          have hne : Bx' ≠ Bx := fun h => hx'_not_Bx (h ▸ hx'Bx')
          have hpar := hpar_trans hBx' hconcAB.2.1 hBx hBx'_par hBx_par.symm
          exact ((hpar_iff hBx' hBx).mp hpar).resolve_left hne
        have hyx : y ≠ x := fun h => not_mem_of_inter_eq_empty hBx'_disj_Bx (h ▸ hy_Bx') hxBx
        have hyz : y ≠ z := fun h =>
          hLB (hL.eq_of_mem_two hBx' hx'L hzL hx'Bx' (h ▸ hy_Bx') hx'z ▸ hBx'_par)
        have hyo : y ≠ o := fun h => by
          have hBx'_eq : Bx' = line x' y' :=
            hBx'.eq_of_mem_two hLx'y' hx'Bx' (h ▸ hy_Bx') (refl_left x' y') ho_x'y'
              (fun h' => hx'_not_xz (h' ▸ ho_xz))
          exact not_mem_of_inter_eq_empty hBx'_disj_Bx (hBx'_eq ▸ refl_right x' y') hy'Bx
        have hy_not_x'y' : y ∉ line x' y' := fun hy_in =>
          hyo (hconc_oxz.2.2.choose_spec.2 y ⟨hy_xz, hy_in⟩ |>.trans
            (hconc_oxz.2.2.choose_spec.2 o ⟨ho_xz, ho_x'y'⟩).symm)
        -- Ay through y parallel to A
        obtain ⟨Ay, ⟨hAy, hAy_par⟩, hyAy⟩ := (hAsp.2.1.2 y).exists
        have hAy_notpar_x'y' : ¬ IsParallel Ay (line x' y') := fun hpar => by
          have hpar2 := hpar_trans hAz hconcAB.1 hLx'y' hAz_par
            (hpar_trans hconcAB.1 hAy hLx'y' hAy_par.symm hpar)
          have heq : Az = line x' y' :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hAz) (isFlat_line x' y')
              ⟨y', hy'Az, refl_right x' y'⟩).mp hpar2
          exact hy'_not_L (hL.eq_of_mem_two hAz hx'L hzL (heq ▸ refl_left x' y') hzAz hx'z ▸ hy'Az)
        obtain ⟨z', hz'Ay, hz'x'y'⟩ := hinter_of_notpar hAy hLx'y' hAy_notpar_x'y'
        have hy_not_Az : y ∉ Az := fun hyAz =>
          hxz_notA (hAz.eq_of_mem_two hLxz hyAz hzAz hy_xz (refl_right x z) hyz ▸ hAz_par)
        have hAy_disj_Az : Ay ∩ Az = ∅ := by
          have hne : Ay ≠ Az := fun h => hy_not_Az (h ▸ hyAy)
          have hpar := hpar_trans hAy hconcAB.1 hAz hAy_par hAz_par.symm
          exact ((hpar_iff hAy hAz).mp hpar).resolve_left hne
        have hz'y' : z' ≠ y' := fun h => not_mem_of_inter_eq_empty hAy_disj_Az (h ▸ hz'Ay) hy'Az
        have hz'x' : z' ≠ x' := by
          intro h; subst h
          have hBx'_Ay : Bx' = Ay :=
            hBx'.eq_of_mem_two hAy hx'Bx' hy_Bx' hz'Ay hyAy
              (fun h' => hx'_not_xz (h' ▸ hy_xz))
          exact hAB_notpar (hpar_trans hconcAB.1 hAy hconcAB.2.1 hAy_par.symm
            (hBx'_Ay ▸ hBx'_par))
        have hz'_not_xz : z' ∉ line x z := fun hz'_xz => by
          have hyz' : y ≠ z' := fun h => hy_not_x'y' (h ▸ hz'x'y')
          exact hxz_notA (hAy.eq_of_mem_two hLxz hyAy hz'Ay hy_xz hz'_xz hyz' ▸ hAy_par)
        -- Apply Affine Pappus Axiom to (z, y, x) on line x z and (x', y', z') on line x' y'
        have hx_not_x'y' : x ∉ line x' y' := fun hx_in =>
          hox (hconc_oxz.2.2.choose_spec.2 x ⟨refl_left x z, hx_in⟩ |>.trans
            (hconc_oxz.2.2.choose_spec.2 o ⟨ho_xz, ho_x'y'⟩).symm).symm
        have hz_not_x'y' : z ∉ line x' y' := fun hz_in =>
          hoz (hconc_oxz.2.2.choose_spec.2 z ⟨refl_right x z, hz_in⟩ |>.trans
            (hconc_oxz.2.2.choose_spec.2 o ⟨ho_xz, ho_x'y'⟩).symm).symm
        have hzy'_Az : line z y' = Az := hAz.line_eq hzAz hy'Az hy'z.symm
        have hx'y_Bx' : line x' y = Bx' :=
          hBx'.line_eq hx'Bx' hy_Bx' (fun h => hx'_not_xz (h ▸ hy_xz))
        have hyz'_Ay : line y z' = Ay := hAy.line_eq hyAy hz'Ay (fun h => hz'_not_xz (h ▸ hy_xz))
        have hy'x_Bx : line y' x = Bx := hBx.line_eq hy'Bx hxBx hy'x
        have hzx'_L : line z x' = L := hL.line_eq hzL hx'L hx'z.symm
        have hdisj_L : line x z' ∩ line x' z = ∅ :=
          hAP (line x z) (line x' y') hconc_oxz x y z x' y' z'
            ⟨refl_left x z, hx_not_x'y'⟩ ⟨hy_xz, hy_not_x'y'⟩ ⟨refl_right x z, hz_not_x'y'⟩
            hyx.symm hxz_ne hyz
            ⟨refl_left x' y', hx'_not_xz⟩ ⟨refl_right x' y', hy'_not_xz⟩ ⟨hz'x'y', hz'_not_xz⟩
            hx'y' hz'x'.symm hz'y'.symm
            (by rw [line_comm x y', hy'x_Bx, hx'y_Bx', Set.inter_comm]; exact hBx'_disj_Bx)
            (by rw [hyz'_Ay, line_comm y' z, hzy'_Az]; exact hAy_disj_Az)
        have hxz'_ne : x ≠ z' := fun h => hz'_not_xz (h ▸ refl_left x z)
        have hLxz' : IsLine (line x z') := ⟨x, z', hxz'_ne, rfl⟩
        have hx'z_L : line x' z = L := hL.line_eq hx'L hzL hx'z
        exact ⟨line x z', ⟨hLxz', (hpar_iff hLxz' hL).mpr (Or.inr (hx'z_L ▸ hdisj_L))⟩,
          refl_left x z'⟩

/-- **Lemma 21.4.6 (corrected to 5-long).** For every 5-long projective completion `Y` of a
Pappian liner `X`, the horizon `Y \ X` is flat in `Y`. -/
theorem isFlat_horizon_of_isLong_five_isProjectiveCompletion_isPappian
    {Y : Type u} [Liner Y] {S : Set Y}
    (hPC : IsProjectiveCompletion S) (h5 : IsLong Y 5) (hPap : IsPappian S) :
    IsFlat (Set.univ \ S : Set Y) := by
  have hProj : IsProjective Y := hPC.2.1
  have hRk : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProj).1
  have h3rk : IsKRanked Y 3 := hRk.isKRanked 3
  let H : Set Y := Set.univ \ S
  intro x hxH y hyH z hz_xy
  by_cases hzx : z = x
  · exact hzx ▸ hxH
  by_cases hzy : z = y
  · exact hzy ▸ hyH
  have hxy : x ≠ y := by
    intro h; subst h; rw [line_self] at hz_xy; exact hzx hz_xy
  have hLxy : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
  obtain ⟨a, ha_not⟩ : ∃ a : Y, a ∉ flatHull H := by
    by_contra hno; push Not at hno
    exact hPC.1.2 (Set.eq_univ_of_forall hno)
  have ha_not_xy : a ∉ line x y := fun h =>
    ha_not (flatHull_mono (by rintro u (rfl | rfl) <;> assumption) (flatHull_pair x y ▸ h))
  let P : Set Y := flatHull (insert a (line x y))
  have hP : IsPlane P := isPlane_flatHull_insert hLxy ha_not_xy
  have haP : a ∈ P := subset_flatHull _ (Set.mem_insert a _)
  have hxP : x ∈ P := subset_flatHull _ (Set.mem_insert_of_mem a (refl_left x y))
  have hyP : y ∈ P := subset_flatHull _ (Set.mem_insert_of_mem a (refl_right x y))
  have hzP : z ∈ P := subset_flatHull _ (Set.mem_insert_of_mem a hz_xy)
  have hsubP : ∀ {u v : Y}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
  have hP_inter_H : P ∩ flatHull H = line x y := by
    have hsub1 : line x y ⊆ P ∩ flatHull H :=
      Set.subset_inter (Set.Subset.trans (Set.subset_insert a _) (subset_flatHull _))
        (flatHull_pair x y ▸ flatHull_minimal (isFlat_flatHull H)
          (Set.pair_subset (subset_flatHull _ hxH) (subset_flatHull _ hyH)))
    have hfl : IsFlat (P ∩ flatHull H) := fun u hu v hv w hw =>
      ⟨hP.1 u hu.1 v hv.1 hw, isFlat_flatHull H u hu.2 v hv.2 hw⟩
    have hneP : P ∩ flatHull H ≠ P := fun h => ha_not ((h ▸ haP).2)
    have hrk_lt : rank (P ∩ flatHull H) < 3 := by
      apply lt_of_le_of_ne (hP.2 ▸ rank_mono Set.inter_subset_left)
      intro heq
      exact hneP (h3rk _ _ hfl hP.1 Set.inter_subset_left (heq.trans hP.2.symm)
        (by rw [heq]; norm_num) (le_of_eq heq))
    have hrk_eq : rank (P ∩ flatHull H) = 2 := by
      have hge : (2 : Cardinal.{u}) ≤ rank (P ∩ flatHull H) := by
        rw [← ((isLine_iff_isFlat_and_rank_eq_two _).mp hLxy).2]
        exact rank_mono hsub1
      exact cardinal_eq_nat_of_le_of_lt hge (by simpa using hrk_lt)
    exact (h3rk _ _ (isFlat_line x y) hfl hsub1
      (((isLine_iff_isFlat_and_rank_eq_two _).mp hLxy).2.trans hrk_eq.symm)
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hLxy).2]; norm_num)
      (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hLxy).2]; norm_num)).symm
  have hmemS_of_not_xy : ∀ {p : Y}, p ∈ P → p ∉ line x y → p ∈ S := by
    intro p hpP hp_xy
    by_contra hpS
    exact hp_xy (hP_inter_H ▸ ⟨hpP, subset_flatHull H ⟨trivial, hpS⟩⟩)
  obtain ⟨w, hw_xy, hwx, hwy, hwz⟩ : ∃ w ∈ line x y, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    by_contra hno; push Not at hno
    have hsub : line x y ⊆ ({x, y, z} : Set Y) := fun u hu => by
      by_cases h1 : u = x; · exact Or.inl h1
      by_cases h2 : u = y; · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr (hno u hu h1 h2))
    have hle : #(line x y) ≤ 3 :=
      le_trans (Cardinal.mk_le_mk_of_subset hsub) (mk_triple_le_three _ _ _)
    exact absurd (le_trans (h5 _ hLxy) hle) (by norm_num)
  have hwP : w ∈ P := subset_flatHull _ (Set.mem_insert_of_mem a hw_xy)
  have haw : a ≠ w := fun h => ha_not_xy (h ▸ hw_xy)
  obtain ⟨o, ho_aw, hoa, how⟩ :=
    exists_third_point_of_three_le_mk (le_trans (by norm_num) (h5 _ ⟨a, w, haw, rfl⟩))
  have hoP : o ∈ P := hsubP haP hwP ho_aw
  have ho_not_xy : o ∉ line x y := fun ho_xy =>
    ha_not_xy (line_eq_of_mem ho_xy hw_xy how ▸ line_eq_of_mem ho_aw (refl_right a w) how ▸
      refl_left a w)
  have hax : a ≠ x := fun h => ha_not_xy (h ▸ refl_left x y)
  have hay : a ≠ y := fun h => ha_not_xy (h ▸ refl_right x y)
  have haz : a ≠ z := fun h => ha_not_xy (h ▸ hz_xy)
  have h_not_oa : ∀ u ∈ line x y, u ≠ w → u ∉ line o a := by
    intro u hu huw hu_oa
    have h1 : line o a = line a w := by
      rw [line_comm o a]; exact line_eq_of_mem (refl_left a w) ho_aw hoa.symm
    have h2 : line a w = line x y :=
      (line_eq_of_mem (h1 ▸ hu_oa) (refl_right a w) huw).symm.trans (line_eq_of_mem hu hw_xy huw)
    exact ha_not_xy (h2 ▸ refl_left a w)
  have hx_not_oa : x ∉ line o a := h_not_oa x (refl_left x y) hwx.symm
  have hy_not_oa : y ∉ line o a := h_not_oa y (refl_right x y) hwy.symm
  have hz_not_oa : z ∉ line o a := h_not_oa z hz_xy hwz.symm
  have hoy : o ≠ y := fun h => ho_not_xy (h ▸ refl_right x y)
  have hoz : o ≠ z := fun h => ho_not_xy (h ▸ hz_xy)
  have ho_not_ax : o ∉ line a x := fun ho_ax =>
    hx_not_oa (line_eq_of_mem ho_ax (refl_left a x) hoa ▸ refl_right a x)
  obtain ⟨b', hb'_ax, hb'a, hb'x, hb'_not_oy, hb'_not_oz⟩ :
      ∃ b' ∈ line a x, b' ≠ a ∧ b' ≠ x ∧ b' ∉ line o y ∧ b' ∉ line o z := by
    by_contra hno; push Not at hno
    have hsub_oy : (line a x ∩ line o y).Subsingleton := fun u hu v hv => by
      by_contra huv
      have heq : line a x = line o y :=
        (line_eq_of_mem hu.1 hv.1 huv).symm.trans (line_eq_of_mem hu.2 hv.2 huv)
      exact ho_not_ax (heq.symm ▸ refl_left o y)
    have hsub_oz : (line a x ∩ line o z).Subsingleton := fun u hu v hv => by
      by_contra huv
      have heq : line a x = line o z :=
        (line_eq_of_mem hu.1 hv.1 huv).symm.trans (line_eq_of_mem hu.2 hv.2 huv)
      exact ho_not_ax (heq.symm ▸ refl_left o z)
    have hle : #(line a x) ≤ 4 := by
      have hcov : line a x ⊆ ({a, x} : Set Y) ∪ (line a x ∩ line o y) ∪ (line a x ∩ line o z) := by
        intro u hu
        by_cases h1 : u = a; · exact Or.inl (Or.inl (Or.inl h1))
        by_cases h2 : u = x; · exact Or.inl (Or.inl (Or.inr h2))
        by_cases h3 : u ∈ line o y; · exact Or.inl (Or.inr ⟨hu, h3⟩)
        exact Or.inr ⟨hu, hno u hu h1 h2 h3⟩
      calc #(line a x) ≤ #((({a, x} : Set Y) ∪ (line a x ∩ line o y) ∪
            (line a x ∩ line o z) : Set Y)) :=
            Cardinal.mk_le_mk_of_subset hcov
        _ ≤ #((({a, x} : Set Y) ∪ (line a x ∩ line o y) : Set Y)) +
            #((line a x ∩ line o z : Set Y)) :=
            Cardinal.mk_union_le _ _
        _ ≤ (#({a, x} : Set Y) + #((line a x ∩ line o y : Set Y))) +
            #((line a x ∩ line o z : Set Y)) :=
            add_le_add (Cardinal.mk_union_le _ _) le_rfl
        _ ≤ (2 + 1) + 1 := add_le_add (add_le_add (mk_pair_le_two a x)
            (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub_oy))
            (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub_oz)
        _ = 4 := by norm_num
    exact absurd (le_trans (h5 _ ⟨a, x, hax, rfl⟩) hle) (by norm_num)
  have hb'P : b' ∈ P := hsubP haP hxP hb'_ax
  have hb'_not_xy : b' ∉ line x y := fun hb'_xy =>
    ha_not_xy (line_eq_of_mem hb'_xy (refl_left x y) hb'x ▸
      line_eq_of_mem hb'_ax (refl_right a x) hb'x ▸ refl_left a x)
  have hb'o : b' ≠ o := fun h => ho_not_ax (h ▸ hb'_ax)
  have hb'y : b' ≠ y := fun h => hb'_not_xy (h ▸ refl_right x y)
  have hx_not_ob' : x ∉ line o b' := fun hx_ob' => by
    have h1 : line o b' = line a x :=
      (line_eq_of_mem (refl_right o b') hx_ob' hb'x).symm.trans
        (line_eq_of_mem hb'_ax (refl_right a x) hb'x)
    exact ho_not_ax (h1 ▸ refl_left o b')
  have hy_not_ob' : y ∉ line o b' := fun hy_ob' =>
    hb'_not_oy (line_eq_of_mem (refl_left o b') hy_ob' hoy ▸ refl_right o b')
  have hz_not_ob' : z ∉ line o b' := fun hz_ob' =>
    hb'_not_oz (line_eq_of_mem (refl_left o b') hz_ob' hoz ▸ refl_right o b')
  obtain ⟨c, hc_oa, hc_yb'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨o, a, hoa, rfl⟩ ⟨y, b', hb'y.symm, rfl⟩ (hsubP hoP haP) (hsubP hyP hb'P)
  have hcP : c ∈ P := hsubP hoP haP hc_oa
  have hc_not_xy : c ∉ line x y := fun hc_xy => by
    have hcy : c = y := by
      by_contra hne
      have h1 : line y b' = line x y :=
        (line_eq_of_mem (refl_left y b') hc_yb' (Ne.symm hne)).symm.trans
          (line_eq_of_mem (refl_right x y) hc_xy (Ne.symm hne))
      exact hb'_not_xy (h1 ▸ refl_right y b')
    exact hy_not_oa (hcy ▸ hc_oa)
  obtain ⟨c', hc'_za, hc'_ob'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨z, a, haz.symm, rfl⟩ ⟨o, b', hb'o.symm, rfl⟩ (hsubP hzP haP) (hsubP hoP hb'P)
  have hc'P : c' ∈ P := hsubP hzP haP hc'_za
  have hc'_not_xy : c' ∉ line x y := fun hc'_xy => by
    have hc'z : c' = z := by
      by_contra hne
      have h1 : line z a = line x y :=
        (line_eq_of_mem (refl_left z a) hc'_za (Ne.symm hne)).symm.trans
          (line_eq_of_mem hz_xy hc'_xy (Ne.symm hne))
      exact ha_not_xy (h1 ▸ refl_right z a)
    exact hz_not_ob' (hc'z ▸ hc'_ob')
  have hc'y : c' ≠ y := fun h => hc'_not_xy (h ▸ refl_right x y)
  obtain ⟨b, hb_oa, hb_yc'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨o, a, hoa, rfl⟩ ⟨y, c', hc'y.symm, rfl⟩ (hsubP hoP haP) (hsubP hyP hc'P)
  have hbP : b ∈ P := hsubP hoP haP hb_oa
  have hb_not_xy : b ∉ line x y := fun hb_xy => by
    have hby : b = y := by
      by_contra hne
      have h1 : line y c' = line x y :=
        (line_eq_of_mem (refl_left y c') hb_yc' (Ne.symm hne)).symm.trans
          (line_eq_of_mem (refl_right x y) hb_xy (Ne.symm hne))
      exact hc'_not_xy (h1 ▸ refl_right y c')
    exact hy_not_oa (hby ▸ hb_oa)
  have hbx : b ≠ x := fun h => hb_not_xy (h ▸ refl_left x y)
  obtain ⟨a', ha'_bx, ha'_ob'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨b, x, hbx, rfl⟩ ⟨o, b', hb'o.symm, rfl⟩ (hsubP hbP hxP) (hsubP hoP hb'P)
  have ha'P : a' ∈ P := hsubP hoP hb'P ha'_ob'
  have ha'_not_xy : a' ∉ line x y := fun ha'_xy => by
    have ha'x : a' = x := by
      by_contra hne
      have h1 : line b x = line x y :=
        (line_eq_of_mem ha'_bx (refl_right b x) hne).symm.trans
          (line_eq_of_mem ha'_xy (refl_left x y) hne)
      exact hb_not_xy (h1 ▸ refl_left b x)
    exact hx_not_ob' (ha'x ▸ ha'_ob')
  have hoS : o ∈ S := hmemS_of_not_xy hoP ho_not_xy
  have haS : a ∈ S := hmemS_of_not_xy haP ha_not_xy
  have hbS : b ∈ S := hmemS_of_not_xy hbP hb_not_xy
  have hcS : c ∈ S := hmemS_of_not_xy hcP hc_not_xy
  have ha'S : a' ∈ S := hmemS_of_not_xy ha'P ha'_not_xy
  have hb'S : b' ∈ S := hmemS_of_not_xy hb'P hb'_not_xy
  have hc'S : c' ∈ S := hmemS_of_not_xy hc'P hc'_not_xy
  have ha_not_ob' : a ∉ line o b' := fun ha_ob' => by
    have h1 : line o b' = line a x :=
      (line_eq_of_mem ha_ob' (refl_right o b') hb'a.symm).symm.trans
        (line_eq_of_mem (refl_left a x) hb'_ax hb'a.symm)
    exact ho_not_ax (h1 ▸ refl_left o b')
  have hoa_ne_ob' : line o a ≠ line o b' := fun h => ha_not_ob' (h ▸ refl_right o a)
  have hc'o : c' ≠ o := fun h => hz_not_oa (by
    have h1 : line z a = line o a := by
      rw [line_comm o a]; exact (line_eq_of_mem (refl_right z a) (h ▸ hc'_za) hoa.symm).symm
    exact h1 ▸ refl_left z a)
  have hbo : b ≠ o := fun h => hy_not_ob' (by
    have h1 : line y c' = line o b' :=
      (line_eq_of_mem (h ▸ hb_yc') (refl_right y c') hc'o.symm).symm.trans
        (line_eq_of_mem (refl_left o b') hc'_ob' hc'o.symm)
    exact h1 ▸ refl_left y c')
  have hco : c ≠ o := fun h => hy_not_ob' (by
    have h1 : line y b' = line o b' :=
      (line_eq_of_mem (h ▸ hc_yb') (refl_right y b') hb'o.symm).symm
    exact h1 ▸ refl_left y b')
  have ha'o : a' ≠ o := fun h => hx_not_oa (by
    have h1 : line b x = line o a :=
      (line_eq_of_mem (h ▸ ha'_bx) (refl_left b x) hbo.symm).symm.trans
        (line_eq_of_mem (refl_left o a) hb_oa hbo.symm)
    exact h1 ▸ refl_right b x)
  have hnot_ob' : ∀ u ∈ line o a, u ≠ o → u ∉ line o b' := fun u hu huo hu' =>
    hoa_ne_ob' ((line_eq_of_mem (refl_left o a) hu huo.symm).symm.trans
      (line_eq_of_mem (refl_left o b') hu' huo.symm))
  have hnot_oa : ∀ u ∈ line o b', u ≠ o → u ∉ line o a := fun u hu huo hu' =>
    hnot_ob' u hu' huo hu
  have hab : a ≠ b := fun h => ha_not_xy (by
    have hc'a : c' ≠ a := fun h' => ha_not_ob' (h' ▸ hc'_ob')
    have h1 : line z a = line y c' :=
      (line_eq_of_mem hc'_za (refl_right z a) hc'a).symm.trans
        (line_eq_of_mem (refl_right y c') (h ▸ hb_yc') hc'a)
    have h2 : line z a = line x y :=
      (line_eq_of_mem (refl_left z a) (h1.symm ▸ refl_left y c') hzy).symm.trans
        (line_eq_of_mem hz_xy (refl_right x y) hzy)
    exact h2 ▸ refl_right z a)
  have hac : a ≠ c := fun h => ha_not_xy (by
    have h1 : line a x = line y b' :=
      (line_eq_of_mem (refl_left a x) hb'_ax hb'a.symm).symm.trans
        (line_eq_of_mem (h ▸ hc_yb') (refl_right y b') hb'a.symm)
    have h2 : line a x = line x y :=
      (line_eq_of_mem (refl_right a x) (h1.symm ▸ refl_left y b') hxy).symm
    exact h2 ▸ refl_left a x)
  have hb'c' : b' ≠ c' := fun h => ha_not_xy (by
    have h1 : line a x = line z a :=
      (line_eq_of_mem (refl_left a x) hb'_ax hb'a.symm).symm.trans
        (line_eq_of_mem (refl_right z a) (h ▸ hc'_za) hb'a.symm)
    have h2 : line z a = line x y :=
      (line_eq_of_mem (refl_left z a) (h1 ▸ refl_right a x) hzx).symm.trans
        (line_eq_of_mem hz_xy (refl_left x y) hzx)
    exact h2 ▸ refl_right z a)
  have hbc : b ≠ c := fun h => hy_not_ob' (by
    have hby : b ≠ y := fun h' => hb_not_xy (h' ▸ refl_right x y)
    have h1 : line y c' = line y b' :=
      (line_eq_of_mem (refl_left y c') hb_yc' hby.symm).symm.trans
        (line_eq_of_mem (refl_left y b') (h ▸ hc_yb') hby.symm)
    have h2 : line y c' = line o b' :=
      (line_eq_of_mem (h1.symm ▸ refl_right y b') (refl_right y c') hb'c').symm.trans
        (line_eq_of_mem (refl_right o b') hc'_ob' hb'c')
    exact h2 ▸ refl_left y c')
  have ha'b' : a' ≠ b' := fun h => hab (by
    have h1 : line a x = line b x :=
      (line_eq_of_mem hb'_ax (refl_right a x) hb'x).symm.trans
        (line_eq_of_mem (h ▸ ha'_bx) (refl_right b x) hb'x)
    by_contra hne
    exact hx_not_oa ((line_eq_of_mem (refl_right o a) hb_oa hne).symm.trans
      (line_eq_of_mem (refl_left a x) (h1.symm ▸ refl_left b x) hne) ▸ refl_right a x))
  have ha'c' : a' ≠ c' := fun h => hc'_not_xy (by
    have hbc' : b ≠ c' := fun h' => hnot_ob' b hb_oa hbo (h' ▸ hc'_ob')
    have h1 : line b x = line y c' :=
      (line_eq_of_mem (refl_left b x) (h ▸ ha'_bx) hbc').symm.trans
        (line_eq_of_mem hb_yc' (refl_right y c') hbc')
    have h2 : line y c' = line x y :=
      (line_eq_of_mem (h1 ▸ refl_right b x) (refl_left y c') hxy).symm
    exact h2 ▸ refl_right y c')
  have hAP := hasAffinePappus_of_isPappian hPap
  let Lo : Set S := line ⟨o, hoS⟩ ⟨a, haS⟩
  let Lo' : Set S := line ⟨o, hoS⟩ ⟨b', hb'S⟩
  have hconcS : Concurrent Lo Lo' :=
    Concurrent.of_inter_nonempty_ne
      ⟨⟨o, hoS⟩, ⟨a, haS⟩, fun h => hoa (congrArg Subtype.val h), rfl⟩
      ⟨⟨o, hoS⟩, ⟨b', hb'S⟩, fun h => hb'o.symm (congrArg Subtype.val h), rfl⟩
      (fun h => by
        have haLo' : (⟨a, haS⟩ : S) ∈ Lo' :=
          h ▸ (refl_right (⟨o, hoS⟩ : S) ⟨a, haS⟩ : (⟨a, haS⟩ : S) ∈ Lo)
        exact ha_not_ob' haLo')
      ⟨⟨o, hoS⟩, refl_left _ _, refl_left _ _⟩
  have hab'_ax : line a b' = line a x := line_eq_of_mem (refl_left a x) hb'_ax hb'a.symm
  have ha'b_bx : line a' b = line b x := by
    rw [line_comm a' b]
    exact line_eq_of_mem (refl_left b x) ha'_bx (fun h => hnot_ob' b hb_oa hbo (h ▸ ha'_ob'))
  have hbc'_yc' : line b c' = line y c' :=
    line_eq_of_mem hb_yc' (refl_right y c') (fun h => hnot_ob' b hb_oa hbo (h ▸ hc'_ob'))
  have hb'c_yb' : line b' c = line y b' := by
    rw [line_comm b' c]
    exact line_eq_of_mem hc_yb' (refl_right y b')
      (fun h => hnot_ob' c hc_oa hco (h ▸ refl_right o b'))
  have hac'_za : line a c' = line z a :=
    line_eq_of_mem (refl_right z a) hc'_za (fun h => ha_not_ob' (h ▸ hc'_ob'))
  have hdisj_ab : line (⟨a, haS⟩ : S) ⟨b', hb'S⟩ ∩ line ⟨a', ha'S⟩ ⟨b, hbS⟩ = ∅ := by
    ext u; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hu1, hu2⟩
    have hu1' : u.1 ∈ line a x := hab'_ax ▸ hu1
    have hu2' : u.1 ∈ line b x := ha'b_bx ▸ hu2
    have hux : u.1 = x := by
      by_contra hne
      have h1 : line a x = line b x :=
        (line_eq_of_mem hu1' (refl_right a x) hne).symm.trans
          (line_eq_of_mem hu2' (refl_right b x) hne)
      exact hx_not_oa ((line_eq_of_mem (refl_right o a) hb_oa hab).symm.trans
        (line_eq_of_mem (refl_left a x) (h1.symm ▸ refl_left b x) hab) ▸ refl_right a x)
    exact hxH.2 (hux ▸ u.2)
  have hdisj_bc : line (⟨b, hbS⟩ : S) ⟨c', hc'S⟩ ∩ line ⟨b', hb'S⟩ ⟨c, hcS⟩ = ∅ := by
    ext u; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨hu1, hu2⟩
    have hu1' : u.1 ∈ line y c' := hbc'_yc' ▸ hu1
    have hu2' : u.1 ∈ line y b' := hb'c_yb' ▸ hu2
    have huy : u.1 = y := by
      by_contra hne
      have h1 : line y c' = line y b' :=
        (line_eq_of_mem (refl_left y c') hu1' (Ne.symm hne)).symm.trans
          (line_eq_of_mem (refl_left y b') hu2' (Ne.symm hne))
      exact hy_not_ob' ((line_eq_of_mem (h1.symm ▸ refl_right y b')
        (refl_right y c') hb'c').symm.trans
        (line_eq_of_mem (refl_right o b') hc'_ob' hb'c') ▸ refl_left y c')
    exact hyH.2 (huy ▸ u.2)
  have hdisj_ac : line (⟨a, haS⟩ : S) ⟨c', hc'S⟩ ∩ line ⟨a', ha'S⟩ ⟨c, hcS⟩ = ∅ :=
    hAP Lo Lo' hconcS ⟨a, haS⟩ ⟨b, hbS⟩ ⟨c, hcS⟩ ⟨a', ha'S⟩ ⟨b', hb'S⟩ ⟨c', hc'S⟩
      ⟨refl_right _ _, ha_not_ob'⟩ ⟨hb_oa, hnot_ob' b hb_oa hbo⟩ ⟨hc_oa, hnot_ob' c hc_oa hco⟩
      (fun h => hab (congrArg Subtype.val h))
      (fun h => hac (congrArg Subtype.val h))
      (fun h => hbc (congrArg Subtype.val h))
      ⟨ha'_ob', hnot_oa a' ha'_ob' ha'o⟩ ⟨refl_right _ _, hnot_oa b' (refl_right o b') hb'o⟩
      ⟨hc'_ob', hnot_oa c' hc'_ob' hc'o⟩
      (fun h => ha'b' (congrArg Subtype.val h))
      (fun h => ha'c' (congrArg Subtype.val h))
      (fun h => hb'c' (congrArg Subtype.val h))
      hdisj_ab hdisj_bc
  obtain ⟨p, hp1, hp2⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨a, c', fun h => ha_not_ob' (h ▸ hc'_ob'), rfl⟩
    ⟨a', c, fun h => hnot_ob' c hc_oa hco (h ▸ ha'_ob'), rfl⟩
    (hsubP haP hc'P) (hsubP ha'P hcP)
  have hpH : p ∈ H := by
    refine ⟨trivial, fun hpS => ?_⟩
    exact not_mem_of_inter_eq_empty hdisj_ac (x := ⟨p, hpS⟩) hp1 hp2
  have hp_za : p ∈ line z a := hac'_za ▸ hp1
  have hp_xy : p ∈ line x y := hP_inter_H ▸ ⟨hsubP hzP haP hp_za, subset_flatHull H hpH⟩
  have hpz : p = z := by
    by_contra hne
    have h1 : line z a = line x y :=
      (line_eq_of_mem (refl_left z a) hp_za (Ne.symm hne)).symm.trans
        (line_eq_of_mem hz_xy hp_xy (Ne.symm hne))
    exact ha_not_xy (h1 ▸ refl_right z a)
  exact hpz ▸ hpH

/-- **Theorem 21.4.7 (with `#X ≠ 10`).** Every Pappian proaffine regular liner `X` with `#X ≠ 10`
is completely regular. (The unique 10-point exception is `PG(2, 3) \ {x, y, w}`.) -/
theorem isCompletelyRegular_of_isPappian_isProaffine_isRegular
    (hPap : IsPappian X) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hnot10 : #X ≠ 10) : IsCompletelyRegular X := by
  have hProcl : IsProclus X :=
    ((proclus_tfae (X := X)).out 2 1).mp
      (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
  by_cases hProj : IsProjective X
  · have h3rk : IsKRanked X 3 :=
      (isRanked_and_hasExchange_of_isProjective hProj).1.isKRanked 3
    by_cases hrk2 : rank (Set.univ : Set X) = 2
    · exact isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg
        (by rw [hrk2]; norm_num)
    · have : IsEmpty (Boundary X) := isEmpty_boundary_of_isProjective_of_rank_ne_two hProj hrk2
      let := spreadCompletionLiner h3rk
      refine ⟨h3rk, (regularity_invariance (spreadCompletionEquivSelfOfIsEmpty h3rk) 0).2.1.mp
        (isStronglyRegular_of_isProjective hProj)⟩
  · by_cases hrk3 : rank (Set.univ : Set X) ≠ 3
    · exact isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk3
    · push Not at hrk3
      have hPlane : IsPlaneLiner X := hrk3
      by_cases h3 : IsLong X 3
      · by_cases hfin : Finite X
        · -- Finite 3-long Proclus plane: use Thm 8.4.6 + Lem 21.4.6
          obtain ⟨Y, instY, S, ⟨e⟩, hPC⟩ :=
            hasProjectiveCompletion_of_finite_proaffine_regular hProj hPA hReg
          let := instY
          have hPapS : IsPappian S := e.isPappian_iff.mp hPap
          have hYproj : IsProjective Y := hPC.2.1
          have hY3 : IsLong Y 3 := hPC.1.1
          have hS3 : IsLong S 3 := fun L hL => by
            have h1 := h3 _ ((e.symm.isLine_image_iff L).mpr hL)
            rwa [Cardinal.mk_image_eq e.symm.injective] at h1
          have hYplane : IsPlaneLiner Y := by
            rw [IsPlaneLiner, ← rank_eq_of_isProjectiveCompletion hPC hS3]
            have := e.rank_image Set.univ
            rw [Set.image_univ, e.surjective.range_eq, hPlane] at this
            exact this
          obtain ⟨μ, hYbal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hY3 hYproj
          by_cases h5 : IsLong Y 5
          · apply ((isCompletelyRegular_tfae hProj).out 1 3).mpr
            exact ⟨hReg, Y, instY, S, ⟨e⟩, hPC,
              isFlat_horizon_of_isLong_five_isProjectiveCompletion_isPappian hPC h5 hPapS⟩
          · -- ¬ IsLong Y 5: if horizon is flat we're done; else #X = 10, contradiction
            by_cases hHflat : IsFlat (Set.univ \ S : Set Y)
            · apply ((isCompletelyRegular_tfae hProj).out 1 3).mpr
              exact ⟨hReg, Y, instY, S, ⟨e⟩, hPC, hHflat⟩
            · exfalso
              have hHproflat : IsProflat (Set.univ \ S : Set Y) :=
                ((isProclus_tfae_of_isProjectiveCompletion hPC).out 2 3).mp
                  ((parallelity_invariance e 0).2.1.mp hPA)
              unfold IsFlat at hHflat
              push Not at hHflat
              obtain ⟨x, hxH, y, hyH, hnot⟩ := hHflat
              obtain ⟨z, hz_xy, hznotH⟩ := Set.not_subset.mp hnot
              have hxy : x ≠ y := by
                intro h; subst h; rw [line_self] at hz_xy; exact hznotH (hz_xy ▸ hxH)
              have hLxy : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
              have hμ_ge3 : (3 : Cardinal.{u}) ≤ μ :=
                hYbal.mk_line hLxy ▸ hY3 _ hLxy
              have hμ_lt5 : μ < 5 := by
                by_contra hge; push Not at hge
                exact h5 fun L hL => hYbal.mk_line hL ▸ hge
              have hμ_ne3 : μ ≠ 3 := by
                intro hμ3
                -- If μ = 3, then line x y = {x, y, z}, and since S is 3-long, no line of Y
                -- can meet S in 2 points, contradicting S ≠ univ and rank S = 3.
                have hzS : z ∈ S := by
                  by_contra h; exact hznotH ⟨trivial, h⟩
                -- Pick a point w ∈ S \ {z}
                obtain ⟨w, hwS, hwz⟩ : ∃ w ∈ S, w ≠ z := by
                  obtain ⟨u, _, v, _, huv⟩ := (exists_line_and_point_not_mem_of_isPlane
                    ⟨isFlat_univ, hPlane⟩).choose_spec.1.exists_two_ne
                  by_cases h1 : (e u).1 = z
                  · exact ⟨(e v).1, (e v).2,
                    fun h => huv (e.injective (Subtype.ext (h1.trans h.symm)))⟩
                  · exact ⟨(e u).1, (e u).2, h1⟩
                have hLwz : IsLine (line (⟨w, hwS⟩ : S) ⟨z, hzS⟩) :=
                  ⟨⟨w, hwS⟩, ⟨z, hzS⟩, fun h => hwz (congrArg Subtype.val h), rfl⟩
                have h3wz := hS3 _ hLwz
                have hmk_le : #(line (⟨w, hwS⟩ : S) ⟨z, hzS⟩) ≤ #(line w z) := by
                  rw [← Cardinal.mk_image_eq Subtype.val_injective]
                  exact Cardinal.mk_le_mk_of_subset (by rintro _ ⟨u, hu, rfl⟩; exact hu)
                have hmk_eq : #(line w z) = 3 := hμ3 ▸ hYbal.mk_line ⟨w, z, hwz, rfl⟩
                -- Also line w x has 3 points, meets H at x, so line w x ∩ S has ≤ 2 points!
                -- Since w ∈ S, if line w x had another point in S, it would be a 2-point line in S!
                have hwx : w ≠ x := fun h => hxH.2 (h ▸ hwS)
                have hsub_wx : (line w x ∩ S).Subsingleton := by
                  intro u hu v hv
                  by_contra huv
                  have hLuv : IsLine (line (⟨u, hu.2⟩ : S) ⟨v, hv.2⟩) :=
                    ⟨⟨u, hu.2⟩, ⟨v, hv.2⟩, fun h => huv (congrArg Subtype.val h), rfl⟩
                  have h3uv := hS3 _ hLuv
                  have hsub1 : Subtype.val '' (line (⟨u, hu.2⟩ : S) ⟨v, hv.2⟩) ⊆
                      line w x \ {x} := by
                    rintro _ ⟨q, hq, rfl⟩
                    have hq_wx : q.1 ∈ line w x := line_eq_of_mem hu.1 hv.1 huv ▸ hq
                    exact ⟨hq_wx, fun h => hxH.2 (h ▸ q.2)⟩
                  have hle2 : #(line w x \ {x} : Set Y) ≤ 2 := by
                    rw [mk_sdiff_singleton_eq_sub_one (refl_right w x),
                      hYbal.mk_line ⟨w, x, hwx, rfl⟩, hμ3,
                      show (3 : Cardinal.{u}) = ((3 : ℕ) : Cardinal.{u}) by norm_num,
                      cardSubOne_nat]
                    norm_num
                  have hle2' : #(line (⟨u, hu.2⟩ : S) ⟨v, hv.2⟩) ≤ 2 := by
                    rw [← Cardinal.mk_image_eq Subtype.val_injective]
                    exact le_trans (Cardinal.mk_le_mk_of_subset hsub1) hle2
                  exact absurd (le_trans h3uv hle2') (by norm_num)
                -- Thus line w x \ {w} ⊆ H (2 points in H, including x, plus some x' ≠ x)
                obtain ⟨x', hx'_wx, hx'w, hx'x⟩ :=
                  exists_third_point_of_three_le_mk (hY3 _ ⟨w, x, hwx, rfl⟩)
                have hx'H : x' ∈ Set.univ \ S := ⟨trivial, fun hx'S =>
                  hx'w (hsub_wx ⟨hx'_wx, hx'S⟩ ⟨refl_left w x, hwS⟩)⟩
                -- Since x' ∈ H \ line x y and x, y ∈ H, flatHull H = Set.univ!
                have hx'_not_xy : x' ∉ line x y := fun hx'_xy => by
                  have h1 : line w x = line x y :=
                    (line_eq_of_mem hx'_wx (refl_right w x) hx'x).symm.trans
                      (line_eq_of_mem hx'_xy (refl_left x y) hx'x)
                  have hw_xy : w ∈ line x y := h1 ▸ refl_left w x
                  have hwz' : w = z := hHproflat x hxH y hyH ⟨hw_xy, fun h => h.2 hwS⟩
                    ⟨hz_xy, hznotH⟩
                  exact hwz hwz'
                have hRkY := (isRanked_and_hasExchange_of_isProjective hYproj).1
                have hfl_eq : flatHull (Set.univ \ S : Set Y) = Set.univ := by
                  have hP' : IsPlane (flatHull (insert x' (line x y))) :=
                    isPlane_flatHull_insert hLxy hx'_not_xy
                  have hsub : flatHull (insert x' (line x y)) ⊆ flatHull (Set.univ \ S) :=
                    flatHull_minimal (isFlat_flatHull _) (Set.insert_subset (subset_flatHull _ hx'H)
                      (flatHull_pair x y ▸ flatHull_mono (by rintro u (rfl | rfl) <;> assumption)))
                  have hP'_univ : flatHull (insert x' (line x y)) = Set.univ :=
                    hRkY.isKRanked 3 _ _ hP'.1 isFlat_univ (Set.subset_univ _)
                      (hP'.2.trans hYplane.symm) (by rw [hP'.2]; norm_num) (le_of_eq hP'.2)
                  exact Set.eq_univ_of_univ_subset (hP'_univ ▸ hsub)
                exact hPC.1.2 hfl_eq
              have hμ4 : μ = 4 := by
                have hgt3 : (3 : Cardinal.{u}) < μ := lt_of_le_of_ne hμ_ge3 hμ_ne3.symm
                exact cardinal_eq_nat_of_le_of_lt
                  (by have h :=
                    cardinal_add_one_le_of_lt (by norm_num) hgt3; norm_num at h; exact h)
                  (by simpa using hμ_lt5)
              -- Now Y has projective order 3, so #Y = 13
              have hOrd : HasProjectiveOrder Y 3 := ⟨hYproj, by simpa [hμ4] using hYbal⟩
              have hY13 : #Y = 13 := by
                have h := (mk_eq_geom_sum_of_hasProjectiveOrder hOrd hYplane).1
                norm_num [Finset.sum_range_succ] at h
                exact h
              -- Every point of H lies on line x y (else flatHull H = Set.univ)
              have hH_sub_xy : Set.univ \ S ⊆ line x y := by
                intro u huH
                by_contra hu_xy
                have hP' : IsPlane (flatHull (insert u (line x y))) :=
                  isPlane_flatHull_insert hLxy hu_xy
                have hsub : flatHull (insert u (line x y)) ⊆ flatHull (Set.univ \ S) :=
                  flatHull_minimal (isFlat_flatHull _) (Set.insert_subset (subset_flatHull _ huH)
                    (flatHull_pair x y ▸ flatHull_mono (by rintro v (rfl | rfl) <;> assumption)))
                have hRkY := (isRanked_and_hasExchange_of_isProjective hYproj).1
                have hP'_univ : flatHull (insert u (line x y)) = Set.univ :=
                  hRkY.isKRanked 3 _ _ hP'.1 isFlat_univ (Set.subset_univ _)
                    (hP'.2.trans hYplane.symm) (by rw [hP'.2]; norm_num) (le_of_eq hP'.2)
                exact hPC.1.2 (Set.eq_univ_of_univ_subset (hP'_univ ▸ hsub))
              have hH_eq : Set.univ \ S = line x y \ {z} := by
                ext u; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff]
                constructor
                · intro hu; exact ⟨hH_sub_xy ⟨trivial, hu⟩, fun h => hznotH ⟨trivial, h ▸ hu⟩⟩
                · rintro ⟨hu_xy, huz⟩ huS
                  exact huz (hHproflat x hxH y hyH ⟨hu_xy, fun h => h.2 huS⟩ ⟨hz_xy, hznotH⟩)
              have hH_mk : #(Set.univ \ S : Set Y) = 3 := by
                rw [hH_eq, mk_sdiff_singleton_eq_sub_one hz_xy, hYbal.mk_line hLxy, hμ4,
                  show (4 : Cardinal.{u}) = ((4 : ℕ) : Cardinal.{u}) by norm_num, cardSubOne_nat]
                norm_num
              have hsum : #S + #(Set.univ \ S : Set Y) = #Y := by
                have h1 := Cardinal.mk_union_of_disjoint
                  (S := S) (T := Set.univ \ S) disjoint_sdiff_self_right
                rw [Set.union_sdiff_self, Set.union_univ, Cardinal.mk_univ] at h1
                exact h1.symm
              rw [hH_mk, hY13] at hsum
              have hS10 : #S = 10 := by
                have hsum' : #S + 3 = (10 : Cardinal.{u}) + 3 := by rw [hsum]; norm_num
                exact cardinal_add_right_cancel hsum' (Or.inl (by norm_num))
              have hX10 : #X = 10 := by
                rw [← hS10]; exact Cardinal.mk_congr e.toEquiv
              exact hnot10 hX10
        · -- Infinite 3-long Proclus plane: ω-long, para-Playfair by Lem 21.4.5, Bi-Bolyai above
          have : Infinite X := not_finite_iff_infinite.mp hfin
          have hInf : IsLong X ℵ₀ :=
            isLong_aleph0_of_infinite_threeLong_proclus_plane ‹Infinite X› h3 hProcl hPlane
          rw [isCompletelyRegular_iff]
          exact ⟨hReg,
            isParaPlayfair_of_isLong_aleph0_isPappian_isProclus_plane hInf hPap hProcl hPlane,
            isBiBolyai_of_isLong_aleph0_isPappian_isProaffine_isRegular_plane hInf hPap hPA hReg
              hProcl hPlane⟩
      · -- ¬ IsLong X 3: by Thm 8.1.12, X has a projective completion with flat horizon
        have ⟨_, _, H, _, hHreg, ⟨e⟩⟩ := small_proclus_plane_structure hProcl hPlane hProj h3
        obtain ⟨hH1, _⟩ := hHreg (Or.inl hReg)
        have hHsub : H.Subsingleton :=
          Cardinal.mk_le_one_iff_set_subsingleton.mp (le_of_eq hH1)
        obtain ⟨p, hp⟩ : H.Nonempty := by
          by_contra h
          rw [Set.not_nonempty_iff_eq_empty] at h
          subst h
          simp at hH1
        have hHeq : H = {p} :=
          Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => hHsub hq hp⟩
        subst hHeq
        apply ((isCompletelyRegular_tfae hProj).out 1 3).mpr
        have hss : (Set.univ \ (Set.univ \ ({p} : Set FanoPt.{u})) : Set FanoPt.{u}) = {p} := by
                              ext q; simp
        refine ⟨hReg, FanoPt.{u}, fanoLiner.{u}, Set.univ \ ({p} : Set FanoPt.{u}), ⟨e⟩, ?_, ?_⟩
        · let := fanoLiner.{u}
          refine ⟨⟨fano_isSteiner.isLong_three, ?_⟩, fano_isProjective, ?_⟩
          · rw [hss, flatHull_singleton]
            intro h
            have hrk := rank_singleton p
            rw [h, fano_isPlaneLiner] at hrk; exact absurd hrk (by norm_num)
          · intro hrk2
            have hrkX : rank (Set.univ : Set X) = 2 := by
              have := e.rank_image Set.univ
              rw [Set.image_univ, e.surjective.range_eq, hrk2] at this
              exact this.symm
            exact absurd (hrkX.symm.trans hPlane) (by norm_num)
        · let := fanoLiner.{u}
          rw [hss]
          exact isFlat_singleton p

end Section21_4_Helpers

section Section21_4_Theorems

variable {X : Type u} [Liner X]

/-- **Theorem 21.4.8 (completely regular plane version).** Let `L, L'` be two coplanar lines in
a Pappian Proclus liner `X` such that the plane `flatHull (L ∪ L')` is completely regular, and
let `a, b, c ∈ L \ L'` and `a', b', c' ∈ L' \ L` be distinct points such that
`line a c' ∩ line a' c = ∅` and `line a b' ∩ line a' b = {x}`. Then there exists a unique point
`y ∈ X` such that `line b c' ∩ line b' c = {y}` and
`line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅`. -/
theorem pappian_proclus_parallel_axis_of_isCompletelyRegular
    (hProcl : IsProclus X) (hPap : IsPappian X)
    {L L' : Set X} (hcop : Coplanar L L') (hCR : IsCompletelyRegular (flatHull (L ∪ L')))
    {a b c a' b' c' x : X}
    (ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')
    (hac_disj : line a c' ∩ line a' c = ∅)
    (hab_inter : line a b' ∩ line a' b = {x}) :
    ∃! y : X, line b c' ∩ line b' c = {y} ∧
      line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅ := by
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
  let P : Set X := flatHull (L ∪ L')
  have hP : IsPlane P := by
    have hP1 : IsPlane (flatHull (insert a' L)) := isPlane_flatHull_insert hcop.1 ha'.2
    have hsub1 : flatHull (insert a' L) ⊆ P :=
      flatHull_mono (Set.insert_subset (Or.inr ha'.1) Set.subset_union_left)
    exact ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop.2.2)
      (by rw [← hP1.2]; exact rank_mono hsub1)⟩
  have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
  have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
  have hx : x ∈ line a b' ∩ line a' b := hab_inter ▸ Set.mem_singleton x
  have hxP : x ∈ P := hsubP (hLP ha.1) (hL'P hb'.1) hx.1
  have hP_plane : IsPlaneLiner P := by
    rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (by rw [hP.2]; exact hEx3), hP.2]
  have hP_pap : IsPappian P := hPap.subliner_of_isFlat hP.1
  have hP_procl : IsProclus P :=
    isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)
  have hP_reg : IsRegular P := isRegular_of_isCompletelyRegular hCR
  have hP_notProj : ¬ IsProjective P := fun hProjP => by
    obtain ⟨w, hw1, hw2⟩ := hProjP.inter_nonempty_of_subset_plane ⟨isFlat_univ, hP_plane⟩
      ⟨⟨a, hLP ha.1⟩, ⟨c', hL'P hc'.1⟩, fun h => ha.2 (Subtype.mk.inj h ▸ hc'.1), rfl⟩
      ⟨⟨a', hL'P ha'.1⟩, ⟨c, hLP hc.1⟩, fun h => ha'.2 (Subtype.mk.inj h ▸ hc.1), rfl⟩
      (Set.subset_univ _) (Set.subset_univ _)
    exact not_mem_of_inter_eq_empty hac_disj hw1 hw2
  have hP_3long : IsLong P 3 := by
    by_contra hnot3
    have ⟨_, hle6, _⟩ := small_proclus_plane_structure hP_procl hP_plane hP_notProj hnot3
    have hne_cross : ∀ {u v : X}, u ∈ L \ L' → v ∈ L' \ L → u ≠ v :=
      fun hu hv h => hu.2 (h ▸ hv.1)
    have hx_not_L : x ∉ L := fun hxL => by
      have hxb : x ≠ b := fun h => hb'.2 ((by
        rw [← hcop.1.line_eq ha.1 hb.1 hab]
        exact (line_eq_of_mem (refl_left a b') (h ▸ hx.1) hab).symm : line a b' = L) ▸
        refl_right a b')
      exact ha'.2 ((by
        rw [← hcop.1.line_eq hxL hb.1 hxb]
        exact (line_eq_of_mem hx.2 (refl_right a' b) hxb).symm : line a' b = L) ▸
        refl_left a' b)
    have hx_not_L' : x ∉ L' := fun hxL' => by
      have hxb' : x ≠ b' := fun h => hb.2 ((by
        rw [← hcop.2.1.line_eq ha'.1 hb'.1 ha'b']
        exact (line_eq_of_mem (refl_left a' b) (h ▸ hx.2) ha'b').symm : line a' b = L') ▸
        refl_right a' b)
      exact ha.2 ((by
        rw [← hcop.2.1.line_eq hxL' hb'.1 hxb']
        exact (line_eq_of_mem hx.1 (refl_right a b') hxb').symm : line a b' = L') ▸
        refl_left a b')
    classical
    let S : Finset P := {⟨a, hLP ha.1⟩, ⟨b, hLP hb.1⟩, ⟨c, hLP hc.1⟩,
      ⟨a', hL'P ha'.1⟩, ⟨b', hL'P hb'.1⟩, ⟨c', hL'P hc'.1⟩, ⟨x, hxP⟩}
    have hcard7 : S.card = 7 := by
      have hne_xL : ∀ u ∈ L, u ≠ x := fun u hu h => hx_not_L (h ▸ hu)
      have hne_xL' : ∀ u ∈ L', u ≠ x := fun u hu h => hx_not_L' (h ▸ hu)
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_xL' c' hc'.1]
      · simp [hb'c', hne_xL' b' hb'.1]
      · simp [ha'b', ha'c', hne_xL' a' ha'.1]
      · simp [hne_cross hc ha', hne_cross hc hb', hne_cross hc hc', hne_xL c hc.1]
      · simp [hbc, hne_cross hb ha', hne_cross hb hb', hne_cross hb hc', hne_xL b hb.1]
      · simp [hab, hac, hne_cross ha ha', hne_cross ha hb', hne_cross ha hc', hne_xL a ha.1]
    have h7le : (7 : Cardinal.{u}) ≤ #P := by
      have h1 : (#(S : Set P) : Cardinal.{u}) ≤ #P := Cardinal.mk_set_le (S : Set P)
      rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, hcard7] at h1
      simpa using h1
    exact absurd (le_trans h7le hle6) (by norm_num)
  let := spreadCompletionLiner hCR.1
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : P → SpreadCompletion P)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR ⟨⟨a, hLP ha.1⟩⟩ (Or.inl hP_3long)
  have hProjSC : IsProjective (SpreadCompletion P) := hPC.2.1
  have hRkSC : IsRanked (SpreadCompletion P) := (isRanked_and_hasExchange_of_isProjective hProjSC).1
  have hExSC : HasExchange (SpreadCompletion P) :=
    (isRanked_and_hasExchange_of_isProjective hProjSC).2
  have hSC_plane : IsPlaneLiner (SpreadCompletion P) := by
    have hP_equiv : LinerEquiv P (Set.range (Sum.inl : P → SpreadCompletion P)) :=
      { toFun := fun p => ⟨Sum.inl p, p, rfl⟩
        invFun := fun q => Classical.choose q.2
        left_inv := fun p => Sum.inl_injective
          (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, Sum.inl q = Sum.inl p))
        right_inv := fun q => Subtype.ext (Classical.choose_spec q.2)
        map_L_iff := fun {_ _ _} => Iff.rfl }
    have h3r : IsLong (Set.range (Sum.inl : P → SpreadCompletion P)) 3 := fun S hS => by
      have h1 := hP_3long _ ((hP_equiv.symm.isLine_image_iff S).mpr hS)
      rwa [Cardinal.mk_image_eq hP_equiv.symm.injective] at h1
    rw [IsPlaneLiner, ← rank_eq_of_isProjectiveCompletion hPC h3r]
    have := hP_equiv.rank_image Set.univ
    rw [Set.image_univ, hP_equiv.surjective.range_eq, hP_plane] at this
    exact this
  let H : Set (SpreadCompletion P) := Set.range (Sum.inr : Boundary P → SpreadCompletion P)
  have hH_eq : Set.univ \ Set.range (Sum.inl : P → SpreadCompletion P) = H := by
    ext q; cases q <;> simp [H]
  have hH_flat : IsFlat H := by
    have h1 := isFlat_boundary hCR.1
    rwa [Set.image_univ] at h1
  have hH_ne_univ : H ≠ Set.univ := by
    rw [← hH_eq]; intro h
    exact hPC.1.2 (by rw [h]; exact Set.eq_univ_of_univ_subset (subset_flatHull _))
  have hH_nonempty : H.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have : IsEmpty (Boundary P) := ⟨fun d => by
      have hd : (Sum.inr d : SpreadCompletion P) ∈ H := ⟨d, rfl⟩
      rw [hempty] at hd
      exact hd⟩
    exact hP_notProj ((parallelity_invariance (spreadCompletionEquivSelfOfIsEmpty hCR.1) 0).1.mpr
      hProjSC)
  have hH_rk_lt3 : rank H < 3 := by
    apply lt_of_le_of_ne (hSC_plane ▸ rank_mono (Set.subset_univ H))
    intro heq
    exact hH_ne_univ (hRkSC.isKRanked 3 H Set.univ hH_flat isFlat_univ (Set.subset_univ H)
      (heq.trans hSC_plane.symm) (by rw [heq]; norm_num) (le_of_eq heq))
  by_cases hH_sub : H.Subsingleton
  · -- Case 2: H = {Sum.inr d} is a singleton (punctured projective plane)
    obtain ⟨_, ⟨d, rfl⟩⟩ := hH_nonempty
    have hd_of_disj : ∀ {u₁ v₁ u₂ v₂ : P}, u₁ ≠ v₁ → u₂ ≠ v₂ →
        line u₁.1 v₁.1 ∩ line u₂.1 v₂.1 = ∅ →
        (Sum.inr d : SpreadCompletion P) ∈ line (Sum.inl u₁) (Sum.inl v₁) ∧
        (Sum.inr d : SpreadCompletion P) ∈ line (Sum.inl u₂) (Sum.inl v₂) := by
      intro u₁ v₁ u₂ v₂ h1 h2 hdisj
      obtain ⟨q, hq1, hq2⟩ := hProjSC.inter_nonempty_of_subset_plane ⟨isFlat_univ, hSC_plane⟩
        ⟨Sum.inl u₁, Sum.inl v₁, fun h => h1 (Sum.inl_injective h), rfl⟩
        ⟨Sum.inl u₂, Sum.inl v₂, fun h => h2 (Sum.inl_injective h), rfl⟩
        (Set.subset_univ _) (Set.subset_univ _)
      cases q with
      | inl p => exfalso; exact not_mem_of_inter_eq_empty hdisj hq1 hq2
      | inr d' =>
        have hd' : (Sum.inr d' : SpreadCompletion P) = Sum.inr d := hH_sub ⟨d', rfl⟩ ⟨d, rfl⟩
        exact ⟨hd' ▸ hq1, hd' ▸ hq2⟩
    have hinter_of_not_d : ∀ {u₁ v₁ u₂ v₂ : P}, u₁ ≠ v₁ → u₂ ≠ v₂ →
        (Sum.inr d : SpreadCompletion P) ∉ line (Sum.inl u₁) (Sum.inl v₁) →
        (line u₁.1 v₁.1 ∩ line u₂.1 v₂.1).Nonempty := by
      intro u₁ v₁ u₂ v₂ h1 h2 hnotd
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hnotd (hd_of_disj h1 h2 hempty).1
    have hne_ac' : (⟨a, hLP ha.1⟩ : P) ≠ ⟨c', hL'P hc'.1⟩ :=
      fun h => ha.2 (Subtype.mk.inj h ▸ hc'.1)
    have hne_a'c : (⟨a', hL'P ha'.1⟩ : P) ≠ ⟨c, hLP hc.1⟩ :=
      fun h => ha'.2 (Subtype.mk.inj h ▸ hc.1)
    have hd_ac' : (Sum.inr d : SpreadCompletion P) ∈
        line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨c', hL'P hc'.1⟩) :=
      (hd_of_disj hne_ac' hne_a'c hac_disj).1
    have hd_a'c : (Sum.inr d : SpreadCompletion P) ∈
        line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) :=
      (hd_of_disj hne_ac' hne_a'c hac_disj).2
    have hL_eq : L = line a b := (hcop.1.line_eq ha.1 hb.1 hab).symm
    have hL'_eq : L' = line a' b' := (hcop.2.1.line_eq ha'.1 hb'.1 ha'b').symm
    have habP : (⟨a, hLP ha.1⟩ : P) ≠ ⟨b, hLP hb.1⟩ := fun h => hab (congrArg Subtype.val h)
    have ha'b'P : (⟨a', hL'P ha'.1⟩ : P) ≠ ⟨b', hL'P hb'.1⟩ :=
      fun h => ha'b' (congrArg Subtype.val h)
    have hd_not_L : (Sum.inr d : SpreadCompletion P) ∉
        line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨b, hLP hb.1⟩) := by
      intro hdL
      have h1 : line (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) (Sum.inl ⟨b, hLP hb.1⟩) =
          line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨c', hL'P hc'.1⟩) :=
        (line_eq_of_mem (refl_left _ _) hdL Sum.inl_ne_inr).symm.trans
          (line_eq_of_mem (refl_left _ _) hd_ac' Sum.inl_ne_inr)
      have hc'L : c' ∈ line a b := by
        have : (Sum.inl ⟨c', hL'P hc'.1⟩ : SpreadCompletion P) ∈
            line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨b, hLP hb.1⟩) := h1.symm ▸ refl_right _ _
        exact this
      exact hc'.2 (hL_eq.symm ▸ hc'L)
    have hconc : Concurrent L L' :=
      Concurrent.of_inter_nonempty_ne hcop.1 hcop.2.1 (fun h => ha.2 (h ▸ ha.1))
        (by rw [hL_eq, hL'_eq]; exact hinter_of_not_d habP ha'b'P hd_not_L)
    have hPap1 := hPap L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    rw [hab_inter, hac_disj, Set.union_empty] at hPap1
    have hrk2 : rank ({x} ∪ (line b c' ∩ line b' c)) = 2 :=
      hPap1.resolve_left (rank_ne_zero_of_nonempty ⟨x, Or.inl rfl⟩)
    have hy_ex : ∃ y ∈ line b c' ∩ line b' c, y ≠ x := by
      by_contra hno; push Not at hno
      have hsub : {x} ∪ (line b c' ∩ line b' c) ⊆ ({x} : Set X) := by
        rintro u (rfl | hu); · rfl
        · exact hno u hu
      have hle : rank ({x} ∪ (line b c' ∩ line b' c)) ≤ 1 := by
        rw [← rank_singleton x]; exact rank_mono hsub
      rw [hrk2] at hle; exact absurd hle (by norm_num)
    obtain ⟨y, hy, hyx⟩ := hy_ex
    have hyP : y ∈ P := hsubP (hLP hb.1) (hL'P hc'.1) hy.1
    have hsub_bc : (line b c' ∩ line b' c).Subsingleton := fun u hu v hv => by
      by_contra huv
      have h1 : line b c' = line b' c :=
        (line_eq_of_mem hu.1 hv.1 huv).symm.trans (line_eq_of_mem hu.2 hv.2 huv)
      have hb_b'c : b ∈ line b' c := h1 ▸ refl_left b c'
      have hLeq : line b' c = L := by
        rw [← hcop.1.line_eq hb.1 hc.1 hbc]
        exact (line_eq_of_mem hb_b'c (refl_right b' c) hbc).symm
      exact hb'.2 (hLeq ▸ refl_left b' c)
    have hy_eq : line b c' ∩ line b' c = {y} := Set.Subsingleton.eq_singleton_of_mem hsub_bc hy
    have hxy_disj_ac' : line x y ∩ line a c' = ∅ := by
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz_xy, hz_ac'⟩
      have hzP : z ∈ P := hsubP hxP hyP hz_xy
      have hcz : c ≠ z := fun h => not_mem_of_inter_eq_empty hac_disj (h ▸ hz_ac') (refl_right a' c)
      have hczP : (⟨c, hLP hc.1⟩ : P) ≠ ⟨z, hzP⟩ := fun h => hcz (congrArg Subtype.val h)
      have hd_not_cz : (Sum.inr d : SpreadCompletion P) ∉
          line (Sum.inl ⟨c, hLP hc.1⟩) (Sum.inl ⟨z, hzP⟩) := by
        intro hdcz
        have h1 : line (Sum.inl ⟨c, hLP hc.1⟩ : SpreadCompletion P) (Sum.inl ⟨z, hzP⟩) =
            line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) :=
          (line_eq_of_mem (refl_left _ _) hdcz Sum.inl_ne_inr).symm.trans
            (line_eq_of_mem (refl_right _ _) hd_a'c Sum.inl_ne_inr)
        have hz_a'c : z ∈ line a' c := by
          have : (Sum.inl ⟨z, hzP⟩ : SpreadCompletion P) ∈
              line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := h1 ▸ refl_right _ _
          exact this
        exact not_mem_of_inter_eq_empty hac_disj hz_ac' hz_a'c
      obtain ⟨α', hα'cz, hα'L'⟩ := hinter_of_not_d hczP ha'b'P hd_not_cz
      rw [← hL'_eq] at hα'L'
      have hα'P : α' ∈ P := hL'P hα'L'
      have hα'b' : α' ≠ b' := by
        intro h; rw [h] at hα'cz
        have hz_b'c : z ∈ line b' c := by
          have h1 : line c b' = line c z :=
            line_eq_of_mem (refl_left c z) hα'cz (fun h' => hc.2 (h' ▸ hb'.1))
          rw [line_comm b' c, h1]
          exact refl_right c z
        by_cases hzy : z = y
        · subst hzy
          have hzc' : z ≠ c' := fun h' => by
            have hL'eq : line b' c = L' := by
              rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
              exact (line_eq_of_mem (refl_left b' c) (h' ▸ hy.2) hb'c').symm
            exact hc.2 (hL'eq ▸ refl_right b' c)
          have h1 : line a c' = line b c' :=
            (line_eq_of_mem hz_ac' (refl_right a c') hzc').symm.trans
              (line_eq_of_mem hy.1 (refl_right b c') hzc')
          have hLeq : line a c' = L := by
            rw [← hcop.1.line_eq ha.1 hb.1 hab]
            exact (line_eq_of_mem (refl_left a c') (h1.symm ▸ refl_left b c') hab).symm
          exact hc'.2 (hLeq ▸ refl_right a c')
        · have h1 : line x y = line b' c :=
            (line_eq_of_mem hz_xy (refl_right x y) hzy).symm.trans
              (line_eq_of_mem hz_b'c hy.2 hzy)
          have hx_b'c : x ∈ line b' c := h1 ▸ refl_left x y
          have hxb' : x ≠ b' := fun h' => by
            have hL'eq : line a' b = L' := by
              rw [← hcop.2.1.line_eq ha'.1 hb'.1 ha'b']
              exact (line_eq_of_mem (refl_left a' b) (h' ▸ hx.2) ha'b').symm
            exact hb.2 (hL'eq ▸ refl_right a' b)
          have h2 : line a b' = line b' c :=
            (line_eq_of_mem hx.1 (refl_right a b') hxb').symm.trans
              (line_eq_of_mem hx_b'c (refl_left b' c) hxb')
          have hLeq : line b' c = L := by
            rw [← hcop.1.line_eq ha.1 hc.1 hac]
            exact (line_eq_of_mem (h2 ▸ refl_left a b') (refl_right b' c) hac).symm
          exact hb'.2 (hLeq ▸ refl_left b' c)
      have hα'c' : α' ≠ c' := by
        intro h; rw [h] at hα'cz
        have hzc' : z = c' := by
          by_contra hne
          have hz_cc' : z ∈ line c c' :=
            line_eq_of_mem (refl_left c z) hα'cz (fun h' => hc.2 (h' ▸ hc'.1)) ▸ refl_right c z
          have h1 : line c c' = line a c' :=
            (line_eq_of_mem (refl_right c c') hz_cc' (Ne.symm hne)).symm.trans
              (line_eq_of_mem (refl_right a c') hz_ac' (Ne.symm hne))
          have hLeq : line a c' = L := by
            rw [← hcop.1.line_eq ha.1 hc.1 hac]
            exact (line_eq_of_mem (refl_left a c') (h1.symm ▸ refl_left c c') hac).symm
          exact hc'.2 (hLeq ▸ refl_right a c')
        have hyc' : y ≠ c' := fun h' => by
          have hL'eq : line b' c = L' := by
            rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
            exact (line_eq_of_mem (refl_left b' c) (h' ▸ hy.2) hb'c').symm
          exact hc.2 (hL'eq ▸ refl_right b' c)
        have h1 : line x y = line b c' :=
          (line_eq_of_mem (refl_right x y) (hzc' ▸ hz_xy) hyc').symm.trans
            (line_eq_of_mem hy.1 (refl_right b c') hyc')
        have hx_bc' : x ∈ line b c' := h1 ▸ refl_left x y
        have hxb : x ≠ b := fun h' => by
          have hLeq : line a b' = L := by
            rw [← hcop.1.line_eq ha.1 hb.1 hab]
            exact (line_eq_of_mem (refl_left a b') (h' ▸ hx.1) hab).symm
          exact hb'.2 (hLeq ▸ refl_right a b')
        have h2 : line a' b = line b c' :=
          (line_eq_of_mem hx.2 (refl_right a' b) hxb).symm.trans
            (line_eq_of_mem hx_bc' (refl_left b c') hxb)
        have hL'eq : line a' b = L' := by
          rw [← hcop.2.1.line_eq ha'.1 hc'.1 ha'c']
          exact (line_eq_of_mem (refl_left a' b) (h2.symm ▸ refl_right b c') ha'c').symm
        exact hb.2 (hL'eq ▸ refl_right a' b)
      have hα'_not_L : α' ∉ L := fun hα'L => by
        have hα'c : α' ≠ c := fun h => hc.2 (h ▸ hα'L')
        have hLeq : line c z = L :=
          (line_eq_of_mem (refl_left c z) hα'cz hα'c.symm).symm.trans
            (hcop.1.line_eq hc.1 hα'L hα'c.symm)
        have hzL : z ∈ L := hLeq ▸ refl_right c z
        have hza : z = a := by
          by_contra hne
          have h1 : line a c' = L :=
            (line_eq_of_mem (refl_left a c') hz_ac' (Ne.symm hne)).symm.trans
              (hcop.1.line_eq ha.1 hzL (Ne.symm hne))
          exact hc'.2 (h1 ▸ refl_right a c')
        have hxa : x ≠ a := fun h => by
          have hLeq' : line a' b = L := by
            rw [← hcop.1.line_eq ha.1 hb.1 hab]
            exact (line_eq_of_mem (h ▸ hx.2) (refl_right a' b) hab).symm
          exact ha'.2 (hLeq' ▸ refl_left a' b)
        have h1 : line x y = line a b' :=
          (line_eq_of_mem (refl_left x y) (hza ▸ hz_xy) hxa).symm.trans
            (line_eq_of_mem hx.1 (refl_left a b') hxa)
        have hy_ab' : y ∈ line a b' := h1 ▸ refl_right x y
        have hyb' : y ≠ b' := fun h => by
          have hL'eq : line b c' = L' := by
            rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
            exact (line_eq_of_mem (h ▸ hy.1) (refl_right b c') hb'c').symm
          exact hb.2 (hL'eq ▸ refl_left b c')
        have h2 : line a b' = line b' c :=
          (line_eq_of_mem hy_ab' (refl_right a b') hyb').symm.trans
            (line_eq_of_mem hy.2 (refl_left b' c) hyb')
        have hLeq' : line b' c = L := by
          rw [← hcop.1.line_eq ha.1 hc.1 hac]
          exact (line_eq_of_mem (h2 ▸ refl_left a b') (refl_right b' c) hac).symm
        exact hb'.2 (hLeq' ▸ refl_left b' c)
      have hab'P : (⟨a, hLP ha.1⟩ : P) ≠ ⟨b', hL'P hb'.1⟩ :=
        fun h => ha.2 (Subtype.mk.inj h ▸ hb'.1)
      have hα'bP : (⟨α', hα'P⟩ : P) ≠ ⟨b, hLP hb.1⟩ :=
        fun h => hα'_not_L (Subtype.mk.inj h ▸ hb.1)
      have hd_not_ab' : (Sum.inr d : SpreadCompletion P) ∉
          line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨b', hL'P hb'.1⟩) := by
        intro hdab'
        have h1 : line (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) (Sum.inl ⟨b', hL'P hb'.1⟩) =
            line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨c', hL'P hc'.1⟩) :=
          (line_eq_of_mem (refl_left _ _) hdab' Sum.inl_ne_inr).symm.trans
            (line_eq_of_mem (refl_left _ _) hd_ac' Sum.inl_ne_inr)
        have hb'_ac' : b' ∈ line a c' := by
          have : (Sum.inl ⟨b', hL'P hb'.1⟩ : SpreadCompletion P) ∈
              line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨c', hL'P hc'.1⟩) := h1 ▸ refl_right _ _
          exact this
        have hL'eq : line a c' = L' := by
          rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
          exact (line_eq_of_mem hb'_ac' (refl_right a c') hb'c').symm
        exact ha.2 (hL'eq ▸ refl_left a c')
      obtain ⟨x', hx'1, hx'2⟩ := hinter_of_not_d hab'P hα'bP hd_not_ab'
      have hPap2 := hPap L L' hconc a b c α' b' c' ha hb hc hab hac hbc
        ⟨hα'L', hα'_not_L⟩ hb' hc' hα'b' hα'c' hb'c'
      have hz_in : z ∈ line a c' ∩ line α' c := ⟨hz_ac', by
        have h1 : line α' c = line c z := by
          rw [line_comm α' c]
          exact line_eq_of_mem (refl_left c z) hα'cz (fun h => hα'_not_L (h ▸ hc.1))
        exact h1 ▸ refl_right c z⟩
      have hrk2' : rank ((line a b' ∩ line α' b) ∪ (line a c' ∩ line α' c) ∪
          (line b c' ∩ line b' c)) = 2 :=
        hPap2.resolve_left (rank_ne_zero_of_nonempty ⟨z, Or.inl (Or.inr hz_in)⟩)
      have hyz : y ≠ z := fun h => by
        subst h
        have hyc' : y ≠ c' := fun h' => by
          have hL'eq : line b' c = L' := by
            rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
            exact (line_eq_of_mem (refl_left b' c) (h' ▸ hy.2) hb'c').symm
          exact hc.2 (hL'eq ▸ refl_right b' c)
        have h1 : line a c' = line b c' :=
          (line_eq_of_mem hz_ac' (refl_right a c') hyc').symm.trans
            (line_eq_of_mem hy.1 (refl_right b c') hyc')
        have hLeq : line a c' = L := by
          rw [← hcop.1.line_eq ha.1 hb.1 hab]
          exact (line_eq_of_mem (refl_left a c') (h1.symm ▸ refl_left b c') hab).symm
        exact hc'.2 (hLeq ▸ refl_right a c')
      have hx'_xy : x' ∈ line x y := by
        obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank
          ((line a b' ∩ line α' b) ∪ (line a c' ∩ line α' c) ∪ (line b c' ∩ line b' c))
        rw [hrk2'] at hBmk
        obtain ⟨u, v, huv, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
          (le_of_eq hBmk.symm) (by rw [hBmk]; norm_num)
        rw [flatHull_pair] at hBsub
        have h1 : line u v = line x y := by
          rw [← line_eq_of_mem (hBsub (Or.inr hy)) (hBsub (Or.inl (Or.inr hz_in))) hyz]
          exact line_eq_of_mem (refl_right x y) hz_xy hyz
        exact h1 ▸ hBsub (Or.inl (Or.inl ⟨hx'1, hx'2⟩))
      have hx'x : x' = x := by
        by_contra hne
        have h1 : line x y = line a b' :=
          (line_eq_of_mem hx'_xy (refl_left x y) hne).symm.trans
            (line_eq_of_mem hx'1 hx.1 hne)
        have hy_ab' : y ∈ line a b' := h1 ▸ refl_right x y
        have hyb' : y ≠ b' := fun h => by
          have hL'eq : line b c' = L' := by
            rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
            exact (line_eq_of_mem (h ▸ hy.1) (refl_right b c') hb'c').symm
          exact hb.2 (hL'eq ▸ refl_left b c')
        have h2 : line a b' = line b' c :=
          (line_eq_of_mem hy_ab' (refl_right a b') hyb').symm.trans
            (line_eq_of_mem hy.2 (refl_left b' c) hyb')
        have hLeq : line b' c = L := by
          rw [← hcop.1.line_eq ha.1 hc.1 hac]
          exact (line_eq_of_mem (h2 ▸ refl_left a b') (refl_right b' c) hac).symm
        exact hb'.2 (hLeq ▸ refl_left b' c)
      subst hx'x
      have hα'a' : α' = a' := by
        by_contra hne
        have hxb : x' ≠ b := fun h => by
          have hLeq : line a b' = L := by
            rw [← hcop.1.line_eq ha.1 hb.1 hab]
            exact (line_eq_of_mem (refl_left a b') (h ▸ hx.1) hab).symm
          exact hb'.2 (hLeq ▸ refl_right a b')
        have h1 : line α' b = line a' b :=
          (line_eq_of_mem hx'2 (refl_right α' b) hxb).symm.trans
            (line_eq_of_mem hx.2 (refl_right a' b) hxb)
        have hL'eq : line a' b = L' := by
          rw [← hcop.2.1.line_eq hα'L' ha'.1 hne]
          exact (line_eq_of_mem (h1 ▸ refl_left α' b) (refl_left a' b) hne).symm
        exact hb.2 (hL'eq ▸ refl_right a' b)
      subst hα'a'
      exact not_mem_of_inter_eq_empty hac_disj hz_in.1 hz_in.2
    have hxy_disj_a'c : line x y ∩ line a' c = ∅ := by
      have hd_xy : (Sum.inr d : SpreadCompletion P) ∈
          line (Sum.inl ⟨x, hxP⟩) (Sum.inl ⟨y, hyP⟩) :=
        (hd_of_disj (fun h => hyx.symm (congrArg Subtype.val h)) hne_ac' hxy_disj_ac').1
      ext z; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz_xy, hz_a'c⟩
      have hzP : z ∈ P := hsubP hxP hyP hz_xy
      have hz_xy' : (Sum.inl ⟨z, hzP⟩ : SpreadCompletion P) ∈
          line (Sum.inl ⟨x, hxP⟩) (Sum.inl ⟨y, hyP⟩) := hz_xy
      have hz_a'c' : (Sum.inl ⟨z, hzP⟩ : SpreadCompletion P) ∈
          line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := hz_a'c
      have h1 : line (Sum.inl ⟨x, hxP⟩ : SpreadCompletion P) (Sum.inl ⟨y, hyP⟩) =
          line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) :=
        (line_eq_of_mem hz_xy' hd_xy Sum.inl_ne_inr).symm.trans
          (line_eq_of_mem hz_a'c' hd_a'c Sum.inl_ne_inr)
      have hx_a'c : x ∈ line a' c := by
        have : (Sum.inl ⟨x, hxP⟩ : SpreadCompletion P) ∈
            line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := h1 ▸ refl_left _ _
        exact this
      have hxa' : x ≠ a' := fun h => by
        have hL'eq : line a b' = L' := by
          rw [← hcop.2.1.line_eq ha'.1 hb'.1 ha'b']
          exact (line_eq_of_mem (h ▸ hx.1) (refl_right a b') ha'b').symm
        exact ha.2 (hL'eq ▸ refl_left a b')
      have h2 : line a' b = line a' c :=
        (line_eq_of_mem (refl_left a' b) hx.2 hxa'.symm).symm.trans
          (line_eq_of_mem (refl_left a' c) hx_a'c hxa'.symm)
      have hLeq : line a' c = L := by
        rw [← hcop.1.line_eq hb.1 hc.1 hbc]
        exact (line_eq_of_mem (h2 ▸ refl_right a' b) (refl_right a' c) hbc).symm
      exact ha'.2 (hLeq ▸ refl_left a' c)
    refine ⟨y, ⟨hy_eq, hxy_disj_ac', hxy_disj_a'c⟩, ?_⟩
    rintro y' ⟨hy'eq, _, _⟩
    exact Set.singleton_eq_singleton_iff.mp (hy'eq.symm.trans hy_eq)
  · -- Case 1: ¬ H.Subsingleton => rank H = 2 => H is a hyperplane => P is Playfair
    rw [Set.not_subsingleton_iff] at hH_sub
    obtain ⟨u, huH, v, hvH, huv⟩ := hH_sub
    have hH_rk_ge2 : (2 : Cardinal.{u}) ≤ rank H := by
      have hpair : ({u, v} : Set (SpreadCompletion P)) ⊆ H := by
        rintro w (rfl | rfl) <;> assumption
      have hr2 : rank ({u, v} : Set (SpreadCompletion P)) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2
      rw [← hr2]; exact rank_mono hpair
    have hH_rk2 : rank H = 2 := cardinal_eq_nat_of_le_of_lt hH_rk_ge2 (by simpa using hH_rk_lt3)
    have hH_hyp : IsHyperplane H Set.univ := by
      rw [isHyperplane_iff_relRank_eq_one isFlat_univ hH_flat (Set.subset_univ _)
        (hRkSC.isKRanked _)]
      have hadd := rank_eq_add_relRank (flatHull_mono (Set.subset_univ H))
        (hasKExchange_of_hasExchange hExSC _)
      rw [hSC_plane, hH_rk2] at hadd
      have hadd' : (2 : Cardinal.{u}) + 1 = 2 + relRank H Set.univ := by rw [← hadd]; norm_num
      exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
    have hP_aff : IsAffine P := by
      have hP_equiv : LinerEquiv P (Set.range (Sum.inl : P → SpreadCompletion P)) :=
        { toFun := fun p => ⟨Sum.inl p, p, rfl⟩
          invFun := fun q => Classical.choose q.2
          left_inv := fun p => Sum.inl_injective
            (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, Sum.inl q = Sum.inl p))
          right_inv := fun q => Subtype.ext (Classical.choose_spec q.2)
          map_L_iff := fun {_ _ _} => Iff.rfl }
      have hAff_r :=
        ((isAffine_tfae_of_isProjectiveCompletion hPC).out 3 2).mp (hH_eq.symm ▸ hH_hyp)
      exact (parallelity_invariance hP_equiv 0).2.2.1.mpr hAff_r
    have hP_play : IsPlayfair P := by
      have hcard : (2 : Cardinal.{u}) < #P := by
        have h1 : (3 : Cardinal.{u}) ≤ #(line (⟨a, hLP ha.1⟩ : P) ⟨b, hLP hb.1⟩) :=
          hP_3long _ ⟨⟨a, hLP ha.1⟩, ⟨b, hLP hb.1⟩, fun h => hab (congrArg Subtype.val h), rfl⟩
        exact lt_of_lt_of_le (by norm_num) (le_trans h1 (Cardinal.mk_set_le _))
      exact ((playfair_tfae hcard).out 2 1).mp
        (And.intro hP_aff (And.intro (isRegular_iff_forall_isKRegular.mp hP_reg 3) hP_3long))
    let LP : Set P := Subtype.val ⁻¹' L
    let L'P : Set P := Subtype.val ⁻¹' L'
    have hLP_line : IsLine LP := ⟨⟨a, hLP ha.1⟩, ⟨b, hLP hb.1⟩,
      fun h => hab (congrArg Subtype.val h), by
        ext w; change w.1 ∈ L ↔ w.1 ∈ line a b; rw [hcop.1.line_eq ha.1 hb.1 hab]⟩
    have hL'P_line : IsLine L'P := ⟨⟨a', hL'P ha'.1⟩, ⟨b', hL'P hb'.1⟩,
      fun h => ha'b' (congrArg Subtype.val h), by
        ext w; change w.1 ∈ L' ↔ w.1 ∈ line a' b'; rw [hcop.2.1.line_eq ha'.1 hb'.1 ha'b']⟩
    have hcopP : Coplanar LP L'P := ⟨hLP_line, hL'P_line, by
      rw [← hP_plane]; exact rank_mono (Set.subset_univ _)⟩
    have hac_disjP : line (⟨a, hLP ha.1⟩ : P) ⟨c', hL'P hc'.1⟩ ∩
        line ⟨a', hL'P ha'.1⟩ ⟨c, hLP hc.1⟩ = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩
      exact not_mem_of_inter_eq_empty hac_disj h1 h2
    have hab_interP : line (⟨a, hLP ha.1⟩ : P) ⟨b', hL'P hb'.1⟩ ∩
        line ⟨a', hL'P ha'.1⟩ ⟨b, hLP hb.1⟩ = {⟨x, hxP⟩} := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact Subtype.ext (Set.mem_singleton_iff.mp (hab_inter ▸ ⟨h1, h2⟩))
      · rintro rfl; exact hx
    obtain ⟨y, ⟨hy_eqP, hxy1P, hxy2P⟩, _⟩ :=
      pappian_playfair_parallel_axis hP_play hP_pap hcopP
        ha hb hc (fun h => hab (congrArg Subtype.val h))
        (fun h => hac (congrArg Subtype.val h)) (fun h => hbc (congrArg Subtype.val h))
        ha' hb' hc' (fun h => ha'b' (congrArg Subtype.val h))
        (fun h => ha'c' (congrArg Subtype.val h)) (fun h => hb'c' (congrArg Subtype.val h))
        hac_disjP hab_interP
    have hy_eq : line b c' ∩ line b' c = {y.1} := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have hwP : w ∈ P := hsubP (hLP hb.1) (hL'P hc'.1) h1
        have hw_mem : (⟨w, hwP⟩ : P) ∈ ({y} : Set P) := hy_eqP ▸ ⟨h1, h2⟩
        exact congrArg Subtype.val (Set.mem_singleton_iff.mp hw_mem)
      · rintro rfl
        have hy_mem : y ∈ line (⟨b, hLP hb.1⟩ : P) ⟨c', hL'P hc'.1⟩ ∩
            line ⟨b', hL'P hb'.1⟩ ⟨c, hLP hc.1⟩ := hy_eqP.symm ▸ Set.mem_singleton y
        exact hy_mem
    have hxy1 : line x y.1 ∩ line a c' = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩
      exact not_mem_of_inter_eq_empty hxy1P (x := ⟨w, hsubP hxP y.2 h1⟩) h1 h2
    have hxy2 : line x y.1 ∩ line a' c = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩
      exact not_mem_of_inter_eq_empty hxy2P (x := ⟨w, hsubP hxP y.2 h1⟩) h1 h2
    refine ⟨y.1, ⟨hy_eq, hxy1, hxy2⟩, ?_⟩
    rintro y' ⟨hy'eq, _, _⟩
    exact Set.singleton_eq_singleton_iff.mp (hy'eq.symm.trans hy_eq)

/-- **Theorem 21.4.8 (with `#(flatHull (L ∪ L')) ≠ 10`).** -/
theorem pappian_proclus_parallel_axis
    (hProcl : IsProclus X) (hPap : IsPappian X)
    {L L' : Set X} (hcop : Coplanar L L') (hnot10 : #(flatHull (L ∪ L')) ≠ 10)
    {a b c a' b' c' x : X}
    (ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')
    (hac_disj : line a c' ∩ line a' c = ∅)
    (hab_inter : line a b' ∩ line a' b = {x}) :
    ∃! y : X, line b c' ∩ line b' c = {y} ∧
      line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅ := by
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
  let P : Set X := flatHull (L ∪ L')
  have hP : IsPlane P := by
    have hP1 : IsPlane (flatHull (insert a' L)) := isPlane_flatHull_insert hcop.1 ha'.2
    have hsub1 : flatHull (insert a' L) ⊆ P :=
      flatHull_mono (Set.insert_subset (Or.inr ha'.1) Set.subset_union_left)
    exact ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop.2.2)
      (by rw [← hP1.2]; exact rank_mono hsub1)⟩
  have hP_plane : IsPlaneLiner P := by
    rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (by rw [hP.2]; exact hEx3), hP.2]
  have hPA3 : IsProaffine X ∧ IsKProregular X 3 := ((proclus_tfae (X := X)).out 1 2).mp hProcl
  have hPA : IsProaffine X := hPA3.1
  have hPA_P : IsProaffine P := fun o x y p hp => by
    obtain ⟨u, hu, huniq⟩ := hPA o.1 x.1 y.1 p.1 hp
    refine ⟨⟨u, hP.1 o.1 o.2 y.1 y.2 hu⟩, hu, fun v hv => ?_⟩
    obtain ⟨t, ht1, ht2⟩ := huniq v.1 ⟨hv.1, fun h => hv.2 (Subtype.ext h)⟩
    exact ⟨⟨t, hP.1 o.1 o.2 x.1 x.2 ht2⟩, ht1, ht2⟩
  have h3pro_X : IsKProregular X 3 := isKProregular_three_of_isProclus hProcl
  have h3pro_P : IsKProregular P 3 := by
    rw [isKProregular_three_iff_axiom3Proregular]
    rw [isKProregular_three_iff_axiom3Proregular] at h3pro_X
    intro o a₁ b₁ u v x₁ y₁ z p h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨s, w, hs, hw, hszw⟩ := h3pro_X o.1 a₁.1 b₁.1 u.1 v.1 x₁.1 y₁.1 z.1 p.1
      h1 h2 h3 h4 h5 h6 (Subtype.val_injective.ne h7) (Subtype.val_injective.ne h8)
    exact ⟨⟨s, hP.1 o.1 o.2 a₁.1 a₁.2 hs⟩, ⟨w, hP.1 o.1 o.2 u.1 u.2 hw⟩, hs, hw, hszw⟩
  have hP_procl : IsProclus P := ((proclus_tfae (X := P)).out 2 1).mp (And.intro hPA_P h3pro_P)
  have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
  have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  have hx : x ∈ line a b' ∩ line a' b := hab_inter ▸ Set.mem_singleton x
  have hxP : x ∈ P := hP.1 _ (hLP ha.1) _ (hL'P hb'.1) hx.1
  have hP_notProj : ¬ IsProjective P := fun hProjP => by
    obtain ⟨w, hw1, hw2⟩ := hProjP.inter_nonempty_of_subset_plane ⟨isFlat_univ, hP_plane⟩
      ⟨⟨a, hLP ha.1⟩, ⟨c', hL'P hc'.1⟩, fun h => ha.2 (Subtype.mk.inj h ▸ hc'.1), rfl⟩
      ⟨⟨a', hL'P ha'.1⟩, ⟨c, hLP hc.1⟩, fun h => ha'.2 (Subtype.mk.inj h ▸ hc.1), rfl⟩
      (Set.subset_univ _) (Set.subset_univ _)
    exact not_mem_of_inter_eq_empty hac_disj hw1 hw2
  have hP_3long : IsLong P 3 := by
    by_contra hnot3
    have ⟨_, hle6, _⟩ := small_proclus_plane_structure hP_procl hP_plane hP_notProj hnot3
    have hne_cross : ∀ {u v : X}, u ∈ L \ L' → v ∈ L' \ L → u ≠ v :=
      fun hu hv h => hu.2 (h ▸ hv.1)
    have hx_not_L : x ∉ L := fun hxL => by
      have hxb : x ≠ b := fun h => hb'.2 ((by
        rw [← hcop.1.line_eq ha.1 hb.1 hab]
        exact (line_eq_of_mem (refl_left a b') (h ▸ hx.1) hab).symm : line a b' = L) ▸
        refl_right a b')
      exact ha'.2 ((by
        rw [← hcop.1.line_eq hxL hb.1 hxb]
        exact (line_eq_of_mem hx.2 (refl_right a' b) hxb).symm : line a' b = L) ▸
        refl_left a' b)
    have hx_not_L' : x ∉ L' := fun hxL' => by
      have hxb' : x ≠ b' := fun h => hb.2 ((by
        rw [← hcop.2.1.line_eq ha'.1 hb'.1 ha'b']
        exact (line_eq_of_mem (refl_left a' b) (h ▸ hx.2) ha'b').symm : line a' b = L') ▸
        refl_right a' b)
      exact ha.2 ((by
        rw [← hcop.2.1.line_eq hxL' hb'.1 hxb']
        exact (line_eq_of_mem hx.1 (refl_right a b') hxb').symm : line a b' = L') ▸
        refl_left a b')
    classical
    let S : Finset P := {⟨a, hLP ha.1⟩, ⟨b, hLP hb.1⟩, ⟨c, hLP hc.1⟩,
      ⟨a', hL'P ha'.1⟩, ⟨b', hL'P hb'.1⟩, ⟨c', hL'P hc'.1⟩, ⟨x, hxP⟩}
    have hcard7 : S.card = 7 := by
      have hne_xL : ∀ u ∈ L, u ≠ x := fun u hu h => hx_not_L (h ▸ hu)
      have hne_xL' : ∀ u ∈ L', u ≠ x := fun u hu h => hx_not_L' (h ▸ hu)
      simp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne_xL' c' hc'.1]
      · simp [hb'c', hne_xL' b' hb'.1]
      · simp [ha'b', ha'c', hne_xL' a' ha'.1]
      · simp [hne_cross hc ha', hne_cross hc hb', hne_cross hc hc', hne_xL c hc.1]
      · simp [hbc, hne_cross hb ha', hne_cross hb hb', hne_cross hb hc', hne_xL b hb.1]
      · simp [hab, hac, hne_cross ha ha', hne_cross ha hb', hne_cross ha hc', hne_xL a ha.1]
    have h7le : (7 : Cardinal.{u}) ≤ #P := by
      have h1 : (#(S : Set P) : Cardinal.{u}) ≤ #P := Cardinal.mk_set_le (S : Set P)
      rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset, hcard7] at h1
      simpa using h1
    exact absurd (le_trans h7le hle6) (by norm_num)
  have hReg_P : IsRegular P := by
    rw [isRegular_iff_isKRegular_rank_univ, hP_plane,
      isKRegular_iff_isKProregular_of_isLong_three hP_3long 3]
    exact h3pro_P
  have hCR : IsCompletelyRegular P :=
    isCompletelyRegular_of_isPappian_isProaffine_isRegular (hPap.subliner_of_isFlat hP.1)
      hPA_P hReg_P hnot10
  exact pappian_proclus_parallel_axis_of_isCompletelyRegular hProcl hPap hcop hCR
    ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c' hac_disj hab_inter

/-- **Corollary 21.4.9.** Let `X` be a Pappian completely regular liner and let `H` be a
hyperplane in the spread completion `SpreadCompletion X` containing the boundary
`Set.range Sum.inr`. Then the affine subliner `SpreadCompletion X \ H` is Pappian. -/
theorem isPappian_sdiff_hyperplane_spreadCompletion
    (hPap : IsPappian X) (hCR : IsCompletelyRegular X)
    {H : Set (SpreadCompletion X)}
    (hH : @IsHyperplane (SpreadCompletion X) (spreadCompletionLiner hCR.1) H Set.univ)
    (hBsub : Set.range (Sum.inr : Boundary X → SpreadCompletion X) ⊆ H) :
    letI := spreadCompletionLiner hCR.1
    IsPappian (Set.univ \ H : Set (SpreadCompletion X)) := by
  let := spreadCompletionLiner hCR.1
  have hProjSC : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
  have hAffA : IsAffine (Set.univ \ H : Set (SpreadCompletion X)) :=
    (isAffine_and_isRegular_sdiff_of_isHyperplane hProjSC hH).1
  rw [isPappian_iff_hasAffinePappus_of_isAffine hAffA]
  intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    hab_disj hbc_disj
  by_contra hne_ac
  obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.mpr hne_ac
  have hinl_of_A : ∀ p : (Set.univ \ H : Set (SpreadCompletion X)), ∃ q : X, p.1 = Sum.inl q := by
    intro p
    cases hp : p.1 with
    | inl q => exact ⟨q, rfl⟩
    | inr d => exfalso; exact p.2.2 (hBsub ⟨d, hp.symm⟩)
  obtain ⟨a₀, ha₀⟩ := hinl_of_A a
  obtain ⟨b₀, hb₀⟩ := hinl_of_A b
  obtain ⟨c₀, hc₀⟩ := hinl_of_A c
  obtain ⟨a'₀, ha'₀⟩ := hinl_of_A a'
  obtain ⟨b'₀, hb'₀⟩ := hinl_of_A b'
  obtain ⟨c'₀, hc'₀⟩ := hinl_of_A c'
  obtain ⟨z₀, hz₀⟩ := hinl_of_A z
  obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
  obtain ⟨o₀, ho₀⟩ := hinl_of_A o
  have hab₀ : a₀ ≠ b₀ := fun h => hab (Subtype.ext (ha₀.trans (h ▸ hb₀.symm)))
  have hac₀ : a₀ ≠ c₀ := fun h => hac (Subtype.ext (ha₀.trans (h ▸ hc₀.symm)))
  have hbc₀ : b₀ ≠ c₀ := fun h => hbc (Subtype.ext (hb₀.trans (h ▸ hc₀.symm)))
  have ha'b'₀ : a'₀ ≠ b'₀ := fun h => ha'b' (Subtype.ext (ha'₀.trans (h ▸ hb'₀.symm)))
  have ha'c'₀ : a'₀ ≠ c'₀ := fun h => ha'c' (Subtype.ext (ha'₀.trans (h ▸ hc'₀.symm)))
  have hb'c'₀ : b'₀ ≠ c'₀ := fun h => hb'c' (Subtype.ext (hb'₀.trans (h ▸ hc'₀.symm)))
  have hL_eq : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
  have hL'_eq : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
  let L_SC : Set (SpreadCompletion X) := line (Sum.inl a₀) (Sum.inl b₀)
  let L'_SC : Set (SpreadCompletion X) := line (Sum.inl a'₀) (Sum.inl b'₀)
  have hconcSC : Concurrent L_SC L'_SC :=
    Concurrent.of_inter_nonempty_ne
      ⟨Sum.inl a₀, Sum.inl b₀, fun h => hab₀ (Sum.inl_injective h), rfl⟩
      ⟨Sum.inl a'₀, Sum.inl b'₀, fun h => ha'b'₀ (Sum.inl_injective h), rfl⟩
      (fun h => ha.2 (by
        rw [hL'_eq]; change a.1 ∈ line a'.1 b'.1; rw [ha₀, ha'₀, hb'₀]
        change Sum.inl a₀ ∈ L'_SC; rw [← h]; exact refl_left _ _))
      ⟨Sum.inl o₀,
        by
          have := hoL; rw [hL_eq] at this; change o.1 ∈ line a.1 b.1 at this
          rwa [ho₀, ha₀, hb₀] at this,
        by
          have := hoL'; rw [hL'_eq] at this; change o.1 ∈ line a'.1 b'.1 at this
          rwa [ho₀, ha'₀, hb'₀] at this⟩
  let P_SC : Set (SpreadCompletion X) := flatHull (L_SC ∪ L'_SC)
  have hP_SC : IsPlane P_SC := hconcSC.isPlane_flatHull_union
  have hsubP : ∀ {u v : SpreadCompletion X}, u ∈ P_SC → v ∈ P_SC → line u v ⊆ P_SC :=
    fun hu hv => hP_SC.1 _ hu _ hv
  have hLP : L_SC ⊆ P_SC := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
  have hL'P : L'_SC ⊆ P_SC := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  have hc_in : (Sum.inl c₀ : SpreadCompletion X) ∈ L_SC := by
    have := hc.1; rw [hL_eq] at this; change c.1 ∈ line a.1 b.1 at this; rwa [hc₀, ha₀, hb₀] at this
  have hc'_in : (Sum.inl c'₀ : SpreadCompletion X) ∈ L'_SC := by
    have := hc'.1; rw [hL'_eq] at this; change c'.1 ∈ line a'.1 b'.1 at this
    rwa [hc'₀, ha'₀, hb'₀] at this
  have hne_ab' : (Sum.inl a₀ : SpreadCompletion X) ≠ Sum.inl b'₀ :=
    fun h => ha.2 (Subtype.ext (ha₀.trans (h.trans hb'₀.symm)) ▸ hb'.1)
  have hne_a'b : (Sum.inl a'₀ : SpreadCompletion X) ≠ Sum.inl b₀ :=
    fun h => ha'.2 (Subtype.ext (ha'₀.trans (h.trans hb₀.symm)) ▸ hb.1)
  have hne_bc' : (Sum.inl b₀ : SpreadCompletion X) ≠ Sum.inl c'₀ :=
    fun h => hb.2 (Subtype.ext (hb₀.trans (h.trans hc'₀.symm)) ▸ hc'.1)
  have hne_b'c : (Sum.inl b'₀ : SpreadCompletion X) ≠ Sum.inl c₀ :=
    fun h => hb'.2 (Subtype.ext (hb'₀.trans (h.trans hc₀.symm)) ▸ hc.1)
  obtain ⟨x, hx1, hx2⟩ := hProjSC.inter_nonempty_of_subset_plane hP_SC
    ⟨Sum.inl a₀, Sum.inl b'₀, hne_ab', rfl⟩ ⟨Sum.inl a'₀, Sum.inl b₀, hne_a'b, rfl⟩
    (hsubP (hLP (refl_left _ _)) (hL'P (refl_right _ _)))
    (hsubP (hL'P (refl_left _ _)) (hLP (refl_right _ _)))
  obtain ⟨y, hy1, hy2⟩ := hProjSC.inter_nonempty_of_subset_plane hP_SC
    ⟨Sum.inl b₀, Sum.inl c'₀, hne_bc', rfl⟩ ⟨Sum.inl b'₀, Sum.inl c₀, hne_b'c, rfl⟩
    (hsubP (hLP (refl_right _ _)) (hL'P hc'_in))
    (hsubP (hL'P (refl_right _ _)) (hLP hc_in))
  have hxH : x ∈ H := by
    by_contra hxA
    have h1 : (⟨x, trivial, hxA⟩ : (Set.univ \ H : Set (SpreadCompletion X))) ∈ line a b' := by
      change x ∈ line a.1 b'.1; rw [ha₀, hb'₀]; exact hx1
    have h2 : (⟨x, trivial, hxA⟩ : (Set.univ \ H : Set (SpreadCompletion X))) ∈ line a' b := by
      change x ∈ line a'.1 b.1; rw [ha'₀, hb₀]; exact hx2
    exact not_mem_of_inter_eq_empty hab_disj h1 h2
  have hyH : y ∈ H := by
    by_contra hyA
    have h1 : (⟨y, trivial, hyA⟩ : (Set.univ \ H : Set (SpreadCompletion X))) ∈ line b c' := by
      change y ∈ line b.1 c'.1; rw [hb₀, hc'₀]; exact hy1
    have h2 : (⟨y, trivial, hyA⟩ : (Set.univ \ H : Set (SpreadCompletion X))) ∈ line b' c := by
      change y ∈ line b'.1 c.1; rw [hb'₀, hc₀]; exact hy2
    exact not_mem_of_inter_eq_empty hbc_disj h1 h2
  have hz1' : z₀ ∈ line a₀ c'₀ := by
    change z.1 ∈ line a.1 c'.1 at hz1; rw [hz₀, ha₀, hc'₀] at hz1; exact hz1
  have hz2' : z₀ ∈ line a'₀ c₀ := by
    change z.1 ∈ line a'.1 c.1 at hz2; rw [hz₀, ha'₀, hc₀] at hz2; exact hz2
  have hconcX : Concurrent (line a₀ b₀) (line a'₀ b'₀) :=
    Concurrent.of_inter_nonempty_ne ⟨a₀, b₀, hab₀, rfl⟩ ⟨a'₀, b'₀, ha'b'₀, rfl⟩
      (fun h => ha.2 (by
        rw [hL'_eq]; change a.1 ∈ line a'.1 b'.1; rw [ha₀, ha'₀, hb'₀]
        change a₀ ∈ line a'₀ b'₀; rw [← h]; exact refl_left a₀ b₀))
      ⟨o₀,
        by
          have := hoL; rw [hL_eq] at this; change o.1 ∈ line a.1 b.1 at this
          rw [ho₀, ha₀, hb₀] at this; exact this,
        by
          have := hoL'; rw [hL'_eq] at this; change o.1 ∈ line a'.1 b'.1 at this
          rw [ho₀, ha'₀, hb'₀] at this; exact this⟩
  have hmemL : ∀ {p : (Set.univ \ H : Set (SpreadCompletion X))} {q : X}, p.1 = Sum.inl q →
      (p ∈ L ↔ q ∈ line a₀ b₀) := fun {p _} hp => by
    rw [hL_eq]; change p.1 ∈ line a.1 b.1 ↔ _; rw [hp, ha₀, hb₀]; rfl
  have hmemL' : ∀ {p : (Set.univ \ H : Set (SpreadCompletion X))} {q : X}, p.1 = Sum.inl q →
      (p ∈ L' ↔ q ∈ line a'₀ b'₀) := fun {p _} hp => by
    rw [hL'_eq]; change p.1 ∈ line a'.1 b'.1 ↔ _; rw [hp, ha'₀, hb'₀]; rfl
  have haX : a₀ ∈ line a₀ b₀ \ line a'₀ b'₀ :=
    ⟨refl_left a₀ b₀, fun h => ha.2 ((hmemL' ha₀).mpr h)⟩
  have hbX : b₀ ∈ line a₀ b₀ \ line a'₀ b'₀ :=
    ⟨refl_right a₀ b₀, fun h => hb.2 ((hmemL' hb₀).mpr h)⟩
  have hcX : c₀ ∈ line a₀ b₀ \ line a'₀ b'₀ :=
    ⟨(hmemL hc₀).mp hc.1, fun h => hc.2 ((hmemL' hc₀).mpr h)⟩
  have ha'X : a'₀ ∈ line a'₀ b'₀ \ line a₀ b₀ :=
    ⟨refl_left a'₀ b'₀, fun h => ha'.2 ((hmemL ha'₀).mpr h)⟩
  have hb'X : b'₀ ∈ line a'₀ b'₀ \ line a₀ b₀ :=
    ⟨refl_right a'₀ b'₀, fun h => hb'.2 ((hmemL hb'₀).mpr h)⟩
  have hc'X : c'₀ ∈ line a'₀ b'₀ \ line a₀ b₀ :=
    ⟨(hmemL' hc'₀).mp hc'.1, fun h => hc'.2 ((hmemL hc'₀).mpr h)⟩
  have hCR_P : IsCompletelyRegular (flatHull (line a₀ b₀ ∪ line a'₀ b'₀)) := by
    let PX : Set X := flatHull (line a₀ b₀ ∪ line a'₀ b'₀)
    have hPX_flat : IsFlat PX := isFlat_flatHull _
    have hPX_reg : IsRegular PX := by
      have hRegX := isRegular_of_isCompletelyRegular hCR
      intro A hA u hu v hv
      apply Set.Subset.antisymm
      · intro w hw
        have h1 : w.1 ∈ flatHull (insert v.1 (Subtype.val '' A)) := by
          have hfl : IsFlat {q : PX | q.1 ∈ flatHull (insert v.1 (Subtype.val '' A))} :=
            fun p₁ h₁ p₂ h₂ r hr => isFlat_flatHull _ p₁.1 h₁ p₂.1 h₂ hr
          exact flatHull_minimal hfl (by
            rintro q (rfl | hq)
            · exact subset_flatHull _ (Set.mem_insert _ _)
            · exact subset_flatHull _ (Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩)) hw
        have hA' : IsFlat (Subtype.val '' A) := by
          intro p₁ hp₁ p₂ hp₂ r hr
          obtain ⟨q₁, hq₁, rfl⟩ := hp₁; obtain ⟨q₂, hq₂, rfl⟩ := hp₂
          exact ⟨⟨r, hPX_flat q₁.1 q₁.2 q₂.1 q₂.2 hr⟩, hA q₁ hq₁ q₂ hq₂ hr, rfl⟩
        have hv' : v.1 ∉ Subtype.val '' A := fun ⟨q, hq, hqv⟩ => hv (Subtype.ext hqv ▸ hq)
        rw [hRegX _ hA' u.1 ⟨u, hu, rfl⟩ v.1 hv'] at h1
        rw [mem_lineUnion] at h1
        obtain ⟨_, ⟨q, hq, rfl⟩, r, hr, hwr⟩ := h1
        exact mem_lineUnion.mpr ⟨q, hq, ⟨r, hPX_flat u.1 u.2 v.1 v.2 hr⟩, hr, hwr⟩
      · exact lineUnion_line_subset_flatHull_insert hu
    by_cases hProjPX : IsProjective PX
    · have h3rkP : IsKRanked PX 3 :=
      (isRanked_and_hasExchange_of_isProjective hProjPX).1.isKRanked 3
      have hrkP : rank (Set.univ : Set PX) = 3 := by
        have hExX := (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular
            (isRegular_of_isCompletelyRegular hCR)).1).2
        rw [rank_univ_subliner_of_isFlat hPX_flat (hasKExchange_of_hasExchange hExX _)]
        exact hconcX.isPlane_flatHull_union.2
      have : IsEmpty (Boundary PX) :=
        isEmpty_boundary_of_isProjective_of_rank_ne_two hProjPX (by rw [hrkP]; norm_num)
      let := spreadCompletionLiner h3rkP
      exact ⟨h3rkP, (regularity_invariance (spreadCompletionEquivSelfOfIsEmpty h3rkP) 0).2.1.mp
        (isStronglyRegular_of_isProjective hProjPX)⟩
    · apply ((isCompletelyRegular_tfae hProjPX).out 1 3).mpr
      have hP_SC_eq : P_SC = spreadBar PX := by
        rw [← spreadCompletion_flatHull_inl_image hCR.1 hPX_flat]
        apply Set.Subset.antisymm
        · apply flatHull_minimal (isFlat_flatHull _)
          rintro q (hq | hq)
          · exact isFlat_flatHull (Sum.inl '' PX) _
              (subset_flatHull _ (Set.mem_image_of_mem Sum.inl
                (subset_flatHull _ (Or.inl (refl_left a₀ b₀)))))
              _ (subset_flatHull _ (Set.mem_image_of_mem Sum.inl
                (subset_flatHull _ (Or.inl (refl_right a₀ b₀))))) hq
          · exact isFlat_flatHull (Sum.inl '' PX) _
              (subset_flatHull _ (Set.mem_image_of_mem Sum.inl
                (subset_flatHull _ (Or.inr (refl_left a'₀ b'₀)))))
              _ (subset_flatHull _ (Set.mem_image_of_mem Sum.inl
                (subset_flatHull _ (Or.inr (refl_right a'₀ b'₀))))) hq
        · apply flatHull_minimal (isFlat_flatHull _)
          rintro _ ⟨q, hq, rfl⟩
          have hfl : IsFlat {p : X | (Sum.inl p : SpreadCompletion X) ∈ P_SC} :=
            fun p₁ h₁ p₂ h₂ r hr => hP_SC.1 _ h₁ _ h₂ hr
          exact flatHull_minimal hfl
            (Set.union_subset (fun p hp => hLP hp) (fun p hp => hL'P hp)) hq
      let S : Set P_SC := Subtype.val ⁻¹' (Sum.inl '' PX)
      let e : LinerEquiv PX S :=
        { toFun := fun p => ⟨⟨Sum.inl p.1, hP_SC_eq ▸ Or.inl ⟨p.1, p.2, rfl⟩⟩, p.1, p.2, rfl⟩
          invFun := fun q => ⟨Classical.choose q.2, (Classical.choose_spec q.2).1⟩
          left_inv := fun p => Subtype.ext (Sum.inl_injective (Classical.choose_spec
            (⟨p.1, p.2, rfl⟩ : ∃ r ∈ PX, Sum.inl r = Sum.inl p.1)).2)
          right_inv := fun q => Subtype.ext (Subtype.ext (Classical.choose_spec q.2).2)
          map_L_iff := fun {_ _ _} => Iff.rfl }
      have hSC_3 : IsLong (SpreadCompletion X) 3 := by
        have hXnotProj : ¬ IsProjective X := fun hProjX => hProjPX (hProjX.subliner hPX_flat)
        exact (isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR ⟨a₀⟩
          (Or.inr hXnotProj)).1.1
      have hP_SC_3 : IsLong P_SC 3 := by
        rintro M ⟨u, v, huv, rfl⟩
        rw [mk_line_subliner_of_isFlat hP_SC.1 u v]
        exact hSC_3 _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
      have hhor_flat : IsFlat (Set.univ \ S : Set P_SC) := by
        intro u hu v hv w hw
        refine ⟨trivial, fun hwS => ?_⟩
        obtain ⟨q, _, hqw⟩ := hwS
        have huB : u.1 ∈ Sum.inr '' (Set.univ : Set (Boundary X)) := by
          cases h : u.1 with
          | inr d => exact ⟨d, trivial, rfl⟩
          | inl p =>
            exfalso; apply hu.2
            have hpP : p ∈ PX := by
              have hu' : (Sum.inl p : SpreadCompletion X) ∈ spreadBar PX := hP_SC_eq ▸ (h ▸ u.2)
              rcases hu' with ⟨r, hr, hpr⟩ | ⟨d, _, hd⟩
              · exact Sum.inl_injective hpr ▸ hr
              · exact nomatch hd
            exact ⟨p, hpP, h.symm⟩
        have hvB : v.1 ∈ Sum.inr '' (Set.univ : Set (Boundary X)) := by
          cases h : v.1 with
          | inr d => exact ⟨d, trivial, rfl⟩
          | inl p =>
            exfalso; apply hv.2
            have hpP : p ∈ PX := by
              have hv' : (Sum.inl p : SpreadCompletion X) ∈ spreadBar PX := hP_SC_eq ▸ (h ▸ v.2)
              rcases hv' with ⟨r, hr, hpr⟩ | ⟨d, _, hd⟩
              · exact Sum.inl_injective hpr ▸ hr
              · exact nomatch hd
            exact ⟨p, hpP, h.symm⟩
        obtain ⟨d, _, hd⟩ := isFlat_boundary hCR.1 u.1 huB v.1 hvB hw
        exact Sum.inl_ne_inr (hqw.trans hd.symm)
      refine ⟨hPX_reg, P_SC, inferInstance, S, ⟨e⟩, ⟨⟨hP_SC_3, ?_⟩, hProjSC.subliner hP_SC.1, ?_⟩,
        hhor_flat⟩
      · intro huniv
        have ha_in : (⟨Sum.inl a₀, hLP (refl_left _ _)⟩ : P_SC) ∈ Set.univ \ S :=
          flatHull_minimal hhor_flat Set.Subset.rfl (by rw [huniv]; trivial)
        exact ha_in.2 ⟨a₀, subset_flatHull _ (Or.inl (refl_left _ _)), rfl⟩
      · intro hrk2
        exfalso
        have hrkPX : rank (Set.univ : Set PX) = 3 := by
          have hExX := (isRanked_and_hasExchange_of_isProregular
            (isProregular_and_isWeaklyRegular_of_isRegular
              (isRegular_of_isCompletelyRegular hCR)).1).2
          rw [rank_univ_subliner_of_isFlat hPX_flat (hasKExchange_of_hasExchange hExX _)]
          exact hconcX.isPlane_flatHull_union.2
        have := e.rank_image Set.univ
        rw [Set.image_univ, e.surjective.range_eq, hrk2, hrkPX] at this
        exact absurd this (by norm_num)
  cases hx_eq : x with
  | inl x₀ =>
    cases hy_eq : y with
    | inl y₀ =>
      have hPapX := hPap (line a₀ b₀) (line a'₀ b'₀) hconcX a₀ b₀ c₀ a'₀ b'₀ c'₀
        haX hbX hcX hab₀ hac₀ hbc₀ ha'X hb'X hc'X ha'b'₀ ha'c'₀ hb'c'₀
      have hx0 : x₀ ∈ line a₀ b'₀ ∩ line a'₀ b₀ :=
        ⟨by rw [hx_eq] at hx1; exact hx1, by rw [hx_eq] at hx2; exact hx2⟩
      have hy0 : y₀ ∈ line b₀ c'₀ ∩ line b'₀ c₀ :=
        ⟨by rw [hy_eq] at hy1; exact hy1, by rw [hy_eq] at hy2; exact hy2⟩
      have hz0 : z₀ ∈ line a₀ c'₀ ∩ line a'₀ c₀ := ⟨hz1', hz2'⟩
      have hrk2 : rank ((line a₀ b'₀ ∩ line a'₀ b₀) ∪ (line a₀ c'₀ ∩ line a'₀ c₀) ∪
          (line b₀ c'₀ ∩ line b'₀ c₀)) = 2 :=
        hPapX.resolve_left (rank_ne_zero_of_nonempty ⟨x₀, Or.inl (Or.inl hx0)⟩)
      have hx₀y₀ : x₀ ≠ y₀ := by
        intro h; subst h
        have hxb : x₀ ≠ b₀ := fun h' => hb'X.2 ((by
          exact (line_eq_of_mem (refl_left a₀ b'₀) (h' ▸ hx0.1) hab₀).symm :
            line a₀ b'₀ = line a₀ b₀) ▸ refl_right a₀ b'₀)
        have h1 : line a'₀ b₀ = line b₀ c'₀ :=
          (line_eq_of_mem hx0.2 (refl_right a'₀ b₀) hxb).symm.trans
            (line_eq_of_mem hy0.1 (refl_left b₀ c'₀) hxb)
        have hL'eq : line a'₀ b₀ = line a'₀ b'₀ :=
          (line_eq_of_mem (refl_left a'₀ b₀) (h1 ▸ refl_right b₀ c'₀) ha'c'₀).symm.trans
            (line_eq_of_mem (refl_left a'₀ b'₀) hc'X.1 ha'c'₀)
        exact hbX.2 (hL'eq ▸ refl_right a'₀ b₀)
      obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank
        ((line a₀ b'₀ ∩ line a'₀ b₀) ∪ (line a₀ c'₀ ∩ line a'₀ c₀) ∪ (line b₀ c'₀ ∩ line b'₀ c₀))
      rw [hrk2] at hBmk
      obtain ⟨u, v, huv, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
        (le_of_eq hBmk.symm) (by rw [hBmk]; norm_num)
      rw [flatHull_pair] at hBsub
      have hz_xy : z₀ ∈ line x₀ y₀ := by
        have h1 : line u v = line x₀ y₀ :=
          (line_eq_of_mem (hBsub (Or.inl (Or.inl hx0))) (hBsub (Or.inr hy0)) hx₀y₀).symm
        exact h1 ▸ hBsub (Or.inl (Or.inr hz0))
      exact z.2.2 (hH.1 x hxH y hyH (by rw [hx_eq, hy_eq, hz₀]; exact hz_xy))
    | inr d_y =>
      have hbc_disjX : line b₀ c'₀ ∩ line b'₀ c₀ = ∅ := by
        ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩
        have hw1 : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl b₀) (Sum.inl c'₀) := h1
        have hw2 : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl b'₀) (Sum.inl c₀) := h2
        have hy1' : (Sum.inr d_y : SpreadCompletion X) ∈ line (Sum.inl b₀) (Sum.inl c'₀) := by
          rw [← hy_eq]; exact hy1
        have hy2' : (Sum.inr d_y : SpreadCompletion X) ∈ line (Sum.inl b'₀) (Sum.inl c₀) := by
          rw [← hy_eq]; exact hy2
        have hline_eq : line (Sum.inl b₀ : SpreadCompletion X) (Sum.inl c'₀) =
            line (Sum.inl b'₀) (Sum.inl c₀) :=
          (line_eq_of_mem hw1 hy1' Sum.inl_ne_inr).symm.trans
            (line_eq_of_mem hw2 hy2' Sum.inl_ne_inr)
        have hb_b'c : b₀ ∈ line b'₀ c₀ := by
          have : (Sum.inl b₀ : SpreadCompletion X) ∈ line (Sum.inl b'₀) (Sum.inl c₀) :=
            hline_eq ▸ refl_left _ _
          exact this
        exact hb'X.2 ((line_eq_of_mem hb_b'c (refl_right b'₀ c₀) hbc₀).symm.trans
          (line_eq_of_mem (refl_right a₀ b₀) hcX.1 hbc₀) ▸ refl_left b'₀ c₀)
      have hsub_ac : (line a₀ c'₀ ∩ line a'₀ c₀).Subsingleton := fun u hu v hv => by
        by_contra huv
        have h1 : line a₀ c'₀ = line a'₀ c₀ :=
          (line_eq_of_mem hu.1 hv.1 huv).symm.trans (line_eq_of_mem hu.2 hv.2 huv)
        exact ha'X.2 ((line_eq_of_mem (h1 ▸ refl_left a₀ c'₀) (refl_right a'₀ c₀) hac₀).symm.trans
          (line_eq_of_mem (refl_left a₀ b₀) hcX.1 hac₀) ▸ refl_left a'₀ c₀)
      have hcopX : Coplanar (line a₀ b₀) (line a'₀ b'₀) :=
        ⟨hconcX.1, hconcX.2.1, by rw [← rank_flatHull, hconcX.isPlane_flatHull_union.2]⟩
      obtain ⟨x₂, ⟨hx₂_eq, hzx2, _⟩, _⟩ :=
        pappian_proclus_parallel_axis_of_isCompletelyRegular
          (isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)) hPap hcopX hCR_P
          hcX haX hbX hac₀.symm hbc₀.symm hab₀ hc'X ha'X hb'X ha'c'₀.symm hb'c'₀.symm ha'b'₀
          (by rw [Set.inter_comm, line_comm c₀ b'₀, line_comm c'₀ b₀]; exact hbc_disjX)
          (by
            have h := Set.Subsingleton.eq_singleton_of_mem hsub_ac ⟨hz1', hz2'⟩
            rw [Set.inter_comm, line_comm c₀ a'₀, line_comm c'₀ a₀]; exact h)
      have hx0 : x₀ ∈ line a₀ b'₀ ∩ line a'₀ b₀ :=
        ⟨by rw [hx_eq] at hx1; exact hx1, by rw [hx_eq] at hx2; exact hx2⟩
      have hx₂_eq_x₀ : x₂ = x₀ := (Set.mem_singleton_iff.mp (hx₂_eq ▸ hx0)).symm
      subst hx₂_eq_x₀
      have hz₀x₀ : z₀ ≠ x₂ := fun h => z.2.2 (by rw [hz₀, h, ← hx_eq]; exact hxH)
      have hz1_SC : (Sum.inl z₀ : SpreadCompletion X) ∈ line (Sum.inl a₀) (Sum.inl c'₀) := hz1'
      obtain ⟨q, hq1, hq2⟩ := hProjSC.inter_nonempty_of_subset_plane hP_SC
        ⟨Sum.inl z₀, Sum.inl x₂, fun h => hz₀x₀ (Sum.inl_injective h), rfl⟩
        ⟨Sum.inl c₀, Sum.inl b'₀, hne_b'c.symm, rfl⟩
        (hsubP
          (hsubP (hLP (refl_left (Sum.inl a₀ : SpreadCompletion X) (Sum.inl b₀))) (hL'P hc'_in)
            hz1_SC)
          (hx_eq ▸ hsubP (hLP (refl_left (Sum.inl a₀ : SpreadCompletion X) (Sum.inl b₀)))
            (hL'P (refl_right (Sum.inl a'₀ : SpreadCompletion X) (Sum.inl b'₀))) hx1))
        (hsubP (hLP hc_in) (hL'P (refl_right _ _)))
      cases q with
      | inl p => exact not_mem_of_inter_eq_empty hzx2 hq1 hq2
      | inr d =>
        have hdy : d = d_y := by
          have hL_bc : IsLine (line (Sum.inl c₀ : SpreadCompletion X) (Sum.inl b'₀)) :=
            ⟨Sum.inl c₀, Sum.inl b'₀, hne_b'c.symm, rfl⟩
          have h2 := (spreadCompletion_line_inter_carrier hCR.1 hL_bc
            ⟨c₀, refl_left _ _⟩).2 d_y (by rw [line_comm, ← hy_eq]; exact hy2)
          have h3 : (Sum.inr d : SpreadCompletion X) ∈
              insert (Sum.inr d_y) (Sum.inl '' (Sum.inl ⁻¹' line (Sum.inl c₀) (Sum.inl b'₀))) :=
            h2.2 ▸ hq2
          rcases h3 with heq | ⟨_, _, heq⟩
          · exact Sum.inr_injective heq
          · exact absurd heq Sum.inl_ne_inr
        subst hdy
        have hz_xy : (Sum.inl z₀ : SpreadCompletion X) ∈ line (Sum.inl x₂) (Sum.inr d) :=
          mem_line_left_of_mem hq1 Sum.inl_ne_inr
        exact z.2.2 (hH.1 x hxH y hyH (by rw [hx_eq, hy_eq, hz₀]; exact hz_xy))
  | inr d_x =>
    have hab_disjX : line a₀ b'₀ ∩ line a'₀ b₀ = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2⟩
      have hw1 : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl a₀) (Sum.inl b'₀) := h1
      have hw2 : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl a'₀) (Sum.inl b₀) := h2
      have hx1' : (Sum.inr d_x : SpreadCompletion X) ∈ line (Sum.inl a₀) (Sum.inl b'₀) := by
        rw [← hx_eq]; exact hx1
      have hx2' : (Sum.inr d_x : SpreadCompletion X) ∈ line (Sum.inl a'₀) (Sum.inl b₀) := by
        rw [← hx_eq]; exact hx2
      have hline_eq : line (Sum.inl a₀ : SpreadCompletion X) (Sum.inl b'₀) =
          line (Sum.inl a'₀) (Sum.inl b₀) :=
        (line_eq_of_mem hw1 hx1' Sum.inl_ne_inr).symm.trans
          (line_eq_of_mem hw2 hx2' Sum.inl_ne_inr)
      have ha_a'b : a₀ ∈ line a'₀ b₀ := by
        have : (Sum.inl a₀ : SpreadCompletion X) ∈ line (Sum.inl a'₀) (Sum.inl b₀) :=
          hline_eq ▸ refl_left _ _
        exact this
      exact ha'X.2 ((line_eq_of_mem ha_a'b (refl_right a'₀ b₀) hab₀).symm ▸ refl_left a'₀ b₀)
    have hsub_ac : (line a₀ c'₀ ∩ line a'₀ c₀).Subsingleton := fun u hu v hv => by
      by_contra huv
      have h1 : line a₀ c'₀ = line a'₀ c₀ :=
        (line_eq_of_mem hu.1 hv.1 huv).symm.trans (line_eq_of_mem hu.2 hv.2 huv)
      exact ha'X.2 ((line_eq_of_mem (h1 ▸ refl_left a₀ c'₀) (refl_right a'₀ c₀) hac₀).symm.trans
        (line_eq_of_mem (refl_left a₀ b₀) hcX.1 hac₀) ▸ refl_left a'₀ c₀)
    have hcopX : Coplanar (line a₀ b₀) (line a'₀ b'₀) :=
      ⟨hconcX.1, hconcX.2.1, by rw [← rank_flatHull, hconcX.isPlane_flatHull_union.2]⟩
    obtain ⟨y₀, ⟨hy₀_eq, hzy, _⟩, _⟩ :=
      pappian_proclus_parallel_axis_of_isCompletelyRegular
        (isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)) hPap hcopX hCR_P
        haX hcX hbX hac₀ hab₀ hbc₀.symm ha'X hc'X hb'X ha'c'₀ ha'b'₀ hb'c'₀.symm
        hab_disjX (Set.Subsingleton.eq_singleton_of_mem hsub_ac ⟨hz1', hz2'⟩)
    have hy_eq : y = Sum.inl y₀ := by
      have hy0_mem : y₀ ∈ line c₀ b'₀ ∩ line c'₀ b₀ := hy₀_eq ▸ Set.mem_singleton y₀
      have hy0_1 : (Sum.inl y₀ : SpreadCompletion X) ∈ line (Sum.inl b₀) (Sum.inl c'₀) := by
        change y₀ ∈ line b₀ c'₀; rw [line_comm]; exact hy0_mem.2
      have hy0_2 : (Sum.inl y₀ : SpreadCompletion X) ∈ line (Sum.inl b'₀) (Sum.inl c₀) := by
        change y₀ ∈ line b'₀ c₀; rw [line_comm]; exact hy0_mem.1
      by_contra hne
      have hline_eq : line (Sum.inl b₀ : SpreadCompletion X) (Sum.inl c'₀) =
          line (Sum.inl b'₀) (Sum.inl c₀) :=
        (line_eq_of_mem hy1 hy0_1 hne).symm.trans (line_eq_of_mem hy2 hy0_2 hne)
      have hb_b'c : b₀ ∈ line b'₀ c₀ := by
        have : (Sum.inl b₀ : SpreadCompletion X) ∈ line (Sum.inl b'₀) (Sum.inl c₀) :=
          hline_eq ▸ refl_left _ _
        exact this
      exact hb'X.2 ((line_eq_of_mem hb_b'c (refl_right b'₀ c₀) hbc₀).symm.trans
        (line_eq_of_mem (refl_right a₀ b₀) hcX.1 hbc₀) ▸ refl_left b'₀ c₀)
    have hz₀y₀ : z₀ ≠ y₀ := fun h => z.2.2 (by rw [hz₀, h, ← hy_eq]; exact hyH)
    have hz1_SC : (Sum.inl z₀ : SpreadCompletion X) ∈ line (Sum.inl a₀) (Sum.inl c'₀) := hz1'
    obtain ⟨q, hq1, hq2⟩ := hProjSC.inter_nonempty_of_subset_plane hP_SC
      ⟨Sum.inl z₀, Sum.inl y₀, fun h => hz₀y₀ (Sum.inl_injective h), rfl⟩
      ⟨Sum.inl a₀, Sum.inl b'₀, hne_ab', rfl⟩
      (hsubP
        (hsubP (hLP (refl_left (Sum.inl a₀ : SpreadCompletion X) (Sum.inl b₀))) (hL'P hc'_in)
          hz1_SC)
        (hy_eq ▸ hsubP (hLP (refl_right (Sum.inl a₀ : SpreadCompletion X) (Sum.inl b₀)))
          (hL'P hc'_in) hy1))
      (hsubP (hLP (refl_left _ _)) (hL'P (refl_right _ _)))
    cases q with
    | inl p => exact not_mem_of_inter_eq_empty hzy hq1 hq2
    | inr d =>
      have hdx : d = d_x := by
        have hL_ab' : IsLine (line (Sum.inl a₀ : SpreadCompletion X) (Sum.inl b'₀)) :=
          ⟨Sum.inl a₀, Sum.inl b'₀, hne_ab', rfl⟩
        have h2 := (spreadCompletion_line_inter_carrier hCR.1 hL_ab'
          ⟨a₀, refl_left _ _⟩).2 d_x (by rw [← hx_eq]; exact hx1)
        have h3 : (Sum.inr d : SpreadCompletion X) ∈
            insert (Sum.inr d_x) (Sum.inl '' (Sum.inl ⁻¹' line (Sum.inl a₀) (Sum.inl b'₀))) :=
          h2.2 ▸ hq2
        rcases h3 with heq | ⟨_, _, heq⟩
        · exact Sum.inr_injective heq
        · exact absurd heq Sum.inl_ne_inr
      subst hdx
      have hz_xy : (Sum.inl z₀ : SpreadCompletion X) ∈ line (Sum.inr d) (Sum.inl y₀) := by
        rw [line_comm]
        exact mem_line_left_of_mem hq1 Sum.inl_ne_inr
      exact z.2.2 (hH.1 x hxH y hyH (by rw [hx_eq, hy_eq, hz₀]; exact hz_xy))

end Section21_4_Theorems

end Liner
