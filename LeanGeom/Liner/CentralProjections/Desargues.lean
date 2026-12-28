import LeanGeom.Liner.CentralProjections.LineProj
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Parallelity

/-!
# Desarguesian Projective Spaces and Line Perspectivities (§23.4, Part 1)

Formalizes Theorem 23.4.1 of *Liner Geometry*:
- `isDesarguesian_iff_comp_linePerspectivity` (Theorem 23.4.1)
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-- Helper for the "if" direction of Theorem 23.4.1, given `o ∉ line t_a t_c`. -/
private lemma not_comp_linePerspectivity_of_nonDesargues_config (hProj : IsProjective X)
    {P : Set X} (hP : IsPlane P) {o a b c a' b' c' t_a t_b t_c : X}
    (hpersp : ArePerspectiveFrom o a b c a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c')
    (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P)
    (ha'P : a' ∈ P) (hb'P : b' ∈ P) (hc'P : c' ∈ P)
    (hta : line b c ∩ line b' c' = {t_a})
    (htb : line a c ∩ line a' c' = {t_b})
    (htc : line a b ∩ line a' b' = {t_c})
    (htri : IsTriangle t_a t_b t_c)
    (ho_tac : o ∉ line t_a t_c) :
    ∃ (A B C : Set X) (F R : Set (X × X)),
      IsLine A ∧ IsLine B ∧ IsLine C ∧ (A ∩ B ∩ C).Nonempty ∧ A ≠ C ∧
      IsLinePerspectivity F ∧ IsLinePerspectivity R ∧
      Prod.fst '' F = A ∧ Prod.snd '' F = B ∧ Prod.fst '' R = B ∧ Prod.snd '' R = C ∧
      ¬ IsLinePerspectivity (relComp R F) := by
  set A := line o a
  set B := line o b
  set C := line o c
  have hA : IsLine A := hpersp.2.2.1
  have hB : IsLine B := hpersp.2.2.2.1
  have hC : IsLine C := hpersp.2.2.2.2.1
  have hAB : A ≠ B := hpersp.2.2.2.2.2.2.2.2.1
  have hAC : A ≠ C := hpersp.2.2.2.2.2.2.2.2.2.1
  have hBC : B ≠ C := hpersp.2.2.2.2.2.2.2.2.2.2
  have ha'_A : a' ∈ A := by
    change a' ∈ line o a; rw [hpersp.2.2.2.2.2.1]; exact refl_right o a'
  have hb'_B : b' ∈ B := by
    change b' ∈ line o b; rw [hpersp.2.2.2.2.2.2.1]; exact refl_right o b'
  have hc'_C : c' ∈ C := by
    change c' ∈ line o c; rw [hpersp.2.2.2.2.2.2.2.1]; exact refl_right o c'
  have haa' : a ≠ a' := by
    rintro rfl; exact not_mem_of_inter_eq_empty hdisj (x := a) (by simp) (by simp)
  have hbb' : b ≠ b' := by
    rintro rfl; exact not_mem_of_inter_eq_empty hdisj (x := b) (by simp) (by simp)
  have hcc' : c ≠ c' := by
    rintro rfl; exact not_mem_of_inter_eq_empty hdisj (x := c) (by simp) (by simp)
  have hA_eq : A = line a a' := (hA.line_eq (refl_right o a) ha'_A haa').symm
  have hB_eq : B = line b b' := (hB.line_eq (refl_right o b) hb'_B hbb').symm
  have hC_eq : C = line c c' := (hC.line_eq (refl_right o c) hc'_C hcc').symm
  have hoP : o ∈ P := by
    have hsub : A ⊆ P := hA_eq ▸ hP.1 a haP a' ha'P
    exact hsub (refl_left o a)
  have hAP : A ⊆ P := hP.1 o hoP a haP
  have hBP : B ⊆ P := hP.1 o hoP b hbP
  have hCP : C ⊆ P := hP.1 o hoP c hcP
  have htc_mem : t_c ∈ line a b ∩ line a' b' := htc.symm ▸ Set.mem_singleton t_c
  have hta_mem : t_a ∈ line b c ∩ line b' c' := hta.symm ▸ Set.mem_singleton t_a
  have htb_mem : t_b ∈ line a c ∩ line a' c' := htb.symm ▸ Set.mem_singleton t_b
  have htc_notA : t_c ∉ A := by
    intro hmem
    have hAB_inter : A ∩ B = {o} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxA, hxB⟩
        by_contra hxo
        exact hAB (hA.eq_of_mem_two hB (refl_left o a) hxA (refl_left o b) hxB (Ne.symm hxo))
      · rintro rfl; exact ⟨refl_left x a, refl_left x b⟩
    by_cases htca : t_c = a
    · subst htca
      have hEq : line a' t_c = A := hA.line_eq ha'_A (refl_right o t_c) haa'.symm
      have hb'_in : b' ∈ A :=
        hEq ▸ mem_line_right_of_mem htc_mem.2 haa'.symm
      have hb'o : b' = o := Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨hb'_in, hb'_B⟩)
      exact hpersp.ne_ob' hb'o.symm
    · have hEq : line a t_c = A := hA.line_eq (refl_right o a) hmem (Ne.symm htca)
      have hb_in : b ∈ A := hEq ▸ mem_line_right_of_mem htc_mem.1 (Ne.symm htca)
      have hbo : b = o := Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨hb_in, refl_right o b⟩)
      exact hpersp.ne_ob hbo.symm
  have htc_notB : t_c ∉ B := by
    intro hmem
    have hAB_inter : A ∩ B = {o} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxA, hxB⟩
        by_contra hxo
        exact hAB (hA.eq_of_mem_two hB (refl_left o a) hxA (refl_left o b) hxB (Ne.symm hxo))
      · rintro rfl; exact ⟨refl_left x a, refl_left x b⟩
    by_cases htcb : t_c = b
    · subst htcb
      have hEq : line b' t_c = B := hB.line_eq hb'_B (refl_right o t_c) hbb'.symm
      have ha'_in : a' ∈ B :=
        hEq ▸ mem_line_left_of_mem htc_mem.2 hbb'.symm
      have ha'o : a' = o := Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨ha'_A, ha'_in⟩)
      exact hpersp.ne_oa' ha'o.symm
    · have hEq : line b t_c = B := hB.line_eq (refl_right o b) hmem (Ne.symm htcb)
      have ha_in : a ∈ B := hEq ▸ mem_line_left_of_mem htc_mem.1 (Ne.symm htcb)
      have hao : a = o := Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨refl_right o a, ha_in⟩)
      exact hpersp.ne_oa hao.symm
  have hta_notB : t_a ∉ B := by
    intro hmem
    have hBC_inter : B ∩ C = {o} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxB, hxC⟩
        by_contra hxo
        exact hBC (hB.eq_of_mem_two hC (refl_left o b) hxB (refl_left o c) hxC (Ne.symm hxo))
      · rintro rfl; exact ⟨refl_left x b, refl_left x c⟩
    by_cases htab : t_a = b
    · subst htab
      have hEq : line b' t_a = B := hB.line_eq hb'_B (refl_right o t_a) hbb'.symm
      have hc'_in : c' ∈ B := hEq ▸ mem_line_right_of_mem hta_mem.2 hbb'.symm
      have hc'o : c' = o := Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hc'_in, hc'_C⟩)
      exact hpersp.ne_oc' hc'o.symm
    · have hEq : line b t_a = B := hB.line_eq (refl_right o b) hmem (Ne.symm htab)
      have hc_in : c ∈ B := hEq ▸ mem_line_right_of_mem hta_mem.1 (Ne.symm htab)
      have hco : c = o := Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hc_in, refl_right o c⟩)
      exact hpersp.ne_oc hco.symm
  have hta_notC : t_a ∉ C := by
    intro hmem
    have hBC_inter : B ∩ C = {o} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxB, hxC⟩
        by_contra hxo
        exact hBC (hB.eq_of_mem_two hC (refl_left o b) hxB (refl_left o c) hxC (Ne.symm hxo))
      · rintro rfl; exact ⟨refl_left x b, refl_left x c⟩
    by_cases htac : t_a = c
    · subst htac
      have hEq : line c' t_a = C := hC.line_eq hc'_C (refl_right o t_a) hcc'.symm
      have hb'_in : b' ∈ C := hEq ▸ mem_line_left_of_mem hta_mem.2 hcc'.symm
      have hb'o : b' = o := Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hb'_B, hb'_in⟩)
      exact hpersp.ne_ob' hb'o.symm
    · have hEq : line c t_a = C := hC.line_eq (refl_right o c) hmem (Ne.symm htac)
      have hb_in : b ∈ C := hEq ▸ mem_line_left_of_mem hta_mem.1 (Ne.symm htac)
      have hbo : b = o := Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨refl_right o b, hb_in⟩)
      exact hpersp.ne_ob hbo.symm
  have hAB_plane : flatHull (A ∪ B) = P := by
    have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
    have hconc : Concurrent A B :=
      Concurrent.of_inter_nonempty_ne hA hB hAB ⟨o, refl_left o a, refl_left o b⟩
    have hPAB : IsPlane (flatHull (A ∪ B)) := hconc.isPlane_flatHull_union
    exact hRk _ _ hPAB.1 hP.1 (flatHull_minimal hP.1 (Set.union_subset hAP hBP))
      (hPAB.2.trans hP.2.symm) (by rw [hPAB.2]; exact Cardinal.natCast_lt_aleph0)
  have hBC_plane : flatHull (B ∪ C) = P := by
    have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
    have hconc : Concurrent B C :=
      Concurrent.of_inter_nonempty_ne hB hC hBC ⟨o, refl_left o b, refl_left o c⟩
    have hPBC : IsPlane (flatHull (B ∪ C)) := hconc.isPlane_flatHull_union
    exact hRk _ _ hPBC.1 hP.1 (flatHull_minimal hP.1 (Set.union_subset hBP hCP))
      (hPBC.2.trans hP.2.symm) (by rw [hPBC.2]; exact Cardinal.natCast_lt_aleph0)
  have htcP : t_c ∈ P := hP.1 a haP b hbP htc_mem.1
  have htaP : t_a ∈ P := hP.1 b hbP c hcP hta_mem.1
  have hcopAB : Coplanar A B := ⟨hA, hB, by rw [← rank_flatHull, hAB_plane, hP.2]⟩
  have hcopBC : Coplanar B C := ⟨hB, hC, by rw [← rank_flatHull, hBC_plane, hP.2]⟩
  obtain ⟨hF, hFdom, hFrng⟩ := centralProjRel_isLinePerspectivityWith hProj hcopAB
    (hAB_plane.symm ▸ htcP) htc_notA htc_notB
  obtain ⟨hR, hRdom, hRrng⟩ := centralProjRel_isLinePerspectivityWith hProj hcopBC
    (hBC_plane.symm ▸ htaP) hta_notB hta_notC
  set F := centralProjRel A B t_c
  set R := centralProjRel B C t_a
  refine ⟨A, B, C, F, R, hA, hB, hC, ⟨o, ⟨refl_left o a, refl_left o b⟩, refl_left o c⟩,
    hAC, hF.isLinePerspectivity, hR.isLinePerspectivity, hFdom, hFrng, hRdom, hRrng, ?_⟩
  intro hRF
  obtain ⟨o', hRFo'⟩ := isLinePerspectivity_iff_exists.mp hRF
  have hmid : Prod.snd '' F = Prod.fst '' R := hFrng.trans hRdom.symm
  obtain ⟨hRFdom, hRFrng⟩ := relComp_dom_rng_of_eq hmid
  have hdom_eq : Prod.fst '' relComp R F = A := hRFdom.trans hFdom
  have hrng_eq : Prod.snd '' relComp R F = C := hRFrng.trans hRrng
  have hab_F : (a, b) ∈ F :=
    ⟨refl_right o a, refl_right o b,
      line_comm a t_c ▸ mem_line_right_of_mem htc_mem.1 (fun h => htc_notA (h ▸ refl_right o a))⟩
  have ha'b'_F : (a', b') ∈ F :=
    ⟨ha'_A, hb'_B,
      line_comm a' t_c ▸ mem_line_right_of_mem htc_mem.2 (fun h => htc_notA (h ▸ ha'_A))⟩
  have hbc_R : (b, c) ∈ R :=
    ⟨refl_right o b, refl_right o c,
      line_comm b t_a ▸ mem_line_right_of_mem hta_mem.1 (fun h => hta_notB (h ▸ refl_right o b))⟩
  have hb'c'_R : (b', c') ∈ R :=
    ⟨hb'_B, hc'_C,
      line_comm b' t_a ▸ mem_line_right_of_mem hta_mem.2 (fun h => hta_notB (h ▸ hb'_B))⟩
  have hac_RF : (a, c) ∈ relComp R F := ⟨b, hab_F, hbc_R⟩
  have ha'c'_RF : (a', c') ∈ relComp R F := ⟨b', ha'b'_F, hb'c'_R⟩
  have hc_o'a : c ∈ line o' a := (hRFo'.1.2 ▸ hac_RF).2.2
  have hc'_o'a' : c' ∈ line o' a' := (hRFo'.1.2 ▸ ha'c'_RF).2.2
  have ho'_ac : o' ∈ line a c := mem_line_left_of_mem hc_o'a hpersp.1.ne_ac
  have ho'_a'c' : o' ∈ line a' c' := mem_line_left_of_mem hc'_o'a' hpersp.2.1.ne_ac
  have ho'_tb : o' = t_b := Set.mem_singleton_iff.mp (htb ▸ ⟨ho'_ac, ho'_a'c'⟩)
  subst ho'_tb
  have hLtac : IsLine (line t_a t_c) := ⟨t_a, t_c, htri.ne_ac, rfl⟩
  have hLtacP : line t_a t_c ⊆ P := hP.1 t_a htaP t_c htcP
  obtain ⟨x, hxA, hx_tac⟩ := hProj.inter_nonempty_of_subset_plane hP hA hLtac hAP hLtacP
  have hxo : x ≠ o := fun h => ho_tac (h ▸ hx_tac)
  obtain ⟨⟨x', y⟩, hxy_F, hx'⟩ := show x ∈ Prod.fst '' F by rw [hFdom]; exact hxA
  dsimp only at hx'; rw [hx'] at hxy_F
  have hyB : y ∈ B := hFrng ▸ ⟨(x, y), hxy_F, rfl⟩
  obtain ⟨⟨y', z⟩, hyz_R, hy'⟩ := show y ∈ Prod.fst '' R by rw [hRdom]; exact hyB
  dsimp only at hy'; rw [hy'] at hyz_R
  have hzC : z ∈ C := hRrng ▸ ⟨(y, z), hyz_R, rfl⟩
  have hy_tac : y ∈ line t_a t_c :=
    isFlat_line t_a t_c t_c (refl_right t_a t_c) x hx_tac hxy_F.2.2
  have hz_tac : z ∈ line t_a t_c :=
    isFlat_line t_a t_c t_a (refl_left t_a t_c) y hy_tac hyz_R.2.2
  have hxz_RF : (x, z) ∈ relComp R F := ⟨y, hxy_F, hyz_R⟩
  have hz_tbx : z ∈ line o' x := (hRFo'.1.2 ▸ hxz_RF).2.2
  have hxz_ne : x ≠ z := by
    intro hxz
    subst hxz
    have hAC_inter : A ∩ C = {o} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hpA, hpC⟩
        by_contra hpo
        exact hAC (hA.eq_of_mem_two hC (refl_left o a) hpA (refl_left o c) hpC (Ne.symm hpo))
      · rintro rfl; exact ⟨refl_left p a, refl_left p c⟩
    exact hxo (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hxA, hzC⟩))
  have htb_xz : o' ∈ line x z := mem_line_left_of_mem hz_tbx hxz_ne
  exact htri.not_mem_line_ac (isFlat_line t_a t_c x hx_tac z hz_tac htb_xz)

private lemma isTriangle_of_not_mem_line {x y z : X} (hxy : x ≠ y) (hz : z ∉ line x y) :
    IsTriangle x y z := by
  have hP : IsPlane (flatHull (insert z (line x y))) :=
    isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hz
  have hset : ({x, y, z} : Set X) = insert z ({x, y} : Set X) := by
    ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hEq : flatHull ({x, y, z} : Set X) = flatHull (insert z (line x y)) := by
    rw [← flatHull_pair x y, flatHull_insert_flatHull, hset]
  rw [IsTriangle, ← rank_flatHull, hEq]
  exact hP.2

/-- Theorem 23.4.1. A projective space `X` is Desarguesian if and only if for any concurrent
lines `A, B, C` with `A ≠ C` and line perspectivities `P : A → B` and `R : B → C`, the
composition `relComp R P : A → C` is a line perspectivity. -/
theorem isDesarguesian_iff_comp_linePerspectivity (hPS : IsProjectiveSpace X) :
    IsDesarguesian X ↔
      ∀ (A B C : Set X) (P R : Set (X × X)),
        IsLine A → IsLine B → IsLine C → (A ∩ B ∩ C).Nonempty → A ≠ C →
        IsLinePerspectivity P → IsLinePerspectivity R →
        Prod.fst '' P = A → Prod.snd '' P = B →
        Prod.fst '' R = B → Prod.snd '' R = C →
        IsLinePerspectivity (relComp R P) := by
  constructor
  · -- "only if" direction
    intro hDes A B C P R hA hB hC hconc hAC hP hR hPdom hPrng hRdom hRrng
    by_cases hAB : A = B
    · have hPid : P = idRel A := by
        rw [← hPdom]
        exact hP.eq_idRel_of_dom_eq_rng (hPdom.trans (hAB.trans hPrng.symm))
      rw [hPid, relComp_idRel_right (by rw [hRdom, hAB])]
      exact hR
    · by_cases hBC : B = C
      · have hRid : R = idRel B := by
          rw [← hRdom]
          exact hR.eq_idRel_of_dom_eq_rng (hRdom.trans (hBC.trans hRrng.symm))
        rw [hRid, relComp_idRel_left (by rw [hPrng])]
        exact hP
      · rcases hconc with ⟨o, ⟨hoA, hoB⟩, hoC⟩
        have hAC_inter : A ∩ C = {o} := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨huA, huC⟩
            by_contra huo
            exact hAC (hA.eq_of_mem_two hC hoA huA hoC huC (Ne.symm huo))
          · rintro rfl; exact ⟨hoA, hoC⟩
        obtain ⟨p, hPp⟩ := isLinePerspectivity_iff_exists.mp hP
        obtain ⟨r, hRr⟩ := isLinePerspectivity_iff_exists.mp hR
        have hPp_props := hPp.props
        have hRr_props := hRr.props
        have hp_notA : p ∉ A := fun h => hPp_props.2.2.2.1 (Or.inl (hPdom.symm ▸ h))
        have hp_notB : p ∉ B := fun h => hPp_props.2.2.2.1 (Or.inr (hPrng.symm ▸ h))
        have hr_notB : r ∉ B := fun h => hRr_props.2.2.2.1 (Or.inl (hRdom.symm ▸ h))
        have hr_notC : r ∉ C := fun h => hRr_props.2.2.2.1 (Or.inr (hRrng.symm ▸ h))
        have hoo_P : (o, o) ∈ P := hPp_props.2.2.1 o ⟨hPdom.symm ▸ hoA, hPrng.symm ▸ hoB⟩
        have hoo_R : (o, o) ∈ R := hRr_props.2.2.1 o ⟨hRdom.symm ▸ hoB, hRrng.symm ▸ hoC⟩
        have hoo_RP : (o, o) ∈ relComp R P := ⟨o, hoo_P, hoo_R⟩
        have hmid : Prod.snd '' P = Prod.fst '' R := hPrng.trans hRdom.symm
        obtain ⟨hRPdom, hRPrng⟩ := relComp_dom_rng_of_eq hmid
        have hRP_inj : IsPartialInj (relComp R P) := isPartialInj_relComp hRr_props.1 hPp_props.1
        by_cases hpr : p = r
        · -- Subcase p = r
          subst hpr
          have hP_eq : P = centralProjRel A B p := by
            rw [← hPdom, ← hPrng]; exact hPp.1.2
          have hR_eq : R = centralProjRel B C p := by
            rw [← hRdom, ← hRrng]; exact hRr.1.2
          have hB_sub : B ⊆ flatHull (insert p A) :=
            (centralProjRel_rng_eq_iff hPS.isProjective (isFlat_of_isLine hA) hp_notA hp_notB).mp
              (hP_eq ▸ hPrng)
          have hC_sub : C ⊆ flatHull (insert p A) := by
            have hCB : C ⊆ flatHull (insert p B) :=
              (centralProjRel_rng_eq_iff hPS.isProjective (isFlat_of_isLine hB) hr_notB hr_notC).mp
                (hR_eq ▸ hRrng)
            refine hCB.trans (flatHull_minimal (isFlat_flatHull _) ?_)
            intro u hu
            rcases hu with rfl | huB
            · exact subset_flatHull _ (Set.mem_insert u A)
            · exact hB_sub huB
          have hA_sub : A ⊆ flatHull (insert p C) := by
            have hAB_sub : A ⊆ flatHull (insert p B) :=
              (centralProjRel_dom_eq_iff hPS.isProjective (isFlat_of_isLine hB) hp_notA hp_notB).mp
                (hP_eq ▸ hPdom)
            have hBC_sub : B ⊆ flatHull (insert p C) :=
              (centralProjRel_dom_eq_iff hPS.isProjective (isFlat_of_isLine hC) hr_notB hr_notC).mp
                (hR_eq ▸ hRdom)
            refine hAB_sub.trans (flatHull_minimal (isFlat_flatHull _) ?_)
            intro u hu
            rcases hu with rfl | huB
            · exact subset_flatHull _ (Set.mem_insert u C)
            · exact hBC_sub huB
          set F := centralProjRel A C p
          have hFdom : Prod.fst '' F = A :=
            (centralProjRel_dom_eq_iff hPS.isProjective (isFlat_of_isLine hC) hp_notA hr_notC).mpr
              hA_sub
          have hFrng : Prod.snd '' F = C :=
            (centralProjRel_rng_eq_iff hPS.isProjective (isFlat_of_isLine hA) hp_notA hr_notC).mpr
              hC_sub
          have hF_persp : IsLinePerspectivity F :=
            ⟨⟨p, centralProjRel_isCentralProjWith (isFlat_of_isLine hC) hr_notC⟩,
              hFdom.symm ▸ hA, hFrng.symm ▸ hC⟩
          have hEq : relComp R P = F := by
            ext ⟨x, z⟩
            constructor
            · rintro ⟨y, hxy, hyz⟩
              have hxA : x ∈ A := hPdom ▸ ⟨(x, y), hxy, rfl⟩
              have hzC : z ∈ C := hRrng ▸ ⟨(y, z), hyz, rfl⟩
              refine ⟨hxA, hzC, ?_⟩
              by_cases hxo : x = o
              · subst hxo
                have hzo : z = x := hRP_inj.1 x z x ⟨y, hxy, hyz⟩ hoo_RP
                exact hzo ▸ refl_right p x
              · have hy_px : y ∈ line p x := (hP_eq ▸ hxy).2.2
                have hz_py : z ∈ line p y := (hR_eq ▸ hyz).2.2
                have hpy : p ≠ y := fun h => hp_notB (h ▸ (hPrng ▸ ⟨(x, y), hxy, rfl⟩))
                have hline : line p y = line p x := line_eq_of_mem (refl_left p x) hy_px hpy
                exact hline ▸ hz_py
            · intro hxz
              have hx_dom : x ∈ Prod.fst '' relComp R P := hRPdom.symm ▸ (hPdom.symm ▸ hxz.1)
              obtain ⟨⟨x', z'⟩, hxz', hx'⟩ := hx_dom
              dsimp only at hx'; rw [hx'] at hxz'
              rcases hxz' with ⟨y, hxy, hyz⟩
              have hz'C : z' ∈ C := hRrng ▸ ⟨(y, z'), hyz, rfl⟩
              have hz'_px : z' ∈ line p x := by
                have hy_px : y ∈ line p x := (hP_eq ▸ hxy).2.2
                have hz'_py : z' ∈ line p y := (hR_eq ▸ hyz).2.2
                have hpy : p ≠ y := fun h => hp_notB (h ▸ (hPrng ▸ ⟨(x, y), hxy, rfl⟩))
                exact (line_eq_of_mem (refl_left p x) hy_px hpy) ▸ hz'_py
              have hzz' : z = z' :=
                centralProjRel_isPartialFun (isFlat_of_isLine hC) hr_notC x z z'
                  hxz ⟨hxz.1, hz'C, hz'_px⟩
              exact hzz'.symm ▸ ⟨y, hxy, hyz⟩
          rw [hEq]
          exact hF_persp
        · -- Subcase p ≠ r
          obtain ⟨a, haA, hao⟩ := hA.exists_ne o
          obtain ⟨a', ha'A, ha'o, ha'a⟩ := IsLong.exists_third_point hPS.isLong_three hao.symm
          have ha'A' : a' ∈ A := isFlat_of_isLine hA o hoA a haA ha'A
          obtain ⟨⟨u₁, b⟩, hab_P, hu₁⟩ := show a ∈ Prod.fst '' P by rw [hPdom]; exact haA
          dsimp only at hu₁; rw [hu₁] at hab_P
          obtain ⟨⟨u₂, b'⟩, ha'b'_P, hu₂⟩ := show a' ∈ Prod.fst '' P by rw [hPdom]; exact ha'A'
          dsimp only at hu₂; rw [hu₂] at ha'b'_P
          have hbB : b ∈ B := hPrng ▸ ⟨(a, b), hab_P, rfl⟩
          have hb'B : b' ∈ B := hPrng ▸ ⟨(a', b'), ha'b'_P, rfl⟩
          obtain ⟨⟨v₁, c⟩, hbc_R, hv₁⟩ := show b ∈ Prod.fst '' R by rw [hRdom]; exact hbB
          dsimp only at hv₁; rw [hv₁] at hbc_R
          obtain ⟨⟨v₂, c'⟩, hb'c'_R, hv₂⟩ := show b' ∈ Prod.fst '' R by rw [hRdom]; exact hb'B
          dsimp only at hv₂; rw [hv₂] at hb'c'_R
          have hcC : c ∈ C := hRrng ▸ ⟨(b, c), hbc_R, rfl⟩
          have hc'C : c' ∈ C := hRrng ▸ ⟨(b', c'), hb'c'_R, rfl⟩
          have hbo : b ≠ o := fun h => hao (hPp_props.1.2 a o o (h ▸ hab_P) hoo_P)
          have hb'o : b' ≠ o := fun h => ha'o (hPp_props.1.2 a' o o (h ▸ ha'b'_P) hoo_P)
          have hbb' : b ≠ b' := fun h => ha'a.symm (hPp_props.1.2 a a' b hab_P (h ▸ ha'b'_P))
          have hco : c ≠ o := fun h => hbo (hRr_props.1.2 b o o (h ▸ hbc_R) hoo_R)
          have hc'o : c' ≠ o := fun h => hb'o (hRr_props.1.2 b' o o (h ▸ hb'c'_R) hoo_R)
          have hcc' : c ≠ c' := fun h => hbb' (hRr_props.1.2 b b' c hbc_R (h ▸ hb'c'_R))
          have hac_ne : a ≠ c :=
            fun h => hco (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨h ▸ haA, hcC⟩))
          have ha'c'_ne : a' ≠ c' := fun h =>
            hc'o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨h ▸ ha'A', hc'C⟩))
          have hconcAC : Concurrent A C :=
            Concurrent.of_inter_nonempty_ne hA hC hAC ⟨o, hoA, hoC⟩
          have hPAC : IsPlane (flatHull (A ∪ C)) := hconcAC.isPlane_flatHull_union
          have hac_sub : line a c ⊆ flatHull (A ∪ C) :=
            hPAC.1 a (subset_flatHull _ (Or.inl haA)) c (subset_flatHull _ (Or.inr hcC))
          have ha'c'_sub : line a' c' ⊆ flatHull (A ∪ C) :=
            hPAC.1 a' (subset_flatHull _ (Or.inl ha'A')) c' (subset_flatHull _ (Or.inr hc'C))
          obtain ⟨q, hq_ac, hq_a'c'⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hPAC
            ⟨a, c, hac_ne, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩ hac_sub ha'c'_sub
          have hq_notA : q ∉ A := by
            intro hqA
            by_cases hqa' : q = a'
            · subst hqa'
              have hEq : line a q = A := hA.line_eq haA ha'A' ha'a.symm
              have hcA : c ∈ A := hEq ▸ mem_line_right_of_mem hq_ac ha'a.symm
              exact hco (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hcA, hcC⟩))
            · have hEq : line a' q = A := hA.line_eq ha'A' hqA (Ne.symm hqa')
              have hc'A : c' ∈ A := hEq ▸ mem_line_right_of_mem hq_a'c' (Ne.symm hqa')
              exact hc'o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hc'A, hc'C⟩))
          have hq_notC : q ∉ C := by
            intro hqC
            by_cases hqc' : q = c'
            · subst hqc'
              have hEq : line c q = C := hC.line_eq hcC hc'C hcc'
              have haC : a ∈ C := hEq ▸ mem_line_left_of_mem hq_ac hcc'
              exact hao (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨haA, haC⟩))
            · have hEq : line c' q = C := hC.line_eq hc'C hqC (Ne.symm hqc')
              have ha'C : a' ∈ C := hEq ▸ mem_line_left_of_mem hq_a'c' (Ne.symm hqc')
              exact ha'o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨ha'A', ha'C⟩))
          have hqPAC : q ∈ flatHull (A ∪ C) := hac_sub hq_ac
          have hcopAC : Coplanar A C := ⟨hA, hC, by rw [← rank_flatHull, hPAC.2]⟩
          obtain ⟨hF, hFdom, hFrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
            hcopAC hqPAC hq_notA hq_notC
          set F := centralProjRel A C q
          -- Helper: Desargues applied to `(a₀, b₀, c₀)` and `(a₁, b₁, c₁)` with `p, r, s`
          have hDes_col : ∀ {x₁ y₁ z₁ x₂ y₂ z₂ s : X},
              x₁ ∈ A → x₂ ∈ A → x₁ ≠ o → x₂ ≠ o → x₁ ≠ x₂ →
              (x₁, y₁) ∈ P → (x₂, y₂) ∈ P → (y₁, z₁) ∈ R → (y₂, z₂) ∈ R →
              s ∈ line x₁ z₁ → s ∈ line x₂ z₂ → s ∈ line p r := by
            intro x₁ y₁ z₁ x₂ y₂ z₂ s hx₁A hx₂A hx₁o hx₂o hx₁₂ hxy₁ hxy₂ hyz₁ hyz₂ hs₁ hs₂
            have hy₁B : y₁ ∈ B := hPrng ▸ ⟨(x₁, y₁), hxy₁, rfl⟩
            have hy₂B : y₂ ∈ B := hPrng ▸ ⟨(x₂, y₂), hxy₂, rfl⟩
            have hz₁C : z₁ ∈ C := hRrng ▸ ⟨(y₁, z₁), hyz₁, rfl⟩
            have hz₂C : z₂ ∈ C := hRrng ▸ ⟨(y₂, z₂), hyz₂, rfl⟩
            have hy₁o : y₁ ≠ o := fun h => hx₁o (hPp_props.1.2 x₁ o o (h ▸ hxy₁) hoo_P)
            have hy₂o : y₂ ≠ o := fun h => hx₂o (hPp_props.1.2 x₂ o o (h ▸ hxy₂) hoo_P)
            have hy₁₂ : y₁ ≠ y₂ := fun h => hx₁₂ (hPp_props.1.2 x₁ x₂ y₁ hxy₁ (h ▸ hxy₂))
            have hz₁o : z₁ ≠ o := fun h => hy₁o (hRr_props.1.2 y₁ o o (h ▸ hyz₁) hoo_R)
            have hz₂o : z₂ ≠ o := fun h => hy₂o (hRr_props.1.2 y₂ o o (h ▸ hyz₂) hoo_R)
            have hz₁₂ : z₁ ≠ z₂ := fun h => hy₁₂ (hRr_props.1.2 y₁ y₂ z₁ hyz₁ (h ▸ hyz₂))
            have hA_x₁ : line o x₁ = A := hA.line_eq hoA hx₁A hx₁o.symm
            have hA_x₂ : line o x₂ = A := hA.line_eq hoA hx₂A hx₂o.symm
            have hB_y₁ : line o y₁ = B := hB.line_eq hoB hy₁B hy₁o.symm
            have hB_y₂ : line o y₂ = B := hB.line_eq hoB hy₂B hy₂o.symm
            have hC_z₁ : line o z₁ = C := hC.line_eq hoC hz₁C hz₁o.symm
            have hC_z₂ : line o z₂ = C := hC.line_eq hoC hz₂C hz₂o.symm
            have hAB_inter : A ∩ B = {o} := by
              ext u; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨huA, huB⟩; by_contra huo
                exact hAB (hA.eq_of_mem_two hB hoA huA hoB huB (Ne.symm huo))
              · rintro rfl; exact ⟨hoA, hoB⟩
            have hBC_inter : B ∩ C = {o} := by
              ext u; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨huB, huC⟩; by_contra huo
                exact hBC (hB.eq_of_mem_two hC hoB huB hoC huC (Ne.symm huo))
              · rintro rfl; exact ⟨hoB, hoC⟩
            have hx₁y₁ : x₁ ≠ y₁ := fun h =>
              hx₁o (Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨hx₁A, h ▸ hy₁B⟩))
            have hx₂y₂ : x₂ ≠ y₂ := fun h =>
              hx₂o (Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨hx₂A, h ▸ hy₂B⟩))
            have hy₁z₁ : y₁ ≠ z₁ := fun h =>
              hy₁o (Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hy₁B, h ▸ hz₁C⟩))
            have hy₂z₂ : y₂ ≠ z₂ := fun h =>
              hy₂o (Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hy₂B, h ▸ hz₂C⟩))
            have hx₁z₁ : x₁ ≠ z₁ := fun h =>
              hx₁o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hx₁A, h ▸ hz₁C⟩))
            have hx₂z₂ : x₂ ≠ z₂ := fun h =>
              hx₂o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hx₂A, h ▸ hz₂C⟩))
            have hp_1 : p ∈ line x₁ y₁ := mem_line_left_of_mem (hPp.1.2 ▸ hxy₁).2.2 hx₁y₁
            have hp_2 : p ∈ line x₂ y₂ := mem_line_left_of_mem (hPp.1.2 ▸ hxy₂).2.2 hx₂y₂
            have hr_1 : r ∈ line y₁ z₁ := mem_line_left_of_mem (hRr.1.2 ▸ hyz₁).2.2 hy₁z₁
            have hr_2 : r ∈ line y₂ z₂ := mem_line_left_of_mem (hRr.1.2 ▸ hyz₂).2.2 hy₂z₂
            -- Check if `z₁ ∈ line x₁ y₁` (degenerate) or `IsTriangle x₁ y₁ z₁`.
            by_cases hT1 : z₁ ∈ line x₁ y₁
            · -- Then `p, r ∈ line x₁ y₁`, so `line p r = line x₁ y₁`... wait: `z₁ ∈ line x₁ y₁`
              -- implies `line x₁ z₁ = line x₁ y₁`, so `p, r, s ∈ line x₁ y₁`, hence `s ∈ line p r`.
              have hEq1 : line x₁ z₁ = line x₁ y₁ :=
                line_eq_of_mem (refl_left x₁ y₁) hT1 hx₁z₁
              have hEq2 : line y₁ z₁ = line x₁ y₁ :=
                line_eq_of_mem (refl_right x₁ y₁) hT1 hy₁z₁
              have hpr_eq : line p r = line x₁ y₁ :=
                line_eq_of_mem hp_1 (hEq2 ▸ hr_1) hpr
              exact hpr_eq.symm ▸ (hEq1 ▸ hs₁)
            · by_cases hT2 : z₂ ∈ line x₂ y₂
              · have hEq1 : line x₂ z₂ = line x₂ y₂ :=
                  line_eq_of_mem (refl_left x₂ y₂) hT2 hx₂z₂
                have hEq2 : line y₂ z₂ = line x₂ y₂ :=
                  line_eq_of_mem (refl_right x₂ y₂) hT2 hy₂z₂
                have hpr_eq : line p r = line x₂ y₂ :=
                  line_eq_of_mem hp_2 (hEq2 ▸ hr_2) hpr
                exact hpr_eq.symm ▸ (hEq1 ▸ hs₂)
              · -- Both `x₁ y₁ z₁` and `x₂ y₂ z₂` are triangles, disjoint and centrally perspective!
                have hTri1 : IsTriangle x₁ y₁ z₁ := isTriangle_of_not_mem_line hx₁y₁ hT1
                have hTri2 : IsTriangle x₂ y₂ z₂ := isTriangle_of_not_mem_line hx₂y₂ hT2
                have hdisj12 : DisjointTriangles x₁ y₁ z₁ x₂ y₂ z₂ := by
                  ext u
                  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                    Set.mem_empty_iff_false, iff_false]
                  rintro ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩
                  · exact hx₁₂ rfl
                  · exact hx₁o (Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨hx₁A, hy₂B⟩))
                  · exact hx₁o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hx₁A, hz₂C⟩))
                  · exact hy₁o (Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨hx₂A, hy₁B⟩))
                  · exact hy₁₂ rfl
                  · exact hy₁o (Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hy₁B, hz₂C⟩))
                  · exact hz₁o (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hx₂A, hz₁C⟩))
                  · exact hz₁o (Set.mem_singleton_iff.mp (hBC_inter ▸ ⟨hy₂B, hz₁C⟩))
                  · exact hz₁₂ rfl
                have hpersp12 : AreCentrallyPerspective x₁ y₁ z₁ x₂ y₂ z₂ :=
                  ⟨o, hTri1, hTri2, hA_x₁.symm ▸ hA, hB_y₁.symm ▸ hB, hC_z₁.symm ▸ hC,
                    hA_x₁.trans hA_x₂.symm, hB_y₁.trans hB_y₂.symm, hC_z₁.trans hC_z₂.symm,
                    hA_x₁.symm ▸ hB_y₁.symm ▸ hAB, hA_x₁.symm ▸ hC_z₁.symm ▸ hAC,
                    hB_y₁.symm ▸ hC_z₁.symm ▸ hBC⟩
                have hDes_T :
                    let T := (line x₁ y₁ ∩ line x₂ y₂) ∪ (line y₁ z₁ ∩ line y₂ z₂) ∪
                      (line x₁ z₁ ∩ line x₂ z₂)
                    rank T = 0 ∨ rank T = 2 := by
                  have hProcl : IsProclus X :=
                    isProclus_of_isKHypoparallel_zero
                      (isKHypoparallel_zero_of_isStronglyRegular hPS.isStronglyRegular)
                  -- Either `x₁, y₁, z₁, x₂, y₂, z₂` are coplanar (use `IsDesarguesian`),
                  -- or `rank Set.univ ≠ 3` (use `desargues_projective`).
                  by_cases hrk3 : rank (Set.univ : Set X) = 3
                  · have hPuniv : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hrk3⟩
                    exact hDes Set.univ hPuniv x₁ y₁ z₁ x₂ y₂ z₂
                      trivial trivial trivial trivial trivial trivial hdisj12 hpersp12
                  · exact Or.inr (desargues_projective hPS.isLong_three hPS.isProjective hrk3
                      hdisj12 hpersp12).2
                set T := (line x₁ y₁ ∩ line x₂ y₂) ∪ (line y₁ z₁ ∩ line y₂ z₂) ∪
                  (line x₁ z₁ ∩ line x₂ z₂)
                have hpT : p ∈ T := Or.inl (Or.inl ⟨hp_1, hp_2⟩)
                have hrT : r ∈ T := Or.inl (Or.inr ⟨hr_1, hr_2⟩)
                have hsT : s ∈ T := Or.inr ⟨hs₁, hs₂⟩
                have hrk2 : rank T = 2 := by
                  rcases hDes_T with h0 | h2
                  · exact absurd h0 (rank_ne_zero_of_nonempty ⟨p, hpT⟩)
                  · exact h2
                have hLT : IsLine (flatHull T) := by
                  rw [isLine_iff_isFlat_and_rank_eq_two]
                  exact ⟨isFlat_flatHull T, by rw [rank_flatHull]; exact hrk2⟩
                have hEq_pr : line p r = flatHull T :=
                  hLT.line_eq (subset_flatHull T hpT) (subset_flatHull T hrT) hpr
                exact hEq_pr.symm ▸ subset_flatHull T hsT
          have hq_pr : q ∈ line p r :=
            hDes_col haA ha'A' hao ha'o ha'a.symm hab_P ha'b'_P hbc_R hb'c'_R hq_ac hq_a'c'
          -- Now show `relComp R P = F`.
          have hEq_RF : relComp R P = F := by
            -- First prove `relComp R P ⊆ F`.
            have hsub : relComp R P ⊆ F := by
              rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
              have hxA : x ∈ A := hPdom ▸ ⟨(x, y), hxy, rfl⟩
              have hzC : z ∈ C := hRrng ▸ ⟨(y, z), hyz, rfl⟩
              refine ⟨hxA, hzC, ?_⟩
              by_cases hxo : x = o
              · subst hxo
                have hzo : z = x := hRP_inj.1 x z x ⟨y, hxy, hyz⟩ hoo_RP
                exact hzo ▸ refl_right q x
              · by_cases hxa : x = a
                · subst hxa
                  have hzc : z = c := hRP_inj.1 x z c ⟨y, hxy, hyz⟩ ⟨b, hab_P, hbc_R⟩
                  exact hzc ▸ (line_comm x q ▸
                    mem_line_right_of_mem hq_ac (fun h => hq_notA (h ▸ haA)))
                · by_cases hxa' : x = a'
                  · subst hxa'
                    have hzc' : z = c' := hRP_inj.1 x z c' ⟨y, hxy, hyz⟩ ⟨b', ha'b'_P, hb'c'_R⟩
                    exact hzc' ▸ (line_comm x q ▸
                      mem_line_right_of_mem hq_a'c' (fun h => hq_notA (h ▸ ha'A')))
                  · by_cases hx_pr : x ∈ line p r
                    · have hy_px : y ∈ line p x := (hPp.1.2 ▸ hxy).2.2
                      have hz_ry : z ∈ line r y := (hRr.1.2 ▸ hyz).2.2
                      have hy_pr : y ∈ line p r :=
                        isFlat_line p r p (refl_left p r) x hx_pr hy_px
                      have hz_pr : z ∈ line p r :=
                        isFlat_line p r r (refl_right p r) y hy_pr hz_ry
                      have hqx : q ≠ x := fun h => hq_notA (h ▸ hxA)
                      have hEq : line q x = line p r := line_eq_of_mem hq_pr hx_pr hqx
                      exact hEq.symm ▸ hz_pr
                    · have hxz_ne : x ≠ z := fun h =>
                        hxo (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hxA, h ▸ hzC⟩))
                      have hxz_sub : line x z ⊆ flatHull (A ∪ C) :=
                        hPAC.1 x (subset_flatHull _ (Or.inl hxA)) z (subset_flatHull _ (Or.inr hzC))
                      obtain ⟨s, hs_ac, hs_xz⟩ := hPS.isProjective.inter_nonempty_of_subset_plane
                        hPAC ⟨a, c, hac_ne, rfl⟩ ⟨x, z, hxz_ne, rfl⟩ hac_sub hxz_sub
                      obtain ⟨s', hs'_a'c', hs'_xz⟩ :=
                        hPS.isProjective.inter_nonempty_of_subset_plane
                          hPAC ⟨a', c', ha'c'_ne, rfl⟩ ⟨x, z, hxz_ne, rfl⟩ ha'c'_sub hxz_sub
                      have hs_pr : s ∈ line p r :=
                        hDes_col haA hxA hao hxo (Ne.symm hxa) hab_P hxy hbc_R hyz hs_ac hs_xz
                      have hs'_pr : s' ∈ line p r :=
                        hDes_col ha'A' hxA ha'o hxo (Ne.symm hxa') ha'b'_P hxy hb'c'_R hyz
                          hs'_a'c' hs'_xz
                      have hss' : s = s' := by
                        by_contra hne
                        have hEq : line s s' = line p r := line_eq_of_mem hs_pr hs'_pr hne
                        have hEq2 : line s s' = line x z := line_eq_of_mem hs_xz hs'_xz hne
                        exact hx_pr (hEq ▸ (hEq2.symm ▸ refl_left x z))
                      subst hss'
                      have hsq : s = q := by
                        by_contra hne
                        have hEq1 : line s q = line a c := line_eq_of_mem hs_ac hq_ac hne
                        have hEq2 : line s q = line a' c' := line_eq_of_mem hs'_a'c' hq_a'c' hne
                        have ha'_ac : a' ∈ line a c :=
                          hEq1 ▸ (hEq2.symm ▸ refl_left a' c')
                        have hA_eq : line a a' = A := hA.line_eq haA ha'A' ha'a.symm
                        have hcA : c ∈ A := hA_eq ▸ mem_line_right_of_mem ha'_ac ha'a.symm
                        exact hco (Set.mem_singleton_iff.mp (hAC_inter ▸ ⟨hcA, hcC⟩))
                      subst hsq
                      exact line_comm x s ▸ mem_line_right_of_mem hs_xz (fun h => hq_notA (h ▸ hxA))
            -- Both `relComp R P` and `F` are partial functions with domain `A`, so `⊆` gives `=`.
            apply Set.Subset.antisymm hsub
            rintro ⟨x, z⟩ hxz
            obtain ⟨⟨x', z'⟩, hxz', hx'⟩ :=
              show x ∈ Prod.fst '' relComp R P by rw [hRPdom, hPdom]; exact hxz.1
            dsimp only at hx'; rw [hx'] at hxz'
            have hzz' : z = z' := hF.1.1 x z z' hxz (hsub hxz')
            exact hzz'.symm ▸ hxz'
          rw [hEq_RF]
          exact hF.isLinePerspectivity
  · -- "if" direction (contrapositive)
    intro hcomp
    by_contra hnotDes
    have hPA : IsProaffine X := isProaffine_of_isProjective hPS.isProjective
    have hReg : IsRegular X := isRegular_of_isStronglyRegular hPS.isStronglyRegular
    have hrk3 : rank (Set.univ : Set X) = 3 := by
      by_contra hne3
      exact hnotDes (isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three
        hPS.isLong_three hPA hReg hne3)
    unfold IsDesarguesian at hnotDes
    push Not at hnotDes
    rcases hnotDes with ⟨P, hP, a, b, c, a', b', c', haP, hbP, hcP, ha'P, hb'P, hc'P,
      hdisj, ⟨o, hpersp⟩, hT_not⟩
    set T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
    have hT_ne0 : rank T ≠ 0 := fun h => hT_not (Or.inl h)
    have hT_ne2 : rank T ≠ 2 := fun h => hT_not (Or.inr h)
    have hab_ne : line a b ≠ line a' b' := by
      intro hEq
      have ha'_ab : a' ∈ line a b := hEq.symm ▸ refl_left a' b'
      have haa' : a ≠ a' := by
        rintro rfl; exact not_mem_of_inter_eq_empty hdisj (x := a) (by simp) (by simp)
      have hA_eq : line a a' = line o a :=
        hpersp.2.2.1.line_eq (refl_right o a) (hpersp.2.2.2.2.2.1 ▸ refl_right o a') haa'
      have ho_ab : o ∈ line a b :=
        isFlat_line a b a (refl_left a b) a' ha'_ab (hA_eq.symm ▸ refl_left o a)
      exact hpersp.o_not_mem_ab ho_ab
    have hbc_ne : line b c ≠ line b' c' := by
      intro hEq
      have hb'_bc : b' ∈ line b c := hEq.symm ▸ refl_left b' c'
      have hbb' : b ≠ b' := by
        rintro rfl; exact not_mem_of_inter_eq_empty hdisj (x := b) (by simp) (by simp)
      have hB_eq : line b b' = line o b :=
        hpersp.2.2.2.1.line_eq (refl_right o b) (hpersp.2.2.2.2.2.2.1 ▸ refl_right o b') hbb'
      have ho_bc : o ∈ line b c :=
        isFlat_line b c b (refl_left b c) b' hb'_bc (hB_eq.symm ▸ refl_left o b)
      exact hpersp.o_not_mem_bc ho_bc
    have hac_ne : line a c ≠ line a' c' := by
      intro hEq
      have ha'_ac : a' ∈ line a c := hEq.symm ▸ refl_left a' c'
      have haa' : a ≠ a' := by
        rintro rfl; exact not_mem_of_inter_eq_empty hdisj (x := a) (by simp) (by simp)
      have hA_eq : line a a' = line o a :=
        hpersp.2.2.1.line_eq (refl_right o a) (hpersp.2.2.2.2.2.1 ▸ refl_right o a') haa'
      have ho_ac : o ∈ line a c :=
        isFlat_line a c a (refl_left a c) a' ha'_ac (hA_eq.symm ▸ refl_left o a)
      exact hpersp.o_not_mem_ac ho_ac
    obtain ⟨t_c, htc⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP
      ⟨a, b, hpersp.1.ne_ab, rfl⟩ ⟨a', b', hpersp.2.1.ne_ab, rfl⟩
      (hP.1 a haP b hbP) (hP.1 a' ha'P b' hb'P) hab_ne
    obtain ⟨t_a, hta⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP
      ⟨b, c, hpersp.1.ne_bc, rfl⟩ ⟨b', c', hpersp.2.1.ne_bc, rfl⟩
      (hP.1 b hbP c hcP) (hP.1 b' hb'P c' hc'P) hbc_ne
    obtain ⟨t_b, htb⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP
      ⟨a, c, hpersp.1.ne_ac, rfl⟩ ⟨a', c', hpersp.2.1.ne_ac, rfl⟩
      (hP.1 a haP c hcP) (hP.1 a' ha'P c' hc'P) hac_ne
    have hT_eq : T = ({t_a, t_b, t_c} : Set X) := by
      change (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') = _
      rw [htc, hta, htb]
      ext u; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
    have htri : IsTriangle t_a t_b t_c := by
      rw [IsTriangle, ← hT_eq]
      have hle : rank T ≤ 3 := by
        rw [hT_eq]; exact (rank_le_mk _).trans (mk_triple_le_three t_a t_b t_c)
      have hne1 : rank T ≠ 1 := by
        intro h1
        have hta_mem : t_a ∈ line b c ∩ line b' c' := hta.symm ▸ Set.mem_singleton t_a
        have htb_mem : t_b ∈ line a c ∩ line a' c' := htb.symm ▸ Set.mem_singleton t_b
        have htc_mem : t_c ∈ line a b ∩ line a' b' := htc.symm ▸ Set.mem_singleton t_c
        have hEq_ac : t_a = t_c := by
          by_contra hne
          have h2 : (2 : Cardinal.{u}) ≤ rank T := by
            have hL : IsLine (line t_a t_c) := ⟨t_a, t_c, hne, rfl⟩
            have hsub : line t_a t_c ⊆ flatHull T :=
              isFlat_flatHull T t_a (subset_flatHull T (hT_eq ▸ Set.mem_insert t_a _))
                t_c (subset_flatHull T (hT_eq ▸ Set.mem_insert_of_mem t_a
                  (Set.mem_insert_of_mem t_b (Set.mem_singleton t_c))))
            calc
              (2 : Cardinal.{u}) = rank (line t_a t_c) :=
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2.symm
              _ ≤ rank (flatHull T) := rank_mono hsub
              _ = rank T := rank_flatHull T
          rw [h1] at h2; exact absurd h2 (by norm_num)
        have hEq_ab : t_a = t_b := by
          by_contra hne
          have h2 : (2 : Cardinal.{u}) ≤ rank T := by
            have hL : IsLine (line t_a t_b) := ⟨t_a, t_b, hne, rfl⟩
            have hsub : line t_a t_b ⊆ flatHull T :=
              isFlat_flatHull T t_a (subset_flatHull T (hT_eq ▸ Set.mem_insert t_a _))
                t_b (subset_flatHull T (hT_eq ▸ Set.mem_insert_of_mem t_a (Set.mem_insert t_b _)))
            calc
              (2 : Cardinal.{u}) = rank (line t_a t_b) :=
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2.symm
              _ ≤ rank (flatHull T) := rank_mono hsub
              _ = rank T := rank_flatHull T
          rw [h1] at h2; exact absurd h2 (by norm_num)
        -- Now `t_a = t_b = t_c ∈ line a b ∩ line a c = {a}`, so `a ∈ line b c`, contradiction!
        have hta_a : t_a = a := by
          by_contra hne
          have hEq : line a t_a = line a b :=
            line_eq_of_mem (refl_left a b) (hEq_ac ▸ htc_mem.1) (Ne.symm hne)
          have hEq' : line a t_a = line a c :=
            line_eq_of_mem (refl_left a c) (hEq_ab ▸ htb_mem.1) (Ne.symm hne)
          exact hpersp.1.not_mem_line_ab (hEq.symm.trans hEq' ▸ refl_right a c)
        exact hpersp.1.not_mem_line_bc (hta_a ▸ hta_mem.1)
      have hlt4 : rank T < 4 := lt_of_le_of_lt hle (by norm_num)
      have hge3 : (3 : Cardinal.{u}) ≤ rank T := by
        by_contra hlt3
        push Not at hlt3
        have hle2 : rank T ≤ 2 := cardinal_le_nat_of_lt_succ hlt3
        have hlt2 : rank T < 2 := lt_of_le_of_ne hle2 hT_ne2
        have hle1 : rank T ≤ 1 := cardinal_le_nat_of_lt_succ hlt2
        have hlt1 : rank T < 1 := lt_of_le_of_ne hle1 hne1
        have hle0 : rank T ≤ 0 := cardinal_le_nat_of_lt_succ hlt1
        exact hT_ne0 (le_antisymm hle0 zero_le)
      exact le_antisymm hle hge3
    by_cases ho_tac : o ∉ line t_a t_c
    · obtain ⟨A, B, C, F, R, hA, hB, hC, hconc, hAC, hF, hR, hFdom, hFrng, hRdom, hRrng, hnot⟩ :=
        not_comp_linePerspectivity_of_nonDesargues_config hPS.isProjective hP hpersp hdisj
          haP hbP hcP ha'P hb'P hc'P hta htb htc htri ho_tac
      exact hnot (hcomp A B C F R hA hB hC hconc hAC hF hR hFdom hFrng hRdom hRrng)
    · push Not at ho_tac
      -- Then `o ∉ line t_a t_b`, so swap `b` and `c` (and `b'` and `c'`).
      have ho_tab : o ∉ line t_a t_b := by
        intro ho_tab
        have ho_ta : o = t_a := by
          by_contra hne
          have hEq1 : line t_a o = line t_a t_c :=
            line_eq_of_mem (refl_left t_a t_c) ho_tac (Ne.symm hne)
          have hEq2 : line t_a o = line t_a t_b :=
            line_eq_of_mem (refl_left t_a t_b) ho_tab (Ne.symm hne)
          exact htri.not_mem_line_ac (hEq1.symm.trans hEq2 ▸ refl_right t_a t_b)
        exact hpersp.o_not_mem_bc (ho_ta ▸ (hta.symm ▸ Set.mem_singleton t_a).1)
      have hpersp' : ArePerspectiveFrom o a c b a' c' b' := by
        have hT1' : IsTriangle a c b := by
          have hset : ({a, c, b} : Set X) = {a, b, c} := by
            ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [IsTriangle, hset]; exact hpersp.1
        have hT2' : IsTriangle a' c' b' := by
          have hset : ({a', c', b'} : Set X) = {a', b', c'} := by
            ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [IsTriangle, hset]; exact hpersp.2.1
        exact ⟨hT1', hT2', hpersp.2.2.1, hpersp.2.2.2.2.1, hpersp.2.2.2.1,
          hpersp.2.2.2.2.2.1, hpersp.2.2.2.2.2.2.2.1, hpersp.2.2.2.2.2.2.1,
          hpersp.2.2.2.2.2.2.2.2.2.1, hpersp.2.2.2.2.2.2.2.2.1, hpersp.2.2.2.2.2.2.2.2.2.2.symm⟩
      have hdisj' : DisjointTriangles a c b a' c' b' := by
        unfold DisjointTriangles
        have h1 : ({a, c, b} : Set X) = {a, b, c} := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have h2 : ({a', c', b'} : Set X) = {a', b', c'} := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [h1, h2]; exact hdisj
      have hta' : line c b ∩ line c' b' = {t_a} := by
        rw [line_comm c b, line_comm c' b']; exact hta
      have htri' : IsTriangle t_a t_c t_b := by
        have hset : ({t_a, t_c, t_b} : Set X) = {t_a, t_b, t_c} := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [IsTriangle, hset]; exact htri
      obtain ⟨A, B, C, F, R, hA, hB, hC, hconc, hAC, hF, hR, hFdom, hFrng, hRdom, hRrng, hnot⟩ :=
        not_comp_linePerspectivity_of_nonDesargues_config hPS.isProjective hP hpersp' hdisj'
          haP hcP hbP ha'P hc'P hb'P hta' htc htb htri' ho_tab
      exact hnot (hcomp A B C F R hA hB hC hconc hAC hF hR hFdom hFrng hRdom hRrng)

end Liner
