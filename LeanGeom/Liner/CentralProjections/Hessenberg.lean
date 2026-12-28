import LeanGeom.Liner.CentralProjections.Desargues

/-!
# Hessenberg's Theorem on Line Projectivities (§23.4, Part 2)

Formalizes Lemmas 23.4.2–23.4.4 of *Liner Geometry* (with corrected hypotheses):
- `exists_linePerspectivity_comp_eq_of_concurrent` (Lemma 23.4.2)
- `exists_linePerspectivity_change_mid_right` (Lemma 23.4.3)
- `exists_linePerspectivity_change_mid_left` (Lemma 23.4.4)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Lemma 23.4.2 (corrected with `A ≠ D → o ∈ flatHull (A ∪ D)`).
For concurrent lines `A, B, C, D` with `A ≠ C ≠ D`, line perspectivities `P : A → B` and
`P' : B → C`, and `o ∈ flatHull (A ∪ D) \ (A ∪ D)`, there exist line perspectivities
`R : A → D` (with center `o`) and `R' : D → C` such that `P' P = R' R`. -/
theorem exists_linePerspectivity_comp_eq_of_concurrent (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {A B C D : Set X}
    (hA : IsLine A) (hB : IsLine B) (hC : IsLine C) (hD : IsLine D)
    (hconc : (A ∩ B ∩ C ∩ D).Nonempty) (hAC : A ≠ C) (hCD : C ≠ D)
    {P P' : Set (X × X)} (hP : IsLinePerspectivity P) (hP' : IsLinePerspectivity P')
    (hPdom : Prod.fst '' P = A) (hPrng : Prod.snd '' P = B)
    (hP'dom : Prod.fst '' P' = B) (hP'rng : Prod.snd '' P' = C)
    {o : X} (hoA : o ∉ A) (hoD : o ∉ D) (ho_plane : A ≠ D → o ∈ flatHull (A ∪ D)) :
    ∃ R R' : Set (X × X), IsLinePerspectivityWith R o ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = A ∧ Prod.snd '' R = D ∧ Prod.fst '' R' = D ∧ Prod.snd '' R' = C ∧
      relComp P' P = relComp R' R := by
  rcases hconc with ⟨p, ⟨⟨hpA, hpB⟩, hpC⟩, hpD⟩
  have hcomp_persp : IsLinePerspectivity (relComp P' P) :=
    (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes A B C P P' hA hB hC
      ⟨p, ⟨hpA, hpB⟩, hpC⟩ hAC hP hP' hPdom hPrng hP'dom hP'rng
  have hmid : Prod.snd '' P = Prod.fst '' P' := hPrng.trans hP'dom.symm
  obtain ⟨hPP'dom, hPP'rng⟩ := relComp_dom_rng_of_eq hmid
  have hdom_PP' : Prod.fst '' relComp P' P = A := hPP'dom.trans hPdom
  have hrng_PP' : Prod.snd '' relComp P' P = C := hPP'rng.trans hP'rng
  by_cases hAD : A = D
  · subst hAD
    have hfst : Prod.fst '' idRel A = A := by
      ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨hx, _⟩, h⟩ => h ▸ hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩
    have hsnd : Prod.snd '' idRel A = A := by
      ext y; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨hx, h1⟩, h2⟩ => h2 ▸ h1 ▸ hx, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩
    have hR : IsLinePerspectivityWith (idRel A) o :=
      ⟨idRel_isCentralProjWith (isFlat_of_isLine hA) hoA, hfst.symm ▸ hA, hsnd.symm ▸ hA⟩
    refine ⟨idRel A, relComp P' P, hR, hcomp_persp, hfst, hsnd, hdom_PP', hrng_PP', ?_⟩
    rw [relComp_idRel_right (by rw [hdom_PP'])]
  · have hconcAD : Concurrent A D := Concurrent.of_inter_nonempty_ne hA hD hAD ⟨p, hpA, hpD⟩
    have hcopAD : Coplanar A D :=
      ⟨hA, hD, by rw [← rank_flatHull, hconcAD.isPlane_flatHull_union.2]⟩
    obtain ⟨hR, hRdom, hRrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcopAD (ho_plane hAD) hoA hoD
    set R := centralProjRel A D o
    have hRinv : IsLinePerspectivity (relInv R) := hR.isLinePerspectivity.relInv
    have hRinv_dom : Prod.fst '' relInv R = D := (relInv_fst_image R).trans hRrng
    have hRinv_rng : Prod.snd '' relInv R = A := (relInv_snd_image R).trans hRdom
    set R' := relComp (relComp P' P) (relInv R)
    have hR' : IsLinePerspectivity R' :=
      (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes D A C (relInv R) (relComp P' P)
        hD hA hC ⟨p, ⟨hpD, hpA⟩, hpC⟩ hCD.symm hRinv hcomp_persp
        hRinv_dom hRinv_rng hdom_PP' hrng_PP'
    obtain ⟨hR'dom, hR'rng⟩ := relComp_dom_rng_of_eq (hRinv_rng.trans hdom_PP'.symm)
    refine ⟨R, R', hR, hR', hRdom, hRrng, hR'dom.trans hRinv_dom, hR'rng.trans hrng_PP', ?_⟩
    rw [relComp_assoc, relComp_relInv_self hR.props.1, hRdom,
      relComp_idRel_right (by rw [hdom_PP'])]

/-- Lemma 23.4.3 (corrected with `o ∉ Λ'` where `o` is the center of `P`).
Given `L ∩ Λ ∩ L' = ∅`, line perspectivities `P : L → Λ` (with center `o`) and `P' : Λ → L'`,
and a line `Λ'` meeting `L` and `Λ ∩ L'` with `L ≠ Λ' ≠ L'` and `o ∉ Λ'`, there exist line
perspectivities `R : L → Λ'` and `R' : Λ' → L'` such that `P' P = R' R`. -/
theorem exists_linePerspectivity_change_mid_right (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {L Λ L' Λ' : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) (hL' : IsLine L') (hΛ' : IsLine Λ')
    (hdisj : L ∩ Λ ∩ L' = ∅)
    {P P' : Set (X × X)} {o : X}
    (hP : IsLinePerspectivityWith P o) (hP' : IsLinePerspectivity P')
    (hPdom : Prod.fst '' P = L) (hPrng : Prod.snd '' P = Λ)
    (hP'dom : Prod.fst '' P' = Λ) (hP'rng : Prod.snd '' P' = L')
    (hLΛ' : (L ∩ Λ').Nonempty) (hΛ'ΛL' : (Λ' ∩ Λ ∩ L').Nonempty)
    (hL_ne : L ≠ Λ') (hL'_ne : Λ' ≠ L') (hoΛ' : o ∉ Λ') :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = L ∧ Prod.snd '' R = Λ' ∧ Prod.fst '' R' = Λ' ∧ Prod.snd '' R' = L' ∧
      relComp P' P = relComp R' R := by
  by_cases hΛeq : Λ' = Λ
  · subst hΛeq
    exact ⟨P, P', hP.isLinePerspectivity, hP', hPdom, hPrng, hP'dom, hP'rng, rfl⟩
  · rcases hΛ'ΛL' with ⟨lam, ⟨hlamΛ', hlamΛ⟩, hlamL'⟩
    rcases hLΛ' with ⟨a, haL, haΛ'⟩
    have hlamL : lam ∉ L := fun h =>
      not_mem_of_inter_eq_empty hdisj ⟨h, hlamΛ⟩ hlamL'
    have hLΛ_ne : L ≠ Λ := fun h => hlamL (h ▸ hlamΛ)
    have hP_props := hP.props
    have hoL : o ∉ L := fun h => hP_props.2.2.2.1 (Or.inl (hPdom.symm ▸ h))
    have hoΛ : o ∉ Λ := fun h => hP_props.2.2.2.1 (Or.inr (hPrng.symm ▸ h))
    have ho_LΛ : o ∈ flatHull (L ∪ Λ) := by
      have hne : Prod.fst '' P ≠ Prod.snd '' P := by rw [hPdom, hPrng]; exact hLΛ_ne
      have ho := hP_props.2.2.2.2.2 hne
      rwa [hPdom, hPrng] at ho
    have hplane_LΛ : IsPlane (flatHull (L ∪ Λ)) := by
      have hP_lam : IsPlane (flatHull (insert lam L)) := isPlane_flatHull_insert hL hlamL
      have hsub : flatHull (insert lam L) ⊆ flatHull (L ∪ Λ) := by
        apply flatHull_minimal (isFlat_flatHull _)
        intro x hx
        rcases hx with rfl | hxL
        · exact subset_flatHull _ (Or.inr hlamΛ)
        · exact subset_flatHull _ (Or.inl hxL)
      have hrk : rank (flatHull (L ∪ Λ)) = 3 := by
        apply le_antisymm
        · rw [rank_flatHull]
          have hcop := hP_props.2.1
          rw [hPdom, hPrng] at hcop
          exact hcop.2.2
        · calc
            (3 : Cardinal.{u}) = rank (flatHull (insert lam L)) := hP_lam.2.symm
            _ ≤ rank (flatHull (L ∪ Λ)) := rank_mono hsub
      exact ⟨isFlat_flatHull _, hrk⟩
    have halam : a ≠ lam := fun h => hlamL (h ▸ haL)
    have hΛ'_eq : Λ' = line a lam := (hΛ'.line_eq haΛ' hlamΛ' halam).symm
    have hΛ'_sub : Λ' ⊆ flatHull (L ∪ Λ) :=
      hΛ'_eq ▸ isFlat_flatHull _ a (subset_flatHull _ (Or.inl haL))
        lam (subset_flatHull _ (Or.inr hlamΛ))
    have hLΛ'_eq : flatHull (L ∪ Λ') = flatHull (L ∪ Λ) := by
      have hconc : Concurrent L Λ' := Concurrent.of_inter_nonempty_ne hL hΛ' hL_ne ⟨a, haL, haΛ'⟩
      have hP1 : IsPlane (flatHull (L ∪ Λ')) := hconc.isPlane_flatHull_union
      exact hPS.isRanked _ _ hP1.1 hplane_LΛ.1
        (flatHull_minimal hplane_LΛ.1
          (Set.union_subset (Set.subset_union_left.trans (subset_flatHull _)) hΛ'_sub))
        (hP1.2.trans hplane_LΛ.2.symm) (by rw [hP1.2]; exact Cardinal.natCast_lt_aleph0)
    have hΛ'Λ_eq : flatHull (Λ' ∪ Λ) = flatHull (L ∪ Λ) := by
      have hconc : Concurrent Λ' Λ :=
        Concurrent.of_inter_nonempty_ne hΛ' hΛ hΛeq ⟨lam, hlamΛ', hlamΛ⟩
      have hP2 : IsPlane (flatHull (Λ' ∪ Λ)) := hconc.isPlane_flatHull_union
      exact hPS.isRanked _ _ hP2.1 hplane_LΛ.1
        (flatHull_minimal hplane_LΛ.1
          (Set.union_subset hΛ'_sub (Set.subset_union_right.trans (subset_flatHull _))))
        (hP2.2.trans hplane_LΛ.2.symm) (by rw [hP2.2]; exact Cardinal.natCast_lt_aleph0)
    have hcop1 : Coplanar L Λ' := ⟨hL, hΛ', by rw [← rank_flatHull, hLΛ'_eq, hplane_LΛ.2]⟩
    have hcop2 : Coplanar Λ' Λ := ⟨hΛ', hΛ, by rw [← rank_flatHull, hΛ'Λ_eq, hplane_LΛ.2]⟩
    obtain ⟨hR, hRdom, hRrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop1 (hLΛ'_eq.symm ▸ ho_LΛ) hoL hoΛ'
    obtain ⟨hT, hTdom, hTrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
      hcop2 (hΛ'Λ_eq.symm ▸ ho_LΛ) hoΛ' hoΛ
    set R := centralProjRel L Λ' o
    set T := centralProjRel Λ' Λ o
    have hP_eq : P = centralProjRel L Λ o := by rw [← hPdom, ← hPrng]; exact hP.1.2
    have hTR_eq : relComp T R = P := by
      have hsub : relComp T R ⊆ P := by
        rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
        rw [hP_eq]
        have hoy : o ≠ y := fun h => hoΛ' (h ▸ hxy.2.1)
        have hline : line o y = line o x := line_eq_of_mem (refl_left o x) hxy.2.2 hoy
        exact ⟨hxy.1, hyz.2.1, hline ▸ hyz.2.2⟩
      apply Set.Subset.antisymm hsub
      rintro ⟨x, z⟩ hxz
      have hxL : x ∈ L := hPdom ▸ ⟨(x, z), hxz, rfl⟩
      obtain ⟨⟨x', y⟩, hxy, hx'⟩ := show x ∈ Prod.fst '' R by rw [hRdom]; exact hxL
      dsimp only at hx'; rw [hx'] at hxy
      have hyΛ' : y ∈ Λ' := hRrng ▸ ⟨(x, y), hxy, rfl⟩
      obtain ⟨⟨y', z'⟩, hyz', hy'⟩ := show y ∈ Prod.fst '' T by rw [hTdom]; exact hyΛ'
      dsimp only at hy'; rw [hy'] at hyz'
      have hzz' : z = z' := hP.1.1 x z z' hxz (hsub ⟨y, hxy, hyz'⟩)
      exact hzz'.symm ▸ ⟨y, hxy, hyz'⟩
    set R' := relComp P' T
    have hR' : IsLinePerspectivity R' :=
      (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes Λ' Λ L' T P' hΛ' hΛ hL'
        ⟨lam, ⟨hlamΛ', hlamΛ⟩, hlamL'⟩ hL'_ne hT.isLinePerspectivity hP'
        hTdom hTrng hP'dom hP'rng
    obtain ⟨hR'dom, hR'rng⟩ := relComp_dom_rng_of_eq (hTrng.trans hP'dom.symm)
    refine ⟨R, R', hR.isLinePerspectivity, hR', hRdom, hRrng,
      hR'dom.trans hTdom, hR'rng.trans hP'rng, ?_⟩
    rw [relComp_assoc, hTR_eq]

/-- Lemma 23.4.4 (symmetric version of Lemma 23.4.3, with `o' ∉ Λ'` where `o'` is the center
of `P'`). -/
theorem exists_linePerspectivity_change_mid_left (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {L Λ L' Λ' : Set X}
    (hL : IsLine L) (hΛ : IsLine Λ) (hL' : IsLine L') (hΛ' : IsLine Λ')
    (hdisj : L ∩ Λ ∩ L' = ∅)
    {P P' : Set (X × X)} {o' : X}
    (hP : IsLinePerspectivity P) (hP' : IsLinePerspectivityWith P' o')
    (hPdom : Prod.fst '' P = L) (hPrng : Prod.snd '' P = Λ)
    (hP'dom : Prod.fst '' P' = Λ) (hP'rng : Prod.snd '' P' = L')
    (hΛ'L' : (Λ' ∩ L').Nonempty) (hLΛΛ' : (L ∩ Λ ∩ Λ').Nonempty)
    (hL_ne : L ≠ Λ') (hL'_ne : Λ' ≠ L') (ho'Λ' : o' ∉ Λ') :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = L ∧ Prod.snd '' R = Λ' ∧ Prod.fst '' R' = Λ' ∧ Prod.snd '' R' = L' ∧
      relComp P' P = relComp R' R := by
  have hdisj' : L' ∩ Λ ∩ L = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨hxL', hxΛ⟩, hxL⟩
    exact not_mem_of_inter_eq_empty hdisj ⟨hxL, hxΛ⟩ hxL'
  have hL'Λ' : (L' ∩ Λ').Nonempty := by
    rcases hΛ'L' with ⟨x, h1, h2⟩; exact ⟨x, h2, h1⟩
  have hΛ'ΛL : (Λ' ∩ Λ ∩ L).Nonempty := by
    rcases hLΛΛ' with ⟨x, ⟨h1, h2⟩, h3⟩; exact ⟨x, ⟨h3, h2⟩, h1⟩
  obtain ⟨S, S', hS, hS', hSdom, hSrng, hS'dom, hS'rng, heq⟩ :=
    exists_linePerspectivity_change_mid_right hPS hDes hL' hΛ hL hΛ' hdisj'
      hP'.props.2.2.2.2.1 hP.relInv
      ((relInv_fst_image P').trans hP'rng) ((relInv_snd_image P').trans hP'dom)
      ((relInv_fst_image P).trans hPrng) ((relInv_snd_image P).trans hPdom)
      hL'Λ' hΛ'ΛL hL'_ne.symm hL_ne.symm ho'Λ'
  refine ⟨relInv S', relInv S, hS'.relInv, hS.relInv,
    (relInv_fst_image S').trans hS'rng, (relInv_snd_image S').trans hS'dom,
    (relInv_fst_image S).trans hSrng, (relInv_snd_image S).trans hSdom, ?_⟩
  have hinv_inv : ∀ Q : Set (X × X), relInv (relInv Q) = Q := fun Q => by
    ext ⟨a, b⟩; rfl
  have h := congrArg relInv heq
  rw [relInv_relComp, relInv_relComp, hinv_inv, hinv_inv] at h
  exact h

/-- Helper: two coplanar distinct lines in a projective space intersect in a unique point. -/
lemma inter_nonempty_of_isLinePerspectivity (hProj : IsProjective X)
    {P : Set (X × X)} (hP : IsLinePerspectivity P) :
    (Prod.fst '' P ∩ Prod.snd '' P).Nonempty := by
  obtain ⟨o, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
  have hcop := hPo.props.2.1
  by_cases heq : Prod.fst '' P = Prod.snd '' P
  · obtain ⟨x, hx, _⟩ := hP.2.1.exists_two_ne
    exact ⟨x, hx, heq ▸ hx⟩
  · have hP_plane : IsPlane (flatHull (Prod.fst '' P ∪ Prod.snd '' P)) := by
      have hdom := hP.2.1
      have hrng := hP.2.2
      obtain ⟨y, hy_rng, hy_dom⟩ := hrng.exists_mem_not_mem_of_ne hdom (Ne.symm heq)
      have hPy : IsPlane (flatHull (insert y (Prod.fst '' P))) :=
        isPlane_flatHull_insert hdom hy_dom
      have hsub : flatHull (insert y (Prod.fst '' P)) ⊆
          flatHull (Prod.fst '' P ∪ Prod.snd '' P) := by
        apply flatHull_minimal (isFlat_flatHull _)
        intro z hz
        rcases hz with rfl | hz_dom
        · exact subset_flatHull _ (Or.inr hy_rng)
        · exact subset_flatHull _ (Or.inl hz_dom)
      have hrk : rank (flatHull (Prod.fst '' P ∪ Prod.snd '' P)) = 3 := by
        apply le_antisymm
        · rw [rank_flatHull]; exact hcop.2.2
        · calc
            (3 : Cardinal.{u}) = rank (flatHull (insert y (Prod.fst '' P))) := hPy.2.symm
            _ ≤ rank (flatHull (Prod.fst '' P ∪ Prod.snd '' P)) := rank_mono hsub
      exact ⟨isFlat_flatHull _, hrk⟩
    exact hProj.inter_nonempty_of_subset_plane hP_plane hP.2.1 hP.2.2
      (Set.subset_union_left.trans (subset_flatHull _))
      (Set.subset_union_right.trans (subset_flatHull _))

/-- Helper: in a projective space, any bijection `F` between distinct 3-point lines `L₁ ≠ L₂`
is the composition of two line perspectivities. -/
private lemma comp_two_linePerspectivity_of_mk_eq_three (hPS : IsProjectiveSpace X)
    {L₁ L₂ : Set X} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (hne : L₁ ≠ L₂)
    {F : Set (X × X)} (hF_inj : IsPartialInj F)
    (hFdom : Prod.fst '' F = L₁) (hFrng : Prod.snd '' F = L₂)
    (hmk : #L₁ = 3) :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = L₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧ Prod.snd '' R' = L₂ ∧
      F = relComp R' R := by
  obtain ⟨a, ha, b, hb, hab⟩ := hL₁.exists_two_ne
  obtain ⟨c, hc_line, hca, hcb⟩ := IsLong.exists_third_point hPS.isLong_three hab
  have hc : c ∈ L₁ := isFlat_of_isLine hL₁ a ha b hb hc_line
  have hL₁_eq : L₁ = ({a, b, c} : Set X) := by
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hx_not
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not
      have h4 : (4 : Cardinal.{u}) ≤ #L₁ := by
        have hsub : ({x, a, b, c} : Set X) ⊆ L₁ := by
          intro u hu
          rcases hu with rfl | rfl | rfl | rfl
          · exact hx
          · exact ha
          · exact hb
          · exact hc
        have hcard : #({x, a, b, c} : Set X) = 4 := by
          rw [Cardinal.mk_insert (by simp [hx_not.1, hx_not.2.1, hx_not.2.2]),
            mk_triple_eq_three hab hca.symm hcb.symm]
          norm_num
        exact hcard ▸ Cardinal.mk_le_mk_of_subset hsub
      rw [hmk] at h4; exact absurd h4 (by norm_num)
    · intro u hu; rcases hu with rfl | rfl | rfl <;> assumption
  obtain ⟨⟨u₁, za⟩, haF, hu₁⟩ := show a ∈ Prod.fst '' F by rw [hFdom]; exact ha
  dsimp only at hu₁; rw [hu₁] at haF
  obtain ⟨⟨u₂, zb⟩, hbF, hu₂⟩ := show b ∈ Prod.fst '' F by rw [hFdom]; exact hb
  dsimp only at hu₂; rw [hu₂] at hbF
  obtain ⟨⟨u₃, zc⟩, hcF, hu₃⟩ := show c ∈ Prod.fst '' F by rw [hFdom]; exact hc
  dsimp only at hu₃; rw [hu₃] at hcF
  have hza : za ∈ L₂ := hFrng ▸ ⟨(a, za), haF, rfl⟩
  have hzb : zb ∈ L₂ := hFrng ▸ ⟨(b, zb), hbF, rfl⟩
  have hzc : zc ∈ L₂ := hFrng ▸ ⟨(c, zc), hcF, rfl⟩
  have hzab : za ≠ zb := fun h => hab (hF_inj.2 a b za haF (h ▸ hbF))
  have hzac : za ≠ zc := fun h => hca.symm (hF_inj.2 a c za haF (h ▸ hcF))
  have hzbc : zb ≠ zc := fun h => hcb.symm (hF_inj.2 b c zb hbF (h ▸ hcF))
  -- Pick `i ∈ {a, b, c}` with `xᵢ ∉ L₂` and `zᵢ ∉ L₁`.
  have hex : ∃ (x₁ x₂ x₃ z₁ z₂ z₃ : X),
      L₁ = ({x₁, x₂, x₃} : Set X) ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      z₁ ∈ L₂ ∧ z₂ ∈ L₂ ∧ z₃ ∈ L₂ ∧ z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      (x₁, z₁) ∈ F ∧ (x₂, z₂) ∈ F ∧ (x₃, z₃) ∈ F ∧ x₁ ∉ L₂ ∧ z₁ ∉ L₁ := by
    by_cases ha2 : a ∉ L₂ ∧ za ∉ L₁
    · exact ⟨a, b, c, za, zb, zc, hL₁_eq, hab, hca.symm, hcb.symm,
        hza, hzb, hzc, hzab, hzac, hzbc, haF, hbF, hcF, ha2.1, ha2.2⟩
    · by_cases hb2 : b ∉ L₂ ∧ zb ∉ L₁
      · exact ⟨b, a, c, zb, za, zc, by rw [hL₁_eq]; ext u; simp; tauto,
          hab.symm, hcb.symm, hca.symm, hzb, hza, hzc, hzab.symm, hzbc, hzac,
          hbF, haF, hcF, hb2.1, hb2.2⟩
      · have hc2 : c ∉ L₂ ∧ zc ∉ L₁ := by
          by_contra hc_not
          push Not at ha2 hb2 hc_not
          by_cases haL₂ : a ∈ L₂
          · have hbL₂ : b ∉ L₂ := fun h => hne (hL₁.eq_of_mem_two hL₂ ha hb haL₂ h hab)
            have hcL₂ : c ∉ L₂ := fun h => hne (hL₁.eq_of_mem_two hL₂ ha hc haL₂ h hca.symm)
            exact hne (hL₂.eq_of_mem_two hL₁ hzb hzc (hb2 hbL₂) (hc_not hcL₂) hzbc).symm
          · have hzaL₁ : za ∈ L₁ := ha2 haL₂
            have hzbL₁ : zb ∉ L₁ := fun h => hne (hL₂.eq_of_mem_two hL₁ hza hzb hzaL₁ h hzab).symm
            have hzcL₁ : zc ∉ L₁ := fun h => hne (hL₂.eq_of_mem_two hL₁ hza hzc hzaL₁ h hzac).symm
            by_cases hbL₂ : b ∈ L₂
            · have hcL₂ : c ∉ L₂ := fun h => hne (hL₁.eq_of_mem_two hL₂ hb hc hbL₂ h hcb.symm)
              exact hzcL₁ (hc_not hcL₂)
            · exact hzbL₁ (hb2 hbL₂)
        exact ⟨c, a, b, zc, za, zb, by rw [hL₁_eq]; ext u; simp; tauto,
          hca, hcb, hab, hzc, hza, hzb, hzac.symm, hzbc.symm, hzab,
          hcF, haF, hbF, hc2.1, hc2.2⟩
  rcases hex with ⟨x₁, x₂, x₃, z₁, z₂, z₃, hL₁_triple, h12, h13, h23,
    hz₁, hz₂, hz₃, hz12, hz13, hz23, hm1, hm2, hm3, hx₁_not, hz₁_not⟩
  have hx₁ : x₁ ∈ L₁ := hL₁_triple ▸ Set.mem_insert x₁ _
  have hx₂ : x₂ ∈ L₁ := hL₁_triple ▸ Set.mem_insert_of_mem x₁ (Set.mem_insert x₂ _)
  have hx₃ : x₃ ∈ L₁ :=
    hL₁_triple ▸ Set.mem_insert_of_mem x₁ (Set.mem_insert_of_mem x₂ (Set.mem_singleton x₃))
  have hx₁z₁ : x₁ ≠ z₁ := fun h => hx₁_not (h ▸ hz₁)
  obtain ⟨o, ho_line, hox₁, hoz₁⟩ := IsLong.exists_third_point hPS.isLong_three hx₁z₁
  have hoL₁ : o ∉ L₁ := by
    intro hoL₁
    have hEq : line x₁ o = L₁ := hL₁.line_eq hx₁ hoL₁ hox₁.symm
    exact hz₁_not (hEq ▸ mem_line_right_of_mem ho_line hox₁.symm)
  have hoL₂ : o ∉ L₂ := by
    intro hoL₂
    have hEq : line z₁ o = L₂ := hL₂.line_eq hz₁ hoL₂ hoz₁.symm
    exact hx₁_not (hEq ▸ mem_line_left_of_mem ho_line hoz₁.symm)
  set P := flatHull (insert o L₁)
  have hP : IsPlane P := isPlane_flatHull_insert hL₁ hoL₁
  have hz₁P : z₁ ∈ P :=
    hP.1 x₁ (subset_flatHull _ (Set.mem_insert_of_mem o hx₁))
      o (subset_flatHull _ (Set.mem_insert o L₁)) (mem_line_right_of_mem ho_line hox₁.symm)
  have hex_w : ∃ w ∈ P, w ∉ L₂ ∧ w ∉ line z₁ o := by
    by_contra hall
    push Not at hall
    have hcov : P ⊆ ⋃ G ∈ ({L₂, line z₁ o} : Finset (Set X)), G := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
      by_cases hwL₂ : w ∈ L₂
      · exact ⟨L₂, Or.inl rfl, hwL₂⟩
      · exact ⟨line z₁ o, Or.inr rfl, hall w hw hwL₂⟩
    have hcard : (({L₂, line z₁ o} : Finset (Set X)).card + 1 : ℕ) ≤ 3 := by
      have hle : ({L₂, line z₁ o} : Finset (Set X)).card ≤ 2 := Finset.card_le_two
      omega
    have hLong : IsLong X ((({L₂, line z₁ o} : Finset (Set X)).card + 1 : ℕ) : Cardinal.{u}) :=
      fun S hS => le_trans (by exact_mod_cast hcard) (hPS.isLong_three S hS)
    have hℱ : ∀ G ∈ ({L₂, line z₁ o} : Finset (Set X)), IsFlat G := by
      intro G hG
      simp only [Finset.mem_insert, Finset.mem_singleton] at hG
      rcases hG with rfl | rfl
      · exact isFlat_of_isLine hL₂
      · exact isFlat_line z₁ o
    obtain ⟨G, hGmem, hPG⟩ := exists_subset_of_subset_biUnion_flats hP.1
      (Finset.insert_nonempty _ _) hℱ hcov hLong
    simp only [Finset.mem_insert, Finset.mem_singleton] at hGmem
    have hrkG : rank G = 2 := by
      rcases hGmem with rfl | rfl
      · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL₂).2
      · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨z₁, o, hoz₁.symm, rfl⟩).2
    have h32 : (3 : Cardinal.{u}) ≤ 2 := by
      calc
        (3 : Cardinal.{u}) = rank P := hP.2.symm
        _ ≤ rank G := rank_mono hPG
        _ = 2 := hrkG
    exact absurd h32 (by norm_num)
  rcases hex_w with ⟨w, hwP, hwL₂, hw_z₁o⟩
  have hwz₁ : w ≠ z₁ := fun h => hw_z₁o (h ▸ refl_left z₁ o)
  set Λ := line z₁ w
  have hΛ : IsLine Λ := ⟨z₁, w, hwz₁.symm, rfl⟩
  have hΛP : Λ ⊆ P := hP.1 z₁ hz₁P w hwP
  have hΛL₂ : Λ ≠ L₂ := fun h => hwL₂ (h ▸ refl_right z₁ w)
  have hoΛ : o ∉ Λ := by
    intro hoΛ
    have hEq : line z₁ o = Λ := hΛ.line_eq (refl_left z₁ w) hoΛ hoz₁.symm
    exact hw_z₁o (hEq ▸ refl_right z₁ w)
  have hL₁Λ_eq : flatHull (L₁ ∪ Λ) = P := by
    have hPL : IsPlane (flatHull (insert z₁ L₁)) := isPlane_flatHull_insert hL₁ hz₁_not
    have hsub1 : flatHull (insert z₁ L₁) ⊆ flatHull (L₁ ∪ Λ) := by
      apply flatHull_minimal (isFlat_flatHull _)
      intro p hp
      rcases hp with rfl | hpL₁
      · exact subset_flatHull _ (Or.inr (refl_left p w))
      · exact subset_flatHull _ (Or.inl hpL₁)
    have hsub2 : flatHull (L₁ ∪ Λ) ⊆ P :=
      flatHull_minimal hP.1 (Set.union_subset
      ((Set.subset_insert o L₁).trans (subset_flatHull _)) hΛP)
    have hrk_eq : rank (flatHull (L₁ ∪ Λ)) = 3 := by
      apply le_antisymm
      · calc
          rank (flatHull (L₁ ∪ Λ)) ≤ rank P := rank_mono hsub2
          _ = 3 := hP.2
      · calc
          (3 : Cardinal.{u}) = rank (flatHull (insert z₁ L₁)) := hPL.2.symm
          _ ≤ rank (flatHull (L₁ ∪ Λ)) := rank_mono hsub1
    exact hPS.isRanked _ _ (isFlat_flatHull _) hP.1 hsub2 (hrk_eq.trans hP.2.symm)
      (by rw [hrk_eq]; exact Cardinal.natCast_lt_aleph0)
  have hcop1 : Coplanar L₁ Λ := ⟨hL₁, hΛ, by rw [← rank_flatHull, hL₁Λ_eq, hP.2]⟩
  obtain ⟨hR, hRdom, hRrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
    hcop1 (hL₁Λ_eq.symm ▸ subset_flatHull _ (Set.mem_insert o L₁)) hoL₁ hoΛ
  set R := centralProjRel L₁ Λ o
  have hR_inj : IsPartialInj R := hR.props.1
  have hx₁y₁ : (x₁, z₁) ∈ R :=
    ⟨hx₁, refl_left z₁ w, line_comm x₁ o ▸ mem_line_right_of_mem ho_line hox₁.symm⟩
  obtain ⟨⟨a₂, y₂⟩, hx₂y₂, ha₂⟩ := show x₂ ∈ Prod.fst '' R by rw [hRdom]; exact hx₂
  dsimp only at ha₂; rw [ha₂] at hx₂y₂
  obtain ⟨⟨a₃, y₃⟩, hx₃y₃, ha₃⟩ := show x₃ ∈ Prod.fst '' R by rw [hRdom]; exact hx₃
  dsimp only at ha₃; rw [ha₃] at hx₃y₃
  have hy₂Λ : y₂ ∈ Λ := hRrng ▸ ⟨(x₂, y₂), hx₂y₂, rfl⟩
  have hy₃Λ : y₃ ∈ Λ := hRrng ▸ ⟨(x₃, y₃), hx₃y₃, rfl⟩
  have hy₂z₁ : y₂ ≠ z₁ := fun h => h12 (hR_inj.2 x₁ x₂ z₁ hx₁y₁ (h ▸ hx₂y₂))
  have hy₃z₁ : y₃ ≠ z₁ := fun h => h13 (hR_inj.2 x₁ x₃ z₁ hx₁y₁ (h ▸ hx₃y₃))
  have hy₂₃ : y₂ ≠ y₃ := fun h => h23 (hR_inj.2 x₂ x₃ y₂ hx₂y₂ (h ▸ hx₃y₃))
  have hconc2 : Concurrent Λ L₂ :=
    Concurrent.of_inter_nonempty_ne hΛ hL₂ hΛL₂ ⟨z₁, refl_left z₁ w, hz₁⟩
  have hP2 : IsPlane (flatHull (Λ ∪ L₂)) := hconc2.isPlane_flatHull_union
  have hy₂_notL₂ : y₂ ∉ L₂ := fun h => hΛL₂ (hΛ.eq_of_mem_two hL₂ hy₂Λ (refl_left z₁ w) h hz₁ hy₂z₁)
  have hy₃_notL₂ : y₃ ∉ L₂ := fun h => hΛL₂ (hΛ.eq_of_mem_two hL₂ hy₃Λ (refl_left z₁ w) h hz₁ hy₃z₁)
  have hy₂z₂ : y₂ ≠ z₂ := fun h => hy₂_notL₂ (h ▸ hz₂)
  have hy₃z₃ : y₃ ≠ z₃ := fun h => hy₃_notL₂ (h ▸ hz₃)
  obtain ⟨o', ho'₂, ho'₃⟩ := hPS.isProjective.inter_nonempty_of_subset_plane hP2
    ⟨y₂, z₂, hy₂z₂, rfl⟩ ⟨y₃, z₃, hy₃z₃, rfl⟩
    (hP2.1 y₂ (subset_flatHull _ (Or.inl hy₂Λ)) z₂ (subset_flatHull _ (Or.inr hz₂)))
    (hP2.1 y₃ (subset_flatHull _ (Or.inl hy₃Λ)) z₃ (subset_flatHull _ (Or.inr hz₃)))
  have ho'Λ : o' ∉ Λ := by
    intro ho'Λ
    by_cases h : o' = y₂
    · subst h
      have hEq : line o' y₃ = Λ := hΛ.line_eq hy₂Λ hy₃Λ hy₂₃
      have hz₃_in : z₃ ∈ Λ := hEq ▸ (line_comm y₃ o' ▸ mem_line_right_of_mem ho'₃ hy₂₃.symm)
      exact hΛL₂ (hΛ.eq_of_mem_two hL₂ hz₃_in (refl_left z₁ w) hz₃ hz₁ hz13.symm)
    · have hEq : line y₂ o' = Λ := hΛ.line_eq hy₂Λ ho'Λ (Ne.symm h)
      have hz₂_in : z₂ ∈ Λ := hEq ▸ mem_line_right_of_mem ho'₂ (Ne.symm h)
      exact hΛL₂ (hΛ.eq_of_mem_two hL₂ hz₂_in (refl_left z₁ w) hz₂ hz₁ hz12.symm)
  have ho'L₂ : o' ∉ L₂ := by
    intro ho'L₂
    by_cases h : o' = z₂
    · subst h
      have hEq : line o' z₃ = L₂ := hL₂.line_eq hz₂ hz₃ hz23
      have hy₃_in : y₃ ∈ L₂ := hEq ▸ (line_comm z₃ o' ▸ mem_line_left_of_mem ho'₃ hz23.symm)
      exact hy₃_notL₂ hy₃_in
    · have hEq : line z₂ o' = L₂ := hL₂.line_eq hz₂ ho'L₂ (Ne.symm h)
      have hy₂_in : y₂ ∈ L₂ := hEq ▸ mem_line_left_of_mem ho'₂ (Ne.symm h)
      exact hy₂_notL₂ hy₂_in
  have hcop2 : Coplanar Λ L₂ := ⟨hΛ, hL₂, by rw [← rank_flatHull, hP2.2]⟩
  obtain ⟨hR', hR'dom, hR'rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
    hcop2 (hP2.1 y₂ (subset_flatHull _ (Or.inl hy₂Λ)) z₂ (subset_flatHull _ (Or.inr hz₂)) ho'₂)
    ho'Λ ho'L₂
  set R' := centralProjRel Λ L₂ o'
  have hR'R_inj : IsPartialInj (relComp R' R) := isPartialInj_relComp hR'.props.1 hR_inj
  have hm1' : (x₁, z₁) ∈ relComp R' R := ⟨z₁, hx₁y₁, ⟨refl_left z₁ w, hz₁, refl_right o' z₁⟩⟩
  have hm2' : (x₂, z₂) ∈ relComp R' R :=
    ⟨y₂, hx₂y₂, ⟨hy₂Λ, hz₂,
    line_comm y₂ o' ▸ mem_line_right_of_mem ho'₂ (fun h => ho'Λ (h ▸ hy₂Λ))⟩⟩
  have hm3' : (x₃, z₃) ∈ relComp R' R :=
    ⟨y₃, hx₃y₃,
    ⟨hy₃Λ, hz₃, line_comm y₃ o' ▸ mem_line_right_of_mem ho'₃ (fun h => ho'Λ (h ▸ hy₃Λ))⟩⟩
  refine ⟨R, R', hR.isLinePerspectivity, hR'.isLinePerspectivity,
    hRdom, hRrng.trans hR'dom.symm, hR'rng, ?_⟩
  ext ⟨x, z⟩
  constructor
  · intro hxz
    have hxL₁ : x ∈ L₁ := hFdom ▸ ⟨(x, z), hxz, rfl⟩
    rw [hL₁_triple] at hxL₁
    rcases hxL₁ with rfl | rfl | rfl
    · exact (hF_inj.1 x z z₁ hxz hm1).symm ▸ hm1'
    · exact (hF_inj.1 x z z₂ hxz hm2).symm ▸ hm2'
    · exact (hF_inj.1 x z z₃ hxz hm3).symm ▸ hm3'
  · intro hxz
    have hmid := hRrng.trans hR'dom.symm
    obtain ⟨hdom, _⟩ := relComp_dom_rng_of_eq hmid
    have hxL₁ : x ∈ L₁ := (hdom.trans hRdom) ▸ ⟨(x, z), hxz, rfl⟩
    rw [hL₁_triple] at hxL₁
    rcases hxL₁ with rfl | rfl | rfl
    · exact (hR'R_inj.1 x z z₁ hxz hm1').symm ▸ hm1
    · exact (hR'R_inj.1 x z z₂ hxz hm2').symm ▸ hm2
    · exact (hR'R_inj.1 x z z₃ hxz hm3').symm ▸ hm3

/-- Helper for Lemma 23.4.5: the first branch `L₁ ∩ L₂ ∩ L₃ ≠ ∅`. -/
private lemma comp_three_eq_comp_two_of_inter_left (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {P₁ P₂ P₃ : Set (X × X)}
    (hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂) (hP₃ : IsLinePerspectivity P₃)
    (h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)
    (hinter : (Prod.fst '' P₁ ∩ Prod.fst '' P₂ ∩ Prod.fst '' P₃).Nonempty) :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = Prod.fst '' P₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧
      Prod.snd '' R' = Prod.snd '' P₃ ∧
      relComp P₃ (relComp P₂ P₁) = relComp R' R := by
  set L₁ := Prod.fst '' P₁
  set L₂ := Prod.fst '' P₂
  set L₃ := Prod.fst '' P₃
  set L₄ := Prod.snd '' P₃
  have hL₁ : IsLine L₁ := hP₁.2.1
  have hL₂ : IsLine L₂ := hP₂.2.1
  have hL₃ : IsLine L₃ := hP₃.2.1
  have hL₄ : IsLine L₄ := hP₃.2.2
  by_cases h12eq : L₁ = L₂
  · have hP₁id : P₁ = idRel L₁ := hP₁.eq_idRel_of_dom_eq_rng (h12eq.trans h12.symm)
    refine ⟨P₂, P₃, hP₂, hP₃, h12eq.symm, h23, rfl, ?_⟩
    rw [hP₁id, relComp_idRel_right (by rw [h12eq])]
  · by_cases h23eq : L₂ = L₃
    · have hP₂id : P₂ = idRel L₂ := hP₂.eq_idRel_of_dom_eq_rng (h23eq.trans h23.symm)
      refine ⟨P₁, P₃, hP₁, hP₃, rfl, h12.trans h23eq, rfl, ?_⟩
      rw [hP₂id, relComp_idRel_left (by rw [h12])]
    · by_cases h34eq : L₃ = L₄
      · have hP₃id : P₃ = idRel L₃ := hP₃.eq_idRel_of_dom_eq_rng h34eq
        refine ⟨P₁, P₂, hP₁, hP₂, rfl, h12, h23.trans h34eq, ?_⟩
        obtain ⟨_, hrng21⟩ := relComp_dom_rng_of_eq h12
        rw [hP₃id, relComp_idRel_left (by rw [hrng21, h23])]
      · by_cases h13eq : L₁ ≠ L₃
        · have hP₂₁ : IsLinePerspectivity (relComp P₂ P₁) :=
            (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L₁ L₂ L₃ P₁ P₂
              hL₁ hL₂ hL₃ hinter h13eq hP₁ hP₂ rfl h12 rfl h23
          obtain ⟨hdom21, hrng21⟩ := relComp_dom_rng_of_eq h12
          exact ⟨relComp P₂ P₁, P₃, hP₂₁, hP₃, hdom21, hrng21.trans h23, rfl, rfl⟩
        · push Not at h13eq
          -- Now `L₁ = L₃`, `L₁ ≠ L₂`, `L₃ ≠ L₄`.
          rcases hinter with ⟨q, ⟨hq1, hq2⟩, _⟩
          obtain ⟨p, hp3, hp4⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hP₃
          have hp1 : p ∈ L₁ := h13eq ▸ hp3
          by_cases hp2 : p ∈ L₂
          · -- `p ∈ L₂ ∩ L₃ ∩ L₄`
            by_cases h24eq : L₂ ≠ L₄
            · have hP₃₂ : IsLinePerspectivity (relComp P₃ P₂) :=
                (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L₂ L₃ L₄ P₂ P₃
                  hL₂ hL₃ hL₄ ⟨p, ⟨hp2, hp3⟩, hp4⟩ h24eq hP₂ hP₃ rfl h23 rfl rfl
              obtain ⟨hdom32, hrng32⟩ := relComp_dom_rng_of_eq h23
              exact ⟨P₁, relComp P₃ P₂, hP₁, hP₃₂, rfl, h12.trans hdom32.symm, hrng32,
                (relComp_assoc P₃ P₂ P₁).symm⟩
            · push Not at h24eq
              -- `L₂ = L₄` and `p ∈ L₁ ∩ L₂`. Pick a line `L₂'` in `flatHull (L₁ ∪ L₂)` through `p`
              -- distinct from `L₁` and `L₂`, and a center `o ∈ flatHull (L₁ ∪ L₂) \ (L₂ ∪ L₂')`.
              have hconc12 : Concurrent L₁ L₂ :=
                Concurrent.of_inter_nonempty_ne hL₁ hL₂ h12eq ⟨p, hp1, hp2⟩
              have hPlane : IsPlane (flatHull (L₁ ∪ L₂)) := hconc12.isPlane_flatHull_union
              have hex_w : ∃ w ∈ flatHull (L₁ ∪ L₂), w ∉ L₁ ∧ w ∉ L₂ := by
                by_contra hall
                push Not at hall
                have hcov : flatHull (L₁ ∪ L₂) ⊆ ⋃ G ∈ ({L₁, L₂} : Finset (Set X)), G := by
                  intro w hw
                  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
                  by_cases hw1 : w ∈ L₁
                  · exact ⟨L₁, Or.inl rfl, hw1⟩
                  · exact ⟨L₂, Or.inr rfl, hall w hw hw1⟩
                have hcard : (({L₁, L₂} : Finset (Set X)).card + 1 : ℕ) ≤ 3 := by
                  have hle : ({L₁, L₂} : Finset (Set X)).card ≤ 2 := Finset.card_le_two
                  omega
                have hLong : IsLong X
                    ((({L₁, L₂} : Finset (Set X)).card + 1 : ℕ) : Cardinal.{u}) :=
                  fun S hS => le_trans (by exact_mod_cast hcard) (hPS.isLong_three S hS)
                have hℱ : ∀ G ∈ ({L₁, L₂} : Finset (Set X)), IsFlat G := by
                  intro G hG
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hG
                  rcases hG with rfl | rfl
                  · exact isFlat_of_isLine hL₁
                  · exact isFlat_of_isLine hL₂
                obtain ⟨G, hGmem, hPG⟩ := exists_subset_of_subset_biUnion_flats hPlane.1
                  (Finset.insert_nonempty _ _) hℱ hcov hLong
                simp only [Finset.mem_insert, Finset.mem_singleton] at hGmem
                have hrkG : rank G = 2 := by
                  rcases hGmem with rfl | rfl
                  · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL₁).2
                  · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL₂).2
                have h32 : (3 : Cardinal.{u}) ≤ 2 := by
                  calc
                    (3 : Cardinal.{u}) = rank (flatHull (L₁ ∪ L₂)) := hPlane.2.symm
                    _ ≤ rank G := rank_mono hPG
                    _ = 2 := hrkG
                exact absurd h32 (by norm_num)
              rcases hex_w with ⟨w, hwP, hw1, hw2⟩
              have hwp : w ≠ p := fun h => hw1 (h ▸ hp1)
              set L₂' := line p w
              have hL₂' : IsLine L₂' := ⟨p, w, hwp.symm, rfl⟩
              have hL₂'1 : L₂' ≠ L₁ := fun h => hw1 (h ▸ refl_right p w)
              have hL₂'2 : L₂' ≠ L₂ := fun h => hw2 (h ▸ refl_right p w)
              have hL₂'P : L₂' ⊆ flatHull (L₁ ∪ L₂) :=
                hPlane.1 p (subset_flatHull _ (Or.inl hp1)) w hwP
              have hPlane2 : flatHull (L₂ ∪ L₂') = flatHull (L₁ ∪ L₂) := by
                have hconc : Concurrent L₂ L₂' :=
                  Concurrent.of_inter_nonempty_ne hL₂ hL₂' hL₂'2.symm ⟨p, hp2, refl_left p w⟩
                have hP2 := hconc.isPlane_flatHull_union
                exact hPS.isRanked _ _ hP2.1 hPlane.1
                  (flatHull_minimal hPlane.1
                    (Set.union_subset (Set.subset_union_right.trans (subset_flatHull _)) hL₂'P))
                  (hP2.2.trans hPlane.2.symm) (by rw [hP2.2]; exact Cardinal.natCast_lt_aleph0)
              have hex_o : ∃ o ∈ flatHull (L₂ ∪ L₂'), o ∉ L₂ ∧ o ∉ L₂' := by
                obtain ⟨a, ha1, hap⟩ := hL₁.exists_ne p
                refine ⟨a, hPlane2.symm ▸ subset_flatHull _ (Or.inl ha1), ?_, ?_⟩
                · intro ha2
                  exact h12eq (hL₁.eq_of_mem_two hL₂ hp1 ha1 hp2 ha2 hap.symm)
                · intro ha2'
                  exact hL₂'1 (hL₂'.eq_of_mem_two hL₁ (refl_left p w) ha2' hp1 ha1 hap.symm)
              rcases hex_o with ⟨o, hoP, ho2, ho2'⟩
              have hcop2 : Coplanar L₂ L₂' :=
                ⟨hL₂, hL₂', by rw [← rank_flatHull, hPlane2, hPlane.2]⟩
              obtain ⟨hT, hTdom, hTrng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
                hcop2 hoP ho2 ho2'
              set T := centralProjRel L₂ L₂' o
              have hR : IsLinePerspectivity (relComp T P₁) :=
                (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L₁ L₂ L₂' P₁ T
                  hL₁ hL₂ hL₂' ⟨p, ⟨hp1, hp2⟩, refl_left p w⟩ hL₂'1.symm
                  hP₁ hT.isLinePerspectivity rfl h12 hTdom hTrng
              have hQ : IsLinePerspectivity (relComp P₂ (relInv T)) :=
                (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L₂' L₂ L₃ (relInv T) P₂
                  hL₂' hL₂ hL₃ ⟨p, ⟨refl_left p w, hp2⟩, hp3⟩ (h13eq ▸ hL₂'1)
                  hT.isLinePerspectivity.relInv hP₂
                  ((relInv_fst_image T).trans hTrng) ((relInv_snd_image T).trans hTdom) rfl h23
              obtain ⟨hQdom, hQrng⟩ :=
                relComp_dom_rng_of_eq ((relInv_snd_image T).trans hTdom)
              have hR' : IsLinePerspectivity (relComp P₃ (relComp P₂ (relInv T))) :=
                (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L₂' L₃ L₄
                  (relComp P₂ (relInv T)) P₃ hL₂' hL₃ hL₄ ⟨p, ⟨refl_left p w, hp3⟩, hp4⟩
                  (h24eq ▸ hL₂'2) hQ hP₃ (hQdom.trans ((relInv_fst_image T).trans hTrng))
                  (hQrng.trans h23) rfl rfl
              obtain ⟨hRdom, hRrng⟩ := relComp_dom_rng_of_eq (h12.trans hTdom.symm)
              obtain ⟨hR'dom, hR'rng⟩ := relComp_dom_rng_of_eq (hQrng.trans h23)
              refine ⟨relComp T P₁, relComp P₃ (relComp P₂ (relInv T)), hR, hR',
                hRdom, (hRrng.trans hTrng).trans (hR'dom.trans (hQdom.trans
                  ((relInv_fst_image T).trans hTrng))).symm, hR'rng, ?_⟩
              rw [relComp_assoc, relComp_assoc, ← relComp_assoc (relInv T) T P₁,
                relComp_relInv_self hT.props.1, hTdom, relComp_idRel_left (by rw [h12]),
                ← relComp_assoc]
          · -- `p ∉ L₂`, so `L₂ ∩ L₃ ∩ L₄ = ∅`.
            have hdisj234 : L₂ ∩ L₃ ∩ L₄ = ∅ := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
              rintro ⟨⟨hx2, hx3⟩, hx4⟩
              have hxp : x = p := by
                by_contra hne
                exact h34eq (hL₃.eq_of_mem_two hL₄ hx3 hp3 hx4 hp4 hne)
              exact hp2 (hxp ▸ hx2)
            by_cases h4 : (4 : Cardinal.{u}) ≤ #L₄
            · obtain ⟨o₃, hP₃o⟩ := isLinePerspectivity_iff_exists.mp hP₃
              have hq3 : q ∈ L₃ := h13eq ▸ hq1
              obtain ⟨⟨a, b⟩, hqb, ha⟩ := show q ∈ Prod.fst '' P₃ from hq3
              dsimp only at ha; rw [ha] at hqb
              have hb4 : b ∈ L₄ := ⟨(q, b), hqb, rfl⟩
              have hex_x : ∃ x ∈ L₄, x ≠ p ∧ x ≠ b ∧ x ∉ L₂ := by
                by_contra hall
                push Not at hall
                have hL₄_sub : L₄ ⊆ ({p, b} : Set X) ∪ (L₄ ∩ L₂) := by
                  intro x hx4
                  by_cases hxp : x = p
                  · exact Or.inl (Or.inl hxp)
                  · by_cases hxb : x = b
                    · exact Or.inl (Or.inr hxb)
                    · exact Or.inr ⟨hx4, hall x hx4 hxp hxb⟩
                have hL₄L₂_le : #(L₄ ∩ L₂ : Set X) ≤ 1 := by
                  by_contra hgt
                  push Not at hgt
                  have h2 : (2 : Cardinal.{u}) ≤ #(L₄ ∩ L₂ : Set X) := by
                    by_contra hlt2
                    push Not at hlt2
                    exact absurd (cardinal_le_nat_of_lt_succ hlt2) (not_le.mpr hgt)
                  obtain ⟨u, ⟨hu4, hu2⟩, v, ⟨hv4, hv2⟩, huv⟩ := exists_pair_ne_of_two_le_mk h2
                  have hEq : L₄ = L₂ := hL₄.eq_of_mem_two hL₂ hu4 hv4 hu2 hv2 huv
                  exact hp2 (hEq ▸ hp4)
                have hle3 : #L₄ ≤ 3 := by
                  calc
                    #L₄ ≤ #((({p, b} : Set X) ∪ (L₄ ∩ L₂) : Set X)) :=
                      Cardinal.mk_le_mk_of_subset hL₄_sub
                    _ ≤ #({p, b} : Set X) + #(L₄ ∩ L₂ : Set X) := Cardinal.mk_union_le _ _
                    _ ≤ 2 + 1 := add_le_add (mk_pair_le_two p b) hL₄L₂_le
                    _ = 3 := by norm_num
                exact absurd (h4.trans hle3) (by norm_num)
              rcases hex_x with ⟨x, hx4, hxp, hxb, hx2⟩
              have hxq : x ≠ q := fun h => hx2 (h ▸ hq2)
              set Λ' := line q x
              have hΛ' : IsLine Λ' := ⟨q, x, hxq.symm, rfl⟩
              have hL₂Λ' : L₂ ≠ Λ' := fun h => hx2 (h ▸ refl_right q x)
              have hΛ'L₄ : Λ' ≠ L₄ := by
                intro h
                have hq4 : q ∈ L₄ := h ▸ refl_left q x
                have hqp : q = p := by
                  by_contra hne
                  exact h34eq (hL₃.eq_of_mem_two hL₄ hq3 hp3 hq4 hp4 hne)
                exact hp2 (hqp ▸ hq2)
              have hΛ'L₁ : Λ' ≠ L₁ := by
                intro h
                have hx3 : x ∈ L₃ := h13eq ▸ (h ▸ refl_right q x)
                exact h34eq (hL₃.eq_of_mem_two hL₄ hx3 hp3 hx4 hp4 hxp)
              have ho₃Λ' : o₃ ∉ Λ' := by
                intro ho₃Λ'
                have ho₃q : o₃ ≠ q := fun h => hP₃o.props.2.2.2.1 (Or.inl (h ▸ hq3))
                have hEq : line o₃ q = Λ' := hΛ'.line_eq ho₃Λ' (refl_left q x) ho₃q
                have hx_o₃q : x ∈ line o₃ q := hEq ▸ refl_right q x
                have hqx : (q, x) ∈ P₃ := by
                  rw [hP₃o.1.2]; exact ⟨hq3, hx4, hx_o₃q⟩
                exact hxb (hP₃o.1.1 q x b hqx hqb)
              obtain ⟨S, R', hS, hR', hSdom, hSrng, hR'dom, hR'rng, hEq⟩ :=
                exists_linePerspectivity_change_mid_left hPS hDes hL₂ hL₃ hL₄ hΛ' hdisj234
                  hP₂ hP₃o rfl h23 rfl rfl ⟨x, refl_right q x, hx4⟩
                  ⟨q, ⟨hq2, hq3⟩, refl_left q x⟩ hL₂Λ' hΛ'L₄ ho₃Λ'
              have hR : IsLinePerspectivity (relComp S P₁) :=
                (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDes L₁ L₂ Λ' P₁ S
                  hL₁ hL₂ hΛ' ⟨q, ⟨hq1, hq2⟩, refl_left q x⟩ hΛ'L₁.symm
                  hP₁ hS rfl h12 hSdom hSrng
              obtain ⟨hRdom, hRrng⟩ := relComp_dom_rng_of_eq (h12.trans hSdom.symm)
              refine ⟨relComp S P₁, R', hR, hR', hRdom, (hRrng.trans hSrng).trans hR'dom.symm,
                hR'rng, ?_⟩
              rw [← relComp_assoc, hEq, relComp_assoc]
            · -- `#L₄ < 4`, so `#L₄ = 3`, hence `#L₁ = 3` and `L₁ ≠ L₄`.
              push Not at h4
              have hle3 : #L₄ ≤ 3 := cardinal_le_nat_of_lt_succ h4
              have hge3 : (3 : Cardinal.{u}) ≤ #L₄ := hPS.isLong_three L₄ hL₄
              have hmk4 : #L₄ = 3 := le_antisymm hle3 hge3
              obtain ⟨hdom21, hrng21⟩ := relComp_dom_rng_of_eq h12
              obtain ⟨hdom321, hrng321⟩ := relComp_dom_rng_of_eq (hrng21.trans h23)
              have hF_inj : IsPartialInj (relComp P₃ (relComp P₂ P₁)) := by
                obtain ⟨o₁, h1⟩ := isLinePerspectivity_iff_exists.mp hP₁
                obtain ⟨o₂, h2⟩ := isLinePerspectivity_iff_exists.mp hP₂
                obtain ⟨o₃, h3⟩ := isLinePerspectivity_iff_exists.mp hP₃
                exact isPartialInj_relComp h3.props.1 (isPartialInj_relComp h2.props.1 h1.props.1)
              have hmk1 : #L₁ = 3 := by
                have hbij : #L₁ = #L₄ := by
                  have hdomF : Prod.fst '' relComp P₃ (relComp P₂ P₁) = L₁ := hdom321.trans hdom21
                  have hdomF : Prod.fst '' relComp P₃ (relComp P₂ P₁) = L₁ := hdom321.trans hdom21
                  have hrngF : Prod.snd '' relComp P₃ (relComp P₂ P₁) = L₄ := hrng321
                  have hdom_ex : ∀ x : L₁, ∃ y : X, (x.1, y) ∈ relComp P₃ (relComp P₂ P₁) := by
                    intro x
                    have hx : x.1 ∈ Prod.fst '' relComp P₃ (relComp P₂ P₁) := by
                      rw [hdomF]; exact x.2
                    rcases hx with ⟨⟨a, b⟩, hab, hax⟩
                    dsimp only at hax; rw [hax] at hab
                    exact ⟨b, hab⟩
                  have hrng_ex : ∀ y : L₄, ∃ x : X, (x, y.1) ∈ relComp P₃ (relComp P₂ P₁) := by
                    intro y
                    have hy : y.1 ∈ Prod.snd '' relComp P₃ (relComp P₂ P₁) := by
                      rw [hrng321]; exact y.2
                    rcases hy with ⟨⟨a, b⟩, hab, hby⟩
                    dsimp only at hby; rw [hby] at hab
                    exact ⟨a, hab⟩
                  exact Cardinal.mk_congr
                    { toFun := fun x => ⟨Classical.choose (hdom_ex x), by
                        rw [← hrngF]; exact ⟨(x.1, _), Classical.choose_spec (hdom_ex x), rfl⟩⟩
                      invFun := fun y => ⟨Classical.choose (hrng_ex y), by
                        rw [← hdomF]; exact ⟨(_, y.1), Classical.choose_spec (hrng_ex y), rfl⟩⟩
                      left_inv := fun x => Subtype.ext (hF_inj.2 _ _ _
                        (Classical.choose_spec (hrng_ex _)) (Classical.choose_spec (hdom_ex x)))
                      right_inv := fun y => Subtype.ext (hF_inj.1 _ _ _
                        (Classical.choose_spec (hdom_ex _)) (Classical.choose_spec (hrng_ex y))) }
                exact hbij.trans hmk4
              exact comp_two_linePerspectivity_of_mk_eq_three hPS hL₁ hL₄ (h13eq ▸ h34eq)
                hF_inj (hdom321.trans hdom21) hrng321 hmk1

/-- Lemma 23.4.5. If `P₁, P₂, P₃` are composable line perspectivities in a Desarguesian projective
space and either `dom[P₁] ∩ dom[P₂] ∩ dom[P₃] ≠ ∅` or `rng[P₁] ∩ rng[P₂] ∩ rng[P₃] ≠ ∅`, then
`P₃ P₂ P₁ = R' R` for some line perspectivities `R, R'`. -/
theorem comp_three_eq_comp_two_of_concurrent (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {P₁ P₂ P₃ : Set (X × X)}
    (hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂) (hP₃ : IsLinePerspectivity P₃)
    (h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)
    (hinter : (Prod.fst '' P₁ ∩ Prod.fst '' P₂ ∩ Prod.fst '' P₃).Nonempty ∨
              (Prod.snd '' P₁ ∩ Prod.snd '' P₂ ∩ Prod.snd '' P₃).Nonempty) :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = Prod.fst '' P₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧
      Prod.snd '' R' = Prod.snd '' P₃ ∧
      relComp P₃ (relComp P₂ P₁) = relComp R' R := by
  rcases hinter with hleft | hright
  · exact comp_three_eq_comp_two_of_inter_left hPS hDes hP₁ hP₂ hP₃ h12 h23 hleft
  · have h12' : Prod.snd '' relInv P₃ = Prod.fst '' relInv P₂ :=
      (relInv_snd_image P₃).trans (h23.symm.trans (relInv_fst_image P₂).symm)
    have h23' : Prod.snd '' relInv P₂ = Prod.fst '' relInv P₁ :=
      (relInv_snd_image P₂).trans (h12.symm.trans (relInv_fst_image P₁).symm)
    have hleft' : (Prod.fst '' relInv P₃ ∩ Prod.fst '' relInv P₂ ∩
        Prod.fst '' relInv P₁).Nonempty := by
      rcases hright with ⟨x, ⟨h1, h2⟩, h3⟩
      exact ⟨x, ⟨(relInv_fst_image P₃).symm ▸ h3, (relInv_fst_image P₂).symm ▸ h2⟩,
        (relInv_fst_image P₁).symm ▸ h1⟩
    obtain ⟨S, S', hS, hS', hSdom, hSmid, hS'rng, hEq⟩ :=
      comp_three_eq_comp_two_of_inter_left hPS hDes hP₃.relInv hP₂.relInv hP₁.relInv
        h12' h23' hleft'
    refine ⟨relInv S', relInv S, hS'.relInv, hS.relInv,
      (relInv_fst_image S').trans (hS'rng.trans (relInv_snd_image P₁)),
      (relInv_snd_image S').trans (hSmid.symm.trans (relInv_fst_image S).symm),
      (relInv_snd_image S).trans (hSdom.trans (relInv_fst_image P₃)), ?_⟩
    have hinv_inv : ∀ Q : Set (X × X), relInv (relInv Q) = Q := fun Q => by ext ⟨a, b⟩; rfl
    have h := congrArg relInv hEq
    rw [relInv_relComp, relInv_relComp, relInv_relComp, hinv_inv, hinv_inv, hinv_inv,
      relComp_assoc] at h
    exact h

/-- Helper for Lemma 23.4.6: the branch where `p₃₄ ∉ L₁` (and `L₁ ∩ L₂ ∩ L₃ = ∅ = L₂ ∩ L₃ ∩ L₄`). -/
private lemma comp_three_eq_comp_two_of_not_mem (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {P₁ P₂ P₃ : Set (X × X)}
    (hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂) (hP₃ : IsLinePerspectivity P₃)
    (h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)
    (h14 : Prod.fst '' P₁ ≠ Prod.snd '' P₃)
    (hdisj123 : Prod.fst '' P₁ ∩ Prod.fst '' P₂ ∩ Prod.fst '' P₃ = ∅)
    (hdisj234 : Prod.fst '' P₂ ∩ Prod.fst '' P₃ ∩ Prod.snd '' P₃ = ∅)
    {p₁₂ p₃₄ : X} (hp12_1 : p₁₂ ∈ Prod.fst '' P₁) (hp12_2 : p₁₂ ∈ Prod.fst '' P₂)
    (hp34_3 : p₃₄ ∈ Prod.fst '' P₃) (hp34_4 : p₃₄ ∈ Prod.snd '' P₃)
    (hp34_not1 : p₃₄ ∉ Prod.fst '' P₁) :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = Prod.fst '' P₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧
      Prod.snd '' R' = Prod.snd '' P₃ ∧
      relComp P₃ (relComp P₂ P₁) = relComp R' R := by
  set L₁ := Prod.fst '' P₁
  set L₂ := Prod.fst '' P₂
  set L₃ := Prod.fst '' P₃
  set L₄ := Prod.snd '' P₃
  have hL₁ : IsLine L₁ := hP₁.2.1
  have hL₂ : IsLine L₂ := hP₂.2.1
  have hL₃ : IsLine L₃ := hP₃.2.1
  have hL₄ : IsLine L₄ := hP₃.2.2
  have hp12_not3 : p₁₂ ∉ L₃ := fun h => not_mem_of_inter_eq_empty hdisj123 ⟨hp12_1, hp12_2⟩ h
  have hp34_not2 : p₃₄ ∉ L₂ := fun h => not_mem_of_inter_eq_empty hdisj234 ⟨h, hp34_3⟩ hp34_4
  have hne_p : p₁₂ ≠ p₃₄ := fun h => hp12_not3 (h ▸ hp34_3)
  set Λ := line p₁₂ p₃₄
  have hΛ : IsLine Λ := ⟨p₁₂, p₃₄, hne_p, rfl⟩
  have hL₁Λ : L₁ ≠ Λ := fun h => hp34_not1 (h ▸ refl_right p₁₂ p₃₄)
  have hΛL₃ : Λ ≠ L₃ := fun h => hp12_not3 (h ▸ refl_left p₁₂ p₃₄)
  obtain ⟨o₂, hP₂o⟩ := isLinePerspectivity_iff_exists.mp hP₂
  by_cases ho₂Λ : o₂ ∉ Λ
  · obtain ⟨P₁', P₂', hP₁', hP₂', hP₁'dom, hP₁'rng, hP₂'dom, hP₂'rng, hEq⟩ :=
      exists_linePerspectivity_change_mid_left hPS hDes hL₁ hL₂ hL₃ hΛ hdisj123
        hP₁ hP₂o rfl h12 rfl h23 ⟨p₃₄, refl_right p₁₂ p₃₄, hp34_3⟩
        ⟨p₁₂, ⟨hp12_1, hp12_2⟩, refl_left p₁₂ p₃₄⟩ hL₁Λ hΛL₃ ho₂Λ
    have hinter' : (Prod.snd '' P₁' ∩ Prod.snd '' P₂' ∩ Prod.snd '' P₃).Nonempty :=
      ⟨p₃₄, ⟨hP₁'rng.symm ▸ refl_right p₁₂ p₃₄, hP₂'rng.symm ▸ hp34_3⟩, hp34_4⟩
    obtain ⟨R, R', hR, hR', hRdom, hRmid, hR'rng, hEq2⟩ :=
      comp_three_eq_comp_two_of_concurrent hPS hDes hP₁' hP₂' hP₃
        (hP₁'rng.trans hP₂'dom.symm) (hP₂'rng.trans rfl) (Or.inr hinter')
    refine ⟨R, R', hR, hR', hRdom.trans hP₁'dom, hRmid, hR'rng, ?_⟩
    rw [hEq, hEq2]
  · push Not at ho₂Λ
    -- `o₂ ∈ Λ`, so `(p₁₂, p₃₄) ∈ P₂`.
    have hp12_34 : (p₁₂, p₃₄) ∈ P₂ := by
      rw [hP₂o.1.2]
      have ho₂_ne : o₂ ≠ p₁₂ := fun h => hP₂o.props.2.2.2.1 (Or.inl (h ▸ hp12_2))
      have hEq : line o₂ p₁₂ = Λ := hΛ.line_eq ho₂Λ (refl_left p₁₂ p₃₄) ho₂_ne
      exact ⟨hp12_2, h23.symm ▸ hp34_3, hEq ▸ refl_right p₁₂ p₃₄⟩
    by_cases h4 : (4 : Cardinal.{u}) ≤ #L₁
    · obtain ⟨o₁, hP₁o⟩ := isLinePerspectivity_iff_exists.mp hP₁
      obtain ⟨p₂₃, hp23_2, hp23_3⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hP₂
      have hp23_3' : p₂₃ ∈ L₃ := h23 ▸ hp23_3
      obtain ⟨⟨y₀, b₀⟩, hy₀p23, hb₀⟩ := show p₂₃ ∈ Prod.snd '' P₁ by rw [h12]; exact hp23_2
      dsimp only at hb₀; rw [hb₀] at hy₀p23
      have hy₀1 : y₀ ∈ L₁ := ⟨(y₀, p₂₃), hy₀p23, rfl⟩
      have hex_y : ∃ y ∈ L₁, y ≠ p₁₂ ∧ y ≠ y₀ ∧ y ∉ L₃ := by
        by_contra hall
        push Not at hall
        have hL₁_sub : L₁ ⊆ ({p₁₂, y₀} : Set X) ∪ (L₁ ∩ L₃) := by
          intro y hy1
          by_cases h1 : y = p₁₂
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : y = y₀
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨hy1, hall y hy1 h1 h2⟩
        have hL₁L₃_le : #(L₁ ∩ L₃ : Set X) ≤ 1 := by
          by_contra hgt
          push Not at hgt
          have h2 : (2 : Cardinal.{u}) ≤ #(L₁ ∩ L₃ : Set X) := by
            by_contra hlt2
            push Not at hlt2
            exact absurd (cardinal_le_nat_of_lt_succ hlt2) (not_le.mpr hgt)
          obtain ⟨u, ⟨hu1, hu3⟩, v, ⟨hv1, hv3⟩, huv⟩ := exists_pair_ne_of_two_le_mk h2
          exact hp12_not3 ((hL₁.eq_of_mem_two hL₃ hu1 hv1 hu3 hv3 huv) ▸ hp12_1)
        have hle3 : #L₁ ≤ 3 := by
          calc
            #L₁ ≤ #((({p₁₂, y₀} : Set X) ∪ (L₁ ∩ L₃) : Set X)) :=
              Cardinal.mk_le_mk_of_subset hL₁_sub
            _ ≤ #({p₁₂, y₀} : Set X) + #(L₁ ∩ L₃ : Set X) := Cardinal.mk_union_le _ _
            _ ≤ 2 + 1 := add_le_add (mk_pair_le_two p₁₂ y₀) hL₁L₃_le
            _ = 3 := by norm_num
        exact absurd (h4.trans hle3) (by norm_num)
      rcases hex_y with ⟨y, hy1, hyp12, hyy₀, hy3⟩
      have hyp23 : y ≠ p₂₃ := fun h => hy3 (h ▸ hp23_3')
      set N := line y p₂₃
      have hN : IsLine N := ⟨y, p₂₃, hyp23, rfl⟩
      have hL₁N : L₁ ≠ N := fun h =>
        not_mem_of_inter_eq_empty hdisj123 ⟨h ▸ refl_right y p₂₃, hp23_2⟩ hp23_3'
      have hNL₃ : N ≠ L₃ := fun h => hy3 (h ▸ refl_left y p₂₃)
      have ho₁N : o₁ ∉ N := by
        intro ho₁N
        have ho₁y : o₁ ≠ y := fun h => hP₁o.props.2.2.2.1 (Or.inl (h ▸ hy1))
        have hEq : line o₁ y = N := hN.line_eq ho₁N (refl_left y p₂₃) ho₁y
        have hp23_in : p₂₃ ∈ line o₁ y := hEq ▸ refl_right y p₂₃
        have hyp : (y, p₂₃) ∈ P₁ := by
          rw [hP₁o.1.2]; exact ⟨hy1, h12.symm ▸ hp23_2, hp23_in⟩
        exact hyy₀ (hP₁o.props.1.2 y y₀ p₂₃ hyp hy₀p23)
      obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hQ₁dom, hQ₁rng, hQ₂dom, hQ₂rng, hEqQ⟩ :=
        exists_linePerspectivity_change_mid_right hPS hDes hL₁ hL₂ hL₃ hN hdisj123
          hP₁o hP₂ rfl h12 rfl h23 ⟨y, hy1, refl_left y p₂₃⟩
          ⟨p₂₃, ⟨refl_right y p₂₃, hp23_2⟩, hp23_3'⟩ hL₁N hNL₃ ho₁N
      by_cases hconcQ : (Prod.fst '' Q₁ ∩ Prod.fst '' Q₂ ∩ Prod.fst '' P₃).Nonempty ∨
          (Prod.snd '' Q₁ ∩ Prod.snd '' Q₂ ∩ Prod.snd '' P₃).Nonempty
      · obtain ⟨R, R', hR, hR', hRdom, hRmid, hR'rng, hEq2⟩ :=
          comp_three_eq_comp_two_of_concurrent hPS hDes hQ₁ hQ₂ hP₃
            (hQ₁rng.trans hQ₂dom.symm) (hQ₂rng.trans rfl) hconcQ
        refine ⟨R, R', hR, hR', hRdom.trans hQ₁dom, hRmid, hR'rng, ?_⟩
        rw [hEqQ, hEq2]
      · push Not at hconcQ
        have hdisjQ : L₁ ∩ N ∩ L₃ = ∅ := by
          rw [← hQ₁dom, ← hQ₂dom]
          exact hconcQ.1
        have hyp34 : y ≠ p₃₄ := fun h => hp34_not1 (h ▸ hy1)
        set Λ' := line y p₃₄
        have hΛ' : IsLine Λ' := ⟨y, p₃₄, hyp34, rfl⟩
        have hL₁Λ' : L₁ ≠ Λ' := fun h => hp34_not1 (h ▸ refl_right y p₃₄)
        have hΛ'L₃ : Λ' ≠ L₃ := fun h => hy3 (h ▸ refl_left y p₃₄)
        obtain ⟨o₂', hQ₂o⟩ := isLinePerspectivity_iff_exists.mp hQ₂
        have ho₂'Λ' : o₂' ∉ Λ' := by
          intro ho₂'Λ'
          have ho₂'y : o₂' ≠ y :=
            fun h => hQ₂o.props.2.2.2.1 (Or.inl (hQ₂dom.symm ▸ (h ▸ refl_left y p₂₃)))
          have hEq : line o₂' y = Λ' := hΛ'.line_eq ho₂'Λ' (refl_left y p₃₄) ho₂'y
          have hy34 : (y, p₃₄) ∈ Q₂ := by
            rw [hQ₂o.1.2]
            exact ⟨hQ₂dom.symm ▸ refl_left y p₂₃, hQ₂rng.symm ▸ hp34_3, hEq ▸ refl_right y p₃₄⟩
          obtain ⟨o₁', hQ₁o⟩ := isLinePerspectivity_iff_exists.mp hQ₁
          have hyy : (y, y) ∈ Q₁ :=
            hQ₁o.props.2.2.1 y ⟨hQ₁dom.symm ▸ hy1, hQ₁rng.symm ▸ refl_left y p₂₃⟩
          have hy34_comp : (y, p₃₄) ∈ relComp P₂ P₁ := hEqQ.symm ▸ ⟨y, hyy, hy34⟩
          have hp12_comp : (p₁₂, p₃₄) ∈ relComp P₂ P₁ :=
            ⟨p₁₂, hP₁o.props.2.2.1 p₁₂ ⟨hp12_1, h12.symm ▸ hp12_2⟩, hp12_34⟩
          have hinj21 : IsPartialInj (relComp P₂ P₁) :=
            isPartialInj_relComp hP₂o.props.1 hP₁o.props.1
          exact hyp12 (hinj21.2 y p₁₂ p₃₄ hy34_comp hp12_comp)
        obtain ⟨P₁', P₂', hP₁', hP₂', hP₁'dom, hP₁'rng, hP₂'dom, hP₂'rng, hEq2⟩ :=
          exists_linePerspectivity_change_mid_left hPS hDes hL₁ hN hL₃ hΛ' hdisjQ
            hQ₁ hQ₂o hQ₁dom hQ₁rng hQ₂dom hQ₂rng ⟨p₃₄, refl_right y p₃₄, hp34_3⟩
            ⟨y, ⟨hy1, refl_left y p₂₃⟩, refl_left y p₃₄⟩ hL₁Λ' hΛ'L₃ ho₂'Λ'
        have hinter' : (Prod.snd '' P₁' ∩ Prod.snd '' P₂' ∩ Prod.snd '' P₃).Nonempty :=
          ⟨p₃₄, ⟨hP₁'rng.symm ▸ refl_right y p₃₄, hP₂'rng.symm ▸ hp34_3⟩, hp34_4⟩
        obtain ⟨R, R', hR, hR', hRdom, hRmid, hR'rng, hEq3⟩ :=
          comp_three_eq_comp_two_of_concurrent hPS hDes hP₁' hP₂' hP₃
            (hP₁'rng.trans hP₂'dom.symm) (hP₂'rng.trans rfl) (Or.inr hinter')
        refine ⟨R, R', hR, hR', hRdom.trans hP₁'dom, hRmid, hR'rng, ?_⟩
        rw [hEqQ, hEq2, hEq3]
    · push Not at h4
      have hmk1 : #L₁ = 3 := le_antisymm (cardinal_le_nat_of_lt_succ h4) (hPS.isLong_three L₁ hL₁)
      obtain ⟨hdom21, hrng21⟩ := relComp_dom_rng_of_eq h12
      obtain ⟨hdom321, hrng321⟩ := relComp_dom_rng_of_eq (hrng21.trans h23)
      have hF_inj : IsPartialInj (relComp P₃ (relComp P₂ P₁)) := by
        obtain ⟨o₁, h1⟩ := isLinePerspectivity_iff_exists.mp hP₁
        obtain ⟨o₃, h3⟩ := isLinePerspectivity_iff_exists.mp hP₃
        exact isPartialInj_relComp h3.props.1 (isPartialInj_relComp hP₂o.props.1 h1.props.1)
      exact comp_two_linePerspectivity_of_mk_eq_three hPS hL₁ hL₄ h14
        hF_inj (hdom321.trans hdom21) hrng321 hmk1

/-- Lemma 23.4.6. If `P₁, P₂, P₃` are composable line perspectivities in a Desarguesian projective
space with `dom[P₁] ≠ rng[P₃]`, then `P₃ P₂ P₁ = R' R` for some line perspectivities `R, R'`. -/
theorem comp_three_eq_comp_two_of_dom_ne_rng (hPS : IsProjectiveSpace X)
    (hDes : IsDesarguesian X) {P₁ P₂ P₃ : Set (X × X)}
    (hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂) (hP₃ : IsLinePerspectivity P₃)
    (h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)
    (h14 : Prod.fst '' P₁ ≠ Prod.snd '' P₃) :
    ∃ R R' : Set (X × X), IsLinePerspectivity R ∧ IsLinePerspectivity R' ∧
      Prod.fst '' R = Prod.fst '' P₁ ∧ Prod.snd '' R = Prod.fst '' R' ∧
      Prod.snd '' R' = Prod.snd '' P₃ ∧
      relComp P₃ (relComp P₂ P₁) = relComp R' R := by
  by_cases hconc : (Prod.fst '' P₁ ∩ Prod.fst '' P₂ ∩ Prod.fst '' P₃).Nonempty ∨
      (Prod.snd '' P₁ ∩ Prod.snd '' P₂ ∩ Prod.snd '' P₃).Nonempty
  · exact comp_three_eq_comp_two_of_concurrent hPS hDes hP₁ hP₂ hP₃ h12 h23 hconc
  · push Not at hconc
    have hdisj123 : Prod.fst '' P₁ ∩ Prod.fst '' P₂ ∩ Prod.fst '' P₃ = ∅ := hconc.1
    have hdisj234 : Prod.fst '' P₂ ∩ Prod.fst '' P₃ ∩ Prod.snd '' P₃ = ∅ := by
      rw [← h12, ← h23]
      exact hconc.2
    obtain ⟨p₁₂, hp12_1, hp12_2⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hP₁
    have hp12_2' : p₁₂ ∈ Prod.fst '' P₂ := h12 ▸ hp12_2
    obtain ⟨p₃₄, hp34_3, hp34_4⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hP₃
    by_cases hp34_not1 : p₃₄ ∉ Prod.fst '' P₁
    · exact comp_three_eq_comp_two_of_not_mem hPS hDes hP₁ hP₂ hP₃ h12 h23 h14
        hdisj123 hdisj234 hp12_1 hp12_2' hp34_3 hp34_4 hp34_not1
    · push Not at hp34_not1
      have hp12_not4 : p₁₂ ∉ Prod.snd '' P₃ := by
        intro hp12_4
        have hne : p₁₂ ≠ p₃₄ := fun h =>
          not_mem_of_inter_eq_empty hdisj123 ⟨hp12_1, hp12_2'⟩ (h ▸ hp34_3)
        exact h14 (hP₁.2.1.eq_of_mem_two hP₃.2.2 hp12_1 hp34_not1 hp12_4 hp34_4 hne)
      have h12' : Prod.snd '' relInv P₃ = Prod.fst '' relInv P₂ :=
        (relInv_snd_image P₃).trans (h23.symm.trans (relInv_fst_image P₂).symm)
      have h23' : Prod.snd '' relInv P₂ = Prod.fst '' relInv P₁ :=
        (relInv_snd_image P₂).trans (h12.symm.trans (relInv_fst_image P₁).symm)
      have h14' : Prod.fst '' relInv P₃ ≠ Prod.snd '' relInv P₁ := by
        rw [relInv_fst_image, relInv_snd_image]; exact h14.symm
      have hdisj123' :
        Prod.fst '' relInv P₃ ∩ Prod.fst '' relInv P₂ ∩ Prod.fst '' relInv P₁ = ∅ := by
        rw [relInv_fst_image, relInv_fst_image, relInv_fst_image, h23, h12]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h4, h3⟩, h2⟩
        exact not_mem_of_inter_eq_empty hdisj234 ⟨h2, h3⟩ h4
      have hdisj234' :
        Prod.fst '' relInv P₂ ∩ Prod.fst '' relInv P₁ ∩ Prod.snd '' relInv P₁ = ∅ := by
        rw [relInv_fst_image, relInv_fst_image, relInv_snd_image, h23, h12]
        ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h3, h2⟩, h1⟩
        exact not_mem_of_inter_eq_empty hdisj123 ⟨h1, h2⟩ h3
      obtain ⟨S, S', hS, hS', hSdom, hSmid, hS'rng, hEq⟩ :=
        comp_three_eq_comp_two_of_not_mem hPS hDes hP₃.relInv hP₂.relInv hP₁.relInv
          h12' h23' h14' hdisj123' hdisj234'
          ((relInv_fst_image P₃).symm ▸ hp34_4)
          ((relInv_fst_image P₂).symm ▸ (h23.symm ▸ hp34_3))
          ((relInv_fst_image P₁).symm ▸ hp12_2)
          ((relInv_snd_image P₁).symm ▸ hp12_1)
          (by rw [relInv_fst_image]; exact hp12_not4)
      refine ⟨relInv S', relInv S, hS'.relInv, hS.relInv,
        (relInv_fst_image S').trans (hS'rng.trans (relInv_snd_image P₁)),
        (relInv_snd_image S').trans (hSmid.symm.trans (relInv_fst_image S).symm),
        (relInv_snd_image S).trans (hSdom.trans (relInv_fst_image P₃)), ?_⟩
      have hinv_inv : ∀ Q : Set (X × X), relInv (relInv Q) = Q := fun Q => by ext ⟨a, b⟩; rfl
      have h := congrArg relInv hEq
      rw [relInv_relComp, relInv_relComp, relInv_relComp, hinv_inv, hinv_inv, hinv_inv,
        relComp_assoc] at h
      exact h

/-- A composable chain of line perspectivities `[P₁, ..., Pₙ]` with composition `Pₙ ⋯ P₁`. -/
private def IsPerspChain : List (Set (X × X)) → Set (X × X) → Prop
  | [], _ => False
  | [P], F => IsLinePerspectivity P ∧ F = P
  | P :: Q :: rest, F =>
      IsLinePerspectivity P ∧ Prod.snd '' P = Prod.fst '' Q ∧
      ∃ G : Set (X × X), IsPerspChain (Q :: rest) G ∧ F = relComp G P

private lemma IsPerspChain.dom_rng {l : List (Set (X × X))} {F : Set (X × X)}
    (h : IsPerspChain l F) :
    ∃ (P_first P_last : Set (X × X)),
      l.head? = some P_first ∧ l.getLast? = some P_last ∧
      Prod.fst '' F = Prod.fst '' P_first ∧ Prod.snd '' F = Prod.snd '' P_last := by
  induction l generalizing F with
  | nil => exact False.elim h
  | cons P rest ih =>
    cases rest with
    | nil =>
      rcases h with ⟨_, rfl⟩
      exact ⟨F, F, rfl, rfl, rfl, rfl⟩
    | cons Q rest' =>
      rcases h with ⟨_, hPQ, G, hG, rfl⟩
      obtain ⟨P_first, P_last, hhead, hlast, hGdom, hGrng⟩ := ih hG
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq (hPQ.trans hGdom.symm)
      refine ⟨P, P_last, rfl, ?_, hdom, hrng.trans hGrng⟩
      simpa using hlast

private lemma IsPerspChain.append {l₁ l₂ : List (Set (X × X))} {F₁ F₂ : Set (X × X)}
    (h₁ : IsPerspChain l₁ F₁) (h₂ : IsPerspChain l₂ F₂)
    (hmid : Prod.snd '' F₁ = Prod.fst '' F₂) :
    IsPerspChain (l₁ ++ l₂) (relComp F₂ F₁) := by
  induction l₁ generalizing F₁ with
  | nil => exact False.elim h₁
  | cons P rest ih =>
    cases rest with
    | nil =>
      rcases h₁ with ⟨hP, rfl⟩
      cases l₂ with
      | nil => exact False.elim h₂
      | cons Q rest₂ =>
        obtain ⟨P_first, _, hhead, _, hF₂dom, _⟩ := h₂.dom_rng
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact ⟨hP, hmid.trans hF₂dom, F₂, h₂, rfl⟩
    | cons Q rest' =>
      rcases h₁ with ⟨hP, hPQ, G, hG, rfl⟩
      obtain ⟨P_first, _, hhead, _, hGdom, _⟩ := hG.dom_rng
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨_, hrng⟩ := relComp_dom_rng_of_eq (hPQ.trans hGdom.symm)
      have hG_mid : Prod.snd '' G = Prod.fst '' F₂ := hrng.symm.trans hmid
      exact ⟨hP, hPQ, relComp F₂ G, ih hG hG_mid, (relComp_assoc F₂ G P).symm⟩

private lemma inLineProjMonoid_subset_lines {F : Set (X × X)} (hF : InLineProjMonoid F) :
    F = idRel Set.univ ∨
      ∃ L₁ L₂ : Set X, IsLine L₁ ∧ IsLine L₂ ∧ Prod.fst '' F ⊆ L₁ ∧ Prod.snd '' F ⊆ L₂ := by
  induction hF with
  | id => exact Or.inl rfl
  | of_linePersp hP =>
    exact Or.inr ⟨Prod.fst '' _, Prod.snd '' _, hP.2.1, hP.2.2, Set.Subset.rfl, Set.Subset.rfl⟩
  | comp _ _ ihF ihG =>
    rcases ihF with rfl | ⟨L₁, L₂, hL₁, hL₂, hF1, hF2⟩
    · rcases ihG with rfl | ⟨M₁, M₂, hM₁, hM₂, hG1, hG2⟩
      · exact Or.inl (relComp_idRel_left (by simp [idRel]))
      · refine Or.inr ⟨M₁, M₂, hM₁, hM₂, ?_, ?_⟩
        · rw [relComp_idRel_left (Set.subset_univ _)]; exact hG1
        · rw [relComp_idRel_left (Set.subset_univ _)]; exact hG2
    · rcases ihG with rfl | ⟨M₁, M₂, hM₁, hM₂, hG1, hG2⟩
      · refine Or.inr ⟨L₁, L₂, hL₁, hL₂, ?_, ?_⟩
        · rw [relComp_idRel_right (Set.subset_univ _)]; exact hF1
        · rw [relComp_idRel_right (Set.subset_univ _)]; exact hF2
      · refine Or.inr ⟨M₁, L₂, hM₁, hL₂, ?_, ?_⟩
        · intro x hx
          rcases hx with ⟨⟨x', z⟩, ⟨y, hxy, _⟩, rfl⟩
          exact hG1 ⟨(x', y), hxy, rfl⟩
        · intro z hz
          rcases hz with ⟨⟨x, z'⟩, ⟨y, _, hyz⟩, rfl⟩
          exact hF2 ⟨(y, z'), hyz, rfl⟩

private lemma isPerspChain_of_isLineProjectivity (hPS : IsProjectiveSpace X)
    {F : Set (X × X)} (hF : IsLineProjectivity F) :
    ∃ l : List (Set (X × X)), IsPerspChain l F := by
  have hmain : ∀ {G : Set (X × X)}, InLineProjMonoid G →
      G = idRel Set.univ ∨ (IsLine (Prod.fst '' G) → ∃ l : List (Set (X × X)),
      IsPerspChain l G) := by
    intro G hG
    induction hG with
    | id => exact Or.inl rfl
    | of_linePersp hP =>
      exact Or.inr (fun _ => ⟨[_], hP, rfl⟩)
    | @comp A B hA hB ihA ihB =>
      rcases ihA with rfl | hA'
      · rcases ihB with rfl | hB'
        · exact Or.inl (relComp_idRel_left (Set.subset_univ _))
        · refine Or.inr (fun hL => ?_)
          rw [relComp_idRel_left (Set.subset_univ _)] at hL ⊢
          exact hB' hL
      · rcases ihB with rfl | hB'
        · refine Or.inr (fun hL => ?_)
          rw [relComp_idRel_right (Set.subset_univ _)] at hL ⊢
          exact hA' hL
        · refine Or.inr (fun hL => ?_)
          have hBsub := inLineProjMonoid_subset_lines hB
          rcases hBsub with rfl | ⟨M₁, M₂, hM₁, hM₂, hB1, hB2⟩
          · rw [relComp_idRel_right (Set.subset_univ _)] at hL ⊢
            exact hA' hL
          · have hsub1 : Prod.fst '' relComp A B ⊆ Prod.fst '' B := by
              rintro _ ⟨⟨x, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x, y), hxy, rfl⟩
            have hEq1 : Prod.fst '' relComp A B = M₁ := by
              obtain ⟨u, hu, v, hv, huv⟩ := hL.exists_two_ne
              exact hL.eq_of_mem_two hM₁ hu hv (hB1 (hsub1 hu)) (hB1 (hsub1 hv)) huv
            have hBdom : Prod.fst '' B = M₁ :=
              Set.Subset.antisymm hB1 (hEq1 ▸ hsub1)
            obtain ⟨lB, hlB⟩ := hB' (hBdom.symm ▸ hM₁)
            obtain ⟨_, P_last, _, hlast, _, hBrng⟩ := hlB.dom_rng
            have hBrng_line : IsLine (Prod.snd '' B) := by
              have hP_last : ∀ {l : List (Set (X × X))} {G : Set (X × X)},
                  IsPerspChain l G → l.getLast? = some P_last → IsLinePerspectivity P_last := by
                intro l
                induction l with
                | nil => intro _ h; exact False.elim h
                | cons P rest ih =>
                  intro G hch hl
                  cases rest with
                  | nil =>
                    simp only [List.getLast?_singleton, Option.some.injEq] at hl
                    subst hl
                    exact hch.1
                  | cons Q rest' =>
                    rcases hch with ⟨_, _, G', hG', rfl⟩
                    exact ih hG' (by simpa using hl)
              rw [hBrng]; exact (hP_last hlB hlast).2.2
            have hAsub := inLineProjMonoid_subset_lines hA
            rcases hAsub with rfl | ⟨L₁, L₂, hL₁, hL₂, hA1, hA2⟩
            · rw [relComp_idRel_left (Set.subset_univ _)]
              exact ⟨lB, hlB⟩
            · have hsub2 : Prod.snd '' B ⊆ Prod.fst '' A := by
                intro y hy
                rcases hy with ⟨⟨x, y'⟩, hxy, rfl⟩
                have hx : x ∈ Prod.fst '' relComp A B := by
                  rw [hEq1, ← hBdom]; exact ⟨(x, y'), hxy, rfl⟩
                rcases hx with ⟨⟨x', z⟩, ⟨y'', hxy'', hy''z⟩, hx'⟩
                dsimp only at hx'; rw [hx'] at hxy''
                have hB_inj : IsPartialFun B := by
                  have hfun : ∀ {l : List (Set (X × X))} {G : Set (X × X)},
                      IsPerspChain l G → IsPartialFun G := by
                    intro l
                    induction l with
                    | nil => intro _ h; exact False.elim h
                    | cons P rest ih =>
                      intro G hch
                      cases rest with
                      | nil =>
                        rcases hch with ⟨hP, rfl⟩
                        obtain ⟨_, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
                        exact hPo.1.1
                      | cons Q rest' =>
                        rcases hch with ⟨hP, _, G', hG', rfl⟩
                        obtain ⟨_, hPo⟩ := isLinePerspectivity_iff_exists.mp hP
                        intro x y₁ y₂ ⟨u₁, h1, h2⟩ ⟨u₂, h3, h4⟩
                        have hu : u₁ = u₂ := hPo.1.1 x u₁ u₂ h1 h3
                        subst hu
                        exact ih hG' _ y₁ y₂ h2 h4
                  exact hfun hlB
                have hyy : y' = y'' := hB_inj x y' y'' hxy hxy''
                exact ⟨(y', z), hyy ▸ hy''z, rfl⟩
              have hEq2 : Prod.snd '' B = L₁ := by
                obtain ⟨u, hu, v, hv, huv⟩ := hBrng_line.exists_two_ne
                exact hBrng_line.eq_of_mem_two hL₁ hu hv (hA1 (hsub2 hu)) (hA1 (hsub2 hv)) huv
              have hAdom : Prod.fst '' A = L₁ := Set.Subset.antisymm hA1 (hEq2 ▸ hsub2)
              obtain ⟨lA, hlA⟩ := hA' (hAdom.symm ▸ hL₁)
              exact ⟨lB ++ lA, hlB.append hlA (hEq2.trans hAdom.symm)⟩
  rcases hmain hF.2.2.2 with hEq | hchain
  · exfalso
    have hfst : Prod.fst '' idRel (Set.univ : Set X) = Set.univ := by
      ext x; simp [idRel]
    have hLuniv : IsLine (Set.univ : Set X) := by
      have h := hF.2.1; rw [hEq, hfst] at h; exact h
    have h32 : (3 : Cardinal.{u}) ≤ 2 := by
      calc
        (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
        _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLuniv).2
    exact absurd h32 (by norm_num)
  · exact hchain hF.2.1

/-- Helper for Theorem 23.4.7: any 4-step chain of
line perspectivities reduces to a 3-step chain. -/
private lemma comp_four_eq_comp_three (hPS : IsProjectiveSpace X) (hDes : IsDesarguesian X)
    {P₁ P₂ P₃ P₄ : Set (X × X)}
    (hP₁ : IsLinePerspectivity P₁) (hP₂ : IsLinePerspectivity P₂)
    (hP₃ : IsLinePerspectivity P₃) (hP₄ : IsLinePerspectivity P₄)
    (h12 : Prod.snd '' P₁ = Prod.fst '' P₂) (h23 : Prod.snd '' P₂ = Prod.fst '' P₃)
    (h34 : Prod.snd '' P₃ = Prod.fst '' P₄) :
    ∃ R₁ R₂ R₃ : Set (X × X),
      IsLinePerspectivity R₁ ∧ IsLinePerspectivity R₂ ∧ IsLinePerspectivity R₃ ∧
      Prod.fst '' R₁ = Prod.fst '' P₁ ∧ Prod.snd '' R₁ = Prod.fst '' R₂ ∧
      Prod.snd '' R₂ = Prod.fst '' R₃ ∧ Prod.snd '' R₃ = Prod.snd '' P₄ ∧
      relComp P₄ (relComp P₃ (relComp P₂ P₁)) = relComp R₃ (relComp R₂ R₁) := by
  by_cases h03 : Prod.fst '' P₁ ≠ Prod.snd '' P₃
  · obtain ⟨R₁, R₂, hR₁, hR₂, hR₁dom, hR₁₂, hR₂rng, hEq⟩ :=
      comp_three_eq_comp_two_of_dom_ne_rng hPS hDes hP₁ hP₂ hP₃ h12 h23 h03
    exact ⟨R₁, R₂, P₄, hR₁, hR₂, hP₄, hR₁dom, hR₁₂, hR₂rng.trans h34, rfl,
      by rw [hEq]⟩
  · by_cases h14 : Prod.fst '' P₂ ≠ Prod.snd '' P₄
    · obtain ⟨R₂, R₃, hR₂, hR₃, hR₂dom, hR₂₃, hR₃rng, hEq⟩ :=
        comp_three_eq_comp_two_of_dom_ne_rng hPS hDes hP₂ hP₃ hP₄ h23 h34 h14
      refine ⟨P₁, R₂, R₃, hP₁, hR₂, hR₃, rfl, h12.trans hR₂dom.symm, hR₂₃, hR₃rng, ?_⟩
      rw [← relComp_assoc P₃ P₂ P₁, ← relComp_assoc P₄ (relComp P₃ P₂) P₁, hEq, relComp_assoc]
    · push Not at h03 h14
      set L₀ := Prod.fst '' P₁
      set L₁ := Prod.fst '' P₂
      by_cases h01 : L₀ = L₁
      · have hP₁id : P₁ = idRel L₀ := hP₁.eq_idRel_of_dom_eq_rng (h01.trans h12.symm)
        refine ⟨P₂, P₃, P₄, hP₂, hP₃, hP₄, h01.symm, h23, h34, rfl, ?_⟩
        rw [hP₁id, relComp_idRel_right (by rw [h01])]
      · -- `L₀ = L₃`, `L₁ = L₄`, `L₀ ≠ L₁`.
        have hL₀ : IsLine L₀ := hP₁.2.1
        have hL₁ : IsLine L₁ := hP₂.2.1
        obtain ⟨p, hp0, hp1⟩ := inter_nonempty_of_isLinePerspectivity hPS.isProjective hP₁
        have hp1' : p ∈ L₁ := h12 ▸ hp1
        have hconc : Concurrent L₀ L₁ :=
          Concurrent.of_inter_nonempty_ne hL₀ hL₁ h01 ⟨p, hp0, hp1'⟩
        have hPlane : IsPlane (flatHull (L₀ ∪ L₁)) := hconc.isPlane_flatHull_union
        obtain ⟨o₁, hP₁o⟩ := isLinePerspectivity_iff_exists.mp hP₁
        have ho₁0 : o₁ ∉ L₀ := fun h => hP₁o.props.2.2.2.1 (Or.inl h)
        have ho₁1 : o₁ ∉ L₁ := fun h => hP₁o.props.2.2.2.1 (Or.inr (h12.symm ▸ h))
        have ho₁P : o₁ ∈ flatHull (L₀ ∪ L₁) := by
          have h := hP₁o.props.2.2.2.2.2 (h12.symm ▸ h01)
          rwa [h12] at h
        have ho₁p : o₁ ≠ p := fun h => ho₁0 (h ▸ hp0)
        set Λ := line p o₁
        have hΛ : IsLine Λ := ⟨p, o₁, ho₁p.symm, rfl⟩
        have hL₀Λ : L₀ ≠ Λ := fun h => ho₁0 (h ▸ refl_right p o₁)
        have hL₁Λ : L₁ ≠ Λ := fun h => ho₁1 (h ▸ refl_right p o₁)
        have hΛP : Λ ⊆ flatHull (L₀ ∪ L₁) :=
          hPlane.1 p (subset_flatHull _ (Or.inl hp0)) o₁ ho₁P
        have hPlaneΛ : flatHull (L₀ ∪ Λ) = flatHull (L₀ ∪ L₁) := by
          have hconc' : Concurrent L₀ Λ :=
            Concurrent.of_inter_nonempty_ne hL₀ hΛ hL₀Λ ⟨p, hp0, refl_left p o₁⟩
          have hP' := hconc'.isPlane_flatHull_union
          exact hPS.isRanked _ _ hP'.1 hPlane.1
            (flatHull_minimal hPlane.1
              (Set.union_subset (Set.subset_union_left.trans (subset_flatHull _)) hΛP))
            (hP'.2.trans hPlane.2.symm) (by rw [hP'.2]; exact Cardinal.natCast_lt_aleph0)
        obtain ⟨a, ha1, hap⟩ := hL₁.exists_ne p
        have ha0 : a ∉ L₀ := fun h => h01 (hL₀.eq_of_mem_two hL₁ hp0 h hp1' ha1 hap.symm)
        have haΛ : a ∉ Λ :=
          fun h => hL₁Λ (hL₁.eq_of_mem_two hΛ hp1' ha1 (refl_left p o₁) h hap.symm)
        have haP : a ∈ flatHull (L₀ ∪ Λ) := hPlaneΛ.symm ▸ subset_flatHull _ (Or.inr ha1)
        have hL₁_ne_univ : L₁ ≠ Set.univ := by
          intro hEq
          have h32 : (3 : Cardinal.{u}) ≤ 2 := by
            calc
              (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
              _ = rank L₁ := by rw [hEq]
              _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L₁).mp hL₁).2
          exact absurd h32 (by norm_num)
        have hid₁ : IsLinePerspectivity (idRel L₁) := by
          have hfst : Prod.fst '' idRel L₁ = L₁ := by
            ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
            exact ⟨fun ⟨_, _, ⟨hx, _⟩, h⟩ => h ▸ hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩
          have hsnd : Prod.snd '' idRel L₁ = L₁ := by
            ext y; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
            exact ⟨fun ⟨_, _, ⟨hx, h1⟩, h2⟩ => h2 ▸ h1 ▸ hx, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩
          exact ⟨idRel_isCentralProj (isFlat_of_isLine hL₁) hL₁_ne_univ,
            hfst.symm ▸ hL₁, hsnd.symm ▸ hL₁⟩
        have hfst_id : Prod.fst '' idRel L₁ = L₁ := by
          ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
          exact ⟨fun ⟨_, _, ⟨hx, _⟩, h⟩ => h ▸ hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩
        have hsnd_id : Prod.snd '' idRel L₁ = L₁ := by
          ext y; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
          exact ⟨fun ⟨_, _, ⟨hx, h1⟩, h2⟩ => h2 ▸ h1 ▸ hx, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩
        obtain ⟨R, R', hR, hR', hRdom, hRrng, hR'dom, hR'rng, hEqP₁⟩ :=
          exists_linePerspectivity_comp_eq_of_concurrent hPS hDes hL₀ hL₁ hL₁ hΛ
            ⟨p, ⟨⟨hp0, hp1'⟩, hp1'⟩, refl_left p o₁⟩ h01 hL₁Λ hP₁ hid₁
            rfl h12 hfst_id hsnd_id ha0 haΛ (fun _ => haP)
        rw [relComp_idRel_left (by rw [h12])] at hEqP₁
        obtain ⟨T₁, T₂, hT₁, hT₂, hT₁dom, hT₁₂, hT₂rng, hEqT⟩ :=
          comp_three_eq_comp_two_of_dom_ne_rng hPS hDes hR' hP₂ hP₃
            hR'rng h23 (by rw [hR'dom, ← h03]; exact hL₀Λ.symm)
        obtain ⟨S, S', hS, hS', hSdom, hSmid, hS'rng, hEqS⟩ :=
          comp_three_eq_comp_two_of_dom_ne_rng hPS hDes hT₁ hT₂ hP₄
            hT₁₂ (hT₂rng.trans h34) (by rw [hT₁dom, hR'dom, ← h14]; exact hL₁Λ.symm)
        refine ⟨R, S, S', hR.isLinePerspectivity, hS, hS',
          hRdom, hRrng.trans (hSdom.trans (hT₁dom.trans hR'dom)).symm, hSmid, hS'rng, ?_⟩
        calc
          relComp P₄ (relComp P₃ (relComp P₂ P₁))
              = relComp P₄ (relComp P₃ (relComp P₂ (relComp R' R))) := by rw [hEqP₁]
          _ = relComp (relComp P₄ (relComp P₃ (relComp P₂ R'))) R := by
            simp only [relComp_assoc]
          _ = relComp (relComp P₄ (relComp T₂ T₁)) R := by rw [hEqT]
          _ = relComp (relComp S' S) R := by rw [hEqS]
          _ = relComp S' (relComp S R) := relComp_assoc S' S R

/-- Theorem 23.4.7 (Hessenberg, 1905). Every line projectivity `P` in a Desarguesian projective
space is the composition of at most three (and hence three) line perspectivities; if
`dom[P] ≠ rng[P]`, then `P` is the composition of two line perspectivities. -/
theorem hessenberg_lineProjectivity (hPS : IsProjectiveSpace X) (hDes : IsDesarguesian X)
    {P : Set (X × X)} (hP : IsLineProjectivity P) :
    (∃ P₁ P₂ P₃ : Set (X × X),
      IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧ IsLinePerspectivity P₃ ∧
      Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧
      Prod.snd '' P₂ = Prod.fst '' P₃ ∧ Prod.snd '' P₃ = Prod.snd '' P ∧
      P = relComp P₃ (relComp P₂ P₁)) ∧
    (Prod.fst '' P ≠ Prod.snd '' P →
      ∃ P₁ P₂ : Set (X × X),
        IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧
        Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧
        Prod.snd '' P₂ = Prod.snd '' P ∧
        P = relComp P₂ P₁) := by
  have hreduce : ∀ (n : ℕ) (l : List (Set (X × X))) (F : Set (X × X)),
      l.length = n → IsPerspChain l F →
      ∃ l' : List (Set (X × X)), l'.length ≤ 3 ∧ IsPerspChain l' F := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l F hlen hch
      by_cases hle : n ≤ 3
      · exact ⟨l, hlen ▸ hle, hch⟩
      · rcases l with _ | ⟨P₁, _ | ⟨P₂, _ | ⟨P₃, _ | ⟨P₄, rest⟩⟩⟩⟩
        · exact False.elim hch
        · simp at hlen; omega
        · simp at hlen; omega
        · simp at hlen; omega
        · rcases hch with ⟨hP₁, h12, G₂, ⟨hP₂, h23, G₃, ⟨hP₃, h34, G₄, hG₄, rfl⟩, rfl⟩, rfl⟩
          cases rest with
          | nil =>
            rcases hG₄ with ⟨hP₄, rfl⟩
            obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, _, hR12, hR23, _, hEq⟩ :=
              comp_four_eq_comp_three hPS hDes hP₁ hP₂ hP₃ hP₄ h12 h23 h34
            exact ⟨[R₁, R₂, R₃], by simp, hR₁, hR12, relComp R₃ R₂,
              ⟨hR₂, hR23, R₃, ⟨hR₃, rfl⟩, rfl⟩, by simp only [relComp_assoc]; exact hEq⟩
          | cons P₅ rest' =>
            rcases hG₄ with ⟨hP₄, h45, G₅, hG₅, rfl⟩
            obtain ⟨R₁, R₂, R₃, hR₁, hR₂, hR₃, _, hR12, hR23, hR₃rng, hEq⟩ :=
              comp_four_eq_comp_three hPS hDes hP₁ hP₂ hP₃ hP₄ h12 h23 h34
            have hch' : IsPerspChain (R₁ :: R₂ :: R₃ :: P₅ :: rest')
                (relComp (relComp (relComp (relComp G₅ P₄) P₃) P₂) P₁) := by
              refine ⟨hR₁, hR12, relComp G₅ (relComp R₃ R₂),
                ⟨hR₂, hR23, relComp G₅ R₃, ⟨hR₃, hR₃rng.trans h45, G₅, hG₅, rfl⟩,
                  (relComp_assoc G₅ R₃ R₂).symm⟩, ?_⟩
              calc
                relComp (relComp (relComp (relComp G₅ P₄) P₃) P₂) P₁
                    = relComp G₅ (relComp P₄ (relComp P₃ (relComp P₂ P₁))) := by
                      simp only [relComp_assoc]
                _ = relComp G₅ (relComp R₃ (relComp R₂ R₁)) := by rw [hEq]
                _ = relComp (relComp G₅ (relComp R₃ R₂)) R₁ := by simp only [relComp_assoc]
            have hlen' : (R₁ :: R₂ :: R₃ :: P₅ :: rest').length < n := by
              simp only [List.length_cons] at hlen ⊢; omega
            exact ih _ hlen' _ _ rfl hch'
  obtain ⟨l, hl⟩ := isPerspChain_of_isLineProjectivity hPS hP
  obtain ⟨l', hle3, hl'⟩ := hreduce l.length l P rfl hl
  have hmk_id : ∀ {L : Set X}, IsLine L →
      IsLinePerspectivity (idRel L) ∧ Prod.fst '' idRel L = L ∧ Prod.snd '' idRel L = L := by
    intro L hL
    have hfst : Prod.fst '' idRel L = L := by
      ext x; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨hx, _⟩, h⟩ => h ▸ hx, fun hx => ⟨x, x, ⟨hx, rfl⟩, rfl⟩⟩
    have hsnd : Prod.snd '' idRel L = L := by
      ext y; simp only [Set.mem_image, idRel, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨_, _, ⟨hx, h1⟩, h2⟩ => h2 ▸ h1 ▸ hx, fun hy => ⟨y, y, ⟨hy, rfl⟩, rfl⟩⟩
    have hne : L ≠ Set.univ := by
      intro hEq
      have h32 : (3 : Cardinal.{u}) ≤ 2 := by
        calc
          (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
          _ = rank L := by rw [hEq]
          _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
      exact absurd h32 (by norm_num)
    exact ⟨⟨idRel_isCentralProj (isFlat_of_isLine hL) hne, hfst.symm ▸ hL, hsnd.symm ▸ hL⟩,
      hfst, hsnd⟩
  have hthree : ∃ P₁ P₂ P₃ : Set (X × X),
      IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧ IsLinePerspectivity P₃ ∧
      Prod.fst '' P₁ = Prod.fst '' P ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧
      Prod.snd '' P₂ = Prod.fst '' P₃ ∧ Prod.snd '' P₃ = Prod.snd '' P ∧
      P = relComp P₃ (relComp P₂ P₁) := by
    rcases l' with _ | ⟨P₁, _ | ⟨P₂, _ | ⟨P₃, rest⟩⟩⟩
    · exact False.elim hl'
    · rcases hl' with ⟨hP₁, rfl⟩
      obtain ⟨hid, hfst, hsnd⟩ := hmk_id hP₁.2.2
      refine ⟨P, idRel (Prod.snd '' P), idRel (Prod.snd '' P), hP₁, hid, hid,
        rfl, hfst.symm, hsnd.trans hfst.symm, hsnd, ?_⟩
      rw [relComp_idRel_left Set.Subset.rfl, relComp_idRel_left Set.Subset.rfl]
    · rcases hl' with ⟨hP₁, h12, G₂, ⟨hP₂, rfl⟩, rfl⟩
      obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq h12
      obtain ⟨hid, hfst, hsnd⟩ := hmk_id hP₂.2.2
      refine ⟨P₁, G₂, idRel (Prod.snd '' G₂), hP₁, hP₂, hid,
        hdom.symm, h12, hfst.symm, hsnd.trans hrng.symm, ?_⟩
      rw [relComp_idRel_left (by rw [hrng])]
    · cases rest with
      | nil =>
        rcases hl' with ⟨hP₁, h12, G₂, ⟨hP₂, h23, G₃, ⟨hP₃, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨hdom32, hrng32⟩ := relComp_dom_rng_of_eq h23
        obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq (h12.trans hdom32.symm)
        exact ⟨P₁, P₂, G₃, hP₁, hP₂, hP₃, hdom.symm, h12, h23, (hrng.trans hrng32).symm,
          relComp_assoc G₃ P₂ P₁⟩
      | cons _ _ => simp only [List.length_cons] at hle3; omega
  refine ⟨hthree, fun hne => ?_⟩
  rcases hthree with ⟨P₁, P₂, P₃, hP₁, hP₂, hP₃, hdom, h12, h23, hrng, hEq⟩
  obtain ⟨R, R', hR, hR', hRdom, hRmid, hR'rng, hEq2⟩ :=
    comp_three_eq_comp_two_of_dom_ne_rng hPS hDes hP₁ hP₂ hP₃ h12 h23
    (by rw [hdom, hrng]; exact hne)
  exact ⟨R, R', hR, hR', hRdom.trans hdom, hRmid, hR'rng.trans hrng, hEq.trans hEq2⟩

end Liner
