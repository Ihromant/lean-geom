import LeanGeom.Liner.Automorphisms.Shear

/-!
# Hypersymmetric Liners (Chapter 12, §12.9)

Formalizes §12.9:
- `IsHypersymmetric` (Def 12.9.1)
- `paraFourth`, `paraFourth_spec`, `paraFourth_unique`
- `LinerEquiv.map_paraFourth` (Lem 12.9.3)
- `IsHyperfixed.eq_of_swap_triangle` (Lem 12.9.4)
- `IsParallelogram.eq_of_shared_side_and_diag_inter` (Lem 12.9.5)
- `isShearLiner_of_isHypersymmetric_of_isPlayfair_plane` (Thm 12.9.2)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 12.9.1: A liner `X` is hypersymmetric if for every triangle `a, b, c` in `X`
there exists a hyperfixed involutive automorphism `A` of `X` such that
`A a = c`, `A b = b`, and `A c = a`. -/
def IsHypersymmetric (X : Type u) [Liner X] : Prop :=
  ∀ a b c : X, IsTriangle a b c →
    ∃ A : LinerEquiv X X, IsHyperfixed A ∧ Function.Involutive A ∧
      A a = c ∧ A b = b ∧ A c = a

/-- The unique fourth vertex `p` such that `IsParallelogram x y z p` in a Playfair liner
(Theorem 6.7.8). -/
noncomputable def paraFourth (hPlay : IsPlayfair X) {x y z : X} (ht : IsTriangle x y z) : X :=
  Classical.choose ((isPlayfair_iff_unique_parallelogram.mp hPlay).2.2 x y z ht)

theorem paraFourth_spec (hPlay : IsPlayfair X) {x y z : X} (ht : IsTriangle x y z) :
    IsParallelogram x y z (paraFourth hPlay ht) :=
  (Classical.choose_spec ((isPlayfair_iff_unique_parallelogram.mp hPlay).2.2 x y z ht)).1

theorem paraFourth_unique (hPlay : IsPlayfair X) {x y z p : X} (ht : IsTriangle x y z)
    (hp : IsParallelogram x y z p) : p = paraFourth hPlay ht :=
  (Classical.choose_spec ((isPlayfair_iff_unique_parallelogram.mp hPlay).2.2 x y z ht)).2 p hp

/-- Helper: a Playfair plane is 3-long, affine, regular, 3-ranked, and has rank 3. -/
private theorem playfair_plane_props' (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) :
    IsLong X 3 ∧ IsAffine X ∧ IsRegular X ∧ IsKRanked X 3 ∧
      (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := le_of_eq hPlane.symm
  have hcard2 : (2 : Cardinal.{u}) < #X := by
    have hle : rank (Set.univ : Set X) ≤ #X := by
      simpa only [Cardinal.mk_univ] using rank_le_mk (Set.univ : Set X)
    exact lt_of_lt_of_le (by norm_num) (hrk.trans hle)
  have hAffReg3 : IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
    ((playfair_tfae hcard2).out 1 2).mp hPlay
  have hReg : IsRegular X := by
    rw [isRegular_iff_isKRegular_rank_univ, hPlane]
    exact hAffReg3.2.1
  exact ⟨hAffReg3.2.2, hAffReg3.1, hReg, h3rk, hrk⟩

/-- Helper: in a Playfair plane, a subset `H` is a hyperplane iff it is a line. -/
private theorem isHyperplane_iff_isLine_plane (h3rk : IsKRanked X 3)
    (hPlane : IsPlaneLiner X) (H : Set X) : IsHyperplane H Set.univ ↔ IsLine H := by
  have hEx : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3rk
  constructor
  · intro hH
    have hrel1 : relRank H Set.univ = 1 := relRank_eq_one_of_isHyperplane hH
    have hadd : rank (Set.univ : Set X) = rank H + relRank H Set.univ :=
      rank_eq_add_relRank (flatHull_mono (Set.subset_univ H)) (by rw [hPlane]; exact hEx)
    rw [hPlane, hrel1] at hadd
    have hrk2 : rank H = 2 := by
      refine cardinal_add_right_cancel (c := 1) ?_ (Or.inl (by norm_num))
      rw [← hadd]; norm_num
    exact (isLine_iff_isFlat_and_rank_eq_two H).mpr ⟨hH.1, hrk2⟩
  · intro hL
    have h2 : rank H = 2 := ((isLine_iff_isFlat_and_rank_eq_two H).mp hL).2
    have hadd : rank (Set.univ : Set X) = rank H + relRank H Set.univ :=
      rank_eq_add_relRank (flatHull_mono (Set.subset_univ H)) (by rw [hPlane]; exact hEx)
    rw [hPlane, h2] at hadd
    have hrel1 : relRank H Set.univ = 1 := by
      refine cardinal_add_left_cancel (c := 2) ?_ (Or.inl (by norm_num))
      rw [← hadd]; norm_num
    exact isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_of_isLine hL)
      (Set.subset_univ H) (by rw [hPlane]; exact h3rk) hrel1

/-- Helper: `IsTriangle a b c` from `a ≠ b` and `c ∉ line a b`. -/
private theorem isTriangle_of_not_mem_line {a b c : X} (hab : a ≠ b) (hc : c ∉ line a b) :
    IsTriangle a b c := by
  have hP : IsPlane (flatHull (insert c (line a b))) :=
    isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hc
  have heq : flatHull (insert c (line a b)) = flatHull ({a, b, c} : Set X) := by
    rw [← flatHull_pair a b, flatHull_insert_flatHull]
    congr 1; ext x; simp [or_comm, or_left_comm]
  rw [IsTriangle, ← rank_flatHull, ← heq]
  exact hP.2

/-- Lemma 12.9.3: For every triangle `x, y, z` in a Playfair liner `X` and every automorphism
`A` with `A x = z`, `A y = y`, and `A z = x`, we have
`A (paraFourth hPlay ht) = paraFourth hPlay ht`. -/
theorem LinerEquiv.map_paraFourth (hPlay : IsPlayfair X) {x y z : X} (ht : IsTriangle x y z)
    {A : LinerEquiv X X} (hx : A x = z) (hy : A y = y) (hz : A z = x) :
    A (paraFourth hPlay ht) = paraFourth hPlay ht := by
  set p := paraFourth hPlay ht
  have hp : IsParallelogram x y z p := paraFourth_spec hPlay ht
  have h1 : IsParallel (line z y) (line x (A p)) := by
    have h := A.isParallel_image hp.1
    rwa [A.image_line, A.image_line, hx, hy, hz] at h
  have h2 : line z y ≠ line x (A p) := by
    intro heq
    apply hp.2.1
    have h : A '' line x y = A '' line z p := by
      rwa [A.image_line, A.image_line, hx, hy, hz]
    exact Set.image_injective.mpr A.injective h
  have h3 : IsParallel (line y x) (line z (A p)) := by
    have h := A.isParallel_image hp.2.2.1
    rwa [A.image_line, A.image_line, hx, hy, hz] at h
  have h4 : line y x ≠ line z (A p) := by
    intro heq
    apply hp.2.2.2
    have h : A '' line y z = A '' line x p := by
      rwa [A.image_line, A.image_line, hx, hy, hz]
    exact Set.image_injective.mpr A.injective h
  have hp' : IsParallelogram z y x (A p) := ⟨h1, h2, h3, h4⟩
  exact paraFourth_unique hPlay ht hp'.cbad

/-- Lemma 12.9.4: For every triangle `a, b, c` in a Playfair plane `X`, there exists at most
one hyperfixed automorphism `A` of `X` such that `A a = c`, `A b = b`, and `A c = a`. -/
theorem IsHyperfixed.eq_of_swap_triangle (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)
    {a b c : X} (ht : IsTriangle a b c) {A B : LinerEquiv X X}
    (hA : IsHyperfixed A) (hB : IsHyperfixed B)
    (hAa : A a = c) (hAb : A b = b) (hAc : A c = a)
    (hBa : B a = c) (hBb : B b = b) (hBc : B c = a) : A = B := by
  obtain ⟨_, hAff, hReg, h3rk, hrk⟩ := playfair_plane_props' hPlay hPlane
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have hAne1 : A ≠ 1 := fun h => ht.ne_ac (by rw [← hAa, h]; rfl)
  have hBne1 : B ≠ 1 := fun h => ht.ne_ac (by rw [← hBa, h]; rfl)
  have hLA : IsLine (fixSet A) := (isHyperplane_iff_isLine_plane h3rk hPlane _).mp
    (hA.isHyperplane_fixSet_of_isAffine hAff hReg hrk hAne1)
  have hLB : IsLine (fixSet B) := (isHyperplane_iff_isLine_plane h3rk hPlane _).mp
    (hB.isHyperplane_fixSet_of_isAffine hAff hReg hrk hBne1)
  set d := paraFourth hPlay ht
  have hd_para : IsParallelogram a b c d := paraFourth_spec hPlay ht
  have hAd : A d = d := A.map_paraFourth hPlay ht hAa hAb hAc
  have hBd : B d = d := B.map_paraFourth hPlay ht hBa hBb hBc
  have hbd : b ≠ d := hd_para.isTriangle_abd.ne_bc
  have hFixA : fixSet A = line b d := (hLA.line_eq hAb hAd hbd).symm
  have hFixB : fixSet B = line b d := (hLB.line_eq hBb hBd hbd).symm
  have hL_ab : IsLine (line a b) := ⟨a, b, ht.ne_ab, rfl⟩
  have hL_ad : IsLine (line a d) := ⟨a, d, hd_para.isTriangle_abd.ne_ac, rfl⟩
  have hL_cb : IsLine (line c b) := ⟨c, b, ht.ne_bc.symm, rfl⟩
  have hL_cd : IsLine (line c d) := ⟨c, d, hd_para.isTriangle_acd.ne_bc, rfl⟩
  have hL_bd : IsLine (line b d) := ⟨b, d, hbd, rfl⟩
  have hpar_line_meet : ∀ {L M : Set X} {p : X}, IsLine L → IsLine M →
      (∃! q : X, q ∈ L ∩ M) → ∀ x : X, ∃ L' : Set X,
      IsLine L' ∧ x ∈ L' ∧ IsParallel L' L ∧ (L' ∩ M).Nonempty := by
    intro L M p hL hM hinter x
    by_cases hxL : x ∈ L
    · obtain ⟨q, hq, _⟩ := hinter
      exact ⟨L, hL, hxL, isParallel_refl L, ⟨q, hq⟩⟩
    · obtain ⟨L', ⟨hL', hxL', hparL'⟩, _⟩ := existsUnique_parallel_line_of_isPlayfair hPlay hL hxL
      have hdisj : Disjoint L L' := Set.disjoint_iff_inter_eq_empty.mpr
        (((isParallel_lines_iff h3rk hL' hL).mp hparL').2.resolve_left
          (fun heq => hxL (heq ▸ hxL')) |> fun h => by rwa [Set.inter_comm] at h)
      obtain ⟨q, ⟨hqM, hqL'⟩, _⟩ := proclus_postulate hProcl ⟨isFlat_univ, hPlane⟩ hL hL' hM
        (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _) hdisj
        (by obtain ⟨r, hr, hu⟩ := hinter
            exact ⟨r, ⟨hr.2, hr.1⟩, fun z hz => hu z ⟨hz.2, hz.1⟩⟩)
      exact ⟨L', hL', hxL', hparL', ⟨q, hqL', hqM⟩⟩
  have hinter_ab_bd : ∃! q : X, q ∈ line a b ∩ line b d := by
    refine ⟨b, ⟨pair_subset_line _ _ (Or.inr rfl), pair_subset_line _ _ (Or.inl rfl)⟩,
      fun q ⟨hq1, hq2⟩ => ?_⟩
    by_contra hqb
    have hline : line a b = line b d := by
      rw [← line_eq_of_mem hq1 (pair_subset_line a b (Or.inr rfl)) hqb]
      exact line_eq_of_mem hq2 (pair_subset_line b d (Or.inl rfl)) hqb
    exact hd_para.isTriangle_abd.not_mem_line_ab (hline ▸ pair_subset_line b d (Or.inr rfl))
  have hinter_ad_bd : ∃! q : X, q ∈ line a d ∩ line b d := by
    refine ⟨d, ⟨pair_subset_line _ _ (Or.inr rfl), pair_subset_line _ _ (Or.inr rfl)⟩,
      fun q ⟨hq1, hq2⟩ => ?_⟩
    by_contra hqd
    have hline : line a d = line b d := by
      rw [← line_eq_of_mem hq1 (pair_subset_line a d (Or.inr rfl)) hqd]
      exact line_eq_of_mem hq2 (pair_subset_line b d (Or.inr rfl)) hqd
    exact hd_para.isTriangle_abd.not_mem_line_ac (hline.symm ▸ pair_subset_line b d (Or.inl rfl))
  ext x
  by_cases hx_bd : x ∈ line b d
  · have hAx : A x = x := by have h : x ∈ fixSet A := hFixA.symm ▸ hx_bd; exact h
    have hBx : B x = x := by have h : x ∈ fixSet B := hFixB.symm ▸ hx_bd; exact h
    exact hAx.trans hBx.symm
  · obtain ⟨L₁, hL₁, hxL₁, hparL₁, ⟨b', hb'L₁, hb'_bd⟩⟩ :=
      hpar_line_meet hL_ab hL_bd (p := b) hinter_ab_bd x
    obtain ⟨L₂, hL₂, hxL₂, hparL₂, ⟨d', hd'L₂, hd'_bd⟩⟩ :=
      hpar_line_meet hL_ad hL_bd (p := d) hinter_ad_bd x
    have hAb' : A b' = b' := by have h : b' ∈ fixSet A := hFixA.symm ▸ hb'_bd; exact h
    have hBb' : B b' = b' := by have h : b' ∈ fixSet B := hFixB.symm ▸ hb'_bd; exact h
    have hAd' : A d' = d' := by have h : d' ∈ fixSet A := hFixA.symm ▸ hd'_bd; exact h
    have hBd' : B d' = d' := by have h : d' ∈ fixSet B := hFixB.symm ▸ hd'_bd; exact h
    have hpar_AL₁ : IsParallel (A '' L₁) (line c b) := by
      rw [← hAa, ← hAb, ← A.image_line a b]; exact A.isParallel_image hparL₁
    have hpar_BL₁ : IsParallel (B '' L₁) (line c b) := by
      rw [← hBa, ← hBb, ← B.image_line a b]; exact B.isParallel_image hparL₁
    have hAL₁_eq : A '' L₁ = B '' L₁ :=
      (isParallel_iff_eq_of_inter_nonempty ((A.isFlat_image_iff _).mpr (isFlat_of_isLine hL₁))
        ((B.isFlat_image_iff _).mpr (isFlat_of_isLine hL₁))
        ⟨b', ⟨b', hb'L₁, hAb'⟩, ⟨b', hb'L₁, hBb'⟩⟩).mp
        (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ((A.isLine_image_iff _).mpr hL₁) hL_cb ((B.isLine_image_iff _).mpr hL₁)
          hpar_AL₁ (isParallel_symm hpar_BL₁))
    have hpar_AL₂ : IsParallel (A '' L₂) (line c d) := by
      rw [← hAa, ← hAd, ← A.image_line a d]; exact A.isParallel_image hparL₂
    have hpar_BL₂ : IsParallel (B '' L₂) (line c d) := by
      rw [← hBa, ← hBd, ← B.image_line a d]; exact B.isParallel_image hparL₂
    have hAL₂_eq : A '' L₂ = B '' L₂ :=
      (isParallel_iff_eq_of_inter_nonempty ((A.isFlat_image_iff _).mpr (isFlat_of_isLine hL₂))
        ((B.isFlat_image_iff _).mpr (isFlat_of_isLine hL₂))
        ⟨d', ⟨d', hd'L₂, hAd'⟩, ⟨d', hd'L₂, hBd'⟩⟩).mp
        (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ((A.isLine_image_iff _).mpr hL₂) hL_cd ((B.isLine_image_iff _).mpr hL₂)
          hpar_AL₂ (isParallel_symm hpar_BL₂))
    have hL₁_ne_L₂ : L₁ ≠ L₂ := by
      intro heq
      subst heq
      have hpar_ab_ad : IsParallel (line a b) (line a d) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hL_ab hL₁ hL_ad
          (isParallel_symm hparL₁) hparL₂
      have heq' : line a b = line a d :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
          ⟨a, pair_subset_line _ _ (Or.inl rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar_ab_ad
      exact hd_para.isTriangle_abd.not_mem_line_ab (heq' ▸ pair_subset_line a d (Or.inr rfl))
    by_contra hne
    have hAx1 : A x ∈ A '' L₁ := ⟨x, hxL₁, rfl⟩
    have hBx1 : B x ∈ A '' L₁ := hAL₁_eq ▸ ⟨x, hxL₁, rfl⟩
    have hAx2 : A x ∈ A '' L₂ := ⟨x, hxL₂, rfl⟩
    have hBx2 : B x ∈ A '' L₂ := hAL₂_eq ▸ ⟨x, hxL₂, rfl⟩
    have heq_img : A '' L₁ = A '' L₂ :=
      ((A.isLine_image_iff _).mpr hL₁).eq_of_mem_two ((A.isLine_image_iff _).mpr hL₂)
        hAx1 hBx1 hAx2 hBx2 hne
    have h := congrArg (fun S => A.symm '' S) heq_img
    exact hL₁_ne_L₂ (Set.image_injective.mpr A.injective heq_img)

/-- Helper for Lemma 12.9.5: if `IsParallelogram a b c d` in a hypersymmetric Playfair plane
and `o ∈ line a c ∩ line b d`, then `line o (paraFourth hPlay hTri_aod)` is parallel to
`line a b`. -/
private theorem isParallel_diag_paraFourth (hHyp : IsHypersymmetric X) (hPlay : IsPlayfair X)
    (hPlane : IsPlaneLiner X) {a b c d o : X} (hp : IsParallelogram a b c d)
    (ho_ac : o ∈ line a c) (ho_bd : o ∈ line b d) :
    ∃ (ht : IsTriangle a o d), IsParallel (line o (paraFourth hPlay ht)) (line a b) := by
  obtain ⟨_, hAff, hReg, h3rk, hrk⟩ := playfair_plane_props' hPlay hPlane
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have ho_not_ad : o ∉ line a d := by
    intro h
    have hoa : o = a := by
      by_contra hne
      have hline : line a c = line a d := by
        rw [← line_eq_of_mem (pair_subset_line a c (Or.inl rfl)) ho_ac (Ne.symm hne)]
        exact line_eq_of_mem (pair_subset_line a d (Or.inl rfl)) h (Ne.symm hne)
      exact hp.isTriangle_acd.not_mem_line_ac (hline ▸ pair_subset_line a c (Or.inr rfl))
    exact hp.isTriangle_abd.not_mem_line_bc (hoa ▸ ho_bd)
  have hoa : o ≠ a := fun h => ho_not_ad (h ▸ pair_subset_line a d (Or.inl rfl))
  have hod : o ≠ d := fun h => ho_not_ad (h ▸ pair_subset_line a d (Or.inr rfl))
  have ht_aod : IsTriangle a o d := isTriangle_of_not_mem_line hoa.symm
    (fun h => ho_not_ad (mem_line_right_of_mem h hp.isTriangle_abd.ne_ac))
  set p := paraFourth hPlay ht_aod
  have hp_aodp : IsParallelogram a o d p := paraFourth_spec hPlay ht_aod
  have ht_apd : IsTriangle a p d := hp_aodp.adcb.isTriangle_abc
  obtain ⟨A, hA_hyp, _, hAa, hAp, hAd⟩ := hHyp a p d ht_apd
  have hAo : A o = o := by
    have h1 := A.map_paraFourth hPlay ht_apd hAa hAp hAd
    have h2 : o = paraFourth hPlay ht_apd := paraFourth_unique hPlay ht_apd hp_aodp.adcb
    rwa [← h2] at h1
  have hAne1 : A ≠ 1 := fun h => hp.isTriangle_abd.ne_ac (by rw [← hAa, h]; rfl)
  have hLA : IsLine (fixSet A) := (isHyperplane_iff_isLine_plane h3rk hPlane _).mp
    (hA_hyp.isHyperplane_fixSet_of_isAffine hAff hReg hrk hAne1)
  have hop : o ≠ p := hp_aodp.isTriangle_bcd.ne_ac
  have hFixA : fixSet A = line o p := (hLA.line_eq hAo hAp hop).symm
  have hb_not_op : b ∉ line o p := by
    intro hb_op
    have hbo : b ≠ o := fun h =>
      hp.isTriangle_abc.not_mem_line_ac (h ▸ ho_ac)
    have hline : line b d = line o p := by
      rw [← line_eq_of_mem (pair_subset_line b d (Or.inl rfl)) ho_bd hbo]
      exact line_eq_of_mem hb_op (pair_subset_line o p (Or.inl rfl)) hbo
    have hd_op : d ∈ line o p := hline ▸ pair_subset_line b d (Or.inr rfl)
    exact hp_aodp.isTriangle_bcd.not_mem_line_ac hd_op
  have hAb_ne : A b ≠ b := fun h => hb_not_op (hFixA ▸ h)
  have hA_para : IsParacentral A := hA_hyp.isParacentral_of_isAffine hAff hReg hrk
  have hpar_bAb : IsParallel (line b (A b)) (line a d) := by
    have h1 := hA_para _ ⟨b, hAb_ne, rfl⟩ _ ⟨a, fun h => hp.isTriangle_abd.ne_ac (h.symm.trans hAa),
      rfl⟩
    rwa [hAa] at h1
  have hpar_bAb_bc : IsParallel (line b (A b)) (line b c) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨b, A b, hAb_ne.symm, rfl⟩ ⟨a, d, hp.isTriangle_abd.ne_ac, rfl⟩
      ⟨b, c, hp.isTriangle_abc.ne_bc, rfl⟩ hpar_bAb (isParallel_symm hp.2.2.1)
  have hline_bAb : line b (A b) = line b c :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨b, pair_subset_line _ _ (Or.inl rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar_bAb_bc
  have hAb_bc : A b ∈ line b c := hline_bAb ▸ pair_subset_line b (A b) (Or.inr rfl)
  have hAb_ac : A b ∈ line a c := by
    have hb_do : b ∈ line d o := mem_line_left_of_mem ho_bd hod.symm
    have hAb_ao : A b ∈ line a o := by
      rw [← hAd, ← hAo, ← A.image_line d o]; exact ⟨b, hb_do, rfl⟩
    rwa [line_eq_of_mem (pair_subset_line a c (Or.inl rfl)) ho_ac hoa.symm] at hAb_ao
  have hAb_eq_c : A b = c := by
    by_contra hne
    have hline : line b c = line a c := by
      rw [← line_eq_of_mem hAb_bc (pair_subset_line b c (Or.inr rfl)) hne]
      exact line_eq_of_mem hAb_ac (pair_subset_line a c (Or.inr rfl)) hne
    exact hp.isTriangle_abc.not_mem_line_ac (hline ▸ pair_subset_line b c (Or.inl rfl))
  refine ⟨ht_aod, (isParallel_lines_iff h3rk ⟨o, p, hop, rfl⟩
    ⟨a, b, hp.isTriangle_abc.ne_ab, rfl⟩).mpr
    ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane), Or.inr ?_⟩⟩
  ext q; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hq_op hq_ab
  have hAq : A q = q := by have h : q ∈ fixSet A := hFixA.symm ▸ hq_op; exact h
  have hq_dc : q ∈ line c d := by
    rw [line_comm c d, ← hAa, ← hAb_eq_c, ← A.image_line a b]
    exact ⟨q, hq_ab, hAq⟩
  exact not_mem_of_inter_eq_empty hp.inter_ab_cd hq_ab hq_dc

/-- Lemma 12.9.5: Let `a, b, c, d` and `a, b, c', d'` be two parallelograms in a hypersymmetric
Playfair plane `X`. If `line a c ∩ line b d = line a c' ∩ line b d'` is nonempty, then
`c = c'` and `d = d'`. -/
theorem IsParallelogram.eq_of_shared_side_and_diag_inter (hHyp : IsHypersymmetric X)
    (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) {a b c d c' d' : X}
    (hp : IsParallelogram a b c d) (hp' : IsParallelogram a b c' d')
    (hinter : (line a c ∩ line b d).Nonempty)
    (heq : line a c ∩ line b d = line a c' ∩ line b d') : c = c' ∧ d = d' := by
  obtain ⟨_, hAff, hReg, h3rk, _⟩ := playfair_plane_props' hPlay hPlane
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  obtain ⟨o, ho_ac, ho_bd⟩ := hinter
  have ⟨ho_ac', ho_bd'⟩ : o ∈ line a c' ∩ line b d' := heq ▸ ⟨ho_ac, ho_bd⟩
  obtain ⟨ht_aod, hpar_op⟩ := isParallel_diag_paraFourth hHyp hPlay hPlane hp ho_ac ho_bd
  obtain ⟨ht_aod', hpar_op'⟩ := isParallel_diag_paraFourth hHyp hPlay hPlane hp' ho_ac' ho_bd'
  set p := paraFourth hPlay ht_aod
  set p' := paraFourth hPlay ht_aod'
  have hp_aodp : IsParallelogram a o d p := paraFourth_spec hPlay ht_aod
  have hp_aod'p' : IsParallelogram a o d' p' := paraFourth_spec hPlay ht_aod'
  have hop : o ≠ p := hp_aodp.isTriangle_bcd.ne_ac
  have hop' : o ≠ p' := hp_aod'p'.isTriangle_bcd.ne_ac
  have hpar_opp' : IsParallel (line o p) (line o p') :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨o, p, hop, rfl⟩ ⟨a, b, hp.isTriangle_abc.ne_ab, rfl⟩ ⟨o, p', hop', rfl⟩
      hpar_op (isParallel_symm hpar_op')
  have hline_op : line o p = line o p' :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨o, pair_subset_line _ _ (Or.inl rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar_opp'
  have hbo : b ≠ o := fun h => hp.isTriangle_abc.not_mem_line_ac (h ▸ ho_ac)
  have hod : o ≠ d := ht_aod.ne_bc
  have hod' : o ≠ d' := ht_aod'.ne_bc
  have hline_od : line o d = line o d' := by
    rw [line_eq_of_mem ho_bd (pair_subset_line b d (Or.inr rfl)) hod,
      ← line_eq_of_mem (pair_subset_line b d (Or.inl rfl)) ho_bd hbo,
      line_eq_of_mem ho_bd' (pair_subset_line b d' (Or.inr rfl)) hod']
    exact line_eq_of_mem (pair_subset_line b d' (Or.inl rfl)) ho_bd' hbo
  have hpar_ap : IsParallel (line a p) (line a p') :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨a, p, hp_aodp.isTriangle_abd.ne_ac, rfl⟩ ⟨o, d, hod, rfl⟩
      ⟨a, p', hp_aod'p'.isTriangle_abd.ne_ac, rfl⟩
      (isParallel_symm hp_aodp.2.2.1) (hline_od ▸ hp_aod'p'.2.2.1)
  have hline_ap : line a p = line a p' :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨a, pair_subset_line _ _ (Or.inl rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar_ap
  have hp_eq : p = p' := by
    by_contra hne
    have hline : line o p = line a p := by
      rw [← line_eq_of_mem (pair_subset_line o p (Or.inr rfl))
        (hline_op ▸ pair_subset_line o p' (Or.inr rfl)) hne]
      exact line_eq_of_mem (pair_subset_line a p (Or.inr rfl))
        (hline_ap ▸ pair_subset_line a p' (Or.inr rfl)) hne
    exact hp_aodp.isTriangle_abd.not_mem_line_bc (hline.symm ▸ pair_subset_line a p (Or.inl rfl))
  have hd_eq : d = d' := by
    have h1 : IsParallelogram o a p d := hp_aodp.badc
    have h2 : IsParallelogram o a p d' := hp_eq ▸ hp_aod'p'.badc
    have ht_oap : IsTriangle o a p := h1.isTriangle_abc
    exact (paraFourth_unique hPlay ht_oap h1).trans (paraFourth_unique hPlay ht_oap h2).symm
  have hc_eq : c = c' := by
    have h1 : IsParallelogram d a b c := hp.dabc
    have h2 : IsParallelogram d a b c' := hd_eq ▸ hp'.dabc
    have ht_dab : IsTriangle d a b := h1.isTriangle_abc
    exact (paraFourth_unique hPlay ht_dab h1).trans (paraFourth_unique hPlay ht_dab h2).symm
  exact ⟨hc_eq, hd_eq⟩

/-- Theorem 12.9.2: Every hypersymmetric Playfair plane is a shear liner. -/
theorem isShearLiner_of_isHypersymmetric_of_isPlayfair_plane
    (hHyp : IsHypersymmetric X) (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) :
    IsShearLiner X := by
  obtain ⟨h3, hAff, hReg, h3rk, hrk⟩ := playfair_plane_props' hPlay hPlane
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  intro L hL_hyp a c haL hcL hac hdisj_acL
  have hL : IsLine L := (isHyperplane_iff_isLine_plane h3rk hPlane L).mp hL_hyp
  obtain ⟨b, hb_ac, hba, hbc⟩ := h3.exists_third_point hac
  obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
  have hpar_acL : IsParallel (line a c) L :=
    (isParallel_lines_iff h3rk ⟨a, c, hac, rfl⟩ hL).mpr
      ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane), Or.inr hdisj_acL⟩
  have ho_not_ac : o ∉ line a c := fun h => not_mem_of_inter_eq_empty hdisj_acL h hoL
  have hline_ab : line a b = line a c :=
    line_eq_of_mem (pair_subset_line a c (Or.inl rfl)) hb_ac hba.symm
  have hline_bc : line b c = line a c :=
    line_eq_of_mem hb_ac (pair_subset_line a c (Or.inr rfl)) hbc
  have ht_aob : IsTriangle a o b :=
    isTriangle_of_not_mem_line (fun h => haL (h ▸ hoL)) (fun h =>
      ho_not_ac (hline_ab ▸ mem_line_right_of_mem h hba.symm))
  have ht_boc : IsTriangle b o c :=
    isTriangle_of_not_mem_line (fun h => not_mem_of_inter_eq_empty hdisj_acL hb_ac (h ▸ hoL))
      (fun h => ho_not_ac (hline_bc ▸ mem_line_right_of_mem h hbc))
  obtain ⟨A', hA'_hyp, hA'_inv, hA'a, hA'o, hA'b⟩ := hHyp a o b ht_aob
  obtain ⟨A'', hA''_hyp, hA''_inv, hA''b, hA''o, hA''c⟩ := hHyp b o c ht_boc
  have hA'_para : IsParacentral A' := hA'_hyp.isParacentral_of_isAffine hAff hReg hrk
  have hA''_para : IsParacentral A'' := hA''_hyp.isParacentral_of_isAffine hAff hReg hrk
  have hpar_moveA' : ∀ x : X, A' x ≠ x → IsParallel (line x (A' x)) L := fun x hx => by
    have h1 := hA'_para _ ⟨x, hx, rfl⟩ _ ⟨a, fun h => hba (hA'a.symm.trans h), rfl⟩
    rw [hA'a, hline_ab] at h1
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, A' x, hx.symm, rfl⟩ ⟨a, c, hac, rfl⟩ hL h1 hpar_acL
  have hpar_moveA'' : ∀ x : X, A'' x ≠ x → IsParallel (line x (A'' x)) L := fun x hx => by
    have h1 := hA''_para _ ⟨x, hx, rfl⟩ _ ⟨b, fun h => hbc.symm (hA''b.symm.trans h), rfl⟩
    rw [hA''b, hline_bc] at h1
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, A'' x, hx.symm, rfl⟩ ⟨a, c, hac, rfl⟩ hL h1 hpar_acL
  let A : LinerEquiv X X := A'' * A'
  have hAa : A a = c := by change A'' (A' a) = c; rw [hA'a, hA''b]
  have hAo : A o = o := by change A'' (A' o) = o; rw [hA'o, hA''o]
  have hAne1 : A ≠ 1 := fun h => hac (by rw [← hAa, h]; rfl)
  have hA_move : ∀ x : X, A x ≠ x → IsParallel (line x (A x)) L := by
    intro x hx
    by_cases h1 : A' x = x
    · have h2 : A'' x ≠ x := by simpa only [A, LinerEquiv.mul_apply, h1] using hx
      simpa only [A, LinerEquiv.mul_apply, h1] using hpar_moveA'' x h2
    · by_cases h2 : A'' (A' x) = A' x
      · simpa only [A, LinerEquiv.mul_apply, h2] using hpar_moveA' x h1
      · have hp1 := hpar_moveA' x h1
        have hp2 := hpar_moveA'' (A' x) h2
        have hp12 := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨x, A' x, Ne.symm h1, rfl⟩ hL ⟨A' x, A'' (A' x), Ne.symm h2, rfl⟩
          hp1 (isParallel_symm hp2)
        have heq : line x (A' x) = line (A' x) (A'' (A' x)) :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨A' x, pair_subset_line _ _ (Or.inr rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hp12
        have hline_eq : line x (A'' (A' x)) = line x (A' x) :=
          line_eq_of_mem (pair_subset_line _ _ (Or.inl rfl))
            (heq.symm ▸ pair_subset_line _ _ (Or.inr rfl)) hx.symm
        simpa only [A, LinerEquiv.mul_apply, hline_eq] using hp1
  have hA_para : IsParacentral A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, A x, hx.symm, rfl⟩ hL ⟨y, A y, hy.symm, rfl⟩
      (hA_move x hx) (isParallel_symm (hA_move y hy))
  have hA_hyp : IsHyperfixed A := by
    rcases (isParacentral_iff_isTranslation_or_isHypershear_or_isHyperscale h3 hAff hReg hrk A).mp
      hA_para with hT | hSh | hSc
    · exact absurd hAo (hT.apply_ne_self hAne1 o)
    · exact hSh.1
    · exact hSc.1
  have hFixA_L : IsLine (fixSet A) := (isHyperplane_iff_isLine_plane h3rk hPlane _).mp
    (hA_hyp.isHyperplane_fixSet_of_isAffine hAff hReg hrk hAne1)
  have hFixA_eq : fixSet A = L := by
    by_contra hne_L
    have hinter_ac : (fixSet A ∩ line a c).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hpar : IsParallel (fixSet A) (line a c) :=
        (isParallel_lines_iff h3rk hFixA_L ⟨a, c, hac, rfl⟩).mpr
          ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane), Or.inr hemp⟩
      have hparL : IsParallel (fixSet A) L :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hFixA_L ⟨a, c, hac, rfl⟩ hL
          hpar hpar_acL
      exact hne_L ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hFixA_L)
        (isFlat_of_isLine hL) ⟨o, hAo, hoL⟩).mp hparL)
    obtain ⟨x, hx_fix, hx_ac⟩ := hinter_ac
    have hA''A'x : A'' (A' x) = x := hx_fix
    have hA'x_eq : A' x = A'' x := by
      have := congrArg A'' hA''A'x
      rwa [hA''_inv (A' x)] at this
    set y := A' x
    have hA'y : A' y = x := hA'_inv x
    have hA''y : A'' y = x := by rw [hA'x_eq]; exact hA''_inv x
    have hxy : x = y := by
      by_contra hxy_ne
      have hxo : x ≠ o := fun h => ho_not_ac (h ▸ hx_ac)
      have hy_ac : y ∈ line a c := by
        have hA'_ac : A' '' line a c = line a c := by
          rw [← hline_ab, A'.image_line a b, hA'a, hA'b, line_comm]
        exact hA'_ac ▸ ⟨x, hx_ac, rfl⟩
      have ht_xoy : IsTriangle x o y :=
        isTriangle_of_not_mem_line hxo (fun h => ho_not_ac
          (line_eq_of_mem hx_ac hy_ac hxy_ne ▸ mem_line_right_of_mem h hxy_ne))
      have hEq : A' = A'' :=
        IsHyperfixed.eq_of_swap_triangle hPlay hPlane ht_xoy hA'_hyp hA''_hyp
          rfl hA'o hA'y hA'x_eq.symm hA''o hA''y
      exact hac (hA'b.symm.trans ((congrArg (fun f : LinerEquiv X X => f b) hEq).trans hA''b))
    have hx_A' : A' x = x := hxy.symm
    have hx_A'' : A'' x = x := hA'x_eq.symm.trans hx_A'
    have hxo : x ≠ o := fun h => ho_not_ac (h ▸ hx_ac)
    have hA'_ne1 : A' ≠ 1 := fun h => hba (by rw [← hA'a, h]; rfl)
    have hA''_ne1 : A'' ≠ 1 := fun h => hbc.symm (by rw [← hA''b, h]; rfl)
    have hLA' : IsLine (fixSet A') := (isHyperplane_iff_isLine_plane h3rk hPlane _).mp
      (hA'_hyp.isHyperplane_fixSet_of_isAffine hAff hReg hrk hA'_ne1)
    have hLA'' : IsLine (fixSet A'') := (isHyperplane_iff_isLine_plane h3rk hPlane _).mp
      (hA''_hyp.isHyperplane_fixSet_of_isAffine hAff hReg hrk hA''_ne1)
    have hFixA'_eq : fixSet A' = line o x := (hLA'.line_eq hA'o hx_A' hxo.symm).symm
    have hFixA''_eq : fixSet A'' = line o x := (hLA''.line_eq hA''o hx_A'' hxo.symm).symm
    set o' := paraFourth hPlay ht_aob
    set o'' := paraFourth hPlay ht_boc
    have hp1 : IsParallelogram a o b o' := paraFourth_spec hPlay ht_aob
    have hp2 : IsParallelogram b o c o'' := paraFourth_spec hPlay ht_boc
    have ho'_fix : o' ∈ line o x := hFixA'_eq ▸ A'.map_paraFourth hPlay ht_aob hA'a hA'o hA'b
    have ho''_fix : o'' ∈ line o x := hFixA''_eq ▸ A''.map_paraFourth hPlay ht_boc hA''b hA''o hA''c
    have hoo' : o ≠ o' := hp1.isTriangle_bcd.ne_ac
    have hoo'' : o ≠ o'' := hp2.isTriangle_bcd.ne_ac
    have hline_oo' : line o o' = line o x :=
      line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) ho'_fix hoo'
    have hline_oo'' : line o o'' = line o x :=
      line_eq_of_mem (pair_subset_line o x (Or.inl rfl)) ho''_fix hoo''
    have hp1' : IsParallelogram o b o' a := hp1.bcda
    have hp2' : IsParallelogram o b o'' c := hp2.cbad.bcda
    have hdiag_eq : line o o' ∩ line b a = line o o'' ∩ line b c := by
      rw [hline_oo', hline_oo'', line_comm b a, hline_ab, hline_bc]
    have hinter_x : (line o o' ∩ line b a).Nonempty :=
      ⟨x, hline_oo'.symm ▸ pair_subset_line o x (Or.inr rfl),
        (line_comm b a ▸ hline_ab.symm ▸ hx_ac)⟩
    have ⟨_, hac_eq⟩ := hp1'.eq_of_shared_side_and_diag_inter hHyp hPlay hPlane hp2'
      hinter_x hdiag_eq
    exact hac hac_eq
  exact ⟨A, hAa, hFixA_eq⟩

end Liner
