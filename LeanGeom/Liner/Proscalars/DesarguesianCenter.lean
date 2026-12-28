import LeanGeom.Liner.Proscalars.VersusScalars
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.VectorAlgebra
import LeanGeom.Liner.Isomorphisms

/-!
# Centrality of Proscalars and the Desarguesian Center Theorem (Chapter 24, §24.6)

Formalizes Theorem 24.6.4(5) (`Ψ_A[𝔽_X] ⊆ Z(Ȧ_×)`), Lemma 24.6.6 (Claims 24.6.7–24.6.9),
and Theorem 24.6.11 (`Ψ_A[𝔽_X] = Z(ℝ_A) = Z(Ȧ_×)` for Desarguesian affine spaces).
-/

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Helper: horizon-centered perspectivity restricts to a line shear in `A` -/

/-- If `z, x, u` and `z, y, v` are collinear triples on two distinct lines through `z` in `A`,
and `c ∉ A` lies on both `line x.1 y.1` and `line u.1 v.1` in the projective completion `X`,
then `AffEquiv z x u z y v` in `A`. -/
lemma affEquiv_of_horizon_center {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    {z x u y v : A} {c : X} (hc : c ∉ A)
    (hzu : z ≠ u) (hzv : z ≠ v) (hx : x ∈ line z u) (hy : y ∈ line z v)
    (hLne : line z u ≠ line z v)
    (hc_xy : c ∈ line x.1 y.1) (hc_uv : c ∈ line u.1 v.1) :
    AffEquiv z x u z y v := by
  have hL₁ : IsLine (line z u) := ⟨z, u, hzu, rfl⟩
  have hL₂ : IsLine (line z v) := ⟨z, v, hzv, rfl⟩
  have hconc : Concurrent (line z u) (line z v) :=
    Concurrent.of_inter_nonempty_ne hL₁ hL₂ hLne ⟨z, refl_left z u, refl_left z v⟩
  have hu_not : u ∉ line z v := fun hu =>
    hLne (hL₁.eq_of_mem_two hL₂ (refl_left z u) (refl_right z u) (refl_left z v) hu hzu)
  have hv_not : v ∉ line z u := fun hv =>
    hLne (hL₂.eq_of_mem_two hL₁ (refl_left z v) (refl_right z v) (refl_left z u) hv hzv).symm
  obtain ⟨R, ⟨hR, hRdom, hRrng, hRz, hRuv⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc ⟨refl_left z u, refl_left z v⟩
      (refl_right z u) hu_not (refl_right z v) hv_not
  have hR_aff : IsLineAffinity R :=
    ⟨hR.1.isPartialInj hAffSp, hR.1.2.1, hR.1.2.2, InLineAffMonoid.of_lineProj hR.1⟩
  by_cases hxz : x = z
  · subst hxz
    have hyz : y = x := by
      by_contra hne
      have hline_amb : flatHull (Subtype.val '' (line x v : Set A) : Set X) = line x.1 y.1 :=
        (ambient_line_of_subliner_line hL₂).1.line_eq
          (subset_flatHull _ ⟨x, refl_left x v, rfl⟩)
          (subset_flatHull _ ⟨y, hy, rfl⟩) (Subtype.coe_ne_coe.mpr (Ne.symm hne)) |>.symm
      have hc_zv : c ∈ flatHull (Subtype.val '' (line x v : Set A) : Set X) \ A :=
        ⟨hline_amb.symm ▸ hc_xy, hc⟩
      have hline_uv : flatHull (Subtype.val '' (line u v : Set A) : Set X) = line u.1 v.1 :=
        (ambient_line_of_subliner_line ⟨u, v, fun h => hu_not (h ▸ refl_right x v), rfl⟩).1.line_eq
          (subset_flatHull _ ⟨u, refl_left u v, rfl⟩)
          (subset_flatHull _ ⟨v, refl_right u v, rfl⟩)
          (Subtype.coe_ne_coe.mpr (fun h => hu_not (h ▸ refl_right x v))) |>.symm
      have hv_c : v.1 ≠ c := fun h => hc (h ▸ v.2)
      have hEq : line v.1 c = line x.1 v.1 :=
        (ambient_line_of_subliner_line hL₂).1.line_eq
          (subset_flatHull _ ⟨v, refl_right x v, rfl⟩) hc_zv.1 hv_c |>.trans
          ((ambient_line_of_subliner_line hL₂).1.line_eq
            (subset_flatHull _ ⟨x, refl_left x v, rfl⟩)
            (subset_flatHull _ ⟨v, refl_right x v, rfl⟩) (Subtype.coe_ne_coe.mpr hzv)).symm
      have hu_zv : u.1 ∈ line x.1 v.1 := hEq ▸ mem_line_left_of_mem hc_uv hv_c
      exact hu_not ((line_subliner_eq_preimage x v).symm ▸ hu_zv)
    subst hyz
    exact ⟨R, hR_aff, hRz, hRz, hRuv⟩
  -- `x ≠ z`; let `y'` be the image of `x` under `R`, and show `y' = y`.
  obtain ⟨⟨x', y'⟩, hRxy', rfl⟩ : x ∈ Prod.fst '' R := hRdom.symm ▸ hx
  have hy'_mem : y' ∈ line z v := hRrng ▸ ⟨(x', y'), hRxy', rfl⟩
  have hxy'_ne : x' ≠ y' := fun hEq => by
    have hx_zv : x' ∈ line z v := hEq ▸ hy'_mem
    exact hxz (hconc.2.2.unique ⟨hx, hx_zv⟩ ⟨refl_left z u, refl_left z v⟩)
  have huv_ne : u ≠ v := fun hEq => hu_not (hEq ▸ refl_right z v)
  have hpar : IsParallel (line x' y') (line u v) :=
    lineShear_isParallel hR hRxy' hRuv hxy'_ne huv_ne
  have hline_xy' : flatHull (Subtype.val '' (line x' y' : Set A) : Set X) = line x'.1 y'.1 :=
    (ambient_line_of_subliner_line ⟨x', y', hxy'_ne, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨x', refl_left x' y', rfl⟩)
      (subset_flatHull _ ⟨y', refl_right x' y', rfl⟩) (Subtype.coe_ne_coe.mpr hxy'_ne) |>.symm
  have hline_uv : flatHull (Subtype.val '' (line u v : Set A) : Set X) = line u.1 v.1 :=
    (ambient_line_of_subliner_line ⟨u, v, huv_ne, rfl⟩).1.line_eq
      (subset_flatHull _ ⟨u, refl_left u v, rfl⟩)
      (subset_flatHull _ ⟨v, refl_right u v, rfl⟩) (Subtype.coe_ne_coe.mpr huv_ne) |>.symm
  have hc_xy' : c ∈ line x'.1 y'.1 := by
    have hhor := horizon_eq_of_isParallel hPC hAffSp ⟨x', y', hxy'_ne, rfl⟩ ⟨u, v, huv_ne, rfl⟩ hpar
    have hc_in : c ∈ flatHull (Subtype.val '' (line x' y' : Set A) : Set X) \ A := by
      rw [hhor, hline_uv]; exact ⟨hc_uv, hc⟩
    exact hline_xy' ▸ hc_in.1
  have hy'y : y' = y := by
    by_contra hne
    have hxc : x'.1 ≠ c := fun h => hc (h ▸ x'.2)
    have hline_eq : line x'.1 y.1 = line x'.1 y'.1 := by
      rw [← line_eq_of_mem (refl_left x'.1 y.1) hc_xy hxc,
          line_eq_of_mem (refl_left x'.1 y'.1) hc_xy' hxc]
    have hy_in : y'.1 ∈ line x'.1 y.1 := hline_eq ▸ refl_right x'.1 y'.1
    have hline_zv : line y'.1 y.1 = line z.1 v.1 :=
      (ambient_line_of_subliner_line hL₂).1.line_eq
        (subset_flatHull _ ⟨y', hy'_mem, rfl⟩) (subset_flatHull _ ⟨y, hy, rfl⟩)
        (Subtype.coe_ne_coe.mpr hne) |>.trans
        ((ambient_line_of_subliner_line hL₂).1.line_eq
          (subset_flatHull _ ⟨z, refl_left z v, rfl⟩)
          (subset_flatHull _ ⟨v, refl_right z v, rfl⟩) (Subtype.coe_ne_coe.mpr hzv)).symm
    have hx_zv : x'.1 ∈ line z.1 v.1 := by
      rw [← hline_zv, line_comm]
      exact mem_line_left_of_mem hy_in (Subtype.coe_ne_coe.mpr (Ne.symm hne))
    have hx_zvA : x' ∈ line z v := (line_subliner_eq_preimage z v).symm ▸ hx_zv
    exact hxz (hconc.2.2.unique ⟨hx, hx_zvA⟩ ⟨refl_left z u, refl_left z v⟩)
  exact ⟨R, hR_aff, hRz, hy'y ▸ hRxy', hRuv⟩

/-! ### Theorem 24.6.4(5): `Ψ_A[𝔽_X] ⊆ Z(Ȧ_×)` -/

/-- Theorem 24.6.4(5): Every element of `Ψ_A[𝔽_X]` commutes with every portion in `Ȧ_×`. -/
theorem psiA_mem_center_portions {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A)
    (α : FiniteProscalar X) {β : Set (A × A × A)} (hβ : IsPortion β) :
    portionMul (psiA hPC hAffSp α).1 β = portionMul β (psiA hPC hAffSp α).1 := by
  have hPS := hPC.isProjectiveSpace hAffSp
  have hH : IsHyperplane (Set.univ \ A) Set.univ := hPC.isHyperplane_horizon hAffSp
  by_cases hα0 : α.1 = zeroProscalar X
  · have hα_eq : α = ⟨zeroProscalar X, ⟨zeroProscalar_isProscalar hPS,
        zeroProscalar_ne_inftyProscalar hPS⟩⟩ := Subtype.ext hα0
    subst hα_eq
    rw [psiA_zero hPC hAffSp]
    exact (portionMul_zero_and_zero_mul hAffSp hβ).2.trans
      (portionMul_zero_and_zero_mul hAffSp hβ).1.symm
  by_cases hβ0 : β = zeroScalar A
  · rw [hβ0]
    exact (portionMul_zero_and_zero_mul hAffSp (psiA hPC hAffSp α).2.isPortion).1.trans
      (portionMul_zero_and_zero_mul hAffSp (psiA hPC hAffSp α).2.isPortion).2.symm
  obtain ⟨z, a, u, i, hi, hau_mem⟩ := exists_affine_rep_of_finiteProscalar hPC hAffSp α.2
  have hq_a : IsProjQuad z.1 a.1 u.1 i := α.2.1.isProportion.isProjQuad_of_mem hau_mem
  have hα_psi : (psiA hPC hAffSp α).1 = portion z a u := psiA_eq_portion hPC hAffSp α hi hau_mem
  have haz : a.1 ≠ z.1 := fun hEq =>
    hα0 ((α.2.1.isProportion.proportion_eq_of_mem hPS hau_mem).symm.trans
      ((proportion_eq_zeroProscalar_iff hPS hq_a).mpr hEq))
  have hai : a.1 ≠ i := fun hEq => hi (hEq ▸ a.2)
  have hzi : z.1 ≠ i := hq_a.ne_zi
  have huz : u.1 ≠ z.1 := hq_a.ne_zu.symm
  have hui : u.1 ≠ i := hq_a.ne_ui
  -- Pick `j ∈ H \ {i}` (exists since `rank H ≥ 2`).
  have hj_ex : ∃ j : X, j ∉ A ∧ j ≠ i := by
    by_contra hno
    push Not at hno
    have hH_sub : (Set.univ \ A : Set X) = {i} := by
      ext t; exact ⟨fun ht => hno t ht.2, fun ht => ⟨trivial, ht ▸ hi⟩⟩
    have hrk_H : rank (Set.univ \ A : Set X) = 1 := by rw [hH_sub, rank_singleton]
    have hrk_univ : rank (Set.univ : Set X) = 2 := by
      have hex : HasKExchange X (rank (Set.univ : Set X)) := by
        intro F _ x y hy hyF
        have hxF : x ∉ flatHull F := fun hx =>
          hyF (flatHull_minimal (isFlat_flatHull F) (Set.insert_subset hx (subset_flatHull F)) hy)
        have hy' : y ∈ flatHull (insert x (flatHull F)) :=
          flatHull_mono (Set.insert_subset_insert (subset_flatHull F)) hy
        have hx' : x ∈ flatHull (insert y (flatHull F)) :=
          hPS.hasExchange (flatHull F) (isFlat_flatHull F) x hxF y hy' hyF
        exact flatHull_minimal (isFlat_flatHull (insert y F))
          (Set.insert_subset (subset_flatHull _ (Set.mem_insert y F))
            (flatHull_mono (Set.subset_insert y F))) hx'
      rw [rank_eq_add_relRank (flatHull_mono (Set.subset_univ (Set.univ \ A))) hex,
          hrk_H, relRank_eq_one_of_isHyperplane hH]
      norm_num
    have h3 : (3 : Cardinal.{u}) ≤ 2 := hrk_univ ▸ hPS.three_le_rank
    norm_num at h3
  obtain ⟨j, hj, hij⟩ := hj_ex
  have hzj : z.1 ≠ j := fun hEq => hj (hEq ▸ z.2)
  have hj_not_zi : j ∉ line z.1 i := by
    intro hj_zi
    have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
      (show z.1 ∉ (Set.univ \ A) from fun h => h.2 z.2)
      (show u.1 ∉ (Set.univ \ A) from fun h => h.2 u.2)
    have h1 : i ∈ line z.1 u.1 ∩ (Set.univ \ A) := ⟨hq_a.i_mem_line_zu, trivial, hi⟩
    have h2 : j ∈ line z.1 u.1 ∩ (Set.univ \ A) := ⟨hq_a.line_zi_eq_zu ▸ hj_zi, trivial, hj⟩
    exact hij (hsub h2 h1)
  -- Pick `v ∈ line z j \ {z, j}` (must lie in `A` since `j` is the unique horizon point).
  obtain ⟨v_x, hv_zj, hvz, hvj⟩ := hPS.isLong_three.exists_third_point hzj
  have hvA : v_x ∈ A := by
    by_contra hv_not
    have hz_ij : z.1 ∈ line j v_x := mem_line_left_of_mem hv_zj hvj.symm
    exact (hH.1 j ⟨trivial, hj⟩ v_x ⟨trivial, hv_not⟩ hz_ij).2 z.2
  set v : A := ⟨v_x, hvA⟩
  have hzvA : z ≠ v := fun h => hvz (congrArg Subtype.val h).symm
  -- Find `b ∈ line z v` in `A` with `(z, b, v) ∈ β`.
  obtain ⟨z₀, v₀, u₀, hlt₀, hβ_eq⟩ := hβ
  obtain ⟨b, hb_zv, hAff_b⟩ := exists_affEquiv hAffSp hlt₀ hzvA
  have hlt_b : IsLineTriple z b v := ⟨hzvA, hb_zv⟩
  have hb_mem : (z, b, v) ∈ β := hβ_eq ▸ ⟨hlt_b, hAff_b.symm hAffSp⟩
  have hβ_eq' : portion z b v = β :=
    ((portion_eq_portion_iff hAffSp hlt_b hlt₀).mpr (hAff_b.symm hAffSp)).trans hβ_eq.symm
  have hbzA : b ≠ z := fun hEq =>
    hβ0 (hβ_eq'.symm.trans ((portion_eq_zeroScalar_iff hAffSp hlt_b).mpr hEq))
  have hbz : b.1 ≠ z.1 := Subtype.coe_ne_coe.mpr hbzA
  have hbj : b.1 ≠ j := fun hEq => hj (hEq ▸ b.2)
  have hLzi : IsLine (line z.1 i) := ⟨z.1, i, hzi, rfl⟩
  have hLzj : IsLine (line z.1 j) := ⟨z.1, j, hzj, rfl⟩
  have hLij : IsLine (line i j) := ⟨i, j, hij.symm, rfl⟩
  have hline_zv_eq : line z.1 v.1 = line z.1 j := line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm
  have hb_zj : b.1 ∈ line z.1 j := by
    have h := hb_zv
    rw [line_subliner_eq_preimage] at h
    exact hline_zv_eq ▸ h
  have ha_zi : a.1 ∈ line z.1 i := hq_a.mem_line_zi
  have hu_zi : u.1 ∈ line z.1 i := hq_a.line_zi_eq_zu ▸ refl_right z.1 u.1
  -- Plane `P₀` containing triangle `z, i, j`.
  set P₀ : Set X := flatHull (insert j (line z.1 i))
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hLzi hj_not_zi
  have hzi_sub : line z.1 i ⊆ P₀ := (Set.subset_insert j (line z.1 i)).trans (subset_flatHull _)
  have hj_P₀ : j ∈ P₀ := subset_flatHull _ (Set.mem_insert j _)
  have hzj_sub : line z.1 j ⊆ P₀ := hP₀.1 z.1 (hzi_sub (refl_left z.1 i)) j hj_P₀
  have hij_sub : line i j ⊆ P₀ := hP₀.1 i (hzi_sub (refl_right z.1 i)) j hj_P₀
  have hij_H : line i j ⊆ Set.univ \ A := hH.1 i ⟨trivial, hi⟩ j ⟨trivial, hj⟩
  -- Pairwise intersections of triangle sides.
  have hzi_inter_zj : line z.1 i ∩ line z.1 j = {z.1} := by
    ext t; constructor
    · rintro ⟨ht1, ht2⟩; by_contra htz
      have hEq : line z.1 i = line z.1 j := by
        rw [← line_eq_of_mem (refl_left z.1 i) ht1 (Ne.symm htz),
            line_eq_of_mem (refl_left z.1 j) ht2 (Ne.symm htz)]
      exact hj_not_zi (hEq ▸ refl_right z.1 j)
    · rintro rfl; exact ⟨refl_left z.1 i, refl_left z.1 j⟩
  have hzi_inter_ij : line z.1 i ∩ line i j = {i} := by
    ext t; constructor
    · rintro ⟨ht1, ht2⟩; by_contra hti
      have hEq : line z.1 i = line i j := by
        rw [← line_eq_of_mem (refl_right z.1 i) ht1 (Ne.symm hti),
            line_eq_of_mem (refl_left i j) ht2 (Ne.symm hti)]
      exact hj_not_zi (hEq ▸ refl_right i j)
    · rintro rfl; exact ⟨refl_right z.1 t, refl_left t j⟩
  have hzj_inter_ij : line z.1 j ∩ line i j = {j} := by
    ext t; constructor
    · rintro ⟨ht1, ht2⟩; by_contra htj
      have hEq : line z.1 j = line i j := by
        rw [← line_eq_of_mem (refl_right z.1 j) ht1 (Ne.symm htj),
            line_eq_of_mem (refl_right i j) ht2 (Ne.symm htj)]
      have hi_zj : i ∈ line z.1 i ∩ line z.1 j := ⟨refl_right z.1 i, hEq ▸ refl_left i j⟩
      rw [hzi_inter_zj] at hi_zj; exact hzi (Set.mem_singleton_iff.mp hi_zj).symm
    · rintro rfl; exact ⟨refl_right z.1 t, refl_right i t⟩
  have not_zj_of_zi : ∀ t ∈ line z.1 i, t ≠ z.1 → t ∉ line z.1 j := fun t ht htz ht' => by
    have : t ∈ line z.1 i ∩ line z.1 j := ⟨ht, ht'⟩
    rw [hzi_inter_zj] at this; exact htz (Set.mem_singleton_iff.mp this)
  have not_ij_of_zi : ∀ t ∈ line z.1 i, t ≠ i → t ∉ line i j := fun t ht hti ht' => by
    have : t ∈ line z.1 i ∩ line i j := ⟨ht, ht'⟩
    rw [hzi_inter_ij] at this; exact hti (Set.mem_singleton_iff.mp this)
  have not_zi_of_zj : ∀ t ∈ line z.1 j, t ≠ z.1 → t ∉ line z.1 i := fun t ht htz ht' => by
    have : t ∈ line z.1 i ∩ line z.1 j := ⟨ht', ht⟩
    rw [hzi_inter_zj] at this; exact htz (Set.mem_singleton_iff.mp this)
  have not_ij_of_zj : ∀ t ∈ line z.1 j, t ≠ j → t ∉ line i j := fun t ht htj ht' => by
    have : t ∈ line z.1 j ∩ line i j := ⟨ht, ht'⟩
    rw [hzj_inter_ij] at this; exact htj (Set.mem_singleton_iff.mp this)
  have not_zi_of_ij : ∀ t ∈ line i j, t ≠ i → t ∉ line z.1 i := fun t ht hti ht' => by
    have : t ∈ line z.1 i ∩ line i j := ⟨ht', ht⟩
    rw [hzi_inter_ij] at this; exact hti (Set.mem_singleton_iff.mp this)
  have not_zj_of_ij : ∀ t ∈ line i j, t ≠ j → t ∉ line z.1 j := fun t ht htj ht' => by
    have : t ∈ line z.1 j ∩ line i j := ⟨ht', ht⟩
    rw [hzj_inter_ij] at this; exact htj (Set.mem_singleton_iff.mp this)
  -- Construct `c, p, d, q`.
  have hav : a.1 ≠ v.1 := fun hEq => not_zj_of_zi a.1 ha_zi haz (hEq ▸ hv_zj)
  have hav_ne_ij : line a.1 v.1 ≠ line i j := fun hEq =>
    not_ij_of_zi a.1 ha_zi hai (hEq ▸ refl_left a.1 v.1)
  obtain ⟨c, hc_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨a.1, v.1, hav, rfl⟩ hLij (hP₀.1 a.1 (hzi_sub ha_zi) v.1 (hzj_sub hv_zj)) hij_sub hav_ne_ij
  have hc_av : c ∈ line a.1 v.1 := (hc_inter ▸ Set.mem_singleton c).1
  have hc_ij : c ∈ line i j := (hc_inter ▸ Set.mem_singleton c).2
  have hc_not_A : c ∉ A := (hij_H hc_ij).2
  have hci : c ≠ i := fun hEq => not_zi_of_zj v.1 hv_zj hvz
    (line_eq_of_mem ha_zi (refl_right z.1 i) hai ▸ mem_line_right_of_mem (hEq ▸ hc_av) hai)
  have hcj : c ≠ j := fun hEq => not_zj_of_zi a.1 ha_zi haz
    (line_eq_of_mem hv_zj (refl_right z.1 j) hvj ▸ mem_line_left_of_mem (hEq ▸ hc_av) hvj)
  have hcb : c ≠ b.1 := fun hEq => hc_not_A (hEq ▸ b.2)
  have hcb_ne_zi : line c b.1 ≠ line z.1 i := fun hEq =>
    not_zi_of_ij c hc_ij hci (hEq ▸ refl_left c b.1)
  obtain ⟨p_x, hp_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨c, b.1, hcb, rfl⟩ hLzi (hP₀.1 c (hij_sub hc_ij) b.1 (hzj_sub hb_zj)) hzi_sub hcb_ne_zi
  have hp_cb : p_x ∈ line c b.1 := (hp_inter ▸ Set.mem_singleton p_x).1
  have hp_zi : p_x ∈ line z.1 i := (hp_inter ▸ Set.mem_singleton p_x).2
  have hpi : p_x ≠ i := fun hEq => not_ij_of_zj b.1 hb_zj hbj
    (line_eq_of_mem hc_ij (refl_left i j) hci ▸ mem_line_right_of_mem (hEq ▸ hp_cb) hci)
  have hpz : p_x ≠ z.1 := fun hEq => not_zj_of_ij c hc_ij hcj
    (line_eq_of_mem hb_zj (refl_left z.1 j) hbz ▸ mem_line_left_of_mem (hEq ▸ hp_cb) hbz)
  have hpA : p_x ∈ A := by
    by_contra hp_not
    have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
      (show z.1 ∉ (Set.univ \ A) from fun h => h.2 z.2)
      (show u.1 ∉ (Set.univ \ A) from fun h => h.2 u.2)
    exact hpi (hsub ⟨hq_a.line_zi_eq_zu ▸ hp_zi, trivial, hp_not⟩
      ⟨hq_a.i_mem_line_zu, trivial, hi⟩)
  set p : A := ⟨p_x, hpA⟩
  have hub : u.1 ≠ b.1 := fun hEq => not_zj_of_zi u.1 hu_zi huz (hEq ▸ hb_zj)
  have hub_ne_ij : line u.1 b.1 ≠ line i j := fun hEq =>
    not_ij_of_zi u.1 hu_zi hui (hEq ▸ refl_left u.1 b.1)
  obtain ⟨d, hd_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨u.1, b.1, hub, rfl⟩ hLij (hP₀.1 u.1 (hzi_sub hu_zi) b.1 (hzj_sub hb_zj)) hij_sub hub_ne_ij
  have hd_ub : d ∈ line u.1 b.1 := (hd_inter ▸ Set.mem_singleton d).1
  have hd_ij : d ∈ line i j := (hd_inter ▸ Set.mem_singleton d).2
  have hd_not_A : d ∉ A := (hij_H hd_ij).2
  have hdi : d ≠ i := fun hEq => not_zi_of_zj b.1 hb_zj hbz
    (line_eq_of_mem hu_zi (refl_right z.1 i) hui ▸ mem_line_right_of_mem (hEq ▸ hd_ub) hui)
  have hdj : d ≠ j := fun hEq => not_zj_of_zi u.1 hu_zi huz
    (line_eq_of_mem hb_zj (refl_right z.1 j) hbj ▸ mem_line_left_of_mem (hEq ▸ hd_ub) hbj)
  have had : a.1 ≠ d := fun hEq => hd_not_A (hEq ▸ a.2)
  have had_ne_zj : line a.1 d ≠ line z.1 j := fun hEq =>
    not_zj_of_zi a.1 ha_zi haz (hEq ▸ refl_left a.1 d)
  obtain ⟨q_x, hq_inter⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
    ⟨a.1, d, had, rfl⟩ hLzj (hP₀.1 a.1 (hzi_sub ha_zi) d (hij_sub hd_ij)) hzj_sub had_ne_zj
  have hq_ad : q_x ∈ line a.1 d := (hq_inter ▸ Set.mem_singleton q_x).1
  have hq_zj : q_x ∈ line z.1 j := (hq_inter ▸ Set.mem_singleton q_x).2
  have hqj : q_x ≠ j := fun hEq => not_ij_of_zi a.1 ha_zi hai
    (line_eq_of_mem hd_ij (refl_right i j) hdj ▸ mem_line_left_of_mem (hEq ▸ hq_ad) hdj)
  have hqz : q_x ≠ z.1 := fun hEq => not_zi_of_ij d hd_ij hdi
    (line_eq_of_mem ha_zi (refl_left z.1 i) haz ▸ mem_line_right_of_mem (hEq ▸ hq_ad) haz)
  have hqA : q_x ∈ A := by
    by_contra hq_not
    have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
      (show z.1 ∉ (Set.univ \ A) from fun h => h.2 z.2)
      (show v.1 ∉ (Set.univ \ A) from fun h => h.2 v.2)
    exact hqj (hsub ⟨hline_zv_eq.symm ▸ hq_zj, trivial, hq_not⟩
      ⟨hline_zv_eq.symm ▸ refl_right z.1 j, trivial, hj⟩)
  set q : A := ⟨q_x, hqA⟩
  -- Line perspectivities `U, V, P, Q` in `X` to find `w = V(u) ∈ line i j` with `(w, q) ∈ P`.
  have hP₀_ij_zj : flatHull (line i j ∪ line z.1 j) = P₀ := by
    apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hij_sub hzj_sub))
    refine flatHull_minimal (isFlat_flatHull _) ?_
    rintro t (rfl | ht)
    · exact subset_flatHull _ (Or.inr (refl_right z.1 t))
    · exact (isFlat_flatHull _) z.1 (subset_flatHull _ (Or.inr (refl_left z.1 j)))
        i (subset_flatHull _ (Or.inl (refl_left i j))) ht
  have hP₀_zi_ij : flatHull (line z.1 i ∪ line i j) = P₀ := by
    apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hzi_sub hij_sub))
    refine flatHull_minimal (isFlat_flatHull _) ?_
    rintro t (rfl | ht)
    · exact subset_flatHull _ (Or.inr (refl_right i t))
    · exact subset_flatHull _ (Or.inl ht)
  have hcop_ij_zj : Coplanar (line i j) (line z.1 j) :=
    ⟨hLij, hLzj, by rw [← rank_flatHull, hP₀_ij_zj]; exact le_of_eq hP₀.2⟩
  have hcop_zi_ij : Coplanar (line z.1 i) (line i j) :=
    ⟨hLzi, hLij, by rw [← rank_flatHull, hP₀_zi_ij]; exact le_of_eq hP₀.2⟩
  set U := centralProjRel (line i j) (line z.1 j) u.1
  set V := centralProjRel (line z.1 i) (line i j) v.1
  set P := centralProjRel (line i j) (line z.1 j) p.1
  set Q := centralProjRel (line z.1 i) (line i j) q.1
  obtain ⟨hU, hU_dom, hU_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_ij_zj
    (hP₀_ij_zj.symm ▸ hzi_sub hu_zi) (not_ij_of_zi u.1 hu_zi hui) (not_zj_of_zi u.1 hu_zi huz)
  obtain ⟨hV, hV_dom, hV_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zi_ij
    (hP₀_zi_ij.symm ▸ hzj_sub hv_zj) (not_zi_of_zj v.1 hv_zj hvz) (not_ij_of_zj v.1 hv_zj hvj)
  obtain ⟨hP, hP_dom, hP_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_ij_zj
    (hP₀_ij_zj.symm ▸ hzi_sub hp_zi) (not_ij_of_zi p.1 hp_zi hpi) (not_zj_of_zi p.1 hp_zi hpz)
  obtain ⟨hQ, hQ_dom, hQ_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop_zi_ij
    (hP₀_zi_ij.symm ▸ hzj_sub hq_zj) (not_zi_of_zj q.1 hq_zj hqz) (not_ij_of_zj q.1 hq_zj hqj)
  have hPV : IsLineProjectivity (relComp P V) :=
    hP.isLinePerspectivity.isLineProjectivity.comp
      hV.isLinePerspectivity.isLineProjectivity (hV_rng.trans hP_dom.symm)
  have hUQ : IsLineProjectivity (relComp U Q) :=
    hU.isLinePerspectivity.isLineProjectivity.comp
      hQ.isLinePerspectivity.isLineProjectivity (hQ_rng.trans hU_dom.symm)
  have hVz : (z.1, j) ∈ V := ⟨refl_left z.1 i, refl_right i j,
    by rw [line_comm]; exact mem_line_right_of_mem hv_zj hvz.symm⟩
  have hVa : (a.1, c) ∈ V := ⟨ha_zi, hc_ij, line_comm a.1 v.1 ▸ hc_av⟩
  have hVi : (i, i) ∈ V := centralProjRel_self_of_mem_inter ⟨refl_right z.1 i, refl_left i j⟩
  have hPj : (j, j) ∈ P := centralProjRel_self_of_mem_inter ⟨refl_right i j, refl_right z.1 j⟩
  have hPc : (c, b.1) ∈ P := ⟨hc_ij, hb_zj, by
    have hpc : p.1 ≠ c := fun hEq => hc_not_A (hEq ▸ p.2)
    rw [line_comm]; exact mem_line_right_of_mem hp_cb hpc.symm⟩
  have hPi : (i, z.1) ∈ P := ⟨refl_left i j, refl_left z.1 j, mem_line_left_of_mem' hp_zi hpi⟩
  have hQz : (z.1, j) ∈ Q := ⟨refl_left z.1 i, refl_right i j,
    by rw [line_comm]; exact mem_line_right_of_mem hq_zj hqz.symm⟩
  have hQa : (a.1, d) ∈ Q := ⟨ha_zi, hd_ij, by
    have hqa : q.1 ≠ a.1 := fun hEq => not_zj_of_zi a.1 ha_zi haz (hEq ▸ hq_zj)
    rw [line_comm]; exact mem_line_right_of_mem hq_ad hqa.symm⟩
  have hQi : (i, i) ∈ Q := centralProjRel_self_of_mem_inter ⟨refl_right z.1 i, refl_left i j⟩
  have hUj : (j, j) ∈ U := centralProjRel_self_of_mem_inter ⟨refl_right i j, refl_right z.1 j⟩
  have hUd : (d, b.1) ∈ U := ⟨hd_ij, hb_zj, by
    have hud : u.1 ≠ d := fun hEq => hd_not_A (hEq ▸ u.2)
    exact mem_line_right_of_mem hd_ub hud⟩
  have hUi : (i, z.1) ∈ U := ⟨refl_left i j, refl_left z.1 j, mem_line_left_of_mem' hu_zi hui⟩
  have hPV_rng : Prod.snd '' relComp P V = line z.1 j :=
    hPV.rng_eq_line hzj ⟨i, hVi, hPi⟩ ⟨j, hVz, hPj⟩
  have hUQ_rng : Prod.snd '' relComp U Q = line z.1 j :=
    hUQ.rng_eq_line hzj ⟨i, hQi, hUi⟩ ⟨j, hQz, hUj⟩
  have hmid : Prod.snd '' relComp P V = Prod.fst '' relInv (relComp U Q) := by
    have hInvDom : Prod.fst '' relInv (relComp U Q) = Prod.snd '' relComp U Q := by
      ext t; simp only [Set.mem_image, relInv, Set.mem_ofPred_eq, Prod.exists]
      exact ⟨fun ⟨s, r, h, hEq⟩ => ⟨r, s, h, hEq⟩, fun ⟨r, s, h, hEq⟩ => ⟨s, r, h, hEq⟩⟩
    rw [hInvDom, hPV_rng, hUQ_rng]
  have hR : IsLineProjectivity (relComp (relInv (relComp U Q)) (relComp P V)) :=
    hUQ.relInv.comp hPV hmid
  have hPap_zuai : IsPappianQuad z.1 u.1 a.1 i :=
    (α.2.1.isPappianQuad_of_mem hPS hau_mem).swap_vu hPS haz hai
  have hRu : (u.1, u.1) ∈ relComp (relInv (relComp U Q)) (relComp P V) :=
    (isPappianQuad_iff_fix hPS hPap_zuai.1).mp hPap_zuai _ hR
      ⟨j, ⟨j, hVz, hPj⟩, ⟨j, hQz, hUj⟩⟩
      ⟨b.1, ⟨c, hVa, hPc⟩, ⟨d, hQa, hUd⟩⟩
      ⟨z.1, ⟨i, hVi, hPi⟩, ⟨i, hQi, hUi⟩⟩
  obtain ⟨⟨u₁, r⟩, hQu, hu₁⟩ : u.1 ∈ Prod.fst '' Q := hQ_dom ▸ hu_zi
  have hr_ij : r ∈ line i j := hQ_rng ▸ ⟨(u₁, r), hQu, rfl⟩
  have hUr : (r, q.1) ∈ U := ⟨hr_ij, hq_zj, by
    have hru : r ≠ u.1 := fun hEq => (hij_H hr_ij).2 (hEq ▸ u.2)
    have hQu' : (u.1, r) ∈ Q := hu₁ ▸ hQu
    exact mem_line_left_of_mem hQu'.2.2 hru.symm⟩
  rcases hRu with ⟨y, ⟨w, hVw, hPw⟩, hUQy⟩
  have hyq : y = q.1 := hUQ.1.1 u.1 y q.1 hUQy ⟨r, hu₁ ▸ hQu, hUr⟩
  have hPwq : (w, q.1) ∈ P := hyq ▸ hPw
  have hw_ij : w ∈ line i j := hV_rng ▸ ⟨(u.1, w), hVw, rfl⟩
  have hw_not_A : w ∉ A := (hij_H hw_ij).2
  -- Now use `affEquiv_of_horizon_center` with centers `d`, `c`, `w` in `H`!
  have hzuA : z ≠ u := Subtype.coe_ne_coe.mp huz.symm
  have hzaA : z ≠ a := Subtype.coe_ne_coe.mp haz.symm
  have hline_ne : line z u ≠ line z b := fun hEq => by
    have hb_zuA : b ∈ line z u := hEq.symm ▸ refl_right z b
    rw [line_subliner_eq_preimage] at hb_zuA
    exact not_zi_of_zj b.1 hb_zj hbz (hq_a.line_zi_eq_zu ▸ hb_zuA)
  have hline_ne2 : line z v ≠ line z a := fun hEq => by
    have hv_zaA : v ∈ line z a := hEq ▸ refl_right z v
    rw [line_subliner_eq_preimage] at hv_zaA
    exact not_zi_of_zj v.1 hv_zj hvz (line_eq_of_mem (refl_left z.1 i) ha_zi haz.symm ▸ hv_zaA)
  have hline_ne3 : line z u ≠ line z v := fun hEq => by
    have hv_zuA : v ∈ line z u := hEq.symm ▸ refl_right z v
    rw [line_subliner_eq_preimage] at hv_zuA
    exact not_zi_of_zj v.1 hv_zj hvz (hq_a.line_zi_eq_zu ▸ hv_zuA)
  have hAff_D : AffEquiv z a u z q b :=
    affEquiv_of_horizon_center hPC hAffSp hd_not_A hzuA hbzA.symm
    ((line_subliner_eq_preimage z u).symm ▸ hq_a.2)
    ((line_subliner_eq_preimage z b).symm ▸
      (line_eq_of_mem (refl_left z.1 j) hb_zj hbz.symm ▸ hq_zj))
    hline_ne (by
      have hqd : q.1 ≠ a.1 := fun h => not_zj_of_zi a.1 ha_zi haz (h ▸ hq_zj)
      exact mem_line_right_of_mem hq_ad hqd.symm) hd_ub
  have hAff_C : AffEquiv z b v z p a := affEquiv_of_horizon_center hPC hAffSp hc_not_A hzvA hzaA
    hb_zv ((line_subliner_eq_preimage z a).symm ▸
      (line_eq_of_mem (refl_left z.1 i) ha_zi haz.symm ▸ hp_zi))
    hline_ne2 (by
      have hbp : b.1 ≠ p.1 := fun h => not_zi_of_zj b.1 hb_zj hbz (h ▸ hp_zi)
      exact mem_line_left_of_mem hp_cb hbp) (line_comm a.1 v.1 ▸ hc_av)
  have hAff_W : AffEquiv z p u z q v := affEquiv_of_horizon_center hPC hAffSp hw_not_A hzuA hzvA
    ((line_subliner_eq_preimage z u).symm ▸ (hq_a.line_zi_eq_zu ▸ hp_zi))
    ((line_subliner_eq_preimage z v).symm ▸ (hline_zv_eq.symm ▸ hq_zj))
    hline_ne3 (by
      have hpq : p.1 ≠ q.1 := fun h => not_zj_of_zi p.1 hp_zi hpz (h ▸ hq_zj)
      exact mem_line_right_of_mem hPwq.2.2 hpq) (line_comm v.1 u.1 ▸ hVw.2.2)
  -- Conclude `portionMul (portion z a u) β = portion z q v =
  -- portion z p u = portionMul β (portion z a u)`.
  have hq_mem_α : (z, q, b) ∈ (psiA hPC hAffSp α).1 := by
    rw [hα_psi]
    exact ⟨⟨hbzA.symm, (line_subliner_eq_preimage z b).symm ▸
      (line_eq_of_mem (refl_left z.1 j) hb_zj hbz.symm ▸ hq_zj)⟩, hAff_D.symm hAffSp⟩
  have hp_mem_β : (z, p, a) ∈ β := by
    rw [← hβ_eq']
    exact ⟨⟨hzaA, (line_subliner_eq_preimage z a).symm ▸
      (line_eq_of_mem (refl_left z.1 i) ha_zi haz.symm ▸ hp_zi)⟩, hAff_C.symm hAffSp⟩
  have ha_mem_α : (z, a, u) ∈ (psiA hPC hAffSp α).1 := by
    rw [hα_psi]
    exact mem_portion_self hAffSp ⟨hzuA, (line_subliner_eq_preimage z u).symm ▸ hq_a.2⟩
  have hβ : IsPortion β := hβ_eq' ▸ ⟨z, b, v, hlt_b, rfl⟩
  rw [portionMul_eq_proportion_aux hAffSp (psiA hPC hAffSp α).2 hβ hq_mem_α hb_mem,
      portionMul_eq_proportion_aux_right hAffSp hβ (psiA hPC hAffSp α).2 hp_mem_β ha_mem_α]
  exact (portion_eq_portion_iff hAffSp
    ⟨hzvA, (line_subliner_eq_preimage z v).symm ▸ (hline_zv_eq.symm ▸ hq_zj)⟩
    ⟨hzuA, (line_subliner_eq_preimage z u).symm ▸ (hq_a.line_zi_eq_zu ▸ hp_zi)⟩).mpr
    (hAff_W.symm hAffSp)
where
  portionMul_eq_proportion_aux (hAffSp : IsAffineSpace A) {s p : Set (A × A × A)}
      (hs : IsScalar s) (hp : IsPortion p) {o x y u : A}
      (h1 : (o, x, y) ∈ s) (h2 : (o, y, u) ∈ p) : portionMul s p = portion o x u :=
    portionMul_eq_portion hAffSp hs.isPortion hp (Or.inl hs) h1 h2
  portionMul_eq_proportion_aux_right (hAffSp : IsAffineSpace A) {p s : Set (A × A × A)}
      (hp : IsPortion p) (hs : IsScalar s) {o x y u : A}
      (h1 : (o, x, y) ∈ p) (h2 : (o, y, u) ∈ s) : portionMul p s = portion o x u :=
    portionMul_eq_portion hAffSp hp hs.isPortion (Or.inr hs) h1 h2

/-! ### Lemma 24.6.6 and Theorem 24.6.11 -/

/-- Lemma 24.6.6: Analytic-geometry criterion for parallelism of `line u v` and `line a b`
in a Desarguesian affine space when `portion z a u` lies in the center of `ℝ_A`. -/
theorem lemma_24_6_6 {A : Type u} [Liner A]
    (hAffSp : IsAffineSpace A) (hDes : IsDesarguesian A)
    {P : Set A} (hP : IsPlane P) {z u v o p q a b : A} {Λ : Set A}
    (hzP : z ∈ P) (huP : u ∈ P) (hvP : v ∈ P)
    (hoP : o ∈ P) (hpP : p ∈ P) (hqP : q ∈ P)
    (hTzuv : IsTriangle z u v) (hTopq : IsTriangle o p q)
    (hz_pq : z ∈ line p q)
    (hzu_op : line z u ∩ line o p = ∅) (hzv_oq : line z v ∩ line o q = ∅)
    (hΛ : IsLine Λ) (hΛP : Λ ⊆ P)
    (hΛ_op : Λ ∩ line o p = {o}) (hΛ_oq : Λ ∩ line o q = {o})
    (hpara1 : AreParaconcurrent ({Λ, line p u, line q v} : Set (Set A)))
    (ha_zu : a ∈ line z u) (haz : a ≠ z)
    (hb_zv : b ∈ line z v)
    (hpara2 : AreParaconcurrent ({Λ, line p a, line q b} : Set (Set A)))
    (hcenter : ∀ β : Set (A × A × A), IsScalar β →
      portionMul (portion z a u) β = portionMul β (portion z a u)) :
    IsParallel (line u v) (line a b) := by
  have hTh : IsThalesian A :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  let := thalesianScalarDivisionRing hAffSp hTh
  let := funVectorAddCommGroup hAffSp hTh
  let := funVectorModule hAffSp hTh
  have hall : ∀ x y : A, IsFunVector (vec x y) := fun x y =>
    ((isThalesian_vectors_tfae hAffSp).out 1 2 rfl rfl).mp hTh (vec x y) ⟨x, y, rfl⟩
  let V : A → A → FunVector A := fun x y => ⟨vec x y, hall x y⟩
  have hV_add : ∀ x y w : A, V x y + V y w = V x w := fun x y w =>
    Subtype.ext (vecAdd_vec hAffSp (hall x y) (hall y w))
  have hV_sub : ∀ x y : A, V o y - V o x = V x y := fun x y => by
    rw [sub_eq_iff_eq_add, add_comm, hV_add]
  have hV_zero : ∀ x : A, V x x = 0 := fun x => Subtype.ext (zeroVec_eq_vec hAffSp x).symm
  have hV_eq_zero : ∀ x y : A, V x y = 0 → x = y := fun x y h => by
    have hmem : (x, y) ∈ (V x y).1 := mem_vec_self hAffSp x y
    rw [h] at hmem
    exact hmem
  -- Basis vectors `e₁ = V o p` and `e₂ = V o q` are linearly independent over `Scalar A`.
  set e₁ : FunVector A := V o p
  set e₂ : FunVector A := V o q
  have hlin_ind : ∀ s₁ s₂ : Scalar A, s₁ • e₁ + s₂ • e₂ = 0 → s₁ = 0 ∧ s₂ = 0 := by
    intro s₁ s₂ hEq
    by_cases hs₂ : s₂ = 0
    · subst hs₂
      simp only [zero_smul, add_zero] at hEq
      by_cases hs₁ : s₁ = 0
      · exact ⟨hs₁, rfl⟩
      · exfalso
        have he₁0 : e₁ = 0 := by
          have := congrArg (fun w : FunVector A => s₁⁻¹ • w) hEq
          simp only [smul_smul, inv_mul_cancel₀ hs₁, one_smul, smul_zero] at this
          exact this
        exact hTopq.ne_ab (hV_eq_zero o p he₁0)
    · exfalso
      have he₂_eq : e₂ = (-s₂⁻¹ * s₁) • e₁ := by
        have h1 : s₂ • e₂ = (-s₁) • e₁ := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hEq
        have := congrArg (fun w : FunVector A => s₂⁻¹ • w) h1
        simp only [smul_smul, inv_mul_cancel₀ hs₂, one_smul] at this
        rw [this, mul_neg, neg_mul]
      have hq_op : q ∈ line o p :=
        L_of_eq_scalarVecMul hAffSp (-s₂⁻¹ * s₁).2 (congrArg Subtype.val he₂_eq)
      exact hTopq.not_mem_line_ab hq_op
  have hcoord_uniq : ∀ x₁ x₂ y₁ y₂ : Scalar A,
      x₁ • e₁ + x₂ • e₂ = y₁ • e₁ + y₂ • e₂ → x₁ = y₁ ∧ x₂ = y₂ := by
    intro x₁ x₂ y₁ y₂ h
    have hsub : (x₁ - y₁) • e₁ + (x₂ - y₂) • e₂ = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, h, sub_self]
    have ⟨h1, h2⟩ := hlin_ind (x₁ - y₁) (x₂ - y₂) hsub
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  -- Every point `x ∈ P` has coordinates `(x₁, x₂)` with `V o x = x₁ • e₁ + x₂ • e₂`.
  have hP_eq : P = flatHull ({o, p, q} : Set A) :=
    plane_eq_flatHull_triple hAffSp.isKRanked_three hP hoP hpP hTopq.ne_ab hqP hTopq.not_mem_line_ab
  have exists_coords : ∀ x ∈ P, ∃ x₁ x₂ : Scalar A, V o x = x₁ • e₁ + x₂ • e₂ := by
    intro x hx
    rw [hP_eq, flatHull_eq_linearComb_of_isDesarguesian hAffSp hDes
      (show o ∈ ({o, p, q} : Set A) from Set.mem_insert o _)] at hx
    rcases hx with ⟨c, hc⟩
    have hp_mem : p ∈ (({o, p, q} : Set A) \ {o}) :=
      ⟨Set.mem_insert_of_mem o (Set.mem_insert p _), hTopq.ne_ab.symm⟩
    have hq_mem : q ∈ (({o, p, q} : Set A) \ {o}) :=
      ⟨Set.mem_insert_of_mem o (Set.mem_insert_of_mem p (Set.mem_singleton q)), hTopq.ne_ac.symm⟩
    refine ⟨c ⟨p, hp_mem⟩, c ⟨q, hq_mem⟩, ?_⟩
    have hEq : V o x = c.sum (fun b r => r • V o b.1) := Subtype.ext (congrArg Subtype.val hc)
    classical
    have : Fintype ↑(({o, p, q} : Set A) \ {o}) :=
      ((Set.toFinite ({o, p, q} : Set A)).sdiff).fintype
    rw [hEq, Finsupp.sum_fintype]
    · have huniv : (Finset.univ : Finset (({o, p, q} : Set A) \ {o} : Set A)) =
          {⟨p, hp_mem⟩, ⟨q, hq_mem⟩} := by
        ext ⟨t, ht1, ht2⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases ht1 with rfl | rfl | rfl
        · exact absurd rfl ht2
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [huniv, Finset.sum_pair (by intro h; exact hTopq.ne_bc (congrArg Subtype.val h))]
    · intro _; exact zero_smul _ _
  -- Coordinates of `z, u, v, a, b` and slope `λ` of `Λ`.
  obtain ⟨z₁, z₂, hz_c⟩ := exists_coords z hzP
  obtain ⟨u₁, u₂, hu_c⟩ := exists_coords u huP
  obtain ⟨v₁, v₂, hv_c⟩ := exists_coords v hvP
  have haP : a ∈ P := hP.1 z hzP u huP ha_zu
  have hbP : b ∈ P := hP.1 z hzP v hvP hb_zv
  obtain ⟨a₁, a₂, ha_c⟩ := exists_coords a haP
  obtain ⟨b₁, b₂, hb_c⟩ := exists_coords b hbP
  -- Claim 24.6.7: `z ∈ line p q` implies `z₁ + z₂ = 1`.
  have hz_sum : z₁ + z₂ = 1 := by
    have ⟨s, hs, hvec⟩ :=
      (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes p z q |>.mp hz_pq
    set σ : Scalar A := ⟨s, hs⟩
    have h1 : V o z = (1 - σ) • e₁ + σ • e₂ := by
      have : V p z = σ • V p q := Subtype.ext hvec
      rw [← hV_add o p z, this, ← hV_sub p q, smul_sub, sub_smul, one_smul]
      abel
    have ⟨h_eq1, h_eq2⟩ := hcoord_uniq z₁ z₂ (1 - σ) σ (hz_c.symm.trans h1)
    rw [h_eq1, h_eq2, sub_add_cancel]
  -- `z₁ ≠ 0` and `z₂ ≠ 0` (since `z ∉ line o q` and `z ∉ line o p`).
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hz_c
    have hz_oq : z ∈ line o q :=
      L_of_eq_scalarVecMul hAffSp z₂.2 (congrArg Subtype.val hz_c)
    exact not_mem_of_inter_eq_empty hzv_oq (refl_left z v) hz_oq
  have hz₂_ne : z₂ ≠ 0 := by
    intro h0; rw [h0, zero_smul, add_zero] at hz_c
    have hz_op : z ∈ line o p :=
      L_of_eq_scalarVecMul hAffSp z₁.2 (congrArg Subtype.val hz_c)
    exact not_mem_of_inter_eq_empty hzu_op (refl_left z u) hz_op
  -- Parallelism `line z u ∥ line o p` gives `u₂ = z₂` and `a₂ = z₂`;
  -- `line z v ∥ line o q` gives `v₁ = z₁` and `b₁ = z₁`.
  have hzu_par : IsParallel (line z u) (line o p) :=
    (isParallel_lines_iff hAffSp.isKRanked_three ⟨z, u, hTzuv.ne_ab, rfl⟩
      ⟨o, p, hTopq.ne_ab, rfl⟩).mpr ⟨by
        calc rank (line z u ∪ line o p) ≤ rank P :=
              rank_mono (Set.union_subset (hP.1 z hzP u huP) (hP.1 o hoP p hpP))
          _ = 3 := hP.2, Or.inr hzu_op⟩
  have hzv_par : IsParallel (line z v) (line o q) :=
    (isParallel_lines_iff hAffSp.isKRanked_three ⟨z, v, hTzuv.ne_ac, rfl⟩
      ⟨o, q, hTopq.ne_ac, rfl⟩).mpr ⟨by
        calc rank (line z v ∪ line o q) ≤ rank P :=
              rank_mono (Set.union_subset (hP.1 z hzP v hvP) (hP.1 o hoP q hqP))
          _ = 3 := hP.2, Or.inr hzv_oq⟩
  have mem_zu_y : ∀ t ∈ line z u, ∀ t₁ t₂ : Scalar A, V o t = t₁ • e₁ + t₂ • e₂ → t₂ = z₂ := by
    intro t ht t₁ t₂ ht_c
    have hpar_zt : IsSubparallel (line z t) (line o p) :=
      fun x hx => Set.Subset.trans (isFlat_line z u z (refl_left z u) t ht)
        (hzu_par.1 x (isFlat_line z u z (refl_left z u) t ht hx))
    have hsub : VecSubparallelFlat (vec z t) (line o p) :=
      (vecSubparallelFlat_iff_exists hAffSp ⟨z, t, rfl⟩ (isFlat_line o p)).mpr
        ⟨(z, t), mem_vec_self hAffSp z t, hpar_zt⟩
    have ⟨w, hw_op, hvec_w⟩ : ∃ w ∈ line o p, (V z t).1 = vec o w := by
      have := flatSubmodule_eq_radiusVec hAffSp (isFlat_line o p) (refl_left o p)
      exact (Set.ext_iff.mp this (V z t)).mp hsub
    obtain ⟨r, hr, hvec_r⟩ :=
      (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes o w p |>.mp hw_op
    have hV_zt : V z t = (⟨r, hr⟩ : Scalar A) • e₁ := Subtype.ext (hvec_w.trans hvec_r)
    have h1 : V o t = (z₁ + ⟨r, hr⟩) • e₁ + z₂ • e₂ := by
      rw [← hV_add o z t, hz_c, hV_zt, add_smul]; abel
    exact (hcoord_uniq t₁ t₂ (z₁ + ⟨r, hr⟩) z₂ (ht_c.symm.trans h1)).2
  have mem_zv_x : ∀ t ∈ line z v, ∀ t₁ t₂ : Scalar A, V o t = t₁ • e₁ + t₂ • e₂ → t₁ = z₁ := by
    intro t ht t₁ t₂ ht_c
    have hpar_zt : IsSubparallel (line z t) (line o q) :=
      fun x hx => Set.Subset.trans (isFlat_line z v z (refl_left z v) t ht)
        (hzv_par.1 x (isFlat_line z v z (refl_left z v) t ht hx))
    have hsub : VecSubparallelFlat (vec z t) (line o q) :=
      (vecSubparallelFlat_iff_exists hAffSp ⟨z, t, rfl⟩ (isFlat_line o q)).mpr
        ⟨(z, t), mem_vec_self hAffSp z t, hpar_zt⟩
    have ⟨w, hw_oq, hvec_w⟩ : ∃ w ∈ line o q, (V z t).1 = vec o w := by
      have := flatSubmodule_eq_radiusVec hAffSp (isFlat_line o q) (refl_left o q)
      exact (Set.ext_iff.mp this (V z t)).mp hsub
    obtain ⟨r, hr, hvec_r⟩ :=
      (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes o w q |>.mp hw_oq
    have hV_zt : V z t = (⟨r, hr⟩ : Scalar A) • e₂ := Subtype.ext (hvec_w.trans hvec_r)
    have h1 : V o t = z₁ • e₁ + (z₂ + ⟨r, hr⟩) • e₂ := by
      rw [← hV_add o z t, hz_c, hV_zt, add_smul]; abel
    exact (hcoord_uniq t₁ t₂ z₁ (z₂ + ⟨r, hr⟩) (ht_c.symm.trans h1)).1
  have hu₂_eq : u₂ = z₂ := mem_zu_y u (refl_right z u) u₁ u₂ hu_c
  have ha₂_eq : a₂ = z₂ := mem_zu_y a ha_zu a₁ a₂ ha_c
  have hv₁_eq : v₁ = z₁ := mem_zv_x v (refl_right z v) v₁ v₂ hv_c
  have hb₁_eq : b₁ = z₁ := mem_zv_x b hb_zv b₁ b₂ hb_c
  -- Slope `λ` of `Λ`: pick `l ∈ Λ \ {o}`,
  -- write `V o l = l₁ • e₁ + l₂ • e₂`, `l₁ ≠ 0`, `λ := l₁⁻¹ * l₂`.
  have ho_Λ : o ∈ Λ := (hΛ_op ▸ Set.mem_singleton o).1
  obtain ⟨l, hl_Λ, hlo⟩ := hΛ.exists_ne o
  obtain ⟨l₁, l₂, hl_c⟩ := exists_coords l (hΛP hl_Λ)
  have hl₁_ne : l₁ ≠ 0 := by
    intro h0; rw [h0, zero_smul, zero_add] at hl_c
    have hl_oq : l ∈ line o q := L_of_eq_scalarVecMul hAffSp l₂.2 (congrArg Subtype.val hl_c)
    have : l ∈ Λ ∩ line o q := ⟨hl_Λ, hl_oq⟩
    rw [hΛ_oq] at this; exact hlo (Set.mem_singleton_iff.mp this)
  set lam : Scalar A := l₁⁻¹ * l₂
  have hΛ_coords : ∀ x ∈ Λ, ∃ s : Scalar A, V o x = s • e₁ + (s * lam) • e₂ := by
    intro x hx
    have hx_ol : x ∈ line o l := hΛ.line_eq ho_Λ hl_Λ hlo.symm ▸ hx
    obtain ⟨r, hr, hvec⟩ :=
      (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes o x l |>.mp hx_ol
    refine ⟨⟨r, hr⟩ * l₁, ?_⟩
    have hVx : V o x = (⟨r, hr⟩ : Scalar A) • V o l := Subtype.ext hvec
    rw [hVx, hl_c, smul_add, smul_smul, smul_smul, mul_assoc, mul_inv_cancel_left₀ hl₁_ne]
  -- Claim 24.6.9 (generalized for any `(u', v')` with `u'_2 = z₂`, `v'_1 = z₁`,
  -- and `AreParaconcurrent {Λ, line p u', line q v'}`):
  have claim_24_6_9 : ∀ (u' v' : A) (u'₁ v'₂ : Scalar A),
      V o u' = u'₁ • e₁ + z₂ • e₂ → V o v' = z₁ • e₁ + v'₂ • e₂ →
      AreParaconcurrent ({Λ, line p u', line q v'} : Set (Set A)) →
      v'₂ - z₂ = z₁ * lam * z₂⁻¹ * (u'₁ - z₁) := by
    intro u' v' u'₁ v'₂ hu'_c hv'_c hpara
    rcases hpara with hpar | hconc
    · -- Parallel case: `line p u' ∥ Λ` and `line q v' ∥ Λ`.
      have hpar_pu : IsParallel (line p u') Λ :=
        hpar.2 (line p u') (by simp) Λ (by simp)
      have hpar_qv : IsParallel (line q v') Λ :=
        hpar.2 (line q v') (by simp) Λ (by simp)
      have hpu_sub : VecSubparallelFlat (vec p u') Λ :=
        (vecSubparallelFlat_iff_exists hAffSp ⟨p, u', rfl⟩ (isFlat_of_isLine hΛ)).mpr
          ⟨(p, u'), mem_vec_self hAffSp p u', hpar_pu.1⟩
      have ⟨w₁, hw₁_Λ, hw₁_eq⟩ : ∃ w₁ ∈ Λ, (V p u').1 = vec o w₁ := by
        have := flatSubmodule_eq_radiusVec hAffSp (isFlat_of_isLine hΛ) ho_Λ
        exact (Set.ext_iff.mp this (V p u')).mp hpu_sub
      obtain ⟨s₁, hs₁⟩ := hΛ_coords w₁ hw₁_Λ
      have hV_pu : V p u' = (u'₁ - 1) • e₁ + z₂ • e₂ := by
        rw [← hV_sub p u', hu'_c, sub_smul, one_smul]; abel
      have ⟨hs₁_1, hs₁_2⟩ := hcoord_uniq (u'₁ - 1) z₂ s₁ (s₁ * lam)
        (hV_pu.symm.trans ((Subtype.ext hw₁_eq).trans hs₁))
      have hqv_sub : VecSubparallelFlat (vec q v') Λ :=
        (vecSubparallelFlat_iff_exists hAffSp ⟨q, v', rfl⟩ (isFlat_of_isLine hΛ)).mpr
          ⟨(q, v'), mem_vec_self hAffSp q v', hpar_qv.1⟩
      have ⟨w₂, hw₂_Λ, hw₂_eq⟩ : ∃ w₂ ∈ Λ, (V q v').1 = vec o w₂ := by
        have := flatSubmodule_eq_radiusVec hAffSp (isFlat_of_isLine hΛ) ho_Λ
        exact (Set.ext_iff.mp this (V q v')).mp hqv_sub
      obtain ⟨s₂, hs₂⟩ := hΛ_coords w₂ hw₂_Λ
      have hV_qv : V q v' = z₁ • e₁ + (v'₂ - 1) • e₂ := by
        rw [← hV_sub q v', hv'_c, sub_smul, one_smul]; abel
      have ⟨hs₂_1, hs₂_2⟩ := hcoord_uniq z₁ (v'₂ - 1) s₂ (s₂ * lam)
        (hV_qv.symm.trans ((Subtype.ext hw₂_eq).trans hs₂))
      -- From `z₂ = (u'₁ - 1) * lam` and `v'₂ - 1 = z₁ * lam`, and `z₁ + z₂ = 1`:
      have h1 : (u'₁ - z₁) = z₂ * lam⁻¹ + z₂ := by
        have hlam_ne : lam ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hs₁_2; exact hz₂_ne hs₁_2
        have : u'₁ - 1 = z₂ * lam⁻¹ := by
          rw [hs₁_1, hs₁_2, mul_assoc, mul_inv_cancel₀ hlam_ne, mul_one]
        calc u'₁ - z₁ = (u'₁ - 1) + (1 - z₁) := by abel
          _ = z₂ * lam⁻¹ + z₂ := by rw [this, ← hz_sum]; abel
      have hlam_ne : lam ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hs₁_2; exact hz₂_ne hs₁_2
      calc v'₂ - z₂ = (v'₂ - 1) + (1 - z₂) := by abel
        _ = z₁ * lam + z₁ := by rw [hs₂_2, ← hs₂_1, ← hz_sum]; abel
        _ = z₁ * lam * z₂⁻¹ * (z₂ + z₂ * lam⁻¹) := by
            rw [mul_add, mul_assoc (z₁ * lam) z₂⁻¹ z₂, inv_mul_cancel₀ hz₂_ne, mul_one,
                ← mul_assoc (z₁ * lam * z₂⁻¹) z₂ lam⁻¹, mul_assoc (z₁ * lam) z₂⁻¹ z₂,
                inv_mul_cancel₀ hz₂_ne, mul_one, mul_assoc z₁ lam lam⁻¹,
                mul_inv_cancel₀ hlam_ne, mul_one]
        _ = z₁ * lam * z₂⁻¹ * (u'₁ - z₁) := by rw [h1, add_comm]
    · -- Concurrent case: common point `x` on `Λ`, `line p u'`, `line q v'`.
      obtain ⟨x, hx_all, _⟩ := hconc.2
      have hx_Λ : x ∈ Λ := hx_all Λ (by simp)
      have hx_pu : x ∈ line p u' := hx_all (line p u') (by simp)
      have hx_qv : x ∈ line q v' := hx_all (line q v') (by simp)
      obtain ⟨s, hs_c⟩ := hΛ_coords x hx_Λ
      obtain ⟨r₁, hr₁, hvec₁⟩ :=
        (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes p x u' |>.mp hx_pu
      obtain ⟨r₂, hr₂, hvec₂⟩ :=
        (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes q x v' |>.mp hx_qv
      set σ₁ : Scalar A := ⟨r₁, hr₁⟩
      set σ₂ : Scalar A := ⟨r₂, hr₂⟩
      have h1 : V o x = (1 + σ₁ * (u'₁ - 1)) • e₁ + (σ₁ * z₂) • e₂ := by
        have : V p x = σ₁ • V p u' := Subtype.ext hvec₁
        rw [← hV_add o p x, this, ← hV_sub p u', hu'_c, smul_sub, smul_add, smul_smul, smul_smul]
        simp only [add_smul, one_smul, sub_smul, mul_sub, mul_one]
        abel
      have h2 : V o x = (σ₂ * z₁) • e₁ + (1 + σ₂ * (v'₂ - 1)) • e₂ := by
        have : V q x = σ₂ • V q v' := Subtype.ext hvec₂
        rw [← hV_add o q x, this, ← hV_sub q v', hv'_c, smul_sub, smul_add, smul_smul, smul_smul]
        simp only [add_smul, one_smul, sub_smul, mul_sub, mul_one]
        abel
      have ⟨heq11, heq12⟩ := hcoord_uniq s (s * lam) (1 + σ₁ * (u'₁ - 1)) (σ₁ * z₂)
        (hs_c.symm.trans h1)
      have ⟨heq21, heq22⟩ := hcoord_uniq s (s * lam) (σ₂ * z₁) (1 + σ₂ * (v'₂ - 1))
        (hs_c.symm.trans h2)
      -- From `heq12`: `σ₁ = s * lam * z₂⁻¹`; from `heq21`: `σ₂ = s * z₁⁻¹`.
      have hσ₁ : σ₁ = s * lam * z₂⁻¹ := by
        rw [heq12, mul_assoc, mul_inv_cancel₀ hz₂_ne, mul_one]
      have hσ₂ : σ₂ = s * z₁⁻¹ := by
        rw [heq21, mul_assoc, mul_inv_cancel₀ hz₁_ne, mul_one]
      -- Substitute into `heq11` and `heq22`:
      have hs_ne : s ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_mul] at hσ₁
        rw [hσ₁, zero_mul, add_zero] at heq11
        exact one_ne_zero (h0.symm.trans heq11).symm
      have heq_A : s * (1 + lam - lam * z₂⁻¹ * (u'₁ - z₁)) = 1 := by
        have hsub1 : u'₁ - 1 = (u'₁ - z₁) - z₂ := by rw [← hz_sum]; abel
        rw [hσ₁, hsub1, mul_sub, mul_assoc (s * lam) z₂⁻¹ z₂,
          inv_mul_cancel₀ hz₂_ne, mul_one] at heq11
        have : s - s * lam * z₂⁻¹ * (u'₁ - z₁) + s * lam = 1 := by
          nth_rw 1 [heq11]; abel
        calc s * (1 + lam - lam * z₂⁻¹ * (u'₁ - z₁))
            = s + s * lam - s * lam * z₂⁻¹ * (u'₁ - z₁) := by
              rw [mul_sub, mul_add, mul_one]; simp only [mul_assoc]
          _ = 1 := by rw [← this]; abel
      have heq_B : s * (1 + lam - z₁⁻¹ * (v'₂ - z₂)) = 1 := by
        have hsub2 : v'₂ - 1 = (v'₂ - z₂) - z₁ := by rw [← hz_sum]; abel
        rw [hσ₂, hsub2, mul_sub, mul_assoc s z₁⁻¹ z₁, inv_mul_cancel₀ hz₁_ne, mul_one] at heq22
        have : s * lam - s * z₁⁻¹ * (v'₂ - z₂) + s = 1 := by
          rw [heq22]; abel
        calc s * (1 + lam - z₁⁻¹ * (v'₂ - z₂))
            = s + s * lam - s * z₁⁻¹ * (v'₂ - z₂) := by
              rw [mul_sub, mul_add, mul_one, mul_assoc]
          _ = 1 := by rw [← this]; abel
      have hcancel : lam * z₂⁻¹ * (u'₁ - z₁) = z₁⁻¹ * (v'₂ - z₂) := by
        have hEq := mul_left_cancel₀ hs_ne (heq_A.trans heq_B.symm)
        exact sub_right_inj.mp hEq
      calc v'₂ - z₂ = z₁ * (z₁⁻¹ * (v'₂ - z₂)) :=
          by rw [← mul_assoc, mul_inv_cancel₀ hz₁_ne, one_mul]
        _ = z₁ * (lam * z₂⁻¹ * (u'₁ - z₁)) := by rw [← hcancel]
        _ = z₁ * lam * z₂⁻¹ * (u'₁ - z₁) := by simp only [mul_assoc]
  have hrel1 : v₂ - z₂ = z₁ * lam * z₂⁻¹ * (u₁ - z₁) :=
    claim_24_6_9 u v u₁ v₂ (hu₂_eq ▸ hu_c) (hv₁_eq ▸ hv_c) hpara1
  have hrel2 : b₂ - z₂ = z₁ * lam * z₂⁻¹ * (a₁ - z₁) :=
    claim_24_6_9 a b a₁ b₂ (ha₂_eq ▸ ha_c) (hb₁_eq ▸ hb_c) hpara2
  -- Use `portion z a u ∈ Z(ℝ_A)` to get `V z b = σ • V z v` and hence `V a b = σ • V u v`.
  have hlt_a : IsLineTriple z a u := ⟨hTzuv.ne_ab, ha_zu⟩
  have hsc_a : IsScalar (portion z a u) :=
    ⟨z, a, u, (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes z a u hlt_a, rfl⟩
  set σ : Scalar A := ⟨portion z a u, hsc_a⟩
  have hV_za : V z a = σ • V z u :=
    Subtype.ext (scalarVecMul_vec hAffSp hsc_a (Or.inr (mem_portion_self hAffSp hlt_a))).symm
  have ha₁_rel : a₁ - z₁ = σ * (u₁ - z₁) := by
    have hL : V z a = (a₁ - z₁) • e₁ + (0 : Scalar A) • e₂ := by
      rw [← hV_sub z a, ha_c, hz_c, ha₂_eq, sub_smul, zero_smul, add_zero]
      abel
    have hR : σ • V z u = (σ * (u₁ - z₁)) • e₁ + (0 : Scalar A) • e₂ := by
      rw [← hV_sub z u, hu_c, hz_c, hu₂_eq, smul_sub, smul_add, smul_add, zero_smul, add_zero,
          mul_sub, sub_smul]
      simp only [smul_smul]
      abel
    exact (hcoord_uniq (a₁ - z₁) 0 (σ * (u₁ - z₁)) 0 (hL.symm.trans (hV_za.trans hR))).1
  have hσ_comm : ∀ τ : Scalar A, σ * τ = τ * σ := fun τ => Subtype.ext (hcenter τ.1 τ.2)
  have hb₂_rel : b₂ - z₂ = σ * (v₂ - z₂) := by
    rw [hrel2, ha₁_rel, ← mul_assoc, ← hσ_comm (z₁ * lam * z₂⁻¹), mul_assoc, ← hrel1]
  have hV_zb : V z b = σ • V z v := by
    rw [← hV_sub z b, hb_c, hz_c, hb₁_eq, ← hV_sub z v, hv_c, hz_c, hv₁_eq,
        add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_smul, ← sub_smul,
        hb₂_rel, mul_smul]
  have hV_ab : V a b = σ • V u v := by
    have h1 : V a b = V z b - V z a := by rw [eq_sub_iff_add_eq', hV_add]
    have h2 : V u v = V z v - V z u := by rw [eq_sub_iff_add_eq', hV_add]
    rw [h1, h2, hV_zb, hV_za, smul_sub]
  -- Since `σ ≠ 0` and `V a b = σ • V u v`, `line a b ∥ line u v`.
  have hσ_ne : σ ≠ 0 := fun h0 =>
    haz (hV_eq_zero z a (by rw [hV_za, h0, zero_smul])).symm
  have hpar_ab_uv : IsSubparallel (line a b) (line u v) := by
    have hsub : VecSubparallelFlat (V a b).1 (line u v) := by
      rw [hV_ab]
      have huv_sub : VecSubparallelFlat (V u v).1 (line u v) :=
        (vecSubparallelFlat_iff_exists hAffSp ⟨u, v, rfl⟩ (isFlat_line u v)).mpr
          ⟨(u, v), mem_vec_self hAffSp u v, isSubparallel_of_subset subset_rfl⟩
      exact (flatSubmodule hAffSp hTh (isFlat_line u v)).smul_mem σ huv_sub
    exact hsub (a, b) (mem_vec_self hAffSp a b)
  have hV_uv : V u v = σ⁻¹ • V a b := by
    rw [hV_ab, smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
  have hpar_uv_ab : IsSubparallel (line u v) (line a b) := by
    have hsub : VecSubparallelFlat (V u v).1 (line a b) := by
      rw [hV_uv]
      have hab_sub : VecSubparallelFlat (V a b).1 (line a b) :=
        (vecSubparallelFlat_iff_exists hAffSp ⟨a, b, rfl⟩ (isFlat_line a b)).mpr
          ⟨(a, b), mem_vec_self hAffSp a b, isSubparallel_of_subset subset_rfl⟩
      exact (flatSubmodule hAffSp hTh (isFlat_line a b)).smul_mem σ⁻¹ hab_sub
    exact hsub (u, v) (mem_vec_self hAffSp u v)
  exact ⟨hpar_uv_ab, hpar_ab_uv⟩

private lemma isTriangle_of_not_mem_line {Y : Type u} [Liner Y] {x y t : Y}
    (hxy : x ≠ y) (ht : t ∉ line x y) : IsTriangle x y t := by
  have hPl := (isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ ht).2
  rw [← flatHull_pair, flatHull_insert_flatHull, rank_flatHull] at hPl
  have hset : insert t ({x, y} : Set Y) = {x, y, t} := by
    ext s; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset] at hPl
  exact hPl

/-- Theorem 24.6.11: If `X` is a projective completion of a Desarguesian affine space `A`,
then `Ψ_A[𝔽_X] = Z(ℝ_A) = Z(Ȧ_×)`. -/
theorem range_psiA_eq_center_of_isDesarguesian {A : Set X}
    (hPC : IsProjectiveCompletion A) (hAffSp : IsAffineSpace A) (hDes : IsDesarguesian A) :
    Set.range (fun α : FiniteProscalar X => (psiA hPC hAffSp α).1) =
    {s : Set (A × A × A) | IsScalar s ∧
      ∀ β : Set (A × A × A), IsScalar β → portionMul s β = portionMul β s} := by
  have hPS := hPC.isProjectiveSpace hAffSp
  have hDesX : IsDesarguesian X := isDesarguesian_of_isProjectiveCompletion hPC hDes
  have hH : IsHyperplane (Set.univ \ A) Set.univ := hPC.isHyperplane_horizon hAffSp
  ext s
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨(psiA hPC hAffSp α).2, fun β hβ =>
      psiA_mem_center_portions hPC hAffSp α hβ.isPortion⟩
  · rintro ⟨hs, hcenter⟩
    by_cases hs0 : s = zeroScalar A
    · refine ⟨⟨zeroProscalar X, ⟨zeroProscalar_isProscalar hPS,
        zeroProscalar_ne_inftyProscalar hPS⟩⟩, ?_⟩
      exact (psiA_zero hPC hAffSp).trans hs0.symm
    -- Choose `z, u ∈ A` with `z ≠ u`, `i ∈ line z u \ A`, and `a ∈ line z u` with `(z, a, u) ∈ s`.
    obtain ⟨z, u, hzuA⟩ := hAffSp.exists_two_ne
    obtain ⟨i, hi_mem, _⟩ := existsUnique_horizon_point hPC hAffSp ⟨z, u, hzuA, rfl⟩
    have hline_zu : flatHull (Subtype.val '' (line z u : Set A) : Set X) = line z.1 u.1 :=
      (ambient_line_of_subliner_line ⟨z, u, hzuA, rfl⟩).1.line_eq
        (subset_flatHull _ ⟨z, refl_left z u, rfl⟩)
        (subset_flatHull _ ⟨u, refl_right z u, rfl⟩) (Subtype.coe_ne_coe.mpr hzuA) |>.symm
    have hi_zu : i ∈ line z.1 u.1 := hline_zu ▸ hi_mem.1
    have hzi : z.1 ≠ i := fun h => hi_mem.2 (h ▸ z.2)
    have hui : u.1 ≠ i := fun h => hi_mem.2 (h ▸ u.2)
    have ht_zui : IsCollinearTriple z.1 u.1 i :=
      isCollinearTriple_iff_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr hzuA, hzi, hui, hi_zu⟩
    obtain ⟨a, ha_mem, _⟩ := hs.existsUnique_mem hzuA
    have ha_zuA : a ∈ line z u := (hs.isPortion.isLineTriple_of_mem ha_mem).2
    have ha_zu : a.1 ∈ line z.1 u.1 :=
      (Set.ext_iff.mp (line_subliner_eq_preimage z u) a).mp ha_zuA
    have hs_eq : portion z a u = s := hs.isPortion.portion_eq_of_mem hAffSp ha_mem
    have hazA : a ≠ z := fun h =>
      hs0 (hs_eq.symm.trans ((portion_eq_zeroScalar_iff hAffSp ⟨hzuA, ha_zuA⟩).mpr h))
    have hq_a : IsProjQuad z.1 a.1 u.1 i := ⟨ht_zui, ha_zu⟩
    -- Claim: `z.1, a.1, u.1, i` is a Pappian quadruple in `X`.
    have hPap : IsPappianQuad z.1 a.1 u.1 i := by
      rw [isPappianQuad_iff_fix hPS hq_a]
      intro P hP hPz hPu hPi
      -- Pick `j ∈ H \ {i}` and `c ∈ line i j \ {i, j}`.
      have hj_ex : ∃ j : X, j ∉ A ∧ j ≠ i := by
        by_contra hno; push Not at hno
        have hH_sub : (Set.univ \ A : Set X) = {i} := by
          ext t; exact ⟨fun ht => hno t ht.2, fun ht => ⟨trivial, ht ▸ hi_mem.2⟩⟩
        have hrk_univ : rank (Set.univ : Set X) = 2 := by
          rw [rank_eq_add_relRank (flatHull_mono (Set.subset_univ (Set.univ \ A)))
                (hasKExchange_of_hasExchange hPS.hasExchange _),
              relRank_eq_one_of_isHyperplane hH, hH_sub, rank_singleton]
          norm_num
        have h3 : (3 : Cardinal.{u}) ≤ 2 := hrk_univ ▸ hPS.three_le_rank
        norm_num at h3
      obtain ⟨j, hj, hij⟩ := hj_ex
      have hzj : z.1 ≠ j := fun h => hj (h ▸ z.2)
      have hj_not_zi : j ∉ line z.1 i := by
        intro hj_zi
        have hsub := inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1)
          (show z.1 ∉ (Set.univ \ A) from fun h => h.2 z.2)
          (show u.1 ∉ (Set.univ \ A) from fun h => h.2 u.2)
        exact hij (hsub ⟨hq_a.line_zi_eq_zu ▸ hj_zi, trivial, hj⟩ ⟨hi_zu, trivial, hi_mem.2⟩)
      obtain ⟨c, hc_ij, hci, hcj⟩ := hPS.isLong_three.exists_third_point hij.symm
      have hc_not_A : c ∉ A := (hH.1 i ⟨trivial, hi_mem.2⟩ j ⟨trivial, hj⟩ hc_ij).2
      have hLzi : IsLine (line z.1 i) := ⟨z.1, i, hzi, rfl⟩
      have hLzj : IsLine (line z.1 j) := ⟨z.1, j, hzj, rfl⟩
      set P₀ : Set X := flatHull (insert j (line z.1 i))
      have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hLzi hj_not_zi
      have hzi_sub : line z.1 i ⊆ P₀ := (Set.subset_insert j _).trans (subset_flatHull _)
      have hj_P₀ : j ∈ P₀ := subset_flatHull _ (Set.mem_insert j _)
      have hzj_sub : line z.1 j ⊆ P₀ := hP₀.1 z.1 (hzi_sub (refl_left z.1 i)) j hj_P₀
      have hij_sub : line i j ⊆ P₀ := hP₀.1 i (hzi_sub (refl_right z.1 i)) j hj_P₀
      have hP₀_eq : flatHull (line z.1 i ∪ line z.1 j) = P₀ := by
        apply le_antisymm (flatHull_minimal hP₀.1 (Set.union_subset hzi_sub hzj_sub))
        refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro t (rfl | ht)
        · exact subset_flatHull _ (Or.inr (refl_right z.1 t))
        · exact subset_flatHull _ (Or.inl ht)
      have hcop : Coplanar (line z.1 i) (line z.1 j) :=
        ⟨hLzi, hLzj, by rw [← rank_flatHull, hP₀_eq]; exact le_of_eq hP₀.2⟩
      have hc_not_zi : c ∉ line z.1 i := fun hc_zi =>
        hj_not_zi (line_eq_of_mem (refl_right z.1 i) hc_zi hci.symm ▸
          mem_line_right_of_mem hc_ij hci.symm)
      have hc_not_zj : c ∉ line z.1 j := fun hc_zj =>
        hj_not_zi (by
          have hi_zj : i ∈ line z.1 j :=
            line_eq_of_mem (refl_right z.1 j) hc_zj hcj.symm ▸ mem_line_left_of_mem hc_ij hcj.symm
          exact line_eq_of_mem (refl_left z.1 j) hi_zj hzi ▸ refl_right z.1 j)
      -- Perspectivity `C` from `line z i` to `line z j` with center `c`.
      set C := centralProjRel (line z.1 i) (line z.1 j) c
      obtain ⟨hC, hC_dom, hC_rng⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective hcop
        (hP₀_eq.symm ▸ hij_sub hc_ij) hc_not_zi hc_not_zj
      have hCz : (z.1, z.1) ∈ C :=
        centralProjRel_self_of_mem_inter ⟨refl_left z.1 i, refl_left z.1 j⟩
      have hCi : (i, j) ∈ C := ⟨refl_right z.1 i, refl_right z.1 j,
        by rw [line_comm]; exact mem_line_right_of_mem hc_ij hci.symm⟩
      have hu_zi : u.1 ∈ line z.1 i := hq_a.line_zi_eq_zu ▸ refl_right z.1 u.1
      obtain ⟨⟨u₁, v_x⟩, hCv, hu₁⟩ : u.1 ∈ Prod.fst '' C := hC_dom ▸ hu_zi
      have hCuv : (u.1, v_x) ∈ C := hu₁ ▸ hCv
      have hv_zj : v_x ∈ line z.1 j := hC_rng ▸ ⟨(u.1, v_x), hCuv, rfl⟩
      have hvz : v_x ≠ z.1 := by
        intro hEq; rw [hEq] at hCuv
        exact hzuA.symm (Subtype.ext (hC.props.1.2 u.1 z.1 z.1 hCuv hCz))
      have hvj : v_x ≠ j := by
        intro hEq; rw [hEq] at hCuv
        exact hui (hC.props.1.2 u.1 i j hCuv hCi)
      have hvA : v_x ∈ A := by
        by_contra hv_not
        have hz_jv : z.1 ∈ line j v_x :=
          line_subset_of_mem (refl_right z.1 j) hv_zj hvj.symm (refl_left z.1 j)
        exact (hH.1 j ⟨trivial, hj⟩ v_x ⟨trivial, hv_not⟩ hz_jv).2 z.2
      set v : A := ⟨v_x, hvA⟩
      -- By Hessenberg (Thm 23.4.7), `C ∘ P = R' ∘ R` for two line perspectivities `R, R'`.
      have hP_rng : Prod.snd '' P = line z.1 i := hP.rng_eq_line hzi hPz hPi
      have hCP : IsLineProjectivity (relComp C P) :=
        hC.isLinePerspectivity.isLineProjectivity.comp hP (hP_rng.trans hC_dom.symm)
      have hCP_dom : Prod.fst '' relComp C P = line z.1 i :=
        (relComp_dom_rng_of_eq (hP_rng.trans hC_dom.symm)).1.trans (hP.dom_eq_line hzi hPz hPi)
      have hCP_rng : Prod.snd '' relComp C P = line z.1 j :=
        (relComp_dom_rng_of_eq (hP_rng.trans hC_dom.symm)).2.trans hC_rng
      have hdom_ne_rng : Prod.fst '' relComp C P ≠ Prod.snd '' relComp C P := by
        rw [hCP_dom, hCP_rng]
        intro hEq; exact hj_not_zi (hEq ▸ refl_right z.1 j)
      obtain ⟨R, R', hR, hR', hRdom, hRmid, hR'rng, hCP_eq⟩ :=
        (hessenberg_lineProjectivity hPS hDesX hCP).2 hdom_ne_rng
    -- Shared conclusion when `relComp C P = C`.
      have finish_of_eq_C : relComp C P = C → (a.1, a.1) ∈ P := by
        intro hCP_eq_C
        obtain ⟨⟨a₁, a'⟩, hPa', ha₁⟩ : a.1 ∈ Prod.fst '' P :=
          (hP.dom_eq_line hzi hPz hPi).symm ▸ hq_a.mem_line_zi
        have hPa : (a.1, a') ∈ P := ha₁ ▸ hPa'
        obtain ⟨⟨a₂, b'⟩, hCb', ha₂⟩ : a' ∈ Prod.fst '' C :=
          hC_dom.symm ▸ (hP_rng ▸ ⟨(a.1, a'), hPa, rfl⟩)
        have hCab : (a.1, b') ∈ C := hCP_eq_C ▸ ⟨a', hPa, ha₂ ▸ hCb'⟩
        have ha'a : a' = a.1 := hC.props.1.2 a' a.1 b' (ha₂ ▸ hCb') hCab
        exact ha'a ▸ hPa
      set ΛX : Set X := Prod.snd '' R
      by_cases hzΛ : z.1 ∈ ΛX
      · -- Case 1: `z ∈ ΛX`. By Thm 23.4.1, `C ∘ P` is a line perspectivity with center `c`.
        have hconc_3 : (Prod.fst '' R ∩ ΛX ∩ Prod.snd '' R').Nonempty :=
          ⟨z.1, ⟨hRdom.symm ▸ hCP_dom.symm ▸ refl_left z.1 i, hzΛ⟩,
            hR'rng.symm ▸ hCP_rng.symm ▸ refl_left z.1 j⟩
        have hCP_persp : IsLinePerspectivity (relComp C P) := by
          rw [hCP_eq]
          exact (isDesarguesian_iff_comp_linePerspectivity hPS).mp hDesX
            (Prod.fst '' R) ΛX (Prod.snd '' R') R R'
            hR.2.1 hR.2.2 hR'.2.2 hconc_3 (by rw [hRdom, hR'rng]; exact hdom_ne_rng)
            hR hR' rfl rfl hRmid.symm rfl
        rcases hCP_persp.1 with ⟨c', hc'⟩
        have hCPi : (i, j) ∈ relComp C P := ⟨i, hPi, hCi⟩
        have hCPu : (u.1, v.1) ∈ relComp C P := ⟨u.1, hPu, hCuv⟩
        have huv_ne : u.1 ≠ v.1 := fun h => by
          have hv_zi : v.1 ∈ line z.1 i := h ▸ hu_zi
          exact hj_not_zi (((line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm).symm.trans
            (line_eq_of_mem (refl_left z.1 i) hv_zi hvz.symm)) ▸ refl_right z.1 j)
        have hc'_ij : c' ∈ line i j := by
          have : (i, j) ∈ centralProjRel (line z.1 i) (line z.1 j) c' := by
            rw [← hCP_dom, ← hCP_rng, ← hc'.2]; exact hCPi
          exact mem_line_left_of_mem this.2.2 hij.symm
        have hc'_uv : c' ∈ line u.1 v.1 := by
          have : (u.1, v.1) ∈ centralProjRel (line z.1 i) (line z.1 j) c' := by
            rw [← hCP_dom, ← hCP_rng, ← hc'.2]; exact hCPu
          exact mem_line_left_of_mem this.2.2 huv_ne
        have hc_uv : c ∈ line u.1 v.1 := mem_line_left_of_mem hCuv.2.2 huv_ne
        have huv_ne_ij : line u.1 v.1 ≠ line i j := fun hEq => by
          have hu_ij : u.1 ∈ line i j := hEq ▸ refl_left u.1 v.1
          exact hj_not_zi (((line_eq_of_mem (refl_left i j) hu_ij hui.symm).symm.trans
            (line_eq_of_mem (refl_right z.1 i) hu_zi hui.symm)) ▸ refl_right i j)
        have hcc' : c' = c := by
          obtain ⟨t, ht⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
            ⟨u.1, v.1, huv_ne, rfl⟩ ⟨i, j, hij.symm, rfl⟩
            (hP₀.1 u.1 (hzi_sub hu_zi) v.1 (hzj_sub hv_zj)) hij_sub huv_ne_ij
          have h1 : c' = t := Set.mem_singleton_iff.mp (by rw [← ht]; exact ⟨hc'_uv, hc'_ij⟩)
          have h2 : c = t := Set.mem_singleton_iff.mp (by rw [← ht]; exact ⟨hc_uv, hc_ij⟩)
          exact h1.trans h2.symm
        exact finish_of_eq_C (by rw [hc'.2, hCP_dom, hCP_rng, hcc'])
      · -- Case 2: `z ∉ ΛX`.
        rcases hR.1 with ⟨p_x, hp_cp⟩
        rcases hR'.1 with ⟨q_x, hq_cp⟩
        have hR_with : IsLinePerspectivityWith R p_x := ⟨hp_cp, hR.2.1, hR.2.2⟩
        have hR'_with : IsLinePerspectivityWith R' q_x := ⟨hq_cp, hR'.2.1, hR'.2.2⟩
        have hCPz : (z.1, z.1) ∈ relComp R' R := hCP_eq ▸ ⟨z.1, hPz, hCz⟩
        rcases hCPz with ⟨z', hRz', hR'z'⟩
        have hCPi : (i, j) ∈ relComp R' R := hCP_eq ▸ ⟨i, hPi, hCi⟩
        rcases hCPi with ⟨o_x, hRo, hR'o⟩
        have hp_not_zi : p_x ∉ line z.1 i :=
          (hRdom.trans hCP_dom) ▸ (fun h => hR_with.props.2.2.2.1 (Or.inl h))
        have hp_not_Λ : p_x ∉ ΛX := fun h => hR_with.props.2.2.2.1 (Or.inr h)
        have hq_not_Λ : q_x ∉ ΛX := hRmid ▸ (fun h => hR'_with.props.2.2.2.1 (Or.inl h))
        have hq_not_zj : q_x ∉ line z.1 j :=
          (hR'rng.trans hCP_rng) ▸ (fun h => hR'_with.props.2.2.2.1 (Or.inr h))
        -- Subcase 2a: `p_x = q_x` forces `relComp C P = C`.
        by_cases hpq : p_x = q_x
        · have hCP_eq_p : relComp C P = centralProjRel (line z.1 i) (line z.1 j) p_x := by
            rw [hCP_eq]
            ext ⟨x, y⟩
            constructor
            · rintro ⟨t, hRx, hR't⟩
              have hx : x ∈ line z.1 i := hCP_dom ▸ hRdom ▸ ⟨(x, t), hRx, rfl⟩
              have hy : y ∈ line z.1 j := hCP_rng ▸ hR'rng ▸ ⟨(t, y), hR't, rfl⟩
              refine ⟨hx, hy, ?_⟩
              have ht_px : t ∈ line p_x x := (hp_cp.2 ▸ hRx).2.2
              have hy_pt : y ∈ line p_x t := hpq ▸ (hq_cp.2 ▸ hR't).2.2
              have hpt : p_x ≠ t := fun h => hp_not_Λ (h ▸ ⟨(x, t), hRx, rfl⟩)
              exact line_eq_of_mem (refl_left p_x x) ht_px hpt ▸ hy_pt
            · rintro ⟨hx, hy, hy_px⟩
              have hx_dom : x ∈ Prod.fst '' relComp R' R := hCP_eq ▸ hCP_dom.symm ▸ hx
              rcases hx_dom with ⟨⟨x', y'⟩, hxy', rfl⟩
              have hy'_px : y' ∈ line p_x x' := by
                rcases hxy' with ⟨t, hRx, hR't⟩
                have ht_px : t ∈ line p_x x' := (hp_cp.2 ▸ hRx).2.2
                have hy'_pt : y' ∈ line p_x t := hpq ▸ (hq_cp.2 ▸ hR't).2.2
                have hpt : p_x ≠ t := fun h => hp_not_Λ (h ▸ ⟨(x', t), hRx, rfl⟩)
                exact line_eq_of_mem (refl_left p_x x') ht_px hpt ▸ hy'_pt
              have hy'_zj : y' ∈ line z.1 j := hCP_rng ▸ hCP_eq ▸ ⟨(x', y'), hxy', rfl⟩
              have hyy' : y = y' :=
                centralProjRel_isPartialFun (isFlat_line z.1 j) (hpq ▸ hq_not_zj) x' y y'
                  ⟨hx, hy, hy_px⟩ ⟨hx, hy'_zj, hy'_px⟩
              exact hyy'.symm ▸ hxy'
          have huv_ne : u.1 ≠ v.1 := fun h => by
            have hv_zi : v.1 ∈ line z.1 i := h ▸ hu_zi
            exact hj_not_zi (((line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm).symm.trans
              (line_eq_of_mem (refl_left z.1 i) hv_zi hvz.symm)) ▸ refl_right z.1 j)
          have hp_ij : p_x ∈ line i j := by
            have h : (i, j) ∈ centralProjRel (line z.1 i) (line z.1 j) p_x := by
              rw [← hCP_eq_p]; exact ⟨i, hPi, hCi⟩
            exact mem_line_left_of_mem h.2.2 hij.symm
          have hp_uv : p_x ∈ line u.1 v.1 := by
            have h : (u.1, v.1) ∈ centralProjRel (line z.1 i) (line z.1 j) p_x := by
              rw [← hCP_eq_p]; exact ⟨u.1, hPu, hCuv⟩
            exact mem_line_left_of_mem h.2.2 huv_ne
          have hc_uv : c ∈ line u.1 v.1 := mem_line_left_of_mem hCuv.2.2 huv_ne
          have huv_ne_ij : line u.1 v.1 ≠ line i j := fun hEq => by
            have hu_ij : u.1 ∈ line i j := hEq ▸ refl_left u.1 v.1
            exact hj_not_zi (((line_eq_of_mem (refl_left i j) hu_ij hui.symm).symm.trans
              (line_eq_of_mem (refl_right z.1 i) hu_zi hui.symm)) ▸ refl_right i j)
          have hpc : p_x = c := by
            obtain ⟨t, ht⟩ := projective_inter_unique_of_subset_plane hPS.isProjective hP₀
              ⟨u.1, v.1, huv_ne, rfl⟩ ⟨i, j, hij.symm, rfl⟩
              (hP₀.1 u.1 (hzi_sub hu_zi) v.1 (hzj_sub hv_zj)) hij_sub huv_ne_ij
            have h1 : p_x = t := Set.mem_singleton_iff.mp (by rw [← ht]; exact ⟨hp_uv, hp_ij⟩)
            have h2 : c = t := Set.mem_singleton_iff.mp (by rw [← ht]; exact ⟨hc_uv, hc_ij⟩)
            exact h1.trans h2.symm
          exact finish_of_eq_C (hCP_eq_p.trans (by rw [hpc]))
        -- Now `p_x ≠ q_x`. Define `w_x = R(u)`, `d_x = R(a)`, `b_x = (C ∘ P)(a)`.
        have hz'z : z' ≠ z.1 := fun h => hzΛ (h ▸ ⟨(z.1, z'), hRz', rfl⟩)
        have hz_pq : z.1 ∈ line p_x q_x := by
          have hz'_pz : z' ∈ line p_x z.1 := (hp_cp.2 ▸ hRz').2.2
          have hz_qz' : z.1 ∈ line q_x z' := (hq_cp.2 ▸ hR'z').2.2
          have hpz : p_x ≠ z.1 := fun h => hp_not_zi (h ▸ refl_left z.1 i)
          have hqz' : q_x ≠ z' := fun h => hq_not_Λ (h ▸ ⟨(z.1, z'), hRz', rfl⟩)
          have hp_zz' : p_x ∈ line z.1 z' := mem_line_left_of_mem hz'_pz hz'z.symm
          have hq_zz' : q_x ∈ line z.1 z' := mem_line_left_of_mem' hz_qz' hz'z.symm
          exact (line_eq_of_mem hp_zz' hq_zz' hpq).symm ▸ refl_left z.1 z'
        have ha_zi : a.1 ∈ line z.1 i := hq_a.mem_line_zi
        obtain ⟨⟨a₁, a'⟩, hPa', ha₁⟩ : a.1 ∈ Prod.fst '' P :=
          (hP.dom_eq_line hzi hPz hPi).symm ▸ ha_zi
        have hPa : (a.1, a') ∈ P := ha₁ ▸ hPa'
        obtain ⟨⟨a₂, b_x⟩, hCb', ha₂⟩ : a' ∈ Prod.fst '' C :=
          hC_dom.symm ▸ (hP_rng ▸ ⟨(a.1, a'), hPa, rfl⟩)
        have hCa'b : (a', b_x) ∈ C := ha₂ ▸ hCb'
        have hCPab : (a.1, b_x) ∈ relComp R' R := hCP_eq ▸ ⟨a', hPa, hCa'b⟩
        rcases hCPab with ⟨d_x, hRad, hR'db⟩
        have hCPuv : (u.1, v.1) ∈ relComp R' R := hCP_eq ▸ ⟨u.1, hPu, hCuv⟩
        rcases hCPuv with ⟨w_x, hRuw, hR'wv⟩
        have hb_zj : b_x ∈ line z.1 j := hC_rng ▸ ⟨(a', b_x), hCa'b, rfl⟩
        have ha'z : a' ≠ z.1 := fun h => hazA (Subtype.ext (hP.1.2 a.1 z.1 z.1 (h ▸ hPa) hPz))
        have ha'i : a' ≠ i := fun h =>
          hi_mem.2 ((hP.1.2 a.1 i i (h ▸ hPa) hPi) ▸ a.2)
        have hbz : b_x ≠ z.1 := by
          intro h; rw [h] at hCa'b
          exact ha'z (hC.props.1.2 a' z.1 z.1 hCa'b hCz)
        have hbj : b_x ≠ j := by
          intro h; rw [h] at hCa'b
          exact ha'i (hC.props.1.2 a' i j hCa'b hCi)
        have hbA : b_x ∈ A := by
          by_contra hb_not
          have hz_jb : z.1 ∈ line j b_x :=
            line_subset_of_mem (refl_right z.1 j) hb_zj hbj.symm (refl_left z.1 j)
          exact (hH.1 j ⟨trivial, hj⟩ b_x ⟨trivial, hb_not⟩ hz_jb).2 z.2
        set b : A := ⟨b_x, hbA⟩
        have huv_ne : u.1 ≠ v.1 := fun h => by
          have hv_zi : v.1 ∈ line z.1 i := h ▸ hu_zi
          exact hj_not_zi (((line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm).symm.trans
            (line_eq_of_mem (refl_left z.1 i) hv_zi hvz.symm)) ▸ refl_right z.1 j)
        have hab_ne : a.1 ≠ b.1 := fun h => by
          have hb_zi : b.1 ∈ line z.1 i := h ▸ ha_zi
          exact hj_not_zi (((line_eq_of_mem (refl_left z.1 j) hb_zj hbz.symm).symm.trans
            (line_eq_of_mem (refl_left z.1 i) hb_zi hbz.symm)) ▸ refl_right z.1 j)
        -- Shared conclusion once `IsParallel (line u v) (line a b)` in `A` is proved.
        have finish_of_par : IsParallel (line u v) (line a b) → (a.1, a.1) ∈ P := by
          intro hpar
          have hhor := horizon_eq_of_isParallel hPC hAffSp
            ⟨u, v, Subtype.coe_ne_coe.mp huv_ne, rfl⟩
            ⟨a, b, Subtype.coe_ne_coe.mp hab_ne, rfl⟩ hpar
          have hline_uv : flatHull (Subtype.val '' (line u v : Set A) : Set X) = line u.1 v.1 :=
            (ambient_line_of_subliner_line ⟨u, v, Subtype.coe_ne_coe.mp huv_ne, rfl⟩).1.line_eq
              (subset_flatHull _ ⟨u, refl_left u v, rfl⟩)
              (subset_flatHull _ ⟨v, refl_right u v, rfl⟩) huv_ne |>.symm
          have hline_ab : flatHull (Subtype.val '' (line a b : Set A) : Set X) = line a.1 b.1 :=
            (ambient_line_of_subliner_line ⟨a, b, Subtype.coe_ne_coe.mp hab_ne, rfl⟩).1.line_eq
              (subset_flatHull _ ⟨a, refl_left a b, rfl⟩)
              (subset_flatHull _ ⟨b, refl_right a b, rfl⟩) hab_ne |>.symm
          have hc_uv : c ∈ line u.1 v.1 := mem_line_left_of_mem hCuv.2.2 huv_ne
          have hc_ab : c ∈ line a.1 b.1 := by
            have hc_in : c ∈ flatHull (Subtype.val '' (line a b : Set A) : Set X) \ A := by
              rw [← hhor, hline_uv]; exact ⟨hc_uv, hc_not_A⟩
            exact hline_ab ▸ hc_in.1
          have hCab : (a.1, b.1) ∈ C :=
            ⟨ha_zi, hb_zj, by
              have hca : c ≠ a.1 := fun h => hc_not_A (h ▸ a.2)
              rw [line_comm]; exact mem_line_right_of_mem hc_ab hca.symm⟩
          have ha'a : a' = a.1 := hC.props.1.2 a' a.1 b.1 hCa'b hCab
          exact ha'a ▸ hPa
        -- Helper: `P₀ ∩ (Set.univ \ A) = line i j`.
        have hP₀_inter_H : P₀ ∩ (Set.univ \ A) = line i j := by
          have hflat : IsFlat (P₀ ∩ (Set.univ \ A)) :=
            fun x hx y hy _ ht => ⟨hP₀.1 x hx.1 y hy.1 ht, hH.1 x hx.2 y hy.2 ht⟩
          have hsub : line i j ⊆ P₀ ∩ (Set.univ \ A) :=
            fun t ht => ⟨hij_sub ht, hH.1 i ⟨trivial, hi_mem.2⟩ j ⟨trivial, hj⟩ ht⟩
          have hlt : rank (P₀ ∩ (Set.univ \ A)) < 3 := by
            by_contra hge; push Not at hge
            have hEq_rk : rank (P₀ ∩ (Set.univ \ A)) = rank P₀ :=
              le_antisymm (rank_mono Set.inter_subset_left) (hP₀.2 ▸ hge)
            have hEq := hPS.isRanked _ _ hflat hP₀.1 Set.inter_subset_left hEq_rk
              (by rw [hEq_rk, hP₀.2]; exact Cardinal.natCast_lt_aleph0)
            exact (hEq ▸ hzi_sub (refl_left z.1 i)).2.2 z.2
          have hrk : rank (P₀ ∩ (Set.univ \ A)) = 2 := by
            have h2 : (2 : Cardinal.{u}) ≤ rank (P₀ ∩ (Set.univ \ A)) := by
              rw [← ((isLine_iff_isFlat_and_rank_eq_two (line i j)).mp ⟨i, j, hij.symm, rfl⟩).2]
              exact rank_mono hsub
            exact cardinal_eq_nat_of_le_of_lt (n := 2) (by simpa using h2) (by simpa using hlt)
          exact (hPS.isRanked _ _ (isFlat_line i j) hflat hsub
            (by rw [((isLine_iff_isFlat_and_rank_eq_two (line i j)).mp ⟨i, j, hij.symm, rfl⟩).2,
                hrk])
            (by rw [((isLine_iff_isFlat_and_rank_eq_two (line i j)).mp ⟨i, j, hij.symm, rfl⟩).2]
                exact Cardinal.natCast_lt_aleph0)).symm
        have mem_A_of_P₀_not_ij : ∀ x ∈ P₀, x ∉ line i j → x ∈ A := fun x hxP hxij => by
          by_contra hxA; exact hxij (hP₀_inter_H ▸ ⟨hxP, trivial, hxA⟩)
        have ho_pi : o_x ∈ line p_x i := (hp_cp.2 ▸ hRo).2.2
        have hj_qo : j ∈ line q_x o_x := (hq_cp.2 ▸ hR'o).2.2
        have hpo : p_x ≠ o_x := fun h => hp_not_Λ (h ▸ ⟨(i, o_x), hRo, rfl⟩)
        have hqo : q_x ≠ o_x := fun h => hq_not_Λ (h ▸ ⟨(i, o_x), hRo, rfl⟩)
        have hpi_ne : p_x ≠ i := fun h => hp_not_zi (h ▸ refl_right z.1 i)
        have hqj_ne : q_x ≠ j := fun h => hq_not_zj (h ▸ refl_right z.1 j)
        -- Check whether `o_x ∈ line i j`.
        by_cases ho_ij : o_x ∈ line i j
        · -- Subcase 2b: `o_x ∈ line i j` forces `o_x = i` or `o_x = j`.
          have ho_eq : o_x = i ∨ o_x = j := by
            by_contra hne; push Not at hne
            have hp_ij : p_x ∈ line i j :=
              line_eq_of_mem (refl_left i j) ho_ij hne.1.symm ▸
                mem_line_left_of_mem ho_pi hne.1.symm
            have hq_ij : q_x ∈ line i j :=
              line_eq_of_mem (refl_right i j) ho_ij hne.2.symm ▸
                mem_line_left_of_mem' hj_qo hne.2.symm
            have hz_ij : z.1 ∈ line i j :=
              (isFlat_line i j) p_x hp_ij q_x hq_ij hz_pq
            exact (hP₀_inter_H.symm ▸ hz_ij).2.2 z.2
          have hTh : IsThalesian A :=
            isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
          let := thalesianScalarDivisionRing hAffSp hTh
          let := funVectorAddCommGroup hAffSp hTh
          let := funVectorModule hAffSp hTh
          have hall : ∀ x y : A, IsFunVector (vec x y) := fun x y =>
            ((isThalesian_vectors_tfae hAffSp).out 1 2 rfl rfl).mp hTh (vec x y) ⟨x, y, rfl⟩
          let V : A → A → FunVector A := fun x y => ⟨vec x y, hall x y⟩
          have hV_add : ∀ x y w : A, V x y + V y w = V x w := fun x y w =>
            Subtype.ext (vecAdd_vec hAffSp (hall x y) (hall y w))
          have hV_sub : ∀ x y w : A, V x w - V x y = V y w := fun x y w => by
            rw [sub_eq_iff_eq_add, add_comm, hV_add]
          have hV_zero : ∀ x : A, V x x = 0 := fun x => Subtype.ext (zeroVec_eq_vec hAffSp x).symm
          have hV_eq_zero : ∀ x y : A, V x y = 0 → x = y := fun x y h => by
            have hmem : (x, y) ∈ (V x y).1 := mem_vec_self hAffSp x y
            rw [h] at hmem; exact hmem
          have hlt_a : IsLineTriple z a u := ⟨hzuA, ha_zuA⟩
          set σ : Scalar A := ⟨portion z a u, hs_eq.symm ▸ hs⟩
          have hV_za : V z a = σ • V z u :=
            Subtype.ext (scalarVecMul_vec hAffSp (hs_eq.symm ▸ hs)
              (Or.inr (mem_portion_self hAffSp hlt_a))).symm
          have hσ_comm : ∀ τ : Scalar A, σ * τ = τ * σ := fun τ =>
            Subtype.ext (by rw [← hs_eq] at hcenter; exact hcenter τ.1 τ.2)
          have hσ_ne : σ ≠ 0 := fun h0 =>
            hazA (hV_eq_zero z a (by rw [hV_za, h0, zero_smul])).symm
          have par_of_V_zb : V z b = σ • V z v → IsParallel (line u v) (line a b) := by
            intro hV_zb
            have hV_ab : V a b = σ • V u v := by
              rw [← hV_sub z a b, ← hV_sub z u v, hV_zb, hV_za, smul_sub]
            have hpar_ab_uv : IsSubparallel (line a b) (line u v) := by
              have hsub : VecSubparallelFlat (V a b).1 (line u v) := by
                rw [hV_ab]
                exact (flatSubmodule hAffSp hTh (isFlat_line u v)).smul_mem σ
                  ((vecSubparallelFlat_iff_exists hAffSp ⟨u, v, rfl⟩ (isFlat_line u v)).mpr
                    ⟨(u, v), mem_vec_self hAffSp u v, isSubparallel_of_subset subset_rfl⟩)
              exact hsub (a, b) (mem_vec_self hAffSp a b)
            have hV_uv : V u v = σ⁻¹ • V a b := by
              rw [hV_ab, smul_smul, inv_mul_cancel₀ hσ_ne, one_smul]
            have hpar_uv_ab : IsSubparallel (line u v) (line a b) := by
              have hsub : VecSubparallelFlat (V u v).1 (line a b) := by
                rw [hV_uv]
                exact (flatSubmodule hAffSp hTh (isFlat_line a b)).smul_mem σ⁻¹
                  ((vecSubparallelFlat_iff_exists hAffSp ⟨a, b, rfl⟩ (isFlat_line a b)).mpr
                    ⟨(a, b), mem_vec_self hAffSp a b, isSubparallel_of_subset subset_rfl⟩)
              exact hsub (u, v) (mem_vec_self hAffSp u v)
            exact ⟨hpar_uv_ab, hpar_ab_uv⟩
          set PA : Set A := (Subtype.val : A → X) ⁻¹' P₀
          have hPA : IsPlane PA :=
            (isNormalCompletion_of_isLong_three hPC hAffSp.isLong_three).2 P₀ hP₀ (fun hsub => by
              have hzH : z.1 ∈ flatHull (Set.univ \ A) := hsub (hzi_sub (refl_left z.1 i))
              rw [flatHull_eq_self hH.1] at hzH; exact hzH.2 z.2)
          have hli_of_not_mem : ∀ {o' x y : A}, x ≠ y → o' ∉ line x y →
              ∀ s₁ s₂ : Scalar A, s₁ • V o' x + s₂ • V o' y = 0 → s₁ = 0 ∧ s₂ = 0 := by
            intro o' x y hxy ho_not s₁ s₂ hEq
            by_cases hs₂ : s₂ = 0
            · subst hs₂; simp only [zero_smul, add_zero] at hEq
              by_cases hs₁ : s₁ = 0
              · exact ⟨hs₁, rfl⟩
              · exfalso
                have := congrArg (fun f : FunVector A => s₁⁻¹ • f) hEq
                simp only [smul_smul, inv_mul_cancel₀ hs₁, one_smul, smul_zero] at this
                exact ho_not (hV_eq_zero o' x this ▸ refl_left x y)
            · exfalso
              have h1 : V o' y = (-s₂⁻¹ * s₁) • V o' x := by
                have h0 : s₂ • V o' y = (-s₁) • V o' x := by
                  rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hEq
                have := congrArg (fun f : FunVector A => s₂⁻¹ • f) h0
                simp only [smul_smul, inv_mul_cancel₀ hs₂, one_smul] at this
                rw [this, mul_neg, neg_mul]
              have hy_ox : y ∈ line o' x :=
                L_of_eq_scalarVecMul hAffSp (-s₂⁻¹ * s₁).2 (congrArg Subtype.val h1)
              exact ho_not (mem_line_left_of_mem hy_ox hxy)
          have central_preserves : ∀ {pA x₁ x₂ x₃ y₁ y₂ y₃ : A},
              x₁ ≠ x₃ → y₁ ≠ y₃ → pA ∉ line x₁ x₃ → y₂ ∈ line y₁ y₃ →
              IsParallel (line x₁ x₃) (line y₁ y₃) →
              y₁ ∈ line pA x₁ → y₂ ∈ line pA x₂ → y₃ ∈ line pA x₃ →
              V x₁ x₂ = σ • V x₁ x₃ → V y₁ y₂ = σ • V y₁ y₃ := by
            intro pA x₁ x₂ x₃ y₁ y₂ y₃ hx₁₃ hy₁₃ hp_not hy₂_mem hpar hy₁ hy₂ hy₃ hV_x
            obtain ⟨r₁, hr₁, hvec₁⟩ :=
              (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes pA y₁ x₁ |>.mp hy₁
            obtain ⟨r₂, hr₂, hvec₂⟩ :=
              (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes pA y₂ x₂ |>.mp hy₂
            obtain ⟨r₃, hr₃, hvec₃⟩ :=
              (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes pA y₃ x₃ |>.mp hy₃
            set ρ₁ : Scalar A := ⟨r₁, hr₁⟩
            set ρ₂ : Scalar A := ⟨r₂, hr₂⟩
            set ρ₃ : Scalar A := ⟨r₃, hr₃⟩
            have hsub_y : VecSubparallelFlat (V y₁ y₃).1 (line x₁ x₃) :=
              (vecSubparallelFlat_iff_exists hAffSp ⟨y₁, y₃, rfl⟩ (isFlat_line x₁ x₃)).mpr
                ⟨(y₁, y₃), mem_vec_self hAffSp y₁ y₃, hpar.2⟩
            have ⟨t, ht_x, ht_eq⟩ : ∃ t ∈ line x₁ x₃, (V y₁ y₃).1 = vec x₁ t :=
              (Set.ext_iff.mp (flatSubmodule_eq_radiusVec hAffSp (isFlat_line x₁ x₃)
                (refl_left x₁ x₃)) (V y₁ y₃)).mp hsub_y
            obtain ⟨r, hr, hvec_r⟩ :=
              (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes x₁ t x₃ |>.mp ht_x
            set τ : Scalar A := ⟨r, hr⟩
            have hVy₁₃ : V y₁ y₃ = τ • V x₁ x₃ := Subtype.ext (ht_eq.trans hvec_r)
            have hEq1 : (τ - ρ₁) • V pA x₁ + (ρ₃ - τ) • V pA x₃ = 0 := by
              have h1 : V pA y₃ - V pA y₁ = τ • (V pA x₃ - V pA x₁) := by
                rw [hV_sub pA y₁ y₃, hV_sub pA x₁ x₃, hVy₁₃]
              have hpy₁ : V pA y₁ = ρ₁ • V pA x₁ := Subtype.ext hvec₁
              have hpy₃ : V pA y₃ = ρ₃ • V pA x₃ := Subtype.ext hvec₃
              rw [hpy₁, hpy₃, smul_sub] at h1
              rw [sub_smul, sub_smul, ← sub_eq_zero.mpr h1]; abel
            have ⟨hτρ₁, _⟩ := hli_of_not_mem hx₁₃ hp_not (τ - ρ₁) (ρ₃ - τ) hEq1
            have hρ₁_eq : ρ₁ = τ := (sub_eq_zero.mp hτρ₁).symm
            obtain ⟨r', hr', hvec_r'⟩ :=
              (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes y₁ y₂ y₃ |>.mp hy₂_mem
            set ρ : Scalar A := ⟨r', hr'⟩
            have hVy₁₂ : V y₁ y₂ = (ρ * τ) • V x₁ x₃ := by
              have h1 : V y₁ y₂ = ρ • V y₁ y₃ := Subtype.ext hvec_r'
              rw [h1, hVy₁₃, smul_smul]
            have hpx₂ : V pA x₂ = (1 - σ) • V pA x₁ + σ • V pA x₃ := by
              rw [← hV_add pA x₁ x₂, hV_x, ← hV_sub pA x₁ x₃, smul_sub, sub_smul, one_smul]; abel
            have hEq2 : (ρ₂ * (1 - σ) - τ + ρ * τ) • V pA x₁ +
                (ρ₂ * σ - ρ * τ) • V pA x₃ = 0 := by
              have h1 : V pA y₂ - V pA y₁ = (ρ * τ) • (V pA x₃ - V pA x₁) := by
                rw [hV_sub pA y₁ y₂, hV_sub pA x₁ x₃, hVy₁₂]
              have hpy₁ : V pA y₁ = τ • V pA x₁ := hρ₁_eq ▸ Subtype.ext hvec₁
              have hpy₂ : V pA y₂ = (ρ₂ * (1 - σ)) • V pA x₁ + (ρ₂ * σ) • V pA x₃ := by
                have : V pA y₂ = ρ₂ • V pA x₂ := Subtype.ext hvec₂
                rw [this, hpx₂, smul_add, smul_smul, smul_smul]
              rw [hpy₁, hpy₂, smul_sub] at h1
              have h0 := sub_eq_zero.mpr h1
              simp only [add_smul, sub_smul]
              rw [← h0]; abel
            have ⟨hc1, hc2⟩ := hli_of_not_mem hx₁₃ hp_not
              (ρ₂ * (1 - σ) - τ + ρ * τ) (ρ₂ * σ - ρ * τ) hEq2
            have hρ₂_eq : ρ₂ = τ := by
              have hsum : ρ₂ * (1 - σ) - τ + ρ * τ + (ρ₂ * σ - ρ * τ) = 0 := by
                rw [hc1, hc2, add_zero]
              have : ρ₂ - τ = 0 := by
                rw [mul_sub, mul_one] at hsum
                calc ρ₂ - τ = ρ₂ - ρ₂ * σ - τ + ρ * τ + (ρ₂ * σ - ρ * τ) := by abel
                  _ = 0 := hsum
              exact sub_eq_zero.mp this
            have hρτ_eq : ρ * τ = σ * τ := by
              have : ρ₂ * σ = ρ * τ := sub_eq_zero.mp hc2
              rw [← this, hρ₂_eq, hσ_comm]
            rw [hVy₁₂, hρτ_eq, hVy₁₃, smul_smul]
          have parallel_preserves : ∀ {cH : X} {x₁ x₂ x₃ y₁ y₂ y₃ : A},
              cH ∉ A → cH ∉ line x₁.1 x₃.1 →
              x₁ ≠ x₃ → y₁ ≠ y₃ → x₁ ≠ y₁ →
              x₁ ∈ PA → x₂ ∈ PA → x₃ ∈ PA → y₁ ∈ PA → y₂ ∈ PA → y₃ ∈ PA →
              y₂ ∈ line y₁ y₃ →
              cH ∈ line x₁.1 y₁.1 →
              (x₂ ≠ y₂ → cH ∈ line x₂.1 y₂.1) →
              (x₃ ≠ y₃ → cH ∈ line x₃.1 y₃.1) →
              V x₁ x₂ = σ • V x₁ x₃ → V y₁ y₂ = σ • V y₁ y₃ := by
            intro cH x₁ x₂ x₃ y₁ y₂ y₃ hcH hc_not hx₁₃ hy₁₃ hxy₁
              hx₁P hx₂P hx₃P hy₁P hy₂P hy₃P hy₂_mem hc1 hc2 hc3 hV_x
            have hpar_of_cH : ∀ {a₁ a₂ b₁ b₂ : A}, a₁ ≠ a₂ → b₁ ≠ b₂ →
                a₁ ∈ PA → a₂ ∈ PA → b₁ ∈ PA → b₂ ∈ PA →
                cH ∈ line a₁.1 a₂.1 → cH ∈ line b₁.1 b₂.1 →
                IsParallel (line a₁ a₂) (line b₁ b₂) := by
              intro a₁ a₂ b₁ b₂ ha₁₂ hb₁₂ ha₁P ha₂P hb₁P hb₂P hca hcb
              rw [isParallel_lines_iff hAffSp.isKRanked_three ⟨a₁, a₂, ha₁₂, rfl⟩
                ⟨b₁, b₂, hb₁₂, rfl⟩]
              refine ⟨hPA.2 ▸ rank_mono (Set.union_subset (hPA.1 a₁ ha₁P a₂ ha₂P)
                (hPA.1 b₁ hb₁P b₂ hb₂P)), ?_⟩
              by_cases hEq : line a₁ a₂ = line b₁ b₂
              · exact Or.inl hEq
              · refine Or.inr ?_
                ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
                rintro ⟨hta, htb⟩
                rw [line_subliner_eq_preimage] at hta htb
                simp only [Set.mem_preimage] at hta htb
                have htc : t.1 ≠ cH := fun h => hcH (h ▸ t.2)
                have hEq_amb : line a₁.1 a₂.1 = line b₁.1 b₂.1 :=
                  (line_eq_of_mem hta hca htc).symm.trans (line_eq_of_mem htb hcb htc)
                exact hEq (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, hEq_amb])
            have hmul_of_par : ∀ {a₁ a₂ : A}, a₁ ∈ PA → a₂ ∈ PA →
                (a₁ ≠ a₂ → cH ∈ line a₁.1 a₂.1) → ∃ τ : Scalar A, V a₁ a₂ = τ • V x₁ y₁ := by
              intro a₁ a₂ ha₁P ha₂P hca
              by_cases ha₁₂ : a₁ = a₂
              · subst ha₁₂; exact ⟨0, by rw [hV_zero, zero_smul]⟩
              have hpar := hpar_of_cH ha₁₂ hxy₁ ha₁P ha₂P hx₁P hy₁P (hca ha₁₂) hc1
              have hsub : VecSubparallelFlat (V a₁ a₂).1 (line x₁ y₁) :=
                (vecSubparallelFlat_iff_exists hAffSp ⟨a₁, a₂, rfl⟩ (isFlat_line x₁ y₁)).mpr
                  ⟨(a₁, a₂), mem_vec_self hAffSp a₁ a₂, hpar.1⟩
              have ⟨t, ht, ht_eq⟩ : ∃ t ∈ line x₁ y₁, (V a₁ a₂).1 = vec x₁ t :=
                (Set.ext_iff.mp (flatSubmodule_eq_radiusVec hAffSp (isFlat_line x₁ y₁)
                  (refl_left x₁ y₁)) (V a₁ a₂)).mp hsub
              obtain ⟨r, hr, hvec_r⟩ :=
                (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes x₁ t y₁ |>.mp ht
              exact ⟨⟨r, hr⟩, Subtype.ext (ht_eq.trans hvec_r)⟩
            obtain ⟨τ₂, hτ₂⟩ := hmul_of_par hx₂P hy₂P hc2
            obtain ⟨τ₃, hτ₃⟩ := hmul_of_par hx₃P hy₃P hc3
            obtain ⟨r', hr', hvec_r'⟩ :=
              (isDesarguesian_iff_L_eq_scalarVecMul hAffSp hTh).mp hDes y₁ y₂ y₃ |>.mp hy₂_mem
            set ρ : Scalar A := ⟨r', hr'⟩
            have hVy₁₂ : V y₁ y₂ = ρ • V y₁ y₃ := Subtype.ext hvec_r'
            have hEq1 : V y₁ y₂ = σ • V x₁ x₃ + (τ₂ - 1) • V x₁ y₁ := by
              have hsum : V x₁ y₁ + V y₁ y₂ = V x₁ x₂ + V x₂ y₂ := by
                rw [hV_add, hV_add]
              rw [hV_x, hτ₂] at hsum
              rw [sub_smul, one_smul]
              have := eq_sub_of_add_eq' hsum
              rw [this]; abel
            have hEq2 : V y₁ y₃ = V x₁ x₃ + (τ₃ - 1) • V x₁ y₁ := by
              have hsum : V x₁ y₁ + V y₁ y₃ = V x₁ x₃ + V x₃ y₃ := by
                rw [hV_add, hV_add]
              rw [hτ₃] at hsum
              rw [sub_smul, one_smul]
              have := eq_sub_of_add_eq' hsum
              rw [this]; abel
            have hEq0 : (σ - ρ) • V x₁ x₃ + ((τ₂ - 1) - ρ * (τ₃ - 1)) • V x₁ y₁ = 0 := by
              rw [hEq1, hEq2, smul_add, smul_smul] at hVy₁₂
              have h0 := sub_eq_zero.mpr hVy₁₂
              rw [sub_smul, sub_smul, ← h0]; abel
            have hx₁_not : x₁ ∉ line x₃ y₁ := fun hx₁_mem => by
              rw [line_subliner_eq_preimage] at hx₁_mem
              have hy₁_x : y₁.1 ∈ line x₁.1 x₃.1 :=
                line_comm x₃.1 x₁.1 ▸ mem_line_right_of_mem hx₁_mem
                  (Subtype.coe_ne_coe.mpr hx₁₃.symm)
              exact hc_not (line_eq_of_mem (refl_left x₁.1 x₃.1) hy₁_x
                (Subtype.coe_ne_coe.mpr hxy₁) ▸ hc1)
            have hx₃y₁ : x₃ ≠ y₁ := fun h =>
              hc_not (line_eq_of_mem (refl_left x₁.1 x₃.1) (h ▸ refl_right x₁.1 x₃.1)
                (Subtype.coe_ne_coe.mpr hxy₁) ▸ hc1)
            have hρ_eq : σ = ρ :=
              sub_eq_zero.mp (hli_of_not_mem hx₃y₁ hx₁_not (σ - ρ)
                ((τ₂ - 1) - ρ * (τ₃ - 1)) hEq0).1
            exact hρ_eq ▸ hVy₁₂
          have hzvA : z ≠ v := Subtype.coe_ne_coe.mp hvz.symm
          have hb_zvA : b ∈ line z v := (line_subliner_eq_preimage z v).symm ▸
            (line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm ▸ hb_zj)
          have hV_zb : V z b = σ • V z v := by
            rcases ho_eq with hoi | hoj
            · -- `o_x = i`: `q_x ∈ line i j ⊆ H`, `p_x ∈ A`, `ΛA ∥ line z u`.
              have hq_ij : q_x ∈ line i j := by
                rw [hoi] at hj_qo
                exact mem_line_left_of_mem hj_qo hij.symm
              have hq_not_A : q_x ∉ A := (hP₀_inter_H.symm ▸ hq_ij).2.2
              have hp_P₀ : p_x ∈ P₀ :=
                hP₀.1 z.1 (hzi_sub (refl_left z.1 i)) q_x (hij_sub hq_ij)
                  (line_comm q_x z.1 ▸ mem_line_left_of_mem hz_pq (fun h => hq_not_A (h ▸ z.2)))
              have hp_not_ij : p_x ∉ line i j := fun hp_ij =>
                (hP₀_inter_H.symm ▸ (isFlat_line i j) p_x hp_ij q_x hq_ij hz_pq).2.2 z.2
              set p : A := ⟨p_x, mem_A_of_P₀_not_ij p_x hp_P₀ hp_not_ij⟩
              have hz'_P₀ : z' ∈ P₀ := hP₀.1 p.1 hp_P₀ z.1 (hzi_sub (refl_left z.1 i))
                (hp_cp.2 ▸ hRz').2.2
              have hd_P₀ : d_x ∈ P₀ := hP₀.1 p.1 hp_P₀ a.1 (hzi_sub ha_zi) (hp_cp.2 ▸ hRad).2.2
              have hw_P₀ : w_x ∈ P₀ := hP₀.1 p.1 hp_P₀ u.1 (hzi_sub hu_zi) (hp_cp.2 ▸ hRuw).2.2
              have hz'_not_ij : z' ∉ line i j := fun hz'_ij => by
                have hz_ij : z.1 ∈ line i j :=
                  (isFlat_line i j) q_x hq_ij z' hz'_ij (hq_cp.2 ▸ hR'z').2.2
                exact (hP₀_inter_H.symm ▸ hz_ij).2.2 z.2
              have hΛ_not_ij : ∀ x ∈ ΛX, x ≠ i → x ∉ line i j := fun x hx hxi hx_ij =>
                hz'_not_ij ((hR.2.2.line_eq (show i ∈ Prod.snd '' R from hoi ▸ ⟨(i, o_x), hRo, rfl⟩)
                  hx hxi.symm).symm.trans (line_eq_of_mem (refl_left i j) hx_ij hxi.symm) ▸
                    ⟨(z.1, z'), hRz', rfl⟩)
              have hd_ne_i : d_x ≠ i := fun h =>
                hi_mem.2 (hR_with.props.1.2 a.1 i i (h ▸ hRad) (hoi ▸ hRo) ▸ a.2)
              have hw_ne_i : w_x ≠ i := fun h =>
                hui (hR_with.props.1.2 u.1 i i (h ▸ hRuw) (hoi ▸ hRo))
              set z'A : A := ⟨z', mem_A_of_P₀_not_ij z' hz'_P₀ hz'_not_ij⟩
              set dA : A := ⟨d_x, mem_A_of_P₀_not_ij d_x hd_P₀
                (hΛ_not_ij d_x ⟨(a.1, d_x), hRad, rfl⟩ hd_ne_i)⟩
              set wA : A := ⟨w_x, mem_A_of_P₀_not_ij w_x hw_P₀
                (hΛ_not_ij w_x ⟨(u.1, w_x), hRuw, rfl⟩ hw_ne_i)⟩
              have hz'w : z'A ≠ wA := by
                intro h
                have hEq : z' = w_x := congrArg Subtype.val h
                exact hzuA (Subtype.ext (hR_with.props.1.2 z.1 u.1 z' hRz' (hEq ▸ hRuw)))
              have hline_z'w : line z'A.1 wA.1 = ΛX :=
                hR.2.2.line_eq ⟨(z.1, z'), hRz', rfl⟩ ⟨(u.1, w_x), hRuw, rfl⟩
                  (Subtype.coe_ne_coe.mpr hz'w)
              have hdA_mem : dA ∈ line z'A wA := by
                rw [line_subliner_eq_preimage, hline_z'w]; exact ⟨(a.1, d_x), hRad, rfl⟩
              have hpar_zu_z'w : IsParallel (line z u) (line z'A wA) := by
                rw [isParallel_lines_iff hAffSp.isKRanked_three ⟨z, u, hzuA, rfl⟩
                  ⟨z'A, wA, hz'w, rfl⟩]
                refine ⟨hPA.2 ▸ rank_mono (Set.union_subset
                  (hPA.1 z (hzi_sub (refl_left z.1 i)) u (hzi_sub hu_zi))
                  (hPA.1 z'A hz'_P₀ wA hw_P₀)), Or.inr ?_⟩
                ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
                rintro ⟨ht1, ht2⟩
                rw [line_subliner_eq_preimage] at ht1 ht2
                simp only [Set.mem_preimage] at ht1 ht2
                have hti : t.1 ≠ i := fun h => hi_mem.2 (h ▸ t.2)
                have ht_Λ : t.1 ∈ Prod.snd '' R := by
                  change t.1 ∈ ΛX; rw [← hline_z'w]; exact ht2
                have hEq : line z.1 i = ΛX :=
                  (line_eq_of_mem (hq_a.line_zi_eq_zu ▸ ht1) (refl_right z.1 i) hti).symm.trans
                    (hR.2.2.line_eq ht_Λ
                      (show i ∈ Prod.snd '' R from hoi ▸ ⟨(i, o_x), hRo, rfl⟩) hti)
                exact hzΛ (hEq ▸ refl_left z.1 i)
              have hV_z'd : V z'A dA = σ • V z'A wA :=
                central_preserves (pA := p) hzuA hz'w
                  (fun hp => by
                    rw [line_subliner_eq_preimage] at hp
                    exact hp_not_zi (by rw [hq_a.line_zi_eq_zu]; exact hp))
                  hdA_mem hpar_zu_z'w
                  (by rw [line_subliner_eq_preimage]; exact (hp_cp.2 ▸ hRz').2.2)
                  (by rw [line_subliner_eq_preimage]; exact (hp_cp.2 ▸ hRad).2.2)
                  (by rw [line_subliner_eq_preimage]; exact (hp_cp.2 ▸ hRuw).2.2) hV_za
              exact parallel_preserves (x₂ := dA) hq_not_A (hline_z'w.symm ▸ hq_not_Λ) hz'w hzvA
                (Subtype.coe_ne_coe.mp hz'z)
                hz'_P₀ hd_P₀ hw_P₀ (hzi_sub (refl_left z.1 i)) (hzj_sub hb_zj) (hzj_sub hv_zj)
                hb_zvA (mem_line_left_of_mem (hq_cp.2 ▸ hR'z').2.2 hz'z)
                (fun hne => mem_line_left_of_mem (hq_cp.2 ▸ hR'db).2.2
                  (Subtype.coe_ne_coe.mpr hne))
                (fun hne => mem_line_left_of_mem (hq_cp.2 ▸ hR'wv).2.2
                  (Subtype.coe_ne_coe.mpr hne))
                hV_z'd
            · -- `o_x = j`: `p_x ∈ line i j ⊆ H`, `q_x ∈ A`, `ΛA ∥ line z v`.
              have hp_ij : p_x ∈ line i j := by
                rw [hoj] at ho_pi
                exact mem_line_left_of_mem ho_pi hij.symm
              have hp_not_A : p_x ∉ A := (hP₀_inter_H.symm ▸ hp_ij).2.2
              have hq_P₀ : q_x ∈ P₀ :=
                hP₀.1 z.1 (hzi_sub (refl_left z.1 i)) p_x (hij_sub hp_ij)
                  (line_comm p_x z.1 ▸ mem_line_right_of_mem hz_pq (fun h => hp_not_A (h ▸ z.2)))
              have hq_not_ij : q_x ∉ line i j := fun hq_ij =>
                (hP₀_inter_H.symm ▸ (isFlat_line i j) p_x hp_ij q_x hq_ij hz_pq).2.2 z.2
              set q : A := ⟨q_x, mem_A_of_P₀_not_ij q_x hq_P₀ hq_not_ij⟩
              have hz'_P₀ : z' ∈ P₀ := hP₀.1 q.1 hq_P₀ z.1 (hzi_sub (refl_left z.1 i))
                (mem_line_right_of_mem (hq_cp.2 ▸ hR'z').2.2
                (fun h => hq_not_zj (h ▸ refl_left z.1 j)))
              have hd_P₀ : d_x ∈ P₀ := hP₀.1 q.1 hq_P₀ b.1 (hzj_sub hb_zj)
                (mem_line_right_of_mem (hq_cp.2 ▸ hR'db).2.2
                  (fun h => hq_not_zj (by rw [show q_x = b.1 from h]; exact hb_zj)))
              have hw_P₀ : w_x ∈ P₀ := hP₀.1 q.1 hq_P₀ v.1 (hzj_sub hv_zj)
                (mem_line_right_of_mem (hq_cp.2 ▸ hR'wv).2.2
                  (fun h => hq_not_zj (by rw [show q_x = v.1 from h]; exact hv_zj)))
              have hz'_not_ij : z' ∉ line i j := fun hz'_ij => by
                have hz'_p : z' ≠ p_x := fun h => hp_not_Λ (h ▸ ⟨(z.1, z'), hRz', rfl⟩)
                have hz_ij : z.1 ∈ line i j :=
                  (isFlat_line i j) p_x hp_ij z' hz'_ij
                    (mem_line_right_of_mem (hp_cp.2 ▸ hRz').2.2 hz'_p.symm)
                exact (hP₀_inter_H.symm ▸ hz_ij).2.2 z.2
              have hΛ_not_ij : ∀ x ∈ ΛX, x ≠ j → x ∉ line i j := fun x hx hxj hx_ij =>
                hz'_not_ij ((hR.2.2.line_eq (show j ∈ Prod.snd '' R from hoj ▸ ⟨(i, o_x), hRo, rfl⟩)
                  hx hxj.symm).symm.trans (line_eq_of_mem (refl_right i j) hx_ij hxj.symm) ▸
                    ⟨(z.1, z'), hRz', rfl⟩)
              have hd_ne_j : d_x ≠ j := fun h =>
                hi_mem.2 (hR_with.props.1.2 a.1 i j (h ▸ hRad) (hoj ▸ hRo) ▸ a.2)
              have hw_ne_j : w_x ≠ j := fun h =>
                hui (hR_with.props.1.2 u.1 i j (h ▸ hRuw) (hoj ▸ hRo))
              set z'A : A := ⟨z', mem_A_of_P₀_not_ij z' hz'_P₀ hz'_not_ij⟩
              set dA : A := ⟨d_x, mem_A_of_P₀_not_ij d_x hd_P₀
                (hΛ_not_ij d_x ⟨(a.1, d_x), hRad, rfl⟩ hd_ne_j)⟩
              set wA : A := ⟨w_x, mem_A_of_P₀_not_ij w_x hw_P₀
                (hΛ_not_ij w_x ⟨(u.1, w_x), hRuw, rfl⟩ hw_ne_j)⟩
              have hz'w : z'A ≠ wA := by
                intro h
                have hEq : z' = w_x := congrArg Subtype.val h
                rw [← hEq] at hRuw
                exact hzuA (Subtype.ext (hR_with.props.1.2 z.1 u.1 z' hRz' hRuw))
              have hline_z'w : line z'A.1 wA.1 = ΛX :=
                hR.2.2.line_eq ⟨(z.1, z'), hRz', rfl⟩ ⟨(u.1, w_x), hRuw, rfl⟩
                  (Subtype.coe_ne_coe.mpr hz'w)
              have hdA_mem : dA ∈ line z'A wA := by
                rw [line_subliner_eq_preimage, hline_z'w]; exact ⟨(a.1, d_x), hRad, rfl⟩
              have hV_z'd : V z'A dA = σ • V z'A wA :=
                parallel_preserves hp_not_A (hq_a.line_zi_eq_zu.symm ▸ hp_not_zi) hzuA hz'w
                  (Subtype.coe_ne_coe.mp hz'z.symm)
                  (hzi_sub (refl_left z.1 i)) (hzi_sub ha_zi) (hzi_sub hu_zi)
                  hz'_P₀ hd_P₀ hw_P₀ hdA_mem
                  (mem_line_left_of_mem (hp_cp.2 ▸ hRz').2.2 hz'z.symm)
                  (fun hne => mem_line_left_of_mem (hp_cp.2 ▸ hRad).2.2
                    (Subtype.coe_ne_coe.mpr hne))
                  (fun hne => mem_line_left_of_mem (hp_cp.2 ▸ hRuw).2.2
                    (Subtype.coe_ne_coe.mpr hne))
                  hV_za
              have hpar_z'w_zv : IsParallel (line z'A wA) (line z v) := by
                rw [isParallel_lines_iff hAffSp.isKRanked_three ⟨z'A, wA, hz'w, rfl⟩
                  ⟨z, v, hzvA, rfl⟩]
                refine ⟨hPA.2 ▸ rank_mono (Set.union_subset (hPA.1 z'A hz'_P₀ wA hw_P₀)
                  (hPA.1 z (hzi_sub (refl_left z.1 i)) v (hzj_sub hv_zj))), Or.inr ?_⟩
                ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
                rintro ⟨ht1, ht2⟩
                rw [line_subliner_eq_preimage] at ht1 ht2
                simp only [Set.mem_preimage] at ht1 ht2
                have htj : t.1 ≠ j := fun h => hj (h ▸ t.2)
                have ht_Λ : t.1 ∈ Prod.snd '' R := by
                  change t.1 ∈ ΛX; rw [← hline_z'w]; exact ht1
                have hEq : ΛX = line z.1 j :=
                  (hR.2.2.line_eq ht_Λ
                    (show j ∈ Prod.snd '' R from hoj ▸ ⟨(i, o_x), hRo, rfl⟩) htj).symm.trans
                    (line_eq_of_mem (line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm ▸ ht2)
                      (refl_right z.1 j) htj)
                exact hzΛ (hEq.symm ▸ refl_left z.1 j)
              exact central_preserves (pA := q) hz'w hzvA
                (fun hq => by
                  rw [line_subliner_eq_preimage] at hq
                  exact hq_not_Λ (by rw [← hline_z'w]; exact hq))
                hb_zvA hpar_z'w_zv
                (by rw [line_subliner_eq_preimage]; exact (hq_cp.2 ▸ hR'z').2.2)
                (by rw [line_subliner_eq_preimage]; exact (hq_cp.2 ▸ hR'db).2.2)
                (by rw [line_subliner_eq_preimage]; exact (hq_cp.2 ▸ hR'wv).2.2) hV_z'd
          exact finish_of_par (par_of_V_zb hV_zb)
        -- Subcase 2c (Main Case 2): `o_x ∉ line i j`.
        -- Then `o_x, p_x, q_x ∈ P₀ \ line i j ⊆ A`, and we apply `lemma_24_6_6`!
        have hp_not_ij : p_x ∉ line i j := fun hp_ij =>
          ho_ij (line_eq_of_mem hp_ij (refl_left i j) hpi_ne ▸ ho_pi)
        have hq_not_ij : q_x ∉ line i j := fun hq_ij =>
          ho_ij (line_eq_of_mem hq_ij (refl_right i j) hqj_ne ▸ mem_line_right_of_mem hj_qo hqj_ne)
        have ho_P₀ : o_x ∈ P₀ := by
          have hz_oij : z.1 ∈ flatHull (insert o_x (line i j)) := by
            have hp_oij : p_x ∈ flatHull (insert o_x (line i j)) :=
              (isFlat_flatHull _) o_x (subset_flatHull _ (Set.mem_insert o_x _))
                i (subset_flatHull _ (Set.mem_insert_of_mem o_x (refl_left i j)))
                (mem_line_left_of_mem' ho_pi (fun h => ho_ij (h ▸ refl_left i j)))
            have hq_oij : q_x ∈ flatHull (insert o_x (line i j)) :=
              (isFlat_flatHull _) o_x (subset_flatHull _ (Set.mem_insert o_x _))
                j (subset_flatHull _ (Set.mem_insert_of_mem o_x (refl_right i j)))
                (mem_line_left_of_mem hj_qo (fun h => ho_ij (h ▸ refl_right i j)))
            exact (isFlat_flatHull _) p_x hp_oij q_x hq_oij hz_pq
          have hz_not_ij : z.1 ∉ line i j := fun h => (hP₀_inter_H.symm ▸ h).2.2 z.2
          have ho_zij : o_x ∈ flatHull (insert z.1 (line i j)) :=
            hPS.hasExchange (line i j) (isFlat_line i j) o_x ho_ij z.1 hz_oij hz_not_ij
          have hsub : flatHull (insert z.1 (line i j)) ⊆ P₀ := by
            refine flatHull_minimal hP₀.1 ?_
            rintro t (rfl | ht)
            · exact hzi_sub (refl_left z.1 i)
            · exact hij_sub ht
          exact hsub ho_zij
        have hp_P₀ : p_x ∈ P₀ :=
          hP₀.1 o_x ho_P₀ i (hzi_sub (refl_right z.1 i))
            (mem_line_left_of_mem' ho_pi (fun h => ho_ij (h ▸ refl_left i j)))
        have hq_P₀ : q_x ∈ P₀ :=
          hP₀.1 o_x ho_P₀ j hj_P₀
            (mem_line_left_of_mem hj_qo (fun h => ho_ij (h ▸ refl_right i j)))
        set o : A := ⟨o_x, mem_A_of_P₀_not_ij o_x ho_P₀ ho_ij⟩
        set p : A := ⟨p_x, mem_A_of_P₀_not_ij p_x hp_P₀ hp_not_ij⟩
        set q : A := ⟨q_x, mem_A_of_P₀_not_ij q_x hq_P₀ hq_not_ij⟩
        set PA : Set A := (Subtype.val : A → X) ⁻¹' P₀
        set ΛA : Set A := (Subtype.val : A → X) ⁻¹' ΛX
        have hPA : IsPlane PA :=
          (isNormalCompletion_of_isLong_three hPC hAffSp.isLong_three).2 P₀ hP₀ (fun hsub => by
            have hzH : z.1 ∈ flatHull (Set.univ \ A) := hsub (hzi_sub (refl_left z.1 i))
            rw [flatHull_eq_self hH.1] at hzH; exact hzH.2 z.2)
        have hΛA : IsLine ΛA :=
          isLine_preimage_of_isCompletion hPC.1 hR.2.2 (fun hsub => by
            have hoH : o.1 ∈ flatHull (Set.univ \ A) := hsub ⟨(i, o.1), hRo, rfl⟩
            rw [flatHull_eq_self hH.1] at hoH; exact hoH.2 o.2)
        have hΛX_sub_P₀ : ΛX ⊆ P₀ := by
          have hz'_P₀ : z' ∈ P₀ := hP₀.1 p.1 hp_P₀ z.1 (hzi_sub (refl_left z.1 i))
            (hp_cp.2 ▸ hRz').2.2
          have hoz' : o.1 ≠ z' := fun h => by
            have hiz : i = z.1 := hR.1.choose_spec |> fun _ =>
              hR_with.props.1.2 i z.1 o.1 hRo (h ▸ hRz')
            exact hzi hiz.symm
          rw [show ΛX = line o.1 z' from
            (hR.2.2.line_eq ⟨(i, o.1), hRo, rfl⟩ ⟨(z.1, z'), hRz', rfl⟩ hoz').symm]
          exact hP₀.1 o.1 ho_P₀ z' hz'_P₀
        have hΛA_sub_PA : ΛA ⊆ PA := fun x hx => hΛX_sub_P₀ hx
        have hTzuv : IsTriangle z u v := isTriangle_of_not_mem_line hzuA (fun hv_zu => by
          rw [line_subliner_eq_preimage] at hv_zu
          exact hj_not_zi (((line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm).symm.trans
            (line_eq_of_mem (refl_left z.1 i) (hq_a.line_zi_eq_zu ▸ hv_zu) hvz.symm)) ▸
              refl_right z.1 j))
        have hTopq : IsTriangle o p q := isTriangle_of_not_mem_line
          (Subtype.coe_ne_coe.mp hpo.symm) (fun hq_op => by
            rw [line_subliner_eq_preimage] at hq_op
            have hEq : line o.1 p.1 = line p.1 i := by
              rw [line_comm o.1 p.1]
              exact line_eq_of_mem (refl_left p.1 i) ho_pi hpo
            have hq_pi : q.1 ∈ line p.1 i := hEq ▸ hq_op
            have hz_pi : z.1 ∈ line p.1 i :=
              (isFlat_line p.1 i) p.1 (refl_left p.1 i) q.1 hq_pi hz_pq
            exact hp_not_zi (mem_line_left_of_mem' hz_pi hzi))
        have hzu_op : line z u ∩ line o p = ∅ := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨ht1, ht2⟩
          rw [line_subliner_eq_preimage] at ht1 ht2
          have ht_zi : t.1 ∈ line z.1 i := hq_a.line_zi_eq_zu ▸ ht1
          have ht_pi : t.1 ∈ line p.1 i :=
            (line_eq_of_mem (refl_left p.1 i) ho_pi hpo).symm ▸ (line_comm o.1 p.1 ▸ ht2)
          have hti : t.1 ≠ i := fun h => hi_mem.2 (h ▸ t.2)
          exact hp_not_zi (line_eq_of_mem ht_zi (refl_right z.1 i) hti ▸
            mem_line_left_of_mem' ht_pi hti)
        have hzv_oq : line z v ∩ line o q = ∅ := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨ht1, ht2⟩
          rw [line_subliner_eq_preimage] at ht1 ht2
          have ht_zj : t.1 ∈ line z.1 j :=
            line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm ▸ ht1
          have ht_qj : t.1 ∈ line q.1 j :=
            (line_eq_of_mem (refl_left q.1 j) (mem_line_right_of_mem hj_qo hqj_ne) hqo).symm ▸
              (line_comm o.1 q.1 ▸ ht2)
          have htj : t.1 ≠ j := fun h => hj (h ▸ t.2)
          exact hq_not_zj (line_eq_of_mem ht_zj (refl_right z.1 j) htj ▸
            mem_line_left_of_mem' ht_qj htj)
        have hΛ_op : ΛA ∩ line o p = {o} := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨htΛ, ht_op⟩; by_contra hto
            rw [line_subliner_eq_preimage] at ht_op
            have hp_Λ : p.1 ∈ ΛX := by
              change p.1 ∈ Prod.snd '' R
              rw [← hR.2.2.line_eq (show o.1 ∈ Prod.snd '' R from ⟨(i, o.1), hRo, rfl⟩) htΛ
                (Subtype.coe_ne_coe.mpr (Ne.symm hto))]
              exact mem_line_right_of_mem ht_op (Subtype.coe_ne_coe.mpr (Ne.symm hto))
            exact hp_not_Λ hp_Λ
          · rintro rfl; exact ⟨⟨(i, o.1), hRo, rfl⟩, refl_left o p⟩
        have hΛ_oq : ΛA ∩ line o q = {o} := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨htΛ, ht_oq⟩; by_contra hto
            rw [line_subliner_eq_preimage] at ht_oq
            have hq_Λ : q.1 ∈ ΛX := by
              change q.1 ∈ Prod.snd '' R
              rw [← hR.2.2.line_eq (show o.1 ∈ Prod.snd '' R from ⟨(i, o.1), hRo, rfl⟩) htΛ
                (Subtype.coe_ne_coe.mpr (Ne.symm hto))]
              exact mem_line_right_of_mem ht_oq (Subtype.coe_ne_coe.mpr (Ne.symm hto))
            exact hq_not_Λ hq_Λ
          · rintro rfl; exact ⟨⟨(i, o.1), hRo, rfl⟩, refl_left o q⟩
        -- Helper: three lines in `PA` meeting at `x ∈ X` are paraconcurrent in `A`.
        have paraconc_of_meet : ∀ {u' v' : A} {x : X},
            p ≠ u' → q ≠ v' → u'.1 ∈ P₀ → v'.1 ∈ P₀ →
            x ∈ ΛX → x ∈ line p.1 u'.1 → x ∈ line q.1 v'.1 →
            AreParaconcurrent ({ΛA, line p u', line q v'} : Set (Set A)) := by
          intro u' v' x hpu' hqv' hu'P hv'P hxΛ hx_pu hx_qv
          have hL1 : IsLine ΛA := hΛA
          have hL2 : IsLine (line p u') := ⟨p, u', hpu', rfl⟩
          have hL3 : IsLine (line q v') := ⟨q, v', hqv', rfl⟩
          have hall_lines : ∀ L ∈ ({ΛA, line p u', line q v'} : Set (Set A)), IsLine L := by
            rintro L (rfl | rfl | rfl) <;> assumption
          by_cases hxA : x ∈ A
          · refine Or.inr ⟨hall_lines, ⟨⟨x, hxA⟩, ?_, ?_⟩⟩
            · rintro L (rfl | rfl | rfl)
              · exact hxΛ
              · exact (line_subliner_eq_preimage p u').symm ▸ hx_pu
              · exact (line_subliner_eq_preimage q v').symm ▸ hx_qv
            · intro t ht
              have ht1 : t ∈ ΛA := ht ΛA (by simp)
              have ht2 : t ∈ line p u' := ht (line p u') (by simp)
              have hne : ΛA ≠ line p u' := fun h =>
                hp_not_Λ (show p ∈ ΛA from h ▸ refl_left p u')
              have hconc := Concurrent.of_inter_nonempty_ne hL1 hL2 hne ⟨t, ht1, ht2⟩
              exact hconc.2.2.unique ⟨ht1, ht2⟩ ⟨hxΛ, (line_subliner_eq_preimage p u').symm ▸ hx_pu⟩
          · refine Or.inl ⟨hall_lines, ?_⟩
            have h_amb1 : flatHull (Subtype.val '' ΛA : Set X) = ΛX := by
              have h := (ambient_line_of_subliner_line hL1).1
              obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := hL1.exists_two_ne
              exact h.eq_of_mem_two hR.2.2 (subset_flatHull _ ⟨x₁, hx₁, rfl⟩)
                (subset_flatHull _ ⟨x₂, hx₂, rfl⟩) hx₁ hx₂ (Subtype.coe_ne_coe.mpr hx₁₂)
            have h_amb2 : flatHull (Subtype.val '' (line p u' : Set A) : Set X) = line p.1 u'.1 :=
              (ambient_line_of_subliner_line hL2).1.line_eq
                (subset_flatHull _ ⟨p, refl_left p u', rfl⟩)
                (subset_flatHull _ ⟨u', refl_right p u', rfl⟩) (Subtype.coe_ne_coe.mpr hpu') |>.symm
            have h_amb3 : flatHull (Subtype.val '' (line q v' : Set A) : Set X) = line q.1 v'.1 :=
              (ambient_line_of_subliner_line hL3).1.line_eq
                (subset_flatHull _ ⟨q, refl_left q v', rfl⟩)
                (subset_flatHull _ ⟨v', refl_right q v', rfl⟩) (Subtype.coe_ne_coe.mpr hqv') |>.symm
            have hpar_of_x : ∀ {L M : Set A}, IsLine L → IsLine M → L ⊆ PA → M ⊆ PA →
                x ∈ flatHull (Subtype.val '' L : Set X) →
                x ∈ flatHull (Subtype.val '' M : Set X) → IsParallel L M := by
              intro L M hL hM hLP hMP hxL hxM
              rw [isParallel_lines_iff hAffSp.isKRanked_three hL hM]
              refine ⟨hPA.2 ▸ rank_mono (Set.union_subset hLP hMP), ?_⟩
              by_cases hEq : L = M
              · exact Or.inl hEq
              · refine Or.inr ?_
                ext t; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
                rintro ⟨htL, htM⟩
                have htx : t.1 ≠ x := fun h => hxA (h ▸ t.2)
                have hEq_amb := (ambient_line_of_subliner_line hL).1.eq_of_mem_two
                  (ambient_line_of_subliner_line hM).1
                  (subset_flatHull _ ⟨t, htL, rfl⟩) hxL
                  (subset_flatHull _ ⟨t, htM, rfl⟩) hxM htx
                have := congrArg (fun S => (Subtype.val : A → X) ⁻¹' S) hEq_amb
                rw [(ambient_line_of_subliner_line hL).2,
                    (ambient_line_of_subliner_line hM).2] at this
                exact hEq this
            have hpu'_sub : line p u' ⊆ PA := hPA.1 p hp_P₀ u' hu'P
            have hqv'_sub : line q v' ⊆ PA := hPA.1 q hq_P₀ v' hv'P
            rintro L (rfl | rfl | rfl) M (rfl | rfl | rfl)
            · exact isParallel_refl _
            · exact hpar_of_x hL1 hL2 hΛA_sub_PA hpu'_sub (h_amb1.symm ▸ hxΛ) (h_amb2.symm ▸ hx_pu)
            · exact hpar_of_x hL1 hL3 hΛA_sub_PA hqv'_sub (h_amb1.symm ▸ hxΛ) (h_amb3.symm ▸ hx_qv)
            · exact hpar_of_x hL2 hL1 hpu'_sub hΛA_sub_PA (h_amb2.symm ▸ hx_pu) (h_amb1.symm ▸ hxΛ)
            · exact isParallel_refl _
            · exact hpar_of_x hL2 hL3 hpu'_sub hqv'_sub (h_amb2.symm ▸ hx_pu) (h_amb3.symm ▸ hx_qv)
            · exact hpar_of_x hL3 hL1 hqv'_sub hΛA_sub_PA (h_amb3.symm ▸ hx_qv) (h_amb1.symm ▸ hxΛ)
            · exact hpar_of_x hL3 hL2 hqv'_sub hpu'_sub (h_amb3.symm ▸ hx_qv) (h_amb2.symm ▸ hx_pu)
            · exact isParallel_refl _
        have hpara1 : AreParaconcurrent ({ΛA, line p u, line q v} : Set (Set A)) :=
          paraconc_of_meet
            (fun h => hp_not_zi (by rw [show p_x = u.1 from congrArg Subtype.val h]; exact hu_zi))
            (fun h => hq_not_zj (by rw [show q_x = v.1 from congrArg Subtype.val h]; exact hv_zj))
            (hzi_sub hu_zi) (hzj_sub hv_zj)
            ⟨(u.1, w_x), hRuw, rfl⟩ (hp_cp.2 ▸ hRuw).2.2
            (mem_line_right_of_mem (hq_cp.2 ▸ hR'wv).2.2
              (fun h => hq_not_zj (by rw [show q_x = v.1 from h]; exact hv_zj)))
        have hpara2 : AreParaconcurrent ({ΛA, line p a, line q b} : Set (Set A)) :=
          paraconc_of_meet
            (fun h => hp_not_zi (by rw [show p_x = a.1 from congrArg Subtype.val h]; exact ha_zi))
            (fun h => hq_not_zj (by rw [show q_x = b.1 from congrArg Subtype.val h]; exact hb_zj))
            (hzi_sub ha_zi) (hzj_sub hb_zj)
            ⟨(a.1, d_x), hRad, rfl⟩ (hp_cp.2 ▸ hRad).2.2
            (mem_line_right_of_mem (hq_cp.2 ▸ hR'db).2.2
              (fun h => hq_not_zj (by rw [show q_x = b.1 from h]; exact hb_zj)))
        exact finish_of_par (lemma_24_6_6 hAffSp hDes hPA
          (hzi_sub (refl_left z.1 i)) (hzi_sub hu_zi) (hzj_sub hv_zj)
          ho_P₀ hp_P₀ hq_P₀ hTzuv hTopq ((line_subliner_eq_preimage p q).symm ▸ hz_pq)
          hzu_op hzv_oq hΛA hΛA_sub_PA hΛ_op hΛ_oq hpara1 ha_zuA hazA
          ((line_subliner_eq_preimage z v).symm ▸
            (line_eq_of_mem (refl_left z.1 j) hv_zj hvz.symm ▸ hb_zj))
          hpara2 (fun β hβ => by rw [hs_eq]; exact hcenter β hβ))
    -- Package `proportion z.1 a.1 u.1 i` as a `FiniteProscalar X`.
    have hne_inf : proportion z.1 a.1 u.1 i ≠ inftyProscalar X :=
      mt (proportion_eq_inftyProscalar_iff hPS hq_a).mp (fun h => hi_mem.2 (h ▸ a.2))
    refine ⟨⟨proportion z.1 a.1 u.1 i, ⟨⟨z.1, a.1, u.1, i, hPap, rfl⟩, hne_inf⟩⟩, ?_⟩
    dsimp only
    rw [← hs_eq]
    exact psiA_eq_portion hPC hAffSp _ hi_mem.2 (mem_proportion_self hPS hq_a)

end Liner
