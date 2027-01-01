import LeanGeom.Liner.ProjectiveClassifications.LenzBarlotti

/-!
# Lenz–Barlotti Classification (Chapter 34, §34.9, Theorem 34.9.1)

Classifies `lenzBarlottiFigure P` into the 18 Lenz–Barlotti types by splitting on the
7 Lenz types of `lenzFigure P` (Theorem 34.8.1).
-/

namespace Liner

open scoped Cardinal

universe u

section CoreLemmas

variable {P : Type u} [Liner P]

/-- `lenzBarlottiFigure P` is invariant under automorphisms of `P`. -/
lemma mem_lenzBarlottiFigure_map_equiv {p : P} {L : DualPlane P}
    (h : (p, L) ∈ lenzBarlottiFigure P) (Φ : LinerEquiv P P) :
    (Φ p, ⟨Φ '' L.1, (Φ.isLine_image_iff L.1).mpr L.2⟩) ∈ lenzBarlottiFigure P :=
  h.map_equiv Φ

/-- If `P` is Desarguesian and `IsLong P 4`, then `lenzBarlottiFigure P = Set.univ`. -/
lemma lenzBarlottiFigure_eq_univ_of_isDesarguesian (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hDes : IsDesarguesian P) : lenzBarlottiFigure P = Set.univ := by
  obtain ⟨B⟩ := exists_projectiveBase hPP h4
  exact (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr
    ⟨B, ((B.ternar_isCorps_tfae hPP h4).out 3 1).mp hDes⟩

/-- Duality correspondence for `lenzBarlottiFigure`. -/
lemma mem_lenzBarlottiFigure_dual_iff (hPP : IsProjectivePlane P) (p : P) (L : DualPlane P) :
    letI := dualLiner hPP
    (L, ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩) ∈ lenzBarlottiFigure (DualPlane P) ↔
      (p, L) ∈ lenzBarlottiFigure P :=
  (isPointLineTransitive_iff_dual hPP L.2).symm

/-- Given `q ∉ M.1` with `(q, M) ∈ lenzBarlottiFigure P` and `p ≠ q`, `p ∉ M.1`, there is an
automorphism of `P` that does not fix `p`. -/
lemma exists_aut_ne_of_mem_lenzBarlottiFigure (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    {p q : P} {M : DualPlane P} (hqM : q ∉ M.1) (htr : (q, M) ∈ lenzBarlottiFigure P)
    (hpq : p ≠ q) (hpM : p ∉ M.1) : ∃ Φ : LinerEquiv P P, Φ p ≠ p := by
  have hne_qp_M : line q p ≠ M.1 := fun e => hqM (e ▸ refl_left q p)
  obtain ⟨s, ⟨hs_qp, hsM⟩, -⟩ := hPP.existsUnique_inter ⟨q, p, hpq.symm, rfl⟩ M.2 hne_qp_M
  have hcard : (4 : Cardinal.{u}) ≤ #(line q p) := h4 (line q p) ⟨q, p, hpq.symm, rfl⟩
  have hlt : #({q, p, s} : Set P) < #(line q p) :=
    calc #({q, p, s} : Set P) ≤ #({p, s} : Set P) + 1 := Cardinal.mk_insert_le
      _ ≤ (#({s} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
      _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
      _ < 4 := by norm_num
      _ ≤ #(line q p) := hcard
  obtain ⟨y, hy_qp, hy_not⟩ := Set.not_subset.mp (fun hsub =>
    not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
  have hyM : y ∉ M.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
    ⟨q, p, hpq.symm, rfl⟩ M.2 hne_qp_M).unique ⟨hy_qp, h1⟩ ⟨hs_qp, hsM⟩)
  obtain ⟨Φ, -, hΦp⟩ := htr p y
    (fun | Or.inl e => hpq e | Or.inr e => hpM e) hy_qp
    (fun | Or.inl e => hy_not.1 e | Or.inr e => hyM e)
  exact ⟨Φ, fun e => hy_not.2.1 (hΦp.symm.trans e)⟩

/-- Case `full` (Lenz type `□`): `P` has Lenz–Barlotti type `(□∘)` or `(□■)`. -/
lemma lenzBarlotti_of_lenz_full (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hLenz : HasLenzFigure P .full) :
    HasLenzBarlottiFigure P .fullEmpty ∨ HasLenzBarlottiFigure P .fullFull := by
  by_cases h : ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧ (p, L) ∈ lenzBarlottiFigure P
  · right
    obtain ⟨p, L, hpL, htr⟩ := h
    obtain ⟨a, haL, b, hbL, hab⟩ := L.2.exists_two_ne
    have hp_ab : p ∉ line a b := by rwa [L.2.line_eq haL hbL hab]
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hab hp_ab
    have hinf : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq haL hbL hab
    have h_o : IsPointLineTransitive P B.o (B.infLine hPP) := by rwa [hBo, hinf]
    have h_h : IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) := by
      have hm : (B.horizInf hPP, ⟨B.infLine hPP, B.isLine_infLine hPP⟩) ∈ lenzFigure P := by
        rw [hLenz]; exact refl_left _ _
      exact hm.2
    have h_v : IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) := by
      have hm : (B.vertInf hPP, ⟨B.infLine hPP, B.isLine_infLine hPP⟩) ∈ lenzFigure P := by
        rw [hLenz]; exact refl_right _ _
      exact hm.2
    have hC := ((B.ternar_isCorps_tfae hPP h4).out 2 1).mp (And.intro h_o (And.intro h_h h_v))
    exact (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr ⟨B, hC⟩
  · left
    push Not at h
    ext ⟨p, L⟩
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro htr
      by_contra hpL
      exact h p L hpL htr
    · intro hpL
      have hm : (p, L) ∈ lenzFigure P := by rw [hLenz]; exact hpL
      exact hm.2

/-- Helper: if `P` has Lenz figure `(+)` at `(p, L)` (with `p ∈ L`), then every automorphism
of `P` fixes `p` and `L`. -/
lemma aut_fixes_of_lenz_pointAndLine (hPP : IsProjectivePlane P) {p : P} {L : DualPlane P}
    (hpL : p ∈ L.1)
    (hfig : lenzFigure P = {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)})
    (Φ : LinerEquiv P P) : Φ p = p ∧ Φ '' L.1 = L.1 := by
  have hL_fix : Φ '' L.1 = L.1 := by
    obtain ⟨a, haL, b, hbL, hab⟩ := L.2.exists_two_ne
    obtain ⟨c, hc_ab, hca, hcb⟩ := hPP.isLong_three.exists_third_point hab
    have hcL : c ∈ L.1 := (L.2.line_eq haL hbL hab).symm ▸ hc_ab
    -- Among `a, b, c ∈ L`, at least one is not `Φ⁻¹ p`
    have hex : ∃ x ∈ L.1, Φ x ≠ p := by
      by_cases h1 : Φ a = p
      · exact ⟨b, hbL, fun h2 => hab (Φ.injective (h1.trans h2.symm))⟩
      · exact ⟨a, haL, h1⟩
    obtain ⟨x, hxL, hΦx⟩ := hex
    have hx_in : (x, L) ∈ lenzFigure P := by rw [hfig]; exact Or.inl ⟨hxL, rfl⟩
    let L' : DualPlane P := ⟨Φ '' L.1, (Φ.isLine_image_iff L.1).mpr L.2⟩
    have himg : (Φ x, L') ∈ lenzFigure P := ⟨⟨x, hxL, rfl⟩, hx_in.2.map_equiv Φ⟩
    rw [hfig] at himg
    rcases himg with ⟨-, hEq⟩ | ⟨hEq, -⟩
    · exact congrArg Subtype.val hEq
    · exact absurd hEq hΦx
  refine ⟨?_, hL_fix⟩
  by_contra hne
  obtain ⟨r, hrL⟩ := hPP.exists_not_mem_line L.2
  have hΦpL : Φ p ∈ L.1 := hL_fix ▸ ⟨p, hpL, rfl⟩
  have hne_r : Φ p ≠ r := fun e => hrL (e ▸ hΦpL)
  let N : DualPlane P := ⟨line (Φ p) r, ⟨Φ p, r, hne_r, rfl⟩⟩
  let N₀ : DualPlane P := ⟨Φ.symm '' N.1, (Φ.symm.isLine_image_iff N.1).mpr N.2⟩
  have hpN₀ : p ∈ N₀.1 := ⟨Φ p, refl_left _ _, Φ.symm_apply_apply p⟩
  have h0 : (p, N₀) ∈ lenzFigure P := by rw [hfig]; exact Or.inr ⟨rfl, hpN₀⟩
  have hNeq : Φ '' N₀.1 = N.1 := by
    ext z; simp only [N₀, Set.mem_image, exists_exists_and_eq_and, Φ.apply_symm_apply]
    exact ⟨fun ⟨w, hw, hzw⟩ => hzw ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  have himg : (Φ p, N) ∈ lenzFigure P := ⟨refl_left _ _, hNeq ▸ h0.2.map_equiv Φ⟩
  rw [hfig] at himg
  rcases himg with ⟨-, hEq⟩ | ⟨hEq, -⟩
  · exact hrL ((congrArg Subtype.val hEq) ▸ refl_right (Φ p) r)
  · exact hne hEq

/-- Case `pointAndLine` (Lenz type `+`): `P` has Lenz–Barlotti type `(+∘)`. -/
lemma lenzBarlotti_of_lenz_pointAndLine (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hLenz : HasLenzFigure P .pointAndLine) :
    HasLenzBarlottiFigure P .plusEmpty := by
  obtain ⟨p, L, hpL, hfig⟩ := hLenz
  refine ⟨p, L, hpL, ?_⟩
  ext ⟨q, M⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro htr
    by_cases hqM : q ∈ M.1
    · have hm : (q, M) ∈ lenzFigure P := ⟨hqM, htr⟩
      rwa [hfig] at hm
    · exfalso
      have h_no_full : lenzBarlottiFigure P ≠ Set.univ := by
        intro hfull
        obtain ⟨r, hrL⟩ := hPP.exists_not_mem_line L.2
        obtain ⟨s, hsL, hsp⟩ := L.2.exists_ne p
        have hrs : r ≠ s := fun e => hrL (e ▸ hsL)
        let N : DualPlane P := ⟨line r s, ⟨r, s, hrs, rfl⟩⟩
        have h_in : (r, N) ∈ lenzFigure P :=
          ⟨refl_left r s, show (r, N) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ _⟩
        rw [hfig] at h_in
        rcases h_in with ⟨hrL', -⟩ | ⟨hrp, -⟩
        · exact hrL hrL'
        · dsimp only at hrp; exact hrL (hrp ▸ hpL)
      by_cases hqp : p = q
      · -- `q = p`, `p ∉ M.1`
        subst hqp
        have hLM : L.1 ≠ M.1 := fun e => hqM (e ▸ hpL)
        obtain ⟨h, ⟨hhL, hhM⟩, -⟩ := hPP.existsUnique_inter L.2 M.2 hLM
        obtain ⟨o, hoM, hoh⟩ := M.2.exists_ne h
        have hhp : h ≠ p := fun e => hqM (e ▸ hhM)
        have ho_hp : o ∉ line h p := by
          rw [L.2.line_eq hhL hpL hhp]
          intro hoL
          exact hoh ((hPP.existsUnique_inter L.2 M.2 hLM).unique ⟨hoL, hoM⟩ ⟨hhL, hhM⟩)
        obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hhp ho_hp
        have hinf : B.infLine hPP = L.1 := by
          unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hhL hpL hhp
        have hM_eq : line B.o (B.horizInf hPP) = M.1 := by
          rw [hBo, hBh]; exact M.2.line_eq hoM hhM hoh
        have hAP := B.affPlane_isAffinePlane hPP h4
        have hVT : (B.toAffineBase hPP h4).IsVertTranslation :=
          (B.isPointLineTransitive_vertInf_infLine_iff hPP h4).mp (by
            rw [hBv, hinf]; exact (show (p, L) ∈
            lenzFigure P by rw [hfig]; exact Or.inl ⟨hpL, rfl⟩).2)
        have hVS : (B.toAffineBase hPP h4).IsVertShear hAP :=
          (B.isPointLineTransitive_vertInf_vertAxis_iff hPP h4).mp (by
            rw [hBv]
            exact (show (p, ⟨line B.o p,
              ⟨B.o, p, hBv ▸ (B.vertInf_ne_o hPP).symm, rfl⟩⟩) ∈ lenzFigure P by
              rw [hfig]; exact Or.inr ⟨rfl, refl_right _ _⟩).2)
        have hVSc : (B.toAffineBase hPP h4).IsVertScale :=
          (B.isPointLineTransitive_vertInf_horizAxis_iff hPP h4).mp (by rwa [hBv, hM_eq])
        have hRA :=
          (((B.toAffineBase hPP h4).isVertTranslation_and_isVertScale_tfae hAP).out 1 4).mp
          (And.intro hVT hVSc)
        have hLD :=
          (((B.toAffineBase hPP h4).isVertTranslation_and_isVertShear_tfae hAP).out 1 3).mp
          (And.intro hVT hVS)
        have hC : (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsDistrib ∧
            (B.toTernar hPP h4).IsAssoc :=
          ⟨hRA.1, ⟨hLD.2.1, hRA.2.1⟩, hRA.2.2⟩
        exact h_no_full ((hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr ⟨B, hC⟩)
      · by_cases hpM : p ∈ M.1
        · by_cases hML : M = L
          · -- `M = L`, `q ∉ L.1`: `(q, L)` + `(x, L)` for all `x ∈ L` → Desarguesian!
            subst M
            obtain ⟨a, haL, b, hbL, hab⟩ := L.2.exists_two_ne
            have hq_ab : q ∉ line a b := by rwa [L.2.line_eq haL hbL hab]
            obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hab hq_ab
            have hinf : B.infLine hPP = L.1 := by
              unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq haL hbL hab
            have h_o : IsPointLineTransitive P B.o (B.infLine hPP) := by rwa [hBo, hinf]
            have h_h : IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) := by
              have hm : (B.horizInf hPP, L) ∈ lenzFigure P := by
                rw [hfig]; exact Or.inl ⟨hinf ▸ refl_left _ _, rfl⟩
              rw [hinf]; exact hm.2
            have h_v : IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) := by
              have hm : (B.vertInf hPP, L) ∈ lenzFigure P := by
                rw [hfig]; exact Or.inl ⟨hinf ▸ refl_right _ _, rfl⟩
              rw [hinf]; exact hm.2
            have hC :=
              ((B.ternar_isCorps_tfae hPP h4).out 2 1).mp (And.intro h_o (And.intro h_h h_v))
            exact h_no_full ((hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr ⟨B, hC⟩)
          · by_cases hqL : q ∈ L.1
            · -- `M ≠ L`, `p ∈ M`, `q ∈ L`, `q ∉ M`:
              -- `IsHorizScale ∧ IsVertShear ∧ IsHorizTranslation` → corps!
              obtain ⟨o, hoM, hop⟩ := M.2.exists_ne p
              have hqp' : q ≠ p := fun e => hqM (e ▸ hpM)
              have ho_qp : o ∉ line q p := by
                rw [L.2.line_eq hqL hpL hqp']
                intro hoL
                exact hop ((hPP.existsUnique_inter L.2 M.2
                  (fun e => hML (Subtype.ext e.symm))).unique
                  ⟨hoL, hoM⟩ ⟨hpL, hpM⟩)
              obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hqp' ho_qp
              have hinf : B.infLine hPP = L.1 := by
                unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hqL hpL hqp'
              have hM_eq : line B.o (B.vertInf hPP) = M.1 := by
                rw [hBo, hBv]; exact M.2.line_eq hoM hpM hop
              have hAP := B.affPlane_isAffinePlane hPP h4
              have hHS : (B.toAffineBase hPP h4).IsHorizScale :=
                (B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4).mp (by rwa [hBh, hM_eq])
              have hVS : (B.toAffineBase hPP h4).IsVertShear hAP :=
                (B.isPointLineTransitive_vertInf_vertAxis_iff hPP h4).mp (by
                  rw [hM_eq, hBv]
                  exact (show (p, M) ∈ lenzFigure P by rw [hfig]; exact Or.inr ⟨rfl, hpM⟩).2)
              have hHT : (B.toAffineBase hPP h4).IsHorizTranslation :=
                (B.isPointLineTransitive_horizInf_infLine_iff hPP h4).mp (by
                  rw [hBh, hinf]
                  exact (show (q, L) ∈ lenzFigure P by rw [hfig]; exact Or.inl ⟨hqL, rfl⟩).2)
              have hC := (((B.toAffineBase hPP h4).isCorps_scales_tfae hAP).out 3 1).mp
                (And.intro hHS (And.intro hVS hHT))
              exact h_no_full ((hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr ⟨B, hC⟩)
            · -- `M ≠ L`, `p ∈ M`, `q ∉ L`, `q ∉ M`: any non-id `Φ ∈ autCentralAxial P q M`
              -- fixes `L` setwise, hence fixes `L` pointwise,
              -- so `Φ` fixes `L ∪ M`, hence `Φ = 1`, contradiction!
              obtain ⟨x, hxL, hxp⟩ := L.2.exists_ne p
              have hxM : x ∉ M.1 := fun h1 => hxp ((hPP.existsUnique_inter L.2 M.2
                (fun e => hML (Subtype.ext e.symm))).unique ⟨hxL, h1⟩ ⟨hpL, hpM⟩)
              have hxq : x ≠ q := fun e => hqL (e ▸ hxL)
              have hne_qx_M : line q x ≠ M.1 := fun e => hqM (e ▸ refl_left q x)
              obtain ⟨s, ⟨hs_qx, hsM⟩, -⟩ :=
                hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M
              have hlt : #({q, x, s} : Set P) < #(line q x) :=
                calc #({q, x, s} : Set P) ≤ #({x, s} : Set P) + 1 := Cardinal.mk_insert_le
                  _ ≤ (#({s} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
                  _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
                  _ < 4 := by norm_num
                  _ ≤ #(line q x) := h4 (line q x) ⟨q, x, hxq.symm, rfl⟩
              obtain ⟨y, hy_qx, hy_not⟩ := Set.not_subset.mp (fun hsub =>
                not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
              have hyM : y ∉ M.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
                ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M).unique ⟨hy_qx, h1⟩ ⟨hs_qx, hsM⟩)
              obtain ⟨Φ, -, hΦx⟩ := htr x y
                (fun | Or.inl e => hxq e | Or.inr e => hxM e) hy_qx
                (fun | Or.inl e => hy_not.1 e | Or.inr e => hyM e)
              have hΦL := (aut_fixes_of_lenz_pointAndLine hPP hpL hfig Φ).2
              have hyL : y ∈ L.1 := hΦL ▸ ⟨x, hxL, hΦx⟩
              have hne_qx_L : line q x ≠ L.1 := fun e => hqL (e ▸ refl_left q x)
              exact hy_not.2.1 ((hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ L.2 hne_qx_L).unique
                ⟨hy_qx, hyL⟩ ⟨refl_right q x, hxL⟩)
        · obtain ⟨Φ, hΦ⟩ := exists_aut_ne_of_mem_lenzBarlottiFigure hPP h4 hqM htr hqp hpM
          exact hΦ (aut_fixes_of_lenz_pointAndLine hPP hpL hfig Φ).1
  · intro h1
    have hm : (q, M) ∈ lenzFigure P := by rw [hfig]; exact h1
    exact hm.2

/-- If `P` has Lenz figure `line` at `L`, then every automorphism of `P` fixes `L` setwise. -/
lemma aut_fixes_of_lenz_line {L : DualPlane P}
    (hfig : lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L})
    (Φ : LinerEquiv P P) : Φ '' L.1 = L.1 := by
  obtain ⟨a, haL, -, -, -⟩ := L.2.exists_two_ne
  have ha_in : (a, L) ∈ lenzFigure P := by rw [hfig]; exact ⟨haL, rfl⟩
  let L' : DualPlane P := ⟨Φ '' L.1, (Φ.isLine_image_iff L.1).mpr L.2⟩
  have himg : (Φ a, L') ∈ lenzFigure P := ⟨⟨a, haL, rfl⟩, ha_in.2.map_equiv Φ⟩
  rw [hfig] at himg
  exact congrArg Subtype.val himg.2

/-- If `P` has Lenz figure `line` at `L`, then every non-incident `(q, M) ∈ lenzBarlottiFigure P`
must satisfy `q ∈ L.1` and `M ≠ L`. -/
lemma mem_line_and_ne_of_lenz_line (hPP : IsProjectivePlane P) (h4 : IsLong P 4) {L : DualPlane P}
    (hfig : lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L})
    {q : P} {M : DualPlane P} (hqM : q ∉ M.1) (htr : (q, M) ∈ lenzBarlottiFigure P) :
    q ∈ L.1 ∧ M ≠ L := by
  have h_no_full : lenzBarlottiFigure P ≠ Set.univ := by
    intro hfull
    obtain ⟨r, hrL⟩ := hPP.exists_not_mem_line L.2
    obtain ⟨s, hsL, -, -, -⟩ := L.2.exists_two_ne
    have hrs : r ≠ s := fun e => hrL (e ▸ hsL)
    let N : DualPlane P := ⟨line r s, ⟨r, s, hrs, rfl⟩⟩
    have h_in : (r, N) ∈ lenzFigure P :=
      ⟨refl_left r s, show (r, N) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ _⟩
    rw [hfig] at h_in
    exact hrL h_in.1
  have hML : M ≠ L := by
    intro hML
    subst M
    obtain ⟨a, haL, b, hbL, hab⟩ := L.2.exists_two_ne
    have hq_ab : q ∉ line a b := by rwa [L.2.line_eq haL hbL hab]
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hab hq_ab
    have hinf : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq haL hbL hab
    have h_o : IsPointLineTransitive P B.o (B.infLine hPP) := by rwa [hBo, hinf]
    have h_h : IsPointLineTransitive P (B.horizInf hPP) (B.infLine hPP) := by
      have hm : (B.horizInf hPP, L) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hinf ▸ refl_left _ _, rfl⟩
      rw [hinf]; exact hm.2
    have h_v : IsPointLineTransitive P (B.vertInf hPP) (B.infLine hPP) := by
      have hm : (B.vertInf hPP, L) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hinf ▸ refl_right _ _, rfl⟩
      rw [hinf]; exact hm.2
    have hC := ((B.ternar_isCorps_tfae hPP h4).out 2 1).mp (And.intro h_o (And.intro h_h h_v))
    exact h_no_full ((hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr ⟨B, hC⟩)
  refine ⟨?_, hML⟩
  by_contra hqL
  obtain ⟨u, ⟨huL, huM⟩, -⟩ := hPP.existsUnique_inter L.2 M.2 (fun e => hML (Subtype.ext e.symm))
  obtain ⟨x, hxL, hxu⟩ := L.2.exists_ne u
  have hxM : x ∉ M.1 := fun h1 => hxu ((hPP.existsUnique_inter L.2 M.2
    (fun e => hML (Subtype.ext e.symm))).unique ⟨hxL, h1⟩ ⟨huL, huM⟩)
  have hxq : x ≠ q := fun e => hqL (e ▸ hxL)
  have hne_qx_M : line q x ≠ M.1 := fun e => hqM (e ▸ refl_left q x)
  obtain ⟨s, ⟨hs_qx, hsM⟩, -⟩ := hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M
  have hlt : #({q, x, s} : Set P) < #(line q x) :=
    calc #({q, x, s} : Set P) ≤ #({x, s} : Set P) + 1 := Cardinal.mk_insert_le
      _ ≤ (#({s} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
      _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
      _ < 4 := by norm_num
      _ ≤ #(line q x) := h4 (line q x) ⟨q, x, hxq.symm, rfl⟩
  obtain ⟨y, hy_qx, hy_not⟩ := Set.not_subset.mp (fun hsub =>
    not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
  have hyM : y ∉ M.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
    ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M).unique ⟨hy_qx, h1⟩ ⟨hs_qx, hsM⟩)
  obtain ⟨Φ, -, hΦx⟩ := htr x y
    (fun | Or.inl e => hxq e | Or.inr e => hxM e) hy_qx
    (fun | Or.inl e => hy_not.1 e | Or.inr e => hyM e)
  have hΦL := aut_fixes_of_lenz_line hfig Φ
  have hyL : y ∈ L.1 := hΦL ▸ ⟨x, hxL, hΦx⟩
  have hne_qx_L : line q x ≠ L.1 := fun e => hqL (e ▸ refl_left q x)
  exact hy_not.2.1 ((hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ L.2 hne_qx_L).unique
    ⟨hy_qx, hyL⟩ ⟨refl_right q x, hxL⟩)

/-- Reusable Ostrom bridge: if `L` is a line in a 4-long projective plane `P` and `φ` is an
irreflexive involution on `L` such that for `x ∈ L` and `M ≠ L`,
`(x, M) ∈ LB_P ↔ (φ x).1 ∈ M.1` (for at least one `M` through `φ x` per `x`), then `P` has
order 9 (`IsKBalancedWith P 2 10`). -/
lemma isKBalancedWith_ten_of_involution (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)
    {L : DualPlane P} (φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1})
    (hinv : Function.Involutive φ) (hirrefl : ∀ x, φ x ≠ x)
    (h_imp : ∀ (x : {x : P // x ∈ L.1}) (M : DualPlane P),
      M ≠ L → (x.1, M) ∈ lenzBarlottiFigure P → (φ x).1 ∈ M.1)
    (h_ex : ∀ x : {x : P // x ∈ L.1},
      ∃ M : DualPlane P, M ≠ L ∧ (φ x).1 ∈ M.1 ∧ (x.1, M) ∈ lenzBarlottiFigure P) :
    IsKBalancedWith P 2 10 := by
  obtain ⟨h, hhL, v, hvL, hhv⟩ := L.2.exists_two_ne
  obtain ⟨o, hoL⟩ := hPP.exists_not_mem_line L.2
  have ho_hv : o ∉ line h v := by rwa [L.2.line_eq hhL hvL hhv]
  obtain ⟨B, -, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hhv ho_hv
  have hinf : B.infLine hPP = L.1 := by
    unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hhL hvL hhv
  have hAP := B.affPlane_isAffinePlane hPP h4
  let X := B.affPlane hPP
  -- Small-order hypothesis for `X`: `¬ IsLong X 7 → IsDesarguesian X`
  have hSmall7 : ¬ IsLong X 7 → IsDesarguesian X := by
    intro hnot7
    have hnot8 : ¬ IsLong P 8 := by
      intro h8; apply hnot7; intro S hS
      obtain ⟨a, b, hab, rfl⟩ := hS
      have hab' : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
      have hne : line a.1 b.1 ≠ B.infLine hPP := fun e => a.2.2 (e ▸ refl_left a.1 b.1)
      obtain ⟨q, ⟨hq_ab, hqI⟩, hqu⟩ :=
        hPP.existsUnique_inter ⟨a.1, b.1, hab', rfl⟩ (B.isLine_infLine hPP) hne
      have himg : Subtype.val '' (line a b : Set X) = line a.1 b.1 \ {q} := by
        ext z; simp only [Set.mem_image, line_subliner_eq_preimage, Set.mem_preimage,
          Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨w, hw⟩, hwL, h⟩ =>
          ⟨h ▸ hwL, fun e => hw.2 (by rw [show w = q from h.trans e]; exact hqI)⟩,
          fun ⟨hzL, hzq⟩ => ⟨⟨z, Set.mem_univ _, fun hI => hzq (hqu z ⟨hzL, hI⟩)⟩, hzL, rfl⟩⟩
      have hmk : #(line a b : Set X) = #(line a.1 b.1 \ {q} : Set P) := by
        rw [← himg, Cardinal.mk_image_eq Subtype.val_injective]
      rw [hmk, mk_sdiff_singleton_eq_sub_one hq_ab]
      have h8L : (8 : Cardinal.{u}) ≤ #(line a.1 b.1) := h8 _ ⟨a.1, b.1, hab', rfl⟩
      have hadd := cardSubOne_add_one (le_trans (by norm_num) h8L)
      by_contra hlt; push Not at hlt
      have hle6 : cardSubOne #(line a.1 b.1) ≤ (6 : ℕ) :=
        cardinal_le_nat_of_lt_succ (by simpa using hlt)
      have hlt8 : cardSubOne #(line a.1 b.1) + 1 < 8 :=
        calc cardSubOne #(line a.1 b.1) + 1 ≤ (6 : ℕ) + 1 := add_le_add hle6 le_rfl
          _ < 8 := by norm_num
      rw [hadd] at hlt8; exact not_lt_of_ge h8L hlt8
    exact ((B.ternar_isCorps_tfae hPP h4).out 3 4).mp (hSmall8 hnot8)
  -- Projective closure of a line `S` in `X` and its infinity point on `L`
  have hbar_ex : ∀ {S : Set X}, IsLine S →
      ∃ M : DualPlane P, M ≠ L ∧ ∀ z : X, z ∈ S ↔ z.1 ∈ M.1 := by
    intro S hS
    obtain ⟨a, b, hab, rfl⟩ := hS
    have hab' : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
    refine ⟨⟨line a.1 b.1, ⟨a.1, b.1, hab', rfl⟩⟩,
      fun e => a.2.2 (hinf.symm ▸ (congrArg Subtype.val e) ▸ refl_left a.1 b.1),
      fun _ => Iff.rfl⟩
  -- Map `x ∈ L.1` to the direction `dirOf x : Boundary X`
  have hdir_ex : ∀ x : {x : P // x ∈ L.1}, ∃ d : Boundary X,
      ∀ S : Set X, S ∈ d.1 ↔ ∃ M : DualPlane P, M ≠ L ∧ x.1 ∈ M.1 ∧ ∀ z : X, z ∈ S ↔ z.1 ∈ M.1 := by
    intro x
    have hox : B.o ≠ x.1 := fun e => B.o_not_mem_infLine hPP (hinf.symm ▸ e ▸ x.2)
    obtain ⟨r, hr_ox, hro, hrx⟩ := hPP.isLong_three.exists_third_point hox
    have hrI : r ∉ B.infLine hPP := fun hI => hrx ((hPP.existsUnique_inter ⟨B.o, x.1, hox, rfl⟩
      (B.isLine_infLine hPP) (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left _ _))).unique
      ⟨hr_ox, hI⟩ ⟨refl_right _ _, hinf.symm ▸ x.2⟩)
    let o' : X := ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩
    let r' : X := ⟨r, Set.mem_univ _, hrI⟩
    have hor' : o' ≠ r' := fun e => hro (congrArg Subtype.val e).symm
    refine ⟨hAP.direction ⟨o', r', hor', rfl⟩, fun S => ?_⟩
    rw [hAP.mem_direction_iff ⟨o', r', hor', rfl⟩]
    constructor
    · rintro ⟨hS, hpar⟩
      obtain ⟨M, hML, hMS⟩ := hbar_ex hS
      refine ⟨M, hML, ?_, hMS⟩
      have hline_or : line B.o r = line B.o x.1 := line_eq_of_mem (refl_left _ _) hr_ox hro.symm
      rcases (hAP.isParallel_iff hS ⟨o', r', hor', rfl⟩).mp hpar with rfl | hdisj
      · have hMeq : M.1 = line B.o x.1 := by
          rw [← hline_or]
          exact (M.2.line_eq ((hMS o').mp (refl_left o' r')) ((hMS r').mp (refl_right o' r'))
            hro.symm).symm
        exact hMeq ▸ refl_right B.o x.1
      · have hne_M : M.1 ≠ line B.o x.1 := by
          intro h1
          have : o' ∈ S ∩ line o' r' := ⟨(hMS o').mpr (h1 ▸ refl_left B.o x.1), refl_left o' r'⟩
          rw [hdisj] at this; exact this
        obtain ⟨q, ⟨hqM, hq_ox⟩, -⟩ := hPP.existsUnique_inter M.2 ⟨B.o, x.1, hox, rfl⟩ hne_M
        have hqI : q ∈ B.infLine hPP := by
          by_contra hq
          have : (⟨q, Set.mem_univ _, hq⟩ : X) ∈ S ∩ line o' r' :=
            ⟨(hMS _).mpr hqM, show q ∈ line B.o r from hline_or.symm ▸ hq_ox⟩
          rw [hdisj] at this; exact this
        have hqx := (hPP.existsUnique_inter ⟨B.o, x.1, hox, rfl⟩ (B.isLine_infLine hPP)
          (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left _ _))).unique
          ⟨hq_ox, hqI⟩ ⟨refl_right _ _, hinf.symm ▸ x.2⟩
        exact hqx ▸ hqM
    · rintro ⟨M, hML, hxM, hMS⟩
      have hne_ML : M.1 ≠ B.infLine hPP := fun e => hML (Subtype.ext (e.trans hinf))
      obtain ⟨a, haM, hax⟩ := M.2.exists_ne x.1
      obtain ⟨b, hb_ax, hba, hbx⟩ := hPP.isLong_three.exists_third_point hax
      have hbM : b ∈ M.1 := (M.2.line_eq haM hxM hax).symm ▸ hb_ax
      have haI : a ∉ B.infLine hPP := fun hI => hax ((hPP.existsUnique_inter M.2
        (B.isLine_infLine hPP) hne_ML).unique ⟨haM, hI⟩ ⟨hxM, hinf.symm ▸ x.2⟩)
      have hbI : b ∉ B.infLine hPP := fun hI => hbx ((hPP.existsUnique_inter M.2
        (B.isLine_infLine hPP) hne_ML).unique ⟨hbM, hI⟩ ⟨hxM, hinf.symm ▸ x.2⟩)
      let a' : X := ⟨a, Set.mem_univ _, haI⟩
      let b' : X := ⟨b, Set.mem_univ _, hbI⟩
      have hab' : a' ≠ b' := fun e => hba (congrArg Subtype.val e).symm
      have hS_eq : S = line a' b' := by
        ext z; rw [hMS z]; change z.1 ∈ M.1 ↔ z.1 ∈ line a b
        rw [M.2.line_eq haM hbM hba.symm]
      have hS : IsLine S := hS_eq ▸ ⟨a', b', hab', rfl⟩
      refine ⟨hS, (hAP.isParallel_iff hS ⟨o', r', hor', rfl⟩).mpr ?_⟩
      by_cases heq : S = line o' r'
      · exact Or.inl heq
      · right; ext ⟨z, hz⟩
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hz1 hz2
        have hline_or : line B.o r = line B.o x.1 := line_eq_of_mem (refl_left _ _) hr_ox hro.symm
        have hne_M : M.1 ≠ line B.o x.1 := by
          intro h1; apply heq; ext w; rw [hMS w, h1, ← hline_or]; rfl
        have hzx := (hPP.existsUnique_inter M.2 ⟨B.o, x.1, hox, rfl⟩ hne_M).unique
          ⟨(hMS ⟨z, hz⟩).mp hz1, hline_or ▸ hz2⟩ ⟨hxM, refl_right B.o x.1⟩
        exact hz.2 (by rw [show z = x.1 from hzx, hinf]; exact x.2)
  let dirOf : {x : P // x ∈ L.1} → Boundary X := fun x => Classical.choose (hdir_ex x)
  have hdirOf_spec : ∀ (x : {x : P // x ∈ L.1}) (S : Set X),
      S ∈ (dirOf x).1 ↔ ∃ M : DualPlane P, M ≠ L ∧ x.1 ∈ M.1 ∧ ∀ z : X, z ∈ S ↔ z.1 ∈ M.1 :=
    fun x => Classical.choose_spec (hdir_ex x)
  have hdirOf_bij : Function.Bijective dirOf := by
    constructor
    · intro x y hxy
      obtain ⟨S, hS⟩ := (dirOf x).isSpread.2 ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩
      obtain ⟨M₁, hM₁L, hxM₁, hM₁S⟩ := (hdirOf_spec x S).mp hS.1.1
      obtain ⟨M₂, -, hyM₂, hM₂S⟩ := (hdirOf_spec y S).mp (hxy ▸ hS.1.1)
      obtain ⟨a, haS, b, hbS, hab⟩ := ((dirOf x).isSpread.1 S hS.1.1).exists_two_ne
      have hM_eq : M₁.1 = M₂.1 := M₁.2.eq_of_mem_two M₂.2 ((hM₁S a).mp haS) ((hM₁S b).mp hbS)
        ((hM₂S a).mp haS) ((hM₂S b).mp hbS) (fun e => hab (Subtype.ext e))
      exact Subtype.ext ((hPP.existsUnique_inter M₁.2 L.2 (fun e => hM₁L (Subtype.ext e))).unique
        ⟨hxM₁, x.2⟩ ⟨hM_eq.symm ▸ hyM₂, y.2⟩)
    · intro d
      obtain ⟨S, hS⟩ := d.isSpread.2 ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩
      obtain ⟨M, hML, hMS⟩ := hbar_ex (d.isSpread.1 S hS.1.1)
      obtain ⟨x, ⟨hxM, hxL⟩, -⟩ :=
        hPP.existsUnique_inter M.2 L.2 (fun e => hML (Subtype.ext e))
      refine ⟨⟨x, hxL⟩, ?_⟩
      have hS_in : S ∈ (dirOf ⟨x, hxL⟩).1 := (hdirOf_spec ⟨x, hxL⟩ S).mpr ⟨M, hML, hxM, hMS⟩
      exact (hAP.direction_eq_of_mem hS_in).symm.trans (hAP.direction_eq_of_mem hS.1.1)
  -- Show `(dirOf x, dirOf y) ∈ hyperscaleFigure X ↔ y = φ x`
  have hfig_iff : ∀ x y : {x : P // x ∈ L.1},
      (dirOf x, dirOf y) ∈ hyperscaleFigure X ↔ y = φ x := by
    intro x y
    constructor
    · rintro ⟨S, hSy, hS_hs⟩
      obtain ⟨M, hML, hyM, hMS⟩ := (hdirOf_spec y S).mp hSy
      have hne_xy : x ≠ y := fun e => hS_hs.2.1 (e ▸ hSy)
      have hne_ML : M.1 ≠ B.infLine hPP := fun e => hML (Subtype.ext (e.trans hinf))
      have hxM : x.1 ∉ M.1 := fun h1 => hne_xy (Subtype.ext ((hPP.existsUnique_inter M.2 L.2
        (fun e => hML (Subtype.ext e))).unique ⟨h1, x.2⟩ ⟨hyM, y.2⟩))
      -- Show `(x.1, M) ∈ lenzBarlottiFigure P` from `IsHyperscalePair (dirOf x) S`
      have htr : IsPointLineTransitive P x.1 M.1 := by
        obtain ⟨a, haM⟩ := hPP.exists_not_mem_line M.2
        -- Pick `a ∉ M.1 ∪ L.1`
        obtain ⟨a, haM, haL⟩ : ∃ a : P, a ∉ M.1 ∧ a ∉ L.1 := by
          obtain ⟨q, hqL, hqy⟩ := L.2.exists_ne y.1
          have hqM : q ∉ M.1 := fun h1 => hqy ((hPP.existsUnique_inter M.2 L.2
            (fun e => hML (Subtype.ext e))).unique ⟨h1, hqL⟩ ⟨hyM, y.2⟩)
          obtain ⟨r, hrM, hry⟩ := M.2.exists_ne y.1
          have hrL : r ∉ L.1 := fun h1 => hry ((hPP.existsUnique_inter M.2 L.2
            (fun e => hML (Subtype.ext e))).unique ⟨hrM, h1⟩ ⟨hyM, y.2⟩)
          have hqr : q ≠ r := fun e => hrL (e ▸ hqL)
          obtain ⟨a, ha_qr, haq, har⟩ := hPP.isLong_three.exists_third_point hqr
          refine ⟨a, fun h1 => har ((hPP.existsUnique_inter ⟨q, r, hqr, rfl⟩ M.2
            (fun e => hqM (e ▸ refl_left q r))).unique ⟨ha_qr, h1⟩ ⟨refl_right q r, hrM⟩),
            fun h1 => haq ((hPP.existsUnique_inter ⟨q, r, hqr, rfl⟩ L.2
            (fun e => hrL (e ▸ refl_right q r))).unique ⟨ha_qr, h1⟩ ⟨refl_left q r, hqL⟩)⟩
        apply isPointLineTransitive_of_transitive_on_line hPP M.2 (a := a)
          (fun | Or.inl e => haL (e ▸ x.2) | Or.inr e => haM e)
        intro z hz hz_out
        by_cases hza : z = a
        · exact ⟨1, (autCentralAxial P x.1 M.1).one_mem, hza.symm⟩
        have hzM : z ∉ M.1 := fun e => hz_out (Or.inr e)
        have hzx : z ≠ x.1 := fun e => hz_out (Or.inl e)
        have hzL : z ∉ L.1 := fun h1 => hzx ((hPP.existsUnique_inter
          ⟨x.1, a, fun e => haL (e ▸ x.2), rfl⟩ L.2
          (fun e => haL (e ▸ refl_right _ _))).unique ⟨hz, h1⟩ ⟨refl_left _ _, x.2⟩)
        let a' : X := ⟨a, Set.mem_univ _, hinf.symm ▸ haL⟩
        let z' : X := ⟨z, Set.mem_univ _, hinf.symm ▸ hzL⟩
        have hD_in : line a' z' ∈ (dirOf x).1 := (hdirOf_spec x _).mpr
          ⟨⟨line a z, ⟨a, z, Ne.symm hza, rfl⟩⟩,
            fun e => haL (by rw [← show line a z =
              L.1 from congrArg Subtype.val e]; exact refl_left a z),
            by change x.1 ∈ line a z; rw [line_eq_of_mem
              (refl_right x.1 a) hz (Ne.symm hza)]; exact refl_left x.1 a,
            fun _ => Iff.rfl⟩
        obtain ⟨Φ, hΦa, hΦS⟩ := hS_hs.2.2 (line a' z') hD_in a' (refl_left a' z')
          z' (refl_right a' z') (fun h1 => haM ((hMS a').mp h1)) (fun h1 => hzM ((hMS z').mp h1))
        obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4
          (show x.1 ∈ B.infLine hPP by rw [hinf]; exact x.2)
          M.2 hne_ML (fun w hw => hΦS ((hMS w).mpr hw))
          (fun e => hza (congrArg Subtype.val (hΦa.symm.trans e))) (by rw [hΦa]; exact hz)
        exact ⟨A, hA, (hAext a').trans (congrArg Subtype.val hΦa)⟩
      have hφxM : (φ x).1 ∈ M.1 := h_imp x M hML htr
      exact Subtype.ext ((hPP.existsUnique_inter M.2 L.2 (fun e => hML (Subtype.ext e))).unique
        ⟨hyM, y.2⟩ ⟨hφxM, (φ x).2⟩)
    · rintro rfl
      obtain ⟨M, hML, hφM, htr⟩ := h_ex x
      have hne_ML : M.1 ≠ B.infLine hPP := fun e => hML (Subtype.ext (e.trans hinf))
      let S : Set X := {z : X | z.1 ∈ M.1}
      have hS_in : S ∈ (dirOf (φ x)).1 := (hdirOf_spec (φ x) S).mpr ⟨M, hML, hφM, fun _ => Iff.rfl⟩
      have hS_line : IsLine S := (dirOf (φ x)).isSpread.1 S hS_in
      refine ⟨S, hS_in, hS_line, fun hSx => hirrefl x (hdirOf_bij.1
        ((hAP.direction_eq_of_mem hS_in).symm.trans (hAP.direction_eq_of_mem hSx))), ?_⟩
      intro D hDx a haD b hbD haS hbS
      obtain ⟨N, hNL, hxN, hND⟩ := (hdirOf_spec x D).mp hDx
      have hb_xa : b.1 ∈ line x.1 a.1 := by
        have hax : x.1 ≠ a.1 := fun e => a.2.2 (hinf.symm ▸ e ▸ x.2)
        have hN_eq : N.1 = line x.1 a.1 := (N.2.line_eq hxN ((hND a).mp haD) hax).symm
        exact hN_eq ▸ (hND b).mp hbD
      obtain ⟨A, hA, hAa⟩ := htr a.1 b.1
        (fun | Or.inl e => a.2.2 (hinf.symm ▸ e ▸ x.2) | Or.inr e => haS e)
        hb_xa (fun | Or.inl e => b.2.2 (hinf.symm ▸ e ▸ x.2) | Or.inr e => hbS e)
      have hAinf : A '' B.infLine hPP = B.infLine hPP := by
        rw [hinf]
        have hline : line (φ x).1 x.1 = L.1 :=
          L.2.line_eq (φ x).2 x.2 (fun e => hirrefl x (Subtype.ext e))
        rw [← hline]; exact hA.1 (φ x).1
      have haff := B.image_affPlane_of_image_infLine hPP hAinf
      exact ⟨A.restrictSets haff, Subtype.ext hAa, fun w hw => Subtype.ext (hA.2 hw)⟩
  -- Apply Ostrom's Lemma 33.6.28
  have hinv_fig : IsRelInvolution (hyperscaleFigure X) := by
    refine ⟨?_, ?_⟩
    · intro d₁ d₂ d₃ h12 h13
      obtain ⟨x, rfl⟩ := hdirOf_bij.2 d₁
      obtain ⟨y, rfl⟩ := hdirOf_bij.2 d₂
      obtain ⟨z, rfl⟩ := hdirOf_bij.2 d₃
      rw [(hfig_iff x y).mp h12, (hfig_iff x z).mp h13]
    · intro d₁ d₂
      obtain ⟨x, rfl⟩ := hdirOf_bij.2 d₁
      obtain ⟨y, rfl⟩ := hdirOf_bij.2 d₂
      rw [hfig_iff, hfig_iff]
      exact ⟨fun h => by rw [h, hinv], fun h => by rw [h, hinv]⟩
  have hdom : Prod.fst '' hyperscaleFigure X = Set.univ := by
    ext d; simp only [Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := hdirOf_bij.2 d
    exact ⟨(dirOf x, dirOf (φ x)), (hfig_iff x (φ x)).mpr rfl, rfl⟩
  have h9 := (ostrom_involution_order_nine hAP hSmall7 hinv_fig hdom).1
  rw [isKBalancedWith_two_iff]
  intro M hM
  by_cases hML : M = B.infLine hPP
  · rw [hML, hinf]
    have heq : #(L.1) = #(Boundary X) :=
      Cardinal.mk_congr (Equiv.ofBijective dirOf hdirOf_bij)
    rw [heq]; exact (ostrom_involution_order_nine hAP hSmall7 hinv_fig hdom).2.1
  · obtain ⟨q, ⟨hqM, hqI⟩, hqu⟩ := hPP.existsUnique_inter hM (B.isLine_infLine hPP) hML
    let S : Set X := {z : X | z.1 ∈ M}
    have hS_line : IsLine S := by
      obtain ⟨a, haM, haq⟩ := hM.exists_ne q
      obtain ⟨b, hb_aq, hba, hbq⟩ := hPP.isLong_three.exists_third_point haq
      have hbM : b ∈ M := (hM.line_eq haM hqM haq).symm ▸ hb_aq
      have haI : a ∉ B.infLine hPP := fun hI => haq (hqu a ⟨haM, hI⟩)
      have hbI : b ∉ B.infLine hPP := fun hI => hbq (hqu b ⟨hbM, hI⟩)
      refine ⟨⟨a, Set.mem_univ _, haI⟩, ⟨b, Set.mem_univ _, hbI⟩,
        fun e => hba (congrArg Subtype.val e).symm, ?_⟩
      ext z; change z.1 ∈ M ↔ z.1 ∈ line a b; rw [hM.line_eq haM hbM hba.symm]
    have himg : Subtype.val '' S = M \ {q} := by
      ext z; simp only [S, Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨w, hw⟩, hwM, h⟩ => ⟨h ▸ hwM, fun e =>
        hw.2 (by rw [show w = q from h.trans e]; exact hqI)⟩,
        fun ⟨hzM, hzq⟩ => ⟨⟨z, Set.mem_univ _, fun hI => hzq (hqu z ⟨hzM, hI⟩)⟩, hzM, rfl⟩⟩
    have hmk : #(M \ {q} : Set P) = 9 := by
      rw [← himg, Cardinal.mk_image_eq Subtype.val_injective]; exact h9.mk_line hS_line
    rw [mk_sdiff_singleton_eq_sub_one hqM] at hmk
    have h1 : (1 : Cardinal.{u}) ≤ #M := le_trans (by norm_num) (hPP.isLong_three M hM)
    rw [← cardSubOne_add_one h1, hmk]; norm_num

/-- Case `line` (Lenz type `-`): `P` has Lenz–Barlotti type `(-∘)`, `(-‖)`, or `(- //)`. -/
lemma lenzBarlotti_of_lenz_line (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)
    (hLenz : HasLenzFigure P .line) :
    HasLenzBarlottiFigure P .lineEmpty ∨
    HasLenzBarlottiFigure P .lineParallel ∨
    HasLenzBarlottiFigure P .lineInv := by
  obtain ⟨L, hfig⟩ := hLenz
  -- Claim 34.9.9: every `(q, M) ∈ LB_P \ L_P` has `q ∈ L`, `M ≠ L`, and
  -- `({q} × ℒ_o) ∪ ({o} × ℒ_q) ⊆ LB_P` where `{o} = L ∩ M`.
  have hclaim9 : ∀ (q : P) (M : DualPlane P), (q, M) ∈ lenzBarlottiFigure P → q ∉ M.1 →
      ∃ (hqL : q ∈ L.1) (o : P), o ∈ L.1 ∧ o ∈ M.1 ∧ q ≠ o ∧
        (∀ N : DualPlane P, o ∈ N.1 → (q, N) ∈ lenzBarlottiFigure P) ∧
        (∀ N : DualPlane P, q ∈ N.1 → (o, N) ∈ lenzBarlottiFigure P) := by
    intro q M htr hqM
    obtain ⟨hqL, hML⟩ := mem_line_and_ne_of_lenz_line hPP h4 hfig hqM htr
    obtain ⟨o, ⟨hoL, hoM⟩, -⟩ := hPP.existsUnique_inter L.2 M.2 (fun e => hML (Subtype.ext e.symm))
    have hqo : q ≠ o := fun e => hqM (e ▸ hoM)
    have hqL_tr : IsPointLineTransitive P q L.1 := (show (q, L) ∈ lenzFigure P by
      rw [hfig]; exact ⟨hqL, rfl⟩).2
    have hqo_tr : IsPointPointTransitive P q o := fun N hN hoN =>
      hqL_tr.of_inter_line hPP L.2 M.2 hN (fun e => hML (Subtype.ext e.symm)) hoL hoM hoN htr
    have hoq_tr : IsPointPointTransitive P o q := (isPointPointTransitive_comm hPP hqo).mp hqo_tr
    exact ⟨hqL, o, hoL, hoM, hqo, fun N hoN => hqo_tr N.1 N.2 hoN, fun N hqN => hoq_tr N.1 N.2 hqN⟩
  -- Uniqueness of partner: if `(q, ℒ_o) ⊆ LB_P` and `(q, ℒ_o') ⊆ LB_P` with `o, o' ∈ L \ {q}`,
  -- then `o = o'` (otherwise `o_0 ∈ P \ L` gives `(o_0, line q o_0) ∈ L_P`).
  have hpartner_uniq : ∀ {q o₁ o₂ : P}, q ∈ L.1 → o₁ ∈ L.1 → o₂ ∈ L.1 →
      (∀ N : DualPlane P, o₁ ∈ N.1 → (q, N) ∈ lenzBarlottiFigure P) →
      (∀ N : DualPlane P, o₂ ∈ N.1 → (q, N) ∈ lenzBarlottiFigure P) → o₁ = o₂ := by
    intro q o₁ o₂ hqL ho₁L ho₂L h1 h2
    by_contra hne
    obtain ⟨r, hrL⟩ := hPP.exists_not_mem_line L.2
    have hro₁ : r ≠ o₁ := fun e => hrL (e ▸ ho₁L)
    have hro₂ : r ≠ o₂ := fun e => hrL (e ▸ ho₂L)
    have hrq : r ≠ q := fun e => hrL (e ▸ hqL)
    have hne_N : line r o₁ ≠ line r o₂ := fun e => hne ((hPP.existsUnique_inter
      ⟨r, o₁, hro₁, rfl⟩ L.2 (fun e1 => hrL (e1 ▸ refl_left r o₁))).unique
      ⟨refl_right r o₁, ho₁L⟩ ⟨e ▸ refl_right r o₂, ho₂L⟩)
    have hqr_tr : IsPointPointTransitive P q r := fun N hN hrN =>
      (h1 ⟨line r o₁, ⟨r, o₁, hro₁, rfl⟩⟩ (refl_right r o₁)).of_inter_line hPP
        ⟨r, o₁, hro₁, rfl⟩ ⟨r, o₂, hro₂, rfl⟩ hN hne_N (refl_left r o₁) (refl_left r o₂) hrN
        (h2 ⟨line r o₂, ⟨r, o₂, hro₂, rfl⟩⟩ (refl_right r o₂))
    have hrq_tr : IsPointPointTransitive P r q :=
      (isPointPointTransitive_comm hPP hrq.symm).mp hqr_tr
    have h_in : (r, ⟨line r q, ⟨r, q, hrq, rfl⟩⟩) ∈ lenzFigure P :=
      ⟨refl_left r q, hrq_tr (line r q) ⟨r, q, hrq, rfl⟩ (refl_right r q)⟩
    rw [hfig] at h_in
    exact hrL h_in.1
  by_cases h1 : ∀ (q : P) (M : DualPlane P), (q, M) ∈ lenzBarlottiFigure P → q ∈ M.1
  · left
    refine ⟨L, ?_⟩
    ext ⟨q, M⟩; simp only [Set.mem_ofPred_eq]
    constructor
    · intro htr; have hm : (q, M) ∈ lenzFigure P := ⟨h1 q M htr, htr⟩; rwa [hfig] at hm
    · intro h; exact (show (q, M) ∈ lenzFigure P by rw [hfig]; exact h).2
  push Not at h1
  obtain ⟨a, A, haA_tr, haA_not⟩ := h1
  obtain ⟨haL, a', ha'L, ha'A, haa', ha_tr, ha'_tr⟩ := hclaim9 a A haA_tr haA_not
  by_cases h2 : ∀ (b : P) (B : DualPlane P), (b, B) ∈ lenzBarlottiFigure P →
      (b ∈ L.1 ∧ B = L) ∨ (b = a ∧ a' ∈ B.1) ∨ (b = a' ∧ a ∈ B.1)
  · right; left
    refine ⟨L, a, a', haL, ha'L, haa', ?_⟩
    ext ⟨x, M⟩; simp only [Set.mem_ofPred_eq]
    refine ⟨h2 x M, ?_⟩
    rintro (⟨hxL, rfl⟩ | ⟨rfl, ha'M⟩ | ⟨rfl, haM⟩)
    · exact (show (x, M) ∈ lenzFigure P by rw [hfig]; exact ⟨hxL, rfl⟩).2
    · exact ha_tr M ha'M
    · exact ha'_tr M haM
  · right; right
    push Not at h2
    obtain ⟨b, B, hbB_tr, hbB_not⟩ := h2
    have hbB_not_mem : b ∉ B.1 := fun hbB => by
      have hm : (b, B) ∈ lenzFigure P := ⟨hbB, hbB_tr⟩
      rw [hfig] at hm; exact hbB_not.1 hm.1 hm.2
    obtain ⟨hbL, b', hb'L, hb'B, hbb', hb_tr, hb'_tr⟩ := hclaim9 b B hbB_tr hbB_not_mem
    have hba : b ≠ a := fun e => by
      subst e; have := hpartner_uniq hbL ha'L hb'L ha_tr hb_tr
      exact hbB_not.2.1 rfl (this ▸ hb'B)
    have hba' : b ≠ a' := fun e => by
      subst e; have := hpartner_uniq hbL haL hb'L ha'_tr hb_tr
      exact hbB_not.2.2 rfl (this ▸ hb'B)
    -- For every `x ∈ L.1`, find its unique partner `φ x ∈ L.1`
    have hpartner_ex : ∀ x : {x : P // x ∈ L.1}, ∃ y : {x : P // x ∈ L.1},
        y ≠ x ∧ (∀ N : DualPlane P, y.1 ∈ N.1 → (x.1, N) ∈ lenzBarlottiFigure P) ∧
        (∀ N : DualPlane P, x.1 ∈ N.1 → (y.1, N) ∈ lenzBarlottiFigure P) := by
      intro x
      by_cases hxa : x.1 = a
      · exact ⟨⟨a', ha'L⟩, fun e => haa' (hxa.symm.trans (congrArg Subtype.val e).symm),
          hxa.symm ▸ ha_tr, hxa.symm ▸ ha'_tr⟩
      by_cases hxa' : x.1 = a'
      · exact ⟨⟨a, haL⟩, fun e => haa' ((congrArg Subtype.val e).trans hxa'),
          hxa'.symm ▸ ha'_tr, hxa'.symm ▸ ha_tr⟩
      have hb_not_A : b ∉ A.1 := fun h1 => hba' ((hPP.existsUnique_inter L.2 A.2
        (fun e => haA_not (e ▸ haL))).unique ⟨hbL, h1⟩ ⟨ha'L, ha'A⟩)
      have hx_not_A : x.1 ∉ A.1 := fun h1 => hxa' ((hPP.existsUnique_inter L.2 A.2
        (fun e => haA_not (e ▸ haL))).unique ⟨x.2, h1⟩ ⟨ha'L, ha'A⟩)
      have hx_ab : x.1 ∈ line a b := by rw [L.2.line_eq haL hbL hba.symm]; exact x.2
      obtain ⟨F, -, hFb⟩ := haA_tr b x.1
        (fun | Or.inl e => hba e | Or.inr e => hb_not_A e) hx_ab
        (fun | Or.inl e => hxa e | Or.inr e => hx_not_A e)
      have hFL := aut_fixes_of_lenz_line hfig F
      have hFb'L : F b' ∈ L.1 := hFL ▸ ⟨b', hb'L, rfl⟩
      refine ⟨⟨F b', hFb'L⟩, fun e => hbb' (F.injective (hFb.trans (congrArg Subtype.val e).symm)),
        fun N hN => ?_, fun N hN => ?_⟩
      · let N₀ : DualPlane P := ⟨F.symm '' N.1, (F.symm.isLine_image_iff N.1).mpr N.2⟩
        have hb'N₀ : b' ∈ N₀.1 := ⟨F b', hN, F.symm_apply_apply b'⟩
        have himg := mem_lenzBarlottiFigure_map_equiv (hb_tr N₀ hb'N₀) F
        have hNeq : F '' N₀.1 = N.1 := F.image_symm_image N.1
        rw [hFb] at himg
        exact (show (⟨F '' N₀.1, (F.isLine_image_iff N₀.1).mpr N₀.2⟩ : DualPlane P) = N from
          Subtype.ext hNeq) ▸ himg
      · let N₀ : DualPlane P := ⟨F.symm '' N.1, (F.symm.isLine_image_iff N.1).mpr N.2⟩
        have hbN₀ : b ∈ N₀.1 := ⟨x.1, hN, by rw [← hFb, F.symm_apply_apply]⟩
        have himg := mem_lenzBarlottiFigure_map_equiv (hb'_tr N₀ hbN₀) F
        have hNeq : F '' N₀.1 = N.1 := F.image_symm_image N.1
        exact (show (⟨F '' N₀.1, (F.isLine_image_iff N₀.1).mpr N₀.2⟩ : DualPlane P) = N from
          Subtype.ext hNeq) ▸ himg
    let φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1} := fun x => Classical.choose (hpartner_ex x)
    have hφ_spec : ∀ x : {x : P // x ∈ L.1},
        φ x ≠ x ∧ (∀ N : DualPlane P, (φ x).1 ∈ N.1 → (x.1, N) ∈ lenzBarlottiFigure P) ∧
        (∀ N : DualPlane P, x.1 ∈ N.1 → ((φ x).1, N) ∈ lenzBarlottiFigure P) :=
      fun x => Classical.choose_spec (hpartner_ex x)
    have hφ_inv : Function.Involutive φ := fun x =>
      Subtype.ext (hpartner_uniq (φ x).2 (φ (φ x)).2 x.2 (hφ_spec (φ x)).2.1 (hφ_spec x).2.2)
    have h_imp : ∀ (x : {x : P // x ∈ L.1}) (M : DualPlane P),
        M ≠ L → (x.1, M) ∈ lenzBarlottiFigure P → (φ x).1 ∈ M.1 := by
      intro x M hML htr
      have hxM : x.1 ∉ M.1 := fun h => hML (by
        have hm : (x.1, M) ∈ lenzFigure P := ⟨h, htr⟩; rw [hfig] at hm; exact hm.2)
      obtain ⟨-, o, hoL, hoM, -, hx_o, -⟩ := hclaim9 x.1 M htr hxM
      have ho_eq : o = (φ x).1 := hpartner_uniq x.2 hoL (φ x).2 hx_o (hφ_spec x).2.1
      exact ho_eq ▸ hoM
    have h_ex : ∀ x : {x : P // x ∈ L.1},
        ∃ M : DualPlane P, M ≠ L ∧ (φ x).1 ∈ M.1 ∧ (x.1, M) ∈ lenzBarlottiFigure P := by
      intro x
      obtain ⟨r, hrL⟩ := hPP.exists_not_mem_line L.2
      have hrφ : r ≠ (φ x).1 := fun e => hrL (e ▸ (φ x).2)
      let M : DualPlane P := ⟨line r (φ x).1, ⟨r, (φ x).1, hrφ, rfl⟩⟩
      exact ⟨M, fun e => hrL ((congrArg Subtype.val e) ▸ refl_left r (φ x).1),
        refl_right r (φ x).1, (hφ_spec x).2.1 M (refl_right r (φ x).1)⟩
    have h10 := isKBalancedWith_ten_of_involution hPP h4 hSmall8 φ hφ_inv (fun x => (hφ_spec x).1)
      h_imp h_ex
    refine ⟨L, φ, hφ_inv, fun x => (hφ_spec x).1, h10, ?_⟩
    ext ⟨x, M⟩; simp only [Set.mem_ofPred_eq]
    constructor
    · intro htr
      by_cases hxM : x ∈ M.1
      · have hm : (x, M) ∈ lenzFigure P := ⟨hxM, htr⟩
        rw [hfig] at hm; exact Or.inl hm
      · obtain ⟨hxL, hML⟩ := mem_line_and_ne_of_lenz_line hPP h4 hfig hxM htr
        exact Or.inr ⟨hxL, h_imp ⟨x, hxL⟩ M hML htr⟩
    · rintro (⟨hxL, rfl⟩ | ⟨hxL, hφM⟩)
      · exact (show (x, M) ∈ lenzFigure P by rw [hfig]; exact ⟨hxL, rfl⟩).2
      · exact (hφ_spec ⟨x, hxL⟩).2.1 M hφM

/-- Case `point` (Lenz type `|`): `P` has Lenz–Barlotti type `(|∘)`, `(|=)`, or `(|//)`,
deduced by duality from Case `(-)`. -/
lemma lenzBarlotti_of_lenz_point (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)
    (hLenz : HasLenzFigure P .point) :
    HasLenzBarlottiFigure P .pointEmpty ∨
    HasLenzBarlottiFigure P .pointEq ∨
    HasLenzBarlottiFigure P .pointInv := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  have h4' := dualLiner_isLong hPP h4
  have hSmall8' : ¬ IsLong (DualPlane P) 8 → IsDesarguesian (DualPlane P) := by
    intro hnot8'
    have hnot8 : ¬ IsLong P 8 := fun h8 => hnot8' (dualLiner_isLong hPP h8)
    exact (isDesarguesian_iff_dual_isDesarguesian hPP).mp (hSmall8 hnot8)
  obtain ⟨p, hfig⟩ := hLenz
  let Lp : DualPlane (DualPlane P) := ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩
  have hLenz' : HasLenzFigure (DualPlane P) .line := by
    refine ⟨Lp, ?_⟩
    ext ⟨M, S⟩; simp only [mem_lenzFigure_iff, Set.mem_ofPred_eq]
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
    have hS_eq : S = ⟨dualPencil q, dualLiner_isLine_dualPencil hPP q⟩ := Subtype.ext hq
    rw [hS_eq]
    change (q ∈ M.1 ∧ IsPointLineTransitive (DualPlane P) M (dualPencil q)) ↔
      p ∈ M.1 ∧ (⟨dualPencil q, _⟩ : DualPlane (DualPlane P)) = Lp
    rw [← isPointLineTransitive_iff_dual hPP M.2]
    have h1 : (q, M) ∈ lenzFigure P ↔ q = p ∧ p ∈ M.1 := by rw [hfig]; rfl
    change (q, M) ∈ lenzFigure P ↔ _
    rw [h1]
    constructor
    · rintro ⟨rfl, hpM⟩; exact ⟨hpM, rfl⟩
    · rintro ⟨hpM, heq⟩
      have hqp : q = p := dualPencil_injective hPP (congrArg Subtype.val heq)
      exact ⟨hqp, hpM⟩
  rcases lenzBarlotti_of_lenz_line hPP' h4' hSmall8' hLenz' with hE | hP | hI
  · left
    obtain ⟨S₀, hS₀⟩ := hE
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP S₀.1).mp S₀.2
    have hS₀_eq : S₀ = ⟨dualPencil q, dualLiner_isLine_dualPencil hPP q⟩ := Subtype.ext hq
    refine ⟨q, ?_⟩
    ext ⟨x, M⟩; simp only [Set.mem_ofPred_eq]
    rw [← mem_lenzBarlottiFigure_dual_iff hPP x M, hS₀, hS₀_eq]
    change (q ∈ M.1 ∧ (⟨dualPencil x, _⟩ : DualPlane (DualPlane P)) =
      ⟨dualPencil q, _⟩) ↔ x = q ∧ q ∈ M.1
    exact ⟨fun ⟨hqM, heq⟩ => ⟨dualPencil_injective hPP (congrArg Subtype.val heq), hqM⟩,
      fun ⟨hxq, hqM⟩ => ⟨hqM, by subst hxq; rfl⟩⟩
  · right; left
    obtain ⟨S₀, M₁, M₂, hM₁, hM₂, hne, hfig'⟩ := hP
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP S₀.1).mp S₀.2
    have hS₀_eq : S₀ = ⟨dualPencil q, dualLiner_isLine_dualPencil hPP q⟩ := Subtype.ext hq
    rw [hS₀_eq] at hM₁ hM₂ hfig'
    refine ⟨q, M₁, M₂, hM₁, hM₂, hne, ?_⟩
    ext ⟨x, M⟩; simp only [Set.mem_ofPred_eq]
    rw [← mem_lenzBarlottiFigure_dual_iff hPP x M, hfig']
    change (q ∈ M.1 ∧ (⟨dualPencil x, _⟩ : DualPlane (DualPlane P)) = ⟨dualPencil q, _⟩) ∨
      (M = M₁ ∧ x ∈ M₂.1) ∨ (M = M₂ ∧ x ∈ M₁.1) ↔
      (x = q ∧ q ∈ M.1) ∨ (x ∈ M₁.1 ∧ M = M₂) ∨ (x ∈ M₂.1 ∧ M = M₁)
    constructor
    · rintro (⟨hqM, heq⟩ | ⟨rfl, hx₂⟩ | ⟨rfl, hx₁⟩)
      · exact Or.inl ⟨dualPencil_injective hPP (congrArg Subtype.val heq), hqM⟩
      · exact Or.inr (Or.inr ⟨hx₂, rfl⟩)
      · exact Or.inr (Or.inl ⟨hx₁, rfl⟩)
    · rintro (⟨rfl, hqM⟩ | ⟨hx₁, rfl⟩ | ⟨hx₂, rfl⟩)
      · exact Or.inl ⟨hqM, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, hx₁⟩)
      · exact Or.inr (Or.inl ⟨rfl, hx₂⟩)
  · right; right
    obtain ⟨S₀, φ, hφ_inv, hφ_irr, h10', hfig'⟩ := hI
    obtain ⟨q, hq⟩ := (dualLiner_isLine_iff hPP S₀.1).mp S₀.2
    have hS₀_eq : S₀ = ⟨dualPencil q, dualLiner_isLine_dualPencil hPP q⟩ := Subtype.ext hq
    subst hS₀_eq
    have h10 : IsKBalancedWith P 2 10 := by
      rw [isKBalancedWith_two_iff]
      intro M hM
      obtain ⟨r, hrM⟩ := hPP.exists_not_mem_line hM
      have hcard := h10'.mk_line (dualLiner_isLine_dualPencil hPP r)
      let f : M → dualPencil r := fun x =>
        ⟨⟨line r x.1, ⟨r, x.1, fun e => hrM (e ▸ x.2), rfl⟩⟩, refl_left r x.1⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun x y hxy => Subtype.ext ?_, fun K => ?_⟩
        · have hline : line r x.1 = line r y.1 := congrArg (fun z => z.1.1) hxy
          have hne : line r x.1 ≠ M := fun e => hrM (e ▸ refl_left r x.1)
          exact (hPP.existsUnique_inter ⟨r, x.1, fun e => hrM (e ▸ x.2), rfl⟩ hM hne).unique
            ⟨refl_right r x.1, x.2⟩ ⟨hline ▸ refl_right r y.1, y.2⟩
        · have hne : K.1.1 ≠ M := fun e => hrM (e ▸ K.2)
          obtain ⟨x, ⟨hxK, hxM⟩, -⟩ := hPP.existsUnique_inter K.1.2 hM hne
          exact ⟨⟨x, hxM⟩, Subtype.ext (Subtype.ext (K.1.2.line_eq K.2 hxK
            (fun e => hrM (e ▸ hxM))))⟩
      rw [Cardinal.mk_congr (Equiv.ofBijective f hf_bij)]; exact hcard
    refine ⟨q, φ, hφ_inv, hφ_irr, h10, ?_⟩
    ext ⟨x, M⟩; simp only [Set.mem_ofPred_eq]
    rw [← mem_lenzBarlottiFigure_dual_iff hPP x M, hfig']
    change (q ∈ M.1 ∧ (⟨dualPencil x, _⟩ : DualPlane (DualPlane P)) = ⟨dualPencil q, _⟩) ∨
      (∃ hqM : q ∈ M.1, x ∈ (φ ⟨M, hqM⟩).1.1) ↔
      (x = q ∧ q ∈ M.1) ∨ ∃ K : {L : DualPlane P // q ∈ L.1}, x ∈ K.1.1 ∧ M = (φ K).1
    constructor
    · rintro (⟨hqM, heq⟩ | ⟨hqM, hxφ⟩)
      · exact Or.inl ⟨dualPencil_injective hPP (congrArg Subtype.val heq), hqM⟩
      · exact Or.inr ⟨φ ⟨M, hqM⟩, hxφ, by rw [hφ_inv]⟩
    · rintro (⟨rfl, hqM⟩ | ⟨K, hxK, rfl⟩)
      · exact Or.inl ⟨hqM, rfl⟩
      · refine Or.inr ⟨(φ K).2, ?_⟩
        have hK : φ ⟨(φ K).1, (φ K).2⟩ = K := hφ_inv K
        rw [hK]; exact hxK

/-- Case `star` (Lenz type `✳`): `P` has Lenz–Barlotti type `(✳∘)` or `(✳•)`. -/
lemma lenzBarlotti_of_lenz_star (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hLenz : HasLenzFigure P .star) :
    HasLenzBarlottiFigure P .starEmpty ∨ HasLenzBarlottiFigure P .starPoint := by
  obtain ⟨p, L, hpL, hfig⟩ := hLenz
  -- Helper: every automorphism of `P` fixes `p` and `L` setwise?
  -- Actually we prove Claims 34.9.11–12.
  have hclaim11 : ∀ (q : P) (M : DualPlane P), (q, M) ∈ lenzBarlottiFigure P → q ∉ M.1 →
      (q = p ↔ M = L) := by
    intro q M htr hqM
    constructor
    · rintro rfl
      by_contra hML
      obtain ⟨s, ⟨hsL, hsM⟩, -⟩ :=
        hPP.existsUnique_inter L.2 M.2 (fun e => hML (Subtype.ext e.symm))
      obtain ⟨x, hxL, hxs⟩ := L.2.exists_ne s
      have hxM : x ∉ M.1 := fun h1 => hxs ((hPP.existsUnique_inter L.2 M.2
        (fun e => hML (Subtype.ext e.symm))).unique ⟨hxL, h1⟩ ⟨hsL, hsM⟩)
      have hxq : x ≠ q := fun e => hpL (e ▸ hxL)
      obtain ⟨F, hF, hFx_ne⟩ : ∃ F ∈ autCentralAxial P q M.1, F x ≠ x := by
        have hne_qx_M : line q x ≠ M.1 := fun e => hqM (e ▸ refl_left q x)
        obtain ⟨t, ⟨ht_qx, htM⟩, -⟩ :=
          hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M
        have hlt : #({q, x, t} : Set P) < #(line q x) :=
          calc #({q, x, t} : Set P) ≤ #({x, t} : Set P) + 1 := Cardinal.mk_insert_le
            _ ≤ (#({t} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
            _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
            _ < 4 := by norm_num
            _ ≤ #(line q x) := h4 (line q x) ⟨q, x, hxq.symm, rfl⟩
        obtain ⟨y, hy_qx, hy_not⟩ := Set.not_subset.mp (fun hsub =>
          not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
        have hyM : y ∉ M.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
          ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M).unique ⟨hy_qx, h1⟩ ⟨ht_qx, htM⟩)
        obtain ⟨F, hF, hFx⟩ := htr x y
          (fun | Or.inl e => hxq e | Or.inr e => hxM e) hy_qx
          (fun | Or.inl e => hy_not.1 e | Or.inr e => hyM e)
        exact ⟨F, hF, fun e => hy_not.2.1 (hFx.symm.trans e)⟩
      have hx_in : (x, ⟨line x q, ⟨x, q, hxq, rfl⟩⟩) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hxL, rfl⟩
      have hFq : F q = q := hF.1.apply_self
      have hF_xq : F '' line x q = line (F x) q := by rw [F.image_line, hFq]
      have himg : (F x, ⟨line (F x) q, ⟨F x, q, fun e => hxq (F.injective (e.trans hFq.symm)),
          rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left _ _, by
          change IsPointLineTransitive P (F x) (line (F x) q)
          rw [← hF_xq]; exact hx_in.2.map_equiv F⟩
      rw [hfig] at himg
      have hFx_L : F x ∈ L.1 := himg.1
      have hFx_qx : F x ∈ line x q := by
        have : F x ∈ F '' line x q := ⟨x, refl_left x q, rfl⟩
        rwa [hF.1 x] at this
      have hline : line x (F x) = L.1 := L.2.line_eq hxL hFx_L hFx_ne.symm
      exact hpL (hline ▸ (line_eq_of_mem (refl_left x q) hFx_qx hFx_ne.symm).symm ▸ refl_right x q)
    · rintro rfl
      by_contra hqp
      obtain ⟨F, hF, hFp_ne⟩ : ∃ F ∈ autCentralAxial P q M.1, F p ≠ p := by
        have hne_qp_M : line q p ≠ M.1 := fun e => hqM (e ▸ refl_left q p)
        obtain ⟨t, ⟨ht_qp, htM⟩, -⟩ :=
          hPP.existsUnique_inter ⟨q, p, hqp, rfl⟩ M.2 hne_qp_M
        have hlt : #({q, p, t} : Set P) < #(line q p) :=
          calc #({q, p, t} : Set P) ≤ #({p, t} : Set P) + 1 := Cardinal.mk_insert_le
            _ ≤ (#({t} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
            _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
            _ < 4 := by norm_num
            _ ≤ #(line q p) := h4 (line q p) ⟨q, p, hqp, rfl⟩
        obtain ⟨y, hy_qp, hy_not⟩ := Set.not_subset.mp (fun hsub =>
          not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
        have hyM : y ∉ M.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
          ⟨q, p, hqp, rfl⟩ M.2 hne_qp_M).unique ⟨hy_qp, h1⟩ ⟨ht_qp, htM⟩)
        obtain ⟨F, hF, hFp⟩ := htr p y
          (fun | Or.inl e => hqp e.symm | Or.inr e => hpL e) hy_qp
          (fun | Or.inl e => hy_not.1 e | Or.inr e => hyM e)
        exact ⟨F, hF, fun e => hy_not.2.1 (hFp.symm.trans e)⟩
      obtain ⟨x, hxM, -⟩ := M.2.exists_two_ne
      have hxp : x ≠ p := fun e => hpL (e ▸ hxM)
      have hx_in : (x, ⟨line x p, ⟨x, p, hxp, rfl⟩⟩) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hxM, rfl⟩
      have hFx : F x = x := hF.2 hxM
      have hF_xp : F '' line x p = line x (F p) := by rw [F.image_line, hFx]
      have himg : (x, ⟨line x (F p), ⟨x, F p, fun e => hxp (F.injective (hFx.trans e)),
          rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left _ _, by
          have h1 := hx_in.2.map_equiv F
          rwa [hFx, hF_xp] at h1⟩
      rw [hfig] at himg
      have hline_eq : line x (F p) = line x p := himg.2
      -- Pick another `y ∈ M.1 \ {x}` to get `F p = p`
      obtain ⟨y, hyM, hyx⟩ := M.2.exists_ne x
      have hyp : y ≠ p := fun e => hpL (e ▸ hyM)
      have hy_in : (y, ⟨line y p, ⟨y, p, hyp, rfl⟩⟩) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hyM, rfl⟩
      have hFy : F y = y := hF.2 hyM
      have hF_yp : F '' line y p = line y (F p) := by rw [F.image_line, hFy]
      have himg2 : (y, ⟨line y (F p), ⟨y, F p, fun e => hyp (F.injective (hFy.trans e)),
          rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left _ _, by
          have h1 := hy_in.2.map_equiv F
          rwa [hFy, hF_yp] at h1⟩
      rw [hfig] at himg2
      have hline_eq2 : line y (F p) = line y p := himg2.2
      have hne_xp_yp : line x p ≠ line y p := fun e => hpL (by
        have hy_xp : y ∈ line x p := e ▸ refl_left y p
        have := (line_eq_of_mem (refl_left x p) hy_xp hyx.symm).symm.trans
          (M.2.line_eq hxM hyM hyx.symm)
        exact this ▸ refl_right x p)
      exact hFp_ne ((hPP.existsUnique_inter ⟨x, p, hxp, rfl⟩ ⟨y, p, hyp, rfl⟩ hne_xp_yp).unique
        ⟨hline_eq ▸ refl_right x (F p), hline_eq2 ▸ refl_right y (F p)⟩
        ⟨refl_right x p, refl_right y p⟩)
  -- Claim 34.9.12: every `(q, M) ∈ LB_P \ L_P` equals `(p, L)`.
  have hclaim12 : ∀ (q : P) (M : DualPlane P), (q, M) ∈ lenzBarlottiFigure P → q ∉ M.1 →
      q = p ∧ M = L := by
    intro q M htr hqM
    by_contra hne
    have hqp : q ≠ p := fun e => hne ⟨e, (hclaim11 q M htr hqM).mp e⟩
    have hML : M ≠ L := fun e => hne ⟨(hclaim11 q M htr hqM).mpr e, e⟩
    have hpM : p ∈ M.1 := by
      by_contra hpM
      obtain ⟨F, hFp_ne⟩ := exists_aut_ne_of_mem_lenzBarlottiFigure hPP h4 hqM htr hqp.symm hpM
      let L' : DualPlane P := ⟨F '' L.1, (F.isLine_image_iff L.1).mpr L.2⟩
      have hFp_L' : F p ∉ L'.1 := fun ⟨w, hwL, hwp⟩ => hpL (F.injective hwp ▸ hwL)
      have hne_L'_pp' : L'.1 ≠ line p (F p) := fun e => hFp_L' (e ▸ refl_right p (F p))
      obtain ⟨s, ⟨hsL', hs_pp'⟩, -⟩ :=
        hPP.existsUnique_inter L'.2 ⟨p, F p, hFp_ne.symm, rfl⟩ hne_L'_pp'
      obtain ⟨x', hx'L', hx's⟩ := L'.2.exists_ne s
      have hx'_not_pp' : x' ∉ line p (F p) := fun h1 => hx's ((hPP.existsUnique_inter L'.2
        ⟨p, F p, hFp_ne.symm, rfl⟩ hne_L'_pp').unique ⟨hx'L', h1⟩ ⟨hsL', hs_pp'⟩)
      obtain ⟨x, hxL, rfl⟩ := hx'L'
      have hxp : x ≠ p := fun e => hpL (e ▸ hxL)
      have hx_in : (x, ⟨line x p, ⟨x, p, hxp, rfl⟩⟩) ∈ lenzFigure P := by
        rw [hfig]; exact ⟨hxL, rfl⟩
      have hF_xp : F '' line x p = line (F x) (F p) := F.image_line x p
      have himg : (F x, ⟨line (F x) (F p), ⟨F x, F p, fun e => hxp (F.injective e), rfl⟩⟩) ∈
          lenzFigure P :=
        ⟨refl_left _ _, by
          change IsPointLineTransitive P (F x) (line (F x) (F p))
          rw [← hF_xp]; exact hx_in.2.map_equiv F⟩
      rw [hfig] at himg
      have hline_eq : line (F x) (F p) = line (F x) p := himg.2
      have h1 : line p (F p) = line (F x) p :=
        line_eq_of_mem (refl_right (F x) p) (hline_eq ▸ refl_right (F x) (F p)) hFp_ne.symm
      exact hx'_not_pp' (h1 ▸ refl_left (F x) p)
    obtain ⟨x, ⟨hxL, hxM⟩, -⟩ := hPP.existsUnique_inter L.2 M.2 (fun e => hML (Subtype.ext e.symm))
    have hxp : x ≠ p := fun e => hpL (e ▸ hxL)
    have hM_eq : M.1 = line x p := (M.2.line_eq hxM hpM hxp).symm
    have hxM_tr : IsPointLineTransitive P x M.1 := (show (x, M) ∈ lenzFigure P by
      rw [hfig]; exact ⟨hxL, hM_eq⟩).2
    have hxq : x ≠ q := fun e => hqM (e ▸ hxM)
    have hLL : IsLineLineTransitive P (line x q) M.1 := fun z hz =>
      hxM_tr.of_mem_line hPP M.2 htr hz
    have hLL' : IsLineLineTransitive P M.1 (line x q) :=
      (isLineLineTransitive_comm hPP ⟨x, q, hxq, rfl⟩ M.2
      (fun e => hqM (e ▸ refl_right x q))).mp hLL
    have h_in : (x, ⟨line x q, ⟨x, q, hxq, rfl⟩⟩) ∈ lenzFigure P :=
      ⟨refl_left x q, hLL' x hxM⟩
    rw [hfig] at h_in
    have hline_eq : line x q = line x p := h_in.2
    exact hqM (hM_eq.symm ▸ hline_eq ▸ refl_right x q)
  by_cases h : (p, L) ∈ lenzBarlottiFigure P
  · right
    refine ⟨p, L, hpL, ?_⟩
    ext ⟨q, M⟩; simp only [Set.mem_ofPred_eq]
    constructor
    · intro htr
      by_cases hqM : q ∈ M.1
      · have hm : (q, M) ∈ lenzFigure P := ⟨hqM, htr⟩
        rw [hfig] at hm; exact Or.inl hm
      · exact Or.inr (hclaim12 q M htr hqM)
    · rintro (h1 | ⟨rfl, rfl⟩)
      · exact (show (q, M) ∈ lenzFigure P by rw [hfig]; exact h1).2
      · exact h
  · left
    refine ⟨p, L, hpL, ?_⟩
    ext ⟨q, M⟩; simp only [Set.mem_ofPred_eq]
    constructor
    · intro htr
      by_cases hqM : q ∈ M.1
      · have hm : (q, M) ∈ lenzFigure P := ⟨hqM, htr⟩
        rwa [hfig] at hm
      · obtain ⟨rfl, rfl⟩ := hclaim12 q M htr hqM
        exact absurd htr h
    · intro h1
      exact (show (q, M) ∈ lenzFigure P by rw [hfig]; exact h1).2

/-- Case `pointLine` (Lenz type `•`): `P` has Lenz–Barlotti type `(•∘)` or `(••)`. -/
lemma lenzBarlotti_of_lenz_pointLine (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)
    (hTF : ∀ B : ProjectiveBase P, ¬ (B.toTernar hPP h4).IsCorps →
      ∀ c, c ≠ (B.toTernar hPP h4).one → ∀ n : ℕ, 0 < n →
        (B.toTernar hPP h4).dotPow c n ≠ (B.toTernar hPP h4).one)
    (hLenz : HasLenzFigure P .pointLine) :
    HasLenzBarlottiFigure P .pointLineEmpty ∨ HasLenzBarlottiFigure P .pointLinePoint := by
  obtain ⟨p, L, hpL, hfig⟩ := hLenz
  -- Claim 34.9.8: every `(q, M) ∈ LB_P \ {(p, L)}` satisfies `q ∈ L \ M` and `p ∈ L ∩ M`.
  have hclaim8 : ∀ (q : P) (M : DualPlane P), (q, M) ∈ lenzBarlottiFigure P →
      (q, M) ≠ (p, L) → q ∈ L.1 ∧ q ∉ M.1 ∧ p ∈ M.1 ∧ M ≠ L ∧ q ≠ p := by
    intro q M htr hne
    have hqM : q ∉ M.1 := fun h => hne (by
      have hm : (q, M) ∈ lenzFigure P := ⟨h, htr⟩
      rw [hfig] at hm; exact hm)
    have hqp : q ≠ p := by
      rintro rfl
      have hML : M.1 ≠ L.1 := fun e => hqM (e.symm ▸ hpL)
      obtain ⟨o, ⟨hoM, hoL⟩, -⟩ := hPP.existsUnique_inter M.2 L.2 hML
      have hqo : q ≠ o := fun e => hqM (e ▸ hoM)
      have hqL_tr : IsPointLineTransitive P q L.1 := (show (q, L) ∈ lenzFigure P by
        rw [hfig]; exact rfl).2
      have hqo_tr : IsPointPointTransitive P q o := fun N hN hoN =>
        htr.of_inter_line hPP M.2 L.2 hN hML hoM hoL hoN hqL_tr
      have hoq_tr : IsPointPointTransitive P o q := (isPointPointTransitive_comm hPP hqo).mp hqo_tr
      have h_in : (o, ⟨line o q, ⟨o, q, hqo.symm, rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left o q, hoq_tr (line o q) ⟨o, q, hqo.symm, rfl⟩ (refl_right o q)⟩
      rw [hfig] at h_in
      exact hqo (congrArg Prod.fst h_in).symm
    have hpM : p ∈ M.1 := by
      by_contra hpM
      obtain ⟨F, hFp⟩ := exists_aut_ne_of_mem_lenzBarlottiFigure hPP h4 hqM htr hqp.symm hpM
      have hpL_tr : (p, L) ∈ lenzFigure P := by rw [hfig]; exact rfl
      have himg : (F p, ⟨F '' L.1, (F.isLine_image_iff L.1).mpr L.2⟩) ∈ lenzFigure P :=
        ⟨⟨p, hpL, rfl⟩, hpL_tr.2.map_equiv F⟩
      rw [hfig] at himg
      exact hFp (congrArg Prod.fst himg)
    have hML : M ≠ L := by
      rintro rfl
      have hpL_tr : IsPointLineTransitive P p M.1 := (show (p, M) ∈ lenzFigure P by
        rw [hfig]; exact rfl).2
      have hLL : IsLineLineTransitive P (line p q) M.1 := fun x hx =>
        hpL_tr.of_mem_line hPP M.2 htr hx
      have hLL' : IsLineLineTransitive P M.1 (line p q) :=
        (isLineLineTransitive_comm hPP ⟨p, q, hqp.symm, rfl⟩ M.2
          (fun e => hqM (e ▸ refl_right p q))).mp hLL
      have h_in : (p, ⟨line p q, ⟨p, q, hqp.symm, rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left p q, hLL' p hpL⟩
      rw [hfig] at h_in
      have hline_eq : line p q = M.1 := congrArg (fun x => x.2.1) h_in
      exact hqM (hline_eq ▸ refl_right p q)
    have hqL : q ∈ L.1 := by
      by_contra hqL
      obtain ⟨x, hxL, hxp⟩ := L.2.exists_ne p
      have hxM : x ∉ M.1 := fun h1 => hxp ((hPP.existsUnique_inter L.2 M.2
        (fun e => hML (Subtype.ext e.symm))).unique ⟨hxL, h1⟩ ⟨hpL, hpM⟩)
      have hxq : x ≠ q := fun e => hqL (e ▸ hxL)
      have hne_qx_M : line q x ≠ M.1 := fun e => hqM (e ▸ refl_left q x)
      obtain ⟨s, ⟨hs_qx, hsM⟩, -⟩ := hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M
      have hlt : #({q, x, s} : Set P) < #(line q x) :=
        calc #({q, x, s} : Set P) ≤ #({x, s} : Set P) + 1 := Cardinal.mk_insert_le
          _ ≤ (#({s} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
          _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
          _ < 4 := by norm_num
          _ ≤ #(line q x) := h4 (line q x) ⟨q, x, hxq.symm, rfl⟩
      obtain ⟨y, hy_qx, hy_not⟩ := Set.not_subset.mp (fun hsub =>
        not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
      have hyM : y ∉ M.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
        ⟨q, x, hxq.symm, rfl⟩ M.2 hne_qx_M).unique ⟨hy_qx, h1⟩ ⟨hs_qx, hsM⟩)
      obtain ⟨F, -, hFx⟩ := htr x y
        (fun | Or.inl e => hxq e | Or.inr e => hxM e) hy_qx
        (fun | Or.inl e => hy_not.1 e | Or.inr e => hyM e)
      have hpL_tr : (p, L) ∈ lenzFigure P := by rw [hfig]; exact rfl
      have himg : (F p, ⟨F '' L.1, (F.isLine_image_iff L.1).mpr L.2⟩) ∈ lenzFigure P :=
        ⟨⟨p, hpL, rfl⟩, hpL_tr.2.map_equiv F⟩
      rw [hfig] at himg
      have hFL : F '' L.1 = L.1 := congrArg (fun z => z.2.1) himg
      have hyL : y ∈ L.1 := hFL ▸ ⟨x, hxL, hFx⟩
      have hne_qx_L : line q x ≠ L.1 := fun e => hqL (e ▸ refl_left q x)
      exact hy_not.2.1 ((hPP.existsUnique_inter ⟨q, x, hxq.symm, rfl⟩ L.2 hne_qx_L).unique
        ⟨hy_qx, hyL⟩ ⟨refl_right q x, hxL⟩)
    exact ⟨hqL, hqM, hpM, hML, hqp⟩
  by_cases h1 : lenzBarlottiFigure P = {(p, L)}
  · exact Or.inl ⟨p, L, hpL, h1⟩
  · right
    have hne_ex : ∃ x ∈ lenzBarlottiFigure P, x ≠ (p, L) := by
      by_contra hall; push Not at hall
      apply h1; ext x; simp only [Set.mem_singleton_iff]
      exact ⟨hall x, fun hx => hx ▸ (show (p, L) ∈ lenzFigure P by rw [hfig]; exact rfl).2⟩
    obtain ⟨⟨h, V⟩, hhV_tr, hhV_ne⟩ := hne_ex
    obtain ⟨hhL, hhV, hpV, hVL, hhp⟩ := hclaim8 h V hhV_tr hhV_ne
    refine ⟨p, h, L, V, hpL, hpV, hhL, hhV, ?_⟩
    ext ⟨d, E⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hdE_tr
      by_contra hnot; push Not at hnot
      obtain ⟨hdL, hdE, hpE, hEL, hdp⟩ := hclaim8 d E hdE_tr hnot.1
      have hhd : h ≠ d := by
        rintro rfl
        have hVE : V.1 ≠ E.1 := fun e => hnot.2 (Prod.ext rfl (Subtype.ext e.symm))
        have hhp_tr : IsPointPointTransitive P h p := fun N hN hpN =>
          hhV_tr.of_inter_line hPP V.2 E.2 hN hVE hpV hpE hpN hdE_tr
        have h_in : (h, L) ∈ lenzFigure P := ⟨hhL, hhp_tr L.1 L.2 hpL⟩
        rw [hfig] at h_in
        exact hhp (congrArg Prod.fst h_in)
      have hVE : V ≠ E := by
        rintro rfl
        have hLL : IsLineLineTransitive P L.1 V.1 := fun x hx =>
          hhV_tr.of_mem_line hPP V.2 hdE_tr ((L.2.line_eq hhL hdL hhd).symm ▸ hx)
        have h_in : (p, V) ∈ lenzFigure P := ⟨hpV, hLL p hpL⟩
        rw [hfig] at h_in
        exact hVL (congrArg Prod.snd h_in)
      -- Construct projective base `B` with `vertInf = p`, `horizInf = h`, `diagInf = d`,
      -- `line o w = V`, `line u e = E`, `infLine = L`
      obtain ⟨o, hoV, hop⟩ := V.2.exists_ne p
      have hoL : o ∉ L.1 := fun h1 => hop ((hPP.existsUnique_inter V.2 L.2
        (fun e => hVL (Subtype.ext e))).unique ⟨hoV, h1⟩ ⟨hpV, hpL⟩)
      have hoE : o ∉ E.1 := fun h1 => hop ((hPP.existsUnique_inter V.2 E.2
        (fun e => hVE (Subtype.ext e))).unique ⟨hoV, h1⟩ ⟨hpV, hpE⟩)
      have hod : o ≠ d := fun e => hoL (e ▸ hdL)
      have hoh : o ≠ h := fun e => hoL (e ▸ hhL)
      obtain ⟨e, ⟨he_od, heE⟩, -⟩ := hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ E.2
        (fun e1 => hoE (e1 ▸ refl_left o d))
      have heL : e ∉ L.1 := fun h1 => by
        have hed : e = d := (hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ L.2
          (fun e1 => hoL (e1 ▸ refl_left o d))).unique ⟨he_od, h1⟩ ⟨refl_right o d, hdL⟩
        exact hdp ((hPP.existsUnique_inter E.2 L.2
          (fun e1 => hEL (Subtype.ext e1))).unique ⟨hed ▸ heE, hdL⟩ ⟨hpE, hpL⟩)
      obtain ⟨u, ⟨hu_oh, huE⟩, -⟩ := hPP.existsUnique_inter ⟨o, h, hoh, rfl⟩ E.2
        (fun e1 => hoE (e1 ▸ refl_left o h))
      have heh : e ≠ h := fun e1 => heL (e1 ▸ hhL)
      have hne_eh_V : line e h ≠ V.1 := fun e1 => hhV (e1 ▸ refl_right e h)
      obtain ⟨w, ⟨hw_eh, hwV⟩, -⟩ := hPP.existsUnique_inter ⟨e, h, heh, rfl⟩ V.2 hne_eh_V
      have huo : u ≠ o := fun e1 => hoE (e1 ▸ huE)
      have hne_od_oh : line o d ≠ line o h := fun e2 => hhd ((hPP.existsUnique_inter
        ⟨o, d, hod, rfl⟩ L.2 (fun e3 => hoL (e3 ▸ refl_left o d))).unique
        ⟨refl_right o d, hdL⟩ ⟨e2 ▸ refl_right o h, hhL⟩).symm
      have hwo : w ≠ o := fun e1 => by
        have ho_eh : o ∈ line e h := e1 ▸ hw_eh
        have he_oh : e ∈ line o h := (line_eq_of_mem ho_eh (refl_right e h) hoh) ▸ refl_left e h
        have heo : e = o := (hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ ⟨o, h, hoh, rfl⟩
          hne_od_oh).unique ⟨he_od, he_oh⟩ ⟨refl_left o d, refl_left o h⟩
        exact hoE (heo ▸ heE)
      have hline_uo : line u o = line o h := line_eq_of_mem hu_oh (refl_left o h) huo
      have hline_ow : line o w = V.1 := V.2.line_eq hoV hwV hwo.symm
      have hw_not_uo : w ∉ line u o := fun h1 => hwo (by
        rw [hline_uo] at h1
        exact (hPP.existsUnique_inter ⟨o, h, hoh, rfl⟩ V.2
          (fun e1 => hhV (e1 ▸ refl_right o h))).unique ⟨h1, hwV⟩ ⟨refl_left o h, hoV⟩)
      have he_not_uo : e ∉ line u o := fun h1 => hoE (by
        rw [hline_uo] at h1
        exact ((hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ ⟨o, h, hoh, rfl⟩ hne_od_oh).unique
          ⟨he_od, h1⟩ ⟨refl_left o d, refl_left o h⟩) ▸ heE)
      have he_not_ow : e ∉ line o w := fun h1 => heL (by
        rw [hline_ow] at h1
        exact ((hPP.existsUnique_inter V.2 E.2 (fun e2 => hVE (Subtype.ext e2))).unique
          ⟨h1, heE⟩ ⟨hpV, hpE⟩) ▸ hpL)
      have hue : u ≠ e := fun e1 => he_not_uo (e1 ▸ refl_left u o)
      have hline_ue : line u e = E.1 := E.2.line_eq huE heE hue
      have he_not_uw : e ∉ line u w := fun h1 => by
        have hwE : w ∈ E.1 := hline_ue ▸ mem_line_right_of_mem h1 hue
        have hwp : w = p := (hPP.existsUnique_inter V.2 E.2
          (fun e2 => hVE (Subtype.ext e2))).unique ⟨hwV, hwE⟩ ⟨hpV, hpE⟩
        have hline_eh : line e h = L.1 :=
          (line_eq_of_mem (refl_right e h) (hwp ▸ hw_eh) hhp).symm.trans (L.2.line_eq hhL hpL hhp)
        exact heL (hline_eh ▸ refl_left e h)
      let B : ProjectiveBase P :=
        { u := u, o := o, w := w, e := e
          isTriangle := by
            have hP : IsPlane (flatHull (insert w (line u o))) :=
              isPlane_flatHull_insert ⟨u, o, huo, rfl⟩ hw_not_uo
            have heq : flatHull (insert w (line u o)) = flatHull ({u, o, w} : Set P) := by
              rw [← flatHull_pair u o, flatHull_insert_flatHull]
              congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
            have hrk : rank (flatHull ({u, o, w} : Set P)) = 3 := heq ▸ hP.2
            rw [rank_flatHull] at hrk; exact hrk
          e_not_mem_uo := he_not_uo
          e_not_mem_ow := he_not_ow
          e_not_mem_uw := he_not_uw }
      have hBh : B.horizInf hPP = h := by
        symm; apply B.horizInf_unique hPP
        · change h ∈ line o u; rw [line_comm, hline_uo]; exact refl_right o h
        · change h ∈ line w e
          have hwe : w ≠ e := fun e1 => he_not_ow (e1 ▸ refl_right o w)
          rw [line_eq_of_mem hw_eh (refl_left e h) hwe]; exact refl_right e h
      have hBv : B.vertInf hPP = p := by
        symm; apply B.vertInf_unique hPP
        · change p ∈ line o w; rw [hline_ow]; exact hpV
        · change p ∈ line u e; rw [hline_ue]; exact hpE
      have hBd : B.diagInf hPP = d := by
        symm; apply B.diagInf_unique hPP
        · change d ∈ line o e
          rw [line_eq_of_mem (refl_left o d) he_od (fun e1 => hoE (e1 ▸ heE))]; exact refl_right o d
        · unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact (L.2.line_eq hhL hpL hhp).symm ▸ hdL
      have hinf : B.infLine hPP = L.1 := by
        unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hhL hpL hhp
      have hAP := B.affPlane_isAffinePlane hPP h4
      have hVT : (B.toAffineBase hPP h4).IsVertTranslation :=
        (B.isPointLineTransitive_vertInf_infLine_iff hPP h4).mp (by
          rw [hBv, hinf]; exact (show (p, L) ∈ lenzFigure P by rw [hfig]; exact rfl).2)
      have hHS : (B.toAffineBase hPP h4).IsHorizScale :=
        (B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4).mp (by
          rw [hBh, B.line_o_vertInf hPP]; change IsPointLineTransitive P h (line o w)
          rw [hline_ow]; exact hhV_tr)
      have hDS : (B.toAffineBase hPP h4).IsDiagScale hAP :=
        (B.isPointLineTransitive_diagInf_unitVert_iff hPP h4).mp (by
          rw [hBd]; change IsPointLineTransitive P d (line u e)
          rw [hline_ue]; exact hdE_tr)
      have hAP_M := ((B.toAffineBase hPP h4).isVertTranslation_tfae hAP).out 1 3 |>.mp hVT
      have hHSD_M := ((B.toAffineBase hPP h4).isHorizScale_and_isDiagScale_tfae hAP).out 1 2
        |>.mp (And.intro hHS hDS)
      have hSmall7 : ¬ IsLong (TernarPlane (B.toTernar hPP h4)) 7 →
          IsDesarguesian (TernarPlane (B.toTernar hPP h4)) := by
        intro hnot7
        let eC := (B.toAffineBase hPP h4).coordChartEquiv hAP
        have hnot8 : ¬ IsLong P 8 := by
          intro h8; apply hnot7; intro S hS
          have hS' : IsLine (eC.symm '' S) := (eC.symm.isLine_image_iff S).mpr hS
          rw [← Cardinal.mk_image_eq eC.symm.injective]
          obtain ⟨a, b, hab, heq⟩ := hS'
          rw [heq]
          have hab' : a.1 ≠ b.1 := fun e1 => hab (Subtype.ext e1)
          have hne : line a.1 b.1 ≠ B.infLine hPP := fun e1 => a.2.2 (e1 ▸ refl_left a.1 b.1)
          obtain ⟨q, ⟨hq_ab, hqI⟩, hqu⟩ :=
            hPP.existsUnique_inter ⟨a.1, b.1, hab', rfl⟩ (B.isLine_infLine hPP) hne
          have himg : Subtype.val '' (line a b : Set (B.affPlane hPP)) = line a.1 b.1 \ {q} := by
            ext z; simp only [Set.mem_image, line_subliner_eq_preimage, Set.mem_preimage,
              Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨fun ⟨⟨z', hz'⟩, hz'L, h1⟩ =>
              ⟨h1 ▸ hz'L, fun e1 => hz'.2 (by rw [show z' = q from h1.trans e1]; exact hqI)⟩,
              fun ⟨hzL, hzq⟩ => ⟨⟨z, Set.mem_univ _, fun hI => hzq (hqu z ⟨hzL, hI⟩)⟩, hzL, rfl⟩⟩
          rw [← Cardinal.mk_image_eq Subtype.val_injective, himg,
            mk_sdiff_singleton_eq_sub_one hq_ab]
          have h8L : (8 : Cardinal.{u}) ≤ #(line a.1 b.1) := h8 _ ⟨a.1, b.1, hab', rfl⟩
          have hadd := cardSubOne_add_one (le_trans (by norm_num) h8L)
          by_contra hlt; push Not at hlt
          have hle6 : cardSubOne #(line a.1 b.1) ≤ (6 : ℕ) :=
            cardinal_le_nat_of_lt_succ (by simpa using hlt)
          have hlt8 : cardSubOne #(line a.1 b.1) + 1 < 8 :=
            calc cardSubOne #(line a.1 b.1) + 1 ≤ (6 : ℕ) + 1 := add_le_add hle6 le_rfl
              _ < 8 := by norm_num
          rw [hadd] at hlt8; exact not_lt_of_ge h8L hlt8
        have hDesAff : IsDesarguesian (B.affPlane hPP) :=
          ((B.ternar_isCorps_tfae hPP h4).out 3 4).mp (hSmall8 hnot8)
        exact eC.isDesarguesian_iff.mp hDesAff
      have hCorps : (B.toTernar hPP h4).IsCorps :=
        (isCorps_tfae_of_isHorizScale_isDiagScale hHSD_M.1 hHSD_M.2 hSmall7 (hTF B)).out 3 1
          |>.mp hAP_M.2
      have hfull := (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr
        ⟨B, hAP_M.1, hCorps.1, hCorps.2⟩
      have h_in : (h, L) ∈ lenzFigure P :=
        ⟨hhL, show (h, L) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ _⟩
      rw [hfig] at h_in
      exact hhp (congrArg Prod.fst h_in)
    · rintro (h' | h')
      · rw [h']; exact (show (p, L) ∈ lenzFigure P by rw [hfig]; exact rfl).2
      · rw [h']; exact hhV_tr

/-- Case `empty` (Lenz type `∘`): `P` has Lenz–Barlotti type `(∘∘)`, `(∘•)`, `(∘·.·)`, `(∘∴)`,
or `(∘\)`. -/
lemma lenzBarlotti_of_lenz_empty (hPP : IsProjectivePlane P) (h4 : IsLong P 4)
    (hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)
    (hOrder9 : IsKBalancedWith P 2 10 → lenzFigure P = ∅ → lenzBarlottiFigure P = ∅)
    (hLenz : HasLenzFigure P .empty) :
    HasLenzBarlottiFigure P .emptyEmpty ∨
    HasLenzBarlottiFigure P .emptyPoint ∨
    HasLenzBarlottiFigure P .emptyTwo ∨
    HasLenzBarlottiFigure P .emptyTri ∨
    HasLenzBarlottiFigure P .emptyDiag := by
  -- Since `L_P = ∅`, `P` is not Desarguesian, hence `IsLong P 8`.
  have h8 : IsLong P 8 := by
    by_contra hnot8
    have hfull := lenzBarlottiFigure_eq_univ_of_isDesarguesian hPP h4 (hSmall8 hnot8)
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
    obtain ⟨q, hqL₀, -⟩ := hL₀.exists_two_ne
    have h_in : (q, ⟨L₀, hL₀⟩) ∈ lenzFigure P :=
      ⟨hqL₀, show (q, ⟨L₀, hL₀⟩) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ _⟩
    rw [hLenz] at h_in; exact h_in
  have hnot_inc : ∀ {p : P} {L : DualPlane P}, (p, L) ∈ lenzBarlottiFigure P → p ∉ L.1 := by
    intro p L htr hpL
    have h_in : (p, L) ∈ lenzFigure P := ⟨hpL, htr⟩
    rw [hLenz] at h_in; exact h_in
  -- Claim 34.9.2: `LB_P` is an injective partial function (`p = q ↔ L = Λ`).
  have hclaim2_fun : ∀ {p : P} {L Λ : DualPlane P},
      (p, L) ∈ lenzBarlottiFigure P → (p, Λ) ∈ lenzBarlottiFigure P → L = Λ := by
    intro p L Λ hL hΛ
    by_contra hne
    obtain ⟨o, ⟨hoL, hoΛ⟩, -⟩ := hPP.existsUnique_inter L.2 Λ.2 (fun e => hne (Subtype.ext e))
    have hpo : p ≠ o := fun e => hnot_inc hL (e ▸ hoL)
    have htr := hL.of_inter_line hPP L.2 Λ.2 ⟨p, o, hpo, rfl⟩ (fun e => hne (Subtype.ext e))
      hoL hoΛ (refl_right p o) hΛ
    exact hnot_inc (L := ⟨line p o, ⟨p, o, hpo, rfl⟩⟩) htr (refl_left p o)
  have hclaim2_inj : ∀ {p q : P} {L : DualPlane P},
      (p, L) ∈ lenzBarlottiFigure P → (q, L) ∈ lenzBarlottiFigure P → p = q := by
    intro p q L hp hq
    by_contra hne
    have hne_L : line p q ≠ L.1 := fun e => hnot_inc hp (e ▸ refl_left p q)
    obtain ⟨x, ⟨hx_pq, hxL⟩, -⟩ := hPP.existsUnique_inter ⟨p, q, hne, rfl⟩ L.2 hne_L
    exact hnot_inc (p := x) (L := L) (hp.of_mem_line hPP L.2 hq hx_pq) hxL
  -- Claim 34.9.3: if `(a, A), (b, B) ∈ LB_P` are distinct and `a ∈ B`, then `b ∈ A`.
  have hclaim3 : ∀ {a b : P} {A B : DualPlane P},
      (a, A) ∈ lenzBarlottiFigure P → (b, B) ∈ lenzBarlottiFigure P →
      a ∈ B.1 → b ∈ A.1 := by
    intro a b A B ha hb haB
    by_contra hbA
    have hab : a ≠ b := fun e => hnot_inc hb (e ▸ haB)
    have hAB : A.1 ≠ B.1 := fun e => hnot_inc ha (e ▸ haB)
    obtain ⟨o, ⟨hoA, hoB⟩, -⟩ := hPP.existsUnique_inter A.2 B.2 hAB
    obtain ⟨x, hxA, hxo⟩ := A.2.exists_ne o
    have hxB : x ∉ B.1 := fun h1 => hxo ((hPP.existsUnique_inter A.2 B.2 hAB).unique
      ⟨hxA, h1⟩ ⟨hoA, hoB⟩)
    have hxb : x ≠ b := fun e => hbA (e ▸ hxA)
    have hne_bx_B : line b x ≠ B.1 := fun e => hnot_inc hb (e ▸ refl_left b x)
    obtain ⟨s, ⟨hs_bx, hsB⟩, -⟩ := hPP.existsUnique_inter ⟨b, x, hxb.symm, rfl⟩ B.2 hne_bx_B
    have hlt : #({b, x, s} : Set P) < #(line b x) :=
      calc #({b, x, s} : Set P) ≤ #({x, s} : Set P) + 1 := Cardinal.mk_insert_le
        _ ≤ (#({s} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
        _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
        _ < 4 := by norm_num
        _ ≤ #(line b x) := h4 (line b x) ⟨b, x, hxb.symm, rfl⟩
    obtain ⟨y, hy_bx, hy_not⟩ := Set.not_subset.mp (fun hsub =>
      not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
    have hyB : y ∉ B.1 := fun h1 => hy_not.2.2 ((hPP.existsUnique_inter
      ⟨b, x, hxb.symm, rfl⟩ B.2 hne_bx_B).unique ⟨hy_bx, h1⟩ ⟨hs_bx, hsB⟩)
    obtain ⟨F, hF, hFx⟩ := hb x y
      (fun | Or.inl e => hxb e | Or.inr e => hxB e) hy_bx
      (fun | Or.inl e => hy_not.1 e | Or.inr e => hyB e)
    have hFa : F a = a := hF.2 haB
    have hFA_ne : (⟨F '' A.1, (F.isLine_image_iff A.1).mpr A.2⟩ : DualPlane P) ≠ A := by
      intro e
      have hyA : y ∈ A.1 := (congrArg Subtype.val e) ▸ ⟨x, hxA, hFx⟩
      have hne_bx_A : line b x ≠ A.1 := fun e1 => hbA (e1 ▸ refl_left b x)
      exact hy_not.2.1 ((hPP.existsUnique_inter ⟨b, x, hxb.symm, rfl⟩ A.2 hne_bx_A).unique
        ⟨hy_bx, hyA⟩ ⟨refl_right b x, hxA⟩)
    have himg : (a, ⟨F '' A.1, (F.isLine_image_iff A.1).mpr A.2⟩) ∈ lenzBarlottiFigure P := by
      have h1 := mem_lenzBarlottiFigure_map_equiv ha F
      rwa [hFa] at h1
    exact hFA_ne (hclaim2_fun himg ha)
  -- Claim 34.9.4: if `(a, A), (b, B) ∈ LB_P` are distinct with `b ∉ A` and `{o} = A ∩ B`, then
  -- every `x ∈ line a b \ A` has `M ∈ ℒ_o \ {line a o}` with `(x, M) ∈ LB_P`, and every
  -- `C ∈ ℒ_o \ {line a o}` arises from some `x ∈ line a b \ A`.
  have hclaim4 : ∀ {a b o : P} {A B : DualPlane P},
      (a, A) ∈ lenzBarlottiFigure P → (b, B) ∈ lenzBarlottiFigure P →
      a ≠ b → b ∉ A.1 → o ∈ A.1 → o ∈ B.1 →
      (∀ x ∈ line a b, x ∉ A.1 → ∃ M : DualPlane P,
        o ∈ M.1 ∧ M.1 ≠ line a o ∧ (x, M) ∈ lenzBarlottiFigure P) ∧
      (∀ C : DualPlane P, o ∈ C.1 → C.1 ≠ line a o → ∃ x ∈ line a b,
        x ∉ A.1 ∧ (x, C) ∈ lenzBarlottiFigure P) := by
    intro a b o A B ha hb hab hbA hoA hoB
    have haB : a ∉ B.1 := fun h => hbA (hclaim3 ha hb h)
    have hao : a ≠ o := fun e => hnot_inc ha (e ▸ hoA)
    have hbo : b ≠ o := fun e => hnot_inc hb (e ▸ hoB)
    constructor
    · intro x hx_ab hxA
      by_cases hxa : x = a
      · exact ⟨A, hoA, fun e => hnot_inc ha (e ▸ refl_left a o), hxa ▸ ha⟩
      by_cases hxb : x = b
      · exact ⟨B, hoB, fun e => haB (e ▸ refl_left a o), hxb ▸ hb⟩
      obtain ⟨Φ, hΦ, hΦb⟩ := ha b x
        (fun | Or.inl e => hab e.symm | Or.inr e => hbA e) hx_ab
        (fun | Or.inl e => hxa e | Or.inr e => hxA e)
      let M : DualPlane P := ⟨Φ '' B.1, (Φ.isLine_image_iff B.1).mpr B.2⟩
      have hΦo : Φ o = o := hΦ.2 hoA
      have hoM : o ∈ M.1 := ⟨o, hoB, hΦo⟩
      have hM_ne : M.1 ≠ line a o := fun e => haB (by
        have hΦa : Φ a = a := hΦ.1.apply_self
        have haM : a ∈ Φ '' B.1 := show a ∈ M.1 from e ▸ refl_left a o
        obtain ⟨w, hwB, hwa⟩ := haM
        exact Φ.injective (hwa.trans hΦa.symm) ▸ hwB)
      have htr : (x, M) ∈ lenzBarlottiFigure P := by
        have h1 := mem_lenzBarlottiFigure_map_equiv hb Φ
        rwa [hΦb] at h1
      exact ⟨M, hoM, hM_ne, htr⟩
    · intro C hoC hC_ne
      by_cases hCA : C = A
      · exact ⟨a, refl_left a b, hnot_inc ha, hCA ▸ ha⟩
      by_cases hCB : C = B
      · exact ⟨b, refl_right a b, hbA, hCB ▸ hb⟩
      have haC : a ∉ C.1 := fun h => hC_ne (C.2.line_eq h hoC hao).symm
      obtain ⟨β, hβB, hβo⟩ := B.2.exists_ne o
      have hAB : A.1 ≠ B.1 := fun e => hab (hclaim2_inj ha (Subtype.ext e.symm ▸ hb))
      have hβA : β ∉ A.1 := fun h => hβo ((hPP.existsUnique_inter A.2 B.2 hAB).unique
        ⟨h, hβB⟩ ⟨hoA, hoB⟩)
      have haβ : a ≠ β := fun e => haB (e ▸ hβB)
      have hne_aβ_C : line a β ≠ C.1 := fun e => haC (e ▸ refl_left a β)
      obtain ⟨γ, ⟨hγ_aβ, hγC⟩, -⟩ := hPP.existsUnique_inter ⟨a, β, haβ, rfl⟩ C.2 hne_aβ_C
      have hγa : γ ≠ a := fun e => haC (e ▸ hγC)
      have hγo : γ ≠ o := fun e => haB (by
        have ho_aβ : o ∈ line a β := e ▸ hγ_aβ
        have h1 : line a β = B.1 :=
          (line_eq_of_mem ho_aβ (refl_right a β) hβo.symm).symm.trans (B.2.line_eq hoB hβB hβo.symm)
        exact h1 ▸ refl_left a β)
      have hAC : A.1 ≠ C.1 := fun e => hCA (Subtype.ext e.symm)
      have hγA : γ ∉ A.1 := fun h => hγo ((hPP.existsUnique_inter A.2 C.2 hAC).unique
        ⟨h, hγC⟩ ⟨hoA, hoC⟩)
      obtain ⟨Ψ, hΨ, hΨβ⟩ := ha β γ
        (fun | Or.inl e => haβ e.symm | Or.inr e => hβA e) hγ_aβ
        (fun | Or.inl e => hγa e | Or.inr e => hγA e)
      have hΨB : Ψ '' B.1 = C.1 := by
        rw [← B.2.line_eq hoB hβB hβo.symm, Ψ.image_line, hΨ.2 hoA, hΨβ]
        exact C.2.line_eq hoC hγC hγo.symm
      have hΨb_ab : Ψ b ∈ line a b := by
        have : Ψ b ∈ Ψ '' line b a := ⟨b, refl_left b a, rfl⟩
        rw [hΨ.1 b, line_comm] at this; exact this
      have hΨb_A : Ψ b ∉ A.1 := fun h => hbA (by
        have h1 : Ψ b = Ψ (Ψ b) := (hΨ.2 h).symm
        exact (Ψ.injective h1).symm ▸ h)
      have htr : (Ψ b, C) ∈ lenzBarlottiFigure P := by
        have h1 := mem_lenzBarlottiFigure_map_equiv hb Ψ
        exact (show (⟨Ψ '' B.1, (Ψ.isLine_image_iff B.1).mpr B.2⟩ : DualPlane P) = C from
          Subtype.ext hΨB) ▸ h1
      exact ⟨Ψ b, hΨb_ab, hΨb_A, htr⟩
  -- Claim 34.9.5: if `(a, A), (b, B) ∈ LB_P` are distinct with `b ∉ A`, then `A ∩ B ⊆ line a b`.
  have hclaim5 : ∀ {a b o : P} {A B : DualPlane P},
      (a, A) ∈ lenzBarlottiFigure P → (b, B) ∈ lenzBarlottiFigure P →
      a ≠ b → b ∉ A.1 → o ∈ A.1 → o ∈ B.1 → o ∈ line a b := by
    intro a b o A B ha hb hab hbA hoA hoB
    by_contra ho_ab
    have haB : a ∉ B.1 := fun h => hbA (hclaim3 ha hb h)
    have hAB : A.1 ≠ B.1 := fun e => hab (hclaim2_inj ha (Subtype.ext e.symm ▸ hb))
    let L : DualPlane P := ⟨line a b, ⟨a, b, hab, rfl⟩⟩
    -- Every `x ∈ L` has a unique `M ∈ ℒ_o` with `(x, M) ∈ LB_P`
    have hM_ex : ∀ x : {x : P // x ∈ L.1}, ∃ M : DualPlane P,
        o ∈ M.1 ∧ (x.1, M) ∈ lenzBarlottiFigure P := by
      intro x
      by_cases hxA : x.1 ∉ A.1
      · obtain ⟨M, hoM, -, htr⟩ := (hclaim4 ha hb hab hbA hoA hoB).1 x.1 x.2 hxA
        exact ⟨M, hoM, htr⟩
      · push Not at hxA
        have hxB : x.1 ∉ B.1 := fun hxB => ho_ab ((hPP.existsUnique_inter A.2 B.2 hAB).unique
          ⟨hxA, hxB⟩ ⟨hoA, hoB⟩ ▸ x.2)
        obtain ⟨M, hoM, -, htr⟩ :=
          (hclaim4 hb ha hab.symm haB hoB hoA).1 x.1 (by rw [line_comm]; exact x.2) hxB
        exact ⟨M, hoM, htr⟩
    let Mof : {x : P // x ∈ L.1} → DualPlane P := fun x => Classical.choose (hM_ex x)
    have hMof_spec : ∀ x : {x : P // x ∈ L.1},
        o ∈ (Mof x).1 ∧ (x.1, Mof x) ∈ lenzBarlottiFigure P :=
      fun x => Classical.choose_spec (hM_ex x)
    -- Define `φ x = Mof x ∩ L`: an irreflexive involution on `L`!
    have hφ_ex : ∀ x : {x : P // x ∈ L.1}, ∃ y : {x : P // x ∈ L.1}, y.1 ∈ (Mof x).1 := by
      intro x
      have hne : (Mof x).1 ≠ L.1 := fun e => ho_ab (show o ∈ L.1 from e ▸ (hMof_spec x).1)
      obtain ⟨y, ⟨hyM, hyL⟩, -⟩ := hPP.existsUnique_inter (Mof x).2 L.2 hne
      exact ⟨⟨y, hyL⟩, hyM⟩
    let φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1} := fun x => Classical.choose (hφ_ex x)
    have hφ_mem : ∀ x : {x : P // x ∈ L.1}, (φ x).1 ∈ (Mof x).1 :=
      fun x => Classical.choose_spec (hφ_ex x)
    have hφ_irr : ∀ x : {x : P // x ∈ L.1}, φ x ≠ x := fun x e =>
      hnot_inc (hMof_spec x).2 (by have h1 := hφ_mem x; rwa [e] at h1)
    have hφ_inv : Function.Involutive φ := fun x => by
      have hx_mem : x.1 ∈ (Mof (φ x)).1 :=
        hclaim3 (hMof_spec (φ x)).2 (hMof_spec x).2 (hφ_mem x)
      have hne : (Mof (φ x)).1 ≠ L.1 := fun e => ho_ab (show o ∈ L.1 from e ▸ (hMof_spec (φ x)).1)
      exact Subtype.ext ((hPP.existsUnique_inter (Mof (φ x)).2 L.2 hne).unique
        ⟨hφ_mem (φ x), (φ (φ x)).2⟩ ⟨hx_mem, x.2⟩)
    have h10 := isKBalancedWith_ten_of_involution hPP h4 hSmall8 (L := L) φ hφ_inv hφ_irr
      (fun x M _ htr => (hclaim2_fun htr (hMof_spec x).2) ▸ hφ_mem x)
      (fun x => ⟨Mof x, fun e =>
        ho_ab (show o ∈ L.1 from (congrArg Subtype.val e) ▸ (hMof_spec x).1),
        hφ_mem x, (hMof_spec x).2⟩)
    have hemp := hOrder9 h10 hLenz
    rw [hemp] at ha; exact ha
  -- Claim 34.9.6: if `L \ {o} ⊆ dom[LB_P]` and `LB_P[L \ {o}] = ℒ_o \ {L}` and `dom[LB_P] ⊈ L`,
  -- then `o ∈ dom[LB_P]`.
  have hclaim6 : ∀ {L : DualPlane P} {o : P}, o ∈ L.1 →
      (∀ x ∈ L.1, x ≠ o → ∃ M : DualPlane P, o ∈ M.1 ∧ M ≠ L ∧ (x, M) ∈ lenzBarlottiFigure P) →
      (∀ M : DualPlane P, o ∈ M.1 → M ≠ L → ∃ x ∈ L.1, x ≠ o ∧ (x, M) ∈ lenzBarlottiFigure P) →
      (∃ (c : P) (C : DualPlane P), (c, C) ∈ lenzBarlottiFigure P ∧ c ∉ L.1) →
      ∃ Λ : DualPlane P, (o, Λ) ∈ lenzBarlottiFigure P := by
    intro L o hoL hdom hrng ⟨c, C, hcC, hcL⟩
    have hCL : C ≠ L := by
      intro hCL_eq
      obtain ⟨x, hxL, hxo⟩ := L.2.exists_ne o
      obtain ⟨y, hy_xo, hyx, hyo⟩ := hPP.isLong_three.exists_third_point hxo
      have hyL : y ∈ L.1 := (L.2.line_eq hxL hoL hxo).symm ▸ hy_xo
      obtain ⟨X, hoX, -, hxX⟩ := hdom x hxL hxo
      obtain ⟨Y, hoY, -, hyY⟩ := hdom y hyL hyo
      have hXY : X.1 ≠ Y.1 := fun e => hyx (hclaim2_inj hyY (Subtype.ext e ▸ hxX))
      have hcX : c ∈ X.1 := hclaim3 hxX hcC (hCL_eq.symm ▸ hxL)
      have hcY : c ∈ Y.1 := hclaim3 hyY hcC (hCL_eq.symm ▸ hyL)
      have hco : c = o := (hPP.existsUnique_inter X.2 Y.2 hXY).unique ⟨hcX, hcY⟩ ⟨hoX, hoY⟩
      exact hcL (hco ▸ hoL)
    obtain ⟨γ, ⟨hγC, hγL⟩, -⟩ := hPP.existsUnique_inter C.2 L.2 (fun e => hCL (Subtype.ext e))
    have hγo : γ ≠ o := by
      rintro rfl
      obtain ⟨x, hxL, -, hxC⟩ := hrng C hγC hCL
      exact hcL (hclaim2_inj hcC hxC ▸ hxL)
    have hoC : o ∉ C.1 := fun h => hγo ((hPP.existsUnique_inter C.2 L.2
      (fun e => hCL (Subtype.ext e))).unique ⟨hγC, hγL⟩ ⟨h, hoL⟩)
    have hoc : o ≠ c := fun e => hcL (e ▸ hoL)
    have hoc_ne_L : (⟨line o c, ⟨o, c, hoc, rfl⟩⟩ : DualPlane P) ≠ L :=
      fun e => hcL ((congrArg Subtype.val e) ▸ refl_right o c)
    obtain ⟨a_oc, ha_oc_L, -, ha_oc_tr⟩ :=
      hrng ⟨line o c, ⟨o, c, hoc, rfl⟩⟩ (refl_left o c) hoc_ne_L
    -- Pick `a ∈ L \ {o, γ, a_oc}`
    have hlt_a : #({o, γ, a_oc} : Set P) < #(L.1) :=
      calc #({o, γ, a_oc} : Set P) ≤ #({γ, a_oc} : Set P) + 1 := Cardinal.mk_insert_le
        _ ≤ (#({a_oc} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
        _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
        _ < 4 := by norm_num
        _ ≤ #(L.1) := h4 L.1 L.2
    obtain ⟨a, haL, ha_not⟩ := Set.not_subset.mp (fun hsub =>
      not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt_a)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha_not
    obtain ⟨A, hoA, hAL, haA⟩ := hdom a haL ha_not.1
    have hA_ne_oc : A.1 ≠ line o c := fun e => ha_not.2.2
      (hclaim2_inj haA ((show (⟨line o c, ⟨o, c, hoc, rfl⟩⟩ : DualPlane P) = A from
        Subtype.ext e.symm) ▸ ha_oc_tr))
    -- Pick `x ∈ line c a \ ({c, a} ∪ C)`
    have hca : c ≠ a := fun e => hcL (e ▸ haL)
    have hne_ca_C : line c a ≠ C.1 := fun e => hnot_inc hcC (e ▸ refl_left c a)
    obtain ⟨s₁, ⟨hs₁_ca, hs₁C⟩, -⟩ := hPP.existsUnique_inter ⟨c, a, hca, rfl⟩ C.2 hne_ca_C
    have hlt_x : #({c, a, s₁} : Set P) < #(line c a) :=
      calc #({c, a, s₁} : Set P) ≤ #({a, s₁} : Set P) + 1 := Cardinal.mk_insert_le
        _ ≤ (#({s₁} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
        _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
        _ < 4 := by norm_num
        _ ≤ #(line c a) := h4 (line c a) ⟨c, a, hca, rfl⟩
    obtain ⟨x, hx_ca, hx_not⟩ := Set.not_subset.mp (fun hsub =>
      not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt_x)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not
    have hxC : x ∉ C.1 := fun h => hx_not.2.2 ((hPP.existsUnique_inter ⟨c, a, hca, rfl⟩ C.2
      hne_ca_C).unique ⟨hx_ca, h⟩ ⟨hs₁_ca, hs₁C⟩)
    have haC : a ∉ C.1 := fun h => ha_not.2.1 ((hPP.existsUnique_inter C.2 L.2
      (fun e => hCL (Subtype.ext e))).unique ⟨h, haL⟩ ⟨hγC, hγL⟩)
    have hx_oc : x ∉ line o c := fun h => hx_not.1 ((hPP.existsUnique_inter ⟨c, a, hca, rfl⟩
      ⟨o, c, hoc, rfl⟩ (fun e => hcL (by
        have ho_ca : o ∈ line c a := e ▸ refl_left o c
        have := (line_eq_of_mem ho_ca (refl_right c a) (Ne.symm ha_not.1)).symm.trans
          (L.2.line_eq hoL haL (Ne.symm ha_not.1))
        exact this ▸ refl_left c a))).unique ⟨hx_ca, h⟩ ⟨refl_left c a, refl_right o c⟩)
    obtain ⟨Φ, hΦ, hΦa⟩ := hcC a x
      (fun | Or.inl e => hca e.symm | Or.inr e => haC e) hx_ca
      (fun | Or.inl e => hx_not.1 e | Or.inr e => hxC e)
    let X : DualPlane P := ⟨Φ '' A.1, (Φ.isLine_image_iff A.1).mpr A.2⟩
    have hxX : (x, X) ∈ lenzBarlottiFigure P := by
      have h1 := mem_lenzBarlottiFigure_map_equiv haA Φ
      rwa [hΦa] at h1
    have hoX : o ∉ X.1 := by
      rintro ⟨w, hwA, hwo⟩
      have hw_oc : w ∈ line o c := by
        have h1 : Φ.symm o ∈ Φ.symm '' line o c := ⟨o, refl_left o c, rfl⟩
        rw [← LinerEquiv.inv_eq_symm, hΦ.1.inv o] at h1
        exact (Φ.injective (hwo.trans (Φ.apply_symm_apply o).symm)) ▸ h1
      have hwo_eq : w = o := (hPP.existsUnique_inter A.2 ⟨o, c, hoc, rfl⟩ hA_ne_oc).unique
        ⟨hwA, hw_oc⟩ ⟨hoA, refl_left o c⟩
      have hΦo : Φ o = o := hwo_eq ▸ hwo
      have hΦne : Φ ≠ 1 := fun e => hx_not.2.1 (by rw [← hΦa, e]; rfl)
      have hmem : o ∈ insert c C.1 := (autCentralAxial_fixSet hPP C.2 hΦ hΦne) ▸ hΦo
      rcases hmem with h | h
      · exact hoc h
      · exact hoC h
    -- Pick `y ∈ line o x \ ({o, x} ∪ X ∪ C ∪ line c γ)` using `IsLong P 8`
    have hox : o ≠ x := fun e => hx_oc (e ▸ refl_left o c)
    have hne_ox_X : line o x ≠ X.1 := fun e => hoX (e ▸ refl_left o x)
    have hne_ox_C : line o x ≠ C.1 := fun e => hoC (e ▸ refl_left o x)
    have hcγ : c ≠ γ := fun e => hcL (e ▸ hγL)
    have ho_cγ : o ∉ line c γ := fun h => hcL (by
      have := (line_eq_of_mem h (refl_right c γ) hγo.symm).symm.trans (L.2.line_eq hoL hγL hγo.symm)
      exact this ▸ refl_left c γ)
    have hne_ox_cγ : line o x ≠ line c γ := fun e => ho_cγ (e ▸ refl_left o x)
    obtain ⟨t₁, ⟨ht₁_ox, ht₁X⟩, -⟩ := hPP.existsUnique_inter ⟨o, x, hox, rfl⟩ X.2 hne_ox_X
    obtain ⟨t₂, ⟨ht₂_ox, ht₂C⟩, -⟩ := hPP.existsUnique_inter ⟨o, x, hox, rfl⟩ C.2 hne_ox_C
    obtain ⟨t₃, ⟨ht₃_ox, ht₃cγ⟩, -⟩ :=
      hPP.existsUnique_inter ⟨o, x, hox, rfl⟩ ⟨c, γ, hcγ, rfl⟩ hne_ox_cγ
    have hlt_y : #({o, x, t₁, t₂, t₃} : Set P) < #(line o x) :=
      calc #({o, x, t₁, t₂, t₃} : Set P)
          ≤ #({x, t₁, t₂, t₃} : Set P) + 1 := Cardinal.mk_insert_le
        _ ≤ (#({t₁, t₂, t₃} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
        _ ≤ ((#({t₂, t₃} : Set P) + 1) + 1) + 1 :=
            add_le_add (add_le_add Cardinal.mk_insert_le le_rfl) le_rfl
        _ ≤ (((#({t₃} : Set P) + 1) + 1) + 1) + 1 :=
            add_le_add (add_le_add (add_le_add Cardinal.mk_insert_le le_rfl) le_rfl) le_rfl
        _ = (((1 + 1) + 1) + 1) + 1 := by rw [Cardinal.mk_singleton]
        _ < 8 := by norm_num
        _ ≤ #(line o x) := h8 (line o x) ⟨o, x, hox, rfl⟩
    obtain ⟨y, hy_ox, hy_not⟩ := Set.not_subset.mp (fun hsub =>
      not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt_y)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
    have hyX : y ∉ X.1 := fun h => hy_not.2.2.1 ((hPP.existsUnique_inter ⟨o, x, hox, rfl⟩ X.2
      hne_ox_X).unique ⟨hy_ox, h⟩ ⟨ht₁_ox, ht₁X⟩)
    have hyC : y ∉ C.1 := fun h => hy_not.2.2.2.1 ((hPP.existsUnique_inter ⟨o, x, hox, rfl⟩ C.2
      hne_ox_C).unique ⟨hy_ox, h⟩ ⟨ht₂_ox, ht₂C⟩)
    have hy_cγ : y ∉ line c γ := fun h => hy_not.2.2.2.2 ((hPP.existsUnique_inter ⟨o, x, hox, rfl⟩
      ⟨c, γ, hcγ, rfl⟩ hne_ox_cγ).unique ⟨hy_ox, h⟩ ⟨ht₃_ox, ht₃cγ⟩)
    have hcy : c ≠ y := fun e => hx_oc (by
      have hc_ox : c ∈ line o x := e ▸ hy_ox
      have h1 : line o x = line o c := (line_eq_of_mem (refl_left o x) hc_ox hoc).symm
      exact h1 ▸ refl_right o x)
    have hne_cy_L : line c y ≠ L.1 := fun e => hcL (e ▸ refl_left c y)
    obtain ⟨b, ⟨hb_cy, hbL⟩, -⟩ := hPP.existsUnique_inter ⟨c, y, hcy, rfl⟩ L.2 hne_cy_L
    have hbo : b ≠ o := fun e => hy_not.1 ((hPP.existsUnique_inter ⟨o, c, hoc, rfl⟩
      ⟨o, x, hox, rfl⟩ (fun e1 => hx_oc (e1 ▸ refl_right o x))).unique
      ⟨by rw [line_comm,
        line_eq_of_mem (refl_left c y) (e ▸ hb_cy) hoc.symm]; exact refl_right c y, hy_ox⟩
      ⟨refl_left o c, refl_left o x⟩)
    obtain ⟨B, -, -, hbB⟩ := hdom b hbL hbo
    have hbC : b ∉ C.1 := fun h => hy_cγ (by
      have hbγ : b = γ := (hPP.existsUnique_inter C.2 L.2
        (fun e => hCL (Subtype.ext e))).unique ⟨h, hbL⟩ ⟨hγC, hγL⟩
      exact (line_eq_of_mem (refl_left c y) (hbγ ▸ hb_cy) hcγ).symm ▸ refl_right c y)
    have hcb : c ≠ b := fun e => hcL (e ▸ hbL)
    have hy_cb : y ∈ line c b := (line_eq_of_mem (refl_left c y) hb_cy hcb).symm ▸ refl_right c y
    obtain ⟨Ψ, -, hΨb⟩ := hcC b y
      (fun | Or.inl e => hcb e.symm | Or.inr e => hbC e) hy_cb
      (fun | Or.inl e => hcy e.symm | Or.inr e => hyC e)
    let Y : DualPlane P := ⟨Ψ '' B.1, (Ψ.isLine_image_iff B.1).mpr B.2⟩
    have hyY : (y, Y) ∈ lenzBarlottiFigure P := by
      have h1 := mem_lenzBarlottiFigure_map_equiv hbB Ψ
      rwa [hΨb] at h1
    have ho_xy : o ∈ line x y := by
      exact (line_eq_of_mem (refl_right o x) hy_ox (Ne.symm hy_not.2.1)).symm ▸ refl_left o x
    obtain ⟨φ, -, hφy⟩ := hxX y o
      (fun | Or.inl e => hy_not.2.1 e | Or.inr e => hyX e) ho_xy
      (fun | Or.inl e => hox e | Or.inr e => hoX e)
    refine ⟨⟨φ '' Y.1, (φ.isLine_image_iff Y.1).mpr Y.2⟩, ?_⟩
    have h1 := mem_lenzBarlottiFigure_map_equiv hyY φ
    rwa [hφy] at h1
  -- Claim 34.9.7: under the same hypotheses, `dom[LB_P] = L \ {o}`.
  have hclaim7 : ∀ {L : DualPlane P} {o : P}, o ∈ L.1 →
      (∀ x ∈ L.1, x ≠ o → ∃ M : DualPlane P, o ∈ M.1 ∧ M ≠ L ∧ (x, M) ∈ lenzBarlottiFigure P) →
      (∀ M : DualPlane P, o ∈ M.1 → M ≠ L → ∃ x ∈ L.1, x ≠ o ∧ (x, M) ∈ lenzBarlottiFigure P) →
      ∀ (c : P) (C : DualPlane P), (c, C) ∈ lenzBarlottiFigure P → c ∈ L.1 ∧ c ≠ o := by
    intro L o hoL hdom hrng
    have hno_o : ∀ Λ : DualPlane P, (o, Λ) ∉ lenzBarlottiFigure P := by
      intro Λ hoΛ
      have ho_not_Λ : o ∉ Λ.1 := hnot_inc hoΛ
      have hΛL : Λ.1 ≠ L.1 := fun e => ho_not_Λ (e ▸ hoL)
      obtain ⟨s, ⟨hsΛ, hsL⟩, -⟩ := hPP.existsUnique_inter Λ.2 L.2 hΛL
      obtain ⟨x, hxL, hxo⟩ := L.2.exists_ne o
      -- Pick `x ∈ L \ {o, s}`
      have hlt : #({o, s} : Set P) < #(L.1) :=
        calc #({o, s} : Set P) ≤ #({s} : Set P) + 1 := Cardinal.mk_insert_le
          _ = 1 + 1 := by rw [Cardinal.mk_singleton]
          _ < 4 := by norm_num
          _ ≤ #(L.1) := h4 L.1 L.2
      obtain ⟨x, hxL, hx_not⟩ := Set.not_subset.mp (fun hsub =>
        not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not
      have hxΛ : x ∉ Λ.1 := fun h => hx_not.2 ((hPP.existsUnique_inter Λ.2 L.2 hΛL).unique
        ⟨h, hxL⟩ ⟨hsΛ, hsL⟩)
      -- Find `y ∈ L \ {o, x, s}`
      have hlt2 : #({o, x, s} : Set P) < #(L.1) :=
        calc #({o, x, s} : Set P) ≤ #({x, s} : Set P) + 1 := Cardinal.mk_insert_le
          _ ≤ (#({s} : Set P) + 1) + 1 := add_le_add Cardinal.mk_insert_le le_rfl
          _ = (1 + 1) + 1 := by rw [Cardinal.mk_singleton]
          _ < 4 := by norm_num
          _ ≤ #(L.1) := h4 L.1 L.2
      obtain ⟨y, hyL, hy_not⟩ := Set.not_subset.mp (fun hsub =>
        not_lt_of_ge (Cardinal.mk_le_mk_of_subset hsub) hlt2)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy_not
      have hyΛ : y ∉ Λ.1 := fun h => hy_not.2.2 ((hPP.existsUnique_inter Λ.2 L.2 hΛL).unique
        ⟨h, hyL⟩ ⟨hsΛ, hsL⟩)
      obtain ⟨F, hF, hFx⟩ := hoΛ x y
        (fun | Or.inl e => hx_not.1 e | Or.inr e => hxΛ e)
        ((L.2.line_eq hoL hxL (Ne.symm hx_not.1)).symm ▸ hyL)
        (fun | Or.inl e => hy_not.1 e | Or.inr e => hyΛ e)
      obtain ⟨X, hoX, -, hxX⟩ := hdom x hxL hx_not.1
      have hFX : F '' X.1 = X.1 := by
        obtain ⟨z, hzX, hzo⟩ := X.2.exists_ne o
        rw [← X.2.line_eq hzX hoX hzo]; exact hF.1 z
      have hyX : (y, X) ∈ lenzBarlottiFigure P := by
        have h1 := mem_lenzBarlottiFigure_map_equiv hxX F
        rw [hFx] at h1
        exact (show (⟨F '' X.1, (F.isLine_image_iff X.1).mpr X.2⟩ : DualPlane P) = X from
          Subtype.ext hFX) ▸ h1
      exact hy_not.2.1 (hclaim2_inj hyX hxX)
    intro c C hcC
    refine ⟨?_, fun e => hno_o C (e ▸ hcC)⟩
    by_contra hcL
    obtain ⟨Λ, hoΛ⟩ := hclaim6 hoL hdom hrng ⟨c, C, hcC, hcL⟩
    exact hno_o Λ hoΛ
  -- Now finish Case `(∘)`!
  by_cases hemp : lenzBarlottiFigure P = ∅
  · exact Or.inl hemp
  obtain ⟨⟨a, A⟩, haA⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  by_cases h1 : lenzBarlottiFigure P = {(a, A)}
  · exact Or.inr (Or.inl ⟨a, A, hnot_inc haA, h1⟩)
  have hne_ex : ∃ x ∈ lenzBarlottiFigure P, x ≠ (a, A) := by
    by_contra hall; push Not at hall
    apply h1; ext x; simp only [Set.mem_singleton_iff]
    exact ⟨hall x, fun hx => hx ▸ haA⟩
  obtain ⟨⟨b, B⟩, hbB, hne_ab⟩ := hne_ex
  by_cases hdiag : ∃ (h d : P) (V E : DualPlane P),
      (h, V) ∈ lenzBarlottiFigure P ∧ (d, E) ∈ lenzBarlottiFigure P ∧ h ≠ d ∧ d ∉ V.1
  · -- Subcase `(∘\)`
    right; right; right; right
    obtain ⟨h, d, V, E, hhV, hdE, hhd, hdV⟩ := hdiag
    have hVE : V.1 ≠ E.1 := fun e => hhd (hclaim2_inj hhV (Subtype.ext e.symm ▸ hdE))
    obtain ⟨v, ⟨hvV, hvE⟩, -⟩ := hPP.existsUnique_inter V.2 E.2 hVE
    have hv_hd : v ∈ line h d := hclaim5 hhV hdE hhd hdV hvV hvE
    let L : DualPlane P := ⟨line h d, ⟨h, d, hhd, rfl⟩⟩
    have hhv : h ≠ v := fun e => hnot_inc hhV (e ▸ hvV)
    have hL_eq : line h v = L.1 := L.2.line_eq (refl_left h d) hv_hd hhv
    have hdom : ∀ x ∈ L.1, x ≠ v → ∃ M : DualPlane P,
        v ∈ M.1 ∧ M ≠ L ∧ (x, M) ∈ lenzBarlottiFigure P := by
      intro x hxL hxv
      have hxV : x ∉ V.1 := fun h1 => hxv ((hPP.existsUnique_inter V.2 L.2
        (fun e => hnot_inc hhV (e ▸ refl_left h d))).unique ⟨h1, hxL⟩ ⟨hvV, hv_hd⟩)
      obtain ⟨M, hvM, hM_ne, htr⟩ := (hclaim4 hhV hdE hhd hdV hvV hvE).1 x hxL hxV
      exact ⟨M, hvM, fun e => hM_ne ((congrArg Subtype.val e).trans hL_eq.symm), htr⟩
    have hrng : ∀ M : DualPlane P, v ∈ M.1 → M ≠ L → ∃ x ∈ L.1,
        x ≠ v ∧ (x, M) ∈ lenzBarlottiFigure P := by
      intro M hvM hML
      obtain ⟨x, hxL, hxV, htr⟩ := (hclaim4 hhV hdE hhd hdV hvV hvE).2 M hvM
        (fun e => hML (Subtype.ext (e.trans hL_eq)))
      exact ⟨x, hxL, fun e => hxV (e ▸ hvV), htr⟩
    let Ffun : {x : P // x ∈ L.1 ∧ x ≠ v} → {M : DualPlane P // v ∈ M.1 ∧ M ≠ L} := fun x =>
      ⟨Classical.choose (hdom x.1 x.2.1 x.2.2),
       (Classical.choose_spec (hdom x.1 x.2.1 x.2.2)).1,
       (Classical.choose_spec (hdom x.1 x.2.1 x.2.2)).2.1⟩
    have hF_mem : ∀ x : {x : P // x ∈ L.1 ∧ x ≠ v}, (x.1, (Ffun x).1) ∈ lenzBarlottiFigure P :=
      fun x => (Classical.choose_spec (hdom x.1 x.2.1 x.2.2)).2.2
    have hF_bij : Function.Bijective Ffun := by
      refine ⟨fun x y hxy => Subtype.ext (hclaim2_inj (hF_mem x)
        ((congrArg Subtype.val hxy) ▸ hF_mem y)), fun M => ?_⟩
      obtain ⟨x, hxL, hxv, hxM⟩ := hrng M.1 M.2.1 M.2.2
      exact ⟨⟨x, hxL, hxv⟩, Subtype.ext (hclaim2_fun (hF_mem ⟨x, hxL, hxv⟩) hxM)⟩
    refine ⟨v, L, hv_hd, Equiv.ofBijective Ffun hF_bij, ?_⟩
    ext ⟨c, C⟩; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hcC
      obtain ⟨hcL, hcv⟩ := hclaim7 hv_hd hdom hrng c C hcC
      exact ⟨⟨c, hcL, hcv⟩, Prod.ext rfl (hclaim2_fun hcC (hF_mem ⟨c, hcL, hcv⟩))⟩
    · rintro ⟨x, hx⟩; rw [hx]; exact hF_mem x
  · -- Subcase: for all distinct `(x, X), (y, Y) ∈ LB_P`, `y ∈ X` and `x ∈ Y`.
    push Not at hdiag
    have hab : a ≠ b := fun e => hne_ab (Prod.ext e.symm (hclaim2_fun hbB (e ▸ haA)))
    have hbA : b ∈ A.1 := hdiag a b A B haA hbB hab
    have haB : a ∈ B.1 := hdiag b a B A hbB haA hab.symm
    by_cases h2 : lenzBarlottiFigure P = {(a, A), (b, B)}
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, A, B, haB, hnot_inc haA, hbA, hnot_inc hbB, h2⟩))
    · right; right; right; left
      have h3_ex : ∃ x ∈ lenzBarlottiFigure P, x ≠ (a, A) ∧ x ≠ (b, B) := by
        by_contra hall; push Not at hall
        apply h2; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hx; by_contra hnot; push Not at hnot; exact hnot.2 (hall x hx hnot.1)
        · rintro (rfl | rfl)
          · exact haA
          · exact hbB
      obtain ⟨⟨c, C⟩, hcC, hcA, hcB⟩ := h3_ex
      have hac : a ≠ c := fun e => hcA (Prod.ext e.symm (hclaim2_fun hcC (e ▸ haA)))
      have hbc : b ≠ c := fun e => hcB (Prod.ext e.symm (hclaim2_fun hcC (e ▸ hbB)))
      have hcA_mem : c ∈ A.1 := hdiag a c A C haA hcC hac
      have hcB_mem : c ∈ B.1 := hdiag b c B C hbB hcC hbc
      have haC_mem : a ∈ C.1 := hdiag c a C A hcC haA hac.symm
      have hbC_mem : b ∈ C.1 := hdiag c b C B hcC hbB hbc.symm
      have hA_eq : A = ⟨line b c, ⟨b, c, hbc, rfl⟩⟩ :=
        Subtype.ext (A.2.line_eq hbA hcA_mem hbc).symm
      have hB_eq : B = ⟨line a c, ⟨a, c, hac, rfl⟩⟩ :=
        Subtype.ext (B.2.line_eq haB hcB_mem hac).symm
      have hC_eq : C = ⟨line a b, ⟨a, b, hab, rfl⟩⟩ :=
        Subtype.ext (C.2.line_eq haC_mem hbC_mem hab).symm
      have hc_ab : c ∉ line a b := by
        rw [← show C.1 = line a b from congrArg Subtype.val hC_eq]; exact hnot_inc hcC
      refine ⟨a, b, c, hab, hac, hbc, hc_ab, ?_⟩
      rw [← hA_eq, ← hB_eq, ← hC_eq]
      ext ⟨d, D⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hdD
        by_cases hda : d = a
        · exact Or.inl (Prod.ext hda (hclaim2_fun (hda ▸ hdD) haA))
        by_cases hdb : d = b
        · exact Or.inr (Or.inl (Prod.ext hdb (hclaim2_fun (hdb ▸ hdD) hbB)))
        have hdA : d ∈ A.1 := hdiag a d A D haA hdD (Ne.symm hda)
        have hdB : d ∈ B.1 := hdiag b d B D hbB hdD (Ne.symm hdb)
        have hAB : A.1 ≠ B.1 := fun e => hnot_inc haA (e ▸ haB)
        have hdc : d = c := (hPP.existsUnique_inter A.2 B.2 hAB).unique
          ⟨hdA, hdB⟩ ⟨hcA_mem, hcB_mem⟩
        exact Or.inr (Or.inr (Prod.ext hdc (hclaim2_fun (hdc ▸ hdD) hcC)))
      · rintro (h' | h' | h')
        · rw [h']; exact haA
        · rw [h']; exact hbB
        · rw [h']; exact hcC

/-- Theorem 34.9.1 (Barlotti, 1957): The Lenz–Barlotti figure `lenzBarlottiFigure P` of any
projective plane `P` is equal to one of the 18 canonical sets. -/
theorem lenzBarlotti_classification (hPP : IsProjectivePlane P)
    (hSmall8 : ¬ IsLong P 8 → IsDesarguesian P)
    (hOrder9 : IsKBalancedWith P 2 10 → lenzFigure P = ∅ → lenzBarlottiFigure P = ∅)
    (hTF : ∀ (h4 : IsLong P 4) (B : ProjectiveBase P), ¬ (B.toTernar hPP h4).IsCorps →
      ∀ c, c ≠ (B.toTernar hPP h4).one → ∀ n : ℕ, 0 < n →
        (B.toTernar hPP h4).dotPow c n ≠ (B.toTernar hPP h4).one) :
    ∃ t : LenzBarlottiType, HasLenzBarlottiFigure P t := by
  by_cases h4 : IsLong P 4
  · obtain ⟨lt, hlt⟩ := lenz_classification hPP
    cases lt with
    | empty =>
      rcases lenzBarlotti_of_lenz_empty hPP h4 hSmall8 hOrder9 hlt with
        h | h | h | h | h
      · exact ⟨.emptyEmpty, h⟩
      · exact ⟨.emptyPoint, h⟩
      · exact ⟨.emptyTwo, h⟩
      · exact ⟨.emptyTri, h⟩
      · exact ⟨.emptyDiag, h⟩
    | pointLine =>
      rcases lenzBarlotti_of_lenz_pointLine hPP h4 hSmall8 (hTF h4) hlt with h | h
      · exact ⟨.pointLineEmpty, h⟩
      · exact ⟨.pointLinePoint, h⟩
    | point =>
      rcases lenzBarlotti_of_lenz_point hPP h4 hSmall8 hlt with h | h | h
      · exact ⟨.pointEmpty, h⟩
      · exact ⟨.pointEq, h⟩
      · exact ⟨.pointInv, h⟩
    | line =>
      rcases lenzBarlotti_of_lenz_line hPP h4 hSmall8 hlt with h | h | h
      · exact ⟨.lineEmpty, h⟩
      · exact ⟨.lineParallel, h⟩
      · exact ⟨.lineInv, h⟩
    | pointAndLine =>
      exact ⟨.plusEmpty, lenzBarlotti_of_lenz_pointAndLine hPP h4 hlt⟩
    | star =>
      rcases lenzBarlotti_of_lenz_star hPP h4 hlt with h | h
      · exact ⟨.starEmpty, h⟩
      · exact ⟨.starPoint, h⟩
    | full =>
      rcases lenzBarlotti_of_lenz_full hPP h4 hlt with h | h
      · exact ⟨.fullEmpty, h⟩
      · exact ⟨.fullFull, h⟩
  · refine ⟨.fullFull, ?_⟩
    ext ⟨p, L⟩; simp only [mem_lenzBarlottiFigure_iff, Set.mem_univ, iff_true]
    exact isPointLineTransitive_of_not_isLong_four hPP h4 L.2

end CoreLemmas

end Liner
