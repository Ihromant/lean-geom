import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Prime.Basic
import LeanGeom.Liner.ProjectiveClassifications.CentralMatrix

/-!
# The Lenz Graph and Gleason's Theorem (Chapter 34, §34.10, Part 2)

Formalizes the Lenz graph `LG(P)` and its wideness/connectedness properties (Definition 34.10.11),
the elation subgroup `autAxis P hPP hL`, counting formulas for finite projective planes,
Claims 34.10.13–34.10.14, and Gleason's Theorem (Theorem 34.10.12).
-/

namespace Liner

open scoped Cardinal

universe u

section LenzGraphDefs

variable {P : Type u} [Liner P]

/-- Definition 34.10.11: The vertex set `V_P` of the Lenz graph `LG(P)` consists of all incident
point-line pairs `(p, L)` with `|Aut_{p, L}(P)| > 1`. -/
noncomputable def lenzGraphVertices (P : Type u) [Liner P] : Set (P × DualPlane P) :=
  {x | x.1 ∈ x.2.1 ∧ 1 < Nat.card (autCentralAxial P x.1 x.2.1)}

/-- Definition 34.10.11: Two distinct vertices of `LG(P)` are adjacent if they share a point or
a line. -/
def lenzGraphAdj (x y : P × DualPlane P) : Prop :=
  x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

/-- Definition 34.10.11: `LG(P)` is line-wide if every line contains at least two distinct
points `p, q` with `(p, L), (q, L) ∈ V_P`. -/
def IsLenzGraphLineWide (P : Type u) [Liner P] : Prop :=
  ∀ L : DualPlane P, ∃ p q : P, p ≠ q ∧
    (p, L) ∈ lenzGraphVertices P ∧ (q, L) ∈ lenzGraphVertices P

/-- Definition 34.10.11: `LG(P)` is point-wide if every point lies on at least two distinct
lines `L, Λ` with `(p, L), (p, Λ) ∈ V_P`. -/
def IsLenzGraphPointWide (P : Type u) [Liner P] : Prop :=
  ∀ p : P, ∃ L Λ : DualPlane P, L ≠ Λ ∧
    (p, L) ∈ lenzGraphVertices P ∧ (p, Λ) ∈ lenzGraphVertices P

/-- Definition 34.10.11: `LG(P)` is wide if it is both line-wide and point-wide. -/
def IsLenzGraphWide (P : Type u) [Liner P] : Prop :=
  IsLenzGraphLineWide P ∧ IsLenzGraphPointWide P

/-- Definition 34.10.11: `LG(P)` is connected if any two vertices in `V_P` are joined by a path
in `V_P` along `lenzGraphAdj`. -/
def IsLenzGraphConnected (P : Type u) [Liner P] : Prop :=
  ∀ x ∈ lenzGraphVertices P, ∀ y ∈ lenzGraphVertices P,
    Relation.ReflTransGen
      (fun u v => u ∈ lenzGraphVertices P ∧ v ∈ lenzGraphVertices P ∧ lenzGraphAdj u v) x y

/-- The subgroup `Aut_L(P) = ⋃_{x ∈ L} Aut_{x, L}(P)` of elations with axis `L`. -/
def autAxis (P : Type u) [Liner P] (hPP : IsProjectivePlane P) {L : Set P} (hL : IsLine L) :
    Subgroup (LinerEquiv P P) where
  carrier := {A : LinerEquiv P P | ∃ x ∈ L, A ∈ autCentralAxial P x L}
  one_mem' := by
    obtain ⟨x, hx, -⟩ := hL.exists_two_ne
    exact ⟨x, hx, (autCentralAxial P x L).one_mem⟩
  mul_mem' := by
    rintro A B ⟨x, hxL, hA⟩ ⟨y, hyL, hB⟩
    have hfix : L ⊆ fixSet (A * B) := fun z hz => by
      change A (B z) = z; rw [hB.2 hz, hA.2 hz]
    by_cases hAB1 : A * B = 1
    · rw [hAB1]; exact ⟨x, hxL, (autCentralAxial P x L).one_mem⟩
    · obtain ⟨c, hc⟩ := (isCentral_iff_isAxial hPP (A * B)).mpr ⟨L, hL, hfix⟩
      refine ⟨c, ?_, hc, hfix⟩
      by_contra hcL
      have h1 : A (B c) = c := hc.apply_self
      by_cases hBc : B c = c
      · rw [hBc] at h1
        have hA1 : A = 1 := by
          by_contra hAne
          have hc_in : c ∈ insert x L :=
            (autCentralAxial_fixSet hPP hL hA hAne) ▸ (show c ∈ fixSet A from h1)
          rcases hc_in with rfl | hcL'
          · exact hcL hxL
          · exact hcL hcL'
        have hB1 : B = 1 := by
          by_contra hBne
          have hc_in : c ∈ insert y L :=
            (autCentralAxial_fixSet hPP hL hB hBne) ▸ (show c ∈ fixSet B from hBc)
          rcases hc_in with rfl | hcL'
          · exact hcL hyL
          · exact hcL hcL'
        exact hAB1 (by rw [hA1, hB1, mul_one])
      · have h2 : B c ∈ line c y := by
          have : B c ∈ B '' line c y := ⟨c, refl_left c y, rfl⟩
          rwa [hB.1 c] at this
        have hA_inv : A.symm c = B c := by
          conv_lhs => rw [← h1]
          exact A.symm_apply_apply (B c)
        have hBc_cx : B c ∈ line c x := by
          rw [← hA_inv]
          have : (A⁻¹ : LinerEquiv P P) c ∈ (A⁻¹ : LinerEquiv P P) '' line c x :=
            ⟨c, refl_left c x, rfl⟩
          rw [hA.1.inv c] at this
          simpa [LinerEquiv.inv_eq_symm] using this
        have hcy : c ≠ y := fun e => hcL (e ▸ hyL)
        have hcx : c ≠ x := fun e => hcL (e ▸ hxL)
        have hline_cy : line c (B c) = line c y := line_eq_of_mem (refl_left c y) h2 (Ne.symm hBc)
        have hline_cx : line c (B c) = line c x :=
          line_eq_of_mem (refl_left c x) hBc_cx (Ne.symm hBc)
        have hxy : x = y := (hPP.existsUnique_inter ⟨c, x, hcx, rfl⟩ hL
          (fun e => hcL (e ▸ refl_left c x))).unique
          ⟨refl_right c x, hxL⟩ ⟨(hline_cx.symm.trans hline_cy) ▸ refl_right c y, hyL⟩
        subst hxy
        have hAB_mem : A * B ∈ autCentralAxial P x L := (autCentralAxial P x L).mul_mem hA hB
        have hcx' : c = x := hPP.centre_unique hAB1 hc hAB_mem.1
        exact hcL (hcx' ▸ hxL)
  inv_mem' := fun {A} ⟨x, hxL, hA⟩ => ⟨x, hxL, (autCentralAxial P x L).inv_mem hA⟩

lemma mem_autAxis_iff (hPP : IsProjectivePlane P) {L : Set P} (hL : IsLine L)
    {A : LinerEquiv P P} :
    A ∈ autAxis P hPP hL ↔ ∃ x ∈ L, A ∈ autCentralAxial P x L := Iff.rfl

/-- `LinerEquiv.dualEquiv` induces a group isomorphism
`autCentralAxial P p L.1 ≃* autCentralAxial (DualPlane P) L (dualPencil p)`. -/
noncomputable def autCentralAxialDualEquiv (hPP : IsProjectivePlane P) (p : P) (L : DualPlane P) :
    letI := dualLiner hPP
    autCentralAxial P p L.1 ≃* autCentralAxial (DualPlane P) L (dualPencil p) := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  let toFun : autCentralAxial P p L.1 → autCentralAxial (DualPlane P) L (dualPencil p) :=
    fun ⟨F, hF⟩ => ⟨F.dualEquiv hPP, ⟨fun M => by
      by_cases hML : M = L
      · rw [hML, line_self, Set.image_singleton]
        have hFL : F '' L.1 = L.1 := by
          ext z; simp only [Set.mem_image]
          exact ⟨fun ⟨w, hw, hwz⟩ => by rwa [← hwz, hF.2 hw], fun hz => ⟨z, hz, hF.2 hz⟩⟩
        exact congrArg singleton (Subtype.ext hFL)
      · obtain ⟨q, ⟨hqM, hqL⟩, -⟩ :=
          hPP.existsUnique_inter M.2 L.2 (fun h1 => hML (Subtype.ext h1))
        rw [dualLiner_line_eq hPP hqM hqL hML]
        ext K; simp only [Set.mem_image, mem_dualPencil_iff]
        constructor
        · rintro ⟨N, hqN, rfl⟩; exact ⟨q, hqN, hF.2 hqL⟩
        · intro hqK
          refine ⟨⟨F.symm '' K.1, (F.symm.isLine_image_iff K.1).mpr K.2⟩,
            ⟨q, hqK, by conv_lhs => rw [← hF.2 hqL]; exact F.symm_apply_apply q⟩,
            Subtype.ext (F.image_symm_image K.1)⟩,
      fun M hMp => Subtype.ext (by
        obtain ⟨q, hqM, hqp⟩ := M.2.exists_ne p
        change F '' M.1 = M.1
        rw [← M.2.line_eq hqM hMp hqp]; exact hF.1 q)⟩⟩
  have hmul : ∀ A B, toFun (A * B) = toFun A * toFun B := fun A B => by
    apply Subtype.ext; apply LinerEquiv.ext; intro M; apply Subtype.ext
    change (A.1 * B.1) '' M.1 = A.1 '' (B.1 '' M.1)
    exact LinerEquiv.mul_image A.1 B.1 M.1
  have hinj : Function.Injective toFun := by
    intro A B hAB
    apply Subtype.ext; apply LinerEquiv.ext; intro x
    have h1 : ∀ M : DualPlane P, A.1 '' M.1 = B.1 '' M.1 := fun M =>
      congrArg (fun f : LinerEquiv (DualPlane P) (DualPlane P) => (f M).1)
        (congrArg Subtype.val hAB)
    obtain ⟨L₁, hL₁, hxL₁⟩ := hPP.exists_line_not_mem x
    obtain ⟨a, haL₁, b, hbL₁, hab⟩ := hL₁.exists_two_ne
    have hxa : x ≠ a := fun e => hxL₁ (e ▸ haL₁)
    have hxb : x ≠ b := fun e => hxL₁ (e ▸ hbL₁)
    let M₁ : DualPlane P := ⟨line x a, ⟨x, a, hxa, rfl⟩⟩
    let M₂ : DualPlane P := ⟨line x b, ⟨x, b, hxb, rfl⟩⟩
    have hne : M₁.1 ≠ M₂.1 := fun e => hxL₁ (by
      have hb_xa : b ∈ line x a := by change b ∈ M₁.1; rw [e]; exact refl_right x b
      rw [← hL₁.line_eq haL₁ hbL₁ hab]; exact mem_line_left_of_mem hb_xa hab)
    have hne' : A.1 '' M₁.1 ≠ A.1 '' M₂.1 := fun e => hne (Set.image_injective.mpr A.1.injective e)
    have hAx1 : A.1 x ∈ A.1 '' M₁.1 := ⟨x, refl_left x a, rfl⟩
    have hAx2 : A.1 x ∈ A.1 '' M₂.1 := ⟨x, refl_left x b, rfl⟩
    have hBx1 : B.1 x ∈ A.1 '' M₁.1 := (h1 M₁).symm ▸ ⟨x, refl_left x a, rfl⟩
    have hBx2 : B.1 x ∈ A.1 '' M₂.1 := (h1 M₂).symm ▸ ⟨x, refl_left x b, rfl⟩
    exact (hPP.existsUnique_inter ((A.1.isLine_image_iff _).mpr M₁.2)
      ((A.1.isLine_image_iff _).mpr M₂.2) hne').unique ⟨hAx1, hAx2⟩ ⟨hBx1, hBx2⟩
  have hsurj : Function.Surjective toFun := by
    let := dualLiner hPP'
    intro ⟨G, hG⟩
    let e := doubleDualEquiv hPP
    let F : LinerEquiv P P :=
      { toEquiv := (e.toEquiv.trans (G.dualEquiv hPP').toEquiv).trans e.toEquiv.symm
        map_L_iff := fun {a b c} => by
          change Liner.L (e.symm ((G.dualEquiv hPP') (e a)))
            (e.symm ((G.dualEquiv hPP') (e b))) (e.symm ((G.dualEquiv hPP') (e c))) ↔
            Liner.L a b c
          rw [e.symm.map_L_iff, (G.dualEquiv hPP').map_L_iff, e.map_L_iff] }
    have hF_img : ∀ M : DualPlane P, F '' M.1 = (G M).1 := by
      intro M
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hxM, rfl⟩
        have h1 : (G.dualEquiv hPP') (e x) = e (F x) := (e.apply_symm_apply _).symm
        have hM_in : M ∈ (e x).1 := hxM
        have hGM_in : G M ∈ ((G.dualEquiv hPP') (e x)).1 := ⟨M, hM_in, rfl⟩
        rw [h1] at hGM_in; exact hGM_in
      · intro hy
        have hGM_in : G M ∈ (e y).1 := hy
        have hM_in : M ∈ ((G.dualEquiv hPP').symm (e y)).1 := by
          obtain ⟨S, hS⟩ := (G.dualEquiv hPP').surjective (e y)
          have hS' : (G.dualEquiv hPP').symm (e y) = S := by
            rw [← hS, (G.dualEquiv hPP').symm_apply_apply]
          rw [hS']
          have h2 : G M ∈ G '' S.1 := by
            change G M ∈ ((G.dualEquiv hPP') S).1
            rw [hS]; exact hGM_in
          obtain ⟨N, hNS, hNM⟩ := h2
          exact G.injective hNM ▸ hNS
        refine ⟨F.symm y, ?_, F.apply_symm_apply y⟩
        have h1 : e (F.symm y) = (G.dualEquiv hPP').symm (e y) := e.apply_symm_apply _
        change M ∈ (e (F.symm y)).1
        rw [h1]; exact hM_in
    have hF_mem : F ∈ autCentralAxial P p L.1 := by
      refine ⟨fun x => ?_, fun x hxL => ?_⟩
      · by_cases hxp : x = p
        · rw [hxp, line_self, Set.image_singleton]
          have hFp : F p = p := by
            have h1 : (G.dualEquiv hPP') (e p) = e p := Subtype.ext (by
              ext M; simp only [e, doubleDualEquiv]
              change (∃ K ∈ dualPencil p, G K = M) ↔ M ∈ dualPencil p
              constructor
              · rintro ⟨K, hKp, rfl⟩; rwa [hG.2 hKp]
              · intro hMp; exact ⟨M, hMp, hG.2 hMp⟩)
            change e.symm ((G.dualEquiv hPP') (e p)) = p
            rw [h1, e.symm_apply_apply]
          exact congrArg singleton hFp
        · let M : DualPlane P := ⟨line x p, ⟨x, p, hxp, rfl⟩⟩
          have hMp : M ∈ dualPencil p := refl_right x p
          have := hF_img M
          rw [hG.2 hMp] at this; exact this
      · have h1 : (G.dualEquiv hPP') (e x) = e x := Subtype.ext (by
          change G '' dualPencil x = dualPencil x
          have hL_in : L ∈ dualPencil x := hxL
          obtain ⟨M, hMx, hML⟩ := (dualLiner_isLine_dualPencil hPP x).exists_ne L
          rw [← dualLiner_line_eq hPP hMx hL_in hML]
          exact hG.1 M)
        change e.symm ((G.dualEquiv hPP') (e x)) = x
        rw [h1, e.symm_apply_apply]
    refine ⟨⟨F, hF_mem⟩, Subtype.ext (LinerEquiv.ext (fun M => Subtype.ext (hF_img M)))⟩
  let φ : autCentralAxial P p L.1 →* autCentralAxial (DualPlane P) L (dualPencil p) :=
    { toFun := toFun
      map_one' := by
        apply Subtype.ext; apply LinerEquiv.ext; intro M; apply Subtype.ext
        exact LinerEquiv.one_image M.1
      map_mul' := hmul }
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

lemma natCard_autCentralAxial_dual (hPP : IsProjectivePlane P) (p : P) (L : DualPlane P) :
    letI := dualLiner hPP
    Nat.card (autCentralAxial (DualPlane P) L (dualPencil p)) =
      Nat.card (autCentralAxial P p L.1) :=
  (Nat.card_congr (autCentralAxialDualEquiv hPP p L).toEquiv).symm

end LenzGraphDefs

section FiniteCounting

variable {P : Type u} [Liner P]

/-- In a finite projective plane of order `n`, `#P = n^2 + n + 1`. -/
lemma fintype_card_points_of_order (hPP : IsProjectivePlane P) [Fintype P] {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    Fintype.card P = n ^ 2 + n + 1 := by
  have hOrd' : HasProjectiveOrder P n := ⟨hPP.isProjective, hOrd⟩
  have h1 := (mk_eq_geom_sum_of_hasProjectiveOrder hOrd' hPP.isPlaneLiner).1
  rw [Cardinal.mk_fintype] at h1
  have h2 : Fintype.card P = ∑ k ∈ Finset.range 3, n ^ k := by exact_mod_cast h1
  rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- In a finite projective plane of order `n`, `#(DualPlane P) = n^2 + n + 1`. -/
lemma fintype_card_dualPlane_of_order (hPP : IsProjectivePlane P)
    [Fintype (DualPlane P)] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    Fintype.card (DualPlane P) = n ^ 2 + n + 1 := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  have hOrd' : IsKBalancedWith (DualPlane P) 2 (n + 1 : ℕ) := by
    rw [isKBalancedWith_two_iff]
    intro S hS
    obtain ⟨p, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
    obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
    let f : M → dualPencil p := fun x =>
      ⟨⟨line p x.1, ⟨p, x.1, fun e => hpM (e ▸ x.2), rfl⟩⟩, refl_left p x.1⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun x y hxy => Subtype.ext ?_, fun K => ?_⟩
      · have hline : line p x.1 = line p y.1 := congrArg (fun z => z.1.1) hxy
        have hne : line p x.1 ≠ M := fun e => hpM (e ▸ refl_left p x.1)
        exact (hPP.existsUnique_inter ⟨p, x.1, fun e => hpM (e ▸ x.2), rfl⟩ hM hne).unique
          ⟨refl_right p x.1, x.2⟩ ⟨hline ▸ refl_right p y.1, y.2⟩
      · have hne : K.1.1 ≠ M := fun e => hpM (e ▸ K.2)
        obtain ⟨x, ⟨hxK, hxM⟩, -⟩ := hPP.existsUnique_inter K.1.2 hM hne
        exact ⟨⟨x, hxM⟩,
          Subtype.ext (Subtype.ext (K.1.2.line_eq K.2 hxK (fun e => hpM (e ▸ hxM))))⟩
    rw [← Cardinal.mk_congr (Equiv.ofBijective f hf_bij), hOrd.mk_line hM]
  exact fintype_card_points_of_order hPP' hOrd'

open Classical in
/-- In a finite projective plane of order `n`, the number of incident point-line pairs is
`(n^2 + n + 1) * (n + 1)`. -/
lemma card_incident_pairs_of_order (hPP : IsProjectivePlane P) [Fintype P]
    [Fintype (DualPlane P)] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1)).card =
      (n ^ 2 + n + 1) * (n + 1) := by
  classical
  have hLcard : ∀ L : DualPlane P, (Finset.univ.filter (fun p : P => p ∈ L.1)).card = n + 1 := by
    intro L
    have h1 := hOrd.mk_line L.2
    have h2 : #(L.1) = ((Finset.univ.filter (fun p : P => p ∈ L.1)).card : Cardinal.{u}) := by
      rw [← Cardinal.mk_coe_finset]
      exact Cardinal.mk_congr
        (Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_filter, Finset.mem_univ,
          true_and]))
    rw [h2] at h1; exact_mod_cast h1
  have hsum : (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1)).card =
      ∑ L : DualPlane P, (Finset.univ.filter (fun p : P => p ∈ L.1)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro L _
    rw [Finset.card_filter]
  rw [hsum]
  calc ∑ L : DualPlane P, (Finset.univ.filter (fun p : P => p ∈ L.1)).card
      = ∑ _L : DualPlane P, (n + 1) := Finset.sum_congr rfl (fun L _ => hLcard L)
    _ = Fintype.card (DualPlane P) * (n + 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (n ^ 2 + n + 1) * (n + 1) := by rw [fintype_card_dualPlane_of_order hPP hOrd]

open Classical in
/-- In a finite projective plane of order `n`, the number of non-incident point-line pairs is
`(n^2 + n + 1) * n^2`. -/
lemma card_nonincident_pairs_of_order (hPP : IsProjectivePlane P) [Fintype P]
    [Fintype (DualPlane P)] {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1)).card =
      (n ^ 2 + n + 1) * n ^ 2 := by
  classical
  have htot : (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1)).card +
      (Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1)).card =
      Fintype.card (P × DualPlane P) :=
    Finset.card_filter_add_card_filter_not _
  rw [Fintype.card_prod, fintype_card_points_of_order hPP hOrd,
    fintype_card_dualPlane_of_order hPP hOrd, card_incident_pairs_of_order hPP hOrd] at htot
  have hcalc : (n ^ 2 + n + 1) * (n ^ 2 + n + 1) =
      (n ^ 2 + n + 1) * (n + 1) + (n ^ 2 + n + 1) * n ^ 2 := by ring
  omega

open Classical in
/-- Formula for `|Aut_L(P)| = 1 + ∑_{x ∈ L} (|Aut_{x, L}(P)| - 1)`. -/
lemma natCard_autAxis_eq_one_add_sum (hPP : IsProjectivePlane P) [Fintype P] {L : Set P}
    (hL : IsLine L) :
    Nat.card (autAxis P hPP hL) =
      1 + ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ L),
        (Nat.card (autCentralAxial P x L) - 1) := by
  classical
  have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
    (fun A B h => LinerEquiv.ext (congrFun h))
  have : Fintype (LinerEquiv P P) := Fintype.ofFinite _
  have : Fintype (autAxis P hPP hL) := Fintype.ofFinite _
  let S : Finset (LinerEquiv P P) := Finset.univ.filter (fun A => A ∈ autAxis P hPP hL)
  have hS_card : S.card = Nat.card (autAxis P hPP hL) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun A => by simp [S]))
  let S_x : P → Finset (LinerEquiv P P) := fun x =>
    Finset.univ.filter (fun A => A ∈ autCentralAxial P x L ∧ A ≠ 1)
  have hSx_card : ∀ x : P, (S_x x).card = Nat.card (autCentralAxial P x L) - 1 := by
    intro x
    have : Fintype (autCentralAxial P x L) := Fintype.ofFinite _
    let T : Finset (LinerEquiv P P) := Finset.univ.filter (fun A => A ∈ autCentralAxial P x L)
    have hT_card : T.card = Nat.card (autCentralAxial P x L) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun A => by simp [T]))
    have hSx_eq : S_x x = T.erase 1 := by
      ext A; simp [S_x, T, and_comm]
    have h1_in : (1 : LinerEquiv P P) ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (autCentralAxial P x L).one_mem⟩
    rw [hSx_eq, Finset.card_erase_of_mem h1_in, hT_card]
  have hpw :
      ((Finset.univ.filter (fun p : P => p ∈ L) : Finset P) : Set P).PairwiseDisjoint S_x := by
    intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro A hAx hAy
    simp only [S_x, Finset.mem_filter, Finset.mem_univ, true_and] at hAx hAy
    exact hxy (hPP.centre_unique hAx.2 hAx.1.1 hAy.1.1)
  have hU_eq : S.erase 1 = (Finset.univ.filter (fun p : P => p ∈ L)).biUnion S_x := by
    ext A
    simp only [S, S_x, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, mem_autAxis_iff]
    constructor
    · rintro ⟨hA1, x, hxL, hAx⟩; exact ⟨x, hxL, hAx, hA1⟩
    · rintro ⟨x, hxL, hAx, hA1⟩; exact ⟨hA1, x, hxL, hAx⟩
  have h1_in : (1 : LinerEquiv P P) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (autAxis P hPP hL).one_mem⟩
  have hcard_erase : (S.erase 1).card =
      ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ L), (Nat.card (autCentralAxial P x L) - 1) := by
    rw [hU_eq, Finset.card_biUnion hpw]
    exact Finset.sum_congr rfl (fun x _ => hSx_card x)
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨1, h1_in⟩
  rw [Finset.card_erase_of_mem h1_in] at hcard_erase
  omega

/-- `Aut_L(P)` acts freely on `P \ L`, so `|Aut_L(P)| ∣ n^2`. -/
lemma natCard_autAxis_dvd (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {L : Set P} (hL : IsLine L) :
    Nat.card (autAxis P hPP hL) ∣ n ^ 2 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
    (fun A B h => LinerEquiv.ext (congrFun h))
  have : Fintype (autAxis P hPP hL) := Fintype.ofFinite _
  let S : Finset P := Finset.univ.filter (fun x : P => x ∉ L)
  have hS_card : S.card = n ^ 2 := by
    have hLcard : (Finset.univ.filter (fun x : P => x ∈ L)).card = n + 1 := by
      have h1 := hOrd.mk_line hL
      have h2 : #L = ((Finset.univ.filter (fun x : P => x ∈ L)).card : Cardinal.{u}) := by
        rw [← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr
          (Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_filter, Finset.mem_univ,
            true_and]))
      rw [h2] at h1; exact_mod_cast h1
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset P))
      (p := fun x : P => x ∈ L)
    rw [Finset.card_univ, fintype_card_points_of_order hPP hOrd, hLcard] at htot
    change (Finset.univ.filter (fun x : P => x ∉ L)).card = n ^ 2
    omega
  have heval_inj : ∀ x ∈ S, Function.Injective (fun A : autAxis P hPP hL => A.1 x) := by
    intro x hx A B hAB
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    dsimp only at hAB
    apply Subtype.ext
    have hmem : B.1⁻¹ * A.1 ∈ autAxis P hPP hL :=
      (autAxis P hPP hL).mul_mem ((autAxis P hPP hL).inv_mem B.2) A.2
    obtain ⟨c, hcL, hc⟩ := hmem
    have hfix : (B.1⁻¹ * A.1) x = x := by
      change B.1.symm (A.1 x) = x; rw [hAB, B.1.symm_apply_apply]
    have h1 : B.1⁻¹ * A.1 = 1 := by
      by_contra hne
      have hx_in : x ∈ insert c L :=
        (autCentralAxial_fixSet hPP hL hc hne) ▸ (show x ∈ fixSet (B.1⁻¹ * A.1) from hfix)
      rcases hx_in with rfl | hxL
      · exact hx hcL
      · exact hx hxL
    exact (eq_of_inv_mul_eq_one h1).symm
  let orb : P → Finset P := fun x => Finset.univ.image (fun A : autAxis P hPP hL => A.1 x)
  have horb_card : ∀ x ∈ S, (orb x).card = Fintype.card (autAxis P hPP hL) := fun x hx => by
    rw [Finset.card_image_of_injective _ (heval_inj x hx), Finset.card_univ]
  have horb_sub : ∀ x ∈ S, orb x ⊆ S := by
    intro x hx y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨A, rfl⟩ := hy
    obtain ⟨c, _, hc⟩ := A.2
    intro hL_mem
    exact hx (A.1.injective (hc.2 hL_mem) ▸ hL_mem)
  have horb_eq_or_disj : ∀ x y : P, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x y
    by_cases hne : (orb x ∩ orb y).Nonempty
    · left
      obtain ⟨z, hz⟩ := hne
      simp only [Finset.mem_inter, orb, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨⟨A, hAx⟩, ⟨B, hBy⟩⟩ := hz
      ext w
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨C, rfl⟩
        refine ⟨C * A⁻¹ * B, ?_⟩
        change C.1 (A.1.symm (B.1 y)) = C.1 x
        rw [hBy, ← hAx, A.1.symm_apply_apply]
      · rintro ⟨C, rfl⟩
        refine ⟨C * B⁻¹ * A, ?_⟩
        change C.1 (B.1.symm (A.1 x)) = C.1 y
        rw [hAx, ← hBy, B.1.symm_apply_apply]
    · right
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hS_eq : (S.image orb).biUnion id = S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, exists_exists_and_eq_and]
    exact ⟨fun ⟨y, hyS, hxy⟩ => horb_sub y hyS hxy,
      fun hxS => ⟨x, hxS, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩⟩
  have hpw : ((S.image orb : Finset (Finset P)) : Set (Finset P)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
    obtain ⟨x, _, rfl⟩ := hO₁
    obtain ⟨y, _, rfl⟩ := hO₂
    exact (horb_eq_or_disj x y).resolve_left hne
  have hsum : S.card = (S.image orb).card * Fintype.card (autAxis P hPP hL) := by
    calc S.card
        = ((S.image orb).biUnion id).card := by rw [hS_eq]
      _ = ∑ O ∈ S.image orb, O.card := Finset.card_biUnion hpw
      _ = ∑ _O ∈ S.image orb, Fintype.card (autAxis P hPP hL) :=
          Finset.sum_congr rfl (fun O hO => by
            obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hO; exact horb_card x hxS)
      _ = (S.image orb).card * Fintype.card (autAxis P hPP hL) := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, ← hS_card, hsum]
  exact dvd_mul_left _ _

end FiniteCounting

section GleasonClaims

variable {P : Type u} [Liner P]

/-- Claim 34.10.13: If `LG(P)` is point-wide and a prime `p` divides `|Aut_{x, L}(P)|` for all
`(x, L) ∈ V_P`, then `Aut(P, L)` acts transitively on every line `L`. -/
lemma exists_aut_fix_line_map_point (hPP : IsProjectivePlane P) [Finite P]
    (hPW : IsLenzGraphPointWide P) {p : ℕ} (hp : Nat.Prime p)
    (hdvd : ∀ x ∈ lenzGraphVertices P, p ∣ Nat.card (autCentralAxial P x.1 x.2.1))
    {L : Set P} (hL : IsLine L) {x y : P} (hxL : x ∈ L) (hyL : y ∈ L) :
    ∃ A : LinerEquiv P P, A '' L = L ∧ A x = y := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
    (fun A B h => LinerEquiv.ext (congrFun h))
  have : Fintype (LinerEquiv P P) := Fintype.ofFinite _
  let O : Finset P :=
    Finset.univ.filter (fun z : P => ∃ A : LinerEquiv P P, A '' L = L ∧ A x = z)
  by_contra hnot
  have hyO : y ∉ O := fun h => hnot (Finset.mem_filter.mp h).2
  have hxO : x ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, LinerEquiv.one_image L, rfl⟩
  have hO_sub : ∀ z ∈ O, z ∈ L := by
    intro z hz
    obtain ⟨A, hAL, rfl⟩ := (Finset.mem_filter.mp hz).2
    exact hAL ▸ ⟨x, hxL, rfl⟩
  have hex_el : ∀ z ∈ L, ∃ α : LinerEquiv P P,
      α '' L = L ∧ orderOf α = p ∧ ∀ w ∈ L, α w = w ↔ w = z := by
    intro z hzL
    obtain ⟨L₁, L₂, hne, h1, h2⟩ := hPW z
    have hex_M : ∃ M : DualPlane P, M.1 ≠ L ∧ (z, M) ∈ lenzGraphVertices P := by
      by_cases h1L : L₁.1 = L
      · exact ⟨L₂, fun e => hne (Subtype.ext (h1L.trans e.symm)), h2⟩
      · exact ⟨L₁, h1L, h1⟩
    obtain ⟨M, hML, hzM⟩ := hex_M
    have : Fact p.Prime := ⟨hp⟩
    have : Fintype (autCentralAxial P z M.1) := Fintype.ofFinite _
    have hpdvd : p ∣ Fintype.card (autCentralAxial P z M.1) := by
      rw [← Nat.card_eq_fintype_card]; exact hdvd (z, M) hzM
    obtain ⟨⟨α, hα⟩, hord⟩ := exists_prime_orderOf_dvd_card p hpdvd
    have hord' : orderOf α = p := by rwa [Subgroup.orderOf_mk] at hord
    have hα_ne : α ≠ 1 := fun e => hp.ne_one (by rw [← hord', e, orderOf_one])
    refine ⟨α, ?_, hord', fun w hwL => ?_⟩
    · obtain ⟨u, huL, huz⟩ := hL.exists_ne z
      rw [← hL.line_eq huL hzL huz]; exact hα.1 u
    · constructor
      · intro hαw
        have hw_in : w ∈ insert z M.1 :=
          (autCentralAxial_fixSet hPP M.2 hα hα_ne) ▸ (show w ∈ fixSet α from hαw)
        rcases hw_in with rfl | hwM
        · rfl
        · exact (hPP.existsUnique_inter hL M.2 hML.symm).unique ⟨hwL, hwM⟩ ⟨hzL, hzM.1⟩
      · rintro rfl; exact hα.1.apply_self
  have hdvd_card : ∀ (S : Finset P) (α : LinerEquiv P P),
      α '' L = L → orderOf α = p → (∀ z ∈ S, α z ∈ S) → (∀ z ∈ S, α z ≠ z) → p ∣ S.card := by
    intro S α _ hord hS_closed hS_free
    let orb : P → Finset P := fun z => Finset.univ.image (fun i : Fin p => (α ^ i.1) z)
    have horb_card : ∀ z ∈ S, (orb z).card = p := by
      intro z hz
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        dsimp only at hij
        by_contra hne
        have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt.mp (fun e => hne (Fin.ext e))
        have hpow_fix : ∃ k : ℕ, 0 < k ∧ k < p ∧ (α ^ k) z = z := by
          rcases hlt with h | h
          · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
            have h1 : (α ^ i.1) ((α ^ (j.1 - i.1)) z) = (α ^ i.1) z := by
              rw [← LinerEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt h)]
              exact hij.symm
            exact (α ^ i.1).injective h1
          · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
            have h1 : (α ^ j.1) ((α ^ (i.1 - j.1)) z) = (α ^ j.1) z := by
              rw [← LinerEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt h)]; exact hij
            exact (α ^ j.1).injective h1
        obtain ⟨k, hk0, hkp, hkz⟩ := hpow_fix
        have hcop : Nat.Coprime k p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkp)).symm
        have hfix_pow : ∀ n : ℕ, ((α ^ k) ^ n) z = z := by
          intro n; induction n with
          | zero => simp
          | succ n ih => rw [pow_succ', LinerEquiv.mul_apply, ih, hkz]
        have hfix_zpow : ∀ r : ℤ, ((α ^ k) ^ r) z = z := by
          intro r
          cases r with
          | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hfix_pow n
          | negSucc n =>
            rw [zpow_negSucc]
            have h1 := hfix_pow (n + 1)
            conv_lhs => rw [← h1]
            rw [← LinerEquiv.mul_apply, inv_mul_cancel, LinerEquiv.one_apply]
        have hbez : (1 : ℤ) = (k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p := by
          have := Nat.gcd_eq_gcd_ab k p
          rwa [hcop.gcd_eq_one, Nat.cast_one] at this
        have hαz : α z = z := by
          have h1 : α = (α ^ k) ^ (Nat.gcdA k p) * (α ^ p) ^ (Nat.gcdB k p) := by
            calc α = α ^ (1 : ℤ) := (zpow_one α).symm
              _ = α ^ ((k : ℤ) * Nat.gcdA k p + (p : ℤ) * Nat.gcdB k p) := by rw [← hbez]
              _ = α ^ ((k : ℤ) * Nat.gcdA k p) * α ^ ((p : ℤ) * Nat.gcdB k p) := zpow_add _ _ _
              _ = (α ^ (k : ℤ)) ^ (Nat.gcdA k p) * (α ^ (p : ℤ)) ^ (Nat.gcdB k p) := by
                    rw [zpow_mul, zpow_mul]
              _ = (α ^ k) ^ (Nat.gcdA k p) * (α ^ p) ^ (Nat.gcdB k p) := by
                    rw [zpow_natCast, zpow_natCast]
          have hpow_p : α ^ p = 1 := hord ▸ pow_orderOf_eq_one α
          rw [h1, hpow_p, one_zpow, mul_one]
          exact hfix_zpow (Nat.gcdA k p)
        exact hS_free z hz hαz
    have horb_sub : ∀ z ∈ S, orb z ⊆ S := by
      intro z hz w hw
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      induction i.1 with
      | zero => simpa using hz
      | succ k ih => rw [pow_succ', LinerEquiv.mul_apply]; exact hS_closed _ ih
    have horb_eq_or_disj : ∀ z w : P, orb z = orb w ∨ Disjoint (orb z) (orb w) := by
      intro z w
      by_cases hne : (orb z ∩ orb w).Nonempty
      · left
        obtain ⟨u, hu⟩ := hne
        simp only [Finset.mem_inter, orb, Finset.mem_image, Finset.mem_univ, true_and] at hu
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hu
        have hpow_mod : ∀ n : ℕ, α ^ (n % p) = α ^ n := fun n => hord ▸ pow_mod_orderOf α n
        ext v; simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨⟨(r.1 + p - i.1 + j.1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
          have h1 : (α ^ i.1) ((α ^ ((r.1 + p - i.1 + j.1) % p)) w) =
              (α ^ i.1) ((α ^ r.1) z) := by
            rw [← LinerEquiv.mul_apply, ← pow_add, ← hpow_mod]
            have hmod : (i.1 + (r.1 + p - i.1 + j.1) % p) % p = (r.1 + j.1) % p := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : i.1 + (r.1 + p - i.1 + j.1) = r.1 + j.1 + p := by omega
              rw [this, Nat.add_mod_right]
            rw [hmod, hpow_mod, pow_add, LinerEquiv.mul_apply, hj, ← hi,
              ← LinerEquiv.mul_apply, ← pow_add, add_comm, pow_add, LinerEquiv.mul_apply]
          exact (α ^ i.1).injective h1
        · rintro ⟨r, rfl⟩
          refine ⟨⟨(r.1 + p - j.1 + i.1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
          have h1 : (α ^ j.1) ((α ^ ((r.1 + p - j.1 + i.1) % p)) z) =
              (α ^ j.1) ((α ^ r.1) w) := by
            rw [← LinerEquiv.mul_apply, ← pow_add, ← hpow_mod]
            have hmod : (j.1 + (r.1 + p - j.1 + i.1) % p) % p = (r.1 + i.1) % p := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : j.1 + (r.1 + p - j.1 + i.1) = r.1 + i.1 + p := by omega
              rw [this, Nat.add_mod_right]
            rw [hmod, hpow_mod, pow_add, LinerEquiv.mul_apply, hi, ← hj,
              ← LinerEquiv.mul_apply, ← pow_add, add_comm, pow_add, LinerEquiv.mul_apply]
          exact (α ^ j.1).injective h1
      · right
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hS_eq : (S.image orb).biUnion id = S := by
      ext z; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, exists_exists_and_eq_and]
      exact ⟨fun ⟨w, hw, hzw⟩ => horb_sub w hw hzw,
        fun hz => ⟨z, hz, Finset.mem_image.mpr ⟨⟨0, hp.pos⟩, Finset.mem_univ _, by simp⟩⟩⟩
    have hpw : ((S.image orb : Finset (Finset P)) : Set (Finset P)).PairwiseDisjoint id := by
      intro O₁ hO₁ O₂ hO₂ hne
      simp only [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
      obtain ⟨z, _, rfl⟩ := hO₁; obtain ⟨w, _, rfl⟩ := hO₂
      exact (horb_eq_or_disj z w).resolve_left hne
    have hsum : S.card = (S.image orb).card * p := by
      calc S.card
          = ((S.image orb).biUnion id).card := by rw [hS_eq]
        _ = ∑ U ∈ S.image orb, U.card := Finset.card_biUnion hpw
        _ = ∑ _U ∈ S.image orb, p := Finset.sum_congr rfl (fun U hU => by
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hU; exact horb_card z hz)
        _ = (S.image orb).card * p := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum]; exact dvd_mul_left _ _
  obtain ⟨α, hαL, hα_ord, hα_fix⟩ := hex_el x hxL
  obtain ⟨β, hβL, hβ_ord, hβ_fix⟩ := hex_el y hyL
  have h1 : p ∣ (O.erase x).card := by
    apply hdvd_card (O.erase x) α hαL hα_ord
    · intro z hz
      rw [Finset.mem_erase] at hz ⊢
      refine ⟨fun e => hz.1 (α.injective (e.trans ((hα_fix x hxL).mpr rfl).symm)), ?_⟩
      obtain ⟨A, hAL, rfl⟩ := (Finset.mem_filter.mp hz.2).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, α * A, by rw [LinerEquiv.mul_image, hAL, hαL], rfl⟩
    · intro z hz hαz
      rw [Finset.mem_erase] at hz
      exact hz.1 ((hα_fix z (hO_sub z hz.2)).mp hαz)
  have h2 : p ∣ O.card := by
    apply hdvd_card O β hβL hβ_ord
    · intro z hz
      obtain ⟨A, hAL, rfl⟩ := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, β * A, by rw [LinerEquiv.mul_image, hAL, hβL], rfl⟩
    · intro z hz hβz
      have hzy : z = y := (hβ_fix z (hO_sub z hz)).mp hβz
      exact hyO (hzy ▸ hz)
  rw [Finset.card_erase_of_mem hxO] at h1
  have hpos : 0 < O.card := Finset.card_pos.mpr ⟨x, hxO⟩
  have h3 : p ∣ 1 := by
    have hsub : p ∣ O.card - (O.card - 1) := Nat.dvd_sub h2 h1
    rwa [Nat.sub_sub_self hpos] at hsub
  exact hp.not_dvd_one h3

/-- Claim 34.10.14: Under the hypotheses of Claim 34.10.13, `|Aut_{x, L}(P)| = |Aut_{y, L}(P)|`
for all `x, y ∈ L`. -/
lemma natCard_autCentralAxial_eq_of_mem_line (hPP : IsProjectivePlane P) [Finite P]
    (hPW : IsLenzGraphPointWide P) {p : ℕ} (hp : Nat.Prime p)
    (hdvd : ∀ x ∈ lenzGraphVertices P, p ∣ Nat.card (autCentralAxial P x.1 x.2.1))
    {L : Set P} (hL : IsLine L) {x y : P} (hxL : x ∈ L) (hyL : y ∈ L) :
    Nat.card (autCentralAxial P x L) = Nat.card (autCentralAxial P y L) := by
  obtain ⟨A, hAL, hAx⟩ := exists_aut_fix_line_map_point hPP hPW hp hdvd hL hxL hyL
  let e : autCentralAxial P x L ≃ autCentralAxial P y L :=
    { toFun := fun ⟨F, hF⟩ => ⟨A * F * A⁻¹, ⟨fun z => by
        rw [LinerEquiv.mul_image, LinerEquiv.mul_image, LinerEquiv.inv_eq_symm,
          A.symm.image_line, ← hAx, A.symm_apply_apply, hF.1 (A.symm z),
          A.image_line, A.apply_symm_apply, hAx],
        fun z hz => by
          change A (F (A.symm z)) = z
          have hz' : A.symm z ∈ L := by
            obtain ⟨w, hwL, hwz⟩ := hAL.symm ▸ hz
            exact (A.injective (hwz.trans (A.apply_symm_apply z).symm)) ▸ hwL
          rw [hF.2 hz', A.apply_symm_apply]⟩⟩
      invFun := fun ⟨G, hG⟩ => ⟨A⁻¹ * G * A, ⟨fun z => by
        rw [LinerEquiv.mul_image, LinerEquiv.mul_image, LinerEquiv.inv_eq_symm,
          A.image_line, hAx, hG.1 (A z), A.symm.image_line,
          A.symm_apply_apply, ← hAx, A.symm_apply_apply],
        fun z hz => by
          change A.symm (G (A z)) = z
          have hz' : A z ∈ L := hAL ▸ ⟨z, hz, rfl⟩
          rw [hG.2 hz', A.symm_apply_apply]⟩⟩
      left_inv := fun ⟨F, _⟩ => Subtype.ext (by group)
      right_inv := fun ⟨G, _⟩ => Subtype.ext (by group) }
  exact Nat.card_congr e

end GleasonClaims

section GleasonTheorem

variable {P : Type u} [Liner P]

private lemma isPrimePow_of_forall_prime_dvd_eq {m p : ℕ} (hm : 1 < m) (hp : Nat.Prime p)
    (hall : ∀ q : ℕ, Nat.Prime q → q ∣ m → q = p) : IsPrimePow m := by
  have hex : ∀ n : ℕ, 0 < n → (∀ q : ℕ, Nat.Prime q → q ∣ n → q = p) → ∃ k : ℕ, p ^ k = n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn hq_eq
      by_cases hn1 : n = 1
      · exact ⟨0, by rw [pow_zero, hn1]⟩
      · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
        have hqp : q = p := hq_eq q hq hqn
        subst hqp
        obtain ⟨r, hr⟩ := hqn
        have hr_pos : 0 < r := by
          by_contra h0; push Not at h0
          have hr0 : r = 0 := by omega
          rw [hr0, mul_zero] at hr; omega
        have hr_lt : r < n := by
          rw [hr]; exact lt_mul_of_one_lt_left hr_pos hp.one_lt
        obtain ⟨k, hk⟩ := ih r hr_lt hr_pos (fun q' hq' hq'r =>
          hq_eq q' hq' (dvd_trans hq'r ⟨q, by rw [hr, mul_comm]⟩))
        exact ⟨k + 1, by rw [pow_succ', hk, ← hr]⟩
  obtain ⟨k, hk⟩ := hex m (by omega) hall
  have hk0 : 0 < k := by
    by_contra h0; push Not at h0
    have hk0' : k = 0 := by omega
    rw [hk0', pow_zero] at hk; omega
  exact ⟨p, k, hp.prime, hk0, hk⟩

open Classical in
/-- Theorem 34.10.12 (Gleason, 1956): Equivalent characterizations of finite Pappian / Desarguesian
projective planes of order `n ≥ 3`. -/
theorem gleason_centralMatrix_tfae (hPP : IsProjectivePlane P) [Fintype P]
    [Fintype (DualPlane P)] {n : ℕ}
    (hn : 3 ≤ n) (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    List.TFAE
      [ IsPappian P
      , IsDesarguesian P
      , centralSpectrumNat P = {n, n - 1}
      , centralLevelNat P (n - 1) = {x : P × DualPlane P | x.1 ∉ x.2.1}
      , (Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P (n - 1))).card =
          (n ^ 2 + n + 1) * n ^ 2
      , centralLevelNat P n = {x : P × DualPlane P | x.1 ∈ x.2.1}
      , (Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P n)).card =
          (n ^ 2 + n + 1) * (n + 1)
      , ∀ L : Set P, IsLine L → IsTranslationLine P L
      , ∀ (L : DualPlane P) (x : P), x ∈ L.1 → 1 < Nat.card (autCentralAxial P x L.1)
      , IsLenzGraphWide P ∧ IsLenzGraphConnected P
      , IsLenzGraphWide P ∧ ∃ p : ℕ, Nat.Prime p ∧
          ∀ x ∈ lenzGraphVertices P, p ∣ Nat.card (autCentralAxial P x.1 x.2.1)
      , IsLenzGraphWide P ∧ IsPrimePow n ] := by
  classical
  have h4 : IsLong P 4 := fun S hS => by
    rw [hOrd.mk_line hS]; exact_mod_cast (by omega : 4 ≤ n + 1)
  have hDes_iff_Pap : IsPappian P ↔ IsDesarguesian P := by
    refine ⟨fun hPap => ?_, fun hDes =>
      isPappian_of_finite_isDesarguesian_isProaffine_isRegular hDes
        (isProaffine_of_isProjective hPP.isProjective)
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPP.isProjective))⟩
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨H, hH_line, -⟩ := hPP.exists_line_not_mem p₀
    have hH_hyp : IsHyperplane H Set.univ := (hPP.isHyperplane_iff_isLine H).mpr hH_line
    have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective hH_hyp
    have hPapH : IsPappian (Set.univ \ H : Set P) :=
      isPappian_sdiff_of_isProjective hPP.isProjective hPap (isFlat_of_isLine hH_line)
    have hDesH : IsDesarguesian (Set.univ \ H : Set P) :=
      isDesarguesian_of_isAffine_hasAffinePappus hAffReg.1 (hasAffinePappus_of_isPappian hPapH)
    have : Nonempty P := ⟨p₀⟩
    exact ((isDesarguesian_projective_threeLong_tfae hPP.isProjective hPP.isLong_three).out 4 1).mp
      (Exists.intro H (And.intro hH_hyp hDesH))
  tfae_have 1 ↔ 2 := hDes_iff_Pap
  tfae_have 1 ↔ 3 := isPappian_iff_centralSpectrumNat_eq hPP hOrd
  tfae_have 3 → 4 := by
    intro hspec
    ext ⟨p, L⟩
    simp only [mem_centralLevelNat_iff, Set.mem_ofPred_eq]
    have hk_mem : Nat.card (autCentralAxial P p L.1) ∈ ({n, n - 1} : Set ℕ) := by
      rw [← hspec]; exact mem_centralSpectrumNat_iff.mpr ⟨p, L, rfl⟩
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
    constructor
    · intro hk hpL
      rw [ite_eq_left hpL, hk] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by by_contra hlt; push Not at hlt; interval_cases q <;> omega
      have hge : (n - 1) * 2 ≤ (n - 1) * q := Nat.mul_le_mul_left _ hq2
      omega
    · intro hpL
      rcases hk_mem with hk | hk
      · rw [ite_eq_right hpL, hk] at hdvd
        have hle : n ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
        omega
      · exact hk
  tfae_have 4 ↔ 5 := by
    have hsub : Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P (n - 1)) ⊆
        Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1) := by
      intro ⟨p, L⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_centralLevelNat_iff] at hx ⊢
      intro hpL
      have hdvd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
      rw [ite_eq_left hpL, hx] at hdvd
      obtain ⟨q, hq⟩ := hdvd
      have hq2 : 2 ≤ q := by by_contra hlt; push Not at hlt; interval_cases q <;> omega
      have hge : (n - 1) * 2 ≤ (n - 1) * q := Nat.mul_le_mul_left _ hq2
      omega
    constructor
    · intro h4'
      have heq : Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P (n - 1)) =
          Finset.univ.filter (fun x : P × DualPlane P => x.1 ∉ x.2.1) := by
        ext x; simp [h4']
      rw [heq]; exact card_nonincident_pairs_of_order hPP hOrd
    · intro hcard
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_nonincident_pairs_of_order hPP hOrd, hcard])
      ext x
      have := Finset.ext_iff.mp heq x
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using this
  tfae_have 4 → 6 := by
    intro h4'
    ext ⟨p, L⟩
    simp only [mem_centralLevelNat_iff, Set.mem_ofPred_eq]
    constructor
    · intro hk
      by_contra hpL
      have h1 : (p, L) ∈ centralLevelNat P (n - 1) := by rw [h4']; exact hpL
      rw [mem_centralLevelNat_iff, hk] at h1; omega
    · intro hpL
      have htr := isPointLineTransitive_iff_card_autCentralAxial hPP hOrd (p := p) L.2
      rw [ite_eq_left hpL] at htr
      rw [← htr]
      obtain ⟨a, haL⟩ := hPP.exists_not_mem_line L.2
      have hap : a ≠ p := fun e => haL (e ▸ hpL)
      obtain ⟨b, hb_ap, hba, hbp⟩ := hPP.isLong_three.exists_third_point hap
      have hbL : b ∉ L.1 := fun h => hbp ((hPP.existsUnique_inter ⟨a, p, hap, rfl⟩ L.2
        (fun e => haL (e ▸ refl_left a p))).unique ⟨hb_ap, h⟩ ⟨refl_right a p, hpL⟩)
      have ha_tr : IsPointLineTransitive P a L.1 := by
        rw [isPointLineTransitive_iff_card_autCentralAxial hPP hOrd L.2, ite_eq_right haL]
        exact show (a, L) ∈ centralLevelNat P (n - 1) by rw [h4']; exact haL
      have hb_tr : IsPointLineTransitive P b L.1 := by
        rw [isPointLineTransitive_iff_card_autCentralAxial hPP hOrd L.2, ite_eq_right hbL]
        exact show (b, L) ∈ centralLevelNat P (n - 1) by rw [h4']; exact hbL
      exact ha_tr.of_mem_line hPP L.2 hb_tr (mem_line_right_of_mem hb_ap hba.symm)
  tfae_have 6 ↔ 7 := by
    have hsub : Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P n) ⊆
        Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1) := by
      intro ⟨p, L⟩ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_centralLevelNat_iff] at hx ⊢
      by_contra hpL
      have hdvd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
      rw [ite_eq_right hpL, hx] at hdvd
      have hle : n ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
      omega
    constructor
    · intro h6'
      have heq : Finset.univ.filter (fun x : P × DualPlane P => x ∈ centralLevelNat P n) =
          Finset.univ.filter (fun x : P × DualPlane P => x.1 ∈ x.2.1) := by
        ext x; simp [h6']
      rw [heq]; exact card_incident_pairs_of_order hPP hOrd
    · intro hcard
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [card_incident_pairs_of_order hPP hOrd, hcard])
      ext x
      have := Finset.ext_iff.mp heq x
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using this
  tfae_have 6 → 8 := by
    intro h6 L hL
    rw [isTranslationLine_iff_isLineLineTransitive hPP hL]
    intro p hp
    rw [isPointLineTransitive_iff_card_autCentralAxial hPP hOrd hL, ite_eq_left hp]
    exact show (p, ⟨L, hL⟩) ∈ centralLevelNat P n by rw [h6]; exact hp
  tfae_have 8 → 9 := by
    intro hAll L x hx
    have htr := (isTranslationLine_iff_isLineLineTransitive hPP L.2).mp (hAll L.1 L.2) x hx
    rw [(isPointLineTransitive_iff_card_autCentralAxial hPP hOrd L.2).mp htr, ite_eq_left hx]
    omega
  tfae_have 9 → 10 := by
    intro hall
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro L
      obtain ⟨p, hp, q, hq, hpq⟩ := L.2.exists_two_ne
      exact ⟨p, q, hpq, ⟨hp, hall L p hp⟩, ⟨hq, hall L q hq⟩⟩
    · intro p
      obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
      obtain ⟨a, haM, b, hbM, hab⟩ := hM.exists_two_ne
      have hpa : p ≠ a := fun e => hpM (e ▸ haM)
      have hpb : p ≠ b := fun e => hpM (e ▸ hbM)
      let L₁ : DualPlane P := ⟨line p a, ⟨p, a, hpa, rfl⟩⟩
      let L₂ : DualPlane P := ⟨line p b, ⟨p, b, hpb, rfl⟩⟩
      have hne : L₁ ≠ L₂ := fun e => hpM (by
        have hb_pa : b ∈ line p a := by change b ∈ L₁.1; rw [e]; exact refl_right p b
        rw [← hM.line_eq haM hbM hab]; exact mem_line_left_of_mem hb_pa hab)
      exact ⟨L₁, L₂, hne, ⟨refl_left p a, hall L₁ p (refl_left p a)⟩,
        ⟨refl_left p b, hall L₂ p (refl_left p b)⟩⟩
    · intro ⟨p, L⟩ h1 ⟨q, Λ⟩ h2
      by_cases hEq : (p, L) = (q, Λ)
      · rw [hEq]
      by_cases hLΛ : L = Λ
      · exact Relation.ReflTransGen.single ⟨h1, h2, hEq, Or.inr hLΛ⟩
      · obtain ⟨o, ⟨hoL, hoΛ⟩, -⟩ :=
          hPP.existsUnique_inter L.2 Λ.2 (fun e => hLΛ (Subtype.ext e))
        have hoL_v : (o, L) ∈ lenzGraphVertices P := ⟨hoL, hall L o hoL⟩
        have hoΛ_v : (o, Λ) ∈ lenzGraphVertices P := ⟨hoΛ, hall Λ o hoΛ⟩
        let R := fun u v => u ∈ lenzGraphVertices P ∧ v ∈ lenzGraphVertices P ∧ lenzGraphAdj u v
        have step1 : Relation.ReflTransGen R (p, L) (o, L) := by
          by_cases hpo : p = o
          · rw [hpo]
          · exact Relation.ReflTransGen.single ⟨h1, hoL_v, fun e => hpo (congrArg Prod.fst e),
              Or.inr rfl⟩
        have step2 : Relation.ReflTransGen R (o, L) (o, Λ) :=
          Relation.ReflTransGen.single ⟨hoL_v, hoΛ_v, fun e => hLΛ (congrArg Prod.snd e),
            Or.inl rfl⟩
        have step3 : Relation.ReflTransGen R (o, Λ) (q, Λ) := by
          by_cases hoq : o = q
          · rw [hoq]
          · exact Relation.ReflTransGen.single ⟨hoΛ_v, h2, fun e => hoq (congrArg Prod.fst e),
              Or.inr rfl⟩
        exact (step1.trans step2).trans step3
  have hex_prime_line : IsLenzGraphLineWide P → ∀ L : DualPlane P,
      ∃ p : ℕ, Nat.Prime p ∧ ∀ A ∈ autAxis P hPP L.2, A ^ p = 1 := by
    intro hLW L
    obtain ⟨h, q, hhq, ⟨hhL, hh_gt⟩, ⟨hqL, hq_gt⟩⟩ := hLW L
    obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hhq.symm
    have hinf : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hhL hqL hhq
    have hAP := B.affPlane_isAffinePlane hPP h4
    let X := B.affPlane hPP
    have hPA : IsProaffine X := isProaffine_of_isAffine hAP.isAffine
    have hReg : IsRegular X := hAP.isRegular
    have hA1_ex : ∃ A₁ ∈ autCentralAxial P h L.1, A₁ ≠ 1 := by
      by_contra hall; push Not at hall
      have : Unique (autCentralAxial P h L.1) := ⟨⟨1⟩, fun a => Subtype.ext (hall a.1 a.2)⟩
      have h1 : Nat.card (autCentralAxial P h L.1) = 1 := Nat.card_unique
      dsimp only at hh_gt; omega
    have hA2_ex : ∃ A₂ ∈ autCentralAxial P q L.1, A₂ ≠ 1 := by
      by_contra hall; push Not at hall
      have : Unique (autCentralAxial P q L.1) := ⟨⟨1⟩, fun a => Subtype.ext (hall a.1 a.2)⟩
      have h1 : Nat.card (autCentralAxial P q L.1) = 1 := Nat.card_unique
      dsimp only at hq_gt; omega
    obtain ⟨A₁, hA₁, hA₁_ne⟩ := hA1_ex
    obtain ⟨A₂, hA₂, hA₂_ne⟩ := hA2_ex
    let o' : X := ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP⟩
    have haff1 : A₁ '' X = X := B.image_affPlane_of_image_infLine hPP
      (B.image_infLine_of_fix hPP (hinf.symm ▸ hA₁.2))
    have haff2 : A₂ '' X = X := B.image_affPlane_of_image_infLine hPP
      (B.image_infLine_of_fix hPP (hinf.symm ▸ hA₂.2))
    let T₁ : LinerEquiv X X := A₁.restrictSets haff1
    let T₂ : LinerEquiv X X := A₂.restrictSets haff2
    have hT₁ : IsTranslation T₁ :=
      B.restrict_aut_infLine_isTranslation hPP h4 (hinf.symm ▸ hhL) (hinf.symm ▸ hA₁)
    have hT₂ : IsTranslation T₂ :=
      B.restrict_aut_infLine_isTranslation hPP h4 (hinf.symm ▸ hqL) (hinf.symm ▸ hA₂)
    have hT₁_ne : T₁ ≠ 1 := by
      intro h1
      have hfix : B.o ∈ fixSet A₁ := congrArg (fun f : LinerEquiv X X => (f o').1) h1
      have hm : B.o ∈ insert h L.1 := (autCentralAxial_fixSet hPP L.2 hA₁ hA₁_ne) ▸ hfix
      rcases hm with e | e
      · exact B.o_not_mem_infLine hPP (hinf.symm ▸ e ▸ hhL)
      · exact B.o_not_mem_infLine hPP (hinf.symm ▸ e)
    have hT₂_ne : T₂ ≠ 1 := by
      intro h1
      have hfix : B.o ∈ fixSet A₂ := congrArg (fun f : LinerEquiv X X => (f o').1) h1
      have hm : B.o ∈ insert q L.1 := (autCentralAxial_fixSet hPP L.2 hA₂ hA₂_ne) ▸ hfix
      rcases hm with e | e
      · exact B.o_not_mem_infLine hPP (hinf.symm ▸ e ▸ hqL)
      · exact B.o_not_mem_infLine hPP (hinf.symm ▸ e)
    have hrk_orb : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o' = x} ≠ 2 := by
      intro hrk2
      let orbSet : Set X := {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o' = x}
      have hne1 : o' ≠ T₁ o' := (hT₁.apply_ne_self hT₁_ne o').symm
      have hsub : line o' (T₁ o') ⊆ flatHull orbSet :=
        isFlat_flatHull orbSet _ (subset_flatHull _ ⟨1, isTranslation_one, rfl⟩) _
          (subset_flatHull _ ⟨T₁, hT₁, rfl⟩)
      have hrk_line : rank (line o' (T₁ o')) = 2 :=
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o', T₁ o', hne1, rfl⟩).2
      have hline_eq : line o' (T₁ o') = flatHull orbSet :=
        hAP.isKRanked_three _ _ (isFlat_line o' (T₁ o')) (isFlat_flatHull orbSet) hsub
          (by rw [rank_flatHull, hrk2, hrk_line])
          (by rw [hrk_line]; exact by simp) (by rw [hrk_line]; norm_num)
      have h2_line : T₂ o' ∈ line o' (T₁ o') := hline_eq.symm ▸ subset_flatHull _ ⟨T₂, hT₂, rfl⟩
      have hA1o : A₁ B.o ∈ line B.o h := by
        have : A₁ B.o ∈ A₁ '' line B.o h := ⟨B.o, refl_left B.o h, rfl⟩
        rwa [hA₁.1 B.o] at this
      have hA2o : A₂ B.o ∈ line B.o q := by
        have : A₂ B.o ∈ A₂ '' line B.o q := ⟨B.o, refl_left B.o q, rfl⟩
        rwa [hA₂.1 B.o] at this
      have hA1_ne : B.o ≠ A₁ B.o := fun e => hne1 (Subtype.ext e)
      have hA2_ne : B.o ≠ A₂ B.o := fun e => hT₂.apply_ne_self hT₂_ne o' (Subtype.ext e.symm)
      have hline1 : line B.o (A₁ B.o) = line B.o h := line_eq_of_mem (refl_left B.o h) hA1o hA1_ne
      have hA2_oh : A₂ B.o ∈ line B.o h := hline1 ▸ h2_line
      have hne_oh_oq : line B.o h ≠ line B.o q := fun e => hhq ((hPP.existsUnique_inter
        ⟨B.o, h, fun e1 => B.o_not_mem_infLine hPP (hinf.symm ▸ e1 ▸ hhL), rfl⟩ L.2
        (fun e1 => B.o_not_mem_infLine hPP (hinf.symm ▸ e1 ▸ refl_left B.o h))).unique
        ⟨refl_right B.o h, hhL⟩ ⟨e ▸ refl_right B.o q, hqL⟩)
      exact hA2_ne ((hPP.existsUnique_inter
        ⟨B.o, h, fun e1 => B.o_not_mem_infLine hPP (hinf.symm ▸ e1 ▸ hhL), rfl⟩
        ⟨B.o, q, fun e1 => B.o_not_mem_infLine hPP (hinf.symm ▸ e1 ▸ hqL), rfl⟩ hne_oh_oq).unique
        ⟨refl_left B.o h, refl_left B.o q⟩ ⟨hA2_oh, hA2o⟩)
    have : Finite (LinerEquiv X X) := Finite.of_injective (fun A : LinerEquiv X X => (A : X → X))
      (fun A B h => LinerEquiv.ext (congrFun h))
    have htor : ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ ∃ k : ℕ, 0 < k ∧ T ^ k = 1 :=
      ⟨T₁, hT₁, hT₁_ne, orderOf T₁, orderOf_pos T₁, pow_orderOf_eq_one T₁⟩
    obtain ⟨p, hp, hpow⟩ := traSubgroup_elementary hPA hReg hrk_orb htor
    refine ⟨p, hp, fun A hA => ?_⟩
    obtain ⟨x, hxL, hAx⟩ := hA
    have haff : A '' X = X := B.image_affPlane_of_image_infLine hPP
      (B.image_infLine_of_fix hPP (hinf.symm ▸ hAx.2))
    have hT : IsTranslation (A.restrictSets haff) :=
      B.restrict_aut_infLine_isTranslation hPP h4 (hinf.symm ▸ hxL) (hinf.symm ▸ hAx)
    have hTp : (A.restrictSets haff) ^ p = 1 := hpow _ hT
    have hPC := B.isProjectiveCompletion_affPlane hPP
    have h3 := B.affPlane_isLong_three hPP h4
    exact (existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 (1 : LinerEquiv X X)).unique
      (fun z => by
        have h1 : ∀ k : ℕ, (A ^ k) z.1 = (((A.restrictSets haff) ^ k) z).1 := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', LinerEquiv.mul_apply, pow_succ', LinerEquiv.mul_apply, ih]; rfl
        rw [h1 p, hTp])
      (fun _ => rfl)
  tfae_have 10 → 11 := by
    rintro ⟨hW, hConn⟩
    have h_line_p := hex_prime_line hW.1
    have hp_line_dvd : ∀ (x : P) (L : DualPlane P), (x, L) ∈ lenzGraphVertices P →
        ∀ p : ℕ, Nat.Prime p → (∀ A ∈ autAxis P hPP L.2, A ^ p = 1) →
        p ∣ Nat.card (autCentralAxial P x L.1) := by
      intro x L hxL p hp hpow
      have hex_ne : ∃ A ∈ autCentralAxial P x L.1, A ≠ 1 := by
        by_contra hall; push Not at hall
        have : Unique (autCentralAxial P x L.1) := ⟨⟨1⟩, fun a => Subtype.ext (hall a.1 a.2)⟩
        have h1 : Nat.card (autCentralAxial P x L.1) = 1 := Nat.card_unique
        have hgt : 1 < Nat.card (autCentralAxial P x L.1) := hxL.2
        omega
      obtain ⟨A, hA, hAne⟩ := hex_ne
      have hAp : (⟨A, hA⟩ : autCentralAxial P x L.1) ^ p = 1 := Subtype.ext (hpow A ⟨x, hxL.1, hA⟩)
      have hord : orderOf (⟨A, hA⟩ : autCentralAxial P x L.1) = p :=
        ((hp.dvd_iff_eq (fun e => hAne (congrArg Subtype.val (orderOf_eq_one_iff.mp e)))).mp
          (orderOf_dvd_of_pow_eq_one hAp)).symm
      rw [← hord]
      exact orderOf_dvd_natCard _
    have hp_line_uniq : ∀ (x : P) (L : DualPlane P), (x, L) ∈ lenzGraphVertices P →
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q →
        (∀ A ∈ autAxis P hPP L.2, A ^ p = 1) →
        (∀ A ∈ autCentralAxial P x L.1, A ^ q = 1) → p = q := by
      intro x L hxL p q hp hq hpowP hpowQ
      have hex_ne : ∃ A ∈ autCentralAxial P x L.1, A ≠ 1 := by
        by_contra hall; push Not at hall
        have hsub : Subsingleton (autCentralAxial P x L.1) := ⟨fun a b =>
          Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
        have hle : Nat.card (autCentralAxial P x L.1) ≤ 1 := by
          have : Unique (autCentralAxial P x L.1) := ⟨⟨1⟩, fun a => hsub.elim a 1⟩
          rw [Nat.card_unique]
        have hgt : 1 < Nat.card (autCentralAxial P x L.1) := hxL.2
        omega
      obtain ⟨A, hA, hAne⟩ := hex_ne
      have hordP : orderOf A = p :=
        ((hp.dvd_iff_eq (fun e => hAne (orderOf_eq_one_iff.mp e))).mp
          (orderOf_dvd_of_pow_eq_one (hpowP A ⟨x, hxL.1, hA⟩))).symm
      have hordQ : orderOf A = q :=
        ((hq.dvd_iff_eq (fun e => hAne (orderOf_eq_one_iff.mp e))).mp
          (orderOf_dvd_of_pow_eq_one (hpowQ A hA))).symm
      exact hordP.symm.trans hordQ
    have h_pt_p : ∀ x : P, ∃ p : ℕ, Nat.Prime p ∧
        ∀ L : DualPlane P, x ∈ L.1 → ∀ A ∈ autCentralAxial P x L.1, A ^ p = 1 := by
      let := dualLiner hPP
      have hPP' := dualLiner_isProjectivePlane hPP
      intro x
      obtain ⟨L₁, L₂, hne, h1, h2⟩ := hW.2 x
      have h4' := dualLiner_isLong hPP h4
      obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP' h4' hne.symm
      have hinf : B.infLine hPP' = dualPencil x := by
        unfold ProjectiveBase.infLine; rw [hBh, hBv]
        exact dualLiner_line_eq hPP h1.1 h2.1 hne
      have hAP := B.affPlane_isAffinePlane hPP' h4'
      let X := B.affPlane hPP'
      have hPA : IsProaffine X := isProaffine_of_isAffine hAP.isAffine
      have hReg : IsRegular X := hAP.isRegular
      have hex_ne : ∀ L : DualPlane P, (x, L) ∈ lenzGraphVertices P →
          ∃ A ∈ autCentralAxial (DualPlane P) L (dualPencil x), A ≠ 1 := by
        intro L hxL
        by_contra hall; push Not at hall
        have : Unique (autCentralAxial (DualPlane P) L (dualPencil x)) :=
          ⟨⟨1⟩, fun a => Subtype.ext (hall a.1 a.2)⟩
        have h1 : Nat.card (autCentralAxial (DualPlane P) L (dualPencil x)) = 1 := Nat.card_unique
        rw [natCard_autCentralAxial_dual hPP x L] at h1
        have hgt : 1 < Nat.card (autCentralAxial P x L.1) := hxL.2
        omega
      obtain ⟨A₁, hA₁, hA₁_ne⟩ := hex_ne L₁ h1
      obtain ⟨A₂, hA₂, hA₂_ne⟩ := hex_ne L₂ h2
      let o' : X := ⟨B.o, Set.mem_univ _, B.o_not_mem_infLine hPP'⟩
      have haff1 : A₁ '' X = X := B.image_affPlane_of_image_infLine hPP'
        (B.image_infLine_of_fix hPP' (hinf.symm ▸ hA₁.2))
      have haff2 : A₂ '' X = X := B.image_affPlane_of_image_infLine hPP'
        (B.image_infLine_of_fix hPP' (hinf.symm ▸ hA₂.2))
      let T₁ : LinerEquiv X X := A₁.restrictSets haff1
      let T₂ : LinerEquiv X X := A₂.restrictSets haff2
      have hT₁ : IsTranslation T₁ :=
        B.restrict_aut_infLine_isTranslation hPP' h4' (hinf.symm ▸ h1.1) (hinf.symm ▸ hA₁)
      have hT₂ : IsTranslation T₂ :=
        B.restrict_aut_infLine_isTranslation hPP' h4' (hinf.symm ▸ h2.1) (hinf.symm ▸ hA₂)
      have hT₁_ne : T₁ ≠ 1 := by
        intro h1'
        have hfix : B.o ∈ fixSet A₁ := congrArg (fun f : LinerEquiv X X => (f o').1) h1'
        have hm : B.o ∈ insert L₁ (dualPencil x) :=
          (autCentralAxial_fixSet hPP' (dualLiner_isLine_dualPencil hPP x) hA₁ hA₁_ne) ▸ hfix
        rcases hm with e | e
        · exact B.o_not_mem_infLine hPP' (hinf.symm ▸ e ▸ h1.1)
        · exact B.o_not_mem_infLine hPP' (hinf.symm ▸ e)
      have hT₂_ne : T₂ ≠ 1 := by
        intro h1'
        have hfix : B.o ∈ fixSet A₂ := congrArg (fun f : LinerEquiv X X => (f o').1) h1'
        have hm : B.o ∈ insert L₂ (dualPencil x) :=
          (autCentralAxial_fixSet hPP' (dualLiner_isLine_dualPencil hPP x) hA₂ hA₂_ne) ▸ hfix
        rcases hm with e | e
        · exact B.o_not_mem_infLine hPP' (hinf.symm ▸ e ▸ h2.1)
        · exact B.o_not_mem_infLine hPP' (hinf.symm ▸ e)
      have hrk_orb : rank {z : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o' = z} ≠ 2 := by
        intro hrk2
        let orbSet : Set X := {z : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o' = z}
        have hne1 : o' ≠ T₁ o' := (hT₁.apply_ne_self hT₁_ne o').symm
        have hsub : line o' (T₁ o') ⊆ flatHull orbSet :=
          isFlat_flatHull orbSet _ (subset_flatHull _ ⟨1, isTranslation_one, rfl⟩) _
            (subset_flatHull _ ⟨T₁, hT₁, rfl⟩)
        have hrk_line : rank (line o' (T₁ o')) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o', T₁ o', hne1, rfl⟩).2
        have hline_eq : line o' (T₁ o') = flatHull orbSet :=
          hAP.isKRanked_three _ _ (isFlat_line o' (T₁ o')) (isFlat_flatHull orbSet) hsub
            (by rw [rank_flatHull, hrk2, hrk_line])
            (by rw [hrk_line]; exact by simp) (by rw [hrk_line]; norm_num)
        have h2_line : T₂ o' ∈ line o' (T₁ o') := hline_eq.symm ▸ subset_flatHull _ ⟨T₂, hT₂, rfl⟩
        have hA1o : A₁ B.o ∈ line B.o L₁ := by
          have : A₁ B.o ∈ A₁ '' line B.o L₁ := ⟨B.o, refl_left B.o L₁, rfl⟩
          rwa [hA₁.1 B.o] at this
        have hA2o : A₂ B.o ∈ line B.o L₂ := by
          have : A₂ B.o ∈ A₂ '' line B.o L₂ := ⟨B.o, refl_left B.o L₂, rfl⟩
          rwa [hA₂.1 B.o] at this
        have hA1_ne : B.o ≠ A₁ B.o := fun e => hne1 (Subtype.ext e)
        have hA2_ne : B.o ≠ A₂ B.o := fun e => hT₂.apply_ne_self hT₂_ne o' (Subtype.ext e.symm)
        have hline1 : line B.o (A₁ B.o) = line B.o L₁ :=
          line_eq_of_mem (refl_left B.o L₁) hA1o hA1_ne
        have hA2_o1 : A₂ B.o ∈ line B.o L₁ := hline1 ▸ h2_line
        have hne_12 : line B.o L₁ ≠ line B.o L₂ := fun e => hne ((hPP'.existsUnique_inter
          ⟨B.o, L₁, fun e1 => B.o_not_mem_infLine hPP' (hinf.symm ▸ e1 ▸ h1.1), rfl⟩
          (dualLiner_isLine_dualPencil hPP x)
          (fun e1 => B.o_not_mem_infLine hPP' (hinf.symm ▸ e1 ▸ refl_left B.o L₁))).unique
          ⟨refl_right B.o L₁, h1.1⟩ ⟨e ▸ refl_right B.o L₂, h2.1⟩)
        exact hA2_ne ((hPP'.existsUnique_inter
          ⟨B.o, L₁, fun e1 => B.o_not_mem_infLine hPP' (hinf.symm ▸ e1 ▸ h1.1), rfl⟩
          ⟨B.o, L₂, fun e1 => B.o_not_mem_infLine hPP' (hinf.symm ▸ e1 ▸ h2.1), rfl⟩ hne_12).unique
          ⟨refl_left B.o L₁, refl_left B.o L₂⟩ ⟨hA2_o1, hA2o⟩)
      have : Finite (LinerEquiv X X) := Finite.of_injective (fun A : LinerEquiv X X => (A : X → X))
        (fun A B h => LinerEquiv.ext (congrFun h))
      have htor : ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ ∃ k : ℕ, 0 < k ∧ T ^ k = 1 :=
        ⟨T₁, hT₁, hT₁_ne, orderOf T₁, orderOf_pos T₁, pow_orderOf_eq_one T₁⟩
      obtain ⟨p, hp, hpow⟩ := traSubgroup_elementary hPA hReg hrk_orb htor
      refine ⟨p, hp, fun L hxL A hA => ?_⟩
      let eD := autCentralAxialDualEquiv hPP x L
      let A' := (eD ⟨A, hA⟩).1
      have hA' : A' ∈ autCentralAxial (DualPlane P) L (dualPencil x) := (eD ⟨A, hA⟩).2
      have haff : A' '' X = X := B.image_affPlane_of_image_infLine hPP'
        (B.image_infLine_of_fix hPP' (hinf.symm ▸ hA'.2))
      have hT : IsTranslation (A'.restrictSets haff) :=
        B.restrict_aut_infLine_isTranslation hPP' h4' (hinf.symm ▸ hxL) (hinf.symm ▸ hA')
      have hTp : (A'.restrictSets haff) ^ p = 1 := hpow _ hT
      have hPC := B.isProjectiveCompletion_affPlane hPP'
      have h3 := B.affPlane_isLong_three hPP' h4'
      have hA'p : A' ^ p = 1 :=
        (existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPC h3 (1 : LinerEquiv X X)).unique
          (fun z => by
            have h1 : ∀ k : ℕ, (A' ^ k) z.1 = (((A'.restrictSets haff) ^ k) z).1 := by
              intro k; induction k with
              | zero => rfl
              | succ k ih =>
                rw [pow_succ', LinerEquiv.mul_apply, pow_succ', LinerEquiv.mul_apply, ih]; rfl
            rw [h1 p, hTp])
          (fun _ => rfl)
      have hpow_sub : (⟨A, hA⟩ : autCentralAxial P x L.1) ^ p = 1 :=
        eD.injective (by rw [map_pow, map_one]; exact Subtype.ext hA'p)
      exact congrArg Subtype.val hpow_sub
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
    obtain ⟨x₀, _, _, hx₀, _⟩ := hW.1 ⟨L₀, hL₀⟩
    obtain ⟨p, hp, hpow₀⟩ := h_line_p ⟨L₀, hL₀⟩
    refine ⟨hW, p, hp, fun v hv => ?_⟩
    have hpath := hConn (x₀, ⟨L₀, hL₀⟩) hx₀ v hv
    suffices hsame : ∀ A ∈ autAxis P hPP v.2.2, A ^ p = 1 from
      hp_line_dvd v.1 v.2 hv p hp hsame
    induction hpath with
    | refl => exact hpow₀
    | @tail u w _ hadj ih =>
      obtain ⟨hu, hw, -, hshare⟩ := hadj
      have ihu := ih hu
      rcases hshare with hpt | hln
      · obtain ⟨q, hq, hpow_q⟩ := h_pt_p u.1
        have hpq : p = q := hp_line_uniq u.1 u.2 hu p q hp hq ihu (hpow_q u.2 hu.1)
        obtain ⟨r, hr, hpow_r⟩ := h_line_p w.2
        have hrq : r = q := hp_line_uniq w.1 w.2 hw r q hr hq hpow_r
          (by rw [← hpt]; exact hpow_q w.2 (hpt ▸ hw.1))
        rwa [hrq, ← hpq] at hpow_r
      · rwa [← hln]
  tfae_have 11 → 1 := by
    rintro ⟨hW, p, hp, hdvd⟩
    have hsame_line : ∀ (L : DualPlane P) (x y : P), x ∈ L.1 → y ∈ L.1 →
        Nat.card (autCentralAxial P x L.1) = Nat.card (autCentralAxial P y L.1) :=
      fun L x y hx hy => natCard_autCentralAxial_eq_of_mem_line hPP hW.2 hp hdvd L.2 hx hy
    have hsame_pt : ∀ (x : P) (L Λ : DualPlane P), x ∈ L.1 → x ∈ Λ.1 →
        Nat.card (autCentralAxial P x L.1) = Nat.card (autCentralAxial P x Λ.1) := by
      let := dualLiner hPP
      have hPP' := dualLiner_isProjectivePlane hPP
      have hPW' : IsLenzGraphPointWide (DualPlane P) := by
        intro L
        obtain ⟨a, b, hab, ha, hb⟩ := hW.1 L
        refine ⟨⟨dualPencil a, dualLiner_isLine_dualPencil hPP a⟩,
          ⟨dualPencil b, dualLiner_isLine_dualPencil hPP b⟩,
          fun e => hab (dualPencil_injective hPP (congrArg Subtype.val e)), ?_, ?_⟩
        · exact ⟨ha.1, by rw [natCard_autCentralAxial_dual hPP a L]; exact ha.2⟩
        · exact ⟨hb.1, by rw [natCard_autCentralAxial_dual hPP b L]; exact hb.2⟩
      have hdvd' : ∀ z ∈ lenzGraphVertices (DualPlane P),
          p ∣ Nat.card (autCentralAxial (DualPlane P) z.1 z.2.1) := by
        rintro ⟨L, S⟩ hz
        obtain ⟨x, hx⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
        have hxL : x ∈ L.1 := by have := hz.1; rw [hx] at this; exact this
        have hgt : 1 < Nat.card (autCentralAxial P x L.1) := by
          have := hz.2; rw [hx, natCard_autCentralAxial_dual hPP x L] at this; exact this
        rw [hx, natCard_autCentralAxial_dual hPP x L]
        exact hdvd (x, L) ⟨hxL, hgt⟩
      intro x L Λ hxL hxΛ
      rw [← natCard_autCentralAxial_dual hPP x L, ← natCard_autCentralAxial_dual hPP x Λ]
      exact natCard_autCentralAxial_eq_of_mem_line hPP' hPW' hp hdvd'
        (dualLiner_isLine_dualPencil hPP x) hxL hxΛ
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
    obtain ⟨x₀, _, _, hx₀, _⟩ := hW.1 ⟨L₀, hL₀⟩
    let k := Nat.card (autCentralAxial P x₀ L₀)
    have hk_gt : 1 < k := hx₀.2
    have hall_k : ∀ (L : DualPlane P) (x : P), x ∈ L.1 →
        Nat.card (autCentralAxial P x L.1) = k := by
      intro L x hxL
      by_cases hL : L.1 = L₀
      · rw [hL]; exact hsame_line ⟨L₀, hL₀⟩ x x₀ (hL ▸ hxL) hx₀.1
      · obtain ⟨o, ⟨hoL, hoL₀⟩, -⟩ := hPP.existsUnique_inter L.2 hL₀ hL
        calc Nat.card (autCentralAxial P x L.1)
            = Nat.card (autCentralAxial P o L.1) := hsame_line L x o hxL hoL
          _ = Nat.card (autCentralAxial P o L₀) := hsame_pt o L ⟨L₀, hL₀⟩ hoL hoL₀
          _ = k := hsame_line ⟨L₀, hL₀⟩ o x₀ hoL₀ hx₀.1
    have hkn : k = n := by
      have hcard_ax : Nat.card (autAxis P hPP hL₀) = 1 + (n + 1) * (k - 1) := by
        rw [natCard_autAxis_eq_one_add_sum hPP hL₀]
        have hLcard : (Finset.univ.filter (fun x : P => x ∈ L₀)).card = n + 1 := by
          have h1 := hOrd.mk_line hL₀
          have h2 : #L₀ = ((Finset.univ.filter (fun x : P => x ∈ L₀)).card : Cardinal.{u}) := by
            rw [← Cardinal.mk_coe_finset]
            exact Cardinal.mk_congr
              (Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_filter, Finset.mem_univ,
                true_and]))
          rw [h2] at h1; exact_mod_cast h1
        have hsum : ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ L₀),
            (Nat.card (autCentralAxial P x L₀) - 1) = (n + 1) * (k - 1) := by
          calc ∑ x ∈ Finset.univ.filter (fun p : P => p ∈ L₀),
                (Nat.card (autCentralAxial P x L₀) - 1)
              = ∑ _x ∈ Finset.univ.filter (fun p : P => p ∈ L₀), (k - 1) :=
                Finset.sum_congr rfl (fun x hx => by
                  rw [hall_k ⟨L₀, hL₀⟩ x (Finset.mem_filter.mp hx).2])
            _ = (n + 1) * (k - 1) := by rw [Finset.sum_const, hLcard, smul_eq_mul]
        rw [hsum]
      have hdvd_ax := natCard_autAxis_dvd hPP hOrd hL₀
      rw [hcard_ax] at hdvd_ax
      obtain ⟨m, hm⟩ := hdvd_ax
      have hm_pos : 0 < m := by
        by_contra h0; push Not at h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm; nlinarith
      have hmod : (n + 1) ∣ (m - 1) := by
        rw [← Int.natCast_dvd_natCast]
        refine ⟨(n : ℤ) - 1 - ((k : ℤ) - 1) * (m : ℤ), ?_⟩
        have hmZ : ((n : ℤ)) ^ 2 = (1 + ((n : ℤ) + 1) * ((k : ℤ) - 1)) * (m : ℤ) := by
          have hk1 : (1 : ℕ) ≤ k := by omega
          exact_mod_cast hm
        have hm1 : (1 : ℕ) ≤ m := hm_pos
        zify [hm1]
        linarith
      by_cases hm1 : m = 1
      · rw [hm1, mul_one] at hm
        have h1 : (n + 1) * (k - 1) = (n + 1) * (n - 1) := by
          have hsq : (n + 1) * (n - 1) + 1 = n ^ 2 := by
            zify [show 1 ≤ n by omega]; ring
          omega
        have hk1 : k - 1 = n - 1 := Nat.eq_of_mul_eq_mul_left (by omega) h1
        omega
      · have hge : n + 1 ≤ m - 1 := Nat.le_of_dvd (by omega) hmod
        have hge2 : (1 + (n + 1) * 1) * (n + 2) ≤ (1 + (n + 1) * (k - 1)) * m :=
          Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1) (by omega)
        nlinarith
    have hAllTr : ∀ L : Set P, IsLine L → IsTranslationLine P L := by
      intro L hL
      rw [isTranslationLine_iff_isLineLineTransitive hPP hL]
      intro x hxL
      rw [isPointLineTransitive_iff_card_autCentralAxial hPP hOrd hL, ite_eq_left hxL, ← hkn]
      exact hall_k ⟨L, hL⟩ x hxL
    obtain ⟨B, hLin, hDist, hAP, hAlt⟩ :=
      ((isMoufang_projectivePlane_ternar_tfae hPP h4).out 3 5).mp hAllTr
    let M := B.toTernar hPP h4
    let A := M.toBiloop.toNARing hDist hAP
    have hDiv : A.IsDivision := M.toBiloop.toNARing_isDivision hDist hAP
    have hAC := NARing.IsAlt.isAssoc_and_isComm_of_finite_isDivision (A := A) hAlt hDiv
    have hDes : IsDesarguesian P := by
      apply ((B.ternar_isCorps_tfae hPP h4).out 1 3).mp
      exact ⟨hLin, hDist, hAP, hAC.1⟩
    exact hDes_iff_Pap.mpr hDes
  tfae_have 1 → 12 := by
    intro hPap
    have h6 : centralLevelNat P n = {x : P × DualPlane P | x.1 ∈ x.2.1} := by
      have h3 := (isPappian_iff_centralSpectrumNat_eq hPP hOrd).mp hPap
      have h4' : centralLevelNat P (n - 1) = {x : P × DualPlane P | x.1 ∉ x.2.1} := by
        ext ⟨p, L⟩
        simp only [mem_centralLevelNat_iff, Set.mem_ofPred_eq]
        have hk_mem : Nat.card (autCentralAxial P p L.1) ∈ ({n, n - 1} : Set ℕ) := by
          rw [← h3]; exact mem_centralSpectrumNat_iff.mpr ⟨p, L, rfl⟩
        have hdvd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
        constructor
        · intro hk hpL
          rw [ite_eq_left hpL, hk] at hdvd
          obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by by_contra hlt; push Not at hlt; interval_cases q <;> omega
          have hge : (n - 1) * 2 ≤ (n - 1) * q := Nat.mul_le_mul_left _ hq2
          omega
        · intro hpL
          rcases hk_mem with hk | hk
          · rw [ite_eq_right hpL, hk] at hdvd
            have hle : n ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
            omega
          · exact hk
      ext ⟨p, L⟩
      simp only [mem_centralLevelNat_iff, Set.mem_ofPred_eq]
      constructor
      · intro hk; by_contra hpL
        have h1 : (p, L) ∈ centralLevelNat P (n - 1) := by rw [h4']; exact hpL
        rw [mem_centralLevelNat_iff, hk] at h1; omega
      · intro hpL
        have htr := isPointLineTransitive_iff_card_autCentralAxial hPP hOrd (p := p) L.2
        rw [ite_eq_left hpL] at htr
        rw [← htr]
        have hfull := lenzBarlottiFigure_eq_univ_of_isDesarguesian hPP h4 (hDes_iff_Pap.mp hPap)
        exact show (p, L) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ (p, L)
    have hW : IsLenzGraphWide P := by
      refine ⟨fun L => ?_, fun p => ?_⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := L.2.exists_two_ne
        have ha_n : Nat.card (autCentralAxial P a L.1) = n :=
          show (a, L) ∈ centralLevelNat P n by rw [h6]; exact ha
        have hb_n : Nat.card (autCentralAxial P b L.1) = n :=
          show (b, L) ∈ centralLevelNat P n by rw [h6]; exact hb
        exact ⟨a, b, hab, ⟨ha, by dsimp only; omega⟩, ⟨hb, by dsimp only; omega⟩⟩
      · obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
        obtain ⟨a, haM, b, hbM, hab⟩ := hM.exists_two_ne
        have hpa : p ≠ a := fun e => hpM (e ▸ haM)
        have hpb : p ≠ b := fun e => hpM (e ▸ hbM)
        let L₁ : DualPlane P := ⟨line p a, ⟨p, a, hpa, rfl⟩⟩
        let L₂ : DualPlane P := ⟨line p b, ⟨p, b, hpb, rfl⟩⟩
        have hne : L₁ ≠ L₂ := fun e => hpM (by
          have hb_pa : b ∈ line p a := by change b ∈ L₁.1; rw [e]; exact refl_right p b
          rw [← hM.line_eq haM hbM hab]; exact mem_line_left_of_mem hb_pa hab)
        have h1_n : Nat.card (autCentralAxial P p L₁.1) = n :=
          show (p, L₁) ∈ centralLevelNat P n by rw [h6]; exact refl_left p a
        have h2_n : Nat.card (autCentralAxial P p L₂.1) = n :=
          show (p, L₂) ∈ centralLevelNat P n by rw [h6]; exact refl_left p b
        exact ⟨L₁, L₂, hne, ⟨refl_left p a, by dsimp only; omega⟩,
          ⟨refl_left p b, by dsimp only; omega⟩⟩
    refine ⟨hW, ?_⟩
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨L₀, hL₀, -⟩ := hPP.exists_line_not_mem p₀
    obtain ⟨x₀, hx₀, -⟩ := hL₀.exists_two_ne
    obtain ⟨p, hp, hpow⟩ := hex_prime_line hW.1 ⟨L₀, hL₀⟩
    have hcard_n : Nat.card (autCentralAxial P x₀ L₀) = n :=
      show (x₀, ⟨L₀, hL₀⟩) ∈ centralLevelNat P n by rw [h6]; exact hx₀
    apply isPrimePow_of_forall_prime_dvd_eq (by omega) hp
    intro q hq hqn
    have : Fact q.Prime := ⟨hq⟩
    have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
      (fun A B h => LinerEquiv.ext (congrFun h))
    have : Fintype (autCentralAxial P x₀ L₀) := Fintype.ofFinite _
    rw [← hcard_n, Nat.card_eq_fintype_card] at hqn
    obtain ⟨⟨A, hA⟩, hord⟩ := exists_prime_orderOf_dvd_card q hqn
    have hAp : (⟨A, hA⟩ : autCentralAxial P x₀ L₀) ^ p = 1 :=
      Subtype.ext (hpow A ⟨x₀, hx₀, hA⟩)
    have hqp : q ∣ p := by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hAp
    exact ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
  tfae_have 12 → 11 := by
    rintro ⟨hW, p, k, hp, hk, hpk⟩
    refine ⟨hW, p, hp.nat_prime, fun x hx => ?_⟩
    have hdvd := card_autCentralAxial_dvd hPP hOrd (p := x.1) x.2.2
    rw [ite_eq_left hx.1, ← hpk] at hdvd
    obtain ⟨m, hm⟩ := (Nat.dvd_prime_pow hp.nat_prime).mp hdvd
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm; have := hx.2; omega
    rw [hm.2]; exact dvd_pow_self p (by omega)
  tfae_finish

end GleasonTheorem

end Liner
