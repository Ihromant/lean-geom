import LeanGeom.Liner.Automorphisms.Projective

/-!
# Hyperfixed and Paracentral Automorphisms of Affine Spaces (Chapter 12, §12.7)

Formalizes §12.7:
- `IsHyperfixed.isParacentral_of_isAffine`, `IsHyperfixed.isHyperplane_fixSet_of_isAffine`,
  `IsHyperfixed.isFlat_fixSet_of_isAffine` (Prop 12.7.1)
- `IsHypershear`, `IsHyperscale` (Def 12.7.2)
- `isHyperfixed_iff_isHypershear_or_isHyperscale` (Prop 12.7.3)
- `isParacentral_iff_isTranslation_or_isHypershear_or_isHyperscale` (Prop 12.7.4)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Helper: a hyperplane in a liner of rank `≥ 3` is not a subsingleton. -/
private theorem not_subsingleton_of_isHyperplane
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {H : Set X} (hH : IsHyperplane H Set.univ) : ¬ H.Subsingleton := by
  intro hsub
  obtain ⟨z, hz⟩ : ∃ z : X, z ∉ H := by
    by_contra h; push Not at h
    exact hH.2.2.1.2 (Set.eq_univ_iff_forall.mpr h).symm.subset
  have huniv : flatHull (insert z H) = Set.univ := by
    have hsub' : H ⊆ flatHull (insert z H) :=
      (Set.subset_insert z H).trans (subset_flatHull _)
    rcases hH.2.2.2 _ (isFlat_flatHull _) hsub' (Set.subset_univ _) with h | h
    · exact absurd (h ▸ subset_flatHull _ (Set.mem_insert z H)) hz
    · exact h
  have hle : rank (Set.univ : Set X) ≤ 2 := by
    rw [← huniv, rank_flatHull]
    refine (rank_le_mk _).trans (Cardinal.mk_insert_le.trans ?_)
    have hHle : #H ≤ 1 := Cardinal.le_one_iff_subsingleton.mpr
      ⟨fun a b => Subtype.ext (hsub a.2 b.2)⟩
    exact (add_le_add hHle le_rfl).trans (le_of_eq one_add_one_eq_two)
  exact absurd (hrk.trans hle) (by norm_num)

/-- Helper: a non-identity hyperfixed automorphism of an affine space is not central. -/
private theorem IsHyperfixed.not_isCentral_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hHyp : IsHyperfixed A) (hne : A ≠ 1) : ¬ IsCentral A := by
  intro hCen
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  have hHom : IsHomothety A := hCen.isHomothety h3rk (isHyperaffine_of_isAffine hAff) hrk
  have hsub : (fixSet A).Subsingleton := hHom.1.fixSet_subsingleton_of_ne_one hrk hne
  obtain ⟨H, hH, hHfix⟩ := hHyp
  exact not_subsingleton_of_isHyperplane hrk hH (hsub.anti hHfix)

/-- Proposition 12.7.1 (part 1): Every hyperfixed automorphism of an affine space is
paracentral. -/
theorem IsHyperfixed.isParacentral_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hHyp : IsHyperfixed A) : IsParacentral A := by
  by_cases h1 : A = 1
  · subst h1
    rintro _ ⟨x, hx, _⟩
    exact absurd rfl hx
  · exact (hHyp.isCentral_or_isParacentral (isProaffine_of_isAffine hAff) hReg).resolve_left
      (hHyp.not_isCentral_of_isAffine hAff hReg hrk h1)

/-- Proposition 12.7.1 (corollary): If `A ≠ 1` is a hyperfixed automorphism of an affine space,
then `fixSet A` is a hyperplane in `X`. -/
theorem IsHyperfixed.isHyperplane_fixSet_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hHyp : IsHyperfixed A) (hne : A ≠ 1) :
    IsHyperplane (fixSet A) Set.univ := by
  by_contra hnot
  exact hHyp.not_isCentral_of_isAffine hAff hReg hrk hne
    (hHyp.isCentral_of_not_isHyperplane (isProaffine_of_isAffine hAff) hReg hnot)

/-- Proposition 12.7.1 (part 2): If `A` is a hyperfixed automorphism of an affine space, then
`fixSet A` is a flat in `X`. -/
theorem IsHyperfixed.isFlat_fixSet_of_isAffine (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hHyp : IsHyperfixed A) : IsFlat (fixSet A) := by
  by_cases h1 : A = 1
  · subst h1
    have heq : fixSet (1 : LinerEquiv X X) = Set.univ := by
      ext x; simp [fixSet]
    rw [heq]; exact isFlat_univ
  · exact (hHyp.isHyperplane_fixSet_of_isAffine hAff hReg hrk h1).1

/-- Definition 12.7.2 (1): A hyperfixed automorphism `A` is a hypershear if `line x (A x)` is
subparallel to `fixSet A` for every `x ∉ fixSet A`. -/
def IsHypershear (A : LinerEquiv X X) : Prop :=
  IsHyperfixed A ∧ ∀ x : X, x ∉ fixSet A → IsSubparallel (line x (A x)) (fixSet A)

/-- Definition 12.7.2 (2): A hyperfixed automorphism `A` is a hyperscale if `line x (A x)` is
not subparallel to `fixSet A` for every `x ∉ fixSet A`. -/
def IsHyperscale (A : LinerEquiv X X) : Prop :=
  IsHyperfixed A ∧ ∀ x : X, x ∉ fixSet A → ¬ IsSubparallel (line x (A x)) (fixSet A)

/-- Proposition 12.7.3: An automorphism `A` of an affine space `X` is hyperfixed if and only if
`A` is a hypershear or a hyperscale. -/
theorem isHyperfixed_iff_isHypershear_or_isHyperscale (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :
    IsHyperfixed A ↔ IsHypershear A ∨ IsHyperscale A := by
  refine ⟨fun hHyp => ?_, fun h => h.elim (fun h => h.1) (fun h => h.1)⟩
  by_cases hex : ∃ x : X, x ∉ fixSet A ∧ IsSubparallel (line x (A x)) (fixSet A)
  · left
    obtain ⟨x, hx, hxsub⟩ := hex
    have hPara : IsParacentral A := hHyp.isParacentral_of_isAffine hAff hReg hrk
    have hFlat : IsFlat (fixSet A) := hHyp.isFlat_fixSet_of_isAffine hAff hReg hrk
    refine ⟨hHyp, fun y hy => ?_⟩
    have hpar : IsParallel (line y (A y)) (line x (A x)) :=
      hPara _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact isSubparallel_trans_of_isProaffine_of_isRegular (isProaffine_of_isAffine hAff) hReg
      (isFlat_line y (A y)) (isFlat_line x (A x)) hFlat hpar.1 hxsub
  · right
    push Not at hex
    exact ⟨hHyp, hex⟩

/-- Helper: in a projective completion with flat horizon, the preimage of a hyperplane meeting
the subliner is a hyperplane. -/
private theorem isHyperplane_preimage_of_completion {Y : Type u} [Liner Y]
    {S : Set Y} (hPC : IsProjectiveCompletion S) (h3S : IsLong S 3)
    (hFlat : IsFlat (Set.univ \ S)) {H : Set Y} (hH : IsHyperplane H Set.univ)
    (hinter : (H ∩ S).Nonempty) : IsHyperplane ((Subtype.val : S → Y) ⁻¹' H) Set.univ := by
  let HS : Set S := (Subtype.val : S → Y) ⁻¹' H
  have hHS_flat : IsFlat HS := isFlat_preimage_of_isFlat hH.1
  have hHS_ne : HS ≠ Set.univ := by
    intro h
    have hSH : S ⊆ H := fun x hx => by
      have : (⟨x, hx⟩ : S) ∈ HS := h ▸ Set.mem_univ _
      exact this
    have huniv : (Set.univ : Set Y) ⊆ H :=
      flatHull_eq_univ_of_isCompletion hPC.1 ▸ flatHull_minimal hH.1 hSH
    exact hH.2.2.1.2 huniv
  have hH_eq : flatHull (Subtype.val '' HS) = H := by
    refine Set.Subset.antisymm (flatHull_minimal hH.1 (by rintro _ ⟨x, hx, rfl⟩; exact hx)) ?_
    intro y hyH
    by_cases hyS : y ∈ S
    · exact subset_flatHull (Subtype.val '' HS) ⟨⟨y, hyS⟩, hyH, rfl⟩
    · obtain ⟨o, hoH, hoS⟩ := hinter
      have hoy : o ≠ y := fun h => hyS (h ▸ hoS)
      have hLnot : ¬ line o y ⊆ flatHull (Set.univ \ S) := by
        rw [flatHull_eq_self hFlat]
        intro hsub; exact (hsub (pair_subset_line o y (Or.inl rfl))).2 hoS
      have hLpre : IsLine ((Subtype.val : S → Y) ⁻¹' line o y) :=
        isLine_preimage_of_isCompletion hPC.1 ⟨o, y, hoy, rfl⟩ hLnot
      obtain ⟨u, hu, v, hv, huv⟩ := hLpre.exists_two_ne
      have huH : u.1 ∈ H := hH.1 o hoH y hyH hu
      have hvH : v.1 ∈ H := hH.1 o hoH y hyH hv
      have hline : line u.1 v.1 = line o y :=
        line_eq_of_mem hu hv (fun h => huv (Subtype.ext h))
      exact isFlat_flatHull _ u.1 (subset_flatHull (Subtype.val '' HS) ⟨u, huH, rfl⟩)
        v.1 (subset_flatHull (Subtype.val '' HS) ⟨v, hvH, rfl⟩)
        (hline ▸ pair_subset_line o y (Or.inr rfl))
  refine ⟨hHS_flat, isFlat_univ, ⟨Set.subset_univ _, fun h => hHS_ne (Set.Subset.antisymm
    (Set.subset_univ _) h)⟩, fun C hC hsub _ => ?_⟩
  by_cases hCeq : C = HS
  · exact Or.inl hCeq
  · right
    obtain ⟨x, hxC, hx_not⟩ : ∃ x ∈ C, x ∉ HS := by
      by_contra h; push Not at h; exact hCeq (Set.Subset.antisymm h hsub)
    have hHsub : H ⊆ flatHull (Subtype.val '' C) :=
      hH_eq ▸ flatHull_mono (Set.image_mono hsub)
    have hfl_univ : flatHull (Subtype.val '' C) = Set.univ := by
      rcases hH.2.2.2 _ (isFlat_flatHull _) hHsub (Set.subset_univ _) with h | h
      · exfalso
        have hxH : x.1 ∈ H := h ▸ subset_flatHull (Subtype.val '' C) ⟨x, hxC, rfl⟩
        exact hx_not hxH
      · exact h
    have hC_eq := (flat_horizon_props hPC h3S hFlat).1 C
    rw [flatHull_eq_self hC, hfl_univ, Set.preimage_univ] at hC_eq
    exact hC_eq

/-- Proposition 12.7.4: An automorphism `A` of an affine space `X` (3-long affine regular liner
of rank `≥ 3`) is paracentral if and only if `A` is a translation, a hypershear, or a
hyperscale. -/
theorem isParacentral_iff_isTranslation_or_isHypershear_or_isHyperscale
    (h3 : IsLong X 3) (hAff : IsAffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :
    IsParacentral A ↔ IsTranslation A ∨ IsHypershear A ∨ IsHyperscale A := by
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  constructor
  · intro hPara
    by_cases h1 : A = 1
    · exact Or.inl (h1 ▸ isTranslation_one)
    have hCR : IsCompletelyRegular X := isCompletelyRegular_of_isAffine_of_isRegular hAff hReg
    let : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1
    let S : Set (SpreadCompletion X) := Set.range Sum.inl
    have hXne : Nonempty X := by
      by_contra h; rw [not_nonempty_iff] at h
      rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), rank_empty] at hrk
      exact absurd hrk (by norm_num)
    have hPC : IsProjectiveCompletion S :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3)
    let eXS : LinerEquiv X S :=
      { toEquiv :=
          { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
            invFun := fun s => Classical.choose s.2
            left_inv := fun x =>
              Sum.inl.inj (Classical.choose_spec (p := fun y => Sum.inl y = Sum.inl x) ⟨x, rfl⟩)
            right_inv := fun s => Subtype.ext (Classical.choose_spec s.2) }
        map_L_iff := by
          intro x y z
          change spreadL (Sum.inl x) (Sum.inl y) (Sum.inl z) ↔ L x y z
          rfl }
    have h3S : IsLong S 3 := fun L hL => by
      have h1' := h3 (eXS.symm '' L) ((eXS.symm.isLine_image_iff L).mpr hL)
      rwa [Cardinal.mk_image_eq eXS.symm.injective] at h1'
    have h3rkS : IsKRanked S 3 :=
      (isKRanked_iff_hasKExchange 3).mpr
        ((hasKExchange_iff_of_equiv eXS 3).mp ((isKRanked_iff_hasKExchange 3).mp hCR.1))
    have hrkS : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set S) := by
      have h1' : rank (eXS '' (Set.univ : Set X)) = rank (Set.univ : Set X) :=
        eXS.rank_image Set.univ
      rw [Set.image_univ_of_surjective eXS.surjective] at h1'
      rwa [h1']
    have hrkY : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (SpreadCompletion X)) := by
      rw [← rank_eq_of_isProjectiveCompletion hPC h3S]; exact hrkS
    have hFlat : IsFlat (Set.univ \ S) := by
      have heq : (Set.univ \ S : Set (SpreadCompletion X)) = Sum.inr '' Set.univ := by
        ext p; cases p <;> simp [S]
      rw [heq]; exact isFlat_boundary hCR.1
    obtain ⟨E, hE_eq, _⟩ := existsUnique_spreadCompletion_equiv hCR.1 hCR.1 A
    have hES : E '' S = S := by
      ext p; simp only [Set.mem_image, S, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨A x, (hE_eq x).symm⟩
      · rintro ⟨x, rfl⟩; exact ⟨Sum.inl (A.symm x), ⟨A.symm x, rfl⟩, by
          rw [hE_eq, A.apply_symm_apply]⟩
    let R : LinerEquiv S S := E.restrictSubliner S hES
    have hR_conj : ∀ x : X, R (eXS x) = eXS (A x) := fun x => Subtype.ext (hE_eq x)
    have hPara_R : IsParacentral R := by
      rintro L₁ ⟨s₁, hs₁, rfl⟩ L₂ ⟨s₂, hs₂, rfl⟩
      obtain ⟨x₁, rfl⟩ := eXS.surjective s₁
      obtain ⟨x₂, rfl⟩ := eXS.surjective s₂
      have hx₁ : A x₁ ≠ x₁ := fun h => hs₁ (by rw [hR_conj, h])
      have hx₂ : A x₂ ≠ x₂ := fun h => hs₂ (by rw [hR_conj, h])
      have hpar := hPara _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
      have h1' := eXS.isParallel_image hpar
      rwa [eXS.image_line x₁ (A x₁), eXS.image_line x₂ (A x₂), ← hR_conj, ← hR_conj] at h1'
    have hE_cen : IsCentral E :=
      (isCentral_iff_restrict_isCentral_or_isParacentral hPC hFlat h3S h3rkS hrkS hES).mpr
        (Or.inr hPara_R)
    have hE_hyp : IsHyperfixed E :=
      (isCentral_iff_isHyperfixed_of_isProjective hPC.2.1 hPC.1.1 hrkY E).mp hE_cen
    obtain ⟨H, hH, hHfix⟩ := hE_hyp
    have hEne1 : E ≠ 1 := fun h => h1 (LinerEquiv.ext fun x => Sum.inl.inj (by
      rw [← hE_eq x, h]; rfl))
    by_cases hinter : (H ∩ S).Nonempty
    · right
      rw [← isHyperfixed_iff_isHypershear_or_isHyperscale hAff hReg hrk]
      have hHS_hyp : IsHyperplane ((Subtype.val : S → SpreadCompletion X) ⁻¹' H) Set.univ :=
        isHyperplane_preimage_of_completion hPC h3S hFlat hH hinter
      let HX : Set X := eXS ⁻¹' ((Subtype.val : S → SpreadCompletion X) ⁻¹' H)
      have hHX_eq : HX = eXS.symm '' ((Subtype.val : S → SpreadCompletion X) ⁻¹' H) := by
        ext x; simp only [HX, Set.mem_preimage, Set.mem_image]
        exact ⟨fun hx => ⟨eXS x, hx, eXS.symm_apply_apply x⟩,
          fun ⟨s, hs, hse⟩ => by rw [← hse, eXS.apply_symm_apply]; exact hs⟩
      have hHX_hyp : IsHyperplane HX Set.univ := by
        refine ⟨?_, isFlat_univ, ⟨Set.subset_univ _, fun h => hHS_hyp.2.2.1.2 fun s _ => ?_⟩,
          fun C hC hsub _ => ?_⟩
        · rw [hHX_eq]; exact (eXS.symm.isFlat_image_iff _).mpr hHS_hyp.1
        · have : eXS.symm s ∈ HX := h (Set.mem_univ _)
          simpa only [HX, Set.mem_preimage, LinerEquiv.apply_symm_apply] using this
        · have hC_img : IsFlat (eXS '' C) := (eXS.isFlat_image_iff C).mpr hC
          have hsub_img : (Subtype.val : S → SpreadCompletion X) ⁻¹' H ⊆ eXS '' C := by
            intro s hs
            refine ⟨eXS.symm s, hsub ?_, eXS.apply_symm_apply s⟩
            simpa only [HX, Set.mem_preimage, LinerEquiv.apply_symm_apply] using hs
          rcases hHS_hyp.2.2.2 (eXS '' C) hC_img hsub_img (Set.subset_univ _) with h | h
          · left
            ext x
            have : eXS x ∈ eXS '' C ↔ eXS x ∈ (Subtype.val : S → SpreadCompletion X) ⁻¹' H :=
              by rw [h]
            simpa only [HX, Set.mem_preimage, Set.mem_image, eXS.injective.eq_iff, exists_eq_right]
              using this
          · right
            ext x; simp only [Set.mem_univ, iff_true]
            have : eXS x ∈ eXS '' C := h ▸ Set.mem_univ _
            obtain ⟨y, hyC, hyx⟩ := this
            exact eXS.injective hyx ▸ hyC
      refine ⟨HX, hHX_hyp, fun x hx => ?_⟩
      exact Sum.inl.inj ((hE_eq x).symm.trans (hHfix hx))
    · left
      rw [Set.not_nonempty_iff_eq_empty] at hinter
      have hHsub : H ⊆ Set.univ \ S := fun p hp =>
        ⟨Set.mem_univ p, fun hpS => not_mem_of_inter_eq_empty hinter hp hpS⟩
      have hH_eq : H = Set.univ \ S := by
        rcases hH.2.2.2 _ hFlat hHsub (Set.subset_univ _) with h | h
        · exact h.symm
        · obtain ⟨x⟩ := hXne
          have : (Sum.inl x : SpreadCompletion X) ∈ Set.univ \ S := by
            rw [h]; exact Set.mem_univ _
          exact absurd ⟨x, rfl⟩ this.2
      have hfix_empty : fixSet A = ∅ := by
        by_contra hne_emp
        obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
        have hcE : Sum.inl c ∈ fixSet E := (hE_eq c).trans (congrArg Sum.inl hc)
        have hcnotH : Sum.inl c ∉ H := by rw [hH_eq]; intro h; exact h.2 ⟨c, rfl⟩
        have hnotHyp : ¬ IsHyperplane (fixSet E) Set.univ := by
          intro hfixHyp
          rcases hH.2.2.2 (fixSet E) hfixHyp.1 hHfix (Set.subset_univ _) with h | h
          · exact hcnotH (h ▸ hcE)
          · exact hfixHyp.2.2.1.ne h
        have hE_cen' : IsCentral E :=
          IsHyperfixed.isCentral_of_not_isHyperplane (isProaffine_of_isProjective hPC.2.1)
            (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPC.2.1))
            ⟨H, hH, hHfix⟩ hnotHyp
        have hsub_sdiff : (fixSet E \ H).Subsingleton :=
          IsHyperfixed.fixSet_sdiff_subsingleton hPC.1.1 (isProaffine_of_isProjective hPC.2.1)
            (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPC.2.1))
            hrkY hEne1 hH hHfix
        have hAc_cen : IsCentre A c := by
          have hEc_cen : IsCentre E (Sum.inl c) := by
            intro y
            by_cases hyc : y = Sum.inl c
            · subst hyc; rw [line_self, Set.image_singleton, hcE]
            · obtain ⟨o, ho_yc, hoH⟩ :=
                line_inter_hyperplane_nonempty hPC.2.1 ⟨y, Sum.inl c, hyc, rfl⟩ hH
              have hoc : o ≠ Sum.inl c := fun h => hcnotH (h ▸ hoH)
              rw [← line_eq_of_mem ho_yc (pair_subset_line y (Sum.inl c) (Or.inr rfl)) hoc,
                E.image_line o (Sum.inl c), hHfix hoH, hcE]
          intro x
          have h1' := hEc_cen (Sum.inl x)
          ext y; constructor
          · rintro ⟨z, hz, rfl⟩
            have : (Sum.inl (A z) : SpreadCompletion X) ∈
                line (Sum.inl x : SpreadCompletion X) (Sum.inl c) := by
              rw [← hE_eq z, ← h1']
              exact ⟨Sum.inl z, hz, rfl⟩
            exact this
          · intro hy
            have hy' : (Sum.inl y : SpreadCompletion X) ∈
                E '' line (Sum.inl x : SpreadCompletion X) (Sum.inl c) := h1'.symm ▸ hy
            obtain ⟨z, hz, hzeq⟩ := hy'
            have hzS : z ∈ S := by
              have : E z ∈ E '' S := hES.symm ▸ (hzeq.symm ▸ ⟨y, rfl⟩)
              obtain ⟨u, huS, hu⟩ := this
              exact E.injective hu ▸ huS
            obtain ⟨w, rfl⟩ := hzS
            exact ⟨w, hz, Sum.inl.inj ((hE_eq w).symm.trans hzeq)⟩
        have hHom : IsHomothety A :=
          IsCentral.isHomothety h3rk (isHyperaffine_of_isAffine hAff) hrk ⟨c, hAc_cen⟩
        have hfix_sub : (fixSet A).Subsingleton := hHom.1.fixSet_subsingleton_of_ne_one hrk h1
        obtain ⟨x, hx_ne⟩ : ∃ x : X, A x ≠ x := by
          by_contra hall; push Not at hall; exact h1 (LinerEquiv.ext hall)
        have hxc : x ≠ c := fun h => hx_ne (h ▸ hc)
        have hLne : line x c ≠ Set.univ := by
          intro h
          have h2 : rank (line x c) = 2 :=
            ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, c, hxc, rfl⟩).2
          rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
        obtain ⟨y, hy_not⟩ : ∃ y : X, y ∉ line x c := by
          by_contra h; push Not at h; exact hLne (Set.eq_univ_iff_forall.mpr h)
        have hyc : y ≠ c := fun h => hy_not (h ▸ pair_subset_line x c (Or.inr rfl))
        have hy_ne : A y ≠ y := fun h => hyc (hfix_sub h hc)
        have hpar : IsParallel (line x (A x)) (line y (A y)) :=
          hPara _ ⟨x, hx_ne, rfl⟩ _ ⟨y, hy_ne, rfl⟩
        have hAx_xc : A x ∈ line x c := hAc_cen x ▸ ⟨x, pair_subset_line x c (Or.inl rfl), rfl⟩
        have hAy_yc : A y ∈ line y c := hAc_cen y ▸ ⟨y, pair_subset_line y c (Or.inl rfl), rfl⟩
        have hline_x : line x (A x) = line x c :=
          line_eq_of_mem (pair_subset_line x c (Or.inl rfl)) hAx_xc hx_ne.symm
        have hline_y : line y (A y) = line y c :=
          line_eq_of_mem (pair_subset_line y c (Or.inl rfl)) hAy_yc hy_ne.symm
        rw [hline_x, hline_y] at hpar
        have heq : line x c = line y c :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨c, pair_subset_line _ _ (Or.inr rfl), pair_subset_line _ _ (Or.inr rfl)⟩).mp hpar
        exact hy_not (heq ▸ pair_subset_line y c (Or.inl rfl))
      exact (isTranslation_iff_isParacentral_and_fixSet h3rk A).mpr ⟨hPara, Or.inl hfix_empty⟩
  · rintro (hTra | hShear | hScale)
    · exact ((isTranslation_iff_isParacentral_and_fixSet h3rk A).mp hTra).1
    · exact hShear.1.isParacentral_of_isAffine hAff hReg hrk
    · exact hScale.1.isParacentral_of_isAffine hAff hReg hrk

end Liner
