import LeanGeom.Liner.Playfair.FourLongAffine
import LeanGeom.Liner.Playfair.Hall

/-!
# Teirlinck's Theorem (Chapter 4, §4.6 and Theorem 4.2.7)

Formalization of Lemmas 4.6.2–4.6.5, Theorem 4.6.1 (Teirlinck, 1975),
Corollaries 4.6.6–4.6.7, and the full global Theorem 4.2.7.
-/

open Set Cardinal

universe u

namespace Liner

section Teirlinck

variable {X : Type u} [Liner X]

/-! ### Subliner transfer helpers for planes -/

private lemma isLong_subliner_of_isFlat {F : Set X} (hF : IsFlat F) {κ : Cardinal.{u}}
    (hLong : IsLong X κ) : IsLong F κ := by
  rintro _ ⟨a, b, hab, rfl⟩
  rw [mk_line_subliner_of_isFlat hF]
  exact hLong (line a.1 b.1) ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩

private lemma isPlayfair_subliner {F : Set X} (hF : IsFlat F) (hPlay : IsPlayfair X) :
    IsPlayfair F := by
  intro P L hP hL hLP x ⟨hxP, hxL⟩
  have hP_im : IsPlane (Subtype.val '' P) := by
    have hPflat : IsFlat (Subtype.val '' P) := by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w hw
      have hwF : w ∈ F := hF u.1 u.2 v.1 v.2 hw
      exact ⟨⟨w, hwF⟩, hP.1 u hu v hv hw, rfl⟩
    refine ⟨hPflat, ?_⟩
    have hle : rank (Subtype.val '' P) ≤ 3 := by
      rcases exists_set_mk_eq_rank P with ⟨B, hPB, hBcard⟩
      have hsub : Subtype.val '' P ⊆ flatHull (Subtype.val '' B) := by
        rintro _ ⟨u, hu, rfl⟩
        have hF' : IsFlat {t : F | t.1 ∈ flatHull (Subtype.val '' B)} :=
          fun a ha b hb _ hc => isFlat_flatHull _ a.1 ha b.1 hb hc
        exact flatHull_minimal hF' (fun b hb => subset_flatHull _ ⟨b, hb, rfl⟩) (hPB hu)
      calc rank (Subtype.val '' P) ≤ #(Subtype.val '' B) := rank_le_mk_of_subset_flatHull hsub
        _ = #B := Cardinal.mk_image_eq Subtype.val_injective
        _ = 3 := hBcard.trans hP.2
    have hge : (3 : Cardinal.{u}) ≤ rank (Subtype.val '' P) := by
      rcases exists_line_and_point_not_mem_of_isPlane hP with
        ⟨_, ⟨a, b, hab, rfl⟩, hLP', c, hcP, hcL⟩
      have hQ := isPlane_flatHull_insert (X := X)
        ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hcL
      have hQsub : flatHull (insert c.1 (line a.1 b.1)) ⊆ Subtype.val '' P :=
        flatHull_minimal hPflat (insert_subset ⟨c, hcP, rfl⟩ (by
          rw [← val_image_line_of_isFlat hF a b]
          exact image_mono hLP'))
      exact hQ.2 ▸ rank_mono hQsub
    exact le_antisymm hle hge
  rcases hL with ⟨a, b, hab, rfl⟩
  have hL_im : IsLine (line a.1 b.1) := ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩
  have hLP_im : line a.1 b.1 ⊆ Subtype.val '' P := by
    rw [← val_image_line_of_isFlat hF a b]; exact image_mono hLP
  rcases hPlay (Subtype.val '' P) (line a.1 b.1) hP_im hL_im hLP_im x.1
      ⟨⟨x, hxP, rfl⟩, hxL⟩ with ⟨Λ, ⟨hΛ, hxΛ, hΛsub⟩, huniq⟩
  rcases hΛ with ⟨u, v, huv, rfl⟩
  have huF : u ∈ F := let ⟨w, _, hw⟩ := (hΛsub (refl_left u v)).1; hw ▸ w.2
  have hvF : v ∈ F := let ⟨w, _, hw⟩ := (hΛsub (refl_right u v)).1; hw ▸ w.2
  refine ⟨line (⟨u, huF⟩ : F) ⟨v, hvF⟩, ⟨⟨⟨u, huF⟩, ⟨v, hvF⟩, fun h => huv (congrArg Subtype.val h),
    rfl⟩, hxΛ, fun t ht => ?_⟩, ?_⟩
  · have ht' := hΛsub ht
    rcases ht'.1 with ⟨w, hwP, hw⟩
    exact ⟨Subtype.ext hw ▸ hwP, ht'.2⟩
  · rintro Λ' ⟨hΛ', hxΛ', hΛ'sub⟩
    rcases hΛ' with ⟨p, q, hpq, rfl⟩
    have hEq : line p.1 q.1 = line u v :=
      huniq (line p.1 q.1) ⟨⟨p.1, q.1, fun h => hpq (Subtype.ext h), rfl⟩, hxΛ', fun t ht => by
        have htF : t ∈ F := hF p.1 p.2 q.1 q.2 ht
        have ht' := hΛ'sub (a := ⟨t, htF⟩) ht
        exact ⟨⟨⟨t, htF⟩, ht'.1, rfl⟩, ht'.2⟩⟩
    ext t; exact Set.ext_iff.mp hEq t.1

private lemma isKRegular_three_of_forall_isPlane_proj_or_playfair (h3 : IsLong X 3)
    (hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P) :
    IsKRegular X 3 := by
  intro A hA o ho p hp
  by_cases hA2 : #A < 2
  · exact isKRegular_two A hA2 o ho p hp
  push Not at hA2
  rcases exists_pair_eq_of_two_le_mk_lt_three hA2 hA with ⟨a₁, a₂, ha₁₂, rfl⟩
  have hL : IsLine (line a₁ a₂) := ⟨a₁, a₂, ha₁₂, rfl⟩
  have hpL : p ∉ line a₁ a₂ := by rwa [← flatHull_pair]
  set P : Set X := flatHull (insert p (line a₁ a₂))
  have hP : IsPlane P := isPlane_flatHull_insert hL hpL
  have h3RegP : IsKRegular P 3 := by
    rcases hPlanes P hP with hProj | hPlay
    · exact isRegular_iff_forall_isKRegular.mp
        (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProj)) 3
    · exact (isKRegular_iff_isKProregular_of_isLong_three
        (isLong_subliner_of_isFlat hP.1 h3) 3).mpr
        (isKProregular_three_of_isProclus (isProclus_of_isPlayfair hPlay))
  have ha₁P : a₁ ∈ P := subset_flatHull _ (Or.inr (refl_left a₁ a₂))
  have ha₂P : a₂ ∈ P := subset_flatHull _ (Or.inr (refl_right a₁ a₂))
  have hoP : o ∈ P := subset_flatHull _ (Or.inr (flatHull_pair a₁ a₂ ▸ ho))
  have hpP : p ∈ P := subset_flatHull _ (Or.inl rfl)
  have ho_line : o ∈ line a₁ a₂ := flatHull_pair a₁ a₂ ▸ ho
  have hsubP := h3RegP ({⟨a₁, ha₁P⟩, ⟨a₂, ha₂P⟩} : Set P)
    (lt_of_le_of_lt (mk_pair_le_two _ _) (by norm_num))
    ⟨o, hoP⟩ (by rw [flatHull_pair]; exact ho_line)
    ⟨p, hpP⟩ (by rw [flatHull_pair]; exact hpL)
  rw [← flatHull_insert_flatHull]
  apply Subset.antisymm _ (lineUnion_line_subset_flatHull_insert ho)
  intro z hz
  have hzP : z ∈ P := by
    rw [flatHull_pair] at hz; exact hz
  have hz_in : (⟨z, hzP⟩ : P) ∈ flatHull (insert (⟨p, hpP⟩ : P)
    ({⟨a₁, ha₁P⟩, ⟨a₂, ha₂P⟩} : Set P)) := by
    have hF' : IsFlat {t : X | ∃ ht : t ∈ P, (⟨t, ht⟩ : P) ∈
        flatHull (insert (⟨p, hpP⟩ : P) ({⟨a₁, ha₁P⟩, ⟨a₂, ha₂P⟩} : Set P))} := by
      rintro u ⟨huP, hu⟩ v ⟨hvP, hv⟩ w hw
      have hwP : w ∈ P := hP.1 u huP v hvP hw
      exact ⟨hwP, isFlat_flatHull _ ⟨u, huP⟩ hu ⟨v, hvP⟩ hv hw⟩
    have hsub : P ⊆ {t : X | ∃ ht : t ∈ P, (⟨t, ht⟩ : P) ∈
        flatHull (insert (⟨p, hpP⟩ : P) ({⟨a₁, ha₁P⟩, ⟨a₂, ha₂P⟩} : Set P))} :=
      flatHull_minimal hF' (insert_subset ⟨hpP, subset_flatHull _ (Or.inl rfl)⟩
        (hF' a₁ ⟨ha₁P, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
             a₂ ⟨ha₂P, subset_flatHull _ (Or.inr (Or.inr rfl))⟩))
    exact (hsub hzP).2
  rw [hsubP] at hz_in
  rcases mem_lineUnion.mp hz_in with ⟨u, hu, v, hv, hzv⟩
  rw [flatHull_pair] at hu ⊢
  exact mem_lineUnion.mpr ⟨u.1, hu, v.1, hv, hzv⟩

private lemma isProjective_plane_iff_inter_nonempty {P : Set X} (hP : IsPlane P)
    (h3Rk : IsKRanked X 3) :
    IsProjective P ↔
      ∀ L₁ L₂ : Set X, IsLine L₁ → IsLine L₂ → L₁ ⊆ P → L₂ ⊆ P → (L₁ ∩ L₂).Nonempty := by
  have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
  have hrankP : rank (Set.univ : Set P) = 3 := by
    rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
  constructor
  · rintro hProj L₁ L₂ ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩ h₁P h₂P
    have haP : a ∈ P := h₁P (refl_left a b)
    have hbP : b ∈ P := h₁P (refl_right a b)
    have hcP : c ∈ P := h₂P (refl_left c d)
    have hdP : d ∈ P := h₂P (refl_right c d)
    rcases hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hrankP⟩
        ⟨⟨a, haP⟩, ⟨b, hbP⟩, fun h => hab (congrArg Subtype.val h), rfl⟩
        ⟨⟨c, hcP⟩, ⟨d, hdP⟩, fun h => hcd (congrArg Subtype.val h), rfl⟩
        (subset_univ _) (subset_univ _) with ⟨w, hw1, hw2⟩
    exact ⟨w.1, hw1, hw2⟩
  · intro hall
    rw [← isKParallel_zero_iff_isProjective]
    intro Q L hQ hL hLQ x ⟨hxQ, hxL⟩
    rw [Cardinal.mk_eq_zero_iff, isEmpty_iff]
    rintro ⟨Λ, hΛ, hxΛ, hΛsub⟩
    rcases hL with ⟨a, b, hab, rfl⟩
    rcases hΛ with ⟨c, d, hcd, rfl⟩
    rcases hall (line a.1 b.1) (line c.1 d.1)
        ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩
        ⟨c.1, d.1, fun h => hcd (Subtype.ext h), rfl⟩
        (hP.1 a.1 a.2 b.1 b.2) (hP.1 c.1 c.2 d.1 d.2) with ⟨w, hw1, hw2⟩
    have hwP : w ∈ P := hP.1 a.1 a.2 b.1 b.2 hw1
    exact (hΛsub (a := ⟨w, hwP⟩) hw2).2 hw1

private lemma isProjective_iff_forall_isPlane_isProjective (h3Rk : IsKRanked X 3) :
    IsProjective X ↔ ∀ P : Set X, IsPlane P → IsProjective P := by
  constructor
  · exact fun hProj P hP => hProj.subliner hP.1
  · intro hall
    rw [← isKParallel_zero_iff_isProjective]
    intro P L hP hL hLP x ⟨hxP, hxL⟩
    rw [Cardinal.mk_eq_zero_iff, isEmpty_iff]
    rintro ⟨Λ, hΛ, _, hΛsub⟩
    rcases (isProjective_plane_iff_inter_nonempty hP h3Rk).mp (hall P hP) L Λ hL hΛ hLP
        (fun _ h => (hΛsub h).1) with ⟨w, hwL, hwΛ⟩
    exact (hΛsub hwΛ).2 hwL

private lemma isPlayfair_iff_forall_isPlane_isPlayfair (h3Rk : IsKRanked X 3) :
    IsPlayfair X ↔ ∀ P : Set X, IsPlane P → IsPlayfair P := by
  constructor
  · exact fun hPlay P hP => isPlayfair_subliner hP.1 hPlay
  · intro hall P L hP hL hLP x ⟨hxP, hxL⟩
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hrankP : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
    rcases hL with ⟨a, b, hab, rfl⟩
    have haP : a ∈ P := hLP (refl_left a b)
    have hbP : b ∈ P := hLP (refl_right a b)
    rcases hall P hP Set.univ (line (⟨a, haP⟩ : P) ⟨b, hbP⟩) ⟨isFlat_univ, hrankP⟩
        ⟨⟨a, haP⟩, ⟨b, hbP⟩, fun h => hab (congrArg Subtype.val h), rfl⟩
        (subset_univ _) ⟨x, hxP⟩ ⟨trivial, hxL⟩ with ⟨Λ, ⟨hΛ, hxΛ, hΛsub⟩, huniq⟩
    rcases hΛ with ⟨u, v, huv, rfl⟩
    refine ⟨line u.1 v.1, ⟨⟨u.1, v.1, fun h => huv (Subtype.ext h), rfl⟩, hxΛ, fun t ht => ?_⟩,
      ?_⟩
    · have htP : t ∈ P := hP.1 u.1 u.2 v.1 v.2 ht
      exact ⟨htP, (hΛsub (a := ⟨t, htP⟩) ht).2⟩
    · rintro Λ' ⟨⟨p, q, hpq, rfl⟩, hxΛ', hΛ'sub⟩
      have hpP : p ∈ P := (hΛ'sub (refl_left p q)).1
      have hqP : q ∈ P := (hΛ'sub (refl_right p q)).1
      have hEq := huniq (line (⟨p, hpP⟩ : P) ⟨q, hqP⟩)
        ⟨⟨⟨p, hpP⟩, ⟨q, hqP⟩, fun h => hpq (congrArg Subtype.val h), rfl⟩, hxΛ',
          fun t ht => ⟨trivial, (hΛ'sub ht).2⟩⟩
      ext t
      constructor
      · intro ht
        have htP : t ∈ P := (hΛ'sub ht).1
        have : (⟨t, htP⟩ : P) ∈ line u v := hEq ▸ ht
        exact this
      · intro ht
        have htP : t ∈ P := hP.1 u.1 u.2 v.1 v.2 ht
        have : (⟨t, htP⟩ : P) ∈ line (⟨p, hpP⟩ : P) ⟨q, hqP⟩ := hEq.symm ▸ ht
        exact this

/-! ### Lemma 4.6.2 -/

/-- **Lemma 4.6.2**: If a `3`-ranked liner `X` is not projective but contains a projective
plane, then `X` contains a projective plane `P` and a non-projective plane `A` such that
`P ∩ A` is a line. -/
theorem exists_projective_and_nonprojective_plane_inter_line (h3Rk : IsKRanked X 3)
    (hNotProj : ¬ IsProjective X) {P : Set X} (hP : IsPlane P) (hPproj : IsProjective P) :
    ∃ P' A' : Set X, IsPlane P' ∧ IsPlane A' ∧ IsProjective P' ∧ ¬ IsProjective A' ∧
      IsLine (P' ∩ A') := by
  have hExA : ∃ A : Set X, IsPlane A ∧ ¬ IsProjective A := by
    by_contra h; push Not at h
    exact hNotProj ((isProjective_iff_forall_isPlane_isProjective h3Rk).mpr h)
  rcases hExA with ⟨A, hA, hA_not⟩
  have hAP_ne : A ≠ P := fun h => hA_not (h ▸ hPproj)
  have hinter_line_of_two : ∀ {Q₁ Q₂ : Set X}, IsPlane Q₁ → IsPlane Q₂ → Q₁ ≠ Q₂ →
      ∀ x ∈ Q₁ ∩ Q₂, ∀ y ∈ Q₁ ∩ Q₂, x ≠ y → Q₁ ∩ Q₂ = line x y := by
    intro Q₁ Q₂ hQ₁ hQ₂ hne x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ hxy
    apply Subset.antisymm _ (subset_inter (hQ₁.1 x hx₁ y hy₁) (hQ₂.1 x hx₂ y hy₂))
    intro z ⟨hz₁, hz₂⟩
    by_contra hz_xy
    have h1 : Q₁ = flatHull ({x, y, z} : Set X) :=
      plane_eq_flatHull_triple h3Rk hQ₁ hx₁ hy₁ hxy hz₁ hz_xy
    have h2 : Q₂ = flatHull ({x, y, z} : Set X) :=
      plane_eq_flatHull_triple h3Rk hQ₂ hx₂ hy₂ hxy hz₂ hz_xy
    exact hne (h1.trans h2.symm)
  by_cases hAP2 : ∃ x ∈ A ∩ P, ∃ y ∈ A ∩ P, x ≠ y
  · rcases hAP2 with ⟨x, hx, y, hy, hxy⟩
    exact ⟨P, A, hP, hA, hPproj, hA_not,
      ⟨x, y, hxy, by rw [inter_comm, hinter_line_of_two hA hP hAP_ne x hx y hy hxy]⟩⟩
  push Not at hAP2
  -- A ∩ P is subsingleton; choose a, b ∈ A with a ≠ b and A ∩ P ⊆ {a}, and p ∈ P \ A
  have hp_ex : ∃ p ∈ P, p ∉ A := by
    by_contra h; push Not at h
    exact hAP_ne (h3Rk P A hP.1 hA.1 h (hP.2.trans hA.2.symm)
      (hP.2 ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hP.2)).symm
  rcases hp_ex with ⟨p, hpP, hpA⟩
  rcases exists_line_and_point_not_mem_of_isPlane hA with ⟨_, ⟨u, v, huv, rfl⟩, hLA, _, _, _⟩
  have hab_ex : ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ A ∩ P ⊆ {a} := by
    rcases (A ∩ P).eq_empty_or_nonempty with hEmpty | ⟨a, haA, haP⟩
    · exact ⟨u, hLA (refl_left u v), v, hLA (refl_right u v), huv, hEmpty ▸ empty_subset _⟩
    · have hb_ex : ∃ b ∈ A, a ≠ b := by
        by_cases hau : a = u
        · exact ⟨v, hLA (refl_right u v), hau ▸ huv⟩
        · exact ⟨u, hLA (refl_left u v), hau⟩
      rcases hb_ex with ⟨b, hbA, hab⟩
      exact ⟨a, haA, b, hbA, hab, fun z hz => hAP2 z hz a ⟨haA, haP⟩⟩
  rcases hab_ex with ⟨a, haA, b, hbA, hab, hAP_sub⟩
  have hb_not_P : b ∉ P := fun hbP => hab (hAP_sub ⟨hbA, hbP⟩).symm
  have hp_not_ab : p ∉ line a b := fun h => hpA (hA.1 a haA b hbA h)
  set B : Set X := flatHull (insert p (line a b))
  have hB : IsPlane B := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hp_not_ab
  have haB : a ∈ B := subset_flatHull _ (Or.inr (refl_left a b))
  have hbB : b ∈ B := subset_flatHull _ (Or.inr (refl_right a b))
  have hpB : p ∈ B := subset_flatHull _ (Or.inl rfl)
  have hAB_ne : A ≠ B := fun h => hpA (h ▸ hpB)
  by_cases hBproj : IsProjective B
  · exact ⟨B, A, hB, hA, hBproj, hA_not,
      ⟨a, b, hab, by rw [inter_comm, hinter_line_of_two hA hB hAB_ne a
      ⟨haA, haB⟩ b ⟨hbA, hbB⟩ hab]⟩⟩
  have hBP_ne : B ≠ P := fun h => hb_not_P (h ▸ hbB)
  by_cases hBP2 : ∃ x ∈ B ∩ P, ∃ y ∈ B ∩ P, x ≠ y
  · rcases hBP2 with ⟨x, hx, y, hy, hxy⟩
    exact ⟨P, B, hP, hB, hPproj, hBproj,
      ⟨x, y, hxy, by rw [inter_comm, hinter_line_of_two hB hP hBP_ne x hx y hy hxy]⟩⟩
  push Not at hBP2
  have hc_ex : ∃ c ∈ P, c ∉ B := by
    by_contra h; push Not at h
    exact hBP_ne (h3Rk P B hP.1 hB.1 h (hP.2.trans hB.2.symm)
      (hP.2 ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hP.2)).symm
  rcases hc_ex with ⟨c, hcP, hcB⟩
  have hbp : b ≠ p := fun h => hpA (h ▸ hbA)
  have hpc : p ≠ c := fun h => hcB (h ▸ hpB)
  have hc_not_bp : c ∉ line b p := fun h => hcB (hB.1 b hbB p hpB h)
  set C : Set X := flatHull (insert c (line b p))
  have hC : IsPlane C := isPlane_flatHull_insert ⟨b, p, hbp, rfl⟩ hc_not_bp
  have hbC : b ∈ C := subset_flatHull _ (Or.inr (refl_left b p))
  have hpC : p ∈ C := subset_flatHull _ (Or.inr (refl_right b p))
  have hcC : c ∈ C := subset_flatHull _ (Or.inl rfl)
  have hBC_ne : B ≠ C := fun h => hcB (h ▸ hcC)
  have hCP_ne : C ≠ P := fun h => hb_not_P (h ▸ hbC)
  by_cases hCproj : IsProjective C
  · exact ⟨C, B, hC, hB, hCproj, hBproj,
      ⟨b, p, hbp, by rw [inter_comm, hinter_line_of_two hB hC hBC_ne b
      ⟨hbB, hbC⟩ p ⟨hpB, hpC⟩ hbp]⟩⟩
  · exact ⟨P, C, hP, hC, hPproj, hCproj,
      ⟨p, c, hpc, by rw [inter_comm, hinter_line_of_two hC hP hCP_ne p
      ⟨hpC, hpP⟩ c ⟨hcC, hcP⟩ hpc]⟩⟩

/-! ### Lemma 4.6.3 -/

/-- **Lemma 4.6.3**: Let `X` be a `3`-long liner such that every plane in `X` is projective
or Playfair. If `X` is neither projective nor Playfair, then `X` is Steiner. -/
theorem isSteiner_of_planes_proj_or_playfair_of_not (h3 : IsLong X 3)
    (hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P)
    (hNotProj : ¬ IsProjective X) (hNotPlay : ¬ IsPlayfair X) :
    IsSteiner X := by
  have h3Reg : IsKRegular X 3 := isKRegular_three_of_forall_isPlane_proj_or_playfair h3 hPlanes
  have h3Rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  have hBal2 : IsKBalanced X 2 := by
    rw [isKBalanced_two_iff_forall_isPlane_isKBalanced_two]
    intro P hP
    rcases hPlanes P hP with hProj | hPlay
    · exact isKBalanced_two_of_isLong_three_and_isProjective
        (isLong_subliner_of_isFlat hP.1 h3) hProj
    · exact isKBalanced_two_of_isAffine
        (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay))
  rcases hBal2 with ⟨μ, hμ⟩
  by_contra hNotS
  have h4 : IsLong X 4 := by
    intro L hL
    have hL3 : (3 : Cardinal.{u}) ≤ μ := hμ.mk_line hL ▸ h3 L hL
    have hne3 : μ ≠ 3 := fun h => hNotS (show IsKBalancedWith X 2 3 from h ▸ hμ)
    rw [hμ.mk_line hL]
    have h : ((3 : ℕ) : Cardinal.{u}) + 1 ≤ μ :=
      cardinal_add_one_le_of_lt Cardinal.natCast_lt_aleph0
        (by simpa using lt_of_le_of_ne hL3 hne3.symm)
    norm_num at h
    exact h
  have hExP : ∃ P : Set X, IsPlane P ∧ IsProjective P := by
    by_contra h; push Not at h
    exact hNotPlay ((isPlayfair_iff_forall_isPlane_isPlayfair h3Rk).mpr fun P hP =>
      (hPlanes P hP).resolve_left (h P hP))
  rcases hExP with ⟨P₀, hP₀, hP₀proj⟩
  rcases exists_projective_and_nonprojective_plane_inter_line h3Rk hNotProj hP₀ hP₀proj with
    ⟨P, A, hP, hA, hPproj, hAnot, hPA_line⟩
  have hAplay : IsPlayfair A := (hPlanes A hA).resolve_left hAnot
  set L : Set X := P ∩ A
  have hLP : L ⊆ P := inter_subset_left
  have hLA : L ⊆ A := inter_subset_right
  -- L' ⊆ A disjoint from L
  rcases exists_line_and_point_not_mem_of_isPlane hA with ⟨_, _, _, q₀, hq₀A, _⟩
  have hEx_notL : ∃ q ∈ A, q ∉ L := by
    by_contra h; push Not at h
    have hEq : L = A := Subset.antisymm hLA h
    rw [← hEq] at hA
    have h2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hPA_line).2
    rw [hA.2] at h2; norm_num at h2
  rcases hEx_notL with ⟨q, hqA, hqL⟩
  have hA_par : ∃ L' : Set X, IsLine L' ∧ L' ⊆ A ∧ Disjoint L L' := by
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hrankA : rank (Set.univ : Set A) = 3 := by
      rw [rank_univ_subliner_of_isFlat hA.1 (hA.2 ▸ hEx3), hA.2]
    rcases hPA_line with ⟨u, v, huv, hL_eq⟩
    have huA : u ∈ A := hLA (hL_eq ▸ refl_left u v)
    have hvA : v ∈ A := hLA (hL_eq ▸ refl_right u v)
    rcases hAplay Set.univ (line (⟨u, huA⟩ : A) ⟨v, hvA⟩) ⟨isFlat_univ, hrankA⟩
        ⟨⟨u, huA⟩, ⟨v, hvA⟩, fun h => huv (congrArg Subtype.val h), rfl⟩
        (subset_univ _) ⟨q, hqA⟩ ⟨trivial, show q ∉ line u v from hL_eq ▸ hqL⟩ with
      ⟨Λ, ⟨⟨r, s, hrs, rfl⟩, _, hΛsub⟩, _⟩
    refine ⟨line r.1 s.1, ⟨r.1, s.1, fun h => hrs (Subtype.ext h), rfl⟩, hA.1 r.1 r.2 s.1 s.2, ?_⟩
    rw [Set.disjoint_left]
    intro w hwL hwΛ
    have hwA : w ∈ A := hLA hwL
    exact (hΛsub (a := ⟨w, hwA⟩) hwΛ).2 (show w ∈ line u v from hL_eq ▸ hwL)
  rcases hA_par with ⟨L', hL', hL'A, hLL'⟩
  rcases hPA_line.exists_two_ne with ⟨lam, hlamL, x, hxL, hlamx⟩
  rcases h3.exists_third_point hlamx with ⟨y, hy_lx, hylam, hyx⟩
  have hyL : y ∈ L := isFlat_of_isLine hPA_line lam hlamL x hxL hy_lx
  rcases hL'.exists_two_ne with ⟨lam', hlam'L', _, _, _⟩
  have hlam_ne_lam' : lam ≠ lam' := fun h => Set.disjoint_left.mp hLL' hlamL (h ▸ hlam'L')
  rcases h3.exists_third_point hlam_ne_lam' with ⟨a, ha_ll', halam, halam'⟩
  have haA : a ∈ A := hA.1 lam (hLA hlamL) lam' (hL'A hlam'L') ha_ll'
  have ha_not_L : a ∉ L := fun haL =>
    Set.disjoint_left.mp hLL'
      (isFlat_of_isLine hPA_line lam hlamL a haL (mem_line_right_of_mem ha_ll' halam.symm))
      hlam'L'
  have ha_not_L' : a ∉ L' := fun haL' =>
    Set.disjoint_left.mp hLL' hlamL
      (isFlat_of_isLine hL' lam' hlam'L' a haL' (mem_line_left_of_mem ha_ll' halam'.symm))
  -- Choose p ∈ P \ L
  have hp_ex : ∃ p ∈ P, p ∉ L := by
    by_contra h; push Not at h
    have hEq : L = P := Subset.antisymm hLP h
    rw [← hEq] at hP
    have h2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hPA_line).2
    rw [hP.2] at h2; norm_num at h2
  rcases hp_ex with ⟨p, hpP, hpL⟩
  have hp_not_A : p ∉ A := fun hpA => hpL ⟨hpP, hpA⟩
  have hax : a ≠ x := fun h => ha_not_L (h ▸ hxL)
  have hay : a ≠ y := fun h => ha_not_L (h ▸ hyL)
  -- x' ∈ L' ∩ line a x and y' ∈ L' ∩ line a y via Proclus postulate in A
  have hProclusA : IsProclus A := isProclus_of_isPlayfair hAplay
  have hEx_inter_L' : ∀ w ∈ L, ∃ w' ∈ L', w' ∈ line a w := by
    intro w hwL
    have haw : a ≠ w := fun h => ha_not_L (h ▸ hwL)
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hrankA : rank (Set.univ : Set A) = 3 := by
      rw [rank_univ_subliner_of_isFlat hA.1 (hA.2 ▸ hEx3), hA.2]
    rcases hPA_line with ⟨u₁, u₂, hu12, hLeq⟩
    rcases hL' with ⟨v₁, v₂, hv12, hL'eq⟩
    have hu1A : u₁ ∈ A := hLA (hLeq ▸ refl_left u₁ u₂)
    have hu2A : u₂ ∈ A := hLA (hLeq ▸ refl_right u₁ u₂)
    have hv1A : v₁ ∈ A := hL'A (hL'eq ▸ refl_left v₁ v₂)
    have hv2A : v₂ ∈ A := hL'A (hL'eq ▸ refl_right v₁ v₂)
    have hinter : ∃! o : A, o ∈ line (⟨a, haA⟩ : A) ⟨w, hLA hwL⟩ ∩
        line (⟨u₁, hu1A⟩ : A) ⟨u₂, hu2A⟩ := by
      refine ⟨⟨w, hLA hwL⟩, ⟨refl_right _ _, show w ∈ line u₁ u₂ from hLeq ▸ hwL⟩,
        fun o ⟨ho1, ho2⟩ => ?_⟩
      by_contra how
      have how' : o.1 ≠ w := fun h => how (Subtype.ext h)
      have ho1' : o.1 ∈ line a w := ho1
      have ho2' : o.1 ∈ line u₁ u₂ := ho2
      have hline : line o.1 w = L := hLeq.symm ▸ line_eq_of_mem ho2' (hLeq ▸ hwL) how'
      exact ha_not_L (hline ▸ line_eq_of_mem ho1' (refl_right a w) how' ▸ refl_left a w)
    rcases proclus_postulate hProclusA ⟨isFlat_univ, hrankA⟩
        ⟨⟨u₁, hu1A⟩, ⟨u₂, hu2A⟩, fun h => hu12 (congrArg Subtype.val h), rfl⟩
        ⟨⟨v₁, hv1A⟩, ⟨v₂, hv2A⟩, fun h => hv12 (congrArg Subtype.val h), rfl⟩
        ⟨⟨a, haA⟩, ⟨w, hLA hwL⟩, fun h => haw (congrArg Subtype.val h), rfl⟩
        (subset_univ _) (subset_univ _) (subset_univ _)
        (Set.disjoint_left.mpr fun t ht1 ht2 =>
          Set.disjoint_left.mp hLL'
            (hLeq.symm ▸ (show t.1 ∈ line u₁ u₂ from ht1))
            (hL'eq.symm ▸ (show t.1 ∈ line v₁ v₂ from ht2)))
        hinter with ⟨w', ⟨hw'1, hw'2⟩, _⟩
    exact ⟨w'.1, hL'eq.symm ▸ (show w'.1 ∈ line v₁ v₂ from hw'2), hw'1⟩
  rcases hEx_inter_L' x hxL with ⟨x', hx'L', hx'_ax⟩
  rcases hEx_inter_L' y hyL with ⟨y', hy'L', hy'_ay⟩
  -- For any w ∈ L and w' ∈ L' ∩ line a w, find v ∈ line a p \ {a, p}
  -- with (line w' v ∩ line w p).Nonempty
  have hap : a ≠ p := fun h => hp_not_A (h ▸ haA)
  have hp_not_ax : p ∉ line a x := fun h => hp_not_A (hA.1 a haA x (hLA hxL) h)
  have hEx_vz : ∀ {w w' : X}, w ∈ L → w' ∈ L' → w' ∈ line a w →
      ∃ v ∈ line a p, v ≠ a ∧ v ≠ p ∧ ∃ z ∈ line w' v ∩ line w p, z ≠ p := by
    intro w w' hwL hw'L' hw'_aw
    have haw : a ≠ w := fun h => ha_not_L (h ▸ hwL)
    have hp_not_aw : p ∉ line a w := fun h => hp_not_A (hA.1 a haA w (hLA hwL) h)
    set Q : Set X := flatHull (insert p (line a w))
    have hQ : IsPlane Q := isPlane_flatHull_insert ⟨a, w, haw, rfl⟩ hp_not_aw
    have hProQ : IsProaffine Q := by
      rcases hPlanes Q hQ with hProj | hPlay
      · exact isProaffine_of_isProjective hProj
      · exact isProaffine_of_isAffine
          (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay))
    have haQ : a ∈ Q := subset_flatHull _ (Or.inr (refl_left a w))
    have hwQ : w ∈ Q := subset_flatHull _ (Or.inr (refl_right a w))
    have hpQ : p ∈ Q := subset_flatHull _ (Or.inl rfl)
    have hw'Q : w' ∈ Q := subset_flatHull _ (Or.inr hw'_aw)
    have hw'_not_wp : w' ∉ line w p := fun h => by
      have hw'P : w' ∈ P := hP.1 w (hLP hwL) p hpP h
      exact Set.disjoint_left.mp hLL' ⟨hw'P, hL'A hw'L'⟩ hw'L'
    rcases hProQ ⟨p, hpQ⟩ ⟨w, hwQ⟩ ⟨a, haQ⟩ ⟨w', hw'Q⟩
        ⟨show w' ∈ line w a from line_comm a w ▸ hw'_aw,
         show w' ∉ line p w from line_comm w p ▸ hw'_not_wp⟩ with
      ⟨u₀, _, hall⟩
    have h4ap : (4 : Cardinal.{u}) ≤ #(line a p) := h4 (line a p) ⟨a, p, hap, rfl⟩
    have hEx_v : ∃ v ∈ line a p, v ≠ a ∧ v ≠ p ∧ v ≠ u₀.1 := by
      by_contra h; push Not at h
      have hsub : line a p ⊆ ({a, p, u₀.1} : Set X) := fun t ht => by
        by_cases hta : t = a; · exact Or.inl hta
        by_cases htp : t = p; · exact Or.inr (Or.inl htp)
        exact Or.inr (Or.inr (h t ht hta htp))
      exact not_lt_of_ge
        (h4ap.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_triple_le_three a p u₀.1)))
        (by norm_num)
    rcases hEx_v with ⟨v, hv_ap, hva, hvp, hvu₀⟩
    have hvQ : v ∈ Q := hQ.1 a haQ p hpQ hv_ap
    rcases hall ⟨v, hvQ⟩ ⟨show v ∈ line p a from line_comm a p ▸ hv_ap,
        fun h => hvu₀ (congrArg Subtype.val h)⟩ with
      ⟨z, hz1, hz2⟩
    have hzp : z.1 ≠ p := by
      intro h
      have hp_vw' : p ∈ line v w' := h ▸ hz1
      have hline : line a p = line v w' :=
        (line_eq_of_mem hv_ap (refl_right a p) hvp).symm.trans
          (line_eq_of_mem (refl_left v w') hp_vw' hvp)
      have hw'_ap : w' ∈ line a p := hline ▸ refl_right v w'
      have hline2 : line a w = line a p :=
        (line_eq_of_mem (refl_left a w) hw'_aw (fun h0 => ha_not_L' (h0 ▸ hw'L'))).symm.trans
          (line_eq_of_mem (refl_left a p) hw'_ap (fun h0 => ha_not_L' (h0 ▸ hw'L')))
      exact hp_not_aw (hline2 ▸ refl_right a p)
    exact ⟨v, hv_ap, hva, hvp, z.1,
      ⟨line_comm v w' ▸ (show z.1 ∈ line v w' from hz1),
       line_comm p w ▸ (show z.1 ∈ line p w from hz2)⟩, hzp⟩
  rcases hEx_vz hxL hx'L' hx'_ax with ⟨v, hv_ap, hva, hvp, z, ⟨hz_x'v, hz_xp⟩, hzp⟩
  rcases hEx_vz hyL hy'L' hy'_ay with ⟨v', hv'_ap, hv'a, hv'p, z', ⟨hz'_y'v', hz'_yp⟩, hz'p⟩
  have hv_not_A : v ∉ A := fun hvA =>
    hp_not_A (hA.1 a haA v hvA (mem_line_right_of_mem hv_ap hva.symm))
  have hv'_not_A : v' ∉ A := fun hv'A =>
    hp_not_A (hA.1 a haA v' hv'A (mem_line_right_of_mem hv'_ap hv'a.symm))
  -- Key claim: for any v₀ ∈ line a p \ {a, p} and z₀ ∈ line w' v₀ ∩ line w p with w' ∈ L',
  -- line lam' v₀ ∩ line lam p = ∅
  have hdisj_lam : ∀ {v₀ z₀ w w' : X}, v₀ ∈ line a p → v₀ ≠ a → v₀ ≠ p →
      w ∈ L → w' ∈ L' → w' ≠ lam' → z₀ ∈ line w' v₀ → z₀ ∈ line w p →
      line lam' v₀ ∩ line lam p = ∅ := by
    intro v₀ z₀ w w' hv₀_ap hv₀a hv₀p hwL hw'L' hw'lam' hz₀_w'v₀ hz₀_wp
    have hv₀_not_A : v₀ ∉ A := fun h =>
      hp_not_A (hA.1 a haA v₀ h (mem_line_right_of_mem hv₀_ap hv₀a.symm))
    have hv₀_not_L' : v₀ ∉ L' := fun h => hv₀_not_A (hL'A h)
    set P₀ : Set X := flatHull (insert v₀ L')
    have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hL' hv₀_not_L'
    have hL'P₀ : L' ⊆ P₀ := Subset.trans (subset_insert v₀ L') (subset_flatHull _)
    have hv₀P₀ : v₀ ∈ P₀ := subset_flatHull _ (Or.inl rfl)
    have hz₀P₀ : z₀ ∈ P₀ := hP₀.1 w' (hL'P₀ hw'L') v₀ hv₀P₀ hz₀_w'v₀
    have hz₀P : z₀ ∈ P := hP.1 w (hLP hwL) p hpP hz₀_wp
    ext q; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hq_l'v₀, hq_lp⟩
    have hqP₀ : q ∈ P₀ := hP₀.1 lam' (hL'P₀ hlam'L') v₀ hv₀P₀ hq_l'v₀
    have hqP : q ∈ P := hP.1 lam (hLP hlamL) p hpP hq_lp
    have hqz₀ : q ≠ z₀ := by
      intro h; subst h
      have hq_not_v₀ : q ≠ v₀ := fun hv =>
        hp_not_A (hP.1 lam (hLP hlamL) p hpP hq_lp |> fun _ =>
          have : v₀ ∈ P := hv ▸ hqP
          have hline : line a p = line v₀ p := (line_eq_of_mem hv₀_ap (refl_right a p) hv₀p).symm
          have haP : a ∈ P := hP.1 v₀ this p hpP (hline ▸ refl_left a p)
          (ha_not_L ⟨haP, haA⟩).elim)
      have hline : line lam' v₀ = line w' v₀ :=
        (line_eq_of_mem hq_l'v₀ (refl_right lam' v₀) hq_not_v₀).symm.trans
          (line_eq_of_mem hz₀_w'v₀ (refl_right w' v₀) hq_not_v₀)
      have hline2 : line lam' v₀ = L' :=
        (line_eq_of_mem (refl_left lam' v₀) (hline ▸ refl_left w' v₀) hw'lam'.symm).symm.trans
          (hL'.line_eq hlam'L' hw'L' hw'lam'.symm)
      exact hv₀_not_L' (hline2 ▸ refl_right lam' v₀)
    rcases (isProjective_plane_iff_inter_nonempty hP h3Rk).mp hPproj (line q z₀) L
        ⟨q, z₀, hqz₀, rfl⟩ hPA_line (hP.1 q hqP z₀ hz₀P) hLP with ⟨s, hs_qz₀, hsL⟩
    have hsP₀ : s ∈ P₀ := hP₀.1 q hqP₀ z₀ hz₀P₀ hs_qz₀
    have hs_not_L' : s ∉ L' := fun h => Set.disjoint_left.mp hLL' hsL h
    have hAeq : A = flatHull (insert s L') :=
      plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA hL' hL'A (hLA hsL) hs_not_L'
    have hP₀eq : P₀ = flatHull (insert s L') :=
      plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP₀ hL' hL'P₀ hsP₀ hs_not_L'
    exact hv₀_not_A (hAeq ▸ hP₀eq ▸ hv₀P₀)
  have hx'lam' : x' ≠ lam' := by
    intro h
    have hline : line a x = line lam lam' :=
      (line_eq_of_mem (refl_left a x) (h ▸ hx'_ax) halam').symm.trans
        (line_eq_of_mem ha_ll' (refl_right lam lam') halam')
    have hx_ll' : x ∈ line lam lam' := hline ▸ refl_right a x
    exact Set.disjoint_left.mp hLL'
      (isFlat_of_isLine hPA_line lam hlamL x hxL
        (line_eq_of_mem (refl_left lam lam') hx_ll' hlamx ▸ refl_right lam lam')) hlam'L'
  have hy'lam' : y' ≠ lam' := by
    intro h
    have hline : line a y = line lam lam' :=
      (line_eq_of_mem (refl_left a y) (h ▸ hy'_ay) halam').symm.trans
        (line_eq_of_mem ha_ll' (refl_right lam lam') halam')
    have hy_ll' : y ∈ line lam lam' := hline ▸ refl_right a y
    exact Set.disjoint_left.mp hLL'
      (isFlat_of_isLine hPA_line lam hlamL y hyL
        (line_eq_of_mem (refl_left lam lam') hy_ll' hylam.symm ▸ refl_right lam lam')) hlam'L'
  have hv_disj : line lam' v ∩ line lam p = ∅ :=
    hdisj_lam hv_ap hva hvp hxL hx'L' hx'lam' hz_x'v hz_xp
  have hv'_disj : line lam' v' ∩ line lam p = ∅ :=
    hdisj_lam hv'_ap hv'a hv'p hyL hy'L' hy'lam' hz'_y'v' hz'_yp
  -- In plane Q_lam = flatHull (insert p (line a lam)), both line lam' v and line lam' v' are
  -- parallel to line lam p through lam', so v = v'
  have hp_not_alam : p ∉ line a lam := fun h => hp_not_A (hA.1 a haA lam (hLA hlamL) h)
  set Ql : Set X := flatHull (insert p (line a lam))
  have hQl : IsPlane Ql := isPlane_flatHull_insert ⟨a, lam, halam, rfl⟩ hp_not_alam
  have haQl : a ∈ Ql := subset_flatHull _ (Or.inr (refl_left a lam))
  have hlamQl : lam ∈ Ql := subset_flatHull _ (Or.inr (refl_right a lam))
  have hpQl : p ∈ Ql := subset_flatHull _ (Or.inl rfl)
  have hlam'Ql : lam' ∈ Ql :=
    subset_flatHull _ (Or.inr (line_comm lam a ▸ mem_line_right_of_mem ha_ll' halam.symm))
  have hvQl : v ∈ Ql := hQl.1 a haQl p hpQl hv_ap
  have hv'Ql : v' ∈ Ql := hQl.1 a haQl p hpQl hv'_ap
  have hlam_p : lam ≠ p := fun h => hpL (h ▸ hlamL)
  have hlam'_v : lam' ≠ v := fun h => hv_not_A (h ▸ hL'A hlam'L')
  have hlam'_v' : lam' ≠ v' := fun h => hv'_not_A (h ▸ hL'A hlam'L')
  have hQl_not_proj : ¬ IsProjective Ql := fun hProj => by
    rcases (isProjective_plane_iff_inter_nonempty hQl h3Rk).mp hProj (line lam' v) (line lam p)
        ⟨lam', v, hlam'_v, rfl⟩ ⟨lam, p, hlam_p, rfl⟩
        (hQl.1 lam' hlam'Ql v hvQl) (hQl.1 lam hlamQl p hpQl) with ⟨w, hw1, hw2⟩
    exact not_mem_of_inter_eq_empty hv_disj hw1 hw2
  have hQl_play : IsPlayfair Ql := (hPlanes Ql hQl).resolve_left hQl_not_proj
  have hProclusQl : IsProclus Ql := isProclus_of_isPlayfair hQl_play
  have hv_eq_v' : v = v' := by
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hrankQl : rank (Set.univ : Set Ql) = 3 := by
      rw [rank_univ_subliner_of_isFlat hQl.1 (hQl.2 ▸ hEx3), hQl.2]
    have hlam'_not_lp : lam' ∉ line lam p := fun h =>
      not_mem_of_inter_eq_empty hv_disj (refl_left lam' v) h
    have hEq := hProclusQl Set.univ (line (⟨lam, hlamQl⟩ : Ql) ⟨p, hpQl⟩)
      ⟨isFlat_univ, hrankQl⟩ ⟨⟨lam, hlamQl⟩, ⟨p, hpQl⟩, fun h => hlam_p (congrArg Subtype.val h),
        rfl⟩ (subset_univ _) ⟨lam', hlam'Ql⟩ ⟨trivial, hlam'_not_lp⟩
      ⟨⟨⟨lam', hlam'Ql⟩, ⟨v, hvQl⟩, fun h => hlam'_v (congrArg Subtype.val h), rfl⟩,
        refl_left _ _, fun t ht => ⟨trivial, fun h => not_mem_of_inter_eq_empty hv_disj ht h⟩⟩
      ⟨⟨⟨lam', hlam'Ql⟩, ⟨v', hv'Ql⟩, fun h => hlam'_v' (congrArg Subtype.val h), rfl⟩,
        refl_left _ _, fun t ht => ⟨trivial, fun h => not_mem_of_inter_eq_empty hv'_disj ht h⟩⟩
    have hv_in : v ∈ line lam' v' := by
      have : (⟨v, hvQl⟩ : Ql) ∈ line (⟨lam', hlam'Ql⟩ : Ql) ⟨v', hv'Ql⟩ :=
        hEq ▸ refl_right (⟨lam', hlam'Ql⟩ : Ql) ⟨v, hvQl⟩
      exact this
    by_contra hne
    have hline : line a p = line lam' v' :=
      (line_eq_of_mem hv_ap hv'_ap hne).symm.trans (line_eq_of_mem hv_in (refl_right lam' v') hne)
    have hlam'_ap : lam' ∈ line a p := hline ▸ refl_left lam' v'
    exact hp_not_A (hA.1 a haA lam' (hL'A hlam'L')
      (line_eq_of_mem (refl_left a p) hlam'_ap halam' ▸ refl_right a p))
  -- Now z, z' ∈ flatHull (insert v L') ∩ P with z ≠ z', contradiction!
  subst hv_eq_v'
  have hzz' : z ≠ z' := by
    intro h; subst h
    have hline : line x p = line y p :=
      (line_eq_of_mem hz_xp (refl_right x p) hzp).symm.trans
        (line_eq_of_mem hz'_yp (refl_right y p) hzp)
    have hx_yp : x ∈ line y p := hline ▸ refl_left x p
    exact hpL (isFlat_of_isLine hPA_line y hyL x hxL (mem_line_right_of_mem hx_yp hyx))
  have hv_not_L' : v ∉ L' := fun h => hv_not_A (hL'A h)
  set P₀ : Set X := flatHull (insert v L')
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hL' hv_not_L'
  have hL'P₀ : L' ⊆ P₀ := Subset.trans (subset_insert v L') (subset_flatHull _)
  have hvP₀ : v ∈ P₀ := subset_flatHull _ (Or.inl rfl)
  have hzP₀ : z ∈ P₀ := hP₀.1 x' (hL'P₀ hx'L') v hvP₀ hz_x'v
  have hz'P₀ : z' ∈ P₀ := hP₀.1 y' (hL'P₀ hy'L') v hvP₀ hz'_y'v'
  have hzP : z ∈ P := hP.1 x (hLP hxL) p hpP hz_xp
  have hz'P : z' ∈ P := hP.1 y (hLP hyL) p hpP hz'_yp
  rcases (isProjective_plane_iff_inter_nonempty hP h3Rk).mp hPproj (line z z') L
      ⟨z, z', hzz', rfl⟩ hPA_line (hP.1 z hzP z' hz'P) hLP with ⟨t, ht_zz', htL⟩
  have htP₀ : t ∈ P₀ := hP₀.1 z hzP₀ z' hz'P₀ ht_zz'
  have ht_not_L' : t ∉ L' := fun h => Set.disjoint_left.mp hLL' htL h
  have hAeq : A = flatHull (insert t L') :=
    plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA hL' hL'A (hLA htL) ht_not_L'
  have hP₀eq : P₀ = flatHull (insert t L') :=
    plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP₀ hL' hL'P₀ htP₀ ht_not_L'
  exact hv_not_A (hAeq ▸ hP₀eq ▸ hvP₀)

/-! ### Lemmas 4.6.4 and 4.6.5 -/

/-- **Lemma 4.6.4**: In a Steiner liner `X` where every plane is projective or Playfair,
for a plane `P ⊆ X`, the following are equivalent:
(1) `P` is Playfair;
(2) for every line `L ⊆ P` and `a ∈ P`, `midpoint hS a '' L` is a line;
(3) for some line `L ⊆ P` and `a ∈ P \ L`, `midpoint hS a '' L` is a line. -/
theorem plane_isPlayfair_tfae_of_isSteiner (hS : IsSteiner X)
    (hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P)
    {P : Set X} (hP : IsPlane P) :
    List.TFAE
      [ IsPlayfair P
      , ∀ L : Set X, IsLine L → L ⊆ P → ∀ a ∈ P, IsLine (midpoint hS a '' L)
      , ∃ L : Set X, IsLine L ∧ L ⊆ P ∧ ∃ a ∈ P \ L, IsLine (midpoint hS a '' L) ] := by
  have h3Rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular
      (isKProregular_of_isKRegular
        (isKRegular_three_of_forall_isPlane_proj_or_playfair hS.isLong_three hPlanes))).1
  have h12 : IsPlayfair P →
      ∀ L : Set X, IsLine L → L ⊆ P → ∀ a ∈ P, IsLine (midpoint hS a '' L) := by
    rintro hPlay L ⟨u, v, huv, rfl⟩ hLP a haP
    have hSP : IsSteiner P := hS.subliner_two hP.1
    have hHP : IsHall P := isHall_iff_isSteiner_and_isPlayfair.mpr ⟨hSP, hPlay⟩
    have h2 := ((hall_steiner_tfae hSP).out 1 2).mp hHP
    have huP : u ∈ P := hLP (refl_left u v)
    have hvP : v ∈ P := hLP (refl_right u v)
    rcases h2 ⟨a, haP⟩ (line (⟨u, huP⟩ : P) ⟨v, hvP⟩)
        ⟨⟨u, huP⟩, ⟨v, hvP⟩, fun h => huv (congrArg Subtype.val h), rfl⟩ with ⟨p, q, hpq, hEq⟩
    refine ⟨p.1, q.1, fun h => hpq (Subtype.ext h), ?_⟩
    have hmid_val : ∀ x y : P, (midpoint hSP x y).1 = midpoint hS x.1 y.1 := by
      intro x y
      by_cases hxy : x = y
      · subst hxy; rw [midpoint_self, midpoint_self]
      · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
        exact (midpoint_eq_of_mem hS (midpoint_mem_line hSP x y)
          (fun h => midpoint_ne_left hSP hxy (Subtype.ext h))
          (fun h => midpoint_ne_right hSP hxy (Subtype.ext h))).symm
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwP : w ∈ P := hLP hw
      have hz_in : (⟨midpoint hS a w, hP.1 a haP w hwP (midpoint_mem_line hS a w)⟩ : P) ∈
          midpoint hSP ⟨a, haP⟩ '' line (⟨u, huP⟩ : P) ⟨v, hvP⟩ :=
        ⟨⟨w, hwP⟩, hw, Subtype.ext (hmid_val ⟨a, haP⟩ ⟨w, hwP⟩)⟩
      rw [hEq] at hz_in; exact hz_in
    · intro hz
      have hzP : z ∈ P := hP.1 p.1 p.2 q.1 q.2 hz
      have hz_in : (⟨z, hzP⟩ : P) ∈ midpoint hSP ⟨a, haP⟩ '' line (⟨u, huP⟩ : P) ⟨v, hvP⟩ :=
        hEq.symm ▸ hz
      rcases hz_in with ⟨w, hw, hzw⟩
      exact ⟨w.1, hw, (hmid_val ⟨a, haP⟩ w).symm.trans (congrArg Subtype.val hzw)⟩
  have h23 : (∀ L : Set X, IsLine L → L ⊆ P → ∀ a ∈ P, IsLine (midpoint hS a '' L)) →
      ∃ L : Set X, IsLine L ∧ L ⊆ P ∧ ∃ a ∈ P \ L, IsLine (midpoint hS a '' L) := by
    intro h2
    rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, a, haP, haL⟩
    exact ⟨L, hL, hLP, a, ⟨haP, haL⟩, h2 L hL hLP a haP⟩
  have h31 : (∃ L : Set X, IsLine L ∧ L ⊆ P ∧ ∃ a ∈ P \ L, IsLine (midpoint hS a '' L)) →
      IsPlayfair P := by
    rintro ⟨L, hL, hLP, a, ⟨haP, haL⟩, haL_line⟩
    refine (hPlanes P hP).resolve_left fun hProj => ?_
    have haL_subP : midpoint hS a '' L ⊆ P := by
      rintro _ ⟨x, hxL, rfl⟩; exact hP.1 a haP x (hLP hxL) (midpoint_mem_line hS a x)
    rcases (isProjective_plane_iff_inter_nonempty hP h3Rk).mp hProj L (midpoint hS a '' L)
        hL haL_line hLP haL_subP with ⟨w, hwL, x, hxL, haxw⟩
    have ha_eq : midpoint hS x w = a := by
      rw [← haxw, midpoint_comm hS a x, midpoint_invol hS x a]
    exact haL (ha_eq ▸ isFlat_of_isLine hL x hxL w hwL (midpoint_mem_line hS x w))
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 1 := h31
  tfae_finish

/-- **Lemma 4.6.5**: In a Steiner liner `X` where every plane is projective or Playfair,
for any projective plane `P ⊆ X` and `a ∉ P`, the following are equivalent:
(1) `midpoint hS a '' P` is flat;
(2) `midpoint hS a '' P` is a projective plane;
(3) for every line `L ⊆ P`, `midpoint hS a '' L` is a line;
(4) for some line `L ⊆ P`, `midpoint hS a '' L` is a line. -/
theorem midpoint_image_proj_plane_tfae (hS : IsSteiner X)
    (hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P)
    {P : Set X} (hP : IsPlane P) (hPproj : IsProjective P) {a : X} (haP : a ∉ P) :
    List.TFAE
      [ IsFlat (midpoint hS a '' P)
      , IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P)
      , ∀ L : Set X, IsLine L → L ⊆ P → IsLine (midpoint hS a '' L)
      , ∃ L : Set X, IsLine L ∧ L ⊆ P ∧ IsLine (midpoint hS a '' L) ] := by
  have h3Reg : IsKRegular X 3 :=
    isKRegular_three_of_forall_isPlane_proj_or_playfair hS.isLong_three hPlanes
  have h3Rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  have hinj : Function.Injective (midpoint hS a) := fun u v h => by
    rw [← midpoint_invol hS a u, h, midpoint_invol hS a v]
  have hP7 : #P = 7 := by
    have hSP : IsSteiner P := hS.subliner_two hP.1
    have h7 := ((projective_steiner_tfae hSP).out 1 3).mp hPproj
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hrankP : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
    simpa [Cardinal.mk_univ] using h7 Set.univ isFlat_univ hrankP
  have hdisj_aP : Disjoint (midpoint hS a '' P) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, hqP, rfl⟩ hpP
    exact haP (midpoint_invol hS q a ▸
      hP.1 q hqP (midpoint hS a q) hpP (midpoint_comm hS a q ▸ midpoint_mem_line hS q _))
  have h12 : IsFlat (midpoint hS a '' P) →
      IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P) := by
    intro hFlat
    have hcard7 : #(midpoint hS a '' P) = 7 := by rw [Cardinal.mk_image_eq hinj, hP7]
    have hr3 : rank (midpoint hS a '' P) = 3 := by
      have hge3 : (3 : Cardinal.{u}) ≤ rank (midpoint hS a '' P) := by
        by_contra hlt; push Not at hlt
        have hle3 : #(midpoint hS a '' P) ≤ 3 := by
          rcases exists_set_mk_eq_rank (midpoint hS a '' P) with ⟨B, hPB, hBcard⟩
          by_cases hB2 : #B ≤ 2
          · by_cases hB1 : #B ≤ 1
            · rcases B.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
              · rw [flatHull_empty] at hPB
                rw [subset_empty_iff.mp hPB]; simp
              · have hB_eq : B = {u} := by
                  apply Subset.antisymm _ (singleton_subset_iff.mpr hu)
                  intro v hv; by_contra hvu
                  have h2le : (2 : Cardinal.{u}) ≤ #B :=
                    mk_pair_eq_two (Ne.symm hvu) ▸
                      Cardinal.mk_le_mk_of_subset (by rintro t (rfl | rfl) <;> assumption)
                  exact not_lt_of_ge (h2le.trans hB1) (by norm_num)
                rw [hB_eq, flatHull_singleton] at hPB
                exact (Cardinal.mk_le_mk_of_subset hPB).trans (by simp)
            · push Not at hB1
              have h2le : (2 : Cardinal.{u}) ≤ #B := by
                have h := cardinal_add_one_le_of_lt (Cardinal.natCast_lt_aleph0 (n := 1))
                  (by simpa using hB1)
                norm_num at h; exact h
              rcases exists_pair_eq_of_two_le_mk_lt_three h2le
                  (lt_of_le_of_lt hB2 (by norm_num)) with ⟨u, v, huv, rfl⟩
              rw [flatHull_pair] at hPB
              exact (Cardinal.mk_le_mk_of_subset hPB).trans (le_of_eq (hS.mk_line_pair huv))
          · exact (hB2 (cardinal_le_nat_of_lt_succ (by simpa [hBcard] using hlt))).elim
        rw [hcard7] at hle3; exact not_lt_of_ge hle3 (by norm_num)
      have hle3 : rank (midpoint hS a '' P) ≤ 3 := by
        rcases exists_line_and_point_not_mem_of_three_le_rank hFlat hge3 with
          ⟨L, hL, hLsub, x, hx, hxL⟩
        set Q : Set X := flatHull (insert x L)
        have hQ : IsPlane Q := isPlane_flatHull_insert hL hxL
        have hQsub : Q ⊆ midpoint hS a '' P := flatHull_minimal hFlat (insert_subset hx hLsub)
        have hQge7 : (7 : Cardinal.{u}) ≤ #Q := by
          rcases steiner_plane_card_seven_or_nine hS h3Reg hQ with ⟨h7, _⟩ | ⟨h9, _⟩
          · exact le_of_eq h7.symm
          · rw [h9]; norm_num
        have hQeq : Q = midpoint hS a '' P := by
          apply Subset.antisymm hQsub
          intro w hw
          by_contra hwQ
          have hfin : (midpoint hS a '' P).Finite :=
            Cardinal.lt_aleph0_iff_set_finite.mp (hcard7 ▸ Cardinal.natCast_lt_aleph0)
          have hsub' : Q ⊆ (midpoint hS a '' P) \ {w} :=
            fun z hz => ⟨hQsub hz, fun h => hwQ (h ▸ hz)⟩
          exact not_lt_of_ge (hQge7.trans (Cardinal.mk_le_mk_of_subset hsub'))
            (hcard7 ▸ mk_diff_singleton_lt hw hfin)
        exact hQeq ▸ le_of_eq hQ.2
      exact le_antisymm hle3 hge3
    refine ⟨⟨hFlat, hr3⟩, ?_⟩
    rcases steiner_plane_card_seven_or_nine hS h3Reg ⟨hFlat, hr3⟩ with ⟨_, h0⟩ | ⟨h9, _⟩
    · refine (hPlanes _ ⟨hFlat, hr3⟩).resolve_right fun hPlay => ?_
      have hH := isHall_iff_isSteiner_and_isPlayfair.mpr ⟨hS.subliner_two hFlat, hPlay⟩
      have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
      have h9' : #(midpoint hS a '' P) = 9 := by
        have h := hH.2 Set.univ isFlat_univ
          (by rw [rank_univ_subliner_of_isFlat hFlat (hr3 ▸ hEx3), hr3])
        simpa [Cardinal.mk_univ] using h
      rw [hcard7] at h9'; norm_num at h9'
    · rw [hcard7] at h9; norm_num at h9
  have h23 : (IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P)) →
      ∀ L : Set X, IsLine L → L ⊆ P → IsLine (midpoint hS a '' L) := by
    rintro ⟨haP_plane, _⟩ L hL hLP
    have haL : a ∉ L := fun h => haP (hLP h)
    set P₀ : Set X := flatHull (insert a L)
    have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hL haL
    have haL_sub : midpoint hS a '' L ⊆ P₀ ∩ (midpoint hS a '' P) := by
      rintro _ ⟨x, hxL, rfl⟩
      exact ⟨hP₀.1 a (subset_flatHull _ (Or.inl rfl)) x
        (subset_flatHull _ (Or.inr hxL)) (midpoint_mem_line hS a x), ⟨x, hLP hxL, rfl⟩⟩
    rcases hL.exists_two_ne with ⟨u, huL, v, hvL, huv⟩
    have hne : P₀ ≠ midpoint hS a '' P := fun h =>
      Set.disjoint_left.mp hdisj_aP (h ▸ subset_flatHull _ (Or.inr huL)) (hLP huL)
    have hEq : P₀ ∩ (midpoint hS a '' P) = line (midpoint hS a u) (midpoint hS a v) := by
      apply Subset.antisymm _ (subset_inter
        (hP₀.1 _ (haL_sub ⟨u, huL, rfl⟩).1 _ (haL_sub ⟨v, hvL, rfl⟩).1)
        (haP_plane.1 _ (haL_sub ⟨u, huL, rfl⟩).2 _ (haL_sub ⟨v, hvL, rfl⟩).2))
      intro z ⟨hzP₀, hzaP⟩
      by_contra hz_not
      have h1 := plane_eq_flatHull_triple h3Rk hP₀ (haL_sub ⟨u, huL, rfl⟩).1
        (haL_sub ⟨v, hvL, rfl⟩).1 (fun h => huv (hinj h)) hzP₀ hz_not
      have h2 := plane_eq_flatHull_triple h3Rk haP_plane (haL_sub ⟨u, huL, rfl⟩).2
        (haL_sub ⟨v, hvL, rfl⟩).2 (fun h => huv (hinj h)) hzaP hz_not
      exact hne (h1.trans h2.symm)
    have hcard_aL : #(midpoint hS a '' L) = 3 := by
      rw [Cardinal.mk_image_eq hinj, hS.mk_line hL]
    have hEq2 : midpoint hS a '' L = line (midpoint hS a u) (midpoint hS a v) := by
      apply Subset.antisymm (hEq ▸ haL_sub)
      intro w hw
      by_contra hw_not
      have hfin : (line (midpoint hS a u) (midpoint hS a v)).Finite :=
        Cardinal.lt_aleph0_iff_set_finite.mp
          (hS.mk_line_pair (fun h => huv (hinj h)) ▸ Cardinal.natCast_lt_aleph0)
      have hsub' : midpoint hS a '' L ⊆ line (midpoint hS a u) (midpoint hS a v) \ {w} :=
        fun z hz => ⟨hEq ▸ haL_sub hz, fun h => hw_not (h ▸ hz)⟩
      exact not_lt_of_ge (hcard_aL ▸ Cardinal.mk_le_mk_of_subset hsub')
        (hS.mk_line_pair (fun h => huv (hinj h)) ▸ mk_diff_singleton_lt hw hfin)
    exact ⟨midpoint hS a u, midpoint hS a v, fun h => huv (hinj h), hEq2⟩
  have h34 : (∀ L : Set X, IsLine L → L ⊆ P → IsLine (midpoint hS a '' L)) →
      ∃ L : Set X, IsLine L ∧ L ⊆ P ∧ IsLine (midpoint hS a '' L) := by
    intro h3
    rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, _, _, _⟩
    exact ⟨L, hL, hLP, h3 L hL hLP⟩
  have h41 : (∃ L : Set X, IsLine L ∧ L ⊆ P ∧ IsLine (midpoint hS a '' L)) →
      IsFlat (midpoint hS a '' P) := by
    rintro ⟨L, hL, hLP, haL_line⟩
    have haL : a ∉ L := fun h => haP (hLP h)
    set A : Set X := flatHull (insert a L)
    have hA : IsPlane A := isPlane_flatHull_insert hL haL
    have haL_sub_A : midpoint hS a '' L ⊆ A := by
      rintro _ ⟨x, hxL, rfl⟩
      exact hA.1 a (subset_flatHull _ (Or.inl rfl)) x
        (subset_flatHull _ (Or.inr hxL)) (midpoint_mem_line hS a x)
    have hA_inter_P : A ∩ P = L := by
      apply Subset.antisymm _ (subset_inter (Subset.trans (subset_insert a L) (subset_flatHull _))
        hLP)
      intro w ⟨hwA, hwP⟩
      by_contra hwL
      have hAeq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA hL
        (Subset.trans (subset_insert a L) (subset_flatHull _)) hwA hwL
      have hPeq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP hL hLP hwP hwL
      exact haP (hPeq ▸ hAeq ▸ subset_flatHull _ (Or.inl rfl))
    -- For every p ∈ P \ L, let A_p = flatHull (insert (a ∘ p) (a ∘ L)), and show a ∘ P ⊆ A_p
    have haP_sub_Ap : ∀ p ∈ P, p ∉ L → midpoint hS a '' P ⊆
        flatHull (insert (midpoint hS a p) (midpoint hS a '' L)) := by
      have hAp_le1 : ∀ p ∈ P, p ∉ L →
          #(flatHull (insert (midpoint hS a p) (midpoint hS a '' L)) ∩ P : Set X) ≤ 1 ∧
          p ∉ flatHull (insert (midpoint hS a p) (midpoint hS a '' L)) := by
        intro p hpP hpL
        have hap_not_aL : midpoint hS a p ∉ midpoint hS a '' L := fun ⟨x, hxL, h⟩ =>
          hpL (hinj h ▸ hxL)
        set Ap : Set X := flatHull (insert (midpoint hS a p) (midpoint hS a '' L))
        have hAp : IsPlane Ap := isPlane_flatHull_insert haL_line hap_not_aL
        have haL_sub_Ap : midpoint hS a '' L ⊆ Ap :=
          Subset.trans (subset_insert _ _) (subset_flatHull _)
        have hle1 : #(Ap ∩ P : Set X) ≤ 1 := by
          by_contra hgt; push Not at hgt
          have h2le : (2 : Cardinal.{u}) ≤ #(Ap ∩ P : Set X) := by
            have h := cardinal_add_one_le_of_lt (Cardinal.natCast_lt_aleph0 (n := 1))
              (by simpa using hgt)
            norm_num at h; exact h
          rcases exists_pair_ne_of_two_le_mk h2le with ⟨u, ⟨huAp, huP⟩, v, ⟨hvAp, hvP⟩, huv⟩
          rcases (isProjective_plane_iff_inter_nonempty hP h3Rk).mp hPproj (line u v) L
              ⟨u, v, huv, rfl⟩ hL (hP.1 u huP v hvP) hLP with ⟨lam, hlam_uv, hlamL⟩
          have hlamAp : lam ∈ Ap := hAp.1 u huAp v hvAp hlam_uv
          have hlam_not_aL : lam ∉ midpoint hS a '' L := by
            rintro ⟨x, hxL, h⟩
            have ha_eq : midpoint hS x lam = a := by
              rw [← h, midpoint_comm hS a x, midpoint_invol hS x a]
            exact haL (ha_eq ▸ isFlat_of_isLine hL x hxL lam hlamL (midpoint_mem_line hS x lam))
          have hAp_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hAp haL_line
            haL_sub_Ap hlamAp hlam_not_aL
          have hA_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA haL_line
            haL_sub_A (subset_flatHull _ (Or.inr hlamL)) hlam_not_aL
          have hapA : midpoint hS a p ∈ A := hA_eq ▸ hAp_eq ▸ subset_flatHull _ (Or.inl rfl)
          have hpA : p ∈ A := midpoint_invol hS a p ▸
            hA.1 a (subset_flatHull _ (Or.inl rfl)) _ hapA (midpoint_mem_line hS a _)
          exact hpL (hA_inter_P ▸ ⟨hpA, hpP⟩)
        have hp_not_Ap : p ∉ Ap := by
          intro hpAp
          have haAp : a ∈ Ap := midpoint_invol hS p a ▸
            hAp.1 p hpAp _ (subset_flatHull _ (Or.inl rfl))
              (midpoint_comm hS a p ▸ midpoint_mem_line hS p _)
          have ha_not_aL : a ∉ midpoint hS a '' L := fun ⟨x, hxL, h⟩ =>
            midpoint_ne_left hS (fun h' : a = x => haL (h' ▸ hxL)) h
          have hAp_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hAp haL_line
            haL_sub_Ap haAp ha_not_aL
          have hA_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA haL_line
            haL_sub_A (subset_flatHull _ (Or.inl rfl)) ha_not_aL
          exact hpL (hA_inter_P ▸ ⟨hA_eq ▸ hAp_eq ▸ hpAp, hpP⟩)
        exact ⟨hle1, hp_not_Ap⟩
      have hAp_sdiff_le1 : ∀ p ∈ P, p ∉ L →
          #((midpoint hS a '' P) \
            flatHull (insert (midpoint hS a p) (midpoint hS a '' L)) : Set X) ≤ 1 := by
        intro p hpP hpL
        set Ap : Set X := flatHull (insert (midpoint hS a p) (midpoint hS a '' L))
        have ⟨hle1, hp_not_Ap⟩ := hAp_le1 p hpP hpL
        have hap_not_aL : midpoint hS a p ∉ midpoint hS a '' L := fun ⟨x, hxL, h⟩ =>
          hpL (hinj h ▸ hxL)
        have hAp : IsPlane Ap := isPlane_flatHull_insert haL_line hap_not_aL
        -- I = {x ∈ L | x ∘ p ∉ Ap} has cardinality ≥ 2
        set I : Set X := {x ∈ L | midpoint hS x p ∉ Ap}
        have hI_ge2 : (2 : Cardinal.{u}) ≤ #I := by
          have hsub : L \ I ⊆ {x ∈ L | midpoint hS x p ∈ Ap} := fun x ⟨hxL, hxI⟩ => by
            simp only [I, Set.mem_ofPred_eq, not_and, not_not] at hxI
            exact ⟨hxL, hxI hxL⟩
          have hLI_le1 : #(L \ I : Set X) ≤ 1 := by
            have hinj' : Function.Injective (fun x : (L \ I : Set X) =>
                (⟨midpoint hS x.1 p, hsub x.2 |>.2,
                  hP.1 x.1 (hLP x.2.1) p hpP (midpoint_mem_line hS x.1 p)⟩ :
                  (Ap ∩ P : Set X))) := by
              intro u v h
              have hval : midpoint hS u.1 p = midpoint hS v.1 p := congrArg Subtype.val h
              rw [midpoint_comm hS u.1 p, midpoint_comm hS v.1 p] at hval
              exact Subtype.ext (by rw [← midpoint_invol hS p u.1, hval, midpoint_invol hS p v.1])
            exact (Cardinal.mk_le_of_injective hinj').trans hle1
          have hsplit : #I + #(L \ I : Set X) = 3 := by
            rw [← Cardinal.mk_union_of_disjoint disjoint_sdiff_self_right,
              Set.union_sdiff_cancel (show I ⊆ L from fun _ h => h.1), hS.mk_line hL]
          have hIfin : #I < ℵ₀ := lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset fun _ h => h.1)
            (hS.mk_line hL ▸ Cardinal.natCast_lt_aleph0)
          have hLIfin : #(L \ I : Set X) < ℵ₀ := lt_of_le_of_lt hLI_le1 Cardinal.natCast_lt_aleph0
          rcases Cardinal.lt_aleph0.mp hIfin with ⟨m, hm⟩
          rcases Cardinal.lt_aleph0.mp hLIfin with ⟨k, hk⟩
          rw [hm, hk] at hsplit
          rw [hk] at hLI_le1
          rw [hm]
          have : m + k = 3 := by exact_mod_cast hsplit
          have : k ≤ 1 := by exact_mod_cast hLI_le1
          exact_mod_cast (by omega : 2 ≤ m)
        -- For every x ∈ I, a ∘ (x ∘ p) ∈ Ap
        have hI_in_Ap : ∀ x ∈ I, midpoint hS a (midpoint hS x p) ∈ Ap := by
          intro x ⟨hxL, hxp_not_Ap⟩
          have hxp : x ≠ p := fun h => hpL (h ▸ hxL)
          have ha_not_xp : a ∉ line x p := fun h => haP (hP.1 x (hLP hxL) p hpP h)
          set P₀ : Set X := flatHull (insert a (line x p))
          have hP₀ : IsPlane P₀ := isPlane_flatHull_insert ⟨x, p, hxp, rfl⟩ ha_not_xp
          have hax_Ap : midpoint hS a x ∈ Ap := subset_flatHull _ (Or.inr ⟨x, hxL, rfl⟩)
          have hap_Ap : midpoint hS a p ∈ Ap := subset_flatHull _ (Or.inl rfl)
          have hP₀_not_proj : ¬ IsProjective P₀ := fun hProj => by
            have hax_P₀ : midpoint hS a x ∈ P₀ :=
              hP₀.1 a (subset_flatHull _ (Or.inl rfl)) x
                (subset_flatHull _ (Or.inr (refl_left x p))) (midpoint_mem_line hS a x)
            have hap_P₀ : midpoint hS a p ∈ P₀ :=
              hP₀.1 a (subset_flatHull _ (Or.inl rfl)) p
                (subset_flatHull _ (Or.inr (refl_right x p))) (midpoint_mem_line hS a p)
            rcases (isProjective_plane_iff_inter_nonempty hP₀ h3Rk).mp hProj
                (line x p) (line (midpoint hS a x) (midpoint hS a p))
                ⟨x, p, hxp, rfl⟩ ⟨_, _, fun h => hxp (hinj h), rfl⟩
                (Subset.trans (subset_insert a _) (subset_flatHull _))
                (hP₀.1 _ hax_P₀ _ hap_P₀) with ⟨w, hw_xp, hw_m⟩
            have hw_Ap : w ∈ Ap := hAp.1 _ hax_Ap _ hap_Ap hw_m
            rw [line_eq_triple_midpoint hS x p] at hw_xp
            rcases hw_xp with rfl | rfl | rfl
            · have hx_not_aL : w ∉ midpoint hS a '' L := by
                rintro ⟨y, hyL, h⟩
                have ha_eq : midpoint hS y w = a := by
                  rw [← h, midpoint_comm hS a y, midpoint_invol hS y a]
                exact haL (ha_eq ▸ isFlat_of_isLine hL y hyL w hxL (midpoint_mem_line hS y w))
              have hAp_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hAp haL_line
                (Subset.trans (subset_insert _ _) (subset_flatHull _)) hw_Ap hx_not_aL
              have hA_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA haL_line
                haL_sub_A (subset_flatHull _ (Or.inr hxL)) hx_not_aL
              have hapA : midpoint hS a p ∈ A := hA_eq ▸ hAp_eq ▸ hap_Ap
              have hpA : p ∈ A := midpoint_invol hS a p ▸
                hA.1 a (subset_flatHull _ (Or.inl rfl)) _ hapA (midpoint_mem_line hS a _)
              exact hpL (hA_inter_P ▸ ⟨hpA, hpP⟩)
            · exact hp_not_Ap hw_Ap
            · exact hxp_not_Ap hw_Ap
          have hP₀_play : IsPlayfair P₀ := (hPlanes P₀ hP₀).resolve_left hP₀_not_proj
          have h12 : IsPlayfair P₀ ↔
              ∀ L : Set X, IsLine L → L ⊆ P₀ → ∀ a ∈ P₀, IsLine (midpoint hS a '' L) :=
            (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hP₀).out 1 2
          have ha_xp_line : IsLine (midpoint hS a '' line x p) :=
            h12.mp hP₀_play (line x p) ⟨x, p, hxp, rfl⟩
              (Subset.trans (subset_insert a _) (subset_flatHull _))
              a (subset_flatHull _ (Or.inl rfl))
          have hline_eq : midpoint hS a '' line x p = line (midpoint hS a x) (midpoint hS a p) :=
            (ha_xp_line.line_eq ⟨x, refl_left x p, rfl⟩ ⟨p, refl_right x p, rfl⟩
              (fun h => hxp (hinj h))).symm
          exact hAp.1 _ hax_Ap _ hap_Ap
            (hline_eq ▸ ⟨midpoint hS x p, midpoint_mem_line hS x p, rfl⟩)
        -- Thus |a ∘ P ∩ Ap| ≥ 6, so |(a ∘ P) \ Ap| ≤ 1
        set S : Set X := L ∪ {p} ∪ (fun x => midpoint hS x p) '' I
        have hS_sub_P : S ⊆ P := union_subset (union_subset hLP (singleton_subset_iff.mpr hpP))
          (by rintro _ ⟨x, hxI, rfl⟩; exact hP.1 x (hLP hxI.1) p hpP (midpoint_mem_line hS x p))
        have haS_sub : midpoint hS a '' S ⊆ (midpoint hS a '' P) ∩ Ap := by
          rintro _ ⟨w, hwS, rfl⟩
          refine ⟨⟨w, hS_sub_P hwS, rfl⟩, ?_⟩
          rcases hwS with (hwL | rfl) | ⟨x, hxI, rfl⟩
          · exact subset_flatHull _ (Or.inr ⟨w, hwL, rfl⟩)
          · exact subset_flatHull _ (Or.inl rfl)
          · exact hI_in_Ap x hxI
        have hS_ge6 : (6 : Cardinal.{u}) ≤ #S := by
          have hd1 : Disjoint L ({p} : Set X) :=
            Set.disjoint_singleton_right.mpr hpL
          have hd2 : Disjoint (L ∪ {p}) ((fun x => midpoint hS x p) '' I) := by
            rw [Set.disjoint_left]
            rintro w (hwL | rfl) ⟨x, hxI, hwx⟩
            · dsimp only at hwx
              have hp_eq : midpoint hS x w = p := by rw [← hwx, midpoint_invol hS x p]
              exact hpL (hp_eq ▸ isFlat_of_isLine hL x hxI.1 w hwL (midpoint_mem_line hS x w))
            · dsimp only at hwx
              exact midpoint_ne_right hS (fun h : x = w => hpL (h ▸ hxI.1)) hwx
          have hinj_p : Function.Injective (fun x : X => midpoint hS x p) := fun u v h => by
            dsimp only at h
            rw [midpoint_comm hS u p, midpoint_comm hS v p] at h
            rw [← midpoint_invol hS p u, h, midpoint_invol hS p v]
          rw [Cardinal.mk_union_of_disjoint hd2, Cardinal.mk_union_of_disjoint hd1,
            hS.mk_line hL, Cardinal.mk_singleton, Cardinal.mk_image_eq hinj_p]
          calc (6 : Cardinal.{u}) = 3 + 1 + 2 := by norm_num
            _ ≤ 3 + 1 + #I := add_le_add le_rfl hI_ge2
        have hcard6 : (6 : Cardinal.{u}) ≤ #((midpoint hS a '' P) ∩ Ap : Set X) :=
          hS_ge6.trans (Cardinal.mk_image_eq hinj ▸ Cardinal.mk_le_mk_of_subset haS_sub)
        have hsplit : #((midpoint hS a '' P) ∩ Ap : Set X) +
            #((midpoint hS a '' P) \ Ap : Set X) = 7 := by
          rw [← Cardinal.mk_union_of_disjoint disjoint_inf_sdiff, Set.inter_union_sdiff,
            Cardinal.mk_image_eq hinj, hP7]
        have hfin1 : #((midpoint hS a '' P) ∩ Ap : Set X) < ℵ₀ :=
          lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset inter_subset_left)
            (by rw [Cardinal.mk_image_eq hinj, hP7]; exact Cardinal.natCast_lt_aleph0)
        have hfin2 : #((midpoint hS a '' P) \ Ap : Set X) < ℵ₀ :=
          lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset)
            (by rw [Cardinal.mk_image_eq hinj, hP7]; exact Cardinal.natCast_lt_aleph0)
        rcases Cardinal.lt_aleph0.mp hfin1 with ⟨m, hm⟩
        rcases Cardinal.lt_aleph0.mp hfin2 with ⟨k, hk⟩
        rw [hm, hk] at hsplit
        rw [hm] at hcard6
        rw [hk]
        have : m + k = 7 := by exact_mod_cast hsplit
        have : 6 ≤ m := by exact_mod_cast hcard6
        exact_mod_cast (by omega : k ≤ 1)
      intro p hpP hpL
      set Ap : Set X := flatHull (insert (midpoint hS a p) (midpoint hS a '' L))
      by_contra hnot
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨_, ⟨r, hrP, rfl⟩, har_not⟩
      have hrL : r ∉ L := fun h => har_not (subset_flatHull _ (Or.inr ⟨r, h, rfl⟩))
      set Ar : Set X := flatHull (insert (midpoint hS a r) (midpoint hS a '' L))
      have hAp : IsPlane Ap :=
        isPlane_flatHull_insert haL_line (fun ⟨x, hxL, h⟩ => hpL (hinj h ▸ hxL))
      have hAr : IsPlane Ar :=
        isPlane_flatHull_insert haL_line (fun ⟨x, hxL, h⟩ => hrL (hinj h ▸ hxL))
      -- |(a ∘ P) ∩ Ap ∩ Ar| ≥ 5, so Ap = Ar
      have hge5 : (5 : Cardinal.{u}) ≤ #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) := by
        have hcov : midpoint hS a '' P ⊆ ((midpoint hS a '' P) ∩ (Ap ∩ Ar)) ∪
            (((midpoint hS a '' P) \ Ap) ∪ ((midpoint hS a '' P) \ Ar)) := by
          intro w hw
          by_cases h1 : w ∈ Ap
          · by_cases h2 : w ∈ Ar
            · exact Or.inl ⟨hw, h1, h2⟩
            · exact Or.inr (Or.inr ⟨hw, h2⟩)
          · exact Or.inr (Or.inl ⟨hw, h1⟩)
        have hle : (7 : Cardinal.{u}) ≤ #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) + 2 := by
          calc (7 : Cardinal.{u}) = #(midpoint hS a '' P) := (Cardinal.mk_image_eq hinj ▸ hP7).symm
            _ ≤ #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) +
                #(((midpoint hS a '' P) \ Ap) ∪ ((midpoint hS a '' P) \ Ar) : Set X) :=
                (Cardinal.mk_le_mk_of_subset hcov).trans (Cardinal.mk_union_le _ _)
            _ ≤ #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) +
                (#((midpoint hS a '' P) \ Ap : Set X) + #((midpoint hS a '' P) \ Ar : Set X)) :=
                add_le_add le_rfl (Cardinal.mk_union_le _ _)
            _ ≤ #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) + (1 + 1) :=
                add_le_add le_rfl (add_le_add (hAp_sdiff_le1 p hpP hpL) (hAp_sdiff_le1 r hrP hrL))
            _ = #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) + 2 := by norm_num
        have hfin : #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) < ℵ₀ :=
          lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset inter_subset_left)
            (by rw [Cardinal.mk_image_eq hinj, hP7]; exact Cardinal.natCast_lt_aleph0)
        rcases Cardinal.lt_aleph0.mp hfin with ⟨m, hm⟩
        rw [hm] at hle ⊢
        have : 7 ≤ m + 2 := by exact_mod_cast hle
        exact_mod_cast (by omega : 5 ≤ m)
      have hEx_not : ∃ w ∈ Ap ∩ Ar, w ∉ midpoint hS a '' L := by
        by_contra h; push Not at h
        have hle3 : #((midpoint hS a '' P) ∩ (Ap ∩ Ar) : Set X) ≤ 3 :=
          (Cardinal.mk_le_mk_of_subset
            (show (midpoint hS a '' P) ∩ (Ap ∩ Ar) ⊆ midpoint hS a '' L from
              fun w hw => h w hw.2)).trans
            (le_of_eq (hS.mk_line haL_line))
        exact not_lt_of_ge (hge5.trans hle3) (by norm_num)
      rcases hEx_not with ⟨w, ⟨hwAp, hwAr⟩, hw_not_aL⟩
      have hAp_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hAp haL_line
        (Subset.trans (subset_insert _ _) (subset_flatHull _)) hwAp hw_not_aL
      have hAr_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hAr haL_line
        (Subset.trans (subset_insert _ _) (subset_flatHull _)) hwAr hw_not_aL
      exact har_not (hAp_eq ▸ hAr_eq ▸ subset_flatHull _ (Or.inl rfl))
    -- Finally, prove midpoint hS a '' P is flat
    rw [(midpoint_magma_and_isFlat_iff hS).2.2.2]
    rintro _ ⟨p, hpP, rfl⟩ _ ⟨q, hqP, rfl⟩
    by_contra hnot
    have hpq : p ≠ q := fun h => hnot ⟨p, hpP, by rw [h, midpoint_self]⟩
    have hnot_eq : midpoint hS (midpoint hS a p) (midpoint hS a q) ≠
        midpoint hS a (midpoint hS p q) := fun h =>
      hnot ⟨midpoint hS p q, hP.1 p hpP q hqP (midpoint_mem_line hS p q), h.symm⟩
    have ha_not_pq : a ∉ line p q := fun h => haP (hP.1 p hpP q hqP h)
    set P₀ : Set X := flatHull (insert a (line p q))
    have hP₀ : IsPlane P₀ := isPlane_flatHull_insert ⟨p, q, hpq, rfl⟩ ha_not_pq
    have hP₀_not_play : ¬ IsPlayfair P₀ := fun hPlay => by
      have h12 : IsPlayfair P₀ ↔
          ∀ L : Set X, IsLine L → L ⊆ P₀ → ∀ a ∈ P₀, IsLine (midpoint hS a '' L) :=
        (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hP₀).out 1 2
      have ha_pq_line : IsLine (midpoint hS a '' line p q) :=
        h12.mp hPlay (line p q) ⟨p, q, hpq, rfl⟩
          (Subset.trans (subset_insert a _) (subset_flatHull _))
          a (subset_flatHull _ (Or.inl rfl))
      have hline := ha_pq_line.line_eq ⟨p, refl_left p q, rfl⟩ ⟨q, refl_right p q, rfl⟩
        (fun h => hpq (hinj h))
      exact hnot_eq (midpoint_eq_of_mem hS
        (hline.symm ▸ ⟨midpoint hS p q, midpoint_mem_line hS p q, rfl⟩)
        (fun h => midpoint_ne_left hS hpq (hinj h))
        (fun h => midpoint_ne_right hS hpq (hinj h)))
    have hP₀_proj : IsProjective P₀ := (hPlanes P₀ hP₀).resolve_right hP₀_not_play
    have hmid_eq : midpoint hS (midpoint hS a p) (midpoint hS a q) = midpoint hS p q := by
      have hSP₀ : IsSteiner P₀ := hS.subliner_two hP₀.1
      have h4 := ((projective_steiner_tfae hSP₀).out 1 4).mp hP₀_proj
      have haP₀ : a ∈ P₀ := subset_flatHull _ (Or.inl rfl)
      have hpP₀ : p ∈ P₀ := subset_flatHull _ (Or.inr (refl_left p q))
      have hqP₀ : q ∈ P₀ := subset_flatHull _ (Or.inr (refl_right p q))
      have hmid_val : ∀ x y : P₀, (midpoint hSP₀ x y).1 = midpoint hS x.1 y.1 := fun x y => by
        by_cases hxy : x = y
        · subst hxy; rw [midpoint_self, midpoint_self]
        · exact (midpoint_eq_of_mem hS (midpoint_mem_line hSP₀ x y)
            (fun h => midpoint_ne_left hSP₀ hxy (Subtype.ext h))
            (fun h => midpoint_ne_right hSP₀ hxy (Subtype.ext h))).symm
      have h := congrArg Subtype.val (h4 ⟨a, haP₀⟩ ⟨p, hpP₀⟩ ⟨q, hqP₀⟩
        (fun h' => haP (Subtype.mk.inj h' ▸ hpP))
        (fun h' => haP (Subtype.mk.inj h' ▸ hqP))
        (fun h' => hpq (Subtype.mk.inj h')))
      simpa only [hmid_val] using h
    have hnot_both_L : ¬ (p ∈ L ∧ q ∈ L) := by
      rintro ⟨hpL, hqL⟩
      exact hnot ⟨midpoint hS p q, hP.1 p hpP q hqP (midpoint_mem_line hS p q), by
        have h1 : midpoint hS a p ∈ midpoint hS a '' L := ⟨p, hpL, rfl⟩
        have h2 : midpoint hS a q ∈ midpoint hS a '' L := ⟨q, hqL, rfl⟩
        have h3 : midpoint hS a (midpoint hS p q) ∈ midpoint hS a '' L :=
          ⟨midpoint hS p q, isFlat_of_isLine hL p hpL q hqL (midpoint_mem_line hS p q), rfl⟩
        have hline := haL_line.line_eq h1 h2 (fun h => hpq (hinj h))
        exact (midpoint_eq_of_mem hS (hline.symm ▸ h3)
          (fun h => midpoint_ne_left hS hpq (hinj h))
          (fun h => midpoint_ne_right hS hpq (hinj h))).symm⟩
    have hpq_not_L : midpoint hS p q ∉ L := by
      intro hpqL
      have hp_not_L : p ∉ L ∨ q ∉ L := by tauto
      wlog hpL : p ∉ L generalizing p q
      · exact this q hqP p hpP
          (by rwa [midpoint_comm hS (midpoint hS a q) (midpoint hS a p)])
          hpq.symm
          (by rwa [midpoint_comm hS (midpoint hS a q) (midpoint hS a p), midpoint_comm hS q p])
          (by rwa [line_comm])
          (by rwa [line_comm])
          (by rwa [line_comm])
          (by rwa [line_comm])
          (by rwa [midpoint_comm hS (midpoint hS a q) (midpoint hS a p), midpoint_comm hS q p])
          (fun ⟨h1, h2⟩ => hnot_both_L ⟨h2, h1⟩)
          (by rwa [midpoint_comm hS q p])
          hp_not_L.symm
          (hp_not_L.resolve_left hpL)
      set Ap : Set X := flatHull (insert (midpoint hS a p) (midpoint hS a '' L))
      have hAp : IsPlane Ap :=
        isPlane_flatHull_insert haL_line (fun ⟨x, hxL, h⟩ => hpL (hinj h ▸ hxL))
      have hpq_in_Ap : midpoint hS p q ∈ Ap :=
        hmid_eq ▸ hAp.1 _ (haP_sub_Ap p hpP hpL ⟨p, hpP, rfl⟩) _
          (haP_sub_Ap p hpP hpL ⟨q, hqP, rfl⟩) (midpoint_mem_line hS _ _)
      have hpq_not_aL : midpoint hS p q ∉ midpoint hS a '' L := by
        rintro ⟨x, hxL, h⟩
        have ha_eq : midpoint hS x (midpoint hS p q) = a := by
          rw [← h, midpoint_comm hS a x, midpoint_invol hS x a]
        exact haL (ha_eq ▸ isFlat_of_isLine hL x hxL _ hpqL (midpoint_mem_line hS x _))
      have hAp_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hAp haL_line
        (Subset.trans (subset_insert _ _) (subset_flatHull _)) hpq_in_Ap hpq_not_aL
      have hA_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA haL_line
        haL_sub_A (subset_flatHull _ (Or.inr hpqL)) hpq_not_aL
      have hapA : midpoint hS a p ∈ A := hA_eq ▸ hAp_eq ▸ subset_flatHull _ (Or.inl rfl)
      have hpA : p ∈ A := midpoint_invol hS a p ▸
        hA.1 a (subset_flatHull _ (Or.inl rfl)) _ hapA (midpoint_mem_line hS a _)
      exact hpL (hA_inter_P ▸ ⟨hpA, hpP⟩)
    -- Now p ∘ q ∈ P \ L, so a ∘ P ⊆ A_{p ∘ q}, giving a ∈ A_{p ∘ q} = A, contradiction
    have hpqP : midpoint hS p q ∈ P := hP.1 p hpP q hqP (midpoint_mem_line hS p q)
    set Apq : Set X := flatHull (insert (midpoint hS a (midpoint hS p q)) (midpoint hS a '' L))
    have hApq : IsPlane Apq :=
      isPlane_flatHull_insert haL_line (fun ⟨x, hxL, h⟩ => hpq_not_L (hinj h ▸ hxL))
    have h1 : midpoint hS a (midpoint hS p q) ∈ Apq := subset_flatHull _ (Or.inl rfl)
    have h2 : midpoint hS p q ∈ Apq :=
      hmid_eq ▸ hApq.1 _ (haP_sub_Ap _ hpqP hpq_not_L ⟨p, hpP, rfl⟩) _
        (haP_sub_Ap _ hpqP hpq_not_L ⟨q, hqP, rfl⟩) (midpoint_mem_line hS _ _)
    have haApq : a ∈ Apq := midpoint_invol hS (midpoint hS p q) a ▸
      hApq.1 _ h2 _ h1 (midpoint_comm hS a _ ▸ midpoint_mem_line hS _ _)
    have ha_not_aL : a ∉ midpoint hS a '' L := fun ⟨x, hxL, h⟩ =>
      midpoint_ne_left hS (fun h' : a = x => haL (h' ▸ hxL)) h
    have hApq_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hApq haL_line
      (Subset.trans (subset_insert _ _) (subset_flatHull _)) haApq ha_not_aL
    have hA_eq := plane_eq_flatHull_insert_of_isKRanked_three h3Rk hA haL_line
      haL_sub_A (subset_flatHull _ (Or.inl rfl)) ha_not_aL
    have h1A : midpoint hS a (midpoint hS p q) ∈ A := hA_eq ▸ hApq_eq ▸ h1
    have hpqA : midpoint hS p q ∈ A := midpoint_invol hS a (midpoint hS p q) ▸
      hA.1 a (subset_flatHull _ (Or.inl rfl)) _ h1A (midpoint_mem_line hS a _)
    exact hpq_not_L (hA_inter_P ▸ ⟨hpqA, hpqP⟩)
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 1 := h41
  tfae_finish

/-! ### Theorem 4.6.1 (Teirlinck, 1975) -/

/-- **Theorem 4.6.1 (Teirlinck, 1975)**: A `3`-long liner `X` is projective or Playfair
if and only if every plane in `X` is projective or Playfair. -/
theorem isProjective_or_isPlayfair_iff_forall_isPlane (h3 : IsLong X 3) :
    (IsProjective X ∨ IsPlayfair X) ↔
      ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P := by
  constructor
  · rintro (hProj | hPlay) P hP
    · exact Or.inl (hProj.subliner hP.1)
    · exact Or.inr (isPlayfair_subliner hP.1 hPlay)
  · intro hPlanes
    by_contra hNot; push Not at hNot
    rcases hNot with ⟨hNotProj, hNotPlay⟩
    have hS : IsSteiner X :=
      isSteiner_of_planes_proj_or_playfair_of_not h3 hPlanes hNotProj hNotPlay
    have h3Rk : IsKRanked X 3 :=
      (isKRanked_and_hasKExchange_of_isKProregular
        (isKProregular_of_isKRegular
          (isKRegular_three_of_forall_isPlane_proj_or_playfair h3 hPlanes))).1
    have hExP : ∃ P : Set X, IsPlane P ∧ IsProjective P := by
      by_contra h; push Not at h
      exact hNotPlay ((isPlayfair_iff_forall_isPlane_isPlayfair h3Rk).mpr fun P hP =>
        (hPlanes P hP).resolve_left (h P hP))
    rcases hExP with ⟨P₀, hP₀, hP₀proj⟩
    rcases exists_projective_and_nonprojective_plane_inter_line h3Rk hNotProj hP₀ hP₀proj with
      ⟨P, A, hP, hA, hPproj, hAnot, hPA_line⟩
    have hAplay : IsPlayfair A := (hPlanes A hA).resolve_left hAnot
    set L : Set X := P ∩ A
    have hLP : L ⊆ P := inter_subset_left
    have hLA : L ⊆ A := inter_subset_right
    have ha_ex : ∃ a ∈ A, a ∉ L := by
      by_contra h; push Not at h
      have hEq : L = A := Subset.antisymm hLA h
      rw [← hEq] at hA
      have h2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hPA_line).2
      rw [hA.2] at h2; norm_num at h2
    rcases ha_ex with ⟨a, haA, haL⟩
    have haP : a ∉ P := fun h => haL ⟨h, haA⟩
    have hA_tfae : IsPlayfair A ↔
        ∀ L : Set X, IsLine L → L ⊆ A → ∀ a ∈ A, IsLine (midpoint hS a '' L) :=
      (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hA).out 1 2
    have haL_line : IsLine (midpoint hS a '' L) :=
      hA_tfae.mp hAplay L hPA_line hLA a haA
    have haP_tfae : (∃ L, IsLine L ∧ L ⊆ P ∧ IsLine (midpoint hS a '' L)) ↔
        IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P) :=
      (midpoint_image_proj_plane_tfae hS hPlanes hP hPproj haP).out 4 2
    have ⟨haP_plane, haP_proj⟩ := haP_tfae.mp ⟨L, hPA_line, hLP, haL_line⟩
    have hb_ex : ∃ b ∈ P, b ∉ L := by
      by_contra h; push Not at h
      have hEq : L = P := Subset.antisymm hLP h
      rw [← hEq] at hP
      have h2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hPA_line).2
      exact absurd (hP.2.symm.trans h2) (by norm_num)
    rcases hb_ex with ⟨b, hbP, hbL⟩
    have hdisj_aP : Disjoint (midpoint hS a '' P) P := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hqP, rfl⟩ hpP
      exact haP (midpoint_invol hS q a ▸
        hP.1 q hqP _ hpP (midpoint_comm hS a q ▸ midpoint_mem_line hS q _))
    have hb_not_aP : b ∉ midpoint hS a '' P := fun h => Set.disjoint_left.mp hdisj_aP h hbP
    -- For every lam ∈ L, the plane flatHull {a, lam, b} is Playfair
    have hPlay_alb : ∀ lam ∈ L,
        IsPlayfair (flatHull (insert a (line lam b))) := by
      intro lam hlamL
      have hlam_b : lam ≠ b := fun h => hbL (h ▸ hlamL)
      have ha_not_lb : a ∉ line lam b := fun h => haP (hP.1 lam (hLP hlamL) b hbP h)
      set Q : Set X := flatHull (insert a (line lam b))
      have hQ : IsPlane Q := isPlane_flatHull_insert ⟨lam, b, hlam_b, rfl⟩ ha_not_lb
      have h23 : (IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P)) ↔
          ∀ L : Set X, IsLine L → L ⊆ P → IsLine (midpoint hS a '' L) :=
        (midpoint_image_proj_plane_tfae hS hPlanes hP hPproj haP).out 2 3
      have ha_lb_line : IsLine (midpoint hS a '' line lam b) :=
        h23.mp ⟨haP_plane, haP_proj⟩ (line lam b) ⟨lam, b, hlam_b, rfl⟩
          (hP.1 lam (hLP hlamL) b hbP)
      have hQ_tfae : (∃ L : Set X, IsLine L ∧ L ⊆ Q ∧ ∃ a ∈ Q \ L, IsLine (midpoint hS a '' L)) ↔
          IsPlayfair Q :=
        (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hQ).out 3 1
      exact hQ_tfae.mp
        ⟨line lam b, ⟨lam, b, hlam_b, rfl⟩, Subset.trans (subset_insert a _) (subset_flatHull _),
          a, ⟨subset_flatHull _ (Or.inl rfl), ha_not_lb⟩, ha_lb_line⟩
    rcases hPA_line.exists_two_ne with ⟨lam₀, hlam₀L, _, _, _⟩
    have hlam₀_b : lam₀ ≠ b := fun h => hbL (h ▸ hlam₀L)
    have ha_not_l₀b : a ∉ line lam₀ b := fun h => haP (hP.1 lam₀ (hLP hlam₀L) b hbP h)
    have h23 : (IsPlane (midpoint hS a '' P) ∧ IsProjective (midpoint hS a '' P)) ↔
        ∀ L : Set X, IsLine L → L ⊆ P → IsLine (midpoint hS a '' L) :=
      (midpoint_image_proj_plane_tfae hS hPlanes hP hPproj haP).out 2 3
    have ha_l₀b_line : IsLine (midpoint hS a '' line lam₀ b) :=
      h23.mp ⟨haP_plane, haP_proj⟩ (line lam₀ b) ⟨lam₀, b, hlam₀_b, rfl⟩
        (hP.1 lam₀ (hLP hlam₀L) b hbP)
    have hb_al₀b_line : IsLine (midpoint hS b '' (midpoint hS a '' line lam₀ b)) := by
      set Q₀ : Set X := flatHull (insert a (line lam₀ b))
      have hQ₀ : IsPlane Q₀ := isPlane_flatHull_insert ⟨lam₀, b, hlam₀_b, rfl⟩ ha_not_l₀b
      have hsub : midpoint hS a '' line lam₀ b ⊆ Q₀ := by
        rintro _ ⟨x, hx, rfl⟩
        exact hQ₀.1 a (subset_flatHull _ (Or.inl rfl)) x
          (subset_flatHull _ (Or.inr hx)) (midpoint_mem_line hS a x)
      have hQ₀_tfae : IsPlayfair Q₀ ↔
          ∀ L : Set X, IsLine L → L ⊆ Q₀ → ∀ a ∈ Q₀, IsLine (midpoint hS a '' L) :=
        (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hQ₀).out 1 2
      exact hQ₀_tfae.mp (hPlay_alb lam₀ hlam₀L) _ ha_l₀b_line hsub b
        (subset_flatHull _ (Or.inr (refl_right lam₀ b)))
    have ha_l₀b_sub : midpoint hS a '' line lam₀ b ⊆ midpoint hS a '' P :=
      image_mono (hP.1 lam₀ (hLP hlam₀L) b hbP)
    have h43 : (∃ L, IsLine L ∧ L ⊆ midpoint hS a '' P ∧ IsLine (midpoint hS b '' L)) ↔
        ∀ L : Set X, IsLine L → L ⊆ midpoint hS a '' P → IsLine (midpoint hS b '' L) :=
      (midpoint_image_proj_plane_tfae hS hPlanes haP_plane haP_proj hb_not_aP).out 4 3
    have hb_aL_line : IsLine (midpoint hS b '' (midpoint hS a '' L)) :=
      h43.mp ⟨_, ha_l₀b_line, ha_l₀b_sub, hb_al₀b_line⟩ _ haL_line (image_mono hLP)
    have hba_not : midpoint hS b a ∉ midpoint hS b '' (midpoint hS a '' L) := by
      rintro ⟨_, ⟨x, hxL, rfl⟩, h⟩
      have hinj_b : Function.Injective (midpoint hS b) := fun u v heq => by
        rw [← midpoint_invol hS b u, heq, midpoint_invol hS b v]
      exact midpoint_ne_left hS (fun h' : a = x => haL (h' ▸ hxL)) (hinj_b h)
    set P₀ : Set X := flatHull (insert (midpoint hS b a) (midpoint hS b '' (midpoint hS a '' L)))
    have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hb_aL_line hba_not
    -- Show b ∘ L ⊆ P₀ ∩ P
    have hbL_sub : midpoint hS b '' L ⊆ P₀ ∩ P := by
      rintro _ ⟨lam, hlamL, rfl⟩
      refine ⟨?_, hP.1 b hbP lam (hLP hlamL) (midpoint_mem_line hS b lam)⟩
      have hlam_b : lam ≠ b := fun h => hbL (h ▸ hlamL)
      have ha_not_lb : a ∉ line lam b := fun h => haP (hP.1 lam (hLP hlamL) b hbP h)
      set Q : Set X := flatHull (insert a (line lam b))
      have hQ : IsPlane Q := isPlane_flatHull_insert ⟨lam, b, hlam_b, rfl⟩ ha_not_lb
      have ha_lam : a ≠ lam := fun h => haL (h ▸ hlamL)
      have hQ_tfae : IsPlayfair Q ↔
          ∀ L : Set X, IsLine L → L ⊆ Q → ∀ a ∈ Q, IsLine (midpoint hS a '' L) :=
        (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hQ).out 1 2
      have hb_alam_line : IsLine (midpoint hS b '' line a lam) :=
        hQ_tfae.mp (hPlay_alb lam hlamL) (line a lam) ⟨a, lam, ha_lam, rfl⟩
          (hQ.1 a (subset_flatHull _ (Or.inl rfl)) lam
          (subset_flatHull _ (Or.inr (refl_left lam b))))
          b (subset_flatHull _ (Or.inr (refl_right lam b)))
      have hinj_b : Function.Injective (midpoint hS b) := fun u v heq => by
        rw [← midpoint_invol hS b u, heq, midpoint_invol hS b v]
      have hline := hb_alam_line.line_eq ⟨a, refl_left a lam, rfl⟩
        ⟨midpoint hS a lam, midpoint_mem_line hS a lam, rfl⟩
        (fun h => midpoint_ne_left hS ha_lam (hinj_b h).symm)
      have hmem : midpoint hS b lam ∈ line (midpoint hS b a) (midpoint hS b (midpoint hS a lam)) :=
        hline.symm ▸ ⟨lam, refl_right a lam, rfl⟩
      exact hP₀.1 _ (subset_flatHull _ (Or.inl rfl)) _
        (subset_flatHull _ (Or.inr ⟨midpoint hS a lam, ⟨lam, hlamL, rfl⟩, rfl⟩)) hmem
    -- Since P is projective, b ∘ L is NOT a line, so P₀ = P, hence a ∈ P, contradiction!
    have hbL_not_line : ¬ IsLine (midpoint hS b '' L) := fun hline => by
      have hP_tfae : (∃ L : Set X, IsLine L ∧ L ⊆ P ∧ ∃ a ∈ P \ L, IsLine (midpoint hS a '' L)) ↔
          IsPlayfair P :=
        (plane_isPlayfair_tfae_of_isSteiner hS hPlanes hP).out 3 1
      have hPlay : IsPlayfair P := hP_tfae.mp ⟨L, hPA_line, hLP, b, ⟨hbP, hbL⟩, hline⟩
      have hP7 := ((projective_steiner_tfae (hS.subliner_two hP.1)).out 1 3).mp hPproj
      have hH := isHall_iff_isSteiner_and_isPlayfair.mpr ⟨hS.subliner_two hP.1, hPlay⟩
      have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
      have hrP : rank (Set.univ : Set P) = 3 := by
        rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
      have h79 : (7 : Cardinal.{u}) = 9 :=
        (hP7 Set.univ isFlat_univ hrP).symm.trans (hH.2 Set.univ isFlat_univ hrP)
      norm_num at h79
    rcases hPA_line.exists_two_ne with ⟨u, huL, v, hvL, huv⟩
    have hinj_b : Function.Injective (midpoint hS b) := fun x y heq => by
      rw [← midpoint_invol hS b x, heq, midpoint_invol hS b y]
    have hbu_bv : midpoint hS b u ≠ midpoint hS b v := fun h => huv (hinj_b h)
    have hEx_not : ∃ w ∈ midpoint hS b '' L, w ∉ line (midpoint hS b u) (midpoint hS b v) := by
      by_contra h; push Not at h
      have hcard3 : #(midpoint hS b '' L) = 3 := by
        rw [Cardinal.mk_image_eq hinj_b, hS.mk_line hPA_line]
      have hEq : midpoint hS b '' L = line (midpoint hS b u) (midpoint hS b v) := by
        apply Subset.antisymm h
        intro z hz
        by_contra hz_not
        have hfin : (line (midpoint hS b u) (midpoint hS b v)).Finite :=
          Cardinal.lt_aleph0_iff_set_finite.mp
            (hS.mk_line_pair hbu_bv ▸ Cardinal.natCast_lt_aleph0)
        have hsub' : midpoint hS b '' L ⊆ line (midpoint hS b u) (midpoint hS b v) \ {z} :=
          fun t ht => ⟨h t ht, fun heq => hz_not (heq ▸ ht)⟩
        exact not_lt_of_ge (hcard3 ▸ Cardinal.mk_le_mk_of_subset hsub')
          (hS.mk_line_pair hbu_bv ▸ mk_diff_singleton_lt hz hfin)
      exact hbL_not_line ⟨midpoint hS b u, midpoint hS b v, hbu_bv, hEq⟩
    rcases hEx_not with ⟨w, hw_bL, hw_not⟩
    have hP₀_eq := plane_eq_flatHull_triple h3Rk hP₀ (hbL_sub ⟨u, huL, rfl⟩).1
      (hbL_sub ⟨v, hvL, rfl⟩).1 hbu_bv (hbL_sub hw_bL).1 hw_not
    have hP_eq := plane_eq_flatHull_triple h3Rk hP (hbL_sub ⟨u, huL, rfl⟩).2
      (hbL_sub ⟨v, hvL, rfl⟩).2 hbu_bv (hbL_sub hw_bL).2 hw_not
    have hbaP : midpoint hS b a ∈ P := hP_eq ▸ hP₀_eq ▸ subset_flatHull _ (Or.inl rfl)
    exact haP (midpoint_invol hS b a ▸ hP.1 b hbP _ hbaP (midpoint_mem_line hS b _))

/-! ### Corollaries 4.6.6, 4.6.7, and global Theorem 4.2.7 -/

/-- **Theorem 4.2.7**: Every Steiner `3`-regular liner `X` is `p`-parallel for some
`p ∈ {0, 1}`, hence projective or Playfair. -/
theorem isKParallel_zero_or_one_of_isSteiner_isKRegular_three
    (hS : IsSteiner X) (h3Reg : IsKRegular X 3) :
    (IsKParallel X 0 ∨ IsKParallel X 1) ∧ (IsProjective X ∨ IsPlayfair X) := by
  have h3Rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  have hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P := by
    intro P hP
    have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
    have hrP : rank (Set.univ : Set P) = 3 := by
      rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
    rcases steiner_plane_card_seven_or_nine hS h3Reg hP with ⟨h7, _⟩ | ⟨h9, _⟩
    · left
      have hSP : IsSteiner P := hS.subliner_two hP.1
      refine ((projective_steiner_tfae hSP).out 3 1).mp fun Q hQ hrQ => ?_
      have hExP3 : HasKExchange P 3 := by
        intro A hA x y hy hyA
        have hfh : ∀ (S : Set P) (z : P), z ∈ flatHull S ↔ z.1 ∈ flatHull (Subtype.val '' S) := by
          intro S z
          constructor
          · intro hz
            have hF : IsFlat (Subtype.val ⁻¹' flatHull (Subtype.val '' S) : Set P) :=
              fun u hu v hv _ hw => isFlat_flatHull _ u.1 hu v.1 hv hw
            exact flatHull_minimal hF (fun s hs => subset_flatHull _ ⟨s, hs, rfl⟩) hz
          · intro hz
            have hG : IsFlat (Subtype.val '' flatHull S) := by
              rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w hw
              have hwP : w ∈ P := hP.1 u.1 u.2 v.1 v.2 hw
              exact ⟨⟨w, hwP⟩, isFlat_flatHull S u hu v hv hw, rfl⟩
            rcases flatHull_minimal hG (image_mono (subset_flatHull S)) hz with ⟨w, hw, hwz⟩
            exact Subtype.ext hwz ▸ hw
        have h1 := hEx3 (Subtype.val '' A)
          (by rwa [Cardinal.mk_image_eq Subtype.val_injective]) x.1 y.1
          (by rw [← Set.image_insert_eq]; exact (hfh _ y).mp hy)
          (fun h => hyA ((hfh _ y).mpr h))
        exact (hfh _ x).mpr (by rwa [Set.image_insert_eq])
      have hQP : Q = Set.univ :=
        (isKRanked_iff_hasKExchange 3).mpr hExP3 Q Set.univ hQ isFlat_univ (subset_univ Q)
          (hrQ.trans hrP.symm) (hrQ ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hrQ)
      rw [hQP, Cardinal.mk_univ, h7]
    · right
      have hSP : IsSteiner P := hS.subliner_two hP.1
      refine (isHall_iff_isSteiner_and_isPlayfair.mp ⟨hSP, fun Q hQ hrQ => ?_⟩).2
      have hQP : Q = Set.univ := by
        have hQ_im : IsPlane (Subtype.val '' Q) := by
          have hQf : IsFlat (Subtype.val '' Q) := by
            rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w hw
            exact ⟨⟨w, hP.1 u.1 u.2 v.1 v.2 hw⟩, hQ u hu v hv hw, rfl⟩
          refine ⟨hQf, le_antisymm (hP.2 ▸ rank_mono (Subtype.coe_image_subset P Q)) ?_⟩
          rcases exists_line_and_point_not_mem_of_isPlane ⟨hQ, hrQ⟩ with
            ⟨_, ⟨a, b, hab, rfl⟩, hLQ, c, hcQ, hcL⟩
          have hPl := isPlane_flatHull_insert (X := X)
            ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hcL
          exact hPl.2 ▸ rank_mono (flatHull_minimal hQf (insert_subset ⟨c, hcQ, rfl⟩
            (by rw [← val_image_line_of_isFlat hP.1 a b]; exact image_mono hLQ)))
        have hEq := h3Rk (Subtype.val '' Q) P hQ_im.1 hP.1 (Subtype.coe_image_subset P Q)
          (hQ_im.2.trans hP.2.symm) (hQ_im.2 ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hQ_im.2)
        ext x; simp only [mem_univ, iff_true]
        have : x.1 ∈ Subtype.val '' Q := hEq.symm ▸ x.2
        rcases this with ⟨y, hyQ, hyx⟩
        exact Subtype.ext hyx ▸ hyQ
      rw [hQP, Cardinal.mk_univ]; exact h9
  have hPP : IsProjective X ∨ IsPlayfair X :=
    (isProjective_or_isPlayfair_iff_forall_isPlane hS.isLong_three).mpr hPlanes
  exact ⟨hPP.imp isKParallel_zero_iff_isProjective.mpr isPlayfair_iff_isKParallel_one.mp, hPP⟩

/-- **Corollary 4.6.6**: Every Proclus `2`-balanced line-finite liner is `3`-balanced and
`p`-parallel for some `p ∈ {0, 1}`. -/
theorem isKBalanced_three_and_isKParallel_zero_or_one_of_isProclus
    (hPro : IsProclus X) (hBal2 : IsKBalanced X 2) (hLF : LineFinite X) :
    IsKBalanced X 3 ∧ (IsKParallel X 0 ∨ IsKParallel X 1) := by
  rcases hBal2 with ⟨μ, hμ⟩
  by_cases h3Long : IsLong X 3
  · have h3Rk : IsKRanked X 3 :=
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular
        ((isKRegular_iff_isKProregular_of_isLong_three h3Long 3).mpr
          (isKProregular_three_of_isProclus hPro)))).1
    have hPlanes : ∀ P : Set X, IsPlane P → IsProjective P ∨ IsPlayfair P := by
      intro P hP
      have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3Rk
      have hrP : rank (Set.univ : Set P) = 3 := by
        rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
      have hμ_fin : μ < ℵ₀ := by
        rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, _, _, _, _⟩
        rw [← hμ.mk_line hL]
        exact Cardinal.lt_aleph0_iff_set_finite.mpr (hLF L hL)
      have hP_bal3 : IsKBalancedWith P 3 #P := by
        intro Q hQ hrQ
        have hQ_im : IsPlane (Subtype.val '' Q) := by
          have hQf : IsFlat (Subtype.val '' Q) := by
            rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ w hw
            exact ⟨⟨w, hP.1 u.1 u.2 v.1 v.2 hw⟩, hQ u hu v hv hw, rfl⟩
          refine ⟨hQf, le_antisymm (hP.2 ▸ rank_mono (Subtype.coe_image_subset P Q)) ?_⟩
          rcases exists_line_and_point_not_mem_of_isPlane ⟨hQ, hrQ⟩ with
            ⟨_, ⟨a, b, hab, rfl⟩, hLQ, c, hcQ, hcL⟩
          have hPl := isPlane_flatHull_insert (X := X)
            ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hcL
          exact hPl.2 ▸ rank_mono (flatHull_minimal hQf (insert_subset ⟨c, hcQ, rfl⟩
            (by rw [← val_image_line_of_isFlat hP.1 a b]; exact image_mono hLQ)))
        have hEq := h3Rk (Subtype.val '' Q) P hQ_im.1 hP.1 (Subtype.coe_image_subset P Q)
          (hQ_im.2.trans hP.2.symm) (hQ_im.2 ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hQ_im.2)
        have hQuniv : Q = Set.univ := by
          ext x; simp only [mem_univ, iff_true]
          rcases (hEq.symm ▸ x.2 : x.1 ∈ Subtype.val '' Q) with ⟨y, hyQ, hyx⟩
          exact Subtype.ext hyx ▸ hyQ
        rw [hQuniv, Cardinal.mk_univ]
      have hμ_lt_P : μ < #P := by
        rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, x, hxP, hxL⟩
        have hfin : L.Finite := hLF L hL
        rw [← hμ.mk_line hL]
        have hsub : L ⊆ P \ {x} := fun z hz => ⟨hLP hz, fun h => hxL (h ▸ hz)⟩
        have hPfin : P.Finite := by
          have h1 := mk_flat_eq_one_add_mul_linesInThrough hμ hP.1 hxP
          rw [mk_linesInThrough_plane hP hL hLP hxP hxL, hμ.mk_line hL] at h1
          have hpar_le1 : #(parallelLines P L x) ≤ 1 :=
            Cardinal.mk_le_one_iff_set_subsingleton.mpr (hPro P L hP hL hLP x ⟨hxP, hxL⟩)
          have hP_lt : #P < ℵ₀ := by
            rw [h1]
            exact Cardinal.add_lt_aleph0 (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 1))
              (Cardinal.mul_lt_aleph0
                (Cardinal.add_lt_aleph0 (lt_of_le_of_lt hpar_le1 Cardinal.natCast_lt_aleph0) hμ_fin)
                (lt_of_le_of_lt (cardSubOne_le μ) hμ_fin))
          exact Cardinal.lt_aleph0_iff_set_finite.mp hP_lt
        exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) (mk_diff_singleton_lt hxP hPfin)
      rcases (balanced2_balanced3_structure (le_of_eq hrP.symm) (hμ.subliner_two hP.1) hP_bal3).2.1
          hμ_lt_P with ⟨p, ⟨hParP, _⟩, _⟩
      have hp_le1 : p ≤ 1 := by
        rcases exists_line_and_point_not_mem_of_isPlane hP
          with ⟨L, ⟨a, b, hab, rfl⟩, hLP, x, hxP, hxL⟩
        have haP : a ∈ P := hLP (refl_left a b)
        have hbP : b ∈ P := hLP (refl_right a b)
        have hp_eq := hParP Set.univ (line (⟨a, haP⟩ : P) ⟨b, hbP⟩) ⟨isFlat_univ, hrP⟩
          ⟨⟨a, haP⟩, ⟨b, hbP⟩, fun h => hab (congrArg Subtype.val h), rfl⟩
          (subset_univ _) ⟨x, hxP⟩ ⟨trivial, hxL⟩
        rw [← hp_eq]
        refine Cardinal.mk_le_one_iff_set_subsingleton.mpr fun Λ₁ hΛ₁ Λ₂ hΛ₂ => ?_
        rcases hΛ₁ with ⟨⟨u₁, v₁, huv₁, rfl⟩, hx₁, hsub₁⟩
        rcases hΛ₂ with ⟨⟨u₂, v₂, huv₂, rfl⟩, hx₂, hsub₂⟩
        have hEq := hPro P (line a b) hP ⟨a, b, hab, rfl⟩ hLP x ⟨hxP, hxL⟩
          ⟨⟨u₁.1, v₁.1, fun h => huv₁ (Subtype.ext h), rfl⟩, hx₁, fun t ht =>
            let htP := hP.1 u₁.1 u₁.2 v₁.1 v₁.2 ht
            ⟨htP, (hsub₁ (a := ⟨t, htP⟩) ht).2⟩⟩
          ⟨⟨u₂.1, v₂.1, fun h => huv₂ (Subtype.ext h), rfl⟩, hx₂, fun t ht =>
            let htP := hP.1 u₂.1 u₂.2 v₂.1 v₂.2 ht
            ⟨htP, (hsub₂ (a := ⟨t, htP⟩) ht).2⟩⟩
        ext t; exact Set.ext_iff.mp hEq t.1
      by_cases hp0 : p = 0
      · exact Or.inl (isKParallel_zero_iff_isProjective.mp (hp0 ▸ hParP))
      · have hp1 : p = 1 := le_antisymm hp_le1 (Cardinal.one_le_iff_ne_zero.mpr hp0)
        exact Or.inr (isPlayfair_iff_isKParallel_one.mpr (hp1 ▸ hParP))
    rcases (isProjective_or_isPlayfair_iff_forall_isPlane h3Long).mpr hPlanes with hProj | hPlay
    · have hPar0 : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hProj
      exact ⟨⟨_, isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel hμ hPar0⟩,
        Or.inl hPar0⟩
    · have hPar1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
      exact ⟨⟨_, isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel hμ hPar1⟩,
        Or.inr hPar1⟩
  · have hpair : ∀ u v : X, line u v = {u, v} :=
      line_eq_pair_of_isKBalanced_two_of_not_isLong_three ⟨μ, hμ⟩ h3Long
    have hProj : IsProjective X := by
      intro o x y p hpxy v ⟨hvoy, hvp⟩
      rw [hpair] at hpxy hvoy
      rcases hpxy with rfl | rfl
      · exact ⟨p, refl_right v p, refl_right o p⟩
      · rcases hvoy with rfl | rfl
        · exact ⟨v, refl_left v p, refl_left v x⟩
        · exact (hvp rfl).elim
    have hPar0 : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hProj
    exact ⟨⟨_, isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel hμ hPar0⟩,
      Or.inl hPar0⟩

/-- **Corollary 4.6.7**: Every `4`-long Proclus `2`-balanced line-finite liner is regular. -/
theorem isRegular_of_isLong_four_isProclus_isKBalanced_two_lineFinite
    (h4 : IsLong X 4) (hPro : IsProclus X) (hBal2 : IsKBalanced X 2) (hLF : LineFinite X) :
    IsRegular X := by
  rcases (isKBalanced_three_and_isKParallel_zero_or_one_of_isProclus hPro hBal2 hLF).2 with
    hPar0 | hPar1
  · exact isRegular_of_isStronglyRegular
      (isStronglyRegular_of_isProjective (isKParallel_zero_iff_isProjective.mp hPar0))
  · exact (isPlayfair_and_isRegular_of_isLong_four_isAffine h4
      (isAffine_of_isKParallel_one hPar1)).2

end Teirlinck

end Liner
