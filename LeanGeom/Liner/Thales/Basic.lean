import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Completion

/-!
# Thalesian Liners (Chapter 11, §11.1)

This file defines Thalesian liners (Definition 11.1.1) and proves the characterizations
of Thalesian 3-ranked, Proclus, and proaffine regular liners (Propositions 11.1.2–11.1.4).
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 11.1.1: A liner `X` is Thalesian if it satisfies the Thales Axiom (TA):
for any plane `P`, pairwise disjoint lines `A, B, C ⊆ P`, and points `a, a' ∈ A`,
`b, b' ∈ B`, `c, c' ∈ C`, if `line a b ∩ line a' b' = ∅` and `line b c ∩ line b' c' = ∅`,
then `line a c ∩ line a' c' = ∅`. -/
def IsThalesian (X : Type u) [Liner X] : Prop :=
  ∀ (P A B C : Set X), IsPlane P → IsLine A → IsLine B → IsLine C →
    A ⊆ P → B ⊆ P → C ⊆ P →
    A ∩ B = ∅ → A ∩ C = ∅ → B ∩ C = ∅ →
    ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ C, ∀ c' ∈ C,
      line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ →
      line a c ∩ line a' c' = ∅

/-- Thalesianity is invariant under liner isomorphisms. -/
theorem LinerEquiv.isThalesian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsThalesian X ↔ IsThalesian Y := by
  have fwd : ∀ {U V : Type u} [Liner U] [Liner V],
      LinerEquiv U V → IsThalesian U → IsThalesian V := by
    intro U V _ _ f hU P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC
      a ha a' ha' b hb b' hb' c hc c' hc' hab hbc
    have hP' : IsPlane (f.symm '' P) := (f.symm.isPlane_image_iff P).mpr hP
    have hA' : IsLine (f.symm '' A) := (f.symm.isLine_image_iff A).mpr hA
    have hB' : IsLine (f.symm '' B) := (f.symm.isLine_image_iff B).mpr hB
    have hC' : IsLine (f.symm '' C) := (f.symm.isLine_image_iff C).mpr hC
    have hdisj : ∀ {S T : Set V}, S ∩ T = ∅ → f.symm '' S ∩ f.symm '' T = ∅ := by
      intro S T hST
      ext x
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨y, hyS, rfl⟩, ⟨z, hzT, hfz⟩⟩
      have hyz : y = z := f.symm.injective hfz.symm
      subst hyz
      exact Set.eq_empty_iff_forall_notMem.mp hST y ⟨hyS, hzT⟩
    have hres := hU (f.symm '' P) (f.symm '' A) (f.symm '' B) (f.symm '' C)
      hP' hA' hB' hC' (Set.image_mono hAP) (Set.image_mono hBP) (Set.image_mono hCP)
      (hdisj hAB) (hdisj hAC) (hdisj hBC)
      (f.symm a) ⟨a, ha, rfl⟩ (f.symm a') ⟨a', ha', rfl⟩
      (f.symm b) ⟨b, hb, rfl⟩ (f.symm b') ⟨b', hb', rfl⟩
      (f.symm c) ⟨c, hc, rfl⟩ (f.symm c') ⟨c', hc', rfl⟩
      ((f.symm.inter_line_eq_empty_iff a b a' b').mpr hab)
      ((f.symm.inter_line_eq_empty_iff b c b' c').mpr hbc)
    exact (f.symm.inter_line_eq_empty_iff a c a' c').mp hres
  exact ⟨fwd e, fwd e.symm⟩

/-- Helper: if two disjoint lines `A, B` contain `a, a' ∈ A` and `b, b' ∈ B` with
`line a b = line a' b'`, then `a = a'` and `b = b'`. -/
private lemma eq_of_line_eq_of_disjoint {A B : Set X} (hA : IsLine A) (hB : IsLine B)
    (hAB : A ∩ B = ∅) {a a' b b' : X} (ha : a ∈ A) (ha' : a' ∈ A)
    (hb : b ∈ B) (hb' : b' ∈ B) (heq : line a b = line a' b') :
    a = a' ∧ b = b' := by
  have hab : a ≠ b := fun h => by
    subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a ⟨ha, hb⟩
  constructor
  · by_contra hne
    have hAeq : A = line a b := by
      have ha'_in : a' ∈ line a b := heq ▸ (pair_subset_line a' b' (Set.mem_insert _ _))
      have ha_in : a ∈ line a b := pair_subset_line a b (Set.mem_insert _ _)
      rw [← hA.line_eq ha ha' hne, line_eq_of_mem ha_in ha'_in hne]
    exact Set.eq_empty_iff_forall_notMem.mp hAB b
      ⟨hAeq ▸ pair_subset_line a b (Set.mem_insert_of_mem _ rfl), hb⟩
  · by_contra hne
    have hBeq : B = line a b := by
      have hb'_in : b' ∈ line a b := heq ▸ (pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl))
      have hb_in : b ∈ line a b := pair_subset_line a b (Set.mem_insert_of_mem _ rfl)
      rw [← hB.line_eq hb hb' hne, line_eq_of_mem hb_in hb'_in hne]
    exact Set.eq_empty_iff_forall_notMem.mp hAB a
      ⟨ha, hBeq ▸ pair_subset_line a b (Set.mem_insert _ _)⟩

/-- Proposition 11.1.2: A 3-ranked liner `X` is Thalesian iff for any plane `P ⊆ X`,
any distinct parallel lines `A, B, C ⊆ P`, and points `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`,
`IsParallel (line a b) (line a' b')` and `IsParallel (line b c) (line b' c')` imply
`IsParallel (line a c) (line a' c')`. -/
theorem isThalesian_iff_parallel_of_isKRanked_three (h3rk : IsKRanked X 3) :
    IsThalesian X ↔
      ∀ (P A B C : Set X), IsPlane P → IsLine A → IsLine B → IsLine C →
        A ⊆ P → B ⊆ P → C ⊆ P →
        A ≠ B → A ≠ C → B ≠ C →
        IsParallel A B → IsParallel A C → IsParallel B C →
        ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ C, ∀ c' ∈ C,
          IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →
          IsParallel (line a c) (line a' c') := by
  constructor
  · intro hTh P A B C hP hA hB hC hAP hBP hCP hAB_ne hAC_ne hBC_ne
      hAB_par hAC_par hBC_par a ha a' ha' b hb b' hb' c hc c' hc' hab_par hbc_par
    have hdisj : ∀ {L M : Set X}, IsLine L → IsLine M → L ≠ M → IsParallel L M → L ∩ M = ∅ := by
      intro L M hL hM hne hpar
      by_contra hne'
      have hinter : (L ∩ M).Nonempty := Set.nonempty_iff_ne_empty.mpr hne'
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hM) hinter).mp hpar)
    have hAB : A ∩ B = ∅ := hdisj hA hB hAB_ne hAB_par
    have hAC : A ∩ C = ∅ := hdisj hA hC hAC_ne hAC_par
    have hBC : B ∩ C = ∅ := hdisj hB hC hBC_ne hBC_par
    by_cases hbb' : b = b'
    · subst hbb'
      have heq1 : line a b = line a' b :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b)
          ⟨b, pair_subset_line a b (Set.mem_insert_of_mem _ rfl),
              pair_subset_line a' b (Set.mem_insert_of_mem _ rfl)⟩).mp hab_par
      have heq2 : line b c = line b c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b c')
          ⟨b, pair_subset_line b c (Set.mem_insert _ _),
              pair_subset_line b c' (Set.mem_insert _ _)⟩).mp hbc_par
      have haa' : a = a' := (eq_of_line_eq_of_disjoint hA hB hAB ha ha' hb hb heq1).1
      have hcc' : c = c' := (eq_of_line_eq_of_disjoint hB hC hBC hb hb hc hc' heq2).2
      subst haa'; subst hcc'
      exact isParallel_refl (line a c)
    · have hab_disj : line a b ∩ line a' b' = ∅ := by
        by_contra hne
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line a' b')
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hab_par
        exact hbb' (eq_of_line_eq_of_disjoint hA hB hAB ha ha' hb hb' heq).2
      have hbc_disj : line b c ∩ line b' c' = ∅ := by
        by_contra hne
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b' c')
          (Set.nonempty_iff_ne_empty.mpr hne)).mp hbc_par
        exact hbb' (eq_of_line_eq_of_disjoint hB hC hBC hb hb' hc hc' heq).1
      have hac_disj : line a c ∩ line a' c' = ∅ :=
        hTh P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC a ha a' ha' b hb b' hb' c hc c' hc'
          hab_disj hbc_disj
      have hac_ne : a ≠ c := fun h => by
        subst h; exact Set.eq_empty_iff_forall_notMem.mp hAC a ⟨ha, hc⟩
      have ha'c'_ne : a' ≠ c' := fun h => by
        subst h; exact Set.eq_empty_iff_forall_notMem.mp hAC a' ⟨ha', hc'⟩
      have hL1 : IsLine (line a c) := ⟨a, c, hac_ne, rfl⟩
      have hL2 : IsLine (line a' c') := ⟨a', c', ha'c'_ne, rfl⟩
      refine (isParallel_lines_iff h3rk hL1 hL2).mpr ⟨?_, Or.inr hac_disj⟩
      calc rank (line a c ∪ line a' c')
          ≤ rank P := rank_mono (Set.union_subset (hP.1 a (hAP ha) c (hCP hc))
            (hP.1 a' (hAP ha') c' (hCP hc')))
        _ = 3 := hP.2
  · intro hcond P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC
      a ha a' ha' b hb b' hb' c hc c' hc' hab_disj hbc_disj
    have hne_of_disj : ∀ {L M : Set X}, IsLine L → L ∩ M = ∅ → L ≠ M := by
      intro L M hL hLM h
      subst h
      obtain ⟨x, hx, _, _, _⟩ := hL.exists_two_ne
      exact Set.eq_empty_iff_forall_notMem.mp hLM x ⟨hx, hx⟩
    have hpar_of_disj : ∀ {L M : Set X}, IsLine L → IsLine M → L ⊆ P → M ⊆ P →
        L ∩ M = ∅ → IsParallel L M := by
      intro L M hL hM hLP hMP hLM
      refine (isParallel_lines_iff h3rk hL hM).mpr ⟨?_, Or.inr hLM⟩
      calc rank (L ∪ M) ≤ rank P := rank_mono (Set.union_subset hLP hMP)
        _ = 3 := hP.2
    have hAB_ne := hne_of_disj hA hAB
    have hAC_ne := hne_of_disj hA hAC
    have hBC_ne := hne_of_disj hB hBC
    have hAB_par := hpar_of_disj hA hB hAP hBP hAB
    have hAC_par := hpar_of_disj hA hC hAP hCP hAC
    have hBC_par := hpar_of_disj hB hC hBP hCP hBC
    have hLab : IsLine (line a b) := ⟨a, b, fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a ⟨ha, hb⟩, rfl⟩
    have hLa'b' : IsLine (line a' b') := ⟨a', b', fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a' ⟨ha', hb'⟩, rfl⟩
    have hLbc : IsLine (line b c) := ⟨b, c, fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hBC b ⟨hb, hc⟩, rfl⟩
    have hLb'c' : IsLine (line b' c') := ⟨b', c', fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hBC b' ⟨hb', hc'⟩, rfl⟩
    have hab_par := hpar_of_disj hLab hLa'b' (hP.1 a (hAP ha) b (hBP hb))
      (hP.1 a' (hAP ha') b' (hBP hb')) hab_disj
    have hbc_par := hpar_of_disj hLbc hLb'c' (hP.1 b (hBP hb) c (hCP hc))
      (hP.1 b' (hBP hb') c' (hCP hc')) hbc_disj
    have hac_par := hcond P A B C hP hA hB hC hAP hBP hCP hAB_ne hAC_ne hBC_ne
      hAB_par hAC_par hBC_par a ha a' ha' b hb b' hb' c hc c' hc' hab_par hbc_par
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a' c')
      (Set.nonempty_iff_ne_empty.mpr hne)).mp hac_par
    have haa' : a = a' := (eq_of_line_eq_of_disjoint hA hC hAC ha ha' hc hc' heq).1
    subst haa'
    exact Set.eq_empty_iff_forall_notMem.mp hab_disj a
      ⟨pair_subset_line a b (Set.mem_insert _ _), pair_subset_line a b' (Set.mem_insert _ _)⟩

/-- Helper: a plane subliner of a Proclus liner is Proclus. -/
private lemma isProclus_plane_of_isProclus (hProcl : IsProclus X) {P : Set X} (hP : IsPlane P) :
    IsProclus P := by
  intro Q L _ hL _ x hx Λ₁ hΛ₁ Λ₂ hΛ₂
  have himg_line : ∀ {M : Set P}, IsLine M → IsLine (Subtype.val '' M : Set X) := by
    rintro M ⟨u, v, huv, rfl⟩
    exact ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, val_image_line_of_isFlat hP.1 u v⟩
  have hL_X : IsLine (Subtype.val '' L : Set X) := himg_line hL
  have hx_X : x.1 ∈ P \ (Subtype.val '' L : Set X) := by
    refine ⟨x.2, ?_⟩
    rintro ⟨y, hyL, hyx⟩
    exact hx.2 (Subtype.ext hyx ▸ hyL)
  have hmem_par : ∀ {Λ : Set P}, Λ ∈ parallelLines Q L x →
      (Subtype.val '' Λ : Set X) ∈ parallelLines P (Subtype.val '' L) x.1 := by
    intro Λ ⟨hΛ_line, hxΛ, hΛ_sub⟩
    refine ⟨himg_line hΛ_line, ⟨x, hxΛ, rfl⟩, ?_⟩
    rintro _ ⟨y, hyΛ, rfl⟩
    refine ⟨y.2, ?_⟩
    rintro ⟨z, hzL, hzy⟩
    exact (hΛ_sub hyΛ).2 (Subtype.ext hzy ▸ hzL)
  have heq : (Subtype.val '' Λ₁ : Set X) = Subtype.val '' Λ₂ :=
    hProcl P (Subtype.val '' L) hP hL_X (Subtype.coe_image_subset P L) x.1 hx_X
      (hmem_par hΛ₁) (hmem_par hΛ₂)
  exact Set.image_injective.mpr Subtype.val_injective heq

/-- Proposition 11.1.3: A Proclus liner `X` is Thalesian iff every 3-long plane in `X`
is a Thalesian liner. -/
theorem isThalesian_iff_forall_threeLong_plane_of_isProclus (hProcl : IsProclus X) :
    IsThalesian X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsThalesian P := by
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
  constructor
  · intro hTh P hP _ Q A B C hQ hA hB hC hAQ hBQ hCQ hAB hAC hBC
      a ha a' ha' b hb b' hb' c hc c' hc' hab hbc
    have himg_line : ∀ {L : Set P}, IsLine L → IsLine (Subtype.val '' L : Set X) := by
      rintro L ⟨u, v, huv, rfl⟩
      refine ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, ?_⟩
      exact val_image_line_of_isFlat hP.1 u v
    have hdisj_img : ∀ {S T : Set P}, S ∩ T = ∅ →
        (Subtype.val '' S : Set X) ∩ (Subtype.val '' T : Set X) = ∅ := by
      intro S T hST
      ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
      have h_eq : u = v := Subtype.ext huv.symm
      subst h_eq
      exact Set.eq_empty_iff_forall_notMem.mp hST u ⟨hu, hv⟩
    have hres := hTh P (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C)
      hP (himg_line hA) (himg_line hB) (himg_line hC)
      (Subtype.coe_image_subset P A) (Subtype.coe_image_subset P B) (Subtype.coe_image_subset P C)
      (hdisj_img hAB) (hdisj_img hAC) (hdisj_img hBC)
      a.1 ⟨a, ha, rfl⟩ a'.1 ⟨a', ha', rfl⟩
      b.1 ⟨b, hb, rfl⟩ b'.1 ⟨b', hb', rfl⟩
      c.1 ⟨c, hc, rfl⟩ c'.1 ⟨c', hc', rfl⟩
      (by rw [← val_image_line_of_isFlat hP.1 a b, ← val_image_line_of_isFlat hP.1 a' b'];
          exact hdisj_img hab)
      (by rw [← val_image_line_of_isFlat hP.1 b c, ← val_image_line_of_isFlat hP.1 b' c'];
          exact hdisj_img hbc)
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hz1, hz2⟩
    exact Set.eq_empty_iff_forall_notMem.mp hres z.1
      ⟨(val_image_line_of_isFlat hP.1 a c) ▸ ⟨z, hz1, rfl⟩,
       (val_image_line_of_isFlat hP.1 a' c') ▸ ⟨z, hz2, rfl⟩⟩
  · intro hPlanes P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC
      a ha a' ha' b hb b' hb' c hc c' hc' hab hbc
    by_cases h3P : IsLong P 3
    · have hP_plane : IsPlane (Set.univ : Set P) := by
        refine ⟨isFlat_univ, ?_⟩
        rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
      have hpre_line : ∀ {L : Set X}, IsLine L → L ⊆ P →
          IsLine ((Subtype.val : P → X) ⁻¹' L) := by
        rintro L ⟨u, v, huv, rfl⟩ hLP
        have huP : u ∈ P := hLP (pair_subset_line u v (Set.mem_insert _ _))
        have hvP : v ∈ P := hLP (pair_subset_line u v (Set.mem_insert_of_mem _ rfl))
        exact ⟨⟨u, huP⟩, ⟨v, hvP⟩, fun h => huv (congrArg Subtype.val h),
          (line_subliner_eq_preimage ⟨u, huP⟩ ⟨v, hvP⟩).symm⟩
      have hdisj_pre : ∀ {S T : Set X}, S ∩ T = ∅ →
          ((Subtype.val : P → X) ⁻¹' S) ∩ ((Subtype.val : P → X) ⁻¹' T) = ∅ := by
        intro S T hST
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hz
        exact Set.eq_empty_iff_forall_notMem.mp hST z.1 hz
      have hres := hPlanes P hP h3P Set.univ
        ((Subtype.val : P → X) ⁻¹' A) ((Subtype.val : P → X) ⁻¹' B) ((Subtype.val : P → X) ⁻¹' C)
        hP_plane (hpre_line hA hAP) (hpre_line hB hBP) (hpre_line hC hCP)
        (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
        (hdisj_pre hAB) (hdisj_pre hAC) (hdisj_pre hBC)
        ⟨a, hAP ha⟩ ha ⟨a', hAP ha'⟩ ha' ⟨b, hBP hb⟩ hb ⟨b', hBP hb'⟩ hb'
        ⟨c, hCP hc⟩ hc ⟨c', hCP hc'⟩ hc'
        (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage]; exact hdisj_pre hab)
        (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage]; exact hdisj_pre hbc)
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hz1, hz2⟩
      have hzP : z ∈ P := hP.1 a (hAP ha) c (hCP hc) hz1
      exact Set.eq_empty_iff_forall_notMem.mp hres ⟨z, hzP⟩ ⟨hz1, hz2⟩
    · exfalso
      have hP_procl : IsProclus P := isProclus_plane_of_isProclus hProcl hP
      have hP_pl : IsPlaneLiner P := by
        change rank (Set.univ : Set P) = 3
        rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
      have hNotProj : ¬ IsProjective P := by
        intro hProj
        have hA' : IsLine ((Subtype.val : P → X) ⁻¹' A) := by
          rcases hA with ⟨u, v, huv, rfl⟩
          have huP := hAP (pair_subset_line u v (Set.mem_insert _ _))
          have hvP := hAP (pair_subset_line u v (Set.mem_insert_of_mem _ rfl))
          exact ⟨⟨u, huP⟩, ⟨v, hvP⟩, fun h => huv (congrArg Subtype.val h),
            (line_subliner_eq_preimage ⟨u, huP⟩ ⟨v, hvP⟩).symm⟩
        have hB' : IsLine ((Subtype.val : P → X) ⁻¹' B) := by
          rcases hB with ⟨u, v, huv, rfl⟩
          have huP := hBP (pair_subset_line u v (Set.mem_insert _ _))
          have hvP := hBP (pair_subset_line u v (Set.mem_insert_of_mem _ rfl))
          exact ⟨⟨u, huP⟩, ⟨v, hvP⟩, fun h => huv (congrArg Subtype.val h),
            (line_subliner_eq_preimage ⟨u, huP⟩ ⟨v, hvP⟩).symm⟩
        obtain ⟨z, hzA, hzB⟩ := hProj.inter_nonempty_of_subset_plane ⟨isFlat_univ, hP_pl⟩
          hA' hB' (Set.subset_univ _) (Set.subset_univ _)
        exact Set.eq_empty_iff_forall_notMem.mp hAB z.1 ⟨hzA, hzB⟩
      obtain ⟨_, _, H, hHcard, _, ⟨e⟩⟩ :=
        small_proclus_plane_structure hP_procl hP_pl hNotProj h3P
      let := fanoLiner.{u}
      -- `A, B, C` are 3 pairwise disjoint lines in `P`, each of cardinality ≥ 2, so `#P ≥ 6`.
      -- Hence `#(Set.univ \ H) ≥ 6`, forcing `#H = 1`, i.e., `H = {p}`.
      have hH1 : ∃ p : FanoPt.{u}, H = {p} := by
        rcases hHcard with h1 | h2
        · have hne : H.Nonempty := by
            rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, h1]
            exact one_ne_zero
          have hsub : H.Subsingleton := by
            rw [← Set.subsingleton_coe, ← Cardinal.le_one_iff_subsingleton, h1]
          obtain ⟨p, hp⟩ := hne
          exact ⟨p, Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun x hx => hsub hx hp⟩⟩
        · exfalso
          have hP6 : (6 : Cardinal.{u}) ≤ #P := by
            have hA2 : (2 : Cardinal.{u}) ≤ #A := hA.two_le_mk
            have hB2 : (2 : Cardinal.{u}) ≤ #B := hB.two_le_mk
            have hC2 : (2 : Cardinal.{u}) ≤ #C := hC.two_le_mk
            have hAB_d : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hAB
            have hABC_d : Disjoint (A ∪ B) C := by
              rw [Set.disjoint_union_left]
              exact ⟨Set.disjoint_iff_inter_eq_empty.mpr hAC,
                     Set.disjoint_iff_inter_eq_empty.mpr hBC⟩
            have hsub : A ∪ B ∪ C ⊆ P := Set.union_subset (Set.union_subset hAP hBP) hCP
            calc (6 : Cardinal.{u}) = 2 + 2 + 2 := by norm_num
              _ ≤ #A + #B + #C := add_le_add (add_le_add hA2 hB2) hC2
              _ = #(A ∪ B : Set X) + #C := by rw [Cardinal.mk_union_of_disjoint hAB_d]
              _ = #(A ∪ B ∪ C : Set X) := (Cardinal.mk_union_of_disjoint hABC_d).symm
              _ ≤ #P := Cardinal.mk_le_mk_of_subset hsub
          have h7 : #(Set.univ \ H : Set FanoPt.{u}) + #H = (7 : Cardinal.{u}) := by
            have hdisj : Disjoint (Set.univ \ H : Set FanoPt.{u}) H := disjoint_sdiff_self_left
            rw [← Cardinal.mk_union_of_disjoint hdisj,
              Set.sdiff_union_of_subset (Set.subset_univ _)]
            rw [Cardinal.mk_univ]
            simp [FanoPt]
          have h_eq : #P = #(Set.univ \ H : Set FanoPt.{u}) := Cardinal.mk_congr e.toEquiv
          rw [← h_eq, h2] at h7
          have hle : (8 : Cardinal.{u}) ≤ (7 : Cardinal.{u}) := by
            calc (8 : Cardinal.{u}) = 6 + 2 := by norm_num
              _ ≤ #P + 2 := add_le_add hP6 le_rfl
              _ = 7 := h7
          norm_num at hle
      obtain ⟨p, rfl⟩ := hH1
      -- Map `a, a', b, b'` to `FanoPt \ {p}` via `e`.
      let ea := (e ⟨a, hAP ha⟩).1
      let ea' := (e ⟨a', hAP ha'⟩).1
      let eb := (e ⟨b, hBP hb⟩).1
      let eb' := (e ⟨b', hBP hb'⟩).1
      have hne_aa' : a ≠ a' := fun h => by
        subst h
        exact Set.eq_empty_iff_forall_notMem.mp hab a
          ⟨pair_subset_line a b (Set.mem_insert _ _), pair_subset_line a b' (Set.mem_insert _ _)⟩
      have hne_bb' : b ≠ b' := fun h => by
        subst h
        exact Set.eq_empty_iff_forall_notMem.mp hab b
          ⟨pair_subset_line a b (Set.mem_insert_of_mem _ rfl),
           pair_subset_line a' b (Set.mem_insert_of_mem _ rfl)⟩
      have hea_ne : ea ≠ ea' := fun h => hne_aa' (congrArg Subtype.val
        (e.injective (Subtype.ext h)))
      have heb_ne : eb ≠ eb' := fun h => hne_bb' (congrArg Subtype.val
        (e.injective (Subtype.ext h)))
      have heab_ne : ea ≠ eb := fun h => by
        have hab_eq : a = b := congrArg Subtype.val (e.injective (Subtype.ext h))
        exact Set.eq_empty_iff_forall_notMem.mp hAB a ⟨ha, hab_eq ▸ hb⟩
      have hea'b'_ne : ea' ≠ eb' := fun h => by
        have ha'b'_eq : a' = b' := congrArg Subtype.val (e.injective (Subtype.ext h))
        exact Set.eq_empty_iff_forall_notMem.mp hAB a' ⟨ha', ha'b'_eq ▸ hb'⟩
      have hp_A_B : p ∈ line ea ea' ∧ p ∈ line eb eb' := by
        obtain ⟨q, hq1, hq2⟩ := fano_isProjective.inter_nonempty_of_subset_plane
          ⟨isFlat_univ, fano_isPlaneLiner⟩ ⟨ea, ea', hea_ne, rfl⟩ ⟨eb, eb', heb_ne, rfl⟩
          (Set.subset_univ _) (Set.subset_univ _)
        have hqp : q = p := by
          by_contra hne
          have hqU : q ∈ (Set.univ \ ({p} : Set FanoPt.{u})) := ⟨trivial, hne⟩
          let z := e.symm ⟨q, hqU⟩
          have hzA : z.1 ∈ A := by
            have : z ∈ line (⟨a, hAP ha⟩ : P) ⟨a', hAP ha'⟩ := by
              rw [← e.mem_line_iff, e.apply_symm_apply]; exact hq1
            rw [← hA.line_eq ha ha' hne_aa']
            exact this
          have hzB : z.1 ∈ B := by
            have : z ∈ line (⟨b, hBP hb⟩ : P) ⟨b', hBP hb'⟩ := by
              rw [← e.mem_line_iff, e.apply_symm_apply]; exact hq2
            rw [← hB.line_eq hb hb' hne_bb']
            exact this
          exact Set.eq_empty_iff_forall_notMem.mp hAB z.1 ⟨hzA, hzB⟩
        subst hqp; exact ⟨hq1, hq2⟩
      have hp_ab : p ∈ line ea eb := by
        obtain ⟨q, hq1, hq2⟩ := fano_isProjective.inter_nonempty_of_subset_plane
          ⟨isFlat_univ, fano_isPlaneLiner⟩ ⟨ea, eb, heab_ne, rfl⟩ ⟨ea', eb', hea'b'_ne, rfl⟩
          (Set.subset_univ _) (Set.subset_univ _)
        have hqp : q = p := by
          by_contra hne
          have hqU : q ∈ (Set.univ \ ({p} : Set FanoPt.{u})) := ⟨trivial, hne⟩
          let z := e.symm ⟨q, hqU⟩
          have hz1 : z.1 ∈ line a b := by
            have : z ∈ line (⟨a, hAP ha⟩ : P) ⟨b, hBP hb⟩ := by
              rw [← e.mem_line_iff, e.apply_symm_apply]; exact hq1
            exact this
          have hz2 : z.1 ∈ line a' b' := by
            have : z ∈ line (⟨a', hAP ha'⟩ : P) ⟨b', hBP hb'⟩ := by
              rw [← e.mem_line_iff, e.apply_symm_apply]; exact hq2
            exact this
          exact Set.eq_empty_iff_forall_notMem.mp hab z.1 ⟨hz1, hz2⟩
        subst hqp; exact hq1
      have hea_ne_p : ea ≠ p := (e ⟨a, hAP ha⟩).2.2
      have heb_in_A : eb ∈ line ea ea' := by
        have hle : line ea p = line ea ea' :=
          line_eq_of_mem (pair_subset_line ea ea' (Set.mem_insert _ _)) hp_A_B.1 hea_ne_p
        have hle2 : line ea p = line ea eb :=
          line_eq_of_mem (pair_subset_line ea eb (Set.mem_insert _ _)) hp_ab hea_ne_p
        rw [← hle, hle2]
        exact pair_subset_line ea eb (Set.mem_insert_of_mem _ rfl)
      have hbA : b ∈ A := by
        have : (⟨b, hBP hb⟩ : P) ∈ line (⟨a, hAP ha⟩ : P) ⟨a', hAP ha'⟩ := by
          rw [← e.mem_line_iff]; exact heb_in_A
        rw [← hA.line_eq ha ha' hne_aa']
        exact this
      exact Set.eq_empty_iff_forall_notMem.mp hAB b ⟨hbA, hb⟩

/-- Proposition 11.1.4: A proaffine regular liner `X` is Thalesian iff for any distinct
parallel lines `A, B, C` and points `a, a' ∈ A`, `b, b' ∈ B`, `c, c' ∈ C`,
`line a b ∩ line a' b' = ∅` and `line b c ∩ line b' c' = ∅` imply
`line a c ∩ line a' c' = ∅`. -/
theorem isThalesian_iff_parallel_of_isProaffine_isRegular
    (hPA : IsProaffine X) (hReg : IsRegular X) :
    IsThalesian X ↔
      ∀ (A B C : Set X), IsLine A → IsLine B → IsLine C →
        A ≠ B → A ≠ C → B ≠ C →
        IsParallel A B → IsParallel A C → IsParallel B C →
        ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ C, ∀ c' ∈ C,
          line a b ∩ line a' b' = ∅ → line b c ∩ line b' c' = ∅ →
          line a c ∩ line a' c' = ∅ := by
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  have h3rk : IsKRanked X 3 := hRk.isKRanked 3
  constructor
  · intro hTh A B C hA hB hC hAB_ne hAC_ne hBC_ne hAB_par hAC_par hBC_par
      a ha a' ha' b hb b' hb' c hc c' hc' hab_disj hbc_disj
    have hdisj : ∀ {L M : Set X}, IsLine L → IsLine M → L ≠ M → IsParallel L M → L ∩ M = ∅ := by
      intro L M hL hM hne hpar
      by_contra hne'
      exact hne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_of_isLine hM) (Set.nonempty_iff_ne_empty.mpr hne')).mp hpar)
    have hAB : A ∩ B = ∅ := hdisj hA hB hAB_ne hAB_par
    have hAC : A ∩ C = ∅ := hdisj hA hC hAC_ne hAC_par
    have hBC : B ∩ C = ∅ := hdisj hB hC hBC_ne hBC_par
    have hab_ne : a ≠ b := fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a ⟨ha, hb⟩
    have ha'b'_ne : a' ≠ b' := fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hAB a' ⟨ha', hb'⟩
    have hbc_ne : b ≠ c := fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hBC b ⟨hb, hc⟩
    have hb'c'_ne : b' ≠ c' := fun h => by
      subst h; exact Set.eq_empty_iff_forall_notMem.mp hBC b' ⟨hb', hc'⟩
    have hLab : IsLine (line a b) := ⟨a, b, hab_ne, rfl⟩
    have hLa'b' : IsLine (line a' b') := ⟨a', b', ha'b'_ne, rfl⟩
    have hLbc : IsLine (line b c) := ⟨b, c, hbc_ne, rfl⟩
    have hLb'c' : IsLine (line b' c') := ⟨b', c', hb'c'_ne, rfl⟩
    have hab_par : IsParallel (line a b) (line a' b') := by
      refine (isParallel_lines_iff h3rk hLab hLa'b').mpr ⟨?_, Or.inr hab_disj⟩
      have h1 : line a b ∪ line a' b' ⊆ flatHull (A ∪ B) := Set.union_subset
        (isFlat_flatHull _ a (subset_flatHull _ (Or.inl ha)) b (subset_flatHull _ (Or.inr hb)))
        (isFlat_flatHull _ a' (subset_flatHull _ (Or.inl ha')) b' (subset_flatHull _ (Or.inr hb')))
      calc rank (line a b ∪ line a' b') ≤ rank (flatHull (A ∪ B)) := rank_mono h1
        _ = rank (A ∪ B) := rank_flatHull _
        _ ≤ 3 := ((isParallel_lines_iff h3rk hA hB).mp hAB_par).1
    have hbc_par : IsParallel (line b c) (line b' c') := by
      refine (isParallel_lines_iff h3rk hLbc hLb'c').mpr ⟨?_, Or.inr hbc_disj⟩
      have h1 : line b c ∪ line b' c' ⊆ flatHull (B ∪ C) := Set.union_subset
        (isFlat_flatHull _ b (subset_flatHull _ (Or.inl hb)) c (subset_flatHull _ (Or.inr hc)))
        (isFlat_flatHull _ b' (subset_flatHull _ (Or.inl hb')) c' (subset_flatHull _ (Or.inr hc')))
      calc rank (line b c ∪ line b' c') ≤ rank (flatHull (B ∪ C)) := rank_mono h1
        _ = rank (B ∪ C) := rank_flatHull _
        _ ≤ 3 := ((isParallel_lines_iff h3rk hB hC).mp hBC_par).1
    by_cases hcol1 : line a b = line b c
    · have hpar' : IsParallel (line a' b') (line b' c') :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLa'b' hLab hLb'c'
          (isParallel_symm hab_par) (hcol1 ▸ hbc_par)
      have hcol2 : line a' b' = line b' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b') (isFlat_line b' c')
          ⟨b', pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl),
               pair_subset_line b' c' (Set.mem_insert _ _)⟩).mp hpar'
      have hac_ne : a ≠ c := fun h => by
        subst h; exact Set.eq_empty_iff_forall_notMem.mp hAC a ⟨ha, hc⟩
      have ha'c'_ne : a' ≠ c' := fun h => by
        subst h; exact Set.eq_empty_iff_forall_notMem.mp hAC a' ⟨ha', hc'⟩
      have hac_eq : line a c = line a b :=
        line_eq_of_mem (pair_subset_line a b (Set.mem_insert _ _))
          (hcol1 ▸ pair_subset_line b c (Set.mem_insert_of_mem _ rfl)) hac_ne
      have ha'c'_eq : line a' c' = line a' b' :=
        line_eq_of_mem (pair_subset_line a' b' (Set.mem_insert _ _))
          (hcol2 ▸ pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl)) ha'c'_ne
      rw [hac_eq, ha'c'_eq]
      exact hab_disj
    · by_cases hcol2 : line a' b' = line b' c'
      · have hpar' : IsParallel (line a b) (line b c) :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLab hLa'b' hLbc
            hab_par (hcol2 ▸ isParallel_symm hbc_par)
        have hcol1' : line a b = line b c :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_line b c)
            ⟨b, pair_subset_line a b (Set.mem_insert_of_mem _ rfl),
                pair_subset_line b c (Set.mem_insert _ _)⟩).mp hpar'
        exact absurd hcol1' hcol1
      · have hc_not : c ∉ line a b := fun h => hcol1
          (line_eq_of_mem (pair_subset_line a b (Set.mem_insert_of_mem _ rfl)) h hbc_ne).symm
        have hc'_not : c' ∉ line a' b' := fun h => hcol2
          (line_eq_of_mem (pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl)) h hb'c'_ne).symm
        have hP1 : IsPlane (flatHull ({a, b, c} : Set X)) :=
          (isPlane_iff_exists_triple h3rk _).mpr ⟨a, b, c, hab_ne, hc_not, rfl⟩
        have hP2 : IsPlane (flatHull ({a', b', c'} : Set X)) :=
          (isPlane_iff_exists_triple h3rk _).mpr ⟨a', b', c', ha'b'_ne, hc'_not, rfl⟩
        have hsub12 : IsSubparallel (flatHull ({a, b, c} : Set X))
            (flatHull ({a', b', c'} : Set X)) := by
          refine (isSubparallel_iff_exists_generating_lines hPA hReg hP1.1 hP2.1
            ⟨b, subset_flatHull _ (by simp)⟩).mpr ?_
          refine ⟨b, subset_flatHull _ (by simp), {a, b, c}, subset_flatHull _, rfl, ?_⟩
          intro x hx
          rcases hx with rfl | rfl | rfl
          · rw [line_comm]
            exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line x b) (isFlat_line a' b') hP2.1 hab_par.1
              (isSubparallel_of_subset (hP2.1 a' (subset_flatHull _ (by simp))
                b' (subset_flatHull _ (by simp))))
          · rw [line_self]
            exact fun y hy => by
              rw [Set.mem_singleton_iff.mp hy]
              exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
          · exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line b x) (isFlat_line b' c') hP2.1 hbc_par.1
              (isSubparallel_of_subset (hP2.1 b' (subset_flatHull _ (by simp))
                c' (subset_flatHull _ (by simp))))
        have hsub21 : IsSubparallel (flatHull ({a', b', c'} : Set X))
            (flatHull ({a, b, c} : Set X)) := by
          refine (isSubparallel_iff_exists_generating_lines hPA hReg hP2.1 hP1.1
            ⟨b', subset_flatHull _ (by simp)⟩).mpr ?_
          refine ⟨b', subset_flatHull _ (by simp), {a', b', c'}, subset_flatHull _, rfl, ?_⟩
          intro x hx
          rcases hx with rfl | rfl | rfl
          · rw [line_comm]
            exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line x b') (isFlat_line a b) hP1.1 hab_par.2
              (isSubparallel_of_subset (hP1.1 a (subset_flatHull _ (by simp))
                b (subset_flatHull _ (by simp))))
          · rw [line_self]
            exact fun y hy => by
              rw [Set.mem_singleton_iff.mp hy]
              exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
          · exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
              (isFlat_line b' x) (isFlat_line b c) hP1.1 hbc_par.2
              (isSubparallel_of_subset (hP1.1 b (subset_flatHull _ (by simp))
                c (subset_flatHull _ (by simp))))
        by_cases hinter : (flatHull ({a, b, c} : Set X) ∩ flatHull ({a', b', c'} : Set X)).Nonempty
        · have hPeq : flatHull ({a, b, c} : Set X) = flatHull ({a', b', c'} : Set X) :=
            (isParallel_iff_eq_of_inter_nonempty hP1.1 hP2.1 hinter).mp ⟨hsub12, hsub21⟩
          have haa' : a ≠ a' := fun h => by
            subst h; exact Set.eq_empty_iff_forall_notMem.mp hab_disj a
              ⟨pair_subset_line a b (Set.mem_insert _ _),
               pair_subset_line a b' (Set.mem_insert _ _)⟩
          have hbb' : b ≠ b' := fun h => by
            subst h; exact Set.eq_empty_iff_forall_notMem.mp hab_disj b
              ⟨pair_subset_line a b (Set.mem_insert_of_mem _ rfl),
               pair_subset_line a' b (Set.mem_insert_of_mem _ rfl)⟩
          have hcc' : c ≠ c' := fun h => by
            subst h; exact Set.eq_empty_iff_forall_notMem.mp hbc_disj c
              ⟨pair_subset_line b c (Set.mem_insert_of_mem _ rfl),
               pair_subset_line b' c (Set.mem_insert_of_mem _ rfl)⟩
          have hAP : A ⊆ flatHull ({a, b, c} : Set X) := by
            rw [← hA.line_eq ha ha' haa']
            exact hP1.1 a (subset_flatHull _ (by simp)) a' (hPeq ▸ subset_flatHull _ (by simp))
          have hBP : B ⊆ flatHull ({a, b, c} : Set X) := by
            rw [← hB.line_eq hb hb' hbb']
            exact hP1.1 b (subset_flatHull _ (by simp)) b' (hPeq ▸ subset_flatHull _ (by simp))
          have hCP : C ⊆ flatHull ({a, b, c} : Set X) := by
            rw [← hC.line_eq hc hc' hcc']
            exact hP1.1 c (subset_flatHull _ (by simp)) c' (hPeq ▸ subset_flatHull _ (by simp))
          exact hTh _ A B C hP1 hA hB hC hAP hBP hCP hAB hAC hBC
            a ha a' ha' b hb b' hb' c hc c' hc' hab_disj hbc_disj
        · rw [Set.not_nonempty_iff_eq_empty] at hinter
          ext z
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hz1, hz2⟩
          exact Set.eq_empty_iff_forall_notMem.mp hinter z
            ⟨hP1.1 a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hz1,
             hP2.1 a' (subset_flatHull _ (by simp)) c' (subset_flatHull _ (by simp)) hz2⟩
  · intro hcond P A B C hP hA hB hC hAP hBP hCP hAB hAC hBC
      a ha a' ha' b hb b' hb' c hc c' hc' hab hbc
    have hne_of_disj : ∀ {L M : Set X}, IsLine L → L ∩ M = ∅ → L ≠ M := by
      intro L M hL hLM h
      subst h
      obtain ⟨x, hx, _, _, _⟩ := hL.exists_two_ne
      exact Set.eq_empty_iff_forall_notMem.mp hLM x ⟨hx, hx⟩
    have hpar_of_disj : ∀ {L M : Set X}, IsLine L → IsLine M → L ⊆ P → M ⊆ P →
        L ∩ M = ∅ → IsParallel L M := by
      intro L M hL hM hLP hMP hLM
      refine (isParallel_lines_iff h3rk hL hM).mpr ⟨?_, Or.inr hLM⟩
      calc rank (L ∪ M) ≤ rank P := rank_mono (Set.union_subset hLP hMP)
        _ = 3 := hP.2
    exact hcond A B C hA hB hC (hne_of_disj hA hAB) (hne_of_disj hA hAC) (hne_of_disj hB hBC)
      (hpar_of_disj hA hB hAP hBP hAB) (hpar_of_disj hA hC hAP hCP hAC)
      (hpar_of_disj hB hC hBP hCP hBC)
      a ha a' ha' b hb b' hb' c hc c' hc' hab hbc

end Liner
