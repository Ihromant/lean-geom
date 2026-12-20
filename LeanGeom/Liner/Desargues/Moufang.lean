import LeanGeom.Liner.Desargues.AffineDesargues

/-!
# Moufang Liners (Chapter 10, §10.6, Part 1)

This file defines Moufang (uno-Desarguesian) liners (Definition 10.6.1) and establishes their
basic properties: plane characterizations (Propositions 10.6.3–10.6.4), implication from
Desarguesian liners (Proposition 10.6.5), stability under removing flats from projective
liners (Proposition 10.6.6), and flatness of the horizon in projective completions
(Proposition 10.6.7).

## Main definitions
* `Liner.IsMoufang`: a liner satisfying the uno-Desargues Axiom `(D₁)` (Definition 10.6.1).

## Main results
* `Liner.isMoufang_iff_forall_plane`: Proposition 10.6.3.
* `Liner.isMoufang_iff_forall_threeLong_plane_of_isProclus`: Proposition 10.6.4.
* `Liner.isMoufang_of_isDesarguesian`: Proposition 10.6.5.
* `Liner.isMoufang_sdiff_of_isProjective`: Proposition 10.6.6.
* `Liner.isFlat_horizon_and_isCompletelyRegular_of_isMoufang`: Proposition 10.6.7.
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 10.6.1.** A liner `X` is *Moufang* (or *uno-Desarguesian*) if for every
pair of disjoint centrally perspective triangles `a b c` and `a' b' c'` with `b' ∈ line a c`,
the set `T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')`
has `rank T = 0 ∨ rank T = 2`. -/
def IsMoufang (X : Type u) [Liner X] : Prop :=
  ∀ (a b c a' b' c' : X),
    DisjointTriangles a b c a' b' c' →
    AreCentrallyPerspective a b c a' b' c' →
    b' ∈ line a c →
    let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
    rank T = 0 ∨ rank T = 2

/-- Helper: `IsTriangle a b c` holds iff `a ≠ b` and `c ∉ line a b`. -/
private lemma isTriangle_iff_ne_and_not_mem_line {a b c : X} :
    IsTriangle a b c ↔ a ≠ b ∧ c ∉ line a b := by
  constructor
  · intro h; exact ⟨h.ne_ab, h.not_mem_line_ab⟩
  · rintro ⟨hab, hc⟩
    have hpl := isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hc
    rw [← flatHull_pair a b, flatHull_insert_flatHull] at hpl
    have hset : ({c, a, b} : Set X) = {a, b, c} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({a, b, c} : Set X) = 3
    rw [← rank_flatHull, ← hset]
    exact hpl.2

/-- Helper: `rank T = 2` holds iff `T` contains two distinct points and lies in the line
through them. -/
private lemma rank_eq_two_iff_exists_two_subset_line {T : Set X} :
    rank T = 2 ↔ ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ T ⊆ line u v := by
  constructor
  · intro h2
    have hLine : IsLine (flatHull T) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull T, by rw [rank_flatHull, h2]⟩
    have hnot_sub : ¬ T.Subsingleton := fun hsub => by
      have hle1 : rank T ≤ 1 :=
        (rank_le_mk T).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub)
      exact not_lt_of_ge (h2 ▸ hle1) (by norm_num)
    rw [Set.not_subsingleton_iff] at hnot_sub
    obtain ⟨u, hu, v, hv, huv⟩ := hnot_sub
    have hEq : line u v = flatHull T :=
      hLine.line_eq (subset_flatHull T hu) (subset_flatHull T hv) huv
    exact ⟨u, hu, v, hv, huv, hEq.symm ▸ subset_flatHull T⟩
  · rintro ⟨u, hu, v, hv, huv, hsub⟩
    have hle2 : rank T ≤ 2 :=
      (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2) ▸ rank_mono hsub
    have hge2 : (2 : Cardinal.{u}) ≤ rank T := by
      have hpair : ({u, v} : Set X) ⊆ T := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
      have hrk2 : rank ({u, v} : Set X) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2
      exact hrk2 ▸ rank_mono hpair
    exact le_antisymm hle2 hge2

/-- Helper: for a flat `F`, `rank S = 0 ∨ rank S = 2` in `F` iff the same holds for
`Subtype.val '' S` in `X`. -/
private lemma rank_zero_or_two_subliner_iff {F : Set X} (hF : IsFlat F) (S : Set F) :
    (rank S = 0 ∨ rank S = 2) ↔
      (rank (Subtype.val '' S) = 0 ∨ rank (Subtype.val '' S) = 2) := by
  have h0 : rank S = 0 ↔ rank (Subtype.val '' S) = 0 := by
    constructor
    · intro h
      have hemp : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        rank_ne_zero_of_nonempty ⟨x, hx⟩ h
      rw [hemp, Set.image_empty, rank_empty]
    · intro h
      have hemp : Subtype.val '' S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
        rank_ne_zero_of_nonempty ⟨y, hy⟩ h
      have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        Set.notMem_empty x.1 (hemp ▸ ⟨x, hx, rfl⟩)
      rw [hS, rank_empty]
  have h2 : rank S = 2 ↔ rank (Subtype.val '' S) = 2 := by
    rw [rank_eq_two_iff_exists_two_subset_line, rank_eq_two_iff_exists_two_subset_line]
    constructor
    · rintro ⟨u, hu, v, hv, huv, hsub⟩
      refine ⟨u.1, ⟨u, hu, rfl⟩, v.1, ⟨v, hv, rfl⟩, Subtype.coe_ne_coe.mpr huv, ?_⟩
      rw [← val_image_line_of_isFlat hF u v]
      exact Set.image_mono hsub
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, huv, hsub⟩
      refine ⟨u, hu, v, hv, fun h => huv (congrArg Subtype.val h), fun x hx => ?_⟩
      rw [line_subliner_eq_preimage]
      exact hsub ⟨x, hx, rfl⟩
  exact or_congr h0 h2

/-- **Proposition 10.6.3.** A liner `X` is Moufang if and only if every plane in `X` is
Moufang. -/
theorem isMoufang_iff_forall_plane :
    IsMoufang X ↔ ∀ P : Set X, IsPlane P → IsMoufang P := by
  constructor
  · intro hM P hP a b c a' b' c' hdisj hpersp hb'
    obtain ⟨o, ho⟩ := hpersp
    have hdisjX : DisjointTriangles a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y ⟨hy1, hy2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1 hy2
      rcases hy1 with rfl | rfl | rfl
      · rcases hy2 with h | h | h <;>
          exact not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set P))
            (by simp [Subtype.ext h])
      · rcases hy2 with h | h | h <;>
          exact not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set P))
            (by simp [Subtype.ext h])
      · rcases hy2 with h | h | h <;>
          exact not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set P))
            (by simp [Subtype.ext h])
    have hperspX : AreCentrallyPerspective a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
      refine ⟨o.1,
        isTriangle_iff_ne_and_not_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr ho.1.ne_ab,
          fun h => ho.1.not_mem_line_ab (by rwa [line_subliner_eq_preimage])⟩,
        isTriangle_iff_ne_and_not_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr ho.2.1.ne_ab,
          fun h => ho.2.1.not_mem_line_ab (by rwa [line_subliner_eq_preimage])⟩,
        ⟨o.1, a.1, Subtype.coe_ne_coe.mpr ho.ne_oa, rfl⟩,
        ⟨o.1, b.1, Subtype.coe_ne_coe.mpr ho.ne_ob, rfl⟩,
        ⟨o.1, c.1, Subtype.coe_ne_coe.mpr ho.ne_oc, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← val_image_line_of_isFlat hP.1 o a, ← val_image_line_of_isFlat hP.1 o a',
          ho.2.2.2.2.2.1]
      · rw [← val_image_line_of_isFlat hP.1 o b, ← val_image_line_of_isFlat hP.1 o b',
          ho.2.2.2.2.2.2.1]
      · rw [← val_image_line_of_isFlat hP.1 o c, ← val_image_line_of_isFlat hP.1 o c',
          ho.2.2.2.2.2.2.2.1]
      · intro h; apply ho.2.2.2.2.2.2.2.2.1
        rw [← val_image_line_of_isFlat hP.1 o a, ← val_image_line_of_isFlat hP.1 o b] at h
        exact Subtype.val_injective.image_injective h
      · intro h; apply ho.2.2.2.2.2.2.2.2.2.1
        rw [← val_image_line_of_isFlat hP.1 o a, ← val_image_line_of_isFlat hP.1 o c] at h
        exact Subtype.val_injective.image_injective h
      · intro h; apply ho.2.2.2.2.2.2.2.2.2.2
        rw [← val_image_line_of_isFlat hP.1 o b, ← val_image_line_of_isFlat hP.1 o c] at h
        exact Subtype.val_injective.image_injective h
    have hb'X : b'.1 ∈ line a.1 c.1 := by rwa [line_subliner_eq_preimage] at hb'
    have hres := hM a.1 b.1 c.1 a'.1 b'.1 c'.1 hdisjX hperspX hb'X
    have hT_img : Subtype.val '' ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪
        (line a c ∩ line a' c') : Set P) =
        (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
        (line a.1 c.1 ∩ line a'.1 c'.1) := by
      simp only [Set.image_union, Set.image_inter Subtype.val_injective,
        val_image_line_of_isFlat hP.1]
    change rank _ = 0 ∨ rank _ = 2
    rw [rank_zero_or_two_subliner_iff hP.1, hT_img]
    exact hres
  · intro h a b c a' b' c' hdisj hpersp hb'
    obtain ⟨o, ho⟩ := hpersp
    let P : Set X := flatHull ({o, a, c} : Set X)
    have hP : IsPlane P := by
      have hpl := isPlane_flatHull_insert ⟨a, c, ho.1.ne_ac, rfl⟩ ho.o_not_mem_ac
      rwa [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
    have hoP : o ∈ P := subset_flatHull _ (by simp)
    have haP : a ∈ P := subset_flatHull _ (by simp)
    have hcP : c ∈ P := subset_flatHull _ (by simp)
    have ha'P : a' ∈ P := hP.1 o hoP a haP (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp))
    have hc'P : c' ∈ P := hP.1 o hoP c hcP (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp))
    have hb'P : b' ∈ P := hP.1 a haP c hcP hb'
    have hbP : b ∈ P := hP.1 o hoP b' hb'P (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b (by simp))
    let aP : P := ⟨a, haP⟩
    let bP : P := ⟨b, hbP⟩
    let cP : P := ⟨c, hcP⟩
    let a'P : P := ⟨a', ha'P⟩
    let b'P : P := ⟨b', hb'P⟩
    let c'P : P := ⟨c', hc'P⟩
    let oP : P := ⟨o, hoP⟩
    have hdisjP : DisjointTriangles aP bP cP a'P b'P c'P := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x ⟨hx1, hx2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx2
      have hx1' : x.1 ∈ ({a, b, c} : Set X) := by
        rcases hx1 with rfl | rfl | rfl <;> simp [aP, bP, cP]
      have hx2' : x.1 ∈ ({a', b', c'} : Set X) := by
        rcases hx2 with rfl | rfl | rfl <;> simp [a'P, b'P, c'P]
      exact Set.notMem_empty x.1 (hdisj ▸ ⟨hx1', hx2'⟩)
    have hperspP : AreCentrallyPerspective aP bP cP a'P b'P c'P := by
      refine ⟨oP,
        isTriangle_iff_ne_and_not_mem_line.mpr ⟨fun heq => ho.1.ne_ab (congrArg Subtype.val heq),
          fun hc_in => ho.1.not_mem_line_ab (by rwa [line_subliner_eq_preimage] at hc_in)⟩,
        isTriangle_iff_ne_and_not_mem_line.mpr ⟨fun heq => ho.2.1.ne_ab (congrArg Subtype.val heq),
          fun hc_in => ho.2.1.not_mem_line_ab (by rwa [line_subliner_eq_preimage] at hc_in)⟩,
        ⟨oP, aP, fun heq => ho.ne_oa (congrArg Subtype.val heq), rfl⟩,
        ⟨oP, bP, fun heq => ho.ne_ob (congrArg Subtype.val heq), rfl⟩,
        ⟨oP, cP, fun heq => ho.ne_oc (congrArg Subtype.val heq), rfl⟩,
        by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, ho.2.2.2.2.2.1],
        by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, ho.2.2.2.2.2.2.1],
        by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, ho.2.2.2.2.2.2.2.1],
        ?_, ?_, ?_⟩
      · intro heq; apply ho.2.2.2.2.2.2.2.2.1
        rw [← val_image_line_of_isFlat hP.1 oP aP, ← val_image_line_of_isFlat hP.1 oP bP, heq]
      · intro heq; apply ho.2.2.2.2.2.2.2.2.2.1
        rw [← val_image_line_of_isFlat hP.1 oP aP, ← val_image_line_of_isFlat hP.1 oP cP, heq]
      · intro heq; apply ho.2.2.2.2.2.2.2.2.2.2
        rw [← val_image_line_of_isFlat hP.1 oP bP, ← val_image_line_of_isFlat hP.1 oP cP, heq]
    have hb'P_mem : b'P ∈ line aP cP := by rwa [line_subliner_eq_preimage]
    have hres := h P hP aP bP cP a'P b'P c'P hdisjP hperspP hb'P_mem
    have hT_img : Subtype.val '' ((line aP bP ∩ line a'P b'P) ∪ (line bP cP ∩ line b'P c'P) ∪
        (line aP cP ∩ line a'P c'P) : Set P) =
        (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') := by
      simp only [Set.image_union, Set.image_inter Subtype.val_injective,
        val_image_line_of_isFlat hP.1]
      rfl
    change rank _ = 0 ∨ rank _ = 2
    rw [← hT_img, ← rank_zero_or_two_subliner_iff hP.1]
    exact hres

/-- **Proposition 10.6.4.** A Proclus liner `X` is Moufang if and only if every 3-long plane
in `X` is Moufang. -/
theorem isMoufang_iff_forall_threeLong_plane_of_isProclus (hProclus : IsProclus X) :
    IsMoufang X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsMoufang P := by
  rw [isMoufang_iff_forall_plane]
  constructor
  · intro h P hP _; exact h P hP
  · intro h P hP a b c a' b' c' hdisj hpersp hb'
    have ⟨_, h3ex⟩ :=
      isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProclus)
    obtain ⟨o, ho⟩ := hpersp
    have hPlP : IsPlaneLiner P := by
      change rank (Set.univ : Set P) = 3
      rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ h3ex)]
      exact hP.2
    have hProclP : IsProclus P := by
      intro Q L hQ hL hLQ x hx Λ₁ hΛ₁ Λ₂ hΛ₂
      have hQ_flat : IsFlat (Subtype.val '' Q) := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ z hz
        rw [← val_image_line_of_isFlat hP.1 u v] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, hQ.1 u hu v hv hw, rfl⟩
      have hQ' : IsPlane (Subtype.val '' Q) := by
        obtain ⟨u, hLu, hLP, v, hvQ, hvL⟩ := exists_line_and_point_not_mem_of_isPlane hQ
        obtain ⟨p, q, hpq, rfl⟩ := hLu
        have hpQ : p ∈ Q := hLP (pair_subset_line p q (by simp))
        have hqQ : q ∈ Q := hLP (pair_subset_line p q (by simp))
        have hT : IsTriangle p.1 q.1 v.1 :=
          isTriangle_iff_ne_and_not_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr hpq,
            fun hv_in => hvL (by rwa [line_subliner_eq_preimage])⟩
        have hge3 : (3 : Cardinal.{u}) ≤ rank (Subtype.val '' Q) := by
          have hsub : ({p.1, q.1, v.1} : Set X) ⊆ Subtype.val '' Q := by
            intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl | rfl
            · exact ⟨p, hpQ, rfl⟩
            · exact ⟨q, hqQ, rfl⟩
            · exact ⟨v, hvQ, rfl⟩
          exact hT ▸ rank_mono hsub
        have hle3 : rank (Subtype.val '' Q) ≤ 3 :=
          hP.2 ▸ rank_mono (Set.image_subset_iff.mpr fun z _ => z.2)
        exact ⟨hQ_flat, le_antisymm hle3 hge3⟩
      have himg_line : ∀ {M : Set P}, IsLine M → IsLine (Subtype.val '' M) := by
        rintro M ⟨u, v, huv, rfl⟩
        exact ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, val_image_line_of_isFlat hP.1 u v⟩
      have hmem_par : ∀ {M : Set P}, M ∈ parallelLines Q L x →
          Subtype.val '' M ∈ parallelLines (Subtype.val '' Q) (Subtype.val '' L) x.1 := by
        intro M hM
        refine ⟨himg_line hM.1, ⟨x, hM.2.1, rfl⟩, ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨⟨w, (hM.2.2 hw).1, rfl⟩, fun ⟨u, hu, huw⟩ =>
          (hM.2.2 hw).2 (Subtype.ext huw ▸ hu)⟩
      have hEq := hProclus (Subtype.val '' Q) (Subtype.val '' L) hQ' (himg_line hL)
        (Set.image_mono hLQ) x.1
        ⟨⟨x, hx.1, rfl⟩, fun ⟨u, hu, hux⟩ => hx.2 (Subtype.ext hux ▸ hu)⟩
        (hmem_par hΛ₁) (hmem_par hΛ₂)
      exact Subtype.val_injective.image_injective hEq
    have hne_disj : ∀ {u v : P}, u ∈ ({a, b, c} : Set P) → v ∈ ({a', b', c'} : Set P) →
        u ≠ v := fun hu hv heq => not_mem_of_inter_eq_empty hdisj hu (heq ▸ hv)
    have haa' : a ≠ a' := hne_disj (by simp) (by simp)
    have hbb' : b ≠ b' := hne_disj (by simp) (by simp)
    have hcc' : c ≠ c' := hne_disj (by simp) (by simp)
    have h3P : IsLong P 3 := by
      by_cases hProjP : IsProjective P
      · obtain ⟨M, hoM, hM⟩ := exists_maximalLongFlat_mem o 3
        have hmem_M : ∀ {u u' : P}, o ≠ u → o ≠ u' → u ≠ u' →
            line o u = line o u' → u ∈ M := by
          intro u u' hou hou' huu' heq
          by_contra huM
          have hpair := line_eq_pair_of_isMaximalLongFlat_three hProjP hM hoM huM
          have hu'_in : u' ∈ ({o, u} : Set P) := by
            rw [← hpair, heq]; exact pair_subset_line o u' (by simp)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'_in
          rcases hu'_in with rfl | rfl
          · exact hou' rfl
          · exact huu' rfl
        have haM : a ∈ M := hmem_M (u' := a') ho.ne_oa ho.ne_oa' haa' ho.2.2.2.2.2.1
        have hbM : b ∈ M := hmem_M (u' := b') ho.ne_ob ho.ne_ob' hbb' ho.2.2.2.2.2.2.1
        have hcM : c ∈ M := hmem_M (u' := c') ho.ne_oc ho.ne_oc' hcc' ho.2.2.2.2.2.2.2.1
        have hM_rk : rank M = 3 := by
          apply le_antisymm
          · exact hPlP ▸ rank_mono (Set.subset_univ M)
          · have hsub : ({a, b, c} : Set P) ⊆ M := by
              intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            exact ho.1 ▸ rank_mono hsub
        have hRankP : IsRanked P := (isRanked_and_hasExchange_of_isProjective hProjP).1
        have hM_univ : M = Set.univ :=
          hRankP M Set.univ hM.1.1 isFlat_univ (Set.subset_univ M)
            (hM_rk.trans hPlP.symm) (by rw [hM_rk]; exact Cardinal.ofNat_lt_aleph0)
        rintro L ⟨u, v, huv, rfl⟩
        exact hM.1.2 u (hM_univ ▸ Set.mem_univ u) v (hM_univ ▸ Set.mem_univ v) huv
      · by_contra hnot3
        have hle6 : #P ≤ 6 :=
          (small_proclus_plane_structure hProclP hPlP hProjP hnot3).2.1
        let f : Fin 7 → P := fun i => match i with
          | ⟨0, _⟩ => o | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c
          | ⟨4, _⟩ => a' | ⟨5, _⟩ => b' | ⟨6, _⟩ => c'
        have hab' : a ≠ b' := hne_disj (by simp) (by simp)
        have hac' : a ≠ c' := hne_disj (by simp) (by simp)
        have hba' : b ≠ a' := hne_disj (by simp) (by simp)
        have hbc' : b ≠ c' := hne_disj (by simp) (by simp)
        have hca' : c ≠ a' := hne_disj (by simp) (by simp)
        have hcb' : c ≠ b' := hne_disj (by simp) (by simp)
        have hf_inj : Function.Injective f := by
          intro i j hij
          rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
          all_goals rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | m, hj⟩ <;> try omega
          all_goals simp only [f] at hij ⊢
          all_goals first
            | exact absurd hij ho.ne_oa | exact absurd hij.symm ho.ne_oa
            | exact absurd hij ho.ne_ob | exact absurd hij.symm ho.ne_ob
            | exact absurd hij ho.ne_oc | exact absurd hij.symm ho.ne_oc
            | exact absurd hij ho.ne_oa' | exact absurd hij.symm ho.ne_oa'
            | exact absurd hij ho.ne_ob' | exact absurd hij.symm ho.ne_ob'
            | exact absurd hij ho.ne_oc' | exact absurd hij.symm ho.ne_oc'
            | exact absurd hij ho.1.ne_ab | exact absurd hij.symm ho.1.ne_ab
            | exact absurd hij ho.1.ne_ac | exact absurd hij.symm ho.1.ne_ac
            | exact absurd hij ho.1.ne_bc | exact absurd hij.symm ho.1.ne_bc
            | exact absurd hij ho.2.1.ne_ab | exact absurd hij.symm ho.2.1.ne_ab
            | exact absurd hij ho.2.1.ne_ac | exact absurd hij.symm ho.2.1.ne_ac
            | exact absurd hij ho.2.1.ne_bc | exact absurd hij.symm ho.2.1.ne_bc
            | exact absurd hij haa' | exact absurd hij.symm haa'
            | exact absurd hij hab' | exact absurd hij.symm hab'
            | exact absurd hij hac' | exact absurd hij.symm hac'
            | exact absurd hij hba' | exact absurd hij.symm hba'
            | exact absurd hij hbb' | exact absurd hij.symm hbb'
            | exact absurd hij hbc' | exact absurd hij.symm hbc'
            | exact absurd hij hca' | exact absurd hij.symm hca'
            | exact absurd hij hcb' | exact absurd hij.symm hcb'
            | exact absurd hij hcc' | exact absurd hij.symm hcc'
        have h7le : (7 : Cardinal.{u}) ≤ #P := by
          have := Cardinal.mk_le_of_injective (hf_inj.comp (ULift.down_injective (α := Fin 7)))
          simpa only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin,
            Nat.cast_ofNat] using this
        exact not_lt_of_ge (h7le.trans hle6) (by norm_num)
    exact h P hP h3P a b c a' b' c' hdisj ⟨o, ho⟩ hb'

/-- **Proposition 10.6.5.** Every Desarguesian liner is Moufang. -/
theorem isMoufang_of_isDesarguesian (hDes : IsDesarguesian X) : IsMoufang X := by
  intro a b c a' b' c' hdisj hpersp hb'
  obtain ⟨o, ho⟩ := hpersp
  let P : Set X := flatHull ({o, a, c} : Set X)
  have hP : IsPlane P := by
    have hpl := isPlane_flatHull_insert ⟨a, c, ho.1.ne_ac, rfl⟩ ho.o_not_mem_ac
    rwa [← flatHull_pair a c, flatHull_insert_flatHull] at hpl
  have hoP : o ∈ P := subset_flatHull _ (by simp)
  have haP : a ∈ P := subset_flatHull _ (by simp)
  have hcP : c ∈ P := subset_flatHull _ (by simp)
  have ha'P : a' ∈ P := hP.1 o hoP a haP (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp))
  have hc'P : c' ∈ P := hP.1 o hoP c hcP (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp))
  have hb'P : b' ∈ P := hP.1 a haP c hcP hb'
  have hbP : b ∈ P := hP.1 o hoP b' hb'P (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b (by simp))
  exact hDes P hP a b c a' b' c' haP hbP hcP ha'P hb'P hc'P hdisj ⟨o, ho⟩

/-- **Proposition 10.6.6.** For every flat `H` in a Moufang projective liner `Y`, the
subliner `Y \ H` is Moufang. -/
theorem isMoufang_sdiff_of_isProjective {Y : Type u} [Liner Y]
    (hProj : IsProjective Y) (hM : IsMoufang Y) {H : Set Y} (hH : IsFlat H) :
    IsMoufang ((Set.univ \ H : Set Y)) := by
  let S : Set Y := Set.univ \ H
  intro a b c a' b' c' hdisj hpersp hb'
  obtain ⟨o, ho⟩ := hpersp
  have hT1Y : IsTriangle a.1 b.1 c.1 :=
    isTriangle_iff_ne_and_not_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr ho.1.ne_ab,
      fun h => ho.1.not_mem_line_ab (by rwa [line_subliner_eq_preimage])⟩
  have hT2Y : IsTriangle a'.1 b'.1 c'.1 :=
    isTriangle_iff_ne_and_not_mem_line.mpr ⟨Subtype.coe_ne_coe.mpr ho.2.1.ne_ab,
      fun h => ho.2.1.not_mem_line_ab (by rwa [line_subliner_eq_preimage])⟩
  have hdisjY : DisjointTriangles a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y ⟨hy1, hy2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy1 hy2
    rcases hy1 with rfl | rfl | rfl
    · rcases hy2 with h | h | h <;>
        exact not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set S))
          (by simp [Subtype.ext h])
    · rcases hy2 with h | h | h <;>
        exact not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set S))
          (by simp [Subtype.ext h])
    · rcases hy2 with h | h | h <;>
        exact not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set S))
          (by simp [Subtype.ext h])
  have hOA_eq : line o.1 a.1 = line o.1 a'.1 := by
    have ha'_in : a'.1 ∈ line o.1 a.1 := by
      have : a' ∈ line o a := ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)
      rwa [line_subliner_eq_preimage] at this
    exact (line_eq_of_mem (pair_subset_line o.1 a.1 (by simp)) ha'_in
      (Subtype.coe_ne_coe.mpr ho.ne_oa')).symm
  have hOB_eq : line o.1 b.1 = line o.1 b'.1 := by
    have hb'_in : b'.1 ∈ line o.1 b.1 := by
      have : b' ∈ line o b := ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)
      rwa [line_subliner_eq_preimage] at this
    exact (line_eq_of_mem (pair_subset_line o.1 b.1 (by simp)) hb'_in
      (Subtype.coe_ne_coe.mpr ho.ne_ob')).symm
  have hOC_eq : line o.1 c.1 = line o.1 c'.1 := by
    have hc'_in : c'.1 ∈ line o.1 c.1 := by
      have : c' ∈ line o c := ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)
      rwa [line_subliner_eq_preimage] at this
    exact (line_eq_of_mem (pair_subset_line o.1 c.1 (by simp)) hc'_in
      (Subtype.coe_ne_coe.mpr ho.ne_oc')).symm
  have hperspY : ArePerspectiveFrom o.1 a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
    refine ⟨hT1Y, hT2Y, ⟨o.1, a.1, Subtype.coe_ne_coe.mpr ho.ne_oa, rfl⟩,
      ⟨o.1, b.1, Subtype.coe_ne_coe.mpr ho.ne_ob, rfl⟩,
      ⟨o.1, c.1, Subtype.coe_ne_coe.mpr ho.ne_oc, rfl⟩,
      hOA_eq, hOB_eq, hOC_eq, ?_, ?_, ?_⟩
    · intro h; apply ho.2.2.2.2.2.2.2.2.1
      rw [line_subliner_eq_preimage, line_subliner_eq_preimage, h]
    · intro h; apply ho.2.2.2.2.2.2.2.2.2.1
      rw [line_subliner_eq_preimage, line_subliner_eq_preimage, h]
    · intro h; apply ho.2.2.2.2.2.2.2.2.2.2
      rw [line_subliner_eq_preimage, line_subliner_eq_preimage, h]
  have hb'Y : b'.1 ∈ line a.1 c.1 := by rwa [line_subliner_eq_preimage] at hb'
  let PY : Set Y := flatHull ({o.1, a.1, c.1} : Set Y)
  have hPY : IsPlane PY := by
    have hpl := isPlane_flatHull_insert ⟨a.1, c.1, hT1Y.ne_ac, rfl⟩ hperspY.o_not_mem_ac
    rwa [← flatHull_pair a.1 c.1, flatHull_insert_flatHull] at hpl
  have ho_PY : o.1 ∈ PY := subset_flatHull _ (by simp)
  have ha_PY : a.1 ∈ PY := subset_flatHull _ (by simp)
  have hc_PY : c.1 ∈ PY := subset_flatHull _ (by simp)
  have ha'_PY : a'.1 ∈ PY :=
    hPY.1 o.1 ho_PY a.1 ha_PY (hOA_eq ▸ pair_subset_line o.1 a'.1 (by simp))
  have hc'_PY : c'.1 ∈ PY :=
    hPY.1 o.1 ho_PY c.1 hc_PY (hOC_eq ▸ pair_subset_line o.1 c'.1 (by simp))
  have hb'_PY : b'.1 ∈ PY := hPY.1 a.1 ha_PY c.1 hc_PY hb'Y
  have hb_PY : b.1 ∈ PY := hPY.1 o.1 ho_PY b'.1 hb'_PY (hOB_eq ▸ pair_subset_line o.1 b.1 (by simp))
  let TY : Set Y := (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
    (line a.1 c.1 ∩ line a'.1 c'.1)
  have hTY_rk : rank TY = 0 ∨ rank TY = 2 :=
    hM a.1 b.1 c.1 a'.1 b'.1 c'.1 hdisjY ⟨o.1, hperspY⟩ hb'Y
  have haa'Y : a.1 ≠ a'.1 := Subtype.coe_ne_coe.mpr (fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set S)) (h ▸ by simp))
  have hbb'Y : b.1 ≠ b'.1 := Subtype.coe_ne_coe.mpr (fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set S)) (h ▸ by simp))
  have hcc'Y : c.1 ≠ c'.1 := Subtype.coe_ne_coe.mpr (fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set S)) (h ▸ by simp))
  have hA_aa' : line o.1 a.1 = line a.1 a'.1 :=
    (line_eq_of_mem (pair_subset_line o.1 a.1 (by simp))
      (hOA_eq ▸ pair_subset_line o.1 a'.1 (by simp)) haa'Y).symm
  have hB_bb' : line o.1 b.1 = line b.1 b'.1 :=
    (line_eq_of_mem (pair_subset_line o.1 b.1 (by simp))
      (hOB_eq ▸ pair_subset_line o.1 b'.1 (by simp)) hbb'Y).symm
  have hC_cc' : line o.1 c.1 = line c.1 c'.1 :=
    (line_eq_of_mem (pair_subset_line o.1 c.1 (by simp))
      (hOC_eq ▸ pair_subset_line o.1 c'.1 (by simp)) hcc'Y).symm
  have hab_ne : line a.1 b.1 ≠ line a'.1 b'.1 := fun h => by
    have hEq : line o.1 a.1 = line a.1 b.1 := by
      rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a.1 b.1 (by simp))
        (h ▸ pair_subset_line a'.1 b'.1 (by simp)) haa'Y
    exact hperspY.o_not_mem_ab (hEq ▸ pair_subset_line o.1 a.1 (by simp))
  have hbc_ne : line b.1 c.1 ≠ line b'.1 c'.1 := fun h => by
    have hEq : line o.1 b.1 = line b.1 c.1 := by
      rw [hB_bb']; exact line_eq_of_mem (pair_subset_line b.1 c.1 (by simp))
        (h ▸ pair_subset_line b'.1 c'.1 (by simp)) hbb'Y
    exact hperspY.o_not_mem_bc (hEq ▸ pair_subset_line o.1 b.1 (by simp))
  have hac_ne : line a.1 c.1 ≠ line a'.1 c'.1 := fun h => by
    have hEq : line o.1 a.1 = line a.1 c.1 := by
      rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a.1 c.1 (by simp))
        (h ▸ pair_subset_line a'.1 c'.1 (by simp)) haa'Y
    exact hperspY.o_not_mem_ac (hEq ▸ pair_subset_line o.1 a.1 (by simp))
  obtain ⟨tc, htc⟩ := projective_inter_unique_of_subset_plane hProj hPY
    ⟨a.1, b.1, hT1Y.ne_ab, rfl⟩ ⟨a'.1, b'.1, hT2Y.ne_ab, rfl⟩
    (hPY.1 _ ha_PY _ hb_PY) (hPY.1 _ ha'_PY _ hb'_PY) hab_ne
  obtain ⟨ta, hta⟩ := projective_inter_unique_of_subset_plane hProj hPY
    ⟨b.1, c.1, hT1Y.ne_bc, rfl⟩ ⟨b'.1, c'.1, hT2Y.ne_bc, rfl⟩
    (hPY.1 _ hb_PY _ hc_PY) (hPY.1 _ hb'_PY _ hc'_PY) hbc_ne
  obtain ⟨tb, htb⟩ := projective_inter_unique_of_subset_plane hProj hPY
    ⟨a.1, c.1, hT1Y.ne_ac, rfl⟩ ⟨a'.1, c'.1, hT2Y.ne_ac, rfl⟩
    (hPY.1 _ ha_PY _ hc_PY) (hPY.1 _ ha'_PY _ hc'_PY) hac_ne
  have htc_mem : tc ∈ line a.1 b.1 ∧ tc ∈ line a'.1 b'.1 := by
    rw [← Set.mem_inter_iff, htc]; exact Set.mem_singleton tc
  have hta_mem : ta ∈ line b.1 c.1 ∧ ta ∈ line b'.1 c'.1 := by
    rw [← Set.mem_inter_iff, hta]; exact Set.mem_singleton ta
  have htb_mem : tb ∈ line a.1 c.1 ∧ tb ∈ line a'.1 c'.1 := by
    rw [← Set.mem_inter_iff, htb]; exact Set.mem_singleton tb
  have htab : ta ≠ tb := fun h => by
    have hta_c : ta = c.1 := by
      by_contra hne
      have hEq : line b.1 c.1 = line a.1 c.1 :=
        IsLine.eq_of_mem_two ⟨b.1, c.1, hT1Y.ne_bc, rfl⟩ ⟨a.1, c.1, hT1Y.ne_ac, rfl⟩
          hta_mem.1 (pair_subset_line b.1 c.1 (by simp))
          (h ▸ htb_mem.1) (pair_subset_line a.1 c.1 (by simp)) hne
      exact hT1Y.not_mem_line_ac (hEq ▸ pair_subset_line b.1 c.1 (by simp))
    have hEq : line o.1 c.1 = line a'.1 c'.1 := by
      rw [hC_cc']; exact line_eq_of_mem (hta_c ▸ h ▸ htb_mem.2)
        (pair_subset_line a'.1 c'.1 (by simp)) hcc'Y
    exact hperspY.o_not_mem_a'c' (hEq ▸ pair_subset_line o.1 c.1 (by simp))
  have htac : ta ≠ tc := fun h => by
    have hta_b : ta = b.1 := by
      by_contra hne
      have hEq : line b.1 c.1 = line a.1 b.1 :=
        IsLine.eq_of_mem_two ⟨b.1, c.1, hT1Y.ne_bc, rfl⟩ ⟨a.1, b.1, hT1Y.ne_ab, rfl⟩
          hta_mem.1 (pair_subset_line b.1 c.1 (by simp))
          (h ▸ htc_mem.1) (pair_subset_line a.1 b.1 (by simp)) hne
      exact hT1Y.not_mem_line_ab (hEq ▸ pair_subset_line b.1 c.1 (by simp))
    have hEq : line o.1 b.1 = line a'.1 b'.1 := by
      rw [hB_bb']; exact line_eq_of_mem (hta_b ▸ h ▸ htc_mem.2)
        (pair_subset_line a'.1 b'.1 (by simp)) hbb'Y
    exact hperspY.o_not_mem_a'b' (hEq ▸ pair_subset_line o.1 b.1 (by simp))
  have htbc : tb ≠ tc := fun h => by
    have htb_a : tb = a.1 := by
      by_contra hne
      have hEq : line a.1 c.1 = line a.1 b.1 :=
        IsLine.eq_of_mem_two ⟨a.1, c.1, hT1Y.ne_ac, rfl⟩ ⟨a.1, b.1, hT1Y.ne_ab, rfl⟩
          htb_mem.1 (pair_subset_line a.1 c.1 (by simp))
          (h ▸ htc_mem.1) (pair_subset_line a.1 b.1 (by simp)) hne
      exact hT1Y.not_mem_line_ab (hEq ▸ pair_subset_line a.1 c.1 (by simp))
    have hEq : line o.1 a.1 = line a'.1 b'.1 := by
      rw [hA_aa']; exact line_eq_of_mem (htb_a ▸ h ▸ htc_mem.2)
        (pair_subset_line a'.1 b'.1 (by simp)) haa'Y
    exact hperspY.o_not_mem_a'b' (hEq ▸ pair_subset_line o.1 a.1 (by simp))
  have hTY_eq : TY = {tc, ta, tb} := by
    change (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
      (line a.1 c.1 ∩ line a'.1 c'.1) = _
    rw [htc, hta, htb]
    ext y; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  have hTY_rk2 : rank TY = 2 := by
    rcases hTY_rk with h0 | h2
    · exfalso
      exact rank_ne_zero_of_nonempty ⟨tc, hTY_eq ▸ by simp⟩ h0
    · exact h2
  have hFTY_line : IsLine (flatHull TY) :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hTY_rk2]⟩
  let TS : Set S := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
  have hTS_pre : TS = (Subtype.val : S → Y) ⁻¹' TY := by
    ext x
    simp only [TS, TY, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      line_subliner_eq_preimage]
  by_cases hH2 : (tc ∈ H ∧ ta ∈ H) ∨ (tc ∈ H ∧ tb ∈ H) ∨ (ta ∈ H ∧ tb ∈ H)
  · left
    have hFTY_sub_H : flatHull TY ⊆ H := by
      rcases hH2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hFTY_line.line_eq (subset_flatHull _ (hTY_eq ▸ by simp))
          (subset_flatHull _ (hTY_eq ▸ by simp)) htac.symm]
        exact hH _ h1 _ h2
      · rw [← hFTY_line.line_eq (subset_flatHull _ (hTY_eq ▸ by simp))
          (subset_flatHull _ (hTY_eq ▸ by simp)) htbc.symm]
        exact hH _ h1 _ h2
      · rw [← hFTY_line.line_eq (subset_flatHull _ (hTY_eq ▸ by simp))
          (subset_flatHull _ (hTY_eq ▸ by simp)) htab]
        exact hH _ h1 _ h2
    have hTS_emp : TS = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      rw [hTS_pre] at hx
      exact x.2.2 (hFTY_sub_H (subset_flatHull _ hx))
    change rank TS = 0
    rw [hTS_emp, rank_empty]
  · right
    have htwo : ∃ u ∈ TS, ∃ v ∈ TS, u ≠ v := by
      push Not at hH2
      by_cases htcH : tc ∈ H
      · exact ⟨⟨ta, trivial, hH2.1 htcH⟩, by rw [hTS_pre, hTY_eq]; simp,
          ⟨tb, trivial, hH2.2.1 htcH⟩, by rw [hTS_pre, hTY_eq]; simp,
          fun h => htab (congrArg Subtype.val h)⟩
      · by_cases htaH : ta ∈ H
        · exact ⟨⟨tc, trivial, htcH⟩, by rw [hTS_pre, hTY_eq]; simp,
            ⟨tb, trivial, hH2.2.2 htaH⟩, by rw [hTS_pre, hTY_eq]; simp,
            fun h => htbc.symm (congrArg Subtype.val h)⟩
        · exact ⟨⟨tc, trivial, htcH⟩, by rw [hTS_pre, hTY_eq]; simp,
            ⟨ta, trivial, htaH⟩, by rw [hTS_pre, hTY_eq]; simp,
            fun h => htac.symm (congrArg Subtype.val h)⟩
    obtain ⟨u, hu, v, hv, huv⟩ := htwo
    refine rank_eq_two_iff_exists_two_subset_line.mpr ⟨u, hu, v, hv, huv, fun x hx => ?_⟩
    rw [line_subliner_eq_preimage]
    change x ∈ TS at hx
    rw [hTS_pre] at hx hu hv
    rw [hFTY_line.line_eq (subset_flatHull _ hu)
      (subset_flatHull _ hv) (Subtype.coe_ne_coe.mpr huv)]
    exact subset_flatHull _ hx

/-- Helper for Proposition 10.6.7 and Corollary 10.9.5: if `Y` is a 4-long projective
completion of a Moufang liner `S`, then the horizon `Set.univ \ S` is flat in `Y`. -/
theorem isFlat_horizon_of_isLong_four_isMoufang {Y : Type u} [Liner Y]
    {S : Set Y} (hPC : IsProjectiveCompletion S) (h4Y : IsLong Y 4) (hM : IsMoufang S) :
    IsFlat (Set.univ \ S : Set Y) := by
  let H : Set Y := Set.univ \ S
  have hProj : IsProjective Y := hPC.2.1
  have h3Y : IsLong Y 3 := hPC.1.1
  have ⟨hRankY, _⟩ := isRanked_and_hasExchange_of_isProjective hProj
  intro x hxH y hyH z hz
  by_cases hzx : z = x
  · exact hzx ▸ hxH
  by_cases hzy : z = y
  · exact hzy ▸ hyH
  have hxy : x ≠ y := fun h => by
    subst h; rw [line_self] at hz; exact hzx (Set.mem_singleton_iff.mp hz)
  have ha_ex : ∃ a : Y, a ∉ flatHull H := by
    by_contra hall; push Not at hall
    exact hPC.1.2 (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨a, ha_not⟩ := ha_ex
  have haS : a ∈ S := by
    by_contra haH; exact ha_not (subset_flatHull H ⟨trivial, haH⟩)
  have hax : a ≠ x := fun h => ha_not (h ▸ subset_flatHull H hxH)
  have haz : a ≠ z := fun h =>
    ha_not (h ▸ isFlat_flatHull H x (subset_flatHull H hxH) y (subset_flatHull H hyH) hz)
  let P : Set Y := flatHull ({a, x, y} : Set Y)
  have ha_not_xy : a ∉ line x y := fun h =>
    ha_not (isFlat_flatHull H x (subset_flatHull H hxH) y (subset_flatHull H hyH) h)
  have hP : IsPlane P := by
    have hpl := isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ ha_not_xy
    rwa [← flatHull_pair x y, flatHull_insert_flatHull] at hpl
  have hP_inter_H : P ∩ flatHull H = line x y := by
    let I : Set Y := P ∩ flatHull H
    have hI_flat : IsFlat I := fun u hu v hv t ht =>
      ⟨hP.1 u hu.1 v hv.1 ht, isFlat_flatHull H u hu.2 v hv.2 ht⟩
    have hsub : line x y ⊆ I := fun t ht =>
      ⟨hP.1 x (subset_flatHull _ (by simp)) y (subset_flatHull _ (by simp)) ht,
        isFlat_flatHull H x (subset_flatHull H hxH) y (subset_flatHull H hyH) ht⟩
    have hI_ne : I ≠ P := fun h =>
      ha_not ((h.symm ▸ subset_flatHull _ (by simp : a ∈ ({a, x, y} : Set Y)) : a ∈ I).2)
    have hI_lt3 : rank I < 3 :=
      lt_of_le_of_ne (hP.2 ▸ rank_mono Set.inter_subset_left) fun h =>
        hI_ne (hRankY I P hI_flat hP.1 Set.inter_subset_left (h.trans hP.2.symm)
          (by rw [h]; exact Cardinal.ofNat_lt_aleph0))
    have hline_rk : rank (line x y) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2
    have hI_rk2 : rank I = 2 := by
      have h1 : ((2 : ℕ) : Cardinal.{u}) ≤ rank I := by
        rw [Nat.cast_ofNat, ← hline_rk]; exact rank_mono hsub
      have h2 : rank I < ((2 + 1 : ℕ) : Cardinal.{u}) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hI_lt3
      simpa only [Nat.cast_ofNat] using cardinal_eq_nat_of_le_of_lt h1 h2
    exact (hRankY (line x y) I (isFlat_line x y) hI_flat hsub (hline_rk.trans hI_rk2.symm)
      (by rw [hline_rk]; exact Cardinal.ofNat_lt_aleph0)).symm
  have hmem_S_of_not_xy : ∀ u ∈ P, u ∉ line x y → u ∈ S := fun u huP huxy => by
    by_contra huH
    exact huxy (hP_inter_H ▸ ⟨huP, subset_flatHull H ⟨trivial, huH⟩⟩)
  have haz_inter_xy : ∀ u ∈ line a z, u ∈ line x y → u = z := fun u hu1 hu2 => by
    by_contra huz
    have hEq : line a z = line x y :=
      IsLine.eq_of_mem_two ⟨a, z, haz, rfl⟩ ⟨x, y, hxy, rfl⟩
        hu1 (pair_subset_line a z (by simp)) hu2 hz huz
    exact ha_not_xy (hEq ▸ pair_subset_line a z (by simp))
  -- 1. Pick b ∈ line a x \ {a, x}
  obtain ⟨b, hb_ax, hba, hbx⟩ := h3Y.exists_third_point hax
  have hbP : b ∈ P := hP.1 a (subset_flatHull _ (by simp)) x (subset_flatHull _ (by simp)) hb_ax
  have hb_xy : b ∉ line x y := fun h => by
    have hEq : line a x = line x y :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨x, y, hxy, rfl⟩
        hb_ax (pair_subset_line a x (by simp)) h (pair_subset_line x y (by simp)) hbx
    exact ha_not_xy (hEq ▸ pair_subset_line a x (by simp))
  have hby : b ≠ y := fun h => by
    rw [h] at hb_xy
    exact hb_xy (pair_subset_line x y (by simp))
  have hb_not_az : b ∉ line a z := fun hb_az => by
    have hEq : line a x = line a z :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨a, z, haz, rfl⟩
        (pair_subset_line a x (by simp)) hb_ax (pair_subset_line a z (by simp)) hb_az hba.symm
    exact hzx (haz_inter_xy x (hEq ▸ pair_subset_line a x (by simp))
      (pair_subset_line x y (by simp))).symm
  -- 2. Construct c ∈ line a z ∩ line y b
  have hzP : z ∈ P := hP.1 x (subset_flatHull _ (by simp)) y (subset_flatHull _ (by simp)) hz
  obtain ⟨c, hc_az, hc_yb⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨a, z, haz, rfl⟩ ⟨y, b, hby.symm, rfl⟩
    (hP.1 a (subset_flatHull _ (by simp)) z hzP)
    (hP.1 y (subset_flatHull _ (by simp)) b hbP)
  have hcP : c ∈ P := hP.1 a (subset_flatHull _ (by simp)) z hzP hc_az
  have hc_xy : c ∉ line x y := fun h => by
    have hcz : c = z := haz_inter_xy c hc_az h
    have hEq : line y b = line x y :=
      IsLine.eq_of_mem_two ⟨y, b, hby.symm, rfl⟩ ⟨x, y, hxy, rfl⟩
        (pair_subset_line y b (Set.mem_insert y _)) (hcz ▸ hc_yb)
        (pair_subset_line x y (Set.mem_insert_of_mem _ (Set.mem_singleton y))) hz (Ne.symm hzy)
    exact hb_xy (hEq ▸ pair_subset_line y b (by simp))
  have hca : c ≠ a := fun h => by
    have ha_yb : a ∈ line y b := h ▸ hc_yb
    have hEq : line a x = line y b :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨y, b, hby.symm, rfl⟩
        (pair_subset_line a x (by simp)) hb_ax ha_yb (pair_subset_line y b (by simp)) hba.symm
    have hEq2 : line a x = line x y :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨x, y, hxy, rfl⟩
        (pair_subset_line a x (by simp)) (hEq ▸ pair_subset_line y b (by simp))
        (pair_subset_line x y (by simp)) (pair_subset_line x y (by simp)) hxy
    exact ha_not_xy (hEq2 ▸ pair_subset_line a x (by simp))
  have hcb : c ≠ b := fun h => hb_not_az (h ▸ hc_az)
  -- 3. Pick b' ∈ line a z \ {a, z, c} (possible since #(line a z) ≥ 4)
  have hb'_ex : ∃ b' ∈ line a z, b' ≠ a ∧ b' ≠ z ∧ b' ≠ c := by
    have hnot_sub : ¬ line a z ⊆ ({a, z, c} : Set Y) := fun hsub => by
      have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
        (h4Y _ ⟨a, z, haz, rfl⟩).trans ((Cardinal.mk_le_mk_of_subset hsub).trans
          (mk_triple_le_three a z c))
      exact not_lt_of_ge h4le3 (by norm_num)
    obtain ⟨b', hb'_az, hb'_not⟩ := Set.not_subset.mp hnot_sub
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb'_not
    exact ⟨b', hb'_az, hb'_not.1, hb'_not.2.1, hb'_not.2.2⟩
  obtain ⟨b', hb'_az, hb'a, hb'z, hb'c⟩ := hb'_ex
  have hb'P : b' ∈ P := hP.1 a (subset_flatHull _ (by simp)) z hzP hb'_az
  have hb'_xy : b' ∉ line x y := fun h => hb'z (haz_inter_xy b' hb'_az h)
  have hbb' : b ≠ b' := fun h => hb_not_az (h ▸ hb'_az)
  -- 4. Pick o ∈ line b b' \ ({b, b'} ∪ line x y) (possible since #(line b b') ≥ 4)
  have ho_ex : ∃ o ∈ line b b', o ≠ b ∧ o ≠ b' ∧ o ∉ line x y := by
    have hne_xy : line b b' ≠ line x y := fun h => hb_xy (h ▸ pair_subset_line b b' (by simp))
    obtain ⟨w, hw⟩ := projective_inter_unique_of_subset_plane hProj hP
      ⟨b, b', hbb', rfl⟩ ⟨x, y, hxy, rfl⟩ (hP.1 b hbP b' hb'P)
      (hP.1 x (subset_flatHull _ (by simp)) y (subset_flatHull _ (by simp))) hne_xy
    have hnot_sub : ¬ line b b' ⊆ ({b, b', w} : Set Y) := fun hsub => by
      have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
        (h4Y _ ⟨b, b', hbb', rfl⟩).trans ((Cardinal.mk_le_mk_of_subset hsub).trans
          (mk_triple_le_three b b' w))
      exact not_lt_of_ge h4le3 (by norm_num)
    obtain ⟨o, ho_bb', ho_not⟩ := Set.not_subset.mp hnot_sub
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ho_not
    refine ⟨o, ho_bb', ho_not.1, ho_not.2.1, fun ho_xy => ho_not.2.2 ?_⟩
    exact Set.mem_singleton_iff.mp (hw ▸ ⟨ho_bb', ho_xy⟩)
  obtain ⟨o, ho_bb', hob, hob', ho_xy⟩ := ho_ex
  have hoP : o ∈ P := hP.1 b hbP b' hb'P ho_bb'
  have ho_az : o ∉ line a z := fun h => by
    have hEq : line b b' = line a z :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨a, z, haz, rfl⟩
        ho_bb' (pair_subset_line b b' (by simp)) h hb'_az hob'
    exact hb_not_az (hEq ▸ pair_subset_line b b' (by simp))
  have ho_ax : o ∉ line a x := fun h => by
    have hEq : line b b' = line a x :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨a, x, hax, rfl⟩
        ho_bb' (pair_subset_line b b' (by simp)) h hb_ax hob
    have hb'_ax : b' ∈ line a x := hEq ▸ pair_subset_line b b' (by simp)
    have hEq2 : line a x = line a z :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨a, z, haz, rfl⟩
        (pair_subset_line a x (by simp)) hb'_ax (pair_subset_line a z (by simp)) hb'_az hb'a.symm
    exact hb_not_az (hEq2 ▸ hb_ax)
  have ho_yb : o ∉ line y b := fun h => by
    have hEq : line b b' = line y b :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨y, b, hby.symm, rfl⟩
        ho_bb' (pair_subset_line b b' (by simp)) h (pair_subset_line y b (by simp)) hob
    have hb'_yb : b' ∈ line y b := hEq ▸ pair_subset_line b b' (by simp)
    have hEq2 : line a z = line y b :=
      IsLine.eq_of_mem_two ⟨a, z, haz, rfl⟩ ⟨y, b, hby.symm, rfl⟩
        hb'_az hc_az hb'_yb hc_yb hb'c
    exact hb_not_az (hEq2 ▸ pair_subset_line y b (by simp))
  have hoa : o ≠ a := fun h => by
    rw [h] at ho_ax; exact ho_ax (pair_subset_line a x (by simp))
  have hoc : o ≠ c := fun h => ho_az (h ▸ hc_az)
  have hxb' : x ≠ b' := fun h => by
    rw [← h] at hb'_xy; exact hb'_xy (pair_subset_line x y (by simp))
  have hyb' : y ≠ b' := fun h => by
    rw [← h] at hb'_xy; exact hb'_xy (pair_subset_line x y (by simp))
  -- 5. Construct a' ∈ line o a ∩ line x b' and c' ∈ line o c ∩ line y b'
  obtain ⟨a', ha'_oa, ha'_xb'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨o, a, hoa, rfl⟩ ⟨x, b', hxb', rfl⟩
    (hP.1 o hoP a (subset_flatHull _ (by simp)))
    (hP.1 x (subset_flatHull _ (by simp)) b' hb'P)
  obtain ⟨c', hc'_oc, hc'_yb'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨o, c, hoc, rfl⟩ ⟨y, b', hyb', rfl⟩
    (hP.1 o hoP c hcP)
    (hP.1 y (subset_flatHull _ (by simp)) b' hb'P)
  have ha'P : a' ∈ P := hP.1 o hoP a (subset_flatHull _ (by simp)) ha'_oa
  have hc'P : c' ∈ P := hP.1 o hoP c hcP hc'_oc
  have ha'_xy : a' ∉ line x y := fun h => by
    by_cases ha'x : a' = x
    · have hEq : line a x = line o a :=
        line_eq_of_mem (pair_subset_line o a (by simp)) (ha'x ▸ ha'_oa) hax
      rw [hEq] at ho_ax
      exact ho_ax (pair_subset_line o a (by simp))
    · have hEq : line x b' = line x y :=
        IsLine.eq_of_mem_two ⟨x, b', hxb', rfl⟩ ⟨x, y, hxy, rfl⟩
          (pair_subset_line x b' (by simp)) ha'_xb'
          (pair_subset_line x y (by simp)) h (Ne.symm ha'x)
      exact hb'_xy (hEq ▸ pair_subset_line x b' (by simp))
  have hc'_xy : c' ∉ line x y := fun h => by
    by_cases hc'y : c' = y
    · have hcy : c ≠ y := fun h2 => by
        rw [h2] at hc_xy
        exact hc_xy (pair_subset_line x y (by simp))
      have hEq : line o c = line c y :=
        (line_eq_of_mem (pair_subset_line o c (by simp)) (hc'y ▸ hc'_oc) hcy).symm
      have hEq2 : line c y = line y b :=
        line_eq_of_mem hc_yb (pair_subset_line y b (by simp)) hcy
      exact ho_yb (hEq2 ▸ hEq ▸ pair_subset_line o c (by simp))
    · have hEq : line y b' = line x y :=
        IsLine.eq_of_mem_two ⟨y, b', hyb', rfl⟩ ⟨x, y, hxy, rfl⟩
          (pair_subset_line y b' (by simp)) hc'_yb'
          (pair_subset_line x y (by simp)) h (Ne.symm hc'y)
      exact hb'_xy (hEq ▸ pair_subset_line y b' (by simp))
  -- 6. Verify all triangle, disjointness, and perspectivity properties
  have hab_eq_ax : line a b = line a x :=
    line_eq_of_mem (pair_subset_line a x (by simp)) hb_ax hba.symm
  have hac_eq_az : line a c = line a z :=
    line_eq_of_mem (pair_subset_line a z (by simp)) hc_az hca.symm
  have hbc_eq_yb : line b c = line y b :=
    line_eq_of_mem (pair_subset_line y b (by simp)) hc_yb hcb.symm
  have hoa'_ne : o ≠ a' := fun h => by
    have ho_xb' : o ∈ line x b' := h ▸ ha'_xb'
    have hEq : line b b' = line x b' :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨x, b', hxb', rfl⟩
        ho_bb' (pair_subset_line b b' (by simp)) ho_xb' (pair_subset_line x b' (by simp)) hob'
    have hEq2 : line b b' = line a x :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨a, x, hax, rfl⟩
        (pair_subset_line b b' (by simp)) (hEq ▸ pair_subset_line x b' (by simp))
        hb_ax (pair_subset_line a x (by simp)) hbx
    exact ho_ax (hEq2 ▸ ho_bb')
  have hoc'_ne : o ≠ c' := fun h => by
    have ho_yb' : o ∈ line y b' := h ▸ hc'_yb'
    have hEq : line b b' = line y b' :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨y, b', hyb', rfl⟩
        ho_bb' (pair_subset_line b b' (by simp)) ho_yb' (pair_subset_line y b' (by simp)) hob'
    have hEq2 : line b b' = line y b :=
      IsLine.eq_of_mem_two ⟨b, b', hbb', rfl⟩ ⟨y, b, hby.symm, rfl⟩
        (pair_subset_line b b' (by simp)) (hEq ▸ pair_subset_line y b' (by simp))
        (pair_subset_line y b (by simp)) (pair_subset_line y b (by simp)) hby
    exact ho_yb (hEq2 ▸ ho_bb')
  have ha'b' : a' ≠ b' := fun h => by
    have hEq : line o a = line a z :=
      IsLine.eq_of_mem_two ⟨o, a, hoa, rfl⟩ ⟨a, z, haz, rfl⟩
        (pair_subset_line o a (by simp)) (h ▸ ha'_oa) (pair_subset_line a z (by simp))
        hb'_az hb'a.symm
    exact ho_az (hEq ▸ pair_subset_line o a (by simp))
  have hb'c' : b' ≠ c' := fun h => by
    have hEq : line o c = line a z :=
      IsLine.eq_of_mem_two ⟨o, c, hoc, rfl⟩ ⟨a, z, haz, rfl⟩
        (pair_subset_line o c (by simp)) (h ▸ hc'_oc) hc_az hb'_az hb'c.symm
    exact ho_az (hEq ▸ pair_subset_line o c (by simp))
  have ha'b'_eq : line a' b' = line x b' :=
    line_eq_of_mem ha'_xb' (pair_subset_line x b' (by simp)) ha'b'
  have hb'c'_eq : line b' c' = line y b' :=
    line_eq_of_mem (pair_subset_line y b' (by simp)) hc'_yb' hb'c'
  have haa' : a ≠ a' := fun h => by
    have hEq : line a x = line x b' :=
      line_eq_of_mem (h ▸ ha'_xb') (pair_subset_line x b' (by simp)) hax
    have hEq2 : line a x = line a z :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨a, z, haz, rfl⟩
        (pair_subset_line a x (by simp)) (hEq ▸ pair_subset_line x b' (by simp))
        (pair_subset_line a z (by simp)) hb'_az hb'a.symm
    exact hb_not_az (hEq2 ▸ hb_ax)
  have hcc' : c ≠ c' := fun h => by
    have hcy : c ≠ y := fun h2 => by
      rw [h2] at hc_xy; exact hc_xy (pair_subset_line x y (by simp))
    have hEq : line y b = line y b' :=
      (line_eq_of_mem (pair_subset_line y b (by simp)) hc_yb hcy.symm).symm.trans
        (line_eq_of_mem (pair_subset_line y b' (by simp)) (h ▸ hc'_yb') hcy.symm)
    have hEq2 : line a z = line y b :=
      IsLine.eq_of_mem_two ⟨a, z, haz, rfl⟩ ⟨y, b, hby.symm, rfl⟩
        hb'_az hc_az (hEq ▸ pair_subset_line y b' (by simp)) hc_yb hb'c
    exact hb_not_az (hEq2 ▸ pair_subset_line y b (by simp))
  have hc_not_ab : c ∉ line a b := fun h => by
    rw [hab_eq_ax] at h
    have hEq : line a x = line a z :=
      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨a, z, haz, rfl⟩
        (pair_subset_line a x (by simp)) h (pair_subset_line a z (by simp)) hc_az hca.symm
    exact hb_not_az (hEq ▸ hb_ax)
  have hc'_not_a'b' : c' ∉ line a' b' := fun h => by
    rw [ha'b'_eq] at h
    have hEq : line x b' = line y b' :=
      IsLine.eq_of_mem_two ⟨x, b', hxb', rfl⟩ ⟨y, b', hyb', rfl⟩
        (pair_subset_line x b' (by simp)) h (pair_subset_line y b' (by simp)) hc'_yb' hb'c'
    have hEq2 : line x b' = line x y :=
      IsLine.eq_of_mem_two ⟨x, b', hxb', rfl⟩ ⟨x, y, hxy, rfl⟩
        (pair_subset_line x b' (by simp)) (hEq ▸ pair_subset_line y b' (by simp))
        (pair_subset_line x y (by simp)) (pair_subset_line x y (by simp)) hxy
    exact hb'_xy (hEq2 ▸ pair_subset_line x b' (by simp))
  -- 7. Apply Moufang in S to (aS, bS, cS) and (a'S, b'S, c'S)
  let oS : S := ⟨o, hmem_S_of_not_xy o hoP ho_xy⟩
  let aS : S := ⟨a, haS⟩
  let bS : S := ⟨b, hmem_S_of_not_xy b hbP hb_xy⟩
  let cS : S := ⟨c, hmem_S_of_not_xy c hcP hc_xy⟩
  let a'S : S := ⟨a', hmem_S_of_not_xy a' ha'P ha'_xy⟩
  let b'S : S := ⟨b', hmem_S_of_not_xy b' hb'P hb'_xy⟩
  let c'S : S := ⟨c', hmem_S_of_not_xy c' hc'P hc'_xy⟩
  have hdisjS : DisjointTriangles aS bS cS a'S b'S c'S := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u ⟨hu1, hu2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu1 hu2
    have hval : ∀ {p q : S}, p = q → p.1 = q.1 := congrArg Subtype.val
    rcases hu1 with rfl | rfl | rfl
    · rcases hu2 with h | h | h
      · exact haa' (hval h)
      · exact hb'a.symm (hval h)
      · have heq : a = c' := hval h
        rw [← heq] at hc'_oc
        exact ho_az (IsLine.eq_of_mem_two ⟨o, c, hoc, rfl⟩ ⟨a, z, haz, rfl⟩
          hc'_oc (pair_subset_line o c (by simp))
          (pair_subset_line a z (by simp)) hc_az hca.symm ▸ pair_subset_line o c (by simp))
    · rcases hu2 with h | h | h
      · have heq : b = a' := hval h
        rw [← heq] at ha'_oa
        have hEq : line a b = line o a :=
          line_eq_of_mem (pair_subset_line o a (by simp)) ha'_oa hba.symm
        rw [hab_eq_ax] at hEq
        exact ho_ax (hEq ▸ pair_subset_line o a (by simp))
      · exact hbb' (hval h)
      · have heq : b = c' := hval h
        rw [← heq] at hc'_oc
        exact ho_yb (IsLine.eq_of_mem_two ⟨o, c, hoc, rfl⟩ ⟨y, b, hby.symm, rfl⟩
          hc'_oc (pair_subset_line o c (by simp))
          (pair_subset_line y b (by simp)) hc_yb hcb.symm ▸ pair_subset_line o c (by simp))
    · rcases hu2 with h | h | h
      · have heq : c = a' := hval h
        rw [← heq] at ha'_oa
        exact ho_az (IsLine.eq_of_mem_two ⟨o, a, hoa, rfl⟩ ⟨a, z, haz, rfl⟩
          (pair_subset_line o a (by simp)) ha'_oa (pair_subset_line a z (by simp))
          hc_az hca.symm ▸ pair_subset_line o a (by simp))
      · exact hb'c.symm (hval h)
      · exact hcc' (hval h)
  have hOA_eq : line o a = line o a' :=
    (line_eq_of_mem (pair_subset_line o a (by simp)) ha'_oa hoa'_ne).symm
  have hOB_eq : line o b = line o b' :=
    (line_eq_of_mem ho_bb' (pair_subset_line b b' (by simp)) hob).trans
      (line_eq_of_mem ho_bb' (pair_subset_line b b' (by simp)) hob').symm
  have hOC_eq : line o c = line o c' :=
    (line_eq_of_mem (pair_subset_line o c (by simp)) hc'_oc hoc'_ne).symm
  have hperspS : AreCentrallyPerspective aS bS cS a'S b'S c'S := by
    refine ⟨oS,
      isTriangle_iff_ne_and_not_mem_line.mpr ⟨fun h => hba.symm (congrArg Subtype.val h),
        fun h => hc_not_ab (by rwa [line_subliner_eq_preimage] at h)⟩,
      isTriangle_iff_ne_and_not_mem_line.mpr ⟨fun h => ha'b' (congrArg Subtype.val h),
        fun h => hc'_not_a'b' (by rwa [line_subliner_eq_preimage] at h)⟩,
      ⟨oS, aS, fun h => hoa (congrArg Subtype.val h), rfl⟩,
      ⟨oS, bS, fun h => hob (congrArg Subtype.val h), rfl⟩,
      ⟨oS, cS, fun h => hoc (congrArg Subtype.val h), rfl⟩,
      by rw [line_subliner_eq_preimage, line_subliner_eq_preimage]; exact congrArg _ hOA_eq,
      by rw [line_subliner_eq_preimage, line_subliner_eq_preimage]; exact congrArg _ hOB_eq,
      by rw [line_subliner_eq_preimage, line_subliner_eq_preimage]; exact congrArg _ hOC_eq,
      ?_, ?_, ?_⟩
    · intro h
      have hb_oa : b ∈ line o a := by
        have : bS ∈ line oS aS := h ▸ pair_subset_line oS bS (by simp)
        rwa [line_subliner_eq_preimage] at this
      exact ho_ax (hab_eq_ax ▸ line_eq_of_mem (pair_subset_line o a (by simp)) hb_oa hba.symm ▸
        pair_subset_line o a (by simp))
    · intro h
      have hc_oa : c ∈ line o a := by
        have : cS ∈ line oS aS := h ▸ pair_subset_line oS cS (by simp)
        rwa [line_subliner_eq_preimage] at this
      exact ho_az (hac_eq_az ▸ line_eq_of_mem (pair_subset_line o a (by simp)) hc_oa hca.symm ▸
        pair_subset_line o a (by simp))
    · intro h
      have hc_ob : c ∈ line o b := by
        have : cS ∈ line oS bS := h ▸ pair_subset_line oS cS (by simp)
        rwa [line_subliner_eq_preimage] at this
      exact ho_yb (hbc_eq_yb ▸ line_eq_of_mem (pair_subset_line o b (by simp)) hc_ob hcb.symm ▸
        pair_subset_line o b (by simp))
  have hb'_in_acS : b'S ∈ line aS cS := by
    rw [line_subliner_eq_preimage]; exact hac_eq_az.symm ▸ hb'_az
  have hrk := hM aS bS cS a'S b'S c'S hdisjS hperspS hb'_in_acS
  -- Show line aS bS ∩ line a'S b'S = ∅ and line bS cS ∩ line b'S c'S = ∅
  have hab_emp : line aS bS ∩ line a'S b'S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu1, hu2⟩
    rw [line_subliner_eq_preimage] at hu1 hu2
    have hne : line a b ≠ line a' b' := fun h =>
      hb_not_az (by rw [hab_eq_ax, ha'b'_eq] at h
                    have : b' ∈ line a x := h ▸ pair_subset_line x b' (by simp)
                    have hEq : line a x = line a z :=
                      IsLine.eq_of_mem_two ⟨a, x, hax, rfl⟩ ⟨a, z, haz, rfl⟩
                        (pair_subset_line a x (by simp)) this
                        (pair_subset_line a z (by simp)) hb'_az hb'a.symm
                    exact hEq ▸ hb_ax)
    have hux : u.1 = x := by
      by_contra hne2
      exact hne (IsLine.eq_of_mem_two ⟨a, b, hba.symm, rfl⟩ ⟨a', b', ha'b', rfl⟩
        hu1 (hab_eq_ax ▸ pair_subset_line a x (by simp))
        hu2 (ha'b'_eq ▸ pair_subset_line x b' (by simp)) hne2)
    exact hxH.2 (hux ▸ u.2)
  have hbc_emp : line bS cS ∩ line b'S c'S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro u ⟨hu1, hu2⟩
    rw [line_subliner_eq_preimage] at hu1 hu2
    have hne : line b c ≠ line b' c' := fun h =>
      hb_not_az (by rw [hbc_eq_yb, hb'c'_eq] at h
                    have : b' ∈ line y b := h ▸ pair_subset_line y b' (by simp)
                    have hEq : line a z = line y b :=
                      IsLine.eq_of_mem_two ⟨a, z, haz, rfl⟩ ⟨y, b, hby.symm, rfl⟩
                        hb'_az hc_az this hc_yb hb'c
                    exact hEq ▸ pair_subset_line y b (by simp))
    have huy : u.1 = y := by
      by_contra hne2
      exact hne (IsLine.eq_of_mem_two ⟨b, c, hcb.symm, rfl⟩ ⟨b', c', hb'c', rfl⟩
        hu1 (hbc_eq_yb ▸ pair_subset_line y b (by simp))
        hu2 (hb'c'_eq ▸ pair_subset_line y b' (by simp)) hne2)
    exact hyH.2 (huy ▸ u.2)
  change rank ((line aS bS ∩ line a'S b'S) ∪ (line bS cS ∩ line b'S c'S) ∪
    (line aS cS ∩ line a'S c'S)) = 0 ∨
    rank ((line aS bS ∩ line a'S b'S) ∪ (line bS cS ∩ line b'S c'S) ∪
    (line aS cS ∩ line a'S c'S)) = 2 at hrk
  rw [hab_emp, hbc_emp, Set.empty_union, Set.empty_union] at hrk
  have ha'c'_ne : a' ≠ c' := fun h => hc'_not_a'b' (h ▸ pair_subset_line a' b' (by simp))
  have hac_ne_a'c' : line a c ≠ line a' c' := fun h => by
    have ha'_ac : a' ∈ line a c := h ▸ pair_subset_line a' c' (by simp)
    have hEq : line o a = line a c :=
      IsLine.eq_of_mem_two ⟨o, a, hoa, rfl⟩ ⟨a, c, hca.symm, rfl⟩
        (pair_subset_line o a (by simp)) ha'_oa (pair_subset_line a c (by simp)) ha'_ac haa'
    exact ho_az (hac_eq_az ▸ hEq ▸ pair_subset_line o a (by simp))
  have hac_emp : line aS cS ∩ line a'S c'S = ∅ := by
    rcases hrk with h0 | h2
    · exact Set.eq_empty_iff_forall_notMem.mpr fun u hu =>
        rank_ne_zero_of_nonempty ⟨u, hu⟩ h0
    · exfalso
      have hsubsing : (line aS cS ∩ line a'S c'S).Subsingleton := fun u hu v hv => by
        by_contra huv
        rw [line_subliner_eq_preimage] at hu hv
        exact hac_ne_a'c' (IsLine.eq_of_mem_two ⟨a, c, hca.symm, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩
          hu.1 hv.1 hu.2 hv.2 (Subtype.coe_ne_coe.mpr huv))
      have hle1 : rank (line aS cS ∩ line a'S c'S) ≤ 1 :=
        (rank_le_mk _).trans (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsubsing)
      exact not_lt_of_ge (h2 ▸ hle1) (by norm_num)
  -- In projective Y, line a c ∩ line a' c' is nonempty; its point must be z ∈ H
  obtain ⟨w, hw_ac, hw_a'c'⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨a, c, hca.symm, rfl⟩ ⟨a', c', ha'c'_ne, rfl⟩
    (hP.1 a (subset_flatHull _ (by simp)) c hcP) (hP.1 a' ha'P c' hc'P)
  have hwH : w ∈ H := by
    refine ⟨trivial, fun hwS => ?_⟩
    let wS : S := ⟨w, hwS⟩
    have hw_in : wS ∈ line aS cS ∩ line a'S c'S := by
      rw [line_subliner_eq_preimage, line_subliner_eq_preimage]; exact ⟨hw_ac, hw_a'c'⟩
    exact Set.notMem_empty wS (hac_emp ▸ hw_in)
  have hwz : w = z :=
    haz_inter_xy w (hac_eq_az ▸ hw_ac)
      (hP_inter_H ▸ ⟨hP.1 a (subset_flatHull _ (by simp)) c hcP hw_ac, subset_flatHull H hwH⟩)
  exact hwz ▸ hwH

/-- **Proposition 10.6.7.** If `Y` is a projective completion of a 3-long Moufang liner `S`,
then the horizon `Set.univ \ S` is flat in `Y` and `S` is completely regular. -/
theorem isFlat_horizon_and_isCompletelyRegular_of_isMoufang {Y : Type u} [Liner Y]
    {S : Set Y} (hPC : IsProjectiveCompletion S) (h3S : IsLong S 3) (hM : IsMoufang S) :
    IsFlat (Set.univ \ S : Set Y) ∧ IsCompletelyRegular S := by
  have hProj : IsProjective Y := hPC.2.1
  have h3Y : IsLong Y 3 := hPC.1.1
  have hH_flat : IsFlat (Set.univ \ S : Set Y) := by
    by_cases hHemp : (Set.univ \ S : Set Y) = ∅
    · exact hHemp ▸ isFlat_empty
    · obtain ⟨x, hxH⟩ := Set.nonempty_iff_ne_empty.mpr hHemp
      have ha_ex : ∃ a : Y, a ∉ flatHull (Set.univ \ S : Set Y) := by
        by_contra hall; push Not at hall
        exact hPC.1.2 (Set.eq_univ_iff_forall.mpr hall)
      obtain ⟨a, ha_not⟩ := ha_ex
      have hax : a ≠ x := fun h => ha_not (h ▸ subset_flatHull _ hxH)
      obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isLong_three_and_isProjective h3Y hProj
      have hLine_S : IsLine ((Subtype.val : S → Y) ⁻¹' line a x) :=
        isLine_preimage_of_isCompletion hPC.1 ⟨a, x, hax, rfl⟩
          (fun hsub => ha_not (hsub (pair_subset_line a x (by simp))))
      have h3le : (3 : Cardinal.{u}) ≤ #(line a x ∩ S : Set Y) := by
        have hEq : Subtype.val '' ((Subtype.val : S → Y) ⁻¹' line a x) = line a x ∩ S := by
          ext u; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact ⟨hv, v.2⟩
          · rintro ⟨hu1, hu2⟩; exact ⟨⟨u, hu2⟩, hu1, rfl⟩
        rw [← hEq, Cardinal.mk_image_eq Subtype.val_injective]
        exact h3S _ hLine_S
      have h4Y : IsLong Y 4 := by
        have h4le : (4 : Cardinal.{u}) ≤ #(line a x) := by
          have hx_not : x ∉ (line a x ∩ S : Set Y) := fun h => hxH.2 h.2
          have hsub : insert x (line a x ∩ S) ⊆ line a x :=
            Set.insert_subset (pair_subset_line a x (by simp)) Set.inter_subset_left
          calc (4 : Cardinal.{u}) = 3 + 1 := by norm_num
            _ ≤ #(line a x ∩ S : Set Y) + 1 := add_le_add h3le le_rfl
            _ = #(insert x (line a x ∩ S) : Set Y) := (Cardinal.mk_insert hx_not).symm
            _ ≤ #(line a x) := Cardinal.mk_le_mk_of_subset hsub
        intro L hL
        rw [h2μ.mk_line hL, ← h2μ.mk_line_pair hax]
        exact h4le
      exact isFlat_horizon_of_isLong_four_isMoufang hPC h4Y hM
  refine ⟨hH_flat, ?_⟩
  by_cases hProjS : IsProjective S
  · rw [isCompletelyRegular_iff]
    have hRegS : IsRegular S := (flat_horizon_props hPC h3S hH_flat).2.1
    have hPPS : IsParaPlayfair S := (isParaPlayfair_iff_isFlat_horizon hPC).mpr hH_flat
    refine ⟨hRegS, hPPS, fun L Λ hconc hBL _ _ _ _ => ?_⟩
    exfalso
    have h3rkS : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set S) := by
      have hpl := hconc.isPlane_flatHull_union
      rw [← hpl.2, rank_flatHull]
      exact rank_mono (Set.subset_univ _)
    obtain ⟨L', hL', hdisj, hcop⟩ := exists_disjoint_coplanar_of_isBolyaiLine h3rkS hBL
    have ⟨u, v, _, hL'_eq⟩ := hL'
    have huL' : u ∈ L' := hL'_eq ▸ pair_subset_line u v (by simp)
    have hu_not_L : u ∉ L := fun huL => Set.notMem_empty u (hdisj ▸ ⟨huL, huL'⟩)
    have hP_rk : rank (L ∪ L') = 3 := by
      apply le_antisymm hcop.2.2
      have hpl := isPlane_flatHull_insert hBL.1 hu_not_L
      rw [← hpl.2, rank_flatHull]
      exact rank_mono (Set.insert_subset (Or.inr huL') Set.subset_union_left)
    have hP : IsPlane (flatHull (L ∪ L')) := ⟨isFlat_flatHull _, by rw [rank_flatHull, hP_rk]⟩
    obtain ⟨p, hpL, hpL'⟩ := hProjS.inter_nonempty_of_subset_plane hP hBL.1 hL'
      (Set.subset_union_left.trans (subset_flatHull _))
      (Set.subset_union_right.trans (subset_flatHull _))
    exact Set.notMem_empty p (hdisj ▸ ⟨hpL, hpL'⟩)
  · have hiff := (isCompletelyRegular_tfae hProjS).out 3 1
    exact hiff.mp
      ⟨(flat_horizon_props hPC h3S hH_flat).2.1, Y, inferInstance, S,
        ⟨{ toEquiv := Equiv.refl S, map_L_iff := by intro _ _ _; rfl }⟩, hPC, hH_flat⟩

end Liner
