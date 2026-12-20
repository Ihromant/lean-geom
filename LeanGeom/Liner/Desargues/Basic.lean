import LeanGeom.Liner.Desargues.Projective
import LeanGeom.Liner.Completion

/-!
# Desarguesian Liners (Chapter 10, §10.4)

This file defines Desarguesian liners (Definition 10.4.1) and establishes their basic
characterizations and main families of examples (Theorems 10.4.2–10.4.6, Propositions 10.4.7,
10.4.9, and Corollary 10.4.8).

## Main definitions
* `Liner.IsDesarguesian`: a liner in which every pair of disjoint centrally perspective
  triangles in a plane has side-intersection set `T` of rank `0` or `2` (Definition 10.4.1).

## Main results
* `Liner.isDesarguesian_iff_of_isProclus_isWeaklyModular`: Theorem 10.4.2.
* `Liner.isDesarguesian_iff_forall_threeLong_plane_of_isProclus`: Theorem 10.4.3.
* `Liner.isDesarguesian_sdiff_of_isProjective`: Theorem 10.4.4.
* `Liner.isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three`: Theorem 10.4.5.
* `Liner.isDesarguesian_of_isBalanced_isRegular_rank_ne_three`: Theorem 10.4.6.
* `Liner.isDesarguesian_of_isAffine_mk_line_le_three`: Proposition 10.4.7.
* `Liner.isDesarguesian_of_isAffine_rank_ne_three`: Corollary 10.4.8.
* `Liner.isDesarguesian_of_isSteiner_isKRegular_three`: Proposition 10.4.9.
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 10.4.1.** A liner `X` is *Desarguesian* if for every plane `P ⊆ X` and
centrally perspective disjoint triangles `a b c` and `a' b' c'` in `P`, the set
`T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')`
has `rank T = 0 ∨ rank T = 2`. -/
def IsDesarguesian (X : Type u) [Liner X] : Prop :=
  ∀ (P : Set X), IsPlane P →
    ∀ (a b c a' b' c' : X),
      a ∈ P → b ∈ P → c ∈ P → a' ∈ P → b' ∈ P → c' ∈ P →
      DisjointTriangles a b c a' b' c' →
      AreCentrallyPerspective a b c a' b' c' →
      let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
      rank T = 0 ∨ rank T = 2

/-- Isomorphism invariance of `IsDesarguesian`. -/
theorem LinerEquiv.isDesarguesian_iff {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsDesarguesian X ↔ IsDesarguesian Y := by
  have hfwd : ∀ {A B : Type u} [Liner A] [Liner B] (f : LinerEquiv A B),
      IsDesarguesian A → IsDesarguesian B := by
    intro A B _ _ f hA P hP a b c a' b' c' ha hb hc ha' hb' hc' hdisj hpersp
    let P₀ : Set A := f.symm '' P
    have hP₀ : IsPlane P₀ := (f.symm.isPlane_image_iff P).mpr hP
    have hdisj₀ : DisjointTriangles (f.symm a) (f.symm b) (f.symm c)
        (f.symm a') (f.symm b') (f.symm c') := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x ⟨hx1, hx2⟩
      have hfx1 : f x ∈ ({a, b, c} : Set B) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 ⊢
        rcases hx1 with rfl | rfl | rfl <;> simp [LinerEquiv.symm]
      have hfx2 : f x ∈ ({a', b', c'} : Set B) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx2 ⊢
        rcases hx2 with rfl | rfl | rfl <;> simp [LinerEquiv.symm]
      exact Set.notMem_empty (f x) (hdisj ▸ ⟨hfx1, hfx2⟩)
    have hpersp₀ : AreCentrallyPerspective (f.symm a) (f.symm b) (f.symm c)
        (f.symm a') (f.symm b') (f.symm c') := by
      obtain ⟨o, hT1, hT2, hLoa, hLob, hLoc, hoa, hob, hoc, hab, hac, hbc⟩ := hpersp
      refine ⟨f.symm o, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h : ({f.symm a, f.symm b, f.symm c} : Set A) = f.symm '' {a, b, c} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨a, Or.inl rfl, rfl⟩
            · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
          · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp
        change rank ({f.symm a, f.symm b, f.symm c} : Set A) = 3
        rw [h, f.symm.rank_image]; exact hT1
      · have h : ({f.symm a', f.symm b', f.symm c'} : Set A) = f.symm '' {a', b', c'} := by
          ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
          constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨a', Or.inl rfl, rfl⟩
            · exact ⟨b', Or.inr (Or.inl rfl), rfl⟩
            · exact ⟨c', Or.inr (Or.inr rfl), rfl⟩
          · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> simp
        change rank ({f.symm a', f.symm b', f.symm c'} : Set A) = 3
        rw [h, f.symm.rank_image]; exact hT2
      · rw [← f.symm.image_line]; exact (f.symm.isLine_image_iff _).mpr hLoa
      · rw [← f.symm.image_line]; exact (f.symm.isLine_image_iff _).mpr hLob
      · rw [← f.symm.image_line]; exact (f.symm.isLine_image_iff _).mpr hLoc
      · rw [← f.symm.image_line, ← f.symm.image_line, hoa]
      · rw [← f.symm.image_line, ← f.symm.image_line, hob]
      · rw [← f.symm.image_line, ← f.symm.image_line, hoc]
      · intro h; apply hab
        rw [← f.symm.image_line, ← f.symm.image_line] at h
        exact f.symm.injective.image_injective h
      · intro h; apply hac
        rw [← f.symm.image_line, ← f.symm.image_line] at h
        exact f.symm.injective.image_injective h
      · intro h; apply hbc
        rw [← f.symm.image_line, ← f.symm.image_line] at h
        exact f.symm.injective.image_injective h
    have hres := hA P₀ hP₀ (f.symm a) (f.symm b) (f.symm c) (f.symm a') (f.symm b') (f.symm c')
      ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩ ⟨c', hc', rfl⟩
      hdisj₀ hpersp₀
    have hT_img : f.symm '' ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪
        (line a c ∩ line a' c')) =
        (line (f.symm a) (f.symm b) ∩ line (f.symm a') (f.symm b')) ∪
        (line (f.symm b) (f.symm c) ∩ line (f.symm b') (f.symm c')) ∪
        (line (f.symm a) (f.symm c) ∩ line (f.symm a') (f.symm c')) := by
      simp only [Set.image_union, Set.image_inter f.symm.injective, f.symm.image_line]
    change rank _ = 0 ∨ rank _ = 2
    rw [← f.symm.rank_image, hT_img]
    exact hres
  exact ⟨hfwd e, hfwd e.symm⟩

/-- Every liner of rank `≤ 2` is vacuously Desarguesian. -/
theorem isDesarguesian_of_rank_univ_le_two (hrk : rank (Set.univ : Set X) ≤ 2) :
    IsDesarguesian X := by
  intro P hP
  exfalso
  have h3le2 : (3 : Cardinal.{u}) ≤ 2 :=
    (hP.2 ▸ rank_mono (Set.subset_univ P)).trans hrk
  exact not_lt_of_ge h3le2 (by norm_num)

/-- **Theorem 10.4.2.** A Proclus weakly modular liner `X` is Desarguesian if and only if
for every pair of centrally perspective disjoint triangles `a b c` and `a' b' c'` in `X`,
the side-intersection set `T` has `rank T = 0 ∨ rank T = 2`. -/
theorem isDesarguesian_iff_of_isProclus_isWeaklyModular
    (hProclus : IsProclus X) (hWM : IsWeaklyModular X) :
    IsDesarguesian X ↔
      ∀ (a b c a' b' c' : X),
        DisjointTriangles a b c a' b' c' →
        AreCentrallyPerspective a b c a' b' c' →
        let T := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
        rank T = 0 ∨ rank T = 2 := by
  constructor
  · intro hDes a b c a' b' c' hdisj hpersp
    by_cases hPQ : flatHull ({a, b, c} : Set X) = flatHull ({a', b', c'} : Set X)
    · have hP : IsPlane (flatHull ({a, b, c} : Set X)) :=
        ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hpersp.choose_spec.1⟩
      exact hDes _ hP a b c a' b' c'
        (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
        (hPQ ▸ subset_flatHull _ (by simp)) (hPQ ▸ subset_flatHull _ (by simp))
        (hPQ ▸ subset_flatHull _ (by simp)) hdisj hpersp
    · obtain ⟨o, ho⟩ := hpersp
      let A := line o a
      let B := line o b
      let C := line o c
      have hAB : A ≠ B := ho.2.2.2.2.2.2.2.2.1
      have hAC : A ≠ C := ho.2.2.2.2.2.2.2.2.2.1
      have hBC : B ≠ C := ho.2.2.2.2.2.2.2.2.2.2
      have hpara : AreParaconcurrent ({A, B, C} : Set (Set X)) := by
        right
        refine ⟨?_, o, ?_, ?_⟩
        · intro L hL
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
          rcases hL with rfl | rfl | rfl
          · exact ho.2.2.1
          · exact ho.2.2.2.1
          · exact ho.2.2.2.2.1
        · intro L hL
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
          rcases hL with rfl | rfl | rfl <;> exact pair_subset_line _ _ (by simp)
        · intro x hx
          have hxA : x ∈ A := hx A (by simp)
          have hxB : x ∈ B := hx B (by simp)
          by_contra hxo
          exact hAB (ho.2.2.1.eq_of_mem_two ho.2.2.2.1 hxA (pair_subset_line o a (by simp))
            hxB (pair_subset_line o b (by simp)) hxo)
      have hmem_diff : ∀ {L₁ L₂ : Set X} {u : X}, IsLine L₁ → IsLine L₂ → L₁ ≠ L₂ →
          o ∈ L₁ → o ∈ L₂ → u ∈ L₁ → o ≠ u → u ∉ L₂ := fun hL₁ hL₂ hne ho₁ ho₂ hu₁ hou hu₂ =>
        hne (hL₁.eq_of_mem_two hL₂ ho₁ hu₁ ho₂ hu₂ hou)
      have ha : a ∈ A \ (B ∪ C) := ⟨pair_subset_line o a (by simp), by
        rintro (h | h)
        · exact hmem_diff ho.2.2.1 ho.2.2.2.1 hAB (pair_subset_line o a (by simp))
            (pair_subset_line o b (by simp)) (pair_subset_line o a (by simp)) ho.ne_oa h
        · exact hmem_diff ho.2.2.1 ho.2.2.2.2.1 hAC (pair_subset_line o a (by simp))
            (pair_subset_line o c (by simp)) (pair_subset_line o a (by simp)) ho.ne_oa h⟩
      have hb : b ∈ B \ (A ∪ C) := ⟨pair_subset_line o b (by simp), by
        rintro (h | h)
        · exact hmem_diff ho.2.2.2.1 ho.2.2.1 hAB.symm (pair_subset_line o b (by simp))
            (pair_subset_line o a (by simp)) (pair_subset_line o b (by simp)) ho.ne_ob h
        · exact hmem_diff ho.2.2.2.1 ho.2.2.2.2.1 hBC (pair_subset_line o b (by simp))
            (pair_subset_line o c (by simp)) (pair_subset_line o b (by simp)) ho.ne_ob h⟩
      have hc : c ∈ C \ (A ∪ B) := ⟨pair_subset_line o c (by simp), by
        rintro (h | h)
        · exact hmem_diff ho.2.2.2.2.1 ho.2.2.1 hAC.symm (pair_subset_line o c (by simp))
            (pair_subset_line o a (by simp)) (pair_subset_line o c (by simp)) ho.ne_oc h
        · exact hmem_diff ho.2.2.2.2.1 ho.2.2.2.1 hBC.symm (pair_subset_line o c (by simp))
            (pair_subset_line o b (by simp)) (pair_subset_line o c (by simp)) ho.ne_oc h⟩
      have ha'A : a' ∈ A := by
        change a' ∈ line o a; rw [ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)
      have hb'B : b' ∈ B := by
        change b' ∈ line o b; rw [ho.2.2.2.2.2.2.1]; exact pair_subset_line o b' (by simp)
      have hc'C : c' ∈ C := by
        change c' ∈ line o c; rw [ho.2.2.2.2.2.2.2.1]; exact pair_subset_line o c' (by simp)
      have ha' : a' ∈ A \ (B ∪ C) := ⟨ha'A, by
        rintro (h | h)
        · exact hmem_diff ho.2.2.1 ho.2.2.2.1 hAB (pair_subset_line o a (by simp))
            (pair_subset_line o b (by simp)) ha'A ho.ne_oa' h
        · exact hmem_diff ho.2.2.1 ho.2.2.2.2.1 hAC (pair_subset_line o a (by simp))
            (pair_subset_line o c (by simp)) ha'A ho.ne_oa' h⟩
      have hb' : b' ∈ B \ (A ∪ C) := ⟨hb'B, by
        rintro (h | h)
        · exact hmem_diff ho.2.2.2.1 ho.2.2.1 hAB.symm (pair_subset_line o b (by simp))
            (pair_subset_line o a (by simp)) hb'B ho.ne_ob' h
        · exact hmem_diff ho.2.2.2.1 ho.2.2.2.2.1 hBC (pair_subset_line o b (by simp))
            (pair_subset_line o c (by simp)) hb'B ho.ne_ob' h⟩
      have hc' : c' ∈ C \ (A ∪ B) := ⟨hc'C, by
        rintro (h | h)
        · exact hmem_diff ho.2.2.2.2.1 ho.2.2.1 hAC.symm (pair_subset_line o c (by simp))
            (pair_subset_line o a (by simp)) hc'C ho.ne_oc' h
        · exact hmem_diff ho.2.2.2.2.1 ho.2.2.2.1 hBC.symm (pair_subset_line o c (by simp))
            (pair_subset_line o b (by simp)) hc'C ho.ne_oc' h⟩
      have haa' : a ≠ a' := fun h =>
        not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
      have hbb' : b ≠ b' := fun h =>
        not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
      have hcc' : c ≠ c' := fun h =>
        not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
      have hP : IsPlane (flatHull ({a, b, c} : Set X)) :=
        ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ho.1⟩
      have hQ : IsPlane (flatHull ({a', b', c'} : Set X)) :=
        ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ho.2.1⟩
      exact desargues_proclus hProclus hWM hpara ha ha' haa' hb hb' hbb' hc hc' hcc' hP hQ hPQ
  · intro h P _ a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
    exact h a b c a' b' c' hdisj hpersp

/-- For a flat `F` of rank `≤ 3` in a 3-ranked liner `X`, the rank of any subset `S ⊆ F`
in the subliner `F` equals the rank of `Subtype.val '' S` in `X`. -/
private lemma rank_subliner_eq_of_isFlat (h3ex : HasKExchange X 3) {F : Set X} (hF : IsFlat F)
    (hFrk : rank F ≤ 3) (S : Set F) :
    rank S = rank (Subtype.val '' S) := by
  have hflat_img : ∀ B : Set F, flatHull (Subtype.val '' B) = Subtype.val '' flatHull B := by
    intro B
    refine Set.Subset.antisymm (flatHull_minimal ?_ (Set.image_mono (subset_flatHull B)))
      (image_flatHull_subset_flatHull_image B)
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ z hz
    rw [← val_image_line_of_isFlat hF u v] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, isFlat_flatHull B u hu v hv hw, rfl⟩
  apply le_antisymm
  · have hle3 : rank (Subtype.val '' S) ≤ 3 :=
      (rank_mono (Set.image_subset_iff.mpr fun x _ => x.2)).trans hFrk
    obtain ⟨B, hBS, hBk, hSB⟩ := exists_subset_mk_eq_rank h3ex hle3
    let B₀ : Set F := Subtype.val ⁻¹' B
    have hB₀_img : Subtype.val '' B₀ = B := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        obtain ⟨x, _, rfl⟩ := hBS hy
        exact ⟨x, hy, rfl⟩
    have hSB₀ : S ⊆ flatHull B₀ := by
      intro x hx
      have h1 : x.1 ∈ flatHull (Subtype.val '' B₀) := hB₀_img.symm ▸ hSB ⟨x, hx, rfl⟩
      rw [hflat_img] at h1
      rcases h1 with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    calc rank S ≤ #B₀ := rank_le_mk_of_subset_flatHull hSB₀
      _ = #(Subtype.val '' B₀) := (Cardinal.mk_image_eq Subtype.val_injective).symm
      _ = #B := by rw [hB₀_img]
      _ = rank (Subtype.val '' S) := hBk
  · obtain ⟨B, hSB, hBk⟩ := exists_set_mk_eq_rank S
    calc rank (Subtype.val '' S) ≤ #(Subtype.val '' B) :=
          rank_le_mk_of_subset_flatHull ((Set.image_mono hSB).trans
            (image_flatHull_subset_flatHull_image B))
      _ = #B := Cardinal.mk_image_eq Subtype.val_injective
      _ = rank S := hBk

/-- **Theorem 10.4.3.** A Proclus liner `X` is Desarguesian if and only if every 3-long plane
in `X` is Desarguesian. -/
theorem isDesarguesian_iff_forall_threeLong_plane_of_isProclus (hProclus : IsProclus X) :
    IsDesarguesian X ↔ ∀ P : Set X, IsPlane P → IsLong P 3 → IsDesarguesian P := by
  have ⟨_, h3ex⟩ :=
    isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProclus)
  constructor
  · intro hDes P hP _ Q _ a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
    obtain ⟨o, ho⟩ := hpersp
    have hset_abc : Subtype.val '' ({a, b, c} : Set P) = {a.1, b.1, c.1} := by
      ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> tauto
      · rintro (rfl | rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨c, Or.inr (Or.inr rfl), rfl⟩
    have hset_a'b'c' : Subtype.val '' ({a', b', c'} : Set P) = {a'.1, b'.1, c'.1} := by
      ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> tauto
      · rintro (rfl | rfl | rfl)
        · exact ⟨a', Or.inl rfl, rfl⟩
        · exact ⟨b', Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨c', Or.inr (Or.inr rfl), rfl⟩
    have hdisjX : DisjointTriangles a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y ⟨hy1, hy2⟩
      rw [← hset_abc] at hy1
      rw [← hset_a'b'c'] at hy2
      rcases hy1 with ⟨u, hu, rfl⟩
      rcases hy2 with ⟨v, hv, hvu⟩
      exact Set.notMem_empty u (hdisj ▸ ⟨hu, Subtype.ext hvu ▸ hv⟩)
    have hperspX : AreCentrallyPerspective a.1 b.1 c.1 a'.1 b'.1 c'.1 := by
      refine ⟨o.1, ?_, ?_,
        ⟨o.1, a.1, Subtype.coe_ne_coe.mpr ho.ne_oa, rfl⟩,
        ⟨o.1, b.1, Subtype.coe_ne_coe.mpr ho.ne_ob, rfl⟩,
        ⟨o.1, c.1, Subtype.coe_ne_coe.mpr ho.ne_oc, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change rank ({a.1, b.1, c.1} : Set X) = 3
        rw [← hset_abc, ← rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le]; exact ho.1
      · change rank ({a'.1, b'.1, c'.1} : Set X) = 3
        rw [← hset_a'b'c', ← rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le]; exact ho.2.1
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
    have hT_img : Subtype.val '' ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪
        (line a c ∩ line a' c') : Set P) =
        (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
        (line a.1 c.1 ∩ line a'.1 c'.1) := by
      simp only [Set.image_union, Set.image_inter Subtype.val_injective,
        val_image_line_of_isFlat hP.1]
    change rank _ = 0 ∨ rank _ = 2
    rw [rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le, hT_img]
    exact hDes P hP a.1 b.1 c.1 a'.1 b'.1 c'.1 a.2 b.2 c.2 a'.2 b'.2 c'.2 hdisjX hperspX
  · intro h P hP a b c a' b' c' ha hb hc ha' hb' hc' hdisj hpersp
    obtain ⟨o, ho⟩ := hpersp
    have haa' : a ≠ a' := fun heq =>
      not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (heq ▸ by simp)
    have hbb' : b ≠ b' := fun heq =>
      not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (heq ▸ by simp)
    have hcc' : c ≠ c' := fun heq =>
      not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (heq ▸ by simp)
    have hoP : o ∈ P := by
      have hA : line o a = line a a' :=
        (line_eq_of_mem (pair_subset_line o a (by simp))
          (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
      exact hP.1 a ha a' ha' (hA ▸ pair_subset_line o a (by simp))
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
      have hQ' : IsPlane (Subtype.val '' Q) :=
        ⟨hQ_flat, by rw [← rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le]; exact hQ.2⟩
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
    -- Build the subliner triangles in P
    let aP : P := ⟨a, ha⟩
    let bP : P := ⟨b, hb⟩
    let cP : P := ⟨c, hc⟩
    let a'P : P := ⟨a', ha'⟩
    let b'P : P := ⟨b', hb'⟩
    let c'P : P := ⟨c', hc'⟩
    let oP : P := ⟨o, hoP⟩
    have hset_abc : Subtype.val '' ({aP, bP, cP} : Set P) = {a, b, c} := by
      ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> tauto
      · rintro (rfl | rfl | rfl)
        · exact ⟨aP, Or.inl rfl, rfl⟩
        · exact ⟨bP, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨cP, Or.inr (Or.inr rfl), rfl⟩
    have hset_a'b'c' : Subtype.val '' ({a'P, b'P, c'P} : Set P) = {a', b', c'} := by
      ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩ <;> tauto
      · rintro (rfl | rfl | rfl)
        · exact ⟨a'P, Or.inl rfl, rfl⟩
        · exact ⟨b'P, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨c'P, Or.inr (Or.inr rfl), rfl⟩
    have hT1P : IsTriangle aP bP cP := by
      change rank ({aP, bP, cP} : Set P) = 3
      rw [rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le, hset_abc]; exact ho.1
    have hT2P : IsTriangle a'P b'P c'P := by
      change rank ({a'P, b'P, c'P} : Set P) = 3
      rw [rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le, hset_a'b'c']; exact ho.2.1
    have h3P : IsLong P 3 := by
      by_cases hProjP : IsProjective P
      · obtain ⟨M, hoM, hM⟩ := exists_maximalLongFlat_mem oP 3
        have hmem_M : ∀ {u u' : P}, oP ≠ u → oP ≠ u' → u ≠ u' →
            line oP u = line oP u' → u ∈ M := by
          intro u u' hou hou' huu' heq
          by_contra huM
          have hpair := line_eq_pair_of_isMaximalLongFlat_three hProjP hM hoM huM
          have hu'_in : u' ∈ ({oP, u} : Set P) := by
            rw [← hpair, heq]; exact pair_subset_line oP u' (by simp)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'_in
          rcases hu'_in with rfl | rfl
          · exact hou' rfl
          · exact huu' rfl
        have haM : aP ∈ M := hmem_M (u' := a'P)
          (fun h => ho.ne_oa (congrArg Subtype.val h))
          (fun h => ho.ne_oa' (congrArg Subtype.val h))
          (fun h => haa' (congrArg Subtype.val h))
          (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, ho.2.2.2.2.2.1])
        have hbM : bP ∈ M := hmem_M (u' := b'P)
          (fun h => ho.ne_ob (congrArg Subtype.val h))
          (fun h => ho.ne_ob' (congrArg Subtype.val h))
          (fun h => hbb' (congrArg Subtype.val h))
          (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, ho.2.2.2.2.2.2.1])
        have hcM : cP ∈ M := hmem_M (u' := c'P)
          (fun h => ho.ne_oc (congrArg Subtype.val h))
          (fun h => ho.ne_oc' (congrArg Subtype.val h))
          (fun h => hcc' (congrArg Subtype.val h))
          (by rw [line_subliner_eq_preimage, line_subliner_eq_preimage, ho.2.2.2.2.2.2.2.1])
        have hM_rk : rank M = 3 := by
          apply le_antisymm
          · exact hPlP ▸ rank_mono (Set.subset_univ M)
          · have hsub : ({aP, bP, cP} : Set P) ⊆ M := by
              intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            exact hT1P ▸ rank_mono hsub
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
          | ⟨0, _⟩ => oP | ⟨1, _⟩ => aP | ⟨2, _⟩ => bP | ⟨3, _⟩ => cP
          | ⟨4, _⟩ => a'P | ⟨5, _⟩ => b'P | ⟨6, _⟩ => c'P
        have hne_disj : ∀ {x y : X}, x ∈ ({a, b, c} : Set X) → y ∈ ({a', b', c'} : Set X) →
            x ≠ y := fun hx hy heq => not_mem_of_inter_eq_empty hdisj hx (heq ▸ hy)
        have hf_inj : Function.Injective f := by
          have hab' : a ≠ b' := hne_disj (by simp) (by simp)
          have hac' : a ≠ c' := hne_disj (by simp) (by simp)
          have hba' : b ≠ a' := hne_disj (by simp) (by simp)
          have hbc' : b ≠ c' := hne_disj (by simp) (by simp)
          have hca' : c ≠ a' := hne_disj (by simp) (by simp)
          have hcb' : c ≠ b' := hne_disj (by simp) (by simp)
          intro i j hij
          rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
          all_goals rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | m, hj⟩ <;> try omega
          all_goals simp only [f, oP, aP, bP, cP, a'P, b'P, c'P, Subtype.mk.injEq] at hij ⊢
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
    have hdisjP : DisjointTriangles aP bP cP a'P b'P c'P := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x ⟨hx1, hx2⟩
      exact Set.notMem_empty x.1 (hdisj ▸ ⟨hset_abc ▸ ⟨x, hx1, rfl⟩,
        hset_a'b'c' ▸ ⟨x, hx2, rfl⟩⟩)
    have hperspP : AreCentrallyPerspective aP bP cP a'P b'P c'P := by
      refine ⟨oP, hT1P, hT2P,
        ⟨oP, aP, fun h => ho.ne_oa (congrArg Subtype.val h), rfl⟩,
        ⟨oP, bP, fun h => ho.ne_ob (congrArg Subtype.val h), rfl⟩,
        ⟨oP, cP, fun h => ho.ne_oc (congrArg Subtype.val h), rfl⟩,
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
    have hres := h P hP h3P Set.univ ⟨isFlat_univ, hPlP⟩ aP bP cP a'P b'P c'P
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hdisjP hperspP
    have hT_img : Subtype.val '' ((line aP bP ∩ line a'P b'P) ∪ (line bP cP ∩ line b'P c'P) ∪
        (line aP cP ∩ line a'P c'P) : Set P) =
        (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c') := by
      simp only [Set.image_union, Set.image_inter Subtype.val_injective,
        val_image_line_of_isFlat hP.1]
      rfl
    change rank _ = 0 ∨ rank _ = 2
    rw [← hT_img, ← rank_subliner_eq_of_isFlat h3ex hP.1 hP.2.le]
    exact hres

/-- **Theorem 10.4.4.** For every flat `H` in a Desarguesian projective liner `Y`, the
subliner `Y \ H` is Desarguesian. -/
theorem isDesarguesian_sdiff_of_isProjective {Y : Type u} [Liner Y]
    (hProj : IsProjective Y) (hDes : IsDesarguesian Y) {H : Set Y} (hH : IsFlat H) :
    IsDesarguesian ((Set.univ \ H : Set Y)) := by
  let S : Set Y := Set.univ \ H
  have ⟨hRankY, _⟩ := isRanked_and_hasExchange_of_isProjective hProj
  intro P hP a b c a' b' c' ha hb hc ha' hb' hc' hdisj hpersp
  obtain ⟨o, ho⟩ := hpersp
  have hT1 := ho.1
  have hT2 := ho.2.1
  -- Lift triangles to Y
  have hT1Y : IsTriangle a.1 b.1 c.1 := by
    have hc_not : c.1 ∉ line a.1 b.1 := fun h =>
      hT1.not_mem_line_ab (by rwa [line_subliner_eq_preimage])
    have hpl := isPlane_flatHull_insert ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hT1.ne_ab, rfl⟩ hc_not
    rw [← flatHull_pair a.1 b.1, flatHull_insert_flatHull] at hpl
    have hset : ({c.1, a.1, b.1} : Set Y) = {a.1, b.1, c.1} := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({a.1, b.1, c.1} : Set Y) = 3
    rw [← rank_flatHull, ← hset]
    exact hpl.2
  have hT2Y : IsTriangle a'.1 b'.1 c'.1 := by
    have hc'_not : c'.1 ∉ line a'.1 b'.1 := fun h =>
      hT2.not_mem_line_ab (by rwa [line_subliner_eq_preimage])
    have hpl := isPlane_flatHull_insert ⟨a'.1, b'.1, Subtype.coe_ne_coe.mpr hT2.ne_ab, rfl⟩ hc'_not
    rw [← flatHull_pair a'.1 b'.1, flatHull_insert_flatHull] at hpl
    have hset : ({c'.1, a'.1, b'.1} : Set Y) = {a'.1, b'.1, c'.1} := by
      ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    change rank ({a'.1, b'.1, c'.1} : Set Y) = 3
    rw [← rank_flatHull, ← hset]
    exact hpl.2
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
  -- Lift plane P to a plane PY in Y
  have hProclS : IsProclus S := isProclus_sdiff_of_isProflat hProj (isProflat_of_isFlat hH)
  have h3rkS : IsKRanked S 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProclS)).1
  have hP_eq : P = flatHull ({a, b, c} : Set S) := by
    have h := plane_eq_flatHull_insert_of_isKRanked_three h3rkS hP
      ⟨a, b, hT1.ne_ab, rfl⟩ (hP.1 a ha b hb) hc hT1.not_mem_line_ab
    rw [← flatHull_pair a b, flatHull_insert_flatHull] at h
    have hset : ({c, a, b} : Set S) = {a, b, c} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at h
  let PY : Set Y := flatHull ({a.1, b.1, c.1} : Set Y)
  have hPsubPY : Subtype.val '' P ⊆ PY := by
    rw [hP_eq]
    refine (image_flatHull_subset_flatHull_image _).trans (flatHull_mono ?_)
    rintro y ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> tauto
  have hPY : IsPlane PY := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hT1Y⟩
  -- Apply Desargues in Y
  let TY : Set Y := (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
    (line a.1 c.1 ∩ line a'.1 c'.1)
  have hTY_rk : rank TY = 0 ∨ rank TY = 2 :=
    hDes PY hPY a.1 b.1 c.1 a'.1 b'.1 c'.1
      (hPsubPY ⟨a, ha, rfl⟩) (hPsubPY ⟨b, hb, rfl⟩) (hPsubPY ⟨c, hc, rfl⟩)
      (hPsubPY ⟨a', ha', rfl⟩) (hPsubPY ⟨b', hb', rfl⟩) (hPsubPY ⟨c', hc', rfl⟩)
      hdisjY ⟨o.1, hperspY⟩
  -- Show #TY = 3 (same argument as Theorem 10.3.3)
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
      rw [hA_aa']
      exact line_eq_of_mem (pair_subset_line a.1 b.1 (by simp))
        (h ▸ pair_subset_line a'.1 b'.1 (by simp)) haa'Y
    exact hperspY.o_not_mem_ab (hEq ▸ pair_subset_line o.1 a.1 (by simp))
  have hbc_ne : line b.1 c.1 ≠ line b'.1 c'.1 := fun h => by
    have hEq : line o.1 b.1 = line b.1 c.1 := by
      rw [hB_bb']
      exact line_eq_of_mem (pair_subset_line b.1 c.1 (by simp))
        (h ▸ pair_subset_line b'.1 c'.1 (by simp)) hbb'Y
    exact hperspY.o_not_mem_bc (hEq ▸ pair_subset_line o.1 b.1 (by simp))
  have hac_ne : line a.1 c.1 ≠ line a'.1 c'.1 := fun h => by
    have hEq : line o.1 a.1 = line a.1 c.1 := by
      rw [hA_aa']
      exact line_eq_of_mem (pair_subset_line a.1 c.1 (by simp))
        (h ▸ pair_subset_line a'.1 c'.1 (by simp)) haa'Y
    exact hperspY.o_not_mem_ac (hEq ▸ pair_subset_line o.1 a.1 (by simp))
  obtain ⟨tc, htc⟩ := projective_inter_unique_of_subset_plane hProj hPY
    ⟨a.1, b.1, hT1Y.ne_ab, rfl⟩ ⟨a'.1, b'.1, hT2Y.ne_ab, rfl⟩
    (hPY.1 _ (hPsubPY ⟨a, ha, rfl⟩) _ (hPsubPY ⟨b, hb, rfl⟩))
    (hPY.1 _ (hPsubPY ⟨a', ha', rfl⟩) _ (hPsubPY ⟨b', hb', rfl⟩)) hab_ne
  obtain ⟨ta, hta⟩ := projective_inter_unique_of_subset_plane hProj hPY
    ⟨b.1, c.1, hT1Y.ne_bc, rfl⟩ ⟨b'.1, c'.1, hT2Y.ne_bc, rfl⟩
    (hPY.1 _ (hPsubPY ⟨b, hb, rfl⟩) _ (hPsubPY ⟨c, hc, rfl⟩))
    (hPY.1 _ (hPsubPY ⟨b', hb', rfl⟩) _ (hPsubPY ⟨c', hc', rfl⟩)) hbc_ne
  obtain ⟨tb, htb⟩ := projective_inter_unique_of_subset_plane hProj hPY
    ⟨a.1, c.1, hT1Y.ne_ac, rfl⟩ ⟨a'.1, c'.1, hT2Y.ne_ac, rfl⟩
    (hPY.1 _ (hPsubPY ⟨a, ha, rfl⟩) _ (hPsubPY ⟨c, hc, rfl⟩))
    (hPY.1 _ (hPsubPY ⟨a', ha', rfl⟩) _ (hPsubPY ⟨c', hc', rfl⟩)) hac_ne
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
    have hc_a'c' : c.1 ∈ line a'.1 c'.1 := hta_c ▸ h ▸ htb_mem.2
    have hEq : line o.1 c.1 = line a'.1 c'.1 := by
      rw [hC_cc']; exact line_eq_of_mem hc_a'c' (pair_subset_line a'.1 c'.1 (by simp)) hcc'Y
    exact hperspY.o_not_mem_a'c' (hEq ▸ pair_subset_line o.1 c.1 (by simp))
  have htac : ta ≠ tc := fun h => by
    have hta_b : ta = b.1 := by
      by_contra hne
      have hEq : line b.1 c.1 = line a.1 b.1 :=
        IsLine.eq_of_mem_two ⟨b.1, c.1, hT1Y.ne_bc, rfl⟩ ⟨a.1, b.1, hT1Y.ne_ab, rfl⟩
          hta_mem.1 (pair_subset_line b.1 c.1 (by simp))
          (h ▸ htc_mem.1) (pair_subset_line a.1 b.1 (by simp)) hne
      exact hT1Y.not_mem_line_ab (hEq ▸ pair_subset_line b.1 c.1 (by simp))
    have hb_a'b' : b.1 ∈ line a'.1 b'.1 := hta_b ▸ h ▸ htc_mem.2
    have hEq : line o.1 b.1 = line a'.1 b'.1 := by
      rw [hB_bb']; exact line_eq_of_mem hb_a'b' (pair_subset_line a'.1 b'.1 (by simp)) hbb'Y
    exact hperspY.o_not_mem_a'b' (hEq ▸ pair_subset_line o.1 b.1 (by simp))
  have htbc : tb ≠ tc := fun h => by
    have htb_a : tb = a.1 := by
      by_contra hne
      have hEq : line a.1 c.1 = line a.1 b.1 :=
        IsLine.eq_of_mem_two ⟨a.1, c.1, hT1Y.ne_ac, rfl⟩ ⟨a.1, b.1, hT1Y.ne_ab, rfl⟩
          htb_mem.1 (pair_subset_line a.1 c.1 (by simp))
          (h ▸ htc_mem.1) (pair_subset_line a.1 b.1 (by simp)) hne
      exact hT1Y.not_mem_line_ab (hEq ▸ pair_subset_line a.1 c.1 (by simp))
    have ha_a'b' : a.1 ∈ line a'.1 b'.1 := htb_a ▸ h ▸ htc_mem.2
    have hEq : line o.1 a.1 = line a'.1 b'.1 := by
      rw [hA_aa']; exact line_eq_of_mem ha_a'b' (pair_subset_line a'.1 b'.1 (by simp)) haa'Y
    exact hperspY.o_not_mem_a'b' (hEq ▸ pair_subset_line o.1 a.1 (by simp))
  have hTY_eq : TY = {tc, ta, tb} := by
    change (line a.1 b.1 ∩ line a'.1 b'.1) ∪ (line b.1 c.1 ∩ line b'.1 c'.1) ∪
      (line a.1 c.1 ∩ line a'.1 c'.1) = _
    rw [htc, hta, htb]
    ext y; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
  have hTY_rk2 : rank TY = 2 := by
    rcases hTY_rk with h0 | h2
    · exfalso
      have h1le0 : (1 : Cardinal.{u}) ≤ 0 := by
        calc (1 : Cardinal.{u}) = rank ({tc} : Set Y) := (rank_singleton tc).symm
          _ ≤ rank TY := rank_mono (Set.singleton_subset_iff.mpr (hTY_eq ▸ by simp))
          _ = 0 := h0
      norm_num at h1le0
    · exact h2
  have hFTY_line : IsLine (flatHull TY) :=
    (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull _, by rw [rank_flatHull, hTY_rk2]⟩
  -- Pull back to S = univ \ H
  let TS : Set S := (line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')
  have hTS_pre : TS = (Subtype.val : S → Y) ⁻¹' TY := by
    ext x
    simp only [TS, TY, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage, line_subliner_eq_preimage]
  -- Case split on how many of {tc, ta, tb} lie in H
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
    have hTS_emp : TS = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [hTS_pre] at hx
      exact x.2.2 (hFTY_sub_H (subset_flatHull _ hx))
    change rank TS = 0
    rw [hTS_emp, rank_empty]
  · right
    -- At least two of {tc, ta, tb} are outside H, hence in TS
    have htwo : ∃ u ∈ TS, ∃ v ∈ TS, u ≠ v := by
      push Not at hH2
      by_cases htcH : tc ∈ H
      · have htaS : ta ∉ H := hH2.1 htcH
        have htbS : tb ∉ H := hH2.2.1 htcH
        exact ⟨⟨ta, trivial, htaS⟩, by rw [hTS_pre, hTY_eq]; simp,
          ⟨tb, trivial, htbS⟩, by rw [hTS_pre, hTY_eq]; simp,
          fun h => htab (congrArg Subtype.val h)⟩
      · by_cases htaH : ta ∈ H
        · have htbS : tb ∉ H := hH2.2.2 htaH
          exact ⟨⟨tc, trivial, htcH⟩, by rw [hTS_pre, hTY_eq]; simp,
            ⟨tb, trivial, htbS⟩, by rw [hTS_pre, hTY_eq]; simp,
            fun h => htbc.symm (congrArg Subtype.val h)⟩
        · exact ⟨⟨tc, trivial, htcH⟩, by rw [hTS_pre, hTY_eq]; simp,
            ⟨ta, trivial, htaH⟩, by rw [hTS_pre, hTY_eq]; simp,
            fun h => htac.symm (congrArg Subtype.val h)⟩
    obtain ⟨u, hu, v, hv, huv⟩ := htwo
    have hTS_sub_line : TS ⊆ line u v := by
      intro x hx
      rw [line_subliner_eq_preimage]
      rw [hTS_pre] at hx hu hv
      have hEq : line u.1 v.1 = flatHull TY :=
        hFTY_line.line_eq (subset_flatHull _ hu) (subset_flatHull _ hv) (Subtype.coe_ne_coe.mpr huv)
      rw [hEq]
      exact subset_flatHull _ hx
    have hTS_le2 : rank TS ≤ 2 := by
      calc rank TS ≤ rank (line u v) := rank_mono hTS_sub_line
        _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2
    have hTS_ge2 : (2 : Cardinal.{u}) ≤ rank TS := by
      have hpair : ({u, v} : Set S) ⊆ TS := Set.insert_subset hu (Set.singleton_subset_iff.mpr hv)
      have hrk : rank ({u, v} : Set S) = 2 := by
        rw [← rank_flatHull, flatHull_pair]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨u, v, huv, rfl⟩).2
      exact hrk ▸ rank_mono hpair
    exact le_antisymm hTS_le2 hTS_ge2

/-- **Theorem 10.4.5.** Every 3-long proaffine regular liner of rank `≠ 3` is Desarguesian. -/
theorem isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three
    (h3long : IsLong X 3) (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : rank (Set.univ : Set X) ≠ 3) : IsDesarguesian X := by
  by_cases hrk2 : rank (Set.univ : Set X) ≤ 2
  · exact isDesarguesian_of_rank_univ_le_two hrk2
  · have hXne : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have hemp : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
      exact hrk2 (by rw [hemp, rank_empty]; exact zero_le)
    have hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk
    obtain ⟨h3rk, hProjS, h3S⟩ :=
      spreadCompletion_isProjective_and_three_long_of_three_long hCR h3long
    let : Liner (SpreadCompletion X) := spreadCompletionLiner h3rk
    let S : Set (SpreadCompletion X) := Set.range Sum.inl
    have hPC : IsProjectiveCompletion S :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inl h3long)
    have e : LinerEquiv X S :=
      { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective
        map_L_iff := by intro a b c; rfl }
    have h3S_sub : IsLong S 3 := by
      intro L hL
      rw [← Cardinal.mk_image_eq e.symm.injective]
      exact h3long (e.symm '' L) ((e.symm.isLine_image_iff L).mpr hL)
    have hrkS : rank (Set.univ : Set (SpreadCompletion X)) ≠ 3 := by
      rw [← rank_eq_of_isProjectiveCompletion hPC h3S_sub]
      have huniv : (Set.univ : Set S) = e '' Set.univ := by
        ext y
        simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
        exact e.surjective y
      rw [huniv, e.rank_image]
      exact hrk
    have hDesS : IsDesarguesian (SpreadCompletion X) := by
      intro P _ a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
      exact Or.inr (desargues_projective h3S hProjS hrkS hdisj hpersp).2
    have hHflat : IsFlat (Set.univ \ S : Set (SpreadCompletion X)) := by
      have hset : (Set.univ \ S : Set (SpreadCompletion X)) = Sum.inr '' Set.univ := by
        ext x; cases x <;> simp [S]
      rw [hset]
      exact isFlat_boundary h3rk
    have hDes_sub : IsDesarguesian ((Set.univ \ (Set.univ \ S) : Set (SpreadCompletion X))) :=
      isDesarguesian_sdiff_of_isProjective hProjS hDesS hHflat
    have hss : (Set.univ \ (Set.univ \ S) : Set (SpreadCompletion X)) = S := by
      ext x; simp
    rw [hss] at hDes_sub
    exact e.isDesarguesian_iff.mpr hDes_sub

/-- **Theorem 10.4.6.** Every balanced regular liner `X` with `rank Set.univ ≠ 3` and finite
plane size (`∃ m₃ : ℕ, IsKBalancedWith X 3 m₃`) is Desarguesian. -/
theorem isDesarguesian_of_isBalanced_isRegular_rank_ne_three
    (hBal : IsBalanced X) (hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3)
    {m₃ : ℕ} (h3 : IsKBalancedWith X 3 (m₃ : Cardinal.{u})) : IsDesarguesian X := by
  by_cases hrk2 : rank (Set.univ : Set X) ≤ 2
  · exact isDesarguesian_of_rank_univ_le_two hrk2
  · have hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      by_contra hlt4
      push Not at hlt4
      have hlt3 : (2 : Cardinal.{u}) < rank (Set.univ : Set X) := lt_of_not_ge hrk2
      have hrk3 : rank (Set.univ : Set X) = 3 := by
        have h1 : ((2 : ℕ) : Cardinal.{u}) < rank (Set.univ : Set X) := by
          simpa only [Nat.cast_ofNat] using hlt3
        have h2 : rank (Set.univ : Set X) < ((3 + 1 : ℕ) : Cardinal.{u}) := by
          simpa only [Nat.reduceAdd, Nat.cast_ofNat] using hlt4
        -- rank is between 2 and 4 exclusively, so it must be 3
        have hle3 : rank (Set.univ : Set X) ≤ ((2 + 1 : ℕ) : Cardinal.{u}) :=
          cardinal_le_nat_of_lt_succ (k := 3) (by simpa only [Nat.cast_add, Nat.cast_one] using h2)
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using cardinal_eq_succ_of_lt_of_le h1 hle3
      exact hrk hrk3
    by_cases h3long : IsLong X 3
    · obtain ⟨μ, h2μ⟩ := hBal 2
      have hμ_fin : μ < ℵ₀ := by
        obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ
          ((by norm_num : (3 : Cardinal.{u}) ≤ 4).trans hrk4)
        obtain ⟨L, hL, hLP, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
        calc μ = #L := (h2μ.mk_line hL).symm
          _ ≤ #P := Cardinal.mk_le_mk_of_subset hLP
          _ = (m₃ : Cardinal.{u}) := h3 P hP.1 hP.2
          _ < ℵ₀ := Cardinal.natCast_lt_aleph0
      obtain ⟨m₂, hm₂⟩ := Cardinal.lt_aleph0.mp hμ_fin
      rw [hm₂] at h2μ
      have hiff : IsRegular X ↔ IsKProregular X 3 ∧ IsProaffine X :=
        (balanced_regular_tfae_rank_ge_four hBal hrk4 h2μ h3).out 1 5
      have hPA : IsProaffine X := (hiff.mp hReg).2
      exact isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three
        h3long hPA hReg hrk
    · -- Every line has cardinality 2, so no disjoint centrally perspective triangles exist
      intro P _ a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
      exfalso
      obtain ⟨o, ho⟩ := hpersp
      have hline2 : line o a = {o, a} :=
        line_eq_pair_of_isKBalanced_two_of_not_isLong_three (hBal 2) h3long o a
      have ha'_in : a' ∈ ({o, a} : Set X) := by
        rw [← hline2, ho.2.2.2.2.2.1]; exact pair_subset_line o a' (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha'_in
      rcases ha'_in with rfl | rfl
      · exact ho.ne_oa' rfl
      · exact not_mem_of_inter_eq_empty hdisj (by simp : a' ∈ ({a', b, c} : Set X)) (by simp)

/-- **Proposition 10.4.7.** Every affine liner with line size `≤ 3` is Desarguesian. -/
theorem isDesarguesian_of_isAffine_mk_line_le_three (hAff : IsAffine X)
    (hle3 : ∀ L : Set X, IsLine L → #L ≤ 3) : IsDesarguesian X := by
  intro P _ a b c a' b' c' _ _ _ _ _ _ hdisj hpersp
  left
  obtain ⟨o, ho⟩ := hpersp
  have haa' : a ≠ a' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : a ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hbb' : b ≠ b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : b ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hcc' : c ≠ c' := fun h =>
    not_mem_of_inter_eq_empty hdisj (by simp : c ∈ ({a, b, c} : Set X)) (h ▸ by simp)
  have hline_eq_triple : ∀ {x x' : X}, IsLine (line o x) → line o x = line o x' →
      o ≠ x → o ≠ x' → x ≠ x' → line o x = {o, x, x'} := by
    intro x x' hL heq hox hox' hxx'
    have hsub : ({o, x, x'} : Set X) ⊆ line o x := by
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact pair_subset_line z x (by simp)
      · exact pair_subset_line o z (by simp)
      · rw [heq]; exact pair_subset_line o z (by simp)
    have hcard3 : #({o, x, x'} : Set X) = 3 := mk_triple_eq_three hox hox' hxx'
    have hle : #(line o x) ≤ 3 := hle3 _ hL
    by_contra hne
    obtain ⟨z, hzL, hznot⟩ := Set.not_subset.mp (fun h => hne (Set.Subset.antisymm h hsub))
    have hcard4 : #({z, o, x, x'} : Set X) = 4 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hznot
      exact mk_quad_eq_four hznot.1 hznot.2.1 hznot.2.2 hox hox' hxx'
    have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
      (hcard4 ▸ Cardinal.mk_le_mk_of_subset (Set.insert_subset hzL hsub)).trans hle
    exact not_lt_of_ge h4le3 (by norm_num)
  have hOA : line o a = {o, a, a'} :=
    hline_eq_triple ho.2.2.1 ho.2.2.2.2.2.1 ho.ne_oa ho.ne_oa' haa'
  have hOB : line o b = {o, b, b'} :=
    hline_eq_triple ho.2.2.2.1 ho.2.2.2.2.2.2.1 ho.ne_ob ho.ne_ob' hbb'
  have hOC : line o c = {o, c, c'} :=
    hline_eq_triple ho.2.2.2.2.1 ho.2.2.2.2.2.2.2.1 ho.ne_oc ho.ne_oc' hcc'
  have hdisj_side : ∀ {x x' y y' : X},
      line o x = {o, x, x'} → line o y = {o, y, y'} →
      o ∉ line x y → y' ∉ line x y → o ≠ y' →
      line x y ∩ line x' y' = ∅ := by
    intro x x' y y' hOx hOy ho_xy hy'_xy hoy'
    obtain ⟨u, huOx, hu_iff⟩ := hAff x y o y' ⟨by rw [line_comm, hOy]; simp, hy'_xy⟩
    have hu_disj : line u y' ∩ line x y = ∅ := (hu_iff u huOx).mp rfl
    rw [line_comm] at huOx
    have hu_eq : u = x' := by
      rw [hOx] at huOx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huOx
      rcases huOx with hu_o | hu_x | hu_x'
      · exfalso
        rw [hu_o] at hu_disj
        have hOy' : line o y' = line o y :=
          line_eq_of_mem (pair_subset_line o y (by simp)) (by rw [hOy]; simp) hoy'
        have hy_in : y ∈ line o y' ∩ line x y :=
          ⟨by rw [hOy']; exact pair_subset_line o y (by simp), pair_subset_line x y (by simp)⟩
        exact Set.notMem_empty y (hu_disj ▸ hy_in)
      · exfalso
        rw [hu_x] at hu_disj
        have hx_in : x ∈ line x y' ∩ line x y :=
          ⟨pair_subset_line x y' (by simp), pair_subset_line x y (by simp)⟩
        exact Set.notMem_empty x (hu_disj ▸ hx_in)
      · exact hu_x'
    rw [hu_eq] at hu_disj
    rwa [Set.inter_comm]
  have hb'_not_ab : b' ∉ line a b := fun h => by
    have hEq : line o b = line a b := by
      have : line b b' = line a b := line_eq_of_mem (pair_subset_line a b (by simp)) h hbb'
      have : line o b = line b b' :=
        (line_eq_of_mem (pair_subset_line o b (by simp))
          (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
      rwa [← this] at ‹line b b' = line a b›
    exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o b (by simp))
  have hc'_not_bc : c' ∉ line b c := fun h => by
    have hEq : line o c = line b c := by
      have : line c c' = line b c := line_eq_of_mem (pair_subset_line b c (by simp)) h hcc'
      have : line o c = line c c' :=
        (line_eq_of_mem (pair_subset_line o c (by simp))
          (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)) hcc').symm
      rwa [← this] at ‹line c c' = line b c›
    exact ho.o_not_mem_bc (hEq ▸ pair_subset_line o c (by simp))
  have hc'_not_ac : c' ∉ line a c := fun h => by
    have hEq : line o c = line a c := by
      have : line c c' = line a c := line_eq_of_mem (pair_subset_line a c (by simp)) h hcc'
      have : line o c = line c c' :=
        (line_eq_of_mem (pair_subset_line o c (by simp))
          (ho.2.2.2.2.2.2.2.1 ▸ pair_subset_line o c' (by simp)) hcc').symm
      rwa [← this] at ‹line c c' = line a c›
    exact ho.o_not_mem_ac (hEq ▸ pair_subset_line o c (by simp))
  have h1 : line a b ∩ line a' b' = ∅ := hdisj_side hOA hOB ho.o_not_mem_ab hb'_not_ab ho.ne_ob'
  have h2 : line b c ∩ line b' c' = ∅ := hdisj_side hOB hOC ho.o_not_mem_bc hc'_not_bc ho.ne_oc'
  have h3 : line a c ∩ line a' c' = ∅ := hdisj_side hOA hOC ho.o_not_mem_ac hc'_not_ac ho.ne_oc'
  change rank ((line a b ∩ line a' b') ∪ (line b c ∩ line b' c') ∪ (line a c ∩ line a' c')) = 0
  rw [h1, h2, h3, Set.empty_union, Set.empty_union, rank_empty]

/-- **Corollary 10.4.8.** Every affine liner of rank `≠ 3` is Desarguesian. -/
theorem isDesarguesian_of_isAffine_rank_ne_three (hAff : IsAffine X)
    (hrk : rank (Set.univ : Set X) ≠ 3) : IsDesarguesian X := by
  obtain ⟨μ, h2μ⟩ := isKBalanced_two_of_isAffine hAff
  by_cases hle3 : μ ≤ 3
  · exact isDesarguesian_of_isAffine_mk_line_le_three hAff fun L hL =>
      (h2μ.mk_line hL).symm ▸ hle3
  · push Not at hle3
    have h4 : IsLong X 4 := by
      intro L hL
      rw [h2μ.mk_line hL]
      exact (by norm_num : (4 : Cardinal.{u}) ≤ 3 + 1).trans (Cardinal.add_one_le_of_lt hle3)
    have h3 : IsLong X 3 := fun L hL =>
      (by norm_num : (3 : Cardinal.{u}) ≤ 4).trans (h4 L hL)
    have hReg : IsRegular X := (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).2
    exact isDesarguesian_of_isLong_three_isProaffine_isRegular_rank_ne_three
      h3 (isProaffine_of_isAffine hAff) hReg hrk

/-- **Proposition 10.4.9.** Every Steiner 3-regular liner `X` is Desarguesian. -/
theorem isDesarguesian_of_isSteiner_isKRegular_three (hS : IsSteiner X)
    (h3Reg : IsKRegular X 3) : IsDesarguesian X := by
  rcases (isKParallel_zero_or_one_of_isSteiner_isKRegular_three hS h3Reg).2 with hProj | hPlay
  · -- Projective Steiner case: every plane has 7 points, so no disjoint centrally
    -- perspective triangles can exist
    have hBal3 : IsKBalancedWith X 3 7 := ((projective_steiner_tfae hS).out 1 3).mp hProj
    intro P hP a b c a' b' c' ha hb hc ha' hb' hc' hdisj hpersp
    exfalso
    obtain ⟨o, ho⟩ := hpersp
    have hne_disj : ∀ {u v : X}, u ∈ ({a, b, c} : Set X) → v ∈ ({a', b', c'} : Set X) →
        u ≠ v := fun hu hv heq => not_mem_of_inter_eq_empty hdisj hu (heq ▸ hv)
    have haa' : a ≠ a' := hne_disj (by simp) (by simp)
    have hab' : a ≠ b' := hne_disj (by simp) (by simp)
    have hac' : a ≠ c' := hne_disj (by simp) (by simp)
    have hba' : b ≠ a' := hne_disj (by simp) (by simp)
    have hbb' : b ≠ b' := hne_disj (by simp) (by simp)
    have hbc' : b ≠ c' := hne_disj (by simp) (by simp)
    have hca' : c ≠ a' := hne_disj (by simp) (by simp)
    have hcb' : c ≠ b' := hne_disj (by simp) (by simp)
    have hcc' : c ≠ c' := hne_disj (by simp) (by simp)
    have hA_aa' : line o a = line a a' :=
      (line_eq_of_mem (pair_subset_line o a (by simp))
        (ho.2.2.2.2.2.1 ▸ pair_subset_line o a' (by simp)) haa').symm
    have hB_bb' : line o b = line b b' :=
      (line_eq_of_mem (pair_subset_line o b (by simp))
        (ho.2.2.2.2.2.2.1 ▸ pair_subset_line o b' (by simp)) hbb').symm
    have hoP : o ∈ P := hP.1 a ha a' ha' (hA_aa' ▸ pair_subset_line o a (by simp))
    obtain ⟨x, hxab, hxa'b'⟩ := hProj.inter_nonempty_of_subset_plane hP
      ⟨a, b, ho.1.ne_ab, rfl⟩ ⟨a', b', ho.2.1.ne_ab, rfl⟩
      (hP.1 a ha b hb) (hP.1 a' ha' b' hb')
    have hxP : x ∈ P := hP.1 a ha b hb hxab
    have hxo : o ≠ x := fun h => ho.o_not_mem_ab (h ▸ hxab)
    have hxa : a ≠ x := fun h => by
      have ha_a'b' : a ∈ line a' b' := h ▸ hxa'b'
      have hEq : line o a = line a' b' := by
        rw [hA_aa']; exact line_eq_of_mem ha_a'b' (pair_subset_line a' b' (by simp)) haa'
      exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o a (by simp))
    have hxb : b ≠ x := fun h => by
      have hb_a'b' : b ∈ line a' b' := h ▸ hxa'b'
      have hEq : line o b = line a' b' := by
        rw [hB_bb']; exact line_eq_of_mem hb_a'b' (pair_subset_line a' b' (by simp)) hbb'
      exact ho.o_not_mem_a'b' (hEq ▸ pair_subset_line o b (by simp))
    have hxc : c ≠ x := fun h => ho.1.not_mem_line_ab (h ▸ hxab)
    have hxa' : a' ≠ x := fun h => by
      have ha'_ab : a' ∈ line a b := h ▸ hxab
      have hEq : line o a = line a b := by
        rw [hA_aa']; exact line_eq_of_mem (pair_subset_line a b (by simp)) ha'_ab haa'
      exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o a (by simp))
    have hxb' : b' ≠ x := fun h => by
      have hb'_ab : b' ∈ line a b := h ▸ hxab
      have hEq : line o b = line a b := by
        rw [hB_bb']; exact line_eq_of_mem (pair_subset_line a b (by simp)) hb'_ab hbb'
      exact ho.o_not_mem_ab (hEq ▸ pair_subset_line o b (by simp))
    have hxc' : c' ≠ x := fun h => ho.2.1.not_mem_line_ab (h ▸ hxa'b')
    let f : Fin 8 → P := fun i => match i with
      | ⟨0, _⟩ => ⟨o, hoP⟩ | ⟨1, _⟩ => ⟨a, ha⟩ | ⟨2, _⟩ => ⟨b, hb⟩ | ⟨3, _⟩ => ⟨c, hc⟩
      | ⟨4, _⟩ => ⟨a', ha'⟩ | ⟨5, _⟩ => ⟨b', hb'⟩ | ⟨6, _⟩ => ⟨c', hc'⟩ | ⟨7, _⟩ => ⟨x, hxP⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hi⟩ <;> try omega
      all_goals rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | m, hj⟩ <;> try omega
      all_goals simp only [f, Subtype.mk.injEq] at hij ⊢
      all_goals first
        | exact absurd hij ho.ne_oa | exact absurd hij.symm ho.ne_oa
        | exact absurd hij ho.ne_ob | exact absurd hij.symm ho.ne_ob
        | exact absurd hij ho.ne_oc | exact absurd hij.symm ho.ne_oc
        | exact absurd hij ho.ne_oa' | exact absurd hij.symm ho.ne_oa'
        | exact absurd hij ho.ne_ob' | exact absurd hij.symm ho.ne_ob'
        | exact absurd hij ho.ne_oc' | exact absurd hij.symm ho.ne_oc'
        | exact absurd hij hxo | exact absurd hij.symm hxo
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
        | exact absurd hij hxa | exact absurd hij.symm hxa
        | exact absurd hij hxb | exact absurd hij.symm hxb
        | exact absurd hij hxc | exact absurd hij.symm hxc
        | exact absurd hij hxa' | exact absurd hij.symm hxa'
        | exact absurd hij hxb' | exact absurd hij.symm hxb'
        | exact absurd hij hxc' | exact absurd hij.symm hxc'
    have h8le : (8 : Cardinal.{u}) ≤ #P := by
      have := Cardinal.mk_le_of_injective (hf_inj.comp (ULift.down_injective (α := Fin 8)))
      simpa only [Cardinal.mk_fintype, Fintype.card_ulift, Fintype.card_fin,
        Nat.cast_ofNat] using this
    have hP7 : #P = 7 := hBal3 P hP.1 hP.2
    exact not_lt_of_ge (hP7 ▸ h8le) (by norm_num)
  · -- Playfair Steiner case: affine with line size 3, so Proposition 10.4.7 applies
    exact isDesarguesian_of_isAffine_mk_line_le_three
      (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay))
      (fun L hL => (hS.mk_line hL).le)

end Liner
