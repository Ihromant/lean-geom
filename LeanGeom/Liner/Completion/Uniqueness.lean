import LeanGeom.Liner.Completion.Normal

/-!
# Uniqueness of Projective Completions (Chapter 8, §8.2)

- Theorem 8.2.1 (`existsUnique_inj_linerHom_of_isNormalCompletion`)
  with Claims 8.2.2–8.2.8
- Theorem 8.2.9 & Theorem 8.2.11 (`existsUnique_linerEquiv_of_isProjectiveCompletion`)
- Corollary 8.2.10 (`existsUnique_linerEquiv_spreadCompletion`)
-/

open Cardinal

namespace Liner

section Helpers

variable {X : Type u} [Liner X]

/-- Helper from Proposition 1.4.3: in a 3-long liner, two proper flats do not cover the space. -/
lemma exists_not_mem_two_proper_flats (h3 : IsLong X 3) {F₁ F₂ : Set X}
    (hF₁ : IsFlat F₁) (hF₂ : IsFlat F₂) (h1 : F₁ ≠ Set.univ) (h2 : F₂ ≠ Set.univ) :
    ∃ x : X, x ∉ F₁ ∧ x ∉ F₂ := by
  classical
  by_contra h
  push Not at h
  have hcov : (Set.univ : Set X) ⊆ ⋃ F ∈ ({F₁, F₂} : Finset (Set X)), F := by
    intro x _
    by_cases hx1 : x ∈ F₁
    · exact Set.mem_biUnion (Finset.mem_insert_self F₁ {F₂}) hx1
    · exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_singleton_self F₂)) (h x hx1)
  have hcard : (({F₁, F₂} : Finset (Set X)).card + 1 : ℕ) ≤ 3 := by
    have := Finset.card_insert_le F₁ {F₂}
    simp only [Finset.card_singleton] at this
    omega
  have hLong : IsLong X ((({F₁, F₂} : Finset (Set X)).card + 1 : ℕ) : Cardinal.{u}) :=
    fun S hS => (Nat.cast_le.mpr hcard).trans (h3 S hS)
  obtain ⟨F, hFmem, hFsub⟩ := exists_subset_of_subset_biUnion_flats isFlat_univ
    (Finset.insert_nonempty F₁ {F₂})
    (fun F hF => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl <;> assumption)
    hcov hLong
  simp only [Finset.mem_insert, Finset.mem_singleton] at hFmem
  rcases hFmem with rfl | rfl
  · exact h1 (Set.eq_univ_of_univ_subset hFsub)
  · exact h2 (Set.eq_univ_of_univ_subset hFsub)

/-- In a liner of rank `≤ 2`, every triple with distinct endpoints is collinear. -/
private lemma L_of_rank_univ_le_two (hrk : rank (Set.univ : Set X) ≤ 2) (a b c : X) :
    L a b c ↔ (a = c → b = a) := by
  constructor
  · rintro h rfl; exact (Liner.identity h).symm
  · intro h
    by_cases hac : a = c
    · subst hac; rw [h rfl]; exact refl_left a a
    · have hL : IsLine (line a c) := ⟨a, c, hac, rfl⟩
      have h2 : rank (line a c) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have hEq : line a c = Set.univ :=
        isKRanked_two (line a c) Set.univ (isFlat_line a c) isFlat_univ (Set.subset_univ _)
          (le_antisymm (rank_mono (Set.subset_univ _)) (hrk.trans_eq h2.symm))
          (by rw [h2]; simp) h2.le
      change b ∈ line a c
      rw [hEq]
      exact Set.mem_univ b

end Helpers

section Uniqueness

variable {Y Z : Type u} [Liner Y] [Liner Z]

/-- Helper: transport `IsLong` across a `LinerEquiv`. -/
private lemma isLong_of_equiv {A B : Type u} [Liner A] [Liner B] (e : LinerEquiv A B)
    {κ : Cardinal.{u}} (h : IsLong A κ) : IsLong B κ := by
  intro S hS
  have hS' : IsLine (e.symm '' S) := (e.symm.isLine_image_iff S).mpr hS
  have hmk : #(e.symm '' S) = #S := Cardinal.mk_image_eq e.symm.injective
  exact hmk ▸ h _ hS'

/-- Helper: `rank Set.univ` is preserved by `LinerEquiv`. -/
private lemma rank_univ_of_equiv {A B : Type u} [Liner A] [Liner B] (e : LinerEquiv A B) :
    rank (Set.univ : Set B) = rank (Set.univ : Set A) := by
  have h := e.rank_image (Set.univ : Set A)
  rw [Set.image_univ, e.surjective.range_eq] at h
  exact h

/-- Helper: if `A` is a line in `X_Z`, its ambient flat hull `flatHull (val '' A)` is a line
in `Z` whose preimage in `X_Z` is `A`. -/
lemma ambient_line_of_subliner_line {X_Z : Set Z} {A : Set X_Z} (hA : IsLine A) :
    IsLine (flatHull (Subtype.val '' A : Set Z)) ∧
    (Subtype.val : X_Z → Z) ⁻¹' flatHull (Subtype.val '' A : Set Z) = A := by
  obtain ⟨a, b, hab, rfl⟩ := hA
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  have hsub : Subtype.val '' (line a b : Set X_Z) ⊆ line a.1 b.1 := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  have hEq : flatHull (Subtype.val '' (line a b : Set X_Z)) = line a.1 b.1 := by
    apply Set.Subset.antisymm (flatHull_minimal (isFlat_line a.1 b.1) hsub)
    rw [← flatHull_pair]
    refine flatHull_mono ?_
    rintro _ (rfl | rfl)
    · exact ⟨a, pair_subset_line a b (Or.inl rfl), rfl⟩
    · exact ⟨b, pair_subset_line a b (Or.inr rfl), rfl⟩
  rw [hEq]
  exact ⟨⟨a.1, b.1, hab', rfl⟩, rfl⟩

/-- Theorem 8.2.1: Let `Y` be a normal completion of a 3-long liner `X_Y` and `Z` be a
projective completion of an isomorphic liner `X_Z` via `e : LinerEquiv X_Y X_Z`. Then there
exists a unique injective liner morphism `F : LinerHom Y Z` extending `e` (i.e.
`∀ x : X_Y, F x.1 = (e x).1`). Moreover, if `Y` is 3-ranked, then `F` is a liner embedding
(`∀ a b c, L (F a) (F b) (F c) ↔ L a b c`). -/
theorem existsUnique_inj_linerHom_of_isNormalCompletion {X_Y : Set Y} {X_Z : Set Z}
    (hNorm : IsNormalCompletion X_Y) (hPC : IsProjectiveCompletion X_Z)
    (h3X : IsLong X_Y 3) (e : LinerEquiv X_Y X_Z) :
    (∃! F : LinerHom Y Z, Function.Injective F.toFun ∧ ∀ x : X_Y, F.toFun x.1 = (e x).1) ∧
    (IsKRanked Y 3 → ∀ F : LinerHom Y Z, Function.Injective F.toFun →
      (∀ x : X_Y, F.toFun x.1 = (e x).1) →
      ∀ a b c : Y, L (F.toFun a) (F.toFun b) (F.toFun c) ↔ L a b c) := by
  have h3XZ : IsLong X_Z 3 := isLong_of_equiv e h3X
  have hrk_eq : rank (Set.univ : Set X_Z) = rank (Set.univ : Set X_Y) := rank_univ_of_equiv e
  -- Case 1: `rank X_Y ≤ 1`
  by_cases hrk1 : rank (Set.univ : Set X_Y) ≤ 1
  · have hXY : X_Y = Set.univ := eq_univ_of_isCompletion_of_rank_le_one hNorm.1 hrk1
    have hXZ : X_Z = Set.univ := eq_univ_of_isCompletion_of_rank_le_one hPC.1 (hrk_eq ▸ hrk1)
    let F : LinerHom Y Z :=
      { toFun := fun y => (e ⟨y, hXY ▸ Set.mem_univ y⟩).1
        map_L := fun {a b c} h => (e.map_L_iff).mpr h }
    have hFinj : Function.Injective F.toFun := fun a b h =>
      congrArg Subtype.val (e.injective (Subtype.ext h))
    have hFext : ∀ x : X_Y, F.toFun x.1 = (e x).1 := fun x => rfl
    have hFuniq : ∀ G : LinerHom Y Z, (∀ x : X_Y, G.toFun x.1 = (e x).1) → G = F := by
      intro G hG
      cases G with | mk g hg =>
      congr 1; funext y
      exact hG ⟨y, hXY ▸ Set.mem_univ y⟩
    refine ⟨⟨F, ⟨hFinj, hFext⟩, fun G ⟨_, hG⟩ => hFuniq G hG⟩, fun _ G _ hG a b c => ?_⟩
    rw [hFuniq G hG]
    exact e.map_L_iff
  -- Case 2: `rank X_Y = 2`
  by_cases hrk2 : rank (Set.univ : Set X_Y) = 2
  · have hYle2 : rank (Set.univ : Set Y) ≤ 2 :=
      (rank_univ_le_rank_subliner_of_isCompletion hNorm.1).trans hrk2.le
    have hZle2 : rank (Set.univ : Set Z) ≤ 2 :=
      (rank_univ_le_rank_subliner_of_isCompletion hPC.1).trans (hrk_eq ▸ hrk2).le
    have hYsub : (Set.univ \ X_Y).Subsingleton := by
      intro u hu v hv; by_contra huv
      have hL : IsLine (line u v) := ⟨u, v, huv, rfl⟩
      have h2 : rank (line u v) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have hEq : line u v = Set.univ :=
        isKRanked_two (line u v) Set.univ (isFlat_line u v) isFlat_univ (Set.subset_univ _)
          (le_antisymm (rank_mono (Set.subset_univ _)) (hYle2.trans_eq h2.symm))
          (by rw [h2]; simp) h2.le
      exact hNorm.1.2 (Set.eq_univ_of_univ_subset
        (hEq.symm.subset.trans ((flatHull_pair u v).symm.subset.trans
          (flatHull_mono (by rintro w (rfl | rfl) <;> assumption)))))
    have hZsub : (Set.univ \ X_Z).Subsingleton := by
      intro u hu v hv; by_contra huv
      have hL : IsLine (line u v) := ⟨u, v, huv, rfl⟩
      have h2 : rank (line u v) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have hEq : line u v = Set.univ :=
        isKRanked_two (line u v) Set.univ (isFlat_line u v) isFlat_univ (Set.subset_univ _)
          (le_antisymm (rank_mono (Set.subset_univ _)) (hZle2.trans_eq h2.symm))
          (by rw [h2]; simp) h2.le
      exact hPC.1.2 (Set.eq_univ_of_univ_subset
        (hEq.symm.subset.trans ((flatHull_pair u v).symm.subset.trans
          (flatHull_mono (by rintro w (rfl | rfl) <;> assumption)))))
    obtain ⟨z₀, hz₀⟩ := hPC.2.2 (hrk_eq.trans hrk2)
    classical
    let f : Y → Z := fun y => if hy : y ∈ X_Y then (e ⟨y, hy⟩).1 else z₀
    have hfinj : Function.Injective f := by
      intro a b h
      by_cases ha : a ∈ X_Y <;> by_cases hb : b ∈ X_Y
      · simp only [f, dite_eq_left ha, dite_eq_left hb] at h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
      · simp only [f, dite_eq_left ha, dite_eq_right hb] at h
        exact absurd (h ▸ (e ⟨a, ha⟩).2) hz₀.2
      · simp only [f, dite_eq_right ha, dite_eq_left hb] at h
        exact absurd (h.symm ▸ (e ⟨b, hb⟩).2) hz₀.2
      · exact hYsub ⟨Set.mem_univ a, ha⟩ ⟨Set.mem_univ b, hb⟩
    let F : LinerHom Y Z :=
      { toFun := f
        map_L := fun {a b c} h => (L_of_rank_univ_le_two hZle2 _ _ _).mpr fun hac =>
          congrArg f ((L_of_rank_univ_le_two hYle2 a b c).mp h (hfinj hac)) }
    have hFext : ∀ x : X_Y, F.toFun x.1 = (e x).1 := fun x => dite_eq_left x.2
    have hFuniq : ∀ G : LinerHom Y Z, Function.Injective G.toFun →
        (∀ x : X_Y, G.toFun x.1 = (e x).1) → G = F := by
      intro G hGinj hGext
      cases G with | mk g hg =>
      dsimp only at hGinj hGext
      congr 1; funext y
      by_cases hy : y ∈ X_Y
      · rw [hGext ⟨y, hy⟩]; simp only [f, dite_eq_left hy]
      · simp only [f, dite_eq_right hy]
        have hgy : g y ∉ X_Z := by
          intro hmem
          have hEq := hGext (e.symm ⟨g y, hmem⟩)
          rw [e.apply_symm_apply] at hEq
          exact hy ((hGinj hEq).symm ▸ (e.symm ⟨g y, hmem⟩).2)
        exact hZsub ⟨Set.mem_univ (g y), hgy⟩ hz₀
    refine ⟨⟨F, ⟨hfinj, hFext⟩, fun G ⟨hGinj, hGext⟩ => hFuniq G hGinj hGext⟩,
      fun _ G hGinj _ a b c => ?_⟩
    rw [L_of_rank_univ_le_two hZle2, L_of_rank_univ_le_two hYle2]
    exact ⟨fun h hac => hGinj (h (congrArg G.toFun hac)),
      fun h hac => congrArg G.toFun (h (hGinj hac))⟩
  -- Case 3: `3 ≤ rank X_Y`
  have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X_Y) := by
    by_contra hlt; push Not at hlt
    have hle2 : rank (Set.univ : Set X_Y) ≤ 2 :=
      cardinal_le_nat_of_lt_succ (by simpa using hlt)
    have hlt2 : rank (Set.univ : Set X_Y) < 2 := lt_of_le_of_ne hle2 hrk2
    exact hrk1 (cardinal_le_nat_of_lt_succ (by simpa using hlt2))
  let HY : Set Y := flatHull (Set.univ \ X_Y)
  let HZ : Set Z := flatHull (Set.univ \ X_Z)
  let HY_X : Set X_Y := (Subtype.val : X_Y → Y) ⁻¹' HY
  let HZ_X : Set X_Y := e ⁻¹' ((Subtype.val : X_Z → Z) ⁻¹' HZ)
  have hHY_flat : IsFlat HY_X := isFlat_preimage_of_isFlat (isFlat_flatHull _)
  have hHZ_flat : IsFlat HZ_X := by
    have h1 : IsFlat ((Subtype.val : X_Z → Z) ⁻¹' HZ) :=
      isFlat_preimage_of_isFlat (isFlat_flatHull _)
    have h2 : HZ_X = e.symm '' ((Subtype.val : X_Z → Z) ⁻¹' HZ) := by
      ext x; simp only [HZ_X, Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨z, hz, hEq⟩ => by
        rw [← hEq, e.apply_symm_apply]; exact hz⟩
    rw [h2]; exact (e.symm.isFlat_image_iff _).mpr h1
  have hHY_ne : HY_X ≠ Set.univ := by
    intro hEq
    have hXsub : X_Y ⊆ HY := fun x hx => by
      have : (⟨x, hx⟩ : X_Y) ∈ HY_X := hEq ▸ Set.mem_univ _
      exact this
    have huniv : Set.univ ⊆ HY := fun y _ => by
      by_cases hy : y ∈ X_Y
      · exact hXsub hy
      · exact subset_flatHull _ ⟨Set.mem_univ y, hy⟩
    exact hNorm.1.2 (Set.eq_univ_of_univ_subset huniv)
  have hHZ_ne : HZ_X ≠ Set.univ := by
    intro hEq
    have hXsub : X_Z ⊆ HZ := fun z hz => by
      have : e.symm ⟨z, hz⟩ ∈ HZ_X := hEq ▸ Set.mem_univ _
      have hmem : e.symm ⟨z, hz⟩ ∈ HZ_X := hEq ▸ Set.mem_univ _
      change (e (e.symm ⟨z, hz⟩)).1 ∈ HZ at hmem
      rwa [e.apply_symm_apply] at hmem
    have huniv : Set.univ ⊆ HZ := fun z _ => by
      by_cases hz : z ∈ X_Z
      · exact hXsub hz
      · exact subset_flatHull _ ⟨Set.mem_univ z, hz⟩
    exact hPC.1.2 (Set.eq_univ_of_univ_subset huniv)
  -- For `y ∈ Y \ X_Y` and `o : X_Y`, define `X_oy` and `Z_oy`.
  let X_oy (o : X_Y) (y : Y) : Set X_Y := (Subtype.val : X_Y → Y) ⁻¹' line o.1 y
  let Z_oy (o : X_Y) (y : Y) : Set Z := flatHull (Subtype.val '' (e '' X_oy o y) : Set Z)
  have hX_oy_line : ∀ {o : X_Y} {y : Y}, o.1 ∉ HY → y ∉ X_Y → IsLine (X_oy o y) := by
    intro o y ho hy
    have hoy : o.1 ≠ y := fun h => hy (h ▸ o.2)
    exact isLine_preimage_of_isCompletion hNorm.1 ⟨o.1, y, hoy, rfl⟩
      (fun h => ho (h (pair_subset_line o.1 y (Or.inl rfl))))
  have hZ_oy_line : ∀ {o : X_Y} {y : Y}, o.1 ∉ HY → y ∉ X_Y →
      IsLine (Z_oy o y) ∧ (Subtype.val : X_Z → Z) ⁻¹' Z_oy o y = e '' X_oy o y := by
    intro o y ho hy
    exact ambient_line_of_subliner_line ((e.isLine_image_iff _).mpr (hX_oy_line ho hy))
  have hZ_oy_eq_of_mem : ∀ {o x : X_Y} {y : Y}, o.1 ∉ HY → x.1 ∉ HY → y ∉ X_Y →
      x ∈ X_oy o y → Z_oy x y = Z_oy o y := by
    intro o x y _ _ hy hx
    have hxy : x.1 ≠ y := fun h => hy (h ▸ x.2)
    have hEq : line x.1 y = line o.1 y :=
      line_eq_of_mem hx (pair_subset_line o.1 y (Or.inr rfl)) hxy
    simp only [Z_oy, X_oy, hEq]
  -- Claim 8.2.2: `(Z_oy o y ∩ Z_oy x y).Nonempty`
  have hClaim2 : ∀ {y : Y} {o x : X_Y}, y ∉ X_Y → o.1 ∉ HY → x.1 ∉ HY →
      (Z_oy o y ∩ Z_oy x y).Nonempty := by
    intro y o x hy ho hx
    by_cases hxoy : x ∈ X_oy o y
    · rw [hZ_oy_eq_of_mem ho hx hy hxoy]
      exact ⟨(e o).1, subset_flatHull _ ⟨e o, ⟨o, pair_subset_line o.1 y (Or.inl rfl), rfl⟩, rfl⟩,
        subset_flatHull _ ⟨e o, ⟨o, pair_subset_line o.1 y (Or.inl rfl), rfl⟩, rfl⟩⟩
    · have hoy : o.1 ≠ y := fun h => hy (h ▸ o.2)
      have hP : IsPlane (flatHull (insert x.1 (line o.1 y))) :=
        isPlane_flatHull_insert ⟨o.1, y, hoy, rfl⟩ hxoy
      have hPnot : ¬ flatHull (insert x.1 (line o.1 y)) ⊆ HY :=
        fun h => ho (h (subset_flatHull _ (Set.mem_insert_of_mem _
          (pair_subset_line o.1 y (Or.inl rfl)))))
      have hPX : IsPlane ((Subtype.val : X_Y → Y) ⁻¹' flatHull (insert x.1 (line o.1 y))) :=
        hNorm.2 _ hP hPnot
      let PZ_X : Set X_Z := e '' ((Subtype.val : X_Y → Y) ⁻¹' flatHull (insert x.1 (line o.1 y)))
      have hPZ_X : IsPlane PZ_X := (e.isPlane_image_iff _).mpr hPX
      let PZ : Set Z := flatHull (Subtype.val '' PZ_X : Set Z)
      have hPZ_rk_le : rank PZ ≤ 3 := by
        obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank PZ_X
        have hsub : Subtype.val '' PZ_X ⊆ flatHull (Subtype.val '' B : Set Z) :=
          (Set.image_mono hBspan).trans (image_flatHull_subset_flatHull_image B)
        calc rank PZ = rank (Subtype.val '' PZ_X) := rank_flatHull _
          _ ≤ #(Subtype.val '' B : Set Z) := rank_le_mk_of_subset_flatHull hsub
          _ = #B := Cardinal.mk_image_eq Subtype.val_injective
          _ = 3 := hBmk.trans hPZ_X.2
      have hZoy_sub : Z_oy o y ⊆ PZ := flatHull_mono (Set.image_mono (Set.image_mono
        (fun w hw => subset_flatHull _ (Set.mem_insert_of_mem _ hw))))
      have hZxy_sub : Z_oy x y ⊆ PZ := flatHull_mono (Set.image_mono (Set.image_mono
        (fun w hw => isFlat_flatHull _ x.1 (subset_flatHull _ (Set.mem_insert _ _)) y
          (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o.1 y (Or.inr rfl)))) hw)))
      have hZoy_line := (hZ_oy_line ho hy).1
      have hZxy_line := (hZ_oy_line hx hy).1
      by_cases hEq : Z_oy o y = Z_oy x y
      · rw [hEq]; exact ⟨(e x).1, subset_flatHull _ ⟨e x,
        ⟨x, pair_subset_line _ _ (Or.inl rfl), rfl⟩,
          rfl⟩, subset_flatHull _ ⟨e x, ⟨x, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩⟩
      · have hPZ_rk3 : rank PZ = 3 := by
          apply le_antisymm hPZ_rk_le
          obtain ⟨p, hp1, hp2⟩ := hZxy_line.exists_mem_not_mem_of_ne hZoy_line (Ne.symm hEq)
          have hPl := isPlane_flatHull_insert hZoy_line hp2
          have hsub : flatHull (insert p (Z_oy o y)) ⊆ PZ :=
            flatHull_minimal (isFlat_flatHull _) (Set.insert_subset (hZxy_sub hp1) hZoy_sub)
          exact hPl.2 ▸ rank_mono hsub
        exact hPC.2.1.inter_nonempty_of_subset_plane ⟨isFlat_flatHull _, hPZ_rk3⟩
          hZoy_line hZxy_line hZoy_sub hZxy_sub
  -- Claim 8.2.3: `Z_oy o y \ X_Z = Z_oy o y ∩ HZ` is a singleton
  have hClaim3 : ∀ {y : Y} {o : X_Y}, y ∉ X_Y → o.1 ∉ HY → (e o).1 ∉ HZ →
      ∃! z : Z, z ∈ Z_oy o y \ X_Z := by
    intro y o hy ho heo
    have hZoy_spec := hZ_oy_line ho hy
    have hsub : (Z_oy o y ∩ HZ).Subsingleton := by
      intro u hu v hv; by_contra huv
      have hEq : line u v = Z_oy o y := hZoy_spec.1.line_eq hu.1 hv.1 huv
      exact heo (hEq ▸ isFlat_flatHull _ u hu.2 v hv.2 <|
        subset_flatHull _ ⟨e o, ⟨o, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩)
    have hXoy_ne : X_oy o y ≠ Set.univ := by
      intro hEq
      have h2 : rank (Set.univ : Set X_Y) = 2 :=
        hEq ▸ ((isLine_iff_isFlat_and_rank_eq_two _).mp (hX_oy_line ho hy)).2
      rw [h2] at hrk3; exact absurd hrk3 (by norm_num)
    obtain ⟨x, hxHY, hxoy⟩ := exists_not_mem_two_proper_flats h3X hHY_flat
      (isFlat_of_isLine (hX_oy_line ho hy)) hHY_ne hXoy_ne
    obtain ⟨z, hz1, hz2⟩ := hClaim2 hy ho hxHY
    have hznotX : z ∉ X_Z := by
      intro hzX
      have hz1' : ⟨z, hzX⟩ ∈ e '' X_oy o y := hZoy_spec.2 ▸ hz1
      have hz2' : ⟨z, hzX⟩ ∈ e '' X_oy x y := (hZ_oy_line hxHY hy).2 ▸ hz2
      obtain ⟨w1, hw1, hEq1⟩ := hz1'
      obtain ⟨w2, hw2, hEq2⟩ := hz2'
      have hw : w1 = w2 := e.injective (hEq1.trans hEq2.symm)
      subst hw
      have hwy : w1.1 ≠ y := fun h => hy (h ▸ w1.2)
      have hEq : line o.1 y = line x.1 y := by
        rw [← line_eq_of_mem hw1 (pair_subset_line o.1 y (Or.inr rfl)) hwy,
          line_eq_of_mem hw2 (pair_subset_line x.1 y (Or.inr rfl)) hwy]
      exact hxoy (hEq.symm.subset (pair_subset_line x.1 y (Or.inl rfl)))
    refine ⟨z, ⟨hz1, hznotX⟩, fun z' hz' => ?_⟩
    exact hsub ⟨hz'.1, subset_flatHull _ ⟨Set.mem_univ z', hz'.2⟩⟩
      ⟨hz1, subset_flatHull _ ⟨Set.mem_univ z, hznotX⟩⟩
  -- Claim 8.2.4: for each `y ∈ Y \ X_Y`, unique `z_y ∈ ⋂_{o ∉ HY} Z_oy o y`, with `z_y ∉ X_Z`
  have hClaim4 : ∀ y : Y, y ∉ X_Y →
      ∃! z : Z, (∀ o : X_Y, o.1 ∉ HY → z ∈ Z_oy o y) ∧ z ∉ X_Z := by
    intro y hy
    obtain ⟨o, hoHY, hoHZ⟩ := exists_not_mem_two_proper_flats h3X hHY_flat hHZ_flat hHY_ne hHZ_ne
    have heo : (e o).1 ∉ HZ := hoHZ
    obtain ⟨zy, hzy_mem, hzy_uniq⟩ := hClaim3 hy hoHY heo
    have hZoy_spec := hZ_oy_line hoHY hy
    refine ⟨zy, ⟨fun x hxHY => ?_, hzy_mem.2⟩, fun z' ⟨hz'all, hz'not⟩ =>
      hzy_uniq z' ⟨hz'all o hoHY, hz'not⟩⟩
    by_cases hxoy : x ∈ X_oy o y
    · rw [hZ_oy_eq_of_mem hoHY hxHY hy hxoy]; exact hzy_mem.1
    · obtain ⟨z, hz1, hz2⟩ := hClaim2 hy hoHY hxHY
      have hznotX : z ∉ X_Z := by
        intro hzX
        obtain ⟨w1, hw1, hEq1⟩ := show ⟨z, hzX⟩ ∈ e '' X_oy o y from hZoy_spec.2 ▸ hz1
        obtain ⟨w2, hw2, hEq2⟩ := show ⟨z, hzX⟩ ∈ e '' X_oy x y from (hZ_oy_line hxHY hy).2 ▸ hz2
        have hw : w1 = w2 := e.injective (hEq1.trans hEq2.symm)
        subst hw
        have hwy : w1.1 ≠ y := fun h => hy (h ▸ w1.2)
        have hEq : line o.1 y = line x.1 y := by
          rw [← line_eq_of_mem hw1 (pair_subset_line o.1 y (Or.inr rfl)) hwy,
            line_eq_of_mem hw2 (pair_subset_line x.1 y (Or.inr rfl)) hwy]
        exact hxoy (hEq.symm.subset (pair_subset_line x.1 y (Or.inl rfl)))
      have hEq : z = zy := hzy_uniq z ⟨hz1, hznotX⟩
      exact hEq ▸ hz2
  -- Define `F : Y → Z`
  classical
  let f : Y → Z := fun y =>
    if hy : y ∈ X_Y then (e ⟨y, hy⟩).1 else (hClaim4 y hy).choose
  have hf_X : ∀ x : X_Y, f x.1 = (e x).1 := fun x => dite_eq_left x.2
  have hf_mem : ∀ {y : Y} (hy : y ∉ X_Y) (o : X_Y), o.1 ∉ HY → f y ∈ Z_oy o y := by
    intro y hy o ho
    simp only [f, dite_eq_right hy]
    exact (hClaim4 y hy).choose_spec.1.1 o ho
  have hf_notX : ∀ {y : Y}, y ∉ X_Y → f y ∉ X_Z := by
    intro y hy
    simp only [f, dite_eq_right hy]
    exact (hClaim4 y hy).choose_spec.1.2
  -- Claim 8.2.5: `f` is injective
  have hfinj : Function.Injective f := by
    intro u y hEq
    by_cases hu : u ∈ X_Y <;> by_cases hy : y ∈ X_Y
    · simp only [f, dite_eq_left hu, dite_eq_left hy] at hEq
      exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
    · rw [hf_X ⟨u, hu⟩] at hEq
      exact absurd (hEq ▸ (e ⟨u, hu⟩).2) (hf_notX hy)
    · rw [hf_X ⟨y, hy⟩] at hEq
      exact absurd (hEq.symm ▸ (e ⟨y, hy⟩).2) (hf_notX hu)
    · by_contra huy
      obtain ⟨o, hoHY, _⟩ := exists_not_mem_two_proper_flats h3X hHY_flat hHZ_flat hHY_ne hHZ_ne
      have hfu : f u ∈ Z_oy o u := hf_mem hu o hoHY
      have hfy : f u ∈ Z_oy o y := hEq ▸ hf_mem hy o hoHY
      have hZou := hZ_oy_line hoHY hu
      have hZoy := hZ_oy_line hoHY hy
      have hne_lines : Z_oy o u ≠ Z_oy o y := by
        intro hL
        have hXeq : X_oy o u = X_oy o y := by
          have := hZou.2.symm.trans (hL ▸ hZoy.2)
          exact Set.image_injective.mpr e.injective this
        obtain ⟨x, hx, hxo⟩ := (hX_oy_line hoHY hu).exists_ne o
        have hxo' : o.1 ≠ x.1 := fun h => hxo (Subtype.ext h.symm)
        have hEqY : line o.1 u = line o.1 y := by
          rw [← line_eq_of_mem (pair_subset_line o.1 u (Or.inl rfl)) hx hxo',
            line_eq_of_mem (pair_subset_line o.1 y (Or.inl rfl)) (hXeq.subset hx) hxo']
        have huoy : u ∈ line o.1 y := hEqY ▸ pair_subset_line o.1 u (Or.inr rfl)
        have ho_uy : o.1 ∈ line u y := mem_line_left_of_mem' huoy huy
        exact hoHY (isFlat_flatHull (Set.univ \ X_Y) u
          (subset_flatHull _ ⟨Set.mem_univ u, hu⟩)
          y (subset_flatHull _ ⟨Set.mem_univ y, hy⟩) ho_uy)
      have heo_u : (e o).1 ∈ Z_oy o u :=
        subset_flatHull _ ⟨e o, ⟨o, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩
      have heo_y : (e o).1 ∈ Z_oy o y :=
        subset_flatHull _ ⟨e o, ⟨o, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩
      have hEq_pt : f u = (e o).1 := by
        by_contra hne
        exact hne_lines (hZou.1.eq_of_mem_two hZoy.1 hfu heo_u hfy heo_y hne)
      exact hf_notX hu (hEq_pt ▸ (e o).2)
  -- Claim 8.2.6: `f` is a liner morphism
  have hf_mapL : ∀ a b c : Y, L a b c → L (f a) (f b) (f c) := by
    have haux : ∀ a b c : Y, a ≠ b → b ≠ c → a ≠ c → c ∉ X_Y → L a b c → L (f a) (f b) (f c) := by
      intro a b c hab hbc hac hc hL
      -- Subcase 1: `a ∉ HY`
      by_cases haHY : a ∉ HY
      · have haX : a ∈ X_Y := by
          by_contra h; exact haHY (subset_flatHull _ ⟨Set.mem_univ a, h⟩)
        have hbX : b ∈ X_Y := by
          by_contra hb
          have ha_bc : a ∈ line b c := mem_line_left_of_mem' hL hbc
          exact haHY (isFlat_flatHull (Set.univ \ X_Y) b
            (subset_flatHull _ ⟨Set.mem_univ b, hb⟩)
            c (subset_flatHull _ ⟨Set.mem_univ c, hc⟩) ha_bc)
        have hfc : f c ∈ Z_oy ⟨a, haX⟩ c := hf_mem hc ⟨a, haX⟩ haHY
        have hZac : Z_oy ⟨a, haX⟩ c = line (f a) (f b) := by
          have h1 := (hZ_oy_line (o := ⟨a, haX⟩) haHY hc).1
          have hfa : f a ∈ Z_oy ⟨a, haX⟩ c := by
            rw [hf_X ⟨a, haX⟩]
            exact subset_flatHull _ ⟨e ⟨a, haX⟩, ⟨⟨a, haX⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩,
              rfl⟩
          have hfb : f b ∈ Z_oy ⟨a, haX⟩ c := by
            rw [hf_X ⟨b, hbX⟩]
            exact subset_flatHull _ ⟨e ⟨b, hbX⟩, ⟨⟨b, hbX⟩, hL, rfl⟩, rfl⟩
          exact (h1.line_eq hfa hfb (hfinj.ne hab)).symm
        rw [hZac] at hfc
        exact mem_line_right_of_mem hfc (hfinj.ne hac)
      -- Subcase 2: `a ∈ HY`, hence `b ∈ HY`
      push Not at haHY
      have hbHY : b ∈ HY :=
        isFlat_flatHull _ a haHY c (subset_flatHull _ ⟨Set.mem_univ c, hc⟩) hL
      obtain ⟨o, hoHY, hoHZ⟩ := exists_not_mem_two_proper_flats h3X hHY_flat hHZ_flat hHY_ne hHZ_ne
      have hP : IsPlane (flatHull (insert o.1 (line a c))) :=
        isPlane_flatHull_insert ⟨a, c, hac, rfl⟩
          (fun h => hoHY (isFlat_flatHull _ a haHY c (subset_flatHull _ ⟨Set.mem_univ c, hc⟩) h))
      have hPnot : ¬ flatHull (insert o.1 (line a c)) ⊆ HY :=
        fun h => hoHY (h (subset_flatHull _ (Set.mem_insert _ _)))
      have hPX : IsPlane ((Subtype.val : X_Y → Y) ⁻¹' flatHull (insert o.1 (line a c))) :=
        hNorm.2 _ hP hPnot
      let P₀_X : Set X_Z := e '' ((Subtype.val : X_Y → Y) ⁻¹' flatHull (insert o.1 (line a c)))
      have hP₀_X : IsPlane P₀_X := (e.isPlane_image_iff _).mpr hPX
      let P₀ : Set Z := flatHull (Subtype.val '' P₀_X : Set Z)
      have hP₀_not : ¬ Subtype.val '' P₀_X ⊆ HZ := by
        intro h
        exact hoHZ (h ⟨e o, ⟨o, subset_flatHull _ (Set.mem_insert _ _), rfl⟩, rfl⟩)
      have hP₀_pre : (Subtype.val : X_Z → Z) ⁻¹' P₀ = P₀_X :=
        preimage_flatHull_eq_of_isProjectiveCompletion hPC h3XZ hP₀_X.1 hP₀_not
      have hP₀_plane : IsPlane P₀ := by
        refine ⟨isFlat_flatHull _, le_antisymm ?_ ?_⟩
        · obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank P₀_X
          have hsub : Subtype.val '' P₀_X ⊆ flatHull (Subtype.val '' B : Set Z) :=
            (Set.image_mono hBspan).trans (image_flatHull_subset_flatHull_image B)
          calc rank P₀ = rank (Subtype.val '' P₀_X) := rank_flatHull _
            _ ≤ #(Subtype.val '' B : Set Z) := rank_le_mk_of_subset_flatHull hsub
            _ = #B := Cardinal.mk_image_eq Subtype.val_injective
            _ = 3 := hBmk.trans hP₀_X.2
        · by_contra hlt; push Not at hlt
          have hle2 : rank P₀ ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt)
          have hsub : ∀ x y z : X_Z, x ∈ P₀_X → y ∈ P₀_X → z ∈ P₀_X → x ≠ z → y ∈ line x z := by
            intro x y z hx hy hz hxz
            have hL : IsLine (line x.1 z.1) := ⟨x.1, z.1, fun h => hxz (Subtype.ext h), rfl⟩
            have h2 : rank (line x.1 z.1) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
            have hsubL : line x.1 z.1 ⊆ P₀ :=
              isFlat_flatHull (Subtype.val '' _) x.1 (subset_flatHull _ ⟨x, hx, rfl⟩)
                z.1 (subset_flatHull _ ⟨z, hz, rfl⟩)
            have hEq : line x.1 z.1 = P₀ :=
              isKRanked_two _ _ (isFlat_line _ _) (isFlat_flatHull _) hsubL
                (le_antisymm (rank_mono hsubL) (hle2.trans_eq h2.symm))
                (by rw [h2]; simp) h2.le
            exact hEq.symm.subset (subset_flatHull (Subtype.val '' _) ⟨y, hy, rfl⟩)
          obtain ⟨Λ, hΛ, hΛsub, p, hpP₀, hpΛ⟩ := exists_line_and_point_not_mem_of_isPlane hP₀_X
          obtain ⟨x, hxΛ, z, hzΛ, hxz⟩ := hΛ.exists_two_ne
          exact hpΛ (hΛ.line_eq hxΛ hzΛ hxz ▸ hsub x p z (hΛsub hxΛ) hpP₀ (hΛsub hzΛ) hxz)
      have hmem_P₀ : ∀ p : Y, p ∈ line a c → f p ∈ P₀ := by
        intro p hp
        by_cases hpX : p ∈ X_Y
        · rw [hf_X ⟨p, hpX⟩]
          exact subset_flatHull _ ⟨e ⟨p, hpX⟩, ⟨⟨p, hpX⟩,
            subset_flatHull _ (Set.mem_insert_of_mem _ hp), rfl⟩, rfl⟩
        · have hZop_sub : Z_oy o p ⊆ P₀ := flatHull_mono (Set.image_mono (Set.image_mono
            (fun w hw => isFlat_flatHull _ o.1 (subset_flatHull _ (Set.mem_insert _ _)) p
              (subset_flatHull _ (Set.mem_insert_of_mem _ hp)) hw)))
          exact hZop_sub (hf_mem hpX o hoHY)
      have hfaP₀ : f a ∈ P₀ := hmem_P₀ a (pair_subset_line a c (Or.inl rfl))
      have hfbP₀ : f b ∈ P₀ := hmem_P₀ b hL
      have hfcP₀ : f c ∈ P₀ := hmem_P₀ c (pair_subset_line a c (Or.inr rfl))
      have hfcHZ : f c ∈ HZ := subset_flatHull _ ⟨Set.mem_univ (f c), hf_notX hc⟩
      by_cases hallHZ : f a ∈ HZ ∧ f b ∈ HZ
      · have hP₀inter_flat : IsFlat (P₀ ∩ HZ) :=
          fun u hu v hv w hw => ⟨hP₀_plane.1 u hu.1 v hv.1 hw, isFlat_flatHull _ u hu.2 v hv.2 hw⟩
        have h3rkZ : IsKRanked Z 3 :=
          (isRanked_and_hasExchange_of_isProjective hPC.2.1).1.isKRanked 3
        have hlt3 : rank (P₀ ∩ HZ) < 3 := by
          by_contra hge; push Not at hge
          have hEq : rank (P₀ ∩ HZ) = 3 :=
            le_antisymm (hP₀_plane.2 ▸ rank_mono Set.inter_subset_left) hge
          have hP₀eq : P₀ ∩ HZ = P₀ :=
            h3rkZ _ _ hP₀inter_flat hP₀_plane.1 Set.inter_subset_left
              (hEq.trans hP₀_plane.2.symm) (by rw [hEq]; simp) hEq.le
          have heoP₀ : (e o).1 ∈ P₀ :=
            subset_flatHull (Subtype.val '' _)
              ⟨e o, ⟨o, subset_flatHull _ (Set.mem_insert _ _), rfl⟩, rfl⟩
          exact hoHZ (hP₀eq.symm.subset heoP₀).2
        have hle2 : rank (P₀ ∩ HZ) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt3)
        have hL_ac : IsLine (line (f a) (f c)) := ⟨f a, f c, hfinj.ne hac, rfl⟩
        have h2 : rank (line (f a) (f c)) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL_ac).2
        have hsub : line (f a) (f c) ⊆ P₀ ∩ HZ :=
          fun w hw => ⟨hP₀_plane.1 _ hfaP₀ _ hfcP₀ hw, isFlat_flatHull _ _ hallHZ.1 _ hfcHZ hw⟩
        have hEq : line (f a) (f c) = P₀ ∩ HZ :=
          isKRanked_two _ _ (isFlat_line _ _) hP₀inter_flat hsub
            (le_antisymm (rank_mono hsub) (hle2.trans_eq h2.symm))
            (by rw [h2]; simp) h2.le
        exact hEq.symm.subset ⟨hfbP₀, hallHZ.2⟩
      · -- At least one of `f a, f b` is not in `HZ`
        have hstep : ∀ a' b' : Y, a' ≠ b' → b' ≠ c → a' ≠ c → a' ∈ HY → b' ∈ HY →
            L a' b' c → f a' ∈ P₀ → f b' ∈ P₀ → f a' ∉ HZ → L (f a') (f b') (f c) := by
          intro a' b' ha'b' hb'c ha'c ha'HY hb'HY hL' hfa'P₀ hfb'P₀ hfa'HZ
          have ha'X : a' ∈ X_Y := by
            by_contra h; exact hfa'HZ (subset_flatHull _ ⟨Set.mem_univ (f a'), hf_notX h⟩)
          have hZoc_sub : Z_oy o c ⊆ P₀ := flatHull_mono (Set.image_mono (Set.image_mono
            (fun w hw => isFlat_flatHull _ o.1 (subset_flatHull _ (Set.mem_insert _ _)) c
              (subset_flatHull _
              (Set.mem_insert_of_mem _ (pair_subset_line a c (Or.inr rfl)))) hw)))
          have hlab_sub : line (f a') (f b') ⊆ P₀ := hP₀_plane.1 _ hfa'P₀ _ hfb'P₀
          obtain ⟨c'', hc''1, hc''2⟩ := hPC.2.1.inter_nonempty_of_subset_plane hP₀_plane
            ⟨f a', f b', hfinj.ne ha'b', rfl⟩ (hZ_oy_line hoHY hc).1 hlab_sub hZoc_sub
          by_cases hEq : c'' = f c
          · rw [hEq] at hc''1
            exact mem_line_right_of_mem hc''1 (hfinj.ne ha'c)
          · exfalso
            have hc''X : c'' ∈ X_Z := by
              by_contra hnot
              obtain ⟨z, hz, huniq⟩ := hClaim3 hc hoHY hoHZ
              have h1 : c'' = z := huniq c'' ⟨hc''2, hnot⟩
              have h2 : f c = z := huniq (f c) ⟨hf_mem hc o hoHY, hf_notX hc⟩
              exact hEq (h1.trans h2.symm)
            obtain ⟨c₀, hc₀oc, hc₀eq⟩ := show ⟨c'', hc''X⟩ ∈ e '' X_oy o c from
              (hZ_oy_line hoHY hc).2 ▸ hc''2
            have hc₀notHY : c₀.1 ∉ HY := by
              intro hmem
              have hc₀c : c₀.1 ≠ c := fun h => hc (h ▸ c₀.2)
              have ho_in : o.1 ∈ line c₀.1 c := mem_line_left_of_mem' hc₀oc hc₀c
              exact hoHY (isFlat_flatHull _ c₀.1 hmem c (subset_flatHull _ ⟨Set.mem_univ c, hc⟩)
                ho_in)
            by_cases hb'X : b' ∈ X_Y
            · have hc₀ab : c₀ ∈ line (⟨a', ha'X⟩ : X_Y) ⟨b', hb'X⟩ := by
                rw [← e.mem_line_iff, hc₀eq]
                change c'' ∈ line (e ⟨a', ha'X⟩).1 (e ⟨b', hb'X⟩).1
                rwa [← hf_X ⟨a', ha'X⟩, ← hf_X ⟨b', hb'X⟩]
              have hc₀c : c₀.1 ≠ c := fun h => hc (h ▸ c₀.2)
              have hEqL : line a' c = line a' b' :=
                (line_eq_of_mem (pair_subset_line a' c (Or.inl rfl)) hL' ha'b').symm
              have hc₀ac : c₀.1 ∈ line a' c := hEqL ▸ hc₀ab
              exact hc₀notHY (isFlat_flatHull _ a' ha'HY c (subset_flatHull _ ⟨Set.mem_univ c, hc⟩)
                hc₀ac)
            · have hfb'_in : f b' ∈ Z_oy c₀ b' := hf_mem hb'X c₀ hc₀notHY
              have hc''_in : c'' ∈ Z_oy c₀ b' := by
                have : c'' = (e c₀).1 := (congrArg Subtype.val hc₀eq).symm
                rw [this]
                exact subset_flatHull _ ⟨e c₀, ⟨c₀, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩
              have hc''ne : c'' ≠ f b' := fun h => hf_notX hb'X (h ▸ hc''X)
              have hEqL : line c'' (f b') = Z_oy c₀ b' :=
                (hZ_oy_line hc₀notHY hb'X).1.line_eq hc''_in hfb'_in hc''ne
              have hfa'_in : f a' ∈ Z_oy c₀ b' := hEqL ▸ mem_line_left_of_mem' hc''1 hc''ne
              have ha'_in : (⟨a', ha'X⟩ : X_Y) ∈ X_oy c₀ b' := by
                have : e ⟨a', ha'X⟩ ∈ e '' X_oy c₀ b' := by
                  rw [← (hZ_oy_line hc₀notHY hb'X).2, Set.mem_preimage, ← hf_X ⟨a', ha'X⟩]
                  exact hfa'_in
                obtain ⟨w, hw, hweq⟩ := this
                exact e.injective hweq ▸ hw
              have ha'b'_in : c₀.1 ∈ line a' b' := mem_line_left_of_mem' ha'_in ha'b'
              exact hc₀notHY (isFlat_flatHull _ a' ha'HY b' hb'HY ha'b'_in)
        by_cases hfaHZ : f a ∈ HZ
        · have hfbHZ : f b ∉ HZ := fun h => hallHZ ⟨hfaHZ, h⟩
          have hL' : L b a c := (perm_of_distinct hab hac hbc hL).2.1
          have hres := hstep b a hab.symm hac hbc hbHY haHY hL' hfbP₀ hfaP₀ hfbHZ
          exact (perm_of_distinct (hfinj.ne hab.symm) (hfinj.ne hbc) (hfinj.ne hac) hres).2.1
        · exact hstep a b hab hbc hac haHY hbHY hL hfaP₀ hfbP₀ hfaHZ
    intro a b c hL
    by_cases hab : a = b
    · subst hab; exact refl_left _ _
    by_cases hbc : b = c
    · subst hbc; exact refl_right _ _
    by_cases hac : a = c
    · subst hac; exact absurd (Liner.identity hL) hab
    by_cases hc : c ∈ X_Y
    · by_cases ha : a ∈ X_Y
      · by_cases hb : b ∈ X_Y
        · rw [hf_X ⟨a, ha⟩, hf_X ⟨b, hb⟩, hf_X ⟨c, hc⟩]
          exact e.map_L_iff.mpr hL
        · have hL' : L a c b := (perm_of_distinct hab hac hbc hL).1
          have hres := haux a c b hac (Ne.symm hbc) hab hb hL'
          exact (perm_of_distinct (hfinj.ne hac) (hfinj.ne hab) (hfinj.ne (Ne.symm hbc)) hres).1
      · have hL' : L c b a := (symm_iff a b c).mp hL
        have hres := haux c b a (Ne.symm hbc) (Ne.symm hab) (Ne.symm hac) ha hL'
        exact (symm_iff _ _ _).mp hres
    · exact haux a b c hab hbc hac hc hL
  let F : LinerHom Y Z := { toFun := f, map_L := fun {a b c} => hf_mapL a b c }
  -- Claim 8.2.7: uniqueness
  have hFuniq : ∀ G : LinerHom Y Z, Function.Injective G.toFun →
      (∀ x : X_Y, G.toFun x.1 = (e x).1) → G = F := by
    intro G hGinj hGext
    cases G with | mk g hg =>
    dsimp only at hGinj hGext
    congr 1; funext y
    by_cases hy : y ∈ X_Y
    · rw [hGext ⟨y, hy⟩]; exact (hf_X ⟨y, hy⟩).symm
    · have hgy : g y ∉ X_Z := by
        intro hmem
        have hEq := hGext (e.symm ⟨g y, hmem⟩)
        rw [e.apply_symm_apply] at hEq
        exact hy ((hGinj hEq).symm ▸ (e.symm ⟨g y, hmem⟩).2)
      obtain ⟨o, hoHY, hoHZ⟩ := exists_not_mem_two_proper_flats h3X hHY_flat hHZ_flat hHY_ne hHZ_ne
      obtain ⟨x', hx', hx'o⟩ := (hX_oy_line hoHY hy).exists_ne o
      have hL : L o.1 y x'.1 := mem_line_right_of_mem hx' (fun h => hx'o (Subtype.ext h.symm))
      have hLg : L (g o.1) (g y) (g x'.1) := hg hL
      rw [hGext o, hGext x'] at hLg
      have hZoy_eq : line (e o).1 (e x').1 = Z_oy o y :=
        (hZ_oy_line hoHY hy).1.line_eq
          (subset_flatHull _ ⟨e o, ⟨o, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩)
          (subset_flatHull _ ⟨e x', ⟨x', hx', rfl⟩, rfl⟩)
          (fun h => hx'o (e.injective (Subtype.ext h)).symm)
      have hgy_in : g y ∈ Z_oy o y := hZoy_eq ▸ hLg
      obtain ⟨z, hz, huniq⟩ := hClaim3 hy hoHY hoHZ
      have h1 : g y = z := huniq (g y) ⟨hgy_in, hgy⟩
      have h2 : f y = z := huniq (f y) ⟨hf_mem hy o hoHY, hf_notX hy⟩
      exact h1.trans h2.symm
  refine ⟨⟨F, ⟨hfinj, hf_X⟩, fun G ⟨hGinj, hGext⟩ => hFuniq G hGinj hGext⟩, ?_⟩
  -- Claim 8.2.8: if `Y` is 3-ranked, `F` is a liner embedding
  intro h3rkY G hGinj hGext a b c
  rw [hFuniq G hGinj hGext]
  refine ⟨?_, hf_mapL a b c⟩
  intro hL'
  by_cases hab : a = b
  · subst hab; exact refl_left _ _
  by_cases hbc : b = c
  · subst hbc; exact refl_right _ _
  by_cases hac : a = c
  · subst hac; exact absurd (hfinj (Liner.identity hL')) hab
  have hL_acZ : IsLine (line (f a) (f c)) := ⟨f a, f c, hfinj.ne hac, rfl⟩
  let Lac_X : Set X_Y := e ⁻¹' ((Subtype.val : X_Z → Z) ⁻¹' line (f a) (f c))
  have hLac_flat : IsFlat Lac_X := by
    have h1 : IsFlat ((Subtype.val : X_Z → Z) ⁻¹' line (f a) (f c)) :=
      isFlat_preimage_of_isFlat (isFlat_line _ _)
    have h2 : Lac_X = e.symm '' ((Subtype.val : X_Z → Z) ⁻¹' line (f a) (f c)) := by
      ext x; simp only [Lac_X, Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨e x, h, e.symm_apply_apply x⟩, fun ⟨z, hz, hEq⟩ => by
        rw [← hEq, e.apply_symm_apply]; exact hz⟩
    rw [h2]; exact (e.symm.isFlat_image_iff _).mpr h1
  have hLac_ne : Lac_X ≠ Set.univ := by
    intro hEq
    have hsub : X_Z ⊆ line (f a) (f c) := fun z hz => by
      have : e.symm ⟨z, hz⟩ ∈ Lac_X := hEq ▸ Set.mem_univ _
      have hmem : e.symm ⟨z, hz⟩ ∈ Lac_X := hEq ▸ Set.mem_univ _
      change (e (e.symm ⟨z, hz⟩)).1 ∈ line (f a) (f c) at hmem
      rwa [e.apply_symm_apply] at hmem
    have huniv : Set.univ = line (f a) (f c) :=
      Set.Subset.antisymm (flatHull_eq_univ_of_isCompletion hPC.1 ▸
        flatHull_minimal (isFlat_line _ _) hsub) (Set.subset_univ _)
    have hrkZ2 : rank (Set.univ : Set X_Z) ≤ 2 := by
      have h2 : rank (Set.univ : Set Z) = 2 :=
        huniv ▸ ((isLine_iff_isFlat_and_rank_eq_two _).mp hL_acZ).2
      have hsub2 : ∀ x y z : X_Z, x ≠ z → y ∈ line x z := fun x y z hxz => by
        have hL : IsLine (line x.1 z.1) := ⟨x.1, z.1, fun h => hxz (Subtype.ext h), rfl⟩
        have h2' : rank (line x.1 z.1) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
        have hEq' : line x.1 z.1 = Set.univ :=
          isKRanked_two _ _ (isFlat_line _ _) isFlat_univ (Set.subset_univ _)
            (h2'.trans h2.symm) (by rw [h2']; simp) h2'.le
        exact hEq'.symm.subset (Set.mem_univ y.1)
      obtain ⟨u, _, v, _, huv⟩ := exists_pair_ne_of_two_le_mk (by
        have : (2 : Cardinal.{u}) ≤ rank (Set.univ : Set X_Z) :=
          le_trans (by norm_num) (hrk_eq.symm ▸ hrk3)
        exact this.trans (rank_le_mk _))
      have hspan : (Set.univ : Set X_Z) ⊆ flatHull ({u, v} : Set X_Z) := fun w _ =>
        flatHull_pair u v ▸ hsub2 u w v huv
      exact (rank_le_mk_of_subset_flatHull hspan).trans (mk_pair_le_two u v)
    rw [hrk_eq] at hrkZ2
    exact absurd (hrk3.trans hrkZ2) (by norm_num)
  -- Choose `o : X_Y` with `o.1 ∉ HY`, `(e o).1 ∉ line (f a) (f c)`, and
  -- `flatHull (insert (e o).1 (line (f a) (f c))) ⊈ HZ`.
  have hex_o : ∃ o : X_Y, o.1 ∉ HY ∧ (e o).1 ∉ line (f a) (f c) ∧
      ¬ flatHull (insert (e o).1 (line (f a) (f c))) ⊆ HZ := by
    by_cases hsub : line (f a) (f c) ⊆ HZ
    · obtain ⟨o, hoHY, hoHZ⟩ := exists_not_mem_two_proper_flats h3X hHY_flat hHZ_flat hHY_ne hHZ_ne
      exact ⟨o, hoHY, fun h => hoHZ (hsub h),
        fun h => hoHZ (h (subset_flatHull _ (Set.mem_insert _ _)))⟩
    · obtain ⟨o, hoHY, hoLac⟩ :=
        exists_not_mem_two_proper_flats h3X hHY_flat hLac_flat hHY_ne hLac_ne
      exact ⟨o, hoHY, hoLac,
        fun h => hsub ((Set.subset_insert _ _).trans (subset_flatHull _) |>.trans h)⟩
  obtain ⟨o, hoHY, hoLac, hP₀not⟩ := hex_o
  let P₀ : Set Z := flatHull (insert (e o).1 (line (f a) (f c)))
  have hP₀ : IsPlane P₀ := isPlane_flatHull_insert hL_acZ hoLac
  have hZnorm : IsNormalCompletion X_Z := isNormalCompletion_of_isLong_three hPC h3XZ
  have hP₀X : IsPlane ((Subtype.val : X_Z → Z) ⁻¹' P₀) := hZnorm.2 P₀ hP₀ hP₀not
  let PX : Set X_Y := e.symm '' ((Subtype.val : X_Z → Z) ⁻¹' P₀)
  have hPX : IsPlane PX := (e.symm.isPlane_image_iff _).mpr hP₀X
  let P : Set Y := flatHull (Subtype.val '' PX : Set Y)
  have hP_rk_le : rank P ≤ 3 := by
    obtain ⟨B, hBspan, hBmk⟩ := exists_set_mk_eq_rank PX
    have hsub : Subtype.val '' PX ⊆ flatHull (Subtype.val '' B : Set Y) :=
      (Set.image_mono hBspan).trans (image_flatHull_subset_flatHull_image B)
    calc rank P = rank (Subtype.val '' PX) := rank_flatHull _
      _ ≤ #(Subtype.val '' B : Set Y) := rank_le_mk_of_subset_flatHull hsub
      _ = #B := Cardinal.mk_image_eq Subtype.val_injective
      _ = 3 := hBmk.trans hPX.2
  have hmem_P : ∀ p : Y, f p ∈ P₀ → p ∈ P := by
    intro p hfpP₀
    by_cases hpX : p ∈ X_Y
    · have h1 : e ⟨p, hpX⟩ ∈ (Subtype.val : X_Z → Z) ⁻¹' P₀ := by
        rw [Set.mem_preimage, ← hf_X ⟨p, hpX⟩]
        exact hfpP₀
      have h2 : (⟨p, hpX⟩ : X_Y) ∈ PX := ⟨e ⟨p, hpX⟩, h1, e.symm_apply_apply _⟩
      exact subset_flatHull _ ⟨⟨p, hpX⟩, h2, rfl⟩
    · have hZop_sub : Z_oy o p ⊆ P₀ := by
        have h1 : (e o).1 ∈ P₀ := subset_flatHull _ (Set.mem_insert _ _)
        have hfp : f p ∈ Z_oy o p := hf_mem hpX o hoHY
        have heo_ne : (e o).1 ≠ f p := fun h => hf_notX hpX (h ▸ (e o).2)
        have hEq : line (e o).1 (f p) = Z_oy o p :=
          (hZ_oy_line hoHY hpX).1.line_eq
            (subset_flatHull _ ⟨e o, ⟨o, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩) hfp heo_ne
        exact hEq ▸ isFlat_flatHull _ _ h1 _ hfpP₀
      have hXop_sub : X_oy o p ⊆ PX := by
        intro w hw
        have hwZ : (e w).1 ∈ P₀ := hZop_sub (subset_flatHull _ ⟨e w, ⟨w, hw, rfl⟩, rfl⟩)
        exact ⟨e w, hwZ, e.symm_apply_apply w⟩
      obtain ⟨x, hx, hxo⟩ := (hX_oy_line hoHY hpX).exists_ne o
      have hxo' : o.1 ≠ x.1 := fun h => hxo (Subtype.ext h.symm)
      have hp_ox : p ∈ line o.1 x.1 := mem_line_right_of_mem hx hxo'
      exact isFlat_flatHull (Subtype.val '' PX) o.1
        (subset_flatHull (Subtype.val '' PX) ⟨o, hXop_sub (pair_subset_line _ _ (Or.inl rfl)), rfl⟩)
        x.1 (subset_flatHull (Subtype.val '' PX) ⟨x, hXop_sub hx, rfl⟩) hp_ox
  have haP : a ∈ P :=
    hmem_P a (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inl rfl))))
  have hbP : b ∈ P := hmem_P b (subset_flatHull _ (Set.mem_insert_of_mem _ hL'))
  have hcP : c ∈ P :=
    hmem_P c (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inr rfl))))
  have hoP : o.1 ∈ P := hmem_P o.1 (by rw [hf_X o]; exact subset_flatHull _ (Set.mem_insert _ _))
  by_cases hallHY : a ∈ HY ∧ b ∈ HY ∧ c ∈ HY
  · have hPinter_flat : IsFlat (P ∩ HY) :=
      fun u hu v hv w hw =>
        ⟨isFlat_flatHull _ u hu.1 v hv.1 hw, isFlat_flatHull (Set.univ \ X_Y) u hu.2 v hv.2 hw⟩
    have hlt3 : rank (P ∩ HY) < 3 := by
      by_contra hge; push Not at hge
      have hEq : rank (P ∩ HY) = 3 :=
        le_antisymm ((rank_mono Set.inter_subset_left).trans hP_rk_le) hge
      have hP3 : rank P = 3 := le_antisymm hP_rk_le (hEq ▸ rank_mono Set.inter_subset_left)
      have hPeq : P ∩ HY = P :=
        h3rkY _ _ hPinter_flat (isFlat_flatHull _) Set.inter_subset_left
          (hEq.trans hP3.symm) (by rw [hEq]; simp) hEq.le
      exact hoHY (hPeq.symm.subset hoP).2
    have hle2 : rank (P ∩ HY) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt3)
    have hL : IsLine (line a c) := ⟨a, c, hac, rfl⟩
    have h2 : rank (line a c) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
    have hsub : line a c ⊆ P ∩ HY := fun w hw =>
      ⟨isFlat_flatHull _ a haP c hcP hw,
      isFlat_flatHull (Set.univ \ X_Y) a hallHY.1 c hallHY.2.2 hw⟩
    have hEq : line a c = P ∩ HY :=
      isKRanked_two _ _ (isFlat_line _ _) hPinter_flat hsub
        (le_antisymm (rank_mono hsub) (hle2.trans_eq h2.symm))
        (by rw [h2]; simp) h2.le
    exact hEq.symm.subset ⟨hbP, hallHY.2.1⟩
  · -- At least one of `a, b, c` is not in `HY`
    have hstep : ∀ a' b' c' : Y, a' ≠ b' → b' ≠ c' → a' ≠ c' → a' ∉ HY →
        L (f a') (f b') (f c') → L a' b' c' := by
      intro a' b' c' ha'b' hb'c' ha'c' ha'HY hLa'
      have ha'X : a' ∈ X_Y := by
        by_contra h; exact ha'HY (subset_flatHull _ ⟨Set.mem_univ a', h⟩)
      by_cases hb'X : b' ∈ X_Y
      · by_cases hc'X : c' ∈ X_Y
        · rw [hf_X ⟨a', ha'X⟩, hf_X ⟨b', hb'X⟩, hf_X ⟨c', hc'X⟩] at hLa'
          exact e.map_L_iff.mp hLa'
        · have hZac_eq : Z_oy ⟨a', ha'X⟩ c' = line (f a') (f c') :=
            ((hZ_oy_line (o := ⟨a', ha'X⟩) ha'HY hc'X).1.line_eq
              (by rw [hf_X ⟨a', ha'X⟩]; exact subset_flatHull _ ⟨e ⟨a', ha'X⟩,
                ⟨⟨a', ha'X⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩)
              (hf_mem hc'X ⟨a', ha'X⟩ ha'HY) (hfinj.ne ha'c')).symm
          have hfb'_in : e ⟨b', hb'X⟩ ∈ e '' X_oy ⟨a', ha'X⟩ c' := by
            rw [← (hZ_oy_line (o := ⟨a', ha'X⟩) ha'HY hc'X).2, hZac_eq,
              Set.mem_preimage, ← hf_X ⟨b', hb'X⟩]
            exact hLa'
          obtain ⟨w, hw, hweq⟩ := hfb'_in
          rw [e.injective hweq] at hw
          exact hw
      · by_cases hc'X : c' ∈ X_Y
        · have hZab_eq : Z_oy ⟨a', ha'X⟩ b' = line (f a') (f b') :=
            ((hZ_oy_line (o := ⟨a', ha'X⟩) ha'HY hb'X).1.line_eq
              (by rw [hf_X ⟨a', ha'X⟩]; exact subset_flatHull _ ⟨e ⟨a', ha'X⟩,
                ⟨⟨a', ha'X⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩)
              (hf_mem hb'X ⟨a', ha'X⟩ ha'HY) (hfinj.ne ha'b')).symm
          have hfc'_in : e ⟨c', hc'X⟩ ∈ e '' X_oy ⟨a', ha'X⟩ b' := by
            rw [← (hZ_oy_line (o := ⟨a', ha'X⟩) ha'HY hb'X).2, hZab_eq,
              Set.mem_preimage, ← hf_X ⟨c', hc'X⟩]
            exact mem_line_right_of_mem hLa' (hfinj.ne ha'b')
          obtain ⟨w, hw, hweq⟩ := hfc'_in
          rw [e.injective hweq] at hw
          exact mem_line_right_of_mem hw ha'c'
        · -- Both `b', c' ∉ X_Y`
          have hZab_eq : Z_oy ⟨a', ha'X⟩ b' = line (f a') (f c') :=
            ((hZ_oy_line (o := ⟨a', ha'X⟩) ha'HY hb'X).1.line_eq
              (by rw [hf_X ⟨a', ha'X⟩]; exact subset_flatHull _ ⟨e ⟨a', ha'X⟩,
                ⟨⟨a', ha'X⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩)
              (hf_mem hb'X ⟨a', ha'X⟩ ha'HY) (hfinj.ne ha'b')).symm.trans
              (line_eq_of_mem (pair_subset_line (f a') (f c') (Or.inl rfl)) hLa' (hfinj.ne ha'b'))
          have hZac_eq : Z_oy ⟨a', ha'X⟩ c' = line (f a') (f c') :=
            ((hZ_oy_line (o := ⟨a', ha'X⟩) ha'HY hc'X).1.line_eq
              (by rw [hf_X ⟨a', ha'X⟩]; exact subset_flatHull _ ⟨e ⟨a', ha'X⟩,
                ⟨⟨a', ha'X⟩, pair_subset_line _ _ (Or.inl rfl), rfl⟩, rfl⟩)
              (hf_mem hc'X ⟨a', ha'X⟩ ha'HY) (hfinj.ne ha'c')).symm
          have hXeq : X_oy ⟨a', ha'X⟩ b' = X_oy ⟨a', ha'X⟩ c' := by
            have := (hZ_oy_line ha'HY hb'X).2.symm.trans ((hZab_eq.trans hZac_eq.symm) ▸
              (hZ_oy_line ha'HY hc'X).2)
            exact Set.image_injective.mpr e.injective this
          obtain ⟨x, hx, hxa⟩ := (hX_oy_line (o := ⟨a', ha'X⟩) ha'HY hb'X).exists_ne ⟨a', ha'X⟩
          have hxa' : a' ≠ x.1 := fun h => hxa (Subtype.ext h.symm)
          have hEq : line a' b' = line a' c' := by
            rw [← line_eq_of_mem (pair_subset_line a' b' (Or.inl rfl)) hx hxa',
              line_eq_of_mem (pair_subset_line a' c' (Or.inl rfl)) (hXeq.subset hx) hxa']
          exact hEq.subset (pair_subset_line a' b' (Or.inr rfl))
    by_cases haHY : a ∈ HY
    · by_cases hbHY : b ∈ HY
      · have hcHY : c ∉ HY := fun h => hallHY ⟨haHY, hbHY, h⟩
        have hres := hstep c b a (Ne.symm hbc) (Ne.symm hab) (Ne.symm hac) hcHY
          ((symm_iff _ _ _).mp hL')
        exact (symm_iff _ _ _).mp hres
      · have hL'' : L (f b) (f a) (f c) :=
          (perm_of_distinct (hfinj.ne hab) (hfinj.ne hac) (hfinj.ne hbc) hL').2.1
        have hres := hstep b a c (Ne.symm hab) hac hbc hbHY hL''
        exact (perm_of_distinct (Ne.symm hab) hbc hac hres).2.1
    · exact hstep a b c hab hbc hac haHY hL'

/-- Theorems 8.2.9 and 8.2.11: Any isomorphism `e : LinerEquiv X_Y X_Z` between 3-long
subliners with projective completions `Y` and `Z` extends uniquely to a liner isomorphism
`F : LinerEquiv Y Z`. -/
theorem existsUnique_linerEquiv_of_isProjectiveCompletion {X_Y : Set Y} {X_Z : Set Z}
    (hPCY : IsProjectiveCompletion X_Y) (hPCZ : IsProjectiveCompletion X_Z)
    (h3X : IsLong X_Y 3) (e : LinerEquiv X_Y X_Z) :
    ∃! F : LinerEquiv Y Z, ∀ x : X_Y, F x.1 = (e x).1 := by
  have h3XZ : IsLong X_Z 3 := isLong_of_equiv e h3X
  have hNormY : IsNormalCompletion X_Y := isNormalCompletion_of_isLong_three hPCY h3X
  have hNormZ : IsNormalCompletion X_Z := isNormalCompletion_of_isLong_three hPCZ h3XZ
  have h3rkY : IsKRanked Y 3 := (isRanked_and_hasExchange_of_isProjective hPCY.2.1).1.isKRanked 3
  obtain ⟨⟨F, ⟨hFinj, hFext⟩, hFuniq⟩, hFemb⟩ :=
    existsUnique_inj_linerHom_of_isNormalCompletion hNormY hPCZ h3X e
  obtain ⟨⟨G, ⟨hGinj, hGext⟩, _⟩, _⟩ :=
    existsUnique_inj_linerHom_of_isNormalCompletion hNormZ hPCY h3XZ e.symm
  obtain ⟨⟨idY, _, hidY_uniq⟩, _⟩ :=
    existsUnique_inj_linerHom_of_isNormalCompletion hNormY hPCY h3X
      ⟨Equiv.refl _, Iff.rfl⟩
  obtain ⟨⟨idZ, _, hidZ_uniq⟩, _⟩ :=
    existsUnique_inj_linerHom_of_isNormalCompletion hNormZ hPCZ h3XZ
      ⟨Equiv.refl _, Iff.rfl⟩
  let GF : LinerHom Y Y :=
    { toFun := G.toFun ∘ F.toFun
      map_L := fun h => G.map_L (F.map_L h) }
  let FG : LinerHom Z Z :=
    { toFun := F.toFun ∘ G.toFun
      map_L := fun h => F.map_L (G.map_L h) }
  let idHomY : LinerHom Y Y := { toFun := id, map_L := fun h => h }
  let idHomZ : LinerHom Z Z := { toFun := id, map_L := fun h => h }
  have hGF_eq : GF = idHomY :=
    (hidY_uniq GF ⟨hGinj.comp hFinj, fun x => by
      change G.toFun (F.toFun x.1) = x.1
      rw [hFext x, hGext (e x)]
      exact congrArg Subtype.val (e.symm_apply_apply x)⟩).trans
      (hidY_uniq idHomY ⟨Function.injective_id, fun _ => rfl⟩).symm
  have hFG_eq : FG = idHomZ :=
    (hidZ_uniq FG ⟨hFinj.comp hGinj, fun x => by
      change F.toFun (G.toFun x.1) = x.1
      rw [hGext x, hFext (e.symm x)]
      exact congrArg Subtype.val (e.apply_symm_apply x)⟩).trans
      (hidZ_uniq idHomZ ⟨Function.injective_id, fun _ => rfl⟩).symm
  have hleft : Function.LeftInverse G.toFun F.toFun := fun y =>
    congrFun (congrArg LinerHom.toFun hGF_eq) y
  have hright : Function.RightInverse G.toFun F.toFun := fun z =>
    congrFun (congrArg LinerHom.toFun hFG_eq) z
  let E : LinerEquiv Y Z :=
    { toFun := F.toFun
      invFun := G.toFun
      left_inv := hleft
      right_inv := hright
      map_L_iff := fun {a b c} => hFemb h3rkY F hFinj hFext a b c }
  refine ⟨E, hFext, fun E' hE' => ?_⟩
  let E'hom : LinerHom Y Z := { toFun := E'.toFun, map_L := fun h => E'.map_L_iff.mpr h }
  have hEq : E'hom = F := hFuniq E'hom ⟨E'.injective, hE'⟩
  have hfun : ∀ x, E'.toEquiv x = E.toEquiv x :=
    fun x => congrFun (congrArg LinerHom.toFun hEq) x
  cases E'
  congr 1
  exact Equiv.ext hfun

/-- Corollary 8.2.10: For any 3-long completely regular liner `X`, any projective completion `Y`
of `X` (via `e : LinerEquiv X S`) admits a unique liner isomorphism `F : Y ≃ SpreadCompletion X`
extending `Sum.inl ∘ e.symm`. -/
theorem existsUnique_linerEquiv_spreadCompletion {X : Type u} [Liner X]
    (hCR : IsCompletelyRegular X) (h3X : IsLong X 3)
    {S : Set Y} (hPC : IsProjectiveCompletion S) (e : LinerEquiv X S) :
    letI := spreadCompletionLiner hCR.1
    ∃! F : LinerEquiv Y (SpreadCompletion X), ∀ x : X, F (e x).1 = Sum.inl x := by
  let := spreadCompletionLiner hCR.1
  obtain ⟨h3rk', hProjS, h3S⟩ := spreadCompletion_isProjective_and_three_long_of_three_long hCR h3X
  have hEq_inst : h3rk' = hCR.1 := rfl
  rw [hEq_inst] at hProjS h3S
  let SX : Set (SpreadCompletion X) := Set.range Sum.inl
  have hPCSX : IsProjectiveCompletion SX := by
    refine ⟨⟨h3S, ?_⟩, hProjS, ?_⟩
    · have hdiff : (Set.univ : Set (SpreadCompletion X)) \ SX =
          Sum.inr '' (Set.univ : Set (Boundary X)) := by
        ext p; cases p with
        | inl x => simp [SX]
        | inr d => simp [SX]
      rw [hdiff, flatHull_eq_self (isFlat_boundary hCR.1)]
      intro hEq
      have hXne : Nonempty X := by
        by_contra hemp
        have hSemp : S = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
          hemp ⟨e.symm ⟨y, hy⟩⟩
        have hdiffS : (Set.univ : Set Y) \ S = Set.univ := by simp [hSemp]
        exact hPC.1.2 (by rw [hdiffS, flatHull_eq_self isFlat_univ])
      obtain ⟨x⟩ := hXne
      have : (Sum.inl x : SpreadCompletion X) ∈ Sum.inr '' (Set.univ : Set (Boundary X)) :=
        hEq ▸ Set.mem_univ _
      rcases this with ⟨_, _, h⟩
      exact Sum.inl_ne_inr h.symm
    · intro hrk2
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hSXuniv : SX = Set.univ := Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp hemp)
      have hX2 : rank (Set.univ : Set X) = 2 := by
        let eInl : LinerEquiv X SX :=
          { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
            invFun := fun p => p.2.choose
            left_inv :=
              fun x => Sum.inl_injective (⟨x, rfl⟩ : ∃ a, Sum.inl a = Sum.inl x).choose_spec
            right_inv := fun p => Subtype.ext p.2.choose_spec
            map_L_iff := fun {a b c} => by
              change spreadL (Sum.inl a) (Sum.inl b) (Sum.inl c) ↔ L a b c
              rfl }
        exact (rank_univ_of_equiv eInl).symm.trans hrk2
      have hS2 : rank (Set.univ : Set S) = 2 := (rank_univ_of_equiv e).trans hX2
      obtain ⟨y, _, hyS⟩ := hPC.2.2 hS2
      have hLuniv : IsLine (Set.univ : Set X) :=
        (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, hX2⟩
      have hspread : IsSpreadingLine (Set.univ : Set X) := by
        refine ⟨hLuniv, ⟨fun Λ hΛ => hΛ.1, fun x => ⟨Set.univ, ⟨⟨hLuniv, isParallel_refl _⟩,
          Set.mem_univ x⟩, fun Λ ⟨⟨hΛline, _⟩, hxΛ⟩ => by
            have h2 : rank Λ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛline).2
            exact isKRanked_two Λ Set.univ (isFlat_of_isLine hΛline) isFlat_univ
              (Set.subset_univ _) (h2.trans hX2.symm) (by rw [h2]; simp) h2.le⟩⟩,
          fun Λ hΛ => by
            have hEq : Λ = Set.univ := by
              have h2 : rank Λ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ.1).2
              exact isKRanked_two Λ Set.univ (isFlat_of_isLine hΛ.1) isFlat_univ
                (Set.subset_univ _) (h2.trans hX2.symm) (by rw [h2]; simp) h2.le
            rw [hEq]⟩
      have hmem : (Sum.inr (Boundary.ofSpreading hspread) : SpreadCompletion X) ∈ SX :=
        hSXuniv ▸ Set.mem_univ _
      rcases hmem with ⟨x, hx⟩
      exact Sum.inl_ne_inr hx
  let eInl : LinerEquiv X SX :=
    { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.choose
      left_inv := fun x => Sum.inl_injective (⟨x, rfl⟩ : ∃ a, Sum.inl a = Sum.inl x).choose_spec
      right_inv := fun p => Subtype.ext p.2.choose_spec
      map_L_iff := fun {a b c} => Iff.rfl }
  let e' : LinerEquiv S SX :=
    { toEquiv := e.symm.toEquiv.trans eInl.toEquiv
      map_L_iff := eInl.map_L_iff.trans e.symm.map_L_iff }
  have h3S' : IsLong S 3 := isLong_of_equiv e h3X
  obtain ⟨F, hFext, hFuniq⟩ := existsUnique_linerEquiv_of_isProjectiveCompletion hPC hPCSX h3S' e'
  refine ⟨F, fun x => ?_, fun F' hF' => hFuniq F' fun s => ?_⟩
  · exact (hFext (e x)).trans (congrArg Sum.inl (e.symm_apply_apply x))
  · exact (congrArg (fun p : S => F'.toFun p.1) (e.apply_symm_apply s)).symm.trans (hF' (e.symm s))

end Uniqueness

end Liner
