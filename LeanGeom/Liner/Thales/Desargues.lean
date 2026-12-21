import LeanGeom.Liner.Thales.Basic
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Spread

/-!
# Thalesian, Desarguesian, and Para-Playfair Liners (Chapter 11, §11.1)

This file proves:
- Theorem 11.1.5: Every Desarguesian Proclus liner is Thalesian.
- Theorem 11.1.7 (Inverse Thales Theorem): In a Thalesian para-Playfair liner,
  two disjoint triangles with parallel corresponding sides and one pair of disjoint
  vertex-connecting lines have all three vertex-connecting lines parallel.
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-- Theorem 11.1.5: Every Desarguesian Proclus liner is Thalesian. -/
theorem isThalesian_of_isDesarguesian_isProclus
    (hDes : IsDesarguesian X) (hProcl : IsProclus X) : IsThalesian X := by
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
  rw [isThalesian_iff_forall_threeLong_plane_of_isProclus hProcl]
  intro P hP h3P
  have hP_des : IsDesarguesian P :=
    (isDesarguesian_iff_forall_threeLong_plane_of_isProclus hProcl).mp hDes P hP h3P
  have hP_procl : IsProclus P := by
    intro Q L _ hL _ x hx Λ₁ hΛ₁ Λ₂ hΛ₂
    have himg : ∀ {M : Set P}, IsLine M → IsLine (Subtype.val '' M : Set X) := by
      rintro M ⟨u, v, huv, rfl⟩
      exact ⟨u.1, v.1, Subtype.coe_ne_coe.mpr huv, val_image_line_of_isFlat hP.1 u v⟩
    have hx_X : x.1 ∈ P \ (Subtype.val '' L : Set X) :=
      ⟨x.2, fun ⟨y, hyL, hyx⟩ => hx.2 (Subtype.ext hyx ▸ hyL)⟩
    have hmem : ∀ {Λ : Set P}, Λ ∈ parallelLines Q L x →
        (Subtype.val '' Λ : Set X) ∈ parallelLines P (Subtype.val '' L) x.1 := by
      intro Λ ⟨hΛL, hxΛ, hΛsub⟩
      refine ⟨himg hΛL, ⟨x, hxΛ, rfl⟩, ?_⟩
      rintro _ ⟨y, hyΛ, rfl⟩
      exact ⟨y.2, fun ⟨z, hzL, hzy⟩ => (hΛsub hyΛ).2 (Subtype.ext hzy ▸ hzL)⟩
    exact Set.image_injective.mpr Subtype.val_injective
      (hProcl P (Subtype.val '' L) hP (himg hL) (Subtype.coe_image_subset P L) x.1 hx_X
        (hmem hΛ₁) (hmem hΛ₂))
  have hP_pa : IsProaffine P := isProaffine_of_isProclus hP_procl
  have hP_3reg : IsKRegular P 3 :=
    (isKRegular_iff_isKProregular_of_isLong_three h3P 3).mpr
      (isKProregular_three_of_isProclus hP_procl)
  have hP_rk : rank (Set.univ : Set P) = 3 := by
    rw [rank_univ_subliner_of_isFlat hP.1 (hP.2 ▸ hEx3), hP.2]
  have hP_reg : IsRegular P :=
    isRegular_iff_isKRegular_rank_univ.mpr (hP_rk ▸ hP_3reg)
  have hP_3rk : IsKRanked P 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hP_procl)).1
  rw [isThalesian_iff_parallel_of_isKRanked_three hP_3rk]
  intro _ A B C _ hA hB hC _ _ _ hAB_ne hAC_ne hBC_ne hAB_par hAC_par hBC_par
    a ha a' ha' b hb b' hb' c hc c' hc' hab_par hbc_par
  have hpar_set : AreParallel ({A, B, C} : Set (Set P)) := by
    refine ⟨?_, ?_⟩
    · intro L hL
      rcases hL with rfl | rfl | rfl <;> assumption
    · intro L hL M hM
      rcases hL with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl
      · exact isParallel_refl M
      · exact hAB_par
      · exact hAC_par
      · exact isParallel_symm hAB_par
      · exact isParallel_refl M
      · exact hBC_par
      · exact isParallel_symm hAC_par
      · exact isParallel_symm hBC_par
      · exact isParallel_refl M
  exact parallel_desargues_sides hP_des hP_pa hP_reg hpar_set hAB_ne hAC_ne hBC_ne
    ha ha' hb hb' hc hc' hab_par hbc_par

/-- Theorem 11.1.7 (Inverse Thales Theorem): Let `a b c` and `a' b' c'` be two disjoint
triangles in a Thalesian para-Playfair liner `X` with parallel corresponding sides.
If `line a a' ∩ line b b' = ∅`, then `line a a' ∥ line c c'` and `line c c' ∥ line b b'`. -/
theorem inverse_thales (hTh : IsThalesian X) (hPP : IsParaPlayfair X)
    {a b c a' b' c' : X} (hT1 : IsTriangle a b c) (hT2 : IsTriangle a' b' c')
    (hdisj : DisjointTriangles a b c a' b' c')
    (hab_par : IsParallel (line a b) (line a' b'))
    (hbc_par : IsParallel (line b c) (line b' c'))
    (hac_par : IsParallel (line a c) (line a' c'))
    (haabb : line a a' ∩ line b b' = ∅) :
    IsParallel (line a a') (line c c') ∧ IsParallel (line c c') (line b b') := by
  have hProcl : IsProclus X := isProclus_of_isParaPlayfair hPP
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hne_disj : ∀ x ∈ ({a, b, c} : Set X), ∀ y ∈ ({a', b', c'} : Set X), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    exact Set.eq_empty_iff_forall_notMem.mp hdisj x ⟨hx, hy⟩
  have haa' : a ≠ a' := hne_disj a (by simp) a' (by simp)
  have hbb' : b ≠ b' := hne_disj b (by simp) b' (by simp)
  have hcc' : c ≠ c' := hne_disj c (by simp) c' (by simp)
  have hLaa' : IsLine (line a a') := ⟨a, a', haa', rfl⟩
  have hLbb' : IsLine (line b b') := ⟨b, b', hbb', rfl⟩
  have hLcc' : IsLine (line c c') := ⟨c, c', hcc', rfl⟩
  have hLab : IsLine (line a b) := ⟨a, b, hT1.ne_ab, rfl⟩
  have hLa'b' : IsLine (line a' b') := ⟨a', b', hT2.ne_ab, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hT1.ne_bc, rfl⟩
  have hLb'c' : IsLine (line b' c') := ⟨b', c', hT2.ne_bc, rfl⟩
  have hLac : IsLine (line a c) := ⟨a, c, hT1.ne_ac, rfl⟩
  have hLa'c' : IsLine (line a' c') := ⟨a', c', hT2.ne_ac, rfl⟩
  have hpar_aa'_bb' : IsParallel (line a a') (line b b') := by
    refine (isParallel_lines_iff h3rk hLaa' hLbb').mpr ⟨?_, Or.inr haabb⟩
    have hsub : line a a' ∪ line b b' ⊆ flatHull (line a b ∪ line a' b') := Set.union_subset
      (isFlat_flatHull _ a (subset_flatHull _ (Or.inl (pair_subset_line a b (Set.mem_insert _ _))))
        a' (subset_flatHull _ (Or.inr (pair_subset_line a' b' (Set.mem_insert _ _)))))
      (isFlat_flatHull _ b (subset_flatHull _
          (Or.inl (pair_subset_line a b (Set.mem_insert_of_mem _ rfl))))
        b' (subset_flatHull _ (Or.inr (pair_subset_line a' b' (Set.mem_insert_of_mem _ rfl)))))
    calc rank (line a a' ∪ line b b') ≤ rank (flatHull (line a b ∪ line a' b')) := rank_mono hsub
      _ = rank (line a b ∪ line a' b') := rank_flatHull _
      _ ≤ 3 := ((isParallel_lines_iff h3rk hLab hLa'b').mp hab_par).1
  -- Helper: if `c ∈ line a a'` or `c' ∈ line a a'`, then `line c c' = line a a'`.
  have hcase_aa' : c ∈ line a a' ∨ c' ∈ line a a' → line c c' = line a a' := by
    rintro (hc | hc')
    · have h1 : line a c = line a a' :=
        line_eq_of_mem (pair_subset_line a a' (Set.mem_insert _ _)) hc hT1.ne_ac
      have h2 : line a a' = line a' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a a') (isFlat_line a' c')
          ⟨a', pair_subset_line a a' (Set.mem_insert_of_mem _ rfl),
               pair_subset_line a' c' (Set.mem_insert _ _)⟩).mp (h1 ▸ hac_par)
      exact line_eq_of_mem hc (h2 ▸ pair_subset_line a' c' (Set.mem_insert_of_mem _ rfl)) hcc'
    · have h1 : line a' c' = line a a' :=
        line_eq_of_mem (pair_subset_line a a' (Set.mem_insert_of_mem _ rfl)) hc' hT2.ne_ac
      have h2 : line a c = line a a' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line a a')
          ⟨a, pair_subset_line a c (Set.mem_insert _ _),
              pair_subset_line a a' (Set.mem_insert _ _)⟩).mp (h1 ▸ hac_par)
      exact line_eq_of_mem (h2 ▸ pair_subset_line a c (Set.mem_insert_of_mem _ rfl)) hc' hcc'
  -- Helper: if `c ∈ line b b'` or `c' ∈ line b b'`, then `line c c' = line b b'`.
  have hcase_bb' : c ∈ line b b' ∨ c' ∈ line b b' → line c c' = line b b' := by
    rintro (hc | hc')
    · have h1 : line b c = line b b' :=
        line_eq_of_mem (pair_subset_line b b' (Set.mem_insert _ _)) hc hT1.ne_bc
      have h2 : line b b' = line b' c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b b') (isFlat_line b' c')
          ⟨b', pair_subset_line b b' (Set.mem_insert_of_mem _ rfl),
               pair_subset_line b' c' (Set.mem_insert _ _)⟩).mp (h1 ▸ hbc_par)
      exact line_eq_of_mem hc (h2 ▸ pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl)) hcc'
    · have h1 : line b' c' = line b b' :=
        line_eq_of_mem (pair_subset_line b b' (Set.mem_insert_of_mem _ rfl)) hc' hT2.ne_bc
      have h2 : line b c = line b b' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b c) (isFlat_line b b')
          ⟨b, pair_subset_line b c (Set.mem_insert _ _),
              pair_subset_line b b' (Set.mem_insert _ _)⟩).mp (h1 ▸ hbc_par)
      exact line_eq_of_mem (h2 ▸ pair_subset_line b c (Set.mem_insert_of_mem _ rfl)) hc' hcc'
  by_cases h1 : c ∈ line a a' ∨ c' ∈ line a a'
  · rw [hcase_aa' h1]
    exact ⟨isParallel_refl _, hpar_aa'_bb'⟩
  · by_cases h2 : c ∈ line b b' ∨ c' ∈ line b b'
    · rw [hcase_bb' h2]
      exact ⟨hpar_aa'_bb', isParallel_refl _⟩
    · push Not at h1 h2
      obtain ⟨hc_aa', hc'_aa'⟩ := h1
      obtain ⟨hc_bb', hc'_bb'⟩ := h2
      -- Main claim: given our assumptions, `line a a' ∩ line c c' = ∅`.
      have hdisj_ac : ∀ (a₁ b₁ c₁ a₁' b₁' c₁' : X),
          IsTriangle a₁ b₁ c₁ → IsTriangle a₁' b₁' c₁' →
          DisjointTriangles a₁ b₁ c₁ a₁' b₁' c₁' →
          IsParallel (line a₁ b₁) (line a₁' b₁') →
          IsParallel (line b₁ c₁) (line b₁' c₁') →
          IsParallel (line a₁ c₁) (line a₁' c₁') →
          line a₁ a₁' ∩ line b₁ b₁' = ∅ →
          IsParallel (line a₁ a₁') (line b₁ b₁') →
          c₁ ∉ line a₁ a₁' → c₁' ∉ line a₁ a₁' →
          c₁ ∉ line b₁ b₁' → c₁' ∉ line b₁ b₁' →
          line a₁ a₁' ∩ line c₁ c₁' = ∅ := by
        intro a₁ b₁ c₁ a₁' b₁' c₁' hT₁ hT₁' hD₁ hab₁ hbc₁ hac₁ hdisj_ab hpar_ab
          hc₁_a hc₁'_a hc₁_b hc₁'_b
        by_contra hne
        obtain ⟨o, ho_a, ho_c⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have ha₁a₁' : a₁ ≠ a₁' := fun h => by
          subst h; exact Set.eq_empty_iff_forall_notMem.mp hD₁ a₁ ⟨by simp, by simp⟩
        have hb₁b₁' : b₁ ≠ b₁' := fun h => by
          subst h; exact Set.eq_empty_iff_forall_notMem.mp hD₁ b₁ ⟨by simp, by simp⟩
        have hc₁c₁' : c₁ ≠ c₁' := fun h => by
          subst h; exact Set.eq_empty_iff_forall_notMem.mp hD₁ c₁ ⟨by simp, by simp⟩
        have hLa₁ : IsLine (line a₁ a₁') := ⟨a₁, a₁', ha₁a₁', rfl⟩
        have hLb₁ : IsLine (line b₁ b₁') := ⟨b₁, b₁', hb₁b₁', rfl⟩
        have hLbc₁ : IsLine (line b₁ c₁) := ⟨b₁, c₁, hT₁.ne_bc, rfl⟩
        have hLb'c'₁ : IsLine (line b₁' c₁') := ⟨b₁', c₁', hT₁'.ne_bc, rfl⟩
        have hbc_ne : line b₁ c₁ ≠ line b₁' c₁' := by
          intro heq
          have hb'_bc : b₁' ∈ line b₁ c₁ :=
            heq ▸ pair_subset_line b₁' c₁' (Set.mem_insert _ _)
          have hbb'_eq : line b₁ b₁' = line b₁ c₁ :=
            line_eq_of_mem (pair_subset_line b₁ c₁ (Set.mem_insert _ _)) hb'_bc hb₁b₁'
          exact hc₁_b (hbb'_eq ▸ pair_subset_line b₁ c₁ (Set.mem_insert_of_mem _ rfl))
        have hbc_disj : line b₁ c₁ ∩ line b₁' c₁' = ∅ := by
          by_contra hne'
          exact hbc_ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ c₁)
            (isFlat_line b₁' c₁') (Set.nonempty_iff_ne_empty.mpr hne')).mp hbc₁)
        have hP : IsPlane (flatHull (line b₁ c₁ ∪ line b₁' c₁')) := by
          have hP' : IsPlane (flatHull (insert b₁' (line b₁ c₁))) :=
            isPlane_flatHull_insert hLbc₁ (fun h => Set.eq_empty_iff_forall_notMem.mp hbc_disj b₁'
              ⟨h, pair_subset_line b₁' c₁' (Set.mem_insert _ _)⟩)
          have heq : flatHull (line b₁ c₁ ∪ line b₁' c₁') = flatHull (insert b₁' (line b₁ c₁)) := by
            apply le_antisymm
            · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset
                (fun x hx => subset_flatHull _ (Or.inr hx)) ?_)
              have hsub : line b₁' c₁' ⊆ flatHull (insert b₁' (line b₁ c₁)) :=
                hbc₁.2 b₁' (pair_subset_line b₁' c₁' (Set.mem_insert _ _))
              exact hsub
            · exact flatHull_mono (Set.insert_subset
                (Or.inr (pair_subset_line b₁' c₁' (Set.mem_insert _ _))) Set.subset_union_left)
          exact heq ▸ hP'
        set P := flatHull (line b₁ c₁ ∪ line b₁' c₁')
        have hb₁P : b₁ ∈ P :=
          subset_flatHull _ (Or.inl (pair_subset_line b₁ c₁ (Set.mem_insert _ _)))
        have hc₁P : c₁ ∈ P := subset_flatHull _
          (Or.inl (pair_subset_line b₁ c₁ (Set.mem_insert_of_mem _ rfl)))
        have hb₁'P : b₁' ∈ P := subset_flatHull _
          (Or.inr (pair_subset_line b₁' c₁' (Set.mem_insert _ _)))
        have hc₁'P : c₁' ∈ P := subset_flatHull _
          (Or.inr (pair_subset_line b₁' c₁' (Set.mem_insert_of_mem _ rfl)))
        have hoP : o ∈ P := hP.1 c₁ hc₁P c₁' hc₁'P ho_c
        have hLb₁P : line b₁ b₁' ⊆ P := hP.1 b₁ hb₁P b₁' hb₁'P
        have hLa₁P : line a₁ a₁' ⊆ P := by
          calc line a₁ a₁' ⊆ flatHull (insert o (line b₁ b₁')) := hpar_ab.1 o ho_a
            _ ⊆ P := flatHull_minimal hP.1 (Set.insert_subset hoP hLb₁P)
        have ha₁P : a₁ ∈ P := hLa₁P (pair_subset_line a₁ a₁' (Set.mem_insert _ _))
        have ha₁'P : a₁' ∈ P := hLa₁P (pair_subset_line a₁ a₁' (Set.mem_insert_of_mem _ rfl))
        -- Use para-Playfair in `P` to get `L ∈ parallelLines P (line a₁ a₁') c₁`.
        obtain ⟨L, hL_par, _⟩ := hPP P (line a₁ a₁') (line b₁ b₁') hP hLa₁ hLb₁ hLa₁P hLb₁P
          (Set.disjoint_iff_inter_eq_empty.mpr hdisj_ab) c₁ ⟨hc₁P, hc₁_a⟩
        have hLL : IsLine L := hL_par.1
        have hc₁L : c₁ ∈ L := hL_par.2.1
        have hLP : L ⊆ P := fun x hx => (hL_par.2.2 hx).1
        have hL_disj_a : L ∩ line a₁ a₁' = ∅ := parallelLines.inter_eq_empty hL_par
        have hLa'c'₁ : IsLine (line a₁' c₁') := ⟨a₁', c₁', hT₁'.ne_ac, rfl⟩
        -- Apply Proclus' postulate (Prop 3.6.11) to `line a₁' c₁'` meeting `line a₁ a₁'` at `a₁'`.
        have hinter_a' : ∃! x, x ∈ line a₁' c₁' ∩ line a₁ a₁' := by
          refine ⟨a₁', ⟨pair_subset_line a₁' c₁' (Set.mem_insert _ _),
            pair_subset_line a₁ a₁' (Set.mem_insert_of_mem _ rfl)⟩, ?_⟩
          intro x ⟨hx1, hx2⟩
          by_contra hxa'
          have heq : line a₁' c₁' = line a₁ a₁' := by
            rw [← line_eq_of_mem (pair_subset_line a₁' c₁' (Set.mem_insert _ _)) hx1
              (Ne.symm hxa'),
              line_eq_of_mem (pair_subset_line a₁ a₁' (Set.mem_insert_of_mem _ rfl)) hx2
                (Ne.symm hxa')]
          exact hc₁'_a (heq ▸ pair_subset_line a₁' c₁' (Set.mem_insert_of_mem _ rfl))
        obtain ⟨c'', ⟨hc''_a'c', hc''_L⟩, _⟩ := proclus_postulate hProcl hP hLa₁ hLL hLa'c'₁
          hLa₁P hLP (hP.1 a₁' ha₁'P c₁' hc₁'P)
          (Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_comm L _ ▸ hL_disj_a)) hinter_a'
        have hcc''_ne : c₁ ≠ c'' := by
          intro h
          subst h
          have heq : line a₁ c₁ = line a₁' c₁' :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁ c₁) (isFlat_line a₁' c₁')
              ⟨c₁, pair_subset_line a₁ c₁ (Set.mem_insert_of_mem _ rfl), hc''_a'c'⟩).mp hac₁
          have ha'_ac : a₁' ∈ line a₁ c₁ :=
            heq ▸ pair_subset_line a₁' c₁' (Set.mem_insert _ _)
          have haa'_ac : line a₁ a₁' = line a₁ c₁ :=
            line_eq_of_mem (pair_subset_line a₁ c₁ (Set.mem_insert _ _)) ha'_ac ha₁a₁'
          exact hc₁_a (haa'_ac ▸ pair_subset_line a₁ c₁ (Set.mem_insert_of_mem _ rfl))
        have hL_eq : L = line c₁ c'' := (hLL.line_eq hc₁L hc''_L hcc''_ne).symm
        have hpar_La : IsParallel L (line a₁ a₁') :=
          (isParallel_lines_iff h3rk hLL hLa₁).mpr
            ⟨(rank_mono (Set.union_subset hLP hLa₁P)).trans hP.2.le, Or.inr hL_disj_a⟩
        have hpar_Lb : IsParallel L (line b₁ b₁') :=
          isParallel_trans_lines_of_isProclus hProcl hLL hLa₁ hLb₁ hpar_La hpar_ab
            ((rank_mono (Set.union_subset hLP hLb₁P)).trans hP.2.le)
        have hL_ne_a : L ≠ line a₁ a₁' := fun h => hc₁_a (h ▸ hc₁L)
        have hL_ne_b : L ≠ line b₁ b₁' := fun h => hc₁_b (h ▸ hc₁L)
        have ha_ne_b : line a₁ a₁' ≠ line b₁ b₁' := fun h =>
          Set.eq_empty_iff_forall_notMem.mp hdisj_ab a₁
            ⟨pair_subset_line a₁ a₁' (Set.mem_insert _ _),
             h ▸ pair_subset_line a₁ a₁' (Set.mem_insert _ _)⟩
        have ha'c''_ne : a₁' ≠ c'' := fun h => by
          subst h
          exact Set.eq_empty_iff_forall_notMem.mp hL_disj_a a₁'
            ⟨hc''_L, pair_subset_line a₁ a₁' (Set.mem_insert_of_mem _ rfl)⟩
        have ha'c''_eq : line a₁' c'' = line a₁' c₁' :=
          line_eq_of_mem (pair_subset_line a₁' c₁' (Set.mem_insert _ _)) hc''_a'c' ha'c''_ne
        -- Apply Proposition 11.1.2 to the three parallel lines `line a₁ a₁'`, `line b₁ b₁'`, `L`.
        have hbc''_par : IsParallel (line b₁ c₁) (line b₁' c'') :=
          (isThalesian_iff_parallel_of_isKRanked_three h3rk).mp hTh P
            (line b₁ b₁') (line a₁ a₁') L hP hLb₁ hLa₁ hLL hLb₁P hLa₁P hLP
            ha_ne_b.symm hL_ne_b.symm hL_ne_a.symm
            (isParallel_symm hpar_ab) (isParallel_symm hpar_Lb) (isParallel_symm hpar_La)
            b₁ (pair_subset_line b₁ b₁' (Set.mem_insert _ _))
            b₁' (pair_subset_line b₁ b₁' (Set.mem_insert_of_mem _ rfl))
            a₁ (pair_subset_line a₁ a₁' (Set.mem_insert _ _))
            a₁' (pair_subset_line a₁ a₁' (Set.mem_insert_of_mem _ rfl))
            c₁ hc₁L c'' hc''_L
            (by rw [line_comm b₁ a₁, line_comm b₁' a₁']; exact hab₁)
            (ha'c''_eq.symm ▸ hac₁)
        have hb'c''_ne : b₁' ≠ c'' := fun h => by
          subst h
          have : line b₁ b₁' = L :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁ b₁') (isFlat_of_isLine hLL)
              ⟨b₁', pair_subset_line b₁ b₁' (Set.mem_insert_of_mem _ rfl), hc''_L⟩).mp
              (isParallel_symm hpar_Lb)
          exact hL_ne_b this.symm
        have hLb'c'' : IsLine (line b₁' c'') := ⟨b₁', c'', hb'c''_ne, rfl⟩
        have hb'c''_par_b'c' : IsParallel (line b₁' c'') (line b₁' c₁') :=
          isParallel_trans_lines_of_isProclus hProcl hLb'c'' hLbc₁ hLb'c'₁
            (isParallel_symm hbc''_par) hbc₁
            ((rank_mono (Set.union_subset (hP.1 b₁' hb₁'P c'' (hLP hc''_L))
              (hP.1 b₁' hb₁'P c₁' hc₁'P))).trans hP.2.le)
        have hb'c''_eq : line b₁' c'' = line b₁' c₁' :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line b₁' c'') (isFlat_line b₁' c₁')
            ⟨b₁', pair_subset_line b₁' c'' (Set.mem_insert _ _),
                  pair_subset_line b₁' c₁' (Set.mem_insert _ _)⟩).mp hb'c''_par_b'c'
        have hc''_eq_c' : c'' = c₁' := by
          by_contra hne'
          have h1 : line a₁' c₁' = line b₁' c₁' := by
            rw [← line_eq_of_mem hc''_a'c'
                (pair_subset_line a₁' c₁' (Set.mem_insert_of_mem _ rfl)) hne',
              line_eq_of_mem (hb'c''_eq ▸ pair_subset_line b₁' c'' (Set.mem_insert_of_mem _ rfl))
                (pair_subset_line b₁' c₁' (Set.mem_insert_of_mem _ rfl)) hne']
          exact hT₁'.not_mem_line_bc (h1 ▸ pair_subset_line a₁' c₁' (Set.mem_insert _ _))
        subst hc''_eq_c'
        exact Set.eq_empty_iff_forall_notMem.mp hL_disj_a o ⟨hL_eq ▸ ho_c, ho_a⟩
      have hdisj_aa'_cc' : line a a' ∩ line c c' = ∅ :=
        hdisj_ac a b c a' b' c' hT1 hT2 hdisj hab_par hbc_par hac_par haabb hpar_aa'_bb'
          hc_aa' hc'_aa' hc_bb' hc'_bb'
      have hT1_swap : IsTriangle b a c := by
        unfold IsTriangle at hT1 ⊢
        have : ({b, a, c} : Set X) = {a, b, c} := by ext x; simp [or_left_comm]
        rw [this]; exact hT1
      have hT2_swap : IsTriangle b' a' c' := by
        unfold IsTriangle at hT2 ⊢
        have : ({b', a', c'} : Set X) = {a', b', c'} := by ext x; simp [or_left_comm]
        rw [this]; exact hT2
      have hD_swap : DisjointTriangles b a c b' a' c' := by
        unfold DisjointTriangles at hdisj ⊢
        have h1 : ({b, a, c} : Set X) = {a, b, c} := by ext x; simp [or_left_comm]
        have h2 : ({b', a', c'} : Set X) = {a', b', c'} := by ext x; simp [or_left_comm]
        rw [h1, h2]; exact hdisj
      have hdisj_bb'_cc' : line b b' ∩ line c c' = ∅ :=
        hdisj_ac b a c b' a' c' hT1_swap hT2_swap hD_swap
          (by rw [line_comm b a, line_comm b' a']; exact hab_par)
          hac_par hbc_par (Set.inter_comm _ _ ▸ haabb) (isParallel_symm hpar_aa'_bb')
          hc_bb' hc'_bb' hc_aa' hc'_aa'
      constructor
      · refine (isParallel_lines_iff h3rk hLaa' hLcc').mpr ⟨?_, Or.inr hdisj_aa'_cc'⟩
        have hsub : line a a' ∪ line c c' ⊆ flatHull (line a c ∪ line a' c') := Set.union_subset
          (isFlat_flatHull _ a
            (subset_flatHull _ (Or.inl (pair_subset_line a c (Set.mem_insert _ _))))
            a' (subset_flatHull _ (Or.inr (pair_subset_line a' c' (Set.mem_insert _ _)))))
          (isFlat_flatHull _ c
            (subset_flatHull _ (Or.inl (pair_subset_line a c (Set.mem_insert_of_mem _ rfl))))
            c' (subset_flatHull _
              (Or.inr (pair_subset_line a' c' (Set.mem_insert_of_mem _ rfl)))))
        calc rank (line a a' ∪ line c c') ≤ rank (flatHull (line a c ∪ line a' c')) :=
              rank_mono hsub
          _ = rank (line a c ∪ line a' c') := rank_flatHull _
          _ ≤ 3 := ((isParallel_lines_iff h3rk hLac hLa'c').mp hac_par).1
      · refine isParallel_symm ((isParallel_lines_iff h3rk hLbb' hLcc').mpr
          ⟨?_, Or.inr hdisj_bb'_cc'⟩)
        have hsub : line b b' ∪ line c c' ⊆ flatHull (line b c ∪ line b' c') := Set.union_subset
          (isFlat_flatHull _ b
            (subset_flatHull _ (Or.inl (pair_subset_line b c (Set.mem_insert _ _))))
            b' (subset_flatHull _ (Or.inr (pair_subset_line b' c' (Set.mem_insert _ _)))))
          (isFlat_flatHull _ c
            (subset_flatHull _ (Or.inl (pair_subset_line b c (Set.mem_insert_of_mem _ rfl))))
            c' (subset_flatHull _
              (Or.inr (pair_subset_line b' c' (Set.mem_insert_of_mem _ rfl)))))
        calc rank (line b b' ∪ line c c') ≤ rank (flatHull (line b c ∪ line b' c')) :=
              rank_mono hsub
          _ = rank (line b c ∪ line b' c') := rank_flatHull _
          _ ≤ 3 := ((isParallel_lines_iff h3rk hLbc hLb'c').mp hbc_par).1

end Liner
