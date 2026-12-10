import LeanGeom.Liner.Parallelity.Parallelograms

/-!
# Boolean Parallelograms and Boolean Liners (§6.8)

Formalization of Chapter 6, Section 6.8 (Boolean parallelograms and Boolean liners):
- Definition 6.8.1 (`IsBooleanParallelogram`)
- Proposition 6.8.2 (`exists_unique_nonBoolean_parallelogram_of_isSteiner`)
- Corollary 6.8.3 (`exists_parallelogram_of_isLong_three_isKRanked_three_isAffine`)
- Corollary 6.8.4 (`isPlayfair_iff_no_booleanParallelogram_of_isSteiner`)
- Proposition 6.8.5 (`exists_booleanParallelogram_of_mk_plane_gt`,
  `exists_parallelogram_of_mk_plane_ge_sq`)
- Corollary 6.8.6 (`exists_booleanParallelogram_of_isSteiner_plane`)
- Definition 6.8.7 (`IsBoolean`)
- Theorem 6.8.8 (`isBoolean_iff_forall_parallelogram_boolean`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 6.8.1.** A parallelogram `a b c d` in a liner is *Boolean* if its diagonals
`line a c` and `line b d` are parallel. -/
def IsBooleanParallelogram (a b c d : X) : Prop :=
  IsParallelogram a b c d ∧ IsParallel (line a c) (line b d)

/-- **Proposition 6.8.2.** For any triangle `a b c` in a 3-ranked Steiner affine liner,
there exists a unique point `d` such that `a b c d` is a non-Boolean parallelogram. -/
theorem exists_unique_nonBoolean_parallelogram_of_isSteiner
    (hS : IsSteiner X) (hAff : IsAffine X) (h3rk : IsKRanked X 3)
    {a b c : X} (ht : IsTriangle a b c) :
    ∃! d : X, IsParallelogram a b c d ∧ ¬ IsBooleanParallelogram a b c d := by
  set o := midpoint hS a c
  set d := midpoint hS o b
  have hac : a ≠ c := ht.ne_ac
  have hoa : o ≠ a := midpoint_ne_left hS hac
  have hoc : o ≠ c := midpoint_ne_right hS hac
  have ho_ac : o ∈ line a c := midpoint_mem_line hS a c
  have hob : o ≠ b := fun h => ht.not_mem_line_ac (h ▸ ho_ac)
  have hd_ob : d ∈ line o b := midpoint_mem_line hS o b
  have hdo : d ≠ o := midpoint_ne_left hS hob
  have hdb : d ≠ b := midpoint_ne_right hS hob
  have hab_cd : line a b ∩ line c d = ∅ := by
    have hc_ao : c ∈ line a o := mem_line_right_of_mem ho_ac hoa.symm
    have hc_not_ba : c ∉ line b a := by rw [line_comm]; exact ht.not_mem_line_ab
    obtain ⟨x, hx_bo, hx_iff⟩ := hAff b a o c ⟨hc_ao, hc_not_ba⟩
    have hx_disj : line x c ∩ line b a = ∅ := (hx_iff x hx_bo).mp rfl
    rw [line_comm b o, line_eq_triple_midpoint hS o b] at hx_bo
    rcases hx_bo with rfl | rfl | rfl
    · exfalso
      have ha_oc : a ∈ line o c := mem_line_left_of_mem' ho_ac hoc
      exact Set.notMem_empty a
        (hx_disj ▸ ⟨ha_oc, (pair_subset_line b a) (by simp)⟩)
    · exfalso
      exact Set.notMem_empty x
        (hx_disj ▸ ⟨(pair_subset_line x c) (by simp), (pair_subset_line x a) (by simp)⟩)
    · rw [line_comm d c, line_comm b a, Set.inter_comm] at hx_disj
      exact hx_disj
  have hbc_ad : line b c ∩ line a d = ∅ := by
    have ha_co : a ∈ line c o := mem_line_left_of_mem ho_ac hoc.symm
    have ha_not_bc : a ∉ line b c := ht.not_mem_line_bc
    obtain ⟨x, hx_bo, hx_iff⟩ := hAff b c o a ⟨ha_co, ha_not_bc⟩
    have hx_disj : line x a ∩ line b c = ∅ := (hx_iff x hx_bo).mp rfl
    rw [line_comm b o, line_eq_triple_midpoint hS o b] at hx_bo
    rcases hx_bo with rfl | rfl | rfl
    · exfalso
      have hc_oa : c ∈ line o a := by
        rw [line_comm o a]; exact mem_line_right_of_mem ho_ac hoa.symm
      exact Set.notMem_empty c
        (hx_disj ▸ ⟨hc_oa, (pair_subset_line b c) (by simp)⟩)
    · exfalso
      exact Set.notMem_empty x
        (hx_disj ▸ ⟨(pair_subset_line x a) (by simp), (pair_subset_line x c) (by simp)⟩)
    · rw [line_comm d a, Set.inter_comm] at hx_disj
      exact hx_disj
  have hrk : rank ({a, b, c, d} : Set X) ≤ 3 := by
    have hsub : ({a, b, c, d} : Set X) ⊆ flatHull {a, b, c} := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · have ho_in : o ∈ flatHull {a, b, c} :=
          isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) ho_ac
        exact isFlat_flatHull _ o ho_in b (subset_flatHull _ (by simp)) hd_ob
    exact (rank_mono hsub).trans ((rank_flatHull _).le.trans
      ((rank_le_mk _).trans (mk_triple_le_three a b c)))
  have hpar : IsParallelogram a b c d :=
    (isParallelogram_iff_of_isKRanked_three h3rk a b c d).mpr ⟨hab_cd, hbc_ad, hrk⟩
  have hnotB : ¬ IsBooleanParallelogram a b c d := by
    rintro ⟨_, hdiag⟩
    have ho_bd : o ∈ line b d := mem_line_left_of_mem hd_ob hdb.symm
    have heq : line a c = line b d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line b d)
        ⟨o, ho_ac, ho_bd⟩).mp hdiag
    exact ht.not_mem_line_ac (heq.symm ▸ (pair_subset_line b d) (by simp))
  refine ⟨d, ⟨hpar, hnotB⟩, fun δ ⟨hparδ, hnotBδ⟩ => ?_⟩
  have hbδ : b ≠ δ := hparδ.isTriangle_bcd.ne_ac
  have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
  have hLbδ : IsLine (line b δ) := ⟨b, δ, hbδ, rfl⟩
  have hdiag_rk : rank (line a c ∪ line b δ) ≤ 3 := by
    have hsub : line a c ∪ line b δ ⊆ flatHull {a, b, c, δ} := by
      rintro x (hx | hx)
      · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
          (flatHull_pair a c ▸ hx)
      · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
          (flatHull_pair b δ ▸ hx)
    exact (rank_mono hsub).trans ((rank_flatHull _).le.trans hparδ.rank_le_three)
  have hinter : (line a c ∩ line b δ).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hnotBδ ⟨hparδ, (isParallel_lines_iff h3rk hLac hLbδ).mpr ⟨hdiag_rk, Or.inr hemp⟩⟩
  obtain ⟨p, hp_ac, hp_bδ⟩ := hinter
  rw [line_eq_triple_midpoint hS a c] at hp_ac
  have hp_eq_o : p = o := by
    rcases hp_ac with rfl | rfl | rfl
    · exfalso
      have hδ_ab : δ ∈ line p b := by
        rw [line_comm p b]; exact mem_line_right_of_mem hp_bδ ht.ne_ab.symm
      exact Set.notMem_empty δ (hparδ.inter_ab_cd ▸ ⟨hδ_ab, (pair_subset_line c δ) (by simp)⟩)
    · exfalso
      have hδ_bc : δ ∈ line b p := mem_line_right_of_mem hp_bδ ht.ne_bc
      exact Set.notMem_empty δ (hparδ.inter_bc_ad ▸ ⟨hδ_bc, (pair_subset_line a δ) (by simp)⟩)
    · rfl
  subst hp_eq_o
  have hδ_ob : δ ∈ line o b := by
    rw [line_comm o b]; exact mem_line_right_of_mem hp_bδ hob.symm
  rw [line_eq_triple_midpoint hS o b] at hδ_ob
  rcases hδ_ob with rfl | rfl | rfl
  · exfalso
    have ha_co : a ∈ line c o := mem_line_left_of_mem ho_ac hoc.symm
    exact Set.notMem_empty a (hparδ.inter_ab_cd ▸ ⟨(pair_subset_line a b) (by simp), ha_co⟩)
  · exact absurd rfl hbδ
  · rfl

/-- **Corollary 6.8.3.** For every triangle `a b c` in a 3-long 3-ranked affine liner,
there exists a point `d` such that `a b c d` is a parallelogram. -/
theorem exists_parallelogram_of_isLong_three_isKRanked_three_isAffine
    (h3long : IsLong X 3) (h3rk : IsKRanked X 3) (hAff : IsAffine X)
    {a b c : X} (ht : IsTriangle a b c) :
    ∃ d : X, IsParallelogram a b c d := by
  obtain ⟨μ, h2⟩ := isKBalanced_two_of_isAffine hAff
  have h3le : 3 ≤ μ := by
    have hLab : IsLine (line a b) := ⟨a, b, ht.ne_ab, rfl⟩
    exact (h3long _ hLab).trans (h2.mk_line hLab).le
  by_cases h4 : 4 ≤ μ
  · have h4long : IsLong X 4 := fun S hS => h4.trans (h2.mk_line hS).symm.le
    have hPlay : IsPlayfair X := (isPlayfair_and_isRegular_of_isLong_four_isAffine h4long hAff).1
    obtain ⟨d, hd, _⟩ := (isPlayfair_iff_unique_parallelogram.mp hPlay).2.2 a b c ht
    exact ⟨d, hd⟩
  · rw [not_le] at h4
    have hμ3 : μ = 3 := cardinal_eq_nat_of_le_of_lt (n := 3) h3le (by norm_num; exact h4)
    have hS : IsSteiner X := by rwa [hμ3] at h2
    obtain ⟨d, ⟨hd, _⟩, _⟩ := exists_unique_nonBoolean_parallelogram_of_isSteiner hS hAff h3rk ht
    exact ⟨d, hd⟩

/-- **Corollary 6.8.4.** A Steiner liner is Playfair if and only if it is affine, 3-ranked,
and contains no Boolean parallelograms. -/
theorem isPlayfair_iff_no_booleanParallelogram_of_isSteiner (hS : IsSteiner X) :
    IsPlayfair X ↔
      IsAffine X ∧ IsKRanked X 3 ∧ ∀ a b c d : X, ¬ IsBooleanParallelogram a b c d := by
  rw [isPlayfair_iff_unique_parallelogram]
  constructor
  · rintro ⟨hAff, h3rk, huniq⟩
    refine ⟨hAff, h3rk, fun a b c d hB => ?_⟩
    have ht : IsTriangle a b c := hB.1.isTriangle_abc
    obtain ⟨δ, ⟨hparδ, hnotBδ⟩, _⟩ :=
      exists_unique_nonBoolean_parallelogram_of_isSteiner hS hAff h3rk ht
    obtain ⟨p, _, hp_uniq⟩ := huniq a b c ht
    have hdeq : d = δ := (hp_uniq d hB.1).trans (hp_uniq δ hparδ).symm
    exact hnotBδ (hdeq ▸ hB)
  · rintro ⟨hAff, h3rk, hnoB⟩
    refine ⟨hAff, h3rk, fun a b c ht => ?_⟩
    obtain ⟨d, ⟨hd, _⟩, hd_uniq⟩ :=
      exists_unique_nonBoolean_parallelogram_of_isSteiner hS hAff h3rk ht
    exact ⟨d, hd, fun d' hd' => hd_uniq d' ⟨hd', hnoB a b c d'⟩⟩

/-- **Proposition 6.8.5 (Boolean case).** If a 2-balanced (with finite line size `m₂`),
3-balanced, 3-ranked liner has `3 + 3 * (m₂ - 2) + 3 * (m₂ - 2)^2 < μ₃`, then every
triangle `a b c` can be completed to a Boolean parallelogram `a b c d`. -/
theorem exists_booleanParallelogram_of_mk_plane_gt {m₂ : ℕ} {μ₃ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 μ₃) (h3rk : IsKRanked X 3)
    (hgt : ((3 + 3 * (m₂ - 2) + 3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) < μ₃)
    {a b c : X} (ht : IsTriangle a b c) :
    ∃ d : X, IsBooleanParallelogram a b c d := by
  set P : Set X := flatHull {a, b, c}
  have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ht⟩
  have hPcard : #P = μ₃ := h3 P hP.1 hP.2
  have hline_card : ∀ u v : X, u ≠ v → #(line u v) = m₂ := fun u v huv =>
    h2.mk_line ⟨u, v, huv, rfl⟩
  have hline_fin : ∀ u v : X, (line u v).Finite := fun u v => by
    by_cases huv : u = v
    · subst huv; rw [line_self]; exact Set.finite_singleton u
    · exact Cardinal.lt_aleph0_iff_set_finite.mp
        (by rw [hline_card u v huv]; exact Cardinal.natCast_lt_aleph0)
  have hdiff_card : ∀ u v : X, u ≠ v → #((line u v \ {u, v} : Set X)) =
    ((m₂ - 2 : ℕ) : Cardinal.{u}) := by
    intro u v huv
    have hfin := hline_fin u v
    have hfin_sub : (line u v \ ({u, v} : Set X)).Finite := hfin.sdiff
    have hpair_sub : ({u, v} : Set X) ⊆ line u v := pair_subset_line u v
    have hfin_pair : ({u, v} : Set X).Finite := Set.toFinite _
    have hdisj : Disjoint (line u v \ ({u, v} : Set X)) ({u, v} : Set X) := disjoint_sdiff_self_left
    have hunion : (line u v \ ({u, v} : Set X)) ∪ {u, v} = line u v :=
      Set.sdiff_union_of_subset hpair_sub
    have hsum : #((line u v \ {u, v} : Set X)) + #({u, v} : Set X) = #(line u v) :=
      (Cardinal.mk_union_of_disjoint hdisj).symm.trans (by rw [hunion])
    rw [mk_pair_eq_two huv, hline_card u v huv] at hsum
    have h2le : 2 ≤ m₂ := by
      have : (2 : Cardinal.{u}) ≤ m₂ := by
        rw [← hline_card u v huv]; exact IsLine.two_le_mk ⟨u, v, huv, rfl⟩
      exact_mod_cast this
    have hsum' : #((line u v \ {u, v} : Set X)) + (2 : Cardinal.{u}) =
        ((m₂ - 2 : ℕ) : Cardinal.{u}) + 2 := by
      rw [hsum]; norm_cast; omega
    exact cardinal_add_right_cancel hsum' (by simp)
  have hbiUnion_le : ∀ (u v w : X), IsTriangle u v w →
      #(⋃ x ∈ line u w \ ({u, w} : Set X), line v x \ ({v, x} : Set X)) ≤
        (((m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) := by
    intro u v w htri
    calc #(⋃ x ∈ line u w \ ({u, w} : Set X), line v x \ ({v, x} : Set X))
        ≤ Cardinal.sum (fun x : ↑(line u w \ ({u, w} : Set X)) =>
            #((line v x.1 \ {v, x.1} : Set X))) := by
          rw [Set.biUnion_eq_iUnion]
          exact Cardinal.mk_iUnion_le_sum_mk
      _ ≤ #((line u w \ {u, w} : Set X)) * ((m₂ - 2 : ℕ) : Cardinal.{u}) := by
          have hle : ∀ x : ↑(line u w \ ({u, w} : Set X)),
              #((line v x.1 \ {v, x.1} : Set X)) ≤ ((m₂ - 2 : ℕ) : Cardinal.{u}) := by
            intro ⟨x, hx⟩
            have hvx : v ≠ x := fun h => htri.not_mem_line_ac (h ▸ hx.1)
            exact (hdiff_card v x hvx).le
          calc Cardinal.sum (fun x : ↑(line u w \ ({u, w} : Set X)) =>
                  #((line v x.1 \ {v, x.1} : Set X)))
              ≤ Cardinal.sum (fun _ : ↑(line u w \ ({u, w} : Set X)) =>
                  ((m₂ - 2 : ℕ) : Cardinal.{u})) := Cardinal.sum_le_sum _ _ hle
            _ = #((line u w \ {u, w} : Set X)) * ((m₂ - 2 : ℕ) : Cardinal.{u}) := by
                  simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ = (((m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) := by
          rw [hdiff_card u w htri.ne_ac]; norm_cast; ring
  set S₀ : Set X := {a, b, c}
  set S₁ : Set X := (line a b \ {a, b}) ∪ (line b c \ {b, c}) ∪ (line a c \ {a, c})
  set S₂ : Set X :=
    (⋃ x ∈ line a c \ ({a, c} : Set X), line b x \ ({b, x} : Set X)) ∪
    (⋃ y ∈ line a b \ ({a, b} : Set X), line c y \ ({c, y} : Set X)) ∪
    (⋃ z ∈ line b c \ ({b, c} : Set X), line a z \ ({a, z} : Set X))
  set D : Set X := S₀ ∪ S₁ ∪ S₂
  have hS₀ : #S₀ ≤ 3 := mk_triple_le_three a b c
  have hS₁ : #S₁ ≤ ((3 * (m₂ - 2) : ℕ) : Cardinal.{u}) := by
    calc #S₁ ≤ #((line a b \ {a, b} : Set X)) + #((line b c \ {b, c} : Set X))
        + #((line a c \ {a, c} : Set X)) :=
          (Cardinal.mk_union_le _ _).trans (add_le_add (Cardinal.mk_union_le _ _) le_rfl)
      _ = ((m₂ - 2 : ℕ) : Cardinal.{u}) + ((m₂ - 2 : ℕ) : Cardinal.{u}) +
            ((m₂ - 2 : ℕ) : Cardinal.{u}) := by
          rw [hdiff_card a b ht.ne_ab, hdiff_card b c ht.ne_bc, hdiff_card a c ht.ne_ac]
      _ = ((3 * (m₂ - 2) : ℕ) : Cardinal.{u}) := by norm_cast; ring
  have ht_acb : IsTriangle a c b := by
    unfold IsTriangle at ht ⊢
    have : ({a, c, b} : Set X) = {a, b, c} := by ext x; simp [or_comm]
    rwa [this]
  have ht_bac : IsTriangle b a c := by
    unfold IsTriangle at ht ⊢
    have : ({b, a, c} : Set X) = {a, b, c} := by ext x; simp [or_left_comm]
    rwa [this]
  have hS₂ : #S₂ ≤ ((3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) := by
    calc #S₂ ≤ (((m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) + (((m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) +
            (((m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) := by
          refine (Cardinal.mk_union_le _ _).trans ?_
          refine add_le_add ?_ (hbiUnion_le b a c ht_bac)
          exact (Cardinal.mk_union_le _ _).trans
            (add_le_add (hbiUnion_le a b c ht) (hbiUnion_le a c b ht_acb))
      _ = ((3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) := by norm_cast; ring
  have hD_lt : #D < #P := by
    calc #D ≤ #S₀ + #S₁ + #S₂ :=
          (Cardinal.mk_union_le _ _).trans (add_le_add (Cardinal.mk_union_le _ _) le_rfl)
      _ ≤ 3 + ((3 * (m₂ - 2) : ℕ) : Cardinal.{u}) + ((3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) :=
          add_le_add (add_le_add hS₀ hS₁) hS₂
      _ = ((3 + 3 * (m₂ - 2) + 3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) := by norm_cast
      _ < μ₃ := hgt
      _ = #P := hPcard.symm
  have hex : ∃ d ∈ P, d ∉ D := by
    by_contra hall
    push Not at hall
    exact not_le.mpr hD_lt (Cardinal.mk_le_mk_of_subset hall)
  obtain ⟨d, hdP, hdD⟩ := hex
  have hd_not_S₀ : d ∉ S₀ := fun h => hdD (Or.inl (Or.inl h))
  have hda : d ≠ a := fun h => hd_not_S₀ (by simp [S₀, h])
  have hdb : d ≠ b := fun h => hd_not_S₀ (by simp [S₀, h])
  have hdc : d ≠ c := fun h => hd_not_S₀ (by simp [S₀, h])
  have hd_not_ab : d ∉ line a b :=
    fun h => hdD (Or.inl (Or.inr (Or.inl (Or.inl ⟨h, by simp [hda, hdb]⟩))))
  have hd_not_bc : d ∉ line b c :=
    fun h => hdD (Or.inl (Or.inr (Or.inl (Or.inr ⟨h, by simp [hdb, hdc]⟩))))
  have hd_not_ac : d ∉ line a c :=
    fun h => hdD (Or.inl (Or.inr (Or.inr ⟨h, by simp [hda, hdc]⟩)))
  have hab_cd : line a b ∩ line c d = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy_ab hy_cd
    by_cases hya : y = a
    · subst hya; exact hd_not_ac (line_comm c y ▸ mem_line_right_of_mem hy_cd ht.ne_ac.symm)
    · by_cases hyb : y = b
      · subst hyb; exact hd_not_bc (line_comm c y ▸ mem_line_right_of_mem hy_cd ht.ne_bc.symm)
      · have hd_cy : d ∈ line c y :=
        mem_line_right_of_mem hy_cd (fun h => ht.not_mem_line_ab (h ▸ hy_ab))
        have hdy : d ≠ y := fun h => hd_not_ab (h ▸ hy_ab)
        exact hdD (Or.inr (Or.inl (Or.inr (Set.mem_biUnion ⟨hy_ab, by simp [hya, hyb]⟩
          ⟨hd_cy, by simp [hdc, hdy]⟩))))
  have hbc_ad : line b c ∩ line a d = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hz_bc hz_ad
    by_cases hzb : z = b
    · subst hzb; exact hd_not_ab (mem_line_right_of_mem hz_ad ht.ne_ab)
    · by_cases hzc : z = c
      · subst hzc; exact hd_not_ac (mem_line_right_of_mem hz_ad ht.ne_ac)
      · have hd_az : d ∈ line a z :=
        mem_line_right_of_mem hz_ad (fun h => ht.not_mem_line_bc (h ▸ hz_bc))
        have hdz : d ≠ z := fun h => hd_not_bc (h ▸ hz_bc)
        exact hdD (Or.inr (Or.inr (Set.mem_biUnion ⟨hz_bc, by simp [hzb, hzc]⟩
          ⟨hd_az, by simp [hda, hdz]⟩)))
  have hac_bd : line a c ∩ line b d = ∅ := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hx_ac hx_bd
    by_cases hxa : x = a
    · subst hxa; exact hd_not_ab
        (by rw [line_comm]; exact mem_line_right_of_mem hx_bd ht.ne_ab.symm)
    · by_cases hxc : x = c
      · subst hxc; exact hd_not_bc (mem_line_right_of_mem hx_bd ht.ne_bc)
      · have hd_bx : d ∈ line b x :=
        mem_line_right_of_mem hx_bd (fun h => ht.not_mem_line_ac (h ▸ hx_ac))
        have hdx : d ≠ x := fun h => hd_not_ac (h ▸ hx_ac)
        exact hdD (Or.inr (Or.inl (Or.inl (Set.mem_biUnion ⟨hx_ac, by simp [hxa, hxc]⟩
          ⟨hd_bx, by simp [hdb, hdx]⟩))))
  have hrk : rank ({a, b, c, d} : Set X) ≤ 3 := by
    have hsub : ({a, b, c, d} : Set X) ⊆ P := by
      rintro p (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · exact subset_flatHull _ (by simp)
      · exact hdP
    exact (rank_mono hsub).trans hP.2.le
  have hpar : IsParallelogram a b c d :=
    (isParallelogram_iff_of_isKRanked_three h3rk a b c d).mpr ⟨hab_cd, hbc_ad, hrk⟩
  have hdiag_rk : rank (line a c ∪ line b d) ≤ 3 := by
    have hsub : line a c ∪ line b d ⊆ P := by
      rintro p (hp | hp)
      · exact isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) hp
      · exact isFlat_flatHull _ b (subset_flatHull _ (by simp)) d hdP hp
    exact (rank_mono hsub).trans hP.2.le
  exact ⟨d, hpar, (isParallel_lines_iff h3rk ⟨a, c, ht.ne_ac, rfl⟩ ⟨b, d, hdb.symm, rfl⟩).mpr
    ⟨hdiag_rk, Or.inr hac_bd⟩⟩

/-- **Proposition 6.8.5 (general parallelogram case).** If a 2-balanced (with finite line
size `m₂`), 3-balanced, 3-ranked liner has `m₂ ^ 2 ≤ μ₃`, then every triangle `a b c` can
be completed to a parallelogram `a b c d`. -/
theorem exists_parallelogram_of_mk_plane_ge_sq {m₂ : ℕ} {μ₃ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 μ₃) (h3rk : IsKRanked X 3)
    (hge : ((m₂ ^ 2 : ℕ) : Cardinal.{u}) ≤ μ₃)
    {a b c : X} (ht : IsTriangle a b c) :
    ∃ d : X, IsParallelogram a b c d := by
  by_cases hgt : ((3 + 3 * (m₂ - 2) + 3 * (m₂ - 2) ^ 2 : ℕ) : Cardinal.{u}) < μ₃
  · obtain ⟨d, hd, _⟩ := exists_booleanParallelogram_of_mk_plane_gt h2 h3 h3rk hgt ht
    exact ⟨d, hd⟩
  · rw [not_lt] at hgt
    have hμ₃_fin : μ₃ < Cardinal.aleph0 :=
      lt_of_le_of_lt hgt Cardinal.natCast_lt_aleph0
    set P : Set X := flatHull {a, b, c}
    have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ht⟩
    have hPcard : #P = μ₃ := h3 P hP.1 hP.2
    have h2le : 2 ≤ m₂ := by
      have : (2 : Cardinal.{u}) ≤ m₂ := by
        rw [← h2.mk_line ⟨a, b, ht.ne_ab, rfl⟩]
        exact IsLine.two_le_mk ⟨a, b, ht.ne_ab, rfl⟩
      exact_mod_cast this
    -- Count lines through any `x ∈ P` using `mk_flat_eq_one_add_mul_linesInThrough`.
    have hlines_card : ∀ x ∈ P, #(linesInThrough P x) > m₂ := by
      intro x hx
      have heq := mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hx
      rw [hPcard] at heq
      have hsub1 : cardSubOne (m₂ : Cardinal.{u}) = ((m₂ - 1 : ℕ) : Cardinal.{u}) :=
        cardSubOne_nat m₂
      rw [hsub1] at heq
      by_contra hle
      rw [not_lt] at hle
      have hbad : μ₃ ≤ ((1 + m₂ * (m₂ - 1) : ℕ) : Cardinal.{u}) := by
        rw [heq]; push_cast; gcongr
      have hstrict : ((1 + m₂ * (m₂ - 1) : ℕ) : Cardinal.{u}) < ((m₂ ^ 2 : ℕ) : Cardinal.{u}) := by
        norm_cast
        have h1le : 1 ≤ m₂ := by omega
        zify [h1le]
        nlinarith
      exact not_lt.mpr hge (lt_of_le_of_lt hbad hstrict)
    -- For any line `Λ ⊆ P` and `x ∈ P \ Λ`, the lines through `x` meeting `Λ` have size `m₂`.
    have hpar_card : ∀ (Λ : Set X), IsLine Λ → Λ ⊆ P → ∀ x ∈ P \ Λ,
        #(parallelLines P Λ x) + m₂ = #(linesInThrough P x) := by
      intro Λ hΛ hΛP x ⟨hxP, hxΛ⟩
      set ℒ_hit : Set (Set X) := {L ∈ linesInThrough P x | (L ∩ Λ).Nonempty}
      have hdisj : Disjoint (parallelLines P Λ x) ℒ_hit := by
        rw [Set.disjoint_left]
        rintro L hL ⟨_, y, hyL, hyΛ⟩
        exact (hL.2.2 hyL).2 hyΛ
      have hunion : parallelLines P Λ x ∪ ℒ_hit = linesInThrough P x := by
        ext L; simp only [Set.mem_union, parallelLines, ℒ_hit, linesInThrough, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨hL, hxL, hLsub⟩ | ⟨hL, _⟩)
          · exact ⟨hL, hxL, fun y hy => (hLsub hy).1⟩
          · exact hL
        · rintro ⟨hL, hxL, hLP⟩
          by_cases hhit : (L ∩ Λ).Nonempty
          · exact Or.inr ⟨⟨hL, hxL, hLP⟩, hhit⟩
          · left
            refine ⟨hL, hxL, fun y hy => ⟨hLP hy, fun hyΛ => hhit ⟨y, hy, hyΛ⟩⟩⟩
      have hhit_card : #ℒ_hit = m₂ := by
        rw [← h2.mk_line hΛ]
        symm
        refine Cardinal.mk_congr (Equiv.ofBijective
          (fun y : Λ => (⟨line x y.1,
            ⟨⟨x, y.1, fun h => hxΛ (h ▸ y.2), rfl⟩, (pair_subset_line x y.1) (by simp),
              hP.1 x hxP y.1 (hΛP y.2)⟩,
            y.1, (pair_subset_line x y.1) (by simp), y.2⟩ : ℒ_hit)) ⟨?_, ?_⟩)
        · intro y₁ y₂ heq
          have hL : line x y₁.1 = line x y₂.1 := congrArg Subtype.val heq
          ext
          by_contra hne
          have hxy₁ : x ≠ y₁.1 := fun h => hxΛ (h ▸ y₁.2)
          have hEq : line x y₁.1 = Λ :=
            (line_eq_of_mem ((pair_subset_line x y₁.1) (by simp))
              (hL ▸ (pair_subset_line x y₂.1) (by simp)) hne).symm.trans
              (hΛ.line_eq y₁.2 y₂.2 hne)
          exact hxΛ (hEq ▸ (pair_subset_line x y₁.1) (by simp))
        · rintro ⟨L, ⟨hL, hxL, _⟩, y, hyL, hyΛ⟩
          refine ⟨⟨y, hyΛ⟩, Subtype.ext ?_⟩
          have hxy : x ≠ y := fun h => hxΛ (h ▸ hyΛ)
          exact (hL.line_eq hxL hyL hxy)
      rw [← hunion, Cardinal.mk_union_of_disjoint hdisj, hhit_card]
    have hlines_eq : ∀ x ∈ P, ∀ y ∈ P, #(linesInThrough P x) = #(linesInThrough P y) := by
      intro x hx y hy
      have h1 := mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hx
      have h2' := mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hy
      have heq : 1 + cardSubOne (m₂ : Cardinal.{u}) * #(linesInThrough P x) =
          1 + cardSubOne (m₂ : Cardinal.{u}) * #(linesInThrough P y) := by
        simpa only [mul_comm] using h1.symm.trans h2'
      have hpos : (0 : Cardinal.{u}) < cardSubOne (m₂ : Cardinal.{u}) := by
        rw [cardSubOne_nat]; norm_cast; omega
      have hfin_sub : cardSubOne (m₂ : Cardinal.{u}) < Cardinal.aleph0 := by
        rw [cardSubOne_nat]; exact Cardinal.natCast_lt_aleph0
      exact cardinal_one_add_mul_left_cancel hpos.ne' heq (Or.inl hfin_sub)
    have hlines_fin : ∀ x ∈ P, #(linesInThrough P x) < Cardinal.aleph0 := by
      intro x hx
      have h1 := mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hx
      rw [hPcard] at h1
      have hle : #(linesInThrough P x) ≤ μ₃ := by
        rw [h1]
        have h1le : (1 : Cardinal.{u}) ≤ cardSubOne (m₂ : Cardinal.{u}) := by
          rw [cardSubOne_nat]; norm_cast; omega
        calc #(linesInThrough P x) = #(linesInThrough P x) * 1 := (mul_one _).symm
          _ ≤ #(linesInThrough P x) * cardSubOne (m₂ : Cardinal.{u}) := by gcongr
          _ ≤ 1 + #(linesInThrough P x) * cardSubOne (m₂ : Cardinal.{u}) := le_add_self
      exact lt_of_le_of_lt hle hμ₃_fin
    set H : Set X := line a b
    set V : Set X := line b c
    have hH : IsLine H := ⟨a, b, ht.ne_ab, rfl⟩
    have hV : IsLine V := ⟨b, c, ht.ne_bc, rfl⟩
    have hHP : H ⊆ P := hP.1 a (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp))
    have hVP : V ⊆ P := hP.1 b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp))
    have haP : a ∈ P := subset_flatHull _ (by simp)
    have hcP : c ∈ P := subset_flatHull _ (by simp)
    have hH'ne : (parallelLines P H c).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsum := hpar_card H hH hHP c ⟨hcP, ht.not_mem_line_ab⟩
      rw [hemp] at hsum
      simp only [Cardinal.mk_eq_zero, zero_add] at hsum
      exact (hlines_card c hcP).ne hsum
    obtain ⟨H', hH'line, hcH', hH'sub⟩ := hH'ne
    have hH'P : H' ⊆ P := fun x hx => (hH'sub hx).1
    have hHH' : H ∩ H' = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxH hxH'; exact (hH'sub hxH').2 hxH
    have haH' : a ∉ H' := fun ha' =>
      Set.notMem_empty a (hHH' ▸ ⟨(pair_subset_line a b) (by simp), ha'⟩)
    have hcard_eq : #(parallelLines P H' a) = #(parallelLines P V a) := by
      have h1 := hpar_card H' hH'line hH'P a ⟨haP, haH'⟩
      have h2' := hpar_card V hV hVP a ⟨haP, ht.not_mem_line_bc⟩
      exact cardinal_add_right_cancel (h1.trans h2'.symm) (Or.inl Cardinal.natCast_lt_aleph0)
    have hH_in1 : H ∈ parallelLines P H' a :=
      ⟨hH, (pair_subset_line a b) (by simp), fun x hx =>
        ⟨hHP hx, fun hx' => Set.notMem_empty x (hHH' ▸ ⟨hx, hx'⟩)⟩⟩
    have hH_not2 : H ∉ parallelLines P V a := fun hmem =>
      (hmem.2.2 (show b ∈ H from pair_subset_line a b (by simp))).2
        (show b ∈ V from pair_subset_line b c (by simp))
    have hfin1 : (parallelLines P H' a).Finite := by
      refine Cardinal.lt_aleph0_iff_set_finite.mp ?_
      have hsub : parallelLines P H' a ⊆ linesInThrough P a := fun L ⟨hL, haL, hLP⟩ =>
        ⟨hL, haL, fun y hy => (hLP hy).1⟩
      exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset hsub) (hlines_fin a haP)
    have hexV' : ∃ V' ∈ parallelLines P V a, V' ∉ parallelLines P H' a := by
      by_contra hall
      push Not at hall
      have hfin2 : (parallelLines P V a).Finite := hfin1.subset hall
      have hlt_nat : hfin2.toFinset.card < hfin1.toFinset.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx => hfin1.mem_toFinset.mpr (hall x (hfin2.mem_toFinset.mp hx)),
           fun heq => hH_not2 (hfin2.mem_toFinset.mp (heq ▸ hfin1.mem_toFinset.mpr hH_in1))⟩)
      have hlt : #(parallelLines P V a) < #(parallelLines P H' a) := by
        rw [← hfin2.coe_toFinset, ← hfin1.coe_toFinset,
          Finset.coe_sort_coe, Finset.coe_sort_coe,
          Cardinal.mk_coe_finset, Cardinal.mk_coe_finset]
        exact Nat.cast_lt.mpr hlt_nat
      rw [hcard_eq] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨V', ⟨hV'line, haV', hV'sub⟩, hV'not1⟩ := hexV'
    have hV'P : V' ⊆ P := fun x hx => (hV'sub hx).1
    have hVV' : V ∩ V' = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxV hxV'; exact (hV'sub hxV').2 hxV
    have hV'H' : (V' ∩ H').Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hV'not1 ⟨hV'line, haV', fun x hx =>
        ⟨hV'P hx, fun hx' => Set.notMem_empty x (hemp ▸ ⟨hx, hx'⟩)⟩⟩
    obtain ⟨d, hdV', hdH'⟩ := hV'H'
    have hdc : c ≠ d := fun h =>
      Set.notMem_empty c (hVV' ▸ ⟨(pair_subset_line b c) (by simp), h ▸ hdV'⟩)
    have hda : a ≠ d := fun h => haH' (h ▸ hdH')
    refine ⟨d, (isParallelogram_iff_of_isKRanked_three h3rk a b c d).mpr ⟨?_, ?_, ?_⟩⟩
    · rw [hH'line.line_eq hcH' hdH' hdc]; exact hHH'
    · rw [hV'line.line_eq haV' hdV' hda]; exact hVV'
    · have hsub : ({a, b, c, d} : Set X) ⊆ P := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact haP
        · exact subset_flatHull _ (by simp)
        · exact hcP
        · exact hH'P hdH'
      exact (rank_mono hsub).trans hP.2.le

/-- **Corollary 6.8.6.** For every triangle `a b c` in a Steiner ranked plane `X` with
`9 < #X`, there exists a point `d` such that `a b c d` is a Boolean parallelogram. -/
theorem exists_booleanParallelogram_of_isSteiner_plane
    (hS : IsSteiner X) (h3rk : IsKRanked X 3) (hPl : IsPlaneLiner X) (hgt : 9 < #X)
    {a b c : X} (ht : IsTriangle a b c) :
    ∃ d : X, IsBooleanParallelogram a b c d := by
  have h3 : IsKBalancedWith X 3 #X := by
    intro F hF hrk
    have hEq : F = Set.univ := h3rk F Set.univ hF isFlat_univ (Set.subset_univ F)
      (hrk.trans hPl.symm) (by rw [hrk]; simp) (by rw [hrk])
    rw [hEq, Cardinal.mk_univ]
  have hS' : IsKBalancedWith X 2 ((3 : ℕ) : Cardinal.{u}) := by
    simpa [IsSteiner] using hS
  exact exists_booleanParallelogram_of_mk_plane_gt hS' h3 h3rk (by simpa using hgt) ht

/-- **Definition 6.8.7.** A liner `X` is *Boolean* if for any `a, b, c, d ∈ X`,
`line a b ∩ line c d = ∅` and `line b c ∩ line a d = ∅` imply `line a c ∩ line b d = ∅`. -/
def IsBoolean (X : Type u) [Liner X] : Prop :=
  ∀ a b c d : X, line a b ∩ line c d = ∅ → line b c ∩ line a d = ∅ → line a c ∩ line b d = ∅

/-- **Theorem 6.8.8.** A 3-ranked liner `X` is Boolean if and only if every parallelogram
in `X` is Boolean. -/
theorem isBoolean_iff_forall_parallelogram_boolean (h3rk : IsKRanked X 3) :
    IsBoolean X ↔ ∀ a b c d : X, IsParallelogram a b c d → IsBooleanParallelogram a b c d := by
  constructor
  · intro hB a b c d hpar
    have hac_bd : line a c ∩ line b d = ∅ := hB a b c d hpar.inter_ab_cd hpar.inter_bc_ad
    have hac : a ≠ c := hpar.isTriangle_abc.ne_ac
    have hbd : b ≠ d := hpar.isTriangle_bcd.ne_ac
    have hdiag_rk : rank (line a c ∪ line b d) ≤ 3 := by
      have hsub : line a c ∪ line b d ⊆ flatHull {a, b, c, d} := by
        rintro x (hx | hx)
        · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
            (flatHull_pair a c ▸ hx)
        · exact flatHull_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
            (flatHull_pair b d ▸ hx)
      exact (rank_mono hsub).trans ((rank_flatHull _).le.trans hpar.rank_le_three)
    exact ⟨hpar, (isParallel_lines_iff h3rk ⟨a, c, hac, rfl⟩ ⟨b, d, hbd, rfl⟩).mpr
      ⟨hdiag_rk, Or.inr hac_bd⟩⟩
  · intro hall a b c d hab_cd hbc_ad
    by_contra hne
    obtain ⟨o, ho_ac, ho_bd⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hob : o ≠ b := by
      rintro rfl
      have hao : a ≠ o := fun h => by
        subst h
        exact Set.notMem_empty a
          (hbc_ad ▸ ⟨(pair_subset_line a c) (by simp), (pair_subset_line a d) (by simp)⟩)
      have hbc : o ≠ c := fun h => by
        subst h
        exact Set.notMem_empty o
          (hab_cd ▸ ⟨(pair_subset_line a o) (by simp), (pair_subset_line o d) (by simp)⟩)
      have ha_bc : a ∈ line o c := by
        rw [line_comm]
        exact mem_line_right_of_mem (line_comm a c ▸ ho_ac) hbc.symm
      exact Set.notMem_empty a (hbc_ad ▸ ⟨ha_bc, (pair_subset_line a d) (by simp)⟩)
    have hrk : rank ({a, b, c, d} : Set X) ≤ 3 := by
      have hsub : ({a, b, c, d} : Set X) ⊆ flatHull {a, b, c} := by
        rintro p (rfl | rfl | rfl | rfl)
        · exact subset_flatHull _ (by simp)
        · exact subset_flatHull _ (by simp)
        · exact subset_flatHull _ (by simp)
        · have ho_in : o ∈ flatHull {a, b, c} :=
            isFlat_flatHull _ a (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp)) ho_ac
          have hd_bo : o ∈ line b o := (pair_subset_line b o) (by simp)
          exact isFlat_flatHull _ b (subset_flatHull _ (by simp)) o ho_in
            (mem_line_right_of_mem ho_bd hob.symm)
      exact (rank_mono hsub).trans ((rank_flatHull _).le.trans
        ((rank_le_mk _).trans (mk_triple_le_three a b c)))
    have hpar : IsParallelogram a b c d :=
      (isParallelogram_iff_of_isKRanked_three h3rk a b c d).mpr ⟨hab_cd, hbc_ad, hrk⟩
    have hdiag : IsParallel (line a c) (line b d) := (hall a b c d hpar).2
    have heq : line a c = line b d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line a c) (isFlat_line b d)
        ⟨o, ho_ac, ho_bd⟩).mp hdiag
    exact hpar.isTriangle_abc.not_mem_line_ac (heq.symm ▸ (pair_subset_line b d) (by simp))

end Liner
