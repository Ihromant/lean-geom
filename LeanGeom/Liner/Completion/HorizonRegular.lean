import LeanGeom.Liner.Completion.Horizon

/-!
# Regularity, Affinity, and Hyperplane Horizons (Chapter 8, §8.3, Part 2)

- Proposition 8.3.11 (`isRegular_of_isProjectiveCompletion_of_rank_le_three`)
- Theorem 8.3.12 (`isRegular_tfae_of_isProaffine_of_four_le_rank`)
- Proposition 8.3.13 (`isAffine_and_isRegular_sdiff_of_isHyperplane`)
- Claim 8.3.15 (`plane_sdiff_eq_lineUnion_of_isSteiner_subsingleton`,
  `isRegular_plane_sdiff_of_isSteiner_subsingleton`)
- Claim 8.3.16 (`isRegular_sdiff_of_isSteiner_subsingleton`)
- Theorem 8.3.14 (`isRegular_iff_subsingleton_or_isHyperplane_of_isSteiner`)
- Theorem 8.3.19 (`isAffine_tfae_of_isProjectiveCompletion`)
-/

open Cardinal

namespace Liner

section HorizonRegular

variable {Y : Type u} [Liner Y]

/-- Proposition 8.3.11: If a 3-long liner `X` of rank `≤ 3` has a projective completion `Y`,
then `X` is regular. -/
theorem isRegular_of_isProjectiveCompletion_of_rank_le_three {X : Set Y}
    (hPC : IsProjectiveCompletion X) (h3X : IsLong X 3)
    (hrk : rank (Set.univ : Set X) ≤ 3) : IsRegular X := by
  have hrkY : rank (Set.univ : Set Y) = rank (Set.univ : Set X) :=
    (rank_eq_of_isProjectiveCompletion hPC h3X).symm
  intro A hA o ho b hb
  refine Set.Subset.antisymm ?_ (lineUnion_line_subset_flatHull_insert ho)
  intro z hz
  by_cases hzA : z ∈ A
  · exact mem_lineUnion.mpr ⟨z, hzA, o, pair_subset_line o b (Or.inl rfl),
      pair_subset_line z o (Or.inl rfl)⟩
  by_cases hzob : z ∈ line o b
  · exact mem_lineUnion.mpr ⟨o, ho, z, hzob, pair_subset_line o z (Or.inr rfl)⟩
  by_cases hAsing : A = {o}
  · rw [hAsing, Set.pair_comm, flatHull_pair] at hz
    exact absurd hz hzob
  obtain ⟨a₀, ha₀A, ha₀o⟩ : ∃ a₀ ∈ A, a₀ ≠ o := by
    by_contra h; push Not at h
    exact hAsing (Set.eq_singleton_iff_unique_mem.mpr ⟨ho, h⟩)
  have hbo : b ≠ o := fun h => hb (h ▸ ho)
  have hba₀ : b ∉ line o a₀ := fun h => hb (hA o ho a₀ ha₀A h)
  have hza₀ : z ∉ line o a₀ := fun h => hzA (hA o ho a₀ ha₀A h)
  have hP_X : IsPlane (flatHull (insert b (line o a₀))) :=
    isPlane_flatHull_insert ⟨o, a₀, ha₀o.symm, rfl⟩ hba₀
  have hX3 : rank (Set.univ : Set X) = 3 :=
    le_antisymm hrk (hP_X.2 ▸ rank_mono (Set.subset_univ _))
  have hY3 : rank (Set.univ : Set Y) = 3 := hrkY.trans hX3
  have hYplane : IsPlane (Set.univ : Set Y) := ⟨isFlat_univ, hY3⟩
  let H : Set Y := Set.univ \ X
  let Hbar : Set Y := flatHull H
  have hHbar_le2 : rank Hbar ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hge3 : (3 : Cardinal.{u}) ≤ rank Hbar :=
      (by norm_num : (3 : Cardinal.{u}) = 2 + 1) ▸
        cardinal_add_one_le_of_lt (by norm_num) hgt
    have hEq3 : rank Hbar = 3 :=
      le_antisymm (hY3 ▸ rank_mono (Set.subset_univ _)) hge3
    have hRkY : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hPC.2.1).1
    exact hPC.1.2 (hRkY Hbar Set.univ (isFlat_flatHull H) isFlat_univ (Set.subset_univ _)
      (hEq3.trans hY3.symm) (by rw [hEq3]; simp))
  have hoa₀Y : IsLine (line o.1 a₀.1) := ⟨o.1, a₀.1, fun h => ha₀o (Subtype.ext h.symm), rfl⟩
  have hobY : IsLine (line o.1 b.1) := ⟨o.1, b.1, fun h => hbo (Subtype.ext h.symm), rfl⟩
  have hne_lines : line o.1 a₀.1 ≠ line o.1 b.1 := fun h =>
    hba₀ (h.symm.subset (pair_subset_line o.1 b.1 (Or.inr rfl)))
  have hinter_eq_o : ∀ w : Y, w ∈ line o.1 a₀.1 → w ∈ line o.1 b.1 → w = o.1 := by
    intro w hw1 hw2; by_contra hwo
    exact hne_lines ((hoa₀Y.line_eq (pair_subset_line _ _ (Or.inl rfl))
      hw1 (Ne.symm hwo)).symm.trans
      (hobY.line_eq (pair_subset_line _ _ (Or.inl rfl)) hw2 (Ne.symm hwo)))
  have hfinish : ∀ (a : X) (u : Y), a ∈ line o a₀ → a ≠ o → u ∈ line o.1 b.1 →
      u ∈ X → u ∈ line a.1 z.1 → z ∈ lineUnion A (line o b) := by
    intro a u ha hao hu huX huz
    have hau : a.1 ≠ u := by
      rintro rfl
      exact hao (Subtype.ext (hinter_eq_o a.1 ha hu))
    exact mem_lineUnion.mpr ⟨a, hA o ho a₀ ha₀A ha, ⟨u, huX⟩, hu,
      mem_line_right_of_mem (X := Y) huz hau⟩
  by_cases hoH : o.1 ∈ Hbar
  · -- Case 2: `o ∈ flatHull H`
    by_cases hAsub : line o.1 a₀.1 ⊆ Hbar
    · have hHbar_eq : Hbar = line o.1 a₀.1 := by
        have h2 : rank (line o.1 a₀.1) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hoa₀Y).2
        exact (isKRanked_two _ _ (isFlat_line _ _) (isFlat_flatHull H) hAsub
          (le_antisymm (rank_mono hAsub) (hHbar_le2.trans_eq h2.symm))
          (by rw [h2]; simp) h2.le).symm
      have ha₀z : a₀.1 ≠ z.1 :=
        fun h => hza₀ (Subtype.ext h.symm ▸ pair_subset_line o a₀ (Or.inr rfl))
      obtain ⟨u, huz, huob⟩ := hPC.2.1.inter_nonempty_of_subset_plane hYplane
        ⟨a₀.1, z.1, ha₀z, rfl⟩ hobY (Set.subset_univ _) (Set.subset_univ _)
      have huX : u ∈ X := by
        by_contra huH
        have huA : u ∈ line o.1 a₀.1 := hHbar_eq ▸ subset_flatHull H ⟨Set.mem_univ u, huH⟩
        have huo : u = o.1 := hinter_eq_o u huA huob
        rw [huo] at huz
        exact hza₀ ((line_comm a₀.1 o.1).subset
          (mem_line_right_of_mem huz (fun h => ha₀o (Subtype.ext h))))
      exact hfinish a₀ u (pair_subset_line o a₀ (Or.inr rfl)) ha₀o huob huX huz
    · by_cases hBsub : line o.1 b.1 ⊆ Hbar
      · have hHbar_eq : Hbar = line o.1 b.1 := by
          have h2 : rank (line o.1 b.1) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hobY).2
          exact (isKRanked_two _ _ (isFlat_line _ _) (isFlat_flatHull H) hBsub
            (le_antisymm (rank_mono hBsub) (hHbar_le2.trans_eq h2.symm))
            (by rw [h2]; simp) h2.le).symm
        have hbz : b.1 ≠ z.1 :=
          fun h => hzob (Subtype.ext h.symm ▸ pair_subset_line o b (Or.inr rfl))
        obtain ⟨u, huz, huoa⟩ := hPC.2.1.inter_nonempty_of_subset_plane hYplane
          ⟨b.1, z.1, hbz, rfl⟩ hoa₀Y (Set.subset_univ _) (Set.subset_univ _)
        have huX : u ∈ X := by
          by_contra huH
          have huB : u ∈ line o.1 b.1 := hHbar_eq ▸ subset_flatHull H ⟨Set.mem_univ u, huH⟩
          have huo : u = o.1 := hinter_eq_o u huoa huB
          rw [huo] at huz
          exact hzob ((line_comm b.1 o.1).subset
            (mem_line_right_of_mem huz (fun h => hbo (Subtype.ext h))))
        have hbu : b.1 ≠ u := by
          rintro rfl
          exact hba₀ huoa
        exact mem_lineUnion.mpr ⟨⟨u, huX⟩, hA o ho a₀ ha₀A huoa, b,
          pair_subset_line o b (Or.inr rfl),
          (line_comm b.1 u).subset (mem_line_right_of_mem (X := Y) huz hbu)⟩
      · have ha₀z : a₀.1 ≠ z.1 := fun h =>
          hza₀ (Subtype.ext h.symm ▸ pair_subset_line o a₀ (Or.inr rfl))
        obtain ⟨u, huz, huob⟩ := hPC.2.1.inter_nonempty_of_subset_plane hYplane
          ⟨a₀.1, z.1, ha₀z, rfl⟩ hobY (Set.subset_univ _) (Set.subset_univ _)
        have huX : u ∈ X := by
          by_contra huH
          have huHbar : u ∈ Hbar := subset_flatHull H ⟨Set.mem_univ u, huH⟩
          have huo : u = o.1 := by
            by_contra hne
            exact hBsub (hobY.line_eq (pair_subset_line _ _ (Or.inl rfl)) huob (Ne.symm hne) ▸
              isFlat_flatHull H o.1 hoH u huHbar)
          exact huH (huo ▸ o.2)
        exact hfinish a₀ u (pair_subset_line o a₀ (Or.inr rfl)) ha₀o huob huX huz
  · -- Case 1: `o ∉ flatHull H`
    have hHsub : (line o.1 b.1 ∩ Hbar).Subsingleton := by
      intro p hp q hq; by_contra hpq
      exact hoH (hobY.line_eq hp.1 hq.1 hpq ▸
        isFlat_flatHull H p hp.2 q hq.2 <| pair_subset_line o.1 b.1 (Or.inl rfl))
    by_cases hne : (line o.1 b.1 ∩ Hbar).Nonempty
    · obtain ⟨lam, hlam_ob, hlam_H⟩ := hne
      have hlam_z : lam ≠ z.1 := by
        rintro rfl; exact hzob hlam_ob
      obtain ⟨α, hαlz, hαoa⟩ := hPC.2.1.inter_nonempty_of_subset_plane hYplane
        ⟨lam, z.1, hlam_z, rfl⟩ hoa₀Y (Set.subset_univ _) (Set.subset_univ _)
      have h3oa : (2 : Cardinal.{u}) < #(line o a₀ : Set X) :=
        lt_of_lt_of_le (by norm_num) (h3X _ ⟨o, a₀, ha₀o.symm, rfl⟩)
      obtain ⟨a, haoa, hao, haα⟩ : ∃ a : X, a ∈ line o a₀ ∧ a ≠ o ∧ a.1 ≠ α := by
        by_cases hαX : α ∈ X
        · obtain ⟨a, ha, hao, haα⟩ := exists_third_ne_of_two_lt_mk h3oa o ⟨α, hαX⟩
          exact ⟨a, ha, hao, fun h => haα (Subtype.ext h)⟩
        · exact ⟨a₀, pair_subset_line o a₀ (Or.inr rfl), ha₀o, fun h => hαX (h ▸ a₀.2)⟩
      have haz : a.1 ≠ z.1 := fun h => hza₀ (Subtype.ext h.symm ▸ haoa)
      obtain ⟨u, huz, huob⟩ := hPC.2.1.inter_nonempty_of_subset_plane hYplane
        ⟨a.1, z.1, haz, rfl⟩ hobY (Set.subset_univ _) (Set.subset_univ _)
      have hulam : u ≠ lam := by
        intro hEq; rw [hEq] at huz
        have ha_lz : a.1 ∈ line lam z.1 := mem_line_left_of_mem' huz hlam_z
        have hlam_not_oa : lam ∉ line o.1 a₀.1 := fun h =>
          hoH (hinter_eq_o lam h hlam_ob ▸ hlam_H)
        have hEq_aα : a.1 = α := by
          by_contra hne'
          exact hlam_not_oa ((line_eq_of_mem ha_lz hαlz hne').symm.trans
            (hoa₀Y.line_eq haoa hαoa hne') ▸ pair_subset_line lam z.1 (Or.inl rfl))
        exact haα hEq_aα
      have huX : u ∈ X := by
        by_contra huH
        exact hulam (hHsub ⟨huob, subset_flatHull H ⟨Set.mem_univ u, huH⟩⟩ ⟨hlam_ob, hlam_H⟩)
      exact hfinish a u haoa hao huob huX huz
    · have ha₀z : a₀.1 ≠ z.1 := fun h =>
        hza₀ (Subtype.ext h.symm ▸ pair_subset_line o a₀ (Or.inr rfl))
      obtain ⟨u, huz, huob⟩ := hPC.2.1.inter_nonempty_of_subset_plane hYplane
        ⟨a₀.1, z.1, ha₀z, rfl⟩ hobY (Set.subset_univ _) (Set.subset_univ _)
      have huX : u ∈ X := by
        by_contra huH
        exact hne ⟨u, huob, subset_flatHull H ⟨Set.mem_univ u, huH⟩⟩
      exact hfinish a₀ u (pair_subset_line o a₀ (Or.inr rfl)) ha₀o huob huX huz

/-- Theorem 8.3.12: Let `Y` be a projective completion of a 3-long proaffine liner `X` of rank
`≥ 4`. Then the following are equivalent:
1. `X` is regular;
2. `X` is weakly regular;
3. the horizon `Y \ X` is flat in `Y`. -/
theorem isRegular_tfae_of_isProaffine_of_four_le_rank {X : Set Y}
    (hPC : IsProjectiveCompletion X) (h3X : IsLong X 3) (hPA : IsProaffine X)
    (hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    List.TFAE [IsRegular X, IsWeaklyRegular X, IsFlat (Set.univ \ X)] := by
  tfae_have 1 → 2 := fun h => (isProregular_and_isWeaklyRegular_of_isRegular h).2
  tfae_have 3 → 1 := fun h => (flat_horizon_props hPC h3X h).2.1
  tfae_have 2 → 3 := by
    intro hWR
    let H : Set Y := Set.univ \ X
    have hProf : IsProflat H := ((isProclus_tfae_of_isProjectiveCompletion hPC).out 2 3).mp hPA
    by_contra hNotFlat
    unfold IsFlat at hNotFlat
    push Not at hNotFlat
    obtain ⟨p, hpH, q, hqH, hnotSub⟩ := hNotFlat
    obtain ⟨o, hopq, honotH⟩ := Set.not_subset.mp hnotSub
    have hoX : o ∈ X := by
      by_contra h; exact honotH ⟨Set.mem_univ o, h⟩
    have hpq : p ≠ q := by
      rintro rfl; rw [line_self] at hopq; exact honotH (hopq ▸ hpH)
    have hop : o ≠ p := fun h => honotH (h ▸ hpH)
    have hop_eq : line o p = line p q :=
      line_eq_of_mem hopq (pair_subset_line p q (Or.inl rfl)) hop
    have hop_Hbar : line o p ⊆ flatHull H :=
      hop_eq ▸ isFlat_flatHull H p (subset_flatHull H hpH) q (subset_flatHull H hqH)
    obtain ⟨a, hanotH⟩ : ∃ a : Y, a ∉ flatHull H := by
      by_contra h; push Not at h; exact hPC.1.2 (Set.eq_univ_of_forall h)
    have haX : a ∈ X := by
      by_contra h; exact hanotH (subset_flatHull H ⟨Set.mem_univ a, h⟩)
    have hap : a ≠ p := fun h => hanotH (h ▸ subset_flatHull H hpH)
    obtain ⟨b, hbap, hba, hbp⟩ := hPC.1.1.exists_third_point hap
    have hbnotH : b ∉ flatHull H := fun hbH =>
      hanotH (isFlat_flatHull H b hbH p (subset_flatHull H hpH) (mem_line_left_of_mem' hbap hbp))
    have hbX : b ∈ X := by
      by_contra h; exact hbnotH (subset_flatHull H ⟨Set.mem_univ b, h⟩)
    have haop : a ∉ line o p := fun h => hanotH (hop_Hbar h)
    let A : Set Y := flatHull (insert a (line o p))
    have hAplane : IsPlane A := isPlane_flatHull_insert ⟨o, p, hop, rfl⟩ haop
    have hAne : A ≠ Set.univ := by
      intro hEq
      have h3 : rank (Set.univ : Set Y) = 3 := hEq ▸ hAplane.2
      have h4 : (4 : Cardinal.{u}) ≤ 3 :=
        hrk4.trans ((rank_eq_of_isProjectiveCompletion hPC h3X).trans h3).le
      exact absurd h4 (by norm_num)
    obtain ⟨u, hunotH, hunotA⟩ := exists_not_mem_two_proper_flats hPC.1.1
      (isFlat_flatHull H) hAplane.1 hPC.1.2 hAne
    have huX : u ∈ X := by
      by_contra h; exact hunotH (subset_flatHull H ⟨Set.mem_univ u, h⟩)
    have hup : u ≠ p := fun h => hunotH (h ▸ subset_flatHull H hpH)
    obtain ⟨z, hzup, hzu, hzp⟩ := hPC.1.1.exists_third_point hup
    have hznotH : z ∉ flatHull H := fun hzH =>
      hunotH (isFlat_flatHull H z hzH p (subset_flatHull H hpH) (mem_line_left_of_mem' hzup hzp))
    have hzX : z ∈ X := by
      by_contra h; exact hznotH (subset_flatHull H ⟨Set.mem_univ z, h⟩)
    have huop : u ∉ line o p := fun h => hunotH (hop_Hbar h)
    have hAinter : A ∩ flatHull (insert u (line o p)) = line o p := by
      refine Set.Subset.antisymm ?_ (fun w hw => ⟨subset_flatHull _ (Set.mem_insert_of_mem _ hw),
        subset_flatHull _ (Set.mem_insert_of_mem _ hw)⟩)
      have hPl2 : IsPlane (flatHull (insert u (line o p))) :=
        isPlane_flatHull_insert ⟨o, p, hop, rfl⟩ huop
      have hRkY : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hPC.2.1).1
      have hF : IsFlat (A ∩ flatHull (insert u (line o p))) :=
        fun x hx y hy w hw => ⟨hAplane.1 x hx.1 y hy.1 hw, hPl2.1 x hx.2 y hy.2 hw⟩
      have hlt3 : rank (A ∩ flatHull (insert u (line o p))) < 3 := by
        by_contra hge; push Not at hge
        have hEq3 : rank (A ∩ flatHull (insert u (line o p))) = 3 :=
          le_antisymm (hPl2.2 ▸ rank_mono Set.inter_subset_right) hge
        have hEq := hRkY _ _ hF hPl2.1 Set.inter_subset_right (hEq3.trans hPl2.2.symm)
          (by rw [hEq3]; simp)
        exact hunotA (hEq.symm.subset (subset_flatHull _ (Set.mem_insert _ _))).1
      have hle2 : rank (A ∩ flatHull (insert u (line o p))) ≤ 2 :=
        cardinal_le_nat_of_lt_succ (by simpa using hlt3)
      have h2 : rank (line o p) = 2 :=
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, p, hop, rfl⟩).2
      have hsub : line o p ⊆ A ∩ flatHull (insert u (line o p)) :=
        fun w hw => ⟨subset_flatHull _ (Set.mem_insert_of_mem _ hw),
          subset_flatHull _ (Set.mem_insert_of_mem _ hw)⟩
      exact (isKRanked_two _ _ (isFlat_line o p) hF hsub
        (le_antisymm (rank_mono hsub) (hle2.trans_eq h2.symm)) (by rw [h2]; simp) h2.le).symm.subset
    -- Find `x ∈ line u a ∩ X`, `y ∈ line u b ∩ X` with `z ∈ line x y`.
    have hua : u ≠ a := fun h => hunotA (h ▸ subset_flatHull _ (Set.mem_insert _ _))
    have hub : u ≠ b := fun h => hunotA (h ▸ hAplane.1 a (subset_flatHull _ (Set.mem_insert _ _))
      p (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inr rfl)))) hbap)
    have hbu_a : b ∉ line u a := by
      intro h
      have hp_ua : p ∈ line u a :=
        isFlat_line u a a (pair_subset_line u a (Or.inr rfl)) b h
          (mem_line_right_of_mem hbap hba.symm)
      have hEq : line u a = line a p :=
        (line_eq_of_mem (pair_subset_line u a (Or.inr rfl)) hp_ua hap).symm
      exact hunotA (hAplane.1 a (subset_flatHull _ (Set.mem_insert _ _))
        p (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inr rfl))))
        (hEq ▸ pair_subset_line u a (Or.inl rfl)))
    let P_uab : Set Y := flatHull (insert b (line u a))
    have hPuab : IsPlane P_uab := isPlane_flatHull_insert ⟨u, a, hua, rfl⟩ hbu_a
    have huaP : line u a ⊆ P_uab := (Set.subset_insert _ _).trans (subset_flatHull _)
    have hubP : line u b ⊆ P_uab :=
      isFlat_flatHull _ u (huaP (pair_subset_line u a (Or.inl rfl)))
        b (subset_flatHull _ (Set.mem_insert _ _))
    have hzP : z ∈ P_uab := by
      have hpP : p ∈ P_uab :=
        isFlat_flatHull _ a (huaP (pair_subset_line u a (Or.inr rfl)))
          b (subset_flatHull _ (Set.mem_insert _ _)) (mem_line_right_of_mem hbap hba.symm)
      exact isFlat_flatHull _ u (huaP (pair_subset_line u a (Or.inl rfl))) p hpP hzup
    have hzua : z ∉ line u a := by
      intro h
      have hp_ua : p ∈ line u a :=
        isFlat_line u a u (pair_subset_line u a (Or.inl rfl)) z h
          (mem_line_right_of_mem hzup hzu.symm)
      have hEq : line u a = line a p :=
        (line_eq_of_mem (pair_subset_line u a (Or.inr rfl)) hp_ua hap).symm
      exact hunotA (hAplane.1 a (subset_flatHull _ (Set.mem_insert _ _))
        p (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inr rfl))))
        (hEq ▸ pair_subset_line u a (Or.inl rfl)))
    have hzub : z ∉ line u b := by
      intro h
      have hp_ub : p ∈ line u b :=
        isFlat_line u b u (pair_subset_line u b (Or.inl rfl)) z h
          (mem_line_right_of_mem hzup hzu.symm)
      have hEq : line u b = line a p :=
        (line_eq_of_mem (pair_subset_line u b (Or.inr rfl)) hp_ub hbp).symm.trans
          (line_eq_of_mem hbap (pair_subset_line a p (Or.inr rfl)) hbp)
      exact hunotA (hAplane.1 a (subset_flatHull _ (Set.mem_insert _ _))
        p (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inr rfl))))
        (hEq ▸ pair_subset_line u b (Or.inl rfl)))
    have hLuaX : IsLine ((Subtype.val : X → Y) ⁻¹' line u a) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨u, a, hua, rfl⟩
        (fun h => hunotH (h (pair_subset_line u a (Or.inl rfl))))
    have h3ua : (2 : Cardinal.{u}) < #((Subtype.val : X → Y) ⁻¹' line u a) :=
      lt_of_lt_of_le (by norm_num) (h3X _ hLuaX)
    obtain ⟨x₁, hx₁, hx₁u⟩ := hLuaX.exists_ne ⟨u, huX⟩
    obtain ⟨x₂, hx₂, hx₂u, hx₂x₁⟩ := exists_third_ne_of_two_lt_mk h3ua ⟨u, huX⟩ x₁
    have hx₁z : x₁.1 ≠ z := fun h => hzua (h ▸ hx₁)
    have hx₂z : x₂.1 ≠ z := fun h => hzua (h ▸ hx₂)
    obtain ⟨y₁, hy₁xz, hy₁ub⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPuab
      ⟨x₁.1, z, hx₁z, rfl⟩ ⟨u, b, hub, rfl⟩
      (isFlat_flatHull _ x₁.1 (huaP hx₁) z hzP) hubP
    obtain ⟨y₂, hy₂xz, hy₂ub⟩ := hPC.2.1.inter_nonempty_of_subset_plane hPuab
      ⟨x₂.1, z, hx₂z, rfl⟩ ⟨u, b, hub, rfl⟩
      (isFlat_flatHull _ x₂.1 (huaP hx₂) z hzP) hubP
    have hyne : y₁ ≠ y₂ := by
      intro hEq; subst hEq
      have hyz : y₁ ≠ z := fun h => hzub (h ▸ hy₁ub)
      have hxne : x₁.1 ≠ x₂.1 := fun h => hx₂x₁ (Subtype.ext h.symm)
      have hEqL : line y₁ z = line u a :=
        (line_eq_of_mem (mem_line_left_of_mem' hy₁xz hyz)
          (mem_line_left_of_mem' hy₂xz hyz) hxne).symm.trans
          (line_eq_of_mem (X := Y) hx₁ hx₂ hxne)
      exact hzua (hEqL ▸ pair_subset_line y₁ z (Or.inr rfl))
    have hHsub : (line u b ∩ flatHull H).Subsingleton := by
      intro r hr s hs; by_contra hrs
      exact hunotH (line_eq_of_mem hr.1 hs.1 hrs ▸
        isFlat_flatHull H r hr.2 s hs.2 <| pair_subset_line u b (Or.inl rfl))
    obtain ⟨x, hxua, hxu, y, hyxz, hyub⟩ : ∃ x : X, x.1 ∈ line u a ∧ x.1 ≠ u ∧
        ∃ y : X, y.1 ∈ line x.1 z ∧ y.1 ∈ line u b := by
      by_cases hy₁H : y₁ ∈ flatHull H
      · have hy₂not : y₂ ∉ flatHull H := fun h => hyne (hHsub ⟨hy₁ub, hy₁H⟩ ⟨hy₂ub, h⟩)
        have hy₂X : y₂ ∈ X := by
          by_contra h; exact hy₂not (subset_flatHull H ⟨Set.mem_univ y₂, h⟩)
        exact ⟨x₂, hx₂, fun h => hx₂u (Subtype.ext h), ⟨y₂, hy₂X⟩, hy₂xz, hy₂ub⟩
      · have hy₁X : y₁ ∈ X := by
          by_contra h; exact hy₁H (subset_flatHull H ⟨Set.mem_univ y₁, h⟩)
        exact ⟨x₁, hx₁, fun h => hx₁u (Subtype.ext h), ⟨y₁, hy₁X⟩, hy₁xz, hy₁ub⟩
    have hxy : x.1 ≠ y.1 := by
      intro hEq
      have hEqL : line u a = line u b :=
        (line_eq_of_mem (pair_subset_line u a (Or.inl rfl)) hxua hxu.symm).symm.trans
          (line_eq_of_mem (pair_subset_line u b (Or.inl rfl)) (hEq ▸ hyub) hxu.symm)
      exact hbu_a (hEqL ▸ pair_subset_line u b (Or.inr rfl))
    -- Apply weak regularity of `X` to `A_X := val ⁻¹' A`, `o' ∈ A_X`, `u' ∉ A_X`.
    let A_X : Set X := (Subtype.val : X → Y) ⁻¹' A
    have hAX_flat : IsFlat A_X := isFlat_preimage_of_isFlat hAplane.1
    have ho'AX : (⟨o, hoX⟩ : X) ∈ A_X :=
      subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inl rfl)))
    have ha'AX : (⟨a, haX⟩ : X) ∈ A_X := subset_flatHull _ (Set.mem_insert _ _)
    have hb'AX : (⟨b, hbX⟩ : X) ∈ A_X :=
      hAplane.1 a (subset_flatHull _ (Set.mem_insert _ _))
        p (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inr rfl)))) hbap
    have hu'AX : (⟨u, huX⟩ : X) ∉ A_X := hunotA
    have hz_in : (⟨z, hzX⟩ : X) ∈ flatHull (insert (⟨u, huX⟩ : X) A_X) := by
      have hx_in : x ∈ flatHull (insert (⟨u, huX⟩ : X) A_X) :=
        isFlat_flatHull _ (⟨u, huX⟩ : X) (subset_flatHull _ (Set.mem_insert _ _))
          (⟨a, haX⟩ : X) (subset_flatHull _ (Set.mem_insert_of_mem _ ha'AX)) hxua
      have hy_in : y ∈ flatHull (insert (⟨u, huX⟩ : X) A_X) :=
        isFlat_flatHull _ (⟨u, huX⟩ : X) (subset_flatHull _ (Set.mem_insert _ _))
          (⟨b, hbX⟩ : X) (subset_flatHull _ (Set.mem_insert_of_mem _ hb'AX)) hyub
      exact isFlat_flatHull _ x hx_in y hy_in (mem_line_right_of_mem (X := Y) hyxz hxy)
    rw [hWR A_X hAX_flat ⟨o, hoX⟩ ho'AX ⟨u, huX⟩ hu'AX, Set.mem_iUnion] at hz_in
    obtain ⟨c, hc⟩ := hz_in
    rw [Set.mem_iUnion] at hc
    obtain ⟨hcAX, hzouc⟩ := hc
    have hz_Y : z ∈ flatHull (insert c.1 (line o u)) := by
      have h1 : Subtype.val '' flatHull ({⟨o, hoX⟩, ⟨u, huX⟩, c} : Set X) ⊆
          flatHull (insert c.1 (line o u)) := by
        refine (image_flatHull_subset_flatHull_image _).trans
          (flatHull_minimal (isFlat_flatHull _) ?_)
        rintro _ ⟨w, rfl | rfl | rfl, rfl⟩
        · exact subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o u (Or.inl rfl)))
        · exact subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o u (Or.inr rfl)))
        · exact subset_flatHull _ (Set.mem_insert _ _)
      exact h1 ⟨⟨z, hzX⟩, hzouc, rfl⟩
    have hz_not_ou : z ∉ line o u := by
      intro hz_ou
      have hp_ou : p ∈ line o u :=
        isFlat_line o u u (pair_subset_line o u (Or.inr rfl)) z hz_ou
          (mem_line_right_of_mem hzup hzu.symm)
      have hou : o ≠ u := fun h => hunotA (h ▸ ho'AX)
      exact huop (line_eq_of_mem (pair_subset_line o u (Or.inl rfl)) hp_ou hop ▸
        pair_subset_line o u (Or.inr rfl))
    have hc_in : c.1 ∈ flatHull (insert z (line o u)) := by
      by_cases hc_ou : c.1 ∈ line o u
      · exact subset_flatHull _ (Set.mem_insert_of_mem _ hc_ou)
      · exact (isRanked_and_hasExchange_of_isProjective hPC.2.1).2 (line o u) (isFlat_line o u)
          c.1 hc_ou z hz_Y hz_not_ou
    have hzou_sub : flatHull (insert z (line o u)) ⊆ flatHull (insert u (line o p)) := by
      refine flatHull_minimal (isFlat_flatHull _) ?_
      rintro w (rfl | hw)
      · exact isFlat_flatHull _ u (subset_flatHull _ (Set.mem_insert _ _))
          p (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inr rfl)))) hzup
      · exact isFlat_flatHull _ o
          (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o p (Or.inl rfl))))
          u (subset_flatHull _ (Set.mem_insert _ _)) hw
    have hc_op : c.1 ∈ line o p := hAinter ▸ ⟨hcAX, hzou_sub hc_in⟩
    have hco : c.1 = o :=
      hProf p hpH q hqH ⟨hop_eq ▸ hc_op, fun h => h.2 c.2⟩ ⟨hopq, honotH⟩
    rw [hco] at hz_Y
    have hEq : flatHull (insert o (line o u)) = line o u := by
      rw [Set.insert_eq_of_mem (pair_subset_line o u (Or.inl rfl)),
        flatHull_eq_self (isFlat_line _ _)]
    exact hz_not_ou (hEq ▸ hz_Y)
  tfae_finish

/-- Proposition 8.3.13: For every hyperplane `H` in a projective liner `Y`, the subliner
`Y \ H` is affine and regular. -/
theorem isAffine_and_isRegular_sdiff_of_isHyperplane (hProj : IsProjective Y) {H : Set Y}
    (hH : IsHyperplane H Set.univ) :
    IsAffine (Set.univ \ H : Set Y) ∧ IsRegular (Set.univ \ H : Set Y) := by
  let X : Set Y := Set.univ \ H
  have hProcl : IsProclus X := isProclus_sdiff_of_isProflat hProj (isProflat_of_isFlat hH.1)
  have hPA : IsProaffine X := isProaffine_of_isProclus hProcl
  have hHyp : IsHyperaffine X := by
    intro o x y p hp
    by_cases hpoy : p ∈ line o y
    · refine ⟨p, hpoy, ?_⟩
      rw [line_self]
      ext w; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; exact hp.2
    · have hox : o ≠ x := by
        rintro rfl; exact hpoy hp.1
      have hox' : o.1 ≠ x.1 := fun h => hox (Subtype.ext h)
      obtain ⟨z, hzox, hzH⟩ := line_inter_hyperplane_nonempty hProj ⟨o.1, x.1, hox', rfl⟩ hH
      have hyox : y.1 ∉ line o.1 x.1 := by
        intro h
        exact hp.2 (isFlat_line o.1 x.1 x.1 (pair_subset_line o.1 x.1 (Or.inr rfl)) y.1 h hp.1)
      have hP : IsPlane (flatHull (insert y.1 (line o.1 x.1))) :=
        isPlane_flatHull_insert ⟨o.1, x.1, hox', rfl⟩ hyox
      have hoxP : line o.1 x.1 ⊆ flatHull (insert y.1 (line o.1 x.1)) :=
        (Set.subset_insert _ _).trans (subset_flatHull _)
      have hoyP : line o.1 y.1 ⊆ flatHull (insert y.1 (line o.1 x.1)) :=
        isFlat_flatHull _ o.1 (hoxP (pair_subset_line o.1 x.1 (Or.inl rfl)))
          y.1 (subset_flatHull _ (Set.mem_insert _ _))
      have hpP : p.1 ∈ flatHull (insert y.1 (line o.1 x.1)) :=
        isFlat_flatHull _ x.1 (hoxP (pair_subset_line o.1 x.1 (Or.inr rfl)))
          y.1 (subset_flatHull _ (Set.mem_insert _ _)) hp.1
      have hzp : z ≠ p.1 := fun h => p.2.2 (h ▸ hzH)
      have hoy' : o.1 ≠ y.1 := fun h => hyox (h ▸ pair_subset_line o.1 x.1 (Or.inl rfl))
      obtain ⟨v, hvzp, hvoy⟩ := hProj.inter_nonempty_of_subset_plane hP
        ⟨z, p.1, hzp, rfl⟩ ⟨o.1, y.1, hoy', rfl⟩
        (isFlat_flatHull _ z (hoxP hzox) p.1 hpP) hoyP
      have hvz : v ≠ z := by
        rintro rfl
        have hvo : v = o.1 := by
          by_contra hne
          exact hyox ((line_eq_of_mem (pair_subset_line o.1 x.1 (Or.inl rfl))
            hzox (Ne.symm hne)).symm.trans
            (line_eq_of_mem (pair_subset_line o.1 y.1 (Or.inl rfl)) hvoy (Ne.symm hne)) ▸
            pair_subset_line o.1 y.1 (Or.inr rfl))
        exact o.2.2 (hvo ▸ hzH)
      have hvnotH : v ∉ H := fun hvH =>
        p.2.2 (hH.1 z hzH v hvH (mem_line_right_of_mem hvzp hvz.symm))
      refine ⟨⟨v, Set.mem_univ v, hvnotH⟩, hvoy, ?_⟩
      ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hwvp hwox
      have hvp : v ≠ p.1 := fun h => hpoy (by rw [h] at hvoy; exact hvoy)
      have hEq1 : line v p.1 = line z p.1 :=
        line_eq_of_mem hvzp (pair_subset_line z p.1 (Or.inr rfl)) hvp
      have hwz : w.1 ≠ z := fun h => w.2.2 (h ▸ hzH)
      have hEq2 : line z p.1 = line o.1 x.1 :=
        (line_eq_of_mem (pair_subset_line z p.1 (Or.inl rfl)) (hEq1 ▸ hwvp) hwz.symm).symm.trans
          (line_eq_of_mem hzox hwox hwz.symm)
      exact hp.2 (hEq2.subset (pair_subset_line z p.1 (Or.inr rfl)))
  have hAff : IsAffine X := isAffine_of_isProaffine_and_isHyperaffine hPA hHyp
  refine ⟨hAff, ?_⟩
  by_cases h3X : IsLong X 3
  · by_cases hXne : X.Nonempty
    · obtain ⟨o, hoX⟩ := hXne
      obtain ⟨M, hoM, hMmax⟩ := exists_maximalLongFlat_mem o 3
      have hXsubM : X ⊆ M := by
        intro x hxX
        by_cases hxo : x = o
        · exact hxo ▸ hoM
        · by_contra hxnotM
          have hpair : line o x = {o, x} :=
            line_eq_pair_of_isMaximalLongFlat_three hProj hMmax hoM hxnotM
          have hL : IsLine (line (⟨o, hoX⟩ : X) ⟨x, hxX⟩) :=
            ⟨⟨o, hoX⟩, ⟨x, hxX⟩, fun h => hxo (congrArg Subtype.val h).symm, rfl⟩
          have h3 : (3 : Cardinal.{u}) ≤ #(line (⟨o, hoX⟩ : X) ⟨x, hxX⟩) := h3X _ hL
          have hsub : Subtype.val '' (line (⟨o, hoX⟩ : X) ⟨x, hxX⟩) ⊆ {o, x} := by
            rintro _ ⟨w, hw, rfl⟩; exact hpair ▸ hw
          have hle2 : #(line (⟨o, hoX⟩ : X) ⟨x, hxX⟩) ≤ 2 := by
            rw [← Cardinal.mk_image_eq Subtype.val_injective]
            exact (Cardinal.mk_le_mk_of_subset hsub).trans (mk_pair_le_two o x)
          exact absurd (h3.trans hle2) (by norm_num)
      let X' : Set M := (Subtype.val : M → Y) ⁻¹' X
      have hM3 : IsLong M 3 := by
        rintro S ⟨a, b, hab, rfl⟩
        rw [mk_line_subliner_of_isFlat hMmax.1.1 a b]
        exact hMmax.1.2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
      have hMproj : IsProjective M := hProj.subliner hMmax.1.1
      have hH'flat : IsFlat ((Set.univ : Set M) \ X') := by
        have hEq : (Set.univ : Set M) \ X' = (Subtype.val : M → Y) ⁻¹' H := by
          ext m; simp [X', X]
        rw [hEq]
        exact isFlat_preimage_of_isFlat hH.1
      have hPC' : IsProjectiveCompletion X' := by
        refine ⟨⟨hM3, ?_⟩, hMproj, ?_⟩
        · rw [flatHull_eq_self hH'flat]
          intro hEq
          have : (⟨o, hoM⟩ : M) ∈ (Set.univ : Set M) \ X' := hEq.symm.subset (Set.mem_univ _)
          exact this.2 hoX
        · intro hrk2
          -- `X'` is a line in `M` with `o ∈ X'`; if `M = X'`, then `M` is a line in `Y`
          -- so `M ∩ H` is nonempty by `line_inter_hyperplane_nonempty`.
          have hX'L : IsLine (Set.univ : Set X') :=
            (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, hrk2⟩
          obtain ⟨a, _, b, _, hab⟩ := hX'L.exists_two_ne
          have habY : a.1.1 ≠ b.1.1 := fun h => hab (Subtype.ext (Subtype.ext h))
          obtain ⟨z, hzL, hzH⟩ := line_inter_hyperplane_nonempty hProj ⟨a.1.1, b.1.1, habY, rfl⟩ hH
          have hzM : z ∈ M := hMmax.1.1 a.1.1 a.1.2 b.1.1 b.1.2 hzL
          exact ⟨⟨z, hzM⟩, Set.mem_univ _, fun hzX => hzX.2 hzH⟩
      let e : LinerEquiv X X' :=
        { toFun := fun p => ⟨⟨p.1, hXsubM p.2⟩, p.2⟩
          invFun := fun p => ⟨p.1.1, p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := Iff.rfl }
      have h3X' : IsLong X' 3 := by
        intro S hS
        have hmk : #(e.symm '' S) = #S := Cardinal.mk_image_eq e.symm.injective
        exact hmk ▸ h3X _ ((e.symm.isLine_image_iff S).mpr hS)
      have hReg' : IsRegular X' := (flat_horizon_props hPC' h3X' hH'flat).2.1
      exact (regularity_invariance e 0).1.mpr hReg'
    · intro A _ o _ _ _
      exact absurd ⟨o.1, o.2⟩ hXne
  · have h2bal : IsKBalanced X 2 := isKBalanced_two_of_isAffine hAff
    have hpair : ∀ u v : X, line u v = {u, v} :=
      line_eq_pair_of_isKBalanced_two_of_not_isLong_three h2bal h3X
    intro A _ o ho b _
    rw [flatHull_eq_self (isFlat_of_forall_line_eq_pair hpair _)]
    refine Set.Subset.antisymm ?_ fun z hz => ?_
    · rintro z (rfl | hz)
      · exact mem_lineUnion.mpr ⟨o, ho, z, pair_subset_line o z (Or.inr rfl),
          pair_subset_line o z (Or.inr rfl)⟩
      · exact mem_lineUnion.mpr ⟨z, hz, o, pair_subset_line o b (Or.inl rfl),
          pair_subset_line z o (Or.inl rfl)⟩
    · obtain ⟨x, hxA, y, hy, hzx⟩ := mem_lineUnion.mp hz
      rw [hpair x y] at hzx
      rcases hzx with rfl | rfl
      · exact Or.inr hxA
      · rw [hpair o b] at hy
        rcases hy with rfl | rfl
        · exact Or.inr ho
        · exact Or.inl rfl

/-- Theorem 8.3.19: For a projective completion `Y` of a liner `X`, the following are equivalent:
1. `X` is affine and regular;
2. `X` is affine;
3. the horizon `Y \ X` is a hyperplane in `Y`. -/
theorem isAffine_tfae_of_isProjectiveCompletion {X : Set Y} (hPC : IsProjectiveCompletion X) :
    List.TFAE [IsAffine X ∧ IsRegular X, IsAffine X, IsHyperplane (Set.univ \ X) Set.univ] := by
  tfae_have 1 → 2 := And.left
  tfae_have 3 → 1 := by
    intro hHyp
    have hAR := isAffine_and_isRegular_sdiff_of_isHyperplane hPC.2.1 hHyp
    have hEq : (Set.univ : Set Y) \ (Set.univ \ X) = X := by ext y; simp
    let e : LinerEquiv (Set.univ \ (Set.univ \ X) : Set Y) X :=
      { toFun := fun p => ⟨p.1, hEq.subset p.2⟩
        invFun := fun p => ⟨p.1, hEq.symm.subset p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_L_iff := Iff.rfl }
    exact ⟨((parallelity_invariance e 0).2.2.1).mp hAR.1,
      ((regularity_invariance e 0).1).mp hAR.2⟩
  tfae_have 2 → 3 := by
    intro hAff
    let H : Set Y := Set.univ \ X
    by_contra hNotHyp
    have hex_x : ∃ x : Y, x ∈ X ∧ flatHull (insert x H) ≠ Set.univ := by
      by_cases hHflat : IsFlat H
      · have hHsub : H ⊂ Set.univ :=
          Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ H, by
            rw [← flatHull_eq_self hHflat]; exact hPC.1.2⟩
        unfold IsHyperplane at hNotHyp
        push Not at hNotHyp
        obtain ⟨C, hCflat, hHC, _, hCneH, hCneU⟩ := hNotHyp hHflat isFlat_univ hHsub
        obtain ⟨x, hxC, hxnotH⟩ : ∃ x ∈ C, x ∉ H := by
          by_contra h; push Not at h; exact hCneH (Set.Subset.antisymm h hHC)
        have hxX : x ∈ X := by
          by_contra h; exact hxnotH ⟨Set.mem_univ x, h⟩
        refine ⟨x, hxX, fun hEq => hCneU (Set.eq_univ_of_univ_subset ?_)⟩
        rw [← hEq]
        exact flatHull_minimal hCflat (Set.insert_subset hxC hHC)
      · have hne : (flatHull H \ H).Nonempty := by
          rw [Set.sdiff_nonempty]
          intro hsub
          exact hHflat (Set.Subset.antisymm hsub (subset_flatHull H) ▸ isFlat_flatHull H)
        obtain ⟨x, hxHbar, hxnotH⟩ := hne
        have hxX : x ∈ X := by
          by_contra h; exact hxnotH ⟨Set.mem_univ x, h⟩
        exact ⟨x, hxX, fun hEq => hPC.1.2 (Set.eq_univ_of_univ_subset
          (hEq.symm.subset.trans (flatHull_minimal (isFlat_flatHull H)
            (Set.insert_subset hxHbar (subset_flatHull H)))))⟩
    obtain ⟨x, hxX, hxflat⟩ := hex_x
    obtain ⟨o, honot⟩ : ∃ o : Y, o ∉ flatHull (insert x H) := by
      by_contra h; push Not at h; exact hxflat (Set.eq_univ_of_forall h)
    have hoX : o ∈ X := by
      by_contra h
      exact honot (subset_flatHull _ (Set.mem_insert_of_mem x ⟨Set.mem_univ o, h⟩))
    have hox : o ≠ x := fun h => honot (by rw [h]; exact subset_flatHull _ (Set.mem_insert x H))
    have hox_disj : line o x ∩ H = ∅ := by
      ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hwox hwH
      have hwx : w ≠ x := fun h => hwH.2 (h ▸ hxX)
      exact honot (isFlat_flatHull (insert x H) x (subset_flatHull _ (Set.mem_insert x H))
        w (subset_flatHull _ (Set.mem_insert_of_mem x hwH))
        (line_comm x w ▸ mem_line_left_of_mem' hwox hwx))
    have hox_ne_univ : line o x ≠ Set.univ := by
      intro hEq
      have hHemp : H = ∅ := by
        rw [← Set.univ_inter H, ← hEq]; exact hox_disj
      have hXuniv : X = Set.univ := Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp hHemp)
      -- `line o x = Set.univ` and `X = Set.univ` with `Y` 3-long contradicts `rank = 2`?
      -- Actually `hPC.2.2` says if `rank X = 2` then `H.Nonempty`, contradicting `hHemp`!
      have h2Y : rank (Set.univ : Set Y) = 2 :=
        hEq ▸ ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, x, hox, rfl⟩).2
      let eX : LinerEquiv X Y :=
        { toFun := Subtype.val
          invFun := fun y => ⟨y, hXuniv ▸ Set.mem_univ y⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := Iff.rfl }
      have h2X : rank (Set.univ : Set X) = 2 := by
        have h := eX.rank_image (Set.univ : Set X)
        rw [Set.image_univ, eX.surjective.range_eq] at h
        exact h.symm.trans h2Y
      obtain ⟨w, hwH⟩ := hPC.2.2 h2X
      exact Set.eq_empty_iff_forall_notMem.mp hHemp w hwH
    obtain ⟨y, hynot1, hynot2⟩ := exists_not_mem_two_proper_flats hPC.1.1
      (isFlat_flatHull (insert x H)) (isFlat_line o x) hxflat hox_ne_univ
    have hyX : y ∈ X := by
      by_contra h
      exact hynot1 (subset_flatHull _ (Set.mem_insert_of_mem x ⟨Set.mem_univ y, h⟩))
    have hxy : x ≠ y := fun h => hynot1 (h ▸ subset_flatHull _ (Set.mem_insert x H))
    obtain ⟨p, hpxy, hpx, hpy⟩ := hPC.1.1.exists_third_point hxy
    have hpX : p ∈ X := by
      by_contra hpH
      exact hynot1 (isFlat_flatHull (insert x H) x (subset_flatHull _ (Set.mem_insert x H))
        p (subset_flatHull _ (Set.mem_insert_of_mem x ⟨Set.mem_univ p, hpH⟩))
        (mem_line_right_of_mem hpxy hpx.symm))
    have hpox : p ∉ line o x := by
      intro h
      exact hynot2 (isFlat_line o x x (pair_subset_line o x (Or.inr rfl)) p h
        (mem_line_right_of_mem hpxy hpx.symm))
    obtain ⟨u, huoy, hu⟩ := hAff ⟨o, hoX⟩ ⟨x, hxX⟩ ⟨y, hyX⟩ ⟨p, hpX⟩ ⟨hpxy, hpox⟩
    have hup : u.1 ≠ p := by
      rintro rfl
      have hEq : line x y = line o y :=
        (line_eq_of_mem hpxy (pair_subset_line x y (Or.inr rfl)) hpy).symm.trans
          (line_eq_of_mem huoy (pair_subset_line o y (Or.inr rfl)) hpy)
      exact hynot2 (mem_line_right_of_mem (hEq ▸ pair_subset_line x y (Or.inl rfl)) hox)
    obtain ⟨w, hwup, hwox⟩ := hPC.2.1 o x y p hpxy u.1 ⟨huoy, hup⟩
    have hwX : w ∈ X := by
      by_contra hwH
      exact Set.eq_empty_iff_forall_notMem.mp hox_disj w ⟨hwox, Set.mem_univ w, hwH⟩
    have hemp : line u ⟨p, hpX⟩ ∩ line ⟨o, hoX⟩ ⟨x, hxX⟩ = ∅ := (hu u huoy).mp rfl
    exact Set.eq_empty_iff_forall_notMem.mp hemp ⟨w, hwX⟩ ⟨hwup, hwox⟩
  tfae_finish

end HorizonRegular

open Cardinal

section SteinerHorizon

variable {Y : Type u} [Liner Y]

/-- Claim 8.3.15 (spanning form): In a Steiner projective liner `Y`, if `H` is subsingleton,
`P` is a plane in `Y`, and `o, b ∈ P \ H`, `a ∈ P` are non-collinear, then every point of `P \ H`
lies on a line joining a point of `line o a \ H` and a point of `line o b \ H`. -/
lemma plane_sdiff_eq_lineUnion_of_isSteiner_subsingleton (hProj : IsProjective Y)
    (hS : IsSteiner Y) {H : Set Y} (hH : H.Subsingleton) {P : Set Y} (hP : IsPlane P)
    {o a b : Y} (hoP : o ∈ P) (haP : a ∈ P) (hbP : b ∈ P)
    (hoH : o ∉ H) (hbH : b ∉ H)
    (hoa : o ≠ a) (hboa : b ∉ line o a) :
    ∀ c ∈ P, c ∉ H → ∃ x ∈ line o a, x ∉ H ∧ ∃ y ∈ line o b, y ∉ H ∧ c ∈ line x y := by
  have hob : o ≠ b := fun h => hboa (h ▸ pair_subset_line o a (Or.inl rfl))
  have hoaP : line o a ⊆ P := hP.1 o hoP a haP
  have hobP : line o b ⊆ P := hP.1 o hoP b hbP
  intro c hcP hcH
  by_cases hcoa : c ∈ line o a
  · exact ⟨c, hcoa, hcH, o, pair_subset_line o b (Or.inl rfl), hoH,
      pair_subset_line c o (Or.inl rfl)⟩
  by_cases hcob : c ∈ line o b
  · exact ⟨o, pair_subset_line o a (Or.inl rfl), hoH, c, hcob, hcH,
      pair_subset_line o c (Or.inr rfl)⟩
  let μ : Y := midpoint hS o b
  have hμob : μ ∈ line o b := midpoint_mem_line hS o b
  have hμo : μ ≠ o := midpoint_ne_left hS hob
  have hμb : μ ≠ b := midpoint_ne_right hS hob
  have hbc : b ≠ c := fun h => hcob (h ▸ pair_subset_line o b (Or.inr rfl))
  have hμc : μ ≠ c := fun h => hcob (h ▸ hμob)
  obtain ⟨γ, hγbc, hγoa⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨b, c, hbc, rfl⟩ ⟨o, a, hoa, rfl⟩ (hP.1 b hbP c hcP) hoaP
  obtain ⟨δ, hδμc, hδoa⟩ := hProj.inter_nonempty_of_subset_plane hP
    ⟨μ, c, hμc, rfl⟩ ⟨o, a, hoa, rfl⟩ (hP.1 μ (hobP hμob) c hcP) hoaP
  have hγδ : γ ≠ δ := by
    intro hEq; subst hEq
    have hγc : γ ≠ c := fun h => hcoa (h ▸ hγoa)
    have hL1 : line b c = line γ c :=
      (line_eq_of_mem hγbc (pair_subset_line b c (Or.inr rfl)) hγc).symm
    have hL2 : line μ c = line γ c :=
      (line_eq_of_mem hδμc (pair_subset_line μ c (Or.inr rfl)) hγc).symm
    have hEqL : line o b = line γ c := by
      rw [← line_eq_of_mem (pair_subset_line o b (Or.inr rfl)) hμob hμb.symm,
        line_eq_of_mem (hL1 ▸ pair_subset_line b c (Or.inl rfl))
          (hL2 ▸ pair_subset_line μ c (Or.inl rfl)) hμb.symm]
    exact hcob (hEqL ▸ pair_subset_line γ c (Or.inr rfl))
  by_cases hγH : γ ∈ H
  · have hδnotH : δ ∉ H := fun h => hγδ (hH hγH h)
    have hμnotH : μ ∉ H := by
      intro hμH
      have hEq : μ = γ := hH hμH hγH
      have hμoa : μ ∈ line o a := hEq ▸ hγoa
      have hEqL : line o b = line o a :=
        (line_eq_of_mem (pair_subset_line o b (Or.inl rfl)) hμob hμo.symm).symm.trans
          (line_eq_of_mem (pair_subset_line o a (Or.inl rfl)) hμoa hμo.symm)
      exact hboa (hEqL ▸ pair_subset_line o b (Or.inr rfl))
    have hμδ : μ ≠ δ := by
      rintro rfl
      have hEqL : line o b = line o a :=
        (line_eq_of_mem (pair_subset_line o b (Or.inl rfl)) hμob hμo.symm).symm.trans
          (line_eq_of_mem (pair_subset_line o a (Or.inl rfl)) hδoa hμo.symm)
      exact hboa (hEqL ▸ pair_subset_line o b (Or.inr rfl))
    exact ⟨δ, hδoa, hδnotH, μ, hμob, hμnotH,
      (line_comm μ δ).subset (mem_line_right_of_mem hδμc hμδ)⟩
  · have hbγ : b ≠ γ := fun h => hboa (h ▸ hγoa)
    exact ⟨γ, hγoa, hγH, b, pair_subset_line o b (Or.inr rfl), hbH,
      (line_comm b γ).subset (mem_line_right_of_mem hγbc hbγ)⟩

/-- Claim 8.3.16: In a Steiner projective liner `Y`, if `H` is subsingleton, then `Y \ H`
is regular. -/
theorem isRegular_sdiff_of_isSteiner_subsingleton (hProj : IsProjective Y) (hS : IsSteiner Y)
    {H : Set Y} (hH : H.Subsingleton) : IsRegular (Set.univ \ H : Set Y) := by
  let X : Set Y := Set.univ \ H
  intro A hA o ho b hb
  refine Set.Subset.antisymm ?_ (lineUnion_line_subset_flatHull_insert ho)
  -- It suffices to show `lineUnion A (line o b)` is flat in `X`.
  suffices hflat : IsFlat (lineUnion A (line o b)) by
    refine flatHull_minimal hflat ?_
    rintro w (rfl | hw)
    · exact mem_lineUnion.mpr ⟨o, ho, w, pair_subset_line o w (Or.inr rfl),
        pair_subset_line o w (Or.inr rfl)⟩
    · exact mem_lineUnion.mpr ⟨w, hw, o, pair_subset_line o b (Or.inl rfl),
        pair_subset_line w o (Or.inl rfl)⟩
  intro a ha b' hb' c hc
  by_contra hcnot
  have hcnA : c ∉ A := fun h => hcnot (mem_lineUnion.mpr ⟨c, h, o,
    pair_subset_line o b (Or.inl rfl), pair_subset_line c o (Or.inl rfl)⟩)
  have hcnΛ : c ∉ line o b := fun h => hcnot (mem_lineUnion.mpr ⟨o, ho, c, h,
    pair_subset_line o c (Or.inr rfl)⟩)
  have hca : c ≠ a := fun h => hcnot (h ▸ ha)
  have hcb' : c ≠ b' := fun h => hcnot (h ▸ hb')
  have hab' : a ≠ b' := by
    rintro rfl; rw [line_self] at hc; exact hca hc
  -- At least one of `a, b'` is not in `A ∪ line o b`.
  have hnot_both : ¬ (a ∈ A ∪ line o b ∧ b' ∈ A ∪ line o b) := by
    rintro ⟨haU | haU, hbU | hbU⟩
    · exact hcnA (hA a haU b' hbU hc)
    · exact hcnot (mem_lineUnion.mpr ⟨a, haU, b', hbU, hc⟩)
    · exact hcnot (mem_lineUnion.mpr ⟨b', hbU, a, haU, (line_comm a b').subset hc⟩)
    · exact hcnΛ (isFlat_line o b a haU b' hbU hc)
  suffices hstep : ∀ a b' : X, a ∈ lineUnion A (line o b) → b' ∈ lineUnion A (line o b) →
      b' ∉ A → b' ∉ line o b → c ∈ line a b' → c ≠ a → c ≠ b' → a ≠ b' → False by
    by_cases hb'A : b' ∈ A
    · have haA : a ∉ A := fun h => hnot_both ⟨Or.inl h, Or.inl hb'A⟩
      have haΛ : a ∉ line o b := fun h => hnot_both ⟨Or.inr h, Or.inl hb'A⟩
      exact hstep b' a hb' ha haA haΛ ((line_comm a b').subset hc) hcb' hca hab'.symm
    · by_cases hb'Λ : b' ∈ line o b
      · have haA : a ∉ A := fun h => hnot_both ⟨Or.inl h, Or.inr hb'Λ⟩
        have haΛ : a ∉ line o b := fun h => hnot_both ⟨Or.inr h, Or.inr hb'Λ⟩
        exact hstep b' a hb' ha haA haΛ ((line_comm a b').subset hc) hcb' hca hab'.symm
      · exact hstep a b' ha hb' hb'A hb'Λ hc hca hcb' hab'
  clear ha hb' hc hca hcb' hab' hnot_both a b'
  intro a b' ha hb' hb'A hb'Λ hc hca hcb' hab'
  obtain ⟨α, hαA, u, huΛ, haαu⟩ := mem_lineUnion.mp ha
  obtain ⟨β, hβA, v, hvΛ, hb'βv⟩ := mem_lineUnion.mp hb'
  have hβo : β ≠ o := by
    rintro rfl
    exact hb'Λ (isFlat_line β b β (pair_subset_line β b (Or.inl rfl)) v hvΛ hb'βv)
  have hvo : v ≠ o := by
    rintro rfl
    exact hb'A (hA β hβA v ho hb'βv)
  have hbo : b ≠ o := fun h => hb (h ▸ ho)
  have hv_oa : v.1 ∉ line o.1 β.1 := by
    intro h
    have hvA : v ∈ A := hA o ho β hβA h
    have hEq : line o v = line o b :=
      line_eq_of_mem (pair_subset_line o b (Or.inl rfl)) hvΛ hvo.symm
    exact hb (hA o ho v hvA (hEq.symm.subset (pair_subset_line o b (Or.inr rfl))))
  let P₀ : Set Y := flatHull (insert v.1 (line o.1 β.1))
  have hP₀ : IsPlane P₀ :=
    isPlane_flatHull_insert ⟨o.1, β.1, fun h => hβo (Subtype.ext h.symm), rfl⟩ hv_oa
  have hoP₀ : o.1 ∈ P₀ :=
    subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inl rfl)))
  have hβP₀ : β.1 ∈ P₀ :=
    subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inr rfl)))
  have hvP₀ : v.1 ∈ P₀ := subset_flatHull _ (Set.mem_insert _ _)
  have hb'P₀ : b'.1 ∈ P₀ := hP₀.1 β.1 hβP₀ v.1 hvP₀ hb'βv
  have hΛP₀ : line o.1 b.1 ⊆ P₀ := by
    have hEq : line o.1 v.1 = line o.1 b.1 :=
      line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) hvΛ
        (fun h => hvo (Subtype.ext h.symm))
    exact hEq ▸ hP₀.1 o.1 hoP₀ v.1 hvP₀
  -- If `α.1 ∈ P₀`, then `c.1 ∈ P₀`,
  -- and `plane_sdiff_eq_lineUnion_of_isSteiner_subsingleton` finishes.
  by_cases hαP₀ : α.1 ∈ P₀
  · have haP₀ : a.1 ∈ P₀ := hP₀.1 α.1 hαP₀ u.1 (hΛP₀ huΛ) haαu
    have hcP₀ : c.1 ∈ P₀ := hP₀.1 a.1 haP₀ b'.1 hb'P₀ hc
    obtain ⟨x, hx, hxH, y, hy, hyH, hcxy⟩ :=
      plane_sdiff_eq_lineUnion_of_isSteiner_subsingleton hProj hS hH hP₀
        hoP₀ hβP₀ hvP₀ o.2.2 v.2.2 (fun h => hβo (Subtype.ext h.symm)) hv_oa c.1 hcP₀ c.2.2
    have hΛeq : line o.1 v.1 = line o.1 b.1 :=
      line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) hvΛ
        (fun h => hvo (Subtype.ext h.symm))
    exact hcnot (mem_lineUnion.mpr ⟨⟨x, Set.mem_univ x, hxH⟩, hA o ho β hβA hx,
      ⟨y, Set.mem_univ y, hyH⟩, hΛeq.subset hy, hcxy⟩)
  -- Otherwise `α.1 ∉ P₀`, so `P :=
  -- flatHull (insert α.1 (line o.1 β.1))` is a plane with `P ∩ X ⊆ A`.
  have hα_oβ : α.1 ∉ line o.1 β.1 := fun h => hαP₀ (subset_flatHull _ (Set.mem_insert_of_mem _ h))
  let P : Set Y := flatHull (insert α.1 (line o.1 β.1))
  have hP : IsPlane P :=
    isPlane_flatHull_insert ⟨o.1, β.1, fun h => hβo (Subtype.ext h.symm), rfl⟩ hα_oβ
  have hoP : o.1 ∈ P :=
    subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inl rfl)))
  have hβP : β.1 ∈ P :=
    subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inr rfl)))
  have hαP : α.1 ∈ P := subset_flatHull _ (Set.mem_insert _ _)
  have hPX_sub_A : ∀ w : X, w.1 ∈ P → w ∈ A := by
    intro w hwP
    obtain ⟨x, hx, hxH, y, hy, hyH, hwxy⟩ :=
      plane_sdiff_eq_lineUnion_of_isSteiner_subsingleton hProj hS hH hP
        hoP hβP hαP o.2.2 α.2.2 (fun h => hβo (Subtype.ext h.symm)) hα_oβ w.1 hwP w.2.2
    exact hA ⟨x, Set.mem_univ x, hxH⟩ (hA o ho β hβA hx)
      ⟨y, Set.mem_univ y, hyH⟩ (hA o ho α hαA hy) hwxy
  have hvP : v.1 ∉ P := by
    intro hv_in
    have hP₀P : P₀ ⊆ P := flatHull_minimal hP.1 (Set.insert_subset hv_in
      ((Set.subset_insert _ _).trans (subset_flatHull _)))
    have hRkY : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProj).1
    have hEq : P₀ = P := hRkY P₀ P hP₀.1 hP.1 hP₀P (hP₀.2.trans hP.2.symm) (by rw [hP₀.2]; simp)
    exact hαP₀ (hEq ▸ hαP)
  -- `S := flatHull (insert v.1 P)` has `P` as a hyperplane.
  let S : Set Y := flatHull (insert v.1 P)
  have hSflat : IsFlat S := isFlat_flatHull _
  have hPS : P ⊆ S := (Set.subset_insert _ _).trans (subset_flatHull _)
  have hvS : v.1 ∈ S := subset_flatHull _ (Set.mem_insert _ _)
  have hΛS : line o.1 b.1 ⊆ S := by
    have hEq : line o.1 v.1 = line o.1 b.1 :=
      line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) hvΛ
        (fun h => hvo (Subtype.ext h.symm))
    exact hEq ▸ hSflat o.1 (hPS hoP) v.1 hvS
  have hcS : c.1 ∈ S := by
    have haS : a.1 ∈ S := hSflat α.1 (hPS hαP) u.1 (hΛS huΛ) haαu
    have hb'S : b'.1 ∈ S := hSflat β.1 (hPS hβP) v.1 hvS hb'βv
    exact hSflat a.1 haS b'.1 hb'S hc
  have hP_hyp : IsHyperplane ((Subtype.val : S → Y) ⁻¹' P) Set.univ := by
    have hSproj : IsProjective S := hProj.subliner hSflat
    have hSrk : IsRanked S := (isRanked_and_hasExchange_of_isProjective hSproj).1
    refine (isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_preimage_of_isFlat hP.1)
      (Set.subset_univ _) (hSrk.isKRanked _)).mpr ?_
    refine le_antisymm ?_ ?_
    · have hspan : (Set.univ : Set S) ⊆
          flatHull (((Subtype.val : S → Y) ⁻¹' P) ∪ {(⟨v.1, hvS⟩ : S)}) := by
        intro w _
        have hflat' : IsFlat (Subtype.val ''
            flatHull (((Subtype.val : S → Y) ⁻¹' P) ∪ {(⟨v.1, hvS⟩ : S)}) : Set Y) := by
          rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ z hz
          have hzS : z ∈ S := hSflat x'.1 x'.2 y'.1 y'.2 hz
          exact ⟨⟨z, hzS⟩, isFlat_flatHull _ x' hx' y' hy' hz, rfl⟩
        have hsub : insert v.1 P ⊆ Subtype.val ''
            flatHull (((Subtype.val : S → Y) ⁻¹' P) ∪ {(⟨v.1, hvS⟩ : S)}) := by
          rintro z (rfl | hzP)
          · exact ⟨⟨v.1, hvS⟩, subset_flatHull _ (Or.inr rfl), rfl⟩
          · exact ⟨⟨z, hPS hzP⟩, subset_flatHull _ (Or.inl hzP), rfl⟩
        have hmem : w.1 ∈ Subtype.val ''
            flatHull (((Subtype.val : S → Y) ⁻¹' P) ∪ {(⟨v.1, hvS⟩ : S)}) :=
          flatHull_minimal hflat' hsub w.2
        obtain ⟨w', hw', hEq⟩ := hmem
        exact (Subtype.ext hEq) ▸ hw'
      exact (relRank_le_mk_of_subset hspan).trans (Cardinal.mk_singleton _).le
    · by_contra hlt; push Not at hlt
      have h0 : relRank ((Subtype.val : S → Y) ⁻¹' P) Set.univ = 0 :=
        le_antisymm (cardinal_le_nat_of_lt_succ (by simpa using hlt)) zero_le
      obtain ⟨C, hCspan, hCmk⟩ := exists_set_mk_eq_relRank ((Subtype.val : S → Y) ⁻¹' P) Set.univ
      have hCemp : C = ∅ := Set.isEmpty_coe_sort.mp (Cardinal.mk_eq_zero_iff.mp (hCmk.trans h0))
      rw [hCemp, Set.union_empty, flatHull_eq_self (isFlat_preimage_of_isFlat hP.1)] at hCspan
      exact hvP (hCspan (Set.mem_univ ⟨v.1, hvS⟩))
  -- Intersect `line v c` with `P` inside `S`.
  have hvc : v.1 ≠ c.1 := fun h => hcnΛ (Subtype.ext h.symm ▸ hvΛ)
  obtain ⟨γ', hγ'vc, hγ'P⟩ := line_inter_hyperplane_nonempty (hProj.subliner hSflat)
    ⟨⟨v.1, hvS⟩, ⟨c.1, hcS⟩, fun h => hvc (Subtype.mk.inj h), rfl⟩ hP_hyp
  by_cases hγ'H : γ'.1 ∈ H
  · -- Then `H = {γ'.1}`, so the third point `μ` of `line o v` is in `X`,
    -- and `line μ c ∩ P` gives `δ ∈ A`.
    let μ : Y := midpoint hS o.1 v.1
    have hμov : μ ∈ line o.1 v.1 := midpoint_mem_line hS o.1 v.1
    have hμo : μ ≠ o.1 := midpoint_ne_left hS (fun h => hvo (Subtype.ext h.symm))
    have hμv : μ ≠ v.1 := midpoint_ne_right hS (fun h => hvo (Subtype.ext h.symm))
    have hμS : μ ∈ S := hSflat o.1 (hPS hoP) v.1 hvS hμov
    have hμnotH : μ ∉ H := by
      intro hμH
      have hEq : μ = γ'.1 := hH hμH hγ'H
      have hμP : μ ∈ P := hEq ▸ hγ'P
      exact hvP (hP.1 o.1 hoP μ hμP (mem_line_right_of_mem hμov hμo.symm))
    have hμc : μ ≠ c.1 := by
      intro h
      have hEq : line o.1 v.1 = line o.1 b.1 :=
        line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) hvΛ
          (fun h' => hvo (Subtype.ext h'.symm))
      exact hcnΛ (hEq.subset (h ▸ hμov))
    obtain ⟨δ', hδ'μc, hδ'P⟩ := line_inter_hyperplane_nonempty (hProj.subliner hSflat)
      ⟨⟨μ, hμS⟩, ⟨c.1, hcS⟩, fun h => hμc (Subtype.mk.inj h), rfl⟩ hP_hyp
    have hδ'γ' : δ'.1 ≠ γ'.1 := by
      intro hEq
      have hγ'c : γ'.1 ≠ c.1 := fun h => c.2.2 (h ▸ hγ'H)
      have hL1 : line v.1 c.1 = line γ'.1 c.1 :=
        (line_eq_of_mem (X := Y) hγ'vc (pair_subset_line v.1 c.1 (Or.inr rfl)) hγ'c).symm
      have hL2 : line μ c.1 = line γ'.1 c.1 :=
        (line_eq_of_mem (X := Y) (hEq ▸ hδ'μc) (pair_subset_line μ c.1 (Or.inr rfl)) hγ'c).symm
      have hEqL : line o.1 v.1 = line γ'.1 c.1 := by
        rw [← line_eq_of_mem (pair_subset_line o.1 v.1 (Or.inr rfl)) hμov hμv.symm,
          line_eq_of_mem (hL1 ▸ pair_subset_line v.1 c.1 (Or.inl rfl))
            (hL2 ▸ pair_subset_line μ c.1 (Or.inl rfl)) hμv.symm]
      have hEq2 : line o.1 v.1 = line o.1 b.1 :=
        line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) hvΛ
          (fun h => hvo (Subtype.ext h.symm))
      exact hcnΛ ((hEqL.symm.trans hEq2).subset (pair_subset_line γ'.1 c.1 (Or.inr rfl)))
    have hδ'notH : δ'.1 ∉ H := fun h => hδ'γ' (hH h hγ'H)
    have hμδ' : μ ≠ δ'.1 := fun h => hvP (hP.1 o.1 hoP μ (h ▸ hδ'P)
      (mem_line_right_of_mem hμov hμo.symm))
    have hEq2 : line o.1 v.1 = line o.1 b.1 :=
      line_eq_of_mem (pair_subset_line o.1 b.1 (Or.inl rfl)) hvΛ
        (fun h => hvo (Subtype.ext h.symm))
    exact hcnot (mem_lineUnion.mpr ⟨⟨δ'.1, Set.mem_univ _, hδ'notH⟩,
      hPX_sub_A ⟨δ'.1, Set.mem_univ _, hδ'notH⟩ hδ'P,
      ⟨μ, Set.mem_univ μ, hμnotH⟩, hEq2.subset hμov,
      (line_comm μ δ'.1).subset (mem_line_right_of_mem (X := Y) hδ'μc hμδ')⟩)
  · have hvγ' : v.1 ≠ γ'.1 := fun h => hvP (h ▸ hγ'P)
    exact hcnot (mem_lineUnion.mpr ⟨⟨γ'.1, Set.mem_univ _, hγ'H⟩,
      hPX_sub_A ⟨γ'.1, Set.mem_univ _, hγ'H⟩ hγ'P, v, hvΛ,
      (line_comm v.1 γ'.1).subset (mem_line_right_of_mem (X := Y) hγ'vc hvγ')⟩)

/-- Theorem 8.3.14: Let `Y` be a Steiner projective completion of a liner `X`. Then `X` is
regular if and only if `Y \ X` has at most one point or `Y \ X` is a hyperplane in `Y`. -/
theorem isRegular_iff_subsingleton_or_isHyperplane_of_isSteiner {X : Set Y}
    (hPC : IsProjectiveCompletion X) (hS : IsSteiner Y) :
    IsRegular X ↔ (Set.univ \ X).Subsingleton ∨ IsHyperplane (Set.univ \ X) Set.univ := by
  let H : Set Y := Set.univ \ X
  have hProj : IsProjective Y := hPC.2.1
  have hMid : ∀ x y z : Y, x ≠ y → x ≠ z → y ≠ z →
      midpoint hS (midpoint hS x y) (midpoint hS x z) = midpoint hS y z :=
    ((projective_steiner_tfae hS).out 1 4).mp hProj
  constructor
  · intro hReg
    by_contra hNot
    push Not at hNot
    obtain ⟨hNotSub, hNotHyp⟩ := hNot
    -- Claim 8.3.17: `H` is flat in `Y`.
    have hHflat : IsFlat H := by
      by_contra hNotFlat
      unfold IsFlat at hNotFlat; push Not at hNotFlat
      obtain ⟨α, hαH, β, hβH, hnotSub⟩ := hNotFlat
      obtain ⟨γ, hγαβ, hγnotH⟩ := Set.not_subset.mp hnotSub
      have hγX : γ ∈ X := by
        by_contra h; exact hγnotH ⟨Set.mem_univ γ, h⟩
      have hαβ : α ≠ β := by
        rintro rfl; rw [line_self] at hγαβ; exact hγnotH (hγαβ ▸ hαH)
      have hγα : γ ≠ α := fun h => hγnotH (h ▸ hαH)
      have hγβ : γ ≠ β := fun h => hγnotH (h ▸ hβH)
      have hγ_eq : midpoint hS α β = γ := midpoint_eq_of_mem hS hγαβ hγα hγβ
      obtain ⟨o, honotH⟩ : ∃ o : Y, o ∉ flatHull H := by
        by_contra h; push Not at h; exact hPC.1.2 (Set.eq_univ_of_forall h)
      have hoX : o ∈ X := by
        by_contra h; exact honotH (subset_flatHull H ⟨Set.mem_univ o, h⟩)
      have hoα : o ≠ α := fun h => honotH (h ▸ subset_flatHull H hαH)
      have hoβ : o ≠ β := fun h => honotH (h ▸ subset_flatHull H hβH)
      have hoγ : o ≠ γ := fun h => honotH (h ▸ isFlat_flatHull H α (subset_flatHull H hαH)
        β (subset_flatHull H hβH) hγαβ)
      let a : Y := midpoint hS o α
      let b : Y := midpoint hS o β
      let c : Y := midpoint hS o γ
      have haX : a ∈ X := by
        by_contra h
        exact honotH (isFlat_flatHull H α (subset_flatHull H hαH) a
          (subset_flatHull H ⟨Set.mem_univ a, h⟩)
          (line_comm α a ▸ mem_line_left_of_mem' (midpoint_mem_line hS o α)
            (midpoint_ne_right hS hoα)))
      have hbX : b ∈ X := by
        by_contra h
        exact honotH (isFlat_flatHull H β (subset_flatHull H hβH) b
          (subset_flatHull H ⟨Set.mem_univ b, h⟩)
          (line_comm β b ▸ mem_line_left_of_mem' (midpoint_mem_line hS o β)
            (midpoint_ne_right hS hoβ)))
      have hcX : c ∈ X := by
        by_contra h
        exact honotH (isFlat_flatHull H γ
          (isFlat_flatHull H α (subset_flatHull H hαH) β (subset_flatHull H hβH) hγαβ) c
          (subset_flatHull H ⟨Set.mem_univ c, h⟩)
          (line_comm γ c ▸ mem_line_left_of_mem' (midpoint_mem_line hS o γ)
            (midpoint_ne_right hS hoγ)))
      have hab_eq : midpoint hS a b = γ := (hMid o α β hoα hoβ hαβ).trans hγ_eq
      have hγab : γ ∈ line a b := hab_eq ▸ midpoint_mem_line hS a b
      let o' : X := ⟨o, hoX⟩
      let a' : X := ⟨a, haX⟩
      let b' : X := ⟨b, hbX⟩
      let c' : X := ⟨c, hcX⟩
      let γ' : X := ⟨γ, hγX⟩
      have hoa_X : line o' a' = {o', a'} := by
        apply Set.Subset.antisymm _ (pair_subset_line o' a')
        intro w hw
        have hwY : w.1 ∈ line o α :=
          (line_eq_of_mem (pair_subset_line o α (Or.inl rfl)) (midpoint_mem_line hS o α)
            (midpoint_ne_left hS hoα).symm).subset hw
        rw [line_eq_triple_midpoint hS o α] at hwY
        rcases hwY with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact absurd (h ▸ w.2) hαH.2
        · exact Or.inr (Subtype.ext h)
      have hob_X : line o' b' = {o', b'} := by
        apply Set.Subset.antisymm _ (pair_subset_line o' b')
        intro w hw
        have hwY : w.1 ∈ line o β :=
          (line_eq_of_mem (pair_subset_line o β (Or.inl rfl)) (midpoint_mem_line hS o β)
            (midpoint_ne_left hS hoβ).symm).subset hw
        rw [line_eq_triple_midpoint hS o β] at hwY
        rcases hwY with h | h | h
        · exact Or.inl (Subtype.ext h)
        · exact absurd (h ▸ w.2) hβH.2
        · exact Or.inr (Subtype.ext h)
      have hb_not_oa : b' ∉ line o' a' := by
        intro h
        rw [hoa_X] at h; rcases h with h | h
        · exact midpoint_ne_left hS hoβ (congrArg Subtype.val h)
        · have hEq : α = β := by
            have := congrArg (midpoint hS o) (congrArg Subtype.val h)
            change midpoint hS o b = midpoint hS o a at this
            simp only [a, b, midpoint_invol] at this
            exact this.symm
          exact hαβ hEq
      have hc_in : c' ∈ flatHull (insert b' (line o' a')) := by
        have hγ_in : γ' ∈ flatHull (insert b' (line o' a')) :=
          isFlat_flatHull _ a' (subset_flatHull _ (Set.mem_insert_of_mem _
            (pair_subset_line o' a' (Or.inr rfl))))
            b' (subset_flatHull _ (Set.mem_insert _ _)) hγab
        exact isFlat_flatHull _ o' (subset_flatHull _ (Set.mem_insert_of_mem _
          (pair_subset_line o' a' (Or.inl rfl)))) γ' hγ_in (midpoint_mem_line hS o γ)
      rw [hReg (line o' a') (isFlat_line o' a') o' (pair_subset_line o' a' (Or.inl rfl))
        b' hb_not_oa, mem_lineUnion] at hc_in
      obtain ⟨x, hx, y, hy, hcxy⟩ := hc_in
      rw [hoa_X] at hx; rw [hob_X] at hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [line_self] at hcxy
        exact midpoint_ne_left hS hoγ (congrArg Subtype.val hcxy)
      · rw [hob_X] at hcxy; rcases hcxy with h | h
        · exact midpoint_ne_left hS hoγ (congrArg Subtype.val h)
        · have hEq : γ = β := by
            have := congrArg (midpoint hS o) (congrArg Subtype.val h)
            change midpoint hS o c = midpoint hS o b at this
            simp only [c, b, midpoint_invol] at this
            exact this
          exact hγβ hEq
      · rw [line_comm, hoa_X] at hcxy; rcases hcxy with h | h
        · exact midpoint_ne_left hS hoγ (congrArg Subtype.val h)
        · have hEq : γ = α := by
            have := congrArg (midpoint hS o) (congrArg Subtype.val h)
            change midpoint hS o c = midpoint hS o a at this
            simp only [c, a, midpoint_invol] at this
            exact this
          exact hγα hEq
      · have hcY : c ∈ ({a, b, γ} : Set Y) := by
          rw [← hab_eq, ← line_eq_triple_midpoint hS a b]; exact hcxy
        rcases hcY with h | h | h
        · have hEq : γ = α := by
            have := congrArg (midpoint hS o) h
            simpa only [c, a, midpoint_invol] using this
          exact hγα hEq
        · have hEq : γ = β := by
            have := congrArg (midpoint hS o) h
            simpa only [c, b, midpoint_invol] using this
          exact hγβ hEq
        · exact midpoint_ne_right hS hoγ h
    -- Now `H` is flat, not subsingleton, and not a hyperplane.
    obtain ⟨u, huH, a₁, ha₁H, hua₁⟩ := hNotSub
    obtain ⟨o, honotH⟩ : ∃ o : Y, o ∉ H := by
      by_contra h; push Not at h
      exact hPC.1.2 (flatHull_eq_self hHflat ▸ Set.eq_univ_of_forall h)
    have hoX : o ∈ X := by
      by_contra h; exact honotH ⟨Set.mem_univ o, h⟩
    have hHo_ne : flatHull (insert o H) ≠ Set.univ := by
      intro hEq
      have hHss : H ⊂ Set.univ :=
        Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ H, by
          rw [← flatHull_eq_self hHflat]; exact hPC.1.2⟩
      apply hNotHyp ⟨hHflat, isFlat_univ, hHss, fun C hC hHC _ => ?_⟩
      by_cases hCH : C = H
      · exact Or.inl hCH
      · right
        obtain ⟨x, hxC, hxnotH⟩ : ∃ x ∈ C, x ∉ H := by
          by_contra h; push Not at h; exact hCH (Set.Subset.antisymm h hHC)
        have hEx := (isRanked_and_hasExchange_of_isProjective hProj).2
        have ho_in : o ∈ flatHull (insert x H) :=
          hEx H hHflat o honotH x (hEq ▸ Set.mem_univ x) hxnotH
        exact Set.eq_univ_of_univ_subset (hEq ▸ flatHull_minimal hC
          (Set.insert_subset (flatHull_minimal hC (Set.insert_subset hxC hHC) ho_in) hHC))
    obtain ⟨a₂, ha₂not⟩ : ∃ a₂ : Y, a₂ ∉ flatHull (insert o H) := by
      by_contra h; push Not at h; exact hHo_ne (Set.eq_univ_of_forall h)
    have ha₂X : a₂ ∈ X := by
      by_contra h; exact ha₂not (subset_flatHull _ (Set.mem_insert_of_mem o ⟨Set.mem_univ a₂, h⟩))
    have hou : o ≠ u := fun h => honotH (h ▸ huH)
    have ha₁a₂ : a₁ ≠ a₂ := fun h => ha₂not (h ▸ subset_flatHull _ (Set.mem_insert_of_mem o ha₁H))
    let v : Y := midpoint hS o u
    let a₃ : Y := midpoint hS a₁ a₂
    have hvX : v ∈ X := by
      by_contra hvH
      exact honotH (hHflat u huH v ⟨Set.mem_univ v, hvH⟩
        (line_comm u v ▸ mem_line_left_of_mem' (midpoint_mem_line hS o u)
          (midpoint_ne_right hS hou)))
    have ha₃not : a₃ ∉ flatHull (insert o H) := fun h =>
      ha₂not (isFlat_flatHull _ a₁ (subset_flatHull _ (Set.mem_insert_of_mem o ha₁H)) a₃ h
        (mem_line_right_of_mem (midpoint_mem_line hS a₁ a₂) (midpoint_ne_left hS ha₁a₂).symm))
    have ha₃X : a₃ ∈ X := by
      by_contra h; exact ha₃not (subset_flatHull _ (Set.mem_insert_of_mem o ⟨Set.mem_univ a₃, h⟩))
    have hva₁ : v ≠ a₁ := fun h => ha₁H.2 (h ▸ hvX)
    have hva₂ : v ≠ a₂ := fun h => ha₂not (h ▸ isFlat_flatHull _ o
      (subset_flatHull _ (Set.mem_insert o H)) u
      (subset_flatHull _ (Set.mem_insert_of_mem o huH)) (midpoint_mem_line hS o u))
    let c₁ : Y := midpoint hS v a₁
    let c₂ : Y := midpoint hS v a₂
    have hc₁X : c₁ ∈ X := by
      by_contra h
      exact (hHflat a₁ ha₁H c₁ ⟨Set.mem_univ c₁, h⟩
        (line_comm a₁ c₁ ▸ mem_line_left_of_mem' (midpoint_mem_line hS v a₁)
          (midpoint_ne_right hS hva₁))).2 hvX
    have hc₂not : c₂ ∉ flatHull (insert o H) := fun h =>
      ha₂not (isFlat_flatHull _ v (isFlat_flatHull _ o (subset_flatHull _ (Set.mem_insert o H))
        u (subset_flatHull _ (Set.mem_insert_of_mem o huH)) (midpoint_mem_line hS o u)) c₂ h
        (mem_line_right_of_mem (midpoint_mem_line hS v a₂) (midpoint_ne_left hS hva₂).symm))
    have hc₂X : c₂ ∈ X := by
      by_contra h; exact hc₂not (subset_flatHull _ (Set.mem_insert_of_mem o ⟨Set.mem_univ c₂, h⟩))
    -- Claim 8.3.18 in one line: `midpoint hS c₁ c₂ = a₃`.
    have hc₁c₂ : midpoint hS c₁ c₂ = a₃ := hMid v a₁ a₂ hva₁ hva₂ ha₁a₂
    have hc₁_a₃c₂ : c₁ ∈ line a₃ c₂ := by
      have hne : c₁ ≠ c₂ := by
        intro hEq
        have := congrArg (midpoint hS v) hEq
        rw [midpoint_invol, midpoint_invol] at this
        exact ha₁a₂ this
      have hmem : a₃ ∈ line c₁ c₂ := hc₁c₂ ▸ midpoint_mem_line hS c₁ c₂
      exact mem_line_left_of_mem' hmem (hc₁c₂ ▸ midpoint_ne_right hS hne)
    let A_Y : Set Y := flatHull ({o, a₂, a₃} : Set Y)
    let A : Set X := (Subtype.val : X → Y) ⁻¹' A_Y
    have hAflat : IsFlat A := isFlat_preimage_of_isFlat (isFlat_flatHull _)
    have ha₁AY : a₁ ∈ A_Y :=
      isFlat_flatHull _ a₂ (subset_flatHull _ (Or.inr (Or.inl rfl)))
        a₃ (subset_flatHull _ (Or.inr (Or.inr rfl)))
        (line_comm a₃ a₂ ▸ mem_line_left_of_mem' (midpoint_mem_line hS a₁ a₂)
          (midpoint_ne_right hS ha₁a₂))
    have hvnotAY : v ∉ A_Y := by
      intro hvAY
      have huAY : u ∈ A_Y :=
        isFlat_flatHull _ o (subset_flatHull _ (Or.inl rfl)) v hvAY
          (mem_line_right_of_mem (midpoint_mem_line hS o u) (midpoint_ne_left hS hou).symm)
      have hA_eq : A_Y = flatHull (insert a₂ (line o a₁)) := by
        apply Set.Subset.antisymm
        · refine flatHull_minimal (isFlat_flatHull _) ?_
          rintro w (rfl | rfl | rfl)
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line w a₁ (Or.inl rfl)))
          · exact subset_flatHull _ (Set.mem_insert _ _)
          · exact isFlat_flatHull _ a₁
              (subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line o a₁ (Or.inr rfl))))
              a₂ (subset_flatHull _ (Set.mem_insert _ _)) (midpoint_mem_line hS a₁ a₂)
        · exact flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
            (subset_flatHull _ (Or.inr (Or.inl rfl)))
            (isFlat_flatHull _ o (subset_flatHull _ (Or.inl rfl)) a₁ ha₁AY))
      have hunot_oa₁ : u ∉ line o a₁ := by
        intro h
        exact honotH (hHflat a₁ ha₁H u huH
          (line_comm a₁ u ▸ mem_line_left_of_mem' h hua₁))
      have ha₂_in : a₂ ∈ flatHull (insert u (line o a₁)) :=
        (isRanked_and_hasExchange_of_isProjective hProj).2 (line o a₁) (isFlat_line o a₁)
          a₂ (fun h => ha₂not (isFlat_flatHull _ o (subset_flatHull _ (Set.mem_insert o H))
            a₁ (subset_flatHull _ (Set.mem_insert_of_mem o ha₁H)) h))
          u (hA_eq ▸ huAY) hunot_oa₁
      have hsub : flatHull (insert u (line o a₁)) ⊆ flatHull (insert o H) :=
        flatHull_minimal (isFlat_flatHull _) (Set.insert_subset
          (subset_flatHull _ (Set.mem_insert_of_mem o huH))
          (isFlat_flatHull _ o (subset_flatHull _ (Set.mem_insert o H))
            a₁ (subset_flatHull _ (Set.mem_insert_of_mem o ha₁H))))
      exact ha₂not (hsub ha₂_in)
    let o' : X := ⟨o, hoX⟩
    let v' : X := ⟨v, hvX⟩
    let a₂' : X := ⟨a₂, ha₂X⟩
    let a₃' : X := ⟨a₃, ha₃X⟩
    let c₁' : X := ⟨c₁, hc₁X⟩
    let c₂' : X := ⟨c₂, hc₂X⟩
    have ho'A : o' ∈ A := subset_flatHull _ (Or.inl rfl)
    have ha₂'A : a₂' ∈ A := subset_flatHull _ (Or.inr (Or.inl rfl))
    have ha₃'A : a₃' ∈ A := subset_flatHull _ (Or.inr (Or.inr rfl))
    have hc₁_in : c₁' ∈ flatHull (insert v' A) := by
      have hc₂_in : c₂' ∈ flatHull (insert v' A) :=
        isFlat_flatHull _ v' (subset_flatHull _ (Set.mem_insert _ _))
          a₂' (subset_flatHull _ (Set.mem_insert_of_mem _ ha₂'A)) (midpoint_mem_line hS v a₂)
      exact isFlat_flatHull _ a₃' (subset_flatHull _ (Set.mem_insert_of_mem _ ha₃'A))
        c₂' hc₂_in hc₁_a₃c₂
    rw [hReg A hAflat o' ho'A v' hvnotAY, mem_lineUnion] at hc₁_in
    obtain ⟨a', ha'A, lam', hlam', hc₁_alam⟩ := hc₁_in
    have hov_X : line o' v' = {o', v'} := by
      apply Set.Subset.antisymm _ (pair_subset_line o' v')
      intro w hw
      have hwY : w.1 ∈ line o u :=
        (line_eq_of_mem (pair_subset_line o u (Or.inl rfl)) (midpoint_mem_line hS o u)
          (midpoint_ne_left hS hou).symm).subset hw
      rw [line_eq_triple_midpoint hS o u] at hwY
      rcases hwY with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact absurd (h ▸ w.2) huH.2
      · exact Or.inr (Subtype.ext h)
    rw [hov_X] at hlam'
    rcases hlam' with rfl | rfl
    · have hc₁AY : c₁ ∈ A_Y :=
      isFlat_flatHull _ a'.1 ha'A o (subset_flatHull _ (Or.inl rfl)) hc₁_alam
      exact hvnotAY (isFlat_flatHull _ a₁ ha₁AY c₁ hc₁AY
        (line_comm a₁ c₁ ▸ mem_line_left_of_mem' (midpoint_mem_line hS v a₁)
          (midpoint_ne_right hS hva₁)))
    · have ha'_vc₁ : a'.1 ∈ line v a₁ := by
        have hvc₁ : v ≠ c₁ := (midpoint_ne_left hS hva₁).symm
        have hEq : line v c₁ = line v a₁ :=
          line_eq_of_mem (pair_subset_line v a₁ (Or.inl rfl)) (midpoint_mem_line hS v a₁) hvc₁
        exact hEq ▸ line_comm c₁ v ▸ mem_line_left_of_mem' (X := Y) hc₁_alam hvc₁.symm
      rw [line_eq_triple_midpoint hS v a₁] at ha'_vc₁
      rcases ha'_vc₁ with h | h | h
      · exact hvnotAY (h ▸ ha'A)
      · exact ha₁H.2 (h ▸ a'.2)
      · change a'.1 = c₁ at h
        exact hvnotAY (isFlat_flatHull _ a₁ ha₁AY c₁ (h ▸ ha'A)
          (line_comm a₁ c₁ ▸ mem_line_left_of_mem' (midpoint_mem_line hS v a₁)
            (midpoint_ne_right hS hva₁)))
  · rintro (hSub | hHyp)
    · have hReg' : IsRegular (Set.univ \ H : Set Y) :=
        isRegular_sdiff_of_isSteiner_subsingleton hProj hS hSub
      have hEq : (Set.univ : Set Y) \ H = X := by ext y; simp [H]
      let e : LinerEquiv (Set.univ \ H : Set Y) X :=
        { toFun := fun p => ⟨p.1, hEq.subset p.2⟩
          invFun := fun p => ⟨p.1, hEq.symm.subset p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := Iff.rfl }
      exact (regularity_invariance e 0).1.mp hReg'
    · have h : IsAffine X ∧ IsRegular X :=
        ((isAffine_tfae_of_isProjectiveCompletion hPC).out 3 1).mp hHyp
      exact h.2

end SteinerHorizon

end Liner
