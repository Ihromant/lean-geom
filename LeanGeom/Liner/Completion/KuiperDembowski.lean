import LeanGeom.Liner.Completion.Existence

/-!
# The Kuiper–Dembowski Classification of Finite Proclus Planes (Chapter 8, §8.5)

- Theorem 8.5.1 (`kuiper_dembowski`)
- Theorem 8.5.2 (`mk_line_le_one_add_of_isProclus`)
-/

open Cardinal

namespace Liner

section KuiperDembowski

variable {X : Type u} [Liner X]

/-- **Theorem 8.5.1** (Kuiper–Dembowski, 1962).
Every finite Proclus plane `X` is isomorphic to `P \ H` for a projective plane `P` and a proflat
set `H ⊆ P` of rank `≤ 2`, where `H` is one of:
1. the empty set (`X` is a projective plane),
2. a singleton (`X` is a punctured projective plane),
3. a line (`X` is an affine plane), or
4. a line with a removed point (`X` is an affine plane with an attached point at infinity). -/
theorem kuiper_dembowski [Finite X] (hProcl : IsProclus X) (hPlane : IsPlaneLiner X) :
    ∃ (P : Type u) (_ : Liner P) (H : Set P),
      IsProjective P ∧ IsPlaneLiner P ∧ IsProflat H ∧ rank H ≤ 2 ∧
      Nonempty (LinerEquiv X (Set.univ \ H : Set P)) ∧
      (H = ∅ ∨
       (∃ p : P, H = {p}) ∨
       IsLine H ∨
       (∃ L : Set P, ∃ o ∈ L, IsLine L ∧ H = L \ {o})) := by
  by_cases hProj : IsProjective X
  · -- Case 1: `X` is already a projective plane (`H = ∅`).
    refine ⟨X, inferInstance, ∅, hProj, hPlane,
      isProflat_of_isFlat isFlat_empty, ?_, ?_, Or.inl rfl⟩
    · rw [rank_empty]; exact zero_le
    · exact ⟨{
        toFun := fun x => ⟨x, Set.mem_univ x, Set.notMem_empty x⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_L_iff := Iff.rfl
      }⟩
  · by_cases h3 : IsLong X 3
    · -- Case 2: `X` is a non-projective 3-long finite Proclus plane.
      have ⟨hPA, h3PR⟩ : IsProaffine X ∧ IsKProregular X 3 :=
        ((proclus_tfae (X := X)).out 1 2).mp hProcl
      have h3reg : IsKRegular X 3 :=
        (isKRegular_iff_isKProregular_of_isLong_three h3 3).mpr h3PR
      have hReg : IsRegular X := isRegular_iff_isKRegular_rank_univ.mpr (hPlane ▸ h3reg)
      -- By Theorem 8.4.6, `X` has a projective completion `Y`.
      obtain ⟨Y, instY, S, ⟨e⟩, hPC⟩ :=
        hasProjectiveCompletion_of_finite_proaffine_regular hProj hPA hReg
      have hProjY : IsProjective Y := hPC.2.1
      have h3S : IsLong S 3 := by
        intro L hL
        have hmk : #(e.symm '' L) = #L := Cardinal.mk_image_eq e.symm.injective
        exact hmk ▸ h3 _ ((e.symm.isLine_image_iff L).mpr hL)
      have hProclS : IsProclus S := ((parallelity_invariance e 0).2.2.2.2.2.2.1).mp hProcl
      have hNotProjS : ¬ IsProjective S :=
        fun h => hProj ((parallelity_invariance e 0).1.mpr h)
      -- By Corollary 8.3.9, `rank Y = rank S = 3`, so `Y` is a projective plane.
      have hrkS : rank (Set.univ : Set S) = 3 := by
        have h := e.rank_image (Set.univ : Set X)
        rw [Set.image_univ, e.surjective.range_eq] at h
        exact h.trans hPlane
      have hPlaneY : IsPlaneLiner Y :=
        (rank_eq_of_isProjectiveCompletion hPC h3S).symm.trans hrkS
      let H : Set Y := Set.univ \ S
      -- By Theorem 8.3.6, `H` is proflat in `Y`.
      have hProflatH : IsProflat H :=
        ((isProclus_tfae_of_isProjectiveCompletion hPC).out 1 3).mp hProclS
      -- Since `flatHull H ≠ univ` and `Y` is ranked of rank 3, `rank H ≤ 2`.
      have hRkY : IsRanked Y := (isRanked_and_hasExchange_of_isProjective hProjY).1
      have hrkH_lt3 : rank H < 3 := by
        by_contra hge; push Not at hge
        have hEq3 : rank (flatHull H) = 3 := by
          rw [rank_flatHull]
          exact le_antisymm (hPlaneY ▸ rank_mono (Set.subset_univ _)) hge
        exact hPC.1.2 (hRkY (flatHull H) Set.univ (isFlat_flatHull H) isFlat_univ
          (Set.subset_univ _) (hEq3.trans hPlaneY.symm) (by rw [hEq3]; simp))
      have hrkH_le2 : rank H ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hrkH_lt3)
      -- Since `S` is not projective, `H` is nonempty, so `rank H ≥ 1`.
      have hHne : H.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hSuniv : S = Set.univ := Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp hemp)
        let eSY : LinerEquiv S Y :=
          { toFun := Subtype.val
            invFun := fun y => ⟨y, hSuniv ▸ Set.mem_univ y⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_L_iff := Iff.rfl }
        exact hNotProjS ((parallelity_invariance eSY 0).1.mpr hProjY)
      have hrkH_pos : (1 : Cardinal.{u}) ≤ rank H := by
        obtain ⟨p, hp⟩ := hHne
        calc (1 : Cardinal.{u}) = rank ({p} : Set Y) := (rank_singleton p).symm
          _ ≤ rank H := rank_mono (Set.singleton_subset_iff.mpr hp)
      have hEqS : (Set.univ : Set Y) \ H = S := by ext y; simp [H]
      let eSH : LinerEquiv X (Set.univ \ H : Set Y) :=
        { toFun := fun x => ⟨(e x).1, hEqS.symm.subset (e x).2⟩
          invFun := fun p => e.symm ⟨p.1, hEqS.subset p.2⟩
          left_inv := fun x => e.symm_apply_apply x
          right_inv := fun p =>
            Subtype.ext (congrArg (Subtype.val : S → Y) (e.apply_symm_apply ⟨p.1, hEqS.subset p.2⟩))
          map_L_iff := e.map_L_iff }
      refine ⟨Y, instY, H, hProjY, hPlaneY, hProflatH, hrkH_le2, ⟨eSH⟩, ?_⟩
      -- Analyze `rank H ∈ {1, 2}`.
      have hfin : rank H < ℵ₀ := lt_of_le_of_lt hrkH_le2 (by norm_num)
      obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
      have hn12 : n = 1 ∨ n = 2 := by
        have h1 : 1 ≤ n := by rw [hn] at hrkH_pos; exact_mod_cast hrkH_pos
        have h2 : n ≤ 2 := by rw [hn] at hrkH_le2; exact_mod_cast hrkH_le2
        omega
      rcases hn12 with rfl | rfl
      · -- `rank H = 1`: `H` is a singleton.
        obtain ⟨p, hp⟩ := hHne
        right; left; refine ⟨p, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hp)⟩
        intro q hq
        by_contra hqp
        have h2 : (2 : Cardinal.{u}) ≤ rank H := by
          have hL : IsLine (line p q) := ⟨p, q, Ne.symm hqp, rfl⟩
          calc (2 : Cardinal.{u}) = rank (line p q) :=
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2.symm
            _ = rank ({p, q} : Set Y) := by rw [← flatHull_pair, rank_flatHull]
            _ ≤ rank H := rank_mono (Set.pair_subset hp hq)
        rw [hn] at h2; norm_num at h2
      · -- `rank H = 2`: `flatHull H` is a line.
        have hLineFH : IsLine (flatHull H) :=
          (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_flatHull H,
            by rw [rank_flatHull, hn]; simp⟩
        by_cases hFlatH : IsFlat H
        · right; right; left
          rwa [flatHull_eq_self hFlatH] at hLineFH
        · right; right; right
          have hss : H ⊂ flatHull H :=
            Set.ssubset_iff_subset_ne.mpr
              ⟨subset_flatHull H, fun h => hFlatH (h ▸ isFlat_flatHull H)⟩
          obtain ⟨o, hoFH, hoH⟩ := Set.exists_of_ssubset hss
          obtain ⟨p, hp⟩ := hHne
          obtain ⟨q, hq, hqp⟩ : ∃ q ∈ H, q ≠ p := by
            by_contra hall; push Not at hall
            have hle : rank H ≤ 1 :=
              (rank_mono (fun q hq => Set.mem_singleton_iff.mpr (hall q hq))).trans
                (rank_singleton p).le
            rw [hn] at hle; norm_num at hle
          have hLpq : line p q = flatHull H :=
            hLineFH.line_eq (subset_flatHull H hp) (subset_flatHull H hq) hqp.symm
          refine ⟨flatHull H, o, hoFH, hLineFH, Set.Subset.antisymm ?_ ?_⟩
          · intro x hx
            exact ⟨subset_flatHull H hx, fun hxo => hoH (hxo ▸ hx)⟩
          · intro x ⟨hxFH, hxo⟩
            by_contra hxH
            exact hxo (hProflatH p hp q hq ⟨hLpq.symm ▸ hxFH, hxH⟩ ⟨hLpq.symm ▸ hoFH, hoH⟩)
    · -- Case 3: `X` is a non-projective Proclus plane that is not 3-long.
      obtain ⟨_, _, H, hHcard, _, ⟨e⟩⟩ :=
        small_proclus_plane_structure hProcl hPlane hProj h3
      let := fanoLiner.{u}
      have hProflatH : IsProflat H := by
        intro a ha b hb u hu v hv
        by_contra huv
        have hab : a ≠ b := by
          rintro rfl; rw [line_self] at hu hv; exact huv (hu.1.trans hv.1.symm)
        have hL3 : #(line a b) = 3 := fano_isSteiner.mk_line ⟨a, b, hab, rfl⟩
        have h4 : ({a, b, u, v} : Set FanoPt.{u}) ⊆ line a b := by
          rintro w (rfl | rfl | rfl | rfl)
          · exact pair_subset_line w b (Or.inl rfl)
          · exact pair_subset_line a w (Or.inr rfl)
          · exact hu.1
          · exact hv.1
        have hau : a ≠ u := fun h => hu.2 (h ▸ ha)
        have hav : a ≠ v := fun h => hv.2 (h ▸ ha)
        have hbu : b ≠ u := fun h => hu.2 (h ▸ hb)
        have hbv : b ≠ v := fun h => hv.2 (h ▸ hb)
        have h4le3 : (4 : Cardinal.{u}) ≤ 3 :=
          mk_quad_eq_four hab hau hav hbu hbv huv ▸
            (Cardinal.mk_le_mk_of_subset h4).trans hL3.le
        exact absurd h4le3 (by norm_num)
      have hrkH_le2 : rank H ≤ 2 := by
        calc rank H ≤ #H := rank_le_mk H
          _ ≤ 2 := by rcases hHcard with h1 | h2 <;> [rw [h1]; rw [h2]]; norm_num
      refine ⟨FanoPt.{u}, fanoLiner.{u}, H, fano_isProjective, fano_isPlaneLiner,
        hProflatH, hrkH_le2, ⟨e⟩, ?_⟩
      rcases hHcard with h1 | h2
      · right; left
        have hsub : H.Subsingleton := by
          have : Subsingleton H := Cardinal.le_one_iff_subsingleton.mp h1.le
          exact fun a ha b hb => congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : H) ⟨b, hb⟩)
        have hne : H.Nonempty :=
          Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (h1 ▸ one_ne_zero))
        obtain ⟨p, hp⟩ := hne
        exact ⟨p, Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => hsub hq hp⟩⟩
      · right; right; right
        obtain ⟨p, q, hpq, rfl⟩ :=
          exists_pair_eq_of_two_le_mk_lt_three h2.ge (h2.symm ▸ by norm_num)
        have hL : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
        have hL3 : #(line p q) = 3 := fano_isSteiner.mk_line hL
        obtain ⟨o, hoL, hop, hoq⟩ := exists_third_ne_of_two_lt_mk (by rw [hL3]; norm_num) p q
        refine ⟨line p q, o, hoL, hL, Set.Subset.antisymm ?_ ?_⟩
        · intro x hx
          exact ⟨pair_subset_line p q hx, fun hxo => by
            rcases hx with rfl | rfl
            · exact hop hxo.symm
            · exact hoq hxo.symm⟩
        · intro x ⟨hxL, hxo⟩
          by_contra hxH
          have hoH : o ∉ ({p, q} : Set FanoPt.{u}) := by
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hop, hoq⟩
          exact hxo (hProflatH p (Or.inl rfl) q (Or.inr rfl) ⟨hxL, hxH⟩ ⟨hoL, hoH⟩)

/-- **Theorem 8.5.2**.
For any lines `L, Λ` in a 3-long Proclus liner `X`, `#L ≤ 1 + #Λ`. -/
theorem mk_line_le_one_add_of_isProclus (h3 : IsLong X 3) (hProcl : IsProclus X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) :
    #L ≤ 1 + #Λ := by
  have hPA : IsProaffine X := isProaffine_of_isProclus hProcl
  by_contra hgt
  push Not at hgt
  -- By Corollary 3.3.28, `#L ≤ #Λ + 2`.
  have hle2 : #L ≤ #Λ + 2 :=
    mk_line_le_add_two_of_isLong_three_and_isProaffine h3 hPA hL hΛ
  -- Since `1 + #Λ < #L ≤ #Λ + 2`, `#Λ` must be finite.
  have hfinΛ : #Λ < ℵ₀ := by
    by_contra hinf
    push Not at hinf
    have h1 : 1 + #Λ = #Λ := Cardinal.add_eq_right hinf (le_trans (by norm_num) hinf)
    have h2 : #Λ + 2 = #Λ := Cardinal.add_eq_left hinf (le_trans (by norm_num) hinf)
    rw [h1] at hgt; rw [h2] at hle2
    exact not_lt_of_ge hle2 hgt
  obtain ⟨l, hl⟩ := Cardinal.lt_aleph0.mp hfinΛ
  have hl3 : 3 ≤ l := by
    have := h3 Λ hΛ; rw [hl] at this; exact_mod_cast this
  have hL_eq : #L = ((l + 2 : ℕ) : Cardinal.{u}) := by
    have hfinL : #L < ℵ₀ :=
      lt_of_le_of_lt hle2 (by rw [hl]; exact_mod_cast natCast_lt_aleph0 (n := l + 2))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfinL
    rw [hl, hm] at hgt hle2
    have hgt' : 1 + l < m := by exact_mod_cast hgt
    have hle2' : m ≤ l + 2 := by exact_mod_cast hle2
    have : m = l + 2 := by omega
    rw [hm, this]
  -- Pick `a ∈ Λ` and `b ∈ L \ {a}`, and form `L₁ := line a b`.
  obtain ⟨a, haΛ, _⟩ := hΛ.exists_two_ne
  obtain ⟨b, hbL, hba⟩ := hL.exists_ne a
  let L₁ : Set X := line a b
  have hL₁ : IsLine L₁ := ⟨a, b, hba.symm, rfl⟩
  have hL₁_ne_L : L₁ ≠ L := by
    intro h
    have hL₁_le_Λ : #L₁ ≤ #Λ + 1 := by
      by_cases hEq : L₁ = Λ
      · rw [hEq]; exact le_self_add
      · exact (mk_line_of_inter_of_isProaffine_or_isProjective hL₁ hΛ
          ⟨a, pair_subset_line a b (Or.inl rfl), haΛ⟩
          (flatHull_union_ne_union_of_isLong_three h3 hL₁ hΛ hEq)).1 hPA
    rw [h, hL_eq, hl] at hL₁_le_Λ
    have : l + 2 ≤ l + 1 := by exact_mod_cast hL₁_le_Λ
    omega
  have haL : a ∉ L := fun ha => hL₁_ne_L (hL.line_eq ha hbL hba.symm)
  -- By Proposition 3.3.24, `#L ≤ #L₁ + 1 ≤ #Λ + 2`, so `#L₁ = l + 1`.
  have hL_le_L₁ : #L ≤ #L₁ + 1 :=
    (mk_line_of_inter_of_isProaffine_or_isProjective hL hL₁
      ⟨b, hbL, pair_subset_line a b (Or.inr rfl)⟩
      (flatHull_union_ne_union_of_isLong_three h3 hL hL₁ hL₁_ne_L.symm)).1 hPA
  have hL₁_le_Λ : #L₁ ≤ #Λ + 1 := by
    by_cases hEq : L₁ = Λ
    · rw [hEq]; exact le_self_add
    · exact (mk_line_of_inter_of_isProaffine_or_isProjective hL₁ hΛ
        ⟨a, pair_subset_line a b (Or.inl rfl), haΛ⟩
        (flatHull_union_ne_union_of_isLong_three h3 hL₁ hΛ hEq)).1 hPA
  have hL₁_eq : #L₁ = ((l + 1 : ℕ) : Cardinal.{u}) := by
    have hfinL₁ : #L₁ < ℵ₀ :=
      lt_of_le_of_lt hL₁_le_Λ (by rw [hl]; exact_mod_cast natCast_lt_aleph0 (n := l + 1))
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfinL₁
    rw [hk, hL_eq] at hL_le_L₁
    rw [hk, hl] at hL₁_le_Λ
    have h1 : l + 2 ≤ k + 1 := by exact_mod_cast hL_le_L₁
    have h2 : k ≤ l + 1 := by exact_mod_cast hL₁_le_Λ
    have : k = l + 1 := by omega
    rw [hk, this]
  -- Consider the plane `P₀ := flatHull (insert a L)`.
  let P₀ : Set X := flatHull (insert a L)
  have hP₀_plane : IsPlane P₀ := isPlane_flatHull_insert hL haL
  have hP₀_flat : IsFlat P₀ := hP₀_plane.1
  have hL_sub_P₀ : L ⊆ P₀ := (Set.subset_insert a L).trans (subset_flatHull _)
  have ha_mem_P₀ : a ∈ P₀ := subset_flatHull _ (Set.mem_insert a L)
  have hL₁_sub_P₀ : L₁ ⊆ P₀ := hP₀_flat a ha_mem_P₀ b (hL_sub_P₀ hbL)
  -- `P₀` is a finite Proclus plane.
  have hProclP₀ : IsProclus P₀ := by
    have h3rkP₀ : IsKRanked X 3 :=
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
    intro Q M hQ hM hMQ x hx Λ₁ hΛ₁ Λ₂ hΛ₂
    have hM_amb := ambient_line_of_subliner_line hM
    have hΛ₁_amb := ambient_line_of_subliner_line hΛ₁.1
    have hΛ₂_amb := ambient_line_of_subliner_line hΛ₂.1
    have hM_sub : flatHull (Subtype.val '' M : Set X) ⊆ P₀ :=
      flatHull_minimal hP₀_flat (fun _ ⟨w, _, hw⟩ => hw ▸ w.2)
    have hΛ₁_sub : flatHull (Subtype.val '' Λ₁ : Set X) ⊆ P₀ :=
      flatHull_minimal hP₀_flat (fun _ ⟨w, _, hw⟩ => hw ▸ w.2)
    have hΛ₂_sub : flatHull (Subtype.val '' Λ₂ : Set X) ⊆ P₀ :=
      flatHull_minimal hP₀_flat (fun _ ⟨w, _, hw⟩ => hw ▸ w.2)
    have hdisj1 : Disjoint (flatHull (Subtype.val '' Λ₁ : Set X))
        (flatHull (Subtype.val '' M : Set X)) := by
      rw [Set.disjoint_left]
      intro z hz1 hzM
      have h1 : (⟨z, hΛ₁_sub hz1⟩ : P₀) ∈ Λ₁ := hΛ₁_amb.2.subset hz1
      have h2 : (⟨z, hM_sub hzM⟩ : P₀) ∈ M := hM_amb.2.subset hzM
      exact (hΛ₁.2.2 h1).2 h2
    have hdisj2 : Disjoint (flatHull (Subtype.val '' Λ₂ : Set X))
        (flatHull (Subtype.val '' M : Set X)) := by
      rw [Set.disjoint_left]
      intro z hz2 hzM
      have h1 : (⟨z, hΛ₂_sub hz2⟩ : P₀) ∈ Λ₂ := hΛ₂_amb.2.subset hz2
      have h2 : (⟨z, hM_sub hzM⟩ : P₀) ∈ M := hM_amb.2.subset hzM
      exact (hΛ₂.2.2 h1).2 h2
    have hEq := hProcl P₀ (flatHull (Subtype.val '' M : Set X)) hP₀_plane hM_amb.1 hM_sub x.1
      ⟨x.2, fun h => hx.2 (hM_amb.2 ▸ h)⟩
      ⟨hΛ₁_amb.1, subset_flatHull _ ⟨x, hΛ₁.2.1, rfl⟩,
        fun z hz => ⟨hΛ₁_sub hz, Set.disjoint_left.mp hdisj1 hz⟩⟩
      ⟨hΛ₂_amb.1, subset_flatHull _ ⟨x, hΛ₂.2.1, rfl⟩,
        fun z hz => ⟨hΛ₂_sub hz, Set.disjoint_left.mp hdisj2 hz⟩⟩
    rw [← hΛ₁_amb.2, ← hΛ₂_amb.2, hEq]
  have hPlaneP₀ : IsPlaneLiner P₀ := by
    change rank (Set.univ : Set P₀) = 3
    have hEx3 : HasKExchange X 3 :=
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).2
    have h1 := rank_univ_subliner_of_isFlat hP₀_flat (hP₀_plane.2.symm ▸ hEx3)
    exact h1.trans hP₀_plane.2
  have hFinP₀ : Finite P₀ := by
    have hLfin : L.Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (by rw [hL_eq]; exact natCast_lt_aleph0)
    have hfin_line : ∀ M : Set X, IsLine M → M.Finite := fun M hM =>
      Cardinal.lt_aleph0_iff_set_finite.mp (lt_of_le_of_lt
        (mk_line_le_add_two_of_isLong_three_and_isProaffine h3 hPA hM hΛ)
        (by rw [hl]; exact_mod_cast natCast_lt_aleph0 (n := l + 2)))
    have hpar_le1 : #(parallelLines P₀ L a) ≤ 1 :=
      isProclus_iff_isKHypoparallel_one.mp hProcl P₀ L hP₀_plane hL hL_sub_P₀ a ⟨ha_mem_P₀, haL⟩
    have hpar_fin : (parallelLines P₀ L a).Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp (lt_of_le_of_lt hpar_le1 (by norm_num))
    have hP₀_sub : P₀ ⊆ (⋃ y ∈ L, line a y) ∪ (⋃ M ∈ parallelLines P₀ L a, M) := by
      intro z hz
      by_cases hza : z = a
      · left; exact Set.mem_biUnion hbL (hza ▸ pair_subset_line a b (Or.inl rfl))
      · by_cases hinter : (line a z ∩ L).Nonempty
        · obtain ⟨y, hy1, hyL⟩ := hinter
          left
          refine Set.mem_biUnion hyL ?_
          have hya : y ≠ a := fun h => haL (h ▸ hyL)
          rw [line_eq_of_mem (pair_subset_line a z (Or.inl rfl)) hy1 hya.symm]
          exact pair_subset_line a z (Or.inr rfl)
        · right
          refine Set.mem_biUnion ?_ (pair_subset_line a z (Or.inr rfl))
          refine ⟨⟨a, z, Ne.symm hza, rfl⟩, pair_subset_line a z (Or.inl rfl),
            fun w hw => ⟨hP₀_flat a ha_mem_P₀ z hz hw,
              fun hwL => hinter ⟨w, hw, hwL⟩⟩⟩
    exact Set.Finite.to_subtype (((hLfin.biUnion fun y hy =>
      hfin_line (line a y) ⟨a, y, fun h => haL (h ▸ hy), rfl⟩).union
      (hpar_fin.biUnion fun M hM => hfin_line M hM.1)).subset hP₀_sub)
  -- Apply Theorem 8.5.1 to `P₀`.
  obtain ⟨P, instP, H, hProjP, hPlaneP, hProflatH, _, ⟨e⟩, hcases⟩ :=
    kuiper_dembowski (X := P₀) hProclP₀ hPlaneP₀
  -- Helper: lift any line `M ⊆ P₀` into `P` via `e`.
  let liftLine (M : Set X) : Set P := Subtype.val '' (e '' ((Subtype.val : P₀ → X) ⁻¹' M))
  have hlift_card : ∀ {M : Set X}, M ⊆ P₀ → #(liftLine M) = #M := by
    intro M hMsub
    simp only [liftLine]
    rw [Cardinal.mk_image_eq Subtype.val_injective, Cardinal.mk_image_eq e.injective]
    have hEq : Subtype.val '' ((Subtype.val : P₀ → X) ⁻¹' M) = M := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨w, hw, hEq⟩ => hEq ▸ hw, fun hx => ⟨⟨x, hMsub hx⟩, hx, rfl⟩⟩
    rw [← Cardinal.mk_image_eq Subtype.val_injective, hEq]
  have hlift_line : ∀ {M : Set X}, IsLine M → M ⊆ P₀ →
      IsLine (flatHull (liftLine M)) ∧ flatHull (liftLine M) \ H = liftLine M := by
    intro M hM hMsub
    obtain ⟨u, huM, v, hvM, huv⟩ := hM.exists_two_ne
    have hM_in_P₀ : IsLine ((Subtype.val : P₀ → X) ⁻¹' M) := by
      refine ⟨⟨u, hMsub huM⟩, ⟨v, hMsub hvM⟩, fun h => huv (congrArg Subtype.val h), ?_⟩
      rw [line_subliner_eq_preimage, hM.line_eq huM hvM huv]
    have hM_in_Hc : IsLine (e '' ((Subtype.val : P₀ → X) ⁻¹' M)) :=
      (e.isLine_image_iff _).mpr hM_in_P₀
    have hamb := ambient_line_of_subliner_line hM_in_Hc
    refine ⟨hamb.1, ?_⟩
    ext p; simp only [Set.mem_sdiff, liftLine, Set.mem_image]
    constructor
    · rintro ⟨hpF, hpH⟩
      have hp' : (⟨p, Set.mem_univ p, hpH⟩ : (Set.univ \ H : Set P)) ∈
          e '' ((Subtype.val : P₀ → X) ⁻¹' M) := hamb.2 ▸ hpF
      exact ⟨⟨p, Set.mem_univ p, hpH⟩, hp', rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨subset_flatHull _ ⟨q, hq, rfl⟩, q.2.2⟩
  have hM₁ := hlift_line hL₁ hL₁_sub_P₀
  have hM₂ := hlift_line hL hL_sub_P₀
  have hcard_L₁P : #(liftLine L₁) = ((l + 1 : ℕ) : Cardinal.{u}) :=
    (hlift_card hL₁_sub_P₀).trans hL₁_eq
  have hcard_LP : #(liftLine L) = ((l + 2 : ℕ) : Cardinal.{u}) :=
    (hlift_card hL_sub_P₀).trans hL_eq
  -- `P` is 3-long (since `#(flatHull (liftLine L)) ≥ l + 2 ≥ 3`), hence 2-balanced.
  have h2balP : ∃ μ : Cardinal.{u}, IsKBalancedWith P 2 μ := by
    have h3P : IsLong P 3 := by
      intro M hM
      have hEq : #M = #(flatHull (liftLine L)) := by
        by_cases hML : M = flatHull (liftLine L)
        · rw [hML]
        · obtain ⟨q, hq1, hq2⟩ := hProjP.inter_nonempty_of_subset_plane
            ⟨isFlat_univ, hPlaneP⟩ hM hM₂.1 (Set.subset_univ _) (Set.subset_univ _)
          have hne : flatHull (M ∪ flatHull (liftLine L)) ≠ M ∪ flatHull (liftLine L) := by
            -- `flatHull (liftLine L)`has `≥ 5` points; if `M ∪ L'` were flat then `M` has 2 points?
            -- Simpler: if `P` is not 3-long, `P` is a near-pencil (Thm 3.4.13), so all lines except
            -- one have size 2; wait — just use `mk_line_of_inter` if `hne`,
            -- else `M` or `L'` has size 2.
            intro hEqU
            have h3L : (3 : Cardinal.{u}) ≤ #(flatHull (liftLine L)) := by
              calc (3 : Cardinal.{u}) ≤ ((l + 2 : ℕ) : Cardinal.{u}) := by exact_mod_cast
                (by omega : 3 ≤ l + 2)
                _ = #(liftLine L) := hcard_LP.symm
                _ ≤ #(flatHull (liftLine L)) := Cardinal.mk_le_mk_of_subset (subset_flatHull _)
            obtain ⟨x, hxL, hxq⟩ := hM₂.1.exists_ne q
            obtain ⟨y, hyL, hyq, hyx⟩ :=
              exists_third_ne_of_two_lt_mk (lt_of_lt_of_le (by norm_num) h3L) q x
            obtain ⟨z, hzM, hzq⟩ := hM.exists_ne q
            have hzL : z ∉ flatHull (liftLine L) := fun h =>
              hML (hM.eq_of_mem_two hM₂.1 hq1 hzM hq2 h hzq.symm)
            -- Any point of `line z x \ {z, x}` is in `M ∪ L'` so on `M` or `L'`, impossible;
            -- wait: we just want `#M ≥ 3`, which follows from `hProjP`?
            -- No, near-pencil has a 2-point line!
            -- Wait: `P₀` is 3-long (every line in `P₀` has size `≥ 3` since `X` is 3-long),
            -- so every line in `P` meeting `P₀` in `≥ 2` points has size `≥ 3`.
            -- Can `P` be a near-pencil? If `P` is a near-pencil with long line `L₀` and vertex `v`,
            -- then `L₀` is the ONLY line of size `≥ 3`, contradicting that `flatHull (liftLine L₁)`
            -- and `flatHull (liftLine L)` are two DISTINCT lines of size `≥ 3`!
            exact absurd hEqU (by
              have hNP_false : ¬ IsNearPencil P := by
                rintro ⟨L₀, hL₀, v, hv⟩
                have htwo : ∀ N : Set P, IsLine N → N ≠ L₀ → #N = 2 := by
                  intro N hN hNL₀
                  obtain ⟨w, hwN, hwL₀⟩ := hN.exists_mem_not_mem_of_ne hL₀ hNL₀
                  have hwv : w = v := by
                    have : w ∈ (Set.univ : Set P) \ L₀ := ⟨Set.mem_univ w, hwL₀⟩
                    rw [hv] at this; exact this
                  obtain ⟨u, huN, huL₀⟩ := hProjP.inter_nonempty_of_subset_plane
                    ⟨isFlat_univ, hPlaneP⟩ hN hL₀ (Set.subset_univ _) (Set.subset_univ _)
                  have huv : u ≠ v := fun h => hwL₀ (hwv ▸ h ▸ huL₀)
                  have hNeq : N = {u, v} := by
                    apply Set.Subset.antisymm _ (Set.pair_subset huN (hwv ▸ hwN))
                    intro z hzN
                    by_cases hzL₀ : z ∈ L₀
                    · left; by_contra hzu
                      exact hNL₀ (hN.eq_of_mem_two hL₀ huN hzN huL₀ hzL₀ (Ne.symm hzu))
                    · right
                      have : z ∈ (Set.univ : Set P) \ L₀ := ⟨Set.mem_univ z, hzL₀⟩
                      rw [hv] at this; exact this
                  rw [hNeq]; exact mk_pair_eq_two huv
                have hM₁_ne_M₂ : flatHull (liftLine L₁) ≠ flatHull (liftLine L) := by
                  intro hEq'
                  have : liftLine L₁ = liftLine L := by rw [← hM₁.2, ← hM₂.2, hEq']
                  rw [this, hcard_LP] at hcard_L₁P
                  have : l + 2 = l + 1 := by exact_mod_cast hcard_L₁P
                  omega
                have h3M₁ : (3 : Cardinal.{u}) ≤ #(flatHull (liftLine L₁)) := by
                  calc (3 : Cardinal.{u}) ≤ ((l + 1 : ℕ) : Cardinal.{u}) := by exact_mod_cast
                    (by omega : 3 ≤ l + 1)
                    _ = #(liftLine L₁) := hcard_L₁P.symm
                    _ ≤ #(flatHull (liftLine L₁)) := Cardinal.mk_le_mk_of_subset (subset_flatHull _)
                have h1 : flatHull (liftLine L₁) = L₀ := by
                  by_contra hne'; have := htwo _ hM₁.1 hne'; rw [this] at h3M₁; norm_num at h3M₁
                have h2 : flatHull (liftLine L) = L₀ := by
                  by_contra hne'; have := htwo _ hM₂.1 hne'; rw [this] at h3L; norm_num at h3L
                exact hM₁_ne_M₂ (h1.trans h2.symm)
              have h3P' : IsLong P 3 := by
                by_contra hnot3
                exact hNP_false
                  (isNearPencil_iff_isProjective_and_isPlaneLiner_and_not_isLong_three.mpr
                  ⟨hProjP, hPlaneP, hnot3⟩)
              exact flatHull_union_ne_union_of_isLong_three h3P' hM hM₂.1 hML)
          exact (mk_line_of_inter_of_isProaffine_or_isProjective hM hM₂.1
            ⟨q, hq1, hq2⟩ hne).2 hProjP
      rw [hEq]
      calc (3 : Cardinal.{u}) ≤ ((l + 2 : ℕ) : Cardinal.{u}) := by exact_mod_cast
        (by omega : 3 ≤ l + 2)
        _ = #(liftLine L) := hcard_LP.symm
        _ ≤ #(flatHull (liftLine L)) := Cardinal.mk_le_mk_of_subset (subset_flatHull _)
    exact isKBalanced_two_of_isLong_three_and_isProjective h3P hProjP
  obtain ⟨μ, h2balP⟩ := h2balP
  let aP₀ : P₀ := ⟨a, ha_mem_P₀⟩
  rcases hcases with rfl | ⟨p, rfl⟩ | hLineH | ⟨Linf, p, hpLinf, hLineLinf, rfl⟩
  · -- `H = ∅`: impossible since `#(liftLine L₁) = l + 1 ≠ l + 2 = #(liftLine L)`.
    have h1 : #(flatHull (liftLine L₁)) = #(flatHull (liftLine L)) :=
      (h2balP.mk_line hM₁.1).trans (h2balP.mk_line hM₂.1).symm
    rw [← Set.sdiff_empty (s := flatHull (liftLine L₁)), hM₁.2, hcard_L₁P,
        ← Set.sdiff_empty (s := flatHull (liftLine L)), hM₂.2, hcard_LP] at h1
    have : l + 1 = l + 2 := by exact_mod_cast h1
    omega
  · -- `H = {p}`: `P \ {p}` is a punctured projective plane, so `μ = l + 2`.
    have hμ_eq : μ = ((l + 2 : ℕ) : Cardinal.{u}) := by
      have hge : ((l + 2 : ℕ) : Cardinal.{u}) ≤ μ := by
        rw [← h2balP.mk_line hM₂.1, ← hcard_LP]
        exact Cardinal.mk_le_mk_of_subset (subset_flatHull _)
      have hle : μ ≤ ((l + 1 : ℕ) : Cardinal.{u}) + 1 := by
        rw [← h2balP.mk_line hM₁.1]
        calc #(flatHull (liftLine L₁))
            ≤ #(insert p (liftLine L₁) : Set P) := by
              refine Cardinal.mk_le_mk_of_subset fun x hx => ?_
              by_cases hxp : x = p
              · exact Or.inl hxp
              · exact Or.inr (hM₁.2 ▸ ⟨hx, hxp⟩)
          _ ≤ #(liftLine L₁) + 1 := Cardinal.mk_insert_le
          _ = ((l + 1 : ℕ) : Cardinal.{u}) + 1 := by rw [hcard_L₁P]
      exact le_antisymm (hle.trans_eq (by norm_cast)) hge
    have hpM₁ : p ∈ flatHull (liftLine L₁) := by
      by_contra hp
      have h1 : flatHull (liftLine L₁) \ {p} = flatHull (liftLine L₁) :=
        Set.sdiff_singleton_eq_self hp
      rw [h1] at hM₁
      have h2 := h2balP.mk_line hM₁.1
      rw [hM₁.2, hcard_L₁P, hμ_eq] at h2
      have : l + 1 = l + 2 := by exact_mod_cast h2
      omega
    -- Pick `c ∈ L \ {b}`; then `line a c` is concurrent with `Λ` at `a`,
    -- yet `p ∉ flatHull (liftLine (line a c))`.
    obtain ⟨c, hcL, hcb⟩ := hL.exists_ne b
    have hca : c ≠ a := fun h => haL (h ▸ hcL)
    let Lc : Set X := line a c
    have hLc : IsLine Lc := ⟨a, c, hca.symm, rfl⟩
    have hLc_sub_P₀ : Lc ⊆ P₀ := hP₀_flat a ha_mem_P₀ c (hL_sub_P₀ hcL)
    have hMc := hlift_line hLc hLc_sub_P₀
    have hpMc : p ∉ flatHull (liftLine Lc) := by
      intro hp
      have haP_mem₁ : (e aP₀).1 ∈ flatHull (liftLine L₁) :=
        subset_flatHull _ ⟨e aP₀, ⟨aP₀, pair_subset_line a b (Or.inl rfl), rfl⟩, rfl⟩
      have haP_memc : (e aP₀).1 ∈ flatHull (liftLine Lc) :=
        subset_flatHull _ ⟨e aP₀, ⟨aP₀, pair_subset_line a c (Or.inl rfl), rfl⟩, rfl⟩
      have hap : (e aP₀).1 ≠ p := (e aP₀).2.2
      have hEqM : flatHull (liftLine Lc) = flatHull (liftLine L₁) :=
        hMc.1.eq_of_mem_two hM₁.1 haP_memc hp haP_mem₁ hpM₁ hap
      have hcP_mem : (e ⟨c, hL_sub_P₀ hcL⟩).1 ∈ liftLine L₁ := by
        rw [← hM₁.2, ← hEqM, hMc.2]
        exact ⟨e ⟨c, hL_sub_P₀ hcL⟩,
          ⟨⟨c, hL_sub_P₀ hcL⟩, pair_subset_line a c (Or.inr rfl), rfl⟩, rfl⟩
      obtain ⟨_, ⟨⟨x, hxP₀⟩, hxL₁, rfl⟩, hxe⟩ := hcP_mem
      have hcx : c = x := (congrArg Subtype.val (e.injective (Subtype.ext hxe))).symm
      have hcL₁ : c ∈ L₁ := hcx ▸ hxL₁
      exact hL₁_ne_L (hL₁.eq_of_mem_two hL
        (pair_subset_line a b (Or.inr rfl)) hcL₁ hbL hcL hcb.symm)
    have hLc_card : #Lc = ((l + 2 : ℕ) : Cardinal.{u}) := by
      rw [← hlift_card hLc_sub_P₀, ← hMc.2, Set.sdiff_singleton_eq_self hpMc,
        h2balP.mk_line hMc.1, hμ_eq]
    have hle : #Lc ≤ #Λ + 1 := by
      by_cases hEq : Lc = Λ
      · rw [hEq]; exact le_self_add
      · exact (mk_line_of_inter_of_isProaffine_or_isProjective hLc hΛ
          ⟨a, pair_subset_line a c (Or.inl rfl), haΛ⟩
          (flatHull_union_ne_union_of_isLong_three h3 hLc hΛ hEq)).1 hPA
    rw [hLc_card, hl] at hle
    have : l + 2 ≤ l + 1 := by exact_mod_cast hle
    omega
  · -- `H` is a line: every other line meets `H` in 1 point, contradicting `l + 1 ≠ l + 2`.
    have hcard_diff : ∀ M : Set P, IsLine M → M ≠ H → #(M \ H : Set P) + 1 = μ := by
      intro M hM hMH
      obtain ⟨q, hqM, hqH⟩ := hProjP.inter_nonempty_of_subset_plane
        ⟨isFlat_univ, hPlaneP⟩ hM hLineH (Set.subset_univ _) (Set.subset_univ _)
      have hEq : M \ H = M \ {q} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hxM, hxH⟩ => ⟨hxM, fun h => hxH (h ▸ hqH)⟩,
          fun ⟨hxM, hxq⟩ => ⟨hxM, fun hxH => hxq (by
            by_contra hne; exact hMH (hM.eq_of_mem_two hLineH hqM hxM hqH hxH (Ne.symm hne)))⟩⟩
      rw [hEq, mk_sdiff_singleton_eq_sub_one hqM, h2balP.mk_line hM,
        cardSubOne_add_one (le_trans (by norm_num)
          (two_le_of_isKBalancedWith_two_of_isLine h2balP hM))]
    have hM₁_ne : flatHull (liftLine L₁) ≠ H := fun h => by
      have hemp : liftLine L₁ = ∅ := by rw [← hM₁.2, h, Set.sdiff_self]
      have h0 : #(liftLine L₁) = 0 := by rw [hemp]; simp
      rw [hcard_L₁P] at h0; exact absurd h0 (by exact_mod_cast Nat.succ_ne_zero l)
    have hM₂_ne : flatHull (liftLine L) ≠ H := fun h => by
      have hemp : liftLine L = ∅ := by rw [← hM₂.2, h, Set.sdiff_self]
      have h0 : #(liftLine L) = 0 := by rw [hemp]; simp
      rw [hcard_LP] at h0; exact absurd h0 (by exact_mod_cast Nat.succ_ne_zero (l + 1))
    have h1 := hcard_diff _ hM₁.1 hM₁_ne
    have h2 := hcard_diff _ hM₂.1 hM₂_ne
    rw [hM₁.2, hcard_L₁P] at h1
    rw [hM₂.2, hcard_LP, ← h1] at h2
    have : l + 2 + 1 = l + 1 + 1 := by exact_mod_cast h2
    omega
  · -- `H = Linf \ {p}`: affine plane with attached point `p` at infinity, so `μ = l + 2`.
    have hM₁_ne : flatHull (liftLine L₁) ≠ Linf := fun h => by
      have h1 : liftLine L₁ = {p} := by
        rw [← hM₁.2, h]
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hnot⟩ => by by_contra hne; exact hnot ⟨hx, hne⟩,
          fun h => ⟨h ▸ hpLinf, fun h' => h'.2 h⟩⟩
      rw [h1, Cardinal.mk_singleton] at hcard_L₁P
      have : 1 = l + 1 := by exact_mod_cast hcard_L₁P
      omega
    have hμ_eq : μ = ((l + 2 : ℕ) : Cardinal.{u}) := by
      have hge : ((l + 2 : ℕ) : Cardinal.{u}) ≤ μ := by
        rw [← h2balP.mk_line hM₂.1, ← hcard_LP]
        exact Cardinal.mk_le_mk_of_subset (subset_flatHull _)
      obtain ⟨q, hqM₁, hqLinf⟩ := hProjP.inter_nonempty_of_subset_plane
        ⟨isFlat_univ, hPlaneP⟩ hM₁.1 hLineLinf (Set.subset_univ _) (Set.subset_univ _)
      have hle : μ ≤ ((l + 1 : ℕ) : Cardinal.{u}) + 1 := by
        rw [← h2balP.mk_line hM₁.1]
        calc #(flatHull (liftLine L₁))
            ≤ #(insert q (liftLine L₁) : Set P) := by
              refine Cardinal.mk_le_mk_of_subset fun x hx => ?_
              by_cases hxq : x = q
              · exact Or.inl hxq
              · right; rw [← hM₁.2]
                refine ⟨hx, fun ⟨hxLinf, _⟩ => hM₁_ne
                  (hM₁.1.eq_of_mem_two hLineLinf hqM₁ hx hqLinf hxLinf (Ne.symm hxq))⟩
          _ ≤ #(liftLine L₁) + 1 := Cardinal.mk_insert_le
          _ = ((l + 1 : ℕ) : Cardinal.{u}) + 1 := by rw [hcard_L₁P]
      exact le_antisymm (hle.trans_eq (by norm_cast)) hge
    have hpHc : p ∈ (Set.univ \ (Linf \ {p}) : Set P) := ⟨Set.mem_univ p, fun h => h.2 rfl⟩
    let pP₀ : P₀ := e.symm ⟨p, hpHc⟩
    have hpa : pP₀ ≠ aP₀ := by
      intro h
      have hpM₁ : p ∈ flatHull (liftLine L₁) := by
        have : p = (e aP₀).1 := by
          rw [← h]; exact (congrArg Subtype.val (e.apply_symm_apply ⟨p, hpHc⟩)).symm
        rw [this]
        exact subset_flatHull _ ⟨e aP₀, ⟨aP₀, pair_subset_line a b (Or.inl rfl), rfl⟩, rfl⟩
      have hdisj : Disjoint (flatHull (liftLine L₁)) (Linf \ {p}) :=
        Set.disjoint_left.mpr fun x hx1 ⟨hx2, hxp⟩ =>
          hM₁_ne (hM₁.1.eq_of_mem_two hLineLinf hpM₁ hx1 hpLinf hx2 (Ne.symm hxp))
      have h1 := h2balP.mk_line hM₁.1
      rw [← hdisj.sdiff_eq_left, hM₁.2, hcard_L₁P, hμ_eq] at h1
      have : l + 1 = l + 2 := by exact_mod_cast h1
      omega
    have hpa' : pP₀.1 ≠ a := fun h => hpa (Subtype.ext h)
    let Lp : Set X := line a pP₀.1
    have hLp : IsLine Lp := ⟨a, pP₀.1, hpa'.symm, rfl⟩
    have hLp_sub_P₀ : Lp ⊆ P₀ := hP₀_flat a ha_mem_P₀ pP₀.1 pP₀.2
    have hMp := hlift_line hLp hLp_sub_P₀
    have hpMp : p ∈ flatHull (liftLine Lp) := by
      have : p = (e pP₀).1 := (congrArg Subtype.val (e.apply_symm_apply ⟨p, hpHc⟩)).symm
      rw [this]
      exact subset_flatHull _ ⟨e pP₀, ⟨pP₀, pair_subset_line a pP₀.1 (Or.inr rfl), rfl⟩, rfl⟩
    have hMp_ne : flatHull (liftLine Lp) ≠ Linf := fun h => by
      have h1 : liftLine Lp = {p} := by
        rw [← hMp.2, h]
        ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun ⟨hx, hnot⟩ => by by_contra hne; exact hnot ⟨hx, hne⟩,
          fun h => ⟨h ▸ hpLinf, fun h' => h'.2 h⟩⟩
      have h2 : #Lp = 1 := by rw [← hlift_card hLp_sub_P₀, h1, Cardinal.mk_singleton]
      have h3p := h3 Lp hLp
      rw [h2] at h3p; norm_num at h3p
    have hdisj : Disjoint (flatHull (liftLine Lp)) (Linf \ {p}) :=
      Set.disjoint_left.mpr fun x hx1 ⟨hx2, hxp⟩ =>
        hMp_ne (hMp.1.eq_of_mem_two hLineLinf hpMp hx1 hpLinf hx2 (Ne.symm hxp))
    have hLp_card : #Lp = ((l + 2 : ℕ) : Cardinal.{u}) := by
      rw [← hlift_card hLp_sub_P₀, ← hMp.2, hdisj.sdiff_eq_left, h2balP.mk_line hMp.1, hμ_eq]
    have hle : #Lp ≤ #Λ + 1 := by
      by_cases hEq : Lp = Λ
      · rw [hEq]; exact le_self_add
      · exact (mk_line_of_inter_of_isProaffine_or_isProjective hLp hΛ
          ⟨a, pair_subset_line a pP₀.1 (Or.inl rfl), haΛ⟩
          (flatHull_union_ne_union_of_isLong_three h3 hLp hΛ hEq)).1 hPA
    rw [hLp_card, hl] at hle
    have : l + 2 ≤ l + 1 := by exact_mod_cast hle
    omega

end KuiperDembowski

end Liner
