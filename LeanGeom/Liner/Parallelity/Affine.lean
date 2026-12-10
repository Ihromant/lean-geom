import LeanGeom.Liner.Parallelity.Proaffine

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Section 6.6: Parallelity in affine and Playfair liners -/

/-- **Theorem 6.6.1.** For a regular liner `X`, the following conditions are equivalent:
1. `X` is affine;
2. for every flat `A`, `a ∈ A`, `b ∉ A`, and `p ∈ flatHull (insert b A) \ A`,
   there exists a unique `u ∈ line a b` such that `line u p ∩ A = ∅`;
3. for every flat `A`, `a ∈ A`, and `b ∉ A` with `line a b ≠ {a, b}`,
   there exists a unique flat `B` such that `b ∈ B` and `IsParallel B A`. -/
theorem isAffine_tfae_of_isRegular (hReg : IsRegular X) :
    List.TFAE [
      IsAffine X,
      ∀ A : Set X, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, ∀ p ∈ flatHull (insert b A) \ A,
        ∃! u, u ∈ line a b ∧ line u p ∩ A = ∅,
      ∀ A : Set X, IsFlat A → ∀ a ∈ A, ∀ b ∉ A, line a b ≠ {a, b} →
        ∃! B, IsFlat B ∧ b ∈ B ∧ IsParallel B A
    ] := by
  have ⟨hPro, hWR⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
  have ⟨hR, hE⟩ := isRanked_and_hasExchange_of_isProregular hPro
  have hWM : IsWeaklyModular X := by
    have hiff := (weaklyModular_char_tfae (X := X)).out 1 3
    rw [hiff]; exact ⟨hR, hWR⟩
  tfae_have 1 → 2 := by
    intro hAff A hA a ha b hb p ⟨hp, hpA⟩
    have hPA : IsProaffine X := fun o x y p hp => by
      obtain ⟨u, hu, huv⟩ := hAff o x y p hp
      exact ⟨u, hu, fun v ⟨hv, hvu⟩ =>
        Set.nonempty_iff_ne_empty.mpr fun he => hvu ((huv v hv).mpr he).symm⟩
    have h2PA := ((isProaffine_tfae_of_isRegular hReg).out 1 2).mp hPA
    obtain ⟨u₀, hu₀ab, hu₀⟩ := h2PA A hA a ha b hb p ⟨hp, hpA⟩
    have huniq : ∀ u₁ u₂, u₁ ∈ line a b → line u₁ p ∩ A = ∅ →
        u₂ ∈ line a b → line u₂ p ∩ A = ∅ → u₁ = u₂ := by
      intro u₁ u₂ hu₁ h1 hu₂ h2
      have h1' : u₁ = u₀ := by
        by_contra hne
        obtain ⟨z, hz⟩ := hu₀ u₁ hu₁ hne
        exact Set.notMem_empty z (h1 ▸ hz)
      have h2' : u₂ = u₀ := by
        by_contra hne
        obtain ⟨z, hz⟩ := hu₀ u₂ hu₂ hne
        exact Set.notMem_empty z (h2 ▸ hz)
      exact h1'.trans h2'.symm
    suffices hex : ∃ u, u ∈ line a b ∧ line u p ∩ A = ∅ by
      obtain ⟨u, huab, hup⟩ := hex
      exact ⟨u, ⟨huab, hup⟩, fun v ⟨hvab, hvp⟩ => huniq v u hvab hvp huab hup⟩
    by_cases hpab : p ∈ line a b
    · refine ⟨p, hpab, ?_⟩
      rw [line_self]
      exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzp, hzA⟩ =>
        hpA (Set.mem_singleton_iff.mp hzp ▸ hzA)
    · have hab : a ≠ b := fun h => hb (h ▸ ha)
      have hP : IsPlane (flatHull (insert p (line a b))) :=
        isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hpab
      -- Express `p` using regularity
      rw [hReg A hA a ha b hb, mem_lineUnion] at hp
      obtain ⟨x, hxA, y, hyab, hpxy⟩ := hp
      have hxa : x ≠ a := by
        intro h; subst h; exact hpab (isFlat_line x b x
        (pair_subset_line x b (Or.inl rfl)) y hyab hpxy)
      have hya : y ≠ a := by
        intro h; subst h; exact hpA (hA x hxA y ha hpxy)
      have hline_ay : line a y = line a b :=
        IsLine.line_eq ⟨a, b, hab, rfl⟩ (pair_subset_line a b (Or.inl rfl)) hyab hya.symm
      have hpax : p ∉ line a x := fun h => hpA (hA a ha x hxA h)
      have hpxy' : p ∈ line y x := by rwa [line_comm]
      obtain ⟨u, huay, huall⟩ := hAff a x y p ⟨hpxy, hpax⟩
      have hupax : line u p ∩ line a x = ∅ := (huall u huay).mp rfl
      have huab : u ∈ line a b := hline_ay ▸ huay
      -- Show `line a x = P ∩ A` by rankedness
      have hax_sub_PA : line a x ⊆ flatHull (insert p (line a b)) ∩ A := by
        intro z hz
        refine ⟨?_, hA a ha x hxA hz⟩
        have hxP : x ∈ flatHull (insert p (line a b)) := by
          have hpy : p ≠ y := fun h => hpab (h ▸ hyab)
          have hyx : y ≠ x := fun h => by
            subst h; rw [line_self, Set.mem_singleton_iff] at hpxy; exact hpA (hpxy ▸ hxA)
          have hxpy : x ∈ line p y :=
            (IsLine.line_eq ⟨y, x, hyx, rfl⟩
              hpxy' (pair_subset_line y x (Or.inl rfl)) hpy).symm ▸
              pair_subset_line y x (Or.inr rfl)
          exact isFlat_flatHull _ p (subset_flatHull _ (Set.mem_insert p _))
            y (subset_flatHull _ (Set.mem_insert_of_mem p hyab)) hxpy
        exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem p
          (pair_subset_line a b (Or.inl rfl)))) x hxP hz
      have hPA_eq : line a x = flatHull (insert p (line a b)) ∩ A := by
        have hlt : rank (flatHull (insert p (line a b)) ∩ A) < 3 := by
          have hle : rank (flatHull (insert p (line a b)) ∩ A) ≤ 3 :=
            (rank_mono Set.inter_subset_left).trans_eq hP.2
          refine lt_of_le_of_ne hle fun heq => ?_
          have hEq := hR (flatHull (insert p (line a b)) ∩ A) (flatHull (insert p (line a b)))
            (fun x hx y hy z hz => ⟨hP.1 x hx.1 y hy.1 hz, hA x hx.2 y hy.2 hz⟩)
            hP.1 Set.inter_subset_left (heq.trans hP.2.symm)
            (by rw [heq]; exact Cardinal.natCast_lt_aleph0)
          exact hb ((hEq.symm ▸ subset_flatHull _ (Set.mem_insert_of_mem p
            (pair_subset_line a b (Or.inr rfl)))).2)
        have hge : 2 ≤ rank (flatHull (insert p (line a b)) ∩ A) := by
          have h2 : rank (line a x) = 2 :=
            ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, x, hxa.symm, rfl⟩).2
          exact h2 ▸ rank_mono hax_sub_PA
        have hrk : rank (flatHull (insert p (line a b)) ∩ A) = 2 :=
          cardinal_eq_nat_of_le_of_lt (n := 2) hge (by simpa using hlt)
        exact hR (line a x) (flatHull (insert p (line a b)) ∩ A) (isFlat_line a x)
          (fun x hx y hy z hz => ⟨hP.1 x hx.1 y hy.1 hz, hA x hx.2 y hy.2 hz⟩) hax_sub_PA
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, x, hxa.symm, rfl⟩).2, hrk])
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp
            ⟨a, x, hxa.symm, rfl⟩).2]; exact Cardinal.natCast_lt_aleph0)
      refine ⟨u, huab, Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzup, hzA⟩ => ?_⟩
      have hzP : z ∈ flatHull (insert p (line a b)) :=
        isFlat_flatHull _ u (subset_flatHull _ (Set.mem_insert_of_mem p huab))
          p (subset_flatHull _ (Set.mem_insert p _)) hzup
      have hzax : z ∈ line a x := hPA_eq ▸ ⟨hzP, hzA⟩
      exact Set.notMem_empty z (hupax ▸ ⟨hzup, hzax⟩)
  tfae_have 2 → 3 := by
    intro h2 A hA a ha b hb hlong
    have hPA : IsProaffine X := by
      refine ((isProaffine_tfae_of_isRegular hReg).out 1 2).mpr ?_
      intro A' hA' a' ha' b' hb' p hp
      obtain ⟨u, ⟨huab, _⟩, huniq⟩ := h2 A' hA' a' ha' b' hb' p hp
      refine ⟨u, huab, fun v hvab hvu => ?_⟩
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hvu (huniq v ⟨hvab, hempty⟩)
    have hUniq := ((isProaffine_tfae_of_isRegular hReg).out 1 3).mp hPA
    suffices hex : ∃ B, IsFlat B ∧ b ∈ B ∧ IsParallel B A by
      obtain ⟨B, hB, hbB, hBA⟩ := hex
      exact ⟨B, ⟨hB, hbB, hBA⟩, fun B' ⟨hB', hbB', hB'A⟩ =>
        hUniq A hA b hb B' B hB' hB hbB' hbB hB'A hBA⟩
    -- Zorn's lemma on flats B with b ∈ B ⊆ flatHull (insert b A) \ A
    let ℱ : Set (Set X) := {B | IsFlat B ∧ b ∈ B ∧ B ⊆ flatHull (insert b A) \ A}
    have hbF : {b} ∈ ℱ := ⟨isFlat_singleton b, Set.mem_singleton b,
      Set.singleton_subset_iff.mpr ⟨subset_flatHull _ (Set.mem_insert b A), hb⟩⟩
    obtain ⟨M, -, hMmax⟩ := zorn_subset_nonempty ℱ (fun c hcℱ hch hcne => by
      refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
      · intro x hx y hy z hz
        obtain ⟨B₁, hB₁c, hxB₁⟩ := Set.mem_sUnion.mp hx
        obtain ⟨B₂, hB₂c, hyB₂⟩ := Set.mem_sUnion.mp hy
        rcases hch.total hB₁c hB₂c with h12 | h21
        · exact Set.mem_sUnion.mpr ⟨B₂, hB₂c, (hcℱ hB₂c).1 x (h12 hxB₁) y hyB₂ hz⟩
        · exact Set.mem_sUnion.mpr ⟨B₁, hB₁c, (hcℱ hB₁c).1 x hxB₁ y (h21 hyB₂) hz⟩
      · obtain ⟨B, hBc⟩ := hcne
        exact Set.mem_sUnion.mpr ⟨B, hBc, (hcℱ hBc).2.1⟩
      · exact Set.sUnion_subset fun B hBc => (hcℱ hBc).2.2) {b} hbF
    obtain ⟨hMf, hbM, hMsub⟩ := hMmax.prop
    have hMAd : M ∩ A = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzM, hzA⟩ => (hMsub hzM).2 hzA
    have hMsubA : IsSubparallel M A := by
      have hiff := (isSubparallel_tfae (A := M) (hR.isKRanked _) hA
        (Order.lt_succ (rank A))).out 1 2
      exact hiff.mpr (Or.inr ⟨b, hbM, hMsub⟩)
    let A' : Set X := A ∩ flatHull (insert a M)
    have h2M :=
      ((isSubparallel_disjoint_tfae_of_isWeaklyModular hWM hMf hA hMAd ⟨a, ha⟩).out 1 2).mp hMsubA
    have hMA' : IsParallel M A' := h2M a ha
    have hA'eq : A' = A := by
      by_contra hne
      have hA'sub : A' ⊆ A := Set.inter_subset_left
      obtain ⟨c, hcA, hcA'⟩ : ∃ c ∈ A, c ∉ A' := by
        by_contra hall; push Not at hall; exact hne (Set.Subset.antisymm hA'sub hall)
      have hca : c ≠ a := fun h => hcA' ⟨hcA, subset_flatHull _ (h ▸ Set.mem_insert a M)⟩
      let L : Set X := line a c
      have hL : IsLine L := ⟨a, c, hca.symm, rfl⟩
      have hLf : IsFlat L := isFlat_of_isLine hL
      have hLA : L ⊆ A := hA a ha c hcA
      obtain ⟨p, hpab, hp_ne⟩ : ∃ p ∈ line a b, p ≠ a ∧ p ≠ b := by
        by_contra hall; push Not at hall
        apply hlong
        ext z; constructor
        · intro hz
          by_cases hza : z = a
          · exact Or.inl hza
          · exact Or.inr (hall z hz hza)
        · rintro (rfl | rfl)
          · exact pair_subset_line z b (Or.inl rfl)
          · exact pair_subset_line a z (Or.inr rfl)
      have hpL : p ∉ L := by
        intro hpL
        have hline_ap : line a p = line a b :=
          IsLine.line_eq ⟨a, b, fun h => hb (h ▸ ha), rfl⟩
            (pair_subset_line a b (Or.inl rfl)) hpab hp_ne.1.symm
        exact hb (hLA (hLf a (pair_subset_line a c (Or.inl rfl)) p hpL
          (hline_ap ▸ pair_subset_line a b (Or.inr rfl))))
      have hb_in_pL : b ∈ flatHull (insert p L) := by
        have hline_ap : line a p = line a b :=
          IsLine.line_eq ⟨a, b, fun h => hb (h ▸ ha), rfl⟩
            (pair_subset_line a b (Or.inl rfl)) hpab hp_ne.1.symm
        exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem p
          (pair_subset_line a c (Or.inl rfl)))) p (subset_flatHull _ (Set.mem_insert p L))
          (hline_ap ▸ pair_subset_line a b (Or.inr rfl))
      obtain ⟨u, ⟨hucp, hubL⟩, _⟩ := h2 L hLf c (pair_subset_line a c (Or.inr rfl))
        p hpL b ⟨hb_in_pL, fun h => hb (hLA h)⟩
      have hub : u ≠ b := by
        intro h; subst h
        have hbp : u ≠ p := hp_ne.2.symm
        have hcp : c ≠ p := fun h => hpL (h ▸ pair_subset_line a c (Or.inr rfl))
        have hline_bp : line u p = line a u :=
          IsLine.line_eq ⟨a, u, fun h => hb (h ▸ ha), rfl⟩
            (pair_subset_line a u (Or.inr rfl)) hpab hbp
        have hc_in_ab : c ∈ line a u := by
          have hline_bp' : line u p = line c p :=
            IsLine.line_eq ⟨c, p, hcp, rfl⟩ hucp (pair_subset_line c p (Or.inr rfl)) hbp
          exact hline_bp ▸ hline_bp'.symm ▸ pair_subset_line c p (Or.inl rfl)
        exact hb (hLA (isFlat_line a c a (pair_subset_line a c (Or.inl rfl)) c
          (pair_subset_line a c (Or.inr rfl))
          ((IsLine.line_eq ⟨a, u, fun h => hb (h ▸ ha), rfl⟩
            (pair_subset_line a u (Or.inl rfl)) hc_in_ab hca.symm).symm ▸
            pair_subset_line a u (Or.inr rfl))))
      let Λ : Set X := line u b
      have hΛline : IsLine Λ := ⟨u, b, hub, rfl⟩
      have hΛf : IsFlat Λ := isFlat_of_isLine hΛline
      have hΛsub : Λ ⊆ flatHull (insert b L) \ L := by
        intro z hz
        refine ⟨?_, fun hzL => Set.notMem_empty z (hubL ▸ ⟨hz, hzL⟩)⟩
        have hu_in : u ∈ flatHull (insert b L) := by
          have hp_in : p ∈ flatHull (insert b L) :=
            isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem b
              (pair_subset_line a c (Or.inl rfl)))) b (subset_flatHull _ (Set.mem_insert b L)) hpab
          exact isFlat_flatHull _ c (subset_flatHull _ (Set.mem_insert_of_mem b
            (pair_subset_line a c (Or.inr rfl)))) p hp_in hucp
        exact isFlat_flatHull _ u hu_in b (subset_flatHull _ (Set.mem_insert b L)) hz
      have hΛL : IsParallel Λ L := by
        have hbL : b ∉ L := fun h => hb (hLA h)
        have hP : IsPlane (flatHull (insert b L)) := isPlane_flatHull_insert hL hbL
        refine (isParallel_lines_iff (hR.isKRanked 3) hΛline hL).mpr ⟨?_, Or.inr ?_⟩
        · exact (rank_mono (Set.union_subset (hΛsub.trans Set.sdiff_subset)
            ((Set.subset_insert b L).trans (subset_flatHull _)))).trans_eq hP.2
        · exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzΛ, hzL⟩ => (hΛsub hzΛ).2 hzL
      have hΛsubA : IsSubparallel Λ A := fun x hx =>
        (hΛL.1 x hx).trans (flatHull_mono (Set.insert_subset_insert hLA))
      have hMΛsubA : IsSubparallel (flatHull (M ∪ Λ)) A :=
        isSubparallel_union_line hPA hReg hMf hA hΛline
          hMsubA hΛsubA ⟨b, hbM, pair_subset_line u b (Or.inr rfl)⟩
      have hMΛF : flatHull (M ∪ Λ) ∈ ℱ := by
        refine ⟨isFlat_flatHull _, subset_flatHull _ (Or.inl hbM), ?_⟩
        intro z hz
        refine ⟨hMΛsubA b (subset_flatHull _ (Or.inl hbM)) hz, fun hzA => ?_⟩
        exact hb (flatHull_minimal hA (Set.insert_subset hzA le_rfl)
          (hMΛsubA z hz (subset_flatHull _ (Or.inl hbM))))
      have hMΛeq : M = flatHull (M ∪ Λ) :=
        hMmax.eq_of_subset hMΛF (Set.subset_union_left.trans (subset_flatHull _))
      have hΛsubM : Λ ⊆ M := hMΛeq ▸ Set.subset_union_right.trans (subset_flatHull _)
      have hcA' : c ∈ A' := ⟨hcA,
        (hΛL.2 a (pair_subset_line a c (Or.inl rfl)) (pair_subset_line a c (Or.inr rfl))) |>
        fun hc => flatHull_mono (Set.insert_subset_insert hΛsubM) hc⟩
      exact ‹c ∉ A'› hcA'
    exact ⟨M, hMf, hbM, hA'eq ▸ hMA'⟩
  tfae_have 3 → 1 := by
    intro h3
    have h3Reg : IsKRegular X 3 := (isRegular_iff_forall_isKRegular.mp hReg) 3
    have hiff := (affine_regular_tfae (X := X)).out 1 4
    refine (hiff.mpr ?_).1
    intro L hL p hpL hne
    have hLf : IsFlat L := isFlat_of_isLine hL
    obtain ⟨z, hz, hznot⟩ : ∃ z ∈ flatHull (insert p L), z ∉ insert p L := by
      by_contra hall; push Not at hall
      exact hne (Set.Subset.antisymm hall (subset_flatHull _))
    have hzp : z ≠ p := fun h => hznot (Or.inl h)
    have hzL : z ∉ L := fun h => hznot (Or.inr h)
    have hex_long : ∃ a ∈ L, line a p ≠ {a, p} := by
      by_cases hdisj : line p z ∩ L = ∅
      · obtain ⟨o, w, _, rfl⟩ := hL
        have hoL : o ∈ line o w := pair_subset_line o w (Or.inl rfl)
        rw [hReg (line o w) hLf o hoL p hpL, mem_lineUnion] at hz
        obtain ⟨a, haL, b, hbop, hz_ab⟩ := hz
        have hbp : b ≠ p := fun h =>
          Set.notMem_empty a (hdisj ▸ ⟨by
            have hza : z ≠ a := fun h' => hzL (h' ▸ haL)
            have hpa : p ≠ a := fun h' => hpL (h' ▸ haL)
            exact (IsLine.line_eq ⟨a, p, hpa.symm, rfl⟩
              (pair_subset_line a p (Or.inr rfl)) (h ▸ hz_ab) hzp.symm).symm ▸
              pair_subset_line a p (Or.inl rfl), haL⟩)
        have hbo : b ≠ o := fun h => hzL (hLf a haL o hoL (h ▸ hz_ab))
        exact ⟨o, hoL, fun heq => by
          rcases heq ▸ hbop with rfl | rfl
          · exact hbo rfl
          · exact hbp rfl⟩
      · obtain ⟨a, ha_pz, haL⟩ := Set.nonempty_iff_ne_empty.mpr hdisj
        have hpa : p ≠ a := fun h => hpL (h ▸ haL)
        have hline_ap : line a p = line p z :=
          IsLine.line_eq ⟨p, z, hzp.symm, rfl⟩ ha_pz (pair_subset_line p z (Or.inl rfl)) hpa.symm
        exact ⟨a, haL, fun heq => by
          rcases heq ▸ hline_ap.symm ▸ pair_subset_line p z (Or.inr rfl) with rfl | rfl
          · exact hzL haL
          · exact hzp rfl⟩
    obtain ⟨a, haL, hlong⟩ := hex_long
    obtain ⟨Λ, ⟨hΛf, hpΛ, hΛL⟩, huniq⟩ := h3 L hLf a haL p hpL hlong
    have hΛrk : rank Λ = 2 := by
      have h2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have hpos : 0 < min (rank Λ) (rank L) := by
        rw [h2]
        refine lt_min ?_ (by norm_num)
        calc (0 : Cardinal) < 1 := zero_lt_one
          _ = rank ({p} : Set X) := (rank_singleton p).symm
          _ ≤ rank Λ := rank_mono (Set.singleton_subset_iff.mpr hpΛ)
      have hlt : min (rank Λ) (rank L) < 3 := by
        rw [h2]; exact (min_le_right _ _).trans_lt (by norm_num)
      exact (rank_eq_of_isParallel (hR.isKRanked 3) hΛf hLf hpos hlt hΛL).trans h2
    have hΛline : IsLine Λ := (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hΛf, hΛrk⟩
    have hΛsub : Λ ⊆ flatHull (insert p L) \ L := by
      intro x hx
      refine ⟨hΛL.1 p hpΛ hx, fun hxL => ?_⟩
      exact hpL (flatHull_minimal hLf (Set.insert_subset hxL le_rfl) (hΛL.1 x hx hpΛ))
    refine ⟨Λ, ⟨hΛline, hpΛ, hΛsub⟩, fun Λ' ⟨hΛ'line, hpΛ', hΛ'sub⟩ => ?_⟩
    have hΛ'f : IsFlat Λ' := isFlat_of_isLine hΛ'line
    have hΛ'L : IsParallel Λ' L := by
      have hP : IsPlane (flatHull (insert p L)) := isPlane_flatHull_insert hL hpL
      refine (isParallel_lines_iff (hR.isKRanked 3) hΛ'line hL).mpr ⟨?_, Or.inr ?_⟩
      · exact (rank_mono (Set.union_subset (hΛ'sub.trans Set.sdiff_subset)
          ((Set.subset_insert p L).trans (subset_flatHull _)))).trans_eq hP.2
      · exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzΛ', hzL⟩ => (hΛ'sub hzΛ').2 hzL
    exact huniq Λ' ⟨hΛ'f, hpΛ', hΛ'L⟩
  tfae_finish

/-- **Theorem 6.6.2.** For every line `L` in a Playfair liner `X` and every point `x ∉ L`,
there exists a unique line `Λ` such that `x ∈ Λ` and `IsParallel Λ L`. -/
theorem existsUnique_parallel_line_of_isPlayfair (hPf : IsPlayfair X)
    {L : Set X} (hL : IsLine L) {x : X} (hx : x ∉ L) :
    ∃! Λ, IsLine Λ ∧ x ∈ Λ ∧ IsParallel Λ L := by
  have hcard : (2 : Cardinal) < Cardinal.mk X := by
    obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
    have h3 : Cardinal.mk ({a, b, x} : Set X) = 3 :=
      mk_triple_eq_three hab (fun h => hx (h ▸ haL)) (fun h => hx (h ▸ hbL))
    calc (2 : Cardinal) < 3 := by norm_num
      _ = Cardinal.mk ({a, b, x} : Set X) := h3.symm
      _ ≤ Cardinal.mk X := Cardinal.mk_set_le _
  rcases ((playfair_tfae hcard).out 1 2).mp hPf with ⟨_, h3Reg, _⟩
  have h3R : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
  have hLf : IsFlat L := isFlat_of_isLine hL
  have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hx
  obtain ⟨Λ, hΛmem, hΛuniq⟩ := hPf (flatHull (insert x L)) L hP hL
    ((Set.subset_insert x L).trans (subset_flatHull _)) x
    ⟨subset_flatHull _ (Set.mem_insert x L), hx⟩
  have hΛL : IsParallel Λ L := by
    refine (isParallel_lines_iff h3R hΛmem.1 hL).mpr ⟨?_, Or.inr ?_⟩
    · exact (rank_mono (Set.union_subset (hΛmem.2.2.trans Set.sdiff_subset)
        ((Set.subset_insert x L).trans (subset_flatHull _)))).trans_eq hP.2
    · exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzΛ, hzL⟩ => (hΛmem.2.2 hzΛ).2 hzL
  refine ⟨Λ, ⟨hΛmem.1, hΛmem.2.1, hΛL⟩, fun Λ' ⟨hΛ'line, hxΛ', hΛ'L⟩ => ?_⟩
  have hΛ'mem : Λ' ∈ parallelLines (flatHull (insert x L)) L x :=
    ⟨hΛ'line, hxΛ', fun z hz => ⟨hΛ'L.1 x hxΛ' hz, fun hzL =>
      hx (flatHull_minimal hLf (Set.insert_subset hzL le_rfl) (hΛ'L.1 z hz hxΛ'))⟩⟩
  exact hΛuniq Λ' hΛ'mem

/-- **Corollary 6.6.3.** For any flat `A` in a regular Playfair liner `X` and every point `x`,
there exists a unique flat `B` such that `x ∈ B` and `IsParallel B A`. -/
theorem existsUnique_parallel_flat_of_isPlayfair_of_isRegular (hPf : IsPlayfair X)
    (hReg : IsRegular X) {A : Set X} (hA : IsFlat A) (x : X) :
    ∃! B, IsFlat B ∧ x ∈ B ∧ IsParallel B A := by
  by_cases hxA : x ∈ A
  · refine ⟨A, ⟨hA, hxA, isParallel_refl A⟩, fun B ⟨hB, hxB, hBA⟩ => ?_⟩
    exact Set.Subset.antisymm
            ((hBA.1 x hxB).trans (flatHull_minimal hA (Set.insert_subset hxA le_rfl)))
            ((hBA.2 x hxA).trans (flatHull_minimal hB (Set.insert_subset hxB le_rfl)))
  · by_cases hAne : A.Nonempty
    · obtain ⟨a, haA⟩ := hAne
      by_cases hcard : (2 : Cardinal) < Cardinal.mk X
      · rcases ((playfair_tfae hcard).out 1 2).mp hPf with ⟨hAff, _, h3L⟩
        have hlong : line a x ≠ {a, x} := by
          intro heq
          have h2 : (3 : Cardinal) ≤ Cardinal.mk (line a x) :=
            h3L (line a x) ⟨a, x, fun h => hxA (h ▸ haA), rfl⟩
          rw [heq, mk_pair_eq_two (fun (h : a = x) => hxA (h ▸ haA))] at h2
          norm_num at h2
        have h3 := ((isAffine_tfae_of_isRegular hReg).out 1 3).mp hAff
        exact h3 A hA a haA x hxA hlong
      · have hAeq : A = {a} := by
          ext z; constructor
          · intro hzA
            by_contra hza
            have h3 : Cardinal.mk ({a, z, x} : Set X) = 3 :=
              mk_triple_eq_three (Ne.symm hza) (fun h => hxA (h ▸ haA)) (fun h => hxA (h ▸ hzA))
            exact hcard (calc (2 : Cardinal) < 3 := by norm_num
              _ = Cardinal.mk ({a, z, x} : Set X) := h3.symm
              _ ≤ Cardinal.mk X := Cardinal.mk_set_le _)
          · rintro rfl; exact haA
        subst hAeq
        refine ⟨{x}, ⟨isFlat_singleton x, Set.mem_singleton x,
          ⟨by rintro _ rfl _ rfl; exact subset_flatHull _ (Set.mem_insert _ _),
           by rintro _ rfl _ rfl; exact subset_flatHull _ (Set.mem_insert _ _)⟩⟩,
          fun B ⟨hB, hxB, hBA⟩ => ?_⟩
        ext z; constructor
        · intro hzB
          by_contra hzx
          have hza : z ≠ a := fun h => hxA (by
            have hEq : B = {a} := Set.Subset.antisymm
              ((hBA.1 z hzB).trans (flatHull_minimal (isFlat_singleton a)
              (Set.insert_subset h le_rfl)))
              ((hBA.2 z h).trans (flatHull_minimal hB (Set.insert_subset hzB le_rfl)))
            exact hEq ▸ hxB)
          have h3 : Cardinal.mk ({a, x, z} : Set X) = 3 :=
            mk_triple_eq_three (fun h => hxA (h ▸ Set.mem_singleton a)) hza.symm (Ne.symm hzx)
          exact hcard (calc (2 : Cardinal) < 3 := by norm_num
            _ = Cardinal.mk ({a, x, z} : Set X) := h3.symm
            _ ≤ Cardinal.mk X := Cardinal.mk_set_le _)
        · rintro rfl; exact hxB
    · have hAeq : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hAne
      subst hAeq
      refine ⟨{x}, ⟨isFlat_singleton x, Set.mem_singleton x,
        ⟨by rintro _ rfl _ rfl; exact subset_flatHull _ (Set.mem_insert _ _),
         by rintro _ ⟨⟩⟩⟩,
        fun B ⟨_, hxB, hBA⟩ => ?_⟩
      exact Set.Subset.antisymm
        ((hBA.1 x hxB).trans (flatHull_minimal (isFlat_singleton x)
          (Set.insert_subset (Set.mem_singleton x) (Set.empty_subset _))))
        (Set.singleton_subset_iff.mpr hxB)

/-- **Theorem 6.6.4.** For every liner `X`, the following conditions are equivalent:
1. `X` is Playfair and regular;
2. `X` is Bolyai, 3-ranked, and parallelity on lines is transitive. -/
theorem isPlayfair_and_isRegular_iff (X : Type u) [Liner X] :
    (IsPlayfair X ∧ IsRegular X) ↔
      (IsBolyai X ∧ IsKRanked X 3 ∧
        ∀ A B C : Set X, IsLine A → IsLine B → IsLine C →
          IsParallel A B → IsParallel B C → IsParallel A C) := by
  have eq_of_par_inter : ∀ {F G : Set X}, IsFlat F → IsFlat G → IsParallel F G →
      (F ∩ G).Nonempty → F = G := fun hF hG hFG ⟨p, hpF, hpG⟩ =>
    Set.Subset.antisymm
      ((hFG.1 p hpF).trans (flatHull_minimal hG (Set.insert_subset hpG le_rfl)))
      ((hFG.2 p hpG).trans (flatHull_minimal hF (Set.insert_subset hpF le_rfl)))
  constructor
  · rintro ⟨hPf, hReg⟩
    have hR : IsRanked X := (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
    refine ⟨isBolyai_of_isPlayfair hPf, hR.isKRanked 3, fun A B C hA hB hC hAB hBC => ?_⟩
    have hProclus := isProclus_of_isPlayfair hPf
    have hWM : IsWeaklyModular X := ((playfair_weaklyModular_tfae hPf).out 2 1).mp hReg
    have hWM2 : IsRanked X ∧ ∀ P Q : Set X, IsPlane P → IsPlane Q →
        rank (P ∪ Q) = 4 → ∀ x : X, P ∩ Q ≠ {x} :=
      ((weaklyModular_char_tfae (X := X)).out 1 2).mp hWM
    have hPlaneInter := hWM2.2
    have hAflat := isFlat_of_isLine hA
    have hBflat := isFlat_of_isLine hB
    have hCflat := isFlat_of_isLine hC
    obtain ⟨a, haA, _, _, _⟩ := hA.exists_two_ne
    obtain ⟨c, hcC, _, _, _⟩ := hC.exists_two_ne
    by_cases haB : a ∈ B
    · exact eq_of_par_inter hAflat hBflat hAB ⟨a, haA, haB⟩ ▸ hBC
    by_cases hcB : c ∈ B
    · exact eq_of_par_inter hBflat hCflat hBC ⟨c, hcB, hcC⟩ ▸ hAB
    have hABdisj : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxA, hxB⟩ =>
      haB (eq_of_par_inter hAflat hBflat hAB ⟨x, hxA, hxB⟩ ▸ haA)
    have hCBdisj : C ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hxC, hxB⟩ =>
      hcB ((eq_of_par_inter hBflat hCflat hBC ⟨x, hxB, hxC⟩).symm ▸ hcC)
    have hAC : rank (A ∪ C) ≤ 3 := by
      set P₁ := flatHull (insert a B)
      set P₂ := flatHull (insert c B)
      have hP₁ : IsPlane P₁ := isPlane_flatHull_insert hB haB
      have hP₂ : IsPlane P₂ := isPlane_flatHull_insert hB hcB
      have hAP₁ : A ⊆ P₁ := hAB.1 a haA
      have hCP₂ : C ⊆ P₂ := hBC.2 c hcC
      by_cases hcP₁ : c ∈ P₁
      · have hP₂P₁ : P₂ ⊆ P₁ := flatHull_minimal hP₁.1
          (Set.insert_subset hcP₁ ((Set.subset_insert a B).trans (subset_flatHull _)))
        exact (rank_mono (Set.union_subset hAP₁ (hCP₂.trans hP₂P₁))).trans hP₁.2.le
      · set P₃ := flatHull (insert c A)
        have hcA : c ∉ A := fun h => hcP₁ (hAP₁ h)
        have hP₃ : IsPlane P₃ := isPlane_flatHull_insert hA hcA
        by_cases hrk : rank (P₂ ∪ P₃) ≤ 3
        · have hEq : P₂ = flatHull (P₂ ∪ P₃) := hR P₂ (flatHull (P₂ ∪ P₃)) hP₂.1
            (isFlat_flatHull _) (Set.subset_union_left.trans (subset_flatHull _))
            (le_antisymm ((rank_mono Set.subset_union_left).trans (rank_flatHull _).symm.le)
              ((rank_flatHull _).le.trans (hrk.trans hP₂.2.symm.le)))
            (hP₂.2 ▸ by norm_num)
          have hAP₂ : A ⊆ P₂ := hEq ▸ ((Set.subset_insert c A).trans (subset_flatHull _)).trans
            (Set.subset_union_right.trans (subset_flatHull _))
          exact (rank_mono (Set.union_subset hAP₂ hCP₂)).trans hP₂.2.le
        · have hlt : (3 : Cardinal) < rank (P₂ ∪ P₃) := lt_of_not_ge hrk
          have hle4 : rank (P₂ ∪ P₃) ≤ 4 := by
            have hsub : P₂ ∪ P₃ ⊆ flatHull (insert c P₁) := Set.union_subset
              (flatHull_minimal (isFlat_flatHull _)
                (Set.insert_subset (subset_flatHull _ (Set.mem_insert c P₁))
                  (((Set.subset_insert a B).trans (subset_flatHull _)).trans
                    ((Set.subset_insert c P₁).trans (subset_flatHull _)))))
              (flatHull_minimal (isFlat_flatHull _)
                (Set.insert_subset (subset_flatHull _ (Set.mem_insert c P₁))
                  (hAP₁.trans ((Set.subset_insert c P₁).trans (subset_flatHull _)))))
            calc rank (P₂ ∪ P₃) ≤ rank (flatHull (insert c P₁)) := rank_mono hsub
              _ = rank (insert c P₁) := rank_flatHull _
              _ ≤ rank P₁ + relRank P₁ (insert c P₁) := rank_le_add_relRank _ _
              _ ≤ 3 + 1 := add_le_add hP₁.2.le
                ((relRank_le_mk_of_subset (C := {c}) (by
                  rw [Set.union_singleton]; exact subset_flatHull _)).trans (by simp))
              _ = 4 := by norm_num
          have hrk4 : rank (P₂ ∪ P₃) = 4 := by
            have :=
              cardinal_eq_succ_of_lt_of_le (n := 3) (by simpa using hlt) (by norm_num; exact hle4)
            simpa [show ((3 : ℕ) : Cardinal) + 1 = 4 by norm_num] using this
          have hne : P₂ ∩ P₃ ≠ {c} := hPlaneInter P₂ P₃ hP₂ hP₃ hrk4 c
          have hc23 : c ∈ P₂ ∩ P₃ := ⟨subset_flatHull _ (Set.mem_insert c B),
            subset_flatHull _ (Set.mem_insert c A)⟩
          obtain ⟨d, hd23, hdc⟩ : ∃ d ∈ P₂ ∩ P₃, d ≠ c := by
            by_contra hall
            push Not at hall
            exact hne (Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr (hall x hx))
              (Set.singleton_subset_iff.mpr hc23))
          have hP₃P₁ : P₃ ∩ P₁ = A := Set.Subset.antisymm
            (fun y ⟨hyP₃, hyP₁⟩ => by
              by_contra hyA
              have hc_in := (isRanked_iff_hasExchange.mp hR) A hAflat c hcA y hyP₃ hyA
              exact hcP₁ (flatHull_minimal hP₁.1 (Set.insert_subset hyP₁ hAP₁) hc_in))
            (Set.subset_inter ((Set.subset_insert c A).trans (subset_flatHull _)) hAP₁)
          have hLdisj : line c d ∩ B = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hxL hxB
            have hxP₃ : x ∈ P₃ := hP₃.1 c hc23.2 d hd23.2 hxL
            have hxP₁ : x ∈ P₁ := subset_flatHull _ (Set.mem_insert_of_mem a hxB)
            have hxA : x ∈ A := hP₃P₁ ▸ ⟨hxP₃, hxP₁⟩
            exact Set.notMem_empty x (hABdisj ▸ ⟨hxA, hxB⟩)
          have hLmem : line c d ∈ parallelLines P₂ B c := by
            rw [line_comm]
            exact line_mem_parallelLines hP₂ hd23.1 hc23.1 hdc (by rwa [line_comm])
          have hCmem : C ∈ parallelLines P₂ B c :=
            ⟨hC, hcC, fun x hxC => ⟨hCP₂ hxC, fun hxB => Set.notMem_empty x (hCBdisj ▸ ⟨hxC, hxB⟩)⟩⟩
          have hCL : C = line c d := hProclus P₂ B hP₂ hB
            ((Set.subset_insert c B).trans (subset_flatHull _)) c ⟨hc23.1, hcB⟩ hCmem hLmem
          have hCP₃ : C ⊆ P₃ := hCL ▸ hP₃.1 c hc23.2 d hd23.2
          exact (rank_mono (Set.union_subset ((Set.subset_insert c A).trans
            (subset_flatHull _)) hCP₃)).trans hP₃.2.le
    exact isParallel_trans_lines_of_isProclus hProclus hA hB hC hAB hBC hAC
  · rintro ⟨hBol, h3R, hTrans⟩
    -- First show `X` is Proclus, hence Playfair
    have hPro : IsProclus X := by
      intro P L hP hL hLP x ⟨hxP, hxL⟩ Λ₁ hΛ₁ Λ₂ hΛ₂
      have h1L : IsParallel Λ₁ L := (isParallel_lines_iff h3R hΛ₁.1 hL).mpr
        ⟨(rank_mono (Set.union_subset (hΛ₁.2.2.trans Set.sdiff_subset) hLP)).trans_eq hP.2,
          Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hzL⟩ => (hΛ₁.2.2 hz1).2 hzL)⟩
      have h2L : IsParallel Λ₂ L := (isParallel_lines_iff h3R hΛ₂.1 hL).mpr
        ⟨(rank_mono (Set.union_subset (hΛ₂.2.2.trans Set.sdiff_subset) hLP)).trans_eq hP.2,
          Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz2, hzL⟩ => (hΛ₂.2.2 hz2).2 hzL)⟩
      have h12 : IsParallel Λ₁ Λ₂ := hTrans Λ₁ L Λ₂ hΛ₁.1 hL hΛ₂.1 h1L (isParallel_symm h2L)
      exact eq_of_par_inter (isFlat_of_isLine hΛ₁.1) (isFlat_of_isLine hΛ₂.1) h12
        ⟨x, hΛ₁.2.1, hΛ₂.2.1⟩
    have hPf : IsPlayfair X := fun P L hP hL hLP x hx => by
      obtain ⟨Λ, hΛ⟩ := hBol P L hP hL hLP x hx
      exact ⟨Λ, hΛ, fun Λ' hΛ' => hPro P L hP hL hLP x hx hΛ' hΛ⟩
    refine ⟨hPf, ?_⟩
    by_cases hcard : (2 : Cardinal) < Cardinal.mk X
    swap
    · intro A hA o hoA u huA
      have hAeq : A = {o} := by
        ext z; constructor
        · intro hzA
          by_contra hzo
          have h3 : Cardinal.mk ({o, z, u} : Set X) = 3 :=
            mk_triple_eq_three (Ne.symm hzo) (fun h => huA (h ▸ hoA)) (fun h => huA (h ▸ hzA))
          exact hcard (calc (2 : Cardinal) < 3 := by norm_num
            _ = Cardinal.mk ({o, z, u} : Set X) := h3.symm
            _ ≤ Cardinal.mk X := Cardinal.mk_set_le _)
        · rintro rfl; exact hoA
      subst hAeq
      have hline : line o u = {o, u} := by
        ext z; constructor
        · intro hz
          by_contra hnot
          have hzo : z ≠ o := fun h => hnot (Or.inl h)
          have hzu : z ≠ u := fun h => hnot (Or.inr h)
          have h3 : Cardinal.mk ({o, u, z} : Set X) = 3 :=
            mk_triple_eq_three (fun h => huA (h ▸ Set.mem_singleton o)) hzo.symm hzu.symm
          exact hcard (calc (2 : Cardinal) < 3 := by norm_num
            _ = Cardinal.mk ({o, u, z} : Set X) := h3.symm
            _ ≤ Cardinal.mk X := Cardinal.mk_set_le _)
        · exact fun hz => pair_subset_line o u hz
      rw [show insert u ({o} : Set X) = {o, u} by ext; simp [or_comm], flatHull_pair]
      ext z; simp only [mem_lineUnion, Set.mem_singleton_iff, exists_eq_left]
      constructor
      · intro hz; exact ⟨z, hz, pair_subset_line o z (Or.inr rfl)⟩
      · rintro ⟨w, hw, hzw⟩
        exact isFlat_line o u o (pair_subset_line o u (Or.inl rfl)) w hw hzw
    rcases ((playfair_tfae hcard).out 1 2).mp hPf with ⟨hAff, h3Reg, _⟩
    -- Prove `IsRegular X`: `lineUnion A (line o u)` is flat for every flat `A`, `o ∈ A`, `u ∉ A`
    intro A hA o hoA u huA
    suffices hFlat : IsFlat (lineUnion A (line o u)) by
      exact Set.Subset.antisymm
        (flatHull_minimal hFlat (Set.insert_subset
          (mem_lineUnion.mpr ⟨o, hoA, u, pair_subset_line o u (Or.inr rfl),
          pair_subset_line o u (Or.inr rfl)⟩)
          (fun a ha => mem_lineUnion.mpr ⟨a, ha, o, pair_subset_line o u (Or.inl rfl),
            pair_subset_line a o (Or.inl rfl)⟩)))
        (fun z hz => by
          obtain ⟨a, haA, w, hwou, hzaw⟩ := mem_lineUnion.mp hz
          have hw_in : w ∈ flatHull (insert u A) :=
            isFlat_flatHull _ o (subset_flatHull _ (Set.mem_insert_of_mem u hoA))
              u (subset_flatHull _ (Set.mem_insert u A)) hwou
          exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem u haA)) w hw_in hzaw)
    by_contra hnotFlat
    simp only [IsFlat, Set.subset_def, not_forall] at hnotFlat
    obtain ⟨x, hxΛ, y, hyΛ, z, hzxy, hzΛ⟩ := hnotFlat
    have hxy : x ≠ y := fun h =>
      hzΛ (by subst h; rw [line_self, Set.mem_singleton_iff] at hzxy; exact hzxy ▸ hxΛ)
    have hnotboth : ¬(x ∈ A ∪ line o u ∧ y ∈ A ∪ line o u) := by
      rintro ⟨hxU, hyU⟩
      rcases hxU with hxA | hxou <;> rcases hyU with hyA | hyou
      · exact hzΛ (mem_lineUnion.mpr ⟨z, hA x hxA y hyA hzxy, o,
          pair_subset_line o u (Or.inl rfl), pair_subset_line z o (Or.inl rfl)⟩)
      · exact hzΛ (mem_lineUnion.mpr ⟨x, hxA, y, hyou, hzxy⟩)
      · exact hzΛ (mem_lineUnion.mpr ⟨y, hyA, x, hxou, by rwa [line_comm]⟩)
      · exact hzΛ (mem_lineUnion.mpr ⟨o, hoA, z, isFlat_line o u x hxou y hyou hzxy,
          pair_subset_line o z (Or.inr rfl)⟩)
    -- WLOG `y ∉ A ∪ line o u`
    suffices hWLOG : ∀ x y, x ∈ lineUnion A (line o u) → y ∈ lineUnion A (line o u) →
        z ∈ line x y → y ∉ A ∪ line o u → False by
      by_cases hyU : y ∈ A ∪ line o u
      · exact hWLOG y x hyΛ hxΛ (by rwa [line_comm]) (fun hxU => hnotboth ⟨hxU, hyU⟩)
      · exact hWLOG x y hxΛ hyΛ hzxy hyU
    clear hxΛ hyΛ hzxy hxy hnotboth x y
    intro x y hxΛ hyΛ hzxy hyU
    have hyA : y ∉ A := fun h => hyU (Or.inl h)
    have hyou : y ∉ line o u := fun h => hyU (Or.inr h)
    obtain ⟨b, hbA, u', hu'ou, hybu'⟩ := mem_lineUnion.mp hyΛ
    have hu'o : u' ≠ o := fun h => hyA (hA b hbA o hoA (h ▸ hybu'))
    have hbo : b ≠ o := fun h => hyou (by
      have h' : y ∈ line o u' := h ▸ hybu'
      exact isFlat_line o u o (pair_subset_line o u (Or.inl rfl)) u' hu'ou h')
    have hline_ou' : line o u' = line o u :=
      IsLine.line_eq ⟨o, u, fun h => huA (h ▸ hoA), rfl⟩
        (pair_subset_line o u (Or.inl rfl)) hu'ou hu'o.symm
    have hyob : y ∉ line o b := fun h => hyA (hA o hoA b hbA h)
    -- By affinity, unique `v ∈ line o u'` with `line v y ∩ line o b = ∅`
    obtain ⟨v, hvou', hv_iff⟩ := hAff o b u' y ⟨hybu', hyob⟩
    have hvy_ob : line v y ∩ line o b = ∅ := (hv_iff v hvou').mp rfl
    have hvou : v ∈ line o u := hline_ou' ▸ hvou'
    have hvy_ne : v ≠ y := fun h => hyou (h ▸ hvou)
    have hvy_line : IsLine (line v y) := ⟨v, y, hvy_ne, rfl⟩
    have hob_line : IsLine (line o b) := ⟨o, b, hbo.symm, rfl⟩
    have hvy_par_ob : IsParallel (line v y) (line o b) := by
      refine (isParallel_lines_iff h3R hvy_line hob_line).mpr ⟨?_, Or.inr hvy_ob⟩
      have hsub : line v y ∪ line o b ⊆ flatHull {o, b, u'} := by
        refine Set.union_subset ?_ ?_
        · exact isFlat_flatHull _ v
            (isFlat_flatHull _ o (subset_flatHull _ (by simp)) u'
            (subset_flatHull _ (by simp)) hvou')
            y (isFlat_flatHull _ b (subset_flatHull _ (by simp)) u'
            (subset_flatHull _ (by simp)) hybu')
        · exact isFlat_flatHull _ o (subset_flatHull _ (by simp)) b (subset_flatHull _ (by simp))
      exact (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three o b u')
    -- Helper: unique parallel line to `line v y` through any point `p ∉ line v y`
    have ex_par_vy : ∀ p ∉ line v y, ∃ L, IsLine L ∧ p ∈ L ∧ IsParallel L (line v y) := by
      intro p hp
      have hPp : IsPlane (flatHull (insert p (line v y))) := isPlane_flatHull_insert hvy_line hp
      obtain ⟨L, hLmem⟩ := hBol _ (line v y) hPp hvy_line
        ((Set.subset_insert p _).trans (subset_flatHull _)) p
        ⟨subset_flatHull _ (Set.mem_insert p _), hp⟩
      refine ⟨L, hLmem.1, hLmem.2.1,
        (isParallel_lines_iff h3R hLmem.1 hvy_line).mpr ⟨?_, Or.inr ?_⟩⟩
      · exact (rank_mono (Set.union_subset (hLmem.2.2.trans Set.sdiff_subset)
          ((Set.subset_insert p _).trans (subset_flatHull _)))).trans_eq hPp.2
      · exact Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htL, htvy⟩ => (hLmem.2.2 htL).2 htvy
    -- `x ∉ flatHull {o, b, u'}` by 3-regularity
    have hx_not_P : x ∉ flatHull {o, b, u'} := by
      intro hxP
      have hzP : z ∈ flatHull {o, b, u'} :=
        isFlat_flatHull _ x hxP y
          (isFlat_flatHull _ b (subset_flatHull _ (by simp)) u'
          (subset_flatHull _ (by simp)) hybu') hzxy
      have hP_eq : flatHull {o, b, u'} = flatHull (insert u' ({o, b} : Set X)) := by
        congr 1; ext t; simp [or_comm, or_left_comm]
      have hu'ob : u' ∉ flatHull ({o, b} : Set X) := by
        rw [flatHull_pair]
        exact fun h => hyA (hA b hbA u' (hA o hoA b hbA h) hybu')
      have hmk2 : Cardinal.mk ({o, b} : Set X) < 3 :=
        (mk_pair_le_two o b).trans_lt (by norm_num)
      rw [hP_eq, h3Reg {o, b} hmk2 o (subset_flatHull _ (by simp)) u' hu'ob,
        flatHull_pair, mem_lineUnion] at hzP
      obtain ⟨s, hsob, t, htou', hzst⟩ := hzP
      exact hzΛ (mem_lineUnion.mpr ⟨s, hA o hoA b hbA hsob, t, hline_ou' ▸ htou', hzst⟩)
    have hz_not_vy : z ∉ line v y := by
      intro hzvy
      have hzy : z ≠ y := fun h => hzΛ (h ▸ hyΛ)
      have hline_zy : line z y = line v y :=
        IsLine.line_eq hvy_line hzvy (pair_subset_line v y (Or.inr rfl)) hzy
      have hxvy : x ∈ line v y := hline_zy ▸ (by
        have hline_xy : line x y = line z y :=
          (IsLine.line_eq ⟨x, y, fun h =>
            hzΛ (by subst h; rw [line_self, Set.mem_singleton_iff] at hzxy; exact hzxy ▸ hxΛ), rfl⟩
            hzxy (pair_subset_line x y (Or.inr rfl)) hzy).symm
        exact hline_xy ▸ pair_subset_line x y (Or.inl rfl))
      exact hx_not_P (isFlat_flatHull _ v
        (isFlat_flatHull _ o (subset_flatHull _ (by simp)) u' (subset_flatHull _ (by simp)) hvou')
        y (isFlat_flatHull _ b (subset_flatHull _ (by simp)) u'
        (subset_flatHull _ (by simp)) hybu') hxvy)
    -- Show `line x y ∩ A = ∅`
    have hxyA : line x y ∩ A = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x' ⟨hx'xy, hx'A⟩
      have hx'y : x' ≠ y := fun h => hyA (h ▸ hx'A)
      have hline_x'y : line x' y = line x y :=
        IsLine.line_eq ⟨x, y, fun h =>
          hzΛ (by subst h; rw [line_self, Set.mem_singleton_iff] at hzxy; exact hzxy ▸ hxΛ), rfl⟩
          hx'xy (pair_subset_line x y (Or.inr rfl)) hx'y
      have hx'vy : x' ∉ line v y := fun h => by
        have : line x' y = line v y :=
          IsLine.line_eq hvy_line h (pair_subset_line v y (Or.inr rfl)) hx'y
        exact hz_not_vy (this ▸ hline_x'y ▸ hzxy)
      obtain ⟨L, hLline, hx'L, hLpar⟩ := ex_par_vy x' hx'vy
      have hLob : IsParallel L (line o b) :=
        hTrans L (line v y) (line o b) hLline hvy_line hob_line hLpar hvy_par_ob
      have hLA : L ⊆ A :=
        (hLob.1 x' hx'L).trans (flatHull_minimal hA (Set.insert_subset hx'A (hA o hoA b hbA)))
      have hzv : z ≠ v := fun h => hz_not_vy (h ▸ pair_subset_line v y (Or.inl rfl))
      have hvz_line : IsLine (line v z) := ⟨v, z, hzv.symm, rfl⟩
      have hvz_sub : line v z ⊆ flatHull (insert x' (line v y)) := by
        have hz_in : z ∈ flatHull (insert x' (line v y)) :=
          isFlat_flatHull _ x' (subset_flatHull _ (Set.mem_insert x' _))
            y (subset_flatHull _ (Set.mem_insert_of_mem x' (pair_subset_line v y (Or.inr rfl))))
            (hline_x'y ▸ hzxy)
        exact isFlat_flatHull _ v (subset_flatHull _ (Set.mem_insert_of_mem x'
          (pair_subset_line v y (Or.inl rfl)))) z hz_in
      have hvz_ne_vy : line v z ≠ line v y :=
        fun h => hz_not_vy (h ▸ pair_subset_line v z (Or.inr rfl))
      have hne_inter : (line v z ∩ L).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hP' : IsPlane (flatHull (insert x' (line v y))) :=
          isPlane_flatHull_insert hvy_line hx'vy
        have hL_in_P' : L ⊆ flatHull (insert x' (line v y)) := hLpar.1 x' hx'L
        have hvL : v ∉ L := fun hvL => hx'vy ((eq_of_par_inter (isFlat_of_isLine hLline)
          (isFlat_of_isLine hvy_line) hLpar ⟨v, hvL, pair_subset_line v y (Or.inl rfl)⟩) ▸ hx'L)
        have hvz_mem : line v z ∈ parallelLines (flatHull (insert x' (line v y))) L v :=
          ⟨hvz_line, pair_subset_line v z (Or.inl rfl), fun t ht =>
            ⟨hvz_sub ht, fun htL => Set.notMem_empty t (hempty ▸ ⟨ht, htL⟩)⟩⟩
        have hvy_mem : line v y ∈ parallelLines (flatHull (insert x' (line v y))) L v :=
          ⟨hvy_line, pair_subset_line v y (Or.inl rfl), fun t ht =>
            ⟨subset_flatHull _ (Set.mem_insert_of_mem x' ht), fun htL =>
              hx'vy ((eq_of_par_inter (isFlat_of_isLine hLline)
                (isFlat_of_isLine hvy_line) hLpar ⟨t, htL, ht⟩) ▸ hx'L)⟩⟩
        exact hvz_ne_vy (hPro _ L hP' hLline hL_in_P' v ⟨subset_flatHull _ (Set.mem_insert_of_mem x'
          (pair_subset_line v y (Or.inl rfl))), hvL⟩ hvz_mem hvy_mem)
      obtain ⟨α, hαvz, hαL⟩ := hne_inter
      have hv_not_A : v ∉ A := fun hvA => by
        have : v = o := by
          by_contra hvo
          have : line o v = line o u := IsLine.line_eq ⟨o, u, fun h => huA (h ▸ hoA), rfl⟩
            (pair_subset_line o u (Or.inl rfl)) hvou (Ne.symm hvo)
          exact huA (hA o hoA v hvA (this ▸ pair_subset_line o u (Or.inr rfl)))
        exact Set.notMem_empty o (hvy_ob ▸ ⟨this ▸ pair_subset_line v y (Or.inl rfl),
          pair_subset_line o b (Or.inl rfl)⟩)
      have hαv : α ≠ v := fun h => hv_not_A (h ▸ hLA hαL)
      have hz_in_αv : z ∈ line α v :=
        (IsLine.line_eq hvz_line hαvz (pair_subset_line v z (Or.inl rfl)) hαv).symm ▸
          pair_subset_line v z (Or.inr rfl)
      exact hzΛ (mem_lineUnion.mpr ⟨α, hLA hαL, v, hvou, hz_in_αv⟩)
    -- Now `x ∈ lineUnion A (line o u)` gives `a ∈ A, w ∈ line o u` with `x ∈ line a w`
    obtain ⟨a, haA, w, hwou, hxaw⟩ := mem_lineUnion.mp hxΛ
    have havy : a ∉ line v y := fun h => by
      have ha_in_P : a ∈ flatHull {o, b, u'} :=
        isFlat_flatHull _ v (isFlat_flatHull _ o (subset_flatHull _ (by simp)) u'
          (subset_flatHull _ (by simp)) hvou')
          y (isFlat_flatHull _ b (subset_flatHull _ (by simp)) u'
          (subset_flatHull _ (by simp)) hybu') h
      have hw_in_P : w ∈ flatHull {o, b, u'} :=
        isFlat_flatHull _ o (subset_flatHull _ (by simp)) u' (subset_flatHull _ (by simp))
        (hline_ou'.symm ▸ hwou)
      exact hx_not_P (isFlat_flatHull _ a ha_in_P w hw_in_P hxaw)
    obtain ⟨L, hLline, haL, hLpar⟩ := ex_par_vy a havy
    have hLob : IsParallel L (line o b) :=
      hTrans L (line v y) (line o b) hLline hvy_line hob_line hLpar hvy_par_ob
    have hLA : L ⊆ A :=
      (hLob.1 a haL).trans (flatHull_minimal hA (Set.insert_subset haA (hA o hoA b hbA)))
    have hwv : w ≠ v := by
      intro hwv; subst hwv
      have hzv : z ≠ w := fun h => hz_not_vy (h ▸ pair_subset_line w y (Or.inl rfl))
      have hvz_line : IsLine (line w z) := ⟨w, z, hzv.symm, rfl⟩
      have hvz_ne_vy : line w z ≠ line w y :=
        fun h => hz_not_vy (h ▸ pair_subset_line w z (Or.inr rfl))
      have hvz_sub : line w z ⊆ flatHull (insert a (line w y)) := by
        have hx_in : x ∈ flatHull (insert a (line w y)) :=
          isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert a _))
            w (subset_flatHull _ (Set.mem_insert_of_mem a (pair_subset_line w y (Or.inl rfl)))) hxaw
        have hz_in : z ∈ flatHull (insert a (line w y)) :=
          isFlat_flatHull _ x hx_in y (subset_flatHull _ (Set.mem_insert_of_mem a
            (pair_subset_line w y (Or.inr rfl)))) hzxy
        exact isFlat_flatHull _ w (subset_flatHull _ (Set.mem_insert_of_mem a
          (pair_subset_line w y (Or.inl rfl)))) z hz_in
      have hne_inter : (line w z ∩ L).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hP' : IsPlane (flatHull (insert a (line w y))) := isPlane_flatHull_insert hvy_line havy
        have hL_in_P' : L ⊆ flatHull (insert a (line w y)) := hLpar.1 a haL
        have hvL : w ∉ L := fun hvL => havy ((eq_of_par_inter (isFlat_of_isLine hLline)
          (isFlat_of_isLine hvy_line) hLpar ⟨w, hvL, pair_subset_line w y (Or.inl rfl)⟩) ▸ haL)
        have hvz_mem : line w z ∈ parallelLines (flatHull (insert a (line w y))) L w :=
          ⟨hvz_line, pair_subset_line w z (Or.inl rfl), fun t ht =>
            ⟨hvz_sub ht, fun htL => Set.notMem_empty t (hempty ▸ ⟨ht, htL⟩)⟩⟩
        have hvy_mem : line w y ∈ parallelLines (flatHull (insert a (line w y))) L w :=
          ⟨hvy_line, pair_subset_line w y (Or.inl rfl), fun t ht =>
            ⟨subset_flatHull _ (Set.mem_insert_of_mem a ht), fun htL =>
              havy ((eq_of_par_inter (isFlat_of_isLine hLline)
                (isFlat_of_isLine hvy_line) hLpar ⟨t, htL, ht⟩) ▸ haL)⟩⟩
        exact hvz_ne_vy (hPro _ L hP' hLline hL_in_P' w ⟨subset_flatHull _ (Set.mem_insert_of_mem a
          (pair_subset_line w y (Or.inl rfl))), hvL⟩ hvz_mem hvy_mem)
      obtain ⟨α, hαvz, hαL⟩ := hne_inter
      have hαv : α ≠ w := fun h => by
        have hvL : w ∈ L := h ▸ hαL
        exact havy ((eq_of_par_inter (isFlat_of_isLine hLline)
          (isFlat_of_isLine hvy_line) hLpar ⟨w, hvL, pair_subset_line w y (Or.inl rfl)⟩) ▸ haL)
      have hz_in_αv : z ∈ line α w :=
        (IsLine.line_eq hvz_line hαvz (pair_subset_line w z (Or.inl rfl)) hαv).symm ▸
          pair_subset_line w z (Or.inr rfl)
      exact hzΛ (mem_lineUnion.mpr ⟨α, hLA hαL, w, hvou, hz_in_αv⟩)
    -- Since `w ≠ v` and `line v y ∩ line o b = ∅`, affinity gives `b' ∈ line w y ∩ line o b`
    have hwy_ob_ne : (line w y ∩ line o b).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hwv ((hv_iff w (hline_ou'.symm ▸ hwou)).mpr hempty).symm
    obtain ⟨b', hb'wy, hb'ob⟩ := hwy_ob_ne
    have hb'A : b' ∈ A := hA o hoA b hbA hb'ob
    have hab' : a ≠ b' := fun h => by
      subst h
      have hwy : w ≠ y := fun h' => hyou (h' ▸ hwou)
      have haw : a ≠ w := fun h' => by
        rw [← h', line_self, Set.mem_singleton_iff] at hxaw
        exact Set.notMem_empty x (hxyA ▸ ⟨pair_subset_line x y (Or.inl rfl), hxaw ▸ haA⟩)
      have hline_aw : line a w = line w y :=
        IsLine.line_eq ⟨w, y, hwy, rfl⟩ hb'wy (pair_subset_line w y (Or.inl rfl)) haw
      exact Set.notMem_empty a (hxyA ▸ ⟨by
        have hxy_ne : x ≠ y := fun h' =>
          hzΛ (by subst h'; rw [line_self, Set.mem_singleton_iff] at hzxy; exact hzxy ▸ hxΛ)
        have hline_xy : line x y = line w y :=
          IsLine.line_eq ⟨w, y, hwy, rfl⟩ (hline_aw ▸ hxaw)
          (pair_subset_line w y (Or.inr rfl)) hxy_ne
        exact hline_xy ▸ hb'wy, haA⟩)
    -- Now `z ∈ line x y ⊆ flatHull (insert w (line a b'))`,
    -- and `line w z` meets `line a b'` by Proclus
    have hab'_line : IsLine (line a b') := ⟨a, b', hab', rfl⟩
    have hw_not_ab' : w ∉ line a b' := fun hw =>
      Set.notMem_empty x (hxyA ▸ ⟨pair_subset_line x y (Or.inl rfl),
        hA a haA w (hA a haA b' hb'A hw) hxaw⟩)
    have hP'' : IsPlane (flatHull (insert w (line a b'))) :=
      isPlane_flatHull_insert hab'_line hw_not_ab'
    have hxy_sub_P'' : line x y ⊆ flatHull (insert w (line a b')) := by
      have hx_in : x ∈ flatHull (insert w (line a b')) :=
        isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert_of_mem w
        (pair_subset_line a b' (Or.inl rfl))))
          w (subset_flatHull _ (Set.mem_insert w _)) hxaw
      have hy_in : y ∈ flatHull (insert w (line a b')) := by
        have hwb' : w ≠ b' := fun h => hw_not_ab' (h ▸ pair_subset_line a b' (Or.inr rfl))
        have hy_wb' : y ∈ line w b' :=
          (IsLine.line_eq ⟨w, y, fun h => hyou (h ▸ hwou), rfl⟩
            (pair_subset_line w y (Or.inl rfl)) hb'wy hwb').symm ▸ pair_subset_line w y (Or.inr rfl)
        exact isFlat_flatHull _ w (subset_flatHull _ (Set.mem_insert w _))
          b' (subset_flatHull _ (Set.mem_insert_of_mem w
          (pair_subset_line a b' (Or.inr rfl)))) hy_wb'
      exact isFlat_flatHull _ x hx_in y hy_in
    have hzw : z ≠ w := fun h =>
      hzΛ (h ▸ mem_lineUnion.mpr ⟨o, hoA, w, hwou, pair_subset_line o w (Or.inr rfl)⟩)
    have hwz_line : IsLine (line w z) := ⟨w, z, hzw.symm, rfl⟩
    have hne_inter : (line w z ∩ line a b').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hxy_ne : x ≠ y := fun h =>
        hzΛ (by subst h; rw [line_self, Set.mem_singleton_iff] at hzxy; exact hzxy ▸ hxΛ)
      have hxy_line : IsLine (line x y) := ⟨x, y, hxy_ne, rfl⟩
      have hxy_disj : line x y ∩ line a b' = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htxy, htab'⟩ =>
          Set.notMem_empty t (hxyA ▸ ⟨htxy, hA a haA b' hb'A htab'⟩)
      have hwz_mem : line w z ∈ parallelLines (flatHull (insert w (line a b'))) (line a b') z :=
        ⟨hwz_line, pair_subset_line w z (Or.inr rfl), fun t ht =>
          ⟨isFlat_flatHull _ w (subset_flatHull _ (Set.mem_insert w _)) z (hxy_sub_P'' hzxy) ht,
            fun htab' => Set.notMem_empty t (hempty ▸ ⟨ht, htab'⟩)⟩⟩
      have hxy_mem : line x y ∈ parallelLines (flatHull (insert w (line a b'))) (line a b') z :=
        ⟨hxy_line, hzxy, fun t ht =>
          ⟨hxy_sub_P'' ht, fun htab' => Set.notMem_empty t (hxy_disj ▸ ⟨ht, htab'⟩)⟩⟩
      have heq :=
        hPro _ (line a b') hP'' hab'_line ((Set.subset_insert w _).trans (subset_flatHull _)) z
        ⟨hxy_sub_P'' hzxy, fun h => Set.notMem_empty z (hxy_disj ▸ ⟨hzxy, h⟩)⟩ hwz_mem hxy_mem
      have hw_in_xy : w ∈ line x y := heq ▸ pair_subset_line w z (Or.inl rfl)
      have hb'_in_xy : b' ∈ line x y := by
        have hwy : w ≠ y := fun h => hyou (h ▸ hwou)
        exact (IsLine.line_eq hxy_line hw_in_xy (pair_subset_line x y (Or.inr rfl)) hwy) ▸ hb'wy
      exact Set.notMem_empty b' (hxyA ▸ ⟨hb'_in_xy, hb'A⟩)
    obtain ⟨c, hcwz, hcab'⟩ := hne_inter
    have hcw : c ≠ w := fun h => hw_not_ab' (h ▸ hcab')
    have hz_in_cw : z ∈ line c w :=
      (IsLine.line_eq hwz_line hcwz (pair_subset_line w z (Or.inl rfl)) hcw).symm ▸
        pair_subset_line w z (Or.inr rfl)
    exact hzΛ (mem_lineUnion.mpr ⟨c, hA a haA b' hb'A hcab', w, hwou, hz_in_cw⟩)

private lemma isRegular_subliner_of_isFlat (hReg : IsRegular X) {S : Set X} (hS : IsFlat S) :
    IsRegular S := by
  intro A hA a haA b hbA
  have hAS : IsFlat (Subtype.val '' A) := by
    rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩ z hz
    have hzS : z ∈ S := hS x.1 x.2 y.1 y.2 hz
    exact ⟨⟨z, hzS⟩, hA x hxA y hyA hz, rfl⟩
  have hbS : b.1 ∉ Subtype.val '' A := fun ⟨x, hxA, hxb⟩ => hbA (Subtype.ext hxb ▸ hxA)
  have hEq := hReg (Subtype.val '' A) hAS a.1 ⟨a, haA, rfl⟩ b.1 hbS
  apply Set.Subset.antisymm
  · have hFlat : IsFlat (lineUnion A (line a b)) := by
      intro x hx y hy z hz
      have hsub : Subtype.val '' lineUnion A (line a b) =
          lineUnion (Subtype.val '' A) (line a.1 b.1) := by
        ext t; simp only [Set.mem_image, mem_lineUnion]
        constructor
        · rintro ⟨w, ⟨u, huA, v, hvab, hwuv⟩, rfl⟩
          exact ⟨u.1, ⟨u, huA, rfl⟩, v.1, hvab, hwuv⟩
        · rintro ⟨_, ⟨u, huA, rfl⟩, v, hvab, htuv⟩
          have hvS : v ∈ S := hS a.1 a.2 b.1 b.2 hvab
          have htS : t ∈ S := hS u.1 u.2 v hvS htuv
          exact ⟨⟨t, htS⟩, ⟨u, huA, ⟨v, hvS⟩, hvab, htuv⟩, rfl⟩
      have hx' : x.1 ∈ flatHull (insert b.1 (Subtype.val '' A)) :=
        hEq.symm ▸ hsub ▸ ⟨x, hx, rfl⟩
      have hy' : y.1 ∈ flatHull (insert b.1 (Subtype.val '' A)) :=
        hEq.symm ▸ hsub ▸ ⟨y, hy, rfl⟩
      have hz' : z.1 ∈ lineUnion (Subtype.val '' A) (line a.1 b.1) :=
        hEq ▸ isFlat_flatHull _ x.1 hx' y.1 hy' hz
      rw [← hsub] at hz'
      obtain ⟨w, hw, hzw⟩ := hz'
      exact Subtype.ext hzw ▸ hw
    exact flatHull_minimal hFlat (Set.insert_subset
      (mem_lineUnion.mpr ⟨a, haA, b, pair_subset_line a b (Or.inr rfl),
      pair_subset_line a b (Or.inr rfl)⟩)
      (fun x hxA => mem_lineUnion.mpr ⟨x, hxA, a, pair_subset_line a b (Or.inl rfl),
        pair_subset_line x a (Or.inl rfl)⟩))
  · exact lineUnion_line_subset_flatHull_insert haA

/-- **Proposition 6.6.5.** For any pairwise parallel lines `A, B, C` in a Playfair liner `X`,
the flat `flatHull (A ∪ B ∪ C)` is a regular subliner of `X`. -/
theorem isRegular_flatHull_union_three_parallel_lines
    (hPf : IsPlayfair X) {A B C : Set X} (hA : IsLine A) (hB : IsLine B) (hC : IsLine C)
    (hAB : IsParallel A B) (hBC : IsParallel B C) (hAC : IsParallel A C) :
    IsRegular (flatHull (A ∪ B ∪ C)) := by
  set S := flatHull (A ∪ B ∪ C)
  have hSflat : IsFlat S := isFlat_flatHull _
  by_cases hcard : (2 : Cardinal) < Cardinal.mk X
  swap
  · apply isRegular_subliner_of_isFlat _ hSflat
    intro F hF o hoF u huF
    have hFeq : F = {o} := by
      ext z; constructor
      · intro hzF
        by_contra hzo
        have h3 : Cardinal.mk ({o, z, u} : Set X) = 3 :=
          mk_triple_eq_three (Ne.symm hzo) (fun h => huF (h ▸ hoF)) (fun h => huF (h ▸ hzF))
        exact hcard (calc (2 : Cardinal) < 3 := by norm_num
          _ = Cardinal.mk ({o, z, u} : Set X) := h3.symm
          _ ≤ Cardinal.mk X := Cardinal.mk_set_le _)
      · rintro rfl; exact hoF
    subst hFeq
    rw [show insert u ({o} : Set X) = {o, u} by ext; simp [or_comm], flatHull_pair]
    ext z; simp only [mem_lineUnion, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · intro hz; exact ⟨z, hz, pair_subset_line o z (Or.inr rfl)⟩
    · rintro ⟨w, hw, hzw⟩
      exact isFlat_line o u o (pair_subset_line o u (Or.inl rfl)) w hw hzw
  rcases ((playfair_tfae hcard).out 1 2).mp hPf with ⟨hAff, h3Reg, h3Long⟩
  by_cases h4Long : IsLong X 4
  · exact isRegular_subliner_of_isFlat
      (isPlayfair_and_isRegular_of_isLong_four_isAffine h4Long hAff).2 hSflat
  -- Otherwise `X` is a Hall liner (Steiner + Playfair)
  have hSt : IsSteiner X := by
    obtain ⟨μ, hμ⟩ := isKBalanced_two_of_isAffine hAff
    have hμ3 : (3 : Cardinal) ≤ μ := by
      rw [← hμ.mk_line hA]; exact h3Long A hA
    have hμ4 : μ < 4 := by
      by_contra hge
      push Not at hge
      exact h4Long fun L hL => hge.trans_eq (hμ.mk_line hL).symm
    have hμeq : μ = 3 := by
      have := cardinal_eq_nat_of_le_of_lt (n := 3) (by simpa using hμ3) (by norm_num; exact hμ4)
      simpa using this
    subst hμeq; exact hμ
  have hHall : IsHall X := isHall_iff_isSteiner_and_isPlayfair.mpr ⟨hSt, hPf⟩
  have hStS : IsSteiner S := hSt.subliner_two hSflat
  have hmidS : ∀ x y : S, (midpoint hStS x y).1 = midpoint hSt x.1 y.1 := fun x y => by
    by_cases hxy : x = y
    · subst hxy; rw [midpoint_self, midpoint_self]
    · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      exact (midpoint_eq_of_mem hSt (midpoint_mem_line hStS x y)
        (fun h => midpoint_ne_left hStS hxy (Subtype.ext h))
        (fun h => midpoint_ne_right hStS hxy (Subtype.ext h))).symm
  have hDist : ∀ x y z : X,
      midpoint hSt x (midpoint hSt y z) = midpoint hSt (midpoint hSt x y) (midpoint hSt x z) :=
    ((hall_steiner_tfae hSt).out 1 2).mp hHall
  have hHallS : IsHall S := ((hall_steiner_tfae hStS).out 2 1).mp (fun x y z => by
    apply Subtype.ext
    simp only [hmidS]
    exact hDist x.1 y.1 z.1)
  -- It suffices to show `#S ≤ 27`, ruling out any rank-4 flat of size 81 in `S`
  suffices hScard : Cardinal.mk S ≤ 27 by
    refine ((hall_regular_tfae hHallS).out 7 1).mp ?_
    rintro ⟨F, _, _, hF81⟩
    have hle : (81 : Cardinal) ≤ 27 := hF81 ▸ (Cardinal.mk_set_le F).trans hScard
    norm_num at hle
  -- Choose `e, b ∈ B` distinct, `a ∈ A`, `c ∈ C`
  obtain ⟨e, heB, b, hbB, heb⟩ := hB.exists_two_ne
  obtain ⟨a, haA, _, _, _⟩ := hA.exists_two_ne
  obtain ⟨c, hcC, _, _, _⟩ := hC.exists_two_ne
  have hBeq : B = line e b := (IsLine.line_eq hB heB hbB heb).symm
  have hSeq : S = flatHull {e, a, b, c} := by
    apply Set.Subset.antisymm
    · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset (Set.union_subset ?_ ?_) ?_)
      · exact (hAB.1 a haA).trans (flatHull_minimal (isFlat_flatHull _)
          (Set.insert_subset (subset_flatHull _ (by simp))
            (hBeq ▸ isFlat_flatHull _ e (subset_flatHull _ (by simp)) b
            (subset_flatHull _ (by simp)))))
      · exact hBeq ▸ isFlat_flatHull _ e (subset_flatHull _ (by simp)) b
          (subset_flatHull _ (by simp))
      · exact (hBC.2 c hcC).trans (flatHull_minimal (isFlat_flatHull _)
          (Set.insert_subset (subset_flatHull _ (by simp))
            (hBeq ▸ isFlat_flatHull _ e (subset_flatHull _ (by simp)) b
            (subset_flatHull _ (by simp)))))
    · refine flatHull_minimal hSflat ?_
      rintro t (rfl | rfl | rfl | rfl)
      · exact subset_flatHull _ (Or.inl (Or.inr heB))
      · exact subset_flatHull _ (Or.inl (Or.inl haA))
      · exact subset_flatHull _ (Or.inl (Or.inr hbB))
      · exact subset_flatHull _ (Or.inr hcC)
  -- Setup the commutative Moufang loop `X_e` of exponent 3
  set op := steinerLoopOp hSt e
  obtain ⟨hComm, hLoop, hExp3⟩ := steinerLoopOp_isCommLoop_exp3 hSt e
  change IsCommOp op at hComm
  change IsLoopOp op e at hLoop
  change HasExpThreeOp op e at hExp3
  have hMoufAll : ∀ x : X, IsMoufangOp (steinerLoopOp hSt x) :=
    ((hall_steiner_tfae hSt).out 1 3).mp hHall
  have hMouf : IsMoufangOp op := hMoufAll e
  have heS : e ∈ S := hSeq ▸ subset_flatHull _ (by simp)
  have he_gen : e ∈ subloopGen op {a, b, c} :=
    mem_subloop_e hLoop (isSubloop_subloopGen hLoop {a, b, c})
      (subset_subloopGen ({a, b, c} : Set X) (show a ∈ ({a, b, c} : Set X) by simp))
  have hSsubloop : S = subloopGen op {a, b, c} := by
    apply Set.Subset.antisymm
    · have hgenFlat : IsFlat (subloopGen op {a, b, c}) :=
        ((steiner_isFlat_tfae hSt he_gen).out 2 1).mp (isSubloop_subloopGen hLoop {a, b, c})
      rw [hSeq]
      refine flatHull_minimal hgenFlat ?_
      rintro t (rfl | rfl | rfl | rfl)
      · exact he_gen
      · exact subset_subloopGen _ (by simp)
      · exact subset_subloopGen _ (by simp)
      · exact subset_subloopGen _ (by simp)
    · have hSloop : IsSubloop op S :=
        ((steiner_isFlat_tfae hSt heS).out 1 2).mp hSflat
      refine subloopGen_min ?_ hSloop
      rintro t (rfl | rfl | rfl)
      · exact hSeq ▸ subset_flatHull _ (by simp)
      · exact hSeq ▸ subset_flatHull _ (by simp)
      · exact hSeq ▸ subset_flatHull _ (by simp)
  -- Helper: `midpoint hSt x y = op (op x y) (op x y)` and `op (op z z) (op z z) = z`
  have hop_sq : ∀ z, op z z = midpoint hSt e z := fun z => by
    change midpoint hSt e (midpoint hSt z z) = midpoint hSt e z
    rw [midpoint_self]
  have hmid_eq_sq : ∀ x y, midpoint hSt x y = op (op x y) (op x y) := fun x y => by
    rw [hop_sq]; exact (midpoint_invol hSt e (midpoint hSt x y)).symm
  have hsq_sq : ∀ z, op (op z z) (op z z) = z := fun z => by
    rw [hop_sq, hop_sq, midpoint_invol]
  -- Show `associator hLoop a b c = e`
  have hassoc_abc : op (op a b) c = op a (op b c) := by
    by_contra hnotAssoc
    have hαne : associator hLoop a b c ≠ e :=
      fun h => hnotAssoc ((associator_eq_e_iff hLoop hMouf a b c).mp h)
    -- If any two of `A, B, C` are equal, `a, b, c` lie in a 2-generated subloop,
    -- contradicting `hnotAssoc`
    have h2gen_assoc : ∀ x y : X,
        IsFlat (subloopGen op {e, x, y}) ∧
        ∀ u ∈ subloopGen op {e, x, y}, ∀ v ∈ subloopGen op {e, x, y}, ∀ w ∈ subloopGen op {e, x, y},
          op (op u v) w = op u (op v w) := fun x y => by
      have he_xy : e ∈ subloopGen op {e, x, y} :=
        subset_subloopGen ({e, x, y} : Set X) (by simp)
      exact ⟨((steiner_isFlat_tfae hSt he_xy).out 2 1).mp (isSubloop_subloopGen hLoop {e, x, y}),
        moufang_theorem hComm hLoop hMouf (by rw [(hLoop.1 x).2, (hLoop.1 (op x y)).2])⟩
    have hAB_ne : A ≠ B := fun h => by
      obtain ⟨hF, hAss⟩ := h2gen_assoc b c
      have ha_mem : a ∈ subloopGen op {e, b, c} :=
        hF e (subset_subloopGen _ (by simp)) b (subset_subloopGen _ (by simp)) (hBeq ▸ h ▸ haA)
      exact hnotAssoc (hAss a ha_mem b (subset_subloopGen _ (by simp)) c
          (subset_subloopGen _ (by simp)))
    have hBC_ne : B ≠ C := fun h => by
      obtain ⟨hF, hAss⟩ := h2gen_assoc a b
      have hc_mem : c ∈ subloopGen op {e, a, b} :=
        hF e (subset_subloopGen _ (by simp)) b (subset_subloopGen _ (by simp)) (hBeq ▸ h.symm ▸ hcC)
      exact hnotAssoc (hAss a (subset_subloopGen _ (by simp)) b
          (subset_subloopGen _ (by simp)) c hc_mem)
    have hAC_ne : A ≠ C := fun h => by
      obtain ⟨hF, hAss⟩ := h2gen_assoc a b
      have hBsub : B ⊆ subloopGen op {e, a, b} :=
        hBeq ▸ hF e (subset_subloopGen _ (by simp)) b (subset_subloopGen _ (by simp))
      have hc_mem : c ∈ subloopGen op {e, a, b} :=
        flatHull_minimal hF (Set.insert_subset (subset_subloopGen _ (by simp)) hBsub)
          (hAB.1 a haA (h.symm ▸ hcC))
      exact hnotAssoc (hAss a (subset_subloopGen _ (by simp)) b
          (subset_subloopGen _ (by simp)) c hc_mem)
    have hAB_disj : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htA, htB⟩ =>
      hAB_ne (Set.Subset.antisymm
        ((hAB.1 t htA).trans (flatHull_minimal (isFlat_of_isLine hB)
        (Set.insert_subset htB le_rfl)))
        ((hAB.2 t htB).trans (flatHull_minimal (isFlat_of_isLine hA)
        (Set.insert_subset htA le_rfl))))
    have hBC_disj : B ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htB, htC⟩ =>
      hBC_ne (Set.Subset.antisymm
        ((hBC.1 t htB).trans (flatHull_minimal (isFlat_of_isLine hC)
        (Set.insert_subset htC le_rfl)))
        ((hBC.2 t htC).trans (flatHull_minimal (isFlat_of_isLine hB)
        (Set.insert_subset htB le_rfl))))
    have hAC_disj : A ∩ C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ⟨htA, htC⟩ =>
      hAC_ne (Set.Subset.antisymm
        ((hAC.1 t htA).trans (flatHull_minimal (isFlat_of_isLine hC)
        (Set.insert_subset htC le_rfl)))
        ((hAC.2 t htC).trans (flatHull_minimal (isFlat_of_isLine hA)
        (Set.insert_subset htA le_rfl))))
    -- Determine `A = {a, op a b, op a (op b b)}` and `C = {c, op b c, op (op b b) c}`
    have hPro : IsProclus X := isProclus_of_isPlayfair hPf
    have hAeq : A = {a, op a b, op a (op b b)} := by
      have haB : a ∉ B := fun h => Set.notMem_empty a (hAB_disj ▸ ⟨haA, h⟩)
      have hP : IsPlane (flatHull (insert a B)) := isPlane_flatHull_insert hB haB
      have hab_ne : a ≠ op a b := fun h => heb (by
        have := hLoop.2.left_cancel (a := a) (h.symm.trans (hLoop.1 a).1.symm)
        exact this.symm)
      have hmid_ab : midpoint hSt a (op a b) = op a (op b b) := by
        rw [hmid_eq_sq]
        have h1 : op a (op a b) = op (op a a) b :=
          (commMoufang_sq_assoc hComm hLoop hMouf a b).1.symm
        rw [h1, <- loopInv_eq_sq_of_exp3 hLoop hExp3 (op (op a a) b),
          loopInv_mul_of_commMoufang hComm hLoop hMouf (op a a) b,
          ← loopInv_eq_sq_of_exp3 hLoop hExp3 a,
          (moufang_inv_props hLoop hMouf).2.2.1 a,
          loopInv_eq_sq_of_exp3 hLoop hExp3 b]
      have hL_eq : line a (op a b) = {a, op a b, op a (op b b)} := by
        rw [line_eq_triple_midpoint hSt a (op a b), hmid_ab]
      have hL_in_P : line a (op a b) ⊆ flatHull (insert a B) := by
        have hPsub : IsSubloop op (flatHull (insert a B)) :=
          ((steiner_isFlat_tfae hSt (subset_flatHull _ (Set.mem_insert_of_mem a heB))).out 1 2).mp
            (isFlat_flatHull _)
        exact isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert a B)) (op a b)
          (hPsub.1 a (subset_flatHull _ (Set.mem_insert a B))
            b (subset_flatHull _ (Set.mem_insert_of_mem a hbB)))
      have hL_disj : line a (op a b) ∩ B = ∅ := by
        rw [hL_eq, Set.eq_empty_iff_forall_notMem]
        rintro t ⟨rfl | rfl | rfl, htB⟩
        · exact haB htB
        · have hBsub : IsSubloop op B :=
            ((steiner_isFlat_tfae hSt heB).out 1 2).mp (isFlat_of_isLine hB)
          obtain ⟨x, hxB, hxb⟩ := (hBsub.2 b hbB (op a b) htB).2
          exact haB (hLoop.2.right_cancel (hxb.symm) ▸ hxB)
        · have hBsub : IsSubloop op B :=
            ((steiner_isFlat_tfae hSt heB).out 1 2).mp (isFlat_of_isLine hB)
          obtain ⟨x, hxB, hxb⟩ := (hBsub.2 (op b b) (hBsub.1 b hbB b hbB) (op a (op b b)) htB).2
          exact haB (hLoop.2.right_cancel (hxb.symm) ▸ hxB)
      have hAmem : A ∈ parallelLines (flatHull (insert a B)) B a :=
        ⟨hA, haA, fun t ht =>
        ⟨hAB.1 a haA ht, fun htB => Set.notMem_empty t (hAB_disj ▸ ⟨ht, htB⟩)⟩⟩
      have hLmem : line a (op a b) ∈ parallelLines (flatHull (insert a B)) B a :=
        ⟨⟨a, op a b, hab_ne, rfl⟩, pair_subset_line a (op a b) (Or.inl rfl),
          fun t ht => ⟨hL_in_P ht, fun htB => Set.notMem_empty t (hL_disj ▸ ⟨ht, htB⟩)⟩⟩
      rw [← hL_eq]
      exact hPro _ B hP hB ((Set.subset_insert a B).trans (subset_flatHull _)) a
        ⟨subset_flatHull _ (Set.mem_insert a B), haB⟩ hAmem hLmem
    have hCeq : C = {c, op b c, op (op b b) c} := by
      have hcB : c ∉ B := fun h => Set.notMem_empty c (hBC_disj ▸ ⟨h, hcC⟩)
      have hP : IsPlane (flatHull (insert c B)) := isPlane_flatHull_insert hB hcB
      have hcb_ne : c ≠ op b c := fun h => heb (by
        have := hLoop.2.right_cancel (a := c) (h.symm.trans (hLoop.1 c).2.symm)
        exact this.symm)
      have hmid_cb : midpoint hSt c (op b c) = op (op b b) c := by
        rw [hmid_eq_sq, hComm c (op b c)]
        have h1 : op (op b c) c = op b (op c c) :=
          (commMoufang_sq_assoc hComm hLoop hMouf c b).2.symm
        rw [h1, <- loopInv_eq_sq_of_exp3 hLoop hExp3 (op b (op c c)),
          loopInv_mul_of_commMoufang hComm hLoop hMouf b (op c c),
          ← loopInv_eq_sq_of_exp3 hLoop hExp3 c,
          (moufang_inv_props hLoop hMouf).2.2.1 c,
          loopInv_eq_sq_of_exp3 hLoop hExp3 b]
      have hL_eq : line c (op b c) = {c, op b c, op (op b b) c} := by
        rw [line_eq_triple_midpoint hSt c (op b c), hmid_cb]
      have hL_in_P : line c (op b c) ⊆ flatHull (insert c B) := by
        have hPsub : IsSubloop op (flatHull (insert c B)) :=
          ((steiner_isFlat_tfae hSt (subset_flatHull _ (Set.mem_insert_of_mem c heB))).out 1 2).mp
            (isFlat_flatHull _)
        exact isFlat_flatHull _ c (subset_flatHull _ (Set.mem_insert c B)) (op b c)
          (hPsub.1 b (subset_flatHull _ (Set.mem_insert_of_mem c hbB))
            c (subset_flatHull _ (Set.mem_insert c B)))
      have hL_disj : line c (op b c) ∩ B = ∅ := by
        rw [hL_eq, Set.eq_empty_iff_forall_notMem]
        rintro t ⟨rfl | rfl | rfl, htB⟩
        · exact hcB htB
        · have hBsub : IsSubloop op B :=
            ((steiner_isFlat_tfae hSt heB).out 1 2).mp (isFlat_of_isLine hB)
          obtain ⟨x, hxB, hxb⟩ := (hBsub.2 b hbB (op b c) htB).1
          exact hcB (hLoop.2.left_cancel (hxb.symm) ▸ hxB)
        · have hBsub : IsSubloop op B :=
            ((steiner_isFlat_tfae hSt heB).out 1 2).mp (isFlat_of_isLine hB)
          obtain ⟨x, hxB, hxb⟩ := (hBsub.2 (op b b) (hBsub.1 b hbB b hbB) (op (op b b) c) htB).1
          exact hcB (hLoop.2.left_cancel (hxb.symm) ▸ hxB)
      have hCmem : C ∈ parallelLines (flatHull (insert c B)) B c :=
        ⟨hC, hcC, fun t ht =>
        ⟨hBC.2 c hcC ht, fun htB => Set.notMem_empty t (hBC_disj ▸ ⟨htB, ht⟩)⟩⟩
      have hLmem : line c (op b c) ∈ parallelLines (flatHull (insert c B)) B c :=
        ⟨⟨c, op b c, hcb_ne, rfl⟩, pair_subset_line c (op b c) (Or.inl rfl),
          fun t ht => ⟨hL_in_P ht, fun htB => Set.notMem_empty t (hL_disj ▸ ⟨ht, htB⟩)⟩⟩
      rw [← hL_eq]
      exact hPro _ B hP hB ((Set.subset_insert c B).trans (subset_flatHull _)) c
        ⟨subset_flatHull _ (Set.mem_insert c B), hcB⟩ hCmem hLmem
    -- Since `A ∥ C`, `line a (midpoint (op a b) c)` meets `C` at `op b c` or `op (op b b) c`
    have habA : op a b ∈ A := hAeq ▸ by simp
    have hm_ne_a : midpoint hSt (op a b) c ≠ a := fun h => by
      have hcA : c ∈ A := by
        have : c ∈ line (op a b) a := by
          rw [line_eq_triple_midpoint hSt (op a b) a]
          have hc_eq : midpoint hSt (op a b) a = c := by
            simpa only [midpoint_invol] using congrArg (midpoint hSt (op a b)) h.symm
          simp [hc_eq]
        exact isFlat_of_isLine hA (op a b) habA a haA this
      exact Set.notMem_empty c (hAC_disj ▸ ⟨hcA, hcC⟩)
    have hPC : IsPlane (flatHull (insert a C)) :=
      isPlane_flatHull_insert hC (fun haC => Set.notMem_empty a (hAC_disj ▸ ⟨haA, haC⟩))
    have hm_in_PC : midpoint hSt (op a b) c ∈ flatHull (insert a C) :=
      isFlat_flatHull _ (op a b) (hAC.1 a haA habA) c
        (subset_flatHull _ (Set.mem_insert_of_mem a hcC)) (midpoint_mem_line hSt (op a b) c)
    have hL_inter_C : (line a (midpoint hSt (op a b) c) ∩ C).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hAmem : A ∈ parallelLines (flatHull (insert a C)) C a :=
        ⟨hA, haA, fun t ht => ⟨hAC.1 a haA ht, fun htC =>
        Set.notMem_empty t (hAC_disj ▸ ⟨ht, htC⟩)⟩⟩
      have hLmem : line a (midpoint hSt (op a b) c) ∈ parallelLines (flatHull (insert a C)) C a :=
        ⟨⟨a, midpoint hSt (op a b) c, hm_ne_a.symm, rfl⟩, pair_subset_line _ _ (Or.inl rfl),
          fun t ht => ⟨isFlat_flatHull _ a (subset_flatHull _ (Set.mem_insert a C)) _ hm_in_PC ht,
            fun htC => Set.notMem_empty t (hempty ▸ ⟨ht, htC⟩)⟩⟩
      have heq := hPro _ C hPC hC ((Set.subset_insert a C).trans (subset_flatHull _)) a
        ⟨subset_flatHull _ (Set.mem_insert a C), fun haC =>
        Set.notMem_empty a (hAC_disj ▸ ⟨haA, haC⟩)⟩
        hLmem hAmem
      have hmA : midpoint hSt (op a b) c ∈ A := heq ▸ pair_subset_line _ _ (Or.inr rfl)
      have hab_ne_c : op a b ≠ c := fun h => Set.notMem_empty c (hAC_disj ▸ ⟨h ▸ habA, hcC⟩)
      have hcA : c ∈ A := isFlat_of_isLine hA (op a b) habA (midpoint hSt (op a b) c) hmA
        ((IsLine.line_eq ⟨op a b, c, hab_ne_c, rfl⟩ (pair_subset_line _ _ (Or.inl rfl))
          (midpoint_mem_line hSt (op a b) c) (midpoint_ne_left hSt hab_ne_c).symm).symm ▸
          pair_subset_line _ _ (Or.inr rfl))
      exact Set.notMem_empty c (hAC_disj ▸ ⟨hcA, hcC⟩)
    obtain ⟨w, hwL, hwC⟩ := hL_inter_C
    have hwa : w ≠ a := fun h => Set.notMem_empty a (hAC_disj ▸ ⟨haA, h ▸ hwC⟩)
    have hwm : w ≠ midpoint hSt (op a b) c := fun h => by
      have hab_ne_c : op a b ≠ c := fun h' => Set.notMem_empty c (hAC_disj ▸ ⟨h' ▸ habA, hcC⟩)
      have habC : op a b ∈ C := isFlat_of_isLine hC c hcC w hwC
        (by
          rw [h]
          exact (IsLine.line_eq ⟨op a b, c, hab_ne_c, rfl⟩ (pair_subset_line _ _ (Or.inr rfl))
            (midpoint_mem_line hSt (op a b) c) (midpoint_ne_right hSt hab_ne_c).symm).symm ▸
            pair_subset_line _ _ (Or.inl rfl))
      exact Set.notMem_empty (op a b) (hAC_disj ▸ ⟨habA, habC⟩)
    have hm_eq_aw : midpoint hSt (op a b) c = midpoint hSt a w := by
      have hm_in_aw : midpoint hSt (op a b) c ∈ line a w :=
        (IsLine.line_eq ⟨a, midpoint hSt (op a b) c, hm_ne_a.symm, rfl⟩
          (pair_subset_line _ _ (Or.inl rfl)) hwL hwa.symm).symm ▸ pair_subset_line _ _ (Or.inr rfl)
      exact (midpoint_eq_of_mem hSt hm_in_aw hm_ne_a hwm.symm).symm
    have hop_eq : op (op a b) c = op a w := by
      rw [hmid_eq_sq, hmid_eq_sq] at hm_eq_aw
      simpa only [hsq_sq] using congrArg (fun z => op z z) hm_eq_aw
    rw [hCeq] at hwC
    rcases hwC with rfl | rfl | rfl
    · -- `w = c` gives `op (op a b) c = op a c`, so `op a b = a`, hence `b = e`
      exact heb ((hLoop.2.left_cancel ((hLoop.2.right_cancel hop_eq).trans
        (hLoop.1 a).1.symm)).symm)
    · -- `w = op b c` gives `op (op a b) c = op a (op b c)`
      exact hnotAssoc hop_eq
    · -- `w = op (op b b) c`: pass to the quotient `S / H` where `H = {e, α, α²}`
      set α := associator hLoop a b c
      have hSloop := isSubloop_subloopGen hLoop {a, b, c}
      set opS := subloopOp hSloop
      have hSC : IsCommOp opS := subloopOp_isComm hComm hSloop
      have hSL : IsLoopOp opS ⟨e, he_gen⟩ := subloopOp_isLoop hLoop hSloop he_gen
      have hSM : IsMoufangOp opS := subloopOp_isMoufang hMouf hSloop
      have haS : a ∈ subloopGen op {a, b, c} := subset_subloopGen _ (by simp)
      have hbS : b ∈ subloopGen op {a, b, c} := subset_subloopGen _ (by simp)
      have hcS : c ∈ subloopGen op {a, b, c} := subset_subloopGen _ (by simp)
      have hαS : α ∈ subloopGen op {a, b, c} := by
        have h1 : op (op a b) c ∈ subloopGen op {a, b, c} := hSloop.1 _ (hSloop.1 a haS b hbS) c hcS
        have h2 : op a (op b c) ∈ subloopGen op {a, b, c} := hSloop.1 a haS _ (hSloop.1 b hbS c hcS)
        dsimp only [α, associator]
        rw [loopInv_eq_sq_of_exp3 hLoop hExp3]
        exact hSloop.1 _ h1 _ (hSloop.1 _ h2 _ h2)
      have hαZ : ⟨α, hαS⟩ ∈ loopCentre opS := fun s t => ⟨Subtype.ext
        (associator_mem_centre_subloopGen hComm hLoop hMouf hExp3 a b c s.1 s.2 t.1 t.2),
         Subtype.ext (hComm s.1 α)⟩
      set H : Set (subloopGen op {a, b, c}) := {⟨e, he_gen⟩, ⟨α, hαS⟩, opS ⟨α, hαS⟩ ⟨α, hαS⟩}
      have hHZ : H ⊆ loopCentre opS := by
        rintro z (rfl | rfl | rfl)
        · exact fun s t => ⟨Subtype.ext (by simp [opS, subloopOp, (hLoop.1 _).1]),
            Subtype.ext (hComm s.1 e)⟩
        · exact hαZ
        · intro s t
          refine ⟨Subtype.ext ?_, Subtype.ext (hComm s.1 _)⟩
          have h1 := congrArg Subtype.val (hαZ s t).1
          have h2 := congrArg Subtype.val (hαZ (opS s t) ⟨α, hαS⟩).1
          have h3 := congrArg Subtype.val (hαZ t ⟨α, hαS⟩).1
          have h4 := congrArg Subtype.val (hαZ s (opS t ⟨α, hαS⟩)).1
          dsimp only [opS, subloopOp] at h1 h2 h3 h4 ⊢
          rw [← h2, h1, h4, h3]
      have hHsub : IsSubloop opS H := by
        have heH : ⟨e, he_gen⟩ ∈ H := by simp [H]
        have hαH : ⟨α, hαS⟩ ∈ H := by simp [H]
        have hα2H : opS ⟨α, hαS⟩ ⟨α, hαS⟩ ∈ H := by simp [H]
        have h3 : opS (opS ⟨α, hαS⟩ ⟨α, hαS⟩) ⟨α, hαS⟩ = ⟨e, he_gen⟩ := Subtype.ext (hExp3 α).1
        have h4 : opS ⟨α, hαS⟩ (opS ⟨α, hαS⟩ ⟨α, hαS⟩) = ⟨e, he_gen⟩ := Subtype.ext (hExp3 α).2
        have hsq2 : opS (opS ⟨α, hαS⟩ ⟨α, hαS⟩) (opS ⟨α, hαS⟩ ⟨α, hαS⟩) = ⟨α, hαS⟩ :=
          Subtype.ext (hsq_sq α)
        have hre : ∀ z, opS z ⟨e, he_gen⟩ = z := fun z => (hSL.1 z).1
        have hle : ∀ z, opS ⟨e, he_gen⟩ z = z := fun z => (hSL.1 z).2
        refine ⟨?_, ?_⟩
        · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
            simp only [hre, hle, h3, h4, hsq2, heH, hαH, hα2H]
        · rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) <;>
            refine ⟨?_, ?_⟩ <;>
            first
            | (refine ⟨_, heH, ?_⟩; simp only [hre, hle]; done)
            | (refine ⟨_, hαH, ?_⟩; simp only [hre, hle, h3, h4]; done)
            | (refine ⟨_, hα2H, ?_⟩; simp only [hre, hle, h3, h4, hsq2])
      have hqLoop := quotientLoop_isCommMoufang hSC hSL hSM hHsub (by simp [H]) hHZ
      let := centralSetoid hSL hSM hHsub (by simp [H]) hHZ
      set qop := quotientOp hSC hSL hSM hHsub (by simp [H]) hHZ
      have hq_eq : qop (qop ⟦⟨a, haS⟩⟧ ⟦⟨b, hbS⟩⟧) ⟦⟨c, hcS⟩⟧ =
          qop ⟦⟨a, haS⟩⟧ (qop (qop ⟦⟨b, hbS⟩⟧ ⟦⟨b, hbS⟩⟧) ⟦⟨c, hcS⟩⟧) :=
        congrArg Quotient.mk' (Subtype.ext hop_eq)
      have hq_assoc : qop (qop ⟦⟨a, haS⟩⟧ ⟦⟨b, hbS⟩⟧) ⟦⟨c, hcS⟩⟧ =
          qop ⟦⟨a, haS⟩⟧ (qop ⟦⟨b, hbS⟩⟧ ⟦⟨c, hcS⟩⟧) := by
        apply Quotient.sound
        refine ⟨opS ⟨α, hαS⟩ ⟨α, hαS⟩, by simp [H], Subtype.ext ?_⟩
        dsimp only [opS, subloopOp]
        have hα_spec : op (op a (op b c)) α = op (op a b) c := by
          dsimp only [α, associator]
          rw [hComm (op (op a b) c)]
          have hin :=
            (moufang_inv_props hLoop hMouf).2.2.2.1 (loopInv hLoop (op a (op b c))) (op (op a b) c)
          rwa [(moufang_inv_props hLoop hMouf).2.2.1] at hin
        rw [← hα_spec, ← loopInv_eq_sq_of_exp3 hLoop hExp3 α,
          (moufang_inv_props hLoop hMouf).2.2.2.2]
      rw [hq_assoc] at hq_eq
      have hqb_eq : ⟦⟨b, hbS⟩⟧ = qop ⟦⟨b, hbS⟩⟧ ⟦⟨b, hbS⟩⟧ :=
        hqLoop.2.1.2.right_cancel (hqLoop.2.1.2.left_cancel hq_eq)
      have hqb_e : ⟦(⟨b, hbS⟩ : subloopGen op {a, b, c})⟧ = ⟦⟨e, he_gen⟩⟧ :=
        hqLoop.2.1.2.left_cancel (a := ⟦⟨b, hbS⟩⟧)
        (hqb_eq.symm.trans (hqLoop.2.1.1 ⟦⟨b, hbS⟩⟧).1.symm)
      obtain ⟨h, hhH, hbh⟩ := Quotient.exact hqb_e
      have hb_eq_h2 : ⟨b, hbS⟩ = opS h h := Subtype.ext <|
        hLoop.2.right_cancel (a := h.1) (by
          have := congrArg Subtype.val hbh
          dsimp only [opS, subloopOp] at this ⊢
          exact this.trans (hExp3 h.1).1.symm)
      have hbZ : ⟨b, hbS⟩ ∈ loopCentre opS := hHZ (hb_eq_h2 ▸ hHsub.1 h hhH h hhH)
      have h_acb : op (op a c) b = op a (op c b) := congrArg Subtype.val (hbZ ⟨a, haS⟩ ⟨c, hcS⟩).1
      exact hnotAssoc
        (commMoufang_assoc_perm hComm hLoop hMouf h_acb a (by simp) b (by simp) c (by simp))
  -- Now `op` is associative on `S = subloopGen op {a, b, c}`,
  -- so `Fin 3 × Fin 3 × Fin 3` surjects onto `S`
  have hSassoc := moufang_theorem hComm hLoop hMouf hassoc_abc
  have hSloop := isSubloop_subloopGen hLoop {a, b, c}
  let f : Fin 3 × Fin 3 × Fin 3 → X := fun ⟨i, j, k⟩ =>
    op (op (powFin3 op e a i) (powFin3 op e b j)) (powFin3 op e c k)
  have hpow_mem : ∀ x ∈ ({a, b, c} : Set X),
    ∀ i : Fin 3, powFin3 op e x i ∈ subloopGen op {a, b, c} := by
    intro x hx i
    match i with
    | 0 => exact he_gen
    | 1 => exact subset_subloopGen _ hx
    | 2 => exact hSloop.1 x (subset_subloopGen _ hx) x (subset_subloopGen _ hx)
  have hpow_add : ∀ x (i j : Fin 3),
    op (powFin3 op e x i) (powFin3 op e x j) = powFin3 op e x (i + j) := by
    intro x i j
    have hre : ∀ z, op z e = z := fun z => (hLoop.1 z).1
    have hle : ∀ z, op e z = z := fun z => (hLoop.1 z).2
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp only [powFin3, hre, hle, (hExp3 x).1, (hExp3 x).2, hsq_sq]; rfl
  have hf_mul : ∀ p q : Fin 3 × Fin 3 × Fin 3, op (f p) (f q) =
    f (p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2) := by
    rintro ⟨i₁, j₁, k₁⟩ ⟨i₂, j₂, k₂⟩
    dsimp only [f]
    have ha₁ := hpow_mem a (by simp) i₁; have ha₂ := hpow_mem a (by simp) i₂
    have hb₁ := hpow_mem b (by simp) j₁; have hb₂ := hpow_mem b (by simp) j₂
    have hc₁ := hpow_mem c (by simp) k₁; have hc₂ := hpow_mem c (by simp) k₂
    have hab₁ := hSloop.1 _ ha₁ _ hb₁; have hab₂ := hSloop.1 _ ha₂ _ hb₂
    rw [hSassoc _ hab₁ _ hc₁ _ (hSloop.1 _ hab₂ _ hc₂),
      ← hSassoc _ hc₁ _ hab₂ _ hc₂, hComm (powFin3 op e c k₁) _,
      hSassoc _ hab₂ _ hc₁ _ hc₂, hpow_add c k₁ k₂,
      ← hSassoc _ hab₁ _ hab₂ _ (hpow_mem c (by simp) (k₁ + k₂)),
      hSassoc _ ha₁ _ hb₁ _ hab₂, ← hSassoc _ hb₁ _ ha₂ _ hb₂,
      hComm (powFin3 op e b j₁) _, hSassoc _ ha₂ _ hb₁ _ hb₂, hpow_add b j₁ j₂,
      ← hSassoc _ ha₁ _ ha₂ _ (hpow_mem b (by simp) (j₁ + j₂)), hpow_add a i₁ i₂]
  have hrange_subloop : IsSubloop op (Set.range f) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      exact ⟨(p.1 + q.1, p.2.1 + q.2.1, p.2.2 + q.2.2), (hf_mul p q).symm⟩
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      let r : Fin 3 × Fin 3 × Fin 3 := (q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2)
      have hfin : ∀ u v : Fin 3, u + (v - u) = v := by decide
      have hpr : (p.1 + r.1, p.2.1 + r.2.1, p.2.2 + r.2.2) = q :=
        Prod.ext (hfin p.1 q.1) (Prod.ext (hfin p.2.1 q.2.1) (hfin p.2.2 q.2.2))
      refine ⟨⟨f r, ⟨r, rfl⟩, ?_⟩, ⟨f r, ⟨r, rfl⟩, ?_⟩⟩
      · exact (hf_mul p r).trans (congrArg f hpr)
      · rw [hComm]; exact (hf_mul p r).trans (congrArg f hpr)
  have hS_sub_range : S ⊆ Set.range f := by
    rw [hSsubloop]
    refine subloopGen_min ?_ hrange_subloop
    rintro t (rfl | rfl | rfl)
    · exact ⟨(1, 0, 0), by simp [f, powFin3, (hLoop.1 _).1]⟩
    · exact ⟨(0, 1, 0), by simp [f, powFin3, (hLoop.1 _).1, (hLoop.1 _).2]⟩
    · exact ⟨(0, 0, 1), by simp [f, powFin3, (hLoop.1 _).2]⟩
  calc Cardinal.mk S ≤ Cardinal.mk (Set.range f) := Cardinal.mk_le_mk_of_subset hS_sub_range
    _ ≤ Cardinal.lift.{u} (Cardinal.mk (Fin 3 × Fin 3 × Fin 3)) := by
        simpa using Cardinal.mk_range_le_lift (f := f)
    _ = 27 := by simp
end Liner
