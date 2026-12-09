import LeanGeom.Liner.Playfair.FourLongAffine
import LeanGeom.Liner.Playfair.Hall

/-!
# Regularity of Playfair Liners (Chapter 4, §4.5)

Formalization of Theorem 4.5.1, Definition 4.5.2, Theorem 4.5.3 (with Claim 4.5.4),
Exercise 4.5.5, and Question 4.5.6.
-/

open Set Cardinal

universe u

namespace Liner

section PlayfairRegularity

variable {X : Type u} [Liner X]

/-! ### Local helpers for Theorem 4.5.1 -/

private lemma isLong_three_of_isPlayfair (hPlay : IsPlayfair X) (hcard : (2 : Cardinal.{u}) < #X) :
    IsLong X 3 := by
  have h12 : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
    (playfair_tfae (X := X) hcard).out 1 2
  exact (h12.mp hPlay).2.2

private lemma isRegular_of_mk_le_two (h2 : #X ≤ (2 : Cardinal.{u})) : IsRegular X := by
  intro A hA a ha b hb
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  have huniv : ∀ x : X, x = a ∨ x = b := by
    intro x
    by_contra h
    push Not at h
    have h3 : (3 : Cardinal.{u}) ≤ #X := by
      rw [← Cardinal.mk_univ, ← mk_triple_eq_three hab (Ne.symm h.1) (Ne.symm h.2)]
      exact Cardinal.mk_le_mk_of_subset (subset_univ _)
    exact not_lt_of_ge (le_trans h3 h2) (by norm_num)
  apply Subset.antisymm _ (lineUnion_line_subset_flatHull_insert ha)
  refine flatHull_minimal ?_ ?_
  · intro x _ y _ z _
    rcases huniv z with rfl | rfl
    · exact mem_lineUnion.mpr ⟨z, ha, z, refl_left z b, refl_left z z⟩
    · exact mem_lineUnion.mpr ⟨a, ha, z, refl_right a z, refl_right a z⟩
  · intro z hz
    rcases hz with rfl | hzA
    · exact mem_lineUnion.mpr ⟨a, ha, z, refl_right a z, refl_right a z⟩
    · exact mem_lineUnion.mpr ⟨z, hzA, a, refl_left a b, refl_left z a⟩

private lemma mk_flat_rank_four_ne_81_of_isLong_four_isPlayfair_isRegular
    (h4 : IsLong X 4) (hPlay : IsPlayfair X)
    {F : Set X} (hF : IsFlat F) (hFrank : rank F = 4) : #F ≠ 81 := by
  have hPar1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
  have hAff : IsAffine X := isAffine_of_isKParallel_one hPar1
  have h3Rk : IsKRanked X 3 :=
    isKRanked_three_of_isKParallel_finite hPar1 Cardinal.natCast_lt_aleph0
  rcases isKBalanced_two_of_isAffine hAff with ⟨μ, hμ⟩
  rcases exists_line_and_point_not_mem_of_three_le_rank hF (by rw [hFrank]; norm_num) with
    ⟨L, hL, hLF, z, hzF, hzL⟩
  have h4μ : (4 : Cardinal.{u}) ≤ μ := hμ.mk_line hL ▸ h4 L hL
  intro hF81
  by_cases hμ_fin : μ < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hμ_fin with ⟨m, rfl⟩
    have hm4 : 4 ≤ m := by exact_mod_cast h4μ
    rcases hL.exists_two_ne with ⟨o, hoL, a, haL, hoa⟩
    have hoF : o ∈ F := hLF hoL
    -- First, (m - 1) ∣ 80 from #F = 1 + #(linesInThrough F o) * (m - 1)
    have hF_eq : #F = 1 + #(linesInThrough F o) * ((m - 1 : ℕ) : Cardinal.{u}) := by
      rw [mk_flat_eq_one_add_mul_linesInThrough hμ hF hoF, cardSubOne_nat]
    have hlin_fin : #(linesInThrough F o) < ℵ₀ := by
      by_contra hinf; push Not at hinf
      have h1le : (1 : Cardinal.{u}) ≤ ((m - 1 : ℕ) : Cardinal.{u}) := by
        exact_mod_cast (by omega : 1 ≤ m - 1)
      have hFinf : ℵ₀ ≤ #F := by
        rw [hF_eq]
        exact le_trans hinf (le_trans
          (by simpa only [mul_one] using mul_le_mul' le_rfl h1le) le_add_self)
      rw [hF81] at hFinf
      exact not_lt_of_ge hFinf Cardinal.natCast_lt_aleph0
    rcases Cardinal.lt_aleph0.mp hlin_fin with ⟨k, hk⟩
    rw [hF81, hk] at hF_eq
    have h81_nat : 81 = 1 + k * (m - 1) := by exact_mod_cast hF_eq
    have hm5 : 5 ≤ m := by
      by_contra hlt
      have hm_eq : m = 4 := by omega
      subst hm_eq; omega
    -- Second, construct m + 1 planes through a line L₀ = line o w meeting only along L₀
    set P : Set X := flatHull (insert z L)
    have hP : IsPlane P := isPlane_flatHull_insert hL hzL
    have hLP : L ⊆ P := Subset.trans (subset_insert z L) (subset_flatHull _)
    have hoP : o ∈ P := hLP hoL
    have hPF : P ⊆ F := flatHull_minimal hF (insert_subset hzF hLF)
    have hw_ex : ∃ w ∈ F, w ∉ P := by
      by_contra h; push Not at h
      have hEq : F = P := Subset.antisymm h hPF
      rw [hEq, hP.2] at hFrank; norm_num at hFrank
    rcases hw_ex with ⟨w, hwF, hwP⟩
    have how : o ≠ w := fun h => hwP (h ▸ hoP)
    set L₀ : Set X := line o w
    have hL₀ : IsLine L₀ := ⟨o, w, how, rfl⟩
    have hL₀F : L₀ ⊆ F := hF o hoF w hwF
    have hL₀_card : #L₀ = (m : Cardinal.{u}) := hμ.mk_line hL₀
    have hBal3 := isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel hμ hPar1
    have hPlane_card : ∀ Q : Set X, IsPlane Q → #Q = ((m * m : ℕ) : Cardinal.{u}) := by
      intro Q hQ
      have h := hBal3 Q hQ.1 hQ.2
      rw [cardSubOne_nat] at h
      rw [h]
      have hnat : 1 + (1 + m) * (m - 1) = m * m := by
        zify [show 1 ≤ m by omega]; ring
      exact_mod_cast hnat
    have hP_lines : #(linesInThrough P o) = ((m + 1 : ℕ) : Cardinal.{u}) := by
      have h1 : 1 + #(linesInThrough P o) * ((m - 1 : ℕ) : Cardinal.{u}) =
          1 + ((m + 1 : ℕ) : Cardinal.{u}) * ((m - 1 : ℕ) : Cardinal.{u}) := by
        rw [← cardSubOne_nat m, ← mk_flat_eq_one_add_mul_linesInThrough hμ hP.1 hoP,
          hBal3 P hP.1 hP.2, cardSubOne_nat]
        push_cast; ring
      exact cardinal_one_add_mul_right_cancel
        (by exact_mod_cast (by omega : m - 1 ≠ 0)) h1 (Or.inl Cardinal.natCast_lt_aleph0)
    let Q : linesInThrough P o → Set X := fun M => flatHull (insert w M.1)
    have hQ_plane : ∀ M : linesInThrough P o, IsPlane (Q M) := fun M =>
      isPlane_flatHull_insert M.2.1 (fun hwM => hwP (M.2.2.2 hwM))
    have hL₀_sub_Q : ∀ M : linesInThrough P o, L₀ ⊆ Q M := fun M =>
      (hQ_plane M).1 o (subset_flatHull _ (Or.inr M.2.2.1)) w (subset_flatHull _ (Or.inl rfl))
    have hQ_sub_F : ∀ M : linesInThrough P o, Q M ⊆ F := fun M =>
      flatHull_minimal hF (insert_subset hwF (M.2.2.2.trans hPF))
    have hQ_disj : ∀ M₁ M₂ : linesInThrough P o, M₁ ≠ M₂ →
        Disjoint (Q M₁ \ L₀) (Q M₂ \ L₀) := by
      intro M₁ M₂ hne
      rw [Set.disjoint_left]
      intro t ⟨ht1, htL₀⟩ ⟨ht2, _⟩
      have hQ1_eq : Q M₁ = flatHull (insert t L₀) :=
        plane_eq_flatHull_insert_of_isKRanked_three h3Rk (hQ_plane M₁) hL₀ (hL₀_sub_Q M₁) ht1 htL₀
      have hQ2_eq : Q M₂ = flatHull (insert t L₀) :=
        plane_eq_flatHull_insert_of_isKRanked_three h3Rk (hQ_plane M₂) hL₀ (hL₀_sub_Q M₂) ht2 htL₀
      have hQeq : Q M₁ = Q M₂ := hQ1_eq.trans hQ2_eq.symm
      have hMne : M₁.1 ≠ M₂.1 := fun h => hne (Subtype.ext h)
      rcases M₁.2.1.exists_mem_not_mem_of_ne M₂.2.1 hMne with ⟨u, huM₁, huM₂⟩
      have hPeq : P = flatHull (insert u M₂.1) :=
        plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP M₂.2.1 M₂.2.2.2 (M₁.2.2.2 huM₁) huM₂
      have hPsub : P ⊆ Q M₂ := by
        rw [hPeq]
        exact flatHull_minimal (hQ_plane M₂).1
          (insert_subset (hQeq ▸ subset_flatHull _ (Or.inr huM₁))
            (Subset.trans (subset_insert w M₂.1) (subset_flatHull _)))
      have hPQ : P = Q M₂ :=
        h3Rk P (Q M₂) hP.1 (hQ_plane M₂).1 hPsub (hP.2.trans (hQ_plane M₂).2.symm)
          (hP.2 ▸ Cardinal.natCast_lt_aleph0) (le_of_eq hP.2)
      exact hwP (hPQ ▸ subset_flatHull _ (Or.inl rfl))
    have hQdiff_card : ∀ M : linesInThrough P o,
        #(Q M \ L₀ : Set X) = ((m * m - m : ℕ) : Cardinal.{u}) := by
      intro M
      have hsplit : #(Q M \ L₀ : Set X) + (m : Cardinal.{u}) = ((m * m : ℕ) : Cardinal.{u}) := by
        rw [← hL₀_card, ← Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left,
          Set.sdiff_union_of_subset (hL₀_sub_Q M), hPlane_card (Q M) (hQ_plane M)]
      have hfin : #(Q M \ L₀ : Set X) < ℵ₀ :=
        lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset sdiff_subset)
          (hPlane_card (Q M) (hQ_plane M) ▸ Cardinal.natCast_lt_aleph0)
      rcases Cardinal.lt_aleph0.mp hfin with ⟨d, hd⟩
      rw [hd] at hsplit ⊢
      have hd_nat : d + m = m * m := by exact_mod_cast hsplit
      exact_mod_cast (by omega : d = m * m - m)
    -- Inject (linesInThrough P o) × ULift (Fin (m * m - m)) into F \ L₀
    have heq_equiv : ∀ M : linesInThrough P o,
        Nonempty (ULift.{u} (Fin (m * m - m)) ≃ (Q M \ L₀ : Set X)) := fun M =>
      Cardinal.eq.mp (by rw [hQdiff_card M]; simp)
    let e : ∀ M : linesInThrough P o, ULift.{u} (Fin (m * m - m)) ≃ (Q M \ L₀ : Set X) :=
      fun M => Classical.choice (heq_equiv M)
    let f : linesInThrough P o × ULift.{u} (Fin (m * m - m)) → (F \ L₀ : Set X) :=
      fun ⟨M, i⟩ => ⟨(e M i).1, hQ_sub_F M (e M i).2.1, (e M i).2.2⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨M₁, i₁⟩ ⟨M₂, i₂⟩ heq
      have hval : (e M₁ i₁).1 = (e M₂ i₂).1 := congrArg Subtype.val heq
      have hM : M₁ = M₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (hQ_disj M₁ M₂ hne) (e M₁ i₁).2 (hval ▸ (e M₂ i₂).2)
      subst hM
      exact Prod.ext rfl ((e M₁).injective (Subtype.ext hval))
    have hFdiff_ge : (((m + 1) * (m * m - m) : ℕ) : Cardinal.{u}) ≤ #(F \ L₀ : Set X) := by
      calc (((m + 1) * (m * m - m) : ℕ) : Cardinal.{u})
          = #(linesInThrough P o) * #(ULift.{u} (Fin (m * m - m))) := by
              rw [hP_lines]; simp
        _ = #(linesInThrough P o × ULift.{u} (Fin (m * m - m))) := by
              simp [Cardinal.mk_prod]
        _ ≤ #(F \ L₀ : Set X) := Cardinal.mk_le_of_injective hf_inj
    have hF_ge : (((m + 1) * (m * m - m) + m : ℕ) : Cardinal.{u}) ≤ #F := by
      rw [← Set.sdiff_union_of_subset hL₀F,
        Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left, hL₀_card, Nat.cast_add]
      exact add_le_add hFdiff_ge le_rfl
    rw [hF81] at hF_ge
    have h81_ge : (m + 1) * (m * m - m) + m ≤ 81 := by exact_mod_cast hF_ge
    have h125 : 125 ≤ (m + 1) * (m * m - m) + m := by
      zify [show m ≤ m * m by nlinarith]
      nlinarith
    omega
  · push Not at hμ_fin
    have hFinf : ℵ₀ ≤ #F :=
      hμ_fin.trans (hμ.mk_line hL ▸ Cardinal.mk_le_mk_of_subset hLF)
    rw [hF81] at hFinf
    exact not_lt_of_ge hFinf Cardinal.natCast_lt_aleph0

/-! ### Theorem 4.5.1 -/

/-- **Theorem 4.5.1**: For a Playfair liner `X`, the following are equivalent:
(1) `X` is regular;
(2) `X` is weakly regular;
(3) `X` is ranked;
(4) `X` is balanced;
(5) `X` is `4`-ranked or `4`-balanced;
(6) `X` contains no flat `F` of rank `4` and cardinality `81`. -/
theorem playfair_regular_tfae (hPlay : IsPlayfair X) :
    List.TFAE
      [ IsRegular X
      , IsWeaklyRegular X
      , IsRanked X
      , IsBalanced X
      , IsKRanked X 4 ∨ IsKBalanced X 4
      , ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81 ] := by
  have hPar1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
  have hAff : IsAffine X := isAffine_of_isKParallel_one hPar1
  have hBal2 : IsKBalanced X 2 := isKBalanced_two_of_isAffine hAff
  have h3Rk : IsKRanked X 3 :=
    isKRanked_three_of_isKParallel_finite hPar1 Cardinal.natCast_lt_aleph0
  have h12 : IsRegular X → IsWeaklyRegular X := fun h =>
    (isProregular_and_isWeaklyRegular_of_isRegular h).2
  have h23 : IsWeaklyRegular X → IsRanked X := fun hW =>
    isRanked_iff_hasExchange.mpr
      ((hasExchange_iff_hasKExchange_three_of_isWeaklyRegular hW).mpr
        ((isKRanked_iff_hasKExchange 3).mp h3Rk))
  have h24 : IsWeaklyRegular X → IsBalanced X := fun hW =>
    let ⟨_, hμ⟩ := hBal2
    (isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel hW h3Rk hμ hPar1).1
  have h35 : IsRanked X → IsKRanked X 4 ∨ IsKBalanced X 4 := fun h => Or.inl (h.isKRanked 4)
  have h45 : IsBalanced X → IsKRanked X 4 ∨ IsKBalanced X 4 := fun h => Or.inr (h 4)
  have h56 : (IsKRanked X 4 ∨ IsKBalanced X 4) →
      ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81 := by
    rintro h5 ⟨F, hF, hFrank, hF81⟩
    have hcard : (2 : Cardinal.{u}) < #X := by
      have h4le : (4 : Cardinal.{u}) ≤ #X := by
        rw [← Cardinal.mk_univ, ← hFrank]
        exact le_trans (rank_le_mk F) (Cardinal.mk_le_mk_of_subset (subset_univ F))
      exact lt_of_lt_of_le (by norm_num) h4le
    have h3Long : IsLong X 3 := isLong_three_of_isPlayfair hPlay hcard
    by_cases h4Long : IsLong X 4
    · have hReg : IsRegular X :=
        (isPlayfair_and_isRegular_of_isLong_four_isAffine h4Long hAff).2
      exact mk_flat_rank_four_ne_81_of_isLong_four_isPlayfair_isRegular
        h4Long hPlay hF hFrank hF81
    · rcases hBal2 with ⟨μ, hμ⟩
      have hS : IsSteiner X := by
        unfold IsLong at h4Long; push Not at h4Long
        rcases h4Long with ⟨L, hL, hL4⟩
        have hμ3 : μ = 3 :=
          cardinal_eq_nat_of_le_of_lt (hμ.mk_line hL ▸ h3Long L hL)
            (by simpa [hμ.mk_line hL] using hL4)
        exact (hμ3 ▸ hμ : IsKBalancedWith X 2 3)
      have hH : IsHall X := isHall_iff_isSteiner_and_isPlayfair.mpr ⟨hS, hPlay⟩
      rcases h5 with h4rk | h4bal
      · have h47 : IsKRanked X 4 ↔ ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81 :=
          (hall_regular_tfae hH).out 4 7
        exact h47.mp h4rk ⟨F, hF, hFrank, hF81⟩
      · have h57 : IsKBalanced X 4 ↔ ¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81 :=
          (hall_regular_tfae hH).out 5 7
        exact h57.mp h4bal ⟨F, hF, hFrank, hF81⟩
  have h61 : (¬ ∃ F : Set X, IsFlat F ∧ rank F = 4 ∧ #F = 81) → IsRegular X := by
    intro h6
    by_cases hcard : (2 : Cardinal.{u}) < #X
    · have h3Long : IsLong X 3 := isLong_three_of_isPlayfair hPlay hcard
      by_cases h4Long : IsLong X 4
      · exact (isPlayfair_and_isRegular_of_isLong_four_isAffine h4Long hAff).2
      · rcases hBal2 with ⟨μ, hμ⟩
        have hS : IsSteiner X := by
          unfold IsLong at h4Long; push Not at h4Long
          rcases h4Long with ⟨L, hL, hL4⟩
          have hμ3 : μ = 3 :=
            cardinal_eq_nat_of_le_of_lt (hμ.mk_line hL ▸ h3Long L hL)
              (by simpa [hμ.mk_line hL] using hL4)
          exact (hμ3 ▸ hμ : IsKBalancedWith X 2 3)
        have hH : IsHall X := isHall_iff_isSteiner_and_isPlayfair.mpr ⟨hS, hPlay⟩
        exact ((hall_regular_tfae hH).out 7 1).mp h6
    · push Not at hcard
      exact isRegular_of_mk_le_two hcard
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 2 → 4 := h24
  tfae_have 3 → 5 := h35
  tfae_have 4 → 5 := h45
  tfae_have 5 → 6 := h56
  tfae_have 6 → 1 := h61
  tfae_finish

/-! ### Biaffinity (Definition 4.5.2, Claim 4.5.4, Theorem 4.5.3) -/

/-- **Definition 4.5.2**: A liner `X` is *biaffine* if for every `o, a, c : X`,
`b ∈ line a c`, and `y ∈ line o b \ line a c`, there exist unique `x ∈ line o a` and
`z ∈ line o c` such that `y ∈ line x z` and `line x z ∩ line a c = ∅`. -/
def IsBiaffine (X : Type u) [Liner X] : Prop :=
  ∀ o a c : X, ∀ b ∈ line a c, ∀ y ∈ line o b \ line a c,
    ∃! p : X × X, p.1 ∈ line o a ∧ p.2 ∈ line o c ∧ y ∈ line p.1 p.2 ∧
      line p.1 p.2 ∩ line a c = ∅

/-- Every Playfair liner is biaffine (forward direction of Theorem 4.5.3). -/
theorem isBiaffine_of_isPlayfair (hPlay : IsPlayfair X) : IsBiaffine X := by
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
  intro o a c b hb_ac y ⟨hy_ob, hy_not_ac⟩
  have ho_not_ac : o ∉ line a c := fun ho_ac =>
    hy_not_ac (isFlat_line a c o ho_ac b hb_ac hy_ob)
  by_cases hac : a = c
  · subst hac
    rw [line_self] at hb_ac hy_not_ac
    subst hb_ac
    refine ⟨(y, y), ⟨hy_ob, hy_ob, refl_left y y, ?_⟩, ?_⟩
    · rw [line_self, line_self]
      ext t; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, rfl⟩; exact hy_not_ac rfl
    · rintro ⟨x, z⟩ ⟨hx_oa, hz_oa, hy_xz, hxz_a⟩
      have hxz : x = z := by
        by_contra hne
        have hline : line x z = line o b := line_eq_of_mem hx_oa hz_oa hne
        exact not_mem_of_inter_eq_empty hxz_a (hline ▸ refl_right o b) (refl_left b b)
      subst hxz
      rw [line_self] at hy_xz
      exact Prod.ext hy_xz.symm hy_xz.symm
  by_cases hba : b = a
  · subst hba
    rcases hAff c b o y ⟨line_comm o b ▸ hy_ob, line_comm c b ▸ hy_not_ac⟩ with ⟨z, hz_co, hiff⟩
    have hz_oc : z ∈ line o c := line_comm c o ▸ hz_co
    have hyz_ac : line y z ∩ line b c = ∅ := by
      have h := (hiff z hz_co).mp rfl
      rwa [line_comm z y, line_comm c b] at h
    refine ⟨(y, z), ⟨hy_ob, hz_oc, refl_left y z, hyz_ac⟩, ?_⟩
    rintro ⟨x', z'⟩ ⟨hx'_ob, hz'_oc, hy_x'z', hx'z'_ac⟩
    have hx'y : x' = y := by
      by_contra hne
      have hline : line x' z' = line o b :=
        (line_eq_of_mem (refl_left x' z') hy_x'z' hne).symm.trans (line_eq_of_mem hx'_ob hy_ob hne)
      exact not_mem_of_inter_eq_empty hx'z'_ac (hline ▸ refl_right o b) (refl_left b c)
    subst hx'y
    have hz'z : z' = z := ((hiff z' (line_comm o c ▸ hz'_oc)).mpr
      (by rwa [line_comm z' x', line_comm c b])).symm
    exact Prod.ext rfl hz'z
  by_cases hbc : b = c
  · subst hbc
    rcases hAff a b o y ⟨line_comm o b ▸ hy_ob, hy_not_ac⟩ with ⟨x, hx_ao, hiff⟩
    have hx_oa : x ∈ line o a := line_comm a o ▸ hx_ao
    have hxy_ac : line x y ∩ line a b = ∅ := (hiff x hx_ao).mp rfl
    refine ⟨(x, y), ⟨hx_oa, hy_ob, refl_right x y, hxy_ac⟩, ?_⟩
    rintro ⟨x', z'⟩ ⟨hx'_oa, hz'_ob, hy_x'z', hx'z'_ac⟩
    have hz'y : z' = y := by
      by_contra hne
      have hline : line x' z' = line o b :=
        (line_eq_of_mem (refl_right x' z') hy_x'z' hne).symm.trans (line_eq_of_mem hz'_ob hy_ob hne)
      exact not_mem_of_inter_eq_empty hx'z'_ac (hline ▸ refl_right o b) (refl_right a b)
    subst hz'y
    have hx'x : x' = x := ((hiff x' (line_comm o a ▸ hx'_oa)).mpr hx'z'_ac).symm
    exact Prod.ext hx'x rfl
  by_cases hyo : y = o
  · subst hyo
    refine ⟨(y, y), ⟨refl_left y a, refl_left y c, refl_left y y, ?_⟩, ?_⟩
    · exact line_self_inter_eq_empty hy_not_ac
    · rintro ⟨x', z'⟩ ⟨hx'_ya, hz'_yc, hy_x'z', hx'z'_ac⟩
      have hx'y : x' = y := by
        by_contra hne
        have hline : line x' z' = line y a :=
          (line_eq_of_mem (refl_left x' z') hy_x'z' hne).symm.trans
            (line_eq_of_mem hx'_ya (refl_left y a) hne)
        exact not_mem_of_inter_eq_empty hx'z'_ac (hline ▸ refl_right y a) (refl_left a c)
      subst hx'y
      have hz'y : z' = x' := by
        by_contra hne
        have hline : line x' z' = line x' c := line_eq_of_mem (refl_left x' c) hz'_yc (Ne.symm hne)
        exact not_mem_of_inter_eq_empty hx'z'_ac (hline ▸ refl_right x' c) (refl_right a c)
      exact Prod.ext rfl hz'y
  · have hab_eq : line a b = line a c := line_eq_of_mem (refl_left a c) hb_ac (Ne.symm hba)
    have hcb_eq : line c b = line a c := line_eq_of_mem (refl_right a c) hb_ac (Ne.symm hbc)
    rcases hAff a b o y ⟨line_comm o b ▸ hy_ob, hab_eq ▸ hy_not_ac⟩ with ⟨x, hx_ao, hiff_x⟩
    rcases hAff c b o y ⟨line_comm o b ▸ hy_ob, hcb_eq ▸ hy_not_ac⟩ with ⟨z, hz_co, hiff_z⟩
    have hx_oa : x ∈ line o a := line_comm a o ▸ hx_ao
    have hz_oc : z ∈ line o c := line_comm c o ▸ hz_co
    have hxy_ac : line x y ∩ line a c = ∅ := hab_eq ▸ (hiff_x x hx_ao).mp rfl
    have hzy_ac : line z y ∩ line a c = ∅ := hcb_eq ▸ (hiff_z z hz_co).mp rfl
    have hy_not_oa : y ∉ line o a := by
      intro h
      have heq : line o a = line o b :=
        (line_eq_of_mem (refl_left o a) h (Ne.symm hyo)).symm.trans
          (line_eq_of_mem (refl_left o b) hy_ob (Ne.symm hyo))
      have hb_oa : b ∈ line o a := heq ▸ refl_right o b
      have heq2 : line a c = line o a := hab_eq.symm.trans (line_eq_of_mem (refl_right o a) hb_oa
        (Ne.symm hba))
      exact ho_not_ac (heq2 ▸ refl_left o a)
    have hy_not_oc : y ∉ line o c := by
      intro h
      have heq : line o c = line o b :=
        (line_eq_of_mem (refl_left o c) h (Ne.symm hyo)).symm.trans
          (line_eq_of_mem (refl_left o b) hy_ob (Ne.symm hyo))
      have hb_oc : b ∈ line o c := heq ▸ refl_right o b
      have heq2 : line a c = line o c := hcb_eq.symm.trans (line_eq_of_mem (refl_right o c) hb_oc
        (Ne.symm hbc))
      exact ho_not_ac (heq2 ▸ refl_left o c)
    have hxy : x ≠ y := fun h => hy_not_oa (h ▸ hx_oa)
    have hzy : z ≠ y := fun h => hy_not_oc (h ▸ hz_oc)
    set P : Set X := flatHull (insert o (line a c))
    have hP : IsPlane P := isPlane_flatHull_insert ⟨a, c, hac, rfl⟩ ho_not_ac
    have hac_P : line a c ⊆ P := Subset.trans (subset_insert o _) (subset_flatHull _)
    have hoP : o ∈ P := subset_flatHull _ (Or.inl rfl)
    have hxP : x ∈ P := hP.1 o hoP a (hac_P (refl_left a c)) hx_oa
    have hzP : z ∈ P := hP.1 o hoP c (hac_P (refl_right a c)) hz_oc
    have hyP : y ∈ P := hP.1 o hoP b (hac_P hb_ac) hy_ob
    have hxy_eq_zy : line x y = line z y :=
      (hPlay P (line a c) hP ⟨a, c, hac, rfl⟩ hac_P y ⟨hyP, hy_not_ac⟩).unique
        ⟨⟨x, y, hxy, rfl⟩, refl_right x y,
          fun w hw => ⟨hP.1 x hxP y hyP hw, fun h => not_mem_of_inter_eq_empty hxy_ac hw h⟩⟩
        ⟨⟨z, y, hzy, rfl⟩, refl_right z y,
          fun w hw => ⟨hP.1 z hzP y hyP hw, fun h => not_mem_of_inter_eq_empty hzy_ac hw h⟩⟩
    have hxz : x ≠ z := by
      intro h
      have hxo : x = o := by
        by_contra hne
        have heq : line o a = line o c :=
          (line_eq_of_mem (refl_left o a) hx_oa (Ne.symm hne)).symm.trans
            (line_eq_of_mem (refl_left o c) (h ▸ hz_oc) (Ne.symm hne))
        have heq2 : line a c = line o c :=
          line_eq_of_mem (heq ▸ refl_right o a) (refl_right o c) hac
        exact ho_not_ac (heq2 ▸ refl_left o c)
      rw [hxo] at hxy_ac
      have hline : line o y = line o b := line_eq_of_mem (refl_left o b) hy_ob (Ne.symm hyo)
      exact not_mem_of_inter_eq_empty hxy_ac (hline ▸ refl_right o b) hb_ac
    have hxz_eq_xy : line x z = line x y :=
      line_eq_of_mem (refl_left x y) (hxy_eq_zy ▸ refl_left z y) hxz
    refine ⟨(x, z), ⟨hx_oa, hz_oc, hxz_eq_xy ▸ refl_right x y, hxz_eq_xy ▸ hxy_ac⟩, ?_⟩
    rintro ⟨x', z'⟩ ⟨hx'_oa, hz'_oc, hy_x'z', hx'z'_ac⟩
    have hx'y : x' ≠ y := fun h => hy_not_oa (h ▸ hx'_oa)
    have hz'y : z' ≠ y := fun h => hy_not_oc (h ▸ hz'_oc)
    have hline_x' : line x' y = line x' z' := line_eq_of_mem (refl_left x' z') hy_x'z' hx'y
    have hline_z' : line z' y = line x' z' := line_eq_of_mem (refl_right x' z') hy_x'z' hz'y
    have hx'x : x' = x := ((hiff_x x' (line_comm o a ▸ hx'_oa)).mpr
      (by rw [hline_x', hab_eq]; exact hx'z'_ac)).symm
    have hz'z : z' = z := ((hiff_z z' (line_comm o c ▸ hz'_oc)).mpr
      (by rw [hline_z', hcb_eq]; exact hx'z'_ac)).symm
    exact Prod.ext hx'x hz'z

/-- Every biaffine liner is affine. -/
theorem isAffine_of_isBiaffine (hBi : IsBiaffine X) : IsAffine X := by
  intro o x y p ⟨hpxy, hp_not_ox⟩
  rcases hBi y x o x (refl_left x o) p ⟨line_comm x y ▸ hpxy, line_comm o x ▸ hp_not_ox⟩ with
    ⟨⟨u, z⟩, ⟨hu_yx, hz_yo, hp_uz, huz_xo⟩, huniq⟩
  have hup : u = p := by
    by_contra hne
    have hline : line u z = line y x :=
      (line_eq_of_mem (refl_left u z) hp_uz hne).symm.trans
        (line_eq_of_mem hu_yx (line_comm x y ▸ hpxy) hne)
    exact not_mem_of_inter_eq_empty huz_xo (hline ▸ refl_right y x) (refl_left x o)
  subst hup
  refine ⟨z, line_comm y o ▸ hz_yo, fun v hv_oy => ?_⟩
  constructor
  · rintro rfl
    rwa [line_comm z u, line_comm o x]
  · intro hv_disj
    have hpair : (u, v) = (u, z) := huniq (u, v)
      ⟨line_comm x y ▸ hpxy, line_comm o y ▸ hv_oy, refl_left u v,
        by rwa [line_comm u v, line_comm x o]⟩
    exact (congrArg Prod.snd hpair).symm

/-- Helper for Claim 4.5.4: one application of biaffinity in a Steiner liner determines a
new collinearity `v₀ ∈ line o₁ c₁`. -/
private lemma biaffine_steiner_fourth_line (hBi : IsBiaffine X) (hS : IsSteiner X)
    {o₁ a₁ c₁ b₁ y₁ u₀ v₀ : X}
    (hb₁ : b₁ ∈ line a₁ c₁) (hy₁_ob : y₁ ∈ line o₁ b₁) (hy₁_not : y₁ ∉ line a₁ c₁)
    (hu₀ : u₀ = midpoint hS o₁ a₁) (hv₀ : v₀ = midpoint hS u₀ y₁)
    (hu₀y₁ : u₀ ≠ y₁) (hu₀_not : u₀ ∉ line o₁ c₁) (hy₁_not_oc : y₁ ∉ line o₁ c₁) :
    v₀ ∈ line o₁ c₁ := by
  rcases hBi o₁ a₁ c₁ b₁ hb₁ y₁ ⟨hy₁_ob, hy₁_not⟩ with
    ⟨⟨u, v⟩, ⟨hu_oa, hv_oc, hy_uv, huv_ac⟩, _⟩
  have hu_eq : u = u₀ := by
    rw [line_eq_triple_midpoint hS o₁ a₁, ← hu₀] at hu_oa
    rcases hu_oa with rfl | rfl | rfl
    · exfalso
      have hy₁o₁ : y₁ ≠ u := fun h => hy₁_not_oc (h ▸ refl_left u c₁)
      have hline : line u v = line u b₁ :=
        (line_eq_of_mem (refl_left u v) hy_uv hy₁o₁.symm).symm.trans
          (line_eq_of_mem (refl_left u b₁) hy₁_ob hy₁o₁.symm)
      exact not_mem_of_inter_eq_empty huv_ac (hline ▸ refl_right u b₁) hb₁
    · exact (not_mem_of_inter_eq_empty huv_ac (refl_left u v) (refl_left u c₁)).elim
    · rfl
  subst hu_eq
  have hv_uy : v ∈ line u y₁ := mem_line_right_of_mem hy_uv hu₀y₁
  rw [line_eq_triple_midpoint hS u y₁, ← hv₀] at hv_uy
  rcases hv_uy with rfl | rfl | rfl
  · exact (hu₀_not hv_oc).elim
  · exact (hy₁_not_oc hv_oc).elim
  · exact hv_oc

private lemma isFlat_nine_of_twelve_lines {a b c x y z p o q : X}
    (hac : line a c = {a, c, b}) (hoa : line o a = {o, a, x})
    (hob : line o b = {o, b, y}) (hoc : line o c = {o, c, z})
    (hxz : line x z = {x, z, y}) (hbx : line b x = {b, x, p})
    (hbz : line b z = {b, z, q}) (hpq : line p q = {p, q, o})
    (hqx : line q x = {q, x, c}) (hpz : line p z = {p, z, a})
    (hpc : line p c = {p, c, y}) (hqa : line q a = {q, a, y}) :
    IsFlat ({a, b, c, x, y, z, p, o, q} : Set X) := by
  set S : Set X := {a, b, c, x, y, z, p, o, q}
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcS : c ∈ S := by simp [S]
  have hxS : x ∈ S := by simp [S]
  have hyS : y ∈ S := by simp [S]
  have hzS : z ∈ S := by simp [S]
  have hpS : p ∈ S := by simp [S]
  have hoS : o ∈ S := by simp [S]
  have hqS : q ∈ S := by simp [S]
  have htri : ∀ {p₁ p₂ p₃ : X}, line p₁ p₂ = {p₁, p₂, p₃} →
      p₁ ∈ S → p₂ ∈ S → p₃ ∈ S →
      line p₁ p₂ ⊆ S ∧ line p₂ p₁ ⊆ S ∧
      line p₁ p₃ ⊆ S ∧ line p₃ p₁ ⊆ S ∧
      line p₂ p₃ ⊆ S ∧ line p₃ p₂ ⊆ S := by
    intro p₁ p₂ p₃ heq hp₁ hp₂ hp₃
    have hsub : line p₁ p₂ ⊆ S := by
      rw [heq]; rintro t (rfl | rfl | rfl) <;> assumption
    have h1 : p₁ ∈ line p₁ p₂ := refl_left p₁ p₂
    have h2 : p₂ ∈ line p₁ p₂ := refl_right p₁ p₂
    have h3 : p₃ ∈ line p₁ p₂ := by rw [heq]; exact Or.inr (Or.inr rfl)
    exact ⟨hsub, (isFlat_line p₁ p₂ p₂ h2 p₁ h1).trans hsub,
      (isFlat_line p₁ p₂ p₁ h1 p₃ h3).trans hsub,
      (isFlat_line p₁ p₂ p₃ h3 p₁ h1).trans hsub,
      (isFlat_line p₁ p₂ p₂ h2 p₃ h3).trans hsub,
      (isFlat_line p₁ p₂ p₃ h3 p₂ h2).trans hsub⟩
  have ⟨_, _, _, _, _, _⟩ := htri hac haS hcS hbS
  have ⟨_, _, _, _, _, _⟩ := htri hoa hoS haS hxS
  have ⟨_, _, _, _, _, _⟩ := htri hob hoS hbS hyS
  have ⟨_, _, _, _, _, _⟩ := htri hoc hoS hcS hzS
  have ⟨_, _, _, _, _, _⟩ := htri hxz hxS hzS hyS
  have ⟨_, _, _, _, _, _⟩ := htri hbx hbS hxS hpS
  have ⟨_, _, _, _, _, _⟩ := htri hbz hbS hzS hqS
  have ⟨_, _, _, _, _, _⟩ := htri hpq hpS hqS hoS
  have ⟨_, _, _, _, _, _⟩ := htri hqx hqS hxS hcS
  have ⟨_, _, _, _, _, _⟩ := htri hpz hpS hzS haS
  have ⟨_, _, _, _, _, _⟩ := htri hpc hpS hcS hyS
  have ⟨_, _, _, _, _, _⟩ := htri hqa hqS haS hyS
  intro u hu v hv
  by_cases huv : u = v
  · subst huv; rw [line_self]; exact singleton_subset_iff.mpr hu
  · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl huv | assumption

/-- **Claim 4.5.4**: In a biaffine Steiner liner `X`, for any `a ≠ c` and `o ∉ line a c`,
the plane `flatHull {o, a, c}` has cardinality `9`. -/
theorem claim_4_5_4 (hBi : IsBiaffine X) (hS : IsSteiner X)
    {o a c : X} (hac : a ≠ c) (ho : o ∉ line a c) :
    #(flatHull ({o, a, c} : Set X)) = 9 := by
  set b := midpoint hS a c
  have hb_ac : b ∈ line a c := midpoint_mem_line hS a c
  have hba : b ≠ a := midpoint_ne_left hS hac
  have hbc : b ≠ c := midpoint_ne_right hS hac
  have hac_eq : line a c = {a, c, b} := line_eq_triple_midpoint hS a c
  have hoa : o ≠ a := fun h => ho (h ▸ refl_left a c)
  have hob : o ≠ b := fun h => ho (h ▸ hb_ac)
  have hoc : o ≠ c := fun h => ho (h ▸ refl_right a c)
  set y := midpoint hS o b
  have hy_ob : y ∈ line o b := midpoint_mem_line hS o b
  have hyo : y ≠ o := midpoint_ne_left hS hob
  have hyb : y ≠ b := midpoint_ne_right hS hob
  have hob_eq : line o b = {o, b, y} := line_eq_triple_midpoint hS o b
  have hy_not_ac : y ∉ line a c := fun hy_ac =>
    ho (line_eq_of_mem hb_ac hy_ac hyb.symm ▸
      (line_eq_of_mem (refl_right o b) hy_ob hyb.symm ▸ refl_left o b))
  have hy_not_oa : y ∉ line o a := by
    intro hy_oa
    have heq : line o b = line o a :=
      (line_eq_of_mem (refl_left o b) hy_ob hyo.symm).symm.trans
        (line_eq_of_mem (refl_left o a) hy_oa hyo.symm)
    have hb_oa : b ∈ line o a := heq ▸ refl_right o b
    have hab_oa : line a b = line o a := line_eq_of_mem (refl_right o a) hb_oa hba.symm
    have hab_ac : line a b = line a c := line_eq_of_mem (refl_left a c) hb_ac hba.symm
    exact ho (hab_ac ▸ hab_oa.symm ▸ refl_left o a)
  have hy_not_oc : y ∉ line o c := by
    intro hy_oc
    have heq : line o b = line o c :=
      (line_eq_of_mem (refl_left o b) hy_ob hyo.symm).symm.trans
        (line_eq_of_mem (refl_left o c) hy_oc hyo.symm)
    have hb_oc : b ∈ line o c := heq ▸ refl_right o b
    have hcb_oc : line c b = line o c := line_eq_of_mem (refl_right o c) hb_oc hbc.symm
    have hcb_ac : line c b = line a c := line_eq_of_mem (refl_right a c) hb_ac hbc.symm
    exact ho (hcb_ac ▸ hcb_oc.symm ▸ refl_left o c)
  -- Biaffinity on (o, a, c, b, y) yields x ∈ line o a, z ∈ line o c, line x z = {x, z, y}
  rcases hBi o a c b hb_ac y ⟨hy_ob, hy_not_ac⟩ with
    ⟨⟨x, z⟩, ⟨hx_oa, hz_oc, hy_xz, hxz_ac⟩, _⟩
  have hxa : x ≠ a := fun h => not_mem_of_inter_eq_empty hxz_ac (h ▸ refl_left x z) (refl_left a c)
  have hzc : z ≠ c :=
    fun h => not_mem_of_inter_eq_empty hxz_ac (h ▸ refl_right x z) (refl_right a c)
  have hxo : x ≠ o := by
    intro h; subst h
    have hz_ob : z ∈ line x b :=
      line_eq_of_mem (refl_left x b) hy_ob hyo.symm ▸ mem_line_right_of_mem hy_xz hyo.symm
    rw [hob_eq] at hz_ob
    rcases hz_ob with rfl | rfl | rfl
    · rw [line_self] at hy_xz; exact hyo hy_xz
    · exact not_mem_of_inter_eq_empty hxz_ac (refl_right x b) hb_ac
    · exact hy_not_oc hz_oc
  have hzo : z ≠ o := by
    intro h; subst h
    have hx_ob : x ∈ line z b :=
      line_eq_of_mem (refl_left z b) hy_ob hyo.symm ▸ mem_line_left_of_mem hy_xz hyo.symm
    rw [hob_eq] at hx_ob
    rcases hx_ob with rfl | rfl | rfl
    · rw [line_self] at hy_xz; exact hyo hy_xz
    · exact not_mem_of_inter_eq_empty hxz_ac (refl_left b z) hb_ac
    · exact hy_not_oa hx_oa
  have hx_mid : x = midpoint hS o a := (midpoint_eq_of_mem hS hx_oa hxo hxa).symm
  have hz_mid : z = midpoint hS o c := (midpoint_eq_of_mem hS hz_oc hzo hzc).symm
  have hoa_eq : line o a = {o, a, x} := hx_mid ▸ line_eq_triple_midpoint hS o a
  have hoc_eq : line o c = {o, c, z} := hz_mid ▸ line_eq_triple_midpoint hS o c
  have hxy : x ≠ y := fun h => hy_not_oa (h ▸ hx_oa)
  have hzy : z ≠ y := fun h => hy_not_oc (h ▸ hz_oc)
  have hxz : x ≠ z := by
    intro h; subst h; rw [line_self] at hy_xz; exact hxy hy_xz.symm
  have hy_mid_xz : y = midpoint hS x z := (midpoint_eq_of_mem hS hy_xz hxy.symm hzy.symm).symm
  have hxz_eq : line x z = {x, z, y} := hy_mid_xz ▸ line_eq_triple_midpoint hS x z
  have ho_not_xz : o ∉ line x z := by
    rw [hxz_eq]; rintro (h | h | h)
    · exact hxo h.symm
    · exact hzo h.symm
    · exact hyo h.symm
  -- Biaffinity on (b, x, z, y, o) yields p ∈ line b x, q ∈ line b z, line p q = {p, q, o}
  rcases hBi b x z y hy_xz o ⟨mem_line_left_of_mem hy_ob hyb.symm, ho_not_xz⟩ with
    ⟨⟨p, q⟩, ⟨hp_bx, hq_bz, ho_pq, hpq_xz⟩, _⟩
  have hpx : p ≠ x := fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_left p q) (refl_left x z)
  have hqz : q ≠ z :=
    fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_right p q) (refl_right x z)
  have hpb : p ≠ b := by
    intro h
    have ho_bq : o ∈ line b q := h ▸ ho_pq
    have hq_ob : q ∈ line o b := line_comm b o ▸ mem_line_right_of_mem ho_bq hob.symm
    rw [hob_eq] at hq_ob
    rcases hq_ob with hqo' | hqb' | hqy'
    · have ho_bz : o ∈ line b z := hqo' ▸ hq_bz
      have hbz_eq_oz : line o z = line b z := line_eq_of_mem ho_bz (refl_right b z) hzo.symm
      have hoz_eq_oc : line o z = line o c := line_eq_of_mem (refl_left o c) hz_oc hzo.symm
      have hb_oc : b ∈ line o c := hoz_eq_oc ▸ hbz_eq_oz.symm ▸ refl_left b z
      have hob_eq_oc : line o b = line o c := line_eq_of_mem (refl_left o c) hb_oc hob
      exact hy_not_oc (hob_eq_oc ▸ hy_ob)
    · rw [hqb', line_self] at ho_bq; exact hob ho_bq
    · exact not_mem_of_inter_eq_empty hpq_xz (refl_right p q) (hqy' ▸ hy_xz)
  have hqb : q ≠ b := by
    intro h
    have ho_pb : o ∈ line p b := h ▸ ho_pq
    have hp_ob : p ∈ line o b := line_comm b o ▸ mem_line_left_of_mem ho_pb hob.symm
    rw [hob_eq] at hp_ob
    rcases hp_ob with hpo' | hpb' | hpy'
    · have ho_bx : o ∈ line b x := hpo' ▸ hp_bx
      have hbx_eq_ox : line o x = line b x := line_eq_of_mem ho_bx (refl_right b x) hxo.symm
      have hox_eq_oa : line o x = line o a := line_eq_of_mem (refl_left o a) hx_oa hxo.symm
      have hb_oa : b ∈ line o a := hox_eq_oa ▸ hbx_eq_ox.symm ▸ refl_left b x
      have hob_eq_oa : line o b = line o a := line_eq_of_mem (refl_left o a) hb_oa hob
      exact hy_not_oa (hob_eq_oa ▸ hy_ob)
    · rw [hpb', line_self] at ho_pb; exact hob ho_pb
    · exact not_mem_of_inter_eq_empty hpq_xz (refl_left p q) (hpy' ▸ hy_xz)
  have hp_mid : p = midpoint hS b x := (midpoint_eq_of_mem hS hp_bx hpb hpx).symm
  have hq_mid : q = midpoint hS b z := (midpoint_eq_of_mem hS hq_bz hqb hqz).symm
  have hbx_eq : line b x = {b, x, p} := hp_mid ▸ line_eq_triple_midpoint hS b x
  have hbz_eq : line b z = {b, z, q} := hq_mid ▸ line_eq_triple_midpoint hS b z
  have hpo : p ≠ o := fun h => by
    have ho_bx : o ∈ line b x := h ▸ hp_bx
    have hline : line o b = line o a :=
      (line_eq_of_mem ho_bx (refl_left b x) hob).trans
        ((line_eq_of_mem ho_bx (refl_right b x) hxo.symm).symm.trans
          (line_eq_of_mem (refl_left o a) hx_oa hxo.symm))
    exact hy_not_oa (hline ▸ hy_ob)
  have hqo : q ≠ o := fun h => by
    have ho_bz : o ∈ line b z := h ▸ hq_bz
    have hline : line o b = line o c :=
      (line_eq_of_mem ho_bz (refl_left b z) hob).trans
        ((line_eq_of_mem ho_bz (refl_right b z) hzo.symm).symm.trans
          (line_eq_of_mem (refl_left o c) hz_oc hzo.symm))
    exact hy_not_oc (hline ▸ hy_ob)
  have hpq : p ≠ q := fun h => by subst h; rw [line_self] at ho_pq; exact hpo ho_pq.symm
  have ho_mid_pq : o = midpoint hS p q := (midpoint_eq_of_mem hS ho_pq hpo.symm hqo.symm).symm
  have hpq_eq : line p q = {p, q, o} := ho_mid_pq ▸ line_eq_triple_midpoint hS p q
  -- Show line p q ∩ line a c = ∅
  have hp_not_ac : p ∉ line a c := by
    rw [hac_eq]; rintro (h | h | h)
    · have hq_oa : q ∈ line o a :=
        line_comm a o ▸ (h ▸ mem_line_right_of_mem ho_pq hpo)
      rw [hoa_eq] at hq_oa
      rcases hq_oa with hq1 | hq2 | hq3
      · exact hqo hq1
      · exact hpq (h.trans hq2.symm)
      · exact not_mem_of_inter_eq_empty hpq_xz (refl_right p q) (hq3 ▸ refl_left x z)
    · have hx_ac : x ∈ line a c :=
        line_eq_of_mem hb_ac (refl_right a c) hbc ▸ (h ▸ mem_line_right_of_mem hp_bx hpb.symm)
      exact not_mem_of_inter_eq_empty hxz_ac (refl_left x z) hx_ac
    · exact hpb h
  have hq_not_ac : q ∉ line a c := by
    rw [hac_eq]; rintro (h | h | h)
    · have hz_ac : z ∈ line a c :=
        line_eq_of_mem hb_ac (refl_left a c) hba ▸ (h ▸ mem_line_right_of_mem hq_bz hqb.symm)
      exact not_mem_of_inter_eq_empty hxz_ac (refl_right x z) hz_ac
    · have hp_oc : p ∈ line o c :=
        line_comm c o ▸ (h ▸ mem_line_left_of_mem ho_pq hqo)
      rw [hoc_eq] at hp_oc
      rcases hp_oc with hp1 | hp2 | hp3
      · exact hpo hp1
      · exact hpq (hp2.trans h.symm)
      · exact not_mem_of_inter_eq_empty hpq_xz (refl_left p q) (hp3 ▸ refl_right x z)
    · exact hqb h
  have hpq_ac : line p q ∩ line a c = ∅ := by
    ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rw [hpq_eq]; rintro ⟨rfl | rfl | rfl, ht⟩
    · exact hp_not_ac ht
    · exact hq_not_ac ht
    · exact ho ht
  -- Remaining 4 lines via biaffine_steiner_fourth_line
  -- Line 9: c ∈ line q x
  have hc_qx : c ∈ line q x := by
    have hz_not_px : z ∉ line p x := by
      have hpx_eq : line p x = line b x := line_eq_of_mem hp_bx (refl_right b x) hpx
      rw [hpx_eq, hbx_eq]; rintro (rfl | rfl | rfl)
      · exact not_mem_of_inter_eq_empty hxz_ac (refl_right x b) hb_ac
      · exact hxz rfl
      · exact not_mem_of_inter_eq_empty hpq_xz (refl_left z q) (refl_right x z)
    have ho_not_qx : o ∉ line q x := fun ho_qx =>
      not_mem_of_inter_eq_empty hpq_xz
        (line_eq_of_mem (refl_right p q) ho_pq hqo ▸ mem_line_right_of_mem ho_qx hqo)
        (refl_left x z)
    have hz_not_qx : z ∉ line q x := fun hz_qx =>
      have hx_bz : x ∈ line b z :=
        line_eq_of_mem hq_bz (refl_right b z) hqz ▸ mem_line_right_of_mem hz_qx hqz
      by
        rw [hbz_eq] at hx_bz
        rcases hx_bz with rfl | rfl | rfl
        · exact not_mem_of_inter_eq_empty hxz_ac (refl_left b z) hb_ac
        · exact hxz rfl
        · exact not_mem_of_inter_eq_empty hpq_xz (refl_right p x) (refl_left x z)
    exact biaffine_steiner_fourth_line hBi hS
      (mem_line_left_of_mem' hp_bx hpx)
      (line_comm b q ▸ mem_line_right_of_mem hq_bz hqb.symm)
      hz_not_px
      (midpoint_comm hS p q ▸ ho_mid_pq)
      (by rw [hz_mid, midpoint_invol hS])
      hzo.symm ho_not_qx hz_not_qx
  have hqx_eq : line q x = {q, x, c} := by
    have hcq : c ≠ q := fun h => hq_not_ac (h ▸ refl_right a c)
    have hcx : c ≠ x := fun h =>
      not_mem_of_inter_eq_empty hxz_ac (h ▸ refl_left x z) (refl_right a c)
    rw [line_eq_triple_midpoint hS q x, midpoint_eq_of_mem hS hc_qx hcq hcx]
  -- Line 10: a ∈ line p z
  have ha_pz : a ∈ line p z := by
    have hx_not_qz : x ∉ line q z := by
      have hqz_eq : line q z = line b z := line_eq_of_mem hq_bz (refl_right b z) hqz
      rw [hqz_eq, hbz_eq]; rintro (rfl | rfl | rfl)
      · exact not_mem_of_inter_eq_empty hxz_ac (refl_left b z) hb_ac
      · exact hxz rfl
      · exact not_mem_of_inter_eq_empty hpq_xz (refl_right p x) (refl_left x z)
    have ho_not_pz : o ∉ line p z := fun ho_pz =>
      not_mem_of_inter_eq_empty hpq_xz
        (line_eq_of_mem (refl_left p q) ho_pq hpo ▸ mem_line_right_of_mem ho_pz hpo)
        (refl_right x z)
    have hx_not_pz : x ∉ line p z := fun hx_pz =>
      have hz_bx : z ∈ line b x :=
        line_eq_of_mem hp_bx (refl_right b x) hpx ▸ mem_line_right_of_mem hx_pz hpx
      by
        rw [hbx_eq] at hz_bx
        rcases hz_bx with rfl | rfl | rfl
        · exact not_mem_of_inter_eq_empty hxz_ac (refl_right x b) hb_ac
        · exact hxz rfl
        · exact not_mem_of_inter_eq_empty hpq_xz (refl_left z q) (refl_right x z)
    exact biaffine_steiner_fourth_line hBi hS
      (mem_line_left_of_mem' hq_bz hqz)
      (line_comm b p ▸ mem_line_right_of_mem hp_bx hpb.symm)
      hx_not_qz
      ho_mid_pq
      (by rw [hx_mid, midpoint_invol hS])
      hxo.symm ho_not_pz hx_not_pz
  have hpz_eq : line p z = {p, z, a} := by
    have hap : a ≠ p := fun h => hp_not_ac (h ▸ refl_left a c)
    have haz : a ≠ z := fun h =>
      not_mem_of_inter_eq_empty hxz_ac (h ▸ refl_right x z) (refl_left a c)
    rw [line_eq_triple_midpoint hS p z, midpoint_eq_of_mem hS ha_pz hap haz]
  -- Line 11: y ∈ line p c
  have hy_pc : y ∈ line p c := by
    have hpa : p ≠ a := fun h => hp_not_ac (h ▸ refl_left a c)
    have hpc : p ≠ c := fun h => hp_not_ac (h ▸ refl_right a c)
    have hz_not_pc : z ∉ line p c := fun hz_pc =>
      have ha_pc : a ∈ line p c := line_eq_of_mem (refl_left p c) hz_pc
        (fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_left p q) (refl_right x z)) ▸ ha_pz
      hp_not_ac (line_eq_of_mem ha_pc (refl_right p c) hac ▸ refl_left p c)
    have hx_not_pc : x ∉ line p c := fun hx_pc =>
      have hb_pc : b ∈ line p c := line_eq_of_mem (refl_left p c) hx_pc hpx ▸
        mem_line_left_of_mem' hp_bx hpx
      hp_not_ac (line_eq_of_mem hb_ac (refl_right a c) hbc ▸
        (line_eq_of_mem hb_pc (refl_right p c) hbc).symm ▸ refl_left p c)
    have hz_mid_pa : z = midpoint hS p a := by
      have hz_pa : z ∈ line p a := mem_line_right_of_mem ha_pz hpa
      exact (midpoint_eq_of_mem hS hz_pa
        (fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_left p q) (refl_right x z))
        (fun h => not_mem_of_inter_eq_empty hxz_ac (h ▸ refl_right x z) (refl_left a c))).symm
    exact biaffine_steiner_fourth_line hBi hS
      hb_ac
      (line_comm b p ▸ mem_line_right_of_mem hp_bx hpb.symm)
      (fun hx_ac => not_mem_of_inter_eq_empty hxz_ac (refl_left x z) hx_ac)
      hz_mid_pa
      (midpoint_comm hS x z ▸ hy_mid_xz)
      hxz.symm hz_not_pc hx_not_pc
  have hpc_eq : line p c = {p, c, y} := by
    have hyp : y ≠ p := fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_left p q) hy_xz
    have hyc : y ≠ c := fun h => hy_not_ac (h ▸ refl_right a c)
    rw [line_eq_triple_midpoint hS p c, midpoint_eq_of_mem hS hy_pc hyp hyc]
  -- Line 12: y ∈ line q a
  have hy_qa : y ∈ line q a := by
    have hqc : q ≠ c := fun h => hq_not_ac (h ▸ refl_right a c)
    have hx_not_qa : x ∉ line q a := fun hx_qa =>
      have hc_qa : c ∈ line q a := line_eq_of_mem (refl_left q a) hx_qa
        (fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_right p q) (refl_left x z)) ▸ hc_qx
      hq_not_ac (line_eq_of_mem (refl_right q a) hc_qa hac ▸ refl_left q a)
    have hz_not_qa : z ∉ line q a := fun hz_qa =>
      have hb_qa : b ∈ line q a := line_eq_of_mem (refl_left q a) hz_qa hqz ▸
        mem_line_left_of_mem' hq_bz hqz
      hq_not_ac (line_eq_of_mem (refl_left a c) hb_ac hba.symm ▸
        (line_eq_of_mem (refl_right q a) hb_qa hba.symm).symm ▸ refl_left q a)
    have hx_mid_qc : x = midpoint hS q c := by
      have hx_qc : x ∈ line q c := mem_line_right_of_mem hc_qx hqc
      exact (midpoint_eq_of_mem hS hx_qc
        (fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_right p q) (refl_left x z))
        (fun h => not_mem_of_inter_eq_empty hxz_ac (h ▸ refl_left x z) (refl_right a c))).symm
    exact biaffine_steiner_fourth_line hBi hS
      (line_comm a c ▸ hb_ac)
      (line_comm b q ▸ mem_line_right_of_mem hq_bz hqb.symm)
      (fun hz_ca => not_mem_of_inter_eq_empty hxz_ac (refl_right x z) (line_comm c a ▸ hz_ca))
      hx_mid_qc
      hy_mid_xz
      hxz hx_not_qa hz_not_qa
  have hqa_eq : line q a = {q, a, y} := by
    have hyq : y ≠ q := fun h => not_mem_of_inter_eq_empty hpq_xz (h ▸ refl_right p q) hy_xz
    have hya : y ≠ a := fun h => hy_not_ac (h ▸ refl_left a c)
    rw [line_eq_triple_midpoint hS q a, midpoint_eq_of_mem hS hy_qa hyq hya]
  -- Assemble the 9-element flat S = {a, b, c, x, y, z, p, o, q}
  set S : Set X := {a, b, c, x, y, z, p, o, q}
  have hsub_ac : line a c ⊆ S := by rw [hac_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_oa : line o a ⊆ S := by rw [hoa_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_ob : line o b ⊆ S := by rw [hob_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_oc : line o c ⊆ S := by rw [hoc_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_xz : line x z ⊆ S := by rw [hxz_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_bx : line b x ⊆ S := by rw [hbx_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_bz : line b z ⊆ S := by rw [hbz_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_pq : line p q ⊆ S := by rw [hpq_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_qx : line q x ⊆ S := by rw [hqx_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_pz : line p z ⊆ S := by rw [hpz_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_pc : line p c ⊆ S := by rw [hpc_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hsub_qa : line q a ⊆ S := by rw [hqa_eq]; rintro t (rfl | rfl | rfl) <;> simp [S]
  have hS_flat : IsFlat S :=
    isFlat_nine_of_twelve_lines hac_eq hoa_eq hob_eq hoc_eq hxz_eq hbx_eq
      hbz_eq hpq_eq hqx_eq hpz_eq hpc_eq hqa_eq
  have hF_eq_S : flatHull ({o, a, c} : Set X) = S := by
    apply Subset.antisymm
    · refine flatHull_minimal hS_flat ?_
      rintro t (rfl | rfl | rfl) <;> simp [S]
    · have hF := isFlat_flatHull ({o, a, c} : Set X)
      have hoF : o ∈ flatHull ({o, a, c} : Set X) := subset_flatHull _ (Or.inl rfl)
      have haF : a ∈ flatHull ({o, a, c} : Set X) := subset_flatHull _ (Or.inr (Or.inl rfl))
      have hcF : c ∈ flatHull ({o, a, c} : Set X) := subset_flatHull _ (Or.inr (Or.inr rfl))
      have hbF : b ∈ flatHull ({o, a, c} : Set X) := hF a haF c hcF hb_ac
      have hyF : y ∈ flatHull ({o, a, c} : Set X) := hF o hoF b hbF hy_ob
      have hxF : x ∈ flatHull ({o, a, c} : Set X) := hF o hoF a haF hx_oa
      have hzF : z ∈ flatHull ({o, a, c} : Set X) := hF o hoF c hcF hz_oc
      have hpF : p ∈ flatHull ({o, a, c} : Set X) := hF b hbF x hxF hp_bx
      have hqF : q ∈ flatHull ({o, a, c} : Set X) := hF b hbF z hzF hq_bz
      rintro t (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
  rw [hF_eq_S]
  have hS_union : S = line a c ∪ line x z ∪ line p q := by
    rw [hac_eq, hxz_eq, hpq_eq]
    ext t
    simp only [S, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    · rintro (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) <;> simp
  rw [hS_union,
    Cardinal.mk_union_of_disjoint
      (Disjoint.union_left (Set.disjoint_iff_inter_eq_empty.mpr (inter_comm _ _ ▸ hpq_ac))
        (Set.disjoint_iff_inter_eq_empty.mpr (inter_comm _ _ ▸ hpq_xz))),
    Cardinal.mk_union_of_disjoint (Set.disjoint_iff_inter_eq_empty.mpr (inter_comm _ _ ▸ hxz_ac)),
    hS.mk_line_pair hac, hS.mk_line_pair hxz, hS.mk_line_pair hpq]
  norm_num

/-- Every biaffine `3`-long liner is Playfair (converse direction of Theorem 4.5.3). -/
theorem isPlayfair_of_isBiaffine_and_isLong_three (hBi : IsBiaffine X) (h3 : IsLong X 3) :
    IsPlayfair X := by
  have hAff : IsAffine X := isAffine_of_isBiaffine hBi
  by_cases h4 : IsLong X 4
  · exact (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).1
  · rcases isKBalanced_two_of_isAffine hAff with ⟨μ, hμ⟩
    have hS : IsSteiner X := by
      unfold IsLong at h4; push Not at h4
      rcases h4 with ⟨L, hL, hL4⟩
      have hμ3 : μ = 3 :=
        cardinal_eq_nat_of_le_of_lt (hμ.mk_line hL ▸ h3 L hL)
          (by simpa [hμ.mk_line hL] using hL4)
      exact (hμ3 ▸ hμ : IsKBalancedWith X 2 3)
    have hH : IsHall X := by
      refine ⟨hS, fun P hPflat hPrank => ?_⟩
      rcases exists_set_mk_eq_rank P with ⟨B, hPB, hBcard⟩
      rw [hPrank] at hBcard
      rcases exists_pair_ne_of_two_le_mk (by rw [hBcard]; norm_num) with ⟨a, haB, b, hbB, hab⟩
      rcases exists_third_ne_of_two_lt_mk (by rw [hBcard]; norm_num) a b with ⟨c, hcB, hca, hcb⟩
      have hB_eq : B = {a, b, c} := by
        apply Subset.antisymm _ (fun t ht => by rcases ht with rfl | rfl | rfl <;> assumption)
        intro t htB
        by_contra ht_not
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at ht_not
        have h4le : (4 : Cardinal.{u}) ≤ #B :=
          mk_quad_eq_four hab hca.symm (Ne.symm ht_not.1) hcb.symm (Ne.symm ht_not.2.1)
            (Ne.symm ht_not.2.2) ▸
            Cardinal.mk_le_mk_of_subset (fun w hw => by
              rcases hw with rfl | rfl | rfl | rfl <;> assumption)
        rw [hBcard] at h4le; exact not_lt_of_ge h4le (by norm_num)
      rw [hB_eq] at hPB
      have hc_not_ab : c ∉ line a b := by
        intro hc_ab
        have hsub : flatHull ({a, b, c} : Set X) ⊆ line a b :=
          flatHull_minimal (isFlat_line a b) (by
            rintro t (rfl | rfl | rfl)
            · exact refl_left t b
            · exact refl_right a t
            · exact hc_ab)
        have hle2 : rank P ≤ 2 := by
          calc rank P ≤ rank (flatHull ({a, b, c} : Set X)) := rank_mono hPB
            _ ≤ rank (line a b) := rank_mono hsub
            _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two (line a b)).mp ⟨a, b, hab, rfl⟩).2
        rw [hPrank] at hle2; exact not_lt_of_ge hle2 (by norm_num)
      have hB9 : #(flatHull ({a, b, c} : Set X)) = 9 := by
        have heq : ({a, b, c} : Set X) = {c, a, b} := by ext; simp [or_comm, or_left_comm]
        rw [heq]; exact claim_4_5_4 hBi hS hab hc_not_ab
      rcases exists_line_and_point_not_mem_of_isPlane ⟨hPflat, hPrank⟩ with
        ⟨L, ⟨p, q, hpq, rfl⟩, hLP, r, hrP, hrL⟩
      have hPQR_sub : flatHull ({r, p, q} : Set X) ⊆ P :=
        flatHull_minimal hPflat (by
          rintro t (rfl | rfl | rfl)
          · exact hrP
          · exact hLP (refl_left t q)
          · exact hLP (refl_right p t))
      have hPQR9 : #(flatHull ({r, p, q} : Set X)) = 9 := claim_4_5_4 hBi hS hpq hrL
      exact le_antisymm
        (hB9 ▸ Cardinal.mk_le_mk_of_subset hPB)
        (hPQR9 ▸ Cardinal.mk_le_mk_of_subset hPQR_sub)
    exact (isHall_iff_isSteiner_and_isPlayfair.mp hH).2

/-- **Theorem 4.5.3**: A liner `X` with `2 < #X` is Playfair if and only if it is
biaffine and `3`-long. -/
theorem isPlayfair_iff_isBiaffine_and_isLong_three (hcard : (2 : Cardinal.{u}) < #X) :
    IsPlayfair X ↔ IsBiaffine X ∧ IsLong X 3 :=
  ⟨fun hPlay => ⟨isBiaffine_of_isPlayfair hPlay, isLong_three_of_isPlayfair hPlay hcard⟩,
   fun ⟨hBi, h3⟩ => isPlayfair_of_isBiaffine_and_isLong_three hBi h3⟩

/-! ### Exercise 4.5.5 and Question 4.5.6 -/

/-- **Exercise 4.5.5**: A liner `X` is affine and regular if and only if for every
`o, x, y, z : X` and `p ∈ flatHull {o, x, y, z} \ flatHull {o, x, y}`, there exists a
unique `q ∈ line o z` such that `line p q ∩ flatHull {o, x, y} = ∅`. -/
theorem isAffine_and_isRegular_iff_unique_parallel_quad :
    (IsAffine X ∧ IsRegular X) ↔
      ∀ o x y z : X, ∀ p ∈ flatHull ({o, x, y, z} : Set X) \ flatHull ({o, x, y} : Set X),
        ∃! q : X, q ∈ line o z ∧ line p q ∩ flatHull ({o, x, y} : Set X) = ∅ := by
  constructor
  · rintro ⟨hAff, hReg⟩ o x y z p ⟨hp_4, hp_not_3⟩
    have h3Rk : IsKRanked X 3 :=
      (isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
    set A : Set X := flatHull ({o, x, y} : Set X)
    have hA : IsFlat A := isFlat_flatHull _
    have hoA : o ∈ A := subset_flatHull _ (Or.inl rfl)
    have hz_not_A : z ∉ A := by
      intro hzA
      have hsub : flatHull ({o, x, y, z} : Set X) ⊆ A :=
        flatHull_minimal hA (by
          rintro t (rfl | rfl | rfl | rfl)
          · exact hoA
          · exact subset_flatHull _ (Or.inr (Or.inl rfl))
          · exact subset_flatHull _ (Or.inr (Or.inr rfl))
          · exact hzA)
      exact hp_not_3 (hsub hp_4)
    have hA_inter_oz : A ∩ line o z = {o} := by
      ext t
      constructor
      · rintro ⟨htA, ht_oz⟩
        rw [mem_singleton_iff]
        by_contra hto
        exact hz_not_A (hA o hoA t htA
          (line_eq_of_mem (refl_left o z) ht_oz (Ne.symm hto) ▸ refl_right o z))
      · rintro rfl; exact ⟨hoA, refl_left t z⟩
    by_cases hp_oz : p ∈ line o z
    · refine ⟨p, ⟨hp_oz, line_self_inter_eq_empty hp_not_3⟩, fun q ⟨hq_oz, hpq_A⟩ => ?_⟩
      by_contra hqp
      have hline : line p q = line o z := line_eq_of_mem hp_oz hq_oz (Ne.symm hqp)
      exact not_mem_of_inter_eq_empty hpq_A (hline ▸ refl_left o z) hoA
    · have h4_eq : flatHull ({o, x, y, z} : Set X) = flatHull (insert z A) := by
        rw [flatHull_insert_flatHull]; congr 1; ext; simp [or_comm, or_left_comm]
      rw [h4_eq, hReg A hA o hoA z hz_not_A] at hp_4
      rcases mem_lineUnion.mp hp_4 with ⟨a, haA, b, hb_oz, hp_ab⟩
      have hbo : b ≠ o := fun h => hp_not_3 (hA a haA o hoA (h ▸ hp_ab))
      have hao : a ≠ o :=
        fun h => hp_oz (line_eq_of_mem (refl_left o z) hb_oz hbo.symm ▸ (h ▸ hp_ab))
      have hob_eq : line o b = line o z := line_eq_of_mem (refl_left o z) hb_oz hbo.symm
      have hp_not_oa : p ∉ line o a := fun h => hp_not_3 (hA o hoA a haA h)
      rcases hAff o a b p ⟨hp_ab, hp_not_oa⟩ with ⟨q, hq_ob, hiff⟩
      have hq_oz : q ∈ line o z := hob_eq ▸ hq_ob
      have hqp_oa : line q p ∩ line o a = ∅ := (hiff q hq_ob).mp rfl
      have hqo : q ≠ o := fun h =>
        not_mem_of_inter_eq_empty hqp_oa (h ▸ refl_left q p) (refl_left o a)
      have hq_not_A : q ∉ A := fun h => hqo (mem_singleton_iff.mp (hA_inter_oz ▸ ⟨h, hq_oz⟩))
      have hb_not_A : b ∉ A := fun h => hbo (mem_singleton_iff.mp (hA_inter_oz ▸ ⟨h, hb_oz⟩))
      have hpq_A : line p q ∩ A = ∅ := by
        ext w; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨hw_pq, hwA⟩
        have hwa : w ≠ a := fun h =>
          not_mem_of_inter_eq_empty hqp_oa (line_comm p q ▸ hw_pq) (h ▸ refl_right o a)
        have hpw : p ≠ w := fun h => hp_not_3 (h ▸ hwA)
        have hpq : p ≠ q := fun h => hp_oz (h ▸ hq_oz)
        have hpb : p ≠ b := fun h => hp_oz (h ▸ hb_oz)
        have hbq : b ≠ q := by
          intro h
          have hw_pb : w ∈ line p b := h.symm ▸ hw_pq
          have hw_ab : w ∈ line a b := line_eq_of_mem hp_ab (refl_right a b) hpb ▸ hw_pb
          exact hb_not_A (hA a haA w hwA (mem_line_right_of_mem hw_ab hwa.symm))
        have hb_not_aw : b ∉ line a w := fun h => hb_not_A (hA a haA w hwA h)
        set P : Set X := flatHull (insert b (line a w))
        have hP : IsPlane P := isPlane_flatHull_insert ⟨a, w, hwa.symm, rfl⟩ hb_not_aw
        have haw_P : line a w ⊆ P := Subset.trans (subset_insert b _) (subset_flatHull _)
        have hbP : b ∈ P := subset_flatHull _ (Or.inl rfl)
        have hpP : p ∈ P := hP.1 a (haw_P (refl_left a w)) b hbP hp_ab
        have hqP : q ∈ P := hP.1 p hpP w (haw_P (refl_right a w))
          (mem_line_right_of_mem hw_pq hpw)
        have hoP : o ∈ P := hP.1 b hbP q hqP
          (line_eq_of_mem hb_oz hq_oz hbq ▸ refl_left o z)
        have ho_aw : o ∈ line a w := by
          by_contra ho_not_aw
          have hPeq : P = flatHull (insert o (line a w)) :=
            plane_eq_flatHull_insert_of_isKRanked_three h3Rk hP ⟨a, w, hwa.symm, rfl⟩
              haw_P hoP ho_not_aw
          exact hb_not_A (flatHull_minimal hA (insert_subset hoA (hA a haA w hwA)) (hPeq ▸ hbP))
        have hw_oa : w ∈ line o a := line_comm a o ▸ mem_line_right_of_mem ho_aw hao
        exact not_mem_of_inter_eq_empty hqp_oa (line_comm p q ▸ hw_pq) hw_oa
      refine ⟨q, ⟨hq_oz, hpq_A⟩, fun q' ⟨hq'_oz, hpq'_A⟩ => ?_⟩
      have hq'p_oa : line q' p ∩ line o a = ∅ := by
        ext t; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨ht1, ht2⟩
        exact not_mem_of_inter_eq_empty hpq'_A (line_comm q' p ▸ ht1) (hA o hoA a haA ht2)
      exact ((hiff q' (hob_eq.symm ▸ hq'_oz)).mpr hq'p_oa).symm
  · intro hCond
    have hAff : IsAffine X := by
      intro o x y p ⟨hpxy, hp_not_ox⟩
      have h3_eq : flatHull ({o, x, x} : Set X) = line o x := by
        rw [← flatHull_pair o x]; congr 1; ext; simp
      have hp_4 : p ∈ flatHull ({o, x, x, y} : Set X) :=
        isFlat_flatHull _ x (subset_flatHull _ (Or.inr (Or.inl rfl)))
          y (subset_flatHull _ (Or.inr (Or.inr (Or.inr rfl)))) hpxy
      rcases hCond o x x y p ⟨hp_4, h3_eq ▸ hp_not_ox⟩ with ⟨q, ⟨hq_oy, hpq_ox⟩, huniq⟩
      rw [h3_eq] at hpq_ox
      refine ⟨q, hq_oy, fun v hv_oy => ?_⟩
      constructor
      · rintro rfl; rwa [line_comm q p]
      · intro hv_disj
        exact (huniq v ⟨hv_oy, by rw [h3_eq, line_comm p v]; exact hv_disj⟩).symm
    refine ⟨hAff, ?_⟩
    by_cases h3Long : IsLong X 3
    · -- Helper: flatHull {o, x, y, p} = lineUnion (flatHull {o, x, y}) (line o p)
      have hquad_lu : ∀ o x y p : X, p ∉ flatHull ({o, x, y} : Set X) →
          flatHull ({o, x, y, p} : Set X) =
          lineUnion (flatHull ({o, x, y} : Set X)) (line o p) := by
        intro o x y p hp_not
        set A : Set X := flatHull ({o, x, y} : Set X)
        have hA : IsFlat A := isFlat_flatHull _
        have hoA : o ∈ A := subset_flatHull _ (Or.inl rfl)
        have hop : o ≠ p := fun h => hp_not (h ▸ hoA)
        apply Subset.antisymm
        · intro w hw
          by_cases hwA : w ∈ A
          · exact mem_lineUnion.mpr ⟨w, hwA, o, refl_left o p, refl_left w o⟩
          · rcases hCond o x y p w ⟨hw, hwA⟩ with ⟨q, ⟨hq_op, hwq_A⟩, huniq⟩
            rcases h3Long.exists_third_point hop with ⟨r₀, hr₀_op, hr₀o, hr₀p⟩
            have hr_ex : ∃ r ∈ line o p, r ≠ o ∧ r ≠ q := by
              by_cases hpq : p = q
              · exact ⟨r₀, hr₀_op, hr₀o, hpq ▸ hr₀p⟩
              · exact ⟨p, refl_right o p, hop.symm, hpq⟩
            rcases hr_ex with ⟨r, hr_op, hro, hrq⟩
            have hne : (line w r ∩ A).Nonempty := by
              rw [Set.nonempty_iff_ne_empty]
              intro hEmpty
              exact hrq (huniq r ⟨hr_op, hEmpty⟩)
            rcases hne with ⟨a, ha_wr, haA⟩
            have hra : r ≠ a := fun h =>
              hp_not (hA o hoA r (h ▸ haA)
                (line_eq_of_mem (refl_left o p) hr_op hro.symm ▸ refl_right o p))
            exact mem_lineUnion.mpr ⟨a, haA, r, hr_op,
              line_comm r a ▸ mem_line_left_of_mem ha_wr hra⟩
        · have hsub : insert p A ⊆ flatHull ({o, x, y, p} : Set X) := by
            intro t ht
            rcases ht with rfl | htA
            · exact subset_flatHull _ (Or.inr (Or.inr (Or.inr rfl)))
            · exact flatHull_mono (by rintro u (rfl | rfl | rfl) <;> simp) htA
          exact (lineUnion_line_subset_flatHull_insert hoA).trans
            (flatHull_minimal (isFlat_flatHull _) hsub)
      -- First prove IsKRegular X 3
      have h3Reg : IsKRegular X 3 := by
        intro S hS o ho p hp
        by_cases hS2 : #S < 2
        · exact isKRegular_two S hS2 o ho p hp
        push Not at hS2
        rcases exists_pair_eq_of_two_le_mk_lt_three hS2 hS with ⟨a₁, a₂, _, rfl⟩
        have hEq3 : flatHull ({a₁, a₂} : Set X) = flatHull ({o, a₁, a₂} : Set X) := by
          apply Subset.antisymm
          · exact flatHull_mono (by rintro t (rfl | rfl) <;> simp)
          · exact flatHull_minimal (isFlat_flatHull _) (by
              rintro t (rfl | rfl | rfl)
              · exact ho
              · exact subset_flatHull _ (Or.inl rfl)
              · exact subset_flatHull _ (Or.inr rfl))
        have hIns : flatHull (insert p ({a₁, a₂} : Set X)) = flatHull ({o, a₁, a₂, p} : Set X) := by
          rw [← flatHull_insert_flatHull, hEq3, flatHull_insert_flatHull]
          congr 1; ext; simp [or_comm, or_left_comm]
        rw [hIns, hEq3]
        exact hquad_lu o a₁ a₂ p (hEq3 ▸ hp)
      have h3Rk : IsKRanked X 3 :=
        (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).1
      -- Next prove IsKRegular X 4
      have h4Reg : IsKRegular X 4 := by
        intro S hS o ho p hp
        by_cases hS3 : #S < 3
        · exact h3Reg S hS3 o ho p hp
        push Not at hS3
        have hS_eq3 : #S = 3 := cardinal_eq_nat_of_le_of_lt hS3 (by simpa using hS)
        -- Clean direct proof of hEq3 for rank < 3
        have hEq3' : ∃ x y : X, flatHull S = flatHull ({o, x, y} : Set X) := by
          by_cases hr3 : rank (flatHull S) = 3
          · have hP : IsPlane (flatHull S) := ⟨isFlat_flatHull S, hr3⟩
            rcases exists_line_and_point_not_mem_of_isPlane hP with
              ⟨L, ⟨u, v, huv, rfl⟩, hLP, _, _, _⟩
            have hx_ex : ∃ x ∈ flatHull S, x ≠ o := by
              by_cases huo : u = o
              · exact ⟨v, hLP (refl_right u v), huo ▸ huv.symm⟩
              · exact ⟨u, hLP (refl_left u v), huo⟩
            rcases hx_ex with ⟨x, hxP, hxo⟩
            have hy_ex : ∃ y ∈ flatHull S, y ∉ line o x := by
              by_contra h; push Not at h
              have hle2 : rank (flatHull S) ≤ 2 := by
                calc rank (flatHull S) ≤ rank (line o x) := rank_mono h
                  _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two (line o x)).mp
                      ⟨o, x, hxo.symm, rfl⟩).2
              rw [hr3] at hle2; exact not_lt_of_ge hle2 (by norm_num)
            rcases hy_ex with ⟨y, hyP, hy_ox⟩
            exact ⟨x, y, plane_eq_flatHull_triple h3Rk hP ho hxP hxo.symm hyP hy_ox⟩
          · have hr_lt3 : rank (flatHull S) < 3 :=
              lt_of_le_of_ne (by rw [rank_flatHull, ← hS_eq3]; exact rank_le_mk S) hr3
            by_cases hex : ∃ x ∈ flatHull S, x ≠ o
            · rcases hex with ⟨x, hxF, hxo⟩
              have hsub : flatHull S ⊆ line o x := by
                intro y hyF
                by_contra hy_ox
                have hP : IsPlane (flatHull (insert y (line o x))) :=
                  isPlane_flatHull_insert ⟨o, x, hxo.symm, rfl⟩ hy_ox
                have hsubF : flatHull (insert y (line o x)) ⊆ flatHull S :=
                  flatHull_minimal (isFlat_flatHull S)
                    (insert_subset hyF (isFlat_flatHull S o ho x hxF))
                exact not_lt_of_ge (hP.2 ▸ rank_mono hsubF) hr_lt3
              refine ⟨x, x, Subset.antisymm ?_ ?_⟩
              · exact hsub.trans (by
                  rw [← flatHull_pair o x]; exact flatHull_mono (by rintro t (rfl | rfl) <;> simp))
              · exact flatHull_minimal (isFlat_flatHull S)
                  (by rintro t (rfl | rfl | rfl) <;> assumption)
            · push Not at hex
              refine ⟨o, o, Subset.antisymm ?_ ?_⟩
              · intro t ht; rw [hex t ht]; exact subset_flatHull _ (Or.inl rfl)
              · exact flatHull_minimal (isFlat_flatHull S)
                  (by rintro t (rfl | rfl | rfl) <;> exact ho)
        rcases hEq3' with ⟨x, y, hFS⟩
        have hIns : flatHull (insert p S) = flatHull ({o, x, y, p} : Set X) := by
          rw [← flatHull_insert_flatHull, hFS, flatHull_insert_flatHull]
          congr 1; ext; simp [or_comm, or_left_comm]
        rw [hIns, hFS]
        exact hquad_lu o x y p (hFS ▸ hp)
      by_cases hcard : (2 : Cardinal.{u}) < #X
      · have h12 : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
          (playfair_tfae (X := X) hcard).out 1 2
        have hPlay : IsPlayfair X := h12.mpr ⟨hAff, h3Reg, h3Long⟩
        have h4Rk : IsKRanked X 4 :=
          (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h4Reg)).1
        have h51 : (IsKRanked X 4 ∨ IsKBalanced X 4) ↔ IsRegular X :=
          (playfair_regular_tfae hPlay).out 5 1
        exact h51.mp (Or.inl h4Rk)
      · push Not at hcard
        exact isRegular_of_mk_le_two hcard
    · have hpair : ∀ u v : X, line u v = {u, v} :=
        line_eq_pair_of_isKBalanced_two_of_not_isLong_three
          (isKBalanced_two_of_isAffine hAff) h3Long
      intro A _ a ha b _
      have hflat : IsFlat (insert b A) := isFlat_of_forall_line_eq_pair hpair (insert b A)
      apply Subset.antisymm _ (lineUnion_line_subset_flatHull_insert ha)
      rw [flatHull_eq_self hflat]
      rintro t (rfl | htA)
      · exact mem_lineUnion.mpr ⟨a, ha, t, refl_right a t, refl_right a t⟩
      · exact mem_lineUnion.mpr ⟨t, htA, a, refl_left a b, refl_left t a⟩

/-- **Question 4.5.6**: Is every finite balanced affine liner of rank `4` regular? -/
def Question_4_5_6 : Prop :=
  ∀ (X : Type) [Liner X] [Finite X],
    IsBalanced X → IsAffine X → rank (Set.univ : Set X) = 4 → IsRegular X

end PlayfairRegularity

end Liner
