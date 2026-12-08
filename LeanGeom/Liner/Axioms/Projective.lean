import LeanGeom.Liner.Axioms.Balanced
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.TFAE

/-!
# Projective Liners and Subplanes (§3.4–3.5)

Characterization of projective liners (`projective_tfae`, Theorem 3.4.1),
Corollaries 3.4.2–3.4.4, maximal `κ`-long flats (`IsLongFlat`, `IsMaximalLongFlat`,
Lemma 3.4.7, Theorem 3.4.11), near-pencils (`IsNearPencil`, Theorem 3.4.13),
intersection of flats and hyperplanes (Proposition 3.4.14, Corollaries 3.4.15–3.4.16),
first-order axiomatization (Theorem 3.4.17), and Bruck's theorem on projective subplanes
(`bruck_subplane_order`, Theorem 3.5.1, Problem 3.5.2).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 3.4. Projective liners -/

/-- Theorem 3.4.1: For every liner `X`, the following conditions are equivalent:
    (1) `X` is `0`-hypoparallel;
    (2) `X` is `0`-parallel;
    (3) any disjoint lines in `X` are skew (`rank (L ∪ Λ) = 4`);
    (4) `X` is projective;
    (5) `X` is strongly regular. -/
theorem projective_tfae :
    List.TFAE
      [ IsKHypoparallel X 0
      , IsKParallel X 0
      , ∀ L Λ : Set X, IsLine L → IsLine Λ → Disjoint L Λ → rank (L ∪ Λ) = 4
      , IsProjective X
      , IsStronglyRegular X ] := by
  have h23 : IsKParallel X 0 →
      ∀ L Λ : Set X, IsLine L → IsLine Λ → Disjoint L Λ → rank (L ∪ Λ) = 4 := by
    intro h0 L Λ hL hΛ hdisj
    rcases hL with ⟨a, b, hab, rfl⟩
    rcases hΛ with ⟨c, d, hcd, rfl⟩
    have hle4 : rank (line a b ∪ line c d) ≤ 4 := by
      have hspan : line a b ∪ line c d ⊆ flatHull ({a, b, c, d} : Set X) := by
        intro z hz
        rcases hz with hzL | hzΛ
        · exact isFlat_flatHull _ a (subset_flatHull _ (Or.inl rfl))
            b (subset_flatHull _ (Or.inr (Or.inl rfl))) hzL
        · exact isFlat_flatHull _ c (subset_flatHull _ (Or.inr (Or.inr (Or.inl rfl))))
            d (subset_flatHull _ (Or.inr (Or.inr (Or.inr rfl)))) hzΛ
      exact le_trans (rank_le_mk_of_subset_flatHull hspan) (mk_quad_le_four a b c d)
    have hgt2 : (2 : Cardinal.{u}) < rank (line a b ∪ line c d) := by
      have hL_rank : rank (line a b) = 2 :=
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab, rfl⟩).2
      refine lt_of_le_of_ne (hL_rank ▸ rank_mono subset_union_left) fun heq => ?_
      have hEq : line a b = flatHull (line a b ∪ line c d) :=
        isKRanked_two (line a b) (flatHull (line a b ∪ line c d))
          (isFlat_of_isLine ⟨a, b, hab, rfl⟩) (isFlat_flatHull _)
          (Subset.trans subset_union_left (subset_flatHull _))
          (by rw [rank_flatHull, hL_rank, ← heq])
          (by rw [hL_rank]; exact Cardinal.natCast_lt_aleph0)
          (le_of_eq hL_rank)
      have hc_ab : c ∈ line a b :=
        hEq ▸ subset_flatHull _ (Or.inr (refl_left c d))
      exact Set.disjoint_left.mp hdisj hc_ab (refl_left c d)
    by_contra hne4
    have hrank3 : rank (flatHull (line a b ∪ line c d)) = 3 := by
      rw [rank_flatHull]
      simpa using cardinal_eq_succ_of_lt_of_le (n := 2) (by norm_num; exact hgt2)
        (cardinal_le_nat_of_lt_succ (k := 3) (by norm_num; exact lt_of_le_of_ne hle4 hne4))
    have hP : IsPlane (flatHull (line a b ∪ line c d)) :=
      ⟨isFlat_flatHull _, hrank3⟩
    have hL_sub : line a b ⊆ flatHull (line a b ∪ line c d) :=
      Subset.trans subset_union_left (subset_flatHull _)
    have hΛ_sub : line c d ⊆ flatHull (line a b ∪ line c d) \ line a b :=
      fun z hz => ⟨subset_flatHull _ (Or.inr hz), Set.disjoint_right.mp hdisj hz⟩
    have hc_mem : c ∈ flatHull (line a b ∪ line c d) \ line a b :=
      hΛ_sub (refl_left c d)
    have hcard0 := h0 _ _ hP ⟨a, b, hab, rfl⟩ hL_sub c hc_mem
    have hne0 :
        #{M : Set X | IsLine M ∧ c ∈ M ∧ M ⊆ flatHull (line a b ∪ line c d) \ line a b} ≠ 0 :=
      Cardinal.mk_ne_zero_iff.mpr
        ⟨⟨line c d, ⟨c, d, hcd, rfl⟩, refl_left c d, hΛ_sub⟩⟩
    exact hne0 hcard0
  have h34 : (∀ L Λ : Set X, IsLine L → IsLine Λ → Disjoint L Λ → rank (L ∪ Λ) = 4) →
      IsProjective X := by
    intro hskew o x y p hpxy v ⟨hvoy, hvp⟩
    by_contra hdisj_ne
    have hdisj : Disjoint (line v p) (line o x) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hdisj_ne)
    have hox : o ≠ x := by
      rintro rfl
      have hline : line v p = line o y := line_eq_of_mem hvoy hpxy hvp
      exact hdisj_ne ⟨o, hline ▸ refl_left o y, refl_left o o⟩
    have hrank4 : rank (line v p ∪ line o x) = 4 :=
      hskew _ _ ⟨v, p, hvp, rfl⟩ ⟨o, x, hox, rfl⟩ hdisj
    have hspan : line v p ∪ line o x ⊆ flatHull ({o, x, y} : Set X) := by
      have hv_hull : v ∈ flatHull ({o, x, y} : Set X) :=
        isFlat_flatHull _ o (subset_flatHull _ (Or.inl rfl))
          y (subset_flatHull _ (Or.inr (Or.inr rfl))) hvoy
      have hp_hull : p ∈ flatHull ({o, x, y} : Set X) :=
        isFlat_flatHull _ x (subset_flatHull _ (Or.inr (Or.inl rfl)))
          y (subset_flatHull _ (Or.inr (Or.inr rfl))) hpxy
      intro z hz
      rcases hz with hz_vp | hz_ox
      · exact isFlat_flatHull _ v hv_hull p hp_hull hz_vp
      · exact isFlat_flatHull _ o (subset_flatHull _ (Or.inl rfl))
          x (subset_flatHull _ (Or.inr (Or.inl rfl))) hz_ox
    have hle3 : rank (line v p ∪ line o x) ≤ 3 :=
      le_trans (rank_le_mk_of_subset_flatHull hspan) (mk_triple_le_three o x y)
    rw [hrank4] at hle3
    exact not_lt_of_ge hle3 (by norm_num)
  tfae_have 1 → 2 := isKHypoparallel_zero_iff_isKParallel_zero.mp
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 5 := isStronglyRegular_of_isProjective
  tfae_have 5 → 1 := isKHypoparallel_zero_of_isStronglyRegular
  tfae_finish

/-- Corollary 3.4.2: Every projective liner is ranked and has the Exchange Property. -/
theorem isRanked_and_hasExchange_of_isProjective (hProj : IsProjective X) :
    IsRanked X ∧ HasExchange X :=
  isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular
      (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hProj))).1

/-- Corollary 3.4.3: A `2`-balanced liner `X` with finite `|X|₂ = k` is projective iff
    `X` is `3`-balanced with `|X|₃ = k ^ 2 - k + 1`. -/
theorem isProjective_iff_isKBalancedWith_three_of_isKBalancedWith_two {k : ℕ}
    (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) :
    IsProjective X ↔ IsKBalancedWith X 3 ((k ^ 2 - k + 1 : ℕ) : Cardinal.{u}) := by
  by_cases hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
  · rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P₀, hP₀⟩
    rcases exists_line_and_point_not_mem_of_isPlane hP₀ with ⟨Λ₀, hΛ₀, _, _, _, _⟩
    have hk2 : 2 ≤ k := by
      exact_mod_cast (two_le_of_isKBalancedWith_two_of_isLine h2 hΛ₀)
    have hnat : 1 + k * (k - 1) = k ^ 2 - k + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_two, Nat.mul_add, Nat.mul_one]
      omega
    have hcard_eq :
        1 + ((0 : Cardinal.{u}) + (k : Cardinal.{u})) * cardSubOne (k : Cardinal.{u}) =
          ((k ^ 2 - k + 1 : ℕ) : Cardinal.{u}) := by
      rw [zero_add, cardSubOne_nat]
      exact_mod_cast hnat
    constructor
    · intro hProj
      have hPar0 : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hProj
      simpa only [hcard_eq] using
        isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hPar0
    · intro h3
      have hlt_nat : k < k ^ 2 - k + 1 := by
        rw [← hnat]
        have : k ≤ k * (k - 1) := by
          calc k = k * 1 := (Nat.mul_one k).symm
            _ ≤ k * (k - 1) := Nat.mul_le_mul_left k (by omega)
        omega
      have hlt : (k : Cardinal.{u}) < ((k ^ 2 - k + 1 : ℕ) : Cardinal.{u}) := by
        exact_mod_cast hlt_nat
      rcases (balanced2_balanced3_structure hrank3 h2 h3).2.1 hlt with ⟨κ, ⟨hParκ, hνκ⟩, _⟩
      have hlam_eq : κ + (k : Cardinal.{u}) = (k : Cardinal.{u}) := by
        rcases (balanced2_balanced3_structure hrank3 h2 h3).1 with ⟨lam, _, huniq⟩
        have h1 : κ + (k : Cardinal.{u}) = lam := huniq _ ⟨le_add_self, hνκ⟩
        have h2' : (k : Cardinal.{u}) = lam :=
          huniq _ ⟨le_rfl, by simpa only [zero_add] using hcard_eq.symm⟩
        exact h1.trans h2'.symm
      have hκ0 : κ = 0 :=
        cardinal_add_right_cancel (by rwa [zero_add]) (Or.inl Cardinal.natCast_lt_aleph0)
      rw [hκ0] at hParκ
      exact isKParallel_zero_iff_isProjective.mp hParκ
  · push Not at hrank3
    have hno_plane : ∀ P : Set X, rank P ≠ 3 := fun P hP =>
      ne_of_lt (lt_of_le_of_lt (rank_mono (subset_univ P)) hrank3) hP
    constructor
    · intro _ A _ hArank
      exact (hno_plane A hArank).elim
    · intro _
      apply isKParallel_zero_iff_isProjective.mp
      intro P _ hP
      exact (hno_plane P hP.2).elim

/-- Corollary 3.4.4: Every finite projective liner `X` of order `l` and rank `r`
    contains `∑ k ∈ Finset.range r, l ^ k` points (satisfying `(l - 1) * #X = l ^ r - 1`). -/
theorem mk_eq_geom_sum_of_hasProjectiveOrder {l r : ℕ}
    (hOrd : HasProjectiveOrder X l) (hrank : rank (Set.univ : Set X) = (r : Cardinal.{u})) :
    #X = ((∑ k ∈ Finset.range r, l ^ k : ℕ) : Cardinal.{u}) ∧
    (l - 1) * (∑ k ∈ Finset.range r, l ^ k) = l ^ r - 1 := by
  have hgeom : (l - 1) * (∑ k ∈ Finset.range r, l ^ k) = l ^ r - 1 := by
    rcases l with _ | m
    · cases r <;> simp
    · rw [Nat.add_sub_cancel, mul_comm]
      exact Nat.eq_sub_of_add_eq (geom_sum_mul_add m r)
  refine ⟨?_, hgeom⟩
  rcases r with _ | _ | m
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    by_contra hne
    have hne_univ : (Set.univ : Set X).Nonempty :=
      Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (by rwa [Cardinal.mk_univ]))
    exact rank_ne_zero_of_nonempty hne_univ hrank
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.cast_one]
    rw [← Cardinal.mk_univ]
    exact isKBalancedWith_one Set.univ isFlat_univ (by simpa using hrank)
  · have hSR : IsStronglyRegular X := isStronglyRegular_of_isProjective hOrd.1
    have hW : IsWeaklyRegular X :=
      (isProregular_and_isWeaklyRegular_of_isRegular (isRegular_of_isStronglyRegular hSR)).2
    have hEx : HasExchange X := (isRanked_and_hasExchange_of_isProjective hOrd.1).2
    have h3rk : IsKRanked X 3 :=
      (isKRanked_iff_hasKExchange 3).mpr (hasKExchange_of_hasExchange hEx 3)
    have hPar0 : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hOrd.1
    have hbal :=
      (isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel
        hW h3rk hOrd.2 hPar0).2 (m + 2) (by omega)
        Set.univ isFlat_univ hrank
    rw [Cardinal.mk_univ, cardSubOne_nat, Nat.add_sub_cancel, zero_add] at hbal
    have hnat : 1 + l * ∑ k ∈ Finset.range (m + 1), l ^ k = ∑ k ∈ Finset.range (m + 2), l ^ k := by
      rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ', pow_zero, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => (pow_succ' l k).symm
    have hcast :
        (1 : Cardinal.{u}) + (l : Cardinal.{u}) *
            ∑ k ∈ Finset.range (m + 1), (l : Cardinal.{u}) ^ k =
          ((∑ k ∈ Finset.range (m + 2), l ^ k : ℕ) : Cardinal.{u}) := by
      rw [← hnat]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
    simpa only [Nat.add_sub_cancel] using hbal.trans hcast

/-! ### Maximal `κ`-long flats (Definition 3.4.5 – Theorem 3.4.11) -/

/-- Definition 3.4.5 (1): A flat `B` in `X` is `κ`-long if `#(line x y) ≥ κ`
    for all distinct `x, y ∈ B`. -/
def IsLongFlat (B : Set X) (κ : Cardinal.{u}) : Prop :=
  IsFlat B ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → κ ≤ #(line x y)

/-- Definition 3.4.5 (2): `B` is a maximal `κ`-long flat in `X`. -/
def IsMaximalLongFlat (B : Set X) (κ : Cardinal.{u}) : Prop :=
  IsLongFlat B κ ∧ ∀ A : Set X, IsLongFlat A κ → B ⊆ A → A = B

/-- Remark 3.4.6 (1): Every flat of cardinality `≤ 1` is `κ`-long for every `κ`. -/
lemma isLongFlat_of_subsingleton {F : Set X} (hF : IsFlat F) (hsub : F.Subsingleton)
    (κ : Cardinal.{u}) : IsLongFlat F κ :=
  ⟨hF, fun _ hx _ hy hxy => (hxy (hsub hx hy)).elim⟩

/-- Remark 3.4.6 (2): Every `κ`-long flat is contained in a maximal `κ`-long flat
    (by the Kuratowski–Zorn Lemma). -/
theorem exists_maximalLongFlat_superset {B : Set X} {κ : Cardinal.{u}}
    (hB : IsLongFlat B κ) :
    ∃ M : Set X, B ⊆ M ∧ IsMaximalLongFlat M κ := by
  let 𝒮 : Set (Set X) := {A : Set X | IsLongFlat A κ ∧ B ⊆ A}
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc_chain ⟨A₀, hA₀⟩
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, Subset.trans (hcS hA₀).2 (Set.subset_sUnion_of_mem hA₀)⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx y hy z hz
      rcases hx with ⟨A₁, hA₁, hx₁⟩
      rcases hy with ⟨A₂, hA₂, hy₂⟩
      rcases hc_chain.total hA₁ hA₂ with h12 | h21
      · exact ⟨A₂, hA₂, (hcS hA₂).1.1 x (h12 hx₁) y hy₂ hz⟩
      · exact ⟨A₁, hA₁, (hcS hA₁).1.1 x hx₁ y (h21 hy₂) hz⟩
    · intro x hx y hy hxy
      rcases hx with ⟨A₁, hA₁, hx₁⟩
      rcases hy with ⟨A₂, hA₂, hy₂⟩
      rcases hc_chain.total hA₁ hA₂ with h12 | h21
      · exact (hcS hA₂).1.2 x (h12 hx₁) y hy₂ hxy
      · exact (hcS hA₁).1.2 x hx₁ y (h21 hy₂) hxy
  rcases zorn_subset_nonempty 𝒮 hchain B ⟨hB, Subset.rfl⟩ with ⟨M, hBM, hMmax⟩
  exact ⟨M, hBM, hMmax.prop.1, fun A hA hMA =>
    (hMmax.eq_of_le ⟨hA, Subset.trans hBM hMA⟩ hMA).symm⟩

/-- Remark 3.4.6 (3): Every point of `X` belongs to some maximal `κ`-long flat. -/
theorem exists_maximalLongFlat_mem (x : X) (κ : Cardinal.{u}) :
    ∃ M : Set X, x ∈ M ∧ IsMaximalLongFlat M κ := by
  have hsing : IsLongFlat ({x} : Set X) κ :=
    isLongFlat_of_subsingleton (isFlat_singleton x) Set.subsingleton_singleton κ
  rcases exists_maximalLongFlat_superset hsing with ⟨M, hsub, hM⟩
  exact ⟨M, hsub rfl, hM⟩

/-- Lemma 3.4.7 (with Claims 3.4.8–3.4.10): If `M` is a maximal `3`-long flat in a
    projective liner `X`, then `line o x = {o, x}` for all `o ∈ M` and `x ∉ M`. -/
theorem line_eq_pair_of_isMaximalLongFlat_three (hProj : IsProjective X)
    {M : Set X} (hM : IsMaximalLongFlat M 3) {o x : X} (ho : o ∈ M) (hx : x ∉ M) :
    line o x = {o, x} := by
  by_contra hne
  have hox : o ≠ x := fun h => hx (h ▸ ho)
  rcases exists_third_point_of_line_ne_pair hne with ⟨x', hx'ox, hx'o, hx'x⟩
  have hy_ex : ∃ y ∈ M, y ≠ o := by
    by_contra h; push Not at h
    have hMo : M = {o} := Set.ext fun z => ⟨fun hz => h z hz, fun hz => hz ▸ ho⟩
    have hL3 : IsLongFlat (line o x) 3 := by
      refine ⟨isFlat_of_isLine ⟨o, x, hox, rfl⟩, fun u hu v hv huv => ?_⟩
      rw [line_eq_of_mem hu hv huv]
      have hsub : ({o, x, x'} : Set X) ⊆ line o x := fun z hz => by
        rcases hz with rfl | rfl | rfl
        · exact refl_left z x
        · exact refl_right o z
        · exact hx'ox
      exact mk_triple_eq_three hox hx'o.symm hx'x.symm ▸ Cardinal.mk_le_mk_of_subset hsub
    have heq := hM.2 (line o x) hL3 (hMo ▸ singleton_subset_iff.mpr (refl_left o x))
    exact hx (heq ▸ refl_right o x)
  rcases hy_ex with ⟨y, hyM, hyo⟩
  have hM_proj : IsProjective M := hProj.subliner hM.1.1
  have hM_long : IsLong M 3 := by
    rintro _ ⟨a, b, hab, rfl⟩
    rw [mk_line_subliner_of_isFlat hM.1.1 a b]
    exact hM.1.2 a.1 a.2 b.1 b.2 (fun h => hab (Subtype.ext h))
  rcases isKBalanced_two_of_isLong_three_and_isProjective hM_long hM_proj with ⟨μ, hM2⟩
  have hM_line_card : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → #(line a b) = μ := fun a ha b hb hab => by
    rw [← mk_line_subliner_of_isFlat hM.1.1 ⟨a, ha⟩ ⟨b, hb⟩]
    exact (isKBalancedWith_two_iff μ).mp hM2 _
      ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), rfl⟩
  have hμ_ge3 : (3 : Cardinal.{u}) ≤ μ :=
    hM_line_card o ho y hyM hyo.symm ▸ hM.1.2 o ho y hyM hyo.symm
  have hproj_card_eq : ∀ {L₁ L₂ : Set X}, IsLine L₁ → IsLine L₂ → (L₁ ∩ L₂).Nonempty →
      ∀ {p q w : X}, p ∈ L₁ → q ∈ L₂ → w ∈ line p q → w ∉ L₁ → w ∉ L₂ → #L₁ = #L₂ :=
    fun {L₁ L₂} h₁ h₂ hinter {p q w} hp hq hw hw₁ hw₂ =>
      (mk_line_of_inter_of_isProaffine_or_isProjective h₁ h₂ hinter fun heq =>
        (heq ▸ isFlat_flatHull _ p (subset_flatHull _ (Or.inl hp))
          q (subset_flatHull _ (Or.inr hq)) hw).elim hw₁ hw₂).2 hProj
  have hClaim348 : #(line o x) = μ := by
    rcases exists_third_point_of_three_le_mk (hM.1.2 o ho y hyM hyo.symm) with
      ⟨y', hy'oy, hy'o, hy'y⟩
    have hy'M : y' ∈ M := hM.1.1 o ho y hyM hy'oy
    have hx'M : x' ∉ M := fun hx'M =>
      hx (hM.1.1 o ho x' hx'M (mem_line_right_of_mem hx'ox hx'o.symm))
    rcases hProj y x o x' (line_comm o x ▸ hx'ox) y'
      ⟨line_comm o y ▸ hy'oy, fun h => hx'M (h ▸ hy'M)⟩ with ⟨z, hzy'x', hzyx⟩
    have hzx : z ≠ x := by
      rintro rfl
      have hy'ox : y' ∈ line o z := by
        rw [← line_eq_of_mem (refl_right o z) hx'ox hx'x.symm,
          line_eq_of_mem hzy'x' (refl_right y' x') hx'x.symm]
        exact refl_left y' x'
      exact hx (hM.1.1 o ho y' hy'M (mem_line_right_of_mem hy'ox hy'o.symm))
    have hzy : z ≠ y := by
      rintro rfl
      have hx'oy : x' ∈ line o z := by
        rw [← line_eq_of_mem hy'oy (refl_right o z) hy'y,
          line_eq_of_mem (refl_left y' x') hzy'x' hy'y]
        exact refl_right y' x'
      exact hx'M (hM.1.1 o ho z hyM hx'oy)
    have hz_not_ox : z ∉ line o x := fun hzox => by
      have hyox : y ∈ line o x := by
        rw [← line_eq_of_mem (refl_right o x) hzox hzx.symm,
          line_eq_of_mem (refl_right y x) hzyx hzx.symm]
        exact refl_left y x
      exact hx (hM.1.1 o ho y hyM (mem_line_right_of_mem hyox hyo.symm))
    have hz_not_oy : z ∉ line o y := fun hzoy => by
      have hxoy : x ∈ line o y := by
        rw [← line_eq_of_mem (refl_right o y) hzoy hzy.symm,
          line_eq_of_mem (refl_left y x) hzyx hzy.symm]
        exact refl_right y x
      exact hx (hM.1.1 o ho y hyM hxoy)
    exact (hproj_card_eq ⟨o, x, hox, rfl⟩ ⟨o, y, hyo.symm, rfl⟩
      ⟨o, refl_left o x, refl_left o y⟩ (refl_right o x) (refl_right o y)
      (line_comm y x ▸ hzyx) hz_not_ox hz_not_oy).trans (hM_line_card o ho y hyM hyo.symm)
  have hClaim349 : ∀ a ∈ M, #(line a x) = μ := by
    intro a haM
    by_cases hao : a = o
    · subst hao; exact hClaim348
    · rcases exists_third_point_of_three_le_mk (hM.1.2 o ho a haM (Ne.symm hao)) with
        ⟨c, hcoa, hco, hca⟩
      have hcM : c ∈ M := hM.1.1 o ho a haM hcoa
      exact (hproj_card_eq ⟨a, x, fun h => hx (h ▸ haM), rfl⟩ ⟨o, x, hox, rfl⟩
        ⟨x, refl_right a x, refl_right o x⟩ (refl_left a x) (refl_left o x) (line_comm o a ▸ hcoa)
        (fun hcax => hx (hM.1.1 a haM c hcM (mem_line_right_of_mem hcax hca.symm)))
        (fun hcox => hx (hM.1.1 o ho c hcM (mem_line_right_of_mem hcox hco.symm)))).trans hClaim348
  have hClaim3410 : IsLongFlat (flatHull (insert x M)) 3 := by
    refine ⟨isFlat_flatHull _, fun u hu v hv huv => ?_⟩
    suffices hcard : #(line u v) = μ by rwa [hcard]
    have hSR : flatHull (insert x M) = lineUnion M {x} :=
      isStronglyRegular_of_isProjective hProj M hM.1.1 ⟨o, ho⟩ x hx
    rw [hSR] at hu hv
    rcases mem_lineUnion.mp hu with ⟨a, haM, _, hx₁, huax⟩
    rw [mem_singleton_iff.mp hx₁] at huax
    rcases mem_lineUnion.mp hv with ⟨b, hbM, _, hx₂, hvbx⟩
    rw [mem_singleton_iff.mp hx₂] at hvbx
    by_cases hv_ax : v ∈ line a x
    · rw [line_eq_of_mem huax hv_ax huv]; exact hClaim349 a haM
    by_cases hu_bx : u ∈ line b x
    · rw [line_eq_of_mem hu_bx hvbx huv]; exact hClaim349 b hbM
    have hab : a ≠ b := fun h => hv_ax (h ▸ hvbx)
    have hux : u ≠ x := fun h => hu_bx (h ▸ refl_right b x)
    have hvx : v ≠ x := fun h => hv_ax (h ▸ refl_right a x)
    by_cases hua : u = a
    · subst hua
      by_cases hvb : v = b
      · subst hvb; exact hM_line_card u haM v hbM hab
      · exact (hproj_card_eq ⟨u, v, huv, rfl⟩ ⟨u, b, hab, rfl⟩
          ⟨u, refl_left u v, refl_left u b⟩ (refl_right u v) (refl_right u b)
          (line_comm b v ▸ mem_line_right_of_mem hvbx (Ne.symm hvb))
          (fun hxuv => hv_ax (mem_line_right_of_mem hxuv hux))
          (fun hxub => hx (hM.1.1 u haM b hbM hxub))).trans (hM_line_card u haM b hbM hab)
    · by_cases hvb : v = b
      · subst hvb
        exact (hproj_card_eq ⟨u, v, huv, rfl⟩ ⟨a, v, hab, rfl⟩
          ⟨v, refl_right u v, refl_right a v⟩ (refl_left u v) (refl_left a v)
          (line_comm a u ▸ mem_line_right_of_mem huax (Ne.symm hua))
          (fun hxuv => hu_bx (mem_line_left_of_mem hxuv hvx))
          (fun hxav => hx (hM.1.1 a haM v hbM hxav))).trans (hM_line_card a haM v hbM hab)
      · rcases hProj b a x u huax v ⟨hvbx, huv.symm⟩ with ⟨w, hwvu, hwba⟩
        exact (hproj_card_eq ⟨u, v, huv, rfl⟩ ⟨a, b, hab, rfl⟩
          ⟨w, line_comm v u ▸ hwvu, line_comm b a ▸ hwba⟩
          (refl_left u v) (refl_left a b)
          (line_comm a u ▸ mem_line_right_of_mem huax (Ne.symm hua))
          (fun hxuv => hv_ax (by
            rw [← line_eq_of_mem huax (refl_right a x) hux,
              line_eq_of_mem (refl_left u v) hxuv hux]
            exact refl_right u v))
          (fun hxab => hx (hM.1.1 a haM b hbM hxab))).trans (hM_line_card a haM b hbM hab)
  exact hx (hM.2 (flatHull (insert x M)) hClaim3410
    (Subset.trans (subset_insert x M) (subset_flatHull _)) ▸ subset_flatHull _ (Or.inl rfl))

/-- Theorem 3.4.11: In a projective liner `X`, the family of maximal `3`-long flats is
    pairwise disjoint, and `L x y z` holds iff `y = x ∨ y = z` or `x, y, z` lie in a
    common maximal `3`-long flat `M` with `L x y z`. -/
theorem maximalLongFlat_three_disjoint_and_L_eq (hProj : IsProjective X) :
    (∀ M M' : Set X, IsMaximalLongFlat M 3 → IsMaximalLongFlat M' 3 → M ≠ M' → Disjoint M M') ∧
    (∀ x y z : X, L x y z ↔
      y = x ∨ y = z ∨
        ∃ M : Set X, IsMaximalLongFlat M 3 ∧ L x y z ∧ x ∈ M ∧ y ∈ M ∧ z ∈ M) := by
  constructor
  · intro M M' hM hM' hne
    rw [Set.disjoint_left]
    intro o hoM hoM'
    rcases Set.sdiff_nonempty.mpr (fun h => hne (hM.2 M' hM'.1 h).symm) with ⟨x, hxM, hxM'⟩
    have hox : o ≠ x := fun h => hxM' (h ▸ hoM')
    have hge3 : (3 : Cardinal.{u}) ≤ #(line o x) := hM.1.2 o hoM x hxM hox
    have hpair : line o x = {o, x} :=
      line_eq_pair_of_isMaximalLongFlat_three hProj hM' hoM' hxM'
    rw [hpair] at hge3
    exact not_lt_of_ge (le_trans hge3 (mk_pair_le_two o x)) (by norm_num)
  · intro x y z
    constructor
    · intro hL
      by_cases hyx : y = x
      · exact Or.inl hyx
      by_cases hyz : y = z
      · exact Or.inr (Or.inl hyz)
      have hxz : x ≠ z := by
        rintro rfl
        exact hyx (identity hL).symm
      have hge3 : (3 : Cardinal.{u}) ≤ #(line x z) := by
        have hsub : ({x, y, z} : Set X) ⊆ line x z := by
          intro w hw
          rcases hw with rfl | rfl | rfl
          · exact refl_left w z
          · exact hL
          · exact refl_right x w
        exact mk_triple_eq_three (Ne.symm hyx) hxz hyz ▸ Cardinal.mk_le_mk_of_subset hsub
      have hL3 : IsLongFlat (line x z) 3 := by
        refine ⟨isFlat_of_isLine ⟨x, z, hxz, rfl⟩, fun u hu v hv huv => ?_⟩
        rwa [line_eq_of_mem hu hv huv]
      rcases exists_maximalLongFlat_superset hL3 with ⟨M, hsub, hM⟩
      exact Or.inr (Or.inr ⟨M, hM, hL, hsub (refl_left x z), hsub hL, hsub (refl_right x z)⟩)
    · rintro (rfl | rfl | ⟨_, _, hL, _, _, _⟩)
      · exact refl_left y z
      · exact refl_right x y
      · exact hL

/-! ### Near-pencils & flat intersections (Definition 3.4.12 – Theorem 3.4.17) -/

/-- Definition 3.4.12: A liner `X` is a near-pencil if it contains a line `L` such that
    `Set.univ \ L` is a singleton. -/
def IsNearPencil (X : Type u) [Liner X] : Prop :=
  ∃ L : Set X, IsLine L ∧ ∃ x : X, (Set.univ : Set X) \ L = {x}

/-- Theorem 3.4.13: A liner `X` is a near-pencil iff `X` is a projective plane
    (i.e. projective of rank `3`) which is not `3`-long. -/
theorem isNearPencil_iff_isProjective_and_isPlaneLiner_and_not_isLong_three :
    IsNearPencil X ↔ IsProjective X ∧ IsPlaneLiner X ∧ ¬ IsLong X 3 := by
  constructor
  · rintro ⟨L, hL, x, hdiff⟩
    have hnotL : ∀ {z : X}, z ∉ L → z = x := fun {z} hz =>
      mem_singleton_iff.mp (hdiff ▸ ⟨mem_univ z, hz⟩)
    have hxL : x ∉ L := (hdiff ▸ rfl : x ∈ (Set.univ : Set X) \ L).2
    have hUniv : (Set.univ : Set X) = insert x L :=
      Set.ext fun z =>
        ⟨fun _ => (Classical.em (z ∈ L)).elim Or.inr (Or.inl ∘ hnotL), fun _ => mem_univ z⟩
    have hPlane : IsPlaneLiner X := by
      have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hxL
      have hflat : flatHull (insert x L) = Set.univ :=
        Subset.antisymm (subset_univ _) (hUniv ▸ subset_flatHull _)
      rw [IsPlaneLiner, ← hflat]; exact hP.2
    have hProj : IsProjective X :=
      ((projective_tfae (X := X)).out 3 4).mp fun L₁ L₂ hL₁ hL₂ hdisj => by
        have hmem_L : ∀ {Λ : Set X}, IsLine Λ → (Λ ∩ L).Nonempty := fun hΛ => by
          rcases hΛ.exists_two_ne with ⟨u, hu, v, hv, huv⟩
          by_cases huL : u ∈ L
          · exact ⟨u, hu, huL⟩
          · by_cases hvL : v ∈ L
            · exact ⟨v, hv, hvL⟩
            · exact (huv ((hnotL huL).trans (hnotL hvL).symm)).elim
        have hx_of_ne : ∀ {Λ : Set X}, IsLine Λ → Λ ≠ L → x ∈ Λ := fun hΛ hne =>
          let ⟨z, hzΛ, hzL⟩ := hΛ.exists_mem_not_mem_of_ne hL hne; hnotL hzL ▸ hzΛ
        by_cases h1 : L₁ = L
        · subst h1
          rcases hmem_L hL₂ with ⟨z, hz2, hz1⟩
          exact (Set.disjoint_left.mp hdisj hz1 hz2).elim
        · by_cases h2 : L₂ = L
          · subst h2
            rcases hmem_L hL₁ with ⟨z, hz1, hz2⟩
            exact (Set.disjoint_left.mp hdisj hz1 hz2).elim
          · exact (Set.disjoint_left.mp hdisj (hx_of_ne hL₁ h1) (hx_of_ne hL₂ h2)).elim
    have hNotLong : ¬ IsLong X 3 := fun h3 => by
      rcases hL.exists_two_ne with ⟨y, hyL, _⟩
      have hxy : x ≠ y := fun h => hxL (h ▸ hyL)
      have hpair : line x y = {x, y} := Subset.antisymm (fun z hz => by
        by_cases hzL : z ∈ L
        · by_cases hzy : z = y
          · exact Or.inr hzy
          · exact (hxL (isFlat_of_isLine hL y hyL z hzL
              (mem_line_left_of_mem hz (Ne.symm hzy)))).elim
        · exact Or.inl (hnotL hzL)) (pair_subset_line x y)
      exact not_lt_of_ge (le_trans (hpair ▸ h3 (line x y) ⟨x, y, hxy, rfl⟩) (mk_pair_le_two x y))
        (by norm_num)
    exact ⟨hProj, hPlane, hNotLong⟩
  · rintro ⟨hProj, hPlane, hNotLong⟩
    have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
    by_cases hex : ∃ M : Set X, IsMaximalLongFlat M 3 ∧ ¬ M.Subsingleton
    · rcases hex with ⟨M, hM, hM_not_ss⟩
      rcases Set.not_subsingleton_iff.mp hM_not_ss with ⟨a, haM, b, hbM, hab⟩
      set L : Set X := line a b
      have hL : IsLine L := ⟨a, b, hab, rfl⟩
      have hLM : L ⊆ M := hM.1.1 a haM b hbM
      have hMne : M ≠ Set.univ := fun hMuniv => hNotLong <| by
        rintro _ ⟨u, v, huv, rfl⟩
        exact hM.1.2 u (hMuniv ▸ mem_univ u) v (hMuniv ▸ mem_univ v) huv
      rcases not_forall.mp (mt Set.eq_univ_iff_forall.mpr hMne) with ⟨x, hxM⟩
      have hLrank : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
      have hMrank_lt3 : rank M < 3 := lt_of_le_of_ne (hPlane ▸ rank_mono (subset_univ M)) fun h3 =>
        hMne (hRk M Set.univ hM.1.1 isFlat_univ (subset_univ M) (h3.trans hPlane.symm)
          (by rw [h3]; exact Cardinal.natCast_lt_aleph0))
      have hMrank : rank M = 2 := by
        simpa using cardinal_eq_nat_of_le_of_lt (n := 2)
          (by norm_num; exact hLrank ▸ rank_mono hLM) (by norm_num; exact hMrank_lt3)
      have hL_eq_M : L = M :=
        hRk L M (isFlat_of_isLine hL) hM.1.1 hLM (hLrank.trans hMrank.symm)
          (by rw [hLrank]; exact Cardinal.natCast_lt_aleph0)
      have hflat_ins : IsFlat (insert x M) :=
        isFlat_insert_of_line_eq_pair hM.1.1 fun _ ha =>
          line_eq_pair_of_isMaximalLongFlat_three hProj hM ha hxM
      have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL (hL_eq_M.symm ▸ hxM)
      have hP_eq : flatHull (insert x L) = insert x M := by
        rw [hL_eq_M]; exact flatHull_eq_self hflat_ins
      have hins_univ : insert x M = Set.univ :=
        hRk (insert x M) Set.univ hflat_ins isFlat_univ (subset_univ _)
          (by rw [← hP_eq, hP.2, hPlane])
          (by rw [← hP_eq, hP.2]; exact Cardinal.natCast_lt_aleph0)
      refine ⟨L, hL, x, ?_⟩
      ext z; simp only [mem_sdiff, mem_univ, true_and, mem_singleton_iff, hL_eq_M]
      exact ⟨fun hzM => (hins_univ ▸ mem_univ z : z ∈ insert x M).elim id (fun h => (hzM h).elim),
        fun h => h ▸ hxM⟩
    · push Not at hex
      have hline_pair : ∀ u v : X, line u v = {u, v} := fun u v =>
        Subset.antisymm (fun z hz => by
          rcases (maximalLongFlat_three_disjoint_and_L_eq hProj).2 u z v |>.mp hz with
            rfl | rfl | ⟨M, hM, _, huM, _, hvM⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rw [hex M hM huM hvM, line_self] at hz; exact Or.inr (mem_singleton_iff.mp hz))
          (pair_subset_line u v)
      rcases exists_set_mk_eq_rank (Set.univ : Set X) with ⟨B, hBspan, hBmk⟩
      have hBuniv : B = Set.univ :=
        Subset.antisymm (subset_univ B)
          (flatHull_eq_self (isFlat_of_forall_line_eq_pair hline_pair B) ▸ hBspan)
      have hcard3 : #(Set.univ : Set X) = 3 := by rw [← hBuniv, hBmk, hPlane]
      rcases exists_pair_ne_of_two_le_mk (hcard3.symm ▸ (by norm_num : (2 : Cardinal.{u}) ≤ 3)) with
        ⟨a, _, b, _, hab⟩
      rcases exists_third_ne_of_two_lt_mk (hcard3.symm ▸ (by norm_num : (2 : Cardinal.{u}) < 3))
        a b with ⟨c, _, hca, hcb⟩
      refine ⟨line a b, ⟨a, b, hab, rfl⟩, c, ?_⟩
      rw [hline_pair a b]
      ext w
      simp only [mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨fun ⟨hwa, hwb⟩ => by_contra fun hwc =>
        not_lt_of_ge (hcard3 ▸
          mk_quad_eq_four hab hca.symm (Ne.symm hwa) hcb.symm (Ne.symm hwb) (Ne.symm hwc) ▸
          Cardinal.mk_le_mk_of_subset (subset_univ _)) (by norm_num),
        fun h => h ▸ ⟨hca, hcb⟩⟩

/-- Proposition 3.4.14: Let `A, B` be two flats in a projective liner `X`.
    If `relRank B A < rank A`, then `(A ∩ B).Nonempty`. -/
theorem inter_nonempty_of_relRank_lt_rank (hProj : IsProjective X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hlt : relRank B A < rank A) :
    (A ∩ B).Nonempty := by
  classical
  have hSR : IsStronglyRegular X := isStronglyRegular_of_isProjective hProj
  have hEx : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProj).2
  rcases exists_subsets_mk_eq_rank_and_relRank (hasKExchange_of_hasExchange hEx _)
    (le_refl (rank (B ∪ A))) with ⟨B', C, hB'B, hCA, _, hAsub, _, hCmk⟩
  have hCsubA : C ⊆ A := Subset.trans hCA sdiff_subset
  have hA_in_BC : A ⊆ flatHull (B ∪ C) :=
    Subset.trans hAsub (flatHull_mono (union_subset_union_left C hB'B))
  have hnot_sub_C : ¬ A ⊆ flatHull C := fun hsub =>
    not_le_of_gt hlt (hCmk ▸ rank_le_mk_of_subset_flatHull hsub)
  rw [Set.not_subset] at hnot_sub_C
  rcases hnot_sub_C with ⟨a₀, ha₀A, ha₀C⟩
  have hex_fin : ∃ n : ℕ, ∃ F : Finset X, (F : Set X) ⊆ B ∪ C ∧ F.card = n ∧
      ¬ (A ∩ flatHull (F : Set X) ⊆ flatHull C) := by
    rcases mem_flatHull_iff_exists_finset.mp (hA_in_BC ha₀A) with ⟨F, hFsub, ha₀F⟩
    exact ⟨F.card, F, hFsub, rfl, fun hsub => ha₀C (hsub ⟨ha₀A, ha₀F⟩)⟩
  let n := Nat.find hex_fin
  rcases Nat.find_spec hex_fin with ⟨F, hFsub, hFcard, hFnot⟩
  have hF_disj_C : ∀ c ∈ F, c ∉ C := by
    intro c hcF hcC
    have hmin : A ∩ flatHull ((F.erase c : Finset X) : Set X) ⊆ flatHull C := by
      by_contra hnot
      have hlt_n : (F.erase c).card < Nat.find hex_fin :=
        hFcard ▸ Finset.card_erase_lt_of_mem hcF
      exact Nat.find_min hex_fin hlt_n ⟨F.erase c,
        Subset.trans (by rw [Finset.coe_erase]; exact sdiff_subset) hFsub, rfl, hnot⟩
    rw [Set.not_subset] at hFnot
    rcases hFnot with ⟨a, ⟨haA, haF⟩, haC⟩
    have hc_not_hull : c ∉ flatHull ((F.erase c : Finset X) : Set X) := by
      intro hc_in
      have hF_eq : flatHull (F : Set X) = flatHull ((F.erase c : Finset X) : Set X) := by
        apply Subset.antisymm
        · refine flatHull_minimal (isFlat_flatHull _) (fun z hz => ?_)
          by_cases hzc : z = c
          · exact hzc ▸ hc_in
          · exact subset_flatHull _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzc, hz⟩))
        · exact flatHull_mono (by rw [Finset.coe_erase]; exact sdiff_subset)
      exact haC (hmin ⟨haA, hF_eq ▸ haF⟩)
    have hne_hull : (flatHull ((F.erase c : Finset X) : Set X)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hF_sing : (F : Set X) = {c} := by
        ext z
        simp only [Finset.mem_coe, mem_singleton_iff]
        constructor
        · intro hzF
          by_contra hzc
          have : z ∈ flatHull ((F.erase c : Finset X) : Set X) :=
            subset_flatHull _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzc, hzF⟩))
          rw [hempty] at this
          exact this
        · rintro rfl; exact hcF
      rw [hF_sing, flatHull_singleton, mem_singleton_iff] at haF
      exact haC (haF ▸ subset_flatHull C hcC)
    have hF_ins : flatHull (F : Set X) =
        flatHull (insert c (flatHull ((F.erase c : Finset X) : Set X))) := by
      rw [flatHull_insert_flatHull, Finset.coe_erase, Set.insert_sdiff_self_of_mem hcF]
    rw [hF_ins, hSR _ (isFlat_flatHull _) hne_hull c hc_not_hull] at haF
    rcases mem_lineUnion.mp haF with ⟨x, hx_hull, y, hy, haxy⟩
    rw [mem_singleton_iff.mp hy] at haxy
    have hac : a ≠ c := fun h => haC (h ▸ subset_flatHull C hcC)
    have hx_ac : x ∈ line a c := mem_line_left_of_mem' haxy hac
    have hxA : x ∈ A := hA a haA c (hCsubA hcC) hx_ac
    have hxC : x ∈ flatHull C := hmin ⟨hxA, hx_hull⟩
    exact haC (isFlat_flatHull C x hxC c (subset_flatHull C hcC) haxy)
  have hFsubB : (F : Set X) ⊆ B := by
    intro z hzF
    rcases hFsub hzF with hzB | hzC
    · exact hzB
    · exact (hF_disj_C z hzF hzC).elim
  rw [Set.not_subset] at hFnot
  rcases hFnot with ⟨a, ⟨haA, haF⟩, _⟩
  exact ⟨a, haA, flatHull_minimal hB hFsubB haF⟩

/-- Corollary 3.4.15: If `A, B` are two disjoint flats in a projective liner `X`,
    then `relRank B A = rank A`. -/
theorem relRank_eq_rank_of_disjoint (hProj : IsProjective X)
    {A B : Set X} (hA : IsFlat A) (hB : IsFlat B) (hdisj : Disjoint A B) :
    relRank B A = rank A := by
  apply le_antisymm
  · rw [← relRank_empty_eq_rank A]
    exact relRank_mono Subset.rfl (empty_subset B)
  · by_contra hlt
    push Not at hlt
    rcases inter_nonempty_of_relRank_lt_rank hProj hA hB hlt with ⟨x, hxA, hxB⟩
    exact Set.disjoint_left.mp hdisj hxA hxB

/-- Corollary 3.4.16: Every line `L` in a projective liner `X` has nonempty intersection
    with every hyperplane `H` in `X`. -/
theorem line_inter_hyperplane_nonempty (hProj : IsProjective X)
    {L H : Set X} (hL : IsLine L) (hH : IsHyperplane H (Set.univ : Set X)) :
    (L ∩ H).Nonempty := by
  have ⟨hL_flat, hL_rank⟩ := (isLine_iff_isFlat_and_rank_eq_two L).mp hL
  have hlt : relRank H L < rank L := by
    calc relRank H L ≤ relRank H (Set.univ : Set X) :=
          relRank_mono (subset_univ L) Subset.rfl
      _ = 1 := relRank_eq_one_of_isHyperplane hH
      _ < 2 := by norm_num
      _ = rank L := hL_rank.symm
  exact inter_nonempty_of_relRank_lt_rank hProj hL_flat hH.1 hlt

/-- Theorem 3.4.17: A ternary relation `R` on a type `Y` is the line relation of a
    projective liner iff it satisfies Identity `(I)`, Reflexivity `(R)`, Exchange `(E)`,
    and Veblen's Axiom `(V)`. -/
theorem exists_projective_liner_iff {Y : Type u} (R : Y → Y → Y → Prop) :
    (∃ inst : Liner Y, inst.L = R ∧ @IsProjective Y inst) ↔
      (∀ {x y : Y}, R x y x → x = y) ∧
      (∀ x y : Y, R x x y ∧ R x y y) ∧
      (∀ {a b x y : Y}, R a x b → R a y b → x ≠ y → R x a y ∧ R x b y) ∧
      (∀ o x y p u : Y, R x p y → R y u o → p ≠ u → ∃ v : Y, R o v x ∧ R u v p) := by
  constructor
  · rintro ⟨inst, rfl, hProj⟩
    refine ⟨inst.identity, inst.refl, inst.exchange, fun o x y p u hxpy hyuo hpu => ?_⟩
    have houy : u ∈ @line Y inst o y := (@symm_iff Y inst y u o).mp hyuo
    rcases hProj o x y p hxpy u ⟨houy, Ne.symm hpu⟩ with ⟨v, huvp, hvox⟩
    exact ⟨v, hvox, huvp⟩
  · rintro ⟨hI, hR, hE, hV⟩
    let inst : Liner Y :=
      { L := R
        identity := hI
        refl := hR
        exchange := hE }
    refine ⟨inst, rfl, fun o x y p hpxy u ⟨houy, hup⟩ => ?_⟩
    have hyuo : R y u o := (@symm_iff Y inst o u y).mp houy
    rcases hV o x y p u hpxy hyuo (Ne.symm hup) with ⟨v, hvox, huvp⟩
    exact ⟨v, huvp, hvox⟩

/-! ## 3.5. Projective subplanes in projective liners -/

/-- Theorem 3.5.1 (Bruck, 1955): Let `X` be a projective liner of finite order `n` and
    `P ⊆ X` be a projective subliner of order `p < n` with `rank P ≥ 3`.
    Then either `n = p ^ 2` or `n ≥ p ^ 2 + p`. -/
theorem bruck_subplane_order {n p : ℕ}
    (hX : HasProjectiveOrder X n) {P : Set X}
    (hP : HasProjectiveOrder P p) (hlt : p < n)
    (hrankP : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set P)) :
    n = p ^ 2 ∨ p ^ 2 + p ≤ n := by
  rcases exists_plane_of_three_le_rank_univ hrankP with ⟨P', hP'⟩
  rcases exists_line_and_point_not_mem_of_isPlane hP' with ⟨L_P, hLP, hLP_sub, a, haP', haLP⟩
  have hp1 : 1 ≤ p := by
    have h2 : (2 : Cardinal.{u}) ≤ ((p + 1 : ℕ) : Cardinal.{u}) :=
      (isKBalancedWith_two_iff _).mp hP.2 L_P hLP ▸ hLP.two_le_mk
    have : 2 ≤ p + 1 := by exact_mod_cast h2
    omega
  have hP'_proj : IsProjective P' := hP.1.subliner hP'.1
  have hP'_bal2 : IsKBalancedWith P' 2 ((p + 1 : ℕ) : Cardinal.{u}) := hP.2.subliner_two hP'.1
  have hP'_ord : HasProjectiveOrder P' p := ⟨hP'_proj, hP'_bal2⟩
  have hP'_rank : rank (Set.univ : Set P') = ((3 : ℕ) : Cardinal.{u}) := by
    rw [rank_univ_subliner_of_isFlat hP'.1
      (hasKExchange_of_hasExchange (isRanked_and_hasExchange_of_isProjective hP.1).2 _),
      hP'.2, Nat.cast_ofNat]
  have hP'_card : #P' = ((1 + p + p ^ 2 : ℕ) : Cardinal.{u}) := by
    have h := (mk_eq_geom_sum_of_hasProjectiveOrder hP'_ord hP'_rank).1
    have hsum : ∑ k ∈ Finset.range 3, p ^ k = 1 + p + p ^ 2 := by
      simp [Finset.sum_range_succ, pow_zero, pow_one, add_assoc]
    rwa [hsum] at h
  rcases hLP with ⟨u₀, v₀, huv₀, hLP_eq⟩
  set Λ : Set X := line u₀.1 v₀.1
  have hΛ : IsLine Λ := ⟨u₀.1, v₀.1, fun h => huv₀ (Subtype.ext h), rfl⟩
  have hLP_iff : ∀ z : P, z ∈ L_P ↔ z.1 ∈ Λ := fun z => by
    rw [hLP_eq]; rfl
  have hLP_card : #L_P = ((p + 1 : ℕ) : Cardinal.{u}) := hP.2.mk_line ⟨u₀, v₀, huv₀, hLP_eq⟩
  have hP'_diff_card : #(P' \ L_P : Set P) = ((p ^ 2 : ℕ) : Cardinal.{u}) := by
    have hunion : #(P' \ L_P : Set P) + ((p + 1 : ℕ) : Cardinal.{u}) =
        ((p ^ 2 : ℕ) : Cardinal.{u}) + ((p + 1 : ℕ) : Cardinal.{u}) := by
      conv_lhs =>
        rw [← hLP_card, ← Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left,
          Set.sdiff_union_of_subset hLP_sub, hP'_card]
      exact_mod_cast (by ring : 1 + p + p ^ 2 = p ^ 2 + (p + 1))
    exact cardinal_add_right_cancel hunion (Or.inl Cardinal.natCast_lt_aleph0)
  have hΛ_card : #Λ = ((n + 1 : ℕ) : Cardinal.{u}) := hX.2.mk_line hΛ
  have hlam_ex : ∃ lam ∈ Λ, lam ∉ P := by
    by_contra h; push Not at h
    have hsub : Λ ⊆ Subtype.val '' L_P := fun z hz => ⟨⟨z, h z hz⟩, (hLP_iff _).mpr hz, rfl⟩
    have hle : #Λ ≤ #L_P := by
      rw [← Cardinal.mk_image_eq Subtype.val_injective]
      exact Cardinal.mk_le_mk_of_subset hsub
    rw [hΛ_card, hLP_card] at hle
    have : n + 1 ≤ p + 1 := by exact_mod_cast hle
    omega
  rcases hlam_ex with ⟨lam, hlamΛ, hlamP⟩
  have hsec_sing : ∀ x ∈ P' \ L_P, line lam x.1 ∩ (Subtype.val '' P') = {x.1} := by
    intro x ⟨hxP', hxLP⟩
    ext z
    simp only [mem_inter_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hz_lx, ⟨y, hyP', rfl⟩⟩
      by_contra hyx
      have hyxP : y ≠ x := fun h => hyx (congrArg Subtype.val h)
      have hinter : (L_P ∩ line x y).Nonempty :=
        hP.1.inter_nonempty_of_subset_plane hP' ⟨u₀, v₀, huv₀, hLP_eq⟩ ⟨x, y, hyxP.symm, rfl⟩
          hLP_sub (hP'.1 x hxP' y hyP')
      rcases hinter with ⟨q, hqLP, hqxy⟩
      have hqΛ : q.1 ∈ Λ := (hLP_iff q).mp hqLP
      have hq_lx : q.1 ∈ line lam x.1 := by
        have hline : line x.1 y.1 = line lam x.1 :=
          line_eq_of_mem (refl_right lam x.1) hz_lx (Ne.symm hyx)
        exact hline ▸ hqxy
      have hqlam : q.1 = lam := by
        by_contra hne
        have h1 : line lam q.1 = Λ := line_eq_of_mem hlamΛ hqΛ (Ne.symm hne)
        have h2 : line lam q.1 = line lam x.1 :=
          line_eq_of_mem (refl_left lam x.1) hq_lx (Ne.symm hne)
        exact hxLP ((hLP_iff x).mpr (h1 ▸ h2.symm ▸ refl_right lam x.1))
      exact hlamP (hqlam ▸ q.2)
    · rintro rfl
      exact ⟨refl_right lam x.1, x, hxP', rfl⟩
  have haΛ : a.1 ∉ Λ := fun h => haLP ((hLP_iff a).mpr h)
  set Q : Set X := flatHull (insert a.1 Λ)
  have hQ : IsPlane Q := isPlane_flatHull_insert hΛ haΛ
  have hΛQ : Λ ⊆ Q := Subset.trans (subset_insert a.1 Λ) (subset_flatHull _)
  have hP'_sub_Q : Subtype.val '' P' ⊆ Q := by
    have hRkP : IsRanked P := (isRanked_and_hasExchange_of_isProjective hP.1).1
    have hP'_eq : P' = flatHull (insert a L_P) :=
      plane_eq_flatHull_insert_of_isKRanked_three (hRkP.isKRanked 3)
        hP' ⟨u₀, v₀, huv₀, hLP_eq⟩ hLP_sub haP' haLP
    have hpre_flat : IsFlat (Subtype.val ⁻¹' Q : Set P) := by
      intro x hx y hy z hz
      exact hQ.1 x.1 hx y.1 hy hz
    have hsub_pre : P' ⊆ Subtype.val ⁻¹' Q := by
      rw [hP'_eq]
      refine flatHull_minimal hpre_flat ?_
      intro z hz
      rcases hz with rfl | hzLP
      · exact subset_flatHull _ (Or.inl rfl)
      · exact hΛQ ((hLP_iff z).mp hzLP)
    rintro _ ⟨z, hzP', rfl⟩
    exact hsub_pre hzP'
  have hPar0X : IsKParallel X 0 := isKParallel_zero_iff_isProjective.mpr hX.1
  have hQ_card : #Q = ((1 + (n + 1) * n : ℕ) : Cardinal.{u}) := by
    have h3 := isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel hX.2 hPar0X Q hQ.1 hQ.2
    rw [zero_add, cardSubOne_nat, Nat.add_sub_cancel] at h3
    exact_mod_cast h3
  have hlines_Q_card : #(linesInThrough Q lam) = ((n + 1 : ℕ) : Cardinal.{u}) := by
    have h1 := (mk_flat_eq_one_add_mul_linesInThrough hX.2 hQ.1 (hΛQ hlamΛ)).symm.trans hQ_card
    rw [cardSubOne_nat, Nat.add_sub_cancel] at h1
    have h1' : (1 : Cardinal.{u}) + #(linesInThrough Q lam) * (n : Cardinal.{u}) =
        1 + ((n + 1 : ℕ) : Cardinal.{u}) * (n : Cardinal.{u}) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul] using h1
    exact cardinal_one_add_mul_right_cancel (by exact_mod_cast (by omega : n ≠ 0))
      h1' (Or.inl Cardinal.natCast_lt_aleph0)
  let secLines : Set (Set X) := (fun x : P => line lam x.1) '' (P' \ L_P)
  have hsec_inj : Set.InjOn (fun x : P => line lam x.1) (P' \ L_P) := by
    intro x hx y hy heq
    dsimp only at heq
    have hy_in : y.1 ∈ line lam x.1 ∩ (Subtype.val '' P') :=
      ⟨heq ▸ refl_right lam y.1, y, hy.1, rfl⟩
    rw [hsec_sing x hx, mem_singleton_iff] at hy_in
    exact Subtype.ext hy_in.symm
  have hΛ_not_sec : Λ ∉ secLines := by
    rintro ⟨x, ⟨_, hxLP⟩, heq⟩
    exact hxLP ((hLP_iff x).mpr (heq ▸ refl_right lam x.1))
  have hL'_sub : insert Λ secLines ⊆ linesInThrough Q lam := by
    intro L hL
    rcases hL with rfl | ⟨x, ⟨hxP', _⟩, rfl⟩
    · exact ⟨hΛ, hlamΛ, hΛQ⟩
    · have hne : lam ≠ x.1 := fun h => hlamP (h ▸ x.2)
      exact ⟨⟨lam, x.1, hne, rfl⟩, refl_left lam x.1,
        hQ.1 lam (hΛQ hlamΛ) x.1 (hP'_sub_Q ⟨x, hxP', rfl⟩)⟩
  have hL'_card : #(insert Λ secLines : Set (Set X)) = ((1 + p ^ 2 : ℕ) : Cardinal.{u}) := by
    rw [Cardinal.mk_insert hΛ_not_sec,
      Cardinal.mk_congr
        (Equiv.Set.imageOfInjOn (fun x : P => line lam x.1) (P' \ L_P) hsec_inj).symm,
      hP'_diff_card, add_comm]
    push_cast; rfl
  have hp2_le_n : p ^ 2 ≤ n := by
    have hle : ((1 + p ^ 2 : ℕ) : Cardinal.{u}) ≤ ((n + 1 : ℕ) : Cardinal.{u}) := by
      rw [← hL'_card, ← hlines_Q_card]
      exact Cardinal.mk_le_mk_of_subset hL'_sub
    have : 1 + p ^ 2 ≤ n + 1 := by exact_mod_cast hle
    omega
  by_cases heq_p2 : n = p ^ 2
  · exact Or.inl heq_p2
  · right
    have hp2_lt_n : p ^ 2 < n := by omega
    have hΛ'_ex : ∃ Λ' ∈ linesInThrough Q lam, Λ' ∉ insert Λ secLines := by
      by_contra h; push Not at h
      have hle : #(linesInThrough Q lam) ≤ #(insert Λ secLines : Set (Set X)) :=
        Cardinal.mk_le_mk_of_subset h
      rw [hlines_Q_card, hL'_card] at hle
      have : n + 1 ≤ 1 + p ^ 2 := by exact_mod_cast hle
      omega
    rcases hΛ'_ex with ⟨Λ', ⟨hΛ', hlamΛ', hΛ'Q⟩, hΛ'_not⟩
    have hΛ'_disj : Disjoint Λ' (Subtype.val '' P') := by
      rw [Set.disjoint_left]
      rintro z hzΛ' ⟨x, hxP', rfl⟩
      apply hΛ'_not
      have hne : lam ≠ x.1 := fun h => hlamP (h ▸ x.2)
      by_cases hxLP : x ∈ L_P
      · exact Or.inl (hΛ'.eq_of_mem_two hΛ hlamΛ' hzΛ' hlamΛ ((hLP_iff x).mp hxLP) hne)
      · exact Or.inr ⟨x, ⟨hxP', hxLP⟩, hΛ'.line_eq hlamΛ' hzΛ' hne⟩
    have hP'_lt : ((p + 1 : ℕ) : Cardinal.{u}) < #P' := by
      rw [hP'_card]
      exact_mod_cast (by nlinarith : p + 1 < 1 + p + p ^ 2)
    have hP'_lines_card : #(allLines P') = ((1 + p + p ^ 2 : ℕ) : Cardinal.{u}) := by
      have ⟨h1, _, h3⟩ := balanced2_incidence_equations hP'_bal2 hP'_lt
      let a' : P' := ⟨a, haP'⟩
      have h1a := h1 a'
      have h3a := h3 a'
      rw [hP'_card, cardSubOne_nat, Nat.add_sub_cancel] at h1a
      have hr : #(linesInThrough (Set.univ : Set P') a') = ((p + 1 : ℕ) : Cardinal.{u}) := by
        refine cardinal_one_add_mul_left_cancel (by exact_mod_cast (by omega : p ≠ 0)) ?_
          (Or.inl Cardinal.natCast_lt_aleph0)
        rw [← h1a]
        exact_mod_cast (by ring : 1 + p + p ^ 2 = 1 + p * (p + 1))
      rw [hP'_card, hr, mul_comm ((p + 1 : ℕ) : Cardinal.{u})] at h3a
      exact cardinal_mul_right_cancel (by exact_mod_cast (by omega : p + 1 ≠ 0)) h3a
        (Or.inl Cardinal.natCast_lt_aleph0)
    have hex_inter : ∀ L : allLines P',
        ∃ z ∈ Λ', ∀ u ∈ L.1, ∀ v ∈ L.1, u ≠ v → z ∈ line u.1.1 v.1.1 := by
      intro ⟨L, hL⟩
      rcases hL with ⟨u, v, huv, rfl⟩
      have huvX : u.1.1 ≠ v.1.1 := fun h => huv (Subtype.ext (Subtype.ext h))
      have hline_sub : line u.1.1 v.1.1 ⊆ Q :=
        hQ.1 u.1.1 (hP'_sub_Q ⟨u.1, u.2, rfl⟩) v.1.1 (hP'_sub_Q ⟨v.1, v.2, rfl⟩)
      have hinter : (line u.1.1 v.1.1 ∩ Λ').Nonempty :=
        hX.1.inter_nonempty_of_subset_plane hQ ⟨u.1.1, v.1.1, huvX, rfl⟩ hΛ' hline_sub hΛ'Q
      rcases hinter with ⟨z, hzuv, hzΛ'⟩
      refine ⟨z, hzΛ', fun x hx y hy hxy => ?_⟩
      have hxyX : x.1.1 ≠ y.1.1 := fun h => hxy (Subtype.ext (Subtype.ext h))
      have hxX : x.1.1 ∈ line u.1.1 v.1.1 := hx
      have hyX : y.1.1 ∈ line u.1.1 v.1.1 := hy
      rw [line_eq_of_mem hxX hyX hxyX]
      exact hzuv
    let f : allLines P' → Λ' :=
      fun L => ⟨Classical.choose (hex_inter L), (Classical.choose_spec (hex_inter L)).1⟩
    have hf_inj : Function.Injective f := by
      intro L₁ L₂ heq
      by_contra hne
      have hfz : (f L₁).1 = (f L₂).1 := congrArg Subtype.val heq
      have hinter : (L₁.1 ∩ L₂.1).Nonempty :=
        hP'_proj.inter_nonempty_of_subset_plane ⟨fun _ _ _ _ _ _ => mem_univ _, hP'_rank⟩
          L₁.2 L₂.2 (subset_univ _) (subset_univ _)
      rcases hinter with ⟨q, hq1, hq2⟩
      rcases L₁.2.exists_ne q with ⟨x₁, hx₁L₁, hx₁q⟩
      rcases L₂.2.exists_ne q with ⟨x₂, hx₂L₂, hx₂q⟩
      have hfz1 : (f L₁).1 ∈ line x₁.1.1 q.1.1 :=
        (Classical.choose_spec (hex_inter L₁)).2 x₁ hx₁L₁ q hq1 hx₁q
      have hfz2 : (f L₁).1 ∈ line x₂.1.1 q.1.1 :=
        hfz ▸ (Classical.choose_spec (hex_inter L₂)).2 x₂ hx₂L₂ q hq2 hx₂q
      have hfq : (f L₁).1 ≠ q.1.1 := fun h =>
        Set.disjoint_left.mp hΛ'_disj (f L₁).2 ⟨q.1, q.2, h.symm⟩
      have h1 : line (f L₁).1 q.1.1 = line x₁.1.1 q.1.1 :=
        line_eq_of_mem hfz1 (refl_right x₁.1.1 q.1.1) hfq
      have h2 : line (f L₁).1 q.1.1 = line x₂.1.1 q.1.1 :=
        line_eq_of_mem hfz2 (refl_right x₂.1.1 q.1.1) hfq
      have hx₁_in_2 : x₁.1.1 ∈ line x₂.1.1 q.1.1 := h2 ▸ h1.symm ▸ refl_left x₁.1.1 q.1.1
      have hx₁_L₂ : x₁ ∈ L₂.1 := by
        rw [← L₂.2.line_eq hx₂L₂ hq2 hx₂q]
        exact hx₁_in_2
      exact hne (Subtype.ext (L₁.2.eq_of_mem_two L₂.2 hx₁L₁ hq1 hx₁_L₂ hq2 hx₁q))
    have hcard_le : #(allLines P') ≤ #Λ' := Cardinal.mk_le_of_injective hf_inj
    have hΛ'_card : #Λ' = ((n + 1 : ℕ) : Cardinal.{u}) := hX.2.mk_line hΛ'
    rw [hP'_lines_card, hΛ'_card] at hcard_le
    have : 1 + p + p ^ 2 ≤ n + 1 := by exact_mod_cast hcard_le
    omega

/-- Problem 3.5.2: Does there exist a projective plane of composite order `p ^ 2 + p`
    for some `p ≥ 2`? -/
def Problem_3_5_2 : Prop :=
  ∃ p : ℕ, 2 ≤ p ∧ ∃ (Y : Type) (_ : Liner Y),
    IsPlaneLiner Y ∧ HasProjectiveOrder Y (p ^ 2 + p)

/-- Particular case of Problem 3.5.2: existence of a projective plane of order `12 = 3 ^ 2 + 3`. -/
def Problem_3_5_2_order12 : Prop :=
  ∃ (Y : Type) (_ : Liner Y), IsPlaneLiner Y ∧ HasProjectiveOrder Y 12

end Liner
