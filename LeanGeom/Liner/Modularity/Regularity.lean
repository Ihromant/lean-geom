import Mathlib.Data.List.TFAE
import LeanGeom.Liner.Modularity.DoyenHubaut
import LeanGeom.Liner.Axioms.Proclus
import LeanGeom.Liner.Axioms.Affine
import LeanGeom.Liner.Playfair.Regularity

/-!
# Regularity of Finite Balanced Liners (Chapter 5, §5.6, Part 3)

This file formalizes the main regularity characterizations of §5.6:
- **Corollary 5.6.9** (`isRegular_and_parallel_zero_or_one_of_isWeaklyRegular`):
  A balanced weakly regular liner of rank `≥ 5` with finite plane size is regular and
  `0`- or `1`-parallel.
- **Problem 5.6.11** (`Problem_5_6_11`).
- **Theorem 5.6.12** (`balanced_regular_tfae_rank_ge_four`, `balanced_regular_tfae_rank_ge_five`):
  Characterizations of regularity for finite-plane balanced liners of rank `≥ 4` and `≥ 5`.
- **Corollary 5.6.13** (`finite_rank_ge_five_playfair_tfae`):
  Equivalence of regular Playfair, balanced weakly regular non-strongly-regular, and
  balanced weakly modular non-modular for finite liners of rank `≥ 5`.
- **Problem 5.6.14** (`Problem_5_6_14`).
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

/-- A 3-balanced liner with finite plane size is 3-ranked. -/
private lemma isKRanked_three_of_isKBalancedWith_three_nat {m₃ : ℕ}
    (h3 : IsKBalancedWith X 3 m₃) : IsKRanked X 3 := by
  intro A B hA hB hAB hrk hfin hle3
  by_cases hle2 : rank A ≤ 2
  · exact isKRanked_two A B hA hB hAB hrk hfin hle2
  · have hrk3 : rank A = 3 := cardinal_eq_succ_of_lt_of_le (lt_of_not_ge hle2) hle3
    have hA_card : #A = (m₃ : Cardinal.{u}) := h3 A hA hrk3
    have hB_card : #B = (m₃ : Cardinal.{u}) := h3 B hB (hrk.symm.trans hrk3)
    have hB_fin : B.Finite := Cardinal.lt_aleph0_iff_set_finite.mp
      (by rw [hB_card]; exact Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩)
    classical
    let : Fintype B := hB_fin.fintype
    let : Fintype A := (hB_fin.subset hAB).fintype
    have hcard_eq : Fintype.card A = Fintype.card B := by
      have hA' := Cardinal.mk_fintype A
      have hB' := Cardinal.mk_fintype B
      rw [hA_card] at hA'
      rw [hB_card] at hB'
      exact_mod_cast hA'.symm.trans hB'
    by_contra hne
    obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset (lt_of_le_of_ne hAB hne)
    have hlt : Fintype.card A < Fintype.card B := by
      have hle : #(insert b A : Set X) ≤ #B :=
        Cardinal.mk_le_mk_of_subset (Set.insert_subset hbB hAB)
      rw [Cardinal.mk_insert hbA, hA_card, hB_card] at hle
      have : m₃ + 1 ≤ m₃ := by exact_mod_cast hle
      omega
    omega

/-- In a weakly regular liner with finite plane size, `X` is ranked and weakly modular. -/
private lemma isWeaklyModular_of_isWeaklyRegular_of_isKBalancedWith_three_nat
    (hW : IsWeaklyRegular X) {m₃ : ℕ} (h3 : IsKBalancedWith X 3 m₃) :
    IsWeaklyModular X := by
  have h3rk : IsKRanked X 3 := isKRanked_three_of_isKBalancedWith_three_nat h3
  have h3ex : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3rk
  have hEx : HasExchange X := (hasExchange_iff_hasKExchange_three_of_isWeaklyRegular hW).mpr h3ex
  have hR : IsRanked X := isRanked_iff_hasExchange.mpr hEx
  exact ((weaklyModular_char_tfae (X := X)).out 3 1 rfl rfl).mp ⟨hR, hW⟩

/-- **Corollary 5.6.9**: Every 2- and 3-balanced weakly regular liner `X` of rank `≥ 5` with
finite plane size is regular and `0`- or `1`-parallel. -/
theorem isRegular_and_parallel_zero_or_one_of_isWeaklyRegular
    (hW : IsWeaklyRegular X) (hrk5 : 5 ≤ rank (Set.univ : Set X))
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :
    IsRegular X ∧ (IsKParallel X 0 ∨ IsKParallel X 1) := by
  have hWM : IsWeaklyModular X :=
    isWeaklyModular_of_isWeaklyRegular_of_isKBalancedWith_three_nat hW h3
  have hPar := doyen_hubaut_rank_ge_five hWM hrk5 h2 h3
  refine ⟨?_, hPar⟩
  rcases hPar with h0 | h1
  · exact isRegular_of_isStronglyRegular
      (isStronglyRegular_of_isProjective (isKParallel_zero_iff_isProjective.mp h0))
  · have hPlay : IsPlayfair X := isPlayfair_iff_isKParallel_one.mpr h1
    exact ((playfair_regular_tfae hPlay).out 2 1 rfl rfl).mp hW

/-- **Problem 5.6.11**: Is every finite balanced weakly regular liner of rank `≥ 4` proaffine? -/
def Problem_5_6_11 : Prop :=
  ∀ (X : Type u) [Liner X], Finite X → IsBalanced X → IsWeaklyRegular X →
    4 ≤ rank (Set.univ : Set X) → IsProaffine X

/-- Regularity upper bound on any plane's cardinality when lines have finite size `m₂`. -/
lemma mk_plane_le_of_isRegular (hReg : IsRegular X)
    {m₂ : ℕ} (h2 : IsKBalancedWith X 2 m₂) {P : Set X} (hP : IsPlane P) :
    #P ≤ (((2 * m₂ - 1) + (m₂ - 1) * (m₂ - 1) * (m₂ - 2) : ℕ) : Cardinal.{u}) := by
  classical
  have hR : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  obtain ⟨A, hA, hAP, b₀, hb₀P, hb₀A⟩ := exists_line_and_point_not_mem_of_isPlane hP
  obtain ⟨o, hoA, _, _, _⟩ := hA.exists_two_ne
  have hob₀ : o ≠ b₀ := fun h => hb₀A (h ▸ hoA)
  let B : Set X := line o b₀
  have hB : IsLine B := ⟨o, b₀, hob₀, rfl⟩
  have hBP : B ⊆ P := hP.1 o (hAP hoA) b₀ hb₀P
  have hP_eq : P = lineUnion A B := by
    have hP' := plane_eq_flatHull_insert_of_isKRanked_three (hR.isKRanked 3) hP hA hAP hb₀P hb₀A
    rw [hP', hReg A (isFlat_of_isLine hA) o hoA b₀ hb₀A]
  have hAB_inter : A ∩ B = {o} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxA, hxB⟩
      by_contra hxo
      have hb₀_in : b₀ ∈ line o x := mem_line_right_of_mem hxB (Ne.symm hxo)
      exact hb₀A (isFlat_of_isLine hA o hoA x hxA hb₀_in)
    · rintro rfl
      exact ⟨hoA, pair_subset_line x b₀ (Or.inl rfl)⟩
  have hP_sub : P ⊆ (A ∪ B) ∪ ⋃ a ∈ A \ B, ⋃ b ∈ B \ A, (line a b \ {a, b}) := by
    intro x hxP
    by_cases hxAB : x ∈ A ∪ B
    · exact Or.inl hxAB
    · right
      rw [hP_eq] at hxP
      obtain ⟨a, haA, b, hbB, hxab⟩ := mem_lineUnion.mp hxP
      have haB : a ∉ B := fun haB' => hxAB (Or.inr (isFlat_of_isLine hB a haB' b hbB hxab))
      have hbA : b ∉ A := fun hbA' => hxAB (Or.inl (isFlat_of_isLine hA a haA b hbA' hxab))
      refine Set.mem_iUnion₂.mpr ⟨a, ⟨haA, haB⟩, Set.mem_iUnion₂.mpr ⟨b, ⟨hbB, hbA⟩, hxab, ?_⟩⟩
      rintro (rfl | rfl)
      · exact hxAB (Or.inl haA)
      · exact hxAB (Or.inr hbB)
  have hA_card : #A = (m₂ : Cardinal.{u}) := h2.mk_line hA
  have hB_card : #B = (m₂ : Cardinal.{u}) := h2.mk_line hB
  have hm₂_ge2 : 2 ≤ m₂ := by exact_mod_cast two_le_of_isKBalancedWith_two_of_isLine h2 hA
  have hAsB_card : #(A \ B : Set X) = ((m₂ - 1 : ℕ) : Cardinal.{u}) := by
    have hset : A \ B = A \ {o} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxA, hxB⟩; exact ⟨hxA, fun h => hxB (h ▸ pair_subset_line o b₀ (Or.inl rfl))⟩
      · rintro ⟨hxA, hxo⟩; exact ⟨hxA, fun hxB => hxo (by
          have : x ∈ A ∩ B := ⟨hxA, hxB⟩; rw [hAB_inter] at this; exact this)⟩
    rw [hset]
    have h := mk_sdiff_singleton_eq_sub_one hoA
    rwa [hA_card, cardSubOne_nat] at h
  have hBsA_card : #(B \ A : Set X) = ((m₂ - 1 : ℕ) : Cardinal.{u}) := by
    have hset : B \ A = B \ {o} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hxB, hxA⟩; exact ⟨hxB, fun h => hxA (h ▸ hoA)⟩
      · rintro ⟨hxB, hxo⟩; exact ⟨hxB, fun hxA => hxo (by
          have : x ∈ A ∩ B := ⟨hxA, hxB⟩; rw [hAB_inter] at this; exact this)⟩
    rw [hset]
    have h := mk_sdiff_singleton_eq_sub_one (pair_subset_line o b₀ (Or.inl rfl))
    rwa [hB_card, cardSubOne_nat] at h
  have hAuB_card : #(A ∪ B : Set X) = ((2 * m₂ - 1 : ℕ) : Cardinal.{u}) := by
    have hunion : A ∪ B = (A \ B) ∪ B := by ext x; simp
    rw [hunion, Cardinal.mk_union_of_disjoint Set.disjoint_sdiff_left, hAsB_card, hB_card]
    norm_cast; omega
  have hpair_card : ∀ a ∈ A \ B, ∀ b ∈ B \ A,
      #(line a b \ {a, b} : Set X) = ((m₂ - 2 : ℕ) : Cardinal.{u}) := by
    intro a ha b hb
    have hab : a ≠ b := fun h => ha.2 (h ▸ hb.1)
    have hsub : ({a, b} : Set X) ⊆ line a b := pair_subset_line a b
    have hsum : #(line a b \ {a, b} : Set X) + #({a, b} : Set X) = #(line a b) := by
      rw [← Cardinal.mk_union_of_disjoint Set.disjoint_sdiff_left,
        Set.sdiff_union_of_subset hsub]
    rw [mk_pair_eq_two hab, h2.mk_line_pair hab] at hsum
    have hfin : #(line a b \ {a, b} : Set X) < ℵ₀ :=
      lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset Set.sdiff_subset)
        (by rw [h2.mk_line_pair hab]; exact Cardinal.lt_aleph0.mpr ⟨m₂, by norm_cast⟩)
    obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hfin
    rw [hk] at hsum ⊢
    norm_cast at hsum ⊢
    omega
  have hbiU_le : #(⋃ a ∈ A \ B, ⋃ b ∈ B \ A, (line a b \ {a, b}) : Set X) ≤
      (((m₂ - 1) * (m₂ - 1) * (m₂ - 2) : ℕ) : Cardinal.{u}) := by
    calc #(⋃ a ∈ A \ B, ⋃ b ∈ B \ A, (line a b \ {a, b}) : Set X)
        ≤ Cardinal.sum (fun a : (A \ B : Set X) =>
            #(⋃ b ∈ B \ A, (line a.1 b \ {a.1, b}) : Set X)) := by
          rw [Set.biUnion_eq_iUnion]
          exact Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun a : (A \ B : Set X) =>
            Cardinal.sum (fun b : (B \ A : Set X) => #(line a.1 b.1 \ {a.1, b.1} : Set X))) := by
          refine Cardinal.sum_le_sum _ _ fun a => ?_
          rw [Set.biUnion_eq_iUnion]
          exact Cardinal.mk_iUnion_le_sum_mk
      _ = (((m₂ - 1) * (m₂ - 1) * (m₂ - 2) : ℕ) : Cardinal.{u}) := by
          have hinner : ∀ a : (A \ B : Set X),
              Cardinal.sum (fun b : (B \ A : Set X) => #(line a.1 b.1 \ {a.1, b.1} : Set X)) =
                ((m₂ - 1 : ℕ) : Cardinal.{u}) * ((m₂ - 2 : ℕ) : Cardinal.{u}) := fun a => by
            have hconst : ∀ b : (B \ A : Set X),
                #(line a.1 b.1 \ {a.1, b.1} : Set X) = ((m₂ - 2 : ℕ) : Cardinal.{u}) :=
              fun b => hpair_card a.1 a.2 b.1 b.2
            simp only [hconst, Cardinal.sum_const, Cardinal.lift_id, hBsA_card]
          simp only [hinner, Cardinal.sum_const, Cardinal.lift_id, hAsB_card]
          push_cast; ring
  calc #P ≤ #((A ∪ B) ∪ ⋃ a ∈ A \ B, ⋃ b ∈ B \ A, (line a b \ {a, b}) : Set X) :=
        Cardinal.mk_le_mk_of_subset hP_sub
    _ ≤ #(A ∪ B : Set X) + #(⋃ a ∈ A \ B, ⋃ b ∈ B \ A, (line a b \ {a, b}) : Set X) :=
        Cardinal.mk_union_le _ _
    _ ≤ ((2 * m₂ - 1 : ℕ) : Cardinal.{u}) +
          (((m₂ - 1) * (m₂ - 1) * (m₂ - 2) : ℕ) : Cardinal.{u}) :=
        add_le_add (le_of_eq hAuB_card) hbiU_le
    _ = _ := by norm_cast

/-- Regularity cardinality upper bound in a plane: `m₃ ≤ 2 * m₂ - 1 + (m₂ - 1)² * (m₂ - 2)`. -/
private lemma plane_card_le_of_isRegular (hReg : IsRegular X)
    (hrk3 : 3 ≤ rank (Set.univ : Set X))
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :
    (m₃ : ℤ) ≤ 1 + ((m₂ : ℤ) - 1) * (4 - 3 * (m₂ : ℤ) + (m₂ : ℤ) ^ 2) := by
  obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
  obtain ⟨A, hA, _, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
  have hm₂_ge2 : 2 ≤ m₂ := by exact_mod_cast two_le_of_isKBalancedWith_two_of_isLine h2 hA
  have hle_card := mk_plane_le_of_isRegular hReg h2 hP
  rw [h3 P hP.1 hP.2] at hle_card
  have hle_nat : m₃ ≤ (2 * m₂ - 1) + (m₂ - 1) * (m₂ - 1) * (m₂ - 2) := by exact_mod_cast hle_card
  have hle_z : (m₃ : ℤ) ≤ (((2 * m₂ - 1) + (m₂ - 1) * (m₂ - 1) * (m₂ - 2) : ℕ) : ℤ) := by
    exact_mod_cast hle_nat
  zify [show 1 ≤ 2 * m₂ by omega, show 1 ≤ m₂ by omega, hm₂_ge2] at hle_z
  exact hle_z.trans_eq (by ring)

/-- **Theorem 5.6.12 (rank `≥ 4`)**: For a balanced liner `X` with `rank X ≥ 4` and finite plane
size, regularity is equivalent to being `0`- or `1`-parallel, projective or Playfair, Proclus,
or 3-proregular and proaffine. -/
theorem balanced_regular_tfae_rank_ge_four (hBal : IsBalanced X)
    (hrk4 : 4 ≤ rank (Set.univ : Set X))
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :
    List.TFAE [
      IsRegular X,
      IsKParallel X 0 ∨ IsKParallel X 1,
      IsProjective X ∨ IsPlayfair X,
      IsProclus X,
      IsKProregular X 3 ∧ IsProaffine X
    ] := by
  have hrk3 : 3 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk4
  tfae_have 1 → 2 := by
    intro hReg
    have ⟨hPro, hW⟩ := isProregular_and_isWeaklyRegular_of_isRegular hReg
    have hR : IsRanked X := (isRanked_and_hasExchange_of_isProregular hPro).1
    have hWM : IsWeaklyModular X := ((weaklyModular_char_tfae (X := X)).out 3 1 rfl rfl).mp ⟨hR, hW⟩
    by_cases hrk5 : 5 ≤ rank (Set.univ : Set X)
    · exact doyen_hubaut_rank_ge_five hWM hrk5 h2 h3
    · have hrk4_eq : rank (Set.univ : Set X) = 4 :=
        cardinal_eq_nat_of_le_of_lt hrk4 (lt_of_not_ge hrk5)
      have hDH := doyen_hubaut_rank_four hWM hrk4_eq h2 h3
      rcases hDH with h0 | h1 | hq | hc
      · exact Or.inl h0
      · exact Or.inr h1
      · exfalso
        have hbd := plane_card_le_of_isRegular hReg hrk3 h2 h3
        obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
        obtain ⟨L, hL, _, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
        have hm₂_ge2 : 2 ≤ m₂ := by exact_mod_cast two_le_of_isKBalancedWith_two_of_isLine h2 hL
        have hm₃_eq :=
          isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hq P hP.1 hP.2
        rw [h3 P hP.1 hP.2, cardSubOne_nat] at hm₃_eq
        have hm₃_nat : m₃ = 1 + (m₂ ^ 2 - m₂ + 1 + m₂) * (m₂ - 1) := by exact_mod_cast hm₃_eq
        have hle : m₂ ≤ m₂ ^ 2 := by nlinarith
        have hm₃_z : (m₃ : ℤ) = 1 + ((m₂ : ℤ) ^ 2 + 1) * ((m₂ : ℤ) - 1) := by
          zify [hle, show 1 ≤ m₂ by omega] at hm₃_nat; linarith
        nlinarith
      · exfalso
        have hbd := plane_card_le_of_isRegular hReg hrk3 h2 h3
        obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
        obtain ⟨L, hL, _, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
        have hm₂_ge2 : 2 ≤ m₂ := by exact_mod_cast two_le_of_isKBalancedWith_two_of_isLine h2 hL
        have hm₃_eq :=
          isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hc P hP.1 hP.2
        rw [h3 P hP.1 hP.2, cardSubOne_nat] at hm₃_eq
        have hm₃_nat : m₃ = 1 + (m₂ ^ 3 + 1 + m₂) * (m₂ - 1) := by exact_mod_cast hm₃_eq
        have hm₃_z : (m₃ : ℤ) = 1 + ((m₂ : ℤ) ^ 3 + 1 + (m₂ : ℤ)) * ((m₂ : ℤ) - 1) := by
          zify [show 1 ≤ m₂ by omega] at hm₃_nat; exact hm₃_nat
        nlinarith
  tfae_have 2 → 3 :=
    fun h => h.imp isKParallel_zero_iff_isProjective.mp isPlayfair_iff_isKParallel_one.mpr
  tfae_have 3 → 4 := fun h => h.elim
    (fun hP => isProclus_of_isKHypoparallel_zero
      (isKHypoparallel_zero_iff_isKParallel_zero.mpr (isKParallel_zero_iff_isProjective.mpr hP)))
    isProclus_of_isPlayfair
  tfae_have 4 → 5 := fun h => ⟨isKProregular_three_of_isProclus h, isProaffine_of_isProclus h⟩
  tfae_have 5 → 1 := by
    rintro ⟨h3Pro, hProAff⟩
    have hProc : IsProclus X := ((proclus_tfae (X := X)).out 2 1 rfl rfl).mp ⟨hProAff, h3Pro⟩
    obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
    obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    have hm₂_lt_m₃ : (m₂ : Cardinal.{u}) < (m₃ : Cardinal.{u}) := by
      have hle : (m₂ : Cardinal.{u}) + 1 ≤ (m₃ : Cardinal.{u}) := by
        rw [← h2.mk_line hL, ← Cardinal.mk_insert hxL, ← h3 P hP.1 hP.2]
        exact Cardinal.mk_le_mk_of_subset (Set.insert_subset hxP hLP)
      have hnat : m₂ + 1 ≤ m₃ := by exact_mod_cast hle
      exact_mod_cast Nat.lt_of_succ_le hnat
    obtain ⟨_, hpar_imp, _⟩ := balanced2_balanced3_structure hrk3 h2 h3
    obtain ⟨κ, ⟨hPar, _⟩, _⟩ := hpar_imp hm₂_lt_m₃
    have hκ_le1 : κ ≤ 1 := by
      rw [← hPar P L hP hL hLP x ⟨hxP, hxL⟩]
      exact (isProclus_iff_isKHypoparallel_one.mp hProc) P L hP hL hLP x ⟨hxP, hxL⟩
    have hκ_fin : κ < ℵ₀ := lt_of_le_of_lt hκ_le1 (Cardinal.lt_aleph0.mpr ⟨1, by norm_cast⟩)
    obtain ⟨p, rfl⟩ := Cardinal.lt_aleph0.mp hκ_fin
    have hp_le1 : p ≤ 1 := by exact_mod_cast hκ_le1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp_le1 with rfl | rfl
    · exact isRegular_of_isStronglyRegular
        (isStronglyRegular_of_isProjective (isKParallel_zero_iff_isProjective.mp hPar))
    · have hPlay : IsPlayfair X := isPlayfair_iff_isKParallel_one.mpr (by simpa using hPar)
      exact ((playfair_regular_tfae hPlay).out 4 1 rfl rfl).mp hBal
  tfae_finish

/-- **Theorem 5.6.12 (rank `≥ 5`)**: When `rank X ≥ 5`, the five conditions of
`balanced_regular_tfae_rank_ge_four` are also equivalent to `IsWeaklyRegular X` and
`IsWeaklyModular X`. -/
theorem balanced_regular_tfae_rank_ge_five (hBal : IsBalanced X)
    (hrk5 : 5 ≤ rank (Set.univ : Set X))
    {m₂ m₃ : ℕ} (h2 : IsKBalancedWith X 2 m₂) (h3 : IsKBalancedWith X 3 m₃) :
    List.TFAE [
      IsRegular X,
      IsKParallel X 0 ∨ IsKParallel X 1,
      IsProjective X ∨ IsPlayfair X,
      IsProclus X,
      IsKProregular X 3 ∧ IsProaffine X,
      IsWeaklyRegular X,
      IsWeaklyModular X
    ] := by
  have hrk4 : 4 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk5
  have h4 := balanced_regular_tfae_rank_ge_four hBal hrk4 h2 h3
  tfae_have 1 ↔ 2 := h4.out 1 2 rfl rfl
  tfae_have 2 ↔ 3 := h4.out 2 3 rfl rfl
  tfae_have 3 ↔ 4 := h4.out 3 4 rfl rfl
  tfae_have 4 ↔ 5 := h4.out 4 5 rfl rfl
  tfae_have 1 → 6 := fun h => (isProregular_and_isWeaklyRegular_of_isRegular h).2
  tfae_have 6 → 7 := fun hW =>
    isWeaklyModular_of_isWeaklyRegular_of_isKBalancedWith_three_nat hW h3
  tfae_have 7 → 1 := fun hWM =>
    (isRegular_and_parallel_zero_or_one_of_isWeaklyRegular
      (((weaklyModular_char_tfae (X := X)).out 1 3 rfl rfl).mp hWM).2 hrk5 h2 h3).1
  tfae_finish

/-- **Corollary 5.6.13**: For a finite liner `X` of rank `≥ 5`, being regular and Playfair is
equivalent to being balanced, weakly regular, and not strongly regular, and to being balanced,
weakly modular, and not modular. -/
theorem finite_rank_ge_five_playfair_tfae [Finite X]
    (hrk5 : 5 ≤ rank (Set.univ : Set X)) :
    List.TFAE [
      IsRegular X ∧ IsPlayfair X,
      IsBalanced X ∧ IsWeaklyRegular X ∧ ¬ IsStronglyRegular X,
      IsBalanced X ∧ IsWeaklyModular X ∧ ¬ IsModular X
    ] := by
  have hrk3 : 3 ≤ rank (Set.univ : Set X) := le_trans (by norm_num) hrk5
  tfae_have 1 → 2 := by
    rintro ⟨hReg, hPlay⟩
    have hW : IsWeaklyRegular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).2
    have hBal : IsBalanced X := ((playfair_regular_tfae hPlay).out 1 4 rfl rfl).mp hReg
    have hNotSR : ¬ IsStronglyRegular X := by
      intro hSR
      have h0 : IsKParallel X 0 :=
        isKHypoparallel_zero_iff_isKParallel_zero.mp (isKHypoparallel_zero_of_isStronglyRegular hSR)
      have h1 : IsKParallel X 1 := isPlayfair_iff_isKParallel_one.mp hPlay
      obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
      obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
      have h01 : (0 : Cardinal.{u}) = 1 :=
        (h0 P L hP hL hLP x ⟨hxP, hxL⟩).symm.trans (h1 P L hP hL hLP x ⟨hxP, hxL⟩)
      norm_cast at h01
    exact ⟨hBal, hW, hNotSR⟩
  tfae_have 2 → 3 := by
    rintro ⟨hBal, hW, hNotSR⟩
    have hNotMod : ¬ IsModular X := fun hM =>
      hNotSR (((modular_char_tfae (X := X)).out 1 2 rfl rfl).mp hM)
    obtain ⟨ν, h3⟩ := hBal 3
    obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
    have hν_fin : ν < ℵ₀ := by
      rw [← h3 P hP.1 hP.2]
      exact Cardinal.lt_aleph0_of_finite _
    obtain ⟨m₃, rfl⟩ := Cardinal.lt_aleph0.mp hν_fin
    exact ⟨hBal, isWeaklyModular_of_isWeaklyRegular_of_isKBalancedWith_three_nat hW h3, hNotMod⟩
  tfae_have 3 → 1 := by
    rintro ⟨hBal, hWM, hNotMod⟩
    obtain ⟨μ, h2⟩ := hBal 2
    obtain ⟨ν, h3⟩ := hBal 3
    obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
    obtain ⟨L, hL, _, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
    have hμ_fin : μ < ℵ₀ := by rw [← h2.mk_line hL]; exact Cardinal.lt_aleph0_of_finite _
    have hν_fin : ν < ℵ₀ := by rw [← h3 P hP.1 hP.2]; exact Cardinal.lt_aleph0_of_finite _
    obtain ⟨m₂, rfl⟩ := Cardinal.lt_aleph0.mp hμ_fin
    obtain ⟨m₃, rfl⟩ := Cardinal.lt_aleph0.mp hν_fin
    have hPar := doyen_hubaut_rank_ge_five hWM hrk5 h2 h3
    have hPlay : IsPlayfair X := by
      rcases hPar with h0 | h1
      · exfalso
        have hProj : IsProjective X := isKParallel_zero_iff_isProjective.mp h0
        exact hNotMod (((modular_char_tfae (X := X)).out 3 1 rfl rfl).mp hProj)
      · exact isPlayfair_iff_isKParallel_one.mpr h1
    exact ⟨((playfair_regular_tfae hPlay).out 4 1 rfl rfl).mp hBal, hPlay⟩
  tfae_finish

/-- **Problem 5.6.14**: Is every finite balanced affine liner of rank 4 regular? -/
def Problem_5_6_14 : Prop :=
  ∀ (X : Type u) [Liner X], Finite X → IsBalanced X → IsAffine X →
    rank (Set.univ : Set X) = 4 → IsRegular X

end Liner
