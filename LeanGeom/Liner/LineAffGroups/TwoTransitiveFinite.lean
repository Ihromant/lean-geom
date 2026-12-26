import LeanGeom.Liner.LineAffGroups.PrimitiveGroups
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Choose.Basic

/-!
# Finite 2-Transitive Permutation Groups (Chapter 20, §20.7)

Formalization of Section 20.7 of *Liner Geometry*:
- Lemma 20.7.13 (Müller–Nagy–Grundhöfer): for a sharply 2-transitive subset `S` of `Perm (Fin n)`,
  the number of odd permutations in `S` is odd iff `n % 4 = 2 ∨ n % 4 = 3`; in particular,
  `alternatingGroup (Fin n)` contains no sharply 2-transitive subset for such `n`.
-/

namespace Liner

section Section20_7

/-! ### Lemma 20.7.13 (Müller, Nagy, 2011; Grundhöfer, 2015) -/

/-- The finset of strictly ordered pairs `(i, j)` in `Fin n × Fin n` with `i < j`. -/
def ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

/-- The finset of inversions `{(i, j) : i < j ∧ s j < s i}` of a permutation `s` of `Fin n`. -/
def invPairs {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  (ltPairs n).filter (fun p => s p.2 < s p.1)

private lemma card_ltPairs (n : ℕ) : (ltPairs n).card = n.choose 2 := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hsplit : ltPairs (k + 1) =
        ((ltPairs k).map ⟨fun p => (p.1.castSucc, p.2.castSucc), fun p q h => by
          cases p; cases q
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
          exact Prod.ext h.1 h.2⟩) ∪
        ((Finset.univ : Finset (Fin k)).map ⟨fun i => (i.castSucc, Fin.last k), fun i j h => by
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
          exact h.1⟩) := by
      ext ⟨i, j⟩
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map]
      constructor
      · intro hij
        by_cases hj : j = Fin.last k
        · right
          have hi : i.1 < k := by
            have : i.1 < j.1 := hij
            rw [hj] at this
            exact this
          exact ⟨⟨i.1, hi⟩, Prod.ext (Fin.ext rfl) hj.symm⟩
        · left
          have hjk : j.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
            (fun h => hj (Fin.ext h))
          have hik : i.1 < k := lt_trans hij hjk
          exact ⟨(⟨i.1, hik⟩, ⟨j.1, hjk⟩), hij, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
      · rintro (⟨⟨a, b⟩, hab, h⟩ | ⟨a, h⟩)
        · cases h; exact hab
        · cases h; exact a.2
    have hdisj : Disjoint
        ((ltPairs k).map ⟨fun p => (p.1.castSucc, p.2.castSucc), fun p q h => by
          cases p; cases q
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
          exact Prod.ext h.1 h.2⟩)
        ((Finset.univ : Finset (Fin k)).map ⟨fun i => (i.castSucc, Fin.last k), fun i j h => by
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
          exact h.1⟩) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨⟨_, b⟩, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      have hb : b.castSucc = Fin.last k := (Prod.mk.inj h).2.symm
      exact Fin.castSucc_ne_last b hb
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      ih, Finset.card_univ, Fintype.card_fin, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma card_invPairs_mul_swap_parity {n : ℕ} (s : Equiv.Perm (Fin n))
    {a b : Fin n} (hab : a < b) :
    ((invPairs (s * Equiv.swap a b)).card + (invPairs s).card) % 2 = 1 := by
  let t : Equiv.Perm (Fin n) := s * Equiv.swap a b
  have hts : ∀ x : Fin n, x ≠ a → x ≠ b → t x = s x := fun x hxa hxb => by
    change s (Equiv.swap a b x) = s x
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hta : t a = s b := by change s (Equiv.swap a b a) = s b; rw [Equiv.swap_apply_left]
  have htb : t b = s a := by change s (Equiv.swap a b b) = s a; rw [Equiv.swap_apply_right]
  let f : Fin n × Fin n → ℕ := fun p =>
    (if t p.2 < t p.1 then 1 else 0) + (if s p.2 < s p.1 then 1 else 0)
  have hsum : (invPairs t).card + (invPairs s).card = ∑ p ∈ ltPairs n, f p := by
    simp only [f, Finset.sum_add_distrib, invPairs, Finset.card_filter]
  rw [hsum]
  let P_ab : Finset (Fin n × Fin n) := {(a, b)}
  let P_lt : Finset (Fin n × Fin n) := (ltPairs n).filter (fun p => p.1 < a ∧ (p.2 = a ∨ p.2 = b))
  let P_gt : Finset (Fin n × Fin n) := (ltPairs n).filter (fun p => b < p.2 ∧ (p.1 = a ∨ p.1 = b))
  let P_mid : Finset (Fin n × Fin n) :=
    (ltPairs n).filter (fun p => (p.1 = a ∧ p.2 < b) ∨ (a < p.1 ∧ p.2 = b))
  let P_rest : Finset (Fin n × Fin n) :=
    (ltPairs n).filter (fun p => p.1 ≠ a ∧ p.1 ≠ b ∧ p.2 ≠ a ∧ p.2 ≠ b)
  have hcov : ltPairs n = P_ab ∪ P_lt ∪ P_gt ∪ P_mid ∪ P_rest := by
    ext ⟨x, y⟩
    simp only [ltPairs, P_ab, P_lt, P_gt, P_mid, P_rest, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro hxy
      by_cases hxa : x = a
      · subst hxa
        by_cases hyb : y = b
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨rfl, hyb⟩)))
        · rcases lt_or_gt_of_ne hyb with hlt | hgt
          · exact Or.inl (Or.inr ⟨hxy, Or.inl ⟨rfl, hlt⟩⟩)
          · exact Or.inl (Or.inl (Or.inr ⟨hxy, hgt, Or.inl rfl⟩))
      · by_cases hxb : x = b
        · subst hxb
          exact Or.inl (Or.inl (Or.inr ⟨hxy, hxy, Or.inr rfl⟩))
        · by_cases hya : y = a
          · subst hya
            exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxy, hxy, Or.inl rfl⟩)))
          · by_cases hyb : y = b
            · subst hyb
              rcases lt_or_gt_of_ne hxa with hlt | hgt
              · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxy, hlt, Or.inr rfl⟩)))
              · exact Or.inl (Or.inr ⟨hxy, Or.inr ⟨hgt, rfl⟩⟩)
            · exact Or.inr ⟨hxy, hxa, hxb, hya, hyb⟩
    · rintro (((((⟨rfl, rfl⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩))
      · exact hab
      · exact h
      · exact h
      · exact h
      · exact h
  have hd1 : Disjoint P_ab P_lt := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [P_ab, Finset.mem_singleton, Prod.mk.injEq] at h1
    simp only [P_lt, Finset.mem_filter] at h2
    omega
  have hd2 : Disjoint (P_ab ∪ P_lt) P_gt := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [P_ab, P_lt, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Prod.mk.injEq] at h1
    simp only [P_gt, Finset.mem_filter] at h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> omega
  have hd3 : Disjoint (P_ab ∪ P_lt ∪ P_gt) P_mid := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [P_ab, P_lt, P_gt, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Prod.mk.injEq] at h1
    simp only [P_mid, Finset.mem_filter] at h2
    rcases h1 with (⟨rfl, rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩ <;>
      rcases h2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have hd4 : Disjoint (P_ab ∪ P_lt ∪ P_gt ∪ P_mid) P_rest := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [P_ab, P_lt, P_gt, P_mid, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
      Prod.mk.injEq] at h1
    simp only [P_rest, Finset.mem_filter] at h2
    rcases h1 with ((⟨rfl, rfl⟩ | ⟨_, _, rfl | rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨_, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩
      <;> simp_all
  have h_ab : (∑ p ∈ P_ab, f p) % 2 = 1 := by
    simp only [P_ab, Finset.sum_singleton, f, hta, htb]
    have hne : s a ≠ s b := fun h => (ne_of_lt hab) (s.injective h)
    rcases lt_or_gt_of_ne hne with h1 | h2
    · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr (le_of_lt h1))]
    · rw [ite_eq_right (not_lt.mpr (le_of_lt h2)), ite_eq_left h2]
  have h_rest : (∑ p ∈ P_rest, f p) % 2 = 0 := by
    have heven : ∀ p ∈ P_rest, f p % 2 = 0 := by
      rintro ⟨x, y⟩ hp
      simp only [P_rest, Finset.mem_filter] at hp
      rcases hp.2 with ⟨hxa, hxb, hya, hyb⟩
      simp only [f, hts x hxa hxb, hts y hya hyb]
      split_ifs <;> omega
    rw [Finset.sum_nat_mod, Finset.sum_eq_zero (fun p hp => heven p hp)]; rfl
  have h_lt : (∑ p ∈ P_lt, f p) % 2 = 0 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun x => x < a)
    have hbij : ∑ p ∈ P_lt, f p = ∑ x ∈ S, (f (x, a) + f (x, b)) := by
      have hdisj : Disjoint
          (S.map ⟨fun x => (x, a), fun x y h => (Prod.mk.inj h).1⟩)
          (S.map ⟨fun x => (x, b), fun x y h => (Prod.mk.inj h).1⟩) := by
        rw [Finset.disjoint_left]; rintro _ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        exact (ne_of_lt hab) (Prod.mk.inj h).2.symm
      have heq : P_lt =
          (S.map ⟨fun x => (x, a), fun x y h => (Prod.mk.inj h).1⟩) ∪
          (S.map ⟨fun x => (x, b), fun x y h => (Prod.mk.inj h).1⟩) := by
        ext ⟨x, y⟩
        simp only [P_lt, S, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨_, hxa, rfl | rfl⟩
          · exact Or.inl ⟨x, hxa, rfl⟩
          · exact Or.inr ⟨x, hxa, rfl⟩
        · rintro (⟨x, hxa, h⟩ | ⟨x, hxa, h⟩)
          · cases h; exact ⟨hxa, hxa, Or.inl rfl⟩
          · cases h; exact ⟨lt_trans hxa hab, hxa, Or.inr rfl⟩
      rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
      rfl
    rw [hbij, Finset.sum_nat_mod, Finset.sum_eq_zero]
    · rfl
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxa : x ≠ a := ne_of_lt hx
      have hxb : x ≠ b := ne_of_lt (lt_trans hx hab)
      simp only [f, hts x hxa hxb, hta, htb]
      omega
  have h_gt : (∑ p ∈ P_gt, f p) % 2 = 0 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun y => b < y)
    have hbij : ∑ p ∈ P_gt, f p = ∑ y ∈ S, (f (a, y) + f (b, y)) := by
      have hdisj : Disjoint
          (S.map ⟨fun y => (a, y), fun x y h => (Prod.mk.inj h).2⟩)
          (S.map ⟨fun y => (b, y), fun x y h => (Prod.mk.inj h).2⟩) := by
        rw [Finset.disjoint_left]; rintro _ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, h⟩
        exact (ne_of_lt hab) (Prod.mk.inj h).1.symm
      have heq : P_gt =
          (S.map ⟨fun y => (a, y), fun x y h => (Prod.mk.inj h).2⟩) ∪
          (S.map ⟨fun y => (b, y), fun x y h => (Prod.mk.inj h).2⟩) := by
        ext ⟨x, y⟩
        simp only [P_gt, S, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨_, hby, rfl | rfl⟩
          · exact Or.inl ⟨y, hby, rfl⟩
          · exact Or.inr ⟨y, hby, rfl⟩
        · rintro (⟨y, hby, h⟩ | ⟨y, hby, h⟩)
          · cases h; exact ⟨lt_trans hab hby, hby, Or.inl rfl⟩
          · cases h; exact ⟨hby, hby, Or.inr rfl⟩
      rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
      rfl
    rw [hbij, Finset.sum_nat_mod, Finset.sum_eq_zero]
    · rfl
    · intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hya : y ≠ a := ne_of_gt (lt_trans hab hy)
      have hyb : y ≠ b := ne_of_gt hy
      simp only [f, hts y hya hyb, hta, htb]
      omega
  have h_mid : (∑ p ∈ P_mid, f p) % 2 = 0 := by
    let S : Finset (Fin n) := Finset.univ.filter (fun z => a < z ∧ z < b)
    have hbij : ∑ p ∈ P_mid, f p = ∑ z ∈ S, (f (a, z) + f (z, b)) := by
      have hdisj : Disjoint
          (S.map ⟨fun z => (a, z), fun x y h => (Prod.mk.inj h).2⟩)
          (S.map ⟨fun z => (z, b), fun x y h => (Prod.mk.inj h).1⟩) := by
        rw [Finset.disjoint_left]; rintro _ h1 h2
        simp only [Finset.mem_map, S, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨z₁, hz₁, rfl⟩; rcases h2 with ⟨z₂, hz₂, h⟩
        have := (Prod.mk.inj h).1
        omega
      have heq : P_mid =
          (S.map ⟨fun z => (a, z), fun x y h => (Prod.mk.inj h).2⟩) ∪
          (S.map ⟨fun z => (z, b), fun x y h => (Prod.mk.inj h).1⟩) := by
        ext ⟨x, y⟩
        simp only [P_mid, S, ltPairs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_map]
        constructor
        · rintro ⟨hxy, ⟨rfl, hyb⟩ | ⟨hax, rfl⟩⟩
          · exact Or.inl ⟨y, ⟨hxy, hyb⟩, rfl⟩
          · exact Or.inr ⟨x, ⟨hax, hxy⟩, rfl⟩
        · rintro (⟨z, ⟨haz, hzb⟩, h⟩ | ⟨z, ⟨haz, hzb⟩, h⟩)
          · cases h; exact ⟨haz, Or.inl ⟨rfl, hzb⟩⟩
          · cases h; exact ⟨hzb, Or.inr ⟨haz, rfl⟩⟩
      rw [heq, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
      rfl
    rw [hbij, Finset.sum_nat_mod, Finset.sum_eq_zero]
    · rfl
    · intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hza : z ≠ a := ne_of_gt hz.1
      have hzb : z ≠ b := ne_of_lt hz.2
      have hne_za : s z ≠ s a := fun h => hza (s.injective h)
      have hne_zb : s z ≠ s b := fun h => hzb (s.injective h)
      simp only [f, hts z hza hzb, hta, htb]
      rcases lt_or_gt_of_ne hne_za with h1 | h1 <;> rcases lt_or_gt_of_ne hne_zb with h2 | h2
      · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_right (not_lt.mpr (le_of_lt h1)),
          ite_eq_right (not_lt.mpr (le_of_lt h2))]; rfl
      · rw [ite_eq_right (not_lt.mpr (le_of_lt h2)), ite_eq_left h1, ite_eq_right
        (not_lt.mpr (le_of_lt h1)),ite_eq_left h2]; rfl
      · rw [ite_eq_left h2, ite_eq_right (not_lt.mpr (le_of_lt h1)), ite_eq_left h1,
          ite_eq_right (not_lt.mpr (le_of_lt h2))]; rfl
      · rw [ite_eq_right (not_lt.mpr (le_of_lt h2)), ite_eq_right
        (not_lt.mpr (le_of_lt h1)), ite_eq_left h1, ite_eq_left h2]; rfl
  rw [hcov, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2,
    Finset.sum_union hd1]
  omega

private lemma sign_eq_neg_one_pow_invPairs {n : ℕ} (s : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign s = (-1 : ℤˣ) ^ (invPairs s).card := by
  induction s using Equiv.Perm.swap_induction_on with
  | one =>
    have hempty : invPairs (1 : Equiv.Perm (Fin n)) = ∅ := by
      rw [invPairs, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ hij
      simp only [ltPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hij
      exact not_lt.mpr (le_of_lt hij)
    rw [hempty, Finset.card_empty, pow_zero, map_one]
  | swap_mul f a b hab ih =>
    rw [map_mul, Equiv.Perm.sign_swap hab, ih]
    have hpar : ((invPairs (Equiv.swap a b * f)).card + (invPairs f).card) % 2 = 1 := by
      have hcomm : Equiv.swap a b * f = f * Equiv.swap (f⁻¹ a) (f⁻¹ b) := by
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases h1 : x = f⁻¹ a
        · subst h1; simp [Equiv.Perm.inv_def]
        · by_cases h2 : x = f⁻¹ b
          · subst h2; simp [Equiv.Perm.inv_def]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (fun h => h1 (f.injective
              (by simp [Equiv.Perm.inv_def, h])))
                (fun h => h2 (f.injective (by simp [Equiv.Perm.inv_def, h])))]
      rw [hcomm]
      have hne : f⁻¹ a ≠ f⁻¹ b := fun h => hab (f⁻¹.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact card_invPairs_mul_swap_parity f hlt
      · rw [Equiv.swap_comm]
        exact card_invPairs_mul_swap_parity f hgt
    have hpow : (-1 : ℤˣ) ^ ((invPairs (Equiv.swap a b * f)).card + (invPairs f).card) = -1 := by
      have : Odd ((invPairs (Equiv.swap a b * f)).card + (invPairs f).card) :=
        Nat.odd_iff.mpr hpar
      exact Odd.neg_one_pow this
    rw [pow_add] at hpow
    have hsq : (-1 : ℤˣ) ^ (invPairs f).card * (-1 : ℤˣ) ^ (invPairs f).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      rw [show (-1 : ℤˣ) ^ 2 = 1 by decide, one_pow]
    calc (-1 : ℤˣ) * (-1) ^ (invPairs f).card
        = ((-1 : ℤˣ) ^ (invPairs (Equiv.swap a b * f)).card * (-1) ^ (invPairs f).card) *
            (-1) ^ (invPairs f).card := by rw [hpow]
      _ = (-1 : ℤˣ) ^ (invPairs (Equiv.swap a b * f)).card *
            ((-1) ^ (invPairs f).card * (-1) ^ (invPairs f).card) := mul_assoc _ _ _
      _ = (-1 : ℤˣ) ^ (invPairs (Equiv.swap a b * f)).card := by rw [hsq, mul_one]

/-- **Lemma 20.7.13** (Müller–Nagy, 2011; Grundhöfer, 2015): Let `S` be a sharply 2-transitive
subset of `Perm (Fin n)`. Then the number of odd permutations in `S` is odd if and only if
`n % 4 = 2 ∨ n % 4 = 3`. -/
theorem odd_card_oddPerms_of_isSharplyTwoTransitive {n : ℕ} (S : Finset (Equiv.Perm (Fin n)))
    (hsh : IsSharplyNTransitive (S : Set (Equiv.Perm (Fin n))) 2) :
    Odd (S.filter (fun s => Equiv.Perm.sign s = -1)).card ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  let T : Finset (Equiv.Perm (Fin n) × (Fin n × Fin n)) :=
    (S ×ˢ ltPairs n).filter (fun x => x.1 x.2.2 < x.1 x.2.1)
  have hT_sum : T.card = ∑ s ∈ S, (invPairs s).card := by
    have h1 : T.card = ∑ s ∈ S, ((ltPairs n).filter (fun p => s p.2 < s p.1)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    exact h1
  have hT_sq : T.card = (n.choose 2) ^ 2 := by
    rw [sq, ← card_ltPairs n, ← Finset.card_product]
    refine Finset.card_bij (fun x _ => (x.2, (x.1 x.2.2, x.1 x.2.1))) ?_ ?_ ?_
    · rintro ⟨s, i, j⟩ hx
      simp only [T, ltPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hx
      simp only [ltPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx.1.2, hx.2⟩
    · rintro ⟨s₁, i₁, j₁⟩ hx₁ ⟨s₂, i₂, j₂⟩ hx₂ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, hsj, hsi⟩
      simp only [T, ltPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hx₁ hx₂
      have hne01 : (0 : Fin 2) ≠ 1 := by decide
      let f : Fin 2 → Fin n := ![i₁, j₁]
      let g : Fin 2 → Fin n := ![s₁ i₁, s₁ j₁]
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab (ne_of_lt hx₁.1.2)
        · exact absurd hab.symm (ne_of_lt hx₁.1.2)
        · rfl
      have hg : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab (ne_of_gt hx₁.2)
        · exact absurd hab.symm (ne_of_gt hx₁.2)
        · rfl
      have hs_eq : s₁ = s₂ := (hsh f g hf hg).unique
        ⟨hx₁.1.1, fun k => by fin_cases k <;> rfl⟩
        ⟨hx₂.1.1, fun k => by fin_cases k <;> [exact hsi.symm; exact hsj.symm]⟩
      rw [hs_eq]
    · rintro ⟨⟨i, j⟩, ⟨u, v⟩⟩ huv
      simp only [ltPairs, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      let f : Fin 2 → Fin n := ![i, j]
      let g : Fin 2 → Fin n := ![v, u]
      have hf : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab (ne_of_lt huv.1)
        · exact absurd hab.symm (ne_of_lt huv.1)
        · rfl
      have hg : Function.Injective g := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd hab (ne_of_gt huv.2)
        · exact absurd hab.symm (ne_of_gt huv.2)
        · rfl
      rcases hsh f g hf hg with ⟨s, ⟨hsS, hsg⟩, _⟩
      have hsi : s i = v := hsg 0
      have hsj : s j = u := hsg 1
      refine ⟨(s, (i, j)), ?_, by simp [hsi, hsj]⟩
      simp only [T, ltPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hsS, huv.1⟩, by rw [hsi, hsj]; exact huv.2⟩
  have hmod : (∑ s ∈ S, (invPairs s).card) % 2 =
      (S.filter (fun s => Equiv.Perm.sign s = -1)).card % 2 := by
    rw [Finset.card_filter, Finset.sum_nat_mod, Finset.sum_nat_mod]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sign_eq_neg_one_pow_invPairs s]
    by_cases hodd : Odd (invPairs s).card
    · rw [ite_eq_left (Odd.neg_one_pow hodd), Nat.odd_iff.mp hodd]
    · have hev : Even (invPairs s).card := Nat.not_odd_iff_even.mp hodd
      have hne : (-1 : ℤˣ) ^ (invPairs s).card ≠ -1 := by
        rw [Even.neg_one_pow hev]; decide
      rw [ite_eq_right hne, Nat.even_iff.mp hev]
  have hchoose_odd : Odd ((n.choose 2) ^ 2) ↔ n % 4 = 2 ∨ n % 4 = 3 := by
    rw [Nat.odd_pow_iff (by decide : 2 ≠ 0), Nat.choose_two_right, Nat.odd_iff]
    have hq : n * (n - 1) / 2 % 2 = 1 ↔ n % 4 = 2 ∨ n % 4 = 3 := by
      have h4 : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
      set q := n / 4
      set r := n % 4
      have hr : r < 4 := Nat.mod_lt n (by decide)
      interval_cases r
      · rw [h4, add_zero, show 4 * q * (4 * q - 1) = 2 * (2 * (q * (4 * q - 1))) by ring,
          Nat.mul_div_cancel_left _ (by decide)]
        omega
      · rw [h4, show (4 * q + 1) * (4 * q + 1 - 1) = 2 * (2 * ((4 * q + 1) * q)) by
          rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ (by decide)]
        omega
      · rw [h4, show (4 * q + 2) * (4 * q + 2 - 1) = 2 * (2 * (4 * q ^ 2 + 3 * q) + 1) by
          rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega]; ring,
          Nat.mul_div_cancel_left _ (by decide)]
        omega
      · rw [h4, show (4 * q + 3) * (4 * q + 3 - 1) = 2 * (2 * (4 * q ^ 2 + 5 * q + 1) + 1) by
          rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega]; ring,
          Nat.mul_div_cancel_left _ (by decide)]
        omega
    exact hq
  rw [← hchoose_odd, ← hT_sq, hT_sum, Nat.odd_iff, Nat.odd_iff, hmod]

/-- **Lemma 20.7.13 (corollary)**: For `n % 4 = 2 ∨ n % 4 = 3`, the alternating group
`alternatingGroup (Fin n)` contains no sharply 2-transitive subset. -/
theorem not_exists_sharplyTwoTransitive_subset_alternating {n : ℕ}
    (hn : n % 4 = 2 ∨ n % 4 = 3) :
    ¬ ∃ S : Set (Equiv.Perm (Fin n)),
        S ⊆ (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) ∧
        IsSharplyNTransitive S 2 := by
  rintro ⟨S, hSalt, hsh⟩
  classical
  let Sf : Finset (Equiv.Perm (Fin n)) := S.toFinset
  have hScoe : (Sf : Set (Equiv.Perm (Fin n))) = S := Set.coe_toFinset S
  have hodd := (odd_card_oddPerms_of_isSharplyTwoTransitive Sf (hScoe.symm ▸ hsh)).mpr hn
  have hempty : Sf.filter (fun s => Equiv.Perm.sign s = -1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s hs
    have hsA : s ∈ alternatingGroup (Fin n) := hSalt (hScoe ▸ hs)
    rw [Equiv.Perm.mem_alternatingGroup.mp hsA]
    decide
  rw [hempty, Finset.card_empty] at hodd
  exact Nat.not_odd_zero hodd

end Section20_7

end Liner
