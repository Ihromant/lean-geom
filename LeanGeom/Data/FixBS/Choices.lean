import LeanGeom.Data.FixBS.Mask
import LeanGeom.Data.FixBS.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Generating `k`-Element Subsets (`choices`) for `FixBS`

Enumeration of all `k`-element `FixBS n` bitsets in increasing `toNatVal` order
(`nextChoice`, `choices`), along with proofs of nodup, completeness (`mem_choices_iff`),
and length (`length_choices`).
-/

namespace FixBS

@[simp]
lemma card_fixedFirst (n k : Nat) :
    (fixedFirst n k).card = min k n := by
  rw [card_eq, toFinset_fixedFirst]
  have hbij : (Finset.univ.filter (fun x : Fin n => x.val < k)).card =
      (Finset.range (min k n)).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_range]
      omega
    · intro x1 _ x2 _ heq
      exact Fin.ext heq
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

def toNatVal {n : Nat} (bs : FixBS n) : Nat :=
  bs.toFinset.sum (fun x => 2 ^ x.val)

private lemma sum_pow_two_lt {n : Nat} (m : Nat) (s : Finset (Fin n)) (h : ∀ x ∈ s, x.val < m) :
    s.sum (fun x => 2 ^ x.val) < 2 ^ m := by
  have hle : s.sum (fun x => 2 ^ x.val) ≤ (Finset.range m).sum (fun i => 2 ^ i) := by
    have hinj : s.sum (fun x => 2 ^ x.val) = (s.image Fin.val).sum (fun i => 2 ^ i) := by
      rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)]
    rw [hinj]
    refine Finset.sum_le_sum_of_subset ?_
    intro i hi
    simp only [Finset.mem_image] at hi
    rcases hi with ⟨x, hx, rfl⟩
    simp only [Finset.mem_range]
    exact h x hx
  have hgeom : (Finset.range m).sum (fun i => 2 ^ i) + 1 = 2 ^ m := by
    clear h hle
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ, Nat.mul_two]
      omega
  omega

lemma toNatVal_lt {n : Nat} (bs : FixBS n) : bs.toNatVal < 2 ^ n :=
  sum_pow_two_lt n bs.toFinset (fun x _ => x.isLt)

private def findMovableBitAux {n : Nat} (bs : FixBS n) (idx count : Nat) : Option (Nat × Nat) :=
  if h : idx + 1 < n then
    if bs.get ⟨idx, by omega⟩ then
      if !bs.get ⟨idx + 1, h⟩ then
        some (idx, count)
      else
        findMovableBitAux bs (idx + 1) (count + 1)
    else
      findMovableBitAux bs (idx + 1) count
  else
    none
termination_by n - idx

private lemma findMovableBitAux_spec {n : Nat} (bs : FixBS n) (idx count p c : Nat)
    (hcnt : count = (bs.toFinset.filter (fun x => x.val < idx)).card)
    (hres : findMovableBitAux bs idx count = some (p, c)) :
    ∃ hp : p + 1 < n,
      bs.get ⟨p, by omega⟩ = true ∧
      bs.get ⟨p + 1, hp⟩ = false ∧
      c = (bs.toFinset.filter (fun x => x.val < p)).card := by
  unfold findMovableBitAux at hres
  by_cases h : idx + 1 < n
  · simp only [h, ↓reduceDIte] at hres
    cases hget : bs.get ⟨idx, by omega⟩ with
    | true =>
      simp only [hget, ↓reduceIte] at hres
      cases hnext : bs.get ⟨idx + 1, h⟩ with
      | false =>
        simp only [hnext, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        exact ⟨h, hget, hnext, hcnt⟩
      | true =>
        simp only [hnext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        have hcnt' : count + 1 = (bs.toFinset.filter (fun x => x.val < idx + 1)).card := by
          have hsplit : bs.toFinset.filter (fun x => x.val < idx + 1) =
              insert ⟨idx, by omega⟩ (bs.toFinset.filter (fun x => x.val < idx)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_insert, mem_toFinset]
            constructor
            · rintro ⟨hx, hlt⟩
              by_cases heq : x.val = idx
              · exact Or.inl (Fin.ext heq)
              · exact Or.inr ⟨hx, by omega⟩
            · rintro (rfl | ⟨hx, hlt⟩)
              · exact ⟨hget, Nat.lt_succ_self idx⟩
              · exact ⟨hx, by omega⟩
          have hnotmem : ⟨idx, by omega⟩ ∉ bs.toFinset.filter (fun x => x.val < idx) := by
            simp
          rw [hsplit, Finset.card_insert_of_notMem hnotmem, hcnt]
        exact findMovableBitAux_spec bs (idx + 1) (count + 1) p c hcnt' hres
    | false =>
      simp only [hget, Bool.false_eq_true, ↓reduceIte] at hres
      have hcnt' : count = (bs.toFinset.filter (fun x => x.val < idx + 1)).card := by
        have hsplit : bs.toFinset.filter (fun x => x.val < idx + 1) =
            bs.toFinset.filter (fun x => x.val < idx) := by
          ext x
          simp only [Finset.mem_filter, mem_toFinset]
          constructor
          · rintro ⟨hx, hlt⟩
            refine ⟨hx, ?_⟩
            by_contra hge
            have heq : x = ⟨idx, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq, hget] at hx
            cases hx
          · rintro ⟨hx, hlt⟩
            exact ⟨hx, by omega⟩
        rw [hsplit, hcnt]
      exact findMovableBitAux_spec bs (idx + 1) count p c hcnt' hres
  · simp only [h, ↓reduceDIte, reduceCtorEq] at hres
termination_by n - idx

def nextChoice {n : Nat} (bs : FixBS n) : Option (FixBS n) :=
  match findMovableBitAux bs 0 0 with
  | none => none
  | some (p, c) =>
    if h : p + 1 < n then
      some (((bs.clearRange 0 (p + 1)).set ⟨p + 1, h⟩).setRange 0 c)
    else
      none

lemma card_nextChoice {n : Nat} (bs bs' : FixBS n) (h : bs.nextChoice = some bs') :
    bs'.card = bs.card := by
  unfold nextChoice at h
  cases hf : findMovableBitAux bs 0 0 with
  | none => simp [hf] at h
  | some pc =>
    rcases pc with ⟨p, c⟩
    simp only [hf] at h
    have hspec := findMovableBitAux_spec bs 0 0 p c (by simp) hf
    rcases hspec with ⟨hp, hget_p, hget_p1, hc⟩
    simp only [hp, ↓reduceDIte, Option.some.injEq] at h
    subst h
    have hc_le : c ≤ p := by
      rw [hc]
      calc (bs.toFinset.filter (fun x => x.val < p)).card
          ≤ (Finset.univ.filter (fun x : Fin n => x.val < p)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ = (Finset.range p).card := by
            refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
            · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simpa using hx
            · intro x1 _ x2 _ heq; exact Fin.ext heq
            · intro j hj; simp only [Finset.mem_range] at hj
              exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
        _ = p := Finset.card_range p
    rw [card_eq, card_eq]
    have hsplit_bs' : (((bs.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c).toFinset =
        (Finset.univ.filter (fun x : Fin n => x.val < c)) ∪
        insert ⟨p + 1, hp⟩ (bs.toFinset.filter (fun x => p + 1 < x.val)) := by
      ext x
      simp only [toFinset_setRange, toFinset_set, toFinset_clearRange, Finset.mem_union,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.zero_le]
      constructor
      · rintro ((rfl | ⟨hx, hnot⟩) | hlt)
        · exact Or.inr (Or.inl rfl)
        · by_cases heq : x.val = p + 1
          · exact Or.inr (Or.inl (Fin.ext heq))
          · exact Or.inr (Or.inr ⟨hx, by omega⟩)
        · exact Or.inl hlt
      · rintro (hlt | rfl | ⟨hx, hgt⟩)
        · exact Or.inr hlt
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨hx, by omega⟩)
    have hdisj1 : Disjoint (Finset.univ.filter (fun x : Fin n => x.val < c))
        (insert ⟨p + 1, hp⟩ (bs.toFinset.filter (fun x => p + 1 < x.val))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx1 hx2
      rcases hx2 with rfl | ⟨_, hgt⟩
      · simp at hx1; omega
      · omega
    have hnotmem1 : ⟨p + 1, hp⟩ ∉ bs.toFinset.filter (fun x => p + 1 < x.val) := by simp
    have hcard_c : (Finset.univ.filter (fun x : Fin n => x.val < c)).card = c := by
      have hbij :
          (Finset.univ.filter (fun x : Fin n => x.val < c)).card = (Finset.range c).card := by
        refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simpa using hx
        · intro x1 _ x2 _ heq; exact Fin.ext heq
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
      rw [hbij, Finset.card_range]
    have hsplit_bs : bs.toFinset =
        (bs.toFinset.filter (fun x => x.val < p)) ∪
        insert ⟨p, by omega⟩ (bs.toFinset.filter (fun x => p + 1 < x.val)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hlt : x.val < p
        · exact Or.inl ⟨hx, hlt⟩
        · by_cases heq : x.val = p
          · exact Or.inr (Or.inl (Fin.ext heq))
          · by_cases heq1 : x.val = p + 1
            · exfalso
              have hx1 : x = ⟨p + 1, hp⟩ := Fin.ext heq1
              subst hx1
              simp only [mem_toFinset] at hx
              rw [hget_p1] at hx
              cases hx
            · exact Or.inr (Or.inr ⟨hx, by omega⟩)
      · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
        · exact hx
        · simp [hget_p]
        · exact hx
    have hdisj2 : Disjoint (bs.toFinset.filter (fun x => x.val < p))
        (insert ⟨p, by omega⟩ (bs.toFinset.filter (fun x => p + 1 < x.val))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_insert] at hx1 hx2
      rcases hx2 with rfl | ⟨_, hgt⟩
      · simp at hx1
      · omega
    have hnotmem2 : ⟨p, by omega⟩ ∉ bs.toFinset.filter (fun x => p + 1 < x.val) := by
      simp only [Finset.mem_filter, not_and]; intro _; omega
    rw [hsplit_bs', Finset.card_union_of_disjoint hdisj1, Finset.card_insert_of_notMem hnotmem1,
      hcard_c, hc]
    conv_rhs => rw [hsplit_bs]
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_insert_of_notMem hnotmem2]

lemma toNatVal_nextChoice {n : Nat} (bs bs' : FixBS n) (h : bs.nextChoice = some bs') :
    bs.toNatVal < bs'.toNatVal := by
  unfold nextChoice at h
  cases hf : findMovableBitAux bs 0 0 with
  | none => simp [hf] at h
  | some pc =>
    rcases pc with ⟨p, c⟩
    simp only [hf] at h
    have hspec := findMovableBitAux_spec bs 0 0 p c (by simp) hf
    rcases hspec with ⟨hp, _, hget_p1, _⟩
    simp only [hp, ↓reduceDIte, Option.some.injEq] at h
    subst h
    unfold toNatVal
    have hbs_split : bs.toFinset =
        (bs.toFinset.filter (fun x => x.val < p + 1)) ∪
        (bs.toFinset.filter (fun x => p + 1 < x.val)) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        by_cases hlt : x.val < p + 1
        · exact Or.inl ⟨hx, hlt⟩
        · by_cases heq : x.val = p + 1
          · exfalso
            have hx1 : x = ⟨p + 1, hp⟩ := Fin.ext heq
            subst hx1
            simp only [mem_toFinset] at hx
            rw [hget_p1] at hx
            cases hx
          · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj_bs : Disjoint (bs.toFinset.filter (fun x => x.val < p + 1))
        (bs.toFinset.filter (fun x => p + 1 < x.val)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      omega
    have hlo_lt : (bs.toFinset.filter (fun x => x.val < p + 1)).sum (fun x => 2 ^ x.val) <
        2 ^ (p + 1) :=
      sum_pow_two_lt (p + 1) _ (fun x hx => (Finset.mem_filter.mp hx).2)
    have hsub : insert ⟨p + 1, hp⟩ (bs.toFinset.filter (fun x => p + 1 < x.val)) ⊆
        (((bs.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c).toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_filter] at hx
      simp only [toFinset_setRange, toFinset_set, toFinset_clearRange, Finset.mem_union,
        Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.zero_le]
      rcases hx with rfl | ⟨hx, hgt⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hx, by omega⟩)
    have hnotmem : ⟨p + 1, hp⟩ ∉ bs.toFinset.filter (fun x => p + 1 < x.val) := by simp
    have hge :
        2 ^ (p + 1) + (bs.toFinset.filter (fun x => p + 1 < x.val)).sum (fun x => 2 ^ x.val) ≤
          (((bs.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c).toFinset.sum
            (fun x => 2 ^ x.val) := by
      calc 2 ^ (p + 1) + (bs.toFinset.filter (fun x => p + 1 < x.val)).sum (fun x => 2 ^ x.val)
          = (insert ⟨p + 1, hp⟩ (bs.toFinset.filter (fun x => p + 1 < x.val))).sum
              (fun x => 2 ^ x.val) := by
            rw [Finset.sum_insert hnotmem]
        _ ≤ (((bs.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c).toFinset.sum
              (fun x => 2 ^ x.val) :=
            Finset.sum_le_sum_of_subset hsub
    rw [hbs_split, Finset.sum_union hdisj_bs]
    omega

private def choicesAux {n : Nat} (bs : FixBS n) : List (FixBS n) :=
  bs :: match _h : bs.nextChoice with
  | none => []
  | some bs' => choicesAux bs'
termination_by 2 ^ n - bs.toNatVal
decreasing_by
  have hlt := bs.toNatVal_nextChoice bs' _h
  have hbound := bs'.toNatVal_lt
  omega

private lemma card_of_mem_choicesAux {n : Nat} (bs x : FixBS n) (hx : x ∈ choicesAux bs) :
    x.card = bs.card := by
  unfold choicesAux at hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · rfl
  · split at hx
    · simp at hx
    · rename_i bs' h
      have hlt := bs.toNatVal_nextChoice bs' h
      have hbound := bs'.toNatVal_lt
      rw [card_of_mem_choicesAux bs' x hx, card_nextChoice bs bs' h]
termination_by 2 ^ n - bs.toNatVal
decreasing_by
  omega

private lemma toNatVal_le_of_mem_choicesAux {n : Nat} (bs x : FixBS n) (hx : x ∈ choicesAux bs) :
    bs.toNatVal ≤ x.toNatVal := by
  unfold choicesAux at hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact Nat.le_refl _
  · split at hx
    · simp at hx
    · rename_i bs' h
      have h1 := bs.toNatVal_nextChoice bs' h
      have hbound := bs'.toNatVal_lt
      have h2 := toNatVal_le_of_mem_choicesAux bs' x hx
      omega
termination_by 2 ^ n - bs.toNatVal
decreasing_by
  omega

private lemma pairwise_choicesAux {n : Nat} (bs : FixBS n) :
    (choicesAux bs).Pairwise (fun a b => a.toNatVal < b.toNatVal) := by
  unfold choicesAux
  rw [List.pairwise_cons]
  split
  · exact ⟨by simp, List.Pairwise.nil⟩
  · rename_i bs' h
    have h1 := bs.toNatVal_nextChoice bs' h
    have hbound := bs'.toNatVal_lt
    refine ⟨fun y hy => ?_, pairwise_choicesAux bs'⟩
    have h2 := toNatVal_le_of_mem_choicesAux bs' y hy
    omega
termination_by 2 ^ n - bs.toNatVal
decreasing_by
  omega

def choices (n k : Nat) : List (FixBS n) :=
  if k ≤ n then
    choicesAux (fixedFirst n k)
  else
    []

lemma card_of_mem_choices {n k : Nat} {bs : FixBS n} (h : bs ∈ choices n k) :
    bs.card = k := by
  unfold choices at h
  split_ifs at h with hle
  · rw [card_of_mem_choicesAux (fixedFirst n k) bs h, card_fixedFirst, Nat.min_eq_left hle]
  · simp at h

lemma choices_nodup (n k : Nat) : (choices n k).Nodup := by
  unfold choices
  split_ifs
  · exact (pairwise_choicesAux (fixedFirst n k)).imp (fun h heq => by subst heq; omega)
  · exact List.nodup_nil

private lemma sum_pow_two_range_eq (m : Nat) :
    (Finset.range m).sum (fun i => 2 ^ i) + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.pow_succ, Nat.mul_two]
    omega

private lemma sum_pow_two_range_le {n : Nat} (s : Finset (Fin n)) :
    (Finset.range s.card).sum (fun i => 2 ^ i) ≤ s.sum (fun x => 2 ^ x.val) := by
  have hinj : s.sum (fun x => 2 ^ x.val) = (s.image Fin.val).sum (fun i => 2 ^ i) := by
    rw [Finset.sum_image (fun x _ y _ hxy => Fin.ext hxy)]
  rw [hinj]
  by_cases hsub : Finset.range s.card ⊆ s.image Fin.val
  · exact Finset.sum_le_sum_of_subset hsub
  · have hnot : ¬ (s.image Fin.val ⊆ Finset.range s.card) := by
      intro hle
      have hcard_eq : (s.image Fin.val).card = (Finset.range s.card).card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range]
      exact hsub (Finset.eq_of_subset_of_card_le hle (by omega) ▸ subset_rfl)
    rw [Finset.not_subset] at hnot
    rcases hnot with ⟨i, hi_mem, hi_not⟩
    simp only [Finset.mem_range, not_lt] at hi_not
    have hpow : 2 ^ s.card ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi_not
    have hsingle : 2 ^ i ≤ (s.image Fin.val).sum (fun j => 2 ^ j) :=
      Finset.single_le_sum (f := fun j => 2 ^ j) (fun _ _ => Nat.zero_le _) hi_mem
    have hgeom := sum_pow_two_range_eq s.card
    omega

private lemma exists_max_diff {n : Nat} {a b : FixBS n} (hne : a ≠ b) :
    ∃ m : Fin n, a.get m ≠ b.get m ∧ ∀ x : Fin n, m.val < x.val → a.get x = b.get x := by
  let diff := Finset.univ.filter (fun x : Fin n => a.get x ≠ b.get x)
  have hne_diff : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    apply FixBS.ext
    intro x
    by_contra hget
    have hx : x ∈ diff := by simp [diff, hget]
    rw [hemp] at hx
    exact Finset.notMem_empty x hx
  refine ⟨diff.max' hne_diff, ?_, ?_⟩
  · have hm := Finset.max'_mem diff hne_diff
    simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    exact hm
  · intro x hgt
    by_contra hget
    have hx : x ∈ diff := by simp [diff, hget]
    have hle := Finset.le_max' diff x hx
    exact absurd hgt (not_lt.mpr hle)

private lemma toNatVal_lt_of_max_diff {n : Nat} {a b : FixBS n} (m : Fin n)
    (ha : a.get m = false) (hb : b.get m = true)
    (hhi : ∀ x : Fin n, m.val < x.val → a.get x = b.get x) :
    a.toNatVal < b.toNatVal := by
  unfold toNatVal
  have ha_split : a.toFinset =
      (a.toFinset.filter (fun x => x.val < m.val)) ∪
      (a.toFinset.filter (fun x => m.val < x.val)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases hlt : x.val < m.val
      · exact Or.inl ⟨hx, hlt⟩
      · by_cases heq : x.val = m.val
        · exfalso
          have hxm : x = m := Fin.ext heq
          subst hxm
          simp only [mem_toFinset] at hx
          rw [ha] at hx
          cases hx
        · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj_a : Disjoint (a.toFinset.filter (fun x => x.val < m.val))
      (a.toFinset.filter (fun x => m.val < x.val)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    omega
  have hhi_eq : a.toFinset.filter (fun x => m.val < x.val) =
      b.toFinset.filter (fun x => m.val < x.val) := by
    ext x
    simp only [Finset.mem_filter, mem_toFinset]
    exact ⟨fun ⟨hx, hgt⟩ => ⟨hhi x hgt ▸ hx, hgt⟩, fun ⟨hx, hgt⟩ => ⟨(hhi x hgt).symm ▸ hx, hgt⟩⟩
  have hsub_b : insert m (b.toFinset.filter (fun x => m.val < x.val)) ⊆ b.toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hx, _⟩
    · simp [hb]
    · exact hx
  have hnotmem_b : m ∉ b.toFinset.filter (fun x => m.val < x.val) := by simp
  have hlo_lt : (a.toFinset.filter (fun x => x.val < m.val)).sum (fun x => 2 ^ x.val) < 2 ^ m.val :=
    sum_pow_two_lt m.val _ (fun x hx => (Finset.mem_filter.mp hx).2)
  have hge_b : 2 ^ m.val + (b.toFinset.filter (fun x => m.val < x.val)).sum (fun x => 2 ^ x.val) ≤
      b.toFinset.sum (fun x => 2 ^ x.val) := by
    calc 2 ^ m.val + (b.toFinset.filter (fun x => m.val < x.val)).sum (fun x => 2 ^ x.val)
        = (insert m (b.toFinset.filter (fun x => m.val < x.val))).sum (fun x => 2 ^ x.val) := by
          rw [Finset.sum_insert hnotmem_b]
      _ ≤ b.toFinset.sum (fun x => 2 ^ x.val) := Finset.sum_le_sum_of_subset hsub_b
  rw [ha_split, Finset.sum_union hdisj_a, hhi_eq]
  omega

private lemma findMovableBitAux_none {n : Nat} (bs : FixBS n) (idx count : Nat)
    (hres : findMovableBitAux bs idx count = none) :
    ∀ j, idx ≤ j → (hj : j + 1 < n) → bs.get ⟨j, by omega⟩ = true →
      bs.get ⟨j + 1, hj⟩ = true := by
  unfold findMovableBitAux at hres
  by_cases h : idx + 1 < n
  · simp only [h, ↓reduceDIte] at hres
    cases hget : bs.get ⟨idx, by omega⟩ with
    | true =>
      simp only [hget, ↓reduceIte] at hres
      cases hnext : bs.get ⟨idx + 1, h⟩ with
      | false =>
        simp only [hnext, Bool.not_false, ↓reduceIte, reduceCtorEq] at hres
      | true =>
        simp only [hnext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        intro j hle hj hgj
        by_cases heq : j = idx
        · subst heq; exact hnext
        · exact findMovableBitAux_none bs (idx + 1) (count + 1) hres j (by omega) hj hgj
    | false =>
      simp only [hget, Bool.false_eq_true, ↓reduceIte] at hres
      intro j hle hj hgj
      by_cases heq : j = idx
      · subst heq; rw [hget] at hgj; cases hgj
      · exact findMovableBitAux_none bs (idx + 1) count hres j (by omega) hj hgj
  · intro j hle hj _
    omega
termination_by n - idx

private lemma findMovableBitAux_min {n : Nat} (bs : FixBS n) (idx count p c : Nat)
    (hres : findMovableBitAux bs idx count = some (p, c)) :
    ∀ j, idx ≤ j → j < p → (hj : j + 1 < n) → bs.get ⟨j, by omega⟩ = true →
      bs.get ⟨j + 1, hj⟩ = true := by
  unfold findMovableBitAux at hres
  by_cases h : idx + 1 < n
  · simp only [h, ↓reduceDIte] at hres
    cases hget : bs.get ⟨idx, by omega⟩ with
    | true =>
      simp only [hget, ↓reduceIte] at hres
      cases hnext : bs.get ⟨idx + 1, h⟩ with
      | false =>
        simp only [hnext, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
        rcases hres with ⟨rfl, rfl⟩
        intro j hle hlt _ _
        omega
      | true =>
        simp only [hnext, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        intro j hle hlt hj hgj
        by_cases heq : j = idx
        · subst heq; exact hnext
        · exact findMovableBitAux_min bs (idx + 1) (count + 1) p c hres j (by omega) hlt hj hgj
    | false =>
      simp only [hget, Bool.false_eq_true, ↓reduceIte] at hres
      intro j hle hlt hj hgj
      by_cases heq : j = idx
      · subst heq; rw [hget] at hgj; cases hgj
      · exact findMovableBitAux_min bs (idx + 1) count p c hres j (by omega) hlt hj hgj
  · simp only [h, ↓reduceDIte, reduceCtorEq] at hres
termination_by n - idx

private lemma exists_movable_lt {n : Nat} (bs : FixBS n) (q m : Nat) (hqm : q < m) (hm : m < n)
    (hq : bs.get ⟨q, by omega⟩ = true) (hm0 : bs.get ⟨m, hm⟩ = false) :
    ∃ (p : Nat) (_ : p < m), bs.get ⟨p, by omega⟩ = true ∧ bs.get ⟨p + 1, by omega⟩ = false := by
  cases hnext : bs.get ⟨q + 1, by omega⟩ with
  | false => exact ⟨q, hqm, hq, hnext⟩
  | true =>
    have hlt : q + 1 < m := by
      by_contra hge
      have heq : (⟨q + 1, by omega⟩ : Fin n) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
      rw [heq, hm0] at hnext
      cases hnext
    exact exists_movable_lt bs (q + 1) m hlt hm hnext hm0
termination_by m - q

private lemma mem_choicesAux_of_le {n : Nat} (a b : FixBS n)
    (hcard : b.card = a.card) (hle : a.toNatVal ≤ b.toNatVal) :
    b ∈ choicesAux a := by
  unfold choicesAux
  rw [List.mem_cons]
  by_cases heq : a = b
  · exact Or.inl heq.symm
  · right
    rcases exists_max_diff heq with ⟨m, hdiff, hhi⟩
    have ha_m : a.get m = false ∧ b.get m = true := by
      cases ha : a.get m <;> cases hb : b.get m
      · exact absurd (ha.trans hb.symm) hdiff
      · exact ⟨rfl, rfl⟩
      · exfalso
        have hlt := toNatVal_lt_of_max_diff m hb ha (fun x hx => (hhi x hx).symm)
        omega
      · exact absurd (ha.trans hb.symm) hdiff
    rcases ha_m with ⟨ha_m, hb_m⟩
    have hex_q : ∃ q : Fin n, q.val < m.val ∧ a.get q = true := by
      by_contra hno
      push Not at hno
      have hsub : a.toFinset ⊆ b.toFinset.erase m := by
        intro x hx
        simp only [Finset.mem_erase, mem_toFinset] at hx ⊢
        by_cases hlt : x.val < m.val
        · exact absurd hx (hno x hlt)
        · by_cases hxm : x = m
          · subst hxm; rw [ha_m] at hx; cases hx
          · have hgt : m.val < x.val := by
              have : x.val ≠ m.val := fun h => hxm (Fin.ext h)
              omega
            exact ⟨hxm, hhi x hgt ▸ hx⟩
      have hlt_card : a.toFinset.card < b.toFinset.card := by
        calc a.toFinset.card
            ≤ (b.toFinset.erase m).card := Finset.card_le_card hsub
          _ < b.toFinset.card := Finset.card_erase_lt_of_mem (by simp [hb_m])
      rw [card_eq, card_eq] at hcard
      omega
    rcases hex_q with ⟨q, hqm, hq⟩
    rcases exists_movable_lt a q m.val hqm m.isLt hq ha_m with ⟨p', hp'm, hp'1, hp'0⟩
    split
    · rename_i hnone
      exfalso
      unfold nextChoice at hnone
      cases hf : findMovableBitAux a 0 0 with
      | none =>
        have := findMovableBitAux_none a 0 0 hf p' (Nat.zero_le _) (by omega) hp'1
        rw [hp'0] at this
        cases this
      | some pc =>
        rcases pc with ⟨p, c⟩
        have hspec := findMovableBitAux_spec a 0 0 p c (by simp) hf
        rcases hspec with ⟨hp, _, _, _⟩
        simp [hf, hp] at hnone
    · rename_i a' hnext
      have hlt_val := a.toNatVal_nextChoice a' hnext
      have hbound := a'.toNatVal_lt
      have hcard' : b.card = a'.card := by rw [card_nextChoice a a' hnext, hcard]
      have hle' : a'.toNatVal ≤ b.toNatVal := by
        unfold nextChoice at hnext
        cases hf : findMovableBitAux a 0 0 with
        | none => simp [hf] at hnext
        | some pc =>
          rcases pc with ⟨p, c⟩
          have hspec := findMovableBitAux_spec a 0 0 p c (by simp) hf
          rcases hspec with ⟨hp, _, _, hc⟩
          simp only [hf, hp, ↓reduceDIte, Option.some.injEq] at hnext
          subst hnext
          have hp_le : p ≤ p' := by
            by_contra hgt
            have :=
              findMovableBitAux_min a 0 0 p c hf p' (Nat.zero_le _) (by omega) (by omega) hp'1
            rw [hp'0] at this
            cases this
          by_cases hlt_pm : p + 1 < m.val
          · have ha'_m :
                (((a.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c).get m = false := by
              have hne_m : m ≠ ⟨p + 1, hp⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hc_le : c ≤ p := by
                rw [hc]
                calc (a.toFinset.filter (fun x => x.val < p)).card
                    ≤ (Finset.univ.filter (fun x : Fin n => x.val < p)).card :=
                      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
                  _ = (Finset.range p).card := by
                      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
                      · intro x hx
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                        simpa using hx
                      · intro x1 _ x2 _ heq; exact Fin.ext heq
                      · intro j hj; simp only [Finset.mem_range] at hj
                        exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
                  _ = p := Finset.card_range p
              have h1 : c ≤ m.val := by omega
              simp [ha_m, h1, hne_m]
            have hhi' : ∀ x : Fin n, m.val < x.val →
                (((a.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c).get x = b.get x := by
              intro x hgt
              have hne_x : x ≠ ⟨p + 1, hp⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hc_le : c ≤ p := by
                rw [hc]
                calc (a.toFinset.filter (fun x => x.val < p)).card
                    ≤ (Finset.univ.filter (fun x : Fin n => x.val < p)).card :=
                      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
                  _ = (Finset.range p).card := by
                      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
                      · intro x hx
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                        simpa using hx
                      · intro x1 _ x2 _ heq; exact Fin.ext heq
                      · intro j hj; simp only [Finset.mem_range] at hj
                        exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
                  _ = p := Finset.card_range p
              simp only [get_setRange, get_set, get_clearRange]
              have h1 : ¬ x.val < c := by omega
              have h2 : ¬ x.val ≤ p := by omega
              simp [hne_x, h1, h2, hhi x hgt]
            exact Nat.le_of_lt (toNatVal_lt_of_max_diff m ha'_m hb_m hhi')
          · have heq_pm : p + 1 = m.val := by omega
            have hc_le : c ≤ p := by
              rw [hc]
              calc (a.toFinset.filter (fun x => x.val < p)).card
                  ≤ (Finset.univ.filter (fun x : Fin n => x.val < p)).card :=
                    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
                _ = (Finset.range p).card := by
                    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
                    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                      simpa using hx
                    · intro x1 _ x2 _ heq; exact Fin.ext heq
                    · intro j hj; simp only [Finset.mem_range] at hj
                      exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
                _ = p := Finset.card_range p
            let a' := ((a.clearRange 0 (p + 1)).set ⟨p + 1, hp⟩).setRange 0 c
            have hge_eq : a'.toFinset.filter (fun x => m.val ≤ x.val) =
                b.toFinset.filter (fun x => m.val ≤ x.val) := by
              ext x
              simp only [Finset.mem_filter, mem_toFinset]
              constructor
              · rintro ⟨hx, hge⟩
                refine ⟨?_, hge⟩
                by_cases hxm : x = m
                · subst hxm; exact hb_m
                · have hgt : m.val < x.val := by
                    have : x.val ≠ m.val := fun h => hxm (Fin.ext h)
                    omega
                  have hne_x : x ≠ ⟨p + 1, hp⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp only [a', get_setRange, get_set, get_clearRange, Bool.or_eq_true,
                    Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
                    decide_eq_false_iff_not] at hx
                  rcases hx with (h | ⟨ha_x, _⟩) | hlt
                  · exact absurd h hne_x
                  · exact hhi x hgt ▸ ha_x
                  · omega
              · rintro ⟨hx, hge⟩
                refine ⟨?_, hge⟩
                by_cases hxm : x = m
                · subst hxm
                  have hxm' : x = ⟨p + 1, hp⟩ := Fin.ext heq_pm.symm
                  simp [a', hxm', get_setRange, get_set]
                · have hgt : m.val < x.val := by
                    have : x.val ≠ m.val := fun h => hxm (Fin.ext h)
                    omega
                  have ha_x : a.get x = true := (hhi x hgt).symm ▸ hx
                  have hnot : ¬ x.val < p + 1 := by omega
                  simp [a', get_setRange, get_set, get_clearRange, ha_x, hnot]
            have ha'_lo : a'.toFinset.filter (fun x => x.val < m.val) =
                Finset.univ.filter (fun x : Fin n => x.val < c) := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_toFinset]
              constructor
              · rintro ⟨hx, hlt⟩
                have hne_x : x ≠ ⟨p + 1, hp⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                simp only [a', get_setRange, get_set, get_clearRange] at hx
                have h2 : 0 ≤ x.val ∧ x.val < p + 1 := by omega
                simpa [h2, hne_x] using hx
              · intro hlt
                refine ⟨?_, by omega⟩
                simp only [a', get_setRange]
                have h1 : 0 ≤ x.val ∧ x.val < c := by omega
                simp [h1]
            have hcard_lo : (b.toFinset.filter (fun x => x.val < m.val)).card = c := by
              have hsplit_card : ∀ s : Finset (Fin n), s.card =
                  (s.filter (fun x => x.val < m.val)).card +
                  (s.filter (fun x => m.val ≤ x.val)).card := by
                intro s
                rw [← Finset.card_union_of_disjoint]
                · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
                  by_cases h : x.val < m.val
                  · simp [h, not_le.mpr h]
                  · simp [h, not_lt.mp h]
                · rw [Finset.disjoint_left]; intro x h1 h2
                  simp only [Finset.mem_filter] at h1 h2; omega
              have hsplit_a' := hsplit_card a'.toFinset
              have hsplit_b := hsplit_card b.toFinset
              have hcard_c : (Finset.univ.filter (fun x : Fin n => x.val < c)).card = c := by
                have hbij : (Finset.univ.filter (fun x : Fin n => x.val < c)).card =
                    (Finset.range c).card := by
                  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
                  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                    simpa using hx
                  · intro x1 _ x2 _ heq; exact Fin.ext heq
                  · intro j hj; simp only [Finset.mem_range] at hj
                    exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
                rw [hbij, Finset.card_range]
              rw [card_eq, card_eq] at hcard'
              change b.toFinset.card = a'.toFinset.card at hcard'
              rw [hge_eq, ha'_lo, hcard_c] at hsplit_a'
              omega
            have hsum_lo :
                (a'.toFinset.filter (fun x => x.val < m.val)).sum (fun x => 2 ^ x.val) ≤
                  (b.toFinset.filter (fun x => x.val < m.val)).sum (fun x => 2 ^ x.val) := by
              have heq_range :
                  (a'.toFinset.filter (fun x => x.val < m.val)).sum (fun x => 2 ^ x.val) =
                    (Finset.range c).sum (fun i => 2 ^ i) := by
                rw [ha'_lo]
                refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
                · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  simpa using hx
                · intro x1 _ x2 _ heq; exact Fin.ext heq
                · intro j hj; simp only [Finset.mem_range] at hj
                  exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
                · intro _ _; rfl
              rw [heq_range, ← hcard_lo]
              exact sum_pow_two_range_le _
            unfold toNatVal
            have hsum_a' : a'.toFinset.sum (fun x => 2 ^ x.val) =
                (a'.toFinset.filter (fun x => x.val < m.val)).sum (fun x => 2 ^ x.val) +
                (a'.toFinset.filter (fun x => m.val ≤ x.val)).sum (fun x => 2 ^ x.val) := by
              have := Finset.sum_filter_add_sum_filter_not a'.toFinset
                (fun x => x.val < m.val) (fun x => 2 ^ x.val)
              simpa [not_lt] using this.symm
            have hsum_b : b.toFinset.sum (fun x => 2 ^ x.val) =
                (b.toFinset.filter (fun x => x.val < m.val)).sum (fun x => 2 ^ x.val) +
                (b.toFinset.filter (fun x => m.val ≤ x.val)).sum (fun x => 2 ^ x.val) := by
              have := Finset.sum_filter_add_sum_filter_not b.toFinset
                (fun x => x.val < m.val) (fun x => 2 ^ x.val)
              simpa [not_lt] using this.symm
            rw [hsum_a', hsum_b, hge_eq]
            omega
      exact mem_choicesAux_of_le a' b hcard' hle'
termination_by 2 ^ n - a.toNatVal
decreasing_by
  omega

lemma mem_choices_iff {n k : Nat} {bs : FixBS n} :
    bs ∈ choices n k ↔ bs.card = k := by
  constructor
  · exact card_of_mem_choices
  · intro hcard
    have hkn : k ≤ n := by
      rw [← hcard, card_eq]
      calc bs.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    unfold choices
    rw [ite_eq_left hkn]
    have hcard_eq : bs.card = (fixedFirst n k).card := by
      rw [hcard, card_fixedFirst, Nat.min_eq_left hkn]
    have hle : (fixedFirst n k).toNatVal ≤ bs.toNatVal := by
      unfold toNatVal
      have heq_range : (fixedFirst n k).toFinset.sum (fun x => 2 ^ x.val) =
          (Finset.range k).sum (fun i => 2 ^ i) := by
        rw [toFinset_fixedFirst]
        refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simpa using hx
        · intro x1 _ x2 _ heq; exact Fin.ext heq
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
        · intro _ _; rfl
      rw [heq_range, ← hcard, card_eq]
      exact sum_pow_two_range_le bs.toFinset
    exact mem_choicesAux_of_le (fixedFirst n k) bs hcard_eq hle

lemma length_choices (n k : Nat) : (choices n k).length = Nat.choose n k := by
  have hnodup := choices_nodup n k
  have hlen : (choices n k).length = (choices n k).toFinset.card :=
    (List.toFinset_card_of_nodup hnodup).symm
  rw [hlen]
  have hbij : (choices n k).toFinset.card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun bs _ => bs.toFinset) ?_ ?_ ?_
    · intro bs hbs
      rw [List.mem_toFinset, mem_choices_iff, card_eq] at hbs
      simp [Finset.mem_powersetCard, hbs]
    · intro bs1 _ bs2 _ heq
      apply FixBS.ext
      intro i
      have := congrArg (i ∈ ·) heq
      simpa [mem_toFinset] using this
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hex : ∃ bs : FixBS n, bs.toFinset = s := by
        clear hs
        induction s using Finset.induction_on with
        | empty => exact ⟨empty n, toFinset_empty n⟩
        | insert x s' _ ih =>
          rcases ih with ⟨bs, hbs⟩
          exact ⟨bs.set x, by rw [toFinset_set, hbs]⟩
      rcases hex with ⟨bs, hbs⟩
      refine ⟨bs, ?_, hbs⟩
      rw [List.mem_toFinset, mem_choices_iff, card_eq, hbs]
      exact hs.2
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

end FixBS
