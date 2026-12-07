import LeanGeom.Data.FixBS.Basic
import Mathlib.Data.Finset.Card

/-!
# Cardinality Operations for `FixBS`

Population count (`popcount64`), total cardinality (`card`), and suffix cardinality
(`cardFrom`) for fixed-size bitsets, with equivalence proofs to `Finset.card`.
-/

namespace FixBS

private def popcount64Aux (w : UInt64) (acc : Nat) : Nat :=
  if _h : w = 0 then acc
  else popcount64Aux (w >>> 1) (acc + (w &&& 1).toNat)
termination_by w.toNat
decreasing_by
  have hpos : 0 < w.toNat := by
    rcases Nat.eq_zero_or_pos w.toNat with h0 | hpos
    · exfalso; apply _h
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simpa using h0
    · exact hpos
  have hshift : (w >>> 1).toNat = w.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  omega

private lemma popcount64Aux_eq (w : UInt64) (acc : Nat) :
    popcount64Aux w acc = acc + ((Finset.range 64).filter (fun j => w.toNat.testBit j)).card := by
  unfold popcount64Aux
  split_ifs with h
  · subst h
    simp
  · rw [popcount64Aux_eq (w >>> 1) (acc + (w &&& 1).toNat)]
    have hshift : (w >>> 1).toNat = w.toNat / 2 := by
      rw [UInt64.toNat_shiftRight]
      simp [Nat.shiftRight_eq_div_pow]
    have hbit0 : (w &&& 1).toNat = if w.toNat.testBit 0 then 1 else 0 := by
      rw [UInt64.toNat_and]
      simp only [UInt64.toNat_ofNat, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one w.toNat with hmod | hmod <;> simp [hmod]
    let S := (Finset.range 64).filter (fun j => w.toNat.testBit j)
    let S' := (Finset.range 64).filter (fun j => (w >>> 1).toNat.testBit j)
    have hS : S = (if w.toNat.testBit 0 then {0} else ∅) ∪ S'.image (· + 1) := by
      ext x
      cases x with
      | zero =>
        simp only [S, S', Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, true_and,
          Finset.mem_union, Finset.mem_image, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          exists_false, or_false]
        split_ifs <;> simp_all
      | succ y =>
        simp only [S, S', Finset.mem_filter, Finset.mem_range, Finset.mem_union,
          Finset.mem_image, Nat.succ_inj, exists_eq_right, hshift, ← Nat.testBit_succ]
        have h0 : y + 1 ∉ (if w.toNat.testBit 0 then ({0} : Finset Nat) else ∅) := by
          split_ifs <;> simp
        simp only [h0, false_or]
        constructor
        · rintro ⟨hy, htb⟩; exact ⟨by omega, htb⟩
        · rintro ⟨hy, htb⟩
          refine ⟨?_, htb⟩
          by_contra hge
          have h64 : y.succ = 64 := by omega
          have hlt : w.toNat < 2 ^ 64 := w.toBitVec.isLt
          rw [h64, testBit_eq_false_of_lt hlt] at htb
          exact Bool.false_ne_true htb
    have hdisj :
        Disjoint (if w.toNat.testBit 0 then ({0} : Finset Nat) else ∅) (S'.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hx0 : x = 0 := by split_ifs at hx1 <;> simp_all
      subst hx0
      simp at hx2
    have hcard : S.card = (if w.toNat.testBit 0 then 1 else 0) + S'.card := by
      rw [hS, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      split_ifs <;> simp
    change acc + (w &&& 1).toNat + S'.card = acc + S.card
    rw [hbit0, hcard]
    omega
termination_by w.toNat
decreasing_by
  have hpos : 0 < w.toNat := by
    rcases Nat.eq_zero_or_pos w.toNat with h0 | hpos
    · exfalso; apply h
      apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simpa using h0
    · exact hpos
  have hshift : (w >>> 1).toNat = w.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]
    simp [Nat.shiftRight_eq_div_pow]
  omega

private def popcount64 (w : UInt64) : Nat :=
  popcount64Aux w 0

private lemma popcount64_eq (w : UInt64) :
    popcount64 w = ((Finset.range 64).filter (fun j => w.toNat.testBit j)).card := by
  simp [popcount64, popcount64Aux_eq]

private def cardAux (words : Array UInt64) (idx : Nat) (acc : Nat) : Nat :=
  if h : idx < words.size then
    cardAux words (idx + 1) (acc + popcount64 words[idx])
  else
    acc
termination_by words.size - idx

private lemma cardAux_eq {n : Nat} (bs : FixBS n) (idx : Nat) (acc : Nat) :
    cardAux bs.words idx acc = acc + (bs.toFinset.filter (fun x => idx ≤ x.val / 64)).card := by
  unfold cardAux
  split_ifs with h
  · rw [cardAux_eq bs (idx + 1) (acc + popcount64 bs.words[idx])]
    have hsplit : bs.toFinset.filter (fun x => idx ≤ x.val / 64) =
        bs.toFinset.filter (fun x => x.val / 64 = idx) ∪
        bs.toFinset.filter (fun x => idx + 1 ≤ x.val / 64) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hle⟩
        by_cases heq : x.val / 64 = idx
        · exact Or.inl ⟨hx, heq⟩
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, heq⟩ | ⟨hx, hgt⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, by omega⟩
    have hdisj : Disjoint (bs.toFinset.filter (fun x => x.val / 64 = idx))
        (bs.toFinset.filter (fun x => idx + 1 ≤ x.val / 64)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      omega
    have hword :
        popcount64 bs.words[idx] = (bs.toFinset.filter (fun x => x.val / 64 = idx)).card := by
      rw [popcount64_eq]
      symm
      refine Finset.card_bij (fun x _ => x.val % 64) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, mem_toFinset, get_eq_toBitVec,
          BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec] at hx
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (by omega), ?_⟩
        simpa [hx.2] using hx.1
      · intro x1 hx1 x2 hx2 hmod
        simp only [Finset.mem_filter] at hx1 hx2
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        have hlt : idx * 64 + j < n := by
          by_contra hge
          have hdiv : (idx * 64 + j) / 64 = idx := by omega
          have hmod : (idx * 64 + j) % 64 = j := by omega
          have hun := bs.h_unused (idx * 64 + j) (by omega) (by rw [hdiv, ← bs.h_size]; exact h)
          simp only [hdiv, hmod] at hun
          have hbit : (bs.words[idx]).toBitVec[j] = false := by
            rw [← uint64_and_mask_ne_zero _ j hj.1, hun]; rfl
          rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec] at hbit
          rw [hbit] at hj
          exact Bool.false_ne_true hj.2
        refine ⟨⟨idx * 64 + j, hlt⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, mem_toFinset, get_eq_toBitVec,
          BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]
        have hdiv : (idx * 64 + j) / 64 = idx := by omega
        have hmod : (idx * 64 + j) % 64 = j := by omega
        exact ⟨by simpa [hdiv, hmod] using hj.2, hdiv⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ← hword]
    omega
  · have hempty : bs.toFinset.filter (fun x => idx ≤ x.val / 64) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _
      have hlt : x.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt x.isLt
      omega
    rw [hempty, Finset.card_empty, Nat.add_zero]
termination_by bs.words.size - idx

def card {n : Nat} (bs : FixBS n) : Nat :=
  cardAux bs.words 0 0

@[simp]
lemma card_eq {n : Nat} (bs : FixBS n) :
    bs.card = bs.toFinset.card := by
  rw [card, cardAux_eq]
  simp

def cardFrom {n : Nat} (bs : FixBS n) (fromIdx : Nat) : Nat :=
  let idx := fromIdx / 64
  if h : idx < bs.words.size then
    cardAux bs.words (idx + 1) (popcount64 (bs.words[idx] >>> UInt64.ofNat (fromIdx % 64)))
  else
    0

@[simp]
lemma cardFrom_eq {n : Nat} (bs : FixBS n) (fromIdx : Nat) :
    bs.cardFrom fromIdx = (bs.toFinset.filter (fun x => fromIdx ≤ x.val)).card := by
  unfold cardFrom
  dsimp only
  split_ifs with h
  · rw [cardAux_eq bs (fromIdx / 64 + 1)]
    have hsplit : bs.toFinset.filter (fun x => fromIdx ≤ x.val) =
        bs.toFinset.filter (fun x => x.val / 64 = fromIdx / 64 ∧ fromIdx % 64 ≤ x.val % 64) ∪
        bs.toFinset.filter (fun x => fromIdx / 64 + 1 ≤ x.val / 64) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hle⟩
        by_cases heq : x.val / 64 = fromIdx / 64
        · exact Or.inl ⟨hx, heq, by omega⟩
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, heq, hmod⟩ | ⟨hx, hgt⟩)
        · exact ⟨hx, by omega⟩
        · exact ⟨hx, by omega⟩
    have hdisj : Disjoint
        (bs.toFinset.filter (fun x => x.val / 64 = fromIdx / 64 ∧ fromIdx % 64 ≤ x.val % 64))
        (bs.toFinset.filter (fun x => fromIdx / 64 + 1 ≤ x.val / 64)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      omega
    have hshift : (bs.words[fromIdx / 64] >>> UInt64.ofNat (fromIdx % 64)).toNat =
        (bs.words[fromIdx / 64]).toNat >>> (fromIdx % 64) := by
      rw [UInt64.toNat_shiftRight]
      have hmod : (UInt64.ofNat (fromIdx % 64)).toNat % 64 = fromIdx % 64 := by simp
      rw [hmod]
    have hword : popcount64 (bs.words[fromIdx / 64] >>> UInt64.ofNat (fromIdx % 64)) =
        (bs.toFinset.filter
          (fun x => x.val / 64 = fromIdx / 64 ∧ fromIdx % 64 ≤ x.val % 64)).card := by
      rw [popcount64_eq]
      symm
      refine Finset.card_bij (fun x _ => x.val % 64 - fromIdx % 64) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, mem_toFinset, get_eq_toBitVec,
          BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec] at hx
        simp only [Finset.mem_filter, Finset.mem_range, hshift, Nat.testBit_shiftRight]
        refine ⟨by omega, ?_⟩
        have hadd : fromIdx % 64 + (x.val % 64 - fromIdx % 64) = x.val % 64 := by omega
        rw [hadd]
        simpa [hx.2.1] using hx.1
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter] at hx1 hx2
        exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, hshift, Nat.testBit_shiftRight] at hj
        have hsum_lt : fromIdx % 64 + j < 64 := by
          by_contra hge
          have hlt2 : (bs.words[fromIdx / 64]).toNat < 2 ^ (fromIdx % 64 + j) :=
            lt_of_lt_of_le (bs.words[fromIdx / 64]).toBitVec.isLt
              (Nat.pow_le_pow_right (by omega) (by omega))
          rw [testBit_eq_false_of_lt hlt2] at hj
          exact Bool.false_ne_true hj.2
        have hlt_n : fromIdx / 64 * 64 + (fromIdx % 64 + j) < n := by
          by_contra hge
          have hdiv : (fromIdx / 64 * 64 + (fromIdx % 64 + j)) / 64 = fromIdx / 64 := by omega
          have hmod :
              (fromIdx / 64 * 64 + (fromIdx % 64 + j)) % 64 = fromIdx % 64 + j := by omega
          have hun := bs.h_unused (fromIdx / 64 * 64 + (fromIdx % 64 + j)) (by omega)
            (by rw [hdiv, ← bs.h_size]; exact h)
          simp only [hdiv, hmod] at hun
          have hbit : (bs.words[fromIdx / 64]).toBitVec[fromIdx % 64 + j] = false := by
            rw [← uint64_and_mask_ne_zero _ (fromIdx % 64 + j) hsum_lt, hun]; rfl
          rw [BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec] at hbit
          rw [hbit] at hj
          exact Bool.false_ne_true hj.2
        refine ⟨⟨fromIdx / 64 * 64 + (fromIdx % 64 + j), hlt_n⟩, ?_, by dsimp; omega⟩
        simp only [Finset.mem_filter, mem_toFinset, get_eq_toBitVec,
          BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec]
        have hdiv : (fromIdx / 64 * 64 + (fromIdx % 64 + j)) / 64 = fromIdx / 64 := by omega
        have hmod :
            (fromIdx / 64 * 64 + (fromIdx % 64 + j)) % 64 = fromIdx % 64 + j := by omega
        exact ⟨by simpa [hdiv, hmod] using hj.2, hdiv, by omega⟩
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ← hword]
  · symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_filter] at hx
    have hlt : x.val / 64 < bs.words.size := by rw [bs.h_size]; exact wordIndex_lt x.isLt
    omega

end FixBS
