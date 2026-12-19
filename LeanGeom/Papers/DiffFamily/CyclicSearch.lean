import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cyclic Search Pruning Optimizations

Formalization of the arithmetic pruning bounds used in the cyclic difference family
backtracking solver (`BibdFinder7Test`).

## Main theorems
- `DiffFamily.Cyclic.cyclic_mirror_ne`: in a full cyclic block, `b₂ ≠ b₁ + v - b_{k-1}`.
- `DiffFamily.Cyclic.cyclic_mirror_bound`: choosing the lex-smaller of a full block and its
  mirror forces `b_{k-1} < v - b₂ + b₁`.
- `DiffFamily.Cyclic.sum_smallest_le_sum`: the sum of the `r` smallest elements of `A` is
  `≤` the sum of any `r`-element subset of `A`.
- `DiffFamily.Cyclic.minMidSpace_le_gap`: `minMidSpace ≤ y_r - el` when the `r` consecutive
  gaps above `el` are distinct unused differences.
- `DiffFamily.Cyclic.cyclic_idx2_upper_bound`: `el < (v + b₁ + 1 - minMidSpace) / 2` at `idx = 2`.
- `DiffFamily.Cyclic.cyclic_general_upper_bound`: `el ≤ lastEl - minMidSpace` for `idx > 2`.
- `DiffFamily.Cyclic.cyclic_lookahead_bound`: survivor count lower bound justifying
  `hasClearOutsideOrShifted`.
-/

namespace DiffFamily.Cyclic

/-- Cyclic difference `(a - b) mod v` for `a, b < v`. -/
def cycDiff (v a b : ℕ) : ℕ :=
  if b ≤ a then a - b else a + v - b

/-- A strictly increasing `k`-tuple `b` in `[0, v)` has distinct cyclic differences. -/
def HasDistinctCycDiffs (v : ℕ) {k : ℕ} (b : Fin k → ℕ) : Prop :=
  ∀ i j i' j' : Fin k, i ≠ j → i' ≠ j' →
    cycDiff v (b j) (b i) = cycDiff v (b j') (b i') → i = i' ∧ j = j'

section MirrorBound

/-- In a full cyclic block with `b₀ = 0`, `b₂` cannot equal `b₁ + v - b_{k-1}`, because
`(0, 2)` and `(k - 1, 1)` would yield the same cyclic difference. -/
theorem cyclic_mirror_ne {v k : ℕ} (hk : 3 ≤ k) {b : Fin k → ℕ}
    (hb0 : b ⟨0, by omega⟩ = 0)
    (hmono : StrictMono b)
    (hdist : HasDistinctCycDiffs v b) :
    b ⟨2, by omega⟩ ≠ b ⟨1, by omega⟩ + v - b ⟨k - 1, by omega⟩ := by
  intro heq
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  have h1lt : b i1 < b iLast := hmono (by change 1 < k - 1; omega)
  have hd1 : cycDiff v (b i2) (b i0) = b i2 := by
    simp only [cycDiff, i0, hb0, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hd2 : cycDiff v (b i1) (b iLast) = b i1 + v - b iLast := by
    simp only [cycDiff, not_le.mpr h1lt, ↓reduceIte]
  have hdiffEq : cycDiff v (b i2) (b i0) = cycDiff v (b i1) (b iLast) := by
    rw [hd1, hd2, heq]
  have ⟨h0last, _⟩ := hdist i0 i2 iLast i1
    (by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega)
    (by intro h; have := congrArg Fin.val h; dsimp [iLast, i1] at this; omega)
    hdiffEq
  have := congrArg Fin.val h0last
  dsimp [i0, iLast] at this
  omega

/-- Choosing the lex-smaller of a full cyclic block and its mirror (`b₂ ≤ b₁ + v - b_{k-1}`)
strictly bounds the last element: `b_{k-1} < v - b₂ + b₁`. -/
theorem cyclic_mirror_bound {v k : ℕ} (hk : 3 ≤ k) {b : Fin k → ℕ}
    (hb0 : b ⟨0, by omega⟩ = 0)
    (hmono : StrictMono b)
    (hlt : ∀ i, b i < v)
    (hdist : HasDistinctCycDiffs v b)
    (hmir : b ⟨2, by omega⟩ ≤ b ⟨1, by omega⟩ + v - b ⟨k - 1, by omega⟩) :
    b ⟨k - 1, by omega⟩ < v - b ⟨2, by omega⟩ + b ⟨1, by omega⟩ := by
  have hne := cyclic_mirror_ne hk hb0 hmono hdist
  have h12 : b ⟨1, by omega⟩ < b ⟨2, by omega⟩ := hmono (by change 1 < 2; omega)
  have h2v : b ⟨2, by omega⟩ < v := hlt ⟨2, by omega⟩
  have hlastv : b ⟨k - 1, by omega⟩ < v := hlt ⟨k - 1, by omega⟩
  omega

end MirrorBound

section MinMidSpace

/-- The sum of the `r` smallest elements of `A` is `≤` the sum of any `r`-element subset
`S ⊆ A`. -/
theorem sum_smallest_le_sum {A M S : Finset ℕ}
    (hSA : S ⊆ A)
    (hcard : M.card = S.card)
    (hmin : ∀ x ∈ M, ∀ y ∈ A \ M, x ≤ y) :
    ∑ x ∈ M, x ≤ ∑ y ∈ S, y := by
  have hMsplit : ∑ x ∈ M, x = (∑ x ∈ M ∩ S, x) + ∑ x ∈ M \ S, x := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hSsplit : ∑ y ∈ S, y = (∑ y ∈ M ∩ S, y) + ∑ y ∈ S \ M, y := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [hMsplit, hSsplit]
  apply Nat.add_le_add_left
  have hcardDiff : (M \ S).card = (S \ M).card := by
    have h1 : (M ∩ S).card + (M \ S).card = M.card := Finset.card_inter_add_card_sdiff M S
    have h2 : (S ∩ M).card + (S \ M).card = S.card := Finset.card_inter_add_card_sdiff S M
    rw [Finset.inter_comm] at h2
    omega
  by_cases hne : (M \ S).Nonempty
  · let m := (M \ S).max' hne
    have hm_mem : m ∈ M \ S := Finset.max'_mem _ hne
    have hmM : m ∈ M := (Finset.mem_sdiff.mp hm_mem).1
    have hle : ∑ x ∈ M \ S, x ≤ (M \ S).card • m := by
      calc ∑ x ∈ M \ S, x ≤ ∑ _x ∈ M \ S, m :=
            Finset.sum_le_sum (fun x hx => Finset.le_max' _ x hx)
        _ = (M \ S).card • m := Finset.sum_const m
    have hge : (S \ M).card • m ≤ ∑ y ∈ S \ M, y := by
      calc (S \ M).card • m = ∑ _y ∈ S \ M, m := (Finset.sum_const m).symm
        _ ≤ ∑ y ∈ S \ M, y :=
            Finset.sum_le_sum (fun y hy => by
              have ⟨hyS, hyM⟩ := Finset.mem_sdiff.mp hy
              exact hmin m hmM y (Finset.mem_sdiff.mpr ⟨hSA hyS, hyM⟩))
    rw [hcardDiff] at hle
    exact le_trans hle hge
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.card_empty] at hcardDiff
    have hne' : S \ M = ∅ := Finset.card_eq_zero.mp hcardDiff.symm
    rw [hne, hne']

/-- Shrinking the available set `A' ⊆ A` (e.g., after adding `x` to `Δ`) can only
increase the sum of the `r` smallest elements: `s ≤ s'`. -/
theorem sum_smallest_mono {A A' M M' : Finset ℕ} {r : ℕ}
    (hA'A : A' ⊆ A)
    (hM'A' : M' ⊆ A')
    (hMcard : M.card = r)
    (hM'card : M'.card = r)
    (hmin : ∀ x ∈ M, ∀ y ∈ A \ M, x ≤ y) :
    ∑ x ∈ M, x ≤ ∑ y ∈ M', y :=
  sum_smallest_le_sum (hM'A'.trans hA'A) (hMcard.trans hM'card.symm) hmin

/-- Telescoping sum of consecutive gaps of a strictly increasing sequence. -/
lemma sum_consecutive_gaps {r : ℕ} {f : ℕ → ℕ} (hmono : ∀ i < r, f i < f (i + 1)) :
    ∑ i ∈ Finset.range r, (f (i + 1) - f i) = f r - f 0 := by
  induction r with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hmono i (by omega))]
    have h0n : f 0 ≤ f n := by
      clear ih
      induction n with
      | zero => exact le_rfl
      | succ m ihm =>
        exact le_trans (ihm (fun i hi => hmono i (by omega)))
          (le_of_lt (hmono m (by omega)))
    have hn : f n < f (n + 1) := hmono n (by omega)
    omega

/-- If `f 0 < f 1 < ... < f r` has `r` pairwise distinct consecutive gaps all lying in `A`,
then the sum `minMidSpace` of the `r` smallest elements of `A` satisfies
`minMidSpace ≤ f r - f 0`. -/
theorem minMidSpace_le_gap {A M : Finset ℕ} {r : ℕ} {f : ℕ → ℕ}
    (hMcard : M.card = r)
    (hmin : ∀ x ∈ M, ∀ y ∈ A \ M, x ≤ y)
    (hmono : ∀ i < r, f i < f (i + 1))
    (hgapMem : ∀ i < r, f (i + 1) - f i ∈ A)
    (hgapInj : ∀ i < r, ∀ j < r, f (i + 1) - f i = f (j + 1) - f j → i = j) :
    ∑ x ∈ M, x ≤ f r - f 0 := by
  let g : ℕ → ℕ := fun i => f (i + 1) - f i
  let S : Finset ℕ := (Finset.range r).image g
  have hinj : Set.InjOn g (Finset.range r : Set ℕ) := by
    intro i hi j hj heq
    exact hgapInj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) heq
  have hSA : S ⊆ A := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    exact hgapMem i (Finset.mem_range.mp hi)
  have hScard : S.card = r := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsum : ∑ y ∈ S, y = f r - f 0 := by
    rw [Finset.sum_image hinj]
    exact sum_consecutive_gaps hmono
  calc ∑ x ∈ M, x ≤ ∑ y ∈ S, y := sum_smallest_le_sum hSA (hMcard.trans hScard.symm) hmin
    _ = f r - f 0 := hSsum

/-- At `idx = 2`, combining the mirror bound `b_{k-1} < v - el + b₁` with
`minMidSpace ≤ b_{k-1} - el` yields `el < (v + (b₁ + 1) - minMidSpace) / 2`. -/
theorem cyclic_idx2_upper_bound {v b1 el bLast minMidSpace : ℕ}
    (hMir : bLast < v - el + b1)
    (hGap : minMidSpace ≤ bLast - el)
    (hElLt : el ≤ bLast)
    (hElV : el < v) :
    el < (v + (b1 + 1) - minMidSpace) / 2 := by
  omega

/-- For `idx > 2`, combining `b_{k-1} ≤ lastEl` with `minMidSpace ≤ b_{k-1} - el`
yields `el ≤ lastEl - minMidSpace`. -/
theorem cyclic_general_upper_bound {el bLast lastEl minMidSpace : ℕ}
    (hLast : bLast ≤ lastEl)
    (hGap : minMidSpace ≤ bLast - el)
    (hElLt : el ≤ bLast) :
    el ≤ lastEl - minMidSpace := by
  omega

end MinMidSpace

section Lookahead

/-- Lookahead survivor bound (`hasClearOutsideOrShifted`): if `r` strictly increasing
elements `y₀ < ... < y_{r-1}` lie in `(el, limit)`, outside `blackList`, with
`y_j - el ∉ filter`, then the survivor count is at least `r`. -/
theorem cyclic_lookahead_bound {el limit r : ℕ} {blackList filter : Finset ℕ}
    {y : Fin r → ℕ}
    (hmono : StrictMono y)
    (hgt : ∀ j, el < y j)
    (hlt : ∀ j, y j < limit)
    (hbl : ∀ j, y j ∉ blackList)
    (hfl : ∀ j, y j - el ∉ filter) :
    r ≤ ((Finset.Ioo el limit).filter (fun x => x ∉ blackList ∧ x - el ∉ filter)).card := by
  let S : Finset ℕ := Finset.univ.image y
  have hsub : S ⊆ (Finset.Ioo el limit).filter (fun x => x ∉ blackList ∧ x - el ∉ filter) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hgt j, hlt j⟩, hbl j, hfl j⟩
  have hcard : S.card = r := by
    rw [Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  calc r = S.card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

end Lookahead

section CyclicAccept

/-- For `val < el < y < v`, `y` creates a repeated midpoint difference with `(val, el)`
(`cycDiff v y val = cycDiff v el y`) iff `2 * y = el + val + v`. -/
theorem cyclic_midpoint_iff {v val el y : ℕ}
    (hval : val < el) (hy : el < y) (hyv : y < v) :
    cycDiff v y val = cycDiff v el y ↔ 2 * y = el + val + v := by
  have h1 : cycDiff v y val = y - val := by
    simp only [cycDiff, show val ≤ y by omega, ↓reduceIte]
  have h2 : cycDiff v el y = el + v - y := by
    simp only [cycDiff, show ¬(y ≤ el) by omega, ↓reduceIte]
  rw [h1, h2]
  omega

/-- Symmetry of `block[j] + outDiff`: swapping `bi` and `bj` gives the same forbidden
position, justifying `for (int j = i; j < idx; j++)` in `acceptElem`. -/
theorem cyclic_outDiff_symm (v el bi bj : ℕ) :
    bj + (v - el + bi) = bi + (v - el + bj) := by
  omega

/-- Unconditional forward-difference reduction in `ℤ_v`: for any `bi, bj, el, y < v`,
`y - bj ≡ el - bi (mod v)` iff `y - el ≡ bj - bi (mod v)`. Thus every forward forbidden
position `bj + (el - bi) (mod v)` already lies in `el + Δ'`. -/
theorem cyclic_forward_diff_iff {v bi bj el y : ℕ}
    (hbi : bi < v) (hbj : bj < v) (hel : el < v) (hy : y < v) :
    cycDiff v y bj = cycDiff v el bi ↔ cycDiff v y el = cycDiff v bj bi := by
  simp only [cycDiff]
  split_ifs <;> omega

/-- Any `y` with `el < y < v` that conflicts with `el` and an existing element `bi < el`
via `cycDiff v y bj = cycDiff v el bi` (or `cycDiff v y bj = cycDiff v bi el`) is caught
by either `y - el ∈ {bj - bi}` (`or_shifted`), or `y = bj + (v - el + bi)` with `bi ≤ bj`
(by symmetry). -/
theorem cyclic_accept_diff_conflict {v el bi bj y : ℕ}
    (hbi : bi < el) (hbj : bj < el) (hy : el < y) (hyv : y < v) :
    (cycDiff v y bj = cycDiff v el bi → bi < bj ∧ y - el = bj - bi) ∧
    (cycDiff v y bj = cycDiff v bi el → y = bj + (v - el + bi)) := by
  have hybj : cycDiff v y bj = y - bj := by
    simp only [cycDiff, show bj ≤ y by omega, ↓reduceIte]
  have helbi : cycDiff v el bi = el - bi := by
    simp only [cycDiff, show bi ≤ el by omega, ↓reduceIte]
  have hbiel : cycDiff v bi el = bi + v - el := by
    simp only [cycDiff, show ¬(el ≤ bi) by omega, ↓reduceIte]
  rw [hybj, helbi, hbiel]
  constructor <;> intro h <;> omega

end CyclicAccept

section ModularObstruction

/-- If `d ∣ v`, `b < v`, and `a % d ≠ b % d`, then `cycDiff v a b` is not divisible by `d`.
In particular, a block whose elements have pairwise distinct residues mod `d` covers no
nonzero multiples of `d`. -/
theorem not_dvd_cycDiff_of_mod_inj {v d a b : ℕ}
    (hdv : d ∣ v) (hbv : b < v) (hmod : a % d ≠ b % d) :
    ¬ (d ∣ cycDiff v a b) := by
  intro hdvd
  apply hmod
  simp only [cycDiff] at hdvd
  split_ifs at hdvd with hba
  · rcases hdvd with ⟨q, hq⟩
    have ha : a = b + d * q := by omega
    rw [ha, Nat.add_mul_mod_self_left]
  · rcases hdvd with ⟨q, hq⟩
    rcases hdv with ⟨m, rfl⟩
    have ha : a + d * m = b + d * q := by omega
    have h1 : (a + d * m) % d = (b + d * q) % d := congrArg (· % d) ha
    simpa [Nat.add_mul_mod_self_left] using h1

/-- Modular obstruction for unmerged multi-orbit cyclic designs with `n = 0` full blocks:
if `d ∣ v` (`0 < d`), a fixed-point subgroup difference set `H` has `|H| ≤ d - 1`, and
every block `B ∈ ℱ` has pairwise distinct residues mod `d`, then covering all nonzero
multiples of `d` in `[1, v)` forces `v ≤ d * d`.
(For `d = k - 1`, this rules out `v = 27, k = 4`; `v = 64, k = 5`; `v = 125, k = 6`.) -/
theorem multiOrbit_unmerged_obstruction {v d : ℕ} (hd : 0 < d) (hdv : d ∣ v)
    {H : Finset ℕ} {ℱ : Finset (Finset ℕ)}
    (hHcard : H.card ≤ d - 1)
    (hBlt : ∀ B ∈ ℱ, ∀ x ∈ B, x < v)
    (hBmod : ∀ B ∈ ℱ, Set.InjOn (· % d) (B : Set ℕ))
    (hcover : ∀ x, 0 < x → x < v → d ∣ x →
      x ∈ H ∨ ∃ B ∈ ℱ, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ cycDiff v a b = x) :
    v ≤ d * d := by
  rcases hdv with ⟨m, rfl⟩
  have hsub : ((Finset.Ico 1 m).image (d * ·)) ⊆ H := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_Ico] at hi
    have hx0 : 0 < d * i := Nat.mul_pos hd (by omega)
    have hxv : d * i < d * m := Nat.mul_lt_mul_of_pos_left hi.2 hd
    rcases hcover (d * i) hx0 hxv ⟨i, rfl⟩ with hxH | ⟨B, hB, a, ha, b, hb, hab, heq⟩
    · exact hxH
    · exfalso
      have hne : a % d ≠ b % d := fun h => hab (hBmod B hB ha hb h)
      exact not_dvd_cycDiff_of_mod_inj ⟨m, rfl⟩ (hBlt B hB b hb) hne (heq ▸ ⟨i, rfl⟩)
  have hcard : m - 1 ≤ H.card := by
    have hinj : Function.Injective (d * ·) := fun i j h => Nat.eq_of_mul_eq_mul_left hd h
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Nat.card_Ico] at h1
  have hm : m ≤ d := by omega
  exact Nat.mul_le_mul_left d hm

end ModularObstruction

end DiffFamily.Cyclic
