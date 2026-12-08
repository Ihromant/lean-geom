import LeanGeom.Liner.Axioms.Balanced
import Mathlib.Data.Set.Finite.Lattice

/-!
# Injective Subliners in `ℵ₀`-Long Planes (§3.8)

Theorem 3.8.11 (existence of an injective balanced subliner `Y ⊆ X` of cardinality and rank `ℵ₀`
with `|Y|₂ = λ` and `|Y|_κ = ℵ₀` for `κ ≥ 3` in any `ℵ₀`-long plane `X`, via the `2^i 3^j (6k+1)`
inductive sequence), together with Questions 3.8.16–3.8.17.
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Arithmetic encoding `Ω = {2^i * 3^j * (6k + 1) | i < j, k ∈ ℕ}` -/

private def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then v2 ((n + 1) / 2) + 1 else 0

private def v3 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 3 = 0 then v3 ((n + 1) / 3) + 1 else 0

private lemma v2_two_mul {m : ℕ} (hm : m ≠ 0) : v2 (2 * m) = v2 m + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, v2, ← hk]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]

private lemma v2_of_mod_ne_zero {m : ℕ} (hm : m % 2 ≠ 0) : v2 m = 0 := by
  cases m with
  | zero => omega
  | succ k => simp [v2, hm]

private lemma v2_pow_mul (i : ℕ) {m : ℕ} (hm : m % 2 ≠ 0) : v2 (2 ^ i * m) = i := by
  induction i with
  | zero => simpa using v2_of_mod_ne_zero hm
  | succ i ih =>
    have hne : 2 ^ i * m ≠ 0 := by
      have hm0 : m ≠ 0 := by omega
      exact mul_ne_zero (by positivity) hm0
    rw [pow_succ', mul_assoc, v2_two_mul hne, ih]

private lemma v3_three_mul {m : ℕ} (hm : m ≠ 0) : v3 (3 * m) = v3 m + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, 3 * m = k + 1 := ⟨3 * m - 1, by omega⟩
  rw [hk, v3, ← hk]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_cancel_left _ (by omega : 0 < 3)]

private lemma v3_of_mod_ne_zero {m : ℕ} (hm : m % 3 ≠ 0) : v3 m = 0 := by
  cases m with
  | zero => omega
  | succ k => simp [v3, hm]

private lemma v3_pow_mul (j : ℕ) {m : ℕ} (hm : m % 3 ≠ 0) : v3 (3 ^ j * m) = j := by
  induction j with
  | zero => simpa using v3_of_mod_ne_zero hm
  | succ j ih =>
    have hne : 3 ^ j * m ≠ 0 := by
      have hm0 : m ≠ 0 := by omega
      exact mul_ne_zero (by positivity) hm0
    rw [pow_succ', mul_assoc, v3_three_mul hne, ih]

private lemma odd_three_pow_mul (j k : ℕ) : (3 ^ j * (6 * k + 1)) % 2 ≠ 0 := by
  induction j with
  | zero => omega
  | succ j ih => rw [pow_succ', mul_assoc]; omega

private lemma not_dvd3_two_pow_mul (i k : ℕ) : (2 ^ i * (6 * k + 1)) % 3 ≠ 0 := by
  induction i with
  | zero => omega
  | succ i ih => rw [pow_succ', mul_assoc]; omega

private lemma v2_omega (i j k : ℕ) : v2 (2 ^ i * 3 ^ j * (6 * k + 1)) = i := by
  rw [mul_assoc]
  exact v2_pow_mul i (odd_three_pow_mul j k)

private lemma v3_omega (i j k : ℕ) : v3 (2 ^ i * 3 ^ j * (6 * k + 1)) = j := by
  rw [mul_comm (2 ^ i) (3 ^ j), mul_assoc]
  exact v3_pow_mul j (not_dvd3_two_pow_mul i k)

private def inOmega (n : ℕ) : Prop :=
  ∃ i j k : ℕ, i < j ∧ n = 2 ^ i * 3 ^ j * (6 * k + 1)

open Classical in
private noncomputable def pairF (n : ℕ) : ℕ × ℕ :=
  if inOmega n then (v2 n, v3 n) else (0, 1)

private lemma pairF_omega {i j k : ℕ} (hij : i < j) :
    pairF (2 ^ i * 3 ^ j * (6 * k + 1)) = (i, j) := by
  have h : inOmega (2 ^ i * 3 ^ j * (6 * k + 1)) := ⟨i, j, k, hij, rfl⟩
  simp only [pairF, if_pos h, v2_omega, v3_omega]

private lemma lt_three_pow (j : ℕ) : j < 3 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

private lemma lt_of_inOmega {n : ℕ} (hn : inOmega n) :
    (pairF n).1 < (pairF n).2 ∧ (pairF n).2 < n := by
  rcases hn with ⟨i, j, k, hij, rfl⟩
  rw [pairF_omega hij]
  refine ⟨hij, ?_⟩
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
  have h2 : 1 ≤ 6 * k + 1 := by omega
  have h3 : j < 3 ^ j := lt_three_pow j
  calc j < 3 ^ j := h3
    _ = 1 * 3 ^ j * 1 := by ring
    _ ≤ 2 ^ i * 3 ^ j * (6 * k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2

private lemma not_inOmega_two_pow (m : ℕ) : ¬ inOmega (2 ^ m) := by
  rintro ⟨i, j, k, hij, h⟩
  have hj : j = 0 := by
    have h1 := v3_omega i j k
    rw [← h] at h1
    have h2 : v3 (2 ^ m) = 0 := v3_of_mod_ne_zero (by
      simpa using not_dvd3_two_pow_mul m 0)
    omega
  omega

/-! ### Geometric avoidance helpers in `ℵ₀`-long planes -/

/-- In an `ℵ₀`-long plane, for any finite set `S`, there exists a point `z ∉ S`
    lying on no line determined by two distinct points of `S`. -/
lemma exists_not_mem_finset_lines (hInf : IsLong X ℵ₀) (hPlane : IsPlaneLiner X)
    (S : Finset X) :
    ∃ z : X, z ∉ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → z ∉ line x y := by
  classical
  have hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := le_of_eq hPlane.symm
  rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P, hP⟩
  rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L₀, hL₀, _, r, _, hrL₀⟩
  let badPairs : Finset (X × X) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  let hitSet : Set X := {u ∈ L₀ | ∃ p ∈ badPairs, line r u = line p.1 p.2}
  have hhit_fin : hitSet.Finite := by
    have hsub : hitSet ⊆
        ⋃ p ∈ (badPairs : Set (X × X)), {u ∈ L₀ | line r u = line p.1 p.2} := by
      intro u ⟨huL₀, p, hp, heq⟩
      exact mem_biUnion hp ⟨huL₀, heq⟩
    refine Set.Finite.subset (Set.Finite.biUnion badPairs.finite_toSet fun p _ => ?_) hsub
    refine Set.Subsingleton.finite fun u₁ ⟨hu₁, heq₁⟩ u₂ ⟨hu₂, heq₂⟩ => ?_
    by_contra hne
    have hline : line u₁ u₂ = line r u₁ :=
      line_eq_of_mem (refl_right r u₁) (heq₁.symm ▸ heq₂ ▸ refl_right r u₂) hne
    rcases hL₀ with ⟨a, b, _, rfl⟩
    have hL₀eq : line u₁ u₂ = line a b := line_eq_of_mem hu₁ hu₂ hne
    exact hrL₀ (hL₀eq ▸ hline.symm ▸ refl_left r u₁)
  have hL₀_inf : L₀.Infinite := by
    rw [Set.Infinite, ← Cardinal.lt_aleph0_iff_set_finite]
    exact not_lt_of_ge (hInf L₀ hL₀)
  rcases (hL₀_inf.sdiff hhit_fin).nonempty with ⟨u, huL₀, hu_not⟩
  have hru : r ≠ u := fun h => hrL₀ (h ▸ huL₀)
  have hru_ne : ∀ p ∈ badPairs, line r u ≠ line p.1 p.2 := fun p hp heq =>
    hu_not ⟨huL₀, p, hp, heq⟩
  let badPts : Set X :=
    (S : Set X) ∪ ⋃ p ∈ (badPairs : Set (X × X)), (line r u ∩ line p.1 p.2)
  have hbad_fin : badPts.Finite := by
    refine S.finite_toSet.union (Set.Finite.biUnion badPairs.finite_toSet fun p hp => ?_)
    refine Set.Subsingleton.finite fun w₁ ⟨hw₁ru, hw₁p⟩ w₂ ⟨hw₂ru, hw₂p⟩ => ?_
    by_contra hne
    exact hru_ne p hp ((line_eq_of_mem hw₁ru hw₂ru hne).symm.trans (line_eq_of_mem hw₁p hw₂p hne))
  have hru_inf : (line r u).Infinite := by
    rw [Set.Infinite, ← Cardinal.lt_aleph0_iff_set_finite]
    exact not_lt_of_ge (hInf (line r u) ⟨r, u, hru, rfl⟩)
  rcases (hru_inf.sdiff hbad_fin).nonempty with ⟨z, hzru, hz_not⟩
  refine ⟨z, fun hzS => hz_not (Or.inl hzS), fun x hx y hy hxy hzx => ?_⟩
  have hp : (x, y) ∈ badPairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
  exact hz_not (Or.inr (mem_biUnion hp ⟨hzru, hzx⟩))

/-- In an `ℵ₀`-long liner, given `a ≠ b` and a finite set `Z`, there exists a point
    `p ∈ line a b \ Z` avoiding every line `line x y ≠ line a b` with `x, y ∈ Z`. -/
lemma exists_point_on_line_avoiding_finset (hInf : IsLong X ℵ₀)
    {a b : X} (hab : a ≠ b) (Z : Finset X) :
    ∃ p ∈ line a b, p ∉ Z ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → line x y ≠ line a b → p ∉ line x y := by
  classical
  let badPairs : Finset (X × X) :=
    (Z ×ˢ Z).filter (fun q => q.1 ≠ q.2 ∧ line q.1 q.2 ≠ line a b)
  let badPts : Set X := (Z : Set X) ∪ ⋃ q ∈ (badPairs : Set (X × X)), (line a b ∩ line q.1 q.2)
  have hbad_fin : badPts.Finite := by
    refine Z.finite_toSet.union (Set.Finite.biUnion badPairs.finite_toSet fun q hq => ?_)
    have hq_ne : line q.1 q.2 ≠ line a b := (Finset.mem_filter.mp hq).2.2
    refine Set.Subsingleton.finite fun w₁ ⟨hw₁ab, hw₁q⟩ w₂ ⟨hw₂ab, hw₂q⟩ => ?_
    by_contra hne
    exact hq_ne ((line_eq_of_mem hw₁q hw₂q hne).symm.trans (line_eq_of_mem hw₁ab hw₂ab hne))
  have hab_inf : (line a b).Infinite := by
    rw [Set.Infinite, ← Cardinal.lt_aleph0_iff_set_finite]
    exact not_lt_of_ge (hInf (line a b) ⟨a, b, hab, rfl⟩)
  rcases (hab_inf.sdiff hbad_fin).nonempty with ⟨p, hpab, hp_not⟩
  refine ⟨p, hpab, fun hpZ => hp_not (Or.inl hpZ), fun x hx y hy hxy hne hpxy => ?_⟩
  have hq : (x, y) ∈ badPairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy, hne⟩
  exact hp_not (Or.inr (mem_biUnion hq ⟨hpab, hpxy⟩))

/-! ### Theorem 3.8.11 -/

/-- Theorem 3.8.11: In every `ℵ₀`-long plane `X`, for every cardinal `lam ∈ [3, ℵ₀]`,
    there exists an injective balanced subliner `Y ⊆ X` such that:
    (1) `#Y = ℵ₀` and `rank (Set.univ : Set Y) = ℵ₀`;
    (2) `|Y|₂ = lam` and `|Y|_κ = ℵ₀` for every cardinal `κ ≥ 3`. -/
theorem exists_injective_subliner_of_isLong_aleph0_plane
    (hInf : IsLong X ℵ₀) (hPlane : IsPlaneLiner X)
    {lam : Cardinal.{u}} (h3 : (3 : Cardinal.{u}) ≤ lam) (hle : lam ≤ ℵ₀) :
    ∃ Y : Set X,
      IsInjective Y ∧ IsBalanced Y ∧
      #Y = ℵ₀ ∧ rank (Set.univ : Set Y) = ℵ₀ ∧
      IsKBalancedWith Y 2 lam ∧
      (∀ κ : Cardinal.{u}, 3 ≤ κ → IsKBalancedWith Y κ ℵ₀) := by
  classical
  -- Inductive step constructing `y : ℕ → X` via strong recursion
  let step : ∀ n : ℕ, (∀ k < n, X) → X := fun n prev =>
    let Ylt : Finset X := Finset.univ.image (fun k : Fin n => prev k.1 k.2)
    if hn : inOmega n then
      let ij := pairF n
      have hlt := lt_of_inOmega hn
      let yi := prev ij.1 (lt_trans hlt.1 hlt.2)
      let yj := prev ij.2 hlt.2
      if hcond : yi ≠ yj ∧ ((Ylt.filter (fun w => w ∈ line yi yj)).card : Cardinal.{u}) < lam then
        Classical.choose (exists_point_on_line_avoiding_finset hInf hcond.1 Ylt)
      else
        prev 0 (lt_of_le_of_lt (Nat.zero_le _) (lt_trans hlt.1 hlt.2))
    else
      Classical.choose (exists_not_mem_finset_lines hInf hPlane Ylt)
  let y : ℕ → X := WellFounded.fix Nat.lt_wfRel.wf step
  have hy_eq : ∀ n : ℕ, y n = step n (fun k _ => y k) := fun n =>
    WellFounded.fix_eq Nat.lt_wfRel.wf step n
  -- `Ylt n = {y k | k < n}` as a `Finset X`
  let Ylt (n : ℕ) : Finset X := (Finset.range n).image y
  have hYlt_eq : ∀ n : ℕ,
      (Finset.univ.image (fun k : Fin n => y k.1)) = Ylt n := by
    intro n; ext z
    simp only [Ylt, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩⟩
  have hmem_Ylt : ∀ {n : ℕ} {z : X}, z ∈ Ylt n ↔ ∃ k < n, y k = z := by
    intro n z; simp [Ylt]
  -- Unpack the three inductive conditions `(1_n)`, `(2_n)`, `(3_n)`
  have hcond1 : ∀ {n : ℕ}, ¬ inOmega n →
      y n ∉ Ylt n ∧ ∀ a ∈ Ylt n, ∀ b ∈ Ylt n, a ≠ b → y n ∉ line a b := by
    intro n hn
    have heq := hy_eq n
    dsimp only [step] at heq
    rw [dif_neg hn, hYlt_eq n] at heq
    rw [heq]
    exact Classical.choose_spec (exists_not_mem_finset_lines hInf hPlane (Ylt n))
  have hcond2 : ∀ {n : ℕ}, inOmega n →
      y (pairF n).1 ≠ y (pairF n).2 →
      (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card : Cardinal.{u}) <
        lam →
      y n ∈ line (y (pairF n).1) (y (pairF n).2) ∧ y n ∉ Ylt n ∧
        ∀ a ∈ Ylt n, ∀ b ∈ Ylt n, a ≠ b →
          line a b ≠ line (y (pairF n).1) (y (pairF n).2) → y n ∉ line a b := by
    intro n hn hne hcard
    have heq := hy_eq n
    dsimp only [step] at heq
    rw [dif_pos hn, hYlt_eq n] at heq
    have hc : y (pairF n).1 ≠ y (pairF n).2 ∧
        (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card :
          Cardinal.{u}) < lam := ⟨hne, hcard⟩
    rw [dif_pos hc] at heq
    rw [heq]
    exact Classical.choose_spec (exists_point_on_line_avoiding_finset hInf hc.1 (Ylt n))
  have hcond3 : ∀ {n : ℕ}, inOmega n →
      ¬ (y (pairF n).1 ≠ y (pairF n).2 ∧
        (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card :
          Cardinal.{u}) < lam) →
      y n = y 0 := by
    intro n hn hnot
    have heq := hy_eq n
    dsimp only [step] at heq
    rw [dif_pos hn, hYlt_eq n, dif_neg hnot] at heq
    exact heq
  -- Key property: if `y n ≠ y 0` and `n > 0` (or `y n ∉ Ylt n`), then `y n ∉ Ylt n`
  have hy_not_mem_Ylt : ∀ {n : ℕ}, y n ≠ y 0 → y n ∉ Ylt n := by
    intro n hne
    by_cases hn : inOmega n
    · by_cases hc : y (pairF n).1 ≠ y (pairF n).2 ∧
          (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card :
            Cardinal.{u}) < lam
      · exact (hcond2 hn hc.1 hc.2).2.1
      · exact (hne (hcond3 hn hc)).elim
    · exact (hcond1 hn).1
  have hy_inj_ne0 : ∀ {k m : ℕ}, k ≠ m → y k ≠ y 0 → y m ≠ y 0 → y k ≠ y m := by
    intro k m hkm hk0 hm0 heq
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · exact hy_not_mem_Ylt hm0 (hmem_Ylt.mpr ⟨k, hlt, heq⟩)
    · exact hy_not_mem_Ylt hk0 (hmem_Ylt.mpr ⟨m, hgt, heq.symm⟩)
  -- If `y n ∈ line a b` with `a, b ∈ Ylt n`, `a ≠ b`, and `y n ≠ y 0`, then `n ∈ Ω` and `(2_n)` holds
  have hy_on_line_prev : ∀ {n : ℕ} {a b : X}, a ∈ Ylt n → b ∈ Ylt n → a ≠ b →
      y n ∈ line a b → y n ≠ y 0 →
      inOmega n ∧ line a b = line (y (pairF n).1) (y (pairF n).2) ∧
        y (pairF n).1 ≠ y (pairF n).2 ∧
        (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card :
          Cardinal.{u}) < lam := by
    intro n a b ha hb hab hyn hne0
    have hn : inOmega n := by
      by_contra hnot
      exact (hcond1 hnot).2 a ha b hb hab hyn
    by_cases hc : y (pairF n).1 ≠ y (pairF n).2 ∧
        (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card :
          Cardinal.{u}) < lam
    · have h2 := hcond2 hn hc.1 hc.2
      refine ⟨hn, ?_, hc.1, hc.2⟩
      by_contra hline_ne
      exact h2.2.2 a ha b hb hab hline_ne hyn
    · exact (hne0 (hcond3 hn hc)).elim
  -- Define `Y = Set.range y`
  let Y : Set X := Set.range y
  -- `#Y = ℵ₀`
  have hY_card : #Y = ℵ₀ := by
    apply le_antisymm
    · have hY_eq : Y = Set.range (fun n : ULift.{u} ℕ => y n.down) := by
        ext z; simp [Y]
      calc #Y = #(Set.range (fun n : ULift.{u} ℕ => y n.down)) := by rw [hY_eq]
        _ ≤ #(ULift.{u} ℕ) := Cardinal.mk_range_le
        _ = ℵ₀ := Cardinal.mk_denumerable _
    · have hinj : Function.Injective (fun m : ULift.{u} ℕ => y (2 ^ (m.down + 1))) := by
        intro m₁ m₂ h
        have hne0 : ∀ m : ℕ, y (2 ^ (m + 1)) ≠ y 0 := fun m heq =>
          (hcond1 (not_inOmega_two_pow (m + 1))).1
            (hmem_Ylt.mpr ⟨0, by positivity, heq.symm⟩)
        by_contra hne
        have hpow_ne : 2 ^ (m₁.down + 1) ≠ 2 ^ (m₂.down + 1) := fun hp =>
          hne (ULift.ext (by
            have := Nat.pow_right_injective (by omega : 2 ≤ 2) hp
            omega))
        exact hy_inj_ne0 hpow_ne (hne0 m₁.down) (hne0 m₂.down) h
      calc (ℵ₀ : Cardinal.{u}) = #(ULift.{u} ℕ) := (Cardinal.mk_denumerable _).symm
        _ = #(Set.range (fun m : ULift.{u} ℕ => y (2 ^ (m.down + 1)))) :=
            (Cardinal.mk_range_eq _ hinj).symm
        _ ≤ #Y := Cardinal.mk_le_mk_of_subset (by rintro _ ⟨m, rfl⟩; exact ⟨2 ^ (m.down + 1), rfl⟩)
  -- Smallest index `idx z` for `z : Y`
  let idx (z : Y) : ℕ := Nat.find z.2
  have hidx_spec : ∀ z : Y, y (idx z) = z.1 := fun z => Nat.find_spec z.2
  have hidx_min : ∀ z : Y, ∀ k < idx z, y k ≠ z.1 := fun z k hk => Nat.find_min z.2 hk
  have hidx_ne0 : ∀ {z : Y}, 0 < idx z → y (idx z) ≠ y 0 := fun {z} hpos heq =>
    hidx_min z 0 hpos (heq.symm.trans (hidx_spec z))
  -- Claim 3.8.12: `Y` is injective (via Proposition 3.2.9)
  have hY_inj : IsInjective Y := by
    rw [isInjective_iff_no_four_pairwise_concurrent]
    intro L₁ L₂ L₃ L₄ hL₁ hL₂ hL₃ hL₄ h12 h13 h14 h23 h24 h34 h123 h124 h134 h234
    by_contra hnot
    simp only [not_or, Set.not_disjoint_iff] at hnot
    rcases hnot with ⟨⟨p12, hp12_1, hp12_2⟩, ⟨p13, hp13_1, hp13_3⟩, ⟨p14, hp14_1, hp14_4⟩,
      ⟨p23, hp23_2, hp23_3⟩, ⟨p24, hp24_2, hp24_4⟩, ⟨p34, hp34_3, hp34_4⟩⟩
    -- Key contradiction: if `p` is the intersection of two distinct lines `A, B` in `Y`,
    -- and `A` has two other points `a₁, a₂` and `B` has two other points `b₁, b₂` all with
    -- strictly smaller `idx` than `p`, then `hy_on_line_prev` forces `A = B`
    have hcontra : ∀ (A B : Set Y) (_ : IsLine A) (_ : IsLine B) (_ : A ≠ B)
        (p a₁ a₂ b₁ b₂ : Y),
        p ∈ A → a₁ ∈ A → a₂ ∈ A → a₁ ≠ a₂ →
        p ∈ B → b₁ ∈ B → b₂ ∈ B → b₁ ≠ b₂ →
        idx a₁ < idx p → idx a₂ < idx p → idx b₁ < idx p → idx b₂ < idx p → False := by
      intro A B hA hB hAB p a₁ a₂ b₁ b₂ hpA ha₁A ha₂A ha₁₂ hpB hb₁B hb₂B hb₁₂
        hia₁ hia₂ hib₁ hib₂
      have hpos : 0 < idx p := lt_of_le_of_lt (Nat.zero_le _) hia₁
      have hp_ne0 : y (idx p) ≠ y 0 := hidx_ne0 hpos
      have ha₁_lt : a₁.1 ∈ Ylt (idx p) := hmem_Ylt.mpr ⟨idx a₁, hia₁, hidx_spec a₁⟩
      have ha₂_lt : a₂.1 ∈ Ylt (idx p) := hmem_Ylt.mpr ⟨idx a₂, hia₂, hidx_spec a₂⟩
      have hb₁_lt : b₁.1 ∈ Ylt (idx p) := hmem_Ylt.mpr ⟨idx b₁, hib₁, hidx_spec b₁⟩
      have hb₂_lt : b₂.1 ∈ Ylt (idx p) := hmem_Ylt.mpr ⟨idx b₂, hib₂, hidx_spec b₂⟩
      have hp_a : y (idx p) ∈ line a₁.1 a₂.1 := by
        rw [hidx_spec p]
        exact show p ∈ line a₁ a₂ from (hA.line_eq ha₁A ha₂A ha₁₂).symm ▸ hpA
      have hp_b : y (idx p) ∈ line b₁.1 b₂.1 := by
        rw [hidx_spec p]
        exact show p ∈ line b₁ b₂ from (hB.line_eq hb₁B hb₂B hb₁₂).symm ▸ hpB
      have h1 := (hy_on_line_prev ha₁_lt ha₂_lt (fun h => ha₁₂ (Subtype.ext h)) hp_a hp_ne0).2.1
      have h2 := (hy_on_line_prev hb₁_lt hb₂_lt (fun h => hb₁₂ (Subtype.ext h)) hp_b hp_ne0).2.1
      have hline_eq : line a₁.1 a₂.1 = line b₁.1 b₂.1 := h1.trans h2.symm
      have ha₁B : a₁ ∈ B := by
        rw [← hB.line_eq hb₁B hb₂B hb₁₂]
        exact show a₁.1 ∈ line b₁.1 b₂.1 from hline_eq ▸ refl_left a₁.1 a₂.1
      have ha₂B : a₂ ∈ B := by
        rw [← hB.line_eq hb₁B hb₂B hb₁₂]
        exact show a₂.1 ∈ line b₁.1 b₂.1 from hline_eq ▸ refl_right a₁.1 a₂.1
      exact hAB (hA.eq_of_mem_two hB ha₁A ha₂A ha₁B ha₂B ha₁₂)
    -- All 6 intersection points are pairwise distinct
    have hne_12_13 : p12 ≠ p13 := fun h => not_mem_of_inter_eq_empty h123 ⟨hp12_1, hp12_2⟩ (h ▸ hp13_3)
    have hne_12_14 : p12 ≠ p14 := fun h => not_mem_of_inter_eq_empty h124 ⟨hp12_1, hp12_2⟩ (h ▸ hp14_4)
    have hne_12_23 : p12 ≠ p23 := fun h => not_mem_of_inter_eq_empty h123 ⟨hp12_1, hp12_2⟩ (h ▸ hp23_3)
    have hne_12_24 : p12 ≠ p24 := fun h => not_mem_of_inter_eq_empty h124 ⟨hp12_1, hp12_2⟩ (h ▸ hp24_4)
    have hne_13_14 : p13 ≠ p14 := fun h => not_mem_of_inter_eq_empty h134 ⟨hp13_1, hp13_3⟩ (h ▸ hp14_4)
    have hne_13_23 : p13 ≠ p23 := fun h => not_mem_of_inter_eq_empty h123 ⟨hp13_1, h ▸ hp23_2⟩ hp13_3
    have hne_13_34 : p13 ≠ p34 := fun h => not_mem_of_inter_eq_empty h134 ⟨hp13_1, hp13_3⟩ (h ▸ hp34_4)
    have hne_14_24 : p14 ≠ p24 := fun h => not_mem_of_inter_eq_empty h124 ⟨hp14_1, h ▸ hp24_2⟩ hp14_4
    have hne_14_34 : p14 ≠ p34 := fun h => not_mem_of_inter_eq_empty h134 ⟨hp14_1, h ▸ hp34_3⟩ hp14_4
    have hne_23_24 : p23 ≠ p24 := fun h => not_mem_of_inter_eq_empty h234 ⟨hp23_2, hp23_3⟩ (h ▸ hp24_4)
    have hne_23_34 : p23 ≠ p34 := fun h => not_mem_of_inter_eq_empty h234 ⟨hp23_2, hp23_3⟩ (h ▸ hp34_4)
    have hne_24_34 : p24 ≠ p34 := fun h => not_mem_of_inter_eq_empty h234 ⟨hp24_2, h ▸ hp34_3⟩ hp24_4
    have hidx_ne : ∀ {a b : Y}, a ≠ b → idx a ≠ idx b := fun {a b} hab h =>
      hab (Subtype.ext ((hidx_spec a).symm.trans (h ▸ hidx_spec b)))
    let M := max (max (idx p12) (idx p13))
      (max (max (idx p14) (idx p23)) (max (idx p24) (idx p34)))
    have hcases : idx p12 = M ∨ idx p13 = M ∨ idx p14 = M ∨
        idx p23 = M ∨ idx p24 = M ∨ idx p34 = M := by omega
    rcases hcases with hM | hM | hM | hM | hM | hM
    · exact hcontra L₁ L₂ hL₁ hL₂ h12 p12 p13 p14 p23 p24
        hp12_1 hp13_1 hp14_1 hne_13_14 hp12_2 hp23_2 hp24_2 hne_23_24
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_13.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_14.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_23.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_24.symm))
    · exact hcontra L₁ L₃ hL₁ hL₃ h13 p13 p12 p14 p23 p34
        hp13_1 hp12_1 hp14_1 hne_12_14 hp13_3 hp23_3 hp34_3 hne_23_34
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_13))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_13_14.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_13_23.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_13_34.symm))
    · exact hcontra L₁ L₄ hL₁ hL₄ h14 p14 p12 p13 p24 p34
        hp14_1 hp12_1 hp13_1 hne_12_13 hp14_4 hp24_4 hp34_4 hne_24_34
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_14))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_13_14))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_14_24.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_14_34.symm))
    · exact hcontra L₂ L₃ hL₂ hL₃ h23 p23 p12 p24 p13 p34
        hp23_2 hp12_2 hp24_2 hne_12_24 hp23_3 hp13_3 hp34_3 hne_13_34
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_23))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_23_24.symm))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_13_23))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_23_34.symm))
    · exact hcontra L₂ L₄ hL₂ hL₄ h24 p24 p12 p23 p14 p34
        hp24_2 hp12_2 hp23_2 hne_12_23 hp24_4 hp14_4 hp34_4 hne_14_34
        (lt_of_le_of_ne (by omega) (hidx_ne hne_12_24))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_23_24))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_14_24))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_24_34.symm))
    · exact hcontra L₃ L₄ hL₃ hL₄ h34 p34 p13 p23 p14 p24
        hp34_3 hp13_3 hp23_3 hne_13_23 hp34_4 hp14_4 hp24_4 hne_14_24
        (lt_of_le_of_ne (by omega) (hidx_ne hne_13_34))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_23_34))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_14_34))
        (lt_of_le_of_ne (by omega) (hidx_ne hne_24_34))
  -- Claim 3.8.13: `Y` is 2-balanced with `|Y|₂ = lam`
  have hY_bal2 : IsKBalancedWith Y 2 lam := by
    rw [isKBalancedWith_two_iff]
    rintro L ⟨a, b, hab, rfl⟩
    have hline_img : Subtype.val '' (line a b : Set Y) = Y ∩ line a.1 b.1 := by
      ext z; exact ⟨fun ⟨w, hw, h⟩ => h ▸ ⟨w.2, hw⟩, fun ⟨hzY, hz⟩ => ⟨⟨z, hzY⟩, hz, rfl⟩⟩
    rw [← Cardinal.mk_image_eq Subtype.val_injective, hline_img]
    apply le_antisymm
    · -- `#(Y ∩ line a.1 b.1) ≤ lam`
      by_contra hgt; push Not at hgt
      have hlam_fin : lam < ℵ₀ := lt_of_lt_of_le hgt
        (le_trans (Cardinal.mk_le_mk_of_subset inter_subset_left) (le_of_eq hY_card))
      rcases Cardinal.lt_aleph0.mp hlam_fin with ⟨l, hl⟩
      -- Since `#(Y ∩ line a.1 b.1) > l`, there is a finite subset of size `l + 1`, hence some `m`
      -- with `((Ylt (m + 1)).filter (· ∈ line a.1 b.1)).card > l`
      have hex_m : ∃ m : ℕ, l < ((Ylt (m + 1)).filter (fun w => w ∈ line a.1 b.1)).card := by
        by_contra hno; push Not at hno
        have hsub_le : #(Y ∩ line a.1 b.1 : Set X) ≤ (l : Cardinal.{u}) := by
          by_contra hgt'
          push Not at hgt'
          have hcard_ge : ((l + 1 : ℕ) : Cardinal.{u}) ≤ #(Y ∩ line a.1 b.1 : Set X) := by
            simpa only [Nat.cast_add, Nat.cast_one] using
              cardinal_add_one_le_of_lt Cardinal.natCast_lt_aleph0 hgt'
          rcases Cardinal.le_mk_iff_exists_subset.mp hcard_ge with ⟨S, hSsub, hScard⟩
          have hSfin : S.Finite :=
            Cardinal.lt_aleph0_iff_set_finite.mp (hScard ▸ Cardinal.natCast_lt_aleph0)
          let Sf : Finset X := hSfin.toFinset
          have hSf_sub : ∀ z ∈ Sf, z ∈ Y ∧ z ∈ line a.1 b.1 := fun z hz =>
            hSsub (hSfin.mem_toFinset.mp hz)
          have hex_bound : ∀ F : Finset X, (∀ z ∈ F, z ∈ Y) → ∃ M : ℕ, F ⊆ Ylt (M + 1) := by
            intro F hFY
            induction F using Finset.induction_on with
            | empty => exact ⟨0, Finset.empty_subset _⟩
            | insert c s _ ih =>
              rcases ih (fun z hz => hFY z (Finset.mem_insert_of_mem hz)) with ⟨M, hM⟩
              rcases hFY c (Finset.mem_insert_self _ _) with ⟨k, hk⟩
              refine ⟨max M k, Finset.insert_subset ?_ (Finset.Subset.trans hM ?_)⟩
              · exact hmem_Ylt.mpr ⟨k, by omega, hk⟩
              · intro z hz
                rcases hmem_Ylt.mp hz with ⟨r, hr, rfl⟩
                exact hmem_Ylt.mpr ⟨r, by omega, rfl⟩
          rcases hex_bound Sf (fun z hz => (hSf_sub z hz).1) with ⟨M, hM⟩
          have hSf_flt : Sf ⊆ (Ylt (M + 1)).filter (fun w => w ∈ line a.1 b.1) := fun z hz =>
            Finset.mem_filter.mpr ⟨hM hz, (hSf_sub z hz).2⟩
          have hSf_card : Sf.card = l + 1 := by
            have h1 : (Sf.card : Cardinal.{u}) = ((l + 1 : ℕ) : Cardinal.{u}) := by
              rw [← Cardinal.mk_coe_finset, ← hScard]
              exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ => hSfin.mem_toFinset)
            exact_mod_cast h1
          have := le_trans (Finset.card_le_card hSf_flt) (hno M)
          omega
        exact not_lt_of_ge hsub_le (hl ▸ hgt)
      let m := Nat.find hex_m
      have hm_gt : l < ((Ylt (m + 1)).filter (fun w => w ∈ line a.1 b.1)).card := Nat.find_spec hex_m
      have hm_prev : ((Ylt m).filter (fun w => w ∈ line a.1 b.1)).card ≤ l := by
        cases hm : m with
        | zero => simp [Ylt]
        | succ k => exact not_lt.mp (Nat.find_min hex_m (show k < m by omega))
      have hYlt_succ : Ylt (m + 1) = insert (y m) (Ylt m) := by
        simp only [Ylt, Finset.range_add_one, Finset.image_insert]
      have hym_in : y m ∈ line a.1 b.1 := by
        by_contra hnot
        have hflt : (Ylt (m + 1)).filter (fun w => w ∈ line a.1 b.1) =
            (Ylt m).filter (fun w => w ∈ line a.1 b.1) := by
          rw [hYlt_succ, Finset.filter_insert, if_neg hnot]
        rw [hflt] at hm_gt; omega
      have hym_not_prev : y m ∉ Ylt m := by
        intro hmem
        have hflt : (Ylt (m + 1)).filter (fun w => w ∈ line a.1 b.1) =
            (Ylt m).filter (fun w => w ∈ line a.1 b.1) := by
          rw [hYlt_succ, Finset.insert_eq_of_mem hmem]
        rw [hflt] at hm_gt; omega
      have hprev_eq : ((Ylt m).filter (fun w => w ∈ line a.1 b.1)).card = l := by
        have hle1 : ((Ylt (m + 1)).filter (fun w => w ∈ line a.1 b.1)).card ≤
            ((Ylt m).filter (fun w => w ∈ line a.1 b.1)).card + 1 := by
          rw [hYlt_succ, Finset.filter_insert, if_pos hym_in]
          exact Finset.card_insert_le _ _
        omega
      have hl3 : 3 ≤ l := by exact_mod_cast (hl ▸ h3)
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0] at hprev_eq; simp [Ylt] at hprev_eq; omega
      have hym_ne0 : y m ≠ y 0 := fun h => hym_not_prev (hmem_Ylt.mpr ⟨0, hm_pos, h.symm⟩)
      have htwo : ∃ p ∈ (Ylt m).filter (fun w => w ∈ line a.1 b.1),
          ∃ q ∈ (Ylt m).filter (fun w => w ∈ line a.1 b.1), p ≠ q :=
        Finset.one_lt_card.mp (by omega)
      rcases htwo with ⟨p, hp, q, hq, hpq⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_lt, hp_ab⟩
      rcases Finset.mem_filter.mp hq with ⟨hq_lt, hq_ab⟩
      have hpq_eq : line p q = line a.1 b.1 := line_eq_of_mem hp_ab hq_ab hpq
      have hres := hy_on_line_prev hp_lt hq_lt hpq (hpq_eq.symm ▸ hym_in) hym_ne0
      have hlt_l : (((Ylt m).filter (fun w => w ∈ line a.1 b.1)).card : Cardinal.{u}) < lam := by
        rw [← hpq_eq, hres.2.1]; exact hres.2.2.2
      rw [hprev_eq, ← hl] at hlt_l
      exact lt_irrefl _ hlt_l
    · -- `lam ≤ #(Y ∩ line a.1 b.1)`
      by_contra hlt; push Not at hlt
      have hfin : (Y ∩ line a.1 b.1).Finite :=
        Cardinal.lt_aleph0_iff_set_finite.mp (lt_of_lt_of_le hlt hle)
      let Lf : Finset X := hfin.toFinset
      have hex_s : ∃ s : ℕ, Lf ⊆ Ylt s := by
        have hbound : ∀ F : Finset X, (∀ z ∈ F, z ∈ Y) → ∃ s : ℕ, F ⊆ Ylt s := by
          intro F hFY
          induction F using Finset.induction_on with
          | empty => exact ⟨0, Finset.empty_subset _⟩
          | insert c s _ ih =>
            rcases ih (fun z hz => hFY z (Finset.mem_insert_of_mem hz)) with ⟨m, hm⟩
            rcases hFY c (Finset.mem_insert_self _ _) with ⟨k, hk⟩
            refine ⟨max m (k + 1), Finset.insert_subset ?_ (Finset.Subset.trans hm ?_)⟩
            · exact hmem_Ylt.mpr ⟨k, by omega, hk⟩
            · intro z hz
              rcases hmem_Ylt.mp hz with ⟨r, hr, rfl⟩
              exact hmem_Ylt.mpr ⟨r, by omega, rfl⟩
        exact hbound Lf (fun z hz => (hfin.mem_toFinset.mp hz).1)
      rcases hex_s with ⟨s, hs⟩
      have ha_lt : a.1 ∈ Ylt s := hs (hfin.mem_toFinset.mpr ⟨a.2, refl_left a.1 b.1⟩)
      have hb_lt : b.1 ∈ Ylt s := hs (hfin.mem_toFinset.mpr ⟨b.2, refl_right a.1 b.1⟩)
      rcases hmem_Ylt.mp ha_lt with ⟨i₀, hi₀s, hi₀⟩
      rcases hmem_Ylt.mp hb_lt with ⟨j₀, hj₀s, hj₀⟩
      have hij_ne : i₀ ≠ j₀ := fun h => hab (Subtype.ext (hi₀.symm.trans (h ▸ hj₀)))
      let i := min i₀ j₀
      let j := max i₀ j₀
      have hij : i < j := by omega
      have hyij_eq : line (y i) (y j) = line a.1 b.1 := by
        dsimp only [i, j]
        rcases lt_or_gt_of_ne hij_ne with h1 | h2
        · rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1), hi₀, hj₀]
        · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2), hi₀, hj₀, line_comm]
      have hyij_ne : y i ≠ y j := by
        dsimp only [i, j]
        rcases lt_or_gt_of_ne hij_ne with h1 | h2
        · rw [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1), hi₀, hj₀]
          exact fun h => hab (Subtype.ext h)
        · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2), hi₀, hj₀]
          exact fun h => hab (Subtype.ext h.symm)
      let n := 2 ^ i * 3 ^ j * (6 * s + 1)
      have hn_omega : inOmega n := ⟨i, j, s, hij, rfl⟩
      have hns : s < n := by
        have h1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
        have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
        have h3' : 1 ≤ 2 ^ i * 3 ^ j := Nat.mul_le_mul h1 h2
        calc s < 6 * s + 1 := by omega
          _ = 1 * (6 * s + 1) := (Nat.one_mul _).symm
          _ ≤ 2 ^ i * 3 ^ j * (6 * s + 1) := Nat.mul_le_mul h3' le_rfl
      have hflt_sub : ((Ylt n).filter (fun w => w ∈ line (y i) (y j)) : Set X) ⊆
          Y ∩ line a.1 b.1 := fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hw_lt, hw_l⟩
        rcases hmem_Ylt.mp hw_lt with ⟨r, _, rfl⟩
        exact ⟨⟨r, rfl⟩, hyij_eq ▸ hw_l⟩
      have hcard_lt : (((Ylt n).filter (fun w => w ∈ line (y (pairF n).1) (y (pairF n).2))).card :
          Cardinal.{u}) < lam := by
        rw [pairF_omega hij]
        calc (((Ylt n).filter (fun w => w ∈ line (y i) (y j))).card : Cardinal.{u})
            = #((Ylt n).filter (fun w => w ∈ line (y i) (y j)) : Set X) :=
              Cardinal.mk_coe_finset.symm
          _ ≤ #(Y ∩ line a.1 b.1 : Set X) := Cardinal.mk_le_mk_of_subset hflt_sub
          _ < lam := hlt
      have h2 := hcond2 hn_omega (by rw [pairF_omega hij]; exact hyij_ne) hcard_lt
      rw [pairF_omega hij] at h2
      have hyn_Lf : y n ∈ Lf := hfin.mem_toFinset.mpr ⟨⟨n, rfl⟩, hyij_eq ▸ h2.1⟩
      have hyn_lt : y n ∈ Ylt n := by
        rcases hmem_Ylt.mp (hs hyn_Lf) with ⟨r, hrs, hr⟩
        exact hmem_Ylt.mpr ⟨r, lt_trans hrs hns, hr⟩
      exact h2.2.1 hyn_lt
  -- Claim 3.8.14: Every flat `F ⊆ Y` of rank `≥ 3` has `#F = ℵ₀`
  have hY_bal3 : ∀ κ : Cardinal.{u}, 3 ≤ κ → IsKBalancedWith Y κ ℵ₀ := by
    intro κ hκ F hF hFrank
    apply le_antisymm
    · exact le_trans (Cardinal.mk_le_mk_of_subset (subset_univ F))
        (by rw [Cardinal.mk_univ]; exact le_of_eq hY_card)
    · by_contra hlt_inf
      push Not at hlt_inf
      have hFfin : F.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hlt_inf
      have hex_m : ∃ m : ℕ, ∀ z ∈ F, z.1 ∈ Ylt (m + 1) := by
        let Ff : Finset Y := hFfin.toFinset
        have hbound : ∀ G : Finset Y, ∃ m : ℕ, ∀ z ∈ G, z.1 ∈ Ylt (m + 1) := by
          intro G
          induction G using Finset.induction_on with
          | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
          | insert c s _ ih =>
            rcases ih with ⟨m, hm⟩
            rcases c.2 with ⟨k, hk⟩
            refine ⟨max m k, fun z hz => ?_⟩
            rcases Finset.mem_insert.mp hz with rfl | hzs
            · exact hmem_Ylt.mpr ⟨k, by omega, hk⟩
            · rcases hmem_Ylt.mp (hm z hzs) with ⟨r, hr, hr_eq⟩
              exact hmem_Ylt.mpr ⟨r, by omega, hr_eq⟩
        rcases hbound Ff with ⟨m, hm⟩
        exact ⟨m, fun z hz => hm z (hFfin.mem_toFinset.mpr hz)⟩
      let m := Nat.find hex_m
      have hm_sub : ∀ z ∈ F, z.1 ∈ Ylt (m + 1) := Nat.find_spec hex_m
      have hnot_prev : ¬ ∀ z ∈ F, z.1 ∈ Ylt m := by
        cases hm : m with
        | zero =>
          intro h0
          rcases exists_line_and_point_not_mem_of_three_le_rank hF (hFrank.symm ▸ hκ) with
            ⟨_, _, _, z, hzF, _⟩
          have := h0 z hzF; simp [Ylt] at this
        | succ k => exact Nat.find_min hex_m (show k < m by omega)
      push Not at hnot_prev
      rcases hnot_prev with ⟨z₀, hz₀F, hz₀_not⟩
      have hzm : z₀.1 = y m := by
        rcases hmem_Ylt.mp (hm_sub z₀ hz₀F) with ⟨r, hr, hr_eq⟩
        by_cases hrm : r = m
        · exact hr_eq.symm.trans (hrm ▸ rfl)
        · exact (hz₀_not (hmem_Ylt.mpr ⟨r, by omega, hr_eq⟩)).elim
      have hm_pos : 0 < m := by
        by_contra h0; have hm0 : m = 0 := by omega
        have hF_sub1 : F ⊆ {z₀} := fun z hz => by
          rcases hmem_Ylt.mp (hm_sub z hz) with ⟨r, hr, hr_eq⟩
          have hr0 : r = 0 := by omega
          exact Subtype.ext (hr_eq.symm.trans (hr0 ▸ hm0 ▸ hzm.symm))
        have hle1 : rank F ≤ 1 :=
          le_trans (rank_le_mk F) (le_trans (Cardinal.mk_le_mk_of_subset hF_sub1) (by simp))
        exact not_lt_of_ge (le_trans (hFrank.symm ▸ hκ) hle1) (by norm_num)
      have hym_ne0 : y m ≠ y 0 := fun h => hz₀_not (hzm ▸ h ▸ hmem_Ylt.mpr ⟨0, hm_pos, rfl⟩)
      -- Since `rank F ≥ 3`, find two distinct lines `L₁, L₂ ⊆ F` through `z₀`
      rcases exists_line_and_point_not_mem_of_three_le_rank hF (hFrank.symm ▸ hκ) with
        ⟨_, ⟨u, v, huv, rfl⟩, hLF, w, hwF, hwuv⟩
      have htwo_pts : ∃ a ∈ F, ∃ b ∈ F, a ≠ z₀ ∧ b ≠ z₀ ∧ line z₀ a ≠ line z₀ b := by
        have huF : u ∈ F := hLF (refl_left u v)
        have hvF : v ∈ F := hLF (refl_right u v)
        by_cases hzu : z₀ = u
        · subst hzu
          exact ⟨v, hvF, w, hwF, huv.symm, fun h => hwuv (h ▸ refl_left z₀ v),
            fun h => hwuv (h ▸ refl_right z₀ w)⟩
        · by_cases hzv : z₀ = v
          · subst hzv
            exact ⟨u, huF, w, hwF, huv, fun h => hwuv (h ▸ refl_right u z₀),
              fun h => hwuv (line_comm u z₀ ▸ h ▸ refl_right z₀ w)⟩
          · by_cases hzuv : z₀ ∈ line u v
            · exact ⟨u, huF, w, hwF, Ne.symm hzu, fun h => hwuv (h ▸ hzuv), fun h =>
                hwuv (line_eq_of_mem hzuv (refl_left u v) hzu ▸ h ▸ refl_right z₀ w)⟩
            · exact ⟨u, huF, v, hvF, Ne.symm hzu, Ne.symm hzv, fun h => by
                have hv : v ∈ line z₀ u := h ▸ refl_right z₀ v
                have hline : line u v = line z₀ u :=
                  line_eq_of_mem (X := Y) (refl_right z₀ u) hv huv
                exact hzuv (by rw [hline]; exact refl_left z₀ u)⟩
      rcases htwo_pts with ⟨a, haF, b, hbF, haz, hbz, hline_ne⟩
      -- Each of `line z₀ a` and `line z₀ b` has `lam ≥ 3` points, so ≥ 2 points in `Ylt m`
      have htwo_on : ∀ {c : Y}, c ∈ F → c ≠ z₀ →
          ∃ p₁ p₂ : Y, p₁ ∈ line z₀ c ∧ p₂ ∈ line z₀ c ∧ p₁ ≠ p₂ ∧
            p₁.1 ∈ Ylt m ∧ p₂.1 ∈ Ylt m := by
        intro c hcF hcz
        have h3L : (3 : Cardinal.{u}) ≤ #(line z₀ c : Set Y) :=
          le_trans h3 (le_of_eq (hY_bal2.mk_line_pair hcz.symm).symm)
        rcases exists_third_point_of_three_le_mk h3L with ⟨d, hd, hdz, hdc⟩
        have hc_lt : c.1 ∈ Ylt m := by
          rcases hmem_Ylt.mp (hm_sub c hcF) with ⟨r, hr, hr_eq⟩
          by_cases hrm : r = m
          · exact (hcz (Subtype.ext (hr_eq.symm.trans (hrm ▸ hzm.symm)))).elim
          · exact hmem_Ylt.mpr ⟨r, by omega, hr_eq⟩
        have hd_lt : d.1 ∈ Ylt m := by
          rcases hmem_Ylt.mp (hm_sub d (hF z₀ hz₀F c hcF hd)) with ⟨r, hr, hr_eq⟩
          by_cases hrm : r = m
          · exact (hdz (Subtype.ext (hr_eq.symm.trans (hrm ▸ hzm.symm)))).elim
          · exact hmem_Ylt.mpr ⟨r, by omega, hr_eq⟩
        exact ⟨c, d, refl_right z₀ c, hd, hdc.symm, hc_lt, hd_lt⟩
      rcases htwo_on haF haz with ⟨p₁, p₂, hp₁, hp₂, hp₁₂, hp₁_lt, hp₂_lt⟩
      rcases htwo_on hbF hbz with ⟨q₁, q₂, hq₁, hq₂, hq₁₂, hq₁_lt, hq₂_lt⟩
      have hzm_p : y m ∈ line p₁.1 p₂.1 := by
        rw [← hzm]
        exact show z₀ ∈ line p₁ p₂ from (line_eq_of_mem hp₁ hp₂ hp₁₂).symm ▸ refl_left z₀ a
      have hzm_q : y m ∈ line q₁.1 q₂.1 := by
        rw [← hzm]
        exact show z₀ ∈ line q₁ q₂ from (line_eq_of_mem hq₁ hq₂ hq₁₂).symm ▸ refl_left z₀ b
      have h1 := (hy_on_line_prev hp₁_lt hp₂_lt (fun h => hp₁₂ (Subtype.ext h)) hzm_p hym_ne0).2.1
      have h2 := (hy_on_line_prev hq₁_lt hq₂_lt (fun h => hq₁₂ (Subtype.ext h)) hzm_q hym_ne0).2.1
      have heq_X : line p₁.1 p₂.1 = line q₁.1 q₂.1 := h1.trans h2.symm
      exact hline_ne <| (line_eq_of_mem hp₁ hp₂ hp₁₂).symm.trans
        ((show line p₁ p₂ = line q₁ q₂ by
          ext w; exact Set.ext_iff.mp heq_X w.1).trans (line_eq_of_mem hq₁ hq₂ hq₁₂))
  -- Claim 3.8.15: `rank (Set.univ : Set Y) = ℵ₀`
  have hY_rank : rank (Set.univ : Set Y) = ℵ₀ := by
    apply le_antisymm
    · exact le_trans (rank_le_mk _) (by rw [Cardinal.mk_univ]; exact le_of_eq hY_card)
    · by_contra hlt
      push Not at hlt
      rcases exists_set_mk_eq_rank (Set.univ : Set Y) with ⟨B, hBspan, hBmk⟩
      have hBfin : B.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hBmk.symm ▸ hlt)
      have hex_s : ∃ s : ℕ, ∀ b ∈ B, b.1 ∈ Ylt (s + 1) := by
        let Bf : Finset Y := hBfin.toFinset
        have hbound : ∀ G : Finset Y, ∃ s : ℕ, ∀ b ∈ G, b.1 ∈ Ylt (s + 1) := by
          intro G
          induction G using Finset.induction_on with
          | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
          | insert c t _ ih =>
            rcases ih with ⟨s, hs⟩
            rcases c.2 with ⟨k, hk⟩
            refine ⟨max s k, fun b hb => ?_⟩
            rcases Finset.mem_insert.mp hb with rfl | hbt
            · exact hmem_Ylt.mpr ⟨k, by omega, hk⟩
            · rcases hmem_Ylt.mp (hs b hbt) with ⟨r, hr, hr_eq⟩
              exact hmem_Ylt.mpr ⟨r, by omega, hr_eq⟩
        rcases hbound Bf with ⟨s, hs⟩
        exact ⟨s, fun b hb => hs b (hBfin.mem_toFinset.mpr hb)⟩
      rcases hex_s with ⟨s, hsB⟩
      -- Define `H : ℕ → Finset X` with `H n = Ylt (s + 1)` for `n ≤ s`, and for `n > s`:
      -- `H n = insert (y n) (H (n - 1))` if `n ∈ Ω ∧ y n ≠ y 0 ∧ 2 ≤ (H (n - 1) ∩ line y_i y_j).card`
      let H : ℕ → Finset X := fun n =>
        Nat.rec (Ylt (s + 1)) (fun k Hk =>
          if k < s then Ylt (s + 1)
          else
            if inOmega (k + 1) ∧ y (k + 1) ≠ y 0 ∧
                2 ≤ (Hk.filter (fun w => w ∈ line (y (pairF (k + 1)).1) (y (pairF (k + 1)).2))).card
            then insert (y (k + 1)) Hk
            else Hk) n
      have hH_le : ∀ n ≤ s, H n = Ylt (s + 1) := by
        intro n hn
        induction n with
        | zero => rfl
        | succ k _ =>
          change (if k < s then Ylt (s + 1) else _) = Ylt (s + 1)
          simp [Nat.lt_of_succ_le hn]
      have hH_succ : ∀ k ≥ s, H (k + 1) =
          if inOmega (k + 1) ∧ y (k + 1) ≠ y 0 ∧
              2 ≤ ((H k).filter (fun w =>
                w ∈ line (y (pairF (k + 1)).1) (y (pairF (k + 1)).2))).card
          then insert (y (k + 1)) (H k)
          else H k := by
        intro k hk
        change (if k < s then Ylt (s + 1) else _) = _
        simp only [not_lt.mpr hk, ↓reduceIte]
        rfl
      have hH_mono : ∀ {a b : ℕ}, s ≤ a → a ≤ b → H a ⊆ H b := by
        intro a b ha hab
        induction hab with
        | refl => exact Finset.Subset.refl _
        | @step k hak ih =>
          refine Finset.Subset.trans ih ?_
          rw [hH_succ k (le_trans ha hak)]
          split_ifs
          · exact Finset.subset_insert _ _
          · exact Finset.Subset.refl _
      have hH_sub_Y : ∀ n ≥ s, H n ⊆ Ylt (n + 1) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => rw [hH_le s le_rfl]
        | succ k hk ih =>
          rw [hH_succ k hk]
          have hsub : Ylt (k + 1) ⊆ Ylt (k + 2) := fun z hz => by
            rcases hmem_Ylt.mp hz with ⟨r, hr, rfl⟩
            exact hmem_Ylt.mpr ⟨r, by omega, rfl⟩
          split_ifs
          · exact Finset.insert_subset (hmem_Ylt.mpr ⟨k + 1, by omega, rfl⟩)
              (Finset.Subset.trans ih hsub)
          · exact Finset.Subset.trans ih hsub
      have hH_mem_omega : ∀ n ≥ s, ∀ z ∈ H n, z ∈ Ylt (s + 1) ∨ ∃ r : ℕ, inOmega r ∧ y r = z := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => intro z hz; rw [hH_le s le_rfl] at hz; exact Or.inl hz
        | succ k hk ih =>
          intro z hz
          rw [hH_succ k hk] at hz
          split_ifs at hz with hc
          · rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Or.inr ⟨k + 1, hc.1, rfl⟩
            · exact ih z hz'
          · exact ih z hz
      let HU : Set Y := {w : Y | ∃ n ≥ s, w.1 ∈ H n}
      have hHU_flat : IsFlat HU := by
        by_contra hnot
        unfold IsFlat at hnot; push Not at hnot
        have hex_m : ∃ m : ℕ, s ≤ m ∧
            ∃ x ∈ H m, ∃ z ∈ H m, ∃ w : Y, w.1 ∈ line x z ∧ w ∉ HU := by
          rcases hnot with ⟨a, ⟨ma, hma, ha⟩, b, ⟨mb, hmb, hb⟩, hnot_sub⟩
          rw [Set.not_subset] at hnot_sub
          rcases hnot_sub with ⟨w, hwab, hwHU⟩
          let m := max ma mb
          exact ⟨m, le_trans hma (le_max_left _ _),
            a.1, hH_mono hma (le_max_left _ _) ha,
            b.1, hH_mono hmb (le_max_right _ _) hb, w, hwab, hwHU⟩
        have : DecidablePred (fun n => s ≤ n ∧
            ∃ x ∈ H n, ∃ z ∈ H n, ∃ w : Y, w.1 ∈ line x z ∧ w ∉ HU) := Classical.decPred _
        let m := Nat.find hex_m
        rcases Nat.find_spec hex_m with ⟨hms, x, hxHm, z, hzHm, w, hwxz, hwHU⟩
        have hwx : w.1 ≠ x := fun h => hwHU ⟨m, hms, h ▸ hxHm⟩
        have hwz : w.1 ≠ z := fun h => hwHU ⟨m, hms, h ▸ hzHm⟩
        have hxz : x ≠ z := fun h => by
          rw [h, line_self] at hwxz; exact hwz (mem_singleton_iff.mp hwxz)
        rcases hmem_Ylt.mp (hH_sub_Y m hms hxHm) with ⟨nx, hnx, rfl⟩
        rcases hmem_Ylt.mp (hH_sub_Y m hms hzHm) with ⟨nz, hnz, rfl⟩
        have hnx_ne : nx ≠ nz := fun h => hxz (h ▸ rfl)
        let n₁ := min nx nz
        let l := max nx nz
        have hn₁l : n₁ < l := by omega
        have hl_le : l ≤ m := by omega
        have hyn₁ : y n₁ ∈ H m := by
          dsimp only [n₁]
          rcases lt_or_gt_of_ne hnx_ne with h1 | h2
          · rwa [min_eq_left (le_of_lt h1)]
          · rwa [min_eq_right (le_of_lt h2)]
        have hyl : y l ∈ H m := by
          dsimp only [l]
          rcases lt_or_gt_of_ne hnx_ne with h1 | h2
          · rwa [max_eq_right (le_of_lt h1)]
          · rwa [max_eq_left (le_of_lt h2)]
        have hw_line : w.1 ∈ line (y n₁) (y l) := by
          dsimp only [n₁, l]
          rcases lt_or_gt_of_ne hnx_ne with h1 | h2
          · rwa [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)]
          · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2), line_comm]; exact hwxz
        have hyn₁l_ne : y n₁ ≠ y l := by
          dsimp only [n₁, l]
          rcases lt_or_gt_of_ne hnx_ne with h1 | h2
          · rwa [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1)]
          · rw [min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)]; exact hxz.symm
        let k := idx w
        have hyk : y k = w.1 := hidx_spec w
        have hk_gt_s : s < k := by
          by_contra hle_s
          exact hwHU ⟨s, le_rfl, by rw [hH_le s le_rfl]; exact hmem_Ylt.mpr ⟨k, by omega, hyk⟩⟩
        have hyk_ne0 : y k ≠ y 0 := hidx_ne0 (by omega)
        by_cases hlk : l < k
        · -- `n₁ < l < k`: `k ∈ Ω`, `y k ∈ H k ⊆ HU`, contradiction
          have hres := hy_on_line_prev (hmem_Ylt.mpr ⟨n₁, lt_trans hn₁l hlk, rfl⟩)
            (hmem_Ylt.mpr ⟨l, hlk, rfl⟩) hyn₁l_ne (hyk.symm ▸ hw_line) hyk_ne0
          have hm_lt_k : m < k ∨ k ≤ m := lt_or_ge m k
          -- Actually `y n₁, y l ∈ H (k - 1)`? Wait: `y n₁, y l ∈ H m`, and `l < k`,
          -- what if `m ≥ k`? No, `y n₁, y l ∈ H m` means they entered `H` at or before `l`!
          -- Better: `H r ∩ Ylt (r + 1) = H r`, and any `y j ∈ H m` with `j ≤ r` is in `H r` (if `s ≤ r`)!
          have hH_down : ∀ {a b : ℕ}, s ≤ a → a ≤ b → ∀ j ≤ a, y j ∈ H b → y j ∈ H a := by
            intro a b ha hab j hja hjb
            induction hab with
            | refl => exact hjb
            | @step r har ih =>
              apply ih
              rw [hH_succ r (le_trans ha har)] at hjb
              split_ifs at hjb with hc
              · rcases Finset.mem_insert.mp hjb with heq | hmem
                · exfalso
                  have hj_ne0 : y j ≠ y 0 := by rw [heq]; exact hc.2.1
                  exact hy_inj_ne0 (Nat.ne_of_lt (Nat.lt_succ_of_le (le_trans hja har)))
                    hj_ne0 hc.2.1 heq
                · exact hmem
              · exact hjb
          have hyn₁_prev : y n₁ ∈ H (k - 1) := by
            by_cases hmk : m ≤ k - 1
            · exact hH_mono hms hmk hyn₁
            · exact hH_down (by omega) (by omega) n₁ (by omega) hyn₁
          have hyl_prev : y l ∈ H (k - 1) := by
            by_cases hmk : m ≤ k - 1
            · exact hH_mono hms hmk hyl
            · exact hH_down (by omega) (by omega) l (by omega) hyl
          have hge2 : 2 ≤ ((H (k - 1)).filter (fun t =>
              t ∈ line (y (pairF k).1) (y (pairF k).2))).card := by
            have hsub : ({y n₁, y l} : Finset X) ⊆ (H (k - 1)).filter (fun t =>
                t ∈ line (y (pairF k).1) (y (pairF k).2)) := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hyn₁_prev, hres.2.1 ▸ refl_left (y n₁) (y l)⟩
              · exact Finset.mem_filter.mpr ⟨hyl_prev, hres.2.1 ▸ refl_right (y n₁) (y l)⟩
            rw [← Finset.card_pair hyn₁l_ne]
            exact Finset.card_le_card hsub
          have hyk_Hk : y k ∈ H k := by
            obtain ⟨r, hr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
            rw [hr, hH_succ r (by omega)]
            have hr_eq : r = k - 1 := by omega
            rw [if_pos ⟨hr ▸ hres.1, hr ▸ hyk_ne0, hr ▸ hr_eq ▸ hge2⟩]
            exact Finset.mem_insert_self _ _
          exact hwHU ⟨k, by omega, hyk ▸ hyk_Hk⟩
        · -- `k < l ≤ m`: by minimality of `m`, `l = m` and `y m ∈ H m \ H (m - 1)`
          have hkl : k < l := by
            have hkne : k ≠ l := fun h => hwHU ⟨m, hms, hyk ▸ h ▸ hyl⟩
            omega
          have hms_lt : s < m := by omega
          have hlm : l = m := by
            by_contra hne
            have hlt_m : l ≤ m - 1 := by omega
            have hH_down : ∀ {a b : ℕ}, s ≤ a → a ≤ b → ∀ j ≤ a, y j ∈ H b → y j ∈ H a := by
              intro a b ha hab j hja hjb
              induction hab with
              | refl => exact hjb
              | @step r har ih =>
                apply ih
                rw [hH_succ r (le_trans ha har)] at hjb
                split_ifs at hjb with hc
                · rcases Finset.mem_insert.mp hjb with heq | hmem
                  · exact (hy_not_mem_Ylt hc.2.1
                      (hmem_Ylt.mpr ⟨j, Nat.lt_succ_of_le (le_trans hja har), heq⟩)).elim
                  · exact hmem
                · exact hjb
            exact Nat.find_min hex_m (by omega : m - 1 < m) ⟨by omega,
              y n₁, hH_down (by omega) (by omega) n₁ (by omega) hyn₁,
              y l, hH_down (by omega) (by omega) l hlt_m hyl, w, hw_line, hwHU⟩
          have hym_not_prev : y l ∉ H (l - 1) := fun hmem =>
            Nat.find_min hex_m (by omega : l - 1 < m) ⟨by omega,
              y n₁, (by
                have hH_down : ∀ {a b : ℕ}, s ≤ a → a ≤ b → ∀ j ≤ a, y j ∈ H b → y j ∈ H a := by
                  intro a b ha hab j hja hjb
                  induction hab with
                  | refl => exact hjb
                  | @step r har ih =>
                    apply ih
                    rw [hH_succ r (le_trans ha har)] at hjb
                    split_ifs at hjb with hc
                    · rcases Finset.mem_insert.mp hjb with heq | hmem
                      · exact (hy_not_mem_Ylt hc.2.1
                          (hmem_Ylt.mpr ⟨j, Nat.lt_succ_of_le (le_trans hja har), heq⟩)).elim
                      · exact hmem
                    · exact hjb
                exact hH_down (by omega) (by omega) n₁ (by omega) hyn₁),
              y l, hmem, w, hw_line, hwHU⟩
          obtain ⟨r, hr⟩ : ∃ r, l = r + 1 := ⟨l - 1, by omega⟩
          have hr_eq : r = l - 1 := by omega
          have hyl_in : y (r + 1) ∈ H (r + 1) := by
            rw [← hr, congrArg H hlm]
            exact hyl
          rw [hH_succ r (by omega)] at hyl_in
          have hc : inOmega (r + 1) ∧ y (r + 1) ≠ y 0 ∧
              2 ≤ ((H r).filter (fun t =>
                t ∈ line (y (pairF (r + 1)).1) (y (pairF (r + 1)).2))).card := by
            by_contra hnot
            rw [if_neg hnot, ← hr, hr_eq] at hyl_in
            exact hym_not_prev hyl_in
          have hyl_on_nk : y l ∈ line (y n₁) (y k) :=
            mem_line_right_of_mem (hyk.symm ▸ hw_line) (fun h =>
              hwHU ⟨m, hms, by rw [← hyk, ← h]; exact hyn₁⟩)
          have hres := hy_on_line_prev (hmem_Ylt.mpr ⟨n₁, hn₁l, rfl⟩)
            (hmem_Ylt.mpr ⟨k, hkl, rfl⟩)
            (fun h => hwHU ⟨m, hms, by rw [← hyk, ← h]; exact hyn₁⟩)
            hyl_on_nk (by rw [hr]; exact hc.2.1)
          rcases Finset.one_lt_card.mp (by omega : 1 < ((H r).filter (fun t =>
              t ∈ line (y (pairF (r + 1)).1) (y (pairF (r + 1)).2))).card) with
            ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩
          rcases Finset.mem_filter.mp ha₁ with ⟨ha₁H, ha₁L⟩
          rcases Finset.mem_filter.mp ha₂ with ⟨ha₂H, ha₂L⟩
          have hline_a : line a₁ a₂ = line (y n₁) (y k) :=
            (line_eq_of_mem ha₁L ha₂L ha₁₂).trans (hr ▸ hres.2.1).symm
          exact Nat.find_min hex_m (by omega : r < m) ⟨by omega,
            a₁, ha₁H, a₂, ha₂H, w, hline_a.symm ▸ hyk ▸ refl_right (y n₁) (y k), hwHU⟩
      -- `B ⊆ HU` and `HU` is flat, so `HU = Set.univ`
      have hB_HU : B ⊆ HU := fun b hb => ⟨s, le_rfl, by rw [hH_le s le_rfl]; exact hsB b hb⟩
      have hHU_univ : ∀ w : Y, w ∈ HU := fun w =>
        flatHull_minimal hHU_flat hB_HU (hBspan (mem_univ w))
      -- Contradiction: `y (2 ^ (s + 1)) ∉ HU`
      let m₀ := 2 ^ (s + 1)
      have hm₀_gt : s < m₀ :=
        lt_trans (Nat.lt_succ_self s) Nat.lt_two_pow_self
      rcases hHU_univ ⟨y m₀, m₀, rfl⟩ with ⟨n, hns, hmem⟩
      rcases hH_mem_omega n hns (y m₀) hmem with hYs | ⟨r, hr_omega, hr_eq⟩
      · rcases hmem_Ylt.mp hYs with ⟨j, hjs, hj⟩
        exact (hcond1 (not_inOmega_two_pow (s + 1))).1 (hmem_Ylt.mpr ⟨j, by omega, hj⟩)
      · have hm₀_ne0 : y m₀ ≠ y 0 := fun h =>
          (hcond1 (not_inOmega_two_pow (s + 1))).1 (hmem_Ylt.mpr ⟨0, by omega, h.symm⟩)
        have hrm₀ : r ≠ m₀ := fun h =>
          not_inOmega_two_pow (s + 1) (by subst h; exact hr_omega)
        exact hy_inj_ne0 hrm₀ (hr_eq.symm ▸ hm₀_ne0) hm₀_ne0 hr_eq
  -- Combine into `IsBalanced Y`
  have hY_bal : IsBalanced Y := by
    intro κ
    by_cases h0 : κ = 0
    · subst h0
      refine ⟨0, fun A _ hrank => ?_⟩
      by_contra hne
      exact rank_ne_zero_of_nonempty (Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hne))
        hrank
    · by_cases h1 : κ = 1
      · subst h1; exact ⟨1, isKBalancedWith_one⟩
      · by_cases h2 : κ = 2
        · subst h2; exact ⟨lam, hY_bal2⟩
        · have h3κ : 3 ≤ κ := by
            by_contra hlt; push Not at hlt
            rcases Cardinal.lt_aleph0.mp (lt_trans hlt (Cardinal.natCast_lt_aleph0 (n := 3))) with
              ⟨m, rfl⟩
            have hm3 : m < 3 := by exact_mod_cast hlt
            have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
            rcases hm_cases with rfl | rfl | rfl
            · exact h0 (by norm_cast)
            · exact h1 (by norm_cast)
            · exact h2 (by norm_cast)
          exact ⟨ℵ₀, hY_bal3 κ h3κ⟩
  exact ⟨Y, hY_inj, hY_bal, hY_card, hY_rank, hY_bal2, hY_bal3⟩

/-! ### Questions 3.8.16–3.8.17 -/

/-- Question 3.8.16: Is a regular liner `X` hyperaffine if for every line `L ⊆ X` and
    point `p ∈ X \ L`, there exists a line `Λ` with `p ∈ Λ ⊆ flatHull (insert p L) \ L`? -/
def Question_3_8_16 : Prop :=
  ∀ (X : Type u) [Liner X], IsRegular X →
    (∀ L : Set X, IsLine L → ∀ p : X, p ∉ L →
      ∃ Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ Λ ⊆ flatHull (insert p L) \ L) →
    IsHyperaffine X

/-- Question 3.8.17: Is a regular ranked liner `X` hyperbolic if for every line `L ⊆ X` and
    point `p ∈ X \ L`, there exist two distinct lines `Λ₁, Λ₂` with
    `p ∈ Λᵢ ⊆ flatHull (insert p L) \ L`? -/
def Question_3_8_17 : Prop :=
  ∀ (X : Type u) [Liner X], IsRegular X → IsRanked X →
    (∀ L : Set X, IsLine L → ∀ p : X, p ∉ L →
      ∃ Λ₁ Λ₂ : Set X, IsLine Λ₁ ∧ IsLine Λ₂ ∧ Λ₁ ≠ Λ₂ ∧
        p ∈ Λ₁ ∧ Λ₁ ⊆ flatHull (insert p L) \ L ∧
        p ∈ Λ₂ ∧ Λ₂ ⊆ flatHull (insert p L) \ L) →
    IsHyperbolic X

end Liner
