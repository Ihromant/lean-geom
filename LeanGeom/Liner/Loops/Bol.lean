import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.TFAE
import LeanGeom.Liner.Loops.Inversive

/-!
# Bol Magmas and Bol Loops (Chapter 29, §29.4–29.5)

Formalization of Chapter 29, Sections 29.4 and 29.5:
- Def 29.4.1, Prop 29.4.2: left-Bol, right-Bol, Bol magmas and shift characterizations.
- Prop 29.4.3, Prop 29.4.4, Cor 29.4.5: left/right-Bol unital magmas are left/right-alternative.
- Lem 29.4.6, Claim 29.4.7, Thm 29.4.8, Cor 29.4.9: left- and right-Bol unital magmas are
  `ℕ`-associative.
- Prop 29.4.10, Prop 29.4.11: `x^n · (x^m · y) = x^{n+m} · y` and right-Bol mirror.
- Prop 29.5.1, Prop 29.5.2, Cor 29.5.3: left/right-Bol loops are left/right-inversive.
- Thm 29.5.4: 9-way TFAE characterization of Bol loops.
- Thm 29.5.5, Claim 29.5.6, Claim 29.5.7, Cor 29.5.8: `ℤ`-power shift identity and
  `ℤ`-associativity of left-Bol loops.
- Prop 29.5.9, Cor 29.5.10, Cor 29.5.11: weak Lagrange theorem for cyclic subgroups of
  left/right-Bol loops; left-Bol loops of prime order are cyclic groups.
-/

namespace Liner

open scoped Cardinal

section BolMagma

variable {M : Type u}

/-- Mirror (opposite) binary operation `x * y := y · x`. -/
def mirrorOp (op : M → M → M) : M → M → M := fun x y => op y x

lemma isUnitalOp_mirrorOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    IsUnitalOp (mirrorOp op) e :=
  fun x => ⟨(hU x).2, (hU x).1⟩

lemma isQuasigroupOp_mirrorOp {op : M → M → M} (hQ : IsQuasigroupOp op) :
    IsQuasigroupOp (mirrorOp op) :=
  fun a b => ⟨(hQ a b).2, (hQ a b).1⟩

lemma isLoopOp_mirrorOp {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    IsLoopOp (mirrorOp op) e :=
  ⟨isUnitalOp_mirrorOp hL.1, isQuasigroupOp_mirrorOp hL.2⟩

/-- A magma `(M, op)` is left-Bol if `a · (b · (a · x)) = (a · (b · a)) · x` (Def 29.4.1). -/
def IsLeftBolOp (op : M → M → M) : Prop :=
  ∀ a b x : M, op a (op b (op a x)) = op (op a (op b a)) x

/-- A magma `(M, op)` is right-Bol if `((x · a) · b) · a = x · ((a · b) · a)` (Def 29.4.1). -/
def IsRightBolOp (op : M → M → M) : Prop :=
  ∀ x a b : M, op (op (op x a) b) a = op x (op (op a b) a)

/-- A magma `(M, op)` is Bol if it is both left-Bol and right-Bol (Def 29.4.1). -/
def IsBolOp (op : M → M → M) : Prop :=
  IsLeftBolOp op ∧ IsRightBolOp op

lemma isLeftBolOp_mirrorOp_iff (op : M → M → M) :
    IsLeftBolOp (mirrorOp op) ↔ IsRightBolOp op :=
  ⟨fun h x a b => h a b x, fun h a b x => h x a b⟩

lemma isRightBolOp_mirrorOp_iff (op : M → M → M) :
    IsRightBolOp (mirrorOp op) ↔ IsLeftBolOp op :=
  ⟨fun h a b x => h x a b, fun h x a b => h a b x⟩

lemma isBolOp_mirrorOp_iff (op : M → M → M) :
    IsBolOp (mirrorOp op) ↔ IsBolOp op := by
  rw [IsBolOp, IsBolOp, isLeftBolOp_mirrorOp_iff, isRightBolOp_mirrorOp_iff, and_comm]

/-- Proposition 29.4.2 (1): shift characterization of left-Bol magmas. -/
theorem isLeftBolOp_iff_leftShift_comp (op : M → M → M) :
    IsLeftBolOp op ↔
      ∀ a b : M, leftShift op a ∘ leftShift op b ∘ leftShift op a =
        leftShift op (op a (op b a)) :=
  ⟨fun h a b => funext (fun x => h a b x), fun h a b x => congrFun (h a b) x⟩

/-- Proposition 29.4.2 (2): shift characterization of right-Bol magmas. -/
theorem isRightBolOp_iff_rightShift_comp (op : M → M → M) :
    IsRightBolOp op ↔
      ∀ a b : M, rightShift op a ∘ rightShift op b ∘ rightShift op a =
        rightShift op (op (op a b) a) :=
  ⟨fun h a b => funext (fun x => h x a b), fun h x a b => congrFun (h a b) x⟩

/-- Proposition 29.4.3: every left-Bol unital magma is left-alternative. -/
theorem IsLeftBolOp.isLeftAltOp {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hLB : IsLeftBolOp op) : IsLeftAltOp op := by
  intro x y
  calc op (op x x) y = op (op x (op e x)) y := by rw [(hU x).2]
    _ = op x (op e (op x y)) := (hLB x e y).symm
    _ = op x (op x y) := by rw [(hU (op x y)).2]

/-- Proposition 29.4.4: every right-Bol unital magma is right-alternative. -/
theorem IsRightBolOp.isRightAltOp {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hRB : IsRightBolOp op) : IsRightAltOp op := by
  have hLA := IsLeftBolOp.isLeftAltOp (isUnitalOp_mirrorOp hU)
    ((isLeftBolOp_mirrorOp_iff op).mpr hRB)
  intro x y
  exact hLA y x

/-- Corollary 29.4.5: every Bol unital magma is alternative. -/
theorem IsBolOp.isAltOp {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hB : IsBolOp op) : IsAltOp op :=
  ⟨hB.1.isLeftAltOp hU, hB.2.isRightAltOp hU⟩

/-- Lemma 29.4.6 (with Claim 29.4.7): power-associativity criterion in a left-Bol magma. -/
theorem leftBol_natPower_add {op : M → M → M} (hLB : IsLeftBolOp op) (p : ℕ → M)
    (hstep : ∀ n : ℕ, 0 < n → p (n + 1) = op (p n) (p 1))
    (h3 : p 3 = op (p 1) (p 2)) (h4 : p 4 = op (p 2) (p 2)) (h5 : p 5 = op (p 2) (p 3)) :
    ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m) := by
  suffices h : ∀ k : ℕ, ∀ n m : ℕ, 0 < n → 0 < m → n + m = k → op (p n) (p m) = p k by
    intro n m hn hm; exact h (n + m) n m hn hm rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n m hn hm hnm
    by_cases hk3 : k ≤ 3
    · have h2 : p 2 = op (p 1) (p 1) := hstep 1 Nat.one_pos
      rcases (show (n = 1 ∧ m = 1) ∨ (n = 1 ∧ m = 2) ∨ (n = 2 ∧ m = 1) by omega) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← hnm]; exact h2.symm
      · rw [← hnm]; exact h3.symm
      · rw [← hnm]; exact (hstep 2 (by omega)).symm
    · have hk4 : 4 ≤ k := by omega
      -- Claim 29.4.7: `p k = op (p 1) (p (k - 1))`
      have hclaim : p k = op (p 1) (p (k - 1)) := by
        have hk1 : k = (k - 1) + 1 := by omega
        have hkm1 : p (k - 1) = op (p 1) (op (p (k - 3)) (p 1)) := by
          have h1 : op (p (k - 3)) (p 1) = p (k - 2) := ih (k - 2) (by omega) (k - 3) 1
            (by omega) Nat.one_pos (by omega)
          rw [h1]
          exact (ih (k - 1) (by omega) 1 (k - 2) Nat.one_pos (by omega) (by omega)).symm
        calc p k = p ((k - 1) + 1) := by rw [← hk1]
          _ = op (p (k - 1)) (p 1) := hstep (k - 1) (by omega)
          _ = op (op (p 1) (op (p (k - 3)) (p 1))) (p 1) := by rw [hkm1]
          _ = op (p 1) (op (p (k - 3)) (op (p 1) (p 1))) := (hLB (p 1) (p (k - 3)) (p 1)).symm
          _ = op (p 1) (op (p (k - 3)) (p 2)) := by rw [← hstep 1 Nat.one_pos]
          _ = op (p 1) (p (k - 1)) := by
              rw [ih (k - 1) (by omega) (k - 3) 2 (by omega) (by omega) (by omega)]
      by_cases hn1 : n = 1
      · subst hn1
        have hm1 : m = k - 1 := by omega
        rw [hm1]; exact hclaim.symm
      · by_cases hn2 : n = 2
        · subst hn2
          by_cases hm2 : m = 2
          · subst hm2; rw [← hnm]; exact h4.symm
          · by_cases hm3 : m = 3
            · subst hm3; rw [← hnm]; exact h5.symm
            · have hm4 : 4 ≤ m := by omega
              have h1 : p m = op (p (m - 3)) (op (p 2) (p 1)) := by
                rw [← hstep 2 (by omega)]
                exact (ih m (by omega) (m - 3) 3 (by omega) (by omega) (by omega)).symm
              calc op (p 2) (p m)
                  = op (p 2) (op (p (m - 3)) (op (p 2) (p 1))) := by rw [h1]
                _ = op (op (p 2) (op (p (m - 3)) (p 2))) (p 1) := hLB (p 2) (p (m - 3)) (p 1)
                _ = op (op (p 2) (p (m - 1))) (p 1) := by
                    rw [ih (m - 1) (by omega) (m - 3) 2 (by omega) (by omega) (by omega)]
                _ = op (p (m + 1)) (p 1) := by
                    rw [ih (m + 1) (by omega) 2 (m - 1) (by omega) (by omega) (by omega)]
                _ = p (m + 2) := (hstep (m + 1) (by omega)).symm
                _ = p k := by congr 1; omega
        · have hn3 : 3 ≤ n := by omega
          have hpn : p n = op (p 1) (op (p (n - 2)) (p 1)) := by
            rw [ih (n - 1) (by omega) (n - 2) 1 (by omega) Nat.one_pos (by omega)]
            exact (ih n (by omega) 1 (n - 1) Nat.one_pos (by omega) (by omega)).symm
          calc op (p n) (p m)
              = op (op (p 1) (op (p (n - 2)) (p 1))) (p m) := by rw [hpn]
            _ = op (p 1) (op (p (n - 2)) (op (p 1) (p m))) := (hLB (p 1) (p (n - 2)) (p m)).symm
            _ = op (p 1) (op (p (n - 2)) (p (1 + m))) := by
                rw [ih (1 + m) (by omega) 1 m Nat.one_pos hm rfl]
            _ = op (p 1) (p (k - 1)) := by
                rw [ih (k - 1) (by omega) (n - 2) (1 + m) (by omega) (by omega) (by omega)]
            _ = p k := hclaim.symm

/-- Theorem 29.4.8: every left-Bol unital magma is `ℕ`-associative. -/
theorem IsLeftBolOp.isNatAssocOp {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hLB : IsLeftBolOp op) : IsNatAssocOp op := by
  intro x
  let p : ℕ → M := Nat.rec e (fun _ acc => op acc x)
  have hp0 : p 0 = e := rfl
  have hp1 : p 1 = x := (hU x).2
  have hstep : ∀ n : ℕ, 0 < n → p (n + 1) = op (p n) (p 1) := fun n _ => by
    change op (p n) x = op (p n) (p 1); rw [hp1]
  have hp2 : p 2 = op x x := by change op (p 1) x = op x x; rw [hp1]
  have h3 : p 3 = op (p 1) (p 2) := by
    change op (p 2) x = op (p 1) (p 2)
    rw [hp1, hp2]
    calc op (op x x) x = op (op x (op e x)) x := by rw [(hU x).2]
      _ = op x (op e (op x x)) := (hLB x e x).symm
      _ = op x (op x x) := by rw [(hU (op x x)).2]
  have h4 : p 4 = op (p 2) (p 2) := by
    change op (p 3) x = op (p 2) (p 2)
    have h3' : p 3 = op x (op x x) := by rw [h3, hp1, hp2]
    rw [h3', hp2]
    calc op (op x (op x x)) x = op x (op x (op x x)) := (hLB x x x).symm
      _ = op x (op e (op x (op x x))) := by rw [(hU _).2]
      _ = op (op x (op e x)) (op x x) := hLB x e (op x x)
      _ = op (op x x) (op x x) := by rw [(hU x).2]
  have h5 : p 5 = op (p 2) (p 3) := by
    change op (p 4) x = op (p 2) (p 3)
    have h3' : p 3 = op (p 2) x := rfl
    rw [h4, h3']
    calc op (op (p 2) (p 2)) x = op (op (p 2) (op e (p 2))) x := by rw [(hU (p 2)).2]
      _ = op (p 2) (op e (op (p 2) x)) := (hLB (p 2) e x).symm
      _ = op (p 2) (op (p 2) x) := by rw [(hU _).2]
  exact ⟨p, hp1, leftBol_natPower_add hLB p hstep h3 h4 h5⟩

/-- Corollary 29.4.9: every right-Bol unital magma is `ℕ`-associative. -/
theorem IsRightBolOp.isNatAssocOp {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hRB : IsRightBolOp op) : IsNatAssocOp op := by
  have hN := IsLeftBolOp.isNatAssocOp (isUnitalOp_mirrorOp hU)
    ((isLeftBolOp_mirrorOp_iff op).mpr hRB)
  intro x
  rcases hN x with ⟨p, hp1, hpm⟩
  exact ⟨p, hp1, fun n m hn hm => by rw [Nat.add_comm]; exact hpm m n hm hn⟩

/-- Proposition 29.4.10: in a left-Bol unital magma, `x^n · (x^m · y) = x^{n+m} · y` for
all `y` and `n, m > 0`. -/
theorem leftBol_natPower_shift {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hLB : IsLeftBolOp op) {p : ℕ → M}
    (hpm : ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)) :
    ∀ (y : M) (n m : ℕ), 0 < n → 0 < m → op (p n) (op (p m) y) = op (p (n + m)) y := by
  -- Extend `p` by setting `q 0 = e`, `q (n + 1) = p (n + 1)`.
  let q : ℕ → M := fun n => if n = 0 then e else p n
  have hq0 : q 0 = e := rfl
  have hq_pos : ∀ n : ℕ, 0 < n → q n = p n := fun n hn => ite_eq_right (by omega)
  have hqm : ∀ n m : ℕ, op (q n) (q m) = q (n + m) := by
    intro n m
    by_cases hn : n = 0
    · subst hn; simp [hq0, (hU _).2]
    · by_cases hm : m = 0
      · subst hm; simp [hq0, (hU _).1]
      · rw [hq_pos n (by omega), hq_pos m (by omega), hq_pos (n + m) (by omega)]
        exact hpm n m (by omega) (by omega)
  suffices h : ∀ k : ℕ, ∀ (y : M) (n m : ℕ), n + m = k →
      op (q n) (op (q m) y) = op (q (n + m)) y by
    intro y n m hn hm
    have := h (n + m) y n m rfl
    rwa [hq_pos n hn, hq_pos m hm, hq_pos (n + m) (by omega)] at this
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y n m hnm
    by_cases hn0 : n = 0
    · subst hn0; simp [hq0, (hU _).2]
    · by_cases hm0 : m = 0
      · subst hm0; simp [hq0, (hU _).2]
      · by_cases hle : n ≤ m
        · have hmn : m - n + n = m := by omega
          calc op (q n) (op (q m) y)
              = op (q n) (op (op (q (m - n)) (q n)) y) := by rw [hqm (m - n) n, hmn]
            _ = op (q n) (op (q (m - n)) (op (q n) y)) := by
                rw [ih m (by omega) y (m - n) n hmn, hqm (m - n) n]
            _ = op (op (q n) (op (q (m - n)) (q n))) y := hLB (q n) (q (m - n)) y
            _ = op (q (n + m)) y := by rw [hqm (m - n) n, hmn, hqm n m]
        · have hn2 : 2 ≤ n := by omega
          calc op (q n) (op (q m) y)
              = op (op (q 1) (op (q (n - 2)) (q 1))) (op (q m) y) := by
                  rw [hqm (n - 2) 1, hqm 1 (n - 2 + 1), show 1 + (n - 2 + 1) = n by omega]
            _ = op (q 1) (op (q (n - 2)) (op (q 1) (op (q m) y))) :=
                  (hLB (q 1) (q (n - 2)) (op (q m) y)).symm
            _ = op (q 1) (op (q (n - 2)) (op (q (1 + m)) y)) := by
                  rw [ih (1 + m) (by omega) y 1 m rfl]
            _ = op (q 1) (op (q (n + m - 1)) y) := by
                  rw [ih (n - 2 + (1 + m)) (by omega) y (n - 2) (1 + m) rfl,
                    show n - 2 + (1 + m) = n + m - 1 by omega]
            _ = op (q 1) (op (op (q (n + m - 2)) (q 1)) y) := by
                  rw [hqm (n + m - 2) 1, show n + m - 2 + 1 = n + m - 1 by omega]
            _ = op (q 1) (op (q (n + m - 2)) (op (q 1) y)) := by
                  rw [ih (n + m - 1) (by omega) y (n + m - 2) 1 (by omega), hqm (n + m - 2) 1]
            _ = op (op (q 1) (op (q (n + m - 2)) (q 1))) y := hLB (q 1) (q (n + m - 2)) y
            _ = op (q (n + m)) y := by
                  rw [hqm (n + m - 2) 1, hqm 1 (n + m - 2 + 1),
                    show 1 + (n + m - 2 + 1) = n + m by omega]

/-- Proposition 29.4.11: in a right-Bol unital magma, `(y · x^n) · x^m = y · x^{n+m}` for
all `y` and `n, m > 0`. -/
theorem rightBol_natPower_shift {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hRB : IsRightBolOp op) {p : ℕ → M}
    (hpm : ∀ n m : ℕ, 0 < n → 0 < m → op (p n) (p m) = p (n + m)) :
    ∀ (y : M) (n m : ℕ), 0 < n → 0 < m → op (op y (p n)) (p m) = op y (p (n + m)) := by
  have h := leftBol_natPower_shift (isUnitalOp_mirrorOp hU) ((isLeftBolOp_mirrorOp_iff op).mpr hRB)
    (p := p) (fun n m hn hm => by rw [Nat.add_comm]; exact hpm m n hm hn)
  intro y n m hn hm
  rw [Nat.add_comm]
  exact h y m n hm hn

end BolMagma

section BolLoop

variable {M : Type u}

/-- Proposition 29.5.1: every left-Bol loop is left-inversive. -/
theorem IsLeftBolOp.isLeftInversiveOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLB : IsLeftBolOp op) : IsLeftInversiveOp op := by
  intro a
  rcases (hL.2 a e).2.exists with ⟨b, hba⟩
  refine ⟨b, fun x => ?_⟩
  have h1 : op a (op b (op a x)) = op a x := by
    rw [hLB a b x, hba, (hL.1 a).1]
  exact (hL.2 a (op a x)).1.unique h1 rfl

/-- Proposition 29.5.2: every right-Bol loop is right-inversive. -/
theorem IsRightBolOp.isRightInversiveOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hRB : IsRightBolOp op) : IsRightInversiveOp op := by
  have hLI := IsLeftBolOp.isLeftInversiveOp (isLoopOp_mirrorOp hL)
    ((isLeftBolOp_mirrorOp_iff op).mpr hRB)
  intro a
  rcases hLI a with ⟨b, hb⟩
  exact ⟨b, hb⟩

/-- Corollary 29.5.3: every Bol loop is inversive. -/
theorem IsBolOp.isInversiveOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hB : IsBolOp op) : IsInversiveOp op :=
  (isInversiveOp_iff_left_and_right hL.1).mpr
    ⟨hB.1.isLeftInversiveOp hL, hB.2.isRightInversiveOp hL⟩

/-- Helper for Theorem 29.5.4: `(4) ⇒ (6)` (right-inversive + left-Bol ⇒ flexible). -/
private lemma isFlexibleOp_of_isRightInversiveOp_isLeftBolOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hRI : IsRightInversiveOp op) (hLB : IsLeftBolOp op) :
    IsFlexibleOp op := by
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inr hRI))
  intro x y
  have h1 : op (op (op x y) x) (twoSidedInv hUI x) = op (op x (op y x)) (twoSidedInv hUI x) := by
    calc op (op (op x y) x) (twoSidedInv hUI x)
        = op x y := rightInversive_twoSidedInv hL hRI hUI x (op x y)
      _ = op x (op y e) := by rw [(hL.1 y).1]
      _ = op x (op y (op x (twoSidedInv hUI x))) := by rw [mul_twoSidedInv hUI x]
      _ = op (op x (op y x)) (twoSidedInv hUI x) := hLB x y (twoSidedInv hUI x)
  exact (hL.2 (twoSidedInv hUI x) _).2.unique h1 rfl

/-- Helper for Theorem 29.5.4: `(6) ⇒ (2)` (flexible + left-Bol ⇒ inversive). -/
private lemma isInversiveOp_of_isFlexibleOp_isLeftBolOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hF : IsFlexibleOp op) (hLB : IsLeftBolOp op) :
    IsInversiveOp op := by
  have hLI : IsLeftInversiveOp op := hLB.isLeftInversiveOp hL
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLI))
  have hRI : IsRightInversiveOp op := by
    intro x
    refine ⟨twoSidedInv hUI x, fun z => ?_⟩
    rcases (hL.2 x z).1.exists with ⟨y, hxy⟩
    calc op (op z x) (twoSidedInv hUI x)
        = op (op (op x y) x) (twoSidedInv hUI x) := by rw [hxy]
      _ = op (op x (op y x)) (twoSidedInv hUI x) := by rw [hF x y]
      _ = op x (op y (op x (twoSidedInv hUI x))) := (hLB x y (twoSidedInv hUI x)).symm
      _ = op x (op y e) := by rw [mul_twoSidedInv hUI x]
      _ = op x y := by rw [(hL.1 y).1]
      _ = z := hxy
  exact (isInversiveOp_iff_left_and_right hL.1).mpr ⟨hLI, hRI⟩

/-- Helper for Theorem 29.5.4: `(8) ⇒ (1)` (reversive + left-Bol ⇒ Bol). -/
private lemma isBolOp_of_isReversiveOp_isLeftBolOp {op : M → M → M} {e : M}
    (hR : IsReversiveOp op e) (hLB : IsLeftBolOp op) : IsBolOp op := by
  rcases hR with ⟨hUI, hrev⟩
  refine ⟨hLB, fun z x y => ?_⟩
  let inv := twoSidedInv hUI
  have hrev' : ∀ a b, inv (op a b) = op (inv b) (inv a) := hrev
  have hinv2 : ∀ a, inv (inv a) = a := twoSidedInv_twoSidedInv hUI
  calc op (op (op z x) y) x
      = inv (inv (op (op (op z x) y) x)) := (hinv2 _).symm
    _ = inv (op (inv x) (op (inv y) (op (inv x) (inv z)))) := by
          congr 1; rw [hrev', hrev', hrev']
    _ = inv (op (op (inv x) (op (inv y) (inv x))) (inv z)) := by
          rw [hLB (inv x) (inv y) (inv z)]
    _ = op (inv (inv z)) (inv (op (inv x) (op (inv y) (inv x)))) := by rw [hrev']
    _ = op z (op (op x y) x) := by rw [hrev', hrev', hinv2, hinv2, hinv2]

/-- Theorem 29.5.4: 9-way TFAE characterization of Bol loops. -/
theorem bol_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    List.TFAE [
      IsBolOp op,
      IsInversiveOp op ∧ IsLeftBolOp op,
      IsInversiveOp op ∧ IsRightBolOp op,
      IsRightInversiveOp op ∧ IsLeftBolOp op,
      IsLeftInversiveOp op ∧ IsRightBolOp op,
      IsFlexibleOp op ∧ IsLeftBolOp op,
      IsFlexibleOp op ∧ IsRightBolOp op,
      IsReversiveOp op e ∧ IsLeftBolOp op,
      IsReversiveOp op e ∧ IsRightBolOp op
    ] := by
  -- Left cycle: (1) ⇒ (2) ⇒ (4) ⇒ (6) ⇒ (2) ⇒ (8) ⇒ (1)
  have h12 : IsBolOp op → IsInversiveOp op ∧ IsLeftBolOp op :=
    fun h => ⟨h.isInversiveOp hL, h.1⟩
  have h24 : IsInversiveOp op ∧ IsLeftBolOp op → IsRightInversiveOp op ∧ IsLeftBolOp op :=
    fun ⟨hI, hLB⟩ => ⟨((isInversiveOp_iff_left_and_right hL.1).mp hI).2, hLB⟩
  have h46 : IsRightInversiveOp op ∧ IsLeftBolOp op → IsFlexibleOp op ∧ IsLeftBolOp op :=
    fun ⟨hRI, hLB⟩ => ⟨isFlexibleOp_of_isRightInversiveOp_isLeftBolOp hL hRI hLB, hLB⟩
  have h62 : IsFlexibleOp op ∧ IsLeftBolOp op → IsInversiveOp op ∧ IsLeftBolOp op :=
    fun ⟨hF, hLB⟩ => ⟨isInversiveOp_of_isFlexibleOp_isLeftBolOp hL hF hLB, hLB⟩
  have h28 : IsInversiveOp op ∧ IsLeftBolOp op → IsReversiveOp op e ∧ IsLeftBolOp op :=
    fun ⟨hI, hLB⟩ => ⟨hI.isReversiveOp hL, hLB⟩
  have h81 : IsReversiveOp op e ∧ IsLeftBolOp op → IsBolOp op :=
    fun ⟨hR, hLB⟩ => isBolOp_of_isReversiveOp_isLeftBolOp hR hLB
  -- Mirror helpers for the right cycle
  have hLm := isLoopOp_mirrorOp hL
  have hInv_m : IsInversiveOp (mirrorOp op) ↔ IsInversiveOp op := by
    rw [isInversiveOp_iff_left_and_right hLm.1, isInversiveOp_iff_left_and_right hL.1, and_comm]
    rfl
  have hFlex_m : IsFlexibleOp (mirrorOp op) ↔ IsFlexibleOp op :=
    ⟨fun h x y => (h x y).symm, fun h x y => (h x y).symm⟩
  have hRev_m : IsReversiveOp (mirrorOp op) e ↔ IsReversiveOp op e := by
    constructor
    · rintro ⟨hUI, hrev⟩
      have hUI' : IsUniquelyInvertibleOp op e := fun a => by
        rcases hUI a with ⟨b, ⟨h1, h2⟩, hu⟩
        exact ⟨b, ⟨h2, h1⟩, fun c ⟨hc1, hc2⟩ => hu c ⟨hc2, hc1⟩⟩
      refine ⟨hUI', fun x y => ?_⟩
      have heq : ∀ z, twoSidedInv hUI' z = twoSidedInv hUI z := fun z =>
        twoSidedInv_unique hUI (mul_twoSidedInv hUI' z) (twoSidedInv_mul hUI' z)
      rw [heq (op x y), heq y, heq x]
      exact hrev y x
    · rintro ⟨hUI, hrev⟩
      have hUI' : IsUniquelyInvertibleOp (mirrorOp op) e := fun a => by
        rcases hUI a with ⟨b, ⟨h1, h2⟩, hu⟩
        exact ⟨b, ⟨h2, h1⟩, fun c ⟨hc1, hc2⟩ => hu c ⟨hc2, hc1⟩⟩
      refine ⟨hUI', fun x y => ?_⟩
      have heq : ∀ z, twoSidedInv hUI' z = twoSidedInv hUI z := fun z =>
        twoSidedInv_unique hUI (mul_twoSidedInv hUI' z) (twoSidedInv_mul hUI' z)
      rw [heq (mirrorOp op x y), heq y, heq x]
      exact hrev y x
  have h13 : IsBolOp op → IsInversiveOp op ∧ IsRightBolOp op :=
    fun h => ⟨h.isInversiveOp hL, h.2⟩
  have h35 : IsInversiveOp op ∧ IsRightBolOp op → IsLeftInversiveOp op ∧ IsRightBolOp op :=
    fun ⟨hI, hRB⟩ => ⟨((isInversiveOp_iff_left_and_right hL.1).mp hI).1, hRB⟩
  have h57 : IsLeftInversiveOp op ∧ IsRightBolOp op → IsFlexibleOp op ∧ IsRightBolOp op :=
    fun ⟨hLI, hRB⟩ =>
      ⟨hFlex_m.mp (isFlexibleOp_of_isRightInversiveOp_isLeftBolOp hLm hLI
        ((isLeftBolOp_mirrorOp_iff op).mpr hRB)), hRB⟩
  have h73 : IsFlexibleOp op ∧ IsRightBolOp op → IsInversiveOp op ∧ IsRightBolOp op :=
    fun ⟨hF, hRB⟩ =>
      ⟨hInv_m.mp (isInversiveOp_of_isFlexibleOp_isLeftBolOp hLm (hFlex_m.mpr hF)
        ((isLeftBolOp_mirrorOp_iff op).mpr hRB)), hRB⟩
  have h39 : IsInversiveOp op ∧ IsRightBolOp op → IsReversiveOp op e ∧ IsRightBolOp op :=
    fun ⟨hI, hRB⟩ => ⟨hI.isReversiveOp hL, hRB⟩
  have h91 : IsReversiveOp op e ∧ IsRightBolOp op → IsBolOp op :=
    fun ⟨hR, hRB⟩ => (isBolOp_mirrorOp_iff op).mp
      (isBolOp_of_isReversiveOp_isLeftBolOp (hRev_m.mpr hR)
        ((isLeftBolOp_mirrorOp_iff op).mpr hRB))
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 6 := h46
  tfae_have 6 → 2 := h62
  tfae_have 2 → 8 := h28
  tfae_have 8 → 1 := h81
  tfae_have 1 → 3 := h13
  tfae_have 3 → 5 := h35
  tfae_have 5 → 7 := h57
  tfae_have 7 → 3 := h73
  tfae_have 3 → 9 := h39
  tfae_have 9 → 1 := h91
  tfae_finish

/-- Theorem 29.5.5 (with Claims 29.5.6 and 29.5.7): for every element `x` of a left-Bol loop,
there exists `p : ℤ → M` with `p 1 = x` and `p n · (p m · y) = p (n + m) · y`. -/
theorem leftBol_intPower_shift {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLB : IsLeftBolOp op) (x : M) :
    ∃ p : ℤ → M, p 1 = x ∧ ∀ (y : M) (n m : ℤ), op (p n) (op (p m) y) = op (p (n + m)) y := by
  have hLI : IsLeftInversiveOp op := hLB.isLeftInversiveOp hL
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLI))
  have hli : ∀ a y, op (twoSidedInv hUI a) (op a y) = y := leftInversive_twoSidedInv hL hLI hUI
  have hli' : ∀ a y, op a (op (twoSidedInv hUI a) y) = y := fun a y => by
    have := hli (twoSidedInv hUI a) y
    rwa [twoSidedInv_twoSidedInv hUI a] at this
  -- Claim 29.5.6: build `pos : ℕ → M` and `neg : ℕ → M` with `pos 0 = neg 0 = e`.
  rcases hLB.isNatAssocOp hL.1 x with ⟨p₀, hp₀1, hp₀m⟩
  rcases hLB.isNatAssocOp hL.1 (twoSidedInv hUI x) with ⟨q₀, hq₀1, hq₀m⟩
  let pos : ℕ → M := fun n => if n = 0 then e else p₀ n
  let neg : ℕ → M := fun n => if n = 0 then e else q₀ n
  have hpos0 : pos 0 = e := rfl
  have hneg0 : neg 0 = e := rfl
  have hpos1 : pos 1 = x := hp₀1
  have hneg1 : neg 1 = twoSidedInv hUI x := hq₀1
  have hpos_m : ∀ n m : ℕ, op (pos n) (pos m) = pos (n + m) := by
    intro n m
    by_cases hn : n = 0
    · subst hn; simp [hpos0, (hL.1 _).2]
    · by_cases hm : m = 0
      · subst hm; simp [hpos0, (hL.1 _).1]
      · simp only [pos, hn, hm, show n + m ≠ 0 by omega, ↓reduceIte]
        exact hp₀m n m (by omega) (by omega)
  have hneg_m : ∀ n m : ℕ, op (neg n) (neg m) = neg (n + m) := by
    intro n m
    by_cases hn : n = 0
    · subst hn; simp [hneg0, (hL.1 _).2]
    · by_cases hm : m = 0
      · subst hm; simp [hneg0, (hL.1 _).1]
      · simp only [neg, hn, hm, show n + m ≠ 0 by omega, ↓reduceIte]
        exact hq₀m n m (by omega) (by omega)
  have hpos_sh : ∀ (y : M) (n m : ℕ), op (pos n) (op (pos m) y) = op (pos (n + m)) y := by
    intro y n m
    by_cases hn : n = 0
    · subst hn; simp [hpos0, (hL.1 _).2]
    · by_cases hm : m = 0
      · subst hm; simp [hpos0, (hL.1 _).2]
      · simp only [pos, hn, hm, show n + m ≠ 0 by omega, ↓reduceIte]
        exact leftBol_natPower_shift hL.1 hLB hp₀m y n m (by omega) (by omega)
  have hneg_sh : ∀ (y : M) (n m : ℕ), op (neg n) (op (neg m) y) = op (neg (n + m)) y := by
    intro y n m
    by_cases hn : n = 0
    · subst hn; simp [hneg0, (hL.1 _).2]
    · by_cases hm : m = 0
      · subst hm; simp [hneg0, (hL.1 _).2]
      · simp only [neg, hn, hm, show n + m ≠ 0 by omega, ↓reduceIte]
        exact leftBol_natPower_shift hL.1 hLB hq₀m y n m (by omega) (by omega)
  have hinv_eq : ∀ n : ℕ, neg n = twoSidedInv hUI (pos n) := by
    intro n
    have hmul : op (pos n) (neg n) = e := by
      induction n with
      | zero => exact (hL.1 e).1
      | succ k ih =>
      calc op (pos (k + 1)) (neg (k + 1))
            = op (pos k) (op (pos 1) (neg (1 + k))) := by
                rw [← hpos_sh (neg (k + 1)) k 1, Nat.add_comm k 1]
          _ = op (pos k) (op (pos 1) (op (neg 1) (neg k))) := by rw [← hneg_m 1 k]
          _ = op (pos k) (neg k) := by rw [hpos1, hneg1, hli' x (neg k)]
          _ = e := ih
    exact (hL.2 (pos n) e).1.unique hmul (mul_twoSidedInv hUI (pos n))
  have hpos_inv : ∀ n : ℕ, pos n = twoSidedInv hUI (neg n) := fun n => by
    rw [hinv_eq n, twoSidedInv_twoSidedInv hUI]
  -- Define `p : ℤ → M`.
  let p : ℤ → M := fun z =>
    match z with
    | Int.ofNat n => pos n
    | Int.negSucc n => neg (n + 1)
  have hp_nat : ∀ n : ℕ, p (n : ℤ) = pos n := fun _ => rfl
  have hp_neg : ∀ n : ℕ, p (-(n : ℤ)) = neg n := by
    intro n
    rcases n with _ | k
    · rfl
    · rfl
  -- Claim 29.5.7: mixed signs for `0 ≤ n ≤ m`
  have hmix1 : ∀ (y : M) (n m : ℕ), n ≤ m → op (neg n) (op (pos m) y) = op (pos (m - n)) y := by
    intro y n m hle
    rcases Nat.exists_eq_add_of_le hle with ⟨k, rfl⟩
    rw [Nat.add_sub_cancel_left, ← hpos_sh y n k, hinv_eq n, hli (pos n) (op (pos k) y)]
  have hmix2 : ∀ (y : M) (n m : ℕ), n ≤ m → op (pos n) (op (neg m) y) = op (neg (m - n)) y := by
    intro y n m hle
    rcases Nat.exists_eq_add_of_le hle with ⟨k, rfl⟩
    rw [Nat.add_sub_cancel_left, ← hneg_sh y n k, hpos_inv n, hli (neg n) (op (neg k) y)]
  have hmix3 : ∀ (y : M) (n m : ℕ), n ≤ m → op (neg m) (op (pos n) y) = op (neg (m - n)) y := by
    intro y n m hle
    rcases Nat.exists_eq_add_of_le hle with ⟨k, rfl⟩
    rw [Nat.add_sub_cancel_left, Nat.add_comm n k, ← hneg_sh (op (pos n) y) k n, hinv_eq n,
      hli (pos n) y]
  have hmix4 : ∀ (y : M) (n m : ℕ), n ≤ m → op (pos m) (op (neg n) y) = op (pos (m - n)) y := by
    intro y n m hle
    rcases Nat.exists_eq_add_of_le hle with ⟨k, rfl⟩
    rw [Nat.add_sub_cancel_left, Nat.add_comm n k, ← hpos_sh (op (neg n) y) k n, hpos_inv n,
      hli (neg n) y]
  refine ⟨p, hpos1, fun y a b => ?_⟩
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg b with ⟨m, rfl | rfl⟩
  · rw [hp_nat n, hp_nat m, ← Int.natCast_add, hp_nat (n + m)]
    exact hpos_sh y n m
  · rw [hp_nat n, hp_neg m]
    rcases le_total n m with hle | hle
    · have heq : (n : ℤ) + -(m : ℤ) = -((m - n : ℕ) : ℤ) := by omega
      rw [heq, hp_neg (m - n)]
      exact hmix2 y n m hle
    · have heq : (n : ℤ) + -(m : ℤ) = ((n - m : ℕ) : ℤ) := by omega
      rw [heq, hp_nat (n - m)]
      exact hmix4 y m n hle
  · rw [hp_neg n, hp_nat m]
    rcases le_total n m with hle | hle
    · have heq : -(n : ℤ) + (m : ℤ) = ((m - n : ℕ) : ℤ) := by omega
      rw [heq, hp_nat (m - n)]
      exact hmix1 y n m hle
    · have heq : -(n : ℤ) + (m : ℤ) = -((n - m : ℕ) : ℤ) := by omega
      rw [heq, hp_neg (n - m)]
      exact hmix3 y m n hle
  · rw [hp_neg n, hp_neg m]
    have heq : -(n : ℤ) + -(m : ℤ) = -((n + m : ℕ) : ℤ) := by omega
    rw [heq, hp_neg (n + m)]
    exact hneg_sh y n m

/-- Corollary 29.5.8: every left-Bol loop is `ℤ`-associative. -/
theorem IsLeftBolOp.isIntAssocOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLB : IsLeftBolOp op) : IsIntAssocOp op := by
  intro x
  rcases leftBol_intPower_shift hL hLB x with ⟨p, hp1, hsh⟩
  refine ⟨p, hp1, fun n m => ?_⟩
  have := hsh e n m
  rwa [(hL.1 (p m)).1, (hL.1 (p (n + m))).1] at this

/-- Right shift of a subset `C · x := {c · x | c ∈ C}`. -/
def rightCoset (op : M → M → M) (C : Set M) (x : M) : Set M :=
  (fun c => op c x) '' C

/-- Proposition 29.5.9: weak Lagrange theorem for a cyclic subgroup `C` of a left-Bol loop. -/
theorem leftBol_cyclic_cosets {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLB : IsLeftBolOp op) {C : Set M} (hC : IsCyclicSubgroupOp op e C) :
    (∀ x z : M, z ∈ rightCoset op C x → rightCoset op C z = rightCoset op C x) ∧
    (∀ x y : M, rightCoset op C x = rightCoset op C y ∨
      Disjoint (rightCoset op C x) (rightCoset op C y)) ∧
    (∃ κ : Cardinal.{u}, #M = #C * κ) := by
  rcases hC with ⟨_, q, hqm, rfl⟩
  rcases leftBol_intPower_shift hL hLB (q 1) with ⟨p, hp1, hsh⟩
  have hp_eq_q : ∀ n : ℤ, p n = q n := by
    have hpm : ∀ a b : ℤ, op (p a) (p b) = p (a + b) := fun a b => by
      have := hsh e a b; rwa [(hL.1 (p b)).1, (hL.1 (p (a + b))).1] at this
    have hnat : ∀ k : ℕ, p (k : ℤ) = q (k : ℤ) := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero, intPower_zero_eq_e hL hpm, intPower_zero_eq_e hL hqm]
      | succ k ih =>
        rw [Nat.cast_succ, ← hpm (k : ℤ) 1, ← hqm (k : ℤ) 1, ih, hp1]
    intro n
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hnat k
    · have h1 : op (p (-(k : ℤ))) (p (k : ℤ)) = e := by
        rw [hpm, neg_add_cancel, intPower_zero_eq_e hL hpm]
      have h2 : op (q (-(k : ℤ))) (p (k : ℤ)) = e := by
        rw [hnat k, hqm, neg_add_cancel, intPower_zero_eq_e hL hqm]
      exact (hL.2 (p (k : ℤ)) e).2.unique h1 h2
  have hqsh : ∀ (y : M) (n m : ℤ), op (q n) (op (q m) y) = op (q (n + m)) y := by
    intro y n m; rw [← hp_eq_q n, ← hp_eq_q m, ← hp_eq_q (n + m)]; exact hsh y n m
  have h1 : ∀ x z : M, z ∈ rightCoset op (Set.range q) x →
      rightCoset op (Set.range q) z = rightCoset op (Set.range q) x := by
    intro x z hz
    rcases hz with ⟨_, ⟨n, rfl⟩, rfl⟩
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨q (m + n), ⟨m + n, rfl⟩, (hqsh x m n).symm⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨q (m - n), ⟨m - n, rfl⟩, ?_⟩
      dsimp only
      rw [hqsh x (m - n) n, sub_add_cancel]
  have h2 : ∀ x y : M, rightCoset op (Set.range q) x = rightCoset op (Set.range q) y ∨
      Disjoint (rightCoset op (Set.range q) x) (rightCoset op (Set.range q) y) := by
    intro x y
    by_cases hne : (rightCoset op (Set.range q) x ∩ rightCoset op (Set.range q) y).Nonempty
    · rcases hne with ⟨z, hzx, hzy⟩
      left; rw [← h1 x z hzx, h1 y z hzy]
    · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  refine ⟨h1, h2, ?_⟩
  -- Partition `M` into cosets via the equivalence relation `y ∈ rightCoset op C x`.
  let r : M → M → Prop := fun x y => rightCoset op (Set.range q) x = rightCoset op (Set.range q) y
  let s : Setoid M := ⟨r, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  let Q := Quotient s
  have hrep : ∀ cl : Q, ∃ x : M, Quotient.mk s x = cl := fun cl => Quotient.exists_rep cl
  let rep : Q → M := fun cl => Classical.choose (hrep cl)
  have hrep_mk : ∀ cl : Q, Quotient.mk s (rep cl) = cl := fun cl => Classical.choose_spec (hrep cl)
  have hmem_self : ∀ x : M, x ∈ rightCoset op (Set.range q) x := fun x =>
    ⟨q 0, ⟨0, rfl⟩, by dsimp only; rw [intPower_zero_eq_e hL hqm, (hL.1 x).2]⟩
  -- Bijection `Set.range q × Q ≃ M` given by `(c, cl) ↦ op c (rep cl)`.
  let φ : Set.range q × Q → M := fun p => op p.1.1 (rep p.2)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨c₁, cl₁⟩ ⟨c₂, cl₂⟩ heq
    have hmem₁ : φ (c₁, cl₁) ∈ rightCoset op (Set.range q) (rep cl₁) := ⟨c₁.1, c₁.2, rfl⟩
    have hmem₂ : φ (c₁, cl₁) ∈ rightCoset op (Set.range q) (rep cl₂) := ⟨c₂.1, c₂.2, heq.symm⟩
    have hcos : rightCoset op (Set.range q) (rep cl₁) = rightCoset op (Set.range q) (rep cl₂) := by
      rw [← h1 (rep cl₁) _ hmem₁, h1 (rep cl₂) _ hmem₂]
    have hcl : cl₁ = cl₂ := by
      rw [← hrep_mk cl₁, ← hrep_mk cl₂]
      exact Quotient.sound hcos
    subst hcl
    have hc : c₁ = c₂ := Subtype.ext ((hL.2 (rep cl₁) _).2.unique heq rfl)
    exact Prod.ext hc rfl
  have hφ_surj : Function.Surjective φ := by
    intro y
    let cl := Quotient.mk s y
    have hcos : rightCoset op (Set.range q) (rep cl) = rightCoset op (Set.range q) y :=
      Quotient.exact (hrep_mk cl)
    have hy : y ∈ rightCoset op (Set.range q) (rep cl) := by rw [hcos]; exact hmem_self y
    rcases hy with ⟨c, hc, hcy⟩
    exact ⟨(⟨c, hc⟩, cl), hcy⟩
  refine ⟨#Q, ?_⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩), Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.lift_id]

/-- Corollary 29.5.10: if `C` is a cyclic subgroup of a left-Bol or right-Bol loop `M`,
then `#C` divides `#M` (as cardinals, and as natural numbers when `M` is finite). -/
theorem bol_cyclic_card_dvd {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hB : IsLeftBolOp op ∨ IsRightBolOp op)
    {C : Set M} (hC : IsCyclicSubgroupOp op e C) :
    ∃ κ : Cardinal.{u}, #M = #C * κ := by
  rcases hB with hLB | hRB
  · exact (leftBol_cyclic_cosets hL hLB hC).2.2
  · have hCm : IsCyclicSubgroupOp (mirrorOp op) e C := by
      rcases hC with ⟨⟨⟨hsub, hdiv⟩, heC, hassoc⟩, p, hpm, rfl⟩
      refine ⟨⟨⟨fun x hx y hy => hsub y hy x hx, fun a ha b hb =>
        ⟨(hdiv a ha b hb).2, (hdiv a ha b hb).1⟩⟩, heC,
        fun x hx y hy z hz => (hassoc z hz y hy x hx).symm⟩,
        p, fun m n => by rw [Int.add_comm]; exact hpm n m, rfl⟩
    exact (leftBol_cyclic_cosets (isLoopOp_mirrorOp hL)
      ((isLeftBolOp_mirrorOp_iff op).mpr hRB) hCm).2.2

/-- Corollary 29.5.10 (finite version): `Nat.card C ∣ Nat.card M`. -/
theorem bol_cyclic_natCard_dvd [Finite M] {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hB : IsLeftBolOp op ∨ IsRightBolOp op)
    {C : Set M} (hC : IsCyclicSubgroupOp op e C) :
    Nat.card C ∣ Nat.card M := by
  rcases bol_cyclic_card_dvd hL hB hC with ⟨κ, hκ⟩
  have hMfin : #M < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite M
  have hCpos : (0 : Cardinal.{u}) < #C := by
    have : Nonempty C := ⟨⟨e, hC.1.2.1⟩⟩
    exact pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero C)
  have hκfin : κ < Cardinal.aleph0 := by
    by_contra h
    rw [not_lt] at h
    have hle : Cardinal.aleph0 ≤ #C * κ := by
      calc Cardinal.aleph0 ≤ 1 * κ := by simpa using h
        _ ≤ #C * κ := by gcongr; exact Cardinal.one_le_iff_pos.mpr hCpos
    exact not_lt_of_ge hle (hκ ▸ hMfin)
  rcases Cardinal.lt_aleph0.mp hκfin with ⟨k, rfl⟩
  refine ⟨k, ?_⟩
  have : Fintype M := Fintype.ofFinite M
  have : Fintype C := Fintype.ofFinite C
  have hCeq : #C = (Nat.card C : Cardinal.{u}) := by
    rw [Cardinal.mk_fintype, Nat.card_eq_fintype_card]
  have hMeq : #M = (Nat.card M : Cardinal.{u}) := by
    rw [Cardinal.mk_fintype, Nat.card_eq_fintype_card]
  rw [hMeq, hCeq, ← Nat.cast_mul] at hκ
  exact Nat.cast_injective hκ

/-- Corollary 29.5.11: a finite left-Bol loop of prime order is a cyclic group. -/
theorem isCyclicSubgroupOp_univ_of_prime_order [Finite M] {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLB : IsLeftBolOp op) (hprime : Nat.Prime (Nat.card M)) :
    IsCyclicSubgroupOp op e Set.univ := by
  have hgt1 : 1 < Nat.card M := hprime.one_lt
  have hex : ∃ x : M, x ≠ e := by
    by_contra h
    push Not at h
    have : Subsingleton M := ⟨fun a b => (h a).trans (h b).symm⟩
    have : Fintype M := Fintype.ofFinite M
    have : Nat.card M ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  rcases hex with ⟨x, hxe⟩
  rcases hLB.isIntAssocOp hL x with ⟨p, hp1, hpm⟩
  let C : Set M := Set.range p
  have hC : IsCyclicSubgroupOp op e C := isCyclicSubgroupOp_range hL hpm
  have hdvd : Nat.card C ∣ Nat.card M := bol_cyclic_natCard_dvd hL (Or.inl hLB) hC
  have hCgt1 : 1 < Nat.card C := by
    have heC : e ∈ C := ⟨0, intPower_zero_eq_e hL hpm⟩
    have hxC : x ∈ C := ⟨1, hp1⟩
    have hne : (⟨x, hxC⟩ : C) ≠ ⟨e, heC⟩ := fun h => hxe (congrArg Subtype.val h)
    have : Nontrivial C := ⟨⟨⟨x, hxC⟩, ⟨e, heC⟩, hne⟩⟩
    have : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hCeq : Nat.card C = Nat.card M :=
    (hprime.eq_one_or_self_of_dvd (Nat.card C) hdvd).resolve_left (by omega)
  have hCuniv : C = Set.univ := by
    classical
    have : Fintype M := Fintype.ofFinite M
    have hcard : C.toFinset.card = Fintype.card M := by
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card, hCeq, Nat.card_eq_fintype_card]
    have hfin := Finset.eq_univ_of_card C.toFinset hcard
    ext y
    simpa [Set.mem_toFinset] using (Finset.ext_iff.mp hfin y)
  rwa [hCuniv] at hC

end BolLoop

end Liner
