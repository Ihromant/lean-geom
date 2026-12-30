import Mathlib.Tactic.TFAE
import LeanGeom.Liner.Loops.Bol

/-!
# Moufang Loops (Chapter 29, §29.6)

Formalization of Chapter 29, Section 29.6:
- Def 29.6.1: Moufang identities `(M1)` (`IsMoufangOp`, from `Steiner.lean`) and `(M2)`
  (`IsMoufangOp2`), and Moufang magmas (`IsMoufangMagmaOp`).
- Prop 29.6.2: a unital magma satisfying `(M1)` or `(M2)` is flexible.
- Cor 29.6.3, Cor 29.6.4: `(M1) ↔ (M2)` for unital magmas and loops.
- Prop 29.6.5: every Moufang loop is inversive.
- Thm 29.6.6 (Bol, 1937; Bruck, 1946): 8-way TFAE characterization of Moufang loops.
- Prop 29.6.7: every Boolean Moufang loop is a commutative group.
-/

namespace Liner

section Moufang

variable {M : Type u}

/-- Second Moufang identity `(M2)`: `(x · y) · (z · x) = x · ((y · z) · x)` (Def 29.6.1). -/
def IsMoufangOp2 (op : M → M → M) : Prop :=
  ∀ x y z : M, op (op x y) (op z x) = op x (op (op y z) x)

/-- A magma `(M, op)` is Moufang if it satisfies both `(M1)` and `(M2)` (Def 29.6.1). -/
def IsMoufangMagmaOp (op : M → M → M) : Prop :=
  IsMoufangOp op ∧ IsMoufangOp2 op

/-- Proposition 29.6.2: if a unital magma satisfies `(M1)` or `(M2)`, then it is flexible. -/
theorem isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 {op : M → M → M} {e : M}
    (hU : IsUnitalOp op e) (hM : IsMoufangOp op ∨ IsMoufangOp2 op) : IsFlexibleOp op := by
  rcases hM with hM1 | hM2
  · intro x y
    calc op (op x y) x
        = op (op x (op e y)) x := by rw [(hU y).2]
      _ = op (op x e) (op y x) := (hM1 x e y).symm
      _ = op x (op y x) := by rw [(hU x).1]
  · intro x y
    calc op (op x y) x
        = op (op x y) (op e x) := by rw [(hU x).2]
      _ = op x (op (op y e) x) := hM2 x y e
      _ = op x (op y x) := by rw [(hU y).1]

/-- Corollary 29.6.3: for every unital magma, the Moufang identities `(M1)` and `(M2)`
are equivalent. -/
theorem isMoufangOp_iff_isMoufangOp2 {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    IsMoufangOp op ↔ IsMoufangOp2 op := by
  constructor
  · intro hM1
    have hF := isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hU (Or.inl hM1)
    intro x y z
    rw [hM1 x y z, hF x (op y z)]
  · intro hM2
    have hF := isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hU (Or.inr hM2)
    intro x y z
    rw [hM2 x y z, ← hF x (op y z)]

/-- Corollary 29.6.4: for every loop, `(M1)` and `(M2)` are equivalent. -/
theorem isMoufangOp_iff_isMoufangOp2_of_isLoopOp {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    IsMoufangOp op ↔ IsMoufangOp2 op :=
  isMoufangOp_iff_isMoufangOp2 hL.1

/-- For a unital magma, `IsMoufangMagmaOp op ↔ IsMoufangOp op`. -/
theorem isMoufangMagmaOp_iff_isMoufangOp {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    IsMoufangMagmaOp op ↔ IsMoufangOp op :=
  ⟨fun h => h.1, fun h => ⟨h, (isMoufangOp_iff_isMoufangOp2 hU).mp h⟩⟩

/-- Proposition 29.6.5: every Moufang loop is inversive. -/
theorem IsMoufangOp.isInversiveOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) : IsInversiveOp op := by
  have hM2 : IsMoufangOp2 op := (isMoufangOp_iff_isMoufangOp2 hL.1).mp hM
  have hLI : IsLeftInversiveOp op := by
    intro x
    rcases (hL.2 x e).2.exists with ⟨x', hx'⟩
    refine ⟨x', fun y => ?_⟩
    have h1 : op (op x' (op x y)) x' = op y x' := by
      calc op (op x' (op x y)) x'
          = op (op x' x) (op y x') := (hM x' x y).symm
        _ = op e (op y x') := by rw [hx']
        _ = op y x' := (hL.1 (op y x')).2
    exact (hL.2 x' (op y x')).2.unique h1 rfl
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLI))
  have hRI : IsRightInversiveOp op := by
    intro x
    refine ⟨twoSidedInv hUI x, fun y => ?_⟩
    have h1 : op (twoSidedInv hUI x) (op (op y x) (twoSidedInv hUI x)) =
        op (twoSidedInv hUI x) y := by
      calc op (twoSidedInv hUI x) (op (op y x) (twoSidedInv hUI x))
          = op (op (twoSidedInv hUI x) y) (op x (twoSidedInv hUI x)) :=
              (hM2 (twoSidedInv hUI x) y x).symm
        _ = op (op (twoSidedInv hUI x) y) e := by rw [mul_twoSidedInv hUI x]
        _ = op (twoSidedInv hUI x) y := (hL.1 _).1
    exact (hL.2 (twoSidedInv hUI x) _).1.unique h1 rfl
  exact (isInversiveOp_iff_left_and_right hL.1).mpr ⟨hLI, hRI⟩

/-- Mirror of a Moufang unital magma is Moufang. -/
lemma isMoufangOp_mirrorOp_iff {op : M → M → M} {e : M} (hU : IsUnitalOp op e) :
    IsMoufangOp (mirrorOp op) ↔ IsMoufangOp op := by
  have h : IsMoufangOp (mirrorOp op) ↔ IsMoufangOp2 op :=
    ⟨fun hM x y z => hM x z y, fun hM2 x y z => hM2 x z y⟩
  exact h.trans (isMoufangOp_iff_isMoufangOp2 hU).symm

/-- Helper for Theorem 29.6.6: `(1) ⇒ (2)`. -/
private lemma moufang_left_bol_assoc {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) :
    ∀ x y z : M, op x (op y (op x z)) = op (op (op x y) x) z := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  rcases hInv.isReversiveOp hL with ⟨hUI, hrev⟩
  let inv := twoSidedInv hUI
  have hri : ∀ u v, op (op v u) (inv u) = v := rightInversive_twoSidedInv hL hLR.2 hUI
  have hinv2 : ∀ u, inv (inv u) = u := twoSidedInv_twoSidedInv hUI
  intro x y z
  let a := inv (op x z)
  let b := op y (op x z)
  have hax : op a x = inv z := by
    calc op a x = op (op (inv z) (inv x)) (inv (inv x)) := by
          change op (twoSidedInv hUI (op x z)) x = _
          rw [hrev x z, hinv2 x]
      _ = inv z := hri (inv x) (inv z)
  have hba : op b a = y := hri (op x z) y
  calc op x (op y (op x z))
      = op x b := rfl
    _ = op (op (op x b) (op a x)) (inv (op a x)) := (hri (op a x) (op x b)).symm
    _ = op (op (op x (op b a)) x) (inv (inv z)) := by rw [hM x b a, hax]
    _ = op (op (op x y) x) z := by rw [hba, hinv2 z]

/-- Helper for Theorem 29.6.6: `(8) ⇒ (1)` (Bol ⇒ Moufang). -/
private lemma isMoufangOp_of_isBolOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hB : IsBolOp op) : IsMoufangOp op := by
  have hInv : IsInversiveOp op := hB.isInversiveOp hL
  have hFLB : IsFlexibleOp op ∧ IsLeftBolOp op := ((bol_loop_tfae hL).out 1 6).mp hB
  have hF : IsFlexibleOp op := hFLB.1
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  rcases hInv.isReversiveOp hL with ⟨hUI, hrev⟩
  let inv := twoSidedInv hUI
  have hli : ∀ u v, op (inv u) (op u v) = v := leftInversive_twoSidedInv hL hLR.1 hUI
  have hri : ∀ u v, op (op v u) (inv u) = v := rightInversive_twoSidedInv hL hLR.2 hUI
  have hinv2 : ∀ u, inv (inv u) = u := twoSidedInv_twoSidedInv hUI
  have hli' : ∀ u v, op u (op (inv u) v) = v := fun u v => by
    simpa [hinv2 u] using hli (inv u) v
  intro x b a
  let z := inv (op a x)
  have hxz : op x z = inv a := by
    calc op x z = op x (op (inv x) (inv a)) := by
          change op x (twoSidedInv hUI (op a x)) = _
          rw [hrev a x]
      _ = inv a := hli' x (inv a)
  have h1 : op (op (op x b) (op a x)) z = op (op (op x (op b a)) x) z := by
    calc op (op (op x b) (op a x)) z
        = op x b := hri (op a x) (op x b)
      _ = op x (op (op b a) (inv a)) := by rw [hri a b]
      _ = op x (op (op b a) (op x z)) := by rw [hxz]
      _ = op (op x (op (op b a) x)) z := hB.1 x (op b a) z
      _ = op (op (op x (op b a)) x) z := by rw [hF x (op b a)]
  exact (hL.2 z _).2.unique h1 rfl

/-- Theorem 29.6.6 (Bol, 1937; Bruck, 1946): 8-way TFAE characterization of Moufang loops. -/
theorem moufang_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    List.TFAE [
      IsMoufangOp op,
      ∀ x y z : M, op x (op y (op x z)) = op (op (op x y) x) z,
      ∀ x y z : M, op (op (op z x) y) x = op z (op x (op y x)),
      ∀ x y : M, leftShift op x ∘ leftShift op y ∘ leftShift op x =
        leftShift op (op (op x y) x),
      ∀ x y : M, rightShift op x ∘ rightShift op y ∘ rightShift op x =
        rightShift op (op x (op y x)),
      IsFlexibleOp op ∧ IsLeftBolOp op,
      IsFlexibleOp op ∧ IsRightBolOp op,
      IsBolOp op
    ] := by
  have h12 : IsMoufangOp op → ∀ x y z : M, op x (op y (op x z)) = op (op (op x y) x) z :=
    moufang_left_bol_assoc hL
  have h24 : (∀ x y z : M, op x (op y (op x z)) = op (op (op x y) x) z) →
      (∀ x y : M, leftShift op x ∘ leftShift op y ∘ leftShift op x =
        leftShift op (op (op x y) x)) :=
    fun h x y => funext (fun z => h x y z)
  have h46 : (∀ x y : M, leftShift op x ∘ leftShift op y ∘ leftShift op x =
        leftShift op (op (op x y) x)) → IsFlexibleOp op ∧ IsLeftBolOp op := by
    intro h
    have hF : IsFlexibleOp op := fun x y => by
      have h1 := congrFun (h x y) e
      change op x (op y (op x e)) = op (op (op x y) x) e at h1
      rw [(hL.1 x).1, (hL.1 _).1] at h1
      exact h1.symm
    refine ⟨hF, fun x y z => ?_⟩
    have h1 := congrFun (h x y) z
    change op x (op y (op x z)) = op (op (op x y) x) z at h1
    rwa [hF x y] at h1
  have h64 : IsFlexibleOp op ∧ IsLeftBolOp op →
      (∀ x y : M, leftShift op x ∘ leftShift op y ∘ leftShift op x =
        leftShift op (op (op x y) x)) := by
    rintro ⟨hF, hLB⟩ x y
    funext z
    change op x (op y (op x z)) = op (op (op x y) x) z
    rw [hF x y]
    exact hLB x y z
  have h68 : IsFlexibleOp op ∧ IsLeftBolOp op → IsBolOp op :=
    ((bol_loop_tfae hL).out 6 1).mp
  have h81 : IsBolOp op → IsMoufangOp op := isMoufangOp_of_isBolOp hL
  have h13 : IsMoufangOp op → ∀ x y z : M, op (op (op z x) y) x = op z (op x (op y x)) := by
    intro hM x y z
    exact moufang_left_bol_assoc (isLoopOp_mirrorOp hL)
      ((isMoufangOp_mirrorOp_iff hL.1).mpr hM) x y z
  have h35 : (∀ x y z : M, op (op (op z x) y) x = op z (op x (op y x))) →
      (∀ x y : M, rightShift op x ∘ rightShift op y ∘ rightShift op x =
        rightShift op (op x (op y x))) :=
    fun h x y => funext (fun z => h x y z)
  have h57 : (∀ x y : M, rightShift op x ∘ rightShift op y ∘ rightShift op x =
        rightShift op (op x (op y x))) → IsFlexibleOp op ∧ IsRightBolOp op := by
    intro h
    have hF : IsFlexibleOp op := fun x y => by
      have h1 := congrFun (h x y) e
      change op (op (op e x) y) x = op e (op x (op y x)) at h1
      rwa [(hL.1 x).2, (hL.1 _).2] at h1
    refine ⟨hF, fun z x y => ?_⟩
    have h1 := congrFun (h x y) z
    change op (op (op z x) y) x = op z (op x (op y x)) at h1
    rwa [← hF x y] at h1
  have h78 : IsFlexibleOp op ∧ IsRightBolOp op → IsBolOp op :=
    ((bol_loop_tfae hL).out 7 1).mp
  tfae_have 1 → 2 := h12
  tfae_have 2 → 4 := h24
  tfae_have 4 → 6 := h46
  tfae_have 6 → 4 := h64
  tfae_have 6 → 8 := h68
  tfae_have 8 → 1 := h81
  tfae_have 1 → 3 := h13
  tfae_have 3 → 5 := h35
  tfae_have 5 → 7 := h57
  tfae_have 7 → 8 := h78
  tfae_finish

/-- Proposition 29.6.7: every Boolean Moufang loop is a commutative group. -/
theorem isCommOp_and_isAssocOp_of_isBooleanOp_isMoufangOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hBool : IsBooleanOp op e) (hM : IsMoufangOp op) :
    IsCommOp op ∧ IsAssocOp op := by
  have hB : IsBolOp op := ((moufang_loop_tfae hL).out 1 8).mp hM
  have hInv : IsInversiveOp op := hB.isInversiveOp hL
  have hC : IsCommOp op := isCommOp_of_isInversiveOp_isBooleanOp hL hInv hBool
  have hRI : IsRightInversiveOp op := ((isInversiveOp_iff_left_and_right hL.1).mp hInv).2
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp hBool.isInvertibleOp
  have hri_self : ∀ u v : M, op (op u v) v = u := fun u v => by
    have hv : twoSidedInv hUI v = v := (twoSidedInv_unique hUI (hBool v) (hBool v)).symm
    simpa [hv] using rightInversive_twoSidedInv hL hRI hUI v u
  refine ⟨hC, fun x y z => ?_⟩
  have h1 : op (op (op x y) z) y = op x z := by
    rw [hB.2 x y z, hC y z, hri_self z y]
  have h2 : op (op x (op y z)) y = op z x := by
    rw [hC x (op y z), hC y z, hB.2 z y x, hC y x, hri_self x y]
  exact (hL.2 y _).2.unique (h1.trans ((hC x z).trans h2.symm)) rfl

end Moufang

end Liner
