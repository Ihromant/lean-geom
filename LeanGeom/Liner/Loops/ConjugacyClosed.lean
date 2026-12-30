import Mathlib.Tactic.TFAE
import LeanGeom.Liner.Loops.NormalSubloop

/-!
# Conjugacy Closed Loops and Extraloops (Chapter 29, §29.12)

Formalization of Chapter 29, Section 29.12:
- Def 29.12.1: left conjugacy closed (`IsLCCOp`), right conjugacy closed (`IsRCCOp`),
  and conjugacy closed (`IsCCOp`) loops.
- Prop 29.12.2: equivalence of LCC, RCC, and CC for reversive loops.
- Prop 29.12.3, Prop 29.12.4: flexibility ↔ right/left-inversivity for LCC/RCC loops.
- Thm 29.12.5 (Goodaire–Robinson, 1990), Claim 29.12.6: TFAE for CC-loops (flexible, inversive,
  Moufang, diassociative).
- Def 29.12.7, Thm 29.12.8, Cor 29.12.9: extraloops (`IsExtraOp`) and 6-way TFAE.
- Prop 29.12.10: autotopism characterization of LCC-loops via `lccConj`.
- Nuclei `leftNucleus`, `middleNucleus`, `rightNucleus`, `nucleus`.
- Lem 29.12.12, Thm 29.12.11 (Basarab, 1991; Drápal, 2004): `N_λ = N_μ` is a normal subgroup
  in every LCC-loop.
- Lem 29.12.14, Lem 29.12.15, Lem 29.12.16, Thm 29.12.13 (Basarab, 1991): in every CC-loop,
  `N = N_λ = N_μ = N_ρ` is a normal subgroup and `M / N` is a commutative group.
-/

namespace Liner

section ConjugacyClosed

variable {M : Type u}

/-- A magma/loop `(M, op)` is left conjugacy closed (LCC) if for all `a, b` there exists `c`
with `L_a ∘ L_b = L_c ∘ L_a` (Def 29.12.1). -/
def IsLCCOp (op : M → M → M) : Prop :=
  ∀ a b : M, ∃ c : M, ∀ x : M, op a (op b x) = op c (op a x)

/-- A magma/loop `(M, op)` is right conjugacy closed (RCC) if for all `a, b` there exists `c`
with `R_a ∘ R_b = R_c ∘ R_a` (Def 29.12.1). -/
def IsRCCOp (op : M → M → M) : Prop :=
  ∀ a b : M, ∃ c : M, ∀ x : M, op (op x b) a = op (op x a) c

/-- A magma/loop `(M, op)` is conjugacy closed (CC) if it is both LCC and RCC (Def 29.12.1). -/
def IsCCOp (op : M → M → M) : Prop :=
  IsLCCOp op ∧ IsRCCOp op

lemma isLCCOp_mirrorOp_iff (op : M → M → M) :
    IsLCCOp (mirrorOp op) ↔ IsRCCOp op :=
  Iff.rfl

lemma isRCCOp_mirrorOp_iff (op : M → M → M) :
    IsRCCOp (mirrorOp op) ↔ IsLCCOp op :=
  Iff.rfl

lemma isCCOp_mirrorOp_iff (op : M → M → M) :
    IsCCOp (mirrorOp op) ↔ IsCCOp op :=
  and_comm

/-- Proposition 29.12.2: for a reversive loop, LCC, RCC, and CC are equivalent. -/
theorem reversive_cc_tfae {op : M → M → M} {e : M} (hR : IsReversiveOp op e) :
    List.TFAE [IsLCCOp op, IsRCCOp op, IsCCOp op] := by
  rcases hR with ⟨hUI, hrev⟩
  let inv := twoSidedInv hUI
  have hrev' : ∀ a b, inv (op a b) = op (inv b) (inv a) := hrev
  have hinv2 : ∀ x, inv (inv x) = x := twoSidedInv_twoSidedInv hUI
  have h12 : IsLCCOp op → IsRCCOp op := by
    intro hLCC x y
    rcases hLCC (inv x) (inv y) with ⟨a, ha⟩
    refine ⟨inv a, fun z => ?_⟩
    have h1 := congrArg inv (ha (inv z))
    change inv (op (inv x) (op (inv y) (inv z))) = inv (op a (op (inv x) (inv z))) at h1
    rw [hrev', hrev', hrev', hrev', hinv2 x, hinv2 y, hinv2 z] at h1
    exact h1
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := by
    intro hRCC x y
    rcases hRCC (inv x) (inv y) with ⟨a, ha⟩
    refine ⟨inv a, fun z => ?_⟩
    have h1 := congrArg inv (ha (inv z))
    change inv (op (op (inv z) (inv y)) (inv x)) = inv (op (op (inv z) (inv x)) a) at h1
    rw [hrev', hrev', hrev', hrev', hinv2 x, hinv2 y, hinv2 z] at h1
    exact h1
  tfae_have 1 → 3 := fun h1 => ⟨h1, h12 h1⟩
  tfae_have 3 → 1 := fun h3 => h3.1
  tfae_finish

/-- Proposition 29.12.3: an LCC loop is flexible iff it is right-inversive. -/
theorem isFlexibleOp_iff_isRightInversiveOp_of_isLCCOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLCC : IsLCCOp op) :
    IsFlexibleOp op ↔ IsRightInversiveOp op := by
  have hkey : ∀ (hUI : IsUniquelyInvertibleOp op e) (x y : M),
      op x y = op (op x (op y (twoSidedInv hUI x))) x := by
    intro hUI x y
    rcases hLCC x y with ⟨a, ha⟩
    have ha_eq : a = op x (op y (twoSidedInv hUI x)) := by
      have h1 := ha (twoSidedInv hUI x)
      rw [mul_twoSidedInv hUI x, (hL.1 a).1] at h1
      exact h1.symm
    have h2 := ha e
    rw [(hL.1 y).1, (hL.1 x).1, ha_eq] at h2
    exact h2
  constructor
  · intro hF
    have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
      (hF.isInvertibleOp hL)
    intro x
    refine ⟨twoSidedInv hUI x, fun y => ?_⟩
    have h1' : op (twoSidedInv hUI x) (op (op y x) (twoSidedInv hUI x)) =
        op (twoSidedInv hUI x) y := by
      rw [← hF (twoSidedInv hUI x) (op y x)]
      have hk := hkey hUI (twoSidedInv hUI x) y
      rw [twoSidedInv_twoSidedInv hUI x] at hk
      exact hk.symm
    exact (hL.2 (twoSidedInv hUI x) _).1.unique h1' rfl
  · intro hRI
    have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
      (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inr hRI))
    intro x z
    have h1 := hkey hUI x (op z x)
    rw [rightInversive_twoSidedInv hL hRI hUI x z] at h1
    exact h1.symm

/-- Proposition 29.12.4: an RCC loop is flexible iff it is left-inversive. -/
theorem isFlexibleOp_iff_isLeftInversiveOp_of_isRCCOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hRCC : IsRCCOp op) :
    IsFlexibleOp op ↔ IsLeftInversiveOp op := by
  have h := isFlexibleOp_iff_isRightInversiveOp_of_isLCCOp (isLoopOp_mirrorOp hL)
    ((isLCCOp_mirrorOp_iff op).mpr hRCC)
  have hF : IsFlexibleOp (mirrorOp op) ↔ IsFlexibleOp op :=
    ⟨fun h x y => (h x y).symm, fun h x y => (h x y).symm⟩
  exact hF.symm.trans h

/-- Theorem 29.12.5 (Goodaire–Robinson, 1990) & Claim 29.12.6: for a CC-loop, flexibility,
inversivity, Moufang, and diassociativity are equivalent. -/
theorem cc_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hCC : IsCCOp op) :
    List.TFAE [IsFlexibleOp op, IsInversiveOp op, IsMoufangOp op, IsDiassocOp op e] := by
  tfae_have 1 ↔ 2 := by
    rw [isInversiveOp_iff_left_and_right hL.1,
      ← isFlexibleOp_iff_isLeftInversiveOp_of_isRCCOp hL hCC.2,
      ← isFlexibleOp_iff_isRightInversiveOp_of_isLCCOp hL hCC.1, and_self]
  tfae_have 3 → 4 := fun hM => hM.isDiassocOp hL
  tfae_have 4 → 1 := fun hD x y => by
    rcases hD x y with ⟨H, ⟨_, _, hassoc⟩, hxH, hyH⟩
    exact hassoc x hxH y hyH x hxH
  tfae_have 1 → 3 := by
    intro hF
    have hInv : IsInversiveOp op := by
      rw [isInversiveOp_iff_left_and_right hL.1,
        ← isFlexibleOp_iff_isLeftInversiveOp_of_isRCCOp hL hCC.2,
        ← isFlexibleOp_iff_isRightInversiveOp_of_isLCCOp hL hCC.1]
      exact ⟨hF, hF⟩
    have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
    rcases hInv.isReversiveOp hL with ⟨hUI, hrev⟩
    let inv := twoSidedInv hUI
    have hrev' : ∀ a b, inv (op a b) = op (inv b) (inv a) := hrev
    have hinv2 : ∀ a, inv (inv a) = a := twoSidedInv_twoSidedInv hUI
    have hli : ∀ a u, op (inv a) (op a u) = u := leftInversive_twoSidedInv hL hLR.1 hUI
    have hli' : ∀ a u, op a (op (inv a) u) = u := fun a u => by
      simpa [inv, hinv2 a] using hli (inv a) u
    have hri : ∀ a u, op (op u a) (inv a) = u := rightInversive_twoSidedInv hL hLR.2 hUI
    -- Claim 29.12.6 (i): `x · ((y · x) · z) = (x · y) · (x · z)`
    have hc1 : ∀ x y z : M, op x (op (op y x) z) = op (op x y) (op x z) := by
      intro x y z
      rcases hCC.1 x (op y x) with ⟨c, hc⟩
      have hce : c = op x y := by
        have h1 := hc (inv x)
        rw [mul_twoSidedInv hUI x, (hL.1 c).1, hri x y] at h1
        exact h1.symm
      rw [hc z, hce]
    -- Claim 29.12.6 (ii): `(z · x) · (y · x) = (z · (x · y)) · x`
    have hc2 : ∀ x y z : M, op (op z x) (op y x) = op (op z (op x y)) x := by
      intro x y z
      have h1 := congrArg inv (hc1 (inv x) (inv y) (inv z))
      change inv (op (inv x) (op (op (inv y) (inv x)) (inv z))) =
        inv (op (op (inv x) (inv y)) (op (inv x) (inv z))) at h1
      rw [hrev', hrev', hrev', hrev', hrev', hrev', hinv2 x, hinv2 y, hinv2 z] at h1
      exact h1.symm
    -- Claim 29.12.6 (iii): `(y · z) · x = (y · x) · ((x⁻¹ · z) · x)`
    have hc3 : ∀ x y z : M, op (op y z) x = op (op y x) (op (op (inv x) z) x) := by
      intro x y z
      have h1 := hc2 x (op (inv x) z) y
      rw [hli' x z] at h1
      exact h1.symm
    -- Claim 29.12.6 (iv): `(x · (y · z)) · x = (x · y) · (z · x)`
    intro x y z
    calc op (op x y) (op z x)
        = op (op x y) (op (op x (op (inv x) z)) x) := by rw [hli' x z]
      _ = op (op x y) (op x (op (op (inv x) z) x)) := by rw [hF x (op (inv x) z)]
      _ = op x (op (op y x) (op (op (inv x) z) x)) := (hc1 x y (op (op (inv x) z) x)).symm
      _ = op x (op (op y z) x) := by rw [← hc3 x y z]
      _ = op (op x (op y z)) x := (hF x (op y z)).symm
  tfae_finish

/-- A loop `(M, op)` is an extraloop if `x · (y · (z · x)) = ((x · y) · z) · x` for all `x, y, z`
(Def 29.12.7). -/
def IsExtraOp (op : M → M → M) : Prop :=
  ∀ x y z : M, op x (op y (op z x)) = op (op (op x y) z) x

/-- Theorem 29.12.8: 6-way TFAE characterization of extraloops. -/
theorem extra_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    List.TFAE [
      IsExtraOp op,
      IsFlexibleOp op ∧ IsCCOp op,
      IsInversiveOp op ∧ IsCCOp op,
      IsMoufangOp op ∧ IsCCOp op,
      IsDiassocOp op e ∧ IsCCOp op,
      IsFlexibleOp op ∧ IsRightBolOp op ∧ IsLCCOp op
    ] := by
  tfae_have 2 → 3 := fun ⟨hF, hCC⟩ => ⟨((cc_loop_tfae hL hCC).out 1 2).mp hF, hCC⟩
  tfae_have 3 → 4 := fun ⟨hI, hCC⟩ => ⟨((cc_loop_tfae hL hCC).out 2 3).mp hI, hCC⟩
  tfae_have 4 → 5 := fun ⟨hM, hCC⟩ => ⟨((cc_loop_tfae hL hCC).out 3 4).mp hM, hCC⟩
  tfae_have 5 → 2 := fun ⟨hD, hCC⟩ => ⟨((cc_loop_tfae hL hCC).out 4 1).mp hD, hCC⟩
  tfae_have 4 → 6 := fun ⟨hM, hCC⟩ => by
    have hB : IsBolOp op := ((moufang_loop_tfae hL).out 1 8).mp hM
    exact ⟨isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hL.1 (Or.inl hM), hB.2, hCC.1⟩
  tfae_have 6 → 1 := by
    rintro ⟨hF, hRB, hLCC⟩ x y z
    rcases hLCC x y with ⟨c, hc⟩
    have hce : op c x = op x y := by
      have h1 := hc e
      rw [(hL.1 y).1, (hL.1 x).1] at h1
      exact h1.symm
    calc op x (op y (op z x))
        = op c (op x (op z x)) := hc (op z x)
      _ = op c (op (op x z) x) := by rw [← hF x z]
      _ = op (op (op c x) z) x := (hRB c x z).symm
      _ = op (op (op x y) z) x := by rw [hce]
  tfae_have 1 → 2 := by
    intro hEx
    have hF : IsFlexibleOp op := fun x y => by
      have h1 := hEx x y e
      rw [(hL.1 x).2, (hL.1 _).1] at h1
      exact h1.symm
    have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
      (hF.isInvertibleOp hL)
    let inv := twoSidedInv hUI
    have hinv2 : ∀ a, inv (inv a) = a := twoSidedInv_twoSidedInv hUI
    have hRI : IsRightInversiveOp op := by
      intro x
      refine ⟨inv x, fun u => ?_⟩
      rcases (hL.2 x u).1.exists with ⟨y, hxy⟩
      have h1 := hEx x y (inv x)
      rw [twoSidedInv_mul hUI x, (hL.1 y).1, hxy] at h1
      have h2 : op (op (op u (inv x)) x) (inv x) = op u (inv x) := by
        rw [← h1]
      -- Directly from `h1 : u = op (op u (inv x)) x`, apply with `x ↦ inv x`:
      have h1' := hEx (inv x) (Classical.choose (hL.2 (inv x) u).1.exists) x
      have hxy' := Classical.choose_spec (hL.2 (inv x) u).1.exists
      rw [mul_twoSidedInv hUI x, (hL.1 _).1, hxy'] at h1'
      exact h1'.symm
    have hLI : IsLeftInversiveOp op := by
      intro x
      refine ⟨inv x, fun w => ?_⟩
      rcases (hL.2 x w).2.exists with ⟨z, hzx⟩
      have h1 := hEx x (inv x) z
      rw [mul_twoSidedInv hUI x, (hL.1 z).2, hzx] at h1
      -- `h1 : op x (op (inv x) w) = w`; apply with `x ↦ inv x`:
      rcases (hL.2 (inv x) w).2.exists with ⟨z', hz'x⟩
      have h1' := hEx (inv x) x z'
      rw [twoSidedInv_mul hUI x, (hL.1 z').2, hz'x] at h1'
      exact h1'
    have hInv : IsInversiveOp op := (isInversiveOp_iff_left_and_right hL.1).mpr ⟨hLI, hRI⟩
    rcases hInv.isReversiveOp hL with ⟨hUI', hrev⟩
    have heq : ∀ a, inv a = twoSidedInv hUI' a := fun a =>
      twoSidedInv_unique hUI' (twoSidedInv_mul hUI a) (mul_twoSidedInv hUI a)
    have hrev' : ∀ a b, inv (op a b) = op (inv b) (inv a) := fun a b => by
      simp only [heq]; exact hrev a b
    have hri : ∀ a u, op (op u a) (inv a) = u := rightInversive_twoSidedInv hL hRI hUI
    have hri' : ∀ a u, op (op u (inv a)) a = u := fun a u => by
      simpa [inv, hinv2 a] using hri (inv a) u
    have hLCC : IsLCCOp op := by
      intro x u
      refine ⟨op (op x u) (inv x), fun v => ?_⟩
      have hstep : ∀ y w : M, op (op x y) (op w (inv x)) = op (op x (op y w)) (inv x) := by
        intro y w
        have h1 := hEx x y (op w (inv x))
        rw [hri' x w] at h1
        calc op (op x y) (op w (inv x))
            = op (op (op (op x y) (op w (inv x))) x) (inv x) := (hri x _).symm
          _ = op (op x (op y w)) (inv x) := by rw [← h1]
      have h2 := hstep (op u v) (inv v)
      rw [hri v u] at h2
      have hinv_xv : inv (op (inv v) (inv x)) = op x v := by
        rw [hrev', hinv2 x, hinv2 v]
      calc op x (op u v)
          = op (op (op x (op u v)) (op (inv v) (inv x))) (inv (op (inv v) (inv x))) :=
              (hri (op (inv v) (inv x)) _).symm
        _ = op (op (op x u) (inv x)) (op x v) := by rw [h2, hinv_xv]
    have hCC : IsCCOp op := ((reversive_cc_tfae (hInv.isReversiveOp hL)).out 1 3).mp hLCC
    exact ⟨hF, hCC⟩
  tfae_finish

/-- Corollary 29.12.9 (1): every extraloop is Moufang and diassociative. -/
theorem IsExtraOp.isMoufangOp_and_isDiassocOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hEx : IsExtraOp op) :
    IsMoufangOp op ∧ IsDiassocOp op e := by
  have h4 : IsMoufangOp op ∧ IsCCOp op := ((extra_loop_tfae hL).out 1 4).mp hEx
  have h5 : IsDiassocOp op e ∧ IsCCOp op := ((extra_loop_tfae hL).out 1 5).mp hEx
  exact ⟨h4.1, h5.1⟩

/-- Corollary 29.12.9 (2): a CC-loop is an extraloop iff it is diassociative. -/
theorem isExtraOp_iff_isDiassocOp_of_isCCOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hCC : IsCCOp op) :
    IsExtraOp op ↔ IsDiassocOp op e := by
  constructor
  · intro h
    have h5 : IsDiassocOp op e ∧ IsCCOp op := ((extra_loop_tfae hL).out 1 5).mp h
    exact h5.1
  · intro h
    exact ((extra_loop_tfae hL).out 5 1).mp (And.intro h hCC)

/-- Left division `x \ y := L_x⁻¹(y)` in a quasigroup. -/
noncomputable def leftDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (x y : M) : M :=
  (leftShiftEquiv hQ x)⁻¹ y

/-- Right division `y / x := R_x⁻¹(y)` in a quasigroup. -/
noncomputable def rightDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (y x : M) : M :=
  (rightShiftEquiv hQ x)⁻¹ y

lemma mul_leftDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (x y : M) :
    op x (leftDiv hQ x y) = y := by
  change leftShiftEquiv hQ x ((leftShiftEquiv hQ x).symm y) = y
  exact Equiv.apply_symm_apply _ y

lemma leftDiv_mul {op : M → M → M} (hQ : IsQuasigroupOp op) (x y : M) :
    leftDiv hQ x (op x y) = y := by
  change (leftShiftEquiv hQ x).symm (leftShiftEquiv hQ x y) = y
  exact Equiv.symm_apply_apply _ y

lemma rightDiv_mul {op : M → M → M} (hQ : IsQuasigroupOp op) (y x : M) :
    op (rightDiv hQ y x) x = y := by
  change rightShiftEquiv hQ x ((rightShiftEquiv hQ x).symm y) = y
  exact Equiv.apply_symm_apply _ y

lemma mul_rightDiv {op : M → M → M} (hQ : IsQuasigroupOp op) (y x : M) :
    rightDiv hQ (op y x) x = y := by
  change (rightShiftEquiv hQ x).symm (rightShiftEquiv hQ x y) = y
  exact Equiv.symm_apply_apply _ y

/-- Conjugation permutation `Φ_a := R_a⁻¹ L_a : x ↦ (a · x) / a` (§29.12). -/
noncomputable def lccConj {op : M → M → M} (hQ : IsQuasigroupOp op) (a : M) : Equiv.Perm M :=
  (rightShiftEquiv hQ a)⁻¹ * leftShiftEquiv hQ a

/-- Proposition 29.12.10: autotopism characterization of LCC-loops. -/
theorem lcc_loop_tfae {op : M → M → M} {e : M} (hL : IsLoopOp op e) :
    List.TFAE [
      IsLCCOp op,
      ∀ a b x : M, op a (op b x) = op (lccConj hL.2 a b) (op a x),
      ∀ a : M, IsAutotopism op (lccConj hL.2 a) (leftShiftEquiv hL.2 a) (leftShiftEquiv hL.2 a)
    ] := by
  tfae_have 1 → 2 := by
    intro hLCC a b x
    rcases hLCC a b with ⟨c, hc⟩
    have hce : op c a = op a b := by
      have h1 := hc e
      rw [(hL.1 b).1, (hL.1 a).1] at h1
      exact h1.symm
    have hceq : c = lccConj hL.2 a b := by
      apply (rightShiftEquiv hL.2 a).injective
      simp only [lccConj, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      exact hce
    rw [← hceq]
    exact hc x
  tfae_have 2 → 3 := fun h a x y => (h a x y).symm
  tfae_have 3 → 1 := fun h a b => ⟨lccConj hL.2 a b, fun x => (h a b x).symm⟩
  tfae_finish

/-- Left nucleus `N_λ = {x | ∀ a b, x · (a · b) = (x · a) · b}` (§29.12). -/
def leftNucleus (op : M → M → M) : Set M :=
  {x | ∀ a b : M, op x (op a b) = op (op x a) b}

/-- Middle nucleus `N_μ = {x | ∀ a b, a · (x · b) = (a · x) · b}` (§29.12). -/
def middleNucleus (op : M → M → M) : Set M :=
  {x | ∀ a b : M, op a (op x b) = op (op a x) b}

/-- Right nucleus `N_ρ = {x | ∀ a b, a · (b · x) = (a · b) · x}` (§29.12). -/
def rightNucleus (op : M → M → M) : Set M :=
  {x | ∀ a b : M, op a (op b x) = op (op a b) x}

/-- Nucleus `N = N_λ ∩ N_μ ∩ N_ρ` (§29.12). -/
def nucleus (op : M → M → M) : Set M :=
  leftNucleus op ∩ middleNucleus op ∩ rightNucleus op

/-- Lemma 29.12.12: properties of `N_λ` and `lccConj` in an LCC-loop. -/
lemma lcc_leftNucleus_props {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLCC : IsLCCOp op) (x a : M) :
    ((x ∈ leftNucleus op ∨ lccConj hL.2 a x ∈ leftNucleus op) →
      ∀ y : M, lccConj hL.2 a (op x y) = op (lccConj hL.2 a x) (lccConj hL.2 a y)) ∧
    (x ∈ leftNucleus op →
      ∀ y z : M, op (lccConj hL.2 a (op x y)) z =
        op (lccConj hL.2 a x) (op (lccConj hL.2 a y) z)) ∧
    (x ∈ leftNucleus op ↔ lccConj hL.2 a x ∈ leftNucleus op) ∧
    (x ∈ leftNucleus op ↔ x ∈ middleNucleus op) := by
  have h2 : ∀ u v w : M, op u (op v w) = op (lccConj hL.2 u v) (op u w) :=
    ((lcc_loop_tfae hL).out 1 2).mp hLCC
  have hconj_mul : ∀ u v : M, op (lccConj hL.2 u v) u = op u v := fun u v => by
    have h := h2 u v e
    rw [(hL.1 v).1, (hL.1 u).1] at h
    exact h.symm
  have hp1 : (x ∈ leftNucleus op ∨ lccConj hL.2 a x ∈ leftNucleus op) →
      ∀ y : M, lccConj hL.2 a (op x y) = op (lccConj hL.2 a x) (lccConj hL.2 a y) := by
    intro hor y
    rcases hor with hx | hxa
    · rcases (hL.2 a e).1.exists with ⟨z, haz⟩
      have h1 : op (lccConj hL.2 a (op x y)) (op a z) =
          op (lccConj hL.2 a x) (op (lccConj hL.2 a y) (op a z)) := by
        rw [← h2 a (op x y) z, ← hx y z, h2 a x (op y z), h2 a y z]
      rw [haz, (hL.1 _).1, (hL.1 _).1] at h1
      exact h1
    · have h1 : op (lccConj hL.2 a (op x y)) a =
        op (op (lccConj hL.2 a x) (lccConj hL.2 a y)) a := by
        rw [hconj_mul a (op x y), h2 a x y, ← hconj_mul a y, hxa (lccConj hL.2 a y) a]
      exact (hL.2 a _).2.unique h1 rfl
  have hp2 : x ∈ leftNucleus op →
      ∀ y z : M, op (lccConj hL.2 a (op x y)) z =
        op (lccConj hL.2 a x) (op (lccConj hL.2 a y) z) := by
    intro hx y z
    rcases (hL.2 a z).1.exists with ⟨w, haw⟩
    rw [← haw, ← h2 a (op x y) w, ← hx y w, h2 a x (op y w), h2 a y w]
  have hp3 : x ∈ leftNucleus op ↔ lccConj hL.2 a x ∈ leftNucleus op := by
    constructor
    · intro hx y z
      let w := (lccConj hL.2 a)⁻¹ y
      have hwa : lccConj hL.2 a w = y := Equiv.apply_symm_apply _ y
      rw [← hwa, ← hp1 (Or.inl hx) w, hp2 hx w z]
    · intro hxa y z
      have h1 : op a (op (op x y) z) = op a (op x (op y z)) := by
        calc op a (op (op x y) z)
            = op (lccConj hL.2 a (op x y)) (op a z) := h2 a (op x y) z
          _ = op (op (lccConj hL.2 a x) (lccConj hL.2 a y)) (op a z) := by
                rw [hp1 (Or.inr hxa) y]
          _ = op (lccConj hL.2 a x) (op (lccConj hL.2 a y) (op a z)) :=
                (hxa (lccConj hL.2 a y) (op a z)).symm
          _ = op a (op x (op y z)) := by rw [← h2 a y z, ← h2 a x (op y z)]
      exact ((hL.2 a _).1.unique h1 rfl).symm
  have hp4 : x ∈ leftNucleus op ↔ x ∈ middleNucleus op := by
    constructor
    · intro hx y z
      let w := (lccConj hL.2 x)⁻¹ y
      have hwx : lccConj hL.2 x w = y := Equiv.apply_symm_apply _ y
      have h1 : ∀ u : M, op y (op x u) = op (op x w) u := fun u => by
        rw [← hwx, ← h2 x w u, hx w u]
      have hyx : op y x = op x w := by
        have := h1 e
        rwa [(hL.1 x).1, (hL.1 _).1] at this
      rw [h1 z, hyx]
    · intro hx y z
      rw [h2 x y z, hx (lccConj hL.2 x y) z, hconj_mul x y]
  exact ⟨hp1, hp2, hp3, hp4⟩

/-- Theorem 29.12.11 (Basarab, 1991; Drápal, 2004): in every LCC-loop, `N_λ = N_μ`, and this
set is a normal subgroup. -/
theorem lcc_leftNucleus_eq_middleNucleus_normalSubgroup {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hLCC : IsLCCOp op) :
    leftNucleus op = middleNucleus op ∧
    IsSubgroupOp op e (leftNucleus op) ∧
    IsNormalMagmaSubset op (leftNucleus op) := by
  have h2 : ∀ u v w : M, op u (op v w) = op (lccConj hL.2 u v) (op u w) :=
    ((lcc_loop_tfae hL).out 1 2).mp hLCC
  have hconj_mul : ∀ u v : M, op (lccConj hL.2 u v) u = op u v := fun u v => by
    have h := h2 u v e
    rw [(hL.1 v).1, (hL.1 u).1] at h
    exact h.symm
  have heq : leftNucleus op = middleNucleus op :=
    Set.ext fun x => (lcc_leftNucleus_props hL hLCC x e).2.2.2
  have hsub : IsSubmagma op (leftNucleus op) := by
    intro a ha b hb x y
    rw [← ha b (op x y), hb x y, ha (op b x) y, ha b x]
  have heN : e ∈ leftNucleus op := fun a b => by rw [(hL.1 _).2, (hL.1 a).2]
  have hinv : ∀ a ∈ leftNucleus op, ∃ a' ∈ leftNucleus op, op a a' = e ∧ op a' a = e := by
    intro a ha
    rcases (hL.2 a e).1.exists with ⟨a', haa'⟩
    have ha'N : a' ∈ leftNucleus op := by
      intro x y
      have h1 : op a (op (op a' x) y) = op a (op a' (op x y)) := by
        calc op a (op (op a' x) y)
            = op (op a (op a' x)) y := ha (op a' x) y
          _ = op (op (op a a') x) y := by rw [ha a' x]
          _ = op x y := by rw [haa', (hL.1 x).2]
          _ = op (op a a') (op x y) := by rw [haa', (hL.1 _).2]
          _ = op a (op a' (op x y)) := (ha a' (op x y)).symm
      exact ((hL.2 a _).1.unique h1 rfl).symm
    have ha'a : op a' a = e := by
      have h1 : op (op a' a) a' = op e a' := by
        rw [← ha'N a a', haa', (hL.1 a').1, (hL.1 a').2]
      exact (hL.2 a' _).2.unique h1 rfl
    exact ⟨a', ha'N, haa', ha'a⟩
  have hSG : IsSubgroupOp op e (leftNucleus op) := by
    refine ⟨⟨hsub, fun a ha b hb => ?_⟩, heN, fun x hx y _ z _ => (hx y z).symm⟩
    rcases hinv a ha with ⟨a', ha', haa', ha'a⟩
    refine ⟨⟨op a' b, hsub a' ha' b hb, ?_⟩, ⟨op b a', hsub b hb a' ha', ?_⟩⟩
    · rw [ha a' b, haa', (hL.1 b).2]
    · have ha'M : a' ∈ middleNucleus op := heq ▸ ha'
      rw [← ha'M b a, ha'a, (hL.1 b).1]
  have hNorm : IsNormalMagmaSubset op (leftNucleus op) := by
    have hcomm : ∀ x : M, leftCoset op x (leftNucleus op) = rightCoset op (leftNucleus op) x := by
      intro x
      ext z
      constructor
      · rintro ⟨a, ha, rfl⟩
        have hax : lccConj hL.2 x a ∈ leftNucleus op :=
          (lcc_leftNucleus_props hL hLCC a x).2.2.1.mp ha
        exact ⟨lccConj hL.2 x a, hax, hconj_mul x a⟩
      · rintro ⟨a, ha, rfl⟩
        let b := (lccConj hL.2 x)⁻¹ a
        have hbx : lccConj hL.2 x b = a := Equiv.apply_symm_apply _ a
        have hb : b ∈ leftNucleus op :=
          (lcc_leftNucleus_props hL hLCC b x).2.2.1.mpr (hbx.symm ▸ ha)
        exact ⟨b, hb, (hconj_mul x b).symm.trans (by rw [hbx])⟩
    have hmid : ∀ x y : M,
        rightCoset op (leftCoset op x (leftNucleus op)) y =
          leftCoset op x (rightCoset op (leftNucleus op) y) := by
      intro x y
      ext z
      simp only [rightCoset, leftCoset, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have haM : a ∈ middleNucleus op := heq ▸ ha
        exact ⟨op a y, ⟨a, ha, rfl⟩, haM x y⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have haM : a ∈ middleNucleus op := heq ▸ ha
        exact ⟨op x a, ⟨a, ha, rfl⟩, (haM x y).symm⟩
    have hleft : ∀ x y : M,
        rightCoset op (leftNucleus op) (op x y) =
          rightCoset op (rightCoset op (leftNucleus op) x) y := by
      intro x y
      ext z
      simp only [rightCoset, Set.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨op a x, ⟨a, ha, rfl⟩, (ha x y).symm⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, ha x y⟩
    rw [isNormalSubset_iff_three]
    intro x y
    refine ⟨hmid x y, ?_, hcomm x⟩
    calc leftCoset op x (leftCoset op y (leftNucleus op))
        = leftCoset op x (rightCoset op (leftNucleus op) y) := by rw [hcomm y]
      _ = rightCoset op (leftCoset op x (leftNucleus op)) y := (hmid x y).symm
      _ = rightCoset op (rightCoset op (leftNucleus op) x) y := by rw [hcomm x]
      _ = rightCoset op (leftNucleus op) (op x y) := (hleft x y).symm
      _ = leftCoset op (op x y) (leftNucleus op) := (hcomm (op x y)).symm
  exact ⟨heq, hSG, hNorm⟩

/-- Lemma 29.12.14: if `(α, 1, γ)` is an autotopism of a loop, then `α = γ = L_a` with
`a = α e ∈ N_λ`. -/
lemma autotopism_mid_id {op : M → M → M} {e : M} (hL : IsLoopOp op e)
    {α γ : Equiv.Perm M} (h : IsAutotopism op α 1 γ) :
    α = γ ∧ α = leftShiftEquiv hL.2 (α e) ∧ α e ∈ leftNucleus op := by
  have hαγ : α = γ := Equiv.ext fun x => by
    have h1 := h x e
    change op (α x) e = γ (op x e) at h1
    rwa [(hL.1 _).1, (hL.1 x).1] at h1
  subst hαγ
  have hαL : α = leftShiftEquiv hL.2 (α e) := Equiv.ext fun y => by
    have h1 := h e y
    change op (α e) y = α (op e y) at h1
    rw [(hL.1 y).2] at h1
    exact h1.symm
  refine ⟨rfl, hαL, fun x y => ?_⟩
  have h1 := h x y
  change op (α x) y = α (op x y) at h1
  rw [hαL] at h1
  exact h1.symm

/-- Lemma 29.12.15: division identity in a CC-loop. -/
lemma cc_div_identity {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hCC : IsCCOp op)
    (x y z v : M) :
    op x (leftDiv hL.2 v (op y z)) =
      op (rightDiv hL.2 (op x (leftDiv hL.2 v y)) (leftDiv hL.2 v x))
        (leftDiv hL.2 v (op x z)) := by
  -- Define `op' a b := op a (leftDiv hL.2 v b)`; `R_v` is an isomorphism `(M, op) ≃ (M, op')`.
  let op' : M → M → M := fun a b => op a (leftDiv hL.2 v b)
  have hiso : ∀ a b : M, op (op a b) v = op' (op a v) (op b v) := by
    intro a b
    rcases hCC.2 v b with ⟨c, hc⟩
    have hce : op v c = op b v := by
      have h1 := hc e
      rw [(hL.1 b).2, (hL.1 v).2] at h1
      exact h1.symm
    have hceq : c = leftDiv hL.2 v (op b v) := by
      rw [← hce, leftDiv_mul]
    rw [hc a, hceq]
  -- Transfer LCC from `(M, op)` to `(M, op')`.
  have hLCC' : IsLCCOp op' := by
    intro a b
    let a₀ := rightDiv hL.2 a v
    let b₀ := rightDiv hL.2 b v
    rcases hCC.1 a₀ b₀ with ⟨c₀, hc₀⟩
    refine ⟨op c₀ v, fun w => ?_⟩
    let w₀ := rightDiv hL.2 w v
    have ha : op a₀ v = a := rightDiv_mul hL.2 a v
    have hb : op b₀ v = b := rightDiv_mul hL.2 b v
    have hw : op w₀ v = w := rightDiv_mul hL.2 w v
    calc op' a (op' b w)
        = op' (op a₀ v) (op' (op b₀ v) (op w₀ v)) := by rw [ha, hb, hw]
      _ = op (op a₀ (op b₀ w₀)) v := by rw [← hiso b₀ w₀, ← hiso a₀ (op b₀ w₀)]
      _ = op (op c₀ (op a₀ w₀)) v := by rw [hc₀ w₀]
      _ = op' (op c₀ v) (op' (op a₀ v) (op w₀ v)) := by rw [hiso c₀ (op a₀ w₀), hiso a₀ w₀]
      _ = op' (op c₀ v) (op' a w) := by rw [ha, hw]
  rcases hLCC' x y with ⟨h, hh⟩
  have hh' : ∀ w : M, op x (leftDiv hL.2 v (op y w)) = op h (leftDiv hL.2 v (op x w)) := fun w => by
    have h1 := hh (op v w)
    change op x (leftDiv hL.2 v (op y (leftDiv hL.2 v (op v w)))) =
      op h (leftDiv hL.2 v (op x (leftDiv hL.2 v (op v w)))) at h1
    rwa [leftDiv_mul] at h1
  have hheq : h = rightDiv hL.2 (op x (leftDiv hL.2 v y)) (leftDiv hL.2 v x) := by
    have h1 := hh' e
    rw [(hL.1 y).1, (hL.1 x).1] at h1
    rw [h1, mul_rightDiv]
  rw [← hheq]
  exact hh' z

/-- Lemma 29.12.16: in a CC-loop, `(x · (v \ e)) / (v \ x) ∈ N_λ`. -/
lemma cc_div_mem_leftNucleus {op : M → M → M} {e : M} (hL : IsLoopOp op e) (hCC : IsCCOp op)
    (x v : M) :
    rightDiv hL.2 (op x (leftDiv hL.2 v e)) (leftDiv hL.2 v x) ∈ leftNucleus op := by
  let α : Equiv.Perm M :=
    (rightShiftEquiv hL.2 (leftDiv hL.2 v x))⁻¹ * leftShiftEquiv hL.2 x *
      (leftShiftEquiv hL.2 v)⁻¹
  let β : Equiv.Perm M := (leftShiftEquiv hL.2 v)⁻¹ * leftShiftEquiv hL.2 x
  let γ : Equiv.Perm M := leftShiftEquiv hL.2 x * (leftShiftEquiv hL.2 v)⁻¹
  have hU : IsAutotopism op α β γ := fun y z => (cc_div_identity hL hCC x y z v).symm
  have hauto : ∀ a : M,
      IsAutotopism op (lccConj hL.2 a) (leftShiftEquiv hL.2 a) (leftShiftEquiv hL.2 a) :=
    ((lcc_loop_tfae hL).out 1 3).mp hCC.1
  have hLx := hauto x
  have hLv := hauto v
  have hV : IsAutotopism op ((lccConj hL.2 x)⁻¹ * lccConj hL.2 v)
      ((leftShiftEquiv hL.2 x)⁻¹ * leftShiftEquiv hL.2 v)
      ((leftShiftEquiv hL.2 x)⁻¹ * leftShiftEquiv hL.2 v) := hLx.inv.mul hLv
  have hUV := hU.mul hV
  have hmid : β * ((leftShiftEquiv hL.2 x)⁻¹ * leftShiftEquiv hL.2 v) = 1 := by
    simp only [β]; group
  rw [hmid] at hUV
  have hmem := (autotopism_mid_id hL hUV).2.2
  have hconj_e : ∀ a : M, lccConj hL.2 a e = e := fun a => by
    apply (rightShiftEquiv hL.2 a).injective
    simp only [lccConj, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    change op a e = op e a
    rw [(hL.1 a).1, (hL.1 a).2]
  have hconj_inv_e : (lccConj hL.2 x)⁻¹ e = e :=
    (Equiv.Perm.eq_inv_iff_eq.mpr (hconj_e x)).symm
  have heval : (α * ((lccConj hL.2 x)⁻¹ * lccConj hL.2 v)) e =
      rightDiv hL.2 (op x (leftDiv hL.2 v e)) (leftDiv hL.2 v x) := by
    simp only [Equiv.Perm.mul_apply, hconj_e v, hconj_inv_e]
    rfl
  rwa [heval] at hmem

/-- Theorem 29.12.13 (Basarab, 1991): in every CC-loop `M`, `N = N_λ = N_μ = N_ρ` is a normal
subgroup, and the quotient loop `M / N` is a commutative group. -/
theorem cc_nucleus_normalSubgroup_and_quotient_abelian {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hCC : IsCCOp op) :
    (nucleus op = leftNucleus op ∧ leftNucleus op = middleNucleus op ∧
      middleNucleus op = rightNucleus op) ∧
    ∃ (hSG : IsSubgroupOp op e (nucleus op)) (hN : IsNormalMagmaSubset op (nucleus op)),
      IsCommOp (normalQuotientOp hL hSG.1 hSG.2.1 hN) ∧
      IsAssocOp (normalQuotientOp hL hSG.1 hSG.2.1 hN) := by
  have h1 := lcc_leftNucleus_eq_middleNucleus_normalSubgroup hL hCC.1
  have h2 := lcc_leftNucleus_eq_middleNucleus_normalSubgroup (isLoopOp_mirrorOp hL)
    ((isLCCOp_mirrorOp_iff op).mpr hCC.2)
  have hN_l_m : leftNucleus op = middleNucleus op := h1.1
  have hN_r_m : rightNucleus op = middleNucleus op := by
    have hmir_l : leftNucleus (mirrorOp op) = rightNucleus op := by
      ext x; simp only [leftNucleus, rightNucleus, mirrorOp, Set.mem_ofPred_eq]
      exact ⟨fun h a b => (h b a).symm, fun h a b => (h b a).symm⟩
    have hmir_m : middleNucleus (mirrorOp op) = middleNucleus op := by
      ext x; simp only [middleNucleus, mirrorOp, Set.mem_ofPred_eq]
      exact ⟨fun h a b => (h b a).symm, fun h a b => (h b a).symm⟩
    rw [← hmir_l, ← hmir_m]
    exact h2.1
  have hN_eq : nucleus op = leftNucleus op := by
    rw [nucleus, hN_l_m, hN_r_m, Set.inter_self, Set.inter_self]
  have hSG : IsSubgroupOp op e (nucleus op) := hN_eq.symm ▸ h1.2.1
  have hNorm : IsNormalMagmaSubset op (nucleus op) := hN_eq.symm ▸ h1.2.2
  refine ⟨⟨hN_eq, hN_l_m, hN_r_m.symm⟩, hSG, hNorm, ?_⟩
  let qop := normalQuotientOp hL hSG.1 hSG.2.1 hNorm
  let qe := Quotient.mk (@normalSubloopSetoid M op (nucleus op)) e
  have hLq : IsLoopOp qop qe := normalQuotientOp_isLoopOp hL hSG.1 hSG.2.1 hNorm
  -- Use Prop 29.1.3: suffices to show `qop qx (qop qy qz) = qop qy (qop qx qz)`.
  rw [isCommOp_and_isAssocOp_iff_left_comm hLq.1]
  intro qx qy qz
  rcases Quotient.exists_rep qx with ⟨x, rfl⟩
  rcases Quotient.exists_rep qy with ⟨y, rfl⟩
  rcases Quotient.exists_rep qz with ⟨z, rfl⟩
  -- In `M / N`, `q` preserves LCC: `qop ⟦x⟧ (qop ⟦y⟧ ⟦w⟧) = qop ⟦c⟧ (qop ⟦x⟧ ⟦w⟧)`.
  rcases hCC.1 x y with ⟨c, hc⟩
  have hq_cc : ∀ w : M,
      qop (Quotient.mk _ x) (qop (Quotient.mk _ y) (Quotient.mk _ w)) =
        qop (Quotient.mk _ c) (qop (Quotient.mk _ x) (Quotient.mk _ w)) := fun w =>
    Quotient.sound (by rw [hc w])
  -- Show `⟦c⟧ = ⟦y⟧` using Lemma 29.12.16.
  have hmem : rightDiv hL.2 (op y (leftDiv hL.2 x e)) (leftDiv hL.2 x y) ∈ nucleus op := by
    rw [hN_eq]; exact cc_div_mem_leftNucleus hL hCC y x
  have hq_mem : Quotient.mk (@normalSubloopSetoid M op (nucleus op))
      (rightDiv hL.2 (op y (leftDiv hL.2 x e)) (leftDiv hL.2 x y)) = qe :=
    Quotient.sound (by
      change leftCoset op _ (nucleus op) = leftCoset op e (nucleus op)
      rw [leftCoset_eq_self_of_isSubloop hSG.1 hmem, leftCoset_eq_self_of_isSubloop hSG.1 hSG.2.1])
  have hq_div : qop (Quotient.mk _ y) (Quotient.mk _ (leftDiv hL.2 x e)) =
      Quotient.mk _ (leftDiv hL.2 x y) := by
    calc qop (Quotient.mk _ y) (Quotient.mk _ (leftDiv hL.2 x e))
        = Quotient.mk _ (op y (leftDiv hL.2 x e)) := rfl
      _ = Quotient.mk _ (op (rightDiv hL.2 (op y (leftDiv hL.2 x e)) (leftDiv hL.2 x y))
            (leftDiv hL.2 x y)) := congrArg (Quotient.mk _) (rightDiv_mul hL.2 _ _).symm
      _ = qop (Quotient.mk _ (rightDiv hL.2 (op y (leftDiv hL.2 x e)) (leftDiv hL.2 x y)))
            (Quotient.mk _ (leftDiv hL.2 x y)) := rfl
      _ = qop qe (Quotient.mk _ (leftDiv hL.2 x y)) := by rw [hq_mem]
      _ = Quotient.mk _ (leftDiv hL.2 x y) := (hLq.1 _).2
  have hcy : Quotient.mk (@normalSubloopSetoid M op (nucleus op)) c = Quotient.mk _ y := by
    have h1 := hq_cc (leftDiv hL.2 x e)
    have hxe : qop (Quotient.mk _ x) (Quotient.mk _ (leftDiv hL.2 x e)) = qe :=
      congrArg (Quotient.mk _) (mul_leftDiv hL.2 x e)
    rw [hxe, (hLq.1 _).1, hq_div] at h1
    rw [← h1]
    exact congrArg (Quotient.mk _) (mul_leftDiv hL.2 x y)
  rw [hq_cc z, hcy]

end ConjugacyClosed

end Liner
