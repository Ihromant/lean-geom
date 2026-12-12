import LeanGeom.Liner.Playfair
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# Chapter 4 Examples

Formalization of:
- **Example 4.1.11 (Hall, 1960)**: an 81-point Hall (hence Playfair) liner on `𝔽₃⁴`
  that is not 4-ranked (and hence not regular).
- **Example 4.4.7**: the Hall liner on any group `G` of exponent 3 via `x ∘ y = x y⁻¹ x`,
  which is regular if and only if `G` is nilpotent of class at most 2.
- **Example 4.5.7 (Ivan Hetman)**: There exists a non-regular, ranked, balanced, affine
Steiner liner on `ZMod 15` of rank `3` and cardinality `15`.
-/

open Set Cardinal

namespace Liner.Examples

/-! ## Example 4.1.11 (Hall, 1960) -/

section Hall81

/-- Underlying point set `𝔽₃⁴` of Hall's 81-point liner. -/
abbrev Hall81 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3

/-- The midpoint operation on `Hall81`:
`x ∘ y = -(x + y) + (x₁ - y₁)(x₂ y₃ - x₃ y₂) e₀`. -/
def hall81Mid (x y : Hall81) : Hall81 :=
  ( -(x.1 + y.1) + (x.2.1 - y.2.1) * (x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1)
  , -(x.2.1 + y.2.1)
  , -(x.2.2.1 + y.2.2.1)
  , -(x.2.2.2 + y.2.2.2) )

private lemma zmod3_three_mul (a : ZMod 3) : (3 : ZMod 3) * a = 0 := by
  fin_cases a <;> decide

private lemma zmod3_eq_of_sub_eq_three_mul {a b c : ZMod 3} (h : a - b = 3 * c) : a = b := by
  rw [zmod3_three_mul] at h
  exact sub_eq_zero.mp h

lemma hall81Mid_idemp : IsIdempOp hall81Mid := by
  rintro ⟨x0, x1, x2, x3⟩
  refine Prod.ext (zmod3_eq_of_sub_eq_three_mul (c := -x0) (by dsimp only [hall81Mid]; ring))
    (Prod.ext (zmod3_eq_of_sub_eq_three_mul (c := -x1) (by dsimp only [hall81Mid]; ring))
      (Prod.ext (zmod3_eq_of_sub_eq_three_mul (c := -x2) (by dsimp only [hall81Mid]; ring))
        (zmod3_eq_of_sub_eq_three_mul (c := -x3) (by dsimp only [hall81Mid]; ring))))

lemma hall81Mid_comm : IsCommOp hall81Mid := by
  rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
  refine Prod.ext (by dsimp only [hall81Mid]; ring)
    (Prod.ext (by dsimp only [hall81Mid]; ring)
      (Prod.ext (by dsimp only [hall81Mid]; ring)
        (by dsimp only [hall81Mid]; ring)))

lemma hall81Mid_invol : IsInvolOp hall81Mid := by
  rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩
  refine Prod.ext
    (zmod3_eq_of_sub_eq_three_mul
      (c := -x1 * (x2 * y3 - x3 * y2)) (by dsimp only [hall81Mid]; ring))
    (Prod.ext (by dsimp only [hall81Mid]; ring)
      (Prod.ext (by dsimp only [hall81Mid]; ring)
        (by dsimp only [hall81Mid]; ring)))

lemma hall81Mid_selfDistrib : IsSelfDistribOp hall81Mid := by
  rintro ⟨x0, x1, x2, x3⟩ ⟨y0, y1, y2, y3⟩ ⟨z0, z1, z2, z3⟩
  refine Prod.ext
    (zmod3_eq_of_sub_eq_three_mul
      (c := -x0 - y1 * (x2 * y3 - x3 * y2) - z1 * (x2 * z3 - x3 * z2))
      (by dsimp only [hall81Mid]; ring))
    (Prod.ext (zmod3_eq_of_sub_eq_three_mul (c := -x1) (by dsimp only [hall81Mid]; ring))
      (Prod.ext (zmod3_eq_of_sub_eq_three_mul (c := -x2) (by dsimp only [hall81Mid]; ring))
        (zmod3_eq_of_sub_eq_three_mul (c := -x3) (by dsimp only [hall81Mid]; ring))))

/-- **Example 4.1.11 (Hall, 1960)**: There exists a Playfair (in fact, Hall) liner of
cardinality `81` which is not `4`-ranked (and hence not regular). -/
theorem example_4_1_11 :
    ∃ inst : Liner Hall81,
      @IsHall Hall81 inst ∧ @IsPlayfair Hall81 inst ∧
      ¬ @IsKRanked Hall81 inst 4 ∧ ¬ @IsRegular Hall81 inst ∧ #Hall81 = 81 := by
  rcases isSteiner_of_invol_idemp_comm_magma hall81Mid
      hall81Mid_invol hall81Mid_idemp hall81Mid_comm with ⟨inst, hL, hS⟩
  let : Liner Hall81 := inst
  have hmid_eq : ∀ x y : Hall81, midpoint hS x y = hall81Mid x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [midpoint_self, hall81Mid_idemp]
    · have hmem : hall81Mid x y ∈ line x y := (hL x (hall81Mid x y) y).mpr (by simp)
      have hne1 : hall81Mid x y ≠ x := fun h => hxy (by
        have := hall81Mid_invol x y; rw [h, hall81Mid_idemp] at this; exact this)
      have hne2 : hall81Mid x y ≠ y := fun h => hxy (by
        have := hall81Mid_invol y x; rw [hall81Mid_comm y x, h, hall81Mid_idemp] at this
        exact this.symm)
      exact midpoint_eq_of_mem hS hmem hne1 hne2
  have hSD : IsSelfDistribOp (midpoint hS) := by
    intro x y z; simp only [hmid_eq]; exact hall81Mid_selfDistrib x y z
  have hHall_sd : IsHall Hall81 ↔ IsSelfDistribOp (midpoint hS) :=
    (hall_steiner_tfae hS).out 1 3
  have hHall : IsHall Hall81 := hHall_sd.mpr hSD
  have hPlay : IsPlayfair Hall81 := (isHall_iff_isSteiner_and_isPlayfair.mp hHall).2
  have hNotAssoc : ¬ ∀ e : Hall81, IsAssocOp (steinerLoopOp hS e) := by
    intro hA
    let e : Hall81 := (0, 0, 0, 0)
    let e1 : Hall81 := (0, 1, 0, 0)
    let e2 : Hall81 := (0, 0, 1, 0)
    let e3 : Hall81 := (0, 0, 0, 1)
    have hEq := hA e e1 e2 e3
    simp only [steinerLoopOp, hmid_eq] at hEq
    exact (by decide : hall81Mid e (hall81Mid (hall81Mid e (hall81Mid e1 e2)) e3) ≠
      hall81Mid e (hall81Mid e1 (hall81Mid e (hall81Mid e2 e3)))) hEq
  have h48 : IsKRanked Hall81 4 ↔ ∀ e : Hall81, IsAssocOp (steinerLoopOp hS e) :=
    (hall_regular_tfae hHall).out 4 8
  have h18 : IsRegular Hall81 ↔ ∀ e : Hall81, IsAssocOp (steinerLoopOp hS e) :=
    (hall_regular_tfae hHall).out 1 8
  have hCard : #Hall81 = 81 := by simp [Hall81]
  exact ⟨inst, hHall, hPlay, fun h4 => hNotAssoc (h48.mp h4),
    fun hReg => hNotAssoc (h18.mp hReg), hCard⟩

end Hall81

/-! ## Example 4.4.7 (Hall liners from groups of exponent 3) -/

section ExpThreeGroup

variable {G : Type*} [Group G]

/-- The midpoint operation `x ∘ y := x y⁻¹ x` on a group `G`. -/
def exp3Mid (x y : G) : G := x * y⁻¹ * x

lemma exp3Mid_idemp : IsIdempOp (exp3Mid (G := G)) := fun x => by
  simp [exp3Mid]

lemma exp3Mid_invol : IsInvolOp (exp3Mid (G := G)) := fun x y => by
  simp only [exp3Mid]; group

lemma exp3Mid_comm (hexp : ∀ x : G, x * x * x = 1) : IsCommOp (exp3Mid (G := G)) := by
  intro x y
  have h3 : (x⁻¹ * y) * (x⁻¹ * y) * (x⁻¹ * y) = 1 := hexp (x⁻¹ * y)
  calc x * y⁻¹ * x
      = (x * y⁻¹ * x) * ((x⁻¹ * y) * (x⁻¹ * y) * (x⁻¹ * y)) := by rw [h3, mul_one]
    _ = y * x⁻¹ * y := by group

lemma exp3Mid_selfDistrib : IsSelfDistribOp (exp3Mid (G := G)) := fun x y z => by
  simp only [exp3Mid]; group

/-- **Example 4.4.7**: Every group `G` of exponent `3` endowed with `x ∘ y = x y⁻¹ x`
is a Hall liner, and this Hall liner is regular if and only if `G` is nilpotent of
class at most `2` (i.e., every commutator is central). -/
theorem example_4_4_7 (hexp : ∀ x : G, x * x * x = 1) :
    ∃ inst : Liner G,
      (∀ x y z : G, inst.L x y z ↔ y ∈ ({x, z, x * z⁻¹ * x} : Set G)) ∧
      @IsHall G inst ∧
      (@IsRegular G inst ↔
        ∀ x y z : G, (x * y * x⁻¹ * y⁻¹) * z = z * (x * y * x⁻¹ * y⁻¹)) := by
  rcases isSteiner_of_invol_idemp_comm_magma (exp3Mid (G := G))
      exp3Mid_invol exp3Mid_idemp (exp3Mid_comm hexp) with ⟨inst, hL, hS⟩
  let : Liner G := inst
  have hmid_eq : ∀ x y : G, midpoint hS x y = x * y⁻¹ * x := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [midpoint_self]; simp
    · have hmem : exp3Mid x y ∈ line x y := (hL x (exp3Mid x y) y).mpr (by simp)
      have hne1 : exp3Mid x y ≠ x := fun h => hxy (by
        have := exp3Mid_invol x y; rw [h, exp3Mid_idemp] at this; exact this)
      have hne2 : exp3Mid x y ≠ y := fun h => hxy (by
        have := exp3Mid_invol y x; rw [exp3Mid_comm hexp y x, h, exp3Mid_idemp] at this
        exact this.symm)
      exact midpoint_eq_of_mem hS hmem hne1 hne2
  have hSD : IsSelfDistribOp (midpoint hS) := by
    intro x y z; simp only [hmid_eq]; exact exp3Mid_selfDistrib x y z
  have hHall_sd : IsHall G ↔ IsSelfDistribOp (midpoint hS) :=
    (hall_steiner_tfae hS).out 1 3
  have hHall : IsHall G := hHall_sd.mpr hSD
  have h18 : IsRegular G ↔ ∀ e : G, IsAssocOp (steinerLoopOp hS e) :=
    (hall_regular_tfae hHall).out 1 8
  have hloop_eq : ∀ e x y : G, steinerLoopOp hS e x y = e * x⁻¹ * y * x⁻¹ * e := by
    intro e x y
    simp only [steinerLoopOp, hmid_eq]; group
  refine ⟨inst, hL, hHall, h18.trans ⟨?_, ?_⟩⟩
  · intro hAssoc x y z
    have hA1 := hAssoc 1
    have hcomm1 : ∀ a b : G, steinerLoopOp hS 1 a b = steinerLoopOp hS 1 b a :=
      (steinerLoopOp_isCommLoop_exp3 hS 1).1
    have h1 : x * y * (x⁻¹ * y⁻¹ * (z * x * y) * y⁻¹ * x⁻¹) =
        x * y * (y⁻¹ * x⁻¹ * (z * x * y) * x⁻¹ * y⁻¹) := by
      congr 1
      have hl : x⁻¹ * y⁻¹ * (z * x * y) * y⁻¹ * x⁻¹ =
          steinerLoopOp hS 1 x (steinerLoopOp hS 1 y (z * x * y)) := by
        simp only [hloop_eq]; group
      have hr : y⁻¹ * x⁻¹ * (z * x * y) * x⁻¹ * y⁻¹ =
          steinerLoopOp hS 1 y (steinerLoopOp hS 1 x (z * x * y)) := by
        simp only [hloop_eq]; group
      rw [hl, hr, ← hA1 x y, hcomm1 x y, hA1 y x]
    calc (x * y * x⁻¹ * y⁻¹) * z
        = x * y * (x⁻¹ * y⁻¹ * (z * x * y) * y⁻¹ * x⁻¹) := by group
      _ = x * y * (y⁻¹ * x⁻¹ * (z * x * y) * x⁻¹ * y⁻¹) := h1
      _ = z * (x * y * x⁻¹ * y⁻¹) := by group
  · intro hNil e x y z
    have hcomm := (steinerLoopOp_isCommLoop_exp3 hS e).1
    have hcen : (z * e⁻¹ * (x * e⁻¹) * (z * e⁻¹)⁻¹ * (x * e⁻¹)⁻¹) * (y * x⁻¹ * e * z⁻¹) =
        (y * x⁻¹ * e * z⁻¹) * (z * e⁻¹ * (x * e⁻¹) * (z * e⁻¹)⁻¹ * (x * e⁻¹)⁻¹) :=
      hNil (z * e⁻¹) (x * e⁻¹) (y * x⁻¹ * e * z⁻¹)
    have hsimp : e * x⁻¹ * e * z⁻¹ * (z * e⁻¹ * (x * e⁻¹) * (z * e⁻¹)⁻¹ * (x * e⁻¹)⁻¹ *
          (y * x⁻¹ * e * z⁻¹)) * e =
        e * x⁻¹ * e * z⁻¹ * ((y * x⁻¹ * e * z⁻¹) *
          (z * e⁻¹ * (x * e⁻¹) * (z * e⁻¹)⁻¹ * (x * e⁻¹)⁻¹)) * e := by
      rw [hcen]
    have hgoal : steinerLoopOp hS e z (steinerLoopOp hS e x y) =
        steinerLoopOp hS e x (steinerLoopOp hS e z y) := by
      simp only [hloop_eq]
      calc e * z⁻¹ * (e * x⁻¹ * y * x⁻¹ * e) * z⁻¹ * e
          = e * x⁻¹ * e * z⁻¹ * (z * e⁻¹ * (x * e⁻¹) * (z * e⁻¹)⁻¹ * (x * e⁻¹)⁻¹ *
              (y * x⁻¹ * e * z⁻¹)) * e := by group
        _ = e * x⁻¹ * e * z⁻¹ * ((y * x⁻¹ * e * z⁻¹) *
              (z * e⁻¹ * (x * e⁻¹) * (z * e⁻¹)⁻¹ * (x * e⁻¹)⁻¹)) * e := hsimp
        _ = e * x⁻¹ * (e * z⁻¹ * y * z⁻¹ * e) * x⁻¹ * e := by group
    rw [hcomm (steinerLoopOp hS e x y) z, hgoal, hcomm z y]

end ExpThreeGroup

/-! ## Example 4.5.7 (Ivan Hetman) -/

section Hetman15

/-- Shift function defining the midpoint operation on `ZMod 15` for the cyclic STS(15)
with base blocks `{0, 1, 4}`, `{0, 6, 8}`, `{0, 5, 10}`. -/
def hetmanShift : ZMod 15 → ZMod 15
  | 0  => 0
  | 1  => 4
  | 2  => 9
  | 3  => 14
  | 4  => 1
  | 5  => 10
  | 6  => 8
  | 7  => 13
  | 8  => 6
  | 9  => 2
  | 10 => 5
  | 11 => 12
  | 12 => 11
  | 13 => 7
  | 14 => 3

/-- The midpoint operation `x ∘ y = x + hetmanShift (y - x)` on `ZMod 15`. -/
def hetmanMid (x y : ZMod 15) : ZMod 15 := x + hetmanShift (y - x)

lemma hetmanMid_idemp : IsIdempOp hetmanMid := by
  unfold IsIdempOp; decide

lemma hetmanMid_comm : IsCommOp hetmanMid := by
  unfold IsCommOp; decide

lemma hetmanMid_invol : IsInvolOp hetmanMid := by
  unfold IsInvolOp; decide

private lemma hetmanMid_add_left (t x y : ZMod 15) :
    hetmanMid (t + x) (t + y) = t + hetmanMid x y := by
  simp only [hetmanMid, add_sub_add_left_eq_sub, add_assoc]

/-- One step of midpoint closure on a 15-bit mask representing a subset of `ZMod 15`. -/
private def hetmanStepMask (m : Nat) : Nat :=
  (List.finRange 15).foldl (fun acc i =>
    if (m >>> i.val) &&& 1 == 1 then
      (List.finRange 15).foldl (fun acc' j =>
        if (m >>> j.val) &&& 1 == 1 then
          acc' ||| (1 <<< (hetmanMid i j).val)
        else acc') acc
    else acc) m

private def hetmanCloseMask (m : Nat) : Nat :=
  hetmanStepMask (hetmanStepMask (hetmanStepMask (hetmanStepMask m)))

set_option maxRecDepth 2000 in
private lemma hetmanCloseMask_all :
    ∀ y z : ZMod 15, y ≠ 0 → z ≠ 0 → z ≠ y → z ≠ hetmanMid 0 y →
      hetmanCloseMask (1 ||| (1 <<< y.val) ||| (1 <<< z.val)) = (1 <<< 15) - 1 := by
  intro y z h1 h2 h3 h4
  fin_cases y <;> fin_cases z
  all_goals first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h4
    | decide

private lemma hetmanStepMask_subset {F : Set (ZMod 15)}
    (hF : ∀ a b : ZMod 15, a ∈ F → b ∈ F → hetmanMid a b ∈ F)
    {m : Nat} (hm : ∀ x : ZMod 15, (m >>> x.val) &&& 1 = 1 → x ∈ F) :
    ∀ x : ZMod 15, (hetmanStepMask m >>> x.val) &&& 1 = 1 → x ∈ F := by
  intro x hx
  unfold hetmanStepMask at hx
  have hfold : ∀ (l : List (Fin 15)) (acc : Nat),
      (∀ t : ZMod 15, (acc >>> t.val) &&& 1 = 1 → t ∈ F) →
      ∀ t : ZMod 15,
        ((l.foldl (fun a i =>
          if (m >>> i.val) &&& 1 == 1 then
            (List.finRange 15).foldl (fun a' j =>
              if (m >>> j.val) &&& 1 == 1 then a' ||| (1 <<< (hetmanMid i j).val) else a') a
          else a) acc) >>> t.val) &&& 1 = 1 → t ∈ F := by
    intro l
    induction l with
    | nil => intro acc hacc t ht; exact hacc t ht
    | cons i is ih =>
      intro acc hacc
      apply ih
      intro t ht
      dsimp only at ht
      split_ifs at ht with hi
      · have hi' := beq_iff_eq.mp hi
        have hinner : ∀ (l2 : List (Fin 15)) (acc2 : Nat),
            (∀ u : ZMod 15, (acc2 >>> u.val) &&& 1 = 1 → u ∈ F) →
            ∀ u : ZMod 15,
              ((l2.foldl (fun a' j =>
                if (m >>> j.val) &&& 1 == 1 then a' ||| (1 <<< (hetmanMid i j).val) else a')
                acc2) >>> u.val) &&& 1 = 1 → u ∈ F := by
          intro l2
          induction l2 with
          | nil => intro acc2 hacc2 u hu; exact hacc2 u hu
          | cons j js ih2 =>
            intro acc2 hacc2
            apply ih2
            intro u hu
            dsimp only at hu
            split_ifs at hu with hj
            · have hj' := beq_iff_eq.mp hj
              by_cases h1 : (acc2 >>> u.val) &&& 1 = 1
              · exact hacc2 u h1
              · have h0 : (acc2 >>> u.val) &&& 1 = 0 := by
                  have := Nat.and_one_is_mod (acc2 >>> u.val)
                  omega
                have h2 : ((1 <<< (hetmanMid i j).val) >>> u.val) &&& 1 = 1 := by
                  rw [Nat.shiftRight_or_distrib, Nat.and_or_distrib_right, h0, Nat.zero_or] at hu
                  exact hu
                have heq : u = hetmanMid i j := by
                  have hbit_eq : ∀ a b : ZMod 15, ((1 <<< b.val) >>> a.val) &&& 1 = 1 → a = b := by
                    decide
                  exact hbit_eq u (hetmanMid i j) h2
                rw [heq]
                exact hF i j (hm i hi') (hm j hj')
            · exact hacc2 u hu
        exact hinner (List.finRange 15) acc hacc t ht
      · exact hacc t ht
  exact hfold (List.finRange 15) m hm x hx

private lemma hetman_affine_zero :
    ∀ a b y : ZMod 15,
      (y = 0 ∨ y = a ∨ y = hetmanMid 0 a) →
      ¬ (y = a ∨ y = b ∨ y = hetmanMid a b) →
      ∃ z : ZMod 15,
        (z = 0 ∨ z = b ∨ z = hetmanMid 0 b) ∧
        (∀ t : ZMod 15, (t = y ∨ t = z ∨ t = hetmanMid y z) →
          ¬ (t = a ∨ t = b ∨ t = hetmanMid a b)) ∧
        ∀ z' : ZMod 15,
          (z' = 0 ∨ z' = b ∨ z' = hetmanMid 0 b) →
          (∀ t : ZMod 15, (t = y ∨ t = z' ∨ t = hetmanMid y z') →
            ¬ (t = a ∨ t = b ∨ t = hetmanMid a b)) → z' = z := by
  decide

/-- **Example 4.5.7 (Ivan Hetman)**: There exists a non-regular, ranked, balanced, affine
Steiner liner on `ZMod 15` of rank `3` and cardinality `15`. -/
theorem example_4_5_7 :
    ∃ inst : Liner (ZMod 15),
      @IsSteiner (ZMod 15) inst ∧ @IsAffine (ZMod 15) inst ∧
      @IsRanked (ZMod 15) inst ∧ @IsBalanced (ZMod 15) inst ∧
      ¬ @IsRegular (ZMod 15) inst ∧
      @rank (ZMod 15) inst univ = 3 ∧ #(ZMod 15) = 15 := by
  rcases isSteiner_of_invol_idemp_comm_magma hetmanMid
      hetmanMid_invol hetmanMid_idemp hetmanMid_comm with ⟨inst, hL, hS⟩
  let : Liner (ZMod 15) := inst
  have hline_iff : ∀ x y z : ZMod 15, z ∈ line x y ↔ z = x ∨ z = y ∨ z = hetmanMid x y := by
    intro x y z
    change inst.L x z y ↔ _
    rw [hL]
    simp [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hAff : IsAffine (ZMod 15) := by
    intro o a b y ⟨hy_ab, hy_noa⟩
    have hy' : y - b = 0 ∨ y - b = a - b ∨ y - b = hetmanMid 0 (a - b) := by
      rcases (hline_iff a b y).mp hy_ab with rfl | rfl | rfl
      · right; left; rfl
      · left; simp
      · right; right
        have h := hetmanMid_add_left (-b) a b
        rw [hetmanMid_comm] at h
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.symm
    have hny' : ¬ (y - b = a - b ∨ y - b = o - b ∨ y - b = hetmanMid (a - b) (o - b)) := by
      intro h
      apply hy_noa
      rw [hline_iff]
      rcases h with h1 | h2 | h3
      · right; left; exact sub_left_inj.mp h1
      · left; exact sub_left_inj.mp h2
      · right; right
        have := congrArg (b + ·) h3
        rw [hetmanMid_comm]
        simpa [← hetmanMid_add_left] using this
    rcases hetman_affine_zero (a - b) (o - b) (y - b) hy' hny'
      with ⟨z0, hz0_mem, hz0_disj, hz0_uniq⟩
    refine ⟨b + z0, ?_, ?_⟩
    · rw [hline_iff]
      rcases hz0_mem with rfl | h1 | h2
      · right; left; simp
      · left; rw [h1]; abel
      · right; right; rw [h2, hetmanMid_comm]; simp [hetmanMid]; ring
    · intro v hv_ob
      constructor
      · rintro rfl
        rw [Set.eq_empty_iff_forall_notMem]
        rintro t ⟨ht1, ht2⟩
        apply hz0_disj (t - b)
        · rcases (hline_iff (b + z0) y t).mp ht1 with rfl | rfl | rfl
          · right; left; abel
          · left; rfl
          · right; right
            have h := hetmanMid_add_left (-b) y (b + z0)
            rw [hetmanMid_comm]
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.symm
        · rcases (hline_iff o a t).mp ht2 with rfl | rfl | rfl
          · right; left; rfl
          · left; rfl
          · right; right
            have h := hetmanMid_add_left (-b) a o
            rw [hetmanMid_comm]
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.symm
      · intro hv_disj
        have hv0 : v - b = 0 ∨ v - b = o - b ∨ v - b = hetmanMid 0 (o - b) := by
          rcases (hline_iff o b v).mp hv_ob with rfl | rfl | rfl
          · right; left; rfl
          · left; simp
          · right; right
            have h := hetmanMid_add_left (-b) o b
            rw [hetmanMid_comm] at h
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h.symm
        have hdisj' : ∀ t : ZMod 15, (t = y - b ∨ t = v - b ∨ t = hetmanMid (y - b) (v - b)) →
            ¬ (t = a - b ∨ t = o - b ∨ t = hetmanMid (a - b) (o - b)) := by
          intro t ht1 ht2
          have hmem1 : b + t ∈ line v y := by
            rw [hline_iff]
            rcases ht1 with rfl | rfl | rfl
            · right; left; abel
            · left; abel
            · right; right
              have h := hetmanMid_add_left b (y - b) (v - b)
              rw [hetmanMid_comm v y]
              simpa [add_sub_cancel] using h.symm
          have hmem2 : b + t ∈ line o a := by
            rw [hline_iff]
            rcases ht2 with rfl | rfl | rfl
            · right; left; abel
            · left; abel
            · right; right
              have h := hetmanMid_add_left b (a - b) (o - b)
              rw [hetmanMid_comm o a]
              simpa [add_sub_cancel] using h.symm
          exact Set.eq_empty_iff_forall_notMem.mp hv_disj (b + t) ⟨hmem1, hmem2⟩
        have heq := hz0_uniq (v - b) hv0 hdisj'
        rw [← heq]; abel
  have hflat_univ : ∀ F : Set (ZMod 15), IsFlat F →
      ∀ x y z : ZMod 15, x ∈ F → y ∈ F → z ∈ F → x ≠ y → z ∉ line x y → F = Set.univ := by
    intro F hF x y z hx hy hz hxy hz_nxy
    let G : Set (ZMod 15) := {t | x + t ∈ F}
    have hG_mid : ∀ a b : ZMod 15, a ∈ G → b ∈ G → hetmanMid a b ∈ G := by
      intro a b ha hb
      change x + hetmanMid a b ∈ F
      rw [← hetmanMid_add_left]
      exact hF (x + a) ha (x + b) hb ((hline_iff (x + a) (x + b) _).mpr (Or.inr (Or.inr rfl)))
    have h0G : (0 : ZMod 15) ∈ G := by simpa [G] using hx
    have hyG : y - x ∈ G := by simpa [G, add_sub_cancel] using hy
    have hzG : z - x ∈ G := by simpa [G, add_sub_cancel] using hz
    have hy0 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    have hz0 : z - x ≠ 0 := fun h => hz_nxy ((hline_iff x y z).mpr (Or.inl (sub_eq_zero.mp h)))
    have hzy : z - x ≠ y - x :=
      fun h => hz_nxy ((hline_iff x y z).mpr (Or.inr (Or.inl (sub_left_inj.mp h))))
    have hzmid : z - x ≠ hetmanMid 0 (y - x) :=
      fun h => hz_nxy ((hline_iff x y z).mpr (Or.inr (Or.inr (by
        have := congrArg (x + ·) h
        simpa [hetmanMid, add_sub_cancel] using this))))
    have hm0 : ∀ t : ZMod 15, ((1 ||| (1 <<< (y - x).val) ||| (1 <<< (z - x).val)) >>> t.val)
      &&& 1 = 1 → t ∈ G := by
      intro t ht
      have hcases : t = 0 ∨ t = y - x ∨ t = z - x := by
        revert ht
        generalize y - x = a; generalize z - x = b
        revert a b t; decide
      rcases hcases with rfl | rfl | rfl <;> assumption
    have hclose := hetmanStepMask_subset hG_mid
      (hetmanStepMask_subset hG_mid
        (hetmanStepMask_subset hG_mid
          (hetmanStepMask_subset hG_mid hm0)))
    have hall := hetmanCloseMask_all (y - x) (z - x) hy0 hz0 hzy hzmid
    rw [eq_univ_iff_forall]
    intro w
    have hwG : w - x ∈ G := by
      apply hclose (w - x)
      change (hetmanCloseMask _ >>> (w - x).val) &&& 1 = 1
      rw [hall]
      have hmask : ∀ t : ZMod 15, (((1 <<< 15) - 1) >>> t.val) &&& 1 = 1 := by decide
      exact hmask (w - x)
    simpa [G, add_sub_cancel] using hwG
  have hrank_univ : rank (univ : Set (ZMod 15)) = 3 := by
    have hle : rank (univ : Set (ZMod 15)) ≤ 3 := by
      have huniv : flatHull ({0, 1, 2} : Set (ZMod 15)) = Set.univ :=
        hflat_univ _ (isFlat_flatHull _) 0 1 2
          (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp)) (subset_flatHull _ (by simp))
          (by decide) (by rw [hline_iff]; decide)
      calc rank (univ : Set (ZMod 15))
          = rank (flatHull ({0, 1, 2} : Set (ZMod 15))) := by rw [huniv]
        _ = rank ({0, 1, 2} : Set (ZMod 15)) := rank_flatHull _
        _ ≤ #({0, 1, 2} : Set (ZMod 15)) := rank_le_mk _
        _ ≤ 3 := by
          rw [Cardinal.mk_insert (by decide), Cardinal.mk_insert (by decide), Cardinal.mk_singleton]
          norm_num
    have hge : 3 ≤ rank (univ : Set (ZMod 15)) := by
      by_contra hlt
      push Not at hlt
      have h2 : rank (Set.univ : Set (ZMod 15)) ≤ 2 := by
        rcases Cardinal.lt_aleph0.mp (hlt.trans Cardinal.ofNat_lt_aleph0) with ⟨n, hn⟩
        rw [hn] at hlt ⊢
        have hn3 : n < 3 := by exact_mod_cast hlt
        exact_mod_cast (by omega : n ≤ 2)
      rcases exists_set_mk_eq_rank (univ : Set (ZMod 15)) with ⟨B, hBsub, hBcard⟩
      have hBle : #B ≤ 2 := hBcard.symm ▸ h2
      have hB15 : #(flatHull B) = 15 := by
        rw [eq_univ_iff_forall.mpr (fun x => hBsub (mem_univ x)), Cardinal.mk_univ]
        simp
      have hB3 : #(flatHull B) ≤ 3 := by
        by_cases hB0 : B = ∅
        · rw [hB0, flatHull_empty]; simp
        · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hB0
          by_cases hB1 : B = {a}
          · rw [hB1, flatHull_singleton]; simp
          · obtain ⟨b, hb, hba⟩ : ∃ b ∈ B, b ≠ a := by
              by_contra h
              apply hB1
              ext x
              simp only [Set.mem_singleton_iff]
              constructor
              · intro hx
                by_contra hxa
                exact h ⟨x, hx, hxa⟩
              · rintro rfl
                exact ha
            have hBeq : B = {a, b} := by
              refine Set.Subset.antisymm ?_ (by rintro t (rfl | rfl) <;> assumption)
              intro c hc
              by_contra hcab
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
              have h3 : (3 : Cardinal) ≤ #B := by
                have hsub : ({a, b, c} : Set (ZMod 15)) ⊆ B := by
                  rintro t (rfl | rfl | rfl) <;> assumption
                calc (3 : Cardinal) = #({a, b, c} : Set (ZMod 15)) := by
                      rw [Cardinal.mk_insert (by simp [Ne.symm hba, Ne.symm hcab.1]),
                          Cardinal.mk_insert (by simp [Ne.symm hcab.2]),
                          Cardinal.mk_singleton]
                      norm_num
                  _ ≤ #B := Cardinal.mk_le_mk_of_subset hsub
              exact not_lt.mpr h3 (lt_of_le_of_lt hBle (by norm_num))
            rw [hBeq, flatHull_pair, hS.mk_line_pair hba.symm]
      rw [hB15] at hB3
      norm_num at hB3
    exact le_antisymm hle hge
  have hflat_card : ∀ F : Set (ZMod 15), IsFlat F →
      (rank F = 0 → #F = 0) ∧ (rank F = 1 → #F = 1) ∧
      (rank F = 2 → #F = 3) ∧ (rank F = 3 → #F = 15) := by
    intro F hF
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
    · rcases exists_set_mk_eq_rank F with ⟨B, hBF, hBcard⟩
      have hB : B = ∅ := by
        rw [h0, Cardinal.mk_eq_zero_iff] at hBcard
        exact Set.isEmpty_coe_sort.mp hBcard
      rw [hB, flatHull_empty] at hBF
      rw [Set.subset_empty_iff.mp hBF]; simp
    · rcases exists_set_mk_eq_rank F with ⟨B, hBF, hBcard⟩
      have hB1 : #B = 1 := hBcard.trans h1
      have hBne : B.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        rw [h] at hB1; simp at hB1
      obtain ⟨a, ha⟩ := hBne
      have hBeq : B = {a} := by
        refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ha)
        intro b hb
        by_contra hba
        have hsub : ({a, b} : Set (ZMod 15)) ⊆ B := by
          rintro t (rfl | rfl) <;> assumption
        have h2 : (2 : Cardinal) ≤ #B := calc
          (2 : Cardinal) = #({a, b} : Set (ZMod 15)) := by
            rw [Cardinal.mk_insert (by simp [Ne.symm hba]), Cardinal.mk_singleton]
            norm_num
          _ ≤ #B := Cardinal.mk_le_mk_of_subset hsub
        rw [hB1] at h2; norm_num at h2
      rw [hBeq, flatHull_singleton] at hBF
      rcases Set.subset_singleton_iff_eq.mp hBF with rfl | rfl
      · have hle0 : rank (∅ : Set (ZMod 15)) ≤ 0 := (rank_le_mk _).trans (by simp)
        rw [h1] at hle0; norm_num at hle0
      · simp
    · have hne : F.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hle0 : rank F ≤ 0 := h ▸ (rank_le_mk _).trans (by simp)
        rw [h2] at hle0; norm_num at hle0
      obtain ⟨a, ha⟩ := hne
      obtain ⟨b, hb, hba⟩ : ∃ b ∈ F, b ≠ a := by
        by_contra h
        have hsub : F ⊆ {a} := fun x hx => by
          by_contra hxa; exact h ⟨x, hx, hxa⟩
        have hle1 : rank F ≤ 1 := (rank_le_mk F).trans
          ((Cardinal.mk_le_mk_of_subset hsub).trans (by simp))
        rw [h2] at hle1; norm_num at hle1
      have hFeq : F = line a b := by
        refine Set.Subset.antisymm ?_ (hF a ha b hb)
        intro c hc
        by_contra hc_nab
        have hFu := hflat_univ F hF a b c ha hb hc hba.symm hc_nab
        rw [hFu, hrank_univ] at h2
        norm_num at h2
      rw [hFeq, hS.mk_line_pair hba.symm]
    · have hne : F.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        have hle0 : rank F ≤ 0 := h ▸ (rank_le_mk _).trans (by simp)
        rw [h3] at hle0; norm_num at hle0
      obtain ⟨a, ha⟩ := hne
      obtain ⟨b, hb, hba⟩ : ∃ b ∈ F, b ≠ a := by
        by_contra h
        have hsub : F ⊆ {a} := fun x hx => by
          by_contra hxa; exact h ⟨x, hx, hxa⟩
        have hle1 : rank F ≤ 1 := (rank_le_mk F).trans
          ((Cardinal.mk_le_mk_of_subset hsub).trans (by simp))
        rw [h3] at hle1; norm_num at hle1
      obtain ⟨c, hc, hc_nab⟩ : ∃ c ∈ F, c ∉ line a b := by
        by_contra h
        have hsub : F ⊆ flatHull ({a, b} : Set (ZMod 15)) := by
          rw [flatHull_pair]
          intro x hx
          by_contra hx_nab; exact h ⟨x, hx, hx_nab⟩
        have hle2 : rank F ≤ 2 := calc
          rank F ≤ rank (flatHull ({a, b} : Set (ZMod 15))) := rank_mono hsub
          _ = rank ({a, b} : Set (ZMod 15)) := rank_flatHull _
          _ ≤ #({a, b} : Set (ZMod 15)) := rank_le_mk _
          _ = 2 := by rw [Cardinal.mk_insert (by simp [hba.symm]), Cardinal.mk_singleton]; norm_num
        rw [h3] at hle2; norm_num at hle2
      rw [hflat_univ F hF a b c ha hb hc hba.symm hc_nab, Cardinal.mk_univ]; simp
  have hBal : IsBalanced (ZMod 15) := by
    intro κ
    refine ⟨if κ = 0 then 0 else if κ = 1 then 1 else if κ = 2 then 3 else 15, ?_⟩
    intro F hF hFr
    have hle : κ ≤ 3 := hFr ▸ hrank_univ ▸ rank_mono (subset_univ F)
    have hlt : κ < 4 := lt_of_le_of_lt hle (by norm_num)
    rcases Cardinal.lt_aleph0.mp (hlt.trans Cardinal.ofNat_lt_aleph0) with ⟨n, rfl⟩
    have hn : n ≤ 3 := by exact_mod_cast hle
    interval_cases n
    · simp [(hflat_card F hF).1 hFr]
    · simp [(hflat_card F hF).2.1 hFr]
    · simp [(hflat_card F hF).2.2.1 hFr]
    · simp [(hflat_card F hF).2.2.2 hFr]
  have hRk : IsRanked (ZMod 15) := by
    intro A B hA hB hAB hr
    rcases hBal (rank A) with ⟨c, hc⟩
    have hAc : #A = c := hc A hA rfl
    have hBc : #B = c := hc B hB hr.symm
    have hfin : B.Finite := Set.toFinite B
    intro _
    exact Set.eq_of_subset_of_ncard_le hAB (by
      have h1 : A.ncard = B.ncard := by
        have hAfin : A.Finite := hfin.subset hAB
        rcases Cardinal.eq.mp (hAc.trans hBc.symm) with ⟨e⟩
        rw [Set.ncard_eq_toFinset_card A hAfin, Set.ncard_eq_toFinset_card B hfin]
        let e' : hAfin.toFinset ≃ hfin.toFinset :=
          (Equiv.subtypeEquivRight fun _ => hAfin.mem_toFinset).trans
            (e.trans (Equiv.subtypeEquivRight fun _ => hfin.mem_toFinset.symm))
        simpa using Fintype.card_congr e'
      omega) hfin
  have hNotReg : ¬ IsRegular (ZMod 15) := by
    intro hReg
    have h3Reg : IsKRegular (ZMod 15) 3 := by
      intro A _ o ho p hp
      have hEq : flatHull (insert p A) = flatHull (insert p (flatHull A)) := by
        refine Set.Subset.antisymm
          (flatHull_mono (Set.insert_subset_insert (subset_flatHull A))) ?_
        have hsub : insert p (flatHull A) ⊆ flatHull (insert p A) := by
          rintro x (rfl | hx)
          · exact subset_flatHull _ (Set.mem_insert x A)
          · exact flatHull_mono (Set.subset_insert p A) hx
        exact (flatHull_mono hsub).trans_eq (flatHull_eq_self (isFlat_flatHull _))
      rw [hEq]
      exact hReg (flatHull A) (isFlat_flatHull A) o ho p hp
    have h79 := steiner_plane_card_seven_or_nine hS h3Reg ⟨isFlat_univ (X := ZMod 15), hrank_univ⟩
    rw [Cardinal.mk_univ] at h79
    simp at h79
  exact ⟨inst, hS, hAff, hRk, hBal, hNotReg, hrank_univ, by simp⟩

end Hetman15

end Liner.Examples
