import LeanGeom.Liner.Axioms
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Chapter 3 Examples and Counterexamples (§3.1–3.6)

Leaf module containing the concrete constructions and counterexamples from Chapter 3:
- `z13Liner` (Example 3.1.7 & Exercise 3.6.10): 13-element proaffine ranked liner that is not
  3-regular.
- `trivial3Liner` (Exercise 3.2.7): 3-element affine hyperbolic liner that is not Bolyai.
- `nearPencil4Liner` (Exercise 3.3.12): 4-element 0-parallel 3-balanced liner that is not
  2-balanced.
- `taoLiner` (Example 3.3.21 & Exercise 3.6.9): Terence Tao's 27-element affine 2-balanced liner
  that is not 3-balanced, not 3-regular, and lacks the 3-Exchange Property.
- `ex3326Liner` (Example 3.3.26): projective liner realizing any prescribed set `K` of line
  cardinalities containing `1, 2`.
-/

open Set Cardinal

universe u

namespace Liner

/-! ### Example 3.1.7 & Exercise 3.6.10 (`z13Liner`) -/

/-- The unique third point on the line through `a ≠ b` in the 13-element liner of Example 3.1.7. -/
def z13Third (a b : Fin 13) : Fin 13 :=
  match (b - a : Fin 13) with
  | 1  => a + 10
  | 2  => a + 8
  | 3  => a + 4
  | 4  => a + 3
  | 5  => a + 7
  | 6  => a + 11
  | 7  => a + 5
  | 8  => a + 2
  | 9  => a + 12
  | 10 => a + 1
  | 11 => a + 6
  | 12 => a + 9
  | _  => a

/-- The ternary line relation of the 13-element liner from Example 3.1.7. -/
abbrev z13L (x y z : Fin 13) : Prop :=
  y = x ∨ y = z ∨ (x ≠ z ∧ y = z13Third x z)

lemma z13Third_comm (a b : Fin 13) : z13Third a b = z13Third b a := by
  revert a b; decide

lemma z13Third_invol {a b : Fin 13} (h : a ≠ b) : z13Third a (z13Third a b) = b := by
  revert a b h; decide

lemma z13Third_ne_left {a b : Fin 13} (h : a ≠ b) : z13Third a b ≠ a := by
  revert a b h; decide

/-- The 13-element liner on `Fin 13` from Example 3.1.7. -/
@[instance_reducible]
def z13Liner : Liner (Fin 13) :=
  ofThirdPoint z13Third z13Third_comm z13Third_invol z13Third_ne_left

lemma z13Liner_props :
    letI : Liner (Fin 13) := z13Liner
    IsProaffine (Fin 13) ∧ IsRanked (Fin 13) ∧
      ∀ L : Set (Fin 13), IsLine L → ∀ x ∉ L, flatHull (insert x L) = Set.univ := by
  let : Liner (Fin 13) := z13Liner
  have h2bal : IsKBalancedWith (Fin 13) 2 ((3 : ℕ) : Cardinal.{0}) := by
    rw [isKBalancedWith_two_iff]
    rintro _ ⟨a, b, hab, rfl⟩
    simpa using ofThirdPoint_mk_line z13Third z13Third_comm z13Third_invol z13Third_ne_left hab
  have hProaff : IsProaffine (Fin 13) :=
    isProaffine_of_mk_line_le_three fun L hL => le_of_eq (h2bal.mk_line hL)
  have hmk13 : #(Fin 13) = ((13 : ℕ) : Cardinal.{0}) := by simp
  have ⟨hRk, hPlane⟩ : IsRanked (Fin 13) ∧ IsPlaneLiner (Fin 13) :=
    isRanked_and_isPlaneLiner_of_isKBalancedWith_two_lt h2bal
      (by rw [hmk13]; exact_mod_cast (by decide : 3 < 13))
      (by rw [hmk13]; exact_mod_cast (by decide : 13 < 3 ^ 3 - 2 * 3 ^ 2 + 2 * 3))
  refine ⟨hProaff, hRk, fun L hL x hx => ?_⟩
  have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hx
  exact hRk _ Set.univ hP.1 isFlat_univ (subset_univ _)
    (hP.2.trans hPlane.symm) (by rw [hP.2]; exact Cardinal.lt_aleph0.mpr ⟨3, rfl⟩)

/-- Exercise 3.6.10: There exists a proaffine ranked liner which is not 3-regular. -/
theorem exists_proaffine_ranked_not_isKRegular_three :
    ∃ (Y : Type) (_ : Liner Y), IsProaffine Y ∧ IsRanked Y ∧ ¬ IsKRegular Y 3 := by
  let : Liner (Fin 13) := z13Liner
  rcases z13Liner_props with ⟨hProaff, hRk, hPlaneUniv⟩
  refine ⟨Fin 13, z13Liner, hProaff, hRk, fun h3Reg => ?_⟩
  have hcard : #({(0 : Fin 13), 3} : Set (Fin 13)) < 3 :=
    lt_of_le_of_lt (mk_pair_le_two 0 3) (by norm_num)
  have h1not : (1 : Fin 13) ∉ flatHull ({(0 : Fin 13), 3} : Set (Fin 13)) := by
    rw [flatHull_pair]; change ¬ z13L 0 1 3; decide
  have hP_univ :
      flatHull (insert (1 : Fin 13) ({(0 : Fin 13), 3} : Set (Fin 13))) = Set.univ := by
    rw [← flatHull_insert_flatHull, flatHull_pair]
    exact hPlaneUniv _ ⟨0, 3, by decide, rfl⟩ 1 (by rwa [← flatHull_pair])
  have hEq := h3Reg ({(0 : Fin 13), 3} : Set (Fin 13)) hcard 0
    (subset_flatHull _ (Or.inl rfl)) 1 h1not
  rw [hP_univ, flatHull_pair] at hEq
  have h6 : (6 : Fin 13) ∈ lineUnion (line (0 : Fin 13) 3) (line (0 : Fin 13) 1) :=
    hEq ▸ mem_univ (6 : Fin 13)
  rcases mem_lineUnion.mp h6 with ⟨s, hs, t, ht, h6st⟩
  have hno : ∀ s t : Fin 13, z13L 0 s 3 → z13L 0 t 1 → ¬ z13L s 6 t := by decide
  exact hno s t hs ht h6st

/-! ### Counterexample for Exercise 3.2.7 (`trivial3Liner`) -/

/-- Counterexample motivating the 3-longness hypothesis in Exercise 3.2.7:
    `IsHyperaffine X → IsBolyai X` and `IsHyperbolic X → IsLobachevsky X` fail
    on the 3-element liner with 2-point lines. -/
@[instance_reducible]
def trivial3Liner : Liner (Fin 3) where
  L x y z := y = x ∨ y = z
  identity {x y} h := by rcases h with rfl | rfl <;> rfl
  refl _ _ := ⟨Or.inl rfl, Or.inr rfl⟩
  exchange {a b x y} h1 h2 hne := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr rfl, Or.inl rfl⟩
    · exact (hne rfl).elim

theorem exists_affine_and_hyperbolic_not_bolyai :
    ∃ (Y : Type) (_ : Liner Y), IsAffine Y ∧ IsHyperbolic Y ∧ ¬ IsBolyai Y := by
  let : Liner (Fin 3) := trivial3Liner
  refine ⟨Fin 3, trivial3Liner, ?_, ?_, ?_⟩
  · intro o x y p ⟨hpxy, hpox⟩
    rcases hpxy with rfl | rfl
    · exact (hpox (Or.inr rfl)).elim
    · refine ⟨p, Or.inr rfl, fun v hvoy =>
        ⟨fun h => h ▸ line_self_inter_eq_empty hpox, fun hdisj => ?_⟩⟩
      rcases hvoy with rfl | rfl
      · exact (not_mem_of_inter_eq_empty hdisj (Or.inl rfl) (Or.inl rfl)).elim
      · rfl
  · rintro o x y p ⟨rfl | rfl, hpn⟩
    · exact (hpn (Or.inl (Or.inr rfl))).elim
    · exact (hpn (Or.inr (Or.inr rfl))).elim
  · intro hBolyai
    have hL : IsLine (line (0 : Fin 3) 1) := ⟨0, 1, by decide, rfl⟩
    have h2L : (2 : Fin 3) ∉ line (0 : Fin 3) 1 := by
      change ¬ ((2 : Fin 3) = 0 ∨ (2 : Fin 3) = 1); decide
    have hPeq : flatHull (insert (2 : Fin 3) (line 0 1)) = Set.univ := by
      ext z; simp only [mem_univ, iff_true]
      match z with
      | 0 => exact subset_flatHull _ (Or.inr (Or.inl rfl))
      | 1 => exact subset_flatHull _ (Or.inr (Or.inr rfl))
      | 2 => exact subset_flatHull _ (Or.inl rfl)
    rcases hBolyai Set.univ (line 0 1) (hPeq ▸ isPlane_flatHull_insert hL h2L) hL (subset_univ _)
      2 ⟨mem_univ _, h2L⟩ with ⟨_, ⟨⟨a, b, hab, rfl⟩, _, hsub⟩⟩
    have h2 : ∀ z : Fin 3, ¬ (z = 0 ∨ z = 1) → z = 2 := by decide
    exact hab ((h2 a (hsub (Or.inl rfl)).2).trans (h2 b (hsub (Or.inr rfl)).2).symm)

/-! ### Exercise 3.3.12 (`nearPencil4Liner`) -/

/-- Near-pencil on `Fin 4`: `{0, 1, 2}` is a 3-point line, and `{0, 3}`, `{1, 3}`, `{2, 3}`
    are 2-point lines. -/
@[instance_reducible]
def nearPencil4Liner : Liner (Fin 4) :=
  ofStrictCollinear (fun x y z => x ≠ 3 ∧ y ≠ 3 ∧ z ≠ 3)
    (fun ⟨hx, hy, hz⟩ => ⟨⟨hx, hz, hy⟩, ⟨hy, hx, hz⟩⟩)
    (fun _ _ ⟨ha, hx, hb⟩ ⟨_, hy, _⟩ => ⟨⟨hx, ha, hy⟩, ⟨hx, hb, hy⟩⟩)

/-- Exercise 3.3.12: A `0`-parallel liner which is `3`-balanced but not `2`-balanced. -/
theorem exists_zeroParallel_balanced3_not_balanced2 :
    ∃ (Y : Type) (_ : Liner Y), IsKParallel Y 0 ∧ IsKBalanced Y 3 ∧ ¬ IsKBalanced Y 2 := by
  let : Liner (Fin 4) := nearPencil4Liner
  refine ⟨Fin 4, nearPencil4Liner, ?_, ?_, ?_⟩
  · rw [isKParallel_zero_iff_isProjective]
    intro o x y p hpxy v ⟨hvoy, hvp⟩
    change nearPencil4Liner.L x p y at hpxy
    change nearPencil4Liner.L o v y at hvoy
    suffices ∃ q : Fin 4, nearPencil4Liner.L v q p ∧ nearPencil4Liner.L o q x from this
    unfold nearPencil4Liner ofStrictCollinear at hpxy hvoy ⊢; dsimp only at hpxy hvoy ⊢
    revert o x y p v hpxy hvoy hvp; decide
  · refine ⟨4, fun P hP hrank => ?_⟩
    have hPuniv : P = Set.univ := by
      ext z; simp only [mem_univ, iff_true]
      by_contra hz
      by_cases hz3 : z = 3
      · subst hz3
        have hsub : P ⊆ line (0 : Fin 4) 1 := by
          intro w hw
          have hw3 : w ≠ 3 := fun h => hz (h ▸ hw)
          exact Or.inr (Or.inr ⟨by decide, by decide, hw3, by decide⟩)
        have hrank_le : rank P ≤ 2 := by
          calc rank P ≤ rank (line (0 : Fin 4) 1) := rank_mono hsub
            _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨0, 1, by decide, rfl⟩).2
        rw [hrank] at hrank_le
        exact not_lt_of_ge hrank_le (by norm_num)
      · have hsub_ss : (P \ {3}).Subsingleton := by
          intro a ⟨haP, ha3⟩ b ⟨hbP, hb3⟩
          by_contra hab
          exact hz (hP a haP b hbP (Or.inr (Or.inr ⟨hab, ha3, hz3, hb3⟩)))
        have hle2 : #P ≤ 2 := by
          have hunion : P ⊆ (P \ {3}) ∪ {3} := subset_sdiff_union P {3}
          calc #P ≤ #((P \ {3}) ∪ ({3} : Set (Fin 4)) : Set (Fin 4)) :=
                Cardinal.mk_le_mk_of_subset hunion
            _ ≤ #(P \ {3} : Set (Fin 4)) + #({3} : Set (Fin 4)) := Cardinal.mk_union_le _ _
            _ ≤ 1 + 1 := add_le_add (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub_ss) (by simp)
            _ = 2 := one_add_one_eq_two
        have hrank_le : rank P ≤ 2 := le_trans (rank_le_mk P) hle2
        rw [hrank] at hrank_le
        exact not_lt_of_ge hrank_le (by norm_num)
    rw [hPuniv, Cardinal.mk_univ]
    simp
  · rintro ⟨μ, h2⟩
    have h01 : #(line (0 : Fin 4) 1) = μ := h2.mk_line_pair (by decide)
    have h03 : #(line (0 : Fin 4) 3) = μ := h2.mk_line_pair (by decide)
    have heq01 : line (0 : Fin 4) 1 = ({0, 1, 2} : Set (Fin 4)) := by
      ext w; change nearPencil4Liner.L 0 w 1 ↔ _
      unfold nearPencil4Liner ofStrictCollinear
      simp only [mem_insert_iff, mem_singleton_iff]; revert w; decide
    have heq03 : line (0 : Fin 4) 3 = ({0, 3} : Set (Fin 4)) := by
      ext w; change nearPencil4Liner.L 0 w 3 ↔ _
      unfold nearPencil4Liner ofStrictCollinear
      simp only [mem_insert_iff, mem_singleton_iff]; revert w; decide
    rw [heq01, mk_triple_eq_three (by decide) (by decide) (by decide)] at h01
    rw [heq03, mk_pair_eq_two (by decide)] at h03
    exact (by exact_mod_cast (by decide : (3 : ℕ) ≠ 2) : (3 : Cardinal) ≠ 2) (h01.trans h03.symm)

/-! ### Example 3.3.21 & Exercise 3.6.9 (Terence Tao's `taoLiner`) -/

/-- Underlying point type `𝔽₃² × 𝔽₃` for Terence Tao's Example 3.3.21. -/
abbrev TaoPt := Fin 3 × Fin 3 × Fin 3

/-- The even function `f : 𝔽₃² → 𝔽₃` with `f⁻¹(1) = {(0, 1), (0, -1)}`. -/
def taoF (x y : Fin 3) : Fin 3 :=
  if x = 0 ∧ y ≠ 0 then 1 else 0

/-- The unique third point on the line through `p ≠ r` in Tao's liner. -/
def taoThird (p r : TaoPt) : TaoPt :=
  (-(p.1 + r.1), -(p.2.1 + r.2.1),
    taoF (p.1 - r.1) (p.2.1 - r.2.1) - (p.2.2 + r.2.2))

lemma taoF_neg (x y : Fin 3) : taoF (-x) (-y) = taoF x y := by
  revert x y; decide

lemma taoThird_comm (p r : TaoPt) : taoThird p r = taoThird r p := by
  rcases p with ⟨x₁, x₂, x₃⟩
  rcases r with ⟨z₁, z₂, z₃⟩
  simp only [taoThird, Prod.mk.injEq]
  refine ⟨by revert x₁ z₁; decide, by revert x₂ z₂; decide, ?_⟩
  have h1 : x₁ - z₁ = -(z₁ - x₁) := by revert x₁ z₁; decide
  have h2 : x₂ - z₂ = -(z₂ - x₂) := by revert x₂ z₂; decide
  rw [h1, h2, taoF_neg]
  have h3 : x₃ + z₃ = z₃ + x₃ := by revert x₃ z₃; decide
  rw [h3]

lemma taoThird_invol (p r : TaoPt) : taoThird p (taoThird p r) = r := by
  rcases p with ⟨x₁, x₂, x₃⟩
  rcases r with ⟨z₁, z₂, z₃⟩
  simp only [taoThird, Prod.mk.injEq]
  refine ⟨by revert x₁ z₁; decide, by revert x₂ z₂; decide, ?_⟩
  have h1 : x₁ - -(x₁ + z₁) = -(x₁ - z₁) := by revert x₁ z₁; decide
  have h2 : x₂ - -(x₂ + z₂) = -(x₂ - z₂) := by revert x₂ z₂; decide
  rw [h1, h2, taoF_neg]
  have h3 : ∀ f a b : Fin 3, f - (a + (f - (a + b))) = b := by decide
  exact h3 (taoF (x₁ - z₁) (x₂ - z₂)) x₃ z₃

lemma taoThird_ne_left {p r : TaoPt} (h : p ≠ r) : taoThird p r ≠ p := by
  intro heq
  apply h
  rcases p with ⟨x₁, x₂, x₃⟩
  rcases r with ⟨z₁, z₂, z₃⟩
  simp only [taoThird, Prod.mk.injEq] at heq
  have hneg : ∀ a b : Fin 3, -(a + b) = a → a = b := by decide
  have hx1 : x₁ = z₁ := hneg x₁ z₁ heq.1
  have hx2 : x₂ = z₂ := hneg x₂ z₂ heq.2.1
  subst hx1; subst hx2
  have hf : ∀ a b : Fin 3, taoF (a - a) (b - b) = 0 := by decide
  have hneg0 : ∀ a b : Fin 3, 0 - (a + b) = a → a = b := by decide
  have h3 := heq.2.2
  rw [hf x₁ x₂] at h3
  have hx3 : x₃ = z₃ := hneg0 x₃ z₃ h3
  subst hx3; rfl

/-- Tao's 27-element liner from Example 3.3.21. -/
@[instance_reducible]
def taoLiner : Liner TaoPt :=
  ofThirdPoint taoThird taoThird_comm (fun _ => taoThird_invol _ _) taoThird_ne_left

section TaoHelpers
local instance : Liner TaoPt := taoLiner

private lemma tao_line_000_100 :
    line ((0, 0, 0) : TaoPt) (1, 0, 0) = {(0, 0, 0), (1, 0, 0), (2, 0, 0)} := by
  ext z
  simp only [line, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  change (z = (0, 0, 0) ∨ z = (1, 0, 0) ∨
    (((0, 0, 0) : TaoPt) ≠ (1, 0, 0) ∧ z = taoThird (0, 0, 0) (1, 0, 0))) ↔ _
  revert z; decide

private lemma tao_flatHull_u :
    flatHull (insert ((0, 1, 0) : TaoPt) (line (0, 0, 0) (1, 0, 0))) = Set.univ := by
  set S := flatHull (insert ((0, 1, 0) : TaoPt) (line (0, 0, 0) (1, 0, 0)))
  have hstep : ∀ {a b c : TaoPt}, a ∈ S → b ∈ S → a ≠ b → taoThird a b = c → c ∈ S :=
    fun {a b _} ha hb hab hc => hc ▸ isFlat_flatHull _ a ha b hb (Or.inr (Or.inr ⟨hab, rfl⟩))
  have h000 : (0, 0, 0) ∈ S := subset_flatHull _ (Or.inr (refl_left ((0, 0, 0) : TaoPt) (1, 0, 0)))
  have h100 : (1, 0, 0) ∈ S := subset_flatHull _ (Or.inr (refl_right ((0, 0, 0) : TaoPt) (1, 0, 0)))
  have h200 : (2, 0, 0) ∈ S := hstep h000 h100 (by decide) (by decide)
  have h010 : (0, 1, 0) ∈ S := subset_flatHull _ (Or.inl rfl)
  have h021 : (0, 2, 1) ∈ S := hstep h000 h010 (by decide) (by decide)
  have h220 : (2, 2, 0) ∈ S := hstep h100 h010 (by decide) (by decide)
  have h120 : (1, 2, 0) ∈ S := hstep h200 h010 (by decide) (by decide)
  have h110 : (1, 1, 0) ∈ S := hstep h000 h220 (by decide) (by decide)
  have h210 : (2, 1, 0) ∈ S := hstep h000 h120 (by decide) (by decide)
  have h020 : (0, 2, 0) ∈ S := hstep h120 h220 (by decide) (by decide)
  have h022 : (0, 2, 2) ∈ S := hstep h021 h020 (by decide) (by decide)
  have hlayer0 : ∀ x₁ x₂ : Fin 3, (x₁, x₂, 0) ∈ S
    | 0, 0 => h000 | 1, 0 => h100 | 2, 0 => h200
    | 0, 1 => h010 | 1, 1 => h110 | 2, 1 => h210
    | 0, 2 => h020 | 1, 2 => h120 | 2, 2 => h220
  have hnz2 : ∀ x₁ x₂ : Fin 3, x₁ ≠ 0 → (x₁, x₂, 2) ∈ S := fun x₁ x₂ hx₁ =>
    hstep h021 (hlayer0 (-x₁) (1 - x₂)) (by revert x₁ x₂ hx₁; decide) (by revert x₁ x₂ hx₁; decide)
  have hnz1 : ∀ x₁ x₂ : Fin 3, x₁ ≠ 0 → (x₁, x₂, 1) ∈ S := fun x₁ x₂ hx₁ =>
    hstep h022 (hlayer0 (-x₁) (1 - x₂)) (by revert x₁ x₂ hx₁; decide) (by revert x₁ x₂ hx₁; decide)
  ext ⟨x₁, x₂, x₃⟩
  simp only [mem_univ, iff_true]
  match x₃ with
  | 0 => exact hlayer0 x₁ x₂
  | 1 =>
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      match x₂ with
      | 0 => exact hstep (hnz2 1 0 (by decide)) h200 (by decide) (by decide)
      | 1 => exact hstep (hnz2 1 1 (by decide)) h210 (by decide) (by decide)
      | 2 => exact h021
    · exact hnz1 x₁ x₂ hx₁
  | 2 =>
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      match x₂ with
      | 0 => exact hstep (hnz1 1 0 (by decide)) h200 (by decide) (by decide)
      | 1 => exact hstep (hnz1 1 1 (by decide)) h210 (by decide) (by decide)
      | 2 => exact h022
    · exact hnz2 x₁ x₂ hx₁

private lemma tao_u_not_mem_flatHull_v :
    ((0, 1, 0) : TaoPt) ∉ flatHull (insert ((0, 0, 1) : TaoPt) (line (0, 0, 0) (1, 0, 0))) := by
  let P₁ : Set TaoPt := {p : TaoPt | p.2.1 = 0}
  have hP₁_flat : IsFlat P₁ := by
    intro a ha b hb z hz
    rcases hz with rfl | rfl | ⟨_, rfl⟩
    · exact ha
    · exact hb
    · change -(a.2.1 + b.2.1) = 0
      rw [ha, hb]; decide
  have hSv_sub : flatHull (insert ((0, 0, 1) : TaoPt) (line (0, 0, 0) (1, 0, 0))) ⊆ P₁ := by
    refine flatHull_minimal hP₁_flat ?_
    intro z hz
    rcases hz with rfl | hz
    · rfl
    · rw [tao_line_000_100] at hz
      rcases hz with rfl | rfl | rfl <;> rfl
  exact fun h => absurd (hSv_sub h) (by decide)

lemma taoLiner_not_hasKExchange_three : ¬ HasKExchange TaoPt 3 := by
  intro hEx3
  have hvL : ((0, 0, 1) : TaoPt) ∉ line (0, 0, 0) (1, 0, 0) := by
    rw [tao_line_000_100]; simp only [mem_insert_iff, mem_singleton_iff]; decide
  have hcard : #({((0, 0, 0) : TaoPt), (1, 0, 0)} : Set TaoPt) < 3 :=
    lt_of_le_of_lt (mk_pair_le_two _ _) (by norm_num)
  have hv_in :
      ((0, 0, 1) : TaoPt) ∈ flatHull (insert (0, 1, 0) ({(0, 0, 0), (1, 0, 0)} : Set TaoPt)) := by
    rw [← flatHull_insert_flatHull, flatHull_pair, tao_flatHull_u]
    exact mem_univ _
  have hv_not : ((0, 0, 1) : TaoPt) ∉ flatHull ({(0, 0, 0), (1, 0, 0)} : Set TaoPt) := by
    rwa [flatHull_pair]
  have hu_in := hEx3 ({(0, 0, 0), (1, 0, 0)} : Set TaoPt) hcard (0, 1, 0) (0, 0, 1) hv_in hv_not
  rw [← flatHull_insert_flatHull, flatHull_pair] at hu_in
  exact tao_u_not_mem_flatHull_v hu_in

/-- Example 3.3.21 (Terence Tao): There exists a `2`-balanced liner `X` with `|X|_2 = 3`
    that is not `3`-balanced and does not have the `3`-Exchange Property. -/
theorem exists_tao_balanced2_not_balanced3_not_kExchange3 :
    ∃ (Y : Type) (_ : Liner Y),
      IsKBalancedWith Y 2 3 ∧ ¬ IsKBalanced Y 3 ∧ ¬ HasKExchange Y 3 := by
  have hL : IsLine (line ((0, 0, 0) : TaoPt) (1, 0, 0)) := ⟨(0, 0, 0), (1, 0, 0), by decide, rfl⟩
  have huL : ((0, 1, 0) : TaoPt) ∉ line (0, 0, 0) (1, 0, 0) := by
    rw [tao_line_000_100]; simp only [mem_insert_iff, mem_singleton_iff]; decide
  have hvL : ((0, 0, 1) : TaoPt) ∉ line (0, 0, 0) (1, 0, 0) := by
    rw [tao_line_000_100]; simp only [mem_insert_iff, mem_singleton_iff]; decide
  refine ⟨TaoPt, taoLiner, ?_, ?_, ?_⟩
  · rw [isKBalancedWith_two_iff]
    rintro _ ⟨a, b, hab, rfl⟩
    exact ofThirdPoint_mk_line _ _ _ _ hab
  · rintro ⟨ν, h3⟩
    have hPu : IsPlane (flatHull (insert ((0, 1, 0) : TaoPt) (line (0, 0, 0) (1, 0, 0)))) :=
      isPlane_flatHull_insert hL huL
    have hPv : IsPlane (flatHull (insert ((0, 0, 1) : TaoPt) (line (0, 0, 0) (1, 0, 0)))) :=
      isPlane_flatHull_insert hL hvL
    have h1 : #(flatHull (insert ((0, 1, 0) : TaoPt) (line (0, 0, 0) (1, 0, 0)))) = ν :=
      h3 _ hPu.1 hPu.2
    have h2 : #(flatHull (insert ((0, 0, 1) : TaoPt) (line (0, 0, 0) (1, 0, 0)))) = ν :=
      h3 _ hPv.1 hPv.2
    rw [tao_flatHull_u] at h1
    have hlt : #(flatHull (insert ((0, 0, 1) : TaoPt) (line (0, 0, 0) (1, 0, 0)))) <
        #(Set.univ : Set TaoPt) :=
      lt_of_le_of_lt
        (Cardinal.mk_le_mk_of_subset
          (subset_sdiff_singleton (subset_univ _) tao_u_not_mem_flatHull_v))
        (mk_diff_singleton_lt (mem_univ ((0, 1, 0) : TaoPt)) Set.finite_univ)
    rw [h1, h2] at hlt
    exact lt_irrefl ν hlt
  · exact taoLiner_not_hasKExchange_three

end TaoHelpers

lemma taoLiner_parallel_disjoint {o x y : TaoPt} (hy : y ∉ @line TaoPt taoLiner o x) :
    @line TaoPt taoLiner (taoThird o y) (taoThird x y) ∩ @line TaoPt taoLiner o x = ∅ := by
  let : Liner TaoPt := taoLiner
  have hoy : o ≠ y := fun h => hy (h ▸ refl_left o x)
  have hxy : x ≠ y := fun h => hy (h ▸ refl_right o x)
  by_cases hox : o = x
  · subst hox
    exact line_self_inter_eq_empty fun h => taoThird_ne_left hoy (by rwa [line_self] at h)
  have hne_t : ∀ a b c : TaoPt, taoThird (taoThird a c) (taoThird b c) = a → c = b := by
    rintro ⟨a₁, a₂, a₃⟩ ⟨b₁, b₂, b₃⟩ ⟨c₁, c₂, c₃⟩ h
    simp only [taoThird, Prod.mk.injEq] at h
    have hc : ∀ u v w : Fin 3, -(-(u + w) + -(v + w)) = u → w = v := by decide
    have h1 := hc a₁ b₁ c₁ h.1; have h2 := hc a₂ b₂ c₂ h.2.1
    subst h1; subst h2
    have h3 := h.2.2
    have hf0 : ∀ u : Fin 3, u - u = 0 := by decide
    have hf1 : ∀ u v : Fin 3, -(u + v) - -(v + v) = -(u - v) := by decide
    have hzero : taoF 0 0 = 0 := by decide
    rw [hf1, hf1, hf0, hf0, hzero, taoF_neg] at h3
    have hc3 : ∀ f u v w : Fin 3, f - (f - (u + w) + (0 - (v + w))) = u → w = v := by decide
    exact Prod.ext rfl (Prod.ext rfl (hc3 _ a₃ b₃ c₃ h3))
  have hne_t_ox : taoThird (taoThird o y) (taoThird x y) ≠ taoThird o x := by
    intro h; apply hy
    rcases o with ⟨o₁, o₂, o₃⟩; rcases x with ⟨x₁, x₂, x₃⟩; rcases y with ⟨y₁, y₂, y₃⟩
    simp only [taoThird, Prod.mk.injEq] at h
    have hc : ∀ u v w : Fin 3, -(-(u + w) + -(v + w)) = -(u + v) → w = -(u + v) := by decide
    have h1 := hc o₁ x₁ y₁ h.1; have h2 := hc o₂ x₂ y₂ h.2.1
    subst h1; subst h2
    have h3 := h.2.2
    have hf1 : ∀ u v : Fin 3, -(u + -(u + v)) - -(v + -(u + v)) = -(u - v) := by decide
    have hf2 : ∀ u v : Fin 3, u - -(u + v) = -(u - v) := by decide
    have hf3 : ∀ u v : Fin 3, v - -(u + v) = u - v := by decide
    rw [hf1, hf1, hf2, hf2, hf3, hf3, taoF_neg] at h3
    have hc3 : ∀ f u v w : Fin 3,
        f - (f - (u + w) + (f - (v + w))) = f - (u + v) → w = f - (u + v) := by decide
    exact Or.inr (Or.inr ⟨hox, Prod.ext rfl (Prod.ext rfl (hc3 _ o₃ x₃ y₃ h3))⟩)
  ext w
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hw1, hw2⟩
  rcases hw1 with rfl | rfl | ⟨_, rfl⟩ <;> rcases hw2 with h | h | ⟨_, h⟩
  · exact taoThird_ne_left hoy h
  · exact hy (by rw [← taoThird_invol o y, h]; exact Or.inr (Or.inr ⟨hox, rfl⟩))
  · exact hy (by
      have : y = x := by rw [← taoThird_invol o y, h, taoThird_invol o x]
      exact this ▸ refl_right o x)
  · exact hy (by
      rw [← taoThird_invol x y, h, taoThird_comm x o]
      exact Or.inr (Or.inr ⟨hox, rfl⟩))
  · exact taoThird_ne_left hxy h
  · exact hy (by
      have : y = o := by rw [← taoThird_invol x y, h, taoThird_comm o x, taoThird_invol x o]
      exact this ▸ refl_left o x)
  · exact hy (hne_t o x y h ▸ refl_right o x)
  · exact hy (hne_t x o y (by rwa [taoThird_comm (taoThird x y)]) ▸ refl_left o x)
  · exact hne_t_ox h

/-- Exercise 3.6.9: There exists an affine liner which is not 3-regular. -/
theorem exists_affine_not_isKRegular_three :
    ∃ (Y : Type) (_ : Liner Y), IsAffine Y ∧ ¬ IsKRegular Y 3 := by
  let : Liner TaoPt := taoLiner
  refine ⟨TaoPt, taoLiner, ?_, ?_⟩
  · intro o x y p ⟨hpxy, hpox⟩
    by_cases hpoy : p ∈ line o y
    · refine ⟨p, hpoy, fun v hvoy => ?_⟩
      constructor
      · rintro rfl; exact line_self_inter_eq_empty hpox
      · intro hdisj
        by_contra hpv
        have hline : line v p = line o y := line_eq_of_mem hvoy hpoy (Ne.symm hpv)
        exact not_mem_of_inter_eq_empty hdisj (hline ▸ refl_left o y) (refl_left o x)
    · have hyox : y ∉ line o x := fun hyox => hpox (isFlat_line o x x (refl_right o x) y hyox hpxy)
      have hxy : x ≠ y := fun h => hyox (h ▸ refl_right o x)
      have hoy : o ≠ y := fun h => hyox (h ▸ refl_left o x)
      have hp_eq : p = taoThird x y := by
        rcases hpxy with rfl | rfl | ⟨_, rfl⟩
        · exact (hpox (refl_right o p)).elim
        · exact (hpoy (refl_right o p)).elim
        · rfl
      refine ⟨taoThird o y, Or.inr (Or.inr ⟨hoy, rfl⟩), fun v hvoy => ?_⟩
      constructor
      · rintro rfl
        rw [hp_eq]
        exact taoLiner_parallel_disjoint hyox
      · intro hdisj
        rcases hvoy with rfl | rfl | ⟨_, rfl⟩
        · exact (not_mem_of_inter_eq_empty hdisj (refl_left v p) (refl_left v x)).elim
        · have hvp : v ≠ p := fun h => hpoy (h ▸ refl_right o v)
          have hline : line v p = line x v := line_eq_of_mem (refl_right x v) hpxy hvp
          exact (not_mem_of_inter_eq_empty hdisj (hline ▸ refl_left x v) (refl_right o x)).elim
        · rfl
  · intro h3Reg
    exact taoLiner_not_hasKExchange_three
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_of_isKRegular h3Reg)).2

/-! ### Example 3.3.26 (`ex3326Liner`) -/

/-- Carrier `⋃ k ∈ K, {k} × k` for Example 3.3.26 (in `Type (u + 1)` so it works for any
    set `K : Set Cardinal.{u}` without a smallness assumption). -/
abbrev Ex3326Pt (K : Set Cardinal.{u}) : Type (u + 1) :=
  Σ k : K, ULift.{u + 1, u} k.1.out

/-- Liner structure on `Ex3326Pt K`. -/
@[instance_reducible]
def ex3326Liner (K : Set Cardinal.{u}) : Liner (Ex3326Pt K) :=
  ofStrictCollinear (fun x y z : Ex3326Pt K => x.1 = y.1 ∧ x.1 = z.1)
    (fun ⟨hxy, hxz⟩ => ⟨⟨hxz, hxy⟩, ⟨hxy.symm, hxy.symm.trans hxz⟩⟩)
    (fun _ _ ⟨hax, hab⟩ ⟨hay, _⟩ =>
      ⟨⟨hax.symm, hax.symm.trans hay⟩, ⟨hax.symm.trans hab, hax.symm.trans hay⟩⟩)

/-- Example 3.3.26: For every set `K` of non-zero cardinals with `1, 2 ∈ K`, there exists a
    projective liner `Y` of cardinality `∑ k ∈ K, k` and rank `2 * #K - 1` whose set of
    point-pair line cardinalities `{#(line x y) | x, y ∈ Y}` equals `K`. -/
theorem exists_projective_liner_with_line_cards (K : Set Cardinal.{u})
    (hpos : ∀ k ∈ K, k ≠ 0) (h1 : (1 : Cardinal.{u}) ∈ K) (h2 : (2 : Cardinal.{u}) ∈ K) :
    ∃ (Y : Type (u + 1)) (_ : Liner Y),
      IsProjective Y ∧
      #Y = Cardinal.sum (fun k : K => Cardinal.lift.{u + 1, u} k.1) ∧
      rank (Set.univ : Set Y) = cardSubOne (2 * #K) ∧
      {#(line x y) | (x : Y) (y : Y)} = Cardinal.lift.{u + 1, u} '' K := by
  let : Liner (Ex3326Pt K) := ex3326Liner K
  have hfiber_card : ∀ k : K, #{z : Ex3326Pt K | z.1 = k} = Cardinal.lift.{u + 1, u} k.1 := by
    intro k
    let e : {z : Ex3326Pt K | z.1 = k} ≃ ULift.{u + 1, u} k.1.out :=
      { toFun := fun ⟨⟨j, a⟩, hj⟩ => hj ▸ a
        invFun := fun a => ⟨⟨k, a⟩, rfl⟩
        left_inv := fun ⟨⟨j, a⟩, hj⟩ => by subst hj; rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_out]
  have hline_same : ∀ {x y : Ex3326Pt K}, x ≠ y → x.1 = y.1 →
      line x y = {z : Ex3326Pt K | z.1 = x.1} := by
    intro x y hxy h1eq
    ext z
    constructor
    · rintro (rfl | rfl | ⟨_, hxz, _⟩)
      · rfl
      · exact h1eq.symm
      · exact hxz.symm
    · intro hz
      exact Or.inr (Or.inr ⟨hxy, hz.symm, h1eq⟩)
  have h1ne : Nonempty ((1 : Cardinal.{u}).out) :=
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact one_ne_zero)
  have htwo : ∀ {k : Cardinal.{u}}, k ∈ K → k ≠ 1 →
      ∃ a b : ULift.{u + 1, u} k.out, a ≠ b := by
    intro k hk hk1
    by_contra h; push Not at h
    have hle1 : #(Set.univ : Set (ULift.{u + 1, u} k.out)) ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr fun a _ b _ => h a b
    rw [Cardinal.mk_univ, Cardinal.mk_uLift, Cardinal.mk_out] at hle1
    have hle1' : k ≤ 1 :=
      Cardinal.lift_le.{u + 1, u}.mp (by simpa only [Cardinal.lift_one] using hle1)
    exact hk1 (le_antisymm hle1' (Cardinal.one_le_iff_ne_zero.mpr (hpos k hk)))
  refine ⟨Ex3326Pt K, ex3326Liner K, ?_, ?_, ?_, ?_⟩
  · intro o x y p hpxy v ⟨hvoy, hvp⟩
    rcases hpxy with rfl | rfl | ⟨hxy, hxp, hxy1⟩
    · exact ⟨p, refl_right v p, refl_right o p⟩
    · rcases hvoy with rfl | rfl | ⟨hoy, hov, hoy1⟩
      · exact ⟨v, refl_left v p, refl_left v x⟩
      · exact (hvp rfl).elim
      · exact ⟨o, Or.inr (Or.inr ⟨hvp, hov.symm, hov.symm.trans hoy1⟩), refl_left o x⟩
    · rcases hvoy with rfl | rfl | ⟨hoy, hov, hoy1⟩
      · exact ⟨v, refl_left v p, refl_left v x⟩
      · exact ⟨x, Or.inr (Or.inr ⟨hvp, hxy1.symm, hxy1.symm.trans hxp⟩), refl_right o x⟩
      · exact ⟨o,
          Or.inr (Or.inr ⟨hvp, hov.symm, hov.symm.trans (hoy1.trans (hxy1.symm.trans hxp))⟩),
          refl_left o x⟩
  · rw [Cardinal.mk_sigma]
    congr 1
    funext k
    rw [Cardinal.mk_uLift, Cardinal.mk_out]
  · have hK_rest_eq : #{k : K // k.1 ≠ 1} = cardSubOne #K := by
      let e : {k : K // k.1 ≠ 1} ≃ (K \ ({1} : Set Cardinal.{u}) : Set Cardinal.{u}) :=
        { toFun := fun ⟨⟨k, hk⟩, hne⟩ => ⟨k, hk, hne⟩
          invFun := fun ⟨k, hk, hne⟩ => ⟨⟨k, hk⟩, hne⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Cardinal.mk_congr e, mk_sdiff_singleton_eq_sub_one h1]
    have hcard_rank : 1 + 2 * #{k : K // k.1 ≠ 1} = cardSubOne (2 * #K) := by
      rw [hK_rest_eq]
      have h1le : (1 : Cardinal.{u + 1}) ≤ #K :=
        Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨⟨1, h1⟩⟩)
      by_cases hfin : #K < ℵ₀
      · rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
        have hn1 : 1 ≤ n := by exact_mod_cast (hn ▸ h1le)
        have h2n : (2 : Cardinal.{u + 1}) * (n : Cardinal.{u + 1}) =
            ((2 * n : ℕ) : Cardinal.{u + 1}) := by
          push_cast; rfl
        rw [hn, cardSubOne_nat, h2n, cardSubOne_nat]
        exact_mod_cast (by omega : 1 + 2 * (n - 1) = 2 * n - 1)
      · push Not at hfin
        have h2lt : (2 : Cardinal.{u + 1}) < ℵ₀ := by simp
        have h2c : (2 : Cardinal.{u + 1}) * #K = #K :=
          Cardinal.mul_eq_right hfin (le_trans (le_of_lt h2lt) hfin) (by norm_num)
        rw [cardSubOne_of_aleph0_le hfin, h2c, cardSubOne_of_aleph0_le hfin, add_comm,
          Cardinal.add_one_of_aleph0_le hfin]
    rw [← hcard_rank]
    apply le_antisymm
    · let x₁ : ULift.{u + 1, u} (1 : Cardinal.{u}).out := ULift.up (Classical.choice h1ne)
      let g₁ : {k : K // k.1 ≠ 1} → Ex3326Pt K :=
        fun k => ⟨k.1, Classical.choose (htwo k.1.2 k.2)⟩
      let g₂ : {k : K // k.1 ≠ 1} → Ex3326Pt K :=
        fun k => ⟨k.1, Classical.choose (Classical.choose_spec (htwo k.1.2 k.2))⟩
      let B : Set (Ex3326Pt K) := {⟨⟨1, h1⟩, x₁⟩} ∪ Set.range g₁ ∪ Set.range g₂
      have hspan : (Set.univ : Set (Ex3326Pt K)) ⊆ flatHull B := by
        intro ⟨k, c⟩ _
        by_cases hk1 : k.1 = 1
        · have hk_eq : k = ⟨1, h1⟩ := Subtype.ext hk1
          subst hk_eq
          have hsub : (Set.univ : Set (ULift.{u + 1, u} (1 : Cardinal.{u}).out)).Subsingleton :=
            Cardinal.mk_le_one_iff_set_subsingleton.mp (by
              rw [Cardinal.mk_univ, Cardinal.mk_uLift, Cardinal.mk_out, Cardinal.lift_one])
          have hcx : c = x₁ := hsub (mem_univ c) (mem_univ x₁)
          rw [hcx]
          exact subset_flatHull B (Or.inl (Or.inl rfl))
        · let k' : {k : K // k.1 ≠ 1} := ⟨k, hk1⟩
          have hg1 : g₁ k' ∈ flatHull B := subset_flatHull B (Or.inl (Or.inr ⟨k', rfl⟩))
          have hg2 : g₂ k' ∈ flatHull B := subset_flatHull B (Or.inr ⟨k', rfl⟩)
          have hne_g : g₁ k' ≠ g₂ k' := fun heq =>
            Classical.choose_spec (Classical.choose_spec (htwo k'.1.2 k'.2))
              (eq_of_heq (Sigma.mk.inj heq).2)
          have hmem : (⟨k, c⟩ : Ex3326Pt K) ∈ line (g₁ k') (g₂ k') := by
            rw [hline_same hne_g rfl]
            rfl
          exact isFlat_flatHull B (g₁ k') hg1 (g₂ k') hg2 hmem
      have hB_le : #B ≤ 1 + 2 * #{k : K // k.1 ≠ 1} := by
        calc #B ≤ #({⟨⟨1, h1⟩, x₁⟩} ∪ Set.range g₁ : Set (Ex3326Pt K)) + #(Set.range g₂) :=
              Cardinal.mk_union_le _ _
          _ ≤ #({⟨⟨1, h1⟩, x₁⟩} : Set (Ex3326Pt K)) + #(Set.range g₁) + #(Set.range g₂) :=
              add_le_add (Cardinal.mk_union_le _ _) le_rfl
          _ ≤ 1 + #{k : K // k.1 ≠ 1} + #{k : K // k.1 ≠ 1} := by
              rw [Cardinal.mk_singleton]
              exact add_le_add (add_le_add le_rfl Cardinal.mk_range_le) Cardinal.mk_range_le
          _ = 1 + (#{k : K // k.1 ≠ 1} + #{k : K // k.1 ≠ 1}) := add_assoc _ _ _
          _ = 1 + 2 * #{k : K // k.1 ≠ 1} := by rw [two_mul]
      exact le_trans (rank_le_mk_of_subset_flatHull hspan) hB_le
    · rcases exists_set_mk_eq_rank (Set.univ : Set (Ex3326Pt K)) with ⟨B, hspan, hBmk⟩
      rw [← hBmk]
      let B₁ : Set (Ex3326Pt K) := {p ∈ B | p.1.1 = 1}
      let Brest : Set (Ex3326Pt K) := {p ∈ B | p.1.1 ≠ 1}
      have hB_eq : B = B₁ ∪ Brest := by
        ext p; simp only [B₁, Brest, mem_union, mem_ofPred_eq]
        by_cases h : p.1.1 = 1 <;> simp [h]
      have hdisj : Disjoint B₁ Brest := by
        rw [Set.disjoint_left]; intro p hp1 hpr; exact hpr.2 hp1.2
      have hB₁_ge : (1 : Cardinal.{u + 1}) ≤ #B₁ := by
        have hne_B₁ : B₁.Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          let F : Set (Ex3326Pt K) := {p : Ex3326Pt K | p.1.1 ≠ 1}
          have hF_flat : IsFlat F := by
            intro x hx y hy z hz
            rcases hz with rfl | rfl | ⟨_, hxz, _⟩
            · exact hx
            · exact hy
            · change z.1.1 ≠ 1; rw [← hxz]; exact hx
          have hBF : B ⊆ F := fun p hp => fun hp1 => by
            have : p ∈ B₁ := ⟨hp, hp1⟩
            rw [hempty] at this; exact this
          have hmem : (⟨⟨1, h1⟩, ULift.up (Classical.choice h1ne)⟩ : Ex3326Pt K) ∈ F :=
            flatHull_minimal hF_flat hBF (hspan (mem_univ _))
          exact hmem rfl
        exact Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr hne_B₁.to_subtype)
      have hBrest_ge : 2 * #{k : K // k.1 ≠ 1} ≤ #Brest := by
        let e : Brest ≃ Σ k : {k : K // k.1 ≠ 1}, {p : Ex3326Pt K | p ∈ B ∧ p.1 = k.1} :=
          { toFun := fun ⟨p, hpB, hpne⟩ => ⟨⟨p.1, hpne⟩, ⟨p, hpB, rfl⟩⟩
            invFun := fun ⟨⟨k, hkne⟩, ⟨p, hpB, hpk⟩⟩ => ⟨p, hpB, hpk ▸ hkne⟩
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨⟨k, hkne⟩, ⟨⟨k', a⟩, hpB, hpk⟩⟩ => by
              dsimp only at hpk
              subst hpk
              rfl }
        rw [Cardinal.mk_congr e, Cardinal.mk_sigma]
        have hfib_ge2 : ∀ k : {k : K // k.1 ≠ 1},
            (2 : Cardinal.{u + 1}) ≤ #{p : Ex3326Pt K | p ∈ B ∧ p.1 = k.1} := by
          intro k
          set Bk : Set (Ex3326Pt K) := {p : Ex3326Pt K | p ∈ B ∧ p.1 = k.1}
          have hnot_ss : ¬ Bk.Subsingleton := by
            intro hss
            let F : Set (Ex3326Pt K) := {p : Ex3326Pt K | p.1 ≠ k.1} ∪ Bk
            have hF_flat : IsFlat F := by
              intro x hx y hy z hz
              rcases hz with rfl | rfl | ⟨hxy, hxz, hxy1⟩
              · exact hx
              · exact hy
              · by_cases hxk : x.1 = k.1
                · rcases hx with hxne | hxBk
                  · exact (hxne hxk).elim
                  · rcases hy with hyne | hyBk
                    · exact (hyne (hxy1.symm.trans hxk)).elim
                    · exact (hxy (hss hxBk hyBk)).elim
                · exact Or.inl (fun h => hxk (hxz.trans h))
            have hBF : B ⊆ F := fun p hp => by
              by_cases hpk : p.1 = k.1
              · exact Or.inr ⟨hp, hpk⟩
              · exact Or.inl hpk
            have hsub_fib : {p : Ex3326Pt K | p.1 = k.1} ⊆ Bk := fun p hp => by
              rcases flatHull_minimal hF_flat hBF (hspan (mem_univ p)) with hne | hBk
              · exact (hne hp).elim
              · exact hBk
            have hle1 : Cardinal.lift.{u + 1, u} k.1.1 ≤ Cardinal.lift.{u + 1, u} 1 := by
              rw [Cardinal.lift_one, ← hfiber_card k.1]
              exact le_trans (Cardinal.mk_le_mk_of_subset hsub_fib)
                (Cardinal.mk_le_one_iff_set_subsingleton.mpr hss)
            exact k.2 (le_antisymm (Cardinal.lift_le.mp hle1)
              (Cardinal.one_le_iff_ne_zero.mpr (hpos k.1.1 k.1.2)))
          rcases Set.not_subsingleton_iff.mp hnot_ss with ⟨p, hp, q, hq, hpq⟩
          calc (2 : Cardinal.{u + 1}) = #({p, q} : Set (Ex3326Pt K)) := (mk_pair_eq_two hpq).symm
            _ ≤ #Bk := Cardinal.mk_le_mk_of_subset
                (fun z hz => by rcases hz with rfl | rfl <;> assumption)
        calc 2 * #{k : K // k.1 ≠ 1}
            = #{k : K // k.1 ≠ 1} * 2 := mul_comm _ _
          _ = Cardinal.sum (fun _ : {k : K // k.1 ≠ 1} => (2 : Cardinal.{u + 1})) := by
              simp only [Cardinal.sum_const, Cardinal.lift_id]
          _ ≤ Cardinal.sum
                (fun k : {k : K // k.1 ≠ 1} => #{p : Ex3326Pt K | p ∈ B ∧ p.1 = k.1}) :=
              Cardinal.sum_le_sum _ _ hfib_ge2
      rw [hB_eq, Cardinal.mk_union_of_disjoint hdisj]
      exact add_le_add hB₁_ge hBrest_ge
  · ext c
    constructor
    · rintro ⟨x, y, rfl⟩
      by_cases hxy : x = y
      · subst hxy
        rw [line_self, Cardinal.mk_singleton]
        exact ⟨1, h1, Cardinal.lift_one⟩
      · by_cases h1eq : x.1 = y.1
        · rw [hline_same hxy h1eq, hfiber_card x.1]
          exact ⟨x.1.1, x.1.2, rfl⟩
        · have hpair : line x y = ({x, y} : Set (Ex3326Pt K)) := by
            ext z
            change (z = x ∨ z = y ∨ (x ≠ y ∧ x.1 = z.1 ∧ x.1 = y.1)) ↔
              z ∈ ({x, y} : Set (Ex3326Pt K))
            simp only [mem_insert_iff, mem_singleton_iff, h1eq, and_false, or_false]
          rw [hpair, mk_pair_eq_two hxy]
          exact ⟨2, h2, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      by_cases hk1 : k = 1
      · subst hk1
        let x : Ex3326Pt K := ⟨⟨1, hk⟩, ULift.up (Classical.choice h1ne)⟩
        exact ⟨x, x, by rw [line_self, Cardinal.mk_singleton, Cardinal.lift_one]⟩
      · rcases htwo hk hk1 with ⟨a, b, hab⟩
        let x : Ex3326Pt K := ⟨⟨k, hk⟩, a⟩
        let y : Ex3326Pt K := ⟨⟨k, hk⟩, b⟩
        have hxy : x ≠ y := fun h => hab (eq_of_heq (Sigma.mk.inj h).2)
        exact ⟨x, y, by rw [hline_same hxy rfl, hfiber_card ⟨k, hk⟩]⟩

end Liner
