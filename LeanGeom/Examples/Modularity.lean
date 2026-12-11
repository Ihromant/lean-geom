import LeanGeom.Liner.Modularity.Regularity
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Axioms.Balanced
import LeanGeom.Liner.Axioms.Parallelity
import Mathlib.Data.ZMod.Basic
import LeanGeom.Examples.Playfair

/-!
# Modularity Examples and Exercises (Chapter 5)

- **Exercise 5.4.3** (`exercise_5_4_3`):
  Hall's 81-point liner (`Hall81` from Example 4.1.11) is affine and not weakly modular.
- **Example 5.4.4** (`Ex544Pt`, `example_5_4_4`):
  A 10-point ranked proaffine liner (`AG(2, 3)` with an added point joined by 2-point lines)
  that is neither weakly modular nor balanced.
- **Exercise 5.6.15** (`isProaffine_of_isBalanced_isRegular_mk_line_le_four`):
  Every balanced regular liner with `|X|₂ ≤ 4` is proaffine (using Spence's classification of
  `S(2, 4, 25)` as an isolated axiom `not_exists_regular_S2425`).
- **Example 5.6.16** (`Denniston`, `example_5_6_16`):
  The 120-point Denniston maximal `(120, 8)`-arc in `AG(2, 16)` defined via
  `q(x, y) = x² + t³ x y + y² ∈ H` over `𝔽₁₆ = 𝔽₂[t]/(t⁴ + t + 1)`, proved to be regular,
  balanced, non-proaffine, of rank `3`, with `|X|₂ = 8` and `|X| = |X|₃ = 120`.
-/

universe u

namespace Liner

open Cardinal

variable {X : Type u} [Liner X]

/-- **Spence's classification of `S(2, 4, 25)`** (computer-assisted, 1995):
No regular liner with line size `4` and `25` points exists.

**WARNING**: This axiom is included solely to complete Exercise 5.6.15 and must **never** be used
in any other proof. -/
axiom not_exists_regular_S2425 (X : Type u) [Liner X] :
  IsRegular X → IsKBalancedWith X 2 4 → #(Set.univ : Set X) = 25 → False

/-- **Exercise 5.6.15 (Hetman)**: Every balanced regular liner `X` with `|X|₂ ≤ 4` is proaffine.
(Uses `not_exists_regular_S2425` for the rank-3 `S(2, 4, 25)` case.) -/
theorem isProaffine_of_isBalanced_isRegular_mk_line_le_four
    (hBal : IsBalanced X) (hReg : IsRegular X)
    {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (hμ : μ ≤ 4) :
    IsProaffine X := by
  have hR : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  by_cases hrk3 : 3 ≤ rank (Set.univ : Set X)
  · have hμ_fin : μ < ℵ₀ := lt_of_le_of_lt hμ (Cardinal.lt_aleph0.mpr ⟨4, by norm_cast⟩)
    obtain ⟨m₂, rfl⟩ := Cardinal.lt_aleph0.mp hμ_fin
    have hm₂_le4 : m₂ ≤ 4 := by exact_mod_cast hμ
    by_cases hm₂_le3 : m₂ ≤ 3
    · refine isProaffine_of_mk_line_le_three fun L hL => ?_
      rw [h2.mk_line hL]
      exact_mod_cast hm₂_le3
    · have hm₂_eq4 : m₂ = 4 := by omega
      subst hm₂_eq4
      obtain ⟨ν, h3⟩ := hBal 3
      obtain ⟨P, hP⟩ := exists_plane_of_three_le_rank_univ hrk3
      have hν_le25 : ν ≤ 25 := by
        rw [← h3 P hP.1 hP.2]
        simpa using mk_plane_le_of_isRegular hReg h2 hP
      have hν_fin : ν < ℵ₀ := lt_of_le_of_lt hν_le25 (Cardinal.lt_aleph0.mpr ⟨25, by norm_cast⟩)
      obtain ⟨m₃, rfl⟩ := Cardinal.lt_aleph0.mp hν_fin
      have hm₃_le25 : m₃ ≤ 25 := by exact_mod_cast hν_le25
      by_cases hrk4 : 4 ≤ rank (Set.univ : Set X)
      · exact (((balanced_regular_tfae_rank_ge_four hBal hrk4 h2 h3).out 1 5 rfl rfl).mp hReg).2
      · have hrk3_eq : rank (Set.univ : Set X) = 3 :=
          cardinal_eq_nat_of_le_of_lt hrk3 (lt_of_not_ge hrk4)
        obtain ⟨L, hL, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
        have hm₃_gt4 : (4 : Cardinal.{u}) < (m₃ : Cardinal.{u}) := by
          have hle : ((4 : ℕ) : Cardinal.{u}) + 1 ≤ (m₃ : Cardinal.{u}) := by
            rw [← h2.mk_line hL, ← Cardinal.mk_insert hxL, ← h3 P hP.1 hP.2]
            exact Cardinal.mk_le_mk_of_subset (Set.insert_subset hxP hLP)
          have hnat : 5 ≤ m₃ := by exact_mod_cast hle
          exact_mod_cast (show 4 < m₃ by omega)
        obtain ⟨_, hpar_imp, hdvd_imp⟩ := balanced2_balanced3_structure hrk3 h2 h3
        obtain ⟨κ, ⟨hPar, hm₃_card⟩, _⟩ := hpar_imp hm₃_gt4
        have hκ_fin : κ < ℵ₀ := by
          by_contra hInf
          rw [not_lt] at hInf
          have hm₃_inf : ℵ₀ ≤ (m₃ : Cardinal.{u}) := by
            rw [hm₃_card, cardSubOne_nat]
            have hle : κ ≤ (κ + 4) * (3 : Cardinal.{u}) := by
              calc κ = κ * 1 := (mul_one _).symm
                _ ≤ (κ + 4) * 3 := mul_le_mul' le_self_add (by norm_num)
            exact hInf.trans (hle.trans le_add_self)
          exact not_lt_of_ge hm₃_inf (Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩)
        obtain ⟨p, rfl⟩ := Cardinal.lt_aleph0.mp hκ_fin
        have hm₃_eq : m₃ = 1 + (p + 4) * 3 := by
          rw [cardSubOne_nat] at hm₃_card
          exact_mod_cast hm₃_card
        have hdvd : 4 ∣ (p - 1) * p :=
          (hdvd_imp (Cardinal.lt_aleph0.mpr ⟨m₃, by norm_cast⟩) 4 m₃ rfl rfl (p + 4) p
            (by omega) (by omega)).2
        have hp_le4 : p ≤ 4 := by omega
        have hp_cases : p = 0 ∨ p = 1 ∨ p = 4 := by
          have : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · norm_num at hdvd
          · norm_num at hdvd
          · exact Or.inr (Or.inr rfl)
        rcases hp_cases with rfl | rfl | rfl
        · exact isProaffine_of_isProjective (isKParallel_zero_iff_isProjective.mp hPar)
        · exact isProaffine_of_isAffine (isAffine_of_isKParallel_one (by simpa using hPar))
        · exfalso
          have hm₃_25 : m₃ = 25 := by omega
          have huniv : #(Set.univ : Set X) = 25 := by
            rw [h3 Set.univ isFlat_univ hrk3_eq, hm₃_25]
            norm_cast
          exact not_exists_regular_S2425 X hReg h2 huniv
  · -- `rank Set.univ ≤ 2`: `IsProaffine X` holds trivially.
    intro o x y p ⟨hpxy, hpox⟩
    by_cases hox : o = x
    · subst hox
      refine ⟨p, ?_, fun v ⟨hv, hvp⟩ => ⟨o, ?_, pair_subset_line o o (Or.inl rfl)⟩⟩
      · exact hpxy
      · have hop : o ≠ p := fun h => hpox (h ▸ pair_subset_line o o (Or.inl rfl))
        have hline_eq : line v p = line o y :=
          line_eq_of_mem hv hpxy hvp
        rw [hline_eq]
        exact pair_subset_line o y (Or.inl rfl)
    · exfalso
      have hL : IsLine (line o x) := ⟨o, x, hox, rfl⟩
      have hL_rk : rank (line o x) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      have huniv_rk : rank (Set.univ : Set X) = 2 :=
        le_antisymm
          (le_of_not_gt fun h => hrk3 <| by
            have h3 := cardinal_add_one_le_of_lt (Cardinal.lt_aleph0.mpr ⟨2, by norm_cast⟩) h
            simpa [show (2 : Cardinal.{u}) + 1 = 3 by norm_num] using h3)
          (hL_rk ▸ rank_mono (Set.subset_univ _))
      have hEq := hR (line o x) Set.univ (isFlat_line o x) isFlat_univ (Set.subset_univ _)
        (hL_rk.trans huniv_rk.symm) (by rw [hL_rk]; exact Cardinal.lt_aleph0.mpr ⟨2, by norm_cast⟩)
      exact hpox (hEq ▸ Set.mem_univ p)

/-! ### `𝔽₁₆ = 𝔽₂[t] / (t⁴ + t + 1)` arithmetic -/

private def gf16Add (a b : Fin 16) : Fin 16 :=
  ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

private def gf16MulNat (a b : Nat) : Nat :=
  let s0 := if b &&& 1 = 1 then a else 0
  let a1 := let x := a <<< 1; if x ≥ 16 then x ^^^ 19 else x
  let s1 := if b &&& 2 = 2 then s0 ^^^ a1 else s0
  let a2 := let x := a1 <<< 1; if x ≥ 16 then x ^^^ 19 else x
  let s2 := if b &&& 4 = 4 then s1 ^^^ a2 else s1
  let a3 := let x := a2 <<< 1; if x ≥ 16 then x ^^^ 19 else x
  if b &&& 8 = 8 then s2 ^^^ a3 else s2

private def gf16Mul (a b : Fin 16) : Fin 16 :=
  ⟨gf16MulNat a.val b.val % 16, Nat.mod_lt _ (by decide)⟩

private lemma gf16Add_comm (a b : Fin 16) : gf16Add a b = gf16Add b a := by revert a b; decide
private lemma gf16Add_assoc (a b c : Fin 16) :
    gf16Add (gf16Add a b) c = gf16Add a (gf16Add b c) := by revert a b c; decide
private instance : Std.Commutative gf16Add := ⟨gf16Add_comm⟩
private instance : Std.Associative gf16Add := ⟨gf16Add_assoc⟩
private lemma gf16Add_self (a : Fin 16) : gf16Add a a = 0 := by revert a; decide
private lemma gf16Add_zero (a : Fin 16) : gf16Add a 0 = a := by revert a; decide
private lemma gf16Add_eq_zero_iff (a b : Fin 16) : gf16Add a b = 0 ↔ a = b := by revert a b; decide
private lemma gf16Mul_comm (a b : Fin 16) : gf16Mul a b = gf16Mul b a := by revert a b; decide
private lemma gf16Mul_assoc (a b c : Fin 16) :
    gf16Mul (gf16Mul a b) c = gf16Mul a (gf16Mul b c) := by revert a b c; decide
private instance : Std.Commutative gf16Mul := ⟨gf16Mul_comm⟩
private instance : Std.Associative gf16Mul := ⟨gf16Mul_assoc⟩
private lemma gf16Mul_zero (a : Fin 16) : gf16Mul a 0 = 0 := by revert a; decide
private lemma gf16Zero_mul (a : Fin 16) : gf16Mul 0 a = 0 := by revert a; decide
private lemma gf16Mul_one (a : Fin 16) : gf16Mul a 1 = a := by revert a; decide
private lemma gf16Mul_add (a b c : Fin 16) :
    gf16Mul a (gf16Add b c) = gf16Add (gf16Mul a b) (gf16Mul a c) := by revert a b c; decide
private lemma gf16Add_mul (a b c : Fin 16) :
    gf16Mul (gf16Add a b) c = gf16Add (gf16Mul a c) (gf16Mul b c) := by revert a b c; decide
private lemma gf16Mul_eq_zero_iff (a b : Fin 16) :
    gf16Mul a b = 0 ↔ a = 0 ∨ b = 0 := by revert a b; decide
private lemma gf16_exists_inv (a : Fin 16) (ha : a ≠ 0) : ∃ b : Fin 16, gf16Mul a b = 1 := by
  revert a ha; decide

/-! ### Affine plane `AG(2, 16)` -/

private def ag16Det (a b c : Fin 16 × Fin 16) : Prop :=
  gf16Mul (gf16Add b.1 a.1) (gf16Add c.2 a.2) = gf16Mul (gf16Add b.2 a.2) (gf16Add c.1 a.1)

private instance : DecidableRel (fun (p : (Fin 16 × Fin 16) × (Fin 16 × Fin 16)) c =>
    ag16Det p.1 p.2 c) := fun _ _ => inferInstanceAs (Decidable (_ = _))

private def ag16L (a b c : Fin 16 × Fin 16) : Prop :=
  (a = c → b = a) ∧ ag16Det a b c

private lemma ag16_param {a b c : Fin 16 × Fin 16} (hab : a ≠ b) (h : ag16Det a c b) :
    ∃ t : Fin 16, c = (gf16Add a.1 (gf16Mul t (gf16Add b.1 a.1)),
                       gf16Add a.2 (gf16Mul t (gf16Add b.2 a.2))) := by
  unfold ag16Det at h
  by_cases h1 : gf16Add b.1 a.1 ≠ 0
  · obtain ⟨inv, hinv⟩ := gf16_exists_inv _ h1
    refine ⟨gf16Mul (gf16Add c.1 a.1) inv, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [gf16Mul_assoc, gf16Mul_comm inv, hinv, gf16Mul_one,
        gf16Add_comm c.1 a.1, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]
    · dsimp only
      have h2 : gf16Mul (gf16Mul (gf16Add c.1 a.1) inv) (gf16Add b.2 a.2) = gf16Add c.2 a.2 := by
        rw [gf16Mul_comm (gf16Add c.1 a.1) inv, gf16Mul_assoc, h,
          gf16Mul_comm (gf16Add c.2 a.2), ← gf16Mul_assoc, gf16Mul_comm inv, hinv,
          gf16Mul_comm 1, gf16Mul_one]
      rw [h2, gf16Add_comm c.2 a.2, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]
  · push Not at h1
    have h1' : b.1 = a.1 := (gf16Add_eq_zero_iff b.1 a.1).mp h1
    have h2 : gf16Add b.2 a.2 ≠ 0 := fun h0 =>
      hab (Prod.ext h1'.symm ((gf16Add_eq_zero_iff b.2 a.2).mp h0).symm)
    rw [h1, gf16Mul_zero] at h
    have hc1 : gf16Add c.1 a.1 = 0 :=
      (gf16Mul_eq_zero_iff _ _).mp h |>.resolve_right h2
    obtain ⟨inv, hinv⟩ := gf16_exists_inv _ h2
    refine ⟨gf16Mul (gf16Add c.2 a.2) inv, Prod.ext ?_ ?_⟩
    · dsimp only
      rw [h1, gf16Mul_zero, gf16Add_zero]
      exact (gf16Add_eq_zero_iff c.1 a.1).mp hc1
    · dsimp only
      rw [gf16Mul_assoc, gf16Mul_comm inv, hinv, gf16Mul_one,
        gf16Add_comm c.2 a.2, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]

private lemma ag16Det_of_param (a v : Fin 16 × Fin 16) (t₁ t₂ t₃ : Fin 16) :
    ag16Det (gf16Add a.1 (gf16Mul t₁ v.1), gf16Add a.2 (gf16Mul t₁ v.2))
            (gf16Add a.1 (gf16Mul t₂ v.1), gf16Add a.2 (gf16Mul t₂ v.2))
            (gf16Add a.1 (gf16Mul t₃ v.1), gf16Add a.2 (gf16Mul t₃ v.2)) := by
  unfold ag16Det
  have hsub : ∀ p q r : Fin 16,
      gf16Add (gf16Add p (gf16Mul q r)) (gf16Add p (gf16Mul t₁ r)) =
        gf16Mul (gf16Add q t₁) r := fun p q r => by
    rw [gf16Add_mul, gf16Add_assoc, gf16Add_comm (gf16Mul q r),
      ← gf16Add_assoc p, ← gf16Add_assoc p, gf16Add_self, gf16Add_comm 0, gf16Add_zero,
      gf16Add_comm]
  dsimp only
  rw [hsub a.1 t₂ v.1, hsub a.2 t₃ v.2, hsub a.2 t₂ v.2, hsub a.1 t₃ v.1]
  rw [gf16Mul_assoc, gf16Mul_assoc, gf16Mul_comm v.1]
  congr 1
  rw [gf16Mul_comm (gf16Add t₃ t₁) v.2, gf16Mul_assoc]

private instance instLinerAG16 : Liner (Fin 16 × Fin 16) where
  L := ag16L
  identity := fun h => (h.1 rfl).symm
  refl := fun x y =>
    ⟨⟨fun _ => rfl, by unfold ag16Det; rw [gf16Add_self, gf16Add_self, gf16Zero_mul, gf16Zero_mul]⟩,
     ⟨fun h => h.symm, by unfold ag16Det; exact gf16Mul_comm _ _⟩⟩
  exchange := by
    intro a b x y haxb hayb hxy
    have hab : a ≠ b := by
      rintro rfl
      exact hxy ((haxb.1 rfl).trans (hayb.1 rfl).symm)
    obtain ⟨tx, rfl⟩ := ag16_param hab haxb.2
    obtain ⟨ty, rfl⟩ := ag16_param hab hayb.2
    have ha0 : a = (gf16Add a.1 (gf16Mul 0 (gf16Add b.1 a.1)),
                    gf16Add a.2 (gf16Mul 0 (gf16Add b.2 a.2))) := by
      rw [gf16Zero_mul, gf16Zero_mul, gf16Add_zero, gf16Add_zero]
    have hb1 : b = (gf16Add a.1 (gf16Mul 1 (gf16Add b.1 a.1)),
                    gf16Add a.2 (gf16Mul 1 (gf16Add b.2 a.2))) := by
      rw [gf16Mul_comm 1, gf16Mul_one, gf16Mul_comm 1, gf16Mul_one,
        gf16Add_comm b.1 a.1, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero,
        gf16Add_comm b.2 a.2, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]
    refine ⟨⟨fun h => (hxy h).elim, ?_⟩, ⟨fun h => (hxy h).elim, ?_⟩⟩
    · have h := ag16Det_of_param a (gf16Add b.1 a.1, gf16Add b.2 a.2) tx 0 ty
      dsimp only at h
      rwa [← ha0] at h
    · have h := ag16Det_of_param a (gf16Add b.1 a.1, gf16Add b.2 a.2) tx 1 ty
      dsimp only at h
      rwa [← hb1] at h

/-! ### The Denniston maximal `(120, 8)`-arc -/

/-- Anisotropic quadratic form `q(x, y) = x² + t³ x y + y²` over `𝔽₁₆`. -/
private def gf16Quad (x y : Fin 16) : Fin 16 :=
  gf16Add (gf16Mul x x) (gf16Add (gf16Mul 8 (gf16Mul x y)) (gf16Mul y y))

private def inDenniston (p : Fin 16 × Fin 16) : Bool :=
  (gf16Quad p.1 p.2).val < 8

/-- The 120-point Denniston maximal arc as a subset of `AG(2, 16)`. -/
def dennistonSet : Set (Fin 16 × Fin 16) := {p | inDenniston p = true}

/-- **Example 5.6.16**: The 120-point Denniston maximal arc liner. -/
abbrev Denniston : Type := dennistonSet

private lemma gf16Quad_eq_zero_iff (x y : Fin 16) :
    gf16Quad x y = 0 ↔ x = 0 ∧ y = 0 := by revert x y; decide

private lemma gf16Quad_add (a v : Fin 16 × Fin 16) (t : Fin 16) :
    gf16Quad (gf16Add a.1 (gf16Mul t v.1)) (gf16Add a.2 (gf16Mul t v.2)) =
      gf16Add (gf16Quad a.1 a.2)
        (gf16Add (gf16Mul t (gf16Mul 8 (gf16Add (gf16Mul a.1 v.2) (gf16Mul a.2 v.1))))
                 (gf16Mul (gf16Mul t t) (gf16Quad v.1 v.2))) := by
  have hsq : ∀ u w : Fin 16, gf16Mul (gf16Add u w) (gf16Add u w) =
      gf16Add (gf16Mul u u) (gf16Mul w w) := by intro u w; revert u w; decide
  have hmul : ∀ u w : Fin 16, gf16Mul (gf16Mul u w) (gf16Mul u w) =
      gf16Mul (gf16Mul u u) (gf16Mul w w) := by intro u w; revert u w; decide
  have hcross : ∀ a₁ a₂ v₁ v₂ t : Fin 16,
      gf16Mul 8 (gf16Mul (gf16Add a₁ (gf16Mul t v₁)) (gf16Add a₂ (gf16Mul t v₂))) =
        gf16Add (gf16Mul 8 (gf16Mul a₁ a₂))
          (gf16Add (gf16Mul t (gf16Mul 8 (gf16Add (gf16Mul a₁ v₂) (gf16Mul a₂ v₁))))
                   (gf16Mul (gf16Mul t t) (gf16Mul 8 (gf16Mul v₁ v₂)))) := by
    intro a₁ a₂ v₁ v₂ t
    simp only [gf16Mul_add, gf16Add_mul]
    have h1 : gf16Mul (gf16Mul t v₁) a₂ = gf16Mul t (gf16Mul a₂ v₁) := by
      rw [gf16Mul_assoc, gf16Mul_comm v₁ a₂]
    have h2 : gf16Mul a₁ (gf16Mul t v₂) = gf16Mul t (gf16Mul a₁ v₂) := by
      rw [← gf16Mul_assoc, gf16Mul_comm a₁ t, gf16Mul_assoc]
    have h3 : gf16Mul (gf16Mul t v₁) (gf16Mul t v₂) =
        gf16Mul (gf16Mul t t) (gf16Mul v₁ v₂) := by
      rw [gf16Mul_assoc, ← gf16Mul_assoc v₁, gf16Mul_comm v₁ t, gf16Mul_assoc t, ← gf16Mul_assoc]
    rw [h1, h2, h3]
    have h8t : ∀ x : Fin 16, gf16Mul 8 (gf16Mul t x) = gf16Mul t (gf16Mul 8 x) := fun x => by
      rw [← gf16Mul_assoc, gf16Mul_comm 8 t, gf16Mul_assoc]
    have h8tt : ∀ x : Fin 16, gf16Mul 8 (gf16Mul (gf16Mul t t) x) =
        gf16Mul (gf16Mul t t) (gf16Mul 8 x) := fun x => by
      rw [← gf16Mul_assoc, gf16Mul_comm 8 (gf16Mul t t), gf16Mul_assoc]
    rw [h8t, h8t, h8tt, gf16Add_assoc, gf16Add_assoc, ← gf16Add_assoc (gf16Mul t _),
      gf16Add_comm (gf16Mul t (gf16Mul 8 (gf16Mul a₂ v₁))), gf16Add_assoc]
  unfold gf16Quad
  rw [hsq, hsq, hmul, hmul, hcross]
  simp only [gf16Mul_add, ← gf16Add_assoc]
  -- Rearrange terms using commutativity and associativity of `gf16Add`
  ac_rfl

private lemma count_on_secant (qa B qv : Fin 16)
    (hqa : qa.val < 8) (hqv : qv ≠ 0) (h1 : (gf16Add qa (gf16Add B qv)).val < 8)
    (h0 : B = 0 ∨ ∀ t : Fin 16,
      gf16Add qa (gf16Add (gf16Mul t B) (gf16Mul (gf16Mul t t) qv)) ≠ 0) :
    (Finset.univ.filter fun t : Fin 16 =>
      (gf16Add qa (gf16Add (gf16Mul t B) (gf16Mul (gf16Mul t t) qv))).val < 8).card = 8 := by
  revert qa B qv hqa hqv h1 h0; decide

private instance : DecidablePred (· ∈ dennistonSet) :=
  fun p => inferInstanceAs (Decidable (inDenniston p = true))

private lemma count_sq_mul (a : Fin 16) (ha : a ≠ 0) :
    (Finset.univ.filter fun x : Fin 16 =>
      x ≠ 0 ∧ (gf16Mul (gf16Mul x x) a).val < 8).card = 7 := by
  revert a ha; decide

private lemma gf16Quad_scale (x m : Fin 16) :
    gf16Quad x (gf16Mul m x) = gf16Mul (gf16Mul x x) (gf16Quad 1 m) := by
  unfold gf16Quad
  rw [gf16Mul_one, gf16Mul_comm 1 m, gf16Mul_one, gf16Mul_add, gf16Mul_add, gf16Mul_one]
  congr 1
  congr 1 <;> ac_rfl

private lemma mk_iUnion_of_disjoint {α ι : Type} {f : ι → Set α}
    (h : Pairwise fun i j => Disjoint (f i) (f j)) :
    #(⋃ i, f i : Set α) = Cardinal.sum fun i => #(f i) := by
  rw [← Cardinal.mk_sigma]
  refine Cardinal.mk_congr
    { toFun := fun ⟨x, hx⟩ =>
        ⟨(Set.mem_iUnion.mp hx).choose, ⟨x, (Set.mem_iUnion.mp hx).choose_spec⟩⟩
      invFun := fun ⟨i, ⟨x, hx⟩⟩ => ⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
        have hi : (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨i, hx⟩)).choose = i := by
          by_contra hne
          exact Set.disjoint_left.mp (h hne)
            (Set.mem_iUnion.mp (Set.mem_iUnion.mpr ⟨i, hx⟩)).choose_spec hx
        exact Sigma.ext hi ((Subtype.heq_iff_coe_eq fun _ => by dsimp only; rw [hi]).mpr rfl) }

/-- `Denniston` has 120 points. -/
theorem denniston_card : #(Set.univ : Set Denniston) = 120 := by
  let S0 : Set (Fin 16 × Fin 16) := {(0, 0)}
  let Sy : Set (Fin 16 × Fin 16) := {p | p.1 = 0 ∧ p.2 ≠ 0 ∧ inDenniston p = true}
  let Sm : Fin 16 → Set (Fin 16 × Fin 16) := fun m =>
    {p | p.1 ≠ 0 ∧ p.2 = gf16Mul m p.1 ∧ inDenniston p = true}
  have hpart : dennistonSet = S0 ∪ Sy ∪ ⋃ m : Fin 16, Sm m := by
    ext ⟨x, y⟩
    simp only [dennistonSet, S0, Sy, Sm, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_iUnion, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hx : x = 0
      · by_cases hy : y = 0
        · exact Or.inl (Or.inl ⟨hx, hy⟩)
        · exact Or.inl (Or.inr ⟨hx, hy, h⟩)
      · obtain ⟨inv, hinv⟩ := gf16_exists_inv x hx
        refine Or.inr ⟨gf16Mul y inv, hx, ?_, h⟩
        rw [gf16Mul_assoc, gf16Mul_comm inv x, hinv, gf16Mul_one]
    · rintro ((⟨rfl, rfl⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h⟩)
      · decide
      · exact h
      · exact h
  have hS0 : #S0 = 1 := Cardinal.mk_singleton _
  have hSy : #Sy = 7 := by
    let F : Finset (Fin 16) := Finset.univ.filter fun y =>
      y ≠ 0 ∧ (gf16Mul (gf16Mul y y) 1).val < 8
    have heq : Sy ≃ F :=
      { toFun := fun ⟨p, hp⟩ => ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, by
          have h := hp.2.2
          simp only [inDenniston, decide_eq_true_eq, hp.1, gf16Quad, gf16Zero_mul,
            gf16Mul_zero, gf16Add_comm (0 : Fin 16), gf16Add_zero] at h
          rwa [gf16Mul_one]⟩⟩
        invFun := fun ⟨y, hy⟩ => ⟨(0, y), rfl, (Finset.mem_filter.mp hy).2.1, by
          have h := (Finset.mem_filter.mp hy).2.2
          rw [gf16Mul_one] at h
          simp only [inDenniston, decide_eq_true_eq, gf16Quad, gf16Zero_mul,
            gf16Mul_zero, gf16Add_comm (0 : Fin 16), gf16Add_zero]
          exact h⟩
        left_inv := fun ⟨⟨x, y⟩, hp⟩ => Subtype.ext (Prod.ext hp.1.symm rfl)
        right_inv := fun ⟨y, _⟩ => rfl }
    rw [Cardinal.mk_congr heq, Cardinal.mk_coe_finset, count_sq_mul 1 (by decide)]
    norm_cast
  have hSm : ∀ m : Fin 16, #(Sm m) = 7 := fun m => by
    have hqm : gf16Quad 1 m ≠ 0 := fun h => by
      have := (gf16Quad_eq_zero_iff 1 m).mp h; exact (by decide : (1 : Fin 16) ≠ 0) this.1
    let F : Finset (Fin 16) := Finset.univ.filter fun x =>
      x ≠ 0 ∧ (gf16Mul (gf16Mul x x) (gf16Quad 1 m)).val < 8
    have heq : Sm m ≃ F :=
      { toFun := fun ⟨p, hp⟩ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1, by
          have h := hp.2.2
          simp only [inDenniston, decide_eq_true_eq, hp.2.1, gf16Quad_scale] at h
          exact h⟩⟩
        invFun := fun ⟨x, hx⟩ => ⟨(x, gf16Mul m x), (Finset.mem_filter.mp hx).2.1, rfl, by
          have h := (Finset.mem_filter.mp hx).2.2
          simp only [inDenniston, decide_eq_true_eq, gf16Quad_scale]
          exact h⟩
        left_inv := fun ⟨⟨x, y⟩, hp⟩ => Subtype.ext (Prod.ext rfl hp.2.1.symm)
        right_inv := fun ⟨x, _⟩ => rfl }
    rw [Cardinal.mk_congr heq, Cardinal.mk_coe_finset, count_sq_mul _ hqm]
    norm_cast
  have hdisj_m : Pairwise fun m₁ m₂ => Disjoint (Sm m₁) (Sm m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx, hy1, _⟩ ⟨_, hy2, _⟩
    have h : gf16Mul (gf16Add m₁ m₂) x = 0 := by
      rw [gf16Add_mul, gf16Add_eq_zero_iff, ← hy1, ← hy2]
    exact hne ((gf16Add_eq_zero_iff m₁ m₂).mp ((gf16Mul_eq_zero_iff _ _).mp h |>.resolve_right hx))
  have hdisj_0y : Disjoint S0 Sy := Set.disjoint_left.mpr fun p h0 hy => by
    rw [Set.mem_singleton_iff] at h0; subst h0; exact hy.2.1 rfl
  have hdisj_0ym : Disjoint (S0 ∪ Sy) (⋃ m : Fin 16, Sm m) := by
    rw [Set.disjoint_left]
    rintro p (h0 | hy) hm
    · rw [Set.mem_singleton_iff] at h0; subst h0
      obtain ⟨_, hx, _, _⟩ := Set.mem_iUnion.mp hm; exact hx rfl
    · obtain ⟨_, hx, _, _⟩ := Set.mem_iUnion.mp hm; exact hx hy.1
  rw [Cardinal.mk_univ]
  change #dennistonSet = 120
  rw [hpart, Cardinal.mk_union_of_disjoint hdisj_0ym, Cardinal.mk_union_of_disjoint hdisj_0y,
    hS0, hSy, mk_iUnion_of_disjoint hdisj_m]
  simp only [hSm, Cardinal.sum_const, Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_fin]
  norm_num

/-- Every line of `Denniston` has cardinality 8. -/
theorem denniston_isKBalancedWith_two : IsKBalancedWith Denniston 2 8 := by
  rw [isKBalancedWith_two_iff]
  intro L hL
  obtain ⟨a, b, hab, rfl⟩ := hL
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  let v : Fin 16 × Fin 16 := (gf16Add b.1.1 a.1.1, gf16Add b.1.2 a.1.2)
  let param : Fin 16 → Fin 16 × Fin 16 := fun t =>
    (gf16Add a.1.1 (gf16Mul t v.1), gf16Add a.1.2 (gf16Mul t v.2))
  let S : Finset (Fin 16) := Finset.univ.filter fun t => inDenniston (param t) = true
  have hv_ne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h
    push Not at h
    exact hab' (Prod.ext ((gf16Add_eq_zero_iff _ _).mp h.1).symm
                         ((gf16Add_eq_zero_iff _ _).mp h.2).symm)
  have hqv : gf16Quad v.1 v.2 ≠ 0 := fun h0 => by
    have ⟨h1, h2⟩ := (gf16Quad_eq_zero_iff v.1 v.2).mp h0
    rcases hv_ne with h | h <;> exact h (by assumption)
  have hS_card : S.card = 8 := by
    have hqa : (gf16Quad a.1.1 a.1.2).val < 8 := of_decide_eq_true a.2
    have hqb : (gf16Quad (param 1).1 (param 1).2).val < 8 := by
      have hp1 : param 1 = b.1 := Prod.ext
        (by dsimp [param, v]; rw [gf16Mul_comm 1, gf16Mul_one, gf16Add_comm b.1.1,
              ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero])
        (by dsimp [param, v]; rw [gf16Mul_comm 1, gf16Mul_one, gf16Add_comm b.1.2,
              ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero])
      rw [hp1]; exact of_decide_eq_true b.2
    rw [gf16Quad_add, gf16Mul_comm 1, gf16Mul_one, gf16Mul_one, gf16Mul_comm 1, gf16Mul_one] at hqb
    have hS_eq : S = Finset.univ.filter fun t : Fin 16 =>
        (gf16Add (gf16Quad a.1.1 a.1.2)
          (gf16Add (gf16Mul t (gf16Mul 8 (gf16Add (gf16Mul a.1.1 v.2) (gf16Mul a.1.2 v.1))))
                   (gf16Mul (gf16Mul t t) (gf16Quad v.1 v.2)))).val < 8 := by
      ext t
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, inDenniston, decide_eq_true_eq]
      rw [gf16Quad_add]
    rw [hS_eq]
    refine count_on_secant _ _ _ hqa hqv hqb ?_
    by_cases hzero : ∃ t : Fin 16, param t = (0, 0)
    · left
      obtain ⟨t, ht⟩ := hzero
      have h1 : a.1.1 = gf16Mul t v.1 :=
        (gf16Add_eq_zero_iff a.1.1 (gf16Mul t v.1)).mp (congrArg Prod.fst ht)
      have h2 : a.1.2 = gf16Mul t v.2 :=
        (gf16Add_eq_zero_iff a.1.2 (gf16Mul t v.2)).mp (congrArg Prod.snd ht)
      rw [h1, h2, gf16Mul_assoc, gf16Mul_assoc, gf16Mul_comm v.2 v.1, gf16Add_self, gf16Mul_zero]
    · right
      intro t ht
      rw [← gf16Quad_add] at ht
      have ⟨h1, h2⟩ := (gf16Quad_eq_zero_iff _ _).mp ht
      exact hzero ⟨t, Prod.ext h1 h2⟩
  have hparam_inj : Function.Injective param := by
    intro t₁ t₂ h
    have h1 : gf16Mul (gf16Add t₁ t₂) v.1 = 0 := by
      have := congrArg Prod.fst h
      dsimp [param] at this
      have := congrArg (gf16Add a.1.1) this
      rw [← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero,
          ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero] at this
      rw [gf16Add_mul, gf16Add_eq_zero_iff]; exact this
    have h2 : gf16Mul (gf16Add t₁ t₂) v.2 = 0 := by
      have := congrArg Prod.snd h
      dsimp [param] at this
      have := congrArg (gf16Add a.1.2) this
      rw [← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero,
          ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero] at this
      rw [gf16Add_mul, gf16Add_eq_zero_iff]; exact this
    rcases hv_ne with hv1 | hv2
    · exact (gf16Add_eq_zero_iff t₁ t₂).mp ((gf16Mul_eq_zero_iff _ _).mp h1 |>.resolve_right hv1)
    · exact (gf16Add_eq_zero_iff t₁ t₂).mp ((gf16Mul_eq_zero_iff _ _).mp h2 |>.resolve_right hv2)
  have heq : (line a b : Set Denniston) ≃ S :=
    { toFun := fun ⟨x, hx⟩ =>
              let h := ag16_param hab' hx.2
              ⟨Classical.choose h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [param, v]
                rw [← Classical.choose_spec h]
                exact x.2⟩⟩
      invFun := fun ⟨t, ht⟩ =>
        ⟨⟨param t, (Finset.mem_filter.mp ht).2⟩, by
          refine ⟨fun h => (hab' h).elim, ?_⟩
          have ha0 : a.1 = param 0 := by
            dsimp [param]; rw [gf16Zero_mul, gf16Zero_mul, gf16Add_zero, gf16Add_zero]
          have hb1 : b.1 = param 1 := Prod.ext
            (by dsimp [param, v]; rw [gf16Mul_comm 1, gf16Mul_one, gf16Add_comm b.1.1,
                  ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero])
            (by dsimp [param, v]; rw [gf16Mul_comm 1, gf16Mul_one, gf16Add_comm b.1.2,
                  ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero])
          rw [ha0, hb1]
          exact ag16Det_of_param a.1 v 0 t 1⟩
      left_inv := fun ⟨x, hx⟩ => by
        ext1; exact Subtype.ext (Classical.choose_spec (ag16_param hab' hx.2)).symm
      right_inv := fun ⟨t, ht⟩ => by
        ext1
        dsimp only
        apply hparam_inj
        symm
        dsimp only [param, v]
        generalize_proofs h
        exact Classical.choose_spec h }
  rw [Cardinal.mk_congr heq, Cardinal.mk_coe_finset, hS_card]
  norm_cast

/-- `Denniston` is a plane liner (`rank Set.univ = 3`). -/
theorem denniston_rank : rank (Set.univ : Set Denniston) = 3 := by
  have h2 := denniston_isKBalancedWith_two
  have hcard := denniston_card
  -- Every proper flat has size 0, 1, or 8; no proper plane can exist since `120` is too small
  -- for a rank-3 proper subflat of a rank-4 liner (`1 + 7*8 = 57`, and `1 + 7*15 = 106`...).
  -- Directly: `line (0,0) (1,0)` and `(0,1)` span `Set.univ`? Even simpler:
  -- Any flat `F` containing a line `L` and a point `c ∉ L` has `#F ≥ 1 + 8*7 = 57`,
  -- Wait: if `F ≠ Set.univ`, pick `d ∉ F`; then lines from `d` to `F` are disjoint outside `d`
  -- and each meets `F` in at most 1 point, so `1 + 7 * #F ≤ 120` → `#F ≤ 17`, contradiction!
  have hflat_eq_univ : ∀ F : Set Denniston, IsFlat F →
      ∀ L : Set Denniston, IsLine L → L ⊆ F → ∀ c ∈ F, c ∉ L → F = Set.univ := by
    intro F hF L hL hLF c hcF hcL
    -- `#F ≥ 1 + 8 * 7 = 57`? Actually each `x ∈ L` gives a line `line c x ⊆ F`,
    -- and these 8 lines meet only at `c`, so `#F ≥ 1 + 8 * 7 = 57`.
    have hF_ge : (57 : Cardinal.{0}) ≤ #F := by
      have hdisj : Set.PairwiseDisjoint L (fun x => line c x \ {c}) := by
        intro x hx y hy hxy
        rw [Function.onFun, Set.disjoint_left]
        rintro z ⟨hzx, hzc⟩ ⟨hzy, _⟩
        have hx_in : x ∈ line c z := mem_line_right_of_mem hzx (Ne.symm hzc)
        have hy_in : y ∈ line c z := mem_line_right_of_mem hzy (Ne.symm hzc)
        have hcz : line c z = L := (IsLine.line_eq ⟨c, z, Ne.symm hzc, rfl⟩
          hx_in hy_in hxy).symm.trans (hL.line_eq hx hy hxy)
        exact hcL (hcz ▸ pair_subset_line c z (Or.inl rfl))
      have hsub : (⋃ x ∈ L, (line c x \ {c})) ⊆ F :=
        Set.iUnion₂_subset fun x hx => Set.sdiff_subset.trans (hF c hcF x (hLF hx))
      have hU_card : #(⋃ x ∈ L, (line c x \ {c}) : Set Denniston) = 56 := by
        rw [Set.biUnion_eq_iUnion, mk_iUnion_of_disjoint (fun x y hxy =>
          hdisj x.2 y.2 (fun h => hxy (Subtype.ext h)))]
        have hterm : ∀ x : L, #(line c x.1 \ {c} : Set Denniston) = 7 := fun x => by
          have hcx : c ≠ x.1 := fun h => hcL (h ▸ x.2)
          have h := mk_sdiff_singleton_eq_sub_one (pair_subset_line c x.1 (Or.inl rfl))
          rw [h2.mk_line_pair hcx, show (8 : Cardinal) = ((8 : ℕ) : Cardinal) by norm_num,
            cardSubOne_nat] at h
          simpa using h
        simp only [hterm, Cardinal.sum_const, Cardinal.lift_id, h2.mk_line hL]
        norm_num
      have hc_not : c ∉ ⋃ x ∈ L, (line c x \ {c}) := by simp
      have hle : #(insert c (⋃ x ∈ L, (line c x \ {c})) : Set Denniston) ≤ #F :=
        Cardinal.mk_le_mk_of_subset (Set.insert_subset hcF hsub)
      rw [Cardinal.mk_insert hc_not, hU_card] at hle
      simpa [show (56 : Cardinal.{0}) + 1 = 57 by norm_num] using hle
    by_contra hne
    obtain ⟨d, _, hdF⟩ := Set.exists_of_ssubset (lt_of_le_of_ne (Set.subset_univ F) hne)
    have hdisj : Set.PairwiseDisjoint F (fun x => line d x \ {d}) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      rintro z ⟨hzx, hzd⟩ ⟨hzy, _⟩
      have hx_in : x ∈ line d z := mem_line_right_of_mem hzx (Ne.symm hzd)
      have hy_in : y ∈ line d z := mem_line_right_of_mem hzy (Ne.symm hzd)
      have hdz : line d z = line x y := (line_eq_of_mem hx_in hy_in hxy).symm
      exact hdF (hF x hx y hy (hdz ▸ pair_subset_line d z (Or.inl rfl)))
    have hU_le : #(⋃ x ∈ F, (line d x \ {d}) : Set Denniston) ≤ 120 := by
      rw [← hcard]
      exact Cardinal.mk_le_mk_of_subset (Set.subset_univ _)
    rw [Set.biUnion_eq_iUnion, mk_iUnion_of_disjoint (fun x y hxy =>
      hdisj x.2 y.2 (fun h => hxy (Subtype.ext h)))] at hU_le
    have hterm : ∀ x : F, #(line d x.1 \ {d} : Set Denniston) = 7 := fun x => by
      have hdx : d ≠ x.1 := fun h => hdF (h ▸ x.2)
      have h := mk_sdiff_singleton_eq_sub_one (pair_subset_line d x.1 (Or.inl rfl))
      rw [h2.mk_line_pair hdx, show (8 : Cardinal) = ((8 : ℕ) : Cardinal) by norm_num,
        cardSubOne_nat] at h
      simpa using h
    simp only [hterm, Cardinal.sum_const, Cardinal.lift_id] at hU_le
    have hmul : (57 : Cardinal.{0}) * 7 ≤ 120 := le_trans (by gcongr) hU_le
    norm_num at hmul
  have ho : inDenniston (0, 0) = true := by decide
  have hx : inDenniston (1, 0) = true := by decide
  have hy : inDenniston (0, 1) = true := by decide
  let o : Denniston := ⟨(0, 0), ho⟩
  let x : Denniston := ⟨(1, 0), hx⟩
  let y : Denniston := ⟨(0, 1), hy⟩
  have hox : o ≠ x := by
    intro h
    injection h with h
    revert h
    decide
  have hy_ox : y ∉ line o x := by
    intro h
    have h' := h.2
    dsimp only [o, x, y, ag16Det] at h'
    revert h'
    decide
  have hP := isPlane_flatHull_insert (S := line o x) ⟨o, x, hox, rfl⟩ hy_ox
  have hEq : flatHull (insert y (line o x)) = Set.univ :=
    hflat_eq_univ _ (isFlat_flatHull _) (line o x) ⟨o, x, hox, rfl⟩
      ((Set.subset_insert _ _).trans (subset_flatHull _))
      y (subset_flatHull _ (Or.inl rfl)) hy_ox
  rw [← hEq]
  exact hP.2

/-- `Denniston` is balanced. -/
theorem denniston_isBalanced : IsBalanced Denniston := by
  intro κ
  by_cases h0 : κ = 0
  · subst h0; exact ⟨0, fun A _ hrk => by
      have : A = ∅ := by
        by_contra hne
        exact rank_ne_zero_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) hrk
      simp [this]⟩
  · by_cases h1 : κ = 1
    · subst h1; exact ⟨1, isKBalancedWith_one⟩
    · by_cases h2 : κ = 2
      · subst h2; exact ⟨8, denniston_isKBalancedWith_two⟩
      · by_cases h3 : κ = 3
        · subst h3
          refine ⟨120, fun A hA hrk => ?_⟩
          obtain ⟨L, hL, hLA, c, hcA, hcL⟩ := exists_line_and_point_not_mem_of_isPlane ⟨hA, hrk⟩
          -- Any plane in `Denniston` is `Set.univ`
          have hcard := denniston_card
          have h2' := denniston_isKBalancedWith_two
          have hF_ge : (57 : Cardinal.{0}) ≤ #A := by
            have hdisj : Set.PairwiseDisjoint L (fun x => line c x \ {c}) := by
              intro x hx y hy hxy
              rw [Function.onFun, Set.disjoint_left]
              rintro z ⟨hzx, hzc⟩ ⟨hzy, _⟩
              have hcz : line c z = L :=
                (IsLine.line_eq ⟨c, z, Ne.symm hzc, rfl⟩
                  (mem_line_right_of_mem hzx (Ne.symm hzc))
                  (mem_line_right_of_mem hzy (Ne.symm hzc)) hxy).symm.trans
                (hL.line_eq hx hy hxy)
              exact hcL (hcz ▸ pair_subset_line c z (Or.inl rfl))
            have hsub : (⋃ x ∈ L, (line c x \ {c})) ⊆ A :=
              Set.iUnion₂_subset fun x hx => Set.sdiff_subset.trans (hA c hcA x (hLA hx))
            have hU_card : #(⋃ x ∈ L, (line c x \ {c}) : Set Denniston) = 56 := by
              rw [Set.biUnion_eq_iUnion, mk_iUnion_of_disjoint (fun x y hxy =>
                hdisj x.2 y.2 (fun h => hxy (Subtype.ext h)))]
              have hterm : ∀ x : L, #(line c x.1 \ {c} : Set Denniston) = 7 := fun x => by
                have hcx : c ≠ x.1 := fun h => hcL (h ▸ x.2)
                have h := mk_sdiff_singleton_eq_sub_one (pair_subset_line c x.1 (Or.inl rfl))
                rw [h2'.mk_line_pair hcx] at h
                rw [show (8 : Cardinal.{0}) = ((8 : ℕ) : Cardinal.{0}) by norm_num,
                  cardSubOne_nat] at h
                simpa using h
              simp only [hterm, Cardinal.sum_const, Cardinal.lift_id, h2'.mk_line hL]
              norm_num
            have hc_not : c ∉ ⋃ x ∈ L, (line c x \ {c}) := by simp
            have hle : #(insert c (⋃ x ∈ L, (line c x \ {c})) : Set Denniston) ≤ #A :=
              Cardinal.mk_le_mk_of_subset (Set.insert_subset hcA hsub)
            rw [Cardinal.mk_insert hc_not, hU_card] at hle
            simpa [show (56 : Cardinal.{0}) + 1 = 57 by norm_num] using hle
          have hA_eq : A = Set.univ := by
            by_contra hne
            obtain ⟨d, _, hdA⟩ := Set.exists_of_ssubset (lt_of_le_of_ne (Set.subset_univ A) hne)
            have hdisj : Set.PairwiseDisjoint A (fun x => line d x \ {d}) := by
              intro x hx y hy hxy
              rw [Function.onFun, Set.disjoint_left]
              rintro z ⟨hzx, hzd⟩ ⟨hzy, _⟩
              have hdz : line d z = line x y :=
                (line_eq_of_mem (mem_line_right_of_mem hzx (Ne.symm hzd))
                  (mem_line_right_of_mem hzy (Ne.symm hzd)) hxy).symm
              exact hdA (hA x hx y hy (hdz ▸ pair_subset_line d z (Or.inl rfl)))
            have hU_le : #(⋃ x ∈ A, (line d x \ {d}) : Set Denniston) ≤ 120 := by
              rw [← hcard]; exact Cardinal.mk_le_mk_of_subset (Set.subset_univ _)
            rw [Set.biUnion_eq_iUnion, mk_iUnion_of_disjoint (fun x y hxy =>
              hdisj x.2 y.2 (fun h => hxy (Subtype.ext h)))] at hU_le
            have hterm : ∀ x : A, #(line d x.1 \ {d} : Set Denniston) = 7 := fun x => by
              have hdx : d ≠ x.1 := fun h => hdA (h ▸ x.2)
              have h := mk_sdiff_singleton_eq_sub_one (pair_subset_line d x.1 (Or.inl rfl))
              rw [h2'.mk_line_pair hdx] at h
              rw [show (8 : Cardinal.{0}) = ((8 : ℕ) : Cardinal.{0}) by norm_num,
                cardSubOne_nat] at h
              simpa using h
            simp only [hterm, Cardinal.sum_const, Cardinal.lift_id] at hU_le
            have hmul : (57 : Cardinal.{0}) * 7 ≤ 120 := le_trans (by gcongr) hU_le
            norm_num at hmul
          rw [hA_eq, hcard]
        · refine ⟨0, fun A _ hrk => ?_⟩
          exfalso
          have hle : rank A ≤ 3 := (rank_mono (Set.subset_univ A)).trans_eq denniston_rank
          have hfin : rank A < ℵ₀ := lt_of_le_of_lt hle (Cardinal.lt_aleph0.mpr ⟨3, by norm_cast⟩)
          obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
          have hn3 : n ≤ 3 := by rw [hn] at hle; exact_mod_cast hle
          rw [← hrk, hn] at h0 h1 h2 h3
          interval_cases n
          · exact h0 (by norm_cast)
          · exact h1 (by norm_cast)
          · exact h2 (by norm_cast)
          · exact h3 (by norm_cast)

private lemma exists_nonProaffine_witness :
    ∃ t s₁ s₂ : Fin 16,
      inDenniston (gf16Add 1 t, t) = true ∧ t ≠ 0 ∧
      inDenniston (0, s₁) = true ∧ inDenniston (0, s₂) = true ∧ s₁ ≠ s₂ ∧
      (∀ r : Fin 16, inDenniston (r, 0) = true →
        ¬ ag16Det (0, s₁) (r, 0) (gf16Add 1 t, t)) ∧
      (∀ r : Fin 16, inDenniston (r, 0) = true →
        ¬ ag16Det (0, s₂) (r, 0) (gf16Add 1 t, t)) := by
  dsimp only [ag16Det]
  decide

/-- `Denniston` is not proaffine. -/
theorem denniston_not_isProaffine : ¬ IsProaffine Denniston := by
  intro hPro
  have ho : inDenniston (0, 0) = true := by decide
  have hx : inDenniston (1, 0) = true := by decide
  have hy : inDenniston (0, 1) = true := by decide
  let o : Denniston := ⟨(0, 0), ho⟩
  let x : Denniston := ⟨(1, 0), hx⟩
  let y : Denniston := ⟨(0, 1), hy⟩
  obtain ⟨t, s₁, s₂, hp, ht0, hs₁, hs₂, hsne, hdisj₁, hdisj₂⟩ := exists_nonProaffine_witness
  let p : Denniston := ⟨(gf16Add 1 t, t), hp⟩
  let u₁ : Denniston := ⟨(0, s₁), hs₁⟩
  let u₂ : Denniston := ⟨(0, s₂), hs₂⟩
  have hpxy : p ∈ line x y := by
    refine ⟨fun h => by exfalso; dsimp [x, y] at h; revert h; decide, ?_⟩
    unfold ag16Det; dsimp [x, y, p]
    rw [gf16Add_zero, gf16Add_zero, gf16Add_comm (1 : Fin 16) t, gf16Add_assoc,
      gf16Add_self, gf16Add_zero, gf16Add_comm 0 1, gf16Add_zero]
  have hpox : p ∉ line o x := by
    intro h
    have hd := h.2
    unfold ag16Det at hd; dsimp [o, x, p] at hd
    simp only [gf16Add_zero, gf16Mul_zero, gf16Mul_one] at hd
    exact ht0 hd.symm
  have hu₁ : u₁ ∈ line o y := by
    refine ⟨fun h => by exfalso; dsimp [o, y] at h; revert h; decide, ?_⟩
    unfold ag16Det; dsimp [o, y, u₁]
    rw [gf16Add_self, gf16Zero_mul, gf16Mul_zero]
  have hu₂ : u₂ ∈ line o y := by
    refine ⟨fun h => by exfalso; dsimp [o, y] at h; revert h; decide, ?_⟩
    unfold ag16Det; dsimp [o, y, u₂]
    rw [gf16Add_self, gf16Zero_mul, gf16Mul_zero]
  obtain ⟨u, _, hu_all⟩ := hPro o x y p ⟨hpxy, hpox⟩
  have hchoose : (u₁ ≠ u ∧ ∀ r : Fin 16, inDenniston (r, 0) = true →
      ¬ ag16Det (0, s₁) (r, 0) (gf16Add 1 t, t)) ∨
    (u₂ ≠ u ∧ ∀ r : Fin 16, inDenniston (r, 0) = true →
      ¬ ag16Det (0, s₂) (r, 0) (gf16Add 1 t, t)) := by
    by_cases h : u₁ = u
    · right; exact ⟨fun h2 =>
      hsne (by rw [← h2] at h; exact congrArg (Prod.snd ∘ Subtype.val) h), hdisj₂⟩
    · left; exact ⟨h, hdisj₁⟩
  rcases hchoose with ⟨hne, hdisj⟩ | ⟨hne, hdisj⟩
  · obtain ⟨w, hw1, hwox⟩ := hu_all u₁ ⟨hu₁, hne⟩
    have hw2 : w.1.2 = 0 := by
      have hd := hwox.2; unfold ag16Det at hd; dsimp [o, x] at hd
      simp only [gf16Add_zero, gf16Mul_zero, gf16Mul_one] at hd
      exact hd.symm
    have hw_eq : w.1 = (w.1.1, 0) := Prod.ext rfl hw2
    exact hdisj w.1.1 (hw_eq ▸ w.2) (hw_eq ▸ hw1.2)
  · obtain ⟨w, hw1, hwox⟩ := hu_all u₂ ⟨hu₂, hne⟩
    have hw2 : w.1.2 = 0 := by
      have hd := hwox.2; unfold ag16Det at hd; dsimp [o, x] at hd
      simp only [gf16Add_zero, gf16Mul_zero, gf16Mul_one] at hd
      exact hd.symm
    have hw_eq : w.1 = (w.1.1, 0) := Prod.ext rfl hw2
    exact hdisj w.1.1 (hw_eq ▸ w.2) (hw_eq ▸ hw1.2)

private def f2Dot (k s : Fin 16) : Bool :=
  let x := k.val &&& s.val
  let x := x ^^^ (x >>> 2)
  let x := x ^^^ (x >>> 1)
  (x &&& 1) == 0

private lemma gf16Add_lt_eight_iff (a z : Fin 16) (ha : a.val < 8) :
    (gf16Add a z).val < 8 ↔ z.val < 8 := by
  revert a z ha; decide

private lemma exists_f2Dot_of_quad (B qv : Fin 16) :
    ∃ k : Fin 16, ∀ s : Fin 16,
      decide ((gf16Add (gf16Mul s B) (gf16Mul (gf16Mul s s) qv)).val < 8) = f2Dot k s := by
  revert B qv; decide

private lemma f2Dot_secant_exists (k₁ k₂ : Fin 16) :
    ∃ s t : Fin 16, s ≠ 0 ∧ t ≠ 0 ∧ gf16Mul s t = gf16Add s t ∧
      f2Dot k₁ s = true ∧ f2Dot k₂ t = true := by
  revert k₁ k₂; decide

private lemma gf16_sub_cancel (a b : Fin 16) : gf16Add a (gf16Add b a) = b := by
  rw [gf16Add_comm b a, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]

private lemma ag16Det_secant (o u w : Fin 16 × Fin 16) (s t : Fin 16)
    (hst : gf16Mul s t = gf16Add s t) :
    ag16Det (gf16Add o.1 (gf16Mul s u.1), gf16Add o.2 (gf16Mul s u.2))
            (gf16Add o.1 (gf16Add u.1 w.1), gf16Add o.2 (gf16Add u.2 w.2))
            (gf16Add o.1 (gf16Mul t w.1), gf16Add o.2 (gf16Mul t w.2)) := by
  have hst' : gf16Mul (gf16Add 1 s) t = s := by
    rw [gf16Add_mul, gf16Mul_comm 1, gf16Mul_one, hst, gf16Add_comm s t,
      ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]
  have h1 : ∀ a b c : Fin 16,
      gf16Add (gf16Add a (gf16Add b c)) (gf16Add a (gf16Mul s b)) =
        gf16Add (gf16Mul (gf16Add 1 s) b) c := fun a b c => by
    rw [gf16Add_mul, gf16Mul_comm 1, gf16Mul_one]
    have h0 : gf16Add a a = 0 := gf16Add_self a
    calc gf16Add (gf16Add a (gf16Add b c)) (gf16Add a (gf16Mul s b))
        = gf16Add (gf16Add a a) (gf16Add (gf16Add b (gf16Mul s b)) c) := by ac_rfl
      _ = gf16Add (gf16Add b (gf16Mul s b)) c := by rw [h0, gf16Add_comm 0, gf16Add_zero]
  have h2 : ∀ a b c : Fin 16,
      gf16Add (gf16Add a (gf16Mul t c)) (gf16Add a (gf16Mul s b)) =
        gf16Add (gf16Mul s b) (gf16Mul t c) := fun a b c => by
    have h0 : gf16Add a a = 0 := gf16Add_self a
    calc gf16Add (gf16Add a (gf16Mul t c)) (gf16Add a (gf16Mul s b))
        = gf16Add (gf16Add a a) (gf16Add (gf16Mul s b) (gf16Mul t c)) := by ac_rfl
      _ = gf16Add (gf16Mul s b) (gf16Mul t c) := by rw [h0, gf16Add_comm 0, gf16Add_zero]
  unfold ag16Det; dsimp only
  rw [h1 o.1 u.1 w.1, h2 o.2 u.2 w.2, h1 o.2 u.2 w.2, h2 o.1 u.1 w.1]
  have hdist : ∀ a b c d : Fin 16,
      gf16Mul (gf16Add a b) (gf16Add c d) =
        gf16Add (gf16Add (gf16Mul a c) (gf16Mul b c))
                (gf16Add (gf16Mul a d) (gf16Mul b d)) := fun a b c d => by
    rw [gf16Mul_add, gf16Add_mul, gf16Add_mul]
  rw [hdist, hdist]
  have hmul_st : ∀ x y : Fin 16,
      gf16Mul (gf16Mul (gf16Add 1 s) x) (gf16Mul t y) = gf16Mul s (gf16Mul x y) := fun x y => by
    calc gf16Mul (gf16Mul (gf16Add 1 s) x) (gf16Mul t y)
        = gf16Mul (gf16Mul (gf16Add 1 s) t) (gf16Mul x y) := by ac_rfl
      _ = gf16Mul s (gf16Mul x y) := by rw [hst']
  rw [hmul_st u.1 w.2, hmul_st u.2 w.1]
  have heq1 : gf16Mul (gf16Mul (gf16Add 1 s) u.1) (gf16Mul s u.2) =
      gf16Mul (gf16Mul (gf16Add 1 s) u.2) (gf16Mul s u.1) := by ac_rfl
  have heq2 : gf16Mul w.1 (gf16Mul t w.2) = gf16Mul w.2 (gf16Mul t w.1) := by ac_rfl
  have heq3 : gf16Mul w.1 (gf16Mul s u.2) = gf16Mul s (gf16Mul u.2 w.1) := by ac_rfl
  have heq4 : gf16Mul w.2 (gf16Mul s u.1) = gf16Mul s (gf16Mul u.1 w.2) := by ac_rfl
  rw [heq1, heq2, heq3, heq4]
  ac_rfl

/-- `Denniston` is regular. -/
theorem denniston_isRegular : IsRegular Denniston := by
  intro A hA o hoA b hbA
  apply le_antisymm
  · by_cases hA1 : A = {o}
    · subst hA1
      refine (flatHull_minimal (isFlat_line o b) ?_).trans fun z hz =>
        mem_lineUnion.mpr ⟨o, rfl, b, pair_subset_line o b (Or.inr rfl), hz⟩
      rintro z (rfl | rfl)
      · exact pair_subset_line o z (Or.inr rfl)
      · exact pair_subset_line z b (Or.inl rfl)
    · have ha_ex : ∃ a ∈ A, a ≠ o := by
        by_contra h
        push Not at h
        exact hA1 (Set.Subset.antisymm (fun z hz => h z hz) (Set.singleton_subset_iff.mpr hoA))
      obtain ⟨a, haA, hao⟩ := ha_ex
      have hA_line : A = line o a := by
        apply Set.Subset.antisymm _ (hA o hoA a haA)
        by_contra hnot
        rw [Set.not_subset] at hnot
        obtain ⟨c, hcA, hc_not⟩ := hnot
        have hP : IsPlane (flatHull (insert c (line o a))) :=
          isPlane_flatHull_insert ⟨o, a, hao.symm, rfl⟩ hc_not
        obtain ⟨ν, h3⟩ := denniston_isBalanced 3
        have hP_card : #(flatHull (insert c (line o a))) = #(Set.univ : Set Denniston) :=
          (h3 _ hP.1 hP.2).trans (h3 Set.univ isFlat_univ denniston_rank).symm
        have hP_eq : flatHull (insert c (line o a)) = Set.univ := by
          have hfin : (Set.univ : Set Denniston).Finite := Set.toFinite _
          exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
            have h1 := Set.ncard_eq_toFinset_card (flatHull (insert c (line o a))) (Set.toFinite _)
            have h2 := Set.ncard_eq_toFinset_card (Set.univ : Set Denniston) hfin
            rw [h1, h2]
            rcases Cardinal.eq.mp hP_card with ⟨e⟩
            let e' : (Set.toFinite _).toFinset ≃ hfin.toFinset :=
              (Equiv.subtypeEquivRight fun _ => (Set.toFinite _).mem_toFinset).trans
                (e.trans (Equiv.subtypeEquivRight fun _ => hfin.mem_toFinset.symm))
            simpa using (Fintype.card_congr e').ge) hfin
        have hsub : flatHull (insert c (line o a)) ⊆ A :=
          flatHull_minimal hA (Set.insert_subset hcA (hA o hoA a haA))
        exact hbA (hsub (hP_eq ▸ Set.mem_univ b))
      subst hA_line
      intro x _
      by_cases hxA : x ∈ line o a
      · exact mem_lineUnion.mpr ⟨x, hxA, o, pair_subset_line o b (Or.inl rfl),
          pair_subset_line x o (Or.inl rfl)⟩
      by_cases hxB : x ∈ line o b
      · exact mem_lineUnion.mpr ⟨o, pair_subset_line o a (Or.inl rfl), x, hxB,
          pair_subset_line o x (Or.inr rfl)⟩
      have hoa' : o.1 ≠ a.1 := fun h => hao (Subtype.ext h.symm)
      have hob' : o.1 ≠ b.1 := fun h => hbA (Subtype.ext h.symm ▸ pair_subset_line o a (Or.inl rfl))
      let v₁ : Fin 16 × Fin 16 := (gf16Add a.1.1 o.1.1, gf16Add a.1.2 o.1.2)
      let v₂ : Fin 16 × Fin 16 := (gf16Add b.1.1 o.1.1, gf16Add b.1.2 o.1.2)
      let dx : Fin 16 × Fin 16 := (gf16Add x.1.1 o.1.1, gf16Add x.1.2 o.1.2)
      have hdet_ne : gf16Add (gf16Mul v₁.1 v₂.2) (gf16Mul v₁.2 v₂.1) ≠ 0 := by
        intro h0
        apply hbA
        refine ⟨fun h => (hoa' h).elim, ?_⟩
        unfold ag16Det
        simpa [v₁, v₂, gf16Mul_comm] using ((gf16Add_eq_zero_iff _ _).mp h0).symm
      obtain ⟨dinv, hdinv⟩ := gf16_exists_inv _ hdet_ne
      let α : Fin 16 := gf16Mul dinv (gf16Add (gf16Mul dx.1 v₂.2) (gf16Mul dx.2 v₂.1))
      let β : Fin 16 := gf16Mul dinv (gf16Add (gf16Mul v₁.1 dx.2) (gf16Mul v₁.2 dx.1))
      have hdx1 : gf16Add (gf16Mul α v₁.1) (gf16Mul β v₂.1) = dx.1 := by
        dsimp only [α, β]
        rw [gf16Mul_assoc, gf16Mul_assoc, ← gf16Mul_add]
        simp only [gf16Add_mul]
        have hc : gf16Mul (gf16Mul dx.2 v₂.1) v₁.1 = gf16Mul (gf16Mul v₁.1 dx.2) v₂.1 := by ac_rfl
        have hsum : gf16Add (gf16Add (gf16Mul (gf16Mul dx.1 v₂.2) v₁.1)
              (gf16Mul (gf16Mul dx.2 v₂.1) v₁.1))
            (gf16Add (gf16Mul (gf16Mul v₁.1 dx.2) v₂.1) (gf16Mul (gf16Mul v₁.2 dx.1) v₂.1)) =
            gf16Mul dx.1 (gf16Add (gf16Mul v₁.1 v₂.2) (gf16Mul v₁.2 v₂.1)) := by
          rw [hc]
          have h0 := gf16Add_self (gf16Mul (gf16Mul v₁.1 dx.2) v₂.1)
          calc gf16Add (gf16Add (gf16Mul (gf16Mul dx.1 v₂.2) v₁.1)
                  (gf16Mul (gf16Mul v₁.1 dx.2) v₂.1))
                (gf16Add (gf16Mul (gf16Mul v₁.1 dx.2) v₂.1) (gf16Mul (gf16Mul v₁.2 dx.1) v₂.1))
              = gf16Add (gf16Add (gf16Mul (gf16Mul v₁.1 dx.2) v₂.1)
                  (gf16Mul (gf16Mul v₁.1 dx.2) v₂.1))
                (gf16Add (gf16Mul dx.1 (gf16Mul v₁.1 v₂.2))
                  (gf16Mul dx.1 (gf16Mul v₁.2 v₂.1))) := by ac_rfl
            _ = gf16Mul dx.1 (gf16Add (gf16Mul v₁.1 v₂.2) (gf16Mul v₁.2 v₂.1)) := by
                rw [h0, gf16Add_comm 0, gf16Add_zero, ← gf16Mul_add]
        rw [hsum, gf16Mul_comm dx.1, ← gf16Mul_assoc, gf16Mul_comm dinv, hdinv,
          gf16Mul_comm 1, gf16Mul_one]
      have hdx2 : gf16Add (gf16Mul α v₁.2) (gf16Mul β v₂.2) = dx.2 := by
        dsimp only [α, β]
        rw [gf16Mul_assoc, gf16Mul_assoc, ← gf16Mul_add]
        simp only [gf16Add_mul]
        have hc : gf16Mul (gf16Mul dx.1 v₂.2) v₁.2 = gf16Mul (gf16Mul v₁.2 dx.1) v₂.2 := by ac_rfl
        have hsum : gf16Add (gf16Add (gf16Mul (gf16Mul dx.1 v₂.2) v₁.2)
              (gf16Mul (gf16Mul dx.2 v₂.1) v₁.2))
            (gf16Add (gf16Mul (gf16Mul v₁.1 dx.2) v₂.2) (gf16Mul (gf16Mul v₁.2 dx.1) v₂.2)) =
            gf16Mul dx.2 (gf16Add (gf16Mul v₁.1 v₂.2) (gf16Mul v₁.2 v₂.1)) := by
          rw [hc]
          have h0 := gf16Add_self (gf16Mul (gf16Mul v₁.2 dx.1) v₂.2)
          calc gf16Add (gf16Add (gf16Mul (gf16Mul v₁.2 dx.1) v₂.2)
                  (gf16Mul (gf16Mul dx.2 v₂.1) v₁.2))
                (gf16Add (gf16Mul (gf16Mul v₁.1 dx.2) v₂.2) (gf16Mul (gf16Mul v₁.2 dx.1) v₂.2))
              = gf16Add (gf16Add (gf16Mul (gf16Mul v₁.2 dx.1) v₂.2)
                  (gf16Mul (gf16Mul v₁.2 dx.1) v₂.2))
                (gf16Add (gf16Mul dx.2 (gf16Mul v₁.1 v₂.2))
                  (gf16Mul dx.2 (gf16Mul v₁.2 v₂.1))) := by ac_rfl
              _ = gf16Mul dx.2 (gf16Add (gf16Mul v₁.1 v₂.2) (gf16Mul v₁.2 v₂.1)) := by
                rw [h0, gf16Add_comm 0, gf16Add_zero, ← gf16Mul_add]
        rw [hsum, gf16Mul_comm dx.2, ← gf16Mul_assoc, gf16Mul_comm dinv, hdinv,
          gf16Mul_comm 1, gf16Mul_one]
      have hα : α ≠ 0 := by
        intro h0; apply hxB; refine ⟨fun h => (hob' h).elim, ?_⟩
        rw [h0, gf16Zero_mul, gf16Add_comm 0, gf16Add_zero] at hdx1 hdx2
        unfold ag16Det; change gf16Mul dx.1 v₂.2 = gf16Mul dx.2 v₂.1
        rw [← hdx1, ← hdx2]; ac_rfl
      have hβ : β ≠ 0 := by
        intro h0; apply hxA; refine ⟨fun h => (hoa' h).elim, ?_⟩
        rw [h0, gf16Zero_mul, gf16Add_zero] at hdx1 hdx2
        unfold ag16Det; change gf16Mul dx.1 v₁.2 = gf16Mul dx.2 v₁.1
        rw [← hdx1, ← hdx2]; ac_rfl
      let u : Fin 16 × Fin 16 := (gf16Mul α v₁.1, gf16Mul α v₁.2)
      let w : Fin 16 × Fin 16 := (gf16Mul β v₂.1, gf16Mul β v₂.2)
      have hx_eq : x.1 = (gf16Add o.1.1 (gf16Add u.1 w.1), gf16Add o.1.2 (gf16Add u.2 w.2)) := by
        refine Prod.ext ?_ ?_
        · dsimp only [u, w]; rw [hdx1]; exact (gf16_sub_cancel o.1.1 x.1.1).symm
        · dsimp only [u, w]; rw [hdx2]; exact (gf16_sub_cancel o.1.2 x.1.2).symm
      obtain ⟨k₁, hk₁⟩ := exists_f2Dot_of_quad
        (gf16Mul 8 (gf16Add (gf16Mul o.1.1 u.2) (gf16Mul o.1.2 u.1))) (gf16Quad u.1 u.2)
      obtain ⟨k₂, hk₂⟩ := exists_f2Dot_of_quad
        (gf16Mul 8 (gf16Add (gf16Mul o.1.1 w.2) (gf16Mul o.1.2 w.1))) (gf16Quad w.1 w.2)
      obtain ⟨s, t, hs0, ht0, hst, hfs, hft⟩ := f2Dot_secant_exists k₁ k₂
      have ho_lt : (gf16Quad o.1.1 o.1.2).val < 8 := of_decide_eq_true o.2
      have hp_in : inDenniston (gf16Add o.1.1 (gf16Mul s u.1), gf16Add o.1.2 (gf16Mul s u.2)) =
          true := by
        simp only [inDenniston, decide_eq_true_eq]
        rw [gf16Quad_add, gf16Add_lt_eight_iff _ _ ho_lt]
        exact of_decide_eq_true ((hk₁ s).trans hfs)
      have hq_in : inDenniston (gf16Add o.1.1 (gf16Mul t w.1), gf16Add o.1.2 (gf16Mul t w.2)) =
          true := by
        simp only [inDenniston, decide_eq_true_eq]
        rw [gf16Quad_add, gf16Add_lt_eight_iff _ _ ho_lt]
        exact of_decide_eq_true ((hk₂ t).trans hft)
      let p : Denniston := ⟨(gf16Add o.1.1 (gf16Mul s u.1), gf16Add o.1.2 (gf16Mul s u.2)), hp_in⟩
      let q : Denniston := ⟨(gf16Add o.1.1 (gf16Mul t w.1), gf16Add o.1.2 (gf16Mul t w.2)), hq_in⟩
      have hcancel : ∀ c d : Fin 16, gf16Add (gf16Add c d) c = d := fun c d => by
        rw [gf16Add_comm _ c, ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero]
      have hp_mem : p ∈ line o a := by
        refine ⟨fun h => (hoa' h).elim, ?_⟩
        unfold ag16Det; dsimp only [p, u, v₁]
        rw [hcancel, hcancel]; ac_rfl
      have hq_mem : q ∈ line o b := by
        refine ⟨fun h => (hob' h).elim, ?_⟩
        unfold ag16Det; dsimp only [q, w, v₂]
        rw [hcancel, hcancel]; ac_rfl
      have hpq_ne : p.1 ≠ q.1 := by
        intro heq
        have h1 : gf16Mul (gf16Mul s α) v₁.1 = gf16Mul (gf16Mul t β) v₂.1 := by
          have := congrArg (gf16Add o.1.1 ∘ Prod.fst) heq
          dsimp only [p, q, u, w, Function.comp] at this
          rw [← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero,
            ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero] at this
          rwa [gf16Mul_assoc s, gf16Mul_assoc t]
        have h2 : gf16Mul (gf16Mul s α) v₁.2 = gf16Mul (gf16Mul t β) v₂.2 := by
          have := congrArg (gf16Add o.1.2 ∘ Prod.snd) heq
          dsimp only [p, q, u, w, Function.comp] at this
          rw [← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero,
            ← gf16Add_assoc, gf16Add_self, gf16Add_comm 0, gf16Add_zero] at this
          rwa [gf16Mul_assoc s, gf16Mul_assoc t]
        have hzero : gf16Mul (gf16Mul s α) (gf16Add (gf16Mul v₁.1 v₂.2) (gf16Mul v₁.2 v₂.1)) =
            0 := by
          rw [gf16Mul_add, ← gf16Mul_assoc (gf16Mul s α), h1,
            ← gf16Mul_assoc (gf16Mul s α), h2]
          have : gf16Mul (gf16Mul (gf16Mul t β) v₂.1) v₂.2 =
              gf16Mul (gf16Mul (gf16Mul t β) v₂.2) v₂.1 := by ac_rfl
          rw [this, gf16Add_self]
        have hsa : gf16Mul s α ≠ 0 := fun h => by
          rcases (gf16Mul_eq_zero_iff s α).mp h with h | h <;> contradiction
        exact hdet_ne ((gf16Mul_eq_zero_iff _ _).mp hzero |>.resolve_left hsa)
      refine mem_lineUnion.mpr ⟨p, hp_mem, q, hq_mem, fun h => (hpq_ne h).elim, ?_⟩
      rw [hx_eq]
      exact ag16Det_secant o.1 u w s t hst
  · refine Set.iUnion₂_subset fun u huA => Set.iUnion₂_subset fun v hv => ?_
    have hv' : v ∈ flatHull (insert b A) :=
      isFlat_flatHull _ o (subset_flatHull _ (Or.inr hoA)) b (subset_flatHull _ (Or.inl rfl)) hv
    exact isFlat_flatHull _ u (subset_flatHull _ (Or.inr huA)) v hv'

/-- **Example 5.6.16 (Ivan Hetman / Denniston)**: There exists a regular, balanced, non-proaffine
liner of rank `3` with `|X|₂ = 8` and `|X| = |X|₃ = 120`. -/
theorem example_5_6_16 :
    IsRegular Denniston ∧ IsBalanced Denniston ∧ ¬ IsProaffine Denniston ∧
      IsKBalancedWith Denniston 2 8 ∧ rank (Set.univ : Set Denniston) = 3 ∧
      #(Set.univ : Set Denniston) = 120 :=
  ⟨denniston_isRegular, denniston_isBalanced, denniston_not_isProaffine,
    denniston_isKBalancedWith_two, denniston_rank, denniston_card⟩

abbrev Ex544Pt := Option (ZMod 3 × ZMod 3)

private def ex544L (x y z : Ex544Pt) : Prop :=
  y = x ∨ y = z ∨ match x, y, z with
    | some p, some q, some r => p ≠ r ∧ p + q + r = 0
    | _, _, _ => False

private lemma zmod3_add_self_add_self (p : ZMod 3 × ZMod 3) : p + p + p = 0 := by
  revert p; decide

private lemma zmod3_third_unique {p q r₁ r₂ : ZMod 3 × ZMod 3}
    (h1 : p + q + r₁ = 0) (h2 : p + q + r₂ = 0) : r₁ = r₂ := by
  have := h1.trans h2.symm
  exact add_left_cancel this

private lemma zmod3_third_ne_left {p q r : ZMod 3 × ZMod 3}
    (hpq : p ≠ q) (h : p + q + r = 0) : r ≠ p := by
  intro hr; subst r
  apply hpq
  have h1 : p + p + q = 0 := by rwa [add_right_comm] at h
  exact zmod3_third_unique (zmod3_add_self_add_self p) h1

private lemma zmod3_third_ne_right {p q r : ZMod 3 × ZMod 3}
    (hpq : p ≠ q) (h : p + q + r = 0) : r ≠ q := by
  rw [add_comm p q] at h
  exact zmod3_third_ne_left hpq.symm h

instance : Liner Ex544Pt where
  L := ex544L
  identity {x y} h := by
    rcases h with rfl | rfl | h
    · rfl
    · rfl
    · cases x <;> cases y <;> simp at h
  refl x y := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange {a b x y} h1 h2 hxy := by
    by_cases hab : a = b
    · subst hab
      have hx : x = a := by
        rcases h1 with rfl | rfl | h1
        · rfl
        · rfl
        · cases a <;> cases x <;> simp at h1
      have hy : y = a := by
        rcases h2 with rfl | rfl | h2
        · rfl
        · rfl
        · cases a <;> cases y <;> simp at h2
      exact absurd (hx.trans hy.symm) hxy
    · rcases h1 with rfl | rfl | h1 <;> rcases h2 with rfl | rfl | h2
      · exact absurd rfl hxy
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · cases x <;> cases b <;> cases y <;> try contradiction
        rcases h2 with ⟨hpq, hsum⟩
        refine ⟨Or.inl rfl, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · intro h; exact zmod3_third_ne_left hpq (by rwa [add_right_comm] at hsum) h.symm
        · rw [add_right_comm]; exact hsum
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact absurd rfl hxy
      · cases a <;> cases x <;> cases y <;> try contradiction
        rcases h2 with ⟨hpq, hsum⟩
        refine ⟨Or.inr (Or.inr ⟨?_, ?_⟩), Or.inl rfl⟩
        · intro h; exact zmod3_third_ne_right hpq (by rwa [add_right_comm] at hsum) h.symm
        · · rw [add_assoc, add_comm]; exact hsum
      · cases y <;> cases b <;> cases x <;> try contradiction
        rcases h1 with ⟨hpq, hsum⟩
        refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨?_, ?_⟩)⟩
        · intro h; exact zmod3_third_ne_left hpq (by rwa [add_right_comm] at hsum) h
        · rw [add_comm (_ + _), ← add_assoc]; exact hsum
      · cases a <;> cases y <;> cases x <;> try contradiction
        rcases h1 with ⟨hpq, hsum⟩
        refine ⟨Or.inr (Or.inr ⟨?_, ?_⟩), Or.inr (Or.inl rfl)⟩
        · intro h; exact zmod3_third_ne_right hpq (by rwa [add_right_comm] at hsum) h
        · simpa [add_comm, add_left_comm, add_assoc] using hsum
      · cases a <;> cases b <;> cases x <;> cases y <;> try contradiction
        rcases h1 with ⟨hpq, hsum1⟩
        rcases h2 with ⟨_, hsum2⟩
        have : _ = _ := zmod3_third_unique (by rwa [add_right_comm] at hsum1)
          (by rwa [add_right_comm] at hsum2)
        exact absurd (congrArg some this) hxy

private lemma ex544_line_none (p : ZMod 3 × ZMod 3) :
    line (none : Ex544Pt) (some p) = {none, some p} := by
  ext z
  change ex544L none z (some p) ↔ _
  simp [ex544L]

private lemma ex544_line_some_none (p : ZMod 3 × ZMod 3) :
    line (some p : Ex544Pt) none = {some p, none} := by
  rw [line_comm, ex544_line_none, Set.pair_comm]

private lemma ex544_line_some {p q : ZMod 3 × ZMod 3} (hpq : p ≠ q) :
    line (some p : Ex544Pt) (some q) = {some p, some q, some (-(p + q))} := by
  ext z
  change ex544L (some p) z (some q) ↔ _
  cases z with
  | none => simp [ex544L]
  | some r =>
    simp only [ex544L, Option.some.injEq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | ⟨_, hsum⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ?_)
        have h : p + q + r = 0 := by rwa [add_right_comm] at hsum
        exact eq_neg_of_add_eq_zero_right h
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨hpq, ?_⟩)
        rw [add_right_comm, add_neg_cancel]

private lemma ex544_isProaffine : IsProaffine Ex544Pt := by
  apply isProaffine_of_mk_line_le_three
  rintro L ⟨x, y, hxy, rfl⟩
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some q =>
      rw [ex544_line_none]
      exact (mk_pair_le_two _ _).trans (by norm_num)
  | some p =>
    cases y with
    | none =>
      rw [ex544_line_some_none]
      exact (mk_pair_le_two _ _).trans (by norm_num)
    | some q =>
      rw [ex544_line_some (fun h => hxy (congrArg some h))]
      exact mk_triple_le_three _ _ _

private lemma ex544_not_balanced : ¬ IsBalanced Ex544Pt := by
  intro hBal
  rcases hBal 2 with ⟨μ, h2⟩
  have hL1 : IsLine (line (none : Ex544Pt) (some (0, 0))) := ⟨_, _, by decide, rfl⟩
  have hL2 : IsLine (line (some (0, 0) : Ex544Pt) (some (1, 0))) := ⟨_, _, by decide, rfl⟩
  have hμ1 : μ = 2 := by
    have := h2.mk_line hL1
    rw [ex544_line_none, mk_pair_eq_two (by decide)] at this
    exact this.symm
  have hμ2 : μ = 3 := by
    have := h2.mk_line hL2
    rw [ex544_line_some (by decide),
      mk_triple_eq_three (by decide) (by decide) (by decide)] at this
    exact this.symm
  have : (2 : Cardinal.{0}) = 3 := hμ1.symm.trans hμ2
  norm_num at this

private def ex544H : Set Ex544Pt := Set.range some

private lemma ex544_isFlat_H : IsFlat ex544H := by
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ z hz
  by_cases hpq : p = q
  · subst hpq; rw [line_self] at hz; subst hz; exact ⟨p, rfl⟩
  · rw [ex544_line_some hpq] at hz
    rcases hz with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

private lemma ex544_isFlat_insert_none {F : Set Ex544Pt} (hF : IsFlat F) (hFH : F ⊆ ex544H) :
    IsFlat (insert none F) := by
  apply isFlat_insert_of_line_eq_pair hF
  intro a ha
  rcases hFH ha with ⟨p, rfl⟩
  exact ex544_line_some_none p

private lemma ex544_flat_subset_H_eq_H {F : Set Ex544Pt} (hF : IsFlat F) (hFH : F ⊆ ex544H)
    {p q r : ZMod 3 × ZMod 3} (hp : some p ∈ F) (hq : some q ∈ F) (hr : some r ∈ F)
    (hpq : p ≠ q) (hr_not : some r ∉ line (some p : Ex544Pt) (some q)) :
    F = ex544H := by
  apply Set.Subset.antisymm hFH
  rintro _ ⟨w, rfl⟩
  -- Every point w ∈ ZMod 3 × ZMod 3 lies in the affine span of non-collinear p, q, r.
  -- Since (q - p) and (r - p) are linearly independent over ZMod 3,
  -- write w = p + a(q - p) + b(r - p).
  -- Each of the 9 combinations (a, b) ∈ ZMod 3 × ZMod 3 is reached by at most two `line` steps:
  have hmem_third : ∀ {u v : ZMod 3 × ZMod 3}, u ≠ v → some u ∈ F → some v ∈ F →
      some (-(u + v)) ∈ F := fun huv hu hv =>
    hF _ hu _ hv (by rw [ex544_line_some huv]; simp)
  have hlin : ∀ a b : ZMod 3, some (p + a • (q - p) + b • (r - p)) ∈ F := by
    have hq' : some (-(p + q)) ∈ F := hmem_third hpq hp hq
    have hpr : p ≠ r := fun h => hr_not (by subst h; exact pair_subset_line _ _ (Or.inl rfl))
    have hqr : q ≠ r := fun h => hr_not (by subst h; exact pair_subset_line _ _ (Or.inr rfl))
    have hr' : some (-(p + r)) ∈ F := hmem_third hpr hp hr
    have hqr' : some (-(q + r)) ∈ F := hmem_third hqr hq hr
    -- Remaining two points: -(r + -(p+q)) and -(q + -(p+r))
    have h1 : some (-(r + -(p + q))) ∈ F :=
      hmem_third (fun h => hr_not (by rw [ex544_line_some hpq]; simp [h])) hr hq'
    have h2 : some (-(q + -(p + r))) ∈ F :=
      hmem_third (fun h => hr_not (by
        have : r = -(p + q) := by
          have := congrArg (· + r) h
          have hpqr : p + r + q = 0 := by
            have := eq_neg_iff_add_eq_zero.mp h
            rwa [add_comm q] at this
          exact eq_neg_of_add_eq_zero_right (by rwa [add_right_comm] at hpqr)
        rw [ex544_line_some hpq]; simp [this])) hq hr'
    have h3 : some (-( -(p + q) + -(p + r) )) ∈ F :=
      hmem_third (fun h => by
        have : q = r := add_left_cancel (neg_inj.mp h)
        exact hqr this) hq' hr'
    have h9 : ∀ (a b x y z : ZMod 3),
          x + a * (y - x) + b * (z - x) =
            match a, b with
            | 0, 0 => x
            | 0, 1 => z
            | 0, 2 => -(x + z)
            | 1, 0 => y
            | 1, 1 => -(-(x + y) + -(x + z))
            | 1, 2 => -(z + -(x + y))
            | 2, 0 => -(x + y)
            | 2, 1 => -(y + -(x + z))
            | 2, 2 => -(y + z) := by decide
    intro a b
    fin_cases a <;> fin_cases b
    · convert hp using 2; exact Prod.ext (h9 0 0 p.1 q.1 r.1) (h9 0 0 p.2 q.2 r.2)
    · convert hr using 2; exact Prod.ext (h9 0 1 p.1 q.1 r.1) (h9 0 1 p.2 q.2 r.2)
    · convert hr' using 2; exact Prod.ext (h9 0 2 p.1 q.1 r.1) (h9 0 2 p.2 q.2 r.2)
    · convert hq using 2; exact Prod.ext (h9 1 0 p.1 q.1 r.1) (h9 1 0 p.2 q.2 r.2)
    · convert h3 using 2; exact Prod.ext (h9 1 1 p.1 q.1 r.1) (h9 1 1 p.2 q.2 r.2)
    · convert h1 using 2; exact Prod.ext (h9 1 2 p.1 q.1 r.1) (h9 1 2 p.2 q.2 r.2)
    · convert hq' using 2; exact Prod.ext (h9 2 0 p.1 q.1 r.1) (h9 2 0 p.2 q.2 r.2)
    · convert h2 using 2; exact Prod.ext (h9 2 1 p.1 q.1 r.1) (h9 2 1 p.2 q.2 r.2)
    · convert hqr' using 2; exact Prod.ext (h9 2 2 p.1 q.1 r.1) (h9 2 2 p.2 q.2 r.2)
  -- Since p, q, r are non-collinear,
  -- the map (a, b) ↦ p + a•(q-p) + b•(r-p) is surjective on ZMod 3 × ZMod 3:
  have hsurj : Function.Surjective (fun ab : ZMod 3 × ZMod 3 =>
    p + ab.1 • (q - p) + ab.2 • (r - p)) := by
    apply Finite.injective_iff_surjective.mp
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    -- If (a₁ - a₂)•(q - p) + (b₁ - b₂)•(r - p) = 0, then a₁ = a₂ and b₁ = b₂ since r ∉ line p q
    by_contra hne
    have hdiff : (a₁ - a₂) • (q - p) + (b₁ - b₂) • (r - p) = 0 := by
      have := sub_eq_zero.mpr h
      convert this using 1; ext <;> simp <;> ring
    by_cases hb : b₁ = b₂
    · subst hb
      have ha : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr (fun h => hne (Prod.ext h rfl))
      have hmul : ∀ u v : ZMod 3, u ≠ 0 → u * v = 0 → v = 0 := by decide
      have hqp : q - p = 0 := by
        ext
        · have h1 := congrArg Prod.fst hdiff
          change (a₁ - a₂) * (q.1 - p.1) + (b₁ - b₁) * (r.1 - p.1) = 0 at h1
          simp only [sub_self, zero_mul, add_zero] at h1
          exact hmul _ _ ha h1
        · have h2 := congrArg Prod.snd hdiff
          change (a₁ - a₂) * (q.2 - p.2) + (b₁ - b₁) * (r.2 - p.2) = 0 at h2
          simp only [sub_self, zero_mul, add_zero] at h2
          exact hmul _ _ ha h2
      exact hpq (sub_eq_zero.mp hqp).symm
    · have hb' : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hb
      have hsq : ∀ u : ZMod 3, u ≠ 0 → u * u = 1 := by decide
      set c : ZMod 3 := -((b₁ - b₂) * (a₁ - a₂))
      have hr_eq : r.1 = p.1 + c * (q.1 - p.1) ∧ r.2 = p.2 + c * (q.2 - p.2) := by
        constructor
        · have h1 := congrArg Prod.fst hdiff
          change (a₁ - a₂) * (q.1 - p.1) + (b₁ - b₂) * (r.1 - p.1) = 0 at h1
          have h2 : (b₁ - b₂) * (r.1 - p.1) = -((a₁ - a₂) * (q.1 - p.1)) :=
            eq_neg_of_add_eq_zero_right h1
          have h3 : r.1 - p.1 = c * (q.1 - p.1) := by
            have := congrArg ((b₁ - b₂) * ·) h2
            simpa [c, ← mul_assoc, hsq _ hb', mul_neg, neg_mul] using this
          exact eq_add_of_sub_eq' h3
        · have h1 := congrArg Prod.snd hdiff
          change (a₁ - a₂) * (q.2 - p.2) + (b₁ - b₂) * (r.2 - p.2) = 0 at h1
          have h2 : (b₁ - b₂) * (r.2 - p.2) = -((a₁ - a₂) * (q.2 - p.2)) :=
            eq_neg_of_add_eq_zero_right h1
          have h3 : r.2 - p.2 = c * (q.2 - p.2) := by
            have := congrArg ((b₁ - b₂) * ·) h2
            simpa [c, ← mul_assoc, hsq _ hb', mul_neg, neg_mul] using this
          exact eq_add_of_sub_eq' h3
      apply hr_not
      rw [ex544_line_some hpq]
      have h3 : ∀ (x y : ZMod 3), x + 2 * (y - x) = -(x + y) := by decide
      rcases (show ∀ u : ZMod 3, u = 0 ∨ u = 1 ∨ u = 2 by decide) c with hc | hc | hc
      · left
        exact congrArg some (Prod.ext (by simpa [hc] using hr_eq.1) (by simpa [hc] using hr_eq.2))
      · right; left
        exact congrArg some (Prod.ext (by simpa [hc] using hr_eq.1) (by simpa [hc] using hr_eq.2))
      · right; right
        exact congrArg some (Prod.ext (by rw [hr_eq.1, hc, h3]; rfl) (by rw [hr_eq.2, hc, h3]; rfl))
  rcases hsurj w with ⟨⟨a, b⟩, rfl⟩
  exact hlin a b

private lemma ex544_hasExchange_sub_H {A : Set Ex544Pt} (hA : IsFlat A) (hAH : A ⊆ ex544H)
    {p q : ZMod 3 × ZMod 3} (hpA : some p ∉ A)
    (hq : some q ∈ flatHull (insert (some p) A)) (hqA : some q ∉ A) :
    some p ∈ flatHull (insert (some q) A) := by
  by_cases hA0 : A = ∅
  · subst hA0
    have hsub : flatHull (insert (some p) (∅ : Set Ex544Pt)) ⊆ {some p} :=
      flatHull_minimal (isFlat_singleton _) (by simp)
    rw [Set.mem_singleton_iff.mp (hsub hq)]
    exact subset_flatHull _ (Set.mem_insert _ _)
  · obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hA0
    rcases hAH hu with ⟨a, rfl⟩
    by_cases hA1 : A = {some a}
    · subst hA1
      rw [flatHull_pair] at hq ⊢
      have hqa : some a ≠ some q := fun h => hqA (by simp [h])
      rw [line_comm] at hq ⊢
      exact mem_line_right_of_mem hq hqa
    · have hne : ∃ v ∈ A, v ≠ some a := by
        by_contra h
        push Not at h
        exact hA1 (Set.Subset.antisymm (fun v hv => h v hv) (Set.singleton_subset_iff.mpr hu))
      rcases hne with ⟨v, hv, hva⟩
      rcases hAH hv with ⟨b, rfl⟩
      have hab : a ≠ b := fun h => hva (congrArg some h.symm)
      have hH : flatHull (insert (some q) A) = ex544H :=
        ex544_flat_subset_H_eq_H (isFlat_flatHull _)
          (flatHull_minimal ex544_isFlat_H (Set.insert_subset ⟨q, rfl⟩ hAH))
          (subset_flatHull _ (Set.mem_insert_of_mem _ hu))
          (subset_flatHull _ (Set.mem_insert_of_mem _ hv))
          (subset_flatHull _ (Set.mem_insert _ _))
          hab (fun h => hqA (hA _ hu _ hv h))
      rw [hH]
      exact ⟨p, rfl⟩

private lemma ex544_hasExchange : HasExchange Ex544Pt := by
  intro A hA x hxA y hy hyA
  by_cases hnone : (none : Ex544Pt) ∈ A
  · cases x with
    | none => exact absurd hnone hxA
    | some p =>
      cases y with
      | none => exact absurd hnone hyA
      | some q =>
        set A' : Set Ex544Pt := A ∩ ex544H
        have hA' : IsFlat A' := fun u hu v hv z hz =>
          ⟨hA _ hu.1 _ hv.1 hz, ex544_isFlat_H _ hu.2 _ hv.2 hz⟩
        have hA'H : A' ⊆ ex544H := Set.inter_subset_right
        have hsub : flatHull (insert (some p) A) ⊆ insert none (flatHull (insert (some p) A')) := by
          apply flatHull_minimal
          · exact ex544_isFlat_insert_none (isFlat_flatHull _)
              (flatHull_minimal ex544_isFlat_H (Set.insert_subset ⟨p, rfl⟩ hA'H))
          · rintro z (rfl | hzA)
            · exact Or.inr (subset_flatHull _ (Set.mem_insert _ _))
            · cases z with
              | none => exact Or.inl rfl
              | some r => exact Or.inr (subset_flatHull _ (Set.mem_insert_of_mem _ ⟨hzA, r, rfl⟩))
        have hq' : some q ∈ flatHull (insert (some p) A') := by
          rcases hsub hy with h | h
          · cases h
          · exact h
        have hp' := ex544_hasExchange_sub_H hA' hA'H (fun h => hxA h.1) hq' (fun h => hyA h.1)
        exact flatHull_mono (Set.insert_subset_insert Set.inter_subset_left) hp'
  · have hAH : A ⊆ ex544H := by
      intro z hz
      cases z with
      | none => exact absurd hz hnone
      | some r => exact ⟨r, rfl⟩
    cases x with
    | none =>
      rw [flatHull_eq_self (ex544_isFlat_insert_none hA hAH)] at hy
      rcases hy with rfl | hy'
      · exact subset_flatHull _ (Set.mem_insert _ _)
      · exact absurd hy' hyA
    | some p =>
      have hsubH : flatHull (insert (some p) A) ⊆ ex544H :=
        flatHull_minimal ex544_isFlat_H (Set.insert_subset ⟨p, rfl⟩ hAH)
      rcases hsubH hy with ⟨q, rfl⟩
      exact ex544_hasExchange_sub_H hA hAH hxA hy hyA

private lemma ex544_isRanked : IsRanked Ex544Pt :=
  isRanked_iff_hasExchange.mpr ex544_hasExchange

private lemma ex544_not_weaklyModular : ¬ IsWeaklyModular Ex544Pt := by
  intro hWM
  let p₀ : ZMod 3 × ZMod 3 := (0, 0)
  let p₁ : ZMod 3 × ZMod 3 := (1, 0)
  let q₀ : ZMod 3 × ZMod 3 := (0, 1)
  let q₁ : ZMod 3 × ZMod 3 := (1, 1)
  have hp01 : p₀ ≠ p₁ := by decide
  have hq01 : q₀ ≠ q₁ := by decide
  let L₁ : Set Ex544Pt := line (some p₀) (some p₁)
  let L₂ : Set Ex544Pt := line (some q₀) (some q₁)
  let A : Set Ex544Pt := insert none L₁
  let B : Set Ex544Pt := insert none L₂
  have hL₁_eq : L₁ = {some p₀, some p₁, some (-(p₀ + p₁))} := ex544_line_some hp01
  have hL₂_eq : L₂ = {some q₀, some q₁, some (-(q₀ + q₁))} := ex544_line_some hq01
  have hL₁H : L₁ ⊆ ex544H := by
    rw [hL₁_eq]; rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hL₂H : L₂ ⊆ ex544H := by
    rw [hL₂_eq]; rintro x (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hA : IsFlat A := ex544_isFlat_insert_none (isFlat_line _ _) hL₁H
  have hB : IsFlat B := ex544_isFlat_insert_none (isFlat_line _ _) hL₂H
  have hAB_ne : (A ∩ B).Nonempty := ⟨none, Or.inl rfl, Or.inl rfl⟩
  have hmod : rank (A ∪ B) + rank (A ∩ B) = rank A + rank B := hWM A B hA hB hAB_ne
  -- 1. A ∩ B = {none}, so rank (A ∩ B) ≤ 1
  have hAB_eq : A ∩ B = {none} := by
    ext x
    simp only [A, B, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | hx1, hx2⟩
      · rfl
      · rcases hx2 with rfl | hx2
        · rfl
        · rw [hL₁_eq] at hx1; rw [hL₂_eq] at hx2
          rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
            exact absurd (Option.some.inj h) (by decide)
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  have hrank_inter : rank (A ∩ B) ≤ 1 := by
    rw [hAB_eq, rank_singleton]
  -- 2. flatHull {none, p₀, p₁, q₀} = univ, so rank (A ∪ B) ≤ 4
  have hrank_union : rank (A ∪ B) ≤ 4 := by
    let S : Set Ex544Pt := {none, some p₀, some p₁, some q₀}
    have hH_sub : ex544H ⊆ flatHull S := by
      have hF : flatHull (flatHull S ∩ ex544H) = ex544H :=
        ex544_flat_subset_H_eq_H (isFlat_flatHull _)
          (flatHull_minimal ex544_isFlat_H Set.inter_subset_right)
          (subset_flatHull _ ⟨subset_flatHull _ (by simp [S]), ⟨p₀, rfl⟩⟩)
          (subset_flatHull _ ⟨subset_flatHull _ (by simp [S]), ⟨p₁, rfl⟩⟩)
          (subset_flatHull _ ⟨subset_flatHull _ (by simp [S]), ⟨q₀, rfl⟩⟩)
          hp01 (by
            rw [ex544_line_some hp01]
            rintro (h | h | h) <;> exact absurd (Option.some.inj h) (by decide))
      rw [← hF]
      exact flatHull_minimal (isFlat_flatHull _) Set.inter_subset_left
    have hsub : A ∪ B ⊆ flatHull S := by
      intro x _
      cases x with
      | none => exact subset_flatHull _ (by simp [S])
      | some r => exact hH_sub ⟨r, rfl⟩
    calc rank (A ∪ B) ≤ rank (flatHull S) := rank_mono hsub
      _ = rank S := rank_flatHull S
      _ ≤ #S := rank_le_mk S
      _ ≤ 4 := by
        calc #({none, some p₀, some p₁, some q₀} : Set Ex544Pt)
            ≤ #({some p₀, some p₁, some q₀} : Set Ex544Pt) + 1 := Cardinal.mk_insert_le
          _ ≤ 3 + 1 := by gcongr; exact mk_triple_le_three _ _ _
          _ = 4 := by norm_num
  -- 3. `A` and `B` are planes, so `rank A = 3` and `rank B = 3`
  have hrank_A : rank A = 3 := by
    have hL₁ : IsLine L₁ := ⟨some p₀, some p₁, fun h => hp01 (Option.some.inj h), rfl⟩
    have hnone : (none : Ex544Pt) ∉ L₁ := fun h => by rcases hL₁H h with ⟨_, h'⟩; cases h'
    have hPA := isPlane_flatHull_insert hL₁ hnone
    rw [flatHull_eq_self hA] at hPA
    exact hPA.2
  have hrank_B : rank B = 3 := by
    have hL₂ : IsLine L₂ := ⟨some q₀, some q₁, fun h => hq01 (Option.some.inj h), rfl⟩
    have hnone : (none : Ex544Pt) ∉ L₂ := fun h => by rcases hL₂H h with ⟨_, h'⟩; cases h'
    have hPB := isPlane_flatHull_insert hL₂ hnone
    rw [flatHull_eq_self hB] at hPB
    exact hPB.2
  have hle : rank (A ∪ B) + rank (A ∩ B) ≤ 5 := by
    calc rank (A ∪ B) + rank (A ∩ B) ≤ 4 + 1 := add_le_add hrank_union hrank_inter
      _ = 5 := by norm_num
  rw [hmod, hrank_A, hrank_B] at hle
  norm_num at hle

/-- **Example 5.4.4**: A 10-point ranked proaffine liner (`AG(2, 3)` with an added point joined
by 2-point lines) that is neither weakly modular nor balanced. -/
theorem example_5_4_4 :
    IsProaffine Ex544Pt ∧ IsRanked Ex544Pt ∧
      ¬ IsWeaklyModular Ex544Pt ∧ ¬ IsBalanced Ex544Pt :=
  ⟨ex544_isProaffine, ex544_isRanked, ex544_not_weaklyModular, ex544_not_balanced⟩

/-- **Exercise 5.4.3**: There exists an affine liner (Hall's 81-point liner from Example 4.1.11)
that is not weakly modular. -/
theorem exercise_5_4_3 :
    ∃ inst : Liner Examples.Hall81,
      @IsAffine Examples.Hall81 inst ∧ ¬ @IsWeaklyModular Examples.Hall81 inst := by
  obtain ⟨inst, _, hPlay, _, hNotReg, _⟩ := Examples.example_4_1_11
  let : Liner Examples.Hall81 := inst
  refine ⟨inst, isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay),
    fun hWM => ?_⟩
  exact hNotReg (((playfair_weaklyModular_tfae hPlay).out 1 2 rfl rfl).mp hWM)
end Liner
