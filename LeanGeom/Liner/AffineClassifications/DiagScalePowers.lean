import LeanGeom.Liner.AffineClassifications.DiagScale

/-!
# Affine Planes of Scale Type `(\)` — Part 2 (§33.7: Prop 33.7.8 – Prop 33.7.13)

This file formalizes the power identities, divisibility/infinitude, and rational-power
identities of Section 33.7:
- `Ternar.dotPow`, `Ternar.ditPow` (§33.7)
- Proposition 33.7.8 (`Ternar.dotPow_succ_eq_dit`)
- Proposition 33.7.9 (`Ternar.dotPow_ditPow_cancel`, modulo torsion-freeness `hTF`)
- Corollary 33.7.10 (`Ternar.IsBackslashTernar.infinite`)
- Corollary 33.7.11 (`Ternar.isCorps_and_commDot_of_finite_isHorizScale_isDiagScale`)
- Proposition 33.7.13 (`Ternar.conjExp_frac`, `Ternar.dot_self_ne_dit_self`)

> **BOOK GAP NOTE (Proposition 33.7.9):**
> The book's inductive proof of Proposition 33.7.9 deduces `(c^{n+1})^{\circ(n+1)} = c` from
> `c^{n+1} = c ∘ (c^{-(n+1)})^{\circ n}`, which requires `c^{n+1} ≠ 1` (since `1` is absorbing
> for `∘`). Both `GF(3)` and `GF(4)` satisfy Propositions 33.7.4–33.7.8 yet fail Proposition
> 33.7.9 at `n = 2` and `n = 3` respectively; see
> `LeanGeom/Examples/Prop_33_7_9_Counterexample.lean`. Accordingly, torsion-freeness
> `hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one` is isolated as an
> explicit hypothesis here.
-/

namespace Liner

universe u

section Powers

variable {R : Type u}

/-- Natural powers `x^n` in the dot semigroup `(R, ·)` with `x^0 = 1` (§33.7). -/
def Ternar.dotPow (M : Ternar R) (x : R) : ℕ → R
  | 0 => M.one
  | n + 1 => M.dot (M.dotPow x n) x

/-- Natural powers `x^{\circ n}` in the dit semigroup `(R, ∘)` with `x^{\circ 0} = 0` (§33.7). -/
noncomputable def Ternar.ditPow (M : Ternar R) (x : R) : ℕ → R
  | 0 => M.zero
  | n + 1 => M.dit (M.ditPow x n) x

lemma Ternar.dotPow_zero (M : Ternar R) (x : R) : M.dotPow x 0 = M.one := rfl

lemma Ternar.dotPow_succ (M : Ternar R) (x : R) (n : ℕ) :
    M.dotPow x (n + 1) = M.dot (M.dotPow x n) x := rfl

lemma Ternar.dotPow_one (M : Ternar R) (x : R) : M.dotPow x 1 = x :=
  (M.operations_properties.2.2.1.1 x).1

lemma Ternar.dotPow_one_base (M : Ternar R) : ∀ n : ℕ, M.dotPow M.one n = M.one
  | 0 => rfl
  | n + 1 => by
      rw [M.dotPow_succ, M.dotPow_one_base n, (M.operations_properties.2.2.1.1 M.one).1]

lemma Ternar.dotPow_zero_base (M : Ternar R) : ∀ {n : ℕ}, 0 < n → M.dotPow M.zero n = M.zero
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
      rw [M.dotPow_succ, (M.operations_properties.2.2.1.2.1 _).1]

lemma Ternar.dotPow_add (M : Ternar R) (hAD : M.IsAssocDot) (x : R) (m : ℕ) :
    ∀ n : ℕ, M.dotPow x (m + n) = M.dot (M.dotPow x m) (M.dotPow x n)
  | 0 => by rw [Nat.add_zero, M.dotPow_zero, (M.operations_properties.2.2.1.1 _).2]
  | n + 1 => by
      rw [← Nat.add_assoc, M.dotPow_succ, M.dotPow_add hAD x m n, M.dotPow_succ, hAD.dot_assoc]

lemma Ternar.dotPow_comm_base (M : Ternar R) (hAD : M.IsAssocDot) (x : R) (n : ℕ) :
    M.dot x (M.dotPow x n) = M.dot (M.dotPow x n) x := by
  have h1 := M.dotPow_add hAD x 1 n
  have h2 := M.dotPow_add hAD x n 1
  rw [Nat.add_comm 1 n] at h1
  rw [M.dotPow_one] at h1 h2
  exact h1.symm.trans h2

lemma Ternar.dotPow_mul (M : Ternar R) (hAD : M.IsAssocDot) (x : R) (m : ℕ) :
    ∀ n : ℕ, M.dotPow (M.dotPow x m) n = M.dotPow x (m * n)
  | 0 => by rw [Nat.mul_zero, M.dotPow_zero, M.dotPow_zero]
  | n + 1 => by
      rw [M.dotPow_succ, M.dotPow_mul hAD x m n, Nat.mul_succ, M.dotPow_add hAD]

lemma Ternar.dotPow_ne_zero (M : Ternar R) {x : R} (hx : x ≠ M.zero) :
    ∀ n : ℕ, M.dotPow x n ≠ M.zero
  | 0 => M.zero_ne_one.symm
  | n + 1 => M.dot_ne_zero (M.dotPow_ne_zero hx n) hx

lemma Ternar.dotPow_dot_comm (M : Ternar R) (hAD : M.IsAssocDot) {x y : R}
    (hxy : M.dot x y = M.dot y x) :
    ∀ n : ℕ, M.dotPow (M.dot x y) n = M.dot (M.dotPow x n) (M.dotPow y n)
  | 0 => by rw [M.dotPow_zero, M.dotPow_zero, M.dotPow_zero, (M.operations_properties.2.2.1.1 _).1]
  | n + 1 => by
      have hcomm_n : M.dot (M.dotPow y n) x = M.dot x (M.dotPow y n) := by
        induction n with
        | zero => rw [M.dotPow_zero, (M.operations_properties.2.2.1.1 x).1,
            (M.operations_properties.2.2.1.1 x).2]
        | succ k ih =>
            rw [M.dotPow_succ, hAD.dot_assoc, ← hxy, ← hAD.dot_assoc, ih, hAD.dot_assoc]
      rw [M.dotPow_succ, M.dotPow_dot_comm hAD hxy n, M.dotPow_succ, M.dotPow_succ]
      simp only [hAD.dot_assoc]
      rw [← hAD.dot_assoc (M.dotPow y n) x y, hcomm_n, hAD.dot_assoc]

lemma Ternar.dotInv_dotPow (M : Ternar R) (hAD : M.IsAssocDot) (x : R) :
    ∀ n : ℕ, M.dotInv (M.dotPow x n) = M.dotPow (M.dotInv x) n
  | 0 => by rw [M.dotPow_zero, M.dotPow_zero, M.dotInv_one]
  | n + 1 => by
      rw [M.dotPow_succ, M.dotInv_dot_mul hAD, M.dotInv_dotPow hAD x n,
        M.dotPow_comm_base hAD (M.dotInv x) n, M.dotPow_succ]

lemma Ternar.ditPow_zero (M : Ternar R) (x : R) : M.ditPow x 0 = M.zero := rfl

lemma Ternar.ditPow_succ (M : Ternar R) (x : R) (n : ℕ) :
    M.ditPow x (n + 1) = M.dit (M.ditPow x n) x := rfl

lemma Ternar.ditPow_one (M : Ternar R) (x : R) : M.ditPow x 1 = x :=
  M.dit_zero_left x

lemma Ternar.ditPow_zero_base (M : Ternar R) : ∀ n : ℕ, M.ditPow M.zero n = M.zero
  | 0 => rfl
  | n + 1 => by rw [M.ditPow_succ, M.ditPow_zero_base n, M.dit_zero_left]

lemma Ternar.ditPow_one_base (M : Ternar R) : ∀ {n : ℕ}, 0 < n → M.ditPow M.one n = M.one
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by rw [M.ditPow_succ, M.dit_one_right]

lemma Ternar.ditPow_add (M : Ternar R) (hADit : M.IsAssocDit) (x : R) (m : ℕ) :
    ∀ n : ℕ, M.ditPow x (m + n) = M.dit (M.ditPow x m) (M.ditPow x n)
  | 0 => by rw [Nat.add_zero, M.ditPow_zero, M.dit_zero_right]
  | n + 1 => by
      rw [← Nat.add_assoc, M.ditPow_succ, M.ditPow_add hADit x m n, M.ditPow_succ, hADit]

lemma Ternar.ditPow_mul (M : Ternar R) (hADit : M.IsAssocDit) (x : R) (m : ℕ) :
    ∀ n : ℕ, M.ditPow (M.ditPow x m) n = M.ditPow x (m * n)
  | 0 => by rw [Nat.mul_zero, M.ditPow_zero, M.ditPow_zero]
  | n + 1 => by
      rw [M.ditPow_succ, M.ditPow_mul hADit x m n, Nat.mul_succ, M.ditPow_add hADit]

lemma Ternar.conjExp_zero {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :
    M.conjExp M.zero c = M.one := by
  have hids := isBackslash_identities hB hSmall7
  rw [Ternar.conjExp, M.dotInv_zero, M.lSub_zero_left, (hids.2.2.1 c hc0 hc1).1]

lemma Ternar.conjExp_one {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :
    M.conjExp M.one c = M.zero := by
  have hids := isBackslash_identities hB hSmall7
  have h2 := (M.conjExp_spec hB hSmall7 hc0 hc1).2.1 M.one M.one
  have h1 : M.conjExp M.one c = M.dit (M.conjExp M.one c) (M.conjExp M.one c) := by
    simpa [(M.operations_properties.2.2.1.1 M.one).1] using h2.1
  have h0c := M.conjExp_zero hB hSmall7 hc0 hc1
  have h1c_ne1 : M.conjExp M.one c ≠ M.one := by
    intro heq
    have h3 := (M.conjExp_spec hB hSmall7 hc0 hc1).2.2.1
    have h' : M.one = M.zero := by
      calc M.one = M.conjExp (M.conjExp M.one c) (M.dotInv c) := ((h3 M.one).1).symm
        _ = M.conjExp (M.conjExp M.zero c) (M.dotInv c) := by rw [heq, h0c]
        _ = M.zero := (h3 M.zero).1
    exact M.zero_ne_one h'.symm
  by_cases h1c0 : M.conjExp M.one c = M.zero
  · exact h1c0
  · exfalso
    have hdit0 := (hids.2.2.1 (M.conjExp M.one c) h1c0 h1c_ne1).2
    have h' := congrArg (fun u => M.dit u (M.dotInv (M.conjExp M.one c))) h1
    rw [hB.isAssocDit, hdit0, M.dit_zero_right] at h'
    exact h1c0 h'.symm

lemma Ternar.conjExp_dotPow {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) (x : R) :
    ∀ n : ℕ, M.conjExp (M.dotPow x n) c = M.ditPow (M.conjExp x c) n
  | 0 => M.conjExp_one hB hSmall7 hc0 hc1
  | n + 1 => by
      rw [M.dotPow_succ, M.ditPow_succ, ((M.conjExp_spec hB hSmall7 hc0 hc1).2.1 _ _).1,
        M.conjExp_dotPow hB hSmall7 hc0 hc1 x n]

lemma Ternar.conjExp_ditPow {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) (x : R) :
    ∀ n : ℕ, M.conjExp (M.ditPow x n) c = M.dotPow (M.conjExp x c) n
  | 0 => M.conjExp_zero hB hSmall7 hc0 hc1
  | n + 1 => by
      rw [M.ditPow_succ, M.dotPow_succ, ((M.conjExp_spec hB hSmall7 hc0 hc1).2.1 _ _).2,
        M.conjExp_ditPow hB hSmall7 hc0 hc1 x n]

/-- Proposition 33.7.8: For `c ∉ {0, 1}` in a `(\)`-ternar and `n : ℕ`,
`c^(n + 1) = c ∘ ((((c⁻¹ ∘ c^n) · c) ∘ c⁻¹) · c⁻¹)`. -/
theorem Ternar.dotPow_succ_eq_dit {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) (n : ℕ) :
    M.dotPow c (n + 1) =
      M.dit c (M.dot (M.dit (M.dot (M.dit (M.dotInv c) (M.dotPow c n)) c) (M.dotInv c))
        (M.dotInv c)) := by
  have hAD : M.IsAssocDot := hB.isAssocDot
  have hADit : M.IsAssocDit := hB.isAssocDit
  have hids := isBackslash_identities hB hSmall7
  have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
  have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
  have hαi := M.backslashAlpha_spec hB hSmall7 hci0 hci1
  have hkey : ∀ x : R,
      M.dot (M.dit (M.dotInv c) (M.dot c x)) c =
      M.dit (M.dot (M.dit (M.dotInv c) x) c) (M.dotInv c) := by
    intro x
    have h := hαi.2.2.2.1 (M.dotInv x)
    rw [Ternar.backslashAlpha, M.dotInv_dotInv hAD c, M.dotInv_dotInv hAD x] at h
    exact h
  have h1 := hkey (M.dotPow c n)
  rw [M.dotPow_comm_base hAD c n] at h1
  have h2 := congrArg (fun u => M.dot u (M.dotInv c)) h1
  rw [hAD.dot_assoc, M.dot_dotInv hc0, (M.operations_properties.2.2.1.1 _).2] at h2
  have h3 := congrArg (M.dit c) h2
  rw [← hADit, (hids.2.2.1 c hc0 hc1).2, M.dit_zero_left] at h3
  exact h3

/-- Proposition 33.7.9 (modulo torsion-freeness `hTF`):
In a `(\)`-ternar with torsion-free dot group, `(c^{\circ n})^n = c = (c^n)^{\circ n}`
for all `n ≥ 1` and `c ∈ R`. -/
theorem Ternar.dotPow_ditPow_cancel {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    (hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :
    ∀ n : ℕ, 0 < n → ∀ c : R,
      M.dotPow (M.ditPow c n) n = c ∧ M.ditPow (M.dotPow c n) n = c := by
  have hAD : M.IsAssocDot := hB.isAssocDot
  have hADit : M.IsAssocDit := hB.isAssocDit
  have hids := isBackslash_identities hB hSmall7
  have hdit_inv : ∀ z : R, z ≠ M.zero → z ≠ M.one →
      M.dit z (M.dotInv z) = M.zero ∧ M.dit (M.dotInv z) z = M.zero := by
    intro z hz0 hz1
    refine ⟨(hids.2.2.1 z hz0 hz1).2, ?_⟩
    have h := (hids.2.2.1 (M.dotInv z) (M.dotInv_ne_zero hz0) (M.dotInv_ne_one hAD hz1)).2
    rwa [M.dotInv_dotInv hAD z] at h
  have hmul1l : ∀ a, M.dot M.one a = a := fun a => (M.operations_properties.2.2.1.1 a).1
  have hmul1r : ∀ a, M.dot a M.one = a := fun a => (M.operations_properties.2.2.1.1 a).2
  have hmul0l : ∀ a, M.dot M.zero a = M.zero := fun a => (M.operations_properties.2.2.1.2.1 a).2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn c
    rcases n with _ | m
    · exact absurd hn (Nat.lt_irrefl 0)
    · rcases m with _ | k
      · exact ⟨by rw [M.dotPow_one, M.ditPow_one], by rw [M.ditPow_one, M.dotPow_one]⟩
      · by_cases hc0 : c = M.zero
        · subst hc0
          rw [M.ditPow_zero_base, M.dotPow_zero_base (Nat.succ_pos _), M.ditPow_zero_base]
          exact ⟨rfl, rfl⟩
        · by_cases hc1 : c = M.one
          · subst hc1
            rw [M.ditPow_one_base (Nat.succ_pos _), M.dotPow_one_base,
              M.ditPow_one_base (Nat.succ_pos _)]
            exact ⟨rfl, rfl⟩
          · set m := k + 1
            have hm_pos : 0 < m := Nat.succ_pos k
            have hm_lt : m < m + 1 := Nat.lt_succ_self m
            have hih_m := ih m hm_lt hm_pos
            have hcomm_c_ci : ∀ s : ℕ,
                M.dot c (M.dotPow (M.dotInv c) s) = M.dot (M.dotPow (M.dotInv c) s) c := by
              intro s
              induction s with
              | zero => rw [M.dotPow_zero, hmul1r, hmul1l]
              | succ s' ihs =>
                  rw [M.dotPow_succ, ← hAD.dot_assoc, ihs, hAD.dot_assoc,
                    M.dot_dotInv hc0, ← M.dotInv_dot hAD hc0, ← hAD.dot_assoc]
            have hcomm_of_pow : ∀ (r : ℕ), 0 < r → r ≤ m → ∀ (u : R) (s : ℕ),
                M.dotPow u r = M.dotPow c s ∨ M.dotPow u r = M.dotPow (M.dotInv c) s →
                M.dot u c = M.dot c u := by
              intro r hr hrm u s hu
              have hih_r := ih r (Nat.lt_of_le_of_lt hrm hm_lt) hr
              have hconj_pow : ∀ j : ℕ,
                  M.dotPow (M.dot (M.dot c u) (M.dotInv c)) j =
                  M.dot (M.dot c (M.dotPow u j)) (M.dotInv c) := by
                intro j
                induction j with
                | zero => rw [M.dotPow_zero, M.dotPow_zero, hmul1r, M.dot_dotInv hc0]
                | succ j' ihj =>
                    rw [M.dotPow_succ, ihj, M.dotPow_succ]
                    simp only [hAD.dot_assoc]
                    rw [← hAD.dot_assoc (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1l]
              have hpow_eq : M.dotPow (M.dot (M.dot c u) (M.dotInv c)) r = M.dotPow u r := by
                rw [hconj_pow r]
                rcases hu with hu | hu <;> rw [hu]
                · rw [M.dotPow_comm_base hAD c s, hAD.dot_assoc, M.dot_dotInv hc0, hmul1r]
                · rw [hcomm_c_ci s, hAD.dot_assoc, M.dot_dotInv hc0, hmul1r]
              have heq_u : M.dot (M.dot c u) (M.dotInv c) = u :=
                ((hih_r _).2).symm.trans (by rw [hpow_eq, (hih_r u).2])
              have h' := congrArg (fun z => M.dot z c) heq_u
              rw [hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1r] at h'
              exact h'.symm
            have hstep1 : M.dit (M.dotInv c) (M.dotPow c m) =
                M.ditPow (M.dotPow (M.dotInv c) m) k := by
              have hcm0 : M.dotPow c m ≠ M.zero := M.dotPow_ne_zero hc0 m
              have hcm1 : M.dotPow c m ≠ M.one := hTF c hc1 m hm_pos
              have hdit0 := (hdit_inv (M.dotPow c m) hcm0 hcm1).2
              rw [M.dotInv_dotPow hAD c m] at hdit0
              calc M.dit (M.dotInv c) (M.dotPow c m)
                  = M.dit (M.ditPow (M.dotPow (M.dotInv c) m) (k + 1)) (M.dotPow c m) :=
                      congrArg (fun u => M.dit u (M.dotPow c m)) ((hih_m (M.dotInv c)).2).symm
                _ = M.dit (M.ditPow (M.dotPow (M.dotInv c) m) k)
                      (M.dit (M.dotPow (M.dotInv c) m) (M.dotPow c m)) := by
                      rw [M.ditPow_succ, hADit]
                _ = M.ditPow (M.dotPow (M.dotInv c) m) k := by rw [hdit0, M.dit_zero_right]
            have hstep2 : M.dit (M.dot (M.dit (M.dotInv c) (M.dotPow c m)) c) (M.dotInv c) =
                M.ditPow (M.dotInv c) m := by
              rw [hstep1]
              rcases k with _ | k'
              · change M.dit (M.dot (M.ditPow (M.dotPow (M.dotInv c) 1) 0) c) (M.dotInv c) =
                  M.ditPow (M.dotInv c) 1
                rw [M.ditPow_zero, hmul0l, M.dit_zero_left, M.ditPow_one]
              · set r := k' + 1
                have hr_pos : 0 < r := Nat.succ_pos k'
                have hr_le : r ≤ m := Nat.le_succ r
                have hih_r := ih r (Nat.lt_of_le_of_lt hr_le hm_lt) hr_pos
                set u := M.ditPow (M.dotPow (M.dotInv c) m) r
                have hur : M.dotPow u r = M.dotPow (M.dotInv c) m := (hih_r _).1
                have hcomm : M.dot u c = M.dot c u := hcomm_of_pow r hr_pos hr_le u m (Or.inr hur)
                have huc_pow : M.dotPow (M.dot u c) r = M.dotInv c := by
                  rw [M.dotPow_dot_comm hAD hcomm r, hur]
                  change M.dot (M.dotPow (M.dotInv c) (r + 1)) (M.dotPow c r) = M.dotInv c
                  rw [M.dotPow_succ, ← M.dotPow_comm_base hAD (M.dotInv c) r,
                    hAD.dot_assoc, ← M.dotPow_dot_comm hAD (by rw [M.dotInv_dot hAD hc0,
                      M.dot_dotInv hc0]) r, M.dotInv_dot hAD hc0, M.dotPow_one_base, hmul1r]
                have huc_eq : M.dot u c = M.ditPow (M.dotInv c) r := by
                  rw [← (hih_r (M.dot u c)).2, huc_pow]
                change M.dit (M.dot u c) (M.dotInv c) = M.ditPow (M.dotInv c) (r + 1)
                rw [huc_eq]; rfl
            have hstep3 : M.dot (M.ditPow (M.dotInv c) m) (M.dotInv c) =
                M.ditPow (M.dotPow (M.dotInv c) (m + 1)) m := by
              set v := M.ditPow (M.dotInv c) m
              have hvm : M.dotPow v m = M.dotInv c := (hih_m (M.dotInv c)).1
              have hcomm_c : M.dot v c = M.dot c v :=
                hcomm_of_pow m hm_pos le_rfl v 1 (Or.inr (by rw [M.dotPow_one]; exact hvm))
              have hcomm_ci : M.dot v (M.dotInv c) = M.dot (M.dotInv c) v := by
                apply M.dot_left_cancel hc0
                apply M.dot_right_cancel hc0
                simp only [hAD.dot_assoc]
                rw [M.dotInv_dot hAD hc0, hmul1r, ← hAD.dot_assoc c (M.dotInv c),
                  M.dot_dotInv hc0, hmul1l, hcomm_c]
              have hvci_pow : M.dotPow (M.dot v (M.dotInv c)) m =
                  M.dotPow (M.dotInv c) (m + 1) := by
                rw [M.dotPow_dot_comm hAD hcomm_ci m, hvm, M.dotPow_comm_base hAD (M.dotInv c) m]
                rfl
              rw [← (hih_m (M.dot v (M.dotInv c))).2, hvci_pow]
            have hmain : M.dotPow c (m + 1) =
                M.dit c (M.ditPow (M.dotPow (M.dotInv c) (m + 1)) m) := by
              rw [M.dotPow_succ_eq_dit hB hSmall7 hc0 hc1 m, hstep2, hstep3]
            have hdit_cancel : M.ditPow (M.dotPow c (m + 1)) (m + 1) = c := by
              have hcomm_dit : M.dit (M.dotPow c (m + 1)) (M.ditPow (M.dotPow c (m + 1)) m) =
                  M.ditPow (M.dotPow c (m + 1)) (m + 1) := by
                have h1 := M.ditPow_add hADit (M.dotPow c (m + 1)) 1 m
                rw [Nat.add_comm 1 m, M.ditPow_one] at h1
                exact h1.symm
              rw [← hcomm_dit]
              conv_lhs => arg 2; rw [hmain]
              rw [hADit]
              have hcm1_ne0 : M.dotPow c (m + 1) ≠ M.zero := M.dotPow_ne_zero hc0 (m + 1)
              have hcm1_ne1 : M.dotPow c (m + 1) ≠ M.one := hTF c hc1 (m + 1) (Nat.succ_pos m)
              have hdit0 := (hdit_inv (M.dotPow c (m + 1)) hcm1_ne0 hcm1_ne1).2
              rw [M.dotInv_dotPow hAD c (m + 1)] at hdit0
              have hcancel_j : ∀ j : ℕ,
                  M.dit (M.ditPow (M.dotPow (M.dotInv c) (m + 1)) j)
                    (M.ditPow (M.dotPow c (m + 1)) j) = M.zero := by
                intro j
                induction j with
                | zero => rw [M.ditPow_zero, M.ditPow_zero, M.dit_zero_left]
                | succ j' ihj =>
                    have hcomm_j : M.dit (M.dotPow c (m + 1))
                        (M.ditPow (M.dotPow c (m + 1)) j') =
                        M.ditPow (M.dotPow c (m + 1)) (j' + 1) := by
                      have h1 := M.ditPow_add hADit (M.dotPow c (m + 1)) 1 j'
                      rw [Nat.add_comm 1 j', M.ditPow_one] at h1
                      exact h1.symm
                    rw [M.ditPow_succ, ← hcomm_j, hADit, ← hADit (M.dotPow (M.dotInv c) (m + 1)),
                      hdit0, M.dit_zero_left, ihj]
              rw [hcancel_j m, M.dit_zero_right]
            have hdot_cancel : M.dotPow (M.ditPow c (m + 1)) (m + 1) = c := by
              have h := congrArg (fun u => M.conjExp u c) hdit_cancel
              rw [M.conjExp_ditPow hB hSmall7 hc0 hc1, M.conjExp_dotPow hB hSmall7 hc0 hc1,
                (M.conjExp_spec hB hSmall7 hc0 hc1).2.2.2.2.2.1] at h
              exact h
            exact ⟨hdot_cancel, hdit_cancel⟩

/-- Corollary 33.7.10: Every `(\)`-ternar with torsion-free dot group is infinite. -/
theorem Ternar.IsBackslashTernar.infinite {M : Ternar R} (hB : M.IsBackslashTernar)
    (hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :
    Infinite R := by
  obtain ⟨c, hc0, hc1⟩ := hB.exists_third
  have hinj : Function.Injective (M.dotPow c) := by
    intro m n hmn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have h1 : M.dot (M.dotPow c m) (M.dotPow c (n - m)) = M.dot (M.dotPow c m) M.one := by
      rw [← M.dotPow_add hB.isAssocDot c m (n - m), Nat.add_sub_of_le (le_of_lt hlt),
        (M.operations_properties.2.2.1.1 _).2, hmn]
    have h2 := M.dot_left_cancel (M.dotPow_ne_zero hc0 m) h1
    exact hTF c hc1 (n - m) (Nat.sub_pos_of_lt hlt) h2
  exact Infinite.of_injective (M.dotPow c) hinj

/-- Corollary 33.7.11 (← direction, modulo `hTF`): A finite horizontal-scale diagonal-scale
ternar is a commutative corps (field). -/
theorem Ternar.isCorps_and_commDot_of_finite_isHorizScale_isDiagScale [Finite R]
    {M : Ternar R} (hHS : M.IsHorizScale) (hDS : M.IsDiagScale)
    (hTF : ¬ M.IsCorps → ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :
    M.IsCorps ∧ IsCommOp M.dot := by
  have hC : M.IsCorps := by
    by_contra hNC
    have hInf : Infinite R :=
      Ternar.IsBackslashTernar.infinite ⟨hHS, hDS, hNC⟩ (hTF hNC)
    exact not_finite R
  let A := M.toBiloop.toNARing hC.1 hC.2.1
  have hDiv : A.IsDivision := M.toBiloop.toNARing_isDivision hC.1 hC.2.1
  have hAlt : A.IsAlt := ⟨fun x y => hC.2.2 x x y, fun x y => (hC.2.2 x y y).symm⟩
  exact ⟨hC, (NARing.IsAlt.isAssoc_and_isComm_of_finite_isDivision (A := A) hAlt hDiv).2⟩

/-- Proposition 33.7.13: For `c ∉ {0, 1}` in a `(\)`-ternar (with torsion-free dot group):
(1) `(c^{n/m})^{c⁻¹} = (c^{n/m})^c = c^{m/n} ≠ c^{n/m}` and `c^{n/m} + c = c + c^{m/n}`
    for distinct positive `n, m`;
(2) `c · c ≠ c ∘ c`. -/
theorem Ternar.conjExp_frac_and_sq_ne {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    (hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one)
    {c : R} (hc0 : c ≠ M.zero) (hc1 : c ≠ M.one) :
    (∀ n m : ℕ, 0 < n → 0 < m → n ≠ m →
      let cnm := M.ditPow (M.dotPow c n) m
      let cmn := M.ditPow (M.dotPow c m) n
      M.conjExp cnm (M.dotInv c) = cmn ∧
      M.conjExp cnm c = cmn ∧
      cmn ≠ cnm ∧
      M.plus cnm c = M.plus c cmn) ∧
    M.dot c c ≠ M.dit c c := by
  have hAD : M.IsAssocDot := hB.isAssocDot
  have hADit : M.IsAssocDit := hB.isAssocDit
  have hids := isBackslash_identities hB hSmall7
  have hpow := M.dotPow_ditPow_cancel hB hSmall7 hTF
  have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
  have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
  have hmul1l : ∀ a, M.dot M.one a = a := fun a => (M.operations_properties.2.2.1.1 a).1
  have hmul1r : ∀ a, M.dot a M.one = a := fun a => (M.operations_properties.2.2.1.1 a).2
  have hdit_inv : ∀ z : R, z ≠ M.zero → z ≠ M.one →
      M.dit z (M.dotInv z) = M.zero ∧ M.dit (M.dotInv z) z = M.zero := by
    intro z hz0 hz1
    refine ⟨(hids.2.2.1 z hz0 hz1).2, ?_⟩
    have h := (hids.2.2.1 (M.dotInv z) (M.dotInv_ne_zero hz0) (M.dotInv_ne_one hAD hz1)).2
    rwa [M.dotInv_dotInv hAD z] at h
  have hpow_inj : Function.Injective (M.dotPow c) := by
    intro a b hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have h1 : M.dot (M.dotPow c a) (M.dotPow c (b - a)) = M.dot (M.dotPow c a) M.one := by
      rw [← M.dotPow_add hAD c a (b - a), Nat.add_sub_of_le (le_of_lt hlt), hmul1r, hab]
    exact hTF c hc1 (b - a) (Nat.sub_pos_of_lt hlt)
      (M.dot_left_cancel (M.dotPow_ne_zero hc0 a) h1)
  have hcomm_c_ci : ∀ s : ℕ,
      M.dot c (M.dotPow (M.dotInv c) s) = M.dot (M.dotPow (M.dotInv c) s) c := by
    intro s
    induction s with
    | zero => rw [M.dotPow_zero, hmul1r, hmul1l]
    | succ s' ihs =>
        rw [M.dotPow_succ, ← hAD.dot_assoc, ihs, hAD.dot_assoc,
          M.dot_dotInv hc0, ← M.dotInv_dot hAD hc0, ← hAD.dot_assoc]
  have hcomm_of_pow : ∀ (r : ℕ), 0 < r → ∀ (u : R) (s : ℕ),
      M.dotPow u r = M.dotPow c s ∨ M.dotPow u r = M.dotPow (M.dotInv c) s →
      M.dot u c = M.dot c u := by
    intro r hr u s hu
    have hconj_pow : ∀ j : ℕ,
        M.dotPow (M.dot (M.dot c u) (M.dotInv c)) j =
        M.dot (M.dot c (M.dotPow u j)) (M.dotInv c) := by
      intro j
      induction j with
      | zero => rw [M.dotPow_zero, M.dotPow_zero, hmul1r, M.dot_dotInv hc0]
      | succ j' ihj =>
          rw [M.dotPow_succ, ihj, M.dotPow_succ]
          simp only [hAD.dot_assoc]
          rw [← hAD.dot_assoc (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1l]
    have hpow_eq : M.dotPow (M.dot (M.dot c u) (M.dotInv c)) r = M.dotPow u r := by
      rw [hconj_pow r]
      rcases hu with hu | hu <;> rw [hu]
      · rw [M.dotPow_comm_base hAD c s, hAD.dot_assoc, M.dot_dotInv hc0, hmul1r]
      · rw [hcomm_c_ci s, hAD.dot_assoc, M.dot_dotInv hc0, hmul1r]
    have heq_u : M.dot (M.dot c u) (M.dotInv c) = u :=
      ((hpow r hr _).2).symm.trans (by rw [hpow_eq, (hpow r hr u).2])
    have h' := congrArg (fun z => M.dot z c) heq_u
    rw [hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1r] at h'
    exact h'.symm
  have hpart1 : ∀ n m : ℕ, 0 < n → 0 < m →
      M.conjExp (M.ditPow (M.dotPow c n) m) (M.dotInv c) = M.ditPow (M.dotPow c m) n := by
    intro n m hn hm
    set cnm := M.ditPow (M.dotPow c n) m
    have hcnm_pow : M.dotPow cnm m = M.dotPow c n := (hpow m hm _).1
    have h1 := (M.conjExp_spec hB hSmall7 hci0 hci1).1 cnm
    rw [M.dotInv_dotInv hAD c] at h1
    rw [h1]
    -- Show c⁻¹ · cnm⁻¹ = (c^{-(m+n)})^{\circ m}
    have hcnm_inv_pow : M.dotPow (M.dotInv cnm) m = M.dotPow (M.dotInv c) n := by
      rw [← M.dotInv_dotPow hAD, hcnm_pow, M.dotInv_dotPow hAD]
    have hcomm_ci : M.dot (M.dotInv c) (M.dotInv cnm) = M.dot (M.dotInv cnm) (M.dotInv c) := by
      have hc_comm := hcomm_of_pow m hm (M.dotInv cnm) n (Or.inr hcnm_inv_pow)
      apply M.dot_left_cancel hc0
      apply M.dot_right_cancel hc0
      simp only [hAD.dot_assoc]
      rw [M.dotInv_dot hAD hc0, hmul1r, ← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0,
        hmul1l, hc_comm]
    have hprod_pow : M.dotPow (M.dot (M.dotInv c) (M.dotInv cnm)) m =
        M.dotPow (M.dotInv c) (m + n) := by
      rw [M.dotPow_dot_comm hAD hcomm_ci m, hcnm_inv_pow, M.dotPow_add hAD]
    have hprod_eq : M.dot (M.dotInv c) (M.dotInv cnm) =
        M.ditPow (M.dotPow (M.dotInv c) (m + n)) m :=
      ((hpow m hm (M.dot (M.dotInv c) (M.dotInv cnm))).2).symm.trans (by rw [hprod_pow])
    rw [hprod_eq]
    -- Show (c^{-(m+n)})^{\circ m} ∘ c = (c^{m+n})^{\circ n}
    have hmn_pos : 0 < m + n := Nat.add_pos_left hm n
    have hc_eq : c = M.ditPow (M.dotPow c (m + n)) (m + n) := (hpow (m + n) hmn_pos c).2.symm
    have hdit_eq : M.dit (M.ditPow (M.dotPow (M.dotInv c) (m + n)) m) c =
        M.ditPow (M.dotPow c (m + n)) n := by
      conv_lhs => arg 3; rw [hc_eq, M.ditPow_add hADit _ m n]
      rw [← hADit]
      have h0 : M.dotPow c (m + n) ≠ M.zero := M.dotPow_ne_zero hc0 (m + n)
      have h1' : M.dotPow c (m + n) ≠ M.one := hTF c hc1 (m + n) hmn_pos
      have hdit0 := (hdit_inv (M.dotPow c (m + n)) h0 h1').2
      rw [M.dotInv_dotPow hAD c (m + n)] at hdit0
      have hcancel_j : ∀ j : ℕ,
          M.dit (M.ditPow (M.dotPow (M.dotInv c) (m + n)) j)
            (M.ditPow (M.dotPow c (m + n)) j) = M.zero := by
        intro j
        induction j with
        | zero => rw [M.ditPow_zero, M.ditPow_zero, M.dit_zero_left]
        | succ j' ihj =>
            have hcomm_j : M.dit (M.dotPow c (m + n)) (M.ditPow (M.dotPow c (m + n)) j') =
                M.ditPow (M.dotPow c (m + n)) (j' + 1) := by
              have h' := M.ditPow_add hADit (M.dotPow c (m + n)) 1 j'
              rw [Nat.add_comm 1 j', M.ditPow_one] at h'
              exact h'.symm
            rw [M.ditPow_succ, ← hcomm_j, hADit, ← hADit (M.dotPow (M.dotInv c) (m + n)),
              hdit0, M.dit_zero_left, ihj]
      rw [hcancel_j m, M.dit_zero_left]
    rw [hdit_eq]
    -- Show c⁻¹ · (c^{m+n})^{\circ n} = (c^m)^{\circ n}
    set w := M.ditPow (M.dotPow c (m + n)) n
    have hwn : M.dotPow w n = M.dotPow c (m + n) := (hpow n hn _).1
    have hcomm_w : M.dot (M.dotInv c) w = M.dot w (M.dotInv c) := by
      have hc_comm := hcomm_of_pow n hn w (m + n) (Or.inl hwn)
      apply M.dot_left_cancel hc0
      apply M.dot_right_cancel hc0
      simp only [hAD.dot_assoc]
      rw [M.dotInv_dot hAD hc0, hmul1r, ← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0,
        hmul1l, hc_comm]
    have hciw_pow : M.dotPow (M.dot (M.dotInv c) w) n = M.dotPow c m := by
      rw [M.dotPow_dot_comm hAD hcomm_w n, hwn, Nat.add_comm m n, M.dotPow_add hAD c n m,
        ← hAD.dot_assoc, ← M.dotPow_dot_comm hAD (by rw [M.dotInv_dot hAD hc0,
          M.dot_dotInv hc0]) n, M.dotInv_dot hAD hc0, M.dotPow_one_base, hmul1l]
    rw [← (hpow n hn (M.dot (M.dotInv c) w)).2, hciw_pow]
  refine ⟨fun n m hn hm hnm => ?_, ?_⟩
  · set cnm := M.ditPow (M.dotPow c n) m
    set cmn := M.ditPow (M.dotPow c m) n
    have h_ci : M.conjExp cnm (M.dotInv c) = cmn := hpart1 n m hn hm
    have h_c : M.conjExp cnm c = cmn := by
      have h' := (M.conjExp_spec hB hSmall7 hci0 hci1).2.2.1 cmn |>.1
      rw [M.dotInv_dotInv hAD c, hpart1 m n hm hn] at h'
      exact h'
    have hne : cmn ≠ cnm := by
      intro heq
      have h1 : M.dotPow cmn (n * m) = M.dotPow cnm (n * m) := congrArg (fun u => M.dotPow u _) heq
      rw [← M.dotPow_mul hAD cmn n m, (hpow n hn _).1, M.dotPow_mul hAD c m m,
        Nat.mul_comm n m, ← M.dotPow_mul hAD cnm m n, (hpow m hm _).1,
        M.dotPow_mul hAD c n n] at h1
      have hsq : m * m = n * n := hpow_inj h1
      exact hnm (by nlinarith)
    have hcnm0 : cnm ≠ M.zero := by
      intro h0
      have h1 : M.dotPow cnm m = M.dotPow c n := (hpow m hm (M.dotPow c n)).1
      rw [h0, M.dotPow_zero_base hm] at h1
      exact M.dotPow_ne_zero hc0 n h1.symm
    have hcnm1 : cnm ≠ M.one := by
      intro h1'
      have h1 : M.dotPow cnm m = M.dotPow c n := (hpow m hm (M.dotPow c n)).1
      rw [h1', M.dotPow_one_base] at h1
      exact hTF c hc1 n hn h1.symm
    have hplus : M.plus cnm c = M.plus c cmn := by
      rw [← h_ci]
      exact (M.conjExp_spec hB hSmall7 hc0 hc1).2.2.2.1 cnm hcnm0 hcnm1
    exact ⟨h_ci, h_c, hne, hplus⟩
  · intro heq
    have hsq : M.dotPow c 2 = M.ditPow c 2 := by
      change M.dot (M.dot M.one c) c = M.dit (M.dit M.zero c) c
      rw [hmul1l, M.dit_zero_left]
      exact heq
    have h4 : M.dotPow c 4 = c := by
      calc M.dotPow c 4 = M.dotPow (M.dotPow c 2) 2 := (M.dotPow_mul hAD c 2 2).symm
        _ = M.dotPow (M.ditPow c 2) 2 := by rw [hsq]
        _ = c := (hpow 2 (by omega) c).1
    have h3 : M.dotPow c 3 = M.one := by
      apply M.dot_right_cancel hc0
      rw [← M.dotPow_succ, h4, hmul1l]
    exact hTF c hc1 3 (by omega) h3

end Powers

end Liner
