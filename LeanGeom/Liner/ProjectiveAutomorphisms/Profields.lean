import LeanGeom.Liner.Proscalars

/-!
# Procorps and Profields (§25.1)

Formalization of Chapter 25, Section 25.1:
- `Procorps` and `Profield` (Def 25.1.1, with `∞ * ∞ = ∞` included in axiom (9))
- `proscalarProfield` (Ex 25.1.2)
- `ProjExt` and `projExtProcorps` / `projExtProfield` (Ex 25.1.3)
- `procorpsDivisionRing` and `procorpsEquivProjExt` (Thm 25.1.4, Claims 25.1.5–25.1.18)
- `procorps_add_unique` (Thm 25.1.22)
-/

namespace Liner

/-- A procorps (Def 25.1.1). Includes `infty_mul_infty : infty * infty = infty` in axiom (9),
which is used in Claim 25.1.12. -/
class Procorps (F : Type u) extends Add F, Mul F, Zero F, One F where
  infty : F
  zero_ne_one : (0 : F) ≠ 1
  zero_ne_infty : (0 : F) ≠ infty
  one_ne_infty : (1 : F) ≠ infty
  add_assoc' : ∀ x y z : F, y ≠ infty → x + (y + z) = (x + y) + z
  add_zero : ∀ x : F, x + 0 = x
  zero_add : ∀ x : F, 0 + x = x
  exists_add_inv : ∀ x : F, ∃ y : F, x + y = 0 ∧ y + x = 0
  mul_assoc' : ∀ x y z : F, y ≠ 0 → y ≠ infty → x * (y * z) = (x * y) * z
  mul_one : ∀ x : F, x * 1 = x
  one_mul : ∀ x : F, 1 * x = x
  exists_mul_inv : ∀ x : F, ∃ y : F, x * y = 1 ∧ y * x = 1
  left_distrib' : ∀ a x y : F, a ≠ 0 → a ≠ infty → a * (x + y) = a * x + a * y
  right_distrib' : ∀ x y b : F, b ≠ 0 → b ≠ infty → (x + y) * b = x * b + y * b
  zero_mul_zero : (0 : F) * 0 = 0
  one_add_infty : (1 : F) + infty = infty
  infty_add_one : infty + (1 : F) = infty
  infty_mul_infty : infty * infty = infty

/-- A profield is a commutative procorps (Def 25.1.1). -/
class Profield (F : Type u) extends Procorps F where
  mul_comm : ∀ x y : F, x * y = y * x

namespace Procorps

variable {F : Type u} [Procorps F]

/-- Claim 25.1.5: Left additive cancellation for `x ≠ ∞`. -/
lemma add_left_cancel {x y z : F} (hx : x ≠ infty) (h : x + y = x + z) : y = z := by
  obtain ⟨x', _, hx'⟩ := exists_add_inv x
  calc y = 0 + y := (zero_add y).symm
    _ = (x' + x) + y := by rw [hx']
    _ = x' + (x + y) := (add_assoc' x' x y hx).symm
    _ = x' + (x + z) := by rw [h]
    _ = (x' + x) + z := add_assoc' x' x z hx
    _ = 0 + z := by rw [hx']
    _ = z := zero_add z

/-- Claim 25.1.6: Right additive cancellation for `z ≠ ∞`. -/
lemma add_right_cancel {x y z : F} (hz : z ≠ infty) (h : x + z = y + z) : x = y := by
  obtain ⟨z', hz', _⟩ := exists_add_inv z
  calc x = x + 0 := (add_zero x).symm
    _ = x + (z + z') := by rw [hz']
    _ = (x + z) + z' := add_assoc' x z z' hz
    _ = (y + z) + z' := by rw [h]
    _ = y + (z + z') := (add_assoc' y z z' hz).symm
    _ = y + 0 := by rw [hz']
    _ = y := add_zero y

/-- Claim 25.1.7: An additive idempotent is `0` or `∞`. -/
lemma eq_zero_or_infty_of_add_self {x : F} (h : x + x = x) : x = 0 ∨ x = infty := by
  by_cases hx : x = infty
  · exact Or.inr hx
  · left
    apply add_left_cancel hx
    rw [h, add_zero]

/-- Claim 25.1.8: For `x ≠ ∞`, `x * 0` and `0 * x` lie in `{0, ∞}`. -/
lemma mul_zero_eq_zero_or_infty {x : F} (hx : x ≠ infty) :
    (x * 0 = 0 ∨ x * 0 = infty) ∧ (0 * x = 0 ∨ 0 * x = infty) := by
  by_cases hx0 : x = 0
  · subst hx0; exact ⟨Or.inl zero_mul_zero, Or.inl zero_mul_zero⟩
  · constructor
    · apply eq_zero_or_infty_of_add_self
      calc x * 0 + x * 0 = x * (0 + 0) := (left_distrib' x 0 0 hx0 hx).symm
        _ = x * 0 := by rw [add_zero]
    · apply eq_zero_or_infty_of_add_self
      calc 0 * x + 0 * x = (0 + 0) * x := (right_distrib' 0 0 x hx0 hx).symm
        _ = 0 * x := by rw [add_zero]

/-- Claim 25.1.9: `0 * ∞ = 1 = ∞ * 0`. -/
lemma zero_mul_infty : (0 : F) * infty = 1 := by
  obtain ⟨x, hx, _⟩ := exists_mul_inv (0 : F)
  by_cases hxi : x = infty
  · rwa [← hxi]
  · rcases (mul_zero_eq_zero_or_infty hxi).2 with h0 | h0
    · exact absurd (hx.symm.trans h0) zero_ne_one.symm
    · exact absurd (hx.symm.trans h0) one_ne_infty

lemma infty_mul_zero : (infty : F) * 0 = 1 := by
  obtain ⟨x, _, hx⟩ := exists_mul_inv (0 : F)
  by_cases hxi : x = infty
  · rwa [← hxi]
  · rcases (mul_zero_eq_zero_or_infty hxi).1 with h0 | h0
    · exact absurd (hx.symm.trans h0) zero_ne_one.symm
    · exact absurd (hx.symm.trans h0) one_ne_infty

/-- Claim 25.1.10 (left): If `a ≠ 0, ∞` and `a * 0 = ∞`, then `a * ∞ ≠ 1`. -/
lemma mul_infty_ne_one_of_mul_zero_eq_infty {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty)
    (h : a * 0 = infty) : a * infty ≠ 1 := by
  intro h1
  have : (1 : F) = infty := by
    calc (1 : F) = a * infty := h1.symm
      _ = a * (0 + infty) := by rw [zero_add]
      _ = a * 0 + a * infty := left_distrib' a 0 infty ha0 hai
      _ = infty + 1 := by rw [h, h1]
      _ = infty := infty_add_one
  exact one_ne_infty this

/-- Claim 25.1.10 (right): If `a ≠ 0, ∞` and `0 * a = ∞`, then `∞ * a ≠ 1`. -/
lemma infty_mul_ne_one_of_zero_mul_eq_infty {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty)
    (h : 0 * a = infty) : infty * a ≠ 1 := by
  intro h1
  have : (1 : F) = infty := by
    calc (1 : F) = infty * a := h1.symm
      _ = (infty + 0) * a := by rw [add_zero]
      _ = infty * a + 0 * a := right_distrib' infty 0 a ha0 hai
      _ = 1 + infty := by rw [h, h1]
      _ = infty := one_add_infty
  exact one_ne_infty this

/-- Claim 25.1.11 (left): For `a ≠ ∞`, `a * 0 = 0`. -/
lemma mul_zero {a : F} (ha : a ≠ infty) : a * 0 = 0 := by
  by_contra hne
  have ha0i : a * 0 = infty := (mul_zero_eq_zero_or_infty ha).1.resolve_left hne
  have ha0 : a ≠ 0 := by intro h; subst h; exact zero_ne_infty (zero_mul_zero.symm.trans ha0i)
  obtain ⟨b, hab, hba⟩ := exists_mul_inv a
  have hb0 : b ≠ 0 := by
    intro h; subst h; exact one_ne_infty (hab.symm.trans ha0i)
  have hbi : b ≠ infty := by
    intro h; subst h; exact mul_infty_ne_one_of_mul_zero_eq_infty ha0 ha ha0i hab
  have hbinf : b * infty = 0 := by
    calc b * infty = b * (a * 0) := by rw [ha0i]
      _ = (b * a) * 0 := mul_assoc' b a 0 ha0 ha
      _ = 1 * 0 := by rw [hba]
      _ = 0 := one_mul 0
  have hb00 : b * 0 = 0 := by
    have : b * 0 + 0 = 0 := by
      calc b * 0 + 0 = b * 0 + b * infty := by rw [hbinf]
        _ = b * (0 + infty) := (left_distrib' b 0 infty hb0 hbi).symm
        _ = b * infty := by rw [zero_add]
        _ = 0 := hbinf
    rwa [add_zero] at this
  have : (infty : F) = 0 := by
    calc (infty : F) = a * 0 := ha0i.symm
      _ = a * (b * 0) := by rw [hb00]
      _ = (a * b) * 0 := mul_assoc' a b 0 hb0 hbi
      _ = 1 * 0 := by rw [hab]
      _ = 0 := one_mul 0
  exact zero_ne_infty this.symm

/-- Claim 25.1.11 (right): For `a ≠ ∞`, `0 * a = 0`. -/
lemma zero_mul {a : F} (ha : a ≠ infty) : 0 * a = 0 := by
  by_contra hne
  have h0ai : 0 * a = infty := (mul_zero_eq_zero_or_infty ha).2.resolve_left hne
  have ha0 : a ≠ 0 := by intro h; subst h; exact zero_ne_infty (zero_mul_zero.symm.trans h0ai)
  obtain ⟨b, hab, hba⟩ := exists_mul_inv a
  have hb0 : b ≠ 0 := by
    intro h; subst h; exact one_ne_infty (hba.symm.trans h0ai)
  have hbi : b ≠ infty := by
    intro h; subst h; exact infty_mul_ne_one_of_zero_mul_eq_infty ha0 ha h0ai hba
  have hinfb : infty * b = 0 := by
    calc infty * b = (0 * a) * b := by rw [h0ai]
      _ = 0 * (a * b) := (mul_assoc' 0 a b ha0 ha).symm
      _ = 0 * 1 := by rw [hab]
      _ = 0 := mul_one 0
  have h0b0 : 0 * b = 0 := by
    have : 0 + 0 * b = 0 := by
      calc 0 + 0 * b = infty * b + 0 * b := by rw [hinfb]
        _ = (infty + 0) * b := (right_distrib' infty 0 b hb0 hbi).symm
        _ = infty * b := by rw [add_zero]
        _ = 0 := hinfb
    rwa [zero_add] at this
  have : (infty : F) = 0 := by
    calc (infty : F) = 0 * a := h0ai.symm
      _ = (0 * b) * a := by rw [h0b0]
      _ = 0 * (b * a) := (mul_assoc' 0 b a hb0 hbi).symm
      _ = 0 * 1 := by rw [hba]
      _ = 0 := mul_one 0
  exact zero_ne_infty this.symm

/-- Claim 25.1.12: `a = 0 ↔ a * ∞ = 1 ∨ ∞ * a = 1`. -/
lemma eq_zero_iff_mul_infty_eq_one {a : F} : a = 0 ↔ a * infty = 1 ∨ infty * a = 1 := by
  constructor
  · rintro rfl; exact Or.inl zero_mul_infty
  · rintro (h | h)
    · have hai : a ≠ infty := by
        intro ha; subst ha; exact one_ne_infty (h.symm.trans infty_mul_infty)
      by_contra ha0
      have : (0 : F) = 1 := by
        calc (0 : F) = 0 * 1 := (mul_one 0).symm
          _ = 0 * (a * infty) := by rw [h]
          _ = (0 * a) * infty := mul_assoc' 0 a infty ha0 hai
          _ = 0 * infty := by rw [zero_mul hai]
          _ = 1 := zero_mul_infty
      exact zero_ne_one this
    · have hai : a ≠ infty := by
        intro ha; subst ha; exact one_ne_infty (h.symm.trans infty_mul_infty)
      by_contra ha0
      have : (0 : F) = 1 := by
        calc (0 : F) = 1 * 0 := (one_mul 0).symm
          _ = (infty * a) * 0 := by rw [h]
          _ = infty * (a * 0) := (mul_assoc' infty a 0 ha0 hai).symm
          _ = infty * 0 := by rw [mul_zero hai]
          _ = 1 := infty_mul_zero
      exact zero_ne_one this

/-- Claim 25.1.13 (left): For `a ≠ 0, ∞`, `a * ∞ = ∞`. -/
lemma mul_infty {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty) : a * infty = infty := by
  by_contra hbi
  set b := a * infty
  obtain ⟨c, hbc, hcb⟩ := exists_mul_inv b
  have hc0 : c ≠ 0 := by
    intro hc; subst hc; exact zero_ne_one ((zero_mul hbi).symm.trans hcb)
  have hci : c ≠ infty := by
    intro hc; subst hc
    have hb0 : b = 0 := eq_zero_iff_mul_infty_eq_one.mpr (Or.inr hcb)
    have : (0 : F) = 1 := by
      calc (0 : F) = 0 * 0 := zero_mul_zero.symm
        _ = 0 * (a * infty) := by rw [← hb0]
        _ = (0 * a) * infty := mul_assoc' 0 a infty ha0 hai
        _ = 0 * infty := by rw [zero_mul hai]
        _ = 1 := zero_mul_infty
    exact zero_ne_one this
  have hca : c * a = 0 := by
    apply eq_zero_iff_mul_infty_eq_one.mpr
    left
    calc (c * a) * infty = c * (a * infty) := (mul_assoc' c a infty ha0 hai).symm
      _ = 1 := hcb
  have : a = 0 := by
    calc a = 1 * a := (one_mul a).symm
      _ = (b * c) * a := by rw [hbc]
      _ = b * (c * a) := (mul_assoc' b c a hc0 hci).symm
      _ = b * 0 := by rw [hca]
      _ = 0 := mul_zero hbi
  exact ha0 this

/-- Claim 25.1.13 (right): For `a ≠ 0, ∞`, `∞ * a = ∞`. -/
lemma infty_mul {a : F} (ha0 : a ≠ 0) (hai : a ≠ infty) : infty * a = infty := by
  by_contra hbi
  set b := infty * a
  obtain ⟨c, hbc, hcb⟩ := exists_mul_inv b
  have hc0 : c ≠ 0 := by
    intro hc; subst hc; exact zero_ne_one ((mul_zero hbi).symm.trans hbc)
  have hci : c ≠ infty := by
    intro hc; subst hc
    have hb0 : b = 0 := eq_zero_iff_mul_infty_eq_one.mpr (Or.inl hbc)
    have : (0 : F) = 1 := by
      calc (0 : F) = 0 * 0 := zero_mul_zero.symm
        _ = (infty * a) * 0 := by rw [← hb0]
        _ = infty * (a * 0) := (mul_assoc' infty a 0 ha0 hai).symm
        _ = infty * 0 := by rw [mul_zero hai]
        _ = 1 := infty_mul_zero
    exact zero_ne_one this
  have hac : a * c = 0 := by
    apply eq_zero_iff_mul_infty_eq_one.mpr
    right
    calc infty * (a * c) = (infty * a) * c := mul_assoc' infty a c ha0 hai
      _ = 1 := hbc
  have : a = 0 := by
    calc a = a * 1 := (mul_one a).symm
      _ = a * (c * b) := by rw [hcb]
      _ = (a * c) * b := mul_assoc' a c b hc0 hci
      _ = 0 * b := by rw [hac]
      _ = 0 := zero_mul hbi
  exact ha0 this

/-- Claim 25.1.14: Finite elements are closed under multiplication. -/
lemma mul_ne_infty {x y : F} (hx : x ≠ infty) (hy : y ≠ infty) : x * y ≠ infty := by
  intro hxy
  have hx0 : x ≠ 0 := by intro h; subst h; exact zero_ne_infty ((zero_mul hy).symm.trans hxy)
  obtain ⟨z, _, hzx⟩ := exists_mul_inv x
  have hz0 : z ≠ 0 := by intro h; subst h; exact zero_ne_one ((zero_mul hx).symm.trans hzx)
  have hzi : z ≠ infty := by
    intro h; subst h; exact one_ne_infty (hzx.symm.trans (infty_mul hx0 hx))
  have : y = infty := by
    calc y = 1 * y := (one_mul y).symm
      _ = (z * x) * y := by rw [hzx]
      _ = z * (x * y) := (mul_assoc' z x y hx0 hx).symm
      _ = z * infty := by rw [hxy]
      _ = infty := mul_infty hz0 hzi
  exact hy this

/-- Claim 25.1.15 (left): For `x ≠ ∞`, `x + ∞ = ∞`. -/
lemma add_infty {x : F} (hx : x ≠ infty) : x + infty = infty := by
  by_cases hx0 : x = 0
  · subst hx0; exact zero_add infty
  · calc x + infty = x * 1 + x * infty := by rw [mul_one, mul_infty hx0 hx]
      _ = x * (1 + infty) := (left_distrib' x 1 infty hx0 hx).symm
      _ = x * infty := by rw [one_add_infty]
      _ = infty := mul_infty hx0 hx

/-- Claim 25.1.15 (right): For `x ≠ ∞`, `∞ + x = ∞`. -/
lemma infty_add {x : F} (hx : x ≠ infty) : infty + x = infty := by
  by_cases hx0 : x = 0
  · subst hx0; exact add_zero infty
  · calc infty + x = infty * x + 1 * x := by rw [one_mul, infty_mul hx0 hx]
      _ = (infty + 1) * x := (right_distrib' infty 1 x hx0 hx).symm
      _ = infty * x := by rw [infty_add_one]
      _ = infty := infty_mul hx0 hx

/-- Claim 25.1.16: `∞ + ∞ = 0`. -/
lemma infty_add_infty : (infty : F) + infty = 0 := by
  obtain ⟨x, hx, _⟩ := exists_add_inv (infty : F)
  by_cases hxi : x = infty
  · subst hxi; exact hx
  · exact absurd (hx.symm.trans (infty_add hxi)) zero_ne_infty

/-- Claim 25.1.17: Finite elements are closed under addition. -/
lemma add_ne_infty {x y : F} (hx : x ≠ infty) (hy : y ≠ infty) : x + y ≠ infty := by
  intro hxy
  obtain ⟨z, hyz, _⟩ := exists_add_inv y
  have hzi : z ≠ infty := by
    intro hz; subst hz; exact zero_ne_infty (hyz.symm.trans (add_infty hy))
  have : x = infty := by
    calc x = x + 0 := (add_zero x).symm
      _ = x + (y + z) := by rw [hyz]
      _ = (x + y) + z := add_assoc' x y z hy
      _ = infty + z := by rw [hxy]
      _ = infty := infty_add hzi
  exact hx this

/-- Claim 25.1.18: Addition in a procorps is commutative. -/
lemma add_comm (x y : F) : x + y = y + x := by
  by_cases hxi : x = infty
  · subst hxi
    by_cases hyi : y = infty
    · subst hyi; rfl
    · rw [infty_add hyi, add_infty hyi]
  · by_cases hyi : y = infty
    · subst hyi; rw [add_infty hxi, infty_add hxi]
    · by_cases hxy0 : x + y = 0
      · obtain ⟨x', hxx', hx'x⟩ := exists_add_inv x
        have hyx' : y = x' := add_left_cancel hxi (hxy0.trans hxx'.symm)
        rw [hxy0, hyx', hx'x]
      · have hxyi : x + y ≠ infty := add_ne_infty hxi hyi
        have h11i : (1 : F) + 1 ≠ infty := add_ne_infty one_ne_infty one_ne_infty
        have hlhs : (1 + 1) * (x + y) = x + ((y + x) + y) := by
          calc (1 + 1) * (x + y) = 1 * (x + y) + 1 * (x + y) :=
                right_distrib' 1 1 (x + y) hxy0 hxyi
            _ = (x + y) + (x + y) := by rw [one_mul]
            _ = x + (y + (x + y)) := (add_assoc' x y (x + y) hyi).symm
            _ = x + ((y + x) + y) := by rw [add_assoc' y x y hxi]
        have hrhs : (1 + 1) * (x + y) = x + ((x + y) + y) := by
          have hdist : (1 + 1) * (x + y) = (1 + 1) * x + (1 + 1) * y := by
            by_cases h110 : (1 : F) + 1 = 0
            · rw [h110, zero_mul hxyi, zero_mul hxi, zero_mul hyi, add_zero]
            · exact left_distrib' (1 + 1) x y h110 h11i
          have h11x : (1 + 1) * x = x + x := by
            by_cases hx0 : x = 0
            · subst hx0; rw [mul_zero h11i, add_zero]
            · rw [right_distrib' 1 1 x hx0 hxi, one_mul]
          have h11y : (1 + 1) * y = y + y := by
            by_cases hy0 : y = 0
            · subst hy0; rw [mul_zero h11i, add_zero]
            · rw [right_distrib' 1 1 y hy0 hyi, one_mul]
          calc (1 + 1) * (x + y) = (1 + 1) * x + (1 + 1) * y := hdist
            _ = (x + x) + (y + y) := by rw [h11x, h11y]
            _ = x + (x + (y + y)) := (add_assoc' x x (y + y) hxi).symm
            _ = x + ((x + y) + y) := by rw [add_assoc' x y y hyi]
        have heq : (y + x) + y = (x + y) + y := add_left_cancel hxi (hlhs.symm.trans hrhs)
        exact (add_right_cancel hyi heq).symm

/-- Finite part `F \ {∞}` of a procorps. -/
abbrev FinitePart (F : Type u) [Procorps F] := {x : F // x ≠ infty}

/-- Theorem 25.1.4 (part 1): `F \ {∞}` is a corps (`DivisionRing`). -/
@[instance_reducible]
noncomputable def divisionRing (F : Type u) [Procorps F] : DivisionRing (FinitePart F) :=
  letI : Zero (FinitePart F) := ⟨⟨0, zero_ne_infty⟩⟩
  letI : One (FinitePart F) := ⟨⟨1, one_ne_infty⟩⟩
  letI : Add (FinitePart F) := ⟨fun a b => ⟨a.1 + b.1, add_ne_infty a.2 b.2⟩⟩
  letI : Mul (FinitePart F) := ⟨fun a b => ⟨a.1 * b.1, mul_ne_infty a.2 b.2⟩⟩
  letI := Classical.decEq F
  letI : Neg (FinitePart F) := ⟨fun a =>
    let y := Classical.choose (exists_add_inv a.1)
    have hy : a.1 + y = 0 ∧ y + a.1 = 0 := Classical.choose_spec (exists_add_inv a.1)
    ⟨y, fun h => zero_ne_infty (hy.1.symm.trans (by rw [h]; exact add_infty a.2))⟩⟩
  letI : Inv (FinitePart F) := ⟨fun a =>
    if ha0 : a.1 = 0 then ⟨0, zero_ne_infty⟩
    else
      let y := Classical.choose (exists_mul_inv a.1)
      have hy : a.1 * y = 1 ∧ y * a.1 = 1 := Classical.choose_spec (exists_mul_inv a.1)
      ⟨y, fun h => one_ne_infty (hy.1.symm.trans (by rw [h]; exact mul_infty ha0 a.2))⟩⟩
  { add := (· + ·)
    add_assoc := fun a b c => Subtype.ext (add_assoc' a.1 b.1 c.1 b.2).symm
    zero := 0
    zero_add := fun a => Subtype.ext (zero_add a.1)
    add_zero := fun a => Subtype.ext (add_zero a.1)
    nsmul := nsmulRec
    neg := (- ·)
    zsmul := zsmulRec
    neg_add_cancel := fun a => Subtype.ext (Classical.choose_spec (exists_add_inv a.1)).2
    add_comm := fun a b => Subtype.ext (add_comm a.1 b.1)
    mul := (· * ·)
    mul_assoc := fun a b c => by
      apply Subtype.ext
      by_cases hb0 : b.1 = 0
      · change a.1 * b.1 * c.1 = a.1 * (b.1 * c.1)
        rw [hb0, mul_zero a.2, zero_mul c.2, mul_zero a.2]
      · exact (mul_assoc' a.1 b.1 c.1 hb0 b.2).symm
    one := 1
    one_mul := fun a => Subtype.ext (one_mul a.1)
    mul_one := fun a => Subtype.ext (mul_one a.1)
    left_distrib := fun a b c => by
      apply Subtype.ext
      by_cases ha0 : a.1 = 0
      · change a.1 * (b.1 + c.1) = a.1 * b.1 + a.1 * c.1
        rw [ha0, zero_mul (add_ne_infty b.2 c.2), zero_mul b.2, zero_mul c.2, add_zero]
      · exact left_distrib' a.1 b.1 c.1 ha0 a.2
    right_distrib := fun a b c => by
      apply Subtype.ext
      by_cases hc0 : c.1 = 0
      · change (a.1 + b.1) * c.1 = a.1 * c.1 + b.1 * c.1
        rw [hc0, mul_zero (add_ne_infty a.2 b.2), mul_zero a.2, mul_zero b.2, add_zero]
      · exact right_distrib' a.1 b.1 c.1 hc0 c.2
    zero_mul := fun a => Subtype.ext (zero_mul a.2)
    mul_zero := fun a => Subtype.ext (mul_zero a.2)
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
    inv := (·⁻¹)
    inv_zero := dite_eq_left rfl
    mul_inv_cancel := fun a ha => by
      apply Subtype.ext
      have ha0 : a.1 ≠ 0 := fun h => ha (Subtype.ext h)
      have hinv : (a⁻¹).1 = Classical.choose (exists_mul_inv a.1) := by
        change (if h : a.1 = 0 then _ else _ : FinitePart F).1 = _
        rw [dite_eq_right ha0]
      change a.1 * (a⁻¹).1 = 1
      rw [hinv]
      exact (Classical.choose_spec (exists_mul_inv a.1)).1
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- For a profield, `F \ {∞}` is a `Field`. -/
@[instance_reducible]
noncomputable def field (F : Type u) [Profield F] : Field (FinitePart F) :=
  { divisionRing F with
    mul_comm := fun a b => Subtype.ext (Profield.mul_comm a.1 b.1) }

end Procorps

/-- Projective `∞`-extension of a type `K` (Exercise 25.1.3): `none` is `∞`, `some x` is `x`. -/
abbrev ProjExt (K : Type u) := Option K

/-- Addition on `ProjExt K`. -/
def projExtAdd {K : Type u} [Add K] [Zero K] : ProjExt K → ProjExt K → ProjExt K
  | none, none => some 0
  | none, some _ => none
  | some _, none => none
  | some a, some b => some (a + b)

/-- Multiplication on `ProjExt K`. -/
noncomputable def projExtMul {K : Type u} [Mul K] [Zero K] [One K] :
    ProjExt K → ProjExt K → ProjExt K
  | none, none => none
  | none, some b => by classical exact if b = 0 then some 1 else none
  | some a, none => by classical exact if a = 0 then some 1 else none
  | some a, some b => some (a * b)

/-- Exercise 25.1.3 (part 1): The projective `∞`-extension of a corps (`DivisionRing`)
is a procorps. -/
@[instance_reducible]
noncomputable def projExtProcorps (K : Type u) [DivisionRing K] : Procorps (ProjExt K) where
  zero := some 0
  one := some 1
  infty := none
  add := projExtAdd
  mul := projExtMul
  zero_ne_one := by change (some (0 : K)) ≠ some 1; simp
  zero_ne_infty := by change (some (0 : K)) ≠ none; simp
  one_ne_infty := by change (some (1 : K)) ≠ none; simp
  add_assoc' x y z hy := by
    change projExtAdd x (projExtAdd y z) = projExtAdd (projExtAdd x y) z
    have hy' : y ≠ none := hy
    cases x <;> cases y <;> cases z
    · exact absurd rfl hy'
    · exact absurd rfl hy'
    · rfl
    · rfl
    · exact absurd rfl hy'
    · exact absurd rfl hy'
    · rfl
    · simp [projExtAdd, add_assoc]
  add_zero x := by
    change projExtAdd x (some 0) = x
    cases x <;> simp [projExtAdd]
  zero_add x := by
    change projExtAdd (some 0) x = x
    cases x <;> simp [projExtAdd]
  exists_add_inv x := by
    cases x with
    | none => exact ⟨none, rfl, rfl⟩
    | some a =>
      refine ⟨some (-a), ?_, ?_⟩
      · change projExtAdd (some a) (some (-a)) = some 0; simp [projExtAdd]
      · change projExtAdd (some (-a)) (some a) = some 0; simp [projExtAdd]
  mul_assoc' x y z hy0 hyi := by
    change projExtMul x (projExtMul y z) = projExtMul (projExtMul x y) z
    have hy0' : y ≠ some 0 := hy0
    have hyi' : y ≠ none := hyi
    cases y with
    | none => exact absurd rfl hyi'
    | some b =>
      have hb0 : b ≠ 0 := fun h => hy0' (by rw [h])
      cases x <;> cases z
      · simp [projExtMul, hb0]
      · rename_i c
        by_cases hc0 : c = 0
        · subst hc0; simp [projExtMul, hb0]
        · simp [projExtMul, hb0, hc0, mul_ne_zero hb0 hc0]
      · rename_i a
        by_cases ha0 : a = 0
        · subst ha0; simp [projExtMul, hb0]
        · simp [projExtMul, hb0, ha0, mul_ne_zero ha0 hb0]
      · simp [projExtMul, mul_assoc]
  mul_one x := by
    change projExtMul x (some 1) = x
    cases x <;> simp [projExtMul]
  one_mul x := by
    change projExtMul (some 1) x = x
    cases x <;> simp [projExtMul]
  exists_mul_inv x := by
    cases x with
    | none =>
      refine ⟨some 0, ?_, ?_⟩
      · change projExtMul none (some 0) = some 1; simp [projExtMul]
      · change projExtMul (some 0) none = some 1; simp [projExtMul]
    | some a =>
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨none, ?_, ?_⟩
        · change projExtMul (some 0) none = some 1; simp [projExtMul]
        · change projExtMul none (some 0) = some 1; simp [projExtMul]
      · refine ⟨some a⁻¹, ?_, ?_⟩
        · change projExtMul (some a) (some a⁻¹) = some 1
          simp [projExtMul, mul_inv_cancel₀ ha0]
        · change projExtMul (some a⁻¹) (some a) = some 1
          simp [projExtMul, inv_mul_cancel₀ ha0]
  left_distrib' a x y ha0 hai := by
    change projExtMul a (projExtAdd x y) = projExtAdd (projExtMul a x) (projExtMul a y)
    have ha0' : a ≠ some 0 := ha0
    have hai' : a ≠ none := hai
    cases a with
    | none => exact absurd rfl hai'
    | some a =>
      have ha : a ≠ 0 := fun h => ha0' (by rw [h])
      cases x <;> cases y <;> simp [projExtAdd, projExtMul, ha, mul_add]
  right_distrib' x y b hb0 hbi := by
    change projExtMul (projExtAdd x y) b = projExtAdd (projExtMul x b) (projExtMul y b)
    have hb0' : b ≠ some 0 := hb0
    have hbi' : b ≠ none := hbi
    cases b with
    | none => exact absurd rfl hbi'
    | some b =>
      have hb : b ≠ 0 := fun h => hb0' (by rw [h])
      cases x <;> cases y <;> simp [projExtAdd, projExtMul, hb, add_mul]
  zero_mul_zero := by change projExtMul (some (0 : K)) (some 0) = some 0; simp [projExtMul]
  one_add_infty := rfl
  infty_add_one := rfl
  infty_mul_infty := rfl

/-- Exercise 25.1.3 (part 2): The projective `∞`-extension of a `Field` is a profield. -/
@[instance_reducible]
noncomputable def projExtProfield (K : Type u) [Field K] : Profield (ProjExt K) :=
  { projExtProcorps K with
    mul_comm := fun x y => by
      change projExtMul x y = projExtMul y x
      cases x <;> cases y <;> simp [projExtMul, mul_comm] }

/-- Theorem 25.1.4 (part 2): Every procorps `F` is isomorphic to the projective `∞`-extension
of its finite part `F \ {∞}`. -/
noncomputable def procorpsEquivProjExt (F : Type u) [Procorps F] :
    F ≃ ProjExt (Procorps.FinitePart F) where
  toFun x := by classical exact if hx : x = Procorps.infty then none else some ⟨x, hx⟩
  invFun o := match o with
    | none => Procorps.infty
    | some a => a.1
  left_inv x := by by_cases hx : x = Procorps.infty <;> simp [hx]
  right_inv o := by cases o with
    | none => simp
    | some a => simp [a.2]

lemma procorpsEquivProjExt_add (F : Type u) [Procorps F] (x y : F) :
    letI := Procorps.divisionRing F
    letI := projExtProcorps (Procorps.FinitePart F)
    procorpsEquivProjExt F (x + y) =
      procorpsEquivProjExt F x + procorpsEquivProjExt F y := by
  let := Procorps.divisionRing F
  let := projExtProcorps (Procorps.FinitePart F)
  by_cases hx : x = Procorps.infty <;> by_cases hy : y = Procorps.infty
  · subst hx; subst hy
    simp [procorpsEquivProjExt, Procorps.infty_add_infty, Procorps.zero_ne_infty]
    rfl
  · subst hx
    simp [procorpsEquivProjExt, hy, Procorps.infty_add hy]
    rfl
  · subst hy
    simp [procorpsEquivProjExt, hx, Procorps.add_infty hx]
    rfl
  · simp [procorpsEquivProjExt, hx, hy, Procorps.add_ne_infty hx hy]
    rfl

lemma procorpsEquivProjExt_mul (F : Type u) [Procorps F] (x y : F) :
    letI := Procorps.divisionRing F
    letI := projExtProcorps (Procorps.FinitePart F)
    procorpsEquivProjExt F (x * y) =
      procorpsEquivProjExt F x * procorpsEquivProjExt F y := by
  classical
  let := Procorps.divisionRing F
  let := projExtProcorps (Procorps.FinitePart F)
  by_cases hx : x = Procorps.infty <;> by_cases hy : y = Procorps.infty
  · subst hx; subst hy
    simp only [procorpsEquivProjExt, Equiv.coe_fn_mk, Procorps.infty_mul_infty, ↓reduceDIte]
    rfl
  · subst hx
    by_cases hy0 : y = 0
    · subst hy0
      simp only [procorpsEquivProjExt, Equiv.coe_fn_mk, Procorps.infty_mul_zero,
        Procorps.one_ne_infty, ↓reduceDIte, Procorps.zero_ne_infty]
      change some (1 : Procorps.FinitePart F) =
        projExtMul none (some (0 : Procorps.FinitePart F))
      simp [projExtMul]
    · simp only [procorpsEquivProjExt, Equiv.coe_fn_mk, Procorps.infty_mul hy0 hy, ↓reduceDIte,
        hy]
      change none = projExtMul none (some (⟨y, hy⟩ : Procorps.FinitePart F))
      have : (⟨y, hy⟩ : Procorps.FinitePart F) ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
      simp [projExtMul, this]
  · subst hy
    by_cases hx0 : x = 0
    · subst hx0
      simp only [procorpsEquivProjExt, Equiv.coe_fn_mk, Procorps.zero_mul_infty,
        Procorps.one_ne_infty, ↓reduceDIte, Procorps.zero_ne_infty]
      change some (1 : Procorps.FinitePart F) =
        projExtMul (some (0 : Procorps.FinitePart F)) none
      simp [projExtMul]
    · simp only [procorpsEquivProjExt, Equiv.coe_fn_mk, Procorps.mul_infty hx0 hx, ↓reduceDIte,
        hx]
      change none = projExtMul (some (⟨x, hx⟩ : Procorps.FinitePart F)) none
      have : (⟨x, hx⟩ : Procorps.FinitePart F) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
      simp [projExtMul, this]
  · simp only [procorpsEquivProjExt, Equiv.coe_fn_mk, hx, hy, Procorps.mul_ne_infty hx hy,
      ↓reduceDIte]
    rfl

/-- Equivalence between `Proscalar X` and `ProjExt (FiniteProscalar X)`. -/
noncomputable def proscalarEquivProjExt {X : Type u} [Liner X] (hPS : IsProjectiveSpace X) :
    Proscalar X ≃ ProjExt (FiniteProscalar X) where
  toFun p := by classical exact
    if hp : p.1 = inftyProscalar X then none else some ⟨p.1, ⟨p.2, hp⟩⟩
  invFun o := match o with
    | none => ⟨inftyProscalar X, inftyProscalar_isProscalar hPS⟩
    | some a => ⟨a.1, a.2.1⟩
  left_inv p := by
    classical
    by_cases hp : p.1 = inftyProscalar X
    · simp only [hp, ↓reduceDIte]
      exact Subtype.ext hp.symm
    · simp only [hp, ↓reduceDIte]
  right_inv o := by
    classical
    cases o with
    | none => exact dite_eq_left rfl
    | some a => exact dite_eq_right a.2.2

/-- Transport a `Profield` structure across an equivalence `e : α ≃ β`. -/
@[instance_reducible]
def Profield.ofEquiv {α β : Type u} [Profield β] (e : α ≃ β) : Profield α where
  add a b := e.symm (e a + e b)
  mul a b := e.symm (e a * e b)
  zero := e.symm 0
  one := e.symm 1
  infty := e.symm Procorps.infty
  zero_ne_one h := Procorps.zero_ne_one (e.symm.injective h)
  zero_ne_infty h := Procorps.zero_ne_infty (e.symm.injective h)
  one_ne_infty h := Procorps.one_ne_infty (e.symm.injective h)
  add_assoc' x y z hy := by
    have hy' : e y ≠ Procorps.infty := fun h => hy (by rw [← e.symm_apply_apply y, h])
    change e.symm (e x + e (e.symm (e y + e z))) = e.symm (e (e.symm (e x + e y)) + e z)
    rw [e.apply_symm_apply, e.apply_symm_apply, Procorps.add_assoc' (e x) (e y) (e z) hy']
  add_zero x := by
    change e.symm (e x + e (e.symm 0)) = x
    rw [e.apply_symm_apply, Procorps.add_zero, e.symm_apply_apply]
  zero_add x := by
    change e.symm (e (e.symm 0) + e x) = x
    rw [e.apply_symm_apply, Procorps.zero_add, e.symm_apply_apply]
  exists_add_inv x := by
    obtain ⟨y, h1, h2⟩ := Procorps.exists_add_inv (e x)
    refine ⟨e.symm y, ?_, ?_⟩
    · change e.symm (e x + e (e.symm y)) = e.symm 0
      rw [e.apply_symm_apply, h1]
    · change e.symm (e (e.symm y) + e x) = e.symm 0
      rw [e.apply_symm_apply, h2]
  mul_assoc' x y z hy0 hyi := by
    have hy0' : e y ≠ 0 := fun h => hy0 (by rw [← e.symm_apply_apply y, h]; rfl)
    have hyi' : e y ≠ Procorps.infty := fun h => hyi (by rw [← e.symm_apply_apply y, h])
    change e.symm (e x * e (e.symm (e y * e z))) = e.symm (e (e.symm (e x * e y)) * e z)
    rw [e.apply_symm_apply, e.apply_symm_apply, Procorps.mul_assoc' (e x) (e y) (e z) hy0' hyi']
  mul_one x := by
    change e.symm (e x * e (e.symm 1)) = x
    rw [e.apply_symm_apply, Procorps.mul_one, e.symm_apply_apply]
  one_mul x := by
    change e.symm (e (e.symm 1) * e x) = x
    rw [e.apply_symm_apply, Procorps.one_mul, e.symm_apply_apply]
  exists_mul_inv x := by
    obtain ⟨y, h1, h2⟩ := Procorps.exists_mul_inv (e x)
    refine ⟨e.symm y, ?_, ?_⟩
    · change e.symm (e x * e (e.symm y)) = e.symm 1
      rw [e.apply_symm_apply, h1]
    · change e.symm (e (e.symm y) * e x) = e.symm 1
      rw [e.apply_symm_apply, h2]
  left_distrib' a x y ha0 hai := by
    have ha0' : e a ≠ 0 := fun h => ha0 (by rw [← e.symm_apply_apply a, h]; rfl)
    have hai' : e a ≠ Procorps.infty := fun h => hai (by rw [← e.symm_apply_apply a, h])
    change e.symm (e a * e (e.symm (e x + e y))) =
      e.symm (e (e.symm (e a * e x)) + e (e.symm (e a * e y)))
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      Procorps.left_distrib' (e a) (e x) (e y) ha0' hai']
  right_distrib' x y b hb0 hbi := by
    have hb0' : e b ≠ 0 := fun h => hb0 (by rw [← e.symm_apply_apply b, h]; rfl)
    have hbi' : e b ≠ Procorps.infty := fun h => hbi (by rw [← e.symm_apply_apply b, h])
    change e.symm (e (e.symm (e x + e y)) * e b) =
      e.symm (e (e.symm (e x * e b)) + e (e.symm (e y * e b)))
    rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply,
      Procorps.right_distrib' (e x) (e y) (e b) hb0' hbi']
  zero_mul_zero := by
    change e.symm (e (e.symm 0) * e (e.symm 0)) = e.symm 0
    rw [e.apply_symm_apply, Procorps.zero_mul_zero]
  one_add_infty := by
    change e.symm (e (e.symm 1) + e (e.symm Procorps.infty)) = e.symm Procorps.infty
    rw [e.apply_symm_apply, e.apply_symm_apply, Procorps.one_add_infty]
  infty_add_one := by
    change e.symm (e (e.symm Procorps.infty) + e (e.symm 1)) = e.symm Procorps.infty
    rw [e.apply_symm_apply, e.apply_symm_apply, Procorps.infty_add_one]
  infty_mul_infty := by
    change e.symm (e (e.symm Procorps.infty) * e (e.symm Procorps.infty)) = e.symm Procorps.infty
    rw [e.apply_symm_apply, Procorps.infty_mul_infty]
  mul_comm x y := by
    change e.symm (e x * e y) = e.symm (e y * e x)
    rw [Profield.mul_comm]

/-- Example 25.1.2: For every projective space `X`, its proscalar profield `Proscalar X`
is a profield. -/
@[instance_reducible]
noncomputable def proscalarProfield {X : Type u} [Liner X] (hPS : IsProjectiveSpace X) :
    Profield (Proscalar X) :=
  letI := proscalarField hPS
  letI := projExtProfield (FiniteProscalar X)
  Profield.ofEquiv (proscalarEquivProjExt hPS)

/-- Theorem 25.1.22: Addition in a procorps is uniquely determined by the `01`-involution
`x ↦ 1 - x` and multiplication on `F \ {0, ∞}`. -/
theorem procorps_add_unique {F : Type u} (P₁ P₂ : Procorps F)
    (h0 : P₁.zero = P₂.zero) (h1 : P₁.one = P₂.one) (hi : P₁.infty = P₂.infty)
    (hmul : ∀ x y : F, x ≠ P₁.zero → x ≠ P₁.infty → y ≠ P₁.zero → y ≠ P₁.infty →
      P₁.mul x y = P₂.mul x y)
    (hsub : ∀ x y : F, x ≠ P₁.infty → y ≠ P₁.infty →
      (P₁.add x y = P₁.one ↔ P₂.add x y = P₂.one)) :
    P₁.add = P₂.add := by
  have hmul_fin : ∀ x y : F, x ≠ P₁.infty → y ≠ P₁.infty → P₁.mul x y = P₂.mul x y := by
    intro x y hx hy
    by_cases hx0 : x = P₁.zero
    · subst hx0
      have hx2 : P₁.zero = P₂.zero := h0
      have hy2 : y ≠ P₂.infty := hi ▸ hy
      calc P₁.mul P₁.zero y = P₁.zero := @Procorps.zero_mul F P₁ y hy
        _ = P₂.zero := hx2
        _ = P₂.mul P₂.zero y := (@Procorps.zero_mul F P₂ y hy2).symm
        _ = P₂.mul P₁.zero y := by rw [← hx2]
    · by_cases hy0 : y = P₁.zero
      · subst hy0
        have hy2 : P₁.zero = P₂.zero := h0
        have hx2 : x ≠ P₂.infty := hi ▸ hx
        calc P₁.mul x P₁.zero = P₁.zero := @Procorps.mul_zero F P₁ x hx
          _ = P₂.zero := hy2
          _ = P₂.mul x P₂.zero := (@Procorps.mul_zero F P₂ x hx2).symm
          _ = P₂.mul x P₁.zero := by rw [← hy2]
      · exact hmul x y hx0 hx hy0 hy
  have hsub1 : ∀ x y : F, x ≠ P₁.infty → y ≠ P₁.infty →
      (P₁.add x y = P₁.zero ↔ P₂.add x y = P₂.zero) := by
    intro x y hx hy
    have hx2 : x ≠ P₂.infty := hi ▸ hx
    have hy2 : y ≠ P₂.infty := hi ▸ hy
    let D₁ : DivisionRing (@Procorps.FinitePart F P₁) := @Procorps.divisionRing F P₁
    let D₂ : DivisionRing (@Procorps.FinitePart F P₂) := @Procorps.divisionRing F P₂
    have hmulD : ∀ (a b : @Procorps.FinitePart F P₁),
        (a * b).1 = ((⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) * ⟨b.1, hi ▸ b.2⟩).1 :=
      fun a b => hmul_fin a.1 b.1 a.2 b.2
    have hinvD : ∀ (a : @Procorps.FinitePart F P₁), a.1 ≠ P₁.zero →
        (a⁻¹).1 = ((⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)⁻¹).1 := by
      intro a ha0
      have ha1 : a ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      have ha2 : (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) ≠ 0 :=
        fun h => ha0 ((congrArg Subtype.val h).trans h0.symm)
      have hprod : (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) *
          ⟨(a⁻¹).1, hi ▸ (a⁻¹).2⟩ = 1 := by
        apply Subtype.ext
        rw [← hmulD a a⁻¹, mul_inv_cancel₀ ha1]
        exact h1
      have := congrArg (fun t => (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)⁻¹ * t) hprod
      rw [inv_mul_cancel_left₀ ha2, mul_one] at this
      exact congrArg Subtype.val this
    have hone_sub : ∀ (a : @Procorps.FinitePart F P₁),
        (1 - a).1 = (1 - (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)).1 := by
      intro a
      have h1a : P₁.add a.1 (1 - a).1 = P₁.one := by
        change (a + (1 - a)).1 = (1 : @Procorps.FinitePart F P₁).1
        rw [add_sub_cancel]
      have h2a : P₂.add a.1 (1 - a).1 = P₂.one := (hsub a.1 (1 - a).1 a.2 (1 - a).2).mp h1a
      have h2eq : (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) + ⟨(1 - a).1, hi ▸ (1 - a).2⟩ = 1 :=
        Subtype.ext h2a
      exact congrArg Subtype.val (eq_sub_of_add_eq' h2eq)
    have hneg : ∀ (a : @Procorps.FinitePart F P₁),
        (-a).1 = (-(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)).1 := by
      intro a
      by_cases ha0 : a.1 = P₁.zero
      · have ha1 : a = 0 := Subtype.ext ha0
        have ha2 : (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) = 0 :=
          Subtype.ext (ha0.trans h0)
        rw [ha2, ha1, neg_zero, neg_zero]; exact h0
      · by_cases ha1 : a.1 = P₁.one
        · by_cases hex : ∃ b : @Procorps.FinitePart F P₁, b.1 ≠ P₁.zero ∧ b.1 ≠ P₁.one
          · obtain ⟨b, hb0, hb1⟩ := hex
            have h1b0 : (1 - b).1 ≠ P₁.zero := by
              intro h; apply hb1
              have : 1 - b = 0 := Subtype.ext h
              exact congrArg Subtype.val (sub_eq_zero.mp this).symm
            have hneg_b : (-b).1 = (-(⟨b.1, hi ▸ b.2⟩ : @Procorps.FinitePart F P₂)).1 := by
              have h1b_ne : 1 - b ≠ 0 := fun h => h1b0 (congrArg Subtype.val h)
              have h1b2_ne : 1 - (⟨b.1, hi ▸ b.2⟩ : @Procorps.FinitePart F P₂) ≠ 0 := by
                intro h; apply h1b0
                rw [hone_sub b]; exact (congrArg Subtype.val h).trans h0.symm
              have hL : -b = (1 - (1 - b)⁻¹) * (1 - b) := by
                rw [sub_mul, one_mul, inv_mul_cancel₀ h1b_ne, sub_sub_cancel_left]
              have hR : -(⟨b.1, hi ▸ b.2⟩ : @Procorps.FinitePart F P₂) =
                  (1 - (1 - ⟨b.1, hi ▸ b.2⟩)⁻¹) * (1 - ⟨b.1, hi ▸ b.2⟩) := by
                rw [sub_mul, one_mul, inv_mul_cancel₀ h1b2_ne, sub_sub_cancel_left]
              rw [hL, hR, hmulD]
              apply congrArg Subtype.val
              have h1b_eq : (⟨(1 - b).1, hi ▸ (1 - b).2⟩ : @Procorps.FinitePart F P₂) =
                  1 - ⟨b.1, hi ▸ b.2⟩ := Subtype.ext (hone_sub b)
              have h1b_inv_eq :
                  (⟨((1 - b)⁻¹).1, hi ▸ ((1 - b)⁻¹).2⟩ : @Procorps.FinitePart F P₂) =
                  (1 - ⟨b.1, hi ▸ b.2⟩)⁻¹ := by
                rw [← h1b_eq]; exact Subtype.ext (hinvD (1 - b) h1b0)
              have h1_sub_eq :
                  (⟨(1 - (1 - b)⁻¹).1, hi ▸ (1 - (1 - b)⁻¹).2⟩ : @Procorps.FinitePart F P₂) =
                  1 - (1 - ⟨b.1, hi ▸ b.2⟩)⁻¹ := by
                rw [← h1b_inv_eq]; exact Subtype.ext (hone_sub (1 - b)⁻¹)
              rw [h1_sub_eq, h1b_eq]
            have hb1_ne : b ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
            have hb2_ne : (⟨b.1, hi ▸ b.2⟩ : @Procorps.FinitePart F P₂) ≠ 0 :=
              fun h => hb0 ((congrArg Subtype.val h).trans h0.symm)
            have ha_eq : a = 1 := Subtype.ext ha1
            have ha2_eq : (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) = 1 :=
              Subtype.ext (ha1.trans h1)
            rw [ha2_eq, ha_eq]
            have hL : (-1 : @Procorps.FinitePart F P₁) = (-b) * b⁻¹ := by
              rw [neg_mul, mul_inv_cancel₀ hb1_ne]
            have hR : (-1 : @Procorps.FinitePart F P₂) =
                (-(⟨b.1, hi ▸ b.2⟩ : @Procorps.FinitePart F P₂)) *
                (⟨b.1, hi ▸ b.2⟩ : @Procorps.FinitePart F P₂)⁻¹ := by
              rw [neg_mul, mul_inv_cancel₀ hb2_ne]
            rw [hL, hR, hmulD]
            apply congrArg Subtype.val
            congr 1
            · apply Subtype.ext; exact hneg_b
            · apply Subtype.ext; exact hinvD b hb0
          · push Not at hex
            have h1_neg : (-a).1 = P₁.one := by
              have hne0 : (-a).1 ≠ P₁.zero := by
                intro h
                have : -a = 0 := Subtype.ext h
                exact ha0 (congrArg Subtype.val (neg_eq_zero.mp this))
              exact hex (-a) hne0
            have h2_neg : (-(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)).1 = P₂.one := by
              have hne0 : (-(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)).1 ≠ P₁.zero := by
                intro h
                have : -(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) = 0 :=
                  Subtype.ext (h.trans h0)
                exact ha0 ((congrArg Subtype.val (neg_eq_zero.mp this)).trans h0.symm)
              have hfin : (-(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)).1 ≠ P₁.infty :=
                fun h => (-(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂)).2 (h.trans hi)
              exact (hex ⟨_, hfin⟩ hne0).trans h1
            rw [h1_neg, h2_neg, h1]
        · have h1a0 : (1 - a).1 ≠ P₁.zero := by
            intro h; apply ha1
            have : 1 - a = 0 := Subtype.ext h
            exact congrArg Subtype.val (sub_eq_zero.mp this).symm
          have h1a_ne : 1 - a ≠ 0 := fun h => h1a0 (congrArg Subtype.val h)
          have h1a2_ne : 1 - (⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) ≠ 0 := by
            intro h; apply h1a0
            rw [hone_sub a]; exact (congrArg Subtype.val h).trans h0.symm
          have hL : -a = (1 - (1 - a)⁻¹) * (1 - a) := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ h1a_ne, sub_sub_cancel_left]
          have hR : -(⟨a.1, hi ▸ a.2⟩ : @Procorps.FinitePart F P₂) =
              (1 - (1 - ⟨a.1, hi ▸ a.2⟩)⁻¹) * (1 - ⟨a.1, hi ▸ a.2⟩) := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ h1a2_ne, sub_sub_cancel_left]
          rw [hL, hR, hmulD]
          apply congrArg Subtype.val
          have h1a_eq : (⟨(1 - a).1, hi ▸ (1 - a).2⟩ : @Procorps.FinitePart F P₂) =
              1 - ⟨a.1, hi ▸ a.2⟩ := Subtype.ext (hone_sub a)
          have h1a_inv_eq :
              (⟨((1 - a)⁻¹).1, hi ▸ ((1 - a)⁻¹).2⟩ : @Procorps.FinitePart F P₂) =
              (1 - ⟨a.1, hi ▸ a.2⟩)⁻¹ := by
            rw [← h1a_eq]; exact Subtype.ext (hinvD (1 - a) h1a0)
          have h1_sub_eq :
              (⟨(1 - (1 - a)⁻¹).1, hi ▸ (1 - (1 - a)⁻¹).2⟩ : @Procorps.FinitePart F P₂) =
              1 - (1 - ⟨a.1, hi ▸ a.2⟩)⁻¹ := by
            rw [← h1a_inv_eq]; exact Subtype.ext (hone_sub (1 - a)⁻¹)
          rw [h1_sub_eq, h1a_eq]
    constructor
    · intro h
      have h1eq : (⟨x, hx⟩ : @Procorps.FinitePart F P₁) + ⟨y, hy⟩ = 0 := Subtype.ext h
      have hy1 : y = (-(⟨x, hx⟩ : @Procorps.FinitePart F P₁)).1 :=
        congrArg Subtype.val (eq_neg_of_add_eq_zero_right h1eq)
      rw [hy1, hneg ⟨x, hx⟩]
      exact congrArg Subtype.val (add_neg_cancel (⟨x, hx2⟩ : @Procorps.FinitePart F P₂))
    · intro h
      have h2eq : (⟨x, hx2⟩ : @Procorps.FinitePart F P₂) + ⟨y, hy2⟩ = 0 := Subtype.ext h
      have hy2' : y = (-(⟨x, hx2⟩ : @Procorps.FinitePart F P₂)).1 :=
        congrArg Subtype.val (eq_neg_of_add_eq_zero_right h2eq)
      rw [hy2', ← hneg ⟨x, hx⟩]
      exact congrArg Subtype.val (add_neg_cancel (⟨x, hx⟩ : @Procorps.FinitePart F P₁))
  funext x y
  by_cases hx : x = P₁.infty
  · subst hx
    by_cases hy : y = P₁.infty
    · subst hy
      have hL : P₁.add P₁.infty P₁.infty = P₁.zero := @Procorps.infty_add_infty F P₁
      have hR : P₂.add P₂.infty P₂.infty = P₂.zero := @Procorps.infty_add_infty F P₂
      rw [hL, hi, hR, h0]
    · have hL : P₁.add P₁.infty y = P₁.infty := @Procorps.infty_add F P₁ y hy
      have hR : P₂.add P₂.infty y = P₂.infty := @Procorps.infty_add F P₂ y (hi ▸ hy)
      rw [hL, hi, hR]
  · by_cases hy : y = P₁.infty
    · subst hy
      have hL : P₁.add x P₁.infty = P₁.infty := @Procorps.add_infty F P₁ x hx
      have hR : P₂.add x P₂.infty = P₂.infty := @Procorps.add_infty F P₂ x (hi ▸ hx)
      rw [hL, hi, hR]
    · by_cases hxy0 : P₁.add x y = P₁.zero
      · rw [hxy0, h0, ((hsub1 x y hx hy).mp hxy0).symm]
      · set s := P₁.add x y
        have hsi : s ≠ P₁.infty := @Procorps.add_ne_infty F P₁ x y hx hy
        obtain ⟨t, hst, _⟩ := @Procorps.exists_mul_inv F P₁ s
        have ht0 : t ≠ P₁.zero := by
          intro ht; subst ht
          exact P₁.zero_ne_one ((@Procorps.mul_zero F P₁ s hsi).symm.trans hst)
        have hti : t ≠ P₁.infty := by
          intro ht; subst ht
          exact P₁.one_ne_infty (hst.symm.trans (@Procorps.mul_infty F P₁ s hxy0 hsi))
        have hxt_i : P₁.mul x t ≠ P₁.infty := @Procorps.mul_ne_infty F P₁ x t hx hti
        have hyt_i : P₁.mul y t ≠ P₁.infty := @Procorps.mul_ne_infty F P₁ y t hy hti
        have h1eq : P₁.add (P₁.mul x t) (P₁.mul y t) = P₁.one :=
          (@Procorps.right_distrib' F P₁ x y t ht0 hti).symm.trans hst
        have h2eq : P₂.add (P₂.mul x t) (P₂.mul y t) = P₂.one := by
          rw [← hmul_fin x t hx hti, ← hmul_fin y t hy hti]
          exact (hsub _ _ hxt_i hyt_i).mp h1eq
        have ht0' : t ≠ P₂.zero := fun h => ht0 (h.trans h0.symm)
        have hti' : t ≠ P₂.infty := fun h => hti (h.trans hi.symm)
        have h2s : P₂.mul (P₂.add x y) t = P₂.one :=
          (@Procorps.right_distrib' F P₂ x y t ht0' hti').trans h2eq
        have h1s : P₂.mul s t = P₂.one := by
          rw [← hmul_fin s t hsi hti]
          exact hst.trans h1
        obtain ⟨u, htu, _⟩ := @Procorps.exists_mul_inv F P₂ t
        have htu' : P₂.mul t u = P₂.one := htu
        calc s = P₂.mul s P₂.one := (@Procorps.mul_one F P₂ s).symm
          _ = P₂.mul s (P₂.mul t u) := by rw [htu']
          _ = P₂.mul (P₂.mul s t) u := @Procorps.mul_assoc' F P₂ s t u ht0' hti'
          _ = P₂.mul P₂.one u := by rw [h1s]
          _ = P₂.mul (P₂.mul (P₂.add x y) t) u := by rw [h2s]
          _ = P₂.mul (P₂.add x y) (P₂.mul t u) :=
              (@Procorps.mul_assoc' F P₂ (P₂.add x y) t u ht0' hti').symm
          _ = P₂.mul (P₂.add x y) P₂.one := by rw [htu']
          _ = P₂.add x y := @Procorps.mul_one F P₂ (P₂.add x y)

end Liner
