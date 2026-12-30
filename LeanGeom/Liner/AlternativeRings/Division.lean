import Mathlib.Data.List.TFAE
import LeanGeom.Liner.AlternativeRings.LeftBol

/-!
# Alternativity of Division Rings (§30.5)

Formalization of Chapter 30, Section 30.5:
- Invertible elements and uniqueness of inverses in associative rings (Ex 30.5.1)
- Lemma 30.5.2 (Hua): `a - (a⁻¹ - (a - b⁻¹)⁻¹)⁻¹ = a · b · a`
- Endomorphism ring `NARing.endNARing`
- Theorem 30.5.3 and Theorem 30.5.4: characterizations of alternative division rings
- Nucleus and centre subrings (Ex 30.5.5) and Proposition 30.5.6
-/

universe u

namespace Liner

namespace NARing

variable {R : Type u} (A : NARing R)

/-! ### Invertible elements and Hua's Lemma 30.5.2 -/

/-- An element `a` of a ring `A` is invertible if it has a two-sided inverse (§30.5). -/
def IsInvertibleElem (a : R) : Prop :=
  ∃ b : R, A.mul a b = A.one ∧ A.mul b a = A.one

/-- **Exercise 30.5.1.** Any invertible element in an associative ring has a unique inverse. -/
lemma IsAssoc.inv_unique {A : NARing R} (hAssoc : A.IsAssoc) {a b c : R}
    (hb : A.mul a b = A.one) (hc : A.mul c a = A.one) : b = c := by
  calc b = A.mul A.one b := (A.one_mul b).symm
    _ = A.mul (A.mul c a) b := by rw [hc]
    _ = A.mul c (A.mul a b) := hAssoc c a b
    _ = A.mul c A.one := by rw [hb]
    _ = c := A.mul_one c

/-- **Lemma 30.5.2 (Hua, 1949).** Let `a, b` be invertible elements in an associative ring `A`
with inverses `a', b'`. If `a - b'` is invertible with inverse `c'`, then `a' - c'` is
invertible with inverse `a - a · b · a` (so `a - (a' - c')⁻¹ = a · b · a`). -/
theorem IsAssoc.hua {A : NARing R} (hAssoc : A.IsAssoc) {a b a' b' c' : R}
    (haa' : A.mul a a' = A.one) (ha'a : A.mul a' a = A.one)
    (hbb' : A.mul b b' = A.one) (hb'b : A.mul b' b = A.one)
    (hcc' : A.mul (A.sub a b') c' = A.one) (hc'c : A.mul c' (A.sub a b') = A.one) :
    A.mul (A.sub a' c') (A.sub a (A.mul (A.mul a b) a)) = A.one ∧
    A.mul (A.sub a (A.mul (A.mul a b) a)) (A.sub a' c') = A.one := by
  let : AddCommGroup R := A.toAddCommGroup
  have hd : A.sub a' c' = A.neg (A.mul (A.mul a' b') c') := by
    have h1 : A.mul (A.sub (A.mul a' (A.sub a b')) A.one) c' = A.sub a' c' := by
      rw [A.sub_mul, hAssoc, hcc', A.mul_one, A.one_mul]
    rw [← h1, A.mul_sub, ha'a]
    have h2 : A.sub (A.sub A.one (A.mul a' b')) A.one = A.neg (A.mul a' b') := by
      change (A.one - A.mul a' b') - A.one = -(A.mul a' b')
      abel
    rw [h2, A.neg_mul]
  have hfac : A.sub a (A.mul (A.mul a b) a) = A.mul (A.sub a b') (A.neg (A.mul b a)) := by
    rw [A.sub_mul, A.mul_neg, A.mul_neg, ← hAssoc a b a, ← hAssoc b' b a, hb'b, A.one_mul]
    change a - A.mul (A.mul a b) a = -(A.mul (A.mul a b) a) - -a
    abel
  rw [hd, hfac]
  constructor
  · calc A.mul (A.neg (A.mul (A.mul a' b') c')) (A.mul (A.sub a b') (A.neg (A.mul b a)))
        = A.mul (A.mul (A.mul a' b') c') (A.mul (A.sub a b') (A.mul b a)) := by
            rw [A.neg_mul, A.mul_neg, A.mul_neg]; exact neg_neg _
      _ = A.mul (A.mul a' b') (A.mul (A.mul c' (A.sub a b')) (A.mul b a)) := by
            rw [hAssoc, ← hAssoc c']
      _ = A.mul (A.mul a' b') (A.mul b a) := by rw [hc'c, A.one_mul]
      _ = A.mul a' (A.mul (A.mul b' b) a) := by rw [hAssoc, ← hAssoc b']
      _ = A.one := by rw [hb'b, A.one_mul, ha'a]
  · calc A.mul (A.mul (A.sub a b') (A.neg (A.mul b a))) (A.neg (A.mul (A.mul a' b') c'))
        = A.mul (A.mul (A.sub a b') (A.mul b a)) (A.mul (A.mul a' b') c') := by
            rw [A.mul_neg, A.mul_neg, A.neg_mul]; exact neg_neg _
      _ = A.mul (A.sub a b') (A.mul (A.mul (A.mul b a) (A.mul a' b')) c') := by
            rw [hAssoc, ← hAssoc (A.mul b a)]
      _ = A.mul (A.sub a b') (A.mul (A.mul b (A.mul (A.mul a a') b')) c') := by
            rw [hAssoc b a, ← hAssoc a a']
      _ = A.one := by rw [haa', A.one_mul, hbb', A.one_mul, hcc']

/-! ### Endomorphism ring `End(R)` -/

/-- The associative endomorphism ring `End(R, +)` of a ring `A`. -/
noncomputable def endNARing : NARing (@AddMonoid.End R A.toAddCommGroup.toAddZero) :=
  letI : AddCommGroup R := A.toAddCommGroup
  { add := (· + ·)
    mul := (· * ·)
    zero := 0
    one := 1
    zero_ne_one := fun h => A.zero_ne_one (congrArg (fun T : AddMonoid.End R => T A.one) h)
    add_assoc := fun x y z => (_root_.add_assoc x y z).symm
    add_zero := _root_.add_zero
    zero_add := _root_.zero_add
    exists_add_inv := fun x => ⟨-x, _root_.add_neg_cancel x, _root_.neg_add_cancel x⟩
    mul_one := fun _ => rfl
    one_mul := fun _ => rfl
    left_distrib := fun f g h => by ext u; exact map_add f (g u) (h u)
    right_distrib := fun _ _ _ => rfl }

lemma endNARing_isAssoc : A.endNARing.IsAssoc := fun _ _ _ => rfl

/-! ### Division operations in a division ring -/

/-- Left division `a \ b` in a division ring `A` (`a · (a \ b) = b`). -/
noncomputable def rLeftDiv (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) (b : R) : R :=
  Classical.choose (hD a ha b).1.exists

/-- Right division `b / a` in a division ring `A` (`(b / a) · a = b`). -/
noncomputable def rRightDiv (hD : A.IsDivision) (b : R) {a : R} (ha : a ≠ A.zero) : R :=
  Classical.choose (hD a ha b).2.exists

lemma mul_rLeftDiv (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) (b : R) :
    A.mul a (A.rLeftDiv hD ha b) = b :=
  Classical.choose_spec (hD a ha b).1.exists

lemma rLeftDiv_unique (hD : A.IsDivision) {a x b : R} (ha : a ≠ A.zero)
    (h : A.mul a x = b) : x = A.rLeftDiv hD ha b :=
  (hD a ha b).1.unique h (A.mul_rLeftDiv hD ha b)

lemma rRightDiv_mul (hD : A.IsDivision) (b : R) {a : R} (ha : a ≠ A.zero) :
    A.mul (A.rRightDiv hD b ha) a = b :=
  Classical.choose_spec (hD a ha b).2.exists

lemma rRightDiv_unique (hD : A.IsDivision) {a y b : R} (ha : a ≠ A.zero)
    (h : A.mul y a = b) : y = A.rRightDiv hD b ha :=
  (hD a ha b).2.unique h (A.rRightDiv_mul hD b ha)

lemma rLeftDiv_zero (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) :
    A.rLeftDiv hD ha A.zero = A.zero :=
  (A.rLeftDiv_unique hD ha (A.mul_zero a)).symm

lemma rLeftDiv_add (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) (x y : R) :
    A.rLeftDiv hD ha (A.add x y) = A.add (A.rLeftDiv hD ha x) (A.rLeftDiv hD ha y) :=
  (A.rLeftDiv_unique hD ha (by rw [A.left_distrib, A.mul_rLeftDiv, A.mul_rLeftDiv])).symm

lemma rLeftDiv_neg_left (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero)
    (hna : A.neg a ≠ A.zero) (x : R) :
    A.rLeftDiv hD hna x = A.neg (A.rLeftDiv hD ha x) :=
  (A.rLeftDiv_unique hD hna (by
    let : AddCommGroup R := A.toAddCommGroup
    rw [A.neg_mul, A.mul_neg, A.mul_rLeftDiv]
    exact neg_neg x)).symm

/-- The inverse of `leftMulEnd a` in `End(R)` for `a ≠ 0` in a division ring. -/
noncomputable def leftDivEnd (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) :
    @AddMonoid.End R A.toAddCommGroup.toAddZero :=
  letI : AddCommGroup R := A.toAddCommGroup
  { toFun := fun x => A.rLeftDiv hD ha x
    map_zero' := A.rLeftDiv_zero hD ha
    map_add' := fun x y => A.rLeftDiv_add hD ha x y }

lemma leftMulEnd_mul_leftDivEnd (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) :
    A.endNARing.mul (A.leftMulEnd a) (A.leftDivEnd hD ha) = A.endNARing.one := by
  let : AddCommGroup R := A.toAddCommGroup
  ext x
  exact A.mul_rLeftDiv hD ha x

lemma leftDivEnd_mul_leftMulEnd (hD : A.IsDivision) {a : R} (ha : a ≠ A.zero) :
    A.endNARing.mul (A.leftDivEnd hD ha) (A.leftMulEnd a) = A.endNARing.one := by
  let : AddCommGroup R := A.toAddCommGroup
  ext x
  exact (A.rLeftDiv_unique hD ha rfl).symm

/-! ### Theorems 30.5.3 and 30.5.4 -/

/-- **Theorem 30.5.3.** For a division ring `A`, the following are equivalent:
1. `A` is alternative;
2. `A` is left-Bol;
3. `A` is left-inversive;
4. for any `a, b ≠ 0` with `a \ 1 + b \ 1 ≠ 0`, there exists `c ≠ 0` such that
   `a \ x + b \ x = c \ x` for all `x`. -/
theorem IsDivision.alt_left_tfae {A : NARing R} (hD : A.IsDivision) :
    List.TFAE
      [ A.IsAlt,
        A.IsLeftBol,
        A.IsLeftInversive,
        ∀ (a b : R) (ha : a ≠ A.zero) (hb : b ≠ A.zero),
          A.add (A.rLeftDiv hD ha A.one) (A.rLeftDiv hD hb A.one) ≠ A.zero →
          ∃ (c : R) (hc : c ≠ A.zero),
            ∀ x : R, A.add (A.rLeftDiv hD ha x) (A.rLeftDiv hD hb x) = A.rLeftDiv hD hc x ] := by
  tfae_have 1 ↔ 2 := isAlt_iff_isLeftBol_of_isReduced hD.hasNoZeroDivisors.isReduced
  tfae_have 2 → 3 := by
    intro hLB a ha
    obtain ⟨b, hba, _⟩ := (hD a ha A.one).2
    refine ⟨b, fun x => ?_⟩
    have h1 : A.mul a (A.mul b (A.mul a x)) = A.mul a x := by
      rw [hLB a b x, hba, A.mul_one]
    exact (hD a ha (A.mul a x)).1.unique h1 rfl
  tfae_have 3 → 4 := by
    intro hLI a b ha hb hne
    have hinv : ∀ (u : R) (hu : u ≠ A.zero),
        ∃ u' : R, ∀ x : R, A.rLeftDiv hD hu x = A.mul u' x := by
      intro u hu
      obtain ⟨u', hu'⟩ := hLI u hu
      have hu'0 : u' ≠ A.zero := fun h0 => by
        have h1 := hu' A.one
        rw [h0, A.zero_mul] at h1
        exact A.zero_ne_one h1
      have hu'u : A.mul u' u = A.one := by
        have h1 := hu' A.one
        rwa [A.mul_one] at h1
      have huu' : A.mul u u' = A.one :=
        (hD u' hu'0 u').1.unique (hu' u') (A.mul_one u')
      refine ⟨u', fun x => ?_⟩
      have h3 : A.mul u' (A.mul u (A.mul u' x)) = A.mul u' x := by
        rw [hu' (A.mul u' x)]
      have h4 : A.mul u (A.mul u' x) = x := (hD u' hu'0 (A.mul u' x)).1.unique h3 rfl
      exact (A.rLeftDiv_unique hD hu h4).symm
    obtain ⟨a', ha'⟩ := hinv a ha
    obtain ⟨b', hb'⟩ := hinv b hb
    have ha'1 : A.rLeftDiv hD ha A.one = a' := by rw [ha' A.one, A.mul_one]
    have hb'1 : A.rLeftDiv hD hb A.one = b' := by rw [hb' A.one, A.mul_one]
    rw [ha'1, hb'1] at hne
    obtain ⟨c, hc1, _⟩ := (hD (A.add a' b') hne A.one).2
    have hc : c ≠ A.zero := fun h0 => A.zero_ne_one (by rw [← hc1, h0, A.zero_mul])
    obtain ⟨c', hc'⟩ := hinv c hc
    have hc'eq : c' = A.add a' b' := by
      have h1 : A.rLeftDiv hD hc A.one = c' := by rw [hc' A.one, A.mul_one]
      rw [← h1]
      exact (A.rLeftDiv_unique hD hc hc1).symm
    refine ⟨c, hc, fun x => ?_⟩
    rw [ha' x, hb' x, hc' x, hc'eq, A.right_distrib]
  tfae_have 4 → 2 := by
    intro h4
    let : AddCommGroup R := A.toAddCommGroup
    let E := A.endNARing
    let L : R → @AddMonoid.End R A.toAddCommGroup.toAddZero := A.leftMulEnd
    let G : Set (@AddMonoid.End R A.toAddCommGroup.toAddZero) :=
      {E.zero} ∪ {T | ∃ (a : R) (ha : a ≠ A.zero), T = A.leftDivEnd hD ha}
    have hL_add : ∀ x y : R, E.add (L x) (L y) = L (A.add x y) := by
      intro x y; ext u; exact (A.right_distrib x y u).symm
    have hL_neg : ∀ y : R, E.neg (L y) = L (A.neg y) := fun y =>
      (E.neg_unique (by rw [hL_add, A.add_neg_cancel]; ext u; exact A.zero_mul u)).symm
    have hL_sub : ∀ x y : R, E.sub (L x) (L y) = L (A.sub x y) := fun x y => by
      rw [sub, hL_neg, hL_add]; rfl
    have hL_one : L A.one = E.one := by ext u; exact A.one_mul u
    have hL_one_apply : ∀ u : R, L u A.one = u := fun u => A.mul_one u
    have hG_neg : ∀ T ∈ G, E.neg T ∈ G := by
      intro T hT
      rcases hT with rfl | ⟨a, ha, rfl⟩
      · left
        exact (E.neg_unique (E.add_zero E.zero)).symm
      · right
        have hna : A.neg a ≠ A.zero := fun h => ha (neg_eq_zero.mp h)
        refine ⟨A.neg a, hna, ?_⟩
        symm
        apply E.neg_unique
        ext x
        change A.add (A.rLeftDiv hD ha x) (A.rLeftDiv hD hna x) = A.zero
        rw [A.rLeftDiv_neg_left hD ha hna x, A.add_neg_cancel]
    have hG_add : ∀ T₁ ∈ G, ∀ T₂ ∈ G, E.add T₁ T₂ ∈ G := by
      intro T₁ hT₁ T₂ hT₂
      rcases hT₁ with rfl | ⟨a, ha, rfl⟩
      · rwa [E.zero_add]
      · rcases hT₂ with rfl | ⟨b, hb, rfl⟩
        · rw [E.add_zero]; exact Or.inr ⟨a, ha, rfl⟩
        · by_cases h1 : A.add (A.rLeftDiv hD ha A.one) (A.rLeftDiv hD hb A.one) = A.zero
          · left
            have hnb : A.neg b ≠ A.zero := fun h => hb (neg_eq_zero.mp h)
            have hba : A.rLeftDiv hD ha A.one = A.rLeftDiv hD hnb A.one := by
              rw [A.rLeftDiv_neg_left hD hb hnb A.one]
              exact eq_neg_of_add_eq_zero_left h1
            have hab : a = A.neg b := by
              have h2 := A.mul_rLeftDiv hD ha A.one
              have h3 := A.mul_rLeftDiv hD hnb A.one
              rw [hba] at h2
              have hne1 : A.rLeftDiv hD hnb A.one ≠ A.zero := fun h0 =>
                A.zero_ne_one (by rw [← h3, h0, A.mul_zero])
              exact (hD _ hne1 A.one).2.unique h2 h3
            ext x
            change A.add (A.rLeftDiv hD ha x) (A.rLeftDiv hD hb x) = A.zero
            have hsame : A.rLeftDiv hD ha x = A.neg (A.rLeftDiv hD hb x) := by
              rw [← A.rLeftDiv_neg_left hD hb hnb x]
              subst hab
              rfl
            rw [hsame, A.neg_add_cancel]
          · right
            obtain ⟨c, hc, hcx⟩ := h4 a b ha hb h1
            refine ⟨c, hc, ?_⟩
            ext x
            exact hcx x
    have hG_sub : ∀ T₁ ∈ G, ∀ T₂ ∈ G, E.sub T₁ T₂ ∈ G :=
      fun T₁ hT₁ T₂ hT₂ => hG_add T₁ hT₁ (E.neg T₂) (hG_neg T₂ hT₂)
    have hE_one_G : E.one ∈ G := by
      refine Or.inr ⟨A.one, A.zero_ne_one.symm, ?_⟩
      ext x
      exact (A.rLeftDiv_unique hD A.zero_ne_one.symm (A.one_mul x))
    -- Step 1: Show L a ∈ G for all a ≠ 0 (hence left-inversivity)
    have hLa_G : ∀ (a : R), a ≠ A.zero → L a ∈ G := by
      intro a ha
      by_cases ha1 : a = A.one
      · rw [ha1, hL_one]; exact hE_one_G
      · have h1sub_G : E.sub E.one (A.leftDivEnd hD ha) ∈ G :=
          hG_sub E.one hE_one_G _ (Or.inr ⟨a, ha, rfl⟩)
        have h1sub_ne : E.sub E.one (A.leftDivEnd hD ha) ≠ E.zero := by
          intro h0
          have heval := congrArg (fun T : AddMonoid.End R => T A.one) h0
          have hdiv1 : A.rLeftDiv hD ha A.one = A.one :=
            (congrArg (fun T : AddMonoid.End R => T A.one) (E.sub_eq_zero.mp h0)).symm
          have h2 := A.mul_rLeftDiv hD ha A.one
          rw [hdiv1, A.mul_one] at h2
          exact ha1 h2
        rcases h1sub_G with h0 | ⟨c, hc, hc_eq⟩
        · exact False.elim (h1sub_ne h0)
        · have hhua := A.endNARing_isAssoc.hua (a := E.one) (b := L a)
            (a' := E.one) (b' := A.leftDivEnd hD ha) (c' := L c)
            (E.mul_one E.one) (E.one_mul E.one)
            (A.leftMulEnd_mul_leftDivEnd hD ha) (A.leftDivEnd_mul_leftMulEnd hD ha)
            (by rw [hc_eq]; exact A.leftDivEnd_mul_leftMulEnd hD hc)
            (by rw [hc_eq]; exact A.leftMulEnd_mul_leftDivEnd hD hc)
          have hb_eq : E.sub E.one (L c) = L (A.sub A.one c) := by
            rw [← hL_one, hL_sub]
          have h1c_ne : A.sub A.one c ≠ A.zero := by
            intro h0
            rw [hb_eq, h0] at hhua
            have hz : L A.zero = E.zero := by ext u; exact A.zero_mul u
            rw [hz, E.zero_mul] at hhua
            exact E.zero_ne_one hhua.1
          have hinv_eq : E.sub E.one (E.mul (E.mul E.one (L a)) E.one) =
              A.leftDivEnd hD h1c_ne := by
            apply A.endNARing_isAssoc.inv_unique (a := L (A.sub A.one c))
            · rw [← hb_eq]; exact hhua.1
            · exact A.leftDivEnd_mul_leftMulEnd hD h1c_ne
          rw [E.one_mul, E.mul_one] at hinv_eq
          have hLa_eq : L a = E.sub E.one (A.leftDivEnd hD h1c_ne) := by
            rw [← hinv_eq]
            exact (@sub_sub_cancel _ E.toAddCommGroup E.one (L a)).symm
          rw [hLa_eq]
          exact hG_sub E.one hE_one_G _ (Or.inr ⟨A.sub A.one c, h1c_ne, rfl⟩)
    -- Extract left-inversivity: for every a ≠ 0, there is a' ≠ 0 with L a' = (L a)⁻¹
    have hL_inv : ∀ (a : R) (ha : a ≠ A.zero),
        ∃ (a' : R) (ha' : a' ≠ A.zero), L a' = A.leftDivEnd hD ha := by
      intro a ha
      have hLa_ne : L a ≠ E.zero := by
        intro h0
        have heval := congrArg (fun T : AddMonoid.End R => T A.one) h0
        rw [hL_one_apply] at heval
        exact ha heval
      rcases hLa_G a ha with h0 | ⟨a', ha', ha'_eq⟩
      · exact False.elim (hLa_ne h0)
      · refine ⟨a', ha', ?_⟩
        apply A.endNARing_isAssoc.inv_unique (a := L a)
        · rw [ha'_eq]; exact A.leftDivEnd_mul_leftMulEnd hD ha'
        · exact A.leftDivEnd_mul_leftMulEnd hD ha
    -- Step 2: Prove left-Bol
    intro a b x
    by_cases ha : a = A.zero
    · rw [ha, A.zero_mul, A.zero_mul, A.zero_mul]
    · by_cases hb : b = A.zero
      · simp only [hb, A.zero_mul, A.mul_zero]
      · obtain ⟨a', ha', ha'_eq⟩ := hL_inv a ha
        obtain ⟨b', hb', hb'_eq⟩ := hL_inv b hb
        by_cases hba' : b = a'
        · subst hba'
          have hcomp : E.mul (L b) (L a) = E.one := by
            rw [ha'_eq]; exact A.leftDivEnd_mul_leftMulEnd hD ha
          have ha'ax : A.mul b (A.mul a x) = x :=
            congrArg (fun T : AddMonoid.End R => T x) hcomp
          have ha'a : A.mul b a = A.one := by
            have h1 : A.mul b (A.mul a A.one) = A.one :=
              congrArg (fun T : AddMonoid.End R => T A.one) hcomp
            rwa [A.mul_one] at h1
          rw [ha'ax, ha'a, A.mul_one]
        · have hab'_ne : A.sub a b' ≠ A.zero := by
            intro h0
            have hab' : a = b' := A.sub_eq_zero.mp h0
            have h1 : E.mul (L b') (L b) = E.one := by
              rw [hb'_eq]; exact A.leftDivEnd_mul_leftMulEnd hD hb
            have h2 : E.mul (L a) (L b) = E.one := by rwa [← hab'] at h1
            have h3 : L b = L a' := by
              rw [ha'_eq]
              exact A.endNARing_isAssoc.inv_unique (a := L a) h2
                (A.leftDivEnd_mul_leftMulEnd hD ha)
            have h4 := congrArg (fun T : AddMonoid.End R => T A.one) h3
            rw [hL_one_apply, hL_one_apply] at h4
            exact hba' h4
          have hsub_eq : E.sub (L a) (A.leftDivEnd hD hb) = L (A.sub a b') := by
            rw [← hb'_eq, hL_sub]
          have hhua := A.endNARing_isAssoc.hua (a := L a) (b := L b)
            (a' := A.leftDivEnd hD ha) (b' := A.leftDivEnd hD hb)
            (c' := A.leftDivEnd hD hab'_ne)
            (A.leftMulEnd_mul_leftDivEnd hD ha) (A.leftDivEnd_mul_leftMulEnd hD ha)
            (A.leftMulEnd_mul_leftDivEnd hD hb) (A.leftDivEnd_mul_leftMulEnd hD hb)
            (by rw [hsub_eq]; exact A.leftMulEnd_mul_leftDivEnd hD hab'_ne)
            (by rw [hsub_eq]; exact A.leftDivEnd_mul_leftMulEnd hD hab'_ne)
          have hdiff_G : E.sub (A.leftDivEnd hD ha) (A.leftDivEnd hD hab'_ne) ∈ G :=
            hG_sub _ (Or.inr ⟨a, ha, rfl⟩) _ (Or.inr ⟨A.sub a b', hab'_ne, rfl⟩)
          have hdiff_ne : E.sub (A.leftDivEnd hD ha) (A.leftDivEnd hD hab'_ne) ≠ E.zero := by
            intro h0
            rw [h0, E.zero_mul] at hhua
            exact E.zero_ne_one hhua.1
          rcases hdiff_G with h0 | ⟨e, he, he_eq⟩
          · exact False.elim (hdiff_ne h0)
          · have hinv_eq : E.sub (L a) (E.mul (E.mul (L a) (L b)) (L a)) = L e := by
              apply A.endNARing_isAssoc.inv_unique (a := A.leftDivEnd hD he)
              · rw [← he_eq]; exact hhua.1
              · exact A.leftMulEnd_mul_leftDivEnd hD he
            have hLaba : E.mul (E.mul (L a) (L b)) (L a) = L (A.sub a e) := by
              rw [← hL_sub, ← hinv_eq]
              exact (@sub_sub_cancel _ E.toAddCommGroup (L a)
              (E.mul (E.mul (L a) (L b)) (L a))).symm
            have hd_eq : A.sub a e = A.mul a (A.mul b a) := by
              have h1 := congrArg (fun T : AddMonoid.End R => T A.one) hLaba
              rw [hL_one_apply] at h1
              change A.mul a (A.mul b (A.mul a A.one)) = A.sub a e at h1
              rw [A.mul_one] at h1
              exact h1.symm
            have hx_eq := congrArg (fun T : AddMonoid.End R => T x) hLaba
            rw [hd_eq] at hx_eq
            exact hx_eq
  tfae_finish

/-- **Theorem 30.5.4.** For a division ring `A`, the following are equivalent:
1. `A` is alternative;
2. `A` is right-Bol;
3. `A` is right-inversive;
4. for any distinct `a, b ≠ 0`, there exists `c ≠ 0` such that
   `x / a - x / b = x / c` for all `x`. -/
theorem IsDivision.alt_right_tfae {A : NARing R} (hD : A.IsDivision) :
    List.TFAE
      [ A.IsAlt,
        A.IsRightBol,
        A.IsRightInversive,
        ∀ (a b : R) (ha : a ≠ A.zero) (hb : b ≠ A.zero), a ≠ b →
          ∃ (c : R) (hc : c ≠ A.zero),
            ∀ x : R, A.sub (A.rRightDiv hD x ha) (A.rRightDiv hD x hb) = A.rRightDiv hD x hc ] := by
  let : AddCommGroup R := A.toAddCommGroup
  have hDop : A.op.IsDivision := fun a ha b => ⟨(hD a ha b).2, (hD a ha b).1⟩
  have hop_div : ∀ (a : R) (ha : a ≠ A.zero) (x : R),
      A.op.rLeftDiv hDop ha x = A.rRightDiv hD x ha := fun a ha x =>
    A.rRightDiv_unique hD ha (A.op.mul_rLeftDiv hDop ha x)
  have hneg_div : ∀ (b : R) (hb : b ≠ A.zero) (hnb : A.neg b ≠ A.zero) (x : R),
        A.rRightDiv hD x hnb = A.neg (A.rRightDiv hD x hb) := fun b hb hnb x =>
      (A.rRightDiv_unique hD hnb (by
        rw [A.neg_mul, A.mul_neg, A.rRightDiv_mul]; exact neg_neg x)).symm
  have hop_neg : ∀ x : R, A.op.neg x = A.neg x := fun x =>
    (A.op.neg_unique (A.add_neg_cancel x)).symm
  have htfae := IsDivision.alt_left_tfae hDop
  have h1 : A.IsAlt ↔ A.op.IsAlt :=
    ⟨fun h => ⟨fun a b => h.2 b a, fun a b => h.1 b a⟩,
     fun h => ⟨fun a b => h.2 b a, fun a b => h.1 b a⟩⟩
  have h2 : A.IsRightBol ↔ A.op.IsLeftBol :=
    ⟨fun h a b x => h x a b, fun h x a b => h a b x⟩
  have h3 : A.IsRightInversive ↔ A.op.IsLeftInversive := Iff.rfl
  have h4 : (∀ (a b : R) (ha : a ≠ A.zero) (hb : b ≠ A.zero), a ≠ b →
      ∃ (c : R) (hc : c ≠ A.zero),
        ∀ x : R, A.sub (A.rRightDiv hD x ha) (A.rRightDiv hD x hb) = A.rRightDiv hD x hc) ↔
      (∀ (a b : R) (ha : a ≠ A.zero) (hb : b ≠ A.zero),
        A.op.add (A.op.rLeftDiv hDop ha A.one) (A.op.rLeftDiv hDop hb A.one) ≠ A.zero →
        ∃ (c : R) (hc : c ≠ A.zero),
          ∀ x : R, A.op.add (A.op.rLeftDiv hDop ha x) (A.op.rLeftDiv hDop hb x) =
            A.op.rLeftDiv hDop hc x) := by
    constructor
    · intro h a b ha hb hne
      have hnb : A.neg b ≠ A.zero := fun h0 => hb (neg_eq_zero.mp h0)
      have hab : a ≠ A.neg b := by
        intro heq
        apply hne
        rw [hop_div, hop_div]
        have h1 : A.rRightDiv hD A.one ha = A.neg (A.rRightDiv hD A.one hb) := by
          rw [← hop_div, ← hop_div, ← hop_neg, ← A.op.rLeftDiv_neg_left hDop hb hnb A.one]
          subst heq
          rfl
        rw [h1]
        exact A.neg_add_cancel _
      obtain ⟨c, hc, hcx⟩ := h a (A.neg b) ha hnb hab
      refine ⟨c, hc, fun x => ?_⟩
      rw [hop_div, hop_div, hop_div]
      have hneg : A.rRightDiv hD x hnb = A.neg (A.rRightDiv hD x hb) := by
        rw [← hop_div, ← hop_div]
        exact A.op.rLeftDiv_neg_left hDop hb hnb x
      have hx := hcx x
      rw [hneg, sub] at hx
      have hnn : A.neg (A.neg (A.rRightDiv hD x hb)) = A.rRightDiv hD x hb := neg_neg _
      rw [hnn] at hx
      exact hx
    · intro h a b ha hb hab
      have hnb : A.neg b ≠ A.zero := fun h0 => hb (neg_eq_zero.mp h0)
      have hne : A.op.add (A.op.rLeftDiv hDop ha A.one)
        (A.op.rLeftDiv hDop hnb A.one) ≠ A.zero := by
        intro h0
        rw [hop_div, hop_div, hneg_div b hb hnb A.one] at h0
        have heq : A.rRightDiv hD A.one ha = A.rRightDiv hD A.one hb :=
          A.sub_eq_zero.mp h0
        have h1 := A.rRightDiv_mul hD A.one ha
        have h2 := A.rRightDiv_mul hD A.one hb
        rw [heq] at h1
        have hnz : A.rRightDiv hD A.one hb ≠ A.zero := fun hz =>
          A.zero_ne_one (by rw [← h2, hz, A.zero_mul])
        exact hab ((hD _ hnz A.one).1.unique h1 h2)
      obtain ⟨c, hc, hcx⟩ := h a (A.neg b) ha hnb hne
      refine ⟨c, hc, fun x => ?_⟩
      have hx := hcx x
      rw [hop_div, hop_div, hop_div, hneg_div b hb hnb x] at hx
      exact hx
  tfae_have 1 ↔ 2 := h1.trans ((htfae.out 1 2).trans h2.symm)
  tfae_have 2 ↔ 3 := h2.trans ((htfae.out 2 3).trans h3.symm)
  tfae_have 3 ↔ 4 := h3.trans ((htfae.out 3 4).trans h4.symm)
  tfae_finish

/-! ### Nucleus and Centre (Exercise 30.5.5 and Proposition 30.5.6) -/

/-- The centre `Z(R) := {a ∈ N(R) : ∀ x ∈ R, [a, x] = 0}` of a ring `A` (§30.5). -/
def centre : Set R :=
  {a | a ∈ A.nucleus ∧ ∀ x : R, A.comm a x = A.zero}

/-- **Exercise 30.5.5 (1).** The nucleus `N(A)` of a ring `A` is an associative subring of `A`. -/
lemma nucleus_isSubring : A.IsSubring A.nucleus := by
  refine ⟨A.zero_mem_nucleus, A.one_mem_nucleus, fun _ ha => A.neg_mem_nucleus ha, ?_, ?_⟩
  · intro a ha b hb x y
    refine ⟨?_, ?_, ?_⟩
    · rw [A.assoc_add_left, (ha x y).1, (hb x y).1, A.add_zero]
    · rw [A.assoc_add_mid, (ha x y).2.1, (hb x y).2.1, A.add_zero]
    · rw [A.assoc_add_right, (ha x y).2.2, (hb x y).2.2, A.add_zero]
  · intro a ha b hb x y
    let : AddCommGroup R := A.toAddCommGroup
    refine ⟨?_, ?_, ?_⟩
    · have hT := A.teichmuller a b x y
      rw [(hb x y).1, A.mul_zero, (ha (A.mul b x) y).1, (ha b (A.mul x y)).1,
          (ha b x).1, A.zero_mul] at hT
      change (((0 - A.assoc (A.mul a b) x y) + 0) - 0) + 0 = 0 at hT
      exact neg_eq_zero.mp (by simpa only [zero_sub, _root_.add_zero, sub_zero] using hT)
    · have hT := A.teichmuller x a b y
      rw [(ha b y).1, A.mul_zero, (hb (A.mul x a) y).2.1, (ha x (A.mul b y)).2.1,
          (ha x b).2.1, A.zero_mul] at hT
      change (((0 - 0) + A.assoc x (A.mul a b) y) - 0) + 0 = 0 at hT
      simp only [sub_zero, _root_.zero_add, _root_.add_zero] at hT
      exact hT
    · have hT := A.teichmuller x y a b
      rw [(ha y b).2.1, A.mul_zero, (hb (A.mul x y) a).2.2, (hb x (A.mul y a)).2.2,
          (ha x y).2.2, A.zero_mul] at hT
      change (((0 - 0) + 0) - A.assoc x y (A.mul a b)) + 0 = 0 at hT
      exact neg_eq_zero.mp (by simpa only [sub_zero, _root_.add_zero, zero_sub] using hT)

lemma nucleus_isAssoc : (A.subringNARing A.nucleus_isSubring).IsAssoc :=
  fun x y z => Subtype.ext ((A.assoc_eq_zero_iff x.1 y.1 z.1).mp (x.2 y.1 z.1).1)

/-- **Exercise 30.5.5 (2).** The centre `Z(A)` of a ring `A` is a commutative associative
subring of `A`. -/
lemma centre_isSubring : A.IsSubring A.centre := by
  let : AddCommGroup R := A.toAddCommGroup
  refine ⟨⟨A.zero_mem_nucleus, fun x => by rw [A.comm_eq_zero_iff, A.zero_mul, A.mul_zero]⟩,
    ⟨A.one_mem_nucleus, fun x => by rw [A.comm_eq_zero_iff, A.one_mul, A.mul_one]⟩,
    ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨A.neg_mem_nucleus ha.1, fun x => ?_⟩
    rw [A.comm_eq_zero_iff, A.neg_mul, A.mul_neg, (A.comm_eq_zero_iff a x).mp (ha.2 x)]
  · intro a ha b hb
    refine ⟨A.nucleus_isSubring.2.2.2.1 a ha.1 b hb.1, fun x => ?_⟩
    rw [A.comm_add_left, ha.2 x, hb.2 x, A.add_zero]
  · intro a ha b hb
    refine ⟨A.nucleus_isSubring.2.2.2.2 a ha.1 b hb.1, fun x => ?_⟩
    rw [A.comm_eq_zero_iff]
    calc A.mul (A.mul a b) x = A.mul a (A.mul b x) :=
          (A.assoc_eq_zero_iff a b x).mp (ha.1 b x).1
      _ = A.mul a (A.mul x b) := by rw [(A.comm_eq_zero_iff b x).mp (hb.2 x)]
      _ = A.mul (A.mul a x) b := ((A.assoc_eq_zero_iff a x b).mp (ha.1 x b).1).symm
      _ = A.mul (A.mul x a) b := by rw [(A.comm_eq_zero_iff a x).mp (ha.2 x)]
      _ = A.mul x (A.mul a b) := (A.assoc_eq_zero_iff x a b).mp (hb.1 x a).2.2

lemma centre_isAssoc : (A.subringNARing A.centre_isSubring).IsAssoc :=
  fun x y z => Subtype.ext ((A.assoc_eq_zero_iff x.1 y.1 z.1).mp (x.2.1 y.1 z.1).1)

lemma centre_isComm : (A.subringNARing A.centre_isSubring).IsComm :=
  fun x y => Subtype.ext ((A.comm_eq_zero_iff x.1 y.1).mp (x.2.2 y.1))

/-- **Proposition 30.5.6.** For an alternative division ring `A`, the nucleus `N(A)` is an
associative division ring (a corps) and the centre `Z(A)` is a commutative associative
division ring (a field). -/
theorem IsAlt.nucleus_and_centre_division {A : NARing R} (hA : A.IsAlt) (hD : A.IsDivision) :
    (A.subringNARing A.nucleus_isSubring).IsDivision ∧
    (A.subringNARing A.centre_isSubring).IsDivision := by
  have hUI : A.IsUniquelyInvertible := (hA.division_tfae.out 1 2).mp hD
  have hNZD : A.HasNoZeroDivisors := hD.hasNoZeroDivisors
  have hmul_ne : ∀ x y : {u : R // u ≠ A.zero}, A.mul x.1 y.1 ≠ A.zero := by
    intro x y h
    rcases (A.hasNoZeroDivisors_iff.mp hNZD) x.1 y.1 h with hx | hy
    · exact x.2 hx
    · exact y.2 hy
  let opNZ : {u : R // u ≠ A.zero} → {u : R // u ≠ A.zero} → {u : R // u ≠ A.zero} :=
    fun x y => ⟨A.mul x.1 y.1, hmul_ne x y⟩
  let eNZ : {u : R // u ≠ A.zero} := ⟨A.one, A.zero_ne_one.symm⟩
  have hL : IsLoopOp opNZ eNZ := by
    refine ⟨fun x => ⟨Subtype.ext (A.mul_one x.1), Subtype.ext (A.one_mul x.1)⟩, fun a b => ?_⟩
    obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyu⟩⟩ := hD a.1 a.2 b.1
    have hx0 : x ≠ A.zero := fun h0 => b.2 (by rw [← hx, h0, A.mul_zero])
    have hy0 : y ≠ A.zero := fun h0 => b.2 (by rw [← hy, h0, A.zero_mul])
    exact ⟨⟨⟨x, hx0⟩, Subtype.ext hx, fun z hz =>
              Subtype.ext (hxu z.1 (congrArg Subtype.val hz))⟩,
           ⟨⟨y, hy0⟩, Subtype.ext hy, fun z hz =>
              Subtype.ext (hyu z.1 (congrArg Subtype.val hz))⟩⟩
  have hM : IsMoufangOp opNZ := fun x y z => Subtype.ext (hA.isMoufang x.1 y.1 z.1)
  have hinv_mem_nuc : ∀ (a : R) (ha : a ≠ A.zero), a ∈ A.nucleus →
      A.mulInv hUI ha ∈ A.nucleus := by
    intro a ha haN x y
    have hinv0 : A.mulInv hUI ha ≠ A.zero := fun h0 =>
      A.zero_ne_one (by rw [← A.mul_mulInv hUI ha, h0, A.mul_zero])
    by_cases hx : x = A.zero
    · subst hx
      simp only [assoc, A.zero_mul, A.mul_zero, sub, A.add_neg_cancel, and_self]
    · by_cases hy : y = A.zero
      · subst hy
        simp only [assoc, A.zero_mul, A.mul_zero, sub, A.add_neg_cancel, and_self]
      · have haxy : opNZ (opNZ ⟨a, ha⟩ ⟨x, hx⟩) ⟨y, hy⟩ = opNZ ⟨a, ha⟩ (opNZ ⟨x, hx⟩ ⟨y, hy⟩) :=
          Subtype.ext ((A.assoc_eq_zero_iff a x y).mp (haN x y).1)
        obtain ⟨H, hH, haH, hxH, hyH⟩ := moufang_theorem_general hL hM haxy
        have hinvH : ⟨A.mulInv hUI ha, hinv0⟩ ∈ H := by
          obtain ⟨u, huH, hua⟩ := (hH.1.2 ⟨a, ha⟩ haH eNZ hH.2.1).1
          have hu_eq : u = ⟨A.mulInv hUI ha, hinv0⟩ := by
            have h1 : A.mul a u.1 = A.one := congrArg Subtype.val hua
            have h2 : A.mul a (A.mulInv hUI ha) = A.one := A.mul_mulInv hUI ha
            exact Subtype.ext ((hD a ha A.one).1.unique h1 h2)
          rwa [← hu_eq]
        refine ⟨(A.assoc_eq_zero_iff _ _ _).mpr (congrArg Subtype.val
                  (hH.2.2 _ hinvH _ hxH _ hyH)),
                (A.assoc_eq_zero_iff _ _ _).mpr (congrArg Subtype.val
                  (hH.2.2 _ hxH _ hinvH _ hyH)),
                (A.assoc_eq_zero_iff _ _ _).mpr (congrArg Subtype.val
                  (hH.2.2 _ hxH _ hyH _ hinvH))⟩
  have hN_div : (A.subringNARing A.nucleus_isSubring).IsDivision := by
    have hN_alt : (A.subringNARing A.nucleus_isSubring).IsAlt :=
      A.nucleus_isAssoc.isAltOp
    refine (hN_alt.division_tfae.out 3 1).mp ?_
    intro a ha
    have ha0 : a.1 ≠ A.zero := fun h => ha (Subtype.ext h)
    exact ⟨⟨A.mulInv hUI ha0, hinv_mem_nuc a.1 ha0 a.2⟩,
      Subtype.ext (A.mul_mulInv hUI ha0), Subtype.ext (A.mulInv_mul hUI ha0)⟩
  have hZ_div : (A.subringNARing A.centre_isSubring).IsDivision := by
    have hZ_alt : (A.subringNARing A.centre_isSubring).IsAlt :=
      A.centre_isAssoc.isAltOp
    refine (hZ_alt.division_tfae.out 3 1).mp ?_
    intro z hz
    have hz0 : z.1 ≠ A.zero := fun h => hz (Subtype.ext h)
    have hinvN : A.mulInv hUI hz0 ∈ A.nucleus := hinv_mem_nuc z.1 hz0 z.2.1
    have hinvZ : A.mulInv hUI hz0 ∈ A.centre := by
      refine ⟨hinvN, fun x => ?_⟩
      rw [A.comm_eq_zero_iff]
      obtain ⟨y, hy, _⟩ := (hD z.1 hz0 x).1
      have hyz : A.mul y z.1 = x := by
        rw [← (A.comm_eq_zero_iff z.1 y).mp (z.2.2 y), hy]
      have h1 : A.mul z.1 (A.mul (A.mulInv hUI hz0) x) = A.mul z.1 y := by
        rw [← (A.assoc_eq_zero_iff z.1 (A.mulInv hUI hz0) x).mp (z.2.1 _ _).1,
            A.mul_mulInv hUI hz0, A.one_mul, hy]
      have hleft : A.mul (A.mulInv hUI hz0) x = y := (hD z.1 hz0 x).1.unique (by rwa [hy] at h1) hy
      have h2 : A.mul (A.mul x (A.mulInv hUI hz0)) z.1 = A.mul y z.1 := by
        rw [(A.assoc_eq_zero_iff x (A.mulInv hUI hz0) z.1).mp (z.2.1 _ _).2.2,
            A.mulInv_mul hUI hz0, A.mul_one, hyz]
      have hright : A.mul x (A.mulInv hUI hz0) = y :=
        (hD z.1 hz0 x).2.unique (by rwa [hyz] at h2) hyz
      rw [hleft, hright]
    exact ⟨⟨A.mulInv hUI hz0, hinvZ⟩,
      Subtype.ext (A.mul_mulInv hUI hz0), Subtype.ext (A.mulInv_mul hUI hz0)⟩
  exact ⟨hN_div, hZ_div⟩

end NARing

end Liner
