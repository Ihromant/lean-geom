import LeanGeom.Liner.AffineClassifications.DiagScalePowers
import LeanGeom.Liner.Loops

/-!
# Affine Planes of Scale Type `(\)` — Part 3 (§33.7: Prop 33.7.14 – Thm 33.7.19)

This file formalizes the additive loop properties of `(\)`-ternars and the characterization
theorem of Section 33.7:
- Proposition 33.7.14 (`isBackslash_negOne_props`)
- Proposition 33.7.15 (`isBackslash_plus_lcc_and_aut`)
- Proposition 33.7.16 (`isBackslash_plus_loop_props`)
- Theorem 33.7.19 (`isCorps_tfae_of_isHorizScale_isDiagScale`)
-/

namespace Liner

universe u

section Prop33_7_14_and_15

variable {R : Type u}

/-- Proposition 33.7.14 (1)–(6): Properties of `negOne := 1 ∓ 0` in a `(\)`-ternar. -/
theorem isBackslash_negOne_props {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :
    let n1 := M.lSub M.one M.zero
    (M.plus n1 M.one = M.zero ∧ M.plus M.one n1 = M.zero) ∧
    (∀ x y : R, M.plus (M.plus x y) n1 = M.plus x (M.plus y n1)) ∧
    (∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ x : R,
      M.lSub c x = M.plus (M.plus (M.dotInv c) x) n1 ∧
      M.lSub c x = M.plus (M.dotInv c) (M.plus x n1)) ∧
    (∀ c : R, c ≠ M.zero → c ≠ M.one → M.plus c n1 = M.lSub (M.dotInv c) M.zero) ∧
    (∀ a c : R, a ≠ M.zero → a ≠ M.one → c ≠ M.zero → c ≠ M.one →
      M.conjExp a c = M.plus c (M.plus a (M.lSub c M.zero))) ∧
    (∀ x : R, M.lSub M.one x = M.plus x n1) := by
  intro n1
  have hAD : M.IsAssocDot := hB.isAssocDot
  have hids := isBackslash_identities hB hSmall7
  have hadd0l : ∀ x, M.plus M.zero x = x := fun x => (M.operations_properties.1.1 x).1
  have hadd0r : ∀ x, M.plus x M.zero = x := fun x => (M.operations_properties.1.1 x).2
  have h5_comm : ∀ a, M.plus M.one a = M.plus a M.one := fun a => (hids.2.2.2.2.1 a M.zero).1
  have h5_assoc : ∀ a b, M.plus (M.plus a b) M.one = M.plus a (M.plus b M.one) :=
    fun a b => (hids.2.2.2.2.1 a b).2
  -- (1)
  have h1r : M.plus M.one n1 = M.zero := M.plus_lSub M.one M.zero
  have h1l : M.plus n1 M.one = M.zero := (h5_comm n1).symm.trans h1r
  -- (2)
  have h2 : ∀ x y : R, M.plus (M.plus x y) n1 = M.plus x (M.plus y n1) := by
    intro x y
    apply M.plus_right_cancel (a := M.one)
    rw [h5_assoc, h1l, hadd0r, h5_assoc, h5_assoc, h1l, hadd0r]
  -- (3)
  have h3 : ∀ c : R, c ≠ M.zero → c ≠ M.one → ∀ x : R,
      M.lSub c x = M.plus (M.plus (M.dotInv c) x) n1 ∧
      M.lSub c x = M.plus (M.dotInv c) (M.plus x n1) := by
    intro c hc0 hc1 x
    set y := M.lSub c x
    have hy : M.plus c y = x := M.plus_lSub c x
    have hy1 : M.plus y M.one = M.plus (M.dotInv c) x := by
      have h6 := hids.2.2.2.2.2.1 (M.dotInv c) (M.dotInv_ne_zero hc0) (M.dotInv_ne_one hAD hc1) y
      rw [M.dotInv_dotInv hAD c, hy] at h6
      exact (h5_comm y).symm.trans h6.symm
    have heq : y = M.plus (M.plus (M.dotInv c) x) n1 := by
      rw [← hy1, h2, h1r, hadd0r]
    exact ⟨heq, heq.trans (h2 (M.dotInv c) x)⟩
  -- (4)
  have h4 : ∀ c : R, c ≠ M.zero → c ≠ M.one → M.plus c n1 = M.lSub (M.dotInv c) M.zero := by
    intro c hc0 hc1
    have h := (h3 (M.dotInv c) (M.dotInv_ne_zero hc0) (M.dotInv_ne_one hAD hc1) M.zero).2
    rw [M.dotInv_dotInv hAD c, hadd0l] at h
    exact h.symm
  -- (5)
  have h5 : ∀ a c : R, a ≠ M.zero → a ≠ M.one → c ≠ M.zero → c ≠ M.one →
      M.conjExp a c = M.plus c (M.plus a (M.lSub c M.zero)) := by
    intro a c ha0 ha1 hc0 hc1
    rw [Ternar.conjExp, (h3 (M.dotInv a) (M.dotInv_ne_zero ha0)
      (M.dotInv_ne_one hAD ha1) (M.dotInv c)).2, M.dotInv_dotInv hAD a,
      h4 (M.dotInv c) (M.dotInv_ne_zero hc0) (M.dotInv_ne_one hAD hc1), M.dotInv_dotInv hAD c]
  -- (6)
  have h6 : ∀ x : R, M.lSub M.one x = M.plus x n1 := by
    intro x
    calc M.lSub M.one x = M.plus (M.lSub M.one x) M.zero := (hadd0r _).symm
      _ = M.plus (M.lSub M.one x) (M.plus M.one n1) := by rw [h1r]
      _ = M.plus (M.plus (M.lSub M.one x) M.one) n1 := (h2 _ _).symm
      _ = M.plus (M.plus M.one (M.lSub M.one x)) n1 := by rw [h5_comm]
      _ = M.plus x n1 := by rw [M.plus_lSub]
  exact ⟨⟨h1l, h1r⟩, h2, h3, h4, h5, h6⟩

private noncomputable def verticalTranslation {R : Type u} (M : Ternar R)
    (hLin : M.IsLinear) (c : R) (hc : ∀ x y : R, M.plus (M.plus x y) c = M.plus x (M.plus y c)) :
    LinerEquiv (TernarPlane M) (TernarPlane M) :=
  let e : TernarPlane M ≃ TernarPlane M :=
    { toFun := fun p => (p.1, M.plus p.2 c)
      invFun := fun p => (p.1, M.rSub p.2 c)
      left_inv := fun p => Prod.ext rfl (by dsimp only; exact M.plus_rSub p.2 c)
      right_inv := fun p => Prod.ext rfl (by dsimp only; exact M.rSub_plus p.2 c) }
  have h_line : ∀ S : Set (TernarPlane M),
      S ∈ TernarPlane.lineFamily M → e '' S ∈ TernarPlane.lineFamily M := by
    intro S hS
    rcases hS with ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · left; refine ⟨u, Set.ext fun p => ?_⟩
      simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
      exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq, fun hp => ⟨e.symm p, hp, e.apply_symm_apply p⟩⟩
    · right; refine ⟨u, M.plus v c, Set.ext fun p => ?_⟩
      simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        change M.plus q.2 c = M.T q.1 u (M.plus v c)
        rw [hq, (hLin q.1 u v).1, (hLin q.1 u (M.plus v c)).1, hc]
      · intro hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        change M.rSub p.2 c = M.T p.1 u v
        apply M.plus_right_cancel (a := c)
        rw [M.rSub_plus, hp, (hLin p.1 u (M.plus v c)).1, (hLin p.1 u v).1, hc]
  have h_inv_line : ∀ S : Set (TernarPlane M),
      S ∈ TernarPlane.lineFamily M → e.symm '' S ∈ TernarPlane.lineFamily M := by
    intro S hS
    rcases hS with ⟨u, rfl⟩ | ⟨u, v, rfl⟩
    · left; refine ⟨u, Set.ext fun p => ?_⟩
      simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
      exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq, fun hp => ⟨e p, hp, e.symm_apply_apply p⟩⟩
    · right; refine ⟨u, M.rSub v c, Set.ext fun p => ?_⟩
      simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        change M.rSub q.2 c = M.T q.1 u (M.rSub v c)
        apply M.plus_right_cancel (a := c)
        rw [M.rSub_plus, hq, (hLin q.1 u v).1, (hLin q.1 u (M.rSub v c)).1, hc, M.rSub_plus]
      · intro hp
        refine ⟨e p, ?_, e.symm_apply_apply p⟩
        change M.plus p.2 c = M.T p.1 u v
        rw [hp, (hLin p.1 u (M.rSub v c)).1, (hLin p.1 u v).1, hc, M.rSub_plus]
  ⟨e, fun {x y z} => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hxz => e.injective (h1 (congrArg e hxz)), fun hxz => ?_⟩
      obtain ⟨S, hS, hx, hy, hz⟩ := h2 (fun heq => hxz (e.injective heq))
      exact ⟨e.symm '' S, h_inv_line S hS,
        ⟨_, hx, e.symm_apply_apply x⟩,
        ⟨_, hy, e.symm_apply_apply y⟩,
        ⟨_, hz, e.symm_apply_apply z⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun hxz => congrArg e (h1 (e.injective hxz)), fun hxz => ?_⟩
      obtain ⟨S, hS, hx, hy, hz⟩ := h2 (fun heq => hxz (congrArg e heq))
      exact ⟨e '' S, h_line S hS,
        ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩⟩

/-- Proposition 33.7.15 (1)–(4) for a `(\)`-ternar `M`. -/
theorem isBackslash_plus_lcc_and_aut {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M)) :
    (∀ a b c : R,
      M.plus c (M.plus a b) = M.plus (M.plus c (M.plus a (M.lSub c M.zero))) (M.plus c b)) ∧
    (∀ a c : R, a ≠ M.zero → a ≠ M.one → c ≠ M.zero → c ≠ M.one → ∀ b : R,
      M.plus c (M.plus a b) = M.plus (M.conjExp a c) (M.plus c b)) ∧
    (∀ a b : R, a ≠ M.zero → a ≠ M.one → b ≠ M.zero → b ≠ M.one → ∀ x : R,
      M.conjExp (M.conjExp x a) b = M.rSub (M.plus b (M.plus a x)) (M.plus b a)) ∧
    (∀ a b : R, a ≠ M.zero → a ≠ M.one → b ≠ M.zero → b ≠ M.one →
      ∃ ψ : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M,
          ψ p = (M.rSub (M.plus b (M.plus a p.1)) (M.plus b a), M.plus b (M.plus a p.2))) := by
  have hLin : M.IsLinear := hB.isLinear
  have hAD : M.IsAssocDot := hB.isAssocDot
  have h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one := hB.exists_third
  have hids := isBackslash_identities hB hSmall7
  have hn1 := isBackslash_negOne_props hB hSmall7
  set n1 := M.lSub M.one M.zero
  have hadd0l : ∀ x, M.plus M.zero x = x := fun x => (M.operations_properties.1.1 x).1
  have hadd0r : ∀ x, M.plus x M.zero = x := fun x => (M.operations_properties.1.1 x).2
  have hmul0r : ∀ x, M.dot x M.zero = M.zero := fun x => (M.operations_properties.2.2.1.2.1 x).1
  have hmul1l : ∀ x, M.dot M.one x = x := fun x => (M.operations_properties.2.2.1.1 x).1
  have hmul1r : ∀ x, M.dot x M.one = x := fun x => (M.operations_properties.2.2.1.1 x).2
  have h5_comm : ∀ a, M.plus M.one a = M.plus a M.one := fun a => (hids.2.2.2.2.1 a M.zero).1
  have h5_assoc : ∀ a b, M.plus (M.plus a b) M.one = M.plus a (M.plus b M.one) :=
    fun a b => (hids.2.2.2.2.1 a b).2
  -- (1) c + (a + b) = (c + (a + c ∓ 0)) + (c + b)
  have h1 : ∀ a b c : R,
      M.plus c (M.plus a b) = M.plus (M.plus c (M.plus a (M.lSub c M.zero))) (M.plus c b) := by
    intro a b c
    by_cases ha0 : a = M.zero
    · subst ha0
      rw [hadd0l, hadd0l, M.plus_lSub, hadd0l]
    · by_cases hc0 : c = M.zero
      · subst hc0
        rw [hadd0l, M.lSub_zero_left, hadd0r, hadd0l, hadd0l]
      · by_cases ha1 : a = M.one
        · subst ha1
          have hleft : M.plus c (M.plus M.one (M.lSub c M.zero)) = M.one := by
            rw [h5_comm, ← h5_assoc, M.plus_lSub, hadd0l]
          rw [hleft, h5_comm (M.plus c b), h5_assoc, h5_comm b]
        · by_cases hc1 : c = M.one
          · subst hc1
            have hleft : M.plus M.one (M.plus a n1) = a := by
              rw [h5_comm, h5_assoc, hn1.1.1, hadd0r]
            rw [hleft, h5_comm b, ← h5_assoc, ← h5_comm (M.plus a b)]
          · have hci0 : M.dotInv c ≠ M.zero := M.dotInv_ne_zero hc0
            have hci1 : M.dotInv c ≠ M.one := M.dotInv_ne_one hAD hc1
            have h7 := hids.2.2.2.2.2.2.1 c hc0 hc1 M.zero b (M.dot (M.dotInv a) (M.dotInv c))
            rw [hmul0r, hadd0l, hmul0r, hadd0l, M.dit_zero_left, hAD.dot_assoc,
              M.dotInv_dot hAD hc0, hmul1r] at h7
            have hL : M.plus (M.plus c (M.lSub (M.dotInv a) b)) M.one = M.plus c (M.plus a b) := by
              rw [(hn1.2.2.1 (M.dotInv a) (M.dotInv_ne_zero ha0) (M.dotInv_ne_one hAD ha1) b).2,
                M.dotInv_dotInv hAD a, h5_assoc, h5_assoc, h5_assoc, hn1.1.1, hadd0r]
            have hR_mid : M.dot (M.dit c (M.dot (M.dotInv a) (M.dotInv c))) (M.dotInv c) =
                M.conjExp a c := by
              have hcs := M.conjExp_spec hB hSmall7 hc0 hc1
              have hα := M.backslashAlpha_spec hB hSmall7 hc0 hc1
              have hinv_eq : M.dotInv (M.conjExp (M.dotInv a) c) = M.conjExp a c := by
                rw [(hcs.2.2.1 (M.dotInv a)).2, M.dotInv_dotInv hAD a]
              rw [← hinv_eq, hcs.1 (M.dotInv a), M.dotInv_dotInv hAD a]
              have hα_a : M.backslashAlpha c (M.dot (M.dot c (M.dotInv a)) (M.dotInv c)) =
                  M.dot c (M.dit (M.dot c a) (M.dotInv c)) := by
                rw [hα.2.2.2.2.1, M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD,
                  M.dotInv_dotInv hAD c, M.dotInv_dotInv hAD a,
                  hAD.dot_assoc c (M.dot a (M.dotInv c)) c,
                  hAD.dot_assoc a (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1r]
              have hdit_inv : ∀ u v : R,
                  M.dotInv (M.dit u v) = M.dit (M.dotInv v) (M.dotInv u) := by
                intro u v
                have hα_inv : ∀ w : R,
                    M.dotInv (M.backslashAlpha c w) = M.backslashAlpha c (M.dotInv w) := by
                  intro w
                  have hw1 := (hcs.2.2.1 (M.dot (M.dot (M.dotInv c) w) c)).2
                  have hγ : ∀ t : R, M.conjExp t c =
                      M.backslashAlpha c (M.dot (M.dot c t) (M.dotInv c)) := by
                    intro t
                    rw [hcs.1 t, hα.2.2.2.2.1, M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD,
                      M.dotInv_dotInv hAD c, hAD.dot_assoc c (M.dot (M.dotInv t) (M.dotInv c)) c,
                      hAD.dot_assoc (M.dotInv t) (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1r]
                  rw [hγ, hγ] at hw1
                  have hsimp1 : M.dot (M.dot c (M.dot (M.dot (M.dotInv c) w) c)) (M.dotInv c) =
                      w := by
                    simp only [hAD.dot_assoc]
                    rw [← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0, hmul1l, hmul1r]
                  have hsimp2 : M.dot (M.dot c (M.dotInv (M.dot (M.dot (M.dotInv c) w) c)))
                      (M.dotInv c) = M.dotInv w := by
                    rw [M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c]
                    simp only [hAD.dot_assoc]
                    rw [← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0, hmul1l, hmul1r]
                  rwa [hsimp1, hsimp2] at hw1
                obtain ⟨u', rfl⟩ := hα.1.2 u
                obtain ⟨v', rfl⟩ := hα.1.2 v
                rw [← hα.2.2.1, hα_inv, hα_inv, hα_inv, M.dotInv_dot_mul hAD, hα.2.2.1]
              rw [M.dotInv_dot_mul hAD, hdit_inv, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c]
            have hR : M.plus (M.plus (M.dot (M.dit c (M.dot (M.dotInv a) (M.dotInv c)))
                (M.dotInv c)) (M.lSub (M.dotInv c) b)) M.one =
                M.plus (M.plus c (M.plus a (M.lSub c M.zero))) (M.plus c b) := by
              rw [hR_mid, (hn1.2.2.1 (M.dotInv c) hci0 hci1 b).2, M.dotInv_dotInv hAD c,
                h5_assoc, h5_assoc, h5_assoc, hn1.1.1, hadd0r, hn1.2.2.2.2.1 a c ha0 ha1 hc0 hc1]
            calc M.plus c (M.plus a b)
                = M.plus (M.plus c (M.lSub (M.dotInv a) b)) M.one := hL.symm
              _ = M.plus (M.plus (M.dot (M.dit c (M.dot (M.dotInv a) (M.dotInv c))) (M.dotInv c))
                    (M.lSub (M.dotInv c) b)) M.one := by rw [h7]
              _ = M.plus (M.plus c (M.plus a (M.lSub c M.zero))) (M.plus c b) := hR
  -- (2)
  have h2 : ∀ a c : R, a ≠ M.zero → a ≠ M.one → c ≠ M.zero → c ≠ M.one → ∀ b : R,
      M.plus c (M.plus a b) = M.plus (M.conjExp a c) (M.plus c b) := by
    intro a c ha0 ha1 hc0 hc1 b
    rw [h1 a b c, ← hn1.2.2.2.2.1 a c ha0 ha1 hc0 hc1]
  -- (3)
  have h3_prop : ∀ a b : R, a ≠ M.zero → a ≠ M.one → b ≠ M.zero → b ≠ M.one → ∀ x : R,
      M.conjExp (M.conjExp x a) b = M.rSub (M.plus b (M.plus a x)) (M.plus b a) := by
    intro a b ha0 ha1 hb0 hb1 x
    by_cases hx0 : x = M.zero
    · subst hx0
      rw [M.conjExp_zero hB hSmall7 ha0 ha1, M.conjExp_one hB hSmall7 hb0 hb1, hadd0r]
      exact M.rSub_unique (hadd0l _)
    · by_cases hx1 : x = M.one
      · subst hx1
        rw [M.conjExp_one hB hSmall7 ha0 ha1, M.conjExp_zero hB hSmall7 hb0 hb1]
        apply M.rSub_unique
        rw [h5_comm, h5_assoc]
      · have hxa0 : M.conjExp x a ≠ M.zero := by
          intro h0
          have h := ((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.1 x).1
          rw [h0, M.conjExp_zero hB hSmall7 (M.dotInv_ne_zero ha0) (M.dotInv_ne_one hAD ha1)] at h
          exact hx1 h.symm
        have hxa1 : M.conjExp x a ≠ M.one := by
          intro h1'
          have h := ((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.1 x).1
          rw [h1', M.conjExp_one hB hSmall7 (M.dotInv_ne_zero ha0) (M.dotInv_ne_one hAD ha1)] at h
          exact hx0 h.symm
        apply M.rSub_unique
        rw [← h2 (M.conjExp x a) b hxa0 hxa1 hb0 hb1 a,
          ((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.2.2.1 x hx0 hx1).1]
  -- (4) Construct ψ_{b,a} as an automorphism of TernarPlane M
  have h4 : ∀ a b : R, a ≠ M.zero → a ≠ M.one → b ≠ M.zero → b ≠ M.one →
      ∃ ψ : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M,
          ψ p = (M.rSub (M.plus b (M.plus a p.1)) (M.plus b a), M.plus b (M.plus a p.2)) := by
    intro a b ha0 ha1 hb0 hb1
    have hφc : ∀ c : R, c ≠ M.zero → c ≠ M.one →
        ∃ φ : LinerEquiv (TernarPlane M) (TernarPlane M),
          ∀ p : TernarPlane M,
            φ p = (M.plus c (M.lSub p.1 (M.dotInv c)), M.plus c (M.lSub p.1 p.2)) := by
      intro c hc0 hc1
      obtain ⟨hc, hhc⟩ := ((M.horizScale_tfae h3 (M.dotInv_ne_zero hc0)).out 3 2).mp
        (fun u v w => hB.1 u v w (M.dotInv c))
      obtain ⟨dc, hdc⟩ := ((M.diagScale_tfae h3 hLin hc1).out 3 2).mp
        (fun u v w => hB.2.1 u v c w)
      refine ⟨hc * dc * hc, fun p => ?_⟩
      rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, hhc, hdc, hhc]
      apply Prod.ext
      · change M.dot (M.dit c (M.dot p.1 (M.dotInv c))) (M.dotInv c) =
          M.plus c (M.lSub p.1 (M.dotInv c))
        have hcs := M.conjExp_spec hB hSmall7 hc0 hc1
        have hα := M.backslashAlpha_spec hB hSmall7 hc0 hc1
        have hdit_inv : ∀ u v : R, M.dotInv (M.dit u v) = M.dit (M.dotInv v) (M.dotInv u) := by
          intro u v
          have hα_inv : ∀ w : R,
              M.dotInv (M.backslashAlpha c w) = M.backslashAlpha c (M.dotInv w) := by
            intro w
            have hw1 := (hcs.2.2.1 (M.dot (M.dot (M.dotInv c) w) c)).2
            have hγ : ∀ t : R, M.conjExp t c =
                M.backslashAlpha c (M.dot (M.dot c t) (M.dotInv c)) := by
              intro t
              rw [hcs.1 t, hα.2.2.2.2.1, M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD,
                M.dotInv_dotInv hAD c, hAD.dot_assoc c (M.dot (M.dotInv t) (M.dotInv c)) c,
                hAD.dot_assoc (M.dotInv t) (M.dotInv c) c, M.dotInv_dot hAD hc0, hmul1r]
            rw [hγ, hγ] at hw1
            have hsimp1 : M.dot (M.dot c (M.dot (M.dot (M.dotInv c) w) c)) (M.dotInv c) =
                w := by
              simp only [hAD.dot_assoc]
              rw [← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0, hmul1l, hmul1r]
            have hsimp2 : M.dot (M.dot c (M.dotInv (M.dot (M.dot (M.dotInv c) w) c)))
                (M.dotInv c) = M.dotInv w := by
              rw [M.dotInv_dot_mul hAD, M.dotInv_dot_mul hAD, M.dotInv_dotInv hAD c]
              simp only [hAD.dot_assoc]
              rw [← hAD.dot_assoc c (M.dotInv c), M.dot_dotInv hc0, hmul1l, hmul1r]
            rwa [hsimp1, hsimp2] at hw1
          obtain ⟨u', rfl⟩ := hα.1.2 u
          obtain ⟨v', rfl⟩ := hα.1.2 v
          rw [← hα.2.2.1, hα_inv, hα_inv, hα_inv, M.dotInv_dot_mul hAD, hα.2.2.1]
        have heq : M.dotInv (M.conjExp p.1 c) =
            M.dot (M.dit c (M.dot p.1 (M.dotInv c))) (M.dotInv c) := by
          rw [hcs.1 p.1, M.dotInv_dot_mul hAD, hdit_inv, M.dotInv_dot_mul hAD,
            M.dotInv_dotInv hAD c, M.dotInv_dotInv hAD p.1]
        rw [← heq, (hcs.2.2.1 p.1).2, Ternar.conjExp, M.dotInv_dotInv hAD p.1]
      · change M.plus c (M.lSub (M.dot (M.dot p.1 (M.dotInv c)) c) p.2) =
          M.plus c (M.lSub p.1 p.2)
        rw [hAD.dot_assoc, M.dotInv_dot hAD hc0, hmul1r]
    obtain ⟨φa, hφa⟩ := hφc a ha0 ha1
    obtain ⟨φb, hφb⟩ := hφc b hb0 hb1
    -- Construct vertical translation T(x, y) = (x, y + 1)
    let T_equiv : TernarPlane M ≃ TernarPlane M :=
      { toFun := fun p => (p.1, M.plus p.2 M.one)
        invFun := fun p => (p.1, M.plus p.2 n1)
        left_inv := fun p => Prod.ext rfl (by dsimp only; rw [hn1.2.1, hn1.1.2, hadd0r])
        right_inv := fun p => Prod.ext rfl (by dsimp only; rw [h5_assoc, hn1.1.1, hadd0r]) }
    have hT_line : ∀ S : Set (TernarPlane M),
        S ∈ TernarPlane.lineFamily M → T_equiv '' S ∈ TernarPlane.lineFamily M := by
      intro S hS
      rcases hS with ⟨c, rfl⟩ | ⟨u, v, rfl⟩
      · left; refine ⟨c, Set.ext fun p => ?_⟩
        simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨T_equiv.symm p, hp, T_equiv.apply_symm_apply p⟩
      · right; refine ⟨u, M.plus v M.one, Set.ext fun p => ?_⟩
        simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq, rfl⟩
          change M.plus q.2 M.one = M.T q.1 u (M.plus v M.one)
          rw [hq, (hLin q.1 u v).1, (hLin q.1 u (M.plus v M.one)).1, h5_assoc]
        · intro hp
          refine ⟨T_equiv.symm p, ?_, T_equiv.apply_symm_apply p⟩
          change M.plus p.2 n1 = M.T p.1 u v
          have hp' : p.2 = M.plus (M.T p.1 u v) M.one := by
            rw [hp, (hLin p.1 u (M.plus v M.one)).1, (hLin p.1 u v).1, ← h5_assoc]
          rw [hp', hn1.2.1, hn1.1.2, hadd0r]
    have hT_inv_line : ∀ S : Set (TernarPlane M), IsLine S → IsLine (T_equiv.symm '' S) := by
      intro S hS
      rw [TernarPlane.isLine_iff] at hS ⊢
      rcases hS with ⟨c, rfl⟩ | ⟨u, v, rfl⟩
      · left; refine ⟨c, Set.ext fun p => ?_⟩
        simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨T_equiv p, hp, T_equiv.symm_apply_apply p⟩
      · right; refine ⟨u, M.plus v n1, Set.ext fun p => ?_⟩
        simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨q, hq, rfl⟩
          change M.plus q.2 n1 = M.T q.1 u (M.plus v n1)
          rw [hq, (hLin q.1 u v).1, (hLin q.1 u (M.plus v n1)).1, hn1.2.1]
        · intro hp
          refine ⟨T_equiv p, ?_, T_equiv.symm_apply_apply p⟩
          change M.plus p.2 M.one = M.T p.1 u v
          have hp' : p.2 = M.plus (M.T p.1 u v) n1 := by
            rw [hp, (hLin p.1 u (M.plus v n1)).1, (hLin p.1 u v).1, ← hn1.2.1]
          rw [hp', h5_assoc, hn1.1.1, hadd0r]
    let T := verticalTranslation M hLin M.one h5_assoc
    refine ⟨T * φb * φa, fun p => ?_⟩
    rw [LinerEquiv.mul_apply, LinerEquiv.mul_apply, hφb (φa p), hφa p]
    change (M.plus b (M.lSub (M.plus a (M.lSub p.1 (M.dotInv a))) (M.dotInv b)),
      M.plus (M.plus b (M.lSub (M.plus a (M.lSub p.1 (M.dotInv a)))
        (M.plus a (M.lSub p.1 p.2)))) M.one) = _
    apply Prod.ext
    · have hx : M.plus b (M.lSub (M.plus a (M.lSub p.1 (M.dotInv a))) (M.dotInv b)) =
          M.conjExp (M.conjExp p.1 a) b := by
        have h1' : M.plus a (M.lSub p.1 (M.dotInv a)) = M.dotInv (M.conjExp p.1 a) := by
          rw [((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.1 p.1).2, Ternar.conjExp,
            M.dotInv_dotInv hAD p.1]
        rw [h1']; rfl
      rw [hx, h3_prop a b ha0 ha1 hb0 hb1 p.1]
    · have hy : M.plus b (M.lSub (M.plus a (M.lSub p.1 (M.dotInv a)))
          (M.plus a (M.lSub p.1 p.2))) = M.plus (M.plus b (M.plus a p.2)) n1 := by
        by_cases hp1_0 : p.1 = M.zero
        · rw [hp1_0, M.lSub_zero_left, M.lSub_zero_left, (hids.2.2.1 a ha0 ha1).1,
            hn1.2.2.2.2.2, ← hn1.2.1]
        · by_cases hp1_1 : p.1 = M.one
          · have h0' : M.plus a (M.lSub M.one (M.dotInv a)) = M.zero := by
              rw [← (hids.2.2.1 a ha0 ha1).2, Ternar.dit, M.dotInv_dot hAD ha0]
            rw [hp1_1, h0', M.lSub_zero_left, hn1.2.2.2.2.2, hn1.2.1, hn1.2.1]
          · have h1' : M.plus a (M.lSub p.1 (M.dotInv a)) = M.dotInv (M.conjExp p.1 a) := by
              rw [((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.1 p.1).2, Ternar.conjExp,
                M.dotInv_dotInv hAD p.1]
            have hxa0 : M.conjExp p.1 a ≠ M.zero := by
              intro h0
              have h := ((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.1 p.1).1
              rw [h0, M.conjExp_zero hB hSmall7 (M.dotInv_ne_zero ha0)
                (M.dotInv_ne_one hAD ha1)] at h
              exact hp1_1 h.symm
            have hxa1 : M.conjExp p.1 a ≠ M.one := by
              intro h1''
              have h := ((M.conjExp_spec hB hSmall7 ha0 ha1).2.2.1 p.1).1
              rw [h1'', M.conjExp_one hB hSmall7 (M.dotInv_ne_zero ha0)
                (M.dotInv_ne_one hAD ha1)] at h
              exact hp1_0 h.symm
            rw [h1', (hn1.2.2.1 (M.dotInv (M.conjExp p.1 a)) (M.dotInv_ne_zero hxa0)
              (M.dotInv_ne_one hAD hxa1) _).1, M.dotInv_dotInv hAD,
              ← h2 p.1 a hp1_0 hp1_1 ha0 ha1, M.plus_lSub, ← hn1.2.1]
      rw [hy, h5_assoc, hn1.1.1, hadd0r]
  exact ⟨h1, h2, h3_prop, h4⟩

end Prop33_7_14_and_15

section Prop33_7_16_and_Thm33_7_19

variable {R : Type u}

/-- Proposition 33.7.16 (1)–(6): Properties of the plus loop `(R, +)` of a `(\)`-ternar `M`
(with torsion-free dot group `hTF`). -/
theorem isBackslash_plus_loop_props {M : Ternar R} (hB : M.IsBackslashTernar)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    (hTF : ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :
    IsLCCOp M.plus ∧
    {x : R | ∀ a : R, M.plus x a = M.plus a x} = {M.zero, M.one} ∧
    (leftNucleus M.plus = middleNucleus M.plus ∧
      leftNucleus M.plus ⊆ rightNucleus M.plus ∧
      rightNucleus M.plus = {M.zero, M.one}) ∧
    M.plus M.one M.one = M.zero ∧
    (IsLeftInversiveOp M.plus ↔ M.one ∈ leftNucleus M.plus) ∧
    (¬ IsRCCOp M.plus ∧ ¬ IsReversiveOp M.plus M.zero ∧ ¬ IsInversiveOp M.plus) := by
  have hLin : M.IsLinear := hB.isLinear
  have hAD : M.IsAssocDot := hB.isAssocDot
  have h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one := hB.exists_third
  have hids := isBackslash_identities hB hSmall7
  have h15 := isBackslash_plus_lcc_and_aut hB hSmall7
  have hadd0l : ∀ x, M.plus M.zero x = x := fun x => (M.operations_properties.1.1 x).1
  have hadd0r : ∀ x, M.plus x M.zero = x := fun x => (M.operations_properties.1.1 x).2
  have h5_comm : ∀ a, M.plus M.one a = M.plus a M.one := fun a => (hids.2.2.2.2.1 a M.zero).1
  have h5_assoc : ∀ a b, M.plus (M.plus a b) M.one = M.plus a (M.plus b M.one) :=
    fun a b => (hids.2.2.2.2.1 a b).2
  have hloop : IsLoopOp M.plus M.zero :=
    ⟨fun x => (M.operations_properties.1.1 x).symm,
      fun a b => ⟨M.operations_properties.1.2.2 a b, M.operations_properties.1.2.1 a b⟩⟩
  -- (1) (R, +) is LCC
  have hLCC : IsLCCOp M.plus := fun c a =>
    ⟨M.plus c (M.plus a (M.lSub c M.zero)), fun b => h15.1 a b c⟩
  -- (2) commutative center = {0, 1}
  have hZ : {x : R | ∀ a : R, M.plus x a = M.plus a x} = {M.zero, M.one} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hc
      by_contra hnot
      push Not at hnot
      have h13 := (M.conjExp_frac_and_sq_ne hB hSmall7 hTF hnot.1 hnot.2).1 2 1
        (by omega) (by omega) (by omega)
      have hcomm : M.plus (M.ditPow (M.dotPow c 2) 1) c = M.plus c (M.ditPow (M.dotPow c 2) 1) :=
        (hc _).symm
      rw [h13.2.2.2] at hcomm
      exact h13.2.2.1 (M.plus_left_cancel hcomm)
    · rintro (rfl | rfl) a
      · rw [hadd0l, hadd0r]
      · exact h5_comm a
  -- (3a) N_λ = N_μ ⊆ {0, 1}
  have hNlm : leftNucleus M.plus = middleNucleus M.plus :=
    (lcc_leftNucleus_eq_middleNucleus_normalSubgroup hloop hLCC).1
  have hNlm_sub : leftNucleus M.plus ⊆ {M.zero, M.one} := by
    intro a ha
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have ha_mid : a ∈ middleNucleus M.plus := hNlm ▸ ha
    have hInf : Infinite R := hB.infinite hTF
    -- Pick b ∉ {0, 1} with b + a ∉ {0, 1} (by infinitude of R)
    obtain ⟨b, hb_not⟩ : ∃ b : R,
        b ≠ M.zero ∧ b ≠ M.one ∧ M.plus b a ≠ M.zero ∧ M.plus b a ≠ M.one := by
      let bad : Set R :=
        {M.zero, M.one, M.rSub M.zero a, M.rSub M.one a}
      have hfin : bad.Finite :=
        Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton _)))
      obtain ⟨b, hb⟩ := (Set.infinite_univ.sdiff hfin).nonempty
      refine ⟨b, fun h => hb.2 (by simp [bad, h]), fun h => hb.2 (by simp [bad, h]),
        fun h => hb.2 (by simp [bad, M.rSub_unique h]),
        fun h => hb.2 (by simp [bad, M.rSub_unique h])⟩
    have hba0 : M.plus b a ≠ M.zero := hb_not.2.2.1
    have hba1 : M.plus b a ≠ M.one := hb_not.2.2.2
    -- For any x ∉ {0, 1}, (x^a)^b = x^(b + a)
    have hpow_eq : ∀ x : R, x ≠ M.zero → x ≠ M.one →
        M.conjExp (M.conjExp x a) b = M.conjExp x (M.plus b a) := by
      intro x hx0 hx1
      rw [h15.2.2.1 a b hnot.1 hnot.2 hb_not.1 hb_not.2.1 x, ha_mid b x,
        ((M.conjExp_spec hB hSmall7 hba0 hba1).2.2.2.2.1 x hx0 hx1).2]
    obtain ⟨x, hx0, hx1⟩ := h3
    set c := M.conjExp x (M.plus b a)
    have hc0 : c ≠ M.zero := by
      intro h0
      have h := ((M.conjExp_spec hB hSmall7 hba0 hba1).2.2.1 x).1
      dsimp only [c] at h0
      rw [h0, M.conjExp_zero hB hSmall7 (M.dotInv_ne_zero hba0) (M.dotInv_ne_one hAD hba1)] at h
      exact hx1 h.symm
    have hc1 : c ≠ M.one := by
      intro h1'
      have h := ((M.conjExp_spec hB hSmall7 hba0 hba1).2.2.1 x).1
      dsimp only [c] at h1'
      rw [h1', M.conjExp_one hB hSmall7 (M.dotInv_ne_zero hba0) (M.dotInv_ne_one hAD hba1)] at h
      exact hx0 h.symm
    have hxx0 : M.dot x x ≠ M.zero := M.dot_ne_zero hx0 hx0
    have hxx1 : M.dot x x ≠ M.one := by
      have h := hTF x hx1 2 (by omega)
      change M.dot (M.dot M.one x) x ≠ M.one at h
      rwa [(M.operations_properties.2.2.1.1 x).1] at h
    have h1' : M.conjExp (M.dot x x) (M.plus b a) = M.dit c c :=
      ((M.conjExp_spec hB hSmall7 hba0 hba1).2.1 x x).1
    have h2' : M.conjExp (M.dot x x) (M.plus b a) = M.dot c c := by
      rw [← hpow_eq (M.dot x x) hxx0 hxx1,
        ((M.conjExp_spec hB hSmall7 hnot.1 hnot.2).2.1 x x).1,
        ((M.conjExp_spec hB hSmall7 hb_not.1 hb_not.2.1).2.1 _ _).2,
        hpow_eq x hx0 hx1]
    exact (M.conjExp_frac_and_sq_ne hB hSmall7 hTF hc0 hc1).2 (h2'.symm.trans h1')
  -- (3b) N_ρ = {0, 1}
  have hNr : rightNucleus M.plus = {M.zero, M.one} := by
    ext c
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hc_nr
      by_contra hnot
      push Not at hnot
      have hc0 : c ≠ M.zero := hnot.1
      have hc1 : c ≠ M.one := hnot.2
      -- T_c(x, y) = (x, y + c) is an automorphism of TernarPlane M
      let Tc_equiv : TernarPlane M ≃ TernarPlane M :=
        { toFun := fun p => (p.1, M.plus p.2 c)
          invFun := fun p => (p.1, M.rSub p.2 c)
          left_inv := fun p => Prod.ext rfl (M.plus_rSub p.2 c)
          right_inv := fun p => Prod.ext rfl (M.rSub_plus p.2 c) }
      have hTc_line : ∀ S : Set (TernarPlane M), IsLine S → IsLine (Tc_equiv '' S) := by
        intro S hS
        rw [TernarPlane.isLine_iff] at hS ⊢
        rcases hS with ⟨u, rfl⟩ | ⟨u, v, rfl⟩
        · left; refine ⟨u, Set.ext fun p => ?_⟩
          simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
          exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq,
            fun hp => ⟨(p.1, M.rSub p.2 c), hp, Prod.ext rfl (M.rSub_plus p.2 c)⟩⟩
        · right; refine ⟨u, M.plus v c, Set.ext fun p => ?_⟩
          simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨q, hq, rfl⟩
            change M.plus q.2 c = M.T q.1 u (M.plus v c)
            rw [hq, (hLin q.1 u v).1, (hLin q.1 u (M.plus v c)).1, hc_nr]
          · intro hp
            refine ⟨(p.1, M.rSub p.2 c), ?_, Prod.ext rfl (M.rSub_plus p.2 c)⟩
            change M.rSub p.2 c = M.T p.1 u v
            apply M.plus_right_cancel (a := c)
            rw [M.rSub_plus, hp, (hLin p.1 u (M.plus v c)).1, (hLin p.1 u v).1, hc_nr]
      have hTc_inv_line : ∀ S : Set (TernarPlane M), IsLine S → IsLine (Tc_equiv.symm '' S) := by
        intro S hS
        rw [TernarPlane.isLine_iff] at hS ⊢
        rcases hS with ⟨u, rfl⟩ | ⟨u, v, rfl⟩
        · left; refine ⟨u, Set.ext fun p => ?_⟩
          simp only [Set.mem_image, TernarPlane.vertLine, Set.mem_ofPred_eq]
          exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq,
            fun hp => ⟨(p.1, M.plus p.2 c), hp, Prod.ext rfl (M.plus_rSub p.2 c)⟩⟩
        · right; refine ⟨u, M.rSub v c, Set.ext fun p => ?_⟩
          simp only [Set.mem_image, TernarPlane.nonVertLine, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨q, hq, rfl⟩
            change M.rSub q.2 c = M.T q.1 u (M.rSub v c)
            apply M.plus_right_cancel (a := c)
            rw [M.rSub_plus, hq, (hLin q.1 u v).1, (hLin q.1 u (M.rSub v c)).1, ← hc_nr,
              M.rSub_plus]
          · intro hp
            refine ⟨(p.1, M.plus p.2 c), ?_, Prod.ext rfl (M.plus_rSub p.2 c)⟩
            change M.plus p.2 c = M.T p.1 u v
            rw [hp, (hLin p.1 u (M.rSub v c)).1, (hLin p.1 u v).1, ← hc_nr, M.rSub_plus]
      let Tc := verticalTranslation M hLin c (fun x y => (hc_nr x y).symm)
      -- Choose n ∈ {2, 3} with c^(n^2) ≠ 1 ∓ c
      have h49 : M.dotPow c 4 ≠ M.dotPow c 9 := by
        intro heq
        have h1' : M.dot (M.dotPow c 4) (M.dotPow c 5) = M.dot (M.dotPow c 4) M.one := by
          rw [← M.dotPow_add hAD c 4 5, (M.operations_properties.2.2.1.1 _).2, heq]
        exact hTF c hc1 5 (by omega) (M.dot_left_cancel (M.dotPow_ne_zero hc0 4) h1')
      obtain ⟨n, hn23, hne_1c⟩ : ∃ n : ℕ, (n = 2 ∨ n = 3) ∧
        M.dotPow c (n * n) ≠ M.lSub M.one c := by
        by_cases h4 : M.dotPow c 4 = M.lSub M.one c
        · exact ⟨3, Or.inr rfl, fun h9 => h49 (h4.trans h9.symm)⟩
        · exact ⟨2, Or.inl rfl, h4⟩
      set b := M.dotPow c (n * n)
      have hnn_pos : 0 < n * n := by rcases hn23 with rfl | rfl <;> omega
      have hb0 : b ≠ M.zero := M.dotPow_ne_zero hc0 (n * n)
      have hb1 : b ≠ M.one := hTF c hc1 (n * n) hnn_pos
      have hbc : b ≠ c := by
        intro heq
        have h1' : M.dot c (M.dotPow c (n * n - 1)) = M.dot c M.one := by
          have hadd := M.dotPow_add hAD c 1 (n * n - 1)
          rw [M.dotPow_one, Nat.add_sub_of_le (by rcases hn23 with rfl | rfl <;> omega)] at hadd
          rw [← hadd, (M.operations_properties.2.2.1.1 c).2]
          exact heq
        exact hTF c hc1 (n * n - 1) (by rcases hn23 with rfl | rfl <;> omega)
          (M.dot_left_cancel hc0 h1')
      set a := M.rSub c b
      have hab : M.plus a b = c := M.rSub_plus c b
      have ha0 : a ≠ M.zero := fun h0 => hbc (by rw [← hab, h0, hadd0l])
      have ha1 : a ≠ M.one := fun h1' => hne_1c (M.lSub_unique (h1' ▸ hab))
      obtain ⟨ψ, hψ⟩ := h15.2.2.2 b a hb0 hb1 ha0 ha1
      set φ := Tc⁻¹ * ψ
      let f : R → R := fun x => M.rSub (M.plus a (M.plus b x)) c
      have hφ_eq : ∀ p : TernarPlane M, φ p = (f p.1, f p.2) := by
        intro p
        rw [LinerEquiv.mul_apply, hψ, hab]
        rfl
      -- f is a bijection R ≃ R fixing 0, 1, c, hence a TernarEquiv M M
      let f_equiv : R ≃ R :=
        { toFun := f
          invFun := fun y => (φ.symm (y, M.zero)).1
          left_inv := fun x => by
            have h : φ.symm.toFun (φ.toFun (x, M.zero)) = (x, M.zero) :=
              φ.toEquiv.symm_apply_apply (x, M.zero)
            rw [hφ_eq (x, M.zero)] at h
            have hf0 : f M.zero = M.zero := by
              dsimp only [f]; rw [hadd0r, hab]; exact (M.rSub_unique (hadd0l c)).symm
            rw [hf0] at h
            exact congrArg Prod.fst h
          right_inv := fun y => by
            have h := φ.apply_symm_apply (y, M.zero)
            rw [hφ_eq] at h
            exact congrArg Prod.fst h }
      have hf0 : f M.zero = M.zero := by
        dsimp only [f]; rw [hadd0r, hab]; exact (M.rSub_unique (hadd0l c)).symm
      have hf1 : f M.one = M.one := by
        dsimp only [f]; rw [← h5_assoc, hab, ← h5_comm c]; exact (M.rSub_unique rfl).symm
      have hfc : f c = c := by
        dsimp only [f]; rw [hc_nr, hab]; exact (M.rSub_unique rfl).symm
      obtain ⟨G, hG, _⟩ := TernarIsotopism.ofLinerEquiv f_equiv f_equiv hf0 φ hφ_eq
      have hGf : ∀ u : R, G u = f u := by
        intro u
        have h := hG M.one u M.zero
        change f (M.T M.one u M.zero) = M.T (f M.one) (G u) (f M.zero) at h
        rw [M.t1_one_left, hf1, hf0, M.t1_one_left] at h
        exact h.symm
      let f_aut : TernarEquiv M M :=
        { toEquiv := f_equiv
          map_T := fun x u v => by
            have h := hG x u v
            rw [hGf] at h
            exact h }
      have hsub : M.IsSubternar {x : R | f_aut x = x} := M.isSubternar_fixedPoints f_aut
      have hcn_fix : f (M.dotPow c n) = M.dotPow c n := by
        have hpow_mem : ∀ k : ℕ, M.dotPow c k ∈ {x : R | f_aut x = x} := by
          intro k
          induction k with
          | zero => exact hf1
          | succ k' ih => exact hsub.T_mem ih hfc hsub.zero_mem
        exact hpow_mem n
      -- Compute c^(c^n) = c^(n^2) = b
      have hcn0 : M.dotPow c n ≠ M.zero := M.dotPow_ne_zero hc0 n
      have hn_pos : 0 < n := by rcases hn23 with rfl | rfl <;> omega
      have hcn1 : M.dotPow c n ≠ M.one := hTF c hc1 n hn_pos
      have hpow := M.dotPow_ditPow_cancel hB hSmall7 hTF
      have hc_cn : M.conjExp c (M.dotPow c n) = b := by
        calc M.conjExp c (M.dotPow c n)
            = M.conjExp (M.ditPow (M.dotPow c n) n) (M.dotPow c n) := by rw [(hpow n hn_pos c).2]
          _ = M.dotPow (M.conjExp (M.dotPow c n) (M.dotPow c n)) n :=
              M.conjExp_ditPow hB hSmall7 hcn0 hcn1 (M.dotPow c n) n
          _ = M.dotPow (M.dotPow c n) n := by
              rw [(M.conjExp_spec hB hSmall7 hcn0 hcn1).2.2.2.2.2.1]
          _ = b := M.dotPow_mul hAD c n n
      have hcontra : M.plus a (M.plus b (M.dotPow c n)) = M.plus b (M.dotPow c n) := by
        calc M.plus a (M.plus b (M.dotPow c n))
            = M.plus (f (M.dotPow c n)) c := (M.rSub_plus _ _).symm
          _ = M.plus (M.dotPow c n) c := by rw [hcn_fix]
          _ = M.plus b (M.dotPow c n) :=
              ((M.conjExp_spec hB hSmall7 hcn0 hcn1).2.2.2.2.1 c hc0 hc1).1.symm.trans
                (by rw [hc_cn])
      exact ha0 (M.plus_right_cancel (hcontra.trans (hadd0l _).symm))
    · rintro (rfl | rfl) x y
      · rw [hadd0r, hadd0r]
      · exact (h5_assoc x y).symm
  have hNlm_sub_Nr : leftNucleus M.plus ⊆ rightNucleus M.plus := hNr ▸ hNlm_sub
  -- (4) 1 + 1 = 0
  have h11 : M.plus M.one M.one = M.zero := by
    have h1_nr : M.one ∈ rightNucleus M.plus := hNr ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    have h11_nr : M.plus M.one M.one ∈ rightNucleus M.plus := fun x y => by
      rw [h1_nr y M.one, h1_nr x (M.plus y M.one), h1_nr x y, h1_nr (M.plus x y) M.one]
    rw [hNr] at h11_nr
    rcases h11_nr with h0 | h1'
    · exact h0
    · exfalso
      exact M.zero_ne_one (M.plus_left_cancel (h1'.trans (hadd0r M.one).symm)).symm
  -- (5) left-inversive ↔ 1 ∈ N_λ
  have h5_equiv : IsLeftInversiveOp M.plus ↔ M.one ∈ leftNucleus M.plus := by
    constructor
    · intro hLI x y
      by_cases hx0 : x = M.zero
      · subst hx0; rw [hadd0l, hadd0r]
      · by_cases hx1 : x = M.one
        · subst hx1
          rw [h5_comm (M.plus M.one y), h5_comm y, h5_assoc, h11, hadd0l, hadd0r]
        · have hx1_zero : M.plus (M.dotInv x) (M.plus M.one x) = M.zero := by
            rw [h5_comm x, ← h5_assoc]
            have hxi := (hids.2.2.1 (M.dotInv x) (M.dotInv_ne_zero hx0)
              (M.dotInv_ne_one hAD hx1)).1
            rw [M.dotInv_dotInv hAD x] at hxi
            rw [hxi, h11]
          have hUI : IsUniquelyInvertibleOp M.plus M.zero :=
            (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hloop).mp
              (isInvertibleOp_of_left_or_right_inversive hloop.1 (Or.inl hLI))
          have hinv_eq : twoSidedInv hUI (M.dotInv x) = M.plus M.one x := by
            have h := leftInversive_twoSidedInv hloop hLI hUI (M.dotInv x) (M.plus M.one x)
            rw [hx1_zero, hadd0r] at h
            exact h
          set z := M.plus M.one (M.plus x y)
          have hxz : M.plus (M.dotInv x) z = y := by
            dsimp only [z]
            rw [h5_comm (M.plus x y), h5_assoc]
            have h6 := hids.2.2.2.2.2.1 (M.dotInv x) (M.dotInv_ne_zero hx0)
              (M.dotInv_ne_one hAD hx1) (M.plus y M.one)
            rw [M.dotInv_dotInv hAD x] at h6
            rw [h6, h5_comm (M.plus y M.one), h5_assoc, h11, hadd0r]
          have hres := leftInversive_twoSidedInv hloop hLI hUI (M.dotInv x) z
          rw [hinv_eq, hxz] at hres
          exact hres.symm
    · intro h1_nl c
      by_cases hc0 : c = M.zero
      · subst hc0; exact ⟨M.zero, fun x => by rw [hadd0l, hadd0l]⟩
      · by_cases hc1 : c = M.one
        · subst hc1; exact ⟨M.one, fun x => by rw [h1_nl, h11, hadd0l]⟩
        · refine ⟨M.plus M.one (M.dotInv c), fun x => ?_⟩
          have h6 := hids.2.2.2.2.2.1 (M.dotInv c) (M.dotInv_ne_zero hc0)
            (M.dotInv_ne_one hAD hc1) x
          rw [M.dotInv_dotInv hAD c] at h6
          rw [← h1_nl, h6, h1_nl, h11, hadd0l]
  -- (6) ¬ IsRCCOp, ¬ IsReversiveOp, ¬ IsInversiveOp
  have hnotRCC : ¬ IsRCCOp M.plus := by
    intro hRCC
    have hCC : IsCCOp M.plus := ⟨hLCC, hRCC⟩
    obtain ⟨⟨hN1, hN2, hN3⟩, hSG, hN, hQcomm, _⟩ :=
      cc_nucleus_normalSubgroup_and_quotient_abelian hloop hCC
    have hN_eq : nucleus M.plus = {M.zero, M.one} := hN1.trans (hN2.trans (hN3.trans hNr))
    have h1_nl : M.one ∈ leftNucleus M.plus := by
      rw [← hN1, hN_eq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    -- In quotient R/N, x + y ≡ y + x, so y + x ∈ {x + y, 1 + (x + y)}
    have hcomm_or : ∀ x y : R,
        M.plus y x = M.plus x y ∨ M.plus y x = M.plus M.one (M.plus x y) := by
      intro x y
      have hq : Quotient.mk (@normalSubloopSetoid R M.plus (nucleus M.plus)) (M.plus y x) =
          Quotient.mk (@normalSubloopSetoid R M.plus (nucleus M.plus)) (M.plus x y) :=
        hQcomm (Quotient.mk _ y) (Quotient.mk _ x)
      have hcos : leftCoset M.plus (M.plus y x) (nucleus M.plus) =
          leftCoset M.plus (M.plus x y) (nucleus M.plus) := Quotient.exact hq
      have hmem : M.plus y x ∈ leftCoset M.plus (M.plus x y) (nucleus M.plus) := by
        rw [← hcos]
        exact ⟨M.zero, hN_eq ▸ Set.mem_insert _ _, hadd0r _⟩
      rcases hmem with ⟨k, hk, heq⟩
      rw [hN_eq] at hk
      rcases hk with rfl | rfl
      · exact Or.inl (heq.symm.trans (hadd0r _))
      · exact Or.inr (heq.symm.trans (h5_comm _).symm)
    -- Claim 33.7.17: for x, c ∉ {0, 1}, x^c = x if x + c = c + x, else 1 + x
    have hclaim17 : ∀ x c : R, x ≠ M.zero → x ≠ M.one → c ≠ M.zero → c ≠ M.one →
        (M.plus x c = M.plus c x → M.conjExp x c = x) ∧
        (M.plus x c ≠ M.plus c x → M.conjExp x c = M.plus M.one x) := by
      intro x c hx0 hx1 hc0 hc1
      have h5' := ((M.conjExp_spec hB hSmall7 hc0 hc1).2.2.2.2.1 x hx0 hx1).1
      constructor
      · intro hcomm; exact M.plus_right_cancel (h5'.trans hcomm.symm)
      · intro hne
        rcases hcomm_or x c with hc_eq | hc_eq
        · exact (hne hc_eq.symm).elim
        · exact M.plus_right_cancel (h5'.trans (hc_eq.trans (h1_nl x c)))
    obtain ⟨c, hc0, hc1⟩ := h3
    have hc2_0 : M.dot c c ≠ M.zero := M.dot_ne_zero hc0 hc0
    have hc2_1 : M.dot c c ≠ M.one := by
      have h := hTF c hc1 2 (by omega)
      change M.dot (M.dot M.one c) c ≠ M.one at h
      rwa [(M.operations_properties.2.2.1.1 c).1] at h
    have hc2_conj : M.conjExp (M.dot c c) c = M.dit c c := by
      rw [((M.conjExp_spec hB hSmall7 hc0 hc1).2.1 c c).1,
        (M.conjExp_spec hB hSmall7 hc0 hc1).2.2.2.2.2.1]
    have hnot_comm : M.plus (M.dot c c) c ≠ M.plus c (M.dot c c) := by
      intro hcomm
      have heq := (hclaim17 (M.dot c c) c hc2_0 hc2_1 hc0 hc1).1 hcomm
      rw [hc2_conj] at heq
      exact (M.conjExp_frac_and_sq_ne hB hSmall7 hTF hc0 hc1).2 heq.symm
    have hdit_eq : M.dit c c = M.plus M.one (M.dot c c) := by
      rw [← hc2_conj]
      exact (hclaim17 (M.dot c c) c hc2_0 hc2_1 hc0 hc1).2 hnot_comm
    -- Show a := c ∘ c commutes with a^4 = c^2? Wait: c ∘ c = 1 + c^2 commutes with c^2!
    set a := M.dit c c
    have ha_comm_c2 : M.plus a (M.dot c c) = M.plus (M.dot c c) a := by
      rw [hdit_eq, ← h1_nl, h5_comm (M.dot c c), ← h5_assoc, ← h5_comm]
    -- Since a = c^{\circ 2}, a^2 = c, so a^4 = c^2!
    have hpow := M.dotPow_ditPow_cancel hB hSmall7 hTF
    have ha_eq_dit2 : a = M.ditPow c 2 := by
      change M.dit c c = M.dit (M.dit M.zero c) c
      rw [M.dit_zero_left]
    have ha2 : M.dotPow a 2 = c := by rw [ha_eq_dit2]; exact (hpow 2 (by omega) c).1
    have ha4 : M.dotPow a 4 = M.dot c c := by
      have h1' : M.dotPow a 4 = M.dotPow (M.dotPow a 2) 2 := (M.dotPow_mul hAD a 2 2).symm
      rw [h1', ha2]
      change M.dot (M.dot M.one c) c = M.dot c c
      rw [(M.operations_properties.2.2.1.1 c).1]
    have ha0 : a ≠ M.zero := by
      intro h0
      have h := ha2
      rw [h0, M.dotPow_zero_base (by omega)] at h
      exact hc0 h.symm
    have ha1 : a ≠ M.one := by
      intro h1'
      have h := ha2
      rw [h1', M.dotPow_one_base] at h
      exact hc1 h.symm
    have h13 := (M.conjExp_frac_and_sq_ne hB hSmall7 hTF ha0 ha1).1 4 1
      (by omega) (by omega) (by omega)
    have hcomm_a : M.plus (M.ditPow (M.dotPow a 4) 1) a =
        M.plus a (M.ditPow (M.dotPow a 4) 1) := by
      rw [M.ditPow_one, ha4]; exact ha_comm_c2.symm
    rw [h13.2.2.2] at hcomm_a
    exact h13.2.2.1 (M.plus_left_cancel hcomm_a)
  have hnotRev : ¬ IsReversiveOp M.plus M.zero := fun hRev =>
    hnotRCC (((reversive_cc_tfae hRev).out 1 2).mp hLCC)
  have hnotInv : ¬ IsInversiveOp M.plus := fun hInv =>
    hnotRev (IsInversiveOp.isReversiveOp hloop hInv)
  exact ⟨hLCC, hZ, ⟨hNlm, hNlm_sub_Nr, hNr⟩, h11, h5_equiv, ⟨hnotRCC, hnotRev, hnotInv⟩⟩

/-- Theorem 33.7.19: For a diagonal-scale horizontal-scale ternar `M` (modulo `hSmall7` and
torsion-freeness `hTF` when `¬ M.IsCorps`), the following are equivalent:
1. `M.IsCorps`
2. `IsCommOp M.plus`
3. `M.IsAssocPlus`
4. `IsInversiveOp M.plus`
5. `IsReversiveOp M.plus M.zero`
6. `IsRCCOp M.plus` -/
theorem isCorps_tfae_of_isHorizScale_isDiagScale {M : Ternar R}
    (hHS : M.IsHorizScale) (hDS : M.IsDiagScale)
    (hSmall7 : ¬ IsLong (TernarPlane M) 7 → IsDesarguesian (TernarPlane M))
    (hTF : ¬ M.IsCorps → ∀ c : R, c ≠ M.one → ∀ n : ℕ, 0 < n → M.dotPow c n ≠ M.one) :
    List.TFAE [
      M.IsCorps,
      IsCommOp M.plus,
      M.IsAssocPlus,
      IsInversiveOp M.plus,
      IsReversiveOp M.plus M.zero,
      IsRCCOp M.plus
    ] := by
  have hloop : IsLoopOp M.plus M.zero :=
    ⟨fun x => (M.operations_properties.1.1 x).symm,
      fun a b => ⟨M.operations_properties.1.2.2 a b, M.operations_properties.1.2.1 a b⟩⟩
  have h1_to_all : M.IsCorps →
      IsCommOp M.plus ∧ M.IsAssocPlus ∧ IsInversiveOp M.plus ∧
      IsReversiveOp M.plus M.zero ∧ IsRCCOp M.plus := by
    intro hC
    let A := M.toBiloop.toNARing hC.1 hC.2.1
    have hcomm : IsCommOp M.plus := fun x y => A.add_comm x y
    have hassoc : M.IsAssocPlus := hC.2.1
    have hinv : IsInversiveOp M.plus := fun a =>
      ⟨A.neg a, fun x =>
        ⟨by change A.add (A.neg a) (A.add a x) = x
            rw [A.add_assoc, A.neg_add_cancel, A.zero_add],
         by change A.add (A.add x a) (A.neg a) = x
            rw [← A.add_assoc, A.add_neg_cancel, A.add_zero]⟩⟩
    have hrev : IsReversiveOp M.plus M.zero := IsInversiveOp.isReversiveOp hloop hinv
    have hrcc : IsRCCOp M.plus := fun a b =>
      ⟨b, fun x => by
        change A.add (A.add x b) a = A.add (A.add x a) b
        rw [← A.add_assoc, A.add_comm b a, A.add_assoc]⟩
    exact ⟨hcomm, hassoc, hinv, hrev, hrcc⟩
  have hnot1 : ¬ M.IsCorps →
      ¬ IsCommOp M.plus ∧ ¬ M.IsAssocPlus ∧ ¬ IsInversiveOp M.plus ∧
      ¬ IsReversiveOp M.plus M.zero ∧ ¬ IsRCCOp M.plus := by
    intro hNC
    have hB : M.IsBackslashTernar := ⟨hHS, hDS, hNC⟩
    have h16 := isBackslash_plus_loop_props hB hSmall7 (hTF hNC)
    have hnotComm : ¬ IsCommOp M.plus := by
      intro hcomm
      obtain ⟨c, hc0, hc1⟩ := hB.exists_third
      have hmem : c ∈ ({M.zero, M.one} : Set R) := h16.2.1 ▸ fun a => hcomm c a
      rcases hmem with rfl | rfl
      · exact hc0 rfl
      · exact hc1 rfl
    have hnotAssoc : ¬ M.IsAssocPlus := by
      intro hassoc
      have hinv : IsInversiveOp M.plus := fun a => by
        have hassoc' : ∀ x y z, M.plus (M.plus x y) z = M.plus x (M.plus y z) := hassoc
        obtain ⟨b, hb, _⟩ := M.operations_properties.1.2.1 a M.zero
        refine ⟨b, fun x => ⟨?_, ?_⟩⟩
        · rw [← hassoc', hb, (M.operations_properties.1.1 x).1]
        · have hab : M.plus a b = M.zero := by
            have h1 : M.plus b (M.plus a b) = M.plus b M.zero := by
              rw [← hassoc', hb, (M.operations_properties.1.1 b).1,
                (M.operations_properties.1.1 b).2]
            exact M.plus_left_cancel h1
          rw [hassoc', hab, (M.operations_properties.1.1 x).2]
      exact h16.2.2.2.2.2.2.2 hinv
    exact ⟨hnotComm, hnotAssoc, h16.2.2.2.2.2.2.2, h16.2.2.2.2.2.2.1, h16.2.2.2.2.2.1⟩
  tfae_have 1 → 2 := fun h => (h1_to_all h).1
  tfae_have 1 → 3 := fun h => (h1_to_all h).2.1
  tfae_have 1 → 4 := fun h => (h1_to_all h).2.2.1
  tfae_have 1 → 5 := fun h => (h1_to_all h).2.2.2.1
  tfae_have 1 → 6 := fun h => (h1_to_all h).2.2.2.2
  tfae_have 2 → 1 := fun h => by by_contra hNC; exact (hnot1 hNC).1 h
  tfae_have 3 → 1 := fun h => by by_contra hNC; exact (hnot1 hNC).2.1 h
  tfae_have 4 → 1 := fun h => by by_contra hNC; exact (hnot1 hNC).2.2.1 h
  tfae_have 5 → 1 := fun h => by by_contra hNC; exact (hnot1 hNC).2.2.2.1 h
  tfae_have 6 → 1 := fun h => by by_contra hNC; exact (hnot1 hNC).2.2.2.2 h
  tfae_finish

end Prop33_7_16_and_Thm33_7_19

end Liner
