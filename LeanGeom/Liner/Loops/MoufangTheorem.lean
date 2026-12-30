import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Finite
import LeanGeom.Liner.Loops.Autotopism

/-!
# The Moufang Theorem and Diassociative Loops (Chapter 29, §29.8–29.9)

Formalization of Chapter 29, Sections 29.8 and 29.9:
- Lem 29.8.2: a subset `S` of a Moufang loop closed under inversion whose left and right
  word products agree generates a subgroup.
- Lem 29.8.3: Drápal's induction lemma for `{x, y, z, x⁻¹, y⁻¹, z⁻¹}`.
- Thm 29.8.1 (Moufang, 1935; Bruck, 1951; Drápal, 2011): if `(x · y) · z = x · (y · z)` in a
  Moufang loop, then `{x, y, z}` is contained in a subgroup.
- Def 29.9.1, Cor 29.9.2: diassociative loops; every Moufang loop is diassociative.
- Prop 29.9.3: weak Lagrange theorem for cyclic subgroups of diassociative loops.
-/

namespace Liner

open scoped Cardinal

section MoufangTheorem

variable {M : Type u}

/-- Left-associated product `l(u₁, …, uₖ) = u₁ · (u₂ · … · (uₖ · e))`. -/
def leftProd (op : M → M → M) (e : M) (L : List M) : M :=
  L.foldr op e

/-- Right-associated product `r(u₁, …, uₖ) = ((e · u₁) · … ) · uₖ`. -/
def rightProd (op : M → M → M) (e : M) (L : List M) : M :=
  L.foldl op e

lemma leftProd_nil (op : M → M → M) (e : M) : leftProd op e [] = e := rfl

lemma leftProd_cons (op : M → M → M) (e : M) (a : M) (L : List M) :
    leftProd op e (a :: L) = op a (leftProd op e L) := rfl

lemma leftProd_singleton {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (a : M) :
    leftProd op e [a] = a := (hU a).1

lemma rightProd_nil (op : M → M → M) (e : M) : rightProd op e [] = e := rfl

lemma rightProd_singleton {op : M → M → M} {e : M} (hU : IsUnitalOp op e) (a : M) :
    rightProd op e [a] = a := (hU a).2

lemma rightProd_append_singleton (op : M → M → M) (e : M) (L : List M) (a : M) :
    rightProd op e (L ++ [a]) = op (rightProd op e L) a := by
  simp [rightProd]

/-- Lemma 29.8.2: in a Moufang loop, if `S` is closed under inversion and `leftProd` agrees
with `rightProd` on all words over `S`, then the set of word products over `S` is a subgroup
containing `S`. -/
lemma moufang_subgroup_of_leftProd_eq_rightProd {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e)
    {S : Set M} (hSinv : ∀ u ∈ S, twoSidedInv hUI u ∈ S)
    (hlr : ∀ L : List M, (∀ u ∈ L, u ∈ S) → leftProd op e L = rightProd op e L) :
    ∃ H : Set M, IsSubgroupOp op e H ∧ S ⊆ H := by
  have hM2 : IsMoufangOp2 op := (isMoufangOp_iff_isMoufangOp2 hL.1).mp hM
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hri : ∀ a x, op (op x a) (twoSidedInv hUI a) = x :=
    rightInversive_twoSidedInv hL hLR.2 hUI
  have hri' : ∀ a x, op (op x (twoSidedInv hUI a)) a = x := fun a x => by
    simpa [twoSidedInv_twoSidedInv hUI a] using hri (twoSidedInv hUI a) x
  -- Key step: `op (leftProd u) (leftProd v) = leftProd (u ++ v)`.
  have hmul : ∀ (u v : List M), (∀ a ∈ u, a ∈ S) → (∀ a ∈ v, a ∈ S) →
      op (leftProd op e u) (leftProd op e v) = leftProd op e (u ++ v) := by
    intro u
    induction u with
    | nil =>
      intro v _ _
      simp [leftProd_nil, (hL.1 _).2]
    | cons x u' ih =>
      intro v hxu' hv
      have hx : x ∈ S := hxu' x (by simp)
      have hu' : ∀ a ∈ u', a ∈ S := fun a ha => hxu' a (by simp [ha])
      have hvx : ∀ a ∈ v ++ [twoSidedInv hUI x], a ∈ S := by
        intro a ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hv a ha
        · exact hSinv x hx
      have huvx : ∀ a ∈ u' ++ (v ++ [twoSidedInv hUI x]), a ∈ S := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hu' a ha
        · exact hvx a ha
      have huv : ∀ a ∈ u' ++ v, a ∈ S := by
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with ha | ha
        · exact hu' a ha
        · exact hv a ha
      let s := leftProd op e u'
      let t := leftProd op e v
      have htx : op t (twoSidedInv hUI x) = leftProd op e (v ++ [twoSidedInv hUI x]) := by
        calc op t (twoSidedInv hUI x)
            = op (rightProd op e v) (twoSidedInv hUI x) :=
              by rw [show t = rightProd op e v from hlr v hv]
          _ = rightProd op e (v ++ [twoSidedInv hUI x]) :=
                (rightProd_append_singleton op e v (twoSidedInv hUI x)).symm
          _ = leftProd op e (v ++ [twoSidedInv hUI x]) := (hlr _ hvx).symm
      calc op (leftProd op e (x :: u')) t
          = op (op x s) t := rfl
        _ = op (op x s) (op (op t (twoSidedInv hUI x)) x) := by rw [hri' x t]
        _ = op x (op (op s (op t (twoSidedInv hUI x))) x) := hM2 x s (op t (twoSidedInv hUI x))
        _ = op x (op (op s (leftProd op e (v ++ [twoSidedInv hUI x]))) x) := by rw [htx]
        _ = op x (op (leftProd op e (u' ++ (v ++ [twoSidedInv hUI x]))) x) := by
              rw [ih (v ++ [twoSidedInv hUI x]) hu' hvx]
        _ = op x (op (rightProd op e ((u' ++ v) ++ [twoSidedInv hUI x])) x) := by
              rw [hlr _ huvx, List.append_assoc]
        _ = op x (op (op (rightProd op e (u' ++ v)) (twoSidedInv hUI x)) x) := by
              rw [rightProd_append_singleton]
        _ = op x (rightProd op e (u' ++ v)) := by rw [hri' x _]
        _ = op x (leftProd op e (u' ++ v)) := by rw [hlr _ huv]
        _ = leftProd op e ((x :: u') ++ v) := rfl
  let H : Set M := {m | ∃ u : List M, (∀ a ∈ u, a ∈ S) ∧ m = leftProd op e u}
  have heH : e ∈ H := ⟨[], fun _ h => by simp at h, rfl⟩
  have hsub : ∀ a ∈ H, ∀ b ∈ H, op a b ∈ H := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    refine ⟨u ++ v, fun a ha => ?_, hmul u v hu hv⟩
    simp only [List.mem_append] at ha
    rcases ha with ha | ha
    · exact hu a ha
    · exact hv a ha
  have hassoc : ∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, op (op a b) c = op a (op b c) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    have huv : ∀ a ∈ u ++ v, a ∈ S := fun a ha => by
      simp only [List.mem_append] at ha; exact ha.elim (hu a) (hv a)
    have hvw : ∀ a ∈ v ++ w, a ∈ S := fun a ha => by
      simp only [List.mem_append] at ha; exact ha.elim (hv a) (hw a)
    rw [hmul u v hu hv, hmul (u ++ v) w huv hw, hmul v w hv hw, hmul u (v ++ w) hu hvw,
      List.append_assoc]
  have hinvH : ∀ a ∈ H, twoSidedInv hUI a ∈ H := by
    rintro _ ⟨u, hu, rfl⟩
    rcases hInv.isReversiveOp hL with ⟨hUI', hrev⟩
    have heq : ∀ x, twoSidedInv hUI x = twoSidedInv hUI' x := fun x =>
      twoSidedInv_unique hUI' (twoSidedInv_mul hUI x) (mul_twoSidedInv hUI x)
    induction u with
    | nil =>
      rw [leftProd_nil, twoSidedInv_e hL.1 hUI]
      exact heH
    | cons x u' ih =>
      have hx : x ∈ S := hu x (by simp)
      have hu' : ∀ a ∈ u', a ∈ S := fun a ha => hu a (by simp [ha])
      have h1 : twoSidedInv hUI (leftProd op e (x :: u')) =
          op (twoSidedInv hUI (leftProd op e u')) (twoSidedInv hUI x) := by
        simp only [leftProd_cons, heq]; exact hrev x (leftProd op e u')
      rw [h1]
      exact hsub _ (ih hu') _ ⟨[twoSidedInv hUI x],
        fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hSinv x hx,
        (leftProd_singleton hL.1 _).symm⟩
  refine ⟨H, ⟨⟨hsub, ?_⟩, heH, hassoc⟩, fun a ha =>
    ⟨[a], fun b hb => ?_, (leftProd_singleton hL.1 a).symm⟩⟩
  · intro a ha b hb
    have ha' : twoSidedInv hUI a ∈ H := hinvH a ha
    refine ⟨⟨op (twoSidedInv hUI a) b, hsub _ ha' _ hb, ?_⟩,
      ⟨op b (twoSidedInv hUI a), hsub _ hb _ ha', ?_⟩⟩
    · rw [← hassoc a ha _ ha' b hb, mul_twoSidedInv hUI a, (hL.1 b).2]
    · rw [hassoc b hb _ ha' a ha, twoSidedInv_mul hUI a, (hL.1 b).1]
  · simp only [List.mem_singleton] at hb; subst hb; exact ha

/-- Lemma 29.8.3: Drápal's induction lemma for `S = {x, y, z, x⁻¹, y⁻¹, z⁻¹}` in a Moufang loop. -/
lemma moufang_drapal_lemma {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) (hUI : IsUniquelyInvertibleOp op e)
    {x y z : M} (hxyz : op (op x y) z = op x (op y z)) :
    let S : Set M := {u | u = x ∨ u = y ∨ u = z ∨
      u = twoSidedInv hUI x ∨ u = twoSidedInv hUI y ∨ u = twoSidedInv hUI z}
    (∀ L : List M, (∀ u ∈ L, u ∈ S) → ∀ a ∈ S, ∀ b ∈ S,
      op a (op (leftProd op e L) b) = op (op a (leftProd op e L)) b) ∧
    (∀ L : List M, (∀ u ∈ L, u ∈ S) → leftProd op e L = rightProd op e L) := by
  intro S
  have hB : IsBolOp op := ((moufang_loop_tfae hL).out 1 8).mp hM
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hli : ∀ a u, op (twoSidedInv hUI a) (op a u) = u :=
    leftInversive_twoSidedInv hL hLR.1 hUI
  have hli' : ∀ a u, op a (op (twoSidedInv hUI a) u) = u := fun a u => by
    simpa [twoSidedInv_twoSidedInv hUI a] using hli (twoSidedInv hUI a) u
  have hri : ∀ a u, op (op u a) (twoSidedInv hUI a) = u :=
    rightInversive_twoSidedInv hL hLR.2 hUI
  have hri' : ∀ a u, op (op u (twoSidedInv hUI a)) a = u := fun a u => by
    simpa [twoSidedInv_twoSidedInv hUI a] using hri (twoSidedInv hUI a) u
  -- Helper: any two `a, b ∈ S` with `b ∉ {a, a⁻¹}` extend to a triple `{a, b, c}` generating `S`.
  have hthird : ∀ a ∈ S, ∀ b ∈ S, b ≠ a → b ≠ twoSidedInv hUI a →
      ∃ c ∈ S, op (op a b) c = op a (op b c) ∧
        ∀ u ∈ S, u = a ∨ u = b ∨ u = c ∨
          u = twoSidedInv hUI a ∨ u = twoSidedInv hUI b ∨ u = twoSidedInv hUI c := by
    intro a ha b hb hba hba'
    have hinv2 : ∀ u, twoSidedInv hUI (twoSidedInv hUI u) = u := twoSidedInv_twoSidedInv hUI
    have hstep : ∀ c : M, c ∈ S →
        (∀ u ∈ S, u = a ∨ u = b ∨ u = c ∨
          u = twoSidedInv hUI a ∨ u = twoSidedInv hUI b ∨ u = twoSidedInv hUI c) →
        ∃ c ∈ S, op (op a b) c = op a (op b c) ∧
          ∀ u ∈ S, u = a ∨ u = b ∨ u = c ∨
            u = twoSidedInv hUI a ∨ u = twoSidedInv hUI b ∨ u = twoSidedInv hUI c :=
      fun c hc hcov => ⟨c, hc, moufang_assoc_pm_triple hL hM hUI hxyz ha hb hc, hcov⟩
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact (hba rfl).elim
      | exact (hba' rfl).elim
      | exact (hba' (hinv2 _).symm).elim
      | (apply hstep z (by simp [S]); intro u hu;
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv2]; done)
      | (apply hstep y (by simp [S]); intro u hu;
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv2]; done)
      | (apply hstep x (by simp [S]); intro u hu;
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hinv2])
  -- Main strong induction on `k`:
  -- (1) for `L.length = k`, `op a (op (leftProd L) b) = op (op a (leftProd L)) b`
  -- (2) for `L.length = k + 2`, `leftProd L = rightProd L`
  have hmain : ∀ k : ℕ,
      (∀ L : List M, L.length = k → (∀ u ∈ L, u ∈ S) → ∀ a ∈ S, ∀ b ∈ S,
        op a (op (leftProd op e L) b) = op (op a (leftProd op e L)) b) ∧
      (∀ L : List M, L.length = k + 2 → (∀ u ∈ L, u ∈ S) →
        leftProd op e L = rightProd op e L) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      -- Helper: `leftProd L = rightProd L` for all `L` with `L.length ≤ k + 1`.
      have hlr_le : ∀ L : List M, L.length ≤ k + 1 → (∀ u ∈ L, u ∈ S) →
          leftProd op e L = rightProd op e L := by
        intro L hlen hLS
        rcases L with _ | ⟨u₀, L₁⟩
        · rfl
        · rcases L₁ with _ | ⟨u₁, L₂⟩
          · rw [leftProd_singleton hL.1, rightProd_singleton hL.1]
          · simp only [List.length_cons] at hlen
            exact (ih L₂.length (by omega)).2 (u₀ :: u₁ :: L₂) rfl hLS
      have hassoc_k : ∀ L : List M, L.length = k → (∀ u ∈ L, u ∈ S) → ∀ a ∈ S, ∀ b ∈ S,
          op a (op (leftProd op e L) b) = op (op a (leftProd op e L)) b := by
        intro L hlen hLS a ha b hb
        rcases k with _ | _ | k'
        · -- `k = 0`: `L = []`
          rcases List.eq_nil_of_length_eq_zero hlen with rfl
          simp [leftProd_nil, (hL.1 _).1, (hL.1 _).2]
        · -- `k = 1`: `L = [u₁]`
          rcases List.length_eq_one_iff.mp hlen with ⟨u₁, rfl⟩
          rw [leftProd_singleton hL.1]
          exact (moufang_assoc_pm_triple hL hM hUI hxyz ha (hLS u₁ (by simp)) hb).symm
        · -- `k = k' + 2 ≥ 2`
          by_cases hba : b = a ∨ b = twoSidedInv hUI a
          · rcases hba with rfl | rfl
            · exact (moufang_assoc_pm_pair hL hM hUI b (leftProd op e L)
                (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inl rfl)).symm
            · exact (moufang_assoc_pm_pair hL hM hUI a (leftProd op e L)
                (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))).symm
          · push Not at hba
            rcases hthird a ha b hb hba.1 hba.2 with ⟨c, hc, habc, hcov⟩
            -- Decompose `L = u₁ :: L₁`
            rcases L with _ | ⟨u₁, L₁⟩
            · simp at hlen
            have hL₁_len : L₁.length = k' + 1 := by simpa using hlen
            have hu₁ : u₁ ∈ S := hLS u₁ (by simp)
            have hL₁S : ∀ u ∈ L₁, u ∈ S := fun u hu => hLS u (by simp [hu])
            let s := leftProd op e L₁
            have hih_s : op a (op s b) = op (op a s) b :=
              (ih (k' + 1) (by omega)).1 L₁ hL₁_len hL₁S a ha b hb
            -- Subcases on `u₁ ∈ {a, a⁻¹, b, b⁻¹}`
            by_cases hu₁_ab : u₁ = a ∨ u₁ = twoSidedInv hUI a ∨ u₁ = b ∨ u₁ = twoSidedInv hUI b
            · rcases hu₁_ab with rfl | rfl | rfl | rfl
              · -- `u₁ = a`
                have h1 : op (op (twoSidedInv hUI u₁) (op u₁ s)) b =
                    op (twoSidedInv hUI u₁) (op (op u₁ s) b) := by
                  rw [hli u₁ s, ← hih_s, hli u₁ (op s b)]
                have h2 := moufang_assoc_pm_triple hL hM hUI h1
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl rfl))
                  (Or.inr (Or.inr (Or.inl rfl)))
                rw [twoSidedInv_twoSidedInv hUI u₁] at h2
                exact h2.symm
              · -- `u₁ = a⁻¹`
                have h1 : op (twoSidedInv hUI a) (op s b) = op (op (twoSidedInv hUI a) s) b :=
                  (ih (k' + 1) (by omega)).1 L₁ hL₁_len hL₁S (twoSidedInv hUI a) hu₁ b hb
                change op a (op (op (twoSidedInv hUI a) s) b) =
                  op (op a (op (twoSidedInv hUI a) s)) b
                rw [← h1, hli' a (op s b), hli' a s]
              · -- `u₁ = b`
                have h1 : op (op a u₁) s = op a (op u₁ s) :=
                  moufang_assoc_pm_triple hL hM hUI hih_s.symm
                    (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))
                change op a (op (op u₁ s) u₁) = op (op a (op u₁ s)) u₁
                rw [← hB.2 a u₁ s, h1]
              · -- `u₁ = b⁻¹`
                have h1 : op (op a (twoSidedInv hUI b)) s = op a (op (twoSidedInv hUI b) s) :=
                  moufang_assoc_pm_triple hL hM hUI hih_s.symm
                    (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                    (Or.inr (Or.inl rfl))
                have h2 : op (op a (op (twoSidedInv hUI b) s)) (twoSidedInv hUI b) =
                    op a (op (op (twoSidedInv hUI b) s) (twoSidedInv hUI b)) := by
                  rw [← h1, hB.2 a (twoSidedInv hUI b) s]
                have h3 := moufang_assoc_inv_right hL hM hUI h2
                rw [twoSidedInv_twoSidedInv hUI b] at h3
                exact h3.symm
            · -- Decompose `L₁ = L_mid ++ [uₖ]`
              have hL₁_ne : L₁ ≠ [] := by intro h; simp [h] at hL₁_len
              obtain ⟨L_mid, uₖ, hL₁_eq⟩ : ∃ L_mid uₖ, L₁ = L_mid ++ [uₖ] :=
                ⟨L₁.dropLast, L₁.getLast hL₁_ne, (List.dropLast_append_getLast hL₁_ne).symm⟩
              have hL_mid_len : L_mid.length = k' := by
                have := congrArg List.length hL₁_eq
                simp only [hL₁_len, List.length_append, List.length_singleton] at this
                omega
              have huₖ : uₖ ∈ S := hL₁S uₖ (by rw [hL₁_eq]; simp)
              have hL_midS : ∀ u ∈ L_mid, u ∈ S := fun u hu => hL₁S u (by rw [hL₁_eq]; simp [hu])
              -- Also `L = (u₁ :: L_mid) ++ [uₖ]`
              let L₂ := u₁ :: L_mid
              have hL₂_len : L₂.length = k' + 1 := by simp [L₂, hL_mid_len]
              have hL₂S : ∀ u ∈ L₂, u ∈ S := by
                intro u hu
                simp only [L₂, List.mem_cons] at hu
                exact hu.elim (fun h => h ▸ hu₁) (hL_midS u)
              have hL_eq : u₁ :: L₁ = L₂ ++ [uₖ] := by simp [L₂, hL₁_eq]
              have hprod_L : leftProd op e (u₁ :: L₁) = op (leftProd op e L₂) uₖ := by
                rw [hlr_le (u₁ :: L₁) (by simp [hL₁_len]) hLS, hL_eq,
                  rightProd_append_singleton, ← hlr_le L₂ (by omega) hL₂S]
              -- Subcases on `uₖ ∈ {a, a⁻¹, b, b⁻¹}`
              by_cases huₖ_ab : uₖ = a ∨ uₖ = twoSidedInv hUI a ∨ uₖ = b ∨ uₖ = twoSidedInv hUI b
              · let t := leftProd op e L₂
                have hih_t : op a (op t b) = op (op a t) b :=
                  (ih (k' + 1) (by omega)).1 L₂ hL₂_len hL₂S a ha b hb
                rw [hprod_L]
                change op a (op (op t uₖ) b) = op (op a (op t uₖ)) b
                rcases huₖ_ab with rfl | rfl | rfl | rfl
                · -- `uₖ = a`
                  have h1 : op t (op uₖ b) = op (op t uₖ) b :=
                    (moufang_assoc_pm_triple hL hM hUI hih_t.symm
                      (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))).symm
                  rw [← h1, hB.1 uₖ t b]
                · -- `uₖ = a⁻¹`
                  have h1 : op t (op (twoSidedInv hUI a) b) = op (op t (twoSidedInv hUI a)) b :=
                    (moufang_assoc_pm_triple hL hM hUI hih_t.symm
                      (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                      (Or.inr (Or.inr (Or.inl rfl)))).symm
                  have h2 : op (op (twoSidedInv hUI a) (op t (twoSidedInv hUI a))) b =
                      op (twoSidedInv hUI a) (op (op t (twoSidedInv hUI a)) b) := by
                    rw [← h1, ← hB.1 (twoSidedInv hUI a) t b]
                  have h3 := moufang_assoc_pm_triple hL hM hUI h2
                    (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Or.inr (Or.inl rfl))
                    (Or.inr (Or.inr (Or.inl rfl)))
                  rw [twoSidedInv_twoSidedInv hUI a] at h3
                  exact h3.symm
                · -- `uₖ = b`
                  have h1 : op (op a (op t uₖ)) (twoSidedInv hUI uₖ) =
                      op a (op (op t uₖ) (twoSidedInv hUI uₖ)) := by
                    rw [hih_t, hri uₖ (op a t), hri uₖ t]
                  have h2 := moufang_assoc_inv_right hL hM hUI h1
                  rw [twoSidedInv_twoSidedInv hUI uₖ] at h2
                  exact h2.symm
                · -- `uₖ = b⁻¹`
                  have h1 : op a (op t (twoSidedInv hUI b)) = op (op a t) (twoSidedInv hUI b) :=
                    (ih (k' + 1) (by omega)).1 L₂ hL₂_len hL₂S a ha (twoSidedInv hUI b) huₖ
                  rw [hri' b t, h1, hri' b (op a t)]
              · -- Remaining case: `u₁, uₖ ∈ {c, c⁻¹}`
                have hu₁_c : u₁ = c ∨ u₁ = twoSidedInv hUI c := by
                  rcases hcov u₁ hu₁ with h | h | h | h | h | h
                  · exact (hu₁_ab (Or.inl h)).elim
                  · exact (hu₁_ab (Or.inr (Or.inr (Or.inl h)))).elim
                  · exact Or.inl h
                  · exact (hu₁_ab (Or.inr (Or.inl h))).elim
                  · exact (hu₁_ab (Or.inr (Or.inr (Or.inr h)))).elim
                  · exact Or.inr h
                have huₖ_c : uₖ = c ∨ uₖ = twoSidedInv hUI c := by
                  rcases hcov uₖ huₖ with h | h | h | h | h | h
                  · exact (huₖ_ab (Or.inl h)).elim
                  · exact (huₖ_ab (Or.inr (Or.inr (Or.inl h)))).elim
                  · exact Or.inl h
                  · exact (huₖ_ab (Or.inr (Or.inl h))).elim
                  · exact (huₖ_ab (Or.inr (Or.inr (Or.inr h)))).elim
                  · exact Or.inr h
                -- Write `leftProd op e (u₁ :: L₁) = op u₁ (op w uₖ)`
                -- where `w = leftProd op e L_mid`.
                let w := leftProd op e L_mid
                have hs_eq : s = op w uₖ := by
                  change leftProd op e L₁ = op (leftProd op e L_mid) uₖ
                  rw [hlr_le L₁ (by omega) hL₁S, hL₁_eq, rightProd_append_singleton,
                    ← hlr_le L_mid (by omega) hL_midS]
                -- Inner mapping `φ = R_b⁻¹ L_a⁻¹ R_b L_a`
                let φ : Equiv.Perm M :=
                  (rightShiftEquiv hL.2 b)⁻¹ * (leftShiftEquiv hL.2 a)⁻¹ *
                    rightShiftEquiv hL.2 b * leftShiftEquiv hL.2 a
                have hφ_mem : φ ∈ innerMappingSubgroup hL := by
                  refine ⟨?_, ?_⟩
                  · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
                      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)))
                      (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))))
                      (Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)))
                      (Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))
                  · apply (rightShiftEquiv hL.2 b).injective
                    apply (leftShiftEquiv hL.2 a).injective
                    simp only [φ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                    change op (op a e) b = op a (op e b)
                    rw [(hL.1 a).1, (hL.1 b).2]
                have hφ_semi : IsSemiAut op e φ :=
                  (innerMapping_isPseudoAut_and_isSemiAut hL hM hφ_mem).2
                have hφ_fix_iff : ∀ u : M, φ u = u ↔ op a (op u b) = op (op a u) b := by
                  intro u
                  constructor
                  · intro h
                    have h1 :=
                      congrArg (fun v => leftShiftEquiv hL.2 a (rightShiftEquiv hL.2 b v)) h
                    simp only [φ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
                      Equiv.apply_symm_apply] at h1
                    exact h1.symm
                  · intro h
                    apply (rightShiftEquiv hL.2 b).injective
                    apply (leftShiftEquiv hL.2 a).injective
                    simp only [φ, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                    exact h.symm
                have hφ_w : φ w = w := (hφ_fix_iff w).mpr
                  ((ih k' (by omega)).1 L_mid hL_mid_len hL_midS a ha b hb)
                have hφ_u₁ : φ u₁ = u₁ := (hφ_fix_iff u₁).mpr <| by
                  rcases hu₁_c with rfl | rfl
                  · exact (moufang_assoc_pm_triple hL hM hUI habc
                      (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl))).symm
                  · exact (moufang_assoc_pm_triple hL hM hUI habc
                      (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
                      (Or.inr (Or.inl rfl))).symm
                have hφ_same : φ (op u₁ (op w u₁)) = op u₁ (op w u₁) := by
                  rw [hφ_semi.2 u₁ w, hφ_u₁, hφ_w]
                change op a (op (op u₁ s) b) = op (op a (op u₁ s)) b
                rw [hs_eq]
                have huₖ_cases : uₖ = u₁ ∨ uₖ = twoSidedInv hUI u₁ := by
                  rcases hu₁_c with rfl | rfl <;> rcases huₖ_c with rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact Or.inr (twoSidedInv_twoSidedInv hUI uₖ).symm
                  · exact Or.inl rfl
                rcases huₖ_cases with rfl | rfl
                · exact (hφ_fix_iff _).mp hφ_same
                · -- `uₖ = u₁⁻¹`: use inner mapping `α = L_w⁻¹ L_{u₁}⁻¹ φ L_{u₁} L_w`.
                  let α : Equiv.Perm M :=
                    (leftShiftEquiv hL.2 w)⁻¹ * (leftShiftEquiv hL.2 u₁)⁻¹ * φ *
                      leftShiftEquiv hL.2 u₁ * leftShiftEquiv hL.2 w
                  have hφ_u₁w : φ (op u₁ w) = op u₁ w := (hφ_fix_iff (op u₁ w)).mpr
                    ((ih (k' + 1) (by omega)).1 L₂ hL₂_len hL₂S a ha b hb)
                  have hα_mem : α ∈ innerMappingSubgroup hL := by
                    refine ⟨?_, ?_⟩
                    · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
                        (Subgroup.mul_mem _
                          (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl ⟨w, rfl⟩)))
                          (Subgroup.inv_mem _ (Subgroup.subset_closure (Or.inl ⟨u₁, rfl⟩))))
                        hφ_mem.1)
                        (Subgroup.subset_closure (Or.inl ⟨u₁, rfl⟩)))
                        (Subgroup.subset_closure (Or.inl ⟨w, rfl⟩))
                    · apply (leftShiftEquiv hL.2 w).injective
                      apply (leftShiftEquiv hL.2 u₁).injective
                      simp only [α, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
                        Equiv.apply_symm_apply]
                      change φ (op u₁ (op w e)) = op u₁ (op w e)
                      rw [(hL.1 w).1]
                      exact hφ_u₁w
                  have hα_semi : IsSemiAut op e α :=
                    (innerMapping_isPseudoAut_and_isSemiAut hL hM hα_mem).2
                  have hα_u₁ : α u₁ = u₁ := by
                    apply (leftShiftEquiv hL.2 w).injective
                    apply (leftShiftEquiv hL.2 u₁).injective
                    simp only [α, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
                    exact hφ_same
                  have hα_inv : α (twoSidedInv hUI u₁) = twoSidedInv hUI u₁ :=
                    hα_semi.map_inv_of_fix hL hUI hα_u₁
                  have hφ_inv : φ (op u₁ (op w (twoSidedInv hUI u₁))) =
                      op u₁ (op w (twoSidedInv hUI u₁)) := by
                    have h1 := congrArg (fun v => leftShiftEquiv hL.2 u₁ (leftShiftEquiv hL.2 w v))
                      hα_inv
                    simp only [α, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
                      Equiv.apply_symm_apply] at h1
                    exact h1
                  exact (hφ_fix_iff _).mp hφ_inv
      refine ⟨hassoc_k, ?_⟩
      -- Prove `leftProd op e L = rightProd op e L` for `L.length = k + 2`.
      intro L hlen hLS
      rcases L with _ | ⟨u₀, L₁⟩
      · simp at hlen
      have hL₁_ne : L₁ ≠ [] := by intro h; simp [h] at hlen
      obtain ⟨L_mid, u_last, hL₁_eq⟩ : ∃ L_mid u_last, L₁ = L_mid ++ [u_last] :=
        ⟨L₁.dropLast, L₁.getLast hL₁_ne, (List.dropLast_append_getLast hL₁_ne).symm⟩
      have hL_mid_len : L_mid.length = k := by
        have := congrArg List.length hL₁_eq
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen this
        omega
      have hu₀ : u₀ ∈ S := hLS u₀ (by simp)
      have hu_last : u_last ∈ S := hLS u_last (by rw [hL₁_eq]; simp)
      have hL_midS : ∀ u ∈ L_mid, u ∈ S := fun u hu => hLS u (by rw [hL₁_eq]; simp [hu])
      have hL₁S : ∀ u ∈ L₁, u ∈ S := fun u hu => hLS u (by simp [hu])
      have hu₀_midS : ∀ u ∈ u₀ :: L_mid, u ∈ S := by
        intro u hu
        simp only [List.mem_cons] at hu
        exact hu.elim (fun h => h ▸ hu₀) (hL_midS u)
      calc leftProd op e (u₀ :: L₁)
          = op u₀ (leftProd op e L₁) := rfl
        _ = op u₀ (rightProd op e L₁) := by rw [hlr_le L₁ (by rw [hL₁_eq]; simp [hL_mid_len]) hL₁S]
        _ = op u₀ (op (rightProd op e L_mid) u_last) := by
              rw [hL₁_eq, rightProd_append_singleton]
        _ = op u₀ (op (leftProd op e L_mid) u_last) := by
              rw [← hlr_le L_mid (by omega) hL_midS]
        _ = op (op u₀ (leftProd op e L_mid)) u_last :=
              hassoc_k L_mid hL_mid_len hL_midS u₀ hu₀ u_last hu_last
        _ = op (leftProd op e (u₀ :: L_mid)) u_last := rfl
        _ = op (rightProd op e (u₀ :: L_mid)) u_last := by
              rw [hlr_le (u₀ :: L_mid) (by simp [hL_mid_len]) hu₀_midS]
        _ = rightProd op e ((u₀ :: L_mid) ++ [u_last]) :=
              (rightProd_append_singleton op e (u₀ :: L_mid) u_last).symm
        _ = rightProd op e (u₀ :: L₁) := by rw [List.cons_append, ← hL₁_eq]
  refine ⟨fun L hLS a ha b hb => (hmain L.length).1 L rfl hLS a ha b hb, fun L hLS => ?_⟩
  rcases L with _ | ⟨u₀, L₁⟩
  · rfl
  · rcases L₁ with _ | ⟨u₁, L₂⟩
    · rw [leftProd_singleton hL.1, rightProd_singleton hL.1]
    · exact (hmain L₂.length).2 (u₀ :: u₁ :: L₂) rfl hLS

/-- Theorem 29.8.1 (Moufang, 1935; Bruck, 1951; Drápal, 2011): if `(x · y) · z = x · (y · z)`
in a Moufang loop `M`, then `{x, y, z}` is contained in a subgroup of `M`. -/
theorem moufang_theorem_general {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) {x y z : M}
    (hxyz : op (op x y) z = op x (op y z)) :
    ∃ H : Set M, IsSubgroupOp op e H ∧ x ∈ H ∧ y ∈ H ∧ z ∈ H := by
  have hInv : IsInversiveOp op := hM.isInversiveOp hL
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1
      (Or.inl ((isInversiveOp_iff_left_and_right hL.1).mp hInv).1))
  let S : Set M := {u | u = x ∨ u = y ∨ u = z ∨
    u = twoSidedInv hUI x ∨ u = twoSidedInv hUI y ∨ u = twoSidedInv hUI z}
  have hSinv : ∀ u ∈ S, twoSidedInv hUI u ∈ S := by
    rintro u (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [S, twoSidedInv_twoSidedInv hUI]
  rcases moufang_subgroup_of_leftProd_eq_rightProd hL hM hUI hSinv
    (moufang_drapal_lemma hL hM hUI hxyz).2 with ⟨H, hH, hSH⟩
  exact ⟨H, hH, hSH (by simp [S]), hSH (by simp [S]), hSH (by simp [S])⟩

end MoufangTheorem

section Diassociative

variable {M : Type u}

/-- A loop `(M, op, e)` is diassociative if any two elements are contained in a subgroup
(Def 29.9.1). -/
def IsDiassocOp (op : M → M → M) (e : M) : Prop :=
  ∀ x y : M, ∃ H : Set M, IsSubgroupOp op e H ∧ x ∈ H ∧ y ∈ H

/-- Corollary 29.9.2: every Moufang loop is diassociative. -/
theorem IsMoufangOp.isDiassocOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hM : IsMoufangOp op) : IsDiassocOp op e := by
  have hF : IsFlexibleOp op := isFlexibleOp_of_isMoufangOp_or_isMoufangOp2 hL.1 (Or.inl hM)
  intro x y
  rcases moufang_theorem_general hL hM (hF x y) with ⟨H, hH, hx, hy, _⟩
  exact ⟨H, hH, hx, hy⟩

/-- Every diassociative loop is inversive. -/
theorem IsDiassocOp.isInversiveOp {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hD : IsDiassocOp op e) : IsInversiveOp op := by
  have hLI : IsLeftInversiveOp op := by
    intro a
    rcases (hL.2 a e).2.exists with ⟨b, hba⟩
    refine ⟨b, fun x => ?_⟩
    rcases hD a x with ⟨H, ⟨hsub, heH, hassoc⟩, haH, hxH⟩
    rcases (hsub.2 a haH e heH).2 with ⟨b', hb'H, hb'a⟩
    have hbeq : b = b' := (hL.2 a e).2.unique hba hb'a
    rw [hbeq, ← hassoc b' hb'H a haH x hxH, hb'a, (hL.1 x).2]
  have hRI : IsRightInversiveOp op := by
    intro a
    rcases (hL.2 a e).1.exists with ⟨b, hab⟩
    refine ⟨b, fun x => ?_⟩
    rcases hD a x with ⟨H, ⟨hsub, heH, hassoc⟩, haH, hxH⟩
    rcases (hsub.2 a haH e heH).1 with ⟨b', hb'H, hab'⟩
    have hbeq : b = b' := (hL.2 a e).1.unique hab hab'
    rw [hbeq, hassoc x hxH a haH b' hb'H, hab', (hL.1 x).1]
  exact (isInversiveOp_iff_left_and_right hL.1).mpr ⟨hLI, hRI⟩

/-- Left shift (coset) `x · C := {x · c | c ∈ C}`. -/
def leftCoset (op : M → M → M) (x : M) (C : Set M) : Set M :=
  (fun c => op x c) '' C

/-- Proposition 29.9.3: weak Lagrange theorem for a cyclic subgroup `C` of a diassociative
loop. -/
theorem diassoc_cyclic_cosets {op : M → M → M} {e : M}
    (hL : IsLoopOp op e) (hD : IsDiassocOp op e) {C : Set M} (hC : IsCyclicSubgroupOp op e C) :
    (∀ x y : M, leftCoset op x C = leftCoset op y C ∨
      Disjoint (leftCoset op x C) (leftCoset op y C)) ∧
    (∃ κ : Cardinal.{u}, #M = #C * κ) := by
  have hInv : IsInversiveOp op := hD.isInversiveOp hL
  have hLR := (isInversiveOp_iff_left_and_right hL.1).mp hInv
  have hUI := (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL).mp
    (isInvertibleOp_of_left_or_right_inversive hL.1 (Or.inl hLR.1))
  rcases hC with ⟨⟨hCsub, heC, _⟩, q, hqm, rfl⟩
  have hcoset_eq : ∀ x z : M, z ∈ leftCoset op x (Set.range q) →
      leftCoset op x (Set.range q) = leftCoset op z (Set.range q) := by
    intro x z hz
    rcases hz with ⟨_, ⟨n, rfl⟩, rfl⟩
    -- `{x, q 1}` is contained in a subgroup `H`, which therefore contains `Set.range q`.
    rcases hD x (q 1) with ⟨H, ⟨hHsub, heH, hHassoc⟩, hxH, hq1H⟩
    have hqH : ∀ m : ℤ, q m ∈ H := by
      have hnat : ∀ k : ℕ, q (k : ℤ) ∈ H := by
        intro k
        induction k with
        | zero =>
          rw [Nat.cast_zero, intPower_zero_eq_e hL hqm]; exact heH
        | succ k ih =>
          rw [Nat.cast_succ, ← hqm (k : ℤ) 1]; exact hHsub.1 _ ih _ hq1H
      intro m
      rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
      · exact hnat k
      · rcases (hHsub.2 (q (k : ℤ)) (hnat k) e heH).2 with ⟨u, huH, huq⟩
        have hneg : op (q (-(k : ℤ))) (q (k : ℤ)) = e := by
          rw [hqm, neg_add_cancel, intPower_zero_eq_e hL hqm]
        have heq : q (-(k : ℤ)) = u := (hL.2 (q (k : ℤ)) e).2.unique hneg huq
        rwa [heq]
    ext w
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨q (m - n), ⟨m - n, rfl⟩, ?_⟩
      dsimp only
      rw [hHassoc x hxH (q n) (hqH n) (q (m - n)) (hqH (m - n)), hqm, add_sub_cancel]
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨q (n + m), ⟨n + m, rfl⟩, ?_⟩
      dsimp only
      rw [← hqm n m, ← hHassoc x hxH (q n) (hqH n) (q m) (hqH m)]
  have hdisj : ∀ x y : M, leftCoset op x (Set.range q) = leftCoset op y (Set.range q) ∨
      Disjoint (leftCoset op x (Set.range q)) (leftCoset op y (Set.range q)) := by
    intro x y
    by_cases hne : (leftCoset op x (Set.range q) ∩ leftCoset op y (Set.range q)).Nonempty
    · rcases hne with ⟨z, hzx, hzy⟩
      left; rw [hcoset_eq x z hzx, ← hcoset_eq y z hzy]
    · right; exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
  refine ⟨hdisj, ?_⟩
  let r : M → M → Prop := fun x y => leftCoset op x (Set.range q) = leftCoset op y (Set.range q)
  let s : Setoid M := ⟨r, ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
  let Q := Quotient s
  have hrep : ∀ cl : Q, ∃ x : M, Quotient.mk s x = cl := fun cl => Quotient.exists_rep cl
  let rep : Q → M := fun cl => Classical.choose (hrep cl)
  have hrep_mk : ∀ cl : Q, Quotient.mk s (rep cl) = cl := fun cl => Classical.choose_spec (hrep cl)
  have hmem_self : ∀ x : M, x ∈ leftCoset op x (Set.range q) := fun x =>
    ⟨q 0, ⟨0, rfl⟩, by dsimp only; rw [intPower_zero_eq_e hL hqm, (hL.1 x).1]⟩
  let φ : Set.range q × Q → M := fun p => op (rep p.2) p.1.1
  have hφ_inj : Function.Injective φ := by
    rintro ⟨c₁, cl₁⟩ ⟨c₂, cl₂⟩ heq
    have hmem₁ : φ (c₁, cl₁) ∈ leftCoset op (rep cl₁) (Set.range q) := ⟨c₁.1, c₁.2, rfl⟩
    have hmem₂ : φ (c₁, cl₁) ∈ leftCoset op (rep cl₂) (Set.range q) := ⟨c₂.1, c₂.2, heq.symm⟩
    have hcos : leftCoset op (rep cl₁) (Set.range q) = leftCoset op (rep cl₂) (Set.range q) := by
      rw [hcoset_eq (rep cl₁) _ hmem₁, ← hcoset_eq (rep cl₂) _ hmem₂]
    have hcl : cl₁ = cl₂ := by
      rw [← hrep_mk cl₁, ← hrep_mk cl₂]
      exact Quotient.sound hcos
    subst hcl
    have hc : c₁ = c₂ := Subtype.ext ((hL.2 (rep cl₁) _).1.unique heq rfl)
    exact Prod.ext hc rfl
  have hφ_surj : Function.Surjective φ := by
    intro y
    let cl := Quotient.mk s y
    have hcos : leftCoset op (rep cl) (Set.range q) = leftCoset op y (Set.range q) :=
      Quotient.exact (hrep_mk cl)
    have hy : y ∈ leftCoset op (rep cl) (Set.range q) := by rw [hcos]; exact hmem_self y
    rcases hy with ⟨c, hc, hcy⟩
    exact ⟨(⟨c, hc⟩, cl), hcy⟩
  refine ⟨#Q, ?_⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩), Cardinal.mk_prod,
    Cardinal.lift_id, Cardinal.lift_id]

end Diassociative

end Liner
