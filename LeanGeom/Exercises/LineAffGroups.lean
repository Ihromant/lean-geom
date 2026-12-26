import LeanGeom.Liner.LineAffGroups.GroupableLiners
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Exercises for Chapter 20

Formalization of standalone exercises from Chapter 20 of *Liner Geometry*:
- Exercise 20.2.1: two permutation groups on `Fin 4` isomorphic as groups but not as
  permutation groups.
- Exercise 20.3.3: every `n`-sharp set of permutations is `k`-sharp for all `k ≥ n`.
- Exercise 20.3.7: for `Fintype.card α ≤ 4`, `Sym(α)` is of affine type.
- Exercise 20.4.3: the integer grid `ℤ²` is a groupable hyperbolic plane.
-/

universe u v

namespace Liner

open scoped Cardinal

/-! ### Exercise 20.2.1 -/

/-- **Exercise 20.2.1**: There exist two permutation groups on `Fin 4` that are isomorphic as
groups but not isomorphic as permutation groups. -/
theorem exercise_20_2_1 :
    ∃ G H : Subgroup (Equiv.Perm (Fin 4)), Nonempty (G ≃* H) ∧ ¬ IsPermGroupIso G H := by
  let g : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let h : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hg2 : g * g = 1 := by decide
  have hh2 : h * h = 1 := by decide
  have hg1 : g ≠ 1 := by decide
  have hh1 : h ≠ 1 := by decide
  let G : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {1, g}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul g)
        · exact Or.inr (mul_one g)
        · exact Or.inl hg2
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (eq_inv_of_mul_eq_one_right hg2).symm }
  let H : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {1, h}
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (mul_one 1)
        · exact Or.inr (one_mul h)
        · exact Or.inr (mul_one h)
        · exact Or.inl hh2
      one_mem' := Or.inl rfl
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (eq_inv_of_mul_eq_one_right hh2).symm }
  refine ⟨G, H, ⟨?_⟩, ?_⟩
  · refine
      { toFun := fun x => if x.1 = 1 then ⟨1, Or.inl rfl⟩ else ⟨h, Or.inr rfl⟩
        invFun := fun y => if y.1 = 1 then ⟨1, Or.inl rfl⟩ else ⟨g, Or.inr rfl⟩
        left_inv := fun ⟨x, hx⟩ => by
          rcases hx with rfl | rfl
          · simp
          · simp [hg1, hh1]
        right_inv := fun ⟨y, hy⟩ => by
          rcases hy with rfl | rfl
          · simp
          · simp [hg1, hh1]
        map_mul' := fun ⟨a, ha⟩ ⟨b, hb⟩ => by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact Subtype.ext (by simp)
          · exact Subtype.ext (by simp [hg1])
          · exact Subtype.ext (by simp [hg1])
          · exact Subtype.ext (by simp [hg1, hg2, hh2]) }
  · rintro ⟨e, he⟩
    have hhH : h ∈ H := Or.inr rfl
    rw [he] at hhH
    rcases hhH with ⟨x, hxG, hxe⟩
    rcases hxG with rfl | rfl
    · have : (1 : Equiv.Perm (Fin 4)) = h := by simpa using hxe
      exact hh1 this.symm
    · have hfix : h (e 2) = e 2 := by
        rw [← hxe]
        change e (g (e.symm (e 2))) = e 2
        rw [Equiv.symm_apply_apply]
        have hg2fix : g 2 = 2 := by decide
        rw [hg2fix]
      have hnofix : ∀ y : Fin 4, h y ≠ y := by decide
      exact hnofix (e 2) hfix

/-! ### Exercise 20.3.3 -/

/-- **Exercise 20.3.3**: Every `n`-sharp set of permutations is `k`-sharp for all `k ≥ n`. -/
theorem isNSharp_of_le {α : Type u} {S : Set (Equiv.Perm α)} {n k : ℕ}
    (hle : n ≤ k) (hsh : IsNSharp S n) : IsNSharp S k := by
  intro f g hf hg s₁ hs₁ s₂ hs₂ h₁ h₂
  have hemb : Function.Injective (Fin.castLE hle) :=
    fun _ _ hij => Fin.ext (congrArg (fun x : Fin k => x.val) hij)
  exact hsh (f ∘ Fin.castLE hle) (g ∘ Fin.castLE hle) (hf.comp hemb) (hg.comp hemb)
    s₁ hs₁ s₂ hs₂ (fun i => h₁ (Fin.castLE hle i)) (fun i => h₂ (Fin.castLE hle i))

/-! ### Exercise 20.3.7 -/

private lemma isAffineType_top_of_equiv {α : Type u} {β : Type v} (e : α ≃ β)
    (h : IsAffineType (⊤ : Subgroup (Equiv.Perm α))) :
    IsAffineType (⊤ : Subgroup (Equiv.Perm β)) := by
  rcases h with ⟨N, _, hNnorm, hNab, hNsh⟩
  let φ := permCongrMulEquiv e
  refine ⟨N.map φ.toMonoidHom, le_top, ?_, ?_, ?_⟩
  · rintro g _ _ ⟨n, hn, rfl⟩
    refine ⟨φ.symm g * n * (φ.symm g)⁻¹, hNnorm (φ.symm g) trivial n hn, ?_⟩
    simp [φ]
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    change φ a * φ b = φ b * φ a
    rw [← map_mul, ← map_mul]
    exact congrArg φ (congrArg Subtype.val (hNab ⟨a, ha⟩ ⟨b, hb⟩))
  · intro x y
    rcases hNsh (e.symm x) (e.symm y) with ⟨n, ⟨hn, hne⟩, huniq⟩
    refine ⟨φ n, ⟨⟨n, hn, rfl⟩, ?_⟩, ?_⟩
    · change e (n (e.symm x)) = y
      rw [hne, Equiv.apply_symm_apply]
    · rintro _ ⟨⟨m, hm, rfl⟩, hme⟩
      have hme' : m (e.symm x) = e.symm y := by
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact hme
      rw [huniq m ⟨hm, hme'⟩]
      rfl

private lemma isAffineType_top_fin_zero :
    IsAffineType (⊤ : Subgroup (Equiv.Perm (Fin 0))) :=
  ⟨⊥, le_top, fun _ _ _ hn => by rw [Subgroup.mem_bot.mp hn]; simp,
    fun a b => Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2]),
    fun x => Fin.elim0 x⟩

private lemma isAffineType_top_fin_one :
    IsAffineType (⊤ : Subgroup (Equiv.Perm (Fin 1))) :=
  ⟨⊤, le_top, fun _ _ _ _ => trivial,
    fun _ _ => Subtype.ext (Equiv.ext fun _ => Subsingleton.elim _ _),
    fun _ _ => ⟨1, ⟨trivial, Subsingleton.elim _ _⟩,
      fun _ _ => Equiv.ext fun _ => Subsingleton.elim _ _⟩⟩

private lemma isAffineType_top_fin_two :
    IsAffineType (⊤ : Subgroup (Equiv.Perm (Fin 2))) := by
  have h2 : ∀ s : Equiv.Perm (Fin 2), s = 1 ∨ s = Equiv.swap 0 1 := by decide
  refine ⟨⊤, le_top, fun _ _ _ _ => trivial, ?_, ?_⟩
  · intro a b
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    rcases h2 a.1 with ha | ha <;> rcases h2 b.1 with hb | hb <;> rw [ha, hb] <;> decide
  · intro x y
    fin_cases x <;> fin_cases y
    · exact ⟨1, ⟨trivial, rfl⟩, fun s ⟨_, hs⟩ => by rcases h2 s with rfl | rfl <;> simp_all⟩
    · exact ⟨Equiv.swap 0 1, ⟨trivial, by decide⟩,
        fun s ⟨_, hs⟩ => by rcases h2 s with rfl | rfl <;> simp_all⟩
    · exact ⟨Equiv.swap 0 1, ⟨trivial, by decide⟩,
        fun s ⟨_, hs⟩ => by rcases h2 s with rfl | rfl <;> simp_all⟩
    · exact ⟨1, ⟨trivial, rfl⟩, fun s ⟨_, hs⟩ => by rcases h2 s with rfl | rfl <;> simp_all⟩

private lemma isAffineType_top_fin_three :
    IsAffineType (⊤ : Subgroup (Equiv.Perm (Fin 3))) := by
  let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c2 : Equiv.Perm (Fin 3) := c1 * c1
  have hmem : ∀ f : Equiv.Perm (Fin 3),
      (f = 1 ∨ ∀ x : Fin 3, f x ≠ x) ↔ f = 1 ∨ f = c1 ∨ f = c2 := by decide
  let N : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {f | f = 1 ∨ ∀ x : Fin 3, f x ≠ x}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, hmem] at ha hb ⊢
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, hmem] at ha ⊢
        rcases ha with rfl | rfl | rfl <;> decide }
  refine ⟨N, le_top, ?_, ?_, ?_⟩
  · intro g _ n hn
    rcases hn with rfl | hnofix
    · left; group
    · right
      intro x hx
      have hgx : n (g⁻¹ x) = g⁻¹ x := by
        apply g.injective
        simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hx
      exact hnofix (g⁻¹ x) hgx
  · intro a b
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    have ha := (hmem a.1).mp a.2
    have hb := (hmem b.1).mp b.2
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;> decide
  · intro x y
    have huniq : ∀ {s₁ s₂ : Equiv.Perm (Fin 3)},
        s₁ ∈ N → s₂ ∈ N → s₁ x = s₂ x → s₁ = s₂ := by
      intro s₁ s₂ hs₁ hs₂ heq
      rcases (hmem s₁).mp hs₁ with rfl | rfl | rfl <;>
        rcases (hmem s₂).mp hs₂ with rfl | rfl | rfl <;>
        (try rfl) <;>
        (exfalso; revert heq; fin_cases x <;> decide)
    have hc1 : c1 ∈ N := (hmem c1).mpr (Or.inr (Or.inl rfl))
    have hc2 : c2 ∈ N := (hmem c2).mpr (Or.inr (Or.inr rfl))
    fin_cases x <;> fin_cases y
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩
    · exact ⟨c1, ⟨hc1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hc1 (h.trans (by decide))⟩
    · exact ⟨c2, ⟨hc2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hc2 (h.trans (by decide))⟩
    · exact ⟨c2, ⟨hc2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hc2 (h.trans (by decide))⟩
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩
    · exact ⟨c1, ⟨hc1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hc1 (h.trans (by decide))⟩
    · exact ⟨c1, ⟨hc1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hc1 (h.trans (by decide))⟩
    · exact ⟨c2, ⟨hc2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hc2 (h.trans (by decide))⟩
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩

private lemma isAffineType_top_fin_four :
    IsAffineType (⊤ : Subgroup (Equiv.Perm (Fin 4))) := by
  let v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let v3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hmem : ∀ f : Equiv.Perm (Fin 4),
      (f = 1 ∨ (f * f = 1 ∧ ∀ x : Fin 4, f x ≠ x)) ↔
        f = 1 ∨ f = v1 ∨ f = v2 ∨ f = v3 := by
    intro f
    constructor
    · rintro (rfl | ⟨hf2, hnofix⟩)
      · exact Or.inl rfl
      · have hinv : ∀ x : Fin 4, f (f x) = x :=
          fun x => congrArg (fun p : Equiv.Perm (Fin 4) => p x) hf2
        generalize h0 : f 0 = a0
        fin_cases a0
        · exact absurd h0 (hnofix 0)
        · change f 0 = 1 at h0
          have h1 : f 1 = 0 := by rw [← h0, hinv 0]
          have h2 : f 2 = 3 := by
            generalize h2' : f 2 = a2
            fin_cases a2
            · exact absurd (f.injective (h2'.trans h1.symm)) (by decide)
            · exact absurd (f.injective (h2'.trans h0.symm)) (by decide)
            · exact absurd h2' (hnofix 2)
            · rfl
          have h3 : f 3 = 2 := by rw [← h2, hinv 2]
          right; left
          apply Equiv.ext; intro x; fin_cases x
          · change f 0 = v1 0; rw [h0]; decide
          · change f 1 = v1 1; rw [h1]; decide
          · change f 2 = v1 2; rw [h2]; decide
          · change f 3 = v1 3; rw [h3]; decide
        · change f 0 = 2 at h0
          have h2 : f 2 = 0 := by rw [← h0, hinv 0]
          have h1 : f 1 = 3 := by
            generalize h1' : f 1 = a1
            fin_cases a1
            · exact absurd (f.injective (h1'.trans h2.symm)) (by decide)
            · exact absurd h1' (hnofix 1)
            · exact absurd (f.injective (h1'.trans h0.symm)) (by decide)
            · rfl
          have h3 : f 3 = 1 := by rw [← h1, hinv 1]
          right; right; left
          apply Equiv.ext; intro x; fin_cases x
          · change f 0 = v2 0; rw [h0]; decide
          · change f 1 = v2 1; rw [h1]; decide
          · change f 2 = v2 2; rw [h2]; decide
          · change f 3 = v2 3; rw [h3]; decide
        · change f 0 = 3 at h0
          have h3 : f 3 = 0 := by rw [← h0, hinv 0]
          have h1 : f 1 = 2 := by
            generalize h1' : f 1 = a1
            fin_cases a1
            · exact absurd (f.injective (h1'.trans h3.symm)) (by decide)
            · exact absurd h1' (hnofix 1)
            · rfl
            · exact absurd (f.injective (h1'.trans h0.symm)) (by decide)
          have h2 : f 2 = 1 := by rw [← h1, hinv 1]
          right; right; right
          apply Equiv.ext; intro x; fin_cases x
          · change f 0 = v3 0; rw [h0]; decide
          · change f 1 = v3 1; rw [h1]; decide
          · change f 2 = v3 2; rw [h2]; decide
          · change f 3 = v3 3; rw [h3]; decide
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
      · exact Or.inr (by decide)
  let N : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {f | f = 1 ∨ (f * f = 1 ∧ ∀ x : Fin 4, f x ≠ x)}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, hmem] at ha hb ⊢
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
      one_mem' := Or.inl rfl
      inv_mem' := by
        intro a ha
        rcases ha with rfl | ⟨ha2, hnofix⟩
        · exact Or.inl inv_one
        · rw [(eq_inv_of_mul_eq_one_right ha2).symm]
          exact Or.inr ⟨ha2, hnofix⟩ }
  refine ⟨N, le_top, ?_, ?_, ?_⟩
  · intro g _ n hn
    rcases hn with rfl | ⟨hn2, hnofix⟩
    · left; group
    · right
      refine ⟨by calc (g * n * g⁻¹) * (g * n * g⁻¹) = g * (n * n) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [hn2]
        _ = 1 := by group, fun x hx => ?_⟩
      have hgx : n (g⁻¹ x) = g⁻¹ x := by
        apply g.injective
        simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using hx
      exact hnofix (g⁻¹ x) hgx
  · intro a b
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    have ha := (hmem a.1).mp a.2
    have hb := (hmem b.1).mp b.2
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rw [ha, hb] <;> decide
  · intro x y
    have huniq : ∀ {s₁ s₂ : Equiv.Perm (Fin 4)},
        s₁ ∈ N → s₂ ∈ N → s₁ x = s₂ x → s₁ = s₂ := by
      intro s₁ s₂ hs₁ hs₂ heq
      rcases (hmem s₁).mp hs₁ with rfl | rfl | rfl | rfl <;>
        rcases (hmem s₂).mp hs₂ with rfl | rfl | rfl | rfl <;>
        (try rfl) <;>
        (exfalso; revert heq; fin_cases x <;> decide)
    have hv1 : v1 ∈ N := (hmem v1).mpr (Or.inr (Or.inl rfl))
    have hv2 : v2 ∈ N := (hmem v2).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hv3 : v3 ∈ N := (hmem v3).mpr (Or.inr (Or.inr (Or.inr rfl)))
    fin_cases x <;> fin_cases y
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩
    · exact ⟨v1, ⟨hv1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv1 (h.trans (by decide))⟩
    · exact ⟨v2, ⟨hv2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv2 (h.trans (by decide))⟩
    · exact ⟨v3, ⟨hv3, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv3 (h.trans (by decide))⟩
    · exact ⟨v1, ⟨hv1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv1 (h.trans (by decide))⟩
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩
    · exact ⟨v3, ⟨hv3, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv3 (h.trans (by decide))⟩
    · exact ⟨v2, ⟨hv2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv2 (h.trans (by decide))⟩
    · exact ⟨v2, ⟨hv2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv2 (h.trans (by decide))⟩
    · exact ⟨v3, ⟨hv3, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv3 (h.trans (by decide))⟩
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩
    · exact ⟨v1, ⟨hv1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv1 (h.trans (by decide))⟩
    · exact ⟨v3, ⟨hv3, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv3 (h.trans (by decide))⟩
    · exact ⟨v2, ⟨hv2, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv2 (h.trans (by decide))⟩
    · exact ⟨v1, ⟨hv1, by decide⟩, fun s ⟨hs, h⟩ => huniq hs hv1 (h.trans (by decide))⟩
    · exact ⟨1, ⟨Or.inl rfl, rfl⟩, fun s ⟨hs, h⟩ => huniq hs (Or.inl rfl) h⟩

/-- **Exercise 20.3.7**: For any finite set `α` with `Fintype.card α ≤ 4`, the symmetric group
`Sym(α)` is of affine type. -/
theorem isAffineType_top_of_card_le_four {α : Type u} [Fintype α]
    (hcard : Fintype.card α ≤ 4) :
    IsAffineType (⊤ : Subgroup (Equiv.Perm α)) := by
  have hfin : ∀ n : ℕ, n ≤ 4 → Fintype.card α = n →
      IsAffineType (⊤ : Subgroup (Equiv.Perm α)) := by
    intro n hn hcn
    let e : Fin n ≃ α := (Fintype.equivFinOfCardEq hcn).symm
    match n with
    | 0 =>
      exact isAffineType_top_of_equiv (Fintype.equivFinOfCardEq hcn).symm isAffineType_top_fin_zero
    | 1 =>
      exact isAffineType_top_of_equiv (Fintype.equivFinOfCardEq hcn).symm isAffineType_top_fin_one
    | 2 =>
      exact isAffineType_top_of_equiv (Fintype.equivFinOfCardEq hcn).symm isAffineType_top_fin_two
    | 3 =>
      exact isAffineType_top_of_equiv (Fintype.equivFinOfCardEq hcn).symm isAffineType_top_fin_three
    | 4 =>
      exact isAffineType_top_of_equiv (Fintype.equivFinOfCardEq hcn).symm isAffineType_top_fin_four
    | _ + 5 => omega
  exact hfin (Fintype.card α) hcard rfl

/-! ### Exercise 20.4.3 -/

/-- Points of the integer lattice `ℤ²`, viewed as a subliner of `ℝ²` (Exercise 20.4.3). -/
@[ext]
structure IntGridPt where
  x : ℤ
  y : ℤ
  deriving DecidableEq

/-- Collinearity determinant for three points of `IntGridPt`. -/
def intGridDet (a b c : IntGridPt) : ℤ :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

/-- Liner structure on `ℤ²` inherited from `ℝ²`. -/
instance instLinerIntGridPt : Liner IntGridPt where
  L a b c := (a = c → b = a) ∧ intGridDet a b c = 0
  identity h := (h.1 rfl).symm
  refl x y :=
    ⟨⟨fun _ => rfl, by simp [intGridDet]⟩,
     ⟨fun h => h.symm, by simp [intGridDet]; ring⟩⟩
  exchange {a b x y} hx hy hxy := by
    have hab : a ≠ b := fun h => hxy ((hx.1 h).trans (hy.1 h).symm)
    have hx0 : intGridDet a x b = 0 := hx.2
    have hy0 : intGridDet a y b = 0 := hy.2
    have hdet1 : intGridDet x a y = 0 := by
      have hne : b.x - a.x ≠ 0 ∨ b.y - a.y ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hab (IntGridPt.ext (sub_eq_zero.mp hboth.1).symm (sub_eq_zero.mp hboth.2).symm)
      rcases hne with hbx | hby
      · have hmul : (b.x - a.x) * intGridDet x a y = 0 := by
          calc (b.x - a.x) * intGridDet x a y
              = (x.x - a.x) * intGridDet a y b - (y.x - a.x) * intGridDet a x b := by
                simp only [intGridDet]; ring
            _ = (x.x - a.x) * 0 - (y.x - a.x) * 0 := by rw [hy0, hx0]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul).resolve_left hbx
      · have hmul : (b.y - a.y) * intGridDet x a y = 0 := by
          calc (b.y - a.y) * intGridDet x a y
              = (x.y - a.y) * intGridDet a y b - (y.y - a.y) * intGridDet a x b := by
                simp only [intGridDet]; ring
            _ = (x.y - a.y) * 0 - (y.y - a.y) * 0 := by rw [hy0, hx0]
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul).resolve_left hby
    have hdet2 : intGridDet x b y = 0 := by
      calc intGridDet x b y
          = intGridDet x a y - intGridDet a y b + intGridDet a x b := by
            simp only [intGridDet]; ring
        _ = 0 - 0 + 0 := by rw [hdet1, hy0, hx0]
        _ = 0 := by ring
    exact ⟨⟨fun h => absurd h hxy, hdet1⟩, ⟨fun h => absurd h hxy, hdet2⟩⟩

private def intGridTra (a : IntGridPt) : Equiv.Perm IntGridPt where
  toFun p := ⟨p.x + a.x, p.y + a.y⟩
  invFun p := ⟨p.x - a.x, p.y - a.y⟩
  left_inv p := IntGridPt.ext (by ring) (by ring)
  right_inv p := IntGridPt.ext (by ring) (by ring)

private lemma intGrid_isPlaneLiner : IsPlaneLiner IntGridPt := by
  have hle : rank (Set.univ : Set IntGridPt) ≤ 3 := by
    let B : Set IntGridPt := {⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩}
    have hcov : (Set.univ : Set IntGridPt) ⊆ flatHull B := by
      intro p _
      have h00 : (⟨0, 0⟩ : IntGridPt) ∈ flatHull B := subset_flatHull B (by simp [B])
      have h10 : (⟨1, 0⟩ : IntGridPt) ∈ flatHull B := subset_flatHull B (by simp [B])
      have h01 : (⟨0, 1⟩ : IntGridPt) ∈ flatHull B := subset_flatHull B (by simp [B])
      have hX : ∀ k : ℤ, (⟨k, 0⟩ : IntGridPt) ∈ flatHull B := fun k =>
        isFlat_flatHull B _ h00 _ h10 ⟨fun h => absurd h (by decide), by simp [intGridDet]⟩
      have hY : ∀ m : ℤ, (⟨0, m⟩ : IntGridPt) ∈ flatHull B := fun m =>
        isFlat_flatHull B _ h00 _ h01 ⟨fun h => absurd h (by decide), by simp [intGridDet]⟩
      by_cases hx : p.x = 0
      · have : p = ⟨0, p.y⟩ := IntGridPt.ext hx rfl
        rw [this]; exact hY p.y
      · have hne : (⟨2 * p.x, 0⟩ : IntGridPt) ≠ ⟨0, 2 * p.y⟩ := fun h =>
          hx (by have := congrArg IntGridPt.x h; dsimp at this; omega)
        exact isFlat_flatHull B _ (hX (2 * p.x)) _ (hY (2 * p.y))
          ⟨fun h => absurd h hne, by simp [intGridDet]; ring⟩
    exact (rank_le_mk_of_subset_flatHull hcov).trans (mk_triple_le_three _ _ _)
  have hge : (3 : Cardinal.{0}) ≤ rank (Set.univ : Set IntGridPt) := by
    by_contra hlt
    push Not at hlt
    have hle2 : rank (Set.univ : Set IntGridPt) ≤ 2 := cardinal_le_nat_of_lt_succ hlt
    rcases exists_set_mk_eq_rank (Set.univ : Set IntGridPt) with ⟨B, hBcov, hBmk⟩
    rw [← hBmk] at hle2
    by_cases h2 : (2 : Cardinal.{0}) ≤ #B
    · have hlt3 : #B < 3 := lt_of_le_of_lt hle2 (by norm_num)
      rcases exists_pair_eq_of_two_le_mk_lt_three h2 hlt3 with ⟨a, b, hab, rfl⟩
      rw [flatHull_pair] at hBcov
      have h00 : (⟨0, 0⟩ : IntGridPt) ∈ line a b := hBcov trivial
      have h10 : (⟨1, 0⟩ : IntGridPt) ∈ line a b := hBcov trivial
      have h01 : (⟨0, 1⟩ : IntGridPt) ∈ line a b := hBcov trivial
      have hL : line a b = line ⟨0, 0⟩ ⟨1, 0⟩ :=
        (line_eq_of_mem h00 h10 (by decide)).symm
      rw [hL] at h01
      have hdet : intGridDet ⟨0, 0⟩ ⟨0, 1⟩ ⟨1, 0⟩ = 0 := h01.2
      simp [intGridDet] at hdet
    · push Not at h2
      have hle1 : #B ≤ 1 := cardinal_le_nat_of_lt_succ h2
      have : Subsingleton B := Cardinal.le_one_iff_subsingleton.mp hle1
      have hBsub : B.Subsingleton :=
        fun u hu v hv => congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : B) ⟨v, hv⟩)
      have hBflat : IsFlat B := by
        rcases hBsub.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
        · exact isFlat_empty
        · exact isFlat_singleton p
      rw [flatHull_eq_self hBflat] at hBcov
      exact (by decide : (⟨0, 0⟩ : IntGridPt) ≠ ⟨1, 0⟩) (hBsub (hBcov trivial) (hBcov trivial))
  exact le_antisymm hle hge

private lemma intGrid_isLong_three : IsLong IntGridPt 3 := by
  rintro L ⟨a, b, hab, rfl⟩
  let c : IntGridPt := ⟨2 * b.x - a.x, 2 * b.y - a.y⟩
  have hac : a ≠ c := fun h => hab (IntGridPt.ext
    (by have := congrArg IntGridPt.x h; dsimp [c] at this; omega)
    (by have := congrArg IntGridPt.y h; dsimp [c] at this; omega))
  have hbc : b ≠ c := fun h => hab (IntGridPt.ext
    (by have := congrArg IntGridPt.x h; dsimp [c] at this; omega)
    (by have := congrArg IntGridPt.y h; dsimp [c] at this; omega))
  have hsub : ({a, b, c} : Set IntGridPt) ⊆ line a b := by
    rintro p (rfl | rfl | rfl)
    · exact refl_left p b
    · exact refl_right a p
    · exact ⟨fun h => absurd h hab, by simp [intGridDet, c]; ring⟩
  calc (3 : Cardinal.{0}) = #({a, b, c} : Set IntGridPt) :=
        (mk_triple_eq_three hab hac hbc).symm
    _ ≤ #(line a b) := Cardinal.mk_le_mk_of_subset hsub

private lemma intGrid_isHyperbolic : IsHyperbolic IntGridPt := by
  intro o x y p ⟨hpxy, hpnot⟩
  have hpox : p ∉ line o x := fun h => hpnot (Or.inl h)
  have hpoy : p ∉ line o y := fun h => hpnot (Or.inr h)
  have hox : o ≠ x := fun h => hpoy (h ▸ hpxy)
  have hoy : o ≠ y := fun h => hpox (h ▸ (line_comm x y ▸ hpxy))
  have hxy : x ≠ y :=
    fun h => hpox (by rw [h, line_self] at hpxy; rw [hpxy, h]; exact refl_right o y)
  set dx : ℤ := x.x - o.x
  set dy : ℤ := x.y - o.y
  set ex : ℤ := y.x - o.x
  set ey : ℤ := y.y - o.y
  set px : ℤ := p.x - o.x
  set py : ℤ := p.y - o.y
  set A : ℤ := dx * py - dy * px
  set B : ℤ := ex * py - ey * px
  set D : ℤ := dx * ey - dy * ex
  have hA : A ≠ 0 := fun h => hpox ⟨fun h' => absurd h' hox, by simp only [intGridDet]; linarith⟩
  have hB : B ≠ 0 := fun h => hpoy ⟨fun h' => absurd h' hoy, by simp only [intGridDet]; linarith⟩
  have hD : D ≠ 0 := by
    intro h
    have hyox : y ∈ line o x := ⟨fun h' => absurd h' hox, by simp only [intGridDet]; linarith⟩
    have hL : line x y = line o x := line_eq_of_mem (refl_right o x) hyox hxy
    exact hpox (hL ▸ hpxy)
  have hdisj : ∀ k : ℤ,
      (A.natAbs + (A * B * dx).natAbs + (A * B * dy).natAbs + 1 : ℤ) ≤ k →
      line ⟨o.x + k * ex, o.y + k * ey⟩ p ∩ line o x = ∅ := by
    intro k hk
    ext q
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hqup hqox
    set qx : ℤ := q.x - o.x
    set qy : ℤ := q.y - o.y
    have h1 : qx * dy - qy * dx = 0 := hqox.2
    have h2 : (qx - k * ex) * (py - k * ey) - (qy - k * ey) * (px - k * ex) = 0 := by
      have hdet := hqup.2
      simp only [intGridDet] at hdet
      have : (qx - k * ex) * (py - k * ey) - (qy - k * ey) * (px - k * ex) =
          (q.x - (o.x + k * ex)) * (p.y - (o.y + k * ey)) -
          (q.y - (o.y + k * ey)) * (p.x - (o.x + k * ex)) := by
        simp only [qx, qy, px, py]; ring
      rw [this, hdet]
    have hqx : qx * (A - k * D) = k * B * dx := by
      have hdiff : qx * (A - k * D) - k * B * dx = 0 := by
        simp only [A, B, D]
        calc qx * (dx * py - dy * px - k * (dx * ey - dy * ex)) - k * (ex * py - ey * px) * dx
            = dx * ((qx - k * ex) * (py - k * ey) - (qy - k * ey) * (px - k * ex)) -
              (px - k * ex) * (qx * dy - qy * dx) := by ring
          _ = dx * 0 - (px - k * ex) * 0 := by rw [h2, h1]
          _ = 0 := by ring
      linarith
    have hqy : qy * (A - k * D) = k * B * dy := by
      have hdiff : qy * (A - k * D) - k * B * dy = 0 := by
        simp only [A, B, D]
        calc qy * (dx * py - dy * px - k * (dx * ey - dy * ex)) - k * (ex * py - ey * px) * dy
            = dy * ((qx - k * ex) * (py - k * ey) - (qy - k * ey) * (px - k * ex)) -
              (py - k * ey) * (qx * dy - qy * dx) := by ring
          _ = dy * 0 - (py - k * ey) * 0 := by rw [h2, h1]
          _ = 0 := by ring
      linarith
    have hmul_x : (D * qx + B * dx) * (A - k * D) = A * B * dx := by
      calc (D * qx + B * dx) * (A - k * D)
          = D * (qx * (A - k * D)) + B * dx * (A - k * D) := by ring
        _ = D * (k * B * dx) + B * dx * (A - k * D) := by rw [hqx]
        _ = A * B * dx := by ring
    have hmul_y : (D * qy + B * dy) * (A - k * D) = A * B * dy := by
      calc (D * qy + B * dy) * (A - k * D)
          = D * (qy * (A - k * D)) + B * dy * (A - k * D) := by ring
        _ = D * (k * B * dy) + B * dy * (A - k * D) := by rw [hqy]
        _ = A * B * dy := by ring
    have hAkD : (A * B * dx).natAbs + (A * B * dy).natAbs < (A - k * D).natAbs := by
      have hD1 : 1 ≤ D.natAbs := Int.natAbs_pos.mpr hD
      have hk0 : 0 ≤ k := by omega
      have hkd : k.natAbs ≤ (k * D).natAbs := by
        rw [Int.natAbs_mul]
        exact Nat.le_mul_of_pos_right k.natAbs hD1
      have htri : (k * D).natAbs ≤ (A - k * D).natAbs + A.natAbs := by
        have h1' : k * D = A - (A - k * D) := by ring
        omega
      omega
    have hdxdy : dx ≠ 0 ∨ dy ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hox (IntGridPt.ext (sub_eq_zero.mp hboth.1).symm (sub_eq_zero.mp hboth.2).symm)
    rcases hdxdy with hdx | hdy
    · have hne : A * B * dx ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hdx
      have hpos : 0 < (A * B * dx).natAbs := Int.natAbs_pos.mpr hne
      have habs : (D * qx + B * dx).natAbs * (A - k * D).natAbs = (A * B * dx).natAbs := by
        rw [← Int.natAbs_mul, hmul_x]
      have hfac : 1 ≤ (D * qx + B * dx).natAbs := by
        by_contra h0
        have : (D * qx + B * dx).natAbs = 0 := by omega
        rw [this, zero_mul] at habs
        omega
      have hle : (A - k * D).natAbs ≤ (A * B * dx).natAbs := by
        rw [← habs]; exact Nat.le_mul_of_pos_left _ hfac
      omega
    · have hne : A * B * dy ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hdy
      have hpos : 0 < (A * B * dy).natAbs := Int.natAbs_pos.mpr hne
      have habs : (D * qy + B * dy).natAbs * (A - k * D).natAbs = (A * B * dy).natAbs := by
        rw [← Int.natAbs_mul, hmul_y]
      have hfac : 1 ≤ (D * qy + B * dy).natAbs := by
        by_contra h0
        have : (D * qy + B * dy).natAbs = 0 := by omega
        rw [this, zero_mul] at habs
        omega
      have hle : (A - k * D).natAbs ≤ (A * B * dy).natAbs := by
        rw [← habs]; exact Nat.le_mul_of_pos_left _ hfac
      omega
  let m : ℤ := (A.natAbs + (A * B * dx).natAbs + (A * B * dy).natAbs + 1 : ℕ)
  let u : IntGridPt := ⟨o.x + m * ex, o.y + m * ey⟩
  let v : IntGridPt := ⟨o.x + (m + 1) * ex, o.y + (m + 1) * ey⟩
  refine ⟨u, ⟨fun h => absurd h hoy, by simp [intGridDet, u, ex, ey]; ring⟩,
    v, ⟨fun h => absurd h hoy, by simp [intGridDet, v, ex, ey]; ring⟩, ?_,
    hdisj m (by omega), hdisj (m + 1) (by omega)⟩
  intro huv
  have hexey : ex ≠ 0 ∨ ey ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hoy (IntGridPt.ext (sub_eq_zero.mp hboth.1).symm (sub_eq_zero.mp hboth.2).symm)
  rcases hexey with hex | hey
  · have := congrArg IntGridPt.x huv; dsimp [u, v] at this; exact hex (by linarith [add_mul m 1 ex])
  · have := congrArg IntGridPt.y huv; dsimp [u, v] at this; exact hey (by linarith [add_mul m 1 ey])

private lemma intGrid_isGroupable : IsGroupable IntGridPt := by
  let G : Subgroup (Equiv.Perm IntGridPt) :=
    { carrier := {f | ∃ a : IntGridPt, f = intGridTra a}
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨⟨a.x + b.x, a.y + b.y⟩, by
          ext p <;> simp [intGridTra, Equiv.Perm.mul_apply] <;> ring⟩
      one_mem' := ⟨⟨0, 0⟩, by ext p <;> simp [intGridTra]⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨-a.x, -a.y⟩, by
          ext p <;> simp [intGridTra, Equiv.Perm.inv_def, sub_eq_add_neg]⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro p q
    refine ⟨intGridTra ⟨q.x - p.x, q.y - p.y⟩,
      ⟨⟨⟨q.x - p.x, q.y - p.y⟩, rfl⟩, IntGridPt.ext (by simp [intGridTra]) (by simp [intGridTra])⟩,
      ?_⟩
    rintro _ ⟨⟨a, rfl⟩, hap⟩
    have ha : a = ⟨q.x - p.x, q.y - p.y⟩ := IntGridPt.ext
      (by have : p.x + a.x = q.x := congrArg IntGridPt.x hap; dsimp only; omega)
      (by have : p.y + a.y = q.y := congrArg IntGridPt.y hap; dsimp only; omega)
    rw [ha]
  · rintro L ⟨p, q, hpq, rfl⟩ u hu
    let H : Subgroup (Equiv.Perm IntGridPt) :=
      { carrier := {f | ∃ a : IntGridPt, f = intGridTra a ∧
          a.x * (q.y - p.y) - a.y * (q.x - p.x) = 0}
        mul_mem' := by
          rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
          refine ⟨⟨a.x + b.x, a.y + b.y⟩,
            by ext z <;> simp [intGridTra, Equiv.Perm.mul_apply] <;> ring, by linarith⟩
        one_mem' := ⟨⟨0, 0⟩, by ext z <;> simp [intGridTra], by ring⟩
        inv_mem' := by
          rintro _ ⟨a, rfl, ha⟩
          refine ⟨⟨-a.x, -a.y⟩,
            by ext z <;> simp [intGridTra, Equiv.Perm.inv_def, sub_eq_add_neg], by linarith⟩ }
    refine ⟨H, ?_, ?_⟩
    · ext f
      constructor
      · rintro ⟨a, rfl, ha⟩
        refine ⟨⟨a, rfl⟩, ⟨fun h => absurd h hpq, ?_⟩⟩
        have hu0 : (u.x - p.x) * (q.y - p.y) - (u.y - p.y) * (q.x - p.x) = 0 := hu.2
        change (u.x + a.x - p.x) * (q.y - p.y) - (u.y + a.y - p.y) * (q.x - p.x) = 0
        linarith
      · rintro ⟨⟨a, rfl⟩, hmem⟩
        refine ⟨a, rfl, ?_⟩
        have hu0 : (u.x - p.x) * (q.y - p.y) - (u.y - p.y) * (q.x - p.x) = 0 := hu.2
        have ha0 : (u.x + a.x - p.x) * (q.y - p.y) - (u.y + a.y - p.y) * (q.x - p.x) = 0 := hmem.2
        linarith
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl, hb⟩
      refine ⟨b, ?_, hb⟩
      ext z <;> simp only [intGridTra, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
        Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk] <;> ring

/-- **Exercise 20.4.3**: There exists a groupable hyperbolic (and Lobachevsky) plane. -/
theorem exercise_20_4_3 :
    ∃ (X : Type) (_ : Liner X),
      IsPlaneLiner X ∧ IsHyperbolic X ∧ IsLobachevsky X ∧ IsGroupable X :=
  ⟨IntGridPt, instLinerIntGridPt, intGrid_isPlaneLiner, intGrid_isHyperbolic,
    isLobachevsky_of_isLong_three_and_isHyperbolic intGrid_isLong_three intGrid_isHyperbolic,
    intGrid_isGroupable⟩

end Liner
