import LeanGeom.Liner.Free.Closure
import LeanGeom.Liner.Axioms.Parallelity
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The Free Projectivization of a Liner (Chapter 9, §9.2)

Formalizes the free projectivization `FreeProj X` of a liner `X` as the direct limit of
iterated free closures `FreeStage X n`, together with:
- Theorem 9.2.1 (cardinality, no-disjoint-lines case, `ℵ₀`-long projective plane, rank,
  finite 3-wide subliners),
- Theorem 9.2.2 (functoriality on isomorphisms),
- Theorem 9.2.4, Corollary 9.2.5, Theorem 9.2.6, Theorem 9.2.7 (finite 3-wide rigidity & Aut),
- Theorem 9.2.11 (abstract version: finite 3-wide rigid liner with disjoint lines yields a
  rigid countable `ℵ₀`-long projective plane),
- Corollary 9.2.13 (embedding any liner into an `ℵ₀`-long projective plane).
-/

universe u

namespace Liner

open scoped Cardinal

section FreeStageDef

variable (X : Type u) [Liner X]

private def freeStagePair : ℕ → Σ Y : Type u, Liner Y
  | 0 => ⟨X, inferInstance⟩
  | n + 1 =>
    let prev := freeStagePair n
    ⟨@FreeClosure prev.1 prev.2, @FreeClosure.instLiner prev.1 prev.2⟩

/-- The `n`-th iterated free closure `X_n` of `X` (§9.2): `X_0 = X`, `X_{n+1} = FreeClosure X_n`. -/
abbrev FreeStage (n : ℕ) : Type u := (freeStagePair X n).1

/-- The `Liner` instance on `FreeStage X n`. -/
instance instLinerFreeStage (n : ℕ) : Liner (FreeStage X n) := (freeStagePair X n).2

end FreeStageDef

namespace FreeProj

variable {X : Type u} [Liner X]

/-- Canonical transition map `X_m → X_n` for `m ≤ n`. -/
def stageMap : ∀ {m n : ℕ}, m ≤ n → FreeStage X m → FreeStage X n
  | m, 0, h, x => (Nat.le_zero.mp h) ▸ x
  | m, n + 1, h, x =>
    if hlt : m ≤ n then Sum.inl (stageMap hlt x)
    else (show m = n + 1 by omega) ▸ x

lemma stageMap_refl {n : ℕ} (x : FreeStage X n) : stageMap le_rfl x = x := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [stageMap, show ¬ (n + 1 ≤ n) by omega, ↓reduceDIte]

lemma stageMap_succ {m n : ℕ} (h : m ≤ n) (x : FreeStage X m) :
    stageMap (Nat.le_succ_of_le h) x = Sum.inl (stageMap h x) := by
  simp only [stageMap, h, ↓reduceDIte]
  rfl

lemma stageMap_comp {k m n : ℕ} (h1 : k ≤ m) (h2 : m ≤ n) (x : FreeStage X k) :
    stageMap h2 (stageMap h1 x) = stageMap (h1.trans h2) x := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h2
    subst hm
    have hk : k = 0 := Nat.le_zero.mp h1
    subst hk
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [stageMap_succ hmn, stageMap_succ (h1.trans hmn), ih hmn]
    · have hm : m = n + 1 := by omega
      subst hm
      rw [stageMap_refl]

lemma stageMap_injective {m n : ℕ} (h : m ≤ n) : Function.Injective (stageMap (X := X) h) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h
    subst hm
    exact Function.injective_id
  | succ n ih =>
    by_cases hmn : m ≤ n
    · intro a b hab
      rw [stageMap_succ hmn, stageMap_succ hmn] at hab
      exact ih hmn (Sum.inl.inj hab)
    · have hm : m = n + 1 := by omega
      subst hm
      intro a b hab
      rwa [stageMap_refl, stageMap_refl] at hab

lemma stageMap_L_iff {m n : ℕ} (h : m ≤ n) (a b c : FreeStage X m) :
    L (stageMap h a) (stageMap h b) (stageMap h c) ↔ L a b c := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h
    subst hm
    rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [stageMap_succ hmn, stageMap_succ hmn, stageMap_succ hmn]
      exact (@FreeClosure.inl_L_iff (FreeStage X n) _ _ _ _).trans (ih hmn)
    · have hm : m = n + 1 := by omega
      subst hm
      rw [stageMap_refl, stageMap_refl, stageMap_refl]

/-- Equivalence relation identifying points along the direct system `FreeStage X n`. -/
def setoid (X : Type u) [Liner X] : Setoid (Σ n : ℕ, FreeStage X n) where
  r p q := ∃ (k : ℕ) (hp : p.1 ≤ k) (hq : q.1 ≤ k), stageMap hp p.2 = stageMap hq q.2
  iseqv :=
    { refl := fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨k, hp, hq, h⟩ => ⟨k, hq, hp, h.symm⟩
      trans := fun {p q r} ⟨k₁, hp₁, hq₁, h₁⟩ ⟨k₂, hq₂, hr₂, h₂⟩ =>
        let k := max k₁ k₂
        ⟨k, hp₁.trans (le_max_left _ _), hr₂.trans (le_max_right _ _), by
          rw [← stageMap_comp hp₁ (le_max_left _ _), h₁,
            stageMap_comp hq₁ (le_max_left _ _),
            ← stageMap_comp hq₂ (le_max_right _ _), h₂,
            stageMap_comp hr₂ (le_max_right _ _)]⟩ }

end FreeProj

/-- The free projectivization `X̃` of a liner `X`, defined as the direct limit
`⋃_{n ∈ ω} X_n` of iterated free closures (§9.2). -/
def FreeProj (X : Type u) [Liner X] : Type u :=
  Quotient (FreeProj.setoid X)

namespace FreeProj

variable {X : Type u} [Liner X]

/-- Canonical inclusion `X_n → FreeProj X`. -/
def stageIncl (n : ℕ) (x : FreeStage X n) : FreeProj X :=
  Quotient.mk (setoid X) ⟨n, x⟩

lemma stageIncl_stageMap {m n : ℕ} (h : m ≤ n) (x : FreeStage X m) :
    stageIncl n (stageMap h x) = stageIncl m x :=
  Quotient.sound ⟨n, le_rfl, h, stageMap_refl _⟩

lemma stageIncl_injective (n : ℕ) : Function.Injective (stageIncl (X := X) n) := by
  intro a b hab
  rcases Quotient.exact hab with ⟨k, h1, h2, heq⟩
  exact stageMap_injective h1 heq

lemma stageIncl_eq_iff {m n : ℕ} {x : FreeStage X m} {y : FreeStage X n} :
    stageIncl m x = stageIncl n y ↔
      ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k), stageMap hm x = stageMap hn y :=
  ⟨@Quotient.exact _ (setoid X) ⟨m, x⟩ ⟨n, y⟩, @Quotient.sound _ (setoid X) ⟨m, x⟩ ⟨n, y⟩⟩

lemma exists_stage (p : FreeProj X) : ∃ (n : ℕ) (x : FreeStage X n), p = stageIncl n x := by
  refine Quotient.inductionOn p ?_
  rintro ⟨n, x⟩
  exact ⟨n, x, rfl⟩

lemma exists_stage_pair (a b : FreeProj X) :
    ∃ (n : ℕ) (a' b' : FreeStage X n), a = stageIncl n a' ∧ b = stageIncl n b' := by
  rcases exists_stage a with ⟨m, a₀, rfl⟩
  rcases exists_stage b with ⟨n, b₀, rfl⟩
  let k := max m n
  exact ⟨k, stageMap (le_max_left m n) a₀, stageMap (le_max_right m n) b₀,
    (stageIncl_stageMap _ _).symm, (stageIncl_stageMap _ _).symm⟩

lemma exists_stage_triple (a b c : FreeProj X) :
    ∃ (n : ℕ) (a' b' c' : FreeStage X n),
      a = stageIncl n a' ∧ b = stageIncl n b' ∧ c = stageIncl n c' := by
  rcases exists_stage_pair a b with ⟨m, a₀, b₀, rfl, rfl⟩
  rcases exists_stage c with ⟨n, c₀, rfl⟩
  let k := max m n
  exact ⟨k, stageMap (le_max_left m n) a₀, stageMap (le_max_left m n) b₀,
    stageMap (le_max_right m n) c₀,
    (stageIncl_stageMap _ _).symm, (stageIncl_stageMap _ _).symm, (stageIncl_stageMap _ _).symm⟩

lemma exists_stage_quad (a b c d : FreeProj X) :
    ∃ (n : ℕ) (a' b' c' d' : FreeStage X n),
      a = stageIncl n a' ∧ b = stageIncl n b' ∧ c = stageIncl n c' ∧ d = stageIncl n d' := by
  rcases exists_stage_triple a b c with ⟨m, a₀, b₀, c₀, rfl, rfl, rfl⟩
  rcases exists_stage d with ⟨n, d₀, rfl⟩
  let k := max m n
  exact ⟨k, stageMap (le_max_left m n) a₀, stageMap (le_max_left m n) b₀,
    stageMap (le_max_left m n) c₀, stageMap (le_max_right m n) d₀,
    (stageIncl_stageMap _ _).symm, (stageIncl_stageMap _ _).symm,
    (stageIncl_stageMap _ _).symm, (stageIncl_stageMap _ _).symm⟩

/-- The line relation `L̃ = ⋃_{n ∈ ω} L_n` on `FreeProj X` (§9.2). -/
def projL (a b c : FreeProj X) : Prop :=
  ∃ (n : ℕ) (a' b' c' : FreeStage X n),
    a = stageIncl n a' ∧ b = stageIncl n b' ∧ c = stageIncl n c' ∧ L a' b' c'

lemma projL_stageIncl_iff (n : ℕ) (a b c : FreeStage X n) :
    projL (stageIncl n a) (stageIncl n b) (stageIncl n c) ↔ L a b c := by
  constructor
  · rintro ⟨m, a', b', c', ha, hb, hc, hL⟩
    rcases stageIncl_eq_iff.mp ha with ⟨k₁, hn₁, hm₁, heq₁⟩
    rcases stageIncl_eq_iff.mp hb with ⟨k₂, hn₂, hm₂, heq₂⟩
    rcases stageIncl_eq_iff.mp hc with ⟨k₃, hn₃, hm₃, heq₃⟩
    let k := max (max k₁ k₂) k₃
    have hnk : n ≤ k := hn₁.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hmk : m ≤ k := hm₁.trans ((le_max_left _ _).trans (le_max_left _ _))
    have ha_eq : stageMap hnk a = stageMap hmk a' := by
      rw [← stageMap_comp hn₁ ((le_max_left _ _).trans (le_max_left _ _)), heq₁,
        stageMap_comp hm₁ ((le_max_left _ _).trans (le_max_left _ _))]
    have hb_eq : stageMap hnk b = stageMap hmk b' := by
      rw [← stageMap_comp hn₂ ((le_max_right _ _).trans (le_max_left _ _)), heq₂,
        stageMap_comp hm₂ ((le_max_right _ _).trans (le_max_left _ _))]
    have hc_eq : stageMap hnk c = stageMap hmk c' := by
      rw [← stageMap_comp hn₃ (le_max_right _ _), heq₃,
        stageMap_comp hm₃ (le_max_right _ _)]
    rw [← stageMap_L_iff hnk, ha_eq, hb_eq, hc_eq, stageMap_L_iff hmk]
    exact hL
  · intro hL
    exact ⟨n, a, b, c, rfl, rfl, rfl, hL⟩

/-- The `Liner` instance on `FreeProj X` (§9.2). -/
instance instLiner : Liner (FreeProj X) where
  L := projL
  identity {a b} h := by
    rcases exists_stage_pair a b with ⟨n, a', b', rfl, rfl⟩
    rw [projL_stageIncl_iff] at h
    exact congrArg (stageIncl n) (Liner.identity h)
  refl a b := by
    rcases exists_stage_pair a b with ⟨n, a', b', rfl, rfl⟩
    exact ⟨(projL_stageIncl_iff n a' a' b').mpr (refl_left a' b'),
      (projL_stageIncl_iff n a' b' b').mpr (refl_right a' b')⟩
  exchange {a b x y} h1 h2 hxy := by
    rcases exists_stage_quad a b x y with ⟨n, a', b', x', y', rfl, rfl, rfl, rfl⟩
    rw [projL_stageIncl_iff] at h1 h2
    have hxy' : x' ≠ y' := fun h => hxy (congrArg (stageIncl n) h)
    have ⟨e1, e2⟩ := Liner.exchange h1 h2 hxy'
    exact ⟨(projL_stageIncl_iff n _ _ _).mpr e1, (projL_stageIncl_iff n _ _ _).mpr e2⟩

lemma stageIncl_L_iff (n : ℕ) (a b c : FreeStage X n) :
    L (stageIncl n a) (stageIncl n b) (stageIncl n c) ↔ L a b c :=
  projL_stageIncl_iff n a b c

/-- The canonical subliner equivalence `FreeStage X n ≃ Set.range (stageIncl n)`. -/
noncomputable def stageEquiv (n : ℕ) :
    LinerEquiv (FreeStage X n) (Set.range (stageIncl (X := X) n)) where
  toFun x := ⟨stageIncl n x, x, rfl⟩
  invFun y := Classical.choose y.2
  left_inv x :=
    stageIncl_injective n (Classical.choose_spec (⟨x, rfl⟩ : ∃ a, stageIncl n a = stageIncl n x))
  right_inv y := Subtype.ext (Classical.choose_spec y.2)
  map_L_iff := fun {a b c} => stageIncl_L_iff n a b c

lemma range_stageIncl_mono {m n : ℕ} (h : m ≤ n) :
    Set.range (stageIncl (X := X) m) ⊆ Set.range (stageIncl (X := X) n) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨stageMap h x, stageIncl_stageMap h x⟩

lemma exists_stage_of_finite {S : Set (FreeProj X)} (hfin : S.Finite) :
    ∃ n : ℕ, S ⊆ Set.range (stageIncl (X := X) n) := by
  refine Set.Finite.induction_on S hfin ⟨0, Set.empty_subset _⟩ ?_
  intro a s _ _ ⟨n, hn⟩
  rcases exists_stage a with ⟨m, a', rfl⟩
  refine ⟨max m n, ?_⟩
  rintro x (rfl | hx)
  · exact range_stageIncl_mono (le_max_left m n) ⟨a', rfl⟩
  · exact range_stageIncl_mono (le_max_right m n) (hn hx)

end FreeProj

/-! ### Theorem 9.2.1 -/

section Theorem921

variable {X : Type u} [Liner X]

private lemma mk_disjointPair_le (Y : Type u) [Liner Y] :
    #(DisjointPair Y) ≤ max #Y ℵ₀ := by
  -- Every line is `line a b` for some `(a, b) : Y × Y`
  let f : Y × Y → Set Y := fun p => line p.1 p.2
  have hlines_le : #{A : Set Y | IsLine A} ≤ #(Y × Y) := by
    have hsub : {A : Set Y | IsLine A} ⊆ Set.range f := by
      rintro A ⟨a, b, _, rfl⟩
      exact ⟨(a, b), rfl⟩
    exact (Cardinal.mk_le_mk_of_subset hsub).trans Cardinal.mk_range_le
  -- `DisjointPair Y` injects into `{A | IsLine A} × {A | IsLine A}`
  let g : DisjointPair Y → {A : Set Y | IsLine A} × {A : Set Y | IsLine A} := fun d =>
    (⟨Classical.choose d.2, (Classical.choose_spec (Classical.choose_spec d.2)).1⟩,
     ⟨Classical.choose (Classical.choose_spec d.2),
      (Classical.choose_spec (Classical.choose_spec d.2)).2.1⟩)
  have hg_inj : Function.Injective g := by
    intro d₁ d₂ heq
    apply Subtype.ext
    have h1 := (Classical.choose_spec (Classical.choose_spec d₁.2)).2.2.2
    have h2 := (Classical.choose_spec (Classical.choose_spec d₂.2)).2.2.2
    have hA : Classical.choose d₁.2 = Classical.choose d₂.2 :=
      congrArg (fun p => p.1.1) heq
    have hB : Classical.choose (Classical.choose_spec d₁.2) =
        Classical.choose (Classical.choose_spec d₂.2) :=
      congrArg (fun p => p.2.1) heq
    rw [h1, h2]
    exact congrArg₂ (fun x y => ({x, y} : Set (Set Y))) hA hB
  calc #(DisjointPair Y)
      ≤ #({A : Set Y | IsLine A} × {A : Set Y | IsLine A}) := Cardinal.mk_le_of_injective hg_inj
    _ = #{A : Set Y | IsLine A} * #{A : Set Y | IsLine A} := by simp [Cardinal.mk_prod]
    _ ≤ #(Y × Y) * #(Y × Y) := mul_le_mul' hlines_le hlines_le
    _ = (#Y * #Y) * (#Y * #Y) := by simp [Cardinal.mk_prod]
    _ ≤ (max #Y ℵ₀ * max #Y ℵ₀) * (max #Y ℵ₀ * max #Y ℵ₀) :=
        mul_le_mul' (mul_le_mul' (le_max_left _ _) (le_max_left _ _))
          (mul_le_mul' (le_max_left _ _) (le_max_left _ _))
    _ = max #Y ℵ₀ := by
        have hinf : ℵ₀ ≤ max #Y ℵ₀ := le_max_right _ _
        rw [Cardinal.mul_eq_self hinf, Cardinal.mul_eq_self hinf]

/-- Theorem 9.2.1 (1), upper bound: `#(FreeProj X) ≤ max #X ℵ₀`. -/
theorem mk_freeProj_le (X : Type u) [Liner X] :
    #(FreeProj X) ≤ max #X ℵ₀ := by
  have hstage : ∀ n : ℕ, #(FreeStage X n) ≤ max #X ℵ₀ := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ n ih =>
      calc #(FreeStage X (n + 1))
          = #(FreeStage X n) + #(DisjointPair (FreeStage X n)) := by
            change #(FreeStage X n ⊕ DisjointPair (FreeStage X n)) = _
            simp [Cardinal.mk_sum]
        _ ≤ max #X ℵ₀ + max #(FreeStage X n) ℵ₀ :=
            add_le_add ih (mk_disjointPair_le (FreeStage X n))
        _ ≤ max #X ℵ₀ + max #X ℵ₀ :=
            add_le_add le_rfl (max_le ih (le_max_right _ _))
        _ = max #X ℵ₀ := Cardinal.add_eq_self (le_max_right _ _)
  have hsurj : Function.Surjective (Quotient.mk (FreeProj.setoid X)) := Quotient.mk_surjective
  calc #(FreeProj X)
      ≤ #(Σ n : ℕ, FreeStage X n) := Cardinal.mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun n : ℕ => #(FreeStage X n)) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ℕ => max #X ℵ₀) := Cardinal.sum_le_sum _ _ hstage
    _ = ℵ₀ * max #X ℵ₀ := by simp [Cardinal.sum_const]
    _ ≤ max #X ℵ₀ * max #X ℵ₀ := mul_le_mul' (le_max_right _ _) le_rfl
    _ = max #X ℵ₀ := Cardinal.mul_eq_self (le_max_right _ _)

/-- Theorem 9.2.1 (2): If `X` contains no disjoint lines, then `FreeProj X` is canonically
isomorphic to `X` via `stageIncl 0`. -/
noncomputable def freeProjEquivSelfOfIsEmpty [h : IsEmpty (DisjointPair X)] :
    LinerEquiv X (FreeProj X) := by
  have hsurj_stage : ∀ n : ℕ, Function.Surjective (FreeProj.stageMap (X := X) (Nat.zero_le n)) := by
    intro n
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih =>
      have hempty_n : IsEmpty (DisjointPair (FreeStage X n)) := by
        rw [FreeClosure.isEmpty_disjointPair_iff]
        intro A B hA hB
        rcases hA.exists_two_ne with ⟨a₁, ha₁, a₂, ha₂, ha12⟩
        rcases hB.exists_two_ne with ⟨b₁, hb₁, b₂, hb₂, hb12⟩
        rcases ih a₁ with ⟨x₁, rfl⟩
        rcases ih a₂ with ⟨x₂, rfl⟩
        rcases ih b₁ with ⟨y₁, rfl⟩
        rcases ih b₂ with ⟨y₂, rfl⟩
        have hx12 : x₁ ≠ x₂ := fun heq => ha12 (congrArg _ heq)
        have hy12 : y₁ ≠ y₂ := fun heq => hb12 (congrArg _ heq)
        have hX := (FreeClosure.isEmpty_disjointPair_iff.mp h) (line x₁ x₂) (line y₁ y₂)
          ⟨x₁, x₂, hx12, rfl⟩ ⟨y₁, y₂, hy12, rfl⟩
        rcases hX with ⟨z, hz1, hz2⟩
        refine ⟨FreeProj.stageMap (Nat.zero_le n) z, ?_, ?_⟩
        · rw [← hA.line_eq ha₁ ha₂ ha12]
          exact (FreeProj.stageMap_L_iff (Nat.zero_le n) x₁ z x₂).mpr hz1
        · rw [← hB.line_eq hb₁ hb₂ hb12]
          exact (FreeProj.stageMap_L_iff (Nat.zero_le n) y₁ z y₂).mpr hz2
      intro z
      cases z with
      | inl y =>
        rcases ih y with ⟨x, rfl⟩
        exact ⟨x, FreeProj.stageMap_succ (Nat.zero_le n) x⟩
      | inr d => exact (hempty_n.false d).elim
  have hbij : Function.Bijective (FreeProj.stageIncl (X := X) 0) := by
    refine ⟨FreeProj.stageIncl_injective 0, fun p => ?_⟩
    rcases FreeProj.exists_stage p with ⟨n, y, rfl⟩
    rcases hsurj_stage n y with ⟨x, rfl⟩
    exact ⟨x, (FreeProj.stageIncl_stageMap (Nat.zero_le n) x).symm⟩
  exact
    { toEquiv := Equiv.ofBijective (FreeProj.stageIncl 0) hbij
      map_L_iff := fun {a b c} => FreeProj.stageIncl_L_iff 0 a b c }

/-- Helper: every two lines in `FreeProj X` intersect. -/
lemma freeProj_lines_inter_nonempty {L₁ L₂ : Set (FreeProj X)} (hL₁ : IsLine L₁)
    (hL₂ : IsLine L₂) : (L₁ ∩ L₂).Nonempty := by
  rcases hL₁.exists_two_ne with ⟨a, ha, b, hb, hab⟩
  rcases hL₂.exists_two_ne with ⟨c, hc, d, hd, hcd⟩
  rcases FreeProj.exists_stage_quad a b c d with ⟨n, a', b', c', d', rfl, rfl, rfl, rfl⟩
  have hab' : a' ≠ b' := fun h => hab (congrArg _ h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg _ h)
  have hA : IsLine (line a' b') := ⟨a', b', hab', rfl⟩
  have hB : IsLine (line c' d') := ⟨c', d', hcd', rfl⟩
  by_cases hinter : (line a' b' ∩ line c' d').Nonempty
  · rcases hinter with ⟨x, hx1, hx2⟩
    refine ⟨FreeProj.stageIncl n x, ?_, ?_⟩
    · rw [← hL₁.line_eq ha hb hab]
      exact (FreeProj.stageIncl_L_iff n a' x b').mpr hx1
    · rw [← hL₂.line_eq hc hd hcd]
      exact (FreeProj.stageIncl_L_iff n c' x d').mpr hx2
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    let p : FreeStage X (n + 1) := Sum.inr (FreeClosure.mkPair hA hB hinter)
    refine ⟨FreeProj.stageIncl (n + 1) p, ?_, ?_⟩
    · rw [← hL₁.line_eq ha hb hab,
        ← FreeProj.stageIncl_stageMap (Nat.le_succ n) a',
        ← FreeProj.stageIncl_stageMap (Nat.le_succ n) b']
      apply (FreeProj.stageIncl_L_iff (n + 1) _ _ _).mpr
      change p ∈ line (FreeProj.stageMap (Nat.le_succ n) a')
        (FreeProj.stageMap (Nat.le_succ n) b')
      rw [FreeProj.stageMap_succ le_rfl, FreeProj.stageMap_succ le_rfl,
        FreeProj.stageMap_refl, FreeProj.stageMap_refl]
      change (Sum.inr (FreeClosure.mkPair hA hB hinter) : FreeClosure (FreeStage X n)) ∈
        @line (FreeClosure (FreeStage X n)) FreeClosure.instLiner (Sum.inl a') (Sum.inl b')
      rw [FreeClosure.line_inl_inl hab']
      exact FreeClosure.inr_mem_extLine.mpr (Or.inl rfl)
    · rw [← hL₂.line_eq hc hd hcd,
        ← FreeProj.stageIncl_stageMap (Nat.le_succ n) c',
        ← FreeProj.stageIncl_stageMap (Nat.le_succ n) d']
      apply (FreeProj.stageIncl_L_iff (n + 1) _ _ _).mpr
      change p ∈ line (FreeProj.stageMap (Nat.le_succ n) c')
        (FreeProj.stageMap (Nat.le_succ n) d')
      rw [FreeProj.stageMap_succ le_rfl, FreeProj.stageMap_succ le_rfl,
        FreeProj.stageMap_refl, FreeProj.stageMap_refl]
      change (Sum.inr (FreeClosure.mkPair hA hB hinter) : FreeClosure (FreeStage X n)) ∈
        @line (FreeClosure (FreeStage X n)) FreeClosure.instLiner (Sum.inl c') (Sum.inl d')
      rw [FreeClosure.line_inl_inl hcd']
      exact FreeClosure.inr_mem_extLine.mpr (Or.inr rfl)

/-- Helper: any liner in which every two lines intersect is projective and has rank at most `3`. -/
lemma isProjective_and_rank_le_three_of_lines_inter {Y : Type u} [Liner Y]
    (hinter : ∀ L₁ L₂ : Set Y, IsLine L₁ → IsLine L₂ → (L₁ ∩ L₂).Nonempty) :
    IsProjective Y ∧ rank (Set.univ : Set Y) ≤ 3 := by
  refine ⟨?_, ?_⟩
  · intro o x y p hp v ⟨hv, hvp⟩
    by_cases hox : o = x
    · subst hox
      by_cases hoy : o = y
      · subst hoy
        rw [line_self] at hp hv
        exact (hvp (hv.trans hp.symm)).elim
      · have hL1 : IsLine (line v p) := ⟨v, p, hvp, rfl⟩
        -- `p ∈ line o y` and `v ∈ line o y`, so `o ∈ line v p`
        have ho_in : o ∈ line v p := by
          have : line v p = line o y :=
            (IsLine.eq_of_mem_two hL1 ⟨o, y, hoy, rfl⟩
              (pair_subset_line v p (Or.inl rfl)) (pair_subset_line v p (Or.inr rfl))
              hv hp hvp)
          rw [this]
          exact pair_subset_line o y (Or.inl rfl)
        exact ⟨o, ho_in, pair_subset_line o o (Or.inl rfl)⟩
    · exact hinter (line v p) (line o x) ⟨v, p, hvp, rfl⟩ ⟨o, x, hox, rfl⟩
  · by_cases hle2 : rank (Set.univ : Set Y) ≤ 2
    · exact hle2.trans (by norm_num)
    · push Not at hle2
      have h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set Y) := by
        have := cardinal_add_one_le_of_lt (by norm_num : (2 : Cardinal.{u}) < ℵ₀) hle2
        simpa [show (2 : Cardinal.{u}) + 1 = 3 by norm_num] using this
      rcases exists_line_and_point_not_mem_of_three_le_rank isFlat_univ h3 with
        ⟨L, hL, _, p, _, hpL⟩
      have huniv : (Set.univ : Set Y) = flatHull (insert p L) := by
        apply Set.Subset.antisymm _ (Set.subset_univ _)
        intro z _
        by_cases hzp : z = p
        · subst hzp; exact subset_flatHull _ (Or.inl rfl)
        · rcases hinter (line p z) L ⟨p, z, Ne.symm hzp, rfl⟩ hL with ⟨q, hqpz, hqL⟩
          have hpq : p ≠ q := fun h => hpL (h ▸ hqL)
          have hz_pq : z ∈ line p q := mem_line_right_of_mem hqpz hpq
          exact isFlat_flatHull (insert p L) p (subset_flatHull _ (Or.inl rfl))
            q (subset_flatHull _ (Or.inr hqL)) hz_pq
      rw [huniv]
      exact (isPlane_flatHull_insert hL hpL).2.le

/-- Theorem 9.2.1 (3): If `X` contains disjoint lines, then `FreeProj X` is an `ℵ₀`-long
projective plane. -/
theorem freeProj_isProjective_plane_aleph0_long (hX : Nonempty (DisjointPair X)) :
    IsProjective (FreeProj X) ∧ IsPlaneLiner (FreeProj X) ∧ IsLong (FreeProj X) ℵ₀ := by
  have ⟨hProj, hrk_le⟩ := isProjective_and_rank_le_three_of_lines_inter
    (fun L₁ L₂ hL₁ hL₂ => freeProj_lines_inter_nonempty (X := X) hL₁ hL₂)
  -- `rank Set.univ ≥ 3`
  have hrk_ge : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (FreeProj X)) := by
    rcases hX with ⟨d⟩
    rcases d.2 with ⟨A, B, hA, hB, hdisj, _⟩
    rcases hA.exists_two_ne with ⟨a, ha, a', ha', haa'⟩
    rcases hB.exists_two_ne with ⟨b, hb, _, _, _⟩
    have hL : IsLine (line (FreeProj.stageIncl 0 a) (FreeProj.stageIncl 0 a')) :=
      ⟨_, _, fun h => haa' (FreeProj.stageIncl_injective 0 h), rfl⟩
    have hb_not : FreeProj.stageIncl 0 b ∉ line (FreeProj.stageIncl 0 a)
      (FreeProj.stageIncl 0 a') := by
      intro hmem
      have h1 : b ∈ line a a' := (FreeProj.stageIncl_L_iff 0 a b a').mp hmem
      rw [hA.line_eq ha ha' haa'] at h1
      exact not_mem_of_inter_eq_empty hdisj h1 hb
    have hpl := isPlane_flatHull_insert hL hb_not
    rw [← hpl.2]
    exact rank_mono (Set.subset_univ _)
  have hPlane : IsPlaneLiner (FreeProj X) := le_antisymm hrk_le hrk_ge
  -- `FreeStage X n` has disjoint lines for every `n`
  have hstage_ne : ∀ n : ℕ, Nonempty (DisjointPair (FreeStage X n)) := by
    intro n
    induction n with
    | zero => exact hX
    | succ n ih => exact nonempty_disjointPair_freeClosure ih
  -- `IsLong (FreeProj X) ℵ₀`
  have hLong : IsLong (FreeProj X) ℵ₀ := by
    intro L hL
    by_contra hlt
    rw [not_le] at hlt
    have hfin : L.Finite := Cardinal.lt_aleph0_iff_set_finite.mp hlt
    rcases FreeProj.exists_stage_of_finite hfin with ⟨n, hn⟩
    let L₀ : Set (FreeStage X n) := FreeProj.stageIncl n ⁻¹' L
    have hL₀ : IsLine L₀ := by
      rcases hL.exists_two_ne with ⟨u, hu, v, hv, huv⟩
      rcases hn hu with ⟨u', rfl⟩
      rcases hn hv with ⟨v', rfl⟩
      have huv' : u' ≠ v' := fun h => huv (congrArg _ h)
      refine ⟨u', v', huv', ?_⟩
      ext w
      change FreeProj.stageIncl n w ∈ L ↔ Liner.L u' w v'
      rw [← hL.line_eq hu hv huv]
      exact FreeProj.stageIncl_L_iff n u' w v'
    let : Liner (FreeClosure (FreeStage X n)) := FreeClosure.instLiner
    have hL₂ : @IsLine (FreeClosure (FreeClosure (FreeStage X n))) FreeClosure.instLiner
        (Sum.inl '' (Sum.inl '' L₀)) := by
      rcases hL₀.exists_two_ne with ⟨u', hu', v', hv', huv'⟩
      have huv'' : (Sum.inl (Sum.inl u') : FreeClosure (FreeClosure (FreeStage X n))) ≠
          Sum.inl (Sum.inl v') := fun h => huv' (Sum.inl.inj (Sum.inl.inj h))
      refine ⟨Sum.inl (Sum.inl u'), Sum.inl (Sum.inl v'), huv'', ?_⟩
      ext z
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change @Liner.L (FreeStage X (n + 2)) (instLinerFreeStage X (n + 2))
          (Sum.inl (Sum.inl u')) (Sum.inl (Sum.inl w)) (Sum.inl (Sum.inl v'))
        apply (FreeProj.stageIncl_L_iff (n + 2) _ _ _).mp
        have hu_eq : FreeProj.stageIncl (n + 2) (Sum.inl (Sum.inl u') : FreeStage X (n + 2)) =
            FreeProj.stageIncl n u' := by
          rw [← FreeProj.stageMap_refl u', ← FreeProj.stageMap_succ le_rfl,
            ← FreeProj.stageMap_succ (Nat.le_succ n)]
          simp only [FreeProj.stageIncl_stageMap]
        have hv_eq : FreeProj.stageIncl (n + 2) (Sum.inl (Sum.inl v') : FreeStage X (n + 2)) =
            FreeProj.stageIncl n v' := by
          rw [← FreeProj.stageMap_refl v', ← FreeProj.stageMap_succ le_rfl,
            ← FreeProj.stageMap_succ (Nat.le_succ n)]
          simp only [FreeProj.stageIncl_stageMap]
        have hw_eq : FreeProj.stageIncl (n + 2) (Sum.inl (Sum.inl w) : FreeStage X (n + 2)) =
            FreeProj.stageIncl n w := by
          rw [← FreeProj.stageMap_refl w, ← FreeProj.stageMap_succ le_rfl,
            ← FreeProj.stageMap_succ (Nat.le_succ n)]
          simp only [FreeProj.stageIncl_stageMap]
        rw [hu_eq, hv_eq, hw_eq, FreeProj.stageIncl_L_iff n]
        rw [← hL₀.line_eq hu' hv' huv'] at hw
        exact hw
      · intro hz
        have hzin : FreeProj.stageIncl (n + 2) z ∈ L := by
          rw [← hL.line_eq hu' hv' (fun h => huv' (FreeProj.stageIncl_injective n h))]
          have hu_eq : FreeProj.stageIncl (n + 2) (Sum.inl (Sum.inl u') : FreeStage X (n + 2)) =
              FreeProj.stageIncl n u' := by
            rw [← FreeProj.stageMap_refl u', ← FreeProj.stageMap_succ le_rfl,
              ← FreeProj.stageMap_succ (Nat.le_succ n)]
            simp only [FreeProj.stageIncl_stageMap]
          have hv_eq : FreeProj.stageIncl (n + 2) (Sum.inl (Sum.inl v') : FreeStage X (n + 2)) =
              FreeProj.stageIncl n v' := by
            rw [← FreeProj.stageMap_refl v', ← FreeProj.stageMap_succ le_rfl,
              ← FreeProj.stageMap_succ (Nat.le_succ n)]
            simp only [FreeProj.stageIncl_stageMap]
          rw [← hu_eq, ← hv_eq]
          exact (FreeProj.stageIncl_L_iff (n + 2) _ _ _).mpr hz
        rcases hn hzin with ⟨w, hw⟩
        have hwL₀ : w ∈ L₀ := by
          change FreeProj.stageIncl n w ∈ L
          rwa [hw]
        have hz_eq : z = Sum.inl (Sum.inl w) := by
          apply FreeProj.stageIncl_injective (n + 2)
          rw [← hw]
          have hw_eq : FreeProj.stageIncl (n + 2) (Sum.inl (Sum.inl w) : FreeStage X (n + 2)) =
              FreeProj.stageIncl n w := by
            rw [← FreeProj.stageMap_refl w, ← FreeProj.stageMap_succ le_rfl,
              ← FreeProj.stageMap_succ (Nat.le_succ n)]
            simp only [FreeProj.stageIncl_stageMap]
          exact hw_eq.symm
        exact ⟨Sum.inl w, ⟨w, hwL₀, rfl⟩, hz_eq.symm⟩
    exact not_isLine_in_double_freeClosure (hstage_ne n) hL₀ hL₂
  exact ⟨hProj, hPlane, hLong⟩

/-- Theorem 9.2.1 (1), exact equality when `X` contains disjoint lines:
`#(FreeProj X) = max #X ℵ₀`. -/
theorem mk_freeProj_eq_max_of_disjoint (hX : Nonempty (DisjointPair X)) :
    #(FreeProj X) = max #X ℵ₀ := by
  apply le_antisymm (mk_freeProj_le X)
  apply max_le
  · exact Cardinal.mk_le_of_injective (FreeProj.stageIncl_injective 0)
  · have ⟨_, _, hLong⟩ := freeProj_isProjective_plane_aleph0_long hX
    rcases hX with ⟨d⟩
    rcases d.2 with ⟨A, _, hA, _, _, _⟩
    rcases hA.exists_two_ne with ⟨a, _, b, _, hab⟩
    have hL : IsLine (line (FreeProj.stageIncl 0 a) (FreeProj.stageIncl 0 b)) :=
      ⟨_, _, fun h => hab (FreeProj.stageIncl_injective 0 h), rfl⟩
    exact (hLong _ hL).trans (Cardinal.mk_set_le _)

/-- Theorem 9.2.1 (4): `rank (Set.univ : Set (FreeProj X)) = min (rank (Set.univ : Set X)) 3`. -/
theorem rank_freeProj :
    rank (Set.univ : Set (FreeProj X)) = min (rank (Set.univ : Set X)) 3 := by
  by_cases hX : Nonempty (DisjointPair X)
  · have ⟨_, hPlane, _⟩ := freeProj_isProjective_plane_aleph0_long hX
    have hrkX : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      rcases hX with ⟨d⟩
      rcases d.2 with ⟨A, B, hA, hB, hdisj, _⟩
      rcases hB.exists_two_ne with ⟨b, hb, _, _, _⟩
      have hbA : b ∉ A := fun h => not_mem_of_inter_eq_empty hdisj h hb
      rw [← (isPlane_flatHull_insert hA hbA).2]
      exact rank_mono (Set.subset_univ _)
    rw [hPlane, min_eq_right hrkX]
  · rw [not_nonempty_iff] at hX
    have : IsEmpty (DisjointPair X) := hX
    let e := freeProjEquivSelfOfIsEmpty (X := X)
    have hrk_eq : rank (Set.univ : Set (FreeProj X)) = rank (Set.univ : Set X) := by
      rw [← e.rank_image Set.univ, Set.image_univ_of_surjective e.surjective]
    have hrk_le : rank (Set.univ : Set X) ≤ 3 :=
      (isProjective_and_rank_le_three_of_lines_inter
        (FreeClosure.isEmpty_disjointPair_iff.mp hX)).2
    rw [hrk_eq, min_eq_left hrk_le]

/-- Theorem 9.2.1 (5): Every finite 3-wide subliner `S` of `FreeProj X` is contained in `X`
(i.e. `Set.range (stageIncl 0)`). -/
theorem subset_range_stageIncl_zero_of_finite_isThreeWide {S : Set (FreeProj X)}
    (hfin : S.Finite) (hS : IsThreeWide S) :
    S ⊆ Set.range (FreeProj.stageIncl (X := X) 0) := by
  classical
  have hex : ∃ n : ℕ, S ⊆ Set.range (FreeProj.stageIncl (X := X) n) :=
    FreeProj.exists_stage_of_finite hfin
  let n := Nat.find hex
  have hn : S ⊆ Set.range (FreeProj.stageIncl (X := X) n) := Nat.find_spec hex
  cases h : n with
  | zero => exact h ▸ hn
  | succ m =>
    exfalso
    have hsm : S ⊆ Set.range (FreeProj.stageIncl (X := X) (m + 1)) := h ▸ hn
    let : Liner (FreeClosure (FreeStage X m)) := FreeClosure.instLiner
    let S' : Set (FreeClosure (FreeStage X m)) := FreeProj.stageIncl (m + 1) ⁻¹' S
    have hEquiv : LinerEquiv S S' :=
      { toFun := fun x => ⟨Classical.choose (hsm x.2), by
          change FreeProj.stageIncl (m + 1) (Classical.choose (hsm x.2)) ∈ S
          rw [Classical.choose_spec (hsm x.2)]
          exact x.2⟩
        invFun := fun y => ⟨FreeProj.stageIncl (m + 1) y.1, y.2⟩
        left_inv := fun x => Subtype.ext (Classical.choose_spec (hsm x.2))
        right_inv := fun y => Subtype.ext (FreeProj.stageIncl_injective (m + 1)
          (Classical.choose_spec (hsm y.2)))
        map_L_iff := fun {a b c} => by
          change L (Classical.choose (hsm a.2)) (Classical.choose (hsm b.2))
            (Classical.choose (hsm c.2)) ↔ L a.1 b.1 c.1
          rw [← FreeProj.stageIncl_L_iff (m + 1),
            Classical.choose_spec (hsm a.2), Classical.choose_spec (hsm b.2),
            Classical.choose_spec (hsm c.2)] }
    have hS' : IsThreeWide S' := (LinerEquiv.isThreeWide_iff hEquiv).mp hS
    have hsub_inl : S' ⊆ Set.range (Sum.inl : FreeStage X m → FreeClosure (FreeStage X m)) :=
      subset_range_inl_of_isThreeWide hS'
    have hm : S ⊆ Set.range (FreeProj.stageIncl (X := X) m) := by
      intro x hx
      rcases hsm hx with ⟨y, rfl⟩
      rcases hsub_inl hx with ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      have := FreeProj.stageIncl_stageMap (Nat.le_succ m) z
      rw [FreeProj.stageMap_succ le_rfl, FreeProj.stageMap_refl] at this
      exact this.symm
    exact Nat.find_min hex (show m < n by omega) hm

end Theorem921

/-! ### Theorem 9.2.2–Theorem 9.2.7: Functoriality, Automorphisms, and Rigidity -/

section FunctorAndRigidity

variable {X Y : Type u} [Liner X] [Liner Y]

/-- Iterated `FreeClosure.mapEquiv` at stage `n`. -/
def FreeProj.stageMapEquiv (e : LinerEquiv X Y) :
    ∀ n : ℕ, LinerEquiv (FreeStage X n) (FreeStage Y n)
  | 0 => e
  | n + 1 => FreeClosure.mapEquiv (stageMapEquiv e n)

lemma FreeProj.stageMapEquiv_stageMap (e : LinerEquiv X Y) {m n : ℕ} (h : m ≤ n)
    (x : FreeStage X m) :
    FreeProj.stageMapEquiv e n (FreeProj.stageMap h x) =
      FreeProj.stageMap h (FreeProj.stageMapEquiv e m x) := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.le_zero.mp h
    subst hm; rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [FreeProj.stageMap_succ hmn, FreeProj.stageMap_succ hmn]
      exact congrArg Sum.inl (ih hmn)
    · have hm : m = n + 1 := by omega
      subst hm
      rw [FreeProj.stageMap_refl, FreeProj.stageMap_refl]

lemma FreeProj.stageMapEquiv_symm (e : LinerEquiv X Y) (n : ℕ) (y : FreeStage Y n) :
    FreeProj.stageMapEquiv e.symm n y = (FreeProj.stageMapEquiv e n).symm y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply (FreeProj.stageMapEquiv e (n + 1)).injective
    rw [(FreeProj.stageMapEquiv e (n + 1)).apply_symm_apply]
    cases y with
    | inl y' =>
      change Sum.inl (FreeProj.stageMapEquiv e n (FreeProj.stageMapEquiv e.symm n y')) = Sum.inl y'
      rw [ih, (FreeProj.stageMapEquiv e n).apply_symm_apply]
    | inr d =>
      apply congrArg Sum.inr
      apply Subtype.ext
      ext S
      simp only [FreeClosure.mapPair, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
        have hEq : (FreeProj.stageMapEquiv e n) ''
          ((FreeProj.stageMapEquiv e.symm n) '' T) = T := by
          ext w
          simp only [Set.mem_image]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            rwa [ih, (FreeProj.stageMapEquiv e n).apply_symm_apply]
          · intro hw
            exact ⟨FreeProj.stageMapEquiv e.symm n w, ⟨w, hw, rfl⟩, by
              rw [ih, (FreeProj.stageMapEquiv e n).apply_symm_apply]⟩
        rwa [hEq]
      · intro hS
        refine ⟨(FreeProj.stageMapEquiv e.symm n) '' S, ⟨S, hS, rfl⟩, ?_⟩
        ext w
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          rwa [ih, (FreeProj.stageMapEquiv e n).apply_symm_apply]
        · intro hw
          exact ⟨FreeProj.stageMapEquiv e.symm n w, ⟨w, hw, rfl⟩, by
            rw [ih, (FreeProj.stageMapEquiv e n).apply_symm_apply]⟩

/-- The canonical extension of `e : LinerEquiv X Y` to `LinerEquiv (FreeProj X) (FreeProj Y)`. -/
def FreeProj.mapEquiv (e : LinerEquiv X Y) : LinerEquiv (FreeProj X) (FreeProj Y) where
  toFun := Quotient.lift (fun p => FreeProj.stageIncl p.1 (FreeProj.stageMapEquiv e p.1 p.2))
    (fun p q ⟨k, hp, hq, heq⟩ => by
      apply Quotient.sound
      refine ⟨k, hp, hq, ?_⟩
      rw [← FreeProj.stageMapEquiv_stageMap e hp, ← FreeProj.stageMapEquiv_stageMap e hq, heq])
  invFun := Quotient.lift (fun p => FreeProj.stageIncl p.1 (FreeProj.stageMapEquiv e.symm p.1 p.2))
    (fun p q ⟨k, hp, hq, heq⟩ => by
      apply Quotient.sound
      refine ⟨k, hp, hq, ?_⟩
      rw [← FreeProj.stageMapEquiv_stageMap e.symm hp,
        ← FreeProj.stageMapEquiv_stageMap e.symm hq, heq])
  left_inv p := by
    refine Quotient.inductionOn p ?_
    rintro ⟨n, x⟩
    change FreeProj.stageIncl n (FreeProj.stageMapEquiv e.symm n (FreeProj.stageMapEquiv e n x)) =
      FreeProj.stageIncl n x
    rw [FreeProj.stageMapEquiv_symm]
    exact congrArg (FreeProj.stageIncl n) ((FreeProj.stageMapEquiv e n).left_inv x)
  right_inv p := by
    refine Quotient.inductionOn p ?_
    rintro ⟨n, y⟩
    change FreeProj.stageIncl n (FreeProj.stageMapEquiv e n (FreeProj.stageMapEquiv e.symm n y)) =
      FreeProj.stageIncl n y
    rw [FreeProj.stageMapEquiv_symm]
    exact congrArg (FreeProj.stageIncl n) ((FreeProj.stageMapEquiv e n).right_inv y)
  map_L_iff := fun {a b c} => by
    rcases FreeProj.exists_stage_triple a b c with ⟨n, a', b', c', rfl, rfl, rfl⟩
    change L (FreeProj.stageIncl n (FreeProj.stageMapEquiv e n a'))
      (FreeProj.stageIncl n (FreeProj.stageMapEquiv e n b'))
      (FreeProj.stageIncl n (FreeProj.stageMapEquiv e n c')) ↔
      L (FreeProj.stageIncl n a') (FreeProj.stageIncl n b') (FreeProj.stageIncl n c')
    rw [FreeProj.stageIncl_L_iff, FreeProj.stageIncl_L_iff, (FreeProj.stageMapEquiv e n).map_L_iff]

/-- Theorem 9.2.2: For any isomorphism `e : LinerEquiv X Y`, there exists a unique isomorphism
`E : LinerEquiv (FreeProj X) (FreeProj Y)` extending `e`. -/
theorem existsUnique_linerEquiv_freeProj (e : LinerEquiv X Y) :
    ∃! E : LinerEquiv (FreeProj X) (FreeProj Y),
      ∀ x : X, E (FreeProj.stageIncl 0 x) = FreeProj.stageIncl 0 (e x) := by
  refine ⟨FreeProj.mapEquiv e, fun _ => rfl, ?_⟩
  intro E hE
  have hstage : ∀ (n : ℕ) (x : FreeStage X n),
      E (FreeProj.stageIncl n x) = FreeProj.stageIncl n (FreeProj.stageMapEquiv e n x) := by
    intro n
    induction n with
    | zero => exact hE
    | succ n ih =>
      -- Apply Proposition 9.1.3a (uniqueness) to `FreeClosure (FreeStage X n) → FreeProj Y`
      let Φ : FreeStage X n → FreeProj Y :=
        fun x => FreeProj.stageIncl n (FreeProj.stageMapEquiv e n x)
      have hΦ_inj : Function.Injective Φ :=
        (FreeProj.stageIncl_injective n).comp (FreeProj.stageMapEquiv e n).injective
      have hΦ_L : ∀ a b c : FreeStage X n, L (Φ a) (Φ b) (Φ c) ↔ L a b c := fun a b c =>
        (FreeProj.stageIncl_L_iff n _ _ _).trans (FreeProj.stageMapEquiv e n).map_L_iff
      have hpre : IsPreclosed (Set.range Φ) := by
        intro A B hA hB
        -- Both `flatHull (Subtype.val '' A)` and `flatHull (Subtype.val '' B)` are lines in
        -- `FreeProj Y`, hence intersect!
        have hline : ∀ S : Set (Set.range Φ), IsLine S →
            IsLine (flatHull (Subtype.val '' S : Set (FreeProj Y))) := by
          intro S hS
          rcases hS.exists_two_ne with ⟨u, hu, v, hv, huv⟩
          have huv' : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
          refine ⟨u.1, v.1, huv', ?_⟩
          apply Set.Subset.antisymm
          · refine flatHull_minimal (isFlat_line u.1 v.1) ?_
            rintro _ ⟨w, hw, rfl⟩
            rw [← hS.line_eq hu hv huv] at hw
            exact hw
          · rw [← flatHull_pair]
            refine flatHull_mono ?_
            rintro _ (rfl | rfl)
            · exact ⟨u, hu, rfl⟩
            · exact ⟨v, hv, rfl⟩
        exact freeProj_lines_inter_nonempty (hline A hA) (hline B hB)
      let : Liner (FreeClosure (FreeStage X n)) := FreeClosure.instLiner
      let Ψ₁ : LinerHom (FreeClosure (FreeStage X n)) (FreeProj Y) :=
        ⟨fun z => E (FreeProj.stageIncl (n + 1) z), fun {a b c} h => by
          rw [E.map_L_iff]
          exact (FreeProj.stageIncl_L_iff (n + 1) a b c).mpr h⟩
      let Ψ₂ : LinerHom (FreeClosure (FreeStage X n)) (FreeProj Y) :=
        ⟨fun z => FreeProj.stageIncl (n + 1)
          (FreeProj.stageMapEquiv e (n + 1) z), fun {a b c} h => by
          rw [FreeProj.stageIncl_L_iff (n + 1)]
          exact ((FreeProj.stageMapEquiv e (n + 1)).map_L_iff).mpr h⟩
      have h1 : ∀ x : FreeStage X n, Ψ₁.toFun (Sum.inl x) = Φ x := by
        intro x
        change E (FreeProj.stageIncl (n + 1) (Sum.inl x)) = Φ x
        have hstep : FreeProj.stageIncl (n + 1) (Sum.inl x) = FreeProj.stageIncl n x := by
          have := FreeProj.stageIncl_stageMap (Nat.le_succ n) x
          rw [FreeProj.stageMap_succ le_rfl, FreeProj.stageMap_refl] at this
          exact this
        rw [hstep]
        exact ih x
      have h2 : ∀ x : FreeStage X n, Ψ₂.toFun (Sum.inl x) = Φ x := by
        intro x
        change FreeProj.stageIncl (n + 1) (Sum.inl (FreeProj.stageMapEquiv e n x)) = Φ x
        have := FreeProj.stageIncl_stageMap (Nat.le_succ n) (FreeProj.stageMapEquiv e n x)
        rw [FreeProj.stageMap_succ le_rfl, FreeProj.stageMap_refl] at this
        exact this
      have heq := linerHom_freeClosure_unique Φ hΦ_inj hΦ_L hpre h1 h2
      intro z
      exact congrFun (congrArg LinerHom.toFun heq) z
  have hfun : E.toEquiv = (FreeProj.mapEquiv e).toEquiv := by
    apply Equiv.ext
    intro p
    rcases FreeProj.exists_stage p with ⟨n, x, rfl⟩
    exact hstage n x
  cases E
  cases h' : FreeProj.mapEquiv e
  rw [h'] at hfun
  cases hfun
  rfl

/-- Theorem 9.2.4 (image equality): Any isomorphism `E : LinerEquiv (FreeProj X) (FreeProj Y)`
between free projectivizations of finite 3-wide liners preserves `Set.range (stageIncl 0)`. -/
theorem freeProj_equiv_image_range_zero [Finite X] [Finite Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y)
    (E : LinerEquiv (FreeProj X) (FreeProj Y)) :
    E '' Set.range (FreeProj.stageIncl (X := X) 0) =
      Set.range (FreeProj.stageIncl (X := Y) 0) := by
  have hX' : IsThreeWide (Set.range (FreeProj.stageIncl (X := X) 0)) :=
    (LinerEquiv.isThreeWide_iff (FreeProj.stageEquiv 0)).mp hX
  have hY' : IsThreeWide (Set.range (FreeProj.stageIncl (X := Y) 0)) :=
    (LinerEquiv.isThreeWide_iff (FreeProj.stageEquiv 0)).mp hY
  have hEX : LinerEquiv (Set.range (FreeProj.stageIncl (X := X) 0))
      (E '' Set.range (FreeProj.stageIncl (X := X) 0)) :=
    { toFun := fun x => ⟨E x.1, x.1, x.2, rfl⟩
      invFun := fun y => ⟨E.symm y.1, by
        rcases y.2 with ⟨x, hx, hy⟩
        rw [← hy]
        change E.invFun (E.toFun x) ∈ _
        rwa [E.left_inv]⟩
      left_inv := fun x => Subtype.ext (E.left_inv x.1)
      right_inv := fun y => Subtype.ext (E.right_inv y.1)
      map_L_iff := E.map_L_iff }
  have hEY : LinerEquiv (Set.range (FreeProj.stageIncl (X := Y) 0))
      (E.symm '' Set.range (FreeProj.stageIncl (X := Y) 0)) :=
    { toFun := fun y => ⟨E.symm y.1, y.1, y.2, rfl⟩
      invFun := fun x => ⟨E x.1, by
        rcases x.2 with ⟨y, hy, hx⟩
        rw [← hx]
        change E.toFun (E.invFun y) ∈ _
        rwa [E.right_inv]⟩
      left_inv := fun y => Subtype.ext (E.right_inv y.1)
      right_inv := fun x => Subtype.ext (E.left_inv x.1)
      map_L_iff := E.symm.map_L_iff }
  have hsub₁ : E '' Set.range (FreeProj.stageIncl (X := X) 0) ⊆
      Set.range (FreeProj.stageIncl (X := Y) 0) :=
    subset_range_stageIncl_zero_of_finite_isThreeWide
      ((Set.image_univ ▸ (Set.toFinite (Set.univ : Set X)).image _).image E)
      ((LinerEquiv.isThreeWide_iff hEX).mp hX')
  have hsub₂ : E.symm '' Set.range (FreeProj.stageIncl (X := Y) 0) ⊆
      Set.range (FreeProj.stageIncl (X := X) 0) :=
    subset_range_stageIncl_zero_of_finite_isThreeWide
      ((Set.image_univ ▸ (Set.toFinite (Set.univ : Set Y)).image _).image E.symm)
      ((LinerEquiv.isThreeWide_iff hEY).mp hY')
  apply Set.Subset.antisymm hsub₁
  rintro _ ⟨y, rfl⟩
  have hx := hsub₂ ⟨FreeProj.stageIncl 0 y, ⟨y, rfl⟩, rfl⟩
  exact ⟨E.symm (FreeProj.stageIncl 0 y), hx, E.right_inv (FreeProj.stageIncl 0 y)⟩

/-- Restrict an isomorphism `LinerEquiv (FreeProj X) (FreeProj Y)` between free projectivizations
of finite 3-wide liners to `LinerEquiv X Y` (Theorem 9.2.4). -/
noncomputable def FreeProj.restrictEquiv [Finite X] [Finite Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y)
    (E : LinerEquiv (FreeProj X) (FreeProj Y)) : LinerEquiv X Y :=
  have hImg := freeProj_equiv_image_range_zero hX hY E
  have hfwd : ∀ x : X, ∃ y : Y, E (FreeProj.stageIncl 0 x) = FreeProj.stageIncl 0 y := fun x => by
    have : E (FreeProj.stageIncl 0 x) ∈ Set.range (FreeProj.stageIncl (X := Y) 0) :=
      hImg ▸ ⟨FreeProj.stageIncl 0 x, ⟨x, rfl⟩, rfl⟩
    rcases this with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩
  have hbwd : ∀ y : Y, ∃ x : X, E.symm (FreeProj.stageIncl 0 y) = FreeProj.stageIncl 0 x :=
    fun y => by
      have : FreeProj.stageIncl 0 y ∈ E '' Set.range (FreeProj.stageIncl (X := X) 0) :=
        hImg.symm ▸ ⟨y, rfl⟩
      rcases this with ⟨_, ⟨x, rfl⟩, hx⟩
      exact ⟨x, by rw [← hx]; exact E.left_inv (FreeProj.stageIncl 0 x)⟩
  { toFun := fun x => Classical.choose (hfwd x)
    invFun := fun y => Classical.choose (hbwd y)
    left_inv := fun x => FreeProj.stageIncl_injective 0 (by
      rw [← Classical.choose_spec (hbwd (Classical.choose (hfwd x))),
        ← Classical.choose_spec (hfwd x)]
      exact E.left_inv (FreeProj.stageIncl 0 x))
    right_inv := fun y => FreeProj.stageIncl_injective 0 (by
      rw [← Classical.choose_spec (hfwd (Classical.choose (hbwd y))),
        ← Classical.choose_spec (hbwd y)]
      exact E.right_inv (FreeProj.stageIncl 0 y))
    map_L_iff := fun {a b c} => by
      calc L (Classical.choose (hfwd a)) (Classical.choose (hfwd b)) (Classical.choose (hfwd c))
          ↔ L (FreeProj.stageIncl (X := Y) 0 (Classical.choose (hfwd a)))
              (FreeProj.stageIncl (X := Y) 0 (Classical.choose (hfwd b)))
              (FreeProj.stageIncl (X := Y) 0 (Classical.choose (hfwd c))) :=
            (FreeProj.stageIncl_L_iff (X := Y) 0 _ _ _).symm
        _ ↔ L (E.toFun (FreeProj.stageIncl (X := X) 0 a))
              (E.toFun (FreeProj.stageIncl (X := X) 0 b))
              (E.toFun (FreeProj.stageIncl (X := X) 0 c)) :=
            iff_of_eq (congr (congr (congrArg L (Classical.choose_spec (hfwd a)).symm)
              (Classical.choose_spec (hfwd b)).symm) (Classical.choose_spec (hfwd c)).symm)
        _ ↔ L (FreeProj.stageIncl (X := X) 0 a)
              (FreeProj.stageIncl (X := X) 0 b)
              (FreeProj.stageIncl (X := X) 0 c) :=
            E.map_L_iff
        _ ↔ L a b c :=
            FreeProj.stageIncl_L_iff (X := X) 0 a b c }

lemma FreeProj.restrictEquiv_spec [Finite X] [Finite Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y)
    (E : LinerEquiv (FreeProj X) (FreeProj Y)) (x : X) :
    FreeProj.stageIncl 0 (FreeProj.restrictEquiv hX hY E x) = E (FreeProj.stageIncl 0 x) :=
  (Classical.choose_spec (show ∃ y : Y, E (FreeProj.stageIncl 0 x) = FreeProj.stageIncl 0 y from by
    have := freeProj_equiv_image_range_zero hX hY E
    have hmem : E (FreeProj.stageIncl 0 x) ∈ Set.range (FreeProj.stageIncl (X := Y) 0) :=
      this ▸ ⟨FreeProj.stageIncl 0 x, ⟨x, rfl⟩, rfl⟩
    rcases hmem with ⟨y, hy⟩
    exact ⟨y, hy.symm⟩)).symm

/-- Corollary 9.2.5: Two finite 3-wide liners are isomorphic if and only if their free
projectivizations are isomorphic. -/
theorem nonempty_linerEquiv_iff_freeProj [Finite X] [Finite Y]
    (hX : IsThreeWide X) (hY : IsThreeWide Y) :
    Nonempty (LinerEquiv X Y) ↔ Nonempty (LinerEquiv (FreeProj X) (FreeProj Y)) :=
  ⟨fun ⟨e⟩ => ⟨FreeProj.mapEquiv e⟩, fun ⟨E⟩ => ⟨FreeProj.restrictEquiv hX hY E⟩⟩

/-- Theorem 9.2.6: For every finite 3-wide liner `X`, `FreeProj.mapEquiv` induces a bijection
`LinerEquiv X X ≃ LinerEquiv (FreeProj X) (FreeProj X)` whose inverse is restriction. -/
noncomputable def autEquivFreeProj [Finite X] (hX : IsThreeWide X) :
    LinerEquiv X X ≃ LinerEquiv (FreeProj X) (FreeProj X) where
  toFun := FreeProj.mapEquiv
  invFun := FreeProj.restrictEquiv hX hX
  left_inv e := by
    have h : (FreeProj.restrictEquiv hX hX (FreeProj.mapEquiv e)).toEquiv = e.toEquiv := by
      apply Equiv.ext
      intro x
      apply FreeProj.stageIncl_injective 0
      exact FreeProj.restrictEquiv_spec hX hX (FreeProj.mapEquiv e) x
    cases e
    cases h' : FreeProj.restrictEquiv hX hX (FreeProj.mapEquiv _)
    rw [h'] at h
    cases h
    rfl
  right_inv E := by
    apply (existsUnique_linerEquiv_freeProj (FreeProj.restrictEquiv hX hX E)).unique
    · intro _; rfl
    · intro x; exact (FreeProj.restrictEquiv_spec hX hX E x).symm

/-- Theorem 9.2.7: For a finite 3-wide liner `X`, rigidity of `X`, `FreeClosure X`, and
`FreeProj X` are equivalent. -/
theorem isRigid_free_tfae [Finite X] (hX : IsThreeWide X) :
    List.TFAE [IsRigid X, @IsRigid (FreeClosure X) FreeClosure.instLiner,
    IsRigid (FreeProj X)] := by
  tfae_have 1 ↔ 2 := isRigid_iff_isRigid_freeClosure hX
  tfae_have 1 ↔ 3 := (autEquivFreeProj hX).subsingleton_congr
  tfae_finish

/-- Theorem 9.2.11 (abstract): If `X` is a finite 3-wide rigid liner containing disjoint lines,
then `FreeProj X` is a rigid countable `ℵ₀`-long projective plane. -/
theorem freeProj_rigid_countable_projective_plane [Finite X] (hX : IsThreeWide X)
    (hRigid : IsRigid X) (hDisj : Nonempty (DisjointPair X)) :
    IsRigid (FreeProj X) ∧ #(FreeProj X) = ℵ₀ ∧ IsProjective (FreeProj X) ∧
      IsPlaneLiner (FreeProj X) ∧ IsLong (FreeProj X) ℵ₀ := by
  have ⟨hProj, hPlane, hLong⟩ := freeProj_isProjective_plane_aleph0_long hDisj
  have hmk : #(FreeProj X) = ℵ₀ := by
    rw [mk_freeProj_eq_max_of_disjoint hDisj, max_eq_right (Cardinal.lt_aleph0_of_finite X).le]
  exact ⟨((isRigid_free_tfae hX).out 1 3).mp hRigid, hmk, hProj, hPlane, hLong⟩

end FunctorAndRigidity

/-! ### Corollary 9.2.13 -/

section Corollary9213

variable {X : Type u} [Liner X]

/-- Adjoining 4 isolated points to `X` (all new lines are doubletons). -/
private abbrev PlusFour (X : Type u) := X ⊕ ULift.{u} (Fin 4)

private def plusFourFamily (X : Type u) [Liner X] : Set (Set (PlusFour X)) :=
  {S | (∃ A : Set X, IsLine A ∧ S = Sum.inl '' A) ∨
    (∃ u v : PlusFour X, u ≠ v ∧ (u.isRight ∨ v.isRight) ∧ S = {u, v})}

private lemma plusFour_ax1 (u v : PlusFour X) (huv : u ≠ v) :
    ∃! S, S ∈ plusFourFamily X ∧ u ∈ S ∧ v ∈ S := by
  cases u with
  | inl a =>
    cases v with
    | inl b =>
      have hab : a ≠ b := fun h => huv (congrArg Sum.inl h)
      refine ⟨Sum.inl '' line a b,
        ⟨Or.inl ⟨line a b, ⟨a, b, hab, rfl⟩, rfl⟩,
          ⟨a, pair_subset_line a b (Or.inl rfl), rfl⟩,
          ⟨b, pair_subset_line a b (Or.inr rfl), rfl⟩⟩, ?_⟩
      rintro S ⟨hS, huS, hvS⟩
      rcases hS with ⟨A, hA, rfl⟩ | ⟨x, y, _, hright, rfl⟩
      · rcases huS with ⟨a', ha', h1⟩
        rcases hvS with ⟨b', hb', h2⟩
        rw [Sum.inl.inj h1] at ha'
        rw [Sum.inl.inj h2] at hb'
        rw [hA.line_eq ha' hb' hab]
      · exfalso
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huS hvS
        rcases huS with hu | hu <;> rcases hvS with hv | hv
        · exact huv (hu.trans hv.symm)
        · simp [← hu, ← hv] at hright
        · simp [← hu, ← hv] at hright
        · exact huv (hu.trans hv.symm)
    | inr j =>
      refine ⟨{Sum.inl a, Sum.inr j},
        ⟨Or.inr ⟨_, _, huv, Or.inr rfl, rfl⟩, Or.inl rfl, Or.inr rfl⟩, ?_⟩
      rintro S ⟨hS, huS, hvS⟩
      rcases hS with ⟨A, _, rfl⟩ | ⟨x, y, _, _, rfl⟩
      · rcases hvS with ⟨_, _, h⟩; exact (Sum.inl_ne_inr h).elim
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at huS hvS
        rcases huS with hu | hu <;> rcases hvS with hv | hv
        · exact (huv (hu.trans hv.symm)).elim
        · rw [← hu, ← hv]
        · rw [← hu, ← hv]; exact Set.pair_comm _ _
        · exact (huv (hu.trans hv.symm)).elim
  | inr i =>
    refine ⟨{Sum.inr i, v}, ⟨Or.inr ⟨_, _, huv, Or.inl rfl, rfl⟩, Or.inl rfl, Or.inr rfl⟩, ?_⟩
    rintro S ⟨hS, huS, hvS⟩
    rcases hS with ⟨A, _, rfl⟩ | ⟨x, y, _, _, rfl⟩
    · rcases huS with ⟨_, _, h⟩; exact (Sum.inl_ne_inr h).elim
    · rcases huS with rfl | rfl <;> rcases hvS with rfl | rfl
      · exact (huv rfl).elim
      · rfl
      · exact Set.pair_comm _ _
      · exact (huv rfl).elim

private lemma plusFour_ax2 (S : Set (PlusFour X)) (hS : S ∈ plusFourFamily X) :
    ∃ u v : PlusFour X, u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  rcases hS with ⟨A, hA, rfl⟩ | ⟨u, v, huv, _, rfl⟩
  · rcases hA.exists_two_ne with ⟨a, ha, b, hb, hab⟩
    exact ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  · exact ⟨u, v, huv, Or.inl rfl, Or.inr rfl⟩

/-- Corollary 9.2.13: Every liner `X` is a subliner of an `ℵ₀`-long projective plane `Y` such
that every finite 3-wide subliner `S ⊆ Y` is contained in `X`. -/
theorem exists_aleph0_long_projective_plane_embedding (X : Type u) [Liner X] :
    ∃ (Y : Type u) (_ : Liner Y) (S₀ : Set Y),
      Nonempty (LinerEquiv X S₀) ∧ IsProjective Y ∧ IsPlaneLiner Y ∧ IsLong Y ℵ₀ ∧
      ∀ S : Set Y, S.Finite → IsThreeWide S → S ⊆ S₀ := by
  by_cases hX : Nonempty (DisjointPair X)
  · have ⟨hProj, hPlane, hLong⟩ := freeProj_isProjective_plane_aleph0_long hX
    exact ⟨FreeProj X, FreeProj.instLiner, Set.range (FreeProj.stageIncl (X := X) 0),
      ⟨FreeProj.stageEquiv 0⟩, hProj, hPlane, hLong,
      fun S hfin hS => subset_range_stageIncl_zero_of_finite_isThreeWide hfin hS⟩
  · let : Liner (PlusFour X) := ofLineFamily (plusFourFamily X) plusFour_ax1 plusFour_ax2
    have hL_iff : ∀ S : Set (PlusFour X), IsLine S ↔ S ∈ plusFourFamily X :=
      ofLineFamily_isLine_iff (plusFourFamily X) plusFour_ax1 plusFour_ax2
    -- `PlusFour X` has two disjoint lines `{inr 0, inr 1}` and `{inr 2, inr 3}`
    have hZ_disj : Nonempty (DisjointPair (PlusFour X)) := by
      have h01 : (Sum.inr ⟨(0 : Fin 4)⟩ : PlusFour X) ≠ Sum.inr ⟨(1 : Fin 4)⟩ := by simp
      have h23 : (Sum.inr ⟨(2 : Fin 4)⟩ : PlusFour X) ≠ Sum.inr ⟨(3 : Fin 4)⟩ := by simp
      have hA : IsLine ({Sum.inr ⟨(0 : Fin 4)⟩, Sum.inr ⟨(1 : Fin 4)⟩} : Set (PlusFour X)) :=
        (hL_iff _).mpr (Or.inr ⟨_, _, h01, Or.inl rfl, rfl⟩)
      have hB : IsLine ({Sum.inr ⟨(2 : Fin 4)⟩, Sum.inr ⟨(3 : Fin 4)⟩} : Set (PlusFour X)) :=
        (hL_iff _).mpr (Or.inr ⟨_, _, h23, Or.inl rfl, rfl⟩)
      have hdisj : ({Sum.inr ⟨(0 : Fin 4)⟩, Sum.inr ⟨(1 : Fin 4)⟩} : Set (PlusFour X)) ∩
          {Sum.inr ⟨(2 : Fin 4)⟩, Sum.inr ⟨(3 : Fin 4)⟩} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro (rfl | rfl) (h | h) <;> cases h
      exact ⟨FreeClosure.mkPair hA hB hdisj⟩
    have ⟨hProj, hPlane, hLong⟩ := freeProj_isProjective_plane_aleph0_long hZ_disj
    -- Embedding `X → PlusFour X`
    have hinl_L : ∀ a b c : X, L (Sum.inl a : PlusFour X) (Sum.inl b) (Sum.inl c) ↔ L a b c := by
      intro a b c
      by_cases hac : a = c
      · subst hac
        constructor
        · intro h; rw [Sum.inl.inj (Liner.identity h)]; exact refl_left b b
        · intro h; rw [Liner.identity h]; exact refl_left _ _
      · change Sum.inl b ∈ line (Sum.inl a : PlusFour X) (Sum.inl c) ↔ b ∈ line a c
        have hLine : IsLine (Sum.inl '' line a c : Set (PlusFour X)) :=
          (hL_iff _).mpr (Or.inl ⟨line a c, ⟨a, c, hac, rfl⟩, rfl⟩)
        rw [hLine.line_eq ⟨a, pair_subset_line a c (Or.inl rfl), rfl⟩
          ⟨c, pair_subset_line a c (Or.inr rfl), rfl⟩ (fun h => hac (Sum.inl.inj h))]
        simp [Sum.inl_injective.mem_set_image]
    let f : X → FreeProj (PlusFour X) := fun x => FreeProj.stageIncl 0 (Sum.inl x)
    have hf_inj : Function.Injective f :=
      (FreeProj.stageIncl_injective 0).comp Sum.inl_injective
    let eX : LinerEquiv X (Set.range f) :=
      { toFun := fun x => ⟨f x, x, rfl⟩
        invFun := fun y => Classical.choose y.2
        left_inv := fun x => hf_inj (Classical.choose_spec (⟨x, rfl⟩ : ∃ a, f a = f x))
        right_inv := fun y => Subtype.ext (Classical.choose_spec y.2)
        map_L_iff := fun {a b c} =>
          (FreeProj.stageIncl_L_iff 0 _ _ _).trans (hinl_L a b c) }
    refine ⟨FreeProj (PlusFour X), FreeProj.instLiner, Set.range f,
      ⟨eX⟩, hProj, hPlane, hLong, ?_⟩
    intro S hfin hS
    have hSZ : S ⊆ Set.range (FreeProj.stageIncl (X := PlusFour X) 0) :=
      subset_range_stageIncl_zero_of_finite_isThreeWide hfin hS
    intro y hy
    rcases hSZ hy with ⟨z, rfl⟩
    cases z with
    | inl x => exact ⟨x, rfl⟩
    | inr i =>
      exfalso
      rcases hS ⟨FreeProj.stageIncl 0 (Sum.inr i), hy⟩ with
        ⟨A, _, _, hA, _, _, _, _, _, hmem, _, _, hmA, _, _⟩
      rcases hA.exists_two_ne with ⟨u, hu, v, hv, huv⟩
      rcases hSZ u.2 with ⟨u', hu'⟩
      rcases hSZ v.2 with ⟨v', hv'⟩
      have huv' : u' ≠ v' := fun h => huv (Subtype.ext (hu'.symm.trans (h ▸ hv')))
      -- Every line in `PlusFour X` through `Sum.inr i` is a doubleton
      have hsub_line : Subtype.val '' A ⊆ FreeProj.stageIncl 0 '' line u' v' := by
        rintro _ ⟨w, hw, rfl⟩
        rcases hSZ w.2 with ⟨w', hw'⟩
        refine ⟨w', ?_, hw'⟩
        rw [← hA.line_eq hu hv huv] at hw
        change L u.1 w.1 v.1 at hw
        rw [← hu', ← hv', ← hw', FreeProj.stageIncl_L_iff 0] at hw
        exact hw
      have hi_mem : (Sum.inr i : FreeStage (PlusFour X) 0) ∈ line u' v' := by
        have := hsub_line ⟨⟨FreeProj.stageIncl 0 (Sum.inr i), hy⟩, hmem, rfl⟩
        rcases this with ⟨w', hw', heq⟩
        exact FreeProj.stageIncl_injective 0 heq ▸ hw'
      have hLuv : (line u' v' : Set (PlusFour X)) ∈ plusFourFamily X :=
        (hL_iff _).mp ⟨u', v', huv', rfl⟩
      rcases hLuv with ⟨B, _, hBeq⟩ | ⟨p, q, _, _, hpq⟩
      · rcases hBeq ▸ hi_mem with ⟨_, _, h⟩
        cases h
      · have hle2 : #(line u' v') ≤ 2 := hpq ▸ mk_pair_le_two p q
        have h3le : (3 : Cardinal.{u}) ≤ #(line u' v') := by
          calc (3 : Cardinal.{u}) ≤ #A := hmA
            _ = #(Subtype.val '' A : Set (FreeProj (PlusFour X))) :=
                (Cardinal.mk_image_eq Subtype.val_injective).symm
            _ ≤ #(FreeProj.stageIncl 0 '' line u' v') := Cardinal.mk_le_mk_of_subset hsub_line
            _ = #(line u' v') := Cardinal.mk_image_eq (FreeProj.stageIncl_injective 0)
        exact not_lt_of_ge (h3le.trans hle2) (by norm_num)

end Corollary9213

end Liner
