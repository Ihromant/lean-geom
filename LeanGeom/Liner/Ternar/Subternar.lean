import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Morphisms
import LeanGeom.Liner.Ternar.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Subternars and Minimal Ternars (Chapter 28, §28.1–28.2)

Formalizes:
- Auxiliary operations `T₂, T₃, T₄', T₄''` (Remark 27.2.3, §28.1)
- Definition 28.1.1 (`Ternar.IsSubternar`)
- Proposition 28.1.2 (`Ternar.isSubternar_iff`)
- Theorem 28.1.3 (`Ternar.isSubternar_iff_of_finite`)
- Corollary 28.1.4 (`Ternar.isSubternar_pair_zero_one_iff`)
- Corollary 28.2.1 (`Ternar.isSubternar_sInter`)
- Definition 28.2.2 (`Ternar.IsMinimal`)
- Theorem 28.2.3 (`Ternar.minSubternar`, `Ternar.minSubternar_eq_iUnion_subternarIter`,
  `Ternar.minSubternar_eq_iUnion_finiteIter`)
- Theorem 28.2.4 (`Ternar.IsMinimal.aut_eq_id`)
- Remark 28.2.5 (`Ternar.IsMinimal.subsingleton_equiv`)
-/

namespace Liner

universe u

section AuxiliaryOps

variable {R : Type u} (M : Ternar R)

/-- Auxiliary operation `T₂(x, a, y)` of a ternar: the unique `b` such that `T(x, a, b) = y`
(Remark 27.2.3, §28.1). -/
noncomputable def Ternar.T2 (x a y : R) : R :=
  Classical.choose (M.t2 a x y).exists

lemma Ternar.T_T2 (x a y : R) : M.T x a (M.T2 x a y) = y :=
  Classical.choose_spec (M.t2 a x y).exists

lemma Ternar.T2_unique {x a y b : R} (h : M.T x a b = y) : b = M.T2 x a y :=
  (M.t2 a x y).unique h (M.T_T2 x a y)

/-- Auxiliary operation `T₃(a, b, c, d)` for `a ≠ c`: the unique `x` such that
`T(x, a, b) = T(x, c, d)` (Remark 27.2.3, §28.1). -/
noncomputable def Ternar.T3 (a b c d : R) (hac : a ≠ c) : R :=
  Classical.choose (M.t3 a b c d hac).exists

lemma Ternar.T_T3 (a b c d : R) (hac : a ≠ c) :
    M.T (M.T3 a b c d hac) a b = M.T (M.T3 a b c d hac) c d :=
  Classical.choose_spec (M.t3 a b c d hac).exists

lemma Ternar.T3_unique {a b c d x : R} (hac : a ≠ c) (h : M.T x a b = M.T x c d) :
    x = M.T3 a b c d hac :=
  (M.t3 a b c d hac).unique h (M.T_T3 a b c d hac)

/-- Auxiliary operation `T₄'(x, y, x', y')` for `x ≠ x'`: the unique `a` such that
`T(x, a, b) = y` and `T(x', a, b) = y'` for some `b` (Remark 27.2.3, §28.1). -/
noncomputable def Ternar.T4' (x y x' y' : R) (hxx' : x ≠ x') : R :=
  (Classical.choose (M.t4 x y x' y' hxx').exists).1

/-- Auxiliary operation `T₄''(x, y, x', y')` for `x ≠ x'`: the unique `b` such that
`T(x, a, b) = y` and `T(x', a, b) = y'` for some `a` (Remark 27.2.3, §28.1). -/
noncomputable def Ternar.T4'' (x y x' y' : R) (hxx' : x ≠ x') : R :=
  (Classical.choose (M.t4 x y x' y' hxx').exists).2

lemma Ternar.T_T4_left (x y x' y' : R) (hxx' : x ≠ x') :
    M.T x (M.T4' x y x' y' hxx') (M.T4'' x y x' y' hxx') = y :=
  (Classical.choose_spec (M.t4 x y x' y' hxx').exists).1

lemma Ternar.T_T4_right (x y x' y' : R) (hxx' : x ≠ x') :
    M.T x' (M.T4' x y x' y' hxx') (M.T4'' x y x' y' hxx') = y' :=
  (Classical.choose_spec (M.t4 x y x' y' hxx').exists).2

lemma Ternar.T4_unique {x y x' y' a b : R} (hxx' : x ≠ x')
    (h₁ : M.T x a b = y) (h₂ : M.T x' a b = y') :
    a = M.T4' x y x' y' hxx' ∧ b = M.T4'' x y x' y' hxx' := by
  have h := (M.t4 x y x' y' hxx').unique (y₁ := (a, b)) ⟨h₁, h₂⟩
    (Classical.choose_spec (M.t4 x y x' y' hxx').exists)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end AuxiliaryOps

section Subternar

variable {R : Type u} (M : Ternar R)

/-- A subset `S` of a ternar `(R, T)` is a *subternar* if `(S, T|_{S^3})` is a ternar
(Definition 28.1.1). -/
def Ternar.IsSubternar (S : Set R) : Prop :=
  ∃ M' : Ternar S, ∀ x a b : S, (M'.T x a b).1 = M.T x.1 a.1 b.1

/-- Extract the ternar structure on a subternar `S`. -/
noncomputable def Ternar.IsSubternar.toTernar {M : Ternar R} {S : Set R}
    (hS : M.IsSubternar S) : Ternar S :=
  Classical.choose hS

lemma Ternar.IsSubternar.toTernar_T {M : Ternar R} {S : Set R}
    (hS : M.IsSubternar S) (x a b : S) :
    (hS.toTernar.T x a b).1 = M.T x.1 a.1 b.1 :=
  Classical.choose_spec hS x a b

/-- Proposition 28.1.2: A subset `S` of a ternar `(R, T)` is a subternar iff `{0, 1} ⊆ S`
and `S` is closed under `T`, `T₂`, `T₃`, `T₄'`, and `T₄''`. -/
theorem Ternar.isSubternar_iff (S : Set R) :
    M.IsSubternar S ↔
      M.zero ∈ S ∧ M.one ∈ S ∧
      (∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, M.T x a b ∈ S) ∧
      (∀ x ∈ S, ∀ a ∈ S, ∀ y ∈ S, M.T2 x a y ∈ S) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ hac : a ≠ c, M.T3 a b c d hac ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, ∀ hxx' : x ≠ x',
        M.T4' x y x' y' hxx' ∈ S ∧ M.T4'' x y x' y' hxx' ∈ S) := by
  constructor
  · rintro ⟨M', hT⟩
    have h0' : M'.zero.1 = M.zero := by
      by_contra hne
      have hz : M.T M'.zero.1 M'.zero.1 M'.zero.1 = M.T M'.zero.1 M.zero M'.zero.1 := by
        rw [← hT, M'.t1_zero_right, M.t1_zero_right]
      have ho : M.T M'.one.1 M'.zero.1 M'.zero.1 = M.T M'.one.1 M.zero M'.zero.1 := by
        rw [← hT, M'.t1_zero_right, M.t1_zero_right]
      have heq := (M.t3 M'.zero.1 M'.zero.1 M.zero M'.zero.1 hne).unique hz ho
      exact M'.zero_ne_one (Subtype.ext heq)
    have h1' : M'.one.1 = M.one := by
      by_contra hne
      have hz : M.T M'.zero.1 M'.one.1 M.zero = M.T M'.zero.1 M.one M.zero := by
        rw [← h0', ← hT, M'.t1_one_right, h0', M.t1_one_right]
      have ho : M.T M'.one.1 M'.one.1 M.zero = M.T M'.one.1 M.one M.zero := by
        rw [← h0', ← hT, M'.t1_one_right, h0', M.t1_one_right]
      have heq := (M.t3 M'.one.1 M.zero M.one M.zero hne).unique hz ho
      exact M'.zero_ne_one (Subtype.ext heq)
    refine ⟨h0' ▸ M'.zero.2, h1' ▸ M'.one.2, ?_, ?_, ?_, ?_⟩
    · intro x hx a ha b hb
      rw [← hT ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩]
      exact (M'.T ⟨x, hx⟩ ⟨a, ha⟩ ⟨b, hb⟩).2
    · intro x hx a ha y hy
      obtain ⟨b, hb, _⟩ := M'.t2 ⟨a, ha⟩ ⟨x, hx⟩ ⟨y, hy⟩
      have hb' : M.T x a b.1 = y := by
        rw [← hT ⟨x, hx⟩ ⟨a, ha⟩ b, hb]
      rw [← M.T2_unique hb']
      exact b.2
    · intro a ha b hb c hc d hd hac
      have hac' : (⟨a, ha⟩ : S) ≠ ⟨c, hc⟩ := fun h => hac (congrArg Subtype.val h)
      obtain ⟨x, hx, _⟩ := M'.t3 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ hac'
      have hx' : M.T x.1 a b = M.T x.1 c d := by
        rw [← hT x ⟨a, ha⟩ ⟨b, hb⟩, ← hT x ⟨c, hc⟩ ⟨d, hd⟩, hx]
      rw [← M.T3_unique hac hx']
      exact x.2
    · intro x hx y hy x' hx' y' hy' hxx'
      have hxx'' : (⟨x, hx⟩ : S) ≠ ⟨x', hx'⟩ := fun h => hxx' (congrArg Subtype.val h)
      obtain ⟨ab, ⟨h₁, h₂⟩, _⟩ := M'.t4 ⟨x, hx⟩ ⟨y, hy⟩ ⟨x', hx'⟩ ⟨y', hy'⟩ hxx''
      have h₁' : M.T x ab.1.1 ab.2.1 = y := by
        rw [← hT ⟨x, hx⟩ ab.1 ab.2, h₁]
      have h₂' : M.T x' ab.1.1 ab.2.1 = y' := by
        rw [← hT ⟨x', hx'⟩ ab.1 ab.2, h₂]
      obtain ⟨ha, hb⟩ := M.T4_unique hxx' h₁' h₂'
      exact ⟨ha ▸ ab.1.2, hb ▸ ab.2.2⟩
  · rintro ⟨h0, h1, hT, hT2, hT3, hT4⟩
    refine ⟨{
      T := fun x a b => ⟨M.T x.1 a.1 b.1, hT x.1 x.2 a.1 a.2 b.1 b.2⟩
      zero := ⟨M.zero, h0⟩
      one := ⟨M.one, h1⟩
      zero_ne_one := fun h => M.zero_ne_one (congrArg Subtype.val h)
      t1_zero_right := fun x b => Subtype.ext (M.t1_zero_right x.1 b.1)
      t1_zero_left := fun x b => Subtype.ext (M.t1_zero_left x.1 b.1)
      t1_one_right := fun x => Subtype.ext (M.t1_one_right x.1)
      t1_one_left := fun x => Subtype.ext (M.t1_one_left x.1)
      t2 := fun a x y => by
        refine ⟨⟨M.T2 x.1 a.1 y.1, hT2 x.1 x.2 a.1 a.2 y.1 y.2⟩,
          Subtype.ext (M.T_T2 x.1 a.1 y.1), ?_⟩
        intro b hb
        exact Subtype.ext (M.T2_unique (congrArg Subtype.val hb))
      t3 := fun a b c d hac => by
        have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
        refine ⟨⟨M.T3 a.1 b.1 c.1 d.1 hac', hT3 a.1 a.2 b.1 b.2 c.1 c.2 d.1 d.2 hac'⟩,
          Subtype.ext (M.T_T3 a.1 b.1 c.1 d.1 hac'), ?_⟩
        intro x hx
        exact Subtype.ext (M.T3_unique hac' (congrArg Subtype.val hx))
      t4 := fun x₁ y₁ x₂ y₂ hx => by
        have hx' : x₁.1 ≠ x₂.1 := fun h => hx (Subtype.ext h)
        have hmem := hT4 x₁.1 x₁.2 y₁.1 y₁.2 x₂.1 x₂.2 y₂.1 y₂.2 hx'
        refine ⟨(⟨M.T4' x₁.1 y₁.1 x₂.1 y₂.1 hx', hmem.1⟩,
          ⟨M.T4'' x₁.1 y₁.1 x₂.1 y₂.1 hx', hmem.2⟩),
          ⟨Subtype.ext (M.T_T4_left x₁.1 y₁.1 x₂.1 y₂.1 hx'),
           Subtype.ext (M.T_T4_right x₁.1 y₁.1 x₂.1 y₂.1 hx')⟩, ?_⟩
        rintro ⟨a, b⟩ ⟨h₁, h₂⟩
        obtain ⟨ha, hb⟩ := M.T4_unique hx' (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
        exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    }, fun _ _ _ => rfl⟩

lemma Ternar.IsSubternar.zero_mem {M : Ternar R} {S : Set R} (hS : M.IsSubternar S) :
    M.zero ∈ S :=
  ((M.isSubternar_iff S).mp hS).1

lemma Ternar.IsSubternar.one_mem {M : Ternar R} {S : Set R} (hS : M.IsSubternar S) :
    M.one ∈ S :=
  ((M.isSubternar_iff S).mp hS).2.1

lemma Ternar.IsSubternar.T_mem {M : Ternar R} {S : Set R} (hS : M.IsSubternar S)
    {x a b : R} (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) : M.T x a b ∈ S :=
  ((M.isSubternar_iff S).mp hS).2.2.1 x hx a ha b hb

lemma Ternar.IsSubternar.toTernar_zero {M : Ternar R} {S : Set R} (hS : M.IsSubternar S) :
    hS.toTernar.zero.1 = M.zero := by
  by_contra hne
  have hz : M.T hS.toTernar.zero.1 hS.toTernar.zero.1 hS.toTernar.zero.1 =
      M.T hS.toTernar.zero.1 M.zero hS.toTernar.zero.1 := by
    rw [← hS.toTernar_T, hS.toTernar.t1_zero_right, M.t1_zero_right]
  have ho : M.T hS.toTernar.one.1 hS.toTernar.zero.1 hS.toTernar.zero.1 =
      M.T hS.toTernar.one.1 M.zero hS.toTernar.zero.1 := by
    rw [← hS.toTernar_T, hS.toTernar.t1_zero_right, M.t1_zero_right]
  have heq := (M.t3 hS.toTernar.zero.1 hS.toTernar.zero.1 M.zero hS.toTernar.zero.1 hne).unique
    hz ho
  exact hS.toTernar.zero_ne_one (Subtype.ext heq)

lemma Ternar.IsSubternar.toTernar_one {M : Ternar R} {S : Set R} (hS : M.IsSubternar S) :
    hS.toTernar.one.1 = M.one := by
  by_contra hne
  have h0 := hS.toTernar_zero
  have hz : M.T hS.toTernar.zero.1 hS.toTernar.one.1 M.zero =
      M.T hS.toTernar.zero.1 M.one M.zero := by
    rw [← h0, ← hS.toTernar_T, hS.toTernar.t1_one_right, h0, M.t1_one_right]
  have ho : M.T hS.toTernar.one.1 hS.toTernar.one.1 M.zero =
      M.T hS.toTernar.one.1 M.one M.zero := by
    rw [← h0, ← hS.toTernar_T, hS.toTernar.t1_one_right, h0, M.t1_one_right]
  have heq := (M.t3 hS.toTernar.one.1 M.zero M.one M.zero hne).unique hz ho
  exact hS.toTernar.zero_ne_one (Subtype.ext heq)

/-- Theorem 28.1.3: A finite subset `S` of a ternar `(R, T)` is a subternar iff
`S ⊈ {0}` and `T[S³] ⊆ S`. -/
theorem Ternar.isSubternar_iff_of_finite {S : Set R} (hfin : S.Finite) :
    M.IsSubternar S ↔
      ¬ S ⊆ {M.zero} ∧ ∀ x ∈ S, ∀ a ∈ S, ∀ b ∈ S, M.T x a b ∈ S := by
  constructor
  · intro hS
    refine ⟨fun hsub => M.zero_ne_one.symm (hsub hS.one_mem),
      fun x hx a ha b hb => hS.T_mem hx ha hb⟩
  · rintro ⟨hnsub, hT⟩
    have : Finite S := hfin.to_subtype
    have hex : ∃ s ∈ S, s ≠ M.zero := by
      by_contra hall
      push Not at hall
      exact hnsub fun s hs => hall s hs
    obtain ⟨s, hsS, hs0⟩ := hex
    -- Helper: for any `a ≠ 0` and `b`, `x ↦ T(x, a, b)` is injective on `R`.
    have hinj_left : ∀ a b : R, a ≠ M.zero → Function.Injective (fun x => M.T x a b) := by
      intro a b ha0 x y hxy
      have hx : M.T x a b = M.T x M.zero (M.T x a b) := (M.t1_zero_right x _).symm
      have hy : M.T y a b = M.T y M.zero (M.T x a b) := by
        dsimp only at hxy
        rw [hxy, M.t1_zero_right]
      exact (M.t3 a b M.zero (M.T x a b) ha0).unique hx hy
    -- `0 ∈ S` via surjectivity of `x ↦ T(x, s, s)` on finite `S`.
    have h0S : M.zero ∈ S := by
      let f : S → S := fun x => ⟨M.T x.1 s s, hT x.1 x.2 s hsS s hsS⟩
      have hf : Function.Injective f := fun x y hxy =>
        Subtype.ext (hinj_left s s hs0 (congrArg Subtype.val hxy))
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf ⟨s, hsS⟩
      have hxe : M.T x.1 s s = M.T M.zero s s := by
        rw [M.t1_zero_left]
        exact congrArg Subtype.val hx
      exact hinj_left s s hs0 hxe ▸ x.2
    -- `1 ∈ S` via surjectivity of `x ↦ T(x, s, 0)` on finite `S`.
    have h1S : M.one ∈ S := by
      let g : S → S := fun x => ⟨M.T x.1 s M.zero, hT x.1 x.2 s hsS M.zero h0S⟩
      have hg : Function.Injective g := fun x y hxy =>
        Subtype.ext (hinj_left s M.zero hs0 (congrArg Subtype.val hxy))
      obtain ⟨z, hz⟩ := Finite.surjective_of_injective hg ⟨s, hsS⟩
      have hze : M.T z.1 s M.zero = M.T M.one s M.zero := by
        rw [M.t1_one_left]
        exact congrArg Subtype.val hz
      exact hinj_left s M.zero hs0 hze ▸ z.2
-- Axiom (T2) on `S` via surjectivity of `b ↦ T(x, a, b)` on finite `S`.
    have ht2S : ∀ a x y : S, ∃! b : S, (⟨M.T x.1 a.1 b.1, hT x.1 x.2 a.1 a.2 b.1 b.2⟩ : S) = y := by
      intro a x y
      let h : S → S := fun b => ⟨M.T x.1 a.1 b.1, hT x.1 x.2 a.1 a.2 b.1 b.2⟩
      have hh : Function.Injective h := fun b₁ b₂ hb =>
        Subtype.ext ((M.t2 a.1 x.1 (M.T x.1 a.1 b₁.1)).unique rfl
          (congrArg Subtype.val hb).symm)
      obtain ⟨b, hb⟩ := Finite.surjective_of_injective hh y
      refine ⟨b, hb, fun b' hb' => hh (hb'.trans hb.symm)⟩
    -- Axiom (T3) on `S` via surjectivity of `x ↦ β(x)` where `T(x, a, β(x)) = T(x, c, d)`.
    have ht3S : ∀ a b c d : S, a ≠ c →
        ∃! x : S, (⟨M.T x.1 a.1 b.1, hT x.1 x.2 a.1 a.2 b.1 b.2⟩ : S) =
          ⟨M.T x.1 c.1 d.1, hT x.1 x.2 c.1 c.2 d.1 d.2⟩ := by
      intro a b c d hac
      have hac' : a.1 ≠ c.1 := fun h => hac (Subtype.ext h)
      let β : S → S := fun x =>
        Classical.choose (ht2S a x ⟨M.T x.1 c.1 d.1, hT x.1 x.2 c.1 c.2 d.1 d.2⟩).exists
      have hβ_spec : ∀ x : S, M.T x.1 a.1 (β x).1 = M.T x.1 c.1 d.1 := fun x =>
        congrArg Subtype.val
          (Classical.choose_spec
            (ht2S a x ⟨M.T x.1 c.1 d.1, hT x.1 x.2 c.1 c.2 d.1 d.2⟩).exists)
      have hβ_inj : Function.Injective β := fun x₁ x₂ h => by
        have h₁ := hβ_spec x₁
        have h₂ := hβ_spec x₂
        rw [h] at h₁
        exact Subtype.ext ((M.t3 a.1 (β x₂).1 c.1 d.1 hac').unique h₁ h₂)
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective hβ_inj b
      refine ⟨x, Subtype.ext (by dsimp only; rw [← hx, hβ_spec x]), ?_⟩
      intro x' hx'
      exact Subtype.ext ((M.t3 a.1 b.1 c.1 d.1 hac').unique
        (congrArg Subtype.val hx') (by rw [← hx, hβ_spec x]))
    refine ⟨Ternar.ofFinite
      (fun x a b => ⟨M.T x.1 a.1 b.1, hT x.1 x.2 a.1 a.2 b.1 b.2⟩)
      ⟨M.zero, h0S⟩ ⟨M.one, h1S⟩
      (fun h => M.zero_ne_one (congrArg Subtype.val h))
      (fun x b => Subtype.ext (M.t1_zero_right x.1 b.1))
      (fun x b => Subtype.ext (M.t1_zero_left x.1 b.1))
      (fun x => Subtype.ext (M.t1_one_right x.1))
      (fun x => Subtype.ext (M.t1_one_left x.1))
      ht2S ht3S, fun _ _ _ => rfl⟩

/-- Corollary 28.1.4: `{0, 1}` is a subternar of `M` iff `1 + 1 = 0`. -/
theorem Ternar.isSubternar_pair_zero_one_iff :
    M.IsSubternar ({M.zero, M.one} : Set R) ↔ M.plus M.one M.one = M.zero := by
  have hfin : ({M.zero, M.one} : Set R).Finite :=
    (Set.finite_singleton M.one).insert M.zero
  rw [M.isSubternar_iff_of_finite hfin]
  constructor
  · rintro ⟨_, hT⟩
    have hmem : M.T M.one M.one M.one ∈ ({M.zero, M.one} : Set R) :=
      hT M.one (Or.inr rfl) M.one (Or.inr rfl) M.one (Or.inr rfl)
    rcases hmem with h0 | h1
    · exact h0
    · exfalso
      have heq := (M.t2 M.one M.one M.one).unique h1 (M.t1_one_right M.one)
      exact M.zero_ne_one.symm heq
  · intro h11
    refine ⟨fun hsub => M.zero_ne_one.symm (hsub (Or.inr rfl)), ?_⟩
    intro x hx a ha b hb
    rcases hx with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp only [M.t1_zero_left, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
    · simp only [M.t1_zero_left, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
    · simp only [M.t1_zero_left, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
    · simp only [M.t1_zero_left, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
    · simp only [M.t1_zero_right, Set.mem_insert_iff, Set.mem_singleton_iff, true_or]
    · simp only [M.t1_zero_right, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
    · simp only [M.t1_one_right, Set.mem_insert_iff, Set.mem_singleton_iff, or_true]
    · exact Or.inl h11

end Subternar

section MinimalTernar

variable {R : Type u} (M : Ternar R)

/-- Corollary 28.2.1: The intersection of any family of subternars of `M` is a
subternar of `M`. -/
theorem Ternar.isSubternar_sInter {𝒮 : Set (Set R)}
    (h𝒮 : ∀ S ∈ 𝒮, M.IsSubternar S) : M.IsSubternar (⋂₀ 𝒮) := by
  rw [M.isSubternar_iff]
  refine ⟨fun S hS => (h𝒮 S hS).zero_mem, fun S hS => (h𝒮 S hS).one_mem, ?_, ?_, ?_, ?_⟩
  · intro x hx a ha b hb S hS
    exact ((M.isSubternar_iff S).mp (h𝒮 S hS)).2.2.1 x (hx S hS) a (ha S hS) b (hb S hS)
  · intro x hx a ha y hy S hS
    exact ((M.isSubternar_iff S).mp (h𝒮 S hS)).2.2.2.1 x (hx S hS) a (ha S hS) y (hy S hS)
  · intro a ha b hb c hc d hd hac S hS
    exact ((M.isSubternar_iff S).mp (h𝒮 S hS)).2.2.2.2.1
      a (ha S hS) b (hb S hS) c (hc S hS) d (hd S hS) hac
  · intro x hx y hy x' hx' y' hy' hxx'
    refine ⟨fun S hS => (((M.isSubternar_iff S).mp (h𝒮 S hS)).2.2.2.2.2
        x (hx S hS) y (hy S hS) x' (hx' S hS) y' (hy' S hS) hxx').1,
      fun S hS => (((M.isSubternar_iff S).mp (h𝒮 S hS)).2.2.2.2.2
        x (hx S hS) y (hy S hS) x' (hx' S hS) y' (hy' S hS) hxx').2⟩

/-- A ternar `M` is *minimal* if every subternar of `M` coincides with `Set.univ`
(Definition 28.2.2). -/
def Ternar.IsMinimal : Prop :=
  ∀ S : Set R, M.IsSubternar S → S = Set.univ

lemma Ternar.isSubternar_univ : M.IsSubternar (Set.univ : Set R) := by
  rw [M.isSubternar_iff]
  exact ⟨trivial, trivial, fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩⟩

/-- The unique minimal subternar `R_` of a ternar `M`, defined as the intersection of all
subternars of `M` (Theorem 28.2.3). -/
def Ternar.minSubternar : Set R :=
  ⋂₀ {S : Set R | M.IsSubternar S}

theorem Ternar.isSubternar_minSubternar : M.IsSubternar M.minSubternar :=
  M.isSubternar_sInter (fun _ hS => hS)

lemma Ternar.minSubternar_subset {S : Set R} (hS : M.IsSubternar S) :
    M.minSubternar ⊆ S :=
  Set.sInter_subset_of_mem hS

theorem Ternar.isMinimal_minSubternar : M.isSubternar_minSubternar.toTernar.IsMinimal := by
  intro A hA
  let S : Set R := Subtype.val '' A
  have hS : M.IsSubternar S := by
    rw [M.isSubternar_iff]
    have hA_iff := (M.isSubternar_minSubternar.toTernar.isSubternar_iff A).mp hA
    have h0S : M.zero ∈ S :=
      ⟨M.isSubternar_minSubternar.toTernar.zero, hA_iff.1,
        M.isSubternar_minSubternar.toTernar_zero⟩
    have h1S : M.one ∈ S :=
      ⟨M.isSubternar_minSubternar.toTernar.one, hA_iff.2.1,
        M.isSubternar_minSubternar.toTernar_one⟩
    refine ⟨h0S, h1S, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨_, hA_iff.2.2.1 x hx a ha b hb, M.isSubternar_minSubternar.toTernar_T x a b⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨a, ha, rfl⟩ _ ⟨y, hy, rfl⟩
      refine ⟨_, hA_iff.2.2.2.1 x hx a ha y hy, ?_⟩
      apply M.T2_unique
      rw [← M.isSubternar_minSubternar.toTernar_T,
        M.isSubternar_minSubternar.toTernar.T_T2]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hac
      have hac' : a ≠ c := fun h => hac (congrArg Subtype.val h)
      refine ⟨_, hA_iff.2.2.2.2.1 a ha b hb c hc d hd hac', ?_⟩
      apply M.T3_unique hac
      rw [← M.isSubternar_minSubternar.toTernar_T,
        ← M.isSubternar_minSubternar.toTernar_T,
        M.isSubternar_minSubternar.toTernar.T_T3]
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨y', hy', rfl⟩ hxx'
      have hxx'' : x ≠ x' := fun h => hxx' (congrArg Subtype.val h)
      have hmem := hA_iff.2.2.2.2.2 x hx y hy x' hx' y' hy' hxx''
      have huniq := M.T4_unique hxx'
        (by rw [← M.isSubternar_minSubternar.toTernar_T,
          M.isSubternar_minSubternar.toTernar.T_T4_left x y x' y' hxx''])
        (by rw [← M.isSubternar_minSubternar.toTernar_T,
          M.isSubternar_minSubternar.toTernar.T_T4_right x y x' y' hxx''])
      exact ⟨⟨_, hmem.1, huniq.1⟩, ⟨_, hmem.2, huniq.2⟩⟩
  have hsub := M.minSubternar_subset hS
  ext x
  simp only [Set.mem_univ, iff_true]
  obtain ⟨y, hyA, hyx⟩ := hsub x.2
  exact Subtype.ext hyx ▸ hyA

/-- Recursive sequence `(S_n)` generating the minimal subternar of `M` (Theorem 28.2.3). -/
noncomputable def Ternar.subternarIter : ℕ → Set R
  | 0 => {M.zero, M.one}
  | n + 1 =>
    let S := subternarIter n
    {z | (∃ x ∈ S, ∃ a ∈ S, ∃ b ∈ S, z = M.T x a b) ∨
         (∃ x ∈ S, ∃ a ∈ S, ∃ y ∈ S, z = M.T2 x a y) ∨
         (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ hac : a ≠ c, z = M.T3 a b c d hac) ∨
         (∃ x ∈ S, ∃ y ∈ S, ∃ x' ∈ S, ∃ y' ∈ S, ∃ hxx' : x ≠ x',
           z = M.T4' x y x' y' hxx' ∨ z = M.T4'' x y x' y' hxx')}

lemma Ternar.zero_one_mem_subternarIter (n : ℕ) :
    M.zero ∈ M.subternarIter n ∧ M.one ∈ M.subternarIter n := by
  induction n with
  | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | succ n ih =>
    exact ⟨Or.inl ⟨M.zero, ih.1, M.zero, ih.1, M.zero, ih.1, (M.t1_zero_left M.zero M.zero).symm⟩,
      Or.inl ⟨M.one, ih.2, M.one, ih.2, M.zero, ih.1, (M.t1_one_right M.one).symm⟩⟩

lemma Ternar.subternarIter_subset_succ (n : ℕ) :
    M.subternarIter n ⊆ M.subternarIter (n + 1) := by
  intro x hx
  have h01 := M.zero_one_mem_subternarIter n
  exact Or.inl ⟨x, hx, M.one, h01.2, M.zero, h01.1, (M.t1_one_right x).symm⟩

lemma Ternar.subternarIter_mono {m n : ℕ} (h : m ≤ n) :
    M.subternarIter m ⊆ M.subternarIter n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (M.subternarIter_subset_succ _)

/-- Theorem 28.2.3 (general case): `minSubternar M = ⋃ n, subternarIter M n`. -/
theorem Ternar.minSubternar_eq_iUnion_subternarIter :
    M.minSubternar = ⋃ n : ℕ, M.subternarIter n := by
  apply Set.Subset.antisymm
  · apply M.minSubternar_subset
    rw [M.isSubternar_iff]
    refine ⟨Set.mem_iUnion.mpr ⟨0, Or.inl rfl⟩, Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩,
      ?_, ?_, ?_, ?_⟩
    · intro x hx a ha b hb
      obtain ⟨n₁, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n₂, ha⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n₃, hb⟩ := Set.mem_iUnion.mp hb
      let n := max n₁ (max n₂ n₃)
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl ⟨x, M.subternarIter_mono (le_max_left _ _) hx,
        a, M.subternarIter_mono ((le_max_left _ _).trans (le_max_right _ _)) ha,
        b, M.subternarIter_mono ((le_max_right _ _).trans (le_max_right _ _)) hb, rfl⟩⟩
    · intro x hx a ha y hy
      obtain ⟨n₁, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n₂, ha⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n₃, hy⟩ := Set.mem_iUnion.mp hy
      let n := max n₁ (max n₂ n₃)
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inl
        ⟨x, M.subternarIter_mono (le_max_left _ _) hx,
         a, M.subternarIter_mono ((le_max_left _ _).trans (le_max_right _ _)) ha,
         y, M.subternarIter_mono ((le_max_right _ _).trans (le_max_right _ _)) hy, rfl⟩)⟩
    · intro a ha b hb c hc d hd hac
      obtain ⟨n₁, ha⟩ := Set.mem_iUnion.mp ha
      obtain ⟨n₂, hb⟩ := Set.mem_iUnion.mp hb
      obtain ⟨n₃, hc⟩ := Set.mem_iUnion.mp hc
      obtain ⟨n₄, hd⟩ := Set.mem_iUnion.mp hd
      let n := max (max n₁ n₂) (max n₃ n₄)
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inr (Or.inl
        ⟨a, M.subternarIter_mono ((le_max_left _ _).trans (le_max_left _ _)) ha,
         b, M.subternarIter_mono ((le_max_right _ _).trans (le_max_left _ _)) hb,
         c, M.subternarIter_mono ((le_max_left _ _).trans (le_max_right _ _)) hc,
         d, M.subternarIter_mono ((le_max_right _ _).trans (le_max_right _ _)) hd, hac, rfl⟩))⟩
    · intro x hx y hy x' hx' y' hy' hxx'
      obtain ⟨n₁, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨n₂, hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨n₃, hx'⟩ := Set.mem_iUnion.mp hx'
      obtain ⟨n₄, hy'⟩ := Set.mem_iUnion.mp hy'
      let n := max (max n₁ n₂) (max n₃ n₄)
      have hx_n : x ∈ M.subternarIter n :=
        M.subternarIter_mono ((le_max_left _ _).trans (le_max_left _ _)) hx
      have hy_n : y ∈ M.subternarIter n :=
        M.subternarIter_mono ((le_max_right _ _).trans (le_max_left _ _)) hy
      have hx'_n : x' ∈ M.subternarIter n :=
        M.subternarIter_mono ((le_max_left _ _).trans (le_max_right _ _)) hx'
      have hy'_n : y' ∈ M.subternarIter n :=
        M.subternarIter_mono ((le_max_right _ _).trans (le_max_right _ _)) hy'
      exact ⟨Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inr (Or.inr
          ⟨x, hx_n, y, hy_n, x', hx'_n, y', hy'_n, hxx', Or.inl rfl⟩))⟩,
        Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inr (Or.inr
          ⟨x, hx_n, y, hy_n, x', hx'_n, y', hy'_n, hxx', Or.inr rfl⟩))⟩⟩
  · refine Set.iUnion_subset fun n => ?_
    induction n with
    | zero =>
      rintro z (rfl | rfl)
      · exact M.isSubternar_minSubternar.zero_mem
      · exact M.isSubternar_minSubternar.one_mem
    | succ n ih =>
      have hmin := (M.isSubternar_iff M.minSubternar).mp M.isSubternar_minSubternar
      rintro z (⟨x, hx, a, ha, b, hb, rfl⟩ | ⟨x, hx, a, ha, y, hy, rfl⟩ |
        ⟨a, ha, b, hb, c, hc, d, hd, hac, rfl⟩ |
        ⟨x, hx, y, hy, x', hx', y', hy', hxx', rfl | rfl⟩)
      · exact hmin.2.2.1 x (ih hx) a (ih ha) b (ih hb)
      · exact hmin.2.2.2.1 x (ih hx) a (ih ha) y (ih hy)
      · exact hmin.2.2.2.2.1 a (ih ha) b (ih hb) c (ih hc) d (ih hd) hac
      · exact (hmin.2.2.2.2.2 x (ih hx) y (ih hy) x' (ih hx') y' (ih hy') hxx').1
      · exact (hmin.2.2.2.2.2 x (ih hx) y (ih hy) x' (ih hx') y' (ih hy') hxx').2

/-- Recursive sequence `(F_n)` generating the minimal subternar of a finite ternar `M`
(Theorem 28.2.3). -/
def Ternar.finiteIter : ℕ → Set R
  | 0 => {M.zero, M.one}
  | n + 1 =>
    let F := finiteIter n
    {z | ∃ x ∈ F, ∃ a ∈ F, ∃ b ∈ F, z = M.T x a b}

lemma Ternar.zero_one_mem_finiteIter (n : ℕ) :
    M.zero ∈ M.finiteIter n ∧ M.one ∈ M.finiteIter n := by
  induction n with
  | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
  | succ n ih =>
    exact ⟨⟨M.zero, ih.1, M.zero, ih.1, M.zero, ih.1, (M.t1_zero_left M.zero M.zero).symm⟩,
      ⟨M.one, ih.2, M.one, ih.2, M.zero, ih.1, (M.t1_one_right M.one).symm⟩⟩

lemma Ternar.finiteIter_subset_succ (n : ℕ) :
    M.finiteIter n ⊆ M.finiteIter (n + 1) := by
  intro x hx
  have h01 := M.zero_one_mem_finiteIter n
  exact ⟨x, hx, M.one, h01.2, M.zero, h01.1, (M.t1_one_right x).symm⟩

lemma Ternar.finiteIter_mono {m n : ℕ} (h : m ≤ n) :
    M.finiteIter m ⊆ M.finiteIter n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih => exact ih.trans (M.finiteIter_subset_succ _)

/-- Theorem 28.2.3 (finite case): If `R` is finite, then `minSubternar M = ⋃ n, finiteIter M n`. -/
theorem Ternar.minSubternar_eq_iUnion_finiteIter [Finite R] :
    M.minSubternar = ⋃ n : ℕ, M.finiteIter n := by
  apply Set.Subset.antisymm
  · apply M.minSubternar_subset
    rw [M.isSubternar_iff_of_finite (Set.toFinite _)]
    refine ⟨fun hsub => M.zero_ne_one.symm (hsub (Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩)), ?_⟩
    intro x hx a ha b hb
    obtain ⟨n₁, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n₂, ha⟩ := Set.mem_iUnion.mp ha
    obtain ⟨n₃, hb⟩ := Set.mem_iUnion.mp hb
    let n := max n₁ (max n₂ n₃)
    exact Set.mem_iUnion.mpr ⟨n + 1, ⟨x, M.finiteIter_mono (le_max_left _ _) hx,
      a, M.finiteIter_mono ((le_max_left _ _).trans (le_max_right _ _)) ha,
      b, M.finiteIter_mono ((le_max_right _ _).trans (le_max_right _ _)) hb, rfl⟩⟩
  · refine Set.iUnion_subset fun n => ?_
    induction n with
    | zero =>
      rintro z (rfl | rfl)
      · exact M.isSubternar_minSubternar.zero_mem
      · exact M.isSubternar_minSubternar.one_mem
    | succ n ih =>
      rintro z ⟨x, hx, a, ha, b, hb, rfl⟩
      exact M.isSubternar_minSubternar.T_mem (ih hx) (ih ha) (ih hb)

/-- The fixed-point set of any automorphism of a ternar `M` is a subternar of `M`. -/
lemma Ternar.isSubternar_fixedPoints (A : TernarEquiv M M) :
    M.IsSubternar {x : R | A x = x} := by
  rw [M.isSubternar_iff]
  refine ⟨A.map_zero, A.map_one, ?_, ?_, ?_, ?_⟩
  · intro x hx a ha b hb
    change A (M.T x a b) = M.T x a b
    exact (A.map_T x a b).trans (by
      change M.T (A x) (A a) (A b) = M.T x a b
      rw [hx, ha, hb])
  · intro x hx a ha y hy
    change A (M.T2 x a y) = M.T2 x a y
    apply M.T2_unique
    calc M.T x a (A (M.T2 x a y))
        = M.T (A x) (A a) (A (M.T2 x a y)) := by rw [hx, ha]
      _ = A (M.T x a (M.T2 x a y)) := (A.map_T x a (M.T2 x a y)).symm
      _ = A y := by rw [M.T_T2]
      _ = y := hy
  · intro a ha b hb c hc d hd hac
    change A (M.T3 a b c d hac) = M.T3 a b c d hac
    apply M.T3_unique hac
    calc M.T (A (M.T3 a b c d hac)) a b
        = M.T (A (M.T3 a b c d hac)) (A a) (A b) := by rw [ha, hb]
      _ = A (M.T (M.T3 a b c d hac) a b) := (A.map_T _ a b).symm
      _ = A (M.T (M.T3 a b c d hac) c d) := by rw [M.T_T3]
      _ = M.T (A (M.T3 a b c d hac)) (A c) (A d) := A.map_T _ c d
      _ = M.T (A (M.T3 a b c d hac)) c d := by rw [hc, hd]
  · intro x hx y hy x' hx' y' hy' hxx'
    have h₁ : M.T x (A (M.T4' x y x' y' hxx')) (A (M.T4'' x y x' y' hxx')) = y := by
      calc M.T x (A (M.T4' x y x' y' hxx')) (A (M.T4'' x y x' y' hxx'))
          = M.T (A x) (A (M.T4' x y x' y' hxx')) (A (M.T4'' x y x' y' hxx')) := by rw [hx]
        _ = A (M.T x (M.T4' x y x' y' hxx') (M.T4'' x y x' y' hxx')) := (A.map_T _ _ _).symm
        _ = A y := by rw [M.T_T4_left]
        _ = y := hy
    have h₂ : M.T x' (A (M.T4' x y x' y' hxx')) (A (M.T4'' x y x' y' hxx')) = y' := by
      calc M.T x' (A (M.T4' x y x' y' hxx')) (A (M.T4'' x y x' y' hxx'))
          = M.T (A x') (A (M.T4' x y x' y' hxx')) (A (M.T4'' x y x' y' hxx')) := by rw [hx']
        _ = A (M.T x' (M.T4' x y x' y' hxx') (M.T4'' x y x' y' hxx')) := (A.map_T _ _ _).symm
        _ = A y' := by rw [M.T_T4_right]
        _ = y' := hy'
    exact M.T4_unique hxx' h₁ h₂

/-- Theorem 28.2.4: Every minimal ternar has trivial automorphism group. -/
theorem Ternar.IsMinimal.aut_eq_id {M : Ternar R} (hmin : M.IsMinimal)
    (A : TernarEquiv M M) (x : R) : A x = x := by
  have h := hmin {x : R | A x = x} (M.isSubternar_fixedPoints A)
  have hx : x ∈ ({x : R | A x = x} : Set R) := h.symm ▸ trivial
  exact hx

/-- Remark 28.2.5: Between two ternars where the domain is minimal, there exists at most one
isomorphism. -/
theorem Ternar.IsMinimal.subsingleton_equiv {R' : Type u} {M : Ternar R} {M' : Ternar R'}
    (hmin : M.IsMinimal) : Subsingleton (TernarEquiv M M') := by
  refine ⟨fun e₁ e₂ => ?_⟩
  have hfix : ∀ x : R, e₁ x = e₂ x := fun x => by
    have h : e₂.symm.toEquiv (e₁.toEquiv x) = x := hmin.aut_eq_id (e₁.trans e₂.symm) x
    exact e₂.symm.toEquiv.injective (h.trans (e₂.toEquiv.symm_apply_apply x).symm)
  cases e₁; cases e₂
  simp only [TernarEquiv.mk.injEq]
  ext x
  exact hfix x

end MinimalTernar

end Liner
