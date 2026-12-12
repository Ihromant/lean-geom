import Mathlib.Data.Sym.Sym2
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Parallelity.Boolean
import LeanGeom.Liner.Modularity.Modular

open Set Cardinal

namespace Liner.Example715

/-! ## Part 1: Stage 0 and One-Step Extension -/

/-- Stage 0: five pairwise disjoint countably infinite lines `I_0, ..., I_4`. -/
abbrev Stage0 := Fin 5 × ℕ

/-- Line relation on `Stage0`: `y ∈ {x, z}` or `x, y, z` lie in the same `I_k` with `x ≠ z`. -/
def stage0L (x y z : Stage0) : Prop :=
  y = x ∨ y = z ∨ (x.1 = y.1 ∧ y.1 = z.1 ∧ x ≠ z)

instance stage0Liner : Liner Stage0 where
  L := stage0L
  identity := by
    rintro x y (rfl | rfl | ⟨_, _, hne⟩)
    · rfl
    · rfl
    · exact absurd rfl hne
  refl _ _ := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange := by
    intro a b x y haxb hayb hxy
    rcases haxb with rfl | rfl | ⟨hax1, hxb1, _⟩
    · refine ⟨Or.inl rfl, ?_⟩
      rcases hayb with rfl | rfl | ⟨hay1, hyb1, _⟩
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hay1.trans hyb1, hyb1.symm, hxy⟩)
    · refine ⟨?_, Or.inl rfl⟩
      rcases hayb with rfl | rfl | ⟨hay1, hyb1, _⟩
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr ⟨hyb1.symm.trans hay1.symm, hay1, hxy⟩)
    · rcases hayb with rfl | rfl | ⟨hay1, hyb1, _⟩
      · exact ⟨Or.inr (Or.inl rfl),
          Or.inr (Or.inr ⟨hxb1, hxb1.symm.trans hax1.symm, hxy⟩)⟩
      · exact ⟨Or.inr (Or.inr ⟨hax1.symm, hax1.trans hxb1, hxy⟩),
          Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inr ⟨hax1.symm, hay1, hxy⟩),
          Or.inr (Or.inr ⟨hxb1, hyb1.symm, hxy⟩)⟩

/-- The five initial lines `I_k = {k} × ℕ` in `Stage0`. -/
def initLine (k : Fin 5) : Set Stage0 := {p | p.1 = k}

lemma isLine_initLine (k : Fin 5) : IsLine (initLine k) := by
  refine ⟨(k, 0), (k, 1), by simp, ?_⟩
  ext ⟨j, m⟩
  simp only [initLine, mem_ofPred_eq, line, L, stage0L]
  constructor
  · rintro rfl
    exact Or.inr (Or.inr ⟨rfl, rfl, by simp⟩)
  · rintro (h | h | ⟨hj, _, _⟩)
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
    · exact hj.symm

lemma disjoint_initLine {j k : Fin 5} (hjk : j ≠ k) :
    Disjoint (initLine j) (initLine k) :=
  Set.disjoint_left.mpr fun _ hx hy => hjk (hx.symm.trans hy)

/-- Unordered pairs of disjoint lines in `Y` distinct from `{A₀, A₁}`. -/
abbrev DisjPair (Y : Type) [Liner Y] (A₀ A₁ : Set Y) : Type :=
  { p : Sym2 (Set Y) //
    ∃ A B : Set Y, p = s(A, B) ∧ IsLine A ∧ IsLine B ∧ Disjoint A B ∧ p ≠ s(A₀, A₁) }

/-- One-step extension `Y ⊕ DisjPair Y A₀ A₁`. -/
abbrev Step (Y : Type) [Liner Y] (A₀ A₁ : Set Y) : Type :=
  Y ⊕ DisjPair Y A₀ A₁

/-- `u` lies on the extended line `C ∪ {p | C ∈ p.1}`. -/
def MemExt {Y : Type} [Liner Y] {A₀ A₁ : Set Y} (C : Set Y) : Step Y A₀ A₁ → Prop
  | .inl x => x ∈ C
  | .inr p => C ∈ p.1

/-- Any two distinct points of `Step Y A₀ A₁` lie on at most one extended line. -/
lemma memExt_unique {Y : Type} [Liner Y] {A₀ A₁ : Set Y}
    {C₁ C₂ : Set Y} {u v : Step Y A₀ A₁}
    (hC₁ : IsLine C₁) (hC₂ : IsLine C₂) (huv : u ≠ v)
    (hu₁ : MemExt C₁ u) (hv₁ : MemExt C₁ v)
    (hu₂ : MemExt C₂ u) (hv₂ : MemExt C₂ v) : C₁ = C₂ := by
  have hpt_pair : ∀ {x : Y} {p : DisjPair Y A₀ A₁},
      x ∈ C₁ → x ∈ C₂ → C₁ ∈ p.1 → C₂ ∈ p.1 → C₁ = C₂ := by
    intro x p hx₁ hx₂ hp₁ hp₂
    obtain ⟨A, B, hp, _, _, hdisj, _⟩ := p.2
    rw [hp, Sym2.mem_iff] at hp₁ hp₂
    rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
    · rfl
    · exact absurd hx₂ (Set.disjoint_left.mp hdisj hx₁)
    · exact absurd hx₁ (Set.disjoint_left.mp hdisj hx₂)
    · rfl
  rcases u with x | p <;> rcases v with y | q
  · have hxy : x ≠ y := fun h => huv (congrArg Sum.inl h)
    rw [← hC₁.line_eq hu₁ hv₁ hxy, ← hC₂.line_eq hu₂ hv₂ hxy]
  · exact hpt_pair hu₁ hu₂ hv₁ hv₂
  · exact hpt_pair hv₁ hv₂ hu₁ hu₂
  · by_contra hne
    have hsym : ∀ {r : DisjPair Y A₀ A₁}, C₁ ∈ r.1 → C₂ ∈ r.1 → r.1 = s(C₁, C₂) := by
      intro r hr₁ hr₂
      obtain ⟨A, B, hr, _, _, _, _⟩ := r.2
      rw [hr, Sym2.mem_iff] at hr₁ hr₂
      rw [hr]
      rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    exact huv (congrArg Sum.inr (Subtype.ext ((hsym hu₁ hu₂).trans (hsym hv₁ hv₂).symm)))

/-- Line relation on `Step Y A₀ A₁`. -/
def stepL {Y : Type} [Liner Y] {A₀ A₁ : Set Y} (x y z : Step Y A₀ A₁) : Prop :=
  y = x ∨ y = z ∨ (x ≠ z ∧ ∃ C : Set Y, IsLine C ∧ MemExt C x ∧ MemExt C y ∧ MemExt C z)

instance stepLiner {Y : Type} [Liner Y] {A₀ A₁ : Set Y} : Liner (Step Y A₀ A₁) where
  L := stepL
  identity := by
    rintro x y (rfl | rfl | ⟨hne, _⟩)
    · rfl
    · rfl
    · exact absurd rfl hne
  refl _ _ := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange := by
    intro a b x y haxb hayb hxy
    rcases haxb with rfl | rfl | ⟨hab, C₁, hC₁, ha₁, hx₁, hb₁⟩
    · refine ⟨Or.inl rfl, ?_⟩
      rcases hayb with rfl | rfl | ⟨_, C, hC, ha, hy, hb⟩
      · exact absurd rfl hxy
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hxy, C, hC, ha, hb, hy⟩)
    · refine ⟨?_, Or.inl rfl⟩
      rcases hayb with rfl | rfl | ⟨_, C, hC, ha, hy, hb⟩
      · exact Or.inr (Or.inl rfl)
      · exact absurd rfl hxy
      · exact Or.inr (Or.inr ⟨hxy, C, hC, hb, ha, hy⟩)
    · rcases hayb with rfl | rfl | ⟨_, C₂, hC₂, ha₂, hy₂, hb₂⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨hxy, C₁, hC₁, hx₁, hb₁, ha₁⟩)⟩
      · exact ⟨Or.inr (Or.inr ⟨hxy, C₁, hC₁, hx₁, ha₁, hb₁⟩), Or.inr (Or.inl rfl)⟩
      · obtain rfl : C₁ = C₂ := memExt_unique hC₁ hC₂ hab ha₁ hb₁ ha₂ hb₂
        exact ⟨Or.inr (Or.inr ⟨hxy, C₁, hC₁, hx₁, ha₁, hy₂⟩),
          Or.inr (Or.inr ⟨hxy, C₁, hC₁, hx₁, hb₁, hy₂⟩)⟩

/-- `Sum.inl` preserves and reflects the line relation. -/
lemma stepL_inl_iff {Y : Type} [Liner Y] {A₀ A₁ : Set Y} (x y z : Y) :
    L (Sum.inl x : Step Y A₀ A₁) (Sum.inl y) (Sum.inl z) ↔ L x y z := by
  constructor
  · rintro (h | h | ⟨hxz, C, hC, hx, hy, hz⟩)
    · cases Sum.inl.inj h; exact refl_left x z
    · cases Sum.inl.inj h; exact refl_right x y
    · have hxz' : x ≠ z := fun h => hxz (congrArg Sum.inl h)
      rw [← hC.line_eq hx hz hxz'] at hy
      exact hy
  · intro h
    by_cases hxz : x = z
    · subst hxz; exact Or.inl (congrArg Sum.inl (identity h).symm)
    · exact Or.inr (Or.inr ⟨fun heq => hxz (Sum.inl.inj heq),
        line x z, ⟨x, z, hxz, rfl⟩, refl_left x z, h, refl_right x z⟩)

/-- Extended line `C ∪ {p | C ∈ p.1}` in `Step Y A₀ A₁`. -/
def extLine {Y : Type} [Liner Y] {A₀ A₁ : Set Y} (C : Set Y) : Set (Step Y A₀ A₁) :=
  {u | MemExt C u}

lemma isLine_extLine {Y : Type} [Liner Y] {A₀ A₁ : Set Y} {C : Set Y} (hC : IsLine C) :
    IsLine (extLine (A₀ := A₀) (A₁ := A₁) C) := by
  obtain ⟨x, y, hxy, rfl⟩ := hC
  refine ⟨.inl x, .inl y, fun h => hxy (Sum.inl.inj h), ?_⟩
  ext u
  simp only [extLine, mem_ofPred_eq, line, L, stepL]
  constructor
  · intro hu
    exact Or.inr (Or.inr ⟨fun h => hxy (Sum.inl.inj h), line x y, ⟨x, y, hxy, rfl⟩,
      refl_left x y, hu, refl_right x y⟩)
  · rintro (rfl | rfl | ⟨_, C', hC', hx', hu', hy'⟩)
    · exact refl_left x y
    · exact refl_right x y
    · rw [← hC'.line_eq hx' hy' hxy] at hu'
      exact hu'

/-! ## Part 2: Inductive Tower and Direct Limit -/

/-- Data carried at each finite stage of the construction. -/
structure StageData where
  Pt : Type
  inst : Liner Pt
  A₀ : Set Pt
  A₁ : Set Pt

/-- The inductive sequence of liners `X_0 ⊆ X_1 ⊆ ...` with distinguished lines `A₀, A₁`. -/
def stage : ℕ → StageData
  | 0 => ⟨Stage0, stage0Liner, initLine 0, initLine 1⟩
  | n + 1 =>
    let S := stage n
    letI : Liner S.Pt := S.inst
    ⟨Step S.Pt S.A₀ S.A₁, stepLiner, extLine S.A₀, extLine S.A₁⟩

instance stageLiner (n : ℕ) : Liner (stage n).Pt := (stage n).inst

/-- Transition map `(stage n).Pt → (stage m).Pt` for `n ≤ m`. -/
def embed (n : ℕ) : ∀ {m : ℕ}, n ≤ m → (stage n).Pt → (stage m).Pt
  | 0, h, x => Nat.eq_zero_of_le_zero h ▸ x
  | m + 1, h, x =>
    if hnm : n = m + 1 then hnm ▸ x
    else Sum.inl (embed n (Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)) x)

lemma embed_refl (n : ℕ) (x : (stage n).Pt) : embed n le_rfl x = x := by
  cases n <;> simp [embed]

lemma embed_succ {n m : ℕ} (h : n ≤ m) (x : (stage n).Pt) :
    embed n (Nat.le_succ_of_le h) x = Sum.inl (embed n h x) := by
  have hne : n ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [embed, hne]; rfl

lemma embed_trans {n m k : ℕ} (h1 : n ≤ m) (h2 : m ≤ k) (x : (stage n).Pt) :
    embed m h2 (embed n h1 x) = embed n (h1.trans h2) x := by
  induction k with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h2
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h1
    simp [embed]
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      rw [embed_refl]
    · have hmk' : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h2 hmk)
      have hnk' : n ≤ k := h1.trans hmk'
      rw [embed_succ hmk', embed_succ hnk', ih hmk']

lemma embed_injective {n m : ℕ} (h : n ≤ m) : Function.Injective (embed n h) := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    intro x y hxy
    simpa [embed] using hxy
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      intro x y hxy
      simpa [embed] using hxy
    · have hnm' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)
      intro x y hxy
      rw [embed_succ hnm', embed_succ hnm'] at hxy
      exact ih hnm' (Sum.inl.inj hxy)

lemma embed_L_iff {n m : ℕ} (h : n ≤ m) (x y z : (stage n).Pt) :
    L (embed n h x) (embed n h y) (embed n h z) ↔ L x y z := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    simp [embed]
  | succ m ih =>
    by_cases hnm : n = m + 1
    · subst hnm
      simp [embed]
    · have hnm' : n ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne h hnm)
      rw [embed_succ hnm', embed_succ hnm', embed_succ hnm']
      exact (stepL_inl_iff _ _ _).trans (ih hnm')

/-- Raw points of the direct limit: pairs `⟨n, x⟩` with `x ∈ X_n`. -/
abbrev RawPt := Σ n : ℕ, (stage n).Pt

/-- Equivalence relation identifying `x ∈ X_n` with its images in later stages. -/
def rawRel (a b : RawPt) : Prop :=
  ∃ m, ∃ (ha : a.1 ≤ m) (hb : b.1 ≤ m), embed a.1 ha a.2 = embed b.1 hb b.2

def rawSetoid : Setoid RawPt where
  r := rawRel
  iseqv :=
    { refl := fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨m, ha, hb, h⟩ => ⟨m, hb, ha, h.symm⟩
      trans := fun {a b c} ⟨m₁, ha₁, hb₁, h₁⟩ ⟨m₂, hb₂, hc₂, h₂⟩ => by
        refine ⟨max m₁ m₂, ha₁.trans (le_max_left _ _), hc₂.trans (le_max_right _ _), ?_⟩
        rw [← embed_trans ha₁ (le_max_left m₁ m₂), h₁,
          embed_trans hb₁ (le_max_left m₁ m₂),
          ← embed_trans hb₂ (le_max_right m₁ m₂), h₂,
          embed_trans hc₂ (le_max_right m₁ m₂)] }

/-- The direct limit liner `X = ⋃_{n ∈ ω} X_n` of Example 7.1.5. -/
def Ex715Pt : Type := Quotient rawSetoid

/-- Canonical inclusion `X_n → X`. -/
def ofStage (n : ℕ) (x : (stage n).Pt) : Ex715Pt := Quotient.mk rawSetoid ⟨n, x⟩

lemma ofStage_embed {n m : ℕ} (h : n ≤ m) (x : (stage n).Pt) :
    ofStage m (embed n h x) = ofStage n x :=
  Quotient.sound ⟨m, le_rfl, h, embed_refl m _⟩

lemma ofStage_injective (n : ℕ) : Function.Injective (ofStage n) := by
  intro x y hxy
  obtain ⟨m, hx, hy, heq⟩ := Quotient.exact hxy
  exact embed_injective hx heq

/-- Any finite tuple of points in `Ex715Pt` lifts to a common stage. -/
lemma exists_stage_two (x y : Ex715Pt) :
    ∃ (n : ℕ) (x' y' : (stage n).Pt), x = ofStage n x' ∧ y = ofStage n y' := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  refine ⟨max a.1 b.1, embed a.1 (le_max_left _ _) a.2, embed b.1 (le_max_right _ _) b.2, ?_, ?_⟩
  · exact (ofStage_embed (le_max_left a.1 b.1) a.2).symm
  · exact (ofStage_embed (le_max_right a.1 b.1) b.2).symm

lemma exists_stage_four (a b x y : Ex715Pt) :
    ∃ (n : ℕ) (a' b' x' y' : (stage n).Pt),
      a = ofStage n a' ∧ b = ofStage n b' ∧ x = ofStage n x' ∧ y = ofStage n y' := by
  obtain ⟨n₁, a₁, b₁, rfl, rfl⟩ := exists_stage_two a b
  obtain ⟨n₂, x₁, y₁, rfl, rfl⟩ := exists_stage_two x y
  refine ⟨max n₁ n₂,
    embed n₁ (le_max_left _ _) a₁, embed n₁ (le_max_left _ _) b₁,
    embed n₂ (le_max_right _ _) x₁, embed n₂ (le_max_right _ _) y₁,
    (ofStage_embed _ _).symm, (ofStage_embed _ _).symm,
    (ofStage_embed _ _).symm, (ofStage_embed _ _).symm⟩

/-- Line relation on `Ex715Pt`. -/
def ex715L (x y z : Ex715Pt) : Prop :=
  ∃ (n : ℕ) (x' y' z' : (stage n).Pt),
    x = ofStage n x' ∧ y = ofStage n y' ∧ z = ofStage n z' ∧ L x' y' z'

lemma ex715L_ofStage_iff (n : ℕ) (x y z : (stage n).Pt) :
    ex715L (ofStage n x) (ofStage n y) (ofStage n z) ↔ L x y z := by
  constructor
  · rintro ⟨m, x', y', z', hx, hy, hz, hL⟩
    let k := max n m
    have hnk : n ≤ k := le_max_left n m
    have hmk : m ≤ k := le_max_right n m
    have hxeq : embed n hnk x = embed m hmk x' := by
      apply ofStage_injective k
      rw [ofStage_embed, ofStage_embed, hx]
    have hyeq : embed n hnk y = embed m hmk y' := by
      apply ofStage_injective k
      rw [ofStage_embed, ofStage_embed, hy]
    have hzeq : embed n hnk z = embed m hmk z' := by
      apply ofStage_injective k
      rw [ofStage_embed, ofStage_embed, hz]
    rw [← embed_L_iff hnk, hxeq, hyeq, hzeq, embed_L_iff hmk]
    exact hL
  · intro hL
    exact ⟨n, x, y, z, rfl, rfl, rfl, hL⟩

instance ex715Liner : Liner Ex715Pt where
  L := ex715L
  identity := by
    rintro x y ⟨n, x', y', z', rfl, rfl, hxz, hL⟩
    obtain rfl : x' = z' := ofStage_injective n hxz
    exact congrArg (ofStage n) (identity hL)
  refl := by
    intro x y
    obtain ⟨n, x', y', rfl, rfl⟩ := exists_stage_two x y
    exact ⟨⟨n, x', x', y', rfl, rfl, rfl, refl_left x' y'⟩,
      ⟨n, x', y', y', rfl, rfl, rfl, refl_right x' y'⟩⟩
  exchange := by
    intro a b x y haxb hayb hxy
    obtain ⟨n, a', b', x', y', rfl, rfl, rfl, rfl⟩ := exists_stage_four a b x y
    rw [ex715L_ofStage_iff] at haxb hayb
    have hxy' : x' ≠ y' := fun h => hxy (congrArg (ofStage n) h)
    obtain ⟨h1, h2⟩ := exchange haxb hayb hxy'
    exact ⟨(ex715L_ofStage_iff n _ _ _).mpr h1, (ex715L_ofStage_iff n _ _ _).mpr h2⟩

/-! ## Part 3: Claims 7.1.6–7.1.8 and Main Properties -/

/-- Stage-0 point typed as `(stage 0).Pt` so `rw [embed_refl]` / `rw [embed_succ]` match cleanly. -/
def pt0 (k : Fin 5) (m : ℕ) : (stage 0).Pt := (k, m)

/-- Claim 7.1.6 (inductive invariant): at every stage `n`, `A₀` and `A₁` are disjoint lines
    containing the embedded basepoints of `I_0` and `I_1`. -/
lemma stage_A_props (n : ℕ) :
    IsLine (stage n).A₀ ∧ IsLine (stage n).A₁ ∧ Disjoint (stage n).A₀ (stage n).A₁ ∧
    embed 0 (Nat.zero_le n) (pt0 0 0) ∈ (stage n).A₀ ∧
    embed 0 (Nat.zero_le n) (pt0 0 1) ∈ (stage n).A₀ ∧
    embed 0 (Nat.zero_le n) (pt0 1 0) ∈ (stage n).A₁ ∧
    embed 0 (Nat.zero_le n) (pt0 1 1) ∈ (stage n).A₁ := by
  induction n with
  | zero =>
    refine ⟨isLine_initLine 0, isLine_initLine 1, disjoint_initLine (by decide), ?_, ?_, ?_, ?_⟩
    · rw [embed_refl]; rfl
    · rw [embed_refl]; rfl
    · rw [embed_refl]; rfl
    · rw [embed_refl]; rfl
  | succ n ih =>
    obtain ⟨hA₀, hA₁, hdisj, h00, h01, h10, h11⟩ := ih
    refine ⟨isLine_extLine hA₀, isLine_extLine hA₁, ?_, ?_, ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun u hu₀ hu₁ => ?_
      rcases u with x | p
      · exact Set.disjoint_left.mp hdisj hu₀ hu₁
      · obtain ⟨A, B, hp, _, _, _, hne⟩ := p.2
        change (stage n).A₀ ∈ p.1 at hu₀
        change (stage n).A₁ ∈ p.1 at hu₁
        rw [hp, Sym2.mem_iff] at hu₀ hu₁
        rcases hu₀ with h0 | h0 <;> rcases hu₁ with h1 | h1
        · exact Set.disjoint_left.mp hdisj h00 ((h0.trans h1.symm) ▸ h00)
        · exact hne (hp.trans (by rw [h0, h1]))
        · exact hne (hp.trans (by rw [h0, h1, Sym2.eq_swap]))
        · exact Set.disjoint_left.mp hdisj h00 ((h0.trans h1.symm) ▸ h00)
    · rw [embed_succ (Nat.zero_le n)]; exact h00
    · rw [embed_succ (Nat.zero_le n)]; exact h01
    · rw [embed_succ (Nat.zero_le n)]; exact h10
    · rw [embed_succ (Nat.zero_le n)]; exact h11

/-- The two distinguished lines `A₀, A₁` in the direct limit `Ex715Pt`. -/
def limA₀ : Set Ex715Pt := line (ofStage 0 (0, 0)) (ofStage 0 (0, 1))
def limA₁ : Set Ex715Pt := line (ofStage 0 (1, 0)) (ofStage 0 (1, 1))

lemma isLine_limA₀ : IsLine limA₀ :=
  ⟨ofStage 0 (pt0 0 0), ofStage 0 (pt0 0 1),
    (fun h => by have h' : ((0 : Fin 5), 0) = (0, 1) := ofStage_injective 0 h; cases h'), rfl⟩

lemma isLine_limA₁ : IsLine limA₁ :=
  ⟨ofStage 0 (pt0 1 0), ofStage 0 (pt0 1 1),
    (fun h => by have h' : ((1 : Fin 5), 0) = (1, 1) := ofStage_injective 0 h; cases h'), rfl⟩

lemma mem_limA₀_ofStage_iff (n : ℕ) (x : (stage n).Pt) :
    ofStage n x ∈ limA₀ ↔ x ∈ (stage n).A₀ := by
  obtain ⟨hA₀, _, _, h00, h01, _, _⟩ := stage_A_props n
  have hne : embed 0 (Nat.zero_le n) (0, 0) ≠ embed 0 (Nat.zero_le n) (0, 1) :=
    fun h => by cases embed_injective (Nat.zero_le n) h
  have hline : line (embed 0 (Nat.zero_le n) (0, 0)) (embed 0 (Nat.zero_le n) (0, 1)) =
      (stage n).A₀ := hA₀.line_eq h00 h01 hne
  change ex715L (ofStage 0 (0, 0)) (ofStage n x) (ofStage 0 (0, 1)) ↔ _
  rw [← ofStage_embed (Nat.zero_le n) (0, 0), ← ofStage_embed (Nat.zero_le n) (0, 1),
    ex715L_ofStage_iff]
  exact hline ▸ Iff.rfl

lemma mem_limA₁_ofStage_iff (n : ℕ) (x : (stage n).Pt) :
    ofStage n x ∈ limA₁ ↔ x ∈ (stage n).A₁ := by
  obtain ⟨_, hA₁, _, _, _, h10, h11⟩ := stage_A_props n
  have hne : embed 0 (Nat.zero_le n) (1, 0) ≠ embed 0 (Nat.zero_le n) (1, 1) :=
    fun h => by cases embed_injective (Nat.zero_le n) h
  have hline : line (embed 0 (Nat.zero_le n) (1, 0)) (embed 0 (Nat.zero_le n) (1, 1)) =
      (stage n).A₁ := hA₁.line_eq h10 h11 hne
  change ex715L (ofStage 0 (1, 0)) (ofStage n x) (ofStage 0 (1, 1)) ↔ _
  rw [← ofStage_embed (Nat.zero_le n) (1, 0), ← ofStage_embed (Nat.zero_le n) (1, 1),
    ex715L_ofStage_iff]
  exact hline ▸ Iff.rfl

/-- Claim 7.1.6 (limit form): `limA₀` and `limA₁` are disjoint lines in `Ex715Pt`. -/
lemma disjoint_limA₀_limA₁ : Disjoint limA₀ limA₁ := by
  refine Set.disjoint_left.mpr fun u hu₀ hu₁ => ?_
  obtain ⟨n, x, rfl⟩ : ∃ n x, u = ofStage n x :=
    Quotient.inductionOn u fun ⟨n, x⟩ => ⟨n, x, rfl⟩
  rw [mem_limA₀_ofStage_iff] at hu₀
  rw [mem_limA₁_ofStage_iff] at hu₁
  exact Set.disjoint_left.mp (stage_A_props n).2.2.1 hu₀ hu₁

/-- Claim 7.1.7: Any two lines in `Ex715Pt` either intersect or form the pair `{limA₀, limA₁}`. -/
lemma inter_or_eq_pair {L₁ L₂ : Set Ex715Pt} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) :
    (L₁ ∩ L₂).Nonempty ∨ s(L₁, L₂) = s(limA₀, limA₁) := by
  obtain ⟨a, b, hab, rfl⟩ := hL₁
  obtain ⟨c, d, hcd, rfl⟩ := hL₂
  obtain ⟨n, a', b', c', d', rfl, rfl, rfl, rfl⟩ := exists_stage_four a b c d
  have hab' : a' ≠ b' := fun h => hab (congrArg (ofStage n) h)
  have hcd' : c' ≠ d' := fun h => hcd (congrArg (ofStage n) h)
  set C₁ : Set (stage n).Pt := line a' b'
  set C₂ : Set (stage n).Pt := line c' d'
  by_cases hInt : (C₁ ∩ C₂).Nonempty
  · left
    obtain ⟨z', hz₁, hz₂⟩ := hInt
    exact ⟨ofStage n z', (ex715L_ofStage_iff n a' z' b').mpr hz₁,
      (ex715L_ofStage_iff n c' z' d').mpr hz₂⟩
  · have hdisj : Disjoint C₁ C₂ :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hInt)
    by_cases hpair : s(C₁, C₂) = s((stage n).A₀, (stage n).A₁)
    · right
      have hline_eq_A₀ : ∀ {u v : (stage n).Pt}, u ≠ v → line u v = (stage n).A₀ →
          line (ofStage n u) (ofStage n v) = limA₀ := by
        intro u v huv hEq
        exact isLine_limA₀.line_eq
          ((mem_limA₀_ofStage_iff n u).mpr (hEq ▸ refl_left u v))
          ((mem_limA₀_ofStage_iff n v).mpr (hEq ▸ refl_right u v))
          (fun h => huv (ofStage_injective n h))
      have hline_eq_A₁ : ∀ {u v : (stage n).Pt}, u ≠ v → line u v = (stage n).A₁ →
          line (ofStage n u) (ofStage n v) = limA₁ := by
        intro u v huv hEq
        exact isLine_limA₁.line_eq
          ((mem_limA₁_ofStage_iff n u).mpr (hEq ▸ refl_left u v))
          ((mem_limA₁_ofStage_iff n v).mpr (hEq ▸ refl_right u v))
          (fun h => huv (ofStage_injective n h))
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hline_eq_A₀ hab' h1, hline_eq_A₁ hcd' h2]
      · rw [hline_eq_A₁ hab' h1, hline_eq_A₀ hcd' h2, Sym2.eq_swap]
    · left
      let p : DisjPair (stage n).Pt (stage n).A₀ (stage n).A₁ :=
        ⟨s(C₁, C₂), C₁, C₂, rfl, ⟨a', b', hab', rfl⟩, ⟨c', d', hcd', rfl⟩, hdisj, hpair⟩
      have hstep : ∀ x : (stage n).Pt, ofStage n x = ofStage (n + 1) (Sum.inl x) := fun x => by
        rw [← ofStage_embed (Nat.le_succ n) x, embed_succ le_rfl, embed_refl]
      refine ⟨ofStage (n + 1) (Sum.inr p), ?_, ?_⟩
      · rw [hstep a', hstep b']
        exact (ex715L_ofStage_iff (n + 1) _ _ _).mpr
          (Or.inr (Or.inr ⟨fun h => hab' (Sum.inl.inj h), C₁, ⟨a', b', hab', rfl⟩,
            refl_left a' b', Sym2.mem_mk_left C₁ C₂, refl_right a' b'⟩))
      · rw [hstep c', hstep d']
        exact (ex715L_ofStage_iff (n + 1) _ _ _).mpr
          (Or.inr (Or.inr ⟨fun h => hcd' (Sum.inl.inj h), C₂, ⟨c', d', hcd', rfl⟩,
            refl_left c' d', Sym2.mem_mk_right C₁ C₂, refl_right c' d'⟩))

/-! ### Uniqueness of Disjoint Lines, `ℵ₀`-Longness, Rank 3, Proclus, and Non-Para-Playfair -/

/-- Any two lines disjoint from a given line `L` must be equal. -/
lemma eq_of_disjoint_of_disjoint {L M₁ M₂ : Set Ex715Pt}
    (hL : IsLine L) (hM₁ : IsLine M₁) (hM₂ : IsLine M₂)
    (h1 : Disjoint M₁ L) (h2 : Disjoint M₂ L) : M₁ = M₂ := by
  have hp1 : s(M₁, L) = s(limA₀, limA₁) :=
    (inter_or_eq_pair hM₁ hL).resolve_left (by rwa [Set.not_nonempty_iff_eq_empty,
    ← Set.disjoint_iff_inter_eq_empty])
  have hp2 : s(M₂, L) = s(limA₀, limA₁) :=
    (inter_or_eq_pair hM₂ hL).resolve_left (by rwa [Set.not_nonempty_iff_eq_empty,
    ← Set.disjoint_iff_inter_eq_empty])
  rcases Sym2.eq_iff.mp (hp1.trans hp2.symm) with ⟨h, _⟩ | ⟨hM₁L, _⟩
  · exact h
  · obtain ⟨x, y, _, rfl⟩ := hM₁
    rw [← hM₁L] at h1
    exact (Set.disjoint_left.mp h1 (refl_left x y) (refl_left x y)).elim

/-- Every line in `Ex715Pt` is infinite (`IsLong Ex715Pt ℵ₀`). -/
theorem isLong_aleph0_ex715 : IsLong Ex715Pt ℵ₀ := by
  intro L hL
  have hmk_A₀ : ℵ₀ ≤ #limA₀ := by
    rw [← Cardinal.mk_nat]
    refine Cardinal.mk_le_of_injective (f := fun m : ℕ =>
      (⟨ofStage 0 (pt0 0 m), (mem_limA₀_ofStage_iff 0 (pt0 0 m)).mpr rfl⟩ : ↥limA₀))
      fun m₁ m₂ h => ?_
    have h' : ((0 : Fin 5), m₁) = (0, m₂) := ofStage_injective 0 (congrArg Subtype.val h)
    exact (Prod.mk.inj h').2
  have hmk_A₁ : ℵ₀ ≤ #limA₁ := by
    rw [← Cardinal.mk_nat]
    refine Cardinal.mk_le_of_injective (f := fun m : ℕ =>
      (⟨ofStage 0 (pt0 1 m), (mem_limA₁_ofStage_iff 0 (pt0 1 m)).mpr rfl⟩ : ↥limA₁))
      fun m₁ m₂ h => ?_
    have h' : ((1 : Fin 5), m₁) = (1, m₂) := ofStage_injective 0 (congrArg Subtype.val h)
    exact (Prod.mk.inj h').2
  by_cases h0 : L = limA₀
  · exact h0 ▸ hmk_A₀
  by_cases h1 : L = limA₁
  · exact h1 ▸ hmk_A₁
  -- `L` is distinct from both `limA₀` and `limA₁`, so it meets each in at most one point.
  have hsub0 : (limA₀ ∩ L).Subsingleton := fun x hx y hy => by
    by_contra hxy
    exact h0 ((hL.line_eq hx.2 hy.2 hxy).symm.trans (isLine_limA₀.line_eq hx.1 hy.1 hxy))
  have hsub1 : (limA₁ ∩ L).Subsingleton := fun x hx y hy => by
    by_contra hxy
    exact h1 ((hL.line_eq hx.2 hy.2 hxy).symm.trans (isLine_limA₁.line_eq hx.1 hy.1 hxy))
  -- Pick `p ∈ limA₀ \ L`.
  have hp_ex : ∃ p ∈ limA₀, p ∉ L := by
    by_contra hall
    push Not at hall
    have hle : #limA₀ ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr fun x hx y hy =>
        hsub0 ⟨hx, hall x hx⟩ ⟨hy, hall y hy⟩
    exact not_lt_of_ge (le_trans hmk_A₀ hle) (Cardinal.one_lt_aleph0)
  obtain ⟨p, hp0, hpL⟩ := hp_ex
  -- For every `q ∈ limA₁ \ L`, `line p q` is distinct from `limA₀, limA₁`, hence meets `L`.
  have hmeet : ∀ q : ↥(limA₁ \ L), ∃ z ∈ L, z ∈ line p q.1 := by
    intro ⟨q, hq1, hqL⟩
    have hpq : p ≠ q := fun h => Set.disjoint_left.mp disjoint_limA₀_limA₁ hp0 (h ▸ hq1)
    have hline : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
    have hne0 : line p q ≠ limA₀ := fun h =>
      Set.disjoint_left.mp disjoint_limA₀_limA₁ (h ▸ refl_right p q) hq1
    have hne1 : line p q ≠ limA₁ := fun h =>
      Set.disjoint_left.mp disjoint_limA₀_limA₁ hp0 (h ▸ refl_left p q)
    have hpair_ne : s(line p q, L) ≠ s(limA₀, limA₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne0 h
      · exact hne1 h
    obtain ⟨z, hz1, hz2⟩ := (inter_or_eq_pair hline hL).resolve_right hpair_ne
    exact ⟨z, hz2, hz1⟩
  choose f hfL hfline using hmeet
  have hfinj : Function.Injective (fun q : ↥(limA₁ \ L) => (⟨f q, hfL q⟩ : ↥L)) := by
    rintro ⟨q₁, hq₁1, hq₁L⟩ ⟨q₂, hq₂1, hq₂L⟩ heq
    have hfeq : f ⟨q₁, hq₁1, hq₁L⟩ = f ⟨q₂, hq₂1, hq₂L⟩ := congrArg Subtype.val heq
    set z := f ⟨q₁, hq₁1, hq₁L⟩
    have hzL : z ∈ L := hfL ⟨q₁, hq₁1, hq₁L⟩
    have hpz : p ≠ z := fun h => hpL (h ▸ hzL)
    have hpq₁ : p ≠ q₁ := fun h => Set.disjoint_left.mp disjoint_limA₀_limA₁ hp0 (h ▸ hq₁1)
    have hpq₂ : p ≠ q₂ := fun h => Set.disjoint_left.mp disjoint_limA₀_limA₁ hp0 (h ▸ hq₂1)
    have hline_eq : line p q₁ = line p q₂ :=
      (line_eq_of_mem (refl_left p q₁) (hfline ⟨q₁, hq₁1, hq₁L⟩) hpz).symm.trans <|
        (congrArg (line p) hfeq).trans <|
          line_eq_of_mem (refl_left p q₂) (hfline ⟨q₂, hq₂1, hq₂L⟩) (hfeq ▸ hpz)
    have hq₂_in : q₂ ∈ line p q₁ := hline_eq ▸ refl_right p q₂
    apply Subtype.ext
    by_contra hq12
    have hline_A₁ : line p q₁ = limA₁ :=
      (line_eq_of_mem (refl_right p q₁) hq₂_in hq12).symm.trans
        (isLine_limA₁.line_eq hq₁1 hq₂1 hq12)
    exact Set.disjoint_left.mp disjoint_limA₀_limA₁ hp0 (hline_A₁ ▸ refl_left p q₁)
  have hdiff_inf : ℵ₀ ≤ #(↥(limA₁ \ L)) := by
    have hle : #limA₁ ≤ #(↥(limA₁ \ L)) + #(↥(limA₁ ∩ L)) := by
      have hunion : limA₁ ⊆ (limA₁ \ L) ∪ (limA₁ ∩ L) := fun x hx =>
        (em (x ∈ L)).elim (fun h => Or.inr ⟨hx, h⟩) (fun h => Or.inl ⟨hx, h⟩)
      exact (Cardinal.mk_le_mk_of_subset hunion).trans (Cardinal.mk_union_le _ _)
    have hfin : #(↥(limA₁ ∩ L)) < ℵ₀ :=
      lt_of_le_of_lt (Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub1) Cardinal.one_lt_aleph0
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (hmk_A₁.trans hle) (Cardinal.add_lt_aleph0 hlt hfin)
  exact hdiff_inf.trans (Cardinal.mk_le_of_injective hfinj)

/-- Three non-collinear points generate the whole liner `Ex715Pt`. -/
lemma flatHull_three_eq_univ :
    flatHull ({ofStage 0 (pt0 0 0), ofStage 0 (pt0 0 1), ofStage 0 (pt0 1 0)} : Set Ex715Pt) =
      Set.univ := by
  set a₀ := ofStage 0 (pt0 0 0)
  set a₁ := ofStage 0 (pt0 0 1)
  set b₀ := ofStage 0 (pt0 1 0)
  set c := ofStage 0 (pt0 2 0)
  set F := flatHull ({a₀, a₁, b₀} : Set Ex715Pt)
  have hF : IsFlat F := isFlat_flatHull _
  have ha₀ : a₀ ∈ F := subset_flatHull _ (Or.inl rfl)
  have ha₁ : a₁ ∈ F := subset_flatHull _ (Or.inr (Or.inl rfl))
  have hb₀ : b₀ ∈ F := subset_flatHull _ (Or.inr (Or.inr rfl))
  have hA₀_sub : limA₀ ⊆ F := fun x hx => hF a₀ ha₀ a₁ ha₁ hx
  have hb₀1 : b₀ ∈ limA₁ := (mem_limA₁_ofStage_iff 0 (pt0 1 0)).mpr rfl
  have hc0 : c ∉ limA₀ := by
    rw [mem_limA₀_ofStage_iff]; intro h; change (2 : Fin 5) = 0 at h; cases h
  have hc1 : c ∉ limA₁ := by
    rw [mem_limA₁_ofStage_iff]; intro h; change (2 : Fin 5) = 1 at h; cases h
  have hnot_A₁_mem : ∀ z : Ex715Pt, z ∉ limA₁ → z ∈ F := by
    intro z hz1
    have hbz : b₀ ≠ z := fun h => hz1 (h ▸ hb₀1)
    have hne1 : line b₀ z ≠ limA₁ := fun h => hz1 (h ▸ refl_right b₀ z)
    have hne0 : line b₀ z ≠ limA₀ := fun h =>
      Set.disjoint_left.mp disjoint_limA₀_limA₁ (h ▸ refl_left b₀ z) hb₀1
    have hpair : s(line b₀ z, limA₀) ≠ s(limA₀, limA₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne0 h
      · exact hne1 h
    obtain ⟨w, hwL, hw0⟩ := (inter_or_eq_pair ⟨b₀, z, hbz, rfl⟩ isLine_limA₀).resolve_right hpair
    have hbw : b₀ ≠ w := fun h => Set.disjoint_left.mp disjoint_limA₀_limA₁ (h ▸ hw0) hb₀1
    have hz_in : z ∈ line b₀ w := mem_line_right_of_mem hwL hbw
    exact hF b₀ hb₀ w (hA₀_sub hw0) hz_in
  have hcF : c ∈ F := hnot_A₁_mem c hc1
  refine Set.eq_univ_iff_forall.mpr fun z => ?_
  by_cases hz1 : z ∈ limA₁
  · have hcz : c ≠ z := fun h => hc1 (h ▸ hz1)
    have hne0 : line c z ≠ limA₀ := fun h => hc0 (h ▸ refl_left c z)
    have hne1 : line c z ≠ limA₁ := fun h => hc1 (h ▸ refl_left c z)
    have hpair : s(line c z, limA₀) ≠ s(limA₀, limA₁) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
      · exact hne0 h
      · exact hne1 h
    obtain ⟨w, hwL, hw0⟩ := (inter_or_eq_pair ⟨c, z, hcz, rfl⟩ isLine_limA₀).resolve_right hpair
    have hcw : c ≠ w := fun h => hc0 (h ▸ hw0)
    have hz_in : z ∈ line c w := mem_line_right_of_mem hwL hcw
    exact hF c hcF w (hA₀_sub hw0) hz_in
  · exact hnot_A₁_mem z hz1

/-- `Ex715Pt` is a Proclus liner. -/
theorem isProclus_ex715 : IsProclus Ex715Pt := by
  intro P L _ hL _ x _ M₁ hM₁ M₂ hM₂
  rcases hM₁ with ⟨hM₁_line, -, h1⟩
  rcases hM₂ with ⟨hM₂_line, -, h2⟩
  exact eq_of_disjoint_of_disjoint hL hM₁_line hM₂_line
    (Set.disjoint_left.mpr fun _ ha => (h1 ha).2)
    (Set.disjoint_left.mpr fun _ ha => (h2 ha).2)

/-- `Set.univ` is a plane in `Ex715Pt` (rank 3). -/
theorem isPlane_univ_ex715 : IsPlane (Set.univ : Set Ex715Pt) := by
  refine ⟨isFlat_univ, le_antisymm ?_ ?_⟩
  · rw [← flatHull_three_eq_univ, rank_flatHull]
    exact (rank_le_mk _).trans (mk_triple_le_three _ _ _)
  · by_contra hlt
    push Not at hlt
    rcases exists_set_mk_eq_rank (Set.univ : Set Ex715Pt) with ⟨S, hS, hSmk⟩
    rw [← hSmk] at hlt
    set a₀ := ofStage 0 (pt0 0 0)
    set a₁ := ofStage 0 (pt0 0 1)
    set b₀ := ofStage 0 (pt0 1 0)
    have ha01 : a₀ ≠ a₁ := fun h => by
      have h' : ((0 : Fin 5), 0) = (0, 1) := ofStage_injective 0 h; cases h'
    by_cases h2 : #S < 2
    · have hsub : S.Subsingleton :=
        Cardinal.mk_le_one_iff_set_subsingleton.mp <| by
          simpa only [Nat.cast_one] using
            cardinal_le_nat_of_lt_succ (k := 1) (by norm_num; exact h2)
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [flatHull_empty] at hS; exact hS (mem_univ a₀)
      · have hSing : S = {x} := Set.ext fun u => ⟨fun hu => hsub hu hx, fun hu => hu ▸ hx⟩
        rw [hSing, flatHull_singleton] at hS
        exact ha01 ((hS (mem_univ a₀)).trans (hS (mem_univ a₁)).symm)
    · push Not at h2
      rcases exists_pair_eq_of_two_le_mk_lt_three h2 hlt with ⟨x, y, hxy, rfl⟩
      rw [flatHull_pair] at hS
      have hEq : line x y = limA₀ :=
        (line_eq_of_mem (hS (mem_univ a₀)) (hS (mem_univ a₁)) ha01).symm
      have hb₀0 : b₀ ∈ limA₀ := hEq ▸ hS (mem_univ b₀)
      have hb₀1 : b₀ ∈ limA₁ := (mem_limA₁_ofStage_iff 0 (pt0 1 0)).mpr rfl
      exact Set.disjoint_left.mp disjoint_limA₀_limA₁ hb₀0 hb₀1

/-- `Ex715Pt` is NOT para-Playfair: `limA₀` and `limA₁` are disjoint lines in the plane
    `Set.univ`, yet through `c = ofStage 0 (pt0 2 0)` every line meets `limA₀`. -/
theorem not_isParaPlayfair_ex715 : ¬ IsParaPlayfair Ex715Pt := by
  intro hPP
  set c := ofStage 0 (pt0 2 0)
  have hc0 : c ∉ limA₀ := by
    rw [mem_limA₀_ofStage_iff]; intro h; change (2 : Fin 5) = 0 at h; cases h
  have hc1 : c ∉ limA₁ := by
    rw [mem_limA₁_ofStage_iff]; intro h; change (2 : Fin 5) = 1 at h; cases h
  obtain ⟨M, hM_par, _⟩ := hPP Set.univ limA₀ limA₁ isPlane_univ_ex715
    isLine_limA₀ isLine_limA₁ (subset_univ _) (subset_univ _)
    disjoint_limA₀_limA₁ c ⟨mem_univ c, hc0⟩
  rcases hM_par with ⟨hM, hcM, hsub⟩
  have hdisj : Disjoint M limA₀ := Set.disjoint_left.mpr fun _ ha => (hsub ha).2
  have hEq : M = limA₁ := eq_of_disjoint_of_disjoint isLine_limA₀ hM isLine_limA₁ hdisj
    disjoint_limA₀_limA₁.symm
  exact hc1 (hEq ▸ hcM)
end Liner.Example715
