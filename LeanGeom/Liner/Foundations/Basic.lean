import Mathlib.SetTheory.Cardinal.Basic

/-!
# Basic Liner Theory (§1.1–1.2)

Definition of a `Liner` via its ternary line relation `L`, subliners, lines (`line`, `IsLine`),
line-finiteness, `κ`-long liners, concurrency, collinearity, and constructors from line families
(`ofLineFamily`) and weak exchange (`ofWeakExchange`).
-/

open Set Cardinal

universe u

/-- Definition 1.1.1: A line relation (liner structure) on a type `X`. -/
class Liner (X : Type u) where
  L : X → X → X → Prop
  /-- (IL) Identity -/
  identity : ∀ {x y : X}, L x y x → x = y
  /-- (RL) Reflexivity -/
  refl : ∀ x y : X, L x x y ∧ L x y y
  /-- (EL) Exchange -/
  exchange : ∀ {a b x y : X}, L a x b → L a y b → x ≠ y → L x a y ∧ L x b y

namespace Liner

variable {X : Type u} [Liner X]

lemma refl_left (x y : X) : L x x y := (refl x y).1
lemma refl_right (x y : X) : L x y y := (refl x y).2

/-- Proposition 1.1.3: For pairwise distinct points `x, y, z`, `L x y z` implies all
    other permutations of `x, y, z` are in `L`. -/
lemma perm_of_distinct {x y z : X} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : L x y z) :
    L x z y ∧ L y x z ∧ L y z x ∧ L z x y ∧ L z y x := by
  have hxzy : L x z y := (exchange (refl_left x z) h hxy).2
  have hyxz : L y x z := (exchange h (refl_right x z) hyz).1
  have hyzx : L y z x := (exchange h (refl_left x z) hxy.symm).2
  have hzxy : L z x y := (exchange (refl_right x z) h hyz.symm).1
  have hzyx : L z y x := (exchange (refl_right y z) hyxz hxz.symm).1
  exact ⟨hxzy, hyxz, hyzx, hzxy, hzyx⟩

/-- Corollary 1.1.5: Symmetry of the outer arguments of `L`. -/
lemma symm_iff (x y z : X) : L x y z ↔ L z y x := by
  suffices ∀ a b c : X, L a b c → L c b a from ⟨this x y z, this z y x⟩
  intro a b c h
  by_cases hac : a = c
  · subst hac
    have hab : a = b := identity h
    subst hab
    exact refl_left a a
  · by_cases hba : b = a
    · subst hba; exact refl_right c b
    · by_cases hbc : b = c
      · subst hbc; exact refl_left b a
      · exact (perm_of_distinct (Ne.symm hba) hac hbc h).2.2.2.2

/-- Exercise 1.1.4: `(IL)`, `(RL)`, and weak exchange `(EL')` suffice to define a `Liner`. -/
@[instance_reducible]
def ofWeakExchange {Y : Type u} (L : Y → Y → Y → Prop)
    (hIL : ∀ {x y : Y}, L x y x → x = y)
    (hRL : ∀ x y : Y, L x x y ∧ L x y y)
    (hEL' : ∀ {a b x y : Y}, L a x b → L a y b → x ≠ y → L x a y) : Liner Y where
  L := L
  identity := hIL
  refl := hRL
  exchange {a b x y} h1 h2 hne := by
    refine ⟨hEL' h1 h2 hne, ?_⟩
    by_cases hbx : b = x
    · subst hbx; exact (hRL b y).1
    by_cases hby : b = y
    · subst hby; exact (hRL x b).2
    have hba : b ≠ a := by
      rintro rfl
      exact hne ((hIL h1).symm.trans (hIL h2))
    have hxab : L x a b := hEL' h1 (hRL a b).2 (Ne.symm hbx)
    have hyab : L y a b := hEL' h2 (hRL a b).2 (Ne.symm hby)
    have hbxa : L b x a := hEL' (hRL x b).2 hxab hba
    have hbya : L b y a := hEL' (hRL y b).2 hyab hba
    exact hEL' hbxa hbya hne

/-- Exercise 1.1.6 & Definition 1.1.8: Subliner induced on a subset `Y ⊆ X`. -/
instance instSubliner (Y : Set X) : Liner Y where
  L x y z := L x.1 y.1 z.1
  identity h := Subtype.ext (identity h)
  refl x y := refl x.1 y.1
  exchange h1 h2 hne := exchange h1 h2 (fun h => hne (Subtype.ext h))

/-! ## 1.2. Lines in liners -/

/-- Definition 1.2.1: The `L`-line passing through `a` and `b`. -/
def line (a b : X) : Set X := {x : X | L a x b}

/-- Theorem 1.2.2 (1): `line x x = {x}`. -/
theorem line_self (x : X) : line x x = {x} := by
  ext y
  simp only [line, mem_ofPred_eq, mem_singleton_iff]
  exact ⟨fun h => (identity h).symm, fun h => h ▸ refl_left x x⟩

/-- Theorem 1.2.2 (2a): `{x, y} ⊆ line x y`. -/
theorem pair_subset_line (x y : X) : ({x, y} : Set X) ⊆ line x y := by
  intro z hz
  rcases hz with rfl | rfl
  · exact refl_left z y
  · exact refl_right x z

/-- Theorem 1.2.2 (2b): `line x y = line y x`. -/
theorem line_comm (x y : X) : line x y = line y x := by
  ext z
  exact symm_iff x z y

/-- Helper lemma for Theorem 1.2.2 (3). -/
lemma line_subset_of_mem {x y u v : X} (hu : u ∈ line x y) (hv : v ∈ line x y)
    (huv : u ≠ v) : line x y ⊆ line u v := by
  intro z hz
  by_cases hzu : z = u
  · subst hzu; exact refl_left z v
  by_cases hzv : z = v
  · subst hzv; exact refl_right u z
  have hxy : x ≠ y := by
    rintro rfl
    rw [line_self] at hu hv
    exact huv (hu.trans hv.symm)
  have huyz : L u y z := (exchange hu hz (Ne.symm hzu)).2
  by_cases huy : u = y
  · subst huy
    have hvuz : L v u z := (exchange hv hz (Ne.symm hzv)).2
    have hvu : v ≠ u := huv.symm
    exact (perm_of_distinct hvu (Ne.symm hzv) (Ne.symm hzu) hvuz).2.2.1
  · have hluzy : L u z y := (exchange (refl_left u z) huyz huy).2
    have hluyv : L u y v := (exchange hu hv huv).2
    have hluvy : L u v y := by
      by_cases hyv : y = v
      · subst hyv; exact hluyv
      · exact (perm_of_distinct huy huv hyv hluyv).1
    have hlvuz : L v u z := (exchange hluvy hluzy (Ne.symm hzv)).1
    exact (perm_of_distinct huv.symm (Ne.symm hzv) (Ne.symm hzu) hlvuz).2.2.1

/-- Theorem 1.2.2 (3): Any two distinct points on a line determine the same line. -/
theorem line_eq_of_mem {x y u v : X} (hu : u ∈ line x y) (hv : v ∈ line x y)
    (huv : u ≠ v) : line u v = line x y := by
  have hsub : line x y ⊆ line u v := line_subset_of_mem hu hv huv
  have hxy : x ≠ y := by
    rintro rfl
    rw [line_self] at hu hv
    exact huv (hu.trans hv.symm)
  have hx : x ∈ line u v := hsub (pair_subset_line x y (Or.inl rfl))
  have hy : y ∈ line u v := hsub (pair_subset_line x y (Or.inr rfl))
  exact Subset.antisymm (line_subset_of_mem hx hy hxy) hsub

/-- Definition 1.2.3: A subset `S` is a line if `S = line x y` for some `x ≠ y`. -/
def IsLine (S : Set X) : Prop :=
  ∃ x y : X, x ≠ y ∧ S = line x y

/-- Definition 1.2.4: A liner is line-finite if every line is finite. -/
def LineFinite (X : Type u) [Liner X] : Prop :=
  ∀ S : Set X, IsLine S → S.Finite

/-- Definition 1.2.6: A liner is `κ`-long if every line has cardinality at least `κ`. -/
def IsLong (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ S : Set X, IsLine S → κ ≤ #S

/-- Definition 1.2.8: Two lines are concurrent if their intersection is a singleton. -/
def Concurrent (S T : Set X) : Prop :=
  IsLine S ∧ IsLine T ∧ ∃! x : X, x ∈ S ∩ T

/-- Definition 1.2.9: A set of points is collinear if it is contained in some line. -/
def Collinear (s : Set X) : Prop :=
  ∃ S : Set X, IsLine S ∧ s ⊆ S

/-- Theorem 1.2.10 (Forward direction): The family of lines satisfies (L1), (L2), and (L3). -/
theorem lines_axioms :
    (∀ x y : X, x ≠ y → ∃! S : Set X, IsLine S ∧ x ∈ S ∧ y ∈ S) ∧
    (∀ S : Set X, IsLine S → ∃ x y : X, x ≠ y ∧ x ∈ S ∧ y ∈ S) ∧
    (∀ x y z : X, L x y z ↔
      (x = z → y = x) ∧ (x ≠ z → ∃ S : Set X, IsLine S ∧ x ∈ S ∧ y ∈ S ∧ z ∈ S)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    refine ⟨line x y, ⟨⟨x, y, hxy, rfl⟩, refl_left x y, refl_right x y⟩, ?_⟩
    rintro S ⟨⟨a, b, _, rfl⟩, hx, hy⟩
    exact (line_eq_of_mem hx hy hxy).symm
  · rintro S ⟨x, y, hxy, rfl⟩
    exact ⟨x, y, hxy, refl_left x y, refl_right x y⟩
  · intro x y z
    constructor
    · intro h
      refine ⟨fun hxz => hxz ▸ (identity (hxz ▸ h)).symm, fun hxz => ?_⟩
      exact ⟨line x z, ⟨x, z, hxz, rfl⟩, refl_left x z, h, refl_right x z⟩
    · rintro ⟨h1, h2⟩
      by_cases hxz : x = z
      · subst hxz; rw [h1 rfl]; exact refl_left x x
      · rcases h2 hxz with ⟨S, ⟨a, b, _, rfl⟩, hx, hy, hz⟩
        have hS : line x z = line a b := line_eq_of_mem hx hz hxz
        rw [← hS] at hy
        exact hy

/-- Theorem 1.2.10 (Converse): A family of subsets `ℒ` satisfying (L1) and (L2)
    defines a `Liner` structure whose lines are precisely `ℒ`. -/
@[instance_reducible]
def ofLineFamily {Y : Type u} (ℒ : Set (Set Y))
    (hL1 : ∀ x y : Y, x ≠ y → ∃! S ∈ ℒ, x ∈ S ∧ y ∈ S)
    (_hL2 : ∀ S ∈ ℒ, ∃ x y : Y, x ≠ y ∧ x ∈ S ∧ y ∈ S) : Liner Y where
  L x y z := (x = z → y = x) ∧ (x ≠ z → ∃ S ∈ ℒ, x ∈ S ∧ y ∈ S ∧ z ∈ S)
  identity h := (h.1 rfl).symm
  refl x y := by
    constructor
    · refine ⟨fun _ => rfl, fun hxy => ?_⟩
      rcases (hL1 x y hxy).exists with ⟨S, hS, hx, hy⟩
      exact ⟨S, hS, hx, hx, hy⟩
    · refine ⟨fun hxy => hxy.symm, fun hxy => ?_⟩
      rcases (hL1 x y hxy).exists with ⟨S, hS, hx, hy⟩
      exact ⟨S, hS, hx, hy, hy⟩
  exchange {a b x y} h1 h2 hxy := by
    have hab : a ≠ b := by
      rintro rfl
      exact hxy ((h1.1 rfl).trans (h2.1 rfl).symm)
    rcases h1.2 hab with ⟨S₁, hS₁, ha₁, hx₁, hb₁⟩
    rcases h2.2 hab with ⟨S₂, hS₂, ha₂, hy₂, hb₂⟩
    have hS : S₁ = S₂ := (hL1 a b hab).unique ⟨hS₁, ha₁, hb₁⟩ ⟨hS₂, ha₂, hb₂⟩
    subst hS
    exact ⟨⟨fun h => (hxy h).elim, fun _ => ⟨S₁, hS₁, hx₁, ha₁, hy₂⟩⟩,
           ⟨fun h => (hxy h).elim, fun _ => ⟨S₁, hS₁, hx₁, hb₁, hy₂⟩⟩⟩

/-- Lemma 1.2.11: In the liner `ofLineFamily ℒ`, every `S ∈ ℒ` equals `line a b` for any
    distinct `a, b ∈ S`. -/
theorem ofLineFamily_line_eq {Y : Type u} (ℒ : Set (Set Y))
    (hL1 : ∀ x y : Y, x ≠ y → ∃! S ∈ ℒ, x ∈ S ∧ y ∈ S)
    (hL2 : ∀ S ∈ ℒ, ∃ x y : Y, x ≠ y ∧ x ∈ S ∧ y ∈ S)
    {S : Set Y} (hS : S ∈ ℒ) {a b : Y} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    @line Y (ofLineFamily ℒ hL1 hL2) a b = S := by
  ext x
  constructor
  · intro hx
    rcases hx.2 hab with ⟨S', hS', ha', hx', hb'⟩
    have hEq : S' = S := (hL1 a b hab).unique ⟨hS', ha', hb'⟩ ⟨hS, ha, hb⟩
    exact hEq ▸ hx'
  · intro hx
    exact ⟨fun h => (hab h).elim, fun _ => ⟨S, hS, ha, hx, hb⟩⟩

/-- Theorem 1.2.10 (Converse, line family): The lines of `ofLineFamily ℒ` are precisely `ℒ`. -/
theorem ofLineFamily_isLine_iff {Y : Type u} (ℒ : Set (Set Y))
    (hL1 : ∀ x y : Y, x ≠ y → ∃! S ∈ ℒ, x ∈ S ∧ y ∈ S)
    (hL2 : ∀ S ∈ ℒ, ∃ x y : Y, x ≠ y ∧ x ∈ S ∧ y ∈ S) (S : Set Y) :
    @IsLine Y (ofLineFamily ℒ hL1 hL2) S ↔ S ∈ ℒ := by
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    rcases (hL1 a b hab).exists with ⟨T, hT, ha, hb⟩
    rwa [ofLineFamily_line_eq ℒ hL1 hL2 hT ha hb hab]
  · intro hS
    rcases hL2 S hS with ⟨a, b, hab, ha, hb⟩
    exact ⟨a, b, hab, (ofLineFamily_line_eq ℒ hL1 hL2 hS ha hb hab).symm⟩

end Liner
