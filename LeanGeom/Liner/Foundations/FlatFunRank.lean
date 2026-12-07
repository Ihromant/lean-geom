import LeanGeom.Liner.Foundations.Independence

/-!
# Ranks of Flat Functions and Relations (§2.6)

Relation operations (`relImage`, `relPreimage`, `relInv`, `relComp`), partial functions and
injections (`IsPartialFun`, `IsPartialInj`), relation rank (`rankRel`), and rank bounds for
flat partial/total functions and injections in ranked liners.
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 2.6. The ranks of flat functions in liners -/

/-- The rank of a relation `R ⊆ X × X`: `‖R‖ := max ‖dom[R]‖ ‖rng[R]‖`. -/
noncomputable def rankRel (R : Set (X × X)) : Cardinal.{u} :=
  max (rank (Prod.fst '' R)) (rank (Prod.snd '' R))

/-- Relation image, preimage, inverse, and composition on `X × X`. -/
def relImage (R : Set (X × X)) (A : Set X) : Set X :=
  {y : X | ∃ x ∈ A, (x, y) ∈ R}

def relPreimage (R : Set (X × X)) (B : Set X) : Set X :=
  {x : X | ∃ y ∈ B, (x, y) ∈ R}

def relInv (R : Set (X × X)) : Set (X × X) :=
  {p : X × X | (p.2, p.1) ∈ R}

def relComp (F G : Set (X × X)) : Set (X × X) :=
  {p : X × X | ∃ z : X, (p.1, z) ∈ G ∧ (z, p.2) ∈ F}

/-- A partial function on `X` (functional relation `F ⊆ X × X`). -/
def IsPartialFun (F : Set (X × X)) : Prop :=
  ∀ x y₁ y₂, (x, y₁) ∈ F → (x, y₂) ∈ F → y₁ = y₂

/-- A partial injection on `X` (`F ∈ ℱℐ_X` when also flat). -/
def IsPartialInj (F : Set (X × X)) : Prop :=
  IsPartialFun F ∧ ∀ x₁ x₂ y, (x₁, y) ∈ F → (x₂, y) ∈ F → x₁ = x₂

lemma rankRel_inv (R : Set (X × X)) : rankRel (relInv R) = rankRel R := by
  have h1 : Prod.fst '' relInv R = Prod.snd '' R := by
    ext y; simp [relInv]
  have h2 : Prod.snd '' relInv R = Prod.fst '' R := by
    ext x; simp [relInv]
  simp [rankRel, h1, h2, max_comm]

/-- Section 2.6: `‖F ∘ G‖ ≤ max ‖F‖ ‖G‖` (subsemigroup property of bounded-rank relations). -/
lemma rankRel_comp_le (F G : Set (X × X)) :
    rankRel (relComp F G) ≤ max (rankRel F) (rankRel G) := by
  have hdom : Prod.fst '' relComp F G ⊆ Prod.fst '' G := by
    rintro x ⟨⟨x', y⟩, ⟨z, hxz, _⟩, rfl⟩
    exact ⟨(x', z), hxz, rfl⟩
  have hrng : Prod.snd '' relComp F G ⊆ Prod.snd '' F := by
    rintro y ⟨⟨x, y'⟩, ⟨z, _, hzy⟩, rfl⟩
    exact ⟨(z, y'), hzy, rfl⟩
  unfold rankRel
  exact max_le
    ((rank_mono hdom).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
    ((rank_mono hrng).trans (le_trans (le_max_right _ _) (le_max_left _ _)))

lemma isFlatRel_inv {R : Set (X × X)} (hR : IsFlatRel R) : IsFlatRel (relInv R) :=
  ⟨hR.2, hR.1⟩

/-- Proposition 2.6.1 (partial flat functions, without requiring `IsFlat A`). -/
theorem rank_relImage_le_of_isFlatPartialFun (hX : IsRanked X) {F : Set (X × X)}
    (hFlat : IsFlatRel F) (hFun : IsPartialFun F) (A : Set X) :
    rank (relImage F A) ≤ rank A := by
  have hEx : HasExchange X := isRanked_iff_hasExchange.mp hX
  rcases exists_maximal_relIndependent ∅ (relImage F A) (empty_subset _) (fun _ h => h.elim) with
    ⟨M, _, hMmax⟩
  have hMcard : #M = rank (relImage F A) :=
    mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hMmax
  have hex : ∀ m : M, ∃ a ∈ A, (a, m.1) ∈ F := fun m => hMmax.1 m.2
  choose g hgA hgF using hex
  have hg_inj : Function.Injective g := by
    intro m₁ m₂ h
    exact Subtype.ext (hFun (g m₁) m₁.1 m₂.1 (hgF m₁) (h ▸ hgF m₂))
  let M' : Set X := range g
  have hM'_sub : M' ⊆ A := by rintro _ ⟨m, rfl⟩; exact hgA m
  have hM'_ind : IsRelIndependent ∅ M' := by
    rintro _ ⟨m, rfl⟩ hmem
    rw [empty_union] at hmem
    have hflat_pre : IsFlat (relPreimage F (flatHull (M \ {m.1}))) :=
      hFlat.2 _ (isFlat_flatHull _)
    have hsub : M' \ {g m} ⊆ relPreimage F (flatHull (M \ {m.1})) := by
      rintro _ ⟨⟨m', rfl⟩, hne⟩
      have hm' : m' ≠ m := fun h => hne (h ▸ rfl)
      exact ⟨m'.1, subset_flatHull _ ⟨m'.2, Subtype.coe_ne_coe.mpr hm'⟩, hgF m'⟩
    rcases flatHull_minimal hflat_pre hsub hmem with ⟨y, hy, hFy⟩
    have hym : y = m.1 := hFun (g m) y m.1 hFy (hgF m)
    have hm_not := hMmax.2.1 m.1 m.2
    rw [empty_union] at hm_not
    exact hm_not (hym ▸ hy)
  rcases exists_maximal_relIndependent ∅ A hM'_sub hM'_ind with ⟨N, hM'N, hNmax⟩
  have hNcard : #N = rank A :=
    mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hNmax
  calc rank (relImage F A) = #M := hMcard.symm
    _ = #M' := (Cardinal.mk_range_eq g hg_inj).symm
    _ ≤ #N := Cardinal.mk_le_mk_of_subset hM'N
    _ = rank A := hNcard

/-- Corollary 2.6.2 (partial flat injections). -/
theorem rank_relImage_eq_of_isFlatPartialInj (hX : IsRanked X) {F : Set (X × X)}
    (hFlat : IsFlatRel F) (hInj : IsPartialInj F) {A : Set X} (hA : A ⊆ Prod.fst '' F) :
    rank (relImage F A) = rank A := by
  apply le_antisymm (rank_relImage_le_of_isFlatPartialFun hX hFlat hInj.1 A)
  have hinv_img : relImage (relInv F) (relImage F A) = A := by
    ext x
    constructor
    · rintro ⟨y, ⟨x', hx', hx'y⟩, hxy⟩
      exact (hInj.2 x x' y hxy hx'y).symm ▸ hx'
    · intro hxA
      rcases hA hxA with ⟨⟨x', y⟩, hxy, rfl⟩
      exact ⟨y, ⟨x', hxA, hxy⟩, hxy⟩
  have h := rank_relImage_le_of_isFlatPartialFun hX (isFlatRel_inv hFlat)
    (fun y x₁ x₂ h₁ h₂ => hInj.2 x₁ x₂ y h₁ h₂) (relImage F A)
  rwa [hinv_img] at h

/-- Corollary 2.6.3: Every flat partial injection in a ranked liner has
    `‖F‖ = ‖dom[F]‖ = ‖rng[F]‖`. -/
theorem rankRel_eq_of_isFlatPartialInj (hX : IsRanked X) {F : Set (X × X)}
    (hFlat : IsFlatRel F) (hInj : IsPartialInj F) :
    rankRel F = rank (Prod.fst '' F) ∧ rankRel F = rank (Prod.snd '' F) := by
  have hrng : relImage F (Prod.fst '' F) = Prod.snd '' F := by
    ext y
    constructor
    · rintro ⟨x, _, hxy⟩; exact ⟨(x, y), hxy, rfl⟩
    · rintro ⟨⟨x, y'⟩, hxy, rfl⟩; exact ⟨x, ⟨(x, y'), hxy, rfl⟩, hxy⟩
  have hEq : rank (Prod.snd '' F) = rank (Prod.fst '' F) := by
    rw [← hrng]
    exact rank_relImage_eq_of_isFlatPartialInj hX hFlat hInj Subset.rfl
  simp [rankRel, hEq]

def funGraph (f : X → X) : Set (X × X) :=
  {p : X × X | p.2 = f p.1}

omit [Liner X] in
lemma relImage_funGraph (f : X → X) (A : Set X) :
    relImage (funGraph f) A = f '' A := by
  ext y
  simp [relImage, funGraph, eq_comm]

lemma isFlatRel_funGraph {f : X → X} (hf : IsFlatFun f) :
    IsFlatRel (funGraph f) := by
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · have hEq : {y : X | ∃ x ∈ A, (x, y) ∈ funGraph f} = f '' A := relImage_funGraph f A
    rw [hEq]
    exact hf.1 A hA
  · have hEq : {x : X | ∃ y ∈ B, (x, y) ∈ funGraph f} = f ⁻¹' B := by
      ext x; simp [funGraph]
    rw [hEq]
    exact hf.2 B hB

/-- Proposition 2.6.1 (total flat function): `‖f '' A‖ ≤ ‖A‖`. -/
theorem rank_image_le_of_isFlatFun (hX : IsRanked X) {f : X → X} (hf : IsFlatFun f)
    (A : Set X) : rank (f '' A) ≤ rank A := by
  rw [← relImage_funGraph f A]
  exact rank_relImage_le_of_isFlatPartialFun hX (isFlatRel_funGraph hf)
    (fun _ _ _ h₁ h₂ => h₁.trans h₂.symm) A

/-- Corollary 2.6.2 (total flat injective function): `‖f '' A‖ = ‖A‖`. -/
theorem rank_image_eq_of_isFlatFun_injective (hX : IsRanked X) {f : X → X}
    (hf : IsFlatFun f) (hinj : Function.Injective f) (A : Set X) :
    rank (f '' A) = rank A := by
  rw [← relImage_funGraph f A]
  have hdom : A ⊆ Prod.fst '' funGraph f := fun x _ => ⟨(x, f x), rfl, rfl⟩
  exact rank_relImage_eq_of_isFlatPartialInj hX (isFlatRel_funGraph hf)
    ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂.symm, fun _ _ _ h₁ h₂ => hinj (h₁.symm.trans h₂)⟩ hdom

end Liner
