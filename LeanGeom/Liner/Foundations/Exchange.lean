import LeanGeom.Liner.Foundations.Morphisms
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Exchange Properties in Liners (§2.1)

The Exchange Property (`HasExchange`) and `κ`-Exchange Property (`HasKExchange`), their
equivalence over all natural numbers (`hasExchange_iff_forall_nat_kExchange`), invariance
under liner isomorphisms (`hasKExchange_iff_of_equiv`), and the universal 2-Exchange
Property (`hasKExchange_two`).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 2.1. Exchange Properties in liners -/

/-- Definition 2.1.1: A liner `X` has the Exchange Property. -/
def HasExchange (X : Type u) [Liner X] : Prop :=
  ∀ (A : Set X), IsFlat A → ∀ x ∉ A, ∀ y ∈ flatHull (insert x A), y ∉ A →
    x ∈ flatHull (insert y A)

/-- Exercise 2.1.3: Equivalent formulation of the Exchange Property for arbitrary sets. -/
lemma flatHull_insert_eq_of_exchange (hX : HasExchange X) (A : Set X) (x y : X)
    (hy : y ∈ flatHull (insert x A)) (hyA : y ∉ flatHull A) :
    flatHull (insert x A) = flatHull (insert y A) := by
  have hxA : x ∉ flatHull A := by
    intro hx
    have : flatHull (insert x A) = flatHull A := by
      rw [← flatHull_insert_flatHull, insert_eq_of_mem hx, flatHull_flatHull]
    rw [this] at hy
    exact hyA hy
  have hy' : y ∈ flatHull (insert x (flatHull A)) := by
    rwa [flatHull_insert_flatHull]
  have hx' : x ∈ flatHull (insert y (flatHull A)) :=
    hX (flatHull A) (isFlat_flatHull A) x hxA y hy' hyA
  rw [flatHull_insert_flatHull] at hx'
  apply Subset.antisymm
  · refine flatHull_minimal (isFlat_flatHull _) ?_
    exact insert_subset hx' ((subset_insert y A).trans (subset_flatHull _))
  · refine flatHull_minimal (isFlat_flatHull _) ?_
    exact insert_subset hy ((subset_insert x A).trans (subset_flatHull _))

/-- Definition 2.1.4: A liner `X` has the `κ`-Exchange Property. -/
def HasKExchange (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∀ (A : Set X), #A < κ → ∀ x y : X,
    y ∈ flatHull (insert x A) → y ∉ flatHull A → x ∈ flatHull (insert y A)

lemma hasKExchange_mono {κ₁ κ₂ : Cardinal.{u}} (h : κ₁ ≤ κ₂) (hX : HasKExchange X κ₂) :
    HasKExchange X κ₁ :=
  fun A hA x y hy hyA => hX A (lt_of_lt_of_le hA h) x y hy hyA

lemma hasKExchange_of_hasExchange (hX : HasExchange X) (κ : Cardinal.{u}) :
    HasKExchange X κ := by
  intro A _ x y hy hyA
  have hEq := flatHull_insert_eq_of_exchange hX A x y hy hyA
  rw [← hEq]
  exact subset_flatHull _ (mem_insert x A)

/-- Exercise 2.1.5: Every liner has the 2-Exchange Property. -/
theorem hasKExchange_two : HasKExchange X 2 := by
  intro A hA x y hy hyA
  have hAsub : A.Subsingleton := by
    rw [← Cardinal.mk_le_one_iff_set_subsingleton]
    have hfin : #A < ℵ₀ :=
      lt_trans hA (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2))
    rcases Cardinal.lt_aleph0.mp hfin with ⟨n, hn⟩
    rw [hn] at hA ⊢
    have hn2 : n < 2 := by exact_mod_cast hA
    exact_mod_cast Nat.le_of_lt_succ hn2
  rcases hAsub.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · rw [insert_empty_eq, flatHull_singleton, mem_singleton_iff] at hy
    subst hy
    exact subset_flatHull _ (mem_insert y ∅)
  · rw [flatHull_singleton, mem_singleton_iff] at hyA
    rw [flatHull_pair] at hy ⊢
    rw [line_eq_of_mem hy (refl_right x a) hyA]
    exact refl_left x a

/-- Proposition 2.1.6: A liner has the Exchange Property iff it has the `n`-Exchange Property
    for every `n : ℕ`. -/
theorem hasExchange_iff_forall_nat_kExchange :
    HasExchange X ↔ ∀ n : ℕ, HasKExchange X (n : Cardinal.{u}) := by
  constructor
  · intro hX n
    exact hasKExchange_of_hasExchange hX n
  · intro h A hA x _ y hy hyA
    rw [mem_flatHull_iff_exists_finset] at hy
    rcases hy with ⟨G, hG, hyG⟩
    classical
    let F : Finset X := G.erase x
    have hFA : (F : Set X) ⊆ A := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_erase] at hz
      rcases hG hz.2 with rfl | hzA
      · exact (hz.1 rfl).elim
      · exact hzA
    have hyFx : y ∈ flatHull (insert x (F : Set X)) := by
      refine flatHull_mono ?_ hyG
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact mem_insert_of_mem x (Finset.mem_erase.mpr ⟨hzx, hz⟩)
    have hyF : y ∉ flatHull (F : Set X) := by
      intro hyF
      exact hyA (flatHull_minimal hA hFA hyF)
    have hcard : #(F : Set X) < ((F.card + 1 : ℕ) : Cardinal.{u}) := by
      have hF : #(F : Set X) = (F.card : Cardinal.{u}) := by simp
      rw [hF]
      exact_mod_cast Nat.lt_succ_self F.card
    have hxFy : x ∈ flatHull (insert y (F : Set X)) :=
      h (F.card + 1) (F : Set X) hcard x y hyFx hyF
    exact flatHull_mono (insert_subset_insert hFA) hxFy

/-- Exercise 2.1.8: The `κ`-Exchange Property is preserved by liner isomorphisms. -/
theorem hasKExchange_iff_of_equiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (κ : Cardinal.{u}) :
    HasKExchange X κ ↔ HasKExchange Y κ := by
  suffices ∀ {A B : Type u} [Liner A] [Liner B] (f : LinerEquiv A B),
      HasKExchange A κ → HasKExchange B κ by
    let eInv : LinerEquiv Y X :=
      { toEquiv := e.toEquiv.symm
        map_L_iff := by
          intro x y z
          have h := e.map_L_iff (x := e.invFun x) (y := e.invFun y) (z := e.invFun z)
          have hx : e.toFun (e.invFun x) = x := e.right_inv x
          have hy : e.toFun (e.invFun y) = y := e.right_inv y
          have hz : e.toFun (e.invFun z) = z := e.right_inv z
          rw [hx, hy, hz] at h
          exact h.symm }
    exact ⟨this e, this eInv⟩
  intro A B _ _ f hA S hS x y hy hyS
  let S₀ : Set A := f ⁻¹' S
  have hS₀_img : f '' S₀ = S := image_preimage_eq S f.toEquiv.surjective
  have hcard : #S₀ < κ := by
    have hEq : #S₀ = #S := by
      rw [← hS₀_img]
      exact (Cardinal.mk_image_eq f.toEquiv.injective).symm
    rwa [hEq]
  have hy₀ : f.invFun y ∈ flatHull (insert (f.invFun x) S₀) := by
    have : y ∈ f '' flatHull (insert (f.invFun x) S₀) := by
      rw [image_flatHull, image_insert_eq, hS₀_img]
      have hx : f (f.invFun x) = x := f.right_inv x
      rw [hx]
      exact hy
    rcases this with ⟨w, hw, hwy⟩
    have : w = f.invFun y := by
      rw [← hwy]
      exact (f.left_inv w).symm
    rwa [← this]
  have hyS₀ : f.invFun y ∉ flatHull S₀ := by
    intro hmem
    apply hyS
    rw [← hS₀_img, ← image_flatHull]
    exact ⟨f.invFun y, hmem, f.right_inv y⟩
  have hx₀ : f.invFun x ∈ flatHull (insert (f.invFun y) S₀) :=
    hA S₀ hcard (f.invFun x) (f.invFun y) hy₀ hyS₀
  have : x ∈ f '' flatHull (insert (f.invFun y) S₀) := ⟨f.invFun x, hx₀, f.right_inv x⟩
  rw [image_flatHull, image_insert_eq, hS₀_img] at this
  have hy_eq : f (f.invFun y) = y := f.right_inv y
  rwa [hy_eq] at this

end Liner
