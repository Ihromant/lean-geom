import LeanGeom.Liner.Automorphisms.Hypersymmetric

/-!
# Examples of Special Automorphisms of Liners (Chapter 12)

Formalizes the examples from Chapter 12:
- `isCentre_one` (Ex 12.4.2): Every point `c ∈ X` is a centre of `1 : LinerEquiv X X`.
- `isHyperfixed_one` (Ex 12.5.2): `1` is hyperfixed whenever `X` admits a hyperplane.
- `isHyperfixed_iff_of_rank_le_two` (Ex 12.5.3): Characterization of hyperfixed automorphisms
  of liners of rank `≤ 2`.
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Example 12.5.3: An automorphism `A` of a liner `X` of rank `≤ 2` is hyperfixed if and only
if either `rank X = 1` (so `∅` is a hyperplane and `|Fix(A)| ≥ 0`), or `rank X = 2` and
`Fix(A)` is nonempty (so `|Fix(A)| ≥ 1`). -/
theorem isHyperfixed_iff_of_rank_le_two (hrk : rank (Set.univ : Set X) ≤ 2)
    (A : LinerEquiv X X) :
    IsHyperfixed A ↔
      rank (Set.univ : Set X) = 1 ∨ (rank (Set.univ : Set X) = 2 ∧ (fixSet A).Nonempty) := by
  constructor
  · rintro ⟨H, hH, hHfix⟩
    have hXne : (Set.univ : Set X).Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      exact hH.2.2.1.ne (Set.Subset.antisymm hH.2.2.1.1 (h.symm ▸ Set.empty_subset _))
    by_cases hHemp : H = ∅
    · left
      subst hHemp
      obtain ⟨x, _⟩ := hXne
      have huniv : ({x} : Set X) = Set.univ := by
        rcases hH.2.2.2 {x} (isFlat_singleton x) (Set.empty_subset _) (Set.subset_univ _) with
          h | h
        · exact absurd (Set.mem_singleton x) (h ▸ Set.notMem_empty x)
        · exact h
      rw [← huniv, rank_singleton]
    · right
      obtain ⟨x, hxH⟩ := Set.nonempty_iff_ne_empty.mpr hHemp
      have hH_ne : H ≠ Set.univ := hH.2.2.1.ne
      obtain ⟨y, hyH⟩ : ∃ y : X, y ∉ H := by
        by_contra h; push Not at h; exact hH_ne (Set.eq_univ_iff_forall.mpr h)
      have hxy : x ≠ y := fun h => hyH (h ▸ hxH)
      have h2le : (2 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2 ▸
          rank_mono (Set.subset_univ (line x y))
      exact ⟨le_antisymm hrk h2le, ⟨x, hHfix hxH⟩⟩
  · rintro (h1 | ⟨h2, ⟨x, hx⟩⟩)
    · refine ⟨∅, ⟨isFlat_empty, isFlat_univ, ⟨Set.empty_subset _, fun h => ?_⟩,
        fun C hC _ _ => ?_⟩, Set.empty_subset _⟩
      · have hempty : (Set.univ : Set X) = ∅ := Set.Subset.antisymm h (Set.empty_subset _)
        rw [hempty, rank_empty] at h1; exact absurd h1 (by norm_num)
      · by_cases hCemp : C = ∅
        · exact Or.inl hCemp
        · right
          obtain ⟨a, haC⟩ := Set.nonempty_iff_ne_empty.mpr hCemp
          ext b; simp only [Set.mem_univ, iff_true]
          by_cases hba : b = a
          · exact hba ▸ haC
          · exfalso
            have h2le : (2 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
              ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨b, a, hba, rfl⟩).2 ▸
                rank_mono (Set.subset_univ (line b a))
            rw [h1] at h2le; exact absurd h2le (by norm_num)
    · refine ⟨{x}, ⟨isFlat_singleton x, isFlat_univ, ⟨Set.subset_univ _, fun h => ?_⟩,
        fun C hC hsub _ => ?_⟩, Set.singleton_subset_iff.mpr hx⟩
      · have heq : (Set.univ : Set X) = {x} := Set.Subset.antisymm h (Set.subset_univ _)
        rw [heq, rank_singleton] at h2; exact absurd h2 (by norm_num)
      · by_cases hCeq : C = {x}
        · exact Or.inl hCeq
        · right
          obtain ⟨y, hyC, hyx⟩ : ∃ y ∈ C, y ≠ x := by
            by_contra h; push Not at h
            exact hCeq (Set.Subset.antisymm (fun z hz => Set.mem_singleton_iff.mpr (h z hz)) hsub)
          have hline_univ : line x y = Set.univ := by
            by_contra hne
            obtain ⟨z, hz⟩ : ∃ z : X, z ∉ line x y := by
              by_contra h; push Not at h; exact hne (Set.eq_univ_iff_forall.mpr h)
            have hP := isPlane_flatHull_insert ⟨x, y, hyx.symm, rfl⟩ hz
            have h3le : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
              hP.2 ▸ rank_mono (Set.subset_univ _)
            rw [h2] at h3le; exact absurd h3le (by norm_num)
          exact Set.Subset.antisymm (Set.subset_univ _)
            (hline_univ ▸ hC x (hsub (Set.mem_singleton x)) y hyC)

end Liner
