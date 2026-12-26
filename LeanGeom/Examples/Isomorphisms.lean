import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces
import LeanGeom.Liner.Isomorphisms.ProaffineHomogeneity

/-!
# Example 18.9.4

The punctured Fano plane `S := Set.univ \ {p₀}` in `ProjSpace (ZMod 2) (Fin 3 → ZMod 2)`
is not line-homogeneous: lines through `p₀` lose a point and have cardinality `2` in `S`,
while lines missing `p₀` retain all `3` points.
-/

namespace Liner

open Cardinal

section Example_18_9_4

private abbrev FanoVec := Fin 3 → ZMod 2

private lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Example 18.9.4.** The punctured Fano plane is not line-homogeneous. -/
theorem example_18_9_4 :
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    letI := projSpaceLiner (ZMod 2) FanoVec
    let p₀ : ProjSpace (ZMod 2) FanoVec :=
      projLine (R := ZMod 2) ![1, 0, 0] (fun h => by have := congrFun h 0; simp at this)
    ¬ IsLineHomogeneous (Set.univ \ {p₀} : Set (ProjSpace (ZMod 2) FanoVec)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let := projSpaceLiner (ZMod 2) FanoVec
  let p₀ : ProjSpace (ZMod 2) FanoVec :=
    projLine (R := ZMod 2) ![1, 0, 0] (fun h => by have := congrFun h 0; simp at this)
  let S : Set (ProjSpace (ZMod 2) FanoVec) := Set.univ \ {p₀}
  let v100 : FanoVec := ![1, 0, 0]
  let v010 : FanoVec := ![0, 1, 0]
  let v110 : FanoVec := ![1, 1, 0]
  let v001 : FanoVec := ![0, 0, 1]
  let v011 : FanoVec := ![0, 1, 1]
  have h100 : v100 ≠ 0 := fun h => by have := congrFun h 0; simp [v100] at this
  have h010 : v010 ≠ 0 := fun h => by have := congrFun h 1; simp [v010] at this
  have h110 : v110 ≠ 0 := fun h => by have := congrFun h 0; simp [v110] at this
  have h001 : v001 ≠ 0 := fun h => by have := congrFun h 2; simp [v001] at this
  have h011 : v011 ≠ 0 := fun h => by have := congrFun h 1; simp [v011] at this
  have hproj_ne : ∀ {u w : FanoVec} (hu : u ≠ 0) (hw : w ≠ 0), u ≠ w →
      projLine (R := ZMod 2) u hu ≠ projLine (R := ZMod 2) w hw := by
    intro u w hu hw huw heq
    rcases (projLine_eq_iff hu hw).mp heq with ⟨r, hr⟩
    rcases zmod2_cases r with rfl | rfl
    · exact hu (by simpa using hr.symm)
    · exact huw (by simpa using hr.symm)
  let a : S := ⟨projLine (R := ZMod 2) v010 h010, ⟨trivial,
    hproj_ne h010 h100 (fun h => by have := congrFun h 0; simp [v010, v100] at this)⟩⟩
  let b : S := ⟨projLine (R := ZMod 2) v110 h110, ⟨trivial,
    hproj_ne h110 h100 (fun h => by have := congrFun h 1; simp [v110, v100] at this)⟩⟩
  let c : S := ⟨projLine (R := ZMod 2) v001 h001, ⟨trivial,
    hproj_ne h001 h100 (fun h => by have := congrFun h 0; simp [v001, v100] at this)⟩⟩
  let d : S := ⟨projLine (R := ZMod 2) v011 h011, ⟨trivial,
    hproj_ne h011 h100 (fun h => by have := congrFun h 0; simp [v011, v100] at this)⟩⟩
  have hab : a ≠ b := fun h =>
    hproj_ne h010 h110 (fun h' => by have := congrFun h' 0; simp [v010, v110] at this)
      (congrArg Subtype.val h)
  have hac : a ≠ c := fun h =>
    hproj_ne h010 h001 (fun h' => by have := congrFun h' 1; simp [v010, v001] at this)
      (congrArg Subtype.val h)
  have had : a ≠ d := fun h =>
    hproj_ne h010 h011 (fun h' => by have := congrFun h' 2; simp [v010, v011] at this)
      (congrArg Subtype.val h)
  have hcd : c ≠ d := fun h =>
    hproj_ne h001 h011 (fun h' => by have := congrFun h' 1; simp [v001, v011] at this)
      (congrArg Subtype.val h)
  -- Every point on `line a b` in `S` is `a` or `b` (the third point in the Fano plane is `p₀`).
  have hline_ab : line a b = {a, b} := by
    ext x
    constructor
    · intro hx
      have hx' : x.1 ∈ line a.1 b.1 := hx
      rw [mem_line_projSpace_iff] at hx'
      rcases x.1.2 with ⟨v, hv, hvL⟩
      have hv_mem : v ∈ a.1.1 ⊔ b.1.1 := hx' (hvL ▸ Submodule.subset_span (Set.mem_singleton v))
      rw [Submodule.mem_sup] at hv_mem
      rcases hv_mem with ⟨u, hu, w, hw, huvw⟩
      rcases (mem_projLine_iff h010).mp hu with ⟨r, rfl⟩
      rcases (mem_projLine_iff h110).mp hw with ⟨s, rfl⟩
      rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl
      · exfalso; exact hv (by simpa using huvw.symm)
      · right; apply Subtype.ext; apply Subtype.ext
        have : v = v110 := by simpa using huvw.symm
        rw [hvL, this]; rfl
      · left; apply Subtype.ext; apply Subtype.ext
        have : v = v010 := by simpa using huvw.symm
        rw [hvL, this]; rfl
      · exfalso
        have hv100 : v = v100 := by
          have : v = v010 + v110 := by simpa using huvw.symm
          rw [this]
          ext i; fin_cases i <;> rfl
        have hxp0 : x.1 = p₀ := Subtype.ext (by rw [hvL, hv100]; rfl)
        exact x.2.2 hxp0
    · rintro (rfl | rfl)
      · exact refl_left a b
      · exact refl_right a b
  -- `d ∈ line a c` in `S`, so `line a c` has at least 3 distinct points `a, c, d`.
  have hd_mem : d ∈ line a c := by
    change d.1 ∈ line a.1 c.1
    rw [mem_line_projSpace_iff]
    refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    have hv : v011 = v010 + v001 := by ext i; fin_cases i <;> rfl
    rw [hv]
    exact Submodule.add_mem_sup
      (Submodule.subset_span (Set.mem_singleton v010))
      (Submodule.subset_span (Set.mem_singleton v001))
  -- Contradiction from any automorphism mapping `line a b` to `line a c`.
  dsimp only
  intro hLH
  obtain ⟨A, hA⟩ := hLH (line a b) (line a c) ⟨a, b, hab, rfl⟩ ⟨a, c, hac, rfl⟩
  have hcard : #(line a b : Set S) = #(line a c : Set S) := by
    rw [← hA]
    exact (Cardinal.mk_image_eq A.injective).symm
  have hab_card : #(line a b : Set S) = 2 := by
    rw [hline_ab, Cardinal.mk_insert (fun h => hab (Set.mem_singleton_iff.mp h)),
      Cardinal.mk_singleton]
    norm_num
  have hsub : ({a, c, d} : Set S) ⊆ line a c := by
    rintro x (rfl | rfl | rfl)
    · exact refl_left a c
    · exact refl_right a c
    · exact hd_mem
  have h3_le : (3 : Cardinal.{0}) ≤ #(line a c : Set S) := by
    calc (3 : Cardinal.{0})
        = #({a, c, d} : Set S) := by
          rw [Cardinal.mk_insert (by simp [hac, had]),
            Cardinal.mk_insert (by simp [hcd]), Cardinal.mk_singleton]
          norm_num
      _ ≤ #(line a c : Set S) := Cardinal.mk_le_mk_of_subset hsub
  rw [← hcard, hab_card] at h3_le
  norm_num at h3_le

end Example_18_9_4

end Liner
