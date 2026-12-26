import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Thales
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.Scalars

/-!
# Geometry of Modules over Corps (Chapter 18, §18.1)

This file formalizes the canonical liner structure on a module `X` over a division ring `R`
(Lemmas 18.1.2–18.1.6 and Theorem 18.1.8 / Lemmas 18.1.9–18.1.11 of *Liner Geometry*).
Proposition 18.1.12 (with Claims 18.1.13 and 18.1.14): for an `R`-module `X`
over a division ring `R ≠ {0, 1}` of rank `≥ 3`, the scalar division ring `Scalar X` is
isomorphic to `R`.
-/

namespace Liner

universe u

section ModuleLiner

variable (R : Type u) (X : Type u) [DivisionRing R] [AddCommGroup X] [Module R X]

/-- **Lemma 18.1.2.** Every `R`-module `X` over a division ring `R` carries the canonical
line relation `L x y z ↔ ∃ r : R, y - x = r • (z - x)`. -/
@[instance_reducible]
def moduleLiner : Liner X where
  L x y z := ∃ r : R, y - x = r • (z - x)
  identity := by
    rintro x y ⟨r, hr⟩
    rw [sub_self, smul_zero, sub_eq_zero] at hr
    exact hr.symm
  refl := by
    intro x y
    exact ⟨⟨0, by rw [sub_self, zero_smul]⟩, ⟨1, by rw [one_smul]⟩⟩
  exchange := by
    rintro a b x y ⟨r, hr⟩ ⟨s, hs⟩ hxy
    have hrs : r ≠ s := by
      rintro rfl
      apply hxy
      rw [← sub_add_cancel x a, hr, ← hs, sub_add_cancel]
    have hsr : s - r ≠ 0 := sub_ne_zero.mpr hrs.symm
    have hyx : y - x = (s - r) • (b - a) := by
      rw [sub_smul, ← hr, ← hs]
      abel
    have hba : b - a = (s - r)⁻¹ • (y - x) := by
      rw [hyx, smul_smul, inv_mul_cancel₀ hsr, one_smul]
    refine ⟨⟨-r * (s - r)⁻¹, ?_⟩, ⟨(1 - s) * (s - r)⁻¹ + 1, ?_⟩⟩
    · rw [mul_smul, ← hba, neg_smul, ← hr]
      abel
    · rw [add_smul, one_smul, mul_smul, ← hba, sub_smul, one_smul, ← hs]
      abel

end ModuleLiner

section ModuleGeometry

variable {R : Type u} {X : Type u} [DivisionRing R] [AddCommGroup X] [Module R X]

lemma mem_line_module_iff_sub {x y z : X} :
    letI := moduleLiner R X
    y ∈ line x z ↔ ∃ r : R, y - x = r • (z - x) :=
  Iff.rfl

lemma mem_line_module_iff {x y z : X} :
    letI := moduleLiner R X
    y ∈ line x z ↔ ∃ r : R, y = x + r • (z - x) := by
  let := moduleLiner R X
  simp only [mem_line_module_iff_sub, sub_eq_iff_eq_add']

/-- **Lemma 18.1.3.** Let `a, o, b` form a triangle (`o ∉ line a b`) in the module liner `X`.
For `r, s ∈ R \ {0, 1}`, `x = o + r • (a - o)` and `y = o + s • (b - o)`,
`line x y ∩ line a b = ∅ ↔ r = s`. -/
lemma moduleLiner_inter_line_eq_empty_iff {a o b : X}
    (ho : letI := moduleLiner R X; o ∉ line a b)
    {r s : R} (hr1 : r ≠ 1) (hs1 : s ≠ 1) :
    letI := moduleLiner R X
    line (o + r • (a - o)) (o + s • (b - o)) ∩ line a b = ∅ ↔ r = s := by
  let := moduleLiner R X
  set x := o + r • (a - o)
  set y := o + s • (b - o)
  constructor
  · intro hdisj
    by_contra hrs
    have hsr : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
    set t : R := (1 - r) * (s - r)⁻¹
    have htsr : t * (s - r) = 1 - r := by
      simp only [t, mul_assoc, inv_mul_cancel₀ hsr, mul_one]
    have hmem_xy : x + t • (y - x) ∈ line x y :=
      mem_line_module_iff.mpr ⟨t, rfl⟩
    have hmem_ab : x + t • (y - x) ∈ line a b := by
      rw [mem_line_module_iff]
      refine ⟨t * s, ?_⟩
      have hyx : y - x = s • (b - a) + (s - r) • (a - o) := by
        simp only [x, y]
        have hba : b - o = (b - a) + (a - o) := by abel
        rw [hba, smul_add, sub_smul]
        abel
      rw [hyx, smul_add, ← mul_smul, ← mul_smul, htsr, sub_smul, one_smul]
      simp only [x]
      abel
    exact Set.eq_empty_iff_forall_notMem.mp hdisj _ ⟨hmem_xy, hmem_ab⟩
  · rintro rfl
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzxy, hzab⟩
    rcases mem_line_module_iff.mp hzxy with ⟨t, rfl⟩
    rcases mem_line_module_iff.mp hzab with ⟨u, hu⟩
    have hyx : y - x = r • (b - a) := by
      simp only [x, y, smul_sub]
      abel
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
    have hsub : (1 - r) • (o - a) = (u - t * r) • (b - a) := by
      rw [hyx, ← mul_smul] at hu
      rw [sub_smul, one_smul, sub_smul]
      have hx : x = o + r • (a - o) := rfl
      rw [hx] at hu
      have h1 : (o - a) - r • (o - a) = x - a := by
        rw [hx, ← neg_sub a o, smul_neg]
        abel
      rw [h1]
      have h2 : x + (t * r) • (b - a) - a = u • (b - a) := by
        rw [hu]; abel
      rw [← h2]
      abel
    apply ho
    rw [mem_line_module_iff_sub]
    refine ⟨(1 - r)⁻¹ * (u - t * r), ?_⟩
    rw [mul_smul, ← hsub, smul_smul, inv_mul_cancel₀ h1r, one_smul]

/-- **Lemma 18.1.4.** For an `R`-module `X` over a division ring `R ≠ {0, 1}` and a nonempty
subset `A ⊆ X`, being flat is equivalent to `A - o` being an `R`-submodule (for all / some
`o ∈ A`). -/
lemma moduleLiner_isFlat_tfae (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1) {A : Set X} (hA : A.Nonempty) :
    letI := moduleLiner R X
    List.TFAE
      [ IsFlat A
      , ∀ o ∈ A, ∃ M : Submodule R X, (M : Set X) = (· - o) '' A
      , ∃ o ∈ A, ∃ M : Submodule R X, (M : Set X) = (· - o) '' A ] := by
  let := moduleLiner R X
  tfae_have 1 → 2 := by
    intro hflat o ho
    rcases hR with ⟨r, hr0, hr1⟩
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
    refine ⟨
      { carrier := (· - o) '' A
        zero_mem' := ⟨o, ho, sub_self o⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          set a := o + r⁻¹ • (x - o)
          set b := o + (1 - r)⁻¹ • (y - o)
          have ha : a ∈ A := hflat o ho x hx (mem_line_module_iff.mpr ⟨r⁻¹, rfl⟩)
          have hb : b ∈ A := hflat o ho y hy (mem_line_module_iff.mpr ⟨(1 - r)⁻¹, rfl⟩)
          have hz : b + r • (a - b) ∈ A :=
            hflat b hb a ha (mem_line_module_iff.mpr ⟨r, rfl⟩)
          refine ⟨b + r • (a - b), hz, ?_⟩
          have hab : a - b = r⁻¹ • (x - o) - (1 - r)⁻¹ • (y - o) := by
            simp only [a, b]; abel
          rw [hab, smul_sub, smul_smul, mul_inv_cancel₀ hr0, one_smul]
          have hb' : b - o = (1 - r)⁻¹ • (y - o) := by simp only [b]; abel
          have hgoal : b + (x - o - r • (1 - r)⁻¹ • (y - o)) - o =
              (b - o) - r • (1 - r)⁻¹ • (y - o) + (x - o) := by abel
          have h1 : (1 - r)⁻¹ • (y - o) - r • (1 - r)⁻¹ • (y - o) = y - o := by
            have := sub_smul (1 : R) r ((1 - r)⁻¹ • (y - o))
            rw [one_smul, smul_smul, mul_inv_cancel₀ h1r, one_smul] at this
            exact this.symm
          dsimp only
          rw [hgoal, hb', h1]
          abel
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          refine ⟨o + c • (x - o), hflat o ho x hx (mem_line_module_iff.mpr ⟨c, rfl⟩), ?_⟩
          dsimp only
          abel }, rfl⟩
  tfae_have 2 → 3 := by
    intro h
    rcases hA with ⟨o, ho⟩
    exact ⟨o, ho, h o ho⟩
  tfae_have 3 → 1 := by
    rintro ⟨o, ho, M, hM⟩ x hx y hy z hz
    rcases mem_line_module_iff.mp hz with ⟨r, rfl⟩
    have hxM : x - o ∈ M := by rw [← SetLike.mem_coe, hM]; exact ⟨x, hx, rfl⟩
    have hyM : y - o ∈ M := by rw [← SetLike.mem_coe, hM]; exact ⟨y, hy, rfl⟩
    have hcomb : (1 - r) • (x - o) + r • (y - o) ∈ M :=
      M.add_mem (M.smul_mem (1 - r) hxM) (M.smul_mem r hyM)
    rw [← SetLike.mem_coe, hM] at hcomb
    rcases hcomb with ⟨w, hw, hweq⟩
    have hzw : x + r • (y - x) = w := by
      have : (1 - r) • (x - o) + r • (y - o) = x + r • (y - x) - o := by
        rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub]
        abel
      rw [this] at hweq
      rw [← sub_add_cancel (x + r • (y - x)) o, ← hweq, sub_add_cancel]
    exact hzw ▸ hw
  tfae_finish

/-- **Proposition 18.1.5.** For an `R`-module `X` over a division ring `R ≠ {0, 1}`,
the flat hull of `B ⊆ X` is the set of affine combinations
`∑ b ∈ B, f b • b` with `f : B →₀ R` and `∑ b ∈ B, f b = 1`. -/
theorem moduleLiner_flatHull_eq (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1) (B : Set X) :
    letI := moduleLiner R X
    flatHull B =
      {x : X | ∃ f : B →₀ R, f.sum (fun _ r => r) = 1 ∧
        x = f.sum (fun b r => r • (b : X))} := by
  let := moduleLiner R X
  set S := {x : X | ∃ f : B →₀ R, f.sum (fun _ r => r) = 1 ∧
    x = f.sum (fun b r => r • (b : X))}
  by_cases hB : B = ∅
  · subst hB
    rw [flatHull_empty]
    ext x
    simp only [Set.mem_empty_iff_false, false_iff, S, Set.mem_ofPred_eq, not_exists, not_and]
    intro f hf
    have h0 : f = 0 := Subsingleton.elim f 0
    rw [h0, Finsupp.sum_zero_index] at hf
    exact (zero_ne_one hf).elim
  · rcases Set.nonempty_iff_ne_empty.mpr hB with ⟨o, ho⟩
    have hBS : B ⊆ S := by
      intro b hb
      refine ⟨Finsupp.single ⟨b, hb⟩ 1, ?_, ?_⟩
      · simp [Finsupp.sum_single_index]
      · simp [Finsupp.sum_single_index]
    have hS_sub : (· - o) '' S = (Submodule.span R ((· - o) '' B) : Set X) := by
      ext v
      constructor
      · rintro ⟨x, ⟨f, hf1, rfl⟩, rfl⟩
        have hsub : f.sum (fun b r => r • (b : X)) - o =
            f.sum (fun b r => r • ((b : X) - o)) := by
          simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
          change (∑ x ∈ f.support, f x • (x : X)) - o =
            (∑ x ∈ f.support, f x • (x : X)) - (f.sum (fun _ r => r)) • o
          rw [hf1, one_smul]
        dsimp only
        rw [hsub]
        exact Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.1, b.2, rfl⟩)
      · intro hv
        refine Submodule.span_induction
          (p := fun v _ => v ∈ (· - o) '' S) ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨b, hb, rfl⟩
          exact ⟨b, hBS hb, rfl⟩
        · exact ⟨o, hBS ho, sub_self o⟩
        · rintro _ _ _ _ ⟨x, ⟨f, hf1, rfl⟩, rfl⟩ ⟨y, ⟨g, hg1, rfl⟩, rfl⟩
          set h : B →₀ R := f + g - Finsupp.single ⟨o, ho⟩ 1
          refine ⟨h.sum (fun b r => r • (b : X)), ⟨h, ?_, rfl⟩, ?_⟩
          · dsimp only [h]
            rw [Finsupp.sum_sub_index (fun _ _ _ => rfl),
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl, hf1, hg1, add_sub_cancel_right]
          · have hsum : h.sum (fun b r => r • (b : X)) =
                f.sum (fun b r => r • (b : X)) + g.sum (fun b r => r • (b : X)) - o := by
              dsimp only [h]
              rw [Finsupp.sum_sub_index (fun (b : B) r s => sub_smul r s b.1),
                Finsupp.sum_add_index' (fun (b : B) => zero_smul R b.1)
                  (fun (b : B) r s => add_smul r s b.1),
                Finsupp.sum_single_index (zero_smul R o), one_smul]
            dsimp only
            rw [hsum]
            abel
        · rintro c _ _ ⟨x, ⟨f, hf1, rfl⟩, rfl⟩
          set cf : B →₀ R := f.mapRange (c * ·) (mul_zero c)
          set h : B →₀ R := cf + Finsupp.single ⟨o, ho⟩ (1 - c)
          refine ⟨h.sum (fun b r => r • (b : X)), ⟨h, ?_, rfl⟩, ?_⟩
          · dsimp only [h]
            rw [Finsupp.sum_add_index' (h := fun (_ : B) (r : R) => r)
                (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_single_index rfl]
            have hcf : cf.sum (fun _ r => r) = c * f.sum (fun _ r => r) := by
              dsimp only [cf]
              rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
              simp only [Finsupp.sum, Finset.mul_sum]
            rw [hcf, hf1, mul_one, add_sub_cancel]
          · have hsum : h.sum (fun b r => r • (b : X)) =
                c • f.sum (fun b r => r • (b : X)) + (1 - c) • o := by
              dsimp only [h]
              rw [Finsupp.sum_add_index' (h := fun (b : B) (r : R) => r • b.1)
                  (fun b => zero_smul R b.1) (fun b r s => add_smul r s b.1),
                Finsupp.sum_single_index (zero_smul R o)]
              congr 1
              dsimp only [cf]
              rw [Finsupp.sum_mapRange_index (fun (b : B) => zero_smul R b.1)]
              simp only [Finsupp.sum, Finset.smul_sum, mul_smul]
            dsimp only
            rw [hsum, sub_smul, one_smul, smul_sub]
            abel
    have hS3 : ∃ o' ∈ S, ∃ M : Submodule R X, (M : Set X) = (· - o') '' S :=
      ⟨o, hBS ho, Submodule.span R ((· - o) '' B), hS_sub.symm⟩
    have hSflat : IsFlat S :=
      ((moduleLiner_isFlat_tfae hR ⟨o, hBS ho⟩).out 3 1).mp hS3
    apply Set.Subset.antisymm
    · exact flatHull_minimal hSflat hBS
    · have hoF : o ∈ flatHull B := subset_flatHull B ho
      have hF2 : ∀ o' ∈ flatHull B,
          ∃ M : Submodule R X, (M : Set X) = (· - o') '' flatHull B :=
        ((moduleLiner_isFlat_tfae hR ⟨o, hoF⟩).out 1 2).mp (isFlat_flatHull B)
      rcases hF2 o hoF with ⟨M, hM⟩
      intro x hx
      have hxM : x - o ∈ (M : Set X) := by
        have hspan : Submodule.span R ((· - o) '' B) ≤ M := by
          rw [Submodule.span_le, hM]
          exact Set.image_mono (subset_flatHull B)
        have hxS : x - o ∈ (Submodule.span R ((· - o) '' B) : Set X) := by
          rw [← hS_sub]
          exact ⟨x, hx, rfl⟩
        exact hspan hxS
      rw [hM] at hxM
      rcases hxM with ⟨w, hw, hweq⟩
      have hxw : x = w := by rw [← sub_add_cancel x o, ← hweq, sub_add_cancel]
      exact hxw ▸ hw

/-- **Lemma 18.1.6.** For a flat `A ⊆ X` over `R ≠ {0, 1}`, `o ∈ A`, and `b ∉ A`,
`flatHull (insert b A) = {a + r • (b - o) | a ∈ A, r : R}`. -/
lemma moduleLiner_flatHull_insert (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)
    {A : Set X} (hA : letI := moduleLiner R X; IsFlat A) {o b : X} (ho : o ∈ A) :
    letI := moduleLiner R X
    flatHull (insert b A) = {z : X | ∃ a ∈ A, ∃ r : R, z = a + r • (b - o)} := by
  let := moduleLiner R X
  set S := {z : X | ∃ a ∈ A, ∃ r : R, z = a + r • (b - o)}
  have hA2 : ∀ o' ∈ A, ∃ M : Submodule R X, (M : Set X) = (· - o') '' A :=
    ((moduleLiner_isFlat_tfae hR ⟨o, ho⟩).out 1 2).mp hA
  rcases hA2 o ho with ⟨M, hM⟩
  have hS_sub : (· - o) '' S = ((M ⊔ Submodule.span R {b - o} : Submodule R X) : Set X) := by
    ext v
    simp only [Set.mem_image, S, Set.mem_ofPred_eq, SetLike.mem_coe, Submodule.mem_sup,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨a, ha, r, rfl⟩, rfl⟩
      refine ⟨a - o, ?_, r • (b - o), ⟨r, rfl⟩, by abel⟩
      rw [← SetLike.mem_coe, hM]
      exact ⟨a, ha, rfl⟩
    · rintro ⟨m, hm, _, ⟨r, rfl⟩, rfl⟩
      rw [← SetLike.mem_coe, hM] at hm
      rcases hm with ⟨a, ha, rfl⟩
      exact ⟨a + r • (b - o), ⟨a, ha, r, rfl⟩, by dsimp only; abel⟩
  have hoS : o ∈ S := ⟨o, ho, 0, by rw [zero_smul, add_zero]⟩
  have hS3 : ∃ o' ∈ S, ∃ M : Submodule R X, (M : Set X) = (· - o') '' S :=
    ⟨o, hoS, M ⊔ Submodule.span R {b - o}, hS_sub.symm⟩
  have hSflat : IsFlat S :=
    ((moduleLiner_isFlat_tfae hR ⟨o, hoS⟩).out 3 1).mp hS3
  have hinsS : insert b A ⊆ S := by
    rintro z (rfl | hz)
    · exact ⟨o, ho, 1, by rw [one_smul]; abel⟩
    · exact ⟨z, hz, 0, by rw [zero_smul, add_zero]⟩
  apply Set.Subset.antisymm (flatHull_minimal hSflat hinsS)
  have hoF : o ∈ flatHull (insert b A) := subset_flatHull _ (Set.mem_insert_of_mem b ho)
  have hF2 : ∀ o' ∈ flatHull (insert b A),
      ∃ N : Submodule R X, (N : Set X) = (· - o') '' flatHull (insert b A) :=
    ((moduleLiner_isFlat_tfae hR ⟨o, hoF⟩).out 1 2).mp (isFlat_flatHull _)
  rcases hF2 o hoF with ⟨N, hN⟩
  have hMN : M ⊔ Submodule.span R {b - o} ≤ N := by
    refine sup_le ?_ ?_
    · intro v hv
      rw [← SetLike.mem_coe, hM] at hv
      rcases hv with ⟨a, ha, rfl⟩
      rw [← SetLike.mem_coe, hN]
      exact ⟨a, subset_flatHull _ (Set.mem_insert_of_mem b ha), rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem, ← SetLike.mem_coe, hN]
      exact ⟨b, subset_flatHull _ (Set.mem_insert b A), rfl⟩
  intro z hz
  have hzS : z - o ∈ ((M ⊔ Submodule.span R {b - o} : Submodule R X) : Set X) := by
    rw [← hS_sub]
    exact ⟨z, hz, rfl⟩
  have hzN : z - o ∈ (N : Set X) := hMN hzS
  rw [hN] at hzN
  rcases hzN with ⟨w, hw, hweq⟩
  have hzw : z = w := by rw [← sub_add_cancel z o, ← hweq, sub_add_cancel]
  exact hzw ▸ hw

/-- **Lemma 18.1.9.** Every `R`-module liner is regular. -/
theorem moduleLiner_isRegular (R : Type u) (X : Type u)
    [DivisionRing R] [AddCommGroup X] [Module R X] :
    letI := moduleLiner R X
    IsRegular X := by
  let := moduleLiner R X
  by_cases hR : ∃ s : R, s ≠ 0 ∧ s ≠ 1
  · rcases hR with ⟨s, hs0, hs1⟩
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    intro A hA o ho b hb
    apply Set.Subset.antisymm _ (lineUnion_line_subset_flatHull_insert ho)
    rw [moduleLiner_flatHull_insert ⟨s, hs0, hs1⟩ hA ho]
    rintro z ⟨a, ha, r, rfl⟩
    set y := o + (s⁻¹ * r) • (b - o)
    set x := o + (1 - s)⁻¹ • (a - o)
    have hxA : x ∈ A := hA o ho a ha (mem_line_module_iff.mpr ⟨(1 - s)⁻¹, rfl⟩)
    have hyob : y ∈ line o b := mem_line_module_iff.mpr ⟨s⁻¹ * r, rfl⟩
    refine mem_lineUnion.mpr ⟨x, hxA, y, hyob, mem_line_module_iff.mpr ⟨s, ?_⟩⟩
    have hyx : y - x = (s⁻¹ * r) • (b - o) - (1 - s)⁻¹ • (a - o) := by
      simp only [x, y]; abel
    have hrhs : x + s • (y - x) = a + r • (b - o) := by
      have h1 : (1 - s)⁻¹ • (a - o) - s • (1 - s)⁻¹ • (a - o) = a - o := by
        have := sub_smul (1 : R) s ((1 - s)⁻¹ • (a - o))
        rw [one_smul, smul_smul, mul_inv_cancel₀ h1s, one_smul] at this
        exact this.symm
      rw [hyx, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
      have hx' : x = o + (1 - s)⁻¹ • (a - o) := rfl
      rw [hx']
      have h2 : o + (1 - s)⁻¹ • (a - o) + (r • (b - o) - s • (1 - s)⁻¹ • (a - o)) =
          o + ((1 - s)⁻¹ • (a - o) - s • (1 - s)⁻¹ • (a - o)) + r • (b - o) := by abel
      rw [h2, h1]
      abel
    exact hrhs.symm
  · push Not at hR
    have hpair : ∀ u v : X, line u v = {u, v} := by
      intro u v
      apply Set.Subset.antisymm _ (pair_subset_line u v)
      intro z hz
      rcases mem_line_module_iff.mp hz with ⟨r, rfl⟩
      by_cases hr : r = 0
      · left; rw [hr, zero_smul, add_zero]
      · right
        rw [hR r hr, one_smul]
        exact Set.mem_singleton_iff.mpr (by abel)
    intro A hA o ho b _
    apply Set.Subset.antisymm _ (lineUnion_line_subset_flatHull_insert ho)
    rw [flatHull_eq_self (isFlat_insert_of_line_eq_pair hA (fun a _ => hpair a b))]
    rintro z (rfl | hzA)
    · exact mem_lineUnion.mpr ⟨o, ho, z, refl_right o z, refl_right o z⟩
    · exact mem_lineUnion.mpr ⟨z, hzA, o, refl_left o b, refl_left z o⟩

/-- **Lemma 18.1.10.** Every `R`-module liner is affine. -/
theorem moduleLiner_isAffine (R : Type u) (X : Type u)
    [DivisionRing R] [AddCommGroup X] [Module R X] :
    letI := moduleLiner R X
    IsAffine X := by
  let := moduleLiner R X
  intro o x y p ⟨hpxy, hpox⟩
  by_cases hpoy : p ∈ line o y
  · refine ⟨p, hpoy, fun v hv => ?_⟩
    constructor
    · rintro rfl
      exact line_self_inter_eq_empty hpox
    · intro hdisj
      by_contra hne
      have hline : line v p = line o y := line_eq_of_mem hv hpoy (Ne.symm hne)
      have ho_inter : o ∈ line v p ∩ line o x := ⟨hline ▸ refl_left o y, refl_left o x⟩
      exact not_mem_of_inter_eq_empty hdisj ho_inter.1 ho_inter.2
  · have hyox : y ∉ line o x := by
      intro hy
      exact hpox (isFlat_line o x x (refl_right o x) y hy hpxy)
    have hpyx : p ∈ line y x := line_comm x y ▸ hpxy
    rcases mem_line_module_iff.mp hpyx with ⟨r, rfl⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      apply hpoy
      rw [zero_smul, add_zero]
      exact refl_right o y
    have hr1 : r ≠ 1 := by
      rintro rfl
      apply hpox
      have : y + (1 : R) • (x - y) = x := by rw [one_smul]; abel
      rw [this]
      exact refl_right o x
    refine ⟨y + r • (o - y), line_comm y o ▸ mem_line_module_iff.mpr ⟨r, rfl⟩, fun v hv => ?_⟩
    have hvy : v ∈ line y o := line_comm o y ▸ hv
    rcases mem_line_module_iff.mp hvy with ⟨s, rfl⟩
    by_cases hs0 : s = 0
    · subst hs0
      rw [zero_smul, add_zero]
      constructor
      · intro h
        exfalso
        have : r • (o - y) = 0 := by
          have := congrArg (· - y) h
          simpa using this
        rcases smul_eq_zero.mp this with h0 | hoy
        · exact hr0 h0
        · exact hyox (sub_eq_zero.mp hoy ▸ refl_left o x)
      · intro hdisj
        exfalso
        have hne : y ≠ y + r • (x - y) := fun h => hpoy (h ▸ refl_right o y)
        have hline : line y (y + r • (x - y)) = line y x :=
          line_eq_of_mem (refl_left y x) hpyx hne
        exact not_mem_of_inter_eq_empty hdisj
          (hline ▸ refl_right y x) (refl_right o x)
    · by_cases hs1 : s = 1
      · subst hs1
        have hvo : y + (1 : R) • (o - y) = o := by rw [one_smul]; abel
        rw [hvo]
        constructor
        · intro h
          exfalso
          have : (1 - r) • (o - y) = 0 := by
            rw [sub_smul, one_smul]
            have := congrArg (· - y) h
            simp only [add_sub_cancel_left] at this
            rw [this]
            abel
          rcases smul_eq_zero.mp this with h0 | hoy
          · exact hr1 (sub_eq_zero.mp h0).symm
          · exact hyox (sub_eq_zero.mp hoy ▸ refl_left o x)
        · intro hdisj
          exact False.elim (not_mem_of_inter_eq_empty hdisj (refl_left o _) (refl_left o x))
      · have hyxo : y ∉ line x o := line_comm o x ▸ hyox
        have hiff := moduleLiner_inter_line_eq_empty_iff (R := R) hyxo hr1 hs1
        rw [line_comm (y + r • (x - y)), line_comm x o] at hiff
        rw [hiff]
        constructor
        · intro h
          have : (r - s) • (o - y) = 0 := by
            rw [sub_smul]
            have := congrArg (· - y) h
            simpa only [add_sub_cancel_left] using sub_eq_zero.mpr this
          rcases smul_eq_zero.mp this with h0 | hoy
          · exact sub_eq_zero.mp h0
          · exact False.elim (hyox (sub_eq_zero.mp hoy ▸ refl_left o x))
        · rintro rfl; rfl

/-- **Lemma 18.1.11.** Every `R`-module liner is Desarguesian. -/
theorem moduleLiner_isDesarguesian (R : Type u) (X : Type u)
    [DivisionRing R] [AddCommGroup X] [Module R X] :
    letI := moduleLiner R X
    IsDesarguesian X := by
  let := moduleLiner R X
  rw [isDesarguesian_iff_hasAffineDesargues_of_isAffine (moduleLiner_isAffine R X)]
  intro P _ a b c a' b' c' _ _ _ _ _ _ hpersp hab hbc
  rcases hpersp with ⟨o, ho⟩
  have ha' : a' ∈ line o a := ho.2.2.2.2.2.1 ▸ refl_right o a'
  have hb' : b' ∈ line o b := ho.2.2.2.2.2.2.1 ▸ refl_right o b'
  have hc' : c' ∈ line o c := ho.2.2.2.2.2.2.2.1 ▸ refl_right o c'
  rcases mem_line_module_iff.mp ha' with ⟨r, hr⟩
  rcases mem_line_module_iff.mp hb' with ⟨s, hs⟩
  rcases mem_line_module_iff.mp hc' with ⟨t, ht⟩
  have hr1 : r ≠ 1 := by
    rintro rfl
    have haeq : a' = a := by rw [hr, one_smul]; abel
    exact not_mem_of_inter_eq_empty hab (refl_left a b) (haeq ▸ refl_left a' b')
  have hs1 : s ≠ 1 := by
    rintro rfl
    have hbeq : b' = b := by rw [hs, one_smul]; abel
    exact not_mem_of_inter_eq_empty hab (refl_right a b) (hbeq ▸ refl_right a' b')
  have ht1 : t ≠ 1 := by
    rintro rfl
    have hceq : c' = c := by rw [ht, one_smul]; abel
    exact not_mem_of_inter_eq_empty hbc (refl_right b c) (hceq ▸ refl_right b' c')
  rw [hr, hs, Set.inter_comm] at hab
  have hrs : r = s := (moduleLiner_inter_line_eq_empty_iff ho.o_not_mem_ab hr1 hs1).mp hab
  rw [hs, ht, Set.inter_comm] at hbc
  have hst : s = t := (moduleLiner_inter_line_eq_empty_iff ho.o_not_mem_bc hs1 ht1).mp hbc
  rw [hr, ht, Set.inter_comm]
  exact (moduleLiner_inter_line_eq_empty_iff ho.o_not_mem_ac hr1 ht1).mpr (hrs.trans hst)

/-- **Theorem 18.1.8.** Every `R`-module over a division ring `R` is a Desarguesian affine
regular liner. -/
theorem moduleLiner_isDesarguesian_affine_regular (R : Type u) (X : Type u)
    [DivisionRing R] [AddCommGroup X] [Module R X] :
    letI := moduleLiner R X
    IsDesarguesian X ∧ IsAffine X ∧ IsRegular X :=
  ⟨moduleLiner_isDesarguesian R X, moduleLiner_isAffine R X, moduleLiner_isRegular R X⟩

end ModuleGeometry

open scoped Cardinal

section ModuleScalars

variable {R : Type u} {X : Type u} [DivisionRing R] [AddCommGroup X] [Module R X]

/-- If `R ≠ {0, 1}`, then the module liner `X` is 3-long. -/
lemma moduleLiner_isLong_three (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1) :
    letI := moduleLiner R X
    IsLong X 3 := by
  let := moduleLiner R X
  rcases hR with ⟨r, hr0, hr1⟩
  rintro S ⟨a, b, hab, rfl⟩
  set c := a + r • (b - a)
  have hca : c ≠ a := by
    intro h
    have : r • (b - a) = 0 := by simpa [c] using congrArg (· - a) h
    rcases smul_eq_zero.mp this with h0 | hba
    · exact hr0 h0
    · exact hab (sub_eq_zero.mp hba).symm
  have hcb : c ≠ b := by
    intro h
    have : (r - 1) • (b - a) = 0 := by
      rw [sub_smul, one_smul]
      have h1 : r • (b - a) = b - a := by
        have := congrArg (· - a) h
        simpa [c] using this
      rw [h1, sub_self]
    rcases smul_eq_zero.mp this with h0 | hba
    · exact hr1 (sub_eq_zero.mp h0)
    · exact hab (sub_eq_zero.mp hba).symm
  have hsub : ({a, b, c} : Set X) ⊆ line a b := by
    rintro z (rfl | rfl | rfl)
    · exact refl_left z b
    · exact refl_right a z
    · exact mem_line_module_iff.mpr ⟨r, rfl⟩
  calc (3 : Cardinal.{u}) = #({a, b, c} : Set X) := (mk_triple_eq_three hab hca.symm hcb.symm).symm
    _ ≤ #(line a b) := Cardinal.mk_le_mk_of_subset hsub

/-- An `R`-module over `R ≠ {0, 1}` of rank `≥ 3` is an affine space. -/
lemma moduleLiner_isAffineSpace (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)
    (hrk : letI := moduleLiner R X; (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    letI := moduleLiner R X
    IsAffineSpace X :=
  ⟨moduleLiner_isLong_three hR, moduleLiner_isAffine R X, moduleLiner_isRegular R X, hrk⟩

/-- Translation preserves parallelism of lines in a module liner. -/
lemma moduleLiner_isParallel_translate (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)
    {a b : X} (hab : a ≠ b) (v : X) :
    letI := moduleLiner R X
    IsParallel (line a b) (line (a + v) (b + v)) := by
  let := moduleLiner R X
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular (moduleLiner_isRegular R X)).1).1.isKRanked 3
  have hab' : a + v ≠ b + v := fun h => hab (add_right_cancel h)
  rw [isParallel_lines_iff h3rk ⟨a, b, hab, rfl⟩ ⟨a + v, b + v, hab', rfl⟩]
  have hsub : line (a + v) (b + v) ⊆ flatHull (insert (a + v) (line a b)) := by
    rw [moduleLiner_flatHull_insert hR (isFlat_line a b) (refl_left a b)]
    intro z hz
    rcases mem_line_module_iff.mp hz with ⟨t, rfl⟩
    refine ⟨a + t • (b - a), mem_line_module_iff.mpr ⟨t, rfl⟩, 1, ?_⟩
    have hdiff : (b + v) - (a + v) = b - a := by abel
    rw [hdiff, one_smul]
    abel
  constructor
  · have hunion : line a b ∪ line (a + v) (b + v) ⊆ flatHull (insert (a + v) (line a b)) :=
      Set.union_subset (fun x hx => subset_flatHull _ (Set.mem_insert_of_mem _ hx)) hsub
    calc rank (line a b ∪ line (a + v) (b + v))
        ≤ rank (flatHull (insert (a + v) (line a b))) := rank_mono hunion
      _ = rank (insert (a + v) (line a b)) := rank_flatHull _
      _ = rank ({a + v, a, b} : Set X) := by
          rw [← rank_flatHull (insert (a + v) (line a b)), ← flatHull_pair a b,
            flatHull_insert_flatHull, rank_flatHull]
      _ ≤ #({a + v, a, b} : Set X) := rank_le_mk _
      _ ≤ 3 := mk_triple_le_three _ _ _
  · by_cases hinter : (line a b ∩ line (a + v) (b + v)).Nonempty
    · left
      rcases hinter with ⟨z, hz1, hz2⟩
      rcases mem_line_module_iff.mp hz1 with ⟨t, rfl⟩
      rcases mem_line_module_iff.mp hz2 with ⟨s, hs⟩
      have hv : v = (t - s) • (b - a) := by
        have hdiff : (b + v) - (a + v) = b - a := by abel
        rw [hdiff] at hs
        rw [sub_smul]
        have := congrArg (· - a) hs
        simp only [add_sub_cancel_left] at this
        have h2 : t • (b - a) - s • (b - a) = v := by
          have h3 : v + s • (b - a) = t • (b - a) := by
            have := congrArg (· - a) hs.symm
            simpa only [add_sub_cancel_left, add_assoc] using this
          rw [← h3]; abel
        exact h2.symm
      have hav : a + v ∈ line a b := mem_line_module_iff.mpr ⟨t - s, by rw [hv]⟩
      have hbv : b + v ∈ line a b :=
        mem_line_module_iff.mpr ⟨1 + (t - s), by rw [hv, add_smul, one_smul]; abel⟩
      exact (line_eq_of_mem hav hbv hab').symm
    · right
      exact Set.not_nonempty_iff_eq_empty.mp hinter

/-- Helper for **Claim 18.1.13**: in a module liner of rank `≥ 3`, for `e ≠ 0` and `s ≠ 0`,
`AffEquiv 0 (r • e) e 0 ((r * s) • e) (s • e)`. -/
private lemma moduleLiner_affEquiv_scale (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)
    (hrk : letI := moduleLiner R X; (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {e : X} (he : e ≠ 0) {r s : R} (hr0 : r ≠ 0) (hs0 : s ≠ 0) :
    letI := moduleLiner R X
    AffEquiv (0 : X) (r • e) e 0 ((r * s) • e) (s • e) := by
  let := moduleLiner R X
  have hAffSp : IsAffineSpace X := moduleLiner_isAffineSpace hR hrk
  have hse : s • e ≠ 0 := by
    intro h
    rcases smul_eq_zero.mp h with h0 | h1
    · exact hs0 h0
    · exact he h1
  by_cases hr1 : r = 1
  · subst hr1
    rw [one_smul, one_mul]
    exact AffEquiv.right_eq hAffSp he.symm hse.symm
  · have hex_u : ∃ u : X, u ∉ line (0 : X) e := by
      by_contra hall
      push Not at hall
      have huniv : (Set.univ : Set X) = line (0 : X) e := (Set.eq_univ_of_forall hall).symm
      have h2 : rank (Set.univ : Set X) = 2 := by
        rw [huniv]
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨0, e, he.symm, rfl⟩).2
      rw [h2] at hrk
      norm_num at hrk
    rcases hex_u with ⟨u, hu⟩
    have hu0 : u ≠ 0 := fun h => hu (h ▸ refl_left 0 e)
    have h0_not_eu : (0 : X) ∉ line e u := by
      intro h0
      exact hu (line_comm e 0 ▸ mem_line_right_of_mem h0 he)
    have hdisj1 : line (r • e) (r • u) ∩ line e u = ∅ := by
      have h := (moduleLiner_inter_line_eq_empty_iff (R := R) h0_not_eu hr1 hr1).mpr rfl
      simpa only [sub_zero, zero_add] using h
    have h0_not_use : (0 : X) ∉ line u (s • e) := by
      intro h0
      have hline : line 0 u = line u (s • e) :=
        line_eq_of_mem h0 (refl_left u (s • e)) hu0.symm
      have hse_mem : s • e ∈ line 0 u := hline ▸ refl_right u (s • e)
      have he_mem : e ∈ line 0 u := by
        rcases mem_line_module_iff.mp hse_mem with ⟨t, ht⟩
        rw [sub_zero, zero_add] at ht
        refine mem_line_module_iff.mpr ⟨s⁻¹ * t, ?_⟩
        rw [sub_zero, zero_add, mul_smul, ← ht, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      have hline2 : line 0 e = line 0 u := line_eq_of_mem (refl_left 0 u) he_mem he.symm
      exact hu (hline2 ▸ refl_right 0 u)
    have hdisj2 : line (r • u) ((r * s) • e) ∩ line u (s • e) = ∅ := by
      have h := (moduleLiner_inter_line_eq_empty_iff (R := R) h0_not_use hr1 hr1).mpr rfl
      simpa only [sub_zero, zero_add, mul_smul] using h
    have hpar1 : IsParallel (line (r • e) (r • u)) (line e u) := by
      rw [isParallel_lines_iff hAffSp.isKRanked_three
        ⟨r • e, r • u, fun h => h0_not_eu (by
          have : r • (e - u) = 0 := by rw [smul_sub, sub_eq_zero]; exact h
          rcases smul_eq_zero.mp this with h0 | heu
          · exact False.elim (hr0 h0)
          · exfalso; exact hu (sub_eq_zero.mp heu ▸ refl_right 0 e)), rfl⟩
        ⟨e, u, fun h => hu (h ▸ refl_right 0 e), rfl⟩]
      refine ⟨?_, Or.inr hdisj1⟩
      have hsub : line (r • e) (r • u) ∪ line e u ⊆ flatHull ({0, e, u} : Set X) := by
        refine Set.union_subset ?_ ?_
        · exact isFlat_flatHull _ (r • e)
            (isFlat_flatHull _ 0 (subset_flatHull _ (by simp)) e (subset_flatHull _ (by simp))
              (mem_line_module_iff.mpr ⟨r, by simp⟩))
            (r • u)
            (isFlat_flatHull _ 0 (subset_flatHull _ (by simp)) u (subset_flatHull _ (by simp))
              (mem_line_module_iff.mpr ⟨r, by simp⟩))
        · exact isFlat_flatHull _ e (subset_flatHull _ (by simp)) u (subset_flatHull _ (by simp))
      calc rank (line (r • e) (r • u) ∪ line e u)
          ≤ rank (flatHull ({0, e, u} : Set X)) := rank_mono hsub
        _ = rank ({0, e, u} : Set X) := rank_flatHull _
        _ ≤ #({0, e, u} : Set X) := rank_le_mk _
        _ ≤ 3 := mk_triple_le_three _ _ _
    have hpar2 : IsParallel (line (r • u) ((r * s) • e)) (line u (s • e)) := by
      rw [isParallel_lines_iff hAffSp.isKRanked_three
        ⟨r • u, (r * s) • e, fun h => by
          have : r • (u - s • e) = 0 := by rw [smul_sub, ← mul_smul, sub_eq_zero]; exact h
          rcases smul_eq_zero.mp this with h0 | huse
          · exact hr0 h0
          · exact hu (sub_eq_zero.mp huse ▸ mem_line_module_iff.mpr ⟨s, by simp⟩), rfl⟩
        ⟨u, s • e, fun h => hu (h ▸ mem_line_module_iff.mpr ⟨s, by simp⟩), rfl⟩]
      refine ⟨?_, Or.inr hdisj2⟩
      have hsub : line (r • u) ((r * s) • e) ∪ line u (s • e) ⊆
          flatHull ({0, u, s • e} : Set X) := by
        refine Set.union_subset ?_ ?_
        · exact isFlat_flatHull _ (r • u)
            (isFlat_flatHull _ 0 (subset_flatHull _ (by simp)) u (subset_flatHull _ (by simp))
              (mem_line_module_iff.mpr ⟨r, by simp⟩))
            ((r * s) • e)
            (isFlat_flatHull _ 0 (subset_flatHull _ (by simp)) (s • e) (subset_flatHull _ (by simp))
              (mem_line_module_iff.mpr ⟨r, by simp [mul_smul]⟩))
        · exact isFlat_flatHull _ u (subset_flatHull _ (by simp)) (s • e)
            (subset_flatHull _ (by simp))
      calc rank (line (r • u) ((r * s) • e) ∪ line u (s • e))
          ≤ rank (flatHull ({0, u, s • e} : Set X)) := rank_mono hsub
        _ = rank ({0, u, s • e} : Set X) := rank_flatHull _
        _ ≤ #({0, u, s • e} : Set X) := rank_le_mk _
        _ ≤ 3 := mk_triple_le_three _ _ _
    have ht_e : IsLineTriple (0 : X) (r • e) e :=
      ⟨he.symm, mem_line_module_iff.mpr ⟨r, by simp⟩⟩
    have ht_u : IsLineTriple (0 : X) (r • u) u :=
      ⟨hu0.symm, mem_line_module_iff.mpr ⟨r, by simp⟩⟩
    have ht_se : IsLineTriple (0 : X) ((r * s) • e) (s • e) :=
      ⟨hse.symm, mem_line_module_iff.mpr ⟨r, by simp [mul_smul]⟩⟩
    have h1 : AffEquiv (0 : X) (r • e) e 0 (r • u) u := by
      rw [affEquiv_iff_affChain hAffSp ht_e ht_u]
      refine ⟨1, fun _ => 0, fun i => if i = 0 then r • e else r • u,
        fun i => if i = 0 then e else u, fun _ => line e u,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i hi
        interval_cases i
        · exact ht_e
        · exact ht_u
      · intro i hi0 hi1
        have hi : i = 1 := le_antisymm hi1 hi0
        subst hi
        refine ⟨⟨e, u, fun h => hu (h ▸ refl_right 0 e), rfl⟩, ?_, hpar1.1,
          (isParallel_refl _).1, fun h => hu (h ▸ refl_right 0 u)⟩
        rw [line_self]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
    have h2 : AffEquiv (0 : X) (r • u) u 0 ((r * s) • e) (s • e) := by
      rw [affEquiv_iff_affChain hAffSp ht_u ht_se]
      refine ⟨1, fun _ => 0, fun i => if i = 0 then r • u else (r * s) • e,
        fun i => if i = 0 then u else s • e, fun _ => line u (s • e),
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i hi
        interval_cases i
        · exact ht_u
        · exact ht_se
      · intro i hi0 hi1
        have hi : i = 1 := le_antisymm hi1 hi0
        subst hi
        refine ⟨⟨u, s • e, fun h => hu (h ▸ mem_line_module_iff.mpr ⟨s, by simp⟩), rfl⟩,
          ?_, hpar2.1, (isParallel_refl _).1, fun h => ?_⟩
        · rw [line_self]
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          subst hx
          exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
        · have hmem : u ∈ line 0 (s • e) := h ▸ refl_right 0 u
          have hline : line 0 (s • e) = line 0 e :=
            line_eq_of_mem (refl_left 0 e) (mem_line_module_iff.mpr ⟨s, by simp⟩) hse.symm
          exact hu (hline ▸ hmem)
    exact h1.trans hu0.symm h2

/-- **Proposition 18.1.12.** Let `X` be an `R`-module over a division ring `R ≠ {0, 1}` with
`3 ≤ rank (Set.univ : Set X)`. Then the scalar division ring `Scalar X` of the Desarguesian
affine space `X` is isomorphic to `R`. -/
noncomputable def moduleLiner_scalarRingEquiv
    (hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1)
    (hrk : letI := moduleLiner R X; (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    letI := moduleLiner R X
    have hAffSp : IsAffineSpace X := moduleLiner_isAffineSpace hR hrk
    have hTh : IsThalesian X :=
      isThalesian_of_isDesarguesian_isProclus (moduleLiner_isDesarguesian R X)
        (isProclus_of_isPlayfair hAffSp.isPlayfair)
    letI := thalesianScalarDivisionRing hAffSp hTh
    R ≃+* Scalar X := by
  letI := moduleLiner R X
  have hAffSp : IsAffineSpace X := moduleLiner_isAffineSpace hR hrk
  have hDes : IsDesarguesian X := moduleLiner_isDesarguesian R X
  have hTh : IsThalesian X :=
    isThalesian_of_isDesarguesian_isProclus hDes (isProclus_of_isPlayfair hAffSp.isPlayfair)
  letI := thalesianScalarDivisionRing hAffSp hTh
  have hex_e : ∃ e : X, e ≠ 0 := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set X) = {0} := (Set.eq_univ_of_forall hall).symm
    have h1 : rank (Set.univ : Set X) = 1 := by rw [huniv, rank_singleton]
    rw [h1] at hrk
    norm_num at hrk
  let e : X := Classical.choose hex_e
  have he : e ≠ 0 := Classical.choose_spec hex_e
  have hF_isScalar : ∀ r : R, IsScalar (portion (0 : X) (r • e) e) := fun r =>
    ⟨0, r • e, e,
      (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes 0 (r • e) e
        ⟨he.symm, mem_line_module_iff.mpr ⟨r, by simp⟩⟩, rfl⟩
  let F : R → Scalar X := fun r => ⟨portion (0 : X) (r • e) e, hF_isScalar r⟩
  have hFinj : Function.Injective F := by
    intro r s hrs
    have hpeq : portion (0 : X) (r • e) e = portion (0 : X) (s • e) e := congrArg Subtype.val hrs
    have hmem : (0, r • e, e) ∈ portion (0 : X) (s • e) e :=
      hpeq ▸ mem_portion_self hAffSp ⟨he.symm, mem_line_module_iff.mpr ⟨r, by simp⟩⟩
    have huniq := (isDesarguesian_iff_existsUnique_affEquiv hAffSp).mp hDes 0 (s • e) e 0 e
      ⟨he.symm, mem_line_module_iff.mpr ⟨s, by simp⟩⟩ he.symm
    have hre : r • e = s • e :=
      huniq.unique ⟨mem_line_module_iff.mpr ⟨r, by simp⟩, hmem.2⟩
        ⟨mem_line_module_iff.mpr ⟨s, by simp⟩,
          AffEquiv.refl hAffSp ⟨he.symm, mem_line_module_iff.mpr ⟨s, by simp⟩⟩⟩
    have : (r - s) • e = 0 := by rw [sub_smul, hre, sub_self]
    rcases smul_eq_zero.mp this with h0 | h1
    · exact sub_eq_zero.mp h0
    · exact False.elim (he h1)
  have hFsurj : Function.Surjective F := by
    rintro ⟨σ, hσ⟩
    rcases (hσ.existsUnique_mem he.symm).exists with ⟨y, hy⟩
    have hlt := hσ.isPortion.isLineTriple_of_mem hy
    rcases mem_line_module_iff.mp hlt.2 with ⟨r, rfl⟩
    refine ⟨r, Subtype.ext ?_⟩
    simpa only [sub_zero, zero_add, F] using hσ.isPortion.portion_eq_of_mem hAffSp hy
  exact RingEquiv.mk (Equiv.ofBijective F ⟨hFinj, hFsurj⟩)
    (fun r s => Subtype.ext (by
      -- Claim 18.1.13
      change portion (0 : X) ((r * s) • e) e =
        portionMul (portion (0 : X) (r • e) e) (portion (0 : X) (s • e) e)
      by_cases hr0 : r = 0
      · subst hr0
        rw [zero_mul, zero_smul, ← zeroScalar_eq_portion hAffSp he.symm]
        exact ((portionMul_zero_and_zero_mul hAffSp (hF_isScalar s).isPortion).2).symm
      · by_cases hs0 : s = 0
        · subst hs0
          rw [mul_zero, zero_smul, ← zeroScalar_eq_portion hAffSp he.symm, portionMul_zeroScalar]
        · have haff := moduleLiner_affEquiv_scale hR hrk he hr0 hs0
          have hse : s • e ≠ 0 := fun h =>
            (smul_eq_zero.mp h).elim hs0 he
          have h1 : (0, (r * s) • e, s • e) ∈ portion (0 : X) (r • e) e :=
            ⟨⟨hse.symm, mem_line_module_iff.mpr ⟨r, by simp [mul_smul]⟩⟩, haff.symm hAffSp⟩
          have h2 : (0, s • e, e) ∈ portion (0 : X) (s • e) e :=
            mem_portion_self hAffSp ⟨he.symm, mem_line_module_iff.mpr ⟨s, by simp⟩⟩
          exact (portionMul_eq_portion hAffSp (hF_isScalar r).isPortion
            (hF_isScalar s).isPortion (Or.inl (hF_isScalar r)) h1 h2).symm))
    (fun r s => Subtype.ext (by
      -- Claim 18.1.14
      change portion (0 : X) ((r + s) • e) e =
        thalesianScalarAdd (portion (0 : X) (r • e) e) (portion (0 : X) (s • e) e)
      by_cases hr0 : r = 0
      · subst hr0
        rw [zero_add, zero_smul, ← zeroScalar_eq_portion hAffSp he.symm,
          thalesianScalarAdd_comm hAffSp hTh (zeroScalar_isScalar hAffSp) (hF_isScalar s),
          thalesianScalarAdd_zero hAffSp hTh (hF_isScalar s)]
      · by_cases hs0 : s = 0
        · subst hs0
          rw [add_zero, zero_smul, ← zeroScalar_eq_portion hAffSp he.symm,
            thalesianScalarAdd_zero hAffSp hTh (hF_isScalar r)]
        · have hex_u : ∃ u : X, u ∉ line (0 : X) e := by
            by_contra hall
            push Not at hall
            have huniv : (Set.univ : Set X) = line (0 : X) e := (Set.eq_univ_of_forall hall).symm
            have h2 : rank (Set.univ : Set X) = 2 := by
              rw [huniv]
              exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨0, e, he.symm, rfl⟩).2
            rw [h2] at hrk
            norm_num at hrk
          rcases hex_u with ⟨u, hu⟩
          have hu0 : u ≠ 0 := fun h => hu (h ▸ refl_left 0 e)
          set v := u + s • e
          have hse : s • e ≠ 0 := fun h => (smul_eq_zero.mp h).elim hs0 he
          have hline_se : line (0 : X) (s • e) = line (0 : X) e :=
            line_eq_of_mem (refl_left 0 e) (mem_line_module_iff.mpr ⟨s, by simp⟩) hse.symm
          have hdisj_uv : line (0 : X) (s • e) ∩ line u v = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro z ⟨hz1, hz2⟩
            rw [hline_se] at hz1
            rcases mem_line_module_iff.mp hz1 with ⟨t, rfl⟩
            rcases mem_line_module_iff.mp hz2 with ⟨w, hw⟩
            apply hu
            refine mem_line_module_iff.mpr ⟨t - w * s, ?_⟩
            rw [sub_zero, zero_add] at hw ⊢
            have hvu : v - u = s • e := by simp only [v]; abel
            rw [hvu, ← mul_smul] at hw
            rw [sub_smul, hw]
            abel
          have hpar_ou : IsParallel (line (0 : X) u) (line (s • e) v) := by
            have h := moduleLiner_isParallel_translate hR hu0.symm (s • e)
            simpa only [zero_add, v] using h
          have hvec1 : vec (0 : X) (s • e) = vec u v :=
            vec_eq_of_isParallel_of_disjoint hAffSp hpar_ou hdisj_uv
          have hline_rs : line (r • e) ((r + s) • e) = line (0 : X) e := by
            have hne : r • e ≠ (r + s) • e := by
              intro h
              have : s • e = 0 := by
                rw [add_smul] at h
                have := congrArg (· - r • e) h
                simpa using this.symm
              exact hse this
            exact line_eq_of_mem (mem_line_module_iff.mpr ⟨r, by simp⟩)
              (mem_line_module_iff.mpr ⟨r + s, by simp⟩) hne
          have hdisj_uv2 : line u v ∩ line (r • e) ((r + s) • e) = ∅ := by
            rw [hline_rs, Set.inter_comm, ← hline_se]
            exact hdisj_uv
          have hure : u ≠ r • e := fun h => hu (h ▸ mem_line_module_iff.mpr ⟨r, by simp⟩)
          have hpar_ur : IsParallel (line u (r • e)) (line v ((r + s) • e)) := by
            have h := moduleLiner_isParallel_translate hR hure (s • e)
            have hrse : r • e + s • e = (r + s) • e := (add_smul r s e).symm
            simpa only [v, hrse] using h
          have hvec2 : vec u v = vec (r • e) ((r + s) • e) :=
            vec_eq_of_isParallel_of_disjoint hAffSp hpar_ur hdisj_uv2
          have hall_fun := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
          have hfun_r : IsFunVector (vec (0 : X) (r • e)) := hall_fun _ ⟨0, r • e, rfl⟩
          have hfun_rs : IsFunVector (vec (r • e) ((r + s) • e)) :=
            hall_fun _ ⟨r • e, (r + s) • e, rfl⟩
          have hsum : vecAdd (vec (0 : X) (r • e)) (vec (0 : X) (s • e)) =
              vec (0 : X) ((r + s) • e) := by
            rw [hvec1, hvec2, vecAdd_vec hAffSp hfun_r hfun_rs]
          exact (thalesianScalarAdd_eq_portion hAffSp hTh (hF_isScalar r) (hF_isScalar s)
            he.symm (mem_portion_self hAffSp ⟨he.symm, mem_line_module_iff.mpr ⟨r, by simp⟩⟩)
            (mem_portion_self hAffSp ⟨he.symm, mem_line_module_iff.mpr ⟨s, by simp⟩⟩)
            hsum).1.symm))

end ModuleScalars

end Liner
