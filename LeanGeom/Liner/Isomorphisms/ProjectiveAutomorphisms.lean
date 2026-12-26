import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Span.Basic
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Completion
import LeanGeom.Liner.Desargues
import LeanGeom.Liner.Thales
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.Isomorphisms.ModuleGeometry
import LeanGeom.Liner.Isomorphisms.AffineIsomorphisms
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces

/-!
# Automorphisms of Desarguesian Projective Spaces (Chapter 18, §18.4)

This file formalizes §18.4 of *Liner Geometry*:
- **Theorem 18.4.1**: every bijection between maximal independent sets in `ProjSpace R X`
  extends to an automorphism of `ProjSpace R X`.
- **Theorem 18.4.2**: every bijection between maximal independent sets in a Desarguesian
  projective space extends to an automorphism.
- **Corollary 18.4.3** and **Corollary 18.4.4**: transitivity of automorphisms on hyperplanes
  (preserving a common subflat) and isomorphism of hyperplane complements.
- **Corollary 18.4.5** and **Theorem 18.4.6**: two Desarguesian (more generally, Thalesian)
  affine spaces are isomorphic iff their spread completions are isomorphic.
- `ProjScalar`: the scalar corps of a projective space, and **Proposition 18.4.7**:
  for an `R`-module `X` with `3 ≤ rank (ProjSpace R X)`, `ProjScalar (ProjSpace R X) ≃+* R`.
-/

namespace Liner

universe u

open scoped Cardinal

section ProjSpaceAutomorphisms

variable {R : Type u} {X : Type u} [DivisionRing R] [AddCommGroup X] [Module R X]

/-- **Theorem 18.4.1.** Every bijection `F : ℬ ≃ ℬ'` between maximal independent sets in
`ProjSpace R X` extends to an automorphism `Φ : LinerEquiv (ProjSpace R X) (ProjSpace R X)`. -/
theorem exists_projSpace_aut_of_maximalIndependent_equiv
    {ℬ ℬ' : Set (ProjSpace R X)}
    (hℬ : letI := projSpaceLiner R X; IsMaximalRelIndependent ∅ Set.univ ℬ)
    (hℬ' : letI := projSpaceLiner R X; IsMaximalRelIndependent ∅ Set.univ ℬ')
    (F : ℬ ≃ ℬ') :
    letI := projSpaceLiner R X
    ∃ Φ : LinerEquiv (ProjSpace R X) (ProjSpace R X), ∀ L : ℬ, Φ L.1 = (F L).1 := by
  let := projSpaceLiner R X
  let pick : ℬ → X := fun L => Classical.choose L.1.2
  have hpick0 : ∀ L : ℬ, pick L ≠ 0 := fun L => (Classical.choose_spec L.1.2).1
  have hpick_eq : ∀ L : ℬ, L.1.1 = Submodule.span R {pick L} :=
    fun L => (Classical.choose_spec L.1.2).2
  let pick' : ℬ' → X := fun L => Classical.choose L.1.2
  have hpick'0 : ∀ L : ℬ', pick' L ≠ 0 := fun L => (Classical.choose_spec L.1.2).1
  have hpick'_eq : ∀ L : ℬ', L.1.1 = Submodule.span R {pick' L} :=
    fun L => (Classical.choose_spec L.1.2).2
  let B : Set X := Set.range pick
  let B' : Set X := Set.range pick'
  have hpick_inj : Function.Injective pick := fun L₁ L₂ h =>
    Subtype.ext (Subtype.ext ((hpick_eq L₁).trans (by rw [h, ← hpick_eq L₂])))
  have hpick'_inj : Function.Injective pick' := fun L₁ L₂ h =>
    Subtype.ext (Subtype.ext ((hpick'_eq L₁).trans (by rw [h, ← hpick'_eq L₂])))
  have hB_base : IsRBase (R := R) B := by
    have h0 : (0 : X) ∉ B := by rintro ⟨L, hL⟩; exact hpick0 L hL
    have hdist : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Submodule.span R {a} ≠ Submodule.span R {b} := by
      rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩ hne heq
      apply hne
      have : L₁ = L₂ :=
        Subtype.ext (Subtype.ext ((hpick_eq L₁).trans (heq.trans (hpick_eq L₂).symm)))
      rw [this]
    have hℙB : {L : ProjSpace R X | ∃ b ∈ B, L.1 = Submodule.span R {b}} = ℬ := by
      ext L
      constructor
      · rintro ⟨_, ⟨L', rfl⟩, hL⟩
        exact (Subtype.ext (hL.trans (hpick_eq L').symm)) ▸ L'.2
      · intro hL
        exact ⟨pick ⟨L, hL⟩, ⟨⟨L, hL⟩, rfl⟩, hpick_eq ⟨L, hL⟩⟩
    exact ((isRBase_tfae (R := R) B).out 3 1).mp (And.intro h0 (And.intro hdist (hℙB.symm ▸ hℬ)))
  have hB'_base : IsRBase (R := R) B' := by
    have h0 : (0 : X) ∉ B' := by rintro ⟨L, hL⟩; exact hpick'0 L hL
    have hdist : ∀ a ∈ B', ∀ b ∈ B', a ≠ b → Submodule.span R {a} ≠ Submodule.span R {b} := by
      rintro _ ⟨L₁, rfl⟩ _ ⟨L₂, rfl⟩ hne heq
      apply hne
      have : L₁ = L₂ :=
        Subtype.ext (Subtype.ext ((hpick'_eq L₁).trans (heq.trans (hpick'_eq L₂).symm)))
      rw [this]
    have hℙB' : {L : ProjSpace R X | ∃ b ∈ B', L.1 = Submodule.span R {b}} = ℬ' := by
      ext L
      constructor
      · rintro ⟨_, ⟨L', rfl⟩, hL⟩
        exact (Subtype.ext (hL.trans (hpick'_eq L').symm)) ▸ L'.2
      · intro hL
        exact ⟨pick' ⟨L, hL⟩, ⟨⟨L, hL⟩, rfl⟩, hpick'_eq ⟨L, hL⟩⟩
    exact ((isRBase_tfae (R := R) B').out 3 1).mp
      (And.intro h0 (And.intro hdist (hℙB'.symm ▸ hℬ')))
  let eB : ℬ ≃ B := Equiv.ofBijective (fun L => ⟨pick L, L, rfl⟩)
    ⟨fun L₁ L₂ h => hpick_inj (congrArg Subtype.val h), fun ⟨_, L, rfl⟩ => ⟨L, rfl⟩⟩
  let eB' : ℬ' ≃ B' := Equiv.ofBijective (fun L => ⟨pick' L, L, rfl⟩)
    ⟨fun L₁ L₂ h => hpick'_inj (congrArg Subtype.val h), fun ⟨_, L, rfl⟩ => ⟨L, rfl⟩⟩
  let f : B ≃ B' := (eB.symm.trans F).trans eB'
  let c : X → (B →₀ R) := fun x => Classical.choose (hB_base x)
  have hc_spec : ∀ x : X, (c x).sum (fun b r => r • (b : X)) = x :=
    fun x => (Classical.choose_spec (hB_base x)).1
  have hc_uniq : ∀ (x : X) (g : B →₀ R), g.sum (fun b r => r • (b : X)) = x → g = c x :=
    fun x g hg => (Classical.choose_spec (hB_base x)).2 g hg
  let c' : X → (B' →₀ R) := fun x => Classical.choose (hB'_base x)
  have hc'_spec : ∀ x : X, (c' x).sum (fun b r => r • (b : X)) = x :=
    fun x => (Classical.choose_spec (hB'_base x)).1
  have hc'_uniq : ∀ (x : X) (g : B' →₀ R), g.sum (fun b r => r • (b : X)) = x → g = c' x :=
    fun x g hg => (Classical.choose_spec (hB'_base x)).2 g hg
  let fBar : X → X := fun x => (c x).sum (fun b r => r • ((f b : B') : X))
  let gBar : X → X := fun y => (c' y).sum (fun b' r => r • ((f.symm b' : B) : X))
  have hfBar_add : ∀ x y : X, fBar (x + y) = fBar x + fBar y := by
    intro x y
    have hxy : c (x + y) = c x + c y := by
      refine (hc_uniq (x + y) (c x + c y) ?_).symm
      rw [Finsupp.sum_add_index' (fun b => zero_smul R b.1) (fun b r s => add_smul r s b.1),
        hc_spec x, hc_spec y]
    dsimp only [fBar]
    rw [hxy, Finsupp.sum_add_index' (fun b => zero_smul R (f b).1)
      (fun b r s => add_smul r s (f b).1)]
  have hfBar_smul : ∀ (r : R) (x : X), fBar (r • x) = r • fBar x := by
    intro r x
    have hrx : c (r • x) = (c x).mapRange (r * ·) (mul_zero r) := by
      refine (hc_uniq (r • x) ((c x).mapRange (r * ·) (mul_zero r)) ?_).symm
      rw [Finsupp.sum_mapRange_index (fun b => zero_smul R b.1)]
      simp only [Finsupp.sum, mul_smul, ← Finset.smul_sum]
      exact congrArg (r • ·) (hc_spec x)
    dsimp only [fBar]
    rw [hrx, Finsupp.sum_mapRange_index (fun b => zero_smul R (f b).1)]
    simp only [Finsupp.sum, mul_smul, ← Finset.smul_sum]
  have hfg : ∀ x : X, gBar (fBar x) = x := by
    intro x
    have hc'f : c' (fBar x) = (c x).equivMapDomain f := by
      refine (hc'_uniq (fBar x) ((c x).equivMapDomain f) ?_).symm
      rw [Finsupp.sum_equivMapDomain]
    dsimp only [gBar]
    rw [hc'f, Finsupp.sum_equivMapDomain]
    simpa only [Equiv.symm_apply_apply] using hc_spec x
  have hgf : ∀ y : X, fBar (gBar y) = y := by
    intro y
    have hcg : c (gBar y) = (c' y).equivMapDomain f.symm := by
      refine (hc_uniq (gBar y) ((c' y).equivMapDomain f.symm) ?_).symm
      rw [Finsupp.sum_equivMapDomain]
    dsimp only [fBar]
    rw [hcg, Finsupp.sum_equivMapDomain]
    simpa only [Equiv.apply_symm_apply] using hc'_spec y
  let eX : X ≃ₗ[R] X :=
    { toFun := fBar
      invFun := gBar
      left_inv := hfg
      right_inv := hgf
      map_add' := hfBar_add
      map_smul' := hfBar_smul }
  have hmap_span : ∀ b : X, Submodule.map (eX : X →ₗ[R] X) (Submodule.span R {b}) =
      Submodule.span R {eX b} := by
    intro b
    rw [Submodule.map_span, Set.image_singleton]
    rfl
  have hmap_mem : ∀ L : ProjSpace R X,
      ∃ b : X, b ≠ 0 ∧ Submodule.map (eX : X →ₗ[R] X) L.1 = Submodule.span R {b} := by
    intro L
    rcases L.2 with ⟨b, hb0, hLeq⟩
    refine ⟨eX b, fun h => hb0 (eX.injective (h.trans eX.map_zero.symm)), ?_⟩
    rw [hLeq, hmap_span]
  have hmap_symm_mem : ∀ L : ProjSpace R X,
      ∃ b : X, b ≠ 0 ∧ Submodule.map (eX.symm : X →ₗ[R] X) L.1 = Submodule.span R {b} := by
    intro L
    rcases L.2 with ⟨b, hb0, hLeq⟩
    refine ⟨eX.symm b, fun h => hb0 (eX.symm.injective (h.trans eX.symm.map_zero.symm)), ?_⟩
    rw [hLeq, Submodule.map_span, Set.image_singleton]
    rfl
  let ΦEquiv : ProjSpace R X ≃ ProjSpace R X :=
    { toFun := fun L => ⟨Submodule.map (eX : X →ₗ[R] X) L.1, hmap_mem L⟩
      invFun := fun L => ⟨Submodule.map (eX.symm : X →ₗ[R] X) L.1, hmap_symm_mem L⟩
      left_inv := fun L => Subtype.ext (by ext x; simp)
      right_inv := fun L => Subtype.ext (by ext x; simp) }
  let Φ : LinerEquiv (ProjSpace R X) (ProjSpace R X) :=
    { toEquiv := ΦEquiv
      map_L_iff := by
        intro A B C
        change Submodule.map (eX : X →ₗ[R] X) B.1 ≤
          Submodule.map (eX : X →ₗ[R] X) A.1 ⊔ Submodule.map (eX : X →ₗ[R] X) C.1 ↔
          B.1 ≤ A.1 ⊔ C.1
        rw [← Submodule.map_sup]
        constructor
        · intro h x hx
          have hmem : eX x ∈ Submodule.map (eX : X →ₗ[R] X) (A.1 ⊔ C.1) := h ⟨x, hx, rfl⟩
          rcases hmem with ⟨y, hy, hyx⟩
          exact (eX.injective hyx) ▸ hy
        · intro h
          exact Submodule.map_mono h }
  refine ⟨Φ, fun L => Subtype.ext ?_⟩
  change Submodule.map (eX : X →ₗ[R] X) L.1 = (F L).1.1
  rw [hpick_eq L, hmap_span, hpick'_eq (F L)]
  have heX_pick : eX (pick L) = pick' (F L) := by
    change fBar (pick L) = pick' (F L)
    have hcp : c (pick L) = Finsupp.single (eB L) 1 := by
      refine (hc_uniq (pick L) (Finsupp.single (eB L) 1) ?_).symm
      rw [Finsupp.sum_single_index (h := fun (b : B) (r : R) => r • (b : X))
        (zero_smul R _), one_smul]
      rfl
    dsimp only [fBar]
    rw [hcp, Finsupp.sum_single_index (h := fun (b : B) (r : R) => r • ((f b : B') : X))
      (zero_smul R _), one_smul]
    simp only [f, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [heX_pick]

end ProjSpaceAutomorphisms

section DesarguesianProjAutomorphisms

variable {X : Type u} [Liner X]

/-- **Theorem 18.4.2.** Every bijection `φ : M ≃ M'` between maximal independent sets in a
Desarguesian projective space `X` extends to an automorphism `Φ : LinerEquiv X X`. -/
theorem exists_aut_of_maximalIndependent_equiv
    (h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))
    (hDes : IsDesarguesian X)
    {M M' : Set X}
    (hM : IsMaximalRelIndependent ∅ (Set.univ : Set X) M)
    (hM' : IsMaximalRelIndependent ∅ (Set.univ : Set X) M')
    (φ : M ≃ M') :
    ∃ Φ : LinerEquiv X X, ∀ x : M, Φ x.1 = (φ x).1 := by
  obtain ⟨R, _, V, _, _, ⟨e⟩⟩ :=
    (isDesarguesian_iff_equiv_projSpace h3 hProj hrk).mp hDes
  let := projSpaceLiner R V
  have hmax_img : ∀ {S : Set X}, IsMaximalRelIndependent ∅ Set.univ S →
      IsMaximalRelIndependent ∅ (Set.univ : Set (ProjSpace R V)) (e '' S) := by
    intro S hS
    refine ⟨Set.subset_univ _, ?_, fun J hSJ _ hJ => ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ hmem
      rw [Set.empty_union] at hmem
      have hsub : e '' S \ {e a} = e '' (S \ {a}) := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hne⟩
          exact ⟨x, ⟨hx, fun h => hne (congrArg e h)⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, fun h => hne (e.injective h)⟩
      rw [hsub, ← image_flatHull e] at hmem
      rcases hmem with ⟨x, hx, hxe⟩
      have hxa : x = a := e.injective hxe
      exact hS.2.1 a ha (by rw [Set.empty_union]; exact hxa ▸ hx)
    · have hS' : S ⊆ e.symm '' J := by
        intro x hx
        exact ⟨e x, hSJ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      have hind' : IsRelIndependent (∅ : Set X) (e.symm '' J) := by
        rintro _ ⟨y, hy, rfl⟩ hmem
        rw [Set.empty_union] at hmem
        have hsub : e.symm '' J \ {e.symm y} = e.symm '' (J \ {y}) := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨z, hz, rfl⟩, hne⟩
            exact ⟨z, ⟨hz, fun h => hne (congrArg e.symm h)⟩, rfl⟩
          · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
            exact ⟨⟨z, hz, rfl⟩, fun h => hne (e.symm.injective h)⟩
        rw [hsub, ← image_flatHull e.symm] at hmem
        rcases hmem with ⟨z, hz, hzy⟩
        have hzy' : z = y := e.symm.injective hzy
        exact hJ y hy (by rw [Set.empty_union]; exact hzy' ▸ hz)
      have heq := hS.2.2 (e.symm '' J) hS' (Set.subset_univ _) hind'
      rw [heq]
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [e.apply_symm_apply]; exact hz
      · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  let eM : M ≃ (e '' M : Set (ProjSpace R V)) :=
    Equiv.ofBijective (fun x => ⟨e x.1, x.1, x.2, rfl⟩)
      ⟨fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let eM' : M' ≃ (e '' M' : Set (ProjSpace R V)) :=
    Equiv.ofBijective (fun x => ⟨e x.1, x.1, x.2, rfl⟩)
      ⟨fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
  let F : (e '' M : Set (ProjSpace R V)) ≃ (e '' M' : Set (ProjSpace R V)) :=
    (eM.symm.trans φ).trans eM'
  obtain ⟨Ψ, hΨ⟩ := exists_projSpace_aut_of_maximalIndependent_equiv
    (hmax_img hM) (hmax_img hM') F
  refine ⟨{ toEquiv := (e.toEquiv.trans Ψ.toEquiv).trans e.toEquiv.symm
            map_L_iff := fun {x y z} => by
              change L (e.symm (Ψ (e x))) (e.symm (Ψ (e y))) (e.symm (Ψ (e z))) ↔ L x y z
              rw [e.symm.map_L_iff, Ψ.map_L_iff, e.map_L_iff] }, fun x => ?_⟩
  change e.symm (Ψ (e x.1)) = (φ x).1
  have h1 := hΨ (eM x)
  simp only [F, Equiv.trans_apply, Equiv.symm_apply_apply] at h1
  change Ψ (e x.1) = e (φ x).1 at h1
  rw [h1, e.symm_apply_apply]

/-- **Corollary 18.4.3.** For any hyperplanes `H, H'` in a Desarguesian projective space `X`
and any flat `P ⊆ H ∩ H'`, there exists an automorphism `Φ : LinerEquiv X X` such that
`Φ '' P = P` and `Φ '' H = H'`. -/
theorem exists_aut_fix_flat_map_hyperplane
    (h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))
    (hDes : IsDesarguesian X)
    {H H' P : Set X} (hH : IsHyperplane H Set.univ) (hH' : IsHyperplane H' Set.univ)
    (hP : IsFlat P) (hPH : P ⊆ H) (hPH' : P ⊆ H') :
    ∃ Φ : LinerEquiv X X, Φ '' P = P ∧ Φ '' H = H' := by
  have hEx : HasExchange X := (isRanked_and_hasExchange_of_isProjective hProj).2
  have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProjective hProj).1
  obtain ⟨A, _, hAmax⟩ := exists_maximal_relIndependent (∅ : Set X) P
    (Set.empty_subset P) (fun _ h => False.elim h)
  have hA_span : flatHull A = P := by
    apply Set.Subset.antisymm (flatHull_minimal hP hAmax.1)
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hAmax
    simpa only [Set.empty_union] using this
  obtain ⟨B, hAB, hBmax⟩ := exists_maximal_relIndependent (∅ : Set X) H
    (hAmax.1.trans hPH) hAmax.2.1
  obtain ⟨B', hAB', hB'max⟩ := exists_maximal_relIndependent (∅ : Set X) H'
    (hAmax.1.trans hPH') hAmax.2.1
  have hB_span : flatHull B = H := by
    apply Set.Subset.antisymm (flatHull_minimal hH.1 hBmax.1)
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hBmax
    simpa only [Set.empty_union] using this
  have hB'_span : flatHull B' = H' := by
    apply Set.Subset.antisymm (flatHull_minimal hH'.1 hB'max.1)
    have := subset_flatHull_union_of_isMaximalRelIndependent
      (hasKExchange_of_hasExchange hEx _) hB'max
    simpa only [Set.empty_union] using this
  have hex_b : ∃ b : X, b ∉ H := by
    by_contra hall; push Not at hall
    exact hH.2.2.1.ne (Set.eq_univ_of_forall hall)
  have hex_b' : ∃ b' : X, b' ∉ H' := by
    by_contra hall; push Not at hall
    exact hH'.2.2.1.ne (Set.eq_univ_of_forall hall)
  rcases hex_b with ⟨b, hbH⟩
  rcases hex_b' with ⟨b', hb'H'⟩
  have hb_not_B : b ∉ B := fun hbB => hbH (hBmax.1 hbB)
  have hb'_not_B' : b' ∉ B' := fun hb'B' => hb'H' (hB'max.1 hb'B')
  have hB_ins_max : IsMaximalRelIndependent ∅ (Set.univ : Set X) (insert b B) := by
    have hind : IsRelIndependent (∅ : Set X) (insert b B) :=
      isRelIndependent_insert hBmax.2.1 (hRk.isKRanked _)
        (by rw [Set.empty_union, hB_span]; exact hbH)
    have hspan : flatHull (insert b B) = Set.univ := by
      have hHb : H ⊂ flatHull (insert b B) :=
        ⟨hB_span ▸ flatHull_mono (Set.subset_insert b B), fun h =>
          hbH (h (subset_flatHull _ (Set.mem_insert b B)))⟩
      rcases hH.2.2.2 (flatHull (insert b B)) (isFlat_flatHull _) hHb.1 (Set.subset_univ _) with
        heq | heq
      · exact False.elim (hHb.ne heq.symm)
      · exact heq
    refine ⟨Set.subset_univ _, hind, fun J hsub _ hJ => ?_⟩
    apply Set.Subset.antisymm hsub
    intro x hxJ
    by_contra hxnot
    have hx_in : x ∈ flatHull (∅ ∪ (J \ {x})) := by
      rw [Set.empty_union]
      have hsub' : insert b B ⊆ J \ {x} := fun y hy => ⟨hsub hy, fun h => hxnot (h ▸ hy)⟩
      exact flatHull_mono hsub' (hspan.symm ▸ Set.mem_univ x)
    exact hJ x hxJ hx_in
  have hB'_ins_max : IsMaximalRelIndependent ∅ (Set.univ : Set X) (insert b' B') := by
    have hind : IsRelIndependent (∅ : Set X) (insert b' B') :=
      isRelIndependent_insert hB'max.2.1 (hRk.isKRanked _)
        (by rw [Set.empty_union, hB'_span]; exact hb'H')
    have hspan : flatHull (insert b' B') = Set.univ := by
      have hHb' : H' ⊂ flatHull (insert b' B') :=
        ⟨hB'_span ▸ flatHull_mono (Set.subset_insert b' B'), fun h =>
          hb'H' (h (subset_flatHull _ (Set.mem_insert b' B')))⟩
      rcases hH'.2.2.2 (flatHull (insert b' B')) (isFlat_flatHull _) hHb'.1 (Set.subset_univ _) with
        heq | heq
      · exact False.elim (hHb'.ne heq.symm)
      · exact heq
    refine ⟨Set.subset_univ _, hind, fun J hsub _ hJ => ?_⟩
    apply Set.Subset.antisymm hsub
    intro x hxJ
    by_contra hxnot
    have hx_in : x ∈ flatHull (∅ ∪ (J \ {x})) := by
      rw [Set.empty_union]
      have hsub' : insert b' B' ⊆ J \ {x} := fun y hy => ⟨hsub hy, fun h => hxnot (h ▸ hy)⟩
      exact flatHull_mono hsub' (hspan.symm ▸ Set.mem_univ x)
    exact hJ x hxJ hx_in
  have hrel_max : ∀ {S : Set X}, A ⊆ S → IsMaximalRelIndependent ∅ (Set.univ : Set X) S →
      IsMaximalRelIndependent A (Set.univ : Set X) (S \ A) := by
    intro S hAS hSmax
    refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
    · intro x hx hmem
      have h1 : A ∪ ((S \ A) \ {x}) = S \ {x} := by
        ext y
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro (hyA | ⟨⟨hyS, _⟩, hyx⟩)
          · exact ⟨hAS hyA, fun h => hx.2 (h ▸ hyA)⟩
          · exact ⟨hyS, hyx⟩
        · rintro ⟨hyS, hyx⟩
          by_cases hyA : y ∈ A
          · exact Or.inl hyA
          · exact Or.inr ⟨⟨hyS, hyA⟩, hyx⟩
      rw [h1] at hmem
      exact hSmax.2.1 x hx.1 (by rw [Set.empty_union]; exact hmem)
    · apply Set.Subset.antisymm hsub
      intro x hxJ
      by_contra hxnot
      have hspan : flatHull S = Set.univ := by
        apply Set.eq_univ_of_univ_subset
        have := subset_flatHull_union_of_isMaximalRelIndependent
          (hasKExchange_of_hasExchange hEx _) hSmax
        simpa only [Set.empty_union] using this
      have hsub' : S ⊆ A ∪ (J \ {x}) := by
        intro y hyS
        by_cases hyA : y ∈ A
        · exact Or.inl hyA
        · exact Or.inr ⟨hsub ⟨hyS, hyA⟩, fun h => hxnot (h ▸ ⟨hyS, hyA⟩)⟩
      exact hJ x hxJ (flatHull_mono hsub' (hspan.symm ▸ Set.mem_univ x))
  have hBA_max := hrel_max (hAB.trans (Set.subset_insert b B)) hB_ins_max
  have hB'A_max := hrel_max (hAB'.trans (Set.subset_insert b' B')) hB'_ins_max
  have hcard_eq : #((insert b B \ A : Set X)) = #((insert b' B' \ A : Set X)) := by
    rw [mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hBA_max,
      mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hEx _) hB'A_max]
  have hb_in : b ∈ (insert b B \ A : Set X) :=
    ⟨Set.mem_insert b B, fun hbA => hbH (hPH (hAmax.1 hbA))⟩
  have hb'_in : b' ∈ (insert b' B' \ A : Set X) :=
    ⟨Set.mem_insert b' B', fun hb'A => hb'H' (hPH' (hAmax.1 hb'A))⟩
  have hcard_BA : #((B \ A : Set X)) = #((B' \ A : Set X)) := by
    have h1 : (insert b B \ A) \ {b} = B \ A := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨rfl | hxB, hxA⟩, hxb⟩
        · exact (hxb rfl).elim
        · exact ⟨hxB, hxA⟩
      · rintro ⟨hxB, hxA⟩
        exact ⟨⟨Or.inr hxB, hxA⟩, fun h => hb_not_B (h ▸ hxB)⟩
    have h2 : (insert b' B' \ A) \ {b'} = B' \ A := by
      ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨rfl | hxB', hxA⟩, hxb'⟩
        · exact (hxb' rfl).elim
        · exact ⟨hxB', hxA⟩
      · rintro ⟨hxB', hxA⟩
        exact ⟨⟨Or.inr hxB', hxA⟩, fun h => hb'_not_B' (h ▸ hxB')⟩
    rw [← h1, ← h2, mk_sdiff_singleton_eq_sub_one hb_in, mk_sdiff_singleton_eq_sub_one hb'_in,
      hcard_eq]
  rcases Cardinal.eq.mp hcard_BA with ⟨g⟩
  classical
  let φFun : ↑(insert b B : Set X) → ↑(insert b' B' : Set X) := fun x =>
    if hxA : x.1 ∈ A then ⟨x.1, Set.mem_insert_of_mem b' (hAB' hxA)⟩
    else if hxB : x.1 ∈ B then
      ⟨(g ⟨x.1, hxB, hxA⟩).1, Set.mem_insert_of_mem b' (g ⟨x.1, hxB, hxA⟩).2.1⟩
    else ⟨b', Set.mem_insert b' B'⟩
  let ψFun : ↑(insert b' B' : Set X) → ↑(insert b B : Set X) := fun y =>
    if hyA : y.1 ∈ A then ⟨y.1, Set.mem_insert_of_mem b (hAB hyA)⟩
    else if hyB' : y.1 ∈ B' then
      ⟨(g.symm ⟨y.1, hyB', hyA⟩).1, Set.mem_insert_of_mem b (g.symm ⟨y.1, hyB', hyA⟩).2.1⟩
    else ⟨b, Set.mem_insert b B⟩
  let φ : (insert b B : Set X) ≃ (insert b' B' : Set X) :=
    { toFun := φFun
      invFun := ψFun
      left_inv := fun ⟨x, hx⟩ => by
        dsimp only [φFun, ψFun]
        by_cases hxA : x ∈ A
        · simp [hxA]
        · by_cases hxB : x ∈ B
          · have hg := (g ⟨x, hxB, hxA⟩).2
            simp [hxA, hxB, hg.1, hg.2]
          · rcases hx with rfl | hxB'
            · simp [hxA, hxB, hb'_in.2, hb'_not_B']
            · exact (hxB hxB').elim
      right_inv := fun ⟨y, hy⟩ => by
        dsimp only [φFun, ψFun]
        by_cases hyA : y ∈ A
        · simp [hyA]
        · by_cases hyB' : y ∈ B'
          · have hg := (g.symm ⟨y, hyB', hyA⟩).2
            simp [hyA, hyB', hg.1, hg.2]
          · rcases hy with rfl | hyB''
            · simp [hyA, hyB', hb_in.2, hb_not_B]
            · exact (hyB' hyB'').elim }
  obtain ⟨Φ, hΦ⟩ := exists_aut_of_maximalIndependent_equiv h3 hProj hrk hDes
    hB_ins_max hB'_ins_max φ
  have hΦA : Φ '' A = A := by
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      have h1 := hΦ ⟨x, Set.mem_insert_of_mem b (hAB hxA)⟩
      simp only [φ, φFun, Equiv.coe_fn_mk, hxA, ↓reduceDIte] at h1
      rw [h1]
      exact hxA
    · intro hyA
      refine ⟨y, hyA, ?_⟩
      have h1 := hΦ ⟨y, Set.mem_insert_of_mem b (hAB hyA)⟩
      simpa [φ, φFun, hyA] using h1
  have hΦB : Φ '' B = B' := by
    ext y
    constructor
    · rintro ⟨x, hxB, rfl⟩
      have h1 := hΦ ⟨x, Set.mem_insert_of_mem b hxB⟩
      rw [h1]
      dsimp only [φ, φFun]
      by_cases hxA : x ∈ A
      · simp [hxA, hAB' hxA]
      · simp [hxA, hxB, (g ⟨x, hxB, hxA⟩).2.1]
    · intro hyB'
      by_cases hyA : y ∈ A
      · refine ⟨y, hAB hyA, ?_⟩
        have h1 := hΦ ⟨y, Set.mem_insert_of_mem b (hAB hyA)⟩
        simpa [φ, φFun, hyA] using h1
      · set x := g.symm ⟨y, hyB', hyA⟩
        refine ⟨x.1, x.2.1, ?_⟩
        have h1 := hΦ ⟨x.1, Set.mem_insert_of_mem b x.2.1⟩
        simp only [φ, φFun, Equiv.coe_fn_mk, x.2.2, x.2.1, ↓reduceDIte] at h1
        rw [h1]
        exact congrArg Subtype.val (g.apply_symm_apply ⟨y, hyB', hyA⟩)
  refine ⟨Φ, ?_, ?_⟩
  · rw [← hA_span, image_flatHull Φ, hΦA]
  · rw [← hB_span, image_flatHull Φ, hΦB, hB'_span]

/-- **Corollary 18.4.4.** For any hyperplanes `H, H'` in a Desarguesian projective space `X`,
the affine liners `Set.univ \ H` and `Set.univ \ H'` are isomorphic. -/
theorem nonempty_linerEquiv_sdiff_hyperplanes
    (h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))
    (hDes : IsDesarguesian X)
    {H H' : Set X} (hH : IsHyperplane H Set.univ) (hH' : IsHyperplane H' Set.univ) :
    Nonempty (LinerEquiv (Set.univ \ H : Set X) (Set.univ \ H' : Set X)) := by
  obtain ⟨Φ, _, hΦH⟩ := exists_aut_fix_flat_map_hyperplane h3 hProj hrk hDes hH hH'
    isFlat_empty (Set.empty_subset _) (Set.empty_subset _)
  refine ⟨{
    toEquiv :=
      { toFun := fun x => ⟨Φ x.1, Set.mem_univ _, fun h =>
          x.2.2 (by rw [← hΦH] at h; rcases h with ⟨y, hy, hyx⟩; exact (Φ.injective hyx) ▸ hy)⟩
        invFun := fun y => ⟨Φ.symm y.1, Set.mem_univ _, fun h =>
          y.2.2 (by
            have hm : y.1 ∈ Φ '' H := ⟨Φ.symm y.1, h, Φ.apply_symm_apply y.1⟩
            rwa [hΦH] at hm)⟩
        left_inv := fun x => Subtype.ext (Φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1) }
    map_L_iff := fun {a b c} => Φ.map_L_iff }⟩

/-- **Corollary 18.4.5 (strengthened).** Two affine spaces `X, Y`, at least one of which (`Y`) is
Desarguesian, are isomorphic if and only if their spread completions are isomorphic. -/
theorem nonempty_linerEquiv_iff_spreadCompletion_of_isDesarguesian
    {Y : Type u} [Liner Y]
    (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)
    (hDesY : IsDesarguesian Y) :
    have hCRX : IsCompletelyRegular X :=
      isCompletelyRegular_of_isAffine_of_isRegular hAffX.isAffine hAffX.isRegular
    have hCRY : IsCompletelyRegular Y :=
      isCompletelyRegular_of_isAffine_of_isRegular hAffY.isAffine hAffY.isRegular
    letI := spreadCompletionLiner hCRX.1
    letI := spreadCompletionLiner hCRY.1
    Nonempty (LinerEquiv X Y) ↔
      Nonempty (LinerEquiv (SpreadCompletion X) (SpreadCompletion Y)) := by
  have hCRX : IsCompletelyRegular X :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffX.isAffine hAffX.isRegular
  have hCRY : IsCompletelyRegular Y :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffY.isAffine hAffY.isRegular
  let := spreadCompletionLiner hCRX.1
  let := spreadCompletionLiner hCRY.1
  constructor
  · rintro ⟨e⟩
    obtain ⟨E, _⟩ := (existsUnique_spreadCompletion_equiv hCRX.1 hCRY.1 e).exists
    exact ⟨E⟩
  · rintro ⟨Φ⟩
    have hPCX : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRX hAffX.nonempty
        (Or.inl hAffX.isLong_three)
    have hPCY : IsProjectiveCompletion (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRY hAffY.nonempty
        (Or.inl hAffY.isLong_three)
    have eX : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
      { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
          ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
        map_L_iff := fun {a b c} => Iff.rfl }
    have eY : LinerEquiv Y (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
      { toEquiv := Equiv.ofBijective (fun y => ⟨Sum.inl y, y, rfl⟩)
          ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ => ⟨y, rfl⟩⟩
        map_L_iff := fun {a b c} => Iff.rfl }
    have hAffX_rng : IsAffine (Set.range (Sum.inl : X → SpreadCompletion X)) :=
      ((parallelity_invariance eX 0).2.2.1).mp hAffX.isAffine
    have hAffY_rng : IsAffine (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
      ((parallelity_invariance eY 0).2.2.1).mp hAffY.isAffine
    have hHX : IsHyperplane (Set.univ \ Set.range (Sum.inl : X → SpreadCompletion X)) Set.univ :=
      ((isAffine_tfae_of_isProjectiveCompletion hPCX).out 2 3).mp hAffX_rng
    have hHY : IsHyperplane (Set.univ \ Set.range (Sum.inl : Y → SpreadCompletion Y)) Set.univ :=
      ((isAffine_tfae_of_isProjectiveCompletion hPCY).out 2 3).mp hAffY_rng
    have hΦHX : IsHyperplane (Φ '' (Set.univ \ Set.range (Sum.inl : X → SpreadCompletion X)))
        Set.univ := by
      refine ⟨(Φ.isFlat_image_iff _).mpr hHX.1, isFlat_univ, ?_, fun C hC hsub _ => ?_⟩
      · refine ⟨Set.subset_univ _, fun huniv => hHX.2.2.1.ne (Set.eq_univ_of_forall fun x => ?_)⟩
        have hx : Φ x ∈ Φ '' (Set.univ \ Set.range Sum.inl) := huniv (Set.mem_univ (Φ x))
        rcases hx with ⟨z, hz, hzx⟩
        exact (Φ.injective hzx) ▸ hz
      · have hC' : IsFlat (Φ.symm '' C) := (Φ.symm.isFlat_image_iff _).mpr hC
        have hsub' : Set.univ \ Set.range Sum.inl ⊆ Φ.symm '' C := by
          intro x hx
          exact ⟨Φ x, hsub ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩
        rcases hHX.2.2.2 (Φ.symm '' C) hC' hsub' (Set.subset_univ _) with heq | heq
        · left
          ext y
          constructor
          · intro hy
            have : Φ.symm y ∈ Set.univ \ Set.range Sum.inl := heq ▸ ⟨y, hy, rfl⟩
            exact ⟨Φ.symm y, this, Φ.apply_symm_apply y⟩
          · intro hy; exact hsub hy
        · right
          ext y
          simp only [Set.mem_univ, iff_true]
          have : Φ.symm y ∈ Φ.symm '' C := heq.symm ▸ Set.mem_univ (Φ.symm y)
          rcases this with ⟨z, hz, hzy⟩
          exact (Φ.symm.injective hzy) ▸ hz
    have hDesY_sc : IsDesarguesian (SpreadCompletion Y) :=
      isDesarguesian_spreadCompletion hDesY hCRY
    have h3Y_sc : IsLong (SpreadCompletion Y) 3 := hPCY.1.1
    have hProjY_sc : IsProjective (SpreadCompletion Y) := hPCY.2.1
    have hrkY_sc : 3 ≤ rank (Set.univ : Set (SpreadCompletion Y)) := by
      have h3_rng : IsLong (Set.range (Sum.inl : Y → SpreadCompletion Y)) 3 := by
        rintro S ⟨a, b, hab, rfl⟩
        have h1 :=
          hAffY.isLong_three _ ⟨eY.symm a, eY.symm b, fun h => hab (eY.symm.injective h), rfl⟩
        have h2 : #(eY '' line (eY.symm a) (eY.symm b)) = #(line (eY.symm a) (eY.symm b)) :=
          Cardinal.mk_image_eq eY.injective
        rw [eY.image_line, eY.apply_symm_apply, eY.apply_symm_apply] at h2
        exact h1.trans h2.symm.le
      rw [← rank_eq_of_isProjectiveCompletion hPCY h3_rng]
      have h1 := eY.rank_image Set.univ
      rw [Set.image_univ, eY.surjective.range_eq] at h1
      rw [h1]
      exact hAffY.three_le_rank
    obtain ⟨Ψ, _, hΨH⟩ := exists_aut_fix_flat_map_hyperplane h3Y_sc hProjY_sc hrkY_sc hDesY_sc
      hΦHX hHY isFlat_empty (Set.empty_subset _) (Set.empty_subset _)
    let F : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y) :=
      { toEquiv := Φ.toEquiv.trans Ψ.toEquiv
        map_L_iff := fun {a b c} => by
          change L (Ψ (Φ a)) (Ψ (Φ b)) (Ψ (Φ c)) ↔ L a b c
          rw [Ψ.map_L_iff, Φ.map_L_iff] }
    have hF_inl : ∀ x : X, ∃ y : Y, F (Sum.inl x) = Sum.inl y := by
      intro x
      by_contra h
      have hnot : F (Sum.inl x) ∈ Set.univ \ Set.range (Sum.inl : Y → SpreadCompletion Y) :=
        ⟨Set.mem_univ _, fun ⟨y, hy⟩ => h ⟨y, hy.symm⟩⟩
      rw [← hΨH] at hnot
      rcases hnot with ⟨_, ⟨z, hz, rfl⟩, hEq⟩
      have hzx : z = Sum.inl x := Φ.injective (Ψ.injective hEq)
      exact hz.2 ⟨x, hzx.symm⟩
    have hF_inv_inl : ∀ y : Y, ∃ x : X, F.symm (Sum.inl y) = Sum.inl x := by
      intro y
      by_contra h
      have hnot : F.symm (Sum.inl y) ∈ Set.univ \ Set.range (Sum.inl : X → SpreadCompletion X) :=
        ⟨Set.mem_univ _, fun ⟨x, hx⟩ => h ⟨x, hx.symm⟩⟩
      have hmem : F (F.symm (Sum.inl y)) ∈
          Set.univ \ Set.range (Sum.inl : Y → SpreadCompletion Y) := by
        rw [← hΨH]
        exact ⟨Φ (F.symm (Sum.inl y)), ⟨F.symm (Sum.inl y), hnot, rfl⟩, rfl⟩
      rw [F.apply_symm_apply] at hmem
      exact hmem.2 ⟨y, rfl⟩
    refine ⟨{
      toEquiv :=
        { toFun := fun x => Classical.choose (hF_inl x)
          invFun := fun y => Classical.choose (hF_inv_inl y)
          left_inv := fun x => by
            apply Sum.inl.inj
            rw [← Classical.choose_spec (hF_inv_inl _), ← Classical.choose_spec (hF_inl x),
              F.symm_apply_apply]
          right_inv := fun y => by
            apply Sum.inl.inj
            rw [← Classical.choose_spec (hF_inl _), ← Classical.choose_spec (hF_inv_inl y),
              F.apply_symm_apply] }
      map_L_iff := fun {a b c} => by
        change L (Sum.inl (Classical.choose (hF_inl a)) : SpreadCompletion Y)
          (Sum.inl (Classical.choose (hF_inl b)) : SpreadCompletion Y)
          (Sum.inl (Classical.choose (hF_inl c)) : SpreadCompletion Y) ↔
          L (Sum.inl a : SpreadCompletion X) (Sum.inl b : SpreadCompletion X)
            (Sum.inl c : SpreadCompletion X)
        rw [← Classical.choose_spec (hF_inl a), ← Classical.choose_spec (hF_inl b),
          ← Classical.choose_spec (hF_inl c)]
        exact F.map_L_iff }⟩

end DesarguesianProjAutomorphisms

section ThalesianSpreadCompletion

variable {X : Type u} [Liner X]

/-- Helper for **Theorem 18.4.6**: if `H` is a hyperplane in a 3-long projective space `P`
such that `A = P \ H` is an affine space, then the unique projective extension of any
translation `T : LinerEquiv A A` fixes every point of `H`. -/
private lemma translation_ext_fix_hyperplane {P : Type u} [Liner P]
    (h3P : IsLong P 3) (hProj : IsProjective P) {H : Set P} (hH : IsHyperplane H Set.univ)
    (hAffA : IsAffineSpace (Set.univ \ H : Set P))
    {T : LinerEquiv (Set.univ \ H : Set P) (Set.univ \ H : Set P)} (hT : IsTranslation T)
    {TBar : LinerEquiv P P} (hExt : ∀ x : (Set.univ \ H : Set P), TBar x.1 = (T x).1)
    {o : P} (ho : o ∈ H) :
    TBar o = o := by
  let A := (Set.univ \ H : Set P)
  have hTBar_H : TBar '' H = H := by
    ext y
    constructor
    · rintro ⟨x, hxH, rfl⟩
      by_contra hynot
      have hyA : TBar x ∈ A := ⟨Set.mem_univ _, hynot⟩
      set z : A := T.symm ⟨TBar x, hyA⟩
      have hzx : TBar z.1 = TBar x :=
        by rw [hExt z]; exact congrArg Subtype.val (T.apply_symm_apply _)
      exact z.2.2 ((TBar.injective hzx) ▸ hxH)
    · intro hyH
      refine ⟨TBar.symm y, ?_, TBar.apply_symm_apply y⟩
      by_contra hxnot
      have hxA : TBar.symm y ∈ A := ⟨Set.mem_univ _, hxnot⟩
      have := hExt ⟨TBar.symm y, hxA⟩
      rw [TBar.apply_symm_apply] at this
      exact (T ⟨TBar.symm y, hxA⟩).2.2 (this ▸ hyH)
  rcases hAffA.nonempty with ⟨a⟩
  have hao : a.1 ≠ o := fun h => a.2.2 (h ▸ ho)
  have h3L : (3 : Cardinal.{u}) ≤ #(line a.1 o) := h3P _ ⟨a.1, o, hao, rfl⟩
  obtain ⟨b', hb'L, hb'a, hb'o⟩ := exists_third_point_of_three_le_mk h3L
  have hb'notH : b' ∉ H := by
    intro hb'H
    have hline : line o b' = line a.1 o := by
      rw [line_comm a.1 o]
      exact line_eq_of_mem (refl_left o a.1) (by rw [line_comm]; exact hb'L) hb'o.symm
    exact a.2.2 (hH.1 o ho b' hb'H (hline ▸ refl_left a.1 o))
  let b : A := ⟨b', Set.mem_univ _, hb'notH⟩
  have hab : a ≠ b := fun h => hb'a (congrArg Subtype.val h).symm
  have hpar : IsParallel (line a b : Set A) (line (T a) (T b) : Set A) := by
    have hvec : vec a (T a) = vec b (T b) := by
      rw [← hT.funGraph_eq_vec hAffA a, ← hT.funGraph_eq_vec hAffA b]
    have hfun : IsFunVector (vec a (T a)) := by
      rw [← hT.funGraph_eq_vec hAffA a]; exact hT.funGraph_isFunVector hAffA
    exact funVector_vec_eq_imp_isParallel_ends hAffA hvec hfun
  have hTab : T a ≠ T b := fun h => hab (T.injective h)
  have hpar' :=
    (isParallel_lines_iff hAffA.isKRanked_three ⟨a, b, hab, rfl⟩ ⟨T a, T b, hTab, rfl⟩).mp hpar
  have ho_mem_ab : o ∈ line a.1 b.1 := by
    have hline : line a.1 b.1 = line a.1 o := line_eq_of_mem (refl_left a.1 o) hb'L hb'a.symm
    rw [hline]; exact refl_right a.1 o
  have hTBar_o_mem : TBar o ∈ line (T a).1 (T b).1 := by
    rw [← hExt a, ← hExt b, ← TBar.image_line]
    exact ⟨o, ho_mem_ab, rfl⟩
  rcases hpar'.2 with heq | hdisj
  · have hline_eq : line a.1 b.1 = line (T a).1 (T b).1 := by
      have hTa_mem : (T a).1 ∈ line a.1 b.1 := by
        have : T a ∈ (line a b : Set A) := heq ▸ refl_left (T a) (T b)
        exact this
      have hTb_mem : (T b).1 ∈ line a.1 b.1 := by
        have : T b ∈ (line a b : Set A) := heq ▸ refl_right (T a) (T b)
        exact this
      exact (line_eq_of_mem hTa_mem hTb_mem (fun h => hTab (Subtype.ext h))).symm
    have hinter : (line a.1 b.1 ∩ H).Subsingleton :=
      inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1) a.2.2 b.2.2
    have hTBar_o_H : TBar o ∈ H := hTBar_H ▸ ⟨o, ho, rfl⟩
    exact hinter ⟨hline_eq.symm ▸ hTBar_o_mem, hTBar_o_H⟩ ⟨ho_mem_ab, ho⟩
  · have hcop_A : rank ((line a b : Set A) ∪ (line (T a) (T b) : Set A)) ≤ 3 := hpar'.1
    have hcop_P : rank (line a.1 b.1 ∪ line (T a).1 (T b).1) ≤ 3 := by
      have hsub : line a.1 b.1 ∪ line (T a).1 (T b).1 ⊆
          flatHull (Subtype.val '' ((line a b : Set A) ∪ (line (T a) (T b) : Set A))) := by
        refine Set.union_subset ?_ ?_
        · exact isFlat_flatHull _ a.1
            (subset_flatHull _ (Set.mem_image_of_mem Subtype.val (Or.inl (refl_left a b))))
            b.1
            (subset_flatHull _ (Set.mem_image_of_mem Subtype.val (Or.inl (refl_right a b))))
        · exact isFlat_flatHull _ (T a).1
            (subset_flatHull _ (Set.mem_image_of_mem Subtype.val (Or.inr (refl_left (T a) (T b)))))
            (T b).1
            (subset_flatHull _ (Set.mem_image_of_mem Subtype.val (Or.inr (refl_right (T a) (T b)))))
      calc rank (line a.1 b.1 ∪ line (T a).1 (T b).1)
          ≤ rank (flatHull (Subtype.val '' ((line a b : Set A) ∪ (line (T a) (T b) : Set A)))) :=
            rank_mono hsub
        _ = rank (Subtype.val '' ((line a b : Set A) ∪ (line (T a) (T b) : Set A))) :=
            rank_flatHull _
        _ ≤ rank ((line a b : Set A) ∪ (line (T a) (T b) : Set A)) := by
            obtain ⟨S, hSsub, hSmk⟩ :=
              exists_set_mk_eq_rank ((line a b : Set A) ∪ (line (T a) (T b) : Set A))
            calc rank (Subtype.val '' ((line a b : Set A) ∪ (line (T a) (T b) : Set A)))
                ≤ #(Subtype.val '' S) :=
                  rank_le_mk_of_subset_flatHull
                    ((Set.image_mono hSsub).trans (image_flatHull_subset_flatHull_image S))
              _ = #S := Cardinal.mk_image_eq Subtype.val_injective
              _ = rank ((line a b : Set A) ∪ (line (T a) (T b) : Set A)) := hSmk
        _ ≤ 3 := hcop_A
    have hne_lines : line a.1 b.1 ≠ line (T a).1 (T b).1 := by
      intro h
      have hmem : a ∈ (line a b : Set A) ∩ (line (T a) (T b) : Set A) :=
        ⟨refl_left a b, by change a.1 ∈ line (T a).1 (T b).1; rw [← h]; exact refl_left a.1 b.1⟩
      exact Set.eq_empty_iff_forall_notMem.mp hdisj a hmem
    have hPlane : IsPlane (flatHull (line a.1 b.1 ∪ line (T a).1 (T b).1)) := by
      refine ⟨isFlat_flatHull _, le_antisymm (by rw [rank_flatHull]; exact hcop_P) ?_⟩
      obtain ⟨z, hz1, hz2⟩ := (IsLine.exists_mem_not_mem_of_ne
        ⟨(T a).1, (T b).1, fun h => hTab (Subtype.ext h), rfl⟩
        ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hne_lines.symm)
      have hP' : IsPlane (flatHull (insert z (line a.1 b.1))) :=
        isPlane_flatHull_insert ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hz2
      rw [← hP'.2]
      exact rank_mono (flatHull_mono (Set.insert_subset (Or.inr hz1) Set.subset_union_left))
    obtain ⟨w, hw1, hw2⟩ := hProj.inter_nonempty_of_subset_plane hPlane
      ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩
      ⟨(T a).1, (T b).1, fun h => hTab (Subtype.ext h), rfl⟩
      (Set.subset_union_left.trans (subset_flatHull _))
      (Set.subset_union_right.trans (subset_flatHull _))
    have hwH : w ∈ H := by
      by_contra hwnot
      exact Set.eq_empty_iff_forall_notMem.mp hdisj ⟨w, Set.mem_univ _, hwnot⟩ ⟨hw1, hw2⟩
    have hinter1 : (line a.1 b.1 ∩ H).Subsingleton :=
      inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1) a.2.2 b.2.2
    have hinter2 : (line (T a).1 (T b).1 ∩ H).Subsingleton :=
      inter_subsingleton_of_isProflat (isProflat_of_isFlat hH.1) (T a).2.2 (T b).2.2
    have hwo : w = o := hinter1 ⟨hw1, hwH⟩ ⟨ho_mem_ab, ho⟩
    have hTBar_o_H : TBar o ∈ H := hTBar_H ▸ ⟨o, ho, rfl⟩
    exact (hinter2 ⟨hTBar_o_mem, hTBar_o_H⟩ ⟨hwo ▸ hw2, ho⟩)

/-- **Theorem 18.4.6.** Two Thalesian affine spaces `X, Y` are isomorphic if and only if
their spread completions are isomorphic. -/
theorem nonempty_linerEquiv_iff_spreadCompletion_of_isThalesian
    {Y : Type u} [Liner Y]
    (hAffX : IsAffineSpace X) (hAffY : IsAffineSpace Y)
    (hThX : IsThalesian X) (hThY : IsThalesian Y) :
    have hCRX : IsCompletelyRegular X :=
      isCompletelyRegular_of_isAffine_of_isRegular hAffX.isAffine hAffX.isRegular
    have hCRY : IsCompletelyRegular Y :=
      isCompletelyRegular_of_isAffine_of_isRegular hAffY.isAffine hAffY.isRegular
    letI := spreadCompletionLiner hCRX.1
    letI := spreadCompletionLiner hCRY.1
    Nonempty (LinerEquiv X Y) ↔ Nonempty
      (LinerEquiv (SpreadCompletion X) (SpreadCompletion Y)) := by
  have hCRX : IsCompletelyRegular X :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffX.isAffine hAffX.isRegular
  have hCRY : IsCompletelyRegular Y :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffY.isAffine hAffY.isRegular
  let := spreadCompletionLiner hCRX.1
  let := spreadCompletionLiner hCRY.1
  constructor
  · rintro ⟨e⟩
    obtain ⟨E, _⟩ := (existsUnique_spreadCompletion_equiv hCRX.1 hCRY.1 e).exists
    exact ⟨E⟩
  · rintro ⟨F⟩
    have hPCX : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRX hAffX.nonempty
        (Or.inl hAffX.isLong_three)
    have hPCY : IsProjectiveCompletion (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRY hAffY.nonempty
        (Or.inl hAffY.isLong_three)
    have eX : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
      { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
          ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
        map_L_iff := fun {a b c} => Iff.rfl }
    have eY : LinerEquiv Y (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
      { toEquiv := Equiv.ofBijective (fun y => ⟨Sum.inl y, y, rfl⟩)
          ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ => ⟨y, rfl⟩⟩
        map_L_iff := fun {a b c} => Iff.rfl }
    have h3_rngX : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
      rintro S ⟨a, b, hab, rfl⟩
      have h1 :=
        hAffX.isLong_three _ ⟨eX.symm a, eX.symm b, fun h => hab (eX.symm.injective h), rfl⟩
      have h2 : #(eX '' line (eX.symm a) (eX.symm b)) = #(line (eX.symm a) (eX.symm b)) :=
        Cardinal.mk_image_eq eX.injective
      rw [eX.image_line, eX.apply_symm_apply, eX.apply_symm_apply] at h2
      exact h1.trans h2.symm.le
    have h3_rngY : IsLong (Set.range (Sum.inl : Y → SpreadCompletion Y)) 3 := by
      rintro S ⟨a, b, hab, rfl⟩
      have h1 :=
        hAffY.isLong_three _ ⟨eY.symm a, eY.symm b, fun h => hab (eY.symm.injective h), rfl⟩
      have h2 : #(eY '' line (eY.symm a) (eY.symm b)) = #(line (eY.symm a) (eY.symm b)) :=
        Cardinal.mk_image_eq eY.injective
      rw [eY.image_line, eY.apply_symm_apply, eY.apply_symm_apply] at h2
      exact h1.trans h2.symm.le
    have hrkX_eq : rank (Set.univ : Set X) = rank (Set.univ : Set (SpreadCompletion X)) := by
      rw [← rank_eq_of_isProjectiveCompletion hPCX h3_rngX]
      have h1 := eX.rank_image Set.univ
      rw [Set.image_univ, eX.surjective.range_eq] at h1
      exact h1.symm
    have hrkY_eq : rank (Set.univ : Set Y) = rank (Set.univ : Set (SpreadCompletion Y)) := by
      rw [← rank_eq_of_isProjectiveCompletion hPCY h3_rngY]
      have h1 := eY.rank_image Set.univ
      rw [Set.image_univ, eY.surjective.range_eq] at h1
      exact h1.symm
    have hrkXY : rank (Set.univ : Set X) = rank (Set.univ : Set Y) := by
      rw [hrkX_eq, hrkY_eq]
      have h1 := F.rank_image Set.univ
      rw [Set.image_univ, F.surjective.range_eq] at h1
      exact h1.symm
    by_cases hrk3 : rank (Set.univ : Set X) = 3
    · set bdX : Set (SpreadCompletion X) := Set.univ \ Set.range Sum.inl
      set bdY : Set (SpreadCompletion Y) := Set.univ \ Set.range Sum.inl
      have hAffX_rng : IsAffine (Set.range (Sum.inl : X → SpreadCompletion X)) :=
        ((parallelity_invariance eX 0).2.2.1).mp hAffX.isAffine
      have hAffY_rng : IsAffine (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
        ((parallelity_invariance eY 0).2.2.1).mp hAffY.isAffine
      have hHX : IsHyperplane bdX Set.univ :=
        ((isAffine_tfae_of_isProjectiveCompletion hPCX).out 2 3).mp hAffX_rng
      have hHY : IsHyperplane bdY Set.univ :=
        ((isAffine_tfae_of_isProjectiveCompletion hPCY).out 2 3).mp hAffY_rng
      have restrict_equiv : ∀ G : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y),
          G '' bdX = bdY → Nonempty (LinerEquiv X Y) := by
        intro G hG
        have hG_inl : ∀ x : X, ∃ y : Y, G (Sum.inl x) = Sum.inl y := by
          intro x; by_contra h
          have hmem : G (Sum.inl x) ∈ bdY := ⟨Set.mem_univ _, fun ⟨y, hy⟩ => h ⟨y, hy.symm⟩⟩
          rw [← hG] at hmem
          rcases hmem with ⟨z, hz, hzx⟩
          exact hz.2 ⟨x, (G.injective hzx).symm⟩
        have hG_inv : ∀ y : Y, ∃ x : X, G.symm (Sum.inl y) = Sum.inl x := by
          intro y; by_contra h
          have hmem : G.symm (Sum.inl y) ∈ bdX := ⟨Set.mem_univ _, fun ⟨x, hx⟩ => h ⟨x, hx.symm⟩⟩
          have : G (G.symm (Sum.inl y)) ∈ bdY := hG ▸ ⟨_, hmem, rfl⟩
          rw [G.apply_symm_apply] at this
          exact this.2 ⟨y, rfl⟩
        exact ⟨{
          toEquiv :=
            { toFun := fun x => Classical.choose (hG_inl x)
              invFun := fun y => Classical.choose (hG_inv y)
              left_inv := fun x => Sum.inl.inj (by
                rw [← Classical.choose_spec (hG_inv _), ← Classical.choose_spec (hG_inl x),
                  G.symm_apply_apply])
              right_inv := fun y => Sum.inl.inj (by
                rw [← Classical.choose_spec (hG_inl _), ← Classical.choose_spec (hG_inv y),
                  G.apply_symm_apply]) }
          map_L_iff := fun {a b c} => by
            change L (Sum.inl (Classical.choose (hG_inl a)) : SpreadCompletion Y)
              (Sum.inl (Classical.choose (hG_inl b)) : SpreadCompletion Y)
              (Sum.inl (Classical.choose (hG_inl c)) : SpreadCompletion Y) ↔
              L (Sum.inl a : SpreadCompletion X) (Sum.inl b : SpreadCompletion X)
                (Sum.inl c : SpreadCompletion X)
            rw [← Classical.choose_spec (hG_inl a), ← Classical.choose_spec (hG_inl b),
              ← Classical.choose_spec (hG_inl c)]
            exact G.map_L_iff }⟩
      by_cases hEq : F '' bdX = bdY
      · exact restrict_equiv F hEq
      · have hProjY : IsProjective (SpreadCompletion Y) := hPCY.2.1
        have h3Y : IsLong (SpreadCompletion Y) 3 := hPCY.1.1
        have hPlaneY : IsPlane (Set.univ : Set (SpreadCompletion Y)) :=
          ⟨isFlat_univ, by rw [← hrkY_eq, ← hrkXY, hrk3]⟩
        have hExY : HasExchange (SpreadCompletion Y) :=
          (isRanked_and_hasExchange_of_isProjective hProjY).2
        have hFHX : IsHyperplane (F '' bdX) Set.univ := by
          refine ⟨(F.isFlat_image_iff _).mpr hHX.1, isFlat_univ, ?_, fun C hC hsub _ => ?_⟩
          · refine ⟨Set.subset_univ _, fun huniv => hHX.2.2.1.ne
            (Set.eq_univ_of_forall fun x => ?_)⟩
            rcases huniv (Set.mem_univ (F x)) with ⟨z, hz, hzx⟩
            exact (F.injective hzx) ▸ hz
          · have hC' : IsFlat (F.symm '' C) := (F.symm.isFlat_image_iff _).mpr hC
            have hsub' : bdX ⊆ F.symm '' C :=
              fun x hx => ⟨F x, hsub ⟨x, hx, rfl⟩, F.symm_apply_apply x⟩
            rcases hHX.2.2.2 (F.symm '' C) hC' hsub' (Set.subset_univ _) with heq | heq
            · left
              ext y
              exact ⟨fun hy => ⟨F.symm y, heq ▸ ⟨y, hy, rfl⟩, F.apply_symm_apply y⟩,
                fun hy => hsub hy⟩
            · right
              ext y
              simp only [Set.mem_univ, iff_true]
              rcases (heq.symm ▸ Set.mem_univ (F.symm y)) with ⟨z, hz, hzy⟩
              exact (F.symm.injective hzy) ▸ hz
        have isLine_of_hyp : ∀ {H : Set (SpreadCompletion Y)},
          IsHyperplane H Set.univ → IsLine H := by
          intro H hH
          rw [isLine_iff_isFlat_and_rank_eq_two]
          refine ⟨hH.1, ?_⟩
          have h1 : rank (Set.univ : Set (SpreadCompletion Y)) = rank H + relRank H Set.univ :=
            rank_eq_add_relRank (flatHull_mono (Set.subset_univ _))
              (hasKExchange_of_hasExchange hExY _)
          rw [relRank_eq_one_of_isHyperplane hH, hPlaneY.2] at h1
          exact cardinal_add_right_cancel (c := 1) (by rw [← h1]; norm_num) (Or.inl (by norm_num))
        have hL1 : IsLine (F '' bdX) := isLine_of_hyp hFHX
        have hL2 : IsLine bdY := isLine_of_hyp hHY
        obtain ⟨o, ho_inter⟩ := projective_inter_unique_of_subset_plane hProjY hPlaneY hL1 hL2
          (Set.subset_univ _) (Set.subset_univ _) hEq
        have ho1 : o ∈ F '' bdX := (ho_inter ▸ Set.mem_singleton o).1
        have ho2 : o ∈ bdY := (ho_inter ▸ Set.mem_singleton o).2
        obtain ⟨y, hy1, hy2⟩ := exists_not_mem_two_proper_flats h3Y hFHX.1 hHY.1
          hFHX.2.2.1.ne hHY.2.2.1.ne
        obtain ⟨z, hz2, hzo⟩ := hL2.exists_ne o
        have hz1 : z ∉ F '' bdX := fun hz1 =>
          hzo (Set.mem_singleton_iff.mp (ho_inter ▸ ⟨hz1, hz2⟩))
        obtain ⟨w, hw1, hwo⟩ := hL1.exists_ne o
        have hw2 : w ∉ bdY := fun hw2 =>
          hwo (Set.mem_singleton_iff.mp (ho_inter ▸ ⟨hw1, hw2⟩))
        -- Build translation ΦBar on A₁ = univ \ (F '' ∂X) taking y to z and fixing o
        let A₁ := (Set.univ \ (F '' bdX) : Set (SpreadCompletion Y))
        let eXA₁ : LinerEquiv X A₁ :=
          { toEquiv :=
              { toFun := fun x => ⟨F (Sum.inl x), Set.mem_univ _, fun ⟨z, hz, hzx⟩ =>
                  hz.2 ⟨x, (F.injective hzx).symm⟩⟩
                invFun := fun p => Classical.choose (show ∃ x : X, F.symm p.1 = Sum.inl x by
                  by_contra h
                  have hmem : F.symm p.1 ∈ bdX := ⟨Set.mem_univ _, fun ⟨x, hx⟩ => h ⟨x, hx.symm⟩⟩
                  exact p.2.2 ⟨F.symm p.1, hmem, F.apply_symm_apply p.1⟩)
                left_inv := fun x => by
                  have hspec :=
                    Classical.choose_spec (show ∃ x' : X, F.symm (F (Sum.inl x)) = Sum.inl x' by
                    exact ⟨x, F.symm_apply_apply _⟩)
                  exact Sum.inl.inj (hspec.symm.trans (F.symm_apply_apply _))
                right_inv := fun p => by
                  apply Subtype.ext
                  dsimp only
                  have hspec := Classical.choose_spec (show ∃ x : X, F.symm p.1 = Sum.inl x by
                    by_contra h
                    have hmem : F.symm p.1 ∈ bdX := ⟨Set.mem_univ _, fun ⟨x, hx⟩ => h ⟨x, hx.symm⟩⟩
                    exact p.2.2 ⟨F.symm p.1, hmem, F.apply_symm_apply p.1⟩)
                  rw [← hspec, F.apply_symm_apply] }
            map_L_iff := fun {a b c} => F.map_L_iff }
        have hAffA₁ : IsAffineSpace A₁ :=
          ⟨by rintro S ⟨a, b, hab, rfl⟩
              have h1 := hAffX.isLong_three _ ⟨eXA₁.symm a, eXA₁.symm b,
                fun h => hab (eXA₁.symm.injective h), rfl⟩
              have h2 : #(eXA₁ '' line (eXA₁.symm a) (eXA₁.symm b)) =
                  #(line (eXA₁.symm a) (eXA₁.symm b)) := Cardinal.mk_image_eq eXA₁.injective
              rw [eXA₁.image_line, eXA₁.apply_symm_apply, eXA₁.apply_symm_apply] at h2
              exact h1.trans h2.symm.le,
           ((parallelity_invariance eXA₁ 0).2.2.1).mp hAffX.isAffine,
           ((regularity_invariance eXA₁ 0).1).mp hAffX.isRegular,
           by have h1 := eXA₁.rank_image Set.univ
              rw [Set.image_univ, eXA₁.surjective.range_eq] at h1
              rw [h1]; exact hAffX.three_le_rank⟩
        have hThA₁ : IsThalesian A₁ := eXA₁.isThalesian_iff.mp hThX
        have hall₁ := ((isThalesian_vectors_tfae hAffA₁).out 1 2).mp hThA₁
        have hfun1 : IsFunVector (vec (⟨y, Set.mem_univ _, hy1⟩ : A₁) ⟨z, Set.mem_univ _, hz1⟩) :=
          hall₁ _ ⟨_, _, rfl⟩
        obtain ⟨Φ, hΦ_tr, hΦ_gr⟩ := hfun1.exists_isTranslation hAffA₁
        have hΦy : (Φ ⟨y, Set.mem_univ _, hy1⟩).1 = z := by
          have hmem : ((⟨y, Set.mem_univ _, hy1⟩ : A₁),
            (⟨z, Set.mem_univ _, hz1⟩ : A₁)) ∈ funGraph Φ := by
            rw [hΦ_gr]; exact mem_vec_self hAffA₁ _ _
          exact congrArg Subtype.val hmem.symm
        have hPCA₁ : IsProjectiveCompletion A₁ := by
          refine ⟨⟨h3Y, ?_⟩, hProjY, fun _ => ?_⟩
          · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hFHX.1]
            exact hFHX.2.2.1.ne
          · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]; exact ⟨o, ho1⟩
        obtain ⟨ΦBar, hΦBar_ext, _⟩ :=
          existsUnique_linerEquiv_of_isProjectiveCompletion hPCA₁ hPCA₁ hAffA₁.isLong_three Φ
        have hΦBar_o : ΦBar o = o :=
          translation_ext_fix_hyperplane h3Y hProjY hFHX hAffA₁ hΦ_tr hΦBar_ext ho1
        have hΦBar_y : ΦBar y = z := by
          rw [hΦBar_ext ⟨y, Set.mem_univ _, hy1⟩, hΦy]
        -- Build translation ΨBar on A₂ = univ \ ∂Y taking w to y and fixing o
        let A₂ := (Set.univ \ bdY : Set (SpreadCompletion Y))
        have hA₂_eq : A₂ = Set.range (Sum.inl : Y → SpreadCompletion Y) :=
          Set.sdiff_sdiff_cancel_left (Set.subset_univ _)
        let eYA₂ : LinerEquiv Y A₂ :=
          { toEquiv := Equiv.ofBijective
              (fun y => ⟨Sum.inl y, Set.mem_univ _, fun h => h.2 ⟨y, rfl⟩⟩)
              ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨p, hp⟩ => by
                have hp' : p ∈ Set.range (Sum.inl : Y → SpreadCompletion Y) := hA₂_eq ▸ hp
                rcases hp' with ⟨y, rfl⟩
                exact ⟨y, rfl⟩⟩
            map_L_iff := fun {a b c} => Iff.rfl }
        have hAffA₂ : IsAffineSpace A₂ :=
          ⟨by rintro S ⟨a, b, hab, rfl⟩
              have h1 := hAffY.isLong_three _ ⟨eYA₂.symm a, eYA₂.symm b,
                fun h => hab (eYA₂.symm.injective h), rfl⟩
              have h2 : #(eYA₂ '' line (eYA₂.symm a) (eYA₂.symm b)) =
                  #(line (eYA₂.symm a) (eYA₂.symm b)) := Cardinal.mk_image_eq eYA₂.injective
              rw [eYA₂.image_line, eYA₂.apply_symm_apply, eYA₂.apply_symm_apply] at h2
              exact h1.trans h2.symm.le,
           ((parallelity_invariance eYA₂ 0).2.2.1).mp hAffY.isAffine,
           ((regularity_invariance eYA₂ 0).1).mp hAffY.isRegular,
           by have h1 := eYA₂.rank_image Set.univ
              rw [Set.image_univ, eYA₂.surjective.range_eq] at h1
              rw [h1]; exact hAffY.three_le_rank⟩
        have hThA₂ : IsThalesian A₂ := eYA₂.isThalesian_iff.mp hThY
        have hall₂ := ((isThalesian_vectors_tfae hAffA₂).out 1 2).mp hThA₂
        have hfun2 : IsFunVector (vec (⟨w, Set.mem_univ _, hw2⟩ : A₂) ⟨y, Set.mem_univ _, hy2⟩) :=
          hall₂ _ ⟨_, _, rfl⟩
        obtain ⟨Ψ, hΨ_tr, hΨ_gr⟩ := hfun2.exists_isTranslation hAffA₂
        have hΨw : (Ψ ⟨w, Set.mem_univ _, hw2⟩).1 = y := by
          have hmem : ((⟨w, Set.mem_univ _, hw2⟩ : A₂),
            (⟨y, Set.mem_univ _, hy2⟩ : A₂)) ∈ funGraph Ψ := by
            rw [hΨ_gr]; exact mem_vec_self hAffA₂ _ _
          exact congrArg Subtype.val hmem.symm
        have hPCA₂ : IsProjectiveCompletion A₂ := by
          refine ⟨⟨h3Y, ?_⟩, hProjY, fun _ => ?_⟩
          · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hHY.1]
            exact hHY.2.2.1.ne
          · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]; exact ⟨o, ho2⟩
        obtain ⟨ΨBar, hΨBar_ext, _⟩ :=
          existsUnique_linerEquiv_of_isProjectiveCompletion hPCA₂ hPCA₂ hAffA₂.isLong_three Ψ
        have hΨBar_o : ΨBar o = o :=
          translation_ext_fix_hyperplane h3Y hProjY hHY hAffA₂ hΨ_tr hΨBar_ext ho2
        have hΨBar_w : ΨBar w = y := by
          rw [hΨBar_ext ⟨w, Set.mem_univ _, hw2⟩, hΨw]
        let I : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y) :=
          { toEquiv := (F.toEquiv.trans ΨBar.toEquiv).trans ΦBar.toEquiv
            map_L_iff := fun {a b c} => by
              change L (ΦBar (ΨBar (F a))) (ΦBar (ΨBar (F b))) (ΦBar (ΨBar (F c))) ↔ L a b c
              rw [ΦBar.map_L_iff, ΨBar.map_L_iff, F.map_L_iff] }
        have hI_map : I '' bdX = bdY := by
          have h1 : F '' bdX = line o w := (hL1.line_eq ho1 hw1 hwo.symm).symm
          have h2 : bdY = line o z := (hL2.line_eq ho2 hz2 hzo.symm).symm
          have hI_img : I '' bdX = ΦBar '' (ΨBar '' (F '' bdX)) := by
            simp only [Set.image_image]; rfl
          rw [hI_img, h1, ΨBar.image_line, hΨBar_o, hΨBar_w,
            ΦBar.image_line, hΦBar_o, hΦBar_y, h2]
        exact restrict_equiv I hI_map
    · have hDesX : IsDesarguesian X :=
        isDesarguesian_of_isAffine_rank_ne_three hAffX.isAffine hrk3
      have hDesY : IsDesarguesian Y :=
        isDesarguesian_of_isAffine_rank_ne_three hAffY.isAffine (hrkXY ▸ hrk3)
      exact (nonempty_linerEquiv_iff_spreadCompletion_of_isDesarguesian
        hAffX hAffY hDesY).mpr ⟨F⟩

end ThalesianSpreadCompletion

section ProjScalarDef

variable {X : Type u} [Liner X]

/-- Condition that a projective space `X` has a hyperplane with Thalesian affine-space
complement. -/
def HasThalesianComplement (X : Type u) [Liner X] : Prop :=
  ∃ H : Set X, IsHyperplane H Set.univ ∧
    IsAffineSpace (Set.univ \ H : Set X) ∧ IsThalesian (Set.univ \ H : Set X)

open Classical in
private noncomputable def ProjScalarAux (X : Type u) [Liner X] :
    Decidable (HasThalesianComplement X) → Type u
  | isTrue h => Scalar (Set.univ \ Classical.choose h : Set X)
  | isFalse _ => F2.{u}

open Classical in
/-- The scalar corps `ℝ_X` of a projective space `X`: `Scalar (Set.univ \ H)` for a
hyperplane `H` with Thalesian affine-space complement if one exists, and `F2` otherwise. -/
noncomputable def ProjScalar (X : Type u) [Liner X] : Type u :=
  ProjScalarAux X (Classical.propDecidable (HasThalesianComplement X))

open Classical in
@[instance_reducible]
private noncomputable def projScalarDivisionRingAux (X : Type u) [Liner X] :
    (d : Decidable (HasThalesianComplement X)) → DivisionRing (ProjScalarAux X d)
  | isTrue h => thalesianScalarDivisionRing (Classical.choose_spec h).2.1
    (Classical.choose_spec h).2.2
  | isFalse _ => (inferInstance : DivisionRing F2.{u})

open Classical in
/-- The canonical division ring structure on `ProjScalar X`. -/
@[instance_reducible]
noncomputable def projScalarDivisionRing (X : Type u) [Liner X] :
    DivisionRing (ProjScalar X) :=
  projScalarDivisionRingAux X (Classical.propDecidable (HasThalesianComplement X))

open Classical in
private noncomputable def projScalarEquivPosAux (h : HasThalesianComplement X) :
    (d : Decidable (HasThalesianComplement X)) →
    letI := projScalarDivisionRingAux X d
    letI := thalesianScalarDivisionRing (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2
    ProjScalarAux X d ≃+* Scalar (Set.univ \ Classical.choose h : Set X)
  | isTrue h' =>
      letI := projScalarDivisionRingAux X (isTrue h')
      letI :=
        thalesianScalarDivisionRing (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2
      { toEquiv := Equiv.refl _
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }
  | isFalse h' => (h' h).elim

open Classical in
noncomputable def projScalarEquivPos (h : HasThalesianComplement X) :
    letI := projScalarDivisionRing X
    letI := thalesianScalarDivisionRing (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2
    ProjScalar X ≃+* Scalar (Set.univ \ Classical.choose h : Set X) :=
  projScalarEquivPosAux h (Classical.propDecidable (HasThalesianComplement X))

open Classical in
private noncomputable def projScalarEquivNegAux (h : ¬ HasThalesianComplement X) :
    (d : Decidable (HasThalesianComplement X)) →
    letI := projScalarDivisionRingAux X d
    ProjScalarAux X d ≃+* F2.{u}
  | isTrue h' => (h h').elim
  | isFalse h' =>
      letI := projScalarDivisionRingAux X (isFalse h')
      { toEquiv := Equiv.refl _
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl }

open Classical in
noncomputable def projScalarEquivNeg (h : ¬ HasThalesianComplement X) :
    letI := projScalarDivisionRing X
    ProjScalar X ≃+* F2.{u} :=
  projScalarEquivNegAux h (Classical.propDecidable (HasThalesianComplement X))

/-- For any hyperplane `H` of a 3-long projective space `X` whose complement `Set.univ \ H`
is a Thalesian affine space, `ProjScalar X` is ring-isomorphic to `Scalar (Set.univ \ H)`. -/
theorem projScalar_equiv_of_isHyperplane (h3 : IsLong X 3) (hProj : IsProjective X)
    {H : Set X} (hH : IsHyperplane H Set.univ)
    (hAffH : IsAffineSpace (Set.univ \ H : Set X))
    (hThH : IsThalesian (Set.univ \ H : Set X)) :
    letI := projScalarDivisionRing X
    letI := thalesianScalarDivisionRing hAffH hThH
    Nonempty (ProjScalar X ≃+* Scalar (Set.univ \ H : Set X)) := by
  classical
  have hEx : HasThalesianComplement X := ⟨H, hH, hAffH, hThH⟩
  set H₀ := Classical.choose hEx
  have hH₀ : IsHyperplane H₀ Set.univ := (Classical.choose_spec hEx).1
  have hAff₀ : IsAffineSpace (Set.univ \ H₀ : Set X) := (Classical.choose_spec hEx).2.1
  have hTh₀ : IsThalesian (Set.univ \ H₀ : Set X) := (Classical.choose_spec hEx).2.2
  have hCR₀ : IsCompletelyRegular (Set.univ \ H₀ : Set X) :=
    isCompletelyRegular_of_isAffine_of_isRegular hAff₀.isAffine hAff₀.isRegular
  have hCRH : IsCompletelyRegular (Set.univ \ H : Set X) :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffH.isAffine hAffH.isRegular
  have hPC₀ : IsProjectiveCompletion (Set.univ \ H₀ : Set X) := by
    refine ⟨⟨h3, ?_⟩, hProj, fun _ => ?_⟩
    · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hH₀.1]
      exact hH₀.2.2.1.ne
    · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsc : rank (Set.univ : Set (Set.univ \ H₀ : Set X)) = rank (Set.univ : Set X) := by
        have : (Set.univ \ H₀ : Set X) = Set.univ := by rw [hempty, Set.sdiff_empty]
        have e : LinerEquiv (Set.univ \ H₀ : Set X) X :=
          { toEquiv := Equiv.ofBijective Subtype.val
              ⟨Subtype.val_injective, fun x => ⟨⟨x, this.symm ▸ Set.mem_univ x⟩, rfl⟩⟩
            map_L_iff := fun {_ _ _} => Iff.rfl }
        have h1 := e.rank_image Set.univ
        rw [Set.image_univ, e.surjective.range_eq] at h1
        exact h1.symm
      rw [← hsc] at *
      have : (3 : Cardinal) ≤ 2 := hAff₀.three_le_rank.trans (by assumption : rank _ = 2).le
      norm_num at this
  have hPCH : IsProjectiveCompletion (Set.univ \ H : Set X) := by
    refine ⟨⟨h3, ?_⟩, hProj, fun _ => ?_⟩
    · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _), flatHull_eq_self hH.1]
      exact hH.2.2.1.ne
    · rw [Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsc : rank (Set.univ : Set (Set.univ \ H : Set X)) = rank (Set.univ : Set X) := by
        have : (Set.univ \ H : Set X) = Set.univ := by rw [hempty, Set.sdiff_empty]
        have e : LinerEquiv (Set.univ \ H : Set X) X :=
          { toEquiv := Equiv.ofBijective Subtype.val
              ⟨Subtype.val_injective, fun x => ⟨⟨x, this.symm ▸ Set.mem_univ x⟩, rfl⟩⟩
            map_L_iff := fun {_ _ _} => Iff.rfl }
        have h1 := e.rank_image Set.univ
        rw [Set.image_univ, e.surjective.range_eq] at h1
        exact h1.symm
      rw [← hsc] at *
      have : (3 : Cardinal) ≤ 2 := hAffH.three_le_rank.trans (by assumption : rank _ = 2).le
      norm_num at this
  let := spreadCompletionLiner hCR₀.1
  let := spreadCompletionLiner hCRH.1
  obtain ⟨e₀, _⟩ := (existsUnique_linerEquiv_spreadCompletion hCR₀ hAff₀.isLong_three hPC₀
    { toEquiv := Equiv.refl _, map_L_iff := fun {_ _ _} => Iff.rfl }).exists
  obtain ⟨eH, _⟩ := (existsUnique_linerEquiv_spreadCompletion hCRH hAffH.isLong_three hPCH
    { toEquiv := Equiv.refl _, map_L_iff := fun {_ _ _} => Iff.rfl }).exists
  have eSC : LinerEquiv (SpreadCompletion (Set.univ \ H₀ : Set X))
      (SpreadCompletion (Set.univ \ H : Set X)) :=
    { toEquiv := e₀.toEquiv.symm.trans eH.toEquiv
      map_L_iff := fun {a b c} => by
        change L (eH (e₀.symm a)) (eH (e₀.symm b)) (eH (e₀.symm c)) ↔ L a b c
        rw [eH.map_L_iff, e₀.symm.map_L_iff] }
  obtain ⟨eA⟩ := (nonempty_linerEquiv_iff_spreadCompletion_of_isThalesian
    hAff₀ hAffH hTh₀ hThH).mpr ⟨eSC⟩
  let := projScalarDivisionRing X
  let := thalesianScalarDivisionRing hAff₀ hTh₀
  let := thalesianScalarDivisionRing hAffH hThH
  exact ⟨(projScalarEquivPos hEx).trans (eA.mapScalarRingEquiv hAff₀ hAffH hTh₀)⟩

/-- **Proposition 18.4.7.** Let `X` be an `R`-module over a division ring `R`.
If `3 ≤ rank (Set.univ : Set (ProjSpace R X))`, then `ProjScalar (ProjSpace R X) ≃+* R`. -/
theorem projSpace_projScalar_equiv {R : Type u} {V : Type u}
    [DivisionRing R] [AddCommGroup V] [Module R V]
    (hrk : letI := projSpaceLiner R V; (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (ProjSpace R V))) :
    letI := projSpaceLiner R V
    letI := projScalarDivisionRing (ProjSpace R V)
    Nonempty (ProjScalar (ProjSpace R V) ≃+* R) := by
  let := projSpaceLiner R V
  by_cases hR : ∃ r : R, r ≠ 0 ∧ r ≠ 1
  · obtain ⟨B, hbase, hcardB⟩ := projSpaceLiner_exists_rBase_and_rank R V
    have hBne : B.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Cardinal.mk_eq_zero] at hcardB
      have : (3 : Cardinal) ≤ 0 := hrk.trans hcardB.le
      norm_num at this
    rcases hBne with ⟨p, hpB⟩
    let H : Submodule R V := Submodule.span R (B \ {p})
    have hpH : p ∉ H := by
      intro hpH
      rw [Submodule.mem_span_set] at hpH
      rcases hpH with ⟨f, hf_supp, hfp⟩
      let g : B →₀ R :=
        f.comapDomain (Subtype.val : B → V) Subtype.val_injective.injOn -
          Finsupp.single ⟨p, hpB⟩ 1
      have hgs : g.sum (fun b r => r • (b : V)) = 0 := by
        rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
          Finsupp.sum_single_index (zero_smul R p), one_smul]
        have hcomap :
            (f.comapDomain (Subtype.val : B → V) Subtype.val_injective.injOn).sum
              (fun b r => r • (b : V)) = f.sum (fun x r => r • x) :=
          Finsupp.sum_comapDomain (f := (Subtype.val : B → V)) (l := f) (g := fun x r => r • x)
            ⟨fun _ h => h, Subtype.val_injective.injOn,
              fun x hx => ⟨⟨x, (hf_supp hx).1⟩, hx, rfl⟩⟩
        rw [hcomap, hfp, sub_self]
      have hg0 : g = 0 := (hbase 0).unique hgs (by simp)
      have hgp : g ⟨p, hpB⟩ = 0 := by rw [hg0]; rfl
      have hfp0 : f p = 0 := by
        by_contra hne
        exact (hf_supp (Finsupp.mem_support_iff.mpr hne)).2 rfl
      simp [g, Finsupp.comapDomain_apply, hfp0] at hgp
    have hH_span : H ⊔ Submodule.span R {p} = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨f, hf, _⟩ := hbase x
      rw [← hf]
      refine Submodule.sum_mem (H ⊔ Submodule.span R {p}) (fun b _ => ?_)
      by_cases hbp : b.1 = p
      · dsimp only; rw [hbp]
        exact Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton p)))
      · exact Submodule.mem_sup_left
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.2, hbp⟩))
    have hH : IsRHyperplane H := by
      refine ⟨fun htop => hpH (htop.symm ▸ Submodule.mem_top), fun x hxH => ?_⟩
      rw [eq_top_iff]
      have hx_sup : x ∈ H ⊔ Submodule.span R {p} := hH_span.symm ▸ Submodule.mem_top
      rw [Submodule.mem_sup] at hx_sup
      simp only [Submodule.mem_span_singleton] at hx_sup
      rcases hx_sup with ⟨h, hhH, _, ⟨r, rfl⟩, hxh⟩
      have hr0 : r ≠ 0 := by
        rintro rfl; rw [zero_smul, add_zero] at hxh; exact hxH (hxh ▸ hhH)
      have hp_mem : p ∈ H ⊔ Submodule.span R {x} := by
        have hp_eq : p = r⁻¹ • (-h) + r⁻¹ • x := by
          rw [← hxh, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hr0, one_smul]; abel
        rw [hp_eq]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (H.smul_mem _ (H.neg_mem hhH)))
          (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))))
      rw [← hH_span]
      exact sup_le le_sup_left (by rw [Submodule.span_singleton_le_iff_mem]; exact hp_mem)
    have hℋ : IsHyperplane (projSubmodule H) Set.univ :=
      (projSpace_isHyperplane_iff _).mpr ⟨H, hH, rfl⟩
    let eH := hyperplaneLinerEquiv hH
    let := moduleLiner R H
    have hH_ne_bot : H ≠ ⊥ := by
      intro hbot
      have hBsub : B ⊆ {p} := by
        intro q hqB; by_contra hqp
        have hq0 : q = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span ⟨hqB, hqp⟩)
        have h1 : (Finsupp.single (⟨q, hqB⟩ : B) (1 : R)).sum (fun b r => r • (b : V)) = 0 := by
          simp [Finsupp.sum_single_index, hq0]
        have h2 : Finsupp.single (⟨q, hqB⟩ : B) (1 : R) = 0 := (hbase 0).unique h1 (by simp)
        exact one_ne_zero (α := R) (by simpa using congrArg (fun f : B →₀ R => f ⟨q, hqB⟩) h2)
      have hle1 : #B ≤ 1 := (Cardinal.mk_le_mk_of_subset hBsub).trans (by simp)
      rw [← hcardB] at hle1
      have : (3 : Cardinal) ≤ 1 := hrk.trans hle1
      norm_num at this
    have hPC : IsProjectiveCompletion (Set.univ \ projSubmodule H : Set (ProjSpace R V)) :=
      ((projSubmodule_isFlat_and_completion H).2 hH.1).2 hH_ne_bot
    have h3H : IsLong (H : Type u) 3 := moduleLiner_isLong_three hR
    have h3_comp : IsLong (Set.univ \ projSubmodule H : Set (ProjSpace R V)) 3 := by
      rintro S ⟨a, b, hab, rfl⟩
      have h1 := h3H _ ⟨eH.symm a, eH.symm b, fun h => hab (eH.symm.injective h), rfl⟩
      have h2 : #(eH '' line (eH.symm a) (eH.symm b)) = #(line (eH.symm a) (eH.symm b)) :=
        Cardinal.mk_image_eq eH.injective
      rw [eH.image_line, eH.apply_symm_apply, eH.apply_symm_apply] at h2
      exact h1.trans h2.symm.le
    have hrk_comp : 3 ≤ rank (Set.univ :
      Set (Set.univ \ projSubmodule H : Set (ProjSpace R V))) := by
      rwa [rank_eq_of_isProjectiveCompletion hPC h3_comp]
    have hrkH : 3 ≤ rank (Set.univ : Set H) := by
      have h1 := eH.rank_image Set.univ
      rw [Set.image_univ, eH.surjective.range_eq] at h1
      rwa [← h1]
    have hAffH : IsAffineSpace H := moduleLiner_isAffineSpace hR hrkH
    have hThH : IsThalesian H :=
      isThalesian_of_isDesarguesian_isProclus (moduleLiner_isDesarguesian R H)
        (isProclus_of_isPlayfair hAffH.isPlayfair)
    have hAffC : IsAffineSpace (Set.univ \ projSubmodule H : Set (ProjSpace R V)) :=
      ⟨h3_comp, ((parallelity_invariance eH 0).2.2.1).mp hAffH.isAffine,
        ((regularity_invariance eH 0).1).mp hAffH.isRegular, hrk_comp⟩
    have hThC : IsThalesian (Set.univ \ projSubmodule H : Set (ProjSpace R V)) :=
      eH.isThalesian_iff.mp hThH
    obtain ⟨e1⟩ := projScalar_equiv_of_isHyperplane
      (projSpaceLiner_isLong_three R V) (projSpaceLiner_isProjective R V) hℋ hAffC hThC
    let := thalesianScalarDivisionRing hAffH hThH
    let := thalesianScalarDivisionRing hAffC hThC
    let e2 := (eH.mapScalarRingEquiv hAffH hAffC hThH).symm
    let e3 := (moduleLiner_scalarRingEquiv (R := R) (X := H) hR hrkH).symm
    let := projScalarDivisionRing (ProjSpace R V)
    exact ⟨(e1.trans e2).trans e3⟩
  · push Not at hR
    have hSt : IsSteiner (ProjSpace R V) :=
      (projSpaceLiner_isSteiner_of_two_elem (R := R) (X := V) fun r => by
        by_cases hr0 : r = 0
        · exact Or.inl hr0
        · exact Or.inr (hR r hr0)).1
    have hNoTh : ¬ HasThalesianComplement (ProjSpace R V) := by
      rintro ⟨H, hH, hAffH, _⟩
      obtain ⟨a, b, hab⟩ := hAffH.exists_two_ne
      obtain ⟨c, hc, hca, hcb⟩ := hAffH.isLong_three.exists_third_point hab
      have hline : line a.1 b.1 = {a.1, b.1, c.1} := by
        have hsub : ({a.1, b.1, c.1} : Set (ProjSpace R V)) ⊆ line a.1 b.1 := by
          rintro z (rfl | rfl | rfl)
          · exact refl_left a.1 b.1
          · exact refl_right a.1 b.1
          · exact hc
        have hmk3 : #(line a.1 b.1) = 3 :=
          hSt.mk_line_pair (fun h => hab (Subtype.ext h))
        have hsub_mk : #({a.1, b.1, c.1} : Set (ProjSpace R V)) = 3 :=
          mk_triple_eq_three (fun h => hab (Subtype.ext h))
            (fun h => hca (Subtype.ext h.symm)) (fun h => hcb (Subtype.ext h.symm))
        by_contra hne
        have hss : ({a.1, b.1, c.1} : Set (ProjSpace R V)) ⊂ line a.1 b.1 :=
          hsub.ssubset_of_ne (Ne.symm hne)
        rcases Set.exists_of_ssubset hss with ⟨d, hdL, hd3⟩
        have hsub4 : ({a.1, b.1, c.1, d} : Set (ProjSpace R V)) ⊆ line a.1 b.1 := by
          rintro z (rfl | rfl | rfl | rfl)
          · exact refl_left a.1 b.1
          · exact refl_right a.1 b.1
          · exact hc
          · exact hdL
        have h4le : (4 : Cardinal.{u}) ≤ #(line a.1 b.1) := by
          rw [← mk_quad_eq_four (fun h => hab (Subtype.ext h))
            (fun h => hca (Subtype.ext h.symm)) (fun h => hd3 (Or.inl h.symm))
            (fun h => hcb (Subtype.ext h.symm)) (fun h => hd3 (Or.inr (Or.inl h.symm)))
            (fun h => hd3 (Or.inr (Or.inr h.symm)))]
          exact Cardinal.mk_le_mk_of_subset hsub4
        rw [hmk3] at h4le
        norm_num at h4le
      obtain ⟨z, hzL, hzH⟩ := line_inter_hyperplane_nonempty
        (projSpaceLiner_isProjective R V) ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩ hH
      rw [hline] at hzL
      rcases hzL with rfl | rfl | rfl
      · exact a.2.2 hzH
      · exact b.2.2 hzH
      · exact c.2.2 hzH
    have hR2 : ∀ r : R, r = 0 ∨ r = 1 := fun r => by
      by_cases hr0 : r = 0
      · exact Or.inl hr0
      · exact Or.inr (hR r hr0)
    have hF2 : ∀ x : F2.{u}, x = 0 ∨ x = 1 := by
      rintro ⟨x⟩
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hR_add : (1 : R) + 1 = 0 := by
      rcases hR2 (1 + 1) with h | h
      · exact h
      · exact absurd (add_left_cancel (h.trans (add_zero 1).symm)) one_ne_zero
    have hF2_add : (1 : F2.{u}) + 1 = 0 := by
      rcases hF2 (1 + 1) with h | h
      · exact h
      · exact absurd (add_left_cancel (h.trans (add_zero 1).symm)) one_ne_zero
    let fR : F2.{u} ≃+* R := by
      classical
      exact
        { toFun := fun x => if x = 0 then 0 else 1
          invFun := fun r => if r = 0 then 0 else 1
          left_inv := fun x => by rcases hF2 x with rfl | rfl <;> simp
          right_inv := fun r => by rcases hR2 r with rfl | rfl <;> simp
          map_mul' := fun x y => by
            rcases hF2 x with rfl | rfl <;> rcases hF2 y with rfl | rfl <;> simp
          map_add' := fun x y => by
            rcases hF2 x with rfl | rfl <;> rcases hF2 y with rfl | rfl <;>
              simp [hF2_add, hR_add] }
    let := projScalarDivisionRing (ProjSpace R V)
    exact ⟨(projScalarEquivNeg hNoTh).trans fR⟩

end ProjScalarDef

end Liner
