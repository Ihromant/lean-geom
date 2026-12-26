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
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.Isomorphisms.AffineIsomorphisms
import LeanGeom.Liner.Isomorphisms.ProjectiveSpaces
import LeanGeom.Liner.Isomorphisms.ProjectiveAutomorphisms

/-!
# Isomorphic Classification of Desarguesian Proaffine Spaces (Chapter 18, §18.5)

This file formalizes §18.5 of *Liner Geometry*:
- `LinerEquiv.projScalarEquiv`: invariance of `ProjScalar` under liner isomorphisms of
  3-long projective spaces.
- **Theorem 18.5.1**: every Desarguesian projective space `X` is isomorphic to
  `ProjSpace (ProjScalar X) (B →₀ ProjScalar X)` with `#B = rank Set.univ`.
- **Corollary 18.5.2**: two Desarguesian projective spaces `X, Y` are isomorphic iff
  `rank Set.univ = rank Set.univ` and `ProjScalar X ≃+* ProjScalar Y`.
- **Theorem 18.5.3**: two Desarguesian proaffine spaces `X, Y` are isomorphic iff their
  horizons have equal rank, equal relative rank in their spread completions, and their
  spread completions have isomorphic scalar division rings.
-/

namespace Liner

universe u

open scoped Cardinal

section ProjSpaceEquivHelpers

/-- A ring isomorphism `I : R ≃+* S` and a bijection `f : B ≃ C` induce a liner isomorphism
between `ProjSpace R (B →₀ R)` and `ProjSpace S (C →₀ S)`. -/
noncomputable def projSpaceFinsuppEquiv {R S B C : Type u} [DivisionRing R] [DivisionRing S]
    (I : R ≃+* S) (f : B ≃ C) :
    letI := projSpaceLiner R (B →₀ R)
    letI := projSpaceLiner S (C →₀ S)
    LinerEquiv (ProjSpace R (B →₀ R)) (ProjSpace S (C →₀ S)) := by
  letI := projSpaceLiner R (B →₀ R)
  letI := projSpaceLiner S (C →₀ S)
  let g : (B →₀ R) ≃ (C →₀ S) :=
    { toFun := fun c => (c.mapRange I I.map_zero).equivMapDomain f
      invFun := fun d => (d.equivMapDomain f.symm).mapRange I.symm I.symm.map_zero
      left_inv := fun c => by ext b; simp [Finsupp.equivMapDomain_apply]
      right_inv := fun d => by ext c; simp [Finsupp.equivMapDomain_apply] }
  have hg_zero : g 0 = 0 := by ext c; simp [g]
  have hg_add : ∀ x y, g (x + y) = g x + g y := by
    intro x y; ext c; simp [g, Finsupp.equivMapDomain_apply]
  have hg_smul : ∀ (r : R) x, g (r • x) = I r • g x := by
    intro r x; ext c; simp [g, Finsupp.equivMapDomain_apply]
  have hg_symm_zero : g.symm 0 = 0 := by
    apply g.injective; rw [g.apply_symm_apply, hg_zero]
  have hg_symm_add : ∀ x y, g.symm (x + y) = g.symm x + g.symm y := by
    intro x y; apply g.injective
    rw [hg_add, g.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply]
  have hg_symm_smul : ∀ (s : S) x, g.symm (s • x) = I.symm s • g.symm x := by
    intro s x; apply g.injective
    rw [hg_smul, I.apply_symm_apply, g.apply_symm_apply, g.apply_symm_apply]
  let mapSub : Submodule R (B →₀ R) → Submodule S (C →₀ S) := fun M =>
    { carrier := g '' (M : Set (B →₀ R))
      zero_mem' := ⟨0, M.zero_mem, hg_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, M.add_mem hx hy, hg_add x y⟩
      smul_mem' := by
        rintro s _ ⟨x, hx, rfl⟩
        exact ⟨I.symm s • x, M.smul_mem _ hx, by rw [hg_smul, I.apply_symm_apply]⟩ }
  let invSub : Submodule S (C →₀ S) → Submodule R (B →₀ R) := fun N =>
    { carrier := g.symm '' (N : Set (C →₀ S))
      zero_mem' := ⟨0, N.zero_mem, hg_symm_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, hg_symm_add x y⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        exact ⟨I r • x, N.smul_mem _ hx, by rw [hg_symm_smul, I.symm_apply_apply]⟩ }
  have hmap_span : ∀ x : B →₀ R, mapSub (Submodule.span R {x}) = Submodule.span S {g x} := by
    intro x
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      rw [hg_smul]
      exact Submodule.mem_span_singleton.mpr ⟨I r, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨x, Submodule.subset_span (Set.mem_singleton x), rfl⟩
  have hinv_span : ∀ y : C →₀ S, invSub (Submodule.span S {y}) = Submodule.span R {g.symm y} := by
    intro y
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨s, rfl⟩
      rw [hg_symm_smul]
      exact Submodule.mem_span_singleton.mpr ⟨I.symm s, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨y, Submodule.subset_span (Set.mem_singleton y), rfl⟩
  let toEquiv : ProjSpace R (B →₀ R) ≃ ProjSpace S (C →₀ S) :=
    { toFun := fun L => ⟨mapSub L.1, by
        rcases L.2 with ⟨x, hx0, hLx⟩
        refine ⟨g x, fun h => hx0 (g.injective (h.trans hg_zero.symm)), ?_⟩
        rw [hLx, hmap_span]⟩
      invFun := fun L => ⟨invSub L.1, by
        rcases L.2 with ⟨y, hy0, hLy⟩
        refine ⟨g.symm y, fun h => hy0 (g.symm.injective (h.trans hg_symm_zero.symm)), ?_⟩
        rw [hLy, hinv_span]⟩
      left_inv := fun L => Subtype.ext (by
        ext x
        change x ∈ g.symm '' (g '' (L.1 : Set (B →₀ R))) ↔ x ∈ L.1
        simp)
      right_inv := fun L => Subtype.ext (by
        ext y
        change y ∈ g '' (g.symm '' (L.1 : Set (C →₀ S))) ↔ y ∈ L.1
        simp) }
  exact
    { toEquiv := toEquiv
      map_L_iff := fun {A B₁ C₁} => by
        change mapSub B₁.1 ≤ mapSub A.1 ⊔ mapSub C₁.1 ↔ B₁.1 ≤ A.1 ⊔ C₁.1
        constructor
        · intro h x hx
          have hmem : g x ∈ mapSub A.1 ⊔ mapSub C₁.1 := h ⟨x, hx, rfl⟩
          rw [Submodule.mem_sup] at hmem
          rcases hmem with ⟨_, ⟨a, ha, rfl⟩, _, ⟨c, hc, rfl⟩, heq⟩
          have hxeq : a + c = x := g.injective ((hg_add a c).trans heq)
          exact hxeq ▸ Submodule.add_mem_sup ha hc
        · rintro h _ ⟨x, hx, rfl⟩
          have hmem : x ∈ A.1 ⊔ C₁.1 := h hx
          rw [Submodule.mem_sup] at hmem
          rcases hmem with ⟨a, ha, c, hc, rfl⟩
          rw [hg_add]
          exact Submodule.add_mem_sup ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩ }

/-- An `R`-base `B` of an `R`-module `V` induces a liner isomorphism
`ProjSpace R V ≃ ProjSpace R (B →₀ R)`. -/
noncomputable def projSpaceEquivFinsuppOfIsRBase {R V : Type u}
    [DivisionRing R] [AddCommGroup V] [Module R V] {B : Set V} (hB : IsRBase (R := R) B) :
    letI := projSpaceLiner R V
    letI := projSpaceLiner R (B →₀ R)
    LinerEquiv (ProjSpace R V) (ProjSpace R (B →₀ R)) := by
  letI := projSpaceLiner R V
  letI := projSpaceLiner R (B →₀ R)
  let c : V → (B →₀ R) := fun x => Classical.choose (hB x)
  have hc_spec : ∀ x : V, (c x).sum (fun b r => r • (b : V)) = x :=
    fun x => (Classical.choose_spec (hB x)).1
  have hc_uniq : ∀ (x : V) (g : B →₀ R), g.sum (fun b r => r • (b : V)) = x → g = c x :=
    fun x g hg => (Classical.choose_spec (hB x)).2 g hg
  let eV : V ≃ₗ[R] (B →₀ R) :=
    { toFun := c
      invFun := fun g => g.sum (fun b r => r • (b : V))
      left_inv := hc_spec
      right_inv := fun g => (hc_uniq _ g rfl).symm
      map_add' := fun x y => by
        refine (hc_uniq (x + y) (c x + c y) ?_).symm
        rw [Finsupp.sum_add_index' (fun b => zero_smul R b.1) (fun b r s => add_smul r s b.1),
          hc_spec x, hc_spec y]
      map_smul' := fun r x => by
        refine (hc_uniq (r • x) (r • c x) ?_).symm
        have h1 : r • c x = (c x).mapRange (r * ·) (mul_zero r) := by ext b; simp
        rw [h1, Finsupp.sum_mapRange_index (fun b => zero_smul R b.1)]
        simp only [Finsupp.sum, mul_smul, ← Finset.smul_sum]
        exact congrArg (r • ·) (hc_spec x) }
  have hmap_mem : ∀ L : ProjSpace R V,
      ∃ b : B →₀ R, b ≠ 0 ∧ Submodule.map (eV : V →ₗ[R] (B →₀ R)) L.1 = Submodule.span R {b} := by
    intro L
    rcases L.2 with ⟨x, hx0, hLx⟩
    refine ⟨eV x, fun h => hx0 (eV.injective (h.trans eV.map_zero.symm)), ?_⟩
    rw [hLx, Submodule.map_span, Set.image_singleton]
    rfl
  have hinv_mem : ∀ L : ProjSpace R (B →₀ R),
      ∃ x : V, x ≠ 0 ∧ Submodule.map (eV.symm : (B →₀ R) →ₗ[R] V) L.1 = Submodule.span R {x} := by
    intro L
    rcases L.2 with ⟨b, hb0, hLb⟩
    refine ⟨eV.symm b, fun h => hb0 (eV.symm.injective (h.trans eV.symm.map_zero.symm)), ?_⟩
    rw [hLb, Submodule.map_span, Set.image_singleton]
    rfl
  exact
    { toEquiv :=
        { toFun := fun L => ⟨Submodule.map (eV : V →ₗ[R] (B →₀ R)) L.1, hmap_mem L⟩
          invFun := fun L => ⟨Submodule.map (eV.symm : (B →₀ R) →ₗ[R] V) L.1, hinv_mem L⟩
          left_inv := fun L => Subtype.ext (by ext x; simp)
          right_inv := fun L => Subtype.ext (by ext x; simp) }
      map_L_iff := fun {A B₁ C₁} => by
        change Submodule.map (eV : V →ₗ[R] (B →₀ R)) B₁.1 ≤
          Submodule.map (eV : V →ₗ[R] (B →₀ R)) A.1 ⊔ Submodule.map (eV : V →ₗ[R] (B →₀ R)) C₁.1 ↔
          B₁.1 ≤ A.1 ⊔ C₁.1
        rw [← Submodule.map_sup]
        constructor
        · intro h x hx
          rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
          exact (eV.injective hyx) ▸ hy
        · intro h
          exact Submodule.map_mono h }

/-- Invariance of `ProjScalar` under liner isomorphisms of 3-long projective spaces. -/
theorem LinerEquiv.projScalarEquiv {X Y : Type u} [Liner X] [Liner Y]
    (h3X : IsLong X 3) (hProjX : IsProjective X) (e : LinerEquiv X Y) :
    letI := projScalarDivisionRing X
    letI := projScalarDivisionRing Y
    Nonempty (ProjScalar X ≃+* ProjScalar Y) := by
  have h3Y : IsLong Y 3 := by
    rintro S ⟨a, b, hab, rfl⟩
    have h1 := h3X _ ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective h), rfl⟩
    have h2 : #(e '' line (e.symm a) (e.symm b)) = #(line (e.symm a) (e.symm b)) :=
      Cardinal.mk_image_eq e.injective
    rw [e.image_line, e.apply_symm_apply, e.apply_symm_apply] at h2
    exact h1.trans h2.symm.le
  have hProjY : IsProjective Y := ((parallelity_invariance e 0).1).mp hProjX
  have hmapHyp : ∀ {H : Set X}, IsHyperplane H Set.univ → IsHyperplane (e '' H) Set.univ := by
    intro H hH
    refine ⟨(e.isFlat_image_iff _).mpr hH.1, isFlat_univ, ?_, fun C hC hsub _ => ?_⟩
    · refine ⟨Set.subset_univ _, fun huniv => hH.2.2.1.ne (Set.eq_univ_of_forall fun x => ?_)⟩
      rcases huniv (Set.mem_univ (e x)) with ⟨z, hz, hzx⟩
      exact (e.injective hzx) ▸ hz
    · have hC' : IsFlat (e.symm '' C) := (e.symm.isFlat_image_iff _).mpr hC
      have hsub' : H ⊆ e.symm '' C :=
        fun x hx => ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      rcases hH.2.2.2 (e.symm '' C) hC' hsub' (Set.subset_univ _) with heq | heq
      · left
        ext y
        exact ⟨fun hy => ⟨e.symm y, heq ▸ ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩, fun hy => hsub hy⟩
      · right
        ext y
        simp only [Set.mem_univ, iff_true]
        rcases (heq.symm ▸ Set.mem_univ (e.symm y)) with ⟨z, hz, hzy⟩
        exact (e.symm.injective hzy) ▸ hz
  have hrestrict : ∀ H : Set X,
      LinerEquiv (Set.univ \ H : Set X) (Set.univ \ (e '' H) : Set Y) := fun H =>
    { toEquiv :=
        { toFun := fun x => ⟨e x.1, Set.mem_univ _, fun ⟨z, hz, hzx⟩ =>
            x.2.2 ((e.injective hzx) ▸ hz)⟩
          invFun := fun y => ⟨e.symm y.1, Set.mem_univ _, fun hx =>
            y.2.2 ⟨e.symm y.1, hx, e.apply_symm_apply y.1⟩⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
      map_L_iff := fun {_ _ _} => e.map_L_iff }
  have hAff_iff : ∀ {A B : Type u} [Liner A] [Liner B] (f : LinerEquiv A B),
      IsAffineSpace A → IsAffineSpace B := fun f hA =>
    ⟨by rintro S ⟨a, b, hab, rfl⟩
        have h1 := hA.isLong_three _ ⟨f.symm a, f.symm b, fun h => hab (f.symm.injective h), rfl⟩
        have h2 : #(f '' line (f.symm a) (f.symm b)) = #(line (f.symm a) (f.symm b)) :=
          Cardinal.mk_image_eq f.injective
        rw [f.image_line, f.apply_symm_apply, f.apply_symm_apply] at h2
        exact h1.trans h2.symm.le,
     ((parallelity_invariance f 0).2.2.1).mp hA.isAffine,
     ((regularity_invariance f 0).1).mp hA.isRegular,
     by have h1 := f.rank_image Set.univ
        rw [Set.image_univ, f.surjective.range_eq] at h1
        rw [h1]; exact hA.three_le_rank⟩
  by_cases hTh : HasThalesianComplement X
  · set H := Classical.choose hTh
    have hH : IsHyperplane H Set.univ := (Classical.choose_spec hTh).1
    have hAffH : IsAffineSpace (Set.univ \ H : Set X) := (Classical.choose_spec hTh).2.1
    have hThH : IsThalesian (Set.univ \ H : Set X) := (Classical.choose_spec hTh).2.2
    let f := hrestrict H
    have heH : IsHyperplane (e '' H) Set.univ := hmapHyp hH
    have hAffY : IsAffineSpace (Set.univ \ (e '' H) : Set Y) := hAff_iff f hAffH
    have hThY : IsThalesian (Set.univ \ (e '' H) : Set Y) := f.isThalesian_iff.mp hThH
    obtain ⟨eY⟩ := projScalar_equiv_of_isHyperplane h3Y hProjY heH hAffY hThY
    let := projScalarDivisionRing X
    let := projScalarDivisionRing Y
    let := thalesianScalarDivisionRing hAffH hThH
    let := thalesianScalarDivisionRing hAffY hThY
    exact ⟨((projScalarEquivPos hTh).trans (f.mapScalarRingEquiv hAffH hAffY hThH)).trans eY.symm⟩
  · have hThY : ¬ HasThalesianComplement Y := by
      rintro ⟨H', hH', hAffH', hThH'⟩
      have hH : IsHyperplane (e.symm '' H') Set.univ := by
        refine ⟨(e.symm.isFlat_image_iff _).mpr hH'.1, isFlat_univ, ?_, fun C hC hsub _ => ?_⟩
        · refine ⟨Set.subset_univ _, fun huniv => hH'.2.2.1.ne (Set.eq_univ_of_forall fun y => ?_)⟩
          rcases huniv (Set.mem_univ (e.symm y)) with ⟨z, hz, hzy⟩
          exact (e.symm.injective hzy) ▸ hz
        · have hC' : IsFlat (e '' C) := (e.isFlat_image_iff _).mpr hC
          have hsub' : H' ⊆ e '' C :=
            fun y hy => ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
          rcases hH'.2.2.2 (e '' C) hC' hsub' (Set.subset_univ _) with heq | heq
          · left
            ext x
            exact ⟨fun hx => ⟨e x, heq ▸ ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩, fun hx => hsub hx⟩
          · right
            ext x
            simp only [Set.mem_univ, iff_true]
            rcases (heq.symm ▸ Set.mem_univ (e x)) with ⟨z, hz, hzx⟩
            exact (e.injective hzx) ▸ hz
      let f' : LinerEquiv (Set.univ \ H' : Set Y) (Set.univ \ (e.symm '' H') : Set X) :=
        { toEquiv :=
            { toFun := fun y => ⟨e.symm y.1, Set.mem_univ _, fun ⟨z, hz, hzy⟩ =>
                y.2.2 ((e.symm.injective hzy) ▸ hz)⟩
              invFun := fun x => ⟨e x.1, Set.mem_univ _, fun hy =>
                x.2.2 ⟨e x.1, hy, e.symm_apply_apply x.1⟩⟩
              left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
              right_inv := fun x => Subtype.ext (e.symm_apply_apply x.1) }
          map_L_iff := fun {_ _ _} => e.symm.map_L_iff }
      exact hTh ⟨e.symm '' H', hH, hAff_iff f' hAffH', f'.isThalesian_iff.mp hThH'⟩
    let := projScalarDivisionRing X
    let := projScalarDivisionRing Y
    exact ⟨(projScalarEquivNeg hTh).trans (projScalarEquivNeg hThY).symm⟩

end ProjSpaceEquivHelpers

section ProjectiveClassification

variable {X Y : Type u} [Liner X] [Liner Y]

/-- **Theorem 18.5.1.** Every Desarguesian projective space `X` is isomorphic to the projective
space `ProjSpace (ProjScalar X) (B →₀ ProjScalar X)` for a type `B` with `#B = rank Set.univ`. -/
theorem exists_equiv_projSpace_finsupp_of_isDesarguesian
    (h3 : IsLong X 3) (hProj : IsProjective X) (hrk : 3 ≤ rank (Set.univ : Set X))
    (hDes : IsDesarguesian X) :
    letI := projScalarDivisionRing X
    ∃ B : Type u, #B = rank (Set.univ : Set X) ∧
      letI := projSpaceLiner (ProjScalar X) (B →₀ ProjScalar X)
      Nonempty (LinerEquiv X (ProjSpace (ProjScalar X) (B →₀ ProjScalar X))) := by
  obtain ⟨R, _, V, _, _, ⟨e⟩⟩ := (isDesarguesian_iff_equiv_projSpace h3 hProj hrk).mp hDes
  let := projSpaceLiner R V
  have hrkV : 3 ≤ rank (Set.univ : Set (ProjSpace R V)) := by
    have h1 := e.rank_image Set.univ
    rw [Set.image_univ, e.surjective.range_eq] at h1
    rwa [h1]
  obtain ⟨B, hB, hcardB⟩ := projSpaceLiner_exists_rBase_and_rank R V
  have hcardX : #B = rank (Set.univ : Set X) := by
    have h1 := e.rank_image Set.univ
    rw [Set.image_univ, e.surjective.range_eq] at h1
    exact hcardB.symm.trans h1
  obtain ⟨I1⟩ := e.projScalarEquiv h3 hProj
  obtain ⟨I2⟩ := projSpace_projScalar_equiv (R := R) (V := V) hrkV
  let := projScalarDivisionRing X
  let := projScalarDivisionRing (ProjSpace R V)
  let := projSpaceLiner R ((B : Type u) →₀ R)
  let := projSpaceLiner (ProjScalar X) ((B : Type u) →₀ ProjScalar X)
  let I : R ≃+* ProjScalar X := (I1.trans I2).symm
  let e1 := projSpaceEquivFinsuppOfIsRBase hB
  let e2 := projSpaceFinsuppEquiv I (Equiv.refl (B : Type u))
  refine ⟨B, hcardX, ⟨{
    toEquiv := (e.toEquiv.trans e1.toEquiv).trans e2.toEquiv
    map_L_iff := fun {a b c} => by
      change L (e2 (e1 (e a))) (e2 (e1 (e b))) (e2 (e1 (e c))) ↔ L a b c
      rw [e2.map_L_iff, e1.map_L_iff, e.map_L_iff] }⟩⟩

/-- **Corollary 18.5.2.** Two Desarguesian projective spaces `X, Y` are isomorphic if and only
if `rank Set.univ = rank Set.univ` and `ProjScalar X ≃+* ProjScalar Y`. -/
theorem nonempty_linerEquiv_iff_of_isDesarguesian_projective
    (h3X : IsLong X 3) (hProjX : IsProjective X) (hrkX : 3 ≤ rank (Set.univ : Set X))
    (hDesX : IsDesarguesian X)
    (h3Y : IsLong Y 3) (hProjY : IsProjective Y) (hrkY : 3 ≤ rank (Set.univ : Set Y))
    (hDesY : IsDesarguesian Y) :
    letI := projScalarDivisionRing X
    letI := projScalarDivisionRing Y
    Nonempty (LinerEquiv X Y) ↔
      rank (Set.univ : Set X) = rank (Set.univ : Set Y) ∧
      Nonempty (ProjScalar X ≃+* ProjScalar Y) := by
  let := projScalarDivisionRing X
  let := projScalarDivisionRing Y
  constructor
  · rintro ⟨e⟩
    refine ⟨?_, e.projScalarEquiv h3X hProjX⟩
    have h1 := e.rank_image Set.univ
    rw [Set.image_univ, e.surjective.range_eq] at h1
    exact h1.symm
  · rintro ⟨hrk, ⟨I⟩⟩
    obtain ⟨BX, hBX, ⟨eX⟩⟩ := exists_equiv_projSpace_finsupp_of_isDesarguesian h3X hProjX hrkX hDesX
    obtain ⟨BY, hBY, ⟨eY⟩⟩ := exists_equiv_projSpace_finsupp_of_isDesarguesian h3Y hProjY hrkY hDesY
    rcases Cardinal.eq.mp (hBX.trans (hrk.trans hBY.symm)) with ⟨f⟩
    let := projSpaceLiner (ProjScalar X) (BX →₀ ProjScalar X)
    let := projSpaceLiner (ProjScalar Y) (BY →₀ ProjScalar Y)
    let eXY := projSpaceFinsuppEquiv I f
    exact ⟨{
      toEquiv := (eX.toEquiv.trans eXY.toEquiv).trans eY.toEquiv.symm
      map_L_iff := fun {a b c} => by
        change L (eY.symm (eXY (eX a))) (eY.symm (eXY (eX b))) (eY.symm (eXY (eX c))) ↔ L a b c
        rw [eY.symm.map_L_iff, eXY.map_L_iff, eX.map_L_iff] }⟩

end ProjectiveClassification

section ProaffineClassification

variable {X Y : Type u} [Liner X] [Liner Y]

/-- Relative rank is preserved under liner isomorphisms. -/
lemma LinerEquiv.relRank_image (e : LinerEquiv X Y) (B A : Set X) :
    relRank (e '' B) (e '' A) = relRank B A := by
  apply le_antisymm
  · obtain ⟨C, hAC, hCmk⟩ := exists_set_mk_eq_relRank B A
    have hsub : e '' A ⊆ flatHull (e '' B ∪ e '' C) := by
      rw [← Set.image_union, ← image_flatHull e]
      exact Set.image_mono hAC
    calc relRank (e '' B) (e '' A) ≤ #(e '' C) := relRank_le_mk_of_subset hsub
      _ = #C := Cardinal.mk_image_eq e.injective
      _ = relRank B A := hCmk
  · obtain ⟨C, hAC, hCmk⟩ := exists_set_mk_eq_relRank (e '' B) (e '' A)
    have hsub : A ⊆ flatHull (B ∪ e.symm '' C) := by
      have h1 : e.symm '' (e '' A) ⊆ flatHull (e.symm '' (e '' B ∪ C)) := by
        rw [← image_flatHull e.symm]
        exact Set.image_mono hAC
      rw [Set.image_union] at h1
      have hA : e.symm '' (e '' A) = A := by
        ext x
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [e.symm_apply_apply]
        · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      have hB : e.symm '' (e '' B) = B := by
        ext x
        constructor
        · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rwa [e.symm_apply_apply]
        · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      rwa [hA, hB] at h1
    calc relRank B A ≤ #(e.symm '' C) := relRank_le_mk_of_subset hsub
      _ = #C := Cardinal.mk_image_eq e.symm.injective
      _ = relRank (e '' B) (e '' A) := hCmk

/-- **Theorem 18.5.3.** Two Desarguesian proaffine spaces `X, Y` (3-long, regular, proaffine,
Desarguesian, rank `≥ 3`) are isomorphic if and only if their horizons in their spread
completions have equal rank and equal relative rank, and their spread completions have
isomorphic scalar division rings. -/
theorem nonempty_linerEquiv_iff_of_isDesarguesian_proaffine
    (h3X : IsLong X 3) (hPAX : IsProaffine X) (hRegX : IsRegular X)
    (hrkX : 3 ≤ rank (Set.univ : Set X)) (hDesX : IsDesarguesian X)
    (h3Y : IsLong Y 3) (hPAY : IsProaffine Y) (hRegY : IsRegular Y)
    (hrkY : 3 ≤ rank (Set.univ : Set Y)) (hDesY : IsDesarguesian Y) :
    have hCRX : IsCompletelyRegular X :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDesX hPAX hRegX
    have hCRY : IsCompletelyRegular Y :=
      isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDesY hPAY hRegY
    letI := spreadCompletionLiner hCRX.1
    letI := spreadCompletionLiner hCRY.1
    letI := projScalarDivisionRing (SpreadCompletion X)
    letI := projScalarDivisionRing (SpreadCompletion Y)
    Nonempty (LinerEquiv X Y) ↔
      rank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) =
        rank (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)) ∧
      relRank (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) Set.univ =
        relRank (Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)) Set.univ ∧
      Nonempty (ProjScalar (SpreadCompletion X) ≃+* ProjScalar (SpreadCompletion Y)) := by
  have hCRX : IsCompletelyRegular X :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDesX hPAX hRegX
  have hCRY : IsCompletelyRegular Y :=
    isCompletelyRegular_of_isDesarguesian_isProaffine_isRegular hDesY hPAY hRegY
  let := spreadCompletionLiner hCRX.1
  let := spreadCompletionLiner hCRY.1
  let := projScalarDivisionRing (SpreadCompletion X)
  let := projScalarDivisionRing (SpreadCompletion Y)
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hempty, rank_empty] at hrkX
    norm_num at hrkX
  have hYne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hempty : (Set.univ : Set Y) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hempty, rank_empty] at hrkY
    norm_num at hrkY
  have hPCX : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRX hXne (Or.inl h3X)
  have hPCY : IsProjectiveCompletion (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRY hYne (Or.inl h3Y)
  have hDesX_sc : IsDesarguesian (SpreadCompletion X) :=
    isDesarguesian_spreadCompletion hDesX hCRX
  have hDesY_sc : IsDesarguesian (SpreadCompletion Y) :=
    isDesarguesian_spreadCompletion hDesY hCRY
  have eInlX : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    { toEquiv := Equiv.ofBijective (fun x => ⟨Sum.inl x, x, rfl⟩)
        ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ => ⟨x, rfl⟩⟩
      map_L_iff := fun {_ _ _} => Iff.rfl }
  have eInlY : LinerEquiv Y (Set.range (Sum.inl : Y → SpreadCompletion Y)) :=
    { toEquiv := Equiv.ofBijective (fun y => ⟨Sum.inl y, y, rfl⟩)
        ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h), fun ⟨_, y, rfl⟩ => ⟨y, rfl⟩⟩
      map_L_iff := fun {_ _ _} => Iff.rfl }
  have h3_rngX : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
    rintro S ⟨a, b, hab, rfl⟩
    have h1 := h3X _ ⟨eInlX.symm a, eInlX.symm b, fun h => hab (eInlX.symm.injective h), rfl⟩
    have h2 : #(eInlX '' line (eInlX.symm a) (eInlX.symm b)) =
        #(line (eInlX.symm a) (eInlX.symm b)) := Cardinal.mk_image_eq eInlX.injective
    rw [eInlX.image_line, eInlX.apply_symm_apply, eInlX.apply_symm_apply] at h2
    exact h1.trans h2.symm.le
  have h3_rngY : IsLong (Set.range (Sum.inl : Y → SpreadCompletion Y)) 3 := by
    rintro S ⟨a, b, hab, rfl⟩
    have h1 := h3Y _ ⟨eInlY.symm a, eInlY.symm b, fun h => hab (eInlY.symm.injective h), rfl⟩
    have h2 : #(eInlY '' line (eInlY.symm a) (eInlY.symm b)) =
        #(line (eInlY.symm a) (eInlY.symm b)) := Cardinal.mk_image_eq eInlY.injective
    rw [eInlY.image_line, eInlY.apply_symm_apply, eInlY.apply_symm_apply] at h2
    exact h1.trans h2.symm.le
  have hrkX_sc : 3 ≤ rank (Set.univ : Set (SpreadCompletion X)) := by
    rw [← rank_eq_of_isProjectiveCompletion hPCX h3_rngX]
    have h1 := eInlX.rank_image Set.univ
    rw [Set.image_univ, eInlX.surjective.range_eq] at h1
    rwa [h1]
  have hrkY_sc : 3 ≤ rank (Set.univ : Set (SpreadCompletion Y)) := by
    rw [← rank_eq_of_isProjectiveCompletion hPCY h3_rngY]
    have h1 := eInlY.rank_image Set.univ
    rw [Set.image_univ, eInlY.surjective.range_eq] at h1
    rwa [h1]
  set bdX : Set (SpreadCompletion X) := Set.range (Sum.inr : Boundary X → SpreadCompletion X)
  set bdY : Set (SpreadCompletion Y) := Set.range (Sum.inr : Boundary Y → SpreadCompletion Y)
  have hbdX_flat : IsFlat bdX := by
    have h := isFlat_boundary hCRX.1
    rwa [Set.image_univ] at h
  have hbdY_flat : IsFlat bdY := by
    have h := isFlat_boundary hCRY.1
    rwa [Set.image_univ] at h
  constructor
  · rintro ⟨e⟩
    obtain ⟨E, hE⟩ := (existsUnique_spreadCompletion_equiv hCRX.1 hCRY.1 e).exists
    have hE_bd : E '' bdX = bdY := by
      ext y
      constructor
      · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
        rcases h : E (Sum.inr d) with y' | d'
        · exfalso
          have h1 : E (Sum.inl (e.symm y')) = Sum.inl y' := by
            rw [hE, e.apply_symm_apply]
          have h2 := E.injective (h.trans h1.symm)
          exact Sum.inr_ne_inl h2
        · exact ⟨d', rfl⟩
      · rintro ⟨d', rfl⟩
        refine ⟨E.symm (Sum.inr d'), ?_, E.apply_symm_apply _⟩
        rcases h : E.symm (Sum.inr d') with x | d
        · exfalso
          have h1 : E (Sum.inl x) = Sum.inr d' := by rw [← h, E.apply_symm_apply]
          rw [hE] at h1
          exact Sum.inl_ne_inr h1
        · exact ⟨d, rfl⟩
    refine ⟨?_, ?_, E.projScalarEquiv hPCX.1.1 hPCX.2.1⟩
    · rw [← hE_bd, E.rank_image]
    · have h1 := E.relRank_image bdX Set.univ
      rw [hE_bd, Set.image_univ, E.surjective.range_eq] at h1
      exact h1.symm
  · rintro ⟨hrk_bd, hrel_bd, hsc⟩
    have hExX : HasExchange (SpreadCompletion X) :=
      (isRanked_and_hasExchange_of_isProjective hPCX.2.1).2
    have hExY : HasExchange (SpreadCompletion Y) :=
      (isRanked_and_hasExchange_of_isProjective hPCY.2.1).2
    have hrk_eq : rank (Set.univ : Set (SpreadCompletion X)) =
        rank (Set.univ : Set (SpreadCompletion Y)) := by
      rw [rank_eq_add_relRank (flatHull_mono (Set.subset_univ bdX))
            (hasKExchange_of_hasExchange hExX _),
          rank_eq_add_relRank (flatHull_mono (Set.subset_univ bdY))
            (hasKExchange_of_hasExchange hExY _),
          hrk_bd, hrel_bd]
    obtain ⟨Φ⟩ := (nonempty_linerEquiv_iff_of_isDesarguesian_projective
      hPCX.1.1 hPCX.2.1 hrkX_sc hDesX_sc hPCY.1.1 hPCY.2.1 hrkY_sc hDesY_sc).mpr ⟨hrk_eq, hsc⟩
    obtain ⟨A, _, hAmax⟩ := exists_maximal_relIndependent (∅ : Set (SpreadCompletion X)) bdX
      (Set.empty_subset _) (fun _ h => False.elim h)
    obtain ⟨A', _, hA'max⟩ := exists_maximal_relIndependent (∅ : Set (SpreadCompletion Y)) bdY
      (Set.empty_subset _) (fun _ h => False.elim h)
    have hA_span : flatHull A = bdX := by
      apply Set.Subset.antisymm (flatHull_minimal hbdX_flat hAmax.1)
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hExX _) hAmax
      simpa only [Set.empty_union] using this
    have hA'_span : flatHull A' = bdY := by
      apply Set.Subset.antisymm (flatHull_minimal hbdY_flat hA'max.1)
      have := subset_flatHull_union_of_isMaximalRelIndependent
        (hasKExchange_of_hasExchange hExY _) hA'max
      simpa only [Set.empty_union] using this
    obtain ⟨B, hAB, hBmax⟩ := exists_maximal_relIndependent (∅ : Set (SpreadCompletion X)) Set.univ
      (Set.subset_univ A) hAmax.2.1
    obtain ⟨B', hA'B', hB'max⟩ := exists_maximal_relIndependent
      (∅ : Set (SpreadCompletion Y)) Set.univ (Set.subset_univ A') hA'max.2.1
    have hrel_max_X : IsMaximalRelIndependent bdX Set.univ (B \ A) := by
      refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
      · intro x hx hmem
        rw [← hA_span, flatHull_union_flatHull_left] at hmem
        have h1 : A ∪ ((B \ A) \ {x}) = B \ {x} := by
          ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (hzA | ⟨⟨hzB, _⟩, hzx⟩)
            · exact ⟨hAB hzA, fun h => hx.2 (h ▸ hzA)⟩
            · exact ⟨hzB, hzx⟩
          · rintro ⟨hzB, hzx⟩
            by_cases hzA : z ∈ A
            · exact Or.inl hzA
            · exact Or.inr ⟨⟨hzB, hzA⟩, hzx⟩
        rw [h1] at hmem
        exact hBmax.2.1 x hx.1 (by rw [Set.empty_union]; exact hmem)
      · apply Set.Subset.antisymm hsub
        intro x hxJ
        by_contra hxnot
        have hspanB : flatHull B = Set.univ := by
          apply Set.eq_univ_of_univ_subset
          have := subset_flatHull_union_of_isMaximalRelIndependent
            (hasKExchange_of_hasExchange hExX _) hBmax
          simpa only [Set.empty_union] using this
        have hsub' : B ⊆ bdX ∪ (J \ {x}) := by
          intro z hzB
          by_cases hzA : z ∈ A
          · exact Or.inl (hAmax.1 hzA)
          · exact Or.inr ⟨hsub ⟨hzB, hzA⟩, fun h => hxnot (h ▸ ⟨hzB, hzA⟩)⟩
        exact hJ x hxJ (flatHull_mono hsub' (hspanB.symm ▸ Set.mem_univ x))
    have hrel_max_Y : IsMaximalRelIndependent bdY Set.univ (B' \ A') := by
      refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
      · intro x hx hmem
        rw [← hA'_span, flatHull_union_flatHull_left] at hmem
        have h1 : A' ∪ ((B' \ A') \ {x}) = B' \ {x} := by
          ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          constructor
          · rintro (hzA | ⟨⟨hzB, _⟩, hzx⟩)
            · exact ⟨hA'B' hzA, fun h => hx.2 (h ▸ hzA)⟩
            · exact ⟨hzB, hzx⟩
          · rintro ⟨hzB, hzx⟩
            by_cases hzA : z ∈ A'
            · exact Or.inl hzA
            · exact Or.inr ⟨⟨hzB, hzA⟩, hzx⟩
        rw [h1] at hmem
        exact hB'max.2.1 x hx.1 (by rw [Set.empty_union]; exact hmem)
      · apply Set.Subset.antisymm hsub
        intro x hxJ
        by_contra hxnot
        have hspanB' : flatHull B' = Set.univ := by
          apply Set.eq_univ_of_univ_subset
          have := subset_flatHull_union_of_isMaximalRelIndependent
            (hasKExchange_of_hasExchange hExY _) hB'max
          simpa only [Set.empty_union] using this
        have hsub' : B' ⊆ bdY ∪ (J \ {x}) := by
          intro z hzB
          by_cases hzA : z ∈ A'
          · exact Or.inl (hA'max.1 hzA)
          · exact Or.inr ⟨hsub ⟨hzB, hzA⟩, fun h => hxnot (h ▸ ⟨hzB, hzA⟩)⟩
        exact hJ x hxJ (flatHull_mono hsub' (hspanB'.symm ▸ Set.mem_univ x))
    have hcardA : #A = #A' := by
      rw [mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExX _) hAmax,
          mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hExY _) hA'max,
          hrk_bd]
    have hcardBA : #(B \ A : Set (SpreadCompletion X)) =
        #(B' \ A' : Set (SpreadCompletion Y)) := by
      rw [mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hExX _) hrel_max_X,
          mk_eq_relRank_of_isMaximalRelIndependent (hasKExchange_of_hasExchange hExY _) hrel_max_Y,
          hrel_bd]
    rcases Cardinal.eq.mp hcardA with ⟨gA⟩
    rcases Cardinal.eq.mp hcardBA with ⟨gBA⟩
    classical
    let fFun : B → B' := fun x =>
      if hxA : x.1 ∈ A then ⟨(gA ⟨x.1, hxA⟩).1, hA'B' (gA ⟨x.1, hxA⟩).2⟩
      else ⟨(gBA ⟨x.1, x.2, hxA⟩).1, (gBA ⟨x.1, x.2, hxA⟩).2.1⟩
    let fInv : B' → B := fun y =>
      if hyA' : y.1 ∈ A' then ⟨(gA.symm ⟨y.1, hyA'⟩).1, hAB (gA.symm ⟨y.1, hyA'⟩).2⟩
      else ⟨(gBA.symm ⟨y.1, y.2, hyA'⟩).1, (gBA.symm ⟨y.1, y.2, hyA'⟩).2.1⟩
    let fB : B ≃ B' :=
      { toFun := fFun
        invFun := fInv
        left_inv := fun ⟨x, hxB⟩ => by
          dsimp only [fFun, fInv]
          by_cases hxA : x ∈ A
          · simp [hxA, (gA ⟨x, hxA⟩).2]
          · simp [hxA, (gBA ⟨x, hxB, hxA⟩).2.2]
        right_inv := fun ⟨y, hyB'⟩ => by
          dsimp only [fFun, fInv]
          by_cases hyA' : y ∈ A'
          · simp [hyA', (gA.symm ⟨y, hyA'⟩).2]
          · simp [hyA', (gBA.symm ⟨y, hyB', hyA'⟩).2.2] }
    have hΦB_max : IsMaximalRelIndependent ∅ (Set.univ : Set (SpreadCompletion Y)) (Φ '' B) := by
      refine ⟨Set.subset_univ _, ?_, fun J hsub _ hJ => ?_⟩
      · rintro _ ⟨x, hxB, rfl⟩ hmem
        rw [Set.empty_union] at hmem
        have h1 : Φ '' B \ {Φ x} = Φ '' (B \ {x}) := by
          ext y; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨z, hz, rfl⟩, hne⟩
            exact ⟨z, ⟨hz, fun h => hne (congrArg Φ h)⟩, rfl⟩
          · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
            exact ⟨⟨z, hz, rfl⟩, fun h => hne (Φ.injective h)⟩
        rw [h1, ← image_flatHull Φ] at hmem
        rcases hmem with ⟨z, hz, hzx⟩
        exact hBmax.2.1 x hxB (by rw [Set.empty_union]; exact (Φ.injective hzx) ▸ hz)
      · have hBsub : B ⊆ Φ.symm '' J := fun x hx => ⟨Φ x, hsub ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩
        have hJ' : IsRelIndependent (∅ : Set (SpreadCompletion X)) (Φ.symm '' J) := by
          rintro _ ⟨y, hyJ, rfl⟩ hmem
          rw [Set.empty_union] at hmem
          have h1 : Φ.symm '' J \ {Φ.symm y} = Φ.symm '' (J \ {y}) := by
            ext x; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
            constructor
            · rintro ⟨⟨z, hz, rfl⟩, hne⟩
              exact ⟨z, ⟨hz, fun h => hne (congrArg Φ.symm h)⟩, rfl⟩
            · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
              exact ⟨⟨z, hz, rfl⟩, fun h => hne (Φ.symm.injective h)⟩
          rw [h1, ← image_flatHull Φ.symm] at hmem
          rcases hmem with ⟨z, hz, hzy⟩
          exact hJ y hyJ (by rw [Set.empty_union]; exact (Φ.symm.injective hzy) ▸ hz)
        have heq := hBmax.2.2 (Φ.symm '' J) hBsub (Set.subset_univ _) hJ'
        rw [heq]
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          rw [Φ.apply_symm_apply]
          exact hz
        · intro hy
          exact ⟨Φ.symm y, ⟨y, hy, rfl⟩, Φ.apply_symm_apply y⟩
    let eΦB : B ≃ (Φ '' B : Set (SpreadCompletion Y)) :=
      Equiv.ofBijective (fun x => ⟨Φ x.1, x.1, x.2, rfl⟩)
        ⟨fun _ _ h => Subtype.ext (Φ.injective (congrArg Subtype.val h)),
         fun ⟨_, x, hx, rfl⟩ => ⟨⟨x, hx⟩, rfl⟩⟩
    obtain ⟨FBar, hFBar⟩ := exists_aut_of_maximalIndependent_equiv
      hPCY.1.1 hPCY.2.1 hrkY_sc hDesY_sc hΦB_max hB'max (eΦB.symm.trans fB)
    let Ψ : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y) :=
      { toEquiv := Φ.toEquiv.trans FBar.toEquiv
        map_L_iff := fun {a b c} => by
          change L (FBar (Φ a)) (FBar (Φ b)) (FBar (Φ c)) ↔ L a b c
          rw [FBar.map_L_iff, Φ.map_L_iff] }
    have hΨA : Ψ '' A = A' := by
      ext y
      constructor
      · rintro ⟨x, hxA, rfl⟩
        have h1 := hFBar (eΦB ⟨x, hAB hxA⟩)
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h1
        change Ψ x = (fB ⟨x, hAB hxA⟩).1 at h1
        rw [h1]
        simp only [fB, fFun, Equiv.coe_fn_mk, hxA, ↓reduceDIte]
        exact (gA ⟨x, hxA⟩).2
      · intro hyA'
        set x := gA.symm ⟨y, hyA'⟩
        refine ⟨x.1, x.2, ?_⟩
        have h1 := hFBar (eΦB ⟨x.1, hAB x.2⟩)
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h1
        change Ψ x.1 = (fB ⟨x.1, hAB x.2⟩).1 at h1
        rw [h1]
        simp only [fB, fFun, Equiv.coe_fn_mk, x.2, ↓reduceDIte]
        exact congrArg Subtype.val (gA.apply_symm_apply ⟨y, hyA'⟩)
    have hΨ_bd : Ψ '' bdX = bdY := by
      rw [← hA_span, image_flatHull Ψ, hΨA, hA'_span]
    have hΨ_inl : ∀ x : X, ∃ y : Y, Ψ (Sum.inl x) = Sum.inl y := by
      intro x
      rcases h : Ψ (Sum.inl x) with y | d'
      · exact ⟨y, rfl⟩
      · exfalso
        have hmem : Ψ (Sum.inl x) ∈ Ψ '' bdX := by rw [hΨ_bd, h]; exact ⟨d', rfl⟩
        rcases hmem with ⟨_, ⟨d, rfl⟩, hEq⟩
        exact Sum.inr_ne_inl (Ψ.injective hEq)
    have hΨ_inv : ∀ y : Y, ∃ x : X, Ψ.symm (Sum.inl y) = Sum.inl x := by
      intro y
      rcases h : Ψ.symm (Sum.inl y) with x | d
      · exact ⟨x, rfl⟩
      · exfalso
        have hmem : Ψ (Sum.inr d) ∈ bdY := hΨ_bd ▸ ⟨Sum.inr d, ⟨d, rfl⟩, rfl⟩
        rw [← h, Ψ.apply_symm_apply] at hmem
        rcases hmem with ⟨d', hd'⟩
        exact Sum.inr_ne_inl hd'
    exact ⟨{
      toEquiv :=
        { toFun := fun x => Classical.choose (hΨ_inl x)
          invFun := fun y => Classical.choose (hΨ_inv y)
          left_inv := fun x => Sum.inl.inj (by
            rw [← Classical.choose_spec (hΨ_inv _), ← Classical.choose_spec (hΨ_inl x),
              Ψ.symm_apply_apply])
          right_inv := fun y => Sum.inl.inj (by
            rw [← Classical.choose_spec (hΨ_inl _), ← Classical.choose_spec (hΨ_inv y),
              Ψ.apply_symm_apply]) }
      map_L_iff := fun {a b c} => by
        change L (Sum.inl (Classical.choose (hΨ_inl a)) : SpreadCompletion Y)
          (Sum.inl (Classical.choose (hΨ_inl b)) : SpreadCompletion Y)
          (Sum.inl (Classical.choose (hΨ_inl c)) : SpreadCompletion Y) ↔
          L (Sum.inl a : SpreadCompletion X) (Sum.inl b : SpreadCompletion X)
            (Sum.inl c : SpreadCompletion X)
        rw [← Classical.choose_spec (hΨ_inl a), ← Classical.choose_spec (hΨ_inl b),
          ← Classical.choose_spec (hΨ_inl c)]
        exact Ψ.map_L_iff }⟩

end ProaffineClassification

end Liner
