import LeanGeom.Liner.ProjectiveAutomorphisms.Repers
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The Automorphism Groups of Pappian Projective Spaces (§25.6)

Formalization of Chapter 25, Section 25.6:
- `autReperSubgroup` (`Aut_r(X)`)
- `autReperSubgroup_inf_projSubgroup` (Thm 25.6.1)
- `aut_eq_projSubgroup_mul_autReperSubgroup` (Thm 25.6.1)
- `autReperSubgroupEquivProscalarAut` (Thm 25.6.1)
- `projAutConjAction` and `projAutEquivSemidirectProduct` (Cor 25.6.2)
-/

namespace Liner

section AutGroup

variable {X : Type u} [Liner X]

/-- The subgroup `Aut_r(X)` of automorphisms fixing `r.dom ∪ r.rng` pointwise (Thm 25.6.1). -/
def autReperSubgroup (r : ProjectiveReper X) : Subgroup (LinerEquiv X X) where
  carrier := {A | ∀ x ∈ r.dom ∪ r.rng, A x = x}
  one_mem' _ _ := rfl
  mul_mem' {A B} hA hB x hx := by
    change A (B x) = x
    rw [hB x hx, hA x hx]
  inv_mem' {A} hA x hx := by
    change A.symm x = x
    rw [← hA x hx, A.symm_apply_apply, hA x hx]

/-- Theorem 25.6.1 (part 1): `Aut_r(X) ∩ Proj(X) = {1}`. -/
theorem autReperSubgroup_inf_projSubgroup (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (r : ProjectiveReper X) :
    autReperSubgroup r ⊓ projSubgroup hPS = ⊥ := by
  rw [eq_bot_iff]
  intro A ⟨hAr, hAp⟩
  exact (eq_one_iff_fix_reper_of_isProjectivity hPS hPap r hAp).mpr hAr

/-- Image of a projective reper under an automorphism `A : LinerEquiv X X`, with explicit
`dom = A '' r.dom`. -/
private def pushReper (r : ProjectiveReper X) (A : LinerEquiv X X) : ProjectiveReper X where
  dom := A '' r.dom
  hdom := by
    refine ⟨Set.subset_univ _, ?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩ hmem
      have heq : (A '' r.dom) \ {A x} = A '' (r.dom \ {x}) := by
        ext z
        simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hne⟩
          exact ⟨w, ⟨hw, fun h => hne (congrArg A h)⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, fun h => hne (A.injective h)⟩
      rw [Set.empty_union, heq, ← image_flatHull A] at hmem
      obtain ⟨w, hw, hAw⟩ := hmem
      have hwx : w = x := A.injective hAw
      subst hwx
      exact r.hdom.2.1 w hx (by rwa [Set.empty_union])
    · intro J hsub _ hJ
      have hpre_sub : r.dom ⊆ A.symm '' J := fun x hx =>
        ⟨A x, hsub ⟨x, hx, rfl⟩, A.symm_apply_apply x⟩
      have hpre_ind : IsRelIndependent ∅ (A.symm '' J) := by
        rintro x ⟨y, hy, rfl⟩ hmem
        have heq : (A.symm '' J) \ {A.symm y} = A.symm '' (J \ {y}) := by
          ext z
          simp only [Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩, hne⟩
            exact ⟨w, ⟨hw, fun h => hne (congrArg A.symm h)⟩, rfl⟩
          · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
            exact ⟨⟨w, hw, rfl⟩, fun h => hne (A.symm.injective h)⟩
        rw [Set.empty_union, heq, ← image_flatHull A.symm] at hmem
        obtain ⟨w, hw, hAw⟩ := hmem
        have hwy : w = y := A.symm.injective hAw
        subst hwy
        exact hJ w hy (by rwa [Set.empty_union])
      have heq := r.hdom.2.2 (A.symm '' J) hpre_sub (Set.subset_univ _) hpre_ind
      ext y
      constructor
      · exact fun hy => hsub hy
      · intro hy
        have : A.symm y ∈ r.dom := heq ▸ ⟨y, hy, rfl⟩
        exact ⟨A.symm y, this, A.apply_symm_apply y⟩
  origin := A r.origin
  horigin := ⟨r.origin, r.horigin, rfl⟩
  toFun y := A (r.toFun ⟨A.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    rwa [← hxy, A.symm_apply_apply]⟩)
  map_origin := by
    have h : (⟨A.symm (A r.origin), by
      rw [A.symm_apply_apply]; exact r.horigin⟩ : r.dom) = ⟨r.origin, r.horigin⟩ :=
      Subtype.ext (A.symm_apply_apply r.origin)
    rw [h, r.map_origin]
  map_mem y hy := by
    set x : r.dom := ⟨A.symm y.1, by
      obtain ⟨x', hx', hx'y⟩ := y.2
      rwa [← hx'y, A.symm_apply_apply]⟩
    have hxo : x.1 ≠ r.origin := fun h => hy (by
      have := congrArg A h
      rwa [A.apply_symm_apply] at this)
    have hrm := r.map_mem x hxo
    refine ⟨?_, fun h => hrm.2.1 (A.injective h), fun h => hrm.2.2 (A.injective (h.trans ?_))⟩
    · have h1 : A (r.toFun x) ∈ line (A r.origin) (A x.1) := A.mem_line_iff.mpr hrm.1
      rwa [A.apply_symm_apply] at h1
    · exact (A.apply_symm_apply y.1).symm

/-- Theorem 25.6.1 (part 2): `Aut(X) = Proj(X) · Aut_r(X)`. -/
theorem aut_eq_projSubgroup_mul_autReperSubgroup (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (r : ProjectiveReper X) (A : LinerEquiv X X) :
    ∃ B ∈ projSubgroup hPS, ∃ C ∈ autReperSubgroup r, A = B * C := by
  let r' := pushReper r A
  have hr'_rng : r'.rng = A '' r.rng := by
    ext y
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨r.toFun ⟨A.symm z, by obtain ⟨x, hx, rfl⟩ := hz; rwa [A.symm_apply_apply]⟩,
        ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨⟨A x.1, ⟨x.1, x.2, rfl⟩⟩, ?_⟩
      change A (r.toFun ⟨A.symm (A x.1), _⟩) = A (r.toFun x)
      congr 2
      exact Subtype.ext (A.symm_apply_apply x.1)
  have hmem_fwd : ∀ x : (r.dom ∪ r.rng : Set X), A x.1 ∈ r'.dom ∪ r'.rng := fun x => by
    rcases x.2 with hx | hx
    · exact Or.inl ⟨x.1, hx, rfl⟩
    · exact Or.inr (hr'_rng ▸ ⟨x.1, hx, rfl⟩)
  have hmem_bwd : ∀ y : (r'.dom ∪ r'.rng : Set X), A.symm y.1 ∈ r.dom ∪ r.rng := fun y => by
    rcases y.2 with ⟨x, hx, hxy⟩ | hy
    · rw [← hxy, A.symm_apply_apply]; exact Or.inl hx
    · obtain ⟨x, hx, hxy⟩ := hr'_rng.subset hy
      rw [← hxy, A.symm_apply_apply]; exact Or.inr hx
  let ψ : (r.dom ∪ r.rng : Set X) ≃ (r'.dom ∪ r'.rng : Set X) :=
    { toFun := fun x => ⟨A x.1, hmem_fwd x⟩
      invFun := fun y => ⟨A.symm y.1, hmem_bwd y⟩
      left_inv := fun x => Subtype.ext (A.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (A.apply_symm_apply y.1) }
  have hψ_dom : ∀ x : r.dom, (ψ ⟨x.1, Or.inl x.2⟩).1 ∈ r'.dom := fun x => ⟨x.1, x.2, rfl⟩
  have hψ_comm : ∀ x : r.dom,
      (ψ ⟨r.toFun x, Or.inr ⟨x, rfl⟩⟩).1 = r'.toFun ⟨(ψ ⟨x.1, Or.inl x.2⟩).1, hψ_dom x⟩ := by
    intro x
    change A (r.toFun x) = A (r.toFun ⟨A.symm (A x.1), _⟩)
    congr 2
    exact (Subtype.ext (A.symm_apply_apply x.1)).symm
  obtain ⟨B, ⟨hB_proj, hB_ext⟩, _⟩ :=
    existsUnique_projectivity_of_reper_equiv hPS hPap r r' ψ hψ_dom hψ_comm
  refine ⟨B, hB_proj, B⁻¹ * A, ?_, (mul_inv_cancel_left B A).symm⟩
  intro x hx
  change B.symm (A x) = x
  have hBx : B x = A x := hB_ext ⟨x, hx⟩
  rw [← hBx, B.symm_apply_apply]

/-- Theorem 25.6.1 (part 3): The restriction of `proscalarAutHom` to `Aut_r(X)` is a group
isomorphism `Aut_r(X) ≃* ProcorpsAut (Proscalar X)`. -/
noncomputable def autReperSubgroupEquivProscalarAut (hPS : IsProjectiveSpace X)
    (hPap : IsPappian X) (r : ProjectiveReper X) :
    letI := proscalarProfield hPS
    autReperSubgroup r ≃* ProcorpsAut (Proscalar X) :=
  letI := proscalarProfield hPS
  MulEquiv.ofBijective ((proscalarAutHom hPS).comp (autReperSubgroup r).subtype)
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro A hA
      rw [MonoidHom.mem_ker] at hA
      have hker : A.1 ∈ (proscalarAutHom hPS).ker := hA
      rw [proscalarAutHom_ker hPS] at hker
      have hproj : IsProjectivity A.1 :=
        ((isProjectivity_tfae_of_isPappian hPS hPap A.1).out 3 1).mp hker
      exact Subtype.ext ((eq_one_iff_fix_reper_of_isProjectivity hPS hPap r hproj).mpr A.2),
     by
      intro J
      obtain ⟨Φ, ⟨hΦ_ext, hΦ_pro⟩, _⟩ :=
        existsUnique_linerEquiv_of_reper_equiv_pappian hPS hPS hPap hPap r r J
          (Equiv.refl _) (fun x => x.2) (fun _ => rfl)
      exact ⟨⟨Φ, fun x hx => hΦ_ext ⟨x, hx⟩⟩, hΦ_pro⟩⟩

/-- Conjugation action of `ProcorpsAut (Proscalar X)` on `projSubgroup hPS` via
`autReperSubgroupEquivProscalarAut` (Cor 25.6.2). -/
noncomputable def projAutConjAction (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (r : ProjectiveReper X) :
    letI := proscalarProfield hPS
    ProcorpsAut (Proscalar X) →* MulAut (projSubgroup hPS) :=
  letI := proscalarProfield hPS
  let e := autReperSubgroupEquivProscalarAut hPS hPap r
  { toFun := fun σ =>
      { toFun := fun a =>
          ⟨(e.symm σ).1 * a.1 * (e.symm σ).1⁻¹,
            (projSubgroup_normal hPS).conj_mem a.1 a.2 (e.symm σ).1⟩
        invFun := fun a =>
          ⟨(e.symm σ).1⁻¹ * a.1 * (e.symm σ).1, by
            have h := (projSubgroup_normal hPS).conj_mem a.1 a.2 (e.symm σ).1⁻¹
            simpa only [inv_inv] using h⟩
        left_inv := fun a => Subtype.ext (by group)
        right_inv := fun a => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    map_one' := MulEquiv.ext fun a => Subtype.ext (by
      change ((e.symm 1).1 * a.1 * (e.symm 1).1⁻¹ : LinerEquiv X X) = a.1
      rw [map_one]
      change (1 : LinerEquiv X X) * a.1 * 1⁻¹ = a.1
      group)
    map_mul' := fun σ τ => MulEquiv.ext fun a => Subtype.ext (by
      change ((e.symm (σ * τ)).1 * a.1 * (e.symm (σ * τ)).1⁻¹ : LinerEquiv X X) =
        (e.symm σ).1 * ((e.symm τ).1 * a.1 * (e.symm τ).1⁻¹) * (e.symm σ).1⁻¹
      rw [map_mul]
      change ((e.symm σ).1 * (e.symm τ).1) * a.1 * ((e.symm σ).1 * (e.symm τ).1)⁻¹ = _
      group) }

/-- Corollary 25.6.2: The automorphism group `LinerEquiv X X` of a Pappian projective space `X`
is isomorphic to the semidirect product `Proj(X) ⋊ Aut(Proscalar X)`. -/
noncomputable def projAutEquivSemidirectProduct (hPS : IsProjectiveSpace X) (hPap : IsPappian X)
    (r : ProjectiveReper X) :
    letI := proscalarProfield hPS
    SemidirectProduct (projSubgroup hPS) (ProcorpsAut (Proscalar X))
      (projAutConjAction hPS hPap r) ≃* LinerEquiv X X :=
  letI := proscalarProfield hPS
  let e := autReperSubgroupEquivProscalarAut hPS hPap r
  let f : SemidirectProduct (projSubgroup hPS) (ProcorpsAut (Proscalar X))
      (projAutConjAction hPS hPap r) →* LinerEquiv X X :=
    { toFun := fun p => p.left.1 * (e.symm p.right).1
      map_one' := by
        change (1 : LinerEquiv X X) * (e.symm 1).1 = 1
        rw [map_one]
        exact mul_one 1
      map_mul' := fun p q => by
        change (p.left.1 * ((e.symm p.right).1 * q.left.1 * (e.symm p.right).1⁻¹)) *
          (e.symm (p.right * q.right)).1 =
          (p.left.1 * (e.symm p.right).1) * (q.left.1 * (e.symm q.right).1)
        rw [map_mul]
        change (p.left.1 * ((e.symm p.right).1 * q.left.1 * (e.symm p.right).1⁻¹)) *
          ((e.symm p.right).1 * (e.symm q.right).1) = _
        group }
  MulEquiv.ofBijective f
    ⟨by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro p hp
      rw [MonoidHom.mem_ker] at hp
      have heq : p.left.1 * (e.symm p.right).1 = 1 := hp
      have hmem_inf : p.left.1 ∈ autReperSubgroup r ⊓ projSubgroup hPS := by
        refine ⟨?_, p.left.2⟩
        have hinv : p.left.1 = (e.symm p.right).1⁻¹ := eq_inv_of_mul_eq_one_left heq
        rw [hinv]
        exact (autReperSubgroup r).inv_mem (e.symm p.right).2
      rw [autReperSubgroup_inf_projSubgroup hPS hPap r, Subgroup.mem_bot] at hmem_inf
      have hleft : p.left = 1 := Subtype.ext hmem_inf
      have hright_val : (e.symm p.right).1 = 1 := by
        rw [hmem_inf, one_mul] at heq
        exact heq
      have hright : p.right = 1 := by
        have : e.symm p.right = 1 := Subtype.ext hright_val
        have := congrArg e this
        rwa [e.apply_symm_apply, map_one] at this
      exact SemidirectProduct.ext hleft hright,
     by
      intro A
      obtain ⟨B, hB, C, hC, rfl⟩ := aut_eq_projSubgroup_mul_autReperSubgroup hPS hPap r A
      refine ⟨⟨⟨B, hB⟩, e ⟨C, hC⟩⟩, ?_⟩
      change B * (e.symm (e ⟨C, hC⟩)).1 = B * C
      rw [e.symm_apply_apply]⟩

end AutGroup

end Liner
