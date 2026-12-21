import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import LeanGeom.Papers.GSpace.Minimality

/-!
# Automorphism Group Criterion for Finite G-Spaces (§5)

Formalization of the well-definedness criterion for extending a map on orbit
representatives `f : ι → X` paired with `α : G ≃* G` to a semilinear automorphism
`φ : GSpaceAut G X`:

  `g(c • h_i) = α(c) • f(h_i)` is well-defined and bijective iff
  `f` permutes the orbits of `X` and `α(G_{h_i}) = G_{f(h_i)}` for all `i`.

## Main theorems
- `GSpace.GSpaceAut.map_stabilizer`: necessity — any `φ : GSpaceAut G X` satisfies
  `(MulAction.stabilizer G x).map φ.autG.toMonoidHom = MulAction.stabilizer G (φ.toEquiv x)`.
- `GSpace.smul_eq_iff_of_map_stabilizer`: single-orbit well-definedness and injectivity.
- `GSpace.exists_gSpaceAut_of_orbit_reps`: sufficiency and uniqueness — given orbit
  representatives `h : ι → X`, an orbit permutation `π : ι ≃ ι`, target points `f : ι → X`
  with `f i` in the orbit of `h (π i)`, and `α : G ≃* G` satisfying
  `α(G_{h_i}) = G_{f(h_i)}`, there is a unique `φ : GSpaceAut G X` with `φ.autG = α`
  and `φ.toEquiv (h i) = f i` for all `i`.
-/

namespace GSpace

section AutCriterion

variable {G X : Type*} [Group G] [MulAction G X]

/-- Necessity: any semilinear automorphism `φ : GSpaceAut G X` maps the stabilizer of `x`
onto the stabilizer of `φ.toEquiv x` via `φ.autG`. -/
theorem GSpaceAut.map_stabilizer (φ : GSpaceAut G X) (x : X) :
    (MulAction.stabilizer G x).map φ.autG.toMonoidHom =
      MulAction.stabilizer G (φ.toEquiv x) := by
  ext g
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← φ.map_smul, ha]
  · intro hg
    refine ⟨φ.autG.symm g, ?_, φ.autG.apply_symm_apply g⟩
    apply φ.toEquiv.injective
    rw [φ.map_smul, φ.autG.apply_symm_apply, hg]

/-- Single-orbit well-definedness and injectivity: if `α(G_x) = G_y`, then
`g₁ • x = g₂ • x ↔ α g₁ • y = α g₂ • y`. -/
theorem smul_eq_iff_of_map_stabilizer {x y : X} {α : G ≃* G}
    (hstab : (MulAction.stabilizer G x).map α.toMonoidHom = MulAction.stabilizer G y)
    (g₁ g₂ : G) :
    g₁ • x = g₂ • x ↔ α g₁ • y = α g₂ • y := by
  have h1 : g₁ • x = g₂ • x ↔ g₂⁻¹ * g₁ ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
  have h2 : α g₁ • y = α g₂ • y ↔ (α g₂)⁻¹ * α g₁ ∈ MulAction.stabilizer G y := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
  rw [h1, h2, ← hstab]
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · intro h
    exact ⟨g₂⁻¹ * g₁, h, by rw [map_mul, map_inv]⟩
  · rintro ⟨a, ha, heq⟩
    have hEq : α a = α (g₂⁻¹ * g₁) := by rw [heq, map_mul, map_inv]
    rwa [α.injective hEq] at ha

/-- Sufficiency and uniqueness for Section 5's `Aut(X)` construction:
given orbit representatives `h : ι → X` partitioning `X` into orbits, an orbit
permutation `π : ι ≃ ι`, target points `f : ι → X` with `f i` in the orbit of `h (π i)`,
and `α : G ≃* G` satisfying `α(G_{h_i}) = G_{f(h_i)}` for all `i`, there exists a
unique semilinear automorphism `φ : GSpaceAut G X` with `φ.autG = α` and
`φ.toEquiv (h i) = f i` for all `i`. -/
theorem exists_gSpaceAut_of_orbit_reps {ι : Type*} (h : ι → X)
    (hcover : ∀ x : X, ∃ i : ι, ∃ g : G, g • h i = x)
    (hdisj : ∀ i j : ι, ∀ g : G, g • h i = h j → i = j)
    (α : G ≃* G) (π : ι ≃ ι) (f : ι → X)
    (hf_orb : ∀ i : ι, ∃ g : G, g • h (π i) = f i)
    (hstab : ∀ i : ι,
      (MulAction.stabilizer G (h i)).map α.toMonoidHom = MulAction.stabilizer G (f i)) :
    ∃ φ : GSpaceAut G X, φ.autG = α ∧ (∀ i : ι, φ.toEquiv (h i) = f i) ∧
      ∀ ψ : GSpaceAut G X, ψ.autG = α → (∀ i : ι, ψ.toEquiv (h i) = f i) →
        ψ.toEquiv = φ.toEquiv := by
  classical
  let toFun : X → X := fun x =>
    let i := (hcover x).choose
    let g := (hcover x).choose_spec.choose
    α g • f i
  have htoFun_rep : ∀ (i : ι) (g : G), toFun (g • h i) = α g • f i := by
    intro i g
    dsimp only [toFun]
    set i' := (hcover (g • h i)).choose
    set g' := (hcover (g • h i)).choose_spec.choose
    have hspec : g' • h i' = g • h i := (hcover (g • h i)).choose_spec.choose_spec
    have hi : i' = i := by
      apply hdisj i' i (g⁻¹ * g')
      rw [mul_smul, hspec, inv_smul_smul]
    change α g' • f i' = α g • f i
    rw [hi] at hspec ⊢
    exact (smul_eq_iff_of_map_stabilizer (hstab i) g' g).mp hspec
  have hmap_smul : ∀ (g : G) (x : X), toFun (g • x) = α g • toFun x := by
    intro g x
    rcases hcover x with ⟨i, g₀, rfl⟩
    rw [← mul_smul, htoFun_rep, htoFun_rep, map_mul, mul_smul]
  have hinj : Function.Injective toFun := by
    intro x₁ x₂ heq
    rcases hcover x₁ with ⟨i₁, g₁, rfl⟩
    rcases hcover x₂ with ⟨i₂, g₂, rfl⟩
    rw [htoFun_rep, htoFun_rep] at heq
    rcases hf_orb i₁ with ⟨c₁, hc₁⟩
    rcases hf_orb i₂ with ⟨c₂, hc₂⟩
    have hi : i₁ = i₂ := by
      apply π.injective
      apply hdisj (π i₁) (π i₂) ((α g₂ * c₂)⁻¹ * (α g₁ * c₁))
      rw [mul_smul, mul_smul, hc₁, heq, ← hc₂, ← mul_smul (α g₂), inv_smul_smul]
    subst hi
    exact (smul_eq_iff_of_map_stabilizer (hstab i₁) g₁ g₂).mpr heq
  have hsurj : Function.Surjective toFun := by
    intro y
    rcases hcover y with ⟨j, g, rfl⟩
    let i := π.symm j
    rcases hf_orb i with ⟨c, hc⟩
    have hπ : π i = j := π.apply_symm_apply j
    rw [hπ] at hc
    refine ⟨α.symm (g * c⁻¹) • h i, ?_⟩
    rw [htoFun_rep, α.apply_symm_apply, ← hc, ← mul_smul, inv_mul_cancel_right]
  let φ : GSpaceAut G X :=
    ⟨Equiv.ofBijective toFun ⟨hinj, hsurj⟩, α, hmap_smul⟩
  refine ⟨φ, rfl, ?_, ?_⟩
  · intro i
    change toFun (h i) = f i
    have := htoFun_rep i 1
    simpa only [one_smul, map_one] using this
  · intro ψ hα hf
    ext x
    rcases hcover x with ⟨i, g, rfl⟩
    change ψ.toEquiv (g • h i) = toFun (g • h i)
    rw [ψ.map_smul, hα, hf i, htoFun_rep]

end AutCriterion

end GSpace
