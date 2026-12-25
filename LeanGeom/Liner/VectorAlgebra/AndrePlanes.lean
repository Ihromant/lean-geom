import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import LeanGeom.Liner.VectorAlgebra.Andre

/-!
# André Planes (Chapter 17, §17.5)

Formalization of §17.5 of *Liner Geometry*:
- `andreSubmodule`, `andreSpread`, and `andreSpread_isDirect` / `andrePlane_isThalesian_playfair`
  (**Proposition 17.5.1**): for a division ring `R` of cardinality `≥ 3` that is finite-dimensional
  over a subfield `F`, a normal subgroup `H ◁ Rˣ`, and a family `σ : Rˣ → (R ≃ₗ[F] R)` constant on
  `H`-cosets with `σ a x ∈ H · x`, the spread `{S̃_a : a ∈ Rˣ} ∪ {{0} × R, R × {0}}` is a direct
  spread of `F`-submodules of `R × R`, defining a Thalesian Playfair plane (an *André plane*).
-/

namespace Liner

open scoped Cardinal

universe u

section AndrePlanes

variable {F : Type u} {R : Type u} [Field F] [DivisionRing R] [Module F R] [IsScalarTower F R R]

/-- The twisted `F`-submodule `S̃_a = {(x, σ_a(x) * a) | x ∈ R}` of `R × R` (§17.5). -/
def andreSubmodule (σ : Rˣ → (R ≃ₗ[F] R)) (a : Rˣ) : Submodule F (R × R) where
  carrier := {p : R × R | p.2 = σ a p.1 * (a : R)}
  add_mem' {p q} hp hq := by
    change p.2 + q.2 = σ a (p.1 + q.1) * (a : R)
    rw [map_add, add_mul, hp, hq]
  zero_mem' := by
    change (0 : R) = σ a 0 * (a : R)
    rw [map_zero, zero_mul]
  smul_mem' c p hp := by
    change c • p.2 = σ a (c • p.1) * (a : R)
    rw [map_smul, smul_mul_assoc, hp]

/-- The vertical `F`-submodule `{0} × R` of `R × R`. -/
def andreVertSubmodule (F R : Type u) [Field F] [DivisionRing R] [Module F R] :
    Submodule F (R × R) where
  carrier := {p : R × R | p.1 = 0}
  add_mem' {p q} hp hq := by change p.1 + q.1 = 0; rw [hp, hq, add_zero]
  zero_mem' := rfl
  smul_mem' c p hp := by change c • p.1 = 0; rw [hp, smul_zero]

/-- The horizontal `F`-submodule `R × {0}` of `R × R`. -/
def andreHorizSubmodule (F R : Type u) [Field F] [DivisionRing R] [Module F R] :
    Submodule F (R × R) where
  carrier := {p : R × R | p.2 = 0}
  add_mem' {p q} hp hq := by change p.2 + q.2 = 0; rw [hp, hq, add_zero]
  zero_mem' := rfl
  smul_mem' c p hp := by change c • p.2 = 0; rw [hp, smul_zero]

/-- The André family `S̃ = {S̃_a : a ∈ Rˣ} ∪ {{0} × R, R × {0}}` of `F`-submodules of `R × R`. -/
def andreSpread (σ : Rˣ → (R ≃ₗ[F] R)) : Set (Submodule F (R × R)) :=
  Set.range (andreSubmodule σ) ∪ {andreVertSubmodule F R, andreHorizSubmodule F R}

/-- `F`-linear equivalence `R ≃ₗ[F] andreSubmodule σ a`. -/
def andreSubmoduleEquiv (σ : Rˣ → (R ≃ₗ[F] R)) (a : Rˣ) :
    R ≃ₗ[F] andreSubmodule σ a where
  toFun x := ⟨(x, σ a x * (a : R)), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨x, y⟩, hy⟩ => Subtype.ext (Prod.ext rfl hy.symm)
  map_add' x y := Subtype.ext (Prod.ext rfl (by
    change σ a (x + y) * (a : R) = σ a x * (a : R) + σ a y * (a : R)
    rw [map_add, add_mul]))
  map_smul' c x := Subtype.ext (Prod.ext rfl (by
    change σ a (c • x) * (a : R) = c • (σ a x * (a : R))
    rw [map_smul, smul_mul_assoc]))

/-- `F`-linear equivalence `R ≃ₗ[F] andreVertSubmodule F R`. -/
def andreVertEquiv (F R : Type u) [Field F] [DivisionRing R] [Module F R] :
    R ≃ₗ[F] andreVertSubmodule F R where
  toFun y := ⟨(0, y), rfl⟩
  invFun p := p.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, hx⟩ => Subtype.ext (Prod.ext hx.symm rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero (0 : R)).symm rfl)
  map_smul' c _ := Subtype.ext (Prod.ext (smul_zero c).symm rfl)

/-- `F`-linear equivalence `R ≃ₗ[F] andreHorizSubmodule F R`. -/
def andreHorizEquiv (F R : Type u) [Field F] [DivisionRing R] [Module F R] :
    R ≃ₗ[F] andreHorizSubmodule F R where
  toFun x := ⟨(x, 0), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, hy⟩ => Subtype.ext (Prod.ext rfl hy.symm)
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero (0 : R)).symm)
  map_smul' c _ := Subtype.ext (Prod.ext rfl (smul_zero c).symm)

/-- **Proposition 17.5.1 (Direct Spread)**: If `R` is finite-dimensional over `F`, `H ◁ Rˣ` is a
normal subgroup, and `σ : Rˣ → (R ≃ₗ[F] R)` satisfies `σ a x ∈ H · x` and `σ (h * a) = σ a` for
all `h ∈ H`, then `andreSpread σ` is a direct spread of `F`-submodules of `R × R`. -/
theorem andreSpread_isDirect [Module.Finite F R]
    (H : Subgroup Rˣ) [H.Normal] (σ : Rˣ → (R ≃ₗ[F] R))
    (hσ_mem : ∀ (a x : Rˣ), ∃ h ∈ H, σ a (x : R) = (h : R) * (x : R))
    (hσ_const : ∀ (a : Rˣ), ∀ h ∈ H, σ (h * a) = σ a) :
    IsDirectSubmoduleSpread (andreSpread σ) := by
  have hmem_equiv : ∀ S ∈ andreSpread σ, Nonempty (R ≃ₗ[F] S) := by
    rintro S (⟨a, rfl⟩ | rfl | rfl)
    · exact ⟨andreSubmoduleEquiv σ a⟩
    · exact ⟨andreVertEquiv F R⟩
    · exact ⟨andreHorizEquiv F R⟩
  have hdisj : ∀ A ∈ andreSpread σ, ∀ B ∈ andreSpread σ, A ≠ B → A ⊓ B = ⊥ := by
    have hdisj_sub : ∀ a b : Rˣ, a ≠ b → andreSubmodule σ a ⊓ andreSubmodule σ b = ⊥ := by
      intro a b hab
      rw [Submodule.eq_bot_iff]
      rintro ⟨x, y⟩ ⟨ha, hb⟩
      change y = σ a x * (a : R) at ha
      change y = σ b x * (b : R) at hb
      by_cases hx : x = 0
      · subst hx; rw [map_zero, zero_mul] at ha; exact Prod.ext rfl ha
      · let xu : Rˣ := Units.mk0 x hx
        obtain ⟨h₁, hh₁, hσa⟩ := hσ_mem a xu
        obtain ⟨h₂, hh₂, hσb⟩ := hσ_mem b xu
        have h_eq : (h₁ : R) * (xu : R) * (a : R) = (h₂ : R) * (xu : R) * (b : R) := by
          rw [← hσa, ← hσb]
          change σ a x * (a : R) = σ b x * (b : R)
          rw [← ha, ← hb]
        have hu_eq : h₁ * xu * a = h₂ * xu * b := Units.ext h_eq
        -- `a * b⁻¹ = xu⁻¹ * (h₁⁻¹ * h₂) * xu ∈ H` since `H` is normal
        have hconj : xu⁻¹ * (h₁⁻¹ * h₂) * xu ∈ H := by
          have h12 : h₁⁻¹ * h₂ ∈ H := H.mul_mem (H.inv_mem hh₁) hh₂
          simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹H.Normal› (h₁⁻¹ * h₂) h12 xu
        have hab_rel : a = (xu⁻¹ * (h₁⁻¹ * h₂) * xu) * b := by
          have : h₁ * xu * a = h₁ * xu * ((xu⁻¹ * (h₁⁻¹ * h₂) * xu) * b) := by
            rw [hu_eq]; group
          exact mul_left_cancel this
        have hσ_eq : σ a = σ b := by rw [hab_rel, hσ_const b _ hconj]
        have hσx_ne : σ a x ≠ 0 := by
          intro h0; exact hx ((σ a).injective (h0.trans (map_zero (σ a)).symm))
        have hab_val : (a : R) = (b : R) := by
          have : σ a x * (a : R) = σ a x * (b : R) := by rw [← ha, hb, hσ_eq]
          exact mul_left_cancel₀ hσx_ne this
        exact absurd (Units.ext hab_val) hab
    have hdisj_sub_vert : ∀ a : Rˣ, andreSubmodule σ a ⊓ andreVertSubmodule F R = ⊥ := by
      intro a; rw [Submodule.eq_bot_iff]; rintro ⟨x, y⟩ ⟨ha, hv⟩
      change x = 0 at hv; change y = σ a x * (a : R) at ha
      subst hv; rw [map_zero, zero_mul] at ha; exact Prod.ext rfl ha
    have hdisj_sub_horiz : ∀ a : Rˣ, andreSubmodule σ a ⊓ andreHorizSubmodule F R = ⊥ := by
      intro a; rw [Submodule.eq_bot_iff]; rintro ⟨x, y⟩ ⟨ha, hh⟩
      change y = 0 at hh; change y = σ a x * (a : R) at ha
      have h0 : σ a x = 0 := by
        have : σ a x * (a : R) = 0 := ha.symm.trans hh
        exact (mul_eq_zero.mp this).resolve_right a.ne_zero
      exact Prod.ext ((σ a).injective (h0.trans (map_zero (σ a)).symm)) hh
    have hdisj_vh : andreVertSubmodule F R ⊓ andreHorizSubmodule F R = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro ⟨x, y⟩ ⟨hv, hh⟩; exact Prod.ext hv hh
    rintro A (⟨a, rfl⟩ | rfl | rfl) B (⟨b, rfl⟩ | rfl | rfl) hAB
    · exact hdisj_sub a b (fun h => hAB (h ▸ rfl))
    · exact hdisj_sub_vert a
    · exact hdisj_sub_horiz a
    · rw [inf_comm]; exact hdisj_sub_vert b
    · exact absurd rfl hAB
    · exact hdisj_vh
    · rw [inf_comm]; exact hdisj_sub_horiz b
    · rw [inf_comm]; exact hdisj_vh
    · exact absurd rfl hAB
  have hcover : ∀ p : R × R, ∃ A ∈ andreSpread σ, p ∈ A := by
    rintro ⟨x, y⟩
    by_cases hx : x = 0
    · exact ⟨andreVertSubmodule F R, Or.inr (Or.inl rfl), hx⟩
    · by_cases hy : y = 0
      · exact ⟨andreHorizSubmodule F R, Or.inr (Or.inr rfl), hy⟩
      · let xu : Rˣ := Units.mk0 x hx
        let yu : Rˣ := Units.mk0 y hy
        let b : Rˣ := xu⁻¹ * yu
        obtain ⟨h, hh, hσb⟩ := hσ_mem b xu
        let a : Rˣ := xu⁻¹ * h⁻¹ * yu
        have ha_rel : a = (xu⁻¹ * h⁻¹ * xu) * b := by simp [a, b, mul_assoc]
        have hconj : xu⁻¹ * h⁻¹ * xu ∈ H := by
          simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹H.Normal› h⁻¹ (H.inv_mem hh) xu
        have hσ_eq : σ a = σ b := by rw [ha_rel, hσ_const b _ hconj]
        refine ⟨andreSubmodule σ a, Or.inl ⟨a, rfl⟩, ?_⟩
        change y = σ a x * (a : R)
        rw [hσ_eq, show x = (xu : R) from rfl, hσb]
        simp only [a, xu, yu, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, mul_assoc]
        rw [mul_inv_cancel_left₀ hx, mul_inv_cancel_left₀ h.ne_zero]
  have hcard3 : (3 : Cardinal.{u}) ≤ #(andreSpread σ) := by
    have h1 : andreVertSubmodule F R ≠ andreHorizSubmodule F R := by
      intro h
      have : ((1 : R), (0 : R)) ∈ andreVertSubmodule F R := h ▸ (rfl : (0 : R) = 0)
      exact one_ne_zero this
    have h2 : andreVertSubmodule F R ≠ andreSubmodule σ 1 := by
      intro h
      have : ((1 : R), σ 1 1 * (1 : R)) ∈ andreVertSubmodule F R := h ▸ rfl
      exact one_ne_zero this
    have h3 : andreHorizSubmodule F R ≠ andreSubmodule σ 1 := by
      intro h
      have : ((1 : R), σ 1 1 * (1 : R)) ∈ andreHorizSubmodule F R := h ▸ rfl
      change σ 1 1 * 1 = 0 at this
      rw [mul_one] at this
      exact one_ne_zero ((σ 1).injective (this.trans (map_zero (σ 1)).symm))
    have hsub : ({andreVertSubmodule F R, andreHorizSubmodule F R, andreSubmodule σ 1} : Set _) ⊆
        andreSpread σ := by
      intro S hS
      rcases hS with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨1, rfl⟩
    calc (3 : Cardinal.{u}) =
          #({andreVertSubmodule F R, andreHorizSubmodule F R, andreSubmodule σ 1} : Set _) :=
          (mk_triple_eq_three h1 h2 h3).symm
      _ ≤ #(andreSpread σ) := Cardinal.mk_le_mk_of_subset hsub
  have hsup : ∀ A ∈ andreSpread σ, ∀ B ∈ andreSpread σ, A ≠ B → A ⊔ B = ⊤ := by
    intro A hA B hB hAB
    obtain ⟨eA⟩ := hmem_equiv A hA
    obtain ⟨eB⟩ := hmem_equiv B hB
    have hinf : A ⊓ B = ⊥ := hdisj A hA B hB hAB
    let g : (R × R) →ₗ[F] (R × R) :=
      { toFun := fun p => (eA p.1 : R × R) + (eB p.2 : R × R)
        map_add' := fun p q => by
          change (eA (p.1 + q.1) : R × R) + (eB (p.2 + q.2) : R × R) =
            ((eA p.1 : R × R) + (eB p.2 : R × R)) + ((eA q.1 : R × R) + (eB q.2 : R × R))
          rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add]
          abel
        map_smul' := fun c p => by
          change (eA (c • p.1) : R × R) + (eB (c • p.2) : R × R) =
            c • ((eA p.1 : R × R) + (eB p.2 : R × R))
          rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, smul_add] }
    have hg_inj : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, y⟩ hxy
      change (eA x : R × R) + (eB y : R × R) = 0 at hxy
      have hmemB : (eA x : R × R) ∈ B := by
        have : (eA x : R × R) = -(eB y : R × R) := eq_neg_of_add_eq_zero_left hxy
        rw [this]; exact B.neg_mem (eB y).2
      have hAx0 : (eA x : R × R) = 0 := by
        have hmem : (eA x : R × R) ∈ A ⊓ B := ⟨(eA x).2, hmemB⟩
        rwa [hinf, Submodule.mem_bot] at hmem
      have hBy0 : (eB y : R × R) = 0 := by rwa [hAx0, zero_add] at hxy
      have hx0 : x = 0 := eA.injective ((Subtype.ext hAx0).trans (map_zero eA).symm)
      have hy0 : y = 0 := eB.injective ((Subtype.ext hBy0).trans (map_zero eB).symm)
      exact Prod.ext hx0 hy0
    have hg_surj : Function.Surjective g := LinearMap.injective_iff_surjective.mp hg_inj
    rw [Submodule.eq_top_iff']
    intro p
    obtain ⟨⟨x, y⟩, rfl⟩ := hg_surj p
    exact Submodule.add_mem_sup (eA x).2 (eB y).2
  exact ⟨⟨hcover, hdisj⟩, hcard3, hsup⟩

/-- **Proposition 17.5.1 (André Plane)**: Under the hypotheses of `andreSpread_isDirect` and
`#R ≥ 3`, `(R × R, andreLiner ...)` is a Thalesian Playfair plane. -/
theorem andrePlane_isThalesian_playfair [Module.Finite F R]
    (hR3 : (3 : Cardinal.{u}) ≤ #R)
    (H : Subgroup Rˣ) [H.Normal] (σ : Rˣ → (R ≃ₗ[F] R))
    (hσ_mem : ∀ (a x : Rˣ), ∃ h ∈ H, σ a (x : R) = (h : R) * (x : R))
    (hσ_const : ∀ (a : Rˣ), ∀ h ∈ H, σ (h * a) = σ a) :
    let hdir := andreSpread_isDirect H σ hσ_mem hσ_const
    have hcard : ∀ S ∈ andreSpread σ, (3 : Cardinal.{u}) ≤ #(S : Set (R × R)) := by
      rintro S (⟨a, rfl⟩ | rfl | rfl)
      · exact hR3.trans_eq (Cardinal.mk_congr (andreSubmoduleEquiv σ a).toEquiv)
      · exact hR3.trans_eq (Cardinal.mk_congr (andreVertEquiv F R).toEquiv)
      · exact hR3.trans_eq (Cardinal.mk_congr (andreHorizEquiv F R).toEquiv)
    letI := andreLiner hdir hcard
    IsThalesian (R × R) ∧ IsPlayfair (R × R) ∧ IsPlaneLiner (R × R) := by
  intro hdir hcard
  have h := andreLiner_isThalesian_playfair_plane hdir hcard
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end AndrePlanes

end Liner
