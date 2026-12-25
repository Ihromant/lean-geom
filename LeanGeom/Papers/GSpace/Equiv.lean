import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.GroupTheory.GroupAction.Basic
import LeanGeom.Papers.GSpace.Aut

namespace GSpace

/-- Isomorphism between two `G`-spaces `X` and `Y`. -/
structure GSpaceEquiv (G X Y : Type*) [Group G] [MulAction G X] [MulAction G Y] where
  toEquiv : X ≃ Y
  autG : G ≃* G
  map_smul' : ∀ (g : G) (x : X), toEquiv (g • x) = autG g • toEquiv x

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

lemma GSpaceEquiv.map_stabilizer (φ : GSpaceEquiv G X Y) (x : X) :
    (MulAction.stabilizer G x).map φ.autG.toMonoidHom =
      MulAction.stabilizer G (φ.toEquiv x) := by
  ext g
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← φ.map_smul', ha]
  · intro hg
    refine ⟨φ.autG.symm g, ?_, φ.autG.apply_symm_apply g⟩
    apply φ.toEquiv.injective
    rw [φ.map_smul', φ.autG.apply_symm_apply, hg]

lemma stabilizer_smul (c : G) (y : Y) :
    MulAction.stabilizer G (c • y) =
      (MulAction.stabilizer G y).map (MulAut.conj c).toMonoidHom := by
  ext g
  simp only [Subgroup.mem_map, MulAction.mem_stabilizer_iff, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · intro hg
    refine ⟨c⁻¹ * g * c, ?_, by group⟩
    rw [mul_smul, mul_smul, hg, inv_smul_smul]
  · rintro ⟨a, ha, rfl⟩
    rw [mul_smul, mul_smul, inv_smul_smul, ha]

/-- Exact isomorphism criterion for finite `G`-spaces given by orbit
representatives `h : ι → X` and `k : ι → Y`. -/
theorem nonempty_gSpaceEquiv_iff {ι : Type*}
    (h : ι → X)
    (hcover : ∀ x : X, ∃ i : ι, ∃ g : G, g • h i = x)
    (hdisj : ∀ i j : ι, ∀ g : G, g • h i = h j → i = j)
    (k : ι → Y)
    (kcover : ∀ y : Y, ∃ i : ι, ∃ g : G, g • k i = y)
    (kdisj : ∀ i j : ι, ∀ g : G, g • k i = k j → i = j) :
    Nonempty (GSpaceEquiv G X Y) ↔
      ∃ (σ : G ≃* G) (π : ι ≃ ι), ∀ i : ι, ∃ c : G,
        (MulAction.stabilizer G (h i)).map σ.toMonoidHom =
          (MulAction.stabilizer G (k (π i))).map (MulAut.conj c).toMonoidHom := by
  classical
  constructor
  · rintro ⟨φ⟩
    -- Forward orbit map `i ↦ j` where `φ (h i) ∈ G • k j`
    let fwd : ι → ι := fun i => (kcover (φ.toEquiv (h i))).choose
    let bwd : ι → ι := fun j => (hcover (φ.toEquiv.symm (k j))).choose
    have hfwd : ∀ i, ∃ c : G, c • k (fwd i) = φ.toEquiv (h i) :=
      fun i => (kcover (φ.toEquiv (h i))).choose_spec
    have hbwd : ∀ j, ∃ c : G, c • h (bwd j) = φ.toEquiv.symm (k j) :=
      fun j => (hcover (φ.toEquiv.symm (k j))).choose_spec
    have hleft : Function.LeftInverse bwd fwd := by
      intro i
      rcases hfwd i with ⟨c₁, hc₁⟩
      rcases hbwd (fwd i) with ⟨c₂, hc₂⟩
      apply hdisj (bwd (fwd i)) i (φ.autG.symm c₁ * c₂)
      apply φ.toEquiv.injective
      rw [φ.map_smul', map_mul, φ.autG.apply_symm_apply, mul_smul, ← φ.map_smul',
        hc₂, φ.toEquiv.apply_symm_apply, hc₁]
    have hright : Function.RightInverse bwd fwd := by
      intro j
      rcases hbwd j with ⟨c₁, hc₁⟩
      rcases hfwd (bwd j) with ⟨c₂, hc₂⟩
      apply kdisj (fwd (bwd j)) j (φ.autG c₁ * c₂)
      rw [mul_smul, hc₂, ← φ.map_smul', hc₁, φ.toEquiv.apply_symm_apply]
    refine ⟨φ.autG, ⟨fwd, bwd, hleft, hright⟩, fun i => ?_⟩
    rcases hfwd i with ⟨c, hc⟩
    exact ⟨c, by rw [φ.map_stabilizer, ← hc, stabilizer_smul]; rfl⟩
  · rintro ⟨σ, π, hconj⟩
    choose c hc using hconj
    let f : ι → Y := fun i => c i • k (π i)
    have hstab : ∀ i,
        (MulAction.stabilizer G (h i)).map σ.toMonoidHom = MulAction.stabilizer G (f i) :=
      fun i => by rw [hc i, ← stabilizer_smul]
    let toFun : X → Y := fun x =>
      σ (hcover x).choose_spec.choose • f (hcover x).choose
    have htoFun_rep : ∀ (i : ι) (g : G), toFun (g • h i) = σ g • f i := by
      intro i g
      dsimp only [toFun]
      set i' := (hcover (g • h i)).choose
      set g' := (hcover (g • h i)).choose_spec.choose
      have hspec : g' • h i' = g • h i := (hcover (g • h i)).choose_spec.choose_spec
      have hi : i' = i := hdisj i' i (g⁻¹ * g') (by rw [mul_smul, hspec, inv_smul_smul])
      change σ g' • f i' = σ g • f i
      rw [hi] at hspec ⊢
      have h1 : g' • h i = g • h i ↔ g⁻¹ * g' ∈ MulAction.stabilizer G (h i) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
      have h2 : σ g' • f i = σ g • f i ↔ (σ g)⁻¹ * σ g' ∈ MulAction.stabilizer G (f i) := by
        rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
      rw [h2, ← hstab i, Subgroup.mem_map]
      exact ⟨g⁻¹ * g', h1.mp hspec, by simp⟩
    have hmap_smul : ∀ (g : G) (x : X), toFun (g • x) = σ g • toFun x := by
      intro g x
      rcases hcover x with ⟨i, g₀, rfl⟩
      rw [← mul_smul, htoFun_rep, htoFun_rep, map_mul, mul_smul]
    have hinj : Function.Injective toFun := by
      intro x₁ x₂ heq
      rcases hcover x₁ with ⟨i₁, g₁, rfl⟩
      rcases hcover x₂ with ⟨i₂, g₂, rfl⟩
      rw [htoFun_rep, htoFun_rep] at heq
      have hi : i₁ = i₂ := π.injective <|
        kdisj (π i₁) (π i₂) ((σ g₂ * c i₂)⁻¹ * (σ g₁ * c i₁)) (by
          rw [mul_smul, mul_smul, show c i₁ • k (π i₁) = f i₁ from rfl, heq,
            show f i₂ = c i₂ • k (π i₂) from rfl, ← mul_smul (σ g₂), inv_smul_smul])
      subst hi
      have hmem : (σ g₂)⁻¹ * σ g₁ ∈ (MulAction.stabilizer G (h i₁)).map σ.toMonoidHom := by
        rw [hstab i₁, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
        exact heq.symm
      rcases Subgroup.mem_map.mp hmem with ⟨a, ha, haeq⟩
      have ha' : a = g₂⁻¹ * g₁ := σ.injective (by simpa [map_mul, map_inv] using haeq)
      rw [ha', MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at ha
      exact ha
    have hsurj : Function.Surjective toFun := by
      intro y
      rcases kcover y with ⟨j, g, rfl⟩
      let i := π.symm j
      refine ⟨σ.symm (g * (c i)⁻¹) • h i, ?_⟩
      rw [htoFun_rep, σ.apply_symm_apply]
      change (g * (c i)⁻¹) • (c i • k (π (π.symm j))) = g • k j
      rw [π.apply_symm_apply, ← mul_smul, inv_mul_cancel_right]
    exact ⟨⟨Equiv.ofBijective toFun ⟨hinj, hsurj⟩, σ, hmap_smul⟩⟩

end GSpace
