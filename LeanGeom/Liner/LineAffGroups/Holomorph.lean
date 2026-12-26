import LeanGeom.Liner.LineAffGroups.ThalesianAffGroups
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The Holomorph of a Group and Permutation Groups of Affine Type (Chapter 20, §20.2–20.3)

Formalization of Sections 20.2 and 20.3 of *Liner Geometry*:
- Permutation group isomorphism (`IsPermGroupIso`) and Proposition 20.2.2
  (`symStar_isPermGroupIso`).
- Definition 20.2.3 & 20.2.4: left, right, two-sided translations, automorphisms,
  inner automorphisms, and the holomorph `holomorph G` of a group `G`.
- Proposition 20.2.5: structure of `holomorph G` as a semidirect product.
- Definition 20.3.1 & Exercises 20.3.2–20.3.4: `n`-transitive, `n`-sharp,
  sharply `n`-transitive, transitive, and sharply transitive sets of permutations.
- Theorem 20.3.5: semidirect product decomposition and embedding into `holomorph N`
  for a permutation group with a sharply transitive normal subgroup `N`.
- Definition 20.3.6: permutation groups of affine type (`IsAffineType`).
-/

universe u v

namespace Liner

section Section20_2

/-- Two permutation groups `G ≤ Perm α` and `H ≤ Perm β` are isomorphic as permutation groups
if there exists a bijection `e : α ≃ β` conjugating `G` onto `H`. -/
def IsPermGroupIso {α : Type u} {β : Type v}
    (G : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β)) : Prop :=
  ∃ e : α ≃ β, H = G.map (permCongrMulEquiv e).toMonoidHom

private lemma exists_equiv_of_isLineAffinity {X : Type u} [Liner X] {L Λ : Set X}
    {A : Set (X × X)} (hA : IsLineAffinity A)
    (hdom : Prod.fst '' A = L) (hrng : Prod.snd '' A = Λ) :
    ∃ e : L ≃ Λ, equivGraph e = A := by
  have hdom' : ∀ x : L, ∃ y : Λ, (x.1, y.1) ∈ A := by
    intro x
    have hx : x.1 ∈ Prod.fst '' A := hdom.symm ▸ x.2
    rcases hx with ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨⟨b, hrng ▸ ⟨(x, b), hab, rfl⟩⟩, hab⟩
  have hrng' : ∀ y : Λ, ∃ x : L, (x.1, y.1) ∈ A := by
    intro y
    have hy : y.1 ∈ Prod.snd '' A := hrng.symm ▸ y.2
    rcases hy with ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨⟨a, hdom ▸ ⟨(a, y), hab, rfl⟩⟩, hab⟩
  let toFun : L → Λ := fun x => Classical.choose (hdom' x)
  let invFun : Λ → L := fun y => Classical.choose (hrng' y)
  have hto : ∀ x : L, (x.1, (toFun x).1) ∈ A := fun x => Classical.choose_spec (hdom' x)
  have hinv : ∀ y : Λ, ((invFun y).1, y.1) ∈ A := fun y => Classical.choose_spec (hrng' y)
  let e : L ≃ Λ :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => Subtype.ext (hA.1.2 _ _ _ (hinv (toFun x)) (hto x))
      right_inv := fun y => Subtype.ext (hA.1.1 _ _ _ (hto (invFun y)) (hinv y)) }
  refine ⟨e, ?_⟩
  ext ⟨a, b⟩
  constructor
  · rintro ⟨x, hx⟩
    have ha : a = x.1 := congrArg Prod.fst hx
    have hb : b = (e x).1 := congrArg Prod.snd hx
    rw [ha, hb]
    exact hto x
  · intro hab
    have haL : a ∈ L := hdom ▸ ⟨(a, b), hab, rfl⟩
    have hbe : (e ⟨a, haL⟩).1 = b := hA.1.1 a _ b (hto ⟨a, haL⟩) hab
    exact ⟨⟨a, haL⟩, Prod.ext rfl hbe.symm⟩

/-- **Proposition 20.2.2** (and **Exercise 20.1.4**): For any lines `L, Λ` in an affine space `X`,
the permutation groups `Sym_X^*(L)` and `Sym_X^*(Λ)` are isomorphic as permutation groups. -/
theorem symStar_isPermGroupIso {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) :
    IsPermGroupIso (symStar hAffSp hL) (symStar hAffSp hΛ) := by
  rcases hL.exists_two_ne with ⟨a, haL, b, hbL, hab⟩
  rcases hΛ.exists_two_ne with ⟨a', ha'Λ, b', hb'Λ, ha'b'⟩
  rcases exists_lineAffinity_two_points hAffSp hab ha'b' with
    ⟨P₁, P₂, _, hAff, hdom, hrng, _, _⟩
  rw [hL.line_eq haL hbL hab] at hdom
  rw [hΛ.line_eq ha'Λ hb'Λ ha'b'] at hrng
  rcases exists_equiv_of_isLineAffinity hAff hdom hrng with ⟨e, he⟩
  have heAff : IsLineAffinity (equivGraph e) := he.symm ▸ hAff
  have heInvAff : IsLineAffinity (equivGraph e.symm) := by
    rw [equivGraph_symm]
    exact heAff.relInv hAffSp
  refine ⟨e, ?_⟩
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
  constructor
  · intro hg
    refine ⟨(permCongrMulEquiv e).symm g, ?_, MulEquiv.apply_symm_apply _ g⟩
    change IsLineAffinity (equivGraph ((e.trans g).trans e.symm))
    rw [equivGraph_trans, equivGraph_trans]
    have h1 : IsLineAffinity (relComp (equivGraph g) (equivGraph e)) :=
      IsLineAffinity.comp heAff hg (by rw [equivGraph_snd_image, equivGraph_fst_image])
    refine IsLineAffinity.comp h1 heInvAff ?_
    rw [(relComp_dom_rng_of_eq (by rw [equivGraph_snd_image, equivGraph_fst_image])).2,
      equivGraph_snd_image, equivGraph_fst_image]
  · rintro ⟨f, hf, rfl⟩
    change IsLineAffinity (equivGraph ((e.symm.trans f).trans e))
    rw [equivGraph_trans, equivGraph_trans]
    have h1 : IsLineAffinity (relComp (equivGraph f) (equivGraph e.symm)) :=
      IsLineAffinity.comp heInvAff hf (by rw [equivGraph_snd_image, equivGraph_fst_image])
    refine IsLineAffinity.comp h1 heAff ?_
    rw [(relComp_dom_rng_of_eq (by rw [equivGraph_snd_image, equivGraph_fst_image])).2,
      equivGraph_snd_image, equivGraph_fst_image]

/-! ### Holomorph of a group (§20.2) -/

variable {G : Type u} [Group G]

/-- Left translation `x ↦ a * x` as a permutation of `G` (Definition 20.2.3 (1)). -/
def leftTraPerm (a : G) : Equiv.Perm G := Equiv.mulLeft a

/-- Right translation `x ↦ x * b` as a permutation of `G` (Definition 20.2.3 (2)). -/
def rightTraPerm (b : G) : Equiv.Perm G := Equiv.mulRight b

/-- Subgroup `L(G)` of all left translations of `G` (Definition 20.2.3 (1)). -/
def leftTraSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {f | ∃ a : G, f = leftTraPerm a}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext x; exact (mul_assoc a b x).symm⟩
  one_mem' := ⟨1, by ext x; exact (one_mul x).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by ext x; rfl⟩

/-- Subgroup `R(G)` of all right translations of `G` (Definition 20.2.3 (2)). -/
def rightTraSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {f | ∃ b : G, f = rightTraPerm b}
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b * a, by ext x; exact mul_assoc x b a⟩
  one_mem' := ⟨1, by ext x; exact (mul_one x).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by ext x; rfl⟩

/-- Subgroup `T(G)` of all two-sided translations `x ↦ a * x * b` of `G`
(Definition 20.2.3 (3)). -/
def twoSidedTraSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {f | ∃ a b : G, ∀ x : G, f x = a * x * b}
  mul_mem' := by
    rintro f g ⟨a₁, b₁, hf⟩ ⟨a₂, b₂, hg⟩
    refine ⟨a₁ * a₂, b₂ * b₁, fun x => ?_⟩
    change f (g x) = a₁ * a₂ * x * (b₂ * b₁)
    rw [hg, hf]
    group
  one_mem' := ⟨1, 1, fun x => by change x = 1 * x * 1; group⟩
  inv_mem' := by
    rintro f ⟨a, b, hf⟩
    refine ⟨a⁻¹, b⁻¹, fun x => ?_⟩
    apply f.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hf]
    group

/-- Subgroup `Aut(G)` of all group automorphisms of `G`, viewed inside `Equiv.Perm G`
(Definition 20.2.3 (4)). -/
def autPermSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {f | ∀ x y : G, f (x * y) = f x * f y}
  mul_mem' := by
    intro f g hf hg x y
    change f (g (x * y)) = f (g x) * f (g y)
    rw [hg, hf]
  one_mem' := fun _ _ => rfl
  inv_mem' := by
    intro f hf x y
    apply f.injective
    rw [hf, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- Subgroup `Inn(G)` of all inner automorphisms `x ↦ a * x * a⁻¹` of `G`, viewed inside
`Equiv.Perm G` (Definition 20.2.3 (5)). -/
def innPermSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G) where
  carrier := {f | ∃ a : G, ∀ x : G, f x = a * x * a⁻¹}
  mul_mem' := by
    rintro f g ⟨a, hf⟩ ⟨b, hg⟩
    refine ⟨a * b, fun x => ?_⟩
    change f (g x) = a * b * x * (a * b)⁻¹
    rw [hg, hf]
    group
  one_mem' := ⟨1, fun x => by change x = 1 * x * 1⁻¹; group⟩
  inv_mem' := by
    rintro f ⟨a, hf⟩
    refine ⟨a⁻¹, fun x => ?_⟩
    apply f.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hf]
    group

/-- **Definition 20.2.4**: The holomorph `Hol(G)` of a group `G` is the subgroup of `Perm G`
generated by `T(G) ∪ Aut(G)`. -/
def holomorph (G : Type u) [Group G] : Subgroup (Equiv.Perm G) :=
  twoSidedTraSubgroup G ⊔ autPermSubgroup G

private lemma autPerm_map_one {f : Equiv.Perm G} (hf : f ∈ autPermSubgroup G) : f 1 = 1 := by
  have h := hf 1 1
  rw [one_mul] at h
  exact mul_left_cancel (a := f 1) (by rw [← h, mul_one])

/-- **Proposition 20.2.5 (1)**: `L(G) ∩ Aut(G) = {1}` and `Aut(G) ∩ R(G) = {1}`. -/
theorem leftTra_inf_autPerm (G : Type u) [Group G] :
    leftTraSubgroup G ⊓ autPermSubgroup G = ⊥ ∧
    autPermSubgroup G ⊓ rightTraSubgroup G = ⊥ := by
  constructor
  · rw [eq_bot_iff]
    rintro f ⟨⟨a, rfl⟩, hf⟩
    have ha : a = 1 := by
      have h1 := autPerm_map_one hf
      change a * 1 = 1 at h1
      rwa [mul_one] at h1
    rw [Subgroup.mem_bot]
    ext x
    change a * x = x
    rw [ha, one_mul]
  · rw [eq_bot_iff]
    rintro f ⟨hf, ⟨b, rfl⟩⟩
    have hb : b = 1 := by
      have h1 := autPerm_map_one hf
      change 1 * b = 1 at h1
      rwa [one_mul] at h1
    rw [Subgroup.mem_bot]
    ext x
    change x * b = x
    rw [hb, mul_one]

/-- **Proposition 20.2.5 (2)**: `T(G) ∩ Aut(G) = Inn(G)`. -/
theorem twoSidedTra_inf_autPerm (G : Type u) [Group G] :
    twoSidedTraSubgroup G ⊓ autPermSubgroup G = innPermSubgroup G := by
  ext f
  constructor
  · rintro ⟨⟨a, b, hfab⟩, hfaut⟩
    have hab : a * b = 1 := by
      have h1 := autPerm_map_one hfaut
      rw [hfab 1, mul_one] at h1
      exact h1
    have hb : b = a⁻¹ := eq_inv_of_mul_eq_one_right hab
    refine ⟨a, fun x => ?_⟩
    rw [hfab x, hb]
  · rintro ⟨a, hfa⟩
    refine ⟨⟨a, a⁻¹, hfa⟩, fun x y => ?_⟩
    rw [hfa (x * y), hfa x, hfa y]
    group

lemma leftTraSubgroup_le_twoSided (G : Type u) [Group G] :
    leftTraSubgroup G ≤ twoSidedTraSubgroup G := by
  rintro f ⟨a, rfl⟩
  exact ⟨a, 1, fun x => (mul_one (a * x)).symm⟩

lemma rightTraSubgroup_le_twoSided (G : Type u) [Group G] :
    rightTraSubgroup G ≤ twoSidedTraSubgroup G := by
  rintro f ⟨b, rfl⟩
  exact ⟨1, b, fun x => by change x * b = 1 * x * b; rw [one_mul]⟩

lemma leftTraSubgroup_le_holomorph (G : Type u) [Group G] :
    leftTraSubgroup G ≤ holomorph G :=
  (leftTraSubgroup_le_twoSided G).trans le_sup_left

lemma rightTraSubgroup_le_holomorph (G : Type u) [Group G] :
    rightTraSubgroup G ≤ holomorph G :=
  (rightTraSubgroup_le_twoSided G).trans le_sup_left

lemma autPermSubgroup_le_holomorph (G : Type u) [Group G] :
    autPermSubgroup G ≤ holomorph G := le_sup_right

/-- **Proposition 20.2.5 (4)**: Every element of `Hol(G)` can be written as `l * φ` with
`l ∈ L(G), φ ∈ Aut(G)` and also as `r * ψ` with `r ∈ R(G), ψ ∈ Aut(G)`. -/
theorem holomorph_eq_mul_autPerm (G : Type u) [Group G] :
    (∀ f ∈ holomorph G, ∃ l ∈ leftTraSubgroup G, ∃ φ ∈ autPermSubgroup G, f = l * φ) ∧
    (∀ f ∈ holomorph G, ∃ r ∈ rightTraSubgroup G, ∃ ψ ∈ autPermSubgroup G, f = r * ψ) := by
  constructor
  · let S : Subgroup (Equiv.Perm G) :=
      { carrier := {f | ∃ l ∈ leftTraSubgroup G, ∃ φ ∈ autPermSubgroup G, f = l * φ}
        mul_mem' := by
          rintro _ _ ⟨_, ⟨a, rfl⟩, φ, hφ, rfl⟩ ⟨_, ⟨b, rfl⟩, ψ, hψ, rfl⟩
          refine ⟨leftTraPerm (a * φ b), ⟨a * φ b, rfl⟩, φ * ψ,
            (autPermSubgroup G).mul_mem hφ hψ, ?_⟩
          ext x
          change a * φ (b * ψ x) = a * φ b * φ (ψ x)
          rw [hφ, mul_assoc]
        one_mem' := ⟨1, (leftTraSubgroup G).one_mem, 1, (autPermSubgroup G).one_mem,
          (mul_one 1).symm⟩
        inv_mem' := by
          rintro _ ⟨_, ⟨a, rfl⟩, φ, hφ, rfl⟩
          refine ⟨leftTraPerm (φ⁻¹ a⁻¹), ⟨φ⁻¹ a⁻¹, rfl⟩, φ⁻¹,
            (autPermSubgroup G).inv_mem hφ, ?_⟩
          ext x
          apply (leftTraPerm a * φ).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          change x = a * φ (φ⁻¹ a⁻¹ * φ⁻¹ x)
          rw [hφ, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            mul_inv_cancel_left] }
    have hle : holomorph G ≤ S := by
      refine sup_le ?_ ?_
      · rintro f ⟨a, b, hf⟩
        refine ⟨leftTraPerm (a * b), ⟨a * b, rfl⟩,
          { toFun := fun x => b⁻¹ * x * b
            invFun := fun x => b * x * b⁻¹
            left_inv := fun x => by group
            right_inv := fun x => by group }, ?_, ?_⟩
        · intro x y; simp only [Equiv.coe_fn_mk]; group
        · ext x
          rw [hf x]
          change a * x * b = a * b * (b⁻¹ * x * b)
          group
      · intro φ hφ
        exact ⟨1, (leftTraSubgroup G).one_mem, φ, hφ, (one_mul φ).symm⟩
    exact fun f hf => hle hf
  · let S : Subgroup (Equiv.Perm G) :=
      { carrier := {f | ∃ r ∈ rightTraSubgroup G, ∃ ψ ∈ autPermSubgroup G, f = r * ψ}
        mul_mem' := by
          rintro _ _ ⟨_, ⟨a, rfl⟩, φ, hφ, rfl⟩ ⟨_, ⟨b, rfl⟩, ψ, hψ, rfl⟩
          refine ⟨rightTraPerm (φ b * a), ⟨φ b * a, rfl⟩, φ * ψ,
            (autPermSubgroup G).mul_mem hφ hψ, ?_⟩
          ext x
          change φ (ψ x * b) * a = φ (ψ x) * (φ b * a)
          rw [hφ, mul_assoc]
        one_mem' := ⟨1, (rightTraSubgroup G).one_mem, 1, (autPermSubgroup G).one_mem,
          (mul_one 1).symm⟩
        inv_mem' := by
          rintro _ ⟨_, ⟨a, rfl⟩, φ, hφ, rfl⟩
          refine ⟨rightTraPerm (φ⁻¹ a⁻¹), ⟨φ⁻¹ a⁻¹, rfl⟩, φ⁻¹,
            (autPermSubgroup G).inv_mem hφ, ?_⟩
          ext x
          apply (rightTraPerm a * φ).injective
          rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          change x = φ (φ⁻¹ x * φ⁻¹ a⁻¹) * a
          rw [hφ, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            inv_mul_cancel_right] }
    have hle : holomorph G ≤ S := by
      refine sup_le ?_ ?_
      · rintro f ⟨a, b, hf⟩
        refine ⟨rightTraPerm (a * b), ⟨a * b, rfl⟩,
          { toFun := fun x => a * x * a⁻¹
            invFun := fun x => a⁻¹ * x * a
            left_inv := fun x => by group
            right_inv := fun x => by group }, ?_, ?_⟩
        · intro x y; simp only [Equiv.coe_fn_mk]; group
        · ext x
          rw [hf x]
          change a * x * b = a * x * a⁻¹ * (a * b)
          group
      · intro φ hφ
        exact ⟨1, (rightTraSubgroup G).one_mem, φ, hφ, (one_mul φ).symm⟩
    exact fun f hf => hle hf

/-- **Proposition 20.2.5 (3)**: `L(G)`, `R(G)`, and `T(G)` are normal in `Hol(G)`. -/
theorem traSubgroups_normal_in_holomorph (G : Type u) [Group G] :
    (∀ g ∈ holomorph G, ∀ l ∈ leftTraSubgroup G, g * l * g⁻¹ ∈ leftTraSubgroup G) ∧
    (∀ g ∈ holomorph G, ∀ r ∈ rightTraSubgroup G, g * r * g⁻¹ ∈ rightTraSubgroup G) ∧
    (∀ g ∈ holomorph G, ∀ t ∈ twoSidedTraSubgroup G, g * t * g⁻¹ ∈ twoSidedTraSubgroup G) := by
  have hL : ∀ g ∈ holomorph G, ∀ l ∈ leftTraSubgroup G, g * l * g⁻¹ ∈ leftTraSubgroup G := by
    intro g hg l hl
    rcases (holomorph_eq_mul_autPerm G).1 g hg with ⟨_, ⟨a, rfl⟩, φ, hφ, rfl⟩
    rcases hl with ⟨c, rfl⟩
    refine ⟨a * φ c * a⁻¹, ?_⟩
    ext x
    change a * φ (c * φ⁻¹ (a⁻¹ * x)) = a * φ c * a⁻¹ * x
    rw [hφ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    group
  have hR : ∀ g ∈ holomorph G, ∀ r ∈ rightTraSubgroup G, g * r * g⁻¹ ∈ rightTraSubgroup G := by
    intro g hg r hr
    rcases (holomorph_eq_mul_autPerm G).2 g hg with ⟨_, ⟨b, rfl⟩, ψ, hψ, rfl⟩
    rcases hr with ⟨c, rfl⟩
    refine ⟨b⁻¹ * ψ c * b, ?_⟩
    ext x
    change ψ (ψ⁻¹ (x * b⁻¹) * c) * b = x * (b⁻¹ * ψ c * b)
    rw [hψ, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    group
  refine ⟨hL, hR, ?_⟩
  intro g hg t ht
  rcases ht with ⟨a, b, htab⟩
  have ht_eq : t = leftTraPerm a * rightTraPerm b := by
    ext x
    rw [htab x]
    exact mul_assoc a x b
  rw [ht_eq]
  have hconj : g * (leftTraPerm a * rightTraPerm b) * g⁻¹ =
      (g * leftTraPerm a * g⁻¹) * (g * rightTraPerm b * g⁻¹) := by group
  rw [hconj]
  exact (twoSidedTraSubgroup G).mul_mem
    (leftTraSubgroup_le_twoSided G (hL g hg _ ⟨a, rfl⟩))
    (rightTraSubgroup_le_twoSided G (hR g hg _ ⟨b, rfl⟩))

end Section20_2

section Section20_3

variable {α : Type u}

/-- **Definition 20.3.1**: `n`-transitivity of a set `S` of permutations of `α`. -/
def IsNTransitive (S : Set (Equiv.Perm α)) (n : ℕ) : Prop :=
  ∀ f g : Fin n → α, Function.Injective f → Function.Injective g →
    ∃ s ∈ S, ∀ i : Fin n, s (f i) = g i

/-- **Definition 20.3.1**: `n`-sharpness of a set `S` of permutations of `α`. -/
def IsNSharp (S : Set (Equiv.Perm α)) (n : ℕ) : Prop :=
  ∀ f g : Fin n → α, Function.Injective f → Function.Injective g →
    ∀ s₁ ∈ S, ∀ s₂ ∈ S, (∀ i : Fin n, s₁ (f i) = g i) → (∀ i : Fin n, s₂ (f i) = g i) →
      s₁ = s₂

/-- **Definition 20.3.1**: Sharp `n`-transitivity of a set `S` of permutations of `α`. -/
def IsSharplyNTransitive (S : Set (Equiv.Perm α)) (n : ℕ) : Prop :=
  ∀ f g : Fin n → α, Function.Injective f → Function.Injective g →
    ∃! s : Equiv.Perm α, s ∈ S ∧ ∀ i : Fin n, s (f i) = g i

/-- **Definition 20.3.1**: Transitivity (`1`-transitivity) of a set `S` of permutations. -/
def IsTransitivePerm (S : Set (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃ s ∈ S, s x = y

/-- **Definition 20.3.1**: Sharp transitivity (sharp `1`-transitivity) of a set `S` of
permutations. -/
def IsSharplyTransitivePerm (S : Set (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃! s : Equiv.Perm α, s ∈ S ∧ s x = y

/-- **Exercise 20.3.2**: A set of permutations is sharply `n`-transitive iff it is
`n`-sharp and `n`-transitive. -/
theorem isSharplyNTransitive_iff (S : Set (Equiv.Perm α)) (n : ℕ) :
    IsSharplyNTransitive S n ↔ IsNSharp S n ∧ IsNTransitive S n := by
  constructor
  · intro h
    refine ⟨fun f g hf hg s₁ hs₁ s₂ hs₂ h₁ h₂ => ?_, fun f g hf hg => ?_⟩
    · rcases h f g hf hg with ⟨s, _, huniq⟩
      exact (huniq s₁ ⟨hs₁, h₁⟩).trans (huniq s₂ ⟨hs₂, h₂⟩).symm
    · rcases h f g hf hg with ⟨s, ⟨hs, hfg⟩, _⟩
      exact ⟨s, hs, hfg⟩
  · rintro ⟨hsh, htr⟩ f g hf hg
    rcases htr f g hf hg with ⟨s, hs, hfg⟩
    exact ⟨s, ⟨hs, hfg⟩, fun s' ⟨hs', hfg'⟩ => hsh f g hf hg s' hs' s hs hfg' hfg⟩

lemma isTransitivePerm_iff_isNTransitive_one (S : Set (Equiv.Perm α)) :
    IsTransitivePerm S ↔ IsNTransitive S 1 := by
  constructor
  · intro h f g _ _
    rcases h (f 0) (g 0) with ⟨s, hs, hfg⟩
    exact ⟨s, hs, fun i => by rw [Fin.eq_zero i]; exact hfg⟩
  · intro h x y
    rcases h (fun _ => x) (fun _ => y) (fun i j _ => Subsingleton.elim i j)
      (fun i j _ => Subsingleton.elim i j) with ⟨s, hs, hfg⟩
    exact ⟨s, hs, hfg 0⟩

lemma isSharplyTransitivePerm_iff_isSharplyNTransitive_one (S : Set (Equiv.Perm α)) :
    IsSharplyTransitivePerm S ↔ IsSharplyNTransitive S 1 := by
  constructor
  · intro h f g _ _
    rcases h (f 0) (g 0) with ⟨s, ⟨hs, hfg⟩, huniq⟩
    refine ⟨s, ⟨hs, fun i => by rw [Fin.eq_zero i]; exact hfg⟩, fun s' ⟨hs', hfg'⟩ => ?_⟩
    exact huniq s' ⟨hs', hfg' 0⟩
  · intro h x y
    rcases h (fun _ => x) (fun _ => y) (fun i j _ => Subsingleton.elim i j)
      (fun i j _ => Subsingleton.elim i j) with ⟨s, ⟨hs, hfg⟩, huniq⟩
    exact ⟨s, ⟨hs, hfg 0⟩, fun s' ⟨hs', hfg'⟩ => huniq s' ⟨hs', fun _ => hfg'⟩⟩

/-- **Exercise 20.3.4**: `L(G)` and `R(G)` are sharply transitive on `G`. -/
theorem leftTra_and_rightTra_isSharplyTransitive (G : Type u) [Group G] :
    IsSharplyTransitivePerm (leftTraSubgroup G : Set (Equiv.Perm G)) ∧
    IsSharplyTransitivePerm (rightTraSubgroup G : Set (Equiv.Perm G)) := by
  constructor
  · intro x y
    refine ⟨leftTraPerm (y * x⁻¹), ⟨⟨y * x⁻¹, rfl⟩, by change y * x⁻¹ * x = y; group⟩, ?_⟩
    rintro _ ⟨⟨a, rfl⟩, hax⟩
    change a * x = y at hax
    have ha : a = y * x⁻¹ := eq_mul_inv_of_mul_eq hax
    rw [ha]
  · intro x y
    refine ⟨rightTraPerm (x⁻¹ * y), ⟨⟨x⁻¹ * y, rfl⟩, by change x * (x⁻¹ * y) = y; group⟩, ?_⟩
    rintro _ ⟨⟨b, rfl⟩, hxb⟩
    change x * b = y at hxb
    have hb : b = x⁻¹ * y := eq_inv_mul_of_mul_eq hxb
    rw [hb]

/-- The point stabilizer `G_o = {g ∈ G : g o = o}` of a point `o : α` in a permutation group. -/
def permStabilizer (G : Subgroup (Equiv.Perm α)) (o : α) : Subgroup (Equiv.Perm α) where
  carrier := {g | g ∈ G ∧ g o = o}
  mul_mem' {a b} ha hb := ⟨G.mul_mem ha.1 hb.1, by change a (b o) = o; rw [hb.2, ha.2]⟩
  one_mem' := ⟨G.one_mem, rfl⟩
  inv_mem' {a} ha := ⟨G.inv_mem ha.1, by
    apply a.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, ha.2]⟩

/-- **Theorem 20.3.5 (1)**: If `N` is a sharply transitive normal subgroup of `G ≤ Perm α` and
`o : α`, then `G` is the internal semidirect product of `N` and `G_o`. -/
theorem sharplyTransitive_semidirect {G N : Subgroup (Equiv.Perm α)}
    (hNG : N ≤ G) (hsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α))) (o : α) :
    N ⊓ permStabilizer G o = ⊥ ∧
    ∀ g ∈ G, ∃ n ∈ N, ∃ a ∈ permStabilizer G o, g = n * a := by
  constructor
  · rw [eq_bot_iff]
    intro n ⟨hnN, _, hno⟩
    rw [Subgroup.mem_bot]
    exact (hsh o o).unique ⟨hnN, hno⟩ ⟨N.one_mem, rfl⟩
  · intro g hg
    rcases hsh o (g o) with ⟨n, ⟨hnN, hno⟩, _⟩
    refine ⟨n, hnN, n⁻¹ * g, ⟨G.mul_mem (G.inv_mem (hNG hnN)) hg, ?_⟩, by simp⟩
    change n⁻¹ (g o) = o
    rw [← hno, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- The bijection `α : N ≃ α`, `v ↦ v o`, induced by a sharply transitive subgroup `N`. -/
noncomputable def sharplyTransitiveEquiv {N : Subgroup (Equiv.Perm α)}
    (hsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α))) (o : α) : N ≃ α :=
  Equiv.ofBijective (fun v : N => v.1 o)
    ⟨fun v w hvw => Subtype.ext ((hsh o (w.1 o)).unique ⟨v.2, hvw⟩ ⟨w.2, rfl⟩),
     fun x => by
       rcases hsh o x with ⟨v, ⟨hvN, hvx⟩, _⟩
       exact ⟨⟨v, hvN⟩, hvx⟩⟩

/-- **Theorem 20.3.5 (2)**: Conjugation by `e = sharplyTransitiveEquiv hsh o : N ≃ α` embeds
`G` into the holomorph `Hol(N)` of `N`. -/
theorem sharplyTransitive_conj_le_holomorph {G N : Subgroup (Equiv.Perm α)}
    (hNG : N ≤ G) (hNnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α))) (o : α) :
    G.map (permCongrMulEquiv (sharplyTransitiveEquiv hsh o).symm).toMonoidHom ≤ holomorph N := by
  let e : N ≃ α := sharplyTransitiveEquiv hsh o
  rintro _ ⟨g, hg, rfl⟩
  rcases (sharplyTransitive_semidirect hNG hsh o).2 g hg with ⟨v, hvN, a, ⟨haG, hao⟩, rfl⟩
  let l : Equiv.Perm N := leftTraPerm ⟨v, hvN⟩
  let φ : Equiv.Perm N :=
    { toFun := fun u => ⟨a * u.1 * a⁻¹, hNnorm a haG u.1 u.2⟩
      invFun := fun u => ⟨a⁻¹ * u.1 * a, by
        simpa using hNnorm a⁻¹ (G.inv_mem haG) u.1 u.2⟩
      left_inv := fun u => Subtype.ext (by group)
      right_inv := fun u => Subtype.ext (by group) }
  have hφ : φ ∈ autPermSubgroup N := by
    intro u w
    apply Subtype.ext
    change a * (u.1 * w.1) * a⁻¹ = a * u.1 * a⁻¹ * (a * w.1 * a⁻¹)
    group
  have heq : (permCongrMulEquiv e.symm) (v * a) = l * φ := by
    apply Equiv.ext
    intro u
    apply e.injective
    change e (((e.trans (v * a)).trans e.symm) u) = e ((l * φ) u)
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    change (v * a) (u.1 o) = (v * (a * u.1 * a⁻¹)) o
    have ha_inv : a⁻¹ o = o := by
      apply a.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hao]
    change v (a (u.1 o)) = v (a (u.1 (a⁻¹ o)))
    rw [ha_inv]
  change (permCongrMulEquiv e.symm) (v * a) ∈ holomorph N
  rw [heq]
  exact (holomorph N).mul_mem (leftTraSubgroup_le_holomorph N ⟨⟨v, hvN⟩, rfl⟩)
    (autPermSubgroup_le_holomorph N hφ)

/-- **Definition 20.3.6**: A permutation group `G ≤ Perm α` is of *affine type* if it contains
a sharply transitive normal Abelian subgroup `N`. -/
def IsAffineType (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∃ N : Subgroup (Equiv.Perm α),
    N ≤ G ∧ (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
    (∀ a b : N, a * b = b * a) ∧ IsSharplyTransitivePerm (N : Set (Equiv.Perm α))

end Section20_3

end Liner
