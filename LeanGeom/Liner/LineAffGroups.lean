import LeanGeom.Liner.LineAffGroups.ThalesianAffGroups
import LeanGeom.Liner.LineAffGroups.Holomorph
import LeanGeom.Liner.LineAffGroups.GroupableLiners
import LeanGeom.Liner.LineAffGroups.Schleiermacher
import LeanGeom.Liner.LineAffGroups.PrimitiveGroups
import LeanGeom.Liner.LineAffGroups.TwoTransitiveFinite

/-!
# Permutation Groups of Line Affinities (Chapter 20)

Topic barrel re-exporting Chapter 20 (§20.1–20.7) of *Liner Geometry*.

> **EXTERNAL / UNFORMALIZED DEPENDENCIES NOTICE**:
> This chapter introduces results that depend on external theorems (CFSG, Burnside's
> `p`-`q` theorem) or unformalized forward chapters (Ch. 38–39). They are **not**
> formalized yet and are listed in the dedicated section at the bottom of this index.
> **Whenever any downstream chapter or proof relies on one of these results, that
> external dependency MUST be explicitly reported.**

## §20.1 — Groups of Line Affinities in Thalesian Affine Spaces (`ThalesianAffGroups.lean`)
- `IsLineAffinity.map_vec_eq (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} {A : L ≃ Λ} (hA : IsLineAffinity (equivGraph A))
    {x y u v : L} (h : vec x.1 y.1 = vec u.1 v.1) :
    vec (A x).1 (A y).1 = vec (A u).1 (A v).1`
- `lineAffinityLinearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineAffinity (equivGraph A)) :
    flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
      flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ)`
  (Prop 20.1.1 / Cor 20.1.2; under `thalesianScalarDivisionRing`, `funVectorAddCommGroup`,
  `funVectorModule`)
- `lineAffinityLinearEquiv_apply_vec (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineAffinity (equivGraph A))
    (x y : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL))
    (hv : v.1.1 = vec x.1 y.1) :
    (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hA v).1.1 = vec (A x).1 (A y).1`
- `lineAffinityLinearEquiv_spec (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineAffinity (equivGraph A))
    (x : L) (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) :
    (A ⟨funVecApply v.1.2 x.1,
        funVecApply_mem_line_of_mem_flatSubmodule hAffSp hTh hL v x⟩).1 =
      funVecApply (lineAffinityLinearEquiv hAffSp hTh hL hΛ A hA v).1.2 (A x).1`
- `lineAffinityLinearEquiv_unique (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (A : L ≃ Λ)
    (f g : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) →
      flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ))
    (hf : ∀ x v, (A ⟨funVecApply v.1.2 x.1, _⟩).1 = funVecApply (f v).1.2 (A x).1)
    (hg : ∀ x v, (A ⟨funVecApply v.1.2 x.1, _⟩).1 = funVecApply (g v).1.2 (A x).1) :
    f = g`
- `lineProj_existsUnique_linearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    (A : L ≃ Λ) (hA : IsLineProj (equivGraph A)) :
    ∃! f : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hΛ),
      ∀ x v, (A ⟨funVecApply v.1.2 x.1, _⟩).1 = funVecApply (f v).1.2 (A x).1`
  (Prop 20.1.1)
- `lineAffinity_existsUnique_linearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (A : Equiv.Perm L) (hA : IsLineAffinity (equivGraph A)) :
    ∃! f : flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL),
      ∀ x v, (A ⟨funVecApply v.1.2 x.1, _⟩).1 = funVecApply (f v).1.2 (A x).1`
  (Cor 20.1.2)
- `def symStar (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    Subgroup (Equiv.Perm L)` — carrier `{f : Equiv.Perm L | IsLineAffinity (equivGraph f)}`
- `def lineAffSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) : Subgroup (Equiv.Perm L)` — carrier
  `{A : Equiv.Perm L | ∃ f : flatSubmodule ... ≃ₗ[Scalar X] flatSubmodule ...,
    ∀ x v, (A ⟨funVecApply v.1.2 x.1, _⟩).1 = funVecApply (f v).1.2 (A x).1}`
- `symSharp_le_symStar (hAffSp : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    symSharp hAffSp hL ≤ symStar hAffSp hL`
- `symStar_le_affSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) : symStar hAffSp hL ≤ lineAffSubgroup hAffSp hTh hL`
- `def glPointSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) : Subgroup (Equiv.Perm L)` —
  carrier `{A | A ∈ lineAffSubgroup hAffSp hTh hL ∧ A o = o}`
- `def symStarPointSubgroup (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) (o : L) : Subgroup (Equiv.Perm L)` —
  carrier `{A | A ∈ symStar hAffSp hL ∧ A o = o}`
- `def flatSubmoduleToPerm (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L)
    (v : flatSubmodule hAffSp hTh (isFlat_of_isLine hL)) : Equiv.Perm L` —
  `toFun x := ⟨funVecApply v.1.2 x.1, _⟩`
- `symSharpEquivFlatSubmodule (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) :
    flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃+ Additive (symSharp hAffSp hL)`
  (Thm 20.1.3 (1))
- `symSharp_mul_comm (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (f g : symSharp hAffSp hL) : f * g = g * f`
  (Thm 20.1.3 (2a))
- `symSharp_normal_in_affSubgroup (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) {A T : Equiv.Perm L}
    (hA : A ∈ lineAffSubgroup hAffSp hTh hL) (hT : T ∈ symSharp hAffSp hL) :
    A * T * A⁻¹ ∈ symSharp hAffSp hL`
  (Thm 20.1.3 (2b))
- `glPointSubgroupEquivLinearEquiv (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) :
    glPointSubgroup hAffSp hTh hL o ≃*
      (flatSubmodule hAffSp hTh (isFlat_of_isLine hL) ≃ₗ[Scalar X]
        flatSubmodule hAffSp hTh (isFlat_of_isLine hL))`
  (Thm 20.1.3 (3))
- `affSubgroup_semidirect (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) :
    symSharp hAffSp hL ⊓ glPointSubgroup hAffSp hTh hL o = ⊥ ∧
    ∀ A ∈ lineAffSubgroup hAffSp hTh hL,
      ∃ T ∈ symSharp hAffSp hL, ∃ G ∈ glPointSubgroup hAffSp hTh hL o, A = T * G`
  (Thm 20.1.3 (4))
- `symStar_semidirect (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {L : Set X} (hL : IsLine L) (o : L) :
    symSharp hAffSp hL ⊓ symStarPointSubgroup hAffSp hL o = ⊥ ∧
    ∀ A ∈ symStar hAffSp hL,
      ∃ T ∈ symSharp hAffSp hL, ∃ G ∈ symStarPointSubgroup hAffSp hL o, A = T * G`
  (Thm 20.1.3 (5))
- `thalesian_symSharp_comm_tfae (hAffSp : IsAffineSpace X) : List.TFAE [...]` (Thm 20.1.6):
  1. `IsThalesian X`
  2. `∀ (L : Set X) (hL : IsLine L), ∀ f g : symSharp hAffSp hL, f * g = g * f`
  3. `∃ (L Λ : Set X) (hL : IsLine L) (hΛ : IsLine Λ), Concurrent L Λ ∧
      (∀ f g : symSharp hAffSp hL, f * g = g * f) ∧
      (∀ f g : symSharp hAffSp hΛ, f * g = g * f)`

## §20.2–20.3 — Holomorph & Permutation Groups of Affine Type (`Holomorph.lean`)
- `def IsPermGroupIso {α : Type u} {β : Type v}
    (G : Subgroup (Equiv.Perm α)) (H : Subgroup (Equiv.Perm β)) : Prop :=
    ∃ e : α ≃ β, H = G.map (permCongrMulEquiv e).toMonoidHom`
- `symStar_isPermGroupIso {X : Type u} [Liner X] (hAffSp : IsAffineSpace X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) :
    IsPermGroupIso (symStar hAffSp hL) (symStar hAffSp hΛ)`
  (Prop 20.2.2 / Ex 20.1.4)
- `def leftTraPerm {G : Type u} [Group G] (a : G) : Equiv.Perm G := Equiv.mulLeft a`
  (Def 20.2.3 (1))
- `def rightTraPerm {G : Type u} [Group G] (b : G) : Equiv.Perm G := Equiv.mulRight b`
  (Def 20.2.3 (2))
- `def leftTraSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G)` —
  carrier `{f | ∃ a : G, f = leftTraPerm a}` (Def 20.2.3 (1))
- `def rightTraSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G)` —
  carrier `{f | ∃ b : G, f = rightTraPerm b}` (Def 20.2.3 (2))
- `def twoSidedTraSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G)` —
  carrier `{f | ∃ a b : G, ∀ x : G, f x = a * x * b}` (Def 20.2.3 (3))
- `def autPermSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G)` —
  carrier `{f | ∀ x y : G, f (x * y) = f x * f y}` (Def 20.2.3 (4))
- `def innPermSubgroup (G : Type u) [Group G] : Subgroup (Equiv.Perm G)` —
  carrier `{f | ∃ a : G, ∀ x : G, f x = a * x * a⁻¹}` (Def 20.2.3 (5))
- `def holomorph (G : Type u) [Group G] : Subgroup (Equiv.Perm G) :=
    twoSidedTraSubgroup G ⊔ autPermSubgroup G` (Def 20.2.4)
- `leftTra_inf_autPerm (G : Type u) [Group G] :
    leftTraSubgroup G ⊓ autPermSubgroup G = ⊥ ∧
    autPermSubgroup G ⊓ rightTraSubgroup G = ⊥` (Prop 20.2.5 (1))
- `twoSidedTra_inf_autPerm (G : Type u) [Group G] :
    twoSidedTraSubgroup G ⊓ autPermSubgroup G = innPermSubgroup G` (Prop 20.2.5 (2))
- `leftTraSubgroup_le_twoSided (G : Type u) [Group G] :
    leftTraSubgroup G ≤ twoSidedTraSubgroup G`
- `rightTraSubgroup_le_twoSided (G : Type u) [Group G] :
    rightTraSubgroup G ≤ twoSidedTraSubgroup G`
- `leftTraSubgroup_le_holomorph (G : Type u) [Group G] : leftTraSubgroup G ≤ holomorph G`
- `rightTraSubgroup_le_holomorph (G : Type u) [Group G] : rightTraSubgroup G ≤ holomorph G`
- `autPermSubgroup_le_holomorph (G : Type u) [Group G] : autPermSubgroup G ≤ holomorph G`
- `holomorph_eq_mul_autPerm (G : Type u) [Group G] :
    (∀ f ∈ holomorph G, ∃ l ∈ leftTraSubgroup G, ∃ φ ∈ autPermSubgroup G, f = l * φ) ∧
    (∀ f ∈ holomorph G, ∃ r ∈ rightTraSubgroup G, ∃ ψ ∈ autPermSubgroup G, f = r * ψ)`
  (Prop 20.2.5 (4))
- `traSubgroups_normal_in_holomorph (G : Type u) [Group G] :
    (∀ g ∈ holomorph G, ∀ l ∈ leftTraSubgroup G, g * l * g⁻¹ ∈ leftTraSubgroup G) ∧
    (∀ g ∈ holomorph G, ∀ r ∈ rightTraSubgroup G, g * r * g⁻¹ ∈ rightTraSubgroup G) ∧
    (∀ g ∈ holomorph G, ∀ t ∈ twoSidedTraSubgroup G, g * t * g⁻¹ ∈ twoSidedTraSubgroup G)`
  (Prop 20.2.5 (3))
- `def IsNTransitive (S : Set (Equiv.Perm α)) (n : ℕ) : Prop :=
    ∀ f g : Fin n → α, Function.Injective f → Function.Injective g →
      ∃ s ∈ S, ∀ i : Fin n, s (f i) = g i` (Def 20.3.1)
- `def IsNSharp (S : Set (Equiv.Perm α)) (n : ℕ) : Prop :=
    ∀ f g : Fin n → α, Function.Injective f → Function.Injective g →
      ∀ s₁ ∈ S, ∀ s₂ ∈ S, (∀ i, s₁ (f i) = g i) → (∀ i, s₂ (f i) = g i) → s₁ = s₂`
  (Def 20.3.1)
- `def IsSharplyNTransitive (S : Set (Equiv.Perm α)) (n : ℕ) : Prop :=
    ∀ f g : Fin n → α, Function.Injective f → Function.Injective g →
      ∃! s : Equiv.Perm α, s ∈ S ∧ ∀ i : Fin n, s (f i) = g i` (Def 20.3.1)
- `def IsTransitivePerm (S : Set (Equiv.Perm α)) : Prop :=
    ∀ x y : α, ∃ s ∈ S, s x = y` (Def 20.3.1)
- `def IsSharplyTransitivePerm (S : Set (Equiv.Perm α)) : Prop :=
    ∀ x y : α, ∃! s : Equiv.Perm α, s ∈ S ∧ s x = y` (Def 20.3.1)
- `isSharplyNTransitive_iff (S : Set (Equiv.Perm α)) (n : ℕ) :
    IsSharplyNTransitive S n ↔ IsNSharp S n ∧ IsNTransitive S n` (Ex 20.3.2)
- `isTransitivePerm_iff_isNTransitive_one (S : Set (Equiv.Perm α)) :
    IsTransitivePerm S ↔ IsNTransitive S 1`
- `isSharplyTransitivePerm_iff_isSharplyNTransitive_one (S : Set (Equiv.Perm α)) :
    IsSharplyTransitivePerm S ↔ IsSharplyNTransitive S 1`
- `leftTra_and_rightTra_isSharplyTransitive (G : Type u) [Group G] :
    IsSharplyTransitivePerm (leftTraSubgroup G : Set (Equiv.Perm G)) ∧
    IsSharplyTransitivePerm (rightTraSubgroup G : Set (Equiv.Perm G))` (Ex 20.3.4)
- `def permStabilizer (G : Subgroup (Equiv.Perm α)) (o : α) : Subgroup (Equiv.Perm α)` —
  carrier `{g | g ∈ G ∧ g o = o}`
- `sharplyTransitive_semidirect {G N : Subgroup (Equiv.Perm α)}
    (hNG : N ≤ G) (hsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α))) (o : α) :
    N ⊓ permStabilizer G o = ⊥ ∧
    ∀ g ∈ G, ∃ n ∈ N, ∃ a ∈ permStabilizer G o, g = n * a` (Thm 20.3.5 (1))
- `def sharplyTransitiveEquiv {N : Subgroup (Equiv.Perm α)}
    (hsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α))) (o : α) : N ≃ α` —
  `v ↦ v.1 o`
- `sharplyTransitive_conj_le_holomorph {G N : Subgroup (Equiv.Perm α)}
    (hNG : N ≤ G) (hNnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hsh : IsSharplyTransitivePerm (N : Set (Equiv.Perm α))) (o : α) :
    G.map (permCongrMulEquiv (sharplyTransitiveEquiv hsh o).symm).toMonoidHom ≤ holomorph N`
  (Thm 20.3.5 (2))
- `def IsAffineType (G : Subgroup (Equiv.Perm α)) : Prop :=
    ∃ N : Subgroup (Equiv.Perm α),
      N ≤ G ∧ (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
      (∀ a b : N, a * b = b * a) ∧ IsSharplyTransitivePerm (N : Set (Equiv.Perm α))`
  (Def 20.3.6)

## §20.4 — Groupable Liners (`GroupableLiners.lean`)
- `def lineDirSet (G : Subgroup (Equiv.Perm X)) (L : Set X) (x : X) :
    Set (Equiv.Perm X) := {g | g ∈ G ∧ g x ∈ L}` (Def 20.4.1)
- `def IsGroupableWitness (X : Type u) [Liner X] (G : Subgroup (Equiv.Perm X)) : Prop :=
    IsSharplyTransitivePerm (G : Set (Equiv.Perm X)) ∧
    ∀ (L : Set X), IsLine L → ∀ x ∈ L,
      ∃ H : Subgroup (Equiv.Perm X),
        (H : Set (Equiv.Perm X)) = lineDirSet G L x ∧
        ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H` (Def 20.4.1)
- `def IsGroupable (X : Type u) [Liner X] : Prop :=
    ∃ G : Subgroup (Equiv.Perm X), IsGroupableWitness X G` (Def 20.4.1)
- `def IsUniquelyGroupable (X : Type u) [Liner X] : Prop :=
    ∃! G : Subgroup (Equiv.Perm X), IsGroupableWitness X G` (Def 20.4.1)
- `groupable_abelian_and_elementary (G : Subgroup (Equiv.Perm X))
    (hsh : IsSharplyTransitivePerm (G : Set (Equiv.Perm X))) (o : X)
    (hnorm : ∀ L : Set X, IsLine L → o ∈ L →
      ∃ H : Subgroup (Equiv.Perm X),
        (H : Set (Equiv.Perm X)) = lineDirSet G L o ∧
        ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    (hrk : rank (Set.univ : Set X) ≠ 2) :
    (∀ x y : G, x * y = y * x) ∧
    ((∃ g : G, g ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ g ^ n = 1) →
      ∃ p : ℕ, Nat.Prime p ∧ ∀ x : G, x ^ p = 1)` (Prop 20.4.2)
- `isThalesian_iff_isGroupable (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔ IsGroupable X` (Thm 20.4.4)
- `isUniquelyGroupable_of_isThalesian_playfair_plane (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) (hTh : IsThalesian X) : IsUniquelyGroupable X`
  (Prop 20.4.10)
- `isGroupable_iff_exists_commGroup_coset_lines (hAffSp : IsAffineSpace X) :
    IsGroupable X ↔
      ∃ (_ : CommGroup X), ∀ L : Set X, IsLine L →
        ∃ (H : Subgroup X), ∀ x ∈ L, L = (fun h : X => x * h) '' (H : Set X)`
  (Prop 20.4.12)
- `isThalesian_iff_exists_commGroup_coset_lines (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔
      ∃ (_ : CommGroup X), ∀ L : Set X, IsLine L →
        ∃ (H : Subgroup X), ∀ x ∈ L, L = (fun h : X => x * h) '' (H : Set X)`
  (Cor 20.4.13)

## §20.5 — Line Affinity Groups Characterizing Thalesian Liners (`ThalesianChar.lean`)
- `def symStarHV (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    Set (Equiv.Perm Δ) :=
    {T | ∃ (L : Set X) (hL : IsLine L) (hLh : L ∉ h.1) (hLv : L ∉ v.1),
      T = (dirProjEquiv hAffSp hPlane hΔ hL hv hLv).trans
          (dirProjEquiv hAffSp hPlane hL hΔ hLh hh)}` (Ex 20.5.1 / Def 20.5.2)
- `def symSharpHVSubgroup (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    Subgroup (Equiv.Perm Δ) := Subgroup.closure (symSharpUV hAffSp hPlane hΔ hh hv)`
  (Def 20.5.2)
- `def symStarHVSubgroup (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    Subgroup (Equiv.Perm Δ) := Subgroup.closure (symStarHV hAffSp hPlane hΔ hh hv)`
  (Def 20.5.2)
- `symSharpUV_subset_symStarHV (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    symSharpUV hAffSp hPlane hΔ hh hv ⊆ symStarHV hAffSp hPlane hΔ hh hv`
- `isLineProj_equivGraph_dirProjEquiv (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) {d : Boundary X}
    (hdA : A ∉ d.1) (hdB : B ∉ d.1) :
    IsLineProj (equivGraph (dirProjEquiv hAffSp hPlane hA hB hdA hdB))`
- `symStarHV_subset_symStar (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    symStarHV hAffSp hPlane hΔ hh hv ⊆ (symStar hAffSp hΔ : Set (Equiv.Perm Δ))`
- `symSharpHVSubgroup_le_symStarHVSubgroup (hAffSp : IsAffineSpace X)
    (hPlane : IsPlaneLiner X) {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X}
    (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    symSharpHVSubgroup hAffSp hPlane hΔ hh hv ≤ symStarHVSubgroup hAffSp hPlane hΔ hh hv`
- `symStarHVSubgroup_le_symStar (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1) :
    symStarHVSubgroup hAffSp hPlane hΔ hh hv ≤ symStar hAffSp hΔ`
- `symSharpUV_isSharplyTransitive (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1)
    (hhv : h ≠ v) : IsSharplyTransitivePerm (symSharpUV hAffSp hPlane hΔ hh hv)`
  (Ex 20.5.1 (1))
- `symStarHV_isSharplyTwoTransitive (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1)
    (hhv : h ≠ v) : IsSharplyNTransitive (symStarHV hAffSp hPlane hΔ hh hv) 2`
  (Ex 20.5.1 (2))
- `isThalesian_iff_forall_symSharp_isSharplyTransitive (hAffSp : IsAffineSpace X) :
    IsThalesian X ↔
      ∀ (Δ : Set X) (hΔ : IsLine Δ),
        IsSharplyTransitivePerm (symSharp hAffSp hΔ : Set (Equiv.Perm Δ))`
  (Thm 20.5.3 (1) ↔ (2))
- `thalesian_symSharp_tfae (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X) :
    List.TFAE [...]` (Thm 20.5.3):
  1. `IsThalesian X`
  2. `∀ (Δ : Set X) (hΔ : IsLine Δ),
      IsSharplyTransitivePerm (symSharp hAffSp hΔ : Set (Equiv.Perm Δ))`
  3. `∀ (Δ : Set X) (hΔ : IsLine Δ) (h v : Boundary X) (hh : Δ ∉ h.1) (hv : Δ ∉ v.1),
      h ≠ v → (symSharp hAffSp hΔ : Set (Equiv.Perm Δ)) = symSharpUV hAffSp hPlane hΔ hh hv`
  4. `∀ (Δ : Set X) (hΔ : IsLine Δ),
      ∃ (h v : Boundary X) (hh : Δ ∉ h.1) (hv : Δ ∉ v.1), h ≠ v ∧
        (symSharp hAffSp hΔ : Set (Equiv.Perm Δ)) = symSharpUV hAffSp hPlane hΔ hh hv`
- `isDesarguesian_iff_forall_symStar_isSharplyTwoTransitive (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔
      ∀ (Δ : Set X) (hΔ : IsLine Δ),
        IsSharplyNTransitive (symStar hAffSp hΔ : Set (Equiv.Perm Δ)) 2`
  (Thm 20.5.4 (1) ↔ (2))
- `def IsNormalSubset {α : Type u} (G : Subgroup (Equiv.Perm α))
    (S : Set (Equiv.Perm α)) : Prop :=
    S ⊆ (G : Set (Equiv.Perm α)) ∧ ∀ g ∈ G, ∀ s ∈ S, g⁻¹ * s * g ∈ S`
- `def IsBooleanSubset {α : Type u} (S : Set (Equiv.Perm α)) : Prop :=
    ∀ s ∈ S, s = s⁻¹`
- `isBooleanSubset_of_isNSharp_one_normal (hAffSp : IsAffineSpace X)
    (hSc : ∀ s : Set (X × X × X), IsScalar s → s = zeroScalar X ∨ s = oneScalar X)
    {L : Set X} (hL : IsLine L) {S : Set (Equiv.Perm L)}
    (hnorm : IsNormalSubset (symStar hAffSp hL) S) (hsharp : IsNSharp S 1) :
    IsBooleanSubset S` (Prop 20.5.5)
- `schleiermacher_tfae (hAffSp : IsAffineSpace X) (hPlane : IsPlaneLiner X)
    {Δ : Set X} (hΔ : IsLine Δ) {h v : Boundary X} (hh : Δ ∉ h.1) (hv : Δ ∉ v.1)
    (hhv : h ≠ v) : List.TFAE [...]` (Thm 20.5.6 (1)–(6)):
  1. `IsThalesian X`
  2. `(∀ f g : symSharp hAffSp hΔ, f * g = g * f) ∧
      IsSharplyTransitivePerm (symSharp hAffSp hΔ : Set (Equiv.Perm Δ)) ∧
      (∀ A ∈ symStar hAffSp hΔ, ∀ T ∈ symSharp hAffSp hΔ, A * T * A⁻¹ ∈ symSharp hAffSp hΔ)`
  3. `∃ N : Subgroup (Equiv.Perm Δ), N ≤ symStar hAffSp hΔ ∧
      (∀ A ∈ symStar hAffSp hΔ, ∀ T ∈ N, A * T * A⁻¹ ∈ N) ∧
      IsSharplyTransitivePerm (N : Set (Equiv.Perm Δ))`
  4. `∃ N : Subgroup (Equiv.Perm Δ),
      (N : Set (Equiv.Perm Δ)) = symSharpUV hAffSp hPlane hΔ hh hv ∧
      N ≤ symStarHVSubgroup hAffSp hPlane hΔ hh hv ∧
      (∀ g ∈ symStarHVSubgroup hAffSp hPlane hΔ hh hv, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
      (∀ a b : N, a * b = b * a)`
  5. `IsAffineType (symStarHVSubgroup hAffSp hPlane hΔ hh hv)`
  6. `∃ G : Subgroup (Equiv.Perm Δ),
      symStarHV hAffSp hPlane hΔ hh hv ⊆ (G : Set (Equiv.Perm Δ)) ∧ IsAffineType G`
- `schleiermacher_nonBoolean_tfae (hAffSp : IsAffineSpace X) (hnotBool : ¬ IsBoolean X)
    {Δ : Set X} (hΔ : IsLine Δ) : List.TFAE [...]` (Thm 20.5.6 (7)–(9)):
  1. `IsThalesian X`
  2. `∃ (L : Set X) (hL : IsLine L) (S : Set (Equiv.Perm L)),
      IsNormalSubset (symStar hAffSp hL) S ∧ IsNSharp S 1 ∧ ¬ IsBooleanSubset S`
  3. `∃ S : Set (Equiv.Perm Δ),
      IsNormalSubset (symStar hAffSp hΔ) S ∧ IsNSharp S 1 ∧ ¬ IsBooleanSubset S`
  4. `∃ s : Set (X × X × X), IsScalar s ∧ s ≠ zeroScalar X ∧ s ≠ oneScalar X`

## §20.6 — Primitive Permutation Groups (`PrimitiveGroups.lean`)
- `def IsGBlock (G : Subgroup (Equiv.Perm α)) (B : Set α) : Prop :=
    ∀ g ∈ G, g '' B = B ∨ g '' B ∩ B = ∅` (Def 20.6.1)
- `def IsPrimitivePerm (G : Subgroup (Equiv.Perm α)) : Prop :=
    ∀ B : Set α, IsGBlock G B → B = Set.univ ∨ B.Subsingleton` (Def 20.6.1)
- `isPrimitivePerm_of_isTwoTransitive {G : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2) : IsPrimitivePerm G` (Prop 20.6.2 (1))
- `isTransitivePerm_of_isPrimitivePerm_normal {G H : Subgroup (Equiv.Perm α)}
    (hprim : IsPrimitivePerm G) (hHne : H ≠ ⊥)
    (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    IsTransitivePerm (H : Set (Equiv.Perm α))` (Prop 20.6.2 (2), strengthened)
- `isSharplyTransitivePerm_of_transitive_abelian {H : Subgroup (Equiv.Perm α)}
    (htr : IsTransitivePerm (H : Set (Equiv.Perm α)))
    (hab : ∀ a b : H, a * b = b * a) :
    IsSharplyTransitivePerm (H : Set (Equiv.Perm α))` (Prop 20.6.2 (3))
- `le_normal_of_isPrimitivePerm_abelian {G A H : Subgroup (Equiv.Perm α)}
    (hprim : IsPrimitivePerm G)
    (hAG : A ≤ G) (hAne : A ≠ ⊥) (hAnorm : ∀ g ∈ G, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAab : ∀ a b : A, a * b = b * a)
    (hHG : H ≤ G) (hHne : H ≠ ⊥) (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    A ≤ H` (Prop 20.6.2 (4))
- `conj_of_isTwoTransitive_sharplyTransitive {G H : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2)
    (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    (hHsh : IsSharplyTransitivePerm (H : Set (Equiv.Perm α)))
    {h₁ h₂ : Equiv.Perm α} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H)
    (hne₁ : h₁ ≠ 1) (hne₂ : h₂ ≠ 1) : ∃ g ∈ G, g⁻¹ * h₂ * g = h₁` (Prop 20.6.2 (5))
- `finite_normal_of_isTwoTransitive_tfae {G H : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2) (hHne : H ≠ ⊥)
    (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) [Finite H] :
    List.TFAE [...]` (Prop 20.6.3, strengthened):
  1. `∀ a b : H, a * b = b * a`
  2. `IsSharplyTransitivePerm (H : Set (Equiv.Perm α))`
  3. `(∀ a b : H, a * b = b * a) ∧ ∃ p : ℕ, Nat.Prime p ∧ ∀ h : H, h ^ p = 1`
- `def IsMaximalPermSubgroup {G : Type u} [Group G] (M K : Subgroup G) : Prop :=
    M < K ∧ ∀ H : Subgroup G, M < H → H ≤ K → H = K` (Def 20.6.4)
- `def IsMinimalNormalPermSubgroup (G N : Subgroup (Equiv.Perm α)) : Prop :=
    N ≤ G ∧ N ≠ ⊥ ∧ (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) ∧
    ∀ K : Subgroup (Equiv.Perm α), K ≤ N → K ≠ ⊥ →
      (∀ g ∈ G, ∀ k ∈ K, g * k * g⁻¹ ∈ K) → K = N` (Def 20.6.4)
- `def IsSimplePermSubgroup (N : Subgroup (Equiv.Perm α)) : Prop :=
    N ≠ ⊥ ∧ ∀ K : Subgroup (Equiv.Perm α), K ≤ N →
      (∀ n ∈ N, ∀ k ∈ K, n * k * n⁻¹ ∈ K) → K = ⊥ ∨ K = N`
- `isPrimitivePerm_iff_stabilizer_maximal [Nontrivial α] {G : Subgroup (Equiv.Perm α)}
    (htr : IsTransitivePerm (G : Set (Equiv.Perm α))) :
    IsPrimitivePerm G ↔ ∀ x : α, IsMaximalPermSubgroup (permStabilizer G x) G`
  (Prop 20.6.5)
- `le_normal_of_isTwoTransitive_simple {G N H : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2)
    (hNG : N ≤ G) (hNnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    (hNsim : IsSimplePermSubgroup N) [Finite N]
    (hHG : H ≤ G) (hHne : H ≠ ⊥) (hHnorm : ∀ g ∈ G, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    N ≤ H` (Prop 20.6.6)
- `def permCentralizer (G N : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm α)` —
  carrier `{g | g ∈ G ∧ ∀ x ∈ N, g * x = x * g}`
- `centralizer_eq_bot_of_isTwoTransitive_nonAbelian {G N : Subgroup (Equiv.Perm α)}
    (h2 : IsNTransitive (G : Set (Equiv.Perm α)) 2)
    (hNne : N ≠ ⊥) (hNnorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N)
    [Finite N] (hNnonAb : ¬ ∀ a b : N, a * b = b * a) :
    permCentralizer G N = ⊥ ∧ ∃ φ : G →* MulAut N, Function.Injective φ`
  (Prop 20.6.7, strengthened)

## §20.7 — Finite 2-Transitive Permutation Groups (`TwoTransitive.lean`)
- `def ltPairs (n : ℕ) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => p.1 < p.2)`
- `def invPairs {n : ℕ} (s : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    (ltPairs n).filter (fun p => s p.2 < s p.1)`
- `odd_card_oddPerms_of_isSharplyTwoTransitive {n : ℕ}
    (S : Finset (Equiv.Perm (Fin n)))
    (hsh : IsSharplyNTransitive (S : Set (Equiv.Perm (Fin n))) 2) :
    Odd (S.filter (fun s => Equiv.Perm.sign s = -1)).card ↔ n % 4 = 2 ∨ n % 4 = 3`
  (Lem 20.7.13)
- `not_exists_sharplyTwoTransitive_subset_alternating {n : ℕ}
    (hn : n % 4 = 2 ∨ n % 4 = 3) :
    ¬ ∃ S : Set (Equiv.Perm (Fin n)),
        S ⊆ (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) ∧
        IsSharplyNTransitive S 2` (Lem 20.7.13 cor)

## External / Unformalized Dependencies (§20.7–20.8)
> **REPORTING RULE**: None of the items below are formalized yet. Any future chapter or
> proof that uses or axiomatizes any of them MUST report this external dependency.

- **[EXT / FWD] Theorem 20.7.1 (Burnside, 1897)**: Every 2-transitive finite permutation
  group `G ≤ Perm X` has a unique minimal normal subgroup `N`, which is either elementary
  Abelian and sharply transitive, or simple and primitive.
  *Dependencies*: Frobenius Theorem† 39.8.10 (forward ref, Ch. 39) and Lemma† 20.7.7.
- **[EXT / FWD] Lemma† 20.7.7**: Any non-commutative finite simple group contains elements
  `a, b, c ≠ 1` of pairwise distinct orders.
  *Dependencies*: Theorem 39.11.1 (forward ref, Ch. 39) or Burnside's `p`-`q` Theorem 20.7.8.
- **[EXT] Theorem 20.7.8 (Burnside's `p`-`q` Theorem)**: A finite group whose order has
  at most two prime divisors is solvable.
  *Dependencies*: External (cited from Robinson [118, 8.5.3]; unproved in book).
- **[EXT] Theorem 20.7.11 (Grundhöfer–Müller–Nagy, 2010)**: A finite permutation group
  `G ≤ Perm X` containing a sharply 2-transitive subset is either of affine type,
  `Alt(X)`, `Sym(X)`, or `|X| = 24` with `G ≅ M_24` (and `G ≠ Alt(X)` if
  `|X| % 4 ∈ {2, 3}`, proved via Lemma 20.7.13).
  *Dependencies*: External (CFSG; cited from [57], [58], [107]).
- **[EXT] Theorem 20.7.14**: Minimal normal subgroup of a 3-transitive finite permutation
  group is `Z_2^n`, `PSL(2, q)`, `Alt(X)`, or a Mathieu group `M_11, M_12, M_22, M_23, M_24`.
  *Dependencies*: External (CFSG; cited from Cameron [24], Huber [72], Kantor [78], [79]).
- **[EXT] Theorem 20.8.1 (Grundhöfer, 2015)**: For a line `Δ` in a non-Thalesian finite
  affine space `X`, any `G ≤ Sym(Δ)` containing `Sym_X^*[Δ; h, v]` is `Alt(Δ)`, `Sym(Δ)`,
  or `M_24` (with `|Δ| = 24`); and `G = Sym(Δ)` if `|Δ| % 4 ∈ {2, 3}`.
  *Dependencies*: Theorem 20.7.11 (external / CFSG).
- **[EXT / FWD] Corollary 20.8.2**: If a finite affine space `X` is not Thalesian, then
  `|X_×^∘| = 3` and `R_X = {0, 1}`.
  *Dependencies*: Theorem 20.8.1 (external / CFSG) and Corollary 38.6.2 (forward ref:
  `|X|_2 ≥ 7`).
-/
