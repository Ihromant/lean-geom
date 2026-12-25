import LeanGeom.Liner.Vectors.FunVectorsTranslations

/-!
# The Addition of Functional Vectors (Chapter 14, §14.5)

Formalization of §14.5 of *Liner Geometry*:
- Theorem 14.5.1 (`vecAdd`, `IsFunVector.vecAdd`, `vecAdd_vec`, `vecAdd_unique`,
  `vecAdd_assoc`, `vecAdd_zero`, `zero_vecAdd`, `vecAdd_neg`, `neg_vecAdd`, `vecAdd_comm`).
- Corollary 14.5.2 (`vecAdd_comm_of_isThalesian`).
- Corollary 14.5.3 (`vec_eq_swap_of_isThalesian`).
- Corollary 14.5.4 (`funVecApply_vec`, `funVecApply_zeroVec`, `funVecApply_vecAdd`).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-! ### Theorem 14.5.1 -/

/-- Addition of functional vectors: `vecAdd u v = relComp v u` (`v ∘ u`). -/
def vecAdd (u v : Set (X × X)) : Set (X × X) :=
  relComp v u

/-- Helper: the graph of a product of automorphisms is the relational
composition of their graphs. -/
lemma funGraph_mul (T₁ T₂ : LinerEquiv X X) :
    funGraph (T₂ * T₁) = relComp (funGraph T₂) (funGraph T₁) := by
  ext ⟨x, z⟩
  constructor
  · intro h
    exact ⟨T₁ x, rfl, h⟩
  · rintro ⟨y, hy, hz⟩
    change z = T₂ (T₁ x)
    have hy' : y = T₁ x := hy
    have hz' : z = T₂ y := hz
    rw [hz', hy']

/-- Helper: the graph of the identity automorphism is `zeroVec X`. -/
lemma funGraph_one : funGraph (1 : LinerEquiv X X) = zeroVec X := by
  ext ⟨x, y⟩
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Helper: the graph of the inverse of an automorphism is `relInv (funGraph T)`. -/
lemma funGraph_inv (T : LinerEquiv X X) :
    funGraph (T⁻¹ : LinerEquiv X X) = relInv (funGraph T) := by
  ext ⟨x, y⟩
  constructor
  · intro h
    change x = T y
    have h' : y = T.symm x := h
    rw [h', T.apply_symm_apply]
  · intro h
    change y = T.symm x
    have h' : x = T y := h
    rw [h']
    exact (T.toEquiv.symm_apply_apply y).symm

/-- The sum of two functional vectors is a functional vector. -/
theorem IsFunVector.vecAdd (hAffSp : IsAffineSpace X) {u v : Set (X × X)}
    (hu : IsFunVector u) (hv : IsFunVector v) : IsFunVector (vecAdd u v) := by
  obtain ⟨T₁, hT₁, hG₁⟩ := hu.exists_isTranslation hAffSp
  obtain ⟨T₂, hT₂, hG₂⟩ := hv.exists_isTranslation hAffSp
  have hT : IsTranslation (T₂ * T₁) :=
    (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hT₂ hT₁
  have hG : funGraph (T₂ * T₁) = Liner.vecAdd u v := by
    rw [funGraph_mul, hG₁, hG₂]; rfl
  rw [← hG]
  exact hT.funGraph_isFunVector hAffSp

/-- Theorem 14.5.1 (Chasles' relation): `vecAdd (vec x y) (vec y z) = vec x z` whenever
`vec x y` and `vec y z` are functional vectors. -/
theorem vecAdd_vec (hAffSp : IsAffineSpace X) {x y z : X}
    (hxy : IsFunVector (vec x y)) (hyz : IsFunVector (vec y z)) :
    vecAdd (vec x y) (vec y z) = vec x z := by
  have hsum : IsFunVector (vecAdd (vec x y) (vec y z)) := hxy.vecAdd hAffSp hyz
  have hmem : (x, z) ∈ vecAdd (vec x y) (vec y z) :=
    ⟨y, mem_vec_self hAffSp x y, mem_vec_self hAffSp y z⟩
  have hxz_fun : IsFunVector (vec x z) := by
    have heq : vec x z = vecAdd (vec x y) (vec y z) := by
      obtain ⟨a, b, hab⟩ := hsum.1
      rw [hab] at hmem ⊢
      exact (vec_eq_vec_iff hAffSp x z a b).mpr hmem
    rw [heq]; exact hsum
  exact funVector_eval_injective hAffSp x hsum hxz_fun hmem (mem_vec_self hAffSp x z)

/-- Theorem 14.5.1 (uniqueness): `vecAdd` is the unique binary operation on functional vectors
satisfying `vec x y ⊕ vec y z = vec x z`. -/
theorem vecAdd_unique (hAffSp : IsAffineSpace X) (op : Set (X × X) → Set (X × X) → Set (X × X))
    (hop_vec : ∀ x y z : X, IsFunVector (vec x y) → IsFunVector (vec y z) →
      op (vec x y) (vec y z) = vec x z)
    {u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v) :
    op u v = vecAdd u v := by
  obtain ⟨x⟩ := hAffSp.nonempty
  set y := funVecApply hu x
  set z := funVecApply hv y
  have hu_eq : vec x y = u := vec_funVecApply hAffSp hu x
  have hv_eq : vec y z = v := vec_funVecApply hAffSp hv y
  have hxy : IsFunVector (vec x y) := hu_eq.symm ▸ hu
  have hyz : IsFunVector (vec y z) := hv_eq.symm ▸ hv
  rw [← hu_eq, ← hv_eq, hop_vec x y z hxy hyz, vecAdd_vec hAffSp hxy hyz]

omit [Liner X] in
/-- Theorem 14.5.1 (2): Associativity of vector addition. -/
theorem vecAdd_assoc (u v w : Set (X × X)) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) :=
  (relComp_assoc w v u).symm

/-- Theorem 14.5.1 (3a): Right identity `u + 0 = u`. -/
theorem vecAdd_zero (u : Set (X × X)) : vecAdd u (zeroVec X) = u := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hxz, hzy⟩
    have hzy' : z = y := hzy
    rw [← hzy']; exact hxz
  · intro hxy
    exact ⟨y, hxy, rfl⟩

/-- Theorem 14.5.1 (3b): Left identity `0 + u = u`. -/
theorem zero_vecAdd (u : Set (X × X)) : vecAdd (zeroVec X) u = u := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, hxz, hzy⟩
    have hxz' : x = z := hxz
    rw [hxz']; exact hzy
  · intro hxy
    exact ⟨x, rfl, hxy⟩

/-- Theorem 14.5.1 (4a): Right inverse `u + (-u) = 0`. -/
theorem vecAdd_neg (hAffSp : IsAffineSpace X) {u : Set (X × X)} (hu : IsFunVector u) :
    vecAdd u (relInv u) = zeroVec X := by
  obtain ⟨T, _, hG⟩ := hu.exists_isTranslation hAffSp
  rw [← hG, ← funGraph_inv, vecAdd, ← funGraph_mul, inv_mul_cancel, funGraph_one]

/-- Theorem 14.5.1 (4b): Left inverse `(-u) + u = 0`. -/
theorem neg_vecAdd (hAffSp : IsAffineSpace X) {u : Set (X × X)} (hu : IsFunVector u) :
    vecAdd (relInv u) u = zeroVec X := by
  obtain ⟨T, _, hG⟩ := hu.exists_isTranslation hAffSp
  rw [← hG, ← funGraph_inv, vecAdd, ← funGraph_mul, mul_inv_cancel, funGraph_one]

/-- Theorem 14.5.1 (commutativity): If the orbit of functional vectors at some `o : X` has
rank `≠ 2`, then addition of functional vectors is commutative. -/
theorem vecAdd_comm (hAffSp : IsAffineSpace X) {o : X}
    (hrk : rank {y : X | ∃ v : Set (X × X), IsFunVector v ∧ (o, y) ∈ v} ≠ 2)
    {u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v) :
    vecAdd u v = vecAdd v u := by
  have horb_eq : {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} =
      {y : X | ∃ w : Set (X × X), IsFunVector w ∧ (o, y) ∈ w} := by
    ext y
    constructor
    · rintro ⟨T, hT, hTo⟩
      exact ⟨funGraph T, hT.funGraph_isFunVector hAffSp, hTo.symm⟩
    · rintro ⟨w, hw, hoy⟩
      obtain ⟨T, hT, hG⟩ := hw.exists_isTranslation hAffSp
      rw [← hG] at hoy
      exact ⟨T, hT, hoy.symm⟩
  have hrk' : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2 := by
    rw [horb_eq]; exact hrk
  obtain ⟨T₁, hT₁, hG₁⟩ := hu.exists_isTranslation hAffSp
  obtain ⟨T₂, hT₂, hG₂⟩ := hv.exists_isTranslation hAffSp
  have hcomm : T₂ * T₁ = T₁ * T₂ :=
    traSubgroup_comm hAffSp.isProaffine hAffSp.isRegular hrk' hT₂ hT₁
  rw [← hG₁, ← hG₂, vecAdd, vecAdd, ← funGraph_mul, ← funGraph_mul, hcomm]

/-! ### Corollaries 14.5.2, 14.5.3, 14.5.4 -/

/-- Corollary 14.5.2: In a Thalesian affine space, vector addition is commutative on all
vectors. -/
theorem vecAdd_comm_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {u v : Set (X × X)} (hu : IsVector u) (hv : IsVector v) :
    vecAdd u v = vecAdd v u := by
  have hTr : IsTranslationLiner X :=
    (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine hAffSp.isRegular).mp hTh
  have hall : ∀ w : Set (X × X), IsVector w → IsFunVector w :=
    ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  have hu_fun : IsFunVector u := hall u hu
  have hv_fun : IsFunVector v := hall v hv
  obtain ⟨T₁, hT₁, hG₁⟩ := hu_fun.exists_isTranslation hAffSp
  obtain ⟨T₂, hT₂, hG₂⟩ := hv_fun.exists_isTranslation hAffSp
  have hcomm : T₂ * T₁ = T₁ * T₂ :=
    isTranslationLiner_traSubgroup_comm hTr hAffSp.isProaffine hAffSp.isRegular
      hAffSp.three_le_rank hT₂ hT₁
  rw [← hG₁, ← hG₂, vecAdd, vecAdd, ← funGraph_mul, ← funGraph_mul, hcomm]

/-- Corollary 14.5.3: In a Thalesian affine space, if `vec a b = vec x y`, then
`vec a x = vec b y`. -/
theorem vec_eq_swap_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {a b x y : X} (heq : vec a b = vec x y) : vec a x = vec b y := by
  have hall : ∀ w : Set (X × X), IsVector w → IsFunVector w :=
    ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  have hfun : ∀ p q : X, IsFunVector (vec p q) := fun p q => hall (vec p q) ⟨p, q, rfl⟩
  have hba_yx : vec b a = vec y x := by
    rw [← relInv_vec a b, ← relInv_vec x y, heq]
  calc
    vec a x = vecAdd (vec a y) (vec y x) := (vecAdd_vec hAffSp (hfun a y) (hfun y x)).symm
    _ = vecAdd (vec a y) (vec b a) := by rw [hba_yx]
    _ = vecAdd (vec b a) (vec a y) :=
      vecAdd_comm_of_isThalesian hAffSp hTh ⟨a, y, rfl⟩ ⟨b, a, rfl⟩
    _ = vec b y := vecAdd_vec hAffSp (hfun b a) (hfun a y)

/-- Corollary 14.5.4 (1): `x + vec x y = y` when `vec x y` is a functional vector. -/
theorem funVecApply_vec (hAffSp : IsAffineSpace X) {x y : X} (hxy : IsFunVector (vec x y)) :
    funVecApply hxy x = y :=
  ((mem_funVector_iff hxy).mp (mem_vec_self hAffSp x y)).symm

/-- Corollary 14.5.4 (2): `x + 0 = x`. -/
theorem funVecApply_zeroVec (hAffSp : IsAffineSpace X) (x : X) :
    funVecApply (zeroVec_isFunVector hAffSp) x = x :=
  ((mem_funVector_iff (zeroVec_isFunVector hAffSp)).mp rfl).symm

/-- Corollary 14.5.4 (3): `x + (u + v) = (x + u) + v`. -/
theorem funVecApply_vecAdd (hAffSp : IsAffineSpace X) {u v : Set (X × X)}
    (hu : IsFunVector u) (hv : IsFunVector v) (x : X) :
    funVecApply (hu.vecAdd hAffSp hv) x = funVecApply hv (funVecApply hu x) := by
  have hmem : (x, funVecApply hv (funVecApply hu x)) ∈ vecAdd u v :=
    ⟨funVecApply hu x, funVecApply_mem hu x, funVecApply_mem hv (funVecApply hu x)⟩
  exact ((mem_funVector_iff (hu.vecAdd hAffSp hv)).mp hmem).symm

/-! ### Bundled Group Structure on Functional Vectors (Theorems 14.4.1 & 14.5.1) -/

/-- The subtype of functional vectors `X⃗` in a liner `X`. -/
abbrev FunVector (X : Type u) [Liner X] :=
  {v : Set (X × X) // IsFunVector v}

/-- **Theorem 14.5.1 (bundled).** Group structure on functional vectors `(X⃗, +)`. -/
@[instance_reducible]
noncomputable def funVectorGroup (hAffSp : IsAffineSpace X) : Group (FunVector X) where
  mul u v := ⟨vecAdd u.1 v.1, u.2.vecAdd hAffSp v.2⟩
  mul_assoc a b c := Subtype.ext (vecAdd_assoc a.1 b.1 c.1)
  one := ⟨zeroVec X, zeroVec_isFunVector hAffSp⟩
  one_mul a := Subtype.ext (zero_vecAdd a.1)
  mul_one a := Subtype.ext (vecAdd_zero a.1)
  inv a := ⟨relInv a.1, a.2.relInv hAffSp⟩
  inv_mul_cancel a := Subtype.ext (neg_vecAdd hAffSp a.2)

/-- **Theorem 14.4.1 / Corollary 14.5.2 (bundled).** Group isomorphism `Tra(X) ≃* X⃗` in a
Thalesian affine space. -/
noncomputable def traEquivFunVector (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    letI := funVectorGroup hAffSp
    traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank ≃* FunVector X := by
  letI := funVectorGroup hAffSp
  let f : traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank →* FunVector X :=
    ⟨⟨fun T => ⟨funGraph T.1, T.2.funGraph_isFunVector hAffSp⟩,
      Subtype.ext funGraph_one⟩, fun T₁ T₂ => Subtype.ext (by
        change funGraph (T₁.1 * T₂.1) = vecAdd (funGraph T₁.1) (funGraph T₂.1)
        rw [funGraph_mul]
        exact vecAdd_comm_of_isThalesian hAffSp hTh
          (T₂.2.funGraph_isFunVector hAffSp).1 (T₁.2.funGraph_isFunVector hAffSp).1)⟩
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro T₁ T₂ h
    apply Subtype.ext
    apply LinerEquiv.ext
    intro x
    have hG : funGraph T₁.1 = funGraph T₂.1 := congr_arg Subtype.val h
    have hmem : (x, T₁.1 x) ∈ funGraph T₂.1 := by rw [← hG]; rfl
    exact hmem
  · intro v
    obtain ⟨T, hT, hgraph⟩ := v.2.exists_isTranslation hAffSp
    exact ⟨⟨T, hT⟩, Subtype.ext hgraph⟩

end Liner
