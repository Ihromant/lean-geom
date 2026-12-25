import LeanGeom.Liner.Vectors.VectorAddition

/-!
# The Subparallelity of Vectors to Flats (Chapter 14, §14.6)

Formalization of §14.6 of *Liner Geometry*:
- Definition 14.6.1 (`VecSubparallelFlat`).
- Proposition 14.6.2 (`vecSubparallelFlat_iff_exists`).
- Proposition 14.6.3 (`VecSubparallelFlat.vecAdd`).
- Corollary 14.6.4 (`mem_flat_of_vecAdd_eq`).
- Theorem 14.6.5 (`InLineAffMonoid.map_vecAdd`, `IsLineAffinity.map_vecAdd`).
- Definition 14.6.6 (`VecSubparallel`, `VecParallel`).
- Corollary 14.6.7 (`vecSubparallel_iff_exists`, `vecParallel_iff_exists`).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-! ### Definition 14.6.1 & Proposition 14.6.2 -/

/-- Definition 14.6.1: A vector `v` is subparallel to a flat `A` if `line x y ∥s A` for every
pair `(x, y) ∈ v`. -/
def VecSubparallelFlat (v : Set (X × X)) (A : Set X) : Prop :=
  ∀ p ∈ v, IsSubparallel (line p.1 p.2) A

/-- Proposition 14.6.2: A vector `v` in an affine space `X` is subparallel to a flat `A`
iff there exists a pair `(x, y) ∈ v` with `line x y` subparallel to `A`. -/
theorem vecSubparallelFlat_iff_exists (hAffSp : IsAffineSpace X) {v : Set (X × X)}
    (hv : IsVector v) {A : Set X} (hA : IsFlat A) :
    VecSubparallelFlat v A ↔ ∃ p ∈ v, IsSubparallel (line p.1 p.2) A := by
  obtain ⟨a, b, rfl⟩ := hv
  constructor
  · intro h
    exact ⟨(a, b), mem_vec_self hAffSp a b, h (a, b) (mem_vec_self hAffSp a b)⟩
  · rintro ⟨⟨x, y⟩, hxy, hsub⟩ ⟨u, w⟩ huw
    have heq : vec u w = vec x y :=
      ((vec_eq_vec_iff hAffSp u w a b).mpr huw).trans
        ((vec_eq_vec_iff hAffSp x y a b).mpr hxy).symm
    have hpar : IsParallel (line u w) (line x y) := vec_eq_imp_isParallel hAffSp heq
    exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      (isFlat_line u w) (isFlat_line x y) hA hpar.1 hsub

/-! ### Proposition 14.6.3 & Corollary 14.6.4 -/

/-- Proposition 14.6.3: If functional vectors `u` and `v` are subparallel to a flat `A`,
then `vecAdd v u` is subparallel to `A`. -/
theorem VecSubparallelFlat.vecAdd (hAffSp : IsAffineSpace X) {A : Set X} (hA : IsFlat A)
    {u v : Set (X × X)} (hu : IsFunVector u) (hv : IsFunVector v)
    (huA : VecSubparallelFlat u A) (hvA : VecSubparallelFlat v A) :
    VecSubparallelFlat (vecAdd v u) A := by
  by_cases hAne : A.Nonempty
  · obtain ⟨x, hxA⟩ := hAne
    set y := funVecApply hv x
    set z := funVecApply hu y
    have hv_eq : vec x y = v := vec_funVecApply hAffSp hv x
    have hu_eq : vec y z = u := vec_funVecApply hAffSp hu y
    have hxy_sub : IsSubparallel (line x y) A := hvA (x, y) (funVecApply_mem hv x)
    have hyA : y ∈ A :=
      ((isSubparallel_iff_subset_of_inter_nonempty hA
        ⟨x, refl_left x y, hxA⟩).mp hxy_sub) (refl_right x y)
    have hyz_sub : IsSubparallel (line y z) A := huA (y, z) (funVecApply_mem hu y)
    have hzA : z ∈ A :=
      ((isSubparallel_iff_subset_of_inter_nonempty hA
        ⟨y, refl_left y z, hyA⟩).mp hyz_sub) (refl_right y z)
    have hxz_sub : IsSubparallel (line x z) A :=
      isSubparallel_of_subset (hA x hxA z hzA)
    have hsum : Liner.vecAdd v u = vec x z := by
      rw [← hv_eq, ← hu_eq]
      exact vecAdd_vec hAffSp (hv_eq.symm ▸ hv) (hu_eq.symm ▸ hu)
    rw [hsum]
    exact (vecSubparallelFlat_iff_exists hAffSp ⟨x, z, rfl⟩ hA).mpr
      ⟨(x, z), mem_vec_self hAffSp x z, hxz_sub⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    obtain ⟨x⟩ := hAffSp.nonempty
    have hv0 : v = zeroVec X := by
      have hsub := hvA (x, funVecApply hv x) (funVecApply_mem hv x)
      have hy : funVecApply hv x ∈ flatHull (insert x (∅ : Set X)) :=
        hsub x (refl_left x (funVecApply hv x)) (refl_right x (funVecApply hv x))
      have hsing : insert x (∅ : Set X) = {x} := by ext; simp
      rw [hsing, flatHull_singleton, Set.mem_singleton_iff] at hy
      rw [← vec_funVecApply hAffSp hv x, hy, ← zeroVec_eq_vec hAffSp x]
    rw [hv0, zero_vecAdd]
    exact huA

/-- Corollary 14.6.4: If `A` is a flat, `o, x, y ∈ A`, and `vec o x + vec o y = vec o z`
(with `vec o x, vec o y` functional), then `z ∈ A`. -/
theorem mem_flat_of_vecAdd_eq (hAffSp : IsAffineSpace X) {A : Set X} (hA : IsFlat A)
    {o x y z : X} (ho : o ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (hox : IsFunVector (vec o x)) (hoy : IsFunVector (vec o y))
    (hsum : vecAdd (vec o x) (vec o y) = vec o z) : z ∈ A := by
  have hoxA : VecSubparallelFlat (vec o x) A :=
    (vecSubparallelFlat_iff_exists hAffSp ⟨o, x, rfl⟩ hA).mpr
      ⟨(o, x), mem_vec_self hAffSp o x, isSubparallel_of_subset (hA o ho x hx)⟩
  have hoyA : VecSubparallelFlat (vec o y) A :=
    (vecSubparallelFlat_iff_exists hAffSp ⟨o, y, rfl⟩ hA).mpr
      ⟨(o, y), mem_vec_self hAffSp o y, isSubparallel_of_subset (hA o ho y hy)⟩
  have hozA : VecSubparallelFlat (vec o z) A := by
    rw [← hsum]
    exact hoyA.vecAdd hAffSp hA hoy hox hoxA
  have hsub := hozA (o, z) (mem_vec_self hAffSp o z)
  exact ((isSubparallel_iff_subset_of_inter_nonempty hA
    ⟨o, refl_left o z, ho⟩).mp hsub) (refl_right o z)

/-! ### Theorem 14.6.5 -/

/-- Helper: Theorem 14.6.5 for a single line projection. -/
private lemma isLineProj_map_vecAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {P : Set (X × X)} (hP : IsLineProj P) {o x y z o' x' y' z' : X}
    (ho : (o, o') ∈ P) (hx : (x, x') ∈ P) (hy : (y, y') ∈ P) (hz : (z, z') ∈ P)
    (hsum : vecAdd (vec o x) (vec o y) = vec o z) :
    vecAdd (vec o' x') (vec o' y') = vec o' z' := by
  have hall_fun : ∀ w : Set (X × X), IsVector w → IsFunVector w :=
    ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  have hfun : ∀ p q : X, IsFunVector (vec p q) := fun p q => hall_fun (vec p q) ⟨p, q, rfl⟩
  obtain ⟨d, hd⟩ := hP.1
  set L := dirLine z d
  have hL : IsLine L := dirLine_isLine z d
  have hL_flat : IsFlat L := isFlat_of_isLine hL
  have hzL : z ∈ L := mem_dirLine z d
  have hnot_par : ¬ IsParallel L (Prod.snd '' P) := by
    intro hpar
    have hsub_d : IsDirSubparallel d (Prod.snd '' P) :=
      (isDirSubparallel_iff_exists_isSubparallel hAffSp.isProaffine hAffSp.isRegular
        (isFlat_of_isLine hP.2.2)).mpr ⟨L, dirLine_mem z d, hpar.1⟩
    have hne : (dirProjRel (Prod.fst '' P) (Prod.snd '' P) d).Nonempty :=
      ⟨(z, z'), hd.2 ▸ hz⟩
    have hpfun : IsPartialFun (dirProjRel (Prod.fst '' P) (Prod.snd '' P) d) :=
      hd.2 ▸ hd.1
    exact not_isDirSubparallel_of_dirProjRel_isPartialFun (isFlat_of_isLine hP.2.2) hne hpfun hsub_d
  have hstep_sub : ∀ {a b : X}, (a, b) ∈ P →
      VecSubparallelFlat (vec a b) L ∧ VecSubparallelFlat (vec b a) L := by
    intro a b hab
    have hab' := hab
    rw [hd.2] at hab'
    have hsub_dir : line a b ⊆ dirLine a d :=
      isFlat_of_isLine (dirLine_isLine a d) a (mem_dirLine a d) b (hab'.2.2 ▸ mem_dirLine b d)
    have hpar_dir : IsParallel (dirLine a d) L := dirLine_isParallel a z d
    have hsub_ab : IsSubparallel (line a b) L :=
      isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_line a b) (isFlat_of_isLine (dirLine_isLine a d)) hL_flat
        (isSubparallel_of_subset hsub_dir) hpar_dir.1
    have hsub_ba : IsSubparallel (line b a) L := by rw [line_comm]; exact hsub_ab
    exact ⟨(vecSubparallelFlat_iff_exists hAffSp ⟨a, b, rfl⟩ hL_flat).mpr
        ⟨(a, b), mem_vec_self hAffSp a b, hsub_ab⟩,
      (vecSubparallelFlat_iff_exists hAffSp ⟨b, a, rfl⟩ hL_flat).mpr
        ⟨(b, a), mem_vec_self hAffSp b a, hsub_ba⟩⟩
  have hsum'_fun : IsFunVector (vecAdd (vec o' x') (vec o' y')) :=
    (hfun o' x').vecAdd hAffSp (hfun o' y')
  set z'' := funVecApply hsum'_fun o'
  have ho'z'' : vec o' z'' = vecAdd (vec o' x') (vec o' y') :=
    vec_funVecApply hAffSp hsum'_fun o'
  have hz''_rng : z'' ∈ Prod.snd '' P :=
    mem_flat_of_vecAdd_eq hAffSp (isFlat_of_isLine hP.2.2)
      ⟨(o, o'), ho, rfl⟩ ⟨(x, x'), hx, rfl⟩ ⟨(y, y'), hy, rfl⟩
      (hfun o' x') (hfun o' y') ho'z''.symm
  have hvec_z''z : vec z'' z = vecAdd (vec o o') (vecAdd (vec x' x) (vec y' y)) := by
    have h1 : vecAdd (vec o' z'') (vec z'' z) = vec o' z :=
      vecAdd_vec hAffSp (hfun o' z'') (hfun z'' z)
    have h2 : vecAdd (vec o' z'') (vecAdd (vec o o')
      (vecAdd (vec x' x) (vec y' y))) = vec o' z := by
      have hcomm : ∀ {u v : Set (X × X)}, IsVector u → IsVector v → vecAdd u v = vecAdd v u :=
        fun hu hv => vecAdd_comm_of_isThalesian hAffSp hTh hu hv
      have hox' : vecAdd (vec o' x') (vec x' x) = vec o' x :=
        vecAdd_vec hAffSp (hfun o' x') (hfun x' x)
      have hoy' : vecAdd (vec o' y') (vec y' y) = vec o' y :=
        vecAdd_vec hAffSp (hfun o' y') (hfun y' y)
      calc
        vecAdd (vec o' z'') (vecAdd (vec o o') (vecAdd (vec x' x) (vec y' y)))
            = vecAdd (vecAdd (vec o' x') (vec o' y'))
                (vecAdd (vec o o') (vecAdd (vec x' x) (vec y' y))) := by rw [ho'z'']
        _ = vecAdd (vec o o')
              (vecAdd (vecAdd (vec o' x') (vec o' y')) (vecAdd (vec x' x) (vec y' y))) := by
            rw [← vecAdd_assoc, hcomm (hsum'_fun.1) ⟨o, o', rfl⟩, vecAdd_assoc]
        _ = vecAdd (vec o o')
              (vecAdd (vecAdd (vec o' x') (vec x' x)) (vecAdd (vec o' y') (vec y' y))) := by
            congr 1
            rw [vecAdd_assoc, ← vecAdd_assoc (vec o' y') (vec x' x) (vec y' y),
              hcomm ⟨o', y', rfl⟩ ⟨x', x, rfl⟩, vecAdd_assoc, ← vecAdd_assoc]
        _ = vecAdd (vec o o') (vecAdd (vec o' x) (vec o' y)) := by rw [hox', hoy']
        _ = vecAdd (vecAdd (vec o o') (vec o' x)) (vec o' y) := (vecAdd_assoc _ _ _).symm
        _ = vecAdd (vec o x) (vec o' y) := by rw [vecAdd_vec hAffSp (hfun o o') (hfun o' x)]
        _ = vecAdd (vec o x) (vecAdd (vec o' o) (vec o y)) := by
            rw [← vecAdd_vec hAffSp (hfun o' o) (hfun o y)]
        _ = vecAdd (vec o' o) (vecAdd (vec o x) (vec o y)) := by
            rw [← vecAdd_assoc, hcomm ⟨o, x, rfl⟩ ⟨o', o, rfl⟩, vecAdd_assoc]
        _ = vecAdd (vec o' o) (vec o z) := by rw [hsum]
        _ = vec o' z := vecAdd_vec hAffSp (hfun o' o) (hfun o z)
    have h3 : vecAdd (vec z'' o') (vecAdd (vec o' z'') (vec z'' z)) =
        vecAdd (vec z'' o') (vecAdd (vec o' z'')
          (vecAdd (vec o o') (vecAdd (vec x' x) (vec y' y)))) := by
      rw [h1, h2]
    rw [← vecAdd_assoc, ← vecAdd_assoc, ← relInv_vec o' z'',
      neg_vecAdd hAffSp (hfun o' z''), zero_vecAdd, zero_vecAdd] at h3
    exact h3
  have hz''z_sub : VecSubparallelFlat (vec z'' z) L := by
    rw [hvec_z''z]
    have hxy_sub : VecSubparallelFlat (vecAdd (vec x' x) (vec y' y)) L :=
      (hstep_sub hy).2.vecAdd hAffSp hL_flat (hfun y' y) (hfun x' x) (hstep_sub hx).2
    exact hxy_sub.vecAdd hAffSp hL_flat ((hfun x' x).vecAdd hAffSp (hfun y' y))
      (hfun o o') (hstep_sub ho).1
  have hz''L : z'' ∈ L :=
    ((isSubparallel_iff_subset_of_inter_nonempty hL_flat
      ⟨z, refl_right z'' z, hzL⟩).mp (hz''z_sub (z'', z) (mem_vec_self hAffSp z'' z)))
      (refl_left z'' z)
  have hz'L : z' ∈ L :=
    ((isSubparallel_iff_subset_of_inter_nonempty hL_flat
      ⟨z, refl_right z' z, hzL⟩).mp ((hstep_sub hz).2 (z', z) (mem_vec_self hAffSp z' z)))
      (refl_left z' z)
  have hz'_eq : z' = z'' := by
    by_contra hne
    have h1 : line z' z'' = L := hL.line_eq hz'L hz''L hne
    have h2 : line z' z'' = Prod.snd '' P := hP.2.2.line_eq ⟨(z, z'), hz, rfl⟩ hz''_rng hne
    exact hnot_par (by rw [← h1, h2]; exact isParallel_refl _)
  rw [hz'_eq, ho'z'']

/-- Theorem 14.6.5 (monoid form): Every element of `InLineAffMonoid` in a Thalesian affine
space preserves vector addition. -/
theorem InLineAffMonoid.map_vecAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {F : Set (X × X)} (hF : InLineAffMonoid F) :
    ∀ {o x y z o' x' y' z' : X},
      (o, o') ∈ F → (x, x') ∈ F → (y, y') ∈ F → (z, z') ∈ F →
      vecAdd (vec o x) (vec o y) = vec o z →
      vecAdd (vec o' x') (vec o' y') = vec o' z' := by
  induction hF with
  | id =>
    intro o x y z o' x' y' z' ho hx hy hz hsum
    have ho' : o' = o := ho.2
    have hx' : x' = x := hx.2
    have hy' : y' = y := hy.2
    have hz' : z' = z := hz.2
    rw [ho', hx', hy', hz']
    exact hsum
  | of_lineProj hP =>
    intro o x y z o' x' y' z' ho hx hy hz hsum
    exact isLineProj_map_vecAdd hAffSp hTh hP ho hx hy hz hsum
  | comp _ _ ihF ihG =>
    intro o x y z o' x' y' z' ⟨o₁, ho₁, ho₂⟩ ⟨x₁, hx₁, hx₂⟩ ⟨y₁, hy₁, hy₂⟩ ⟨z₁, hz₁, hz₂⟩ hsum
    exact ihF ho₂ hx₂ hy₂ hz₂ (ihG ho₁ hx₁ hy₁ hz₁ hsum)

/-- Theorem 14.6.5: Line affinities in a Thalesian affine space preserve vector addition. -/
theorem IsLineAffinity.map_vecAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {F : Set (X × X)} (hF : IsLineAffinity F) {o x y z o' x' y' z' : X}
    (ho : (o, o') ∈ F) (hx : (x, x') ∈ F) (hy : (y, y') ∈ F) (hz : (z, z') ∈ F)
    (hsum : vecAdd (vec o x) (vec o y) = vec o z) :
    vecAdd (vec o' x') (vec o' y') = vec o' z' :=
  hF.2.2.2.map_vecAdd hAffSp hTh ho hx hy hz hsum

/-! ### Definition 14.6.6 & Corollary 14.6.7 -/

/-- Definition 14.6.6 (1): A vector `v` is subparallel to a vector `u` if `line p.1 p.2` is
subparallel to `line q.1 q.2` for all `p ∈ v` and `q ∈ u`. -/
def VecSubparallel (v u : Set (X × X)) : Prop :=
  ∀ p ∈ v, ∀ q ∈ u, IsSubparallel (line p.1 p.2) (line q.1 q.2)

/-- Definition 14.6.6 (2): A vector `v` is parallel to a vector `u` if `line p.1 p.2` is
parallel to `line q.1 q.2` for all `p ∈ v` and `q ∈ u`. -/
def VecParallel (v u : Set (X × X)) : Prop :=
  ∀ p ∈ v, ∀ q ∈ u, IsParallel (line p.1 p.2) (line q.1 q.2)

/-- Corollary 14.6.7 (1): `VecSubparallel v u` iff `IsSubparallel (line p.1 p.2) (line q.1 q.2)`
for some `p ∈ v` and `q ∈ u`. -/
theorem vecSubparallel_iff_exists (hAffSp : IsAffineSpace X) {v u : Set (X × X)}
    (hv : IsVector v) (hu : IsVector u) :
    VecSubparallel v u ↔ ∃ p ∈ v, ∃ q ∈ u, IsSubparallel (line p.1 p.2) (line q.1 q.2) := by
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨c, d, rfl⟩ := hu
  constructor
  · intro h
    exact ⟨(a, b), mem_vec_self hAffSp a b, (c, d), mem_vec_self hAffSp c d,
      h (a, b) (mem_vec_self hAffSp a b) (c, d) (mem_vec_self hAffSp c d)⟩
  · rintro ⟨⟨x, y⟩, hxy, ⟨w, z⟩, hwz, hsub⟩ ⟨p, q⟩ hpq ⟨r, s⟩ hrs
    have h1 : IsParallel (line p q) (line x y) :=
      vec_eq_imp_isParallel hAffSp (((vec_eq_vec_iff hAffSp p q a b).mpr hpq).trans
        ((vec_eq_vec_iff hAffSp x y a b).mpr hxy).symm)
    have h2 : IsParallel (line w z) (line r s) :=
      vec_eq_imp_isParallel hAffSp (((vec_eq_vec_iff hAffSp w z c d).mpr hwz).trans
        ((vec_eq_vec_iff hAffSp r s c d).mpr hrs).symm)
    exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      (isFlat_line p q) (isFlat_line w z) (isFlat_line r s)
      (isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_line p q) (isFlat_line x y) (isFlat_line w z) h1.1 hsub) h2.1

/-- Corollary 14.6.7 (2): `VecParallel v u` iff `IsParallel (line p.1 p.2) (line q.1 q.2)`
for some `p ∈ v` and `q ∈ u`. -/
theorem vecParallel_iff_exists (hAffSp : IsAffineSpace X) {v u : Set (X × X)}
    (hv : IsVector v) (hu : IsVector u) :
    VecParallel v u ↔ ∃ p ∈ v, ∃ q ∈ u, IsParallel (line p.1 p.2) (line q.1 q.2) := by
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨c, d, rfl⟩ := hu
  constructor
  · intro h
    exact ⟨(a, b), mem_vec_self hAffSp a b, (c, d), mem_vec_self hAffSp c d,
      h (a, b) (mem_vec_self hAffSp a b) (c, d) (mem_vec_self hAffSp c d)⟩
  · rintro ⟨⟨x, y⟩, hxy, ⟨w, z⟩, hwz, hpar⟩ ⟨p, q⟩ hpq ⟨r, s⟩ hrs
    have h1 : IsParallel (line p q) (line x y) :=
      vec_eq_imp_isParallel hAffSp (((vec_eq_vec_iff hAffSp p q a b).mpr hpq).trans
        ((vec_eq_vec_iff hAffSp x y a b).mpr hxy).symm)
    have h2 : IsParallel (line w z) (line r s) :=
      vec_eq_imp_isParallel hAffSp (((vec_eq_vec_iff hAffSp w z c d).mpr hwz).trans
        ((vec_eq_vec_iff hAffSp r s c d).mpr hrs).symm)
    exact isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      (isFlat_line p q) (isFlat_line w z) (isFlat_line r s)
      (isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_line p q) (isFlat_line x y) (isFlat_line w z) h1 hpar) h2

end Liner
