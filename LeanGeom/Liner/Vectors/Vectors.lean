import LeanGeom.Liner.Vectors.ThalesianPairs

/-!
# Vectors and Functional Vectors (Chapter 14, §14.3)

Formalization of §14.3 of *Liner Geometry*:
- Definition 14.3.1 (`vec`, `IsVector`, `vectorSet`).
- Definition 14.3.2 (`IsFunVector`, `funVectorSet`).
- Proposition 14.3.3 (`isFunVector_tfae`).
- Corollary 14.3.4 (`isThalesian_vectors_tfae`).
- Zero vector (`zeroVec`) and opposite vector (`relInv`).
- Proposition 14.3.6 (`vec_eq_imp_isParallel`, `funVector_vec_eq_imp_isParallel_ends`).
- Proposition 14.3.7 (`vec_eq_of_isParallel_of_disjoint`).
- Remark 14.3.8 (`radiusVec_surjective`, `funVector_eval_injective`).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-! ### Definitions 14.3.1 & 14.3.2 -/

/-- Definition 14.3.1: The vector determined by a pair `(x, y)` is its translation equivalence
class `vec x y = {(u, v) | TraEquiv u v x y}`. -/
def vec (x y : X) : Set (X × X) :=
  {p : X × X | TraEquiv p.1 p.2 x y}

/-- A relation `v : Set (X × X)` is a vector if `v = vec x y` for some `x, y : X`. -/
def IsVector (v : Set (X × X)) : Prop :=
  ∃ x y : X, v = vec x y

/-- Definition 14.3.1: The set `X_#^2` of all vectors in `X`. -/
def vectorSet (X : Type u) [Liner X] : Set (Set (X × X)) :=
  {v | IsVector v}

/-- Definition 14.3.2: A vector `v` is a functional vector (funvector) if for every `x : X`
there exists a unique `y : X` with `(x, y) ∈ v`. -/
def IsFunVector (v : Set (X × X)) : Prop :=
  IsVector v ∧ ∀ x : X, ∃! y : X, (x, y) ∈ v

/-- Definition 14.3.2: The set of all functional vectors in `X`. -/
def funVectorSet (X : Type u) [Liner X] : Set (Set (X × X)) :=
  {v | IsFunVector v}

/-- Helper: `(x, y) ∈ vec x y` in an affine space. -/
lemma mem_vec_self (hAffSp : IsAffineSpace X) (x y : X) : (x, y) ∈ vec x y :=
  TraEquiv.refl hAffSp x y

/-- Helper: `vec a b = vec x y ↔ TraEquiv a b x y`. -/
lemma vec_eq_vec_iff (hAffSp : IsAffineSpace X) (a b x y : X) :
    vec a b = vec x y ↔ TraEquiv a b x y := by
  constructor
  · intro heq
    have hmem : (a, b) ∈ vec x y := by rw [← heq]; exact mem_vec_self hAffSp a b
    exact hmem
  · intro htr
    ext ⟨u, v⟩
    exact ⟨fun h => h.trans hAffSp htr, fun h => h.trans hAffSp (htr.symm hAffSp)⟩

/-- Helper: `vec x y` is a functional vector iff `(x, y)` is a Thalesian pair. -/
lemma isFunVector_vec_iff (x y : X) : IsFunVector (vec x y) ↔ IsThalesianPair x y :=
  ⟨fun h => h.2, fun h => ⟨⟨x, y, rfl⟩, h⟩⟩

/-- Helper: an affine space is nonempty. -/
lemma IsAffineSpace.nonempty (hAffSp : IsAffineSpace X) : Nonempty X := by
  obtain ⟨L, hL, _, _⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  obtain ⟨x, _, _⟩ := hL.exists_two_ne
  exact ⟨x⟩

/-! ### Proposition 14.3.3 & Corollary 14.3.4 -/

/-- Proposition 14.3.3: For a vector `v`, `v` is functional iff every pair in `v` is Thalesian
iff some pair in `v` is Thalesian. -/
theorem isFunVector_tfae (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsVector v) :
    List.TFAE [
      IsFunVector v,
      ∀ p ∈ v, IsThalesianPair p.1 p.2,
      ∃ p ∈ v, IsThalesianPair p.1 p.2
    ] := by
  obtain ⟨x, y, rfl⟩ := hv
  tfae_have 1 → 2 := by
    intro hfun ⟨a, b⟩ hab
    exact IsThalesianPair.of_traEquiv hAffSp (TraEquiv.symm hAffSp hab) hfun.2
  tfae_have 2 → 3 := fun hall =>
    ⟨(x, y), mem_vec_self hAffSp x y, hall (x, y) (mem_vec_self hAffSp x y)⟩
  tfae_have 3 → 1 := by
    rintro ⟨⟨a, b⟩, hab, hTh⟩
    exact (isFunVector_vec_iff x y).mpr (hTh.of_traEquiv hAffSp hab)
  tfae_finish

/-- Corollary 14.3.4: Characterization of Thalesian affine spaces in terms of functional
vectors. -/
theorem isThalesian_vectors_tfae (hAffSp : IsAffineSpace X) :
    List.TFAE [
      IsThalesian X,
      ∀ v : Set (X × X), IsVector v → IsFunVector v,
      funVectorSet X = vectorSet X,
      ∀ (x : X) (v : Set (X × X)), IsVector v → ∃! y : X, v = vec x y
    ] := by
  tfae_have 1 → 2 := by
    rintro hTh v ⟨x, y, rfl⟩
    exact (isFunVector_vec_iff x y).mpr ((isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh x y)
  tfae_have 2 → 3 := by
    intro hall
    ext v
    exact ⟨fun h => h.1, fun h => hall v h⟩
  tfae_have 3 → 4 := by
    intro heq x v hv
    have hfun : IsFunVector v := by
      have : v ∈ funVectorSet X := by rw [heq]; exact hv
      exact this
    obtain ⟨y, hy, huniq⟩ := hfun.2 x
    obtain ⟨a, b, rfl⟩ := hv
    refine ⟨y, ((vec_eq_vec_iff hAffSp x y a b).mpr hy).symm, fun y' hy' => ?_⟩
    exact huniq y' ((vec_eq_vec_iff hAffSp x y' a b).mp hy'.symm)
  tfae_have 4 → 1 := by
    intro hall
    rw [isThalesian_iff_forall_isThalesianPair hAffSp]
    intro x y a
    obtain ⟨b, hb, huniq⟩ := hall a (vec x y) ⟨x, y, rfl⟩
    refine ⟨b, (vec_eq_vec_iff hAffSp a b x y).mp hb.symm, fun b' hb' => ?_⟩
    exact huniq b' ((vec_eq_vec_iff hAffSp a b' x y).mpr hb').symm
  tfae_finish

/-! ### Zero vector and opposite vector -/

/-- The zero vector `0 = {(x, x) | x : X}`. -/
def zeroVec (X : Type u) [Liner X] : Set (X × X) :=
  {p : X × X | p.1 = p.2}

/-- The zero vector equals `vec x x` for every `x : X`. -/
lemma zeroVec_eq_vec (hAffSp : IsAffineSpace X) (x : X) : zeroVec X = vec x x := by
  ext ⟨u, v⟩
  constructor
  · intro h
    have huv : u = v := h
    subst huv
    exact TraEquiv.diag hAffSp u x
  · intro h
    exact (h.symm hAffSp).eq_of_eq rfl

/-- The zero vector is a functional vector. -/
lemma zeroVec_isFunVector (hAffSp : IsAffineSpace X) : IsFunVector (zeroVec X) := by
  obtain ⟨x⟩ := hAffSp.nonempty
  rw [zeroVec_eq_vec hAffSp x]
  exact (isFunVector_vec_iff x x).mpr (isThalesianPair_self hAffSp x)

/-- The opposite of `vec x y` is `vec y x`. -/
lemma relInv_vec (x y : X) : relInv (vec x y) = vec y x := by
  ext ⟨u, v⟩
  exact ⟨fun h => h.swap, fun h => h.swap⟩

/-- The opposite of a vector is a vector. -/
lemma IsVector.relInv {v : Set (X × X)} (hv : IsVector v) : IsVector (relInv v) := by
  obtain ⟨x, y, rfl⟩ := hv
  exact ⟨y, x, relInv_vec x y⟩

/-- The opposite of a functional vector is a functional vector (by Proposition 14.2.6). -/
lemma IsFunVector.relInv (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsFunVector v) :
    IsFunVector (relInv v) := by
  obtain ⟨⟨x, y, rfl⟩, hTh⟩ := hv
  rw [relInv_vec]
  exact (isFunVector_vec_iff y x).mpr (IsThalesianPair.swap hAffSp hTh)

/-- The opposite of the zero vector is the zero vector. -/
lemma relInv_zeroVec : relInv (zeroVec X) = zeroVec X := by
  ext ⟨u, v⟩
  exact ⟨fun h => h.symm, fun h => h.symm⟩

omit [Liner X] in
/-- Taking the opposite vector is involutive. -/
lemma relInv_relInv (v : Set (X × X)) : relInv (relInv v) = v := by
  ext ⟨u, v⟩
  rfl

/-! ### Propositions 14.3.6 & 14.3.7 -/

/-- Proposition 14.3.6 (1): If `vec x y = vec u v`, then `line x y ∥ line u v`. -/
theorem vec_eq_imp_isParallel (hAffSp : IsAffineSpace X) {x y u v : X}
    (heq : vec x y = vec u v) : IsParallel (line x y) (line u v) := by
  have htr : TraEquiv x y u v := (vec_eq_vec_iff hAffSp x y u v).mp heq
  by_cases hxy : x = y
  · have huv : u = v := htr.eq_of_eq hxy
    subst hxy; subst huv
    rw [line_self, line_self]
    exact isParallel_singleton x u
  · have huv : u ≠ v := fun h => hxy ((htr.symm hAffSp).eq_of_eq h)
    obtain ⟨T, hT, hxu, hyv⟩ := htr
    have hdom : Prod.fst '' T = line x y :=
      (hT.2.1.line_eq ⟨(x, u), hxu, rfl⟩ ⟨(y, v), hyv, rfl⟩ hxy).symm
    have hrng : Prod.snd '' T = line u v :=
      (hT.2.2.1.line_eq ⟨(x, u), hxu, rfl⟩ ⟨(y, v), hyv, rfl⟩ huv).symm
    rw [← hdom, ← hrng]
    exact hT.isParallel_dom_rng hAffSp

/-- Proposition 14.3.6 (2): If `vec x y = vec u v` is a functional vector, then
`line x u ∥ line y v`. -/
theorem funVector_vec_eq_imp_isParallel_ends (hAffSp : IsAffineSpace X) {x y u v : X}
    (heq : vec x y = vec u v) (hfun : IsFunVector (vec x y)) :
    IsParallel (line x u) (line y v) := by
  have htr : TraEquiv x y u v := (vec_eq_vec_iff hAffSp x y u v).mp heq
  by_cases hxy : x = y
  · have huv : u = v := htr.eq_of_eq hxy
    subst hxy; subst huv
    exact isParallel_refl (line x u)
  · have huv : u ≠ v := fun h => hxy ((htr.symm hAffSp).eq_of_eq h)
    by_cases hxu : x = u
    · subst hxu
      have hyv : y = v := by
        obtain ⟨w, _, huniq⟩ := hfun.2 x
        exact (huniq y (mem_vec_self hAffSp x y)).trans (huniq v (htr.symm hAffSp)).symm
      subst hyv
      rw [line_self, line_self]
      exact isParallel_singleton x y
    · have hyv : y ≠ v := by
        intro h
        subst h
        have hsw := (isFunVector_vec_iff x y).mp hfun |>.swap hAffSp
        obtain ⟨w, _, huniq⟩ := hsw y
        have h1 : TraEquiv y x y x := TraEquiv.refl hAffSp y x
        have h2 : TraEquiv y u y x := (htr.symm hAffSp).swap
        exact hxu ((huniq x h1).trans (huniq u h2).symm)
      by_cases hline : line x y = line u v
      · have h1 : line x u = line x y :=
          line_eq_of_mem (refl_left x y) (by rw [hline]; exact refl_left u v) hxu
        have h2 : line y v = line x y :=
          line_eq_of_mem (refl_right x y) (by rw [hline]; exact refl_right u v) hyv
        rw [h1, h2]
        exact isParallel_refl (line x y)
      · have hpar_xy : IsParallel (line x y) (line u v) := vec_eq_imp_isParallel hAffSp heq
        have hu_not : u ∉ line x y := by
          intro huL
          exact hline ((isParallel_iff_eq_of_inter_nonempty (isFlat_line x y)
            (isFlat_line u v) ⟨u, huL, refl_left u v⟩).mp hpar_xy)
        obtain ⟨S, ⟨hS, hSdom, hxu_S⟩, _⟩ :=
          existsUnique_lineShift_of_not_mem hAffSp ⟨x, y, hxy, rfl⟩ (refl_left x y) hu_not
        have hy_dom : y ∈ Prod.fst '' S := by rw [hSdom]; exact refl_right x y
        obtain ⟨⟨y', w⟩, hy'w, hy'eq⟩ := hy_dom
        have hy' : y' = y := hy'eq
        subst hy'
        have htr_uw : TraEquiv u w x y' :=
          TraEquiv.symm hAffSp ⟨S, hS.isLineTranslation hAffSp, hxu_S, hy'w⟩
        have hvw : v = w := by
          obtain ⟨z, _, huniq⟩ := hfun.2 u
          exact (huniq v (htr.symm hAffSp)).trans (huniq w htr_uw).symm
        rw [← hvw] at hy'w
        have hSdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
          by_contra hne
          have hseq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS.1.2.1)
            (isFlat_of_isLine hS.1.2.2) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2
          exact hu_not (by rw [← hSdom, hseq]; exact ⟨(x, u), hxu_S, rfl⟩)
        obtain ⟨d, hd⟩ := hS.1.1
        rw [hd.2] at hxu_S hy'w
        have h1 : line x u = dirLine x d :=
          (dirLine_isLine x d).line_eq (mem_dirLine x d) (hxu_S.2.2 ▸ mem_dirLine u d) hxu
        have h2 : line y' v = dirLine y' d :=
          (dirLine_isLine y' d).line_eq (mem_dirLine y' d) (hy'w.2.2 ▸ mem_dirLine v d) hyv
        rw [h1, h2]
        exact dirLine_isParallel x y' d

/-- Proposition 14.3.7: If `line p u ∥ line q v` and `line p q ∩ line u v = ∅`, then
`vec p q = vec u v`. -/
theorem vec_eq_of_isParallel_of_disjoint (hAffSp : IsAffineSpace X) {p q u v : X}
    (hpar : IsParallel (line p u) (line q v)) (hdisj : line p q ∩ line u v = ∅) :
    vec p q = vec u v := by
  rw [vec_eq_vec_iff hAffSp, traEquiv_iff_traChain hAffSp]
  refine ⟨1, fun i => if i = 0 then p else u, fun i => if i = 0 then q else v,
    rfl, rfl, rfl, rfl, fun i hi hle => ?_⟩
  have hi1 : i = 1 := by omega
  subst hi1
  exact ⟨hpar, hdisj⟩

/-! ### Remark 14.3.8 -/

/-- Remark 14.3.8 (1): For any origin `o : X`, a functional vector is uniquely determined
by the image of `o`. -/
theorem funVector_eval_injective (hAffSp : IsAffineSpace X) (o : X) {v w : Set (X × X)}
    (hv : IsFunVector v) (hw : IsFunVector w) {x : X} (hvx : (o, x) ∈ v) (hwx : (o, x) ∈ w) :
    v = w := by
  obtain ⟨a, b, rfl⟩ := hv.1
  obtain ⟨c, d, rfl⟩ := hw.1
  have h1 : vec o x = vec a b := (vec_eq_vec_iff hAffSp o x a b).mpr hvx
  have h2 : vec o x = vec c d := (vec_eq_vec_iff hAffSp o x c d).mpr hwx
  exact h1.symm.trans h2

/-- Remark 14.3.8 (2): For any origin `o : X`, the radius-vector map `x ↦ vec o x`
surjects onto `vectorSet X`. -/
theorem radiusVec_surjective (hAffSp : IsAffineSpace X) (o : X) :
    ∀ v ∈ vectorSet X, ∃ x : X, vec o x = v := by
  rintro v ⟨a, b, rfl⟩
  obtain ⟨x, hx⟩ := exists_traEquiv hAffSp a b o
  exact ⟨x, (vec_eq_vec_iff hAffSp o x a b).mpr hx⟩

end Liner
