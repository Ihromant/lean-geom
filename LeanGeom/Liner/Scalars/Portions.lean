import LeanGeom.Liner.Scalars.AffineEquiv
import LeanGeom.Liner.Vectors

/-!
# Portions, Scalars, and Multiplication (§16.3–16.6)

Formalization of Chapter 16, §16.3–16.6 of *Liner Geometry*:
* §16.3: Portions, scalars, `0`, `1` (Def 16.3.1, Prop 16.3.2).
* §16.4: Inversion and `01`-involution on portions and scalars
  (Prop 16.4.1, Def 16.4.2, Cor 16.4.3, Prop 16.4.5, Prop 16.4.6).
* §16.5: Scaling pairs and vectors by scalars (Thm 16.5.1, Prop 16.5.2).
* §16.6: Multiplication of scalars and portions (Thm 16.6.1, Thm 16.6.3, Thm 16.6.5).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-! ## §16.3. Portions and scalars in affine spaces -/

/-- **Definition 16.3.1.** The portion determined by a line triple `z v u`. -/
def portion (z v u : X) : Set (X × X × X) :=
  {t | IsLineTriple t.1 t.2.1 t.2.2 ∧ AffEquiv t.1 t.2.1 t.2.2 z v u}

/-- `p` is a portion in `X`. -/
def IsPortion (p : Set (X × X × X)) : Prop :=
  ∃ z v u : X, IsLineTriple z v u ∧ p = portion z v u

/-- `s` is a scalar (portion of a Desarguesian line triple) in `X`. -/
def IsScalar (s : Set (X × X × X)) : Prop :=
  ∃ z v u : X, IsDesarguesianTriple z v u ∧ s = portion z v u

/-- The set of all portions in `X`. -/
def portionSet (X : Type u) [Liner X] : Set (Set (X × X × X)) :=
  {p | IsPortion p}

/-- The set of all scalars in `X`. -/
def scalarSet (X : Type u) [Liner X] : Set (Set (X × X × X)) :=
  {s | IsScalar s}

/-- The zero scalar `0 = {x y z : x = y ≠ z}`. -/
def zeroScalar (X : Type u) [Liner X] : Set (X × X × X) :=
  {t | t.1 = t.2.1 ∧ t.1 ≠ t.2.2}

/-- The unit scalar `1 = {x y z : x ≠ y = z}`. -/
def oneScalar (X : Type u) [Liner X] : Set (X × X × X) :=
  {t | t.1 ≠ t.2.1 ∧ t.2.1 = t.2.2}

lemma IsAffineSpace.exists_two_ne (hAffSp : IsAffineSpace X) : ∃ x y : X, x ≠ y := by
  obtain ⟨L, hL, _, _⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  obtain ⟨x, _, y, _, hxy⟩ := hL.exists_two_ne
  exact ⟨x, y, hxy⟩

lemma mem_portion_self (hAffSp : IsAffineSpace X) {z v u : X} (h : IsLineTriple z v u) :
    (z, v, u) ∈ portion z v u :=
  ⟨h, AffEquiv.refl hAffSp h⟩

lemma portion_eq_portion_iff (hAffSp : IsAffineSpace X) {a b c z v u : X}
    (habc : IsLineTriple a b c) (hzvu : IsLineTriple z v u) :
    portion a b c = portion z v u ↔ AffEquiv a b c z v u := by
  constructor
  · intro heq
    have hmem : (a, b, c) ∈ portion z v u := heq ▸ mem_portion_self hAffSp habc
    exact hmem.2
  · intro heq
    ext ⟨x, y, w⟩
    constructor
    · rintro ⟨hxyw, h1⟩
      exact ⟨hxyw, h1.trans habc.1 heq⟩
    · rintro ⟨hxyw, h1⟩
      exact ⟨hxyw, h1.trans hzvu.1 (heq.symm hAffSp)⟩

lemma IsScalar.isPortion {s : Set (X × X × X)} (hs : IsScalar s) : IsPortion s := by
  rcases hs with ⟨z, v, u, hDes, rfl⟩
  exact ⟨z, v, u, hDes.1, rfl⟩

lemma IsScalar.isDesarguesianTriple_of_mem (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) {a b c : X} (hmem : (a, b, c) ∈ s) : IsDesarguesianTriple a b c := by
  rcases hs with ⟨z, v, u, hDes, rfl⟩
  exact hDes.of_affEquiv hAffSp (hmem.2.symm hAffSp)

lemma IsPortion.portion_eq_of_mem (hAffSp : IsAffineSpace X) {p : Set (X × X × X)}
    (hp : IsPortion p) {a b c : X} (hmem : (a, b, c) ∈ p) : portion a b c = p := by
  rcases hp with ⟨z, v, u, hzvu, rfl⟩
  exact (portion_eq_portion_iff hAffSp hmem.1 hzvu).mpr hmem.2

lemma isDesarguesian_iff_scalarSet_eq_portionSet (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔ scalarSet X = portionSet X := by
  rw [isDesarguesian_iff_forall_isDesarguesianTriple hAffSp]
  constructor
  · intro h
    ext p
    refine ⟨fun hp => hp.isPortion, ?_⟩
    rintro ⟨z, v, u, hzvu, rfl⟩
    exact ⟨z, v, u, h z v u hzvu, rfl⟩
  · intro heq a b c habc
    have hp : portion a b c ∈ scalarSet X := heq ▸ ⟨a, b, c, habc, rfl⟩
    exact hp.isDesarguesianTriple_of_mem hAffSp (mem_portion_self hAffSp habc)

lemma zeroScalar_eq_portion (hAffSp : IsAffineSpace X) {a c : X} (hac : a ≠ c) :
    zeroScalar X = portion a a c := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨hxy, hxz⟩
    have hxy' : x = y := hxy
    subst hxy'
    exact ⟨IsLineTriple.left_self hxz, AffEquiv.left_eq hAffSp hxz hac⟩
  · rintro ⟨hxyz, heq⟩
    exact ⟨(heq.eq_iff).1.mpr rfl, hxyz.1⟩

lemma oneScalar_eq_portion (hAffSp : IsAffineSpace X) {a c : X} (hac : a ≠ c) :
    oneScalar X = portion a c c := by
  ext ⟨x, y, z⟩
  constructor
  · rintro ⟨hxy, hyz⟩
    have hyz' : y = z := hyz
    subst hyz'
    exact ⟨IsLineTriple.right_self hxy, AffEquiv.right_eq hAffSp hxy hac⟩
  · rintro ⟨hxyz, heq⟩
    have hyz : y = z := (heq.eq_iff).2.mpr rfl
    exact ⟨hyz ▸ hxyz.1, hyz⟩

lemma zeroScalar_isScalar (hAffSp : IsAffineSpace X) : IsScalar (zeroScalar X) := by
  obtain ⟨a, c, hac⟩ := hAffSp.exists_two_ne
  exact ⟨a, a, c, isDesarguesianTriple_left hAffSp hac, zeroScalar_eq_portion hAffSp hac⟩

lemma oneScalar_isScalar (hAffSp : IsAffineSpace X) : IsScalar (oneScalar X) := by
  obtain ⟨a, c, hac⟩ := hAffSp.exists_two_ne
  exact ⟨a, c, c, isDesarguesianTriple_right hAffSp hac, oneScalar_eq_portion hAffSp hac⟩

lemma zeroScalar_ne_oneScalar (hAffSp : IsAffineSpace X) : zeroScalar X ≠ oneScalar X := by
  obtain ⟨a, c, hac⟩ := hAffSp.exists_two_ne
  intro heq
  have hmem : (a, a, c) ∈ oneScalar X := heq ▸ ⟨rfl, hac⟩
  exact hmem.1 rfl

/-- **Proposition 16.3.2 (1).** `portion z v u = 0 ↔ v = z`. -/
theorem portion_eq_zeroScalar_iff (hAffSp : IsAffineSpace X) {z v u : X}
    (h : IsLineTriple z v u) : portion z v u = zeroScalar X ↔ v = z := by
  rw [zeroScalar_eq_portion hAffSp h.1,
    portion_eq_portion_iff hAffSp h (IsLineTriple.left_self h.1)]
  constructor
  · intro heq; exact ((heq.eq_iff).1.mpr rfl).symm
  · rintro rfl; exact AffEquiv.refl hAffSp h

/-- **Proposition 16.3.2 (2).** `portion z v u = 1 ↔ v = u`. -/
theorem portion_eq_oneScalar_iff (hAffSp : IsAffineSpace X) {z v u : X}
    (h : IsLineTriple z v u) : portion z v u = oneScalar X ↔ v = u := by
  rw [oneScalar_eq_portion hAffSp h.1,
    portion_eq_portion_iff hAffSp h (IsLineTriple.right_self h.1)]
  constructor
  · intro heq; exact (heq.eq_iff).2.mpr rfl
  · rintro rfl; exact AffEquiv.refl hAffSp h

/-! ## §16.4. Unary operations on portions -/

/-- **Proposition 16.4.1 / Definition 16.4.2.** Inversion of portions: `p⁻¹` swaps the 2nd and 3rd
coordinates. -/
def portionInv (p : Set (X × X × X)) : Set (X × X × X) :=
  {t | (t.1, t.2.2, t.2.1) ∈ p}

/-- **Proposition 16.4.1.** `(portion z v u)⁻¹ = portion z u v` for `v ≠ z`. -/
theorem portionInv_portion {z v u : X}
    (h : IsLineTriple z v u) (hvz : v ≠ z) :
    portionInv (portion z v u) = portion z u v := by
  ext ⟨a, b, c⟩
  simp only [portionInv, portion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hacb, A, hA, haz, hcv, hbu⟩
    have hac : a ≠ c := fun heq => hvz.symm (hA.1.1 a z v haz (heq ▸ hcv))
    exact ⟨⟨hac, mem_line_right_of_mem hacb.2 hac⟩, A, hA, haz, hbu, hcv⟩
  · rintro ⟨habc, A, hA, haz, hbu, hcv⟩
    have hab : a ≠ b := fun heq => h.1 (hA.1.1 a z u haz (heq ▸ hbu))
    exact ⟨habc.swap_right hab, A, hA, haz, hcv, hbu⟩

lemma IsPortion.inv (hAffSp : IsAffineSpace X) {p : Set (X × X × X)}
    (hp : IsPortion p) (hne : p ≠ zeroScalar X) :
    IsPortion (portionInv p) ∧ portionInv p ≠ zeroScalar X := by
  rcases hp with ⟨z, v, u, hzvu, rfl⟩
  have hvz : v ≠ z := fun h => hne ((portion_eq_zeroScalar_iff hAffSp hzvu).mpr h)
  rw [portionInv_portion hzvu hvz]
  have hzuv : IsLineTriple z u v := hzvu.swap_right hvz.symm
  refine ⟨⟨z, u, v, hzuv, rfl⟩, ?_⟩
  rw [ne_eq, portion_eq_zeroScalar_iff hAffSp hzuv]
  exact hzvu.1.symm

omit [Liner X] in
/-- **Corollary 16.4.3 (1).** Inversion is an involution: `(p⁻¹)⁻¹ = p`. -/
theorem portionInv_inv (p : Set (X × X × X)) : portionInv (portionInv p) = p := rfl

/-- **Corollary 16.4.3 (2).** The inverse of a nonzero scalar is a nonzero scalar. -/
theorem IsScalar.inv (hAffSp : IsAffineSpace X) {s : Set (X × X × X)}
    (hs : IsScalar s) (hne : s ≠ zeroScalar X) :
    IsScalar (portionInv s) ∧ portionInv s ≠ zeroScalar X := by
  rcases hs with ⟨z, v, u, hDes, rfl⟩
  have hvz : v ≠ z := fun h => hne ((portion_eq_zeroScalar_iff hAffSp hDes.1).mpr h)
  rw [portionInv_portion hDes.1 hvz]
  have hDes' : IsDesarguesianTriple z u v := hDes.swap_right hAffSp hvz.symm
  refine ⟨⟨z, u, v, hDes', rfl⟩, ?_⟩
  rw [ne_eq, portion_eq_zeroScalar_iff hAffSp hDes'.1]
  exact hDes.1.1.symm

/-- **Proposition 16.4.5.** The `01`-involution `1 - p` on portions: reverses the triple. -/
def portionSubOne (p : Set (X × X × X)) : Set (X × X × X) :=
  {t | (t.2.2, t.2.1, t.1) ∈ p}

/-- **Proposition 16.4.5.** `1 - portion z v u = portion u v z`. -/
theorem portionSubOne_portion {z v u : X} :
    portionSubOne (portion z v u) = portion u v z := by
  ext ⟨a, b, c⟩
  exact ⟨fun ⟨h, heq⟩ => ⟨h.reverse, heq.reverse⟩, fun ⟨h, heq⟩ => ⟨h.reverse, heq.reverse⟩⟩

lemma IsPortion.subOne {p : Set (X × X × X)} (hp : IsPortion p) :
    IsPortion (portionSubOne p) := by
  rcases hp with ⟨z, v, u, hzvu, rfl⟩
  exact ⟨u, v, z, hzvu.reverse, portionSubOne_portion⟩

omit [Liner X] in
/-- **Proposition 16.4.6 (1).** `1 - (1 - p) = p`. -/
theorem portionSubOne_subOne (p : Set (X × X × X)) :
    portionSubOne (portionSubOne p) = p := rfl

/-- **Proposition 16.4.6 (2a).** `1 - 0 = 1`. -/
theorem portionSubOne_zeroScalar : portionSubOne (zeroScalar X) = oneScalar X := by
  ext ⟨a, b, c⟩
  simp only [portionSubOne, zeroScalar, oneScalar, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hcb, hca⟩ => ⟨hcb ▸ hca.symm, hcb.symm⟩, fun ⟨hab, hbc⟩ => ⟨hbc.symm, hbc ▸ hab.symm⟩⟩

/-- **Proposition 16.4.6 (2b).** `1 - 1 = 0`. -/
theorem portionSubOne_oneScalar : portionSubOne (oneScalar X) = zeroScalar X := by
  rw [← portionSubOne_zeroScalar, portionSubOne_subOne]

/-- **Proposition 16.4.6 (3).** If `s` is a scalar, then `1 - s` is a scalar. -/
theorem IsScalar.subOne (hAffSp : IsAffineSpace X) {s : Set (X × X × X)} (hs : IsScalar s) :
    IsScalar (portionSubOne s) := by
  rcases hs with ⟨z, v, u, hDes, rfl⟩
  exact ⟨u, v, z, hDes.reverse hAffSp, portionSubOne_portion⟩

/-! ## §16.5. Scaling vectors by scalars -/

lemma IsScalar.existsUnique_mem {s : Set (X × X × X)}
    (hs : IsScalar s) {x z : X} (hxz : x ≠ z) :
    ∃! y : X, (x, y, z) ∈ s := by
  rcases hs with ⟨a, b, c, hDes, rfl⟩
  obtain ⟨y, ⟨hy, heq⟩, huniq⟩ := hDes.2 x z hxz
  refine ⟨y, ⟨⟨hxz, hy⟩, heq⟩, ?_⟩
  rintro y' ⟨hy', heq'⟩
  exact huniq y' ⟨hy'.2, heq'⟩

/-- Action of a scalar `s` on a pair `(x, z) ∈ X × X`: returns `(x, y)` where `y` is the unique
point with `(x, y, z) ∈ {(x, x, x)} ∪ s`. -/
noncomputable def scalarPairMul {s : Set (X × X × X)}
    (hs : IsScalar s) (p : X × X) : X × X := by
  classical
  exact if h : p.1 = p.2 then (p.1, p.1)
    else (p.1, Classical.choose (hs.existsUnique_mem h))

lemma scalarPairMul_spec {s : Set (X × X × X)} (hs : IsScalar s)
    (x z : X) :
    (scalarPairMul hs (x, z)).1 = x ∧
    ((x = z ∧ (scalarPairMul hs (x, z)).2 = x) ∨
      (x, (scalarPairMul hs (x, z)).2, z) ∈ s) := by
  unfold scalarPairMul
  split_ifs with h
  · exact ⟨rfl, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨rfl, Or.inr (Classical.choose_spec (hs.existsUnique_mem h)).1⟩

lemma IsPortion.isLineTriple_of_mem {p : Set (X × X × X)} (hp : IsPortion p)
    {a b c : X} (hmem : (a, b, c) ∈ p) : IsLineTriple a b c := by
  rcases hp with ⟨z, v, u, _, rfl⟩
  exact hmem.1

lemma IsPortion.affEquiv_of_mem_mem (hAffSp : IsAffineSpace X) {p : Set (X × X × X)}
    (hp : IsPortion p) {a b c x y z : X} (h1 : (a, b, c) ∈ p) (h2 : (x, y, z) ∈ p) :
    AffEquiv a b c x y z := by
  rw [← hp.portion_eq_of_mem hAffSp h2] at h1
  exact h1.2

lemma scalarPairMul_eq_of_mem (hAffSp : IsAffineSpace X) {s : Set (X × X × X)} (hs : IsScalar s)
    {x y z : X} (hmem : (x = y ∧ x = z) ∨ (x, y, z) ∈ s) :
    scalarPairMul hs (x, z) = (x, y) := by
  have ⟨h1, h2⟩ := scalarPairMul_spec hs x z
  apply Prod.ext h1
  rcases hmem with ⟨rfl, rfl⟩ | hmem
  · rcases h2 with ⟨_, hy⟩ | hmem'
    · exact hy
    · exact absurd rfl (hs.isPortion.isLineTriple_of_mem hmem').1
  · rcases h2 with ⟨hxz, _⟩ | hmem'
    · exact absurd hxz (hs.isPortion.isLineTriple_of_mem hmem).1
    · have hDes := hs.isDesarguesianTriple_of_mem hAffSp hmem
      obtain ⟨y₀, _, huniq⟩ := hDes.2 x z (hs.isPortion.isLineTriple_of_mem hmem).1
      have hA : (scalarPairMul hs (x, z)).2 = y₀ :=
        huniq _ ⟨(hs.isPortion.isLineTriple_of_mem hmem').2,
          hs.isPortion.affEquiv_of_mem_mem hAffSp hmem' hmem⟩
      have hB : y = y₀ := huniq y ⟨(hs.isPortion.isLineTriple_of_mem hmem).2, AffEquiv.refl hAffSp
        (hs.isPortion.isLineTriple_of_mem hmem)⟩
      exact hA.trans hB.symm

/-- **Theorem 16.5.1.** Scaling of a vector `v` by a scalar `s`. -/
def scalarVecMul (s : Set (X × X × X)) (v : Set (X × X)) : Set (X × X) :=
  {p | ∃ z : X, (p.1, z) ∈ v ∧ ((p.1 = p.2 ∧ p.1 = z) ∨ (p.1, p.2, z) ∈ s)}

/-- **Theorem 16.5.1.** If `s` is a scalar and `(x, y, z) ∈ {(x, x, x)} ∪ s`, then
`s · vec x z = vec x y`. -/
theorem scalarVecMul_vec (hAffSp : IsAffineSpace X) {s : Set (X × X × X)} (hs : IsScalar s)
    {x y z : X} (hmem : (x = y ∧ x = z) ∨ (x, y, z) ∈ s) :
    scalarVecMul s (vec x z) = vec x y := by
  rcases hmem with ⟨rfl, rfl⟩ | hmem
  · ext ⟨a, b⟩
    simp only [scalarVecMul, vec, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, htra, ⟨hab, _⟩ | hsw⟩
      · subst hab; exact TraEquiv.diag hAffSp a x
      · exact absurd ((htra.symm hAffSp).eq_of_eq rfl) (hs.isPortion.isLineTriple_of_mem hsw).1
    · intro htra
      have hab : a = b := (htra.symm hAffSp).eq_of_eq rfl
      subst hab
      exact ⟨a, TraEquiv.diag hAffSp a x, Or.inl ⟨rfl, rfl⟩⟩
  · have hxz : x ≠ z := (hs.isPortion.isLineTriple_of_mem hmem).1
    ext ⟨a, b⟩
    simp only [scalarVecMul, vec, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, htra, ⟨_, haw⟩ | hsw⟩
      · exact absurd (htra.eq_of_eq haw) hxz
      · rcases htra.symm hAffSp with ⟨T, hT, hxa, hzw⟩
        have hdom : Prod.fst '' T = line x z :=
          (hT.2.1.line_eq ⟨(x, a), hxa, rfl⟩ ⟨(z, w), hzw, rfl⟩ hxz).symm
        have hy_dom : y ∈ Prod.fst '' T := hdom ▸ (hs.isPortion.isLineTriple_of_mem hmem).2
        rcases hy_dom with ⟨⟨y₀, b'⟩, hyb', rfl⟩
        have hTaff : IsLineAffinity T := ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.inLineAffMonoid⟩
        have hDes := hs.isDesarguesianTriple_of_mem hAffSp hmem
        have hb'_mem : b' ∈ line a w := (hTaff.rng_eq_line hxz hxa hzw) ▸ ⟨(y₀, b'), hyb', rfl⟩
        have hDes_eq : b' = b := by
          obtain ⟨v₀, _, huniq⟩ := hDes.2 a w (hs.isPortion.isLineTriple_of_mem hsw).1
          have h1 : b' = v₀ :=
            huniq b' ⟨hb'_mem, AffEquiv.symm hAffSp ⟨T, hTaff, hxa, hyb', hzw⟩⟩
          have h2 : b = v₀ :=
            huniq b ⟨(hs.isPortion.isLineTriple_of_mem hsw).2,
            (hs.isPortion.portion_eq_of_mem hAffSp hmem ▸ hsw).2⟩
          exact h1.trans h2.symm
        exact (TraEquiv.symm hAffSp) ⟨T, hT, hxa, hDes_eq ▸ hyb'⟩
    · intro htra
      by_cases hxy : x = y
      · subst hxy
        have hab : a = b := (htra.symm hAffSp).eq_of_eq rfl
        subst hab
        obtain ⟨w, htra_w⟩ := exists_traEquiv hAffSp x z a
        have haw : a ≠ w := fun h => hxz (htra_w.eq_of_eq h)
        have hs0 : s = zeroScalar X := by
          rw [← hs.isPortion.portion_eq_of_mem hAffSp hmem]
          exact (portion_eq_zeroScalar_iff hAffSp (hs.isPortion.isLineTriple_of_mem hmem)).mpr rfl
        exact ⟨w, htra_w, Or.inr (hs0 ▸ ⟨rfl, haw⟩)⟩
      · rcases htra.symm hAffSp with ⟨T, hT, hxa, hyb⟩
        have hdom : Prod.fst '' T = line x z := by
          rw [← line_eq_of_mem (refl_left x z) (hs.isPortion.isLineTriple_of_mem hmem).2 hxy]
          exact (hT.2.1.line_eq ⟨(x, a), hxa, rfl⟩ ⟨(y, b), hyb, rfl⟩ hxy).symm
        have hz_dom : z ∈ Prod.fst '' T := hdom ▸ refl_right x z
        rcases hz_dom with ⟨⟨z₀, w⟩, hzw, rfl⟩
        have hTaff : IsLineAffinity T := ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.inLineAffMonoid⟩
        have heq : AffEquiv a b w x y z₀ := AffEquiv.symm hAffSp ⟨T, hTaff, hxa, hyb, hzw⟩
        have habw : IsLineTriple a b w :=
          (AffEquiv.isLineTriple_right (hs.isPortion.isLineTriple_of_mem hmem)
          ⟨T, hTaff, hxa, hyb, hzw⟩)
        have hmem_aw : (a, b, w) ∈ s := by
          rw [← hs.isPortion.portion_eq_of_mem hAffSp hmem]
          exact ⟨habw, heq⟩
        exact ⟨w, (TraEquiv.symm hAffSp) ⟨T, hT, hxa, hzw⟩, Or.inr hmem_aw⟩

/-- **Theorem 16.5.1 (uniqueness).** -/
theorem scalarVecMul_unique (hAffSp : IsAffineSpace X)
    (op : Set (X × X × X) → Set (X × X) → Set (X × X))
    (hop : ∀ s : Set (X × X × X), IsScalar s → ∀ x y z : X,
      ((x = y ∧ x = z) ∨ (x, y, z) ∈ s) → op s (vec x z) = vec x y)
    {s : Set (X × X × X)} (hs : IsScalar s) {v : Set (X × X)} (hv : IsVector v) :
    op s v = scalarVecMul s v := by
  rcases hv with ⟨x, z, rfl⟩
  have ⟨h1, h2⟩ := scalarPairMul_spec hs x z
  rcases h2 with ⟨rfl, _⟩ | hmem
  · rw [hop s hs x x x (Or.inl ⟨rfl, rfl⟩), scalarVecMul_vec hAffSp hs (Or.inl ⟨rfl, rfl⟩)]
  · rw [hop s hs x _ z (Or.inr hmem), scalarVecMul_vec hAffSp hs (Or.inr hmem)]

/-- **Proposition 16.5.2 (1).** `σ · 0 = 0`. -/
theorem scalarVecMul_zeroVec (hAffSp : IsAffineSpace X) {s : Set (X × X × X)} (hs : IsScalar s) :
    scalarVecMul s (zeroVec X) = zeroVec X := by
  obtain ⟨x, _, _⟩ := hAffSp.exists_two_ne
  rw [zeroVec_eq_vec hAffSp x]
  exact scalarVecMul_vec hAffSp hs (Or.inl ⟨rfl, rfl⟩)

/-- **Proposition 16.5.2 (2).** `0 · v = 0`. -/
theorem zeroScalar_scalarVecMul (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsVector v) :
    scalarVecMul (zeroScalar X) v = zeroVec X := by
  rcases hv with ⟨x, z, rfl⟩
  by_cases hxz : x = z
  · subst hxz
    rw [← zeroVec_eq_vec hAffSp x]
    exact scalarVecMul_zeroVec hAffSp (zeroScalar_isScalar hAffSp)
  · rw [scalarVecMul_vec hAffSp (zeroScalar_isScalar hAffSp) (Or.inr ⟨rfl, hxz⟩),
      ← zeroVec_eq_vec hAffSp x]

/-- **Proposition 16.5.2 (3).** `1 · v = v`. -/
theorem oneScalar_scalarVecMul (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsVector v) :
    scalarVecMul (oneScalar X) v = v := by
  rcases hv with ⟨x, z, rfl⟩
  by_cases hxz : x = z
  · subst hxz
    rw [← zeroVec_eq_vec hAffSp x]
    exact scalarVecMul_zeroVec hAffSp (oneScalar_isScalar hAffSp)
  · exact scalarVecMul_vec hAffSp (oneScalar_isScalar hAffSp) (Or.inr ⟨hxz, rfl⟩)

/-- **Proposition 16.5.2 (4).** Scaling a functional vector by a scalar yields a functional
vector. -/
theorem IsFunVector.scalarVecMul (hAffSp : IsAffineSpace X) {s : Set (X × X × X)} (hs : IsScalar s)
    {v : Set (X × X)} (hv : IsFunVector v) : IsFunVector (scalarVecMul s v) := by
  by_cases hs0 : s = zeroScalar X
  · rw [hs0, zeroScalar_scalarVecMul hAffSp hv.1]
    exact zeroVec_isFunVector hAffSp
  · by_cases hv0 : v = zeroVec X
    · rw [hv0, scalarVecMul_zeroVec hAffSp hs]
      exact zeroVec_isFunVector hAffSp
    · rcases hv.1 with ⟨x, z, rfl⟩
      have hxz : x ≠ z := fun h => hv0 (h ▸ (zeroVec_eq_vec hAffSp x).symm)
      have ⟨_, hspec⟩ := scalarPairMul_spec hs x z
      rcases hspec with ⟨heq, _⟩ | hmem
      · exact absurd heq hxz
      · set y := (scalarPairMul hs (x, z)).2
        rw [scalarVecMul_vec hAffSp hs (Or.inr hmem), isFunVector_vec_iff]
        apply IsThalesianPair.of_unique_at_left hAffSp
        intro u htra
        have hxy : x ≠ y := by
          intro h
          apply hs0
          rw [← hs.isPortion.portion_eq_of_mem hAffSp hmem]
          exact (portion_eq_zeroScalar_iff hAffSp
            (hs.isPortion.isLineTriple_of_mem hmem)).mpr h.symm
        rcases htra.symm hAffSp with ⟨T, hT, hxx, hyu⟩
        have hdom : Prod.fst '' T = line x z := by
          rw [← line_eq_of_mem (refl_left x z) (hs.isPortion.isLineTriple_of_mem hmem).2 hxy]
          exact (hT.2.1.line_eq ⟨(x, x), hxx, rfl⟩ ⟨(y, u), hyu, rfl⟩ hxy).symm
        have hz_dom : z ∈ Prod.fst '' T := hdom ▸ refl_right x z
        rcases hz_dom with ⟨⟨z₀, w⟩, hzw, rfl⟩
        have hw_eq : w = z₀ := by
          have hth : IsThalesianPair x z₀ := (isFunVector_vec_iff x z₀).mp hv
          obtain ⟨z', _, huniq⟩ := hth x
          exact (huniq w (TraEquiv.symm hAffSp ⟨T, hT, hxx, hzw⟩)).trans
            (huniq z₀ (TraEquiv.refl hAffSp x z₀)).symm
        subst hw_eq
        have hTaff : IsLineAffinity T := ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.inLineAffMonoid⟩
        have hDes := hs.isDesarguesianTriple_of_mem hAffSp hmem
        have hyy : (y, y) ∈ T := (isDesarguesianTriple_iff_fix hAffSp
          (hs.isPortion.isLineTriple_of_mem hmem)).mp hDes T hTaff hxx hzw
        exact hT.1.1 y u y hyu hyy

/-! ## §16.6. Multiplication of scalars and portions -/

/-- **Theorem 16.6.1 / Definition 16.6.2.** Multiplication of scalars and portions. -/
noncomputable def portionMul (α β : Set (X × X × X)) : Set (X × X × X) := by
  classical
  exact if β = zeroScalar X then zeroScalar X
    else {t | ∃ y : X, (t.1, t.2.1, y) ∈ α ∧ (t.1, y, t.2.2) ∈ β}

/-- **Theorem 16.6.1 (1).** `α · 0 = 0`. -/
theorem portionMul_zeroScalar (α : Set (X × X × X)) :
    portionMul α (zeroScalar X) = zeroScalar X := by
  unfold portionMul; simp

/-- **Theorem 16.6.1 (2).** If `o x y ∈ α`, `o y u ∈ β`, and at least one of `α, β` is a scalar,
then `α · β = portion o x u`. -/
theorem portionMul_eq_portion (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}
    (hα : IsPortion α) (hβ : IsPortion β) (hSc : IsScalar α ∨ IsScalar β)
    {o x y u : X} (hoxy : (o, x, y) ∈ α) (hoyu : (o, y, u) ∈ β) :
    portionMul α β = portion o x u := by
  have hoxy_t : IsLineTriple o x y := hα.isLineTriple_of_mem hoxy
  have hoyu_t : IsLineTriple o y u := hβ.isLineTriple_of_mem hoyu
  have hβ_ne : β ≠ zeroScalar X := by
    intro h0
    rw [h0] at hoyu
    exact hoxy_t.1 hoyu.1
  have hαeq : portion o x y = α := hα.portion_eq_of_mem hAffSp hoxy
  have hβeq : portion o y u = β := hβ.portion_eq_of_mem hAffSp hoyu
  unfold portionMul
  simp only [hβ_ne, ↓reduceIte]
  have hline_oy : line o y = line o u := line_eq_of_mem (refl_left o u) hoyu_t.2 hoxy_t.1
  have hoxu : IsLineTriple o x u := ⟨hoyu_t.1, hline_oy ▸ hoxy_t.2⟩
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨w, habw, hawc⟩
    have habw_t : IsLineTriple a b w := hα.isLineTriple_of_mem habw
    have hawc_t : IsLineTriple a w c := hβ.isLineTriple_of_mem hawc
    have habw_eq : AffEquiv a b w o x y := by rw [← hαeq] at habw; exact habw.2
    have hawc_eq : AffEquiv a w c o y u := by rw [← hβeq] at hawc; exact hawc.2
    have hline_aw : line a w = line a c := line_eq_of_mem (refl_left a c) hawc_t.2 habw_t.1
    have habc : IsLineTriple a b c := ⟨hawc_t.1, hline_aw ▸ habw_t.2⟩
    by_cases hyu : y = u
    · subst hyu
      have hwc : w = c := (hawc_eq.eq_iff).2.mpr rfl
      subst hwc
      exact ⟨habc, habw_eq⟩
    · have hwc : w ≠ c := fun h => hyu ((hawc_eq.eq_iff).2.mp h)
      have hq₁ : IsLineQuadruple a b w c := ⟨habw_t.1, hawc_t.1, hwc, habw_t.2, hawc_t.2⟩
      have hq₂ : IsLineQuadruple o x y u := ⟨hoxy_t.1, hoyu_t.1, hyu, hoxy_t.2, hoyu_t.2⟩
      have hDes : IsDesarguesianTriple a b w ∨ IsDesarguesianTriple a w c :=
        hSc.imp (fun h => h.isDesarguesianTriple_of_mem hAffSp habw)
          (fun h => h.isDesarguesianTriple_of_mem hAffSp hawc)
      exact ⟨habc, affEquiv_of_lineQuadruple hAffSp hq₁ hq₂ habw_eq hawc_eq hDes⟩
  · rintro ⟨habc, heq⟩
    rcases heq.symm hAffSp with ⟨A, hA, hoa, hxb, huc⟩
    have hy_dom : y ∈ Prod.fst '' A := (hA.dom_eq_line hoyu_t.1 hoa huc) ▸ hoyu_t.2
    rcases hy_dom with ⟨⟨y₀, w⟩, hyw, rfl⟩
    have haw : a ≠ w := fun h => hoxy_t.1 (hA.1.2 o y₀ a hoa (h ▸ hyw))
    have hline_ac : line a c = Prod.snd '' A := (hA.rng_eq_line hoyu_t.1 hoa huc).symm
    have hw_mem : w ∈ line a c := hline_ac ▸ ⟨(y₀, w), hyw, rfl⟩
    have hline_aw : line a w = line a c := line_eq_of_mem (refl_left a c) hw_mem haw
    have habw : IsLineTriple a b w := ⟨haw, hline_aw ▸ habc.2⟩
    have hawc : IsLineTriple a w c := ⟨habc.1, hw_mem⟩
    refine ⟨w, ?_, ?_⟩
    · rw [← hαeq]
      exact ⟨habw, AffEquiv.symm hAffSp ⟨A, hA, hoa, hxb, hyw⟩⟩
    · rw [← hβeq]
      exact ⟨hawc, AffEquiv.symm hAffSp ⟨A, hA, hoa, hyw, huc⟩⟩

/-- **Theorem 16.6.3 (1).** `α · 0 = 0 = 0 · α`. -/
theorem portionMul_zero_and_zero_mul (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}
    (hα : IsPortion α) :
    portionMul α (zeroScalar X) = zeroScalar X ∧ portionMul (zeroScalar X) α = zeroScalar X := by
  refine ⟨portionMul_zeroScalar α, ?_⟩
  by_cases h0 : α = zeroScalar X
  · rw [h0]; exact portionMul_zeroScalar _
  · rcases hα with ⟨z, a, e, hzae, rfl⟩
    have hza : z ≠ a := fun h => h0 ((portion_eq_zeroScalar_iff hAffSp hzae).mpr h.symm)
    rw [portionMul_eq_portion hAffSp (zeroScalar_isScalar hAffSp).isPortion ⟨z, a, e, hzae, rfl⟩
      (Or.inl (zeroScalar_isScalar hAffSp)) ⟨rfl, hza⟩ (mem_portion_self hAffSp hzae)]
    exact (zeroScalar_eq_portion hAffSp hzae.1).symm

/-- **Theorem 16.6.3 (2).** `α · 1 = α = 1 · α`. -/
theorem portionMul_one_and_one_mul (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}
    (hα : IsPortion α) :
    portionMul α (oneScalar X) = α ∧ portionMul (oneScalar X) α = α := by
  rcases hα with ⟨z, a, u, hzau, rfl⟩
  constructor
  · rw [portionMul_eq_portion hAffSp ⟨z, a, u, hzau, rfl⟩ (oneScalar_isScalar hAffSp).isPortion
      (Or.inr (oneScalar_isScalar hAffSp)) (mem_portion_self hAffSp hzau) ⟨hzau.1, rfl⟩]
  · by_cases h0 : portion z a u = zeroScalar X
    · rw [h0]; exact portionMul_zeroScalar _
    · have hza : z ≠ a := fun h => h0 ((portion_eq_zeroScalar_iff hAffSp hzau).mpr h.symm)
      rw [portionMul_eq_portion hAffSp (oneScalar_isScalar hAffSp).isPortion ⟨z, a, u, hzau, rfl⟩
        (Or.inl (oneScalar_isScalar hAffSp)) ⟨hza, rfl⟩ (mem_portion_self hAffSp hzau)]

/-- **Theorem 16.6.3 (3).** `α · α⁻¹ = 1 = α⁻¹ · α` for every nonzero scalar `α`. -/
theorem portionMul_inv_self (hAffSp : IsAffineSpace X) {α : Set (X × X × X)}
    (hα : IsScalar α) (hne : α ≠ zeroScalar X) :
    portionMul α (portionInv α) = oneScalar X ∧ portionMul (portionInv α) α = oneScalar X := by
  rcases hα with ⟨o, a, u, hDes, rfl⟩
  have hoa : o ≠ a := fun h => hne ((portion_eq_zeroScalar_iff hAffSp hDes.1).mpr h.symm)
  have hinv_eq : portionInv (portion o a u) = portion o u a :=
    portionInv_portion hDes.1 hoa.symm
  have hDes_inv : IsDesarguesianTriple o u a := hDes.swap_right hAffSp hoa
  have hαs : IsScalar (portion o a u) := ⟨o, a, u, hDes, rfl⟩
  have hαis : IsScalar (portion o u a) := ⟨o, u, a, hDes_inv, rfl⟩
  rw [hinv_eq]
  constructor
  · rw [portionMul_eq_portion hAffSp hαs.isPortion hαis.isPortion (Or.inl hαs)
      (mem_portion_self hAffSp hDes.1) (mem_portion_self hAffSp hDes_inv.1)]
    exact (oneScalar_eq_portion hAffSp hoa).symm
  · rw [portionMul_eq_portion hAffSp hαis.isPortion hαs.isPortion (Or.inl hαis)
      (mem_portion_self hAffSp hDes_inv.1) (mem_portion_self hAffSp hDes.1)]
    exact (oneScalar_eq_portion hAffSp hDes.1.1).symm

/-- **Theorem 16.6.3 (4).** The product of two scalars is a scalar. -/
theorem IsScalar.mul (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}
    (hα : IsScalar α) (hβ : IsScalar β) : IsScalar (portionMul α β) := by
  by_cases h0 : β = zeroScalar X
  · rw [h0, portionMul_zeroScalar]; exact zeroScalar_isScalar hAffSp
  · rcases hβ with ⟨o, b, u, hDesβ, rfl⟩
    have hob : o ≠ b := fun h => h0 ((portion_eq_zeroScalar_iff hAffSp hDesβ.1).mpr h.symm)
    have ⟨_, hspec⟩ := scalarPairMul_spec hα o b
    rcases hspec with ⟨heq, _⟩ | hmem
    · exact absurd heq hob
    · set a := (scalarPairMul hα (o, b)).2
      have hDesα : IsDesarguesianTriple o a b := hα.isDesarguesianTriple_of_mem hAffSp hmem
      rw [portionMul_eq_portion hAffSp hα.isPortion ⟨o, b, u, hDesβ.1, rfl⟩ (Or.inl hα)
        hmem (mem_portion_self hAffSp hDesβ.1)]
      exact ⟨o, a, u, hDesα.trans hAffSp hDesβ, rfl⟩

/-- **Theorem 16.6.3 (5).** Associativity `(α · β) · γ = α · (β · γ)` for scalars `α, β` and
portion `γ`. -/
theorem portionMul_assoc_left (hAffSp : IsAffineSpace X) {α β γ : Set (X × X × X)}
    (hα : IsScalar α) (hβ : IsScalar β) (hγ : IsPortion γ) :
    portionMul (portionMul α β) γ = portionMul α (portionMul β γ) := by
  by_cases hα0 : α = zeroScalar X
  · subst hα0
    rw [(portionMul_zero_and_zero_mul hAffSp hβ.isPortion).2,
      (portionMul_zero_and_zero_mul hAffSp hγ).2]
    by_cases hγ0 : γ = zeroScalar X
    · rw [hγ0, portionMul_zeroScalar, portionMul_zeroScalar]
    · rcases hγ with ⟨o, c, u, hocu, rfl⟩
      have hoc : o ≠ c := fun h => hγ0 ((portion_eq_zeroScalar_iff hAffSp hocu).mpr h.symm)
      have ⟨_, hspec⟩ := scalarPairMul_spec hβ o c
      rcases hspec with ⟨heq, _⟩ | hmem
      · exact absurd heq hoc
      · rw [portionMul_eq_portion hAffSp hβ.isPortion ⟨o, c, u, hocu, rfl⟩ (Or.inl hβ)
          hmem (mem_portion_self hAffSp hocu)]
        have hline : line o c = line o u := line_eq_of_mem (refl_left o u) hocu.2 hoc
        exact ((portionMul_zero_and_zero_mul hAffSp
          ⟨o, _, u, ⟨hocu.1, hline ▸ (hβ.isPortion.isLineTriple_of_mem hmem).2⟩, rfl⟩).2).symm
  · by_cases hβ0 : β = zeroScalar X
    · subst hβ0
      rw [portionMul_zeroScalar, (portionMul_zero_and_zero_mul hAffSp hγ).2,
        portionMul_zeroScalar]
    · by_cases hγ0 : γ = zeroScalar X
      · subst hγ0
        rw [portionMul_zeroScalar, portionMul_zeroScalar, portionMul_zeroScalar]
      · rcases hγ with ⟨o, c, u, hocu, rfl⟩
        have hoc : o ≠ c := fun h => hγ0 ((portion_eq_zeroScalar_iff hAffSp hocu).mpr h.symm)
        have ⟨_, hspecβ⟩ := scalarPairMul_spec hβ o c
        rcases hspecβ with ⟨heq, _⟩ | hmemβ
        · exact absurd heq hoc
        · set b := (scalarPairMul hβ (o, c)).2
          have hob : o ≠ b := by
            intro h
            apply hβ0
            rw [← hβ.isPortion.portion_eq_of_mem hAffSp hmemβ]
            exact (portion_eq_zeroScalar_iff hAffSp
              (hβ.isPortion.isLineTriple_of_mem hmemβ)).mpr h.symm
          have ⟨_, hspecα⟩ := scalarPairMul_spec hα o b
          rcases hspecα with ⟨heq, _⟩ | hmemα
          · exact absurd heq hob
          · set a := (scalarPairMul hα (o, b)).2
            have hαβ : portionMul α β = portion o a c :=
              portionMul_eq_portion hAffSp hα.isPortion hβ.isPortion (Or.inl hα) hmemα hmemβ
            have hβγ : portionMul β (portion o c u) = portion o b u :=
              portionMul_eq_portion hAffSp hβ.isPortion ⟨o, c, u, hocu, rfl⟩ (Or.inl hβ)
                hmemβ (mem_portion_self hAffSp hocu)
            have hαβ_sc : IsScalar (portion o a c) := hαβ ▸ hα.mul hAffSp hβ
            have hline_oc : line o c = line o u := line_eq_of_mem (refl_left o u) hocu.2 hoc
            have hline_ob : line o b = line o c :=
              line_eq_of_mem (refl_left o c) (hβ.isPortion.isLineTriple_of_mem hmemβ).2 hob
            have hoac : IsLineTriple o a c :=
              ⟨hoc, hline_ob ▸ (hα.isPortion.isLineTriple_of_mem hmemα).2⟩
            have hobu : IsLineTriple o b u :=
              ⟨hocu.1, hline_oc ▸ (hβ.isPortion.isLineTriple_of_mem hmemβ).2⟩
            rw [hαβ, hβγ,
              portionMul_eq_portion hAffSp hαβ_sc.isPortion ⟨o, c, u, hocu, rfl⟩ (Or.inl hαβ_sc)
                (mem_portion_self hAffSp hoac) (mem_portion_self hAffSp hocu),
              portionMul_eq_portion hAffSp hα.isPortion ⟨o, b, u, hobu, rfl⟩ (Or.inl hα)
                hmemα (mem_portion_self hAffSp hobu)]

/-- **Theorem 16.6.3 (6).** Associativity `(α · β) · γ = α · (β · γ)` for portion `α` and
scalars `β, γ`. -/
theorem portionMul_assoc_right (hAffSp : IsAffineSpace X) {α β γ : Set (X × X × X)}
    (hα : IsPortion α) (hβ : IsScalar β) (hγ : IsScalar γ) :
    portionMul (portionMul α β) γ = portionMul α (portionMul β γ) := by
  by_cases hβ0 : β = zeroScalar X
  · subst hβ0
    rw [portionMul_zeroScalar, (portionMul_zero_and_zero_mul hAffSp hγ.isPortion).2,
      portionMul_zeroScalar]
  · by_cases hγ0 : γ = zeroScalar X
    · subst hγ0
      rw [portionMul_zeroScalar, portionMul_zeroScalar, portionMul_zeroScalar]
    · rcases hγ with ⟨o, c, u, hDesγ, rfl⟩
      have hoc : o ≠ c := fun h => hγ0 ((portion_eq_zeroScalar_iff hAffSp hDesγ.1).mpr h.symm)
      have ⟨_, hspecβ⟩ := scalarPairMul_spec hβ o c
      rcases hspecβ with ⟨heq, _⟩ | hmemβ
      · exact absurd heq hoc
      · set b := (scalarPairMul hβ (o, c)).2
        have hob : o ≠ b := by
          intro h
          apply hβ0
          rw [← hβ.isPortion.portion_eq_of_mem hAffSp hmemβ]
          exact (portion_eq_zeroScalar_iff hAffSp
            (hβ.isPortion.isLineTriple_of_mem hmemβ)).mpr h.symm
        rcases hα with ⟨p, q, r, hpqr, rfl⟩
        obtain ⟨a, ha_mem, heq_a⟩ := exists_affEquiv hAffSp hpqr hob
        have hmemα : (o, a, b) ∈ portion p q r := ⟨⟨hob, ha_mem⟩, heq_a.symm hAffSp⟩
        have hαβ : portionMul (portion p q r) β = portion o a c :=
          portionMul_eq_portion hAffSp ⟨p, q, r, hpqr, rfl⟩ hβ.isPortion (Or.inr hβ) hmemα hmemβ
        have hβγ : portionMul β (portion o c u) = portion o b u :=
          portionMul_eq_portion hAffSp hβ.isPortion ⟨o, c, u, hDesγ.1, rfl⟩ (Or.inl hβ)
            hmemβ (mem_portion_self hAffSp hDesγ.1)
        have hβγ_sc : IsScalar (portion o b u) := hβγ ▸ hβ.mul hAffSp ⟨o, c, u, hDesγ, rfl⟩
        have hline_ob : line o b = line o c :=
          line_eq_of_mem (refl_left o c) (hβ.isPortion.isLineTriple_of_mem hmemβ).2 hob
        have hoac : IsLineTriple o a c := ⟨hoc, hline_ob ▸ ha_mem⟩
        have hline_oc : line o c = line o u := line_eq_of_mem (refl_left o u) hDesγ.1.2 hoc
        have hobu : IsLineTriple o b u :=
          ⟨hDesγ.1.1, hline_oc ▸ (hβ.isPortion.isLineTriple_of_mem hmemβ).2⟩
        rw [hαβ, hβγ,
          portionMul_eq_portion hAffSp ⟨o, a, c, hoac, rfl⟩ ⟨o, c, u, hDesγ.1, rfl⟩
            (Or.inr ⟨o, c, u, hDesγ, rfl⟩)
            (mem_portion_self hAffSp hoac) (mem_portion_self hAffSp hDesγ.1),
          portionMul_eq_portion hAffSp ⟨p, q, r, hpqr, rfl⟩ hβγ_sc.isPortion (Or.inr hβγ_sc)
            hmemα (mem_portion_self hAffSp hobu)]

/-- **Theorem 16.6.5 (1).** `α · (x, x) = (x, x)`. -/
theorem scalarPairMul_self (hAffSp : IsAffineSpace X) {α : Set (X × X × X)} (hα : IsScalar α)
    (x : X) : scalarPairMul hα (x, x) = (x, x) :=
  scalarPairMul_eq_of_mem hAffSp hα (Or.inl ⟨rfl, rfl⟩)

/-- **Theorem 16.6.5 (2).** `0 · (x, y) = (x, x)`. -/
theorem zeroScalar_scalarPairMul (hAffSp : IsAffineSpace X) (x y : X) :
    scalarPairMul (zeroScalar_isScalar hAffSp) (x, y) = (x, x) := by
  by_cases hxy : x = y
  · subst hxy; exact scalarPairMul_self hAffSp (zeroScalar_isScalar hAffSp) x
  · exact scalarPairMul_eq_of_mem hAffSp (zeroScalar_isScalar hAffSp) (Or.inr ⟨rfl, hxy⟩)

/-- **Theorem 16.6.5 (3).** `1 · (x, y) = (x, y)`. -/
theorem oneScalar_scalarPairMul (hAffSp : IsAffineSpace X) (x y : X) :
    scalarPairMul (oneScalar_isScalar hAffSp) (x, y) = (x, y) := by
  by_cases hxy : x = y
  · subst hxy; exact scalarPairMul_self hAffSp (oneScalar_isScalar hAffSp) x
  · exact scalarPairMul_eq_of_mem hAffSp (oneScalar_isScalar hAffSp) (Or.inr ⟨hxy, rfl⟩)

/-- **Theorem 16.6.5 (4a).** `α · (β · (x, y)) = (α · β) · (x, y)`. -/
theorem scalarPairMul_mul (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}
    (hα : IsScalar α) (hβ : IsScalar β) (x y : X) :
    scalarPairMul hα (scalarPairMul hβ (x, y)) =
      scalarPairMul (hα.mul hAffSp hβ) (x, y) := by
  by_cases hβ0 : β = zeroScalar X
  · subst hβ0
    have hmul : portionMul α (zeroScalar X) = zeroScalar X := portionMul_zeroScalar α
    rw [zeroScalar_scalarPairMul hAffSp x y, scalarPairMul_self hAffSp hα x]
    have hspec := scalarPairMul_spec (hα.mul hAffSp (zeroScalar_isScalar hAffSp)) x y
    apply Prod.ext hspec.1.symm
    rcases hspec.2 with ⟨_, h2⟩ | hmem
    · exact h2.symm
    · exact ((Set.ext_iff.mp hmul _).mp hmem).1
  · by_cases hxy : x = y
    · subst hxy
      rw [scalarPairMul_self hAffSp hβ x, scalarPairMul_self hAffSp hα x,
        scalarPairMul_self hAffSp (hα.mul hAffSp hβ) x]
    · have ⟨h1β, hspecβ⟩ := scalarPairMul_spec hβ x y
      rcases hspecβ with ⟨heq, _⟩ | hmemβ
      · exact absurd heq hxy
      · set b := (scalarPairMul hβ (x, y)).2
        have hβ_pair : scalarPairMul hβ (x, y) = (x, b) := Prod.ext h1β rfl
        have hxb : x ≠ b := by
          intro h
          apply hβ0
          rw [← hβ.isPortion.portion_eq_of_mem hAffSp hmemβ]
          exact (portion_eq_zeroScalar_iff hAffSp
            (hβ.isPortion.isLineTriple_of_mem hmemβ)).mpr h.symm
        have ⟨h1α, hspecα⟩ := scalarPairMul_spec hα x b
        rcases hspecα with ⟨heq, _⟩ | hmemα
        · exact absurd heq hxb
        · set a := (scalarPairMul hα (x, b)).2
          have hα_pair : scalarPairMul hα (x, b) = (x, a) := Prod.ext h1α rfl
          have hmul : portionMul α β = portion x a y :=
            portionMul_eq_portion hAffSp hα.isPortion hβ.isPortion (Or.inl hα) hmemα hmemβ
          have hline : line x b = line x y :=
            line_eq_of_mem (refl_left x y) (hβ.isPortion.isLineTriple_of_mem hmemβ).2 hxb
          have hxay : (x, a, y) ∈ portionMul α β :=
            hmul ▸ mem_portion_self hAffSp ⟨hxy, hline ▸ (hα.isPortion.isLineTriple_of_mem hmemα).2⟩
          rw [hβ_pair, hα_pair, scalarPairMul_eq_of_mem hAffSp (hα.mul hAffSp hβ) (Or.inr hxay)]

/-- **Theorem 16.6.5 (4b).** `α · (β · vec x y) = (α · β) · vec x y`. -/
theorem scalarVecMul_mul (hAffSp : IsAffineSpace X) {α β : Set (X × X × X)}
    (hα : IsScalar α) (hβ : IsScalar β) {v : Set (X × X)} (hv : IsVector v) :
    scalarVecMul α (scalarVecMul β v) = scalarVecMul (portionMul α β) v := by
  rcases hv with ⟨x, y, rfl⟩
  by_cases hβ0 : β = zeroScalar X
  · subst hβ0
    rw [zeroScalar_scalarVecMul hAffSp ⟨x, y, rfl⟩, scalarVecMul_zeroVec hAffSp hα,
      portionMul_zeroScalar, zeroScalar_scalarVecMul hAffSp ⟨x, y, rfl⟩]
  · by_cases hxy : x = y
    · subst hxy
      rw [← zeroVec_eq_vec hAffSp x, scalarVecMul_zeroVec hAffSp hβ,
        scalarVecMul_zeroVec hAffSp hα, scalarVecMul_zeroVec hAffSp (hα.mul hAffSp hβ)]
    · have ⟨_, hspecβ⟩ := scalarPairMul_spec hβ x y
      rcases hspecβ with ⟨heq, _⟩ | hmemβ
      · exact absurd heq hxy
      · set b := (scalarPairMul hβ (x, y)).2
        have hxb : x ≠ b := by
          intro h
          apply hβ0
          rw [← hβ.isPortion.portion_eq_of_mem hAffSp hmemβ]
          exact (portion_eq_zeroScalar_iff hAffSp
            (hβ.isPortion.isLineTriple_of_mem hmemβ)).mpr h.symm
        have ⟨_, hspecα⟩ := scalarPairMul_spec hα x b
        rcases hspecα with ⟨heq, _⟩ | hmemα
        · exact absurd heq hxb
        · set a := (scalarPairMul hα (x, b)).2
          have hmul : portionMul α β = portion x a y :=
            portionMul_eq_portion hAffSp hα.isPortion hβ.isPortion (Or.inl hα) hmemα hmemβ
          have hline : line x b = line x y :=
            line_eq_of_mem (refl_left x y) (hβ.isPortion.isLineTriple_of_mem hmemβ).2 hxb
          have hxay : (x, a, y) ∈ portionMul α β :=
            hmul ▸ mem_portion_self hAffSp ⟨hxy, hline ▸ (hα.isPortion.isLineTriple_of_mem hmemα).2⟩
          rw [scalarVecMul_vec hAffSp hβ (Or.inr hmemβ),
            scalarVecMul_vec hAffSp hα (Or.inr hmemα),
            scalarVecMul_vec hAffSp (hα.mul hAffSp hβ) (Or.inr hxay)]

end Liner
