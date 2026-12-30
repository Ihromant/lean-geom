import LeanGeom.Liner.Ternar.TriangleChar
import Mathlib.Data.Nat.Prime.Basic

/-!
# Characteristic Range of an Affine Liner (Chapter 28, §28.5)

Formalizes:
- Definition 28.5.1 (`charRange`, `charLevel`)
- Corollary 28.5.2 (`mem_charRange_spec`)
- Corollary 28.5.5 (`exists_booleanParallelogram_iff_two_mem_charRange`)
- Corollary 28.5.6 (`isBoolean_iff_charRange_eq_singleton_two`)
- Definition 28.5.8 (`IsUnicharacteristic`)
- Claim 28.5.10 (`IsPlayfairTriangle.minSubplane_eq_of_rank_inter_gt_two`)
- Proposition 28.5.9 (`IsUnicharacteristic.char_dvd_order_and_sub_one_dvd`)
- Definition 28.5.13 (`IsMinimalAffineLiner`)
- Remark 28.5.14 (`isMinimalAffineLiner_iff_order_mem_charRange`)
- Prime affine liner & Corollary 28.5.16 (`IsPrimeAffineLiner`,
  `IsUnicharacteristic.isMinimal_of_isPrime`)

Note: Corollary 28.5.3 depends on Proposition 28.3.3 (1) (external/future-chapter results),
and Proposition 28.5.4 depends on `IsInvertibleAdd` (defined in a later chapter), so both
are omitted here.
-/

namespace Liner

universe u

open Cardinal

section CharRangeDefs

variable {X : Type u} [Liner X]

/-- Definition 28.5.1: The *characteristic range* `char[X^△]` of an affine liner `X`. -/
def charRange (hAff : IsAffine X) : Set Cardinal.{u} :=
  {p | ∃ u o w : X, ∃ ht : IsTriangle u o w, triangleChar hAff u o w ht = p}

/-- Definition 28.5.1: The *characteristic level function* of an affine liner `X`, sending `p`
to the cardinality of the set of triangles in `X` of characteristic `p`. -/
noncomputable def charLevel (hAff : IsAffine X) (p : Cardinal.{u}) : Cardinal.{u} :=
  #{t : X × X × X | ∃ ht : IsTriangle t.1 t.2.1 t.2.2,
    triangleChar hAff t.1 t.2.1 t.2.2 ht = p}

lemma two_le_ternar_char {R : Type u} (M : Ternar R) : (2 : Cardinal.{u}) ≤ M.char := by
  have hsub : ({M.zero, M.one} : Set R) ⊆ M.minSubternar :=
    Set.pair_subset M.isSubternar_minSubternar.zero_mem M.isSubternar_minSubternar.one_mem
  rw [← mk_pair_eq_two M.zero_ne_one]
  exact Cardinal.mk_le_mk_of_subset hsub

/-- Corollary 28.5.2: For an affine liner `X` of order `n`, every `p ∈ charRange hAff`
satisfies `p = n`, `p ^ 2 = n`, or `6 ≤ p ^ 2 + p ≤ n`. -/
theorem mem_charRange_spec (hAff : IsAffine X) {p : Cardinal.{u}} (hp : p ∈ charRange hAff) :
    p = affineLineOrder X hAff ∨ p ^ 2 = affineLineOrder X hAff ∨
      ((6 : Cardinal.{u}) ≤ p ^ 2 + p ∧ p ^ 2 + p ≤ affineLineOrder X hAff) := by
  obtain ⟨u, o, w, ht, rfl⟩ := hp
  by_cases h : IsPlayfairTriangle u o w
  · rw [triangleChar_of_isPlayfairTriangle hAff h]
    have hord := h.mk_diag_eq_affineLineOrder hAff
    rcases h.toTernar.char_eq_or_sq_eq_or_le with h1 | h2 | h3
    · exact Or.inl (h1.trans hord)
    · exact Or.inr (Or.inl (h2.trans hord))
    · refine Or.inr (Or.inr ⟨?_, h3.trans_eq hord⟩)
      have h2le : (2 : Cardinal.{u}) ≤ h.toTernar.char := two_le_ternar_char h.toTernar
      have h4le : (4 : Cardinal.{u}) ≤ h.toTernar.char ^ 2 := by
        rw [sq]
        calc (4 : Cardinal.{u}) = 2 * 2 := by norm_num
          _ ≤ h.toTernar.char * h.toTernar.char := mul_le_mul' h2le h2le
      calc (6 : Cardinal.{u}) = 4 + 2 := by norm_num
        _ ≤ h.toTernar.char ^ 2 + h.toTernar.char := add_le_add h4le h2le
  · left
    simp [triangleChar, h]

/-- Corollary 28.5.5: A Playfair liner `X` contains a Boolean parallelogram iff
`2 ∈ charRange hAff`. -/
theorem exists_booleanParallelogram_iff_two_mem_charRange (hPf : IsPlayfair X) :
    (∃ a b c d : X, IsBooleanParallelogram a b c d) ↔
      (2 : Cardinal.{u}) ∈
        charRange (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)) := by
  constructor
  · rintro ⟨a, b, c, d, hbp⟩
    have ht : IsTriangle a b c := hbp.1.isTriangle_abc
    exact ⟨a, b, c, ht, (isBooleanTriangle_iff_triangleChar_eq_two hPf ht).mp ⟨d, hbp⟩⟩
  · rintro ⟨u, o, w, ht, hchar⟩
    obtain ⟨e, he⟩ := (isBooleanTriangle_iff_triangleChar_eq_two hPf ht).mpr hchar
    exact ⟨u, o, w, e, he⟩

/-- Corollary 28.5.6: A Playfair liner `X` (containing at least one triangle) is Boolean iff
`charRange hAff = {2}`. -/
theorem isBoolean_iff_charRange_eq_singleton_two (hPf : IsPlayfair X)
    (htri : ∃ u o w : X, IsTriangle u o w) :
    IsBoolean X ↔
      charRange (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)) = {2} := by
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)
  have h3rk : IsKRanked X 3 := (isPlayfair_iff_unique_parallelogram.mp hPf).2.1
  have hpar := (isPlayfair_iff_unique_parallelogram.mp hPf).2.2
  rw [isBoolean_iff_forall_parallelogram_boolean h3rk]
  constructor
  · intro hB
    apply Set.Subset.antisymm
    · rintro p ⟨u, o, w, ht, rfl⟩
      obtain ⟨e, he, _⟩ := hpar u o w ht
      exact (isBooleanTriangle_iff_triangleChar_eq_two hPf ht).mp ⟨e, hB u o w e he⟩
    · rintro p rfl
      obtain ⟨u, o, w, ht⟩ := htri
      obtain ⟨e, he, _⟩ := hpar u o w ht
      exact ⟨u, o, w, ht, (isBooleanTriangle_iff_triangleChar_eq_two hPf ht).mp ⟨e, hB u o w e he⟩⟩
  · intro hrange a b c d habcd
    have ht : IsTriangle a b c := habcd.isTriangle_abc
    have hmem : triangleChar hAff a b c ht ∈ ({2} : Set Cardinal.{u}) :=
      hrange ▸ ⟨a, b, c, ht, rfl⟩
    obtain ⟨e, he⟩ := (isBooleanTriangle_iff_triangleChar_eq_two hPf ht).mpr hmem
    have hde : d = e := (hpar a b c ht).unique habcd he.1
    exact hde ▸ he

/-- Definition 28.5.8: An affine liner `X` is *unicharacteristic* if its characteristic range
is a singleton. -/
def IsUnicharacteristic (hAff : IsAffine X) : Prop :=
  ∃ p : Cardinal.{u}, charRange hAff = {p}

end CharRangeDefs

section UnicharacteristicDivisibility

variable {X : Type u} [Liner X]

private lemma dvd_card_of_partition {α : Type*} (S : Finset α)
    (f : α → Finset α) (p : ℕ)
    (hmem : ∀ x ∈ S, x ∈ f x)
    (hsub : ∀ x ∈ S, f x ⊆ S)
    (heq : ∀ x ∈ S, ∀ y ∈ f x, f y = f x)
    (hcard : ∀ x ∈ S, (f x).card = p) :
    p ∣ S.card := by
  classical
  let 𝒞 : Finset (Finset α) := S.image f
  have hdisj : Set.PairwiseDisjoint (𝒞 : Set (Finset α)) id := by
    intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_image] at hA hB
    obtain ⟨a, haS, rfl⟩ := hA
    obtain ⟨b, hbS, rfl⟩ := hB
    change Disjoint (f a) (f b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    have h1 : f z = f a := heq a haS z hza
    have h2 : f z = f b := heq b hbS z hzb
    exact hAB (h1.symm.trans h2)
  have hbiUnion : 𝒞.biUnion id = S := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, 𝒞, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, haS, rfl⟩, hxa⟩
      exact hsub a haS hxa
    · intro hxS
      exact ⟨f x, ⟨x, hxS, rfl⟩, hmem x hxS⟩
  have hsum : S.card = ∑ C ∈ 𝒞, C.card := by
    rw [← hbiUnion, Finset.card_biUnion hdisj]
    rfl
  have hconst : ∑ C ∈ 𝒞, C.card = ∑ _C ∈ 𝒞, p := by
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_image] at hC
    obtain ⟨a, haS, rfl⟩ := hC
    exact hcard a haS
  rw [hsum, Finset.sum_const_nat fun C hC => by
    rw [Finset.mem_image] at hC
    obtain ⟨a, haS, rfl⟩ := hC
    exact hcard a haS]
  exact dvd_mul_left p 𝒞.card

private lemma IsPlayfairTriangle.mk_minSubplane {u o w : X} (h : IsPlayfairTriangle u o w) :
    #h.minSubplane = h.toTernar.char ^ 2 := by
  rw [Cardinal.mk_congr h.minSubplaneEquiv.toEquiv]
  change #(h.toTernar.minSubternar × h.toTernar.minSubternar) = #h.toTernar.minSubternar ^ 2
  rw [Cardinal.mk_prod, Cardinal.lift_id, sq]

private lemma IsPlayfairTriangle.minSubplane_eq_quad_of_char_two {u o w : X}
    (h : IsPlayfairTriangle u o w) (h2 : h.toTernar.char = 2) :
    h.minSubplane = {u, o, w, (h.toAffineBase.diunit h.isAffinePlane).1} := by
  let B := h.toAffineBase
  let hAP := h.isAffinePlane
  let M := h.toTernar
  have hmin_eq : M.minSubternar = {M.zero, M.one} := by
    apply Set.Subset.antisymm _ (Set.pair_subset M.isSubternar_minSubternar.zero_mem
      M.isSubternar_minSubternar.one_mem)
    intro x hx
    by_contra hnot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have h3 : (3 : Cardinal.{u}) ≤ M.char := by
      rw [← mk_triple_eq_three M.zero_ne_one (Ne.symm hnot.1) (Ne.symm hnot.2)]
      exact Cardinal.mk_le_mk_of_subset (Set.insert_subset M.isSubternar_minSubternar.zero_mem
        (Set.pair_subset M.isSubternar_minSubternar.one_mem hx))
    rw [h2] at h3
    exact not_lt.mpr h3 (by norm_num)
  apply Set.Subset.antisymm
  · rintro z ⟨hzP, hzx, hzy⟩
    rw [hmin_eq] at hzx hzy
    have hz_eq : (⟨z, hzP⟩ : flatHull ({u, o, w} : Set X)) =
        (B.coordChart hAP).symm (B.coordX hAP ⟨z, hzP⟩, B.coordY hAP ⟨z, hzP⟩) :=
      ((B.coordChart hAP).symm_apply_apply ⟨z, hzP⟩).symm
    have h0 : M.zero = B.oDiag hAP := rfl
    have h1 : M.one = B.eDiag hAP := rfl
    rcases hzx with hx0 | hx1 <;> rcases hzy with hy0 | hy1
    · right; left
      have : (⟨z, hzP⟩ : flatHull ({u, o, w} : Set X)) = B.o := by
        rw [hz_eq, hx0, hy0, h0, ← B.coordChart_o hAP, Equiv.symm_apply_apply]
      exact congrArg Subtype.val this
    · right; right; left
      have : (⟨z, hzP⟩ : flatHull ({u, o, w} : Set X)) = B.w := by
        rw [hz_eq, hx0, hy1, h0, h1, ← B.coordChart_w hAP, Equiv.symm_apply_apply]
      exact congrArg Subtype.val this
    · left
      have : (⟨z, hzP⟩ : flatHull ({u, o, w} : Set X)) = B.u := by
        rw [hz_eq, hx1, hy0, h0, h1, ← B.coordChart_u hAP, Equiv.symm_apply_apply]
      exact congrArg Subtype.val this
    · right; right; right
      have : (⟨z, hzP⟩ : flatHull ({u, o, w} : Set X)) = B.diunit hAP := by
        rw [hz_eq, hx1, hy1, h1, ← B.coordChart_diag hAP (B.eDiag hAP), Equiv.symm_apply_apply]
        rfl
      exact congrArg Subtype.val this
  · rintro z (rfl | rfl | rfl | rfl)
    · exact h.u_mem_minSubplane
    · exact h.o_mem_minSubplane
    · exact h.w_mem_minSubplane
    · exact h.diunit_mem_minSubplane

/-- Claim 28.5.10: In a unicharacteristic Playfair liner `X` of finite characteristic `p`,
if two minimal subplanes `Π_{abc}` and `Π_{uow}` intersect in a set of rank `> 2`, then
they coincide. -/
theorem IsPlayfairTriangle.minSubplane_eq_of_rank_inter_gt_two (hPf : IsPlayfair X)
    {p : ℕ} (huni : charRange (isAffine_of_isKParallel_one
      (isPlayfair_iff_isKParallel_one.mp hPf)) = {(p : Cardinal.{u})})
    {a b c u o w : X} (h₁ : IsPlayfairTriangle a b c) (h₂ : IsPlayfairTriangle u o w)
    (hrk : (2 : Cardinal.{u}) < rank (h₁.minSubplane ∩ h₂.minSubplane)) :
    h₁.minSubplane = h₂.minSubplane := by
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)
  have h3rk : IsKRanked X 3 := (isPlayfair_iff_unique_parallelogram.mp hPf).2.1
  have hEx3 : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3rk
  -- Extract a triangle `x y z` in `h₁.minSubplane ∩ h₂.minSubplane`.
  have hge3 : (3 : Cardinal.{u}) ≤ rank (h₁.minSubplane ∩ h₂.minSubplane) :=
    (by norm_num : (3 : Cardinal.{u}) ≤ 2 + 1).trans (cardinal_add_one_le_of_lt (by norm_num) hrk)
  have hex_tri : ∃ x ∈ h₁.minSubplane ∩ h₂.minSubplane,
      ∃ y ∈ h₁.minSubplane ∩ h₂.minSubplane,
      ∃ z ∈ h₁.minSubplane ∩ h₂.minSubplane, IsTriangle x y z := by
    have hne : (h₁.minSubplane ∩ h₂.minSubplane).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, rank_empty] at hge3
      exact not_lt.mpr hge3 (by norm_num)
    obtain ⟨x, hx⟩ := hne
    have hex_y : ∃ y ∈ h₁.minSubplane ∩ h₂.minSubplane, y ≠ x := by
      by_contra hall
      push Not at hall
      have hsub : h₁.minSubplane ∩ h₂.minSubplane ⊆ {x} := fun y hy => hall y hy
      have hle : rank (h₁.minSubplane ∩ h₂.minSubplane) ≤ 1 :=
        (rank_mono hsub).trans (by rw [rank_singleton])
      exact not_lt.mpr (hge3.trans hle) (by norm_num)
    obtain ⟨y, hy, hyx⟩ := hex_y
    have hex_z : ∃ z ∈ h₁.minSubplane ∩ h₂.minSubplane, z ∉ line x y := by
      by_contra hall
      push Not at hall
      have hsub : h₁.minSubplane ∩ h₂.minSubplane ⊆ line x y := fun z hz => hall z hz
      have hle : rank (h₁.minSubplane ∩ h₂.minSubplane) ≤ 2 :=
        (rank_mono hsub).trans (by
          rw [(isLine_iff_isFlat_and_rank_eq_two (line x y)).mp ⟨x, y, hyx.symm, rfl⟩ |>.2])
      exact not_lt.mpr (hge3.trans hle) (by norm_num)
    obtain ⟨z, hz, hzxy⟩ := hex_z
    have hPl : IsPlane (flatHull (insert z (line x y))) :=
      isPlane_flatHull_insert ⟨x, y, hyx.symm, rfl⟩ hzxy
    have htri : IsTriangle x y z := by
      change rank ({x, y, z} : Set X) = 3
      rw [← rank_flatHull]
      have heq : flatHull ({x, y, z} : Set X) = flatHull (insert z (line x y)) := by
        rw [← flatHull_pair x y, flatHull_insert_flatHull]
        congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [heq]
      exact hPl.2
    exact ⟨x, hx, y, hy, z, hz, htri⟩
  obtain ⟨x, hx, y, hy, z, hz, htri⟩ := hex_tri
  have h₃ : IsPlayfairTriangle x y z := isPlayfairTriangle_of_isPlayfair hPf htri
  have hc₁ : h₁.toTernar.char = (p : Cardinal.{u}) := by
    have hm : triangleChar hAff a b c h₁.isTriangle ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
      huni ▸ ⟨a, b, c, h₁.isTriangle, rfl⟩
    rwa [triangleChar_of_isPlayfairTriangle hAff h₁] at hm
  have hc₂ : h₂.toTernar.char = (p : Cardinal.{u}) := by
    have hm : triangleChar hAff u o w h₂.isTriangle ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
      huni ▸ ⟨u, o, w, h₂.isTriangle, rfl⟩
    rwa [triangleChar_of_isPlayfairTriangle hAff h₂] at hm
  have hc₃ : h₃.toTernar.char = (p : Cardinal.{u}) := by
    have hm : triangleChar hAff x y z h₃.isTriangle ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
      huni ▸ ⟨x, y, z, h₃.isTriangle, rfl⟩
    rwa [triangleChar_of_isPlayfairTriangle hAff h₃] at hm
  have hp2 : 2 ≤ p := by
    have h2le := two_le_ternar_char h₁.toTernar
    rw [hc₁] at h2le
    exact_mod_cast h2le
  by_cases hp_eq2 : p = 2
  · -- Boolean case `p = 2`: every minimal subplane is a 4-element Boolean parallelogram.
    have hchar2 : ∀ {r s t : X} (h : IsPlayfairTriangle r s t), h.toTernar.char = 2 := by
      intro r s t h
      have hm : triangleChar hAff r s t h.isTriangle ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
        huni ▸ ⟨r, s, t, h.isTriangle, rfl⟩
      rw [triangleChar_of_isPlayfairTriangle hAff h, hp_eq2] at hm
      exact_mod_cast hm
    have hBool : IsBoolean X :=
      (isBoolean_iff_charRange_eq_singleton_two hPf ⟨a, b, c, h₁.isTriangle⟩).mpr
        (by rw [huni, hp_eq2]; norm_num)
    have hsub_of : ∀ {r s t : X} (h : IsPlayfairTriangle r s t),
        x ∈ h.minSubplane → y ∈ h.minSubplane → z ∈ h.minSubplane →
        h₃.minSubplane = h.minSubplane := by
      intro r s t h hxH hyH hzH
      have hquad := h.minSubplane_eq_quad_of_char_two (hchar2 h)
      have hquad3 := h₃.minSubplane_eq_quad_of_char_two (hchar2 h₃)
      -- Both `h.minSubplane` and `h₃.minSubplane` are 4-element sets.
      -- `x, y, z` are 3 distinct elements of `h.minSubplane`, and the 4th element `d` of
      -- `h.minSubplane` forms a Boolean parallelogram with `x, y, z`.
      set e := (h.toAffineBase.diunit h.isAffinePlane).1
      have hpar_h : IsParallelogram r s t e := by
        have hp := h.toAffineBase.isParallelogram_diunit h.isAffinePlane
        have hval : IsFlatFun (Subtype.val : flatHull ({r, s, t} : Set X) → X) := by
          refine ⟨fun A hA => ?_, fun A hA p₁ hp₁ p₂ hp₂ q hq => hA p₁.1 hp₁ p₂.1 hp₂ hq⟩
          rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ q hq
          exact ⟨⟨q, isFlat_flatHull _ p₁.1 p₁.2 p₂.1 p₂.2 hq⟩, hA p₁ hp₁ p₂ hp₂ hq, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h' := hval.isParallel_image hp.1
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)] at h'
        · intro heq; apply hp.2.1; apply Set.image_injective.mpr Subtype.val_injective
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)]
        · have h' := hval.isParallel_image hp.2.2.1
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)] at h'
        · intro heq; apply hp.2.2.2; apply Set.image_injective.mpr Subtype.val_injective
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)]
      have hbp_h : IsBooleanParallelogram r s t e :=
        (isBoolean_iff_forall_parallelogram_boolean h3rk).mp hBool r s t e hpar_h
      -- Every pair of disjoint 2-element subsets of `{r, s, t, e}` spans parallel lines.
      have hpar_all : ∀ p₁ p₂ p₃ p₄ : X,
          ({p₁, p₂, p₃, p₄} : Set X) = {r, s, t, e} →
          p₁ ≠ p₂ → p₁ ≠ p₃ → p₁ ≠ p₄ → p₂ ≠ p₃ → p₂ ≠ p₄ → p₃ ≠ p₄ →
          IsParallelogram p₁ p₂ p₃ p₄ := by
        intro p₁ p₂ p₃ p₄ hset h12 h13 h14 h23 h24 h34
        have hdisj : ∀ q₁ q₂ q₃ q₄ : X,
            ({q₁, q₂, q₃, q₄} : Set X) = {r, s, t, e} →
            q₁ ≠ q₂ → q₁ ≠ q₃ → q₁ ≠ q₄ → q₂ ≠ q₃ → q₂ ≠ q₄ → q₃ ≠ q₄ →
            line q₁ q₂ ∩ line q₃ q₄ = ∅ := by
          intro q₁ q₂ q₃ q₄ hs h12 h13 h14 h23 h24 h34
          have hmem : ∀ q ∈ ({q₁, q₂, q₃, q₄} : Set X), q ∈ ({r, s, t, e} : Set X) :=
            fun q hq => hs ▸ hq
          have h1 := hmem q₁ (by simp)
          have h2 := hmem q₂ (by simp)
          have h3 := hmem q₃ (by simp)
          have h4 := hmem q₄ (by simp)
          have h_rs_te : line r s ∩ line t e = ∅ := hbp_h.1.inter_ab_cd
          have h_st_re : line s t ∩ line r e = ∅ := hbp_h.1.inter_bc_ad
          have h_rt_se : line r t ∩ line s e = ∅ := by
            rcases (isParallel_lines_iff h3rk
              ⟨r, t, hbp_h.1.isTriangle_abc.ne_ac, rfl⟩
              ⟨s, e, hbp_h.1.isTriangle_bcd.ne_ac, rfl⟩).mp hbp_h.2 with ⟨_, heq | hdisj⟩
            · exfalso
              have : s ∈ line r t := heq ▸ refl_left s e
              exact hbp_h.1.isTriangle_abc.not_mem_line_ac this
            · exact hdisj
          have hpair : ∀ {a b u v : X},
              (a = u ∨ a = v) → (b = u ∨ b = v) → a ≠ b → line a b = line u v := by
            rintro a b u v (rfl | rfl) (rfl | rfl) hab
            · exact absurd rfl hab
            · rfl
            · exact line_comm _ _
            · exact absurd rfl hab
          have hsplit : ∀ {x : X}, (x = r ∨ x = s ∨ x = t ∨ x = e) →
              x ≠ q₁ → x ≠ q₂ →
              (q₁ = r ∧ q₂ = s ∨ q₁ = s ∧ q₂ = r → x = t ∨ x = e) ∧
              (q₁ = r ∧ q₂ = t ∨ q₁ = t ∧ q₂ = r → x = s ∨ x = e) ∧
              (q₁ = r ∧ q₂ = e ∨ q₁ = e ∧ q₂ = r → x = s ∨ x = t) ∧
              (q₁ = s ∧ q₂ = t ∨ q₁ = t ∧ q₂ = s → x = r ∨ x = e) ∧
              (q₁ = s ∧ q₂ = e ∨ q₁ = e ∧ q₂ = s → x = r ∨ x = t) ∧
              (q₁ = t ∧ q₂ = e ∨ q₁ = e ∧ q₂ = t → x = r ∨ x = s) := by
            intro x hx hxq₁ hxq₂
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                rcases hx with rfl | rfl | rfl | rfl <;>
                first
                | exact absurd rfl hxq₁
                | exact absurd rfl hxq₂
                | exact Or.inl rfl
                | exact Or.inr rfl)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3 h4
          have hs3 := hsplit h3 h13.symm h23.symm
          have hs4 := hsplit h4 h14.symm h24.symm
          rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl
          · exact absurd rfl h12
          · rw [hpair (hs3.1 (Or.inl ⟨rfl, rfl⟩)) (hs4.1 (Or.inl ⟨rfl, rfl⟩)) h34]; exact h_rs_te
          · rw [hpair (hs3.2.1 (Or.inl ⟨rfl, rfl⟩)) (hs4.2.1 (Or.inl ⟨rfl, rfl⟩)) h34]
            exact h_rt_se
          · rw [hpair (hs3.2.2.1 (Or.inl ⟨rfl, rfl⟩)) (hs4.2.2.1 (Or.inl ⟨rfl, rfl⟩)) h34,
              Set.inter_comm]
            exact h_st_re
          · rw [hpair (hs3.1 (Or.inr ⟨rfl, rfl⟩)) (hs4.1 (Or.inr ⟨rfl, rfl⟩)) h34, line_comm]
            exact h_rs_te
          · exact absurd rfl h12
          · rw [hpair (hs3.2.2.2.1 (Or.inl ⟨rfl, rfl⟩)) (hs4.2.2.2.1 (Or.inl ⟨rfl, rfl⟩)) h34]
            exact h_st_re
          · rw [hpair (hs3.2.2.2.2.1 (Or.inl ⟨rfl, rfl⟩)) (hs4.2.2.2.2.1 (Or.inl ⟨rfl, rfl⟩)) h34,
              Set.inter_comm]
            exact h_rt_se
          · rw [hpair (hs3.2.1 (Or.inr ⟨rfl, rfl⟩)) (hs4.2.1 (Or.inr ⟨rfl, rfl⟩)) h34, line_comm]
            exact h_rt_se
          · rw [hpair (hs3.2.2.2.1 (Or.inr ⟨rfl, rfl⟩)) (hs4.2.2.2.1 (Or.inr ⟨rfl, rfl⟩)) h34,
              line_comm]
            exact h_st_re
          · exact absurd rfl h12
          · rw [hpair (hs3.2.2.2.2.2 (Or.inl ⟨rfl, rfl⟩)) (hs4.2.2.2.2.2 (Or.inl ⟨rfl, rfl⟩)) h34,
              Set.inter_comm]
            exact h_rs_te
          · rw [hpair (hs3.2.2.1 (Or.inr ⟨rfl, rfl⟩)) (hs4.2.2.1 (Or.inr ⟨rfl, rfl⟩)) h34,
              line_comm, Set.inter_comm]
            exact h_st_re
          · rw [hpair (hs3.2.2.2.2.1 (Or.inr ⟨rfl, rfl⟩)) (hs4.2.2.2.2.1 (Or.inr ⟨rfl, rfl⟩)) h34,
              line_comm, Set.inter_comm]
            exact h_rt_se
          · rw [hpair (hs3.2.2.2.2.2 (Or.inr ⟨rfl, rfl⟩)) (hs4.2.2.2.2.2 (Or.inr ⟨rfl, rfl⟩)) h34,
              line_comm, Set.inter_comm]
            exact h_rs_te
          · exact absurd rfl h12
        rw [isParallelogram_iff_of_isKRanked_three h3rk]
        refine ⟨hdisj p₁ p₂ p₃ p₄ hset h12 h13 h14 h23 h24 h34,
          hdisj p₂ p₃ p₁ p₄ (by rw [← hset]; ext q; simp; tauto)
            h23 h12.symm h24 h13.symm h34 h14,
          by rw [hset]; exact hbp_h.1.rank_le_three⟩
      -- Find the 4th element `d` of `h.minSubplane \ {x, y, z}`.
      have hcard_h : #h.minSubplane = 4 := by
        rw [h.mk_minSubplane, hchar2 h]; norm_num
      have hex_d : ∃ d ∈ h.minSubplane, d ≠ x ∧ d ≠ y ∧ d ≠ z := by
        by_contra hall
        push Not at hall
        have hsub : h.minSubplane ⊆ {x, y, z} := fun d hd => by
          by_cases hdx : d = x
          · exact Or.inl hdx
          · by_cases hdy : d = y
            · exact Or.inr (Or.inl hdy)
            · exact Or.inr (Or.inr (hall d hd hdx hdy))
        have hle : #h.minSubplane ≤ 3 :=
          (Cardinal.mk_le_mk_of_subset hsub).trans (mk_triple_le_three x y z)
        rw [hcard_h] at hle
        exact not_lt.mpr hle (by norm_num)
      obtain ⟨d, hdH, hdx, hdy, hdz⟩ := hex_d
      have hset_eq : ({x, y, z, d} : Set X) = {r, s, t, e} := by
        rw [← hquad]
        apply Set.Subset.antisymm
        · rintro q (rfl | rfl | rfl | rfl) <;> assumption
        · intro q hq
          by_contra hqnot
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hqnot
          have h5 : (5 : Cardinal.{u}) ≤ #h.minSubplane := by
            have h4 : #({x, y, z, d} : Set X) = 4 :=
              mk_quad_eq_four htri.ne_ab htri.ne_ac hdx.symm htri.ne_bc hdy.symm hdz.symm
            have hsub : insert q ({x, y, z, d} : Set X) ⊆ h.minSubplane :=
              Set.insert_subset hq (Set.insert_subset hxH (Set.insert_subset hyH
                (Set.pair_subset hzH hdH)))
            calc (5 : Cardinal.{u}) = 4 + 1 := by norm_num
              _ = #({x, y, z, d} : Set X) + 1 := by rw [h4]
              _ = #(insert q ({x, y, z, d} : Set X) : Set X) :=
                (Cardinal.mk_insert (by
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  exact hqnot)).symm
              _ ≤ #h.minSubplane := Cardinal.mk_le_mk_of_subset hsub
          rw [hcard_h] at h5
          exact not_lt.mpr h5 (by norm_num)
      have hpar_d : IsParallelogram x y z d :=
        hpar_all x y z d hset_eq htri.ne_ab htri.ne_ac hdx.symm htri.ne_bc hdy.symm hdz.symm
      set e₃ := (h₃.toAffineBase.diunit h₃.isAffinePlane).1
      have hpar_e₃ : IsParallelogram x y z e₃ := by
        have hp := h₃.toAffineBase.isParallelogram_diunit h₃.isAffinePlane
        have hval : IsFlatFun (Subtype.val : flatHull ({x, y, z} : Set X) → X) := by
          refine ⟨fun A hA => ?_, fun A hA p₁ hp₁ p₂ hp₂ q hq => hA p₁.1 hp₁ p₂.1 hp₂ hq⟩
          rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ q hq
          exact ⟨⟨q, isFlat_flatHull _ p₁.1 p₁.2 p₂.1 p₂.2 hq⟩, hA p₁ hp₁ p₂ hp₂ hq, rfl⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h' := hval.isParallel_image hp.1
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)] at h'
        · intro heq; apply hp.2.1; apply Set.image_injective.mpr Subtype.val_injective
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)]
        · have h' := hval.isParallel_image hp.2.2.1
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)] at h'
        · intro heq; apply hp.2.2.2; apply Set.image_injective.mpr Subtype.val_injective
          rwa [val_image_line_of_isFlat (isFlat_flatHull _),
            val_image_line_of_isFlat (isFlat_flatHull _)]
      have hde₃ : d = e₃ :=
        ((isPlayfair_iff_unique_parallelogram.mp hPf).2.2 x y z htri).unique hpar_d hpar_e₃
      rw [hquad3, hquad, ← hde₃, hset_eq]
    exact (hsub_of h₁ hx.1 hy.1 hz.1).symm.trans (hsub_of h₂ hx.2 hy.2 hz.2)
  · -- General case `p > 2`: apply Theorem 28.4.10.
    have hp_gt2 : (2 : Cardinal.{u}) < (p : Cardinal.{u}) := by
      exact_mod_cast (show 2 < p by omega)
    have hsub₁ : h₃.minSubplane ⊆ h₁.minSubplane :=
      h₃.minSubplane_subset_of_isPlayfair_isClosed
        (h₁.minSubplane_isAffinePlane (hc₁ ▸ hp_gt2)).isPlayfair
        h₁.minSubplane_isClosed hx.1 hy.1 hz.1
    have hsub₂ : h₃.minSubplane ⊆ h₂.minSubplane :=
      h₃.minSubplane_subset_of_isPlayfair_isClosed
        (h₂.minSubplane_isAffinePlane (hc₂ ▸ hp_gt2)).isPlayfair
        h₂.minSubplane_isClosed hx.2 hy.2 hz.2
    have hfin₁ : h₁.minSubplane.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, h₁.mk_minSubplane, hc₁, ← Nat.cast_pow]
      exact Cardinal.natCast_lt_aleph0
    have hfin₂ : h₂.minSubplane.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, h₂.mk_minSubplane, hc₂, ← Nat.cast_pow]
      exact Cardinal.natCast_lt_aleph0
    have hcard_eq₁ : #h₃.minSubplane = #h₁.minSubplane := by
      rw [h₃.mk_minSubplane, h₁.mk_minSubplane, hc₃, hc₁]
    have hcard_eq₂ : #h₃.minSubplane = #h₂.minSubplane := by
      rw [h₃.mk_minSubplane, h₂.mk_minSubplane, hc₃, hc₂]
    have heq₁ : h₃.minSubplane = h₁.minSubplane := by
      have : Fintype h₁.minSubplane := hfin₁.fintype
      have : Fintype h₃.minSubplane := (hfin₁.subset hsub₁).fintype
      have hnat : Fintype.card h₃.minSubplane = Fintype.card h₁.minSubplane := by
        rw [← Nat.cast_inj (R := Cardinal.{u}), ← Cardinal.mk_fintype, ← Cardinal.mk_fintype]
        exact hcard_eq₁
      have hbij : Function.Bijective
        (fun q : h₃.minSubplane => (⟨q.1, hsub₁ q.2⟩ : h₁.minSubplane)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hab => Subtype.ext (congrArg (fun z : h₁.minSubplane => z.1) hab), hnat⟩
      apply Set.Subset.antisymm hsub₁
      intro q hq
      obtain ⟨r, hr⟩ := hbij.2 ⟨q, hq⟩
      have hr' : r.1 = q := congrArg (fun z : h₁.minSubplane => z.1) hr
      exact hr' ▸ r.2
    have heq₂ : h₃.minSubplane = h₂.minSubplane := by
      have : Fintype h₂.minSubplane := hfin₂.fintype
      have : Fintype h₃.minSubplane := (hfin₂.subset hsub₂).fintype
      have hnat : Fintype.card h₃.minSubplane = Fintype.card h₂.minSubplane := by
        rw [← Nat.cast_inj (R := Cardinal.{u}), ← Cardinal.mk_fintype, ← Cardinal.mk_fintype]
        exact hcard_eq₂
      have hbij : Function.Bijective
        (fun q : h₃.minSubplane => (⟨q.1, hsub₂ q.2⟩ : h₂.minSubplane)) :=
        (Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun a b hab => Subtype.ext (congrArg (fun z : h₂.minSubplane => z.1) hab), hnat⟩
      apply Set.Subset.antisymm hsub₂
      intro q hq
      obtain ⟨r, hr⟩ := hbij.2 ⟨q, hq⟩
      have hr' : r.1 = q := congrArg (fun z : h₂.minSubplane => z.1) hr
      exact hr' ▸ r.2
    exact heq₁.symm.trans heq₂

/-- Proposition 28.5.9: If `X` is a unicharacteristic affine liner of finite order `n` and
characteristic `p`, then `p ∣ n` and `p - 1 ∣ n - 1`. -/
theorem IsUnicharacteristic.char_dvd_order_and_sub_one_dvd (hAff : IsAffine X) {n p : ℕ}
    (hord : affineLineOrder X hAff = (n : Cardinal.{u}))
    (huni : charRange hAff = {(p : Cardinal.{u})}) :
    p ∣ n ∧ (p - 1) ∣ (n - 1) := by
  -- Extract a triangle from `charRange hAff = {p}`.
  have hex_tri : ∃ u o w : X, IsTriangle u o w := by
    have hp_mem : (p : Cardinal.{u}) ∈ charRange hAff := huni.symm ▸ rfl
    obtain ⟨u, o, w, ht, _⟩ := hp_mem
    exact ⟨u, o, w, ht⟩
  by_cases hPf : IsPlayfair X
  · -- Playfair case: partition a line `L` into blocks of size `p`, and `L \ {o}` into blocks
    -- of size `p - 1`.
    have h2bal : IsKBalancedWith X 2 (n : Cardinal.{u}) :=
      hord ▸ isKBalancedWith_two_affineLineOrder hAff
    obtain ⟨u₀, o₀, w₀, ht₀⟩ := hex_tri
    have hPfT₀ : IsPlayfairTriangle u₀ o₀ w₀ := isPlayfairTriangle_of_isPlayfair hPf ht₀
    have h3rk : IsKRanked X 3 := (isPlayfair_iff_unique_parallelogram.mp hPf).2.1
    -- Helper: for any Playfair triangle `h`, `char = p`.
    have hchar_eq : ∀ {a b c : X} (h : IsPlayfairTriangle a b c),
        h.toTernar.char = (p : Cardinal.{u}) := by
      intro a b c h
      have hm : triangleChar hAff a b c h.isTriangle ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
        huni ▸ ⟨a, b, c, h.isTriangle, rfl⟩
      rwa [triangleChar_of_isPlayfairTriangle hAff h] at hm
    -- Part 1: `p ∣ n`.
    have hp_dvd : p ∣ n := by
      -- Take `Λ = line o₀ u₀` and `L = parallelThrough ... w₀` in `flatHull {u₀, o₀, w₀}`.
      let P₀ := flatHull ({u₀, o₀, w₀} : Set X)
      let B₀ := hPfT₀.toAffineBase
      let hAP₀ := hPfT₀.isAffinePlane
      let L_sub : Set P₀ := parallelThrough hAP₀ B₀.isLine_horizAxis B₀.w
      have hL_sub_spec := parallelThrough_spec hAP₀ B₀.isLine_horizAxis B₀.w
      let L : Set X := Subtype.val '' L_sub
      have hL_line : IsLine L := by
        obtain ⟨a, b, hab, hEq⟩ := hL_sub_spec.1
        exact ⟨a.1, b.1, fun h => hab (Subtype.ext h), by
          dsimp only [L, L_sub]
          rw [hEq, val_image_line_of_isFlat (isFlat_flatHull _)]⟩
      have hL_fin : L.Finite := by
        rw [← Cardinal.lt_aleph0_iff_set_finite, h2bal.mk_line hL_line]
        exact Cardinal.natCast_lt_aleph0
      classical
      let SL : Finset X := hL_fin.toFinset
      have hSL_card : SL.card = n := by
        have h1 : (SL.card : Cardinal.{u}) = #L := by
          rw [← Cardinal.mk_coe_finset]
          exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ => hL_fin.mem_toFinset)
        rw [h2bal.mk_line hL_line] at h1
        exact_mod_cast h1
      -- Every `x ∈ L` is outside `line o₀ u₀`, so `u₀ o₀ x` is a Playfair triangle.
      have hx_not_Λ : ∀ x ∈ L, x ∉ line o₀ u₀ := by
        rintro _ ⟨x, hxL, rfl⟩ hxΛ
        have hdisj : L_sub ∩ line B₀.o B₀.u = ∅ := by
          rcases (hAP₀.isParallel_iff hL_sub_spec.1 B₀.isLine_horizAxis).mp hL_sub_spec.2.2 with
            heq | hdisj
          · exfalso
            have hwΛ : B₀.w ∈ line B₀.o B₀.u := heq ▸ hL_sub_spec.2.1
            exact ht₀.not_mem_line_ab (by rw [line_comm]; exact hwΛ)
          · exact hdisj
        exact not_mem_of_inter_eq_empty hdisj hxL hxΛ
      have htri_x : ∀ x ∈ L, IsPlayfairTriangle u₀ o₀ x := by
        intro x hx
        have hPl : IsPlane (flatHull (insert x (line o₀ u₀))) :=
          isPlane_flatHull_insert ⟨o₀, u₀, ht₀.ne_ab.symm, rfl⟩ (hx_not_Λ x hx)
        have htri : IsTriangle u₀ o₀ x := by
          change rank ({u₀, o₀, x} : Set X) = 3
          rw [← rank_flatHull]
          have heq : flatHull ({u₀, o₀, x} : Set X) = flatHull (insert x (line o₀ u₀)) := by
            rw [← flatHull_pair o₀ u₀, flatHull_insert_flatHull]
            congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [heq]; exact hPl.2
        exact isPlayfairTriangle_of_isPlayfair hPf htri
      -- For each `x ∈ SL`, let `f x = SL.filter (· ∈ (htri_x x _).minSubplane)`.
      let f : X → Finset X := fun x =>
        if hx : x ∈ L then SL.filter (fun y => y ∈ (htri_x x hx).minSubplane) else ∅
      rw [← hSL_card]
      refine dvd_card_of_partition SL f p ?_ ?_ ?_ ?_
      · intro x hxS
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp hxS
        simp only [f, dite_eq_left hxL, Finset.mem_filter]
        exact ⟨hxS, (htri_x x hxL).w_mem_minSubplane⟩
      · intro x hxS
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp hxS
        simp only [f, dite_eq_left hxL]
        exact Finset.filter_subset _ _
      · intro x hxS y hyf
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp hxS
        simp only [f, dite_eq_left hxL, Finset.mem_filter] at hyf
        have hyL : y ∈ L := hL_fin.mem_toFinset.mp hyf.1
        have hmin_eq : (htri_x y hyL).minSubplane = (htri_x x hxL).minSubplane := by
          apply IsPlayfairTriangle.minSubplane_eq_of_rank_inter_gt_two hPf huni
          have hsub : ({u₀, o₀, y} : Set X) ⊆
              (htri_x y hyL).minSubplane ∩ (htri_x x hxL).minSubplane := by
            rintro t (rfl | rfl | rfl)
            · exact ⟨(htri_x y hyL).u_mem_minSubplane, (htri_x x hxL).u_mem_minSubplane⟩
            · exact ⟨(htri_x y hyL).o_mem_minSubplane, (htri_x x hxL).o_mem_minSubplane⟩
            · exact ⟨(htri_x t hyL).w_mem_minSubplane, hyf.2⟩
          calc (2 : Cardinal.{u}) < 3 := by norm_num
            _ = rank ({u₀, o₀, y} : Set X) := (htri_x y hyL).isTriangle.symm
            _ ≤ rank ((htri_x y hyL).minSubplane ∩ (htri_x x hxL).minSubplane) := rank_mono hsub
        simp only [f, dite_eq_left hyL, dite_eq_left hxL, hmin_eq]
      · intro x hxS
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp hxS
        simp only [f, dite_eq_left hxL]
        -- `L ∩ (htri_x x hxL).minSubplane` is in bijection with
        -- `(htri_x x hxL).toTernar.minSubternar`.
        let hxT := htri_x x hxL
        let Bx := hxT.toAffineBase
        let hAPx := hxT.isAffinePlane
        let Px := flatHull ({u₀, o₀, x} : Set X)
        have hPx_eq : Px = P₀ := by
          have hP₀ : IsPlane P₀ := by
            refine ⟨isFlat_flatHull _, ?_⟩
            rw [rank_flatHull]; exact ht₀
          obtain ⟨xP, _, rfl⟩ := hxL
          exact (plane_eq_flatHull_triple h3rk hP₀
            (subset_flatHull _ (Or.inl rfl)) (subset_flatHull _ (Or.inr (Or.inl rfl)))
            ht₀.ne_ab xP.2 (by rw [line_comm]; exact hx_not_Λ xP.1 ⟨xP, ‹_›, rfl⟩)).symm
        -- `L` is the horizontal line through `Bx.w` in `Px`, i.e., `coordY = 1`.
        have hL_eq_horiz : L = Subtype.val '' (Bx.horizLine hAPx Bx.w) := by
          have hL_sub_Px : L ⊆ Px := by
            rw [hPx_eq]; rintro _ ⟨q, _, rfl⟩; exact q.2
          let L' : Set Px := Subtype.val ⁻¹' L
          have hL'_img : Subtype.val '' L' = L := by
            ext q; constructor
            · rintro ⟨r, hr, rfl⟩; exact hr
            · intro hq; exact ⟨⟨q, hL_sub_Px hq⟩, hq, rfl⟩
          have hL'_line : IsLine L' := by
            obtain ⟨a, b, hab, hEq⟩ := hL_line
            have ha : a ∈ Px := hL_sub_Px (hEq ▸ refl_left a b)
            have hb : b ∈ Px := hL_sub_Px (hEq ▸ refl_right a b)
            refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h => hab (congrArg Subtype.val h), ?_⟩
            apply Set.image_injective.mpr Subtype.val_injective
            rw [val_image_line_of_isFlat (isFlat_flatHull _), hL'_img, hEq]
          have hL'_par : IsParallel L' (line Bx.o Bx.u) := by
            rw [hAPx.isParallel_iff hL'_line Bx.isLine_horizAxis]
            right
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro q ⟨hqL, hqΛ⟩
            exact hx_not_Λ q.1 hqL hqΛ
          have hL'_eq : L' = Bx.horizLine hAPx Bx.w :=
            parallelThrough_unique hAPx Bx.isLine_horizAxis hL'_line hxL hL'_par
          rw [← hL'_img, hL'_eq]
        have heq_card : #(SL.filter (fun y => y ∈ hxT.minSubplane) : Set X) =
            #hxT.toTernar.minSubternar := by
          let e : hxT.toTernar.minSubternar ≃
              (SL.filter (fun y => y ∈ hxT.minSubplane) : Set X) :=
            Equiv.ofBijective
              (fun t => ⟨((Bx.coordChart hAPx).symm (t.1, Bx.eDiag hAPx)).1, by
                rw [Finset.mem_coe, Finset.mem_filter, hL_fin.mem_toFinset]
                have hc := (Bx.coordChart hAPx).apply_symm_apply (t.1, Bx.eDiag hAPx)
                have hcx : Bx.coordX hAPx ((Bx.coordChart hAPx).symm (t.1, Bx.eDiag hAPx)) = t.1 :=
                  congrArg Prod.fst hc
                have hcy : Bx.coordY hAPx ((Bx.coordChart hAPx).symm (t.1, Bx.eDiag hAPx)) =
                    Bx.eDiag hAPx := congrArg Prod.snd hc
                refine ⟨?_, ⟨((Bx.coordChart hAPx).symm (t.1, Bx.eDiag hAPx)).2,
                  by rw [hcx]; exact t.2,
                  by rw [hcy]; exact hxT.toTernar.isSubternar_minSubternar.one_mem⟩⟩
                rw [hL_eq_horiz]
                refine ⟨(Bx.coordChart hAPx).symm (t.1, Bx.eDiag hAPx), ?_, rfl⟩
                have hhw : Bx.horizLine hAPx Bx.w = Bx.horizLine hAPx (Bx.eDiag hAPx).1 := by
                  have hcw : Bx.coordY hAPx Bx.w = Bx.eDiag hAPx :=
                    congrArg Prod.snd (Bx.coordChart_w hAPx)
                  rw [Bx.horizLine_eq_setOf_snd hAPx (Bx.eDiag hAPx)]
                  have hw_mem : Bx.w ∈ Bx.horizLine hAPx (Bx.eDiag hAPx).1 := by
                    rw [Bx.horizLine_eq_setOf_snd hAPx (Bx.eDiag hAPx)]; exact hcw
                  exact (Bx.horizLine_eq_of_mem hAPx hw_mem).trans
                    (Bx.horizLine_eq_setOf_snd hAPx (Bx.eDiag hAPx))
                rw [hhw, Bx.horizLine_eq_setOf_snd hAPx (Bx.eDiag hAPx)]
                exact hcy⟩)
              ⟨by
                intro t₁ t₂ h
                dsimp only at h
                have h1 : (Bx.coordChart hAPx).symm (t₁.1, Bx.eDiag hAPx) =
                    (Bx.coordChart hAPx).symm (t₂.1, Bx.eDiag hAPx) :=
                  Subtype.ext (Subtype.mk.inj h)
                exact Subtype.ext (congrArg Prod.fst ((Bx.coordChart hAPx).symm.injective h1)),
               by
                rintro ⟨q, hq⟩
                rw [Finset.mem_coe, Finset.mem_filter, hL_fin.mem_toFinset] at hq
                obtain ⟨hqL, ⟨hqP, hqx, hqy⟩⟩ := hq
                rw [hL_eq_horiz] at hqL
                obtain ⟨q', hq'H, hq'eq⟩ := hqL
                have hq'_eq : q' = ⟨q, hqP⟩ := Subtype.ext hq'eq
                subst hq'_eq
                have hcy : Bx.coordY hAPx ⟨q, hqP⟩ = Bx.eDiag hAPx := by
                  have hcw : Bx.coordY hAPx Bx.w = Bx.eDiag hAPx :=
                    congrArg Prod.snd (Bx.coordChart_w hAPx)
                  have hw_mem : Bx.w ∈ Bx.horizLine hAPx (Bx.eDiag hAPx).1 := by
                    rw [Bx.horizLine_eq_setOf_snd hAPx (Bx.eDiag hAPx)]; exact hcw
                  rw [Bx.horizLine_eq_of_mem hAPx hw_mem,
                    Bx.horizLine_eq_setOf_snd hAPx (Bx.eDiag hAPx)] at hq'H
                  exact hq'H
                refine ⟨⟨Bx.coordX hAPx ⟨q, hqP⟩, hqx⟩, Subtype.ext ?_⟩
                have hchart : (Bx.coordChart hAPx).symm (Bx.coordX hAPx ⟨q, hqP⟩, Bx.eDiag hAPx) =
                    ⟨q, hqP⟩ := by
                  rw [← hcy]
                  exact (Bx.coordChart hAPx).symm_apply_apply ⟨q, hqP⟩
                exact congrArg (Subtype.val : Px → X) hchart⟩
          exact (Cardinal.mk_congr e).symm
        change #(SL.filter (fun y => y ∈ hxT.minSubplane)) = _ at heq_card
        rw [Cardinal.mk_coe_finset] at heq_card
        change ((SL.filter (fun y => y ∈ hxT.minSubplane)).card : Cardinal.{u}) =
          hxT.toTernar.char at heq_card
        rw [hchar_eq hxT] at heq_card
        exact_mod_cast heq_card
    -- Part 2: `(p - 1) ∣ (n - 1)`.
    have hpm1_dvd : (p - 1) ∣ (n - 1) := by
      let L : Set X := line o₀ u₀
      have hL_line : IsLine L := ⟨o₀, u₀, ht₀.ne_ab.symm, rfl⟩
      have hL_fin : L.Finite := by
        rw [← Cardinal.lt_aleph0_iff_set_finite, h2bal.mk_line hL_line]
        exact Cardinal.natCast_lt_aleph0
      classical
      let SL' : Finset X := hL_fin.toFinset.erase o₀
      have ho₀_mem : o₀ ∈ hL_fin.toFinset := hL_fin.mem_toFinset.mpr (refl_left o₀ u₀)
      have hSL'_card : SL'.card = n - 1 := by
        rw [Finset.card_erase_of_mem ho₀_mem]
        have h1 : (hL_fin.toFinset.card : Cardinal.{u}) = #L := by
          rw [← Cardinal.mk_coe_finset]
          exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun _ => hL_fin.mem_toFinset)
        rw [h2bal.mk_line hL_line] at h1
        have hcard_L : hL_fin.toFinset.card = n := by exact_mod_cast h1
        rw [hcard_L]
      have htri_x : ∀ x ∈ L, x ≠ o₀ → IsPlayfairTriangle x o₀ w₀ := by
        intro x hxL hxo
        have hline_eq : line o₀ x = line o₀ u₀ :=
          line_eq_of_mem (refl_left o₀ u₀) hxL hxo.symm
        have hw_not : w₀ ∉ line o₀ x := by
          rw [hline_eq, line_comm]; exact ht₀.not_mem_line_ab
        have hPl : IsPlane (flatHull (insert w₀ (line o₀ x))) :=
          isPlane_flatHull_insert ⟨o₀, x, hxo.symm, rfl⟩ hw_not
        have htri : IsTriangle x o₀ w₀ := by
          change rank ({x, o₀, w₀} : Set X) = 3
          rw [← rank_flatHull]
          have heq : flatHull ({x, o₀, w₀} : Set X) = flatHull (insert w₀ (line o₀ x)) := by
            rw [← flatHull_pair o₀ x, flatHull_insert_flatHull]
            congr 1; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [heq]; exact hPl.2
        exact isPlayfairTriangle_of_isPlayfair hPf htri
      let f : X → Finset X := fun x =>
        if hx : x ∈ L ∧ x ≠ o₀ then SL'.filter (fun y => y ∈ (htri_x x hx.1 hx.2).minSubplane)
        else ∅
      rw [← hSL'_card]
      refine dvd_card_of_partition SL' f (p - 1) ?_ ?_ ?_ ?_
      · intro x hxS
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hxS)
        have hxo : x ≠ o₀ := Finset.ne_of_mem_erase hxS
        simp only [f, dite_eq_left (And.intro hxL hxo), Finset.mem_filter]
        exact ⟨hxS, (htri_x x hxL hxo).u_mem_minSubplane⟩
      · intro x hxS
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hxS)
        have hxo : x ≠ o₀ := Finset.ne_of_mem_erase hxS
        simp only [f, dite_eq_left (And.intro hxL hxo)]
        exact Finset.filter_subset _ _
      · intro x hxS y hyf
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hxS)
        have hxo : x ≠ o₀ := Finset.ne_of_mem_erase hxS
        simp only [f, dite_eq_left (And.intro hxL hxo), Finset.mem_filter] at hyf
        have hyL : y ∈ L := hL_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hyf.1)
        have hyo : y ≠ o₀ := Finset.ne_of_mem_erase hyf.1
        have hmin_eq : (htri_x y hyL hyo).minSubplane = (htri_x x hxL hxo).minSubplane := by
          apply IsPlayfairTriangle.minSubplane_eq_of_rank_inter_gt_two hPf huni
          have hsub : ({y, o₀, w₀} : Set X) ⊆
              (htri_x y hyL hyo).minSubplane ∩ (htri_x x hxL hxo).minSubplane := by
            rintro t (rfl | rfl | rfl)
            · exact ⟨(htri_x t hyL hyo).u_mem_minSubplane, hyf.2⟩
            · exact ⟨(htri_x y hyL hyo).o_mem_minSubplane, (htri_x x hxL hxo).o_mem_minSubplane⟩
            · exact ⟨(htri_x y hyL hyo).w_mem_minSubplane, (htri_x x hxL hxo).w_mem_minSubplane⟩
          calc (2 : Cardinal.{u}) < 3 := by norm_num
            _ = rank ({y, o₀, w₀} : Set X) := (htri_x y hyL hyo).isTriangle.symm
            _ ≤ rank ((htri_x y hyL hyo).minSubplane ∩ (htri_x x hxL hxo).minSubplane) :=
              rank_mono hsub
        simp only [f, dite_eq_left (And.intro hyL hyo), dite_eq_left (And.intro hxL hxo), hmin_eq]
      · intro x hxS
        have hxL : x ∈ L := hL_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hxS)
        have hxo : x ≠ o₀ := Finset.ne_of_mem_erase hxS
        simp only [f, dite_eq_left (And.intro hxL hxo)]
        let hxT := htri_x x hxL hxo
        let Bx := hxT.toAffineBase
        let hAPx := hxT.isAffinePlane
        let Px := flatHull ({x, o₀, w₀} : Set X)
        have hL_eq_horiz : L = Subtype.val '' (line Bx.o Bx.u) := by
          rw [val_image_line_of_isFlat (isFlat_flatHull _)]
          exact (line_eq_of_mem (refl_left o₀ u₀) hxL hxo.symm).symm
        have heq_card : #(SL'.filter (fun y => y ∈ hxT.minSubplane) : Set X) =
            #(hxT.toTernar.minSubternar \ {hxT.toTernar.zero} : Set _) := by
          let e : (hxT.toTernar.minSubternar \ {hxT.toTernar.zero} : Set _) ≃
              (SL'.filter (fun y => y ∈ hxT.minSubplane) : Set X) :=
            Equiv.ofBijective
              (fun t => ⟨((Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx)).1, by
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, hL_fin.mem_toFinset]
                have hc := (Bx.coordChart hAPx).apply_symm_apply (t.1, Bx.oDiag hAPx)
                have hcx : Bx.coordX hAPx ((Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx)) = t.1 :=
                  congrArg Prod.fst hc
                have hcy : Bx.coordY hAPx ((Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx)) =
                    Bx.oDiag hAPx := congrArg Prod.snd hc
                refine ⟨⟨?_, ?_⟩, ⟨((Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx)).2,
                  by rw [hcx]; exact t.2.1,
                  by rw [hcy]; exact hxT.toTernar.isSubternar_minSubternar.zero_mem⟩⟩
                · intro heq
                  have h' : (Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx) = Bx.o :=
                    Subtype.ext heq
                  have h'' := congrArg (fun q => (Bx.coordChart hAPx q).1) h'
                  rw [Equiv.apply_symm_apply, Bx.coordChart_o hAPx] at h''
                  exact t.2.2 h''
                · rw [hL_eq_horiz]
                  refine ⟨(Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx), ?_, rfl⟩
                  have himg := Bx.coordChart_image_horizAxis hAPx
                  have hmem : (t.1, Bx.oDiag hAPx) ∈
                      Bx.coordChart hAPx '' line Bx.o Bx.u := by
                    rw [himg]; rfl
                  obtain ⟨q, hq, hqeq⟩ := hmem
                  have : (Bx.coordChart hAPx).symm (t.1, Bx.oDiag hAPx) = q := by
                    rw [← hqeq, Equiv.symm_apply_apply]
                  exact this ▸ hq⟩)
              ⟨by
                intro t₁ t₂ h
                dsimp only at h
                have h1 : (Bx.coordChart hAPx).symm (t₁.1, Bx.oDiag hAPx) =
                    (Bx.coordChart hAPx).symm (t₂.1, Bx.oDiag hAPx) :=
                  Subtype.ext (Subtype.mk.inj h)
                exact Subtype.ext (congrArg Prod.fst ((Bx.coordChart hAPx).symm.injective h1)),
               by
                rintro ⟨q, hq⟩
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, hL_fin.mem_toFinset] at hq
                obtain ⟨⟨hqne, hqL⟩, ⟨hqP, hqx, hqy⟩⟩ := hq
                rw [hL_eq_horiz] at hqL
                obtain ⟨q', hq'H, hq'eq⟩ := hqL
                have hq'_eq : q' = ⟨q, hqP⟩ := Subtype.ext hq'eq
                subst hq'_eq
                have hcy : Bx.coordY hAPx ⟨q, hqP⟩ = Bx.oDiag hAPx := by
                  have hmem : Bx.coordChart hAPx ⟨q, hqP⟩ ∈
                      Bx.coordChart hAPx '' line Bx.o Bx.u := ⟨⟨q, hqP⟩, hq'H, rfl⟩
                  rw [Bx.coordChart_image_horizAxis hAPx] at hmem
                  exact hmem
                have hcx_ne : Bx.coordX hAPx ⟨q, hqP⟩ ≠ hxT.toTernar.zero := by
                  intro h0
                  apply hqne
                  have hchart : Bx.coordChart hAPx ⟨q, hqP⟩ = Bx.coordChart hAPx Bx.o := by
                    rw [Bx.coordChart_o hAPx]
                    exact Prod.ext h0 hcy
                  exact congrArg Subtype.val ((Bx.coordChart hAPx).injective hchart)
                refine ⟨⟨Bx.coordX hAPx ⟨q, hqP⟩, hqx, hcx_ne⟩, Subtype.ext ?_⟩
                have hchart : (Bx.coordChart hAPx).symm (Bx.coordX hAPx ⟨q, hqP⟩, Bx.oDiag hAPx) =
                    ⟨q, hqP⟩ := by
                  rw [← hcy]
                  exact (Bx.coordChart hAPx).symm_apply_apply ⟨q, hqP⟩
                exact congrArg (Subtype.val : Px → X) hchart⟩
          exact (Cardinal.mk_congr e).symm
        change #(SL'.filter (fun y => y ∈ hxT.minSubplane)) = _ at heq_card
        rw [Cardinal.mk_coe_finset,
          mk_sdiff_singleton_eq_sub_one hxT.toTernar.isSubternar_minSubternar.zero_mem] at heq_card
        change ((SL'.filter (fun y => y ∈ hxT.minSubplane)).card : Cardinal.{u}) =
          cardSubOne hxT.toTernar.char at heq_card
        rw [hchar_eq hxT, cardSubOne_nat] at heq_card
        exact_mod_cast heq_card
    exact ⟨hp_dvd, hpm1_dvd⟩
  · -- Non-Playfair case: `n ≤ 3` by Theorem 4.1.1, and every triangle has `char = n`.
    have hn_le3 : n ≤ 3 := by
      by_contra hgt
      have h4 : IsLong X 4 := by
        intro L hL
        rw [(isKBalancedWith_two_affineLineOrder hAff).mk_line hL, hord]
        exact_mod_cast (show 4 ≤ n by omega)
      exact hPf (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).1
    obtain ⟨u, o, w, ht⟩ := hex_tri
    have hp_eq_n : p = n := by
      by_cases hPfT : IsPlayfairTriangle u o w
      · have hord_diag : #(hPfT.toAffineBase.diag hPfT.isAffinePlane) = (n : Cardinal.{u}) :=
          (hPfT.mk_diag_eq_affineLineOrder hAff).trans hord
        have h3le : (3 : Cardinal.{u}) ≤ (n : Cardinal.{u}) := by
          have hL := hPfT.isLong_three hAff
          rw [← hord, ← (isKBalancedWith_two_affineLineOrder hAff).mk_line
            ⟨u, o, ht.ne_ab, rfl⟩]
          exact hL _ ⟨u, o, ht.ne_ab, rfl⟩
        have hn3 : n = 3 := by
          have : 3 ≤ n := by exact_mod_cast h3le
          omega
        have hm : triangleChar hAff u o w ht ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
          huni ▸ ⟨u, o, w, ht, rfl⟩
        rw [triangleChar_of_isPlayfairTriangle hAff hPfT] at hm
        have hchar_spec := hPfT.toTernar.char_eq_or_sq_eq_or_le
        rw [hm, hord_diag, hn3] at hchar_spec
        have hp2 : 2 ≤ p := by
          have := two_le_ternar_char hPfT.toTernar
          rw [hm] at this
          exact_mod_cast this
        rcases hchar_spec with h1 | h2 | h3
        · have : p = 3 := by exact_mod_cast h1
          omega
        · have : p ^ 2 = 3 := by exact_mod_cast h2
          nlinarith
        · have : p ^ 2 + p ≤ 3 := by exact_mod_cast h3
          nlinarith
      · have hm : triangleChar hAff u o w ht ∈ ({(p : Cardinal.{u})} : Set Cardinal.{u}) :=
          huni ▸ ⟨u, o, w, ht, rfl⟩
        simp only [triangleChar, dite_eq_right hPfT, hord, Set.mem_singleton_iff,
          Nat.cast_inj] at hm
        exact hm.symm
    rw [hp_eq_n]
    exact ⟨dvd_refl n, dvd_refl (n - 1)⟩

end UnicharacteristicDivisibility

section MinimalAndPrime

variable {X : Type u} [Liner X]

/-- Definition 28.5.13: An affine liner `X` is *minimal* if it contains a minimal triangle. -/
def IsMinimalAffineLiner (hAff : IsAffine X) : Prop :=
  ∃ u o w : X, ∃ ht : IsTriangle u o w, IsMinimalTriangle hAff u o w ht

/-- Remark 28.5.14: A finite affine liner `X` is minimal iff `|X|_2 ∈ char[X^△]`. -/
theorem isMinimalAffineLiner_iff_order_mem_charRange [Finite X] (hAff : IsAffine X) :
    IsMinimalAffineLiner hAff ↔ affineLineOrder X hAff ∈ charRange hAff := by
  constructor
  · rintro ⟨u, o, w, ht, hmin⟩
    exact ⟨u, o, w, ht, (isMinimalTriangle_iff_triangleChar_eq_order hAff ht).mp hmin⟩
  · rintro ⟨u, o, w, ht, hchar⟩
    exact ⟨u, o, w, ht, (isMinimalTriangle_iff_triangleChar_eq_order hAff ht).mpr hchar⟩

/-- An affine liner `X` is *prime* if its order `|X|_2` is a prime number (§28.5). -/
def IsPrimeAffineLiner (hAff : IsAffine X) : Prop :=
  ∃ q : ℕ, Nat.Prime q ∧ affineLineOrder X hAff = (q : Cardinal.{u})

/-- Corollary 28.5.16: Every unicharacteristic prime Playfair liner `X` is minimal and every
triangle (hence every ternar) of `X` is minimal. -/
theorem IsUnicharacteristic.isMinimal_of_isPrime (hPf : IsPlayfair X)
    (huni : IsUnicharacteristic
      (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)))
    (hprime : IsPrimeAffineLiner
      (isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf))) :
    let hAff := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)
    IsMinimalAffineLiner hAff ∧
      ∀ u o w : X, ∀ ht : IsTriangle u o w, IsMinimalTriangle hAff u o w ht := by
  intro hAff
  obtain ⟨q, hq_prime, hord⟩ := hprime
  obtain ⟨p, hp_uni⟩ := huni
  -- Extract a triangle to see `2 ≤ p ≤ q < ℵ₀`, so `p` is a natural number `p₀ ≥ 2`.
  have hp_mem : p ∈ charRange hAff := hp_uni.symm ▸ rfl
  obtain ⟨u₀, o₀, w₀, ht₀, hchar₀⟩ := hp_mem
  have hPfT₀ : IsPlayfairTriangle u₀ o₀ w₀ := isPlayfairTriangle_of_isPlayfair hPf ht₀
  rw [triangleChar_of_isPlayfairTriangle hAff hPfT₀] at hchar₀
  have hp_ge2 : (2 : Cardinal.{u}) ≤ p := hchar₀ ▸ two_le_ternar_char hPfT₀.toTernar
  have hp_le_q : p ≤ (q : Cardinal.{u}) := by
    rw [← hchar₀, ← hord, ← hPfT₀.mk_diag_eq_affineLineOrder hAff]
    exact Cardinal.mk_set_le _
  have hp_lt_aleph0 : p < ℵ₀ := hp_le_q.trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨p₀, rfl⟩ := Cardinal.lt_aleph0.mp hp_lt_aleph0
  have hp₀_ge2 : 2 ≤ p₀ := by exact_mod_cast hp_ge2
  have hdvd : p₀ ∣ q :=
    (IsUnicharacteristic.char_dvd_order_and_sub_one_dvd hAff hord hp_uni).1
  have hp₀_eq_q : p₀ = q :=
    (hq_prime.eq_one_or_self_of_dvd p₀ hdvd).resolve_left (by omega)
  have hall : ∀ u o w : X, ∀ ht : IsTriangle u o w, IsMinimalTriangle hAff u o w ht := by
    intro u o w ht hPfT
    have hdiag_card : #(hPfT.toAffineBase.diag hPfT.isAffinePlane) = (q : Cardinal.{u}) :=
      (hPfT.mk_diag_eq_affineLineOrder hAff).trans hord
    have : Finite (hPfT.toAffineBase.diag hPfT.isAffinePlane) := by
      rw [← Cardinal.lt_aleph0_iff_finite, hdiag_card]
      exact Cardinal.natCast_lt_aleph0
    rw [hPfT.toTernar.isMinimal_iff_char_eq_mk, hdiag_card]
    have hm : triangleChar hAff u o w ht ∈ ({(p₀ : Cardinal.{u})} : Set Cardinal.{u}) :=
      hp_uni ▸ ⟨u, o, w, ht, rfl⟩
    rw [triangleChar_of_isPlayfairTriangle hAff hPfT, hp₀_eq_q] at hm
    exact hm
  exact ⟨⟨u₀, o₀, w₀, ht₀, hall u₀ o₀ w₀ ht₀⟩, hall⟩

end MinimalAndPrime

end Liner
