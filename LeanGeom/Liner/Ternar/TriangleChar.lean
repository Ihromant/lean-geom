import LeanGeom.Liner.Ternar.Characteristic
import LeanGeom.Liner.Playfair.FourLongAffine
import LeanGeom.Liner.Parallelity.Boolean

/-!
# Characteristic of a Triangle in an Affine Liner (Chapter 28, §28.4)

Formalizes:
- Definition 28.4.1 (`IsPlayfairTriangle`)
- Remark 28.4.2 (`IsPlayfairTriangle.isLong_three`)
- Proposition 28.4.3 (`isPlayfairTriangle_of_isLong_four_isAffine`)
- Definitions 28.4.5 & 28.4.6 (`IsPlayfairTriangle.toAffineBase`, `triangleChar`,
  `IsMinimalTriangle`)
- Remark 28.4.7 (`isMinimalTriangle_iff_triangleChar_eq_order`)
- Definition 28.4.8 (`IsBooleanTriangle`)
- Proposition 28.4.9 (`isBooleanTriangle_iff_triangleChar_eq_two`)
- Theorem 28.4.10 (`IsPlayfairTriangle.minSubplane`,
  `IsPlayfairTriangle.minSubplane_isAffinePlane`,
  `IsPlayfairTriangle.minSubplane_isClosed`,
  `IsPlayfairTriangle.minSubplane_subset_of_isPlayfair_isClosed`)

> **BOOK CORRECTION (Theorem 28.4.10):** The textbook states that `Π_{uow}` is the smallest
> Playfair subliner containing `u, o, w`. This requires the subliner `Q` to be *closed*
> (`IsClosed Q`), so that parallelity in `Q` is inherited from `X`. See
> `LeanGeom/Examples/Theorem_28_4_10_Counterexample.lean` for a formal counterexample
> showing that `IsClosed Q` cannot be omitted.
-/

namespace Liner

universe u

open Cardinal

section FlatSublinerHelpers

variable {X : Type u} [Liner X]

private lemma isFlat_image_val_iff {F : Set X} (hF : IsFlat F) (A : Set F) :
    IsFlat (Subtype.val '' A) ↔ IsFlat A := by
  constructor
  · intro h x hx y hy z hz
    have hz' : z.1 ∈ Subtype.val '' A := by
      have : z.1 ∈ line x.1 y.1 := hz
      exact h x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ this
    obtain ⟨w, hwA, hwz⟩ := hz'
    exact Subtype.ext hwz ▸ hwA
  · intro h
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    have hzF : z ∈ F := hF x.1 x.2 y.1 y.2 hz
    exact ⟨⟨z, hzF⟩, h x hx y hy hz, rfl⟩

private lemma image_val_flatHull {F : Set X} (hF : IsFlat F) (A : Set F) :
    Subtype.val '' flatHull A = flatHull (Subtype.val '' A) := by
  apply Set.Subset.antisymm
  · have hpre : IsFlat (Subtype.val ⁻¹' flatHull (Subtype.val '' A) : Set F) := by
      intro x hx y hy z hz
      exact isFlat_flatHull _ x.1 hx y.1 hy hz
    have hsub : flatHull A ⊆ Subtype.val ⁻¹' flatHull (Subtype.val '' A) :=
      flatHull_minimal hpre fun a ha => subset_flatHull _ ⟨a, ha, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hsub hx
  · exact flatHull_minimal ((isFlat_image_val_iff hF _).mpr (isFlat_flatHull A))
      (Set.image_mono (subset_flatHull A))

private lemma rank_image_val_le {F : Set X} (hF : IsFlat F) (A : Set F) :
    rank (Subtype.val '' A) ≤ rank A := by
  obtain ⟨B, hBcov, hBmk⟩ := exists_set_mk_eq_rank A
  have hcov : Subtype.val '' A ⊆ flatHull (Subtype.val '' B) := by
    rw [← image_val_flatHull hF B]
    exact Set.image_mono hBcov
  calc rank (Subtype.val '' A) ≤ #(Subtype.val '' B) := rank_le_mk_of_subset_flatHull hcov
    _ = #B := Cardinal.mk_image_eq Subtype.val_injective
    _ = rank A := hBmk

private lemma isLine_image_val_iff {F : Set X} (hF : IsFlat F) (L : Set F) :
    IsLine (Subtype.val '' L) ↔ IsLine L := by
  constructor
  · rintro ⟨a, b, hab, hL⟩
    have ha : a ∈ Subtype.val '' L := hL ▸ refl_left a b
    have hb : b ∈ Subtype.val '' L := hL ▸ refl_right a b
    obtain ⟨a', ha'L, rfl⟩ := ha
    obtain ⟨b', hb'L, rfl⟩ := hb
    refine ⟨a', b', fun h => hab (congrArg Subtype.val h), ?_⟩
    apply Set.image_injective.mpr Subtype.val_injective
    rw [val_image_line_of_isFlat hF a' b', hL]
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨a.1, b.1, fun h => hab (Subtype.ext h), val_image_line_of_isFlat hF a b⟩

private lemma isPlane_image_val_of_isPlane {F : Set X} (hF : IsFlat F)
    (hEx : HasKExchange X 3) {P : Set F} (hP : IsPlane P) :
    IsPlane (Subtype.val '' P) := by
  have hPflat : IsFlat (Subtype.val '' P) := (isFlat_image_val_iff hF P).mpr hP.1
  have hle : rank (Subtype.val '' P) ≤ 3 := (rank_image_val_le hF P).trans hP.2.le
  refine ⟨hPflat, le_antisymm hle ?_⟩
  by_contra hlt
  push Not at hlt
  have hle2 : rank (Subtype.val '' P) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt)
  obtain ⟨B, hBsub, hBmk, hBcov⟩ :=
    exists_subset_mk_eq_rank hEx (A := Subtype.val '' P) (hle2.trans (by norm_num))
  let B' : Set F := Subtype.val ⁻¹' B
  have hB'_img : Subtype.val '' B' = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx
      obtain ⟨y, _, rfl⟩ := hBsub hx
      exact ⟨y, hx, rfl⟩
  have hcov' : P ⊆ flatHull B' := by
    intro y hy
    have hy' : y.1 ∈ flatHull (Subtype.val '' B') := by rw [hB'_img]; exact hBcov ⟨y, hy, rfl⟩
    rw [← image_val_flatHull hF B'] at hy'
    obtain ⟨z, hz, hzy⟩ := hy'
    exact Subtype.ext hzy ▸ hz
  have hrank : rank P ≤ 2 := by
    calc rank P ≤ #B' := rank_le_mk_of_subset_flatHull hcov'
      _ = #(Subtype.val '' B') := (Cardinal.mk_image_eq Subtype.val_injective).symm
      _ = #B := by rw [hB'_img]
      _ = rank (Subtype.val '' P) := hBmk
      _ ≤ 2 := hle2
  rw [hP.2] at hrank
  exact not_lt.mpr hrank (by norm_num)

private lemma isPlayfair_subliner_of_isFlat (hPf : IsPlayfair X) {F : Set X} (hF : IsFlat F) :
    IsPlayfair F := by
  have hEx3 : HasKExchange X 3 :=
    (isKRanked_iff_hasKExchange 3).mp (isPlayfair_iff_unique_parallelogram.mp hPf).2.1
  intro P L hP hL hLP x hx
  have hP' : IsPlane (Subtype.val '' P) := isPlane_image_val_of_isPlane hF hEx3 hP
  have hL' : IsLine (Subtype.val '' L) := (isLine_image_val_iff hF L).mpr hL
  have hLP' : Subtype.val '' L ⊆ Subtype.val '' P := Set.image_mono hLP
  have hx' : x.1 ∈ Subtype.val '' P \ Subtype.val '' L :=
    ⟨⟨x, hx.1, rfl⟩, fun ⟨y, hyL, hyx⟩ => hx.2 (Subtype.ext hyx ▸ hyL)⟩
  obtain ⟨Λ', hΛ', huniq⟩ := hPf (Subtype.val '' P) (Subtype.val '' L) hP' hL' hLP' x.1 hx'
  have hΛ'subF : Λ' ⊆ F := fun z hz => by
    obtain ⟨y, _, rfl⟩ := (hΛ'.2.2 hz).1
    exact y.2
  let Λ : Set F := Subtype.val ⁻¹' Λ'
  have hΛimg : Subtype.val '' Λ = Λ' := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz; exact ⟨⟨z, hΛ'subF hz⟩, hz, rfl⟩
  refine ⟨Λ, ⟨(isLine_image_val_iff hF Λ).mp (hΛimg ▸ hΛ'.1), hΛ'.2.1, fun y hy => ?_⟩, ?_⟩
  · have hy' := hΛ'.2.2 hy
    refine ⟨?_, fun hyL => hy'.2 ⟨y, hyL, rfl⟩⟩
    obtain ⟨z, hzP, hzy⟩ := hy'.1
    exact Subtype.ext hzy ▸ hzP
  · intro Λ₂ hΛ₂
    have hΛ₂' : Subtype.val '' Λ₂ ∈ parallelLines (Subtype.val '' P) (Subtype.val '' L) x.1 := by
      refine ⟨(isLine_image_val_iff hF Λ₂).mpr hΛ₂.1, ⟨x, hΛ₂.2.1, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, (hΛ₂.2.2 hy).1, rfl⟩, fun ⟨z, hzL, hzy⟩ => (hΛ₂.2.2 hy).2 (Subtype.ext hzy ▸ hzL)⟩
    have heq := huniq (Subtype.val '' Λ₂) hΛ₂'
    apply Set.image_injective.mpr Subtype.val_injective
    rw [heq, hΛimg]

end FlatSublinerHelpers

section TriangleChar

variable {X : Type u} [Liner X]

/-- Definition 28.4.1: A triangle `u o w` in a liner `X` is *Playfair* if its flat hull
`flatHull {u, o, w}` is a Playfair plane. -/
def IsPlayfairTriangle (u o w : X) : Prop :=
  IsTriangle u o w ∧ IsAffinePlane (flatHull ({u, o, w} : Set X))

lemma IsPlayfairTriangle.isTriangle {u o w : X} (h : IsPlayfairTriangle u o w) :
    IsTriangle u o w := h.1

lemma IsPlayfairTriangle.isAffinePlane {u o w : X} (h : IsPlayfairTriangle u o w) :
    IsAffinePlane (flatHull ({u, o, w} : Set X)) := h.2

/-- Remark 28.4.2: If an affine liner `X` contains a Playfair triangle, then `IsLong X 3`. -/
theorem IsPlayfairTriangle.isLong_three (hAff : IsAffine X) {u o w : X}
    (h : IsPlayfairTriangle u o w) : IsLong X 3 := by
  obtain ⟨μ, h2⟩ := isKBalanced_two_of_isAffine hAff
  intro L hL
  rw [h2.mk_line hL]
  let P := flatHull ({u, o, w} : Set X)
  have hu : u ∈ P := subset_flatHull _ (Or.inl rfl)
  have ho : o ∈ P := subset_flatHull _ (Or.inr (Or.inl rfl))
  have hlineP : IsLine (line (⟨u, hu⟩ : P) ⟨o, ho⟩) :=
    ⟨⟨u, hu⟩, ⟨o, ho⟩, fun heq => h.1.ne_ab (congrArg Subtype.val heq), rfl⟩
  have h3 : (3 : Cardinal.{u}) ≤ #(line (⟨u, hu⟩ : P) ⟨o, ho⟩ : Set P) :=
    h.2.isLong_three _ hlineP
  rw [mk_line_subliner_of_isFlat (isFlat_flatHull _) ⟨u, hu⟩ ⟨o, ho⟩] at h3
  rw [h2.mk_line_pair h.1.ne_ab] at h3
  exact h3

/-- Helper: in any Playfair liner `X`, every triangle is Playfair. -/
lemma isPlayfairTriangle_of_isPlayfair (hPf : IsPlayfair X) {u o w : X}
    (ht : IsTriangle u o w) : IsPlayfairTriangle u o w := by
  refine ⟨ht, isPlayfair_subliner_of_isFlat hPf (isFlat_flatHull _), ?_⟩
  let P := flatHull ({u, o, w} : Set X)
  have hu : u ∈ P := subset_flatHull _ (Or.inl rfl)
  have ho : o ∈ P := subset_flatHull _ (Or.inr (Or.inl rfl))
  have hw : w ∈ P := subset_flatHull _ (Or.inr (Or.inr rfl))
  have hge : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set P) := by
    have h1 : rank (Subtype.val '' (Set.univ : Set P)) ≤ rank (Set.univ : Set P) :=
      rank_image_val_le (isFlat_flatHull _) Set.univ
    have h2 : Subtype.val '' (Set.univ : Set P) = P := by
      ext x; simp [P]
    rw [h2, rank_flatHull] at h1
    exact ht.symm.le.trans h1
  have hle : rank (Set.univ : Set P) ≤ 3 := by
    have hcov : (Set.univ : Set P) ⊆ flatHull ({⟨u, hu⟩, ⟨o, ho⟩, ⟨w, hw⟩} : Set P) := by
      intro x _
      have hx : x.1 ∈ flatHull (Subtype.val '' ({⟨u, hu⟩, ⟨o, ho⟩, ⟨w, hw⟩} : Set P)) := by
        have hset : Subtype.val '' ({⟨u, hu⟩, ⟨o, ho⟩, ⟨w, hw⟩} : Set P) = {u, o, w} := by
          ext z; simp
        rw [hset]
        exact x.2
      rw [← image_val_flatHull (isFlat_flatHull _) _] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact Subtype.ext hyx ▸ hy
    exact (rank_le_mk_of_subset_flatHull hcov).trans (mk_triple_le_three _ _ _)
  exact le_antisymm hle hge

/-- Proposition 28.4.3: Every triangle in an affine liner `X` of order `≥ 4` (`IsLong X 4`)
is Playfair. -/
theorem isPlayfairTriangle_of_isLong_four_isAffine (h4 : IsLong X 4) (hAff : IsAffine X)
    {u o w : X} (ht : IsTriangle u o w) : IsPlayfairTriangle u o w :=
  isPlayfairTriangle_of_isPlayfair (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).1 ht

/-- The affine base `(u, o, w)` in the Playfair plane `flatHull {u, o, w}` of a Playfair
triangle `u o w`. -/
def IsPlayfairTriangle.toAffineBase {u o w : X} (h : IsPlayfairTriangle u o w) :
    AffineBase (flatHull ({u, o, w} : Set X)) where
  u := ⟨u, subset_flatHull _ (Or.inl rfl)⟩
  o := ⟨o, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
  w := ⟨w, subset_flatHull _ (Or.inr (Or.inr rfl))⟩
  isTriangle := by
    let P := flatHull ({u, o, w} : Set X)
    let u' : P := ⟨u, subset_flatHull _ (Or.inl rfl)⟩
    let o' : P := ⟨o, subset_flatHull _ (Or.inr (Or.inl rfl))⟩
    let w' : P := ⟨w, subset_flatHull _ (Or.inr (Or.inr rfl))⟩
    have hge : (3 : Cardinal.{u}) ≤ rank ({u', o', w'} : Set P) := by
      have h1 := rank_image_val_le (isFlat_flatHull ({u, o, w} : Set X)) ({u', o', w'} : Set P)
      have h2 : Subtype.val '' ({u', o', w'} : Set P) = {u, o, w} := by
        ext z; simp [u', o', w']
      rw [h2] at h1
      exact h.1.symm.le.trans h1
    exact le_antisymm ((rank_le_mk _).trans (mk_triple_le_three u' o' w')) hge

/-- The ternar `Δ_{uow}` of a Playfair triangle `u o w` (Definition 28.4.5). -/
noncomputable def IsPlayfairTriangle.toTernar {u o w : X} (h : IsPlayfairTriangle u o w) :=
  h.toAffineBase.toTernar h.isAffinePlane

/-- Common line order of an affine liner `X`. -/
noncomputable def affineLineOrder (X : Type u) [Liner X] (hAff : IsAffine X) : Cardinal.{u} :=
  Classical.choose (isKBalanced_two_of_isAffine hAff)

lemma isKBalancedWith_two_affineLineOrder (hAff : IsAffine X) :
    IsKBalancedWith X 2 (affineLineOrder X hAff) :=
  Classical.choose_spec (isKBalanced_two_of_isAffine hAff)

lemma IsPlayfairTriangle.mk_diag_eq_affineLineOrder (hAff : IsAffine X) {u o w : X}
    (h : IsPlayfairTriangle u o w) :
    #(h.toAffineBase.diag h.isAffinePlane) = affineLineOrder X hAff := by
  have hL : IsLine (h.toAffineBase.diag h.isAffinePlane) :=
    h.toAffineBase.isLine_diag h.isAffinePlane
  have hL' : IsLine (Subtype.val '' h.toAffineBase.diag h.isAffinePlane) :=
    (isLine_image_val_iff (isFlat_flatHull _) _).mpr hL
  rw [← Cardinal.mk_image_eq Subtype.val_injective,
    (isKBalancedWith_two_affineLineOrder hAff).mk_line hL']

open scoped Classical in
/-- Definition 28.4.6: The characteristic `char(u o w)` of a triangle `u o w` in an affine
liner `X`. For a Playfair triangle it is the characteristic of its ternar; for a non-Playfair
triangle it is the line order `|X|_2` (the characteristic of the minimal field `𝔽_p`). -/
noncomputable def triangleChar (hAff : IsAffine X) (u o w : X) (_ht : IsTriangle u o w) :
    Cardinal.{u} :=
  if h : IsPlayfairTriangle u o w then h.toTernar.char else affineLineOrder X hAff

lemma triangleChar_of_isPlayfairTriangle (hAff : IsAffine X) {u o w : X}
    (h : IsPlayfairTriangle u o w) :
    triangleChar hAff u o w h.isTriangle = h.toTernar.char := by
  simp [triangleChar, h]

/-- Definition 28.4.6: A triangle `u o w` in an affine liner `X` is *minimal* if its ternar
is minimal (for non-Playfair triangles, `𝔽_p` with `p ≤ 3` is always minimal). -/
def IsMinimalTriangle (_hAff : IsAffine X) (u o w : X) (_ht : IsTriangle u o w) : Prop :=
  ∀ h : IsPlayfairTriangle u o w, h.toTernar.IsMinimal

/-- Remark 28.4.7: A triangle `u o w` in a finite affine liner `X` is minimal iff
`char(u o w) = |X|_2`. -/
theorem isMinimalTriangle_iff_triangleChar_eq_order [Finite X] (hAff : IsAffine X)
    {u o w : X} (ht : IsTriangle u o w) :
    IsMinimalTriangle hAff u o w ht ↔ triangleChar hAff u o w ht = affineLineOrder X hAff := by
  by_cases h : IsPlayfairTriangle u o w
  · rw [triangleChar_of_isPlayfairTriangle hAff h, ← h.mk_diag_eq_affineLineOrder hAff]
    constructor
    · intro hmin
      exact h.toTernar.isMinimal_iff_char_eq_mk.mp (hmin h)
    · intro heq _
      exact h.toTernar.isMinimal_iff_char_eq_mk.mpr heq
  · simp [IsMinimalTriangle, triangleChar, h]

/-- Definition 28.4.8: A triangle `u o w` in a Playfair liner `X` is *Boolean* if it can be
completed to a Boolean parallelogram `u o w e`. -/
def IsBooleanTriangle (u o w : X) : Prop :=
  ∃ e : X, IsBooleanParallelogram u o w e

/-- Proposition 28.4.9: A triangle `u o w` in a Playfair liner `X` is Boolean iff
`char(u o w) = 2`. -/
theorem isBooleanTriangle_iff_triangleChar_eq_two (hPf : IsPlayfair X) {u o w : X}
    (ht : IsTriangle u o w) :
    IsBooleanTriangle u o w ↔ triangleChar (isAffine_of_isKParallel_one
      (isPlayfair_iff_isKParallel_one.mp hPf)) u o w ht = 2 := by
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)
  have hPfT : IsPlayfairTriangle u o w := isPlayfairTriangle_of_isPlayfair hPf ht
  rw [triangleChar_of_isPlayfairTriangle hAff hPfT]
  let P := flatHull ({u, o, w} : Set X)
  let hAP := hPfT.isAffinePlane
  let B := hPfT.toAffineBase
  let M := hPfT.toTernar
  have h11_iff : M.char = 2 ↔ M.plus M.one M.one = M.zero := by
    rw [← M.isSubternar_pair_zero_one_iff]
    constructor
    · intro hchar
      have hsub : ({M.zero, M.one} : Set _) ⊆ M.minSubternar :=
        Set.pair_subset M.isSubternar_minSubternar.zero_mem M.isSubternar_minSubternar.one_mem
      have hfin : M.minSubternar.Finite := by
        rw [← Cardinal.lt_aleph0_iff_set_finite]
        change M.char < ℵ₀
        rw [hchar]
        exact Cardinal.natCast_lt_aleph0
      have heq : ({M.zero, M.one} : Set _) = M.minSubternar := by
        apply Set.Subset.antisymm hsub
        intro x hx
        by_contra hnot
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
        have h3 : (3 : Cardinal.{u}) ≤ #M.minSubternar := by
          rw [← mk_triple_eq_three M.zero_ne_one (Ne.symm hnot.1) (Ne.symm hnot.2)]
          exact Cardinal.mk_le_mk_of_subset (Set.insert_subset
            M.isSubternar_minSubternar.zero_mem
            (Set.pair_subset M.isSubternar_minSubternar.one_mem hx))
        change (3 : Cardinal.{u}) ≤ M.char at h3
        rw [hchar] at h3
        exact not_lt.mpr h3 (by norm_num)
      exact heq ▸ M.isSubternar_minSubternar
    · intro hpair
      have heq : M.minSubternar = {M.zero, M.one} :=
        Set.Subset.antisymm (M.minSubternar_subset hpair)
          (Set.pair_subset M.isSubternar_minSubternar.zero_mem M.isSubternar_minSubternar.one_mem)
      change #M.minSubternar = 2
      rw [heq]
      exact mk_pair_eq_two M.zero_ne_one
  rw [h11_iff]
  have hlem := B.plus_self_eq_zero_iff hAP (B.eDiag hAP)
  have hpar_iff : IsParallel (line B.w B.u) (line B.o (B.diunit hAP)) ↔
      M.plus M.one M.one = M.zero := by
    have hw_eq : (B.coordChart hAP).symm (B.oDiag hAP, B.eDiag hAP) = B.w := by
      rw [← B.coordChart_w hAP, Equiv.symm_apply_apply]
    have hu_eq : (B.coordChart hAP).symm (B.eDiag hAP, B.oDiag hAP) = B.u := by
      rw [← B.coordChart_u hAP, Equiv.symm_apply_apply]
    rw [hw_eq, hu_eq] at hlem
    exact hlem.symm
  rw [← hpar_iff]
  let eP : P := B.diunit hAP
  have hparP : IsParallelogram B.u B.o B.w eP := B.isParallelogram_diunit hAP
  have hval_isFlatFun : IsFlatFun (Subtype.val : P → X) := by
    refine ⟨fun A hA => (isFlat_image_val_iff (isFlat_flatHull _) A).mpr hA,
      fun A hA x hx y hy z hz => hA x.1 hx y.1 hy hz⟩
  have hparX : IsParallelogram u o w eP.1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hval_isFlatFun.isParallel_image hparP.1
      rwa [val_image_line_of_isFlat (isFlat_flatHull _),
        val_image_line_of_isFlat (isFlat_flatHull _)] at h
    · intro heq
      apply hparP.2.1
      apply Set.image_injective.mpr Subtype.val_injective
      rw [val_image_line_of_isFlat (isFlat_flatHull _),
        val_image_line_of_isFlat (isFlat_flatHull _)]
      exact heq
    · have h := hval_isFlatFun.isParallel_image hparP.2.2.1
      rwa [val_image_line_of_isFlat (isFlat_flatHull _),
        val_image_line_of_isFlat (isFlat_flatHull _)] at h
    · intro heq
      apply hparP.2.2.2
      apply Set.image_injective.mpr Subtype.val_injective
      rw [val_image_line_of_isFlat (isFlat_flatHull _),
        val_image_line_of_isFlat (isFlat_flatHull _)]
      exact heq
  constructor
  · rintro ⟨e, he_par, he_diag⟩
    have huniq := (isPlayfair_iff_unique_parallelogram.mp hPf).2.2 u o w ht
    have he_eq : e = eP.1 := huniq.unique he_par hparX
    subst he_eq
    have hP3 : IsKRanked P 3 := hAP.isKRanked_three
    rw [isParallel_lines_iff hP3 ⟨B.w, B.u, B.isTriangle.ne_ac.symm, rfl⟩
      ⟨B.o, eP, B.o_ne_diunit hAP, rfl⟩]
    refine ⟨(rank_mono (Set.subset_univ _)).trans hAP.isPlaneLiner.le, ?_⟩
    have hdisj : line u w ∩ line o eP.1 = ∅ := by
      rcases (isParallel_lines_iff (isPlayfair_iff_unique_parallelogram.mp hPf).2.1
        ⟨u, w, ht.ne_ac, rfl⟩ ⟨o, eP.1, fun h => B.o_ne_diunit hAP (Subtype.ext h), rfl⟩).mp
        (line_comm u w ▸ he_diag) with ⟨_, heq | hdisj⟩
      · exfalso
        have : o ∈ line u w := heq ▸ refl_left o eP.1
        exact ht.not_mem_line_ac this
      · exact hdisj
    right
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z ⟨hz1, hz2⟩
    have hz1' : z.1 ∈ line u w := by rw [line_comm]; exact hz1
    exact not_mem_of_inter_eq_empty hdisj hz1' hz2
  · intro hpar
    refine ⟨eP.1, hparX, ?_⟩
    have h := hval_isFlatFun.isParallel_image hpar
    rw [val_image_line_of_isFlat (isFlat_flatHull _),
      val_image_line_of_isFlat (isFlat_flatHull _), line_comm] at h
    exact h

/-- The minimal subplane `Π_{uow}` of a Playfair triangle `u o w`: the set of points in
`flatHull {u, o, w}` whose coordinates in the affine base `u o w` lie in the minimal subternar
of `Δ_{uow}` (Theorem 28.4.10). -/
noncomputable def IsPlayfairTriangle.minSubplane {u o w : X} (h : IsPlayfairTriangle u o w) :
    Set X :=
  {x | ∃ hx : x ∈ flatHull ({u, o, w} : Set X),
    (h.toAffineBase.coordX h.isAffinePlane ⟨x, hx⟩) ∈ h.toTernar.minSubternar ∧
    (h.toAffineBase.coordY h.isAffinePlane ⟨x, hx⟩) ∈ h.toTernar.minSubternar}

lemma IsPlayfairTriangle.u_mem_minSubplane {u o w : X} (h : IsPlayfairTriangle u o w) :
    u ∈ h.minSubplane := by
  refine ⟨subset_flatHull _ (Or.inl rfl), ?_⟩
  have hc := h.toAffineBase.coordChart_u h.isAffinePlane
  have hx : h.toAffineBase.coordX h.isAffinePlane ⟨u, subset_flatHull _ (Or.inl rfl)⟩ =
      h.toTernar.one := congrArg Prod.fst hc
  have hy : h.toAffineBase.coordY h.isAffinePlane ⟨u, subset_flatHull _ (Or.inl rfl)⟩ =
      h.toTernar.zero := congrArg Prod.snd hc
  rw [hx, hy]
  exact ⟨h.toTernar.isSubternar_minSubternar.one_mem,
    h.toTernar.isSubternar_minSubternar.zero_mem⟩

lemma IsPlayfairTriangle.o_mem_minSubplane {u o w : X} (h : IsPlayfairTriangle u o w) :
    o ∈ h.minSubplane := by
  refine ⟨subset_flatHull _ (Or.inr (Or.inl rfl)), ?_⟩
  have hc := h.toAffineBase.coordChart_o h.isAffinePlane
  have hx : h.toAffineBase.coordX h.isAffinePlane ⟨o, subset_flatHull _ (Or.inr (Or.inl rfl))⟩ =
      h.toTernar.zero := congrArg Prod.fst hc
  have hy : h.toAffineBase.coordY h.isAffinePlane ⟨o, subset_flatHull _ (Or.inr (Or.inl rfl))⟩ =
      h.toTernar.zero := congrArg Prod.snd hc
  rw [hx, hy]
  exact ⟨h.toTernar.isSubternar_minSubternar.zero_mem,
    h.toTernar.isSubternar_minSubternar.zero_mem⟩

lemma IsPlayfairTriangle.w_mem_minSubplane {u o w : X} (h : IsPlayfairTriangle u o w) :
    w ∈ h.minSubplane := by
  refine ⟨subset_flatHull _ (Or.inr (Or.inr rfl)), ?_⟩
  have hc := h.toAffineBase.coordChart_w h.isAffinePlane
  have hx : h.toAffineBase.coordX h.isAffinePlane ⟨w, subset_flatHull _ (Or.inr (Or.inr rfl))⟩ =
      h.toTernar.zero := congrArg Prod.fst hc
  have hy : h.toAffineBase.coordY h.isAffinePlane ⟨w, subset_flatHull _ (Or.inr (Or.inr rfl))⟩ =
      h.toTernar.one := congrArg Prod.snd hc
  rw [hx, hy]
  exact ⟨h.toTernar.isSubternar_minSubternar.zero_mem,
    h.toTernar.isSubternar_minSubternar.one_mem⟩

lemma IsPlayfairTriangle.diunit_mem_minSubplane {u o w : X} (h : IsPlayfairTriangle u o w) :
    (h.toAffineBase.diunit h.isAffinePlane).1 ∈ h.minSubplane := by
  refine ⟨(h.toAffineBase.diunit h.isAffinePlane).2, ?_⟩
  have hc := h.toAffineBase.coordChart_diag h.isAffinePlane
    (h.toAffineBase.eDiag h.isAffinePlane)
  have hx : h.toAffineBase.coordX h.isAffinePlane (h.toAffineBase.diunit h.isAffinePlane) =
      h.toTernar.one := congrArg Prod.fst hc
  have hy : h.toAffineBase.coordY h.isAffinePlane (h.toAffineBase.diunit h.isAffinePlane) =
      h.toTernar.one := congrArg Prod.snd hc
  rw [hx, hy]
  exact ⟨h.toTernar.isSubternar_minSubternar.one_mem,
    h.toTernar.isSubternar_minSubternar.one_mem⟩

/-- Equivalence between `h.minSubplane` and the coordinate plane `TernarPlane` of the
minimal subternar of `h.toTernar`. -/
noncomputable def IsPlayfairTriangle.minSubplaneEquiv {u o w : X} (h : IsPlayfairTriangle u o w) :
    LinerEquiv h.minSubplane (TernarPlane h.toTernar.isSubternar_minSubternar.toTernar) := by
  let B := h.toAffineBase
  let hAP := h.isAffinePlane
  let M := h.toTernar
  let hS := M.isSubternar_minSubternar
  let M' := hS.toTernar
  let eCoord := B.coordChartEquiv hAP
  refine {
    toFun := fun p =>
      (⟨B.coordX hAP ⟨p.1, p.2.1⟩, p.2.2.1⟩, ⟨B.coordY hAP ⟨p.1, p.2.1⟩, p.2.2.2⟩)
    invFun := fun xy =>
      ⟨((B.coordChart hAP).symm (xy.1.1, xy.2.1)).1,
        ((B.coordChart hAP).symm (xy.1.1, xy.2.1)).2, by
          have hc := (B.coordChart hAP).apply_symm_apply (xy.1.1, xy.2.1)
          have hx : B.coordX hAP ((B.coordChart hAP).symm (xy.1.1, xy.2.1)) = xy.1.1 :=
            congrArg Prod.fst hc
          have hy : B.coordY hAP ((B.coordChart hAP).symm (xy.1.1, xy.2.1)) = xy.2.1 :=
            congrArg Prod.snd hc
          rw [hx, hy]
          exact ⟨xy.1.2, xy.2.2⟩⟩
    left_inv := fun p =>
      Subtype.ext (congrArg (fun q : flatHull ({u, o, w} : Set X) => q.1)
        ((B.coordChart hAP).symm_apply_apply ⟨p.1, p.2.1⟩))
    right_inv := fun ⟨x, y⟩ => by
      have hc := (B.coordChart hAP).apply_symm_apply (x.1, y.1)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hc)) (Subtype.ext (congrArg Prod.snd hc))
    map_L_iff := fun {p q r} => by
      have hsub_L : ∀ x y z : TernarPlane M',
          L x y z ↔ L (X := TernarPlane M) (x.1.1, x.2.1) (y.1.1, y.2.1) (z.1.1, z.2.1) := by
        intro x y z
        let xM : TernarPlane M := (x.1.1, x.2.1)
        let yM : TernarPlane M := (y.1.1, y.2.1)
        let zM : TernarPlane M := (z.1.1, z.2.1)
        change L x y z ↔ L xM yM zM
        rw [(lines_axioms (X := TernarPlane M')).2.2, (lines_axioms (X := TernarPlane M)).2.2]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun hxz => by
              have := h1 (Prod.ext (Subtype.ext (congrArg Prod.fst hxz))
                (Subtype.ext (congrArg Prod.snd hxz)))
              exact Prod.ext (congrArg (fun p => p.1.1) this) (congrArg (fun p => p.2.1) this),
            fun hxz => ?_⟩
          have hxz' : x ≠ z := fun h => hxz (by subst h; rfl)
          obtain ⟨S, hS_line, hxS, hyS, hzS⟩ := h2 hxz'
          rw [TernarPlane.isLine_iff] at hS_line
          rcases hS_line with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
          · exact ⟨TernarPlane.vertLine M c.1, TernarPlane.isLine_vertLine M c.1,
              congrArg Subtype.val hxS, congrArg Subtype.val hyS, congrArg Subtype.val hzS⟩
          · refine ⟨TernarPlane.nonVertLine M a.1 b.1,
              TernarPlane.isLine_nonVertLine M a.1 b.1, ?_, ?_, ?_⟩
            · exact (congrArg Subtype.val hxS).trans (hS.toTernar_T x.1 a b)
            · exact (congrArg Subtype.val hyS).trans (hS.toTernar_T y.1 a b)
            · exact (congrArg Subtype.val hzS).trans (hS.toTernar_T z.1 a b)
        · rintro ⟨h1, h2⟩
          refine ⟨fun hxz => by
              have := h1 (by subst hxz; rfl)
              exact Prod.ext (Subtype.ext (congrArg Prod.fst this))
                (Subtype.ext (congrArg Prod.snd this)),
            fun hxz => ?_⟩
          have hxz' : (x.1.1, x.2.1) ≠ (z.1.1, z.2.1) := fun h =>
            hxz (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h)))
          obtain ⟨S, hS_line, hxS, hyS, hzS⟩ := h2 hxz'
          rw [TernarPlane.isLine_iff] at hS_line
          rcases hS_line with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
          · change x.1.1 = c at hxS; subst hxS
            exact ⟨TernarPlane.vertLine M' x.1, TernarPlane.isLine_vertLine M' x.1,
              rfl, Subtype.ext hyS, Subtype.ext hzS⟩
          · have hxx' : x.1.1 ≠ z.1.1 := fun h => by
              apply hxz'
              refine Prod.ext h ?_
              change x.2.1 = M.T x.1.1 a b at hxS
              change z.2.1 = M.T z.1.1 a b at hzS
              rw [hxS, hzS, h]
            have hS_iff := (M.isSubternar_iff M.minSubternar).mp hS
            obtain ⟨ha, hb⟩ := M.T4_unique hxx' hxS.symm hzS.symm
            have haS : a ∈ M.minSubternar :=
              ha ▸ (hS_iff.2.2.2.2.2 x.1.1 x.1.2 x.2.1 x.2.2 z.1.1 z.1.2 z.2.1 z.2.2 hxx').1
            have hbS : b ∈ M.minSubternar :=
              hb ▸ (hS_iff.2.2.2.2.2 x.1.1 x.1.2 x.2.1 x.2.2 z.1.1 z.1.2 z.2.1 z.2.2 hxx').2
            refine ⟨TernarPlane.nonVertLine M' ⟨a, haS⟩ ⟨b, hbS⟩,
              TernarPlane.isLine_nonVertLine M' ⟨a, haS⟩ ⟨b, hbS⟩, ?_, ?_, ?_⟩
            · exact Subtype.ext (hxS.trans (hS.toTernar_T x.1 ⟨a, haS⟩ ⟨b, hbS⟩).symm)
            · exact Subtype.ext (hyS.trans (hS.toTernar_T y.1 ⟨a, haS⟩ ⟨b, hbS⟩).symm)
            · exact Subtype.ext (hzS.trans (hS.toTernar_T z.1 ⟨a, haS⟩ ⟨b, hbS⟩).symm)
      exact (hsub_L _ _ _).trans
        (eCoord.map_L_iff (x := ⟨p.1, p.2.1⟩) (y := ⟨q.1, q.2.1⟩) (z := ⟨r.1, r.2.1⟩))
  }

/-- Theorem 28.4.10 (part 1): If `2 < char(u o w)`, then `h.minSubplane` is a Playfair
subplane of `X`. -/
theorem IsPlayfairTriangle.minSubplane_isAffinePlane {u o w : X} (h : IsPlayfairTriangle u o w)
    (hgt2 : (2 : Cardinal.{u}) < h.toTernar.char) :
    IsAffinePlane h.minSubplane := by
  let M' := h.toTernar.isSubternar_minSubternar.toTernar
  have h3 : ∃ c : h.toTernar.minSubternar, c ≠ M'.zero ∧ c ≠ M'.one := by
    obtain ⟨c, _, hc0, hc1⟩ := exists_third_ne_of_two_lt_mk (S := Set.univ)
      (by rwa [Cardinal.mk_univ]) M'.zero M'.one
    exact ⟨c, hc0, hc1⟩
  have hAP' : IsAffinePlane (TernarPlane M') := (TernarPlane.ternarPlane_isAffinePlane M' h3).1
  let e := h.minSubplaneEquiv
  refine ⟨((parallelity_invariance e 1).2.2.2.2.2.2.2.1).mpr hAP'.isPlayfair, ?_⟩
  have hrk := e.rank_image (Set.univ : Set h.minSubplane)
  rw [Set.image_univ, e.surjective.range_eq] at hrk
  exact hrk.symm.trans hAP'.isPlaneLiner

/-- `h.minSubplane` is a closed subset of `X`. -/
theorem IsPlayfairTriangle.minSubplane_isClosed {u o w : X} (h : IsPlayfairTriangle u o w) :
    IsClosed h.minSubplane := by
  let P := flatHull ({u, o, w} : Set X)
  let B := h.toAffineBase
  let hAP := h.isAffinePlane
  let M := h.toTernar
  let S := M.minSubternar
  have hS := M.isSubternar_minSubternar
  have hS_iff := (M.isSubternar_iff S).mp hS
  let e := B.coordChartEquiv hAP
  intro a ha b hb c hc d hd hab hcd hne z ⟨hz1, hz2⟩
  have hzP : z ∈ P := isFlat_flatHull _ a ha.1 b hb.1 hz1
  refine ⟨hzP, ?_⟩
  -- Map points to `TernarPlane M` via `e`.
  let pa : P := ⟨a, ha.1⟩
  let pb : P := ⟨b, hb.1⟩
  let pc : P := ⟨c, hc.1⟩
  let pd : P := ⟨d, hd.1⟩
  let pz : P := ⟨z, hzP⟩
  have hline_class : ∀ p q : P, (e p).1 ∈ S → (e p).2 ∈ S → (e q).1 ∈ S → (e q).2 ∈ S →
      p ≠ q →
      (∃ x ∈ S, line (e p) (e q) = TernarPlane.vertLine M x) ∨
      (∃ α ∈ S, ∃ β ∈ S, line (e p) (e q) = TernarPlane.nonVertLine M α β) := by
    intro p q hpx hpy hqx hqy hpq
    by_cases hx : (e p).1 = (e q).1
    · left
      have hy : (e p).2 ≠ (e q).2 := fun h =>
        hpq (e.injective (Prod.ext hx h))
      refine ⟨(e p).1, hpx, ?_⟩
      have h1 : e p = ((e p).1, (e p).2) := rfl
      have h2 : e q = ((e p).1, (e q).2) := Prod.ext hx.symm rfl
      rw [h1, h2]
      exact TernarPlane.line_eq_vertLine M hy
    · right
      set α := M.T4' (e p).1 (e p).2 (e q).1 (e q).2 hx
      set β := M.T4'' (e p).1 (e p).2 (e q).1 (e q).2 hx
      have hα : α ∈ S := (hS_iff.2.2.2.2.2 _ hpx _ hpy _ hqx _ hqy hx).1
      have hβ : β ∈ S := (hS_iff.2.2.2.2.2 _ hpx _ hpy _ hqx _ hqy hx).2
      refine ⟨α, hα, β, hβ, ?_⟩
      have h1 : e p = ((e p).1, M.T (e p).1 α β) :=
        Prod.ext rfl (M.T_T4_left _ _ _ _ hx).symm
      have h2 : e q = ((e q).1, M.T (e q).1 α β) :=
        Prod.ext rfl (M.T_T4_right _ _ _ _ hx).symm
      rw [h1, h2]
      exact TernarPlane.line_eq_nonVertLine M hx
  have hz1' : e pz ∈ line (e pa) (e pb) := e.mem_line_iff.mpr hz1
  have hz2' : e pz ∈ line (e pc) (e pd) := e.mem_line_iff.mpr hz2
  have hne' : line (e pa) (e pb) ≠ line (e pc) (e pd) := by
    intro heq
    apply hne
    have hPeq : line pa pb = line pc pd := by
      apply Set.image_injective.mpr e.injective
      rw [e.image_line, e.image_line, heq]
    have := congrArg (Set.image (Subtype.val : P → X)) hPeq
    rwa [val_image_line_of_isFlat (isFlat_flatHull _),
      val_image_line_of_isFlat (isFlat_flatHull _)] at this
  rcases hline_class pa pb ha.2.1 ha.2.2 hb.2.1 hb.2.2 (fun h => hab (congrArg Subtype.val h)) with
      ⟨x₁, hx₁, hL1⟩ | ⟨α₁, hα₁, β₁, hβ₁, hL1⟩ <;>
    rcases hline_class pc pd hc.2.1 hc.2.2 hd.2.1 hd.2.2
      (fun h => hcd (congrArg Subtype.val h)) with
      ⟨x₂, hx₂, hL2⟩ | ⟨α₂, hα₂, β₂, hβ₂, hL2⟩
  · rw [hL1] at hz1'; rw [hL2] at hz2'
    have hx : x₁ = x₂ := hz1'.symm.trans hz2'
    subst hx
    exact absurd (hL1.trans hL2.symm) hne'
  · rw [hL1] at hz1'; rw [hL2] at hz2'
    change (e pz).1 = x₁ at hz1'
    change (e pz).2 = M.T (e pz).1 α₂ β₂ at hz2'
    change (e pz).1 ∈ S ∧ (e pz).2 ∈ S
    rw [hz2', hz1']
    exact ⟨hx₁, hS.T_mem hx₁ hα₂ hβ₂⟩
  · rw [hL1] at hz1'; rw [hL2] at hz2'
    change (e pz).2 = M.T (e pz).1 α₁ β₁ at hz1'
    change (e pz).1 = x₂ at hz2'
    change (e pz).1 ∈ S ∧ (e pz).2 ∈ S
    rw [hz1', hz2']
    exact ⟨hx₂, hS.T_mem hx₂ hα₁ hβ₁⟩
  · rw [hL1] at hz1'; rw [hL2] at hz2'
    change (e pz).2 = M.T (e pz).1 α₁ β₁ at hz1'
    change (e pz).2 = M.T (e pz).1 α₂ β₂ at hz2'
    by_cases hα : α₁ = α₂
    · subst hα
      have hβ : β₁ = β₂ := (M.t2 α₁ (e pz).1 (e pz).2).unique hz1'.symm hz2'.symm
      subst hβ
      exact absurd (hL1.trans hL2.symm) hne'
    · have hxS : (e pz).1 ∈ S := by
        rw [M.T3_unique hα (hz1'.symm.trans hz2')]
        exact hS_iff.2.2.2.2.1 α₁ hα₁ β₁ hβ₁ α₂ hα₂ β₂ hβ₂ hα
      change (e pz).1 ∈ S ∧ (e pz).2 ∈ S
      rw [hz1']
      exact ⟨hxS, hS.T_mem hxS hα₁ hβ₁⟩

/-- Theorem 28.4.10 (part 2, corrected): `h.minSubplane` is contained in every *closed*
Playfair subliner `Q ⊆ X` containing `u, o, w`. -/
theorem IsPlayfairTriangle.minSubplane_subset_of_isPlayfair_isClosed {u o w : X}
    (h : IsPlayfairTriangle u o w) {Q : Set X} (hQ : IsPlayfair Q) (hQ_closed : IsClosed Q)
    (huQ : u ∈ Q) (hoQ : o ∈ Q) (hwQ : w ∈ Q) :
    h.minSubplane ⊆ Q := by
  let P := flatHull ({u, o, w} : Set X)
  let B := h.toAffineBase
  let hAP := h.isAffinePlane
  let M := h.toTernar
  have hQ_par := (isPlayfair_iff_unique_parallelogram.mp hQ).2.2
  have h3rkQ : IsKRanked Q 3 := (isPlayfair_iff_unique_parallelogram.mp hQ).2.1
  -- Helper 1: any line `L` in `P` parallel to `line a b` (with `a, b ∈ P ∩ Q`) through `p ∈ P ∩ Q`
  -- contains a second point `q ∈ P ∩ Q` with `q ≠ p`.
  have hex_pt : ∀ {a b p : P} (hab : a ≠ b), a.1 ∈ Q → b.1 ∈ Q → p.1 ∈ Q →
      ∃ q ∈ parallelThrough hAP ⟨a, b, hab, rfl⟩ p, q ≠ p ∧ q.1 ∈ Q := by
    intro a b p hab haQ hbQ hpQ
    by_cases hp : p ∈ line a b
    · rw [parallelThrough_eq_self hAP ⟨a, b, hab, rfl⟩ hp]
      by_cases hpa : a = p
      · exact ⟨b, refl_right a b, fun h => hab (hpa.trans h.symm), hbQ⟩
      · exact ⟨a, refl_left a b, hpa, haQ⟩
    · let aQ : Q := ⟨a.1, haQ⟩
      let bQ : Q := ⟨b.1, hbQ⟩
      let pQ : Q := ⟨p.1, hpQ⟩
      have habQ : aQ ≠ bQ := fun h => hab (Subtype.ext (congrArg (fun z : Q => z.1) h))
      have hpQ_not : pQ ∉ line aQ bQ := hp
      have hPlQ : IsPlane (flatHull (insert pQ (line aQ bQ))) :=
        isPlane_flatHull_insert ⟨aQ, bQ, habQ, rfl⟩ hpQ_not
      obtain ⟨ΛQ, hΛQ, _⟩ := hQ _ (line aQ bQ) hPlQ ⟨aQ, bQ, habQ, rfl⟩
        (fun z hz => subset_flatHull _ (Or.inr hz)) pQ
        ⟨subset_flatHull _ (Or.inl rfl), hpQ_not⟩
      obtain ⟨qQ, hqQ, hqpQ⟩ := hΛQ.1.exists_ne pQ
      have hqP : qQ.1 ∈ P := by
        have hpre : IsFlat (Subtype.val ⁻¹' P : Set Q) :=
          fun x hx y hy z hz => isFlat_flatHull _ x.1 hx y.1 hy hz
        exact flatHull_minimal hpre (by
          rintro z (rfl | hz)
          · exact p.2
          · exact isFlat_flatHull _ a.1 a.2 b.1 b.2 hz) (hΛQ.2.2 hqQ).1
      let q : P := ⟨qQ.1, hqP⟩
      have hqp : q ≠ p := fun h => hqpQ (Subtype.ext (congrArg (fun z : P => z.1) h))
      have hdisj : line p q ∩ line a b = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z ⟨hz1, hz2⟩
        have hline_ne : line p.1 q.1 ≠ line a.1 b.1 := fun heq =>
          hp (by change p.1 ∈ line a.1 b.1; rw [← heq]; exact refl_left p.1 q.1)
        have hzQ : z.1 ∈ Q := hQ_closed p.1 hpQ q.1 qQ.2 a.1 haQ b.1 hbQ
          (fun h => hqp (Subtype.ext h.symm)) (fun h => hab (Subtype.ext h)) hline_ne ⟨hz1, hz2⟩
        have hzΛ : (⟨z.1, hzQ⟩ : Q) ∈ ΛQ := by
          rw [← hΛQ.1.line_eq hΛQ.2.1 hqQ hqpQ.symm]
          exact hz1
        exact (hΛQ.2.2 hzΛ).2 hz2
      have hpar : IsParallel (line p q) (line a b) := by
        rw [hAP.isParallel_iff ⟨p, q, hqp.symm, rfl⟩ ⟨a, b, hab, rfl⟩]
        exact Or.inr hdisj
      have hL_eq : line p q = parallelThrough hAP ⟨a, b, hab, rfl⟩ p :=
        parallelThrough_unique hAP ⟨a, b, hab, rfl⟩ ⟨p, q, hqp.symm, rfl⟩ (refl_left p q) hpar
      exact ⟨q, hL_eq ▸ refl_right p q, hqp, qQ.2⟩
  -- Helper 2: if `L₁, L₂` are non-parallel lines in `P` each containing two distinct points of `Q`,
  -- then their unique intersection lies in `Q`.
  have hinter_Q : ∀ {L₁ L₂ : Set P} (hL₁ : IsLine L₁) (hL₂ : IsLine L₂),
      ¬ IsParallel L₁ L₂ →
      (∃ a ∈ L₁, ∃ b ∈ L₁, a ≠ b ∧ a.1 ∈ Q ∧ b.1 ∈ Q) →
      (∃ c ∈ L₂, ∃ d ∈ L₂, c ≠ d ∧ c.1 ∈ Q ∧ d.1 ∈ Q) →
      ∀ z : P, z ∈ L₁ ∩ L₂ → z.1 ∈ Q := by
    rintro L₁ L₂ hL₁ hL₂ hnot ⟨a, ha1, b, hb1, hab, haQ, hbQ⟩
      ⟨c, hc2, d, hd2, hcd, hcQ, hdQ⟩ z ⟨hz1, hz2⟩
    have h1 : line a b = L₁ := hL₁.line_eq ha1 hb1 hab
    have h2 : line c d = L₂ := hL₂.line_eq hc2 hd2 hcd
    have hne : line a.1 b.1 ≠ line c.1 d.1 := fun heq => by
      apply hnot
      have hPeq : L₁ = L₂ := by
        rw [← h1, ← h2]
        apply Set.image_injective.mpr Subtype.val_injective
        rw [val_image_line_of_isFlat (isFlat_flatHull _),
          val_image_line_of_isFlat (isFlat_flatHull _), heq]
      exact hPeq ▸ isParallel_refl L₂
    exact hQ_closed a.1 haQ b.1 hbQ c.1 hcQ d.1 hdQ
      (fun h => hab (Subtype.ext h)) (fun h => hcd (Subtype.ext h)) hne
      ⟨by change z ∈ line a b; rwa [h1], by change z ∈ line c d; rwa [h2]⟩
  -- Step 1: `e = B.diunit hAP` lies in `Q`.
  have heQ : (B.diunit hAP).1 ∈ Q := by
    have hpar := B.isParallelogram_diunit hAP
    have h1 : B.diunit hAP ∈ parallelThrough hAP B.isLine_horizAxis B.w := by
      have h := parallelThrough_unique hAP B.isLine_horizAxis
        ⟨B.w, B.diunit hAP, hpar.isTriangle_bcd.ne_bc, rfl⟩ (refl_left _ _)
        (line_comm B.o B.u ▸ isParallel_symm hpar.1)
      exact h ▸ refl_right _ _
    have h2 : B.diunit hAP ∈ parallelThrough hAP B.isLine_vertAxis B.u := by
      have h := parallelThrough_unique hAP B.isLine_vertAxis
        ⟨B.u, B.diunit hAP, hpar.isTriangle_abd.ne_ac, rfl⟩ (refl_left _ _)
        (isParallel_symm hpar.2.2.1)
      exact h ▸ refl_right _ _
    obtain ⟨q₁, hq₁, hq₁w, hq₁Q⟩ := hex_pt (p := B.w) B.isTriangle.ne_ab.symm hoQ huQ hwQ
    obtain ⟨q₂, hq₂, hq₂u, hq₂Q⟩ := hex_pt (p := B.u) B.isTriangle.ne_bc hoQ hwQ huQ
    have hnot : ¬ IsParallel (parallelThrough hAP B.isLine_horizAxis B.w)
        (parallelThrough hAP B.isLine_vertAxis B.u) :=
      fun hp => B.not_isParallel_vertLine_horizLine hAP B.u B.w (isParallel_symm hp)
    exact hinter_Q (parallelThrough_spec hAP B.isLine_horizAxis B.w).1
      (parallelThrough_spec hAP B.isLine_vertAxis B.u).1 hnot
      ⟨B.w, (parallelThrough_spec hAP B.isLine_horizAxis B.w).2.1, q₁, hq₁, hq₁w.symm, hwQ, hq₁Q⟩
      ⟨B.u, (parallelThrough_spec hAP B.isLine_vertAxis B.u).2.1, q₂, hq₂, hq₂u.symm, huQ, hq₂Q⟩
      (B.diunit hAP) ⟨h1, h2⟩
  -- Step 2: `S := {x : B.diag hAP | x.1.1 ∈ Q}` is a subternar of `M`, and `fromCoord` maps
  -- `S × S` into `Q`.
  let S : Set (B.diag hAP) := {x | x.1.1 ∈ Q}
  have hfrom_Q : ∀ {x y : B.diag hAP}, x ∈ S → y ∈ S → ((B.coordChart hAP).symm (x, y)).1 ∈ Q := by
    intro x y hx hy
    obtain ⟨q₁, hq₁, hq₁x, hq₁Q⟩ := hex_pt B.isTriangle.ne_bc hoQ hwQ hx
    obtain ⟨q₂, hq₂, hq₂y, hq₂Q⟩ := hex_pt B.isTriangle.ne_ab.symm hoQ huQ hy
    exact hinter_Q (B.vertLine_spec hAP x.1).1 (B.horizLine_spec hAP y.1).1
      (B.not_isParallel_vertLine_horizLine hAP x.1 y.1)
      ⟨x.1, (B.vertLine_spec hAP x.1).2.1, q₁, hq₁, hq₁x.symm, hx, hq₁Q⟩
      ⟨y.1, (B.horizLine_spec hAP y.1).2.1, q₂, hq₂, hq₂y.symm, hy, hq₂Q⟩
      ((B.coordChart hAP).symm (x, y)) (B.fromCoord_spec hAP (x, y))
  have hcoordX_Q : ∀ {p : P}, p.1 ∈ Q → B.coordX hAP p ∈ S := by
    intro p hpQ
    obtain ⟨q, hq, hqp, hqQ⟩ := hex_pt B.isTriangle.ne_bc hoQ hwQ hpQ
    exact hinter_Q (B.isLine_diag hAP) (B.vertLine_spec hAP p).1
      (B.not_isParallel_diag_vertLine hAP p)
      ⟨B.o, B.o_mem_diag hAP, B.diunit hAP, B.diunit_mem_diag hAP, B.o_ne_diunit hAP, hoQ, heQ⟩
      ⟨p, (B.vertLine_spec hAP p).2.1, q, hq, hqp.symm, hpQ, hqQ⟩
      (B.coordX hAP p).1 ⟨(B.coordX hAP p).2, B.coordX_mem_vertLine hAP p⟩
  have hcoordY_Q : ∀ {p : P}, p.1 ∈ Q → B.coordY hAP p ∈ S := by
    intro p hpQ
    obtain ⟨q, hq, hqp, hqQ⟩ := hex_pt B.isTriangle.ne_ab.symm hoQ huQ hpQ
    exact hinter_Q (B.isLine_diag hAP) (B.horizLine_spec hAP p).1
      (B.not_isParallel_diag_horizLine hAP p)
      ⟨B.o, B.o_mem_diag hAP, B.diunit hAP, B.diunit_mem_diag hAP, B.o_ne_diunit hAP, hoQ, heQ⟩
      ⟨p, (B.horizLine_spec hAP p).2.1, q, hq, hqp.symm, hpQ, hqQ⟩
      (B.coordY hAP p).1 ⟨(B.coordY hAP p).2, B.coordY_mem_horizLine hAP p⟩
  have hS_sub : M.IsSubternar S := by
    rw [M.isSubternar_iff]
    refine ⟨hoQ, heQ, ?_, ?_, ?_, ?_⟩
    · -- Closed under `T`:
      intro x hx a ha b hb
      have heaQ : ((B.coordChart hAP).symm (B.eDiag hAP, a)).1 ∈ Q := hfrom_Q heQ ha
      have hobQ : ((B.coordChart hAP).symm (B.oDiag hAP, b)).1 ∈ Q := hfrom_Q hoQ hb
      obtain ⟨q₁, hq₁, hq₁ne, hq₁Q⟩ := hex_pt (B.o_ne_fromCoord_e hAP a) hoQ heaQ hobQ
      obtain ⟨q₂, hq₂, hq₂ne, hq₂Q⟩ := hex_pt B.isTriangle.ne_bc hoQ hwQ hx
      let p : P := (B.coordChart hAP).symm (x, M.T x a b)
      have hp_aff : p ∈ B.affineLine hAP a b := (B.fromCoord_mem_affineLine_iff hAP x a b _).mpr rfl
      have hp_vert : p ∈ B.vertLine hAP x.1 := (B.fromCoord_spec hAP (x, M.T x a b)).1
      have hpQ : p.1 ∈ Q := hinter_Q (B.affineLine_spec hAP a b).1 (B.vertLine_spec hAP x.1).1
        (B.not_isParallel_affineLine_vertLine hAP a b x)
        ⟨_, (B.affineLine_spec hAP a b).2.1, q₁, hq₁, hq₁ne.symm, hobQ, hq₁Q⟩
        ⟨x.1, (B.vertLine_spec hAP x.1).2.1, q₂, hq₂, hq₂ne.symm, hx, hq₂Q⟩
        p ⟨hp_aff, hp_vert⟩
      have hy : B.coordY hAP p = M.T x a b :=
        congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply (x, M.T x a b))
      exact hy ▸ hcoordY_Q hpQ
    · -- Closed under `T2`:
      intro x hx a ha y hy
      set b := M.T2 x a y
      have heaQ : ((B.coordChart hAP).symm (B.eDiag hAP, a)).1 ∈ Q := hfrom_Q heQ ha
      have hxyQ : ((B.coordChart hAP).symm (x, y)).1 ∈ Q := hfrom_Q hx hy
      let p : P := (B.coordChart hAP).symm (x, y)
      have hp_aff : p ∈ B.affineLine hAP a b :=
        (B.fromCoord_mem_affineLine_iff hAP x a b y).mpr (M.T_T2 x a y).symm
      have hpar_eq : parallelThrough hAP (B.isLine_slopeLine hAP a) p = B.affineLine hAP a b :=
        (parallelThrough_unique hAP (B.isLine_slopeLine hAP a)
          (B.affineLine_spec hAP a b).1 hp_aff (B.affineLine_spec hAP a b).2.2).symm
      obtain ⟨q₁, hq₁, hq₁ne, hq₁Q⟩ := hex_pt (B.o_ne_fromCoord_e hAP a) hoQ heaQ hxyQ
      let pob : P := (B.coordChart hAP).symm (B.oDiag hAP, b)
      have hpobQ : pob.1 ∈ Q := hinter_Q (B.affineLine_spec hAP a b).1 B.isLine_vertAxis
        (by
          have h := B.not_isParallel_affineLine_vertLine hAP a b (B.oDiag hAP)
          change ¬ IsParallel (B.affineLine hAP a b)
            (parallelThrough hAP B.isLine_vertAxis B.o) at h
          rwa [parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)] at h)
        ⟨p, hp_aff, q₁, hpar_eq ▸ hq₁, hq₁ne.symm, hxyQ, hq₁Q⟩
        ⟨B.o, refl_left B.o B.w, B.w, refl_right B.o B.w, B.isTriangle.ne_bc, hoQ, hwQ⟩
        pob ⟨(B.affineLine_spec hAP a b).2.1,
          (parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)) ▸
            (B.fromCoord_spec hAP (B.oDiag hAP, b)).1⟩
      have hb_eq : B.coordY hAP pob = b :=
        congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply (B.oDiag hAP, b))
      exact hb_eq ▸ hcoordY_Q hpobQ
    · -- Closed under `T3`:
      intro a ha b hb c hc d hd hac
      set x := M.T3 a b c d hac
      have heaQ : ((B.coordChart hAP).symm (B.eDiag hAP, a)).1 ∈ Q := hfrom_Q heQ ha
      have hobQ : ((B.coordChart hAP).symm (B.oDiag hAP, b)).1 ∈ Q := hfrom_Q hoQ hb
      have hecQ : ((B.coordChart hAP).symm (B.eDiag hAP, c)).1 ∈ Q := hfrom_Q heQ hc
      have hodQ : ((B.coordChart hAP).symm (B.oDiag hAP, d)).1 ∈ Q := hfrom_Q hoQ hd
      obtain ⟨q₁, hq₁, hq₁ne, hq₁Q⟩ := hex_pt (B.o_ne_fromCoord_e hAP a) hoQ heaQ hobQ
      obtain ⟨q₂, hq₂, hq₂ne, hq₂Q⟩ := hex_pt (B.o_ne_fromCoord_e hAP c) hoQ hecQ hodQ
      let p : P := (B.coordChart hAP).symm (x, M.T x a b)
      have hp1 : p ∈ B.affineLine hAP a b :=
        (B.fromCoord_mem_affineLine_iff hAP x a b _).mpr rfl
      have hp2 : p ∈ B.affineLine hAP c d :=
        (B.fromCoord_mem_affineLine_iff hAP x c d _).mpr (M.T_T3 a b c d hac)
      have hpQ : p.1 ∈ Q := hinter_Q (B.affineLine_spec hAP a b).1 (B.affineLine_spec hAP c d).1
        (B.not_isParallel_affineLine_of_ne hAP hac b d)
        ⟨_, (B.affineLine_spec hAP a b).2.1, q₁, hq₁, hq₁ne.symm, hobQ, hq₁Q⟩
        ⟨_, (B.affineLine_spec hAP c d).2.1, q₂, hq₂, hq₂ne.symm, hodQ, hq₂Q⟩
        p ⟨hp1, hp2⟩
      have hx_eq : B.coordX hAP p = x :=
        congrArg Prod.fst ((B.coordChart hAP).apply_symm_apply (x, M.T x a b))
      exact hx_eq ▸ hcoordX_Q hpQ
    · -- Closed under `T4'` and `T4''`:
      intro x hx y hy x' hx' y' hy' hxx'
      set a := M.T4' x y x' y' hxx'
      set b := M.T4'' x y x' y' hxx'
      let p₁ : P := (B.coordChart hAP).symm (x, y)
      let p₂ : P := (B.coordChart hAP).symm (x', y')
      have hp₁Q : p₁.1 ∈ Q := hfrom_Q hx hy
      have hp₂Q : p₂.1 ∈ Q := hfrom_Q hx' hy'
      have hp12 : p₁ ≠ p₂ := fun heq =>
        hxx' (congrArg Prod.fst ((B.coordChart hAP).symm.injective heq))
      have hp₁_aff : p₁ ∈ B.affineLine hAP a b :=
        (B.fromCoord_mem_affineLine_iff hAP x a b y).mpr (M.T_T4_left x y x' y' hxx').symm
      have hp₂_aff : p₂ ∈ B.affineLine hAP a b :=
        (B.fromCoord_mem_affineLine_iff hAP x' a b y').mpr (M.T_T4_right x y x' y' hxx').symm
      have hline_eq : line p₁ p₂ = B.affineLine hAP a b :=
        (B.affineLine_spec hAP a b).1.line_eq hp₁_aff hp₂_aff hp12
      -- Intercept `b ∈ S`:
      let pob : P := (B.coordChart hAP).symm (B.oDiag hAP, b)
      have hpobQ : pob.1 ∈ Q := hinter_Q (B.affineLine_spec hAP a b).1 B.isLine_vertAxis
        (by
          have h := B.not_isParallel_affineLine_vertLine hAP a b (B.oDiag hAP)
          change ¬ IsParallel (B.affineLine hAP a b)
            (parallelThrough hAP B.isLine_vertAxis B.o) at h
          rwa [parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)] at h)
        ⟨p₁, hp₁_aff, p₂, hp₂_aff, hp12, hp₁Q, hp₂Q⟩
        ⟨B.o, refl_left B.o B.w, B.w, refl_right B.o B.w, B.isTriangle.ne_bc, hoQ, hwQ⟩
        pob ⟨(B.affineLine_spec hAP a b).2.1,
          (parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)) ▸
            (B.fromCoord_spec hAP (B.oDiag hAP, b)).1⟩
      have hbS : b ∈ S := by
        have hb_eq : B.coordY hAP pob = b :=
          congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply (B.oDiag hAP, b))
        exact hb_eq ▸ hcoordY_Q hpobQ
      -- Slope `a ∈ S`:
      have hslope_eq : parallelThrough hAP ⟨p₁, p₂, hp12, rfl⟩ B.o = B.slopeLine hAP a :=
        (parallelThrough_unique hAP ⟨p₁, p₂, hp12, rfl⟩ (B.isLine_slopeLine hAP a)
          (refl_left B.o _)
          (by rw [hline_eq]; exact isParallel_symm (B.affineLine_spec hAP a b).2.2)).symm
      obtain ⟨q₁, hq₁, hq₁ne, hq₁Q⟩ := hex_pt (p := B.o) hp12 hp₁Q hp₂Q hoQ
      obtain ⟨q₂, hq₂, hq₂ne, hq₂Q⟩ := hex_pt (p := B.diunit hAP) B.isTriangle.ne_bc hoQ hwQ heQ
      let pea : P := (B.coordChart hAP).symm (B.eDiag hAP, a)
      have hpeaQ : pea.1 ∈ Q := hinter_Q (B.isLine_slopeLine hAP a)
        (B.vertLine_spec hAP (B.eDiag hAP).1).1
        (fun hp => B.not_isParallel_slopeLine_vertAxis hAP a
          (hAP.isParallel_trans (B.isLine_slopeLine hAP a)
            (B.vertLine_spec hAP (B.eDiag hAP).1).1 B.isLine_vertAxis hp
            (B.vertLine_spec hAP (B.eDiag hAP).1).2.2))
        ⟨B.o, refl_left B.o _, q₁, hslope_eq ▸ hq₁, hq₁ne.symm, hoQ, hq₁Q⟩
        ⟨(B.eDiag hAP).1, (B.vertLine_spec hAP (B.eDiag hAP).1).2.1, q₂, hq₂, hq₂ne.symm, heQ, hq₂Q⟩
        pea ⟨refl_right B.o _, (B.fromCoord_spec hAP (B.eDiag hAP, a)).1⟩
      have haS : a ∈ S := by
        have ha_eq : B.coordY hAP pea = a :=
          congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply (B.eDiag hAP, a))
        exact ha_eq ▸ hcoordY_Q hpeaQ
      exact ⟨haS, hbS⟩
  -- Step 3: `M.minSubternar ⊆ S`, hence `h.minSubplane ⊆ Q`.
  have hmin_sub : M.minSubternar ⊆ S := M.minSubternar_subset hS_sub
  intro z ⟨hzP, hzx, hzy⟩
  have hz_eq : ((B.coordChart hAP).symm
      (B.coordX hAP ⟨z, hzP⟩, B.coordY hAP ⟨z, hzP⟩)).1 = z :=
    congrArg Subtype.val ((B.coordChart hAP).symm_apply_apply ⟨z, hzP⟩)
  rw [← hz_eq]
  exact hfrom_Q (hmin_sub hzx) (hmin_sub hzy)

end TriangleChar

end Liner
