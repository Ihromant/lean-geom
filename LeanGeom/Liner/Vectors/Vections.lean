import LeanGeom.Liner.Vectors.VectorSubparallel

/-!
# Transformation Groups Preserving Vectors (Chapter 14, §14.7)

Formalization of §14.7 of *Liner Geometry*:
- Definition 14.7.4 (`IsLinevection`, `IsVection`, `IsFunvection`).
- Proposition 14.7.5 (all 8 parts: `IsLinevection.isVection`, `IsVection.isFunvection`,
  `IsVection.isDilation`, `isFunvection_iff_comm_tra`,
  `isTranslation_of_isFunvection_of_isDilation`,
  `IsTranslation.isLinevection`, `vection_tfae`, `isDilation_of_isFunvection_of_union_lines`).
- Corollaries 14.7.6, 14.7.7, 14.7.8.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- The orbit of a point `o : X` under all functional vectors, `{y | ∃ v ∈ \vec{X}, (o, y) ∈ v}`. -/
def funVecOrbit (X : Type u) [Liner X] (o : X) : Set X :=
  {y : X | ∃ v : Set (X × X), IsFunVector v ∧ (o, y) ∈ v}

/-- The restriction of an automorphism `A` to a subset `L`, as a relation `{(x, A x) | x ∈ L}`. -/
def restrGraph (A : LinerEquiv X X) (L : Set X) : Set (X × X) :=
  {p : X × X | p.1 ∈ L ∧ p.2 = A p.1}

/-! ### Definition 14.7.4 -/

/-- Definition 14.7.4 (1): An automorphism `A` is a linevection if for every line `L`,
its restriction `A|_L` is a line translation. -/
def IsLinevection (A : LinerEquiv X X) : Prop :=
  ∀ L : Set X, IsLine L → IsLineTranslation (restrGraph A L)

/-- Definition 14.7.4 (2): An automorphism `A` is a vection if `A(x)A(y) # xy` for all `x, y`. -/
def IsVection (A : LinerEquiv X X) : Prop :=
  ∀ x y : X, TraEquiv (A x) (A y) x y

/-- Definition 14.7.4 (3): An automorphism `A` is a funvection if `A(x)A(y) # xy` for every
Thalesian pair `xy`. -/
def IsFunvection (A : LinerEquiv X X) : Prop :=
  ∀ x y : X, IsThalesianPair x y → TraEquiv (A x) (A y) x y

/-! ### Proposition 14.7.5 -/

/-- Proposition 14.7.5 (1): Every linevection is a vection. -/
theorem IsLinevection.isVection (hAffSp : IsAffineSpace X) {A : LinerEquiv X X}
    (hA : IsLinevection A) : IsVection A := by
  intro x y
  by_cases hxy : x = y
  · subst hxy
    exact TraEquiv.diag hAffSp (A x) x
  · have hL : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    have hT : IsLineTranslation (restrGraph A (line x y)) := hA (line x y) hL
    exact TraEquiv.symm hAffSp
      ⟨restrGraph A (line x y), hT, ⟨refl_left x y, rfl⟩, ⟨refl_right x y, rfl⟩⟩

/-- Proposition 14.7.5 (2): Every vection is a funvection. -/
theorem IsVection.isFunvection {A : LinerEquiv X X} (hA : IsVection A) : IsFunvection A :=
  fun x y _ => hA x y

/-- Proposition 14.7.5 (3): Every vection is a dilation. -/
theorem IsVection.isDilation (hAffSp : IsAffineSpace X) {A : LinerEquiv X X}
    (hA : IsVection A) : IsDilation A := by
  intro L hL
  obtain ⟨x, y, hxy, rfl⟩ := hL
  rw [A.image_line]
  exact vec_eq_imp_isParallel hAffSp ((vec_eq_vec_iff hAffSp (A x) (A y) x y).mpr (hA x y))

/-- Proposition 14.7.5 (4): `A` is a funvection iff `A` commutes with every translation `T`. -/
theorem isFunvection_iff_comm_tra (hAffSp : IsAffineSpace X) (A : LinerEquiv X X) :
    IsFunvection A ↔ ∀ T : LinerEquiv X X, IsTranslation T → A * T = T * A := by
  constructor
  · intro hA T hT
    by_cases h1 : T = 1
    · subst h1; simp
    · ext x
      have hTh : IsThalesianPair x (T x) :=
        (isFunVector_vec_iff x (T x)).mp
        (hT.funGraph_eq_vec hAffSp x ▸ hT.funGraph_isFunVector hAffSp)
      have htr : TraEquiv x (T x) (A x) (A (T x)) :=
        TraEquiv.symm hAffSp (hA x (T x) hTh)
      obtain ⟨S, hS, hxAx, hTxATx⟩ := htr
      have hxne : x ≠ T x := (hT.apply_ne_self h1 x).symm
      have hdom : Prod.fst '' S = line x (T x) :=
        (hS.2.1.line_eq ⟨(x, A x), hxAx, rfl⟩ ⟨(T x, A (T x)), hTxATx, rfl⟩ hxne).symm
      have hTL : T '' (Prod.fst '' S) = Prod.fst '' S := by
        rw [hdom]
        exact hT.orbitLines_map_eq h1 (line_mem_orbitLines T x)
      have hcomm := hS.comm_translation hAffSp hT hTL
      have hmem : (x, A (T x)) ∈ relComp S (funGraph T) := ⟨T x, rfl, hTxATx⟩
      rw [← hcomm] at hmem
      obtain ⟨z, hxz, hzv⟩ := hmem
      have hzAx : z = A x := hS.1.1 x z (A x) hxz hxAx
      rw [hzAx] at hzv
      exact hzv
  · intro hcomm x y hTh
    have hfun : IsFunVector (vec x y) := (isFunVector_vec_iff x y).mpr hTh
    obtain ⟨T, hT, hG⟩ := hfun.exists_isTranslation hAffSp
    have hTx : T x = y := by
      have hmem : (x, y) ∈ funGraph T := by rw [hG]; exact mem_vec_self hAffSp x y
      exact hmem.symm
    have hAT : A (T x) = T (A x) := congr_arg (fun f : LinerEquiv X X => f x) (hcomm T hT)
    have hmem : (A x, A y) ∈ funGraph T := by
      change A y = T (A x)
      rw [← hTx, hAT]
    rw [hG] at hmem
    exact hmem

/-- Helper: `2 ≤ rank (funVecOrbit X o)` implies there exists a nonzero functional vector. -/
private lemma exists_ne_zeroVec_of_two_le_rank {o : X}
    (hrk : (2 : Cardinal.{u}) ≤ rank (funVecOrbit X o)) :
    ∃ v : Set (X × X), IsFunVector v ∧ v ≠ zeroVec X := by
  by_contra hall
  push Not at hall
  have hsub : funVecOrbit X o ⊆ {o} := by
    rintro y ⟨v, hv, hoy⟩
    have hv0 : v = zeroVec X := hall v hv
    rw [hv0] at hoy
    exact hoy.symm
  have hle : rank (funVecOrbit X o) ≤ 1 := by
    calc rank (funVecOrbit X o) ≤ rank ({o} : Set X) := rank_mono hsub
      _ = 1 := rank_singleton o
  have h21 : (2 : Cardinal.{u}) ≤ 1 := hrk.trans hle
  norm_num at h21

/-- Proposition 14.7.5 (5): If `2 ≤ rank (funVecOrbit X o)` (so there exists a nonzero
functional vector), then every automorphism that is both a funvection and a dilation is
a translation. -/
theorem isTranslation_of_isFunvection_of_isDilation (hAffSp : IsAffineSpace X) {o : X}
    (hrk : (2 : Cardinal.{u}) ≤ rank (funVecOrbit X o)) {A : LinerEquiv X X}
    (hfun : IsFunvection A) (hdil : IsDilation A) : IsTranslation A := by
  refine ⟨hdil, ?_⟩
  by_cases h1 : A = 1
  · exact Or.inl h1
  · right
    ext x
    simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
    intro hAx
    obtain ⟨v, hv, hv0⟩ := exists_ne_zeroVec_of_two_le_rank hrk
    set y := funVecApply hv x
    have hxy : x ≠ y := by
      intro heq
      apply hv0
      rw [← vec_funVecApply hAffSp hv x, show funVecApply hv x = x from heq.symm,
        ← zeroVec_eq_vec hAffSp x]
    have hTh : IsThalesianPair x y :=
      (isFunVector_vec_iff x y).mp (by rw [vec_funVecApply hAffSp hv x]; exact hv)
    have htr : TraEquiv (A x) (A y) x y := hfun x y hTh
    rw [hAx] at htr
    have hAy : A y = y := by
      obtain ⟨w, _, huniq⟩ := hTh x
      exact (huniq (A y) htr).trans (huniq y (TraEquiv.refl hAffSp x y)).symm
    exact h1 (hdil.eq_one_of_two_fixed hAffSp.three_le_rank hxy hAx hAy)

/-- Helper: the restriction of a translation `T` to a line `L` disjoint from `T '' L` is a
line shift. -/
private lemma restrGraph_isLineShift_of_disjoint (hAffSp : IsAffineSpace X)
    {T : LinerEquiv X X} (hT : IsTranslation T) {L : Set X} (hL : IsLine L)
    (hdisj : L ∩ (T '' L) = ∅) : IsLineShift (restrGraph T L) := by
  obtain ⟨x, hxL, _⟩ := hL.exists_two_ne
  have hTx_not : T x ∉ L := fun h =>
    not_mem_of_inter_eq_empty hdisj h ⟨x, hxL, rfl⟩
  have hTne : T ≠ 1 := fun h1 => hTx_not (by rw [h1, LinerEquiv.one_apply]; exact hxL)
  obtain ⟨S, ⟨hS, hSdom, hxTx_S⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp hL hxL hTx_not
  obtain ⟨d, hd⟩ := hS.1.1
  have hTL : IsLine (T '' L) := by
    obtain ⟨a, b, hab, rfl⟩ := hL
    exact ⟨T a, T b, T.injective.ne hab, T.image_line a b⟩
  have hSrng : Prod.snd '' S = T '' L := by
    have hpar1 : IsParallel (Prod.snd '' S) L := by
      rw [← hSdom]; exact isParallel_symm hS.2
    have hpar3 : IsParallel (Prod.snd '' S) (T '' L) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hS.1.2.2 hL hTL hpar1 (isParallel_symm (hT.isDilation L hL))
    exact (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hS.1.2.2) (isFlat_of_isLine hTL)
      ⟨T x, ⟨(x, T x), hxTx_S, rfl⟩, ⟨x, hxL, rfl⟩⟩).mp hpar3
  have hmem_S : ∀ u ∈ L, (u, T u) ∈ S := by
    intro u huL
    have hxTx' := hxTx_S
    rw [hd.2] at hxTx'
    have hxne : x ≠ T x := (hT.apply_ne_self hTne x).symm
    have hune : u ≠ T u := (hT.apply_ne_self hTne u).symm
    have hpar_ux : IsParallel (line u (T u)) (line x (T x)) :=
      hT.orbitLines_isParallel hAffSp.isKRanked_three hTne
        (line_mem_orbitLines T u) (line_mem_orbitLines T x)
    have hline_x : line x (T x) = dirLine x d :=
      (dirLine_isLine x d).line_eq (mem_dirLine x d) (hxTx'.2.2 ▸ mem_dirLine (T x) d) hxne
    have hpar_ud : IsParallel (line u (T u)) (dirLine u d) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        ⟨u, T u, hune, rfl⟩ (dirLine_isLine x d) (dirLine_isLine u d)
        (hline_x ▸ hpar_ux) (dirLine_isParallel x u d)
    have hline_u : line u (T u) = dirLine u d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line u (T u))
        (isFlat_of_isLine (dirLine_isLine u d)) ⟨u, refl_left u (T u), mem_dirLine u d⟩).mp hpar_ud
    have hTu_dir : T u ∈ dirLine u d := by rw [← hline_u]; exact refl_right u (T u)
    have hdir_eq : dirLine u d = dirLine (T u) d :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (dirLine_isLine u d))
        (isFlat_of_isLine (dirLine_isLine (T u) d))
        ⟨T u, hTu_dir, mem_dirLine (T u) d⟩).mp (dirLine_isParallel u (T u) d)
    rw [hd.2]
    exact ⟨by rw [hSdom]; exact huL, by rw [hSrng]; exact ⟨u, huL, rfl⟩, hdir_eq⟩
  have hS_eq : S = restrGraph T L := by
    ext ⟨u, v⟩
    constructor
    · intro huv
      have huL : u ∈ L := by rw [← hSdom]; exact ⟨(u, v), huv, rfl⟩
      exact ⟨huL, hd.1 u v (T u) huv (hmem_S u huL)⟩
    · rintro ⟨huL, hv⟩
      have hv' : v = T u := hv
      rw [hv']
      exact hmem_S u huL
  rw [← hS_eq]
  exact hS

private lemma restrGraph_isLineTranslation {A : LinerEquiv X X} {L : Set X} (hL : IsLine L)
    (hmem : InLineTraMonoid (restrGraph A L)) : IsLineTranslation (restrGraph A L) := by
  refine ⟨⟨fun _ _ _ h1 h2 => h1.2.trans h2.2.symm,
    fun _ _ _ h1 h2 => A.injective (h1.2.symm.trans h2.2)⟩, ?_, ?_, hmem⟩
  · convert hL using 1
    ext x
    exact ⟨fun ⟨_, h, hx⟩ => hx ▸ h.1, fun hx => ⟨(x, A x), ⟨hx, rfl⟩, rfl⟩⟩
  · have hAL : IsLine (A '' L) := by
      obtain ⟨a, b, hab, rfl⟩ := hL
      exact ⟨A a, A b, A.injective.ne hab, A.image_line a b⟩
    convert hAL using 1
    ext y
    exact ⟨fun ⟨p, hp, hy⟩ => ⟨p.1, hp.1, hp.2.symm.trans hy⟩,
      fun ⟨x, hx, hy⟩ => ⟨(x, y), ⟨hx, hy.symm⟩, rfl⟩⟩

private lemma equiv_isLine_image (A : LinerEquiv X X) {L : Set X} (hL : IsLine L) :
    IsLine (A '' L) := by
  obtain ⟨a, b, hab, rfl⟩ := hL
  exact ⟨A a, A b, A.injective.ne hab, A.image_line a b⟩

/-- Proposition 14.7.5 (6): If `A` is a translation and `rank (funVecOrbit X o) ≠ 2`, then
`A` is a linevection. -/
theorem IsTranslation.isLinevection (hAffSp : IsAffineSpace X) {o : X}
    (hrk : rank (funVecOrbit X o) ≠ 2) {A : LinerEquiv X X} (hA : IsTranslation A) :
    IsLinevection A := by
  intro L hL
  by_cases h1 : A = 1
  · subst h1
    obtain ⟨x, hxL, _⟩ := hL.exists_two_ne
    have hnot_univ : L ≠ Set.univ := by
      intro huniv
      have hrk2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
      rw [huniv] at hrk2
      have h3 := hAffSp.three_le_rank
      rw [hrk2] at h3
      norm_num at h3
    obtain ⟨u, hu_not⟩ : ∃ u : X, u ∉ L := by
      by_contra hall; push Not at hall; exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨S, ⟨hS, hSdom, _⟩, _⟩ :=
      existsUnique_lineShift_of_not_mem hAffSp hL hxL hu_not
    have hcomp : relComp (relInv S) S = restrGraph (1 : LinerEquiv X X) L := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨c, hac, hcb⟩
        have haL : a ∈ L := by rw [← hSdom]; exact ⟨(a, c), hac, rfl⟩
        have hab : a = b := (hS.isLineTranslation hAffSp).1.2 a b c hac hcb
        exact ⟨haL, hab.symm⟩
      · rintro ⟨haL, hab⟩
        have hab' : b = a := hab
        subst hab'
        have ha_dom : b ∈ Prod.fst '' S := by rw [hSdom]; exact haL
        obtain ⟨⟨a', c⟩, ha'c, ha'eq⟩ := ha_dom
        have ha' : a' = b := ha'eq
        subst ha'
        exact ⟨c, ha'c, ha'c⟩
    exact restrGraph_isLineTranslation hL (hcomp ▸
      InLineTraMonoid.comp ((hS.relInv hAffSp).isLineTranslation hAffSp).2.2.2
        (hS.isLineTranslation hAffSp).2.2.2)
  · by_cases hdisj : L ∩ (A '' L) = ∅
    · exact (restrGraph_isLineShift_of_disjoint hAffSp hA hL hdisj).isLineTranslation hAffSp
    · have hAL : A '' L = L :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (equiv_isLine_image A hL))
          (isFlat_of_isLine hL)
          (Set.nonempty_iff_ne_empty.mpr (by rw [Set.inter_comm]; exact hdisj))).mp
          (hA.isDilation L hL)
      have h2_le : (2 : Cardinal.{u}) ≤ rank (funVecOrbit X o) := by
        have ho_mem : o ∈ funVecOrbit X o := ⟨zeroVec X, zeroVec_isFunVector hAffSp, rfl⟩
        have hAo_mem : A o ∈ funVecOrbit X o :=
          ⟨funGraph A, hA.funGraph_isFunVector hAffSp, rfl⟩
        have hne : o ≠ A o := (hA.apply_ne_self h1 o).symm
        have hsub_fh : line o (A o) ⊆ flatHull (funVecOrbit X o) :=
          isFlat_flatHull (funVecOrbit X o) o (subset_flatHull _ ho_mem) (A o)
            (subset_flatHull _ hAo_mem)
        calc (2 : Cardinal.{u}) = rank (line o (A o)) :=
              ((isLine_iff_isFlat_and_rank_eq_two (line o (A o))).mp ⟨o, A o, hne, rfl⟩).2.symm
          _ ≤ rank (flatHull (funVecOrbit X o)) := rank_mono hsub_fh
          _ = rank (funVecOrbit X o) := rank_flatHull (funVecOrbit X o)
      have h2_lt : (2 : Cardinal.{u}) < rank (funVecOrbit X o) :=
        lt_of_le_of_ne h2_le hrk.symm
      obtain ⟨x, hxL, _⟩ := hL.exists_two_ne
      have hex_T : ∃ T : LinerEquiv X X, IsTranslation T ∧ T x ∉ L := by
        obtain ⟨L₀, hL₀, hoL₀, hpar₀⟩ : ∃ L₀ : Set X, IsLine L₀ ∧ o ∈ L₀ ∧ IsParallel L₀ L := by
          by_cases hoL : o ∈ L
          · exact ⟨L, hL, hoL, isParallel_refl L⟩
          · obtain ⟨L₀, ⟨hL₀, hoL₀, hpar₀⟩, _⟩ :=
              existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hoL
            exact ⟨L₀, hL₀, hoL₀, hpar₀⟩
        have hnot_sub : ¬ funVecOrbit X o ⊆ L₀ := by
          intro hsub
          have hle : rank (funVecOrbit X o) ≤ 2 := by
            calc rank (funVecOrbit X o) ≤ rank L₀ := rank_mono hsub
              _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L₀).mp hL₀).2
          exact not_lt_of_ge hle h2_lt
        rw [Set.not_subset] at hnot_sub
        obtain ⟨y, ⟨v, hv, hoy⟩, hy_not⟩ := hnot_sub
        obtain ⟨T, hT, hG⟩ := hv.exists_isTranslation hAffSp
        have hTo : T o = y := by rw [← hG] at hoy; exact hoy.symm
        refine ⟨T, hT, fun hTxL => hy_not ?_⟩
        have hpar_ox : IsParallel (line o (T o)) (line x (T x)) :=
          vec_eq_imp_isParallel hAffSp ((vec_eq_vec_iff hAffSp o (T o) x (T x)).mpr
            (hT.traEquiv_apply hAffSp o x))
        have hsub_xL : IsSubparallel (line x (T x)) L :=
          isSubparallel_of_subset (isFlat_of_isLine hL x hxL (T x) hTxL)
        have hsub_oL : IsSubparallel (line o (T o)) L₀ :=
          isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            (isFlat_line o (T o)) (isFlat_of_isLine hL) (isFlat_of_isLine hL₀)
            (isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              (isFlat_line o (T o)) (isFlat_line x (T x)) (isFlat_of_isLine hL) hpar_ox.1 hsub_xL)
            hpar₀.2
        rw [← hTo]
        exact ((isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL₀)
          ⟨o, refl_left o (T o), hoL₀⟩).mp hsub_oL) (refl_right o (T o))
      obtain ⟨T, hT, hTx_not⟩ := hex_T
      have hTL_line : IsLine (T '' L) := equiv_isLine_image T hL
      have hdisj1 : L ∩ (T '' L) = ∅ := by
        by_contra hne
        have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hTL_line)
          (isFlat_of_isLine hL) (Set.nonempty_iff_ne_empty.mpr
          (by rw [Set.inter_comm]; exact hne))).mp (hT.isDilation L hL)
        exact hTx_not (by rw [← heq]; exact ⟨x, hxL, rfl⟩)
      have hATinv : IsTranslation (A * T⁻¹) :=
        (traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).mul_mem hA
          ((traSubgroup hAffSp.isProaffine hAffSp.isRegular hAffSp.three_le_rank).inv_mem hT)
      have hdisj2 : (T '' L) ∩ ((A * T⁻¹) '' (T '' L)) = ∅ := by
        have himg : (A * T⁻¹) '' (T '' L) = L := by
          rw [← LinerEquiv.mul_image, inv_mul_cancel_right, hAL]
        rw [himg, Set.inter_comm]
        exact hdisj1
      have hS1 := restrGraph_isLineShift_of_disjoint hAffSp hT hL hdisj1
      have hS2 := restrGraph_isLineShift_of_disjoint hAffSp hATinv hTL_line hdisj2
      have hcomp : relComp (restrGraph (A * T⁻¹) (T '' L)) (restrGraph T L) = restrGraph A L := by
        ext ⟨u, v⟩
        constructor
        · rintro ⟨w, ⟨huL, hw⟩, ⟨_, hv⟩⟩
          have hw' : w = T u := hw
          have hv' : v = (A * T⁻¹) w := hv
          refine ⟨huL, ?_⟩
          change v = A u
          rw [hv', hw', ← LinerEquiv.mul_apply, inv_mul_cancel_right]
        · rintro ⟨huL, hv⟩
          have hv' : v = A u := hv
          refine ⟨T u, ⟨huL, rfl⟩, ⟨⟨u, huL, rfl⟩, ?_⟩⟩
          change v = (A * T⁻¹) (T u)
          rw [hv', ← LinerEquiv.mul_apply, inv_mul_cancel_right]
      exact restrGraph_isLineTranslation hL (hcomp ▸
        InLineTraMonoid.comp (hS2.isLineTranslation hAffSp).2.2.2
          (hS1.isLineTranslation hAffSp).2.2.2)

/-- Proposition 14.7.5 (7): If `3 ≤ rank (funVecOrbit X o)`, then translation, linevection,
vection, and (funvection ∧ dilation) are all equivalent. -/
theorem vection_tfae (hAffSp : IsAffineSpace X) {o : X}
    (hrk : (3 : Cardinal.{u}) ≤ rank (funVecOrbit X o)) (A : LinerEquiv X X) :
    List.TFAE [
      IsTranslation A,
      IsLinevection A,
      IsVection A,
      IsFunvection A ∧ IsDilation A
    ] := by
  have hne2 : rank (funVecOrbit X o) ≠ 2 := by
    intro h; rw [h] at hrk; norm_num at hrk
  have h2le : (2 : Cardinal.{u}) ≤ rank (funVecOrbit X o) :=
    le_trans (by norm_num) hrk
  tfae_have 1 → 2 := fun h => h.isLinevection hAffSp hne2
  tfae_have 2 → 3 := fun h => h.isVection hAffSp
  tfae_have 3 → 4 := fun h => ⟨h.isFunvection, h.isDilation hAffSp⟩
  tfae_have 4 → 1 := fun h => isTranslation_of_isFunvection_of_isDilation hAffSp h2le h.1 h.2
  tfae_finish

/-- Proposition 14.7.5 (8): If `X = ⋃_{T ∈ Tra(X)} line o (T o)` for some `o : X`, then every
funvection is a dilation. -/
theorem isDilation_of_isFunvection_of_union_lines (hAffSp : IsAffineSpace X) {o : X}
    (hcov : ∀ u : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ u ∈ line o (T o))
    {A : LinerEquiv X X} (hA : IsFunvection A) : IsDilation A := by
  intro L hL
  obtain ⟨L₀, hL₀, hoL₀, hpar₀⟩ : ∃ L₀ : Set X, IsLine L₀ ∧ o ∈ L₀ ∧ IsParallel L₀ L := by
    by_cases hoL : o ∈ L
    · exact ⟨L, hL, hoL, isParallel_refl L⟩
    · obtain ⟨L₀, ⟨hL₀, hoL₀, hpar₀⟩, _⟩ :=
        existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hoL
      exact ⟨L₀, hL₀, hoL₀, hpar₀⟩
  obtain ⟨u, huL₀, huo⟩ := hL₀.exists_ne o
  have hou : o ≠ u := huo.symm
  obtain ⟨T, hT, hu_line⟩ := hcov u
  have hTo_ne : o ≠ T o := by
    intro heq
    rw [← heq, line_self, Set.mem_singleton_iff] at hu_line
    exact hou hu_line.symm
  have hline_eq : line o (T o) = L₀ := by
    have hL1 : IsLine (line o (T o)) := ⟨o, T o, hTo_ne, rfl⟩
    exact (hL1.line_eq (refl_left o (T o)) hu_line hou).symm.trans (hL₀.line_eq hoL₀ huL₀ hou)
  have hToL₀ : T o ∈ L₀ := by rw [← hline_eq]; exact refl_right o (T o)
  have hTh : IsThalesianPair o (T o) :=
    (isFunVector_vec_iff o (T o)).mp (hT.funGraph_eq_vec hAffSp o ▸ hT.funGraph_isFunVector hAffSp)
  obtain ⟨x, hxL, _⟩ := hL.exists_two_ne
  set y := T x
  have hxy_tr : TraEquiv x y o (T o) := hT.traEquiv_apply hAffSp x o
  have hpar_xy : IsParallel (line x y) (line o (T o)) :=
    vec_eq_imp_isParallel hAffSp ((vec_eq_vec_iff hAffSp x y o (T o)).mpr hxy_tr)
  rw [hline_eq] at hpar_xy
  have hxy_ne : x ≠ y := fun h => hTo_ne ((hxy_tr.eq_of_eq h))
  have hpar_xL : IsParallel (line x y) L :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
      ⟨x, y, hxy_ne, rfl⟩ hL₀ hL hpar_xy hpar₀
  have hline_xy : line x y = L :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line x y) (isFlat_of_isLine hL)
      ⟨x, refl_left x y, hxL⟩).mp hpar_xL
  have hTh_xy : IsThalesianPair x y := hTh.of_traEquiv hAffSp (TraEquiv.symm hAffSp hxy_tr)
  have hAxy : TraEquiv (A x) (A y) x y := hA x y hTh_xy
  rw [← hline_xy, A.image_line]
  exact vec_eq_imp_isParallel hAffSp ((vec_eq_vec_iff hAffSp (A x) (A y) x y).mpr hAxy)

/-! ### Corollaries 14.7.6, 14.7.7, 14.7.8 -/

/-- Corollary 14.7.7: If `X = ⋃_{T ∈ Tra(X)} line o (T o)` for some `o : X`, then translation,
linevection, vection, and funvection are all equivalent. -/
theorem vection_tfae_of_union_lines (hAffSp : IsAffineSpace X) {o : X}
    (hcov : ∀ u : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ u ∈ line o (T o))
    (A : LinerEquiv X X) :
    List.TFAE [
      IsTranslation A,
      IsLinevection A,
      IsVection A,
      IsFunvection A
    ] := by
  have h3_le : (3 : Cardinal.{u}) ≤ rank (funVecOrbit X o) := by
    have huniv : flatHull (funVecOrbit X o) = Set.univ := by
      ext u
      simp only [Set.mem_univ, iff_true]
      obtain ⟨T, hT, hu⟩ := hcov u
      have ho_mem : o ∈ funVecOrbit X o := ⟨zeroVec X, zeroVec_isFunVector hAffSp, rfl⟩
      have hTo_mem : T o ∈ funVecOrbit X o := ⟨funGraph T, hT.funGraph_isFunVector hAffSp, rfl⟩
      exact isFlat_flatHull (funVecOrbit X o) o (subset_flatHull _ ho_mem) (T o)
        (subset_flatHull _ hTo_mem) hu
    calc (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hAffSp.three_le_rank
      _ = rank (flatHull (funVecOrbit X o)) := by rw [huniv]
      _ = rank (funVecOrbit X o) := rank_flatHull (funVecOrbit X o)
  have h4 := vection_tfae hAffSp h3_le A
  tfae_have 1 → 2 := (h4.out 1 2).mp
  tfae_have 2 → 3 := (h4.out 2 3).mp
  tfae_have 3 → 4 := fun h => h.isFunvection
  tfae_have 4 → 1 := fun h =>
    (h4.out 4 1).mp (And.intro h (isDilation_of_isFunvection_of_union_lines hAffSp hcov h))
  tfae_finish

/-- Corollary 14.7.8: In a Thalesian affine space, translation, linevection, vection, and
funvection are all equivalent. -/
theorem vection_tfae_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (A : LinerEquiv X X) :
    List.TFAE [
      IsTranslation A,
      IsLinevection A,
      IsVection A,
      IsFunvection A
    ] := by
  obtain ⟨o⟩ := hAffSp.nonempty
  have hTr : IsTranslationLiner X :=
    (isThalesian_iff_isTranslationLiner hAffSp.isLong_three hAffSp.isAffine hAffSp.isRegular).mp hTh
  apply vection_tfae_of_union_lines hAffSp (o := o)
  intro u
  obtain ⟨T, hT, hTu⟩ := hTr o u
  exact ⟨T, hT, hTu ▸ refl_right o (T o)⟩

end Liner
