import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Vectors
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.VectorAlgebra

/-!
# Coordinate Charts on Lines in Desarguesian Affine Spaces (Chapter 19, §19.1)

This file formalizes §19.1 of *Liner Geometry*:
- Coordinate charts `coordChart` on lines in Desarguesian affine spaces
- Lemma 19.1.1 (`coordChart_trans_add_tfae`)
- Lemma 19.1.2 (`coordChart_trans_mul`)
- Theorem 19.1.3 (`coordChart_trans_affine`)
- Lemma 19.1.4 (`isLineAffinity_iff_coordChart_eq_id`)
- Theorem 19.1.5 (`isLineAffinity_iff_coordChart_affine`)
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Every Desarguesian affine space is Thalesian. -/
lemma isThalesian_of_isDesarguesian_affineSpace (hAffSp : IsAffineSpace X)
    (hDes : IsDesarguesian X) : IsThalesian X := by
  obtain ⟨a, c, hac⟩ := hAffSp.exists_two_ne
  obtain ⟨v, hv, hva, hvc⟩ := hAffSp.isLong_three.exists_third_point hac
  have hlt : IsLineTriple a v c := ⟨hac, hv⟩
  have hdt : IsDesarguesianTriple a v c :=
    (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes a v c hlt
  refine isThalesian_of_exists_scalar_ne_zero_ne_one hAffSp
    ⟨portion a v c, ⟨a, v, c, hdt, rfl⟩, ?_, ?_⟩
  · exact mt (portion_eq_zeroScalar_iff hAffSp hlt).mp hva
  · exact mt (portion_eq_oneScalar_iff hAffSp hlt).mp hvc

/-- In a Desarguesian affine space, the coordinate chart `φ_{zu} : L ≃ Scalar X`
mapping `x ∈ L` to the portion `portion z x u`. -/
noncomputable def coordChart (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) :
    L ≃ Scalar X :=
  Equiv.ofBijective
    (fun x : L =>
      ⟨portion z x.1 u, z, x.1, u,
        (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes z x.1 u
          ⟨hzu, hL.line_eq hz hu hzu ▸ x.2⟩,
        rfl⟩)
    (by
      have hline : line z u = L := hL.line_eq hz hu hzu
      constructor
      · intro x y hxy
        have hpeq : portion z x.1 u = portion z y.1 u := congrArg Subtype.val hxy
        have hxlt : IsLineTriple z x.1 u := ⟨hzu, hline ▸ x.2⟩
        have hylt : IsLineTriple z y.1 u := ⟨hzu, hline ▸ y.2⟩
        have haff : AffEquiv z x.1 u z y.1 u :=
          (portion_eq_portion_iff hAffSp hxlt hylt).mp hpeq
        have huniq :=
          (isDesarguesian_iff_existsUnique_affEquiv hAffSp).mp hDes z y.1 u z u hylt hzu
        have hx_eq : x.1 = y.1 :=
          huniq.unique ⟨hline ▸ x.2, haff⟩ ⟨hline ▸ y.2, AffEquiv.refl hAffSp hylt⟩
        exact Subtype.ext hx_eq
      · intro s
        obtain ⟨y, hy_mem, hy_uniq⟩ := s.2.existsUnique_mem hzu
        have hyL : y ∈ L := hline ▸ (s.2.isPortion.isLineTriple_of_mem hy_mem).2
        refine ⟨⟨y, hyL⟩, Subtype.ext ?_⟩
        exact s.2.isPortion.portion_eq_of_mem hAffSp hy_mem)

lemma coordChart_val (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) (x : L) :
    (coordChart hAffSp hDes hL hz hu hzu x).1 = portion z x.1 u :=
  rfl

lemma coordChart_symm_mem (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u)
    (s : Scalar X) :
    (z, ((coordChart hAffSp hDes hL hz hu hzu).symm s).1, u) ∈ s.1 := by
  have h := congrArg Subtype.val ((coordChart hAffSp hDes hL hz hu hzu).apply_symm_apply s)
  rw [coordChart_val] at h
  rw [← h]
  exact mem_portion_self hAffSp ⟨hzu, hL.line_eq hz hu hzu ▸
    ((coordChart hAffSp hDes hL hz hu hzu).symm s).2⟩

lemma coordChart_left (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    coordChart hAffSp hDes hL hz hu hzu ⟨z, hz⟩ = 0 := by
  apply Subtype.ext
  exact (zeroScalar_eq_portion hAffSp hzu).symm

lemma coordChart_right (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u : X} (hz : z ∈ L) (hu : u ∈ L) (hzu : z ≠ u) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    coordChart hAffSp hDes hL hz hu hzu ⟨u, hu⟩ = 1 := by
  apply Subtype.ext
  exact (oneScalar_eq_portion hAffSp hzu).symm

/-- Lemma 19.1.1: Characterization of translation transition functions between coordinate charts
on a line in a Desarguesian affine space. -/
lemma coordChart_trans_add_tfae (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u o e : X}
    (hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ L) (he : e ∈ L) (hzu : z ≠ u) (hoe : o ≠ e) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    let φzu := coordChart hAffSp hDes hL hz hu hzu
    let φoe := coordChart hAffSp hDes hL ho he hoe
    List.TFAE [
      vec z u = vec o e,
      ∀ s : Scalar X, φzu (φoe.symm s) = s + φzu ⟨o, ho⟩,
      ∃ b : Scalar X, ∀ s : Scalar X, φzu (φoe.symm s) = s + b
    ] := by
  have hTh : IsThalesian X := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  let φzu := coordChart hAffSp hDes hL hz hu hzu
  let φoe := coordChart hAffSp hDes hL ho he hoe
  have hLzu : line z u = L := hL.line_eq hz hu hzu
  have hLoe : line o e = L := hL.line_eq ho he hoe
  have hfun : ∀ a b : X, IsFunVector (vec a b) := fun a b =>
    (isFunVector_vec_iff a b).mpr ((isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh a b)
  tfae_have 1 → 2 := by
    intro hvec s
    obtain ⟨T, hT, hTo⟩ := translationSpace_of_isThalesian hAffSp hTh o z
    have hTgraph : funGraph T = vec o z := by
      have hg := hT.funGraph_eq_vec hAffSp o
      rwa [hTo] at hg
    have hTe : T e = u := by
      have hswap : vec o z = vec e u := by
        have := vec_eq_swap_of_isThalesian hAffSp hTh hvec.symm
        exact this
      have hmem : (e, u) ∈ funGraph T := by
        rw [hTgraph, hswap]
        exact mem_vec_self hAffSp e u
      exact hmem.symm
    let x := φoe.symm s
    let x' := T x.1
    have hTxL : T '' L = L := by
      by_cases hT1 : T = 1
      · subst hT1; exact LinerEquiv.one_image L
      · have horb : line o (T o) ∈ orbitLines T := line_mem_orbitLines T o
        rw [hTo] at horb
        by_cases hoz : o = z
        · subst hoz
          have := hT.apply_ne_self hT1 o
          exact absurd hTo this
        · rw [hL.line_eq ho hz hoz] at horb
          exact hT.orbitLines_map_eq hT1 horb
    have hx'L : x' ∈ L := hTxL ▸ ⟨x.1, x.2, rfl⟩
    have hTaff : IsLineAffinity (equivRestrict T L) := by
      have hTlv : IsLinevection T :=
        ((vection_tfae_of_isThalesian hAffSp hTh T).out 1 2).mp hT
      have hlt : IsLineTranslation (equivRestrict T L) := hTlv L hL
      exact ⟨hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.inLineAffMonoid⟩
    have haff : AffEquiv o x.1 e z x' u :=
      ⟨equivRestrict T L, hTaff, ⟨ho, hTo.symm⟩, ⟨x.2, rfl⟩, ⟨he, hTe.symm⟩⟩
    have hpeq : portion z x' u = portion o x.1 e :=
      (portion_eq_portion_iff hAffSp ⟨hzu, hLzu ▸ hx'L⟩ ⟨hoe, hLoe ▸ x.2⟩).mpr
        (AffEquiv.symm hAffSp haff)
    have hzx' : vec z x' = vec o x.1 := by
      have hox' : (x.1, x') ∈ vec o z := by
        rw [← hTgraph]; rfl
      have heq : vec x.1 x' = vec o z :=
        (vec_eq_vec_iff hAffSp x.1 x' o z).mpr hox'
      exact (vec_eq_swap_of_isThalesian hAffSp hTh heq.symm).symm
    have hsum : vecAdd (vec z o) (vec z x') = vec z x.1 := by
      rw [hzx']
      exact vecAdd_vec hAffSp (hfun z o) (hfun o x.1)
    have hadd_eq := thalesianScalarAdd_eq_portion hAffSp hTh
      (φzu ⟨o, ho⟩).2 (φzu ⟨x', hx'L⟩).2 hzu
      (mem_portion_self hAffSp ⟨hzu, hLzu ▸ ho⟩)
      (mem_portion_self hAffSp ⟨hzu, hLzu ▸ hx'L⟩)
      hsum
    have hs_eq : portion o x.1 e = s.1 := by
      have := congrArg Subtype.val (φoe.apply_symm_apply s)
      exact this
    rw [add_comm]
    apply Subtype.ext
    change portion z x.1 u = thalesianScalarAdd (portion z o u) s.1
    rw [← hs_eq, ← hpeq]
    exact hadd_eq.1.symm
  tfae_have 2 → 3 := fun h => ⟨φzu ⟨o, ho⟩, h⟩
  tfae_have 3 → 1 := by
    rintro ⟨b, hb⟩
    have hb0 : φzu ⟨o, ho⟩ = b := by
      have h0 := hb 0
      have hφ0 : φoe.symm 0 = ⟨o, ho⟩ := by
        rw [Equiv.symm_apply_eq]
        exact (coordChart_left hAffSp hDes hL ho he hoe).symm
      rw [hφ0, zero_add] at h0
      exact h0
    have h1 : φzu ⟨e, he⟩ = 1 + φzu ⟨o, ho⟩ := by
      have h1' := hb 1
      have hφ1 : φoe.symm 1 = ⟨e, he⟩ := by
        rw [Equiv.symm_apply_eq]
        exact (coordChart_right hAffSp hDes hL ho he hoe).symm
      rw [hφ1, ← hb0] at h1'
      exact h1'
    have hsum_fun : IsFunVector (vecAdd (vec z u) (vec z o)) :=
      (hfun z u).vecAdd hAffSp (hfun z o)
    let e' := funVecApply hsum_fun z
    have hze' : vec z e' = vecAdd (vec z u) (vec z o) :=
      vec_funVecApply hAffSp hsum_fun z
    have hadd_eq := thalesianScalarAdd_eq_portion hAffSp hTh
      (oneScalar_isScalar hAffSp) (φzu ⟨o, ho⟩).2 hzu
      (by rw [oneScalar_eq_portion hAffSp hzu]; exact mem_portion_self hAffSp ⟨hzu, refl_right z u⟩)
      (mem_portion_self hAffSp ⟨hzu, hLzu ▸ ho⟩)
      hze'.symm
    have hpeq : portion z e' u = portion z e u := by
      have h1val := congrArg Subtype.val h1
      change portion z e u = thalesianScalarAdd (oneScalar X) (portion z o u) at h1val
      exact (h1val.trans hadd_eq.1).symm
    have he'L : e' ∈ L :=
      mem_flat_of_vecAdd_eq hAffSp (isFlat_of_isLine hL) hz hu ho (hfun z u) (hfun z o) hze'.symm
    have he'_eq : e' = e := by
      have : φzu ⟨e', he'L⟩ = φzu ⟨e, he⟩ := Subtype.ext hpeq
      exact congrArg Subtype.val (φzu.injective this)
    rw [he'_eq] at hze'
    have hcomm : vecAdd (vec z o) (vec z u) = vecAdd (vec z o) (vec o e) := by
      rw [vecAdd_comm_of_isThalesian hAffSp hTh ⟨z, o, rfl⟩ ⟨z, u, rfl⟩, ← hze',
        vecAdd_vec hAffSp (hfun z o) (hfun o e)]
    let := funVectorGroup hAffSp
    have hmul : (⟨vec z o, hfun z o⟩ : FunVector X) * ⟨vec z u, hfun z u⟩ =
        ⟨vec z o, hfun z o⟩ * ⟨vec o e, hfun o e⟩ := Subtype.ext hcomm
    exact congrArg Subtype.val (mul_left_cancel hmul)
  tfae_finish

/-- Lemma 19.1.2: Transition function between coordinate charts sharing the same origin `o`. -/
lemma coordChart_trans_mul (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {o u e : X}
    (ho : o ∈ L) (hu : u ∈ L) (he : e ∈ L) (hou : o ≠ u) (hoe : o ≠ e) (s : Scalar X) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    coordChart hAffSp hDes hL ho hu hou ((coordChart hAffSp hDes hL ho he hoe).symm s) =
      s * coordChart hAffSp hDes hL ho hu hou ⟨e, he⟩ := by
  have hTh : IsThalesian X := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  let x := (coordChart hAffSp hDes hL ho he hoe).symm s
  have hoxe : (o, x.1, e) ∈ s.1 := coordChart_symm_mem hAffSp hDes hL ho he hoe s
  have hoeu : (o, e, u) ∈ (coordChart hAffSp hDes hL ho hu hou ⟨e, he⟩).1 :=
    mem_portion_self hAffSp ⟨hou, hL.line_eq ho hu hou ▸ he⟩
  have hmul := portionMul_eq_portion hAffSp s.2.isPortion
    (coordChart hAffSp hDes hL ho hu hou ⟨e, he⟩).2.isPortion (Or.inl s.2) hoxe hoeu
  exact Subtype.ext hmul.symm

/-- Theorem 19.1.3: The transition function between any two coordinate charts on a line in a
Desarguesian affine space is affine.
(Note: the book statement has `φ_{oe} ∘ φ_{zu}⁻¹` by typo; the proof and correct formula are
`φ_{zu} ∘ φ_{oe}⁻¹`.) -/
theorem coordChart_trans_affine (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L : Set X} (hL : IsLine L) {z u o e : X}
    (hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ L) (he : e ∈ L) (hzu : z ≠ u) (hoe : o ≠ e)
    (s : Scalar X) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    let φzu := coordChart hAffSp hDes hL hz hu hzu
    let φoe := coordChart hAffSp hDes hL ho he hoe
    φzu (φoe.symm s) = s * (φzu ⟨e, he⟩ - φzu ⟨o, ho⟩) + φzu ⟨o, ho⟩ := by
  have hTh : IsThalesian X := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  let φzu := coordChart hAffSp hDes hL hz hu hzu
  let φoe := coordChart hAffSp hDes hL ho he hoe
  have hfun : IsFunVector (vec z u) :=
    (isFunVector_vec_iff z u).mpr ((isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh z u)
  let v := funVecApply hfun o
  have hov_eq : vec o v = vec z u := vec_funVecApply hAffSp hfun o
  have hov : o ≠ v := by
    intro h
    have htra : TraEquiv o v z u := (vec_eq_vec_iff hAffSp o v z u).mp hov_eq
    exact hzu (htra.eq_of_eq h)
  have hvL : v ∈ L := by
    have hpar : IsParallel (line o v) (line z u) := vec_eq_imp_isParallel hAffSp hov_eq
    rw [hL.line_eq hz hu hzu] at hpar
    have hEq : line o v = L :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line o v) (isFlat_of_isLine hL)
        ⟨o, refl_left o v, ho⟩).mp hpar
    exact hEq ▸ refl_right o v
  let φov := coordChart hAffSp hDes hL ho hvL hov
  have hstep : ∀ t : Scalar X, φzu (φoe.symm t) = t * φov ⟨e, he⟩ + φzu ⟨o, ho⟩ := by
    intro t
    have h12 := (coordChart_trans_add_tfae hAffSp hDes hL hz hu ho hvL hzu hov).out 1 2
    have h1 : φzu (φov.symm (φov (φoe.symm t))) = φov (φoe.symm t) + φzu ⟨o, ho⟩ :=
      h12.mp hov_eq.symm (φov (φoe.symm t))
    rw [φov.symm_apply_apply] at h1
    rw [h1, coordChart_trans_mul hAffSp hDes hL ho hvL he hov hoe t]
  have h1 := hstep 1
  have hφ1 : φoe.symm 1 = ⟨e, he⟩ := by
    rw [Equiv.symm_apply_eq]
    exact (coordChart_right hAffSp hDes hL ho he hoe).symm
  rw [hφ1, one_mul] at h1
  have hφove : φov ⟨e, he⟩ = φzu ⟨e, he⟩ - φzu ⟨o, ho⟩ := eq_sub_of_add_eq h1.symm
  exact (hstep s).trans (by rw [hφove])

/-- Lemma 19.1.4: A bijection `F : L ≃ L'` between two lines in a Desarguesian affine space is a
line affinity iff `φ_{o'u'} ∘ F ∘ φ_{ou}⁻¹` is the identity on `Scalar X`. -/
lemma isLineAffinity_iff_coordChart_eq_id (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (F : L ≃ L')
    {o u : X} (ho : o ∈ L) (hu : u ∈ L) (hou : o ≠ u) :
    let o' := (F ⟨o, ho⟩).1
    let u' := (F ⟨u, hu⟩).1
    have ho' : o' ∈ L' := (F ⟨o, ho⟩).2
    have hu' : u' ∈ L' := (F ⟨u, hu⟩).2
    have ho'u' : o' ≠ u' := fun h => hou (congrArg Subtype.val (F.injective (Subtype.ext h)))
    let φou := coordChart hAffSp hDes hL ho hu hou
    let φo'u' := coordChart hAffSp hDes hL' ho' hu' ho'u'
    IsLineAffinity (equivGraph F) ↔ ∀ s : Scalar X, φo'u' (F (φou.symm s)) = s := by
  intro o' u' ho' hu' ho'u' φou φo'u'
  have hLou : line o u = L := hL.line_eq ho hu hou
  have hLo'u' : line o' u' = L' := hL'.line_eq ho' hu' ho'u'
  constructor
  · intro hF s
    let x := φou.symm s
    have haff : AffEquiv o x.1 u o' (F x).1 u' :=
      ⟨equivGraph F, hF, ⟨⟨o, ho⟩, rfl⟩, ⟨x, rfl⟩, ⟨⟨u, hu⟩, rfl⟩⟩
    have hpeq : portion o' (F x).1 u' = portion o x.1 u :=
      (portion_eq_portion_iff hAffSp
        ⟨ho'u', by rw [hLo'u']; exact (F x).2⟩
        ⟨hou, by rw [hLou]; exact x.2⟩).mpr
        (AffEquiv.symm hAffSp haff)
    apply Subtype.ext
    rw [coordChart_val, hpeq]
    exact congrArg Subtype.val (φou.apply_symm_apply s)
  · intro hid
    obtain ⟨P₁, P₂, _, hA, hAdom, hArng, hAo, hAu⟩ :=
      exists_lineAffinity_two_points hAffSp hou ho'u'
    set A := relComp P₂ P₁
    rw [hLou] at hAdom
    rw [hLo'u'] at hArng
    have hEq : equivGraph F = A := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨x, hpx⟩
        have ha : a = x.1 := congrArg Prod.fst hpx
        have hb : b = (F x).1 := congrArg Prod.snd hpx
        subst ha; subst hb
        have hxdom : x.1 ∈ Prod.fst '' A := hAdom.symm ▸ x.2
        obtain ⟨⟨x₁, y⟩, hxyA, hx₁⟩ := hxdom
        simp only at hx₁
        subst hx₁
        have hyL' : y ∈ L' := hArng ▸ ⟨(x.1, y), hxyA, rfl⟩
        have haff : AffEquiv o x.1 u o' y u' := ⟨A, hA, hAo, hxyA, hAu⟩
        have hpeq : portion o' y u' = portion o x.1 u :=
          (portion_eq_portion_iff hAffSp ⟨ho'u', hLo'u' ▸ hyL'⟩ ⟨hou, hLou ▸ x.2⟩).mpr
            (AffEquiv.symm hAffSp haff)
        have hFx : φo'u' (F x) = φou x := by
          have := hid (φou x)
          rwa [φou.symm_apply_apply] at this
        have hy_eq : (⟨y, hyL'⟩ : L') = F x :=
          φo'u'.injective (Subtype.ext (hpeq.trans (congrArg Subtype.val hFx).symm))
        have hy_val : y = (F x).1 := congrArg Subtype.val hy_eq
        exact hy_val ▸ hxyA
      · intro habA
        have haL : a ∈ L := hAdom ▸ ⟨(a, b), habA, rfl⟩
        have hbL' : b ∈ L' := hArng ▸ ⟨(a, b), habA, rfl⟩
        let x : L := ⟨a, haL⟩
        have haff : AffEquiv o a u o' b u' := ⟨A, hA, hAo, habA, hAu⟩
        have hpeq : portion o' b u' = portion o a u :=
          (portion_eq_portion_iff hAffSp ⟨ho'u', hLo'u' ▸ hbL'⟩ ⟨hou, hLou ▸ haL⟩).mpr
            (AffEquiv.symm hAffSp haff)
        have hFx : φo'u' (F x) = φou x := by
          have := hid (φou x)
          rwa [φou.symm_apply_apply] at this
        have hb_eq : (⟨b, hbL'⟩ : L') = F x :=
          φo'u'.injective (Subtype.ext (hpeq.trans (congrArg Subtype.val hFx).symm))
        exact ⟨x, Prod.ext rfl (congrArg Subtype.val hb_eq)⟩
    rw [hEq]
    exact hA

/-- Theorem 19.1.5: Coordinate description of line affinities between two lines in a Desarguesian
affine space. -/
theorem isLineAffinity_iff_coordChart_affine (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ)
    {z u o e : X} (hz : z ∈ L) (hu : u ∈ L) (ho : o ∈ Λ) (he : e ∈ Λ)
    (hzu : z ≠ u) (hoe : o ≠ e) (F : L → Λ) :
    let hTh := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
    letI := thalesianScalarDivisionRing hAffSp hTh
    let φzu := coordChart hAffSp hDes hL hz hu hzu
    let φoe := coordChart hAffSp hDes hΛ ho he hoe
    (∃ eF : L ≃ Λ, (∀ x : L, eF x = F x) ∧ IsLineAffinity (equivGraph eF)) ↔
      ∃ a b : Scalar X, a ≠ 0 ∧ ∀ s : Scalar X, φoe (F (φzu.symm s)) = s * a + b := by
  have hTh : IsThalesian X := isThalesian_of_isDesarguesian_affineSpace hAffSp hDes
  let := thalesianScalarDivisionRing hAffSp hTh
  let φzu := coordChart hAffSp hDes hL hz hu hzu
  let φoe := coordChart hAffSp hDes hΛ ho he hoe
  constructor
  · rintro ⟨eF, heF, hAff⟩
    let z' := (eF ⟨z, hz⟩).1
    let u' := (eF ⟨u, hu⟩).1
    have hz' : z' ∈ Λ := (eF ⟨z, hz⟩).2
    have hu' : u' ∈ Λ := (eF ⟨u, hu⟩).2
    have hz'u' : z' ≠ u' := fun h => hzu (congrArg Subtype.val (eF.injective (Subtype.ext h)))
    let φz'u' := coordChart hAffSp hDes hΛ hz' hu' hz'u'
    have hid : ∀ s : Scalar X, φz'u' (eF (φzu.symm s)) = s :=
      (isLineAffinity_iff_coordChart_eq_id hAffSp hDes hL hΛ eF hz hu hzu).mp hAff
    refine ⟨φoe ⟨u', hu'⟩ - φoe ⟨z', hz'⟩, φoe ⟨z', hz'⟩, ?_, ?_⟩
    · intro ha0
      have hEq : φoe ⟨u', hu'⟩ = φoe ⟨z', hz'⟩ := sub_eq_zero.mp ha0
      exact hz'u' (congrArg Subtype.val (φoe.injective hEq)).symm
    · intro s
      rw [← heF (φzu.symm s)]
      have h1 : eF (φzu.symm s) = φz'u'.symm s :=
        φz'u'.injective (by rw [hid s, φz'u'.apply_symm_apply])
      rw [h1]
      exact coordChart_trans_affine hAffSp hDes hΛ ho he hz' hu' hoe hz'u' s
  · rintro ⟨a, b, ha0, hΦ⟩
    have hFz_val : φoe (F ⟨z, hz⟩) = b := by
      have h0 := hΦ 0
      have hφ0 : φzu.symm 0 = ⟨z, hz⟩ := by
        rw [Equiv.symm_apply_eq]
        exact (coordChart_left hAffSp hDes hL hz hu hzu).symm
      rw [hφ0, zero_mul, zero_add] at h0
      exact h0
    have hFu_val : φoe (F ⟨u, hu⟩) = a + b := by
      have h1 := hΦ 1
      have hφ1 : φzu.symm 1 = ⟨u, hu⟩ := by
        rw [Equiv.symm_apply_eq]
        exact (coordChart_right hAffSp hDes hL hz hu hzu).symm
      rw [hφ1, one_mul] at h1
      exact h1
    have hFzu : (F ⟨z, hz⟩).1 ≠ (F ⟨u, hu⟩).1 := by
      intro h
      have hEq : φoe (F ⟨z, hz⟩) = φoe (F ⟨u, hu⟩) := congrArg φoe (Subtype.ext h)
      rw [hFz_val, hFu_val] at hEq
      exact ha0 (add_right_cancel (hEq.symm.trans (zero_add b).symm))
    obtain ⟨P₁, P₂, _, hA, hAdom, hArng, hAz, hAu⟩ :=
      exists_lineAffinity_two_points hAffSp hzu hFzu
    set A := relComp P₂ P₁
    have hAdom' : Prod.fst '' A = L := by rw [hAdom, hL.line_eq hz hu hzu]
    have hArng' : Prod.snd '' A = Λ := by
      rw [hArng, hΛ.line_eq (F ⟨z, hz⟩).2 (F ⟨u, hu⟩).2 hFzu]
    have hAbij : ∃ eA : L ≃ Λ, equivGraph eA = A := by
      have hex : ∀ x : L, ∃! y : Λ, (x.1, y.1) ∈ A := by
        intro x
        have hxdom : x.1 ∈ Prod.fst '' A := hAdom'.symm ▸ x.2
        obtain ⟨⟨x₁, y⟩, hxyA, hx₁⟩ := hxdom
        simp only at hx₁
        subst hx₁
        have hyΛ : y ∈ Λ := hArng' ▸ ⟨(x.1, y), hxyA, rfl⟩
        exact ⟨⟨y, hyΛ⟩, hxyA, fun y' hy' => Subtype.ext (hA.1.1 x.1 y'.1 y hy' hxyA)⟩
      let fA : L → Λ := fun x => Classical.choose (hex x)
      have hfA : ∀ x : L, (x.1, (fA x).1) ∈ A := fun x => (Classical.choose_spec (hex x)).1
      have hfbij : Function.Bijective fA := by
        constructor
        · intro x₁ x₂ h
          have h2 : (x₂.1, (fA x₁).1) ∈ A := by rw [h]; exact hfA x₂
          exact Subtype.ext (hA.1.2 x₁.1 x₂.1 (fA x₁).1 (hfA x₁) h2)
        · intro y
          have hydom : y.1 ∈ Prod.snd '' A := hArng'.symm ▸ y.2
          obtain ⟨⟨x, y₁⟩, hxyA, hy₁⟩ := hydom
          simp only at hy₁
          subst hy₁
          have hxL : x ∈ L := hAdom' ▸ ⟨(x, y.1), hxyA, rfl⟩
          exact ⟨⟨x, hxL⟩, ((Classical.choose_spec (hex ⟨x, hxL⟩)).2 y hxyA).symm⟩
      refine ⟨Equiv.ofBijective fA hfbij, ?_⟩
      ext ⟨p, q⟩
      constructor
      · rintro ⟨x, hpq⟩
        have hp : p = x.1 := congrArg Prod.fst hpq
        have hq : q = (fA x).1 := congrArg Prod.snd hpq
        subst hp; subst hq
        exact hfA x
      · intro hpqA
        have hpL : p ∈ L := hAdom' ▸ ⟨(p, q), hpqA, rfl⟩
        have hqΛ : q ∈ Λ := hArng' ▸ ⟨(p, q), hpqA, rfl⟩
        have hq_eq : (⟨q, hqΛ⟩ : Λ) = fA ⟨p, hpL⟩ :=
          (Classical.choose_spec (hex ⟨p, hpL⟩)).2 ⟨q, hqΛ⟩ hpqA
        exact ⟨⟨p, hpL⟩, Prod.ext rfl (congrArg Subtype.val hq_eq)⟩
    obtain ⟨eA, heA_graph⟩ := hAbij
    have heA_aff : IsLineAffinity (equivGraph eA) := heA_graph.symm ▸ hA
    have heA_z : eA ⟨z, hz⟩ = F ⟨z, hz⟩ := by
      have hzA : (z, (eA ⟨z, hz⟩).1) ∈ A := heA_graph ▸ ⟨⟨z, hz⟩, rfl⟩
      exact Subtype.ext (hA.1.1 z (eA ⟨z, hz⟩).1 (F ⟨z, hz⟩).1 hzA hAz)
    have heA_u : eA ⟨u, hu⟩ = F ⟨u, hu⟩ := by
      have huA : (u, (eA ⟨u, hu⟩).1) ∈ A := heA_graph ▸ ⟨⟨u, hu⟩, rfl⟩
      exact Subtype.ext (hA.1.1 u (eA ⟨u, hu⟩).1 (F ⟨u, hu⟩).1 huA hAu)
    let z' := (eA ⟨z, hz⟩).1
    let u' := (eA ⟨u, hu⟩).1
    have hz' : z' ∈ Λ := (eA ⟨z, hz⟩).2
    have hu' : u' ∈ Λ := (eA ⟨u, hu⟩).2
    have hz'u' : z' ≠ u' := fun h => hzu (congrArg Subtype.val (eA.injective (Subtype.ext h)))
    let φz'u' := coordChart hAffSp hDes hΛ hz' hu' hz'u'
    have hidA : ∀ s : Scalar X, φz'u' (eA (φzu.symm s)) = s :=
      (isLineAffinity_iff_coordChart_eq_id hAffSp hDes hL hΛ eA hz hu hzu).mp heA_aff
    have heA_eq : ∀ x : L, eA x = F x := by
      intro x
      set s := φzu x
      have hx : x = φzu.symm s := (φzu.symm_apply_apply x).symm
      apply φoe.injective
      rw [hx, hΦ s]
      have h1 : eA (φzu.symm s) = φz'u'.symm s :=
        φz'u'.injective (by rw [hidA s, φz'u'.apply_symm_apply])
      rw [h1, coordChart_trans_affine hAffSp hDes hΛ ho he hz' hu' hoe hz'u' s]
      have hz'_eq : (⟨z', hz'⟩ : Λ) = F ⟨z, hz⟩ := heA_z
      have hu'_eq : (⟨u', hu'⟩ : Λ) = F ⟨u, hu⟩ := heA_u
      rw [hz'_eq, hu'_eq, hFz_val, hFu_val, add_sub_cancel_right]
    exact ⟨eA, heA_eq, heA_aff⟩

end Liner
