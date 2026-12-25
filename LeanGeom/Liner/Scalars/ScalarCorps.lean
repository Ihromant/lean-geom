import LeanGeom.Liner.Scalars.Homotheties
import Mathlib.Algebra.Field.Defs

/-!
# The Scalar Corps of an Affine Space (§16.9–16.10)

Formalization of Chapter 16, §16.9–16.10 of *Liner Geometry*:
* §16.9: Addition of scalars in Thalesian affine spaces (Thm 16.9.1, Thm 16.9.2, Thm 16.9.3),
  uniqueness of corps addition from multiplication and `01`-involution (Thm 16.9.9),
  the corps of scalars in Thalesian affine spaces (Thm 16.9.10), and agreement with `01`-involution
  (Thm 16.9.11).
* §16.10: Canonical corps structure on `Scalar X` for any affine space (Lem 16.10.1, Thm 16.10.2,
  Def 16.10.3).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- The subtype of scalars `ℝ_X` in a liner `X`. -/
abbrev Scalar (X : Type u) [Liner X] := {s : Set (X × X × X) // IsScalar s}

/-! ## §16.9. Scalars in Thalesian affine spaces -/

/-- **Theorem 16.9.1.** Addition of scalars in a Thalesian affine space. -/
def thalesianScalarAdd (α β : Set (X × X × X)) : Set (X × X × X) :=
  {t | IsLineTriple t.1 t.2.1 t.2.2 ∧
    ∃ x y : X, (t.1, x, t.2.2) ∈ α ∧ (t.1, y, t.2.2) ∈ β ∧
      vecAdd (vec t.1 x) (vec t.1 y) = vec t.1 t.2.1}

private lemma isFunVector_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (a b : X) : IsFunVector (vec a b) := by
  have h2 := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  exact h2 (vec a b) ⟨a, b, rfl⟩

private lemma eq_of_vec_eq_of_isThalesian (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {o x y : X} (h : vec o x = vec o y) : x = y := by
  have hfun := isFunVector_of_isThalesian hAffSp hTh o x
  obtain ⟨z, _, huniq⟩ := hfun.2 o
  exact (huniq x (mem_vec_self hAffSp o x)).trans (huniq y (h ▸ mem_vec_self hAffSp o y)).symm

/-- **Theorem 16.9.1.** If `o ≠ e`, `(o, x, e) ∈ α`, `(o, y, e) ∈ β`, and
`vec o x + vec o y = vec o z`, then `α + β = portion o z e` and `α + β` is a scalar. -/
theorem thalesianScalarAdd_eq_portion (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β)
    {o x y z e : X} (hoe : o ≠ e)
    (hx : (o, x, e) ∈ α) (hy : (o, y, e) ∈ β)
    (hsum : vecAdd (vec o x) (vec o y) = vec o z) :
    thalesianScalarAdd α β = portion o z e ∧ IsScalar (thalesianScalarAdd α β) := by
  have hx_mem : x ∈ line o e := (hα.isPortion.isLineTriple_of_mem hx).2
  have hy_mem : y ∈ line o e := (hβ.isPortion.isLineTriple_of_mem hy).2
  have hz_mem : z ∈ line o e :=
    mem_flat_of_vecAdd_eq hAffSp (isFlat_line o e) (refl_left o e) hx_mem hy_mem
      (isFunVector_of_isThalesian hAffSp hTh o x) (isFunVector_of_isThalesian hAffSp hTh o y) hsum
  have hoze : IsLineTriple o z e := ⟨hoe, hz_mem⟩
  have hDes_x := hα.isDesarguesianTriple_of_mem hAffSp hx
  have hDes_y := hβ.isDesarguesianTriple_of_mem hAffSp hy
  have heq : thalesianScalarAdd α β = portion o z e := by
    ext ⟨a, b, c⟩
    constructor
    · rintro ⟨habc, x', y', hx', hy', hsum'⟩
      obtain ⟨P₁, P₂, _, hA, hdom, hrng, hoa, hec⟩ :=
        exists_lineAffinity_two_points hAffSp hoe habc.1
      set A := relComp P₂ P₁
      have hx_dom : x ∈ Prod.fst '' A := hdom ▸ hx_mem
      rcases hx_dom with ⟨⟨x₀, x''⟩, hxx'', rfl⟩
      have hy_dom : y ∈ Prod.fst '' A := hdom ▸ hy_mem
      rcases hy_dom with ⟨⟨y₀, y''⟩, hyy'', rfl⟩
      have hz_dom : z ∈ Prod.fst '' A := hdom ▸ hz_mem
      rcases hz_dom with ⟨⟨z₀, b'⟩, hzb', rfl⟩
      have hx''_eq : x'' = x' := by
        obtain ⟨v₀, _, huniq⟩ := hDes_x.2 a c habc.1
        have h1 : x'' = v₀ := huniq x'' ⟨hrng ▸ ⟨(x₀, x''), hxx'', rfl⟩,
          AffEquiv.symm hAffSp ⟨A, hA, hoa, hxx'', hec⟩⟩
        have h2 : x' = v₀ := huniq x' ⟨(hα.isPortion.isLineTriple_of_mem hx').2,
          hα.isPortion.affEquiv_of_mem_mem hAffSp hx' hx⟩
        exact h1.trans h2.symm
      have hy''_eq : y'' = y' := by
        obtain ⟨v₀, _, huniq⟩ := hDes_y.2 a c habc.1
        have h1 : y'' = v₀ := huniq y'' ⟨hrng ▸ ⟨(y₀, y''), hyy'', rfl⟩,
          AffEquiv.symm hAffSp ⟨A, hA, hoa, hyy'', hec⟩⟩
        have h2 : y' = v₀ := huniq y' ⟨(hβ.isPortion.isLineTriple_of_mem hy').2,
          hβ.isPortion.affEquiv_of_mem_mem hAffSp hy' hy⟩
        exact h1.trans h2.symm
      have hsum_b' : vecAdd (vec a x') (vec a y') = vec a b' :=
        hA.map_vecAdd hAffSp hTh hoa (hx''_eq ▸ hxx'') (hy''_eq ▸ hyy'') hzb' hsum
      have hb_eq : b' = b := eq_of_vec_eq_of_isThalesian hAffSp hTh (hsum_b'.symm.trans hsum')
      exact ⟨habc, AffEquiv.symm hAffSp ⟨A, hA, hoa, hb_eq ▸ hzb', hec⟩⟩
    · rintro ⟨habc, heq_abc⟩
      rcases heq_abc.symm hAffSp with ⟨A, hA, hoa, hzb, hec⟩
      have hdom : Prod.fst '' A = line o e := hA.dom_eq_line hoe hoa hec
      have hrng : Prod.snd '' A = line a c := hA.rng_eq_line hoe hoa hec
      have hx_dom : x ∈ Prod.fst '' A := hdom ▸ hx_mem
      rcases hx_dom with ⟨⟨x₀, x'⟩, hxx', rfl⟩
      have hy_dom : y ∈ Prod.fst '' A := hdom ▸ hy_mem
      rcases hy_dom with ⟨⟨y₀, y'⟩, hyy', rfl⟩
      have hx'_mem : (a, x', c) ∈ α := by
        rw [← hα.isPortion.portion_eq_of_mem hAffSp hx]
        exact ⟨⟨habc.1, hrng ▸ ⟨(x₀, x'), hxx', rfl⟩⟩,
          AffEquiv.symm hAffSp ⟨A, hA, hoa, hxx', hec⟩⟩
      have hy'_mem : (a, y', c) ∈ β := by
        rw [← hβ.isPortion.portion_eq_of_mem hAffSp hy]
        exact ⟨⟨habc.1, hrng ▸ ⟨(y₀, y'), hyy', rfl⟩⟩,
          AffEquiv.symm hAffSp ⟨A, hA, hoa, hyy', hec⟩⟩
      exact ⟨habc, x', y', hx'_mem, hy'_mem, hA.map_vecAdd hAffSp hTh hoa hxx' hyy' hzb hsum⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  refine ⟨o, z, e, ?_, rfl⟩
  rw [isDesarguesianTriple_iff_fix hAffSp hoze]
  intro A hA hoo hee
  have hxx : (x, x) ∈ A := (isDesarguesianTriple_iff_fix hAffSp hDes_x.1).mp hDes_x A hA hoo hee
  have hyy : (y, y) ∈ A := (isDesarguesianTriple_iff_fix hAffSp hDes_y.1).mp hDes_y A hA hoo hee
  have hz_dom : z ∈ Prod.fst '' A := (hA.dom_eq_line hoe hoo hee) ▸ hz_mem
  rcases hz_dom with ⟨⟨z₀, z'⟩, hzz', rfl⟩
  have hsum' : vecAdd (vec o x) (vec o y) = vec o z' :=
    hA.map_vecAdd hAffSp hTh hoo hxx hyy hzz' hsum
  have hz'_eq : z' = z₀ := eq_of_vec_eq_of_isThalesian hAffSp hTh (hsum'.symm.trans hsum)
  exact hz'_eq ▸ hzz'

lemma IsScalar.thalesianAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) :
    IsScalar (thalesianScalarAdd α β) := by
  obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
  set x := scalarHomothetyFun hα o e
  set y := scalarHomothetyFun hβ o e
  have hx : (o, x, e) ∈ α := scalarHomothetyFun_mem hα hoe
  have hy : (o, y, e) ∈ β := scalarHomothetyFun_mem hβ hoe
  have hsum_fun := (isFunVector_of_isThalesian hAffSp hTh o x).vecAdd hAffSp
    (isFunVector_of_isThalesian hAffSp hTh o y)
  set z := funVecApply hsum_fun o
  have hsum : vecAdd (vec o x) (vec o y) = vec o z := (vec_funVecApply hAffSp hsum_fun o).symm
  exact (thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hoe hx hy hsum).2

/-- **Theorem 16.9.2 (1).** Associativity of scalar addition. -/
theorem thalesianScalarAdd_assoc (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α β γ : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) (hγ : IsScalar γ) :
    thalesianScalarAdd (thalesianScalarAdd α β) γ =
      thalesianScalarAdd α (thalesianScalarAdd β γ) := by
  obtain ⟨o, d, hod⟩ := hAffSp.exists_two_ne
  set a := scalarHomothetyFun hα o d
  set b := scalarHomothetyFun hβ o d
  set c := scalarHomothetyFun hγ o d
  have ha : (o, a, d) ∈ α := scalarHomothetyFun_mem hα hod
  have hb : (o, b, d) ∈ β := scalarHomothetyFun_mem hβ hod
  have hc : (o, c, d) ∈ γ := scalarHomothetyFun_mem hγ hod
  have hf_ab := (isFunVector_of_isThalesian hAffSp hTh o a).vecAdd hAffSp
    (isFunVector_of_isThalesian hAffSp hTh o b)
  have hf_bc := (isFunVector_of_isThalesian hAffSp hTh o b).vecAdd hAffSp
    (isFunVector_of_isThalesian hAffSp hTh o c)
  set x := funVecApply hf_ab o
  set y := funVecApply hf_bc o
  have hox : vecAdd (vec o a) (vec o b) = vec o x := (vec_funVecApply hAffSp hf_ab o).symm
  have hoy : vecAdd (vec o b) (vec o c) = vec o y := (vec_funVecApply hAffSp hf_bc o).symm
  have hf_xc := (isFunVector_of_isThalesian hAffSp hTh o x).vecAdd hAffSp
    (isFunVector_of_isThalesian hAffSp hTh o c)
  set z := funVecApply hf_xc o
  have hoz1 : vecAdd (vec o x) (vec o c) = vec o z := (vec_funVecApply hAffSp hf_xc o).symm
  have hoz2 : vecAdd (vec o a) (vec o y) = vec o z := by
    rw [← hoy, ← vecAdd_assoc, hox, hoz1]
  have ⟨hab_eq, hab_sc⟩ := thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hod ha hb hox
  have ⟨hbc_eq, hbc_sc⟩ := thalesianScalarAdd_eq_portion hAffSp hTh hβ hγ hod hb hc hoy
  have hx_mem : (o, x, d) ∈ thalesianScalarAdd α β :=
    hab_eq ▸ mem_portion_self hAffSp ⟨hod,
      mem_flat_of_vecAdd_eq hAffSp (isFlat_line o d) (refl_left o d)
        (hα.isPortion.isLineTriple_of_mem ha).2 (hβ.isPortion.isLineTriple_of_mem hb).2
        (isFunVector_of_isThalesian hAffSp hTh o a) (isFunVector_of_isThalesian hAffSp hTh o b) hox⟩
  have hy_mem : (o, y, d) ∈ thalesianScalarAdd β γ :=
    hbc_eq ▸ mem_portion_self hAffSp ⟨hod,
      mem_flat_of_vecAdd_eq hAffSp (isFlat_line o d) (refl_left o d)
        (hβ.isPortion.isLineTriple_of_mem hb).2 (hγ.isPortion.isLineTriple_of_mem hc).2
        (isFunVector_of_isThalesian hAffSp hTh o b) (isFunVector_of_isThalesian hAffSp hTh o c) hoy⟩
  rw [(thalesianScalarAdd_eq_portion hAffSp hTh hab_sc hγ hod hx_mem hc hoz1).1,
    (thalesianScalarAdd_eq_portion hAffSp hTh hα hbc_sc hod ha hy_mem hoz2).1]

/-- **Theorem 16.9.2 (2).** Commutativity of scalar addition. -/
theorem thalesianScalarAdd_comm (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α β : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) :
    thalesianScalarAdd α β = thalesianScalarAdd β α := by
  obtain ⟨o, d, hod⟩ := hAffSp.exists_two_ne
  set a := scalarHomothetyFun hα o d
  set b := scalarHomothetyFun hβ o d
  have ha : (o, a, d) ∈ α := scalarHomothetyFun_mem hα hod
  have hb : (o, b, d) ∈ β := scalarHomothetyFun_mem hβ hod
  have hf_ab := (isFunVector_of_isThalesian hAffSp hTh o a).vecAdd hAffSp
    (isFunVector_of_isThalesian hAffSp hTh o b)
  set c := funVecApply hf_ab o
  have h1 : vecAdd (vec o a) (vec o b) = vec o c := (vec_funVecApply hAffSp hf_ab o).symm
  have h2 : vecAdd (vec o b) (vec o a) = vec o c :=
    (vecAdd_comm_of_isThalesian hAffSp hTh ⟨o, b, rfl⟩ ⟨o, a, rfl⟩).trans h1
  rw [(thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hod ha hb h1).1,
    (thalesianScalarAdd_eq_portion hAffSp hTh hβ hα hod hb ha h2).1]

/-- **Theorem 16.9.2 (3).** `α + 0 = α`. -/
theorem thalesianScalarAdd_zero (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α : Set (X × X × X)} (hα : IsScalar α) :
    thalesianScalarAdd α (zeroScalar X) = α := by
  obtain ⟨o, d, hod⟩ := hAffSp.exists_two_ne
  set a := scalarHomothetyFun hα o d
  have ha : (o, a, d) ∈ α := scalarHomothetyFun_mem hα hod
  have h0 : (o, o, d) ∈ zeroScalar X := ⟨rfl, hod⟩
  have hsum : vecAdd (vec o a) (vec o o) = vec o a := by
    rw [← zeroVec_eq_vec hAffSp o, vecAdd_zero]
  rw [(thalesianScalarAdd_eq_portion hAffSp hTh hα (zeroScalar_isScalar hAffSp) hod ha h0 hsum).1]
  exact hα.isPortion.portion_eq_of_mem hAffSp ha

/-- **Theorem 16.9.2 (4).** Existence of additive inverses. -/
theorem exists_thalesianScalarAdd_eq_zero (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α : Set (X × X × X)} (hα : IsScalar α) :
    ∃ β : Set (X × X × X), IsScalar β ∧ thalesianScalarAdd α β = zeroScalar X := by
  obtain ⟨o, d, hod⟩ := hAffSp.exists_two_ne
  set a := scalarHomothetyFun hα o d
  have ha : (o, a, d) ∈ α := scalarHomothetyFun_mem hα hod
  have ha_mem : a ∈ line o d := (hα.isPortion.isLineTriple_of_mem ha).2
  have hf_ao := isFunVector_of_isThalesian hAffSp hTh a o
  set b := funVecApply hf_ao o
  have hob : vec o b = vec a o := vec_funVecApply hAffSp hf_ao o
  have hsum : vecAdd (vec o a) (vec o b) = vec o o := by
    rw [hob, vecAdd_vec hAffSp (isFunVector_of_isThalesian hAffSp hTh o a) hf_ao]
  have hb_mem : b ∈ line o d := by
    have hpar : IsSubparallel (line o b) (line o d) := by
      have h1 : IsParallel (line o b) (line a o) := vec_eq_imp_isParallel hAffSp hob
      have h2 : IsSubparallel (line a o) (line o d) := by
        rw [isSubparallel_iff_subset_of_inter_nonempty (isFlat_line o d)
          ⟨o, refl_right a o, refl_left o d⟩]
        exact isFlat_line o d a ha_mem o (refl_left o d)
      exact isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        (isFlat_line o b) (isFlat_line a o) (isFlat_line o d) h1.1 h2
    exact (isSubparallel_iff_subset_of_inter_nonempty (isFlat_line o d)
      ⟨o, refl_left o b, refl_left o d⟩).mp hpar (refl_right o b)
  have hobd : IsLineTriple o b d := ⟨hod, hb_mem⟩
  have hDes_b : IsDesarguesianTriple o b d := by
    rw [isDesarguesianTriple_iff_fix hAffSp hobd]
    intro A hA hoo hdd
    have haa : (a, a) ∈ A :=
      (isDesarguesianTriple_iff_fix hAffSp (hα.isPortion.isLineTriple_of_mem ha)).mp
        (hα.isDesarguesianTriple_of_mem hAffSp ha) A hA hoo hdd
    have hb_dom : b ∈ Prod.fst '' A := (hA.dom_eq_line hod hoo hdd) ▸ hb_mem
    rcases hb_dom with ⟨⟨b₀, b'⟩, hbb', rfl⟩
    have hsum' : vecAdd (vec o a) (vec o b') = vec o o :=
      hA.map_vecAdd hAffSp hTh hoo haa hbb' hoo hsum
    have hsum_eq : vec o b' = vec o b := by
      have h1 := congr_arg (vecAdd (vec a o)) hsum'
      have h2 := congr_arg (vecAdd (vec a o)) hsum
      simp only [← vecAdd_assoc] at h1 h2
      rw [vecAdd_vec hAffSp hf_ao (isFunVector_of_isThalesian hAffSp hTh o a),
        ← zeroVec_eq_vec hAffSp a, zero_vecAdd] at h1 h2
      exact h1.trans h2.symm
    exact (eq_of_vec_eq_of_isThalesian hAffSp hTh hsum_eq) ▸ hbb'
  have hβ : IsScalar (portion o b d) := ⟨o, b, d, hDes_b, rfl⟩
  refine ⟨portion o b d, hβ, ?_⟩
  rw [(thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hod ha (mem_portion_self hAffSp hobd) hsum).1]
  exact (zeroScalar_eq_portion hAffSp hod).symm

/-- **Theorem 16.9.3 (right distributivity, Lemma 16.9.4).** `(α + β) · σ = α · σ + β · σ`. -/
theorem thalesianScalarAdd_mul (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {α β σ : Set (X × X × X)} (hα : IsScalar α) (hβ : IsScalar β) (hσ : IsScalar σ) :
    portionMul (thalesianScalarAdd α β) σ =
      thalesianScalarAdd (portionMul α σ) (portionMul β σ) := by
  by_cases hσ0 : σ = zeroScalar X
  · rw [hσ0, portionMul_zeroScalar, portionMul_zeroScalar, portionMul_zeroScalar,
      thalesianScalarAdd_zero hAffSp hTh (zeroScalar_isScalar hAffSp)]
  · rcases hσ with ⟨o, s, e, hDesσ, rfl⟩
    have hos : o ≠ s := fun h => hσ0 ((portion_eq_zeroScalar_iff hAffSp hDesσ.1).mpr h.symm)
    set a := scalarHomothetyFun hα o s
    set b := scalarHomothetyFun hβ o s
    have ha : (o, a, s) ∈ α := scalarHomothetyFun_mem hα hos
    have hb : (o, b, s) ∈ β := scalarHomothetyFun_mem hβ hos
    have hf := (isFunVector_of_isThalesian hAffSp hTh o a).vecAdd hAffSp
      (isFunVector_of_isThalesian hAffSp hTh o b)
    set c := funVecApply hf o
    have hsum : vecAdd (vec o a) (vec o b) = vec o c := (vec_funVecApply hAffSp hf o).symm
    have ⟨hadd_eq, hadd_sc⟩ := thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hos ha hb hsum
    have hσs : IsScalar (portion o s e) := ⟨o, s, e, hDesσ, rfl⟩
    have hc_mem : (o, c, s) ∈ thalesianScalarAdd α β :=
      hadd_eq ▸ mem_portion_self hAffSp ⟨hos,
        mem_flat_of_vecAdd_eq hAffSp (isFlat_line o s) (refl_left o s)
          (hα.isPortion.isLineTriple_of_mem ha).2 (hβ.isPortion.isLineTriple_of_mem hb).2
          (isFunVector_of_isThalesian hAffSp hTh o a)
          (isFunVector_of_isThalesian hAffSp hTh o b) hsum⟩
    have hαs : portionMul α (portion o s e) = portion o a e :=
      portionMul_eq_portion hAffSp hα.isPortion hσs.isPortion (Or.inl hα) ha
        (mem_portion_self hAffSp hDesσ.1)
    have hβs : portionMul β (portion o s e) = portion o b e :=
      portionMul_eq_portion hAffSp hβ.isPortion hσs.isPortion (Or.inl hβ) hb
        (mem_portion_self hAffSp hDesσ.1)
    have hline : line o s = line o e := line_eq_of_mem (refl_left o e) hDesσ.1.2 hos
    have ha_e : (o, a, e) ∈ portionMul α (portion o s e) :=
      hαs ▸ mem_portion_self hAffSp ⟨hDesσ.1.1, hline ▸ (hα.isPortion.isLineTriple_of_mem ha).2⟩
    have hb_e : (o, b, e) ∈ portionMul β (portion o s e) :=
      hβs ▸ mem_portion_self hAffSp ⟨hDesσ.1.1, hline ▸ (hβ.isPortion.isLineTriple_of_mem hb).2⟩
    rw [portionMul_eq_portion hAffSp hadd_sc.isPortion hσs.isPortion (Or.inl hadd_sc) hc_mem
        (mem_portion_self hAffSp hDesσ.1),
      (thalesianScalarAdd_eq_portion hAffSp hTh (hα.mul hAffSp hσs) (hβ.mul hAffSp hσs)
        hDesσ.1.1 ha_e hb_e hsum).1]

/-- **Theorem 16.9.3 (left distributivity, simplified via homotheties).**
`σ · (α + β) = σ · α + σ · β`. -/
theorem mul_thalesianScalarAdd (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {σ α β : Set (X × X × X)} (hσ : IsScalar σ) (hα : IsScalar α) (hβ : IsScalar β) :
    portionMul σ (thalesianScalarAdd α β) =
      thalesianScalarAdd (portionMul σ α) (portionMul σ β) := by
  by_cases hσ0 : σ = zeroScalar X
  · rw [hσ0,
      (portionMul_zero_and_zero_mul hAffSp (hα.thalesianAdd hAffSp hTh hβ).isPortion).2,
      (portionMul_zero_and_zero_mul hAffSp hα.isPortion).2,
      (portionMul_zero_and_zero_mul hAffSp hβ.isPortion).2,
      thalesianScalarAdd_zero hAffSp hTh (zeroScalar_isScalar hAffSp)]
  · obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
    set a := scalarHomothetyFun hα o e
    set b := scalarHomothetyFun hβ o e
    have ha : (o, a, e) ∈ α := scalarHomothetyFun_mem hα hoe
    have hb : (o, b, e) ∈ β := scalarHomothetyFun_mem hβ hoe
    have hf := (isFunVector_of_isThalesian hAffSp hTh o a).vecAdd hAffSp
      (isFunVector_of_isThalesian hAffSp hTh o b)
    set c := funVecApply hf o
    have hsum : vecAdd (vec o a) (vec o b) = vec o c := (vec_funVecApply hAffSp hf o).symm
    have ⟨hadd_eq, hadd_sc⟩ := thalesianScalarAdd_eq_portion hAffSp hTh hα hβ hoe ha hb hsum
    set H := scalarHomothety hAffSp hσ hσ0 o
    have hHo : H o = o := (scalarHomothety_isHomothety hAffSp hσ hσ0 o).2
    have hscale : ∀ {γ : Set (X × X × X)} (hγ : IsScalar γ) {p : X},
        (o, p, e) ∈ γ → portionMul σ γ = portion o (H p) e ∧ (o, H p, e) ∈ portionMul σ γ := by
      intro γ hγ p hp
      by_cases hop : o = p
      · subst hop
        have hγ0 : γ = zeroScalar X := by
          rw [← hγ.isPortion.portion_eq_of_mem hAffSp hp]
          exact (portion_eq_zeroScalar_iff hAffSp (hγ.isPortion.isLineTriple_of_mem hp)).mpr rfl
        have hHp : H o = o := hHo
        rw [hγ0, portionMul_zeroScalar, hHp]
        exact ⟨zeroScalar_eq_portion hAffSp hoe, ⟨rfl, hoe⟩⟩
      · have hmemσ : (o, H p, p) ∈ σ := scalarHomothetyFun_mem hσ hop
        have hmul : portionMul σ γ = portion o (H p) e :=
          portionMul_eq_portion hAffSp hσ.isPortion hγ.isPortion (Or.inl hσ) hmemσ hp
        have hline : line o p = line o e :=
          line_eq_of_mem (refl_left o e) (hγ.isPortion.isLineTriple_of_mem hp).2 hop
        have hHp_mem : H p ∈ line o e :=
          hline ▸ (hσ.isPortion.isLineTriple_of_mem hmemσ).2
        exact ⟨hmul, hmul ▸ mem_portion_self hAffSp ⟨hoe, hHp_mem⟩⟩
    have hc_mem : (o, c, e) ∈ thalesianScalarAdd α β :=
      hadd_eq ▸ mem_portion_self hAffSp ⟨hoe,
        mem_flat_of_vecAdd_eq hAffSp (isFlat_line o e) (refl_left o e)
          (hα.isPortion.isLineTriple_of_mem ha).2 (hβ.isPortion.isLineTriple_of_mem hb).2
          (isFunVector_of_isThalesian hAffSp hTh o a)
          (isFunVector_of_isThalesian hAffSp hTh o b) hsum⟩
    have ⟨_, hHa⟩ := hscale hα ha
    have ⟨_, hHb⟩ := hscale hβ hb
    have ⟨hHc_eq, _⟩ := hscale hadd_sc hc_mem
    have htra_ac : TraEquiv a c o b := by
      have h1 : (o, c) ∈ vecAdd (vec o a) (vec o b) := hsum ▸ mem_vec_self hAffSp o c
      rcases h1 with ⟨a', hoa', ha'c⟩
      have ha'_eq : a' = a :=
        eq_of_vec_eq_of_isThalesian hAffSp hTh
          ((vec_eq_vec_iff hAffSp o a' o a).mpr hoa')
      exact ha'_eq ▸ ha'c
    have htra_H : TraEquiv (H a) (H c) o (H b) := by
      rw [← hHo]
      exact (H.traEquiv_iff a c o b).mpr htra_ac
    have hsum_H : vecAdd (vec o (H a)) (vec o (H b)) = vec o (H c) := by
      have hvec : vec o (H b) = vec (H a) (H c) :=
        ((vec_eq_vec_iff hAffSp (H a) (H c) o (H b)).mpr htra_H).symm
      rw [hvec, vecAdd_vec hAffSp (isFunVector_of_isThalesian hAffSp hTh o (H a))
        (isFunVector_of_isThalesian hAffSp hTh (H a) (H c))]
    rw [hHc_eq, (thalesianScalarAdd_eq_portion hAffSp hTh (hσ.mul hAffSp hα) (hσ.mul hAffSp hβ)
      hoe hHa hHb hsum_H).1]

/-- **Theorem 16.9.9.** In any division ring (corps) `R`, additive negation and addition are
uniquely determined by multiplication and the `01`-involution `x ↦ 1 - x`. -/
theorem divisionRing_neg_and_add_from_mul_subOne {R : Type*} [DivisionRing R] :
    (∀ y : R, y ≠ 1 → -y = (1 - y) * (1 - (1 - y)⁻¹)) ∧
    ({v : R | v ∉ {w : R | ∃ x : R, x ≠ 0 ∧ w = x * (1 - x⁻¹)}} = {(-1 : R)}) ∧
    (∀ x y : R, x ≠ 0 → x + y = x * (1 - x⁻¹ * (-y))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have h1y : (1 : R) - y ≠ 0 := sub_ne_zero.mpr hy.symm
    rw [mul_sub, mul_one, mul_inv_cancel₀ h1y, sub_sub_cancel_left]
  · ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, not_exists, not_and]
    constructor
    · intro hv
      by_contra hne
      have hv1 : v + 1 ≠ 0 := fun h => hne (eq_neg_of_add_eq_zero_left h)
      refine hv (v + 1) hv1 ?_
      rw [mul_sub, mul_one, mul_inv_cancel₀ hv1, add_sub_cancel_right]
    · rintro rfl x hx h
      rw [mul_sub, mul_one, mul_inv_cancel₀ hx] at h
      have h0 : x = 0 := by
        have h1 : (-1 : R) + 1 = x - 1 + 1 := congr_arg (· + 1) h
        rw [neg_add_cancel, sub_add_cancel] at h1
        exact h1.symm
      exact hx h0
  · intro x y hx
    rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ hx, one_mul, sub_neg_eq_add]

/-- **Theorem 16.9.10.** The corps (`DivisionRing`) structure on `Scalar X` for a Thalesian
affine space `X`. -/
@[instance_reducible]
noncomputable def thalesianScalarDivisionRing (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    DivisionRing (Scalar X) := by
  classical
  let add' : Scalar X → Scalar X → Scalar X :=
    fun a b => ⟨thalesianScalarAdd a.1 b.1, a.2.thalesianAdd hAffSp hTh b.2⟩
  let zero' : Scalar X := ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩
  let one' : Scalar X := ⟨oneScalar X, oneScalar_isScalar hAffSp⟩
  let mul' : Scalar X → Scalar X → Scalar X :=
    fun a b => ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩
  let neg' : Scalar X → Scalar X := fun a =>
    ⟨Classical.choose (exists_thalesianScalarAdd_eq_zero hAffSp hTh a.2),
      (Classical.choose_spec (exists_thalesianScalarAdd_eq_zero hAffSp hTh a.2)).1⟩
  let inv' : Scalar X → Scalar X := fun a =>
    if h : a.1 = zeroScalar X then zero'
    else ⟨portionInv a.1, (a.2.inv hAffSp h).1⟩
  have hadd_assoc : ∀ a b c : Scalar X, add' (add' a b) c = add' a (add' b c) :=
    fun a b c => Subtype.ext (thalesianScalarAdd_assoc hAffSp hTh a.2 b.2 c.2)
  have hadd_comm : ∀ a b : Scalar X, add' a b = add' b a :=
    fun a b => Subtype.ext (thalesianScalarAdd_comm hAffSp hTh a.2 b.2)
  have hadd_zero : ∀ a : Scalar X, add' a zero' = a :=
    fun a => Subtype.ext (thalesianScalarAdd_zero hAffSp hTh a.2)
  have hzero_add : ∀ a : Scalar X, add' zero' a = a :=
    fun a => (hadd_comm zero' a).trans (hadd_zero a)
  have hneg_add : ∀ a : Scalar X, add' (neg' a) a = zero' := fun a =>
    (hadd_comm (neg' a) a).trans
      (Subtype.ext (Classical.choose_spec (exists_thalesianScalarAdd_eq_zero hAffSp hTh a.2)).2)
  have hmul_assoc : ∀ a b c : Scalar X, mul' (mul' a b) c = mul' a (mul' b c) :=
    fun a b c => Subtype.ext (portionMul_assoc_left hAffSp a.2 b.2 c.2.isPortion)
  have hmul_one : ∀ a : Scalar X, mul' a one' = a :=
    fun a => Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).1
  have hone_mul : ∀ a : Scalar X, mul' one' a = a :=
    fun a => Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).2
  have hmul_zero : ∀ a : Scalar X, mul' a zero' = zero' :=
    fun a => Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).1
  have hzero_mul : ∀ a : Scalar X, mul' zero' a = zero' :=
    fun a => Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).2
  have hleft_distrib : ∀ a b c : Scalar X, mul' a (add' b c) = add' (mul' a b) (mul' a c) :=
    fun a b c => Subtype.ext (mul_thalesianScalarAdd hAffSp hTh a.2 b.2 c.2)
  have hright_distrib : ∀ a b c : Scalar X, mul' (add' a b) c = add' (mul' a c) (mul' b c) :=
    fun a b c => Subtype.ext (thalesianScalarAdd_mul hAffSp hTh a.2 b.2 c.2)
  letI : Zero (Scalar X) := ⟨zero'⟩
  letI : Add (Scalar X) := ⟨add'⟩
  letI : Neg (Scalar X) := ⟨neg'⟩
  exact
    { add := add'
      add_assoc := hadd_assoc
      zero := zero'
      zero_add := hzero_add
      add_zero := hadd_zero
      nsmul := nsmulRec
      neg := neg'
      zsmul := zsmulRec
      neg_add_cancel := hneg_add
      add_comm := hadd_comm
      mul := mul'
      left_distrib := hleft_distrib
      right_distrib := hright_distrib
      zero_mul := hzero_mul
      mul_zero := hmul_zero
      mul_assoc := hmul_assoc
      one := one'
      one_mul := hone_mul
      mul_one := hmul_one
      inv := inv'
      exists_pair_ne :=
        ⟨zero', one', fun h => zeroScalar_ne_oneScalar hAffSp (congr_arg Subtype.val h)⟩
      mul_inv_cancel := fun a ha => by
        have ha0 : a.1 ≠ zeroScalar X := fun h => ha (Subtype.ext h)
        apply Subtype.ext
        change portionMul a.1 (inv' a).1 = oneScalar X
        simp only [inv', ha0, ↓reduceDIte]
        exact (portionMul_inv_self hAffSp a.2 ha0).1
      inv_zero := by
        apply Subtype.ext
        change (inv' zero').1 = zeroScalar X
        simp only [inv', zero', ↓reduceDIte]
      nnqsmul := _
      qsmul := _ }

/-- **Theorem 16.9.11.** In a Thalesian affine space, `s + (1 - s) = 1` for every scalar `s`. -/
theorem thalesianScalarAdd_subOne (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {s : Set (X × X × X)} (hs : IsScalar s) :
    thalesianScalarAdd s (portionSubOne s) = oneScalar X := by
  by_cases hs0 : s = zeroScalar X
  · rw [hs0, portionSubOne_zeroScalar, thalesianScalarAdd_comm hAffSp hTh
      (zeroScalar_isScalar hAffSp) (oneScalar_isScalar hAffSp),
      thalesianScalarAdd_zero hAffSp hTh (oneScalar_isScalar hAffSp)]
  · by_cases hs1 : s = oneScalar X
    · rw [hs1, portionSubOne_oneScalar, thalesianScalarAdd_zero hAffSp hTh
        (oneScalar_isScalar hAffSp)]
    · rcases hs with ⟨x, y, z, hDes, rfl⟩
      have hxy : x ≠ y := fun h => hs0 ((portion_eq_zeroScalar_iff hAffSp hDes.1).mpr h.symm)
      have hyz : y ≠ z := fun h => hs1 ((portion_eq_oneScalar_iff hAffSp hDes.1).mpr h)
      obtain ⟨L₀, hL₀, _, o₀, _, ho₀⟩ :=
        exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
      have ⟨o, ho⟩ : ∃ o : X, o ∉ line x z := by
        by_cases hsub : line x z = L₀
        · exact ⟨o₀, hsub ▸ ho₀⟩
        · obtain ⟨p, _, hp⟩ := hL₀.exists_mem_not_mem_of_ne hDes.1.isLine (Ne.symm hsub)
          exact ⟨p, hp⟩
      have hox : o ≠ x := fun h => ho (h ▸ refl_left x z)
      have hoz : o ≠ z := fun h => ho (h ▸ refl_right x z)
      have hconc1 : Concurrent (line z x) (line z o) :=
        Concurrent.of_inter_nonempty_ne ⟨z, x, hDes.1.1.symm, rfl⟩ ⟨z, o, hoz.symm, rfl⟩
          (fun h => ho (line_comm z x ▸ h ▸ refl_right z o)) ⟨z, refl_left z x, refl_left z o⟩
      have hconc2 : Concurrent (line o z) (line o x) :=
        Concurrent.of_inter_nonempty_ne ⟨o, z, hoz, rfl⟩ ⟨o, x, hox, rfl⟩
          (fun h => ho (by
            have hxoz : x ∈ line o z := h ▸ refl_right o x
            rw [line_eq_of_mem hxoz (refl_right o z) hDes.1.1]
            exact refl_left o z))
          ⟨o, refl_left o z, refl_left o x⟩
      have hconc3 : Concurrent (line x o) (line x z) :=
        Concurrent.of_inter_nonempty_ne ⟨x, o, hox.symm, rfl⟩ hDes.1.isLine
          (fun h => ho (h ▸ refl_right x o)) ⟨x, refl_left x o, refl_left x z⟩
      have hx_not_zo : x ∉ line z o := fun hm =>
        hDes.1.1 (hconc1.2.2.unique ⟨refl_right z x, hm⟩ ⟨refl_left z x, refl_left z o⟩)
      have ho_not_zx : o ∉ line z x := fun hm => ho (line_comm x z ▸ hm)
      have hz_not_ox : z ∉ line o x := fun hm =>
        hoz (hconc2.2.2.unique ⟨refl_right o z, hm⟩ ⟨refl_left o z, refl_left o x⟩).symm
      have hx_not_oz : x ∉ line o z := fun hm => hx_not_zo (line_comm o z ▸ hm)
      have ho_not_xz : o ∉ line x z := ho
      have hz_not_xo : z ∉ line x o := fun hm => hz_not_ox (line_comm x o ▸ hm)
      obtain ⟨R, ⟨hR, hRdom, hRrng, hzR, hxoR⟩, _⟩ :=
        existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_left z x, refl_left z o⟩
          (refl_right z x) hx_not_zo (refl_right z o) ho_not_zx
      obtain ⟨R', ⟨hR', hR'dom, hR'rng, hoR', hzxR'⟩, _⟩ :=
        existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_left o z, refl_left o x⟩
          (refl_right o z) hz_not_ox (refl_right o x) hx_not_oz
      obtain ⟨R'', ⟨hR'', hR''dom, hR''rng, hxR'', hozR''⟩, _⟩ :=
        existsUnique_lineShear_of_concurrent hAffSp hconc3 ⟨refl_left x o, refl_left x z⟩
          (refl_right x o) ho_not_xz (refl_right x z) hz_not_xo
      have hy_dom : y ∈ Prod.fst '' R := hRdom ▸ (line_comm x z ▸ hDes.1.2)
      rcases hy_dom with ⟨⟨y₀, u⟩, hyuR, rfl⟩
      have hu_mem : u ∈ line o z := line_comm z o ▸ hRrng ▸ ⟨(y₀, u), hyuR, rfl⟩
      have hu_dom : u ∈ Prod.fst '' R' := hR'dom ▸ hu_mem
      rcases hu_dom with ⟨⟨u₀, v⟩, huvR', rfl⟩
      have hv_mem : v ∈ line x o := line_comm o x ▸ hR'rng ▸ ⟨(u₀, v), huvR', rfl⟩
      have hv_dom : v ∈ Prod.fst '' R'' := hR''dom ▸ hv_mem
      rcases hv_dom with ⟨⟨v₀, w⟩, hvwR'', rfl⟩
      have hw_mem : w ∈ line x z := hR''rng ▸ ⟨(v₀, w), hvwR'', rfl⟩
      have hu_ne_z : u₀ ≠ z := fun h => hyz ((hR.1.isPartialInj hAffSp).2 y₀ z z (h ▸ hyuR) hzR)
      have hu_ne_o : u₀ ≠ o :=
        fun h => hxy.symm ((hR.1.isPartialInj hAffSp).2 y₀ x o (h ▸ hyuR) hxoR)
      have hv_ne_o : v₀ ≠ o :=
        fun h => hu_ne_o ((hR'.1.isPartialInj hAffSp).2 u₀ o o (h ▸ huvR') hoR')
      have hv_ne_x : v₀ ≠ x :=
        fun h => hu_ne_z ((hR'.1.isPartialInj hAffSp).2 u₀ z x (h ▸ huvR') hzxR')
      have hpar_yu_xo : IsParallel (line y₀ u₀) (line x o) := by
        have hyu_ne : y₀ ≠ u₀ := fun h =>
          hyz (hconc1.2.2.unique
            ⟨line_comm x z ▸ hDes.1.2, by rw [h, line_comm z o]; exact hu_mem⟩
            ⟨refl_left z x, refl_left z o⟩)
        exact lineShear_isParallel hR hyuR hxoR hyu_ne hox.symm
      have hpar_uv_zx : IsParallel (line u₀ v₀) (line z x) := by
        have huv_ne : u₀ ≠ v₀ := fun h =>
          hu_ne_o (hconc2.2.2.unique ⟨hu_mem, h ▸ line_comm x o ▸ hv_mem⟩
            ⟨refl_left o z, refl_left o x⟩)
        exact lineShear_isParallel hR' huvR' hzxR' huv_ne hDes.1.1.symm
      have hpar_vw_oz : IsParallel (line v₀ w) (line o z) := by
        have hvw_ne : v₀ ≠ w := fun h =>
          hv_ne_x (hconc3.2.2.unique ⟨hv_mem, h ▸ hw_mem⟩ ⟨refl_left x o, refl_left x z⟩)
        exact lineShear_isParallel hR'' hvwR'' hozR'' hvw_ne hoz
      have hdisj_xy_vu : line x y₀ ∩ line v₀ u₀ = ∅ := by
        have hline_xy : line x y₀ = line z x := by
          rw [line_comm z x]; exact line_eq_of_mem (refl_left x z) hDes.1.2 hxy
        have hpar : IsParallel (line v₀ u₀) (line x y₀) := by
          rw [hline_xy, line_comm v₀ u₀]; exact hpar_uv_zx
        have hv_not : v₀ ∉ line x y₀ := fun hm =>
          hv_ne_x (hconc3.2.2.unique
            ⟨hv_mem, by rw [← line_comm z x, ← hline_xy]; exact hm⟩
            ⟨refl_left x o, refl_left x z⟩)
        have hne_l : line v₀ u₀ ≠ line x y₀ := fun h => hv_not (h ▸ refl_left v₀ u₀)
        rcases ((isParallel_lines_iff hAffSp.isKRanked_three
          ⟨v₀, u₀, fun h => hu_ne_o (hconc2.2.2.unique ⟨hu_mem, h ▸ line_comm x o ▸ hv_mem⟩
            ⟨refl_left o z, refl_left o x⟩), rfl⟩
          ⟨x, y₀, hxy, rfl⟩).mp hpar).2 with heq | hdisj
        · exact absurd heq hne_l
        · rwa [Set.inter_comm]
      have hvec1 : vec x y₀ = vec v₀ u₀ := by
        apply vec_eq_of_isParallel_of_disjoint hAffSp _ hdisj_xy_vu
        have hline_xv : line x v₀ = line x o := line_eq_of_mem (refl_left x o) hv_mem hv_ne_x.symm
        rw [hline_xv, line_comm y₀ u₀]
        exact isParallel_symm (by rw [line_comm u₀ y₀]; exact hpar_yu_xo)
      have hdisj_vu_wz : line v₀ u₀ ∩ line w z = ∅ := by
        have hline_wz : line w z = line z x := by
          rw [line_comm w z]
          have hwz : w ≠ z := fun h =>
            hv_ne_o ((hR''.1.isPartialInj hAffSp).2 v₀ o z (h ▸ hvwR'') hozR'')
          exact line_eq_of_mem (refl_left z x) (line_comm x z ▸ hw_mem) hwz.symm
        rw [hline_wz]
        have hv_not : v₀ ∉ line z x := fun hm =>
          hv_ne_x (hconc3.2.2.unique ⟨hv_mem, line_comm z x ▸ hm⟩ ⟨refl_left x o, refl_left x z⟩)
        rcases ((isParallel_lines_iff hAffSp.isKRanked_three
          ⟨v₀, u₀, fun h => hu_ne_o (hconc2.2.2.unique ⟨hu_mem, h ▸ line_comm x o ▸ hv_mem⟩
            ⟨refl_left o z, refl_left o x⟩), rfl⟩
          ⟨z, x, hDes.1.1.symm, rfl⟩).mp (by rw [line_comm v₀ u₀]; exact hpar_uv_zx)).2 with
          heq | hdisj
        · exact absurd (heq ▸ refl_left v₀ u₀) hv_not
        · exact hdisj
      have hvec2 : vec v₀ u₀ = vec w z := by
        apply vec_eq_of_isParallel_of_disjoint hAffSp _ hdisj_vu_wz
        have hline_uz : line u₀ z = line o z := line_eq_of_mem hu_mem (refl_right o z) hu_ne_z
        rw [hline_uz]
        exact hpar_vw_oz
      have hsum : vecAdd (vec x y₀) (vec x w) = vec x z := by
        rw [vecAdd_comm_of_isThalesian hAffSp hTh ⟨x, y₀, rfl⟩ ⟨x, w, rfl⟩,
          hvec1, hvec2, vecAdd_vec hAffSp (isFunVector_of_isThalesian hAffSp hTh x w)
            (isFunVector_of_isThalesian hAffSp hTh w z)]
      have haff1 : AffEquiv z y₀ x z u₀ o :=
        ⟨R, ⟨hR.1.isPartialInj hAffSp, hR.1.2.1, hR.1.2.2, InLineAffMonoid.of_lineProj hR.1⟩,
          hzR, hyuR, hxoR⟩
      have haff2 : AffEquiv z u₀ o x v₀ o :=
        ⟨R', ⟨hR'.1.isPartialInj hAffSp, hR'.1.2.1, hR'.1.2.2, InLineAffMonoid.of_lineProj hR'.1⟩,
          hzxR', huvR', hoR'⟩
      have haff3 : AffEquiv x v₀ o x w z :=
        ⟨R'', ⟨hR''.1.isPartialInj hAffSp, hR''.1.2.1, hR''.1.2.2,
        InLineAffMonoid.of_lineProj hR''.1⟩,
          hxR'', hvwR'', hozR''⟩
      have haff_all : AffEquiv z y₀ x x w z :=
        (haff1.trans hoz.symm haff2).trans hox.symm haff3
      have hw_in : (x, w, z) ∈ portionSubOne (portion x y₀ z) := by
        rw [portionSubOne_portion]
        exact ⟨⟨hDes.1.1, hw_mem⟩, haff_all.symm hAffSp⟩
      have hs_sc : IsScalar (portion x y₀ z) := ⟨x, y₀, z, hDes, rfl⟩
      rw [(thalesianScalarAdd_eq_portion hAffSp hTh hs_sc (hs_sc.subOne hAffSp)
        hDes.1.1 (mem_portion_self hAffSp hDes.1) hw_in hsum).1]
      exact (oneScalar_eq_portion hAffSp hDes.1.1).symm

/-! ## §16.10. The scalar corps of an affine space -/

/-- **Lemma 16.10.1.** For every affine space `X`, the set
`{v : Scalar X | ∀ y : Scalar X, y.1 ≠ zeroScalar X → v.1 ≠ portionMul y.1`
`(portionSubOne (portionInv y.1))}` is a singleton. -/
theorem existsUnique_negOneScalar (hAffSp : IsAffineSpace X) :
    ∃! v : Scalar X, ∀ y : Scalar X, (hy : y.1 ≠ zeroScalar X) →
      v.1 ≠ portionMul y.1 (portionSubOne (portionInv y.1)) := by
  by_cases h2 : ∀ s : Scalar X, s.1 = zeroScalar X ∨ s.1 = oneScalar X
  · refine ⟨⟨oneScalar X, oneScalar_isScalar hAffSp⟩, ?_, ?_⟩
    · intro y hy
      rcases h2 y with h0 | h1
      · exact absurd h0 hy
      · have hinv1 : portionInv y.1 = oneScalar X := by
          rw [h1]
          have hmul := (portionMul_inv_self hAffSp (oneScalar_isScalar hAffSp)
            (zeroScalar_ne_oneScalar hAffSp).symm).1
          rwa [(portionMul_one_and_one_mul hAffSp
            ((oneScalar_isScalar hAffSp).inv hAffSp
            (zeroScalar_ne_oneScalar hAffSp).symm).1.isPortion).2]
            at hmul
        rw [hinv1, portionSubOne_oneScalar, portionMul_zeroScalar]
        exact (zeroScalar_ne_oneScalar hAffSp).symm
    · intro v hv
      rcases h2 v with h0 | h1
      · exfalso
        have h1ne := (zeroScalar_ne_oneScalar hAffSp).symm
        have hinv1 : portionInv (oneScalar X) = oneScalar X := by
          have hmul := (portionMul_inv_self hAffSp (oneScalar_isScalar hAffSp) h1ne).1
          rwa [(portionMul_one_and_one_mul hAffSp
            ((oneScalar_isScalar hAffSp).inv hAffSp h1ne).1.isPortion).2] at hmul
        apply hv ⟨oneScalar X, oneScalar_isScalar hAffSp⟩ h1ne
        rw [h0, hinv1, portionSubOne_oneScalar, portionMul_zeroScalar]
      · exact Subtype.ext h1
  · push Not at h2
    rcases h2 with ⟨s, hs0, hs1⟩
    have hTh : IsThalesian X :=
      isThalesian_of_exists_scalar_ne_zero_ne_one hAffSp ⟨s.1, s.2, hs0, hs1⟩
    let : DivisionRing (Scalar X) := thalesianScalarDivisionRing hAffSp hTh
    have hsubOne_eq : ∀ a : Scalar X, portionSubOne a.1 = (1 - a : Scalar X).1 := fun a => by
      have h := thalesianScalarAdd_subOne hAffSp hTh a.2
      have h' : a + ⟨portionSubOne a.1, a.2.subOne hAffSp⟩ = (1 : Scalar X) := Subtype.ext h
      have h'' : ⟨portionSubOne a.1, a.2.subOne hAffSp⟩ = (1 : Scalar X) - a :=
        eq_sub_of_add_eq' h'
      exact congr_arg Subtype.val h''
    refine ⟨-1, ?_, ?_⟩
    · intro y hy hEq
      have hy' : y ≠ 0 := fun h => hy (congr_arg Subtype.val h)
      have hval : (-1 : Scalar X) = y * (1 - y⁻¹) := by
        apply Subtype.ext
        rw [hEq]
        change portionMul y.1 (portionSubOne (portionInv y.1)) =
          portionMul y.1 (1 - y⁻¹ : Scalar X).1
        congr 1
        have hinv_eq : (y⁻¹ : Scalar X).1 = portionInv y.1 := by
          have h1 : y * ⟨portionInv y.1, (y.2.inv hAffSp hy).1⟩ = 1 :=
            Subtype.ext (portionMul_inv_self hAffSp y.2 hy).1
          have h2 : y⁻¹ = ⟨portionInv y.1, (y.2.inv hAffSp hy).1⟩ := by
            rw [← mul_one y⁻¹, ← h1, ← mul_assoc, inv_mul_cancel₀ hy', one_mul]
          exact congr_arg Subtype.val h2
        rw [← hinv_eq, hsubOne_eq y⁻¹]
      have h2' := (divisionRing_neg_and_add_from_mul_subOne (R := Scalar X)).2.1
      have hm : (-1 : Scalar X) ∈ {v : Scalar X | v ∉ {w : Scalar X |
        ∃ x : Scalar X, x ≠ 0 ∧ w = x * (1 - x⁻¹)}} := by
        rw [h2']; rfl
      exact hm ⟨y, hy', hval⟩
    · intro v hv
      have h2' := (divisionRing_neg_and_add_from_mul_subOne (R := Scalar X)).2.1
      have hm : v ∈ {v : Scalar X | v ∉ {w : Scalar X |
        ∃ x : Scalar X, x ≠ 0 ∧ w = x * (1 - x⁻¹)}} := by
        rintro ⟨y, hy', rfl⟩
        have hy : y.1 ≠ zeroScalar X := fun h => hy' (Subtype.ext h)
        apply hv y hy
        change portionMul y.1 (1 - y⁻¹ : Scalar X).1 =
          portionMul y.1 (portionSubOne (portionInv y.1))
        congr 1
        have hinv_eq : (y⁻¹ : Scalar X).1 = portionInv y.1 := by
          have h1 : y * ⟨portionInv y.1, (y.2.inv hAffSp hy).1⟩ = 1 :=
            Subtype.ext (portionMul_inv_self hAffSp y.2 hy).1
          have h2 : y⁻¹ = ⟨portionInv y.1, (y.2.inv hAffSp hy).1⟩ := by
            rw [← mul_one y⁻¹, ← h1, ← mul_assoc, inv_mul_cancel₀ hy', one_mul]
          exact congr_arg Subtype.val h2
        rw [← hinv_eq, hsubOne_eq y⁻¹]
      rw [h2'] at hm
      exact hm

/-- **Theorem 16.10.2 / Definition 16.10.3.** Canonical corps (`DivisionRing`) structure on
`Scalar X` for any affine space `X` (not necessarily Thalesian). -/
@[instance_reducible]
noncomputable def scalarDivisionRing (hAffSp : IsAffineSpace X) : DivisionRing (Scalar X) := by
  classical
  by_cases hTh : IsThalesian X
  · exact thalesianScalarDivisionRing hAffSp hTh
  · have h2 : ∀ s : Scalar X, s.1 = zeroScalar X ∨ s.1 = oneScalar X := by
      intro s
      by_contra h
      push Not at h
      exact hTh (isThalesian_of_exists_scalar_ne_zero_ne_one hAffSp ⟨s.1, s.2, h.1, h.2⟩)
    let zero' : Scalar X := ⟨zeroScalar X, zeroScalar_isScalar hAffSp⟩
    let one' : Scalar X := ⟨oneScalar X, oneScalar_isScalar hAffSp⟩
    let add' : Scalar X → Scalar X → Scalar X :=
      fun a b => if a = b then zero' else one'
    let mul' : Scalar X → Scalar X → Scalar X :=
      fun a b => ⟨portionMul a.1 b.1, a.2.mul hAffSp b.2⟩
    have hcases : ∀ a : Scalar X, a = zero' ∨ a = one' := fun a =>
      (h2 a).imp Subtype.ext Subtype.ext
    have h01 : zero' ≠ one' := fun h => zeroScalar_ne_oneScalar hAffSp (congr_arg Subtype.val h)
    have hmul0_l : ∀ a : Scalar X, mul' zero' a = zero' :=
      fun a => Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).2
    have hmul0_r : ∀ a : Scalar X, mul' a zero' = zero' :=
      fun a => Subtype.ext (portionMul_zero_and_zero_mul hAffSp a.2.isPortion).1
    have hmul1_l : ∀ a : Scalar X, mul' one' a = a :=
      fun a => Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).2
    have hmul1_r : ∀ a : Scalar X, mul' a one' = a :=
      fun a => Subtype.ext (portionMul_one_and_one_mul hAffSp a.2.isPortion).1
    letI : Zero (Scalar X) := ⟨zero'⟩
    letI : Add (Scalar X) := ⟨add'⟩
    letI : Neg (Scalar X) := ⟨id⟩
    have hadd_assoc : ∀ a b c : Scalar X, add' (add' a b) c = add' a (add' b c) := by
      intro a b c
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
        rcases hcases c with rfl | rfl <;> simp [add', h01, h01.symm]
    have hzero_add : ∀ a : Scalar X, add' zero' a = a := by
      intro a; rcases hcases a with rfl | rfl <;> simp [add', h01]
    have hadd_zero : ∀ a : Scalar X, add' a zero' = a := by
      intro a; rcases hcases a with rfl | rfl <;> simp [add', h01.symm]
    have hneg_add : ∀ a : Scalar X, add' (id a) a = zero' := by
      intro a; simp [add']
    have hadd_comm : ∀ a b : Scalar X, add' a b = add' b a := by
      intro a b
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
        simp [add', h01, h01.symm]
    have hleft_distrib : ∀ a b c : Scalar X, mul' a (add' b c) = add' (mul' a b) (mul' a c) := by
      intro a b c
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
        rcases hcases c with rfl | rfl <;> simp [add', hmul0_l, hmul1_l, h01, h01.symm]
    have hright_distrib : ∀ a b c : Scalar X, mul' (add' a b) c = add' (mul' a c) (mul' b c) := by
      intro a b c
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;>
        rcases hcases c with rfl | rfl <;> simp [add', hmul0_r, hmul1_r, h01, h01.symm]
    exact
      { add := add'
        nsmul := nsmulRec
        nsmul_zero := fun _ => rfl
        nsmul_succ := fun _ _ => rfl
        neg := id
        zsmul := zsmulRec
        zsmul_zero' := fun _ => rfl
        zsmul_succ' := fun _ _ => rfl
        zsmul_neg' := fun _ _ => rfl
        add_assoc := hadd_assoc
        zero := zero'
        zero_add := hzero_add
        add_zero := hadd_zero
        neg_add_cancel := hneg_add
        add_comm := hadd_comm
        mul := mul'
        left_distrib := hleft_distrib
        right_distrib := hright_distrib
        zero_mul := hmul0_l
        mul_zero := hmul0_r
        mul_assoc := fun a b c => Subtype.ext (portionMul_assoc_left hAffSp a.2 b.2 c.2.isPortion)
        one := one'
        one_mul := hmul1_l
        mul_one := hmul1_r
        inv := id
        exists_pair_ne := ⟨zero', one', h01⟩
        mul_inv_cancel := fun a ha => by
          rcases hcases a with rfl | rfl
          · exact absurd rfl ha
          · exact hmul1_r one'
        inv_zero := rfl
        nnqsmul := _
        qsmul := _ }

/-! ## §16.11. The scalar corps of an affine liner -/

/-- Bijective affine equivalence of line triples `abc` and `xyz`: there exists a bijection
`B : line x z ≃ line a c` mapping `x ↦ a`, `y ↦ b`, `z ↦ c`. -/
def BijAffEquiv (a b c x y z : X) : Prop :=
  ∃ (hxyz : IsLineTriple x y z) (B : line x z ≃ line a c),
    (B ⟨x, refl_left x z⟩ : X) = a ∧
    (B ⟨y, hxyz.2⟩ : X) = b ∧
    (B ⟨z, refl_right x z⟩ : X) = c

private lemma BijAffEquiv.left_triple {a b c x y z : X} (h : BijAffEquiv a b c x y z) :
    IsLineTriple a b c := by
  rcases h with ⟨hxyz, B, hBx, hBy, hBz⟩
  refine ⟨fun hac => hxyz.1 ?_, hBy ▸ (B ⟨y, hxyz.2⟩).2⟩
  exact congr_arg Subtype.val (B.injective (Subtype.ext (hBx.trans (hac.trans hBz.symm))))

/-- A line triple `zvu` is bijectively Desarguesian if every bijection `B : line z u ≃ line z u`
fixing `z` and `u` also fixes `v`. -/
def IsBijDesarguesianTriple (z v u : X) : Prop :=
  ∃ h : IsLineTriple z v u,
    ∀ B : line z u ≃ line z u,
      (B ⟨z, refl_left z u⟩ : X) = z →
      (B ⟨u, refl_right z u⟩ : X) = u →
      (B ⟨v, h.2⟩ : X) = v

/-- The bijective portion determined by a line triple `zvu`. -/
def bijPortion (z v u : X) : Set (X × X × X) :=
  {t | BijAffEquiv t.1 t.2.1 t.2.2 z v u}

/-- The third scalar `2 = {xyz ∈ Ẋ : x ≠ y ≠ z}` in a non-affine-space affine liner with
line cardinality `> 2`. -/
def twoScalar (X : Type u) [Liner X] : Set (X × X × X) :=
  {t | IsLineTriple t.1 t.2.1 t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2}

private lemma eq_of_mem_line_of_mk_eq_three {a c p q : X} (hac : a ≠ c)
    (hcard : Cardinal.mk (line a c) = 3)
    (hp : p ∈ line a c) (hq : q ∈ line a c)
    (hpa : p ≠ a) (hpc : p ≠ c) (hqa : q ≠ a) (hqc : q ≠ c) : p = q := by
  classical
  by_contra hpq
  have hsub : ({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, ⟨p, hp⟩, ⟨q, hq⟩} :
    Finset (line a c)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Subtype.ext_iff, hpq]
    · simp [Subtype.ext_iff, hpc.symm, hqc.symm]
    · simp [Subtype.ext_iff, hac, hpa.symm, hqa.symm]
  have hle : (4 : Cardinal) ≤ Cardinal.mk (line a c) := by
    calc (4 : Cardinal)
        = (({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, ⟨p, hp⟩, ⟨q, hq⟩} :
              Finset (line a c)).card : Cardinal) := by rw [hsub]; norm_cast
      _ = Cardinal.mk (({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, ⟨p, hp⟩, ⟨q, hq⟩} :
              Finset (line a c)) : Set (line a c)) := Cardinal.mk_coe_finset.symm
      _ ≤ Cardinal.mk (line a c) := Cardinal.mk_set_le _
  rw [hcard] at hle
  norm_num at hle

/-- **Proposition 16.11.1.** Two line triples `abc`, `xyz` in a Steiner affine space `X`
(every line has cardinality `3`) are affinely equivalent if and only if there exists a bijection
`F : line x z ≃ line a c` with `F x = a`, `F y = b`, `F z = c`. -/
theorem affEquiv_iff_bijAffEquiv_of_steiner (hAffSp : IsAffineSpace X)
    (hSt : ∀ a c : X, a ≠ c → Cardinal.mk (line a c) = 3)
    {a b c x y z : X} (habc : IsLineTriple a b c) (hxyz : IsLineTriple x y z) :
    AffEquiv a b c x y z ↔ BijAffEquiv a b c x y z := by
  constructor
  · intro hAff
    rcases hAff.symm hAffSp with ⟨A, hA, hxa, hyb, hzc⟩
    have hdom : Prod.fst '' A = line x z := hA.dom_eq_line hxyz.1 hxa hzc
    have hrng : Prod.snd '' A = line a c := hA.rng_eq_line hxyz.1 hxa hzc
    have hfun : ∀ p : line x z, ∃! q : line a c, (p.1, q.1) ∈ A := by
      intro ⟨p, hp⟩
      have hp' : p ∈ Prod.fst '' A := hdom ▸ hp
      rcases hp' with ⟨⟨p₀, q⟩, hpq, rfl⟩
      refine ⟨⟨q, hrng ▸ ⟨(p₀, q), hpq, rfl⟩⟩, hpq, ?_⟩
      rintro ⟨q', _⟩ hpq'
      exact Subtype.ext (hA.1.1 p₀ q' q hpq' hpq)
    let toFun : line x z → line a c := fun p => Classical.choose (hfun p)
    have htoFun : ∀ p : line x z, (p.1, (toFun p).1) ∈ A :=
      fun p => (Classical.choose_spec (hfun p)).1
    have hbij : Function.Bijective toFun := by
      constructor
      · intro p₁ p₂ heq
        have h1 := htoFun p₁
        have h2 := heq ▸ htoFun p₂
        exact Subtype.ext (hA.1.2 p₁.1 p₂.1 (toFun p₁).1 h1 h2)
      · intro ⟨q, hq⟩
        have hq' : q ∈ Prod.snd '' A := hrng ▸ hq
        rcases hq' with ⟨⟨p, q₀⟩, hpq, rfl⟩
        refine ⟨⟨p, hdom ▸ ⟨(p, q₀), hpq, rfl⟩⟩, ?_⟩
        exact ((Classical.choose_spec (hfun ⟨p, hdom ▸ ⟨(p, q₀), hpq, rfl⟩⟩)).2
          ⟨q₀, hq⟩ hpq).symm
    refine ⟨hxyz, Equiv.ofBijective toFun hbij, ?_, ?_, ?_⟩
    · exact hA.1.1 x _ a (htoFun ⟨x, refl_left x z⟩) hxa
    · exact hA.1.1 y _ b (htoFun ⟨y, hxyz.2⟩) hyb
    · exact hA.1.1 z _ c (htoFun ⟨z, refl_right x z⟩) hzc
  · rintro ⟨_, B, hBx, hBy, hBz⟩
    obtain ⟨P₁, P₂, _, hA, hdom, hrng, hxa, hzc⟩ :=
      exists_lineAffinity_two_points hAffSp hxyz.1 habc.1
    set A := relComp P₂ P₁
    have hy_dom : y ∈ Prod.fst '' A := hdom ▸ hxyz.2
    rcases hy_dom with ⟨⟨y₀, b'⟩, hyb', rfl⟩
    have hb'_mem : b' ∈ line a c := hrng ▸ ⟨(y₀, b'), hyb', rfl⟩
    have hb'_eq : b' = b := by
      by_cases hyx : y₀ = x
      · subst hyx
        exact (hA.1.1 y₀ b' a hyb' hxa).trans hBx.symm |>.trans (by rw [hBy])
      · by_cases hyz : y₀ = z
        · subst hyz
          exact (hA.1.1 y₀ b' c hyb' hzc).trans hBz.symm |>.trans (by rw [hBy])
        · have hb'a : b' ≠ a := fun h => hyx (hA.1.2 y₀ x a (h ▸ hyb') hxa)
          have hb'c : b' ≠ c := fun h => hyz (hA.1.2 y₀ z c (h ▸ hyb') hzc)
          have hba : b ≠ a := fun h => hyx (by
            have : B ⟨y₀, hxyz.2⟩ = B ⟨x, refl_left x z⟩ :=
              Subtype.ext (hBy.trans (h.trans hBx.symm))
            exact congr_arg Subtype.val (B.injective this))
          have hbc : b ≠ c := fun h => hyz (by
            have : B ⟨y₀, hxyz.2⟩ = B ⟨z, refl_right x z⟩ :=
              Subtype.ext (hBy.trans (h.trans hBz.symm))
            exact congr_arg Subtype.val (B.injective this))
          exact eq_of_mem_line_of_mk_eq_three habc.1
            (hSt a c habc.1) hb'_mem habc.2 hb'a hb'c hba hbc
    exact AffEquiv.symm hAffSp ⟨A, hA, hxa, hb'_eq ▸ hyb', hzc⟩

/-- **Proposition 16.11.2 / Exercise 16.11.3.** A line triple `zvu` is bijectively Desarguesian
if and only if `v ∈ {z, u}` or `Cardinal.mk (line z u) = 3`. -/
theorem isBijDesarguesianTriple_iff {z v u : X} (h : IsLineTriple z v u) :
    IsBijDesarguesianTriple z v u ↔ v = z ∨ v = u ∨ Cardinal.mk (line z u) = 3 := by
  classical
  constructor
  · rintro ⟨_, hfix⟩
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hvz, hvu, hcard⟩
    have hge3 : (3 : Cardinal) ≤ Cardinal.mk (line z u) := by
      have hfin : ({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} :
        Finset (line z u)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, hvu.symm]
        · simp [Subtype.ext_iff, h.1, hvz.symm]
      calc (3 : Cardinal)
          = (({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} :
                Finset (line z u)).card : Cardinal) := by rw [hfin]; norm_cast
        _ = Cardinal.mk (({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} :
                Finset (line z u)) : Set (line z u)) := Cardinal.mk_coe_finset.symm
        _ ≤ Cardinal.mk (line z u) := Cardinal.mk_set_le _
    have hgt3 : (3 : Cardinal) < Cardinal.mk (line z u) := lt_of_le_of_ne hge3 hcard.symm
    have hex : ∃ w : line z u, w.1 ≠ z ∧ w.1 ≠ u ∧ w.1 ≠ v := by
      by_contra hnone
      push Not at hnone
      have hsub : (Set.univ : Set (line z u)) ⊆
          ({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} : Finset (line z u)) := by
        intro ⟨w, hw⟩ _
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Subtype.ext_iff]
        by_cases hwz : w = z
        · exact Or.inl hwz
        · by_cases hwu : w = u
          · exact Or.inr (Or.inl hwu)
          · exact Or.inr (Or.inr (hnone ⟨w, hw⟩ hwz hwu))
      let s : Finset (line z u) := {⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩}
      have hle : Cardinal.mk (line z u) ≤ 3 := by
        calc Cardinal.mk (line z u)
            = Cardinal.mk (Set.univ : Set (line z u)) := (Cardinal.mk_univ).symm
          _ ≤ Cardinal.mk (s : Set (line z u)) := Cardinal.mk_le_mk_of_subset hsub
          _ = (s.card : Cardinal) := Cardinal.mk_coe_finset
          _ = 3 := by
              have hs3 : s.card = 3 := by
                rw [Finset.card_insert_of_notMem,
                  Finset.card_insert_of_notMem, Finset.card_singleton]
                · simp [Subtype.ext_iff, hvu.symm]
                · simp [Subtype.ext_iff, h.1, hvz.symm]
              rw [hs3]; norm_cast
      exact not_lt_of_ge hle hgt3
    rcases hex with ⟨w, hwz, hwu, hwv⟩
    let B : line z u ≃ line z u := Equiv.swap ⟨v, h.2⟩ w
    have hBz : (B ⟨z, refl_left z u⟩ : X) = z := by
      dsimp [B]
      rw [Equiv.swap_apply_of_ne_of_ne
        (fun he => hvz (congr_arg Subtype.val he).symm)
        (fun he => hwz (congr_arg Subtype.val he).symm)]
    have hBu : (B ⟨u, refl_right z u⟩ : X) = u := by
      dsimp [B]
      rw [Equiv.swap_apply_of_ne_of_ne
        (fun he => hvu (congr_arg Subtype.val he).symm)
        (fun he => hwu (congr_arg Subtype.val he).symm)]
    have hBv : (B ⟨v, h.2⟩ : X) = w.1 := by
      dsimp [B]
      rw [Equiv.swap_apply_left]
    exact hwv (hBv.symm.trans (hfix B hBz hBu))
  · rintro (rfl | rfl | hcard)
    · exact ⟨h, fun B hBz _ => hBz⟩
    · exact ⟨h, fun B _ hBu => hBu⟩
    · refine ⟨h, fun B hBz hBu => ?_⟩
      by_cases hvz : v = z
      · subst hvz; exact hBz
      · by_cases hvu : v = u
        · subst hvu; exact hBu
        · have hBvz : (B ⟨v, h.2⟩ : X) ≠ z := fun he => hvz (by
            have : B ⟨v, h.2⟩ = B ⟨z, refl_left z u⟩ := Subtype.ext (he.trans hBz.symm)
            exact congr_arg Subtype.val (B.injective this))
          have hBvu : (B ⟨v, h.2⟩ : X) ≠ u := fun he => hvu (by
            have : B ⟨v, h.2⟩ = B ⟨u, refl_right z u⟩ := Subtype.ext (he.trans hBu.symm)
            exact congr_arg Subtype.val (B.injective this))
          exact eq_of_mem_line_of_mk_eq_three h.1 hcard (B ⟨v, h.2⟩).2 h.2 hBvz hBvu hvz hvu

/-- **Proposition 16.11.4 (1).** If every line in `X` has cardinality `2`, then the set of
bijective portions (and bijective scalars) is `{0, 1}`. -/
theorem bijPortion_eq_zero_or_one_of_mk_eq_two
    (h2 : ∀ a c : X, a ≠ c → Cardinal.mk (line a c) = 2)
    {z v u : X} (h : IsLineTriple z v u) :
    bijPortion z v u = zeroScalar X ∨ bijPortion z v u = oneScalar X := by
  classical
  have hv : v = z ∨ v = u := by
    by_contra hnot
    push Not at hnot
    have hfin : ({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} :
      Finset (line z u)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Subtype.ext_iff, Ne.symm hnot.2]
      · simp [Subtype.ext_iff, h.1, Ne.symm hnot.1]
    have hle : (3 : Cardinal) ≤ Cardinal.mk (line z u) := by
      calc (3 : Cardinal)
          = (({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} :
                Finset (line z u)).card : Cardinal) := by rw [hfin]; norm_cast
        _ = Cardinal.mk (({⟨z, refl_left z u⟩, ⟨u, refl_right z u⟩, ⟨v, h.2⟩} :
                Finset (line z u)) : Set (line z u)) := Cardinal.mk_coe_finset.symm
        _ ≤ Cardinal.mk (line z u) := Cardinal.mk_set_le _
    rw [h2 z u h.1] at hle
    norm_num at hle
  rcases hv with hvz | hvu
  · subst v; left
    ext ⟨a, b, c⟩
    constructor
    · intro hbij
      have habc := hbij.left_triple
      rcases hbij with ⟨_, B, hBz, hBv, _⟩
      exact ⟨hBz.symm.trans hBv, habc.1⟩
    · rintro ⟨hab, hac⟩
      dsimp at hab hac
      subst hab
      have hcard : Cardinal.mk (line z u) = Cardinal.mk (line a c) :=
        (h2 z u h.1).trans (h2 a c hac).symm
      obtain ⟨B₀⟩ := Cardinal.eq.mp hcard
      have hB : ∃ B : line z u ≃ line a c,
          (B ⟨z, refl_left z u⟩ : X) = a ∧ (B ⟨u, refl_right z u⟩ : X) = c := by
        let B₁ := Equiv.swap (B₀ ⟨z, refl_left z u⟩) ⟨a, refl_left a c⟩ |>.trans B₀.symm |>.symm
        have hB₁z : (B₁ ⟨z, refl_left z u⟩ : X) = a := by simp [B₁]
        have hB₁u : (B₁ ⟨u, refl_right z u⟩ : X) = c := by
          have hne : (B₁ ⟨u, refl_right z u⟩ : X) ≠ a := fun he =>
            h.1 (congr_arg Subtype.val (B₁.injective (Subtype.ext (he.trans hB₁z.symm)))).symm
          by_contra hnc
          have hfin : ({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, B₁ ⟨u, refl_right z u⟩} :
              Finset (line a c)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [Subtype.ext_iff, Ne.symm hnc]
            · simp [Subtype.ext_iff, hac, Ne.symm hne]
          have hle : (3 : Cardinal) ≤ Cardinal.mk (line a c) := by
            calc (3 : Cardinal)
                = (({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, B₁ ⟨u, refl_right z u⟩} :
                      Finset (line a c)).card : Cardinal) := by rw [hfin]; norm_cast
              _ = Cardinal.mk (({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, B₁ ⟨u, refl_right z u⟩} :
                      Finset (line a c)) : Set (line a c)) := Cardinal.mk_coe_finset.symm
              _ ≤ Cardinal.mk (line a c) := Cardinal.mk_set_le _
          rw [h2 a c hac] at hle
          norm_num at hle
        exact ⟨B₁, hB₁z, hB₁u⟩
      rcases hB with ⟨B, hBz, hBu⟩
      exact ⟨h, B, hBz, hBz, hBu⟩
  · subst v; right
    ext ⟨a, b, c⟩
    constructor
    · intro hbij
      have habc := BijAffEquiv.left_triple hbij
      rcases hbij with ⟨_, B, _, hBv, hBu⟩
      have hbc : b = c := hBv.symm.trans hBu
      exact ⟨by rw [hbc]; exact habc.1, hbc⟩
    · rintro ⟨hac, hbc⟩
      dsimp at hac hbc
      subst b
      have hcard : Cardinal.mk (line z u) = Cardinal.mk (line a c) :=
        (h2 z u h.1).trans (h2 a c hac).symm
      obtain ⟨B₀⟩ := Cardinal.eq.mp hcard
      let B₁ := (Equiv.swap (B₀ ⟨z, refl_left z u⟩) ⟨a, refl_left a c⟩).trans B₀.symm |>.symm
      have hB₁z : (B₁ ⟨z, refl_left z u⟩ : X) = a := by simp [B₁]
      have hB₁u : (B₁ ⟨u, refl_right z u⟩ : X) = c := by
        have hne : (B₁ ⟨u, refl_right z u⟩ : X) ≠ a := fun he =>
          h.1 (congr_arg Subtype.val (B₁.injective (Subtype.ext (he.trans hB₁z.symm)))).symm
        by_contra hnc
        have hfin : ({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, B₁ ⟨u, refl_right z u⟩} :
            Finset (line a c)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [Subtype.ext_iff, Ne.symm hnc]
          · simp [Subtype.ext_iff, hac, Ne.symm hne]
        have hle : (3 : Cardinal) ≤ Cardinal.mk (line a c) := by
          calc (3 : Cardinal)
              = (({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, B₁ ⟨u, refl_right z u⟩} :
                    Finset (line a c)).card : Cardinal) := by rw [hfin]; norm_cast
            _ = Cardinal.mk (({⟨a, refl_left a c⟩, ⟨c, refl_right a c⟩, B₁ ⟨u, refl_right z u⟩} :
                    Finset (line a c)) : Set (line a c)) := Cardinal.mk_coe_finset.symm
            _ ≤ Cardinal.mk (line a c) := Cardinal.mk_set_le _
        rw [h2 a c hac] at hle
        norm_num at hle
      exact ⟨h, B₁, hB₁z, hB₁u, hB₁u⟩

/-- **Proposition 16.11.4 (2).** If every line in `X` has cardinality `3` (i.e., `X` is Steiner),
then every bijective portion is `0`, `1`, or `2`, and every line triple is bijectively
Desarguesian. -/
theorem bijPortion_eq_zero_one_or_two_of_mk_eq_three
    (h3 : ∀ a c : X, a ≠ c → Cardinal.mk (line a c) = 3)
    {z v u : X} (h : IsLineTriple z v u) :
    IsBijDesarguesianTriple z v u ∧
      (bijPortion z v u = zeroScalar X ∨
       bijPortion z v u = oneScalar X ∨
       bijPortion z v u = twoScalar X) := by
  classical
  refine ⟨(isBijDesarguesianTriple_iff h).mpr (Or.inr (Or.inr (h3 z u h.1))), ?_⟩
  have hbij_two : ∀ {a c : X}, a ≠ c →
      ∃ B : line z u ≃ line a c,
        (B ⟨z, refl_left z u⟩ : X) = a ∧ (B ⟨u, refl_right z u⟩ : X) = c := by
    intro a c hac
    obtain ⟨B₀⟩ := Cardinal.eq.mp ((h3 z u h.1).trans (h3 a c hac).symm)
    let B₁ := B₀.trans (Equiv.swap (B₀ ⟨z, refl_left z u⟩) ⟨a, refl_left a c⟩)
    have hB₁z : (B₁ ⟨z, refl_left z u⟩ : X) = a := by simp [B₁]
    have hB₁u_ne : B₁ ⟨u, refl_right z u⟩ ≠ ⟨a, refl_left a c⟩ := fun he =>
      h.1 (congr_arg Subtype.val (B₁.injective (he.trans (Subtype.ext hB₁z.symm)))).symm
    let B₂ := B₁.trans (Equiv.swap (B₁ ⟨u, refl_right z u⟩) ⟨c, refl_right a c⟩)
    have hB₂z : (B₂ ⟨z, refl_left z u⟩ : X) = a := by
      dsimp [B₂]
      have h1 : B₁ ⟨z, refl_left z u⟩ = ⟨a, refl_left a c⟩ := Subtype.ext hB₁z
      rw [h1, Equiv.swap_apply_of_ne_of_ne hB₁u_ne.symm (fun he => hac (congr_arg Subtype.val he))]
    have hB₂u : (B₂ ⟨u, refl_right z u⟩ : X) = c := by simp [B₂]
    exact ⟨B₂, hB₂z, hB₂u⟩
  by_cases hvz : v = z
  · subst hvz
    left
    ext ⟨a, b, c⟩
    constructor
    · intro hbij
      have habc := BijAffEquiv.left_triple hbij
      rcases hbij with ⟨_, B, hBz, hBv, _⟩
      exact ⟨hBz.symm.trans hBv, habc.1⟩
    · rintro ⟨hab, hac⟩
      dsimp at hab hac
      subst hab
      obtain ⟨B, hBz, hBu⟩ := hbij_two hac
      exact ⟨h, B, hBz, hBz, hBu⟩
  · by_cases hvu : v = u
    · subst hvu
      right; left
      ext ⟨a, b, c⟩
      constructor
      · intro hbij
        have habc := BijAffEquiv.left_triple hbij
        rcases hbij with ⟨_, B, _, hBv, hBu⟩
        have hbc : b = c := hBv.symm.trans hBu
        exact ⟨by rw [hbc]; exact habc.1, hbc⟩
      · rintro ⟨hac, hbc⟩
        dsimp at hac hbc
        subst b
        obtain ⟨B, hBz, hBu⟩ := hbij_two hac
        exact ⟨h, B, hBz, hBu, hBu⟩
    · right; right
      ext ⟨a, b, c⟩
      constructor
      · intro hbij
        have habc := BijAffEquiv.left_triple hbij
        rcases hbij with ⟨_, B, hBz, hBv, hBu⟩
        refine ⟨habc, ?_, ?_⟩
        · intro hab
          exact hvz (congr_arg Subtype.val (B.injective
            (Subtype.ext (hBv.trans (hab.symm.trans hBz.symm)))))
        · intro hbc
          exact hvu (congr_arg Subtype.val (B.injective
            (Subtype.ext (hBv.trans (hbc.trans hBu.symm)))))
      · rintro ⟨habc, hab, hbc⟩
        obtain ⟨B, hBz, hBu⟩ := hbij_two habc.1
        have hBva : (B ⟨v, h.2⟩ : X) ≠ a := fun he => hvz (congr_arg Subtype.val
          (B.injective (Subtype.ext (he.trans hBz.symm))))
        have hBvc : (B ⟨v, h.2⟩ : X) ≠ c := fun he => hvu (congr_arg Subtype.val
          (B.injective (Subtype.ext (he.trans hBu.symm))))
        have hBv : (B ⟨v, h.2⟩ : X) = b :=
          eq_of_mem_line_of_mk_eq_three habc.1 (h3 a c habc.1) (B ⟨v, h.2⟩).2 habc.2
            hBva hBvc hab.symm hbc
        exact ⟨h, B, hBz, hBv, hBu⟩

end Liner
