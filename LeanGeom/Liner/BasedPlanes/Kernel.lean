import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.BasedPlanes.Homotheties
import LeanGeom.Liner.Automorphisms.Dilations
import LeanGeom.Liner.Automorphisms.TranslationLiners
import LeanGeom.Liner.Scalars.Portions
import LeanGeom.Liner.Scalars.Homotheties
import LeanGeom.Liner.Scalars.ScalarCorps
import LeanGeom.Liner.Vectors.FunVectorsTranslations
import LeanGeom.Liner.Vectors.VectorAddition
import LeanGeom.Liner.Pappian.Affine
import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Morphisms
import LeanGeom.Liner.Ternar.Operations
import LeanGeom.Liner.Ternar.TriangleChar
import LeanGeom.Liner.Axioms.Balanced

/-!
# Ternars of Thalesian Affine Planes (Section 32.7)

Formalizes the kernel of a ternar, Propositions 32.7.1, 32.7.3, Corollaries 32.7.2, 32.7.7–32.7.8,
Lemma 32.7.5, and Theorems 32.7.4, 32.7.6, 32.7.9–32.7.10.
-/

namespace Liner

universe u

/-! ### Kernel of a ternar (32.7.1–32.7.5) -/

section TernarKernel

variable {R : Type u} (M : Ternar R)

/-- Kernel `Ker(M)` of a ternar `M`: elements `s` distributing and associating with `M.T`. -/
def Ternar.kernel : Set R :=
  {s : R | ∀ x a b : R, M.dot s (M.T x a b) = M.T (M.dot s x) a (M.dot s b)}

/-- Nonzero kernel elements `Ker*(M) = Ker(M) \ {0}`. -/
def Ternar.kernelUnits : Set R :=
  M.kernel \ {M.zero}

abbrev Ternar.Kernel : Type u := {s : R // s ∈ M.kernel}
abbrev Ternar.KernelUnits : Type u := {s : R // s ∈ M.kernelUnits}

/-- Proposition 32.7.1 (1): `s ∈ Ker(M)` left-associates with `M.dot`. -/
lemma Ternar.kernel_mul_assoc {s : R} (hs : s ∈ M.kernel) (x a : R) :
    M.dot s (M.dot x a) = M.dot (M.dot s x) a := by
  calc M.dot s (M.dot x a) = M.T (M.dot s x) a (M.dot s M.zero) := hs x a M.zero
    _ = M.dot (M.dot s x) a := congrArg (M.T (M.dot s x) a) (M.t1_zero_right s M.zero)

/-- Proposition 32.7.1 (2): `s ∈ Ker(M)` left-distributes over `M.plus`. -/
lemma Ternar.kernel_left_distrib {s : R} (hs : s ∈ M.kernel) (x b : R) :
    M.dot s (M.plus x b) = M.plus (M.dot s x) (M.dot s b) :=
  hs x M.one b

/-- Proposition 32.7.1 (3): `Ker(M)` is closed under `M.dot`. -/
lemma Ternar.kernel_mul_mem {s t : R} (hs : s ∈ M.kernel) (ht : t ∈ M.kernel) :
    M.dot s t ∈ M.kernel := by
  intro x a b
  calc M.dot (M.dot s t) (M.T x a b) = M.dot s (M.dot t (M.T x a b)) :=
        (M.kernel_mul_assoc hs t (M.T x a b)).symm
    _ = M.dot s (M.T (M.dot t x) a (M.dot t b)) := congrArg (M.dot s) (ht x a b)
    _ = M.T (M.dot s (M.dot t x)) a (M.dot s (M.dot t b)) := hs (M.dot t x) a (M.dot t b)
    _ = M.T (M.dot (M.dot s t) x) a (M.dot (M.dot s t) b) := by
        rw [M.kernel_mul_assoc hs t x, M.kernel_mul_assoc hs t b]

/-- Proposition 32.7.1 (4a): `0 ∈ Ker(M)`. -/
lemma Ternar.zero_mem_kernel : M.zero ∈ M.kernel := by
  intro x a b
  simp only [Ternar.dot, M.t1_zero_left]

/-- Proposition 32.7.1 (4b): `1 ∈ Ker(M)`. -/
lemma Ternar.one_mem_kernel : M.one ∈ M.kernel := by
  intro x a b
  simp only [Ternar.dot, M.t1_one_left]

/-- Corollary 32.7.2: For a linear ternar `M`, `s ∈ Ker(M)` iff `s` left-associates with `M.dot`
and left-distributes over `M.plus`. -/
theorem Ternar.mem_kernel_iff_of_isLinear (hLin : M.IsLinear) (s : R) :
    s ∈ M.kernel ↔
      (∀ x y : R, M.dot s (M.dot x y) = M.dot (M.dot s x) y) ∧
      (∀ x y : R, M.dot s (M.plus x y) = M.plus (M.dot s x) (M.dot s y)) := by
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  constructor
  · intro hs
    exact ⟨M.kernel_mul_assoc hs, M.kernel_left_distrib hs⟩
  · rintro ⟨hA, hD⟩ x a b
    rw [hL, hL, hD (M.dot x a) b, hA x a]

/-- Proposition 32.7.3: A nonzero element `s` belongs to `Ker(M)` iff `(x, y) ↦ (s · x, s · y)`
is a central homothety of `TernarPlane M`. -/
theorem Ternar.mem_kernel_iff_homothety (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) {s : R}
    (hs : s ≠ M.zero) :
    s ∈ M.kernel ↔
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsDilation A ∧ A (M.zero, M.zero) = (M.zero, M.zero) ∧
        ∀ p : TernarPlane M, A p = (M.dot s p.1, M.dot s p.2) :=
  (M.centralHomothety_tfae h3 hs).out 3 2

/-- The central homothety `H_s : (x, y) ↦ (s · x, s · y)` associated to `s ∈ Ker*(M)`. -/
noncomputable def Ternar.kernelHomothety (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (s : M.KernelUnits) :
    let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
    dilPointSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular (M.zero, M.zero) :=
  let h := ((M.mem_kernel_iff_homothety h3 s.2.2).mp s.2.1)
  ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2.1⟩

lemma Ternar.kernelHomothety_apply (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (s : M.KernelUnits) (p : TernarPlane M) :
    (M.kernelHomothety h3 s).1 p = (M.dot s.1 p.1, M.dot s.1 p.2) :=
  (Classical.choose_spec ((M.mem_kernel_iff_homothety h3 s.2.2).mp s.2.1)).2.2 p

/-- Bijection between `Ker*(M)` and `Dil_o(R²)`. -/
noncomputable def Ternar.kernelUnitsEquivDilFun (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
    M.KernelUnits ≃
      dilPointSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular (M.zero, M.zero) :=
  let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  let hPA := isProaffine_of_isAffine hAP.isAffine
  { toFun := M.kernelHomothety h3
    invFun := fun A =>
      have hA11_ne : A.1 (M.one, M.one) ≠ (M.zero, M.zero) := fun h =>
        M.zero_ne_one (congrArg Prod.fst (A.1.injective (h.trans A.2.2.symm))).symm
      have hdiag : A.1 '' TernarPlane.nonVertLine M M.one M.zero =
          TernarPlane.nonVertLine M M.one M.zero := by
        have hL := TernarPlane.isLine_nonVertLine M M.one M.zero
        exact ((hAP.isParallel_iff ((A.1.isLine_image_iff _).mpr hL) hL).mp
          (A.2.1 _ hL)).resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp
            ⟨(M.zero, M.zero), (M.t1_zero_left M.one M.zero).symm, A.2.2⟩
            (M.t1_zero_left M.one M.zero).symm)
      have hmem : A.1 (M.one, M.one) ∈ TernarPlane.nonVertLine M M.one M.zero :=
        hdiag ▸ ⟨(M.one, M.one), (M.t1_one_right M.one).symm, rfl⟩
      have heq12 : (A.1 (M.one, M.one)).2 = (A.1 (M.one, M.one)).1 :=
        hmem.trans (M.t1_one_right _)
      have hs0 : (A.1 (M.one, M.one)).1 ≠ M.zero := fun h =>
        hA11_ne (Prod.ext h (heq12.trans h))
      have hA11 : A.1 (M.one, M.one) = ((A.1 (M.one, M.one)).1, (A.1 (M.one, M.one)).1) :=
        Prod.ext rfl heq12
      have hs_ker : (A.1 (M.one, M.one)).1 ∈ M.kernel :=
        ((M.centralHomothety_tfae h3 hs0).out 1 3).mp
          (Exists.intro A.1 (And.intro A.2.1 (And.intro A.2.2 hA11)))
      ⟨(A.1 (M.one, M.one)).1, hs_ker, hs0⟩
    left_inv := fun s => by
      apply Subtype.ext
      have h := M.kernelHomothety_apply h3 s (M.one, M.one)
      exact (congrArg Prod.fst h).trans (M.t1_one_right s.1)
    right_inv := fun A => by
      apply Subtype.ext
      have hdiag : A.1 '' TernarPlane.nonVertLine M M.one M.zero =
          TernarPlane.nonVertLine M M.one M.zero := by
        have hL := TernarPlane.isLine_nonVertLine M M.one M.zero
        exact ((hAP.isParallel_iff ((A.1.isLine_image_iff _).mpr hL) hL).mp
          (A.2.1 _ hL)).resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp
            ⟨(M.zero, M.zero), (M.t1_zero_left M.one M.zero).symm, A.2.2⟩
            (M.t1_zero_left M.one M.zero).symm)
      have hmem : A.1 (M.one, M.one) ∈ TernarPlane.nonVertLine M M.one M.zero :=
        hdiag ▸ ⟨(M.one, M.one), (M.t1_one_right M.one).symm, rfl⟩
      have heq12 : (A.1 (M.one, M.one)).2 = (A.1 (M.one, M.one)).1 :=
        hmem.trans (M.t1_one_right _)
      have hs0 : (A.1 (M.one, M.one)).1 ≠ M.zero := fun h =>
        M.zero_ne_one (congrArg Prod.fst
          (A.1.injective ((Prod.ext h (heq12.trans h)).trans A.2.2.symm))).symm
      have hA11 : A.1 (M.one, M.one) = ((A.1 (M.one, M.one)).1, (A.1 (M.one, M.one)).1) :=
        Prod.ext rfl heq12
      set s : M.KernelUnits := ⟨(A.1 (M.one, M.one)).1,
        ((M.centralHomothety_tfae h3 hs0).out 1 3).mp
          (Exists.intro A.1 (And.intro A.2.1 (And.intro A.2.2 hA11))), hs0⟩
      have hD : IsDilation (A.1⁻¹ * (M.kernelHomothety h3 s).1) :=
        A.2.1.inv.mul hPA hAP.isRegular (M.kernelHomothety h3 s).2.1
      have h0 : (A.1⁻¹ * (M.kernelHomothety h3 s).1) (M.zero, M.zero) = (M.zero, M.zero) := by
        change A.1.symm ((M.kernelHomothety h3 s).1 (M.zero, M.zero)) = (M.zero, M.zero)
        rw [(M.kernelHomothety h3 s).2.2]
        exact A.1.injective ((A.1.apply_symm_apply _).trans A.2.2.symm)
      have h1 : (A.1⁻¹ * (M.kernelHomothety h3 s).1) (M.one, M.one) = (M.one, M.one) := by
        change A.1.symm ((M.kernelHomothety h3 s).1 (M.one, M.one)) = (M.one, M.one)
        rw [M.kernelHomothety_apply h3 s (M.one, M.one),
          show M.dot s.1 M.one = s.1 from M.t1_one_right s.1]
        exact A.1.injective ((A.1.apply_symm_apply _).trans (Prod.ext rfl heq12.symm))
      have hne01 : ((M.zero, M.zero) : TernarPlane M) ≠ (M.one, M.one) :=
        fun h => M.zero_ne_one (congrArg Prod.fst h)
      have hEq1 := hD.eq_one_of_two_fixed hAP.isPlaneLiner.ge hne01 h0 h1
      have := congrArg (A.1 * ·) hEq1
      rwa [mul_inv_cancel_left, mul_one] at this }

/-- Theorem 32.7.4: `Ker*(M)` is a group under `M.dot`, isomorphic to `Dil_o(R²)`. -/
@[instance_reducible]
noncomputable def Ternar.kernelUnitsGroup (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    Group M.KernelUnits :=
  let e := M.kernelUnitsEquivDilFun h3
  have hmul : ∀ s t : M.KernelUnits,
      e ⟨M.dot s.1 t.1, M.kernel_mul_mem s.2.1 t.2.1,
        M.toBiloop.mul_ne_zero s.2.2 t.2.2⟩ = e s * e t := by
    intro s t
    apply Subtype.ext; ext p
    change (M.kernelHomothety h3 ⟨M.dot s.1 t.1, M.kernel_mul_mem s.2.1 t.2.1,
      M.toBiloop.mul_ne_zero s.2.2 t.2.2⟩).1 p =
      ((M.kernelHomothety h3 s).1 * (M.kernelHomothety h3 t).1) p
    rw [M.kernelHomothety_apply, LinerEquiv.mul_apply, M.kernelHomothety_apply,
      M.kernelHomothety_apply]
    exact Prod.ext (M.kernel_mul_assoc s.2.1 t.1 p.1).symm (M.kernel_mul_assoc s.2.1 t.1 p.2).symm
  have hone : e ⟨M.one, M.one_mem_kernel, M.zero_ne_one.symm⟩ = 1 := by
    apply Subtype.ext; ext p
    change (M.kernelHomothety h3 ⟨M.one, M.one_mem_kernel, M.zero_ne_one.symm⟩).1 p =
      (1 : LinerEquiv (TernarPlane M) (TernarPlane M)) p
    rw [M.kernelHomothety_apply, LinerEquiv.one_apply]
    exact Prod.ext (M.t1_one_left p.1) (M.t1_one_left p.2)
  { mul := fun s t => ⟨M.dot s.1 t.1, M.kernel_mul_mem s.2.1 t.2.1,
      M.toBiloop.mul_ne_zero s.2.2 t.2.2⟩
    one := ⟨M.one, M.one_mem_kernel, M.zero_ne_one.symm⟩
    inv := fun s => e.symm (e s)⁻¹
    mul_assoc := fun s t u => Subtype.ext (M.kernel_mul_assoc s.2.1 t.1 u.1).symm
    one_mul := fun s => Subtype.ext (M.t1_one_left s.1)
    mul_one := fun s => Subtype.ext (M.t1_one_right s.1)
    inv_mul_cancel := fun s => by
      apply e.injective
      exact (hmul (e.symm (e s)⁻¹) s).trans
        ((congrArg (· * e s) (e.apply_symm_apply (e s)⁻¹)).trans
          ((inv_mul_cancel (e s)).trans hone.symm)) }

/-- Theorem 32.7.4: Group isomorphism `Ker*(M) ≃* Dil_o(R²)`. -/
noncomputable def Ternar.kernelUnitsEquivDil (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) :
    let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
    letI : Group M.KernelUnits := M.kernelUnitsGroup h3
    M.KernelUnits ≃*
      dilPointSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular (M.zero, M.zero) :=
  letI : Group M.KernelUnits := M.kernelUnitsGroup h3
  { toEquiv := M.kernelUnitsEquivDilFun h3
    map_mul' := fun s t => by
      apply Subtype.ext; ext p
      change (M.kernelHomothety h3 ⟨M.dot s.1 t.1, M.kernel_mul_mem s.2.1 t.2.1,
        M.toBiloop.mul_ne_zero s.2.2 t.2.2⟩).1 p =
        ((M.kernelHomothety h3 s).1 * (M.kernelHomothety h3 t).1) p
      rw [M.kernelHomothety_apply, LinerEquiv.mul_apply, M.kernelHomothety_apply,
        M.kernelHomothety_apply]
      exact Prod.ext (M.kernel_mul_assoc s.2.1 t.1 p.1).symm
        (M.kernel_mul_assoc s.2.1 t.1 p.2).symm }

/-- Lemma 32.7.5: For a translation ternar `M`, `Ker(M)` is closed under addition `M.plus`. -/
lemma Ternar.kernel_add_mem_of_isTranslation (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (hTr : M.IsTranslation) {s t : R} (hs : s ∈ M.kernel) (ht : t ∈ M.kernel) :
    M.plus s t ∈ M.kernel := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  have hAffSp : IsAffineSpace (TernarPlane M) :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  have hLin : M.IsLinear := hTr.1.isLinear_and_isPlusEqPuls.1
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  have ⟨hRD, hAssoc⟩ := (M.isHorizTranslation_iff_of_isLinear hLin).mp hTr.2
  have hComm : M.IsCommPlus := by
    let B := TernarPlane.canonBase M h3
    let e := TernarPlane.baseTernarEquiv M h3
    have hT : (B.toTernar hAP).IsTranslation := by
      refine ⟨fun x a b u => ?_, fun x a b u => ?_⟩
      · have he : ∀ z, e.toFun (e.symm z) = z := e.toEquiv.apply_symm_apply
        have h1e : e.toFun M.one = (B.toTernar hAP).one := e.map_one
        have h1 := congrArg e.toFun (hTr.1 (e.symm x) (e.symm a) (e.symm b) (e.symm u))
        simp only [Ternar.plus] at h1 ⊢
        rw [e.map_T, e.map_T, e.map_T, e.map_T, h1e, he, he, he, he] at h1
        exact h1
      · have he : ∀ z, e.toFun (e.symm z) = z := e.toEquiv.apply_symm_apply
        have h1e : e.toFun M.one = (B.toTernar hAP).one := e.map_one
        have h1 := congrArg e.toFun (hTr.2 (e.symm x) (e.symm a) (e.symm b) (e.symm u))
        simp only [Ternar.plus] at h1 ⊢
        rw [e.map_T, e.map_T, e.map_T, e.map_T, h1e, he, he, he, he] at h1
        exact h1
    have hTrL : IsTranslationLiner (TernarPlane M) :=
      ((B.isTranslationLiner_ternar_tfae hAP).out 3 1).mp hT
    have hC := B.isCommPlus_of_isTranslationLiner hAP hAffSp hTrL
    intro x y
    apply e.injective
    change e.toFun (M.T x M.one y) = e.toFun (M.T y M.one x)
    have h1e : e.toFun M.one = (B.toTernar hAP).one := e.map_one
    rw [e.map_T, e.map_T, h1e]
    exact hC (e x) (e y)
  have hRD' : ∀ u v w : R, M.dot (M.plus u v) w = M.plus (M.dot u w) (M.dot v w) := hRD
  have hAssoc' : ∀ a b c : R, M.plus (M.plus a b) c = M.plus a (M.plus b c) := hAssoc
  have hComm' : ∀ a b : R, M.plus a b = M.plus b a := hComm
  intro x a b
  rw [hRD' s t (M.T x a b), hs x a b, ht x a b, hL, hL, hL, hRD' s t x, hRD' s t b, hRD' _ _ a]
  rw [hAssoc', ← hAssoc' (M.dot s b) (M.dot (M.dot t x) a) (M.dot t b),
    hComm' (M.dot s b) (M.dot (M.dot t x) a),
    hAssoc' (M.dot (M.dot t x) a) (M.dot s b) (M.dot t b), ← hAssoc']

end TernarKernel

/-! ### Kernel of a Thalesian based affine plane and its scalar corps (32.7.6–32.7.10) -/

section ThalesianKernel

variable {X : Type u} [Liner X]

private lemma AffineBase.exists_third_diag_k (B : AffineBase X) (hAP : IsAffinePlane X) :
    ∃ c : B.diag hAP, c ≠ (B.toTernar hAP).zero ∧ c ≠ (B.toTernar hAP).one := by
  obtain ⟨c, hc, hco, hce⟩ := hAP.isLong_three.exists_third_point (B.o_ne_diunit hAP)
  exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h), fun h => hce (congrArg Subtype.val h)⟩

/-- Helper: `portion B.o s.1 (B.diunit hAP)` is a scalar for every `s ∈ Ker(B.toTernar hAP)`
in a Thalesian based affine plane. -/
lemma AffineBase.isScalar_portion_of_mem_kernel (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    {s : B.diag hAP} (hs : s ∈ (B.toTernar hAP).kernel) :
    IsScalar (portion B.o s.1 (B.diunit hAP)) := by
  set M := B.toTernar hAP
  by_cases hs0 : s = M.zero
  · subst hs0
    change IsScalar (portion B.o B.o (B.diunit hAP))
    rw [← zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)]
    exact zeroScalar_isScalar hAffSp
  · have h3 := B.exists_third_diag_k hAP
    let C := B.coordChartEquiv hAP
    let Hs_plane := (M.kernelHomothety h3 ⟨s, hs, hs0⟩).1
    have hHs_D : IsDilation Hs_plane := (M.kernelHomothety h3 ⟨s, hs, hs0⟩).2.1
    have hHs_0 : Hs_plane (M.zero, M.zero) = (M.zero, M.zero) :=
      (M.kernelHomothety h3 ⟨s, hs, hs0⟩).2.2
    let Hs : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans Hs_plane.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans Hs_plane.map_L_iff).trans C.map_L_iff }
    have hD : IsDilation Hs := by
      intro L hL
      have h1 : IsParallel (Hs_plane '' (C '' L)) (C '' L) :=
        hHs_D _ ((C.isLine_image_iff L).mpr hL)
      have h2 := C.symm.isParallel_image h1
      have h3' : C.symm '' (C '' L) = L := C.symm.image_symm_image L
      have h4 : C.symm '' (Hs_plane '' (C '' L)) = Hs '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨Hs_plane (C t), ⟨C t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3', h4] at h2
    have hCo : C B.o = (M.zero, M.zero) := B.coordChart_o hAP
    have hCe : C (B.diunit hAP) = (M.one, M.one) := B.coordChart_diag hAP (B.eDiag hAP)
    have hHo : Hs B.o = B.o := by
      change C.symm (Hs_plane (C B.o)) = B.o
      rw [hCo, hHs_0]
      exact C.injective ((C.apply_symm_apply _).trans hCo.symm)
    have hHe : Hs (B.diunit hAP) = s.1 := by
      change C.symm (Hs_plane (C (B.diunit hAP))) = s.1
      apply C.injective
      rw [C.apply_symm_apply, hCe,
        M.kernelHomothety_apply h3 ⟨s, hs, hs0⟩ (M.one, M.one),
        show M.dot s M.one = s from M.t1_one_right s]
      exact (B.coordChart_diag hAP s).symm
    obtain ⟨σ, hσ⟩ := scalarHomothetyHom_surjective hAffSp hTh B.o ⟨Hs, hD, hHo⟩
    have hσ_e : scalarHomothetyFun σ.2.1 B.o (B.diunit hAP) = s.1 := by
      have h1 : (scalarHomothetyHom hAffSp B.o σ).1 (B.diunit hAP) = Hs (B.diunit hAP) :=
        congrArg (fun f => f.1 (B.diunit hAP)) hσ
      exact h1.trans hHe
    have hmem : (B.o, s.1, B.diunit hAP) ∈ σ.1 :=
      hσ_e ▸ scalarHomothetyFun_mem σ.2.1 (B.o_ne_diunit hAP)
    rw [σ.2.1.isPortion.portion_eq_of_mem hAffSp hmem]
    exact σ.2.1

/-- Theorem 32.7.6: Bijection `F : Ker(Δ) ≃ Scalar X`, `s ↦ portion B.o s (B.diunit hAP)`. -/
noncomputable def AffineBase.kernelEquivScalarFun (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    (B.toTernar hAP).Kernel ≃ Scalar X :=
  let M := B.toTernar hAP
  let h3 := B.exists_third_diag_k hAP
  let C := B.coordChartEquiv hAP
  { toFun := fun s =>
      ⟨portion B.o s.1.1 (B.diunit hAP), B.isScalar_portion_of_mem_kernel hAP hAffSp hTh s.2⟩
    invFun := fun σ =>
      if h0 : σ.1 = zeroScalar X then ⟨M.zero, M.zero_mem_kernel⟩
      else
        let Hσ := scalarHomothety hAffSp σ.2 h0 B.o
        have hHσ_spec := scalarHomothety_isHomothety hAffSp σ.2 h0 B.o
        let S : LinerEquiv (TernarPlane M) (TernarPlane M) :=
          { toEquiv := (C.symm.toEquiv.trans Hσ.toEquiv).trans C.toEquiv
            map_L_iff := fun {x y z} => (C.map_L_iff.trans Hσ.map_L_iff).trans C.symm.map_L_iff }
        have hSD : IsDilation S := by
          intro L hL
          have h1 : IsParallel (Hσ '' (C.symm '' L)) (C.symm '' L) :=
            hHσ_spec.1.isDilation _ ((C.symm.isLine_image_iff L).mpr hL)
          have h2 := C.isParallel_image h1
          have h3' : C '' (C.symm '' L) = L := C.image_symm_image L
          have h4 : C '' (Hσ '' (C.symm '' L)) = S '' L := by
            ext p; simp only [Set.mem_image]; constructor
            · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
            · rintro ⟨t, ht, rfl⟩; exact ⟨Hσ (C.symm t), ⟨C.symm t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
          rwa [h3', h4] at h2
        have hS0 : S (M.zero, M.zero) = (M.zero, M.zero) := by
          change C (Hσ (C.symm (M.zero, M.zero))) = (M.zero, M.zero)
          have hCo' : C.symm (M.zero, M.zero) = B.o :=
            C.injective ((C.apply_symm_apply _).trans (B.coordChart_o hAP).symm)
          rw [hCo', hHσ_spec.2]
          exact B.coordChart_o hAP
        let sU := (M.kernelUnitsEquivDilFun h3).symm ⟨S, hSD, hS0⟩
        ⟨sU.1, sU.2.1⟩
    left_inv := fun s => by
      apply Subtype.ext
      by_cases hs0 : s.1 = M.zero
      · have hzero : portion B.o s.1.1 (B.diunit hAP) = zeroScalar X := by
          rw [hs0]; exact (zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)).symm
        dsimp only
        rw [dite_eq_left hzero]
        exact hs0.symm
      · have hne0 : portion B.o s.1.1 (B.diunit hAP) ≠ zeroScalar X := fun h =>
          hs0 (Subtype.ext ((portion_eq_zeroScalar_iff hAffSp ⟨B.o_ne_diunit hAP, s.1.2⟩).mp h))
        simp only [hne0, ↓reduceDIte]
        have hsc := B.isScalar_portion_of_mem_kernel hAP hAffSp hTh s.2
        have hHσ_e : scalarHomothety hAffSp hsc hne0 B.o (B.diunit hAP) = s.1.1 :=
          scalarHomothetyFun_eq_of_mem hAffSp hsc
            (Or.inr (mem_portion_self hAffSp ⟨B.o_ne_diunit hAP, s.1.2⟩))
        have hS_11 : C (scalarHomothety hAffSp hsc hne0 B.o (C.symm (M.one, M.one))) =
          (s.1, s.1) := by
          have hCe' : C.symm (M.one, M.one) = B.diunit hAP :=
            C.injective ((C.apply_symm_apply _).trans (B.coordChart_diag hAP (B.eDiag hAP)).symm)
          rw [hCe', hHσ_e]
          exact B.coordChart_diag hAP s.1
        exact congrArg Prod.fst hS_11
    right_inv := fun σ => by
      apply Subtype.ext
      by_cases h0 : σ.1 = zeroScalar X
      · simp only [h0, ↓reduceDIte]
        exact (zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)).symm
      · simp only [h0, ↓reduceDIte]
        have hmem := scalarHomothetyFun_mem σ.2 (B.o_ne_diunit hAP)
        have hCe' : C.symm (M.one, M.one) = B.diunit hAP :=
          C.injective ((C.apply_symm_apply _).trans (B.coordChart_diag hAP (B.eDiag hAP)).symm)
        have hpt_diag : scalarHomothetyFun σ.2 B.o (B.diunit hAP) ∈ B.diag hAP :=
          (σ.2.isPortion.isLineTriple_of_mem hmem).2
        have hfst : (C (scalarHomothety hAffSp σ.2 h0 B.o (C.symm (M.one, M.one)))).1.1 =
            scalarHomothetyFun σ.2 B.o (B.diunit hAP) := by
          rw [hCe']
          have h1 := B.coordChart_diag hAP ⟨scalarHomothetyFun σ.2 B.o (B.diunit hAP), hpt_diag⟩
          exact congrArg (fun p => p.1.1) h1
        change portion B.o (C (scalarHomothety hAffSp σ.2 h0 B.o (C.symm (M.one, M.one)))).1.1
          (B.diunit hAP) = σ.1
        rw [hfst]
        exact σ.2.isPortion.portion_eq_of_mem hAffSp hmem }

/-- Theorem 32.7.6: `F` preserves multiplication. -/
lemma AffineBase.kernelEquivScalarFun_mul (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (s t : (B.toTernar hAP).Kernel) :
    (B.kernelEquivScalarFun hAP hAffSp hTh ⟨(B.toTernar hAP).dot s.1 t.1,
      (B.toTernar hAP).kernel_mul_mem s.2 t.2⟩).1 =
    portionMul (B.kernelEquivScalarFun hAP hAffSp hTh s).1
      (B.kernelEquivScalarFun hAP hAffSp hTh t).1 := by
  dsimp only [AffineBase.kernelEquivScalarFun, Equiv.coe_fn_mk]
  let M := B.toTernar hAP
  by_cases hs0 : s.1 = M.zero
  · have hmul0 : M.dot s.1 t.1 = M.zero := by rw [hs0, Ternar.dot, M.t1_zero_left]
    rw [hmul0, hs0]
    change portion B.o B.o (B.diunit hAP) =
      portionMul (portion B.o B.o (B.diunit hAP)) (portion B.o t.1.1 (B.diunit hAP))
    rw [← zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)]
    exact (portionMul_zero_and_zero_mul hAffSp
      (B.isScalar_portion_of_mem_kernel hAP hAffSp hTh t.2).isPortion).2.symm
  by_cases ht0 : t.1 = M.zero
  · have hmul0 : M.dot s.1 t.1 = M.zero := by rw [ht0, Ternar.dot, M.t1_zero_right]
    rw [hmul0, ht0]
    change portion B.o B.o (B.diunit hAP) =
      portionMul (portion B.o s.1.1 (B.diunit hAP)) (portion B.o B.o (B.diunit hAP))
    rw [← zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP), portionMul_zeroScalar]
  have h3 := B.exists_third_diag_k hAP
  let C := B.coordChartEquiv hAP
  have hsc_s := B.isScalar_portion_of_mem_kernel hAP hAffSp hTh s.2
  have hsc_t := B.isScalar_portion_of_mem_kernel hAP hAffSp hTh t.2
  have hne_s : portion B.o s.1.1 (B.diunit hAP) ≠ zeroScalar X := fun h =>
    hs0 (Subtype.ext ((portion_eq_zeroScalar_iff hAffSp ⟨B.o_ne_diunit hAP, s.1.2⟩).mp h))
  have hne_t : portion B.o t.1.1 (B.diunit hAP) ≠ zeroScalar X := fun h =>
    ht0 (Subtype.ext ((portion_eq_zeroScalar_iff hAffSp ⟨B.o_ne_diunit hAP, t.1.2⟩).mp h))
  let Hs_p := (M.kernelHomothety h3 ⟨s.1, s.2, hs0⟩).1
  let Ht_p := (M.kernelHomothety h3 ⟨t.1, t.2, ht0⟩).1
  let Hst_p := (M.kernelHomothety h3 ⟨M.dot s.1 t.1, M.kernel_mul_mem s.2 t.2,
    M.toBiloop.mul_ne_zero hs0 ht0⟩).1
  have hcomp_p : Hst_p = Hs_p * Ht_p := by
    ext p
    rw [M.kernelHomothety_apply, LinerEquiv.mul_apply, M.kernelHomothety_apply,
      M.kernelHomothety_apply]
    exact Prod.ext (M.kernel_mul_assoc s.2 t.1 p.1).symm (M.kernel_mul_assoc s.2 t.1 p.2).symm
  have hHs_eq : ∀ u : M.KernelUnits, ∀ (hsc : IsScalar (portion B.o u.1.1 (B.diunit hAP)))
      (hne : portion B.o u.1.1 (B.diunit hAP) ≠ zeroScalar X),
      ∀ p : X, scalarHomothety hAffSp hsc hne B.o p =
        C.symm ((M.kernelHomothety h3 u).1 (C p)) := by
    intro u hsc hne p
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans (M.kernelHomothety h3 u).1.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} =>
          (C.symm.map_L_iff.trans (M.kernelHomothety h3 u).1.map_L_iff).trans C.map_L_iff }
    have hAD : IsDilation A := by
      intro L hL
      have h1 : IsParallel ((M.kernelHomothety h3 u).1 '' (C '' L)) (C '' L) :=
        (M.kernelHomothety h3 u).2.1 _ ((C.isLine_image_iff L).mpr hL)
      have h2 := C.symm.isParallel_image h1
      have h3' : C.symm '' (C '' L) = L := C.symm.image_symm_image L
      have h4 : C.symm '' ((M.kernelHomothety h3 u).1 '' (C '' L)) = A '' L := by
        ext q; simp only [Set.mem_image]; constructor
        · rintro ⟨r, ⟨w, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨(M.kernelHomothety h3 u).1 (C v), ⟨C v, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      rwa [h3', h4] at h2
    have hCo : C B.o = (M.zero, M.zero) := B.coordChart_o hAP
    have hCe : C (B.diunit hAP) = (M.one, M.one) := B.coordChart_diag hAP (B.eDiag hAP)
    have hAo : A B.o = B.o := by
      change C.symm ((M.kernelHomothety h3 u).1 (C B.o)) = B.o
      rw [hCo, (M.kernelHomothety h3 u).2.2]
      exact C.injective ((C.apply_symm_apply _).trans hCo.symm)
    have hAe : A (B.diunit hAP) = u.1.1 := by
      change C.symm ((M.kernelHomothety h3 u).1 (C (B.diunit hAP))) = u.1.1
      apply C.injective
      rw [C.apply_symm_apply, hCe]
      exact (M.kernelHomothety_apply h3 u (M.one, M.one)).trans
        ((Prod.ext (M.t1_one_right u.1) (M.t1_one_right u.1)).trans
          (B.coordChart_diag hAP u.1).symm)
    have hHσ_spec := scalarHomothety_isHomothety hAffSp hsc hne B.o
    have hHσ_e : scalarHomothety hAffSp hsc hne B.o (B.diunit hAP) = u.1.1 :=
      scalarHomothetyFun_eq_of_mem hAffSp hsc
        (Or.inr (mem_portion_self hAffSp ⟨B.o_ne_diunit hAP, u.1.2⟩))
    have hD_diff : IsDilation (A⁻¹ * scalarHomothety hAffSp hsc hne B.o) :=
      hAD.inv.mul (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hHσ_spec.1.isDilation
    have hfix_o : (A⁻¹ * scalarHomothety hAffSp hsc hne B.o) B.o = B.o := by
      change A.symm (scalarHomothety hAffSp hsc hne B.o B.o) = B.o
      rw [hHσ_spec.2]
      exact A.injective ((A.apply_symm_apply B.o).trans hAo.symm)
    have hfix_e : (A⁻¹ * scalarHomothety hAffSp hsc hne B.o) (B.diunit hAP) = B.diunit hAP := by
      change A.symm (scalarHomothety hAffSp hsc hne B.o (B.diunit hAP)) = B.diunit hAP
      rw [hHσ_e]
      exact A.injective ((A.apply_symm_apply _).trans hAe.symm)
    have hEq1 := hD_diff.eq_one_of_two_fixed hAP.isPlaneLiner.ge (B.o_ne_diunit hAP) hfix_o hfix_e
    have hEq : scalarHomothety hAffSp hsc hne B.o = A := by
      have := congrArg (A * ·) hEq1
      rwa [mul_inv_cancel_left, mul_one] at this
    exact congrArg (fun f => f p) hEq
  have hsc_st := B.isScalar_portion_of_mem_kernel hAP hAffSp hTh (M.kernel_mul_mem s.2 t.2)
  have hne_st : portion B.o (M.dot s.1 t.1).1 (B.diunit hAP) ≠ zeroScalar X := fun h =>
    M.toBiloop.mul_ne_zero hs0 ht0
      (Subtype.ext ((portion_eq_zeroScalar_iff hAffSp ⟨B.o_ne_diunit hAP, (M.dot s.1 t.1).2⟩).mp h))
  have happly : scalarHomothetyFun (hsc_s.mul hAffSp hsc_t) B.o (B.diunit hAP) =
      (M.dot s.1 t.1).1 := by
    rw [← scalarHomothetyFun_mul hAffSp hsc_s hsc_t B.o (B.diunit hAP)]
    change scalarHomothety hAffSp hsc_s hne_s B.o
      (scalarHomothety hAffSp hsc_t hne_t B.o (B.diunit hAP)) = (M.dot s.1 t.1).1
    rw [hHs_eq ⟨t.1, t.2, ht0⟩ hsc_t hne_t (B.diunit hAP),
      hHs_eq ⟨s.1, s.2, hs0⟩ hsc_s hne_s _, C.apply_symm_apply]
    have h1 := hHs_eq ⟨M.dot s.1 t.1, M.kernel_mul_mem s.2 t.2,
      M.toBiloop.mul_ne_zero hs0 ht0⟩ hsc_st hne_st (B.diunit hAP)
    have h2 : scalarHomothety hAffSp hsc_st hne_st B.o (B.diunit hAP) = (M.dot s.1 t.1).1 :=
      scalarHomothetyFun_eq_of_mem hAffSp hsc_st
        (Or.inr (mem_portion_self hAffSp ⟨B.o_ne_diunit hAP, (M.dot s.1 t.1).2⟩))
    rw [← h2, h1]
    exact congrArg C.symm (congrArg (fun f => f (C (B.diunit hAP))) hcomp_p.symm)
  have hmem : (B.o, (M.dot s.1 t.1).1, B.diunit hAP) ∈
      portionMul (portion B.o s.1.1 (B.diunit hAP)) (portion B.o t.1.1 (B.diunit hAP)) :=
    happly ▸ scalarHomothetyFun_mem (hsc_s.mul hAffSp hsc_t) (B.o_ne_diunit hAP)
  exact ((hsc_s.mul hAffSp hsc_t).isPortion.portion_eq_of_mem hAffSp hmem)

/-- Theorem 32.7.6: `F` preserves addition. -/
lemma AffineBase.kernelEquivScalarFun_add (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X)
    (s t : (B.toTernar hAP).Kernel) :
    let h3 := B.exists_third_diag_k hAP
    let hTr : (B.toTernar hAP).IsTranslation :=
      ((B.isTranslationLiner_ternar_tfae hAP).out 1 3).mp
        ((isThalesian_iff_isTranslationLiner hAP.isLong_three hAP.isAffine hAP.isRegular).mp hTh)
    (B.kernelEquivScalarFun hAP hAffSp hTh ⟨(B.toTernar hAP).plus s.1 t.1,
      (B.toTernar hAP).kernel_add_mem_of_isTranslation h3 hTr s.2 t.2⟩).1 =
    thalesianScalarAdd (B.kernelEquivScalarFun hAP hAffSp hTh s).1
      (B.kernelEquivScalarFun hAP hAffSp hTh t).1 := by
  let M := B.toTernar hAP
  have hall := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  have hsum : vecAdd (vec B.o s.1.1) (vec B.o t.1.1) = vec B.o (M.plus s.1 t.1).1 := by
    rw [vecAdd_comm_of_isThalesian hAffSp hTh ⟨B.o, s.1.1, rfl⟩ ⟨B.o, t.1.1, rfl⟩]
    exact ((B.plus_eq_iff_vecAdd hAP hAffSp (hall _ ⟨B.o, s.1.1, rfl⟩)
      (hall _ ⟨B.o, t.1.1, rfl⟩)).mp rfl).symm
  have hadd := thalesianScalarAdd_eq_portion hAffSp hTh
    (B.isScalar_portion_of_mem_kernel hAP hAffSp hTh s.2)
    (B.isScalar_portion_of_mem_kernel hAP hAffSp hTh t.2)
    (B.o_ne_diunit hAP)
    (mem_portion_self hAffSp ⟨B.o_ne_diunit hAP, s.1.2⟩)
    (mem_portion_self hAffSp ⟨B.o_ne_diunit hAP, t.1.2⟩)
    hsum
  exact hadd.1.symm

/-- Theorem 32.7.6: `Ker(Δ)` is a `DivisionRing` (corps) for any Thalesian based affine plane. -/
@[instance_reducible]
noncomputable def AffineBase.kernelDivisionRing (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    DivisionRing (B.toTernar hAP).Kernel :=
  let M := B.toTernar hAP
  let h3 := B.exists_third_diag_k hAP
  let hTr : M.IsTranslation :=
    ((B.isTranslationLiner_ternar_tfae hAP).out 1 3).mp
      ((isThalesian_iff_isTranslationLiner hAP.isLong_three hAP.isAffine hAP.isRegular).mp hTh)
  letI : DivisionRing (Scalar X) := thalesianScalarDivisionRing hAffSp hTh
  let F := B.kernelEquivScalarFun hAP hAffSp hTh
  letI : Zero M.Kernel := ⟨⟨M.zero, M.zero_mem_kernel⟩⟩
  letI : One M.Kernel := ⟨⟨M.one, M.one_mem_kernel⟩⟩
  letI : Add M.Kernel := ⟨fun a b =>
    ⟨M.plus a.1 b.1, M.kernel_add_mem_of_isTranslation h3 hTr a.2 b.2⟩⟩
  letI : Mul M.Kernel := ⟨fun a b => ⟨M.dot a.1 b.1, M.kernel_mul_mem a.2 b.2⟩⟩
  letI : Neg M.Kernel := ⟨fun a => F.symm (-(F a))⟩
  letI : Inv M.Kernel := ⟨fun a => F.symm (F a)⁻¹⟩
  have hF0 : F 0 = 0 := Subtype.ext (zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)).symm
  have hF1 : F 1 = 1 := Subtype.ext (oneScalar_eq_portion hAffSp (B.o_ne_diunit hAP)).symm
  have hFmul : ∀ a b : M.Kernel, F (a * b) = F a * F b :=
    fun a b => Subtype.ext (B.kernelEquivScalarFun_mul hAP hAffSp hTh a b)
  have hFadd : ∀ a b : M.Kernel, F (a + b) = F a + F b :=
    fun a b => Subtype.ext (B.kernelEquivScalarFun_add hAP hAffSp hTh a b)
  have hFneg : ∀ a : M.Kernel, F (-a) = -(F a) := fun a => F.apply_symm_apply _
  have hFinv : ∀ a : M.Kernel, F a⁻¹ = (F a)⁻¹ := fun a => F.apply_symm_apply _
  { nsmul := nsmulRec
    zsmul := zsmulRec
    nnqsmul := _
    qsmul := _
    add_assoc := fun a b c => F.injective (by simp only [hFadd, add_assoc])
    zero_add := fun a => F.injective (by simp only [hFadd, hF0, zero_add])
    add_zero := fun a => F.injective (by simp only [hFadd, hF0, add_zero])
    add_comm := fun a b => F.injective (by simp only [hFadd, add_comm])
    neg_add_cancel := fun a => F.injective (by simp only [hFadd, hFneg, hF0, neg_add_cancel])
    mul_assoc := fun a b c => F.injective (by simp only [hFmul, mul_assoc])
    one_mul := fun a => F.injective (by simp only [hFmul, hF1, one_mul])
    mul_one := fun a => F.injective (by simp only [hFmul, hF1, mul_one])
    left_distrib := fun a b c => F.injective (by simp only [hFmul, hFadd, left_distrib])
    right_distrib := fun a b c => F.injective (by simp only [hFmul, hFadd, right_distrib])
    zero_mul := fun a => F.injective (by simp only [hFmul, hF0, zero_mul])
    mul_zero := fun a => F.injective (by simp only [hFmul, hF0, mul_zero])
    exists_pair_ne := ⟨0, 1, fun h => M.zero_ne_one (congrArg Subtype.val h)⟩
    mul_inv_cancel := fun a ha => F.injective (by
      have hFa : F a ≠ 0 := fun h => ha (F.injective (h.trans hF0.symm))
      simp only [hFmul, hFinv, hF1, mul_inv_cancel₀ hFa])
    inv_zero := F.injective (by simp only [hFinv, hF0, inv_zero]) }

/-- Theorem 32.7.6: Corps isomorphism `Ker(Δ) ≃+* Scalar X` for any Thalesian based affine
plane. -/
noncomputable def AffineBase.kernelRingEquivScalar (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) :
    letI : DivisionRing (B.toTernar hAP).Kernel := B.kernelDivisionRing hAP hAffSp hTh
    letI : DivisionRing (Scalar X) := thalesianScalarDivisionRing hAffSp hTh
    (B.toTernar hAP).Kernel ≃+* Scalar X :=
  letI : DivisionRing (B.toTernar hAP).Kernel := B.kernelDivisionRing hAP hAffSp hTh
  letI : DivisionRing (Scalar X) := thalesianScalarDivisionRing hAffSp hTh
  { toEquiv := B.kernelEquivScalarFun hAP hAffSp hTh
    map_mul' := fun a b => Subtype.ext (B.kernelEquivScalarFun_mul hAP hAffSp hTh a b)
    map_add' := fun a b => Subtype.ext (B.kernelEquivScalarFun_add hAP hAffSp hTh a b) }

/-- Corollary 32.7.7: For a Desarguesian based affine plane `(X, B)`, `Ker(Δ) = Δ`. -/
lemma AffineBase.kernel_eq_univ_of_isDesarguesian (B : AffineBase X) (hAP : IsAffinePlane X)
    (hDes : IsDesarguesian X) :
    (B.toTernar hAP).kernel = Set.univ := by
  have h6 := ((B.isDesarguesian_ternar_tfae hAP).out 1 6).mp hDes
  rcases h6 with ⟨hLin, ⟨hLD, _⟩, ⟨_, hAD⟩⟩
  ext s
  simp only [Set.mem_univ, iff_true]
  rw [(B.toTernar hAP).mem_kernel_iff_of_isLinear hLin]
  exact ⟨fun x y => (hAD s x y).symm, fun x y => hLD s x y⟩

/-- Corollary 32.7.8: For a Thalesian based affine plane `(X, B)` and `p ∈ X` with coordinates
`(x, y) ∈ Ker(Δ)²`, `vec B.o p = (portion o x e) · vec o u + (portion o y e) · vec o w`. -/
theorem AffineBase.vec_eq_scalarVecMul_add (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTh : IsThalesian X) (p : X)
    (hx : B.coordX hAP p ∈ (B.toTernar hAP).kernel)
    (hy : B.coordY hAP p ∈ (B.toTernar hAP).kernel) :
    vec B.o p =
      vecAdd (scalarVecMul (portion B.o (B.coordX hAP p).1 (B.diunit hAP)) (vec B.o B.u))
        (scalarVecMul (portion B.o (B.coordY hAP p).1 (B.diunit hAP)) (vec B.o B.w)) := by
  set x := B.coordX hAP p
  set y := B.coordY hAP p
  set a := (B.coordChart hAP).symm (x, B.oDiag hAP)
  set b := (B.coordChart hAP).symm (B.oDiag hAP, y)
  have hsc_x := B.isScalar_portion_of_mem_kernel hAP hAffSp hTh hx
  have hsc_y := B.isScalar_portion_of_mem_kernel hAP hAffSp hTh hy
  have ha_ou : a ∈ line B.o B.u := by
    have hmem : B.coordChart hAP a ∈ B.coordChart hAP '' line B.o B.u := by
      rw [B.coordChart_image_horizAxis hAP]
      exact congrArg Prod.snd ((B.coordChart hAP).apply_symm_apply (x, B.oDiag hAP))
    rcases hmem with ⟨q, hq, hqa⟩
    exact (B.coordChart hAP).injective hqa ▸ hq
  have hb_ow : b ∈ line B.o B.w := by
    have hmem : B.coordChart hAP b ∈ B.coordChart hAP '' line B.o B.w := by
      rw [B.coordChart_image_vertAxis hAP]
      exact congrArg Prod.fst ((B.coordChart hAP).apply_symm_apply (B.oDiag hAP, y))
    rcases hmem with ⟨q, hq, hqb⟩
    exact (B.coordChart hAP).injective hqb ▸ hq
  have hmem_a : (B.o, a, B.u) ∈ portion B.o x.1 (B.diunit hAP) := by
    by_cases hx0 : x = B.oDiag hAP
    · have hao : a = B.o := (B.coordChart hAP).injective (by
        rw [(B.coordChart hAP).apply_symm_apply, hx0, B.coordChart_o hAP])
      rw [hao, hx0]
      change (B.o, B.o, B.u) ∈ portion B.o B.o (B.diunit hAP)
      rw [← zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)]
      exact ⟨rfl, B.isTriangle.ne_ab.symm⟩
    · refine ⟨⟨B.isTriangle.ne_ab.symm, ha_ou⟩, ?_⟩
      rw [affEquiv_iff_affChain hAffSp ⟨B.isTriangle.ne_ab.symm, ha_ou⟩
        ⟨B.o_ne_diunit hAP, x.2⟩]
      refine ⟨1, fun _ => B.o, fun i => if i = 0 then a else x.1,
        fun i => if i = 0 then B.u else B.diunit hAP, fun _ => line B.o B.w,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i hi
        interval_cases i
        · exact ⟨B.isTriangle.ne_ab.symm, ha_ou⟩
        · exact ⟨B.o_ne_diunit hAP, x.2⟩
      · intro i hi0 hi1
        have hi : i = 1 := le_antisymm hi1 hi0
        subst hi
        refine ⟨B.isLine_vertAxis, isSubparallel_of_subset
          (by rw [line_self]; exact Set.singleton_subset_iff.mpr (refl_left B.o B.w)), ?_, ?_, ?_⟩
        · have hspec := (B.fromCoord_spec hAP (x, B.oDiag hAP)).1
          have hax : a ≠ x.1 := fun h => hx0 (by
            have h1 := (B.coordChart hAP).apply_symm_apply (x, B.oDiag hAP)
            have h2 := B.coordChart_diag hAP x
            exact (congrArg Prod.snd h2).symm.trans
              ((congrArg (fun q => (B.coordChart hAP q).2) h.symm).trans (congrArg Prod.snd h1)))
          change IsSubparallel (line (B.fromCoord hAP (x, B.oDiag hAP)) x.1) (line B.o B.w)
          rw [(B.vertLine_spec hAP x.1).1.line_eq hspec (B.vertLine_spec hAP x.1).2.1 hax]
          exact (B.vertLine_spec hAP x.1).2.2.1
        · exact (isParallel_symm (B.isParallelogram_diunit hAP).2.2.1).1
        · exact fun h => B.not_isParallel_diag_horizAxis hAP (h ▸ isParallel_refl _)
  have hmem_b : (B.o, b, B.w) ∈ portion B.o y.1 (B.diunit hAP) := by
    by_cases hy0 : y = B.oDiag hAP
    · have hbo : b = B.o := (B.coordChart hAP).injective (by
        rw [(B.coordChart hAP).apply_symm_apply, hy0, B.coordChart_o hAP])
      rw [hbo, hy0]
      change (B.o, B.o, B.w) ∈ portion B.o B.o (B.diunit hAP)
      rw [← zeroScalar_eq_portion hAffSp (B.o_ne_diunit hAP)]
      exact ⟨rfl, B.isTriangle.ne_bc⟩
    · refine ⟨⟨B.isTriangle.ne_bc, hb_ow⟩, ?_⟩
      rw [affEquiv_iff_affChain hAffSp ⟨B.isTriangle.ne_bc, hb_ow⟩
        ⟨B.o_ne_diunit hAP, y.2⟩]
      refine ⟨1, fun _ => B.o, fun i => if i = 0 then b else y.1,
        fun i => if i = 0 then B.w else B.diunit hAP, fun _ => line B.o B.u,
        rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · intro i hi
        interval_cases i
        · exact ⟨B.isTriangle.ne_bc, hb_ow⟩
        · exact ⟨B.o_ne_diunit hAP, y.2⟩
      · intro i hi0 hi1
        have hi : i = 1 := le_antisymm hi1 hi0
        subst hi
        refine ⟨B.isLine_horizAxis, isSubparallel_of_subset
          (by rw [line_self]; exact Set.singleton_subset_iff.mpr (refl_left B.o B.u)), ?_, ?_, ?_⟩
        · have hspec := (B.fromCoord_spec hAP (B.oDiag hAP, y)).2
          have hby : b ≠ y.1 := fun h => hy0 (by
            have h1 := (B.coordChart hAP).apply_symm_apply (B.oDiag hAP, y)
            have h2 := B.coordChart_diag hAP y
            exact (congrArg Prod.fst h2).symm.trans
              ((congrArg (fun q => (B.coordChart hAP q).1) h.symm).trans (congrArg Prod.fst h1)))
          change IsSubparallel (line (B.fromCoord hAP (B.oDiag hAP, y)) y.1) (line B.o B.u)
          rw [(B.horizLine_spec hAP y.1).1.line_eq hspec (B.horizLine_spec hAP y.1).2.1 hby]
          exact (B.horizLine_spec hAP y.1).2.2.1
        · rw [line_comm B.o B.u]
          exact (isParallel_symm (B.isParallelogram_diunit hAP).1).1
        · exact fun h => B.not_isParallel_diag_vertAxis hAP (h ▸ isParallel_refl _)
  rw [scalarVecMul_vec hAffSp hsc_x (Or.inr hmem_a),
    scalarVecMul_vec hAffSp hsc_y (Or.inr hmem_b)]
  have hall := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
  have hvec_ob_ap : vec B.o b = vec a p := by
    by_cases hx0 : x = B.oDiag hAP
    · have hao : a = B.o := (B.coordChart hAP).injective (by
        rw [(B.coordChart hAP).apply_symm_apply, hx0, B.coordChart_o hAP])
      have hbp : b = p := (B.coordChart hAP).injective (by
        rw [(B.coordChart hAP).apply_symm_apply]; exact Prod.ext hx0.symm rfl)
      rw [hao, hbp]
    by_cases hy0 : y = B.oDiag hAP
    · have hbo : b = B.o := (B.coordChart hAP).injective (by
        rw [(B.coordChart hAP).apply_symm_apply, hy0, B.coordChart_o hAP])
      have hap : a = p := (B.coordChart hAP).injective (by
        rw [(B.coordChart hAP).apply_symm_apply]; exact Prod.ext rfl hy0.symm)
      rw [hbo, hap]
      exact (zeroVec_eq_vec hAffSp B.o).symm.trans (zeroVec_eq_vec hAffSp p)
    have hoa : B.o ≠ a := fun h => hx0 (by
      have h1 := (B.coordChart hAP).apply_symm_apply (x, B.oDiag hAP)
      have h2 := B.coordChart_o hAP
      exact (congrArg Prod.fst h1).symm.trans
        ((congrArg (fun q => (B.coordChart hAP q).1) h.symm).trans (congrArg Prod.fst h2)))
    have hob : B.o ≠ b := fun h => hy0 (by
      have h1 := (B.coordChart hAP).apply_symm_apply (B.oDiag hAP, y)
      have h2 := B.coordChart_o hAP
      exact (congrArg Prod.snd h1).symm.trans
        ((congrArg (fun q => (B.coordChart hAP q).2) h.symm).trans (congrArg Prod.snd h2)))
    have hbp : b ≠ p := fun h => hx0 (by
      have h1 := (B.coordChart hAP).apply_symm_apply (B.oDiag hAP, y)
      exact (congrArg (fun q => (B.coordChart hAP q).1) h.symm).trans (congrArg Prod.fst h1))
    have hap : a ≠ p := fun h => hy0 (by
      have h1 := (B.coordChart hAP).apply_symm_apply (x, B.oDiag hAP)
      exact (congrArg (fun q => (B.coordChart hAP q).2) h.symm).trans (congrArg Prod.snd h1))
    have hpar_oa_bp : IsParallel (line B.o a) (line b p) := by
      have h1 : line B.o a = line B.o B.u :=
        B.isLine_horizAxis.line_eq (refl_left B.o B.u) ha_ou hoa
      have h2 : line b p = B.horizLine hAP y.1 := by
        have hp_h : p ∈ B.horizLine hAP y.1 := by rw [B.horizLine_eq_setOf_snd hAP]; rfl
        exact (B.horizLine_spec hAP y.1).1.line_eq
          (B.fromCoord_spec hAP (B.oDiag hAP, y)).2 hp_h hbp
      rw [h1, h2]
      exact isParallel_symm (B.horizLine_spec hAP y.1).2.2
    have hdisj_ob_ap : line B.o b ∩ line a p = ∅ := by
      have h1 : line B.o b = line B.o B.w := B.isLine_vertAxis.line_eq (refl_left B.o B.w) hb_ow hob
      have h2 : line a p = B.vertLine hAP x.1 := by
        have hp_v : p ∈ B.vertLine hAP x.1 := by rw [B.vertLine_eq_setOf_fst hAP]; rfl
        exact (B.vertLine_spec hAP x.1).1.line_eq (B.fromCoord_spec hAP (x, B.oDiag hAP)).1 hp_v hap
      rw [h1, h2]
      exact ((hAP.isParallel_iff B.isLine_vertAxis (B.vertLine_spec hAP x.1).1).mp
        (isParallel_symm (B.vertLine_spec hAP x.1).2.2)).resolve_left (fun h => by
        have ha_v : a ∈ line B.o B.w := h ▸ (B.fromCoord_spec hAP (x, B.oDiag hAP)).1
        have hmem : B.coordChart hAP a ∈ B.coordChart hAP '' line B.o B.w := ⟨a, ha_v, rfl⟩
        rw [B.coordChart_image_vertAxis hAP, (B.coordChart hAP).apply_symm_apply] at hmem
        exact hx0 hmem)
    exact vec_eq_of_isParallel_of_disjoint hAffSp hpar_oa_bp hdisj_ob_ap
  rw [hvec_ob_ap, vecAdd_vec hAffSp (hall _ ⟨B.o, a, rfl⟩) (hall _ ⟨a, p, rfl⟩)]

/-- Theorem 32.7.9: An affine plane `X` with base `B` is Pappian iff its ternar is linear and
its biloop is a field. -/
theorem AffineBase.isPappian_iff_ternar_isField (B : AffineBase X) (hAP : IsAffinePlane X) :
    IsPappian X ↔ (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsField := by
  have hAffSp : IsAffineSpace X :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  set M := B.toTernar hAP
  rw [isPappian_iff_isDesarguesian_and_scalar_comm hAffSp]
  constructor
  · rintro ⟨hDes, hCommSc⟩
    have hTh : IsThalesian X := isThalesian_of_isDesarguesian_isProclus hDes hAP.isProclus
    have h6 := ((B.isDesarguesian_ternar_tfae hAP).out 1 6).mp hDes
    rcases h6 with ⟨hLin, hDist, hAssoc⟩
    have hKer : M.kernel = Set.univ := B.kernel_eq_univ_of_isDesarguesian hAP hDes
    have hTrL : IsTranslationLiner X :=
      (isThalesian_iff_isTranslationLiner hAP.isLong_three hAP.isAffine hAP.isRegular).mp hTh
    have hCP : M.IsCommPlus := B.isCommPlus_of_isTranslationLiner hAP hAffSp hTrL
    have hCD : M.IsCommDot := by
      intro x y
      let F := B.kernelEquivScalarFun hAP hAffSp hTh
      have hx : x ∈ M.kernel := hKer ▸ Set.mem_univ x
      have hy : y ∈ M.kernel := hKer ▸ Set.mem_univ y
      have h1 := B.kernelEquivScalarFun_mul hAP hAffSp hTh ⟨x, hx⟩ ⟨y, hy⟩
      have h2 := B.kernelEquivScalarFun_mul hAP hAffSp hTh ⟨y, hy⟩ ⟨x, hx⟩
      have h3 := hCommSc (F ⟨x, hx⟩).1 (F ⟨y, hy⟩).1 (F ⟨x, hx⟩).2 (F ⟨y, hy⟩).2
      have hEq : F ⟨M.dot x y, M.kernel_mul_mem hx hy⟩ = F ⟨M.dot y x, M.kernel_mul_mem hy hx⟩ :=
        Subtype.ext (h1.trans (h3.trans h2.symm))
      exact congrArg Subtype.val (F.injective hEq)
    exact ⟨hLin, ⟨hCP, hCD⟩, hDist, hAssoc⟩
  · rintro ⟨hLin, ⟨_, hCD⟩, hDist, hAssoc⟩
    have hDes : IsDesarguesian X :=
      ((B.isDesarguesian_ternar_tfae hAP).out 6 1).mp (And.intro hLin (And.intro hDist hAssoc))
    have hTh : IsThalesian X := isThalesian_of_isDesarguesian_isProclus hDes hAP.isProclus
    refine ⟨hDes, fun α β hα hβ => ?_⟩
    let F := B.kernelEquivScalarFun hAP hAffSp hTh
    set a := F.symm ⟨α, hα⟩
    set b := F.symm ⟨β, hβ⟩
    have hα_eq : α = (F a).1 := (congrArg Subtype.val (F.apply_symm_apply ⟨α, hα⟩)).symm
    have hβ_eq : β = (F b).1 := (congrArg Subtype.val (F.apply_symm_apply ⟨β, hβ⟩)).symm
    rw [hα_eq, hβ_eq, ← B.kernelEquivScalarFun_mul hAP hAffSp hTh a b,
      ← B.kernelEquivScalarFun_mul hAP hAffSp hTh b a]
    have hdot : M.dot a.1 b.1 = M.dot b.1 a.1 := hCD a.1 b.1
    have hsub : (⟨M.dot a.1 b.1, M.kernel_mul_mem a.2 b.2⟩ : M.Kernel) =
        ⟨M.dot b.1 a.1, M.kernel_mul_mem b.2 a.2⟩ := Subtype.ext (hCD a.1 b.1)
    exact congrArg (fun x => (B.kernelEquivScalarFun hAP hAffSp hTh x).1) hsub

/-- Helper: `Subtype.val : P → X` is a flat function when `P` is a flat. -/
private lemma isFlatFun_val_of_isFlat {P : Set X} (hP : IsFlat P) :
    IsFlatFun (Subtype.val : P → X) := by
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ z hz
    rw [← val_image_line_of_isFlat hP a b] at hz
    rcases hz with ⟨c, hc, rfl⟩
    exact ⟨c, hA a ha b hb hc, rfl⟩
  · intro a ha b hb z hz
    exact hB a.1 ha b.1 hb hz

/-- Helper: lifting `AffEquiv` from a flat affine plane `P` to an ambient affine space `X`. -/
private lemma affEquiv_val_of_isFlat (hAffSp : IsAffineSpace X) {P : Set X} (hP : IsFlat P)
    (hAffSp_P : IsAffineSpace P) {a b c x y z : P}
    (habc : IsLineTriple a b c) (hxyz : IsLineTriple x y z)
    (haff : AffEquiv a b c x y z) :
    AffEquiv a.1 b.1 c.1 x.1 y.1 z.1 := by
  have hflat := isFlatFun_val_of_isFlat hP
  have hlt : ∀ p q r : P, IsLineTriple p q r → IsLineTriple p.1 q.1 r.1 := fun p q r h =>
    ⟨fun heq => h.1 (Subtype.ext heq), h.2⟩
  rw [affEquiv_iff_affChain hAffSp_P habc hxyz] at haff
  rw [affEquiv_iff_affChain hAffSp (hlt a b c habc) (hlt x y z hxyz)]
  rcases haff with ⟨n, px, py, pz, Λ, hx0, hy0, hz0, hxn, hyn, hzn, htri, hstep⟩
  refine ⟨n, fun i => (px i).1, fun i => (py i).1, fun i => (pz i).1,
    fun i => Subtype.val '' Λ i, congrArg Subtype.val hx0, congrArg Subtype.val hy0,
    congrArg Subtype.val hz0, congrArg Subtype.val hxn, congrArg Subtype.val hyn,
    congrArg Subtype.val hzn, fun i hi => hlt _ _ _ (htri i hi), fun i hi0 hin => ?_⟩
  obtain ⟨hΛ, hxsub, hysub, hzsub, hne⟩ := hstep i hi0 hin
  rcases hΛ with ⟨p₁, p₂, hpne, hΛ_eq⟩
  refine ⟨⟨p₁.1, p₂.1, fun h => hpne (Subtype.ext h),
    (congrArg (Subtype.val '' ·) hΛ_eq).trans (val_image_line_of_isFlat hP p₁ p₂)⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [← val_image_line_of_isFlat hP]; exact hflat.isSubparallel_image hxsub
  · rw [← val_image_line_of_isFlat hP]; exact hflat.isSubparallel_image hysub
  · rw [← val_image_line_of_isFlat hP]; exact hflat.isSubparallel_image hzsub
  · intro heq
    apply hne
    rw [← val_image_line_of_isFlat hP, ← val_image_line_of_isFlat hP] at heq
    exact Set.image_injective.mpr Subtype.val_injective heq

/-- Helper: lifting `TraEquiv` from a flat affine plane `P` to an ambient affine space `X`. -/
private lemma traEquiv_val_of_isFlat (hAffSp : IsAffineSpace X) {P : Set X} (hP : IsFlat P)
    (hAffSp_P : IsAffineSpace P) {a b u v : P} (htra : TraEquiv a b u v) :
    TraEquiv a.1 b.1 u.1 v.1 := by
  have hflat := isFlatFun_val_of_isFlat hP
  rw [traEquiv_iff_traChain hAffSp_P] at htra
  rw [traEquiv_iff_traChain hAffSp]
  rcases htra with ⟨n, px, py, hx0, hy0, hxn, hyn, hstep⟩
  refine ⟨n, fun i => (px i).1, fun i => (py i).1,
    congrArg Subtype.val hx0, congrArg Subtype.val hy0,
    congrArg Subtype.val hxn, congrArg Subtype.val hyn, fun i hi0 hin => ?_⟩
  obtain ⟨hpar, hdisj⟩ := hstep i hi0 hin
  refine ⟨?_, ?_⟩
  · rw [← val_image_line_of_isFlat hP, ← val_image_line_of_isFlat hP]
    exact hflat.isParallel_image hpar
  · rw [← val_image_line_of_isFlat hP, ← val_image_line_of_isFlat hP,
      ← Set.image_inter Subtype.val_injective, hdisj, Set.image_empty]

/-- Theorem 32.7.10: Every ternar of a Desarguesian affine space `X` is isomorphic to the
linear ternar of its scalar corps `Scalar X`. -/
noncomputable def IsPlayfairTriangle.ternarEquivScalarCorps
    (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {u o w : X} (h : IsPlayfairTriangle u o w) :
    let hProclus : IsProclus X :=
      ((proclus_tfae (X := X)).out 1 2).mpr
        (And.intro (isProaffine_of_isAffine hAffSp.2.1)
          (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hAffSp.2.2.1 3)))
    letI : DivisionRing (Scalar X) :=
      thalesianScalarDivisionRing hAffSp
        (isThalesian_of_isDesarguesian_isProclus hDes hProclus)
    TernarEquiv h.toTernar (Ternar.ofDivisionRing (K := Scalar X)) := by
  have hProclus : IsProclus X :=
    ((proclus_tfae (X := X)).out 1 2).mpr
      (And.intro (isProaffine_of_isAffine hAffSp.2.1)
        (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hAffSp.2.2.1 3)))
  have hThX : IsThalesian X := isThalesian_of_isDesarguesian_isProclus hDes hProclus
  letI : DivisionRing (Scalar X) := thalesianScalarDivisionRing hAffSp hThX
  let P := flatHull ({u, o, w} : Set X)
  have hP_flat : IsFlat P := isFlat_flatHull _
  have hAP_P : IsAffinePlane P := h.isAffinePlane
  have hAffSp_P : IsAffineSpace P :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP_P.isPlayfair hAP_P.isPlaneLiner
  have hEx : HasExchange X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hAffSp.2.2.1).1).2
  have hP_plane : IsPlane P :=
    ⟨hP_flat,
      (rank_univ_subliner_of_isFlat hP_flat (hasKExchange_of_hasExchange hEx _)).symm.trans
        hAP_P.isPlaneLiner⟩
  have hDes_P : IsDesarguesian P :=
    (isDesarguesian_iff_forall_threeLong_plane_of_isProclus hProclus).mp hDes P hP_plane hAffSp_P.1
  have hTh_P : IsThalesian P := isThalesian_of_isDesarguesian_isProclus hDes_P hAP_P.isProclus
  let B := h.toAffineBase
  have hKer : h.toTernar.kernel = Set.univ := B.kernel_eq_univ_of_isDesarguesian hAP_P hDes_P
  have h6 := ((B.isDesarguesian_ternar_tfae hAP_P).out 1 6).mp hDes_P
  have hLin : h.toTernar.IsLinear := h6.1
  have hL : ∀ x a b, h.toTernar.T x a b = h.toTernar.plus (h.toTernar.dot x a) b :=
    (h.toTernar.isLinear_tfae.out 1 2).mp hLin
  let oX : X := B.o.1
  let eX : X := (B.diunit hAP_P).1
  have hoeX : oX ≠ eX := fun heq => B.o_ne_diunit hAP_P (Subtype.ext heq)
  have hF_isScalar : ∀ s : B.diag hAP_P, IsScalar (portion oX s.1.1 eX) := fun s =>
    ⟨oX, s.1.1, eX,
      (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes oX s.1.1 eX ⟨hoeX, s.2⟩, rfl⟩
  let toScX : B.diag hAP_P → Scalar X := fun s => ⟨portion oX s.1.1 eX, hF_isScalar s⟩
  have hbij : Function.Bijective toScX := by
    constructor
    · intro s₁ s₂ heq
      have h1 : portion oX s₁.1.1 eX = portion oX s₂.1.1 eX := congrArg Subtype.val heq
      have hmem : (oX, s₁.1.1, eX) ∈ portion oX s₂.1.1 eX :=
        h1 ▸ mem_portion_self hAffSp ⟨hoeX, s₁.2⟩
      have huniq := (hF_isScalar s₂).existsUnique_mem hoeX
      exact Subtype.ext (Subtype.ext
        (huniq.unique hmem (mem_portion_self hAffSp ⟨hoeX, s₂.2⟩)))
    · intro σ
      obtain ⟨y, hy, _⟩ := σ.2.existsUnique_mem hoeX
      have hy_line : y ∈ line oX eX := (σ.2.isPortion.isLineTriple_of_mem hy).2
      have hy_P : y ∈ P := hP_flat B.o.1 B.o.2 (B.diunit hAP_P).1 (B.diunit hAP_P).2 hy_line
      have hy_diag : (⟨y, hy_P⟩ : P) ∈ B.diag hAP_P := hy_line
      refine ⟨⟨⟨y, hy_P⟩, hy_diag⟩, Subtype.ext (σ.2.isPortion.portion_eq_of_mem hAffSp hy)⟩
  have hmap_mul : ∀ s t : B.diag hAP_P, toScX (h.toTernar.dot s t) = toScX s * toScX t := by
    intro s t
    apply Subtype.ext
    change portion oX (h.toTernar.dot s t).1.1 eX =
      portionMul (portion oX s.1.1 eX) (portion oX t.1.1 eX)
    by_cases ht0 : t = h.toTernar.zero
    · have h0 : h.toTernar.dot s t = h.toTernar.zero :=
      by rw [ht0, Ternar.dot, h.toTernar.t1_zero_right]
      rw [h0, ht0]
      change portion oX oX eX = portionMul (portion oX s.1.1 eX) (portion oX oX eX)
      rw [← zeroScalar_eq_portion hAffSp hoeX, portionMul_zeroScalar]
    · have hmul_P := B.kernelEquivScalarFun_mul hAP_P hAffSp_P hTh_P
        ⟨s, hKer ▸ Set.mem_univ s⟩ ⟨t, hKer ▸ Set.mem_univ t⟩
      have hsc_t_P := B.isScalar_portion_of_mem_kernel hAP_P hAffSp_P hTh_P
        (hKer ▸ Set.mem_univ t)
      have hne_t_P : portion B.o t.1 (B.diunit hAP_P) ≠ zeroScalar P := by
        intro heq
        rw [portion_eq_zeroScalar_iff hAffSp_P ⟨B.o_ne_diunit hAP_P, t.2⟩] at heq
        exact ht0 (Subtype.ext heq)
      have hmem_P : (B.o, (h.toTernar.dot s t).1, B.diunit hAP_P) ∈
          portionMul (portion B.o s.1 (B.diunit hAP_P)) (portion B.o t.1 (B.diunit hAP_P)) :=
        hmul_P ▸ mem_portion_self hAffSp_P ⟨B.o_ne_diunit hAP_P, (h.toTernar.dot s t).2⟩
      simp only [portionMul] at hmem_P
      rw [ite_eq_right hne_t_P] at hmem_P
      rcases hmem_P with ⟨y, h1, h2⟩
      have h1X : (oX, (h.toTernar.dot s t).1.1, y.1) ∈ portion oX s.1.1 eX :=
        ⟨⟨fun heq => h1.1.1 (Subtype.ext heq), h1.1.2⟩,
          affEquiv_val_of_isFlat hAffSp hP_flat hAffSp_P h1.1 ⟨B.o_ne_diunit hAP_P, s.2⟩ h1.2⟩
      have h2X : (oX, y.1, eX) ∈ portion oX t.1.1 eX :=
        ⟨⟨hoeX, h2.1.2⟩,
          affEquiv_val_of_isFlat hAffSp hP_flat hAffSp_P h2.1 ⟨B.o_ne_diunit hAP_P, t.2⟩ h2.2⟩
      exact (portionMul_eq_portion hAffSp (hF_isScalar s).isPortion (hF_isScalar t).isPortion
        (Or.inl (hF_isScalar s)) h1X h2X).symm
  have hmap_add : ∀ s t : B.diag hAP_P, toScX (h.toTernar.plus s t) = toScX s + toScX t := by
    intro s t
    apply Subtype.ext
    change portion oX (h.toTernar.plus s t).1.1 eX =
      thalesianScalarAdd (portion oX s.1.1 eX) (portion oX t.1.1 eX)
    have hvec_P : vec B.o s.1 = vec t.1 (h.toTernar.plus s t).1 :=
      B.vec_eq_of_plus_eq hAP_P hAffSp_P rfl
    have htra_P : TraEquiv B.o s.1 t.1 (h.toTernar.plus s t).1 :=
      (vec_eq_vec_iff hAffSp_P B.o s.1 t.1 (h.toTernar.plus s t).1).mp hvec_P
    have hvec_X : vec oX s.1.1 = vec t.1.1 (h.toTernar.plus s t).1.1 :=
      (vec_eq_vec_iff hAffSp oX s.1.1 t.1.1 (h.toTernar.plus s t).1.1).mpr
        (traEquiv_val_of_isFlat hAffSp hP_flat hAffSp_P htra_P)
    have hallX := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hThX
    have hsum : vecAdd (vec oX s.1.1) (vec oX t.1.1) = vec oX (h.toTernar.plus s t).1.1 := by
      rw [vecAdd_comm_of_isThalesian hAffSp hThX ⟨oX, s.1.1, rfl⟩ ⟨oX, t.1.1, rfl⟩,
        hvec_X, vecAdd_vec hAffSp (hallX _ ⟨oX, t.1.1, rfl⟩)
          (hallX _ ⟨t.1.1, (h.toTernar.plus s t).1.1, rfl⟩)]
    exact (thalesianScalarAdd_eq_portion hAffSp hThX (hF_isScalar s) (hF_isScalar t) hoeX
      (mem_portion_self hAffSp ⟨hoeX, s.2⟩) (mem_portion_self hAffSp ⟨hoeX, t.2⟩) hsum).1.symm
  exact
    { toEquiv := Equiv.ofBijective toScX hbij
      map_T := fun x a b => by
        change toScX (h.toTernar.T x a b) = toScX x * toScX a + toScX b
        rw [hL x a b, hmap_add, hmap_mul] }

end ThalesianKernel

end Liner
