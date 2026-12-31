import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.BasedPlanes.Shears
import LeanGeom.Liner.BasedPlanes.Scales
import LeanGeom.Liner.Automorphisms.Dilations
import LeanGeom.Liner.Automorphisms.TranslationLiners
import LeanGeom.Liner.Scalars.Homotheties
import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Operations

/-!
# Central Homotheties in Based Affine Planes (Section 32.6)

Formalizes Definitions 32.6.1, 32.6.3–32.6.4, 32.6.8, Propositions 32.6.2, 32.6.6,
and Theorems 32.6.5, 32.6.7, 32.6.9–32.6.10.
-/

namespace Liner

universe u

/-! ### Definitions 32.6.1, 32.6.3, 32.6.8 -/

section HomothetyDefs

variable {X : Type u} [Liner X]

/-- Definition 32.6.1: A central homothety of a based affine plane `(X, B)` is a dilation
fixing the origin `B.o`. -/
def AffineBase.IsCentralHomothety (B : AffineBase X) (A : LinerEquiv X X) : Prop :=
  IsDilation A ∧ A B.o = B.o

/-- Definition 32.6.3: A based affine plane `(X, B)` is homocentral if for every
`x ∈ B.diag hAP \ {B.o}`, there is a central homothety mapping `B.diunit hAP` to `x`. -/
def AffineBase.IsHomocentral (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=
  ∀ x ∈ B.diag hAP, x ≠ B.o →
    ∃ A : LinerEquiv X X, B.IsCentralHomothety A ∧ A (B.diunit hAP) = x

/-- Definition 32.6.8: A point `c` of an affine plane is central if for every `x ≠ c` and
`y ∈ line c x \ {c}`, there exists a dilation fixing `c` and mapping `x` to `y`. -/
def IsCentralPoint (c : X) : Prop :=
  ∀ x : X, x ≠ c → ∀ y ∈ line c x, y ≠ c →
    ∃ H : LinerEquiv X X, IsDilation H ∧ H c = c ∧ H x = y

/-- Remark after Definition 32.6.8: `X` is a dilation liner iff every point is central. -/
theorem isDilationLiner_iff_forall_isCentralPoint :
    IsDilationLiner X ↔ ∀ c : X, IsCentralPoint c := by
  constructor
  · intro hD c x hxc y hy hyc
    by_cases hxy : x = y
    · subst hxy; exact ⟨1, isDilation_one, rfl, rfl⟩
    · exact hD c x y hxc.symm hyc.symm hxy hy
  · intro hC o x y hox hoy _ hy
    exact hC o x hox.symm y hy hoy.symm

/-- Remark after Definition 32.6.8: `(X, B)` is homocentral iff `B.o` is a central point. -/
theorem AffineBase.isHomocentral_iff_isCentralPoint_o (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsHomocentral hAP ↔ IsCentralPoint B.o := by
  constructor
  · intro hH x hxo y hy hyo
    have hPA := isProaffine_of_isAffine hAP.isAffine
    by_cases hxd : x ∈ B.diag hAP
    · have hyd : y ∈ B.diag hAP := by
        rw [(B.isLine_diag hAP).line_eq (B.o_mem_diag hAP) hxd hxo.symm] at hy
        exact hy
      obtain ⟨H₁, ⟨hD₁, h1o⟩, h1e⟩ := hH x hxd hxo
      obtain ⟨H₂, ⟨hD₂, h2o⟩, h2e⟩ := hH y hyd hyo
      refine ⟨H₂ * H₁⁻¹, hD₂.mul hPA hAP.isRegular hD₁.inv, ?_, ?_⟩
      · change H₂ (H₁.symm B.o) = B.o
        have h1' : H₁.symm B.o = B.o := H₁.injective ((H₁.apply_symm_apply B.o).trans h1o.symm)
        rw [h1', h2o]
      · change H₂ (H₁.symm x) = y
        have h1' : H₁.symm x = B.diunit hAP :=
          H₁.injective ((H₁.apply_symm_apply x).trans h1e.symm)
        rw [h1', h2e]
    · set e := B.diunit hAP
      have hxe : x ≠ e := fun h => hxd (h ▸ B.diunit_mem_diag hAP)
      have hLxe : IsLine (line x e) := ⟨x, e, hxe, rfl⟩
      have hLox : IsLine (line B.o x) := ⟨B.o, x, hxo.symm, rfl⟩
      have hnp_xe_diag : ¬ IsParallel (line x e) (B.diag hAP) := fun hp => by
        have heq := ((hAP.isParallel_iff hLxe (B.isLine_diag hAP)).mp hp).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right x e) (B.diunit_mem_diag hAP))
        exact hxd (heq ▸ refl_left x e)
      have hpar_spec := parallelThrough_spec hAP hLxe y
      have hnp_L'_diag : ¬ IsParallel (parallelThrough hAP hLxe y) (B.diag hAP) := fun hp =>
        hnp_xe_diag (hAP.isParallel_trans hLxe hpar_spec.1 (B.isLine_diag hAP)
          (isParallel_symm hpar_spec.2.2) hp)
      obtain ⟨e', he'_L', he'_diag⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hpar_spec.1 (B.isLine_diag hAP)
          hnp_L'_diag).exists
      have he'o : e' ≠ B.o := by
        intro h; subst h
        have hL'_eq : parallelThrough hAP hLxe y = line B.o x :=
          (hpar_spec.1.line_eq he'_L' hpar_spec.2.1 hyo.symm).symm.trans
            (hLox.line_eq (refl_left B.o x) hy hyo.symm)
        have hpar_ox_xe : IsParallel (line B.o x) (line x e) := hL'_eq ▸ hpar_spec.2.2
        have heq := ((hAP.isParallel_iff hLox hLxe).mp hpar_ox_xe).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right B.o x) (refl_left x e))
        have he_ox : e ∈ line B.o x := heq ▸ refl_right x e
        have hdiag_eq : line B.o x = B.diag hAP :=
          (hLox.line_eq (refl_left B.o x) he_ox (B.o_ne_diunit hAP)).symm
        exact hxd (hdiag_eq ▸ refl_right B.o x)
      obtain ⟨H, ⟨hD, hHo⟩, hHe⟩ := hH e' he'_diag he'o
      have hH_ox : H '' line B.o x = line B.o x :=
        ((hAP.isParallel_iff ((H.isLine_image_iff _).mpr hLox) hLox).mp (hD _ hLox)).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp ⟨B.o, refl_left B.o x, hHo⟩
            (refl_left B.o x))
      have hHx_ox : H x ∈ line B.o x := hH_ox ▸ ⟨x, refl_right B.o x, rfl⟩
      have hH_xe : H '' line x e = parallelThrough hAP hLxe y := by
        have h1 := parallelThrough_unique hAP hLxe ((H.isLine_image_iff _).mpr hLxe)
          ⟨e, refl_right x e, hHe⟩ (hD _ hLxe)
        have h2 := parallelThrough_unique hAP hLxe hpar_spec.1 he'_L' hpar_spec.2.2
        exact h1.trans h2.symm
      have hHx_L' : H x ∈ parallelThrough hAP hLxe y := hH_xe ▸ ⟨x, refl_left x e, rfl⟩
      have hnp_ox_L' : ¬ IsParallel (line B.o x) (parallelThrough hAP hLxe y) := fun hp => by
        have hpar_ox_xe := hAP.isParallel_trans hLox hpar_spec.1 hLxe hp hpar_spec.2.2
        have heq := ((hAP.isParallel_iff hLox hLxe).mp hpar_ox_xe).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right B.o x) (refl_left x e))
        have he_ox : e ∈ line B.o x := heq ▸ refl_right x e
        have hdiag_eq : line B.o x = B.diag hAP :=
          (hLox.line_eq (refl_left B.o x) he_ox (B.o_ne_diunit hAP)).symm
        exact hxd (hdiag_eq ▸ refl_right B.o x)
      have hHx_eq : H x = y :=
        (hAP.existsUnique_inter_of_not_isParallel hLox hpar_spec.1 hnp_ox_L').unique
          ⟨hHx_ox, hHx_L'⟩ ⟨hy, hpar_spec.2.1⟩
      exact ⟨H, hD, hHo, hHx_eq⟩
  · intro hC x hx hxo
    obtain ⟨H, hD, hHo, hHe⟩ := hC (B.diunit hAP) (B.o_ne_diunit hAP).symm x hx hxo
    exact ⟨H, ⟨hD, hHo⟩, hHe⟩

end HomothetyDefs

/-! ### Coordinate plane central homotheties (Proposition 32.6.2, Definition 32.6.4,
Proposition 32.6.6) -/

section TernarPlaneHomotheties

variable {R : Type u} (M : Ternar R)

private lemma TernarPlane.isParallel_nonVertLine_h (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (a b c : R) :
    IsParallel (TernarPlane.nonVertLine M a b) (TernarPlane.nonVertLine M a c) := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  rw [hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M a b)
    (TernarPlane.isLine_nonVertLine M a c)]
  by_cases hbc : b = c
  · exact Or.inl (by subst hbc; rfl)
  · right
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact hbc ((M.t2 a p.1 p.2).unique h1.symm h2.symm)

private lemma TernarPlane.isParallel_vertLine_h (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (c₁ c₂ : R) :
    IsParallel (TernarPlane.vertLine M c₁) (TernarPlane.vertLine M c₂) := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  rw [hAP.isParallel_iff (TernarPlane.isLine_vertLine M c₁) (TernarPlane.isLine_vertLine M c₂)]
  by_cases h : c₁ = c₂
  · exact Or.inl (by subst h; rfl)
  · right
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h (h1.symm.trans h2)

private lemma TernarPlane.eq_nonVertLine_of_isParallel_h (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    {L : Set (TernarPlane M)} (hL : IsLine L) (a b : R)
    (hpar : IsParallel L (TernarPlane.nonVertLine M a b)) :
    ∃ c : R, L = TernarPlane.nonVertLine M a c := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a', c, rfl⟩
  · exfalso
    have hdisj := ((hAP.isParallel_iff (TernarPlane.isLine_vertLine M d)
      (TernarPlane.isLine_nonVertLine M a b)).mp hpar).resolve_left (fun h => by
      have h0 : (M.zero, M.T M.zero a b) ∈ TernarPlane.nonVertLine M a b := rfl
      have h1 : (M.one, M.T M.one a b) ∈ TernarPlane.nonVertLine M a b := rfl
      rw [← h] at h0 h1
      exact M.zero_ne_one (h0.trans h1.symm))
    exact not_mem_of_inter_eq_empty hdisj (show (d, M.T d a b) ∈ TernarPlane.vertLine M d from rfl)
      (show (d, M.T d a b) ∈ TernarPlane.nonVertLine M a b from rfl)
  · by_cases ha : a' = a
    · exact ⟨c, by subst ha; rfl⟩
    · exfalso
      obtain ⟨x, hx, _⟩ := M.t3 a' c a b ha
      have hmem : (x, M.T x a' c) ∈ TernarPlane.nonVertLine M a' c ∩
          TernarPlane.nonVertLine M a b := ⟨rfl, hx⟩
      have heq := ((hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M a' c)
        (TernarPlane.isLine_nonVertLine M a b)).mp hpar).resolve_right
        (fun hemp => by rw [hemp] at hmem; exact hmem)
      have h0 : (M.zero, M.T M.zero a' c) ∈ TernarPlane.nonVertLine M a b :=
        heq ▸ (show (M.zero, M.T M.zero a' c) ∈ TernarPlane.nonVertLine M a' c from rfl)
      have h1 : (M.one, M.T M.one a' c) ∈ TernarPlane.nonVertLine M a b :=
        heq ▸ (show (M.one, M.T M.one a' c) ∈ TernarPlane.nonVertLine M a' c from rfl)
      have huniq := (M.t4 M.zero (M.T M.zero a' c) M.one (M.T M.one a' c) M.zero_ne_one).unique
        (y₁ := (a', c)) (y₂ := (a, b)) ⟨rfl, rfl⟩ ⟨h0.symm, h1.symm⟩
      exact ha (congrArg Prod.fst huniq)

private lemma TernarPlane.eq_vertLine_of_isParallel_h (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    {L : Set (TernarPlane M)} (hL : IsLine L) (c : R)
    (hpar : IsParallel L (TernarPlane.vertLine M c)) :
    ∃ d : R, L = TernarPlane.vertLine M d := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a, b, rfl⟩
  · exact ⟨d, rfl⟩
  · exfalso
    have hdisj := ((hAP.isParallel_iff (TernarPlane.isLine_nonVertLine M a b)
      (TernarPlane.isLine_vertLine M c)).mp hpar).resolve_left (fun h => by
      have h0 : (M.zero, M.T M.zero a b) ∈ TernarPlane.nonVertLine M a b := rfl
      have h1 : (M.one, M.T M.one a b) ∈ TernarPlane.nonVertLine M a b := rfl
      rw [h] at h0 h1
      exact M.zero_ne_one (h0.trans h1.symm))
    exact not_mem_of_inter_eq_empty hdisj
      (show (c, M.T c a b) ∈ TernarPlane.nonVertLine M a b from rfl)
      (show (c, M.T c a b) ∈ TernarPlane.vertLine M c from rfl)

/-- Proposition 32.6.2: Algebraic characterization of central homotheties of `TernarPlane M`. -/
theorem Ternar.centralHomothety_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) {c : R}
    (hc : c ≠ M.zero) :
    List.TFAE [
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsDilation A ∧ A (M.zero, M.zero) = (M.zero, M.zero) ∧ A (M.one, M.one) = (c, c),
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsDilation A ∧ A (M.zero, M.zero) = (M.zero, M.zero) ∧
        ∀ p : TernarPlane M, A p = (M.dot c p.1, M.dot c p.2),
      ∀ x a b : R, M.dot c (M.T x a b) = M.T (M.dot c x) a (M.dot c b)
    ] := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  tfae_have 1 → 2 := by
    rintro ⟨A, hD, hA00, hA11⟩
    refine ⟨A, hD, hA00, ?_⟩
    have hLa0 : ∀ a : R, A '' TernarPlane.nonVertLine M a M.zero =
        TernarPlane.nonVertLine M a M.zero := by
      intro a
      have hL := TernarPlane.isLine_nonVertLine M a M.zero
      exact ((hAP.isParallel_iff ((A.isLine_image_iff _).mpr hL) hL).mp (hD _ hL)).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp
          ⟨(M.zero, M.zero), (M.t1_zero_left a M.zero).symm, hA00⟩
          (M.t1_zero_left a M.zero).symm)
    have hV1 : A '' TernarPlane.vertLine M M.one = TernarPlane.vertLine M c := by
      have hpar := hD _ (TernarPlane.isLine_vertLine M M.one)
      obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel_h M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M M.one)) M.one hpar
      have hmem : (c, c) ∈ TernarPlane.vertLine M d := by
        rw [← hd, ← hA11]; exact ⟨(M.one, M.one), rfl, rfl⟩
      have hcd : c = d := hmem
      rw [hd, ← hcd]
    have hA1y : ∀ y : R, A (M.one, y) = (c, M.dot c y) := by
      intro y
      have h1 : A (M.one, y) ∈ TernarPlane.vertLine M c := by
        rw [← hV1]; exact ⟨(M.one, y), rfl, rfl⟩
      have h2 : A (M.one, y) ∈ TernarPlane.nonVertLine M y M.zero := by
        rw [← hLa0 y]; exact ⟨(M.one, y), (M.t1_one_left y).symm, rfl⟩
      have h1' : (A (M.one, y)).1 = c := h1
      have h2' : (A (M.one, y)).2 = M.T (A (M.one, y)).1 y M.zero := h2
      exact Prod.ext h1' (h2'.trans (congrArg (fun t => M.T t y M.zero) h1'))
    have hHy : ∀ y : R, A '' TernarPlane.nonVertLine M M.zero y =
        TernarPlane.nonVertLine M M.zero (M.dot c y) := by
      intro y
      have hpar := hD _ (TernarPlane.isLine_nonVertLine M M.zero y)
      obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_h M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero y)) M.zero y hpar
      have hmem : (c, M.dot c y) ∈ TernarPlane.nonVertLine M M.zero d := by
        rw [← hd, ← hA1y y]; exact ⟨(M.one, y), (M.t1_zero_right M.one y).symm, rfl⟩
      have hcd : M.dot c y = d := hmem.trans (M.t1_zero_right c d)
      rw [hd, ← hcd]
    have hAxx : ∀ x : R, A (x, x) = (M.dot c x, M.dot c x) := by
      intro x
      have h1 : A (x, x) ∈ TernarPlane.nonVertLine M M.one M.zero := by
        rw [← hLa0 M.one]; exact ⟨(x, x), (M.t1_one_right x).symm, rfl⟩
      have h2 : A (x, x) ∈ TernarPlane.nonVertLine M M.zero (M.dot c x) := by
        rw [← hHy x]; exact ⟨(x, x), (M.t1_zero_right x x).symm, rfl⟩
      have hy_eq : (A (x, x)).2 = M.dot c x := h2.trans (M.t1_zero_right _ _)
      have hx_eq : (A (x, x)).1 = M.dot c x :=
        (M.t1_one_right _).symm.trans (h1.symm.trans hy_eq)
      exact Prod.ext hx_eq hy_eq
    have hVx : ∀ x : R, A '' TernarPlane.vertLine M x = TernarPlane.vertLine M (M.dot c x) := by
      intro x
      have hpar := hD _ (TernarPlane.isLine_vertLine M x)
      obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel_h M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)) x hpar
      have hmem : (M.dot c x, M.dot c x) ∈ TernarPlane.vertLine M d := by
        rw [← hd, ← hAxx x]; exact ⟨(x, x), rfl, rfl⟩
      have hxd : M.dot c x = d := hmem
      rw [hd, ← hxd]
    intro ⟨x, y⟩
    have h1 : A (x, y) ∈ TernarPlane.vertLine M (M.dot c x) := by
      rw [← hVx x]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : A (x, y) ∈ TernarPlane.nonVertLine M M.zero (M.dot c y) := by
      rw [← hHy y]; exact ⟨(x, y), (M.t1_zero_right x y).symm, rfl⟩
    exact Prod.ext h1 (h2.trans (M.t1_zero_right _ (M.dot c y)))
  tfae_have 2 → 3 := by
    rintro ⟨A, hD, _, hAfun⟩ x a b
    have hpar := hD _ (TernarPlane.isLine_nonVertLine M a b)
    obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_h M h3
      ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a b)) a b hpar
    have hA0b : A (M.zero, b) = (M.zero, M.dot c b) :=
      (hAfun (M.zero, b)).trans (Prod.ext (M.t1_zero_right c M.zero) rfl)
    have hmem0 : (M.zero, M.dot c b) ∈ TernarPlane.nonVertLine M a d := by
      rw [← hd, ← hA0b]; exact ⟨(M.zero, b), (M.t1_zero_left a b).symm, rfl⟩
    have hbd : M.dot c b = d := hmem0.trans (M.t1_zero_left a d)
    have hmemx : (M.dot c x, M.dot c (M.T x a b)) ∈ TernarPlane.nonVertLine M a (M.dot c b) := by
      rw [hbd, ← hd]
      exact ⟨(x, M.T x a b), rfl, hAfun (x, M.T x a b)⟩
    exact hmemx
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M => (M.dot c p.1, M.dot c p.2)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx : M.dot c x₁ = M.dot c x₂ := congrArg Prod.fst heq
        have hy : M.dot c y₁ = M.dot c y₂ := congrArg Prod.snd heq
        exact Prod.ext
          ((M.operations_properties.2.2.1.2.2 c hc (M.dot c x₂)).2.unique hx rfl)
          ((M.operations_properties.2.2.1.2.2 c hc (M.dot c y₂)).2.unique hy rfl)
      · intro ⟨x, y⟩
        obtain ⟨x₀, hx₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc x).2
        obtain ⟨y₀, hy₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc y).2
        exact ⟨(x₀, y₀), Prod.ext hx₀ hy₀⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_line : ∀ L : Set (TernarPlane M), IsLine L →
        IsLine (eqv '' L) ∧ IsParallel (eqv '' L) L := by
      intro L hL
      rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a, b, rfl⟩
      · have heq : eqv '' TernarPlane.vertLine M d = TernarPlane.vertLine M (M.dot c d) := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : M.dot c q.1 = p.1 := by rw [← hqp]; rfl
            have hqd : q.1 = d := hq
            exact hx.symm.trans (congrArg (M.dot c) hqd)
          · intro hp
            obtain ⟨y₀, hy₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc p.2).2
            exact ⟨(d, y₀), rfl, Prod.ext hp.symm hy₀⟩
        rw [heq]
        exact ⟨TernarPlane.isLine_vertLine M (M.dot c d),
          TernarPlane.isParallel_vertLine_h M h3 (M.dot c d) d⟩
      · have heq : eqv '' TernarPlane.nonVertLine M a b =
            TernarPlane.nonVertLine M a (M.dot c b) := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : M.dot c q.1 = p.1 := by rw [← hqp]; rfl
            have hy : M.dot c q.2 = p.2 := by rw [← hqp]; rfl
            change p.2 = M.T p.1 a (M.dot c b)
            rw [← hy, hq, ← hx, hT q.1 a b]
          · intro hp
            obtain ⟨x₀, hx₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc p.1).2
            refine ⟨(x₀, M.T x₀ a b), rfl, Prod.ext hx₀ ?_⟩
            change M.dot c (M.T x₀ a b) = p.2
            rw [hT x₀ a b, hx₀, ← hp]
        rw [heq]
        exact ⟨TernarPlane.isLine_nonVertLine M a (M.dot c b),
          TernarPlane.isParallel_nonVertLine_h M h3 a (M.dot c b) b⟩
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 3 2).mp (fun L hL => (himg_line L hL).1)
    let A : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    refine ⟨A, fun L hL => (himg_line L hL).2,
      Prod.ext (M.t1_zero_right c M.zero) (M.t1_zero_right c M.zero),
      Prod.ext (M.t1_one_right c) (M.t1_one_right c)⟩
  tfae_finish

/-- Definition 32.6.4: A ternar `M` is homocentral if
`c · (x × a + b) = (c · x) × a + (c · b)` for all `x, a, b, c`. -/
def Ternar.IsHomocentral (M : Ternar R) : Prop :=
  ∀ x a b c : R, M.dot c (M.T x a b) = M.T (M.dot c x) a (M.dot c b)

/-- Proposition 32.6.6 (forward): Every homocentral ternar is left-distributive and
associative-dot. -/
theorem Ternar.IsHomocentral.isLeftDistrib_and_isAssocDot {M : Ternar R}
    (h : M.IsHomocentral) : M.IsLeftDistrib ∧ M.IsAssocDot := by
  refine ⟨fun c x b => ?_, fun c x a => ?_⟩
  · exact h x M.one b c
  · calc M.dot (M.dot c x) a = M.T (M.dot c x) a (M.dot c M.zero) :=
          congrArg (M.T (M.dot c x) a) (M.t1_zero_right c M.zero).symm
      _ = M.dot c (M.dot x a) := (h x a M.zero c).symm

/-- Proposition 32.6.6: A linear ternar is homocentral iff it is left-distributive and
associative-dot. -/
theorem Ternar.isHomocentral_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :
    M.IsHomocentral ↔ M.IsLeftDistrib ∧ M.IsAssocDot := by
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  constructor
  · exact Ternar.IsHomocentral.isLeftDistrib_and_isAssocDot
  · rintro ⟨hLD, hAD⟩ x a b c
    rw [hL, hL]
    exact (hLD c (M.dot x a) b).trans (congrArg (fun z => M.plus z (M.dot c b)) (hAD c x a).symm)

end TernarPlaneHomotheties

/-! ### Based affine plane homocentrality and Desarguesian characterization
(Theorems 32.6.5, 32.6.7, 32.6.9, 32.6.10) -/

section BasedHomotheties

variable {X : Type u} [Liner X]

private lemma AffineBase.exists_third_diag_h (B : AffineBase X) (hAP : IsAffinePlane X) :
    ∃ c : B.diag hAP, c ≠ (B.toTernar hAP).zero ∧ c ≠ (B.toTernar hAP).one := by
  obtain ⟨c, hc, hco, hce⟩ := hAP.isLong_three.exists_third_point (B.o_ne_diunit hAP)
  exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h), fun h => hce (congrArg Subtype.val h)⟩

private lemma AffineBase.isHomocentral_iff_ternarPlane (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsHomocentral hAP ↔
      ∀ c : B.diag hAP, c ≠ (B.toTernar hAP).zero →
        ∃ A : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)),
          IsDilation A ∧
          A ((B.toTernar hAP).zero, (B.toTernar hAP).zero) =
            ((B.toTernar hAP).zero, (B.toTernar hAP).zero) ∧
          A ((B.toTernar hAP).one, (B.toTernar hAP).one) = (c, c) := by
  let C := B.coordChartEquiv hAP
  have hCo : C B.o = ((B.toTernar hAP).zero, (B.toTernar hAP).zero) := B.coordChart_o hAP
  have hCe : C (B.diunit hAP) = ((B.toTernar hAP).one, (B.toTernar hAP).one) :=
    B.coordChart_diag hAP (B.eDiag hAP)
  constructor
  · intro hH c hc
    have hco : c.1 ≠ B.o := fun h => hc (Subtype.ext h)
    obtain ⟨A, ⟨hD, hAo⟩, hAe⟩ := hH c.1 c.2 hco
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans A.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans A.map_L_iff).trans C.symm.map_L_iff }
    have hSD : IsDilation S := by
      intro L hL
      have h1 : IsParallel (A '' (C.symm '' L)) (C.symm '' L) :=
        hD _ ((C.symm.isLine_image_iff L).mpr hL)
      have h2 := C.isParallel_image h1
      have h3 : C '' (C.symm '' L) = L := C.image_symm_image L
      have h4 : C '' (A '' (C.symm '' L)) = S '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨A (C.symm t), ⟨C.symm t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3, h4] at h2
    refine ⟨S, hSD, ?_, ?_⟩
    · change C (A (C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero))) =
        ((B.toTernar hAP).zero, (B.toTernar hAP).zero)
      have hCo' : C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero) = B.o :=
        C.injective ((C.apply_symm_apply _).trans hCo.symm)
      rw [hCo', hAo, hCo]
    · change C (A (C.symm ((B.toTernar hAP).one, (B.toTernar hAP).one))) = (c, c)
      have hCe' : C.symm ((B.toTernar hAP).one, (B.toTernar hAP).one) = B.diunit hAP :=
        C.injective ((C.apply_symm_apply _).trans hCe.symm)
      rw [hCe', hAe]
      exact B.coordChart_diag hAP c
  · intro hH x hx hxo
    set c : B.diag hAP := ⟨x, hx⟩
    have hc : c ≠ (B.toTernar hAP).zero := fun h => hxo (congrArg Subtype.val h)
    obtain ⟨S, hSD, hS00, hS11⟩ := hH c hc
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hAD : IsDilation A := by
      intro L hL
      have h1 : IsParallel (S '' (C '' L)) (C '' L) := hSD _ ((C.isLine_image_iff L).mpr hL)
      have h2 := C.symm.isParallel_image h1
      have h3 : C.symm '' (C '' L) = L := C.symm.image_symm_image L
      have h4 : C.symm '' (S '' (C '' L)) = A '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨S (C t), ⟨C t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3, h4] at h2
    refine ⟨A, ⟨hAD, ?_⟩, ?_⟩
    · change C.symm (S (C B.o)) = B.o
      rw [hCo, hS00]
      exact C.injective ((C.apply_symm_apply _).trans hCo.symm)
    · change C.symm (S (C (B.diunit hAP))) = x
      apply C.injective
      rw [C.apply_symm_apply, hCe, hS11]
      exact (B.coordChart_diag hAP c).symm

/-- Theorem 32.6.5: A based affine plane is homocentral iff its ternar is homocentral. -/
theorem AffineBase.isHomocentral_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsHomocentral hAP ↔ (B.toTernar hAP).IsHomocentral := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag_h hAP
  rw [B.isHomocentral_iff_ternarPlane hAP]
  constructor
  · intro h x a b c
    by_cases hc : c = M.zero
    · subst hc
      simp only [Ternar.dot, M.t1_zero_left]
    · have h3' := ((M.centralHomothety_tfae h3 hc).out 1 3).mp (h c hc)
      exact h3' x a b
  · intro h c hc
    exact ((M.centralHomothety_tfae h3 hc).out 3 1).mp (fun x a b => h x a b c)

/-- Theorem 32.6.7: Characterization of horizontal-scale and homocentral based affine planes. -/
theorem AffineBase.isHorizScale_and_isHomocentral_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsHorizScale ∧ B.IsHomocentral hAP,
      (B.toTernar hAP).IsHorizScale ∧ (B.toTernar hAP).IsHomocentral,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssocDot
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := by
    have h12 := (B.isHorizScale_tfae hAP).out 1 2
    rw [h12, B.isHomocentral_iff_ternar hAP]
  tfae_have 2 ↔ 3 := by
    have h23 := (B.isHorizScale_tfae hAP).out 2 3
    rw [h23]
    constructor
    · rintro ⟨⟨hLin, hAD⟩, hHC⟩
      exact ⟨hLin, hHC.isLeftDistrib_and_isAssocDot.1, hAD⟩
    · rintro ⟨hLin, hLD, hAD⟩
      exact ⟨⟨hLin, hAD⟩, (M.isHomocentral_iff_of_isLinear hLin).mpr ⟨hLD, hAD⟩⟩
  tfae_finish

/-- Helper for Theorem 32.6.9 `(5) → (2)`: a dilation `T` preserving `line B.o B.w` and
mapping `B.u` to `z ∈ line B.u e \ {B.u}` with `line y z ∥ line B.o B.u` is a translation
mapping `B.o` to `y`. -/
private lemma isTranslation_of_dilation_vert_map (B : AffineBase X) (hAP : IsAffinePlane X)
    {y z : X} (hy : y ∈ line B.o B.w) (hyo : y ≠ B.o)
    (hz_ue : z ∈ line B.u (B.diunit hAP)) (hz_hor : z ∈ B.horizLine hAP y)
    {T : LinerEquiv X X} (hTD : IsDilation T) (hTu : T B.u = z)
    (hT_ow : T '' line B.o B.w = line B.o B.w) :
    IsTranslation T ∧ T B.o = y := by
  have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
    ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
  have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
    isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
  have hdisj_ue_ow : line B.u (B.diunit hAP) ∩ line B.o B.w = ∅ :=
    ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
      (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
  have hzu : z ≠ B.u := by
    intro h; subst h
    have heq := parallelThrough_unique hAP B.isLine_horizAxis (B.horizLine_spec hAP y).1
      hz_hor (B.horizLine_spec hAP y).2.2
    have h2 := parallelThrough_eq_self hAP B.isLine_horizAxis (refl_right B.o B.u)
    have hy_ou : y ∈ line B.o B.u := h2 ▸ heq ▸ (B.horizLine_spec hAP y).2.1
    exact B.horizAxis_ne_vertAxis
      ((B.isLine_horizAxis.line_eq (refl_left B.o B.u) hy_ou hyo.symm).symm.trans
        (B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy hyo.symm))
  have hTne : T ≠ 1 := fun h => hzu (by rw [← hTu, h, LinerEquiv.one_apply])
  have hTr : IsTranslation T := by
    refine ⟨hTD, Or.inr ?_⟩
    ext p
    simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
    intro hp
    have hpu : p ≠ B.u := fun h => hzu (hTu.symm.trans (h ▸ hp))
    have hLpu : IsLine (line p B.u) := ⟨p, B.u, hpu, rfl⟩
    have hT_pu : T '' line p B.u = line p B.u :=
      ((hAP.isParallel_iff ((T.isLine_image_iff _).mpr hLpu) hLpu).mp (hTD _ hLpu)).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp ⟨p, refl_left p B.u, hp⟩ (refl_left p B.u))
    have hz_pu : z ∈ line p B.u := hT_pu ▸ ⟨B.u, refl_right p B.u, hTu⟩
    have hp_ue : p ∈ line B.u (B.diunit hAP) := by
      have h1 : line B.u z = line p B.u := line_eq_of_mem (refl_right p B.u) hz_pu hzu.symm
      have h2 : line B.u z = line B.u (B.diunit hAP) :=
        hLine_ue.line_eq (refl_left B.u (B.diunit hAP)) hz_ue hzu.symm
      exact h2 ▸ h1 ▸ refl_left p B.u
    have hpo : p ≠ B.o := fun h =>
      not_mem_of_inter_eq_empty hdisj_ue_ow (h ▸ hp_ue) (refl_left B.o B.w)
    have hLpo : IsLine (line p B.o) := ⟨p, B.o, hpo, rfl⟩
    have hT_po : T '' line p B.o = line p B.o :=
      ((hAP.isParallel_iff ((T.isLine_image_iff _).mpr hLpo) hLpo).mp (hTD _ hLpo)).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp ⟨p, refl_left p B.o, hp⟩ (refl_left p B.o))
    have hTo_po : T B.o ∈ line p B.o := hT_po ▸ ⟨B.o, refl_right p B.o, rfl⟩
    have hTo_ow : T B.o ∈ line B.o B.w := hT_ow ▸ ⟨B.o, refl_left B.o B.w, rfl⟩
    have hnp_po_ow : ¬ IsParallel (line p B.o) (line B.o B.w) := fun hp' => by
      have heq := ((hAP.isParallel_iff hLpo B.isLine_vertAxis).mp hp').resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right p B.o) (refl_left B.o B.w))
      exact not_mem_of_inter_eq_empty hdisj_ue_ow hp_ue (heq ▸ refl_left p B.o)
    have hTo : T B.o = B.o :=
      (hAP.existsUnique_inter_of_not_isParallel hLpo B.isLine_vertAxis hnp_po_ow).unique
        ⟨hTo_po, hTo_ow⟩ ⟨refl_right p B.o, refl_left B.o B.w⟩
    exact hTne (hTD.eq_one_of_two_fixed hAP.isPlaneLiner.ge hpo hp hTo)
  have hT_ou : T '' line B.o B.u = B.horizLine hAP y := by
    have h1 := parallelThrough_unique hAP B.isLine_horizAxis
      ((T.isLine_image_iff _).mpr B.isLine_horizAxis) ⟨B.u, refl_right B.o B.u, hTu⟩
      (hTD _ B.isLine_horizAxis)
    have h2 := parallelThrough_unique hAP B.isLine_horizAxis (B.horizLine_spec hAP y).1
      hz_hor (B.horizLine_spec hAP y).2.2
    exact h1.trans h2.symm
  have hTo_hor : T B.o ∈ B.horizLine hAP y := hT_ou ▸ ⟨B.o, refl_left B.o B.u, rfl⟩
  have hTo_ow : T B.o ∈ line B.o B.w := hT_ow ▸ ⟨B.o, refl_left B.o B.w, rfl⟩
  have hnp_hor_ow : ¬ IsParallel (B.horizLine hAP y) (line B.o B.w) := fun hp =>
    B.not_isParallel_horizAxis_vertAxis (hAP.isParallel_trans B.isLine_horizAxis
      (B.horizLine_spec hAP y).1 B.isLine_vertAxis
      (isParallel_symm (B.horizLine_spec hAP y).2.2) hp)
  have hTo : T B.o = y :=
    (hAP.existsUnique_inter_of_not_isParallel (B.horizLine_spec hAP y).1 B.isLine_vertAxis
      hnp_hor_ow).unique ⟨hTo_hor, hTo_ow⟩ ⟨(B.horizLine_spec hAP y).2.1, hy⟩
  exact ⟨hTr, hTo⟩

/-- Theorem 32.6.9: Characterization of vertical-translation and homocentral based affine
planes. -/
theorem AffineBase.isVertTranslation_and_isHomocentral_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssoc,
      B.IsVertTranslation ∧ B.IsHomocentral hAP,
      B.IsVertShear hAP ∧ B.IsHorizScale,
      ∀ c ∈ line B.o B.w, IsCentralPoint c,
      IsCentralPoint B.o ∧ IsCentralPoint B.w
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := by
    have hV := (B.isVertTranslation_tfae hAP).out 1 3
    rw [hV, B.isHomocentral_iff_ternar hAP]
    constructor
    · rintro ⟨hLin, hLD, hAP', hAD⟩
      exact ⟨⟨hLin, hAP'⟩, (M.isHomocentral_iff_of_isLinear hLin).mpr ⟨hLD, hAD⟩⟩
    · rintro ⟨⟨hLin, hAP'⟩, hHC⟩
      obtain ⟨hLD, hAD⟩ := hHC.isLeftDistrib_and_isAssocDot
      exact ⟨hLin, hLD, hAP', hAD⟩
  tfae_have 1 ↔ 3 := (B.isVertShear_and_isHorizScale_tfae hAP).out 1 3
  tfae_have 2 → 4 := by
    rintro ⟨hVT, hHC⟩ c hc x hxc y hy hyc
    have hCo : IsCentralPoint B.o := (B.isHomocentral_iff_isCentralPoint_o hAP).mp hHC
    obtain ⟨T, hT, hTo⟩ := hVT c hc
    set x' := T.symm x
    set y' := T.symm y
    have hx'o : x' ≠ B.o := fun h => hxc (by
      have := congrArg T h
      rwa [T.apply_symm_apply, hTo] at this)
    have hy'o : y' ≠ B.o := fun h => hyc (by
      have := congrArg T h
      rwa [T.apply_symm_apply, hTo] at this)
    have hy'_line : y' ∈ line B.o x' := by
      have himg : T.symm '' line c x = line B.o x' := by
        rw [T.symm.image_line]
        have hTc : T.symm c = B.o := T.injective ((T.apply_symm_apply c).trans hTo.symm)
        rw [hTc]
      exact himg ▸ ⟨y, hy, rfl⟩
    obtain ⟨Ho, hHoD, hHo_o, hHo_x'⟩ := hCo x' hx'o y' hy'_line hy'o
    refine ⟨T * Ho * T⁻¹, hHoD.conj T, ?_, ?_⟩
    · change T (Ho (T.symm c)) = c
      have hTc : T.symm c = B.o := T.injective ((T.apply_symm_apply c).trans hTo.symm)
      rw [hTc, hHo_o, hTo]
    · change T (Ho (T.symm x)) = y
      rw [hHo_x', T.apply_symm_apply]
  tfae_have 4 → 5 := fun h4 => ⟨h4 B.o (refl_left B.o B.w), h4 B.w (refl_right B.o B.w)⟩
  tfae_have 5 → 2 := by
    rintro ⟨hCo, hCw⟩
    refine ⟨?_, (B.isHomocentral_iff_isCentralPoint_o hAP).mpr hCo⟩
    have hPA := isProaffine_of_isAffine hAP.isAffine
    have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
      ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
    have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hdisj_ue_ow : line B.u (B.diunit hAP) ∩ line B.o B.w = ∅ :=
      ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
        (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
    have hH_ow : ∀ H : LinerEquiv X X, IsDilation H → (H B.o = B.o ∨ H B.w = B.w) →
        H '' line B.o B.w = line B.o B.w := by
      intro H hHD hfix
      exact ((hAP.isParallel_iff ((H.isLine_image_iff _).mpr B.isLine_vertAxis)
        B.isLine_vertAxis).mp (hHD _ B.isLine_vertAxis)).resolve_right (fun hemp => by
        rcases hfix with h | h
        · exact not_mem_of_inter_eq_empty hemp ⟨B.o, refl_left B.o B.w, h⟩ (refl_left B.o B.w)
        · exact not_mem_of_inter_eq_empty hemp ⟨B.w, refl_right B.o B.w, h⟩ (refl_right B.o B.w))
    intro y hy
    by_cases hyo : y = B.o
    · subst hyo; exact ⟨1, isTranslation_one, rfl⟩
    have hnp_ue_hor : ¬ IsParallel (line B.u (B.diunit hAP)) (B.horizLine hAP y) := fun hp =>
      B.not_isParallel_horizAxis_vertAxis (hAP.isParallel_trans B.isLine_horizAxis
        (B.horizLine_spec hAP y).1 B.isLine_vertAxis
        (isParallel_symm (B.horizLine_spec hAP y).2.2)
        (hAP.isParallel_trans (B.horizLine_spec hAP y).1 hLine_ue B.isLine_vertAxis
          (isParallel_symm hp) hpar_ue_ow))
    obtain ⟨z, hz_ue, hz_hor⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel hLine_ue (B.horizLine_spec hAP y).1
        hnp_ue_hor).exists
    have hzo : z ≠ B.o := fun h =>
      not_mem_of_inter_eq_empty hdisj_ue_ow (h ▸ hz_ue) (refl_left B.o B.w)
    have hwu : B.w ≠ B.u := B.isTriangle.ne_ac.symm
    have hLwu : IsLine (line B.w B.u) := ⟨B.w, B.u, hwu, rfl⟩
    have hLoz : IsLine (line B.o z) := ⟨B.o, z, hzo.symm, rfl⟩
    by_cases hpar_wu_oz : IsParallel (line B.w B.u) (line B.o z)
    · have hzu : z ≠ B.u := by
        intro h; subst h
        have heq := parallelThrough_unique hAP B.isLine_horizAxis (B.horizLine_spec hAP y).1
          hz_hor (B.horizLine_spec hAP y).2.2
        have h2 := parallelThrough_eq_self hAP B.isLine_horizAxis (refl_right B.o B.u)
        have hy_ou : y ∈ line B.o B.u := h2 ▸ heq ▸ (B.horizLine_spec hAP y).2.1
        exact B.horizAxis_ne_vertAxis
          ((B.isLine_horizAxis.line_eq (refl_left B.o B.u) hy_ou (Ne.symm hyo)).symm.trans
            (B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy (Ne.symm hyo)))
      obtain ⟨p, hp_uz, hpu, hpz⟩ := hAP.isLong_three.exists_third_point hzu.symm
      have hp_ue : p ∈ line B.u (B.diunit hAP) :=
        (hLine_ue.line_eq (refl_left B.u (B.diunit hAP)) hz_ue hzu.symm) ▸ hp_uz
      have hpo : p ≠ B.o := fun h =>
        not_mem_of_inter_eq_empty hdisj_ue_ow (h ▸ hp_ue) (refl_left B.o B.w)
      have hpw : p ≠ B.w := fun h =>
        not_mem_of_inter_eq_empty hdisj_ue_ow (h ▸ hp_ue) (refl_right B.o B.w)
      have hLop : IsLine (line B.o p) := ⟨B.o, p, hpo.symm, rfl⟩
      have hLwp : IsLine (line B.w p) := ⟨B.w, p, hpw.symm, rfl⟩
      have hnp_wu_op : ¬ IsParallel (line B.w B.u) (line B.o p) := fun hp => by
        have hpar_op_oz := hAP.isParallel_trans hLop hLwu hLoz (isParallel_symm hp) hpar_wu_oz
        have heq := ((hAP.isParallel_iff hLop hLoz).mp hpar_op_oz).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left B.o p) (refl_left B.o z))
        have hp_oz : p ∈ line B.o z := heq ▸ refl_right B.o p
        have h1 : line B.o z = line B.u (B.diunit hAP) :=
          (line_eq_of_mem hp_oz (refl_right B.o z) hpz).symm.trans
            (hLine_ue.line_eq hp_ue hz_ue hpz)
        exact not_mem_of_inter_eq_empty hdisj_ue_ow (h1 ▸ refl_left B.o z) (refl_left B.o B.w)
      have hnp_wp_oz : ¬ IsParallel (line B.w p) (line B.o z) := fun hp => by
        have hpar_wp_wu := hAP.isParallel_trans hLwp hLoz hLwu hp (isParallel_symm hpar_wu_oz)
        have heq := ((hAP.isParallel_iff hLwp hLwu).mp hpar_wp_wu).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left B.w p) (refl_left B.w B.u))
        have hp_wu : p ∈ line B.w B.u := heq ▸ refl_right B.w p
        have h1 : line B.w B.u = line B.u (B.diunit hAP) :=
          (line_eq_of_mem (refl_right B.w B.u) hp_wu hpu.symm).symm.trans
            (hLine_ue.line_eq (refl_left B.u (B.diunit hAP)) hp_ue hpu.symm)
        exact not_mem_of_inter_eq_empty hdisj_ue_ow (h1 ▸ refl_left B.w B.u) (refl_right B.o B.w)
      obtain ⟨c, hc_wu, hc_op⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hLwu hLop hnp_wu_op).exists
      obtain ⟨d, hd_wp, hd_oz⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hLwp hLoz hnp_wp_oz).exists
      have hcw : c ≠ B.w := fun h => by
        have hw_op : B.w ∈ line B.o p := h ▸ hc_op
        have h1 : line B.o p = line B.o B.w :=
          (line_eq_of_mem (refl_left B.o p) hw_op B.isTriangle.ne_bc).symm
        exact not_mem_of_inter_eq_empty hdisj_ue_ow hp_ue (h1 ▸ refl_right B.o p)
      have hco : c ≠ B.o := fun h =>
        B.isTriangle.not_mem_line_ac (by rw [line_comm]; exact h ▸ hc_wu)
      have hdw : d ≠ B.w := fun h => by
        have hw_oz : B.w ∈ line B.o z := h ▸ hd_oz
        have h1 : line B.o z = line B.o B.w :=
          (line_eq_of_mem (refl_left B.o z) hw_oz B.isTriangle.ne_bc).symm
        exact not_mem_of_inter_eq_empty hdisj_ue_ow hz_ue (h1 ▸ refl_right B.o z)
      have hdo : d ≠ B.o := fun h => by
        have ho_wp : B.o ∈ line B.w p := h ▸ hd_wp
        have h1 : line B.w p = line B.o B.w :=
          (line_eq_of_mem (refl_left B.w p) ho_wp B.isTriangle.ne_bc.symm).symm.trans
            (line_comm B.w B.o)
        exact not_mem_of_inter_eq_empty hdisj_ue_ow hp_ue (h1 ▸ refl_right B.w p)
      obtain ⟨Hw, hHwD, hHw_w, hHw_u⟩ := hCw B.u hwu.symm c hc_wu hcw
      have hp_oc : p ∈ line B.o c := by
        rw [line_eq_of_mem (refl_left B.o p) hc_op hco.symm]; exact refl_right B.o p
      obtain ⟨Ho, hHoD, hHo_o, hHo_c⟩ := hCo c hco p hp_oc hpo
      obtain ⟨Hw', hHw'D, hHw'_w, hHw'_p⟩ := hCw p hpw d hd_wp hdw
      have hz_od : z ∈ line B.o d := by
        rw [line_eq_of_mem (refl_left B.o z) hd_oz hdo.symm]; exact refl_right B.o z
      obtain ⟨Ho', hHo'D, hHo'_o, hHo'_d⟩ := hCo d hdo z hz_od hzo
      let T : LinerEquiv X X := Ho' * Hw' * Ho * Hw
      have hTD : IsDilation T :=
        ((hHo'D.mul hPA hAP.isRegular hHw'D).mul hPA hAP.isRegular hHoD).mul hPA hAP.isRegular hHwD
      have hTu : T B.u = z := by
        change Ho' (Hw' (Ho (Hw B.u))) = z
        rw [hHw_u, hHo_c, hHw'_p, hHo'_d]
      have hT_ow : T '' line B.o B.w = line B.o B.w := by
        change (Ho' * Hw' * Ho * Hw) '' line B.o B.w = line B.o B.w
        rw [LinerEquiv.mul_image, LinerEquiv.mul_image, LinerEquiv.mul_image,
          hH_ow Hw hHwD (Or.inr hHw_w), hH_ow Ho hHoD (Or.inl hHo_o),
          hH_ow Hw' hHw'D (Or.inr hHw'_w), hH_ow Ho' hHo'D (Or.inl hHo'_o)]
      exact ⟨T, isTranslation_of_dilation_vert_map B hAP hy hyo hz_ue hz_hor hTD hTu hT_ow⟩
    · obtain ⟨c, hc_wu, hc_oz⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hLwu hLoz hpar_wu_oz).exists
      have hcw : c ≠ B.w := fun h => by
        have hw_oz : B.w ∈ line B.o z := h ▸ hc_oz
        have h1 : line B.o z = line B.o B.w :=
          (line_eq_of_mem (refl_left B.o z) hw_oz B.isTriangle.ne_bc).symm
        exact not_mem_of_inter_eq_empty hdisj_ue_ow hz_ue (h1 ▸ refl_right B.o z)
      have hco : c ≠ B.o := fun h =>
        B.isTriangle.not_mem_line_ac (by rw [line_comm]; exact h ▸ hc_wu)
      obtain ⟨Hw, hHwD, hHw_w, hHw_u⟩ := hCw B.u hwu.symm c hc_wu hcw
      have hz_oc : z ∈ line B.o c := by
        rw [line_eq_of_mem (refl_left B.o z) hc_oz hco.symm]; exact refl_right B.o z
      obtain ⟨Ho, hHoD, hHo_o, hHo_c⟩ := hCo c hco z hz_oc hzo
      let T : LinerEquiv X X := Ho * Hw
      have hTD : IsDilation T := hHoD.mul hPA hAP.isRegular hHwD
      have hTu : T B.u = z := by
        change Ho (Hw B.u) = z
        rw [hHw_u, hHo_c]
      have hT_ow : T '' line B.o B.w = line B.o B.w := by
        change (Ho * Hw) '' line B.o B.w = line B.o B.w
        rw [LinerEquiv.mul_image, hH_ow Hw hHwD (Or.inr hHw_w), hH_ow Ho hHoD (Or.inl hHo_o)]
      exact ⟨T, isTranslation_of_dilation_vert_map B hAP hy hyo hz_ue hz_hor hTD hTu hT_ow⟩
  tfae_finish

/-- Theorem 32.6.10: Characterization of Desarguesian affine planes via central points,
homocentrality, and corps ternars. -/
theorem AffineBase.isDesarguesian_ternar_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      IsDesarguesian X,
      IsDilationLiner X,
      ∀ c : X, IsCentralPoint c,
      IsCentralPoint B.o ∧ IsCentralPoint B.u ∧ IsCentralPoint B.w,
      IsTranslationLiner X ∧ B.IsHomocentral hAP,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssoc
    ] := by
  have hAffSp : IsAffineSpace X :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := isDesarguesian_iff_isDilationLiner hAffSp
  tfae_have 2 ↔ 3 := isDilationLiner_iff_forall_isCentralPoint
  tfae_have 3 → 4 := fun h => ⟨h B.o, h B.u, h B.w⟩
  tfae_have 4 → 5 := by
    rintro ⟨hCo, hCu, hCw⟩
    have hVT_HC := ((B.isVertTranslation_and_isHomocentral_tfae hAP).out 5 2).mp (And.intro hCo hCw)
    have htri' : IsTriangle B.w B.o B.u := by
      have h := B.isTriangle
      unfold IsTriangle at h ⊢
      have hset : ({B.w, B.o, B.u} : Set X) = {B.u, B.o, B.w} := by
        ext p; simp [or_comm, or_left_comm]
      rwa [hset]
    let B' : AffineBase X := ⟨B.w, B.o, B.u, htri'⟩
    have hVT' : B'.IsVertTranslation ∧ B'.IsHomocentral hAP :=
      ((B'.isVertTranslation_and_isHomocentral_tfae hAP).out 5 2).mp (And.intro hCo hCu)
    have hHT : B.IsHorizTranslation := hVT'.1
    exact ⟨((B.isTranslationLiner_tfae hAP).out 2 1).mp (And.intro hHT hVT_HC.1), hVT_HC.2⟩
  tfae_have 5 → 3 := by
    rintro ⟨hTr, hHC⟩ c x hxc y hy hyc
    have hCo : IsCentralPoint B.o := (B.isHomocentral_iff_isCentralPoint_o hAP).mp hHC
    obtain ⟨T, _, hTo⟩ := hTr B.o c
    set x' := T.symm x
    set y' := T.symm y
    have hx'o : x' ≠ B.o := fun h => hxc (by
      have := congrArg T h
      rwa [T.apply_symm_apply, hTo] at this)
    have hy'o : y' ≠ B.o := fun h => hyc (by
      have := congrArg T h
      rwa [T.apply_symm_apply, hTo] at this)
    have hy'_line : y' ∈ line B.o x' := by
      have himg : T.symm '' line c x = line B.o x' := by
        rw [T.symm.image_line]
        have hTc : T.symm c = B.o := T.injective ((T.apply_symm_apply c).trans hTo.symm)
        rw [hTc]
      exact himg ▸ ⟨y, hy, rfl⟩
    obtain ⟨Ho, hHoD, hHo_o, hHo_x'⟩ := hCo x' hx'o y' hy'_line hy'o
    refine ⟨T * Ho * T⁻¹, hHoD.conj T, ?_, ?_⟩
    · change T (Ho (T.symm c)) = c
      have hTc : T.symm c = B.o := T.injective ((T.apply_symm_apply c).trans hTo.symm)
      rw [hTc, hHo_o, hTo]
    · change T (Ho (T.symm x)) = y
      rw [hHo_x', T.apply_symm_apply]
  tfae_have 5 ↔ 6 := by
    have hT := (B.isTranslationLiner_ternar_tfae hAP).out 1 5
    rw [hT, B.isHomocentral_iff_ternar hAP]
    constructor
    · rintro ⟨⟨hLin, hRD, hAP'⟩, hHC⟩
      obtain ⟨hLD, hAD⟩ := hHC.isLeftDistrib_and_isAssocDot
      exact ⟨hLin, ⟨hLD, hRD⟩, ⟨hAP', hAD⟩⟩
    · rintro ⟨hLin, ⟨hLD, hRD⟩, ⟨hAP', hAD⟩⟩
      exact ⟨⟨hLin, hRD, hAP'⟩, (M.isHomocentral_iff_of_isLinear hLin).mpr ⟨hLD, hAD⟩⟩
  tfae_finish

end BasedHomotheties

end Liner
