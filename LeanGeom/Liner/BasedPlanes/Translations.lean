import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.LinearTernars
import LeanGeom.Liner.Automorphisms.Translations
import LeanGeom.Liner.Automorphisms.TranslationLiners
import LeanGeom.Liner.Vectors.FunVectorsTranslations
import LeanGeom.Liner.Vectors.VectorAddition
import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Morphisms
import LeanGeom.Liner.Ternar.Operations
import LeanGeom.Liner.Loops.Inversive

/-!
# Translations of Based Affine Planes (Section 32.3)

Formalizes Definitions 32.3.1–32.3.2, 32.3.7, 32.3.19, Exercise 32.3.3,
Propositions 32.3.4–32.3.6, 32.3.8, 32.3.11–32.3.12, 32.3.14,
Theorems 32.3.9–32.3.10, 32.3.13, 32.3.18, 32.3.20,
Corollaries 32.3.15–32.3.16, 32.3.21, and Lemma 32.3.17.
-/

namespace Liner

universe u

section BasedTranslations

variable {X : Type u} [Liner X]

/-- Definition 32.3.1: Horizontal, vertical, and diagonal translations of a based affine plane. -/
def AffineBase.IsHorizTranslationMap (B : AffineBase X) (T : LinerEquiv X X) : Prop :=
  IsTranslation T ∧ T B.o ∈ line B.o B.u

def AffineBase.IsVertTranslationMap (B : AffineBase X) (T : LinerEquiv X X) : Prop :=
  IsTranslation T ∧ T B.o ∈ line B.o B.w

def AffineBase.IsDiagTranslationMap (B : AffineBase X) (hAP : IsAffinePlane X)
    (T : LinerEquiv X X) : Prop :=
  IsTranslation T ∧ T B.o ∈ B.diag hAP

/-- Definition 32.3.2: Horizontal-, vertical-, and diagonal-translation based affine planes. -/
def AffineBase.IsHorizTranslation (B : AffineBase X) : Prop :=
  ∀ x ∈ line B.o B.u, ∃ T : LinerEquiv X X, IsTranslation T ∧ T B.o = x

def AffineBase.IsVertTranslation (B : AffineBase X) : Prop :=
  ∀ y ∈ line B.o B.w, ∃ T : LinerEquiv X X, IsTranslation T ∧ T B.o = y

def AffineBase.IsDiagTranslation (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=
  ∀ z ∈ B.diag hAP, ∃ T : LinerEquiv X X, IsTranslation T ∧ T B.o = z

/-- Exercise 32.3.3: Horizontal-, vertical-, and diagonal-translation in terms of functional
vectors. -/
theorem AffineBase.isHorizTranslation_iff_funVector (B : AffineBase X) (hAffSp : IsAffineSpace X) :
    B.IsHorizTranslation ↔ ∀ x ∈ line B.o B.u, IsFunVector (vec B.o x) := by
  constructor
  · intro h x hx
    obtain ⟨T, hT, hTo⟩ := h x hx
    rw [← hTo, ← hT.funGraph_eq_vec hAffSp B.o]
    exact hT.funGraph_isFunVector hAffSp
  · intro h x hx
    obtain ⟨T, hT, hgr⟩ := (h x hx).exists_isTranslation hAffSp
    refine ⟨T, hT, ?_⟩
    have hmem : (B.o, x) ∈ funGraph T := hgr.symm ▸ mem_vec_self hAffSp B.o x
    exact hmem.symm

theorem AffineBase.isVertTranslation_iff_funVector (B : AffineBase X) (hAffSp : IsAffineSpace X) :
    B.IsVertTranslation ↔ ∀ y ∈ line B.o B.w, IsFunVector (vec B.o y) := by
  constructor
  · intro h y hy
    obtain ⟨T, hT, hTo⟩ := h y hy
    rw [← hTo, ← hT.funGraph_eq_vec hAffSp B.o]
    exact hT.funGraph_isFunVector hAffSp
  · intro h y hy
    obtain ⟨T, hT, hgr⟩ := (h y hy).exists_isTranslation hAffSp
    refine ⟨T, hT, ?_⟩
    have hmem : (B.o, y) ∈ funGraph T := hgr.symm ▸ mem_vec_self hAffSp B.o y
    exact hmem.symm

theorem AffineBase.isDiagTranslation_iff_funVector (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) :
    B.IsDiagTranslation hAP ↔ ∀ z ∈ B.diag hAP, IsFunVector (vec B.o z) := by
  constructor
  · intro h z hz
    obtain ⟨T, hT, hTo⟩ := h z hz
    rw [← hTo, ← hT.funGraph_eq_vec hAffSp B.o]
    exact hT.funGraph_isFunVector hAffSp
  · intro h z hz
    obtain ⟨T, hT, hgr⟩ := (h z hz).exists_isTranslation hAffSp
    refine ⟨T, hT, ?_⟩
    have hmem : (B.o, z) ∈ funGraph T := hgr.symm ▸ mem_vec_self hAffSp B.o z
    exact hmem.symm

/-- Helper for Proposition 32.3.4: if a based affine plane has translations along any two
distinct lines through `B.o`, it is a translation plane. -/
private lemma isTranslationLiner_of_two_axes (hAP : IsAffinePlane X) (o : X) {L₁ L₂ : Set X}
    (hL₁ : IsLine L₁) (hL₂ : IsLine L₂) (ho₁ : o ∈ L₁) (ho₂ : o ∈ L₂) (hne : L₁ ≠ L₂)
    (hT₁ : ∀ x ∈ L₁, ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x)
    (hT₂ : ∀ y ∈ L₂, ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = y) :
    IsTranslationLiner X := by
  have hPA : IsProaffine X := isProaffine_of_isAffine hAP.isAffine
  have hReg : IsRegular X := hAP.isRegular
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hAP.isPlaneLiner.ge
  have hex_o : ∀ z : X, ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = z := by
    intro z
    by_cases hz₁ : z ∈ L₁
    · exact hT₁ z hz₁
    by_cases hz₂ : z ∈ L₂
    · exact hT₂ z hz₂
    have hnotpar : ¬ IsParallel L₁ L₂ := fun hpar =>
      hne (((hAP.isParallel_iff hL₁ hL₂).mp hpar).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp ho₁ ho₂))
    have hpar₂ := parallelThrough_spec hAP hL₂ z
    have hpar₁ := parallelThrough_spec hAP hL₁ z
    have hnp1 : ¬ IsParallel L₁ (parallelThrough hAP hL₂ z) := fun hpar =>
      hnotpar (hAP.isParallel_trans hL₁ hpar₂.1 hL₂ hpar hpar₂.2.2)
    have hnp2 : ¬ IsParallel L₂ (parallelThrough hAP hL₁ z) := fun hpar =>
      hnotpar (isParallel_symm (hAP.isParallel_trans hL₂ hpar₁.1 hL₁ hpar hpar₁.2.2))
    obtain ⟨x, hxL₁, hxp₂⟩ := (hAP.existsUnique_inter_of_not_isParallel hL₁ hpar₂.1 hnp1).exists
    obtain ⟨y, hyL₂, hyp₁⟩ := (hAP.existsUnique_inter_of_not_isParallel hL₂ hpar₁.1 hnp2).exists
    have hox : o ≠ x := by
      intro h; subst h
      have heq := parallelThrough_unique hAP hL₂ hL₂ ho₂ (isParallel_refl L₂)
      have heq2 := parallelThrough_unique hAP hL₂ hpar₂.1 hxp₂ hpar₂.2.2
      exact hz₂ (heq ▸ heq2 ▸ hpar₂.2.1)
    have hoy : o ≠ y := by
      intro h; subst h
      have heq := parallelThrough_unique hAP hL₁ hL₁ ho₁ (isParallel_refl L₁)
      have heq2 := parallelThrough_unique hAP hL₁ hpar₁.1 hyp₁ hpar₁.2.2
      exact hz₁ (heq ▸ heq2 ▸ hpar₁.2.1)
    obtain ⟨Tx, hTx, hTxo⟩ := hT₁ x hxL₁
    obtain ⟨Ty, hTy, hTyo⟩ := hT₂ y hyL₂
    have hT : IsTranslation (Ty * Tx) :=
      (traSubgroup hPA hReg hrk).mul_mem hTy hTx
    refine ⟨Ty * Tx, hT, ?_⟩
    rw [LinerEquiv.mul_apply, hTxo]
    set z' := Ty x
    have hTyne : Ty ≠ 1 := fun h => hoy (by rw [← hTyo, h, LinerEquiv.one_apply])
    have hxz' : x ≠ z' := (hTy.apply_ne_self hTyne x).symm
    have hpar_xz' : IsParallel (line x z') L₂ := by
      have h1 : IsParallel (line x z') (line o y) := by
        rw [← hTyo]
        exact hTy.orbitLines_isParallel hAP.isKRanked_three hTyne
          (line_mem_orbitLines Ty x) (line_mem_orbitLines Ty o)
      rwa [hL₂.line_eq ho₂ hyL₂ hoy] at h1
    have hline_xz' : line x z' = parallelThrough hAP hL₂ z := by
      have h1 := parallelThrough_unique hAP hL₂ ⟨x, z', hxz', rfl⟩ (refl_left x z') hpar_xz'
      have h2 := parallelThrough_unique hAP hL₂ hpar₂.1 hxp₂ hpar₂.2.2
      exact h1.trans h2.symm
    have hz'_p₂ : z' ∈ parallelThrough hAP hL₂ z := hline_xz' ▸ refl_right x z'
    have hyz' : y ≠ z' := fun h => hox (Ty.injective (hTyo.trans h))
    have hpar_yz' : IsParallel (line y z') L₁ := by
      have himg : Ty '' L₁ = line y z' := by
        rw [← hL₁.line_eq ho₁ hxL₁ hox, Ty.image_line, hTyo]
      rw [← himg]
      exact hTy.isDilation L₁ hL₁
    have hline_yz' : line y z' = parallelThrough hAP hL₁ z := by
      have h1 := parallelThrough_unique hAP hL₁ ⟨y, z', hyz', rfl⟩ (refl_left y z') hpar_yz'
      have h2 := parallelThrough_unique hAP hL₁ hpar₁.1 hyp₁ hpar₁.2.2
      exact h1.trans h2.symm
    have hz'_p₁ : z' ∈ parallelThrough hAP hL₁ z := hline_yz' ▸ refl_right y z'
    have hnp_p : ¬ IsParallel (parallelThrough hAP hL₂ z) (parallelThrough hAP hL₁ z) := fun hpar =>
      hnotpar (isParallel_symm (hAP.isParallel_trans hL₂ hpar₂.1 hL₁
        (isParallel_symm hpar₂.2.2) (hAP.isParallel_trans hpar₂.1 hpar₁.1 hL₁ hpar hpar₁.2.2)))
    exact (hAP.existsUnique_inter_of_not_isParallel hpar₂.1 hpar₁.1 hnp_p).unique
      ⟨hz'_p₂, hz'_p₁⟩ ⟨hpar₂.2.1, hpar₁.2.1⟩
  intro x y
  obtain ⟨Tx, hTx, hTxo⟩ := hex_o x
  obtain ⟨Ty, hTy, hTyo⟩ := hex_o y
  refine ⟨Ty * Tx⁻¹, (traSubgroup hPA hReg hrk).mul_mem hTy
    ((traSubgroup hPA hReg hrk).inv_mem hTx), ?_⟩
  rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply, ← hTxo, Tx.symm_apply_apply, hTyo]

/-- Proposition 32.3.4: For a based affine plane `(X, B)`, the following are equivalent:
1. `X` is a translation plane;
2. `(X, B)` is horizontal-translation and vertical-translation;
3. `(X, B)` is horizontal-translation and diagonal-translation;
4. `(X, B)` is vertical-translation and diagonal-translation. -/
theorem AffineBase.isTranslationLiner_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      IsTranslationLiner X,
      B.IsHorizTranslation ∧ B.IsVertTranslation,
      B.IsHorizTranslation ∧ B.IsDiagTranslation hAP,
      B.IsVertTranslation ∧ B.IsDiagTranslation hAP
    ] := by
  tfae_have 1 → 2 := fun h => ⟨fun x _ => h B.o x, fun y _ => h B.o y⟩
  tfae_have 1 → 3 := fun h => ⟨fun x _ => h B.o x, fun z _ => h B.o z⟩
  tfae_have 1 → 4 := fun h => ⟨fun y _ => h B.o y, fun z _ => h B.o z⟩
  tfae_have 2 → 1 := fun ⟨hH, hV⟩ =>
    isTranslationLiner_of_two_axes hAP B.o B.isLine_horizAxis B.isLine_vertAxis
      (refl_left B.o B.u) (refl_left B.o B.w) B.horizAxis_ne_vertAxis hH hV
  tfae_have 3 → 1 := fun ⟨hH, hD⟩ =>
    isTranslationLiner_of_two_axes hAP B.o B.isLine_horizAxis (B.isLine_diag hAP)
      (refl_left B.o B.u) (B.o_mem_diag hAP)
      (fun h => B.not_isParallel_diag_horizAxis hAP (h ▸ isParallel_refl _)) hH hD
  tfae_have 4 → 1 := fun ⟨hV, hD⟩ =>
    isTranslationLiner_of_two_axes hAP B.o B.isLine_vertAxis (B.isLine_diag hAP)
      (refl_left B.o B.w) (B.o_mem_diag hAP)
      (fun h => B.not_isParallel_diag_vertAxis hAP (h ▸ isParallel_refl _)) hV hD
  tfae_finish

end BasedTranslations

/-! ### Coordinate plane translations (Propositions 32.3.5–32.3.6) -/

section TernarPlaneTranslations

variable {R : Type u} (M : Ternar R)

/-- Helper: `nonVertLine M a b` and `nonVertLine M a c` are parallel. -/
private lemma TernarPlane.isParallel_nonVertLine (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

/-- Helper: `vertLine M c₁` and `vertLine M c₂` are parallel. -/
private lemma TernarPlane.isParallel_vertLine (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

/-- Helper: a line parallel to `nonVertLine M a b` has the form `nonVertLine M a c`. -/
private lemma TernarPlane.eq_nonVertLine_of_isParallel (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    {L : Set (TernarPlane M)} (hL : IsLine L) (a b : R)
    (hpar : IsParallel L (TernarPlane.nonVertLine M a b)) :
    ∃ c : R, L = TernarPlane.nonVertLine M a c := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a', c, rfl⟩
  · exfalso
    have hdisj := ((hAP.isParallel_iff (TernarPlane.isLine_vertLine M d)
      (TernarPlane.isLine_nonVertLine M a b)).mp hpar).resolve_left (fun h => by
      have hmem : (d, M.T d a b) ∈ TernarPlane.vertLine M d := rfl
      have hmem2 : (d, M.T d a b) ∈ TernarPlane.nonVertLine M a b := rfl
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

/-- Helper: a line parallel to `vertLine M c` has the form `vertLine M d`. -/
private lemma TernarPlane.eq_vertLine_of_isParallel (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

/-- Proposition 32.3.5: Algebraic characterization of vertical translations of `TernarPlane M`. -/
theorem Ternar.vertTranslation_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (s : R) :
    List.TFAE [
      ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsTranslation S ∧ S (M.zero, M.zero) = (M.zero, s),
      ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsTranslation S ∧ ∀ p : TernarPlane M, S p = (p.1, M.plus p.2 s),
      ∀ x a b : R, M.T x a (M.plus b s) = M.plus (M.T x a b) s
    ] := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  tfae_have 1 → 2 := by
    rintro ⟨S, hS, hS0⟩
    refine ⟨S, hS, ?_⟩
    by_cases hs : s = M.zero
    · subst hs
      have hS1 : S = 1 := hS.eq_of_apply_eq hAP.isProclus hAP.isPlaneLiner.ge isTranslation_one hS0
      intro p
      rw [hS1, LinerEquiv.one_apply, Ternar.plus, M.t1_one_right]
      rfl
    have hSne : S ≠ 1 := fun h => hs (congrArg Prod.snd (h ▸ hS0)).symm
    have hvert : ∀ c : R, S '' TernarPlane.vertLine M c = TernarPlane.vertLine M c := by
      intro c
      have hL0 : TernarPlane.vertLine M M.zero ∈ orbitLines S := by
        refine ⟨(M.zero, M.zero), ?_⟩
        rw [hS0, TernarPlane.line_eq_vertLine M (Ne.symm hs)]
      have hpar : IsParallel (S '' TernarPlane.vertLine M c) (TernarPlane.vertLine M c) :=
        hS.isDilation _ (TernarPlane.isLine_vertLine M c)
      set p₀ : TernarPlane M := (c, M.zero)
      have hpar_orb : IsParallel (line p₀ (S p₀)) (TernarPlane.vertLine M M.zero) :=
        hS.orbitLines_isParallel hAP.isKRanked_three hSne
          (line_mem_orbitLines S p₀) hL0
      have hline_c : line p₀ (S p₀) = TernarPlane.vertLine M c := by
        have h2 := hAP.isParallel_trans
          ⟨p₀, S p₀, (hS.apply_ne_self hSne p₀).symm, rfl⟩
          (TernarPlane.isLine_vertLine M M.zero) (TernarPlane.isLine_vertLine M c)
          hpar_orb (TernarPlane.isParallel_vertLine M h3 M.zero c)
        exact ((hAP.isParallel_iff ⟨p₀, S p₀, (hS.apply_ne_self hSne p₀).symm, rfl⟩
          (TernarPlane.isLine_vertLine M c)).mp h2).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left p₀ (S p₀)) (rfl : p₀.1 = c))
      have hSc : S p₀ ∈ TernarPlane.vertLine M c := hline_c ▸ refl_right p₀ (S p₀)
      exact ((hAP.isParallel_iff ((S.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M c))
        (TernarPlane.isLine_vertLine M c)).mp hpar).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp ⟨(c, M.zero), rfl, rfl⟩ hSc)
    have hdiag : S '' TernarPlane.nonVertLine M M.one M.zero =
        TernarPlane.nonVertLine M M.one s := by
      have hpar := hS.isDilation _ (TernarPlane.isLine_nonVertLine M M.one M.zero)
      obtain ⟨c, hc⟩ := TernarPlane.eq_nonVertLine_of_isParallel M h3
        ((S.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.one M.zero))
        M.one M.zero hpar
      have h0 : (M.zero, s) ∈ TernarPlane.nonVertLine M M.one c := by
        rw [← hc, ← hS0]
        exact ⟨(M.zero, M.zero), (M.t1_zero_left M.one M.zero).symm, rfl⟩
      have hcs : s = c := h0.trans (M.t1_zero_left M.one c)
      rw [hc, hcs]
    intro ⟨x, y⟩
    have hSyy : S (y, y) = (y, M.plus y s) := by
      have h1 : S (y, y) ∈ TernarPlane.vertLine M y := by
        rw [← hvert y]; exact ⟨(y, y), rfl, rfl⟩
      have h2 : S (y, y) ∈ TernarPlane.nonVertLine M M.one s := by
        rw [← hdiag]; exact ⟨(y, y), (M.t1_one_right y).symm, rfl⟩
      have h1' : (S (y, y)).1 = y := h1
      have h2' : (S (y, y)).2 = M.T (S (y, y)).1 M.one s := h2
      exact Prod.ext h1' (h2'.trans (congrArg (fun t => M.T t M.one s) h1'))
    have hhor : S '' TernarPlane.nonVertLine M M.zero y =
        TernarPlane.nonVertLine M M.zero (M.plus y s) := by
      have hpar := hS.isDilation _ (TernarPlane.isLine_nonVertLine M M.zero y)
      obtain ⟨c, hc⟩ := TernarPlane.eq_nonVertLine_of_isParallel M h3
        ((S.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero y))
        M.zero y hpar
      have hmem : (y, M.plus y s) ∈ TernarPlane.nonVertLine M M.zero c := by
        rw [← hc, ← hSyy]
        exact ⟨(y, y), (M.t1_zero_right y y).symm, rfl⟩
      have hce : M.plus y s = c := hmem.trans (M.t1_zero_right y c)
      rw [hc, hce]
    have h1 : S (x, y) ∈ TernarPlane.vertLine M x := by
      rw [← hvert x]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : S (x, y) ∈ TernarPlane.nonVertLine M M.zero (M.plus y s) := by
      rw [← hhor]; exact ⟨(x, y), (M.t1_zero_right x y).symm, rfl⟩
    exact Prod.ext h1 (by change (S (x, y)).2 = M.plus y s; rw [h2, M.t1_zero_right])
  tfae_have 2 → 3 := by
    rintro ⟨S, hS, hSfun⟩ x a b
    have hpar := hS.isDilation _ (TernarPlane.isLine_nonVertLine M a b)
    obtain ⟨c, hc⟩ := TernarPlane.eq_nonVertLine_of_isParallel M h3
      ((S.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a b)) a b hpar
    have h0 : (M.zero, M.plus b s) ∈ TernarPlane.nonVertLine M a c := by
      rw [← hc]
      refine ⟨(M.zero, b), (M.t1_zero_left a b).symm, ?_⟩
      exact hSfun (M.zero, b)
    have hce : M.plus b s = c := h0.trans (M.t1_zero_left a c)
    have hx : (x, M.plus (M.T x a b) s) ∈ TernarPlane.nonVertLine M a (M.plus b s) := by
      rw [hce, ← hc]
      exact ⟨(x, M.T x a b), rfl, hSfun (x, M.T x a b)⟩
    exact hx.symm
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M => (p.1, M.plus p.2 s)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx : x₁ = x₂ := congrArg Prod.fst heq
        have hy : M.plus y₁ s = M.plus y₂ s := congrArg Prod.snd heq
        exact Prod.ext hx ((M.operations_properties.1.2.1 s (M.plus y₂ s)).unique hy rfl)
      · intro ⟨x, y⟩
        obtain ⟨y₀, hy₀, _⟩ := M.operations_properties.1.2.1 s y
        exact ⟨(x, y₀), Prod.ext rfl hy₀⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_line : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv '' L) ∧
        IsParallel (eqv '' L) L := by
      intro L hL
      rcases (TernarPlane.isLine_iff M L).mp hL with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
      · have heq : eqv '' TernarPlane.vertLine M c = TernarPlane.vertLine M c := by
          ext p
          simp only [Set.mem_image]
          constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : q.1 = p.1 := by rw [← hqp]; rfl
            exact hx.symm.trans hq
          · intro hp
            obtain ⟨y₀, hy₀, _⟩ := M.operations_properties.1.2.1 s p.2
            exact ⟨(p.1, y₀), hp, Prod.ext rfl hy₀⟩
        rw [heq]
        exact ⟨TernarPlane.isLine_vertLine M c, isParallel_refl _⟩
      · have heq : eqv '' TernarPlane.nonVertLine M a b =
            TernarPlane.nonVertLine M a (M.plus b s) := by
          ext p
          simp only [Set.mem_image]
          constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : q.1 = p.1 := by rw [← hqp]; rfl
            have hy : M.plus q.2 s = p.2 := by rw [← hqp]; rfl
            change p.2 = M.T p.1 a (M.plus b s)
            rw [← hy, hq, ← hx, hT q.1 a b]
          · intro hp
            refine ⟨(p.1, M.T p.1 a b), rfl, Prod.ext rfl ?_⟩
            change M.plus (M.T p.1 a b) s = p.2
            rw [← hT p.1 a b, ← hp]
        rw [heq]
        exact ⟨TernarPlane.isLine_nonVertLine M a (M.plus b s),
          TernarPlane.isParallel_nonVertLine M h3 a (M.plus b s) b⟩
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 3 2).mp (fun L hL => (himg_line L hL).1)
    let S : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    have hSdil : IsDilation S := fun L hL => (himg_line L hL).2
    have hStra : IsTranslation S := by
      refine ⟨hSdil, ?_⟩
      by_cases hs : s = M.zero
      · left
        ext ⟨x, y⟩
        change (x, M.plus y s) = (x, y)
        rw [hs, Ternar.plus, M.t1_one_right]
      · right
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hfix
        have hy : M.plus p.2 s = p.2 := congrArg Prod.snd hfix
        exact hs ((M.operations_properties.1.2.2 p.2 p.2).unique hy (M.t1_one_right p.2))
    refine ⟨S, hStra, Prod.ext rfl ?_⟩
    change M.plus M.zero s = s
    exact M.t1_zero_left M.one s
  tfae_finish

/-- Proposition 32.3.5 (4): vertical translation identity implies `x ⊕ s = x + s`. -/
lemma Ternar.puls_eq_plus_of_vertTranslation {s : R}
    (h : ∀ x a b : R, M.T x a (M.plus b s) = M.plus (M.T x a b) s) (x : R) :
    M.puls x s = M.plus x s := by
  calc M.puls x s = M.T M.one x (M.plus M.zero s) := by
        rw [Ternar.puls, Ternar.plus, M.t1_zero_left]
    _ = M.plus (M.T M.one x M.zero) s := h M.one x M.zero
    _ = M.plus x s := by rw [M.t1_one_left]

/-- Proposition 32.3.6: Algebraic characterization of horizontal translations of `TernarPlane M`. -/
theorem Ternar.horizTranslation_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (s : R) :
    List.TFAE [
      ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsTranslation S ∧ S (M.zero, M.zero) = (s, M.zero),
      ∃ S : LinerEquiv (TernarPlane M) (TernarPlane M),
        IsTranslation S ∧ ∀ p : TernarPlane M, S p = (M.plus p.1 s, p.2),
      ∀ x a b : R, M.T (M.plus x s) a b = M.T x a (M.T s a b)
    ] := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  tfae_have 1 → 2 := by
    rintro ⟨S, hS, hS0⟩
    refine ⟨S, hS, ?_⟩
    by_cases hs : s = M.zero
    · subst hs
      have hS1 : S = 1 := hS.eq_of_apply_eq hAP.isProclus hAP.isPlaneLiner.ge isTranslation_one hS0
      intro p
      rw [hS1, LinerEquiv.one_apply, Ternar.plus, M.t1_one_right]
      rfl
    have hSne : S ≠ 1 := fun h => hs (congrArg Prod.fst (h ▸ hS0)).symm
    have hhor : ∀ b : R, S '' TernarPlane.nonVertLine M M.zero b =
        TernarPlane.nonVertLine M M.zero b := by
      intro b
      have hL0 : TernarPlane.nonVertLine M M.zero M.zero ∈ orbitLines S := by
        refine ⟨(M.zero, M.zero), ?_⟩
        rw [hS0]
        have h1 : (M.zero, M.zero) = (M.zero, M.T M.zero M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
        have h2 : (s, M.zero) = (s, M.T s M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right s M.zero).symm
        rw [h1, h2]
        exact (TernarPlane.line_eq_nonVertLine M (Ne.symm hs)).symm
      have hpar : IsParallel (S '' TernarPlane.nonVertLine M M.zero b)
          (TernarPlane.nonVertLine M M.zero b) :=
        hS.isDilation _ (TernarPlane.isLine_nonVertLine M M.zero b)
      set p₀ : TernarPlane M := (M.zero, b)
      have hpar_orb : IsParallel (line p₀ (S p₀))
          (TernarPlane.nonVertLine M M.zero M.zero) :=
        hS.orbitLines_isParallel hAP.isKRanked_three hSne
          (line_mem_orbitLines S p₀) hL0
      have hline_b : line p₀ (S p₀) = TernarPlane.nonVertLine M M.zero b := by
        have hLp₀ : IsLine (line p₀ (S p₀)) := ⟨p₀, S p₀, (hS.apply_ne_self hSne p₀).symm, rfl⟩
        have h2 := hAP.isParallel_trans hLp₀
          (TernarPlane.isLine_nonVertLine M M.zero M.zero)
          (TernarPlane.isLine_nonVertLine M M.zero b)
          hpar_orb (TernarPlane.isParallel_nonVertLine M h3 M.zero M.zero b)
        exact ((hAP.isParallel_iff hLp₀ (TernarPlane.isLine_nonVertLine M M.zero b)).mp h2)
          |>.resolve_right (fun hemp =>
            not_mem_of_inter_eq_empty hemp (refl_left p₀ (S p₀)) (M.t1_zero_right M.zero b).symm)
      have hSb : S p₀ ∈ TernarPlane.nonVertLine M M.zero b := hline_b ▸ refl_right p₀ (S p₀)
      exact ((hAP.isParallel_iff
        ((S.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero b))
        (TernarPlane.isLine_nonVertLine M M.zero b)).mp hpar).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp
          ⟨(M.zero, b), (M.t1_zero_right M.zero b).symm, rfl⟩ hSb)
    have hdiag_inv : (S⁻¹ : LinerEquiv _ _) '' TernarPlane.nonVertLine M M.one M.zero =
        TernarPlane.nonVertLine M M.one s := by
      have hSinv : IsTranslation S⁻¹ :=
        (traSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hAP.isPlaneLiner.ge)
          |>.inv_mem hS
      have hpar := hSinv.isDilation _ (TernarPlane.isLine_nonVertLine M M.one M.zero)
      obtain ⟨c, hc⟩ := TernarPlane.eq_nonVertLine_of_isParallel M h3
        ((S⁻¹.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.one M.zero))
        M.one M.zero hpar
      have hS0' : S⁻¹ (s, M.zero) = (M.zero, M.zero) := by
        change S.symm (s, M.zero) = (M.zero, M.zero)
        rw [← hS0]
        exact S.symm_apply_apply (M.zero, M.zero)
      have hhor_inv : ∀ b : R, (S⁻¹ : LinerEquiv _ _) '' TernarPlane.nonVertLine M M.zero b =
          TernarPlane.nonVertLine M M.zero b := by
        intro b
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          have hq' : q ∈ S '' TernarPlane.nonVertLine M M.zero b := (hhor b).symm ▸ hq
          rcases hq' with ⟨r, hr, rfl⟩
          rwa [LinerEquiv.inv_apply, S.symm_apply_apply]
        · intro hp
          refine ⟨S p, ?_, by rw [LinerEquiv.inv_apply, S.symm_apply_apply]⟩
          rw [← hhor b]
          exact ⟨p, hp, rfl⟩
      have hvert_s : (S⁻¹ : LinerEquiv _ _) '' TernarPlane.vertLine M s =
          TernarPlane.vertLine M M.zero := by
        have hpar_v := hSinv.isDilation _ (TernarPlane.isLine_vertLine M s)
        obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel M h3
          ((S⁻¹.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M s)) s hpar_v
        have hmem : (M.zero, M.zero) ∈ TernarPlane.vertLine M d := by
          rw [← hd, ← hS0']; exact ⟨(s, M.zero), rfl, rfl⟩
        have hde : M.zero = d := hmem
        rw [hd, ← hde]
      have hSinv_ss : S⁻¹ (s, s) = (M.zero, s) := by
        have h1 : S⁻¹ (s, s) ∈ TernarPlane.vertLine M M.zero := by
          rw [← hvert_s]; exact ⟨(s, s), rfl, rfl⟩
        have h2 : S⁻¹ (s, s) ∈ TernarPlane.nonVertLine M M.zero s := by
          rw [← hhor_inv s]; exact ⟨(s, s), (M.t1_zero_right s s).symm, rfl⟩
        exact Prod.ext h1 (by change (S⁻¹ (s, s)).2 = s; rw [h2, M.t1_zero_right])
      have h0s : (M.zero, s) ∈ TernarPlane.nonVertLine M M.one c := by
        rw [← hc, ← hSinv_ss]
        exact ⟨(s, s), (M.t1_one_right s).symm, rfl⟩
      have hcs : s = c := h0s.trans (M.t1_zero_left M.one c)
      rw [hc, hcs]
    intro ⟨x, y⟩
    have hpar_vx := hS.isDilation _ (TernarPlane.isLine_vertLine M x)
    obtain ⟨z, hz⟩ := TernarPlane.eq_vertLine_of_isParallel M h3
      ((S.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)) x hpar_vx
    have hSinv_zz : S⁻¹ (z, z) = (x, z) := by
      have h1 : S⁻¹ (z, z) ∈ TernarPlane.vertLine M x := by
        have hmem : (z, z) ∈ S '' TernarPlane.vertLine M x := hz.symm ▸ (rfl : z = z)
        rcases hmem with ⟨q, hq, hqz⟩
        change S.symm (z, z) ∈ TernarPlane.vertLine M x
        rw [← hqz, S.symm_apply_apply]
        exact hq
      have h2 : S⁻¹ (z, z) ∈ TernarPlane.nonVertLine M M.zero z := by
        have hmem : (z, z) ∈ S '' TernarPlane.nonVertLine M M.zero z :=
          (hhor z).symm ▸ (M.t1_zero_right z z).symm
        rcases hmem with ⟨q, hq, hqz⟩
        change S.symm (z, z) ∈ TernarPlane.nonVertLine M M.zero z
        rw [← hqz, S.symm_apply_apply]
        exact hq
      exact Prod.ext h1 (by change (S⁻¹ (z, z)).2 = z; rw [h2, M.t1_zero_right])
    have hzx : z = M.plus x s := by
      have hmem : (x, z) ∈ TernarPlane.nonVertLine M M.one s := by
        rw [← hdiag_inv, ← hSinv_zz]
        exact ⟨(z, z), (M.t1_one_right z).symm, rfl⟩
      exact hmem
    have h1 : S (x, y) ∈ TernarPlane.vertLine M (M.plus x s) := by
      rw [← hzx, ← hz]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : S (x, y) ∈ TernarPlane.nonVertLine M M.zero y := by
      rw [← hhor y]; exact ⟨(x, y), (M.t1_zero_right x y).symm, rfl⟩
    exact Prod.ext h1 (by change (S (x, y)).2 = y; rw [h2, M.t1_zero_right])
  tfae_have 2 → 3 := by
    rintro ⟨S, hS, hSfun⟩ x a b
    have hSinv : IsTranslation S⁻¹ :=
      (traSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hAP.isPlaneLiner.ge)
        |>.inv_mem hS
    have hpar := hSinv.isDilation _ (TernarPlane.isLine_nonVertLine M a b)
    obtain ⟨c, hc⟩ := TernarPlane.eq_nonVertLine_of_isParallel M h3
      ((S⁻¹.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a b)) a b hpar
    set p0 : TernarPlane M := (M.zero, M.T s a b)
    set q0 : TernarPlane M := (s, M.T s a b)
    have hS0 : S p0 = q0 := by
      rw [hSfun p0]
      exact Prod.ext (M.t1_zero_left M.one s) rfl
    have h0 : p0 ∈ TernarPlane.nonVertLine M a c := by
      rw [← hc]
      refine ⟨q0, rfl, ?_⟩
      change S.symm q0 = p0
      rw [← hS0, S.symm_apply_apply]
    have hce : M.T s a b = c := h0.trans (M.t1_zero_left a c)
    set px : TernarPlane M := (x, M.T (M.plus x s) a b)
    set qx : TernarPlane M := (M.plus x s, M.T (M.plus x s) a b)
    have hx : px ∈ TernarPlane.nonVertLine M a (M.T s a b) := by
      rw [hce, ← hc]
      refine ⟨qx, rfl, ?_⟩
      change S.symm qx = px
      have hSpx : S px = qx := hSfun px
      rw [← hSpx, S.symm_apply_apply]
    exact hx
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M => (M.plus p.1 s, p.2)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx : M.plus x₁ s = M.plus x₂ s := congrArg Prod.fst heq
        have hy : y₁ = y₂ := congrArg Prod.snd heq
        exact Prod.ext ((M.operations_properties.1.2.1 s (M.plus x₂ s)).unique hx rfl) hy
      · intro ⟨x, y⟩
        obtain ⟨x₀, hx₀, _⟩ := M.operations_properties.1.2.1 s x
        exact ⟨(x₀, y), Prod.ext hx₀ rfl⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_pre : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv ⁻¹' L) ∧
        IsParallel (eqv ⁻¹' L) L := by
      intro L hL
      rcases (TernarPlane.isLine_iff M L).mp hL with ⟨c, rfl⟩ | ⟨a, b, rfl⟩
      · obtain ⟨d, hd, _⟩ := M.operations_properties.1.2.1 s c
        have heq : eqv ⁻¹' TernarPlane.vertLine M c = TernarPlane.vertLine M d := by
          ext ⟨x, y⟩
          change M.plus x s = c ↔ x = d
          exact ⟨fun hx => (M.operations_properties.1.2.1 s c).unique hx hd,
            fun hx => hx ▸ hd⟩
        rw [heq]
        exact ⟨TernarPlane.isLine_vertLine M d, TernarPlane.isParallel_vertLine M h3 d c⟩
      · have heq : eqv ⁻¹' TernarPlane.nonVertLine M a b =
            TernarPlane.nonVertLine M a (M.T s a b) := by
          ext ⟨x, y⟩
          change y = M.T (M.plus x s) a b ↔ y = M.T x a (M.T s a b)
          rw [hT x a b]
        rw [heq]
        exact ⟨TernarPlane.isLine_nonVertLine M a (M.T s a b),
          TernarPlane.isParallel_nonVertLine M h3 a (M.T s a b) b⟩
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 4 2).mp (fun L hL => (himg_pre L hL).1)
    let S : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    have hSinv_dil : IsDilation S⁻¹ := by
      intro L hL
      have himg : (S⁻¹ : LinerEquiv _ _) '' L = eqv ⁻¹' L := by
        ext p
        simp only [Set.mem_image, Set.mem_preimage, LinerEquiv.inv_apply]
        constructor
        · rintro ⟨q, hq, rfl⟩; change eqv (eqv.symm q) ∈ L; rwa [eqv.apply_symm_apply]
        · intro hp; exact ⟨eqv p, hp, eqv.symm_apply_apply p⟩
      rw [himg]
      exact (himg_pre L hL).2
    have hSdil : IsDilation S := by
      have := hSinv_dil.inv
      rwa [inv_inv] at this
    have hStra : IsTranslation S := by
      refine ⟨hSdil, ?_⟩
      by_cases hs : s = M.zero
      · left
        ext ⟨x, y⟩
        change (M.plus x s, y) = (x, y)
        rw [hs, Ternar.plus, M.t1_one_right]
      · right
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hfix
        have hx : M.plus p.1 s = p.1 := congrArg Prod.fst hfix
        exact hs ((M.operations_properties.1.2.2 p.1 p.1).unique hx (M.t1_one_right p.1))
    refine ⟨S, hStra, Prod.ext ?_ rfl⟩
    change M.plus M.zero s = s
    exact M.t1_zero_left M.one s
  tfae_finish

end TernarPlaneTranslations

/-! ### Translation ternars and Veblen–Wedderburn (32.3.7–32.3.16) -/

namespace Ternar

variable {R : Type u}

/-- Definition 32.3.7: Vertical-translation, horizontal-translation, and translation ternars. -/
def IsVertTranslation (M : Ternar R) : Prop :=
  ∀ x a b s : R, M.T x a (M.plus b s) = M.plus (M.T x a b) s

def IsHorizTranslation (M : Ternar R) : Prop :=
  ∀ x a b s : R, M.T (M.plus x s) a b = M.T x a (M.T s a b)

def IsTranslation (M : Ternar R) : Prop :=
  M.IsVertTranslation ∧ M.IsHorizTranslation

/-- Proposition 32.3.8: Every vertical-translation ternar is linear and `plus = puls`. -/
theorem IsVertTranslation.isLinear_and_isPlusEqPuls {M : Ternar R} (h : M.IsVertTranslation) :
    M.IsLinear ∧ M.IsPlusEqPuls := by
  have hlin2 : ∀ x a s : R, M.T x a s = M.plus (M.dot x a) s := fun x a s => by
    calc M.T x a s = M.T x a (M.plus M.zero s) := by rw [Ternar.plus, M.t1_zero_left]
      _ = M.plus (M.T x a M.zero) s := h x a M.zero s
      _ = M.plus (M.dot x a) s := rfl
  have hlin : M.IsLinear := (M.isLinear_tfae.out 2 1).mp hlin2
  have h4 := (M.isLinear_tfae.out 1 4).mp hlin
  exact ⟨hlin, h4.1⟩

/-- Proposition 32.3.11: Every horizontal-translation ternar is associative-plus. -/
theorem IsHorizTranslation.isAssocPlus {M : Ternar R} (h : M.IsHorizTranslation) :
    M.IsAssocPlus := fun x y z => h x M.one z y

/-- Proposition 32.3.12: A linear ternar is horizontal-translation iff it is right-distributive
and associative-plus. -/
theorem isHorizTranslation_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :
    M.IsHorizTranslation ↔ M.IsRightDistrib ∧ M.IsAssocPlus := by
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  constructor
  · intro hHT
    refine ⟨fun x y a => ?_, hHT.isAssocPlus⟩
    calc M.dot (M.plus x y) a = M.T (M.plus x y) a M.zero := rfl
      _ = M.T x a (M.T y a M.zero) := hHT x a M.zero y
      _ = M.plus (M.dot x a) (M.dot y a) := hL x a (M.dot y a)
  · rintro ⟨hRD, hAP⟩ x a b s
    rw [hL, hL, hL]
    exact (congrArg (fun z => M.plus z b) (hRD x s a)).trans (hAP (M.dot x a) (M.dot s a) b)

end Ternar

section BasedTernarTranslations

variable {X : Type u} [Liner X]

/-- Helper: transporting translations across `B.coordChartEquiv hAP`. -/
private lemma AffineBase.isVertTranslation_iff_ternarPlane (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsVertTranslation ↔
      ∀ s : B.diag hAP, ∃ S : LinerEquiv (TernarPlane (B.toTernar hAP))
        (TernarPlane (B.toTernar hAP)),
        IsTranslation S ∧ S ((B.toTernar hAP).zero, (B.toTernar hAP).zero) =
          ((B.toTernar hAP).zero, s) := by
  let C := B.coordChartEquiv hAP
  constructor
  · intro hV s
    set y := C.symm ((B.toTernar hAP).zero, s)
    have hy : y ∈ line B.o B.w := by
      have hmem : C y ∈ C '' line B.o B.w := by
        change B.coordChart hAP y ∈ B.coordChart hAP '' line B.o B.w
        rw [B.coordChart_image_vertAxis hAP]
        have : C y = ((B.toTernar hAP).zero, s) := C.apply_symm_apply _
        exact congrArg Prod.fst this
      rcases hmem with ⟨q, hq, hqy⟩
      exact C.injective hqy ▸ hq
    obtain ⟨T, hT, hTo⟩ := hV y hy
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans T.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans T.map_L_iff).trans C.symm.map_L_iff }
    have hSdil : IsDilation S := by
      intro L hL
      have h1 : IsParallel (T '' (C.symm '' L)) (C.symm '' L) :=
        hT.isDilation _ ((C.symm.isLine_image_iff L).mpr hL)
      have h2 := C.isParallel_image h1
      have h3 : C '' (C.symm '' L) = L := C.image_symm_image L
      have h4 : C '' (T '' (C.symm '' L)) = S '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨T (C.symm t), ⟨C.symm t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3, h4] at h2
    have hStra : IsTranslation S := by
      refine ⟨hSdil, ?_⟩
      rcases hT.2 with rfl | hemp
      · left; ext p; exact C.apply_symm_apply p
      · right
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hfix
        have hTfix : T (C.symm p) = C.symm p := C.injective (hfix.trans (C.apply_symm_apply p).symm)
        have hmem : C.symm p ∈ fixSet T := hTfix
        rw [hemp] at hmem; exact hmem
    refine ⟨S, hStra, ?_⟩
    change C (T (C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero))) =
      ((B.toTernar hAP).zero, s)
    have hCo : C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero) = B.o :=
      C.injective ((C.apply_symm_apply _).trans (B.coordChart_o hAP).symm)
    rw [hCo, hTo]
    exact C.apply_symm_apply _
  · intro hV y hy
    have hyx : B.coordX hAP y = (B.toTernar hAP).zero := by
      have hmem : B.coordChart hAP y ∈ B.coordChart hAP '' line B.o B.w := ⟨y, hy, rfl⟩
      rw [B.coordChart_image_vertAxis hAP] at hmem
      exact hmem
    obtain ⟨S, hS, hS0⟩ := hV (B.coordY hAP y)
    let T : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hTdil : IsDilation T := by
      intro L hL
      have h1 : IsParallel (S '' (C '' L)) (C '' L) :=
        hS.isDilation _ ((C.isLine_image_iff L).mpr hL)
      have h2 := C.symm.isParallel_image h1
      have h3 : C.symm '' (C '' L) = L := C.symm.image_symm_image L
      have h4 : C.symm '' (S '' (C '' L)) = T '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨S (C t), ⟨C t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3, h4] at h2
    have hTtra : IsTranslation T := by
      refine ⟨hTdil, ?_⟩
      rcases hS.2 with rfl | hemp
      · left; ext p; exact C.symm_apply_apply p
      · right
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hfix
        have hSfix : S (C p) = C p := C.symm.injective (hfix.trans (C.symm_apply_apply p).symm)
        have hmem : C p ∈ fixSet S := hSfix
        rw [hemp] at hmem; exact hmem
    refine ⟨T, hTtra, ?_⟩
    change C.symm (S (C B.o)) = y
    apply C.injective
    rw [C.apply_symm_apply]
    have hCo : C B.o = ((B.toTernar hAP).zero, (B.toTernar hAP).zero) := B.coordChart_o hAP
    rw [hCo, hS0]
    exact Prod.ext hyx.symm rfl

private lemma AffineBase.isHorizTranslation_iff_ternarPlane (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    B.IsHorizTranslation ↔
      ∀ s : B.diag hAP, ∃ S : LinerEquiv (TernarPlane (B.toTernar hAP))
        (TernarPlane (B.toTernar hAP)),
        IsTranslation S ∧ S ((B.toTernar hAP).zero, (B.toTernar hAP).zero) =
          (s, (B.toTernar hAP).zero) := by
  let C := B.coordChartEquiv hAP
  constructor
  · intro hH s
    set x := C.symm (s, (B.toTernar hAP).zero)
    have hx : x ∈ line B.o B.u := by
      have hmem : C x ∈ C '' line B.o B.u := by
        change B.coordChart hAP x ∈ B.coordChart hAP '' line B.o B.u
        rw [B.coordChart_image_horizAxis hAP]
        have : C x = (s, (B.toTernar hAP).zero) := C.apply_symm_apply _
        exact congrArg Prod.snd this
      rcases hmem with ⟨q, hq, hqx⟩
      exact C.injective hqx ▸ hq
    obtain ⟨T, hT, hTo⟩ := hH x hx
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans T.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans T.map_L_iff).trans C.symm.map_L_iff }
    have hSdil : IsDilation S := by
      intro L hL
      have h1 : IsParallel (T '' (C.symm '' L)) (C.symm '' L) :=
        hT.isDilation _ ((C.symm.isLine_image_iff L).mpr hL)
      have h2 := C.isParallel_image h1
      have h3 : C '' (C.symm '' L) = L := C.image_symm_image L
      have h4 : C '' (T '' (C.symm '' L)) = S '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨T (C.symm t), ⟨C.symm t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3, h4] at h2
    have hStra : IsTranslation S := by
      refine ⟨hSdil, ?_⟩
      rcases hT.2 with rfl | hemp
      · left; ext p; exact C.apply_symm_apply p
      · right
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hfix
        have hTfix : T (C.symm p) = C.symm p := C.injective (hfix.trans (C.apply_symm_apply p).symm)
        have hmem : C.symm p ∈ fixSet T := hTfix
        rw [hemp] at hmem; exact hmem
    refine ⟨S, hStra, ?_⟩
    change C (T (C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero))) =
      (s, (B.toTernar hAP).zero)
    have hCo : C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero) = B.o :=
      C.injective ((C.apply_symm_apply _).trans (B.coordChart_o hAP).symm)
    rw [hCo, hTo]
    exact C.apply_symm_apply _
  · intro hH x hx
    have hxy : B.coordY hAP x = (B.toTernar hAP).zero := by
      have hmem : B.coordChart hAP x ∈ B.coordChart hAP '' line B.o B.u := ⟨x, hx, rfl⟩
      rw [B.coordChart_image_horizAxis hAP] at hmem
      exact hmem
    obtain ⟨S, hS, hS0⟩ := hH (B.coordX hAP x)
    let T : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hTdil : IsDilation T := by
      intro L hL
      have h1 : IsParallel (S '' (C '' L)) (C '' L) :=
        hS.isDilation _ ((C.isLine_image_iff L).mpr hL)
      have h2 := C.symm.isParallel_image h1
      have h3 : C.symm '' (C '' L) = L := C.symm.image_symm_image L
      have h4 : C.symm '' (S '' (C '' L)) = T '' L := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, ⟨r, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨S (C t), ⟨C t, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      rwa [h3, h4] at h2
    have hTtra : IsTranslation T := by
      refine ⟨hTdil, ?_⟩
      rcases hS.2 with rfl | hemp
      · left; ext p; exact C.symm_apply_apply p
      · right
        ext p
        simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
        intro hfix
        have hSfix : S (C p) = C p := C.symm.injective (hfix.trans (C.symm_apply_apply p).symm)
        have hmem : C p ∈ fixSet S := hSfix
        rw [hemp] at hmem; exact hmem
    refine ⟨T, hTtra, ?_⟩
    change C.symm (S (C B.o)) = x
    apply C.injective
    rw [C.apply_symm_apply]
    have hCo : C B.o = ((B.toTernar hAP).zero, (B.toTernar hAP).zero) := B.coordChart_o hAP
    rw [hCo, hS0]
    exact Prod.ext rfl hxy.symm

private lemma AffineBase.exists_third_diag (B : AffineBase X) (hAP : IsAffinePlane X) :
    ∃ c : B.diag hAP, c ≠ (B.toTernar hAP).zero ∧ c ≠ (B.toTernar hAP).one := by
  obtain ⟨c, hc, hco, hce⟩ := hAP.isLong_three.exists_third_point (B.o_ne_diunit hAP)
  exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h), fun h => hce (congrArg Subtype.val h)⟩

/-- Theorem 32.3.9: Characterization of vertical-translation based affine planes. -/
theorem AffineBase.isVertTranslation_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsVertTranslation,
      (B.toTernar hAP).IsVertTranslation,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocPlus,
      (B.toTernar hAP).IsLinear ∧ IsAssocOp (B.toTernar hAP).puls
    ] := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag hAP
  tfae_have 1 ↔ 2 := by
    rw [B.isVertTranslation_iff_ternarPlane hAP]
    constructor
    · intro h x a b s
      have h3' := ((M.vertTranslation_tfae h3 s).out 1 3).mp (h s)
      exact h3' x a b
    · intro h s
      exact ((M.vertTranslation_tfae h3 s).out 3 1).mp (fun x a b => h x a b s)
  tfae_have 2 → 3 := fun h =>
    ⟨h.isLinear_and_isPlusEqPuls.1, fun x b s => (h x M.one b s).symm⟩
  tfae_have 3 ↔ 4 := by
    constructor
    · rintro ⟨hLin, hAP'⟩
      have h4 := (M.isLinear_tfae.out 1 4).mp hLin
      have hpp : ∀ x y, M.plus x y = M.puls x y := h4.1
      refine ⟨hLin, fun x y z => ?_⟩
      simp only [← hpp]
      exact hAP' x y z
    · rintro ⟨hLin, hAP'⟩
      have h4 := (M.isLinear_tfae.out 1 4).mp hLin
      have hpp : ∀ x y, M.plus x y = M.puls x y := h4.1
      refine ⟨hLin, fun x y z => ?_⟩
      change M.plus (M.plus x y) z = M.plus x (M.plus y z)
      simp only [hpp]
      exact hAP' x y z
  tfae_have 3 → 2 := by
    rintro ⟨hLin, hAP'⟩ x a b s
    have hL := (M.isLinear_tfae.out 1 2).mp hLin
    rw [hL, hL]
    exact (hAP' (M.dot x a) b s).symm
  tfae_finish

/-- Theorem 32.3.10: A based affine plane is horizontal-translation iff its ternar is
horizontal-translation. -/
theorem AffineBase.isHorizTranslation_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsHorizTranslation ↔ (B.toTernar hAP).IsHorizTranslation := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag hAP
  rw [B.isHorizTranslation_iff_ternarPlane hAP]
  constructor
  · intro h x a b s
    have h3' := ((M.horizTranslation_tfae h3 s).out 1 3).mp (h s)
    exact h3' x a b
  · intro h s
    exact ((M.horizTranslation_tfae h3 s).out 3 1).mp (fun x a b => h x a b s)

/-- Theorem 32.3.13 (Veblen–Wedderburn, 1907): Characterization of translation affine planes. -/
theorem AffineBase.isTranslationLiner_ternar_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      IsTranslationLiner X,
      B.IsHorizTranslation ∧ B.IsVertTranslation,
      (B.toTernar hAP).IsTranslation,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsHorizTranslation,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssocPlus,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsQuasiField
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := (B.isTranslationLiner_tfae hAP).out 1 2
  tfae_have 2 ↔ 3 := by
    have hV := (B.isVertTranslation_tfae hAP).out 1 2
    rw [B.isHorizTranslation_iff_ternar hAP, hV]
    exact and_comm
  tfae_have 3 → 4 := fun ⟨hV, hH⟩ => ⟨hV.isLinear_and_isPlusEqPuls.1, hH⟩
  tfae_have 4 ↔ 5 := by
    constructor
    · rintro ⟨hL, hH⟩
      exact ⟨hL, (M.isHorizTranslation_iff_of_isLinear hL).mp hH⟩
    · rintro ⟨hL, hRD, hA⟩
      exact ⟨hL, (M.isHorizTranslation_iff_of_isLinear hL).mpr ⟨hRD, hA⟩⟩
  tfae_have 5 → 3 := by
    rintro ⟨hL, hRD, hA⟩
    have hV := (B.isVertTranslation_tfae hAP).out 3 2
    exact ⟨hV.mp ⟨hL, hA⟩, (M.isHorizTranslation_iff_of_isLinear hL).mpr ⟨hRD, hA⟩⟩
  tfae_have 5 ↔ 6 := by
    constructor
    · rintro ⟨hL, hRD, hA⟩
      have hL' := (M.isLinear_tfae.out 1 2).mp hL
      have hBL : M.toBiloop.IsLinear :=
        ⟨M, funext₂ (fun x a => funext (fun b => hL' x a b)), rfl, rfl⟩
      exact ⟨hL, hBL, hRD, hA⟩
    · rintro ⟨hL, _, hRD, hA⟩
      exact ⟨hL, hRD, hA⟩
  tfae_finish

end BasedTernarTranslations

/-! ### Translation group of a translation ternar (32.3.14–32.3.16) -/

section TranslationGroup

variable {R : Type u} (M : Ternar R)

/-- Proposition 32.3.14: Translations of the coordinate plane of a translation ternar. -/
theorem Ternar.isTranslation_iff_of_isTranslation (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (hTr : M.IsTranslation) (F : LinerEquiv (TernarPlane M) (TernarPlane M)) :
    Liner.IsTranslation F ↔ ∃ s t : R, ∀ p : TernarPlane M, F p = (M.plus p.1 s, M.plus p.2 t) := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  have hPA : IsProaffine (TernarPlane M) := isProaffine_of_isAffine hAP.isAffine
  have hReg : IsRegular (TernarPlane M) := hAP.isRegular
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set (TernarPlane M)) := hAP.isPlaneLiner.ge
  constructor
  · intro hF
    set s := (F (M.zero, M.zero)).1
    set t := (F (M.zero, M.zero)).2
    obtain ⟨Fs, hFs, hFs_fun⟩ :=
      ((M.horizTranslation_tfae h3 s).out 3 2).mp (fun x a b => hTr.2 x a b s)
    obtain ⟨Ft, hFt, hFt_fun⟩ :=
      ((M.vertTranslation_tfae h3 t).out 3 2).mp (fun x a b => hTr.1 x a b t)
    have hcomp : Liner.IsTranslation (Ft * Fs) := (traSubgroup hPA hReg hrk).mul_mem hFt hFs
    set o : TernarPlane M := (M.zero, M.zero)
    have h0 : (Ft * Fs) o = F o := by
      rw [LinerEquiv.mul_apply, hFt_fun (Fs o), hFs_fun o]
      exact Prod.ext (M.t1_zero_left M.one s) (M.t1_zero_left M.one t)
    have heq : F = Ft * Fs :=
      hF.eq_of_apply_eq hAP.isProclus hrk hcomp h0.symm
    refine ⟨s, t, fun p => ?_⟩
    rw [heq, LinerEquiv.mul_apply, hFt_fun (Fs p), hFs_fun p]
  · rintro ⟨s, t, hF⟩
    obtain ⟨Fs, hFs, hFs_fun⟩ :=
      ((M.horizTranslation_tfae h3 s).out 3 2).mp (fun x a b => hTr.2 x a b s)
    obtain ⟨Ft, hFt, hFt_fun⟩ :=
      ((M.vertTranslation_tfae h3 t).out 3 2).mp (fun x a b => hTr.1 x a b t)
    have heq : F = Ft * Fs := by
      ext p
      rw [hF p, LinerEquiv.mul_apply, hFt_fun (Fs p), hFs_fun p]
    rw [heq]
    exact (traSubgroup hPA hReg hrk).mul_mem hFt hFs

/-- Componentwise additive group structure on `TernarPlane M` for a translation ternar `M`. -/
@[instance_reducible]
noncomputable def Ternar.planeAddGroup (hTr : M.IsTranslation) : Group (TernarPlane M) :=
  let hA : M.IsAssocPlus := hTr.2.isAssocPlus
  let invR : R → R := fun x => Classical.choose (M.operations_properties.1.2.1 x M.zero).exists
  have hinv_l : ∀ x : R, M.plus (invR x) x = M.zero :=
    fun x => Classical.choose_spec (M.operations_properties.1.2.1 x M.zero).exists
  { mul := fun p q => (M.plus p.1 q.1, M.plus p.2 q.2)
    one := (M.zero, M.zero)
    inv := fun p => (invR p.1, invR p.2)
    mul_assoc := fun p q r => Prod.ext (hA p.1 q.1 r.1) (hA p.2 q.2 r.2)
    one_mul := fun p => Prod.ext (M.t1_zero_left M.one p.1) (M.t1_zero_left M.one p.2)
    mul_one := fun p => Prod.ext (M.t1_one_right p.1) (M.t1_one_right p.2)
    inv_mul_cancel := fun p => Prod.ext (hinv_l p.1) (hinv_l p.2) }

/-- Corollary 32.3.15: For a translation ternar `M`, `F ↦ F (0, 0)` is a group isomorphism
between `Tra(R²)` and `(R², +)`. -/
noncomputable def Ternar.traSubgroupEquivPlane (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (hTr : M.IsTranslation) :
    let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
    letI : Group (TernarPlane M) := M.planeAddGroup hTr
    traSubgroup (isProaffine_of_isAffine hAP.isAffine) hAP.isRegular hAP.isPlaneLiner.ge ≃*
      TernarPlane M :=
  let hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  let hPA := isProaffine_of_isAffine hAP.isAffine
  let hReg := hAP.isRegular
  let hrk := hAP.isPlaneLiner.ge
  letI : Group (TernarPlane M) := M.planeAddGroup hTr
  have hTrL : IsTranslationLiner (TernarPlane M) := by
    have hex : ∀ p : TernarPlane M, ∃ F : LinerEquiv (TernarPlane M) (TernarPlane M),
        Liner.IsTranslation F ∧ F (M.zero, M.zero) = p := by
      intro ⟨s, t⟩
      obtain ⟨Fs, hFs, hFs_fun⟩ :=
        ((M.horizTranslation_tfae h3 s).out 3 2).mp (fun x a b => hTr.2 x a b s)
      obtain ⟨Ft, hFt, hFt_fun⟩ :=
        ((M.vertTranslation_tfae h3 t).out 3 2).mp (fun x a b => hTr.1 x a b t)
      refine ⟨Ft * Fs, (traSubgroup hPA hReg hrk).mul_mem hFt hFs, ?_⟩
      let o : TernarPlane M := (M.zero, M.zero)
      change (Ft * Fs) o = (s, t)
      rw [LinerEquiv.mul_apply, hFt_fun (Fs o), hFs_fun o]
      exact Prod.ext (M.t1_zero_left M.one s) (M.t1_zero_left M.one t)
    intro p q
    obtain ⟨Fp, hFp, hFp0⟩ := hex p
    obtain ⟨Fq, hFq, hFq0⟩ := hex q
    refine ⟨Fq * Fp⁻¹, (traSubgroup hPA hReg hrk).mul_mem hFq
      ((traSubgroup hPA hReg hrk).inv_mem hFp), ?_⟩
    rw [LinerEquiv.mul_apply, LinerEquiv.inv_apply, ← hFp0]
    exact (congrArg Fq (Fp.symm_apply_apply _)).trans hFq0
  { toFun := fun F => F.1 (M.zero, M.zero)
    invFun := fun p =>
      ⟨Classical.choose (hTrL (M.zero, M.zero) p),
        (Classical.choose_spec (hTrL (M.zero, M.zero) p)).1⟩
    left_inv := fun F => by
      apply Subtype.ext
      exact ((Classical.choose_spec (hTrL (M.zero, M.zero)
        (F.1 (M.zero, M.zero)))).1).eq_of_apply_eq
        hAP.isProclus hrk F.2 (Classical.choose_spec (hTrL (M.zero, M.zero)
        (F.1 (M.zero, M.zero)))).2
    right_inv := fun p => (Classical.choose_spec (hTrL (M.zero, M.zero) p)).2
    map_mul' := fun G F => by
      have hcomm : G.1 * F.1 = F.1 * G.1 :=
        isTranslationLiner_traSubgroup_comm hTrL hPA hReg hrk G.2 F.2
      obtain ⟨s, t, hFfun⟩ := (M.isTranslation_iff_of_isTranslation h3 hTr F.1).mp F.2
      let o : TernarPlane M := (M.zero, M.zero)
      have hF0 : F.1 o = (s, t) :=
        (hFfun o).trans (Prod.ext (M.t1_zero_left M.one s) (M.t1_zero_left M.one t))
      exact ((congrArg (fun H => H o) hcomm).trans (LinerEquiv.mul_apply F.1 G.1 o)).trans
        ((hFfun (G.1 o)).trans (Prod.ext
          (congrArg (M.plus (G.1 o).1) (congrArg Prod.fst hF0).symm)
          (congrArg (M.plus (G.1 o).2) (congrArg Prod.snd hF0).symm))) }

end TranslationGroup

/-! ### Diagonal translations and Lemma 32.3.17 / Theorem 32.3.18 -/

section DiagTranslations

variable {X : Type u} [Liner X]

/-- Lemma 32.3.17: Relating addition in `B.toTernar hAP` to vectors along the diagonal. -/
lemma AffineBase.vec_eq_of_plus_eq (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) {x y z : B.diag hAP}
    (hz : z = (B.toTernar hAP).plus x y) :
    vec B.o x.1 = vec y.1 z.1 := by
  by_cases hx0 : x = B.oDiag hAP
  · subst hx0
    have hzy : z = y := hz.trans ((B.toTernar hAP).t1_zero_left (B.toTernar hAP).one y)
    subst hzy
    exact (zeroVec_eq_vec hAffSp B.o).symm.trans (zeroVec_eq_vec hAffSp z.1)
  by_cases hy0 : y = B.oDiag hAP
  · subst hy0
    have hzx : z = x := hz.trans ((B.toTernar hAP).t1_one_right x)
    subst hzx; rfl
  set a := (B.coordChart hAP).symm (B.oDiag hAP, y)
  set b := (B.coordChart hAP).symm (x, z)
  have hox_ne : B.o ≠ x.1 := fun h => hx0 (Subtype.ext h.symm)
  have hoy_ne : B.o ≠ y.1 := fun h => hy0 (Subtype.ext h.symm)
  have hpar_ab : IsParallel (line a b) (B.diag hAP) := by
    have ha_aff : a ∈ B.affineLine hAP (B.eDiag hAP) y :=
      (B.affineLine_spec hAP (B.eDiag hAP) y).2.1
    have hb_aff : b ∈ B.affineLine hAP (B.eDiag hAP) y := by
      rw [B.fromCoord_mem_affineLine_iff hAP]; exact hz
    have hab : a ≠ b := fun h => hx0 (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm
    rw [(B.affineLine_spec hAP (B.eDiag hAP) y).1.line_eq ha_aff hb_aff hab, ← B.slopeLine_e hAP]
    exact (B.affineLine_spec hAP (B.eDiag hAP) y).2.2
  have hpar_ox_ab : IsParallel (line B.o x.1) (line a b) := by
    have h1 : line B.o x.1 = B.diag hAP :=
      (B.isLine_diag hAP).line_eq (B.o_mem_diag hAP) x.2 hox_ne
    rw [h1]; exact isParallel_symm hpar_ab
  have hoa : B.o ≠ a := fun h =>
    hy0 (congrArg Prod.snd ((B.coordChart_o hAP).symm.trans
      ((congrArg (B.coordChart hAP) h).trans ((B.coordChart hAP).apply_symm_apply _)))).symm
  have hxb : x.1 ≠ b := fun h => by
    have h1 : z = x :=
      (congrArg Prod.snd ((B.coordChart_diag hAP x).symm.trans
        ((congrArg (B.coordChart hAP) h).trans ((B.coordChart hAP).apply_symm_apply _)))).symm
    exact hy0 (((B.toTernar hAP).operations_properties.1.2.2 x x).unique
      (h1.symm.trans hz).symm ((B.toTernar hAP).t1_one_right x))
  have hdisj_oa_xb : line B.o a ∩ line x.1 b = ∅ := by
    have ha_v : a ∈ line B.o B.w := by
      have hspec1 := (B.fromCoord_spec hAP (B.oDiag hAP, y)).1
      rwa [show B.vertLine hAP (B.oDiag hAP).1 = line B.o B.w from
        parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)] at hspec1
    have hline_oa : line B.o a = line B.o B.w :=
      B.isLine_vertAxis.line_eq (refl_left B.o B.w) ha_v hoa
    have hb_v : b ∈ B.vertLine hAP x.1 := (B.fromCoord_spec hAP (x, z)).1
    have hline_xb : line x.1 b = B.vertLine hAP x.1 :=
      (B.vertLine_spec hAP x.1).1.line_eq (B.vertLine_spec hAP x.1).2.1 hb_v hxb
    rw [hline_oa, hline_xb]
    exact ((hAP.isParallel_iff B.isLine_vertAxis (B.vertLine_spec hAP x.1).1).mp
      (isParallel_symm (B.vertLine_spec hAP x.1).2.2)).resolve_left (fun h => by
      have hx_v : x.1 ∈ line B.o B.w := h ▸ (B.vertLine_spec hAP x.1).2.1
      have hmem : B.coordChart hAP x.1 ∈ B.coordChart hAP '' line B.o B.w := ⟨x.1, hx_v, rfl⟩
      rw [B.coordChart_image_vertAxis hAP, B.coordChart_diag hAP x] at hmem
      exact hx0 hmem)
  have hv1 : vec B.o x.1 = vec a b :=
    vec_eq_of_isParallel_of_disjoint hAffSp
      (by
        have hpar_oa_xb : IsParallel (line B.o a) (line x.1 b) :=
          (hAP.isParallel_iff
            ⟨B.o, a, hoa, rfl⟩
            ⟨x.1, b, hxb, rfl⟩).mpr (Or.inr hdisj_oa_xb)
        exact hpar_oa_xb)
      (((hAP.isParallel_iff ⟨B.o, x.1, hox_ne, rfl⟩
        ⟨a, b, fun h => hx0 (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm, rfl⟩).mp
        hpar_ox_ab).resolve_left (fun h => by
        have ha_d : a ∈ B.diag hAP := by
          have : line B.o x.1 = B.diag hAP :=
            (B.isLine_diag hAP).line_eq (B.o_mem_diag hAP) x.2 hox_ne
          rw [← this, h]; exact refl_left a b
        have ha_eq := B.coordChart_diag hAP ⟨a, ha_d⟩
        have hca := (B.coordChart hAP).apply_symm_apply (B.oDiag hAP, y)
        exact hy0 ((congrArg Prod.snd hca).symm.trans
          ((congrArg Prod.snd ha_eq).trans ((congrArg Prod.fst ha_eq).symm.trans
            (congrArg Prod.fst hca))))))
  have hay : a ≠ y.1 := fun h =>
    hy0 (congrArg Prod.fst (((B.coordChart hAP).apply_symm_apply _).symm.trans
      ((congrArg (B.coordChart hAP) h).trans (B.coordChart_diag hAP y)))).symm
  have hbz : b ≠ z.1 := fun h => by
    have h1 : x = z :=
      congrArg Prod.fst (((B.coordChart hAP).apply_symm_apply _).symm.trans
        ((congrArg (B.coordChart hAP) h).trans (B.coordChart_diag hAP z)))
    exact hy0 (((B.toTernar hAP).operations_properties.1.2.2 x x).unique
      (h1.trans hz).symm ((B.toTernar hAP).t1_one_right x))
  have hdisj_ay_bz : line a y.1 ∩ line b z.1 = ∅ := by
    have hline_ay : line a y.1 = B.horizLine hAP y.1 :=
      (B.horizLine_spec hAP y.1).1.line_eq (B.fromCoord_spec hAP (B.oDiag hAP, y)).2
        (B.horizLine_spec hAP y.1).2.1 hay
    have hline_bz : line b z.1 = B.horizLine hAP z.1 :=
      (B.horizLine_spec hAP z.1).1.line_eq (B.fromCoord_spec hAP (x, z)).2
        (B.horizLine_spec hAP z.1).2.1 hbz
    rw [hline_ay, hline_bz]
    have hpar_hz := hAP.isParallel_trans (B.horizLine_spec hAP y.1).1 B.isLine_horizAxis
      (B.horizLine_spec hAP z.1).1 (B.horizLine_spec hAP y.1).2.2
      (isParallel_symm (B.horizLine_spec hAP z.1).2.2)
    exact ((hAP.isParallel_iff (B.horizLine_spec hAP y.1).1 (B.horizLine_spec hAP z.1).1).mp
      hpar_hz).resolve_left (fun h => by
      have hy_z : y.1 ∈ B.horizLine hAP z.1 := h ▸ (B.horizLine_spec hAP y.1).2.1
      rw [B.horizLine_eq_setOf_snd hAP] at hy_z
      have hcy : B.coordY hAP y.1 = y := congrArg Prod.snd (B.coordChart_diag hAP y)
      have hyz : y = z := hcy.symm.trans hy_z
      exact hx0 (((B.toTernar hAP).operations_properties.1.2.1 y y).unique
        (hyz.trans hz).symm ((B.toTernar hAP).t1_zero_left (B.toTernar hAP).one y)))
  have hv2 : vec a b = vec y.1 z.1 :=
    vec_eq_of_isParallel_of_disjoint hAffSp
      ((hAP.isParallel_iff
        ⟨a, y.1, hay, rfl⟩
        ⟨b, z.1, hbz, rfl⟩).mpr (Or.inr hdisj_ay_bz))
      (((hAP.isParallel_iff
        ⟨a, b, fun h => hx0 (congrArg Prod.fst ((B.coordChart hAP).symm.injective h)).symm, rfl⟩
        ⟨y.1, z.1, fun h => hx0 (((B.toTernar hAP).operations_properties.1.2.1 y y).unique
          ((Subtype.ext h).trans hz).symm ((B.toTernar hAP).t1_zero_left (B.toTernar hAP).one y)),
          rfl⟩).mp
        (by
          have h1 : line y.1 z.1 = B.diag hAP :=
            (B.isLine_diag hAP).line_eq y.2 z.2 (fun h =>
              hx0 (((B.toTernar hAP).operations_properties.1.2.1 y y).unique
                ((Subtype.ext h).trans hz).symm
                ((B.toTernar hAP).t1_zero_left (B.toTernar hAP).one y)))
          rw [h1]; exact hpar_ab)).resolve_left (fun h => by
        have ha_d : a ∈ B.diag hAP := by
          have h1 : line y.1 z.1 = B.diag hAP :=
            (B.isLine_diag hAP).line_eq y.2 z.2 (fun h' =>
              hx0 (((B.toTernar hAP).operations_properties.1.2.1 y y).unique
                ((Subtype.ext h').trans hz).symm
                ((B.toTernar hAP).t1_zero_left (B.toTernar hAP).one y)))
          rw [← h1, ← h]; exact refl_left a b
        have ha_eq := B.coordChart_diag hAP ⟨a, ha_d⟩
        have hca := (B.coordChart hAP).apply_symm_apply (B.oDiag hAP, y)
        exact hy0 ((congrArg Prod.snd hca).symm.trans
          ((congrArg Prod.snd ha_eq).trans ((congrArg Prod.fst ha_eq).symm.trans
            (congrArg Prod.fst hca))))))
  exact hv1.trans hv2

lemma AffineBase.plus_eq_of_vec_eq_funVector (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) {x y z : B.diag hAP}
    (hvec : vec B.o x.1 = vec y.1 z.1) (hfun : IsFunVector (vec y.1 z.1)) :
    z = (B.toTernar hAP).plus x y := by
  set z' := (B.toTernar hAP).plus x y
  have h1 : vec y.1 z.1 = vec y.1 z'.1 := hvec.symm.trans (B.vec_eq_of_plus_eq hAP hAffSp rfl)
  have hmem1 : (y.1, z.1) ∈ vec y.1 z.1 := mem_vec_self hAffSp y.1 z.1
  have hmem2 : (y.1, z'.1) ∈ vec y.1 z.1 := h1.symm ▸ mem_vec_self hAffSp y.1 z'.1
  exact Subtype.ext ((hfun.2 y.1).unique hmem1 hmem2)

lemma AffineBase.plus_eq_iff_vecAdd (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) {x y z : B.diag hAP}
    (hx : IsFunVector (vec B.o x.1)) (hy : IsFunVector (vec B.o y.1)) :
    z = (B.toTernar hAP).plus x y ↔ vec B.o z.1 = vecAdd (vec B.o y.1) (vec B.o x.1) := by
  constructor
  · intro hz
    have h1 := B.vec_eq_of_plus_eq hAP hAffSp hz
    rw [h1] at hx
    rw [h1, vecAdd_vec hAffSp hy hx]
  · intro hsum
    set z' := (toTernar hAP B).plus x y
    have h1 : vec B.o x.1 = vec y.1 z'.1 := B.vec_eq_of_plus_eq hAP hAffSp rfl
    have hz' : vec B.o z'.1 = vecAdd (vec B.o y.1) (vec B.o x.1) := by
      rw [h1, vecAdd_vec hAffSp hy (h1 ▸ hx)]
    have hfun : IsFunVector (vec B.o z'.1) := hz' ▸ hy.vecAdd hAffSp hx
    have heq : vec B.o z.1 = vec B.o z'.1 := hsum.trans hz'.symm
    have hmem : (B.o, z.1) ∈ vec B.o z'.1 := heq ▸ mem_vec_self hAffSp B.o z.1
    exact Subtype.ext ((hfun.2 B.o).unique hmem (mem_vec_self hAffSp B.o z'.1))

/-- Theorem 32.3.18: If `(X, B)` is diagonal-translation, its ternar is associative-plus;
if `X` is a translation plane, its ternar is commutative-plus. -/
theorem AffineBase.isAssocPlus_of_isDiagTranslation (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hD : B.IsDiagTranslation hAP) :
    (B.toTernar hAP).IsAssocPlus := by
  have hfun : ∀ x : B.diag hAP, IsFunVector (vec B.o x.1) :=
    fun x => (B.isDiagTranslation_iff_funVector hAP hAffSp).mp hD x.1 x.2
  intro x y z
  have hxy : vec B.o ((B.toTernar hAP).plus x y).1 =
      vecAdd (vec B.o y.1) (vec B.o x.1) :=
    (B.plus_eq_iff_vecAdd hAP hAffSp (hfun x) (hfun y)).mp rfl
  have hyz : vec B.o ((B.toTernar hAP).plus y z).1 =
      vecAdd (vec B.o z.1) (vec B.o y.1) :=
    (B.plus_eq_iff_vecAdd hAP hAffSp (hfun y) (hfun z)).mp rfl
  have hlhs : vec B.o ((B.toTernar hAP).plus ((B.toTernar hAP).plus x y) z).1 =
      vecAdd (vec B.o z.1) (vecAdd (vec B.o y.1) (vec B.o x.1)) := by
    rw [← hxy]
    exact (B.plus_eq_iff_vecAdd hAP hAffSp (hfun _) (hfun z)).mp rfl
  have hrhs : vec B.o ((B.toTernar hAP).plus x ((B.toTernar hAP).plus y z)).1 =
      vecAdd (vecAdd (vec B.o z.1) (vec B.o y.1)) (vec B.o x.1) := by
    rw [← hyz]
    exact (B.plus_eq_iff_vecAdd hAP hAffSp (hfun x) (hfun _)).mp rfl
  rw [vecAdd_assoc] at hrhs
  have hveq := hlhs.trans hrhs.symm
  have h1 := mem_vec_self hAffSp B.o ((B.toTernar hAP).plus ((B.toTernar hAP).plus x y) z).1
  have h2 := mem_vec_self hAffSp B.o ((B.toTernar hAP).plus x ((B.toTernar hAP).plus y z)).1
  exact Subtype.ext (((hfun _).2 B.o).unique h1 (hveq.symm ▸ h2))

theorem AffineBase.isCommPlus_of_isTranslationLiner (B : AffineBase X) (hAP : IsAffinePlane X)
    (hAffSp : IsAffineSpace X) (hTr : IsTranslationLiner X) :
    (B.toTernar hAP).IsCommPlus := by
  have hTh : IsThalesian X := isThalesian_of_isTranslationLiner_of_isProclus hTr hAP.isProclus
  have hfun : ∀ x : B.diag hAP, IsFunVector (vec B.o x.1) := by
    have hall := ((isThalesian_vectors_tfae hAffSp).out 1 2).mp hTh
    exact fun x => hall (vec B.o x.1) ⟨B.o, x.1, rfl⟩
  intro x y
  have hxy : vec B.o ((B.toTernar hAP).plus x y).1 =
      vecAdd (vec B.o y.1) (vec B.o x.1) :=
    (B.plus_eq_iff_vecAdd hAP hAffSp (hfun x) (hfun y)).mp rfl
  have hyx : vec B.o ((B.toTernar hAP).plus y x).1 =
      vecAdd (vec B.o x.1) (vec B.o y.1) :=
    (B.plus_eq_iff_vecAdd hAP hAffSp (hfun y) (hfun x)).mp rfl
  have hcomm : vecAdd (vec B.o y.1) (vec B.o x.1) = vecAdd (vec B.o x.1) (vec B.o y.1) :=
    vecAdd_comm_of_isThalesian hAffSp hTh ⟨B.o, y.1, rfl⟩ ⟨B.o, x.1, rfl⟩
  have hveq : vec B.o ((B.toTernar hAP).plus x y).1 =
      vec B.o ((B.toTernar hAP).plus y x).1 := hxy.trans (hcomm.trans hyx.symm)
  have h1 := mem_vec_self hAffSp B.o ((B.toTernar hAP).plus x y).1
  have h2 := mem_vec_self hAffSp B.o ((B.toTernar hAP).plus y x).1
  exact Subtype.ext (((hfun _).2 B.o).unique h1 (hveq.symm ▸ h2))

end DiagTranslations

/-! ### Uniqueness of addition from multiplication and `1 - x` (32.3.19–32.3.21) -/

namespace Biloop

variable {R : Type u}

/-- Definition 32.3.19: A biloop is 1-commutative if `1 + x = x + 1` for all `x`. -/
def IsOneComm (B : Biloop R) : Prop :=
  ∀ x : R, B.add B.one x = B.add x B.one

/-- Theorem 32.3.20: In a right-distributive, 1-commutative, right-inversive-plus biloop,
the addition operation is uniquely determined by multiplication and the unary operation `1 - x`
(where `(1 - x) + x = 1`). -/
theorem add_eq_of_mul_eq_oneSub_eq (B₁ B₂ : Biloop R)
    (hRD₁ : B₁.IsRightDistrib) (hRD₂ : B₂.IsRightDistrib)
    (h1C₁ : B₁.IsOneComm) (h1C₂ : B₂.IsOneComm)
    (hRI₁ : IsRightInversiveOp B₁.add) (hRI₂ : IsRightInversiveOp B₂.add)
    (hzero : B₁.zero = B₂.zero) (hone : B₁.one = B₂.one)
    (hmul : B₁.mul = B₂.mul)
    (honeSub : ∀ x y : R, B₁.add y x = B₁.one ↔ B₂.add y x = B₂.one) :
    B₁.add = B₂.add := by
  have hL₁ := B₁.isLoopOp_add
  have hL₂ := B₂.isLoopOp_add
  have hUI₁ : IsUniquelyInvertibleOp B₁.add B₁.zero :=
    (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL₁).mp
      (isInvertibleOp_of_left_or_right_inversive hL₁.1 (Or.inr hRI₁))
  have hUI₂ : IsUniquelyInvertibleOp B₂.add B₂.zero :=
    (isInvertibleOp_iff_isUniquelyInvertibleOp_of_isLoopOp hL₂).mp
      (isInvertibleOp_of_left_or_right_inversive hL₂.1 (Or.inr hRI₂))
  let neg₁ := twoSidedInv hUI₁
  let neg₂ := twoSidedInv hUI₂
  have hneg_mul₁ : ∀ x y : R, B₁.mul (neg₁ x) y = neg₁ (B₁.mul x y) := fun x y => by
    have h1 : B₁.add (B₁.mul x y) (B₁.mul (neg₁ x) y) = B₁.zero := by
      rw [← hRD₁, mul_twoSidedInv hUI₁ x, (B₁.bl2 y).2.1]
    have h2 : B₁.add (B₁.mul (neg₁ x) y) (B₁.mul x y) = B₁.zero := by
      rw [← hRD₁, twoSidedInv_mul hUI₁ x, (B₁.bl2 y).2.1]
    exact twoSidedInv_unique hUI₁ h2 h1
  have hneg_mul₂ : ∀ x y : R, B₂.mul (neg₂ x) y = neg₂ (B₂.mul x y) := fun x y => by
    have h1 : B₂.add (B₂.mul x y) (B₂.mul (neg₂ x) y) = B₂.zero := by
      rw [← hRD₂, mul_twoSidedInv hUI₂ x, (B₂.bl2 y).2.1]
    have h2 : B₂.add (B₂.mul (neg₂ x) y) (B₂.mul x y) = B₂.zero := by
      rw [← hRD₂, twoSidedInv_mul hUI₂ x, (B₂.bl2 y).2.1]
    exact twoSidedInv_unique hUI₂ h2 h1
  let oneSub₁ : R → R := fun x => B₁.add B₁.one (neg₁ x)
  let oneSub₂ : R → R := fun x => B₂.add B₂.one (neg₂ x)
  have honeSub_eq : ∀ x : R, oneSub₁ x = oneSub₂ x := fun x => by
    have h1 : B₁.add (oneSub₁ x) x = B₁.one := by
      have := rightInversive_twoSidedInv hL₁ hRI₁ hUI₁ (neg₁ x) B₁.one
      rwa [twoSidedInv_twoSidedInv hUI₁ x] at this
    have h2 : B₂.add (oneSub₁ x) x = B₂.one := (honeSub x (oneSub₁ x)).mp h1
    have h3 : B₂.add (oneSub₂ x) x = B₂.one := by
      have := rightInversive_twoSidedInv hL₂ hRI₂ hUI₂ (neg₂ x) B₂.one
      rwa [twoSidedInv_twoSidedInv hUI₂ x] at this
    exact (B₂.bl1 x B₂.one).1.unique h2 h3
  have hneg1_eq : neg₁ B₁.one = neg₂ B₂.one := by
    have hmem : ∀ (B : Biloop R) (hRD : B.IsRightDistrib) (hRI : IsRightInversiveOp B.add)
        (hUI : IsUniquelyInvertibleOp B.add B.zero) (z : R),
        z ≠ twoSidedInv hUI B.one ↔
        ∃ (x : R) (hx : x ≠ B.zero),
          B.mul (B.add B.one (twoSidedInv hUI (Classical.choose (B.bl3 x hx B.one).1.exists))) x =
            z := by
      intro B hRD hRI hUI z
      have hL := B.isLoopOp_add
      have hnm : ∀ u v : R, B.mul (twoSidedInv hUI u) v = twoSidedInv hUI (B.mul u v) :=
        fun u v => twoSidedInv_unique hUI
          (by rw [← hRD, twoSidedInv_mul hUI u, (B.bl2 v).2.1])
          (by rw [← hRD, mul_twoSidedInv hUI u, (B.bl2 v).2.1])
      constructor
      · intro hzne
        obtain ⟨x, hx, _⟩ := (B.bl1 (twoSidedInv hUI B.one) z).1
        have hx0 : x ≠ B.zero := by
          intro h0; subst h0; rw [(B.bl0 _).2] at hx; exact hzne hx.symm
        refine ⟨x, hx0, ?_⟩
        set invx := Classical.choose (B.bl3 x hx0 B.one).1.exists
        have hinvx : B.mul invx x = B.one := Classical.choose_spec (B.bl3 x hx0 B.one).1.exists
        rw [hRD, (B.bl2 x).2.2.2, hnm, hinvx, hx]
      · rintro ⟨x, hx0, hxz⟩ heq
        set invx := Classical.choose (B.bl3 x hx0 B.one).1.exists
        have hinvx : B.mul invx x = B.one := Classical.choose_spec (B.bl3 x hx0 B.one).1.exists
        rw [hRD, (B.bl2 x).2.2.2, hnm, hinvx] at hxz
        have h0 : B.add B.zero (twoSidedInv hUI B.one) = twoSidedInv hUI B.one := (B.bl0 _).2
        exact hx0 ((B.bl1 (twoSidedInv hUI B.one) (twoSidedInv hUI B.one)).1.unique
          (hxz.trans heq) h0)
    by_contra hne
    obtain ⟨x, hx0, hxz⟩ := (hmem B₂ hRD₂ hRI₂ hUI₂ (neg₁ B₁.one)).mp hne
    have hx0' : x ≠ B₁.zero := hzero.symm ▸ hx0
    have hq : Classical.choose (B₂.bl3 x hx0 B₂.one).1.exists =
        Classical.choose (B₁.bl3 x hx0' B₁.one).1.exists := by
      have h1 : B₁.mul (Classical.choose (B₂.bl3 x hx0 B₂.one).1.exists) x = B₁.one :=
        ((congrFun (congrFun hmul _) x).trans
          (Classical.choose_spec (B₂.bl3 x hx0 B₂.one).1.exists)).trans hone.symm
      exact (B₁.bl3 x hx0' B₁.one).1.unique h1
        (Classical.choose_spec (B₁.bl3 x hx0' B₁.one).1.exists)
    have hxz' : B₁.mul (oneSub₁ (Classical.choose (B₁.bl3 x hx0' B₁.one).1.exists)) x =
        neg₁ B₁.one := by
      rw [honeSub_eq, ← hq, hmul]; exact hxz
    exact (hmem B₁ hRD₁ hRI₁ hUI₁ (neg₁ B₁.one)).mpr ⟨x, hx0', hxz'⟩ rfl
  have hneg_eq : ∀ x : R, neg₁ x = neg₂ x := fun x => by
    by_cases hx1 : x = B₁.one
    · rw [hx1, hneg1_eq, hone]
    have h1x_ne : oneSub₁ x ≠ B₁.zero := by
      intro h0
      have h1 : B₁.add (oneSub₁ x) x = B₁.one := by
        have := rightInversive_twoSidedInv hL₁ hRI₁ hUI₁ (neg₁ x) B₁.one
        rwa [twoSidedInv_twoSidedInv hUI₁ x] at this
      rw [h0, (B₁.bl0 x).2] at h1
      exact hx1 h1
    have h1x_ne₂ : oneSub₂ x ≠ B₂.zero := by
      rw [← honeSub_eq x, ← hzero]; exact h1x_ne
    have hcalc : ∀ (B : Biloop R) (hRD : B.IsRightDistrib) (h1C : B.IsOneComm)
        (hRI : IsRightInversiveOp B.add) (hUI : IsUniquelyInvertibleOp B.add B.zero)
        (hxne : B.add B.one (twoSidedInv hUI x) ≠ B.zero),
        B.mul (B.add B.one (twoSidedInv hUI
          (Classical.choose (B.bl3 _ hxne B.one).1.exists)))
          (B.add B.one (twoSidedInv hUI x)) = twoSidedInv hUI x := by
      intro B hRD h1C hRI hUI hxne
      have hL := B.isLoopOp_add
      have hnm : ∀ u v : R, B.mul (twoSidedInv hUI u) v = twoSidedInv hUI (B.mul u v) :=
        fun u v => twoSidedInv_unique hUI
          (by rw [← hRD, twoSidedInv_mul hUI u, (B.bl2 v).2.1])
          (by rw [← hRD, mul_twoSidedInv hUI u, (B.bl2 v).2.1])
      set invy := Classical.choose (B.bl3 _ hxne B.one).1.exists
      have hinvy : B.mul invy (B.add B.one (twoSidedInv hUI x)) = B.one :=
        Classical.choose_spec (B.bl3 _ hxne B.one).1.exists
      rw [hRD, (B.bl2 _).2.2.2, hnm, hinvy, h1C (twoSidedInv hUI x)]
      exact rightInversive_twoSidedInv hL hRI hUI B.one (twoSidedInv hUI x)
    have h1 := hcalc B₁ hRD₁ h1C₁ hRI₁ hUI₁ h1x_ne
    have h2 := hcalc B₂ hRD₂ h1C₂ hRI₂ hUI₂ h1x_ne₂
    have hq : Classical.choose (B₁.bl3 (oneSub₁ x) h1x_ne B₁.one).1.exists =
        Classical.choose (B₂.bl3 (oneSub₂ x) h1x_ne₂ B₂.one).1.exists := by
      have ha : B₂.mul (Classical.choose (B₁.bl3 (oneSub₁ x) h1x_ne B₁.one).1.exists)
          (oneSub₂ x) = B₂.one :=
        (congrArg (B₂.mul _) (honeSub_eq x)).symm.trans
          ((congrFun (congrFun hmul _) _).symm.trans
            ((Classical.choose_spec (B₁.bl3 (oneSub₁ x) h1x_ne B₁.one).1.exists).trans hone))
      exact (B₂.bl3 (oneSub₂ x) h1x_ne₂ B₂.one).1.unique ha
        (Classical.choose_spec (B₂.bl3 (oneSub₂ x) h1x_ne₂ B₂.one).1.exists)
    exact h1.symm.trans ((congrFun (congrFun hmul _) _).trans
      ((congrArg (B₂.mul · _) ((honeSub_eq _).trans (congrArg oneSub₂ hq))).trans
        ((congrArg (B₂.mul _) (honeSub_eq x)).trans h2)))
  funext x y
  by_cases hx0 : x = B₁.zero
  · rw [hx0, (B₁.bl0 y).2, hzero, (B₂.bl0 y).2]
  have hx0₂ : x ≠ B₂.zero := hzero ▸ hx0
  obtain ⟨q, hq₁, _⟩ := (B₁.bl3 x hx0 y).1
  have hq₂ : B₂.mul q x = y := hmul ▸ hq₁
  calc B₁.add x y = B₁.add (B₁.mul B₁.one x) (B₁.mul q x) := by
        rw [(B₁.bl2 x).2.2.2, hq₁]
    _ = B₁.mul (B₁.add B₁.one q) x := (hRD₁ B₁.one q x).symm
    _ = B₁.mul (oneSub₁ (neg₁ q)) x := by
        dsimp only [oneSub₁, neg₁]; rw [twoSidedInv_twoSidedInv hUI₁ q]
    _ = B₂.mul (oneSub₂ (neg₂ q)) x := by rw [hmul, hneg_eq q, honeSub_eq]
    _ = B₂.mul (B₂.add B₂.one q) x := by
        dsimp only [oneSub₂, neg₂]; rw [twoSidedInv_twoSidedInv hUI₂ q]
    _ = B₂.add (B₂.mul B₂.one x) (B₂.mul q x) := hRD₂ B₂.one q x
    _ = B₂.add x y := by rw [(B₂.bl2 x).2.2.2, hq₂]

/-- Corollary 32.3.21: In a right-distributive associative-plus biloop, addition is uniquely
determined by multiplication and `1 - x`. -/
theorem add_eq_of_mul_eq_oneSub_eq_of_isAssocPlus (B₁ B₂ : Biloop R)
    (hRD₁ : B₁.IsRightDistrib) (hRD₂ : B₂.IsRightDistrib)
    (hA₁ : B₁.IsAssocPlus) (hA₂ : B₂.IsAssocPlus)
    (h1C₁ : B₁.IsOneComm) (h1C₂ : B₂.IsOneComm)
    (hzero : B₁.zero = B₂.zero) (hone : B₁.one = B₂.one)
    (hmul : B₁.mul = B₂.mul)
    (honeSub : ∀ x y : R, B₁.add y x = B₁.one ↔ B₂.add y x = B₂.one) :
    B₁.add = B₂.add := by
  have hRI : ∀ (B : Biloop R), B.IsAssocPlus → IsRightInversiveOp B.add := fun B hA a => by
    obtain ⟨b, hab, _⟩ := (B.bl1 a B.zero).2
    exact ⟨b, fun x => by rw [hA, hab, (B.bl0 x).1]⟩
  exact add_eq_of_mul_eq_oneSub_eq B₁ B₂ hRD₁ hRD₂ h1C₁ h1C₂ (hRI B₁ hA₁) (hRI B₂ hA₂)
    hzero hone hmul honeSub

end Biloop

end Liner
