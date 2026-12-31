import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.Automorphisms.Affine
import LeanGeom.Liner.Automorphisms.Shear
import LeanGeom.Liner.ParallelProjections.AffineSpace
import LeanGeom.Liner.AlternativeRings.Division
import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Operations

/-!
# Shears of Based Affine Planes (Section 32.4)

Formalizes Definitions 32.4.1–32.4.2, 32.4.4, Propositions 32.4.3, 32.4.6, 32.4.9,
Lemma 32.4.11, and Theorems 32.4.5, 32.4.7–32.4.8, 32.4.10.
-/

namespace Liner

universe u

/-! ### Helper lemmas for lines and hyperplanes in affine planes -/

section PlaneHelpers

variable {X : Type u} [Liner X]

private lemma isHyperplane_of_isLine_of_isAffinePlane (hAP : IsAffinePlane X) {L : Set X}
    (hL : IsLine L) : IsHyperplane L Set.univ := by
  have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hAP.isPlaneLiner⟩
  refine ⟨isFlat_of_isLine hL, isFlat_univ, ⟨Set.subset_univ L, fun hsub => ?_⟩, ?_⟩
  · obtain ⟨_, _, _, x, _, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hP
    have hLrk : rank L = 2 := (isLine_iff_isFlat_and_rank_eq_two L).mp hL |>.2
    have huniv : L = Set.univ := Set.Subset.antisymm (Set.subset_univ L) hsub
    rw [huniv, hAP.isPlaneLiner] at hLrk
    exact absurd hLrk (by norm_num)
  · intro C hC hLC _
    by_cases hCL : C = L
    · exact Or.inl hCL
    · right
      have hne : ∃ p ∈ C, p ∉ L := by
        by_contra hall
        push Not at hall
        exact hCL (Set.Subset.antisymm hall hLC)
      rcases hne with ⟨p, hpC, hpL⟩
      have huniv : Set.univ = flatHull (insert p L) :=
        plane_eq_flatHull_insert_of_isKRanked_three hAP.isKRanked_three hP hL
          (Set.subset_univ L) (Set.mem_univ p) hpL
      exact Set.Subset.antisymm (Set.subset_univ C)
        (huniv ▸ flatHull_minimal hC (Set.insert_subset hpC hLC))

private lemma isHypershear_of_fixLine_of_disjoint (hAP : IsAffinePlane X)
    {A : LinerEquiv X X} {L : Set X} (hL : IsLine L) (hfix : L ⊆ fixSet A)
    {x : X} (hxL : x ∉ L) (hdisj : line x (A x) ∩ L = ∅) :
    IsHypershear A := by
  have hHyp : IsHyperfixed A := ⟨L, isHyperplane_of_isLine_of_isAffinePlane hAP hL, hfix⟩
  by_cases hA1 : A = 1
  · subst hA1
    exact ⟨hHyp, fun z hz => absurd rfl hz⟩
  rcases (isHyperfixed_iff_isHypershear_or_isHyperscale hAP.isAffine hAP.isRegular
    hAP.isPlaneLiner.ge A).mp hHyp with hS | hSc
  · exact hS
  · exfalso
    have hFixL : fixSet A = L := by
      have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hA1
      have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP hL
      exact (hHL.2.2.2 (fixSet A) hH.1 hfix (Set.subset_univ _)).resolve_right
        (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    have hxfix : x ∉ fixSet A := hFixL ▸ hxL
    have hsub : IsSubparallel (line x (A x)) (fixSet A) := by
      rw [hFixL]
      have hne : x ≠ A x := fun h => hxfix h.symm
      have hpar : IsParallel (line x (A x)) L :=
        (hAP.isParallel_iff ⟨x, A x, hne, rfl⟩ hL).mpr (Or.inr hdisj)
      exact hpar.1
    exact hSc.2 x hxfix hsub

end PlaneHelpers

/-! ### Definitions 32.4.1–32.4.2 -/

section ShearDefs

variable {X : Type u} [Liner X]

/-- Definition 32.4.1: Horizontal and vertical shears of a based affine plane. -/
def AffineBase.IsHorizShearMap (B : AffineBase X) (hAP : IsAffinePlane X)
    (A : LinerEquiv X X) : Prop :=
  line B.o B.u ⊆ fixSet A ∧ A B.w ∈ line B.w (B.diunit hAP)

def AffineBase.IsVertShearMap (B : AffineBase X) (hAP : IsAffinePlane X)
    (A : LinerEquiv X X) : Prop :=
  line B.o B.w ⊆ fixSet A ∧ A B.u ∈ line B.u (B.diunit hAP)

/-- Definition 32.4.2: Horizontal-shear and vertical-shear based affine planes. -/
def AffineBase.IsHorizShear (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=
  ∀ x ∈ line B.w (B.diunit hAP), ∃ A : LinerEquiv X X, B.IsHorizShearMap hAP A ∧ A B.w = x

def AffineBase.IsVertShear (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=
  ∀ y ∈ line B.u (B.diunit hAP), ∃ A : LinerEquiv X X, B.IsVertShearMap hAP A ∧ A B.u = y

end ShearDefs

/-! ### Vertical shears on `TernarPlane M` (Proposition 32.4.3, Definition 32.4.4,
Theorem 32.4.5, Proposition 32.4.6) -/

section TernarPlaneShears

variable {R : Type u} (M : Ternar R)

private lemma TernarPlane.isParallel_nonVertLine' (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

private lemma TernarPlane.isParallel_vertLine' (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

private lemma TernarPlane.eq_nonVertLine_of_isParallel' (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

private lemma TernarPlane.eq_vertLine_of_isParallel' (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

/-- Proposition 32.4.3: Algebraic characterization of vertical shears of `TernarPlane M`. -/
theorem Ternar.vertShear_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) (c : R) :
    List.TFAE [
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        TernarPlane.vertLine M M.zero ⊆ fixSet A ∧ A (M.one, M.zero) = (M.one, c),
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M, A p = (p.1, M.T p.1 c p.2),
      ∀ x a b : R, M.T x c (M.T x a b) = M.T x (M.T M.one c a) b
    ] := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  tfae_have 1 → 2 := by
    rintro ⟨A, hfix, hA10⟩
    refine ⟨A, ?_⟩
    have hHyp : IsHyperfixed A :=
      ⟨TernarPlane.vertLine M M.zero,
        isHyperplane_of_isLine_of_isAffinePlane hAP (TernarPlane.isLine_vertLine M M.zero), hfix⟩
    by_cases hc : c = M.zero
    · subst hc
      have hA1 : A = 1 := by
        by_contra hne
        have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
          hAP.isPlaneLiner.ge hne
        have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP
          (TernarPlane.isLine_vertLine M M.zero)
        have hFixEq : fixSet A = TernarPlane.vertLine M M.zero :=
          (hHL.2.2.2 (fixSet A) hH.1 hfix (Set.subset_univ _)).resolve_right
            (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
        have hmem : (M.one, M.zero) ∈ TernarPlane.vertLine M M.zero := hFixEq ▸ hA10
        exact M.zero_ne_one hmem.symm
      intro p
      rw [hA1, LinerEquiv.one_apply, M.t1_zero_right]
      rfl
    have hAne : A ≠ 1 := fun h => hc (congrArg Prod.snd (h ▸ hA10)).symm
    have hPara : IsParacentral A :=
      hHyp.isParacentral_of_isAffine hAP.isAffine hAP.isRegular hAP.isPlaneLiner.ge
    have hFixEq : fixSet A = TernarPlane.vertLine M M.zero := by
      have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hAne
      have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP
        (TernarPlane.isLine_vertLine M M.zero)
      exact (hHL.2.2.2 (fixSet A) hH.1 hfix (Set.subset_univ _)).resolve_right
        (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) := hfix (rfl : M.zero = M.zero)
    have hL00 : A '' TernarPlane.nonVertLine M M.zero M.zero =
        TernarPlane.nonVertLine M c M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p10 : TernarPlane M := (M.one, M.zero)
      let p1c : TernarPlane M := (M.one, c)
      have hline1 : TernarPlane.nonVertLine M M.zero M.zero = line p00 p10 := by
        have h1 : p00 = (M.zero, M.T M.zero M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
        have h2 : p10 = (M.one, M.T M.one M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right M.one M.zero).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M c M.zero = line p00 p1c := by
        have h3' : p00 = (M.zero, M.T M.zero c M.zero) :=
          Prod.ext rfl (M.t1_zero_left c M.zero).symm
        have h4' : p1c = (M.one, M.T M.one c M.zero) :=
          Prod.ext rfl (M.t1_one_left c).symm
        rw [h3', h4']; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      rw [hline1, A.image_line, hline2]
      exact congrArg₂ line hA00 hA10
    have hL0y : ∀ y : R, A '' TernarPlane.nonVertLine M M.zero y =
        TernarPlane.nonVertLine M c y := by
      intro y
      have hpar : IsParallel (A '' TernarPlane.nonVertLine M M.zero y)
          (TernarPlane.nonVertLine M c M.zero) := by
        rw [← hL00]
        exact A.isParallel_image (TernarPlane.isParallel_nonVertLine' M h3 M.zero y M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel' M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero y)) c M.zero hpar
      have hA0y : A (M.zero, y) = (M.zero, y) := hfix (rfl : M.zero = M.zero)
      have hmem : (M.zero, y) ∈ TernarPlane.nonVertLine M c d := by
        rw [← hd, ← hA0y]
        exact ⟨(M.zero, y), (M.t1_zero_right M.zero y).symm, rfl⟩
      have hyd : y = d := hmem.trans (M.t1_zero_left c d)
      rw [hd, ← hyd]
    have hL1_moved : TernarPlane.vertLine M M.one ∈ movedLines A := by
      refine ⟨(M.one, M.zero), fun h => hc (congrArg Prod.snd (hA10.symm.trans h)), ?_⟩
      rw [hA10, TernarPlane.line_eq_vertLine M (Ne.symm hc)]
    have hvert : ∀ x : R, A '' TernarPlane.vertLine M x = TernarPlane.vertLine M x := by
      intro x
      by_cases hx0 : x = M.zero
      · subst hx0
        ext p
        simp only [Set.mem_image]
        constructor
        · rintro ⟨q, hq, rfl⟩; rwa [hfix hq]
        · intro hp; exact ⟨p, hp, hfix hp⟩
      have hxne : A (x, M.zero) ≠ (x, M.zero) := fun h => by
        have hmem : (x, M.zero) ∈ TernarPlane.vertLine M M.zero := hFixEq ▸ h
        exact hx0 hmem
      have hpar_orb : IsParallel (line (X := TernarPlane M) (x, M.zero) (A (x, M.zero)))
          (TernarPlane.vertLine M M.one) :=
        hPara _ ⟨(x, M.zero), hxne, rfl⟩ _ hL1_moved
      have hpar_x : IsParallel (line (X := TernarPlane M) (x, M.zero) (A (x, M.zero)))
          (TernarPlane.vertLine M x) :=
        hAP.isParallel_trans ⟨(x, M.zero), A (x, M.zero), hxne.symm, rfl⟩
          (TernarPlane.isLine_vertLine M M.one) (TernarPlane.isLine_vertLine M x)
          hpar_orb (TernarPlane.isParallel_vertLine' M h3 M.one x)
      have hline_x : line (X := TernarPlane M) (x, M.zero) (A (x, M.zero)) =
          TernarPlane.vertLine M x :=
        ((hAP.isParallel_iff ⟨(x, M.zero), A (x, M.zero), hxne.symm, rfl⟩
          (TernarPlane.isLine_vertLine M x)).mp hpar_x).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp
            (refl_left (X := TernarPlane M) (x, M.zero) (A (x, M.zero))) rfl)
      have hpar_img : IsParallel (A '' TernarPlane.vertLine M x)
          (TernarPlane.vertLine M M.zero) := by
        have h0 : A '' TernarPlane.vertLine M M.zero = TernarPlane.vertLine M M.zero := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, rfl⟩; rwa [hfix hq]
          · intro hp; exact ⟨p, hp, hfix hp⟩
        rw [← h0]
        exact A.isParallel_image (TernarPlane.isParallel_vertLine' M h3 x M.zero)
      have hpar_self : IsParallel (A '' TernarPlane.vertLine M x) (TernarPlane.vertLine M x) :=
        hAP.isParallel_trans ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x))
          (TernarPlane.isLine_vertLine M M.zero) (TernarPlane.isLine_vertLine M x)
          hpar_img (TernarPlane.isParallel_vertLine' M h3 M.zero x)
      exact ((hAP.isParallel_iff ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x))
        (TernarPlane.isLine_vertLine M x)).mp hpar_self).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp ⟨(x, M.zero), rfl, rfl⟩
          (hline_x ▸ refl_right (X := TernarPlane M) (x, M.zero) (A (x, M.zero))))
    intro ⟨x, y⟩
    have h1 : A (x, y) ∈ TernarPlane.vertLine M x := by
      rw [← hvert x]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : A (x, y) ∈ TernarPlane.nonVertLine M c y := by
      rw [← hL0y y]; exact ⟨(x, y), (M.t1_zero_right x y).symm, rfl⟩
    have h1' : (A (x, y)).1 = x := h1
    have h2' : (A (x, y)).2 = M.T (A (x, y)).1 c y := h2
    exact Prod.ext h1' (h2'.trans (congrArg (fun t => M.T t c y) h1'))
  tfae_have 2 → 3 := by
    rintro ⟨A, hAfun⟩ x a b
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) :=
      (hAfun (M.zero, M.zero)).trans (Prod.ext rfl (M.t1_zero_left c M.zero))
    have hA1a : A (M.one, a) = (M.one, M.T M.one c a) := hAfun (M.one, a)
    have hLa0 : A '' TernarPlane.nonVertLine M a M.zero =
        TernarPlane.nonVertLine M (M.T M.one c a) M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1a : TernarPlane M := (M.one, a)
      let p1ca : TernarPlane M := (M.one, M.T M.one c a)
      have hline1 : TernarPlane.nonVertLine M a M.zero = line p00 p1a := by
        have h1 : p00 = (M.zero, M.T M.zero a M.zero) :=
          Prod.ext rfl (M.t1_zero_left a M.zero).symm
        have h2 : p1a = (M.one, M.T M.one a M.zero) :=
          Prod.ext rfl (M.t1_one_left a).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M (M.T M.one c a) M.zero = line p00 p1ca := by
        have h3' : p00 = (M.zero, M.T M.zero (M.T M.one c a) M.zero) :=
          Prod.ext rfl (M.t1_zero_left _ M.zero).symm
        have h4' : p1ca = (M.one, M.T M.one (M.T M.one c a) M.zero) :=
          Prod.ext rfl (M.t1_one_left _).symm
        rw [h3', h4']; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      rw [hline1, A.image_line, hline2]
      exact congrArg₂ line hA00 hA1a
    have hpar : IsParallel (A '' TernarPlane.nonVertLine M a b)
        (TernarPlane.nonVertLine M (M.T M.one c a) M.zero) := by
      rw [← hLa0]
      exact A.isParallel_image (TernarPlane.isParallel_nonVertLine' M h3 a b M.zero)
    obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel' M h3
      ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a b))
      (M.T M.one c a) M.zero hpar
    have hA0b : A (M.zero, b) = (M.zero, b) :=
      (hAfun (M.zero, b)).trans (Prod.ext rfl (M.t1_zero_left c b))
    have hmem0 : (M.zero, b) ∈ TernarPlane.nonVertLine M (M.T M.one c a) d := by
      rw [← hd, ← hA0b]
      exact ⟨(M.zero, b), (M.t1_zero_left a b).symm, rfl⟩
    have hbd : b = d := hmem0.trans (M.t1_zero_left _ d)
    have hmemx : (x, M.T x c (M.T x a b)) ∈ TernarPlane.nonVertLine M (M.T M.one c a) b := by
      rw [← hbd] at hd
      rw [← hd]
      exact ⟨(x, M.T x a b), rfl, hAfun (x, M.T x a b)⟩
    exact hmemx
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M => (p.1, M.T p.1 c p.2)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx : x₁ = x₂ := congrArg Prod.fst heq
        subst hx
        have hy : M.T x₁ c y₁ = M.T x₁ c y₂ := congrArg Prod.snd heq
        exact Prod.ext rfl ((M.t2 c x₁ (M.T x₁ c y₂)).unique hy rfl)
      · intro ⟨x, y⟩
        obtain ⟨y₀, hy₀, _⟩ := M.t2 c x y
        exact ⟨(x, y₀), Prod.ext rfl hy₀⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_line : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv '' L) := by
      intro L hL
      rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a, b, rfl⟩
      · have heq : eqv '' TernarPlane.vertLine M d = TernarPlane.vertLine M d := by
          ext p
          simp only [Set.mem_image]
          constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : q.1 = p.1 := by rw [← hqp]; rfl
            exact hx.symm.trans hq
          · intro hp
            obtain ⟨y₀, hy₀, _⟩ := M.t2 c p.1 p.2
            exact ⟨(p.1, y₀), hp, Prod.ext rfl hy₀⟩
        rw [heq]
        exact TernarPlane.isLine_vertLine M d
      · have heq : eqv '' TernarPlane.nonVertLine M a b =
            TernarPlane.nonVertLine M (M.T M.one c a) b := by
          ext p
          simp only [Set.mem_image]
          constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : q.1 = p.1 := by rw [← hqp]; rfl
            have hy : M.T q.1 c q.2 = p.2 := by rw [← hqp]; rfl
            change p.2 = M.T p.1 (M.T M.one c a) b
            rw [← hy, hq, ← hx, hT q.1 a b]
          · intro hp
            refine ⟨(p.1, M.T p.1 a b), rfl, Prod.ext rfl ?_⟩
            change M.T p.1 c (M.T p.1 a b) = p.2
            rw [hT p.1 a b, ← hp]
        rw [heq]
        exact TernarPlane.isLine_nonVertLine M (M.T M.one c a) b
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 3 2).mp himg_line
    let A : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    refine ⟨A, ?_, Prod.ext rfl (M.t1_one_left c)⟩
    intro ⟨x, y⟩ hx
    change (x, M.T x c y) = (x, y)
    have hx0 : x = M.zero := hx
    rw [hx0, M.t1_zero_left]
  tfae_finish

/-- Definition 32.4.4: A ternar `M` is vertical-shear if
`M.T x c (M.T x a b) = M.T x (M.T M.one c a) b` for all `x, a, b, c`. -/
def Ternar.IsVertShear (M : Ternar R) : Prop :=
  ∀ x a b c : R, M.T x c (M.T x a b) = M.T x (M.T M.one c a) b

/-- Proposition 32.4.6: A linear ternar is vertical-shear iff it is left-distributive and
associative-plus. -/
theorem Ternar.isVertShear_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :
    M.IsVertShear ↔ M.IsLeftDistrib ∧ M.IsAssocPlus := by
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  have h4 := (M.isLinear_tfae.out 1 4).mp hLin
  have hpp : M.IsPlusEqPuls := h4.1
  constructor
  · intro hVS
    refine ⟨fun x c a => ?_, fun c a b => ?_⟩
    · calc M.dot x (M.plus c a) = M.T x (M.puls c a) M.zero := by rw [hpp c a]; rfl
        _ = M.T x (M.T M.one c a) M.zero := rfl
        _ = M.T x c (M.T x a M.zero) := (hVS x a M.zero c).symm
        _ = M.plus (M.dot x c) (M.dot x a) := hL x c (M.dot x a)
    · calc M.plus (M.plus c a) b = M.T M.one (M.T M.one c a) b := by
            rw [hpp c a, hpp (M.puls c a) b]; rfl
        _ = M.T M.one c (M.T M.one a b) := (hVS M.one a b c).symm
        _ = M.plus c (M.plus a b) := by
            rw [hL M.one c _, hL M.one a b]
            simp only [Ternar.dot, M.t1_one_left]
  · rintro ⟨hLD, hAP⟩ x a b c
    rw [hL, hL, hL]
    have h1 : M.T M.one c a = M.plus c a := (hpp c a).symm
    rw [h1]
    exact (hAP (M.dot x c) (M.dot x a) b).symm.trans
      (congrArg (fun z => M.plus z b) (hLD x c a).symm)

end TernarPlaneShears

/-! ### Based affine plane vertical shears (Theorems 32.4.5, 32.4.7, 32.4.8) -/

section BasedVertShears

variable {X : Type u} [Liner X]

private lemma AffineBase.exists_third_diag' (B : AffineBase X) (hAP : IsAffinePlane X) :
    ∃ c : B.diag hAP, c ≠ (B.toTernar hAP).zero ∧ c ≠ (B.toTernar hAP).one := by
  obtain ⟨c, hc, hco, hce⟩ := hAP.isLong_three.exists_third_point (B.o_ne_diunit hAP)
  exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h), fun h => hce (congrArg Subtype.val h)⟩

private lemma AffineBase.isVertShear_iff_ternarPlane (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsVertShear hAP ↔
      ∀ c : B.diag hAP, ∃ A : LinerEquiv (TernarPlane (B.toTernar hAP))
        (TernarPlane (B.toTernar hAP)),
        TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero ⊆ fixSet A ∧
        A ((B.toTernar hAP).one, (B.toTernar hAP).zero) = ((B.toTernar hAP).one, c) := by
  let C := B.coordChartEquiv hAP
  have hCu : C B.u = ((B.toTernar hAP).one, (B.toTernar hAP).zero) := B.coordChart_u hAP
  have hCe : C (B.diunit hAP) = ((B.toTernar hAP).one, (B.toTernar hAP).one) :=
    B.coordChart_diag hAP (B.eDiag hAP)
  have hline_ue : C '' line B.u (B.diunit hAP) =
      TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).one := by
    rw [C.image_line, hCu, hCe]
    exact TernarPlane.line_eq_vertLine (B.toTernar hAP) (B.toTernar hAP).zero_ne_one
  have hline_ow : C '' line B.o B.w =
      TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero :=
    B.coordChart_image_vertAxis hAP
  constructor
  · intro hVS c
    set y := C.symm ((B.toTernar hAP).one, c)
    have hy : y ∈ line B.u (B.diunit hAP) := by
      have hmem : C y ∈ C '' line B.u (B.diunit hAP) := by
        rw [hline_ue]
        have : C y = ((B.toTernar hAP).one, c) := C.apply_symm_apply _
        exact congrArg Prod.fst this
      rcases hmem with ⟨q, hq, hqy⟩
      exact C.injective hqy ▸ hq
    obtain ⟨A, ⟨hfix, _⟩, hAu⟩ := hVS y hy
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans A.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans A.map_L_iff).trans C.symm.map_L_iff }
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ C '' line B.o B.w := hline_ow.symm ▸ hp
      rcases hp' with ⟨q, hq, rfl⟩
      change C (A (C.symm (C q))) = C q
      rw [C.symm_apply_apply, hfix hq]
    · change C (A (C.symm ((B.toTernar hAP).one, (B.toTernar hAP).zero))) =
        ((B.toTernar hAP).one, c)
      have hCu' : C.symm ((B.toTernar hAP).one, (B.toTernar hAP).zero) = B.u :=
        C.injective ((C.apply_symm_apply _).trans hCu.symm)
      rw [hCu', hAu]
      exact C.apply_symm_apply _
  · intro hVS y hy
    have hy1 : (C y).1 = (B.toTernar hAP).one := by
      have hmem : C y ∈ C '' line B.u (B.diunit hAP) := ⟨y, hy, rfl⟩
      rw [hline_ue] at hmem
      exact hmem
    obtain ⟨S, hSfix, hS10⟩ := hVS (C y).2
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hAu : A B.u = y := by
      change C.symm (S (C B.u)) = y
      apply C.injective
      rw [C.apply_symm_apply, hCu, hS10]
      exact Prod.ext hy1.symm rfl
    refine ⟨A, ⟨?_, hAu.symm ▸ hy⟩, hAu⟩
    intro q hq
    change C.symm (S (C q)) = q
    have hCq : C q ∈ TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero :=
      hline_ow ▸ ⟨q, hq, rfl⟩
    rw [hSfix hCq, C.symm_apply_apply]

/-- Theorem 32.4.5: A based affine plane is vertical-shear iff its ternar is vertical-shear. -/
theorem AffineBase.isVertShear_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsVertShear hAP ↔ (B.toTernar hAP).IsVertShear := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag' hAP
  rw [B.isVertShear_iff_ternarPlane hAP]
  constructor
  · intro h x a b c
    have h3' := ((M.vertShear_tfae h3 c).out 1 3).mp (h c)
    exact h3' x a b
  · intro h c
    exact ((M.vertShear_tfae h3 c).out 3 1).mp (fun x a b => h x a b c)

/-- Helper: in a vertical-shear based affine plane, for any two points `x, y` on the same vertical
line outside `line B.o B.w`, there is a vertical shear mapping `x` to `y`. -/
private lemma AffineBase.exists_vertShear_map (B : AffineBase X) (hAP : IsAffinePlane X)
    (hVS : B.IsVertShear hAP) {x y : X} (hx : x ∉ line B.o B.w)
    (hpar : IsParallel (line x y) (line B.o B.w)) :
    ∃ S : LinerEquiv X X, IsHypershear S ∧ S x = y ∧ line B.o B.w ⊆ fixSet S := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨1, ?_, rfl, fun _ _ => rfl⟩
    exact ⟨⟨line B.o B.w, isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis,
      fun _ _ => rfl⟩, fun z hz => absurd rfl hz⟩
  have hnotpar_ox_ue : ¬ IsParallel (line B.o x) (line B.u (B.diunit hAP)) := by
    intro hpar1
    have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hpar_ox_ow := hAP.isParallel_trans ⟨B.o, x, fun h => hx (h ▸ refl_left B.o B.w), rfl⟩
      ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
      B.isLine_vertAxis hpar1 hpar_ue_ow
    have heq := ((hAP.isParallel_iff ⟨B.o, x, fun h => hx (h ▸ refl_left B.o B.w), rfl⟩
      B.isLine_vertAxis).mp hpar_ox_ow).resolve_right
      (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left B.o x) (refl_left B.o B.w))
    exact hx (heq ▸ refl_right B.o x)
  have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
    ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
  have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
    isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
  have hdisj_xy_ow : line x y ∩ line B.o B.w = ∅ :=
    ((hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ B.isLine_vertAxis).mp hpar).resolve_left
      (fun h => hx (h ▸ refl_left x y))
  have hy : y ∉ line B.o B.w :=
    fun hy' => not_mem_of_inter_eq_empty hdisj_xy_ow (refl_right x y) hy'
  have hox : B.o ≠ x := fun h => hx (h ▸ refl_left B.o B.w)
  have hoy : B.o ≠ y := fun h => hy (h ▸ refl_left B.o B.w)
  have hnotpar_oy_ue : ¬ IsParallel (line B.o y) (line B.u (B.diunit hAP)) := by
    intro hpar1
    have hpar_oy_ow := hAP.isParallel_trans ⟨B.o, y, hoy, rfl⟩ hLine_ue B.isLine_vertAxis
      hpar1 hpar_ue_ow
    have heq := ((hAP.isParallel_iff ⟨B.o, y, hoy, rfl⟩ B.isLine_vertAxis).mp hpar_oy_ow)
      |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left B.o y)
        (refl_left B.o B.w))
    exact hy (heq ▸ refl_right B.o y)
  obtain ⟨x', hx'_ox, hx'_ue⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel ⟨B.o, x, hox, rfl⟩ hLine_ue hnotpar_ox_ue).exists
  obtain ⟨y', hy'_oy, hy'_ue⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel ⟨B.o, y, hoy, rfl⟩ hLine_ue hnotpar_oy_ue).exists
  obtain ⟨Sx, ⟨hSx_fix, _⟩, hSx_u⟩ := hVS x' hx'_ue
  obtain ⟨Sy, ⟨hSy_fix, _⟩, hSy_u⟩ := hVS y' hy'_ue
  let S : LinerEquiv X X := Sy * Sx⁻¹
  have hS_fix : line B.o B.w ⊆ fixSet S := by
    intro p hp
    change Sy (Sx.symm p) = p
    have h1 : Sx.symm p = p := Sx.injective ((Sx.apply_symm_apply p).trans (hSx_fix hp).symm)
    rw [h1, hSy_fix hp]
  have hS_x' : S x' = y' := by
    change Sy (Sx.symm x') = y'
    have h1 : Sx.symm x' = B.u := Sx.injective ((Sx.apply_symm_apply x').trans hSx_u.symm)
    rw [h1, hSy_u]
  have hSo : S B.o = B.o := hS_fix (refl_left B.o B.w)
  have hox' : B.o ≠ x' := by
    intro h; subst h
    have hdisj := ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
      (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
    exact not_mem_of_inter_eq_empty hdisj hx'_ue (refl_left B.o B.w)
  have hoy' : B.o ≠ y' := by
    intro h; subst h
    have hdisj := ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
      (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
    exact not_mem_of_inter_eq_empty hdisj hy'_ue (refl_left B.o B.w)
  have hS_ox : S '' line B.o x = line B.o y := by
    rw [← line_eq_of_mem (refl_left B.o x) hx'_ox hox', S.image_line, hSo, hS_x',
      line_eq_of_mem (refl_left B.o y) hy'_oy hoy']
  have hSx_oy : S x ∈ line B.o y := hS_ox ▸ ⟨x, refl_right B.o x, rfl⟩
  have hS_xy : S '' line x y = line x y := by
    have hHyp : IsHyperfixed S :=
      ⟨line B.o B.w, isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis, hS_fix⟩
    have hPara := hHyp.isParacentral_of_isAffine hAP.isAffine hAP.isRegular hAP.isPlaneLiner.ge
    by_cases hS1 : S = 1
    · rw [hS1, LinerEquiv.one_image]
    have hFixEq : fixSet S = line B.o B.w := by
      have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hS1
      have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis
      exact (hHL.2.2.2 (fixSet S) hH.1 hS_fix (Set.subset_univ _)).resolve_right
        (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    have hS_x'_ne : S x' ≠ x' := fun h => by
      have hmem : x' ∈ line B.o B.w := hFixEq ▸ h
      have hdisj := ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
        (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
      exact not_mem_of_inter_eq_empty hdisj hx'_ue hmem
    have hS_x_ne : S x ≠ x := fun h => hx (hFixEq ▸ h)
    have hpar_xx' : IsParallel (line x (S x)) (line x' (S x')) :=
      hPara _ ⟨x, hS_x_ne, rfl⟩ _ ⟨x', hS_x'_ne, rfl⟩
    have hline_x'y' : line x' (S x') = line B.u (B.diunit hAP) :=
      hLine_ue.line_eq hx'_ue (hS_x'.symm ▸ hy'_ue) hS_x'_ne.symm
    have hpar_xSx_xy : IsParallel (line x (S x)) (line x y) :=
      hAP.isParallel_trans ⟨x, S x, hS_x_ne.symm, rfl⟩ B.isLine_vertAxis ⟨x, y, hxy, rfl⟩
        (hAP.isParallel_trans ⟨x, S x, hS_x_ne.symm, rfl⟩ hLine_ue B.isLine_vertAxis
          (hline_x'y' ▸ hpar_xx') hpar_ue_ow)
        (isParallel_symm hpar)
    have hSx_xy : S x ∈ line x y := by
      have heq := ((hAP.isParallel_iff ⟨x, S x, hS_x_ne.symm, rfl⟩ ⟨x, y, hxy, rfl⟩).mp
        hpar_xSx_xy).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left x (S x)) (refl_left x y))
      exact heq ▸ refl_right x (S x)
    have hpar_img : IsParallel (S '' line x y) (line x y) := by
      have h0 : S '' line B.o B.w = line B.o B.w := by
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, hq, rfl⟩; rwa [hS_fix hq]
        · intro hp; exact ⟨p, hp, hS_fix hp⟩
      exact hAP.isParallel_trans ((S.isLine_image_iff _).mpr ⟨x, y, hxy, rfl⟩)
        B.isLine_vertAxis ⟨x, y, hxy, rfl⟩ (h0 ▸ S.isParallel_image hpar) (isParallel_symm hpar)
    exact ((hAP.isParallel_iff ((S.isLine_image_iff _).mpr ⟨x, y, hxy, rfl⟩)
      ⟨x, y, hxy, rfl⟩).mp hpar_img).resolve_right
      (fun hemp => not_mem_of_inter_eq_empty hemp ⟨x, refl_left x y, rfl⟩ hSx_xy)
  have hSx_xy : S x ∈ line x y := hS_xy ▸ ⟨x, refl_left x y, rfl⟩
  have hnotpar_oy_xy : ¬ IsParallel (line B.o y) (line x y) := by
    intro hpar1
    have hpar2 := hAP.isParallel_trans ⟨B.o, y, hoy, rfl⟩ ⟨x, y, hxy, rfl⟩ B.isLine_vertAxis
      hpar1 hpar
    have heq := ((hAP.isParallel_iff ⟨B.o, y, hoy, rfl⟩ B.isLine_vertAxis).mp hpar2).resolve_right
      (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left B.o y) (refl_left B.o B.w))
    exact hy (heq ▸ refl_right B.o y)
  have hSx_eq : S x = y :=
    (hAP.existsUnique_inter_of_not_isParallel ⟨B.o, y, hoy, rfl⟩ ⟨x, y, hxy, rfl⟩
      hnotpar_oy_xy).unique ⟨hSx_oy, hSx_xy⟩ ⟨refl_right B.o y, refl_right x y⟩
  exact ⟨S, isHypershear_of_fixLine_of_disjoint hAP B.isLine_vertAxis hS_fix hx
    (hSx_eq ▸ hdisj_xy_ow), hSx_eq, hS_fix⟩

/-- Theorem 32.4.7: Characterization of vertical-translation and vertical-shear based affine
planes. -/
theorem AffineBase.isVertTranslation_and_isVertShear_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsVertTranslation ∧ B.IsVertShear hAP,
      (B.toTernar hAP).IsVertTranslation ∧ (B.toTernar hAP).IsVertShear,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssocPlus,
      ∀ L : Set X, IsLine L → IsParallel L (line B.o B.w) →
        ∀ x y : X, x ∉ L → y ∉ L → line x y ∩ L = ∅ →
        ∃ A : LinerEquiv X X, IsHypershear A ∧ A x = y ∧ L ⊆ fixSet A,
      B.IsVertShear hAP ∧ ∀ y ∈ line B.o B.w, y ≠ B.o →
        ∃ A : LinerEquiv X X, A B.o = y ∧ line B.u (B.diunit hAP) ⊆ fixSet A
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := by
    have hV := (B.isVertTranslation_tfae hAP).out 1 2
    rw [hV, B.isVertShear_iff_ternar hAP]
  tfae_have 2 ↔ 3 := by
    constructor
    · rintro ⟨hVT, hVS⟩
      have hLin := hVT.isLinear_and_isPlusEqPuls.1
      have ⟨hLD, hAP'⟩ := (M.isVertShear_iff_of_isLinear hLin).mp hVS
      exact ⟨hLin, hLD, hAP'⟩
    · rintro ⟨hLin, hLD, hAP'⟩
      exact ⟨((B.isVertTranslation_tfae hAP).out 3 2).mp (And.intro hLin hAP'),
        (M.isVertShear_iff_of_isLinear hLin).mpr ⟨hLD, hAP'⟩⟩
  tfae_have 1 → 4 := by
    rintro ⟨hVT, hVS⟩ L hL hparL x y hxL hyL hdisj
    by_cases hxy : x = y
    · subst hxy
      refine ⟨1, ?_, rfl, fun _ _ => rfl⟩
      exact ⟨⟨L, isHyperplane_of_isLine_of_isAffinePlane hAP hL, fun _ _ => rfl⟩,
        fun z hz => absurd rfl hz⟩
    have hpar_xy_L : IsParallel (line x y) L :=
      (hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ hL).mpr (Or.inr hdisj)
    have hpar_xy_ow : IsParallel (line x y) (line B.o B.w) :=
      hAP.isParallel_trans ⟨x, y, hxy, rfl⟩ hL B.isLine_vertAxis hpar_xy_L hparL
    by_cases hLow : L = line B.o B.w
    · subst hLow
      exact B.exists_vertShear_map hAP hVS hxL hpar_xy_ow
    have hAffSp : IsAffineSpace X :=
      isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
    obtain ⟨L'', hL'', hparL'', hdisjL''⟩ :=
      exists_parallel_line_disjoint_union hAffSp hL B.isLine_vertAxis hparL
    have hparL''_ow : IsParallel L'' (line B.o B.w) :=
      hAP.isParallel_trans hL'' hL B.isLine_vertAxis hparL'' hparL
    obtain ⟨z, hzL, _⟩ := hL.exists_two_ne
    have hxz : x ≠ z := fun h => hxL (h ▸ hzL)
    have hyz : y ≠ z := fun h => hyL (h ▸ hzL)
    have hnp_xz_ow : ¬ IsParallel (line x z) (line B.o B.w) := by
      intro hp
      have hpL := hAP.isParallel_trans ⟨x, z, hxz, rfl⟩ B.isLine_vertAxis hL hp
        (isParallel_symm hparL)
      have heq := ((hAP.isParallel_iff ⟨x, z, hxz, rfl⟩ hL).mp hpL).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right x z) hzL)
      exact hxL (heq ▸ refl_left x z)
    have hnp_yz_ow : ¬ IsParallel (line y z) (line B.o B.w) := by
      intro hp
      have hpL := hAP.isParallel_trans ⟨y, z, hyz, rfl⟩ B.isLine_vertAxis hL hp
        (isParallel_symm hparL)
      have heq := ((hAP.isParallel_iff ⟨y, z, hyz, rfl⟩ hL).mp hpL).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right y z) hzL)
      exact hyL (heq ▸ refl_left y z)
    have hnp_xz_L'' : ¬ IsParallel (line x z) L'' := fun hp =>
      hnp_xz_ow (hAP.isParallel_trans ⟨x, z, hxz, rfl⟩ hL'' B.isLine_vertAxis hp hparL''_ow)
    have hnp_yz_L'' : ¬ IsParallel (line y z) L'' := fun hp =>
      hnp_yz_ow (hAP.isParallel_trans ⟨y, z, hyz, rfl⟩ hL'' B.isLine_vertAxis hp hparL''_ow)
    obtain ⟨x', hx'_xz, hx'_ow⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨x, z, hxz, rfl⟩ B.isLine_vertAxis hnp_xz_ow).exists
    obtain ⟨x'', hx''_xz, hx''_L''⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨x, z, hxz, rfl⟩ hL'' hnp_xz_L'').exists
    obtain ⟨y', hy'_yz, hy'_ow⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨y, z, hyz, rfl⟩ B.isLine_vertAxis hnp_yz_ow).exists
    obtain ⟨y'', hy''_yz, hy''_L''⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨y, z, hyz, rfl⟩ hL'' hnp_yz_L'').exists
    obtain ⟨Tx', hTx', hTx'_o⟩ := hVT x' hx'_ow
    obtain ⟨Ty', hTy', hTy'_o⟩ := hVT y' hy'_ow
    have hPA := isProaffine_of_isAffine hAP.isAffine
    let T : LinerEquiv X X := Ty' * Tx'⁻¹
    have hT : IsTranslation T :=
      (traSubgroup hPA hAP.isRegular hAP.isPlaneLiner.ge).mul_mem hTy'
        ((traSubgroup hPA hAP.isRegular hAP.isPlaneLiner.ge).inv_mem hTx')
    have hTx'_y' : T x' = y' := by
      change Ty' (Tx'.symm x') = y'
      have h1 : Tx'.symm x' = B.o := Tx'.injective ((Tx'.apply_symm_apply x').trans hTx'_o.symm)
      rw [h1, hTy'_o]
    have hT_vert : ∀ Λ : Set X, IsLine Λ → IsParallel Λ (line B.o B.w) → T '' Λ = Λ := by
      intro Λ hΛ hparΛ
      by_cases hT1 : T = 1
      · rw [hT1, LinerEquiv.one_image]
      have hL0 : line B.o B.w ∈ orbitLines T := by
        refine ⟨x', ?_⟩
        rw [hTx'_y']
        exact (B.isLine_vertAxis.line_eq hx'_ow hy'_ow (fun h =>
          hT.apply_ne_self hT1 x' (hTx'_y'.trans h.symm))).symm
      exact hT.image_eq_of_isParallel hAffSp B.isLine_vertAxis hΛ
        (hT.orbitLines_map_eq hT1 hL0) hparΛ
    have hTx''_L'' : T x'' ∈ L'' := hT_vert L'' hL'' hparL''_ow ▸ ⟨x'', hx''_L'', rfl⟩
    have hTx''_not_ow : T x'' ∉ line B.o B.w := fun h =>
      not_mem_of_inter_eq_empty hdisjL'' hTx''_L'' (Or.inr h)
    obtain ⟨S, hS_hs, hS_x'', hS_fix⟩ :
        ∃ S : LinerEquiv X X, IsHypershear S ∧ S (T x'') = y'' ∧ line B.o B.w ⊆ fixSet S := by
      by_cases hEq : T x'' = y''
      · refine ⟨1, ?_, hEq, fun _ _ => rfl⟩
        exact ⟨⟨line B.o B.w, isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis,
          fun _ _ => rfl⟩, fun p hp => absurd rfl hp⟩
      · exact B.exists_vertShear_map hAP hVS hTx''_not_ow
          (by rw [hL''.line_eq hTx''_L'' hy''_L'' hEq]; exact hparL''_ow)
    let A : LinerEquiv X X := S * T
    have hA_x' : A x' = y' := by
      change S (T x') = y'; rw [hTx'_y', hS_fix hy'_ow]
    have hA_x'' : A x'' = y'' := hS_x''
    have hS_vert : ∀ Λ : Set X, IsLine Λ → IsParallel Λ (line B.o B.w) → S '' Λ = Λ := by
      intro Λ hΛ hparΛ
      by_cases hS1 : S = 1
      · rw [hS1, LinerEquiv.one_image]
      have hS_par :=
        hS_hs.1.isParacentral_of_isAffine hAP.isAffine hAP.isRegular hAP.isPlaneLiner.ge
      have hS_fix_eq : fixSet S = line B.o B.w := by
        have hH := hS_hs.1.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
          hAP.isPlaneLiner.ge hS1
        have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis
        exact (hHL.2.2.2 (fixSet S) hH.1 hS_fix (Set.subset_univ _)).resolve_right
          (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
      by_cases hΛow : Λ = line B.o B.w
      · subst hΛow
        ext p; simp only [Set.mem_image]; constructor
        · rintro ⟨q, hq, rfl⟩; rwa [hS_fix hq]
        · intro hp; exact ⟨p, hp, hS_fix hp⟩
      obtain ⟨p, hpΛ, _⟩ := hΛ.exists_two_ne
      have hdisjΛ : Λ ∩ line B.o B.w = ∅ :=
        ((hAP.isParallel_iff hΛ B.isLine_vertAxis).mp hparΛ).resolve_left hΛow
      have hp_not_ow : p ∉ line B.o B.w := fun h => not_mem_of_inter_eq_empty hdisjΛ hpΛ h
      have hSp_ne : S p ≠ p := fun h => hp_not_ow (hS_fix_eq ▸ h)
      have hsub_p : IsSubparallel (line p (S p)) (line B.o B.w) :=
        hS_fix_eq ▸ hS_hs.2 p (hS_fix_eq ▸ hp_not_ow)
      have hpar_p : IsParallel (line p (S p)) (line B.o B.w) :=
        ⟨hsub_p, (isSubparallel_comm_of_rank_eq hAP.isKRanked_three (by norm_num)
          (isFlat_line p (S p)) (isFlat_of_isLine B.isLine_vertAxis)
          (((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, S p, hSp_ne.symm, rfl⟩).2.trans
            ((isLine_iff_isFlat_and_rank_eq_two _).mp B.isLine_vertAxis).2.symm)
          (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp B.isLine_vertAxis).2]; norm_num)).mp
          hsub_p⟩
      have hpar_pΛ := hAP.isParallel_trans ⟨p, S p, hSp_ne.symm, rfl⟩ B.isLine_vertAxis hΛ
        hpar_p (isParallel_symm hparΛ)
      have hSp_Λ : S p ∈ Λ :=
        (((hAP.isParallel_iff ⟨p, S p, hSp_ne.symm, rfl⟩ hΛ).mp hpar_pΛ).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left p (S p)) hpΛ)) ▸ refl_right p (S p)
      have hS_ow : S '' line B.o B.w = line B.o B.w := by
        ext q; simp only [Set.mem_image]; constructor
        · rintro ⟨r, hr, rfl⟩; rwa [hS_fix hr]
        · intro hq; exact ⟨q, hq, hS_fix hq⟩
      have hpar_img : IsParallel (S '' Λ) Λ :=
        hAP.isParallel_trans ((S.isLine_image_iff Λ).mpr hΛ) B.isLine_vertAxis hΛ
          (hS_ow ▸ S.isParallel_image hparΛ) (isParallel_symm hparΛ)
      exact ((hAP.isParallel_iff ((S.isLine_image_iff Λ).mpr hΛ) hΛ).mp hpar_img).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp ⟨p, hpΛ, rfl⟩ hSp_Λ)
    have hA_vert : ∀ Λ : Set X, IsLine Λ → IsParallel Λ (line B.o B.w) → A '' Λ = Λ := by
      intro Λ hΛ hparΛ
      change (S * T) '' Λ = Λ
      rw [LinerEquiv.mul_image, hT_vert Λ hΛ hparΛ, hS_vert Λ hΛ hparΛ]
    have hx'x'' : x' ≠ x'' := fun h =>
      not_mem_of_inter_eq_empty hdisjL'' hx''_L'' (Or.inr (h ▸ hx'_ow))
    have hy'y'' : y' ≠ y'' := fun h =>
      not_mem_of_inter_eq_empty hdisjL'' hy''_L'' (Or.inr (h ▸ hy'_ow))
    have hline_x'x'' : line x' x'' = line x z := line_eq_of_mem hx'_xz hx''_xz hx'x''
    have hline_y'y'' : line y' y'' = line y z := line_eq_of_mem hy'_yz hy''_yz hy'y''
    have hA_xz : A '' line x z = line y z := by
      rw [← hline_x'x'', A.image_line, hA_x', hA_x'', hline_y'y'']
    have hAz_L : A z ∈ L := hA_vert L hL hparL ▸ ⟨z, hzL, rfl⟩
    have hAz_yz : A z ∈ line y z := hA_xz ▸ ⟨z, refl_right x z, rfl⟩
    have hnp_yz_L : ¬ IsParallel (line y z) L := fun hp =>
      hnp_yz_ow (hAP.isParallel_trans ⟨y, z, hyz, rfl⟩ hL B.isLine_vertAxis hp hparL)
    have hAz : A z = z :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨y, z, hyz, rfl⟩ hL hnp_yz_L).unique
        ⟨hAz_yz, hAz_L⟩ ⟨refl_right y z, hzL⟩
    have hA_para : IsParacentral A := by
      intro L₁ hL₁ L₂ hL₂
      rcases hL₁ with ⟨p, hpne, rfl⟩
      rcases hL₂ with ⟨q, hqne, rfl⟩
      have hpar_p : IsParallel (line p (A p)) (line B.o B.w) := by
        have hp_v := parallelThrough_spec hAP B.isLine_vertAxis p
        have hAp : A p ∈ parallelThrough hAP B.isLine_vertAxis p :=
          hA_vert _ hp_v.1 hp_v.2.2 ▸ ⟨p, hp_v.2.1, rfl⟩
        rw [hp_v.1.line_eq hp_v.2.1 hAp hpne.symm]
        exact hp_v.2.2
      have hpar_q : IsParallel (line q (A q)) (line B.o B.w) := by
        have hq_v := parallelThrough_spec hAP B.isLine_vertAxis q
        have hAq : A q ∈ parallelThrough hAP B.isLine_vertAxis q :=
          hA_vert _ hq_v.1 hq_v.2.2 ▸ ⟨q, hq_v.2.1, rfl⟩
        rw [hq_v.1.line_eq hq_v.2.1 hAq hqne.symm]
        exact hq_v.2.2
      exact hAP.isParallel_trans ⟨p, A p, hpne.symm, rfl⟩ B.isLine_vertAxis
        ⟨q, A q, hqne.symm, rfl⟩ hpar_p (isParallel_symm hpar_q)
    have hAx_xy : A x ∈ line x y := hA_vert (line x y) ⟨x, y, hxy, rfl⟩ hpar_xy_ow ▸
      ⟨x, refl_left x y, rfl⟩
    have hAx_yz : A x ∈ line y z := hA_xz ▸ ⟨x, refl_left x z, rfl⟩
    have hnp_yz_xy : ¬ IsParallel (line y z) (line x y) := fun hp =>
      hnp_yz_ow (hAP.isParallel_trans ⟨y, z, hyz, rfl⟩ ⟨x, y, hxy, rfl⟩ B.isLine_vertAxis
        hp hpar_xy_ow)
    have hAx : A x = y :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨y, z, hyz, rfl⟩ ⟨x, y, hxy, rfl⟩
        hnp_yz_xy).unique ⟨hAx_yz, hAx_xy⟩ ⟨refl_left y z, refl_right x y⟩
    have hAne : A ≠ 1 := fun h => hxy (by rw [← hAx, h, LinerEquiv.one_apply])
    have hNotTr : ¬ IsTranslation A := fun hTr => hTr.apply_ne_self hAne z hAz
    have hHypA : IsHyperfixed A := by
      rcases (isParacentral_iff_isTranslation_or_isHypershear_or_isHyperscale hAP.isLong_three
        hAP.isAffine hAP.isRegular hAP.isPlaneLiner.ge A).mp hA_para with hTr | hSh | hSc
      · exact absurd hTr hNotTr
      · exact hSh.1
      · exact hSc.1
    have hFixA_hyp := hHypA.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
      hAP.isPlaneLiner.ge hAne
    have hFixA_line : IsLine (fixSet A) := by
      rw [isLine_iff_isFlat_and_rank_eq_two]
      refine ⟨hFixA_hyp.1, ?_⟩
      have h1 : relRank (fixSet A) Set.univ = 1 := relRank_eq_one_of_isHyperplane hFixA_hyp
      have h2 := rank_eq_add_relRank (A := fixSet A) (B := Set.univ)
        (flatHull_mono (Set.subset_univ _))
        (hasKExchange_of_hasExchange (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAP.isRegular).1).2 _)
      rw [hAP.isPlaneLiner, h1] at h2
      exact cardinal_add_right_cancel (h2.symm.trans (by norm_num)) (Or.inl (by norm_num))
    have hFixA_eq : fixSet A = L := by
      have hdisj_fix_ow : fixSet A ∩ line B.o B.w = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hpfix hpow
        have hSp : S (T p) = T p := hS_fix (hT_vert _ B.isLine_vertAxis (isParallel_refl _) ▸
          ⟨p, hpow, rfl⟩)
        have hTp : T p = p := hSp.symm.trans hpfix
        have hT1 : T = 1 := hT.eq_of_apply_eq hAP.isProclus hAP.isPlaneLiner.ge
          isTranslation_one hTp
        have hx'y' : x' = y' := by rw [← hTx'_y', hT1, LinerEquiv.one_apply]
        have hxz_eq_yz : line x z = line y z := by
          have hx'z : x' ≠ z := fun h =>
            not_mem_of_inter_eq_empty ((hAP.isParallel_iff hL B.isLine_vertAxis).mp hparL
              |>.resolve_left hLow) hzL (h ▸ hx'_ow)
          rw [← line_eq_of_mem hx'_xz (refl_right x z) hx'z, hx'y',
            line_eq_of_mem hy'_yz (refl_right y z) (hx'y' ▸ hx'z)]
        have hy_xz : y ∈ line x z := hxz_eq_yz ▸ refl_left y z
        have heq_line : line x y = line x z := line_eq_of_mem (refl_left x z) hy_xz hxy
        exact not_mem_of_inter_eq_empty hdisj (heq_line ▸ refl_right x z) hzL
      have hpar_fix_ow : IsParallel (fixSet A) (line B.o B.w) :=
        (hAP.isParallel_iff hFixA_line B.isLine_vertAxis).mpr (Or.inr hdisj_fix_ow)
      have hpar_fix_L : IsParallel (fixSet A) L :=
        hAP.isParallel_trans hFixA_line B.isLine_vertAxis hL hpar_fix_ow (isParallel_symm hparL)
      exact ((hAP.isParallel_iff hFixA_line hL).mp hpar_fix_L).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp hAz hzL)
    -- Actually let's prove `hFixA_eq : fixSet A = L` cleanly using `fixSet A ∩ line B.o B.w = ∅`!
    exact ⟨A, isHypershear_of_fixLine_of_disjoint hAP hL (hFixA_eq ▸ Set.Subset.refl _) hxL
      (hAx ▸ hdisj), hAx, hFixA_eq ▸ Set.Subset.refl _⟩
  tfae_have 4 → 5 := by
    intro h4
    have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
      ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
    have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hdisj_ue_ow : line B.u (B.diunit hAP) ∩ line B.o B.w = ∅ :=
      ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
        (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
    refine ⟨?_, ?_⟩
    · intro y hy
      have hu_not_ow : B.u ∉ line B.o B.w := B.isTriangle.not_mem_line_bc
      have hy_not_ow : y ∉ line B.o B.w := fun h => not_mem_of_inter_eq_empty hdisj_ue_ow hy h
      have hdisj : line B.u y ∩ line B.o B.w = ∅ := by
        by_cases huy : B.u = y
        · rw [huy]; exact line_self_inter_eq_empty hy_not_ow
        · rw [hLine_ue.line_eq (refl_left B.u (B.diunit hAP)) hy huy]; exact hdisj_ue_ow
      obtain ⟨A, _, hAu, hfix⟩ := h4 (line B.o B.w) B.isLine_vertAxis (isParallel_refl _)
        B.u y hu_not_ow hy_not_ow hdisj
      exact ⟨A, ⟨hfix, hAu.symm ▸ hy⟩, hAu⟩
    · intro y hy hyo
      have ho_not_ue : B.o ∉ line B.u (B.diunit hAP) := fun h =>
        not_mem_of_inter_eq_empty hdisj_ue_ow h (refl_left B.o B.w)
      have hy_not_ue : y ∉ line B.u (B.diunit hAP) := fun h =>
        not_mem_of_inter_eq_empty hdisj_ue_ow h hy
      have hdisj : line B.o y ∩ line B.u (B.diunit hAP) = ∅ := by
        rw [B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy hyo.symm, Set.inter_comm]
        exact hdisj_ue_ow
      obtain ⟨A, _, hAo, hfix⟩ := h4 (line B.u (B.diunit hAP)) hLine_ue hpar_ue_ow
        B.o y ho_not_ue hy_not_ue hdisj
      exact ⟨A, hAo, hfix⟩
  tfae_have 5 → 1 := by
    rintro ⟨hVS, h5⟩
    refine ⟨?_, hVS⟩
    intro y hy
    by_cases hyo : y = B.o
    · subst hyo; exact ⟨1, isTranslation_one, rfl⟩
    obtain ⟨A, hAo, hAfix⟩ := h5 y hy hyo
    have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
      ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
    have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hdisj_ue_ow : line B.u (B.diunit hAP) ∩ line B.o B.w = ∅ :=
      ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
        (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
    have ho_not_ue : B.o ∉ line B.u (B.diunit hAP) := fun h =>
      not_mem_of_inter_eq_empty hdisj_ue_ow h (refl_left B.o B.w)
    have hA_hs : IsHypershear A := isHypershear_of_fixLine_of_disjoint hAP hLine_ue hAfix ho_not_ue
      (by rw [hAo, B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy (Ne.symm hyo), Set.inter_comm]
          exact hdisj_ue_ow)
    have hAne : A ≠ 1 := fun h => hyo (by rw [← hAo, h, LinerEquiv.one_apply])
    have hFixA : fixSet A = line B.u (B.diunit hAP) := by
      have hH := hA_hs.1.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hAne
      have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP hLine_ue
      exact (hHL.2.2.2 (fixSet A) hH.1 hAfix (Set.subset_univ _)).resolve_right
        (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    have hnp_horiz_ue : ¬ IsParallel (B.horizLine hAP y) (line B.u (B.diunit hAP)) := fun hp =>
      B.not_isParallel_horizAxis_vertAxis (hAP.isParallel_trans B.isLine_horizAxis
        (B.horizLine_spec hAP y).1 B.isLine_vertAxis
        (isParallel_symm (B.horizLine_spec hAP y).2.2)
        (hAP.isParallel_trans (B.horizLine_spec hAP y).1 hLine_ue B.isLine_vertAxis hp hpar_ue_ow))
    obtain ⟨z, hz_hor, hz_ue⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel (B.horizLine_spec hAP y).1 hLine_ue
        hnp_horiz_ue).exists
    obtain ⟨S, ⟨hSfix, _⟩, hSu⟩ := hVS z hz_ue
    have hzu : z ≠ B.u := by
      intro h; subst h
      have heq := parallelThrough_unique hAP B.isLine_horizAxis (B.horizLine_spec hAP y).1
        hz_hor (B.horizLine_spec hAP y).2.2
      have h2 := parallelThrough_eq_self hAP B.isLine_horizAxis (refl_right B.o B.u)
      have hy_ou : y ∈ line B.o B.u := h2 ▸ heq ▸ (B.horizLine_spec hAP y).2.1
      have : line B.o y = line B.o B.u := B.isLine_horizAxis.line_eq (refl_left B.o B.u) hy_ou
        (Ne.symm hyo)
      exact B.horizAxis_ne_vertAxis (this.symm.trans
        (B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy (Ne.symm hyo)))
    have hS_hs : IsHypershear S := isHypershear_of_fixLine_of_disjoint hAP B.isLine_vertAxis
      hSfix B.isTriangle.not_mem_line_bc
      (by rw [hSu, hLine_ue.line_eq (refl_left B.u (B.diunit hAP)) hz_ue hzu.symm]
          exact hdisj_ue_ow)
    have hSne : S ≠ 1 := fun h => hzu (by rw [← hSu, h, LinerEquiv.one_apply])
    have hFixS : fixSet S = line B.o B.w := by
      have hH := hS_hs.1.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hSne
      have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis
      exact (hHL.2.2.2 (fixSet S) hH.1 hSfix (Set.subset_univ _)).resolve_right
        (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    have hyz : y ≠ z := fun h => not_mem_of_inter_eq_empty hdisj_ue_ow (h ▸ hz_ue) hy
    have hpar_yz_ou : IsParallel (line y z) (line B.o B.u) := by
      rw [(B.horizLine_spec hAP y).1.line_eq (B.horizLine_spec hAP y).2.1 hz_hor hyz]
      exact (B.horizLine_spec hAP y).2.2
    have hpar_ou_yz : IsParallel (line B.o B.u) (line (A B.o) (S B.u)) := by
      rw [hAo, hSu]; exact isParallel_symm hpar_yz_ou
    have hSA := hA_hs.mul_isTranslation_and_comm hAP.isPlayfair hAP.isPlaneLiner hS_hs
      (by rw [hFixA, hFixS]; exact hdisj_ue_ow)
      (by rw [hFixS]; exact refl_left B.o B.w)
      (by rw [hFixA]; exact refl_left B.u (B.diunit hAP))
      hpar_ou_yz
    refine ⟨S * A, hSA.1 ▸ hSA.2, ?_⟩
    rw [LinerEquiv.mul_apply, hAo, hSfix hy]
  tfae_finish

/-- Theorem 32.4.8: Characterization of translation and vertical-shear based affine planes. -/
theorem AffineBase.isTranslation_and_isVertShear_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsTranslation ∧ (B.toTernar hAP).IsVertShear,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsHorizTranslation ∧
        (B.toTernar hAP).IsVertShear,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssocPlus,
      IsTranslationLiner X ∧ B.IsVertShear hAP,
      B.IsHorizTranslation ∧ B.IsVertShear hAP
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 → 2 := fun ⟨hTr, hVS⟩ =>
    ⟨hTr.1.isLinear_and_isPlusEqPuls.1, hTr.2, hVS⟩
  tfae_have 2 → 3 := fun ⟨hLin, hHT, hVS⟩ =>
    let ⟨hRD, hAP'⟩ := (M.isHorizTranslation_iff_of_isLinear hLin).mp hHT
    let ⟨hLD, _⟩ := (M.isVertShear_iff_of_isLinear hLin).mp hVS
    ⟨hLin, ⟨hLD, hRD⟩, hAP'⟩
  tfae_have 3 → 1 := fun ⟨hLin, ⟨hLD, hRD⟩, hAP'⟩ =>
    ⟨⟨((B.isVertTranslation_tfae hAP).out 3 2).mp (And.intro hLin hAP'),
      (M.isHorizTranslation_iff_of_isLinear hLin).mpr ⟨hRD, hAP'⟩⟩,
      (M.isVertShear_iff_of_isLinear hLin).mpr ⟨hLD, hAP'⟩⟩
  tfae_have 1 ↔ 4 := by
    have hT := (B.isTranslationLiner_ternar_tfae hAP).out 1 3
    rw [hT.symm, B.isVertShear_iff_ternar hAP]
  tfae_have 4 → 5 := by
    rintro ⟨hTr, hVS⟩
    have h2 := ((B.isTranslationLiner_tfae hAP).out 1 2).mp hTr
    exact ⟨h2.1, hVS⟩
  tfae_have 5 → 4 := by
    rintro ⟨hHT, hVS⟩
    suffices hVT : B.IsVertTranslation by
      exact ⟨((B.isTranslationLiner_tfae hAP).out 2 1).mp (And.intro hHT hVT), hVS⟩
    have h5 : B.IsVertShear hAP ∧ ∀ y ∈ line B.o B.w, y ≠ B.o →
        ∃ A : LinerEquiv X X, A B.o = y ∧ line B.u (B.diunit hAP) ⊆ fixSet A := by
      refine ⟨hVS, fun y hy hyo => ?_⟩
      obtain ⟨H, hH, hHo⟩ := hHT B.u (refl_right B.o B.u)
      set y' := H.symm y
      set u' := H.symm B.o
      have hH_ow : H '' line B.o B.w = line B.u (B.diunit hAP) := by
        have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
          ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
        have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
          isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
        have h1 := parallelThrough_unique hAP B.isLine_vertAxis
          ((H.isLine_image_iff _).mpr B.isLine_vertAxis) ⟨B.o, refl_left B.o B.w, hHo⟩
          (hH.isDilation _ B.isLine_vertAxis)
        have h2 := parallelThrough_unique hAP B.isLine_vertAxis hLine_ue
          (refl_left B.u (B.diunit hAP)) hpar_ue_ow
        exact h1.trans h2.symm
      have hu'_not_ow : u' ∉ line B.o B.w := by
        intro h
        have : B.o ∈ line B.u (B.diunit hAP) := hH_ow ▸ ⟨u', h, H.apply_symm_apply B.o⟩
        have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
          ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
        have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
          isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
        have hdisj := ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
          (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
        exact not_mem_of_inter_eq_empty hdisj this (refl_left B.o B.w)
      have hpar_u'y' : IsParallel (line u' y') (line B.o B.w) := by
        have himg : H.symm '' line B.o B.w = line u' y' := by
          rw [← B.isLine_vertAxis.line_eq (refl_left B.o B.w) hy (Ne.symm hyo), H.symm.image_line]
        rw [← himg]
        exact hH.isDilation.inv _ B.isLine_vertAxis
      obtain ⟨S, _, hSu', hSfix⟩ := B.exists_vertShear_map hAP hVS hu'_not_ow hpar_u'y'
      refine ⟨H * S * H⁻¹, ?_, ?_⟩
      · change H (S (H.symm B.o)) = y
        rw [hSu', H.apply_symm_apply]
      · intro p hp
        have hp' : p ∈ H '' line B.o B.w := hH_ow.symm ▸ hp
        rcases hp' with ⟨q, hq, rfl⟩
        change H (S (H.symm (H q))) = H q
        rw [H.symm_apply_apply, hSfix hq]
    have h1 := ((B.isVertTranslation_and_isVertShear_tfae hAP).out 5 1).mp h5
    exact h1.1
  tfae_finish

end BasedVertShears

/-! ### Horizontal shears on translation ternars (Proposition 32.4.9) -/

section HorizShears

variable {R : Type u} (M : Ternar R)

/-- Right division `y / a` in a ternar `M` (unique `q` with `M.dot q a = y`). -/
noncomputable def Ternar.rDiv (y : R) {a : R} (ha : a ≠ M.zero) : R :=
  Classical.choose (M.operations_properties.2.2.1.2.2 a ha y).1.exists

lemma Ternar.rDiv_mul (y : R) {a : R} (ha : a ≠ M.zero) : M.dot (M.rDiv y ha) a = y :=
  Classical.choose_spec (M.operations_properties.2.2.1.2.2 a ha y).1.exists

lemma Ternar.rDiv_unique {y q a : R} (ha : a ≠ M.zero) (h : M.dot q a = y) :
    q = M.rDiv y ha :=
  (M.operations_properties.2.2.1.2.2 a ha y).1.unique h (M.rDiv_mul y ha)

lemma Ternar.rDiv_zero {a : R} (ha : a ≠ M.zero) : M.rDiv M.zero ha = M.zero :=
  (M.rDiv_unique ha (M.t1_zero_left a M.zero)).symm

/-- Proposition 32.4.9: Algebraic characterization of horizontal shears of `TernarPlane M`
for a translation ternar `M`. -/
theorem Ternar.horizShear_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (hTr : M.IsTranslation) {c : R} (hc : c ≠ M.zero) :
    List.TFAE [
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        TernarPlane.nonVertLine M M.zero M.zero ⊆ fixSet A ∧
        A (M.zero, M.one) = (M.rDiv M.one hc, M.one),
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M, A p = (M.plus p.1 (M.rDiv p.2 hc), p.2),
      ∀ (a : R) (ha : a ≠ M.zero),
        (∀ y : R, M.plus (M.rDiv y ha) (M.rDiv y hc) = M.zero) ∨
        ∃ (b : R) (hb : b ≠ M.zero),
          ∀ y : R, M.plus (M.rDiv y ha) (M.rDiv y hc) = M.rDiv y hb
    ] := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  have hAffSp : IsAffineSpace (TernarPlane M) :=
    isAffineSpace_of_isPlayfair_isPlaneLiner hAP.isPlayfair hAP.isPlaneLiner
  have hLin : M.IsLinear := hTr.1.isLinear_and_isPlusEqPuls.1
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  have ⟨hRD, hAssoc⟩ := (M.isHorizTranslation_iff_of_isLinear hLin).mp hTr.2
  have hComm : M.IsCommPlus := by
    let B := TernarPlane.canonBase M h3
    have hTrL : IsTranslationLiner (TernarPlane M) := by
      have hT : (B.toTernar hAP).IsTranslation := by
        let e := TernarPlane.baseTernarEquiv M h3
        refine ⟨fun x a b s => ?_, fun x a b s => ?_⟩
        · have he : ∀ z, e.toFun (e.symm z) = z := e.toEquiv.apply_symm_apply
          have h1e : e.toFun M.one = (B.toTernar hAP).one := e.map_one
          have h1 := congrArg e.toFun (hTr.1 (e.symm x) (e.symm a) (e.symm b) (e.symm s))
          simp only [Ternar.plus] at h1 ⊢
          rw [e.map_T, e.map_T, e.map_T, e.map_T, h1e, he, he, he, he] at h1
          exact h1
        · have he : ∀ z, e.toFun (e.symm z) = z := e.toEquiv.apply_symm_apply
          have h1e : e.toFun M.one = (B.toTernar hAP).one := e.map_one
          have h1 := congrArg e.toFun (hTr.2 (e.symm x) (e.symm a) (e.symm b) (e.symm s))
          simp only [Ternar.plus] at h1 ⊢
          rw [e.map_T, e.map_T, e.map_T, e.map_T, h1e, he, he, he, he] at h1
          exact h1
      exact ((B.isTranslationLiner_ternar_tfae hAP).out 3 1).mp hT
    have hC := B.isCommPlus_of_isTranslationLiner hAP hAffSp hTrL
    let e := TernarPlane.baseTernarEquiv M h3
    intro x y
    apply e.injective
    have h1 := hC (e x) (e y)
    change e.toFun (M.T x M.one y) = e.toFun (M.T y M.one x)
    have h1e : e.toFun M.one = (B.toTernar hAP).one := e.map_one
    rw [e.map_T, e.map_T, h1e]
    exact h1
  have hRD' : ∀ a b d, M.dot (M.plus a b) d = M.plus (M.dot a d) (M.dot b d) := hRD
  have hComm' : ∀ a b, M.plus a b = M.plus b a := hComm
  have hAssoc' : ∀ a b d, M.plus (M.plus a b) d = M.plus a (M.plus b d) := hAssoc
  let neg : R → R := fun x => Classical.choose (M.operations_properties.1.2.1 x M.zero).exists
  have hneg_l : ∀ x : R, M.plus (neg x) x = M.zero :=
    fun x => Classical.choose_spec (M.operations_properties.1.2.1 x M.zero).exists
  have hneg_r : ∀ x : R, M.plus x (neg x) = M.zero :=
    fun x => (hComm x (neg x)).trans (hneg_l x)
  have hneg_mul : ∀ x a : R, M.dot (neg x) a = neg (M.dot x a) := fun x a => by
    have h1 : M.plus (M.dot (neg x) a) (M.dot x a) = M.zero := by
      calc M.plus (M.dot (neg x) a) (M.dot x a) = M.dot (M.plus (neg x) x) a :=
        (hRD (neg x) x a).symm
        _ = M.zero := by rw [hneg_l x, Ternar.dot, M.t1_zero_left]
    exact (M.operations_properties.1.2.1 (M.dot x a) M.zero).unique h1 (hneg_l (M.dot x a))
  have hrDiv_ne : M.rDiv M.one hc ≠ M.zero := fun h => by
    have h1 := M.rDiv_mul M.one hc
    rw [h, Ternar.dot, M.t1_zero_left] at h1
    exact M.zero_ne_one h1
  tfae_have 1 → 2 := by
    rintro ⟨A, hfix, hA01⟩
    refine ⟨A, ?_⟩
    have hHyp : IsHyperfixed A :=
      ⟨TernarPlane.nonVertLine M M.zero M.zero,
        isHyperplane_of_isLine_of_isAffinePlane hAP
        (TernarPlane.isLine_nonVertLine M M.zero M.zero),
        hfix⟩
    have hAne : A ≠ 1 := fun h => hrDiv_ne (congrArg Prod.fst (h ▸ hA01)).symm
    have hPara := hHyp.isParacentral_of_isAffine hAP.isAffine hAP.isRegular hAP.isPlaneLiner.ge
    have hFixEq : fixSet A = TernarPlane.nonVertLine M M.zero M.zero := by
      have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hAne
      have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP
        (TernarPlane.isLine_nonVertLine M M.zero M.zero)
      exact (hHL.2.2.2 (fixSet A) hH.1 hfix (Set.subset_univ _)).resolve_right
        (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) :=
      hfix (M.t1_zero_right M.zero M.zero).symm
    have hL0 : A '' TernarPlane.vertLine M M.zero = TernarPlane.nonVertLine M c M.zero := by
      have hline1 : TernarPlane.vertLine M M.zero =
          line (X := TernarPlane M) (M.zero, M.zero) (M.zero, M.one) :=
        (TernarPlane.line_eq_vertLine M M.zero_ne_one).symm
      have h1 : (M.zero, M.zero) = (M.zero, M.T M.zero c M.zero) :=
        Prod.ext rfl (M.t1_zero_left c M.zero).symm
      have h2 : (M.rDiv M.one hc, M.one) = (M.rDiv M.one hc, M.T (M.rDiv M.one hc) c M.zero) :=
        Prod.ext rfl (M.rDiv_mul M.one hc).symm
      have hline2 : TernarPlane.nonVertLine M c M.zero =
          line (X := TernarPlane M) (M.zero, M.zero) (M.rDiv M.one hc, M.one) := by
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hrDiv_ne.symm).symm
      rw [hline1, hline2]
      exact (A.image_line ((M.zero, M.zero) :
        TernarPlane M) ((M.zero, M.one) : TernarPlane M)).trans
        (by rw [hA00, hA01])
    have hL01_moved : TernarPlane.nonVertLine M M.zero M.one ∈ movedLines A := by
      refine ⟨(M.zero, M.one), fun h => hrDiv_ne (congrArg Prod.fst (hA01.symm.trans h)), ?_⟩
      rw [hA01]
      have h1 : (M.zero, M.one) = (M.zero, M.T M.zero M.zero M.one) :=
        Prod.ext rfl (M.t1_zero_right M.zero M.one).symm
      have h2 : (M.rDiv M.one hc, M.one) = (M.rDiv M.one hc, M.T (M.rDiv M.one hc) M.zero M.one) :=
        Prod.ext rfl (M.t1_zero_right _ M.one).symm
      rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hrDiv_ne.symm).symm
    intro ⟨x, y⟩
    by_cases hy0 : y = M.zero
    · subst hy0
      rw [M.rDiv_zero hc, Ternar.plus, M.t1_one_right]
      exact hfix (M.t1_zero_right x M.zero).symm
    have hxy_ne : A (x, y) ≠ (x, y) := fun h => by
      have hmem : (x, y) ∈ TernarPlane.nonVertLine M M.zero M.zero := hFixEq ▸ h
      exact hy0 (hmem.trans (M.t1_zero_right x M.zero))
    have hpar_y : IsParallel (line (X := TernarPlane M) (x, y) (A (x, y)))
        (TernarPlane.nonVertLine M M.zero y) :=
      hAP.isParallel_trans ⟨(x, y), A (x, y), hxy_ne.symm, rfl⟩
        (TernarPlane.isLine_nonVertLine M M.zero M.one)
        (TernarPlane.isLine_nonVertLine M M.zero y)
        (hPara _ ⟨(x, y), hxy_ne, rfl⟩ _ hL01_moved)
        (TernarPlane.isParallel_nonVertLine' M h3 M.zero M.one y)
    have hAy_snd : (A (x, y)).2 = y := by
      let p : TernarPlane M := (x, y)
      have heq := ((hAP.isParallel_iff ⟨p, A p, hxy_ne.symm, rfl⟩
        (TernarPlane.isLine_nonVertLine M M.zero y)).mp hpar_y).resolve_right
        (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left p (A p))
          (show p ∈ TernarPlane.nonVertLine M M.zero y from (M.t1_zero_right x y).symm))
      have hmem : A p ∈ TernarPlane.nonVertLine M M.zero y := heq ▸ refl_right p (A p)
      exact hmem.trans (M.t1_zero_right _ y)
    have hpar_x : IsParallel (A '' TernarPlane.vertLine M x)
        (TernarPlane.nonVertLine M c M.zero) := by
      rw [← hL0]
      exact A.isParallel_image (TernarPlane.isParallel_vertLine' M h3 x M.zero)
    obtain ⟨b, hb⟩ := TernarPlane.eq_nonVertLine_of_isParallel' M h3
      ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)) c M.zero hpar_x
    have hAx0 : A (x, M.zero) = (x, M.zero) := hfix (M.t1_zero_right x M.zero).symm
    have hx0_mem : (x, M.zero) ∈ TernarPlane.nonVertLine M c b := by
      rw [← hb, ← hAx0]; exact ⟨(x, M.zero), rfl, rfl⟩
    have hb_eq : b = neg (M.dot x c) := by
      have h1 : M.plus (M.dot x c) b = M.zero := (hL x c b).symm.trans hx0_mem.symm
      exact (M.operations_properties.1.2.2 (M.dot x c) M.zero).unique h1 (hneg_r (M.dot x c))
    have hAxy_mem : A (x, y) ∈ TernarPlane.nonVertLine M c (neg (M.dot x c)) := by
      rw [← hb_eq, ← hb]; exact ⟨(x, y), rfl, rfl⟩
    have hAxy_eq : M.dot (M.plus (A (x, y)).1 (neg x)) c = y := by
      have h1 : y = M.plus (M.dot (A (x, y)).1 c) (neg (M.dot x c)) :=
        hAy_snd.symm.trans (hAxy_mem.trans (hL _ c _))
      calc M.dot (M.plus (A (x, y)).1 (neg x)) c
          = M.plus (M.dot (A (x, y)).1 c) (M.dot (neg x) c) := hRD _ _ _
        _ = M.plus (M.dot (A (x, y)).1 c) (neg (M.dot x c)) := by rw [hneg_mul]
        _ = y := h1.symm
    have hAxy_fst : (A (x, y)).1 = M.plus x (M.rDiv y hc) := by
      have h1 : M.plus (A (x, y)).1 (neg x) = M.rDiv y hc := M.rDiv_unique hc hAxy_eq
      calc (A (x, y)).1 = M.plus (A (x, y)).1 M.zero := (M.t1_one_right _).symm
        _ = M.plus (A (x, y)).1 (M.plus (neg x) x) := by rw [hneg_l x]
        _ = M.plus (M.plus (A (x, y)).1 (neg x)) x := (hAssoc _ _ _).symm
        _ = M.plus (M.rDiv y hc) x := by rw [h1]
        _ = M.plus x (M.rDiv y hc) := hComm _ _
    exact Prod.ext hAxy_fst hAy_snd
  tfae_have 2 → 3 := by
    rintro ⟨A, hAfun⟩ a ha
    have hLa0_line : IsLine (A '' TernarPlane.nonVertLine M a M.zero) :=
      (A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a M.zero)
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) :=
      (hAfun (M.zero, M.zero)).trans
        (Prod.ext (by rw [M.rDiv_zero hc, Ternar.plus, M.t1_one_right]) rfl)
    have h00_mem : (M.zero, M.zero) ∈ A '' TernarPlane.nonVertLine M a M.zero :=
      ⟨(M.zero, M.zero), (M.t1_zero_left a M.zero).symm, hA00⟩
    rcases (TernarPlane.isLine_iff M _).mp hLa0_line with ⟨d, hd⟩ | ⟨b, d, hbd⟩
    · left
      have hd0 : d = M.zero := by
        have : (M.zero, M.zero) ∈ TernarPlane.vertLine M d := hd ▸ h00_mem
        exact this.symm
      intro y
      have hmem : (M.plus (M.rDiv y ha) (M.rDiv y hc), y) ∈ TernarPlane.vertLine M M.zero := by
        rw [← hd0, ← hd]
        exact ⟨(M.rDiv y ha, y), (M.rDiv_mul y ha).symm, hAfun (M.rDiv y ha, y)⟩
      exact hmem
    · right
      have hd0 : d = M.zero := by
        have hmem : (M.zero, M.zero) ∈ TernarPlane.nonVertLine M b d := hbd ▸ h00_mem
        exact (hmem.trans (M.t1_zero_left b d)).symm
      have hb0 : b ≠ M.zero := by
        intro hb0; subst hb0
        have hmem : ((M.plus (M.rDiv M.one ha) (M.rDiv M.one hc), M.one) : TernarPlane M) ∈
            TernarPlane.nonVertLine M M.zero M.zero := by
          rw [hd0] at hbd
          rw [← hbd]
          exact ⟨(M.rDiv M.one ha, M.one), (M.rDiv_mul M.one ha).symm,
            hAfun (M.rDiv M.one ha, M.one)⟩
        exact M.zero_ne_one (hmem.trans (M.t1_zero_right _ M.zero)).symm
      refine ⟨b, hb0, fun y => ?_⟩
      have hmem : (M.plus (M.rDiv y ha) (M.rDiv y hc), y) ∈ TernarPlane.nonVertLine M b M.zero := by
        rw [← hd0, ← hbd]
        exact ⟨(M.rDiv y ha, y), (M.rDiv_mul y ha).symm, hAfun (M.rDiv y ha, y)⟩
      exact M.rDiv_unique hb0 hmem.symm
  tfae_have 3 → 1 := by
    intro h3'
    have hbij : Function.Bijective (fun p :
      TernarPlane M => (M.plus p.1 (M.rDiv p.2 hc), p.2)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hy : y₁ = y₂ := congrArg Prod.snd heq
        subst hy
        have hx : M.plus x₁ (M.rDiv y₁ hc) = M.plus x₂ (M.rDiv y₁ hc) := congrArg Prod.fst heq
        exact Prod.ext ((M.operations_properties.1.2.1 (M.rDiv y₁ hc) _).unique hx rfl) rfl
      · intro ⟨x, y⟩
        obtain ⟨x₀, hx₀, _⟩ := M.operations_properties.1.2.1 (M.rDiv y hc) x
        exact ⟨(x₀, y), Prod.ext hx₀ rfl⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_line : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv '' L) := by
      intro L hL1
      rcases (TernarPlane.isLine_iff M L).mp hL1 with ⟨x₀, rfl⟩ | ⟨a, b, rfl⟩
      · have heq : eqv '' TernarPlane.vertLine M x₀ =
            TernarPlane.nonVertLine M c (neg (M.dot x₀ c)) := by
          ext p
          simp only [Set.mem_image]
          rcases p with ⟨x, y⟩
          constructor
          · rintro ⟨⟨x', y'⟩, hx', hxy⟩
            have hx'0 : x' = x₀ := hx'
            have hx : M.plus x₀ (M.rDiv y' hc) = x := hx'0 ▸ congrArg Prod.fst hxy
            have hy : y' = y := congrArg Prod.snd hxy
            change y = M.T x c (neg (M.dot x₀ c))
            rw [hL, ← hx, hRD', M.rDiv_mul y' hc, hy, hComm' (M.dot x₀ c) y, hAssoc', hneg_r,
              Ternar.plus, M.t1_one_right]
          · intro hp
            refine ⟨(x₀, y), rfl, Prod.ext ?_ rfl⟩
            change M.plus x₀ (M.rDiv y hc) = x
            have h1 : y = M.plus (M.dot x c) (neg (M.dot x₀ c)) := hp.trans (hL x c _)
            have h2 : M.dot (M.plus x (neg x₀)) c = y := by
              rw [hRD', hneg_mul, ← h1]
            have h3'' : M.plus x (neg x₀) = M.rDiv y hc := M.rDiv_unique hc h2
            calc M.plus x₀ (M.rDiv y hc) = M.plus x₀ (M.plus x (neg x₀)) := by rw [h3'']
              _ = M.plus x₀ (M.plus (neg x₀) x) := by rw [hComm' x (neg x₀)]
              _ = M.plus (M.plus x₀ (neg x₀)) x := (hAssoc _ _ _).symm
              _ = x := by rw [hneg_r x₀, Ternar.plus, M.t1_zero_left]
        rw [heq]; exact TernarPlane.isLine_nonVertLine M c (neg (M.dot x₀ c))
      · by_cases ha0 : a = M.zero
        · subst ha0
          have heq : eqv '' TernarPlane.nonVertLine M M.zero b =
              TernarPlane.nonVertLine M M.zero b := by
            ext p
            simp only [Set.mem_image]
            rcases p with ⟨x, y⟩
            constructor
            · rintro ⟨⟨x', y'⟩, hy', hxy⟩
              have hy'b : y' = b := hy'.trans (M.t1_zero_right x' b)
              have hy : y' = y := congrArg Prod.snd hxy
              change y = M.T x M.zero b
              rw [M.t1_zero_right, ← hy, hy'b]
            · intro hp
              have hyb : y = b := hp.trans (M.t1_zero_right x b)
              obtain ⟨x₀, hx₀, _⟩ := M.operations_properties.1.2.1 (M.rDiv y hc) x
              exact ⟨(x₀, y), hyb.trans (M.t1_zero_right x₀ b).symm, Prod.ext hx₀ rfl⟩
          rw [heq]; exact TernarPlane.isLine_nonVertLine M M.zero b
        · have hx_eq : ∀ x y : R, y = M.T x a b ↔ x =
          M.plus (M.rDiv y ha0) (neg (M.rDiv b ha0)) := by
            intro x y
            rw [hL]
            constructor
            · intro hy
              have h1 : M.dot (M.plus x (M.rDiv b ha0)) a = y := by
                rw [hRD', M.rDiv_mul b ha0, ← hy]
              have h2 : M.plus x (M.rDiv b ha0) = M.rDiv y ha0 := M.rDiv_unique ha0 h1
              calc x = M.plus x M.zero := (M.t1_one_right x).symm
                _ = M.plus x (M.plus (M.rDiv b ha0) (neg (M.rDiv b ha0))) := by rw [hneg_r]
                _ = M.plus (M.plus x (M.rDiv b ha0)) (neg (M.rDiv b ha0)) := (hAssoc _ _ _).symm
                _ = M.plus (M.rDiv y ha0) (neg (M.rDiv b ha0)) := by rw [h2]
            · intro hx
              rw [hx, hRD', M.rDiv_mul y ha0, hneg_mul, M.rDiv_mul b ha0, hAssoc', hneg_l b,
                Ternar.plus, M.t1_one_right]
          rcases h3' a ha0 with hzero | ⟨d, hd0, hsum⟩
          · have heq : eqv '' TernarPlane.nonVertLine M a b =
                TernarPlane.vertLine M (neg (M.rDiv b ha0)) := by
              ext p
              simp only [Set.mem_image]
              rcases p with ⟨x, y⟩
              constructor
              · rintro ⟨⟨x', y'⟩, hy', hxy⟩
                have hx' : x' = M.plus (M.rDiv y' ha0) (neg (M.rDiv b ha0)) := (hx_eq x' y').mp hy'
                have hx : M.plus x' (M.rDiv y' hc) = x := congrArg Prod.fst hxy
                change x = neg (M.rDiv b ha0)
                rw [← hx, hx', hComm' (M.rDiv y' ha0) _, hAssoc', hzero y', Ternar.plus,
                  M.t1_one_right]
              · intro hx
                refine ⟨(M.plus (M.rDiv y ha0) (neg (M.rDiv b ha0)), y), (hx_eq _ y).mpr rfl,
                  Prod.ext ?_ rfl⟩
                change M.plus (M.plus (M.rDiv y ha0) (neg (M.rDiv b ha0))) (M.rDiv y hc) = x
                rw [hComm' (M.rDiv y ha0) _, hAssoc', hzero y, Ternar.plus, M.t1_one_right]
                exact hx.symm
            rw [heq]; exact TernarPlane.isLine_vertLine M (neg (M.rDiv b ha0))
          · have heq : eqv '' TernarPlane.nonVertLine M a b =
                TernarPlane.nonVertLine M d (M.dot (M.rDiv b ha0) d) := by
              ext p
              simp only [Set.mem_image]
              rcases p with ⟨x, y⟩
              constructor
              · rintro ⟨⟨x', y'⟩, hy', hxy⟩
                have hx' : x' = M.plus (M.rDiv y' ha0) (neg (M.rDiv b ha0)) := (hx_eq x' y').mp hy'
                have hx : M.plus x' (M.rDiv y' hc) = x := congrArg Prod.fst hxy
                have hy : y' = y := congrArg Prod.snd hxy
                change y = M.T x d (M.dot (M.rDiv b ha0) d)
                rw [hL, ← hx, hx', hComm' (M.rDiv y' ha0) _, hAssoc', hsum y', hy, hRD', hneg_mul,
                  M.rDiv_mul y hd0, hComm' (neg _) y, hAssoc', hneg_l, Ternar.plus, M.t1_one_right]
              · intro hp
                refine ⟨(M.plus (M.rDiv y ha0) (neg (M.rDiv b ha0)), y), (hx_eq _ y).mpr rfl,
                  Prod.ext ?_ rfl⟩
                change M.plus (M.plus (M.rDiv y ha0) (neg (M.rDiv b ha0))) (M.rDiv y hc) = x
                rw [hComm' (M.rDiv y ha0) _, hAssoc', hsum y]
                have h1 : y = M.plus (M.dot x d) (M.dot (M.rDiv b ha0) d) := hp.trans (hL x d _)
                have h2 : M.dot (M.plus x (M.rDiv b ha0)) d = y := by rw [hRD', ← h1]
                have h3'' : M.plus x (M.rDiv b ha0) = M.rDiv y hd0 := M.rDiv_unique hd0 h2
                rw [← h3'', hComm' x _, ← hAssoc', hneg_l, Ternar.plus, M.t1_zero_left]
            rw [heq]; exact TernarPlane.isLine_nonVertLine M d (M.dot (M.rDiv b ha0) d)
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 3 2).mp himg_line
    let A : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    refine ⟨A, ?_, Prod.ext (M.t1_zero_left M.one _) rfl⟩
    intro ⟨x, y⟩ hy
    have hy0 : y = M.zero := hy.trans (M.t1_zero_right x M.zero)
    change (M.plus x (M.rDiv y hc), y) = (x, y)
    rw [hy0, M.rDiv_zero hc, Ternar.plus, M.t1_one_right]
  tfae_finish

end HorizShears

/-! ### Lemma 32.4.11 and Theorem 32.4.10 -/

section ShearPlanes

variable {X : Type u} [Liner X]

/-- Helper: in a horizontal-shear based affine plane, for any two points `x, y` on the same
horizontal line outside `line B.o B.u`, there is a horizontal shear mapping `x` to `y`. -/
private lemma AffineBase.exists_horizShear_map (B : AffineBase X) (hAP : IsAffinePlane X)
    (hHS : B.IsHorizShear hAP) {x y : X} (hx : x ∉ line B.o B.u)
    (hpar : IsParallel (line x y) (line B.o B.u)) :
    ∃ S : LinerEquiv X X, IsHypershear S ∧ S x = y ∧ line B.o B.u ⊆ fixSet S := by
  have htri' : IsTriangle B.w B.o B.u := by
    have h := B.isTriangle
    unfold IsTriangle at h ⊢
    have hset : ({B.w, B.o, B.u} : Set X) = {B.u, B.o, B.w} :=
      by ext p; simp [or_comm, or_left_comm]
    rwa [hset]
  let B' : AffineBase X := ⟨B.w, B.o, B.u, htri'⟩
  have hdi : B'.diunit hAP = B.diunit hAP :=
    (B'.existsUnique_diunit hAP).unique (B'.isParallelogram_diunit hAP)
      (B.isParallelogram_diunit hAP).cbad
  have hVS' : B'.IsVertShear hAP := by
    intro z hz
    obtain ⟨A, ⟨hfix, hAw⟩, hAz⟩ := hHS z (hdi ▸ hz)
    exact ⟨A, ⟨hfix, hdi.symm ▸ hAw⟩, hAz⟩
  exact B'.exists_vertShear_map hAP hVS' hx hpar

/-- Lemma 32.4.11: If a based affine plane `(X, B)` is vertical-shear and horizontal-shear, then
for every line `L` through `B.o` and `x, y` with `line x y ∩ L = ∅`, there exists a hypershear `S`
such that `S x = y` and `L ⊆ fixSet S`. -/
lemma AffineBase.exists_hypershear_through_o (B : AffineBase X) (hAP : IsAffinePlane X)
    (hVS : B.IsVertShear hAP) (hHS : B.IsHorizShear hAP) {L : Set X} (hL : IsLine L)
    (hoL : B.o ∈ L) {x y : X} (hdisj : line x y ∩ L = ∅) :
    ∃ S : LinerEquiv X X, IsHypershear S ∧ S x = y ∧ L ⊆ fixSet S := by
  have hxL : x ∉ L := fun h => not_mem_of_inter_eq_empty hdisj (refl_left x y) h
  by_cases hxy : x = y
  · subst hxy
    refine ⟨1, ?_, rfl, fun _ _ => rfl⟩
    exact ⟨⟨L, isHyperplane_of_isLine_of_isAffinePlane hAP hL, fun _ _ => rfl⟩,
      fun z hz => absurd rfl hz⟩
  have hpar_xy_L : IsParallel (line x y) L :=
    (hAP.isParallel_iff ⟨x, y, hxy, rfl⟩ hL).mpr (Or.inr hdisj)
  by_cases hLow : L = line B.o B.w
  · subst hLow
    exact B.exists_vertShear_map hAP hVS hxL hpar_xy_L
  have hnp_L_ue : ¬ IsParallel L (line B.u (B.diunit hAP)) := by
    intro hp
    have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hpar_L_ow := hAP.isParallel_trans hL
      ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
      B.isLine_vertAxis hp hpar_ue_ow
    exact hLow (((hAP.isParallel_iff hL B.isLine_vertAxis).mp hpar_L_ow).resolve_right
      (fun hemp => not_mem_of_inter_eq_empty hemp hoL (refl_left B.o B.w)))
  have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
    ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
  obtain ⟨u', hu'_L, hu'_ue⟩ :=
    (hAP.existsUnique_inter_of_not_isParallel hL hLine_ue hnp_L_ue).exists
  obtain ⟨A, ⟨hAfix, _⟩, hAu⟩ := hVS u' hu'_ue
  have hou' : B.o ≠ u' := by
    intro h; subst h
    have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
      isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
    have hdisj' := ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
      (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
    exact not_mem_of_inter_eq_empty hdisj' hu'_ue (refl_left B.o B.w)
  have hA_ou : A '' line B.o B.u = L := by
    rw [A.image_line, hAfix (refl_left B.o B.w), hAu, hL.line_eq hoL hu'_L hou']
  set x' := A.symm x
  set y' := A.symm y
  have hdisj' : line x' y' ∩ line B.o B.u = ∅ := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hp1 hp2
    have hAp1 : A p ∈ line x y := by
      have : A '' line x' y' = line x y := by
        rw [A.image_line, A.apply_symm_apply, A.apply_symm_apply]
      exact this ▸ ⟨p, hp1, rfl⟩
    have hAp2 : A p ∈ L := hA_ou ▸ ⟨p, hp2, rfl⟩
    exact not_mem_of_inter_eq_empty hdisj hAp1 hAp2
  have hx'ne : x' ≠ y' := fun h => hxy (A.symm.injective h)
  have hpar' : IsParallel (line x' y') (line B.o B.u) :=
    (hAP.isParallel_iff ⟨x', y', hx'ne, rfl⟩ B.isLine_horizAxis).mpr (Or.inr hdisj')
  have hx'_not_ou : x' ∉ line B.o B.u := fun h =>
    not_mem_of_inter_eq_empty hdisj' (refl_left x' y') h
  obtain ⟨H, _, hHx', hHfix⟩ := B.exists_horizShear_map hAP hHS hx'_not_ou hpar'
  let S : LinerEquiv X X := A * H * A⁻¹
  have hSx : S x = y := by
    change A (H (A.symm x)) = y
    rw [hHx', A.apply_symm_apply]
  have hSfix : L ⊆ fixSet S := by
    intro p hp
    have hp' : p ∈ A '' line B.o B.u := hA_ou.symm ▸ hp
    rcases hp' with ⟨q, hq, rfl⟩
    change A (H (A.symm (A q))) = A q
    rw [A.symm_apply_apply, hHfix hq]
  exact ⟨S, isHypershear_of_fixLine_of_disjoint hAP hL hSfix hxL (hSx ▸ hdisj), hSx, hSfix⟩

private lemma AffineBase.isHorizShear_iff_ternarPlane (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsHorizShear hAP ↔
      ∀ c : B.diag hAP, ∃ A : LinerEquiv (TernarPlane (B.toTernar hAP))
        (TernarPlane (B.toTernar hAP)),
        TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero (B.toTernar hAP).zero ⊆
          fixSet A ∧
        A ((B.toTernar hAP).zero, (B.toTernar hAP).one) = (c, (B.toTernar hAP).one) := by
  let C := B.coordChartEquiv hAP
  have hCw : C B.w = ((B.toTernar hAP).zero, (B.toTernar hAP).one) := B.coordChart_w hAP
  have hCe : C (B.diunit hAP) = ((B.toTernar hAP).one, (B.toTernar hAP).one) :=
    B.coordChart_diag hAP (B.eDiag hAP)
  have hline_we : C '' line B.w (B.diunit hAP) =
      TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero (B.toTernar hAP).one := by
    rw [C.image_line, hCw, hCe]
    have h1 : ((B.toTernar hAP).zero, (B.toTernar hAP).one) =
        ((B.toTernar hAP).zero, (B.toTernar hAP).T (B.toTernar hAP).zero
          (B.toTernar hAP).zero (B.toTernar hAP).one) :=
      Prod.ext rfl ((B.toTernar hAP).t1_zero_right _ _).symm
    have h2 : ((B.toTernar hAP).one, (B.toTernar hAP).one) =
        ((B.toTernar hAP).one, (B.toTernar hAP).T (B.toTernar hAP).one
          (B.toTernar hAP).zero (B.toTernar hAP).one) :=
      Prod.ext rfl ((B.toTernar hAP).t1_zero_right _ _).symm
    rw [h1, h2]
    exact TernarPlane.line_eq_nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero_ne_one
  have hline_ou : C '' line B.o B.u =
      TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero (B.toTernar hAP).zero := by
    have h := B.coordChart_image_horizAxis hAP
    change B.coordChart hAP '' line B.o B.u = _
    rw [h]
    ext ⟨x, y⟩
    change y = (B.toTernar hAP).zero ↔ y = (B.toTernar hAP).T x (B.toTernar hAP).zero
      (B.toTernar hAP).zero
    rw [(B.toTernar hAP).t1_zero_right]
  constructor
  · intro hHS c
    set x := C.symm (c, (B.toTernar hAP).one)
    have hx : x ∈ line B.w (B.diunit hAP) := by
      have hmem : C x ∈ C '' line B.w (B.diunit hAP) := by
        rw [hline_we]
        have : C x = (c, (B.toTernar hAP).one) := C.apply_symm_apply _
        change (C x).2 = (B.toTernar hAP).T (C x).1 (B.toTernar hAP).zero (B.toTernar hAP).one
        rw [this, (B.toTernar hAP).t1_zero_right]
      rcases hmem with ⟨q, hq, hqx⟩
      exact C.injective hqx ▸ hq
    obtain ⟨A, ⟨hfix, _⟩, hAw⟩ := hHS x hx
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans A.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans A.map_L_iff).trans C.symm.map_L_iff }
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ C '' line B.o B.u := hline_ou.symm ▸ hp
      rcases hp' with ⟨q, hq, rfl⟩
      change C (A (C.symm (C q))) = C q
      rw [C.symm_apply_apply, hfix hq]
    · change C (A (C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).one))) =
        (c, (B.toTernar hAP).one)
      have hCw' : C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).one) = B.w :=
        C.injective ((C.apply_symm_apply _).trans hCw.symm)
      rw [hCw', hAw]
      exact C.apply_symm_apply _
  · intro hHS x hx
    have hx2 : (C x).2 = (B.toTernar hAP).one := by
      have hmem : C x ∈ C '' line B.w (B.diunit hAP) := ⟨x, hx, rfl⟩
      rw [hline_we] at hmem
      exact hmem.trans ((B.toTernar hAP).t1_zero_right _ _)
    obtain ⟨S, hSfix, hS01⟩ := hHS (C x).1
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hAw : A B.w = x := by
      change C.symm (S (C B.w)) = x
      apply C.injective
      rw [C.apply_symm_apply, hCw, hS01]
      exact Prod.ext rfl hx2.symm
    refine ⟨A, ⟨?_, hAw.symm ▸ hx⟩, hAw⟩
    intro q hq
    change C.symm (S (C q)) = q
    have hCq : C q ∈ TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero
        (B.toTernar hAP).zero := hline_ou ▸ ⟨q, hq, rfl⟩
    rw [hSfix hCq, C.symm_apply_apply]

/-- Theorem 32.4.10: Characterization of shear affine planes. -/
theorem AffineBase.isShearLiner_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧
        (B.toTernar hAP).IsAssocPlus ∧ (B.toTernar hAP).IsAltDot,
      B.IsVertShear hAP ∧ B.IsHorizShear hAP ∧ IsTranslationLiner X,
      B.IsVertShear hAP ∧ B.IsHorizShear hAP ∧ ∃ A : LinerEquiv X X, A B.o ≠ B.o,
      IsShearLiner X
    ] := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag' hAP
  tfae_have 1 → 2 := by
    rintro ⟨hLin, hDist, hAssoc, hAlt⟩
    have h4 := ((B.isTranslation_and_isVertShear_tfae hAP).out 3 4).mp
      (And.intro hLin (And.intro hDist hAssoc))
    rcases h4 with ⟨hTrL, hVS⟩
    have hMTr : M.IsTranslation := ((B.isTranslationLiner_ternar_tfae hAP).out 1 3).mp hTrL
    refine ⟨hVS, ?_, hTrL⟩
    rw [B.isHorizShear_iff_ternarPlane hAP]
    intro x
    by_cases hx0 : x = M.zero
    · subst hx0
      exact ⟨1, fun _ _ => rfl, rfl⟩
    obtain ⟨c, hc_mul, _⟩ := (M.operations_properties.2.2.1.2.2 x hx0 M.one).2
    have hc0 : c ≠ M.zero := fun h => by
      rw [h, Ternar.dot, M.t1_zero_right] at hc_mul
      exact M.zero_ne_one hc_mul
    have hx_eq : x = M.rDiv M.one hc0 := M.rDiv_unique hc0 hc_mul
    rw [hx_eq]
    refine ((M.horizShear_tfae h3 hMTr hc0).out 3 1).mp ?_
    let N : NARing (B.diag hAP) := M.toBiloop.toNARing hDist hAssoc
    have hNDiv : N.IsDivision := M.toBiloop.toNARing_isDivision hDist hAssoc
    have hN4 := ((hNDiv.alt_right_tfae).out 1 4).mp hAlt
    have hrDiv_eq : ∀ (y a : B.diag hAP) (ha : a ≠ M.zero),
        M.rDiv y ha = N.rRightDiv hNDiv y ha := fun y a ha =>
      (N.rRightDiv_unique hNDiv ha (M.rDiv_mul y ha))
    intro a ha
    have hnc0 : N.neg c ≠ M.zero := fun h => hc0 (by
      have h1 := N.add_neg_cancel c
      change N.neg c = N.zero at h
      rw [h, N.add_zero] at h1
      exact h1)
    by_cases hac : a = N.neg c
    · left
      intro y
      rw [hrDiv_eq y a ha, hrDiv_eq y c hc0]
      have h1 : N.rRightDiv hNDiv y ha = N.neg (N.rRightDiv hNDiv y hc0) := by
        symm
        apply N.rRightDiv_unique hNDiv ha
        rw [hac, N.neg_mul, N.mul_neg]
        have : N.neg (N.neg (N.mul (N.rRightDiv hNDiv y hc0) c)) =
            N.mul (N.rRightDiv hNDiv y hc0) c :=
          (N.neg_unique (N.neg_add_cancel _)).symm
        rw [this, N.rRightDiv_mul hNDiv y hc0]
      rw [h1]
      exact N.neg_add_cancel _
    · right
      obtain ⟨d, hd0, hd⟩ := hN4 a (N.neg c) ha hnc0 hac
      refine ⟨d, hd0, fun y => ?_⟩
      rw [hrDiv_eq y a ha, hrDiv_eq y c hc0, hrDiv_eq y d hd0]
      have h1 : N.neg (N.rRightDiv hNDiv y hnc0) = N.rRightDiv hNDiv y hc0 := by
        apply N.rRightDiv_unique hNDiv hc0
        have h2 : N.mul (N.rRightDiv hNDiv y hnc0) (N.neg c) = y :=
          N.rRightDiv_mul hNDiv y hnc0
        rw [N.mul_neg] at h2
        rw [N.neg_mul]
        rw [h2]
      have h3'' := hd y
      dsimp only [NARing.sub] at h3''
      rwa [h1] at h3''
  tfae_have 2 → 1 := by
    rintro ⟨hVS, hHS, hTrL⟩
    have h3' := ((B.isTranslation_and_isVertShear_tfae hAP).out 4 3).mp (And.intro hTrL hVS)
    rcases h3' with ⟨hLin, hDist, hAssoc⟩
    have hMTr : M.IsTranslation := ((B.isTranslationLiner_ternar_tfae hAP).out 1 3).mp hTrL
    refine ⟨hLin, hDist, hAssoc, ?_⟩
    let N : NARing (B.diag hAP) := M.toBiloop.toNARing hDist hAssoc
    have hNDiv : N.IsDivision := M.toBiloop.toNARing_isDivision hDist hAssoc
    have hrDiv_eq : ∀ (y a : B.diag hAP) (ha : a ≠ M.zero),
        M.rDiv y ha = N.rRightDiv hNDiv y ha := fun y a ha =>
      N.rRightDiv_unique hNDiv ha (M.rDiv_mul y ha)
    refine ((hNDiv.alt_right_tfae).out 4 1).mp ?_
    intro a b ha hb hab
    have hnb0 : N.neg b ≠ M.zero := fun h => hb (by
      have h1 := N.add_neg_cancel b
      change N.neg b = N.zero at h
      rw [h, N.add_zero] at h1
      exact h1)
    have hHS' := (B.isHorizShear_iff_ternarPlane hAP).mp hHS (M.rDiv M.one hnb0)
    have h3_all := ((M.horizShear_tfae h3 hMTr hnb0).out 1 3).mp hHS'
    have h3' := h3_all a ha
    have hneg_rDiv : ∀ y : B.diag hAP, N.rRightDiv hNDiv y hnb0 =
      N.neg (N.rRightDiv hNDiv y hb) := by
      intro y
      symm
      apply N.rRightDiv_unique hNDiv hnb0
      rw [N.neg_mul, N.mul_neg]
      have : N.neg (N.neg (N.mul (N.rRightDiv hNDiv y hb) b)) =
          N.mul (N.rRightDiv hNDiv y hb) b :=
        (N.neg_unique (N.neg_add_cancel _)).symm
      rw [this, N.rRightDiv_mul hNDiv y hb]
    rcases h3' with hzero | ⟨d, hd0, hsum⟩
    · exfalso
      have h1 := hzero M.one
      rw [hrDiv_eq M.one a ha, hrDiv_eq M.one (N.neg b) hnb0, hneg_rDiv M.one] at h1
      have h2 : N.rRightDiv hNDiv M.one ha = N.rRightDiv hNDiv M.one hb :=
        N.sub_eq_zero.mp h1
      have h3'' : N.mul (N.rRightDiv hNDiv M.one ha) a = N.mul (N.rRightDiv hNDiv M.one ha) b := by
        rw [N.rRightDiv_mul hNDiv M.one ha, h2, N.rRightDiv_mul hNDiv M.one hb]
      have hne0 : N.rRightDiv hNDiv M.one ha ≠ N.zero := fun h => by
        have := N.rRightDiv_mul hNDiv M.one ha
        rw [h, N.zero_mul] at this
        exact M.zero_ne_one this
      exact hab ((hNDiv _ hne0 _).1.unique h3'' rfl)
    · refine ⟨d, hd0, fun y => ?_⟩
      have h1 := hsum y
      rw [hrDiv_eq y a ha, hrDiv_eq y (N.neg b) hnb0, hrDiv_eq y d hd0, hneg_rDiv y] at h1
      exact h1
  tfae_have 2 → 3 := by
    rintro ⟨hVS, hHS, hTrL⟩
    obtain ⟨T, _, hTo⟩ := hTrL B.o B.u
    exact ⟨hVS, hHS, T, hTo.symm ▸ B.isTriangle.ne_ab⟩
  tfae_have 3 → 4 := by
    rintro ⟨hVS, hHS, A, hAo⟩
    have hTrL : IsTranslationLiner X := by
      have hVT_of_not_mem : ∀ (B₀ : AffineBase X), B₀.IsVertShear hAP → B₀.IsHorizShear hAP →
          A B₀.o ∉ line B₀.o B₀.w → B₀.IsVertTranslation := by
        intro B₀ hVS₀ hHS₀ hAo_not_ow y hy
        by_cases hyo : y = B₀.o
        · subst hyo; exact ⟨1, isTranslation_one, rfl⟩
        let L := parallelThrough hAP B₀.isLine_vertAxis (A B₀.o)
        have hL_spec := parallelThrough_spec hAP B₀.isLine_vertAxis (A B₀.o)
        have hL_ne_ow : L ≠ line B₀.o B₀.w := fun h => hAo_not_ow (h ▸ hL_spec.2.1)
        have hdisj_L_ow : L ∩ line B₀.o B₀.w = ∅ :=
          ((hAP.isParallel_iff hL_spec.1 B₀.isLine_vertAxis).mp hL_spec.2.2).resolve_left hL_ne_ow
        have hnp_ou_L : ¬ IsParallel (line B₀.o B₀.u) L := fun hp =>
          B₀.not_isParallel_horizAxis_vertAxis (hAP.isParallel_trans B₀.isLine_horizAxis
            hL_spec.1 B₀.isLine_vertAxis hp hL_spec.2.2)
        obtain ⟨x, hx_ou, hx_L⟩ :=
          (hAP.existsUnique_inter_of_not_isParallel B₀.isLine_horizAxis hL_spec.1 hnp_ou_L).exists
        have hnp_L_hor : ¬ IsParallel L (B₀.horizLine hAP y) := fun hp =>
          B₀.not_isParallel_horizAxis_vertAxis (hAP.isParallel_trans B₀.isLine_horizAxis
            (B₀.horizLine_spec hAP y).1 B₀.isLine_vertAxis
            (isParallel_symm (B₀.horizLine_spec hAP y).2.2)
            (hAP.isParallel_trans (B₀.horizLine_spec hAP y).1 hL_spec.1 B₀.isLine_vertAxis
              (isParallel_symm hp) hL_spec.2.2))
        obtain ⟨z, hz_L, hz_hor⟩ :=
          (hAP.existsUnique_inter_of_not_isParallel hL_spec.1 (B₀.horizLine_spec hAP y).1
            hnp_L_hor).exists
        have hx_not_ow : x ∉ line B₀.o B₀.w := fun h =>
          not_mem_of_inter_eq_empty hdisj_L_ow hx_L h
        have hxz : x ≠ z := by
          intro h; subst h
          have heq := parallelThrough_unique hAP B₀.isLine_horizAxis (B₀.horizLine_spec hAP y).1
            hz_hor (B₀.horizLine_spec hAP y).2.2
          have h2 := parallelThrough_eq_self hAP B₀.isLine_horizAxis hx_ou
          have hy_ou : y ∈ line B₀.o B₀.u := h2 ▸ heq ▸ (B₀.horizLine_spec hAP y).2.1
          exact B₀.horizAxis_ne_vertAxis
            ((B₀.isLine_horizAxis.line_eq (refl_left B₀.o B₀.u) hy_ou (Ne.symm hyo)).symm.trans
              (B₀.isLine_vertAxis.line_eq (refl_left B₀.o B₀.w) hy (Ne.symm hyo)))
        have hpar_xz : IsParallel (line x z) (line B₀.o B₀.w) := by
          rw [hL_spec.1.line_eq hx_L hz_L hxz]; exact hL_spec.2.2
        obtain ⟨S, hS_hs, hSx, hSfix⟩ := B₀.exists_vertShear_map hAP hVS₀ hx_not_ow hpar_xz
        have hL'_line : IsLine (A.symm '' L) := (A.symm.isLine_image_iff L).mpr hL_spec.1
        have ho_L' : B₀.o ∈ A.symm '' L := ⟨A B₀.o, hL_spec.2.1, A.symm_apply_apply B₀.o⟩
        have hdisj' : line (A.symm B₀.o) (A.symm y) ∩ (A.symm '' L) = ∅ := by
          ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hp1 hp2
          have hAp1 : A p ∈ line B₀.o y := by
            have : A '' line (A.symm B₀.o) (A.symm y) = line B₀.o y := by
              rw [A.image_line, A.apply_symm_apply, A.apply_symm_apply]
            exact this ▸ ⟨p, hp1, rfl⟩
          have hAp2 : A p ∈ L := by
            rcases hp2 with ⟨q, hq, rfl⟩; rwa [A.apply_symm_apply]
          rw [B₀.isLine_vertAxis.line_eq (refl_left B₀.o B₀.w) hy (Ne.symm hyo)] at hAp1
          exact not_mem_of_inter_eq_empty hdisj_L_ow hAp2 hAp1
        obtain ⟨H, _, hHo', hHfix⟩ := B₀.exists_hypershear_through_o hAP hVS₀ hHS₀ hL'_line ho_L'
          hdisj'
        let S' : LinerEquiv X X := A * H * A⁻¹
        have hS'o : S' B₀.o = y := by
          change A (H (A.symm B₀.o)) = y
          rw [hHo', A.apply_symm_apply]
        have hS'fix : L ⊆ fixSet S' := by
          intro p hp
          change A (H (A.symm p)) = p
          rw [hHfix ⟨p, hp, rfl⟩, A.apply_symm_apply]
        have ho_not_L : B₀.o ∉ L := fun h =>
          not_mem_of_inter_eq_empty hdisj_L_ow h (refl_left B₀.o B₀.w)
        have hS'_hs : IsHypershear S' := isHypershear_of_fixLine_of_disjoint hAP hL_spec.1 hS'fix
          ho_not_L (by rw [hS'o, B₀.isLine_vertAxis.line_eq (refl_left B₀.o B₀.w) hy (Ne.symm hyo),
            Set.inter_comm]; exact hdisj_L_ow)
        have hSne : S ≠ 1 := fun h => hxz (by rw [← hSx, h, LinerEquiv.one_apply])
        have hS'ne : S' ≠ 1 := fun h => hyo (by symm; rw [← hS'o, h, LinerEquiv.one_apply])
        have hFixS : fixSet S = line B₀.o B₀.w := by
          have hH' := hS_hs.1.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
            hAP.isPlaneLiner.ge hSne
          have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP B₀.isLine_vertAxis
          exact (hHL.2.2.2 (fixSet S) hH'.1 hSfix (Set.subset_univ _)).resolve_right
            (fun huniv => hH'.2.2.1.2 (huniv ▸ Set.Subset.refl _))
        have hFixS' : fixSet S' = L := by
          have hH' := hS'_hs.1.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
            hAP.isPlaneLiner.ge hS'ne
          have hHL := isHyperplane_of_isLine_of_isAffinePlane hAP hL_spec.1
          exact (hHL.2.2.2 (fixSet S') hH'.1 hS'fix (Set.subset_univ _)).resolve_right
            (fun huniv => hH'.2.2.1.2 (huniv ▸ Set.Subset.refl _))
        have hox : B₀.o ≠ x := fun h => hx_not_ow (h ▸ refl_left B₀.o B₀.w)
        have hyz : y ≠ z := fun h => not_mem_of_inter_eq_empty hdisj_L_ow (h ▸ hz_L) hy
        have hpar_ox_yz : IsParallel (line B₀.o x) (line (S' B₀.o) (S x)) := by
          rw [hS'o, hSx, B₀.isLine_horizAxis.line_eq (refl_left B₀.o B₀.u) hx_ou hox,
            (B₀.horizLine_spec hAP y).1.line_eq (B₀.horizLine_spec hAP y).2.1 hz_hor hyz]
          exact isParallel_symm (B₀.horizLine_spec hAP y).2.2
        have hSS' := hS'_hs.mul_isTranslation_and_comm hAP.isPlayfair hAP.isPlaneLiner hS_hs
          (by rw [hFixS', hFixS]; exact hdisj_L_ow)
          (by rw [hFixS]; exact refl_left B₀.o B₀.w)
          (by rw [hFixS']; exact hx_L)
          hpar_ox_yz
        refine ⟨S * S', hSS'.1 ▸ hSS'.2, ?_⟩
        rw [LinerEquiv.mul_apply, hS'o, hSfix hy]
      have htri' : IsTriangle B.w B.o B.u := by
        have h := B.isTriangle
        unfold IsTriangle at h ⊢
        have hset : ({B.w, B.o, B.u} : Set X) = {B.u, B.o, B.w} := by
          ext p; simp [or_comm, or_left_comm]
        rwa [hset]
      let B' : AffineBase X := ⟨B.w, B.o, B.u, htri'⟩
      have hdi : B'.diunit hAP = B.diunit hAP :=
        (B'.existsUnique_diunit hAP).unique (B'.isParallelogram_diunit hAP)
          (B.isParallelogram_diunit hAP).cbad
      have hVS' : B'.IsVertShear hAP := fun z hz => by
        obtain ⟨F, ⟨hfix, hFw⟩, hFz⟩ := hHS z (hdi ▸ hz)
        exact ⟨F, ⟨hfix, hdi.symm ▸ hFw⟩, hFz⟩
      have hHS' : B'.IsHorizShear hAP := fun z hz => by
        obtain ⟨F, ⟨hfix, hFu⟩, hFz⟩ := hVS z (hdi ▸ hz)
        exact ⟨F, ⟨hfix, hdi.symm ▸ hFu⟩, hFz⟩
      by_cases hnot_ow : A B.o ∉ line B.o B.w
      · have hVT := hVT_of_not_mem B hVS hHS hnot_ow
        have hHT' : B'.IsHorizTranslation := hVT
        have h4 := ((B'.isTranslation_and_isVertShear_tfae hAP).out 5 4).mp (And.intro hHT' hVS')
        exact h4.1
      · push Not at hnot_ow
        have hnot_ou : A B.o ∉ line B.o B.u := fun h => by
          have : line B.o (A B.o) = line B.o B.u :=
            B.isLine_horizAxis.line_eq (refl_left B.o B.u) h hAo.symm
          exact B.horizAxis_ne_vertAxis (this.symm.trans
            (B.isLine_vertAxis.line_eq (refl_left B.o B.w) hnot_ow hAo.symm))
        have hVT' := hVT_of_not_mem B' hVS' hHS' hnot_ou
        have hHT : B.IsHorizTranslation := hVT'
        have h4 := ((B.isTranslation_and_isVertShear_tfae hAP).out 5 4).mp (And.intro hHT hVS)
        exact h4.1
    intro L hL x y hxL hyL hxy hdisj
    have hLineL : IsLine L := by
      rw [isLine_iff_isFlat_and_rank_eq_two]
      refine ⟨hL.1, ?_⟩
      have h1 : relRank L Set.univ = 1 := relRank_eq_one_of_isHyperplane hL
      have h2 := rank_eq_add_relRank (A := L) (B := Set.univ) (flatHull_mono (Set.subset_univ L))
        (hasKExchange_of_hasExchange (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hAP.isRegular).1).2 _)
      rw [hAP.isPlaneLiner, h1] at h2
      exact cardinal_add_right_cancel (h2.symm.trans (by norm_num)) (Or.inl (by norm_num))
    obtain ⟨z, hzL, _⟩ := hLineL.exists_two_ne
    obtain ⟨T, _, hTo⟩ := hTrL B.o z
    have hL'_line : IsLine (T.symm '' L) := (T.symm.isLine_image_iff L).mpr hLineL
    have ho_L' : B.o ∈ T.symm '' L := ⟨z, hzL, T.injective ((T.apply_symm_apply z).trans hTo.symm)⟩
    have hdisj' : line (T.symm x) (T.symm y) ∩ (T.symm '' L) = ∅ := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hp1 hp2
      have hTp1 : T p ∈ line x y := by
        have : T '' line (T.symm x) (T.symm y) = line x y := by
          rw [T.image_line, T.apply_symm_apply, T.apply_symm_apply]
        exact this ▸ ⟨p, hp1, rfl⟩
      have hTp2 : T p ∈ L := by rcases hp2 with ⟨q, hq, rfl⟩; rwa [T.apply_symm_apply]
      exact not_mem_of_inter_eq_empty hdisj hTp1 hTp2
    obtain ⟨H, _, hHx', hHfix⟩ := B.exists_hypershear_through_o hAP hVS hHS hL'_line ho_L' hdisj'
    let S : LinerEquiv X X := T * H * T⁻¹
    have hSx : S x = y := by
      change T (H (T.symm x)) = y
      rw [hHx', T.apply_symm_apply]
    have hSfix : L ⊆ fixSet S := by
      intro p hp
      change T (H (T.symm p)) = p
      rw [hHfix ⟨p, hp, rfl⟩, T.apply_symm_apply]
    have hSne : S ≠ 1 := fun h => hxy (by rw [← hSx, h, LinerEquiv.one_apply])
    have hHypS : IsHyperfixed S := ⟨L, hL, hSfix⟩
    have hFixS : fixSet S = L := by
      have hH' := hHypS.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
        hAP.isPlaneLiner.ge hSne
      exact (hL.2.2.2 (fixSet S) hH'.1 hSfix (Set.subset_univ _)).resolve_right
        (fun huniv => hH'.2.2.1.2 (huniv ▸ Set.Subset.refl _))
    exact ⟨S, hSx, hFixS⟩
  tfae_have 4 → 2 := by
    intro hSh
    have hTrL : IsTranslationLiner X :=
      isTranslationLiner_of_isShearLiner_of_isPlayfair_plane hSh hAP.isPlayfair hAP.isPlaneLiner
    refine ⟨?_, ?_, hTrL⟩
    · intro y hy
      by_cases huy : B.u = y
      · subst huy; exact ⟨1, ⟨fun _ _ => rfl, hy⟩, rfl⟩
      have hLine_ue : IsLine (line B.u (B.diunit hAP)) :=
        ⟨B.u, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_abd.ne_ac, rfl⟩
      have hpar_ue_ow : IsParallel (line B.u (B.diunit hAP)) (line B.o B.w) :=
        isParallel_symm (B.isParallelogram_diunit hAP).2.2.1
      have hdisj_ue_ow : line B.u (B.diunit hAP) ∩ line B.o B.w = ∅ :=
        ((hAP.isParallel_iff hLine_ue B.isLine_vertAxis).mp hpar_ue_ow).resolve_left
          (fun heq => B.isTriangle.not_mem_line_bc (heq ▸ refl_left B.u (B.diunit hAP)))
      have hy_not_ow : y ∉ line B.o B.w := fun h => not_mem_of_inter_eq_empty hdisj_ue_ow hy h
      have hdisj : line B.u y ∩ line B.o B.w = ∅ := by
        rw [hLine_ue.line_eq (refl_left B.u (B.diunit hAP)) hy huy]; exact hdisj_ue_ow
      obtain ⟨A, hAu, hfix⟩ := hSh (line B.o B.w)
        (isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_vertAxis)
        B.u y B.isTriangle.not_mem_line_bc hy_not_ow huy hdisj
      exact ⟨A, ⟨hfix ▸ Set.Subset.refl _, hAu.symm ▸ hy⟩, hAu⟩
    · intro x hx
      by_cases hwx : B.w = x
      · subst hwx; exact ⟨1, ⟨fun _ _ => rfl, hx⟩, rfl⟩
      have hLine_we : IsLine (line B.w (B.diunit hAP)) :=
        ⟨B.w, B.diunit hAP, (B.isParallelogram_diunit hAP).isTriangle_bcd.ne_bc, rfl⟩
      have hpar_we_ou : IsParallel (line B.w (B.diunit hAP)) (line B.o B.u) := by
        rw [line_comm B.o B.u]
        exact isParallel_symm (B.isParallelogram_diunit hAP).1
      have hdisj_we_ou : line B.w (B.diunit hAP) ∩ line B.o B.u = ∅ :=
        ((hAP.isParallel_iff hLine_we B.isLine_horizAxis).mp hpar_we_ou).resolve_left
          (fun heq => B.isTriangle.not_mem_line_ab (by
            rw [line_comm, ← heq]
            exact refl_left B.w (B.diunit hAP)))
      have hx_not_ou : x ∉ line B.o B.u := fun h => not_mem_of_inter_eq_empty hdisj_we_ou hx h
      have hdisj : line B.w x ∩ line B.o B.u = ∅ := by
        rw [hLine_we.line_eq (refl_left B.w (B.diunit hAP)) hx hwx]; exact hdisj_we_ou
      obtain ⟨A, hAw, hfix⟩ := hSh (line B.o B.u)
        (isHyperplane_of_isLine_of_isAffinePlane hAP B.isLine_horizAxis)
        B.w x (by rw [line_comm]; exact B.isTriangle.not_mem_line_ab) hx_not_ou hwx hdisj
      exact ⟨A, ⟨hfix ▸ Set.Subset.refl _, hAw.symm ▸ hx⟩, hAw⟩
  tfae_finish

end ShearPlanes

end Liner
