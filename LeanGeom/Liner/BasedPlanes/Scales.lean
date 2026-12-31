import LeanGeom.Liner.BasedPlanes.Biloops
import LeanGeom.Liner.BasedPlanes.Translations
import LeanGeom.Liner.BasedPlanes.Shears
import LeanGeom.Liner.Automorphisms.Affine
import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Operations

/-!
# Hyperscales of Based Affine Planes (Section 32.5)

Formalizes Definitions 32.5.1–32.5.2, 32.5.5, 32.5.15, 32.5.17,
Propositions 32.5.3–32.5.4, 32.5.7–32.5.8, 32.5.14,
Theorems 32.5.6, 32.5.9, 32.5.16, 32.5.18, and Corollaries 32.5.10–32.5.13.
-/

namespace Liner

universe u

/-! ### Definitions 32.5.1–32.5.2 -/

section ScaleDefs

variable {X : Type u} [Liner X]

/-- Definition 32.5.1: Horizontal, vertical, and diagonal scales of a based affine plane. -/
def AffineBase.IsHorizScaleMap (B : AffineBase X) (A : LinerEquiv X X) : Prop :=
  A B.u ∈ line B.o B.u ∧ line B.o B.w ⊆ fixSet A

def AffineBase.IsVertScaleMap (B : AffineBase X) (A : LinerEquiv X X) : Prop :=
  A B.w ∈ line B.o B.w ∧ line B.o B.u ⊆ fixSet A

def AffineBase.IsDiagScaleMap (B : AffineBase X) (hAP : IsAffinePlane X)
    (A : LinerEquiv X X) : Prop :=
  A B.o ∈ B.diag hAP ∧ line B.u (B.diunit hAP) ⊆ fixSet A

/-- Definition 32.5.2: Horizontal-scale, vertical-scale, and diagonal-scale based affine
planes. -/
def AffineBase.IsHorizScale (B : AffineBase X) : Prop :=
  ∀ x ∈ line B.o B.u, x ≠ B.o → ∃ A : LinerEquiv X X, B.IsHorizScaleMap A ∧ A B.u = x

def AffineBase.IsVertScale (B : AffineBase X) : Prop :=
  ∀ y ∈ line B.o B.w, y ≠ B.o → ∃ A : LinerEquiv X X, B.IsVertScaleMap A ∧ A B.w = y

def AffineBase.IsDiagScale (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=
  ∀ z ∈ B.diag hAP, z ≠ B.diunit hAP →
    ∃ A : LinerEquiv X X, B.IsDiagScaleMap hAP A ∧ A B.o = z

end ScaleDefs

/-! ### Coordinate plane helpers -/

section TernarPlaneHelpers

variable {R : Type u} (M : Ternar R)

private lemma TernarPlane.isParallel_nonVertLine_s (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

private lemma TernarPlane.isParallel_vertLine_s (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

private lemma TernarPlane.eq_nonVertLine_of_isParallel_s (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

private lemma TernarPlane.eq_vertLine_of_isParallel_s (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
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

end TernarPlaneHelpers

/-! ### Vertical and horizontal scales on `TernarPlane M` (32.5.3–32.5.8) -/

section VertHorizScales

variable {R : Type u} (M : Ternar R)

/-- Proposition 32.5.3: Algebraic characterization of vertical scales of `TernarPlane M`. -/
theorem Ternar.vertScale_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) {c : R}
    (hc : c ≠ M.zero) :
    List.TFAE [
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        TernarPlane.nonVertLine M M.zero M.zero ⊆ fixSet A ∧ A (M.zero, M.one) = (M.zero, c),
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M, A p = (p.1, M.dot p.2 c),
      ∀ x a b : R, M.dot (M.T x a b) c = M.T x (M.dot a c) (M.dot b c)
    ] := by
  have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
  tfae_have 1 → 2 := by
    rintro ⟨A, hfix, hA01⟩
    refine ⟨A, ?_⟩
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) :=
      hfix (M.t1_zero_right M.zero M.zero).symm
    have hV0 : A '' TernarPlane.vertLine M M.zero = TernarPlane.vertLine M M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p01 : TernarPlane M := (M.zero, M.one)
      let p0c : TernarPlane M := (M.zero, c)
      have h1 : TernarPlane.vertLine M M.zero = line p00 p01 :=
        (TernarPlane.line_eq_vertLine M M.zero_ne_one).symm
      have h2 : TernarPlane.vertLine M M.zero = line p00 p0c :=
        (TernarPlane.line_eq_vertLine M hc.symm).symm
      calc A '' TernarPlane.vertLine M M.zero
          = A '' line p00 p01 := congrArg (A '' ·) h1
        _ = line (A p00) (A p01) := A.image_line p00 p01
        _ = line p00 p0c := congrArg₂ line hA00 hA01
        _ = TernarPlane.vertLine M M.zero := h2.symm
    have hVx : ∀ x : R, A '' TernarPlane.vertLine M x = TernarPlane.vertLine M x := by
      intro x
      have hpar : IsParallel (A '' TernarPlane.vertLine M x) (TernarPlane.vertLine M M.zero) := by
        rw [← hV0]
        exact A.isParallel_image (TernarPlane.isParallel_vertLine_s M h3 x M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)) M.zero hpar
      have hAx0 : A (x, M.zero) = (x, M.zero) := hfix (M.t1_zero_right x M.zero).symm
      have hmem : (x, M.zero) ∈ TernarPlane.vertLine M d := by
        rw [← hd, ← hAx0]; exact ⟨(x, M.zero), rfl, rfl⟩
      have hxd : x = d := hmem
      rw [hd, ← hxd]
    have hH0 : A '' TernarPlane.nonVertLine M M.zero M.zero =
        TernarPlane.nonVertLine M M.zero M.zero := by
      ext p; simp only [Set.mem_image]; constructor
      · rintro ⟨q, hq, rfl⟩; rwa [hfix hq]
      · intro hp; exact ⟨p, hp, hfix hp⟩
    have hH01 : A '' TernarPlane.nonVertLine M M.zero M.one =
        TernarPlane.nonVertLine M M.zero c := by
      have hpar : IsParallel (A '' TernarPlane.nonVertLine M M.zero M.one)
          (TernarPlane.nonVertLine M M.zero M.zero) := by
        rw [← hH0]
        exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 M.zero M.one M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero M.one))
        M.zero M.zero hpar
      have hmem : (M.zero, c) ∈ TernarPlane.nonVertLine M M.zero d := by
        rw [← hd, ← hA01]; exact ⟨(M.zero, M.one), (M.t1_zero_right M.zero M.one).symm, rfl⟩
      have hcd : c = d := hmem.trans (M.t1_zero_right M.zero d)
      rw [hd, ← hcd]
    have hA11 : A (M.one, M.one) = (M.one, c) := by
      have h1 : A (M.one, M.one) ∈ TernarPlane.vertLine M M.one := by
        rw [← hVx M.one]; exact ⟨(M.one, M.one), rfl, rfl⟩
      have h2 : A (M.one, M.one) ∈ TernarPlane.nonVertLine M M.zero c := by
        rw [← hH01]; exact ⟨(M.one, M.one), (M.t1_zero_right M.one M.one).symm, rfl⟩
      exact Prod.ext h1 (h2.trans (M.t1_zero_right _ c))
    have hDiag : A '' TernarPlane.nonVertLine M M.one M.zero =
        TernarPlane.nonVertLine M c M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p11 : TernarPlane M := (M.one, M.one)
      let p1c : TernarPlane M := (M.one, c)
      have hline1 : TernarPlane.nonVertLine M M.one M.zero = line p00 p11 := by
        have h1 : p00 = (M.zero, M.T M.zero M.one M.zero) :=
          Prod.ext rfl (M.t1_zero_left M.one M.zero).symm
        have h2 : p11 = (M.one, M.T M.one M.one M.zero) :=
          Prod.ext rfl (M.t1_one_left M.one).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M c M.zero = line p00 p1c := by
        have h1 : p00 = (M.zero, M.T M.zero c M.zero) :=
          Prod.ext rfl (M.t1_zero_left c M.zero).symm
        have h2 : p1c = (M.one, M.T M.one c M.zero) :=
          Prod.ext rfl (M.t1_one_left c).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      rw [hline1, A.image_line, hA00, hA11, ← hline2]
    intro ⟨x, y⟩
    have hAyy : A (y, y) = (y, M.dot y c) := by
      have h1 : A (y, y) ∈ TernarPlane.vertLine M y := by
        rw [← hVx y]; exact ⟨(y, y), rfl, rfl⟩
      have h2 : A (y, y) ∈ TernarPlane.nonVertLine M c M.zero := by
        rw [← hDiag]; exact ⟨(y, y), (M.t1_one_right y).symm, rfl⟩
      have h1' : (A (y, y)).1 = y := h1
      have h2' : (A (y, y)).2 = M.T (A (y, y)).1 c M.zero := h2
      exact Prod.ext h1' (h2'.trans (congrArg (fun t => M.T t c M.zero) h1'))
    have hHy : A '' TernarPlane.nonVertLine M M.zero y =
        TernarPlane.nonVertLine M M.zero (M.dot y c) := by
      have hpar : IsParallel (A '' TernarPlane.nonVertLine M M.zero y)
          (TernarPlane.nonVertLine M M.zero M.zero) := by
        rw [← hH0]
        exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 M.zero y M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero y))
        M.zero M.zero hpar
      have hmem : (y, M.dot y c) ∈ TernarPlane.nonVertLine M M.zero d := by
        rw [← hd, ← hAyy]; exact ⟨(y, y), (M.t1_zero_right y y).symm, rfl⟩
      have hcd : M.dot y c = d := hmem.trans (M.t1_zero_right y d)
      rw [hd, ← hcd]
    have h1 : A (x, y) ∈ TernarPlane.vertLine M x := by
      rw [← hVx x]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : A (x, y) ∈ TernarPlane.nonVertLine M M.zero (M.dot y c) := by
      rw [← hHy]; exact ⟨(x, y), (M.t1_zero_right x y).symm, rfl⟩
    exact Prod.ext h1 (h2.trans (M.t1_zero_right _ (M.dot y c)))
  tfae_have 2 → 3 := by
    rintro ⟨A, hAfun⟩ x a b
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) :=
      (hAfun (M.zero, M.zero)).trans (Prod.ext rfl (M.t1_zero_left c M.zero))
    have hA1a : A (M.one, a) = (M.one, M.dot a c) := hAfun (M.one, a)
    have hLa0 : A '' TernarPlane.nonVertLine M a M.zero =
        TernarPlane.nonVertLine M (M.dot a c) M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1a : TernarPlane M := (M.one, a)
      let p1ac : TernarPlane M := (M.one, M.dot a c)
      have hline1 : TernarPlane.nonVertLine M a M.zero = line p00 p1a := by
        have h1 : p00 = (M.zero, M.T M.zero a M.zero) :=
          Prod.ext rfl (M.t1_zero_left a M.zero).symm
        have h2 : p1a = (M.one, M.T M.one a M.zero) :=
          Prod.ext rfl (M.t1_one_left a).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M (M.dot a c) M.zero = line p00 p1ac := by
        have h1 : p00 = (M.zero, M.T M.zero (M.dot a c) M.zero) :=
          Prod.ext rfl (M.t1_zero_left _ M.zero).symm
        have h2 : p1ac = (M.one, M.T M.one (M.dot a c) M.zero) :=
          Prod.ext rfl (M.t1_one_left _).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      rw [hline1, A.image_line, hA00, hA1a, ← hline2]
    have hpar : IsParallel (A '' TernarPlane.nonVertLine M a b)
        (TernarPlane.nonVertLine M (M.dot a c) M.zero) := by
      rw [← hLa0]
      exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 a b M.zero)
    obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
      ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M a b))
      (M.dot a c) M.zero hpar
    have hmem0 : (M.zero, M.dot b c) ∈ TernarPlane.nonVertLine M (M.dot a c) d := by
      rw [← hd]
      exact ⟨(M.zero, b), (M.t1_zero_left a b).symm, hAfun (M.zero, b)⟩
    have hbd : M.dot b c = d := hmem0.trans (M.t1_zero_left _ d)
    have hmemx : (x, M.dot (M.T x a b) c) ∈
        TernarPlane.nonVertLine M (M.dot a c) (M.dot b c) := by
      rw [hbd, ← hd]
      exact ⟨(x, M.T x a b), rfl, hAfun (x, M.T x a b)⟩
    exact hmemx
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M => (p.1, M.dot p.2 c)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx : x₁ = x₂ := congrArg Prod.fst heq
        have hy : M.dot y₁ c = M.dot y₂ c := congrArg Prod.snd heq
        exact Prod.ext hx ((M.operations_properties.2.2.1.2.2 c hc (M.dot y₂ c)).1.unique hy rfl)
      · intro ⟨x, y⟩
        obtain ⟨y₀, hy₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc y).1
        exact ⟨(x, y₀), Prod.ext rfl hy₀⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_line : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv '' L) := by
      intro L hL
      rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a, b, rfl⟩
      · have heq : eqv '' TernarPlane.vertLine M d = TernarPlane.vertLine M d := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : q.1 = p.1 := by rw [← hqp]; rfl
            exact hx.symm.trans hq
          · intro hp
            obtain ⟨y₀, hy₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc p.2).1
            exact ⟨(p.1, y₀), hp, Prod.ext rfl hy₀⟩
        rw [heq]; exact TernarPlane.isLine_vertLine M d
      · have heq : eqv '' TernarPlane.nonVertLine M a b =
            TernarPlane.nonVertLine M (M.dot a c) (M.dot b c) := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : q.1 = p.1 := by rw [← hqp]; rfl
            have hy : M.dot q.2 c = p.2 := by rw [← hqp]; rfl
            change p.2 = M.T p.1 (M.dot a c) (M.dot b c)
            rw [← hy, hq, ← hx, hT q.1 a b]
          · intro hp
            refine ⟨(p.1, M.T p.1 a b), rfl, Prod.ext rfl ?_⟩
            change M.dot (M.T p.1 a b) c = p.2
            rw [hT p.1 a b, ← hp]
        rw [heq]; exact TernarPlane.isLine_nonVertLine M (M.dot a c) (M.dot b c)
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 3 2).mp himg_line
    let A : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    refine ⟨A, ?_, Prod.ext rfl (M.t1_one_left c)⟩
    intro ⟨x, y⟩ hy
    have hy0 : y = M.zero := hy.trans (M.t1_zero_right x M.zero)
    change (x, M.dot y c) = (x, y)
    rw [hy0, Ternar.dot, M.t1_zero_left]
  tfae_finish

/-- Proposition 32.5.4: Algebraic characterization of horizontal scales of `TernarPlane M`. -/
theorem Ternar.horizScale_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one) {c : R}
    (hc : c ≠ M.zero) :
    List.TFAE [
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        TernarPlane.vertLine M M.zero ⊆ fixSet A ∧ A (M.rDiv M.one hc, M.zero) = (M.one, M.zero),
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M, A p = (M.dot p.1 c, p.2),
      ∀ x a b : R, M.T x (M.dot c a) b = M.T (M.dot x c) a b
    ] := by
  have hrDiv_ne : M.rDiv M.one hc ≠ M.zero := fun h => by
    have h1 := M.rDiv_mul M.one hc
    rw [h, Ternar.dot, M.t1_zero_left] at h1
    exact M.zero_ne_one h1
  tfae_have 1 → 2 := by
    rintro ⟨A, hfix, hA1c⟩
    refine ⟨A, ?_⟩
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) := hfix (rfl : M.zero = M.zero)
    have hH0 : A '' TernarPlane.nonVertLine M M.zero M.zero =
        TernarPlane.nonVertLine M M.zero M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1c0 : TernarPlane M := (M.rDiv M.one hc, M.zero)
      let p10 : TernarPlane M := (M.one, M.zero)
      have hline1 : TernarPlane.nonVertLine M M.zero M.zero = line p00 p1c0 := by
        have h1 : p00 = (M.zero, M.T M.zero M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
        have h2 : p1c0 = (M.rDiv M.one hc, M.T (M.rDiv M.one hc) M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right _ M.zero).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hrDiv_ne.symm).symm
      have hline2 : TernarPlane.nonVertLine M M.zero M.zero = line p00 p10 := by
        have h1 : p00 = (M.zero, M.T M.zero M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right M.zero M.zero).symm
        have h2 : p10 = (M.one, M.T M.one M.zero M.zero) :=
          Prod.ext rfl (M.t1_zero_right M.one M.zero).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      calc A '' TernarPlane.nonVertLine M M.zero M.zero
          = A '' line p00 p1c0 := congrArg (A '' ·) hline1
        _ = line (A p00) (A p1c0) := A.image_line p00 p1c0
        _ = line p00 p10 := congrArg₂ line hA00 hA1c
        _ = TernarPlane.nonVertLine M M.zero M.zero := hline2.symm
    have hHy : ∀ y : R, A '' TernarPlane.nonVertLine M M.zero y =
        TernarPlane.nonVertLine M M.zero y := by
      intro y
      have hpar : IsParallel (A '' TernarPlane.nonVertLine M M.zero y)
          (TernarPlane.nonVertLine M M.zero M.zero) := by
        rw [← hH0]
        exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 M.zero y M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M M.zero y))
        M.zero M.zero hpar
      have hA0y : A (M.zero, y) = (M.zero, y) := hfix (rfl : M.zero = M.zero)
      have hmem : (M.zero, y) ∈ TernarPlane.nonVertLine M M.zero d := by
        rw [← hd, ← hA0y]; exact ⟨(M.zero, y), (M.t1_zero_right M.zero y).symm, rfl⟩
      have hyd : y = d := hmem.trans (M.t1_zero_right M.zero d)
      rw [hd, ← hyd]
    have hV0 : A '' TernarPlane.vertLine M M.zero = TernarPlane.vertLine M M.zero := by
      ext p; simp only [Set.mem_image]; constructor
      · rintro ⟨q, hq, rfl⟩; rwa [hfix hq]
      · intro hp; exact ⟨p, hp, hfix hp⟩
    have hV1c : A '' TernarPlane.vertLine M (M.rDiv M.one hc) = TernarPlane.vertLine M M.one := by
      have hpar : IsParallel (A '' TernarPlane.vertLine M (M.rDiv M.one hc))
          (TernarPlane.vertLine M M.zero) := by
        rw [← hV0]
        exact A.isParallel_image (TernarPlane.isParallel_vertLine_s M h3 (M.rDiv M.one hc) M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M (M.rDiv M.one hc))) M.zero hpar
      have hmem : (M.one, M.zero) ∈ TernarPlane.vertLine M d := by
        rw [← hd, ← hA1c]; exact ⟨(M.rDiv M.one hc, M.zero), rfl, rfl⟩
      have h1d : M.one = d := hmem
      rw [hd, ← h1d]
    have hA1c1 : A (M.rDiv M.one hc, M.one) = (M.one, M.one) := by
      have h1 : A (M.rDiv M.one hc, M.one) ∈ TernarPlane.vertLine M M.one := by
        rw [← hV1c]; exact ⟨(M.rDiv M.one hc, M.one), rfl, rfl⟩
      have h2 : A (M.rDiv M.one hc, M.one) ∈ TernarPlane.nonVertLine M M.zero M.one := by
        rw [← hHy M.one]; exact ⟨(M.rDiv M.one hc, M.one), (M.t1_zero_right _ M.one).symm, rfl⟩
      exact Prod.ext h1 (h2.trans (M.t1_zero_right _ M.one))
    have hLc0 : A '' TernarPlane.nonVertLine M c M.zero =
        TernarPlane.nonVertLine M M.one M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1c1 : TernarPlane M := (M.rDiv M.one hc, M.one)
      let p11 : TernarPlane M := (M.one, M.one)
      have hline1 : TernarPlane.nonVertLine M c M.zero = line p00 p1c1 := by
        have h1 : p00 = (M.zero, M.T M.zero c M.zero) :=
          Prod.ext rfl (M.t1_zero_left c M.zero).symm
        have h2 : p1c1 = (M.rDiv M.one hc, M.T (M.rDiv M.one hc) c M.zero) :=
          Prod.ext rfl (M.rDiv_mul M.one hc).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hrDiv_ne.symm).symm
      have hline2 : TernarPlane.nonVertLine M M.one M.zero = line p00 p11 := by
        have h1 : p00 = (M.zero, M.T M.zero M.one M.zero) :=
          Prod.ext rfl (M.t1_zero_left M.one M.zero).symm
        have h2 : p11 = (M.one, M.T M.one M.one M.zero) :=
          Prod.ext rfl (M.t1_one_left M.one).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      rw [hline1, A.image_line, hA00, hA1c1, ← hline2]
    intro ⟨x, y⟩
    have hAxxc : A (x, M.dot x c) = (M.dot x c, M.dot x c) := by
      have h1 : A (x, M.dot x c) ∈ TernarPlane.nonVertLine M M.one M.zero := by
        rw [← hLc0]; exact ⟨(x, M.dot x c), rfl, rfl⟩
      have h2 : A (x, M.dot x c) ∈ TernarPlane.nonVertLine M M.zero (M.dot x c) := by
        rw [← hHy (M.dot x c)]; exact ⟨(x, M.dot x c), (M.t1_zero_right x _).symm, rfl⟩
      have hy_eq : (A (x, M.dot x c)).2 = M.dot x c := h2.trans (M.t1_zero_right _ _)
      have hx_eq : (A (x, M.dot x c)).1 = M.dot x c :=
        (M.t1_one_right _).symm.trans (h1.symm.trans hy_eq)
      exact Prod.ext hx_eq hy_eq
    have hVx : A '' TernarPlane.vertLine M x = TernarPlane.vertLine M (M.dot x c) := by
      have hpar : IsParallel (A '' TernarPlane.vertLine M x) (TernarPlane.vertLine M M.zero) := by
        rw [← hV0]
        exact A.isParallel_image (TernarPlane.isParallel_vertLine_s M h3 x M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)) M.zero hpar
      have hmem : (M.dot x c, M.dot x c) ∈ TernarPlane.vertLine M d := by
        rw [← hd, ← hAxxc]; exact ⟨(x, M.dot x c), rfl, rfl⟩
      have hxd : M.dot x c = d := hmem
      rw [hd, ← hxd]
    have h1 : A (x, y) ∈ TernarPlane.vertLine M (M.dot x c) := by
      rw [← hVx]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : A (x, y) ∈ TernarPlane.nonVertLine M M.zero y := by
      rw [← hHy y]; exact ⟨(x, y), (M.t1_zero_right x y).symm, rfl⟩
    exact Prod.ext h1 (h2.trans (M.t1_zero_right _ y))
  tfae_have 2 → 3 := by
    rintro ⟨A, hAfun⟩ x a b
    have hA00 : A (M.zero, M.zero) = (M.zero, M.zero) :=
      (hAfun (M.zero, M.zero)).trans (Prod.ext (M.t1_zero_left c M.zero) rfl)
    have hA1ca : A (M.one, M.dot c a) = (c, M.dot c a) :=
      (hAfun (M.one, M.dot c a)).trans (Prod.ext (M.t1_one_left c) rfl)
    have hLca0 : A '' TernarPlane.nonVertLine M (M.dot c a) M.zero =
        TernarPlane.nonVertLine M a M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1ca : TernarPlane M := (M.one, M.dot c a)
      let pcca : TernarPlane M := (c, M.dot c a)
      have hline1 : TernarPlane.nonVertLine M (M.dot c a) M.zero = line p00 p1ca := by
        have h1 : p00 = (M.zero, M.T M.zero (M.dot c a) M.zero) :=
          Prod.ext rfl (M.t1_zero_left _ M.zero).symm
        have h2 : p1ca = (M.one, M.T M.one (M.dot c a) M.zero) :=
          Prod.ext rfl (M.t1_one_left _).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M a M.zero = line p00 pcca := by
        have h1 : p00 = (M.zero, M.T M.zero a M.zero) :=
          Prod.ext rfl (M.t1_zero_left a M.zero).symm
        have h2 : pcca = (c, M.T c a M.zero) := rfl
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hc.symm).symm
      rw [hline1, A.image_line, hA00, hA1ca, ← hline2]
    have hpar : IsParallel (A '' TernarPlane.nonVertLine M (M.dot c a) b)
        (TernarPlane.nonVertLine M a M.zero) := by
      rw [← hLca0]
      exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 (M.dot c a) b M.zero)
    obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
      ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M (M.dot c a) b)) a M.zero hpar
    have hA0b : A (M.zero, b) = (M.zero, b) :=
      (hAfun (M.zero, b)).trans (Prod.ext (M.t1_zero_left c M.zero) rfl)
    have hmem0 : (M.zero, b) ∈ TernarPlane.nonVertLine M a d := by
      rw [← hd, ← hA0b]; exact ⟨(M.zero, b), (M.t1_zero_left _ b).symm, rfl⟩
    have hbd : b = d := hmem0.trans (M.t1_zero_left a d)
    have hmemx : (M.dot x c, M.T x (M.dot c a) b) ∈ TernarPlane.nonVertLine M a b := by
      rw [← hbd] at hd
      rw [← hd]
      exact ⟨(x, M.T x (M.dot c a) b), rfl, hAfun (x, M.T x (M.dot c a) b)⟩
    exact hmemx
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M => (M.dot p.1 c, p.2)) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx : M.dot x₁ c = M.dot x₂ c := congrArg Prod.fst heq
        have hy : y₁ = y₂ := congrArg Prod.snd heq
        exact Prod.ext ((M.operations_properties.2.2.1.2.2 c hc (M.dot x₂ c)).1.unique hx rfl) hy
      · intro ⟨x, y⟩
        obtain ⟨x₀, hx₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc x).1
        exact ⟨(x₀, y), Prod.ext hx₀ rfl⟩
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have himg_line : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv '' L) := by
      intro L hL
      rcases (TernarPlane.isLine_iff M L).mp hL with ⟨d, rfl⟩ | ⟨a, b, rfl⟩
      · have heq : eqv '' TernarPlane.vertLine M d = TernarPlane.vertLine M (M.dot d c) := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : M.dot q.1 c = p.1 := by rw [← hqp]; rfl
            have hqd : q.1 = d := hq
            exact hx.symm.trans (congrArg (fun t => M.dot t c) hqd)
          · intro hp
            exact ⟨(d, p.2), rfl, Prod.ext hp.symm rfl⟩
        rw [heq]; exact TernarPlane.isLine_vertLine M (M.dot d c)
      · obtain ⟨α, hα, _⟩ := (M.operations_properties.2.2.1.2.2 c hc a).2
        have heq : eqv '' TernarPlane.nonVertLine M a b = TernarPlane.nonVertLine M α b := by
          ext p; simp only [Set.mem_image]; constructor
          · rintro ⟨q, hq, hqp⟩
            have hx : M.dot q.1 c = p.1 := by rw [← hqp]; rfl
            have hy : q.2 = p.2 := by rw [← hqp]; rfl
            change p.2 = M.T p.1 α b
            rw [← hy, hq, ← hα, hT q.1 α b, hx]
          · intro hp
            obtain ⟨x₀, hx₀, _⟩ := (M.operations_properties.2.2.1.2.2 c hc p.1).1
            refine ⟨(x₀, p.2), ?_, Prod.ext hx₀ rfl⟩
            change p.2 = M.T x₀ a b
            rw [← hα, hT x₀ α b, hx₀]; exact hp
        rw [heq]; exact TernarPlane.isLine_nonVertLine M α b
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 3 2).mp himg_line
    let A : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    refine ⟨A, ?_, Prod.ext (M.rDiv_mul M.one hc) rfl⟩
    intro ⟨x, y⟩ hx
    have hx0 : x = M.zero := hx
    change (M.dot x c, y) = (x, y)
    rw [hx0, Ternar.dot, M.t1_zero_left]
  tfae_finish

/-- Definition 32.5.5: Vertical-scale and horizontal-scale ternars. -/
def Ternar.IsVertScale (M : Ternar R) : Prop :=
  ∀ x a b c : R, M.dot (M.T x a b) c = M.T x (M.dot a c) (M.dot b c)

def Ternar.IsHorizScale (M : Ternar R) : Prop :=
  ∀ x a b c : R, M.T x (M.dot c a) b = M.T (M.dot x c) a b

/-- Proposition 32.5.7: Every vertical-scale ternar is associative-dot. -/
theorem Ternar.IsVertScale.isAssocDot {M : Ternar R} (h : M.IsVertScale) : M.IsAssocDot := by
  intro x a c
  calc M.dot (M.dot x a) c = M.T x (M.dot a c) (M.dot M.zero c) := h x a M.zero c
    _ = M.dot x (M.dot a c) := by simp only [Ternar.dot, M.t1_zero_left]

/-- Proposition 32.5.8: A linear ternar is vertical-scale iff it is right-distributive and
associative-dot. -/
theorem Ternar.isVertScale_iff_of_isLinear {M : Ternar R} (hLin : M.IsLinear) :
    M.IsVertScale ↔ M.IsRightDistrib ∧ M.IsAssocDot := by
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  constructor
  · intro hVS
    refine ⟨fun x b c => ?_, hVS.isAssocDot⟩
    calc M.dot (M.plus x b) c = M.T x (M.dot M.one c) (M.dot b c) := hVS x M.one b c
      _ = M.plus (M.dot x c) (M.dot b c) := by
          rw [hL, show M.dot M.one c = c from M.t1_one_left c]
  · rintro ⟨hRD, hAD⟩ x a b c
    rw [hL, hL]
    exact (hRD (M.dot x a) b c).trans (congrArg (fun z => M.plus z (M.dot b c)) (hAD x a c))

end VertHorizScales

/-! ### Based affine plane vertical and horizontal scales (32.5.6, 32.5.9–32.5.13) -/

section BasedScales

variable {X : Type u} [Liner X]

private lemma AffineBase.exists_third_diag_s (B : AffineBase X) (hAP : IsAffinePlane X) :
    ∃ c : B.diag hAP, c ≠ (B.toTernar hAP).zero ∧ c ≠ (B.toTernar hAP).one := by
  obtain ⟨c, hc, hco, hce⟩ := hAP.isLong_three.exists_third_point (B.o_ne_diunit hAP)
  exact ⟨⟨c, hc⟩, fun h => hco (congrArg Subtype.val h), fun h => hce (congrArg Subtype.val h)⟩

private lemma AffineBase.isVertScale_iff_ternarPlane (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsVertScale ↔
      ∀ c : B.diag hAP, c ≠ (B.toTernar hAP).zero →
        ∃ A : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)),
          TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero (B.toTernar hAP).zero ⊆
            fixSet A ∧
          A ((B.toTernar hAP).zero, (B.toTernar hAP).one) = ((B.toTernar hAP).zero, c) := by
  let C := B.coordChartEquiv hAP
  have hCw : C B.w = ((B.toTernar hAP).zero, (B.toTernar hAP).one) := B.coordChart_w hAP
  have hCo : C B.o = ((B.toTernar hAP).zero, (B.toTernar hAP).zero) := B.coordChart_o hAP
  have hline_ow : C '' line B.o B.w =
      TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero :=
    B.coordChart_image_vertAxis hAP
  have hline_ou : C '' line B.o B.u =
      TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero (B.toTernar hAP).zero := by
    have h := B.coordChart_image_horizAxis hAP
    change B.coordChart hAP '' line B.o B.u = _
    rw [h]
    ext ⟨x, y⟩
    change y = (B.toTernar hAP).zero ↔
      y = (B.toTernar hAP).T x (B.toTernar hAP).zero (B.toTernar hAP).zero
    rw [(B.toTernar hAP).t1_zero_right]
  constructor
  · intro hVS c hc
    set y := C.symm ((B.toTernar hAP).zero, c)
    have hy : y ∈ line B.o B.w := by
      have hmem : C y ∈ C '' line B.o B.w := by
        rw [hline_ow]
        exact congrArg Prod.fst (C.apply_symm_apply ((B.toTernar hAP).zero, c))
      rcases hmem with ⟨q, hq, hqy⟩
      exact C.injective hqy ▸ hq
    have hyo : y ≠ B.o := fun h => hc (by
      have h1 : C y = C B.o := congrArg C h
      have h2 : C y = ((B.toTernar hAP).zero, c) := C.apply_symm_apply _
      exact congrArg Prod.snd (h2.symm.trans (h1.trans hCo)))
    obtain ⟨A, ⟨_, hfix⟩, hAw⟩ := hVS y hy hyo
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
        ((B.toTernar hAP).zero, c)
      have hCw' : C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).one) = B.w :=
        C.injective ((C.apply_symm_apply _).trans hCw.symm)
      rw [hCw', hAw]
      exact C.apply_symm_apply _
  · intro hVS y hy hyo
    have hyx : (C y).1 = (B.toTernar hAP).zero := by
      have hmem : C y ∈ C '' line B.o B.w := ⟨y, hy, rfl⟩
      rw [hline_ow] at hmem; exact hmem
    have hy2 : (C y).2 ≠ (B.toTernar hAP).zero := fun h => hyo (C.injective (by
      rw [hCo]; exact Prod.ext hyx h))
    obtain ⟨S, hSfix, hS01⟩ := hVS (C y).2 hy2
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hAw : A B.w = y := by
      change C.symm (S (C B.w)) = y
      apply C.injective
      rw [C.apply_symm_apply, hCw, hS01]
      exact Prod.ext hyx.symm rfl
    refine ⟨A, ⟨hAw.symm ▸ hy, ?_⟩, hAw⟩
    intro q hq
    change C.symm (S (C q)) = q
    have hCq : C q ∈ TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero
        (B.toTernar hAP).zero := hline_ou ▸ ⟨q, hq, rfl⟩
    rw [hSfix hCq, C.symm_apply_apply]

/-- Theorem 32.5.6: A based affine plane is vertical-scale iff its ternar is vertical-scale. -/
theorem AffineBase.isVertScale_iff_ternar (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsVertScale ↔ (B.toTernar hAP).IsVertScale := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag_s hAP
  rw [B.isVertScale_iff_ternarPlane hAP]
  constructor
  · intro h x a b c
    by_cases hc : c = M.zero
    · subst hc
      simp only [Ternar.dot, M.t1_zero_right]
    · have h3' := ((M.vertScale_tfae h3 hc).out 1 3).mp (h c hc)
      exact h3' x a b
  · intro h c hc
    exact ((M.vertScale_tfae h3 hc).out 3 1).mp (fun x a b => h x a b c)

private lemma AffineBase.isHorizScale_iff_ternarPlane (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsHorizScale ↔
      ∀ c : B.diag hAP, ∀ hc : c ≠ (B.toTernar hAP).zero,
        ∃ A : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)),
          TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero ⊆ fixSet A ∧
          A ((B.toTernar hAP).rDiv (B.toTernar hAP).one hc, (B.toTernar hAP).zero) =
            ((B.toTernar hAP).one, (B.toTernar hAP).zero) := by
  let C := B.coordChartEquiv hAP
  have hCu : C B.u = ((B.toTernar hAP).one, (B.toTernar hAP).zero) := B.coordChart_u hAP
  have hCo : C B.o = ((B.toTernar hAP).zero, (B.toTernar hAP).zero) := B.coordChart_o hAP
  have hline_ow : C '' line B.o B.w =
      TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero :=
    B.coordChart_image_vertAxis hAP
  have hline_ou : C '' line B.o B.u =
      TernarPlane.nonVertLine (B.toTernar hAP) (B.toTernar hAP).zero (B.toTernar hAP).zero := by
    have h := B.coordChart_image_horizAxis hAP
    change B.coordChart hAP '' line B.o B.u = _
    rw [h]
    ext ⟨x, y⟩
    change y = (B.toTernar hAP).zero ↔
      y = (B.toTernar hAP).T x (B.toTernar hAP).zero (B.toTernar hAP).zero
    rw [(B.toTernar hAP).t1_zero_right]
  constructor
  · intro hHS c hc
    set x := C.symm ((B.toTernar hAP).rDiv (B.toTernar hAP).one hc, (B.toTernar hAP).zero)
    have hx : x ∈ line B.o B.u := by
      have hmem : C x ∈ C '' line B.o B.u := by
        rw [hline_ou]
        have hCx : C x = ((B.toTernar hAP).rDiv (B.toTernar hAP).one hc, (B.toTernar hAP).zero) :=
          C.apply_symm_apply _
        change (C x).2 = (B.toTernar hAP).T (C x).1 (B.toTernar hAP).zero (B.toTernar hAP).zero
        rw [hCx, (B.toTernar hAP).t1_zero_right]
      rcases hmem with ⟨q, hq, hqx⟩
      exact C.injective hqx ▸ hq
    have hxo : x ≠ B.o := fun h => by
      have h1 : (B.toTernar hAP).rDiv (B.toTernar hAP).one hc = (B.toTernar hAP).zero := by
        have hCx : C x = ((B.toTernar hAP).rDiv (B.toTernar hAP).one hc, (B.toTernar hAP).zero) :=
          C.apply_symm_apply _
        exact congrArg Prod.fst (hCx.symm.trans ((congrArg C h).trans hCo))
      have h2 := (B.toTernar hAP).rDiv_mul (B.toTernar hAP).one hc
      rw [h1, Ternar.dot, (B.toTernar hAP).t1_zero_left] at h2
      exact (B.toTernar hAP).zero_ne_one h2
    obtain ⟨A, ⟨_, hfix⟩, hAu⟩ := hHS x hx hxo
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans A.symm.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans A.symm.map_L_iff).trans C.symm.map_L_iff }
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ C '' line B.o B.w := hline_ow.symm ▸ hp
      rcases hp' with ⟨q, hq, rfl⟩
      change C (A.symm (C.symm (C q))) = C q
      rw [C.symm_apply_apply]
      have hAq : A.symm q = q := A.injective ((A.apply_symm_apply q).trans (hfix hq).symm)
      rw [hAq]
    · change C (A.symm (C.symm ((B.toTernar hAP).rDiv (B.toTernar hAP).one hc,
        (B.toTernar hAP).zero))) = ((B.toTernar hAP).one, (B.toTernar hAP).zero)
      have hAx : A.symm x = B.u := A.injective ((A.apply_symm_apply x).trans hAu.symm)
      rw [hAx, hCu]
  · intro hHS x hx hxo
    have hxy : (C x).2 = (B.toTernar hAP).zero := by
      have hmem : C x ∈ C '' line B.o B.u := ⟨x, hx, rfl⟩
      rw [hline_ou] at hmem
      exact hmem.trans ((B.toTernar hAP).t1_zero_right _ _)
    have hx1 : (C x).1 ≠ (B.toTernar hAP).zero := fun h => hxo (C.injective (by
      rw [hCo]; exact Prod.ext h hxy))
    obtain ⟨c, hc_mul, _⟩ := ((B.toTernar hAP).operations_properties.2.2.1.2.2 (C x).1 hx1
      (B.toTernar hAP).one).2
    have hc0 : c ≠ (B.toTernar hAP).zero := fun h => by
      rw [h, Ternar.dot, (B.toTernar hAP).t1_zero_right] at hc_mul
      exact (B.toTernar hAP).zero_ne_one hc_mul
    have hx_rDiv : (C x).1 = (B.toTernar hAP).rDiv (B.toTernar hAP).one hc0 :=
      (B.toTernar hAP).rDiv_unique hc0 hc_mul
    obtain ⟨S, hSfix, hS1c⟩ := hHS c hc0
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.symm.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.symm.map_L_iff).trans C.map_L_iff }
    have hAu : A B.u = x := by
      change C.symm (S.symm (C B.u)) = x
      apply C.injective
      rw [C.apply_symm_apply]
      apply S.injective
      have hCx : C x = ((B.toTernar hAP).rDiv (B.toTernar hAP).one hc0, (B.toTernar hAP).zero) :=
        Prod.ext hx_rDiv hxy
      exact (S.apply_symm_apply (C B.u)).trans (hCu.trans (hS1c.symm.trans (congrArg S hCx.symm)))
    refine ⟨A, ⟨hAu.symm ▸ hx, ?_⟩, hAu⟩
    intro q hq
    change C.symm (S.symm (C q)) = q
    have hCq : C q ∈ TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).zero :=
      hline_ow ▸ ⟨q, hq, rfl⟩
    have hSq : S.symm (C q) = C q :=
      S.injective ((S.apply_symm_apply (C q)).trans (hSfix hCq).symm)
    rw [hSq, C.symm_apply_apply]

/-- Theorem 32.5.9: Characterization of horizontal-scale based affine planes. -/
theorem AffineBase.isHorizScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsHorizScale,
      (B.toTernar hAP).IsHorizScale,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocDot
    ] := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag_s hAP
  tfae_have 1 ↔ 2 := by
    rw [B.isHorizScale_iff_ternarPlane hAP]
    constructor
    · intro h x a b c
      by_cases hc : c = M.zero
      · subst hc
        simp only [Ternar.dot, M.t1_zero_left, M.t1_zero_right]
      · have h3' := ((M.horizScale_tfae h3 hc).out 1 3).mp (h c hc)
        exact h3' x a b
    · intro h c hc
      exact ((M.horizScale_tfae h3 hc).out 3 1).mp (fun x a b => h x a b c)
  tfae_have 2 → 3 := by
    intro hHS
    refine ⟨(M.isLinear_tfae.out 2 1).mp (fun x c b => ?_), fun x c a => ?_⟩
    · calc M.T x c b = M.T x (M.dot c M.one) b := by rw [Ternar.dot, M.t1_one_right]
        _ = M.T (M.dot x c) M.one b := hHS x M.one b c
        _ = M.plus (M.dot x c) b := rfl
    · exact (hHS x a M.zero c).symm
  tfae_have 3 → 2 := by
    rintro ⟨hLin, hAD⟩ x a b c
    have hL := (M.isLinear_tfae.out 1 2).mp hLin
    rw [hL, hL]
    exact congrArg (fun z => M.plus z b) (hAD x c a).symm
  tfae_finish

/-- Corollary 32.5.10: Horizontal-scale and vertical-scale based affine planes. -/
theorem AffineBase.isHorizScale_and_isVertScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsHorizScale ∧ B.IsVertScale,
      (B.toTernar hAP).IsHorizScale ∧ (B.toTernar hAP).IsVertScale,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssocDot
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := by
    have h12 := (B.isHorizScale_tfae hAP).out 1 2
    rw [h12, B.isVertScale_iff_ternar hAP]
  tfae_have 2 ↔ 3 := by
    have h23 := (B.isHorizScale_tfae hAP).out 2 3
    rw [h23]
    constructor
    · rintro ⟨⟨hLin, hAD⟩, hVS⟩
      exact ⟨hLin, ((M.isVertScale_iff_of_isLinear hLin).mp hVS).1, hAD⟩
    · rintro ⟨hLin, hRD, hAD⟩
      exact ⟨⟨hLin, hAD⟩, (M.isVertScale_iff_of_isLinear hLin).mpr ⟨hRD, hAD⟩⟩
  tfae_finish

/-- Corollary 32.5.11: Vertical-translation and vertical-scale based affine planes. -/
theorem AffineBase.isVertTranslation_and_isVertScale_tfae (B : AffineBase X)
    (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsVertTranslation ∧ B.IsVertScale,
      (B.toTernar hAP).IsVertTranslation ∧ (B.toTernar hAP).IsVertScale,
      (B.toTernar hAP).IsTranslation ∧ (B.toTernar hAP).IsHorizScale ∧
        (B.toTernar hAP).IsVertScale,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsRightDistrib ∧ (B.toTernar hAP).IsAssoc
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 ↔ 2 := by
    have h12 := (B.isVertTranslation_tfae hAP).out 1 2
    rw [h12, B.isVertScale_iff_ternar hAP]
  tfae_have 2 → 4 := by
    rintro ⟨hVT, hVS⟩
    obtain ⟨hLin, hAP'⟩ := ((B.isVertTranslation_tfae hAP).out 2 3).mp hVT
    obtain ⟨hRD, hAD⟩ := (M.isVertScale_iff_of_isLinear hLin).mp hVS
    exact ⟨hLin, hRD, hAP', hAD⟩
  tfae_have 4 → 3 := by
    rintro ⟨hLin, hRD, hAP', hAD⟩
    exact ⟨((B.isTranslationLiner_ternar_tfae hAP).out 5 3).mp
      (And.intro hLin (And.intro hRD hAP')),
      ((B.isHorizScale_tfae hAP).out 3 2).mp (And.intro hLin hAD),
      (M.isVertScale_iff_of_isLinear hLin).mpr ⟨hRD, hAD⟩⟩
  tfae_have 3 → 2 := fun ⟨hTr, _, hVS⟩ => ⟨hTr.1, hVS⟩
  tfae_finish

/-- Corollary 32.5.12: Vertical-shear and horizontal-scale based affine planes. -/
theorem AffineBase.isVertShear_and_isHorizScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsLeftDistrib ∧ (B.toTernar hAP).IsAssoc,
      (B.toTernar hAP).IsVertShear ∧ (B.toTernar hAP).IsHorizScale,
      B.IsVertShear hAP ∧ B.IsHorizScale
    ] := by
  set M := B.toTernar hAP
  tfae_have 2 ↔ 3 := by
    have h12 := (B.isHorizScale_tfae hAP).out 1 2
    rw [B.isVertShear_iff_ternar hAP, h12]
  tfae_have 1 ↔ 2 := by
    have h23 := (B.isHorizScale_tfae hAP).out 2 3
    rw [h23]
    constructor
    · rintro ⟨hLin, hLD, hAP', hAD⟩
      exact ⟨(M.isVertShear_iff_of_isLinear hLin).mpr ⟨hLD, hAP'⟩, hLin, hAD⟩
    · rintro ⟨hVS, hLin, hAD⟩
      obtain ⟨hLD, hAP'⟩ := (M.isVertShear_iff_of_isLinear hLin).mp hVS
      exact ⟨hLin, hLD, hAP', hAD⟩
  tfae_finish

/-- Corollary 32.5.13: Linear distributive associative ternars (corps). -/
theorem AffineBase.isCorps_scales_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsDistrib ∧ (B.toTernar hAP).IsAssoc,
      B.IsHorizScale ∧ B.IsVertShear hAP ∧ B.IsVertScale,
      B.IsHorizScale ∧ B.IsVertShear hAP ∧ B.IsHorizTranslation
    ] := by
  set M := B.toTernar hAP
  tfae_have 1 → 2 := by
    rintro ⟨hLin, ⟨hLD, hRD⟩, ⟨hAP', hAD⟩⟩
    have h2 := ((B.isVertShear_and_isHorizScale_tfae hAP).out 1 3).mp
      (And.intro hLin (And.intro hLD (And.intro hAP' hAD)))
    have hVS := (B.isVertScale_iff_ternar hAP).mpr
      ((M.isVertScale_iff_of_isLinear hLin).mpr ⟨hRD, hAD⟩)
    exact ⟨h2.2, h2.1, hVS⟩
  tfae_have 2 → 3 := by
    rintro ⟨hHS, hVSh, hVSc⟩
    obtain ⟨hLin, hLD, hAP', hAD⟩ := ((B.isVertShear_and_isHorizScale_tfae hAP).out 3 1).mp
      (And.intro hVSh hHS)
    obtain ⟨hRD, _⟩ := (M.isVertScale_iff_of_isLinear hLin).mp
      ((B.isVertScale_iff_ternar hAP).mp hVSc)
    have hHT := (B.isHorizTranslation_iff_ternar hAP).mpr
      ((M.isHorizTranslation_iff_of_isLinear hLin).mpr ⟨hRD, hAP'⟩)
    exact ⟨hHS, hVSh, hHT⟩
  tfae_have 3 → 1 := by
    rintro ⟨hHS, hVSh, hHT⟩
    obtain ⟨hLin, hLD, hAP', hAD⟩ := ((B.isVertShear_and_isHorizScale_tfae hAP).out 3 1).mp
      (And.intro hVSh hHS)
    obtain ⟨hRD, _⟩ := (M.isHorizTranslation_iff_of_isLinear hLin).mp
      ((B.isHorizTranslation_iff_ternar hAP).mp hHT)
    exact ⟨hLin, ⟨hLD, hRD⟩, ⟨hAP', hAD⟩⟩
  tfae_finish

end BasedScales

/-! ### Diagonal scales and the dit operation (32.5.14–32.5.18) -/

section DiagScales

variable {R : Type u} (M : Ternar R)

/-- Left subtraction `x ∓ y` in a ternar `M`: the unique `z` such that `M.plus x z = y`. -/
noncomputable def Ternar.lSub (x y : R) : R :=
  Classical.choose (M.operations_properties.1.2.2 x y).exists

lemma Ternar.plus_lSub (x y : R) : M.plus x (M.lSub x y) = y :=
  Classical.choose_spec (M.operations_properties.1.2.2 x y).exists

lemma Ternar.lSub_unique {x y z : R} (h : M.plus x z = y) : z = M.lSub x y :=
  (M.operations_properties.1.2.2 x y).unique h (M.plus_lSub x y)

lemma Ternar.lSub_plus (x y : R) : M.lSub x (M.plus x y) = y :=
  (M.lSub_unique rfl).symm

lemma Ternar.lSub_zero_left (y : R) : M.lSub M.zero y = y :=
  (M.lSub_unique (M.t1_zero_left M.one y)).symm

lemma Ternar.lSub_self (x : R) : M.lSub x x = M.zero :=
  (M.lSub_unique (M.t1_one_right x)).symm

/-- The diagonal product (dit) operation `x ∘ y := x + (y · x ∓ y)`. -/
noncomputable def Ternar.dit (x y : R) : R :=
  M.plus x (M.lSub (M.dot y x) y)

lemma Ternar.dit_zero_right (x : R) : M.dit x M.zero = x := by
  dsimp only [Ternar.dit]
  rw [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]

lemma Ternar.dit_zero_left (y : R) : M.dit M.zero y = y := by
  dsimp only [Ternar.dit]
  rw [Ternar.dot, M.t1_zero_right, M.lSub_zero_left, Ternar.plus, M.t1_zero_left]

lemma Ternar.dit_one_right (x : R) : M.dit x M.one = M.one := by
  dsimp only [Ternar.dit]
  rw [Ternar.dot, M.t1_one_left, M.plus_lSub]

lemma Ternar.dit_one_left (y : R) : M.dit M.one y = M.one := by
  dsimp only [Ternar.dit]
  rw [Ternar.dot, M.t1_one_right, M.lSub_self, Ternar.plus, M.t1_one_right]

/-- Proposition 32.5.14: Algebraic characterization of diagonal scales of `TernarPlane M`
for a linear ternar `M`. -/
theorem Ternar.diagScale_tfae (h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one)
    (hLin : M.IsLinear) {c : R} (hc : c ≠ M.one) :
    List.TFAE [
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        TernarPlane.vertLine M M.one ⊆ fixSet A ∧ A (M.zero, M.zero) = (c, c),
      ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        ∀ p : TernarPlane M,
          A p = (M.plus c (M.lSub (M.dot p.1 c) p.1), M.plus c (M.lSub (M.dot p.1 c) p.2)),
      ∀ a b x : R,
        M.plus c (M.lSub (M.dot x c)
          (M.plus (M.dot x (M.plus a (M.lSub (M.dot c a) c))) b)) =
        M.plus (M.dot (M.plus c (M.lSub (M.dot x c) x)) a) (M.lSub (M.dot c a) (M.plus c b))
    ] := by
  have hL : ∀ x a b : R, M.T x a b = M.plus (M.dot x a) b := (M.isLinear_tfae.out 1 2).mp hLin
  tfae_have 1 → 2 := by
    rintro ⟨A, hfix, hA00⟩
    refine ⟨A, ?_⟩
    have hA11 : A (M.one, M.one) = (M.one, M.one) := hfix (rfl : M.one = M.one)
    have hA1c : A (M.one, c) = (M.one, c) := hfix (rfl : M.one = M.one)
    have hDiag : A '' TernarPlane.nonVertLine M M.one M.zero =
        TernarPlane.nonVertLine M M.one M.zero := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p11 : TernarPlane M := (M.one, M.one)
      let pcc : TernarPlane M := (c, c)
      have hline1 : TernarPlane.nonVertLine M M.one M.zero = line p00 p11 := by
        have h1 : p00 = (M.zero, M.T M.zero M.one M.zero) :=
          Prod.ext rfl (M.t1_zero_left M.one M.zero).symm
        have h2 : p11 = (M.one, M.T M.one M.one M.zero) :=
          Prod.ext rfl (M.t1_one_left M.one).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M M.one M.zero = line pcc p11 := by
        have h1 : pcc = (c, M.T c M.one M.zero) := Prod.ext rfl (M.t1_one_right c).symm
        have h2 : p11 = (M.one, M.T M.one M.one M.zero) :=
          Prod.ext rfl (M.t1_one_left M.one).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hc).symm
      calc A '' TernarPlane.nonVertLine M M.one M.zero
          = A '' line p00 p11 := congrArg (A '' ·) hline1
        _ = line (A p00) (A p11) := A.image_line p00 p11
        _ = line pcc p11 := congrArg₂ line hA00 hA11
        _ = TernarPlane.nonVertLine M M.one M.zero := hline2.symm
    have hLc0 : A '' TernarPlane.nonVertLine M c M.zero =
        TernarPlane.nonVertLine M M.zero c := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1c : TernarPlane M := (M.one, c)
      let pcc : TernarPlane M := (c, c)
      have hline1 : TernarPlane.nonVertLine M c M.zero = line p00 p1c := by
        have h1 : p00 = (M.zero, M.T M.zero c M.zero) :=
          Prod.ext rfl (M.t1_zero_left c M.zero).symm
        have h2 : p1c = (M.one, M.T M.one c M.zero) :=
          Prod.ext rfl (M.t1_one_left c).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M M.zero c = line pcc p1c := by
        have h1 : pcc = (c, M.T c M.zero c) := Prod.ext rfl (M.t1_zero_right c c).symm
        have h2 : p1c = (M.one, M.T M.one M.zero c) := Prod.ext rfl (M.t1_zero_right M.one c).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hc).symm
      rw [hline1, A.image_line, hA00, hA1c, ← hline2]
    have hV1 : A '' TernarPlane.vertLine M M.one = TernarPlane.vertLine M M.one := by
      ext p; simp only [Set.mem_image]; constructor
      · rintro ⟨q, hq, rfl⟩; rwa [hfix hq]
      · intro hp; exact ⟨p, hp, hfix hp⟩
    have hLcβ : ∀ β : R, A '' TernarPlane.nonVertLine M c β =
        TernarPlane.nonVertLine M M.zero (M.plus c β) := by
      intro β
      have hpar : IsParallel (A '' TernarPlane.nonVertLine M c β)
          (TernarPlane.nonVertLine M M.zero c) := by
        rw [← hLc0]
        exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 c β M.zero)
      obtain ⟨d, hd⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M c β)) M.zero c hpar
      have hmem1 : (M.one, M.plus c β) ∈ TernarPlane.nonVertLine M c β := by
        change M.plus c β = M.T M.one c β
        rw [hL, Ternar.dot, M.t1_one_left]
      have hA1 : A (M.one, M.plus c β) = (M.one, M.plus c β) := hfix (rfl : M.one = M.one)
      have hmem : (M.one, M.plus c β) ∈ TernarPlane.nonVertLine M M.zero d := by
        rw [← hd, ← hA1]; exact ⟨(M.one, M.plus c β), hmem1, rfl⟩
      have hd_eq : M.plus c β = d := hmem.trans (M.t1_zero_right M.one d)
      rw [hd, ← hd_eq]
    intro ⟨x, y⟩
    have hAxx_diag : A (x, x) ∈ TernarPlane.nonVertLine M M.one M.zero := by
      rw [← hDiag]; exact ⟨(x, x), (M.t1_one_right x).symm, rfl⟩
    have hAxx_hor : A (x, x) ∈ TernarPlane.nonVertLine M M.zero
        (M.plus c (M.lSub (M.dot x c) x)) := by
      rw [← hLcβ (M.lSub (M.dot x c) x)]
      refine ⟨(x, x), ?_, rfl⟩
      change x = M.T x c (M.lSub (M.dot x c) x)
      rw [hL, M.plus_lSub]
    have hAxx_snd : (A (x, x)).2 = M.plus c (M.lSub (M.dot x c) x) :=
      hAxx_hor.trans (M.t1_zero_right _ _)
    have hAxx_fst : (A (x, x)).1 = M.plus c (M.lSub (M.dot x c) x) :=
      (M.t1_one_right _).symm.trans (hAxx_diag.symm.trans hAxx_snd)
    have hVx : A '' TernarPlane.vertLine M x =
        TernarPlane.vertLine M (M.plus c (M.lSub (M.dot x c) x)) := by
      have hpar : IsParallel (A '' TernarPlane.vertLine M x) (TernarPlane.vertLine M M.one) := by
        rw [← hV1]
        exact A.isParallel_image (TernarPlane.isParallel_vertLine_s M h3 x M.one)
      obtain ⟨d, hd⟩ := TernarPlane.eq_vertLine_of_isParallel_s M h3
        ((A.isLine_image_iff _).mpr (TernarPlane.isLine_vertLine M x)) M.one hpar
      have hmem : A (x, x) ∈ TernarPlane.vertLine M d := by
        rw [← hd]; exact ⟨(x, x), rfl, rfl⟩
      have hd_eq : M.plus c (M.lSub (M.dot x c) x) = d := hAxx_fst.symm.trans hmem
      rw [hd, ← hd_eq]
    have h1 : A (x, y) ∈ TernarPlane.vertLine M (M.plus c (M.lSub (M.dot x c) x)) := by
      rw [← hVx]; exact ⟨(x, y), rfl, rfl⟩
    have h2 : A (x, y) ∈ TernarPlane.nonVertLine M M.zero (M.plus c (M.lSub (M.dot x c) y)) := by
      rw [← hLcβ (M.lSub (M.dot x c) y)]
      refine ⟨(x, y), ?_, rfl⟩
      change y = M.T x c (M.lSub (M.dot x c) y)
      rw [hL, M.plus_lSub]
    exact Prod.ext h1 (h2.trans (M.t1_zero_right _ _))
  tfae_have 2 → 3 := by
    rintro ⟨A, hAfun⟩ a b x
    set α := M.plus a (M.lSub (M.dot c a) c)
    have hA00 : A (M.zero, M.zero) = (c, c) := by
      rw [hAfun (M.zero, M.zero)]
      simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]; rfl
    have hA1α : A (M.one, α) = (M.one, α) := by
      rw [hAfun (M.one, α)]
      simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]; rfl
    have hLα0 : A '' TernarPlane.nonVertLine M α M.zero =
        TernarPlane.nonVertLine M a (M.lSub (M.dot c a) c) := by
      let p00 : TernarPlane M := (M.zero, M.zero)
      let p1α : TernarPlane M := (M.one, α)
      let pcc : TernarPlane M := (c, c)
      have hline1 : TernarPlane.nonVertLine M α M.zero = line p00 p1α := by
        have h1 : p00 = (M.zero, M.T M.zero α M.zero) :=
          Prod.ext rfl (M.t1_zero_left α M.zero).symm
        have h2 : p1α = (M.one, M.T M.one α M.zero) :=
          Prod.ext rfl (M.t1_one_left α).symm
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M M.zero_ne_one).symm
      have hline2 : TernarPlane.nonVertLine M a (M.lSub (M.dot c a) c) = line pcc p1α := by
        have h1 : pcc = (c, M.T c a (M.lSub (M.dot c a) c)) :=
          Prod.ext rfl (by rw [hL, M.plus_lSub])
        have h2 : p1α = (M.one, M.T M.one a (M.lSub (M.dot c a) c)) :=
          Prod.ext rfl (by rw [hL, Ternar.dot, M.t1_one_left])
        rw [h1, h2]; exact (TernarPlane.line_eq_nonVertLine M hc).symm
      rw [hline1, A.image_line, hA00, hA1α, ← hline2]
    have hpar : IsParallel (A '' TernarPlane.nonVertLine M α b)
        (TernarPlane.nonVertLine M a (M.lSub (M.dot c a) c)) := by
      rw [← hLα0]
      exact A.isParallel_image (TernarPlane.isParallel_nonVertLine_s M h3 α b M.zero)
    obtain ⟨γ, hγ⟩ := TernarPlane.eq_nonVertLine_of_isParallel_s M h3
      ((A.isLine_image_iff _).mpr (TernarPlane.isLine_nonVertLine M α b))
      a (M.lSub (M.dot c a) c) hpar
    have hA0b : A (M.zero, b) = (c, M.plus c b) := by
      rw [hAfun (M.zero, b)]
      simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, M.lSub_zero_left,
        Ternar.plus, M.t1_one_right]; rfl
    have hmem0 : (c, M.plus c b) ∈ TernarPlane.nonVertLine M a γ := by
      rw [← hγ, ← hA0b]; exact ⟨(M.zero, b), (M.t1_zero_left α b).symm, rfl⟩
    have hγ_eq : γ = M.lSub (M.dot c a) (M.plus c b) :=
      M.lSub_unique ((hL c a γ).symm.trans hmem0.symm)
    have hmemx : A (x, M.plus (M.dot x α) b) ∈
        TernarPlane.nonVertLine M a (M.lSub (M.dot c a) (M.plus c b)) := by
      rw [← hγ_eq, ← hγ]
      exact ⟨(x, M.plus (M.dot x α) b), (hL x α b).symm, rfl⟩
    rw [hAfun (x, M.plus (M.dot x α) b)] at hmemx
    exact hmemx.trans (hL _ a _)
  tfae_have 3 → 1 := by
    intro hT
    have hbij : Function.Bijective (fun p : TernarPlane M =>
        (M.plus c (M.lSub (M.dot p.1 c) p.1), M.plus c (M.lSub (M.dot p.1 c) p.2))) := by
      constructor
      · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
        have hx1 : M.plus c (M.lSub (M.dot x₁ c) x₁) = M.plus c (M.lSub (M.dot x₂ c) x₂) :=
          congrArg Prod.fst heq
        have hx2 : M.lSub (M.dot x₁ c) x₁ = M.lSub (M.dot x₂ c) x₂ :=
          (M.operations_properties.1.2.2 c _).unique hx1 rfl
        have hsol1 : M.T x₁ c (M.lSub (M.dot x₂ c) x₂) = M.T x₁ M.one M.zero := by
          rw [hL, ← hx2, M.plus_lSub, M.t1_one_right]
        have hsol2 : M.T x₂ c (M.lSub (M.dot x₂ c) x₂) = M.T x₂ M.one M.zero := by
          rw [hL, M.plus_lSub, M.t1_one_right]
        have hx : x₁ = x₂ :=
          (M.t3 c (M.lSub (M.dot x₂ c) x₂) M.one M.zero hc).unique hsol1 hsol2
        subst hx
        have hy1 : M.plus c (M.lSub (M.dot x₁ c) y₁) = M.plus c (M.lSub (M.dot x₁ c) y₂) :=
          congrArg Prod.snd heq
        have hy2 : M.lSub (M.dot x₁ c) y₁ = M.lSub (M.dot x₁ c) y₂ :=
          (M.operations_properties.1.2.2 c _).unique hy1 rfl
        have hy : y₁ = y₂ := by
          calc y₁ = M.plus (M.dot x₁ c) (M.lSub (M.dot x₁ c) y₁) := (M.plus_lSub _ _).symm
            _ = M.plus (M.dot x₁ c) (M.lSub (M.dot x₁ c) y₂) := by rw [hy2]
            _ = y₂ := M.plus_lSub _ _
        exact Prod.ext rfl hy
      · intro ⟨a, b⟩
        obtain ⟨x, hx, _⟩ := M.t3 c (M.lSub c a) M.one M.zero hc
        rw [hL, M.t1_one_right] at hx
        have hx' : M.plus c (M.lSub (M.dot x c) x) = a := by
          rw [← M.lSub_unique hx, M.plus_lSub]
        refine ⟨(x, M.plus (M.dot x c) (M.lSub c b)), Prod.ext hx' ?_⟩
        change M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x c) (M.lSub c b))) = b
        rw [M.lSub_plus, M.plus_lSub]
    let eqv : TernarPlane M ≃ TernarPlane M := Equiv.ofBijective _ hbij
    have hpre_line : ∀ L : Set (TernarPlane M), IsLine L → IsLine (eqv ⁻¹' L) := by
      intro L hL1
      rcases (TernarPlane.isLine_iff M L).mp hL1 with ⟨a, rfl⟩ | ⟨a, γ, rfl⟩
      · obtain ⟨x₀, hx₀, hx₀u⟩ := M.t3 c (M.lSub c a) M.one M.zero hc
        have heq : eqv ⁻¹' TernarPlane.vertLine M a = TernarPlane.vertLine M x₀ := by
          ext ⟨x, y⟩
          change M.plus c (M.lSub (M.dot x c) x) = a ↔ x = x₀
          constructor
          · intro h
            have h1 : M.lSub (M.dot x c) x = M.lSub c a := M.lSub_unique h
            have h2 : M.T x c (M.lSub c a) = M.T x M.one M.zero := by
              rw [hL, ← h1, M.plus_lSub, M.t1_one_right]
            exact hx₀u x h2
          · intro hx
            subst hx
            rw [hL, M.t1_one_right] at hx₀
            rw [← M.lSub_unique hx₀, M.plus_lSub]
        rw [heq]; exact TernarPlane.isLine_vertLine M x₀
      · set α := M.plus a (M.lSub (M.dot c a) c)
        set b := M.lSub c (M.plus (M.dot c a) γ)
        have hγ_eq : M.lSub (M.dot c a) (M.plus c b) = γ := by
          rw [M.plus_lSub, M.lSub_plus]
        have heq : eqv ⁻¹' TernarPlane.nonVertLine M a γ = TernarPlane.nonVertLine M α b := by
          ext ⟨x, y⟩
          change M.plus c (M.lSub (M.dot x c) y) =
              M.T (M.plus c (M.lSub (M.dot x c) x)) a γ ↔ y = M.T x α b
          rw [hL, hL, ← hγ_eq, ← hT a b x]
          constructor
          · intro h
            have h1 : M.lSub (M.dot x c) y = M.lSub (M.dot x c) (M.plus (M.dot x α) b) :=
              (M.operations_properties.1.2.2 c _).unique h rfl
            calc y = M.plus (M.dot x c) (M.lSub (M.dot x c) y) := (M.plus_lSub _ _).symm
              _ = M.plus (M.dot x c) (M.lSub (M.dot x c) (M.plus (M.dot x α) b)) := by rw [h1]
              _ = M.plus (M.dot x α) b := M.plus_lSub _ _
          · intro hy; rw [hy]
        rw [heq]; exact TernarPlane.isLine_nonVertLine M α b
    have hflat : ∀ x y z : TernarPlane M, L (eqv x) (eqv y) (eqv z) ↔ L x y z :=
      ((isFlatFun_tfae_of_bijective eqv.bijective).out 4 2).mp hpre_line
    let A : LinerEquiv (TernarPlane M) (TernarPlane M) :=
      { toEquiv := eqv, map_L_iff := fun {x y z} => hflat x y z }
    refine ⟨A, ?_, ?_⟩
    · intro ⟨x, y⟩ hx
      have hx1 : x = M.one := hx
      change (M.plus c (M.lSub (M.dot x c) x), M.plus c (M.lSub (M.dot x c) y)) = (x, y)
      rw [hx1, Ternar.dot, M.t1_one_left, M.plus_lSub, M.plus_lSub]
    · change (M.plus c (M.lSub (M.dot M.zero c) M.zero),
        M.plus c (M.lSub (M.dot M.zero c) M.zero)) = (c, c)
      simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]
  tfae_finish

/-- Definition 32.5.15: A ternar `M` is diagonal-scale if for all `a, b, c, x`,
`c + (x · c ∓ (x · (a + (c · a ∓ c)) + b)) = (c + (x · c ∓ x)) · a + (c · a ∓ (c + b))`. -/
def Ternar.IsDiagScale (M : Ternar R) : Prop :=
  ∀ a b c x : R,
    M.plus c (M.lSub (M.dot x c) (M.plus (M.dot x (M.plus a (M.lSub (M.dot c a) c))) b)) =
    M.plus (M.dot (M.plus c (M.lSub (M.dot x c) x)) a) (M.lSub (M.dot c a) (M.plus c b))

/-- Definition 32.5.17: A ternar `M` is associative-dit if `(x ∘ y) ∘ z = x ∘ (y ∘ z)`. -/
def Ternar.IsAssocDit (M : Ternar R) : Prop :=
  ∀ x y z : R, M.dit (M.dit x y) z = M.dit x (M.dit y z)

/-- Theorem 32.5.18 (forward): Every linear diagonal-scale ternar is associative-dit. -/
theorem Ternar.IsDiagScale.isAssocDit {M : Ternar R} (hLin : M.IsLinear)
    (hDS : M.IsDiagScale) : M.IsAssocDit := by
  by_cases h3 : ∃ c : R, c ≠ M.zero ∧ c ≠ M.one
  · intro a b c
    by_cases ha : a = M.one
    · subst ha; simp only [M.dit_one_left]
    by_cases hb : b = M.one
    · subst hb; simp only [M.dit_one_left, M.dit_one_right]
    obtain ⟨Φa, hΦa⟩ := ((M.diagScale_tfae h3 hLin ha).out 3 2).mp (fun x y z => hDS x y a z)
    obtain ⟨Φb, hΦb⟩ := ((M.diagScale_tfae h3 hLin hb).out 3 2).mp (fun x y z => hDS x y b z)
    have hab : M.dit a b ≠ M.one := by
      intro h1
      have h0 : (Φa * Φb) (M.zero, M.zero) = (M.one, M.one) := by
        have hFb : Φb (M.zero, M.zero) = (b, b) :=
          (hΦb (M.zero, M.zero)).trans (by
            simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]; rfl)
        exact (congrArg Φa hFb).trans ((hΦa (b, b)).trans (Prod.ext h1 h1))
      have h11 : (Φa * Φb) (M.one, M.one) = (M.one, M.one) := by
        have hFb : Φb (M.one, M.one) = (M.one, M.one) :=
          (hΦb (M.one, M.one)).trans (by simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]; rfl)
        have hFa : Φa (M.one, M.one) = (M.one, M.one) :=
          (hΦa (M.one, M.one)).trans (by simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]; rfl)
        exact (congrArg Φa hFb).trans hFa
      exact M.zero_ne_one (congrArg Prod.fst ((Φa * Φb).injective (h0.trans h11.symm)))
    have hΦab_exists : ∃ A : LinerEquiv (TernarPlane M) (TernarPlane M),
        TernarPlane.vertLine M M.one ⊆ fixSet A ∧ A (M.zero, M.zero) = (M.dit a b, M.dit a b) := by
      refine ⟨Φa * Φb, ?_, ?_⟩
      · intro p hp
        have hx1 : p.1 = M.one := hp
        have hFb : Φb p = p :=
          (hΦb p).trans (by
            rw [hx1]
            simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]
            exact Prod.ext hx1.symm rfl)
        have hFa : Φa p = p :=
          (hΦa p).trans (by
            rw [hx1]
            simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]
            exact Prod.ext hx1.symm rfl)
        exact (congrArg Φa hFb).trans hFa
      · have hFb : Φb (M.zero, M.zero) = (b, b) :=
          (hΦb (M.zero, M.zero)).trans (by
            simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]; rfl)
        exact (congrArg Φa hFb).trans (hΦa (b, b))
    obtain ⟨Φab, hΦab⟩ := ((M.diagScale_tfae h3 hLin hab).out 1 2).mp hΦab_exists
    -- Actually, we can directly compare `(Φa * Φb) (c, c)` and `Φab (c, c)` via the unique
    -- diagonal scale `Φa * Φb`! Wait: `1 → 2` in `diagScale_tfae` gives the formula FOR `Φa * Φb`,
    -- so let's just use `Φab` directly from `hΦab_exists`? No, `1 → 2` uses the SAME `A` only
    -- if we prove uniqueness, OR we just note `hΦab` already gives `M.dit (M.dit a b) c`!
    -- Wait: in `hΦab_exists`, `Φab` might not be `Φa * Φb`, so let's check:
    -- `(Φa * Φb) (c, c) = (M.dit a (M.dit b c), M.dit a (M.dit b c))`,
    -- and we need `Φa * Φb = Φab`!
    -- By `1 → 2` applied to `⟨Φa * Φb, ...⟩`, `Φa * Φb` itself satisfies the formula!
    -- Even better: `Φa * Φb` fixes `vertLine M 1` and sends `(0, 0)` to `(a ∘ b, a ∘ b)`,
    -- and `Φab` is a diagonal scale with the same formula; let's use a 2-line uniqueness check
    -- via `hΦa`, `hΦb`, `hΦab`? No, we just need `∀ p, (Φa * Φb) p = (M.dit (M.dit a b) p.1, ...)`!
    -- Let's apply `hΦa` and `hΦb` to `(c, c)` and compare with `Φab`:
    have hcomp : ∀ p : TernarPlane M,
        (Φa * Φb) p = (M.plus (M.dit a b) (M.lSub (M.dot p.1 (M.dit a b)) p.1),
          M.plus (M.dit a b) (M.lSub (M.dot p.1 (M.dit a b)) p.2)) := by
      -- Since `Φab` and `Φa * Φb` both fix `vertLine M 1` and agree on `(0, 0)`,
      -- `(Φab⁻¹ * (Φa * Φb))` fixes `vertLine M 1` and `(0, 0)`, so it is `1`!
      have hAP := (TernarPlane.ternarPlane_isAffinePlane M h3).1
      have hΦab_fix : TernarPlane.vertLine M M.one ⊆ fixSet Φab := by
        intro p hp
        have hx1 : p.1 = M.one := hp
        exact (hΦab p).trans (by
          rw [hx1]
          simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]
          exact Prod.ext hx1.symm rfl)
      have hΦab_00 : Φab (M.zero, M.zero) = (M.dit a b, M.dit a b) := by
        rw [hΦab (M.zero, M.zero)]
        simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]; rfl
      let D : LinerEquiv (TernarPlane M) (TernarPlane M) := Φab⁻¹ * (Φa * Φb)
      have hD_fix : TernarPlane.vertLine M M.one ⊆ fixSet D := by
        intro p hp
        change Φab.symm ((Φa * Φb) p) = p
        have hx1 : p.1 = M.one := hp
        have hFb : Φb p = p :=
          (hΦb p).trans (by
            rw [hx1]
            simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]
            exact Prod.ext hx1.symm rfl)
        have hFa : Φa p = p :=
          (hΦa p).trans (by
            rw [hx1]
            simp only [Ternar.dot, M.t1_one_left, M.plus_lSub]
            exact Prod.ext hx1.symm rfl)
        have h1 : (Φa * Φb) p = p := (congrArg Φa hFb).trans hFa
        rw [h1]
        exact Φab.injective ((Φab.apply_symm_apply p).trans (hΦab_fix hp).symm)
      have hD_00 : D (M.zero, M.zero) = (M.zero, M.zero) := by
        change Φab.symm ((Φa * Φb) (M.zero, M.zero)) = (M.zero, M.zero)
        apply Φab.injective
        rw [Φab.apply_symm_apply, hΦab_00]
        have hFb : Φb (M.zero, M.zero) = (b, b) :=
          (hΦb (M.zero, M.zero)).trans (by
            simp only [Ternar.dot, M.t1_zero_left, M.lSub_self, Ternar.plus, M.t1_one_right]; rfl)
        exact (congrArg Φa hFb).trans (hΦa (b, b))
      have hD1 : D = 1 := by
        by_contra hne
        have hHV1 : IsHyperplane (TernarPlane.vertLine M M.one) Set.univ := by
          have hP : IsPlane (Set.univ : Set (TernarPlane M)) := ⟨isFlat_univ, hAP.isPlaneLiner⟩
          have hL1 := TernarPlane.isLine_vertLine M M.one
          refine ⟨isFlat_of_isLine hL1, isFlat_univ, ⟨Set.subset_univ _, fun hsub => ?_⟩, ?_⟩
          · have hLrk : rank (TernarPlane.vertLine M M.one) = 2 :=
              ((isLine_iff_isFlat_and_rank_eq_two _).mp hL1).2
            have huniv : TernarPlane.vertLine M M.one = Set.univ :=
              Set.Subset.antisymm (Set.subset_univ _) hsub
            rw [huniv, hAP.isPlaneLiner] at hLrk
            exact absurd hLrk (by norm_num)
          · intro C hC hLC _
            by_cases hCL : C = TernarPlane.vertLine M M.one
            · exact Or.inl hCL
            · right
              have hneC : ∃ q ∈ C, q ∉ TernarPlane.vertLine M M.one := by
                by_contra hall; push Not at hall
                exact hCL (Set.Subset.antisymm hall hLC)
              rcases hneC with ⟨q, hqC, hqL⟩
              have huniv := plane_eq_flatHull_insert_of_isKRanked_three hAP.isKRanked_three hP
                hL1 (Set.subset_univ _) (Set.mem_univ q) hqL
              exact Set.Subset.antisymm (Set.subset_univ C)
                (huniv ▸ flatHull_minimal hC (Set.insert_subset hqC hLC))
        have hHyp : IsHyperfixed D := ⟨TernarPlane.vertLine M M.one, hHV1, hD_fix⟩
        have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
          hAP.isPlaneLiner.ge hne
        have hFixEq : fixSet D = TernarPlane.vertLine M M.one :=
          (hHV1.2.2.2 (fixSet D) hH.1 hD_fix (Set.subset_univ _)).resolve_right
            (fun huniv => hH.2.2.1.2 (huniv ▸ Set.Subset.refl _))
        have hHyp : IsHyperfixed D :=
          ⟨TernarPlane.vertLine M M.one, by
            have hP : IsPlane (Set.univ : Set (TernarPlane M)) := ⟨isFlat_univ, hAP.isPlaneLiner⟩
            have hL1 := TernarPlane.isLine_vertLine M M.one
            refine ⟨isFlat_of_isLine hL1, isFlat_univ, ⟨Set.subset_univ _, fun hsub => ?_⟩, ?_⟩
            · have hLrk : rank (TernarPlane.vertLine M M.one) = 2 :=
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hL1).2
              have huniv : TernarPlane.vertLine M M.one = Set.univ :=
                Set.Subset.antisymm (Set.subset_univ _) hsub
              rw [huniv, hAP.isPlaneLiner] at hLrk
              exact absurd hLrk (by norm_num)
            · intro C hC hLC _
              by_cases hCL : C = TernarPlane.vertLine M M.one
              · exact Or.inl hCL
              · right
                have hneC : ∃ q ∈ C, q ∉ TernarPlane.vertLine M M.one := by
                  by_contra hall; push Not at hall
                  exact hCL (Set.Subset.antisymm hall hLC)
                rcases hneC with ⟨q, hqC, hqL⟩
                have huniv := plane_eq_flatHull_insert_of_isKRanked_three hAP.isKRanked_three hP
                  hL1 (Set.subset_univ _) (Set.mem_univ q) hqL
                exact Set.Subset.antisymm (Set.subset_univ C)
                  (huniv ▸ flatHull_minimal hC (Set.insert_subset hqC hLC)), hD_fix⟩
        have hH := hHyp.isHyperplane_fixSet_of_isAffine hAP.isAffine hAP.isRegular
          hAP.isPlaneLiner.ge hne
        have h0mem : ((M.zero, M.zero) : TernarPlane M) ∈ TernarPlane.vertLine M M.one :=
          hFixEq ▸ hD_00
        exact M.zero_ne_one h0mem
      have heq : Φa * Φb = Φab := by
        have h1 : Φab * (Φab⁻¹ * (Φa * Φb)) = Φab * 1 := congrArg (Φab * ·) hD1
        rwa [mul_inv_cancel_left, mul_one] at h1
      intro p; rw [heq]; exact hΦab p
    have h1 := congrArg Prod.fst (hcomp (c, c))
    exact congrArg Prod.fst
      ((hcomp (c, c)).symm.trans ((congrArg Φa (hΦb (c, c))).trans (hΦa _)))
  · push Not at h3
    intro a b c
    have h01 : ∀ x : R, x = M.zero ∨ x = M.one := fun x =>
      or_iff_not_imp_left.mpr (h3 x)
    rcases h01 a with rfl | rfl
    · simp only [M.dit_zero_left]
    · simp only [M.dit_one_left]

/-- Theorem 32.5.18 (backward): Every associative-plus, associative-dit ternar is
diagonal-scale. -/
theorem Ternar.isDiagScale_of_isAssocPlus_isAssocDit {M : Ternar R}
    (hAP : M.IsAssocPlus) (hAD : M.IsAssocDit) : M.IsDiagScale := by
  have hAP' : ∀ x y z : R, M.plus (M.plus x y) z = M.plus x (M.plus y z) := hAP
  have hzero_l : ∀ x : R, M.plus M.zero x = x := fun x => M.t1_zero_left M.one x
  have hzero_r : ∀ x : R, M.plus x M.zero = x := fun x => M.t1_one_right x
  let neg : R → R := fun x => Classical.choose (M.operations_properties.1.2.1 x M.zero).exists
  have hneg_l : ∀ x : R, M.plus (neg x) x = M.zero :=
    fun x => Classical.choose_spec (M.operations_properties.1.2.1 x M.zero).exists
  have hneg_r : ∀ x : R, M.plus x (neg x) = M.zero := fun x => by
    have h1 : M.plus (M.plus x (neg x)) x = M.plus M.zero x := by
      rw [hAP' x (neg x) x, hneg_l x, hzero_r, hzero_l]
    exact (M.operations_properties.1.2.1 x _).unique h1 rfl
  have hlSub : ∀ u v : R, M.lSub u v = M.plus (neg u) v := fun u v =>
    (M.lSub_unique (by rw [← hAP', hneg_r, hzero_l])).symm
  have hdit : ∀ u v : R, M.dit u v = M.plus (M.plus u (neg (M.dot v u))) v := fun u v => by
    dsimp only [Ternar.dit]
    rw [hlSub, ← hAP']
  have hneg_add : ∀ u v : R, neg (M.plus u v) = M.plus (neg v) (neg u) := fun u v => by
    have h1 : M.plus (M.plus (neg v) (neg u)) (M.plus u v) = M.zero := by
      rw [hAP', ← hAP' (neg u) u v, hneg_l u, hzero_l, hneg_l v]
    exact (M.operations_properties.1.2.1 (M.plus u v) M.zero).unique (hneg_l _) h1
  have hneg_neg : ∀ u : R, neg (neg u) = u := fun u =>
    (M.operations_properties.1.2.1 (neg u) M.zero).unique (hneg_l (neg u)) (hneg_r u)
  intro a b c x
  have hassoc : M.dit (M.dit a c) x = M.dit a (M.dit c x) := hAD a c x
  simp only [hlSub]
  have hlhs : M.plus c (M.plus (neg (M.dot x c))
        (M.plus (M.dot x (M.plus a (M.plus (neg (M.dot c a)) c))) b)) =
      M.plus (M.plus (M.plus (M.dit c x) (neg (M.dit (M.dit a c) x))) (M.dit a c)) b := by
    rw [hdit c x, hdit (M.dit a c) x, hdit a c]
    simp only [hneg_add, hneg_neg]
    simp only [hAP']
    congr 1; congr 1
    rw [← hAP' x (neg x) _, hneg_r x, Ternar.plus, hzero_l]
    rw [← hAP' (neg a) a _, hneg_l a, hzero_l,
      ← hAP' (M.dot c a) (neg (M.dot c a)) _, hneg_r (M.dot c a), hzero_l,
      ← hAP' (neg c) c b, hneg_l c, hzero_l]
    rfl
  have hrhs : M.plus (M.dot (M.plus c (M.plus (neg (M.dot x c)) x)) a)
        (M.plus (neg (M.dot c a)) (M.plus c b)) =
      M.plus (M.plus (M.plus (M.dit c x) (neg (M.dit a (M.dit c x)))) (M.dit a c)) b := by
    rw [hdit a (M.dit c x), hdit a c]
    simp only [hneg_add, hneg_neg]
    simp only [hAP']
    rw [← hAP' (M.dit c x) (neg (M.dit c x)) _, hneg_r (M.dit c x), hzero_l]
    rw [← hAP' (neg a) a _, hneg_l a, hzero_l]
    rw [hdit c x]
    simp only [hAP']
  rw [hlhs, hrhs, hassoc]

end DiagScales

/-! ### Theorem 32.5.16 -/

section BasedDiagScales

variable {X : Type u} [Liner X]

private lemma AffineBase.isDiagScale_iff_ternarPlane (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsDiagScale hAP ↔
      ∀ c : B.diag hAP, c ≠ (B.toTernar hAP).one →
        ∃ A : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)),
          TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).one ⊆ fixSet A ∧
          A ((B.toTernar hAP).zero, (B.toTernar hAP).zero) = (c, c) := by
  let C := B.coordChartEquiv hAP
  have hCo : C B.o = ((B.toTernar hAP).zero, (B.toTernar hAP).zero) := B.coordChart_o hAP
  have hCu : C B.u = ((B.toTernar hAP).one, (B.toTernar hAP).zero) := B.coordChart_u hAP
  have hCe : C (B.diunit hAP) = ((B.toTernar hAP).one, (B.toTernar hAP).one) :=
    B.coordChart_diag hAP (B.eDiag hAP)
  have hline_ue : C '' line B.u (B.diunit hAP) =
      TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).one := by
    rw [C.image_line, hCu, hCe]
    exact TernarPlane.line_eq_vertLine (B.toTernar hAP) (B.toTernar hAP).zero_ne_one
  constructor
  · intro hDS c hc
    have hce : c.1 ≠ B.diunit hAP := fun h => hc (Subtype.ext h)
    obtain ⟨A, ⟨_, hfix⟩, hAo⟩ := hDS c.1 c.2 hce
    let S : LinerEquiv (TernarPlane (B.toTernar hAP)) (TernarPlane (B.toTernar hAP)) :=
      { toEquiv := (C.symm.toEquiv.trans A.toEquiv).trans C.toEquiv
        map_L_iff := fun {x y z} => (C.map_L_iff.trans A.map_L_iff).trans C.symm.map_L_iff }
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      have hp' : p ∈ C '' line B.u (B.diunit hAP) := hline_ue.symm ▸ hp
      rcases hp' with ⟨q, hq, rfl⟩
      change C (A (C.symm (C q))) = C q
      rw [C.symm_apply_apply, hfix hq]
    · change C (A (C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero))) = (c, c)
      have hCo' : C.symm ((B.toTernar hAP).zero, (B.toTernar hAP).zero) = B.o :=
        C.injective ((C.apply_symm_apply _).trans hCo.symm)
      rw [hCo', hAo]
      exact B.coordChart_diag hAP c
  · intro hDS z hz hze
    set c : B.diag hAP := ⟨z, hz⟩
    have hc : c ≠ (B.toTernar hAP).one := fun h => hze (congrArg Subtype.val h)
    obtain ⟨S, hSfix, hS00⟩ := hDS c hc
    let A : LinerEquiv X X :=
      { toEquiv := (C.toEquiv.trans S.toEquiv).trans C.symm.toEquiv
        map_L_iff := fun {x y z} => (C.symm.map_L_iff.trans S.map_L_iff).trans C.map_L_iff }
    have hAo : A B.o = z := by
      change C.symm (S (C B.o)) = z
      apply C.injective
      rw [C.apply_symm_apply, hCo, hS00]
      exact (B.coordChart_diag hAP c).symm
    refine ⟨A, ⟨hAo.symm ▸ hz, ?_⟩, hAo⟩
    intro q hq
    change C.symm (S (C q)) = q
    have hCq : C q ∈ TernarPlane.vertLine (B.toTernar hAP) (B.toTernar hAP).one :=
      hline_ue ▸ ⟨q, hq, rfl⟩
    rw [hSfix hCq, C.symm_apply_apply]

/-- Theorem 32.5.16: Characterization of horizontal-scale and diagonal-scale based affine
planes. -/
theorem AffineBase.isHorizScale_and_isDiagScale_tfae (B : AffineBase X) (hAP : IsAffinePlane X) :
    List.TFAE [
      B.IsHorizScale ∧ B.IsDiagScale hAP,
      (B.toTernar hAP).IsHorizScale ∧ (B.toTernar hAP).IsDiagScale,
      (B.toTernar hAP).IsLinear ∧ (B.toTernar hAP).IsAssocDot ∧ (B.toTernar hAP).IsDiagScale
    ] := by
  set M := B.toTernar hAP
  have h3 := B.exists_third_diag_s hAP
  have hDS_of_lin : M.IsLinear → (B.IsDiagScale hAP ↔ M.IsDiagScale) := by
    intro hLin
    rw [B.isDiagScale_iff_ternarPlane hAP]
    constructor
    · intro h a b c x
      by_cases hc : c = M.one
      · subst hc
        have h10 : M.plus M.one M.zero = M.one := M.t1_one_right M.one
        simp only [Ternar.dot, M.t1_one_right, M.t1_one_left, M.plus_lSub,
          M.lSub_plus, M.lSub_self, h10]
      · have h3' := ((M.diagScale_tfae h3 hLin hc).out 1 3).mp (h c hc)
        exact h3' a b x
    · intro h c hc
      exact ((M.diagScale_tfae h3 hLin hc).out 3 1).mp (fun a b x => h a b c x)
  tfae_have 1 ↔ 3 := by
    have h13 := (B.isHorizScale_tfae hAP).out 1 3
    rw [h13]
    constructor
    · rintro ⟨⟨hLin, hAD⟩, hDS⟩
      exact ⟨hLin, hAD, (hDS_of_lin hLin).mp hDS⟩
    · rintro ⟨hLin, hAD, hDS⟩
      exact ⟨⟨hLin, hAD⟩, (hDS_of_lin hLin).mpr hDS⟩
  tfae_have 2 ↔ 3 := by
    have h23 := (B.isHorizScale_tfae hAP).out 2 3
    rw [h23]
    exact and_assoc
  tfae_finish

end BasedDiagScales

end Liner
