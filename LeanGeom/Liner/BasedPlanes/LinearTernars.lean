import LeanGeom.Liner.Ternar.Basic
import LeanGeom.Liner.Ternar.Operations
import LeanGeom.Liner.Ternar.TriangleChar
import LeanGeom.Liner.Thales.Basic
import LeanGeom.Liner.Thales.Desargues
import LeanGeom.Liner.Desargues.Basic
import LeanGeom.Liner.Parallelity.Parallel
import LeanGeom.Liner.Parallelity.Parallelograms

/-!
# Linear Ternars and Linear Based Affine Planes (Section 32.2)

Formalizes Definition 32.2.1 and Theorems 32.2.2, 32.2.3, and 32.2.4.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Definition 32.2.1: A based affine plane `(X, B)` is linear if for any distinct parallel lines
`A, B', C` with `C = line B.o B.w` and distinct points `a, a' ∈ A`, `b, b' ∈ B'`, `c, c' ∈ C`
with `line a b ∥ line B.o B.u ∥ line a' b'` and `line b c ∥ B.diag hAP ∥ line b' c'`,
we have `line a c ∥ line a' c'`. -/
def AffineBase.IsLinear (B : AffineBase X) (hAP : IsAffinePlane X) : Prop :=
  ∀ A B' : Set X, IsLine A → IsLine B' →
    A ≠ B' → A ≠ line B.o B.w → B' ≠ line B.o B.w →
    IsParallel A (line B.o B.w) → IsParallel B' (line B.o B.w) →
    ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
    ∀ b ∈ B', ∀ b' ∈ B', b ≠ b' →
    ∀ c ∈ line B.o B.w, ∀ c' ∈ line B.o B.w, c ≠ c' →
    IsParallel (line a b) (line B.o B.u) → IsParallel (line a' b') (line B.o B.u) →
    IsParallel (line b c) (B.diag hAP) → IsParallel (line b' c') (B.diag hAP) →
    IsParallel (line a c) (line a' c')

/-! ### Coordinate helpers for `AffineBase` -/

private lemma AffineBase.coordX_fromCoord (B : AffineBase X) (hAP : IsAffinePlane X)
    (x y : B.diag hAP) : B.coordX hAP ((B.coordChart hAP).symm (x, y)) = x := by
  have h := (B.coordChart hAP).apply_symm_apply (x, y)
  exact congrArg Prod.fst h

private lemma AffineBase.coordY_fromCoord (B : AffineBase X) (hAP : IsAffinePlane X)
    (x y : B.diag hAP) : B.coordY hAP ((B.coordChart hAP).symm (x, y)) = y := by
  have h := (B.coordChart hAP).apply_symm_apply (x, y)
  exact congrArg Prod.snd h

private lemma AffineBase.mem_vertAxis_iff (B : AffineBase X) (hAP : IsAffinePlane X) (p : X) :
    p ∈ line B.o B.w ↔ B.coordX hAP p = B.oDiag hAP := by
  have h := B.coordChart_image_vertAxis hAP
  constructor
  · intro hp
    have hmem : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w := ⟨p, hp, rfl⟩
    rw [h] at hmem
    exact hmem
  · intro hx
    have hmem : B.coordChart hAP p ∈ B.coordChart hAP '' line B.o B.w := by
      rw [h]; exact hx
    rcases hmem with ⟨q, hq, hqp⟩
    have : q = p := (B.coordChart hAP).injective hqp
    exact this ▸ hq

private lemma AffineBase.coordY_eq_of_isParallel_horizAxis (B : AffineBase X)
    (hAP : IsAffinePlane X) {p q : X} (hpq : p ≠ q)
    (hpar : IsParallel (line p q) (line B.o B.u)) :
    B.coordY hAP p = B.coordY hAP q := by
  have hline : line p q = B.horizLine hAP (B.coordY hAP p).1 := by
    have h1 := parallelThrough_unique hAP B.isLine_horizAxis
      ⟨p, q, hpq, rfl⟩ (refl_left p q) hpar
    have h2 : B.horizLine hAP p = B.horizLine hAP (B.coordY hAP p).1 :=
      (B.horizLine_eq_of_mem hAP (B.coordY_mem_horizLine hAP p)).symm
    exact h1.trans h2
  have hq : q ∈ B.horizLine hAP (B.coordY hAP p).1 := hline ▸ refl_right p q
  rw [B.horizLine_eq_setOf_snd hAP] at hq
  exact hq.symm

private lemma AffineBase.isParallel_horizAxis_of_coordY_eq (B : AffineBase X)
    (hAP : IsAffinePlane X) {p q : X} (hpq : p ≠ q)
    (hy : B.coordY hAP p = B.coordY hAP q) :
    IsParallel (line p q) (line B.o B.u) := by
  have hp : p ∈ B.horizLine hAP (B.coordY hAP p).1 := by
    rw [B.horizLine_eq_setOf_snd hAP]; rfl
  have hq : q ∈ B.horizLine hAP (B.coordY hAP p).1 := by
    rw [B.horizLine_eq_setOf_snd hAP]; exact hy.symm
  have hspec := B.horizLine_spec hAP (B.coordY hAP p).1
  rw [hspec.1.line_eq hp hq hpq]
  exact hspec.2.2

private lemma AffineBase.coordY_eq_plus_of_isParallel_diag (B : AffineBase X)
    (hAP : IsAffinePlane X) {b c : X} (hbc : b ≠ c) (hc : c ∈ line B.o B.w)
    (hpar : IsParallel (line b c) (B.diag hAP)) :
    B.coordY hAP b = (B.toTernar hAP).plus (B.coordX hAP b) (B.coordY hAP c) := by
  have hcx : B.coordX hAP c = B.oDiag hAP := (B.mem_vertAxis_iff hAP c).mp hc
  have hc_eq : c = (B.coordChart hAP).symm (B.oDiag hAP, B.coordY hAP c) := by
    apply (B.coordChart hAP).injective
    rw [(B.coordChart hAP).apply_symm_apply]
    exact Prod.ext hcx rfl
  have hpar' : IsParallel (line b c) (B.slopeLine hAP (B.eDiag hAP)) := by
    rwa [B.slopeLine_e hAP]
  have hline : line b c = B.affineLine hAP (B.eDiag hAP) (B.coordY hAP c) :=
    parallelThrough_unique hAP (B.isLine_slopeLine hAP (B.eDiag hAP))
      ⟨b, c, hbc, rfl⟩ (by rw [← hc_eq]; exact refl_right b c) hpar'
  have hb : b ∈ B.affineLine hAP (B.eDiag hAP) (B.coordY hAP c) := hline ▸ refl_left b c
  exact (B.mem_affineLine_iff hAP (B.eDiag hAP) (B.coordY hAP c) b).mp hb

/-- Theorem 32.2.2: A based affine plane `(X, B)` is linear if and only if its ternar is linear. -/
theorem AffineBase.isLinear_iff_ternar_isLinear (B : AffineBase X) (hAP : IsAffinePlane X) :
    B.IsLinear hAP ↔ (B.toTernar hAP).IsLinear := by
  set M := B.toTernar hAP
  have hM_lin : M.IsLinear ↔ ∀ x a b : B.diag hAP, M.T x a b = M.plus (M.dot x a) b :=
    M.isLinear_tfae.out 1 2
  rw [hM_lin]
  constructor
  · intro hLin x p q
    by_cases hx : x = M.zero
    · subst hx
      rw [M.t1_zero_left, Ternar.plus, Ternar.dot, M.t1_zero_left, M.t1_zero_left]
    by_cases hq : q = M.zero
    · subst hq
      rw [Ternar.plus, Ternar.dot, M.t1_one_right]
    by_cases hp0 : p = M.zero
    · subst hp0
      rw [M.t1_zero_right, Ternar.plus, Ternar.dot, M.t1_zero_right, M.t1_zero_left]
    by_cases hp1 : p = M.one
    · subst hp1
      rw [Ternar.plus, Ternar.dot, M.t1_one_right]
    set y : B.diag hAP := M.dot x p
    have hy0 : y ≠ M.zero := by
      intro h0
      have h1 : M.dot x M.zero = M.zero := M.t1_zero_right x M.zero
      exact hp0 ((M.operations_properties.2.2.1.2.2 x hx M.zero).2.unique h0 h1)
    have hyx : y ≠ x := by
      intro h1
      have h2 : M.dot x M.one = x := M.t1_one_right x
      exact hp1 ((M.operations_properties.2.2.1.2.2 x hx x).2.unique h1 h2)
    set φ := B.coordChart hAP
    set a := φ.symm (x, y)
    set a' := φ.symm (x, M.plus y q)
    set b := φ.symm (y, y)
    set b' := φ.symm (y, M.plus y q)
    set c := φ.symm (M.zero, M.zero)
    set c' := φ.symm (M.zero, q)
    have hyq : y ≠ M.plus y q := by
      intro h
      have h0 : M.plus y M.zero = y := M.t1_one_right y
      exact hq ((M.operations_properties.1.2.2 y y).unique h.symm h0)
    have haa' : a ≠ a' := fun h => hyq (congrArg Prod.snd (φ.symm.injective h))
    have hbb' : b ≠ b' := fun h => hyq (congrArg Prod.snd (φ.symm.injective h))
    have hcc' : c ≠ c' := fun h => hq (congrArg Prod.snd (φ.symm.injective h)).symm
    have hA_spec := B.vertLine_spec hAP x.1
    have hB_spec := B.vertLine_spec hAP y.1
    have haA : a ∈ B.vertLine hAP x.1 := by
      rw [B.vertLine_eq_setOf_fst hAP]; exact B.coordX_fromCoord hAP x y
    have ha'A : a' ∈ B.vertLine hAP x.1 := by
      rw [B.vertLine_eq_setOf_fst hAP]; exact B.coordX_fromCoord hAP x (M.plus y q)
    have hbB : b ∈ B.vertLine hAP y.1 := by
      rw [B.vertLine_eq_setOf_fst hAP]; exact B.coordX_fromCoord hAP y y
    have hb'B : b' ∈ B.vertLine hAP y.1 := by
      rw [B.vertLine_eq_setOf_fst hAP]; exact B.coordX_fromCoord hAP y (M.plus y q)
    have hcC : c ∈ line B.o B.w := by
      rw [B.mem_vertAxis_iff hAP]; exact B.coordX_fromCoord hAP M.zero M.zero
    have hc'C : c' ∈ line B.o B.w := by
      rw [B.mem_vertAxis_iff hAP]; exact B.coordX_fromCoord hAP M.zero q
    have hAB : B.vertLine hAP x.1 ≠ B.vertLine hAP y.1 := by
      intro h
      have hmem : b ∈ B.vertLine hAP x.1 := h ▸ hbB
      rw [B.vertLine_eq_setOf_fst hAP] at hmem
      have hx_eq : B.coordX hAP b = x := hmem
      rw [B.coordX_fromCoord hAP y y] at hx_eq
      exact hyx hx_eq
    have hAC : B.vertLine hAP x.1 ≠ line B.o B.w := by
      intro h
      have hmem : a ∈ line B.o B.w := h ▸ haA
      rw [B.mem_vertAxis_iff hAP] at hmem
      have hx_eq : B.coordX hAP a = M.zero := hmem
      rw [B.coordX_fromCoord hAP x y] at hx_eq
      exact hx hx_eq
    have hBC : B.vertLine hAP y.1 ≠ line B.o B.w := by
      intro h
      have hmem : b ∈ line B.o B.w := h ▸ hbB
      rw [B.mem_vertAxis_iff hAP] at hmem
      have hy_eq : B.coordX hAP b = M.zero := hmem
      rw [B.coordX_fromCoord hAP y y] at hy_eq
      exact hy0 hy_eq
    have hab : a ≠ b := fun h => hyx (congrArg Prod.fst (φ.symm.injective h)).symm
    have ha'b' : a' ≠ b' := fun h => hyx (congrArg Prod.fst (φ.symm.injective h)).symm
    have hbc : b ≠ c := fun h => hy0 (congrArg Prod.fst (φ.symm.injective h))
    have hb'c' : b' ≠ c' := fun h => hy0 (congrArg Prod.fst (φ.symm.injective h))
    have hpar_ab : IsParallel (line a b) (line B.o B.u) :=
      B.isParallel_horizAxis_of_coordY_eq hAP hab
        (by rw [B.coordY_fromCoord, B.coordY_fromCoord])
    have hpar_a'b' : IsParallel (line a' b') (line B.o B.u) :=
      B.isParallel_horizAxis_of_coordY_eq hAP ha'b'
        (by rw [B.coordY_fromCoord, B.coordY_fromCoord])
    have hpar_bc : IsParallel (line b c) (B.diag hAP) := by
      have hb_aff : b ∈ B.affineLine hAP (B.eDiag hAP) (B.oDiag hAP) := by
        rw [B.fromCoord_mem_affineLine_iff hAP]; exact (M.t1_one_right y).symm
      have hc_aff : c ∈ B.affineLine hAP (B.eDiag hAP) (B.oDiag hAP) :=
        (B.affineLine_spec hAP (B.eDiag hAP) (B.oDiag hAP)).2.1
      rw [(B.affineLine_spec hAP (B.eDiag hAP) (B.oDiag hAP)).1.line_eq hb_aff hc_aff hbc,
        B.affineLine_e_o hAP]
      exact isParallel_refl (B.diag hAP)
    have hpar_b'c' : IsParallel (line b' c') (B.diag hAP) := by
      have hb'_aff : b' ∈ B.affineLine hAP (B.eDiag hAP) q := by
        rw [B.fromCoord_mem_affineLine_iff hAP]; rfl
      have hc'_aff : c' ∈ B.affineLine hAP (B.eDiag hAP) q :=
        (B.affineLine_spec hAP (B.eDiag hAP) q).2.1
      rw [(B.affineLine_spec hAP (B.eDiag hAP) q).1.line_eq hb'_aff hc'_aff hb'c',
        ← B.slopeLine_e hAP]
      exact (B.affineLine_spec hAP (B.eDiag hAP) q).2.2
    have hpar_ac : IsParallel (line a c) (line a' c') :=
      hLin _ _ hA_spec.1 hB_spec.1 hAB hAC hBC hA_spec.2.2 hB_spec.2.2
        a haA a' ha'A haa' b hbB b' hb'B hbb' c hcC c' hc'C hcc'
        hpar_ab hpar_a'b' hpar_bc hpar_b'c'
    have hac : a ≠ c := fun h => hx (congrArg Prod.fst (φ.symm.injective h))
    have ha'c' : a' ≠ c' := fun h => hx (congrArg Prod.fst (φ.symm.injective h))
    have hline_ac : line a c = B.affineLine hAP p M.zero := by
      have ha_aff : a ∈ B.affineLine hAP p M.zero := by
        rw [B.fromCoord_mem_affineLine_iff hAP]; rfl
      have hc_aff : c ∈ B.affineLine hAP p M.zero := (B.affineLine_spec hAP p M.zero).2.1
      exact (B.affineLine_spec hAP p M.zero).1.line_eq ha_aff hc_aff hac
    have hpar_a'c'_slope : IsParallel (line a' c') (B.slopeLine hAP p) := by
      have h1 : IsParallel (line a' c') (B.affineLine hAP p M.zero) := by
        rw [← hline_ac]
        exact isParallel_symm hpar_ac
      exact hAP.isParallel_trans ⟨a', c', ha'c', rfl⟩ (B.affineLine_spec hAP p M.zero).1
        (B.isLine_slopeLine hAP p) h1 (B.affineLine_spec hAP p M.zero).2.2
    have hline_a'c' : line a' c' = B.affineLine hAP p q :=
      parallelThrough_unique hAP (B.isLine_slopeLine hAP p)
        ⟨a', c', ha'c', rfl⟩ (refl_right a' c') hpar_a'c'_slope
    have ha'_aff : a' ∈ B.affineLine hAP p q := hline_a'c' ▸ refl_left a' c'
    exact ((B.fromCoord_mem_affineLine_iff hAP x p q (M.plus y q)).mp ha'_aff).symm
  · intro hLin A B' hA hB' hAB hAC hBC hparA hparB' a haA a' ha'A haa'
      b hbB' b' hb'B' hbb' c hcC c' hc'C hcc' hpar_ab hpar_a'b' hpar_bc hpar_b'c'
    have hA_eq : A = B.vertLine hAP (B.coordX hAP a).1 := by
      have h1 := parallelThrough_unique hAP B.isLine_vertAxis hA haA hparA
      exact h1.trans (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP a)).symm
    have hB'_eq : B' = B.vertLine hAP (B.coordX hAP b).1 := by
      have h1 := parallelThrough_unique hAP B.isLine_vertAxis hB' hbB' hparB'
      exact h1.trans (B.vertLine_eq_of_mem hAP (B.coordX_mem_vertLine hAP b)).symm
    set x := B.coordX hAP a
    set y := B.coordX hAP b
    have hx' : B.coordX hAP a' = x := by
      have hmem : a' ∈ B.vertLine hAP x.1 := hA_eq ▸ ha'A
      rwa [B.vertLine_eq_setOf_fst hAP] at hmem
    have hy' : B.coordX hAP b' = y := by
      have hmem : b' ∈ B.vertLine hAP y.1 := hB'_eq ▸ hb'B'
      rwa [B.vertLine_eq_setOf_fst hAP] at hmem
    have hx0 : x ≠ M.zero := by
      intro h0
      apply hAC
      rw [hA_eq, h0]
      exact parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
    have hcx : B.coordX hAP c = M.zero := (B.mem_vertAxis_iff hAP c).mp hcC
    have hc'x : B.coordX hAP c' = M.zero := (B.mem_vertAxis_iff hAP c').mp hc'C
    have hab : a ≠ b := by
      intro h; subst h
      exact hAB ((hAP.isParallel_iff hA hB').mp
        (hAP.isParallel_trans hA B.isLine_vertAxis hB' hparA
          (isParallel_symm hparB'))
        |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp haA hbB'))
    have ha'b' : a' ≠ b' := by
      intro h; subst h
      exact hAB ((hAP.isParallel_iff hA hB').mp
        (hAP.isParallel_trans hA B.isLine_vertAxis hB' hparA
          (isParallel_symm hparB'))
        |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp ha'A hb'B'))
    have hbc : b ≠ c := by
      intro h; subst h
      exact hBC ((hAP.isParallel_iff hB' B.isLine_vertAxis).mp hparB'
        |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp hbB' hcC))
    have hb'c' : b' ≠ c' := by
      intro h; subst h
      exact hBC ((hAP.isParallel_iff hB' B.isLine_vertAxis).mp hparB'
        |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp hb'B' hc'C))
    have hac : a ≠ c := fun h => hx0 (by rw [← hcx, ← h])
    have ha'c' : a' ≠ c' := fun h => hx0 (by rw [← hx', ← hc'x, ← h])
    have hby : B.coordY hAP b = M.plus y (B.coordY hAP c) :=
      B.coordY_eq_plus_of_isParallel_diag hAP hbc hcC hpar_bc
    have hb'y : B.coordY hAP b' = M.plus y (B.coordY hAP c') := by
      rw [← hy']; exact B.coordY_eq_plus_of_isParallel_diag hAP hb'c' hc'C hpar_b'c'
    have hay : B.coordY hAP a = M.plus y (B.coordY hAP c) :=
      (B.coordY_eq_of_isParallel_horizAxis hAP hab hpar_ab).trans hby
    have ha'y : B.coordY hAP a' = M.plus y (B.coordY hAP c') :=
      (B.coordY_eq_of_isParallel_horizAxis hAP ha'b' hpar_a'b').trans hb'y
    obtain ⟨p, hp, _⟩ := (M.operations_properties.2.2.1.2.2 x hx0 y).2
    have ha_aff : a ∈ B.affineLine hAP p (B.coordY hAP c) := by
      rw [B.mem_affineLine_iff hAP, hay, ← hp]
      exact (hLin x p (B.coordY hAP c)).symm
    have hc_aff : c ∈ B.affineLine hAP p (B.coordY hAP c) := by
      rw [B.mem_affineLine_iff hAP, hcx]
      exact (M.t1_zero_left p (B.coordY hAP c)).symm
    have ha'_aff : a' ∈ B.affineLine hAP p (B.coordY hAP c') := by
      rw [B.mem_affineLine_iff hAP, hx', ha'y, ← hp]
      exact (hLin x p (B.coordY hAP c')).symm
    have hc'_aff : c' ∈ B.affineLine hAP p (B.coordY hAP c') := by
      rw [B.mem_affineLine_iff hAP, hc'x]
      exact (M.t1_zero_left p (B.coordY hAP c')).symm
    have hline_ac : line a c = B.affineLine hAP p (B.coordY hAP c) :=
      (B.affineLine_spec hAP p (B.coordY hAP c)).1.line_eq ha_aff hc_aff hac
    have hline_a'c' : line a' c' = B.affineLine hAP p (B.coordY hAP c') :=
      (B.affineLine_spec hAP p (B.coordY hAP c')).1.line_eq ha'_aff hc'_aff ha'c'
    rw [hline_ac, hline_a'c']
    have hspec1 := B.affineLine_spec hAP p (B.coordY hAP c)
    have hspec2 := B.affineLine_spec hAP p (B.coordY hAP c')
    exact hAP.isParallel_trans hspec1.1 (B.isLine_slopeLine hAP p) hspec2.1 hspec1.2.2
          (isParallel_symm hspec2.2.2)

/-- Theorem 32.2.3: An affine plane `X` is Thalesian if and only if for every affine base `B`
in `X`, the based affine plane `(X, B)` is linear. -/
theorem isThalesian_iff_forall_affineBase_isLinear (hAP : IsAffinePlane X) :
    IsThalesian X ↔ ∀ B : AffineBase X, B.IsLinear hAP := by
  rw [isThalesian_iff_parallel_of_isKRanked_three hAP.isKRanked_three]
  constructor
  · intro hTh B A B' hA hB' hAB hAC hBC hparA hparB' a haA a' ha'A _haa'
      b hbB' b' hb'B' _hbb' c hcC c' hc'C _hcc' hpar_ab hpar_a'b' hpar_bc hpar_b'c'
    have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hAP.isPlaneLiner⟩
    have hpar_AB' : IsParallel A B' :=
      hAP.isParallel_trans hA B.isLine_vertAxis hB' hparA (isParallel_symm hparB')
    have hdisjAB' : A ∩ B' = ∅ := ((hAP.isParallel_iff hA hB').mp hpar_AB').resolve_left hAB
    have hdisjB'C : B' ∩ line B.o B.w = ∅ :=
      ((hAP.isParallel_iff hB' B.isLine_vertAxis).mp hparB').resolve_left hBC
    have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisjAB' haA (h ▸ hbB')
    have ha'b' : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hdisjAB' ha'A (h ▸ hb'B')
    have hbc : b ≠ c := fun h => not_mem_of_inter_eq_empty hdisjB'C hbB' (h ▸ hcC)
    have hb'c' : b' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjB'C hb'B' (h ▸ hc'C)
    have hpar_ab' : IsParallel (line a b) (line a' b') :=
      hAP.isParallel_trans ⟨a, b, hab, rfl⟩ B.isLine_horizAxis ⟨a', b', ha'b', rfl⟩
        hpar_ab (isParallel_symm hpar_a'b')
    have hpar_bc' : IsParallel (line b c) (line b' c') :=
      hAP.isParallel_trans ⟨b, c, hbc, rfl⟩ (B.isLine_diag hAP) ⟨b', c', hb'c', rfl⟩
        hpar_bc (isParallel_symm hpar_b'c')
    exact hTh Set.univ A B' (line B.o B.w) hP hA hB' B.isLine_vertAxis
      (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
      hAB hAC hBC hpar_AB' hparA hparB' a haA a' ha'A b hbB' b' hb'B' c hcC c' hc'C
      hpar_ab' hpar_bc'
  · intro hLin P A B' C _hP hA hB' hC _hAP' _hB'P _hCP hAB hAC hBC hparAB hparAC hparBC
      a haA a' ha'A b hbB' b' hb'B' c hcC c' hc'C hpar_ab hpar_bc
    have hdisjAB : A ∩ B' = ∅ := ((hAP.isParallel_iff hA hB').mp hparAB).resolve_left hAB
    have hdisjAC : A ∩ C = ∅ := ((hAP.isParallel_iff hA hC).mp hparAC).resolve_left hAC
    have hdisjBC : B' ∩ C = ∅ := ((hAP.isParallel_iff hB' hC).mp hparBC).resolve_left hBC
    have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisjAB haA (h ▸ hbB')
    have hbc : b ≠ c := fun h => not_mem_of_inter_eq_empty hdisjBC hbB' (h ▸ hcC)
    have hac : a ≠ c := fun h => not_mem_of_inter_eq_empty hdisjAC haA (h ▸ hcC)
    have ha'b' : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hdisjAB ha'A (h ▸ hb'B')
    have hb'c' : b' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjBC hb'B' (h ▸ hc'C)
    have ha'c' : a' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjAC ha'A (h ▸ hc'C)
    by_cases haa' : a = a'
    · subst haa'
      have hlab : line a b = line a b' :=
        ((hAP.isParallel_iff ⟨a, b, hab, rfl⟩ ⟨a, b', ha'b', rfl⟩).mp hpar_ab).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left a b) (refl_left a b'))
      have hbb' : b = b' := by
        by_contra hne
        have hB'eq : line a b = B' := by
          rw [← hB'.line_eq hbB' hb'B' hne]
          exact (line_eq_of_mem (refl_right a b) (hlab ▸ refl_right a b') hne).symm
        exact not_mem_of_inter_eq_empty hdisjAB haA (hB'eq ▸ refl_left a b)
      subst hbb'
      have hlbc : line b c = line b c' :=
        ((hAP.isParallel_iff ⟨b, c, hbc, rfl⟩ ⟨b, c', hb'c', rfl⟩).mp hpar_bc).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left b c) (refl_left b c'))
      have hcc' : c = c' := by
        by_contra hne
        have hCeq : line b c = C := by
          rw [← hC.line_eq hcC hc'C hne]
          exact (line_eq_of_mem (refl_right b c) (hlbc ▸ refl_right b c') hne).symm
        exact not_mem_of_inter_eq_empty hdisjBC hbB' (hCeq ▸ refl_left b c)
      subst hcc'
      exact isParallel_refl (line a c)
    have hbb' : b ≠ b' := by
      intro h; subst h
      have hlab : line a b = line a' b :=
        ((hAP.isParallel_iff ⟨a, b, hab, rfl⟩ ⟨a', b, ha'b', rfl⟩).mp hpar_ab).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right a b) (refl_right a' b))
      have hAeq : line a b = A := by
        rw [← hA.line_eq haA ha'A haa']
        exact (line_eq_of_mem (refl_left a b) (hlab ▸ refl_left a' b) haa').symm
      exact not_mem_of_inter_eq_empty hdisjAB (hAeq ▸ refl_right a b) hbB'
    have hcc' : c ≠ c' := by
      intro h; subst h
      have hlbc : line b c = line b' c :=
        ((hAP.isParallel_iff ⟨b, c, hbc, rfl⟩ ⟨b', c, hb'c', rfl⟩).mp hpar_bc).resolve_right
          (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right b c) (refl_right b' c))
      have hB'eq : line b c = B' := by
        rw [← hB'.line_eq hbB' hb'B' hbb']
        exact (line_eq_of_mem (refl_left b c) (hlbc ▸ refl_left b' c) hbb').symm
      exact not_mem_of_inter_eq_empty hdisjBC (hB'eq ▸ refl_right b c) hcC
    by_cases hcol : b ∈ line a c
    · have h1 : line a c = line a b := (line_eq_of_mem (refl_left a c) hcol hab).symm
      have h2 : line a c = line b c := (line_eq_of_mem hcol (refl_right a c) hbc).symm
      have hpar_a'b'_b'c' : IsParallel (line a' b') (line b' c') :=
        hAP.isParallel_trans ⟨a', b', ha'b', rfl⟩ ⟨a, c, hac, rfl⟩ ⟨b', c', hb'c', rfl⟩
          (h1 ▸ isParallel_symm hpar_ab)
          (h2 ▸ hpar_bc)
      have h3 : line a' b' = line b' c' :=
        ((hAP.isParallel_iff ⟨a', b', ha'b', rfl⟩ ⟨b', c', hb'c', rfl⟩).mp hpar_a'b'_b'c')
          |>.resolve_right (fun hemp =>
            not_mem_of_inter_eq_empty hemp (refl_right a' b') (refl_left b' c'))
      have h4 : line a' c' = line a' b' :=
        line_eq_of_mem (refl_left a' b') (h3 ▸ refl_right b' c') ha'c'
      rw [h1, h4]; exact hpar_ab
    -- Non-collinear case: build an affine base with C = line o w, line o u ∥ line a b,
    -- diag = line b c
    have hnotpar_ab_C : ¬ IsParallel (line a b) C := by
      intro hpar
      have hpar_ab_A := hAP.isParallel_trans ⟨a, b, hab, rfl⟩ hC hA hpar
        (isParallel_symm hparAC)
      have hEq : line a b = A := ((hAP.isParallel_iff ⟨a, b, hab, rfl⟩ hA).mp hpar_ab_A)
        |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left a b) haA)
      exact not_mem_of_inter_eq_empty hdisjAB (hEq ▸ refl_right a b) hbB'
    obtain ⟨w, hw_ab, hwC⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel ⟨a, b, hab, rfl⟩ hC hnotpar_ab_C).exists
    have hcw : c ≠ w := by
      intro h; subst h
      exact hcol (line_eq_of_mem (refl_left a b) hw_ab hac ▸ refl_right a b)
    have hpar_u_spec := parallelThrough_spec hAP ⟨a, b, hab, rfl⟩ c
    have hnotpar_u_B' : ¬ IsParallel (parallelThrough hAP ⟨a, b, hab, rfl⟩ c) B' := by
      intro hpar
      apply hnotpar_ab_C
      have h1 := hAP.isParallel_trans ⟨a, b, hab, rfl⟩ hpar_u_spec.1 hB'
        (isParallel_symm hpar_u_spec.2.2) hpar
      exact hAP.isParallel_trans ⟨a, b, hab, rfl⟩ hB' hC h1 hparBC
    obtain ⟨u, hu_par, huB'⟩ :=
      (hAP.existsUnique_inter_of_not_isParallel hpar_u_spec.1 hB' hnotpar_u_B').exists
    have hcu : c ≠ u := fun h => not_mem_of_inter_eq_empty hdisjBC (h ▸ huB') hcC
    have hbu : b ≠ u := by
      intro h; subst h
      have h1 := parallelThrough_unique hAP ⟨a, b, hab, rfl⟩ ⟨a, b, hab, rfl⟩
        (refl_right a b) (isParallel_refl (line a b))
      have h2 := parallelThrough_unique hAP ⟨a, b, hab, rfl⟩ hpar_u_spec.1 hu_par hpar_u_spec.2.2
      have hc_ab : c ∈ line a b := h1 ▸ h2 ▸ hpar_u_spec.2.1
      exact hcol (line_eq_of_mem (refl_left a b) hc_ab hac ▸ refl_right a b)
    have hwb : w ≠ b := fun h => not_mem_of_inter_eq_empty hdisjBC (h ▸ hbB') hwC
    have hCeq : line c w = C := hC.line_eq hcC hwC hcw
    have hline_cu : line c u = parallelThrough hAP ⟨a, b, hab, rfl⟩ c :=
      hpar_u_spec.1.line_eq hpar_u_spec.2.1 hu_par hcu
    have hwb : w ≠ b := fun h => not_mem_of_inter_eq_empty hdisjBC hbB' (h ▸ hwC)
    have hline_wb : line w b = line a b :=
      line_eq_of_mem hw_ab (refl_right a b) hwb
    have hline_ub : line u b = B' :=
      hB'.line_eq huB' hbB' hbu.symm
    have hpara : IsParallelogram u c w b := by
      refine (isParallelogram_iff_of_isKRanked_three hAP.isKRanked_three u c w b).mpr ⟨?_, ?_, ?_⟩
      · rw [line_comm u c, hline_cu, hline_wb]
        exact ((hAP.isParallel_iff hpar_u_spec.1 ⟨a, b, hab, rfl⟩).mp hpar_u_spec.2.2).resolve_left
          (fun h => hcol (by
            have hc_ab : c ∈ line a b := h ▸ hpar_u_spec.2.1
            exact line_eq_of_mem (refl_left a b) hc_ab hac ▸ refl_right a b))
      · rw [hCeq, hline_ub]
        exact Set.inter_comm C B' ▸ hdisjBC
      · exact (rank_mono (Set.subset_univ _)).trans hAP.isPlaneLiner.le
    have htri : IsTriangle u c w := hpara.isTriangle_abc
    let base : AffineBase X := ⟨u, c, w, htri⟩
    have hline_cu : line c u = parallelThrough hAP ⟨a, b, hab, rfl⟩ c :=
      hpar_u_spec.1.line_eq hpar_u_spec.2.1 hu_par hcu
    have hline_wb : line w b = line a b :=
      line_eq_of_mem hw_ab (refl_right a b) hwb
    have hline_ub : line u b = B' := hB'.line_eq huB' hbB' hbu.symm
    have hpara : IsParallelogram u c w b := by
      refine (isParallelogram_iff_of_isKRanked_three hAP.isKRanked_three u c w b).mpr ⟨?_, ?_, ?_⟩
      · rw [line_comm u c, hline_cu, hline_wb]
        exact ((hAP.isParallel_iff hpar_u_spec.1 ⟨a, b, hab, rfl⟩).mp hpar_u_spec.2.2).resolve_left
          (fun h => hcol (by
            have hc_ab : c ∈ line a b := h ▸ hpar_u_spec.2.1
            exact line_eq_of_mem (refl_left a b) hc_ab hac ▸ refl_right a b))
      · rw [hCeq, hline_ub]
        exact Set.inter_comm C B' ▸ hdisjBC
      · exact (rank_mono (Set.subset_univ _)).trans hAP.isPlaneLiner.le
    have htri : IsTriangle u c w := hpara.isTriangle_abc
    have hdiunit : base.diunit hAP = b :=
      (base.existsUnique_diunit hAP).unique (base.isParallelogram_diunit hAP) hpara
    have hdiag : base.diag hAP = line b c := by
      change line c (base.diunit hAP) = line b c
      rw [hdiunit, line_comm]
    have hpar_ab_ou : IsParallel (line a b) (line base.o base.u) := by
      change IsParallel (line a b) (line c u)
      rw [hline_cu]
      exact isParallel_symm hpar_u_spec.2.2
    have hpar_a'b'_ou : IsParallel (line a' b') (line base.o base.u) :=
      hAP.isParallel_trans ⟨a', b', ha'b', rfl⟩ ⟨a, b, hab, rfl⟩ base.isLine_horizAxis
        (isParallel_symm hpar_ab)
        hpar_ab_ou
    have hpar_bc_diag : IsParallel (line b c) (base.diag hAP) := by
      rw [hdiag]; exact isParallel_refl (line b c)
    have hpar_b'c'_diag : IsParallel (line b' c') (base.diag hAP) := by
      rw [hdiag]
      exact isParallel_symm hpar_bc
    exact hLin base A B' hA hB' hAB (hCeq.symm ▸ hAC) (hCeq.symm ▸ hBC)
      (hCeq.symm ▸ hparAC) (hCeq.symm ▸ hparBC)
      a haA a' ha'A haa' b hbB' b' hb'B' hbb' c (hCeq.symm ▸ hcC) c' (hCeq.symm ▸ hc'C) hcc'
      hpar_ab_ou hpar_a'b'_ou hpar_bc_diag hpar_b'c'_diag

/-- Theorem 32.2.4: A Playfair (affine) space `X` is Thalesian if and only if every ternar of `X`
is `plus = puls`. -/
theorem isThalesian_iff_forall_ternar_isPlusEqPuls (hPf : IsPlayfair X) :
    IsThalesian X ↔ ∀ (u o w : X) (h : IsPlayfairTriangle u o w), h.toTernar.IsPlusEqPuls := by
  constructor
  · intro hTh u o w h
    have hP : IsPlane (flatHull ({u, o, w} : Set X)) :=
      ⟨isFlat_flatHull _, (rank_flatHull _).trans h.isTriangle⟩
    have hThP : IsThalesian (flatHull ({u, o, w} : Set X)) :=
      (isThalesian_iff_forall_threeLong_plane_of_isProclus (isProclus_of_isPlayfair hPf)).mp hTh
        (flatHull ({u, o, w} : Set X)) hP h.isAffinePlane.isLong_three
    have hLin := (isThalesian_iff_forall_affineBase_isLinear h.isAffinePlane).mp hThP h.toAffineBase
    have hTLin := (h.toAffineBase.isLinear_iff_ternar_isLinear h.isAffinePlane).mp hLin
    have h4 := (h.toTernar.isLinear_tfae.out 1 4).mp hTLin
    exact h4.1
  · intro hPP
    by_cases hrk : rank (Set.univ : Set X) = 3
    · have hAP : IsAffinePlane X := ⟨hPf, hrk⟩
      intro P A B' C _hP hA hB' hC _hAP' _hB'P _hCP hdisjAB hdisjAC hdisjBC
        a haA a' ha'A b hbB' b' hb'B' c hcC c' hc'C hab_disj hbc_disj
      have hAB : A ≠ B' := by
        intro h; subst h
        obtain ⟨x, hx, _⟩ := hA.exists_two_ne
        exact not_mem_of_inter_eq_empty hdisjAB hx hx
      have hAC : A ≠ C := by
        intro h; subst h
        obtain ⟨x, hx, _⟩ := hA.exists_two_ne
        exact not_mem_of_inter_eq_empty hdisjAC hx hx
      have hBC : B' ≠ C := by
        intro h; subst h
        obtain ⟨x, hx, _⟩ := hB'.exists_two_ne
        exact not_mem_of_inter_eq_empty hdisjBC hx hx
      have hab : a ≠ b := fun h => not_mem_of_inter_eq_empty hdisjAB haA (h ▸ hbB')
      have hbc : b ≠ c := fun h => not_mem_of_inter_eq_empty hdisjBC hbB' (h ▸ hcC)
      have hac : a ≠ c := fun h => not_mem_of_inter_eq_empty hdisjAC haA (h ▸ hcC)
      have ha'b' : a' ≠ b' := fun h => not_mem_of_inter_eq_empty hdisjAB ha'A (h ▸ hb'B')
      have hb'c' : b' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjBC hb'B' (h ▸ hc'C)
      have ha'c' : a' ≠ c' := fun h => not_mem_of_inter_eq_empty hdisjAC ha'A (h ▸ hc'C)
      have hparAB : IsParallel A B' := (hAP.isParallel_iff hA hB').mpr (Or.inr hdisjAB)
      have hparAC : IsParallel A C := (hAP.isParallel_iff hA hC).mpr (Or.inr hdisjAC)
      have hparBC : IsParallel B' C := (hAP.isParallel_iff hB' hC).mpr (Or.inr hdisjBC)
      have hpar_ab : IsParallel (line a b) (line a' b') :=
        (hAP.isParallel_iff ⟨a, b, hab, rfl⟩ ⟨a', b', ha'b', rfl⟩).mpr (Or.inr hab_disj)
      have hpar_bc : IsParallel (line b c) (line b' c') :=
        (hAP.isParallel_iff ⟨b, c, hbc, rfl⟩ ⟨b', c', hb'c', rfl⟩).mpr (Or.inr hbc_disj)
      have haa' : a ≠ a' := fun h =>
        not_mem_of_inter_eq_empty hab_disj (refl_left a b) (h ▸ refl_left a' b')
      by_cases hcol1 : b ∈ line a c
      · have h1 : line a c = line a b := (line_eq_of_mem (refl_left a c) hcol1 hab).symm
        have h2 : line a c = line b c := (line_eq_of_mem hcol1 (refl_right a c) hbc).symm
        have hpar_a'b'_b'c' : IsParallel (line a' b') (line b' c') :=
          hAP.isParallel_trans ⟨a', b', ha'b', rfl⟩ ⟨a, c, hac, rfl⟩ ⟨b', c', hb'c', rfl⟩
            (h1 ▸ isParallel_symm hpar_ab)
            (h2 ▸ hpar_bc)
        have h3 : line a' b' = line b' c' :=
          ((hAP.isParallel_iff ⟨a', b', ha'b', rfl⟩ ⟨b', c', hb'c', rfl⟩).mp hpar_a'b'_b'c')
            |>.resolve_right (fun hemp =>
              not_mem_of_inter_eq_empty hemp (refl_right a' b') (refl_left b' c'))
        have h4 : line a' c' = line a' b' :=
          line_eq_of_mem (refl_left a' b') (h3 ▸ refl_right b' c') ha'c'
        rw [h1, h4]; exact hab_disj
      -- Non-collinear case: build affine base u, o=a, w with diag = line a c and horiz ∥ line b c
      have hnotpar_ac_B' : ¬ IsParallel (line a c) B' := by
        intro hpar
        have hpar_ac_A := hAP.isParallel_trans ⟨a, c, hac, rfl⟩ hB' hA hpar
          (isParallel_symm hparAB)
        have hEq : line a c = A := ((hAP.isParallel_iff ⟨a, c, hac, rfl⟩ hA).mp hpar_ac_A)
          |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left a c) haA)
        exact not_mem_of_inter_eq_empty hdisjAC (hEq ▸ refl_right a c) hcC
      obtain ⟨e, he_ac, heB'⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel ⟨a, c, hac, rfl⟩ hB' hnotpar_ac_B').exists
      have hnotpar_bc_A : ¬ IsParallel (line b c) A := by
        intro hpar
        have hpar_bc_B' := hAP.isParallel_trans ⟨b, c, hbc, rfl⟩ hA hB' hpar hparAB
        have hEq : line b c = B' := ((hAP.isParallel_iff ⟨b, c, hbc, rfl⟩ hB').mp hpar_bc_B')
          |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left b c) hbB')
        exact not_mem_of_inter_eq_empty hdisjBC (hEq ▸ refl_right b c) hcC
      have hnotpar_bc_B' : ¬ IsParallel (line b c) B' := by
        intro hpar
        have hEq : line b c = B' := ((hAP.isParallel_iff ⟨b, c, hbc, rfl⟩ hB').mp hpar)
          |>.resolve_right (fun hemp => not_mem_of_inter_eq_empty hemp (refl_left b c) hbB')
        exact not_mem_of_inter_eq_empty hdisjBC (hEq ▸ refl_right b c) hcC
      have hpar_ou := parallelThrough_spec hAP ⟨b, c, hbc, rfl⟩ a
      have hnotpar_ou_B' : ¬ IsParallel (parallelThrough hAP ⟨b, c, hbc, rfl⟩ a) B' := by
        intro hpar
        exact hnotpar_bc_B' (hAP.isParallel_trans ⟨b, c, hbc, rfl⟩ hpar_ou.1 hB'
          (isParallel_symm hpar_ou.2.2) hpar)
      obtain ⟨u, hu_ou, huB'⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hpar_ou.1 hB' hnotpar_ou_B').exists
      have hpar_we := parallelThrough_spec hAP ⟨b, c, hbc, rfl⟩ e
      have hnotpar_we_A : ¬ IsParallel (parallelThrough hAP ⟨b, c, hbc, rfl⟩ e) A := by
        intro hpar
        exact hnotpar_bc_A (hAP.isParallel_trans ⟨b, c, hbc, rfl⟩ hpar_we.1 hA
          (isParallel_symm hpar_we.2.2) hpar)
      obtain ⟨w, hw_we, hwA⟩ :=
        (hAP.existsUnique_inter_of_not_isParallel hpar_we.1 hA hnotpar_we_A).exists
      have hau : a ≠ u := fun h => not_mem_of_inter_eq_empty hdisjAB haA (h ▸ huB')
      have hae : a ≠ e := fun h => not_mem_of_inter_eq_empty hdisjAB haA (h ▸ heB')
      have hwe : w ≠ e := fun h => not_mem_of_inter_eq_empty hdisjAB hwA (h ▸ heB')
      have hue : u ≠ e := by
        intro h; subst h
        have hEq : parallelThrough hAP ⟨b, c, hbc, rfl⟩ a = line a c :=
          (hpar_ou.1.line_eq hpar_ou.2.1 hu_ou hau).symm.trans
            (line_eq_of_mem (refl_left a c) he_ac hae)
        have hpar_ac_bc : IsParallel (line a c) (line b c) := hEq ▸ hpar_ou.2.2
        have hEq2 : line a c = line b c :=
          ((hAP.isParallel_iff ⟨a, c, hac, rfl⟩ ⟨b, c, hbc, rfl⟩).mp hpar_ac_bc).resolve_right
            (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right a c) (refl_right b c))
        exact hcol1 (hEq2 ▸ refl_left b c)
      have haw : a ≠ w := by
        intro h; subst h
        have hEq : parallelThrough hAP ⟨b, c, hbc, rfl⟩ e =
          parallelThrough hAP ⟨b, c, hbc, rfl⟩ a :=
          parallelThrough_unique hAP ⟨b, c, hbc, rfl⟩ hpar_we.1 hw_we hpar_we.2.2
        have he_ou : e ∈ parallelThrough hAP ⟨b, c, hbc, rfl⟩ a := hEq ▸ hpar_we.2.1
        have hEq2 : parallelThrough hAP ⟨b, c, hbc, rfl⟩ a = line a c :=
          (hpar_ou.1.line_eq hpar_ou.2.1 he_ou hae).symm.trans
            (line_eq_of_mem (refl_left a c) he_ac hae)
        have hpar_ac_bc : IsParallel (line a c) (line b c) := hEq2 ▸ hpar_ou.2.2
        have hEq3 : line a c = line b c :=
          ((hAP.isParallel_iff ⟨a, c, hac, rfl⟩ ⟨b, c, hbc, rfl⟩).mp hpar_ac_bc).resolve_right
            (fun hemp => not_mem_of_inter_eq_empty hemp (refl_right a c) (refl_right b c))
        exact hcol1 (hEq3 ▸ refl_left b c)
      have hAeq : line a w = A := hA.line_eq haA hwA haw
      have hB'eq : line u e = B' := hB'.line_eq huB' heB' hue
      have htri : IsTriangle u a w := by
        have h := (isPlane_flatHull_insert ⟨a, w, haw, rfl⟩ fun hu_aw =>
          not_mem_of_inter_eq_empty hdisjAB (hAeq ▸ hu_aw) huB').2
        rwa [← flatHull_pair a w, flatHull_insert_flatHull, rank_flatHull] at h
      let base : AffineBase X := ⟨u, a, w, htri⟩
      have hline_au : line a u = parallelThrough hAP ⟨b, c, hbc, rfl⟩ a :=
        hpar_ou.1.line_eq hpar_ou.2.1 hu_ou hau
      have hline_we : line w e = parallelThrough hAP ⟨b, c, hbc, rfl⟩ e :=
        hpar_we.1.line_eq hw_we hpar_we.2.1 hwe
      have hpara : IsParallelogram u a w e := by
        refine (isParallelogram_iff_of_isKRanked_three hAP.isKRanked_three u a w e).mpr ⟨?_, ?_, ?_⟩
        · rw [line_comm u a, hline_au, hline_we]
          have hpar := hAP.isParallel_trans hpar_ou.1 ⟨b, c, hbc, rfl⟩ hpar_we.1 hpar_ou.2.2
            (isParallel_symm hpar_we.2.2)
          exact ((hAP.isParallel_iff hpar_ou.1 hpar_we.1).mp hpar).resolve_left (fun h =>
            hnotpar_bc_A (by
              have hw_ou : w ∈ parallelThrough hAP ⟨b, c, hbc, rfl⟩ a := h ▸ hw_we
              have hEq : line a w = parallelThrough hAP ⟨b, c, hbc, rfl⟩ a :=
                hpar_ou.1.line_eq hpar_ou.2.1 hw_ou haw
              exact isParallel_symm (hAeq ▸ hEq ▸ hpar_ou.2.2)))
        · rw [hAeq, hB'eq]; exact hdisjAB
        · exact (rank_mono (Set.subset_univ _)).trans hAP.isPlaneLiner.le
      have htri : IsTriangle u a w := hpara.isTriangle_abc
      have hdiunit : base.diunit hAP = e :=
        (base.existsUnique_diunit hAP).unique (base.isParallelogram_diunit hAP) hpara
      have hdiag : base.diag hAP = line a c := by
        change line a (base.diunit hAP) = line a c
        rw [hdiunit]; exact line_eq_of_mem (refl_left a c) he_ac hae
      -- Transfer plus=puls from flatHull {u, a, w} = Set.univ to base.toTernar hAP
      have hM_pp : (base.toTernar hAP).IsPlusEqPuls := by
        have hPFT : IsPlayfairTriangle u a w := isPlayfairTriangle_of_isPlayfair hPf htri
        have hFH : flatHull ({u, a, w} : Set X) = Set.univ := by
          have hP : IsPlane (Set.univ : Set X) := ⟨isFlat_univ, hrk⟩
          exact (plane_eq_flatHull_triple hAP.isKRanked_three hP
            (Set.mem_univ u) (Set.mem_univ a) hau.symm (Set.mem_univ w)
            (fun hw => not_mem_of_inter_eq_empty hdisjAB
              (hAeq ▸ mem_line_left_of_mem hw haw) huB')).symm
        let eqv : LinerEquiv (flatHull ({u, a, w} : Set X)) X :=
          { toEquiv := ⟨Subtype.val, fun x => ⟨x, hFH ▸ Set.mem_univ x⟩,
              fun _ => rfl, fun _ => rfl⟩
            map_L_iff := Iff.rfl }
        let bEqv : BasedAffinePlaneEquiv hPFT.toAffineBase base :=
          { toLinerEquiv := eqv
            map_u := rfl
            map_o := rfl
            map_w := rfl }
        let tEqv := bEqv.toTernarEquiv hPFT.isAffinePlane hAP
        have hpp0 := hPP u a w hPFT
        intro x y
        have hx := tEqv.symm x
        have hy := tEqv.symm y
        have h1 : tEqv.toFun ((AffineBase.toTernar _ hPFT.toAffineBase).T
              (tEqv.toEquiv.symm x) (AffineBase.toTernar _ hPFT.toAffineBase).one
              (tEqv.toEquiv.symm y)) =
            tEqv.toFun ((AffineBase.toTernar _ hPFT.toAffineBase).T
              (AffineBase.toTernar _ hPFT.toAffineBase).one (tEqv.toEquiv.symm x)
              (tEqv.toEquiv.symm y)) :=
          congrArg tEqv.toFun (hpp0 (tEqv.toEquiv.symm x) (tEqv.toEquiv.symm y))
        rw [tEqv.map_T, tEqv.map_T] at h1
        simpa only [Ternar.plus, Ternar.puls, Equiv.toFun_as_coe,
          tEqv.map_one, Equiv.apply_symm_apply] using h1
      -- Coordinate calculation for c', a', b, b', c
      set M := base.toTernar hAP
      set cD : base.diag hAP := ⟨c, hdiag.symm ▸ refl_right a c⟩
      set yD : base.diag hAP := base.coordY hAP a'
      have ha'x : base.coordX hAP a' = M.zero :=
        (base.mem_vertAxis_iff hAP a').mp (hAeq.symm ▸ ha'A)
      have hbx : base.coordX hAP b = M.one := by
        have h1 : b ∈ base.vertLine hAP e := by
          have := parallelThrough_unique hAP base.isLine_vertAxis hB' heB'
            (hAeq.symm ▸ isParallel_symm hparAB)
          change b ∈ parallelThrough hAP base.isLine_vertAxis e
          exact this ▸ hbB'
        have h2 : base.vertLine hAP e = base.vertLine hAP (base.eDiag hAP).1 := by
          congr 1; exact hdiunit.symm
        rw [h2, base.vertLine_eq_setOf_fst hAP] at h1
        exact h1
      have hb'x : base.coordX hAP b' = M.one := by
        have h1 : b' ∈ base.vertLine hAP e := by
          have := parallelThrough_unique hAP base.isLine_vertAxis hB' heB'
            (hAeq.symm ▸ isParallel_symm hparAB)
          change b' ∈ parallelThrough hAP base.isLine_vertAxis e
          exact this ▸ hb'B'
        have h2 : base.vertLine hAP e = base.vertLine hAP (base.eDiag hAP).1 := by
          congr 1; exact hdiunit.symm
        rw [h2, base.vertLine_eq_setOf_fst hAP] at h1
        exact h1
      have hby : base.coordY hAP b = cD := by
        have hpar_bc_ou : IsParallel (line b c) (line base.o base.u) := by
          change IsParallel (line b c) (line a u)
          rw [hline_au]
          exact isParallel_symm hpar_ou.2.2
        have hcy : base.coordY hAP c = cD := by
          have h := base.coordChart_diag hAP cD
          exact congrArg Prod.snd h
        exact (base.coordY_eq_of_isParallel_horizAxis hAP hbc hpar_bc_ou).trans hcy
      have hcx : base.coordX hAP c = cD := congrArg Prod.fst (base.coordChart_diag hAP cD)
      have hc'x : base.coordX hAP c' = cD := by
        have hC_eq : C = base.vertLine hAP c :=
          parallelThrough_unique hAP base.isLine_vertAxis hC hcC
            (hAeq.symm ▸ isParallel_symm hparAC)
        have hc'_v : c' ∈ base.vertLine hAP cD.1 := hC_eq ▸ hc'C
        rwa [base.vertLine_eq_setOf_fst hAP] at hc'_v
      have hline_ab : line a b = base.slopeLine hAP cD := by
        have hb_eq : b = (base.coordChart hAP).symm (M.one, cD) := by
          apply (base.coordChart hAP).injective
          rw [(base.coordChart hAP).apply_symm_apply]
          exact Prod.ext hbx hby
        rw [AffineBase.slopeLine, hb_eq]; rfl
      have hline_a'b' : line a' b' = base.affineLine hAP cD yD := by
        have ha'_eq : a' = (base.coordChart hAP).symm (M.zero, yD) := by
          apply (base.coordChart hAP).injective
          rw [(base.coordChart hAP).apply_symm_apply]
          exact Prod.ext ha'x rfl
        have hpar' : IsParallel (line a' b') (base.slopeLine hAP cD) := by
          rw [← hline_ab]
          exact isParallel_symm hpar_ab
        exact parallelThrough_unique hAP (base.isLine_slopeLine hAP cD)
          ⟨a', b', ha'b', rfl⟩ (ha'_eq ▸ refl_left a' b') hpar'
      have hb'y : base.coordY hAP b' = M.puls cD yD := by
        have hb'_mem : b' ∈ base.affineLine hAP cD yD := hline_a'b' ▸ refl_right a' b'
        rw [base.mem_affineLine_iff hAP, hb'x] at hb'_mem
        exact hb'_mem
      have hc'y : base.coordY hAP c' = M.puls cD yD := by
        have hpar_b'c'_ou : IsParallel (line b' c') (line base.o base.u) := by
          change IsParallel (line b' c') (line a u)
          rw [hline_au]
          exact hAP.isParallel_trans ⟨b', c', hb'c', rfl⟩ ⟨b, c, hbc, rfl⟩ hpar_ou.1
            (isParallel_symm hpar_bc) (isParallel_symm hpar_ou.2.2)
        exact (base.coordY_eq_of_isParallel_horizAxis hAP hb'c' hpar_b'c'_ou).symm.trans hb'y
      have hc'_aff : c' ∈ base.affineLine hAP M.one yD := by
        rw [base.mem_affineLine_iff hAP, hc'x, hc'y, ← hM_pp cD yD]; rfl
      have ha'_aff : a' ∈ base.affineLine hAP M.one yD := by
        rw [base.mem_affineLine_iff hAP, ha'x]
        exact (M.t1_zero_left M.one yD).symm
      have hline_a'c' : line a' c' = base.affineLine hAP M.one yD :=
        (base.affineLine_spec hAP M.one yD).1.line_eq ha'_aff hc'_aff ha'c'
      have hpar_a'c'_ac : IsParallel (line a' c') (line a c) := by
        rw [hline_a'c']
        conv_rhs => rw [← hdiag, ← base.slopeLine_e hAP]
        exact (base.affineLine_spec hAP M.one yD).2.2
      exact ((hAP.isParallel_iff ⟨a, c, hac, rfl⟩ ⟨a', c', ha'c', rfl⟩).mp
        (isParallel_symm hpar_a'c'_ac)).resolve_left
        (fun hEq =>
          have ha'_ac : a' ∈ line a c := hEq ▸ refl_left a' c'
          have hA_eq : line a c = A :=
            (line_eq_of_mem (refl_left a c) ha'_ac haa').symm.trans (hA.line_eq haA ha'A haa')
          not_mem_of_inter_eq_empty hdisjAC (hA_eq ▸ refl_right a c) hcC)
    · have hAff : IsAffine X :=
        isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPf)
      exact isThalesian_of_isDesarguesian_isProclus
        (isDesarguesian_of_isAffine_rank_ne_three hAff hrk)
        (isProclus_of_isPlayfair hPf)

end Liner
