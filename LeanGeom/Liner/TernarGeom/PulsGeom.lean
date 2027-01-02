import LeanGeom.Liner.Ternar
import LeanGeom.Liner.Loops

/-!
# Geometry of the Puls Operation (Chapter 35, §35.3)

Geometric characterizations of algebraic properties of the puls loop `(Δ, ♡)` of the ternar of
a based affine plane `(X, B)` (Propositions 35.3.1–35.3.5, Lemma 35.3.6, Proposition 35.3.7,
and Corollary 35.3.8).
-/

namespace Liner

section PulsGeom

variable {X : Type u} [Liner X]

/-- Shorthand for the point with coordinates `(x, y)` in a based affine plane `(X, B)`. -/
private noncomputable abbrev pt (hAP : IsAffinePlane X) (B : AffineBase X)
    (x y : B.diag hAP) : X :=
  (B.coordChart hAP).symm (x, y)

private lemma pt_inj (hAP : IsAffinePlane X) (B : AffineBase X)
    {x₁ y₁ x₂ y₂ : B.diag hAP} (h : pt hAP B x₁ y₁ = pt hAP B x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  Prod.mk.inj ((B.coordChart hAP).symm.injective h)

private lemma pt_o_ne_e (hAP : IsAffinePlane X) (B : AffineBase X) (b c : B.diag hAP) :
    pt hAP B (B.oDiag hAP) b ≠ pt hAP B (B.eDiag hAP) c :=
  fun h => B.oDiag_ne_eDiag hAP (pt_inj hAP B h).1

private lemma isLine_pt_oe (hAP : IsAffinePlane X) (B : AffineBase X) (b c : B.diag hAP) :
    IsLine (line (pt hAP B (B.oDiag hAP) b) (pt hAP B (B.eDiag hAP) c)) :=
  ⟨_, _, pt_o_ne_e hAP B b c, rfl⟩

private lemma pt_oo (hAP : IsAffinePlane X) (B : AffineBase X) :
    pt hAP B (B.oDiag hAP) (B.oDiag hAP) = B.o := by
  rw [pt, ← B.coordChart_o hAP, Equiv.symm_apply_apply]

/-- Geometric characterization of `♡`:
`a ♡ b = c ↔ line (pt o o) (pt e a) ∥ line (pt o b) (pt e c)`. -/
lemma puls_eq_iff_isParallel (hAP : IsAffinePlane X) (B : AffineBase X)
    (a b c : B.diag hAP) :
    (B.toTernar hAP).puls a b = c ↔
      IsParallel
        (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) a))
        (line (pt hAP B (B.oDiag hAP) b) (pt hAP B (B.eDiag hAP) c)) := by
  have hslope : line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) a) =
      B.slopeLine hAP a := by
    rw [pt_oo]; rfl
  rw [hslope]
  have haff := B.affineLine_spec hAP a b
  have hL : IsLine (line (pt hAP B (B.oDiag hAP) b) (pt hAP B (B.eDiag hAP) c)) :=
    isLine_pt_oe hAP B b c
  constructor
  · intro h
    have hmem : pt hAP B (B.eDiag hAP) c ∈ B.affineLine hAP a b :=
      (B.fromCoord_mem_affineLine_iff hAP (B.eDiag hAP) a b c).mpr h.symm
    have heq : line (pt hAP B (B.oDiag hAP) b) (pt hAP B (B.eDiag hAP) c) =
        B.affineLine hAP a b :=
      haff.1.line_eq haff.2.1 hmem (pt_o_ne_e hAP B b c)
    rw [heq]
    exact isParallel_symm haff.2.2
  · intro hpar
    have hpar_eq : line (pt hAP B (B.oDiag hAP) b) (pt hAP B (B.eDiag hAP) c) =
        B.affineLine hAP a b := by
      have h1 := parallelThrough_unique hAP (B.isLine_slopeLine hAP a) hL
        (refl_left _ _) (isParallel_symm hpar)
      have h2 := parallelThrough_unique hAP (B.isLine_slopeLine hAP a) haff.1
        haff.2.1 haff.2.2
      exact h1.trans h2.symm
    have hmem : pt hAP B (B.eDiag hAP) c ∈ B.affineLine hAP a b :=
      hpar_eq ▸ refl_right _ _
    exact ((B.fromCoord_mem_affineLine_iff hAP (B.eDiag hAP) a b c).mp hmem).symm

/-- **Proposition 35.3.1**: Geometric characterization of invertibility of `(Δ, ♡)`. -/
theorem puls_isInvertible_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsInvertibleOp (B.toTernar hAP).puls (B.oDiag hAP),
      ∀ x y : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) y) (pt hAP B (B.eDiag hAP) (B.oDiag hAP))) ↔
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) y))
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) (B.oDiag hAP))),
      ∀ x y : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) y) (pt hAP B (B.eDiag hAP) (B.oDiag hAP))) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) y))
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) (B.oDiag hAP)))
    ] := by
  have hloop : IsLoop (B.toTernar hAP).puls (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.2.1
  tfae_have 1 → 3 := by
    intro hinv x y hpar
    have hxy : (B.toTernar hAP).puls x y = B.oDiag hAP :=
      (puls_eq_iff_isParallel hAP B x y (B.oDiag hAP)).mpr hpar
    obtain ⟨z, hxz, hzx⟩ := hinv x
    have hzy : z = y := (hloop.2.2 x (B.oDiag hAP)).unique hxz hxy
    subst hzy
    exact (puls_eq_iff_isParallel hAP B z x (B.oDiag hAP)).mp hzx
  tfae_have 3 → 2 := fun h3 x y => ⟨h3 x y, h3 y x⟩
  tfae_have 2 → 3 := fun h2 x y => (h2 x y).mp
  tfae_have 3 → 1 := by
    intro h3 x
    obtain ⟨y, hxy, _⟩ := hloop.2.2 x (B.oDiag hAP)
    have hpar := (puls_eq_iff_isParallel hAP B x y (B.oDiag hAP)).mp hxy
    have hyx := (puls_eq_iff_isParallel hAP B y x (B.oDiag hAP)).mpr (h3 x y hpar)
    exact ⟨y, hxy, hyx⟩
  tfae_finish

/-- **Proposition 35.3.2**: Geometric characterization of left-inversivity of `(Δ, ♡)`. -/
theorem puls_isLeftInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsLeftInversiveOp (B.toTernar hAP).puls,
      ∀ x z s : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) z) (pt hAP B (B.eDiag hAP) s)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) (B.oDiag hAP)))
          (line (pt hAP B (B.oDiag hAP) s) (pt hAP B (B.eDiag hAP) z))
    ] := by
  have hloop : IsLoop (B.toTernar hAP).puls (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.2.1
  tfae_have 1 → 2 := by
    intro hli x z s hpar
    have hxz : (B.toTernar hAP).puls x z = s :=
      (puls_eq_iff_isParallel hAP B x z s).mpr hpar
    obtain ⟨y, hy⟩ := hli x
    have hyx : (B.toTernar hAP).puls y x = B.oDiag hAP := by
      have h0 := hy (B.oDiag hAP)
      rw [(hloop.1 x).2] at h0
      exact h0
    have hys : (B.toTernar hAP).puls y s = z := by
      rw [← hxz]
      exact hy z
    have h1 := (puls_eq_iff_isParallel hAP B y x (B.oDiag hAP)).mp hyx
    have h2 := (puls_eq_iff_isParallel hAP B y s z).mp hys
    exact hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) (isParallel_symm h1) h2
  tfae_have 2 → 1 := by
    intro h2 x
    obtain ⟨y, hyx, _⟩ := hloop.2.1 x (B.oDiag hAP)
    refine ⟨y, fun z => ?_⟩
    set s := (B.toTernar hAP).puls x z
    have h1 := (puls_eq_iff_isParallel hAP B y x (B.oDiag hAP)).mp hyx
    have h2' := h2 x z s ((puls_eq_iff_isParallel hAP B x z s).mp rfl)
    have h3 := hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) h1 h2'
    exact (puls_eq_iff_isParallel hAP B y s z).mpr h3
  tfae_finish

/-- **Proposition 35.3.3**: Geometric characterization of right-inversivity of `(Δ, ♡)`. -/
theorem puls_isRightInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsRightInversiveOp (B.toTernar hAP).puls,
      ∀ x y z s : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) y) (pt hAP B (B.eDiag hAP) (B.oDiag hAP))) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) z))
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) s)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) s))
          (line (pt hAP B (B.oDiag hAP) y) (pt hAP B (B.eDiag hAP) z))
    ] := by
  have hloop : IsLoop (B.toTernar hAP).puls (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.2.1
  tfae_have 1 → 2 := by
    intro hri x y z s h1 h2
    have hxy : (B.toTernar hAP).puls x y = B.oDiag hAP :=
      (puls_eq_iff_isParallel hAP B x y (B.oDiag hAP)).mpr h1
    have hzx : (B.toTernar hAP).puls z x = s :=
      (puls_eq_iff_isParallel hAP B z x s).mpr h2
    obtain ⟨y', hy'⟩ := hri x
    have hxy' : (B.toTernar hAP).puls x y' = B.oDiag hAP := by
      have h0 := hy' (B.oDiag hAP)
      rw [(hloop.1 x).1] at h0
      exact h0
    have hyy' : y' = y := (hloop.2.2 x (B.oDiag hAP)).unique hxy' hxy
    subst hyy'
    have hsy : (B.toTernar hAP).puls s y' = z := by
      rw [← hzx]
      exact hy' z
    exact (puls_eq_iff_isParallel hAP B s y' z).mp hsy
  tfae_have 2 → 1 := by
    intro h2 x
    obtain ⟨y, hxy, _⟩ := hloop.2.2 x (B.oDiag hAP)
    refine ⟨y, fun z => ?_⟩
    set s := (B.toTernar hAP).puls z x
    have h1 := (puls_eq_iff_isParallel hAP B x y (B.oDiag hAP)).mp hxy
    have h2' := (puls_eq_iff_isParallel hAP B z x s).mp rfl
    exact (puls_eq_iff_isParallel hAP B s y z).mpr (h2 x y z s h1 h2')
  tfae_finish

/-- **Proposition 35.3.4**: Geometric characterization of associativity of `(Δ, ♡)`. -/
theorem puls_isAssoc_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsAssocOp (B.toTernar hAP).puls,
      ∀ x y a b c : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) y))
          (line (pt hAP B (B.oDiag hAP) a) (pt hAP B (B.eDiag hAP) b)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) c) (pt hAP B (B.eDiag hAP) a)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) y))
          (line (pt hAP B (B.oDiag hAP) c) (pt hAP B (B.eDiag hAP) b)),
      ∀ a b c α β γ : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) a) (pt hAP B (B.eDiag hAP) b))
          (line (pt hAP B (B.oDiag hAP) α) (pt hAP B (B.eDiag hAP) β)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) c) (pt hAP B (B.eDiag hAP) a))
          (line (pt hAP B (B.oDiag hAP) γ) (pt hAP B (B.eDiag hAP) α)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) c) (pt hAP B (B.eDiag hAP) b))
          (line (pt hAP B (B.oDiag hAP) γ) (pt hAP B (B.eDiag hAP) β))
    ] := by
  have hloop : IsLoop (B.toTernar hAP).puls (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.2.1
  tfae_have 1 → 2 := by
    intro hassoc x y a b c h1 h2
    obtain ⟨z, hzx, _⟩ := hloop.2.1 x y
    have hzx_par := (puls_eq_iff_isParallel hAP B z x y).mp hzx
    have hza : (B.toTernar hAP).puls z a = b :=
      (puls_eq_iff_isParallel hAP B z a b).mpr
        (hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
          (isLine_pt_oe hAP B _ _) hzx_par h1)
    have hxc : (B.toTernar hAP).puls x c = a :=
      (puls_eq_iff_isParallel hAP B x c a).mpr h2
    have hyc : (B.toTernar hAP).puls y c = b := by
      rw [← hzx, hassoc z x c, hxc, hza]
    exact (puls_eq_iff_isParallel hAP B y c b).mp hyc
  tfae_have 2 → 1 := by
    intro h2 z x c
    set a := (B.toTernar hAP).puls x c
    set y := (B.toTernar hAP).puls z x
    set b := (B.toTernar hAP).puls z a
    have hxc := (puls_eq_iff_isParallel hAP B x c a).mp rfl
    have hzx := (puls_eq_iff_isParallel hAP B z x y).mp rfl
    have hza := (puls_eq_iff_isParallel hAP B z a b).mp rfl
    have hpar := hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) (isParallel_symm hzx) hza
    exact (puls_eq_iff_isParallel hAP B y c b).mpr (h2 x y a b c hpar hxc)
  tfae_have 2 → 3 := by
    intro h2 a b c α β γ h1 h2'
    obtain ⟨x, hx, _⟩ := hloop.2.1 c a
    have hox_ca := (puls_eq_iff_isParallel hAP B x c a).mp hx
    have hox_γα := hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) hox_ca h2'
    obtain ⟨z, hz, _⟩ := hloop.2.1 a b
    set y := (B.toTernar hAP).puls z x
    have hzx := (puls_eq_iff_isParallel hAP B z x y).mp rfl
    have hza := (puls_eq_iff_isParallel hAP B z a b).mp hz
    have hxy_ab := hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) (isParallel_symm hzx) hza
    have hxy_αβ := hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) hxy_ab h1
    have hres1 := h2 x y a b c hxy_ab hox_ca
    have hres2 := h2 x y α β γ hxy_αβ hox_γα
    exact hAP.isParallel_trans (isLine_pt_oe hAP B _ _) (isLine_pt_oe hAP B _ _)
      (isLine_pt_oe hAP B _ _) (isParallel_symm hres1) hres2
  tfae_have 3 → 2 := fun h3 x y a b c h1 h2 =>
    isParallel_symm (h3 a b c x y (B.oDiag hAP) (isParallel_symm h1) (isParallel_symm h2))
  tfae_finish

/-- **Proposition 35.3.5**: Geometric characterization of commutativity of `(Δ, ♡)`. -/
theorem puls_isComm_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsCommOp (B.toTernar hAP).puls,
      ∀ x y z : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) y) (pt hAP B (B.eDiag hAP) z)) →
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) y))
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) z))
    ] := by
  tfae_have 1 → 2 := by
    intro hcomm x y z hpar
    have hxy := (puls_eq_iff_isParallel hAP B x y z).mpr hpar
    rw [hcomm x y] at hxy
    exact (puls_eq_iff_isParallel hAP B y x z).mp hxy
  tfae_have 2 → 1 := by
    intro h2 x y
    set z := (B.toTernar hAP).puls x y
    have hpar := h2 x y z ((puls_eq_iff_isParallel hAP B x y z).mp rfl)
    exact ((puls_eq_iff_isParallel hAP B y x z).mpr hpar).symm
  tfae_finish

/-- **Lemma 35.3.6**: `x ♡ x = o ↔ line (pt o o) (pt e x) ∥ line (pt o x) (pt e o)`. -/
lemma puls_self_eq_zero_iff (hAP : IsAffinePlane X) (B : AffineBase X) (x : B.diag hAP) :
    (B.toTernar hAP).puls x x = B.oDiag hAP ↔
      IsParallel
        (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
        (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) (B.oDiag hAP))) :=
  puls_eq_iff_isParallel hAP B x x (B.oDiag hAP)

/-- **Proposition 35.3.7**: Geometric characterization of Boolean `(Δ, ♡)`. -/
theorem puls_isBoolean_iff (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsBooleanOp (B.toTernar hAP).puls (B.oDiag hAP) ↔
      ∀ x : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) x))
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B (B.eDiag hAP) (B.oDiag hAP))) :=
  forall_congr' (fun x => puls_self_eq_zero_iff hAP B x)

/-- **Corollary 35.3.8**: An affine plane of even order with invertible puls loop contains a
Boolean parallelogram. -/
theorem exists_booleanParallelogram_of_even_order_puls_invertible [Finite X]
    (hAP : IsAffinePlane X) (B : AffineBase X)
    (heven : Even (Nat.card (B.diag hAP)))
    (hinv : IsInvertibleOp (B.toTernar hAP).puls (B.oDiag hAP)) :
    (∃ a : B.diag hAP, a ≠ B.oDiag hAP ∧ (B.toTernar hAP).puls a a = B.oDiag hAP) ∧
      ∃ p q r s : X, IsBooleanParallelogram p q r s := by
  have hloop : IsLoop (B.toTernar hAP).puls (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.2.1
  have hL : IsLoopOp (B.toTernar hAP).puls (B.oDiag hAP) :=
    ⟨by simp [IsUnitalOp, hloop.1], fun a b => ⟨hloop.2.2 a b, hloop.2.1 a b⟩⟩
  obtain ⟨a, ha0, haa⟩ := exists_hasOrderTwo_of_even_card hL hinv heven
  refine ⟨⟨a, ha0, haa⟩,
    pt hAP B (B.oDiag hAP) a, pt hAP B (B.oDiag hAP) (B.oDiag hAP),
    pt hAP B (B.eDiag hAP) (B.oDiag hAP), pt hAP B (B.eDiag hAP) a, ?_⟩
  have hpar_diag : IsParallel
      (line (pt hAP B (B.oDiag hAP) a) (pt hAP B (B.eDiag hAP) (B.oDiag hAP)))
      (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) a)) :=
    isParallel_symm ((puls_self_eq_zero_iff hAP B a).mp haa)
  have hline_v1 : line (pt hAP B (B.oDiag hAP) a) (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) =
      line B.o B.w := by
    have hsp := B.vertLine_spec hAP B.o
    have hvo : B.vertLine hAP B.o = line B.o B.w :=
      parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
    rw [← hvo]
    exact hsp.1.line_eq (B.fromCoord_spec hAP (B.oDiag hAP, a)).1
      (pt_oo hAP B ▸ hsp.2.1) (fun h => ha0 (pt_inj hAP B h).2)
  have hline_v2 : line (pt hAP B (B.eDiag hAP) (B.oDiag hAP)) (pt hAP B (B.eDiag hAP) a) =
      B.vertLine hAP (B.eDiag hAP).1 := by
    have hsp := B.vertLine_spec hAP (B.eDiag hAP).1
    exact hsp.1.line_eq (B.fromCoord_spec hAP (B.eDiag hAP, B.oDiag hAP)).1
      (B.fromCoord_spec hAP (B.eDiag hAP, a)).1 (fun h => ha0 (pt_inj hAP B h).2.symm)
  have hline_h1 : line (pt hAP B (B.oDiag hAP) (B.oDiag hAP))
      (pt hAP B (B.eDiag hAP) (B.oDiag hAP)) = line B.o B.u := by
    have hsp := B.horizLine_spec hAP B.o
    have hho : B.horizLine hAP B.o = line B.o B.u :=
      parallelThrough_eq_self hAP B.isLine_horizAxis (refl_left B.o B.u)
    rw [← hho]
    exact hsp.1.line_eq (pt_oo hAP B ▸ hsp.2.1)
      (B.fromCoord_spec hAP (B.eDiag hAP, B.oDiag hAP)).2 (pt_o_ne_e hAP B _ _)
  have hline_h2 : line (pt hAP B (B.oDiag hAP) a) (pt hAP B (B.eDiag hAP) a) =
      B.horizLine hAP a.1 := by
    have hsp := B.horizLine_spec hAP a.1
    exact hsp.1.line_eq (B.fromCoord_spec hAP (B.oDiag hAP, a)).2
      (B.fromCoord_spec hAP (B.eDiag hAP, a)).2 (pt_o_ne_e hAP B _ _)
  have hv_ne : line B.o B.w ≠ B.vertLine hAP (B.eDiag hAP).1 := by
    intro heq
    have hcx : B.coordX hAP (B.eDiag hAP).1 = B.oDiag hAP := by
      rw [B.coordX_eq_iff, ← heq]
      exact refl_left B.o B.w
    have hcx2 : B.coordX hAP (B.eDiag hAP).1 = B.eDiag hAP :=
      congrArg Prod.fst (B.coordChart_diag hAP (B.eDiag hAP))
    exact B.oDiag_ne_eDiag hAP (hcx.symm.trans hcx2)
  have hh_ne : line B.o B.u ≠ B.horizLine hAP a.1 := by
    intro heq
    have hcy : B.coordY hAP a.1 = B.oDiag hAP := by
      rw [B.coordY_eq_iff, ← heq]
      exact refl_left B.o B.u
    have hcy2 : B.coordY hAP a.1 = a := congrArg Prod.snd (B.coordChart_diag hAP a)
    exact ha0 (hcy2.symm.trans hcy)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hpar_diag⟩
  · rw [hline_v1, hline_v2]
    exact isParallel_symm (B.vertLine_spec hAP (B.eDiag hAP).1).2.2
  · rw [hline_v1, hline_v2]
    exact hv_ne
  · rw [hline_h1, hline_h2]
    exact isParallel_symm (B.horizLine_spec hAP a.1).2.2
  · rw [hline_h1, hline_h2]
    exact hh_ne

end PulsGeom

end Liner
