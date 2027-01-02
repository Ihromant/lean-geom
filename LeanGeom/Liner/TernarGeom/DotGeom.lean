import LeanGeom.Liner.Ternar
import LeanGeom.Liner.Loops

/-!
# Geometry of the Dot Operation (Chapter 35, §35.5)

Geometric characterizations of algebraic properties of the multiplicative loop `(Δ*, ·)` of
the ternar of a based affine plane `(X, B)` (Propositions 35.5.1–35.5.4 and 35.5.8).
-/

namespace Liner

section DotGeom

variable {X : Type u} [Liner X]

/-- Shorthand for the point with coordinates `(x, y)` in a based affine plane `(X, B)`. -/
private noncomputable abbrev pt (hAP : IsAffinePlane X) (B : AffineBase X)
    (x y : B.diag hAP) : X :=
  (B.coordChart hAP).symm (x, y)

private lemma pt_inj (hAP : IsAffinePlane X) (B : AffineBase X)
    {x₁ y₁ x₂ y₂ : B.diag hAP} (h : pt hAP B x₁ y₁ = pt hAP B x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  Prod.mk.inj ((B.coordChart hAP).symm.injective h)

private lemma pt_oo (hAP : IsAffinePlane X) (B : AffineBase X) :
    pt hAP B (B.oDiag hAP) (B.oDiag hAP) = B.o := by
  rw [pt, ← B.coordChart_o hAP, Equiv.symm_apply_apply]

/-- Nonzero elements `Δ* = Δ \ {o}` of the diagonal of a based affine plane. -/
abbrev AffineBase.diagUnits (hAP : IsAffinePlane X) (B : AffineBase X) : Type u :=
  {x : B.diag hAP // x ≠ B.oDiag hAP}

/-- The unit element `e ∈ Δ*`. -/
noncomputable def AffineBase.eDiagUnit (hAP : IsAffinePlane X) (B : AffineBase X) :
    B.diagUnits hAP :=
  ⟨B.eDiag hAP, (B.oDiag_ne_eDiag hAP).symm⟩

/-- Multiplication on `Δ* = Δ \ {o}`. -/
noncomputable def AffineBase.dotUnit (hAP : IsAffinePlane X) (B : AffineBase X)
    (x y : B.diagUnits hAP) : B.diagUnits hAP :=
  ⟨(B.toTernar hAP).dot x.1 y.1, by
    have hz := (B.toTernar hAP).operations_properties.2.2.1
    intro h
    have h0 : (B.toTernar hAP).dot x.1 (B.oDiag hAP) = B.oDiag hAP := (hz.2.1 x.1).1
    have hy : y.1 = B.oDiag hAP := (hz.2.2 x.1 x.2 (B.oDiag hAP)).2.unique h h0
    exact y.2 hy⟩

/-- `(Δ*, ·)` is a loop with identity `e`. -/
lemma AffineBase.dotUnit_isLoop (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsLoop (B.dotUnit hAP) (B.eDiagUnit hAP) :=
  isLoop_units_of_isZeroLoop (B.oDiag_ne_eDiag hAP)
    (B.toTernar hAP).operations_properties.2.2.1

/-- Geometric characterization of `·`: `x · y = z ↔ pt x z ∈ line o (pt e y)`. -/
lemma dot_eq_iff_mem_line (hAP : IsAffinePlane X) (B : AffineBase X)
    (x y z : B.diag hAP) :
    (B.toTernar hAP).dot x y = z ↔
      pt hAP B x z ∈ line B.o (pt hAP B (B.eDiag hAP) y) := by
  have haff_eq : B.affineLine hAP y (B.oDiag hAP) = B.slopeLine hAP y := by
    change parallelThrough hAP (B.isLine_slopeLine hAP y)
      (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) = B.slopeLine hAP y
    rw [pt_oo]
    exact parallelThrough_eq_self hAP (B.isLine_slopeLine hAP y) (refl_left _ _)
  have h := B.fromCoord_mem_affineLine_iff hAP x y (B.oDiag hAP) z
  rw [haff_eq] at h
  exact ⟨fun heq => h.mpr heq.symm, fun hmem => (h.mp hmem).symm⟩

/-- `o ∈ line (pt a c) (pt α γ)` for `a, c, α, γ ∈ Δ*`
iff `a ≠ α` and `∃ k ∈ Δ*, a·k = c ∧ α·k = γ`. -/
lemma o_mem_line_pt_iff (hAP : IsAffinePlane X) (B : AffineBase X)
    (a c α γ : B.diagUnits hAP) :
    B.o ∈ line (pt hAP B a.1 c.1) (pt hAP B α.1 γ.1) ↔
      a ≠ α ∧ ∃ k : B.diagUnits hAP, B.dotUnit hAP a k = c ∧ B.dotUnit hAP α k = γ := by
  have hloop := B.dotUnit_isLoop hAP
  constructor
  · intro ho
    have haα : a ≠ α := by
      intro heq
      subst heq
      have hv := B.vertLine_spec hAP a.1.1
      have hsub : line (pt hAP B a.1 c.1) (pt hAP B a.1 γ.1) ⊆ B.vertLine hAP a.1.1 :=
        isFlat_of_isLine hv.1 _ (B.fromCoord_spec hAP (a.1, c.1)).1 _
          (B.fromCoord_spec hAP (a.1, γ.1)).1
      have ho_v : B.o ∈ B.vertLine hAP a.1.1 := hsub ho
      have hcx : B.coordX hAP B.o = a.1 := (B.coordX_eq_iff hAP B.o a.1).mpr
        (by rw [B.vertLine_eq_of_mem hAP ho_v]; exact hv.2.1)
      have hcx0 : B.coordX hAP B.o = B.oDiag hAP := congrArg Prod.fst (B.coordChart_o hAP)
      exact a.2 (hcx.symm.trans hcx0)
    refine ⟨haα, ?_⟩
    obtain ⟨k, hak, _⟩ := hloop.2.2 a c
    refine ⟨k, hak, ?_⟩
    have hac_ne_o : pt hAP B a.1 c.1 ≠ B.o := fun h =>
      a.2 (pt_inj hAP B (h.trans (pt_oo hAP B).symm)).1
    have hac_mem : pt hAP B a.1 c.1 ∈ line B.o (pt hAP B (B.eDiag hAP) k.1) :=
      (dot_eq_iff_mem_line hAP B a.1 k.1 c.1).mp (congrArg Subtype.val hak)
    have hline1 : line (pt hAP B a.1 c.1) (pt hAP B α.1 γ.1) = line B.o (pt hAP B a.1 c.1) := by
      symm
      exact line_eq_of_mem ho (refl_left _ _) hac_ne_o.symm
    have hline2 : line B.o (pt hAP B a.1 c.1) = line B.o (pt hAP B (B.eDiag hAP) k.1) :=
      line_eq_of_mem (refl_left _ _) hac_mem hac_ne_o.symm
    have hαγ_mem : pt hAP B α.1 γ.1 ∈ line B.o (pt hAP B (B.eDiag hAP) k.1) := by
      rw [← hline2, ← hline1]
      exact refl_right _ _
    exact Subtype.ext ((dot_eq_iff_mem_line hAP B α.1 k.1 γ.1).mpr hαγ_mem)
  · rintro ⟨haα, k, hak, hαk⟩
    have hac_mem : pt hAP B a.1 c.1 ∈ line B.o (pt hAP B (B.eDiag hAP) k.1) :=
      (dot_eq_iff_mem_line hAP B a.1 k.1 c.1).mp (congrArg Subtype.val hak)
    have hαγ_mem : pt hAP B α.1 γ.1 ∈ line B.o (pt hAP B (B.eDiag hAP) k.1) :=
      (dot_eq_iff_mem_line hAP B α.1 k.1 γ.1).mp (congrArg Subtype.val hαk)
    have hne : pt hAP B a.1 c.1 ≠ pt hAP B α.1 γ.1 :=
      fun h => haα (Subtype.ext (pt_inj hAP B h).1)
    have hline : line (pt hAP B a.1 c.1) (pt hAP B α.1 γ.1) =
        line B.o (pt hAP B (B.eDiag hAP) k.1) :=
      line_eq_of_mem hac_mem hαγ_mem hne
    rw [hline]
    exact refl_left _ _

/-- Specialization of `o_mem_line_pt_iff` when one point has `x`-coordinate `e`. -/
lemma o_mem_line_pt_e_iff (hAP : IsAffinePlane X) (B : AffineBase X)
    (a c y : B.diagUnits hAP) :
    B.o ∈ line (pt hAP B a.1 c.1) (pt hAP B (B.eDiag hAP) y.1) ↔
      a ≠ B.eDiagUnit hAP ∧ B.dotUnit hAP a y = c := by
  have hloop := B.dotUnit_isLoop hAP
  change B.o ∈ line (pt hAP B a.1 c.1) (pt hAP B (B.eDiagUnit hAP).1 y.1) ↔ _
  rw [o_mem_line_pt_iff hAP B a c (B.eDiagUnit hAP) y]
  constructor
  · rintro ⟨hne, k, hak, hek⟩
    rw [(hloop.1 k).1] at hek
    subst hek
    exact ⟨hne, hak⟩
  · rintro ⟨hne, hay⟩
    exact ⟨hne, y, hay, (hloop.1 y).1⟩

/-- **Proposition 35.5.1**: Geometric characterization of invertibility of `(Δ*, ·)`. -/
theorem dot_isInvertible_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsInvertibleOp (B.dotUnit hAP) (B.eDiagUnit hAP),
      ∀ x y : B.diagUnits hAP,
        B.o ∈ line (pt hAP B (B.eDiag hAP) x.1) (pt hAP B y.1 (B.eDiag hAP)) →
        B.o ∈ line (pt hAP B x.1 (B.eDiag hAP)) (pt hAP B (B.eDiag hAP) y.1),
      ∀ x y : B.diagUnits hAP,
        B.o ∈ line (pt hAP B x.1 (B.eDiag hAP)) (pt hAP B (B.eDiag hAP) y.1) →
        B.o ∈ line (pt hAP B (B.eDiag hAP) x.1) (pt hAP B y.1 (B.eDiag hAP))
    ] := by
  have hloop := B.dotUnit_isLoop hAP
  tfae_have 1 → 2 := by
    intro hinv x y ho
    have ho' := (o_mem_line_pt_e_iff hAP B y (B.eDiagUnit hAP) x).mp (by rwa [line_comm] at ho)
    obtain ⟨z, hxz, hzx⟩ := hinv x
    have hzy : z = y := (hloop.2.1 x (B.eDiagUnit hAP)).unique hzx ho'.2
    subst hzy
    have hxe : x ≠ B.eDiagUnit hAP := by
      intro hx
      subst hx
      rw [(hloop.1 z).2] at ho'
      exact ho'.1 ho'.2
    exact (o_mem_line_pt_e_iff hAP B x (B.eDiagUnit hAP) z).mpr ⟨hxe, hxz⟩
  tfae_have 2 → 3 := by
    intro h2 x y ho
    rw [line_comm] at ho ⊢
    exact h2 y x ho
  tfae_have 3 → 1 := by
    intro h3 x
    obtain ⟨y, hxy, _⟩ := hloop.2.2 x (B.eDiagUnit hAP)
    by_cases hxe : x = B.eDiagUnit hAP
    · subst hxe
      rw [(hloop.1 y).1] at hxy
      subst hxy
      exact ⟨B.eDiagUnit hAP, (hloop.1 _).1, (hloop.1 _).1⟩
    · have ho1 : B.o ∈ line (pt hAP B x.1 (B.eDiag hAP)) (pt hAP B (B.eDiag hAP) y.1) :=
        (o_mem_line_pt_e_iff hAP B x (B.eDiagUnit hAP) y).mpr ⟨hxe, hxy⟩
      have ho2 := (o_mem_line_pt_e_iff hAP B y (B.eDiagUnit hAP) x).mp
        (by rw [line_comm]; exact h3 x y ho1)
      exact ⟨y, hxy, ho2.2⟩
  tfae_finish

/-- **Proposition 35.5.2**: Geometric characterization of right-inversivity of `(Δ*, ·)`. -/
theorem dot_isRightInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsRightInversiveOp (B.dotUnit hAP),
      ∀ x y z : B.diagUnits hAP,
        B.o ∈ line (pt hAP B (B.eDiag hAP) x.1) (pt hAP B y.1 z.1) →
        B.o ∈ line (pt hAP B x.1 (B.eDiag hAP)) (pt hAP B z.1 y.1),
      ∀ a b α β : B.diagUnits hAP,
        B.o ∈ line (pt hAP B a.1 b.1) (pt hAP B α.1 β.1) →
        B.o ∈ line (pt hAP B b.1 a.1) (pt hAP B β.1 α.1)
    ] := by
  have hloop := B.dotUnit_isLoop hAP
  tfae_have 1 → 2 := by
    intro hri x y z ho
    rw [line_comm, o_mem_line_pt_e_iff] at ho
    obtain ⟨x', hx'⟩ := hri x
    have hxx' : B.dotUnit hAP x x' = B.eDiagUnit hAP := by
      have h0 := hx' (B.eDiagUnit hAP)
      rw [(hloop.1 x).1] at h0
      exact h0
    have hzx' : B.dotUnit hAP z x' = y := by
      rw [← ho.2]
      exact hx' y
    have hxz : x ≠ z := by
      intro h
      subst h
      have hye : y = B.eDiagUnit hAP := by
        rw [← hzx', hxx']
      exact ho.1 hye
    exact (o_mem_line_pt_iff hAP B x (B.eDiagUnit hAP) z y).mpr ⟨hxz, x', hxx', hzx'⟩
  tfae_have 2 → 1 := by
    intro h2 x
    obtain ⟨x', hxx', _⟩ := hloop.2.2 x (B.eDiagUnit hAP)
    refine ⟨x', fun y => ?_⟩
    by_cases hye : y = B.eDiagUnit hAP
    · subst hye
      rw [(hloop.1 x).1, hxx']
    · set z := B.dotUnit hAP y x
      have ho1 : B.o ∈ line (pt hAP B (B.eDiag hAP) x.1) (pt hAP B y.1 z.1) := by
        rw [line_comm]
        exact (o_mem_line_pt_e_iff hAP B y z x).mpr ⟨hye, rfl⟩
      have ho2 := (o_mem_line_pt_iff hAP B x (B.eDiagUnit hAP) z y).mp (h2 x y z ho1)
      obtain ⟨k, hxk, hzk⟩ := ho2.2
      have hkx' : k = x' := (hloop.2.2 x (B.eDiagUnit hAP)).unique hxk hxx'
      subst hkx'
      exact hzk
  tfae_have 2 → 3 := by
    intro h2 a b α β ho
    obtain ⟨haα, k, hak, hαk⟩ := (o_mem_line_pt_iff hAP B a b α β).mp ho
    by_cases hae : a = B.eDiagUnit hAP
    · subst hae
      rw [(hloop.1 k).1] at hak
      subst hak
      exact h2 k α β ho
    · by_cases hαe : α = B.eDiagUnit hAP
      · subst hαe
        rw [(hloop.1 k).1] at hαk
        subst hαk
        rw [line_comm] at ho ⊢
        exact h2 k a b ho
      · have h1 : B.o ∈ line (pt hAP B (B.eDiag hAP) k.1) (pt hAP B a.1 b.1) := by
          rw [line_comm]
          exact (o_mem_line_pt_e_iff hAP B a b k).mpr ⟨hae, hak⟩
        have h2' : B.o ∈ line (pt hAP B (B.eDiag hAP) k.1) (pt hAP B α.1 β.1) := by
          rw [line_comm]
          exact (o_mem_line_pt_e_iff hAP B α β k).mpr ⟨hαe, hαk⟩
        have hr1 := (o_mem_line_pt_iff hAP B k (B.eDiagUnit hAP) b a).mp (h2 k a b h1)
        have hr2 := (o_mem_line_pt_iff hAP B k (B.eDiagUnit hAP) β α).mp (h2 k α β h2')
        obtain ⟨k₁, hk1, hba⟩ := hr1.2
        obtain ⟨k₂, hk2, hβα⟩ := hr2.2
        have hk12 : k₁ = k₂ := (hloop.2.2 k (B.eDiagUnit hAP)).unique hk1 hk2
        subst hk12
        have hbβ : b ≠ β := fun h => haα ((hloop.2.1 k b).unique hak (h ▸ hαk))
        exact (o_mem_line_pt_iff hAP B b a β α).mpr ⟨hbβ, k₁, hba, hβα⟩
  tfae_have 3 → 2 := fun h3 x y z ho => h3 (B.eDiagUnit hAP) x y z ho
  tfae_finish

/-- **Proposition 35.5.3**: Geometric characterization of left-inversivity of `(Δ*, ·)`. -/
theorem dot_isLeftInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsLeftInversiveOp (B.dotUnit hAP),
      ∀ x x' y z : B.diagUnits hAP,
        B.o ∈ line (pt hAP B (B.eDiag hAP) x.1) (pt hAP B x'.1 (B.eDiag hAP)) →
        B.o ∈ line (pt hAP B x.1 z.1) (pt hAP B (B.eDiag hAP) y.1) →
        B.o ∈ line (pt hAP B x'.1 y.1) (pt hAP B (B.eDiag hAP) z.1)
    ] := by
  have hloop := B.dotUnit_isLoop hAP
  tfae_have 1 → 2 := by
    intro hli x x' y z h1 h2
    have h1' := (o_mem_line_pt_e_iff hAP B x' (B.eDiagUnit hAP) x).mp (by rwa [line_comm] at h1)
    rw [o_mem_line_pt_e_iff] at h2
    obtain ⟨u, hu⟩ := hli x
    have hux : B.dotUnit hAP u x = B.eDiagUnit hAP := by
      have h0 := hu (B.eDiagUnit hAP)
      rw [(hloop.1 x).2] at h0
      exact h0
    have hux' : u = x' := (hloop.2.1 x (B.eDiagUnit hAP)).unique hux h1'.2
    subst hux'
    have hx'z : B.dotUnit hAP u z = y := by
      rw [← h2.2]
      exact hu y
    exact (o_mem_line_pt_e_iff hAP B u y z).mpr ⟨h1'.1, hx'z⟩
  tfae_have 2 → 1 := by
    intro h2 x
    obtain ⟨x', hx'x, _⟩ := hloop.2.1 x (B.eDiagUnit hAP)
    refine ⟨x', fun y => ?_⟩
    by_cases hxe : x = B.eDiagUnit hAP
    · subst hxe
      rw [(hloop.1 x').2] at hx'x
      subst hx'x
      rw [(hloop.1 y).1, (hloop.1 y).1]
    · have hx'e : x' ≠ B.eDiagUnit hAP := by
        intro h
        subst h
        rw [(hloop.1 x).1] at hx'x
        exact hxe hx'x
      set z := B.dotUnit hAP x y
      have h1 : B.o ∈ line (pt hAP B (B.eDiag hAP) x.1) (pt hAP B x'.1 (B.eDiag hAP)) := by
        rw [line_comm]
        exact (o_mem_line_pt_e_iff hAP B x' (B.eDiagUnit hAP) x).mpr ⟨hx'e, hx'x⟩
      have h2' : B.o ∈ line (pt hAP B x.1 z.1) (pt hAP B (B.eDiag hAP) y.1) :=
        (o_mem_line_pt_e_iff hAP B x z y).mpr ⟨hxe, rfl⟩
      exact ((o_mem_line_pt_e_iff hAP B x' y z).mp (h2 x x' y z h1 h2')).2
  tfae_finish

/-- **Proposition 35.5.4**: Geometric characterization of associativity of `(Δ*, ·)`. -/
theorem dot_isAssoc_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsAssocOp (B.dotUnit hAP),
      ∀ x y z p q s : B.diagUnits hAP,
        B.o ∈ line (pt hAP B x.1 p.1) (pt hAP B (B.eDiag hAP) y.1) →
        B.o ∈ line (pt hAP B y.1 q.1) (pt hAP B (B.eDiag hAP) z.1) →
        B.o ∈ line (pt hAP B p.1 s.1) (pt hAP B (B.eDiag hAP) z.1) →
        B.o ∈ line (pt hAP B x.1 s.1) (pt hAP B (B.eDiag hAP) q.1),
      ∀ a b c d α β γ δ : B.diagUnits hAP,
        B.o ∈ line (pt hAP B a.1 c.1) (pt hAP B α.1 γ.1) →
        B.o ∈ line (pt hAP B a.1 d.1) (pt hAP B α.1 δ.1) →
        B.o ∈ line (pt hAP B b.1 c.1) (pt hAP B β.1 γ.1) →
        B.o ∈ line (pt hAP B b.1 d.1) (pt hAP B β.1 δ.1)
    ] := by
  have hloop := B.dotUnit_isLoop hAP
  tfae_have 1 → 3 := by
    intro hassoc a b c d α β γ δ hac had hbc
    obtain ⟨_, k₁, hak₁, hαk₁⟩ := (o_mem_line_pt_iff hAP B a c α γ).mp hac
    obtain ⟨_, k₂, hak₂, hαk₂⟩ := (o_mem_line_pt_iff hAP B a d α δ).mp had
    obtain ⟨hbβ, k₃, hbk₃, hβk₃⟩ := (o_mem_line_pt_iff hAP B b c β γ).mp hbc
    obtain ⟨m, hm, _⟩ := hloop.2.2 k₁ k₂
    refine (o_mem_line_pt_iff hAP B b d β δ).mpr ⟨hbβ, B.dotUnit hAP k₃ m, ?_, ?_⟩
    · rw [← hassoc b k₃ m, hbk₃, ← hak₁, hassoc a k₁ m, hm, hak₂]
    · rw [← hassoc β k₃ m, hβk₃, ← hαk₁, hassoc α k₁ m, hm, hαk₂]
  tfae_have 3 → 2 := by
    intro h3 x y z p q s hxp hyq hps
    have hxp' := (o_mem_line_pt_e_iff hAP B x p y).mp hxp
    have hyq' := (o_mem_line_pt_e_iff hAP B y q z).mp hyq
    have hps' := (o_mem_line_pt_e_iff hAP B p s z).mp hps
    have hpy : p ≠ y := by
      intro h
      subst h
      have hxe : x = B.eDiagUnit hAP :=
        (hloop.2.1 p p).unique hxp'.2 (hloop.1 p).1
      exact hxp'.1 hxe
    have hpp : B.o ∈ line (pt hAP B p.1 p.1) (pt hAP B y.1 y.1) :=
      (o_mem_line_pt_iff hAP B p p y y).mpr ⟨hpy, B.eDiagUnit hAP, (hloop.1 p).2, (hloop.1 y).2⟩
    have hps_yq : B.o ∈ line (pt hAP B p.1 s.1) (pt hAP B y.1 q.1) :=
      (o_mem_line_pt_iff hAP B p s y q).mpr ⟨hpy, z, hps'.2, hyq'.2⟩
    exact h3 p x p s y (B.eDiagUnit hAP) y q hpp hps_yq hxp
  tfae_have 2 → 1 := by
    intro h2
    have hclaim : ∀ x y z : B.diagUnits hAP,
        B.dotUnit hAP x y ≠ B.eDiagUnit hAP →
        B.dotUnit hAP (B.dotUnit hAP x y) z = B.dotUnit hAP x (B.dotUnit hAP y z) := by
      intro x y z hxye
      by_cases hxe : x = B.eDiagUnit hAP
      · subst hxe; rw [(hloop.1 y).1, (hloop.1 _).1]
      · by_cases hye : y = B.eDiagUnit hAP
        · subst hye; rw [(hloop.1 x).2, (hloop.1 z).1]
        · set p := B.dotUnit hAP x y
          set q := B.dotUnit hAP y z
          set s := B.dotUnit hAP p z
          have h1 := (o_mem_line_pt_e_iff hAP B x p y).mpr ⟨hxe, rfl⟩
          have h2' := (o_mem_line_pt_e_iff hAP B y q z).mpr ⟨hye, rfl⟩
          have h3 := (o_mem_line_pt_e_iff hAP B p s z).mpr ⟨hxye, rfl⟩
          exact ((o_mem_line_pt_e_iff hAP B x s q).mp (h2 x y z p q s h1 h2' h3)).2.symm
    intro x y z
    by_contra hne
    have hxye : B.dotUnit hAP x y = B.eDiagUnit hAP := by
      by_contra h
      exact hne (hclaim x y z h)
    obtain ⟨x', hx', _⟩ := hloop.2.1 (B.dotUnit hAP y z) (B.dotUnit hAP (B.dotUnit hAP x y) z)
    have hx'x : x' ≠ x := fun h => hne (h ▸ hx'.symm)
    have hx'ye : B.dotUnit hAP x' y ≠ B.eDiagUnit hAP := fun h =>
      hx'x ((hloop.2.1 y (B.eDiagUnit hAP)).unique h hxye)
    have hstep := hclaim x' y z hx'ye
    rw [hx'] at hstep
    have heq_xy : B.dotUnit hAP x' y = B.dotUnit hAP x y :=
      (hloop.2.1 z (B.dotUnit hAP (B.dotUnit hAP x y) z)).unique hstep rfl
    exact hx'x ((hloop.2.1 y (B.dotUnit hAP x y)).unique heq_xy rfl)
  tfae_finish

/-- **Proposition 35.5.8**: Geometric characterization of commutativity of `(Δ*, ·)`. -/
theorem dot_isComm_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsCommOp (B.dotUnit hAP),
      ∀ x y z : B.diagUnits hAP,
        x ≠ B.eDiagUnit hAP → y ≠ B.eDiagUnit hAP → z ≠ B.eDiagUnit hAP →
        B.o ∈ line (pt hAP B x.1 z.1) (pt hAP B (B.eDiag hAP) y.1) →
        B.o ∈ line (pt hAP B y.1 z.1) (pt hAP B (B.eDiag hAP) x.1)
    ] := by
  have hloop := B.dotUnit_isLoop hAP
  tfae_have 1 → 2 := by
    intro hcomm x y z hxe hye _ ho
    have hxy := ((o_mem_line_pt_e_iff hAP B x z y).mp ho).2
    rw [hcomm x y] at hxy
    exact (o_mem_line_pt_e_iff hAP B y z x).mpr ⟨hye, hxy⟩
  tfae_have 2 → 1 := by
    intro h2 x y
    by_contra hne
    have hxe : x ≠ B.eDiagUnit hAP := by
      intro h; subst h; rw [(hloop.1 y).1, (hloop.1 y).2] at hne; exact hne rfl
    have hye : y ≠ B.eDiagUnit hAP := by
      intro h; subst h; rw [(hloop.1 x).2, (hloop.1 x).1] at hne; exact hne rfl
    by_cases hxye : B.dotUnit hAP x y = B.eDiagUnit hAP
    · have hyxe : B.dotUnit hAP y x ≠ B.eDiagUnit hAP := fun h => hne (hxye.trans h.symm)
      have ho1 := (o_mem_line_pt_e_iff hAP B y (B.dotUnit hAP y x) x).mpr ⟨hye, rfl⟩
      have ho2 := (o_mem_line_pt_e_iff hAP B x (B.dotUnit hAP y x) y).mp
        (h2 y x (B.dotUnit hAP y x) hye hxe hyxe ho1)
      exact hne ho2.2
    · have ho1 := (o_mem_line_pt_e_iff hAP B x (B.dotUnit hAP x y) y).mpr ⟨hxe, rfl⟩
      have ho2 := (o_mem_line_pt_e_iff hAP B y (B.dotUnit hAP x y) x).mp
        (h2 x y (B.dotUnit hAP x y) hxe hye hxye ho1)
      exact hne ho2.2.symm
  tfae_finish

end DotGeom

end Liner
