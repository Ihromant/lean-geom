import LeanGeom.Liner.Ternar
import LeanGeom.Liner.Loops
import LeanGeom.Liner.Spread

/-!
# Geometry of the Plus Operation (Chapter 35, §35.1)

Geometric characterizations of algebraic properties of the plus loop `(Δ, +)` of the ternar of
a based affine plane `(X, B)` (Propositions 35.1.1–35.1.7 and Corollary 35.1.8).
-/

namespace Liner

section PlusGeom

variable {X : Type u} [Liner X]

/-- Shorthand for the point with coordinates `(x, y)` in a based affine plane `(X, B)`. -/
private noncomputable abbrev pt (hAP : IsAffinePlane X) (B : AffineBase X)
    (x y : B.diag hAP) : X :=
  (B.coordChart hAP).symm (x, y)

private lemma pt_inj (hAP : IsAffinePlane X) (B : AffineBase X)
    {x₁ y₁ x₂ y₂ : B.diag hAP} (h : pt hAP B x₁ y₁ = pt hAP B x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  Prod.mk.inj ((B.coordChart hAP).symm.injective h)

private lemma pt_diag (hAP : IsAffinePlane X) (B : AffineBase X) (x : B.diag hAP) :
    pt hAP B x x = x.1 := by
  rw [pt, ← B.coordChart_diag hAP x, Equiv.symm_apply_apply]

private lemma isParallel_of_isSubparallel_line {L : Set X} (hAP : IsAffinePlane X)
    (hL : IsLine L) {p q : X} (hpq : p ≠ q) (hsub : IsSubparallel (line p q) L) :
    IsParallel (line p q) L := by
  have hline : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
  have hrk1 : rank (line p q) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hline |>.2
  have hrk2 : rank L = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
  have hlt : rank L < 3 := by rw [hrk2]; norm_num
  have h3fin : (3 : Cardinal.{u}) < Cardinal.aleph0 := by norm_num
  exact ⟨hsub, (isSubparallel_comm_of_rank_eq hAP.isKRanked_three h3fin
    (isFlat_line p q) (isFlat_of_isLine hL) (hrk1.trans hrk2.symm) hlt).mp hsub⟩

/-- `line p q` is subparallel to `Δ` iff `p` and `q` lie on the same parallel to `Δ`. -/
lemma isSubparallel_line_diag_iff (hAP : IsAffinePlane X) (B : AffineBase X) (p q : X) :
    IsSubparallel (line p q) (B.diag hAP) ↔
      parallelThrough hAP (B.isLine_diag hAP) p =
        parallelThrough hAP (B.isLine_diag hAP) q := by
  have hΔ := B.isLine_diag hAP
  constructor
  · intro hsub
    by_cases hpq : p = q
    · subst hpq; rfl
    · have hpar := isParallel_of_isSubparallel_line hAP hΔ hpq hsub
      have hline : IsLine (line p q) := ⟨p, q, hpq, rfl⟩
      have hp : line p q = parallelThrough hAP hΔ p :=
        parallelThrough_unique hAP hΔ hline (refl_left p q) hpar
      have hq : line p q = parallelThrough hAP hΔ q :=
        parallelThrough_unique hAP hΔ hline (refl_right p q) hpar
      exact hp.symm.trans hq
  · intro heq
    by_cases hpq : p = q
    · subst hpq
      rw [line_self]
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact Set.singleton_subset_iff.mpr (subset_flatHull _ (Set.mem_insert _ _))
    · have hsp := parallelThrough_spec hAP hΔ p
      have hqmem : q ∈ parallelThrough hAP hΔ p := heq ▸ (parallelThrough_spec hAP hΔ q).2.1
      have hline_eq : line p q = parallelThrough hAP hΔ p :=
        hsp.1.line_eq hsp.2.1 hqmem hpq
      rw [hline_eq]
      exact hsp.2.2.1

lemma line_mem_parallelClass_diag_iff (hAP : IsAffinePlane X) (B : AffineBase X) (p q : X) :
    line p q ∈ parallelClass (B.diag hAP) ↔ p ≠ q ∧ IsSubparallel (line p q) (B.diag hAP) := by
  constructor
  · rintro ⟨hL, hpar⟩
    refine ⟨?_, hpar.1⟩
    intro hpq
    subst hpq
    rw [line_self] at hL
    have hrk := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
    rw [rank_singleton] at hrk
    norm_num at hrk
  · rintro ⟨hpq, hsub⟩
    exact ⟨⟨p, q, hpq, rfl⟩, isParallel_of_isSubparallel_line hAP (B.isLine_diag hAP) hpq hsub⟩

/-- Geometric characterization of `+`: `a + b = c ↔ line (pt a c) (pt o b) ∥_sub Δ`. -/
lemma plus_eq_iff_isSubparallel (hAP : IsAffinePlane X) (B : AffineBase X)
    (a b c : B.diag hAP) :
    (B.toTernar hAP).plus a b = c ↔
      IsSubparallel (line (pt hAP B a c) (pt hAP B (B.oDiag hAP) b)) (B.diag hAP) := by
  have hΔ := B.isLine_diag hAP
  have haff := B.affineLine_spec hAP (B.eDiag hAP) b
  rw [B.slopeLine_e hAP] at haff
  have hpar_eq : B.affineLine hAP (B.eDiag hAP) b =
      parallelThrough hAP hΔ (pt hAP B (B.oDiag hAP) b) :=
    parallelThrough_unique hAP hΔ haff.1 haff.2.1 haff.2.2
  rw [isSubparallel_line_diag_iff]
  constructor
  · intro h
    have hmem : pt hAP B a c ∈ B.affineLine hAP (B.eDiag hAP) b :=
      (B.fromCoord_mem_affineLine_iff hAP a (B.eDiag hAP) b c).mpr h.symm
    rw [hpar_eq] at hmem
    have hsp := parallelThrough_spec hAP hΔ (pt hAP B (B.oDiag hAP) b)
    exact (parallelThrough_unique hAP hΔ hsp.1 hmem hsp.2.2).symm
  · intro heq
    have hmem : pt hAP B a c ∈ B.affineLine hAP (B.eDiag hAP) b := by
      rw [hpar_eq, ← heq]
      exact (parallelThrough_spec hAP hΔ (pt hAP B a c)).2.1
    exact ((B.fromCoord_mem_affineLine_iff hAP a (B.eDiag hAP) b c).mp hmem).symm

/-- `line (pt a c) (pt α γ)` is subparallel to `Δ` iff `∃ k, a + k = c ∧ α + k = γ`. -/
private lemma isSubparallel_pt_iff_exists_plus (hAP : IsAffinePlane X) (B : AffineBase X)
    (a c α γ : B.diag hAP) :
    IsSubparallel (line (pt hAP B a c) (pt hAP B α γ)) (B.diag hAP) ↔
      ∃ k : B.diag hAP, (B.toTernar hAP).plus a k = c ∧ (B.toTernar hAP).plus α k = γ := by
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  constructor
  · intro hsub
    obtain ⟨k, hk, _⟩ := hloop.2.2 a c
    refine ⟨k, hk, ?_⟩
    rw [plus_eq_iff_isSubparallel, isSubparallel_line_diag_iff]
    rw [plus_eq_iff_isSubparallel, isSubparallel_line_diag_iff] at hk
    rw [isSubparallel_line_diag_iff] at hsub
    exact hsub.symm.trans hk
  · rintro ⟨k, h1, h2⟩
    rw [plus_eq_iff_isSubparallel, isSubparallel_line_diag_iff] at h1 h2
    rw [isSubparallel_line_diag_iff]
    exact h1.trans h2.symm

/-- **Proposition 35.1.1**: Geometric characterization of invertibility of `(Δ, +)`. -/
theorem plus_isInvertible_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsInvertibleOp (B.toTernar hAP).plus (B.oDiag hAP),
      ∀ x y : B.diag hAP,
        IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B y (B.oDiag hAP))) (B.diag hAP) →
        IsSubparallel (line (pt hAP B x (B.oDiag hAP)) (pt hAP B (B.oDiag hAP) y)) (B.diag hAP),
      ∀ x y : B.diag hAP,
        IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B y (B.oDiag hAP))) (B.diag hAP) ↔
        IsSubparallel (line (pt hAP B x (B.oDiag hAP)) (pt hAP B (B.oDiag hAP) y)) (B.diag hAP)
    ] := by
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  tfae_have 1 → 2 := by
    intro hinv x y hsub
    rw [line_comm] at hsub
    have hyx : (B.toTernar hAP).plus y x = B.oDiag hAP :=
      (plus_eq_iff_isSubparallel hAP B y x (B.oDiag hAP)).mpr hsub
    obtain ⟨z, hxz, hzx⟩ := hinv x
    have hzy : z = y := (hloop.2.1 x (B.oDiag hAP)).unique hzx hyx
    subst hzy
    exact (plus_eq_iff_isSubparallel hAP B x z (B.oDiag hAP)).mp hxz
  tfae_have 2 → 3 := by
    intro h2 x y
    refine ⟨h2 x y, fun h => ?_⟩
    rw [line_comm] at h ⊢
    exact h2 y x h
  tfae_have 3 → 1 := by
    intro h3 x
    obtain ⟨y, hyx, _⟩ := hloop.2.1 x (B.oDiag hAP)
    have hsub : IsSubparallel
        (line (pt hAP B (B.oDiag hAP) x) (pt hAP B y (B.oDiag hAP))) (B.diag hAP) := by
      rw [line_comm]
      exact (plus_eq_iff_isSubparallel hAP B y x (B.oDiag hAP)).mp hyx
    have hxy : (B.toTernar hAP).plus x y = B.oDiag hAP :=
      (plus_eq_iff_isSubparallel hAP B x y (B.oDiag hAP)).mpr ((h3 x y).mp hsub)
    exact ⟨y, hxy, hyx⟩
  tfae_finish

/-- **Proposition 35.1.2**: Geometric characterization of right-inversivity of `(Δ, +)`. -/
theorem plus_isRightInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsRightInversiveOp (B.toTernar hAP).plus,
      ∀ x s t : B.diag hAP,
        IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B s t)) (B.diag hAP) →
        IsSubparallel (line (pt hAP B x (B.oDiag hAP)) (pt hAP B t s)) (B.diag hAP),
      ∀ x y s t : B.diag hAP,
        IsSubparallel (line (pt hAP B x y) (pt hAP B s t)) (B.diag hAP) →
        IsSubparallel (line (pt hAP B y x) (pt hAP B t s)) (B.diag hAP)
    ] := by
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  tfae_have 1 → 2 := by
    intro hri x s t hsub
    rw [line_comm] at hsub
    have hsx : (B.toTernar hAP).plus s x = t :=
      (plus_eq_iff_isSubparallel hAP B s x t).mpr hsub
    obtain ⟨y, hy⟩ := hri x
    have hxy : (B.toTernar hAP).plus x y = B.oDiag hAP := by
      have h0 := hy (B.oDiag hAP)
      rw [(hloop.1 x).1] at h0
      exact h0
    have hty : (B.toTernar hAP).plus t y = s := by
      rw [← hsx]
      exact hy s
    have h1 := (plus_eq_iff_isSubparallel hAP B x y (B.oDiag hAP)).mp hxy
    have h2 := (plus_eq_iff_isSubparallel hAP B t y s).mp hty
    rw [isSubparallel_line_diag_iff] at h1 h2 ⊢
    exact h1.trans h2.symm
  tfae_have 2 → 1 := by
    intro h2 x
    obtain ⟨y, hxy, _⟩ := hloop.2.2 x (B.oDiag hAP)
    refine ⟨y, fun s => ?_⟩
    set t := (B.toTernar hAP).plus s x
    have h1 : IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B s t)) (B.diag hAP) := by
      rw [line_comm]
      exact (plus_eq_iff_isSubparallel hAP B s x t).mp rfl
    have hts := h2 x s t h1
    have hxo := (plus_eq_iff_isSubparallel hAP B x y (B.oDiag hAP)).mp hxy
    rw [plus_eq_iff_isSubparallel, isSubparallel_line_diag_iff]
    rw [isSubparallel_line_diag_iff] at hts hxo
    exact hts.symm.trans hxo
  tfae_have 2 → 3 := by
    intro h2 y z s t hsub
    obtain ⟨x, hx, _⟩ := hloop.2.2 y z
    have hox_yz : IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B y z)) (B.diag hAP) := by
      rw [line_comm]
      exact (plus_eq_iff_isSubparallel hAP B y x z).mp hx
    have hox_st : IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B s t)) (B.diag hAP) := by
      rw [isSubparallel_line_diag_iff] at hox_yz hsub ⊢
      exact hox_yz.trans hsub
    have hxo_ts := h2 x s t hox_st
    have hxo_zy := h2 x y z hox_yz
    rw [isSubparallel_line_diag_iff] at hxo_ts hxo_zy ⊢
    exact hxo_zy.symm.trans hxo_ts
  tfae_have 3 → 2 := fun h3 x s t h => h3 (B.oDiag hAP) x s t h
  tfae_finish

/-- **Proposition 35.1.3**: Geometric characterization of left-inversivity of `(Δ, +)`. -/
theorem plus_isLeftInversive_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsLeftInversiveOp (B.toTernar hAP).plus,
      ∀ x y z s : B.diag hAP,
        IsSubparallel (line (pt hAP B x (B.oDiag hAP)) (pt hAP B (B.oDiag hAP) y)) (B.diag hAP) →
        IsSubparallel (line (pt hAP B (B.oDiag hAP) z) (pt hAP B y s)) (B.diag hAP) →
        IsSubparallel (line (pt hAP B (B.oDiag hAP) s) (pt hAP B x z)) (B.diag hAP),
      ∀ a b x y s t : B.diag hAP,
        line (pt hAP B a x) (pt hAP B (B.oDiag hAP) y) ∈ parallelClass (B.diag hAP) →
        line (pt hAP B (B.oDiag hAP) x) (pt hAP B b y) ∈ parallelClass (B.diag hAP) →
        line (pt hAP B (B.oDiag hAP) s) (pt hAP B b t) ∈ parallelClass (B.diag hAP) →
        line (pt hAP B a s) (pt hAP B (B.oDiag hAP) t) ∈ parallelClass (B.diag hAP)
    ] := by
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  tfae_have 1 → 2 := by
    intro hli x y z s h1 h2
    have hxy : (B.toTernar hAP).plus x y = B.oDiag hAP :=
      (plus_eq_iff_isSubparallel hAP B x y (B.oDiag hAP)).mpr h1
    rw [line_comm] at h2
    have hyz : (B.toTernar hAP).plus y z = s :=
      (plus_eq_iff_isSubparallel hAP B y z s).mpr h2
    obtain ⟨x', hx'⟩ := hli y
    have hx'y : (B.toTernar hAP).plus x' y = B.oDiag hAP := by
      have h0 := hx' (B.oDiag hAP)
      rw [(hloop.1 y).2] at h0
      exact h0
    have hxx' : x' = x := (hloop.2.1 y (B.oDiag hAP)).unique hx'y hxy
    subst hxx'
    have hxs : (B.toTernar hAP).plus x' s = z := by
      rw [← hyz]
      exact hx' z
    rw [line_comm]
    exact (plus_eq_iff_isSubparallel hAP B x' s z).mp hxs
  tfae_have 2 → 1 := by
    intro h2 y
    obtain ⟨x, hxy, _⟩ := hloop.2.1 y (B.oDiag hAP)
    refine ⟨x, fun z => ?_⟩
    set s := (B.toTernar hAP).plus y z
    have h1 := (plus_eq_iff_isSubparallel hAP B x y (B.oDiag hAP)).mp hxy
    have hys : IsSubparallel (line (pt hAP B (B.oDiag hAP) z) (pt hAP B y s)) (B.diag hAP) := by
      rw [line_comm]
      exact (plus_eq_iff_isSubparallel hAP B y z s).mp rfl
    have hres := h2 x y z s h1 hys
    rw [line_comm] at hres
    exact (plus_eq_iff_isSubparallel hAP B x s z).mpr hres
  tfae_have 2 → 3 := by
    intro h2 a b x y s t hax hox hos
    rw [line_mem_parallelClass_diag_iff] at hax hox hos ⊢
    have ha0 : a ≠ B.oDiag hAP := by
      intro ha
      subst ha
      have heq : x = y := by
        have h1 := (plus_eq_iff_isSubparallel hAP B (B.oDiag hAP) y x).mpr hax.2
        rw [(hloop.1 y).1] at h1
        exact h1.symm
      subst heq
      exact hax.1 rfl
    obtain ⟨α, hα, _⟩ := hloop.2.1 b (B.oDiag hAP)
    have hαo := (plus_eq_iff_isSubparallel hAP B α b (B.oDiag hAP)).mp hα
    have hαx : IsSubparallel (line (pt hAP B (B.oDiag hAP) y) (pt hAP B α x)) (B.diag hAP) :=
      h2 α b x y hαo hox.2
    rw [line_comm] at hαx
    have hαa : α = a := by
      have h1 := (plus_eq_iff_isSubparallel hAP B α y x).mpr hαx
      have h2' := (plus_eq_iff_isSubparallel hAP B a y x).mpr hax.2
      exact (hloop.2.1 y x).unique h1 h2'
    subst hαa
    refine ⟨fun heq => ha0 (pt_inj hAP B heq).1, ?_⟩
    have hres := h2 α b s t hαo hos.2
    rw [line_comm] at hres
    exact hres
  tfae_have 3 → 2 := by
    intro h3 x y z s hxo hoz
    by_cases hx0 : x = B.oDiag hAP
    · subst hx0
      have hy0 : y = B.oDiag hAP := by
        have h1 := (plus_eq_iff_isSubparallel hAP B (B.oDiag hAP) y (B.oDiag hAP)).mpr hxo
        rw [(hloop.1 y).1] at h1
        exact h1
      subst hy0
      have hzs : z = s := by
        rw [line_comm] at hoz
        have h1 := (plus_eq_iff_isSubparallel hAP B (B.oDiag hAP) z s).mpr hoz
        rw [(hloop.1 z).1] at h1
        exact h1
      subst hzs
      rw [isSubparallel_line_diag_iff]
    · have hy0 : y ≠ B.oDiag hAP := by
        intro hy
        subst hy
        have h1 := (plus_eq_iff_isSubparallel hAP B x (B.oDiag hAP) (B.oDiag hAP)).mpr hxo
        rw [(hloop.1 x).2] at h1
        exact hx0 h1
      have h1 : line (pt hAP B x (B.oDiag hAP)) (pt hAP B (B.oDiag hAP) y) ∈
          parallelClass (B.diag hAP) :=
        (line_mem_parallelClass_diag_iff hAP B _ _).mpr ⟨fun heq => hx0 (pt_inj hAP B heq).1, hxo⟩
      have h2 : line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B y y) ∈
          parallelClass (B.diag hAP) := by
        rw [line_mem_parallelClass_diag_iff]
        refine ⟨fun heq => hy0 (pt_inj hAP B heq).1.symm, ?_⟩
        rw [pt_diag, pt_diag]
        exact isSubparallel_of_subset (isFlat_of_isLine (B.isLine_diag hAP) _ (B.oDiag hAP).2 _ y.2)
      have h3' : line (pt hAP B (B.oDiag hAP) z) (pt hAP B y s) ∈
          parallelClass (B.diag hAP) :=
        (line_mem_parallelClass_diag_iff hAP B _ _).mpr
          ⟨fun heq => hy0 (pt_inj hAP B heq).1.symm, hoz⟩
      have hres := h3 x y (B.oDiag hAP) y z s h1 h2 h3'
      rw [line_mem_parallelClass_diag_iff] at hres
      rw [line_comm]
      exact hres.2
  tfae_finish

/-- **Proposition 35.1.4**: Geometric characterization of associativity of `(Δ, +)`. -/
theorem plus_isAssoc_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsAssocOp (B.toTernar hAP).plus,
      ∀ x y p q s : B.diag hAP,
        IsSubparallel (line (pt hAP B (B.oDiag hAP) y) (pt hAP B x p)) (B.diag hAP) →
        IsSubparallel (line (pt hAP B y q) (pt hAP B p s)) (B.diag hAP) →
        IsSubparallel (line (pt hAP B (B.oDiag hAP) q) (pt hAP B x s)) (B.diag hAP),
      ∀ a b c d α β γ δ : B.diag hAP,
        line (pt hAP B a c) (pt hAP B α γ) ∈ parallelClass (B.diag hAP) →
        line (pt hAP B b c) (pt hAP B β γ) ∈ parallelClass (B.diag hAP) →
        line (pt hAP B b d) (pt hAP B β δ) ∈ parallelClass (B.diag hAP) →
        line (pt hAP B a d) (pt hAP B α δ) ∈ parallelClass (B.diag hAP)
    ] := by
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  tfae_have 1 → 3 := by
    intro hassoc a b c d α β γ δ hac hbc hbd
    rw [line_mem_parallelClass_diag_iff] at hac hbc hbd ⊢
    obtain ⟨k₁, hak₁, hαk₁⟩ := (isSubparallel_pt_iff_exists_plus hAP B a c α γ).mp hac.2
    obtain ⟨k₂, hbk₂, hβk₂⟩ := (isSubparallel_pt_iff_exists_plus hAP B b c β γ).mp hbc.2
    obtain ⟨k₃, hbk₃, hβk₃⟩ := (isSubparallel_pt_iff_exists_plus hAP B b d β δ).mp hbd.2
    have haα : a ≠ α := by
      intro h
      subst h
      have hcγ : c = γ := hak₁.symm.trans hαk₁
      subst hcγ
      exact hac.1 rfl
    refine ⟨fun heq => haα (pt_inj hAP B heq).1, ?_⟩
    rw [isSubparallel_pt_iff_exists_plus]
    obtain ⟨m, hm, _⟩ := hloop.2.2 k₂ k₃
    refine ⟨(B.toTernar hAP).plus k₁ m, ?_, ?_⟩
    · rw [← hassoc a k₁ m, hak₁, ← hbk₂, hassoc b k₂ m, hm, hbk₃]
    · rw [← hassoc α k₁ m, hαk₁, ← hβk₂, hassoc β k₂ m, hm, hβk₃]
  tfae_have 3 → 2 := by
    intro h3 x y p q s hoy hyq
    by_cases hx0 : B.oDiag hAP = x
    · subst hx0
      have hyp : y = p := by
        rw [line_comm] at hoy
        have h1 := (plus_eq_iff_isSubparallel hAP B (B.oDiag hAP) y p).mpr hoy
        rw [(hloop.1 y).1] at h1
        exact h1
      subst hyp
      have hqs : q = s := by
        obtain ⟨k, h1, h2⟩ := (isSubparallel_pt_iff_exists_plus hAP B y q y s).mp hyq
        exact h1.symm.trans h2
      subst hqs
      rw [isSubparallel_line_diag_iff]
    · by_cases hyp : y = p
      · subst hyp
        have hx0' : x = B.oDiag hAP := by
          rw [line_comm] at hoy
          have h1 := (plus_eq_iff_isSubparallel hAP B x y y).mpr hoy
          have h2 := (hloop.1 y).1
          exact (hloop.2.1 y y).unique h1 h2
        exact absurd hx0'.symm hx0
      · have h1 : line (pt hAP B (B.oDiag hAP) y) (pt hAP B x p) ∈ parallelClass (B.diag hAP) :=
          (line_mem_parallelClass_diag_iff hAP B _ _).mpr
            ⟨fun heq => hx0 (pt_inj hAP B heq).1, hoy⟩
        have h2 : line (pt hAP B y y) (pt hAP B p p) ∈ parallelClass (B.diag hAP) := by
          rw [line_mem_parallelClass_diag_iff]
          refine ⟨fun heq => hyp (pt_inj hAP B heq).1, ?_⟩
          rw [pt_diag, pt_diag]
          exact isSubparallel_of_subset (isFlat_of_isLine (B.isLine_diag hAP) _ y.2 _ p.2)
        have h3' : line (pt hAP B y q) (pt hAP B p s) ∈ parallelClass (B.diag hAP) :=
          (line_mem_parallelClass_diag_iff hAP B _ _).mpr
            ⟨fun heq => hyp (pt_inj hAP B heq).1, hyq⟩
        exact ((line_mem_parallelClass_diag_iff hAP B _ _).mp
          (h3 (B.oDiag hAP) y y q x p p s h1 h2 h3')).2
  tfae_have 2 → 1 := by
    intro h2 x y z
    set p := (B.toTernar hAP).plus x y
    set q := (B.toTernar hAP).plus y z
    set s := (B.toTernar hAP).plus p z
    have hoy : IsSubparallel (line (pt hAP B (B.oDiag hAP) y) (pt hAP B x p)) (B.diag hAP) := by
      rw [line_comm]
      exact (plus_eq_iff_isSubparallel hAP B x y p).mp rfl
    have hoz_yq := (plus_eq_iff_isSubparallel hAP B y z q).mp rfl
    have hoz_ps := (plus_eq_iff_isSubparallel hAP B p z s).mp rfl
    have hyq : IsSubparallel (line (pt hAP B y q) (pt hAP B p s)) (B.diag hAP) := by
      rw [isSubparallel_line_diag_iff] at hoz_yq hoz_ps ⊢
      exact hoz_yq.trans hoz_ps.symm
    have hoq := h2 x y p q s hoy hyq
    rw [line_comm] at hoq
    exact ((plus_eq_iff_isSubparallel hAP B x q s).mpr hoq).symm
  tfae_finish

/-- **Proposition 35.1.6**: Geometric characterization of commutativity of `(Δ, +)`. -/
theorem plus_isComm_tfae (hAP : IsAffinePlane X) (B : AffineBase X) :
    List.TFAE [
      IsCommOp (B.toTernar hAP).plus,
      ∀ x y z : B.diag hAP,
        IsSubparallel (line (pt hAP B (B.oDiag hAP) x) (pt hAP B y z)) (B.diag hAP) ↔
        IsSubparallel (line (pt hAP B (B.oDiag hAP) y) (pt hAP B x z)) (B.diag hAP)
    ] := by
  tfae_have 1 → 2 := by
    intro hcomm x y z
    rw [line_comm (pt hAP B (B.oDiag hAP) x), line_comm (pt hAP B (B.oDiag hAP) y),
      ← plus_eq_iff_isSubparallel, ← plus_eq_iff_isSubparallel, hcomm y x]
  tfae_have 2 → 1 := by
    intro h2 x y
    set z := (B.toTernar hAP).plus x y
    have h1 : IsSubparallel (line (pt hAP B (B.oDiag hAP) y) (pt hAP B x z)) (B.diag hAP) := by
      rw [line_comm]
      exact (plus_eq_iff_isSubparallel hAP B x y z).mp rfl
    have h2' := (h2 x y z).mpr h1
    rw [line_comm] at h2'
    exact ((plus_eq_iff_isSubparallel hAP B y x z).mpr h2').symm
  tfae_finish

/-- **Proposition 35.1.7**: Geometric characterization of Boolean `(Δ, +)`. -/
theorem plus_isBoolean_iff (hAP : IsAffinePlane X) (B : AffineBase X) :
    IsBooleanOp (B.toTernar hAP).plus (B.oDiag hAP) ↔
      ∀ x : B.diag hAP,
        IsParallel
          (line (pt hAP B (B.oDiag hAP) x) (pt hAP B x (B.oDiag hAP)))
          (line (pt hAP B (B.oDiag hAP) (B.oDiag hAP)) (pt hAP B x x)) := by
  constructor
  · intro hB x
    rw [pt_diag, pt_diag]
    exact (B.plus_self_eq_zero_iff hAP x).mp (hB x)
  · intro h x
    have hx := h x
    rw [pt_diag, pt_diag] at hx
    exact (B.plus_self_eq_zero_iff hAP x).mpr hx

/-- **Corollary 35.1.8**: An affine plane of even order with invertible plus loop contains a
Boolean parallelogram. -/
theorem exists_booleanParallelogram_of_even_order_plus_invertible [Finite X]
    (hAP : IsAffinePlane X) (B : AffineBase X)
    (heven : Even (Nat.card (B.diag hAP)))
    (hinv : IsInvertibleOp (B.toTernar hAP).plus (B.oDiag hAP)) :
    (∃ a : B.diag hAP, a ≠ B.oDiag hAP ∧ (B.toTernar hAP).plus a a = B.oDiag hAP) ∧
      ∃ p q r s : X, IsBooleanParallelogram p q r s := by
  have hloop : IsLoop (B.toTernar hAP).plus (B.oDiag hAP) :=
    (B.toTernar hAP).operations_properties.1
  have hL : IsLoopOp (B.toTernar hAP).plus (B.oDiag hAP) :=
    ⟨by simp [IsUnitalOp, hloop.1], fun a b => ⟨hloop.2.2 a b, hloop.2.1 a b⟩⟩
  obtain ⟨a, ha0, haa⟩ := exists_hasOrderTwo_of_even_card hL hinv heven
  refine ⟨⟨a, ha0, haa⟩, pt hAP B (B.oDiag hAP) a, B.o, pt hAP B a (B.oDiag hAP), a.1, ?_⟩
  have hpar_diag : IsParallel
      (line (pt hAP B (B.oDiag hAP) a) (pt hAP B a (B.oDiag hAP))) (line B.o a.1) :=
    (B.plus_self_eq_zero_iff hAP a).mp haa
  have hpt_oa_ne_o : pt hAP B (B.oDiag hAP) a ≠ B.o := fun h =>
    ha0 (pt_inj hAP B (h.trans (pt_diag hAP B (B.oDiag hAP)).symm)).2
  have hpt_ao_ne_o : pt hAP B a (B.oDiag hAP) ≠ B.o := fun h =>
    ha0 (pt_inj hAP B (h.trans (pt_diag hAP B (B.oDiag hAP)).symm)).1
  have hpt_oa_ne_a : pt hAP B (B.oDiag hAP) a ≠ a.1 := by
    intro h
    rw [← pt_diag hAP B a] at h
    exact ha0 (pt_inj hAP B h).1.symm
  have hpt_ao_ne_a : pt hAP B a (B.oDiag hAP) ≠ a.1 := by
    intro h
    rw [← pt_diag hAP B a] at h
    exact ha0 (pt_inj hAP B h).2.symm
  have hline_v1 : line (pt hAP B (B.oDiag hAP) a) B.o = line B.o B.w := by
    have hsp := B.vertLine_spec hAP B.o
    have hvo : B.vertLine hAP B.o = line B.o B.w :=
      parallelThrough_eq_self hAP B.isLine_vertAxis (refl_left B.o B.w)
    rw [← hvo]
    exact hsp.1.line_eq (B.fromCoord_spec hAP (B.oDiag hAP, a)).1 hsp.2.1 hpt_oa_ne_o
  have hline_v2 : line (pt hAP B a (B.oDiag hAP)) a.1 = B.vertLine hAP a.1 := by
    have hsp := B.vertLine_spec hAP a.1
    exact hsp.1.line_eq (B.fromCoord_spec hAP (a, B.oDiag hAP)).1 hsp.2.1 hpt_ao_ne_a
  have hline_h1 : line B.o (pt hAP B a (B.oDiag hAP)) = line B.o B.u := by
    have hsp := B.horizLine_spec hAP B.o
    have hho : B.horizLine hAP B.o = line B.o B.u :=
      parallelThrough_eq_self hAP B.isLine_horizAxis (refl_left B.o B.u)
    rw [← hho]
    exact hsp.1.line_eq hsp.2.1 (B.fromCoord_spec hAP (a, B.oDiag hAP)).2 hpt_ao_ne_o.symm
  have hline_h2 : line (pt hAP B (B.oDiag hAP) a) a.1 = B.horizLine hAP a.1 := by
    have hsp := B.horizLine_spec hAP a.1
    exact hsp.1.line_eq (B.fromCoord_spec hAP (B.oDiag hAP, a)).2 hsp.2.1 hpt_oa_ne_a
  have hv_ne : line B.o B.w ≠ B.vertLine hAP a.1 := by
    intro heq
    have hcx : B.coordX hAP a.1 = B.oDiag hAP := by
      rw [B.coordX_eq_iff, ← heq]
      exact refl_left B.o B.w
    have hcx2 : B.coordX hAP a.1 = a := congrArg Prod.fst (B.coordChart_diag hAP a)
    exact ha0 (hcx2.symm.trans hcx)
  have hh_ne : line B.o B.u ≠ B.horizLine hAP a.1 := by
    intro heq
    have hcy : B.coordY hAP a.1 = B.oDiag hAP := by
      rw [B.coordY_eq_iff, ← heq]
      exact refl_left B.o B.u
    have hcy2 : B.coordY hAP a.1 = a := congrArg Prod.snd (B.coordChart_diag hAP a)
    exact ha0 (hcy2.symm.trans hcy)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hpar_diag⟩
  · rw [hline_v1, hline_v2]
    exact isParallel_symm (B.vertLine_spec hAP a.1).2.2
  · rw [hline_v1, hline_v2]
    exact hv_ne
  · rw [hline_h1, hline_h2]
    exact isParallel_symm (B.horizLine_spec hAP a.1).2.2
  · rw [hline_h1, hline_h2]
    exact hh_ne

end PlusGeom

end Liner
