import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import LeanGeom.Liner.ProjectiveClassifications.LenzBarlottiClass

/-!
# The Central Matrix of a Projective Plane (Chapter 34, §34.10, Part 1)

Formalizes level figures and the central spectrum (Definition 34.10.1), central levelsize and
levelrank (Definition 34.10.7), injectivity of evaluation on `Aut_{p, L}(P)` (Proposition 34.10.2),
divisibility of `|Aut_{p, L}(P)|` in finite projective planes (Corollaries 34.10.3–34.10.4),
recovery of `lenzFigure` and `lenzBarlottiFigure` from level figures (Remark 34.10.6), and the
spectral characterization of finite Pappian projective planes (Proposition 34.10.5).
-/

namespace Liner

open scoped Cardinal

universe u

section CentralMatrixDefs

variable {P : Type u} [Liner P]

/-- Definition 34.10.1: The `κ`-level figure `overline{*}_κ` of a projective plane `P`. -/
def centralLevel (P : Type u) [Liner P] (κ : Cardinal.{u}) : Set (P × DualPlane P) :=
  {x | #(autCentralAxial P x.1 x.2.1) = κ}

/-- Definition 34.10.1: The central spectrum `|Aut_{**}(P)|` of a projective plane `P`. -/
def centralSpectrum (P : Type u) [Liner P] : Set Cardinal.{u} :=
  Set.range (fun x : P × DualPlane P => #(autCentralAxial P x.1 x.2.1))

/-- Natural-number version of `centralLevel` for finite projective planes. -/
noncomputable def centralLevelNat (P : Type u) [Liner P] (n : ℕ) : Set (P × DualPlane P) :=
  {x | Nat.card (autCentralAxial P x.1 x.2.1) = n}

/-- Natural-number version of `centralSpectrum` for finite projective planes. -/
noncomputable def centralSpectrumNat (P : Type u) [Liner P] : Set ℕ :=
  Set.range (fun x : P × DualPlane P => Nat.card (autCentralAxial P x.1 x.2.1))

/-- Definition 34.10.7 (1): The central levelsize at level `κ`. -/
noncomputable def centralLevelSize (P : Type u) [Liner P] (κ : Cardinal.{u}) : Cardinal.{u} :=
  #(centralLevel P κ)

/-- Definition 34.10.7 (2): The central levelrank `(‖dom[overline{*}_κ]‖, ‖rng[overline{*}_κ]‖)`
at level `κ`. -/
noncomputable def centralLevelRank (P : Type u) [Liner P] (hPP : IsProjectivePlane P)
    (κ : Cardinal.{u}) : Cardinal.{u} × Cardinal.{u} :=
  letI := dualLiner hPP
  (rank (Prod.fst '' centralLevel P κ), rank (Prod.snd '' centralLevel P κ))

lemma mem_centralLevelNat_iff {n : ℕ} {x : P × DualPlane P} :
    x ∈ centralLevelNat P n ↔ Nat.card (autCentralAxial P x.1 x.2.1) = n := Iff.rfl

lemma mem_centralSpectrumNat_iff {n : ℕ} :
    n ∈ centralSpectrumNat P ↔
      ∃ (p : P) (L : DualPlane P), Nat.card (autCentralAxial P p L.1) = n := by
  simp only [centralSpectrumNat, Set.mem_range, Prod.exists]

/-- Proposition 34.10.2: For every point-line pair `(p, L)` in a projective plane `P` and every
point `x ∉ {p} ∪ L`, the evaluation map `A ↦ A x` on `Aut_{p, L}(P)` is injective. -/
theorem autCentralAxial_eval_injective (hPP : IsProjectivePlane P) {p : P} {L : Set P}
    (hL : IsLine L) {x : P} (hx : x ∉ insert p L) :
    Function.Injective (fun A : autCentralAxial P p L => A.1 x) := by
  intro A B hAB
  apply Subtype.ext
  have hmem : B.1⁻¹ * A.1 ∈ autCentralAxial P p L :=
    (autCentralAxial P p L).mul_mem ((autCentralAxial P p L).inv_mem B.2) A.2
  have hfix : (B.1⁻¹ * A.1) x = x := by
    dsimp only at hAB
    change B.1.symm (A.1 x) = x
    rw [hAB, B.1.symm_apply_apply]
  have h1 : B.1⁻¹ * A.1 = 1 := by
    by_contra hne
    have hx_in : x ∈ insert p L :=
      (autCentralAxial_fixSet hPP hL hmem hne) ▸ (show x ∈ fixSet (B.1⁻¹ * A.1) from hfix)
    exact hx hx_in
  exact (eq_of_inv_mul_eq_one h1).symm

end CentralMatrixDefs

section FiniteCentralMatrix

variable {P : Type u} [Liner P]

/-- Helper: in a projective plane `P`, for any point `p` and line `L`, there exists a point
`a ∉ insert p L`. -/
lemma IsProjectivePlane.exists_not_mem_insert_line (hPP : IsProjectivePlane P)
    (p : P) {L : Set P} (hL : IsLine L) : ∃ a : P, a ∉ insert p L := by
  by_cases hpL : p ∈ L
  · obtain ⟨a, haL⟩ := hPP.exists_not_mem_line hL
    exact ⟨a, fun | Or.inl h => haL (h ▸ hpL) | Or.inr h => haL h⟩
  · obtain ⟨q, hqL, -⟩ := hL.exists_two_ne
    have hpq : p ≠ q := fun h => hpL (h ▸ hqL)
    obtain ⟨a, ha_pq, hap, haq⟩ := hPP.isLong_three.exists_third_point hpq
    have haL : a ∉ L := fun h => haq ((hPP.existsUnique_inter ⟨p, q, hpq, rfl⟩ hL
      (fun e => hpL (e ▸ refl_left p q))).unique ⟨ha_pq, h⟩ ⟨refl_right p q, hqL⟩)
    exact ⟨a, fun | Or.inl h => hap h | Or.inr h => haL h⟩

open Classical in
/-- Helper: in a finite projective plane `P` of order `n`, for any point-line pair `(p, L)` and
`a ∉ insert p L`, the set `S = line p a \ ({p} ∪ L)` has cardinality `n` if `p ∈ L` and `n - 1`
if `p ∉ L`. -/
lemma card_line_sdiff_insert (hPP : IsProjectivePlane P) [Fintype P] {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {p a : P} {L : Set P} (hL : IsLine L)
    (ha : a ∉ insert p L) :
    (Finset.univ.filter (fun x : P => x ∈ line p a ∧ x ∉ insert p L)).card =
      if p ∈ L then n else n - 1 := by
  classical
  have hap : p ≠ a := fun h => ha (Or.inl h.symm)
  have hcard_line : (Finset.univ.filter (fun x : P => x ∈ line p a)).card = n + 1 := by
    have h1 := hOrd.mk_line ⟨p, a, hap, rfl⟩
    have h2 : #(line p a) = ((Finset.univ.filter (fun x : P => x ∈ line p a)).card :
        Cardinal.{u}) := by
      rw [← Cardinal.mk_coe_finset]
      exact Cardinal.mk_congr
        (Equiv.subtypeEquivRight (fun x => by simp only [Finset.mem_filter, Finset.mem_univ,
          true_and]))
    rw [h2] at h1
    exact_mod_cast h1
  have hne_pa_L : line p a ≠ L := fun e => ha (Or.inr (e ▸ refl_right p a))
  have hp_in : p ∈ Finset.univ.filter (fun x : P => x ∈ line p a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, refl_left p a⟩
  by_cases hpL : p ∈ L
  · rw [ite_eq_left hpL]
    have hfilt : Finset.univ.filter (fun x : P => x ∈ line p a ∧ x ∉ insert p L) =
        (Finset.univ.filter (fun x : P => x ∈ line p a)).erase p := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨hx, hxp, -⟩; exact ⟨hxp, hx⟩
      · rintro ⟨hxp, hx⟩
        refine ⟨hx, hxp, fun hxL => hxp ?_⟩
        exact (hPP.existsUnique_inter ⟨p, a, hap, rfl⟩ hL hne_pa_L).unique
          ⟨hx, hxL⟩ ⟨refl_left p a, hpL⟩
    rw [hfilt, Finset.card_erase_of_mem hp_in, hcard_line]
    omega
  · rw [ite_eq_right hpL]
    obtain ⟨q, ⟨hq_pa, hqL⟩, hqu⟩ := hPP.existsUnique_inter ⟨p, a, hap, rfl⟩ hL hne_pa_L
    have hqp : q ≠ p := fun h => hpL (h ▸ hqL)
    have hfilt : Finset.univ.filter (fun x : P => x ∈ line p a ∧ x ∉ insert p L) =
        ((Finset.univ.filter (fun x : P => x ∈ line p a)).erase p).erase q := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Set.mem_insert_iff, not_or]
      constructor
      · rintro ⟨hx, hxp, hxL⟩; exact ⟨fun h => hxL (h ▸ hqL), hxp, hx⟩
      · rintro ⟨hxq, hxp, hx⟩; exact ⟨hx, hxp, fun hxL => hxq (hqu x ⟨hx, hxL⟩)⟩
    have hq_in : q ∈ (Finset.univ.filter (fun x : P => x ∈ line p a)).erase p := by
      simp [hqp, hq_pa]
    rw [hfilt, Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp_in, hcard_line]
    omega

open Classical in
/-- Corollary 34.10.3: In a finite projective plane `P` of order `n`, for any point-line pair
`(p, L)`:
(1) if `p ∈ L`, then `|Aut_{p, L}(P)| ∣ n`;
(2) if `p ∉ L`, then `|Aut_{p, L}(P)| ∣ n - 1`. -/
theorem card_autCentralAxial_dvd (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {p : P} {L : Set P} (hL : IsLine L) :
    Nat.card (autCentralAxial P p L) ∣ if p ∈ L then n else n - 1 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
    (fun A B h => LinerEquiv.ext (congrFun h))
  have : Fintype (autCentralAxial P p L) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := hPP.exists_not_mem_insert_line p hL
  let S : Finset P := Finset.univ.filter (fun x : P => x ∈ line p a ∧ x ∉ insert p L)
  have hS_card : S.card = if p ∈ L then n else n - 1 := card_line_sdiff_insert hPP hOrd hL ha
  let orb : P → Finset P := fun x => Finset.univ.image (fun A : autCentralAxial P p L => A.1 x)
  have horb_card : ∀ x ∈ S, (orb x).card = Fintype.card (autCentralAxial P p L) := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.card_image_of_injective _ (autCentralAxial_eval_injective hPP hL hx.2),
      Finset.card_univ]
  have horb_sub : ∀ x ∈ S, orb x ⊆ S := by
    intro x hx y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨A, rfl⟩ := hy
    have hxp : x ≠ p := fun h => hx.2 (Or.inl h)
    have hline_px : line p x = line p a := line_eq_of_mem (refl_left p a) hx.1 hxp.symm
    refine ⟨?_, ?_⟩
    · rw [← hline_px, line_comm]
      have : A.1 x ∈ A.1 '' line x p := ⟨x, refl_left x p, rfl⟩
      rwa [A.2.1 x] at this
    · rintro (h | h)
      · exact hxp (A.1.injective (h.trans A.2.1.apply_self.symm))
      · exact hx.2 (Or.inr (A.1.injective (A.2.2 h) ▸ h))
  have horb_eq_or_disj : ∀ x y : P, orb x = orb y ∨ Disjoint (orb x) (orb y) := by
    intro x y
    by_cases hne : (orb x ∩ orb y).Nonempty
    · left
      obtain ⟨z, hz⟩ := hne
      simp only [Finset.mem_inter, orb, Finset.mem_image, Finset.mem_univ, true_and] at hz
      obtain ⟨⟨A, hAx⟩, ⟨B, hBy⟩⟩ := hz
      ext w
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨C, rfl⟩
        refine ⟨C * A⁻¹ * B, ?_⟩
        change C.1 (A.1.symm (B.1 y)) = C.1 x
        rw [hBy, ← hAx, A.1.symm_apply_apply]
      · rintro ⟨C, rfl⟩
        refine ⟨C * B⁻¹ * A, ?_⟩
        change C.1 (B.1.symm (A.1 x)) = C.1 y
        rw [hAx, ← hBy, B.1.symm_apply_apply]
    · right
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have hS_eq : (S.image orb).biUnion id = S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, exists_exists_and_eq_and]
    constructor
    · rintro ⟨y, hyS, hxy⟩; exact horb_sub y hyS hxy
    · intro hxS
      exact ⟨x, hxS, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
  have hpw : ((S.image orb : Finset (Finset P)) : Set (Finset P)).PairwiseDisjoint id := by
    intro O₁ hO₁ O₂ hO₂ hne
    simp only [Finset.mem_coe, Finset.mem_image] at hO₁ hO₂
    obtain ⟨x, _, rfl⟩ := hO₁
    obtain ⟨y, _, rfl⟩ := hO₂
    exact (horb_eq_or_disj x y).resolve_left hne
  have hsum : S.card = (S.image orb).card * Fintype.card (autCentralAxial P p L) := by
    calc S.card
        = ((S.image orb).biUnion id).card := by rw [hS_eq]
      _ = ∑ O ∈ S.image orb, O.card := Finset.card_biUnion hpw
      _ = ∑ _O ∈ S.image orb, Fintype.card (autCentralAxial P p L) := by
          apply Finset.sum_congr rfl
          intro O hO
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hO
          exact horb_card x hxS
      _ = (S.image orb).card * Fintype.card (autCentralAxial P p L) := by
          rw [Finset.sum_const, smul_eq_mul]
  rw [Nat.card_eq_fintype_card, ← hS_card, hsum]
  exact dvd_mul_left _ _

/-- Corollary 34.10.4: Every element of the central spectrum of a finite projective plane of
order `n` divides `n` or `n - 1`. -/
theorem mem_centralSpectrumNat_dvd (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {k : ℕ} (hk : k ∈ centralSpectrumNat P) :
    k ∣ n ∨ k ∣ n - 1 := by
  obtain ⟨p, L, rfl⟩ := mem_centralSpectrumNat_iff.mp hk
  have hd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
  by_cases hpL : p ∈ L.1
  · left; rwa [ite_eq_left hpL] at hd
  · right; rwa [ite_eq_right hpL] at hd

open Classical in
/-- Remark 34.10.6 (characterization): In a finite projective plane `P` of order `n`, `P` is
`(p, L)`-transitive if and only if `|Aut_{p, L}(P)| = n` (when `p ∈ L`) or `n - 1`
(when `p ∉ L`). -/
theorem isPointLineTransitive_iff_card_autCentralAxial (hPP : IsProjectivePlane P) [Finite P]
    {n : ℕ} (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) {p : P} {L : Set P} (hL : IsLine L) :
    IsPointLineTransitive P p L ↔
      Nat.card (autCentralAxial P p L) = if p ∈ L then n else n - 1 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  have : Finite (LinerEquiv P P) := Finite.of_injective (fun A : LinerEquiv P P => (A : P → P))
    (fun A B h => LinerEquiv.ext (congrFun h))
  have : Fintype (autCentralAxial P p L) := Fintype.ofFinite _
  obtain ⟨a, ha⟩ := hPP.exists_not_mem_insert_line p hL
  let S : Finset P := Finset.univ.filter (fun x : P => x ∈ line p a ∧ x ∉ insert p L)
  have hS_card : S.card = if p ∈ L then n else n - 1 := card_line_sdiff_insert hPP hOrd hL ha
  let orb : Finset P := Finset.univ.image (fun A : autCentralAxial P p L => A.1 a)
  have horb_card : orb.card = Fintype.card (autCentralAxial P p L) := by
    rw [Finset.card_image_of_injective _ (autCentralAxial_eval_injective hPP hL ha),
      Finset.card_univ]
  have horb_sub : orb ⊆ S := by
    intro y hy
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨A, rfl⟩ := hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rw [line_comm]
      have : A.1 a ∈ A.1 '' line a p := ⟨a, refl_left a p, rfl⟩
      rwa [A.2.1 a] at this
    · rintro (h | h)
      · exact ha (Or.inl (A.1.injective (h.trans A.2.1.apply_self.symm)))
      · exact ha (Or.inr (A.1.injective (A.2.2 h) ▸ h))
  rw [Nat.card_eq_fintype_card, ← hS_card, ← horb_card]
  constructor
  · intro htr
    have heq : orb = S := by
      apply Finset.Subset.antisymm horb_sub
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨A, hA, hAa⟩ := htr a z ha hz.1 hz.2
      exact Finset.mem_image.mpr ⟨⟨A, hA⟩, Finset.mem_univ _, hAa⟩
    rw [heq]
  · intro hcard
    have heq : orb = S := Finset.eq_of_subset_of_card_le horb_sub hcard.ge
    apply isPointLineTransitive_of_transitive_on_line hPP hL ha
    intro z hz hz_out
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hz_out⟩
    rw [← heq] at hzS
    obtain ⟨A, -, hAa⟩ := Finset.mem_image.mp hzS
    exact ⟨A.1, A.2, hAa⟩

/-- Helper: in a projective plane of order `n`, `2 ≤ n`. -/
lemma two_le_order_of_isProjectivePlane (hPP : IsProjectivePlane P) {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) : 2 ≤ n := by
  obtain ⟨p⟩ := hPP.nonempty
  obtain ⟨L, hL, -⟩ := hPP.exists_line_not_mem p
  have h3 : (3 : Cardinal.{u}) ≤ ((n + 1 : ℕ) : Cardinal.{u}) := by
    rw [← hOrd.mk_line hL]; exact hPP.isLong_three L hL
  have h3' : 3 ≤ n + 1 := by exact_mod_cast h3
  omega

/-- Proposition 34.10.5: A finite projective plane `P` of order `n` is Pappian if and only if
its central spectrum is `{n, n - 1}`. -/
theorem isPappian_iff_centralSpectrumNat_eq (hPP : IsProjectivePlane P) [Finite P] {n : ℕ}
    (hOrd : IsKBalancedWith P 2 (n + 1 : ℕ)) :
    IsPappian P ↔ centralSpectrumNat P = {n, n - 1} := by
  have hn2 : 2 ≤ n := two_le_order_of_isProjectivePlane hPP hOrd
  have hDes_iff_Pap : IsDesarguesian P ↔ IsPappian P := by
    refine ⟨fun hDes => isPappian_of_finite_isDesarguesian_isProaffine_isRegular hDes
      (isProaffine_of_isProjective hPP.isProjective)
      (isRegular_of_isStronglyRegular (isStronglyRegular_of_isProjective hPP.isProjective)),
      fun hPap => ?_⟩
    obtain ⟨p₀⟩ := hPP.nonempty
    obtain ⟨H, hH_line, -⟩ := hPP.exists_line_not_mem p₀
    have hH_hyp : IsHyperplane H Set.univ := (hPP.isHyperplane_iff_isLine H).mpr hH_line
    have hAffReg := isAffine_and_isRegular_sdiff_of_isHyperplane hPP.isProjective hH_hyp
    have hPapH : IsPappian (Set.univ \ H : Set P) :=
      isPappian_sdiff_of_isProjective hPP.isProjective hPap (isFlat_of_isLine hH_line)
    have hDesH : IsDesarguesian (Set.univ \ H : Set P) :=
      isDesarguesian_of_isAffine_hasAffinePappus hAffReg.1 (hasAffinePappus_of_isPappian hPapH)
    have : Nonempty P := ⟨p₀⟩
    exact ((isDesarguesian_projective_threeLong_tfae hPP.isProjective hPP.isLong_three).out 4 1).mp
      (Exists.intro H (And.intro hH_hyp hDesH))
  rw [← hDes_iff_Pap]
  constructor
  · intro hDes
    have htr_all : ∀ (p : P) (L : DualPlane P), IsPointLineTransitive P p L.1 := by
      by_cases h4 : IsLong P 4
      · intro p L
        have hfull := lenzBarlottiFigure_eq_univ_of_isDesarguesian hPP h4 hDes
        exact show (p, L) ∈ lenzBarlottiFigure P from hfull.symm ▸ Set.mem_univ (p, L)
      · exact fun p L => isPointLineTransitive_of_not_isLong_four hPP h4 L.2
    ext k
    simp only [mem_centralSpectrumNat_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, L, rfl⟩
      rw [(isPointLineTransitive_iff_card_autCentralAxial hPP hOrd L.2).mp (htr_all p L)]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · obtain ⟨p⟩ := hPP.nonempty
        obtain ⟨M, hM, -⟩ := hPP.exists_line_not_mem p
        obtain ⟨q, hqM, -⟩ := hM.exists_two_ne
        refine ⟨q, ⟨M, hM⟩, ?_⟩
        rw [(isPointLineTransitive_iff_card_autCentralAxial hPP hOrd hM).mp (htr_all q ⟨M, hM⟩),
          ite_eq_left hqM]
      · obtain ⟨p⟩ := hPP.nonempty
        obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
        refine ⟨p, ⟨M, hM⟩, ?_⟩
        rw [(isPointLineTransitive_iff_card_autCentralAxial hPP hOrd hM).mp (htr_all p ⟨M, hM⟩),
          ite_eq_right hpM]
  · intro hspec
    by_cases h4 : IsLong P 4
    · have h3le : 3 ≤ n := by
        obtain ⟨p⟩ := hPP.nonempty
        obtain ⟨L, hL, -⟩ := hPP.exists_line_not_mem p
        have h4L : (4 : Cardinal.{u}) ≤ ((n + 1 : ℕ) : Cardinal.{u}) := by
          rw [← hOrd.mk_line hL]; exact h4 L hL
        have h4' : 4 ≤ n + 1 := by exact_mod_cast h4L
        omega
      have hfull : lenzBarlottiFigure P = Set.univ := by
        ext ⟨p, L⟩
        simp only [mem_lenzBarlottiFigure_iff, Set.mem_univ, iff_true]
        rw [isPointLineTransitive_iff_card_autCentralAxial hPP hOrd L.2]
        have hk_mem : Nat.card (autCentralAxial P p L.1) ∈ ({n, n - 1} : Set ℕ) := by
          rw [← hspec]; exact mem_centralSpectrumNat_iff.mpr ⟨p, L, rfl⟩
        have hdvd := card_autCentralAxial_dvd hPP hOrd (p := p) L.2
        rcases hk_mem with hk | hk
        · by_cases hpL : p ∈ L.1
          · rw [ite_eq_left hpL]; exact hk
          · rw [ite_eq_right hpL, hk] at hdvd
            have hle : n ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
            omega
        · by_cases hpL : p ∈ L.1
          · rw [ite_eq_left hpL, hk] at hdvd
            obtain ⟨q, hq⟩ := hdvd
            have hq2 : 2 ≤ q := by
              by_contra hlt; push Not at hlt
              interval_cases q <;> omega
            have hge : (n - 1) * 2 ≤ (n - 1) * q := Nat.mul_le_mul_left _ hq2
            omega
          · rw [ite_eq_right hpL]; exact hk
      obtain ⟨B, hC⟩ := (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mp hfull
      exact ((B.ternar_isCorps_tfae hPP h4).out 1 3).mp hC
    · exact isDesarguesian_of_not_isLong_four hPP h4

end FiniteCentralMatrix

end Liner
