import LeanGeom.Liner.ProjectiveClassifications.SpreadBridge

/-!
# The INXT Classification of Affine Planes (Chapter 33, §33.8)

Formalizes the translation-shear-central-scale rank `inxtRank` (Definition 33.8.1) and
Theorem 33.8.2 (deduced from the Lenz–Barlotti classification, Theorem 34.9.1, by
analyzing the position of the horizon line `H = ∂X` in `SpreadCompletion X`).

> **Book Errata (Theorem 33.8.2):**
> Two of the 25 cases listed in the textbook are impossible:
> - Case (12): `02000` with `INXT = δ` contradicts Theorem 33.4.2 (`δ ⊆ N_X` implies `δ ∈ I_X`).
> - Case (18): `12200` with `INXT = {δ} ∪ δ ∪ L` is impossible (`(L, H)`-transitivity implies
>   `(H, L)`-transitivity, upgrading it to Case (19) `12221`).
> Thus there are 23 realizable `INXT` types.
-/

namespace Liner

open scoped Cardinal

universe u

section INXTDefs

variable {X : Type u} [Liner X]

/-- Definition 33.8.1: The translation-shear-central-scale rank `(i, n, x, d, r)` of an
affine plane `X`. -/
noncomputable def inxtRank (X : Type u) [Liner X] : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (translationRank X, shearRank X, centralRank X,
    (hyperscaleTraceRank X).1, (hyperscaleTraceRank X).2)

/-- The 23 realizable INXT types of affine planes (Theorem 33.8.2, numbered as in the book). -/
inductive INXTType
  | c01_00000      -- (1)  00000: ∅
  | c02_00011      -- (2)  00011: {(δ, L)}
  | c03_00022_two  -- (3)  00022: {(L_‖, Λ), (Λ_‖, L)}
  | c04_00022_inv  -- (4)  00022: order 9, involution on ℒ_p
  | c05_00022_diag -- (5)  00022: bijection ∂X \ {δ} → δ
  | c06_00100      -- (6)  00100: {p}
  | c07_00111      -- (7)  00111: {p} ∪ {(δ, L)} with p ∈ L
  | c08_00122      -- (8)  00122: {p} ∪ {(L_‖, Λ), (Λ_‖, L)} with p ∈ L ∩ Λ
  | c09_01000      -- (9)  01000: {L}
  | c10_01100      -- (10) 01100: {L} ∪ {p} with p ∈ L
  | c11_01112      -- (11) 01112: {V} ∪ {p} ∪ ({v} × (ℒ_p \ v))
  | c13_02000      -- (13) 02000: ℒ_p
  | c14_02100      -- (14) 02100: ℒ_p ∪ {p}
  | c15_10000      -- (15) 10000: {δ}
  | c16_10011      -- (16) 10011: {v} ∪ {(h, V)} with V ∈ v
  | c17_12000      -- (17) 12000: {δ} ∪ δ
  | c19_12221      -- (19) 12221: {v} ∪ v ∪ V ∪ ((∂X \ {v}) × {V})
  | c20_20000      -- (20) 20000: ∂X
  | c21_20023_grid -- (21) 20023: ∂X ∪ ({v} × h) ∪ ({h} × v)
  | c22_20023_inv  -- (22) 20023: order 9, ∂X ∪ {(δ, L) | L ∈ φ(δ)}
  | c23_22000      -- (23) 22000: ∂X ∪ δ
  | c24_23000      -- (24) 23000: ∂X ∪ ℒ_X
  | c25_23323      -- (25) 23323: ∂X ∪ ℒ_X ∪ X ∪ {(δ, L) | L ∉ δ}
  deriving DecidableEq

/-- The exact rank and trace shapes for each of the 23 realizable INXT types (Theorem 33.8.2). -/
def HasINXTType (X : Type u) [Liner X] (hAP : IsAffinePlane X) : INXTType → Prop
  | .c01_00000 =>
      inxtRank X = (0, 0, 0, 0, 0) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c02_00011 =>
      inxtRank X = (0, 0, 0, 1, 1) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      ∃ (d : Boundary X) (L : Set X), IsLine L ∧ L ∉ d.1 ∧ hyperscaleTrace X = {(d, L)}
  | .c03_00022_two =>
      inxtRank X = (0, 0, 0, 2, 2) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      ∃ (L Λ : Set X) (hL : IsLine L) (hΛ : IsLine Λ),
        Concurrent L Λ ∧ hyperscaleTrace X = {(hAP.direction hL, Λ), (hAP.direction hΛ, L)}
  | .c04_00022_inv =>
      inxtRank X = (0, 0, 0, 2, 2) ∧ IsKBalancedWith X 2 9 ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      ∃ (p : X) (φ : {L : Set X // L ∈ linePencil p} → {L : Set X // L ∈ linePencil p}),
        Function.Involutive φ ∧ (∀ L, φ L ≠ L) ∧
        hyperscaleTrace X = {q | ∃ L : {L : Set X // L ∈ linePencil p},
          q = (hAP.direction L.2.1, (φ L).1)}
  | .c05_00022_diag =>
      inxtRank X = (0, 0, 0, 2, 2) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      ∃ d : Boundary X, IsRelFun (hyperscaleTrace X) ∧ IsRelInj (hyperscaleTrace X) ∧
        Prod.fst '' hyperscaleTrace X = {a | a ≠ d} ∧ Prod.snd '' hyperscaleTrace X = d.1
  | .c06_00100 =>
      inxtRank X = (0, 0, 1, 0, 0) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧
      (∃ p : X, centralTrace X = {p}) ∧ hyperscaleTrace X = ∅
  | .c07_00111 =>
      inxtRank X = (0, 0, 1, 1, 1) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧
      ∃ (d : Boundary X) (L : Set X) (p : X), IsLine L ∧ L ∉ d.1 ∧ p ∈ L ∧
        centralTrace X = {p} ∧ hyperscaleTrace X = {(d, L)}
  | .c08_00122 =>
      inxtRank X = (0, 0, 1, 2, 2) ∧
      translationTrace X = ∅ ∧ shearTrace X = ∅ ∧
      ∃ (L Λ : Set X) (hL : IsLine L) (hΛ : IsLine Λ) (p : X),
        Concurrent L Λ ∧ p ∈ L ∧ p ∈ Λ ∧
        centralTrace X = {p} ∧ hyperscaleTrace X = {(hAP.direction hL, Λ), (hAP.direction hΛ, L)}
  | .c09_01000 =>
      inxtRank X = (0, 1, 0, 0, 0) ∧
      translationTrace X = ∅ ∧ (∃ L : Set X, IsLine L ∧ shearTrace X = {L}) ∧
      centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c10_01100 =>
      inxtRank X = (0, 1, 1, 0, 0) ∧
      translationTrace X = ∅ ∧
      (∃ (L : Set X) (p : X), IsLine L ∧ p ∈ L ∧ shearTrace X = {L} ∧ centralTrace X = {p}) ∧
      hyperscaleTrace X = ∅
  | .c11_01112 =>
      inxtRank X = (0, 1, 1, 1, 2) ∧
      translationTrace X = ∅ ∧
      ∃ (v : Boundary X) (V : Set X) (p : X), V ∈ v.1 ∧ p ∈ V ∧
        shearTrace X = {V} ∧ centralTrace X = {p} ∧
        hyperscaleTrace X = {q | q.1 = v ∧ q.2 ∈ linePencil p ∧ q.2 ∉ v.1}
  | .c13_02000 =>
      inxtRank X = (0, 2, 0, 0, 0) ∧
      translationTrace X = ∅ ∧ (∃ p : X, shearTrace X = linePencil p) ∧
      centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c14_02100 =>
      inxtRank X = (0, 2, 1, 0, 0) ∧
      translationTrace X = ∅ ∧
      (∃ p : X, shearTrace X = linePencil p ∧ centralTrace X = {p}) ∧
      hyperscaleTrace X = ∅
  | .c15_10000 =>
      inxtRank X = (1, 0, 0, 0, 0) ∧
      (∃ d : Boundary X, translationTrace X = {d}) ∧
      shearTrace X = ∅ ∧ centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c16_10011 =>
      inxtRank X = (1, 0, 0, 1, 1) ∧
      ∃ (h v : Boundary X) (V : Set X), h ≠ v ∧ V ∈ v.1 ∧
        translationTrace X = {v} ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
        hyperscaleTrace X = {(h, V)}
  | .c17_12000 =>
      inxtRank X = (1, 2, 0, 0, 0) ∧
      (∃ d : Boundary X, translationTrace X = {d} ∧ shearTrace X = d.1) ∧
      centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c19_12221 =>
      inxtRank X = (1, 2, 2, 2, 1) ∧
      ∃ (v : Boundary X) (V : Set X), V ∈ v.1 ∧
        translationTrace X = {v} ∧ shearTrace X = v.1 ∧ centralTrace X = V ∧
        hyperscaleTrace X = {q | q.1 ≠ v ∧ q.2 = V}
  | .c20_20000 =>
      inxtRank X = (2, 0, 0, 0, 0) ∧
      translationTrace X = Set.univ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      hyperscaleTrace X = ∅
  | .c21_20023_grid =>
      inxtRank X = (2, 0, 0, 2, 3) ∧
      translationTrace X = Set.univ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      ∃ (h v : Boundary X), h ≠ v ∧
        hyperscaleTrace X = {q | (q.1 = v ∧ q.2 ∈ h.1) ∨ (q.1 = h ∧ q.2 ∈ v.1)}
  | .c22_20023_inv =>
      inxtRank X = (2, 0, 0, 2, 3) ∧ IsKBalancedWith X 2 9 ∧
      translationTrace X = Set.univ ∧ shearTrace X = ∅ ∧ centralTrace X = ∅ ∧
      ∃ φ : Boundary X → Boundary X, Function.Involutive φ ∧ (∀ d, φ d ≠ d) ∧
        hyperscaleTrace X = {q | q.2 ∈ (φ q.1).1}
  | .c23_22000 =>
      inxtRank X = (2, 2, 0, 0, 0) ∧
      translationTrace X = Set.univ ∧ (∃ d : Boundary X, shearTrace X = d.1) ∧
      centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c24_23000 =>
      inxtRank X = (2, 3, 0, 0, 0) ∧
      translationTrace X = Set.univ ∧ shearTrace X = allLines X ∧
      centralTrace X = ∅ ∧ hyperscaleTrace X = ∅
  | .c25_23323 =>
      inxtRank X = (2, 3, 3, 2, 3) ∧
      translationTrace X = Set.univ ∧ shearTrace X = allLines X ∧
      centralTrace X = Set.univ ∧ hyperscaleTrace X = {q | IsLine q.2 ∧ q.2 ∉ q.1.1}

end INXTDefs

section Helpers

variable {X : Type u} [Liner X]

private lemma dirFamilyRank_empty : dirFamilyRank (∅ : Set (Boundary X)) = 0 :=
  (dirFamilyRank_eq_zero_iff _).mpr rfl

private lemma lineFamilyRank_empty : lineFamilyRank (∅ : Set (Set X)) = 0 :=
  (lineFamilyRank_eq_zero_iff _).mpr rfl

private lemma pointSetRank_empty : pointSetRank (∅ : Set X) = 0 :=
  (pointSetRank_eq_zero_iff _).mpr rfl

private lemma dirFamilyRank_univ (hAP : IsAffinePlane X) :
    dirFamilyRank (Set.univ : Set (Boundary X)) = 2 := by
  rw [dirFamilyRank_eq_two_iff]
  obtain ⟨B⟩ := hAP.exists_base
  obtain ⟨d₁, d₂, -, -, -, -, h12, -⟩ :=
    exists_three_boundary_ne hAP (hAP.direction B.isLine_horizAxis)
  exact ⟨d₁, Set.mem_univ _, d₂, Set.mem_univ _, h12⟩

private lemma dirFamilyRank_compl_singleton (hAP : IsAffinePlane X) (d : Boundary X) :
    dirFamilyRank {a : Boundary X | a ≠ d} = 2 := by
  rw [dirFamilyRank_eq_two_iff]
  obtain ⟨d₁, d₂, -, h1, h2, -, h12, -⟩ := exists_three_boundary_ne hAP d
  exact ⟨d₁, h1, d₂, h2, h12⟩

private lemma dirFamilyRank_pair {d₁ d₂ : Boundary X} (h : d₁ ≠ d₂) :
    dirFamilyRank ({d₁, d₂} : Set (Boundary X)) = 2 := by
  rw [dirFamilyRank_eq_two_iff]
  exact ⟨d₁, Or.inl rfl, d₂, Or.inr rfl, h⟩

private lemma isKBalancedWith_nine_of_spread_ten (hAP : IsAffinePlane X)
    (h10 : letI := spreadCompletionLiner hAP.isKRanked_three
      IsKBalancedWith (SpreadCompletion X) 2 10) :
    IsKBalancedWith X 2 9 := by
  let := spreadCompletionLiner hAP.isKRanked_three
  rw [isKBalancedWith_two_iff]
  intro L hL
  have hmk : #((hAP.barLine L hL).1) = 10 := h10.mk_line (hAP.barLine L hL).2
  have hbar : (hAP.barLine L hL).1 \ {Sum.inr (hAP.direction hL)} = Sum.inl '' L := by
    ext z; simp only [IsAffinePlane.barLine, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨rfl | ⟨x, hx, rfl⟩, hne⟩
      · exact absurd rfl hne
      · exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Or.inr ⟨x, hx, rfl⟩, fun e => nomatch e⟩
  have h1 : #(Sum.inl '' L : Set (SpreadCompletion X)) = cardSubOne 10 := by
    rw [← hbar, mk_sdiff_singleton_eq_sub_one (Or.inl rfl), hmk]
  rw [Cardinal.mk_image_eq Sum.inl_injective] at h1
  rw [h1]; exact cardSubOne_nat 10

private lemma mk_c01 (hAP : IsAffinePlane X)
    (hI : translationTrace X = ∅) (hN : shearTrace X = ∅)
    (hX : centralTrace X = ∅) (hT : hyperscaleTrace X = ∅) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  refine ⟨.c01_00000, ?_, hI, hN, hX, hT⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty]

private lemma mk_c02 (hAP : IsAffinePlane X) (d : Boundary X) (L : Set X) (hL : IsLine L)
    (hLd : L ∉ d.1) (hI : translationTrace X = ∅) (hN : shearTrace X = ∅)
    (hX : centralTrace X = ∅) (hT : hyperscaleTrace X = {(d, L)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  refine ⟨.c02_00011, ?_, hI, hN, hX, d, L, hL, hLd, hT⟩
  have hfst : Prod.fst '' hyperscaleTrace X = {d} := by rw [hT]; simp
  have hsnd : Prod.snd '' hyperscaleTrace X = {L} := by rw [hT]; simp
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hfst, hsnd, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
    (dirFamilyRank_eq_one_iff _).mpr ⟨d, rfl⟩, (lineFamilyRank_eq_one_iff _).mpr ⟨L, hL, rfl⟩]

private lemma mk_c06 (hAP : IsAffinePlane X) (p : X)
    (hI : translationTrace X = ∅) (hN : shearTrace X = ∅)
    (hX : centralTrace X = {p}) (hT : hyperscaleTrace X = ∅) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  refine ⟨.c06_00100, ?_, hI, hN, ⟨p, hX⟩, hT⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_empty,
    (pointSetRank_eq_one_iff _).mpr ⟨p, rfl⟩]

private lemma mk_c09 (hAP : IsAffinePlane X) (L : Set X) (hL : IsLine L)
    (hI : translationTrace X = ∅) (hN : shearTrace X = {L})
    (hX : centralTrace X = ∅) (hT : hyperscaleTrace X = ∅) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  refine ⟨.c09_01000, ?_, hI, ⟨L, hL, hN⟩, hX, hT⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
    (lineFamilyRank_eq_one_iff _).mpr ⟨L, hL, rfl⟩]

private lemma mk_c15 (hAP : IsAffinePlane X) (d : Boundary X)
    (hI : translationTrace X = {d}) (hN : shearTrace X = ∅)
    (hX : centralTrace X = ∅) (hT : hyperscaleTrace X = ∅) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  refine ⟨.c15_10000, ?_, ⟨d, hI⟩, hN, hX, hT⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
    (dirFamilyRank_eq_one_iff _).mpr ⟨d, rfl⟩]

private lemma mk_c17 (hAP : IsAffinePlane X) (d : Boundary X)
    (hI : translationTrace X = {d}) (hN : shearTrace X = d.1)
    (hX : centralTrace X = ∅) (hT : hyperscaleTrace X = ∅) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  refine ⟨.c17_12000, ?_, ⟨d, hI, hN⟩, hX, hT⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
    (dirFamilyRank_eq_one_iff _).mpr ⟨d, rfl⟩, lineFamilyRank_dir hAP d]

end Helpers

section Cases

variable {X : Type u} [Liner X]

private lemma case_emptyEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      lenzBarlottiFigure (SpreadCompletion X) = ∅) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  apply mk_c01 hAP
  · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hlb]; simp
  · ext L; simp only [Set.mem_empty_iff_false, iff_false]
    intro hL; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hL.1).mpr hL
    rw [hlb] at h1; exact h1
  · ext p; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hlb]; simp
  · ext ⟨d, L⟩; simp only [Set.mem_empty_iff_false, iff_false]
    intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
    rw [hlb] at h1; exact h1

private lemma case_emptyPoint (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L : DualPlane (SpreadCompletion X)),
        p ∉ L.1 ∧ lenzBarlottiFigure (SpreadCompletion X) = {(p, L)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨p, L, hpL, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · cases p with
    | inr d => exact absurd ⟨d, rfl⟩ hpL
    | inl p₀ =>
      apply mk_c06 hAP p₀
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; simp
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1; exact hAP.barLine_ne_horizon hM.1 (congrArg Prod.snd h1)
      · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]; simp
      · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
        rw [hfig] at h1; exact hAP.barLine_ne_horizon h.1 (congrArg Prod.snd h1)
  · cases p with
    | inr d =>
      have hL₀d : L₀ ∉ d.1 := fun h =>
        hpL (Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem h).symm))
      apply mk_c02 hAP d L₀ hL₀ hL₀d
      · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm]
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        have hML : M = L₀ := hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1)
        have hdir : hAP.direction hM.1 = d := Sum.inr.inj (congrArg Prod.fst h1)
        exact hL₀d (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
      · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp
      · ext ⟨d', M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro h
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
            hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)⟩
        · rintro ⟨rfl, rfl⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d).mp
            (by rw [hfig]; rfl)
    | inl p₀ =>
      apply mk_c01 hAP
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; simp
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        simp [hfig] at h1
      · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm]
      · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
        simp [hfig] at h1

private lemma case_emptyTwo (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p q : SpreadCompletion X) (L Λ : DualPlane (SpreadCompletion X)),
        p ∈ Λ.1 ∧ p ∉ L.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧
        lenzBarlottiFigure (SpreadCompletion X) = {(p, L), (q, Λ)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨p, q, L, Λ, hpΛ, hpL, hqL, hqΛ, hfig⟩ := hlb
  have hcase_H : ∀ (p' q' : SpreadCompletion X) (Λ' : DualPlane (SpreadCompletion X)),
      p' ∈ Λ'.1 → p' ∉ H.1 → q' ∈ H.1 → q' ∉ Λ'.1 →
      lenzBarlottiFigure (SpreadCompletion X) = {(p', H), (q', Λ')} →
      ∃ t : INXTType, HasINXTType X hAP t := by
    intro p' q' Λ' hp'Λ' hp'H hq'H hq'Λ' hfig'
    cases p' with
    | inr d => exact absurd ⟨d, rfl⟩ hp'H
    | inl p₀ =>
      cases q' with
      | inl x => rcases hq'H with ⟨d, hd⟩; cases hd
      | inr d =>
        rcases hAP.dualPlane_eq_horizon_or_barLine Λ' with rfl | ⟨Λ₀, hΛ₀, rfl⟩
        · exact absurd hp'Λ' hp'H
        · have hp₀Λ₀ : p₀ ∈ Λ₀ := (hAP.mem_barLine_inl_iff hΛ₀ p₀).mp hp'Λ'
          have hΛ₀d : Λ₀ ∉ d.1 := fun h =>
            hq'Λ' (Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem h).symm))
          have hI : translationTrace X = ∅ := by
            ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig']
            simp [(hAP.barLine_ne_horizon hΛ₀).symm]
          have hN : shearTrace X = ∅ := by
            ext M; simp only [Set.mem_empty_iff_false, iff_false]
            intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
            rw [hfig'] at h1
            rcases h1 with h1 | h1
            · exact hAP.barLine_ne_horizon hM.1 (congrArg Prod.snd h1)
            · have hML : M = Λ₀ := hAP.barLine_injective hM.1 hΛ₀ (congrArg Prod.snd h1)
              have hdir : hAP.direction hM.1 = d := Sum.inr.inj (congrArg Prod.fst h1)
              exact hΛ₀d (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
          have hX : centralTrace X = {p₀} := by
            ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig']
            simp [H, (hAP.barLine_ne_horizon hΛ₀).symm]
          have hT : hyperscaleTrace X = {(d, Λ₀)} := by
            ext ⟨d', M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
            constructor
            · intro h
              have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
              rw [hfig'] at h1
              rcases h1 with h1 | h1
              · exact absurd (congrArg Prod.snd h1) (hAP.barLine_ne_horizon h.1)
              · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
                  hAP.barLine_injective h.1 hΛ₀ (congrArg Prod.snd h1)⟩
            · rintro ⟨rfl, rfl⟩
              exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hΛ₀ hΛ₀d).mp
                (by rw [hfig']; exact Or.inr rfl)
          refine ⟨.c07_00111, ?_, hI, hN, d, Λ₀, p₀, hΛ₀, hΛ₀d, hp₀Λ₀, hX, hT⟩
          have hfst : Prod.fst '' hyperscaleTrace X = {d} := by rw [hT]; simp
          have hsnd : Prod.snd '' hyperscaleTrace X = {Λ₀} := by rw [hT]; simp
          simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
            hI, hN, hX, hfst, hsnd, dirFamilyRank_empty, lineFamilyRank_empty,
            (pointSetRank_eq_one_iff _).mpr ⟨p₀, rfl⟩,
            (dirFamilyRank_eq_one_iff _).mpr ⟨d, rfl⟩,
            (lineFamilyRank_eq_one_iff _).mpr ⟨Λ₀, hΛ₀, rfl⟩]
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · exact hcase_H p q Λ hpΛ hpL hqL hqΛ hfig
  rcases hAP.dualPlane_eq_horizon_or_barLine Λ with rfl | ⟨Λ₀, hΛ₀, rfl⟩
  · exact hcase_H q p (hAP.barLine L₀ hL₀) hqL hqΛ hpΛ hpL (by rw [hfig, Set.pair_comm])
  cases p with
  | inr d₁ =>
    have hd₁ : d₁ = hAP.direction hΛ₀ := (hAP.mem_barLine_inr_iff hΛ₀ d₁).mp hpΛ
    have hL₀d₁ : L₀ ∉ d₁.1 := fun h =>
      hpL (Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem h).symm))
    cases q with
    | inr d₂ =>
      have hd₂ : d₂ = hAP.direction hL₀ := (hAP.mem_barLine_inr_iff hL₀ d₂).mp hqL
      have hΛ₀d₂ : Λ₀ ∉ d₂.1 := fun h =>
        hqΛ (Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem h).symm))
      have hd₁₂ : d₁ ≠ d₂ := fun e => hL₀d₁ (e ▸ hd₂ ▸ hAP.mem_direction_self hL₀)
      have hconc : Concurrent L₀ Λ₀ := by
        have hnotpar : ¬ IsParallel L₀ Λ₀ := fun hpar =>
          hd₁₂ (hd₁.trans (((hAP.direction_eq_iff hL₀ hΛ₀).mpr hpar).symm.trans hd₂.symm))
        have hne : L₀ ≠ Λ₀ := fun e => hnotpar (e ▸ isParallel_refl L₀)
        have hinter : (L₀ ∩ Λ₀).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hnotpar ((hAP.isParallel_iff hL₀ hΛ₀).mpr (Or.inr hemp))
        exact Concurrent.of_inter_nonempty_ne hL₀ hΛ₀ hne hinter
      have hI : translationTrace X = ∅ := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
      have hN : shearTrace X = ∅ := by
        ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with h1 | h1
        · have hML := hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1)
          have hdir := Sum.inr.inj (congrArg Prod.fst h1)
          exact hL₀d₁ (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
        · have hML := hAP.barLine_injective hM.1 hΛ₀ (congrArg Prod.snd h1)
          have hdir := Sum.inr.inj (congrArg Prod.fst h1)
          exact hΛ₀d₂ (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
      have hX : centralTrace X = ∅ := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp
      have hT : hyperscaleTrace X = {(hAP.direction hL₀, Λ₀), (hAP.direction hΛ₀, L₀)} := by
        ext ⟨d, M⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro h
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          rcases h1 with h1 | h1
          · exact Or.inr ⟨(Sum.inr.inj (congrArg Prod.fst h1)).trans hd₁,
              hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)⟩
          · exact Or.inl ⟨(Sum.inr.inj (congrArg Prod.fst h1)).trans hd₂,
              hAP.barLine_injective h.1 hΛ₀ (congrArg Prod.snd h1)⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hΛ₀ (hd₂ ▸ hΛ₀d₂)).mp
              (by rw [hfig, hd₂]; exact Or.inr rfl)
          · exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ (hd₁ ▸ hL₀d₁)).mp
              (by rw [hfig, hd₁]; exact Or.inl rfl)
      refine ⟨.c03_00022_two, ?_, hI, hN, hX, L₀, Λ₀, hL₀, hΛ₀, hconc, hT⟩
      have hfst : Prod.fst '' hyperscaleTrace X = {hAP.direction hL₀, hAP.direction hΛ₀} := by
        rw [hT]; ext z; simp
      have hsnd : Prod.snd '' hyperscaleTrace X = {L₀, Λ₀} := by
        rw [hT]; ext z; simp [or_comm]
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hfst, hsnd, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
        dirFamilyRank_pair (hd₁ ▸ hd₂ ▸ hd₁₂.symm), lineFamilyRank_pair_concurrent hconc]
    | inl q₀ =>
      apply mk_c02 hAP d₁ L₀ hL₀ hL₀d₁
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with h1 | h1
        · have hML := hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1)
          have hdir := Sum.inr.inj (congrArg Prod.fst h1)
          exact hL₀d₁ (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
        · simp at h1
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
      · ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro h
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          rcases h1 with h1 | h1
          · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
              hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)⟩
          · simp at h1
        · rintro ⟨rfl, rfl⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d₁).mp
            (by rw [hfig]; exact Or.inl rfl)
  | inl p₀ =>
    cases q with
    | inr d₂ =>
      have hΛ₀d₂ : Λ₀ ∉ d₂.1 := fun h =>
        hqΛ (Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem h).symm))
      apply mk_c02 hAP d₂ Λ₀ hΛ₀ hΛ₀d₂
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with h1 | h1
        · simp at h1
        · have hML := hAP.barLine_injective hM.1 hΛ₀ (congrArg Prod.snd h1)
          have hdir := Sum.inr.inj (congrArg Prod.fst h1)
          exact hΛ₀d₂ (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
      · ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro h
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          rcases h1 with h1 | h1
          · simp at h1
          · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
              hAP.barLine_injective h.1 hΛ₀ (congrArg Prod.snd h1)⟩
        · rintro ⟨rfl, rfl⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hΛ₀ hΛ₀d₂).mp
            (by rw [hfig]; exact Or.inr rfl)
    | inl q₀ =>
      apply mk_c01 hAP
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with h1 | h1 <;> simp at h1
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
      · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
        rw [hfig] at h1
        rcases h1 with h1 | h1 <;> simp at h1

private lemma case_emptyTri (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (a b c : SpreadCompletion X) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
        c ∉ line a b ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {(a, ⟨line b c, ⟨b, c, hbc, rfl⟩⟩),
           (b, ⟨line a c, ⟨a, c, hac, rfl⟩⟩),
           (c, ⟨line a b, ⟨a, b, hab, rfl⟩⟩)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨a, b, c, hab, hac, hbc, hc_ab, hfig⟩ := hlb
  have hcase_two : ∀ (d₁ d₂ : Boundary X) (p₀ : X), d₁ ≠ d₂ →
      lenzBarlottiFigure (SpreadCompletion X) =
        {(Sum.inr d₁, ⟨line (Sum.inr d₂) (Sum.inl p₀),
            ⟨Sum.inr d₂, Sum.inl p₀, (fun e => nomatch e), rfl⟩⟩),
         (Sum.inr d₂, ⟨line (Sum.inr d₁) (Sum.inl p₀),
            ⟨Sum.inr d₁, Sum.inl p₀, (fun e => nomatch e), rfl⟩⟩),
         (Sum.inl p₀, H)} →
      ∃ t : INXTType, HasINXTType X hAP t := by
    intro d₁ d₂ p₀ hd₁₂ hfig'
    obtain ⟨L₁, ⟨hL₁d₁, hp₀L₁⟩, -⟩ := d₁.isSpread.2 p₀
    obtain ⟨L₂, ⟨hL₂d₂, hp₀L₂⟩, -⟩ := d₂.isSpread.2 p₀
    have hL₁ : IsLine L₁ := d₁.isSpread.1 L₁ hL₁d₁
    have hL₂ : IsLine L₂ := d₂.isSpread.1 L₂ hL₂d₂
    have hdir₁ : hAP.direction hL₁ = d₁ := hAP.direction_eq_of_mem hL₁d₁
    have hdir₂ : hAP.direction hL₂ = d₂ := hAP.direction_eq_of_mem hL₂d₂
    have hbar₁ : (⟨line (Sum.inr d₁) (Sum.inl p₀),
        ⟨Sum.inr d₁, Sum.inl p₀, (fun e => nomatch e), rfl⟩⟩ :
        DualPlane (SpreadCompletion X)) = hAP.barLine L₁ hL₁ :=
      Subtype.ext ((hAP.barLine L₁ hL₁).2.line_eq (Or.inl (congrArg Sum.inr hdir₁.symm))
        (Or.inr ⟨p₀, hp₀L₁, rfl⟩) (fun e => nomatch e))
    have hbar₂ : (⟨line (Sum.inr d₂) (Sum.inl p₀),
        ⟨Sum.inr d₂, Sum.inl p₀, (fun e => nomatch e), rfl⟩⟩ :
        DualPlane (SpreadCompletion X)) = hAP.barLine L₂ hL₂ :=
      Subtype.ext ((hAP.barLine L₂ hL₂).2.line_eq (Or.inl (congrArg Sum.inr hdir₂.symm))
        (Or.inr ⟨p₀, hp₀L₂, rfl⟩) (fun e => nomatch e))
    rw [hbar₁, hbar₂] at hfig'
    have hL₁d₂ : L₁ ∉ d₂.1 := fun h => hd₁₂ (hdir₁.symm.trans (hAP.direction_eq_of_mem h))
    have hL₂d₁ : L₂ ∉ d₁.1 := fun h => hd₁₂ ((hAP.direction_eq_of_mem h).symm.trans hdir₂)
    have hconc : Concurrent L₁ L₂ :=
      Concurrent.of_inter_nonempty_ne hL₁ hL₂ (fun e => hL₁d₂ (e ▸ hL₂d₂)) ⟨p₀, hp₀L₁, hp₀L₂⟩
    have hI : translationTrace X = ∅ := by
      ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig']
      simp [(hAP.barLine_ne_horizon hL₁).symm, (hAP.barLine_ne_horizon hL₂).symm]
    have hN : shearTrace X = ∅ := by
      ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig'] at h1
      rcases h1 with h1 | h1 | h1
      · exact hL₂d₁ (hAP.barLine_injective hM.1 hL₂ (congrArg Prod.snd h1) ▸
          Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
      · exact hL₁d₂ (hAP.barLine_injective hM.1 hL₁ (congrArg Prod.snd h1) ▸
          Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
      · simp at h1
    have hX : centralTrace X = {p₀} := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig']
      simp [H]
    have hT : hyperscaleTrace X = {(hAP.direction hL₁, L₂), (hAP.direction hL₂, L₁)} := by
      ext ⟨d, M⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro h
        have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
        rw [hfig'] at h1
        rcases h1 with h1 | h1 | h1
        · exact Or.inl ⟨(Sum.inr.inj (congrArg Prod.fst h1)).trans hdir₁.symm,
            hAP.barLine_injective h.1 hL₂ (congrArg Prod.snd h1)⟩
        · exact Or.inr ⟨(Sum.inr.inj (congrArg Prod.fst h1)).trans hdir₂.symm,
            hAP.barLine_injective h.1 hL₁ (congrArg Prod.snd h1)⟩
        · simp at h1
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₂ (hdir₁.symm ▸ hL₂d₁)).mp
            (by rw [hfig', hdir₁]; exact Or.inl rfl)
        · exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₁ (hdir₂.symm ▸ hL₁d₂)).mp
            (by rw [hfig', hdir₂]; exact Or.inr (Or.inl rfl))
    refine ⟨.c08_00122, ?_, hI, hN, L₁, L₂, hL₁, hL₂, p₀, hconc, hp₀L₁, hp₀L₂, hX, hT⟩
    have hfst : Prod.fst '' hyperscaleTrace X = {hAP.direction hL₁, hAP.direction hL₂} := by
      rw [hT]; ext z; simp
    have hsnd : Prod.snd '' hyperscaleTrace X = {L₁, L₂} := by
      rw [hT]; ext z; simp [or_comm]
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hfst, hsnd, dirFamilyRank_empty, lineFamilyRank_empty,
      (pointSetRank_eq_one_iff _).mpr ⟨p₀, rfl⟩,
      dirFamilyRank_pair (hdir₁ ▸ hdir₂ ▸ hd₁₂), lineFamilyRank_pair_concurrent hconc]
  cases a with
  | inr da =>
    cases b with
    | inr db =>
      have hdab : da ≠ db := fun e => hab (congrArg Sum.inr e)
      have hline_ab : (⟨line (Sum.inr da) (Sum.inr db), ⟨_, _, hab, rfl⟩⟩ :
          DualPlane (SpreadCompletion X)) = H :=
        Subtype.ext (hAP.isLine_horizon.line_eq ⟨da, rfl⟩ ⟨db, rfl⟩ hab)
      cases c with
      | inr dc => exact False.elim (hc_ab ((congrArg (fun L : DualPlane _ =>
        Sum.inr dc ∈ L.1) hline_ab).mpr ⟨dc, rfl⟩))
      | inl c₀ =>
        rw [hline_ab] at hfig
        exact hcase_two da db c₀ hdab hfig
    | inl b₀ =>
      cases c with
      | inr dc =>
        have hdac : da ≠ dc := fun e => hac (congrArg Sum.inr e)
        have hline_ac : (⟨line (Sum.inr da) (Sum.inr dc), ⟨_, _, hac, rfl⟩⟩ :
            DualPlane (SpreadCompletion X)) = H :=
          Subtype.ext (hAP.isLine_horizon.line_eq ⟨da, rfl⟩ ⟨dc, rfl⟩ hac)
        rw [hline_ac] at hfig
        exact hcase_two da dc b₀ hdac (by
          rw [hfig]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          have hcomm : line (Sum.inl b₀ : SpreadCompletion X) (Sum.inr dc) =
              line (Sum.inr dc) (Sum.inl b₀) := line_comm _ _
          constructor
          · rintro (h | h | h)
            · exact Or.inl (by rw [h]; exact Prod.ext rfl (Subtype.ext hcomm))
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h)
            · exact Or.inl (by rw [h]; exact Prod.ext rfl (Subtype.ext hcomm.symm))
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h))
      | inl c₀ =>
        have hbc' : b₀ ≠ c₀ := fun e => hbc (congrArg Sum.inl e)
        have hL₀ : IsLine (line b₀ c₀) := ⟨b₀, c₀, hbc', rfl⟩
        have hbar₀ : (⟨line (Sum.inl b₀) (Sum.inl c₀), ⟨_, _, hbc, rfl⟩⟩ :
            DualPlane (SpreadCompletion X)) = hAP.barLine (line b₀ c₀) hL₀ :=
          Subtype.ext ((hAP.barLine (line b₀ c₀) hL₀).2.line_eq
            (Or.inr ⟨b₀, refl_left b₀ c₀, rfl⟩) (Or.inr ⟨c₀, refl_right b₀ c₀, rfl⟩) hbc)
        have hL₀d : line b₀ c₀ ∉ da.1 := by
          intro hmem
          have hd_eq : hAP.direction hL₀ = da := hAP.direction_eq_of_mem hmem
          have ha_bc : (Sum.inr da : SpreadCompletion X) ∈ line (Sum.inl b₀) (Sum.inl c₀) := by
            change (Sum.inr da : SpreadCompletion X) ∈
              (⟨line (Sum.inl b₀) (Sum.inl c₀), ⟨_, _, hbc, rfl⟩⟩ : DualPlane _).1
            rw [hbar₀]; exact Or.inl (congrArg Sum.inr hd_eq.symm)
          exact hc_ab (by rw [line_comm]; exact mem_line_right_of_mem ha_bc hab.symm)
        rw [hbar₀] at hfig
        apply mk_c02 hAP da (line b₀ c₀) hL₀ hL₀d
        · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hL₀).symm]
        · ext M; simp only [Set.mem_empty_iff_false, iff_false]
          intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with h1 | h1 | h1
          · exact hL₀d (hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1) ▸
              Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
          · simp at h1
          · simp at h1
        · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_or]
          refine ⟨(fun h => nomatch h), fun h => ?_, fun h => ?_⟩
          · have h2 : (Sum.inl c₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => (Sum.inl c₀ : SpreadCompletion X) ∈ z.2.1) h).mpr
                (refl_right (Sum.inr da) (Sum.inl c₀))
            rcases h2 with ⟨d, hd⟩; cases hd
          · have h2 : (Sum.inl b₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => (Sum.inl b₀ : SpreadCompletion X) ∈ z.2.1) h).mpr
                (refl_right (Sum.inr da) (Sum.inl b₀))
            rcases h2 with ⟨d, hd⟩; cases hd
        · ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · intro h
            have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
            rw [hfig] at h1
            rcases h1 with h1 | h1 | h1
            · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
                hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)⟩
            · simp at h1
            · simp at h1
          · rintro ⟨rfl, rfl⟩
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d).mp
              (by rw [hfig]; exact Or.inl rfl)
  | inl a₀ =>
    cases b with
    | inr db =>
      cases c with
      | inr dc =>
        have hdbc : db ≠ dc := fun e => hbc (congrArg Sum.inr e)
        have hline_bc : (⟨line (Sum.inr db) (Sum.inr dc), ⟨_, _, hbc, rfl⟩⟩ :
            DualPlane (SpreadCompletion X)) = H :=
          Subtype.ext (hAP.isLine_horizon.line_eq ⟨db, rfl⟩ ⟨dc, rfl⟩ hbc)
        rw [hline_bc] at hfig
        exact hcase_two db dc a₀ hdbc (by
          rw [hfig]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          have h1 : line (Sum.inl a₀ : SpreadCompletion X) (Sum.inr dc) =
              line (Sum.inr dc) (Sum.inl a₀) := line_comm _ _
          have h2 : line (Sum.inl a₀ : SpreadCompletion X) (Sum.inr db) =
              line (Sum.inr db) (Sum.inl a₀) := line_comm _ _
          constructor
          · rintro (h | h | h)
            · exact Or.inr (Or.inr h)
            · exact Or.inl (by rw [h]; exact Prod.ext rfl (Subtype.ext h1))
            · exact Or.inr (Or.inl (by rw [h]; exact Prod.ext rfl (Subtype.ext h2)))
          · rintro (h | h | h)
            · exact Or.inr (Or.inl (by rw [h]; exact Prod.ext rfl (Subtype.ext h1.symm)))
            · exact Or.inr (Or.inr (by rw [h]; exact Prod.ext rfl (Subtype.ext h2.symm)))
            · exact Or.inl h)
      | inl c₀ =>
        have hac' : a₀ ≠ c₀ := fun e => hac (congrArg Sum.inl e)
        have hL₀ : IsLine (line a₀ c₀) := ⟨a₀, c₀, hac', rfl⟩
        have hbar₀ : (⟨line (Sum.inl a₀) (Sum.inl c₀), ⟨_, _, hac, rfl⟩⟩ :
            DualPlane (SpreadCompletion X)) = hAP.barLine (line a₀ c₀) hL₀ :=
          Subtype.ext ((hAP.barLine (line a₀ c₀) hL₀).2.line_eq
            (Or.inr ⟨a₀, refl_left a₀ c₀, rfl⟩) (Or.inr ⟨c₀, refl_right a₀ c₀, rfl⟩) hac)
        have hL₀d : line a₀ c₀ ∉ db.1 := by
          intro hmem
          have hd_eq : hAP.direction hL₀ = db := hAP.direction_eq_of_mem hmem
          have hb_ac : (Sum.inr db : SpreadCompletion X) ∈ line (Sum.inl a₀) (Sum.inl c₀) := by
            change (Sum.inr db : SpreadCompletion X) ∈
              (⟨line (Sum.inl a₀) (Sum.inl c₀), ⟨_, _, hac, rfl⟩⟩ : DualPlane _).1
            rw [hbar₀]; exact Or.inl (congrArg Sum.inr hd_eq.symm)
          exact hc_ab (mem_line_right_of_mem hb_ac hab)
        rw [hbar₀] at hfig
        apply mk_c02 hAP db (line a₀ c₀) hL₀ hL₀d
        · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hL₀).symm]
        · ext M; simp only [Set.mem_empty_iff_false, iff_false]
          intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with h1 | h1 | h1
          · simp at h1
          · exact hL₀d (hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1) ▸
              Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
          · simp at h1
        · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_or]
          refine ⟨fun h => ?_, (fun h => nomatch h), fun h => ?_⟩
          · have h2 : (Sum.inl c₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => (Sum.inl c₀ : SpreadCompletion X) ∈ z.2.1) h).mpr
                (refl_right (Sum.inr db) (Sum.inl c₀))
            rcases h2 with ⟨d, hd⟩; cases hd
          · have h2 : (Sum.inl a₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => (Sum.inl a₀ : SpreadCompletion X) ∈ z.2.1) h).mpr
                (refl_left (Sum.inl a₀) (Sum.inr db))
            rcases h2 with ⟨d, hd⟩; cases hd
        · ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · intro h
            have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
            rw [hfig] at h1
            rcases h1 with h1 | h1 | h1
            · simp at h1
            · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
                hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)⟩
            · simp at h1
          · rintro ⟨rfl, rfl⟩
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d).mp
              (by rw [hfig]; exact Or.inr (Or.inl rfl))
    | inl b₀ =>
      cases c with
      | inr dc =>
        have hab' : a₀ ≠ b₀ := fun e => hab (congrArg Sum.inl e)
        have hL₀ : IsLine (line a₀ b₀) := ⟨a₀, b₀, hab', rfl⟩
        have hbar₀ : (⟨line (Sum.inl a₀) (Sum.inl b₀), ⟨_, _, hab, rfl⟩⟩ :
            DualPlane (SpreadCompletion X)) = hAP.barLine (line a₀ b₀) hL₀ :=
          Subtype.ext ((hAP.barLine (line a₀ b₀) hL₀).2.line_eq
            (Or.inr ⟨a₀, refl_left a₀ b₀, rfl⟩) (Or.inr ⟨b₀, refl_right a₀ b₀, rfl⟩) hab)
        have hL₀d : line a₀ b₀ ∉ dc.1 := by
          intro hmem
          have hd_eq : hAP.direction hL₀ = dc := hAP.direction_eq_of_mem hmem
          have hc_ab' : (Sum.inr dc : SpreadCompletion X) ∈ line (Sum.inl a₀) (Sum.inl b₀) := by
            change (Sum.inr dc : SpreadCompletion X) ∈
              (⟨line (Sum.inl a₀) (Sum.inl b₀), ⟨_, _, hab, rfl⟩⟩ : DualPlane _).1
            rw [hbar₀]; exact Or.inl (congrArg Sum.inr hd_eq.symm)
          exact hc_ab hc_ab'
        rw [hbar₀] at hfig
        apply mk_c02 hAP dc (line a₀ b₀) hL₀ hL₀d
        · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hL₀).symm]
        · ext M; simp only [Set.mem_empty_iff_false, iff_false]
          intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with h1 | h1 | h1
          · simp at h1
          · simp at h1
          · exact hL₀d (hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1) ▸
              Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
        · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_or]
          refine ⟨fun h => ?_, fun h => ?_, (fun h => nomatch h)⟩
          · have h2 : (Sum.inl b₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => (Sum.inl b₀ : SpreadCompletion X) ∈ z.2.1) h).mpr
                (refl_left (Sum.inl b₀) (Sum.inr dc))
            rcases h2 with ⟨d, hd⟩; cases hd
          · have h2 : (Sum.inl a₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => (Sum.inl a₀ : SpreadCompletion X) ∈ z.2.1) h).mpr
                (refl_left (Sum.inl a₀) (Sum.inr dc))
            rcases h2 with ⟨d, hd⟩; cases hd
        · ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · intro h
            have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
            rw [hfig] at h1
            rcases h1 with h1 | h1 | h1
            · simp at h1
            · simp at h1
            · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
                hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)⟩
          · rintro ⟨rfl, rfl⟩
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d).mp
              (by rw [hfig]; exact Or.inr (Or.inr rfl))
      | inl c₀ =>
        apply mk_c01 hAP
        · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; simp
        · ext M; simp only [Set.mem_empty_iff_false, iff_false]
          intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with h1 | h1 | h1 <;> simp at h1
        · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have h2 : (Sum.inl b₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => z.2.1) h) ▸ refl_left _ _
            rcases h2 with ⟨d, hd⟩; cases hd
          · have h2 : (Sum.inl a₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => z.2.1) h) ▸ refl_left _ _
            rcases h2 with ⟨d, hd⟩; cases hd
          · have h2 : (Sum.inl a₀ : SpreadCompletion X) ∈ H.1 :=
              (congrArg (fun z => z.2.1) h) ▸ refl_left _ _
            rcases h2 with ⟨d, hd⟩; cases hd
        · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          rcases h1 with h1 | h1 | h1 <;> simp at h1

private lemma case_emptyDiag (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L : DualPlane (SpreadCompletion X)), p ∈ L.1 ∧
        ∃ F : {x : SpreadCompletion X // x ∈ L.1 ∧ x ≠ p} ≃
              {M : DualPlane (SpreadCompletion X) // p ∈ M.1 ∧ M ≠ L},
          lenzBarlottiFigure (SpreadCompletion X) = {q | ∃ x, q = (x.1, (F x).1)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hPP := hAP.spreadCompletion_isProjectivePlane
  let H := hAP.horizonLine
  obtain ⟨p, L, hpL, F, hfig⟩ := hlb
  by_cases hLH : L = H
  · subst hLH
    cases p with
    | inl x => rcases hpL with ⟨d, hd⟩; cases hd
    | inr d =>
      have hI : translationTrace X = ∅ := by
        ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro x hx; exact (F x).2.2 (congrArg Prod.snd hx).symm
      have hN : shearTrace X = ∅ := by
        ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1; obtain ⟨x, hx⟩ := h1
        have hFx : (F x).1 = hAP.barLine M hM.1 := (congrArg Prod.snd hx).symm
        have hd_mem : (Sum.inr d : SpreadCompletion X) ∈ (hAP.barLine M hM.1).1 :=
          hFx ▸ (F x).2.1
        have hdir : d = hAP.direction hM.1 := (hAP.mem_barLine_inr_iff hM.1 d).mp hd_mem
        exact x.2.2 ((congrArg Prod.fst hx).symm.trans (congrArg Sum.inr hdir.symm))
      have hX : centralTrace X = ∅ := by
        ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
        intro x hx; exact (F x).2.2 (congrArg Prod.snd hx).symm
      have hfun : IsRelFun (hyperscaleTrace X) := by
        intro d' M₁ M₂ h1 h2
        have hm1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h1.1 h1.2.1).mpr h1
        have hm2 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h2.1 h2.2.1).mpr h2
        rw [hfig] at hm1 hm2
        obtain ⟨x₁, hx₁⟩ := hm1; obtain ⟨x₂, hx₂⟩ := hm2
        have hx12 : x₁ = x₂ :=
          Subtype.ext ((congrArg Prod.fst hx₁).symm.trans (congrArg Prod.fst hx₂))
        exact hAP.barLine_injective h1.1 h2.1
          ((congrArg Prod.snd hx₁).trans (hx12 ▸ (congrArg Prod.snd hx₂).symm))
      have hinj : IsRelInj (hyperscaleTrace X) := by
        intro d₁ d₂ M h1 h2
        have hm1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h1.1 h1.2.1).mpr h1
        have hm2 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h2.1 h2.2.1).mpr h2
        rw [hfig] at hm1 hm2
        obtain ⟨x₁, hx₁⟩ := hm1; obtain ⟨x₂, hx₂⟩ := hm2
        have hx12 : x₁ = x₂ := F.injective (Subtype.ext
          ((congrArg Prod.snd hx₁).symm.trans (congrArg Prod.snd hx₂)))
        exact Sum.inr.inj ((congrArg Prod.fst hx₁).trans (hx12 ▸ (congrArg Prod.fst hx₂).symm))
      have hdom : Prod.fst '' hyperscaleTrace X = {a | a ≠ d} := by
        ext a; simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨d', M⟩, h, rfl⟩
          have hm := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at hm; obtain ⟨x, hx⟩ := hm
          exact fun e => x.2.2 ((congrArg Prod.fst hx).symm.trans (congrArg Sum.inr e))
        · intro had
          let x : {x : SpreadCompletion X // x ∈ H.1 ∧ x ≠ Sum.inr d} :=
            ⟨Sum.inr a, ⟨a, rfl⟩, fun e => had (Sum.inr.inj e)⟩
          rcases hAP.dualPlane_eq_horizon_or_barLine (F x).1 with hFH | ⟨M, hM, hFM⟩
          · exact absurd hFH (F x).2.2
          · have hMd : M ∈ d.1 :=
              ((hAP.mem_barLine_inr_iff hM d).mp (hFM ▸ (F x).2.1)) ▸ hAP.mem_direction_self hM
            have hMa : M ∉ a.1 := fun h => had ((hAP.direction_eq_of_mem h).symm.trans
              (hAP.direction_eq_of_mem hMd))
            refine ⟨(a, M), (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMa).mp ?_, rfl⟩
            rw [hfig]; exact ⟨x, Prod.ext rfl hFM.symm⟩
      have hrng : Prod.snd '' hyperscaleTrace X = d.1 := by
        ext M; simp only [Set.mem_image]
        constructor
        · rintro ⟨⟨a, M'⟩, h, rfl⟩
          have hm := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at hm; obtain ⟨x, hx⟩ := hm
          have hd_mem : (Sum.inr d : SpreadCompletion X) ∈ (hAP.barLine M' h.1).1 :=
            (congrArg (fun z => (Sum.inr d : SpreadCompletion X) ∈ z.2.1) hx).mpr (F x).2.1
          exact ((hAP.mem_barLine_inr_iff h.1 d).mp hd_mem) ▸ hAP.mem_direction_self h.1
        · intro hMd
          have hM : IsLine M := d.isSpread.1 M hMd
          have hdM : (Sum.inr d : SpreadCompletion X) ∈ (hAP.barLine M hM).1 :=
            Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMd).symm)
          let M' : {K : DualPlane (SpreadCompletion X) // Sum.inr d ∈ K.1 ∧ K ≠ H} :=
            ⟨hAP.barLine M hM, hdM, hAP.barLine_ne_horizon hM⟩
          let x := F.symm M'
          rcases x.2.1 with ⟨a, ha⟩
          have had : a ≠ d := fun e => x.2.2 (ha.symm.trans (congrArg Sum.inr e))
          have hMa : M ∉ a.1 := fun h => had ((hAP.direction_eq_of_mem h).symm.trans
            (hAP.direction_eq_of_mem hMd))
          refine ⟨(a, M), (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMa).mp ?_, rfl⟩
          rw [hfig]
          exact ⟨x, Prod.ext ha (congrArg Subtype.val (F.apply_symm_apply M')).symm⟩
      refine ⟨.c05_00022_diag, ?_, hI, hN, hX, d, hfun, hinj, hdom, hrng⟩
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hdom, hrng, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
        dirFamilyRank_compl_singleton hAP d, lineFamilyRank_dir hAP d]
  · by_cases hpH : p ∈ H.1
    · let H' : {M : DualPlane (SpreadCompletion X) // p ∈ M.1 ∧ M ≠ L} := ⟨H, hpH, Ne.symm hLH⟩
      let x₀ := F.symm H'
      cases hx₀ : x₀.1 with
      | inr d =>
        exfalso
        have hx₀p : x₀.1 = p :=
          (hPP.existsUnique_inter L.2 H.2 (fun h => hLH (Subtype.ext h))).unique
          ⟨x₀.2.1, hx₀ ▸ ⟨d, rfl⟩⟩ ⟨hpL, hpH⟩
        exact x₀.2.2 hx₀p
      | inl p₀ =>
        apply mk_c06 hAP p₀
        · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro x hx
          have hx_eq : x = x₀ :=
            F.injective (Subtype.ext ((congrArg Prod.snd hx).symm.trans
              (congrArg Subtype.val (F.apply_symm_apply ⟨H, _⟩)).symm))
          exact nomatch ((congrArg Prod.fst hx).trans (hx_eq ▸ hx₀) :
            (Sum.inr d : SpreadCompletion X) = Sum.inl p₀)
        · ext M; simp only [Set.mem_empty_iff_false, iff_false]
          intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1; obtain ⟨x, hx⟩ := h1
          have hxp : x.1 = p :=
            (hPP.existsUnique_inter L.2 H.2 (fun h => hLH (Subtype.ext h))).unique
              ⟨x.2.1, (congrArg (fun z => z.1 ∈ H.1) hx).mp ⟨_, rfl⟩⟩ ⟨hpL, hpH⟩
          exact x.2.2 hxp
        · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hx⟩
            have hx_eq : x = x₀ :=
              F.injective (Subtype.ext ((congrArg Prod.snd hx).symm.trans
                (congrArg Subtype.val (F.apply_symm_apply ⟨H, _⟩)).symm))
            exact Sum.inl.inj ((congrArg Prod.fst hx).trans (hx_eq ▸ hx₀))
          · rintro rfl
            exact ⟨x₀, Prod.ext hx₀.symm (congrArg Subtype.val (F.apply_symm_apply H')).symm⟩
        · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1; obtain ⟨x, hx⟩ := h1
          have hxp : x.1 = p :=
            (hPP.existsUnique_inter L.2 H.2 (fun h => hLH (Subtype.ext h))).unique
              ⟨x.2.1, (congrArg (fun z => z.1 ∈ H.1) hx).mp ⟨d, rfl⟩⟩ ⟨hpL, hpH⟩
          exact x.2.2 hxp
    · obtain ⟨q, ⟨hqL, hqH⟩, hqu⟩ :=
        hPP.existsUnique_inter L.2 H.2 (fun h => hLH (Subtype.ext h))
      rcases hqH with ⟨d, rfl⟩
      have hqp : (Sum.inr d : SpreadCompletion X) ≠ p := fun e => hpH (e ▸ ⟨d, rfl⟩)
      let x₀ : {x : SpreadCompletion X // x ∈ L.1 ∧ x ≠ p} := ⟨Sum.inr d, hqL, hqp⟩
      rcases hAP.dualPlane_eq_horizon_or_barLine (F x₀).1 with hFH | ⟨L₀, hL₀, hFL₀⟩
      · exact absurd ((congrArg (fun l => p ∈ l.1) hFH).mp (F x₀).2.1) hpH
      · have hL₀d : L₀ ∉ d.1 := by
          intro hmem
          have hd_mem : (Sum.inr d : SpreadCompletion X) ∈ (F x₀).1.1 :=
            hFL₀ ▸ Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hmem).symm)
          exact (F x₀).2.2 (Subtype.ext ((F x₀).1.2.eq_of_mem_two L.2 (F x₀).2.1 hd_mem
            hpL hqL hqp.symm))
        apply mk_c02 hAP d L₀ hL₀ hL₀d
        · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro x hx; exact hpH ((congrArg (fun z => p ∈ z.2.1) hx).mpr (F x).2.1)
        · ext M; simp only [Set.mem_empty_iff_false, iff_false]
          intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1; obtain ⟨x, hx⟩ := h1
          have hx_eq : x = x₀ :=
            Subtype.ext (hqu x.1 ⟨x.2.1, (congrArg (fun z => z.1 ∈ H.1) hx).mp ⟨_, rfl⟩⟩)
          have hML : M = L₀ := hAP.barLine_injective hM.1 hL₀
            ((congrArg Prod.snd hx).trans (hx_eq ▸ hFL₀))
          have hdir : hAP.direction hM.1 = d :=
            Sum.inr.inj ((congrArg Prod.fst hx).trans (congrArg Subtype.val hx_eq))
          exact hL₀d (hML ▸ hdir ▸ hAP.mem_direction_self hM.1)
        · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
          intro x hx; exact hpH ((congrArg (fun z => p ∈ z.2.1) hx).mpr (F x).2.1)
        · ext ⟨d', M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
          constructor
          · intro h
            have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
            rw [hfig] at h1; obtain ⟨x, hx⟩ := h1
            have hx_eq : x = x₀ :=
              Subtype.ext (hqu x.1 ⟨x.2.1, (congrArg (fun z => z.1 ∈ H.1) hx).mp ⟨d', rfl⟩⟩)
            exact ⟨Sum.inr.inj ((congrArg Prod.fst hx).trans (congrArg Subtype.val hx_eq)),
              hAP.barLine_injective h.1 hL₀ ((congrArg Prod.snd hx).trans (hx_eq ▸ hFL₀))⟩
          · rintro ⟨rfl, rfl⟩
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d).mp
              (by rw [hfig]; exact ⟨x₀, Prod.ext rfl hFL₀.symm⟩)

private lemma case_pointLineEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L : DualPlane (SpreadCompletion X)),
        p ∈ L.1 ∧ lenzBarlottiFigure (SpreadCompletion X) = {(p, L)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨p, L, hpL, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · rcases hpL with ⟨d, rfl⟩
    apply mk_c15 hAP d
    · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; simp
    · ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1; exact hAP.barLine_ne_horizon hM.1 (congrArg Prod.snd h1)
    · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]; simp
    · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
      rw [hfig] at h1; exact hAP.barLine_ne_horizon h.1 (congrArg Prod.snd h1)
  · cases p with
    | inr d =>
      have hd : d = hAP.direction hL₀ := (hAP.mem_barLine_inr_iff hL₀ d).mp hpL
      apply mk_c09 hAP L₀ hL₀
      · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm]
      · ext M; simp only [Set.mem_singleton_iff]
        constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1; exact hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1)
        · rintro rfl
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hL₀).mp (by rw [hfig, hd]; rfl)
      · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]; simp
      · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
        rw [hfig] at h1
        have hML := hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1)
        have hdir : d' = d := Sum.inr.inj (congrArg Prod.fst h1)
        exact h.2.1 (hML ▸ hdir ▸ hd ▸ hAP.mem_direction_self hL₀)
    | inl p₀ =>
      apply mk_c01 hAP
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; simp
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1; simp at h1
      · ext q; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm]
      · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
        rw [hfig] at h1; simp at h1

private lemma case_pointLinePoint (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p q : SpreadCompletion X) (L Λ : DualPlane (SpreadCompletion X)),
        p ∈ L.1 ∧ p ∈ Λ.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧
        lenzBarlottiFigure (SpreadCompletion X) = {(p, L), (q, Λ)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨p, q, L, Λ, hpL, hpΛ, hqL, hqΛ, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · rcases hpL with ⟨v, rfl⟩
    rcases hqL with ⟨h, rfl⟩
    rcases hAP.dualPlane_eq_horizon_or_barLine Λ with rfl | ⟨V, hV, rfl⟩
    · exact absurd ⟨h, rfl⟩ hqΛ
    · have hhv : h ≠ v := fun e => hqΛ (e ▸ hpΛ)
      have hVv : V ∈ v.1 := ((hAP.mem_barLine_inr_iff hV v).mp hpΛ) ▸ hAP.mem_direction_self hV
      have hVh : V ∉ h.1 := fun hm => hhv ((hAP.direction_eq_of_mem hm).symm.trans
        (hAP.direction_eq_of_mem hVv))
      have hI : translationTrace X = {v} := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hV).symm]
      have hN : shearTrace X = ∅ := by
        ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with h1 | h1
        · exact hAP.barLine_ne_horizon hM.1 (congrArg Prod.snd h1)
        · exact hVh (hAP.barLine_injective hM.1 hV (congrArg Prod.snd h1) ▸
            Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
      have hX : centralTrace X = ∅ := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]; simp
      have hT : hyperscaleTrace X = {(h, V)} := by
        ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro hm
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
          rw [hfig] at h1
          rcases h1 with h1 | h1
          · exact absurd (congrArg Prod.snd h1) (hAP.barLine_ne_horizon hm.1)
          · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
              hAP.barLine_injective hm.1 hV (congrArg Prod.snd h1)⟩
        · rintro ⟨rfl, rfl⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hV hVh).mp
            (by rw [hfig]; exact Or.inr rfl)
      refine ⟨.c16_10011, ?_, h, v, V, hhv, hVv, hI, hN, hX, hT⟩
      have hfst : Prod.fst '' hyperscaleTrace X = {h} := by rw [hT]; simp
      have hsnd : Prod.snd '' hyperscaleTrace X = {V} := by rw [hT]; simp
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hfst, hsnd, lineFamilyRank_empty, pointSetRank_empty,
        (dirFamilyRank_eq_one_iff _).mpr ⟨v, rfl⟩, (dirFamilyRank_eq_one_iff _).mpr ⟨h, rfl⟩,
        (lineFamilyRank_eq_one_iff _).mpr ⟨V, hV, rfl⟩]
  · rcases hAP.dualPlane_eq_horizon_or_barLine Λ with rfl | ⟨Λ₀, hΛ₀, rfl⟩
    · rcases hpΛ with ⟨d, rfl⟩
      cases q with
      | inr d' => exact absurd ⟨d', rfl⟩ hqΛ
      | inl p₀ =>
        have hd : d = hAP.direction hL₀ := (hAP.mem_barLine_inr_iff hL₀ d).mp hpL
        have hp₀L₀ : p₀ ∈ L₀ := (hAP.mem_barLine_inl_iff hL₀ p₀).mp hqL
        have hI : translationTrace X = ∅ := by
          ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hL₀).symm]
        have hN : shearTrace X = {L₀} := by
          ext M; simp only [Set.mem_singleton_iff]
          constructor
          · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
            rw [hfig] at h1
            rcases h1 with h1 | h1
            · exact hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1)
            · simp at h1
          · rintro rfl
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hL₀).mp
              (by rw [hfig, hd]; exact Or.inl rfl)
        have hX : centralTrace X = {p₀} := by
          ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp
        have hT : hyperscaleTrace X = ∅ := by
          ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          rcases h1 with h1 | h1
          · exact h.2.1 (hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1) ▸
              Sum.inr.inj (congrArg Prod.fst h1) ▸ hd ▸ hAP.mem_direction_self hL₀)
          · simp at h1
        refine ⟨.c10_01100, ?_, hI, ⟨L₀, p₀, hL₀, hp₀L₀, hN, hX⟩, hT⟩
        simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
          hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_empty,
          (lineFamilyRank_eq_one_iff _).mpr ⟨L₀, hL₀, rfl⟩,
          (pointSetRank_eq_one_iff _).mpr ⟨p₀, rfl⟩]
    · cases p with
      | inr d =>
        have hd : d = hAP.direction hL₀ := (hAP.mem_barLine_inr_iff hL₀ d).mp hpL
        have hq_inl : ∃ q₀ : X, q = Sum.inl q₀ := by
          cases q with
          | inl q₀ => exact ⟨q₀, rfl⟩
          | inr d' =>
            have hd' : d' = hAP.direction hL₀ := (hAP.mem_barLine_inr_iff hL₀ d').mp hqL
            exact absurd ((hd'.trans hd.symm) ▸ hpΛ) hqΛ
        obtain ⟨q₀, rfl⟩ := hq_inl
        apply mk_c09 hAP L₀ hL₀
        · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hL₀).symm]
        · ext M; simp only [Set.mem_singleton_iff]
          constructor
          · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
            rw [hfig] at h1
            rcases h1 with h1 | h1
            · exact hAP.barLine_injective hM.1 hL₀ (congrArg Prod.snd h1)
            · simp at h1
          · rintro rfl
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hL₀).mp
              (by rw [hfig, hd]; exact Or.inl rfl)
        · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hΛ₀).symm]
        · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
          rw [hfig] at h1
          rcases h1 with h1 | h1
          · exact h.2.1 (hAP.barLine_injective h.1 hL₀ (congrArg Prod.snd h1) ▸
              Sum.inr.inj (congrArg Prod.fst h1) ▸ hd ▸ hAP.mem_direction_self hL₀)
          · simp at h1
      | inl p₀ =>
        cases q with
        | inr d =>
          have hΛ₀d : Λ₀ ∉ d.1 := fun h =>
            hqΛ (Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem h).symm))
          apply mk_c02 hAP d Λ₀ hΛ₀ hΛ₀d
          · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
            simp [(hAP.barLine_ne_horizon hΛ₀).symm]
          · ext M; simp only [Set.mem_empty_iff_false, iff_false]
            intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
            rw [hfig] at h1
            rcases h1 with h1 | h1
            · simp at h1
            · exact hΛ₀d (hAP.barLine_injective hM.1 hΛ₀ (congrArg Prod.snd h1) ▸
                Sum.inr.inj (congrArg Prod.fst h1) ▸ hAP.mem_direction_self hM.1)
          · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
            simp [(hAP.barLine_ne_horizon hL₀).symm]
          · ext ⟨d', M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
            constructor
            · intro h
              have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
              rw [hfig] at h1
              rcases h1 with h1 | h1
              · simp at h1
              · exact ⟨Sum.inr.inj (congrArg Prod.fst h1),
                  hAP.barLine_injective h.1 hΛ₀ (congrArg Prod.snd h1)⟩
            · rintro ⟨rfl, rfl⟩
              exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hΛ₀ hΛ₀d).mp
                (by rw [hfig]; exact Or.inr rfl)
        | inl q₀ =>
          apply mk_c01 hAP
          · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
            simp
          · ext M; simp only [Set.mem_empty_iff_false, iff_false]
            intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
            rw [hfig] at h1
            rcases h1 with h1 | h1 <;> simp at h1
          · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
            simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
          · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
            intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
            rw [hfig] at h1
            rcases h1 with h1 | h1 <;> simp at h1

private lemma case_lineEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ L : DualPlane (SpreadCompletion X),
        lenzBarlottiFigure (SpreadCompletion X) = {x | x.1 ∈ L.1 ∧ x.2 = L}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨L, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · have hI : translationTrace X = Set.univ := Set.eq_univ_iff_forall.mpr fun d => by
      rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; exact ⟨⟨d, rfl⟩, rfl⟩
    have hN : shearTrace X = ∅ := by
      ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1; exact hAP.barLine_ne_horizon hM.1 h1.2
    have hX : centralTrace X = ∅ := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨d, hd⟩, -⟩; cases hd
    have hT : hyperscaleTrace X = ∅ := by
      ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
      rw [hfig] at h1; exact hAP.barLine_ne_horizon h.1 h1.2
    refine ⟨.c20_20000, ?_, hI, hN, hX, hT⟩
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hT, dirFamilyRank_univ hAP, dirFamilyRank_empty,
      lineFamilyRank_empty, pointSetRank_empty]
  · apply mk_c09 hAP L₀ hL₀
    · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp [(hAP.barLine_ne_horizon hL₀).symm]
    · ext M; simp only [Set.mem_singleton_iff]
      constructor
      · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1; exact hAP.barLine_injective hM.1 hL₀ h1.2
      · rintro rfl
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hL₀).mp
          (by rw [hfig]; exact ⟨Or.inl rfl, rfl⟩)
    · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp [(hAP.barLine_ne_horizon hL₀).symm]
    · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro h; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff h.1 h.2.1).mpr h
      rw [hfig] at h1
      have hML := hAP.barLine_injective h.1 hL₀ h1.2
      have hd := (hAP.mem_barLine_inr_iff hL₀ d).mp h1.1
      exact h.2.1 (hML ▸ hd ▸ hAP.mem_direction_self hL₀)

private lemma case_lineParallel (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (L : DualPlane (SpreadCompletion X)) (p q : SpreadCompletion X),
        p ∈ L.1 ∧ q ∈ L.1 ∧ p ≠ q ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ q ∈ x.2.1) ∨ (x.1 = q ∧ p ∈ x.2.1)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨L, p, q, hpL, hqL, hpq, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨V, hV, rfl⟩
  · rcases hpL with ⟨v, rfl⟩
    rcases hqL with ⟨h, rfl⟩
    have hhv : h ≠ v := fun e => hpq (congrArg Sum.inr e.symm)
    have hI : translationTrace X = Set.univ := by
      ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact Or.inl ⟨⟨d, rfl⟩, trivial⟩
    have hN : shearTrace X = ∅ := by
      ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1
      rcases h1 with ⟨-, h2⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact hAP.barLine_ne_horizon hM.1 h2
      · exact hhv ((hAP.mem_barLine_inr_iff hM.1 h).mp h3 |>.trans (Sum.inr.inj h2))
      · exact hhv ((Sum.inr.inj h2).symm.trans ((hAP.mem_barLine_inr_iff hM.1 v).mp h3).symm)
    have hX : centralTrace X = ∅ := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨d, heq⟩, -⟩ | ⟨heq, -⟩ | ⟨heq, -⟩) <;> cases heq
    have hT : hyperscaleTrace X = {q | (q.1 = v ∧ q.2 ∈ h.1) ∨ (q.1 = h ∧ q.2 ∈ v.1)} := by
      ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hm
        have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨-, h2⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact absurd h2 (hAP.barLine_ne_horizon hm.1)
        · exact Or.inl ⟨Sum.inr.inj h2,
            ((hAP.mem_barLine_inr_iff hm.1 h).mp h3) ▸ hAP.mem_direction_self hm.1⟩
        · exact Or.inr ⟨Sum.inr.inj h2,
            ((hAP.mem_barLine_inr_iff hm.1 v).mp h3) ▸ hAP.mem_direction_self hm.1⟩
      · rintro (⟨rfl, hMh⟩ | ⟨rfl, hMv⟩)
        · have hM : IsLine M := h.isSpread.1 M hMh
          have hMv : M ∉ d.1 := fun hm => hhv ((hAP.direction_eq_of_mem hMh).symm.trans
            (hAP.direction_eq_of_mem hm))
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMv).mp
            (by rw [hfig]; exact Or.inr (Or.inl ⟨rfl,
              Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMh).symm)⟩))
        · have hM : IsLine M := v.isSpread.1 M hMv
          have hMh : M ∉ d.1 := fun hm => hhv ((hAP.direction_eq_of_mem hm).symm.trans
            (hAP.direction_eq_of_mem hMv))
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMh).mp
            (by rw [hfig]; exact Or.inr (Or.inr ⟨rfl,
              Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMv).symm)⟩))
    refine ⟨.c21_20023_grid, ?_, hI, hN, hX, h, v, hhv, hT⟩
    have hfst : Prod.fst '' hyperscaleTrace X = {v, h} := by
      rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨d', M⟩, ⟨rfl, -⟩ | ⟨rfl, -⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      · obtain ⟨x⟩ := hAP.nonempty
        rintro (rfl | rfl)
        · obtain ⟨M, ⟨hMh, -⟩, -⟩ := h.isSpread.2 x
          exact ⟨(d, M), Or.inl ⟨rfl, hMh⟩, rfl⟩
        · obtain ⟨M, ⟨hMv, -⟩, -⟩ := v.isSpread.2 x
          exact ⟨(d, M), Or.inr ⟨rfl, hMv⟩, rfl⟩
    have hsnd : Prod.snd '' hyperscaleTrace X = v.1 ∪ h.1 := by
      rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · rintro ⟨⟨d', M'⟩, ⟨-, h1⟩ | ⟨-, h1⟩, rfl⟩
        · exact Or.inr h1
        · exact Or.inl h1
      · rintro (hMv | hMh)
        · exact ⟨(h, M), Or.inr ⟨rfl, hMv⟩, rfl⟩
        · exact ⟨(v, M), Or.inl ⟨rfl, hMh⟩, rfl⟩
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hfst, hsnd, dirFamilyRank_univ hAP, lineFamilyRank_empty,
      pointSetRank_empty, dirFamilyRank_pair hhv.symm, lineFamilyRank_union_dirs hAP hhv.symm]
  · have hcase_on : ∀ (v : Boundary X) (p₀ : X), V ∈ v.1 → p₀ ∈ V →
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 ∈ (hAP.barLine V hV).1 ∧ x.2 = hAP.barLine V hV) ∨
            (x.1 = Sum.inr v ∧ Sum.inl p₀ ∈ x.2.1) ∨
            (x.1 = Sum.inl p₀ ∧ Sum.inr v ∈ x.2.1)} →
        ∃ t : INXTType, HasINXTType X hAP t := by
      intro v p₀ hVv hp₀V hfig'
      have hI : translationTrace X = ∅ := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig']
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨-, ⟨d', hd'⟩⟩ | ⟨h1, -⟩)
        · exact hAP.barLine_ne_horizon hV h1.symm
        · cases hd'
        · cases h1
      have hN : shearTrace X = {V} := by
        ext M; simp only [Set.mem_singleton_iff]
        constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig'] at h1
          rcases h1 with ⟨-, h2⟩ | ⟨h2, h3⟩ | ⟨h2, -⟩
          · exact hAP.barLine_injective hM.1 hV h2
          · have hMv : M ∈ v.1 := (Sum.inr.inj h2) ▸ hAP.mem_direction_self hM.1
            have hp₀M : p₀ ∈ M := (hAP.mem_barLine_inl_iff hM.1 p₀).mp h3
            exact (v.isSpread.2 p₀).unique ⟨hMv, hp₀M⟩ ⟨hVv, hp₀V⟩
          · cases h2
        · rintro rfl
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hV).mp
            (by rw [hfig']; exact Or.inl ⟨Or.inl rfl, rfl⟩)
      have hX : centralTrace X = {p₀} := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig']
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
          · exact absurd h1.symm (hAP.barLine_ne_horizon hV)
          · cases h1
          · exact Sum.inl.inj h1
        · rintro rfl; exact Or.inr (Or.inr ⟨rfl, ⟨v, rfl⟩⟩)
      have hT : hyperscaleTrace X = {q | q.1 = v ∧ q.2 ∈ linePencil p₀ ∧ q.2 ∉ v.1} := by
        ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hm
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
          rw [hfig'] at h1
          rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, -⟩
          · have hMV := hAP.barLine_injective hm.1 hV h3
            have hdV := (hAP.mem_barLine_inr_iff hV d).mp h2
            exact absurd (hMV ▸ hdV ▸ hAP.mem_direction_self hV) hm.2.1
          · have hdv : d = v := Sum.inr.inj h2
            exact ⟨hdv, ⟨hm.1, (hAP.mem_barLine_inl_iff hm.1 p₀).mp h3⟩, hdv ▸ hm.2.1⟩
          · cases h2
        · rintro ⟨rfl, ⟨hM, hp₀M⟩, hMv⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMv).mp
            (by rw [hfig']; exact Or.inr (Or.inl ⟨rfl, (hAP.mem_barLine_inl_iff hM p₀).mpr hp₀M⟩))
      refine ⟨.c11_01112, ?_, hI, v, V, p₀, hVv, hp₀V, hN, hX, hT⟩
      have hfst : Prod.fst '' hyperscaleTrace X = {v} := by
        rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨d', M⟩, ⟨rfl, -⟩, rfl⟩; rfl
        · rintro rfl
          obtain ⟨d', -, -, hd'v, -⟩ := exists_three_boundary_ne hAP d
          obtain ⟨M, ⟨hMd', hp₀M⟩, -⟩ := d'.isSpread.2 p₀
          exact ⟨(d, M), ⟨rfl, ⟨d'.isSpread.1 M hMd', hp₀M⟩,
            fun h => hd'v ((hAP.direction_eq_of_mem hMd').symm.trans
              (hAP.direction_eq_of_mem h))⟩, rfl⟩
      have hsnd : Prod.snd '' hyperscaleTrace X = linePencil p₀ \ v.1 := by
        rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff]
        exact ⟨fun ⟨⟨_, M'⟩, ⟨_, h1, h2⟩, h3⟩ => h3 ▸ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨(v, M), ⟨rfl, h1, h2⟩, rfl⟩⟩
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hfst, hsnd, dirFamilyRank_empty,
        (lineFamilyRank_eq_one_iff _).mpr ⟨V, hV, rfl⟩,
        (pointSetRank_eq_one_iff _).mpr ⟨p₀, rfl⟩,
        (dirFamilyRank_eq_one_iff _).mpr ⟨v, rfl⟩,
        lineFamilyRank_linePencil_sdiff_dir hAP p₀ v]
    cases p with
    | inr v =>
      have hVv : V ∈ v.1 := ((hAP.mem_barLine_inr_iff hV v).mp hpL) ▸ hAP.mem_direction_self hV
      cases q with
      | inr v' =>
        have h1 : v = hAP.direction hV := (hAP.mem_barLine_inr_iff hV v).mp hpL
        have h2 : v' = hAP.direction hV := (hAP.mem_barLine_inr_iff hV v').mp hqL
        exact absurd (congrArg Sum.inr (h1.trans h2.symm)) hpq
      | inl p₀ =>
        exact hcase_on v p₀ hVv ((hAP.mem_barLine_inl_iff hV p₀).mp hqL) hfig
    | inl p₀ =>
      cases q with
      | inr v =>
        have hVv : V ∈ v.1 := ((hAP.mem_barLine_inr_iff hV v).mp hqL) ▸ hAP.mem_direction_self hV
        exact hcase_on v p₀ hVv ((hAP.mem_barLine_inl_iff hV p₀).mp hpL) (by
          rw [hfig]; ext x; simp only [Set.mem_ofPred_eq]; tauto)
      | inl q₀ =>
        apply mk_c09 hAP V hV
        · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
          simp [(hAP.barLine_ne_horizon hV).symm]
        · ext M; simp only [Set.mem_singleton_iff]
          constructor
          · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
            rw [hfig] at h1
            rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
            · exact hAP.barLine_injective hM.1 hV h2
            · cases h2
            · cases h2
          · rintro rfl
            exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hV).mp
              (by rw [hfig]; exact Or.inl ⟨Or.inl rfl, rfl⟩)
        · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro (⟨-, h1⟩ | ⟨-, ⟨d, hd⟩⟩ | ⟨-, ⟨d, hd⟩⟩)
          · exact hAP.barLine_ne_horizon hV h1.symm
          · cases hd
          · cases hd
        · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
          intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
          rw [hfig] at h1
          rcases h1 with ⟨h2, h3⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
          · exact hm.2.1 (hAP.barLine_injective hm.1 hV h3 ▸
              (hAP.mem_barLine_inr_iff hV d).mp h2 ▸ hAP.mem_direction_self hV)
          · cases h2
          · cases h2

private lemma case_lineInv (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (L : DualPlane (SpreadCompletion X))
        (φ : {x : SpreadCompletion X // x ∈ L.1} → {x : SpreadCompletion X // x ∈ L.1}),
        Function.Involutive φ ∧ (∀ x, φ x ≠ x) ∧
        IsKBalancedWith (SpreadCompletion X) 2 10 ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ ∃ hx : x.1 ∈ L.1, (φ ⟨x.1, hx⟩).1 ∈ x.2.1}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨L, φ, hφ_inv, hφ_irr, h10, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨V, hV, rfl⟩
  · let eH : Boundary X ≃ {x : SpreadCompletion X // x ∈ H.1} :=
      { toFun := fun d => ⟨Sum.inr d, ⟨d, rfl⟩⟩
        invFun := fun x => Classical.choose x.2
        left_inv := fun d =>
          Sum.inr.inj (Classical.choose_spec (show Sum.inr d ∈ H.1 from ⟨d, rfl⟩))
        right_inv := fun x => Subtype.ext (Classical.choose_spec x.2) }
    let ψ : Boundary X → Boundary X := fun d => eH.symm (φ (eH d))
    have hψ_inv : Function.Involutive ψ := fun d => by simp [ψ, hφ_inv (eH d)]
    have hψ_irr : ∀ d, ψ d ≠ d := fun d e => hφ_irr (eH d) (by
      have h1 := congrArg eH e; simpa [ψ] using h1)
    have hψ_eq : ∀ d : Boundary X, (φ ⟨Sum.inr d, ⟨d, rfl⟩⟩).1 = Sum.inr (ψ d) := fun d =>
      congrArg Subtype.val (eH.apply_symm_apply (φ (eH d))).symm
    have h9 := isKBalancedWith_nine_of_spread_ten hAP h10
    have hI : translationTrace X = Set.univ := by
      ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact Or.inl ⟨⟨d, rfl⟩, trivial⟩
    have hN : shearTrace X = ∅ := by
      ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1
      rcases h1 with ⟨-, h2⟩ | ⟨hx, h2⟩
      · exact hAP.barLine_ne_horizon hM.1 h2
      · rw [hψ_eq] at h2
        exact hψ_irr (hAP.direction hM.1) ((hAP.mem_barLine_inr_iff hM.1 _).mp h2)
    have hX : centralTrace X = ∅ := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨d, hd⟩, -⟩ | ⟨⟨d, hd⟩, -⟩) <;> cases hd
    have hT : hyperscaleTrace X = {q | q.2 ∈ (ψ q.1).1} := by
      ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hm
        have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨-, h2⟩ | ⟨hx, h2⟩
        · exact absurd h2 (hAP.barLine_ne_horizon hm.1)
        · rw [hψ_eq] at h2
          exact ((hAP.mem_barLine_inr_iff hm.1 (ψ d)).mp h2) ▸ hAP.mem_direction_self hm.1
      · intro hMψ
        have hM : IsLine M := (ψ d).isSpread.1 M hMψ
        have hMd : M ∉ d.1 := fun h => hψ_irr d ((hAP.direction_eq_of_mem hMψ).symm.trans
          (hAP.direction_eq_of_mem h))
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMd).mp
          (by rw [hfig]; exact Or.inr ⟨⟨d, rfl⟩,
            by rw [hψ_eq]; exact Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMψ).symm)⟩)
    refine ⟨.c22_20023_inv, ?_, h9, hI, hN, hX, ψ, hψ_inv, hψ_irr, hT⟩
    have hfst : Prod.fst '' hyperscaleTrace X = Set.univ := by
      rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨x⟩ := hAP.nonempty
      obtain ⟨M, ⟨hM, -⟩, -⟩ := (ψ d).isSpread.2 x
      exact ⟨(d, M), hM, rfl⟩
    have hsnd : Prod.snd '' hyperscaleTrace X = allLines X := by
      rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, allLines]
      constructor
      · rintro ⟨⟨d, M'⟩, hM', rfl⟩; exact (ψ d).isSpread.1 M' hM'
      · intro hM
        refine ⟨(ψ (hAP.direction hM), M), ?_, rfl⟩
        rw [hψ_inv]; exact hAP.mem_direction_self hM
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hfst, hsnd, dirFamilyRank_univ hAP, lineFamilyRank_empty,
      pointSetRank_empty, lineFamilyRank_allLines hAP]
  · let v := hAP.direction hV
    have hVv : V ∈ v.1 := hAP.mem_direction_self hV
    let vPt : {x : SpreadCompletion X // x ∈ (hAP.barLine V hV).1} := ⟨Sum.inr v, Or.inl rfl⟩
    cases hφv : (φ vPt).1 with
    | inr d =>
      exfalso
      have hdv : d = v := (hAP.mem_barLine_inr_iff hV d).mp (hφv ▸ (φ vPt).2)
      exact hφ_irr vPt (Subtype.ext (hφv.trans (congrArg Sum.inr hdv)))
    | inl p₀ =>
      have hp₀V : p₀ ∈ V := (hAP.mem_barLine_inl_iff hV p₀).mp (hφv ▸ (φ vPt).2)
      have hI : translationTrace X = ∅ := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨hd, h2⟩)
        · exact hAP.barLine_ne_horizon hV h1.symm
        · have hdv : d = v := (hAP.mem_barLine_inr_iff hV d).mp hd
          have hpt : (⟨Sum.inr d, hd⟩ : {x // x ∈ (hAP.barLine V hV).1}) = vPt :=
            Subtype.ext (congrArg Sum.inr hdv)
          rw [hpt, hφv] at h2
          rcases h2 with ⟨d', hd'⟩; cases hd'
      have hN : shearTrace X = {V} := by
        ext M; simp only [Set.mem_singleton_iff]
        constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with ⟨-, h2⟩ | ⟨hd, h2⟩
          · exact hAP.barLine_injective hM.1 hV h2
          · have hdv : hAP.direction hM.1 = v := (hAP.mem_barLine_inr_iff hV _).mp hd
            have hpt : (⟨Sum.inr (hAP.direction hM.1), hd⟩ :
                {x // x ∈ (hAP.barLine V hV).1}) = vPt :=
              Subtype.ext (congrArg Sum.inr hdv)
            rw [hpt, hφv] at h2
            have hp₀M : p₀ ∈ M := (hAP.mem_barLine_inl_iff hM.1 p₀).mp h2
            exact (v.isSpread.2 p₀).unique ⟨hdv ▸ hAP.mem_direction_self hM.1, hp₀M⟩ ⟨hVv, hp₀V⟩
        · rintro rfl
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hV).mp
            (by rw [hfig]; exact Or.inl ⟨Or.inl rfl, rfl⟩)
      have hX : centralTrace X = {p₀} := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨-, h1⟩ | ⟨hx, h2⟩)
          · exact absurd h1.symm (hAP.barLine_ne_horizon hV)
          · rcases h2 with ⟨d, hd⟩
            have hdv : d = v :=
              (hAP.mem_barLine_inr_iff hV d).mp (hd.symm ▸ (φ ⟨Sum.inl x, hx⟩).2)
            have hφx : φ ⟨Sum.inl x, hx⟩ = vPt :=
              Subtype.ext (hd.symm.trans (congrArg Sum.inr hdv))
            have hx_eq : (⟨Sum.inl x, hx⟩ : {x // x ∈ (hAP.barLine V hV).1}) = φ vPt := by
              rw [← hφx, hφ_inv]
            exact Sum.inl.inj ((congrArg Subtype.val hx_eq).trans hφv)
        · rintro rfl
          refine Or.inr ⟨Or.inr ⟨x, hp₀V, rfl⟩, ?_⟩
          have hpt : (⟨Sum.inl x, Or.inr ⟨x, hp₀V, rfl⟩⟩ :
              {x // x ∈ (hAP.barLine V hV).1}) = φ vPt := Subtype.ext hφv.symm
          rw [hpt, hφ_inv]; exact ⟨v, rfl⟩
      have hT : hyperscaleTrace X = {q | q.1 = v ∧ q.2 ∈ linePencil p₀ ∧ q.2 ∉ v.1} := by
        ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hm
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
          rw [hfig] at h1
          rcases h1 with ⟨h2, h3⟩ | ⟨hd, h2⟩
          · exact absurd (hAP.barLine_injective hm.1 hV h3 ▸
              (hAP.mem_barLine_inr_iff hV d).mp h2 ▸ hAP.mem_direction_self hV) hm.2.1
          · have hdv : d = v := (hAP.mem_barLine_inr_iff hV d).mp hd
            have hpt : (⟨Sum.inr d, hd⟩ : {x // x ∈ (hAP.barLine V hV).1}) = vPt :=
              Subtype.ext (congrArg Sum.inr hdv)
            rw [hpt, hφv] at h2
            exact ⟨hdv, ⟨hm.1, (hAP.mem_barLine_inl_iff hm.1 p₀).mp h2⟩, hdv ▸ hm.2.1⟩
        · rintro ⟨rfl, ⟨hM, hp₀M⟩, hMv⟩
          refine (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMv).mp ?_
          rw [hfig]; exact Or.inr ⟨Or.inl rfl, by
            change (φ vPt).1 ∈ (hAP.barLine M hM).1
            rw [hφv]; exact (hAP.mem_barLine_inl_iff hM p₀).mpr hp₀M⟩
      refine ⟨.c11_01112, ?_, hI, v, V, p₀, hVv, hp₀V, hN, hX, hT⟩
      have hfst : Prod.fst '' hyperscaleTrace X = {v} := by
        rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨d', M⟩, ⟨rfl, -⟩, rfl⟩; rfl
        · rintro rfl
          obtain ⟨d', -, -, hd'v, -⟩ := exists_three_boundary_ne hAP v
          obtain ⟨M, ⟨hMd', hp₀M⟩, -⟩ := d'.isSpread.2 p₀
          exact ⟨(v, M), ⟨rfl, ⟨d'.isSpread.1 M hMd', hp₀M⟩,
            fun h => hd'v ((hAP.direction_eq_of_mem hMd').symm.trans
              (hAP.direction_eq_of_mem h))⟩, rfl⟩
      have hsnd : Prod.snd '' hyperscaleTrace X = linePencil p₀ \ v.1 := by
        rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff]
        exact ⟨fun ⟨⟨_, M'⟩, ⟨_, h1, h2⟩, h3⟩ => h3 ▸ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨(v, M), ⟨rfl, h1, h2⟩, rfl⟩⟩
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hfst, hsnd, dirFamilyRank_empty,
        (lineFamilyRank_eq_one_iff _).mpr ⟨V, hV, rfl⟩,
        (pointSetRank_eq_one_iff _).mpr ⟨p₀, rfl⟩,
        (dirFamilyRank_eq_one_iff _).mpr ⟨v, rfl⟩,
        lineFamilyRank_linePencil_sdiff_dir hAP p₀ v]

private lemma case_pointEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ p : SpreadCompletion X,
        lenzBarlottiFigure (SpreadCompletion X) = {x | x.1 = p ∧ p ∈ x.2.1}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨p, hfig⟩ := hlb
  cases p with
  | inr d =>
    apply mk_c17 hAP d
    · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Sum.inr.injEq, and_iff_left_iff_imp]
      exact fun _ => ⟨d, rfl⟩
    · ext M; constructor
      · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1; exact (Sum.inr.inj h1.1) ▸ hAP.mem_direction_self hM.1
      · intro hMd
        have hM : IsLine M := d.isSpread.1 M hMd
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
          (by rw [hfig]; exact ⟨congrArg Sum.inr (hAP.direction_eq_of_mem hMd),
            Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMd).symm)⟩)
    · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]; simp
    · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
      rw [hfig] at h1
      exact hm.2.1 ((Sum.inr.inj h1.1) ▸ ((hAP.mem_barLine_inr_iff hm.1 d).mp h1.2) ▸
        hAP.mem_direction_self hm.1)
  | inl p₀ =>
    apply mk_c01 hAP
    · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]; simp
    · ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1; cases h1.1
    · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, ⟨d, hd⟩⟩; cases hd
    · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
      rw [hfig] at h1; cases h1.1

private lemma case_pointEq (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L Λ : DualPlane (SpreadCompletion X)),
        p ∈ L.1 ∧ p ∈ Λ.1 ∧ L ≠ Λ ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 = p ∧ p ∈ x.2.1) ∨ (x.1 ∈ L.1 ∧ x.2 = Λ) ∨ (x.1 ∈ Λ.1 ∧ x.2 = L)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨p, L, Λ, hpL, hpΛ, hLΛ, hfig⟩ := hlb
  have hcase_H : ∀ (v : Boundary X) (V : Set X) (hV : IsLine V), V ∈ v.1 →
      lenzBarlottiFigure (SpreadCompletion X) =
        {x | (x.1 = Sum.inr v ∧ Sum.inr v ∈ x.2.1) ∨
          (x.1 ∈ H.1 ∧ x.2 = hAP.barLine V hV) ∨
          (x.1 ∈ (hAP.barLine V hV).1 ∧ x.2 = H)} →
      ∃ t : INXTType, HasINXTType X hAP t := by
    intro v V hV hVv hfig'
    have hdirV : hAP.direction hV = v := hAP.direction_eq_of_mem hVv
    have hI : translationTrace X = {v} := by
      ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig']
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
        · exact Sum.inr.inj h1
        · exact absurd h1.symm (hAP.barLine_ne_horizon hV)
        · exact ((hAP.mem_barLine_inr_iff hV d).mp h1).trans hdirV
      · rintro rfl; exact Or.inl ⟨rfl, ⟨d, rfl⟩⟩
    have hN : shearTrace X = v.1 := by
      ext M; constructor
      · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig'] at h1
        rcases h1 with ⟨h2, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
        · exact (Sum.inr.inj h2) ▸ hAP.mem_direction_self hM.1
        · exact (hAP.barLine_injective hM.1 hV h2) ▸ hVv
        · exact absurd h2 (hAP.barLine_ne_horizon hM.1)
      · intro hMv
        have hM : IsLine M := v.isSpread.1 M hMv
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
          (by rw [hfig']; exact Or.inl ⟨congrArg Sum.inr (hAP.direction_eq_of_mem hMv),
            Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMv).symm)⟩)
    have hX : centralTrace X = V := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig']
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1⟩ | ⟨h1, -⟩)
        · cases h1
        · exact absurd h1.symm (hAP.barLine_ne_horizon hV)
        · exact (hAP.mem_barLine_inl_iff hV x).mp h1
      · intro hxV; exact Or.inr (Or.inr ⟨(hAP.mem_barLine_inl_iff hV x).mpr hxV, rfl⟩)
    have hT : hyperscaleTrace X = {q | q.1 ≠ v ∧ q.2 = V} := by
      ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hm
        have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig'] at h1
        rcases h1 with ⟨h2, h3⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
        · exact absurd ((Sum.inr.inj h2) ▸ ((hAP.mem_barLine_inr_iff hm.1 v).mp h3) ▸
            hAP.mem_direction_self hm.1) hm.2.1
        · have hMV := hAP.barLine_injective hm.1 hV h2
          exact ⟨fun e => hm.2.1 (e ▸ hMV ▸ hVv), hMV⟩
        · exact absurd h2 (hAP.barLine_ne_horizon hm.1)
      · rintro ⟨hdv, rfl⟩
        have hVd : M ∉ d.1 := fun hm => hdv ((hAP.direction_eq_of_mem hm).symm.trans hdirV)
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hV hVd).mp
          (by rw [hfig']; exact Or.inr (Or.inl ⟨⟨d, rfl⟩, rfl⟩))
    refine ⟨.c19_12221, ?_, v, V, hVv, hI, hN, hX, hT⟩
    have hfst : Prod.fst '' hyperscaleTrace X = {a | a ≠ v} := by
      rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, _⟩, ⟨h1, _⟩, h2⟩ => h2 ▸ h1, fun h1 => ⟨(d, V), ⟨h1, rfl⟩, rfl⟩⟩
    have hsnd : Prod.snd '' hyperscaleTrace X = {V} := by
      rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨_, rfl⟩, rfl⟩; rfl
      · rintro rfl
        obtain ⟨d', -, -, hd'v, -⟩ := exists_three_boundary_ne hAP v
        exact ⟨(d', M), ⟨hd'v, rfl⟩, rfl⟩
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hfst, hsnd, (dirFamilyRank_eq_one_iff _).mpr ⟨v, rfl⟩,
      lineFamilyRank_dir hAP v, pointSetRank_line hV,
      dirFamilyRank_compl_singleton hAP v, (lineFamilyRank_eq_one_iff _).mpr ⟨V, hV, rfl⟩]
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · rcases hpL with ⟨v, rfl⟩
    rcases hAP.dualPlane_eq_horizon_or_barLine Λ with rfl | ⟨V, hV, rfl⟩
    · exact absurd rfl hLΛ
    · exact hcase_H v V hV (((hAP.mem_barLine_inr_iff hV v).mp hpΛ) ▸ hAP.mem_direction_self hV)
        hfig
  rcases hAP.dualPlane_eq_horizon_or_barLine Λ with rfl | ⟨Λ₀, hΛ₀, rfl⟩
  · rcases hpΛ with ⟨v, rfl⟩
    exact hcase_H v L₀ hL₀ (((hAP.mem_barLine_inr_iff hL₀ v).mp hpL) ▸ hAP.mem_direction_self hL₀)
      (by rw [hfig]; ext x; simp only [Set.mem_ofPred_eq]; tauto)
  cases p with
  | inr d =>
    apply mk_c17 hAP d
    · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      have hdH : (Sum.inr d : SpreadCompletion X) ∈ (hAP.horizonLine : Set (SpreadCompletion X)) :=
        ⟨d, rfl⟩
      simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm, hdH]
    · ext M; constructor
      · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
        · exact (Sum.inr.inj h2) ▸ hAP.mem_direction_self hM.1
        · exact ((hAP.mem_barLine_inr_iff hL₀ _).mp h2).trans
            ((hAP.mem_barLine_inr_iff hL₀ d).mp hpL).symm ▸ hAP.mem_direction_self hM.1
        · exact ((hAP.mem_barLine_inr_iff hΛ₀ _).mp h2).trans
            ((hAP.mem_barLine_inr_iff hΛ₀ d).mp hpΛ).symm ▸ hAP.mem_direction_self hM.1
      · intro hMd
        have hM : IsLine M := d.isSpread.1 M hMd
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
          (by rw [hfig]; exact Or.inl ⟨congrArg Sum.inr (hAP.direction_eq_of_mem hMd),
            Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMd).symm)⟩)
    · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
    · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
      rw [hfig] at h1
      rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact hm.2.1 ((Sum.inr.inj h2) ▸ ((hAP.mem_barLine_inr_iff hm.1 d).mp h3) ▸
          hAP.mem_direction_self hm.1)
      · have h1' : d' = d := ((hAP.mem_barLine_inr_iff hL₀ d').mp h2).trans
          ((hAP.mem_barLine_inr_iff hL₀ d).mp hpL).symm
        have hMΛ := hAP.barLine_injective hm.1 hΛ₀ h3
        exact hm.2.1 (h1' ▸ hMΛ ▸ ((hAP.mem_barLine_inr_iff hΛ₀ d).mp hpΛ) ▸
          hAP.mem_direction_self hΛ₀)
      · have h1' : d' = d := ((hAP.mem_barLine_inr_iff hΛ₀ d').mp h2).trans
          ((hAP.mem_barLine_inr_iff hΛ₀ d).mp hpΛ).symm
        have hML := hAP.barLine_injective hm.1 hL₀ h3
        exact hm.2.1 (h1' ▸ hML ▸ ((hAP.mem_barLine_inr_iff hL₀ d).mp hpL) ▸
          hAP.mem_direction_self hL₀)
  | inl p₀ =>
    have hp₀L₀ : p₀ ∈ L₀ := (hAP.mem_barLine_inl_iff hL₀ p₀).mp hpL
    have hp₀Λ₀ : p₀ ∈ Λ₀ := (hAP.mem_barLine_inl_iff hΛ₀ p₀).mp hpΛ
    have hneLΛ : L₀ ≠ Λ₀ := fun e => hLΛ (by subst e; rfl)
    have hconc : Concurrent L₀ Λ₀ :=
      Concurrent.of_inter_nonempty_ne hL₀ hΛ₀ hneLΛ ⟨p₀, hp₀L₀, hp₀Λ₀⟩
    have hdir_ne : hAP.direction hL₀ ≠ hAP.direction hΛ₀ := fun e =>
      hneLΛ ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL₀) (isFlat_of_isLine hΛ₀)
        ⟨p₀, hp₀L₀, hp₀Λ₀⟩).mp ((hAP.direction_eq_iff hL₀ hΛ₀).mp e))
    have hI : translationTrace X = ∅ := by
      ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm]
    have hN : shearTrace X = ∅ := by
      ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1
      rcases h1 with ⟨h2, -⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
      · cases h2
      · have hMΛ := hAP.barLine_injective hM.1 hΛ₀ h3
        exact hdir_ne (((hAP.mem_barLine_inr_iff hL₀ _).mp h2).symm.trans (by subst hMΛ; rfl))
      · have hML := hAP.barLine_injective hM.1 hL₀ h3
        exact hdir_ne.symm (((hAP.mem_barLine_inr_iff hΛ₀ _).mp h2).symm.trans (by subst hML; rfl))
    have hX : centralTrace X = ∅ := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      have hxH : ∀ y : X, (Sum.inl y : SpreadCompletion X) ∉ (hAP.horizonLine :
        Set (SpreadCompletion X)) := by rintro y ⟨d, hd⟩; cases hd
      simp [(hAP.barLine_ne_horizon hL₀).symm, (hAP.barLine_ne_horizon hΛ₀).symm, hxH]
    have hT : hyperscaleTrace X = {(hAP.direction hL₀, Λ₀), (hAP.direction hΛ₀, L₀)} := by
      ext ⟨d, M⟩; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · intro hm
        have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨h2, -⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
        · cases h2
        · exact Or.inl ⟨(hAP.mem_barLine_inr_iff hL₀ d).mp h2,
            hAP.barLine_injective hm.1 hΛ₀ h3⟩
        · exact Or.inr ⟨(hAP.mem_barLine_inr_iff hΛ₀ d).mp h2,
            hAP.barLine_injective hm.1 hL₀ h3⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · have hΛ₀d : M ∉ (hAP.direction hL₀).1 := fun hm =>
            hdir_ne (hAP.direction_eq_of_mem hm).symm
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hΛ₀ hΛ₀d).mp
            (by rw [hfig]; exact Or.inr (Or.inl ⟨Or.inl rfl, rfl⟩))
        · have hL₀d : M ∉ (hAP.direction hΛ₀).1 := fun hm =>
            hdir_ne (hAP.direction_eq_of_mem hm)
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀d).mp
            (by rw [hfig]; exact Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))
    refine ⟨.c03_00022_two, ?_, hI, hN, hX, L₀, Λ₀, hL₀, hΛ₀, hconc, hT⟩
    have hfst : Prod.fst '' hyperscaleTrace X = {hAP.direction hL₀, hAP.direction hΛ₀} := by
      rw [hT]; ext z; simp
    have hsnd : Prod.snd '' hyperscaleTrace X = {L₀, Λ₀} := by
      rw [hT]; ext z; simp [or_comm]
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hfst, hsnd, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
      dirFamilyRank_pair hdir_ne, lineFamilyRank_pair_concurrent hconc]

private lemma case_pointInv (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X)
        (φ : {L : DualPlane (SpreadCompletion X) // p ∈ L.1} →
             {L : DualPlane (SpreadCompletion X) // p ∈ L.1}),
        Function.Involutive φ ∧ (∀ L, φ L ≠ L) ∧
        IsKBalancedWith (SpreadCompletion X) 2 10 ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 = p ∧ p ∈ x.2.1) ∨
            ∃ L : {L : DualPlane (SpreadCompletion X) // p ∈ L.1},
              x.1 ∈ L.1.1 ∧ x.2 = (φ L).1}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨p, φ, hφ_inv, hφ_irr, h10, hfig⟩ := hlb
  cases p with
  | inr v =>
    let H' : {L : DualPlane (SpreadCompletion X) // Sum.inr v ∈ L.1} := ⟨H, ⟨v, rfl⟩⟩
    rcases hAP.dualPlane_eq_horizon_or_barLine (φ H').1 with hFH | ⟨V, hV, hFV⟩
    · exact absurd (Subtype.ext hFH) (hφ_irr H')
    · have hVv : V ∈ v.1 :=
        ((hAP.mem_barLine_inr_iff hV v).mp (hFV ▸ (φ H').2)) ▸ hAP.mem_direction_self hV
      have hdirV : hAP.direction hV = v := hAP.direction_eq_of_mem hVv
      have hI : translationTrace X = {v} := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, -⟩ | ⟨K, hdK, hφK⟩)
          · exact Sum.inr.inj h1
          · have hK : K = φ H' := by
              have h1 : φ K = H' := Subtype.ext hφK.symm
              rw [← h1, hφ_inv]
            rw [hK, hFV] at hdK
            exact ((hAP.mem_barLine_inr_iff hV d).mp hdK).trans hdirV
        · rintro rfl; exact Or.inl ⟨rfl, ⟨d, rfl⟩⟩
      have hN : shearTrace X = v.1 := by
        ext M; constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with ⟨h2, -⟩ | ⟨K, -, hφK⟩
          · exact (Sum.inr.inj h2) ▸ hAP.mem_direction_self hM.1
          · dsimp only at hφK
            exact ((hAP.mem_barLine_inr_iff hM.1 v).mp (hφK ▸ (φ K).2)) ▸
              hAP.mem_direction_self hM.1
        · intro hMv
          have hM : IsLine M := v.isSpread.1 M hMv
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
            (by rw [hfig]; exact Or.inl ⟨congrArg Sum.inr (hAP.direction_eq_of_mem hMv),
              Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMv).symm)⟩)
      have hX : centralTrace X = V := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro (⟨h1, -⟩ | ⟨K, hxK, hφK⟩)
          · cases h1
          · have hK : K = φ H' := by
              have h1 : φ K = H' := Subtype.ext hφK.symm
              rw [← h1, hφ_inv]
            rw [hK, hFV] at hxK
            exact (hAP.mem_barLine_inl_iff hV x).mp hxK
        · intro hxV
          refine Or.inr ⟨φ H', ?_, congrArg Subtype.val (hφ_inv H').symm⟩
          rw [hFV]; exact (hAP.mem_barLine_inl_iff hV x).mpr hxV
      have hT : hyperscaleTrace X = {q | q.1 ≠ v ∧ q.2 = V} := by
        ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hm
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
          rw [hfig] at h1
          rcases h1 with ⟨h2, h3⟩ | ⟨K, hdK, hφK⟩
          · exact absurd ((Sum.inr.inj h2) ▸ ((hAP.mem_barLine_inr_iff hm.1 v).mp h3) ▸
              hAP.mem_direction_self hm.1) hm.2.1
          · dsimp only at hφK
            have hdv : d ≠ v := fun e => hm.2.1 (e ▸ ((hAP.mem_barLine_inr_iff hm.1 v).mp
              (hφK ▸ (φ K).2)) ▸ hAP.mem_direction_self hm.1)
            have hKH : K = H' := Subtype.ext (Subtype.ext (K.1.2.eq_of_mem_two H.2 K.2 hdK
              ⟨v, rfl⟩ ⟨d, rfl⟩ (fun e => hdv (Sum.inr.inj e).symm)))
            have hMV : M = V := hAP.barLine_injective hm.1 hV (hφK.trans (hKH ▸ hFV))
            exact ⟨hdv, hMV⟩
        · rintro ⟨hdv, rfl⟩
          have hVd : M ∉ d.1 := fun hm => hdv ((hAP.direction_eq_of_mem hm).symm.trans hdirV)
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hV hVd).mp
            (by rw [hfig]; exact Or.inr ⟨H', ⟨d, rfl⟩, hFV.symm⟩)
      refine ⟨.c19_12221, ?_, v, V, hVv, hI, hN, hX, hT⟩
      have hfst : Prod.fst '' hyperscaleTrace X = {a | a ≠ v} := by
        rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, _⟩, ⟨h1, _⟩, h2⟩ => h2 ▸ h1, fun h1 => ⟨(d, V), ⟨h1, rfl⟩, rfl⟩⟩
      have hsnd : Prod.snd '' hyperscaleTrace X = {V} := by
        rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨_, _⟩, ⟨_, rfl⟩, rfl⟩; rfl
        · rintro rfl
          obtain ⟨d', -, -, hd'v, -⟩ := exists_three_boundary_ne hAP v
          exact ⟨(d', M), ⟨hd'v, rfl⟩, rfl⟩
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hfst, hsnd, (dirFamilyRank_eq_one_iff _).mpr ⟨v, rfl⟩,
        lineFamilyRank_dir hAP v, pointSetRank_line hV,
        dirFamilyRank_compl_singleton hAP v, (lineFamilyRank_eq_one_iff _).mpr ⟨V, hV, rfl⟩]
  | inl p₀ =>
    have h9 := isKBalancedWith_nine_of_spread_ten hAP h10
    let eP : {L : Set X // L ∈ linePencil p₀} ≃
        {K : DualPlane (SpreadCompletion X) // Sum.inl p₀ ∈ K.1} :=
      { toFun := fun L => ⟨hAP.barLine L.1 L.2.1, (hAP.mem_barLine_inl_iff L.2.1 p₀).mpr L.2.2⟩
        invFun := fun K =>
          ⟨Sum.inl ⁻¹' K.1.1,
            (spreadCompletion_line_inter_carrier hAP.isKRanked_three K.1.2 ⟨p₀, K.2⟩).1, K.2⟩
        left_inv := fun L => Subtype.ext (by ext x; simp [IsAffinePlane.barLine])
        right_inv := fun K => by
          rcases hAP.dualPlane_eq_horizon_or_barLine K.1 with hKH | ⟨L, hL, hKL⟩
          · exfalso; rcases hKH ▸ K.2 with ⟨d, hd⟩; cases hd
          · apply Subtype.ext
            have hpre : Sum.inl ⁻¹' K.1.1 = L := by rw [hKL]; ext x; simp [IsAffinePlane.barLine]
            exact (show hAP.barLine (Sum.inl ⁻¹' K.1.1) _ = hAP.barLine L hL by
              simp only [hpre]).trans hKL.symm }
    let ψ : {L : Set X // L ∈ linePencil p₀} → {L : Set X // L ∈ linePencil p₀} :=
      fun L => eP.symm (φ (eP L))
    have hψ_inv : Function.Involutive ψ := fun L => by simp [ψ, hφ_inv (eP L)]
    have hψ_irr : ∀ L, ψ L ≠ L := fun L e => hφ_irr (eP L) (by
      have h1 := congrArg eP e; simpa [ψ] using h1)
    have hψ_eq : ∀ L : {L : Set X // L ∈ linePencil p₀},
        (φ (eP L)).1 = hAP.barLine (ψ L).1 (ψ L).2.1 := fun L =>
      congrArg Subtype.val (eP.apply_symm_apply (φ (eP L))).symm
    have hI : translationTrace X = ∅ := by
      ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨h1, -⟩ | ⟨K, -, hφK⟩)
      · cases h1
      · rcases (hφK ▸ (φ K).2 :
        (Sum.inl p₀ : SpreadCompletion X) ∈ hAP.horizonLine.1) with ⟨d', hd'⟩
        cases hd'
    have hN : shearTrace X = ∅ := by
      ext M; simp only [Set.mem_empty_iff_false, iff_false]
      intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
      rw [hfig] at h1
      rcases h1 with ⟨h2, -⟩ | ⟨K, hdK, hφK⟩
      · cases h2
      · let L := eP.symm K
        have hK_eq : K = eP L := (eP.apply_symm_apply K).symm
        rw [hK_eq] at hdK hφK
        have hMψ : M = (ψ L).1 := hAP.barLine_injective hM.1 (ψ L).2.1 (hφK.trans (hψ_eq L))
        have hdir : hAP.direction hM.1 = hAP.direction L.2.1 :=
          (hAP.mem_barLine_inr_iff L.2.1 _).mp hdK
        have hpar : IsParallel (ψ L).1 L.1 := (hAP.direction_eq_iff (ψ L).2.1 L.2.1).mp
          (by subst hMψ; exact hdir)
        exact hψ_irr L (Subtype.ext ((isParallel_iff_eq_of_inter_nonempty
          (isFlat_of_isLine (ψ L).2.1) (isFlat_of_isLine L.2.1)
          ⟨p₀, (ψ L).2.2, L.2.2⟩).mp hpar))
    have hX : centralTrace X = ∅ := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨-, ⟨d, hd⟩⟩ | ⟨K, -, hφK⟩)
      · cases hd
      · have hmem := (φ K).2; rw [← hφK] at hmem
        rcases hmem with ⟨d', hd'⟩
        cases hd'
    have hT : hyperscaleTrace X = {q | ∃ L : {L : Set X // L ∈ linePencil p₀},
        q = (hAP.direction L.2.1, (ψ L).1)} := by
      ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hm
        have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨h2, -⟩ | ⟨K, hdK, hφK⟩
        · cases h2
        · let L := eP.symm K
          have hK_eq : K = eP L := (eP.apply_symm_apply K).symm
          rw [hK_eq] at hdK hφK
          exact ⟨L, Prod.ext ((hAP.mem_barLine_inr_iff L.2.1 d).mp hdK)
            (hAP.barLine_injective hm.1 (ψ L).2.1 (hφK.trans (hψ_eq L)))⟩
      · rintro ⟨L, hq⟩
        have hd : d = hAP.direction L.2.1 := congrArg Prod.fst hq
        have hM : M = (ψ L).1 := congrArg Prod.snd hq
        subst hd; subst hM
        have hnot : (ψ L).1 ∉ (hAP.direction L.2.1).1 := fun hm =>
          hψ_irr L (Subtype.ext ((isParallel_iff_eq_of_inter_nonempty
            (isFlat_of_isLine (ψ L).2.1) (isFlat_of_isLine L.2.1)
            ⟨p₀, (ψ L).2.2, L.2.2⟩).mp (((hAP.mem_direction_iff L.2.1).mp hm).2)))
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff (ψ L).2.1 hnot).mp
          (by rw [hfig]; exact Or.inr ⟨eP L, Or.inl rfl, (hψ_eq L).symm⟩)
    refine ⟨.c04_00022_inv, ?_, h9, hI, hN, hX, p₀, ψ, hψ_inv, hψ_irr, hT⟩
    have hfst : Prod.fst '' hyperscaleTrace X = Set.univ := by
      rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      obtain ⟨L, ⟨hLd, hp₀L⟩, -⟩ := d.isSpread.2 p₀
      let L' : {L : Set X // L ∈ linePencil p₀} := ⟨L, d.isSpread.1 L hLd, hp₀L⟩
      exact ⟨(hAP.direction L'.2.1, (ψ L').1), ⟨L', rfl⟩, hAP.direction_eq_of_mem hLd⟩
    have hsnd : Prod.snd '' hyperscaleTrace X = linePencil p₀ := by
      rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨L, rfl⟩, rfl⟩; exact (ψ L).2
      · intro hMp
        let M' : {L : Set X // L ∈ linePencil p₀} := ⟨M, hMp⟩
        refine ⟨(hAP.direction (ψ M').2.1, (ψ (ψ M')).1), ⟨ψ M', rfl⟩, ?_⟩
        rw [hψ_inv]
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hfst, hsnd, dirFamilyRank_empty, lineFamilyRank_empty, pointSetRank_empty,
      dirFamilyRank_univ hAP, lineFamilyRank_linePencil hAP p₀]

private lemma case_plusEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L : DualPlane (SpreadCompletion X)), p ∈ L.1 ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨p, L, hpL, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · rcases hpL with ⟨d, rfl⟩
    have hI : translationTrace X = Set.univ := by
      ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact Or.inl ⟨⟨d', rfl⟩, trivial⟩
    have hN : shearTrace X = d.1 := by
      ext M; constructor
      · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact absurd h2 (hAP.barLine_ne_horizon hM.1)
        · exact (Sum.inr.inj h2) ▸ hAP.mem_direction_self hM.1
      · intro hMd
        have hM : IsLine M := d.isSpread.1 M hMd
        exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
          (by rw [hfig]; exact Or.inr ⟨congrArg Sum.inr (hAP.direction_eq_of_mem hMd),
            Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMd).symm)⟩)
    have hX : centralTrace X = ∅ := by
      ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro (⟨⟨d', heq⟩, -⟩ | ⟨heq, -⟩) <;> cases heq
    have hT : hyperscaleTrace X = ∅ := by
      ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
      intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
      rw [hfig] at h1
      rcases h1 with ⟨-, h2⟩ | ⟨h2, h3⟩
      · exact hAP.barLine_ne_horizon hm.1 h2
      · exact hm.2.1 ((Sum.inr.inj h2) ▸ ((hAP.mem_barLine_inr_iff hm.1 d).mp h3) ▸
          hAP.mem_direction_self hm.1)
    refine ⟨.c23_22000, ?_, hI, ⟨d, hN⟩, hX, hT⟩
    simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
      hI, hN, hX, hT, dirFamilyRank_univ hAP, lineFamilyRank_dir hAP d,
      pointSetRank_empty, dirFamilyRank_empty, lineFamilyRank_empty]
  · cases p with
    | inr d =>
      have hd : d = hAP.direction hL₀ := (hAP.mem_barLine_inr_iff hL₀ d).mp hpL
      apply mk_c17 hAP d
      · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        have hdH : (Sum.inr d : SpreadCompletion X) ∈ (hAP.horizonLine :
          Set (SpreadCompletion X)) := ⟨d, rfl⟩
        simp [(hAP.barLine_ne_horizon hL₀).symm, hdH]
      · ext M; constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
          · exact (hAP.barLine_injective hM.1 hL₀ h2) ▸ hd ▸ hAP.mem_direction_self hL₀
          · exact (Sum.inr.inj h2) ▸ hAP.mem_direction_self hM.1
        · intro hMd
          have hM : IsLine M := d.isSpread.1 M hMd
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
            (by rw [hfig]; exact Or.inr ⟨congrArg Sum.inr (hAP.direction_eq_of_mem hMd),
              Or.inl (congrArg Sum.inr (hAP.direction_eq_of_mem hMd).symm)⟩)
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm]
      · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact hm.2.1 (hAP.barLine_injective hm.1 hL₀ h3 ▸
            (hAP.mem_barLine_inr_iff hL₀ d').mp h2 ▸ hAP.mem_direction_self hL₀)
        · exact hm.2.1 ((Sum.inr.inj h2) ▸ ((hAP.mem_barLine_inr_iff hm.1 d).mp h3) ▸
            hAP.mem_direction_self hm.1)
    | inl p₀ =>
      apply mk_c09 hAP L₀ hL₀
      · ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp [(hAP.barLine_ne_horizon hL₀).symm]
      · ext M; simp only [Set.mem_singleton_iff]
        constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
          · exact hAP.barLine_injective hM.1 hL₀ h2
          · cases h2
        · rintro rfl
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hL₀).mp
            (by rw [hfig]; exact Or.inl ⟨Or.inl rfl, rfl⟩)
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨-, ⟨d, hd⟩⟩)
        · exact hAP.barLine_ne_horizon hL₀ h1.symm
        · cases hd
      · ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
        · exact hm.2.1 (hAP.barLine_injective hm.1 hL₀ h3 ▸
            (hAP.mem_barLine_inr_iff hL₀ d).mp h2 ▸ hAP.mem_direction_self hL₀)
        · cases h2

private lemma case_starEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L : DualPlane (SpreadCompletion X)), p ∉ L.1 ∧
        lenzBarlottiFigure (SpreadCompletion X) = {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨p, L, hpL, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · cases p with
    | inr d => exact absurd ⟨d, rfl⟩ hpL
    | inl p₀ =>
      have hI : translationTrace X = ∅ := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h1⟩
        rcases (h1 ▸ refl_right (Sum.inr d) (Sum.inl p₀) :
          (Sum.inl p₀ : SpreadCompletion X) ∈ H.1) with ⟨d', hd'⟩
        cases hd'
      have hN : shearTrace X = linePencil p₀ := by
        ext M; constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          exact ⟨hM.1, (hAP.mem_barLine_inl_iff hM.1 p₀).mp
            (h1.2 ▸ refl_right (Sum.inr (hAP.direction hM.1)) (Sum.inl p₀))⟩
        · rintro ⟨hM, hp₀M⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
            (by rw [hfig]; refine ⟨⟨_, rfl⟩, ?_⟩
                exact ((hAP.barLine M hM).2.line_eq (Or.inl rfl)
                  (Or.inr ⟨p₀, hp₀M, rfl⟩) (fun e => nomatch e)).symm)
      have hX : centralTrace X = ∅ := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨d, hd⟩, -⟩; cases hd
      have hT : hyperscaleTrace X = ∅ := by
        ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        exact hm.2.1 (((hAP.mem_barLine_inr_iff hm.1 d).mp
          (h1.2 ▸ refl_left (Sum.inr d) (Sum.inl p₀))) ▸ hAP.mem_direction_self hm.1)
      refine ⟨.c13_02000, ?_, hI, ⟨p₀, hN⟩, hX, hT⟩
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_linePencil hAP p₀,
        pointSetRank_empty, lineFamilyRank_empty]
  · cases p with
    | inr h =>
      let d := hAP.direction hL₀
      have hhd : h ≠ d := fun e => hpL (Or.inl (congrArg Sum.inr e))
      apply mk_c15 hAP d
      · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, -⟩; exact (hAP.mem_barLine_inr_iff hL₀ d').mp h1
        · rintro rfl
          exact ⟨Or.inl rfl, (hAP.isLine_horizon.line_eq ⟨d, rfl⟩ ⟨h, rfl⟩
            (fun e => hhd (Sum.inr.inj e).symm)).symm⟩
      · ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        have hdir : hAP.direction hM.1 = d := (hAP.mem_barLine_inr_iff hL₀ _).mp h1.1
        have hhM : (Sum.inr h : SpreadCompletion X) ∈ (hAP.barLine M hM.1).1 :=
          h1.2 ▸ refl_right (Sum.inr (hAP.direction hM.1)) (Sum.inr h : SpreadCompletion X)
        exact hhd (((hAP.mem_barLine_inr_iff hM.1 h).mp hhM).trans hdir)
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h1⟩
        rcases (h1 ▸ refl_left (Sum.inl x) (Sum.inr h) :
          (Sum.inl x : SpreadCompletion X) ∈ H.1) with ⟨d', hd'⟩
        cases hd'
      · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        exact hm.2.1 (((hAP.mem_barLine_inr_iff hm.1 d').mp
          (h1.2 ▸ refl_left (Sum.inr d' : SpreadCompletion X) (Sum.inr h))) ▸
          hAP.mem_direction_self hm.1)
    | inl p₀ =>
      let d := hAP.direction hL₀
      obtain ⟨M₀, ⟨hM₀d, hp₀M₀⟩, -⟩ := d.isSpread.2 p₀
      have hM₀ : IsLine M₀ := d.isSpread.1 M₀ hM₀d
      have hdirM₀ : hAP.direction hM₀ = d := hAP.direction_eq_of_mem hM₀d
      apply mk_c09 hAP M₀ hM₀
      · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h1⟩
        rcases (h1 ▸ refl_right (Sum.inr d') (Sum.inl p₀) :
          (Sum.inl p₀ : SpreadCompletion X) ∈ H.1) with ⟨d'', hd''⟩
        cases hd''
      · ext M; simp only [Set.mem_singleton_iff]
        constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          have hdir : hAP.direction hM.1 = d := (hAP.mem_barLine_inr_iff hL₀ _).mp h1.1
          have hp₀M : p₀ ∈ M := (hAP.mem_barLine_inl_iff hM.1 p₀).mp
            (h1.2 ▸ refl_right (Sum.inr (hAP.direction hM.1)) (Sum.inl p₀))
          exact (d.isSpread.2 p₀).unique ⟨hdir ▸ hAP.mem_direction_self hM.1, hp₀M⟩
            ⟨hM₀d, hp₀M₀⟩
        · rintro rfl
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM₀).mp
            (by rw [hfig]; refine ⟨Or.inl (congrArg Sum.inr hdirM₀), ?_⟩
                exact ((hAP.barLine M hM₀).2.line_eq (Or.inl rfl)
                  (Or.inr ⟨p₀, hp₀M₀, rfl⟩) (fun e => nomatch e)).symm)
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h1⟩
        rcases (h1 ▸ refl_left (Sum.inl x : SpreadCompletion X) (Sum.inl p₀) :
          (Sum.inl x : SpreadCompletion X) ∈ H.1) with ⟨d', hd'⟩
        cases hd'
      · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        exact hm.2.1 (((hAP.mem_barLine_inr_iff hm.1 d').mp
          (h1.2 ▸ refl_left (Sum.inr d') (Sum.inl p₀))) ▸ hAP.mem_direction_self hm.1)

private lemma case_starPoint (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      ∃ (p : SpreadCompletion X) (L : DualPlane (SpreadCompletion X)), p ∉ L.1 ∧
        lenzBarlottiFigure (SpreadCompletion X) =
          {x | (x.1 ∈ L.1 ∧ x.2.1 = line x.1 p) ∨ (x.1 = p ∧ x.2 = L)}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  let H := hAP.horizonLine
  obtain ⟨p, L, hpL, hfig⟩ := hlb
  rcases hAP.dualPlane_eq_horizon_or_barLine L with rfl | ⟨L₀, hL₀, rfl⟩
  · cases p with
    | inr d => exact absurd ⟨d, rfl⟩ hpL
    | inl p₀ =>
      have hI : translationTrace X = ∅ := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        · rcases (h1 ▸ refl_right (Sum.inr d) (Sum.inl p₀) :
            (Sum.inl p₀ : SpreadCompletion X) ∈ H.1) with ⟨d', hd'⟩
          cases hd'
        · cases h1
      have hN : shearTrace X = linePencil p₀ := by
        ext M; constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
          · exact ⟨hM.1, (hAP.mem_barLine_inl_iff hM.1 p₀).mp
              (h2 ▸ refl_right (Sum.inr (hAP.direction hM.1)) (Sum.inl p₀))⟩
          · cases h2
        · rintro ⟨hM, hp₀M⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
            (by rw [hfig]; refine Or.inl ⟨⟨_, rfl⟩, ?_⟩
                exact ((hAP.barLine M hM).2.line_eq (Or.inl rfl)
                  (Or.inr ⟨p₀, hp₀M, rfl⟩) (fun e => nomatch e)).symm)
      have hX : centralTrace X = {p₀} := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨⟨d, hd⟩, -⟩ | ⟨h1, -⟩)
          · cases hd
          · exact Sum.inl.inj h1
        · rintro rfl; exact Or.inr ⟨rfl, trivial⟩
      have hT : hyperscaleTrace X = ∅ := by
        ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact hm.2.1 (((hAP.mem_barLine_inr_iff hm.1 d).mp
            (h2 ▸ refl_left (Sum.inr d) (Sum.inl p₀))) ▸ hAP.mem_direction_self hm.1)
        · cases h2
      refine ⟨.c14_02100, ?_, hI, ⟨p₀, hN, hX⟩, hT⟩
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hT, dirFamilyRank_empty, lineFamilyRank_linePencil hAP p₀,
        (pointSetRank_eq_one_iff _).mpr ⟨p₀, rfl⟩, lineFamilyRank_empty]
  · cases p with
    | inr h =>
      let v := hAP.direction hL₀
      have hVv : L₀ ∈ v.1 := hAP.mem_direction_self hL₀
      have hhv : h ≠ v := fun e => hpL (Or.inl (congrArg Sum.inr e))
      have hL₀h : L₀ ∉ h.1 := fun hm => hhv (hAP.direction_eq_of_mem hm).symm
      have hI : translationTrace X = {v} := by
        ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact (hAP.mem_barLine_inr_iff hL₀ d).mp h1
          · exact absurd h1.symm (hAP.barLine_ne_horizon hL₀)
        · rintro rfl
          exact Or.inl ⟨Or.inl rfl, (hAP.isLine_horizon.line_eq ⟨v, rfl⟩ ⟨h, rfl⟩
            (fun e => hhv (Sum.inr.inj e).symm)).symm⟩
      have hN : shearTrace X = ∅ := by
        ext M; simp only [Set.mem_empty_iff_false, iff_false]
        intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
        rw [hfig] at h1
        rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · have hdir : hAP.direction hM.1 = v := (hAP.mem_barLine_inr_iff hL₀ _).mp h2
          exact hhv (((hAP.mem_barLine_inr_iff hM.1 h).mp
            (h3 ▸ refl_right (Sum.inr (hAP.direction hM.1))
            (Sum.inr h : SpreadCompletion X))).trans hdir)
        · exact hL₀h (hAP.barLine_injective hM.1 hL₀ h3 ▸
            Sum.inr.inj h2 ▸ hAP.mem_direction_self hM.1)
      have hX : centralTrace X = ∅ := by
        ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        · rcases (h1 ▸ refl_left (Sum.inl x) (Sum.inr h) :
            (Sum.inl x : SpreadCompletion X) ∈ H.1) with ⟨d', hd'⟩
          cases hd'
        · cases h1
      have hT : hyperscaleTrace X = {(h, L₀)} := by
        ext ⟨d, M⟩; simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · intro hm
          have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
          rw [hfig] at h1
          rcases h1 with ⟨-, h2⟩ | ⟨h2, h3⟩
          · exact absurd (((hAP.mem_barLine_inr_iff hm.1 d).mp
              (h2 ▸ refl_left (Sum.inr d : SpreadCompletion X) (Sum.inr h))) ▸
              hAP.mem_direction_self hm.1) hm.2.1
          · exact ⟨Sum.inr.inj h2, hAP.barLine_injective hm.1 hL₀ h3⟩
        · rintro ⟨rfl, rfl⟩
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hL₀ hL₀h).mp
            (by rw [hfig]; exact Or.inr ⟨rfl, rfl⟩)
      refine ⟨.c16_10011, ?_, h, v, L₀, hhv, hVv, hI, hN, hX, hT⟩
      have hfst : Prod.fst '' hyperscaleTrace X = {h} := by rw [hT]; simp
      have hsnd : Prod.snd '' hyperscaleTrace X = {L₀} := by rw [hT]; simp
      simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
        hI, hN, hX, hfst, hsnd, lineFamilyRank_empty, pointSetRank_empty,
        (dirFamilyRank_eq_one_iff _).mpr ⟨v, rfl⟩, (dirFamilyRank_eq_one_iff _).mpr ⟨h, rfl⟩,
        (lineFamilyRank_eq_one_iff _).mpr ⟨L₀, hL₀, rfl⟩]
    | inl p₀ =>
      let d := hAP.direction hL₀
      obtain ⟨M₀, ⟨hM₀d, hp₀M₀⟩, -⟩ := d.isSpread.2 p₀
      have hM₀ : IsLine M₀ := d.isSpread.1 M₀ hM₀d
      have hdirM₀ : hAP.direction hM₀ = d := hAP.direction_eq_of_mem hM₀d
      apply mk_c09 hAP M₀ hM₀
      · ext d'; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨h1, -⟩)
        · rcases (h1 ▸ refl_right (Sum.inr d') (Sum.inl p₀) :
            (Sum.inl p₀ : SpreadCompletion X) ∈ H.1) with ⟨d'', hd''⟩
          cases hd''
        · cases h1
      · ext M; simp only [Set.mem_singleton_iff]
        constructor
        · intro hM; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM.1).mpr hM
          rw [hfig] at h1
          rcases h1 with ⟨h2, h3⟩ | ⟨h2, -⟩
          · have hdir : hAP.direction hM.1 = d := (hAP.mem_barLine_inr_iff hL₀ _).mp h2
            have hp₀M : p₀ ∈ M := (hAP.mem_barLine_inl_iff hM.1 p₀).mp
              (h3 ▸ refl_right (Sum.inr (hAP.direction hM.1)) (Sum.inl p₀))
            exact (d.isSpread.2 p₀).unique ⟨hdir ▸ hAP.mem_direction_self hM.1, hp₀M⟩
              ⟨hM₀d, hp₀M₀⟩
          · cases h2
        · rintro rfl
          exact (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM₀).mp
            (by rw [hfig]; refine Or.inl ⟨Or.inl (congrArg Sum.inr hdirM₀), ?_⟩
                exact ((hAP.barLine M hM₀).2.line_eq (Or.inl rfl)
                  (Or.inr ⟨p₀, hp₀M₀, rfl⟩) (fun e => nomatch e)).symm)
      · ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hfig]
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro (⟨-, h1⟩ | ⟨-, h1⟩)
        · rcases (h1 ▸ refl_left (Sum.inl x : SpreadCompletion X) (Sum.inl p₀) :
            (Sum.inl x : SpreadCompletion X) ∈ H.1) with ⟨d', hd'⟩
          cases hd'
        · exact hAP.barLine_ne_horizon hL₀ h1.symm
      · ext ⟨d', M⟩; simp only [Set.mem_empty_iff_false, iff_false]
        intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
        rw [hfig] at h1
        rcases h1 with ⟨-, h2⟩ | ⟨h2, -⟩
        · exact hm.2.1 (((hAP.mem_barLine_inr_iff hm.1 d').mp
            (h2 ▸ refl_left (Sum.inr d') (Sum.inl p₀))) ▸ hAP.mem_direction_self hm.1)
        · cases h2

private lemma case_fullEmpty (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      lenzBarlottiFigure (SpreadCompletion X) = {x | x.1 ∈ x.2.1}) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hI : translationTrace X = Set.univ := by
    ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hlb]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact ⟨d, rfl⟩
  have hN : shearTrace X = allLines X := by
    ext M; simp only [allLines, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun hM => (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
      (by rw [hlb]; exact Or.inl rfl)⟩
  have hX : centralTrace X = ∅ := by
    ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hlb]
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨d, hd⟩; cases hd
  have hT : hyperscaleTrace X = ∅ := by
    ext ⟨d, M⟩; simp only [Set.mem_empty_iff_false, iff_false]
    intro hm; have h1 := (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hm.1 hm.2.1).mpr hm
    rw [hlb] at h1
    exact hm.2.1 (((hAP.mem_barLine_inr_iff hm.1 d).mp h1) ▸ hAP.mem_direction_self hm.1)
  refine ⟨.c24_23000, ?_, hI, hN, hX, hT⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hT, dirFamilyRank_univ hAP, lineFamilyRank_allLines hAP,
    pointSetRank_empty, dirFamilyRank_empty, lineFamilyRank_empty]

private lemma case_fullFull (hAP : IsAffinePlane X)
    (hlb : letI := spreadCompletionLiner hAP.isKRanked_three
      lenzBarlottiFigure (SpreadCompletion X) = Set.univ) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  have hI : translationTrace X = Set.univ := by
    ext d; rw [← hAP.mem_lenzBarlottiFigure_dir_horizon_iff, hlb]; simp
  have hN : shearTrace X = allLines X := by
    ext M; simp only [allLines, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun hM => (hAP.mem_lenzBarlottiFigure_dir_barLine_self_iff hM).mp
      (by rw [hlb]; exact Set.mem_univ _)⟩
  have hX : centralTrace X = Set.univ := by
    ext x; rw [← hAP.mem_lenzBarlottiFigure_pt_horizon_iff, hlb]; simp
  have hT : hyperscaleTrace X = {q | IsLine q.2 ∧ q.2 ∉ q.1.1} := by
    ext ⟨d, M⟩; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hM, hMd⟩ =>
      (hAP.mem_lenzBarlottiFigure_dir_barLine_ne_iff hM hMd).mp (by rw [hlb]; exact Set.mem_univ _)⟩
  refine ⟨.c25_23323, ?_, hI, hN, hX, hT⟩
  have hfst : Prod.fst '' hyperscaleTrace X = Set.univ := by
    rw [hT]; ext d; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨d', -, -, hd'd, -⟩ := exists_three_boundary_ne hAP d
    obtain ⟨x⟩ := hAP.nonempty
    obtain ⟨M, ⟨hMd', -⟩, -⟩ := d'.isSpread.2 x
    exact ⟨(d, M), ⟨d'.isSpread.1 M hMd',
      fun h => hd'd ((hAP.direction_eq_of_mem hMd').symm.trans (hAP.direction_eq_of_mem h))⟩, rfl⟩
  have hsnd : Prod.snd '' hyperscaleTrace X = allLines X := by
    rw [hT]; ext M; simp only [Set.mem_image, Set.mem_ofPred_eq, allLines]
    constructor
    · rintro ⟨⟨_, _⟩, ⟨hM, _⟩, rfl⟩; exact hM
    · intro hM
      obtain ⟨d', -, -, hd', -⟩ := exists_three_boundary_ne hAP (hAP.direction hM)
      exact ⟨(d', M), ⟨hM, fun h => hd' (hAP.direction_eq_of_mem h).symm⟩, rfl⟩
  simp [inxtRank, translationRank, shearRank, centralRank, hyperscaleTraceRank,
    hI, hN, hX, hfst, hsnd, dirFamilyRank_univ hAP, lineFamilyRank_allLines hAP,
    pointSetRank_univ hAP]

end Cases

section Theorem_33_8_2

variable {X : Type u} [Liner X]

/-- Theorem 33.8.2: Every affine plane `X` belongs to one of the 23 realizable INXT classes. -/
theorem inxt_classification (hAP : IsAffinePlane X)
    (hSmall8 : letI := spreadCompletionLiner hAP.isKRanked_three
      ¬ IsLong (SpreadCompletion X) 8 → IsDesarguesian (SpreadCompletion X))
    (hOrder9 : letI := spreadCompletionLiner hAP.isKRanked_three
      IsKBalancedWith (SpreadCompletion X) 2 10 →
        lenzFigure (SpreadCompletion X) = ∅ → lenzBarlottiFigure (SpreadCompletion X) = ∅)
    (hTF : letI := spreadCompletionLiner hAP.isKRanked_three
      ∀ (h4 : IsLong (SpreadCompletion X) 4) (B : ProjectiveBase (SpreadCompletion X)),
        ¬ (B.toTernar hAP.spreadCompletion_isProjectivePlane h4).IsCorps →
        ∀ c, c ≠ (B.toTernar hAP.spreadCompletion_isProjectivePlane h4).one →
        ∀ n : ℕ, 0 < n →
          (B.toTernar hAP.spreadCompletion_isProjectivePlane h4).dotPow c n ≠
            (B.toTernar hAP.spreadCompletion_isProjectivePlane h4).one) :
    ∃ t : INXTType, HasINXTType X hAP t := by
  let := spreadCompletionLiner hAP.isKRanked_three
  obtain ⟨lb, hlb⟩ :=
    lenzBarlotti_classification hAP.spreadCompletion_isProjectivePlane hSmall8 hOrder9 hTF
  cases lb with
  | emptyEmpty => exact case_emptyEmpty hAP hlb
  | emptyPoint => exact case_emptyPoint hAP hlb
  | emptyTwo => exact case_emptyTwo hAP hlb
  | emptyTri => exact case_emptyTri hAP hlb
  | emptyDiag =>
    rcases hlb with ⟨p, L, hpL, hF⟩
    exact case_emptyDiag hAP ⟨p, L, hpL, hF⟩
  | pointLineEmpty => exact case_pointLineEmpty hAP hlb
  | pointLinePoint => exact case_pointLinePoint hAP hlb
  | lineEmpty => exact case_lineEmpty hAP hlb
  | lineParallel => exact case_lineParallel hAP hlb
  | lineInv => exact case_lineInv hAP hlb
  | pointEmpty => exact case_pointEmpty hAP hlb
  | pointEq => exact case_pointEq hAP hlb
  | pointInv => exact case_pointInv hAP hlb
  | plusEmpty => exact case_plusEmpty hAP hlb
  | starEmpty => exact case_starEmpty hAP hlb
  | starPoint => exact case_starPoint hAP hlb
  | fullEmpty => exact case_fullEmpty hAP hlb
  | fullFull => exact case_fullFull hAP hlb

end Theorem_33_8_2

end Liner
