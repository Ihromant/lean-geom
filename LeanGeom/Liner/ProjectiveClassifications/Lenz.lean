import LeanGeom.Liner.ProjectivePlanes.Moufang

/-!
# The Lenz Classification of Projective Planes (Chapter 34, §34.8)

Formalizes the Lenz–Barlotti figure `lenzBarlottiFigure P`, the Lenz figure `lenzFigure P`,
Lenz's Classification Theorem (Theorem 34.8.1, with Claims 34.8.2–34.8.3), Lenz types
(Definition 34.8.5), and their algebraic characterization via ternars (Theorem 34.8.6).
-/

namespace Liner

open scoped Cardinal

universe u

section LenzFigures

variable {P : Type u} [Liner P]

/-- The Lenz–Barlotti figure `LB_P` of a projective plane `P`: all pairs `(p, L)` for which
`P` is `(p, L)`-transitive (equivalently, Desarguesian by Baer's Theorem 34.5.5). -/
def lenzBarlottiFigure (P : Type u) [Liner P] : Set (P × DualPlane P) :=
  {x | IsPointLineTransitive P x.1 x.2.1}

/-- The Lenz figure `L_P` of a projective plane `P`: all incident pairs `(p, L)` with `p ∈ L`
for which `P` is `(p, L)`-transitive. -/
def lenzFigure (P : Type u) [Liner P] : Set (P × DualPlane P) :=
  {x | x.1 ∈ x.2.1 ∧ IsPointLineTransitive P x.1 x.2.1}

lemma mem_lenzBarlottiFigure_iff {p : P} {L : DualPlane P} :
    (p, L) ∈ lenzBarlottiFigure P ↔ IsPointLineTransitive P p L.1 := Iff.rfl

lemma mem_lenzFigure_iff {p : P} {L : DualPlane P} :
    (p, L) ∈ lenzFigure P ↔ p ∈ L.1 ∧ IsPointLineTransitive P p L.1 := Iff.rfl

lemma lenzFigure_subset_lenzBarlottiFigure :
    lenzFigure P ⊆ lenzBarlottiFigure P := fun _ h => h.2

/-- The 7 Lenz classes of projective planes (Theorem 34.8.1, Definition 34.8.5):
`empty` `(∘)`, `pointLine` `(•)`, `point` `(|)`, `line` `(-)`, `pointAndLine` `(+)`,
`star` `(✳)`, `full` `(□)`. -/
inductive LenzType
  | empty
  | pointLine
  | point
  | line
  | pointAndLine
  | star
  | full
  deriving DecidableEq

/-- The canonical Lenz figure shape for each `LenzType` (Theorem 34.8.1). -/
def HasLenzFigure (P : Type u) [Liner P] : LenzType → Prop
  | .empty => lenzFigure P = ∅
  | .pointLine => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧ lenzFigure P = {(p, L)}
  | .point => ∃ p : P, lenzFigure P = {x | x.1 = p ∧ p ∈ x.2.1}
  | .line => ∃ L : DualPlane P, lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L}
  | .pointAndLine => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧
      lenzFigure P = {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)}
  | .star => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧
      lenzFigure P = {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p}
  | .full => lenzFigure P = {x | x.1 ∈ x.2.1}

/-- Definition 34.8.5: `P` has Lenz type *at least* `t`. -/
def HasLenzTypeAtLeast (P : Type u) [Liner P] : LenzType → Prop
  | .empty => True
  | .pointLine => (lenzFigure P).Nonempty
  | .point => ∃ p : P, {x | x.1 = p ∧ p ∈ x.2.1} ⊆ lenzFigure P
  | .line => ∃ L : DualPlane P, {x | x.1 ∈ L.1 ∧ x.2 = L} ⊆ lenzFigure P
  | .pointAndLine => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧
      {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)} ⊆ lenzFigure P
  | .star => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧
      {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p} ⊆ lenzFigure P
  | .full => lenzFigure P = {x | x.1 ∈ x.2.1}

/-- Claim 34.8.2: If `dom[L_P]` is not contained in any single line and `P` contains a
translation line, then `L_P = □`. -/
lemma lenzFigure_eq_full_of_translationLine (hPP : IsProjectivePlane P)
    (hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M)
    {Λ : Set P} (hΛ : IsTranslationLine P Λ) :
    lenzFigure P = {x | x.1 ∈ x.2.1} := by
  have hAll : ∀ L : Set P, IsLine L → IsTranslationLine P L := by
    by_cases h4 : IsLong P 4
    · obtain ⟨⟨p, L⟩, ⟨hpL, hpL_tr⟩, hpΛ⟩ := hdom Λ hΛ.1
      have hne_LΛ : L.1 ≠ Λ := fun h => hpΛ (h ▸ hpL)
      obtain ⟨q, ⟨hqL, hqΛ⟩, -⟩ := hPP.existsUnique_inter L.2 hΛ.1 hne_LΛ
      obtain ⟨lam, hlamΛ, hlamq⟩ := hΛ.1.exists_ne q
      have hlamL : lam ∉ L.1 := fun h => hlamq ((hPP.existsUnique_inter L.2 hΛ.1 hne_LΛ).unique
        ⟨h, hlamΛ⟩ ⟨hqL, hqΛ⟩)
      have hplam : p ≠ lam := fun h => hpΛ (h ▸ hlamΛ)
      -- Pick `lam' ∈ line p lam \ {p, lam}` with `lam' ∉ L ∪ Λ`
      have h4pl : (4 : Cardinal.{u}) ≤ #(line p lam) := h4 _ ⟨p, lam, hplam, rfl⟩
      have hex_lam' : ∃ lam' : P, lam' ∈ line p lam ∧ lam' ≠ p ∧ lam' ≠ lam := by
        obtain ⟨z, hz, hzp, hzlam⟩ := hPP.isLong_three.exists_third_point hplam
        exact ⟨z, hz, hzp, hzlam⟩
      obtain ⟨lam', hlam'_pl, hlam'p, hlam'lam⟩ := hex_lam'
      have hlam'L : lam' ∉ L.1 := fun h => hlam'p ((hPP.existsUnique_inter
        ⟨p, lam, hplam, rfl⟩ L.2 (fun h1 => hlamL (h1 ▸ refl_right p lam))).unique
        ⟨hlam'_pl, h⟩ ⟨refl_left p lam, hpL⟩)
      have hlam'Λ : lam' ∉ Λ := fun h => hlam'lam ((hPP.existsUnique_inter
        ⟨p, lam, hplam, rfl⟩ hΛ.1 (fun h1 => hpΛ (h1 ▸ refl_left p lam))).unique
        ⟨hlam'_pl, h⟩ ⟨refl_right p lam, hlamΛ⟩)
      obtain ⟨A, -, hAlam⟩ := hpL_tr lam lam'
        (fun | Or.inl h => hplam h.symm | Or.inr h => hlamL h) hlam'_pl
        (fun | Or.inl h => hlam'p h | Or.inr h => hlam'L h)
      have hΛ' : IsTranslationLine P (A '' Λ) := hΛ.map_equiv A
      have hne_Λ : Λ ≠ A '' Λ := fun h => hlam'Λ (h ▸ ⟨lam, hlamΛ, hAlam⟩)
      exact ((isMoufang_projectivePlane_tfae hPP).out 4 3).mp
        (Exists.intro Λ (Exists.intro (A '' Λ)
          (And.intro hΛ.1 (And.intro hΛ'.1 (And.intro hne_Λ (And.intro hΛ hΛ'))))))
    · exact fun L hL => (isTranslationLine_iff_isLineLineTransitive hPP hL).mpr
        (fun _ _ => isPointLineTransitive_of_not_isLong_four hPP h4 hL)
  ext ⟨p, L⟩
  simp only [mem_lenzFigure_iff, Set.mem_ofPred_eq]
  exact ⟨fun h => h.1, fun hpL =>
    ⟨hpL, (isTranslationLine_iff_isLineLineTransitive hPP L.2).mp (hAll L.1 L.2) p hpL⟩⟩

/-- Claim 34.8.3: If `dom[L_P]` is not contained in any single line, and there exist distinct
`a, b ∈ dom[L_P]` with `(a, line a b) ∈ L_P`, then `L_P = □`. -/
lemma lenzFigure_eq_full_of_mem_line (hPP : IsProjectivePlane P)
    (hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M)
    {a b : P} (hab : a ≠ b)
    (ha : (a, ⟨line a b, ⟨a, b, hab, rfl⟩⟩) ∈ lenzFigure P)
    (hb : ∃ B : DualPlane P, (b, B) ∈ lenzFigure P) :
    lenzFigure P = {x | x.1 ∈ x.2.1} := by
  obtain ⟨B, hbB, hbB_tr⟩ := hb
  have hTr_ab : IsTranslationLine P (line a b) := by
    rw [isTranslationLine_iff_isLineLineTransitive hPP ⟨a, b, hab, rfl⟩]
    by_cases hB : B.1 = line a b
    · rw [hB] at hbB_tr
      exact fun p hp => ha.2.of_mem_line hPP ⟨a, b, hab, rfl⟩ hbB_tr hp
    · have haB : a ∉ B.1 := fun h => hB (B.2.line_eq h hbB hab).symm
      obtain ⟨c, hc_ab, hca, hcb⟩ := hPP.isLong_three.exists_third_point hab
      have hcB : c ∉ B.1 := fun h => hcb ((hPP.existsUnique_inter ⟨a, b, hab, rfl⟩ B.2
        (fun h1 => haB (h1 ▸ refl_left a b))).unique ⟨hc_ab, h⟩ ⟨refl_right a b, hbB⟩)
      have hc_ba : c ∈ line b a := by rwa [line_comm]
      obtain ⟨A, hA, hAa⟩ := hbB_tr a c
        (fun | Or.inl h => hab h | Or.inr h => haB h) hc_ba
        (fun | Or.inl h => hcb h | Or.inr h => hcB h)
      have hA_ab : A '' line a b = line a b := by
        rw [A.image_line, hAa, hA.2 hbB]
        exact line_eq_of_mem hc_ab (refl_right a b) hcb
      have hc_tr : IsPointLineTransitive P c (line a b) := by
        have h1 := ha.2.map_equiv A
        rwa [hAa, hA_ab] at h1
      intro p hp
      have hp_ac : p ∈ line a c := (line_eq_of_mem (refl_left a b) hc_ab hca.symm).symm ▸ hp
      exact ha.2.of_mem_line hPP ⟨a, b, hab, rfl⟩ hc_tr hp_ac
  exact lenzFigure_eq_full_of_translationLine hPP hdom hTr_ab

/-- Case 3 of Theorem 34.8.1: if `dom[L_P]` is not contained in any line, then `L_P = □`. -/
lemma lenzFigure_eq_full_of_not_collinear (hPP : IsProjectivePlane P)
    (hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M) :
    lenzFigure P = {x | x.1 ∈ x.2.1} := by
  obtain ⟨p₀⟩ := hPP.nonempty
  obtain ⟨M₀, hM₀, -⟩ := hPP.exists_line_not_mem p₀
  obtain ⟨⟨a, A⟩, haA, -⟩ := hdom M₀ hM₀
  obtain ⟨⟨b, B⟩, hbB, hb_notA⟩ := hdom A.1 A.2
  have hab : a ≠ b := fun h => hb_notA (h ▸ haA.1)
  by_cases haB : a ∈ B.1
  · have hBeq : B = ⟨line a b, ⟨a, b, hab, rfl⟩⟩ := Subtype.ext (B.2.line_eq haB hbB.1 hab).symm
    have hba : b ≠ a := hab.symm
    have hb_in : (b, ⟨line b a, ⟨b, a, hba, rfl⟩⟩) ∈ lenzFigure P := by
      convert hbB using 1; refine Prod.ext rfl (Subtype.ext ?_)
      change line b a = B.1
      rw [line_comm]; exact B.2.line_eq haB hbB.1 hab
    exact lenzFigure_eq_full_of_mem_line hPP hdom hba hb_in ⟨A, haA⟩
  · have hne_AB : A.1 ≠ B.1 := fun h => haB (h ▸ haA.1)
    obtain ⟨o, ⟨hoA, hoB⟩, -⟩ := hPP.existsUnique_inter A.2 B.2 hne_AB
    have hao : a ≠ o := fun h => haB (h ▸ hoB)
    have hbo : b ≠ o := fun h => hb_notA (h ▸ hoA)
    have hA_eq : A.1 = line o a := (A.2.line_eq hoA haA.1 hao.symm).symm
    have hB_eq : B.1 = line o b := (B.2.line_eq hoB hbB.1 hbo.symm).symm
    obtain ⟨⟨c, C⟩, hcC, hc_not_ab⟩ := hdom (line a b) ⟨a, b, hab, rfl⟩
    by_cases hco : c = o
    · -- `c = o` and `a ∈ A = line o a`, so `o ∈ dom[L_P]` and `(a, line a o) ∈ L_P`
      have ha_in : (a, ⟨line a o, ⟨a, o, hao, rfl⟩⟩) ∈ lenzFigure P := by
        convert haA using 1; refine Prod.ext rfl (Subtype.ext ?_)
        change line a o = A.1
        rw [line_comm]; exact hA_eq.symm
      exact lenzFigure_eq_full_of_mem_line hPP hdom hao ha_in ⟨C, hco ▸ hcC⟩
    · have hne_co_ab : line c o ≠ line a b := fun h => hc_not_ab (h ▸ refl_left c o)
      obtain ⟨x, ⟨hx_co, hx_ab⟩, -⟩ :=
        hPP.existsUnique_inter ⟨c, o, hco, rfl⟩ ⟨a, b, hab, rfl⟩ hne_co_ab
      have hxo : x ≠ o := fun h => hc_not_ab (by
        have ho_ab : o ∈ line a b := h ▸ hx_ab
        have h1 : line o a = line a b := line_eq_of_mem ho_ab (refl_left a b) hao.symm
        exact False.elim (hb_notA (hA_eq.symm ▸ h1 ▸ refl_right a b)))
      have hx_tr : IsPointLineTransitive P x (line o x) :=
        IsPointLineTransitive.of_shears hPP hao hbo hab
          (hA_eq ▸ haA.2) (hB_eq ▸ hbB.2) hx_ab hxo
      have hxc : x ≠ c := fun h => hc_not_ab (h ▸ hx_ab)
      have hline_xc : line x c = line o x := by
        have h1 : line c o = line o x :=
          (line_eq_of_mem (refl_right c o) hx_co hxo.symm).symm
        rw [← h1]; exact line_eq_of_mem hx_co (refl_left c o) hxc
      have hx_in : (x, ⟨line x c, ⟨x, c, hxc, rfl⟩⟩) ∈ lenzFigure P :=
        ⟨refl_left x c, by change IsPointLineTransitive P x (line x c); rw [hline_xc]; exact hx_tr⟩
      exact lenzFigure_eq_full_of_mem_line hPP hdom hxc hx_in ⟨C, hcC⟩

/-- Theorem 34.8.1 (Lenz, 1954): The Lenz figure `lenzFigure P` of any projective plane `P`
is equal to one of the 7 canonical sets. -/
theorem lenz_classification (hPP : IsProjectivePlane P) :
    ∃ t : LenzType, HasLenzFigure P t := by
  -- Check if `dom[L_P]` is non-collinear
  by_cases hdom : ∀ M : Set P, IsLine M → ∃ x ∈ lenzFigure P, x.1 ∉ M
  · exact ⟨.full, lenzFigure_eq_full_of_not_collinear hPP hdom⟩
  push Not at hdom
  obtain ⟨L₀, hL₀, hdom_sub⟩ := hdom
  -- Check if `rng[L_P]` is non-concurrent (dual to `dom` non-collinear)
  by_cases hrng : ∀ o : P, ∃ x ∈ lenzFigure P, o ∉ x.2.1
  · let := dualLiner hPP
    have hPP' := dualLiner_isProjectivePlane hPP
    have hdom' : ∀ S : Set (DualPlane P), IsLine S → ∃ y ∈ lenzFigure (DualPlane P), y.1 ∉ S := by
      intro S hS
      obtain ⟨o, rfl⟩ := (dualLiner_isLine_iff hPP S).mp hS
      obtain ⟨⟨p, L⟩, ⟨hpL, hpL_tr⟩, hoL⟩ := hrng o
      refine ⟨(L, ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩),
        ⟨hpL, (isPointLineTransitive_iff_dual hPP L.2).mp hpL_tr⟩, hoL⟩
    have hfull' := lenzFigure_eq_full_of_not_collinear hPP' hdom'
    refine ⟨.full, ?_⟩
    ext ⟨p, L⟩
    simp only [mem_lenzFigure_iff, Set.mem_ofPred_eq]
    refine ⟨fun h => h.1, fun hpL => ⟨hpL, ?_⟩⟩
    have h1 : (L, ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩) ∈
        lenzFigure (DualPlane P) := by rw [hfull']; exact hpL
    exact (isPointLineTransitive_iff_dual hPP L.2).mpr h1.2
  push Not at hrng
  obtain ⟨o, hrng_sub⟩ := hrng
  -- Now `∀ x ∈ lenzFigure P, x.1 ∈ L₀` and `∀ x ∈ lenzFigure P, o ∈ x.2.1`.
  by_cases hemp : lenzFigure P = ∅
  · exact ⟨.empty, hemp⟩
  obtain ⟨⟨a, A⟩, haA⟩ := Set.nonempty_iff_ne_empty.mpr hemp
  -- Case split on whether `dom[L_P]` is a singleton `{a}`
  by_cases hdom1 : ∀ x ∈ lenzFigure P, x.1 = a
  · -- Case 1: `dom = {a}`
    by_cases hrng1 : ∀ x ∈ lenzFigure P, x.2 = A
    · refine ⟨.pointLine, a, A, haA.1, ?_⟩
      ext x; simp only [Set.mem_singleton_iff]
      exact ⟨fun hx => Prod.ext (hdom1 x hx) (hrng1 x hx), fun hx => hx ▸ haA⟩
    · push Not at hrng1
      obtain ⟨⟨b, B⟩, hbB, hBA⟩ := hrng1
      have hba : b = a := hdom1 _ hbB
      subst hba
      refine ⟨.point, b, ?_⟩
      ext ⟨p, L⟩; simp only [Set.mem_ofPred_eq]
      refine ⟨fun h => ⟨hdom1 _ h, (hdom1 _ h) ▸ h.1⟩, ?_⟩
      rintro ⟨rfl, haL⟩
      exact ⟨haL, haA.2.of_inter_line hPP A.2 B.2 L.2 (fun h => hBA (Subtype.ext h.symm))
        haA.1 hbB.1 haL hbB.2⟩
  · -- `dom` has ≥ 2 points
    push Not at hdom1
    obtain ⟨⟨b, B⟩, hbB, hba⟩ := hdom1
    have hL₀_eq : L₀ = line a b :=
      (hL₀.line_eq (hdom_sub _ haA) (hdom_sub _ hbB) (Ne.symm hba)).symm
    -- Case 2.1: `rng = {A}`
    by_cases hrng1 : ∀ x ∈ lenzFigure P, x.2 = A
    · have hBA : B = A := hrng1 _ hbB
      have hA_eq : A.1 = L₀ := by
        rw [hL₀_eq]; exact (A.2.line_eq haA.1 (hBA ▸ hbB.1) (Ne.symm hba)).symm
      refine ⟨.line, A, ?_⟩
      ext ⟨p, L⟩; simp only [Set.mem_ofPred_eq]
      refine ⟨fun h => ⟨hA_eq.symm ▸ hdom_sub _ h, hrng1 _ h⟩, ?_⟩
      rintro ⟨hpA, rfl⟩
      have hp_ab : p ∈ line a b := by rwa [← hL₀_eq, ← hA_eq]
      exact ⟨hpA, haA.2.of_mem_line hPP L.2 (by rw [← hBA]; exact hbB.2) hp_ab⟩
    · -- Case 2.2: `dom` has ≥ 2 points (all on `L₀`) and `rng` has ≥ 2 lines (all through `o`)
      push Not at hrng1
      by_cases hoL₀ : o ∈ L₀
      · -- Subcase `o ∈ L₀`: must be `(+)`
        let L₀' : DualPlane P := ⟨L₀, hL₀⟩
        have hcase_plus : (∃ p : P, ∃ L₁ L₂ : DualPlane P, L₁ ≠ L₂ ∧
            (p, L₁) ∈ lenzFigure P ∧ (p, L₂) ∈ lenzFigure P) →
            HasLenzFigure P .pointAndLine := by
          rintro ⟨p, L₁, L₂, hne, hp₁, hp₂⟩
          have hpo : p = o := (hPP.existsUnique_inter L₁.2 L₂.2
            (fun h => hne (Subtype.ext h))).unique
            ⟨hp₁.1, hp₂.1⟩ ⟨hrng_sub _ hp₁, hrng_sub _ hp₂⟩
          subst hpo
          have h_all_p : ∀ L : DualPlane P, p ∈ L.1 → (p, L) ∈ lenzFigure P := fun L hpL =>
            ⟨hpL, hp₁.2.of_inter_line hPP L₁.2 L₂.2 L.2 (fun h => hne (Subtype.ext h))
              hp₁.1 hp₂.1 hpL hp₂.2⟩
          -- Find `q ∈ dom \ {p}`
          obtain ⟨⟨q, Q⟩, hqQ, hqp⟩ : ∃ x ∈ lenzFigure P, x.1 ≠ p := by
            by_cases hap : a = p
            · exact ⟨(b, B), hbB, fun h => hba (h.trans hap.symm)⟩
            · exact ⟨(a, A), haA, hap⟩
          have hQ_eq : Q = L₀' :=
            Subtype.ext ((Q.2.line_eq (hrng_sub _ hqQ) hqQ.1 hqp.symm).symm.trans
            (hL₀.line_eq hoL₀ (hdom_sub _ hqQ) hqp.symm))
          have h_all_L₀ : ∀ x ∈ L₀, (x, L₀') ∈ lenzFigure P := fun x hx =>
            ⟨hx, (h_all_p L₀' hoL₀).2.of_mem_line hPP hL₀ (hQ_eq ▸ hqQ.2)
              ((hL₀.line_eq hoL₀ (hdom_sub _ hqQ) hqp.symm).symm ▸ hx)⟩
          refine ⟨p, L₀', hoL₀, ?_⟩
          ext ⟨x, L⟩; simp only [Set.mem_ofPred_eq]
          constructor
          · intro hxL
            by_cases hxp : x = p
            · exact Or.inr ⟨hxp, hxp ▸ hxL.1⟩
            · refine Or.inl ⟨hdom_sub _ hxL, Subtype.ext ?_⟩
              exact (L.2.line_eq (hrng_sub _ hxL) hxL.1 (Ne.symm hxp)).symm.trans
                (hL₀.line_eq hoL₀ (hdom_sub _ hxL) (Ne.symm hxp))
          · rintro (⟨hxL₀, rfl⟩ | ⟨rfl, hpL⟩)
            · exact h_all_L₀ x hxL₀
            · exact h_all_p L hpL
        by_cases h22a : ∃ p : P, ∃ L₁ L₂ : DualPlane P, L₁ ≠ L₂ ∧
            (p, L₁) ∈ lenzFigure P ∧ (p, L₂) ∈ lenzFigure P
        · exact ⟨.pointAndLine, hcase_plus h22a⟩
        · -- Show 22b implies 22a, and 22c is impossible when `o ∈ L₀`
          obtain ⟨⟨c, C⟩, hcC, hCA⟩ := hrng1
          -- Either `A ≠ L₀'` or `C ≠ L₀'`
          have h_ex_ne : ∃ (x : P) (X : DualPlane P), (x, X) ∈ lenzFigure P ∧ X ≠ L₀' := by
            by_cases hAL : A = L₀'
            · exact ⟨c, C, hcC, fun h => hCA (h.trans hAL.symm)⟩
            · exact ⟨a, A, haA, hAL⟩
          obtain ⟨x, X, hxX, hXL⟩ := h_ex_ne
          -- Since `x ∈ L₀` and `x ∈ X` and `o ∈ L₀ ∩ X`, `x = o`!
          have hxo : x = o := (hPP.existsUnique_inter hL₀ X.2
            (fun h => hXL (Subtype.ext h.symm))).unique
            ⟨hdom_sub _ hxX, hxX.1⟩ ⟨hoL₀, hrng_sub _ hxX⟩
          subst hxo
          -- Pick `y ∈ dom \ {x}` with `(y, Y) ∈ lenzFigure P`
          obtain ⟨⟨y, Y⟩, hyY, hyx⟩ : ∃ z ∈ lenzFigure P, z.1 ≠ x := by
            by_cases hax : a = x
            · exact ⟨(b, B), hbB, fun h => hba (h.trans hax.symm)⟩
            · exact ⟨(a, A), haA, hax⟩
          have hY_eq : Y = L₀' :=
            Subtype.ext ((Y.2.line_eq (hrng_sub _ hyY) hyY.1 hyx.symm).symm.trans
            (hL₀.line_eq hoL₀ (hdom_sub _ hyY) hyx.symm))
          -- By `(y, L₀')`-transitivity? No, we have `(x, X)` with `X ≠ L₀'` and `(y, L₀')`.
          -- Move `X` by `F ∈ Aut_{y, L₀'}(P)`? No, `F` fixes `x ∈ L₀'` and moves `X`!
          obtain ⟨z, hzX, hzx⟩ := X.2.exists_ne x
          have hzL₀ : z ∉ L₀ := fun h => hzx ((hPP.existsUnique_inter hL₀ X.2
            (fun h1 => hXL (Subtype.ext h1.symm))).unique ⟨h, hzX⟩ ⟨hoL₀, hxX.1⟩)
          have hzy : z ≠ y := fun h => hzL₀ (h ▸ hdom_sub _ hyY)
          obtain ⟨z', hz'_yz, hz'y, hz'z⟩ := hPP.isLong_three.exists_third_point hzy.symm
          have hz'L₀ : z' ∉ L₀ := fun h => hz'y ((hPP.existsUnique_inter
            ⟨y, z, hzy.symm, rfl⟩ hL₀ (fun h1 => hzL₀ (h1 ▸ refl_right y z))).unique
            ⟨hz'_yz, h⟩ ⟨refl_left y z, hdom_sub _ hyY⟩)
          obtain ⟨F, hF, hFz⟩ := (hY_eq ▸ hyY.2) z z'
            (fun | Or.inl h => hzy h | Or.inr h => hzL₀ h) hz'_yz
            (fun | Or.inl h => hz'y h | Or.inr h => hz'L₀ h)
          have hFx : F x = x := hF.2 hoL₀
          have hFX_ne : (⟨F '' X.1, (F.isLine_image_iff X.1).mpr X.2⟩ : DualPlane P) ≠ X := by
            intro h
            have hz'X : z' ∈ X.1 := (congrArg Subtype.val h) ▸ ⟨z, hzX, hFz⟩
            have hline_yz : line y z = X.1 :=
              (line_eq_of_mem (refl_right y z) hz'_yz hz'z.symm).symm.trans
                (X.2.line_eq hzX hz'X hz'z.symm)
            have hyX : y ∈ X.1 := hline_yz ▸ refl_left y z
            exact hyx ((hPP.existsUnique_inter hL₀ X.2
              (fun h1 => hXL (Subtype.ext h1.symm))).unique
              ⟨hdom_sub _ hyY, hyX⟩ ⟨hoL₀, hxX.1⟩)
          have hFxX : (x, ⟨F '' X.1, (F.isLine_image_iff X.1).mpr X.2⟩) ∈ lenzFigure P :=
            ⟨⟨x, hxX.1, hFx⟩, hFx ▸ hxX.2.map_equiv F⟩
          exact absurd ⟨x, X, ⟨F '' X.1, (F.isLine_image_iff X.1).mpr X.2⟩, hFX_ne.symm, hxX, hFxX⟩
            h22a
      · -- Subcase `o ∉ L₀`: must be `(✳)`
        have ha_ne_o : a ≠ o := fun h => hoL₀ (h ▸ hdom_sub _ haA)
        have hb_ne_o : b ≠ o := fun h => hoL₀ (h ▸ hdom_sub _ hbB)
        have hA_eq : A.1 = line o a := (A.2.line_eq (hrng_sub _ haA) haA.1 ha_ne_o.symm).symm
        have hB_eq : B.1 = line o b := (B.2.line_eq (hrng_sub _ hbB) hbB.1 hb_ne_o.symm).symm
        refine ⟨.star, o, ⟨L₀, hL₀⟩, hoL₀, ?_⟩
        ext ⟨x, L⟩; simp only [Set.mem_ofPred_eq]
        constructor
        · intro hxL
          have hxL₀ : x ∈ L₀ := hdom_sub _ hxL
          have hxo : x ≠ o := fun h => hoL₀ (h ▸ hxL₀)
          exact ⟨hxL₀, (L.2.line_eq hxL.1 (hrng_sub _ hxL) hxo).symm⟩
        · rintro ⟨hxL₀, hLeq⟩
          have hxo : x ≠ o := fun h => hoL₀ (h ▸ hxL₀)
          have hx_ab : x ∈ line a b := hL₀_eq ▸ hxL₀
          have hx_tr : IsPointLineTransitive P x (line o x) :=
            IsPointLineTransitive.of_shears hPP ha_ne_o hb_ne_o (Ne.symm hba)
              (hA_eq ▸ haA.2) (hB_eq ▸ hbB.2) hx_ab hxo
          refine ⟨hLeq ▸ refl_left x o, ?_⟩
          rw [hLeq, line_comm]; exact hx_tr

/-- Theorem 34.8.6 (1): `P` (4-long) has Lenz type at least `(•)` iff some ternar of `P` is
linear and associative-plus. -/
theorem hasLenzTypeAtLeast_pointLine_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    HasLenzTypeAtLeast P .pointLine ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocPlus := by
  constructor
  · rintro ⟨⟨p, L⟩, hpL, hpL_tr⟩
    obtain ⟨q, hqL, hqp⟩ := L.2.exists_ne p
    obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hqp.symm
    have hinf : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hqL hpL hqp
    exact ⟨B, ((B.ternar_isLinear_isAssocPlus_tfae hPP h4).out 2 1).mp (by rwa [hBv, hinf])⟩
  · rintro ⟨B, hLA⟩
    have htr := ((B.ternar_isLinear_isAssocPlus_tfae hPP h4).out 1 2).mp hLA
    exact ⟨(B.vertInf hPP, ⟨B.infLine hPP, B.isLine_infLine hPP⟩), refl_right _ _, htr⟩

/-- Theorem 34.8.6 (2): `P` (4-long) has Lenz type at least `(|)` iff some ternar of `P` is
linear, left-distributive, and associative-plus. -/
theorem hasLenzTypeAtLeast_point_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    HasLenzTypeAtLeast P .point ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssocPlus := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨M, hM, hpM⟩ := hPP.exists_line_not_mem p
    obtain ⟨r, hrM, -⟩ := hM.exists_two_ne
    have hpr : p ≠ r := fun h => hpM (h ▸ hrM)
    obtain ⟨B, hBv, -⟩ := exists_projectiveBase_of_ne hPP h4 hpr
    have hpp : IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP) := fun S hS hvS =>
      (@hp (B.vertInf hPP, ⟨S, hS⟩) ⟨hBv, hBv ▸ hvS⟩).2
    exact ⟨B, ((B.ternar_isLinear_isLeftDistrib_isAssocPlus_tfae hPP h4).out 2 1).mp hpp⟩
  · rintro ⟨B, hL⟩
    have hpp := ((B.ternar_isLinear_isLeftDistrib_isAssocPlus_tfae hPP h4).out 1 2).mp hL
    refine ⟨B.vertInf hPP, ?_⟩
    rintro ⟨q, L⟩ ⟨rfl, hvL⟩
    exact ⟨hvL, hpp L.1 L.2 hvL⟩

/-- Theorem 34.8.6 (3): `P` (4-long) has Lenz type at least `(-)` iff some ternar of `P` is
linear, right-distributive, and associative-plus. -/
theorem hasLenzTypeAtLeast_line_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    HasLenzTypeAtLeast P .line ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssocPlus := by
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨h, hhL, v, hvL, hhv⟩ := L.2.exists_two_ne
    obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hhv.symm
    have hinf : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hhL hvL hhv
    have hLL : IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) := fun p hp => by
      have h1 := hL (show (p, L) ∈ {x | x.1 ∈ L.1 ∧ x.2 = L} from ⟨hinf ▸ hp, rfl⟩)
      rw [hinf]; exact h1.2
    exact ⟨B, ((B.ternar_isLinear_isRightDistrib_isAssocPlus_tfae hPP h4).out 2 1).mp hLL⟩
  · rintro ⟨B, hR⟩
    have hLL := ((B.ternar_isLinear_isRightDistrib_isAssocPlus_tfae hPP h4).out 1 2).mp hR
    refine ⟨⟨B.infLine hPP, B.isLine_infLine hPP⟩, ?_⟩
    rintro ⟨p, L⟩ ⟨hp, rfl⟩
    exact ⟨hp, hLL p hp⟩

/-- Theorem 34.8.6 (4): `P` (4-long) has Lenz type at least `(+)` iff some ternar of `P` is
linear, distributive, and associative-plus. -/
theorem hasLenzTypeAtLeast_pointAndLine_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    HasLenzTypeAtLeast P .pointAndLine ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus := by
  constructor
  · rintro ⟨p, L, hpL, hsub⟩
    obtain ⟨q, hqL, hqp⟩ := L.2.exists_ne p
    obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hqp.symm
    have hinf : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hqL hpL hqp
    have hLL : IsLineLineTransitive P (B.infLine hPP) (B.infLine hPP) := fun x hx => by
      have h1 := @hsub (x, L) (Or.inl ⟨hinf ▸ hx, rfl⟩)
      rw [hinf]; exact h1.2
    have hpp : IsPointPointTransitive P (B.vertInf hPP) (B.vertInf hPP) := fun S hS hvS =>
      (hsub (show (B.vertInf hPP, ⟨S, hS⟩) ∈ _ from Or.inr ⟨hBv, hBv ▸ hvS⟩)).2
    exact ⟨B, ((B.ternar_isLinear_isDistrib_isAssocPlus_tfae hPP h4).out 2 1).mp
      (And.intro hLL hpp)⟩
  · rintro ⟨B, hD⟩
    have h2 := ((B.ternar_isLinear_isDistrib_isAssocPlus_tfae hPP h4).out 1 2).mp hD
    refine ⟨B.vertInf hPP, ⟨B.infLine hPP, B.isLine_infLine hPP⟩, refl_right _ _, ?_⟩
    rintro ⟨x, L⟩ (⟨hx, rfl⟩ | ⟨rfl, hvL⟩)
    · exact ⟨hx, h2.1 x hx⟩
    · exact ⟨hvL, h2.2 L.1 L.2 hvL⟩

/-- Theorem 34.8.6 (5): `P` (4-long) has Lenz type at least `(□)` iff some ternar of `P` is
linear, distributive, associative-plus, and alternative-dot. -/
theorem hasLenzTypeAtLeast_full_iff (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    HasLenzTypeAtLeast P .full ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus ∧
        (B.toTernar hPP h4).IsAltDot := by
  have h53 := (isMoufang_projectivePlane_ternar_tfae hPP h4).out 5 3
  rw [h53]
  constructor
  · intro hfull L hL
    rw [isTranslationLine_iff_isLineLineTransitive hPP hL]
    intro p hp
    have h1 : (p, ⟨L, hL⟩) ∈ lenzFigure P := by rw [hfull]; exact hp
    exact h1.2
  · intro hAll
    ext ⟨p, L⟩
    simp only [mem_lenzFigure_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun hpL =>
      ⟨hpL, (isTranslationLine_iff_isLineLineTransitive hPP L.2).mp (hAll L.1 L.2) p hpL⟩⟩

end LenzFigures

end Liner
