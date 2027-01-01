import LeanGeom.Liner.ProjectiveClassifications.Lenz
import LeanGeom.Liner.ProjectivePlanes.PlusPulsDuality
import LeanGeom.Liner.AffineClassifications

/-!
# Lenz–Barlotti Types and Algebraic Characterizations (Chapter 34, §34.9, Part 1)

Formalizes the 18 Lenz–Barlotti types (`LenzBarlottiType`), their exact figure shapes
(`HasLenzBarlottiFigure`), the `HasLenzBarlottiTypeAtLeast` order (Definition 34.9.13),
Theorem 34.9.14 (algebraic characterization of Lenz–Barlotti types via ternars), and
Corollary 34.9.15 (a projective plane is Desarguesian iff its dual is Desarguesian).
-/

namespace Liner

open scoped Cardinal

universe u

section LenzBarlottiDefs

variable {P : Type u} [Liner P]

/-- The 18 Lenz–Barlotti types of projective planes (Theorem 34.9.1, Definition 34.9.13). -/
inductive LenzBarlottiType
  | emptyEmpty       -- (∘∘) / I.1
  | emptyPoint       -- (∘•) / I.2
  | emptyTwo         -- (∘·.·) / I.3
  | emptyTri         -- (∘∴) / I.4
  | emptyDiag        -- (∘\) / I.6
  | pointLineEmpty   -- (•∘) / II.1
  | pointLinePoint   -- (••) / II.2
  | lineEmpty        -- (-∘) / IV.a.1
  | lineParallel     -- (-‖) / IV.a.2
  | lineInv          -- (-//) / IV.a.3
  | pointEmpty       -- (|∘) / IV.b.1
  | pointEq          -- (|=) / IV.b.2
  | pointInv         -- (|//) / IV.b.3
  | plusEmpty        -- (+∘) / V.1
  | starEmpty        -- (✳∘) / III.1
  | starPoint        -- (✳•) / III.2
  | fullEmpty        -- (□∘) / VII.1
  | fullFull         -- (□■) / VII.2
  deriving DecidableEq

/-- The exact Lenz–Barlotti figure shape for each of the 18 types (Theorem 34.9.1). -/
def HasLenzBarlottiFigure (P : Type u) [Liner P] : LenzBarlottiType → Prop
  | .emptyEmpty => lenzBarlottiFigure P = ∅
  | .emptyPoint => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧ lenzBarlottiFigure P = {(p, L)}
  | .emptyTwo => ∃ (p q : P) (L Λ : DualPlane P),
      p ∈ Λ.1 ∧ p ∉ L.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧ lenzBarlottiFigure P = {(p, L), (q, Λ)}
  | .emptyTri => ∃ (a b c : P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      c ∉ line a b ∧
      lenzBarlottiFigure P =
        {(a, ⟨line b c, ⟨b, c, hbc, rfl⟩⟩),
         (b, ⟨line a c, ⟨a, c, hac, rfl⟩⟩),
         (c, ⟨line a b, ⟨a, b, hab, rfl⟩⟩)}
  | .emptyDiag => ∃ (p : P) (L : DualPlane P) (_ : p ∈ L.1)
      (F : {x : P // x ∈ L.1 ∧ x ≠ p} ≃ {M : DualPlane P // p ∈ M.1 ∧ M ≠ L}),
      lenzBarlottiFigure P = {q | ∃ x : {x : P // x ∈ L.1 ∧ x ≠ p}, q = (x.1, (F x).1)}
  | .pointLineEmpty => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧ lenzBarlottiFigure P = {(p, L)}
  | .pointLinePoint => ∃ (p q : P) (L Λ : DualPlane P),
      p ∈ L.1 ∧ p ∈ Λ.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧ lenzBarlottiFigure P = {(p, L), (q, Λ)}
  | .lineEmpty => ∃ L : DualPlane P, lenzBarlottiFigure P = {x | x.1 ∈ L.1 ∧ x.2 = L}
  | .lineParallel => ∃ (L : DualPlane P) (p q : P), p ∈ L.1 ∧ q ∈ L.1 ∧ p ≠ q ∧
      lenzBarlottiFigure P =
        {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ q ∈ x.2.1) ∨ (x.1 = q ∧ p ∈ x.2.1)}
  | .lineInv => ∃ (L : DualPlane P) (φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1}),
      Function.Involutive φ ∧ (∀ x, φ x ≠ x) ∧ IsKBalancedWith P 2 10 ∧
      lenzBarlottiFigure P =
        {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ ∃ hx : x.1 ∈ L.1, (φ ⟨x.1, hx⟩).1 ∈ x.2.1}
  | .pointEmpty => ∃ p : P, lenzBarlottiFigure P = {x | x.1 = p ∧ p ∈ x.2.1}
  | .pointEq => ∃ (p : P) (L Λ : DualPlane P), p ∈ L.1 ∧ p ∈ Λ.1 ∧ L ≠ Λ ∧
      lenzBarlottiFigure P =
        {x | (x.1 = p ∧ p ∈ x.2.1) ∨ (x.1 ∈ L.1 ∧ x.2 = Λ) ∨ (x.1 ∈ Λ.1 ∧ x.2 = L)}
  | .pointInv => ∃ (p : P)
      (φ : {L : DualPlane P // p ∈ L.1} → {L : DualPlane P // p ∈ L.1}),
      Function.Involutive φ ∧ (∀ L, φ L ≠ L) ∧ IsKBalancedWith P 2 10 ∧
      lenzBarlottiFigure P =
        {x | (x.1 = p ∧ p ∈ x.2.1) ∨ ∃ L : {L : DualPlane P // p ∈ L.1},
          x.1 ∈ L.1.1 ∧ x.2 = (φ L).1}
  | .plusEmpty => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧
      lenzBarlottiFigure P = {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)}
  | .starEmpty => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧
      lenzBarlottiFigure P = {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p}
  | .starPoint => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧
      lenzBarlottiFigure P = {x | (x.1 ∈ L.1 ∧ x.2.1 = line x.1 p) ∨ (x.1 = p ∧ x.2 = L)}
  | .fullEmpty => lenzBarlottiFigure P = {x | x.1 ∈ x.2.1}
  | .fullFull => lenzBarlottiFigure P = Set.univ

/-- Definition 34.9.13: `P` has Lenz–Barlotti type *at least* `t`. -/
def HasLenzBarlottiTypeAtLeast (P : Type u) [Liner P] : LenzBarlottiType → Prop
  | .emptyEmpty => True
  | .emptyPoint => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧ (p, L) ∈ lenzBarlottiFigure P
  | .emptyTwo => ∃ (p q : P) (L Λ : DualPlane P),
      p ∈ Λ.1 ∧ p ∉ L.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧
      (p, L) ∈ lenzBarlottiFigure P ∧ (q, Λ) ∈ lenzBarlottiFigure P
  | .emptyTri => ∃ (a b c : P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      c ∉ line a b ∧
      (a, ⟨line b c, ⟨b, c, hbc, rfl⟩⟩) ∈ lenzBarlottiFigure P ∧
      (b, ⟨line a c, ⟨a, c, hac, rfl⟩⟩) ∈ lenzBarlottiFigure P ∧
      (c, ⟨line a b, ⟨a, b, hab, rfl⟩⟩) ∈ lenzBarlottiFigure P
  | .emptyDiag => ∃ (p : P) (L : DualPlane P) (_ : p ∈ L.1)
      (F : {x : P // x ∈ L.1 ∧ x ≠ p} ≃ {M : DualPlane P // p ∈ M.1 ∧ M ≠ L}),
      ∀ x : {x : P // x ∈ L.1 ∧ x ≠ p}, (x.1, (F x).1) ∈ lenzBarlottiFigure P
  | .pointLineEmpty => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧ (p, L) ∈ lenzBarlottiFigure P
  | .pointLinePoint => ∃ (p q : P) (L Λ : DualPlane P),
      p ∈ L.1 ∧ p ∈ Λ.1 ∧ q ∈ L.1 ∧ q ∉ Λ.1 ∧
      (p, L) ∈ lenzBarlottiFigure P ∧ (q, Λ) ∈ lenzBarlottiFigure P
  | .lineEmpty => ∃ L : DualPlane P, {x | x.1 ∈ L.1 ∧ x.2 = L} ⊆ lenzBarlottiFigure P
  | .lineParallel => ∃ (L : DualPlane P) (p q : P), p ∈ L.1 ∧ q ∈ L.1 ∧ p ≠ q ∧
      {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ q ∈ x.2.1) ∨ (x.1 = q ∧ p ∈ x.2.1)} ⊆
        lenzBarlottiFigure P
  | .lineInv => ∃ (L : DualPlane P) (φ : {x : P // x ∈ L.1} → {x : P // x ∈ L.1}),
      Function.Involutive φ ∧ (∀ x, φ x ≠ x) ∧
      {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ ∃ hx : x.1 ∈ L.1, (φ ⟨x.1, hx⟩).1 ∈ x.2.1} ⊆
        lenzBarlottiFigure P
  | .pointEmpty => ∃ p : P, {x | x.1 = p ∧ p ∈ x.2.1} ⊆ lenzBarlottiFigure P
  | .pointEq => ∃ (p : P) (L Λ : DualPlane P), p ∈ L.1 ∧ p ∈ Λ.1 ∧ L ≠ Λ ∧
      {x | (x.1 = p ∧ p ∈ x.2.1) ∨ (x.1 ∈ L.1 ∧ x.2 = Λ) ∨ (x.1 ∈ Λ.1 ∧ x.2 = L)} ⊆
        lenzBarlottiFigure P
  | .pointInv => ∃ (p : P)
      (φ : {L : DualPlane P // p ∈ L.1} → {L : DualPlane P // p ∈ L.1}),
      Function.Involutive φ ∧ (∀ L, φ L ≠ L) ∧
      {x | (x.1 = p ∧ p ∈ x.2.1) ∨ ∃ L : {L : DualPlane P // p ∈ L.1},
        x.1 ∈ L.1.1 ∧ x.2 = (φ L).1} ⊆ lenzBarlottiFigure P
  | .plusEmpty => ∃ (p : P) (L : DualPlane P), p ∈ L.1 ∧
      {x | (x.1 ∈ L.1 ∧ x.2 = L) ∨ (x.1 = p ∧ p ∈ x.2.1)} ⊆ lenzBarlottiFigure P
  | .starEmpty => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧
      {x | x.1 ∈ L.1 ∧ x.2.1 = line x.1 p} ⊆ lenzBarlottiFigure P
  | .starPoint => ∃ (p : P) (L : DualPlane P), p ∉ L.1 ∧
      {x | (x.1 ∈ L.1 ∧ x.2.1 = line x.1 p) ∨ (x.1 = p ∧ x.2 = L)} ⊆ lenzBarlottiFigure P
  | .fullEmpty => {x | x.1 ∈ x.2.1} ⊆ lenzBarlottiFigure P
  | .fullFull => lenzBarlottiFigure P = Set.univ

/-- Bridge: `(d, line u e)`-transitivity iff `AB.IsDiagScale hAP`. -/
lemma ProjectiveBase.isPointLineTransitive_diagInf_unitVert_iff (B : ProjectiveBase P)
    (hPP : IsProjectivePlane P) (h4 : IsLong P 4) :
    IsPointLineTransitive P (B.diagInf hPP) (line B.u B.e) ↔
      (B.toAffineBase hPP h4).IsDiagScale (B.affPlane_isAffinePlane hPP h4) := by
  have hAP := B.affPlane_isAffinePlane hPP h4
  let AB := B.toAffineBase hPP h4
  have hdo : B.diagInf hPP ≠ B.o :=
    fun h => B.o_not_mem_infLine hPP (h ▸ (B.diagInf_spec hPP).2)
  have hline_do : line (B.diagInf hPP) B.o = line B.o B.e :=
    line_eq_of_mem (B.diagInf_spec hPP).1 (refl_left B.o B.e) hdo
  have ho_not_ue : B.o ∉ line B.u B.e := fun h =>
    B.e_not_mem_uo (mem_line_right_of_mem h B.u_ne_o)
  constructor
  · intro htr z hz hze
    rw [AffineBase.diag, B.toAffineBase_diunit hPP h4] at hz
    rw [B.toAffineBase_diunit hPP h4] at hze
    have hz_not_ue : z.1 ∉ line B.u B.e := fun h => hze (Subtype.ext (by
      have hne : line B.o B.e ≠ line B.u B.e := fun h1 =>
        B.e_not_mem_uo (mem_line_right_of_mem (h1 ▸ refl_left B.o B.e) B.u_ne_o)
      exact (hPP.existsUnique_inter ⟨B.o, B.e, B.e_ne_o.symm, rfl⟩
        ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩ hne).unique ⟨hz, h⟩
        ⟨refl_right B.o B.e, refl_right B.u B.e⟩))
    obtain ⟨A, hA, hAo⟩ := htr B.o z.1
      (fun | Or.inl h => hdo h.symm | Or.inr h => ho_not_ue h)
      (hline_do ▸ hz)
      (fun | Or.inl h => z.2.2 (h ▸ (B.diagInf_spec hPP).2) | Or.inr h => hz_not_ue h)
    have hAinf : A '' B.infLine hPP = B.infLine hPP := by
      have hline : line (B.horizInf hPP) (B.diagInf hPP) = B.infLine hPP :=
        (B.isLine_infLine hPP).line_eq (refl_left _ _) (B.diagInf_spec hPP).2
          (B.diagInf_ne_horizInf hPP).symm
      rw [← hline]; exact hA.1 (B.horizInf hPP)
    have haff := B.image_affPlane_of_image_infLine hPP hAinf
    refine ⟨A.restrictSets haff, ⟨?_, ?_⟩, Subtype.ext hAo⟩
    · rw [AffineBase.diag, B.toAffineBase_diunit hPP h4]
      change A B.o ∈ line B.o B.e; rw [hAo]; exact hz
    · intro x hx
      rw [B.toAffineBase_diunit hPP h4] at hx
      exact Subtype.ext (hA.2 hx)
  · intro hDS
    apply isPointLineTransitive_of_transitive_on_line hPP ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩
      (a := B.o) (fun | Or.inl h => hdo h.symm | Or.inr h => ho_not_ue h)
    intro z hz hz_out
    by_cases hzo : z = B.o
    · exact ⟨1, (autCentralAxial P _ _).one_mem, hzo.symm⟩
    have hz_oe : z ∈ line B.o B.e := hline_do ▸ hz
    have hzd : z ≠ B.diagInf hPP := fun h => hz_out (Or.inl h)
    have hzI : z ∉ B.infLine hPP := fun h => hzd (B.diagInf_unique hPP hz_oe h)
    have hze : z ≠ B.e := fun h => hz_out (Or.inr (h ▸ refl_right B.u B.e))
    let z' : B.affPlane hPP := ⟨z, Set.mem_univ _, hzI⟩
    have hz'_diag : z' ∈ AB.diag hAP := by
      rw [AffineBase.diag, B.toAffineBase_diunit hPP h4]; exact hz_oe
    have hz'_ne : z' ≠ AB.diunit hAP := by
      rw [B.toAffineBase_diunit hPP h4]; exact fun h => hze (congrArg Subtype.val h)
    obtain ⟨Φ, hΦ, hΦo⟩ := hDS z' hz'_diag hz'_ne
    obtain ⟨A, hA, hAext⟩ := B.extend_aff_mem_autCentralAxial hPP h4 (B.diagInf_spec hPP).2
      ⟨B.u, B.e, B.e_ne_u.symm, rfl⟩ (fun h => B.u_not_mem_infLine hPP (h ▸ refl_left B.u B.e))
      (fun x hx => hΦ.2 (by rw [B.toAffineBase_diunit hPP h4]; exact hx))
      (fun h => hzo (congrArg Subtype.val (hΦo.symm.trans h)))
      (by rw [hΦo]; exact hz)
    exact ⟨A, hA, (hAext AB.o).trans (congrArg Subtype.val hΦo)⟩

end LenzBarlottiDefs

section Theorem_34_9_14

variable {P : Type u} [Liner P] (hPP : IsProjectivePlane P) (h4 : IsLong P 4)

/-- Theorem 34.9.14 `(∘•)`. -/
theorem hasLenzBarlottiTypeAtLeast_emptyPoint_iff :
    HasLenzBarlottiTypeAtLeast P .emptyPoint ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocDot := by
  constructor
  · rintro ⟨p, L, hpL, htr⟩
    obtain ⟨o, hoL, v, hvL, hov⟩ := L.2.exists_two_ne
    have hp_ov : p ∉ line o v := by rwa [L.2.line_eq hoL hvL hov]
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 (o := o) (h := p) (v := v)
      (fun e => hp_ov (e ▸ refl_right o v))
      (fun e => hp_ov ((line_eq_of_mem e (refl_right p v) hov).symm ▸ refl_left p v))
    have hL_eq : line B.o (B.vertInf hPP) = L.1 := by
      rw [hBo, hBv]; exact L.2.line_eq hoL hvL hov
    exact ⟨B, ((B.ternar_isLinear_isAssocDot_tfae hPP h4).out 2 1).mp (by rwa [hBh, hL_eq])⟩
  · rintro ⟨B, hLA⟩
    have htr := ((B.ternar_isLinear_isAssocDot_tfae hPP h4).out 1 2).mp hLA
    refine ⟨B.horizInf hPP, ⟨line B.o (B.vertInf hPP),
      ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩⟩, ?_, htr⟩
    dsimp only; rw [B.line_o_vertInf hPP]
    intro hh
    have hne : line B.o B.u ≠ line B.o B.w := fun h =>
      B.isTriangle.not_mem_line_bc (h ▸ refl_right B.o B.u)
    exact B.horizInf_ne_o hPP ((hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
      ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne).unique
      ⟨(B.horizInf_spec hPP).1, hh⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)

/-- Theorem 34.9.14 `(∘·.·)`. -/
theorem hasLenzBarlottiTypeAtLeast_emptyTwo_tfae :
    List.TFAE
      [ HasLenzBarlottiTypeAtLeast P .emptyTwo
      , ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
          (B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssocDot
      , ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
          (B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssocDot ] := by
  tfae_have 1 → 3 := by
    rintro ⟨p, q, L, Λ, hpΛ, hpL, hqL, hqΛ, hp_tr, hq_tr⟩
    have hLΛ : L.1 ≠ Λ.1 := fun h => hpL (h ▸ hpΛ)
    obtain ⟨o, ⟨hoL, hoΛ⟩, -⟩ := hPP.existsUnique_inter L.2 Λ.2 hLΛ
    have hpq : p ≠ q := fun h => hpL (h ▸ hqL)
    have ho_pq : o ∉ line p q := fun ho => by
      have hpo : p ≠ o := fun h => hpL (h ▸ hoL)
      have hqo : q ≠ o := fun h => hqΛ (h ▸ hoΛ)
      have h1 : line o p = Λ.1 := Λ.2.line_eq hoΛ hpΛ hpo.symm
      have h2 : line o q = L.1 := L.2.line_eq hoL hqL hqo.symm
      have h3 : line o p = line o q :=
        (line_eq_of_mem ho (refl_left p q) hpo.symm).trans
          (line_eq_of_mem ho (refl_right p q) hqo.symm).symm
      exact hLΛ (h2.symm.trans (h3.symm.trans h1))
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hpq ho_pq
    have hL_eq : line B.o (B.vertInf hPP) = L.1 := by
      rw [hBo, hBv]; exact L.2.line_eq hoL hqL (fun h => hqΛ (h.symm ▸ hoΛ))
    have hΛ_eq : line B.o (B.horizInf hPP) = Λ.1 := by
      rw [hBo, hBh]; exact Λ.2.line_eq hoΛ hpΛ (fun h => hpL (h.symm ▸ hoL))
    exact ⟨B, ((B.ternar_isLinear_isRightDistrib_isAssocDot_tfae hPP h4).out 2 1).mp
      (And.intro (by rwa [hBh, hL_eq]) (by rwa [hBv, hΛ_eq]))⟩
  tfae_have 3 → 1 := by
    rintro ⟨B, hR⟩
    have h2 := ((B.ternar_isLinear_isRightDistrib_isAssocDot_tfae hPP h4).out 1 2).mp hR
    have hne : line B.o B.u ≠ line B.o B.w := fun h =>
      B.isTriangle.not_mem_line_bc (h ▸ refl_right B.o B.u)
    refine ⟨B.horizInf hPP, B.vertInf hPP,
      ⟨line B.o (B.vertInf hPP), ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩⟩,
      ⟨line B.o (B.horizInf hPP), ⟨B.o, B.horizInf hPP, (B.horizInf_ne_o hPP).symm, rfl⟩⟩,
      refl_right _ _, ?_, refl_right _ _, ?_, h2.1, h2.2⟩
    · dsimp only; rw [B.line_o_vertInf hPP]; intro hh
      exact B.horizInf_ne_o hPP ((hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
        ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne).unique
        ⟨(B.horizInf_spec hPP).1, hh⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
    · dsimp only; rw [B.line_o_horizInf hPP]; intro hv
      exact B.vertInf_ne_o hPP ((hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
        ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne).unique
        ⟨hv, (B.vertInf_spec hPP).1⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
  tfae_have 1 → 2 := by
    rintro ⟨p, q, L, Λ, hpΛ, hpL, hqL, hqΛ, hp_tr, hq_tr⟩
    have hLΛ : L.1 ≠ Λ.1 := fun h => hpL (h ▸ hpΛ)
    obtain ⟨v, ⟨hvL, hvΛ⟩, -⟩ := hPP.existsUnique_inter L.2 Λ.2 hLΛ
    have hpv : p ≠ v := fun h => hpL (h ▸ hvL)
    have hq_pv : q ∉ line p v := by rwa [Λ.2.line_eq hpΛ hvΛ hpv]
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hpv hq_pv
    have hL_eq : line B.o (B.vertInf hPP) = L.1 := by
      rw [hBo, hBv]; exact L.2.line_eq hqL hvL (fun h => hqΛ (h ▸ hvΛ))
    have hΛ_eq : B.infLine hPP = Λ.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact Λ.2.line_eq hpΛ hvΛ hpv
    exact ⟨B, ((B.ternar_isLinear_isLeftDistrib_isAssocDot_tfae hPP h4).out 2 1).mp
      (And.intro (by rwa [hBh, hL_eq]) (by rwa [hBo, hΛ_eq]))⟩
  tfae_have 2 → 1 := by
    rintro ⟨B, hL⟩
    have h2 := ((B.ternar_isLinear_isLeftDistrib_isAssocDot_tfae hPP h4).out 1 2).mp hL
    have hne : line B.o B.u ≠ line B.o B.w := fun h =>
      B.isTriangle.not_mem_line_bc (h ▸ refl_right B.o B.u)
    refine ⟨B.horizInf hPP, B.o,
      ⟨line B.o (B.vertInf hPP), ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩⟩,
      ⟨B.infLine hPP, B.isLine_infLine hPP⟩,
      refl_left _ _, ?_, refl_left _ _, B.o_not_mem_infLine hPP, h2.1, h2.2⟩
    dsimp only; rw [B.line_o_vertInf hPP]; intro hh
    exact B.horizInf_ne_o hPP ((hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
      ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne).unique
      ⟨(B.horizInf_spec hPP).1, hh⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)
  tfae_finish

/-- Theorem 34.9.14 `(∘∴)`. -/
theorem hasLenzBarlottiTypeAtLeast_emptyTri_iff :
    HasLenzBarlottiTypeAtLeast P .emptyTri ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocDot := by
  constructor
  · rintro ⟨a, b, c, hab, hac, hbc, hc_ab, ha_tr, hb_tr, hc_tr⟩
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hab hc_ab
    have h1 : line B.o (B.vertInf hPP) = line b c := by rw [hBo, hBv, line_comm]
    have h2 : line B.o (B.horizInf hPP) = line a c := by rw [hBo, hBh, line_comm]
    have h3 : B.infLine hPP = line a b := by unfold ProjectiveBase.infLine; rw [hBh, hBv]
    exact ⟨B, ((B.ternar_isLinear_isDistrib_isAssocDot_tfae hPP h4).out 2 1).mp
      (And.intro (by rwa [hBh, h1]) (And.intro (by rwa [hBv, h2]) (by rwa [hBo, h3])))⟩
  · rintro ⟨B, hD⟩
    have h2 := ((B.ternar_isLinear_isDistrib_isAssocDot_tfae hPP h4).out 1 2).mp hD
    refine ⟨B.horizInf hPP, B.vertInf hPP, B.o,
      B.horizInf_ne_vertInf hPP, B.horizInf_ne_o hPP, B.vertInf_ne_o hPP,
      B.o_not_mem_infLine hPP, ?_, ?_, h2.2.2⟩
    · change IsPointLineTransitive P (B.horizInf hPP) (line (B.vertInf hPP) B.o)
      rw [line_comm]; exact h2.1
    · change IsPointLineTransitive P (B.vertInf hPP) (line (B.horizInf hPP) B.o)
      rw [line_comm]; exact h2.2.1

/-- Theorem 34.9.14 `(∘\)`. -/
theorem hasLenzBarlottiTypeAtLeast_emptyDiag_iff :
    HasLenzBarlottiTypeAtLeast P .emptyDiag ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsAssocDot ∧ (B.toTernar hPP h4).IsDiagScale := by
  constructor
  · rintro ⟨v, L, hvL, F, hF⟩
    obtain ⟨h, hhL, hhv⟩ := L.2.exists_ne v
    obtain ⟨d, hd_hv, hdh, hdv⟩ := hPP.isLong_three.exists_third_point hhv
    have hdL : d ∈ L.1 := (L.2.line_eq hhL hvL hhv).symm ▸ hd_hv
    let h' : {x : P // x ∈ L.1 ∧ x ≠ v} := ⟨h, hhL, hhv⟩
    let d' : {x : P // x ∈ L.1 ∧ x ≠ v} := ⟨d, hdL, hdv⟩
    have hh'd' : h' ≠ d' := fun e => hdh (congrArg Subtype.val e).symm
    let V := (F h').1
    let E := (F d').1
    have hVE : V ≠ E := fun e => hh'd' (F.injective (Subtype.ext e))
    have hvV : v ∈ V.1 := (F h').2.1
    have hvE : v ∈ E.1 := (F d').2.1
    have hVL : V ≠ L := (F h').2.2
    have hEL : E ≠ L := (F d').2.2
    obtain ⟨o, hoV, hov⟩ := V.2.exists_ne v
    have hoL : o ∉ L.1 := fun h1 => hov ((hPP.existsUnique_inter V.2 L.2
      (fun e => hVL (Subtype.ext e))).unique ⟨hoV, h1⟩ ⟨hvV, hvL⟩)
    have hoE : o ∉ E.1 := fun h1 => hov ((hPP.existsUnique_inter V.2 E.2
      (fun e => hVE (Subtype.ext e))).unique ⟨hoV, h1⟩ ⟨hvV, hvE⟩)
    have hod : o ≠ d := fun e => hoL (e ▸ hdL)
    have hoh : o ≠ h := fun e => hoL (e ▸ hhL)
    have hne_od_E : line o d ≠ E.1 := fun e => hoE (e ▸ refl_left o d)
    obtain ⟨e, ⟨he_od, heE⟩, -⟩ := hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ E.2 hne_od_E
    have heL : e ∉ L.1 := fun h1 => by
      have hed : e = d := (hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ L.2
        (fun e1 => hoL (e1 ▸ refl_left o d))).unique ⟨he_od, h1⟩ ⟨refl_right o d, hdL⟩
      have hdv' : d = v := (hPP.existsUnique_inter E.2 L.2
        (fun e1 => hEL (Subtype.ext e1))).unique ⟨hed ▸ heE, hdL⟩ ⟨hvE, hvL⟩
      exact hdv hdv'
    have hne_oh_E : line o h ≠ E.1 := fun e1 => hoE (e1 ▸ refl_left o h)
    obtain ⟨u, ⟨hu_oh, huE⟩, -⟩ := hPP.existsUnique_inter ⟨o, h, hoh, rfl⟩ E.2 hne_oh_E
    have heh : e ≠ h := fun e1 => heL (e1 ▸ hhL)
    have hne_eh_V : line e h ≠ V.1 := fun e1 => heL (by
      have hhV : h ∈ V.1 := e1 ▸ refl_right e h
      have hhv' : h = v := (hPP.existsUnique_inter V.2 L.2
        (fun e2 => hVL (Subtype.ext e2))).unique ⟨hhV, hhL⟩ ⟨hvV, hvL⟩
      exact absurd hhv' hhv)
    obtain ⟨w, ⟨hw_eh, hwV⟩, -⟩ := hPP.existsUnique_inter ⟨e, h, heh, rfl⟩ V.2 hne_eh_V
    have huo : u ≠ o := fun e1 => hoE (e1 ▸ huE)
    have hwo : w ≠ o := fun e1 => by
      have ho_eh : o ∈ line e h := e1 ▸ hw_eh
      have hline_oh : line o h = line e h :=
        line_eq_of_mem ho_eh (refl_right e h) hoh
      have he_oh : e ∈ line o h := hline_oh ▸ refl_left e h
      have hne_od_oh : line o d ≠ line o h := fun e2 => hdh ((hPP.existsUnique_inter
        ⟨o, d, hod, rfl⟩ L.2 (fun e3 => hoL (e3 ▸ refl_left o d))).unique
        ⟨refl_right o d, hdL⟩ ⟨e2 ▸ refl_right o h, hhL⟩)
      have heo : e = o := (hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ ⟨o, h, hoh, rfl⟩
        hne_od_oh).unique ⟨he_od, he_oh⟩ ⟨refl_left o d, refl_left o h⟩
      exact hoE (heo ▸ heE)
    have hline_uo : line u o = line o h := line_eq_of_mem hu_oh (refl_left o h) huo
    have hline_ow : line o w = V.1 := V.2.line_eq hoV hwV hwo.symm
    have hw_not_uo : w ∉ line u o := fun h1 => hwo (by
      rw [hline_uo] at h1
      have hne : line o h ≠ V.1 := fun e1 => hhv ((hPP.existsUnique_inter V.2 L.2
        (fun e2 => hVL (Subtype.ext e2))).unique ⟨e1 ▸ refl_right o h, hhL⟩ ⟨hvV, hvL⟩)
      exact (hPP.existsUnique_inter ⟨o, h, hoh, rfl⟩ V.2 hne).unique
        ⟨h1, hwV⟩ ⟨refl_left o h, hoV⟩)
    have he_not_uo : e ∉ line u o := fun h1 => by
      rw [hline_uo] at h1
      have hne : line o d ≠ line o h := fun e2 => hdh ((hPP.existsUnique_inter
        ⟨o, d, hod, rfl⟩ L.2 (fun e3 => hoL (e3 ▸ refl_left o d))).unique
        ⟨refl_right o d, hdL⟩ ⟨e2 ▸ refl_right o h, hhL⟩)
      have heo : e = o := (hPP.existsUnique_inter ⟨o, d, hod, rfl⟩ ⟨o, h, hoh, rfl⟩
        hne).unique ⟨he_od, h1⟩ ⟨refl_left o d, refl_left o h⟩
      exact hoE (heo ▸ heE)
    have he_not_ow : e ∉ line o w := fun h1 => by
      rw [hline_ow] at h1
      have hev : e = v := (hPP.existsUnique_inter V.2 E.2
        (fun e2 => hVE (Subtype.ext e2))).unique ⟨h1, heE⟩ ⟨hvV, hvE⟩
      exact heL (hev ▸ hvL)
    have hue : u ≠ e := fun e1 => he_not_uo (e1 ▸ refl_left u o)
    have hline_ue : line u e = E.1 := E.2.line_eq huE heE hue
    have he_not_uw : e ∉ line u w := fun h1 => by
      have hwE : w ∈ E.1 := by
        rw [← hline_ue]; exact mem_line_right_of_mem h1 hue
      have hwv : w = v := (hPP.existsUnique_inter V.2 E.2
        (fun e2 => hVE (Subtype.ext e2))).unique ⟨hwV, hwE⟩ ⟨hvV, hvE⟩
      have hve : v ∈ line e h := hwv ▸ hw_eh
      have hline_eh : line e h = L.1 :=
        (line_eq_of_mem (refl_right e h) hve hhv).symm.trans (L.2.line_eq hhL hvL hhv)
      exact heL (hline_eh ▸ refl_left e h)
    let B : ProjectiveBase P :=
      { u := u, o := o, w := w, e := e
        isTriangle := by
          have hP : IsPlane (flatHull (insert w (line u o))) :=
            isPlane_flatHull_insert ⟨u, o, huo, rfl⟩ hw_not_uo
          have heq : flatHull (insert w (line u o)) = flatHull ({u, o, w} : Set P) := by
            rw [← flatHull_pair u o, flatHull_insert_flatHull]
            congr 1; ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have hrk : rank (flatHull ({u, o, w} : Set P)) = 3 := heq ▸ hP.2
          rw [rank_flatHull] at hrk; exact hrk
        e_not_mem_uo := he_not_uo
        e_not_mem_ow := he_not_ow
        e_not_mem_uw := he_not_uw }
    have hBh : B.horizInf hPP = h := by
      symm; apply B.horizInf_unique hPP
      · change h ∈ line o u; rw [line_comm, hline_uo]; exact refl_right o h
      · change h ∈ line w e
        have hwe : w ≠ e := fun e1 => he_not_ow (e1 ▸ refl_right o w)
        have h1 : line w e = line e h :=
          line_eq_of_mem hw_eh (refl_left e h) hwe
        rw [h1]; exact refl_right e h
    have hBv : B.vertInf hPP = v := by
      symm; apply B.vertInf_unique hPP
      · change v ∈ line o w; rw [hline_ow]; exact hvV
      · change v ∈ line u e; rw [hline_ue]; exact hvE
    have hBd : B.diagInf hPP = d := by
      symm; apply B.diagInf_unique hPP
      · change d ∈ line o e
        have hoe : o ≠ e := fun e1 => hoE (e1 ▸ heE)
        rw [line_eq_of_mem (refl_left o d) he_od hoe]; exact refl_right o d
      · unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact (L.2.line_eq hhL hvL hhv).symm ▸ hdL
    have hAP := B.affPlane_isAffinePlane hPP h4
    have hHS : (B.toAffineBase hPP h4).IsHorizScale :=
      (B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4).mp (by
        rw [hBh, B.line_o_vertInf hPP]; change IsPointLineTransitive P h (line o w)
        rw [hline_ow]; exact hF h')
    have hDS : (B.toAffineBase hPP h4).IsDiagScale hAP :=
      (B.isPointLineTransitive_diagInf_unitVert_iff hPP h4).mp (by
        rw [hBd]; change IsPointLineTransitive P d (line u e)
        rw [hline_ue]; exact hF d')
    exact ⟨B, (((B.toAffineBase hPP h4).isHorizScale_and_isDiagScale_tfae hAP).out 1 3).mp
      (And.intro hHS hDS)⟩
  · rintro ⟨B, hLAD⟩
    have hAP := B.affPlane_isAffinePlane hPP h4
    have hHD := (((B.toAffineBase hPP h4).isHorizScale_and_isDiagScale_tfae hAP).out 3 1).mp hLAD
    have hh_tr : IsPointLineTransitive P (B.horizInf hPP) (line B.o (B.vertInf hPP)) :=
      (B.isPointLineTransitive_horizInf_vertAxis_iff hPP h4).mpr hHD.1
    have hd_tr : IsPointLineTransitive P (B.diagInf hPP) (line B.u B.e) :=
      (B.isPointLineTransitive_diagInf_unitVert_iff hPP h4).mpr hHD.2
    let v := B.vertInf hPP
    let h := B.horizInf hPP
    let d := B.diagInf hPP
    let L : DualPlane P := ⟨B.infLine hPP, B.isLine_infLine hPP⟩
    -- Build bijection `F : {q // q ∈ L ∧ q ≠ v} ≃ {M // v ∈ M ∧ M ≠ L}`:
    -- `h ↦ line o v`, and for `q ≠ h`: `e_q ∈ line o q ∩ line w e`, `M = line v e_q`.
    have he_ex : ∀ q : {x : P // x ∈ L.1 ∧ x ≠ v}, q.1 ≠ h →
        ∃! r : P, r ∈ line B.o q.1 ∩ line B.w B.e := by
      intro q hqh
      have hoq : B.o ≠ q.1 := fun e => B.o_not_mem_infLine hPP (e ▸ q.2.1)
      have hne : line B.o q.1 ≠ line B.w B.e := fun e => hqh ((hPP.existsUnique_inter
        ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ (B.isLine_infLine hPP)
        (fun e1 => B.w_not_mem_infLine hPP (e1 ▸ refl_left B.w B.e))).unique
        ⟨e ▸ refl_right B.o q.1, q.2.1⟩ ⟨(B.horizInf_spec hPP).2, refl_left _ _⟩)
      exact hPP.existsUnique_inter ⟨B.o, q.1, hoq, rfl⟩ ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ hne
    let eqPt : ∀ q : {x : P // x ∈ L.1 ∧ x ≠ v}, q.1 ≠ h → P := fun q hqh =>
      Classical.choose (he_ex q hqh).exists
    have heqPt_spec : ∀ (q : {x : P // x ∈ L.1 ∧ x ≠ v}) (hqh : q.1 ≠ h),
        eqPt q hqh ∈ line B.o q.1 ∧ eqPt q hqh ∈ line B.w B.e := fun q hqh =>
      Classical.choose_spec (he_ex q hqh).exists
    have heqPt_ne_v : ∀ (q : {x : P // x ∈ L.1 ∧ x ≠ v}) (hqh : q.1 ≠ h), eqPt q hqh ≠ v := by
      intro q hqh e
      have hv_we : v ∈ line B.w B.e := e ▸ (heqPt_spec q hqh).2
      exact B.horizInf_ne_vertInf hPP ((hPP.existsUnique_inter
        ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ (B.isLine_infLine hPP)
        (fun e1 => B.w_not_mem_infLine hPP (e1 ▸ refl_left B.w B.e))).unique
        ⟨(B.horizInf_spec hPP).2, refl_left _ _⟩ ⟨hv_we, refl_right _ _⟩)
    have heqPt_not_L : ∀ (q : {x : P // x ∈ L.1 ∧ x ≠ v}) (hqh : q.1 ≠ h),
        eqPt q hqh ∉ L.1 := fun q hqh e => hqh
      (((hPP.existsUnique_inter ⟨B.o, q.1, fun e1 => B.o_not_mem_infLine hPP (e1 ▸ q.2.1), rfl⟩
        (B.isLine_infLine hPP) (fun e1 => B.o_not_mem_infLine hPP (e1 ▸ refl_left _ _))).unique
        ⟨refl_right _ _, q.2.1⟩ ⟨(heqPt_spec q hqh).1, e⟩).trans
      ((hPP.existsUnique_inter ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ (B.isLine_infLine hPP)
        (fun e1 => B.w_not_mem_infLine hPP (e1 ▸ refl_left B.w B.e))).unique
        ⟨(heqPt_spec q hqh).2, e⟩ ⟨(B.horizInf_spec hPP).2, refl_left _ _⟩))
    classical
    let Ffun : {x : P // x ∈ L.1 ∧ x ≠ v} → {M : DualPlane P // v ∈ M.1 ∧ M ≠ L} := fun q =>
      if hqh : q.1 = h then
        ⟨⟨line B.o v, ⟨B.o, v, (B.vertInf_ne_o hPP).symm, rfl⟩⟩, refl_right _ _,
          fun e => B.o_not_mem_infLine hPP
            ((show line B.o v = B.infLine hPP from congrArg Subtype.val e) ▸ refl_left _ _)⟩
      else
        ⟨⟨line v (eqPt q hqh), ⟨v, eqPt q hqh, (heqPt_ne_v q hqh).symm, rfl⟩⟩, refl_left _ _,
          fun e => heqPt_not_L q hqh
            ((show line v (eqPt q hqh) = L.1 from congrArg Subtype.val e) ▸ refl_right _ _)⟩
    have hF_bij : Function.Bijective Ffun := by
      constructor
      · intro q₁ q₂ h12
        by_cases h1 : q₁.1 = h
        · by_cases h2 : q₂.1 = h
          · exact Subtype.ext (h1.trans h2.symm)
          · exfalso
            have heq : line B.o v = line v (eqPt q₂ h2) := by
              have := congrArg (fun M => M.1.1) h12
              simpa only [Ffun, h1, h2, ↓reduceDIte] using this
            have heq_ov : eqPt q₂ h2 ∈ line B.o B.w := by
              rw [← B.line_o_vertInf hPP, heq]; exact refl_right _ _
            have heq_w : eqPt q₂ h2 = B.w := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
              ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
              (fun e => B.e_not_mem_ow (e ▸ refl_right B.w B.e))).unique
              ⟨heq_ov, (heqPt_spec q₂ h2).2⟩ ⟨refl_right B.o B.w, refl_left B.w B.e⟩
            have hline : line B.o q₂.1 = line B.o B.w :=
              (line_eq_of_mem (refl_left B.o q₂.1) (heq_w ▸ (heqPt_spec q₂ h2).1) B.o_ne_w).symm
            exact q₂.2.2 ((hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
              (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left B.o B.w))).unique
              ⟨hline ▸ refl_right _ _, q₂.2.1⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩)
        · by_cases h2 : q₂.1 = h
          · exfalso
            have heq : line v (eqPt q₁ h1) = line B.o v := by
              have := congrArg (fun M => M.1.1) h12
              simpa only [Ffun, h1, h2, ↓reduceDIte] using this
            have heq_ov : eqPt q₁ h1 ∈ line B.o B.w := by
              rw [← B.line_o_vertInf hPP, ← heq]; exact refl_right _ _
            have heq_w : eqPt q₁ h1 = B.w := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
              ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
              (fun e => B.e_not_mem_ow (e ▸ refl_right B.w B.e))).unique
              ⟨heq_ov, (heqPt_spec q₁ h1).2⟩ ⟨refl_right B.o B.w, refl_left B.w B.e⟩
            have hline : line B.o q₁.1 = line B.o B.w :=
              (line_eq_of_mem (refl_left B.o q₁.1) (heq_w ▸ (heqPt_spec q₁ h1).1) B.o_ne_w).symm
            exact q₁.2.2 ((hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
              (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left B.o B.w))).unique
              ⟨hline ▸ refl_right _ _, q₁.2.1⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩)
          · have heq : line v (eqPt q₁ h1) = line v (eqPt q₂ h2) := by
              have := congrArg (fun M => M.1.1) h12
              simpa only [Ffun, h1, h2, ↓reduceDIte] using this
            have hne_we : line v (eqPt q₁ h1) ≠ line B.w B.e := fun e =>
              B.horizInf_ne_vertInf hPP ((hPP.existsUnique_inter ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
                (B.isLine_infLine hPP)
                (fun e1 => B.w_not_mem_infLine hPP (e1 ▸ refl_left B.w B.e))).unique
                ⟨(B.horizInf_spec hPP).2, refl_left _ _⟩ ⟨e ▸ refl_left _ _, refl_right _ _⟩)
            have hr_eq : eqPt q₁ h1 = eqPt q₂ h2 := (hPP.existsUnique_inter
              ⟨v, eqPt q₁ h1, (heqPt_ne_v q₁ h1).symm, rfl⟩ ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
              hne_we).unique ⟨refl_right _ _, (heqPt_spec q₁ h1).2⟩
              ⟨heq ▸ refl_right _ _, (heqPt_spec q₂ h2).2⟩
            have ho_ne : B.o ≠ eqPt q₁ h1 := fun e => B.e_not_mem_ow (by
              have ho_we : B.o ∈ line B.w B.e := e ▸ (heqPt_spec q₁ h1).2
              rw [line_comm]; exact mem_line_right_of_mem ho_we B.w_ne_o)
            have hline : line B.o q₁.1 = line B.o q₂.1 :=
              (line_eq_of_mem (refl_left _ _) (heqPt_spec q₁ h1).1 ho_ne).symm.trans
                (line_eq_of_mem (refl_left _ _) (hr_eq ▸ (heqPt_spec q₂ h2).1) ho_ne)
            exact Subtype.ext ((hPP.existsUnique_inter
              ⟨B.o, q₁.1, fun e => B.o_not_mem_infLine hPP (e ▸ q₁.2.1), rfl⟩
              (B.isLine_infLine hPP)
              (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left _ _))).unique
              ⟨refl_right _ _, q₁.2.1⟩ ⟨hline ▸ refl_right _ _, q₂.2.1⟩)
      · intro M
        by_cases hM : M.1.1 = line B.o v
        · refine ⟨⟨h, refl_left _ _, B.horizInf_ne_vertInf hPP⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          simp only [Ffun, ↓reduceDIte]; exact hM.symm
        · have hne_M_we : M.1.1 ≠ line B.w B.e := fun e =>
            B.horizInf_ne_vertInf hPP ((hPP.existsUnique_inter ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
              (B.isLine_infLine hPP)
              (fun e1 => B.w_not_mem_infLine hPP (e1 ▸ refl_left B.w B.e))).unique
              ⟨(B.horizInf_spec hPP).2, refl_left _ _⟩ ⟨e ▸ M.2.1, refl_right _ _⟩)
          obtain ⟨r, ⟨hrM, hr_we⟩, -⟩ := hPP.existsUnique_inter M.1.2
            ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ hne_M_we
          have hor : B.o ≠ r := fun e => B.e_not_mem_ow (by
            have ho_we : B.o ∈ line B.w B.e := e ▸ hr_we
            rw [line_comm]; exact mem_line_right_of_mem ho_we B.w_ne_o)
          obtain ⟨q, ⟨hq_or, hqL⟩, -⟩ := hPP.existsUnique_inter ⟨B.o, r, hor, rfl⟩
            (B.isLine_infLine hPP) (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left B.o r))
          have hqv : q ≠ v := fun e => hM (by
            have hv_or : v ∈ line B.o r := e ▸ hq_or
            have h1 : line B.o r = line B.o B.w := by
              rw [← B.line_o_vertInf hPP]
              exact (line_eq_of_mem (refl_left B.o r) hv_or (B.vertInf_ne_o hPP).symm).symm
            have hrw : r = B.w := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
              ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
              (fun e1 => B.e_not_mem_ow (e1 ▸ refl_right B.w B.e))).unique
              ⟨h1 ▸ refl_right B.o r, hr_we⟩ ⟨refl_right B.o B.w, refl_left B.w B.e⟩
            have hrv : r ≠ v := fun e1 => B.w_not_mem_infLine hPP (hrw ▸ e1 ▸ refl_right _ _)
            rw [B.line_o_vertInf hPP]
            exact (M.1.2.line_eq M.2.1 hrM hrv.symm).symm.trans
              (line_eq_of_mem (B.vertInf_spec hPP).1 (hrw ▸ refl_right B.o B.w) hrv.symm))
          have hqh : q ≠ h := fun e => M.2.2 (Subtype.ext (by
            have hh_or : h ∈ line B.o r := e ▸ hq_or
            have h1 : line B.o r = line B.o B.u := by
              rw [← B.line_o_horizInf hPP]
              exact (line_eq_of_mem (refl_left B.o r) hh_or (B.horizInf_ne_o hPP).symm).symm
            have hrh : r = h := (hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
              ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩ B.line_ou_ne_line_we).unique
              ⟨h1 ▸ refl_right B.o r, hr_we⟩ (B.horizInf_spec hPP)
            exact (M.1.2.line_eq M.2.1 (show h ∈ M.1.1 from hrh ▸ hrM)
              (B.horizInf_ne_vertInf hPP).symm).symm.trans (by rw [line_comm]; rfl)))
          refine ⟨⟨q, hqL, hqv⟩, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          simp only [Ffun, hqh, ↓reduceDIte]
          have hr_eq : eqPt ⟨q, hqL, hqv⟩ hqh = r := (he_ex ⟨q, hqL, hqv⟩ hqh).unique
            (heqPt_spec ⟨q, hqL, hqv⟩ hqh)
            ⟨(line_eq_of_mem (refl_left B.o r) hq_or
              (fun e => B.o_not_mem_infLine hPP (e ▸ hqL))).symm ▸ refl_right B.o r, hr_we⟩
          rw [hr_eq]
          exact M.1.2.line_eq M.2.1 hrM (fun e => heqPt_ne_v ⟨q, hqL, hqv⟩ hqh (hr_eq ▸ e.symm))
    refine ⟨v, L, refl_right _ _, Equiv.ofBijective Ffun hF_bij, fun q => ?_⟩
    by_cases hqh : q.1 = h
    · change IsPointLineTransitive P q.1 (Ffun q).1.1
      simp only [Ffun, hqh, ↓reduceDIte]; exact hh_tr
    · change IsPointLineTransitive P q.1 (Ffun q).1.1
      simp only [Ffun, hqh, ↓reduceDIte]
      -- Find `Φ ∈ autCentralAxial P h (line o v)` with `Φ e = eqPt q hqh`, then `Φ d = q.1`
      -- and `Φ '' line u e = line v (eqPt q hqh)`!
      let r := eqPt q hqh
      have hr_we : r ∈ line B.w B.e := (heqPt_spec q hqh).2
      have hline_he : line h B.e = line B.w B.e :=
        line_eq_of_mem (B.horizInf_spec hPP).2 (refl_right B.w B.e) (B.e_ne_horizInf hPP).symm
      have hr_not_ov : r ∉ line B.o v := fun h1 => by
        rw [B.line_o_vertInf hPP] at h1
        have hrw : r = B.w := (hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩
          ⟨B.w, B.e, B.e_ne_w.symm, rfl⟩
          (fun e => B.e_not_mem_ow (e ▸ refl_right B.w B.e))).unique
          ⟨h1, hr_we⟩ ⟨refl_right B.o B.w, refl_left B.w B.e⟩
        have hline : line B.o q.1 = line B.o B.w :=
          (line_eq_of_mem (refl_left B.o q.1) (hrw ▸ (heqPt_spec q hqh).1) B.o_ne_w).symm
        exact q.2.2 ((hPP.existsUnique_inter ⟨B.o, B.w, B.o_ne_w, rfl⟩ (B.isLine_infLine hPP)
          (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left B.o B.w))).unique
          ⟨hline ▸ refl_right _ _, q.2.1⟩ ⟨(B.vertInf_spec hPP).1, refl_right _ _⟩)
      have he_not_ov : B.e ∉ line B.o v := by rw [B.line_o_vertInf hPP]; exact B.e_not_mem_ow
      obtain ⟨Φ, hΦ, hΦe⟩ := hh_tr B.e r
        (fun | Or.inl e => B.e_ne_horizInf hPP e | Or.inr e => he_not_ov e)
        (hline_he ▸ hr_we)
        (fun | Or.inl e => heqPt_not_L q
               hqh (by change r ∈ B.infLine hPP; rw [e]; exact refl_left _ _)
             | Or.inr e => hr_not_ov e)
      have hΦd : Φ d = q.1 := by
        have hΦinf : Φ '' B.infLine hPP = B.infLine hPP := by
          unfold ProjectiveBase.infLine; rw [line_comm]; exact hΦ.1 v
        have h1 : Φ d ∈ B.infLine hPP := hΦinf ▸ ⟨d, (B.diagInf_spec hPP).2, rfl⟩
        have h2 : Φ d ∈ line B.o r := by
          have := Φ.mem_line_iff.mpr (B.diagInf_spec hPP).1
          rwa [hΦ.2 (refl_left B.o v), hΦe] at this
        have hor : B.o ≠ r := fun e => hr_not_ov (e ▸ refl_left B.o v)
        have hline_or : line B.o r = line B.o q.1 :=
          line_eq_of_mem (refl_left _ _) (heqPt_spec q hqh).1 hor
        exact (hPP.existsUnique_inter
          ⟨B.o, q.1, fun e => B.o_not_mem_infLine hPP (e ▸ q.2.1), rfl⟩
          (B.isLine_infLine hPP)
          (fun e => B.o_not_mem_infLine hPP (e ▸ refl_left _ _))).unique
          ⟨hline_or ▸ h2, h1⟩ ⟨refl_right _ _, q.2.1⟩
      have hΦue : Φ '' line B.u B.e = line v r := by
        have hline_ue : line B.u B.e = line v B.e :=
          (line_eq_of_mem (B.vertInf_spec hPP).2 (refl_right B.u B.e)
            (fun e => B.e_not_mem_infLine hPP (e ▸ refl_right _ _))).symm
        rw [hline_ue, Φ.image_line, hΦ.2 (refl_right B.o v), hΦe]
      have htr := hd_tr.map_equiv Φ
      rwa [hΦd, hΦue] at htr

/-- Theorem 34.9.14 `(•∘)`. -/
theorem hasLenzBarlottiTypeAtLeast_pointLineEmpty_iff :
    HasLenzBarlottiTypeAtLeast P .pointLineEmpty ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssocPlus := by
  rw [← hasLenzTypeAtLeast_pointLine_iff hPP h4]
  exact ⟨fun ⟨p, L, hpL, htr⟩ => ⟨(p, L), hpL, htr⟩, fun ⟨⟨p, L⟩, hpL, htr⟩ => ⟨p, L, hpL, htr⟩⟩

/-- Theorem 34.9.14 `(••)`. -/
theorem hasLenzBarlottiTypeAtLeast_pointLinePoint_iff :
    HasLenzBarlottiTypeAtLeast P .pointLinePoint ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧ (B.toTernar hPP h4).IsAssoc := by
  constructor
  · rintro ⟨p, q, L, Λ, hpL, hpΛ, hqL, hqΛ, hp_tr, hq_tr⟩
    have hqp : q ≠ p := fun e => hqΛ (e ▸ hpΛ)
    obtain ⟨o, hoΛ, hop⟩ := Λ.2.exists_ne p
    have ho_qp : o ∉ line q p := by
      rw [L.2.line_eq hqL hpL hqp]
      intro hoL
      exact hop ((hPP.existsUnique_inter L.2 Λ.2 (fun e => hqΛ (e ▸ hqL))).unique
        ⟨hoL, hoΛ⟩ ⟨hpL, hpΛ⟩)
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hqp ho_qp
    have hL_eq : B.infLine hPP = L.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact L.2.line_eq hqL hpL hqp
    have hΛ_eq : line B.o (B.vertInf hPP) = Λ.1 := by
      rw [hBo, hBv]; exact Λ.2.line_eq hoΛ hpΛ hop
    exact ⟨B, ((B.ternar_isLinear_isAssoc_tfae hPP h4).out 2 1).mp
      (And.intro (by rwa [hBv, hL_eq]) (by rwa [hBh, hΛ_eq]))⟩
  · rintro ⟨B, hLA⟩
    have h2 := ((B.ternar_isLinear_isAssoc_tfae hPP h4).out 1 2).mp hLA
    have hne : line B.o B.u ≠ line B.o B.w := fun h =>
      B.isTriangle.not_mem_line_bc (h ▸ refl_right B.o B.u)
    refine ⟨B.vertInf hPP, B.horizInf hPP,
      ⟨B.infLine hPP, B.isLine_infLine hPP⟩,
      ⟨line B.o (B.vertInf hPP), ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩⟩,
      refl_right _ _, refl_right _ _, refl_left _ _, ?_, h2.1, h2.2⟩
    dsimp only; rw [B.line_o_vertInf hPP]; intro hh
    exact B.horizInf_ne_o hPP ((hPP.existsUnique_inter ⟨B.o, B.u, B.o_ne_u, rfl⟩
      ⟨B.o, B.w, B.o_ne_w, rfl⟩ hne).unique
      ⟨(B.horizInf_spec hPP).1, hh⟩ ⟨refl_left B.o B.u, refl_left B.o B.w⟩)

/-- Theorem 34.9.14 `(-∘)`. -/
theorem hasLenzBarlottiTypeAtLeast_lineEmpty_iff :
    HasLenzBarlottiTypeAtLeast P .lineEmpty ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssocPlus := by
  have h := hasLenzTypeAtLeast_line_iff hPP h4
  rw [← h]
  constructor
  · rintro ⟨L, hL⟩; exact ⟨L, fun x hx => ⟨hx.2 ▸ hx.1, hL hx⟩⟩
  · rintro ⟨L, hL⟩; exact ⟨L, fun x hx => (hL hx).2⟩

/-- Theorem 34.9.14 `(-‖)`. -/
theorem hasLenzBarlottiTypeAtLeast_lineParallel_iff :
    HasLenzBarlottiTypeAtLeast P .lineParallel ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsRightDistrib ∧ (B.toTernar hPP h4).IsAssoc := by
  constructor
  · rintro ⟨L, p, q, hpL, hqL, hpq, hsub⟩
    obtain ⟨B, hBv, hBh⟩ := exists_projectiveBase_of_ne hPP h4 hpq.symm
    have hvh : IsPointPointTransitive P (B.vertInf hPP) (B.horizInf hPP) := fun M hM hhM =>
      @hsub (B.vertInf hPP, ⟨M, hM⟩) (Or.inr (Or.inr ⟨hBv, hBh ▸ hhM⟩))
    exact ⟨B, ((B.ternar_isLinear_isRightDistrib_isAssoc_tfae hPP h4).out 2 1).mp hvh⟩
  · rintro ⟨B, hRA⟩
    have hvh := ((B.ternar_isLinear_isRightDistrib_isAssoc_tfae hPP h4).out 1 2).mp hRA
    have hhv := ((B.ternar_isLinear_isRightDistrib_isAssoc_tfae hPP h4).out 1 3).mp hRA
    have hLL := ((B.ternar_isLinear_isRightDistrib_isAssocPlus_tfae hPP h4).out 1 2).mp
      (And.intro hRA.1 (And.intro hRA.2.1 hRA.2.2.1))
    refine ⟨⟨B.infLine hPP, B.isLine_infLine hPP⟩, B.horizInf hPP, B.vertInf hPP,
      refl_left _ _, refl_right _ _, B.horizInf_ne_vertInf hPP, ?_⟩
    rintro ⟨x, M⟩ (⟨hx, rfl⟩ | ⟨rfl, hvM⟩ | ⟨rfl, hhM⟩)
    · exact hLL x hx
    · exact hhv M.1 M.2 hvM
    · exact hvh M.1 M.2 hhM

/-- Theorem 34.9.14 `(|∘)`. -/
theorem hasLenzBarlottiTypeAtLeast_pointEmpty_iff :
    HasLenzBarlottiTypeAtLeast P .pointEmpty ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssocPlus := by
  have h := hasLenzTypeAtLeast_point_iff hPP h4
  rw [← h]
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, fun x hx => ⟨hx.1.symm ▸ hx.2, hp hx⟩⟩
  · rintro ⟨p, hp⟩; exact ⟨p, fun x hx => (hp hx).2⟩

/-- Theorem 34.9.14 `(|=)`. -/
theorem hasLenzBarlottiTypeAtLeast_pointEq_iff :
    HasLenzBarlottiTypeAtLeast P .pointEq ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsLeftDistrib ∧ (B.toTernar hPP h4).IsAssoc := by
  constructor
  · rintro ⟨p, L, Λ, hpL, hpΛ, hLΛ, hsub⟩
    obtain ⟨o, hoL, hop⟩ := L.2.exists_ne p
    obtain ⟨h, hhΛ, hhp⟩ := Λ.2.exists_ne p
    have ho_hp : o ∉ line h p := by
      rw [Λ.2.line_eq hhΛ hpΛ hhp]
      intro hoΛ
      exact hop ((hPP.existsUnique_inter L.2 Λ.2 (fun e => hLΛ (Subtype.ext e))).unique
        ⟨hoL, hoΛ⟩ ⟨hpL, hpΛ⟩)
    obtain ⟨B, hBo, hBh, hBv⟩ := exists_projectiveBase_of_triangle hPP h4 hhp ho_hp
    have hL_eq : line B.o (B.vertInf hPP) = L.1 := by
      rw [hBo, hBv]; exact L.2.line_eq hoL hpL hop
    have hΛ_eq : B.infLine hPP = Λ.1 := by
      unfold ProjectiveBase.infLine; rw [hBh, hBv]; exact Λ.2.line_eq hhΛ hpΛ hhp
    have hLL : IsLineLineTransitive P (line B.o (B.vertInf hPP)) (B.infLine hPP) := fun x hx => by
      rw [hΛ_eq]
      exact @hsub (x, Λ) (Or.inr (Or.inl ⟨hL_eq ▸ hx, rfl⟩))
    exact ⟨B, ((B.ternar_isLinear_isLeftDistrib_isAssoc_tfae hPP h4).out 2 1).mp hLL⟩
  · rintro ⟨B, hLA⟩
    have h1 := ((B.ternar_isLinear_isLeftDistrib_isAssoc_tfae hPP h4).out 1 2).mp hLA
    have h2 := ((B.ternar_isLinear_isLeftDistrib_isAssoc_tfae hPP h4).out 1 3).mp hLA
    have hpp := ((B.ternar_isLinear_isLeftDistrib_isAssocPlus_tfae hPP h4).out 1 2).mp
      (And.intro hLA.1 (And.intro hLA.2.1 hLA.2.2.1))
    refine ⟨B.vertInf hPP,
      ⟨line B.o (B.vertInf hPP), ⟨B.o, B.vertInf hPP, (B.vertInf_ne_o hPP).symm, rfl⟩⟩,
      ⟨B.infLine hPP, B.isLine_infLine hPP⟩, refl_right _ _, refl_right _ _,
      fun e => B.o_not_mem_infLine hPP
        ((show line B.o (B.vertInf hPP) = B.infLine hPP from congrArg Subtype.val e) ▸
          refl_left _ _), ?_⟩
    rintro ⟨x, M⟩ (⟨rfl, hvM⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩)
    · exact hpp M.1 M.2 hvM
    · exact h1 x hx
    · exact h2 x hx

/-- Theorem 34.9.14 `(+∘)`. -/
theorem hasLenzBarlottiTypeAtLeast_plusEmpty_iff :
    HasLenzBarlottiTypeAtLeast P .plusEmpty ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus := by
  have h := hasLenzTypeAtLeast_pointAndLine_iff hPP h4
  rw [← h]
  constructor
  · rintro ⟨p, L, hpL, hsub⟩
    exact ⟨p, L, hpL, fun x hx => ⟨by rcases hx with ⟨h1, rfl⟩ | ⟨rfl, h2⟩ <;> assumption, hsub hx⟩⟩
  · rintro ⟨p, L, hpL, hsub⟩
    exact ⟨p, L, hpL, fun x hx => (hsub hx).2⟩

/-- Theorem 34.9.14 `(□∘)`. -/
theorem hasLenzBarlottiTypeAtLeast_fullEmpty_iff :
    HasLenzBarlottiTypeAtLeast P .fullEmpty ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssocPlus ∧
        (B.toTernar hPP h4).IsAltDot := by
  have h := hasLenzTypeAtLeast_full_iff hPP h4
  rw [← h]
  constructor
  · intro hsub
    ext ⟨p, L⟩; simp only [mem_lenzFigure_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => h.1, fun hpL => ⟨hpL, @hsub (p, L) hpL⟩⟩
  · intro heq x hx
    have h1 : x ∈ lenzFigure P := by rw [heq]; exact hx
    exact h1.2

/-- Theorem 34.9.14 `(□■)`. -/
theorem hasLenzBarlottiTypeAtLeast_fullFull_iff :
    HasLenzBarlottiTypeAtLeast P .fullFull ↔
      ∃ B : ProjectiveBase P, (B.toTernar hPP h4).IsLinear ∧
        (B.toTernar hPP h4).IsDistrib ∧ (B.toTernar hPP h4).IsAssoc := by
  constructor
  · intro hfull
    obtain ⟨B⟩ := exists_projectiveBase hPP h4
    have htr : ∀ (p : P) (L : DualPlane P), IsPointLineTransitive P p L.1 := fun p L => by
      have : (p, L) ∈ lenzBarlottiFigure P := hfull.symm ▸ Set.mem_univ _
      exact this
    exact ⟨B, ((B.ternar_isCorps_tfae hPP h4).out 2 1).mp
      (And.intro (htr B.o ⟨B.infLine hPP, B.isLine_infLine hPP⟩)
        (And.intro (htr (B.horizInf hPP) ⟨B.infLine hPP, B.isLine_infLine hPP⟩)
          (htr (B.vertInf hPP) ⟨B.infLine hPP, B.isLine_infLine hPP⟩)))⟩
  · rintro ⟨B, hC⟩
    have hDes : IsDesarguesian P := ((B.ternar_isCorps_tfae hPP h4).out 1 3).mp hC
    ext ⟨p, L⟩
    simp only [mem_lenzBarlottiFigure_iff, Set.mem_univ, iff_true]
    by_cases hpL : p ∈ L.1
    · obtain ⟨q, hqL, hqp⟩ := L.2.exists_ne p
      obtain ⟨B', hB'v, hB'h⟩ := exists_projectiveBase_of_ne hPP h4 hqp.symm
      have hinf : B'.infLine hPP = L.1 := by
        unfold ProjectiveBase.infLine; rw [hB'h, hB'v]; exact L.2.line_eq hqL hpL hqp
      have h2 := ((B'.ternar_isCorps_tfae hPP h4).out 3 2).mp hDes
      rw [← hB'v, ← hinf]; exact h2.2.2
    · obtain ⟨h, hhL, v, hvL, hhv⟩ := L.2.exists_two_ne
      have hp_hv : p ∉ line h v := by rwa [L.2.line_eq hhL hvL hhv]
      obtain ⟨B', hB'o, hB'h, hB'v⟩ := exists_projectiveBase_of_triangle hPP h4 hhv hp_hv
      have hinf : B'.infLine hPP = L.1 := by
        unfold ProjectiveBase.infLine; rw [hB'h, hB'v]; exact L.2.line_eq hhL hvL hhv
      have h2 := ((B'.ternar_isCorps_tfae hPP h4).out 3 2).mp hDes
      rw [← hB'o, ← hinf]; exact h2.1

end Theorem_34_9_14

section Corollary_34_9_15

variable {P : Type u} [Liner P]

/-- Corollary 34.9.15: A projective plane `P` is Desarguesian if and only if its dual
projective plane `DualPlane P` is Desarguesian. -/
theorem isDesarguesian_iff_dual_isDesarguesian (hPP : IsProjectivePlane P) :
    letI := dualLiner hPP
    IsDesarguesian P ↔ IsDesarguesian (DualPlane P) := by
  let := dualLiner hPP
  have hPP' := dualLiner_isProjectivePlane hPP
  by_cases h4 : IsLong P 4
  · have h4' := dualLiner_isLong hPP h4
    have hP_iff : IsDesarguesian P ↔ lenzBarlottiFigure P = Set.univ := by
      constructor
      · intro hDes
        obtain ⟨B⟩ := exists_projectiveBase hPP h4
        have hC := ((B.ternar_isCorps_tfae hPP h4).out 3 1).mp hDes
        exact (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mpr ⟨B, hC⟩
      · intro hfull
        obtain ⟨B, hC⟩ := (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP h4).mp hfull
        exact ((B.ternar_isCorps_tfae hPP h4).out 1 3).mp hC
    have hP'_iff : IsDesarguesian (DualPlane P) ↔ lenzBarlottiFigure (DualPlane P) = Set.univ := by
      constructor
      · intro hDes
        obtain ⟨B⟩ := exists_projectiveBase hPP' h4'
        have hC := ((B.ternar_isCorps_tfae hPP' h4').out 3 1).mp hDes
        exact (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP' h4').mpr ⟨B, hC⟩
      · intro hfull
        obtain ⟨B, hC⟩ := (hasLenzBarlottiTypeAtLeast_fullFull_iff hPP' h4').mp hfull
        exact ((B.ternar_isCorps_tfae hPP' h4').out 1 3).mp hC
    rw [hP_iff, hP'_iff]
    constructor
    · intro hfull
      ext ⟨L, S⟩
      simp only [mem_lenzBarlottiFigure_iff, Set.mem_univ, iff_true]
      obtain ⟨p, hp⟩ := (dualLiner_isLine_iff hPP S.1).mp S.2
      rw [hp]
      have h1 : (p, L) ∈ lenzBarlottiFigure P := hfull.symm ▸ Set.mem_univ _
      exact (isPointLineTransitive_iff_dual hPP L.2).mp h1
    · intro hfull
      ext ⟨p, L⟩
      simp only [mem_lenzBarlottiFigure_iff, Set.mem_univ, iff_true]
      have h1 : (L, ⟨dualPencil p, dualLiner_isLine_dualPencil hPP p⟩) ∈
          lenzBarlottiFigure (DualPlane P) := hfull.symm ▸ Set.mem_univ _
      exact (isPointLineTransitive_iff_dual hPP L.2).mpr h1
  · have h4' : ¬ IsLong (DualPlane P) 4 := fun h => h4 (by
      let := dualLiner hPP'
      have h4'' := dualLiner_isLong hPP' h
      intro S hS
      have e := doubleDualEquiv hPP
      have hS' : IsLine (e '' S) := (e.isLine_image_iff S).mpr hS
      have hcard := h4'' _ hS'
      rwa [Cardinal.mk_image_eq e.injective] at hcard)
    exact ⟨fun _ => isDesarguesian_of_not_isLong_four hPP' h4',
      fun _ => isDesarguesian_of_not_isLong_four hPP h4⟩

end Corollary_34_9_15

end Liner
