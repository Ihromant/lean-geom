import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import LeanGeom.Papers.DiffFamily.BaseBlock
import LeanGeom.Papers.DiffFamily.Minimality
import LeanGeom.Papers.DiffFamily.AbelianSearch

/-!
# Non-Abelian Search Pruning Optimizations

Formalization of the stabilized-block construction and clique-pruning invariants used in
the non-Abelian difference family solver (`BibdNonAbelianCliqueTest`).

## Main theorems
- `DiffFamily.NonAbelian.isBaseBlock_and_stabilizer_eq_of_card_diffSet`: converse of
  `|ΔB| * |G_B| = |B| * (|B| - 1)` for `H`-left-invariant blocks (`getStabilizedAlt`).
- `DiffFamily.NonAbelian.IsBaseBlock.sub_coset_union`: any `H`-invariant subset `B' ⊆ B`
  with `|B'| ≥ 2` of a base block `B` with stabilizer `H` is itself a base block with
  stabilizer `H` and `|ΔB'| * |H| = |B'| * (|B'| - 1)` (justifying incremental pruning
  in `findStab`).
- `DiffFamily.NonAbelian.clique_fast_reject`: if `π` maps some element of `C` below
  `min C`, then `π(C) <_{lex} C` (`cliqueStabilizer` fast-reject).
- `DiffFamily.NonAbelian.clique_fstStab_minimal`: if `π` fixes `c₀ = min C` and lowers
  `c₁ = min (C \ {c₀})`, then `π(C) <_{lex} C` (depth-2 `fstStab` pruning).
- `DiffFamily.NonAbelian.dfsCliques_involution_bound`: if a clique `C ⊆ avail` covers an
  involution via `coversInv`, then `min C ≤ max (avail ∩ coversInv)` (`maxI` pruning).
-/

namespace DiffFamily.NonAbelian

section StabilizedBlocks

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Converse of `|ΔB| * |G_B| = |B| * (|B| - 1)` for `getStabilizedAlt`:
if `B` is nonempty, left-invariant under a subgroup `H`, and satisfies
`|ΔB| * |H| = |B| * (|B| - 1)`, then `B` is a base block with `G_B = H`. -/
theorem isBaseBlock_and_stabilizer_eq_of_card_diffSet
    {H : Subgroup G} [DecidablePred (· ∈ H)] {B : Finset G}
    (hBne : B.Nonempty)
    (hH : ∀ h ∈ H, leftTrans h B = B)
    (hcard : (diffSet B).card * Fintype.card H = B.card * (B.card - 1)) :
    IsBaseBlock B ∧ stabilizer B = H := by
  let Hfin : Finset G := Finset.univ.filter (· ∈ H)
  have hHfin_card : Hfin.card = Fintype.card H := by
    rw [Fintype.card_subtype]
  have hfib_ge : ∀ d ∈ diffSet B,
      Fintype.card H ≤ (B.offDiag.filter (fun p => p.1⁻¹ * p.2 = d)).card := by
    intro d hd
    rcases mem_diffSet.mp hd with ⟨a, ha, c, hc, hac, rfl⟩
    have hsub : Hfin.image (fun h => (h * a, h * c)) ⊆
        B.offDiag.filter (fun p => p.1⁻¹ * p.2 = a⁻¹ * c) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
      have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
      have hha : h * a ∈ B := by
        rw [← hH h hhH, mem_leftTrans, inv_mul_cancel_left]
        exact ha
      have hhc : h * c ∈ B := by
        rw [← hH h hhH, mem_leftTrans, inv_mul_cancel_left]
        exact hc
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨hha, hhc, fun heq => hac (mul_left_cancel heq)⟩, by group⟩
    rw [← hHfin_card, ← Finset.card_image_of_injective (f := fun h => (h * a, h * c)) Hfin
      (fun h₁ h₂ heq => mul_right_cancel (congrArg Prod.fst heq))]
    exact Finset.card_le_card hsub
  have hsum_eq : ∑ d ∈ diffSet B, Fintype.card H =
      ∑ d ∈ diffSet B, (B.offDiag.filter (fun p => p.1⁻¹ * p.2 = d)).card := by
    rw [Finset.sum_const, smul_eq_mul, hcard]
    have hoff : B.offDiag.card = B.card * (B.card - 1) := by
      rw [Finset.offDiag_card]
      cases h : B.card with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
    rw [← hoff]
    exact Finset.card_eq_sum_card_fiberwise (fun p hp => Finset.mem_image_of_mem _ hp)
  have hfib_eq : ∀ d ∈ diffSet B,
      (B.offDiag.filter (fun p => p.1⁻¹ * p.2 = d)).card = Fintype.card H := by
    intro d hd
    exact ((Finset.sum_eq_sum_iff_of_le hfib_ge).mp hsum_eq d hd).symm
  have hmem_H : ∀ g : G, 1 < (B ∩ leftTrans g B).card → g ∈ H := by
    intro g hgt
    rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_inter, mem_leftTrans] at hx hy
    set d := x⁻¹ * y
    have hd : d ∈ diffSet B := mem_diffSet.mpr ⟨x, hx.1, y, hy.1, hxy, rfl⟩
    have hsub : Hfin.image (fun h => (h * (g⁻¹ * x), h * (g⁻¹ * y))) ⊆
        B.offDiag.filter (fun p => p.1⁻¹ * p.2 = d) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨h, hh, rfl⟩
      have hhH : h ∈ H := (Finset.mem_filter.mp hh).2
      have h1 : h * (g⁻¹ * x) ∈ B := by
        rw [← hH h hhH, mem_leftTrans, inv_mul_cancel_left]
        exact hx.2
      have h2 : h * (g⁻¹ * y) ∈ B := by
        rw [← hH h hhH, mem_leftTrans, inv_mul_cancel_left]
        exact hy.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
        ⟨h1, h2, fun heq => hxy (mul_left_cancel (mul_left_cancel heq))⟩, ?_⟩
      change (h * (g⁻¹ * x))⁻¹ * (h * (g⁻¹ * y)) = x⁻¹ * y
      group
    have heq_fib : Hfin.image (fun h => (h * (g⁻¹ * x), h * (g⁻¹ * y))) =
        B.offDiag.filter (fun p => p.1⁻¹ * p.2 = d) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hfib_eq d hd, ← hHfin_card,
        Finset.card_image_of_injective Hfin
          (fun h₁ h₂ heq => mul_right_cancel (congrArg Prod.fst heq))]
    have hxy_mem : (x, y) ∈ B.offDiag.filter (fun p => p.1⁻¹ * p.2 = d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hx.1, hy.1, hxy⟩, rfl⟩
    rw [← heq_fib, Finset.mem_image] at hxy_mem
    rcases hxy_mem with ⟨h, hh, heq⟩
    have hgx : h * (g⁻¹ * x) = x := congrArg Prod.fst heq
    have hgh : h = g := by
      have : h * g⁻¹ = 1 := mul_right_cancel (by simpa [mul_assoc] using hgx)
      exact eq_of_mul_inv_eq_one this
    exact hgh ▸ (Finset.mem_filter.mp hh).2
  refine ⟨⟨hBne, fun g hgt => (hH g (hmem_H g hgt)).symm⟩, ?_⟩
  ext g
  simp only [mem_stabilizer]
  constructor
  · intro hg
    by_cases h1 : B.card ≤ 1
    · rcases hBne with ⟨b, hb⟩
      have hgb : g * b ∈ B := by
        rw [← hg, mem_leftTrans, inv_mul_cancel_left]
        exact hb
      have heq : g * b = b := by
        by_contra hne
        have : 1 < B.card := Finset.one_lt_card.mpr ⟨g * b, hgb, b, hb, hne⟩
        omega
      rw [mul_eq_right.mp heq]
      exact H.one_mem
    · have hgt : 1 < (B ∩ leftTrans g B).card := by
        rw [hg, Finset.inter_self]
        omega
      exact hmem_H g hgt
  · exact hH g

/-- Incremental coset-union pruning (`findStab` in `getStabilizedAlt`):
if `B` is a base block and `B' ⊆ B` has `|B'| ≥ 2` and is left-invariant under `G_B`,
then `B'` is itself a base block with `G_{B'} = G_B` and
`|ΔB'| * |G_B| = |B'| * (|B'| - 1)`. -/
theorem IsBaseBlock.sub_coset_union {B B' : Finset G}
    (hB : IsBaseBlock B)
    (hsub : B' ⊆ B)
    (hcard : 2 ≤ B'.card)
    (hinv : ∀ h ∈ stabilizer B, leftTrans h B' = B') :
    IsBaseBlock B' ∧ stabilizer B' = stabilizer B ∧
      (diffSet B').card * Fintype.card (stabilizer B) = B'.card * (B'.card - 1) := by
  have hB'ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hmem_stab : ∀ g : G, 1 < (B' ∩ leftTrans g B').card → g ∈ stabilizer B := by
    intro g hgt
    have hsub_inter : B' ∩ leftTrans g B' ⊆ B ∩ leftTrans g B := by
      intro x hx
      rw [Finset.mem_inter, mem_leftTrans] at hx ⊢
      exact ⟨hsub hx.1, hsub hx.2⟩
    exact (hB.2 g (lt_of_lt_of_le hgt (Finset.card_le_card hsub_inter))).symm
  have hB' : IsBaseBlock B' := ⟨hB'ne, fun g hgt => (hinv g (hmem_stab g hgt)).symm⟩
  have hstab_eq : stabilizer B' = stabilizer B := by
    ext g
    simp only [mem_stabilizer]
    constructor
    · intro hg
      have hgt : 1 < (B' ∩ leftTrans g B').card := by
        rw [hg, Finset.inter_self]
        omega
      exact hmem_stab g hgt
    · exact hinv g
  refine ⟨hB', hstab_eq, ?_⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun g => (SetLike.ext_iff.mp hstab_eq g).symm)]
  exact hB'.card_diffSet_mul_card_stabilizer

end StabilizedBlocks

section CliquePruning

variable {α : Type*} [LinearOrder α] [DecidableEq α]

/-- `cliqueStabilizer` fast-reject: if a permutation `π` maps some element of a nonempty
clique `C` strictly below `min C`, then `π(C) <_{lex} C`. -/
theorem clique_fast_reject {C : Finset α} (hC : C.Nonempty) (π : α ≃ α)
    {x : α} (hx : x ∈ C) (hlt : π x < C.min' hC) :
    finsetLexLt (C.image π) C := by
  have himg : (C.image π).Nonempty := hC.image π
  let z := (C.image π).min' himg
  have hzImg : z ∈ C.image π := Finset.min'_mem _ himg
  have hzLt : z < C.min' hC :=
    lt_of_le_of_lt (Finset.min'_le _ (π x) (Finset.mem_image_of_mem π hx)) hlt
  have hzNotC : z ∉ C := fun hzC => not_le_of_gt hzLt (Finset.min'_le C z hzC)
  refine ⟨z, hzImg, hzNotC, fun y hyz => ?_⟩
  constructor
  · intro hyImg
    exact absurd hyz (not_lt_of_ge (Finset.min'_le _ y hyImg))
  · intro hyC
    exact absurd (lt_trans hyz hzLt) (not_lt_of_ge (Finset.min'_le C y hyC))

/-- Depth-2 `fstStab` orbit pruning: if `c₀` and `c₁` are the two smallest elements of `C`
(`c₀ < c₁`), and `π` fixes `c₀` while mapping `c₁` strictly below `c₁`, then
`π(C) <_{lex} C`. -/
theorem clique_fstStab_minimal {C : Finset α} {c0 c1 : α}
    (hc0 : c0 ∈ C) (hc1 : c1 ∈ C) (h01 : c0 < c1)
    (hmin : ∀ x ∈ C, x ≠ c0 → c1 ≤ x)
    (π : α ≃ α) (hfix : π c0 = c0) (hlt : π c1 < c1) :
    finsetLexLt (C.image π) C := by
  let P : Finset α := {c0, c1}
  let Q : Finset α := P.image π
  have hPB : P ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact hc0
    · rw [Finset.mem_singleton.mp hx1]; exact hc1
  have hQC : Q ⊆ C.image π := Finset.image_subset_image hPB
  have hcard : Q.card = P.card := Finset.card_image_of_injective P π.injective
  have hpref : ∀ p ∈ P, ∀ b ∈ C \ P, p < b := by
    intro p hp b hb
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have hbge : c1 ≤ b := hmin b hb.1 hb.2.1
    have hblt : c1 < b := lt_of_le_of_ne hbge (Ne.symm hb.2.2)
    rcases Finset.mem_insert.mp hp with rfl | hp1
    · exact lt_trans h01 hblt
    · rw [Finset.mem_singleton.mp hp1]; exact hblt
  have hne : π c1 ≠ c0 := fun h => ne_of_gt h01 (π.injective (h.trans hfix.symm))
  have hQltP : finsetLexLt Q P := by
    refine ⟨π c1, Finset.mem_image_of_mem π (by simp [P]), ?_, fun y hy => ?_⟩
    · simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne, ne_of_lt hlt⟩
    · constructor
      · intro hyQ
        rcases Finset.mem_image.mp hyQ with ⟨a, ha, rfl⟩
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        rcases ha with rfl | rfl
        · exact Or.inl hfix
        · exact absurd hy (lt_irrefl _)
      · intro hyP
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hyP
        rcases hyP with rfl | rfl
        · rw [← hfix]
          exact Finset.mem_image_of_mem π (by simp [P])
        · exact absurd (lt_trans hy hlt) (lt_irrefl _)
  exact DiffFamily.Abelian.finsetLexLt_of_prefix hPB hQC hcard hpref hQltP

/-- Involution-coverage `maxI` pruning in `dfsCliques`:
if a nonempty clique `C ⊆ avail` contains some vertex in `coversInv`, then
`min C ≤ max (avail ∩ coversInv)`. -/
theorem dfsCliques_involution_bound {C avail coversInv : Finset α}
    (hC : C.Nonempty) (hsub : C ⊆ avail)
    {j : α} (hjC : j ∈ C) (hjCov : j ∈ coversInv) :
    C.min' hC ≤ (avail ∩ coversInv).max' ⟨j, Finset.mem_inter.mpr ⟨hsub hjC, hjCov⟩⟩ := by
  exact le_trans (Finset.min'_le C j hjC)
    (Finset.le_max' (avail ∩ coversInv) j (Finset.mem_inter.mpr ⟨hsub hjC, hjCov⟩))

end CliquePruning

end DiffFamily.NonAbelian
