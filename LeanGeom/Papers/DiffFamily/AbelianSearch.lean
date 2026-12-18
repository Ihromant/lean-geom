import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Group
import LeanGeom.Papers.DiffFamily.BaseBlock
import LeanGeom.Papers.DiffFamily.Completeness
import LeanGeom.Papers.DiffFamily.Minimality
import LeanGeom.Papers.DiffFamily.Search

/-!
# Abelian Search Pruning Optimizations

Formalization of the symmetry-breaking and pruning invariants used in the commutative
difference family backtracking solver (`BibdAbelianFinderTest`).

## Main definitions
- `DiffFamily.Abelian.abelianMirror`: mirror `b₁ * B⁻¹` of a block fixing `{1, b₁}`.
- `DiffFamily.Abelian.mirrorMask`: forbidden set `{y ∈ G | b₁ < b₁ * y⁻¹ < el}`.

## Main theorems
- `DiffFamily.Abelian.exists_leftTrans_min_unused`: any block covering `m = min (G \ Δ)`
  has a left-translate containing `{1, m}` with all non-identity elements `≥ m`.
- `DiffFamily.Abelian.diffSet_abelianMirror`: `Δ(b₁ * B⁻¹) = ΔB`.
- `DiffFamily.Abelian.abelian_mirror_ne`: in a full block, `b₂ ≠ b₁ * b₂⁻¹`.
- `DiffFamily.Abelian.not_mem_mirrorMask_of_lexLe`: lex-minimality between `B` and
  `abelianMirror b₁ B` forbids every element of `mirrorMask b₁ b₂`.
- `DiffFamily.Abelian.abelian_lookahead_bound`: survivor count lower bound justifying
  `lacksSurvivors` and `lacksSurvivorsMirror`.
-/

namespace DiffFamily.Abelian

section MinUnused

variable {G : Type*} [Group G] [LinearOrder G] [DecidableEq G]

/-- Least-unused-element forcing: if `m = min (G \ Δ)` lies in `ΔB` and `ΔB` is disjoint
from `Δ`, then `B` has a left-translate `B'` with `1 ∈ B'`, `m ∈ B'`, and every
`x ∈ B' \ {1}` satisfying `m ≤ x`. -/
theorem exists_leftTrans_min_unused {Δ B : Finset G} {m : G}
    (hmMin : ∀ x : G, x ∉ Δ → m ≤ x)
    (hdisj : Disjoint (diffSet B) Δ)
    (hmDiff : m ∈ diffSet B) :
    ∃ g : G, (1 : G) ∈ leftTrans g B ∧ m ∈ leftTrans g B ∧
      ∀ x ∈ leftTrans g B, x ≠ 1 → m ≤ x := by
  rcases mem_diffSet.mp hmDiff with ⟨a, ha, c, hc, _, hac⟩
  refine ⟨a⁻¹, ?_, ?_, ?_⟩
  · rw [mem_leftTrans, inv_inv, mul_one]
    exact ha
  · rw [mem_leftTrans, inv_inv, ← hac, mul_inv_cancel_left]
    exact hc
  · intro x hx hx1
    have hxDiff : x ∈ diffSet B := by
      rw [← diffSet_leftTrans a⁻¹ B]
      refine mem_diffSet.mpr ⟨1, ?_, x, hx, hx1.symm, by simp⟩
      rw [mem_leftTrans, inv_inv, mul_one]
      exact ha
    exact hmMin x (Finset.disjoint_left.mp hdisj hxDiff)

end MinUnused

section MirrorMask

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Abelian mirror `b₁ * B⁻¹` of a block `B`, which preserves `{1, b₁}` and `ΔB`. -/
def abelianMirror (b1 : G) (B : Finset G) : Finset G :=
  leftTrans b1 (invSet B)

@[simp]
lemma mem_abelianMirror {b1 x : G} {B : Finset G} :
    x ∈ abelianMirror b1 B ↔ b1 * x⁻¹ ∈ B := by
  rw [abelianMirror, mem_leftTrans, mem_invSet]
  have h : (b1⁻¹ * x)⁻¹ = b1 * x⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_comm]
  rw [h]

theorem diffSet_abelianMirror (b1 : G) (B : Finset G) :
    diffSet (abelianMirror b1 B) = diffSet B := by
  rw [abelianMirror, diffSet_leftTrans, diffSet_invSet]

theorem abelianMirror_invol (b1 : G) (B : Finset G) :
    abelianMirror b1 (abelianMirror b1 B) = B := by
  ext x
  simp only [mem_abelianMirror, mul_inv_rev, inv_inv]
  have h : b1 * (x * b1⁻¹) = x := by
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  rw [h]

lemma one_mem_abelianMirror {b1 : G} {B : Finset G} (hb1 : b1 ∈ B) :
    (1 : G) ∈ abelianMirror b1 B := by
  rw [mem_abelianMirror, inv_one, mul_one]
  exact hb1

lemma b1_mem_abelianMirror {b1 : G} {B : Finset G} (h1 : (1 : G) ∈ B) :
    b1 ∈ abelianMirror b1 B := by
  rw [mem_abelianMirror, mul_inv_cancel]
  exact h1

/-- In a full base block `B` containing `1, b₁, b₂` (with `b₂ ∉ {1, b₁}`),
`b₂` cannot equal its mirror image `b₁ * b₂⁻¹`. -/
theorem abelian_mirror_ne {B : Finset G}
    (hB : IsBaseBlock B) (hfull : IsFull B)
    {b1 b2 : G} (h1 : (1 : G) ∈ B) (hb1 : b1 ∈ B) (hb2 : b2 ∈ B)
    (h12 : (1 : G) ≠ b2) :
    b2 ≠ b1 * b2⁻¹ := by
  intro heq
  have hdiff : (1 : G)⁻¹ * b2 = b2⁻¹ * b1 := by
    calc (1 : G)⁻¹ * b2 = b2 := by rw [inv_one, one_mul]
      _ = b1 * b2⁻¹ := heq
      _ = b2⁻¹ * b1 := mul_comm b1 b2⁻¹
  have ⟨h1eq, _⟩ := full_baseBlock_diff_inj hB hfull h1 hb2 hb2 hb1 h12 hdiff
  exact h12 h1eq

variable [LinearOrder G] [Fintype G]

/-- Forbidden mirror mask `mirrorMask b₁ el = {y ∈ G | b₁ < b₁ * y⁻¹ < el}`
matching `BibdAbelianFinderTest.buildMirrorMask`. -/
def mirrorMask (b1 el : G) : Finset G :=
  Finset.univ.filter (fun y => b1 < b1 * y⁻¹ ∧ b1 * y⁻¹ < el)

omit [DecidableEq G] in
@[simp]
lemma mem_mirrorMask {b1 el y : G} :
    y ∈ mirrorMask b1 el ↔ b1 < b1 * y⁻¹ ∧ b1 * y⁻¹ < el := by
  simp only [mirrorMask, Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `B` has smallest elements `1 < b₁ < b₂` and is lex-smaller than or equal to
`abelianMirror b₁ B`, then no element of `B` lies in `mirrorMask b₁ b₂`. -/
theorem not_mem_mirrorMask_of_lexLe {B : Finset G} {b1 b2 : G}
    (h1 : (1 : G) ∈ B) (hb1 : b1 ∈ B) (h1lt : (1 : G) < b1)
    (hb2min : ∀ x ∈ B, x ≠ 1 → x ≠ b1 → b2 ≤ x)
    (hlex : finsetLexLe B (abelianMirror b1 B)) :
    ∀ y ∈ B, y ∉ mirrorMask b1 b2 := by
  intro y hyB hyMask
  rw [mem_mirrorMask] at hyMask
  set z := b1 * y⁻¹
  have hzMir : z ∈ abelianMirror b1 B := by
    rw [mem_abelianMirror]
    have h : b1 * z⁻¹ = y := by
      simp only [z, mul_inv_rev, inv_inv]
      rw [mul_left_comm, mul_inv_cancel, mul_one]
    rwa [h]
  have hzNotB : z ∉ B := by
    intro hzB
    have hz1 : z ≠ 1 := ne_of_gt (lt_trans h1lt hyMask.1)
    have hzb1 : z ≠ b1 := ne_of_gt hyMask.1
    exact not_le_of_gt hyMask.2 (hb2min z hzB hz1 hzb1)
  rcases hlex with heq | ⟨x, hxB, hxNotMir, hlt⟩
  · exact hzNotB (heq ▸ hzMir)
  · have hx1 : x ≠ 1 := fun h => hxNotMir (h ▸ one_mem_abelianMirror hb1)
    have hxb1 : x ≠ b1 := fun h => hxNotMir (h ▸ b1_mem_abelianMirror h1)
    have hzx : z < x := lt_of_lt_of_le hyMask.2 (hb2min x hxB hx1 hxb1)
    exact hzNotB ((hlt z hzx).mpr hzMir)

end MirrorMask

section Lookahead

variable {G : Type*} [Group G] [LinearOrder G] [DecidableEq G]

/-- Lookahead survivor bound justifying `lacksSurvivors` (with `mask = ∅`) and
`lacksSurvivorsMirror` (with `mask = mirrorMask b₁ el`). -/
theorem abelian_lookahead_bound {st : SearchState G} {el : G} {mask S : Finset G} {r : ℕ}
    (hScard : S.card = r)
    (hSW : S ⊆ st.W)
    (hSgt : ∀ y ∈ S, el < y)
    (hSdiff : ∀ y ∈ S, el⁻¹ * y ∉ st.Δ)
    (hSmask : ∀ y ∈ S, y ∉ mask) :
    r ≤ (st.W.filter (fun y => el < y ∧ el⁻¹ * y ∉ st.Δ ∧ y ∉ mask)).card := by
  have hsub : S ⊆ st.W.filter (fun y => el < y ∧ el⁻¹ * y ∉ st.Δ ∧ y ∉ mask) := by
    intro y hy
    exact Finset.mem_filter.mpr ⟨hSW hy, hSgt y hy, hSdiff y hy, hSmask y hy⟩
  calc r = S.card := hScard.symm
    _ ≤ _ := Finset.card_le_card hsub

end Lookahead

section ShortBlockOrbits

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Short-block orbit reduction: if `ℱ` is a difference family containing a short block `H`,
then for any `α ∈ Aut(G)`, `mapFamilyAut α ℱ` is a difference family containing
`mapBlockAut α H` with an isomorphic liner. Thus searching one representative `H` per
`Aut(G)`-orbit is complete up to `LinerEquiv`. -/
theorem shortBlock_orbit_equiv {ℱ : Finset (Finset G)} {H : Finset G}
    (hℱ : IsDiffFamily ℱ) (hc : ∀ B ∈ ℱ, 2 ≤ B.card)
    (hH : H ∈ ℱ) (α : G ≃* G) :
    mapBlockAut α H ∈ mapFamilyAut α ℱ ∧
    Nonempty (@Liner.LinerEquiv G G
      (toLiner ℱ hℱ hc)
      (toLiner (mapFamilyAut α ℱ) (hℱ.map_aut α) (by
        intro B' hB'
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        simpa [card_mapBlockAut] using hc B hB))) :=
  ⟨Finset.mem_image_of_mem _ hH, ⟨toLinerEquivMapAut hℱ hc α⟩⟩

omit [Fintype G] in
/-- If `α ∈ Stab_{Aut(G)}(H)` (i.e., `mapBlockAut α H = H`), then `mapFamilyAut α` fixes `H`
and maps `insert H ℱ_full` to `insert H (mapFamilyAut α ℱ_full)`. -/
theorem mapFamilyAut_insert_of_stab {H : Finset G} {ℱ_full : Finset (Finset G)}
    {α : G ≃* G} (hstab : mapBlockAut α H = H) :
    mapFamilyAut α (insert H ℱ_full) = insert H (mapFamilyAut α ℱ_full) := by
  simp only [mapFamilyAut, Finset.image_insert, hstab]

end ShortBlockOrbits

section PrefixMinimality

variable {G : Type*} [LinearOrder G] [DecidableEq G]

/-- Pure prefix-minimality lemma: if `P` is a sorted prefix of `B` (every element of `B \ P`
is strictly greater than every element of `P`), `Q ⊆ C` with `|Q| = |P|`, and `Q <_{lex} P`,
then `C <_{lex} B`. -/
theorem finsetLexLt_of_prefix {P B Q C : Finset G}
    (hPB : P ⊆ B) (hQC : Q ⊆ C) (hcard : Q.card = P.card)
    (hpref : ∀ p ∈ P, ∀ b ∈ B \ P, p < b)
    (hlt : finsetLexLt Q P) :
    finsetLexLt C B := by
  rcases hlt with ⟨x, hxQ, hxNotP, hlt⟩
  have hexP : ∃ p ∈ P, x < p := by
    by_contra hall
    push Not at hall
    have hPQ : P ⊆ Q := by
      intro p hpP
      have hpx : p < x := lt_of_le_of_ne (hall p hpP) (fun h => hxNotP (h ▸ hpP))
      exact (hlt p hpx).mpr hpP
    have heq : P = Q := Finset.eq_of_subset_of_card_le hPQ hcard.le
    exact hxNotP (heq ▸ hxQ)
  rcases hexP with ⟨p, hpP, hxp⟩
  have hyB_iff : ∀ y ≤ x, y ∈ B ↔ y ∈ P := by
    intro y hyx
    constructor
    · intro hyB
      by_contra hyNotP
      have hpy : p < y := hpref p hpP y (Finset.mem_sdiff.mpr ⟨hyB, hyNotP⟩)
      exact not_lt_of_ge hyx (lt_trans hxp hpy)
    · exact fun hyP => hPB hyP
  let S : Finset G := (C.filter (· ≤ x)) \ B
  have hxS : x ∈ S := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hQC hxQ, le_rfl⟩, fun hxB => hxNotP ((hyB_iff x le_rfl).mp hxB)⟩
  let z := S.min' ⟨x, hxS⟩
  have hzS : z ∈ S := Finset.min'_mem S ⟨x, hxS⟩
  have hzF : z ∈ C.filter (· ≤ x) := (Finset.mem_sdiff.mp hzS).1
  have hzC : z ∈ C := (Finset.mem_filter.mp hzF).1
  have hzx : z ≤ x := (Finset.mem_filter.mp hzF).2
  have hzNotB : z ∉ B := (Finset.mem_sdiff.mp hzS).2
  refine ⟨z, hzC, hzNotB, fun y hyz => ?_⟩
  have hyx : y < x := lt_of_lt_of_le hyz hzx
  constructor
  · intro hyC
    by_contra hyNotB
    have hyS : y ∈ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨hyC, le_of_lt hyx⟩, hyNotB⟩
    exact not_le_of_gt hyz (Finset.min'_le S y hyS)
  · intro hyB
    exact hQC ((hlt y hyx).mpr ((hyB_iff y (le_of_lt hyx)).mp hyB))

/-- First-block prefix pruning (`isMinimalPrefix`): if a sorted prefix `P` of `B` admits
`α ∈ Aut(G)` and `s ∈ G` with `α(s⁻¹P) <_{lex} P`, then `α(s⁻¹B) <_{lex} B`, so `P`
cannot extend to a lex-minimal first block. -/
theorem isMinimalPrefix_pruning [Group G] {P B : Finset G}
    (hPB : P ⊆ B)
    (hpref : ∀ p ∈ P, ∀ b ∈ B \ P, p < b)
    (α : G ≃* G) (s : G)
    (hlt : finsetLexLt (mapBlockAut α (leftTrans s⁻¹ P)) P) :
    finsetLexLt (mapBlockAut α (leftTrans s⁻¹ B)) B := by
  have hQC : mapBlockAut α (leftTrans s⁻¹ P) ⊆ mapBlockAut α (leftTrans s⁻¹ B) := by
    intro y hy
    rw [mem_mapBlockAut, mem_leftTrans] at hy ⊢
    exact hPB hy
  have hcard : (mapBlockAut α (leftTrans s⁻¹ P)).card = P.card := by
    rw [card_mapBlockAut, card_leftTrans]
  exact finsetLexLt_of_prefix hPB hQC hcard hpref hlt

end PrefixMinimality

end DiffFamily.Abelian
