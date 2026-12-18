import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import LeanGeom.Papers.DiffFamily.BaseBlock
import LeanGeom.Papers.DiffFamily.Minimality
import LeanGeom.Papers.DiffFamily.Search

/-!
# Completeness of Backtracking Search (§3)

Proves that backtracking search using `ACCEPT` (Algorithm 1) is complete up to
`Liner.LinerEquiv` for all difference families whose non-full / involution-covering
blocks are pre-seeded in `ℱ₀`.

## Main definitions
- `DiffFamily.initBlockState`: initial search state `({1}, Δ, G \ Δ)` for a new block.
- `DiffFamily.searchBlock`: Algorithm 2 single-block backtracking search over `G`.
- `DiffFamily.searchFamily`: Algorithm 3 multi-block backtracking search.

## Main theorems
- `DiffFamily.exists_minimal_leftTrans`: every nonempty block has a lex-minimal left-translate.
- `DiffFamily.one_mem_of_isMinimalNonAbelian`: if `1` is the least element of `G`, every
  nonempty minimal block contains `1`.
- `DiffFamily.searchBlock_complete`: `searchBlock` finds every full base block `B` with
  `1 ∈ B` and `Disjoint (diffSet B) Δ`.
- `DiffFamily.searchFamily_complete`: every difference family `ℱ₀ ∪ ℱ_full` (with `ℱ_full`
  consisting of full `k`-blocks and `ℱ₀` covering all involutions) has an isomorphic
  representative produced by `searchFamily`.
-/

namespace DiffFamily

section MinimalRep

variable {G : Type*} [LinearOrder G]

lemma finsetLexLe_total (A B : Finset G) : finsetLexLe A B ∨ finsetLexLe B A := by
  by_cases h : A = B
  · exact Or.inl (Or.inl h)
  · have hne : (symmDiff A B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.bot_eq_empty, symmDiff_eq_bot]
      exact h
    let x := (symmDiff A B).min' hne
    have hx : x ∈ symmDiff A B := Finset.min'_mem _ hne
    have hmin : ∀ y < x, (y ∈ A ↔ y ∈ B) := by
      intro y hy
      have hynot : y ∉ symmDiff A B := fun hmem =>
        not_le_of_gt hy (Finset.min'_le _ _ hmem)
      rw [Finset.mem_symmDiff] at hynot
      tauto
    rw [Finset.mem_symmDiff] at hx
    rcases hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · exact Or.inl (Or.inr ⟨x, hxA, hxB, hmin⟩)
    · exact Or.inr (Or.inr ⟨x, hxB, hxA, fun y hy => (hmin y hy).symm⟩)

lemma finsetLexLe_trans {A B C : Finset G}
    (hAB : finsetLexLe A B) (hBC : finsetLexLe B C) : finsetLexLe A C := by
  rcases hAB with rfl | hAB
  · exact hBC
  · rcases hBC with rfl | hBC
    · exact Or.inr hAB
    · exact Or.inr (finsetLexLt_trans hAB hBC)

lemma exists_finsetLexLe_min (S : Finset (Finset G)) (hS : S.Nonempty) :
    ∃ M ∈ S, ∀ A ∈ S, finsetLexLe M A := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert X T hXT ih =>
    by_cases hT : T.Nonempty
    · rcases ih hT with ⟨M, hMT, hMmin⟩
      rcases finsetLexLe_total X M with hXM | hMX
      · refine ⟨X, Finset.mem_insert_self X T, fun A hA => ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hAT
        · exact finsetLexLe_refl A
        · exact finsetLexLe_trans hXM (hMmin A hAT)
      · refine ⟨M, Finset.mem_insert_of_mem hMT, fun A hA => ?_⟩
        rcases Finset.mem_insert.mp hA with rfl | hAT
        · exact hMX
        · exact hMmin A hAT
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT
      refine ⟨X, Finset.mem_singleton_self X, fun A hA => ?_⟩
      rw [Finset.mem_singleton.mp hA]
      exact finsetLexLe_refl X

/-- Every nonempty block `B` has a left-translate `gB` that is minimal (Def 2.26). -/
theorem exists_minimal_leftTrans [Group G] [Finite G] [DecidableEq G]
    (B : Finset G) : ∃ g : G, IsMinimalNonAbelian (leftTrans g B) := by
  have := Fintype.ofFinite G
  let S : Finset (Finset G) := Finset.univ.image (fun g => leftTrans g B)
  have hS : S.Nonempty := ⟨leftTrans 1 B, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  rcases exists_finsetLexLe_min S hS with ⟨M, hMS, hMmin⟩
  rcases Finset.mem_image.mp hMS with ⟨g, -, rfl⟩
  refine ⟨g, fun h => ?_⟩
  rw [← leftTrans_mul]
  exact hMmin _ (Finset.mem_image_of_mem _ (Finset.mem_univ (h * g)))

/-- If `1` is the least element of `G`, every nonempty minimal block contains `1`. -/
theorem one_mem_of_isMinimalNonAbelian [Group G] [DecidableEq G]
    (h1 : ∀ x : G, (1 : G) ≤ x) {B : Finset G} (hB : B.Nonempty)
    (hmin : IsMinimalNonAbelian B) : (1 : G) ∈ B := by
  by_contra h1not
  rcases hB with ⟨b, hb⟩
  have h1mem : (1 : G) ∈ leftTrans b⁻¹ B := by
    rw [mem_leftTrans]
    simpa using hb
  have hlt : finsetLexLt (leftTrans b⁻¹ B) B :=
    ⟨1, h1mem, h1not, fun y hy => absurd (h1 y) (not_le_of_gt hy)⟩
  rcases hmin b⁻¹ with heq | hgt
  · exact h1not (heq ▸ h1mem)
  · exact finsetLexLt_asymm hgt hlt

end MinimalRep

section SingleBlockCompleteness

variable {G : Type*} [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]

/-- Initial search state for constructing a new full block containing `1`. -/
def initBlockState (Δ : Finset G) : SearchState G :=
  ⟨{1}, Δ, Finset.univ.filter (fun y => y ∉ Δ)⟩

omit [LinearOrder G] in
lemma initBlockState_inv {Δ : Finset G}
    (h1 : (1 : G) ∈ Δ)
    (hsymm : ∀ g ∈ Δ, g⁻¹ ∈ Δ)
    (hinv : ∀ g : G, g * g = 1 → g ∈ Δ) :
    SearchInv (initBlockState Δ) := by
  refine ⟨h1, hsymm, hinv, ?_, ?_⟩
  · intro d hd
    rcases mem_diffSet.mp hd with ⟨a, ha, c, hc, hne, _⟩
    simp only [initBlockState, Finset.mem_singleton] at ha hc
    exact absurd (ha.trans hc.symm) hne
  · intro y
    simp only [initBlockState, Finset.mem_filter, Finset.mem_univ, true_and, IsValidExt,
      Finset.mem_singleton]
    constructor
    · intro hy
      refine ⟨fun b hb => by simpa [hb] using hy,
        fun b₁ hb₁ b₂ hb₂ hne => absurd (hb₁.trans hb₂.symm) hne⟩
    · rintro ⟨h, _⟩
      simpa using h 1 rfl

/-- Algorithm 2 (`SEARCH` for a single block): add `n` elements strictly greater than `prev`. -/
def searchBlock (st : SearchState G) (prev : G) : ℕ → Finset (SearchState G)
  | 0 => {st}
  | n + 1 =>
    (st.W.filter (fun x => prev < x)).biUnion (fun x =>
      searchBlock (accept st x) x n)

omit [LinearOrder G] [Fintype G] in
/-- `diffSet (insert x B)` when `x ∉ B`. -/
lemma diffSet_insert_of_not_mem {x : G} {B : Finset G} (hx : x ∉ B) :
    diffSet (insert x B) =
      diffSet B ∪ (B.image (fun val => val⁻¹ * x) ∪ B.image (fun val => x⁻¹ * val)) := by
  ext d
  simp only [mem_diffSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨a, rfl | haB, c, rfl | hcB, hne, rfl⟩
    · exact absurd rfl hne
    · exact Or.inr (Or.inr ⟨c, hcB, rfl⟩)
    · exact Or.inr (Or.inl ⟨a, haB, rfl⟩)
    · exact Or.inl ⟨a, haB, c, hcB, hne, rfl⟩
  · rintro (⟨a, ha, c, hc, hne, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact ⟨a, Or.inr ha, c, Or.inr hc, hne, rfl⟩
    · exact ⟨a, Or.inr ha, x, Or.inl rfl, fun h => hx (h ▸ ha), rfl⟩
    · exact ⟨x, Or.inl rfl, c, Or.inr hc, fun h => hx (h.symm ▸ hc), rfl⟩

omit [LinearOrder G] [Fintype G] in
/-- Key injectivity property of a full base block: distinct ordered pairs yield distinct
differences. -/
lemma full_baseBlock_diff_inj {B : Finset G} (hB : IsBaseBlock B) (hfull : IsFull B)
    {a b c d : G} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B)
    (hab : a ≠ b) (heq : a⁻¹ * b = c⁻¹ * d) : a = c ∧ b = d := by
  have h1 : b ∈ B ∩ leftTrans (b * d⁻¹) B := by
    rw [Finset.mem_inter, mem_leftTrans]
    refine ⟨hb, ?_⟩
    have : (b * d⁻¹)⁻¹ * b = d := by group
    rwa [this]
  have h2 : a ∈ B ∩ leftTrans (b * d⁻¹) B := by
    rw [Finset.mem_inter, mem_leftTrans]
    refine ⟨ha, ?_⟩
    have hbd : b * d⁻¹ = a * c⁻¹ := by
      calc b * d⁻¹ = a * (a⁻¹ * b) * d⁻¹ := by group
        _ = a * (c⁻¹ * d) * d⁻¹ := by rw [heq]
        _ = a * c⁻¹ := by group
    rw [hbd]
    have : (a * c⁻¹)⁻¹ * a = c := by group
    rwa [this]
  have hgt : 1 < (B ∩ leftTrans (b * d⁻¹) B).card :=
    Finset.one_lt_card.mpr ⟨a, h2, b, h1, hab⟩
  have hstab : b * d⁻¹ ∈ stabilizer B := (hB.2 (b * d⁻¹) hgt).symm
  rw [hfull, Subgroup.mem_bot] at hstab
  have hbd_eq : b = d := mul_inv_eq_one.mp hstab
  subst hbd_eq
  have hac_eq : a = c := inv_injective (mul_right_cancel heq)
  exact ⟨hac_eq, rfl⟩

/-- Inductive step for single-block completeness: if `st.B ⊆ B` and all remaining elements
`R = B \ st.B` are strictly greater than `prev`, then `searchBlock st prev R.card` reaches
a state with block `B` and difference set `Δ₀ ∪ diffSet B`. -/
lemma searchBlock_complete_aux {B Δ₀ : Finset G}
    (hB : IsBaseBlock B) (hfull : IsFull B) (hdisj : Disjoint (diffSet B) Δ₀) :
    ∀ (n : ℕ) (st : SearchState G) (prev : G),
      SearchInv st →
      st.B ⊆ B →
      st.Δ = Δ₀ ∪ diffSet st.B →
      (B \ st.B).card = n →
      (∀ r ∈ B \ st.B, prev < r) →
      ∃ st' ∈ searchBlock st prev n, st'.B = B ∧ st'.Δ = Δ₀ ∪ diffSet B := by
  intro n
  induction n with
  | zero =>
    intro st prev _ hsub hΔ hcard _
    have hBeq : st.B = B := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
      exact Finset.Subset.antisymm hsub hcard
    refine ⟨st, Finset.mem_singleton_self st, hBeq, ?_⟩
    rw [hΔ, hBeq]
  | succ m ih =>
    intro st prev hst hsub hΔ hcard hprev
    have hRne : (B \ st.B).Nonempty := Finset.card_pos.mp (by omega)
    let x := (B \ st.B).min' hRne
    have hxR : x ∈ B \ st.B := Finset.min'_mem _ hRne
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxR).1
    have hxnotB : x ∉ st.B := (Finset.mem_sdiff.mp hxR).2
    have hxW : x ∈ st.W := by
      rw [hst.W_eq]
      refine ⟨?_, ?_⟩
      · intro b hb hmem
        rw [hΔ, Finset.mem_union] at hmem
        rcases hmem with hΔ₀ | hdiff
        · exact Finset.disjoint_left.mp hdisj
            (mem_diffSet.mpr ⟨b, hsub hb, x, hxB, fun h => hxnotB (h ▸ hb), rfl⟩) hΔ₀
        · rcases mem_diffSet.mp hdiff with ⟨a, ha, c, hc, hac, heq⟩
          have ⟨_, hxc⟩ := full_baseBlock_diff_inj hB hfull (hsub hb) hxB (hsub ha) (hsub hc)
            (fun h => hxnotB (h ▸ hb)) heq.symm
          exact hxnotB (hxc ▸ hc)
      · intro b₁ hb₁ b₂ hb₂ hne heq
        have ⟨hb₁x, _⟩ := full_baseBlock_diff_inj hB hfull (hsub hb₁) hxB hxB (hsub hb₂)
          (fun h => hxnotB (h ▸ hb₁)) heq
        exact hxnotB (hb₁x ▸ hb₁)
    have hst' : SearchInv (accept st x) := accept_preserves_inv hst hxW
    have hsub' : (accept st x).B ⊆ B := Finset.insert_subset hxB hsub
    have hΔ' : (accept st x).Δ = Δ₀ ∪ diffSet (accept st x).B := by
      change st.Δ ∪ _ = Δ₀ ∪ diffSet (insert x st.B)
      rw [hΔ, diffSet_insert_of_not_mem hxnotB, Finset.union_assoc]
    have hcard' : (B \ (accept st x).B).card = m := by
      change (B \ insert x st.B).card = m
      have h1 : B \ insert x st.B = (B \ st.B).erase x := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [h1, Finset.card_erase_of_mem hxR, hcard]
      omega
    have hprev' : ∀ r ∈ B \ (accept st x).B, x < r := by
      intro r hr
      change r ∈ B \ insert x st.B at hr
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hr
      have hrR : r ∈ B \ st.B := Finset.mem_sdiff.mpr ⟨hr.1, hr.2.2⟩
      exact lt_of_le_of_ne (Finset.min'_le _ _ hrR) (Ne.symm hr.2.1)
    rcases ih (accept st x) x hst' hsub' hΔ' hcard' hprev' with ⟨st', hmem', hB', hΔ''⟩
    refine ⟨st', ?_, hB', hΔ''⟩
    simp only [searchBlock, Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨x, ⟨hxW, hprev x hxR⟩, hmem'⟩

/-- Single-block completeness: if `1` is the least element of `G`, `B` is a full base block
with `1 ∈ B` and `Disjoint (diffSet B) Δ`, then `searchBlock` finds `B`. -/
theorem searchBlock_complete
    (h1min : ∀ x : G, (1 : G) ≤ x)
    {Δ B : Finset G}
    (h1Δ : (1 : G) ∈ Δ)
    (hsymm : ∀ g ∈ Δ, g⁻¹ ∈ Δ)
    (hinv : ∀ g : G, g * g = 1 → g ∈ Δ)
    (hB : IsBaseBlock B) (hfull : IsFull B)
    (h1B : (1 : G) ∈ B)
    (hdisj : Disjoint (diffSet B) Δ) :
    ∃ st ∈ searchBlock (initBlockState Δ) 1 (B.card - 1),
      st.B = B ∧ st.Δ = Δ ∪ diffSet B := by
  apply searchBlock_complete_aux hB hfull hdisj (B.card - 1) (initBlockState Δ) 1
  · exact initBlockState_inv h1Δ hsymm hinv
  · exact Finset.singleton_subset_iff.mpr h1B
  · have hdiff1 : diffSet ({1} : Finset G) = ∅ := by
      ext d
      simp only [mem_diffSet, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨a, rfl, c, rfl, hne, _⟩
      exact hne rfl
    change Δ = Δ ∪ diffSet ({1} : Finset G)
    rw [hdiff1, Finset.union_empty]
  · change (B \ {1}).card = B.card - 1
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem h1B]
  · intro r hr
    change r ∈ B \ {1} at hr
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hr
    exact lt_of_le_of_ne (h1min r) (Ne.symm hr.2)

end SingleBlockCompleteness

section MultiBlockCompleteness

variable {G : Type*} [Group G] [LinearOrder G] [Fintype G] [DecidableEq G]

/-- Algorithm 3 (`SEARCH` for a full family): find `m` full `k`-blocks covering `G \ Δ`. -/
def searchFamily (k : ℕ) (Δ : Finset G) : ℕ → Finset (Finset (Finset G))
  | 0 => if Δ = Finset.univ then {∅} else ∅
  | m + 1 =>
    (searchBlock (initBlockState Δ) 1 (k - 1)).biUnion (fun st =>
      (searchFamily k st.Δ m).image (insert st.B))

lemma searchFamily_complete_aux
    (h1min : ∀ x : G, (1 : G) ≤ x) {k : ℕ} :
    ∀ (m : ℕ) (Δ : Finset G) (ℱ_rem : Finset (Finset G)),
      ℱ_rem.card = m →
      (1 : G) ∈ Δ →
      (∀ g ∈ Δ, g⁻¹ ∈ Δ) →
      (∀ g : G, g * g = 1 → g ∈ Δ) →
      (∀ B ∈ ℱ_rem, IsBaseBlock B ∧ IsFull B ∧ (1 : G) ∈ B ∧ B.card = k) →
      (ℱ_rem : Set (Finset G)).Pairwise (fun B₁ B₂ => Disjoint (diffSet B₁) (diffSet B₂)) →
      Disjoint (familyDiffSet ℱ_rem) Δ →
      Δ ∪ familyDiffSet ℱ_rem = Finset.univ →
      ℱ_rem ∈ searchFamily k Δ m := by
  intro m
  induction m with
  | zero =>
    intro Δ ℱ_rem hcard _ _ _ _ _ _ huniv
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    have hfam : familyDiffSet (∅ : Finset (Finset G)) = ∅ := by
      simp [familyDiffSet]
    rw [hfam, Finset.union_empty] at huniv
    simp [searchFamily, huniv]
  | succ m ih =>
    intro Δ ℱ_rem hcard h1Δ hsymm hinv hblocks hpair hdisj huniv
    have hne : ℱ_rem.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨B, hBmem⟩
    let ℱ' := ℱ_rem.erase B
    have hBinfo := hblocks B hBmem
    have hdisjB : Disjoint (diffSet B) Δ :=
      Disjoint.mono_left (Finset.subset_biUnion_of_mem diffSet hBmem) hdisj
    rcases searchBlock_complete h1min h1Δ hsymm hinv hBinfo.1 hBinfo.2.1 hBinfo.2.2.1
      hdisjB with ⟨st, hstMem, hstB, hstΔ⟩
    rw [hBinfo.2.2.2] at hstMem
    have hcard' : ℱ'.card = m := by
      rw [Finset.card_erase_of_mem hBmem, hcard]
      omega
    have h1Δ' : (1 : G) ∈ st.Δ := hstΔ ▸ Finset.mem_union_left _ h1Δ
    have hsymm' : ∀ g ∈ st.Δ, g⁻¹ ∈ st.Δ := by
      intro g hg
      rw [hstΔ, Finset.mem_union] at hg ⊢
      rcases hg with hgΔ | hgB
      · exact Or.inl (hsymm g hgΔ)
      · rcases mem_diffSet.mp hgB with ⟨a, ha, c, hc, hne, rfl⟩
        exact Or.inr (mem_diffSet.mpr ⟨c, hc, a, ha, hne.symm, by group⟩)
    have hinv' : ∀ g : G, g * g = 1 → g ∈ st.Δ := fun g hsq =>
      hstΔ ▸ Finset.mem_union_left _ (hinv g hsq)
    have hblocks' : ∀ C ∈ ℱ', IsBaseBlock C ∧ IsFull C ∧ (1 : G) ∈ C ∧ C.card = k :=
      fun C hC => hblocks C (Finset.mem_of_mem_erase hC)
    have hpair' : (ℱ' : Set (Finset G)).Pairwise
        (fun B₁ B₂ => Disjoint (diffSet B₁) (diffSet B₂)) :=
      hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset B ℱ_rem))
    have hdisj' : Disjoint (familyDiffSet ℱ') st.Δ := by
      rw [hstΔ, Finset.disjoint_union_right]
      refine ⟨Disjoint.mono_left (Finset.biUnion_subset_biUnion_of_subset_left diffSet
        (Finset.erase_subset B ℱ_rem)) hdisj, ?_⟩
      rw [familyDiffSet, Finset.disjoint_biUnion_left]
      intro C hC
      exact hpair (Finset.mem_of_mem_erase hC) hBmem (Finset.ne_of_mem_erase hC)
    have huniv' : st.Δ ∪ familyDiffSet ℱ' = Finset.univ := by
      rw [hstΔ, Finset.union_assoc]
      have hfam : diffSet B ∪ familyDiffSet ℱ' = familyDiffSet ℱ_rem := by
        rw [familyDiffSet, familyDiffSet, ← Finset.biUnion_insert, Finset.insert_erase hBmem]
      rw [hfam, huniv]
    have hrec : ℱ' ∈ searchFamily k st.Δ m :=
      ih st.Δ ℱ' hcard' h1Δ' hsymm' hinv' hblocks' hpair' hdisj' huniv'
    simp only [searchFamily, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨st, hstMem, ℱ', hrec, by rw [hstB, Finset.insert_erase hBmem]⟩

/-- **End-to-End Completeness Theorem**:
For any difference family `ℱ = ℱ₀ ∪ ℱ_full` where:
- `ℱ₀` and `ℱ_full` are disjoint,
- `Δ₀ = insert 1 (familyDiffSet ℱ₀)` contains all involutions of `G`,
- every `B ∈ ℱ_full` is a full base block of size `k ≥ 2`,
- every `B ∈ ℱ` has size `≥ 2`,

`searchFamily k Δ₀ ℱ_full.card` produces a family `ℱ_found` such that `ℱ₀ ∪ ℱ_found`
is a difference family and its associated liner is isomorphic (`Liner.LinerEquiv`) to
`toLiner ℱ`. -/
theorem searchFamily_complete
    (h1min : ∀ x : G, (1 : G) ≤ x) {k : ℕ} (hk : 2 ≤ k)
    {ℱ₀ ℱ_full : Finset (Finset G)}
    (hdisjℱ : Disjoint ℱ₀ ℱ_full)
    (hℱ : IsDiffFamily (ℱ₀ ∪ ℱ_full))
    (hc : ∀ B ∈ ℱ₀ ∪ ℱ_full, 2 ≤ B.card)
    (hfull : ∀ B ∈ ℱ_full, IsFull B ∧ B.card = k)
    (hinv : ∀ g : G, g * g = 1 → g ∈ insert 1 (familyDiffSet ℱ₀)) :
    ∃ ℱ_found ∈ searchFamily k (insert 1 (familyDiffSet ℱ₀)) ℱ_full.card,
      ∃ (hℱ' : IsDiffFamily (ℱ₀ ∪ ℱ_found))
        (hc' : ∀ B ∈ ℱ₀ ∪ ℱ_found, 2 ≤ B.card),
        Nonempty (@Liner.LinerEquiv G G
          (toLiner (ℱ₀ ∪ ℱ_full) hℱ hc)
          (toLiner (ℱ₀ ∪ ℱ_found) hℱ' hc')) := by
  classical
  -- Choose a minimal left-translate for each block in `ℱ_full`
  choose g hgmin using fun (B : Finset G) => exists_minimal_leftTrans B
  let shift : Finset G → Finset G := fun B => leftTrans (g B) B
  let ℱ_found : Finset (Finset G) := ℱ_full.image shift
  have hshift_inj : Set.InjOn shift (ℱ_full : Set (Finset G)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hdisj12 : Disjoint (diffSet B₁) (diffSet B₂) :=
      hℱ.1.2 (Finset.mem_union_right _ hB₁) (Finset.mem_union_right _ hB₂) hne
    have hdiff_eq : diffSet B₁ = diffSet B₂ := by
      have h1 : diffSet (shift B₁) = diffSet B₁ := diffSet_leftTrans (g B₁) B₁
      have h2 : diffSet (shift B₂) = diffSet B₂ := diffSet_leftTrans (g B₂) B₂
      rw [← h1, heq, h2]
    have hcard1 : 2 ≤ B₁.card := (hfull B₁ hB₁).2 ▸ hk
    rcases Finset.one_lt_card.mp (by omega : 1 < B₁.card) with ⟨a, ha, b, hb, hab⟩
    have hmem : a⁻¹ * b ∈ diffSet B₁ := mem_diffSet.mpr ⟨a, ha, b, hb, hab, rfl⟩
    exact Finset.disjoint_left.mp hdisj12 hmem (hdiff_eq ▸ hmem)
  have hcard_found : ℱ_found.card = ℱ_full.card := Finset.card_image_of_injOn hshift_inj
  have hΔ₀_mem : (1 : G) ∈ insert 1 (familyDiffSet ℱ₀) := Finset.mem_insert_self 1 _
  have hΔ₀_symm : ∀ x ∈ insert 1 (familyDiffSet ℱ₀), x⁻¹ ∈ insert 1 (familyDiffSet ℱ₀) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx₀
    · simp
    · apply Finset.mem_insert_of_mem
      rw [familyDiffSet, Finset.mem_biUnion] at hx₀ ⊢
      rcases hx₀ with ⟨B, hB, hd⟩
      rcases mem_diffSet.mp hd with ⟨a, ha, c, hc, hne, rfl⟩
      exact ⟨B, hB, mem_diffSet.mpr ⟨c, hc, a, ha, hne.symm, by group⟩⟩
  have hblocks_found : ∀ B' ∈ ℱ_found,
      IsBaseBlock B' ∧ IsFull B' ∧ (1 : G) ∈ B' ∧ B'.card = k := by
    intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    have hBB : IsBaseBlock B := hℱ.1.1 B (Finset.mem_union_right _ hB)
    have hBfull := (hfull B hB).1
    have hBcard := (hfull B hB).2
    refine ⟨IsBaseBlock.map_leftTrans hBB (g B), ?_, ?_, ?_⟩
    · -- IsFull (leftTrans (g B) B)
      ext x
      simp only [mem_stabilizer, Subgroup.mem_bot]
      constructor
      · intro hx
        have : (g B)⁻¹ * x * g B ∈ stabilizer B := by
          rw [mem_stabilizer, leftTrans_mul, leftTrans_mul]
          change leftTrans (g B)⁻¹ (leftTrans x (shift B)) = B
          rw [hx]
          change leftTrans (g B)⁻¹ (leftTrans (g B) B) = B
          rw [← leftTrans_mul, inv_mul_cancel, leftTrans_one]
        rw [hBfull, Subgroup.mem_bot] at this
        calc x = g B * ((g B)⁻¹ * x * g B) * (g B)⁻¹ := by group
          _ = g B * 1 * (g B)⁻¹ := by rw [this]
          _ = 1 := by group
      · rintro rfl
        exact leftTrans_one _
    · exact one_mem_of_isMinimalNonAbelian h1min (leftTrans_nonempty hBB.1) (hgmin B)
    · rw [card_leftTrans, hBcard]
  have hpair_found : (ℱ_found : Set (Finset G)).Pairwise
      (fun B₁ B₂ => Disjoint (diffSet B₁) (diffSet B₂)) := by
    intro B₁' hB₁' B₂' hB₂' hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁' hB₂'
    rcases hB₁' with ⟨B₁, hB₁, rfl⟩
    rcases hB₂' with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
    rw [diffSet_leftTrans, diffSet_leftTrans]
    exact hℱ.1.2 (Finset.mem_union_right _ hB₁) (Finset.mem_union_right _ hB₂) hBne
  have hfam_found : familyDiffSet ℱ_found = familyDiffSet ℱ_full := by
    ext d
    simp only [familyDiffSet, ℱ_found, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hd⟩
      exact ⟨B, hB, by rwa [diffSet_leftTrans] at hd⟩
    · rintro ⟨B, hB, hd⟩
      exact ⟨shift B, ⟨B, hB, rfl⟩, by rwa [diffSet_leftTrans]⟩
  have hdisj_found : Disjoint (familyDiffSet ℱ_found) (insert 1 (familyDiffSet ℱ₀)) := by
    rw [hfam_found, Finset.disjoint_insert_right]
    refine ⟨?_, ?_⟩
    · rw [familyDiffSet, Finset.mem_biUnion]
      rintro ⟨B, _, h1⟩
      exact one_not_mem_diffSet B h1
    · rw [familyDiffSet, familyDiffSet, Finset.disjoint_biUnion_left]
      intro B hB
      rw [Finset.disjoint_biUnion_right]
      intro C hC
      have hne : B ≠ C := fun h =>
        Finset.disjoint_left.mp hdisjℱ (h ▸ hC) hB
      exact hℱ.1.2 (Finset.mem_union_right _ hB) (Finset.mem_union_left _ hC) hne
  have huniv_found : insert 1 (familyDiffSet ℱ₀) ∪ familyDiffSet ℱ_found = Finset.univ := by
    rw [hfam_found]
    have h1 : familyDiffSet ℱ₀ ∪ familyDiffSet ℱ_full = familyDiffSet (ℱ₀ ∪ ℱ_full) := by
      ext x
      simp [familyDiffSet, or_and_right, exists_or]
    rw [Finset.insert_union, h1, hℱ.2, Finset.insert_erase (Finset.mem_univ 1)]
  have hmem_search : ℱ_found ∈ searchFamily k (insert 1 (familyDiffSet ℱ₀)) ℱ_full.card :=
    searchFamily_complete_aux h1min ℱ_full.card (insert 1 (familyDiffSet ℱ₀)) ℱ_found
      hcard_found hΔ₀_mem hΔ₀_symm hinv hblocks_found hpair_found hdisj_found huniv_found
  have hℱ' : IsDiffFamily (ℱ₀ ∪ ℱ_found) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro B hB
      rcases Finset.mem_union.mp hB with hB₀ | hBf
      · exact hℱ.1.1 B (Finset.mem_union_left _ hB₀)
      · exact (hblocks_found B hBf).1
    · intro B₁ hB₁ B₂ hB₂ hne
      rw [Finset.mem_coe, Finset.mem_union] at hB₁ hB₂
      rcases hB₁ with h₁ | h₁ <;> rcases hB₂ with h₂ | h₂
      · exact hℱ.1.2 (Finset.mem_union_left _ h₁) (Finset.mem_union_left _ h₂) hne
      · exact Disjoint.symm (Disjoint.mono
          (Finset.subset_biUnion_of_mem diffSet h₂)
          (Finset.Subset.trans (Finset.subset_biUnion_of_mem diffSet h₁)
            (Finset.subset_insert 1 _))
          hdisj_found)
      · exact Disjoint.mono
          (Finset.subset_biUnion_of_mem diffSet h₁)
          (Finset.Subset.trans (Finset.subset_biUnion_of_mem diffSet h₂)
            (Finset.subset_insert 1 _))
          hdisj_found
      · exact hpair_found h₁ h₂ hne
    · have h1 : familyDiffSet (ℱ₀ ∪ ℱ_found) = familyDiffSet ℱ₀ ∪ familyDiffSet ℱ_found := by
        ext x
        simp [familyDiffSet, or_and_right, exists_or]
      rw [h1, hfam_found]
      have h2 : familyDiffSet ℱ₀ ∪ familyDiffSet ℱ_full = familyDiffSet (ℱ₀ ∪ ℱ_full) := by
        ext x
        simp [familyDiffSet, or_and_right, exists_or]
      rw [h2, hℱ.2]
  have hc' : ∀ B ∈ ℱ₀ ∪ ℱ_found, 2 ≤ B.card := by
    intro B hB
    rcases Finset.mem_union.mp hB with hB₀ | hBf
    · exact hc B (Finset.mem_union_left _ hB₀)
    · rw [(hblocks_found B hBf).2.2.2]
      exact hk
  have hline : lineFamily (ℱ₀ ∪ ℱ_full) = lineFamily (ℱ₀ ∪ ℱ_found) := by
    ext S
    simp only [lineFamily, blockOrbit, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_union,
      ℱ_found, Finset.mem_image]
    constructor
    · rintro ⟨B, hB₀ | hBf, h, rfl⟩
      · exact ⟨B, Or.inl hB₀, h, rfl⟩
      · exact ⟨shift B, Or.inr ⟨B, hBf, rfl⟩, h * (g B)⁻¹, by
          rw [← leftTrans_mul, inv_mul_cancel_right]⟩
    · rintro ⟨B', hB₀ | ⟨B, hBf, rfl⟩, h, rfl⟩
      · exact ⟨B', Or.inl hB₀, h, rfl⟩
      · exact ⟨B, Or.inr hBf, h * g B, by rw [leftTrans_mul]⟩
  exact ⟨ℱ_found, hmem_search, hℱ', hc',
    ⟨toLinerEquivOfLineFamilyEq hℱ hc hℱ' hc' hline⟩⟩

end MultiBlockCompleteness

end DiffFamily
