import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import LeanGeom.Papers.DiffFamily.Completeness
import LeanGeom.Papers.GSpace.BaseBlock
import LeanGeom.Papers.GSpace.Minimality

/-!
# Completeness of Backtracking Search on Finite G-Spaces (§4)

Proves that base-hull backtracking search is complete up to `Liner.LinerEquiv`
for all `k`-difference families on a finite `G`-space `X`.

## Main definitions
- `GSpace.pairLexLe`, `GSpace.minPairLex`: lexicographic order and minimum on `X × X`.
- `GSpace.searchBlock`: single-block base-hull backtracking search tracking `prev`.
- `GSpace.searchFamily`: multi-block backtracking search picking `min (X²_≠ \ Δ)`.

## Main theorems
- `GSpace.exists_minimal_smulBlock`: every block has a lex-minimal `G`-translate.
- `GSpace.min_pair_mem_minimal`: if `(a, b) = min (X²_≠ \ Δ)` lies in `ΔB` for a
  minimal base block `B` with `ΔB ∩ Δ = ∅`, then `a, b ∈ B` and every `x ∈ B \ {a}`
  satisfies `b ≤ x`.
- `GSpace.searchBlock_complete`: `searchBlock` finds every `k`-base block `B*`
  extending `B` above `prev`.
- `GSpace.searchFamily_complete`: every `k`-difference family `ℱ` on `X` has an
  isomorphic minimized representative produced by `searchFamily`.
-/

namespace GSpace

section MinimalRep

variable (G : Type*) {X : Type*} [Group G] [Finite G] [MulAction G X]
variable [LinearOrder X] [DecidableEq X]

/-- Every block `B ⊆ X` has a lex-minimal translate `g • B`. -/
theorem exists_minimal_smulBlock (B : Finset X) :
    ∃ g : G, IsMinimal G (smulBlock g B) := by
  have := Fintype.ofFinite G
  let S : Finset (Finset X) := Finset.univ.image (fun g : G => smulBlock g B)
  have hS : S.Nonempty := ⟨smulBlock (1 : G) B, Finset.mem_image_of_mem _ (Finset.mem_univ 1)⟩
  rcases DiffFamily.exists_finsetLexLe_min S hS with ⟨M, hMS, hMmin⟩
  rcases Finset.mem_image.mp hMS with ⟨g, -, rfl⟩
  refine ⟨g, fun h => ?_⟩
  rw [← smulBlock_mul]
  exact hMmin _ (Finset.mem_image_of_mem _ (Finset.mem_univ (h * g)))

end MinimalRep

section PairLex

variable {X : Type*} [LinearOrder X]

/-- Lexicographic non-strict order on `X × X`. -/
def pairLexLe (p q : X × X) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

def minPairFst (S : Finset (X × X)) (hS : S.Nonempty) : X :=
  (S.image Prod.fst).min' (hS.image Prod.fst)

lemma minPairFst_filter_nonempty (S : Finset (X × X)) (hS : S.Nonempty) :
    (S.filter (fun p => p.1 = minPairFst S hS)).Nonempty := by
  have hmem := Finset.min'_mem (S.image Prod.fst) (hS.image Prod.fst)
  rcases Finset.mem_image.mp hmem with ⟨p, hp, hpa⟩
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, hpa⟩⟩

/-- Lexicographic minimum of a nonempty finite set of pairs `S ⊆ X × X`. -/
def minPairLex (S : Finset (X × X)) (hS : S.Nonempty) : X × X :=
  (minPairFst S hS,
   ((S.filter (fun p => p.1 = minPairFst S hS)).image Prod.snd).min'
     ((minPairFst_filter_nonempty S hS).image Prod.snd))

lemma minPairLex_mem (S : Finset (X × X)) (hS : S.Nonempty) :
    minPairLex S hS ∈ S := by
  have hb := Finset.min'_mem
    ((S.filter (fun p => p.1 = minPairFst S hS)).image Prod.snd)
    ((minPairFst_filter_nonempty S hS).image Prod.snd)
  rcases Finset.mem_image.mp hb with ⟨⟨u, v⟩, huv, hvb⟩
  rw [Finset.mem_filter] at huv
  dsimp only at huv hvb
  rw [minPairLex, ← hvb, ← huv.2]
  exact huv.1

lemma minPairLex_le (S : Finset (X × X)) (hS : S.Nonempty) {p : X × X} (hp : p ∈ S) :
    pairLexLe (minPairLex S hS) p := by
  have hle1 : minPairFst S hS ≤ p.1 :=
    Finset.min'_le _ p.1 (Finset.mem_image_of_mem Prod.fst hp)
  rcases lt_or_eq_of_le hle1 with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    exact Finset.min'_le _ p.2
      (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hp, heq.symm⟩))

end PairLex

section MinPairForcing

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X]
variable [LinearOrder X] [DecidableEq X]

/-- If `(a, b)` is the lex-minimal pair in `X²_≠ \ Δ` (with `Δ` symmetric), `B` is a
minimal block with `|B| ≥ 2` and `ΔB ∩ Δ = ∅`, and `(a, b) ∈ ΔB`, then `a, b ∈ B`,
`a < b`, and every `x ∈ B \ {a}` satisfies `b ≤ x`. -/
theorem min_pair_mem_minimal {Δ : Finset (X × X)} {B : Finset X} {a b : X}
    (hsymm : ∀ u v : X, (u, v) ∈ Δ → (v, u) ∈ Δ)
    (hab_ne : a ≠ b)
    (hab_notΔ : (a, b) ∉ Δ)
    (hab_min : ∀ u v : X, u ≠ v → (u, v) ∉ Δ → pairLexLe (a, b) (u, v))
    (hcard : 2 ≤ B.card)
    (hmin : IsMinimal G B)
    (hdisj : Disjoint (diffSet G B) Δ)
    (hab_diff : (a, b) ∈ diffSet G B) :
    a < b ∧ a ∈ B ∧ b ∈ B ∧ ∀ x ∈ B, x ≠ a → b ≤ x := by
  have hab_lt : a < b := by
    have hba_notΔ : (b, a) ∉ Δ := fun h => hab_notΔ (hsymm b a h)
    rcases hab_min b a hab_ne.symm hba_notΔ with hlt | ⟨heq, _⟩
    · exact hlt
    · exact absurd heq hab_ne
  have hall_le : ∀ (g : G) (x : X), x ∈ smulBlock g B → a ≤ x := by
    intro g x hx
    have h2 : 1 < (smulBlock g B).card := by rw [card_smulBlock]; omega
    rcases Finset.one_lt_card.mp h2 with ⟨u, hu, v, hv, huv⟩
    have hex : ∃ y ∈ smulBlock g B, x ≠ y := by
      by_cases hxu : x = u
      · exact ⟨v, hv, hxu ▸ huv⟩
      · exact ⟨u, hu, hxu⟩
    rcases hex with ⟨y, hy, hxy⟩
    have hxy_diff : (x, y) ∈ diffSet G B := by
      rw [← diffSet_smulBlock g B]
      exact (mem_diffSet G).mpr ⟨1, x, hx, y, hy, hxy, one_smul G x, one_smul G y⟩
    have hxy_notΔ : (x, y) ∉ Δ := Finset.disjoint_left.mp hdisj hxy_diff
    rcases hab_min x y hxy hxy_notΔ with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hall_snd : ∀ (g : G) (x : X), a ∈ smulBlock g B → x ∈ smulBlock g B → x ≠ a → b ≤ x := by
    intro g x ha hx hxa
    have hax_diff : (a, x) ∈ diffSet G B := by
      rw [← diffSet_smulBlock g B]
      exact (mem_diffSet G).mpr ⟨1, a, ha, x, hx, hxa.symm, one_smul G a, one_smul G x⟩
    have hax_notΔ : (a, x) ∉ Δ := Finset.disjoint_left.mp hdisj hax_diff
    rcases hab_min a x hxa.symm hax_notΔ with hlt | ⟨_, hle⟩
    · exact absurd hlt (lt_irrefl a)
    · exact hle
  rcases (mem_diffSet G).mp hab_diff with ⟨g, x₀, hx₀, y₀, hy₀, _, hgx, hgy⟩
  dsimp only at hgx hgy
  have ha_gB : a ∈ smulBlock g B := by
    rw [mem_smulBlock, ← hgx, inv_smul_smul]; exact hx₀
  have hb_gB : b ∈ smulBlock g B := by
    rw [mem_smulBlock, ← hgy, inv_smul_smul]; exact hy₀
  have ha_B : a ∈ B := by
    by_contra ha_not
    have hlt : DiffFamily.finsetLexLt (smulBlock g B) B := by
      refine ⟨a, ha_gB, ha_not, fun y hy => ?_⟩
      constructor
      · intro hy_gB; exact absurd hy (not_lt_of_ge (hall_le g y hy_gB))
      · intro hy_B
        have : y ∈ smulBlock (1 : G) B := by simpa using hy_B
        exact absurd hy (not_lt_of_ge (hall_le 1 y this))
    rcases hmin g with heq | hgt
    · exact ha_not (heq ▸ ha_gB)
    · exact DiffFamily.finsetLexLt_asymm hgt hlt
  have hb_B : b ∈ B := by
    by_contra hb_not
    have hlt : DiffFamily.finsetLexLt (smulBlock g B) B := by
      refine ⟨b, hb_gB, hb_not, fun y hy => ?_⟩
      constructor
      · intro hy_gB
        by_cases hya : y = a
        · exact hya ▸ ha_B
        · exact absurd hy (not_lt_of_ge (hall_snd g y ha_gB hy_gB hya))
      · intro hy_B
        by_cases hya : y = a
        · exact hya ▸ ha_gB
        · have ha1 : a ∈ smulBlock (1 : G) B := by simpa using ha_B
          have hy1 : y ∈ smulBlock (1 : G) B := by simpa using hy_B
          exact absurd hy (not_lt_of_ge (hall_snd 1 y ha1 hy1 hya))
    rcases hmin g with heq | hgt
    · exact hb_not (heq ▸ hb_gB)
    · exact DiffFamily.finsetLexLt_asymm hgt hlt
  refine ⟨hab_lt, ha_B, hb_B, fun x hx hxa => ?_⟩
  have ha1 : a ∈ smulBlock (1 : G) B := by simpa using ha_B
  have hx1 : x ∈ smulBlock (1 : G) B := by simpa using hx
  exact hall_snd 1 x ha1 hx1 hxa

end MinPairForcing

section SearchCompleteness

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X]
variable [Fintype X] [LinearOrder X] [DecidableEq X]

/-- Single-block base-hull backtracking search tracking the last chosen generator `prev`. -/
def searchBlock (k : ℕ) (Δ : Finset (X × X)) : ℕ → Finset X → X → Finset (Finset X)
  | 0, B, _ => if B.card = k then {B} else ∅
  | fuel + 1, B, prev =>
    if B.card = k then {B}
    else
      ((Finset.univ : Finset X).filter (fun x => prev < x ∧ x ∉ B)).biUnion fun x =>
        let B' := baseHull G (insert x B)
        if B'.card ≤ k ∧ Disjoint (diffSet G B') Δ ∧ (∀ y ∈ B' \ B, x ≤ y) then
          searchBlock k Δ fuel B' x
        else ∅

/-- Single-block completeness: if `B ⊆ B*` where `B*` is a `k`-base block disjoint from
`Δ`, every remaining element of `B* \ B` is strictly greater than `prev`, and
`|B* \ B| ≤ fuel`, then `searchBlock` finds `B*`. -/
theorem searchBlock_complete {k : ℕ} {Δ : Finset (X × X)} {B_target : Finset X}
    (hB_base : IsBaseBlock G B_target)
    (hB_card : B_target.card = k)
    (hdisj : Disjoint (diffSet G B_target) Δ) :
    ∀ (fuel : ℕ) (B : Finset X) (prev : X),
      B ⊆ B_target →
      (B_target \ B).card ≤ fuel →
      (∀ r ∈ B_target \ B, prev < r) →
      B_target ∈ searchBlock G k Δ fuel B prev := by
  intro fuel
  induction fuel with
  | zero =>
    intro B prev hsub hcard _
    have hBeq : B = B_target := by
      have h0 : (B_target \ B).card = 0 := Nat.le_zero.mp hcard
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact Finset.Subset.antisymm hsub h0
    subst hBeq
    simp [searchBlock, hB_card]
  | succ m ih =>
    intro B prev hsub hcard hprev
    by_cases hk : B.card = k
    · have hBeq : B = B_target :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hk, hB_card])
      subst hBeq
      simp [searchBlock, hk]
    · have hne : (B_target \ B).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hBeq : B = B_target := Finset.Subset.antisymm hsub hempty
        exact hk (hBeq ▸ hB_card)
      let x := (B_target \ B).min' hne
      have hxR : x ∈ B_target \ B := Finset.min'_mem _ hne
      have hxT : x ∈ B_target := (Finset.mem_sdiff.mp hxR).1
      have hxNotB : x ∉ B := (Finset.mem_sdiff.mp hxR).2
      let B' := baseHull G (insert x B)
      have hB'sub : B' ⊆ B_target :=
        baseHull_min G (Finset.insert_subset hxT hsub) hB_base
      have hB'card : B'.card ≤ k := hB_card ▸ Finset.card_le_card hB'sub
      have hB'disj : Disjoint (diffSet G B') Δ :=
        Disjoint.mono_left (diffSet_mono G hB'sub) hdisj
      have hB'min : ∀ y ∈ B' \ B, x ≤ y := by
        intro y hy
        rw [Finset.mem_sdiff] at hy
        exact Finset.min'_le _ y (Finset.mem_sdiff.mpr ⟨hB'sub hy.1, hy.2⟩)
      have hBsubB' : B ⊆ B' :=
        (Finset.subset_insert x B).trans (subset_baseHull G (insert x B))
      have hxB' : x ∈ B' := subset_baseHull G (insert x B) (Finset.mem_insert_self x B)
      have hssub : B_target \ B' ⊂ B_target \ B := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => ?_, fun heq => ?_⟩
        · rw [Finset.mem_sdiff] at hy ⊢
          exact ⟨hy.1, fun hyB => hy.2 (hBsubB' hyB)⟩
        · have hx' : x ∈ B_target \ B' := heq ▸ hxR
          exact (Finset.mem_sdiff.mp hx').2 hxB'
      have hcard' : (B_target \ B').card ≤ m := by
        have hlt := Finset.card_lt_card hssub
        omega
      have hprev' : ∀ r ∈ B_target \ B', x < r := by
        intro r hr
        rw [Finset.mem_sdiff] at hr
        have hrR : r ∈ B_target \ B :=
          Finset.mem_sdiff.mpr ⟨hr.1, fun hrB => hr.2 (hBsubB' hrB)⟩
        have hrx : r ≠ x := fun h => hr.2 (h ▸ hxB')
        exact lt_of_le_of_ne (Finset.min'_le _ r hrR) hrx.symm
      have hrec : B_target ∈ searchBlock G k Δ m B' x :=
        ih B' x hB'sub hcard' hprev'
      simp only [searchBlock, hk, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨x, ⟨hprev x hxR, hxNotB⟩, ?_⟩
      have hcond : B'.card ≤ k ∧ Disjoint (diffSet G B') Δ ∧ ∀ y ∈ B' \ B, x ≤ y :=
        ⟨hB'card, hB'disj, hB'min⟩
      rw [ite_eq_left hcond]
      exact hrec

/-- Multi-block backtracking search for `m` blocks of size `k` covering `X²_≠ \ Δ`. -/
def searchFamily (k : ℕ) : ℕ → Finset (X × X) → Finset (Finset (Finset X))
  | 0, Δ => if Δ = (Finset.univ : Finset X).offDiag then {∅} else ∅
  | m + 1, Δ =>
    let rem := (Finset.univ : Finset X).offDiag \ Δ
    if hrem : rem.Nonempty then
      let ab := minPairLex rem hrem
      (searchBlock G k Δ k {ab.1, ab.2} ab.2).biUnion fun B =>
        (searchFamily k m (Δ ∪ diffSet G B)).image (insert B)
    else ∅

lemma searchFamily_complete_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ (m : ℕ) (Δ : Finset (X × X)) (ℱ_rem : Finset (Finset X)),
      ℱ_rem.card = m →
      (∀ u v : X, (u, v) ∈ Δ → (v, u) ∈ Δ) →
      (∀ B ∈ ℱ_rem, IsBaseBlock G B ∧ IsMinimal G B ∧ B.card = k) →
      (ℱ_rem : Set (Finset X)).Pairwise (fun B₁ B₂ => Disjoint (diffSet G B₁) (diffSet G B₂)) →
      Disjoint (familyDiffSet G ℱ_rem) Δ →
      Δ ∪ familyDiffSet G ℱ_rem = (Finset.univ : Finset X).offDiag →
      ℱ_rem ∈ searchFamily G k m Δ := by
  intro m
  induction m with
  | zero =>
    intro Δ ℱ_rem hcard _ _ _ _ huniv
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    have hfam : familyDiffSet G (∅ : Finset (Finset X)) = ∅ := by simp [familyDiffSet]
    rw [hfam, Finset.union_empty] at huniv
    simp [searchFamily, huniv]
  | succ m ih =>
    intro Δ ℱ_rem hcard hsymm hblocks hpair hdisj huniv
    have hrem_eq : (Finset.univ : Finset X).offDiag \ Δ = familyDiffSet G ℱ_rem := by
      rw [← huniv]
      ext p
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hpΔ | hpfam, hpnot⟩
        · exact absurd hpΔ hpnot
        · exact hpfam
      · intro hpfam
        exact ⟨Or.inr hpfam, Finset.disjoint_left.mp hdisj hpfam⟩
    have hrem_ne : ((Finset.univ : Finset X).offDiag \ Δ).Nonempty := by
      rw [hrem_eq]
      rcases Finset.card_pos.mp (by omega : 0 < ℱ_rem.card) with ⟨C, hC⟩
      have hC2 : 1 < C.card := by rw [(hblocks C hC).2.2]; omega
      rcases Finset.one_lt_card.mp hC2 with ⟨u, hu, v, hv, huv⟩
      exact ⟨(u, v), Finset.mem_biUnion.mpr
        ⟨C, hC, (mem_diffSet G).mpr ⟨1, u, hu, v, hv, huv, one_smul G u, one_smul G v⟩⟩⟩
    set rem := (Finset.univ : Finset X).offDiag \ Δ
    set ab := minPairLex rem hrem_ne
    have hab_rem : ab ∈ rem := minPairLex_mem rem hrem_ne
    have hab_off : ab ∈ (Finset.univ : Finset X).offDiag := (Finset.mem_sdiff.mp hab_rem).1
    have hab_notΔ : ab ∉ Δ := (Finset.mem_sdiff.mp hab_rem).2
    have hab_ne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab_off).2.2
    have hab_min : ∀ u v : X, u ≠ v → (u, v) ∉ Δ → pairLexLe ab (u, v) := by
      intro u v huv hnotΔ
      exact minPairLex_le rem hrem_ne
        (Finset.mem_sdiff.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩,
          hnotΔ⟩)
    have hab_fam : ab ∈ familyDiffSet G ℱ_rem := hrem_eq ▸ hab_rem
    rw [familyDiffSet, Finset.mem_biUnion] at hab_fam
    rcases hab_fam with ⟨B, hBmem, hab_diff⟩
    have hBinfo := hblocks B hBmem
    have hdisjB : Disjoint (diffSet G B) Δ :=
      Disjoint.mono_left (Finset.subset_biUnion_of_mem (diffSet G) hBmem) hdisj
    have ⟨hab_lt, ha_B, hb_B, hB_ge⟩ :=
      min_pair_mem_minimal G hsymm hab_ne hab_notΔ hab_min (hBinfo.2.2 ▸ hk)
        hBinfo.2.1 hdisjB hab_diff
    set B0 := baseHull G {ab.1, ab.2}
    have hB0sub : ({ab.1, ab.2} : Finset X) ⊆ B := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ha_B
      · rw [Finset.mem_singleton.mp hx2]; exact hb_B
    have hB_in_search : B ∈ searchBlock G k Δ k {ab.1, ab.2} ab.2 := by
      apply searchBlock_complete G hBinfo.1 hBinfo.2.2 hdisjB k {ab.1, ab.2} ab.2 hB0sub
      · calc (B \ {ab.1, ab.2}).card ≤ B.card := Finset.card_le_card Finset.sdiff_subset
          _ = k := hBinfo.2.2
      · intro r hr
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact lt_of_le_of_ne (hB_ge r hr.1 hr.2.1) (Ne.symm hr.2.2)
    let ℱ' := ℱ_rem.erase B
    have hcard' : ℱ'.card = m := by rw [Finset.card_erase_of_mem hBmem, hcard]; omega
    have hsymm' : ∀ u v : X, (u, v) ∈ Δ ∪ diffSet G B → (v, u) ∈ Δ ∪ diffSet G B := by
      intro u v huv
      rcases Finset.mem_union.mp huv with hΔ | hB
      · exact Finset.mem_union_left _ (hsymm u v hΔ)
      · apply Finset.mem_union_right
        rcases (mem_diffSet G).mp hB with ⟨g, x, hx, y, hy, hxy, h1, h2⟩
        dsimp only at h1 h2
        exact (mem_diffSet G).mpr ⟨g, y, hy, x, hx, hxy.symm, h2, h1⟩
    have hblocks' : ∀ C ∈ ℱ', IsBaseBlock G C ∧ IsMinimal G C ∧ C.card = k :=
      fun C hC => hblocks C (Finset.mem_of_mem_erase hC)
    have hpair' : (ℱ' : Set (Finset X)).Pairwise
        (fun B₁ B₂ => Disjoint (diffSet G B₁) (diffSet G B₂)) :=
      hpair.mono (Finset.coe_subset.mpr (Finset.erase_subset B ℱ_rem))
    have hdisj' : Disjoint (familyDiffSet G ℱ') (Δ ∪ diffSet G B) := by
      rw [Finset.disjoint_union_right]
      refine ⟨Disjoint.mono_left (Finset.biUnion_subset_biUnion_of_subset_left (diffSet G)
        (Finset.erase_subset B ℱ_rem)) hdisj, ?_⟩
      rw [familyDiffSet, Finset.disjoint_biUnion_left]
      intro C hC
      exact hpair (Finset.mem_of_mem_erase hC) hBmem (Finset.ne_of_mem_erase hC)
    have huniv' : (Δ ∪ diffSet G B) ∪ familyDiffSet G ℱ' = (Finset.univ : Finset X).offDiag := by
      rw [Finset.union_assoc]
      have hfam : diffSet G B ∪ familyDiffSet G ℱ' = familyDiffSet G ℱ_rem := by
        rw [familyDiffSet, familyDiffSet, ← Finset.biUnion_insert, Finset.insert_erase hBmem]
      rw [hfam, huniv]
    have hrec : ℱ' ∈ searchFamily G k m (Δ ∪ diffSet G B) :=
      ih (Δ ∪ diffSet G B) ℱ' hcard' hsymm' hblocks' hpair' hdisj' huniv'
    unfold searchFamily
    rw [dite_eq_left hrem_ne]
    dsimp only
    rw [Finset.mem_biUnion]
    refine ⟨B, hB_in_search, Finset.mem_image.mpr ⟨ℱ', hrec, Finset.insert_erase hBmem⟩⟩

/-- **End-to-End Completeness Theorem**:
For any `k`-difference family `ℱ` (`2 ≤ k`) on a finite `G`-space `X`,
`searchFamily G k ℱ.card ∅` produces a minimized difference family `ℱ_found`
whose associated liner is isomorphic (`Liner.LinerEquiv`) to `toLiner G ℱ`. -/
theorem searchFamily_complete {k : ℕ} (hk : 2 ≤ k)
    {ℱ : Finset (Finset X)}
    (hℱ : IsDiffFamily G ℱ)
    (hcard : ∀ B ∈ ℱ, B.card = k) :
    ∃ ℱ_found ∈ searchFamily G k ℱ.card ∅,
      ∃ (hℱ' : IsDiffFamily G ℱ_found)
        (hc' : ∀ B ∈ ℱ_found, 2 ≤ B.card),
        Nonempty (@Liner.LinerEquiv X X
          (toLiner G ℱ hℱ (fun B hB => hcard B hB ▸ hk))
          (toLiner G ℱ_found hℱ' hc')) := by
  classical
  choose g hgmin using fun (B : Finset X) => exists_minimal_smulBlock G B
  let shift : Finset X → Finset X := fun B => smulBlock (g B) B
  let ℱ_found : Finset (Finset X) := ℱ.image shift
  have hshift_inj : Set.InjOn shift (ℱ : Set (Finset X)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    by_contra hne
    have hdisj12 : Disjoint (diffSet G B₁) (diffSet G B₂) := hℱ.1.2 hB₁ hB₂ hne
    have hdiff_eq : diffSet G B₁ = diffSet G B₂ := by
      rw [← diffSet_smulBlock (g B₁) B₁, ← diffSet_smulBlock (g B₂) B₂]
      exact congrArg (diffSet G) heq
    have h2 : 1 < B₁.card := by rw [hcard B₁ hB₁]; omega
    rcases Finset.one_lt_card.mp h2 with ⟨a, ha, b, hb, hab⟩
    have hmem : (a, b) ∈ diffSet G B₁ :=
      (mem_diffSet G).mpr ⟨1, a, ha, b, hb, hab, one_smul G a, one_smul G b⟩
    exact Finset.disjoint_left.mp hdisj12 hmem (hdiff_eq ▸ hmem)
  have hcard_found : ℱ_found.card = ℱ.card := Finset.card_image_of_injOn hshift_inj
  have hblocks_found : ∀ B' ∈ ℱ_found, IsBaseBlock G B' ∧ IsMinimal G B' ∧ B'.card = k := by
    intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    exact ⟨(hℱ.1.1 B hB).map_smul (g B), hgmin B, by rw [card_smulBlock, hcard B hB]⟩
  have hpair_found : (ℱ_found : Set (Finset X)).Pairwise
      (fun B₁ B₂ => Disjoint (diffSet G B₁) (diffSet G B₂)) := by
    intro B₁' hB₁' B₂' hB₂' hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁' hB₂'
    rcases hB₁' with ⟨B₁, hB₁, rfl⟩
    rcases hB₂' with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (by subst h; rfl)
    rw [diffSet_smulBlock, diffSet_smulBlock]
    exact hℱ.1.2 hB₁ hB₂ hBne
  have hfam_found : familyDiffSet G ℱ_found = (Finset.univ : Finset X).offDiag := by
    rw [← hℱ.2]
    ext p
    simp only [familyDiffSet, ℱ_found, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, hp⟩
      exact ⟨B, hB, by rwa [diffSet_smulBlock] at hp⟩
    · rintro ⟨B, hB, hp⟩
      exact ⟨shift B, ⟨B, hB, rfl⟩, by rwa [diffSet_smulBlock]⟩
  have hmem_search : ℱ_found ∈ searchFamily G k ℱ.card ∅ :=
    searchFamily_complete_aux G hk ℱ.card ∅ ℱ_found hcard_found
      (fun _ _ h => absurd h (Finset.notMem_empty _))
      hblocks_found hpair_found (Finset.disjoint_empty_right _)
      (by rw [Finset.empty_union, hfam_found])
  have hℱ' : IsDiffFamily G ℱ_found :=
    ⟨⟨fun B hB => (hblocks_found B hB).1, hpair_found⟩, hfam_found⟩
  have hc' : ∀ B ∈ ℱ_found, 2 ≤ B.card := fun B hB => (hblocks_found B hB).2.2 ▸ hk
  have hline : lineFamily G ℱ = lineFamily G ℱ_found := by
    ext S
    simp only [lineFamily, blockOrbit, Set.mem_iUnion, Set.mem_ofPred_eq,
      ℱ_found, Finset.mem_image]
    constructor
    · rintro ⟨B, hB, h, rfl⟩
      exact ⟨shift B, ⟨B, hB, rfl⟩, h * (g B)⁻¹, by
        rw [← smulBlock_mul, inv_mul_cancel_right]⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, h, rfl⟩
      exact ⟨B, hB, h * g B, by rw [smulBlock_mul]⟩
  exact ⟨ℱ_found, hmem_search, hℱ', hc',
    ⟨toLinerEquivOfLineFamilyEq hℱ (fun B hB => hcard B hB ▸ hk) hℱ' hc' hline⟩⟩

end SearchCompleteness

end GSpace
