import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import LeanGeom.Papers.DiffFamily.Completeness
import LeanGeom.Papers.GSpace.BaseBlock
import LeanGeom.Papers.GSpace.Minimality

/-!
# Canonical Base-Hull Chains for Minimized Difference Families (§4)

Formalization of Theorem 4.1 of I. Hetman, T. Banakh, A. Ravsky,
*Algorithms for constructing Steiner systems on finite G-spaces*.

## Main definitions
- `GSpace.pairLexLe`, `GSpace.minPairLex`: lexicographic order and minimum on `X × X`.
- `GSpace.hullChainStep`, `GSpace.hullChain`: canonical base-hull chain
  `B_{i,j} = ⟨B_{i,j-1} ∪ {min(B_i \ B_{i,j-1})}⟩`.

## Main theorems
- `GSpace.min_pair_mem_minimal`: if `(a, b) = min (X²_≠ \ Δ)` lies in `ΔB` for a
  minimal base block `B` with `ΔB ∩ Δ = ∅`, then `a < b`, `a, b ∈ B`, and every
  `x ∈ B \ {a}` satisfies `b ≤ x`.
- `GSpace.min_pair_forces_lex_lt`: the block covering `(a, b) = min (X²_≠ \ Δ)` is
  lexicographically smallest among all remaining blocks.
- `GSpace.exists_hullChain`: every base block `S ⊆ T` extends to `T` via `hullChain`.
- `GSpace.minimized_diffFamily_hull_chain` (Theorem 4.1): every block `B_i` of a
  lexicographically ordered, minimized `k`-difference family (`k ≥ 2`) is reached
  by `hullChain` from `{a_i, b_i}` where `(a_i, b_i) = min (X²_≠ \ ⋃_{j < i} ΔB_j)`.
-/

namespace GSpace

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

/-- If `(a, b)` is the lex-minimal pair in `X²_≠ \ Δ` with `a < b` and `{a, b} ⊆ B_r`,
then `B_r <_{lex} B_s` for any other block `B_s` (`|B_s| ≥ 2`) disjoint from `Δ` and `ΔB_r`. -/
theorem min_pair_forces_lex_lt {Δ : Finset (X × X)} {B_r B_s : Finset X} {a b : X}
    (hab_min : ∀ u v : X, u ≠ v → (u, v) ∉ Δ → pairLexLe (a, b) (u, v))
    (hab_lt : a < b)
    (ha_r : a ∈ B_r) (hb_r : b ∈ B_r)
    (hcard_r : 2 ≤ B_r.card) (hdisj_r : Disjoint (diffSet G B_r) Δ)
    (hcard_s : 2 ≤ B_s.card) (hdisj_s : Disjoint (diffSet G B_s) Δ)
    (hdisj_rs : Disjoint (diffSet G B_r) (diffSet G B_s)) :
    DiffFamily.finsetLexLt B_r B_s := by
  have hle_a : ∀ (C : Finset X), 2 ≤ C.card → Disjoint (diffSet G C) Δ →
      ∀ x ∈ C, a ≤ x := by
    intro C hcard hdisj x hx
    have h2 : 1 < C.card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨u, hu, v, hv, huv⟩
    have hex : ∃ y ∈ C, x ≠ y := by
      by_cases hxu : x = u
      · exact ⟨v, hv, hxu ▸ huv⟩
      · exact ⟨u, hu, hxu⟩
    rcases hex with ⟨y, hy, hxy⟩
    have hxy_notΔ : (x, y) ∉ Δ := Finset.disjoint_left.mp hdisj
      ((mem_diffSet G).mpr ⟨1, x, hx, y, hy, hxy, one_smul G x, one_smul G y⟩)
    rcases hab_min x y hxy hxy_notΔ with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq
  have hle_b : ∀ (C : Finset X), Disjoint (diffSet G C) Δ →
      a ∈ C → ∀ x ∈ C, x ≠ a → b ≤ x := by
    intro C hdisj haC x hx hxa
    have hax_notΔ : (a, x) ∉ Δ := Finset.disjoint_left.mp hdisj
      ((mem_diffSet G).mpr ⟨1, a, haC, x, hx, hxa.symm, one_smul G a, one_smul G x⟩)
    rcases hab_min a x hxa.symm hax_notΔ with hlt | ⟨_, hle⟩
    · exact absurd hlt (lt_irrefl a)
    · exact hle
  by_cases ha_s : a ∈ B_s
  · have hb_s : b ∉ B_s := by
      intro hb_s
      have hd_r : (a, b) ∈ diffSet G B_r :=
        (mem_diffSet G).mpr ⟨1, a, ha_r, b, hb_r, hab_lt.ne, one_smul G a, one_smul G b⟩
      have hd_s : (a, b) ∈ diffSet G B_s :=
        (mem_diffSet G).mpr ⟨1, a, ha_s, b, hb_s, hab_lt.ne, one_smul G a, one_smul G b⟩
      exact Finset.disjoint_left.mp hdisj_rs hd_r hd_s
    refine ⟨b, hb_r, hb_s, fun y hy => ?_⟩
    by_cases hya : y = a
    · subst hya; exact iff_of_true ha_r ha_s
    · constructor
      · intro hyr; exact absurd hy (not_lt_of_ge (hle_b B_r hdisj_r ha_r y hyr hya))
      · intro hys; exact absurd hy (not_lt_of_ge (hle_b B_s hdisj_s ha_s y hys hya))
  · refine ⟨a, ha_r, ha_s, fun y hy => ?_⟩
    constructor
    · intro hyr; exact absurd hy (not_lt_of_ge (hle_a B_r hcard_r hdisj_r y hyr))
    · intro hys; exact absurd hy (not_lt_of_ge (hle_a B_s hcard_s hdisj_s y hys))

end MinPairForcing

section HullChain

variable (G : Type*) {X : Type*} [Group G] [Fintype G] [MulAction G X]
variable [Fintype X] [LinearOrder X] [DecidableEq X]

/-- One step of the canonical base-hull chain towards `T`:
adjoin `min (T \ S)` and take the base hull. -/
def hullChainStep (T S : Finset X) : Finset X :=
  if h : (T \ S).Nonempty then
    baseHull G (insert ((T \ S).min' h) S)
  else S

/-- `j`-th term of the canonical base-hull chain starting from `S` towards `T`. -/
def hullChain (T : Finset X) : ℕ → Finset X → Finset X
  | 0, S => S
  | j + 1, S => hullChain T j (hullChainStep G T S)

/-- Every base block `S ⊆ T` extends to `T` via a strictly increasing chain of base blocks
generated by adjoining `min (T \ B_j)` and taking the base hull. -/
theorem exists_hullChain {T S : Finset X}
    (hT : IsBaseBlock G T) (hS : IsBaseBlock G S) (hsub : S ⊆ T) :
    ∃ m : ℕ,
      m ≤ (T \ S).card ∧
      hullChain G T m S = T ∧
      (∀ j ≤ m, IsBaseBlock G (hullChain G T j S)) ∧
      (∀ j < m, hullChain G T j S ⊂ hullChain G T (j + 1) S) ∧
      (∀ j < m, ∃ hne : (T \ hullChain G T j S).Nonempty,
        hullChain G T (j + 1) S =
          baseHull G (insert ((T \ hullChain G T j S).min' hne) (hullChain G T j S))) := by
  suffices ∀ d : ℕ, ∀ S : Finset X, IsBaseBlock G S → S ⊆ T → (T \ S).card ≤ d →
      ∃ m : ℕ, m ≤ (T \ S).card ∧
        hullChain G T m S = T ∧
        (∀ j ≤ m, IsBaseBlock G (hullChain G T j S)) ∧
        (∀ j < m, hullChain G T j S ⊂ hullChain G T (j + 1) S) ∧
        (∀ j < m, ∃ hne : (T \ hullChain G T j S).Nonempty,
          hullChain G T (j + 1) S =
            baseHull G (insert ((T \ hullChain G T j S).min' hne) (hullChain G T j S))) by
    exact this (T \ S).card S hS hsub le_rfl
  intro d
  induction d with
  | zero =>
    intro S hS hsub hcard
    have hST : S = T := by
      have h0 : (T \ S).card = 0 := Nat.le_zero.mp hcard
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at h0
      exact Finset.Subset.antisymm hsub h0
    refine ⟨0, Nat.zero_le _, by simpa [hullChain], ?_, ?_, ?_⟩
    · intro j hj
      rw [Nat.le_zero.mp hj]
      exact hS
    · intro j hj; exact absurd hj (Nat.not_lt_zero j)
    · intro j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ d ih =>
    intro S hS hsub hcard
    by_cases hne : (T \ S).Nonempty
    · let x := (T \ S).min' hne
      have hxR : x ∈ T \ S := Finset.min'_mem _ hne
      have hxT : x ∈ T := (Finset.mem_sdiff.mp hxR).1
      have hxNotS : x ∉ S := (Finset.mem_sdiff.mp hxR).2
      let S' := baseHull G (insert x S)
      have hstep : hullChainStep G T S = S' := dite_eq_left hne
      have hS'_base : IsBaseBlock G S' := isBaseBlock_baseHull G _
      have hS'_sub : S' ⊆ T := baseHull_min G (Finset.insert_subset hxT hsub) hT
      have hS_sub_S' : S ⊆ S' := (Finset.subset_insert x S).trans (subset_baseHull G _)
      have hxS' : x ∈ S' := subset_baseHull G _ (Finset.mem_insert_self x S)
      have hS_ssub_S' : S ⊂ S' :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub_S', fun heq => hxNotS (heq ▸ hxS')⟩
      have hsdiff_ssub : T \ S' ⊂ T \ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun y hy => ?_, fun heq => ?_⟩
        · rw [Finset.mem_sdiff] at hy ⊢
          exact ⟨hy.1, fun hyS => hy.2 (hS_sub_S' hyS)⟩
        · exact (Finset.mem_sdiff.mp (heq ▸ hxR)).2 hxS'
      have hcard' : (T \ S').card < (T \ S).card := Finset.card_lt_card hsdiff_ssub
      rcases ih S' hS'_base hS'_sub
        (by omega) with ⟨m', hm'_le, hm'_eq, hm'_base, hm'_inc, hm'_step⟩
      refine ⟨m' + 1, by omega, ?_, ?_, ?_, ?_⟩
      · simpa [hullChain, hstep] using hm'_eq
      · intro j hj
        cases j with
        | zero => exact hS
        | succ j' =>
          simpa [hullChain, hstep] using hm'_base j' (Nat.le_of_succ_le_succ hj)
      · intro j hj
        cases j with
        | zero => simpa [hullChain, hstep] using hS_ssub_S'
        | succ j' =>
          simpa [hullChain, hstep] using hm'_inc j' (Nat.lt_of_succ_lt_succ hj)
      · intro j hj
        cases j with
        | zero => exact ⟨hne, by simp [hullChain, hstep, S', x]⟩
        | succ j' =>
          simpa [hullChain, hstep] using hm'_step j' (Nat.lt_of_succ_lt_succ hj)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
      have hST : S = T := Finset.Subset.antisymm hsub hne
      refine ⟨0, Nat.zero_le _, by simpa [hullChain], ?_, ?_, ?_⟩
      · intro j hj
        rw [Nat.le_zero.mp hj]
        exact hS
      · intro j hj; exact absurd hj (Nat.not_lt_zero j)
      · intro j hj; exact absurd hj (Nat.not_lt_zero j)

/-- **Theorem 4.1**: Let `k ≥ 2` and `B : Fin n → Finset X` be a lexicographically ordered,
minimized `k`-difference family on a finite `G`-space `X`. Then for every `i : Fin n`,
letting `(a_i, b_i) = min (X²_≠ \ ⋃_{j < i} ΔB_j)`, we have `a_i < b_i`, `{a_i, b_i} ⊆ B_i`,
`b_i < x` for all `x ∈ B_i \ {a_i, b_i}`, and `hullChain G (B i) _ {a_i, b_i}` produces a
strictly increasing chain of base blocks `{a_i, b_i} ⊂ ... ⊂ B_i` of length `m_i ≤ k - 2`. -/
theorem minimized_diffFamily_hull_chain {n k : ℕ} (hk : 2 ≤ k)
    (B : Fin n → Finset X)
    (hB_base : ∀ i : Fin n, IsBaseBlock G (B i))
    (hB_min : ∀ i : Fin n, IsMinimal G (B i))
    (hB_card : ∀ i : Fin n, (B i).card = k)
    (hB_pair : Pairwise (fun i j => Disjoint (diffSet G (B i)) (diffSet G (B j))))
    (hB_cover : (Finset.univ : Finset (Fin n)).biUnion (fun i => diffSet G (B i)) =
      (Finset.univ : Finset X).offDiag)
    (hB_lex : ∀ i j : Fin n, i < j → DiffFamily.finsetLexLt (B i) (B j))
    (i : Fin n) :
    let Δ_prev := (Finset.univ.filter (fun j : Fin n => j < i)).biUnion (fun j => diffSet G (B j))
    ∃ hrem : ((Finset.univ : Finset X).offDiag \ Δ_prev).Nonempty,
      let ab := minPairLex ((Finset.univ : Finset X).offDiag \ Δ_prev) hrem
      ab.1 < ab.2 ∧
      (∀ x ∈ B i \ {ab.1, ab.2}, ab.2 < x) ∧
      ∃ m : ℕ,
        m ≤ k - 2 ∧
        hullChain G (B i) m {ab.1, ab.2} = B i ∧
        (∀ j ≤ m, IsBaseBlock G (hullChain G (B i) j {ab.1, ab.2})) ∧
        (∀ j < m, hullChain G (B i) j {ab.1, ab.2} ⊂ hullChain G (B i) (j + 1) {ab.1, ab.2}) ∧
        (∀ j < m, ∃ hne : (B i \ hullChain G (B i) j {ab.1, ab.2}).Nonempty,
          hullChain G (B i) (j + 1) {ab.1, ab.2} =
            baseHull G (insert ((B i \ hullChain G (B i) j {ab.1, ab.2}).min' hne)
              (hullChain G (B i) j {ab.1, ab.2}))) := by
  intro Δ_prev
  have hdisj_of_ge : ∀ r : Fin n, i ≤ r → Disjoint (diffSet G (B r)) Δ_prev := by
    intro r hir
    rw [Finset.disjoint_biUnion_right]
    intro j hj
    have hji : j < i := (Finset.mem_filter.mp hj).2
    exact hB_pair (ne_of_gt (lt_of_lt_of_le hji hir))
  have hrem_ne : ((Finset.univ : Finset X).offDiag \ Δ_prev).Nonempty := by
    have h2 : 1 < (B i).card := by rw [hB_card i]; omega
    rcases Finset.one_lt_card.mp h2 with ⟨u, hu, v, hv, huv⟩
    have huv_diff : (u, v) ∈ diffSet G (B i) :=
      (mem_diffSet G).mpr ⟨1, u, hu, v, hv, huv, one_smul G u, one_smul G v⟩
    refine ⟨(u, v), Finset.mem_sdiff.mpr
      ⟨?_, Finset.disjoint_left.mp (hdisj_of_ge i le_rfl) huv_diff⟩⟩
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩
  refine ⟨hrem_ne, ?_⟩
  set rem := (Finset.univ : Finset X).offDiag \ Δ_prev
  set ab := minPairLex rem hrem_ne
  have hab_rem : ab ∈ rem := minPairLex_mem rem hrem_ne
  have hab_off : ab ∈ (Finset.univ : Finset X).offDiag := (Finset.mem_sdiff.mp hab_rem).1
  have hab_notΔ : ab ∉ Δ_prev := (Finset.mem_sdiff.mp hab_rem).2
  have hab_ne : ab.1 ≠ ab.2 := (Finset.mem_offDiag.mp hab_off).2.2
  have hab_min : ∀ u v : X, u ≠ v → (u, v) ∉ Δ_prev → pairLexLe ab (u, v) := by
    intro u v huv hnotΔ
    exact minPairLex_le rem hrem_ne
      (Finset.mem_sdiff.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩,
        hnotΔ⟩)
  have hsymm : ∀ u v : X, (u, v) ∈ Δ_prev → (v, u) ∈ Δ_prev := by
    intro u v huv
    rw [Finset.mem_biUnion] at huv ⊢
    rcases huv with ⟨j, hj, hdiff⟩
    rcases (mem_diffSet G).mp hdiff with ⟨g, x, hx, y, hy, hxy, h1, h2⟩
    dsimp only at h1 h2
    exact ⟨j, hj, (mem_diffSet G).mpr ⟨g, y, hy, x, hx, hxy.symm, h2, h1⟩⟩
  have hab_cov : ab ∈ (Finset.univ : Finset (Fin n)).biUnion (fun r => diffSet G (B r)) :=
    hB_cover.symm ▸ hab_off
  rcases Finset.mem_biUnion.mp hab_cov with ⟨r, -, hab_diff⟩
  have hir : i ≤ r := by
    by_contra hlt
    push Not at hlt
    exact hab_notΔ (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hlt⟩, hab_diff⟩)
  have ⟨hab_lt, ha_r, hb_r, hB_ge⟩ :=
    min_pair_mem_minimal G hsymm hab_ne hab_notΔ hab_min (hB_card r ▸ hk)
      (hB_min r) (hdisj_of_ge r hir) hab_diff
  have hri : r = i := by
    by_contra hne
    have hir_lt : i < r := lt_of_le_of_ne hir (Ne.symm hne)
    exact DiffFamily.finsetLexLt_asymm (hB_lex i r hir_lt)
      (min_pair_forces_lex_lt G hab_min hab_lt ha_r hb_r
        (hB_card r ▸ hk) (hdisj_of_ge r hir)
        (hB_card i ▸ hk) (hdisj_of_ge i le_rfl) (hB_pair hne))
  subst hri
  have hB0_sub : ({ab.1, ab.2} : Finset X) ⊆ B r := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ha_r
    · rw [Finset.mem_singleton.mp hx2]; exact hb_r
  have hB0_base : IsBaseBlock G ({ab.1, ab.2} : Finset X) :=
    isBaseBlock_of_card_le_two G (by
      have := Finset.card_insert_le ab.1 ({ab.2} : Finset X)
      simp only [Finset.card_singleton] at this
      omega)
  have hgt_b : ∀ x ∈ B r \ {ab.1, ab.2}, ab.2 < x := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    exact lt_of_le_of_ne (hB_ge x hx.1 hx.2.1) (Ne.symm hx.2.2)
  have hcard_sdiff : (B r \ {ab.1, ab.2}).card = k - 2 := by
    have hadd : (B r \ {ab.1, ab.2}).card + ({ab.1, ab.2} : Finset X).card = (B r).card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hB0_sub]
    rw [Finset.card_pair hab_lt.ne, hB_card r] at hadd
    omega
  rcases exists_hullChain G (hB_base r) hB0_base hB0_sub with
    ⟨m, hm_le, hm_eq, hm_base, hm_inc, hm_step⟩
  exact ⟨hab_lt, hgt_b, m, hcard_sdiff ▸ hm_le, hm_eq, hm_base, hm_inc, hm_step⟩

end HullChain

end GSpace
