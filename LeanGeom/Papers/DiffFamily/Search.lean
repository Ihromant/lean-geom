import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group
import LeanGeom.Papers.DiffFamily.BaseBlock

/-!
# Backtracking Search State and `ACCEPT` Transition (§3)

Formalization of Section 3 (Algorithm 1 `ACCEPT` and its invariants) of I. Hetman,
*Algorithms for constructing difference families and Steiner systems S(2,k,v) on finite groups*.

## Main definitions
- `DiffFamily.sqrtSet`: `√A = {g ∈ G | g * g ∈ A}` (§2.1).
- `DiffFamily.SearchState`: search state `st = (B, Δ, W)`.
- `DiffFamily.accept`: Algorithm 1 (`ACCEPT(st, x)`), with the paper typo `V'` corrected to `W'`.
- `DiffFamily.IsValidExt`: exact whitelist predicate for extending `B` relative to `Δ`.
- `DiffFamily.SearchInv`: inductive invariant on `SearchState` (including the explicit
  involution-coverage precondition `∀ g, g * g = 1 → g ∈ Δ`).

## Main theorems
- `DiffFamily.accept_preserves_inv`: `accept st x` preserves `SearchInv` (exactness of `W'`
  and `Δ'`, plus `|Δ'| = |Δ| + 2 * |B|`).
- `DiffFamily.isBaseBlock_and_isFull_of_card_diffSet`: converse of Thm 2.19(4), showing that
  any block built by `accept` is a full base block.
-/

namespace DiffFamily

section Search

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- §2.1: Square root of a subset `A ⊆ G`: `√A = {g ∈ G | g² ∈ A}`. -/
def sqrtSet (A : Finset G) : Finset G :=
  Finset.univ.filter (fun g => g * g ∈ A)

@[simp]
lemma mem_sqrtSet {g : G} {A : Finset G} : g ∈ sqrtSet A ↔ g * g ∈ A := by
  simp only [sqrtSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Set product `A · B = {a * b | a ∈ A, b ∈ B}`. -/
def setMul (A B : Finset G) : Finset G :=
  A.biUnion (fun a => B.image (a * ·))

omit [Fintype G] in
@[simp]
lemma mem_setMul {y : G} {A B : Finset G} :
    y ∈ setMul A B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = y := by
  simp only [setMul, Finset.mem_biUnion, Finset.mem_image]

/-- Search state `st = (B, Δ, W)` for Algorithm 1 & 2. -/
structure SearchState (G : Type*) where
  B : Finset G
  Δ : Finset G
  W : Finset G

instance {G : Type*} [DecidableEq G] : DecidableEq (SearchState G) := fun a b =>
  match a, b with
  | ⟨B₁, Δ₁, W₁⟩, ⟨B₂, Δ₂, W₂⟩ =>
    if hB : B₁ = B₂ then
      if hΔ : Δ₁ = Δ₂ then
        if hW : W₁ = W₂ then
          isTrue (by subst hB; subst hΔ; subst hW; rfl)
        else isFalse (fun h => hW (by cases h; rfl))
      else isFalse (fun h => hΔ (by cases h; rfl))
    else isFalse (fun h => hB (by cases h; rfl))

/-- Algorithm 1 (`ACCEPT`): extend block `B` by `x`, updating `Δ` and whitelist `W`. -/
def accept (st : SearchState G) (x : G) : SearchState G :=
  let B' := insert x st.B
  let newDiffs := st.B.image (fun val => val⁻¹ * x) ∪ st.B.image (fun val => x⁻¹ * val)
  let Δ' := st.Δ ∪ newDiffs
  let forbidden :=
    st.B.biUnion (fun val =>
      let d := val⁻¹ * x
      let od := x⁻¹ * val
      leftTrans val (sqrtSet {d}) ∪
      leftTrans x (sqrtSet {od}) ∪
      rightTrans B' d ∪
      rightTrans B' od) ∪
    leftTrans x Δ'
  ⟨B', Δ', st.W \ forbidden⟩

/-- Exact whitelist condition for `y` to be a valid next element for `(B, Δ)`. -/
def IsValidExt (B Δ : Finset G) (y : G) : Prop :=
  (∀ b ∈ B, b⁻¹ * y ∉ Δ) ∧
  (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁⁻¹ * y ≠ y⁻¹ * b₂)

/-- Inductive invariant maintained by `accept` during `SEARCH`. -/
structure SearchInv (st : SearchState G) : Prop where
  one_mem_Δ : (1 : G) ∈ st.Δ
  Δ_symm : ∀ g ∈ st.Δ, g⁻¹ ∈ st.Δ
  involution_mem_Δ : ∀ g : G, g * g = 1 → g ∈ st.Δ
  diffSet_subset_Δ : diffSet st.B ⊆ st.Δ
  W_eq : ∀ y : G, y ∈ st.W ↔ IsValidExt st.B st.Δ y

lemma mem_leftTrans_sqrtSet_singleton {a b y : G} :
    y ∈ leftTrans a (sqrtSet {a⁻¹ * b}) ↔ a⁻¹ * y = y⁻¹ * b := by
  simp only [mem_leftTrans, mem_sqrtSet, Finset.mem_singleton]
  constructor
  · intro h
    have h1 : a⁻¹ * y * (a⁻¹ * y) = a⁻¹ * b := h
    have h2 : y * (a⁻¹ * y) = b := by
      rw [mul_assoc] at h1
      exact mul_left_cancel h1
    calc a⁻¹ * y = y⁻¹ * (y * (a⁻¹ * y)) := by group
      _ = y⁻¹ * b := by rw [h2]
  · intro h
    calc a⁻¹ * y * (a⁻¹ * y) = a⁻¹ * y * (y⁻¹ * b) := by rw [h]
      _ = a⁻¹ * b := by group

lemma mem_sqrtSet_singleton_iff {a b y : G} :
    a⁻¹ * y ∈ sqrtSet {a⁻¹ * b} ↔ a⁻¹ * y = y⁻¹ * b := by
  simpa [mem_leftTrans] using (mem_leftTrans_sqrtSet_singleton (a := a) (b := b) (y := y))

/-- Algorithm 1 (`ACCEPT`) preserves `SearchInv` when `x ∈ st.W`. -/
theorem accept_preserves_inv {st : SearchState G} (hst : SearchInv st) {x : G} (hx : x ∈ st.W) :
    SearchInv (accept st x) := by
  have hxValid : IsValidExt st.B st.Δ x := (hst.W_eq x).mp hx
  set B' := insert x st.B
  set newDiffs := st.B.image (fun val => val⁻¹ * x) ∪ st.B.image (fun val => x⁻¹ * val)
  set Δ' := st.Δ ∪ newDiffs
  have hmem_newDiffs : ∀ d, d ∈ newDiffs ↔ ∃ val ∈ st.B, d = val⁻¹ * x ∨ d = x⁻¹ * val := by
    intro d
    simp only [newDiffs, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨val, hval, rfl⟩ | ⟨val, hval, rfl⟩)
      · exact ⟨val, hval, Or.inl rfl⟩
      · exact ⟨val, hval, Or.inr rfl⟩
    · rintro ⟨val, hval, rfl | rfl⟩
      · exact Or.inl ⟨val, hval, rfl⟩
      · exact Or.inr ⟨val, hval, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_union_left _ hst.one_mem_Δ
  · intro g hg
    rcases Finset.mem_union.mp hg with hgΔ | hgNew
    · exact Finset.mem_union_left _ (hst.Δ_symm g hgΔ)
    · apply Finset.mem_union_right
      rcases (hmem_newDiffs g).mp hgNew with ⟨val, hval, rfl | rfl⟩
      · exact (hmem_newDiffs _).mpr ⟨val, hval, Or.inr (by group)⟩
      · exact (hmem_newDiffs _).mpr ⟨val, hval, Or.inl (by group)⟩
  · intro g hsq
    exact Finset.mem_union_left _ (hst.involution_mem_Δ g hsq)
  · intro d hd
    rcases mem_diffSet.mp hd with ⟨a, ha, c, hc, hne, rfl⟩
    rcases Finset.mem_insert.mp ha with rfl | haB <;>
    rcases Finset.mem_insert.mp hc with rfl | hcB
    · exact absurd rfl hne
    · exact Finset.mem_union_right _ ((hmem_newDiffs _).mpr ⟨c, hcB, Or.inr rfl⟩)
    · exact Finset.mem_union_right _ ((hmem_newDiffs _).mpr ⟨a, haB, Or.inl rfl⟩)
    · exact Finset.mem_union_left _
        (hst.diffSet_subset_Δ (mem_diffSet.mpr ⟨a, haB, c, hcB, hne, rfl⟩))
  · intro y
    simp only [accept, Finset.mem_sdiff, hst.W_eq, IsValidExt, Finset.mem_union,
      Finset.mem_biUnion, mem_leftTrans, mem_rightTrans, mem_sqrtSet_singleton_iff]
    constructor
    · rintro ⟨⟨hBΔ, hBsq⟩, hnotforb⟩
      push Not at hnotforb
      rcases hnotforb with ⟨hforbB, hxΔ'⟩
      refine ⟨?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hbB
        · push Not; exact hxΔ'
        · rintro (hΔ | h1 | h2)
          · exact hBΔ b hbB hΔ
          · rcases Finset.mem_image.mp h1 with ⟨val, hval, hd⟩
            have h3 := (hforbB val hval).1.2
            apply h3
            have : y * (val⁻¹ * x)⁻¹ = b := by
              calc y * (val⁻¹ * x)⁻¹ = y * (b⁻¹ * y)⁻¹ := by rw [hd]
                _ = b := by group
            rw [this]
            exact Finset.mem_insert_of_mem hbB
          · rcases Finset.mem_image.mp h2 with ⟨val, hval, hd⟩
            have h4 := (hforbB val hval).2
            apply h4
            have : y * (x⁻¹ * val)⁻¹ = b := by
              calc y * (x⁻¹ * val)⁻¹ = y * (b⁻¹ * y)⁻¹ := by rw [hd]
                _ = b := by group
            rw [this]
            exact Finset.mem_insert_of_mem hbB
      · intro b₁ hb₁ b₂ hb₂ hne
        rcases Finset.mem_insert.mp hb₁ with rfl | hb₁B <;>
        rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
        · exact absurd rfl hne
        · exact (hforbB b₂ hb₂B).1.1.2
        · exact (hforbB b₁ hb₁B).1.1.1
        · exact hBsq b₁ hb₁B b₂ hb₂B hne
    · rintro ⟨hB'Δ', hB'sq⟩
      have hxnotB : x ∉ st.B := fun hxB => hxValid.1 x hxB (by simpa using hst.one_mem_Δ)
      refine ⟨⟨fun b hb hΔ => hB'Δ' b (Finset.mem_insert_of_mem hb) (Or.inl hΔ),
        fun b₁ hb₁ b₂ hb₂ hne =>
          hB'sq b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne⟩, ?_⟩
      push Not
      refine ⟨fun val hval => ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact hB'sq val (Finset.mem_insert_of_mem hval) x (Finset.mem_insert_self x st.B)
          (fun h => hxnotB (h ▸ hval))
      · exact hB'sq x (Finset.mem_insert_self x st.B) val (Finset.mem_insert_of_mem hval)
          (fun h => hxnotB (h.symm ▸ hval))
      · intro hmem
        have hb := hB'Δ' (y * (val⁻¹ * x)⁻¹) hmem
        apply hb
        have : (y * (val⁻¹ * x)⁻¹)⁻¹ * y = val⁻¹ * x := by group
        rw [this]
        exact Or.inr (Or.inl (Finset.mem_image_of_mem _ hval))
      · intro hmem
        have hb := hB'Δ' (y * (x⁻¹ * val)⁻¹) hmem
        apply hb
        have : (y * (x⁻¹ * val)⁻¹)⁻¹ * y = x⁻¹ * val := by group
        rw [this]
        exact Or.inr (Or.inr (Finset.mem_image_of_mem _ hval))
      · have h := hB'Δ' x (Finset.mem_insert_self x st.B)
        push Not at h
        exact h

omit [Fintype G] in
/-- Converse of Thm 2.19(4): A nonempty subset `B` with `|ΔB| = |B| * (|B| - 1)` is a full
base block. -/
theorem isBaseBlock_and_isFull_of_card_diffSet {B : Finset G} (hB : B.Nonempty)
    (hcard : (diffSet B).card = B.card * (B.card - 1)) :
    IsBaseBlock B ∧ IsFull B := by
  have hoff : B.offDiag.card = (diffSet B).card := by
    rw [hcard, Finset.offDiag_card]
    cases h : B.card with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
  have hinj : Set.InjOn (fun p : G × G => p.1⁻¹ * p.2) (B.offDiag : Set (G × G)) :=
    Finset.injOn_of_card_image_eq hoff.symm
  have htriv : ∀ g : G, 1 < (B ∩ leftTrans g B).card → g = 1 := by
    intro g hgt
    rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
    rw [Finset.mem_inter, mem_leftTrans] at hx hy
    have hp : (x, y) ∈ (B.offDiag : Set (G × G)) := by
      simp only [Finset.mem_coe, Finset.mem_offDiag]
      exact ⟨hx.1, hy.1, hxy⟩
    have hq : (g⁻¹ * x, g⁻¹ * y) ∈ (B.offDiag : Set (G × G)) := by
      simp only [Finset.mem_coe, Finset.mem_offDiag]
      exact ⟨hx.2, hy.2, fun h => hxy (mul_left_cancel h)⟩
    have heq : x⁻¹ * y = (g⁻¹ * x)⁻¹ * (g⁻¹ * y) := by group
    have hpq := hinj hp hq heq
    have hx_eq : x = g⁻¹ * x := congrArg Prod.fst hpq
    exact inv_eq_one.mp (mul_eq_right.mp hx_eq.symm)
  refine ⟨⟨hB, fun g hgt => by rw [htriv g hgt, leftTrans_one]⟩, ?_⟩
  ext g
  simp only [mem_stabilizer, Subgroup.mem_bot]
  constructor
  · intro hg
    by_cases h1 : B.card ≤ 1
    · -- Wait: if |B| = 1, gB = B implies g = 1 directly!
      rcases hB with ⟨b, hb⟩
      have hgb : g * b ∈ B := by
        rw [← hg, mem_leftTrans, inv_mul_cancel_left]
        exact hb
      have heq : g * b = b := by
        by_contra hne
        have : 1 < B.card := Finset.one_lt_card.mpr ⟨g * b, hgb, b, hb, hne⟩
        omega
      exact mul_eq_right.mp heq
    · have hgt : 1 < (B ∩ leftTrans g B).card := by
        rw [hg, Finset.inter_self]
        omega
      exact htriv g hgt
  · rintro rfl
    exact leftTrans_one B

end Search

end DiffFamily
