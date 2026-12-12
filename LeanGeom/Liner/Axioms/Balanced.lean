import LeanGeom.Liner.Axioms.Parallelity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Liners (§3.3)

`κ`-balanced and balanced liners (`IsKBalancedWith`, `IsKBalanced`, `IsBalanced`),
Proposition 3.3.3, incidence equations and divisibility (Theorem 3.3.4, Remark 3.3.5),
plane cardinality and `κ`-parallelity (Theorems 3.3.8, 3.3.10, Proposition 3.3.9,
Corollary 3.3.12), Propositions 3.3.14–3.3.15, Theorem 3.3.16, Proposition 3.3.18,
Theorem 3.3.19 (`affineOrder`), Propositions 3.3.24–3.3.25, Corollaries 3.3.26, 3.3.28–3.3.29,
Exercise 3.3.30, and `HasProjectiveOrder` (Remark 3.3.33).
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 3.3. Balanced liners -/

/-- Definition 3.3.1 (1): `X` is `κ`-balanced with `|X|_κ = μ`. -/
def IsKBalancedWith (X : Type u) [Liner X] (κ μ : Cardinal.{u}) : Prop :=
  ∀ A : Set X, IsFlat A → rank A = κ → #A = μ

/-- Definition 3.3.1 (2): `X` is `κ`-balanced. -/
def IsKBalanced (X : Type u) [Liner X] (κ : Cardinal.{u}) : Prop :=
  ∃ μ : Cardinal.{u}, IsKBalancedWith X κ μ

/-- Definition 3.3.1 (3): `X` is balanced if it is `κ`-balanced for every cardinal `κ`. -/
def IsBalanced (X : Type u) [Liner X] : Prop :=
  ∀ κ : Cardinal.{u}, IsKBalanced X κ

/-- Remark 3.3.2 (1): Every liner is `1`-balanced with `|X|_1 = 1`. -/
lemma isKBalancedWith_one : IsKBalancedWith X 1 1 := by
  intro A _ hrank
  rcases exists_set_mk_eq_rank A with ⟨B, hAB, hBmk⟩
  have hBflat : IsFlat B := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · exact isFlat_empty
    · have hBsing : B = {b} := Set.ext fun x =>
        ⟨fun hx => Cardinal.mk_le_one_iff_set_subsingleton.mp (le_of_eq (hBmk.trans hrank)) hx hb,
         fun hx => hx ▸ hb⟩
      rw [hBsing]
      exact isFlat_singleton b
  rw [flatHull_eq_self hBflat] at hAB
  exact le_antisymm ((Cardinal.mk_le_mk_of_subset hAB).trans (hBmk.trans hrank).le)
    (hrank ▸ rank_le_mk A)

/-- Remark 3.3.2 (2): `X` is `2`-balanced with `|X|_2 = μ` iff every line has cardinality `μ`. -/
lemma isKBalancedWith_two_iff (μ : Cardinal.{u}) :
    IsKBalancedWith X 2 μ ↔ ∀ L : Set X, IsLine L → #L = μ := by
  constructor
  · intro h L hL
    have ⟨hflat, hrank⟩ := (isLine_iff_isFlat_and_rank_eq_two L).mp hL
    exact h L hflat hrank
  · intro h A hA hrank
    exact h A ((isLine_iff_isFlat_and_rank_eq_two A).mpr ⟨hA, hrank⟩)

lemma IsKBalancedWith.mk_line {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ)
    {L : Set X} (hL : IsLine L) : #L = μ :=
  (isKBalancedWith_two_iff μ).mp h2 L hL

lemma IsKBalancedWith.mk_line_pair {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ)
    {a b : X} (hab : a ≠ b) : #(line a b) = μ :=
  h2.mk_line ⟨a, b, hab, rfl⟩

lemma two_le_of_isKBalancedWith_two_of_isLine {μ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 μ) {L : Set X} (hL : IsLine L) :
    (2 : Cardinal.{u}) ≤ μ :=
  h2.mk_line hL ▸ hL.two_le_mk

lemma line_eq_pair_of_isKBalancedWith_two_lt_three {μ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 μ) (hμ : μ < 3) (a b : X) :
    line a b = {a, b} := by
  by_cases hab : a = b
  · subst hab; simp [line_self]
  · by_contra hne
    rcases exists_third_point_of_line_ne_pair hne with ⟨c, hc, hca, hcb⟩
    have hsub : ({a, b, c} : Set X) ⊆ line a b := by
      rintro w (rfl | rfl | rfl)
      · exact refl_left w b
      · exact refl_right a w
      · exact hc
    have h3le : (3 : Cardinal.{u}) ≤ μ := by
      rw [← h2.mk_line_pair hab]
      exact mk_triple_eq_three hab hca.symm hcb.symm ▸ Cardinal.mk_le_mk_of_subset hsub
    exact not_lt_of_ge h3le hμ

lemma line_eq_pair_of_isKBalanced_two_of_not_isLong_three
    (h2 : IsKBalanced X 2) (hnot3 : ¬ IsLong X 3) (a b : X) :
    line a b = {a, b} := by
  rcases h2 with ⟨μ, h2⟩
  unfold IsLong at hnot3; push Not at hnot3
  rcases hnot3 with ⟨L₀, hL₀, hlt3⟩
  exact line_eq_pair_of_isKBalancedWith_two_lt_three h2 (h2.mk_line hL₀ ▸ hlt3) a b

lemma isFlat_of_forall_line_eq_pair (h : ∀ u v : X, line u v = {u, v}) (A : Set X) :
    IsFlat A := fun u hu v hv z hz => by
  rw [h u v] at hz
  rcases hz with rfl | rfl <;> assumption

/-- The family of all lines in `X`. -/
def allLines (X : Type u) [Liner X] : Set (Set X) :=
  {L : Set X | IsLine L}

/-- The family of all lines contained in `F` that pass through `x`. -/
def linesInThrough (F : Set X) (x : X) : Set (Set X) :=
  {L : Set X | IsLine L ∧ x ∈ L ∧ L ⊆ F}

lemma Concurrent.symm {L₁ L₂ : Set X} (h : Concurrent L₁ L₂) : Concurrent L₂ L₁ := by
  rcases h with ⟨h₁, h₂, o, ⟨ho₁, ho₂⟩, huniq⟩
  exact ⟨h₂, h₁, o, ⟨ho₂, ho₁⟩, fun y ⟨hy₂, hy₁⟩ => huniq y ⟨hy₁, hy₂⟩⟩

lemma Concurrent.ne {L₁ L₂ : Set X} (h : Concurrent L₁ L₂) : L₁ ≠ L₂ := by
  rintro rfl
  rcases h with ⟨⟨a, b, hab, rfl⟩, _, _, _, huniq⟩
  exact hab ((huniq a ⟨refl_left a b, refl_left a b⟩).trans
    (huniq b ⟨refl_right a b, refl_right a b⟩).symm)

lemma Concurrent.exists_mem_not_mem {L₁ L₂ : Set X} (h : Concurrent L₁ L₂) :
    ∃ x ∈ L₁, x ∉ L₂ := by
  rcases h with ⟨hL₁, _, o, _, huniq⟩
  rcases hL₁.exists_ne o with ⟨x, hx, hxo⟩
  exact ⟨x, hx, fun hx₂ => hxo (huniq x ⟨hx, hx₂⟩)⟩

lemma Concurrent.isPlane_flatHull_union {L₁ L₂ : Set X} (h : Concurrent L₁ L₂) :
    IsPlane (flatHull (L₁ ∪ L₂)) := by
  rcases h.exists_mem_not_mem with ⟨x, hx₁, hx₂⟩
  rcases h with ⟨hL₁, hL₂, o, ⟨ho₁, ho₂⟩, _⟩
  have hPeq : flatHull (L₁ ∪ L₂) = flatHull (insert x L₂) := by
    apply Subset.antisymm
    · refine flatHull_minimal (isFlat_flatHull _)
        (union_subset ?_ (Subset.trans (subset_insert x L₂) (subset_flatHull _)))
      rw [← hL₁.line_eq ho₁ hx₁ (fun h => hx₂ (h ▸ ho₂))]
      exact isFlat_flatHull _ o (subset_flatHull _ (Or.inr ho₂)) x (subset_flatHull _ (Or.inl rfl))
    · exact flatHull_mono (insert_subset (Or.inl hx₁) subset_union_right)
  exact hPeq ▸ isPlane_flatHull_insert hL₂ hx₂

lemma mk_eq_of_concurrent_eq
    (hconc : ∀ {L Λ : Set X}, Concurrent L Λ → #L = #Λ)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) : #L = #Λ := by
  have hinter : ∀ {A B : Set X}, IsLine A → IsLine B → (A ∩ B).Nonempty → #A = #B := by
    intro A B hA hB hAB
    by_cases hEq : A = B
    · rw [hEq]
    · exact hconc (Concurrent.of_inter_nonempty_ne hA hB hEq hAB)
  by_cases hAB : (L ∩ Λ).Nonempty
  · exact hinter hL hΛ hAB
  · rcases hL with ⟨a, w₁, haw₁, rfl⟩
    rcases hΛ with ⟨b, w₂, hbw₂, rfl⟩
    have hab : a ≠ b := fun h => by
      subst h
      exact hAB ⟨a, refl_left a w₁, refl_left a w₂⟩
    have hM : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    exact (hinter ⟨a, w₁, haw₁, rfl⟩ hM
        ⟨a, refl_left a w₁, refl_left a b⟩).trans
      (hinter hM ⟨b, w₂, hbw₂, rfl⟩
        ⟨b, refl_right a b, refl_left b w₂⟩)

lemma isKBalanced_two_of_concurrent_eq
    (hconc : ∀ {L Λ : Set X}, Concurrent L Λ → #L = #Λ) : IsKBalanced X 2 := by
  by_cases hexL : ∃ L : Set X, IsLine L
  · rcases hexL with ⟨L₀, hL₀⟩
    exact ⟨#L₀, (isKBalancedWith_two_iff #L₀).mpr fun L hL => mk_eq_of_concurrent_eq hconc hL hL₀⟩
  · push Not at hexL
    exact ⟨0, (isKBalancedWith_two_iff 0).mpr fun L hL => (hexL L hL).elim⟩

/-! ### Flat-subliner transfer helpers -/

lemma val_image_line_of_isFlat {F : Set X} (hF : IsFlat F) (a b : F) :
    Subtype.val '' (line a b : Set F) = line a.1 b.1 := by
  ext z
  exact ⟨by rintro ⟨_, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, hF a.1 a.2 b.1 b.2 hz⟩, hz, rfl⟩⟩

lemma mk_line_subliner_of_isFlat {F : Set X} (hF : IsFlat F) (a b : F) :
    #(line a b : Set F) = #(line a.1 b.1) := by
  rw [← val_image_line_of_isFlat hF a b, Cardinal.mk_image_eq Subtype.val_injective]

lemma IsKBalancedWith.subliner_two {μ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ)
    {F : Set X} (hF : IsFlat F) : IsKBalancedWith F 2 μ := by
  rw [isKBalancedWith_two_iff]
  rintro _ ⟨a, b, hab, rfl⟩
  rw [mk_line_subliner_of_isFlat hF a b]
  exact (isKBalancedWith_two_iff μ).mp h2 _ ⟨a.1, b.1, fun h => hab (Subtype.ext h), rfl⟩

/-- Proposition 3.3.3: A liner `X` is `2`-balanced iff every plane in `X` is `2`-balanced. -/
theorem isKBalanced_two_iff_forall_isPlane_isKBalanced_two :
    IsKBalanced X 2 ↔ ∀ P : Set X, IsPlane P → IsKBalanced P 2 := by
  constructor
  · rintro ⟨μ, h2⟩ P hP
    exact ⟨μ, h2.subliner_two hP.1⟩
  · intro hPlanes
    by_cases hexL : ∃ L : Set X, IsLine L
    · rcases hexL with ⟨L₀, hL₀⟩
      refine ⟨#L₀, (isKBalancedWith_two_iff #L₀).mpr fun L hL => ?_⟩
      by_cases hEq : L = L₀
      · rw [hEq]
      · rcases hL.exists_mem_not_mem_of_ne hL₀ hEq with ⟨x, hxL, hxL₀⟩
        rcases hL₀.exists_mem_not_mem_of_ne hL (Ne.symm hEq) with ⟨y, hyL₀, hyL⟩
        have hline_eq_in : ∀ {M : Set X} {p : X}, IsLine M → p ∉ M →
            ∀ {q : X}, q ∈ M → #M = #(line q p) := by
          intro M p hM hpM q hqM
          have hP : IsPlane (flatHull (insert p M)) := isPlane_flatHull_insert hM hpM
          rcases hPlanes _ hP with ⟨μ, hP2⟩
          rcases hM with ⟨a, b, hab, rfl⟩
          have haP : a ∈ flatHull (insert p (line a b)) :=
            subset_flatHull _ (Or.inr (refl_left a b))
          have hbP : b ∈ flatHull (insert p (line a b)) :=
            subset_flatHull _ (Or.inr (refl_right a b))
          have hqP : q ∈ flatHull (insert p (line a b)) := subset_flatHull _ (Or.inr hqM)
          have hpP : p ∈ flatHull (insert p (line a b)) := subset_flatHull _ (Or.inl rfl)
          have h1 : #(line a b) = μ := by
            rw [← mk_line_subliner_of_isFlat hP.1 ⟨a, haP⟩ ⟨b, hbP⟩]
            exact hP2.mk_line_pair (fun h => hab (congrArg Subtype.val h))
          have h2 : #(line q p) = μ := by
            rw [← mk_line_subliner_of_isFlat hP.1 ⟨q, hqP⟩ ⟨p, hpP⟩]
            exact hP2.mk_line_pair (fun h => hpM (Subtype.mk.inj h ▸ hqM))
          exact h1.trans h2.symm
        calc #L = #(line x y) := hline_eq_in hL hyL hxL
          _ = #(line y x) := by rw [line_comm]
          _ = #L₀ := (hline_eq_in hL₀ hxL₀ hyL₀).symm
    · push Not at hexL
      exact ⟨0, (isKBalancedWith_two_iff 0).mpr fun L hL => (hexL L hL).elim⟩

lemma IsProjective.subliner (hProj : IsProjective X) {F : Set X} (hF : IsFlat F) :
    IsProjective F := by
  intro o x y q hq v ⟨hv, hvq⟩
  rcases hProj o.1 x.1 y.1 q.1 hq v.1 ⟨hv, fun h => hvq (Subtype.ext h)⟩ with ⟨w, hw1, hw2⟩
  exact ⟨⟨w, hF o.1 o.2 x.1 x.2 hw2⟩, hw1, hw2⟩

def allLinesSublinerEquiv {F : Set X} (hF : IsFlat F) :
    allLines F ≃ {L : Set X | IsLine L ∧ L ⊆ F} where
  toFun L := ⟨Subtype.val '' L.1, by
    rcases L.2 with ⟨a, b, hab, hLab⟩
    exact ⟨⟨a.1, b.1, fun h => hab (Subtype.ext h), hLab ▸ val_image_line_of_isFlat hF a b⟩,
      by rintro _ ⟨w, _, rfl⟩; exact w.2⟩⟩
  invFun := fun ⟨L, hL, hLF⟩ => ⟨Subtype.val ⁻¹' L, by
    rcases hL with ⟨a, b, hab, rfl⟩
    exact ⟨⟨a, hLF (refl_left a b)⟩, ⟨b, hLF (refl_right a b)⟩,
      fun h => hab (congrArg Subtype.val h), rfl⟩⟩
  left_inv L := Subtype.ext (Set.preimage_image_eq L.1 Subtype.val_injective)
  right_inv L := Subtype.ext (Set.image_preimage_eq_iff.mpr
    (by rw [Subtype.range_coe_subtype]; exact L.2.2))

lemma mk_allLines_subliner_of_isFlat {F : Set X} (hF : IsFlat F) :
    #(allLines F) = #{L : Set X | IsLine L ∧ L ⊆ F} :=
  Cardinal.mk_congr (allLinesSublinerEquiv hF)

lemma mk_linesInThrough_subliner_of_isFlat {F : Set X} (hF : IsFlat F) (x : F) :
    #(linesInThrough (Set.univ : Set F) x) = #(linesInThrough F x.1) := by
  let e := allLinesSublinerEquiv hF
  refine Cardinal.mk_congr
    { toFun := fun L => ⟨(e ⟨L.1, L.2.1⟩).1, (e ⟨L.1, L.2.1⟩).2.1, ⟨x, L.2.2.1, rfl⟩,
        (e ⟨L.1, L.2.1⟩).2.2⟩
      invFun := fun L => ⟨(e.symm ⟨L.1, L.2.1, L.2.2.2⟩).1, (e.symm ⟨L.1, L.2.1, L.2.2.2⟩).2,
        L.2.2.1, subset_univ _⟩
      left_inv := fun L => Subtype.ext (Set.preimage_image_eq L.1 Subtype.val_injective)
      right_inv := fun L => Subtype.ext (Set.image_preimage_eq_iff.mpr
        (by rw [Subtype.range_coe_subtype]; exact L.2.2.2)) }

lemma rank_univ_subliner_of_isFlat {F : Set X} (hF : IsFlat F)
    (hEx : HasKExchange X (rank F)) :
    rank (Set.univ : Set F) = rank F := by
  have hval_flat : ∀ B : Set F, Subtype.val '' flatHull B = flatHull (Subtype.val '' B) := by
    intro B
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      have hpre : IsFlat (Subtype.val ⁻¹' flatHull (Subtype.val '' B) : Set F) :=
        fun x hx y hy z hz => isFlat_flatHull _ x.1 hx y.1 hy hz
      exact flatHull_minimal hpre (fun u hu => subset_flatHull _ ⟨u, hu, rfl⟩) hw
    · refine flatHull_minimal ?_ (Set.image_mono (subset_flatHull B))
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
      exact ⟨⟨z, hF x.1 x.2 y.1 y.2 hz⟩, isFlat_flatHull B x hx y hy hz, rfl⟩
  apply le_antisymm
  · rcases exists_subset_mk_eq_rank hEx (le_refl (rank F)) with ⟨A', hA'F, hA'mk, hFspan⟩
    let C : Set F := Subtype.val ⁻¹' A'
    have hC_img : Subtype.val '' C = A' :=
      Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe_subtype]; exact hA'F)
    have hCspan : (Set.univ : Set F) ⊆ flatHull C := fun x _ => by
      have hx : x.1 ∈ flatHull (Subtype.val '' C) := hC_img.symm ▸ hFspan x.2
      rw [← hval_flat C] at hx
      rcases hx with ⟨y, hy, hyx⟩
      exact Subtype.ext hyx ▸ hy
    calc rank (Set.univ : Set F) ≤ #C := rank_le_mk_of_subset_flatHull hCspan
      _ = #A' := by rw [← Cardinal.mk_image_eq Subtype.val_injective, hC_img]
      _ = rank F := hA'mk
  · rcases exists_set_mk_eq_rank (Set.univ : Set F) with ⟨C, hCspan, hCmk⟩
    have hFspan : F ⊆ flatHull (Subtype.val '' C) := fun z hz => by
      rw [← hval_flat C]; exact ⟨⟨z, hz⟩, hCspan (mem_univ _), rfl⟩
    rw [← hCmk, ← Cardinal.mk_image_eq Subtype.val_injective]
    exact rank_le_mk_of_subset_flatHull hFspan

/-! ### Cardinal arithmetic helpers -/

open Classical in
/-- Predecessor of a cardinal in `Cardinal`: `0 ↦ 0`, `n + 1 ↦ n`, `κ ↦ κ` for `κ ≥ ℵ₀`. -/
noncomputable def cardSubOne (κ : Cardinal.{u}) : Cardinal.{u} :=
  if hfin : κ < ℵ₀ then
    (((Classical.choose (Cardinal.lt_aleph0.mp hfin) - 1 : ℕ) : Cardinal.{u}))
  else κ

lemma cardSubOne_nat (n : ℕ) :
    cardSubOne (n : Cardinal.{u}) = ((n - 1 : ℕ) : Cardinal.{u}) := by
  have hfin : (n : Cardinal.{u}) < ℵ₀ := Cardinal.natCast_lt_aleph0
  simp only [cardSubOne, dite_eq_left hfin]
  have h : n = Classical.choose (Cardinal.lt_aleph0.mp hfin) := by
    exact_mod_cast Classical.choose_spec (Cardinal.lt_aleph0.mp hfin)
  rw [← h]

lemma cardSubOne_of_aleph0_le {κ : Cardinal.{u}} (h : ℵ₀ ≤ κ) : cardSubOne κ = κ := by
  simp only [cardSubOne, dite_eq_right (not_lt_of_ge h)]

lemma cardSubOne_add_one {κ : Cardinal.{u}} (h : 1 ≤ κ) : cardSubOne κ + 1 = κ := by
  by_cases hfin : κ < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
    rw [cardSubOne_nat]; exact_mod_cast Nat.sub_add_cancel (by exact_mod_cast h)
  · rw [cardSubOne_of_aleph0_le (not_lt.mp hfin), Cardinal.add_one_of_aleph0_le (not_lt.mp hfin)]

lemma cardSubOne_le (κ : Cardinal.{u}) : cardSubOne κ ≤ κ := by
  by_cases hfin : κ < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
    rw [cardSubOne_nat]; exact_mod_cast Nat.sub_le n 1
  · rw [cardSubOne_of_aleph0_le (not_lt.mp hfin)]

lemma one_le_cardSubOne {κ : Cardinal.{u}} (h : 2 ≤ κ) : 1 ≤ cardSubOne κ := by
  by_cases hfin : κ < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
    rw [cardSubOne_nat]
    have hn : 2 ≤ n := by exact_mod_cast h
    exact_mod_cast (by omega : 1 ≤ n - 1)
  · rw [cardSubOne_of_aleph0_le (not_lt.mp hfin)]; exact le_trans (by norm_num) h

lemma cardinal_add_right_cancel {a b c : Cardinal.{u}}
    (h : a + c = b + c) (hc : c < ℵ₀ ∨ c < a + c) : a = b := by
  by_cases hfin : a + c < ℵ₀
  · rcases Cardinal.lt_aleph0.mp (le_self_add.trans_lt hfin) with ⟨m, rfl⟩
    rcases Cardinal.lt_aleph0.mp (le_self_add.trans_lt (h ▸ hfin)) with ⟨n, rfl⟩
    rcases Cardinal.lt_aleph0.mp (le_add_self.trans_lt hfin) with ⟨k, rfl⟩
    exact_mod_cast Nat.add_right_cancel (by exact_mod_cast h : m + k = n + k)
  · have hinf : ℵ₀ ≤ a + c := not_lt.mp hfin
    have hlt : c < a + c := hc.elim (fun h' => h'.trans_le hinf) id
    have heq : ∀ {x : Cardinal.{u}}, ℵ₀ ≤ x + c → c < x + c → x = x + c := fun hx hcx =>
      le_antisymm le_self_add
        (not_lt.mp fun hlt_x => lt_irrefl _ (Cardinal.add_lt_of_lt hx hlt_x hcx))
    exact (heq hinf hlt).trans (h.trans (heq (h ▸ hinf) (h ▸ hlt)).symm)

lemma cardinal_add_left_cancel {a b c : Cardinal.{u}}
    (h : c + a = c + b) (hc : c < ℵ₀ ∨ c < c + a) : a = b :=
  cardinal_add_right_cancel (by rwa [add_comm c a, add_comm c b] at h)
    (by rwa [add_comm c a] at hc)

omit [Liner X] in
lemma mk_sdiff_singleton_eq_sub_one {S : Set X} {x : X} (hx : x ∈ S) :
    #(S \ {x} : Set X) = cardSubOne #S := by
  refine cardinal_add_right_cancel ?_ (Or.inl Cardinal.one_lt_aleph0)
  rw [← Cardinal.mk_insert (fun h : x ∈ S \ {x} => h.2 rfl),
    Set.insert_sdiff_self_of_mem hx,
    cardSubOne_add_one (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨x, hx⟩))]

lemma cardinal_mul_right_cancel {a b c : Cardinal.{u}} (hc0 : c ≠ 0)
    (h : a * c = b * c) (hc : c < ℵ₀ ∨ c < a * c ∨ (c ≤ a ∧ c ≤ b)) : a = b := by
  have hle : ∀ x : Cardinal.{u}, x ≤ x * c := fun x => by
    simpa only [mul_one] using mul_le_mul' (le_refl x) (Cardinal.one_le_iff_ne_zero.mpr hc0)
  by_cases hfin : a * c < ℵ₀
  · by_cases ha0 : a = 0
    · rw [ha0, zero_mul] at h
      exact ha0.trans ((mul_eq_zero.mp h.symm).resolve_right hc0).symm
    · rcases Cardinal.lt_aleph0.mp ((hle a).trans_lt hfin) with ⟨m, rfl⟩
      rcases Cardinal.lt_aleph0.mp ((hle b).trans_lt (h ▸ hfin)) with ⟨n, rfl⟩
      rcases Cardinal.lt_aleph0.mp (lt_of_le_of_lt (by
        simpa only [one_mul] using mul_le_mul' (Cardinal.one_le_iff_ne_zero.mpr ha0) le_rfl)
        hfin) with ⟨k, rfl⟩
      exact_mod_cast Nat.eq_of_mul_eq_mul_right
        (Nat.pos_of_ne_zero (by exact_mod_cast hc0)) (by exact_mod_cast h : m * k = n * k)
  · have hinf : ℵ₀ ≤ a * c := not_lt.mp hfin
    have heq : ∀ {x : Cardinal.{u}}, ℵ₀ ≤ x * c → (c < x * c ∨ c ≤ x) → x = x * c := fun hx hcx =>
      hcx.elim
        (fun hlt => le_antisymm (hle _)
          (not_lt.mp fun hlt_x => lt_irrefl _ (Cardinal.mul_lt_of_lt hx hlt_x hlt)))
        (fun hcx => (Cardinal.mul_eq_left
          (not_lt.mp fun hlt_x =>
            not_lt_of_ge hx (Cardinal.mul_lt_of_lt le_rfl hlt_x (hcx.trans_lt hlt_x)))
          hcx hc0).symm)
    rcases hc with hcfin | hclt | ⟨hca, hcb⟩
    · exact (heq hinf (Or.inl (hcfin.trans_le hinf))).trans
        (h.trans (heq (h ▸ hinf) (Or.inl (hcfin.trans_le (h ▸ hinf)))).symm)
    · exact (heq hinf (Or.inl hclt)).trans (h.trans (heq (h ▸ hinf) (Or.inl (h ▸ hclt))).symm)
    · exact (heq hinf (Or.inr hca)).trans (h.trans (heq (h ▸ hinf) (Or.inr hcb)).symm)

lemma cardinal_one_add_mul_right_cancel {a b c : Cardinal.{u}} (hc0 : c ≠ 0)
    (h : 1 + a * c = 1 + b * c) (hc : c < ℵ₀ ∨ c < 1 + a * c ∨ (c ≤ a ∧ c ≤ b)) : a = b := by
  refine cardinal_mul_right_cancel hc0 (cardinal_add_left_cancel h
    (Or.inl Cardinal.one_lt_aleph0)) ?_
  rcases hc with h1 | h2 | h3
  · exact Or.inl h1
  · by_cases hcfin : c < ℵ₀
    · exact Or.inl hcfin
    · have hinf : ℵ₀ ≤ a * c := not_lt.mp fun hlt =>
        hcfin (h2.trans (Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 hlt))
      exact Or.inr (Or.inl (by rwa [add_comm 1, Cardinal.add_one_of_aleph0_le hinf] at h2))
  · exact Or.inr (Or.inr h3)

lemma cardinal_one_add_mul_left_cancel {a b c : Cardinal.{u}} (hc0 : c ≠ 0)
    (h : 1 + c * a = 1 + c * b) (hc : c < ℵ₀ ∨ c < 1 + c * a ∨ (c ≤ a ∧ c ≤ b)) : a = b :=
  cardinal_one_add_mul_right_cancel hc0 (by rwa [mul_comm c a, mul_comm c b] at h)
    (by rwa [mul_comm c a] at hc)

/-! ### Partition lemmas -/

/-- Master partition lemma: For any flat `F` and `x ∈ F` in a `2`-balanced liner with `|X|_2 = μ`,
    `#F = 1 + #(linesInThrough F x) * (μ - 1)`. -/
lemma mk_flat_eq_one_add_mul_linesInThrough {μ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 μ) {F : Set X} (hF : IsFlat F) {x : X} (hx : x ∈ F) :
    #F = 1 + #(linesInThrough F x) * cardSubOne μ := by
  have hpart : F = {x} ∪ ⋃ L ∈ linesInThrough F x, (L \ {x}) := by
    ext y
    constructor
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · refine Or.inr (mem_iUnion₂.mpr ⟨line x y, ?_, refl_right x y, hyx⟩)
        exact ⟨⟨x, y, Ne.symm hyx, rfl⟩, refl_left x y, hF x hx y hy⟩
    · rintro (rfl | hy)
      · exact hx
      · rcases mem_iUnion₂.mp hy with ⟨L, ⟨_, _, hLF⟩, hyL, _⟩
        exact hLF hyL
  have hdisj_x : Disjoint ({x} : Set X) (⋃ L ∈ linesInThrough F x, (L \ {x})) := by
    rw [Set.disjoint_singleton_left]
    intro hx'
    rcases mem_iUnion₂.mp hx' with ⟨_, _, _, hne⟩
    exact hne rfl
  have hpw : (linesInThrough F x).PairwiseDisjoint (fun L => L \ {x}) := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (L₁ \ {x}) (L₂ \ {x})
    rw [Set.disjoint_left]
    rintro y ⟨hy₁, hyx⟩ ⟨hy₂, _⟩
    exact hne (hL₁.1.eq_of_mem_two hL₂.1 hL₁.2.1 hy₁ hL₂.2.1 hy₂ (Ne.symm hyx))
  have hbiUnion : #(⋃ L ∈ linesInThrough F x, (L \ {x}) : Set X) =
      #(linesInThrough F x) * cardSubOne μ := by
    have hequiv : (⋃ L ∈ linesInThrough F x, (L \ {x}) : Set X) ≃
        Σ L : linesInThrough F x, (L.1 \ {x} : Set X) :=
      Set.biUnionEqSigmaOfDisjoint hpw
    rw [Cardinal.mk_congr hequiv, Cardinal.mk_sigma]
    have hconst : ∀ L : linesInThrough F x, #(L.1 \ {x} : Set X) = cardSubOne μ := fun L => by
      rw [mk_sdiff_singleton_eq_sub_one L.2.2.1, h2.mk_line L.2.1]
    simp_rw [hconst, Cardinal.sum_const, Cardinal.lift_id]
  conv_lhs => rw [hpart]
  rw [Cardinal.mk_union_of_disjoint hdisj_x, Cardinal.mk_singleton, hbiUnion]

/-- Master plane-line partition lemma: For a plane `P`, line `Λ ⊆ P`, and `x ∈ P \ Λ`,
    `#(linesInThrough P x) = #(parallelLines P Λ x) + #Λ`. -/
lemma mk_linesInThrough_plane {P Λ : Set X} (hP : IsPlane P) (hΛ : IsLine Λ) (hΛP : Λ ⊆ P)
    {x : X} (hxP : x ∈ P) (hxΛ : x ∉ Λ) :
    #(linesInThrough P x) = #(parallelLines P Λ x) + #Λ := by
  let secant : Set (Set X) := {L ∈ linesInThrough P x | (L ∩ Λ).Nonempty}
  have hunion : linesInThrough P x = parallelLines P Λ x ∪ secant := by
    ext L
    constructor
    · intro hL
      by_cases hinter : (L ∩ Λ).Nonempty
      · exact Or.inr ⟨hL, hinter⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hinter
        exact Or.inl ⟨hL.1, hL.2.1, fun _ hz => ⟨hL.2.2 hz, not_mem_of_inter_eq_empty hinter hz⟩⟩
    · rintro (⟨hL, hxL, hsub⟩ | ⟨hL, _⟩)
      · exact ⟨hL, hxL, fun z hz => (hsub hz).1⟩
      · exact hL
  have hdisj : Disjoint (parallelLines P Λ x) secant := by
    rw [Set.disjoint_left]
    rintro L ⟨_, _, hsub⟩ ⟨_, ⟨y, hyL, hyΛ⟩⟩
    exact (hsub hyL).2 hyΛ
  have hsec_eq : secant = (fun y : X => line x y) '' Λ := by
    ext L
    constructor
    · rintro ⟨⟨hL, hxL, _⟩, ⟨y, hyL, hyΛ⟩⟩
      exact ⟨y, hyΛ, hL.line_eq hxL hyL (fun h => hxΛ (h ▸ hyΛ))⟩
    · rintro ⟨y, hyΛ, rfl⟩
      have hxy : x ≠ y := fun h => hxΛ (h ▸ hyΛ)
      refine ⟨⟨⟨x, y, hxy, rfl⟩, refl_left x y, hP.1 x hxP y (hΛP hyΛ)⟩, ⟨y, refl_right x y, hyΛ⟩⟩
  have hinj : Set.InjOn (fun y : X => line x y) Λ := by
    intro y₁ hy₁ y₂ hy₂ heq
    by_contra hne
    have hy₂' : y₂ ∈ line x y₁ := by
      dsimp only at heq
      rw [heq]
      exact refl_right x y₂
    have hline : line y₁ y₂ = line x y₁ :=
      line_eq_of_mem (refl_right x y₁) hy₂' hne
    exact hxΛ (hΛ.line_eq hy₁ hy₂ hne ▸ hline.symm ▸ refl_left x y₁)
  rw [hunion, Cardinal.mk_union_of_disjoint hdisj, hsec_eq,
    Cardinal.mk_congr (Equiv.Set.imageOfInjOn (fun y => line x y) Λ hinj).symm]

/-- If `rank univ ≥ 3`, then `X` contains a plane. -/
lemma exists_plane_of_three_le_rank_univ (h3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    ∃ P : Set X, IsPlane P := by
  rcases exists_line_and_point_not_mem_of_three_le_rank isFlat_univ h3 with ⟨Λ, hΛ, _, c, _, hc⟩
  exact ⟨flatHull (insert c Λ), isPlane_flatHull_insert hΛ hc⟩

/-! ### Theorem 3.3.4 & Remark 3.3.5 -/

/-- Theorem 3.3.4 (parts 1 & 2): In a `2`-balanced liner with `|X|_2 = μ < |X|`,
    for every `x ∈ X`, `|X| = 1 + (μ - 1) * |ℒ_x|` and `μ * |ℒ| = |X| * |ℒ_x|`,
    and `|ℒ_x|` does not depend on `x`. -/
theorem balanced2_incidence_equations {μ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 μ) (hlt : μ < #X) :
    (∀ x : X, #X = 1 + (cardSubOne μ) * #(linesInThrough Set.univ x)) ∧
    (∀ x y : X, #(linesInThrough Set.univ x) = #(linesInThrough Set.univ y)) ∧
    (∀ x : X, μ * #(allLines X) = #X * #(linesInThrough Set.univ x)) := by
  have h1 : ∀ x : X, #X = 1 + (cardSubOne μ) * #(linesInThrough Set.univ x) := by
    intro x
    have h := mk_flat_eq_one_add_mul_linesInThrough h2 isFlat_univ (mem_univ x)
    rwa [Cardinal.mk_univ, mul_comm] at h
  have h2_indep : ∀ x y : X, #(linesInThrough Set.univ x) = #(linesInThrough Set.univ y) := by
    intro x y
    by_cases hsub : Subsingleton X
    · rw [hsub.elim x y]
    · rw [not_subsingleton_iff_nontrivial] at hsub
      rcases exists_pair_ne X with ⟨a, b, hab⟩
      have hμge2 : (2 : Cardinal.{u}) ≤ μ :=
        two_le_of_isKBalancedWith_two_of_isLine h2 ⟨a, b, hab, rfl⟩
      have hsub_pos : cardSubOne μ ≠ 0 :=
        Cardinal.one_le_iff_ne_zero.mp (one_le_cardSubOne hμge2)
      exact cardinal_one_add_mul_left_cancel hsub_pos ((h1 x).symm.trans (h1 y))
        (Or.inr (Or.inl (h1 x ▸ lt_of_le_of_lt (cardSubOne_le μ) hlt)))
  refine ⟨h1, h2_indep, fun x₀ => ?_⟩
  let P : Set (X × allLines X) := {p | p.1 ∈ p.2.1}
  have hP1 : #P = #X * #(linesInThrough Set.univ x₀) := by
    let e : P ≃ Σ x : X, linesInThrough Set.univ x :=
      { toFun := fun ⟨⟨x, ⟨L, hL⟩⟩, hxL⟩ => ⟨x, ⟨L, hL, hxL, subset_univ _⟩⟩
        invFun := fun ⟨x, ⟨L, hL, hxL, _⟩⟩ => ⟨⟨x, ⟨L, hL⟩⟩, hxL⟩
        left_inv := fun ⟨⟨_, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _, _⟩⟩ => rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_sigma]
    have hconst : ∀ x : X, #(linesInThrough Set.univ x) = #(linesInThrough Set.univ x₀) :=
      fun x => h2_indep x x₀
    simp_rw [hconst]
    rw [Cardinal.sum_const]
    simp only [Cardinal.lift_id]
  have hP2 : #P = #(allLines X) * μ := by
    let e : P ≃ Σ L : allLines X, (L.1 : Set X) :=
      { toFun := fun ⟨⟨x, L⟩, hxL⟩ => ⟨L, ⟨x, hxL⟩⟩
        invFun := fun ⟨L, ⟨x, hxL⟩⟩ => ⟨⟨x, L⟩, hxL⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_sigma]
    have hconst : ∀ L : allLines X, #(L.1 : Set X) = μ := fun L => h2.mk_line L.2
    simp_rw [hconst, Cardinal.sum_const, Cardinal.lift_id]
  rw [mul_comm, ← hP2, hP1]

/-- Theorem 3.3.4 (finite divisibility part): If `X` is finite and `2`-balanced with
    `|X|_2 = k < |X|` and `r = |ℒ_x|`, then `k ∣ (r - 1) * r`. -/
theorem balanced2_finite_dvd [Finite X] {k : ℕ}
    (h2 : IsKBalancedWith X 2 (k : Cardinal.{u})) (hlt : (k : Cardinal.{u}) < #X)
    (x : X) {r : ℕ} (hr : #(linesInThrough Set.univ x) = (r : Cardinal.{u})) :
    k ∣ (r - 1) * r := by
  by_cases hsub : Subsingleton X
  · have h0 : #(linesInThrough Set.univ x) = 0 := by
      rw [Cardinal.mk_eq_zero_iff, isEmpty_coe_sort]
      ext L; simp only [mem_empty_iff_false, iff_false]
      rintro ⟨⟨a, b, hab, _⟩, _, _⟩
      exact hab (hsub.elim a b)
    have hr0 : r = 0 := by exact_mod_cast hr.symm.trans h0
    rw [hr0, mul_zero]; exact dvd_zero k
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have ⟨h1, _, h3⟩ := balanced2_incidence_equations h2 hlt
    rcases Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite X) with ⟨v, hv⟩
    have : Finite (Set X) := inferInstance
    rcases Cardinal.lt_aleph0.mp (Cardinal.lt_aleph0_of_finite (allLines X)) with
      ⟨b_lines, hb_lines⟩
    rcases exists_pair_ne X with ⟨a, c, hac⟩
    have hk2 : 2 ≤ k := by
      exact_mod_cast (two_le_of_isKBalancedWith_two_of_isLine h2 ⟨a, c, hac, rfl⟩)
    have hv_eq : v = 1 + (k - 1) * r := by
      have hx := h1 x
      rw [hv, cardSubOne_nat, hr] at hx
      exact_mod_cast hx
    have hmul_eq : k * b_lines = v * r := by
      have h := h3 x
      rw [hb_lines, hv, hr] at h
      exact_mod_cast h
    have hrel : (r - 1) * r + k * b_lines = k * (r * r) := by
      have h1' : (k - 1) * r + r = k * r := by
        rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
      have h2' : (r - 1) * r + r = r * r := by
        cases r with
        | zero => simp
        | succ m => simp [Nat.succ_mul, Nat.add_comm]
      rw [hmul_eq, hv_eq, Nat.add_mul, Nat.one_mul]
      calc (r - 1) * r + (r + (k - 1) * r * r)
          = ((r - 1) * r + r) + (k - 1) * r * r := (Nat.add_assoc _ _ _).symm
        _ = r * r + (k - 1) * r * r := by rw [h2']
        _ = ((k - 1) * r + r) * r := by ring
        _ = k * (r * r) := by rw [h1']; ring
    exact (Nat.dvd_add_left (dvd_mul_right k b_lines)).mp ⟨r * r, hrel⟩

/-- Remark 3.3.5: Admissible pair `(k, v)` of positive integers. -/
def IsAdmissible (k v : ℕ) : Prop := (k - 1) ∣ (v - 1) ∧ (k - 1) * k ∣ (v - 1) * v

/-! ### Theorem 3.3.8 & Proposition 3.3.9 -/

/-- Theorem 3.3.8: If `X` is `2`-balanced (`|X|_2 = μ`) and `κ`-parallel, then `X` is
    `3`-balanced with `|X|_3 = 1 + (κ + μ) * (μ - 1)`. -/
theorem isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel
    {μ κ : Cardinal.{u}} (h2 : IsKBalancedWith X 2 μ) (hPar : IsKParallel X κ) :
    IsKBalancedWith X 3 (1 + (κ + μ) * (cardSubOne μ)) := by
  intro P hP hrank
  have hPlane : IsPlane P := ⟨hP, hrank⟩
  rcases exists_line_and_point_not_mem_of_isPlane hPlane with ⟨Λ, hΛ, hΛP, x, hxP, hxΛ⟩
  rw [mk_flat_eq_one_add_mul_linesInThrough h2 hP hxP,
    mk_linesInThrough_plane hPlane hΛ hΛP hxP hxΛ,
    hPar P Λ hPlane hΛ hΛP x ⟨hxP, hxΛ⟩,
    (isKBalancedWith_two_iff μ).mp h2 Λ hΛ]

/-- Proposition 3.3.9: Structure of a `2`-balanced and `3`-balanced liner of rank `≥ 3`. -/
theorem balanced2_balanced3_structure {μ ν : Cardinal.{u}}
    (hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    (h2 : IsKBalancedWith X 2 μ) (h3 : IsKBalancedWith X 3 ν) :
    (∃! lam : Cardinal.{u}, μ ≤ lam ∧ ν = 1 + lam * (cardSubOne μ)) ∧
    (μ < ν → ∃! κ : Cardinal.{u}, IsKParallel X κ ∧ ν = 1 + (κ + μ) * (cardSubOne μ)) ∧
    (ν < ℵ₀ → ∀ (k n : ℕ), μ = k → ν = n →
      ∀ (lam κ : ℕ), n = 1 + lam * (k - 1) → lam = κ + k →
        k ∣ (lam - 1) * lam ∧ k ∣ (κ - 1) * κ) := by
  rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P₀, hP₀⟩
  rcases exists_line_and_point_not_mem_of_isPlane hP₀ with ⟨Λ₀, hΛ₀, hΛ₀P₀, x₀, hx₀P₀, hx₀Λ₀⟩
  have hμge2 : (2 : Cardinal.{u}) ≤ μ :=
    two_le_of_isKBalancedWith_two_of_isLine h2 hΛ₀
  have hsub_pos : cardSubOne μ ≠ 0 :=
    Cardinal.one_le_iff_ne_zero.mp (one_le_cardSubOne hμge2)
  have hlam0_ge : μ ≤ #(linesInThrough P₀ x₀) := by
    rw [mk_linesInThrough_plane hP₀ hΛ₀ hΛ₀P₀ hx₀P₀ hx₀Λ₀,
      (isKBalancedWith_two_iff μ).mp h2 Λ₀ hΛ₀]
    exact le_add_self
  have hlam0_eq : ν = 1 + #(linesInThrough P₀ x₀) * (cardSubOne μ) := by
    rw [← h3 P₀ hP₀.1 hP₀.2]
    exact mk_flat_eq_one_add_mul_linesInThrough h2 hP₀.1 hx₀P₀
  have hlam_uniq : ∀ lam₁ lam₂ : Cardinal.{u},
      μ ≤ lam₁ → ν = 1 + lam₁ * (cardSubOne μ) →
      μ ≤ lam₂ → ν = 1 + lam₂ * (cardSubOne μ) → lam₁ = lam₂ :=
    fun _ _ h1ge h1eq h2ge h2eq =>
      cardinal_one_add_mul_right_cancel hsub_pos (h1eq.symm.trans h2eq)
        (Or.inr (Or.inr ⟨le_trans (cardSubOne_le μ) h1ge, le_trans (cardSubOne_le μ) h2ge⟩))
  have hpart1 : ∃! lam : Cardinal.{u}, μ ≤ lam ∧ ν = 1 + lam * (cardSubOne μ) :=
    ⟨#(linesInThrough P₀ x₀), ⟨hlam0_ge, hlam0_eq⟩,
      fun lam ⟨hge, heq⟩ => hlam_uniq lam #(linesInThrough P₀ x₀) hge heq hlam0_ge hlam0_eq⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro hlt
    set lam := #(linesInThrough P₀ x₀)
    have hκ_uniq : ∀ κ₁ κ₂ : Cardinal.{u}, κ₁ + μ = lam → κ₂ + μ = lam → κ₁ = κ₂ := by
      intro κ₁ κ₂ h1 h2'
      refine cardinal_add_right_cancel (h1.trans h2'.symm) ?_
      by_cases hμfin : μ < ℵ₀
      · exact Or.inl hμfin
      · push Not at hμfin
        right; rw [h1]
        by_contra hle; push Not at hle
        have hmul : lam * cardSubOne μ ≤ μ := by
          calc lam * cardSubOne μ ≤ μ * μ := mul_le_mul' hle (cardSubOne_le μ)
            _ = μ := Cardinal.mul_eq_self hμfin
        have hνle : ν ≤ μ := by
          rw [hlam0_eq]
          calc 1 + lam * cardSubOne μ ≤ 1 + μ := add_le_add le_rfl hmul
            _ = μ := by rw [add_comm, Cardinal.add_one_of_aleph0_le hμfin]
        exact not_lt_of_ge hνle hlt
    set κ₀ := #(parallelLines P₀ Λ₀ x₀)
    have hκ₀_eq : κ₀ + μ = lam := by
      rw [← (isKBalancedWith_two_iff μ).mp h2 Λ₀ hΛ₀,
        ← mk_linesInThrough_plane hP₀ hΛ₀ hΛ₀P₀ hx₀P₀ hx₀Λ₀]
    have hPar : IsKParallel X κ₀ := by
      intro P Λ hP hΛ hΛP x ⟨hxP, hxΛ⟩
      have hlamP : #(linesInThrough P x) = lam := by
        apply hlam_uniq #(linesInThrough P x) lam
        · rw [mk_linesInThrough_plane hP hΛ hΛP hxP hxΛ, (isKBalancedWith_two_iff μ).mp h2 Λ hΛ]
          exact le_add_self
        · rw [← h3 P hP.1 hP.2]
          exact mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hxP
        · exact hlam0_ge
        · exact hlam0_eq
      apply hκ_uniq #(parallelLines P Λ x) κ₀ _ hκ₀_eq
      rw [← (isKBalancedWith_two_iff μ).mp h2 Λ hΛ,
        ← mk_linesInThrough_plane hP hΛ hΛP hxP hxΛ, hlamP]
    refine ⟨κ₀, ⟨hPar, by rw [hκ₀_eq]; exact hlam0_eq⟩, fun κ ⟨hPar', _⟩ => ?_⟩
    exact (hPar' P₀ Λ₀ hP₀ hΛ₀ hΛ₀P₀ x₀ ⟨hx₀P₀, hx₀Λ₀⟩).symm
  · intro hνfin k n hμk hνn lam κ hn_eq hlam_eq
    have hP₀fin : Finite P₀ := by
      rw [← Cardinal.lt_aleph0_iff_finite]
      rwa [h3 P₀ hP₀.1 hP₀.2]
    have h2_P₀ : IsKBalancedWith P₀ 2 (k : Cardinal.{u}) := hμk ▸ h2.subliner_two hP₀.1
    have hP₀_mk : #(P₀ : Type u) = (n : Cardinal.{u}) := by
      rw [h3 P₀ hP₀.1 hP₀.2, hνn]
    have hk2 : 2 ≤ k := by exact_mod_cast (hμk ▸ hμge2)
    have hlt_kn : (k : Cardinal.{u}) < #(P₀ : Type u) := by
      rw [hP₀_mk]
      have hlam_ge_k : k ≤ lam := by omega
      have h1 : k ≤ lam * (k - 1) := by
        calc k = k * 1 := (Nat.mul_one k).symm
          _ ≤ lam * (k - 1) := Nat.mul_le_mul hlam_ge_k (by omega : 1 ≤ k - 1)
      have : k < 1 + lam * (k - 1) := by omega
      exact_mod_cast (hn_eq ▸ this)
    have hr_eq : #(linesInThrough (Set.univ : Set P₀) ⟨x₀, hx₀P₀⟩) = (lam : Cardinal.{u}) := by
      rw [mk_linesInThrough_subliner_of_isFlat hP₀.1 ⟨x₀, hx₀P₀⟩]
      apply hlam_uniq #(linesInThrough P₀ x₀) (lam : Cardinal.{u}) hlam0_ge hlam0_eq
      · rw [hμk]; exact_mod_cast (by omega : k ≤ lam)
      · rw [hνn, hμk, hn_eq, cardSubOne_nat]
        push_cast; rfl
    have hdvd_lam : k ∣ (lam - 1) * lam :=
      balanced2_finite_dvd h2_P₀ hlt_kn ⟨x₀, hx₀P₀⟩ hr_eq
    refine ⟨hdvd_lam, ?_⟩
    rcases hdvd_lam with ⟨q, hq⟩
    by_cases hκ0 : κ = 0
    · rw [hκ0, mul_zero]; exact dvd_zero k
    · have hκ1 : 1 ≤ κ := by omega
      have hrel : (lam - 1) * lam = (κ - 1) * κ + k * ((κ - 1) + κ + k) := by
        rw [hlam_eq]
        have h1 : κ + k - 1 = (κ - 1) + k := by omega
        rw [h1, add_mul, mul_add, mul_add, mul_add, mul_add, mul_comm (κ - 1) k]
        omega
      rw [hrel] at hq
      exact (Nat.dvd_add_left (dvd_mul_right k _)).mp ⟨q, hq⟩

/-! ### Theorem 3.3.10, Claim 3.3.11, & Corollary 3.3.12 -/

/-- Claim 3.3.11: For concurrent lines `Λ, Λ'` in a `κ`-parallel liner with `κ > 0` or `3`-long,
    there exists `z ∈ flatHull (Λ ∪ Λ') \ (Λ ∪ Λ')`. -/
lemma exists_point_outside_concurrent_lines {κ : Cardinal.{u}} (hPar : IsKParallel X κ)
    (hcond : 0 < κ ∨ IsLong X 3) {Λ Λ' : Set X} (hconc : Concurrent Λ Λ') :
    ∃ z ∈ flatHull (Λ ∪ Λ'), z ∉ Λ ∧ z ∉ Λ' := by
  have hP : IsPlane (flatHull (Λ ∪ Λ')) := hconc.isPlane_flatHull_union
  rcases hconc.exists_mem_not_mem with ⟨x, hxΛ, hxΛ'⟩
  rcases hconc.symm.exists_mem_not_mem with ⟨y, hyΛ', hyΛ⟩
  rcases hconc with ⟨hΛ, hΛ', o, ⟨hoΛ, hoΛ'⟩, _⟩
  rcases hcond with hκpos | h3long
  · have hne_par : (parallelLines (flatHull (Λ ∪ Λ')) Λ' x).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff,
        hPar _ Λ' hP hΛ' (Subset.trans subset_union_right (subset_flatHull _)) x
          ⟨subset_flatHull _ (Or.inl hxΛ), hxΛ'⟩]
      exact ne_of_gt hκpos
    rcases hne_par with ⟨L, hL, hxL, hLsub⟩
    rcases hL.exists_ne x with ⟨z, hzL, hzx⟩
    refine ⟨z, (hLsub hzL).1, fun hzΛ => ?_, (hLsub hzL).2⟩
    exact (hLsub ((hL.eq_of_mem_two hΛ hxL hzL hxΛ hzΛ hzx.symm).symm ▸ hoΛ)).2 hoΛ'
  · have hxy : x ≠ y := fun h => hxΛ' (h ▸ hyΛ')
    rcases h3long.exists_third_point hxy with ⟨z, hzxy, hzx, hzy⟩
    refine ⟨z, isFlat_flatHull _ x (subset_flatHull _ (Or.inl hxΛ))
      y (subset_flatHull _ (Or.inr hyΛ')) hzxy, ?_, ?_⟩
    · intro hzΛ
      exact hyΛ (isFlat_of_isLine hΛ x hxΛ z hzΛ (mem_line_right_of_mem hzxy hzx.symm))
    · intro hzΛ'
      exact hxΛ' (isFlat_of_isLine hΛ' y hyΛ' z hzΛ' (mem_line_left_of_mem hzxy hzy.symm))

/-- Theorem 3.3.10: If `X` is `κ`-parallel for some finite `κ`, and `κ > 0` or `X` is `3`-long,
    then `X` is `2`-balanced and `3`-balanced with `|X|_3 = 1 + (|X|_2 - 1) * (κ + |X|_2)`. -/
theorem isKBalanced_two_and_three_of_isKParallel_finite {κ : Cardinal.{u}}
    (hPar : IsKParallel X κ) (hfin : κ < ℵ₀) (hcond : 0 < κ ∨ IsLong X 3) :
    ∃ μ : Cardinal.{u}, IsKBalancedWith X 2 μ ∧
      IsKBalancedWith X 3 (1 + (κ + μ) * (cardSubOne μ)) ∧
      ((3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) →
        ∀ k m : ℕ, μ = k → κ = m → k ∣ (m - 1) * m) := by
  have hconc_eq : ∀ {Λ Λ' : Set X}, Concurrent Λ Λ' → #Λ = #Λ' := by
    intro Λ Λ' hconc
    rcases exists_point_outside_concurrent_lines hPar hcond hconc with ⟨z, hzP, hzΛ, hzΛ'⟩
    have hP : IsPlane (flatHull (Λ ∪ Λ')) := hconc.isPlane_flatHull_union
    have h1 := mk_linesInThrough_plane hP hconc.1
      (Subset.trans subset_union_left (subset_flatHull _)) hzP hzΛ
    have h2 := mk_linesInThrough_plane hP hconc.2.1
      (Subset.trans subset_union_right (subset_flatHull _)) hzP hzΛ'
    rw [hPar _ Λ hP hconc.1
      (Subset.trans subset_union_left (subset_flatHull _)) z ⟨hzP, hzΛ⟩] at h1
    rw [hPar _ Λ' hP hconc.2.1
      (Subset.trans subset_union_right (subset_flatHull _)) z ⟨hzP, hzΛ'⟩] at h2
    exact cardinal_add_left_cancel (h1.symm.trans h2) (Or.inl hfin)
  rcases isKBalanced_two_of_concurrent_eq hconc_eq with ⟨μ, h2⟩
  have h3 := isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hPar
  refine ⟨μ, h2, h3, fun hrank3 k m hμk hκm => ?_⟩
  have hν : 1 + (κ + μ) * cardSubOne μ = ((1 + (m + k) * (k - 1) : ℕ) : Cardinal.{u}) := by
    rw [hμk, hκm, cardSubOne_nat]; push_cast; rfl
  exact ((balanced2_balanced3_structure hrank3 h2 h3).2.2
    (hν ▸ Cardinal.natCast_lt_aleph0) k (1 + (m + k) * (k - 1)) hμk hν (m + k) m rfl rfl).2

/-- Corollary 3.3.12: For a `3`-long finite liner `X` of rank `≥ 3`, the three conditions are
    equivalent. -/
theorem finite_threeLong_parallel_iff_balanced23 [Finite X]
    (h3long : IsLong X 3) (hrank3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    ((∃ κ : Cardinal.{u}, IsKParallel X κ) ↔ (IsKBalanced X 2 ∧ IsKBalanced X 3)) ∧
    ((IsKBalanced X 2 ∧ IsKBalanced X 3) ↔
      ∃ μ ν : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 ν ∧
        ∃! κ : Cardinal.{u}, IsKParallel X κ ∧ ν = 1 + (κ + μ) * (cardSubOne μ)) := by
  have h12 : (∃ κ : Cardinal.{u}, IsKParallel X κ) → (IsKBalanced X 2 ∧ IsKBalanced X 3) := by
    rintro ⟨κ, hPar⟩
    rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P, hP⟩
    rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, x, hxP, hxL⟩
    have hfin : κ < ℵ₀ := by
      rw [← hPar P L hP hL hLP x ⟨hxP, hxL⟩]
      have : Finite (Set X) := inferInstance
      exact Cardinal.lt_aleph0_of_finite (parallelLines P L x)
    rcases isKBalanced_two_and_three_of_isKParallel_finite hPar hfin (Or.inr h3long) with
      ⟨μ, h2, h3, _⟩
    exact ⟨⟨μ, h2⟩, ⟨1 + (κ + μ) * (cardSubOne μ), h3⟩⟩
  have h23 : (IsKBalanced X 2 ∧ IsKBalanced X 3) →
      ∃ μ ν : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 ν ∧
        ∃! κ : Cardinal.{u}, IsKParallel X κ ∧ ν = 1 + (κ + μ) * (cardSubOne μ) := by
    rintro ⟨⟨μ, h2⟩, ⟨ν, h3⟩⟩
    rcases exists_plane_of_three_le_rank_univ hrank3 with ⟨P, hP⟩
    rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, x, hxP, hxL⟩
    have hlt : μ < ν := by
      rw [← (isKBalancedWith_two_iff μ).mp h2 L hL, ← h3 P hP.1 hP.2]
      have hPfin : P.Finite := Set.toFinite P
      exact lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (subset_sdiff_singleton hLP hxL))
        (mk_diff_singleton_lt hxP hPfin)
    exact ⟨μ, ν, h2, h3, (balanced2_balanced3_structure hrank3 h2 h3).2.1 hlt⟩
  have h31 : (∃ μ ν : Cardinal.{u}, IsKBalancedWith X 2 μ ∧ IsKBalancedWith X 3 ν ∧
        ∃! κ : Cardinal.{u}, IsKParallel X κ ∧ ν = 1 + (κ + μ) * (cardSubOne μ)) →
      ∃ κ : Cardinal.{u}, IsKParallel X κ := by
    rintro ⟨_, _, _, _, κ, ⟨hPar, _⟩, _⟩
    exact ⟨κ, hPar⟩
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-! ### Propositions 3.3.14–3.3.15, Theorem 3.3.16, Question 3.3.17 -/

/-- Proposition 3.3.14: If a finite `2`-balanced liner `X` is `κ`-parallel for some `κ ≥ 2`,
    then for any concurrent lines `V, H ⊆ X`, there exists a line `D ⊆ flatHull (V ∪ H)`
    disjoint from both `V` and `H`. -/
theorem exists_line_disjoint_of_concurrent_of_isKParallel_ge_two [Finite X]
    {k κ : ℕ} (h2 : IsKBalancedWith X 2 (k : Cardinal.{u}))
    (hPar : IsKParallel X (κ : Cardinal.{u})) (hκ2 : 2 ≤ κ)
    {V H : Set X} (hconc : Concurrent V H) :
    ∃ D : Set X, IsLine D ∧ D ⊆ flatHull (V ∪ H) ∧ Disjoint D V ∧ Disjoint D H := by
  set P : Set X := flatHull (V ∪ H)
  have hP : IsPlane P := hconc.isPlane_flatHull_union
  rcases hconc with ⟨hV, hH, o, ⟨hoV, hoH⟩, huniq⟩
  have h3 : IsKBalancedWith X 3 (1 + ((κ : Cardinal.{u}) + k) * cardSubOne (k : Cardinal.{u})) :=
    isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hPar
  have hk2 : 2 ≤ k := by
    exact_mod_cast ((isKBalancedWith_two_iff _).mp h2 V hV ▸ hV.two_le_mk)
  have hVP : V ⊆ P := Subset.trans subset_union_left (subset_flatHull _)
  have hHP : H ⊆ P := Subset.trans subset_union_right (subset_flatHull _)
  have hV_sub : #(V \ {o} : Set X) = ((k - 1 : ℕ) : Cardinal.{u}) := by
    rw [mk_sdiff_singleton_eq_sub_one hoV, (isKBalancedWith_two_iff _).mp h2 V hV, cardSubOne_nat]
  have hH_sub : #(H \ {o} : Set X) = ((k - 1 : ℕ) : Cardinal.{u}) := by
    rw [mk_sdiff_singleton_eq_sub_one hoH, (isKBalancedWith_two_iff _).mp h2 H hH, cardSubOne_nat]
  by_contra hno
  push Not at hno
  let LP : Set (Set X) := {L : Set X | IsLine L ∧ L ⊆ P}
  let L0 : Set (Set X) := linesInThrough P o
  let L1 : Set (Set X) := {L ∈ LP | o ∉ L ∧ (L ∩ H).Nonempty ∧ (L ∩ V).Nonempty}
  let L2 : Set (Set X) := {L ∈ LP | o ∉ L ∧ (L ∩ H).Nonempty ∧ Disjoint L V}
  let L3 : Set (Set X) := {L ∈ LP | o ∉ L ∧ Disjoint L H ∧ (L ∩ V).Nonempty}
  have hLP_eq : LP = L0 ∪ L1 ∪ L2 ∪ L3 := by
    ext L
    constructor
    · intro ⟨hL, hLP⟩
      by_cases hoL : o ∈ L
      · exact Or.inl (Or.inl (Or.inl ⟨hL, hoL, hLP⟩))
      · by_cases hH' : (L ∩ H).Nonempty <;> by_cases hV' : (L ∩ V).Nonempty
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hL, hLP⟩, hoL, hH', hV'⟩))
        · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hV'
          exact Or.inl (Or.inr ⟨⟨hL, hLP⟩, hoL, hH', hV'⟩)
        · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hH'
          exact Or.inr ⟨⟨hL, hLP⟩, hoL, hH', hV'⟩
        · rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hH' hV'
          exact (hno L hL hLP hV' hH').elim
    · rintro (((⟨hL, _, hLP⟩ | ⟨hLP, _⟩) | ⟨hLP, _⟩) | ⟨hLP, _⟩)
      · exact ⟨hL, hLP⟩
      · exact hLP
      · exact hLP
      · exact hLP
  have hcard_lines : ∀ y ∈ P, #(linesInThrough P y) = ((k + κ : ℕ) : Cardinal.{u}) := by
    intro y hy
    have h1 := (h3 P hP.1 hP.2).symm.trans (mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 hy)
    rw [cardSubOne_nat] at h1
    have hpos : ((k - 1 : ℕ) : Cardinal.{u}) ≠ 0 := by exact_mod_cast (by omega : k - 1 ≠ 0)
    have hEq := cardinal_one_add_mul_right_cancel hpos h1 (Or.inl Cardinal.natCast_lt_aleph0)
    rw [← hEq, Nat.cast_add, add_comm]
  have hcard_L0 : #L0 = ((k + κ : ℕ) : Cardinal.{u}) := hcard_lines o (hVP hoV)
  have hcard_L1_le : #L1 ≤ (((k - 1) * (k - 1) : ℕ) : Cardinal.{u}) := by
    let f : ((H \ {o} : Set X) × (V \ {o} : Set X)) → Set X := fun p => line p.1.1 p.2.1
    have hsub : L1 ⊆ Set.range f := by
      rintro L ⟨⟨hL, _⟩, hoL, ⟨a, haL, haH⟩, ⟨b, hbL, hbV⟩⟩
      have hao : a ≠ o := fun h => hoL (h ▸ haL)
      have hbo : b ≠ o := fun h => hoL (h ▸ hbL)
      have hab : a ≠ b := fun h => hao (huniq a ⟨h ▸ hbV, haH⟩)
      exact ⟨(⟨a, haH, hao⟩, ⟨b, hbV, hbo⟩), hL.line_eq haL hbL hab⟩
    calc #L1 ≤ #(Set.range f) := Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #((H \ {o} : Set X) × (V \ {o} : Set X)) := Cardinal.mk_range_le
      _ = #(H \ {o} : Set X) * #(V \ {o} : Set X) := by
        rw [Cardinal.mk_prod]
        simp only [Cardinal.lift_id]
      _ = (((k - 1) * (k - 1) : ℕ) : Cardinal.{u}) := by rw [hH_sub, hV_sub]; push_cast; rfl
  have hcard_par_le : ∀ {A B : Set X}, IsLine A → IsLine B → A ⊆ P → B ⊆ P →
      #(A \ {o} : Set X) = ((k - 1 : ℕ) : Cardinal.{u}) →
      (∀ a ∈ A, a ∈ B → a = o) →
      #{L ∈ LP | o ∉ L ∧ (L ∩ A).Nonempty ∧ Disjoint L B} ≤
        (((k - 1) * κ : ℕ) : Cardinal.{u}) := by
    intro A B _ hB hAP hBP hA_sub hAB_o
    have hsub : {L ∈ LP | o ∉ L ∧ (L ∩ A).Nonempty ∧ Disjoint L B} ⊆
        ⋃ a ∈ (A \ {o} : Set X), parallelLines P B a := by
      rintro L ⟨⟨hL, hLP⟩, hoL, ⟨a, haL, haA⟩, hdisj⟩
      exact mem_biUnion ⟨haA, fun h => hoL (h ▸ haL)⟩
        ⟨hL, haL, fun z hz => ⟨hLP hz, Set.disjoint_left.mp hdisj hz⟩⟩
    calc #{L ∈ LP | o ∉ L ∧ (L ∩ A).Nonempty ∧ Disjoint L B}
        ≤ #(⋃ a ∈ (A \ {o} : Set X), parallelLines P B a : Set (Set X)) :=
          Cardinal.mk_le_mk_of_subset hsub
      _ ≤ Cardinal.sum (fun a : (A \ {o} : Set X) => #(parallelLines P B a.1)) := by
          rw [Set.biUnion_eq_iUnion]; exact Cardinal.mk_iUnion_le_sum_mk
      _ = #(A \ {o} : Set X) * (κ : Cardinal.{u}) := by
          have hconst : ∀ a : (A \ {o} : Set X), #(parallelLines P B a.1) = (κ : Cardinal.{u}) :=
            fun a => hPar P B hP hB hBP a.1 ⟨hAP a.2.1, fun haB => a.2.2 (hAB_o a.1 a.2.1 haB)⟩
          simp_rw [hconst, Cardinal.sum_const, Cardinal.lift_id]
      _ = (((k - 1) * κ : ℕ) : Cardinal.{u}) := by rw [hA_sub]; push_cast; rfl
  have hcard_L2_le : #L2 ≤ (((k - 1) * κ : ℕ) : Cardinal.{u}) :=
    hcard_par_le hH hV hHP hVP hH_sub fun a haH haV => huniq a ⟨haV, haH⟩
  have hcard_L3_le : #L3 ≤ (((k - 1) * κ : ℕ) : Cardinal.{u}) := by
    have hL3_eq : L3 = {L ∈ LP | o ∉ L ∧ (L ∩ V).Nonempty ∧ Disjoint L H} := by
      ext L; exact and_congr_right fun _ => and_congr_right fun _ => and_comm
    rw [hL3_eq]
    exact hcard_par_le hV hH hVP hHP hV_sub fun a haV haH => huniq a ⟨haV, haH⟩
  have hLP_le : #LP ≤ ((k + κ + (k - 1) * (k - 1) + 2 * (k - 1) * κ : ℕ) : Cardinal.{u}) := by
    rw [hLP_eq]
    calc #(L0 ∪ L1 ∪ L2 ∪ L3 : Set (Set X))
        ≤ #(L0 ∪ L1 ∪ L2 : Set (Set X)) + #L3 := Cardinal.mk_union_le _ _
      _ ≤ #(L0 ∪ L1 : Set (Set X)) + #L2 + #L3 :=
          add_le_add (Cardinal.mk_union_le _ _) le_rfl
      _ ≤ #L0 + #L1 + #L2 + #L3 :=
          add_le_add (add_le_add (Cardinal.mk_union_le _ _) le_rfl) le_rfl
      _ ≤ ((k + κ : ℕ) : Cardinal.{u}) + (((k - 1) * (k - 1) : ℕ) : Cardinal.{u}) +
          (((k - 1) * κ : ℕ) : Cardinal.{u}) + (((k - 1) * κ : ℕ) : Cardinal.{u}) :=
          add_le_add (add_le_add (add_le_add (le_of_eq hcard_L0) hcard_L1_le) hcard_L2_le)
            hcard_L3_le
      _ = ((k + κ + (k - 1) * (k - 1) + 2 * (k - 1) * κ : ℕ) : Cardinal.{u}) := by
          rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
          congr 1
          rw [Nat.two_mul, Nat.add_mul]
          omega
  have hP_nat : #P = ((1 + (κ + k) * (k - 1) : ℕ) : Cardinal.{u}) := by
    rw [h3 P hP.1 hP.2, cardSubOne_nat]
    push_cast; rfl
  have hP_lt : (k : Cardinal.{u}) < #P := by
    rw [hP_nat]
    have h1 : k ≤ (κ + k) * (k - 1) :=
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ (κ + k) * (k - 1) := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast (by omega : k < 1 + (κ + k) * (k - 1))
  have hLP_eq_inc : (k : Cardinal.{u}) * #LP = #P * ((k + κ : ℕ) : Cardinal.{u}) := by
    have hinc := (balanced2_incidence_equations (h2.subliner_two hP.1) hP_lt).2.2 ⟨o, hVP hoV⟩
    rwa [mk_allLines_subliner_of_isFlat hP.1, mk_linesInThrough_subliner_of_isFlat hP.1,
      hcard_lines o (hVP hoV)] at hinc
  have hcontra : ((1 + (κ + k) * (k - 1) : ℕ) : Cardinal.{u}) * ((k + κ : ℕ) : Cardinal.{u}) ≤
      (k : Cardinal.{u}) *
        ((k + κ + (k - 1) * (k - 1) + 2 * (k - 1) * κ : ℕ) : Cardinal.{u}) := by
    rw [← hP_nat, ← hLP_eq_inc]
    exact mul_le_mul' le_rfl hLP_le
  have hnat_le : (1 + (κ + k) * (k - 1)) * (k + κ) ≤
      k * (k + κ + (k - 1) * (k - 1) + 2 * (k - 1) * κ) := by exact_mod_cast hcontra
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hnat_le
  have hdiff : (1 + (κ + (m + 1)) * m) * (m + 1 + κ) + m * κ =
      (m + 1) * (m + 1 + κ + m * m + 2 * m * κ) + m * (κ * κ) := by ring
  have hlt : m * κ < m * (κ * κ) := Nat.mul_lt_mul_of_pos_left (by nlinarith) (by omega)
  omega

/-- Proposition 3.3.15: If `X` is `2`-balanced with `|X|_2 = μ`, then for every infinite
    cardinal `κ ≥ ℵ₀`, `X` is `κ`-balanced with `|X|_κ = max κ μ`. -/
theorem isKBalancedWith_infinite_of_isKBalancedWith_two {μ κ : Cardinal.{u}}
    (h2 : IsKBalancedWith X 2 μ) (hinf : ℵ₀ ≤ κ) :
    IsKBalancedWith X κ (max κ μ) := by
  have hμ_bound : ∀ a b : X, #(line a b) ≤ max ℵ₀ μ := by
    intro a b
    by_cases hab : a = b
    · subst hab; rw [line_self, Cardinal.mk_singleton]
      exact le_trans (le_of_lt Cardinal.one_lt_aleph0) (le_max_left _ _)
    · rw [h2.mk_line_pair hab]
      exact le_max_right _ _
  have hfin_hull : ∀ F : Finset X, #(flatHull (F : Set X)) ≤ max ℵ₀ μ := by
    intro F
    have hiter : ∀ n : ℕ, #(flatIter (F : Set X) n) ≤ max ℵ₀ μ := by
      intro n
      induction n with
      | zero =>
        change #(F : Set X) ≤ max ℵ₀ μ
        exact le_trans (le_of_lt (Cardinal.lt_aleph0_iff_set_finite.mpr F.finite_toSet))
          (le_max_left _ _)
      | succ n ih =>
        change #(lineUnion (flatIter (F : Set X) n) (flatIter (F : Set X) n)) ≤ max ℵ₀ μ
        let A := flatIter (F : Set X) n
        have heq : lineUnion A A = ⋃ p : A × A, line p.1.1 p.2.1 := by
          ext z; simp only [lineUnion, mem_iUnion, Prod.exists, Subtype.exists]
        rw [heq]
        calc #(⋃ p : A × A, line p.1.1 p.2.1 : Set X)
            ≤ Cardinal.sum (fun p : A × A => #(line p.1.1 p.2.1)) := Cardinal.mk_iUnion_le_sum_mk
          _ ≤ Cardinal.sum (fun _ : A × A => max ℵ₀ μ) :=
              Cardinal.sum_le_sum _ _ fun p => hμ_bound p.1.1 p.2.1
          _ = #(A × A) * max ℵ₀ μ := by simp only [Cardinal.sum_const, Cardinal.lift_id]
          _ = (#A * #A) * max ℵ₀ μ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
          _ ≤ (max ℵ₀ μ * max ℵ₀ μ) * max ℵ₀ μ :=
              mul_le_mul' (mul_le_mul' ih ih) le_rfl
          _ = max ℵ₀ μ := by
              have hinfM : ℵ₀ ≤ max ℵ₀ μ := le_max_left _ _
              rw [Cardinal.mul_eq_self hinfM, Cardinal.mul_eq_self hinfM]
    rw [flatHull_eq_iUnion_flatIter]
    have hU : (⋃ n : ℕ, flatIter (F : Set X) n) =
        ⋃ n : ULift.{u} ℕ, flatIter (F : Set X) n.down := by
      ext x; simp
    calc #(⋃ n : ℕ, flatIter (F : Set X) n : Set X)
        = #(⋃ n : ULift.{u} ℕ, flatIter (F : Set X) n.down : Set X) := by rw [hU]
      _ ≤ Cardinal.sum (fun n : ULift.{u} ℕ => #(flatIter (F : Set X) n.down)) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ => max ℵ₀ μ) :=
          Cardinal.sum_le_sum _ _ (fun n => hiter n.down)
      _ = ℵ₀ * max ℵ₀ μ := by
          simp only [Cardinal.sum_const, Cardinal.mk_denumerable, Cardinal.lift_id]
      _ = max ℵ₀ μ :=
          Cardinal.mul_eq_right (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_ne_zero
  intro I hI hrank
  apply le_antisymm
  · rcases exists_set_mk_eq_rank I with ⟨A, hIA, hAmk⟩
    rw [hrank] at hAmk
    have hsub : flatHull A =
        ⋃ F : {F : Finset X // (F : Set X) ⊆ A}, flatHull (F.1 : Set X) := by
      ext x
      rw [mem_flatHull_iff_exists_finset]
      simp only [mem_iUnion, Subtype.exists, exists_prop]
    have hfinset_le : #{F : Finset X // (F : Set X) ⊆ A} ≤ κ := by
      let f : {F : Finset X // (F : Set X) ⊆ A} → Finset A := fun ⟨F, hFA⟩ =>
        F.attach.map ⟨fun x => ⟨x.1, hFA x.2⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      have hf : Function.Injective f := fun ⟨F₁, h₁⟩ ⟨F₂, h₂⟩ heq => Subtype.ext <| by
        ext x
        constructor <;> intro hx
        · have hx' : (⟨x, h₁ hx⟩ : A) ∈ f ⟨F₂, h₂⟩ :=
            heq ▸ Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
          rcases Finset.mem_map.mp hx' with ⟨y, _, hy⟩
          exact (Subtype.mk.inj hy) ▸ y.2
        · have hx' : (⟨x, h₂ hx⟩ : A) ∈ f ⟨F₁, h₁⟩ :=
            heq.symm ▸ Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
          rcases Finset.mem_map.mp hx' with ⟨y, _, hy⟩
          exact (Subtype.mk.inj hy) ▸ y.2
      have : Infinite A := Cardinal.infinite_iff.mpr (hAmk.symm ▸ hinf)
      calc #{F : Finset X // (F : Set X) ⊆ A} ≤ #(Finset A) := Cardinal.mk_le_of_injective hf
        _ = #A := Cardinal.mk_finset_of_infinite A
        _ = κ := hAmk
    calc #I ≤ #(flatHull A) := Cardinal.mk_le_mk_of_subset hIA
      _ = #(⋃ F : {F : Finset X // (F : Set X) ⊆ A}, flatHull (F.1 : Set X) : Set X) := by
          rw [hsub]
      _ ≤ Cardinal.sum (fun F : {F : Finset X // (F : Set X) ⊆ A} => #(flatHull (F.1 : Set X))) :=
          Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : {F : Finset X // (F : Set X) ⊆ A} => max ℵ₀ μ) :=
          Cardinal.sum_le_sum _ _ fun F => hfin_hull F.1
      _ = #{F : Finset X // (F : Set X) ⊆ A} * max ℵ₀ μ := by
          simp only [Cardinal.sum_const, Cardinal.lift_id]
      _ ≤ κ * max ℵ₀ μ := mul_le_mul' hfinset_le le_rfl
      _ = max κ (max ℵ₀ μ) := Cardinal.mul_eq_max hinf (le_max_left _ _)
      _ = max κ μ := by rw [← max_assoc, max_eq_left hinf]
  · apply max_le
    · exact hrank ▸ rank_le_mk I
    · rcases exists_line_and_point_not_mem_of_three_le_rank hI
        (le_trans (le_of_lt (Cardinal.natCast_lt_aleph0 (n := 3))) (hrank ▸ hinf)) with
        ⟨L, hL, hLI, _⟩
      rw [← h2.mk_line hL]
      exact Cardinal.mk_le_mk_of_subset hLI

/-- Theorem 3.3.16: If a weakly regular `3`-ranked liner `X` is `2`-balanced (`|X|_2 = μ`)
    and `κ`-parallel, then `X` is balanced, and for every `n : ℕ` with `n ≥ 2`,
    `|X|_n = 1 + (μ - 1) * ∑ r ∈ Finset.range (n - 1), (κ + (μ - 1)) ^ r`. -/
theorem isBalanced_of_isWeaklyRegular_isKRanked_three_isKBalanced_two_isKParallel
    {μ κ : Cardinal.{u}} (hW : IsWeaklyRegular X) (h3rk : IsKRanked X 3)
    (h2 : IsKBalancedWith X 2 μ) (hPar : IsKParallel X κ) :
    IsBalanced X ∧
    ∀ n : ℕ, 2 ≤ n →
      IsKBalancedWith X (n : Cardinal.{u})
        (1 + (cardSubOne μ) * ∑ r ∈ Finset.range (n - 1), (κ + (cardSubOne μ)) ^ r) := by
  have hEx : HasExchange X :=
    (hasExchange_iff_hasKExchange_three_of_isWeaklyRegular hW).mpr
      ((isKRanked_iff_hasKExchange 3).mp h3rk)
  have h3bal : IsKBalancedWith X 3 (1 + (κ + μ) * (cardSubOne μ)) :=
    isKBalancedWith_three_of_isKBalancedWith_two_and_isKParallel h2 hPar
  have hnat : ∀ n : ℕ, 2 ≤ n →
      IsKBalancedWith X (n : Cardinal.{u})
        (1 + (cardSubOne μ) * ∑ r ∈ Finset.range (n - 1), (κ + (cardSubOne μ)) ^ r) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro F hF hrank
      have hL : IsLine F := (isLine_iff_isFlat_and_rank_eq_two F).mpr ⟨hF, hrank⟩
      simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      rw [h2.mk_line hL, add_comm,
        cardSubOne_add_one
          (le_trans (by norm_num) (two_le_of_isKBalancedWith_two_of_isLine h2 hL))]
    | succ n hn ih =>
      intro F hF hrank
      by_cases hn2 : n = 2
      · subst hn2
        have hF3 : #F = 1 + (κ + μ) * (cardSubOne μ) := h3bal F hF hrank
        have hμge2 : 2 ≤ μ := by
          rcases exists_line_and_point_not_mem_of_isPlane ⟨hF, hrank⟩ with ⟨L, hL, _, _⟩
          exact two_le_of_isKBalancedWith_two_of_isLine h2 hL
        simp only [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one]
        rw [hF3, mul_comm (κ + μ) (cardSubOne μ)]
        congr 2
        have hsub_add : cardSubOne μ + 1 = μ :=
          cardSubOne_add_one (le_trans (by norm_num) hμge2)
        rw [add_comm 1, add_assoc, hsub_add]
      · have hn3 : 3 ≤ n := by omega
        rcases exists_maximal_relIndependent ∅ F (empty_subset F) (fun _ h => h.elim) with
          ⟨I, _, hImax⟩
        have hImk : #I = ((n + 1 : ℕ) : Cardinal.{u}) := by
          rw [mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hImax, hrank]
        have hIF : flatHull I = F := by
          apply Subset.antisymm (flatHull_minimal hF hImax.1)
          have := subset_flatHull_union_of_isMaximalRelIndependent
            (hasKExchange_of_hasExchange hEx _) hImax
          rwa [empty_union] at this
        have hIind : IsIndependent I := (isIndependent_iff_relIndependent_empty I).mpr hImax.2.1
        have hIne : I.Nonempty := by
          rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hImk]
          exact_mod_cast (Nat.succ_ne_zero n)
        rcases hIne with ⟨o, hoI⟩
        have hb_ex : ∃ b ∈ I, b ≠ o := by
          by_contra h; push Not at h
          have hIo : I = {o} := Set.ext fun u => ⟨fun hu => h u hu, fun hu => hu ▸ hoI⟩
          rw [hIo, Cardinal.mk_singleton] at hImk
          exact (by exact_mod_cast (by omega : 1 ≠ n + 1) :
            (1 : Cardinal.{u}) ≠ ((n + 1 : ℕ) : Cardinal.{u})) hImk
        rcases hb_ex with ⟨b, hbI, hbo⟩
        set A : Set X := flatHull (I \ {b})
        have hAflat : IsFlat A := isFlat_flatHull _
        have hAsubF : A ⊆ F := hIF ▸ flatHull_mono sdiff_subset
        have hoA : o ∈ A := subset_flatHull _ ⟨hoI, hbo.symm⟩
        have hbA : b ∉ A := hIind b hbI
        have hArank : rank A = (n : Cardinal.{u}) := by
          have hI'ind : IsRelIndependent ∅ (I \ {b}) :=
            isRelIndependent_subset hImax.2.1 sdiff_subset
          have hI'max : IsMaximalRelIndependent ∅ A (I \ {b}) := by
            refine ⟨subset_flatHull _, hI'ind, fun J hIJ hJA hJind => ?_⟩
            by_contra hne
            have hdiff : (J \ (I \ {b})).Nonempty :=
              Set.sdiff_nonempty.mpr fun h => hne (Subset.antisymm hIJ h)
            rcases hdiff with ⟨z, hzJ, hzI'⟩
            have hzA : z ∈ flatHull (I \ {b}) := hJA hzJ
            exact hJind z hzJ (by
              rw [empty_union]
              refine flatHull_mono ?_ hzA
              exact fun w hw => ⟨hIJ hw, fun h => hzI' (h ▸ hw)⟩)
          rw [← mk_eq_rank_of_isMaximalIndependent (hasKExchange_of_hasExchange hEx _) hI'max,
            mk_sdiff_singleton_eq hbI hImk]
        have hAcard : #A =
            1 + (cardSubOne μ) * ∑ r ∈ Finset.range (n - 1), (κ + (cardSubOne μ)) ^ r :=
          ih A hAflat hArank
        have hμge2 : (2 : Cardinal.{u}) ≤ μ :=
          two_le_of_isKBalancedWith_two_of_isLine h2 ⟨o, b, hbo.symm, rfl⟩
        have hF_eq_ins : F = flatHull (insert b A) := by
          rw [← hIF, flatHull_insert_flatHull, Set.insert_sdiff_self_of_mem hbI]
        have hpart : F = line o b ∪ ⋃ L ∈ linesInThrough A o,
          (flatHull (insert b L) \ line o b) := by
          ext z
          constructor
          · intro hzF
            by_cases hzob : z ∈ line o b
            · exact Or.inl hzob
            · rw [hF_eq_ins, hW A hAflat o hoA b hbA] at hzF
              rcases mem_iUnion₂.mp hzF with ⟨a, haA, hzaob⟩
              have hao : a ≠ o := by
                rintro rfl
                have : ({a, b, a} : Set X) = ({a, b} : Set X) := by
                  ext u; simp only [mem_insert_iff, mem_singleton_iff]; tauto
                rw [this, flatHull_pair] at hzaob
                exact hzob hzaob
              refine Or.inr (mem_biUnion (x := line o a)
                ⟨⟨o, a, hao.symm, rfl⟩, refl_left o a, hAflat o hoA a haA⟩
                ⟨?_, hzob⟩)
              refine flatHull_mono ?_ hzaob
              intro u hu
              rcases hu with rfl | rfl | rfl
              · exact Or.inr (refl_left u a)
              · exact Or.inl rfl
              · exact Or.inr (refl_right o u)
          · rintro (hzob | hz)
            · exact hF o (hAsubF hoA) b (hIF ▸ subset_flatHull _ hbI) hzob
            · rcases mem_iUnion₂.mp hz with ⟨L, ⟨_, _, hLA⟩, hzL, _⟩
              exact flatHull_minimal hF (insert_subset (hIF ▸ subset_flatHull _ hbI)
                (Subset.trans hLA hAsubF)) hzL
        have hdisj_ob : Disjoint (line o b)
            (⋃ L ∈ linesInThrough A o, (flatHull (insert b L) \ line o b)) := by
          rw [Set.disjoint_left]
          intro z hzob hz
          rcases mem_iUnion₂.mp hz with ⟨_, _, _, hnot⟩
          exact hnot hzob
        have hpw : (linesInThrough A o).PairwiseDisjoint
            (fun L => flatHull (insert b L) \ line o b) := by
          intro L₁ hL₁ L₂ hL₂ hne
          rw [Function.onFun, Set.disjoint_left]
          rintro z ⟨hz1, hzob⟩ ⟨hz2, _⟩
          have hbL₁ : b ∉ L₁ := fun h => hbA (hL₁.2.2 h)
          have hbL₂ : b ∉ L₂ := fun h => hbA (hL₂.2.2 h)
          have hP₁ : IsPlane (flatHull (insert b L₁)) := isPlane_flatHull_insert hL₁.1 hbL₁
          have hP₂ : IsPlane (flatHull (insert b L₂)) := isPlane_flatHull_insert hL₂.1 hbL₂
          have hP_eq : flatHull (insert b L₁) = flatHull (insert b L₂) := by
            have hob1 : line o b ⊆ flatHull (insert b L₁) :=
              isFlat_flatHull _ o (subset_flatHull _ (Or.inr hL₁.2.1))
                b (subset_flatHull _ (Or.inl rfl))
            have hob2 : line o b ⊆ flatHull (insert b L₂) :=
              isFlat_flatHull _ o (subset_flatHull _ (Or.inr hL₂.2.1))
                b (subset_flatHull _ (Or.inl rfl))
            have h1 := plane_eq_flatHull_triple h3rk hP₁
              (hob1 (refl_left o b)) (hob1 (refl_right o b))
              hbo.symm hz1 hzob
            have h2 := plane_eq_flatHull_triple h3rk hP₂
              (hob2 (refl_left o b)) (hob2 (refl_right o b))
              hbo.symm hz2 hzob
            exact h1.trans h2.symm
          rcases hL₁.1.exists_ne o with ⟨a₁, ha₁L₁, ha₁o⟩
          rcases hL₂.1.exists_mem_not_mem_of_ne hL₁.1 hne.symm with ⟨a₂, ha₂L₂, ha₂L₁⟩
          have hL₁_eq : L₁ = line o a₁ := (hL₁.1.line_eq hL₁.2.1 ha₁L₁ ha₁o.symm).symm
          have hP₁_eq : flatHull (insert b L₁) = flatHull ({o, a₁, a₂} : Set X) :=
            plane_eq_flatHull_triple h3rk hP₁
              (subset_flatHull _ (Or.inr hL₁.2.1))
              (subset_flatHull _ (Or.inr ha₁L₁)) ha₁o.symm
              (hP_eq.symm ▸ subset_flatHull _ (Or.inr ha₂L₂))
              (hL₁_eq ▸ ha₂L₁)
          have hb_in_A : b ∈ A := by
            have hb_in : b ∈ flatHull ({o, a₁, a₂} : Set X) :=
              hP₁_eq ▸ subset_flatHull _ (Or.inl rfl)
            exact flatHull_minimal hAflat (by
              intro u hu; rcases hu with rfl | rfl | rfl
              · exact hoA
              · exact hL₁.2.2 ha₁L₁
              · exact hL₂.2.2 ha₂L₂) hb_in
          exact hbA hb_in_A
        have hplane_diff : ∀ L ∈ linesInThrough A o,
            #(flatHull (insert b L) \ line o b : Set X) =
              (cardSubOne μ) * (κ + (cardSubOne μ)) := by
          intro L hL
          have hbL : b ∉ L := fun h => hbA (hL.2.2 h)
          have hPL : IsPlane (flatHull (insert b L)) := isPlane_flatHull_insert hL.1 hbL
          have hob_sub : line o b ⊆ flatHull (insert b L) :=
            isFlat_flatHull _ o (subset_flatHull _ (Or.inr hL.2.1))
              b (subset_flatHull _ (Or.inl rfl))
          have hPL_card : #(flatHull (insert b L)) = 1 + (κ + μ) * (cardSubOne μ) :=
            h3bal _ hPL.1 hPL.2
          have hob_card : #(line o b) = μ :=
            (isKBalancedWith_two_iff μ).mp h2 (line o b) ⟨o, b, hbo.symm, rfl⟩
          have hunion : #(flatHull (insert b L) \ line o b : Set X) + μ =
              1 + (κ + μ) * (cardSubOne μ) := by
            rw [← hPL_card, ← hob_card, ← Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left,
              Set.sdiff_union_of_subset hob_sub]
          have hμ1 : cardSubOne μ + 1 = μ :=
            cardSubOne_add_one (le_trans (by norm_num) hμge2)
          have hrhs : (cardSubOne μ) * (κ + (cardSubOne μ)) + μ =
              1 + (κ + μ) * (cardSubOne μ) := by
            generalize cardSubOne μ = m at hμ1 ⊢
            rw [← hμ1]; ring
          by_cases hμfin : μ < ℵ₀
          · exact cardinal_add_right_cancel (hunion.trans hrhs.symm) (Or.inl hμfin)
          · push Not at hμfin
            have hLsub_diff : L \ {o} ⊆ flatHull (insert b L) \ line o b := fun y ⟨hyL, hyo⟩ =>
              ⟨subset_flatHull _ (Or.inr hyL), fun hyob =>
                hbL (isFlat_of_isLine hL.1 o hL.2.1 y hyL
                  ((line_eq_of_mem (refl_left o b) hyob (Ne.symm hyo)).symm ▸ refl_right o b))⟩
            have hμ_le_d : μ ≤ #(flatHull (insert b L) \ line o b : Set X) :=
              (by rw [mk_sdiff_singleton_eq_sub_one hL.2.1, h2.mk_line hL.1,
                cardSubOne_of_aleph0_le hμfin] : #(L \ {o} : Set X) = μ) ▸
                Cardinal.mk_le_mk_of_subset hLsub_diff
            have hμ_le_rhs : μ ≤ (cardSubOne μ) * (κ + (cardSubOne μ)) := by
              rw [cardSubOne_of_aleph0_le hμfin]
              simpa only [mul_one] using mul_le_mul' le_rfl
                (le_trans (le_of_lt Cardinal.one_lt_aleph0) (le_trans hμfin le_add_self))
            rw [Cardinal.add_eq_left (le_trans hμfin hμ_le_d) hμ_le_d] at hunion
            rw [Cardinal.add_eq_left (le_trans hμfin hμ_le_rhs) hμ_le_rhs] at hrhs
            exact hunion.trans hrhs.symm
        have hbiUnion : #(⋃ L ∈ linesInThrough A o, (flatHull (insert b L) \ line o b) : Set X) =
            #(linesInThrough A o) * ((cardSubOne μ) * (κ + (cardSubOne μ))) := by
          rw [Cardinal.mk_congr (Set.biUnionEqSigmaOfDisjoint hpw), Cardinal.mk_sigma]
          simp_rw [fun L : linesInThrough A o => hplane_diff L.1 L.2,
            Cardinal.sum_const, Cardinal.lift_id]
        have hLo_rel : #(linesInThrough A o) * (cardSubOne μ) =
            (cardSubOne μ) * ∑ r ∈ Finset.range (n - 1), (κ + (cardSubOne μ)) ^ r := by
          have hA1 := (mk_flat_eq_one_add_mul_linesInThrough h2 hAflat hoA).symm.trans hAcard
          exact cardinal_add_left_cancel hA1 (Or.inl Cardinal.one_lt_aleph0)
        conv_lhs => rw [hpart]
        rw [Cardinal.mk_union_of_disjoint hdisj_ob,
          (isKBalancedWith_two_iff μ).mp h2 (line o b) ⟨o, b, hbo.symm, rfl⟩,
          hbiUnion, ← mul_assoc, hLo_rel]
        rw [Nat.add_sub_cancel]
        conv_rhs =>
          rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Finset.sum_range_succ', pow_zero,
            add_comm _ 1, mul_add, mul_one, ← add_assoc, add_comm 1,
            cardSubOne_add_one (le_trans (by norm_num) hμge2)]
        rw [mul_assoc, Finset.sum_mul]
        simp only [pow_succ]
  refine ⟨fun κ' => ?_, hnat⟩
  by_cases hfin : κ' < ℵ₀
  · rcases Cardinal.lt_aleph0.mp hfin with ⟨n, rfl⟩
    match n with
    | 0 =>
      refine ⟨0, fun A _ hrank => ?_⟩
      by_contra hne
      have hAne : A.Nonempty := Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp hne)
      exact rank_ne_zero_of_nonempty hAne hrank
    | 1 => exact ⟨1, isKBalancedWith_one⟩
    | n + 2 => exact ⟨_, hnat (n + 2) (by omega)⟩
  · push Not at hfin
    exact ⟨max κ' μ, isKBalancedWith_infinite_of_isKBalancedWith_two h2 hfin⟩

/-! ### Proposition 3.3.18, Theorem 3.3.19, & Remark 3.3.20 -/

/-- Proposition 3.3.18: Every `2`-balanced liner `X` with
    `|X|_2 < |X| < |X|_2^3 - 2 * |X|_2^2 + 2 * |X|_2` is a ranked plane. -/
theorem isRanked_and_isPlaneLiner_of_isKBalancedWith_two_lt {k : ℕ}
    (h2 : IsKBalancedWith X 2 (k : Cardinal.{u}))
    (hlt1 : (k : Cardinal.{u}) < #X)
    (hlt2 : #X < ((k ^ 3 - 2 * k ^ 2 + 2 * k : ℕ) : Cardinal.{u})) :
    IsRanked X ∧ IsPlaneLiner X := by
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with rfl | rfl
    · have hval : 0 ^ 3 - 2 * 0 ^ 2 + 2 * 0 = 0 := by decide
      rw [hval] at hlt2
      exact lt_irrefl _ (lt_trans hlt1 hlt2)
    · have hval : 1 ^ 3 - 2 * 1 ^ 2 + 2 * 1 = 2 := by decide
      rw [hval, Nat.cast_ofNat] at hlt2
      rw [Nat.cast_one] at hlt1
      have h2le : (2 : Cardinal.{u}) ≤ #X := by
        have h1add := cardinal_add_one_le_of_lt Cardinal.one_lt_aleph0 hlt1
        rwa [one_add_one_eq_two] at h1add
      exact not_lt_of_ge h2le hlt2
  have hplane_eq_univ : ∀ P : Set X, IsPlane P → P = Set.univ := by
    intro P hP
    by_contra hPne
    rcases not_forall.mp (mt Set.eq_univ_iff_forall.mpr hPne) with ⟨b, hbP⟩
    rcases exists_line_and_point_not_mem_of_isPlane hP with ⟨L, hL, hLP, a, haP, haL⟩
    have hL_card : #L = (k : Cardinal.{u}) := (isKBalancedWith_two_iff _).mp h2 L hL
    have hP_ge : ((1 + k * (k - 1) : ℕ) : Cardinal.{u}) ≤ #P := by
      rw [mk_flat_eq_one_add_mul_linesInThrough h2 hP.1 haP,
        mk_linesInThrough_plane hP hL hLP haP haL, hL_card, cardSubOne_nat]
      push_cast
      exact add_le_add le_rfl (mul_le_mul' le_add_self le_rfl)
    have hinj : Set.InjOn (fun y : X => line b y) P := by
      intro y₁ hy₁ y₂ hy₂ heq
      by_contra hne
      have hy₂' : y₂ ∈ line b y₁ := by
        dsimp only at heq
        rw [heq]
        exact refl_right b y₂
      have hline : line y₁ y₂ = line b y₁ :=
        line_eq_of_mem (refl_right b y₁) hy₂' hne
      have hb_in : b ∈ line y₁ y₂ := hline ▸ refl_left b y₁
      exact hbP (hP.1 y₁ hy₁ y₂ hy₂ hb_in)
    have hsub : (fun y : X => line b y) '' P ⊆ linesInThrough Set.univ b := by
      rintro _ ⟨y, hyP, rfl⟩
      have hby : b ≠ y := fun h => hbP (h ▸ hyP)
      exact ⟨⟨b, y, hby, rfl⟩, refl_left b y, subset_univ _⟩
    have hP_le_lines : #P ≤ #(linesInThrough Set.univ b) := by
      calc #P = #((fun y : X => line b y) '' P) :=
            Cardinal.mk_congr (Equiv.Set.imageOfInjOn (fun y : X => line b y) P hinj)
        _ ≤ #(linesInThrough Set.univ b) := Cardinal.mk_le_mk_of_subset hsub
    have hX_ge : ((1 + (1 + k * (k - 1)) * (k - 1) : ℕ) : Cardinal.{u}) ≤ #X := by
      rw [← Cardinal.mk_univ,
        mk_flat_eq_one_add_mul_linesInThrough h2 isFlat_univ (mem_univ b),
        cardSubOne_nat, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      exact add_le_add le_rfl (mul_le_mul' (le_trans hP_ge hP_le_lines) le_rfl)
    have hnat_eq : 1 + (1 + k * (k - 1)) * (k - 1) = k ^ 3 - 2 * k ^ 2 + 2 * k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      have hsub : 2 * (m + 2) ^ 2 ≤ (m + 2) ^ 3 := by
        rw [show (m + 2) ^ 3 = (m + 2) * (m + 2) ^ 2 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      have hpoly : 1 + (1 + (m + 2) * (m + 1)) * (m + 1) + 2 * (m + 2) ^ 2 =
          (m + 2) ^ 3 + 2 * (m + 2) := by ring
      have h1 : m + 2 - 1 = m + 1 := by omega
      rw [h1]; omega
    rw [hnat_eq] at hX_ge
    exact not_lt_of_ge hX_ge hlt2
  have h2_le_X : (2 : Cardinal.{u}) ≤ #(Set.univ : Set X) := by
    rw [Cardinal.mk_univ]; exact le_trans (by exact_mod_cast hk2) (le_of_lt hlt1)
  rcases exists_pair_ne_of_two_le_mk h2_le_X with ⟨a, _, b, _, hab⟩
  have hL : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  rcases not_forall.mp (mt Set.eq_univ_iff_forall.mpr fun huniv =>
    ne_of_lt hlt1 (by
      rw [← Cardinal.mk_univ, ← huniv]
      exact ((isKBalancedWith_two_iff _).mp h2 _ hL).symm))
    with ⟨c, hc⟩
  have hP₀ : IsPlane (flatHull (insert c (line a b))) := isPlane_flatHull_insert hL hc
  have hP₀_univ : flatHull (insert c (line a b)) = Set.univ := hplane_eq_univ _ hP₀
  have hPlaneLiner : IsPlaneLiner X := by
    rw [IsPlaneLiner, ← hP₀_univ]
    exact hP₀.2
  refine ⟨?_, hPlaneLiner⟩
  intro A B hA hB hAB hrank hfin
  by_cases hle2 : rank A ≤ 2
  · exact isKRanked_two A B hA hB hAB hrank hfin hle2
  · have hA3 : rank A = 3 := by
      simpa using cardinal_eq_succ_of_lt_of_le (n := 2) (by norm_num; exact lt_of_not_ge hle2)
        (by norm_num; exact hPlaneLiner ▸ rank_mono (subset_univ A))
    have hAuniv : A = Set.univ := hplane_eq_univ A ⟨hA, hA3⟩
    exact Subset.antisymm hAB (hAuniv ▸ subset_univ B)

/-- Theorem 3.3.19: Every affine liner `X` is `2`-balanced. -/
theorem isKBalanced_two_of_isAffine (hAff : IsAffine X) : IsKBalanced X 2 := by
  refine isKBalanced_two_of_concurrent_eq fun {L Λ} hconc => ?_
  have hEq : L ≠ Λ := hconc.ne
  rcases hconc with ⟨hL, hΛ, o, ⟨hoL, hoΛ⟩, _⟩
  rcases hL.exists_ne o with ⟨a, haL, hao⟩
  rcases hΛ.exists_ne o with ⟨b, hbΛ, hbo⟩
  have hLeq : L = line o a := (hL.line_eq hoL haL hao.symm).symm
  have hΛeq : Λ = line o b := (hΛ.line_eq hoΛ hbΛ hbo.symm).symm
  have hb_not_L : b ∉ L := fun hbL =>
    hEq ((hL.line_eq hoL hbL hbo.symm).symm.trans hΛeq.symm)
  have ha_not_Λ : a ∉ Λ := fun haΛ =>
    hEq (hLeq.trans (hΛ.line_eq hoΛ haΛ hao.symm))
  have hmap : ∀ {x y : X} (_ : x ≠ o) (_ : y ≠ o) (_ : y ∉ line o x),
      ∀ p ∈ (line o x \ ({o, x} : Set X)),
        ∃ u ∈ (line o y \ ({o, y} : Set X)),
          ∀ v ∈ line o y, u = v ↔ line v p ∩ line x y = ∅ := by
    intro x y _ _ hy_not p ⟨hp_ox, hp_not⟩
    have hpo : p ≠ o := fun h => hp_not (Or.inl h)
    have hpx : p ≠ x := fun h => hp_not (Or.inr h)
    have hp_not_yx : p ∉ line y x := by
      intro hp_yx
      have h1 : line x p = line y x :=
        line_eq_of_mem (refl_right y x) hp_yx hpx.symm
      have h2 : line x p = line o x :=
        line_eq_of_mem (refl_right o x) hp_ox hpx.symm
      exact hy_not (h2 ▸ h1.symm ▸ refl_left y x)
    rcases hAff y x o p ⟨line_comm o x ▸ hp_ox, hp_not_yx⟩ with ⟨u, hu_yo, hiff⟩
    have hu_oy : u ∈ line o y := line_comm y o ▸ hu_yo
    have hu_disj : line u p ∩ line y x = ∅ := (hiff u hu_yo).mp rfl
    have huo : u ≠ o := by
      rintro rfl
      have hline : line u p = line u x :=
        line_eq_of_mem (refl_left u x) hp_ox hpo.symm
      exact not_mem_of_inter_eq_empty hu_disj (hline ▸ refl_right u x) (refl_right y x)
    have huy : u ≠ y := by
      rintro rfl
      exact not_mem_of_inter_eq_empty hu_disj (refl_left u p) (refl_left u x)
    refine ⟨u, ⟨hu_oy, fun h => h.elim huo huy⟩, fun v hv_oy => ?_⟩
    rw [line_comm x y]
    exact hiff v (line_comm o y ▸ hv_oy)
  have hcard_diff : #(line o a \ ({o, a} : Set X) : Set X) =
      #(line o b \ ({o, b} : Set X) : Set X) := by
    refine mk_eq_of_rel_bijection (fun p q => line p q ∩ line a b = ∅) ?_ ?_
    · intro p hp
      rcases hmap hao hbo (hLeq ▸ hb_not_L) p hp with ⟨u, hu, hiff⟩
      exact ⟨u, ⟨hu, line_comm u p ▸ (hiff u hu.1).mp rfl⟩,
        fun v ⟨hv, hdisj⟩ => ((hiff v hv.1).mpr (line_comm p v ▸ hdisj)).symm⟩
    · intro q hq
      rcases hmap hbo hao (hΛeq ▸ ha_not_Λ) q hq with ⟨u, hu, hiff⟩
      exact ⟨u, ⟨hu, line_comm b a ▸ (hiff u hu.1).mp rfl⟩,
        fun v ⟨hv, hdisj⟩ => ((hiff v hv.1).mpr (line_comm a b ▸ hdisj)).symm⟩
  rw [hLeq, hΛeq, ← Set.sdiff_union_of_subset (pair_subset_line o a),
    ← Set.sdiff_union_of_subset (pair_subset_line o b),
    Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left,
    Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left,
    hcard_diff, mk_pair_eq_two hao.symm, mk_pair_eq_two hbo.symm]

/-- Remark 3.3.20: The order of an affine liner `X` is the common cardinality of all its lines
    (guaranteed to exist by Theorem 3.3.18). -/
noncomputable def affineOrder (X : Type u) [Liner X] (hAff : IsAffine X) : Cardinal.{u} :=
  Classical.choose (isKBalanced_two_of_isAffine hAff)

/-! ### Propositions 3.3.24–3.3.25, Corollaries 3.3.26, 3.3.28–3.3.29, Exercise 3.3.30 -/

/-- Proposition 3.3.24: Let `L, Λ` be two intersecting lines in a (projective) proaffine liner `X`.
    If `flatHull (L ∪ Λ) ≠ L ∪ Λ`, then `#L ≤ #Λ + 1` (and `#L = #Λ`). -/
theorem mk_line_of_inter_of_isProaffine_or_isProjective
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (hinter : (L ∩ Λ).Nonempty)
    (hne : flatHull (L ∪ Λ) ≠ L ∪ Λ) :
    (IsProaffine X → #L ≤ #Λ + 1) ∧ (IsProjective X → #L = #Λ) := by
  have hLneΛ : L ≠ Λ := by
    intro hEq
    subst hEq
    rw [union_self, flatHull_eq_self (isFlat_of_isLine hL)] at hne
    exact hne rfl
  rcases hinter with ⟨o, hoL, hoΛ⟩
  have hinter_eq : L ∩ Λ = {o} := by
    ext x
    constructor
    · rintro ⟨hxL, hxΛ⟩
      by_contra hxo
      exact hLneΛ (hL.eq_of_mem_two hΛ hoL hxL hoΛ hxΛ (Ne.symm hxo))
    · rintro rfl; exact ⟨hoL, hoΛ⟩
  have hc_ex : ∃ a ∈ L, ∃ b ∈ Λ, ∃ c ∈ line a b, c ∉ L ∧ c ∉ Λ := by
    by_contra h
    push Not at h
    have hflat : IsFlat (L ∪ Λ) := by
      intro x hx y hy z hz
      rcases hx with hxL | hxΛ <;> rcases hy with hyL | hyΛ
      · exact Or.inl (isFlat_of_isLine hL x hxL y hyL hz)
      · by_cases hzL : z ∈ L
        · exact Or.inl hzL
        · exact Or.inr (h x hxL y hyΛ z hz hzL)
      · by_cases hzL : z ∈ L
        · exact Or.inl hzL
        · exact Or.inr (h y hyL x hxΛ z (line_comm x y ▸ hz) hzL)
      · exact Or.inr (isFlat_of_isLine hΛ x hxΛ y hyΛ hz)
    exact hne (flatHull_eq_self hflat)
  rcases hc_ex with ⟨a, haL, b, hbΛ, c, hc_ab, hcL, hcΛ⟩
  have hao : a ≠ o := by
    rintro rfl
    exact hcΛ (isFlat_of_isLine hΛ a hoΛ b hbΛ hc_ab)
  have hbo : b ≠ o := by
    rintro rfl
    exact hcL (isFlat_of_isLine hL a haL b hoL hc_ab)
  have hLeq : L = line o a := (hL.line_eq hoL haL hao.symm).symm
  have hΛeq : Λ = line o b := (hΛ.line_eq hoΛ hbΛ hbo.symm).symm
  let domF : Set X := {x ∈ L | ∃ y ∈ Λ, c ∈ line x y}
  let rngF : Set X := {y ∈ Λ | ∃ x ∈ L, c ∈ line x y}
  have hfunc : ∀ {x y₁ y₂ : X}, x ∈ L → y₁ ∈ Λ → y₂ ∈ Λ →
      c ∈ line x y₁ → c ∈ line x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ hxL hy₁Λ hy₂Λ hc₁ hc₂
    by_contra hne_y
    have hxc : x ≠ c := fun h => hcL (h ▸ hxL)
    have hy₁_xc : y₁ ∈ line x c := mem_line_right_of_mem hc₁ hxc
    have hy₂_xc : y₂ ∈ line x c := mem_line_right_of_mem hc₂ hxc
    have h1 : line y₁ y₂ = line x c := line_eq_of_mem hy₁_xc hy₂_xc hne_y
    have h2 : line y₁ y₂ = Λ := hΛ.line_eq hy₁Λ hy₂Λ hne_y
    exact hcΛ (h2 ▸ h1.symm ▸ refl_right x c)
  have hinj : ∀ {x₁ x₂ y : X}, x₁ ∈ L → x₂ ∈ L → y ∈ Λ →
      c ∈ line x₁ y → c ∈ line x₂ y → x₁ = x₂ := by
    intro x₁ x₂ y hx₁L hx₂L hyΛ hc₁ hc₂
    by_contra hne_x
    have hyc : y ≠ c := fun h => hcΛ (h ▸ hyΛ)
    have hx₁_yc : x₁ ∈ line y c := mem_line_left_of_mem hc₁ hyc
    have hx₂_yc : x₂ ∈ line y c := mem_line_left_of_mem hc₂ hyc
    have h1 : line x₁ x₂ = line y c := line_eq_of_mem hx₁_yc hx₂_yc hne_x
    have h2 : line x₁ x₂ = L := hL.line_eq hx₁L hx₂L hne_x
    exact hcL (h2 ▸ h1.symm ▸ refl_right y c)
  have hdom_eq_rng : #domF = #rngF :=
    mk_eq_of_rel_bijection (fun x y => c ∈ line x y)
      (fun x ⟨hxL, y, hyΛ, hcxy⟩ =>
        ⟨y, ⟨⟨hyΛ, x, hxL, hcxy⟩, hcxy⟩,
          fun y' ⟨⟨hy'Λ, _⟩, hcxy'⟩ => hfunc hxL hy'Λ hyΛ hcxy' hcxy⟩)
      (fun y ⟨hyΛ, x, hxL, hcxy⟩ =>
        ⟨x, ⟨⟨hxL, y, hyΛ, hcxy⟩, hcxy⟩,
          fun x' ⟨⟨hx'L, _⟩, hcx'y⟩ => hinj hx'L hxL hyΛ hcx'y hcxy⟩)
  have ho_not_dom : o ∉ domF := by
    rintro ⟨_, y, hyΛ, hc_oy⟩
    exact hcΛ (isFlat_of_isLine hΛ o hoΛ y hyΛ hc_oy)
  have ho_not_rng : o ∉ rngF := by
    rintro ⟨_, x, hxL, hc_xo⟩
    exact hcL (isFlat_of_isLine hL x hxL o hoL hc_xo)
  have hrng_sub : rngF ⊆ Λ \ {o} := fun y hy => ⟨hy.1, fun h => ho_not_rng (h ▸ hy)⟩
  have hdom_sub : domF ⊆ L \ {o} := fun x hx => ⟨hx.1, fun h => ho_not_dom (h ▸ hx)⟩
  have hΛ_split : #(Λ \ {o} : Set X) + 1 = #Λ := by
    have hsub : ({o} : Set X) ⊆ Λ := singleton_subset_iff.mpr hoΛ
    conv_rhs => rw [← Set.sdiff_union_of_subset hsub]
    rw [Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left, Cardinal.mk_singleton]
  have hL_split : #(L \ {o} : Set X) + 1 = #L := by
    have hsub : ({o} : Set X) ⊆ L := singleton_subset_iff.mpr hoL
    conv_rhs => rw [← Set.sdiff_union_of_subset hsub]
    rw [Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left, Cardinal.mk_singleton]
  constructor
  · intro hProaff
    rcases hProaff o b a c ⟨line_comm a b ▸ hc_ab, hΛeq ▸ hcΛ⟩ with ⟨u, huL, hall⟩
    have hsub_dom : L \ ({o, u} : Set X) ⊆ domF := by
      intro x ⟨hxL, hxnot⟩
      have hxo : x ≠ o := fun h => hxnot (Or.inl h)
      have hxu : x ≠ u := fun h => hxnot (Or.inr h)
      rcases hall x ⟨hLeq ▸ hxL, hxu⟩ with ⟨y, hy_xc, hy_ob⟩
      have hyΛ : y ∈ Λ := hΛeq.symm ▸ hy_ob
      have hxy : x ≠ y := fun h => hxo (by
        have : x ∈ L ∩ Λ := ⟨hxL, h ▸ hyΛ⟩
        rw [hinter_eq] at this; exact this)
      have hc_xy : c ∈ line x y := mem_line_right_of_mem hy_xc hxy
      exact ⟨hxL, y, hyΛ, hc_xy⟩
    have hou_sub : ({o, u} : Set X) ⊆ L := by
      intro z hz; rcases hz with rfl | rfl
      · exact hoL
      · exact hLeq.symm ▸ huL
    calc #L = #((L \ ({o, u} : Set X)) ∪ ({o, u} : Set X) : Set X) := by
          rw [Set.sdiff_union_of_subset hou_sub]
      _ = #(L \ ({o, u} : Set X) : Set X) + #({o, u} : Set X) :=
          Cardinal.mk_union_of_disjoint disjoint_sdiff_self_left
      _ ≤ #domF + 2 := add_le_add (Cardinal.mk_le_mk_of_subset hsub_dom) (mk_pair_le_two o u)
      _ = #rngF + 2 := by rw [hdom_eq_rng]
      _ ≤ #(Λ \ {o} : Set X) + 2 := add_le_add (Cardinal.mk_le_mk_of_subset hrng_sub) le_rfl
      _ = #(Λ \ {o} : Set X) + (1 + 1) := by rw [one_add_one_eq_two]
      _ = (#(Λ \ {o} : Set X) + 1) + 1 := (add_assoc _ _ _).symm
      _ = #Λ + 1 := by rw [hΛ_split]
  · intro hProj
    have hdom_eq : domF = L \ {o} := by
      apply Subset.antisymm hdom_sub
      intro x ⟨hxL, hxo⟩
      have hxc : x ≠ c := fun h => hcL (h ▸ hxL)
      rcases hProj o b a c (line_comm a b ▸ hc_ab) x ⟨hLeq ▸ hxL, hxc⟩ with ⟨y, hy_xc, hy_ob⟩
      have hyΛ : y ∈ Λ := hΛeq.symm ▸ hy_ob
      have hxy : x ≠ y := fun h => hxo (by
        have : x ∈ L ∩ Λ := ⟨hxL, h ▸ hyΛ⟩
        rw [hinter_eq] at this; exact this)
      have hc_xy : c ∈ line x y := mem_line_right_of_mem hy_xc hxy
      exact ⟨hxL, y, hyΛ, hc_xy⟩
    have hrng_eq : rngF = Λ \ {o} := by
      apply Subset.antisymm hrng_sub
      intro y ⟨hyΛ, hyo⟩
      have hyc : y ≠ c := fun h => hcΛ (h ▸ hyΛ)
      rcases hProj o a b c hc_ab y ⟨hΛeq ▸ hyΛ, hyc⟩ with ⟨x, hx_yc, hx_oa⟩
      have hxL : x ∈ L := hLeq.symm ▸ hx_oa
      have hyx : y ≠ x := fun h => hyo (by
        have : y ∈ L ∩ Λ := ⟨h ▸ hxL, hyΛ⟩
        rw [hinter_eq] at this; exact this)
      have hc_xy : c ∈ line x y := line_comm y x ▸ mem_line_right_of_mem hx_yc hyx
      exact ⟨hyΛ, x, hxL, hc_xy⟩
    rw [← hL_split, ← hΛ_split, ← hdom_eq, ← hrng_eq, hdom_eq_rng]

/-- Proposition 3.3.25: If a liner `X` is `3`-long, then `flatHull (L ∪ Λ) ≠ L ∪ Λ`
    for any distinct lines `L, Λ` in `X`. -/
theorem flatHull_union_ne_union_of_isLong_three (h3 : IsLong X 3)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) (hne : L ≠ Λ) :
    flatHull (L ∪ Λ) ≠ L ∪ Λ := by
  rcases hL.exists_mem_not_mem_of_ne hΛ hne with ⟨x, hxL, hxΛ⟩
  rcases hΛ.exists_mem_not_mem_of_ne hL hne.symm with ⟨y, hyΛ, hyL⟩
  have hxy : x ≠ y := fun h => hyL (h ▸ hxL)
  rcases h3.exists_third_point hxy with ⟨z, hzxy, hzx, hzy⟩
  have hz_hull : z ∈ flatHull (L ∪ Λ) :=
    isFlat_flatHull _ x (subset_flatHull _ (Or.inl hxL))
      y (subset_flatHull _ (Or.inr hyΛ)) hzxy
  have hzL : z ∉ L := by
    intro hzL
    have hline : line x z = line x y :=
      line_eq_of_mem (refl_left x y) hzxy hzx.symm
    exact hyL (isFlat_of_isLine hL x hxL z hzL (hline.symm ▸ refl_right x y))
  have hzΛ : z ∉ Λ := by
    intro hzΛ
    have hline : line y z = line x y :=
      line_eq_of_mem (refl_right x y) hzxy hzy.symm
    exact hxΛ (isFlat_of_isLine hΛ y hyΛ z hzΛ (hline.symm ▸ refl_left x y))
  intro heq
  rw [heq] at hz_hull
  exact hz_hull.elim hzL hzΛ

/-- Corollary 3.3.26: Every `3`-long projective liner `X` is `2`-balanced. -/
theorem isKBalanced_two_of_isLong_three_and_isProjective
    (h3 : IsLong X 3) (hProj : IsProjective X) : IsKBalanced X 2 :=
  isKBalanced_two_of_concurrent_eq fun hconc =>
    (mk_line_of_inter_of_isProaffine_or_isProjective hconc.1 hconc.2.1
      (let ⟨o, ho, _⟩ := hconc.2.2; ⟨o, ho⟩)
      (flatHull_union_ne_union_of_isLong_three h3 hconc.1 hconc.2.1 hconc.ne)).2 hProj

/-- Corollary 3.3.28: Any lines `L, Λ` in a `3`-long proaffine liner `X` satisfy `#L ≤ #Λ + 2`. -/
theorem mk_line_le_add_two_of_isLong_three_and_isProaffine
    (h3 : IsLong X 3) (hProaff : IsProaffine X)
    {L Λ : Set X} (hL : IsLine L) (hΛ : IsLine Λ) :
    #L ≤ #Λ + 2 := by
  have hinter_le : ∀ {A B : Set X}, IsLine A → IsLine B → (A ∩ B).Nonempty → #A ≤ #B + 1 := by
    intro A B hA hB hinter
    by_cases hEq : A = B
    · rw [hEq]; exact le_self_add
    · exact (mk_line_of_inter_of_isProaffine_or_isProjective hA hB hinter
        (flatHull_union_ne_union_of_isLong_three h3 hA hB hEq)).1 hProaff
  by_cases hinter : (L ∩ Λ).Nonempty
  · calc #L ≤ #Λ + 1 := hinter_le hL hΛ hinter
      _ ≤ #Λ + 2 := add_le_add le_rfl (by norm_num)
  · rcases hL with ⟨x, w₁, hxw₁, rfl⟩
    rcases hΛ with ⟨y, w₂, hyw₂, rfl⟩
    have hxy : x ≠ y := fun h =>
      hinter ⟨x, refl_left x w₁, h ▸ refl_left y w₂⟩
    have hM : IsLine (line x y) := ⟨x, y, hxy, rfl⟩
    have h1 : #(line x w₁) ≤ #(line x y) + 1 :=
      hinter_le ⟨x, w₁, hxw₁, rfl⟩ hM
        ⟨x, refl_left x w₁, refl_left x y⟩
    have h2 : #(line x y) ≤ #(line y w₂) + 1 :=
      hinter_le hM ⟨y, w₂, hyw₂, rfl⟩
        ⟨y, refl_right x y, refl_left y w₂⟩
    calc #(line x w₁) ≤ #(line x y) + 1 := h1
      _ ≤ (#(line y w₂) + 1) + 1 := add_le_add h2 le_rfl
      _ = #(line y w₂) + (1 + 1) := add_assoc _ _ _
      _ = #(line y w₂) + 2 := by rw [one_add_one_eq_two]

/-- Corollary 3.3.29: Every `ℵ₀`-long proaffine liner is `2`-balanced. -/
theorem isKBalanced_two_of_isLong_aleph0_and_isProaffine
    (hInf : IsLong X ℵ₀) (hProaff : IsProaffine X) : IsKBalanced X 2 := by
  have h3 : IsLong X 3 := fun S hS =>
    le_trans (le_of_lt (Cardinal.lt_aleph0.mpr ⟨3, rfl⟩)) (hInf S hS)
  have hle : ∀ {L Λ : Set X}, IsLine L → IsLine Λ → #L ≤ #Λ := fun {L Λ} hL hΛ => by
    have h1 := mk_line_le_add_two_of_isLong_three_and_isProaffine h3 hProaff hL hΛ
    have h2 : (2 : Cardinal.{u}) ≤ #Λ :=
      le_trans (le_of_lt (Cardinal.lt_aleph0.mpr ⟨2, rfl⟩)) (hInf Λ hΛ)
    rwa [Cardinal.add_eq_left (hInf Λ hΛ) h2] at h1
  exact isKBalanced_two_of_concurrent_eq fun hconc =>
    le_antisymm (hle hconc.1 hconc.2.1) (hle hconc.2.1 hconc.1)

/-- Exercise 3.3.30: A liner `X` is proaffine if every line in `X` contains at most 3 points. -/
theorem isProaffine_of_mk_line_le_three (h3 : ∀ L : Set X, IsLine L → #L ≤ 3) :
    IsProaffine X := by
  intro o x y p ⟨hpxy, _⟩
  by_cases hoy : o = y
  · subst hoy
    refine ⟨o, refl_left o o, fun v ⟨hv, hvo⟩ => ?_⟩
    rw [line_self] at hv
    exact (hvo (mem_singleton_iff.mp hv)).elim
  · by_cases hpy : p = y
    · subst hpy
      refine ⟨p, refl_right o p, fun v ⟨hv, hvp⟩ => ?_⟩
      have hline : line v p = line o p :=
        line_eq_of_mem hv (refl_right o p) hvp
      exact ⟨o, hline ▸ refl_left o p, refl_left o x⟩
    · have hbase : ∀ v : X, (v = o ∨ v = y) → (line v p ∩ line o x).Nonempty := by
        rintro v (rfl | rfl)
        · exact ⟨v, refl_left v p, refl_left v x⟩
        · have hline : line v p = line x v :=
            line_eq_of_mem (refl_right x v) hpxy (Ne.symm hpy)
          exact ⟨x, hline ▸ refl_left x v, refl_right o x⟩
      by_cases hex : ∃ u ∈ line o y, u ≠ o ∧ u ≠ y
      · rcases hex with ⟨u, huoy, huo, huy⟩
        refine ⟨u, huoy, fun v ⟨hvoy, hvu⟩ => hbase v ?_⟩
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨hvo, hvy⟩
        have hsub : ({o, y, u, v} : Set X) ⊆ line o y := by
          intro z hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact refl_left z y
          · exact refl_right o z
          · exact huoy
          · exact hvoy
        have h4 : (4 : Cardinal.{u}) ≤ #(line o y) :=
          mk_quad_eq_four hoy huo.symm hvo.symm huy.symm hvy.symm
            (fun h => hvu (mem_singleton_iff.mpr h.symm)) ▸
            Cardinal.mk_le_mk_of_subset hsub
        exact not_lt_of_ge (le_trans h4 (h3 (line o y) ⟨o, y, hoy, rfl⟩)) (by norm_num)
      · push Not at hex
        refine ⟨o, refl_left o y, fun v ⟨hvoy, hvo⟩ => hbase v ?_⟩
        exact Or.inr (hex v hvoy hvo)

/-- Remark 3.3.33: A projective liner `X` has finite *order* `n : ℕ` if every line in `X`
    has cardinality `n + 1` (i.e., `X` is `2`-balanced with `|X|₂ = n + 1`). -/
def HasProjectiveOrder (X : Type u) [Liner X] (n : ℕ) : Prop :=
  IsProjective X ∧ IsKBalancedWith X 2 ((n + 1 : ℕ) : Cardinal.{u})

end Liner
