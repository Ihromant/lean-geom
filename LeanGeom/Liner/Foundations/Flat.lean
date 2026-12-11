import LeanGeom.Liner.Foundations.Basic
import Mathlib.Data.Finset.Basic

/-!
# Closed Sets, Flats, and Flat Hulls (§1.3–1.5)

Closed sets (`IsClosed`, `closure`, `IsDense`, `density`), flats (`IsFlat`, `IsHyperplane`),
and flat hulls (`flatHull`, `flatIter`), together with basic algebraic properties of `flatHull`.
-/

open Set Cardinal

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ## 1.3. Closed sets in liners -/

/-- Definition 1.3.1: A subset `A` is closed if the intersection of any two distinct lines
    determined by points of `A` is contained in `A`. -/
def IsClosed (A : Set X) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → c ≠ d → line a b ≠ line c d → line a b ∩ line c d ⊆ A

/-- Exercise 1.3.2: Any subset of cardinality `≤ 3` is closed. -/
theorem isClosed_of_mk_le_three {A : Set X} (hA : #A ≤ 3) : IsClosed A := by
  intro a ha b hb c hc d hd hab hcd hne x ⟨hxab, hxcd⟩
  by_cases hshare : a = c ∨ a = d ∨ b = c ∨ b = d
  · have hmem : ∀ p ∈ A, p ∈ line a b → p ∈ line c d → x ∈ A := by
      intro p hp hpab hpcd
      by_cases hxp : x = p
      · exact hxp ▸ hp
      · exact (hne ((line_eq_of_mem hxab hpab hxp).symm.trans
          (line_eq_of_mem hxcd hpcd hxp))).elim
    rcases hshare with rfl | rfl | rfl | rfl
    · exact hmem a ha (refl_left a b) (refl_left a d)
    · exact hmem a ha (refl_left a b) (refl_right c a)
    · exact hmem b hb (refl_right a b) (refl_left b d)
    · exact hmem b hb (refl_right a b) (refl_right c b)
  · exfalso
    push Not at hshare
    rcases hshare with ⟨hac, had, hbc, hbd⟩
    have hsub : ({a, b, c, d} : Set X) ⊆ A := by
      rintro z (rfl | rfl | rfl | rfl) <;> assumption
    have h4 : #({a, b, c, d} : Set X) = 4 := by
      rw [Cardinal.mk_insert (by simp [hab, hac, had]),
        Cardinal.mk_insert (by simp [hbc, hbd]),
        Cardinal.mk_insert (by simp [hcd]),
        Cardinal.mk_singleton]
      exact_mod_cast (rfl : 1 + 1 + 1 + 1 = 4)
    have hle : (4 : Cardinal.{u}) ≤ 3 := h4 ▸ (Cardinal.mk_le_mk_of_subset hsub).trans hA
    exact not_le.mpr (show (3 : Cardinal.{u}) < 4 by exact_mod_cast Nat.lt_succ_self 3) hle

/-- Exercise 1.3.3: The intersection of any family of closed sets is closed. -/
lemma isClosed_sInter {𝒞 : Set (Set X)} (h : ∀ C ∈ 𝒞, IsClosed C) :
    IsClosed (⋂₀ 𝒞) := by
  intro a ha b hb c hc d hd hab hcd hne x hx C hC
  exact h C hC a (ha C hC) b (hb C hC) c (hc C hC) d (hd C hC) hab hcd hne hx

/-- Definition 1.3.4: The closure `⟨A⟩` of a subset `A`
    is the smallest closed set containing `A`. -/
def closure (A : Set X) : Set X :=
  ⋂₀ {C : Set X | IsClosed C ∧ A ⊆ C}

/-- Definition 1.3.6: A subset `D` is dense if its closure is the whole liner. -/
def IsDense (D : Set X) : Prop :=
  closure D = Set.univ

/-- Definition 1.3.8: The density `d(X)` of a liner `X`. -/
noncomputable def density (X : Type u) [Liner X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ D : Set X, IsDense D ∧ #D = κ}

/-! ## 1.4. Flat sets in liners -/

/-- Definition 1.4.1: A subset `A` is flat if it contains the line through any two of its points. -/
def IsFlat (A : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, line x y ⊆ A

/-- Proposition 1.4.2: Every line is a flat. -/
lemma isFlat_of_isLine {S : Set X} (hS : IsLine S) : IsFlat S := by
  rcases hS with ⟨a, b, _, rfl⟩
  intro x hx y hy
  by_cases hxy : x = y
  · subst hxy; rw [line_self]; exact singleton_subset_iff.mpr hx
  · rw [line_eq_of_mem hx hy hxy]

lemma isClosed_of_isFlat {F : Set X} (hF : IsFlat F) : IsClosed F :=
  fun a ha b hb _ _ _ _ _ _ _ _ hx => hF a ha b hb hx.1

omit [Liner X] in
private lemma mk_le_card_of_subset_biUnion_subsingleton {T : Set X} {s : Finset (Set X)}
    (hT : T ⊆ ⋃ F ∈ s, F) (hsub : ∀ F ∈ s, (T ∩ F).Subsingleton) :
    #T ≤ (s.card : Cardinal.{u}) := by
  classical
  induction s using Finset.induction generalizing T with
  | empty =>
    have hTe : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    simp [hTe]
  | @insert F s hFs ih =>
    have hsplit : T ⊆ (T ∩ F) ∪ (T \ F) := fun x hx =>
      if hxF : x ∈ F then Or.inl ⟨hx, hxF⟩ else Or.inr ⟨hx, hxF⟩
    have h1 : #(T ∩ F : Set X) ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr (hsub F (Finset.mem_insert_self F s))
    have h2 : #(T \ F : Set X) ≤ (s.card : Cardinal.{u}) := by
      refine ih (fun x ⟨hxT, hxF⟩ => ?_) (fun G hGs =>
        (hsub G (Finset.mem_insert_of_mem hGs)).anti (inter_subset_inter_left G sdiff_subset))
      rcases mem_iUnion₂.mp (hT hxT) with ⟨G, hG, hxG⟩
      rcases Finset.mem_insert.mp hG with rfl | hGs
      · exact (hxF hxG).elim
      · exact mem_biUnion hGs hxG
    calc #T ≤ #((T ∩ F) ∪ (T \ F) : Set X) := Cardinal.mk_le_mk_of_subset hsplit
      _ ≤ #(T ∩ F : Set X) + #(T \ F : Set X) := Cardinal.mk_union_le _ _
      _ ≤ 1 + (s.card : Cardinal.{u}) := add_le_add h1 h2
      _ = ((insert F s).card : Cardinal.{u}) := by
        rw [Finset.card_insert_of_notMem hFs, Nat.cast_add, Nat.cast_one, add_comm]

/-- Proposition 1.4.3: If a flat `A` is covered by a finite nonempty family `ℱ` of flats
    in an `(|ℱ| + 1)`-long liner, then `A ⊆ F` for some `F ∈ ℱ`. -/
theorem exists_subset_of_subset_biUnion_flats {A : Set X} (hA : IsFlat A)
    {ℱ : Finset (Set X)} (hℱne : ℱ.Nonempty) (hℱ : ∀ F ∈ ℱ, IsFlat F)
    (hcov : A ⊆ ⋃ F ∈ ℱ, F) (hLong : IsLong X ((ℱ.card + 1 : ℕ) : Cardinal.{u})) :
    ∃ F ∈ ℱ, A ⊆ F := by
  classical
  induction hn : ℱ.card using Nat.strong_induction_on generalizing ℱ with
  | _ n ih =>
    by_cases hmin : ∃ 𝒢 ⊂ ℱ, 𝒢.Nonempty ∧ A ⊆ ⋃ F ∈ 𝒢, F
    · rcases hmin with ⟨𝒢, h𝒢ss, h𝒢ne, h𝒢cov⟩
      have hlt : 𝒢.card < n := hn ▸ Finset.card_lt_card h𝒢ss
      have hLong𝒢 : IsLong X ((𝒢.card + 1 : ℕ) : Cardinal.{u}) := by
        intro S hS
        have hle : ((𝒢.card + 1 : ℕ) : Cardinal.{u}) ≤ ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := by
          exact_mod_cast Nat.add_le_add_right (Finset.card_le_card h𝒢ss.1) 1
        exact hle.trans (hLong S hS)
      rcases ih 𝒢.card hlt h𝒢ne (fun F hF => hℱ F (h𝒢ss.1 hF)) h𝒢cov hLong𝒢 rfl with
        ⟨F, hF𝒢, hAF⟩
      exact ⟨F, h𝒢ss.1 hF𝒢, hAF⟩
    · push Not at hmin
      by_cases h1 : ℱ.card = 1
      · rcases Finset.card_eq_one.mp h1 with ⟨F, rfl⟩
        exact ⟨F, Finset.mem_singleton_self F, by simpa using hcov⟩
      · have hgt1 : 1 < ℱ.card :=
          Nat.lt_of_le_of_ne (Finset.Nonempty.card_pos hℱne) (Ne.symm h1)
        rcases hℱne with ⟨E, hEℱ⟩
        let ℰ : Finset (Set X) := ℱ.erase E
        have hℰss : ℰ ⊂ ℱ := Finset.erase_ssubset hEℱ
        have hℰne : ℰ.Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hEℱ]; omega)
        have hnotℰ : ¬ A ⊆ ⋃ F ∈ ℰ, F := hmin ℰ hℰss hℰne
        rw [Set.not_subset] at hnotℰ
        rcases hnotℰ with ⟨p, hpA, hpℰ⟩
        have hpE : p ∈ E := by
          rcases mem_iUnion₂.mp (hcov hpA) with ⟨F, hFℱ, hpF⟩
          by_cases hFE : F = E
          · exact hFE ▸ hpF
          · exact (hpℰ (mem_biUnion (Finset.mem_erase.mpr ⟨hFE, hFℱ⟩) hpF)).elim
        have hEss : ({E} : Finset (Set X)) ⊂ ℱ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hEℱ, ?_⟩
          intro hEq
          rw [← hEq, Finset.card_singleton] at hgt1
          exact lt_irrefl 1 hgt1
        have hnotE : ¬ A ⊆ ⋃ F ∈ ({E} : Finset (Set X)), F :=
          hmin {E} hEss (Finset.singleton_nonempty E)
        rw [Set.not_subset] at hnotE
        rcases hnotE with ⟨q, hqA, hqE⟩
        have hqE' : q ∉ E := fun h => hqE (mem_biUnion (Finset.mem_singleton_self E) h)
        have hpq : p ≠ q := fun h => hqE' (h ▸ hpE)
        have hsub : ∀ F ∈ ℱ, (line p q ∩ F).Subsingleton := by
          intro F hFℱ u hu v hv
          by_contra huv
          have hline : line p q ⊆ F := by
            rw [← line_eq_of_mem hu.1 hv.1 huv]
            exact hℱ F hFℱ u hu.2 v hv.2
          by_cases hFE : F = E
          · exact hqE' (hFE ▸ hline (refl_right p q))
          · exact hpℰ (mem_biUnion (Finset.mem_erase.mpr ⟨hFE, hFℱ⟩) (hline (refl_left p q)))
        have hle : #(line p q) ≤ (ℱ.card : Cardinal.{u}) :=
          mk_le_card_of_subset_biUnion_subsingleton ((hA p hpA q hqA).trans hcov) hsub
        have hge : ((ℱ.card + 1 : ℕ) : Cardinal.{u}) ≤ #(line p q) :=
          hLong (line p q) ⟨p, q, hpq, rfl⟩
        have hbad : ((ℱ.card + 1 : ℕ) : Cardinal.{u}) ≤ (ℱ.card : Cardinal.{u}) := hge.trans hle
        exact absurd (by exact_mod_cast hbad : ℱ.card + 1 ≤ ℱ.card) (Nat.not_succ_le_self _)

/-- Definition 1.4.4: `A` is a hyperplane in `B`. -/
def IsHyperplane (A B : Set X) : Prop :=
  IsFlat A ∧ IsFlat B ∧ A ⊂ B ∧ ∀ C : Set X, IsFlat C → A ⊆ C → C ⊆ B → C = A ∨ C = B

/-! ## 1.5. Flat hulls of sets in liners -/

lemma isFlat_sInter {ℱ : Set (Set X)} (h : ∀ F ∈ ℱ, IsFlat F) :
    IsFlat (⋂₀ ℱ) := by
  intro x hx y hy z hz F hF
  exact h F hF x (hx F hF) y (hy F hF) hz

/-- The flat hull `flatHull A` (denoted `\overline{A}`) is the smallest flat containing `A`. -/
def flatHull (A : Set X) : Set X :=
  ⋂₀ {F : Set X | IsFlat F ∧ A ⊆ F}

lemma subset_flatHull (A : Set X) : A ⊆ flatHull A :=
  fun _ hx _ hF => hF.2 hx

lemma isFlat_flatHull (A : Set X) : IsFlat (flatHull A) :=
  isFlat_sInter (fun _ hF => hF.1)

lemma flatHull_minimal {A F : Set X} (hF : IsFlat F) (hAF : A ⊆ F) :
    flatHull A ⊆ F :=
  sInter_subset_of_mem ⟨hF, hAF⟩

lemma flatHull_mono {A B : Set X} (h : A ⊆ B) : flatHull A ⊆ flatHull B :=
  flatHull_minimal (isFlat_flatHull B) (h.trans (subset_flatHull B))

lemma flatHull_eq_self {A : Set X} (hA : IsFlat A) : flatHull A = A :=
  Subset.antisymm (flatHull_minimal hA Subset.rfl) (subset_flatHull A)

lemma flatHull_flatHull (A : Set X) : flatHull (flatHull A) = flatHull A :=
  flatHull_eq_self (isFlat_flatHull A)

lemma flatHull_union_flatHull_left (A B : Set X) :
    flatHull (flatHull A ∪ B) = flatHull (A ∪ B) := by
  apply Subset.antisymm
  · refine flatHull_minimal (isFlat_flatHull (A ∪ B)) ?_
    exact union_subset (flatHull_mono subset_union_left)
      (subset_union_right.trans (subset_flatHull _))
  · exact flatHull_mono (union_subset_union_left B (subset_flatHull A))

lemma flatHull_union_flatHull_right (A B : Set X) :
    flatHull (A ∪ flatHull B) = flatHull (A ∪ B) := by
  rw [union_comm, flatHull_union_flatHull_left, union_comm]

lemma flatHull_insert_flatHull (A : Set X) (x : X) :
    flatHull (insert x (flatHull A)) = flatHull (insert x A) := by
  rw [← singleton_union, flatHull_union_flatHull_right, singleton_union]

lemma isFlat_empty : IsFlat (∅ : Set X) :=
  fun _ hx => False.elim hx

lemma flatHull_empty : flatHull (∅ : Set X) = ∅ :=
  flatHull_eq_self isFlat_empty

lemma isFlat_singleton (x : X) : IsFlat ({x} : Set X) := by
  intro a ha b hb
  rw [mem_singleton_iff] at ha hb
  subst ha; subst hb
  rw [line_self]

lemma flatHull_singleton (x : X) : flatHull ({x} : Set X) = {x} :=
  flatHull_eq_self (isFlat_singleton x)

lemma flatHull_pair (x y : X) : flatHull ({x, y} : Set X) = line x y := by
  apply Subset.antisymm
  · by_cases hxy : x = y
    · subst hxy
      rw [pair_eq_singleton, flatHull_singleton, line_self]
    · exact flatHull_minimal (isFlat_of_isLine ⟨x, y, hxy, rfl⟩) (pair_subset_line x y)
  · exact isFlat_flatHull {x, y} x (subset_flatHull _ (Or.inl rfl))
      y (subset_flatHull _ (Or.inr rfl))

/-- Exercise 1.5.1: For `A ⊆ B`, `closure A ⊆ flatHull A ⊆ flatHull B`. -/
theorem closure_subset_flatHull_subset {A B : Set X} (hAB : A ⊆ B) :
    closure A ⊆ flatHull A ∧ flatHull A ⊆ flatHull B :=
  ⟨sInter_subset_of_mem ⟨isClosed_of_isFlat (isFlat_flatHull A), subset_flatHull A⟩,
   flatHull_mono hAB⟩

/-- Proposition 1.5.2: The flat hull of `A` is the union of flat hulls of finite subsets of `A`. -/
lemma mem_flatHull_iff_exists_finset {A : Set X} {x : X} :
    x ∈ flatHull A ↔ ∃ F : Finset X, (F : Set X) ⊆ A ∧ x ∈ flatHull (F : Set X) := by
  classical
  constructor
  · intro hx
    let U : Set X := ⋃ F ∈ {F : Finset X | (F : Set X) ⊆ A}, flatHull (F : Set X)
    have hAU : A ⊆ U := by
      intro a ha
      refine mem_biUnion (show ({a} : Finset X) ∈ {F : Finset X | (F : Set X) ⊆ A} by
        simp [ha]) ?_
      exact subset_flatHull _ (by simp)
    have hUflat : IsFlat U := by
      intro u hu v hv
      rcases mem_iUnion₂.mp hu with ⟨Fu, hFu, hux⟩
      rcases mem_iUnion₂.mp hv with ⟨Fv, hFv, hvy⟩
      have hFuv : ((Fu ∪ Fv : Finset X) : Set X) ⊆ A := by
        rw [Finset.coe_union]; exact union_subset hFu hFv
      have hu' : u ∈ flatHull ((Fu ∪ Fv : Finset X) : Set X) :=
        flatHull_mono (by rw [Finset.coe_union]; exact subset_union_left) hux
      have hv' : v ∈ flatHull ((Fu ∪ Fv : Finset X) : Set X) :=
        flatHull_mono (by rw [Finset.coe_union]; exact subset_union_right) hvy
      exact fun z hz =>
        mem_biUnion (show (Fu ∪ Fv : Finset X) ∈ {F : Finset X | (F : Set X) ⊆ A} from hFuv)
          (isFlat_flatHull _ u hu' v hv' hz)
    have hxU : x ∈ U := flatHull_minimal hUflat hAU hx
    rcases mem_iUnion₂.mp hxU with ⟨F, hFA, hxF⟩
    exact ⟨F, hFA, hxF⟩
  · rintro ⟨F, hFA, hxF⟩
    exact flatHull_mono hFA hxF

/-- Union of lines connecting points of `S` and `T`. -/
def lineUnion (S T : Set X) : Set X :=
  ⋃ s ∈ S, ⋃ t ∈ T, line s t

/-- Iterative sequence `A₀ = A`, `Aₙ₊₁ = lineUnion Aₙ Aₙ`. -/
def flatIter (A : Set X) : ℕ → Set X
  | 0 => A
  | n + 1 => lineUnion (flatIter A n) (flatIter A n)

lemma flatIter_subset_succ (A : Set X) (n : ℕ) : flatIter A n ⊆ flatIter A (n + 1) := by
  intro x hx
  exact mem_biUnion hx (mem_biUnion hx (refl_left x x))

lemma flatIter_mono (A : Set X) {m n : ℕ} (h : m ≤ n) : flatIter A m ⊆ flatIter A n := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (flatIter_subset_succ A _)

/-- Exercise 1.5.3: `flatHull A = ⋃ n, flatIter A n`. -/
theorem flatHull_eq_iUnion_flatIter (A : Set X) :
    flatHull A = ⋃ n : ℕ, flatIter A n := by
  apply Subset.antisymm
  · refine flatHull_minimal ?_ (subset_iUnion (flatIter A) 0)
    intro x hx y hy z hz
    rcases mem_iUnion.mp hx with ⟨m, hxm⟩
    rcases mem_iUnion.mp hy with ⟨k, hyk⟩
    have hx' : x ∈ flatIter A (max m k) := flatIter_mono A (le_max_left m k) hxm
    have hy' : y ∈ flatIter A (max m k) := flatIter_mono A (le_max_right m k) hyk
    exact mem_iUnion.mpr ⟨max m k + 1, mem_biUnion hx' (mem_biUnion hy' hz)⟩
  · refine iUnion_subset fun n => ?_
    induction n with
    | zero => exact subset_flatHull A
    | succ n ih =>
      intro z hz
      rcases mem_iUnion₂.mp hz with ⟨s, hs, hzt⟩
      rcases mem_iUnion₂.mp hzt with ⟨t, ht, hzst⟩
      exact isFlat_flatHull A s (ih hs) t (ih ht) hzst

end Liner
