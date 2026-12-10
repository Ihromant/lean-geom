import Mathlib.Data.List.TFAE
import LeanGeom.Liner.Foundations.Independence
import LeanGeom.Liner.Foundations.Morphisms

/-!
# Subparallelity in Liners (§6.1)

Formalization of Chapter 6, Section 6.1 (Subparallelity):
- Definition 6.1.1 (`IsSubparallel`)
- Lemma 6.1.2 (`isSubparallel_iff_subset_of_inter_nonempty`)
- Exercise 6.1.3 (`isSubparallel_iff_forall_line`)
- Theorem 6.1.4 (`isSubparallel_tfae`, `isSubparallel_tfae_finite`)
- Corollary 6.1.5 (`isSubparallel_comm_of_rank_eq`)
- Corollary 6.1.7 (`eq_of_isSubparallel_of_rank_eq_of_inter_nonempty`)
- Proposition 6.1.8 (`rank_le_of_isSubparallel`)
- Proposition 6.1.9 (`IsFlatFun.isSubparallel_image`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 6.1.1.** A flat `A` is *subparallel* to a flat `B` if
`A ⊆ flatHull (insert a B)` for every `a ∈ A`. -/
def IsSubparallel (A B : Set X) : Prop :=
  ∀ a ∈ A, A ⊆ flatHull (insert a B)

/-- Any subset of `B` is subparallel to `B`. -/
theorem isSubparallel_of_subset {A B : Set X} (hAB : A ⊆ B) : IsSubparallel A B := by
  intro a _
  exact hAB.trans ((Set.subset_insert a B).trans (subset_flatHull _))

/-- **Lemma 6.1.2.** For two intersecting flats `A, B`, `A` is subparallel to `B`
if and only if `A ⊆ B`. -/
theorem isSubparallel_iff_subset_of_inter_nonempty {A B : Set X}
    (hB : IsFlat B) (hAB : (A ∩ B).Nonempty) :
    IsSubparallel A B ↔ A ⊆ B := by
  refine ⟨fun h => ?_, isSubparallel_of_subset⟩
  rcases hAB with ⟨o, hoA, hoB⟩
  have h1 : A ⊆ flatHull (insert o B) := h o hoA
  rwa [Set.insert_eq_of_mem hoB, flatHull_eq_self hB] at h1

/-- **Exercise 6.1.3.** A flat `A` is subparallel to `B` if and only if for every `a, b ∈ A`,
the flat `line a b` is subparallel to `B`. -/
theorem isSubparallel_iff_forall_line {A B : Set X} (hA : IsFlat A) :
    IsSubparallel A B ↔ ∀ a ∈ A, ∀ b ∈ A, IsSubparallel (line a b) B := by
  constructor
  · intro h a ha b hb x hx
    have hline : line a b ⊆ A := hA a ha b hb
    exact hline.trans (h x (hline hx))
  · intro h a ha b hb
    have ha_line : a ∈ line a b := pair_subset_line a b (Or.inl rfl)
    have hb_line : b ∈ line a b := pair_subset_line a b (Or.inr rfl)
    exact h a ha b hb a ha_line hb_line

private theorem relRank_union_left (B A : Set X) : relRank B (B ∪ A) = relRank B A := by
  unfold relRank
  congr 1
  ext κ
  constructor <;> rintro ⟨C, hC, rfl⟩
  · exact ⟨C, Set.subset_union_right.trans hC, rfl⟩
  · refine ⟨C, Set.union_subset ?_ hC, rfl⟩
    exact Set.subset_union_left.trans (subset_flatHull _)

private theorem cardinal_add_left_cancel_of_lt_aleph0 {a b c : Cardinal.{u}}
    (ha : a < Cardinal.aleph0) (h : a + b = a + c) : b = c := by
  rcases Cardinal.lt_aleph0.mp ha with ⟨n, rfl⟩
  by_cases hb : b < Cardinal.aleph0
  · rcases Cardinal.lt_aleph0.mp hb with ⟨m, rfl⟩
    by_cases hc : c < Cardinal.aleph0
    · rcases Cardinal.lt_aleph0.mp hc with ⟨k, rfl⟩
      norm_cast at h ⊢
      omega
    · rw [not_lt] at hc
      have h1 : (n : Cardinal.{u}) + c = c := Cardinal.add_eq_right hc (le_of_lt (ha.trans_le hc))
      rw [h1] at h
      have hlt : (n : Cardinal.{u}) + m < Cardinal.aleph0 := Cardinal.add_lt_aleph0 ha hb
      exact absurd (h ▸ hlt) (not_lt.mpr hc)
  · rw [not_lt] at hb
    have h1 : (n : Cardinal.{u}) + b = b := Cardinal.add_eq_right hb (le_of_lt (ha.trans_le hb))
    rw [h1] at h
    by_cases hc : c < Cardinal.aleph0
    · rcases Cardinal.lt_aleph0.mp hc with ⟨k, rfl⟩
      have hlt : (n : Cardinal.{u}) + k < Cardinal.aleph0 := Cardinal.add_lt_aleph0 ha hc
      exact absurd (h.symm ▸ hlt) (not_lt.mpr hb)
    · rw [not_lt] at hc
      rw [Cardinal.add_eq_right hc (le_of_lt (ha.trans_le hc))] at h
      exact h

private theorem rank_add_one_le_of_lt {a κ : Cardinal.{u}} (h : a < κ) : a + 1 ≤ κ := by
  by_cases hfin : a < Cardinal.aleph0
  · exact cardinal_add_one_le_of_lt hfin h
  · rw [not_lt] at hfin
    rw [Cardinal.add_eq_left hfin (le_of_lt (Cardinal.one_lt_aleph0.trans_le hfin))]
    exact le_of_lt h

/-- **Theorem 6.1.4 (1)–(3).** In a `κ`-ranked liner, for flats `A, B` with `rank B < κ`,
the conditions (1)–(3) are equivalent. -/
theorem isSubparallel_tfae {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hB : IsFlat B) (hBrk : rank B < κ) :
    List.TFAE [
      IsSubparallel A B,
      A ⊆ B ∨ ∃ a ∈ A, A ⊆ flatHull (insert a B) \ B,
      A ⊆ B ∨ (A ∩ B = ∅ ∧ relRank B A = 1)
    ] := by
  tfae_have 1 → 2 := by
    intro h
    by_cases hAB : A ⊆ B
    · exact Or.inl hAB
    · right
      have hdisj : A ∩ B = ∅ := by
        by_contra hne
        exact hAB ((isSubparallel_iff_subset_of_inter_nonempty hB
          (Set.nonempty_iff_ne_empty.mpr hne)).mp h)
      obtain ⟨a, haA, _⟩ := Set.not_subset.mp hAB
      refine ⟨a, haA, fun x hx => ⟨h a haA hx, fun hxB => ?_⟩⟩
      exact Set.notMem_empty x (hdisj ▸ ⟨hx, hxB⟩)
  tfae_have 2 → 3 := by
    rintro (hAB | ⟨a, haA, hsub⟩)
    · exact Or.inl hAB
    · right
      have hdisj : A ∩ B = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hxA => (hsub hxA).2
      refine ⟨hdisj, le_antisymm ?_ ?_⟩
      · have hle : relRank B A ≤ #({a} : Set X) := by
          apply relRank_le_mk_of_subset
          intro x hx
          have hx' := (hsub hx).1
          rwa [Set.union_singleton]
        simpa [Cardinal.mk_singleton] using hle
      · rw [Cardinal.one_le_iff_ne_zero]
        intro h0
        obtain ⟨C, hAC, hC0⟩ := exists_set_mk_eq_relRank B A
        have hC_empty : C = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          (Cardinal.mk_eq_zero_iff.mp (hC0.trans h0)).false ⟨x, hx⟩
        rw [hC_empty, Set.union_empty, flatHull_eq_self hB] at hAC
        exact (hsub haA).2 (hAC haA)
  tfae_have 3 → 1 := by
    rintro (hAB | ⟨hdisj, hr1⟩)
    · exact isSubparallel_of_subset hAB
    · have hEx : HasKExchange X κ := (isKRanked_iff_hasKExchange κ).mp hX
      obtain ⟨C, hAC, hC1⟩ := exists_set_mk_eq_relRank B A
      rw [hr1] at hC1
      have hne : Nonempty C := Cardinal.mk_ne_zero_iff.mp (by rw [hC1]; exact one_ne_zero)
      obtain ⟨⟨x, hx⟩⟩ := hne
      have hsub : C.Subsingleton := Cardinal.mk_le_one_iff_set_subsingleton.mp (le_of_eq hC1)
      have hCeq : C = {x} := Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hsub hy hx⟩
      subst hCeq
      rw [Set.union_singleton] at hAC
      obtain ⟨B', hB'B, hB'mk, hBB'⟩ := exists_subset_mk_eq_rank hEx (le_of_lt hBrk)
      have hflatB' : flatHull B' = B :=
        Set.Subset.antisymm (flatHull_minimal hB hB'B) hBB'
      intro a ha
      have haB : a ∉ B := fun haB => Set.notMem_empty a (hdisj ▸ ⟨ha, haB⟩)
      have ha_in : a ∈ flatHull (insert x B') := by
        have h1 : flatHull (insert x B) = flatHull (insert x B') := by
          rw [← hflatB', flatHull_insert_flatHull]
        exact h1 ▸ hAC ha
      have hx_in : x ∈ flatHull (insert a B') :=
        hEx B' (hB'mk.symm ▸ hBrk) x a ha_in (hflatB'.symm ▸ haB)
      have hsub : flatHull (insert x B) ⊆ flatHull (insert a B) := by
        apply flatHull_minimal (isFlat_flatHull _)
        rw [Set.insert_subset_iff]
        refine ⟨?_, (Set.subset_insert a B).trans (subset_flatHull _)⟩
        have h2 : flatHull (insert a B') ⊆ flatHull (insert a B) :=
          flatHull_mono (Set.insert_subset_insert hB'B)
        exact h2 hx_in
      exact hAC.trans hsub
  tfae_finish

/-- **Theorem 6.1.4 (3) → (4).** -/
theorem isSubparallel_cond3_imp_cond4 {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hBrk : rank B < κ) (h3 : A ⊆ B ∨ (A ∩ B = ∅ ∧ relRank B A = 1)) :
    A ⊆ B ∨ (A ∩ B = ∅ ∧ rank (A ∪ B) = rank B + 1) := by
  rcases h3 with hAB | ⟨hdisj, hr1⟩
  · exact Or.inl hAB
  · right
    refine ⟨hdisj, ?_⟩
    have hEx : HasKExchange X κ := (isKRanked_iff_hasKExchange κ).mp hX
    have hle : rank (B ∪ A) ≤ rank B + 1 := by
      have := rank_le_add_relRank B (B ∪ A)
      rwa [relRank_union_left, hr1] at this
    have hleκ : rank (B ∪ A) ≤ κ := hle.trans (rank_add_one_le_of_lt hBrk)
    have hEx' : HasKExchange X (rank (B ∪ A)) := hasKExchange_mono hleκ hEx
    rw [Set.union_comm,
      rank_eq_add_relRank (flatHull_mono (Set.subset_union_left : B ⊆ B ∪ A)) hEx',
      relRank_union_left, hr1]

/-- **Theorem 6.1.4 (1)–(4) (finite rank case).** If `rank B < ℵ₀`, then (1)–(3) are
also equivalent to (4). -/
theorem isSubparallel_tfae_finite {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hB : IsFlat B) (hBrk : rank B < κ) (hBfin : rank B < Cardinal.aleph0) :
    List.TFAE [
      IsSubparallel A B,
      A ⊆ B ∨ ∃ a ∈ A, A ⊆ flatHull (insert a B) \ B,
      A ⊆ B ∨ (A ∩ B = ∅ ∧ relRank B A = 1),
      A ⊆ B ∨ (A ∩ B = ∅ ∧ rank (A ∪ B) = rank B + 1)
    ] := by
  have h123 := isSubparallel_tfae (A := A) hX hB hBrk
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 2 ↔ 3 := h123.out 2 3
  tfae_have 3 → 4 := isSubparallel_cond3_imp_cond4 hX hBrk
  tfae_have 4 → 3 := by
    rintro (hAB | ⟨hdisj, hrk⟩)
    · exact Or.inl hAB
    · right
      refine ⟨hdisj, ?_⟩
      have hEx : HasKExchange X κ := (isKRanked_iff_hasKExchange κ).mp hX
      have hleκ : rank (B ∪ A) ≤ κ := by
        rw [Set.union_comm, hrk]
        exact cardinal_add_one_le_of_lt hBfin hBrk
      have hEx' : HasKExchange X (rank (B ∪ A)) := hasKExchange_mono hleκ hEx
      have heq : rank B + relRank B A = rank B + 1 := by
        rw [← relRank_union_left,
          ← rank_eq_add_relRank (flatHull_mono (Set.subset_union_left : B ⊆ B ∪ A)) hEx',
          Set.union_comm, hrk]
      exact cardinal_add_left_cancel_of_lt_aleph0 hBfin heq
  tfae_finish

/-- **Corollary 6.1.5.** In a `κ`-ranked liner with `κ` finite, if two flats `A, B`
satisfy `rank A = rank B < κ`, then `IsSubparallel A B ↔ IsSubparallel B A`. -/
theorem isSubparallel_comm_of_rank_eq {κ : Cardinal.{u}} (hX : IsKRanked X κ)
    (hκ : κ < Cardinal.aleph0) {A B : Set X} (hA : IsFlat A) (hB : IsFlat B)
    (hrk : rank A = rank B) (hBrk : rank B < κ) :
    IsSubparallel A B ↔ IsSubparallel B A := by
  suffices ∀ {U V : Set X}, IsFlat U → IsFlat V → rank U = rank V → rank V < κ →
      IsSubparallel U V → IsSubparallel V U from
    ⟨this hA hB hrk hBrk, this hB hA hrk.symm (hrk ▸ hBrk)⟩
  intro U V hU hV hUV hVrk hsub
  have hVfin : rank V < Cardinal.aleph0 := hVrk.trans hκ
  have h4 := ((isSubparallel_tfae_finite hX hV hVrk hVfin).out 1 4).mp hsub
  rcases h4 with hsubUV | ⟨hdisj, hrkUV⟩
  · have hEq : U = V := hX U V hU hV hsubUV hUV (hUV ▸ hVfin) (le_of_lt (hUV ▸ hVrk))
    exact hEq ▸ isSubparallel_of_subset Set.Subset.rfl
  · have hUrk : rank U < κ := hUV ▸ hVrk
    have hUfin : rank U < Cardinal.aleph0 := hUV ▸ hVfin
    have hiff := (isSubparallel_tfae_finite (A := V) hX hU hUrk hUfin).out 1 4
    rw [hiff]
    exact Or.inr ⟨by rwa [Set.inter_comm], by rwa [Set.union_comm, hUV]⟩

/-- **Corollary 6.1.7.** Let `A, B` be two flats in a `rank B`-ranked liner with
`IsSubparallel A B` and `rank A = rank B < ℵ₀`. If `(A ∩ B).Nonempty`, then `A = B`. -/
theorem eq_of_isSubparallel_of_rank_eq_of_inter_nonempty {A B : Set X}
    (hX : IsKRanked X (rank B)) (hA : IsFlat A) (hB : IsFlat B)
    (hsub : IsSubparallel A B) (hrk : rank A = rank B) (hfin : rank B < Cardinal.aleph0)
    (hinter : (A ∩ B).Nonempty) : A = B := by
  have hAB : A ⊆ B := (isSubparallel_iff_subset_of_inter_nonempty hB hinter).mp hsub
  exact hX A B hA hB hAB hrk (hrk ▸ hfin) (le_of_eq hrk)

/-- **Proposition 6.1.8.** Let `A, B` be two flats in a `κ`-ranked liner.
If `rank B < κ`, `IsSubparallel A B`, and `B.Nonempty`, then `rank A ≤ rank B`. -/
theorem rank_le_of_isSubparallel {κ : Cardinal.{u}} (hX : IsKRanked X κ) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hBrk : rank B < κ)
    (hsub : IsSubparallel A B) (hBne : B.Nonempty) : rank A ≤ rank B := by
  have h3 := ((isSubparallel_tfae hX hB hBrk).out 1 3).mp hsub
  rcases h3 with hAB | ⟨hdisj, hr1⟩
  · exact rank_mono hAB
  · have hle : rank A ≤ rank B + 1 := by
      have := rank_le_add_relRank B A
      rwa [hr1] at this
    by_cases hBfin : rank B < Cardinal.aleph0
    · by_contra hgt
      rw [not_le] at hgt
      have hrkA : rank A = rank B + 1 :=
        le_antisymm hle (cardinal_add_one_le_of_lt hBfin hgt)
      have h4 := isSubparallel_cond3_imp_cond4 hX hBrk (Or.inr ⟨hdisj, hr1⟩)
      have hrkAB : rank (A ∪ B) = rank B + 1 := by
        rcases h4 with hAB | ⟨_, heq⟩
        · exact absurd (rank_mono hAB) (not_le.mpr hgt)
        · exact heq
      have hA_eq : A = flatHull (A ∪ B) := by
        apply hX A (flatHull (A ∪ B)) hA (isFlat_flatHull _)
          (Set.subset_union_left.trans (subset_flatHull _))
        · rw [rank_flatHull, hrkA, hrkAB]
        · rw [hrkA]
          exact Cardinal.add_lt_aleph0 hBfin Cardinal.one_lt_aleph0
        · rw [hrkA]
          exact cardinal_add_one_le_of_lt hBfin hBrk
      obtain ⟨b, hbB⟩ := hBne
      have hbA : b ∈ A := hA_eq ▸ subset_flatHull _ (Or.inr hbB)
      exact Set.notMem_empty b (hdisj ▸ ⟨hbA, hbB⟩)
    · rw [not_lt] at hBfin
      have h1 : rank B + 1 = rank B :=
        Cardinal.add_eq_left hBfin (le_of_lt (Cardinal.one_lt_aleph0.trans_le hBfin))
      rwa [h1] at hle

/-- **Proposition 6.1.9.** If `f : X → Y` is a flat function between liners and `A, B`
are flats in `X` with `IsSubparallel A B`, then `IsSubparallel (f '' A) (f '' B)`. -/
theorem IsFlatFun.isSubparallel_image {Y : Type u} [Liner Y] {f : X → Y} (hf : IsFlatFun f)
    {A B : Set X} (hsub : IsSubparallel A B) :
    IsSubparallel (f '' A) (f '' B) := by
  rintro y ⟨x, hxA, rfl⟩
  have hpre : IsFlat (f ⁻¹' flatHull (insert (f x) (f '' B))) :=
    hf.2 _ (isFlat_flatHull _)
  have hBx : insert x B ⊆ f ⁻¹' flatHull (insert (f x) (f '' B)) := by
    rw [Set.insert_subset_iff]
    refine ⟨subset_flatHull _ (Set.mem_insert _ _), fun b hb => ?_⟩
    exact subset_flatHull _ (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have hA_sub : A ⊆ f ⁻¹' flatHull (insert (f x) (f '' B)) :=
    (hsub x hxA).trans (flatHull_minimal hpre hBx)
  exact Set.image_subset_iff.mpr hA_sub

end Liner
