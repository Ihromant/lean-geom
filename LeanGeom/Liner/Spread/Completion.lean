import LeanGeom.Liner.Spread.Spreading

/-!
# The Spread Completion of a Liner (Chapter 7, §7.5)

This file defines the boundary `Boundary X` (directions / parallel classes of spreading
lines) and the spread completion `SpreadCompletion X := X ⊕ Boundary X` of a 3-ranked
liner `X`, and establishes:
- The line relation `spreadL` makes `SpreadCompletion X` a liner when `X` is 3-ranked
  (Lemma 7.5.1, Definition 7.5.2).
- The structure of lines in `SpreadCompletion X` (Lemma 7.5.3).
- Unique extension of liner isomorphisms `X ≃ Y` to `SpreadCompletion X ≃ SpreadCompletion Y`
  (Proposition 7.5.4, Definition 7.5.5).
-/

universe u

namespace Liner

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- The boundary `∂X` of a liner `X`: the set of parallel classes (directions) of
spreading lines in `X`. -/
def Boundary (X : Type u) [Liner X] : Type u :=
  {d : Set (Set X) // ∃ L : Set X, IsSpreadingLine L ∧ d = parallelClass L}

/-- **Definition 7.5.2 (underlying type).** The spread completion `X̄ = X ⊕ ∂X` of a liner `X`. -/
abbrev SpreadCompletion (X : Type u) [Liner X] : Type u :=
  X ⊕ Boundary X

namespace Boundary

/-- Every direction `d : Boundary X` is a spread of lines in `X`. -/
theorem isSpread (d : Boundary X) : IsSpread d.1 := by
  obtain ⟨L, hL, hd⟩ := d.2
  exact hd ▸ hL.2.1

/-- Every line belonging to a direction `d : Boundary X` is a spreading line whose
parallel class equals `d.1`. -/
theorem parallelClass_eq (d : Boundary X) {L : Set X} (hL : L ∈ d.1) :
    parallelClass L = d.1 := by
  obtain ⟨M, hM, hd⟩ := d.2
  rw [hd] at hL ⊢
  exact (hM.2.2 L hL).symm

/-- Every line in a direction is a spreading line. -/
theorem isSpreadingLine_of_mem (d : Boundary X) {L : Set X} (hL : L ∈ d.1) :
    IsSpreadingLine L := by
  obtain ⟨M, hM, hd⟩ := d.2
  rw [hd] at hL
  have heq : parallelClass L = parallelClass M := (hM.2.2 L hL).symm
  refine ⟨hL.1, heq ▸ hM.2.1, fun Λ hΛ => ?_⟩
  rw [heq] at hΛ ⊢
  exact hM.2.2 Λ hΛ

/-- Two directions sharing a common line are equal. -/
theorem eq_of_mem_mem {d₁ d₂ : Boundary X} {L : Set X} (h₁ : L ∈ d₁.1) (h₂ : L ∈ d₂.1) :
    d₁ = d₂ := by
  apply Subtype.ext
  exact (d₁.parallelClass_eq h₁).symm.trans (d₂.parallelClass_eq h₂)

/-- Every direction contains a unique line through any given point `x : X`. -/
theorem existsUnique_line (d : Boundary X) (x : X) : ∃! L : Set X, L ∈ d.1 ∧ x ∈ L :=
  d.isSpread.2 x

/-- If `d : Boundary X` exists, then `X` is nonempty. -/
theorem nonempty_carrier (d : Boundary X) : Nonempty X := by
  obtain ⟨L, hL, _⟩ := d.2
  obtain ⟨a, _, _, _, _⟩ := hL.1.exists_two_ne
  exact ⟨a⟩

/-- Construct a direction from a spreading line. -/
def ofSpreading {L : Set X} (hL : IsSpreadingLine L) : Boundary X :=
  ⟨parallelClass L, L, hL, rfl⟩

theorem mem_ofSpreading {L : Set X} (hL : IsSpreadingLine L) : L ∈ (ofSpreading hL).1 :=
  mem_parallelClass_self hL.1

end Boundary

/-- The ternary line relation `L̄` on `SpreadCompletion X = X ⊕ Boundary X`. -/
def spreadL : SpreadCompletion X → SpreadCompletion X → SpreadCompletion X → Prop
  | Sum.inl x, Sum.inl y, Sum.inl z => L x y z
  | Sum.inl x, Sum.inl y, Sum.inr d => x = y ∨ line x y ∈ d.1
  | Sum.inl x, Sum.inr d, Sum.inl z => line x z ∈ d.1
  | Sum.inr d, Sum.inl y, Sum.inl z => y = z ∨ line y z ∈ d.1
  | Sum.inl _, Sum.inr d₁, Sum.inr d₂ => d₁ = d₂
  | Sum.inr d₁, Sum.inr d₂, Sum.inl _ => d₁ = d₂
  | Sum.inr _, Sum.inl _, Sum.inr _ => False
  | Sum.inr d₁, Sum.inr d₂, Sum.inr d₃ =>
      ∀ A ∈ d₁.1, ∀ B ∈ d₂.1, ∀ C ∈ d₃.1, (A ∩ B ∩ C).Nonempty → B ⊆ flatHull (A ∪ C)

/-- **Lemma 7.5.1 & Definition 7.5.2.** If `X` is 3-ranked, then `spreadL` is a line
relation on `SpreadCompletion X`, defining the *spread completion* of `X`. -/
@[instance_reducible]
def spreadCompletionLiner (h3rk : IsKRanked X 3) : Liner (SpreadCompletion X) where
  L := spreadL
  identity := by
    intro a b h
    rcases a with x | d₁ <;> rcases b with y | d₂
    · exact congrArg Sum.inl (Liner.identity h)
    · exfalso
      have hline : IsLine (line x x) := d₂.isSpread.1 _ h
      obtain ⟨u, v, huv, heq⟩ := hline
      rw [line_self] at heq
      have hu : u = x := Set.mem_singleton_iff.mp (heq.symm ▸ (refl_left u v : u ∈ line u v))
      have hv : v = x := Set.mem_singleton_iff.mp (heq.symm ▸ (refl_right u v : v ∈ line u v))
      exact huv (hu.trans hv.symm)
    · exact False.elim h
    · obtain ⟨p⟩ := d₁.nonempty_carrier
      obtain ⟨A, ⟨hAd₁, hpA⟩, _⟩ := d₁.existsUnique_line p
      obtain ⟨B, ⟨hBd₂, hpB⟩, _⟩ := d₂.existsUnique_line p
      have hsub : B ⊆ flatHull (A ∪ A) := h A hAd₁ B hBd₂ A hAd₁ ⟨p, ⟨hpA, hpB⟩, hpA⟩
      rw [Set.union_self, flatHull_eq_self (isFlat_of_isLine (d₁.isSpread.1 A hAd₁))] at hsub
      obtain ⟨u, huB, v, hvB, huv⟩ := (d₂.isSpread.1 B hBd₂).exists_two_ne
      have hAB : A = B := (d₁.isSpread.1 A hAd₁).eq_of_mem_two (d₂.isSpread.1 B hBd₂)
        (hsub huB) (hsub hvB) huB hvB huv
      exact congrArg Sum.inr (Boundary.eq_of_mem_mem hAd₁ (hAB ▸ hBd₂))
  refl := by
    intro a b
    rcases a with x | d₁ <;> rcases b with y | d₂
    · exact Liner.refl x y
    · exact ⟨Or.inl rfl, rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · refine ⟨fun A hA B hB C _ ⟨p, ⟨hpA, hpB⟩, _⟩ => ?_,
        fun A _ B hB C hC ⟨p, ⟨_, hpB⟩, hpC⟩ => ?_⟩
      · obtain ⟨M, _, hM⟩ := d₁.existsUnique_line p
        have hAB : A = B := (hM A ⟨hA, hpA⟩).trans (hM B ⟨hB, hpB⟩).symm
        exact hAB ▸ Set.Subset.trans Set.subset_union_left (subset_flatHull _)
      · obtain ⟨M, _, hM⟩ := d₂.existsUnique_line p
        have hBC : B = C := (hM B ⟨hB, hpB⟩).trans (hM C ⟨hC, hpC⟩).symm
        exact hBC ▸ Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  exchange := by
    intro a b x y haxb hayb hxy
    rcases a with a | a <;> rcases b with b | b <;> rcases x with x | x <;> rcases y with y | y
    · -- Case 1: `a, b, x, y ∈ X`
      exact Liner.exchange haxb hayb (fun h => hxy (congrArg Sum.inl h))
    · -- Case 2: `a, b, x ∈ X`, `y ∈ ∂X`
      have hab : a ≠ b := by
        rintro rfl
        have hline := y.isSpread.1 _ hayb
        obtain ⟨u, v, huv, heq⟩ := hline
        rw [line_self] at heq
        have hu : u = a := Set.mem_singleton_iff.mp (heq.symm ▸ (refl_left u v : u ∈ line u v))
        have hv : v = a := Set.mem_singleton_iff.mp (heq.symm ▸ (refl_right u v : v ∈ line u v))
        exact huv (hu.trans hv.symm)
      refine ⟨?_, ?_⟩
      · by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ((line_eq_of_mem haxb (refl_left a b) hxa).symm ▸ hayb)
      · by_cases hxb : x = b
        · exact Or.inl hxb
        · exact Or.inr ((line_eq_of_mem haxb (refl_right a b) hxb).symm ▸ hayb)
    · -- Case 3: `a, b, y ∈ X`, `x ∈ ∂X`
      refine ⟨?_, ?_⟩
      · by_cases hay : a = y
        · exact Or.inl hay
        · exact Or.inr ((line_eq_of_mem (refl_left a b) hayb hay).symm ▸ haxb)
      · by_cases hby : b = y
        · exact Or.inl hby
        · exact Or.inr ((line_eq_of_mem (refl_right a b) hayb hby).symm ▸ haxb)
    · -- Case 4: `a, b ∈ X`, `x, y ∈ ∂X`
      exact absurd (congrArg Sum.inr (Boundary.eq_of_mem_mem haxb hayb)) hxy
    · -- Case 5: `a, x, y ∈ X`, `b ∈ ∂X`
      have hxy' : x ≠ y := fun h => hxy (congrArg Sum.inl h)
      rcases haxb with rfl | hax
      · rcases hayb with hya | hay
        · exact absurd hya hxy'
        · exact ⟨refl_left a y, hay⟩
      · rcases hayb with rfl | hay
        · exact ⟨refl_right x a, show line x a ∈ b.1 by rw [line_comm]; exact hax⟩
        · obtain ⟨M, _, hM⟩ := b.existsUnique_line a
          have heq : line a x = line a y :=
            (hM (line a x) ⟨hax, refl_left a x⟩).trans (hM (line a y) ⟨hay, refl_left a y⟩).symm
          have hline_xy : line x y = line a x :=
            line_eq_of_mem (refl_right a x) (heq.symm ▸ (refl_right a y : y ∈ line a y)) hxy'
          exact ⟨show a ∈ line x y by rw [hline_xy]; exact refl_left a x,
            show line x y ∈ b.1 by rw [hline_xy]; exact hax⟩
    · -- Case 6: `a, x ∈ X`, `b, y ∈ ∂X`
      subst hayb
      refine ⟨?_, rfl⟩
      rcases haxb with rfl | hax
      · exact Or.inl rfl
      · exact Or.inr (line_comm a x ▸ hax)
    · -- Case 7: `a, y ∈ X`, `b, x ∈ ∂X`
      subst haxb
      refine ⟨?_, rfl⟩
      rcases hayb with rfl | hay
      · exact Or.inl rfl
      · exact Or.inr hay
    · -- Case 8: `a ∈ X`, `b, x, y ∈ ∂X`
      exact absurd (congrArg Sum.inr (haxb.trans hayb.symm)) hxy
    · -- Case 9: `a ∈ ∂X`, `b, x, y ∈ X`
      have hxy' : x ≠ y := fun h => hxy (congrArg Sum.inl h)
      rcases haxb with rfl | hxb
      · rcases hayb with hyb | hyb
        · exact absurd hyb.symm hxy'
        · exact ⟨show line x y ∈ a.1 by rw [line_comm]; exact hyb, refl_left x y⟩
      · rcases hayb with rfl | hyb
        · exact ⟨hxb, refl_right x y⟩
        · obtain ⟨M, _, hM⟩ := a.existsUnique_line b
          have heq : line x b = line y b :=
            (hM (line x b) ⟨hxb, refl_right x b⟩).trans (hM (line y b) ⟨hyb, refl_right y b⟩).symm
          have hline_xy : line x y = line x b :=
            line_eq_of_mem (refl_left x b) (heq.symm ▸ (refl_left y b : y ∈ line y b)) hxy'
          exact ⟨show line x y ∈ a.1 by rw [hline_xy]; exact hxb,
            show b ∈ line x y by rw [hline_xy]; exact refl_right x b⟩
    · -- Case 10: `a, y ∈ ∂X`, `b, x ∈ X`
      subst hayb
      refine ⟨rfl, ?_⟩
      rcases haxb with rfl | hxb
      · exact Or.inl rfl
      · exact Or.inr hxb
    · -- Case 11: `a, x ∈ ∂X`, `b, y ∈ X`
      subst haxb
      refine ⟨rfl, ?_⟩
      rcases hayb with rfl | hyb
      · exact Or.inl rfl
      · exact Or.inr (line_comm y b ▸ hyb)
    · -- Case 12: `a, x, y ∈ ∂X`, `b ∈ X`
      exact absurd (congrArg Sum.inr (haxb.symm.trans hayb)) hxy
    · -- Case 13: `a, b ∈ ∂X`, `x, y ∈ X`
      exact False.elim haxb
    · -- Case 14: `a, b, y ∈ ∂X`, `x ∈ X`
      exact False.elim haxb
    · -- Case 15: `a, b, x ∈ ∂X`, `y ∈ X`
      exact False.elim hayb
    · -- Case 16: `a, b, x, y ∈ ∂X`
      have hxy' : x ≠ y := fun h => hxy (congrArg Sum.inr h)
      have hplane : ∀ (p : X) (A B Lx Ly : Set X),
          A ∈ a.1 → B ∈ b.1 → Lx ∈ x.1 → Ly ∈ y.1 →
          p ∈ A → p ∈ B → p ∈ Lx → p ∈ Ly →
          flatHull (Lx ∪ Ly) = flatHull (A ∪ B) := by
        intro p A B Lx Ly hAa hBb hLx hLy hpA hpB hpLx hpLy
        have hLx_sub : Lx ⊆ flatHull (A ∪ B) := haxb A hAa Lx hLx B hBb ⟨p, ⟨hpA, hpLx⟩, hpB⟩
        have hLy_sub : Ly ⊆ flatHull (A ∪ B) := hayb A hAa Ly hLy B hBb ⟨p, ⟨hpA, hpLy⟩, hpB⟩
        have hLx_ne_Ly : Lx ≠ Ly := fun h => hxy' (Boundary.eq_of_mem_mem hLx (h ▸ hLy))
        have hconc : Concurrent Lx Ly :=
          Concurrent.of_inter_nonempty_ne (x.isSpread.1 Lx hLx) (y.isSpread.1 Ly hLy)
            hLx_ne_Ly ⟨p, hpLx, hpLy⟩
        have hP : IsPlane (flatHull (Lx ∪ Ly)) := hconc.isPlane_flatHull_union
        have hsub : flatHull (Lx ∪ Ly) ⊆ flatHull (A ∪ B) :=
          flatHull_minimal (isFlat_flatHull _) (Set.union_subset hLx_sub hLy_sub)
        have hAB_ne : A ≠ B := by
          rintro rfl
          rw [Set.union_self, flatHull_eq_self (isFlat_of_isLine (a.isSpread.1 A hAa))] at hsub
          have hrk3 : (3 : Cardinal.{u}) ≤ rank A := hP.2 ▸ rank_mono hsub
          have hrk2 : rank A = 2 :=
            ((isLine_iff_isFlat_and_rank_eq_two A).mp (a.isSpread.1 A hAa)).2
          rw [hrk2] at hrk3
          exact absurd hrk3 (by norm_num)
        have hconcAB : Concurrent A B :=
          Concurrent.of_inter_nonempty_ne (a.isSpread.1 A hAa) (b.isSpread.1 B hBb)
            hAB_ne ⟨p, hpA, hpB⟩
        have hPAB : IsPlane (flatHull (A ∪ B)) := hconcAB.isPlane_flatHull_union
        exact h3rk _ _ hP.1 hPAB.1 hsub (hP.2.trans hPAB.2.symm)
          (by rw [hP.2]; simp) (le_of_eq hP.2)
      refine ⟨fun Lx hLx A hAa Ly hLy ⟨p, ⟨hpLx, hpA⟩, hpLy⟩ => ?_,
        fun Lx hLx B hBb Ly hLy ⟨p, ⟨hpLx, hpB⟩, hpLy⟩ => ?_⟩
      · obtain ⟨B, ⟨hBb, hpB⟩, _⟩ := b.existsUnique_line p
        rw [hplane p A B Lx Ly hAa hBb hLx hLy hpA hpB hpLx hpLy]
        exact Set.Subset.trans Set.subset_union_left (subset_flatHull _)
      · obtain ⟨A, ⟨hAa, hpA⟩, _⟩ := a.existsUnique_line p
        rw [hplane p A B Lx Ly hAa hBb hLx hLy hpA hpB hpLx hpLy]
        exact Set.Subset.trans Set.subset_union_right (subset_flatHull _)

/-- **Lemma 7.5.3 (1).** In the spread completion of a 3-ranked liner `X`, for any spreading
line `L` in `X`, `insert (Sum.inr (Boundary.ofSpreading hL)) (Sum.inl '' L)` is a line. -/
theorem spreadCompletion_line_of_isSpreadingLine (h3rk : IsKRanked X 3) {L : Set X}
    (hL : IsSpreadingLine L) :
    letI := spreadCompletionLiner h3rk
    IsLine (insert (Sum.inr (Boundary.ofSpreading hL) : SpreadCompletion X) (Sum.inl '' L)) := by
  let := spreadCompletionLiner h3rk
  obtain ⟨a, haL, b, hbL, hab⟩ := hL.1.exists_two_ne
  have heq : line a b = L := hL.1.line_eq haL hbL hab
  refine ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), ?_⟩
  ext p
  rcases p with z | d
  · simp only [Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Sum.inl.injEq,
      exists_eq_right, false_or]
    change z ∈ L ↔ z ∈ line a b
    rw [heq]
  · simp only [Set.mem_insert_iff, Sum.inr.injEq, Set.mem_image, reduceCtorEq, and_false,
      exists_false, or_false]
    change d = Boundary.ofSpreading hL ↔ line a b ∈ d.1
    rw [heq]
    constructor
    · rintro rfl
      exact Boundary.mem_ofSpreading hL
    · intro hmem
      exact Boundary.eq_of_mem_mem hmem (Boundary.mem_ofSpreading hL)

/-- **Lemma 7.5.3 (2) (corrected).** If `Λ` is a line in the spread completion of a 3-ranked
liner `X` and `L := Sum.inl ⁻¹' Λ` is nonempty, then `L` is a line in `X`, and if `Λ` also
contains a direction `d`, then `L` is spreading and `Λ = insert (Sum.inr d) (Sum.inl '' L)`. -/
theorem spreadCompletion_line_inter_carrier (h3rk : IsKRanked X 3)
    {Λ : Set (SpreadCompletion X)}
    (hΛ : @IsLine (SpreadCompletion X) (spreadCompletionLiner h3rk) Λ)
    (hne : (Sum.inl ⁻¹' Λ).Nonempty) :
    IsLine (Sum.inl ⁻¹' Λ) ∧
      (∀ d : Boundary X, Sum.inr d ∈ Λ →
        IsSpreadingLine (Sum.inl ⁻¹' Λ) ∧ Λ = insert (Sum.inr d) (Sum.inl '' (Sum.inl ⁻¹' Λ))) := by
  let := spreadCompletionLiner h3rk
  obtain ⟨a, haΛ⟩ := hne
  obtain ⟨p, hpΛ, hpa⟩ := hΛ.exists_ne (Sum.inl a)
  have hΛ_eq : line (Sum.inl a) p = Λ := hΛ.line_eq haΛ hpΛ hpa.symm
  rcases p with b | d₀
  · have hab : a ≠ b := fun h => hpa (congrArg Sum.inl h.symm)
    have hpre : Sum.inl ⁻¹' Λ = line a b := by
      ext z
      rw [← hΛ_eq]
      rfl
    refine ⟨hpre ▸ ⟨a, b, hab, rfl⟩, fun d hdΛ => ?_⟩
    rw [← hΛ_eq] at hdΛ
    have hmem : line a b ∈ d.1 := hdΛ
    have hsp : IsSpreadingLine (line a b) := d.isSpreadingLine_of_mem hmem
    refine ⟨hpre ▸ hsp, ?_⟩
    ext q
    rw [hpre, ← hΛ_eq]
    rcases q with z | d'
    · simp only [Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, false_or]
      rfl
    · simp only [Set.mem_insert_iff, Sum.inr.injEq, Set.mem_image, reduceCtorEq, and_false,
        exists_false, or_false]
      change line a b ∈ d'.1 ↔ d' = d
      exact ⟨fun h => Boundary.eq_of_mem_mem h hmem, fun h => h ▸ hmem⟩
  · obtain ⟨M, ⟨hMd₀, haM⟩, _⟩ := d₀.existsUnique_line a
    have hpre : Sum.inl ⁻¹' Λ = M := by
      ext z
      rw [← hΛ_eq]
      change a = z ∨ line a z ∈ d₀.1 ↔ z ∈ M
      constructor
      · rintro (rfl | haz)
        · exact haM
        · obtain ⟨N, _, hN⟩ := d₀.existsUnique_line a
          have heq : line a z = M :=
            (hN (line a z) ⟨haz, refl_left a z⟩).trans (hN M ⟨hMd₀, haM⟩).symm
          exact heq ▸ refl_right a z
      · intro hzM
        by_cases haz : a = z
        · exact Or.inl haz
        · exact Or.inr (((d₀.isSpread.1 M hMd₀).line_eq haM hzM haz).symm ▸ hMd₀)
    refine ⟨hpre ▸ d₀.isSpread.1 M hMd₀, fun d hdΛ => ?_⟩
    rw [← hΛ_eq] at hdΛ
    have hdd₀ : d = d₀ := hdΛ
    subst hdd₀
    refine ⟨hpre ▸ d.isSpreadingLine_of_mem hMd₀, ?_⟩
    ext q
    rw [hpre, ← hΛ_eq]
    rcases q with z | d'
    · simp only [Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, false_or]
      change a = z ∨ line a z ∈ d.1 ↔ z ∈ M
      rw [← hpre, ← hΛ_eq]
      rfl
    · simp only [Set.mem_insert_iff, Sum.inr.injEq, Set.mem_image, reduceCtorEq, and_false,
        exists_false, or_false]
      rfl

/-- **Lemma 7.5.3 (3).** In the spread completion of a proaffine regular liner `X`,
if `Λ` is a line contained in `∂X` (i.e. `Sum.inl ⁻¹' Λ = ∅`), then for any distinct
directions `a, b ∈ Λ` and concurrent lines `A ∈ a.1`, `B ∈ b.1`,
`Λ = Sum.inr '' {c : Boundary X | ∃ L ∈ c.1, L ⊆ flatHull (A ∪ B)}`. -/
theorem spreadCompletion_line_boundary (hPA : IsProaffine X) (hReg : IsRegular X)
    {Λ : Set (SpreadCompletion X)}
    (hΛ : @IsLine (SpreadCompletion X)
      (spreadCompletionLiner ((isRanked_and_hasExchange_of_isProregular
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3)) Λ)
    {a b : Boundary X} (hab : a ≠ b) (haΛ : Sum.inr a ∈ Λ) (hbΛ : Sum.inr b ∈ Λ)
    {A B : Set X} (hAa : A ∈ a.1) (hBb : B ∈ b.1) (hAB : (A ∩ B).Nonempty) :
    Λ = Sum.inr '' {c : Boundary X | ∃ L ∈ c.1, L ⊆ flatHull (A ∪ B)} := by
  have hRk : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  let := spreadCompletionLiner (hRk.isKRanked 3)
  have hΛ_eq : line (Sum.inr a) (Sum.inr b) = Λ :=
    hΛ.line_eq haΛ hbΛ (fun h => hab (Sum.inr.inj h))
  obtain ⟨x, hxA, hxB⟩ := hAB
  ext p
  rw [← hΛ_eq]
  rcases p with z | c
  · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
    exact id
  · simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.inr.injEq, exists_eq_right]
    change spreadL (Sum.inr a) (Sum.inr c) (Sum.inr b) ↔ ∃ L ∈ c.1, L ⊆ flatHull (A ∪ B)
    constructor
    · intro h
      obtain ⟨C, ⟨hCc, hxC⟩, _⟩ := c.existsUnique_line x
      exact ⟨C, hCc, h A hAa C hCc B hBb ⟨x, ⟨hxA, hxC⟩, hxB⟩⟩
    · rintro ⟨L, hLc, hLsub⟩ A' hA'a C' hC'c B' hB'b ⟨x', ⟨hx'A', hx'C'⟩, hx'B'⟩
      obtain ⟨C, ⟨hCc, hxC⟩, _⟩ := c.existsUnique_line x
      have hC_par_L : IsParallel C L := ((c.parallelClass_eq hLc).symm ▸ hCc).2
      have hC_sub : C ⊆ flatHull (A ∪ B) :=
        Set.Subset.trans (hC_par_L.1 x hxC)
          (flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (Or.inl hxA)) hLsub))
      have hA'_par_A : IsParallel A' A := ((a.parallelClass_eq hAa).symm ▸ hA'a).2
      have hB'_par_B : IsParallel B' B := ((b.parallelClass_eq hBb).symm ▸ hB'b).2
      have hC'_par_C : IsParallel C' C := ((c.parallelClass_eq hCc).symm ▸ hC'c).2
      have hA_sub : IsSubparallel A' (flatHull (A ∪ B)) :=
        isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine (a.isSpread.1 A' hA'a)) (isFlat_of_isLine (a.isSpread.1 A hAa))
          (isFlat_flatHull _) hA'_par_A.1
          (isSubparallel_of_subset (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
      have hB_sub : IsSubparallel B' (flatHull (A ∪ B)) :=
        isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine (b.isSpread.1 B' hB'b)) (isFlat_of_isLine (b.isSpread.1 B hBb))
          (isFlat_flatHull _) hB'_par_B.1
          (isSubparallel_of_subset (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
      have hC_sub' : IsSubparallel C' (flatHull (A ∪ B)) :=
        isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine (c.isSpread.1 C' hC'c)) (isFlat_of_isLine (c.isSpread.1 C hCc))
          (isFlat_flatHull _) hC'_par_C.1 (isSubparallel_of_subset hC_sub)
      have hAB'_sub : IsSubparallel (flatHull (A' ∪ B')) (flatHull (A ∪ B)) :=
        isSubparallel_union_line hPA hReg (isFlat_of_isLine (a.isSpread.1 A' hA'a))
          (isFlat_flatHull _) (b.isSpread.1 B' hB'b) hA_sub hB_sub ⟨x', hx'A', hx'B'⟩
      have hAB_ne : A ≠ B := fun h => hab (Boundary.eq_of_mem_mem hAa (h ▸ hBb))
      have hA'B'_ne : A' ≠ B' := fun h => hab (Boundary.eq_of_mem_mem hA'a (h ▸ hB'b))
      have hP : IsPlane (flatHull (A ∪ B)) :=
        (Concurrent.of_inter_nonempty_ne (a.isSpread.1 A hAa) (b.isSpread.1 B hBb)
          hAB_ne ⟨x, hxA, hxB⟩).isPlane_flatHull_union
      have hP' : IsPlane (flatHull (A' ∪ B')) :=
        (Concurrent.of_inter_nonempty_ne (a.isSpread.1 A' hA'a) (b.isSpread.1 B' hB'b)
          hA'B'_ne ⟨x', hx'A', hx'B'⟩).isPlane_flatHull_union
      have hP_sub_P' : IsSubparallel (flatHull (A ∪ B)) (flatHull (A' ∪ B')) :=
        (isSubparallel_comm_of_rank_eq (hRk.isKRanked 4) (by norm_num) hP'.1 hP.1
          (hP'.2.trans hP.2.symm) (by rw [hP.2]; norm_num)).mp hAB'_sub
      have hC'_sub_P' : IsSubparallel C' (flatHull (A' ∪ B')) :=
        isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine (c.isSpread.1 C' hC'c)) hP.1 hP'.1 hC_sub' hP_sub_P'
      exact (isSubparallel_iff_subset_of_inter_nonempty hP'.1
        ⟨x', hx'C', subset_flatHull _ (Or.inl hx'A')⟩).mp hC'_sub_P'

private theorem isFlatFun_of_equiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y) :
    IsFlatFun e :=
  ⟨fun _ hA => (e.isFlat_image_iff _).mpr hA, fun B hB => by
    have : e ⁻¹' B = e.symm '' B := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      refine ⟨fun hx => ⟨e x, hx, e.symm_apply_apply x⟩, ?_⟩
      rintro ⟨y, hy, rfl⟩
      rwa [e.apply_symm_apply]
    rw [this]
    exact (e.symm.isFlat_image_iff B).mpr hB⟩

private theorem image_symm_image {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (S : Set X) :
    e.symm '' (e '' S) = S := by
  ext x
  simp only [Set.mem_image]
  refine ⟨?_, fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rintro ⟨_, ⟨u, hu, rfl⟩, h⟩
  have hux : u = x := (e.symm_apply_apply u).symm.trans h
  exact hux ▸ hu

private theorem image_image_symm {Y : Type u} [Liner Y] (e : LinerEquiv X Y) (S : Set Y) :
    e '' (e.symm '' S) = S := by
  ext y
  simp only [Set.mem_image]
  refine ⟨?_, fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  rintro ⟨_, ⟨v, hv, rfl⟩, h⟩
  have hvy : v = y := (e.apply_symm_apply v).symm.trans h
  exact hvy ▸ hv

/-- Transfer of `IsSpreadingLine` along a liner isomorphism. -/
private theorem isSpreadingLine_image_of_equiv {Y : Type u} [Liner Y] (e : LinerEquiv X Y)
    {L : Set X} (hL : IsSpreadingLine L) : IsSpreadingLine (e '' L) := by
  have he_flat : IsFlatFun e := isFlatFun_of_equiv e
  have hes_flat : IsFlatFun e.symm := isFlatFun_of_equiv e.symm
  have hpc : ∀ {M : Set X}, parallelClass (e '' M) = (fun S => e '' S) '' parallelClass M := by
    intro M
    ext Λ
    simp only [Set.mem_image, parallelClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hΛ, hpar⟩
      refine ⟨e.symm '' Λ, ⟨(e.symm.isLine_image_iff Λ).mpr hΛ, ?_⟩, image_image_symm e Λ⟩
      have h1 := hes_flat.isParallel_image hpar
      rwa [image_symm_image e M] at h1
    · rintro ⟨S, ⟨hS, hpar⟩, rfl⟩
      exact ⟨(e.isLine_image_iff S).mpr hS, he_flat.isParallel_image hpar⟩
  refine ⟨(e.isLine_image_iff L).mpr hL.1, ⟨fun _ h => h.1, fun y => ?_⟩, fun Λ hΛ => ?_⟩
  · obtain ⟨M, ⟨hM, hxM⟩, huniq⟩ := hL.2.1.2 (e.symm y)
    refine ⟨e '' M, ⟨hpc ▸ ⟨M, hM, rfl⟩, ⟨e.symm y, hxM, e.apply_symm_apply y⟩⟩, ?_⟩
    rintro Λ ⟨hΛ, hyΛ⟩
    rw [hpc] at hΛ
    obtain ⟨S, hS, rfl⟩ := hΛ
    have hxy : e.symm y ∈ S := by
      obtain ⟨x, hxS, hxy⟩ := hyΛ
      have : e.symm y = x := by rw [← hxy]; exact e.symm_apply_apply x
      exact this ▸ hxS
    exact congrArg (fun T => e '' T) (huniq S ⟨hS, hxy⟩)
  · rw [hpc] at hΛ
    obtain ⟨S, hS, rfl⟩ := hΛ
    rw [hpc, hpc, hL.2.2 S hS]

/-- **Proposition 7.5.4 & Definition 7.5.5.** Every isomorphism `e : LinerEquiv X Y` between
3-ranked liners extends uniquely to an isomorphism of their spread completions. -/
theorem existsUnique_spreadCompletion_equiv {Y : Type u} [Liner Y]
    (hX : IsKRanked X 3) (hY : IsKRanked Y 3) (e : LinerEquiv X Y) :
    letI := spreadCompletionLiner hX
    letI := spreadCompletionLiner hY
    ∃! E : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y),
      ∀ x : X, E (Sum.inl x) = Sum.inl (e x) := by
  let := spreadCompletionLiner hX
  let := spreadCompletionLiner hY
  have hmap_bd : ∀ d : Boundary X,
      ∃ L : Set Y, IsSpreadingLine L ∧ (fun S => e '' S) '' d.1 = parallelClass L := by
    intro d
    obtain ⟨M, hM, hd⟩ := d.2
    refine ⟨e '' M, isSpreadingLine_image_of_equiv e hM, ?_⟩
    have he_flat : IsFlatFun e := isFlatFun_of_equiv e
    have hes_flat : IsFlatFun e.symm := isFlatFun_of_equiv e.symm
    rw [hd]
    ext Λ
    simp only [Set.mem_image, parallelClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, ⟨hS, hpar⟩, rfl⟩
      exact ⟨(e.isLine_image_iff S).mpr hS, he_flat.isParallel_image hpar⟩
    · rintro ⟨hΛ, hpar⟩
      refine ⟨e.symm '' Λ, ⟨(e.symm.isLine_image_iff Λ).mpr hΛ, ?_⟩, image_image_symm e Λ⟩
      have h1 := hes_flat.isParallel_image hpar
      rwa [image_symm_image e M] at h1
  have hmap_bd_inv : ∀ d : Boundary Y,
      ∃ L : Set X, IsSpreadingLine L ∧ (fun S => e.symm '' S) '' d.1 = parallelClass L := by
    intro d
    obtain ⟨M, hM, hd⟩ := d.2
    refine ⟨e.symm '' M, isSpreadingLine_image_of_equiv e.symm hM, ?_⟩
    have he_flat : IsFlatFun e := isFlatFun_of_equiv e
    have hes_flat : IsFlatFun e.symm := isFlatFun_of_equiv e.symm
    rw [hd]
    ext Λ
    simp only [Set.mem_image, parallelClass, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, ⟨hS, hpar⟩, rfl⟩
      exact ⟨(e.symm.isLine_image_iff S).mpr hS, hes_flat.isParallel_image hpar⟩
    · rintro ⟨hΛ, hpar⟩
      refine ⟨e '' Λ, ⟨(e.isLine_image_iff Λ).mpr hΛ, ?_⟩, image_symm_image e Λ⟩
      have h1 := he_flat.isParallel_image hpar
      rwa [image_image_symm e M] at h1
  let fBd : Boundary X → Boundary Y := fun d => ⟨(fun S => e '' S) '' d.1, hmap_bd d⟩
  let gBd : Boundary Y → Boundary X := fun d => ⟨(fun S => e.symm '' S) '' d.1, hmap_bd_inv d⟩
  have hfg : ∀ d : Boundary Y, fBd (gBd d) = d := by
    intro d
    apply Subtype.ext
    ext S
    simp only [fBd, gBd, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      rwa [image_image_symm e T]
    · intro hS
      exact ⟨e.symm '' S, ⟨S, hS, rfl⟩, image_image_symm e S⟩
  have hgf : ∀ d : Boundary X, gBd (fBd d) = d := by
    intro d
    apply Subtype.ext
    ext S
    simp only [fBd, gBd, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      rwa [image_symm_image e T]
    · intro hS
      exact ⟨e '' S, ⟨S, hS, rfl⟩, image_symm_image e S⟩
  have hmem_fBd : ∀ (S : Set X) (d : Boundary X), e '' S ∈ (fBd d).1 ↔ S ∈ d.1 := by
    intro S d
    simp only [fBd, Set.mem_image]
    exact ⟨fun ⟨T, hT, hTS⟩ => (Set.image_injective.mpr e.injective hTS) ▸ hT,
      fun hS => ⟨S, hS, rfl⟩⟩
  let E : LinerEquiv (SpreadCompletion X) (SpreadCompletion Y) :=
    { toFun := Sum.map e fBd
      invFun := Sum.map e.symm gBd
      left_inv := fun p => by
        rcases p with x | d
        · exact congrArg Sum.inl (e.symm_apply_apply x)
        · exact congrArg Sum.inr (hgf d)
      right_inv := fun p => by
        rcases p with y | d
        · exact congrArg Sum.inl (e.apply_symm_apply y)
        · exact congrArg Sum.inr (hfg d)
      map_L_iff := by
        intro p q r
        rcases p with x | d₁ <;> rcases q with y | d₂ <;> rcases r with z | d₃
        · -- (inl x, inl y, inl z)
          exact e.map_L_iff
        · -- (inl x, inl y, inr d₃)
          change (e x = e y ∨ line (e x) (e y) ∈ (fBd d₃).1) ↔ (x = y ∨ line x y ∈ d₃.1)
          rw [e.injective.eq_iff, ← e.image_line, hmem_fBd]
        · -- (inl x, inr d₂, inl z)
          change line (e x) (e z) ∈ (fBd d₂).1 ↔ line x z ∈ d₂.1
          rw [← e.image_line, hmem_fBd]
        · -- (inl x, inr d₂, inr d₃)
          change fBd d₂ = fBd d₃ ↔ d₂ = d₃
          exact ⟨fun h => by rw [← hgf d₂, ← hgf d₃, h], congrArg fBd⟩
        · -- (inr d₁, inl y, inl z)
          change (e y = e z ∨ line (e y) (e z) ∈ (fBd d₁).1) ↔ (y = z ∨ line y z ∈ d₁.1)
          rw [e.injective.eq_iff, ← e.image_line, hmem_fBd]
        · -- (inr d₁, inl y, inr d₃)
          exact Iff.rfl
        · -- (inr d₁, inr d₂, inl z)
          change fBd d₁ = fBd d₂ ↔ d₁ = d₂
          exact ⟨fun h => by rw [← hgf d₁, ← hgf d₂, h], congrArg fBd⟩
        · -- (inr d₁, inr d₂, inr d₃)
          change (∀ A ∈ (fBd d₁).1, ∀ B ∈ (fBd d₂).1, ∀ C ∈ (fBd d₃).1,
              (A ∩ B ∩ C).Nonempty → B ⊆ flatHull (A ∪ C)) ↔
            (∀ A ∈ d₁.1, ∀ B ∈ d₂.1, ∀ C ∈ d₃.1,
              (A ∩ B ∩ C).Nonempty → B ⊆ flatHull (A ∪ C))
          constructor
          · intro h A hA B hB C hC ⟨p, ⟨hpA, hpB⟩, hpC⟩
            have hsub := h (e '' A) ((hmem_fBd A d₁).mpr hA) (e '' B) ((hmem_fBd B d₂).mpr hB)
              (e '' C) ((hmem_fBd C d₃).mpr hC)
              ⟨e p, ⟨⟨p, hpA, rfl⟩, ⟨p, hpB, rfl⟩⟩, ⟨p, hpC, rfl⟩⟩
            rw [← Set.image_union, ← image_flatHull e] at hsub
            intro w hw
            obtain ⟨u, hu, huw⟩ := hsub ⟨w, hw, rfl⟩
            exact e.injective huw ▸ hu
          · intro h A hA B hB C hC ⟨p, ⟨hpA, hpB⟩, hpC⟩
            obtain ⟨A₀, hA₀, rfl⟩ := hA
            obtain ⟨B₀, hB₀, rfl⟩ := hB
            obtain ⟨C₀, hC₀, rfl⟩ := hC
            have hsub := h A₀ hA₀ B₀ hB₀ C₀ hC₀ ⟨e.symm p,
              ⟨by obtain ⟨a, ha, rfl⟩ := hpA; convert ha using 1; exact e.symm_apply_apply a,
               by obtain ⟨b, hb, rfl⟩ := hpB; convert hb using 1; exact e.symm_apply_apply b⟩,
              by obtain ⟨c, hc, rfl⟩ := hpC; convert hc using 1; exact e.symm_apply_apply c⟩
            rw [← Set.image_union, ← image_flatHull e]
            exact Set.image_mono hsub }
  refine ⟨E, fun x => rfl, fun B hB => ?_⟩
  have hfun : ∀ p, B p = E p := by
    intro p
    rcases p with x | d
    · exact hB x
    · obtain ⟨L, hL, hd⟩ := d.2
      have hL_in_d : L ∈ d.1 := hd ▸ mem_parallelClass_self hL.1
      obtain ⟨a, haL, b, hbL, hab⟩ := hL.1.exists_two_ne
      have hBa : B (Sum.inl a) = Sum.inl (e a) := hB a
      have hBb : B (Sum.inl b) = Sum.inl (e b) := hB b
      have hBd_mem : B (Sum.inr d) ∈ line (Sum.inl (e a) : SpreadCompletion Y) (Sum.inl (e b)) := by
        have h1 : Sum.inr d ∈ line (Sum.inl a : SpreadCompletion X) (Sum.inl b) := by
          change line a b ∈ d.1
          exact (hL.1.line_eq haL hbL hab).symm ▸ hL_in_d
        have h2 := B.mem_line_iff.mpr h1
        rwa [hBa, hBb] at h2
      cases hBd : B (Sum.inr d) with
      | inl y =>
        exfalso
        have h1 : B (Sum.inr d) = B (Sum.inl (e.symm y)) := by
          rw [hBd, hB (e.symm y)]
          exact congrArg Sum.inl (e.apply_symm_apply y).symm
        exact Sum.inr_ne_inl (B.injective h1)
      | inr d' =>
        rw [hBd] at hBd_mem
        have hmem_d' : line (e a) (e b) ∈ d'.1 := hBd_mem
        have heq_line : line (e a) (e b) = e '' L := by
          rw [← e.image_line, hL.1.line_eq haL hbL hab]
        rw [heq_line] at hmem_d'
        have hmem_E : e '' L ∈ (fBd d).1 := (hmem_fBd L d).mpr hL_in_d
        exact congrArg Sum.inr (Boundary.eq_of_mem_mem hmem_d' hmem_E)
  cases B
  dsimp only [E]
  congr
  exact Equiv.ext hfun

end Liner
