import LeanGeom.Liner.CentralProjections.CentralProj

/-!
# Line Projectivities in Projective Spaces (§23.3)

Formalizes Section 23.3 of *Liner Geometry*:
- Collinear triples (`IsCollinearTriple`)
- Theorem 23.3.1 (`exists_lineProjectivity_collinearTriple`)
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-- A collinear triple in a liner `X` consists of three pairwise distinct collinear points
(§23.3). -/
def IsCollinearTriple (x₁ x₂ x₃ : X) : Prop :=
  x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ rank ({x₁, x₂, x₃} : Set X) = 2

lemma isCollinearTriple_iff_mem_line {x₁ x₂ x₃ : X} :
    IsCollinearTriple x₁ x₂ x₃ ↔ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧ x₃ ∈ line x₁ x₂ := by
  constructor
  · rintro ⟨h12, h13, h23, hrk⟩
    refine ⟨h12, h13, h23, ?_⟩
    have hL : IsLine (flatHull ({x₁, x₂, x₃} : Set X)) := by
      rw [isLine_iff_isFlat_and_rank_eq_two]
      exact ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact hrk⟩
    have hx₁ : x₁ ∈ flatHull ({x₁, x₂, x₃} : Set X) := subset_flatHull _ (by simp)
    have hx₂ : x₂ ∈ flatHull ({x₁, x₂, x₃} : Set X) := subset_flatHull _ (by simp)
    have hx₃ : x₃ ∈ flatHull ({x₁, x₂, x₃} : Set X) := subset_flatHull _ (by simp)
    rw [← hL.line_eq hx₁ hx₂ h12] at hx₃
    exact hx₃
  · rintro ⟨h12, h13, h23, hx₃⟩
    refine ⟨h12, h13, h23, ?_⟩
    have hsub : ({x₁, x₂, x₃} : Set X) ⊆ line x₁ x₂ := by
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact refl_left p x₂
      · exact refl_right x₁ p
      · exact hx₃
    have hEq : flatHull ({x₁, x₂, x₃} : Set X) = line x₁ x₂ := by
      apply Set.Subset.antisymm
      · exact flatHull_minimal (isFlat_line x₁ x₂) hsub
      · rw [← flatHull_pair]
        exact flatHull_mono (by intro p hp; rcases hp with rfl | rfl <;> simp)
    rw [← rank_flatHull, hEq]
    exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x₁, x₂, h12, rfl⟩).2

/-- Helper: in a projective liner, given two distinct intersecting lines `A, B` with `c ∈ A ∩ B`
and pairs `(a₂, a₃)` on `A \ {c}` and `(b₂, b₃)` on `B \ {c}`, there is a line perspectivity from
`A` to `B` mapping `c ↦ c`, `a₂ ↦ b₂`, `a₃ ↦ b₃`. -/
private lemma exists_linePerspectivity_of_concurrent_triples (hProj : IsProjective X)
    {A B : Set X} (hA : IsLine A) (hB : IsLine B) (hAB : A ≠ B)
    {c a₂ a₃ b₂ b₃ : X}
    (hcA : c ∈ A) (hcB : c ∈ B)
    (ha₂A : a₂ ∈ A) (ha₃A : a₃ ∈ A) (ha₂c : a₂ ≠ c) (ha₃c : a₃ ≠ c) (ha₂₃ : a₂ ≠ a₃)
    (hb₂B : b₂ ∈ B) (hb₃B : b₃ ∈ B) (hb₂c : b₂ ≠ c) (hb₃c : b₃ ≠ c) (hb₂₃ : b₂ ≠ b₃) :
    ∃ P : Set (X × X), IsLinePerspectivity P ∧ Prod.fst '' P = A ∧ Prod.snd '' P = B ∧
      (c, c) ∈ P ∧ (a₂, b₂) ∈ P ∧ (a₃, b₃) ∈ P := by
  have hconc : Concurrent A B := Concurrent.of_inter_nonempty_ne hA hB hAB ⟨c, hcA, hcB⟩
  have hP : IsPlane (flatHull (A ∪ B)) := hconc.isPlane_flatHull_union
  have ha₂B : a₂ ∉ B := fun h => hAB (hA.eq_of_mem_two hB ha₂A hcA h hcB ha₂c)
  have ha₃B : a₃ ∉ B := fun h => hAB (hA.eq_of_mem_two hB ha₃A hcA h hcB ha₃c)
  have hb₂A : b₂ ∉ A := fun h => hAB (hA.eq_of_mem_two hB h hcA hb₂B hcB hb₂c)
  have hb₃A : b₃ ∉ A := fun h => hAB (hA.eq_of_mem_two hB h hcA hb₃B hcB hb₃c)
  have ha₂b₂ : a₂ ≠ b₂ := fun h => ha₂B (h ▸ hb₂B)
  have ha₃b₃ : a₃ ≠ b₃ := fun h => ha₃B (h ▸ hb₃B)
  have hL₂ : IsLine (line a₂ b₂) := ⟨a₂, b₂, ha₂b₂, rfl⟩
  have hL₃ : IsLine (line a₃ b₃) := ⟨a₃, b₃, ha₃b₃, rfl⟩
  have hL₂P : line a₂ b₂ ⊆ flatHull (A ∪ B) :=
    hP.1 a₂ (subset_flatHull _ (Or.inl ha₂A)) b₂ (subset_flatHull _ (Or.inr hb₂B))
  have hL₃P : line a₃ b₃ ⊆ flatHull (A ∪ B) :=
    hP.1 a₃ (subset_flatHull _ (Or.inl ha₃A)) b₃ (subset_flatHull _ (Or.inr hb₃B))
  obtain ⟨o, ho₂, ho₃⟩ := hProj.inter_nonempty_of_subset_plane hP hL₂ hL₃ hL₂P hL₃P
  have hoP : o ∈ flatHull (A ∪ B) := hL₂P ho₂
  have hoA : o ∉ A := by
    intro hoA
    by_cases ho_a₂ : o = a₂
    · subst ho_a₂
      have hline : line o a₃ = A := hA.line_eq ha₂A ha₃A ha₂₃
      have hb₃_mem : b₃ ∈ line o a₃ :=
        line_comm a₃ o ▸ mem_line_right_of_mem ho₃ ha₂₃.symm
      exact hb₃A (hline ▸ hb₃_mem)
    · have hline : line a₂ o = A := hA.line_eq ha₂A hoA (Ne.symm ho_a₂)
      have hb₂_mem : b₂ ∈ line a₂ o := mem_line_right_of_mem ho₂ (Ne.symm ho_a₂)
      exact hb₂A (hline ▸ hb₂_mem)
  have hoB : o ∉ B := by
    intro hoB
    by_cases ho_b₂ : o = b₂
    · subst ho_b₂
      have hline : line o b₃ = B := hB.line_eq hb₂B hb₃B hb₂₃
      have ha₃_mem : a₃ ∈ line b₃ o := mem_line_left_of_mem ho₃ hb₂₃.symm
      exact ha₃B (hline ▸ (line_comm b₃ o ▸ ha₃_mem))
    · have hline : line b₂ o = B := hB.line_eq hb₂B hoB (Ne.symm ho_b₂)
      have ha₂_mem : a₂ ∈ line b₂ o := mem_line_left_of_mem ho₂ (Ne.symm ho_b₂)
      exact ha₂B (hline ▸ ha₂_mem)
  have hcop : Coplanar A B := ⟨hA, hB, by rw [← rank_flatHull, hP.2]⟩
  obtain ⟨hPersp, hdom, hrng⟩ :=
    centralProjRel_isLinePerspectivityWith hProj hcop hoP hoA hoB
  refine ⟨centralProjRel A B o, hPersp.isLinePerspectivity, hdom, hrng,
    ⟨hcA, hcB, refl_right o c⟩,
    ⟨ha₂A, hb₂B,
      line_comm a₂ o ▸ mem_line_right_of_mem ho₂ (fun h => hoA (h ▸ ha₂A))⟩,
    ⟨ha₃A, hb₃B,
      line_comm a₃ o ▸ mem_line_right_of_mem ho₃ (fun h => hoA (h ▸ ha₃A))⟩⟩

/-- Case 1 helper for Theorem 23.3.1: `L ≠ L'`, `x₁ ∉ L'`, `z₁ ∉ L`. -/
private lemma theorem_23_3_1_case1 (hPS : IsProjectiveSpace X)
    {x₁ x₂ x₃ z₁ z₂ z₃ : X}
    (hx : IsCollinearTriple x₁ x₂ x₃) (hz : IsCollinearTriple z₁ z₂ z₃)
    (hLL' : line x₁ x₂ ≠ line z₁ z₂)
    (hx₁_not : x₁ ∉ line z₁ z₂) (hz₁_not : z₁ ∉ line x₁ x₂) :
    ∃ P₁ P₂ : Set (X × X),
      IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧
      Prod.fst '' P₁ = line x₁ x₂ ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧
      Prod.snd '' P₂ = line z₁ z₂ ∧
      (x₁, z₁) ∈ relComp P₂ P₁ ∧ (x₂, z₂) ∈ relComp P₂ P₁ ∧ (x₃, z₃) ∈ relComp P₂ P₁ := by
  have hx' := isCollinearTriple_iff_mem_line.mp hx
  have hz' := isCollinearTriple_iff_mem_line.mp hz
  set L := line x₁ x₂
  set L' := line z₁ z₂
  have hL : IsLine L := ⟨x₁, x₂, hx'.1, rfl⟩
  have hL' : IsLine L' := ⟨z₁, z₂, hz'.1, rfl⟩
  have hx₁z₁ : x₁ ≠ z₁ := fun h => hx₁_not (h ▸ refl_left z₁ z₂)
  obtain ⟨o, ho_line, hox₁, hoz₁⟩ := IsLong.exists_third_point hPS.isLong_three hx₁z₁
  have hoL : o ∉ L := by
    intro hoL
    have hEq : line x₁ o = L := hL.line_eq (refl_left x₁ x₂) hoL hox₁.symm
    exact hz₁_not (hEq ▸ mem_line_right_of_mem ho_line hox₁.symm)
  have hoL' : o ∉ L' := by
    intro hoL'
    have hEq : line z₁ o = L' := hL'.line_eq (refl_left z₁ z₂) hoL' hoz₁.symm
    exact hx₁_not (hEq ▸ mem_line_left_of_mem ho_line hoz₁.symm)
  set P := flatHull (insert o L)
  have hP : IsPlane P := isPlane_flatHull_insert hL hoL
  have hz₁P : z₁ ∈ P :=
    hP.1 x₁ (subset_flatHull _ (Set.mem_insert_of_mem o (refl_left x₁ x₂)))
      o (subset_flatHull _ (Set.mem_insert o L)) (mem_line_right_of_mem ho_line hox₁.symm)
  -- Find `w ∈ P \ (L' ∪ line z₁ o)` using Proposition 1.4.3.
  have hex_w : ∃ w ∈ P, w ∉ L' ∧ w ∉ line z₁ o := by
    by_contra hall
    push Not at hall
    have hcov : P ⊆ ⋃ F ∈ ({L', line z₁ o} : Finset (Set X)), F := by
      intro w hw
      simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, exists_prop]
      by_cases hwL' : w ∈ L'
      · exact ⟨L', Or.inl rfl, hwL'⟩
      · exact ⟨line z₁ o, Or.inr rfl, hall w hw hwL'⟩
    have hcard : (({L', line z₁ o} : Finset (Set X)).card + 1 : ℕ) ≤ 3 := by
      have hle : ({L', line z₁ o} : Finset (Set X)).card ≤ 2 := Finset.card_le_two
      omega
    have hLong : IsLong X ((({L', line z₁ o} : Finset (Set X)).card + 1 : ℕ) : Cardinal.{u}) :=
      fun S hS => le_trans (by exact_mod_cast hcard) (hPS.isLong_three S hS)
    have hℱ : ∀ F ∈ ({L', line z₁ o} : Finset (Set X)), IsFlat F := by
      intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl
      · exact isFlat_of_isLine hL'
      · exact isFlat_line z₁ o
    obtain ⟨F, hFmem, hPF⟩ := exists_subset_of_subset_biUnion_flats hP.1
      (Finset.insert_nonempty _ _) hℱ hcov hLong
    simp only [Finset.mem_insert, Finset.mem_singleton] at hFmem
    have hrkF : rank F = 2 := by
      rcases hFmem with rfl | rfl
      · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL').2
      · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨z₁, o, hoz₁.symm, rfl⟩).2
    have h32 : (3 : Cardinal.{u}) ≤ 2 := by
      calc
        (3 : Cardinal.{u}) = rank P := hP.2.symm
        _ ≤ rank F := rank_mono hPF
        _ = 2 := hrkF
    exact absurd h32 (by norm_num)
  rcases hex_w with ⟨w, hwP, hwL', hw_z₁o⟩
  have hwz₁ : w ≠ z₁ := fun h => hw_z₁o (h ▸ refl_left z₁ o)
  set Λ := line z₁ w
  have hΛ : IsLine Λ := ⟨z₁, w, hwz₁.symm, rfl⟩
  have hΛP : Λ ⊆ P := hP.1 z₁ hz₁P w hwP
  have hΛL' : Λ ≠ L' := fun h => hwL' (h ▸ refl_right z₁ w)
  have hoΛ : o ∉ Λ := by
    intro hoΛ
    have hEq : line z₁ o = Λ := hΛ.line_eq (refl_left z₁ w) hoΛ hoz₁.symm
    exact hw_z₁o (hEq ▸ refl_right z₁ w)
  have hLΛ_sub : flatHull (L ∪ Λ) ⊆ P :=
    flatHull_minimal hP.1 (Set.union_subset ((Set.subset_insert o L).trans (subset_flatHull _)) hΛP)
  have hLΛ_eq : flatHull (L ∪ Λ) = P := by
    have hPL : IsPlane (flatHull (insert z₁ L)) := isPlane_flatHull_insert hL hz₁_not
    have hsub1 : flatHull (insert z₁ L) ⊆ flatHull (L ∪ Λ) := by
      apply flatHull_minimal (isFlat_flatHull _)
      intro p hp
      rcases hp with rfl | hpL
      · exact subset_flatHull _ (Or.inr (refl_left p w))
      · exact subset_flatHull _ (Or.inl hpL)
    have hrk_eq : rank (flatHull (L ∪ Λ)) = 3 := by
      apply le_antisymm
      · calc
          rank (flatHull (L ∪ Λ)) ≤ rank P := rank_mono hLΛ_sub
          _ = 3 := hP.2
      · calc
          (3 : Cardinal.{u}) = rank (flatHull (insert z₁ L)) := hPL.2.symm
          _ ≤ rank (flatHull (L ∪ Λ)) := rank_mono hsub1
    exact hPS.isRanked _ _ (isFlat_flatHull _) hP.1 hLΛ_sub (hrk_eq.trans hP.2.symm)
      (by rw [hrk_eq]; exact Cardinal.natCast_lt_aleph0)
  have hcop : Coplanar L Λ := ⟨hL, hΛ, by rw [← rank_flatHull, hLΛ_eq, hP.2]⟩
  have ho_LΛ : o ∈ flatHull (L ∪ Λ) := hLΛ_eq ▸ subset_flatHull _ (Set.mem_insert o L)
  obtain ⟨hP₁, hdom₁, hrng₁⟩ :=
    centralProjRel_isLinePerspectivityWith hPS.isProjective hcop ho_LΛ hoL hoΛ
  set P₁ := centralProjRel L Λ o
  have hP₁_inj : IsPartialInj P₁ := hP₁.props.1
  have hx₁y₁ : (x₁, z₁) ∈ P₁ :=
    ⟨refl_left x₁ x₂, refl_left z₁ w, line_comm x₁ o ▸ mem_line_right_of_mem ho_line hox₁.symm⟩
  have hx₂_dom : x₂ ∈ Prod.fst '' P₁ := hdom₁ ▸ refl_right x₁ x₂
  have hx₃_dom : x₃ ∈ Prod.fst '' P₁ := hdom₁ ▸ hx'.2.2.2
  obtain ⟨⟨a₂, y₂⟩, hx₂y₂, ha₂⟩ := hx₂_dom
  dsimp only at ha₂; rw [ha₂] at hx₂y₂
  obtain ⟨⟨a₃, y₃⟩, hx₃y₃, ha₃⟩ := hx₃_dom
  dsimp only at ha₃; rw [ha₃] at hx₃y₃
  have hy₂Λ : y₂ ∈ Λ := hrng₁ ▸ ⟨(x₂, y₂), hx₂y₂, rfl⟩
  have hy₃Λ : y₃ ∈ Λ := hrng₁ ▸ ⟨(x₃, y₃), hx₃y₃, rfl⟩
  have hy₂z₁ : y₂ ≠ z₁ := fun h => hx'.1 (hP₁_inj.2 x₁ x₂ z₁ hx₁y₁ (h ▸ hx₂y₂))
  have hy₃z₁ : y₃ ≠ z₁ := fun h => hx'.2.1 (hP₁_inj.2 x₁ x₃ z₁ hx₁y₁ (h ▸ hx₃y₃))
  have hy₂₃ : y₂ ≠ y₃ := fun h => hx'.2.2.1 (hP₁_inj.2 x₂ x₃ y₂ hx₂y₂ (h ▸ hx₃y₃))
  obtain ⟨P₂, hP₂, hdom₂, hrng₂, hz₁z₁, hy₂z₂, hy₃z₃⟩ :=
    exists_linePerspectivity_of_concurrent_triples hPS.isProjective hΛ hL' hΛL'
      (refl_left z₁ w) (refl_left z₁ z₂)
      hy₂Λ hy₃Λ hy₂z₁ hy₃z₁ hy₂₃
      (refl_right z₁ z₂) hz'.2.2.2 hz'.1.symm hz'.2.1.symm hz'.2.2.1
  exact ⟨P₁, P₂, hP₁.isLinePerspectivity, hP₂, hdom₁, hrng₁.trans hdom₂.symm, hrng₂,
    ⟨z₁, hx₁y₁, hz₁z₁⟩, ⟨y₂, hx₂y₂, hy₂z₂⟩, ⟨y₃, hx₃y₃, hy₃z₃⟩⟩

/-- Case 2 helper for Theorem 23.3.1: `L = L'` and `x₁ = z₁`. -/
private lemma theorem_23_3_1_case2 (hPS : IsProjectiveSpace X)
    {x₁ x₂ x₃ z₂ z₃ : X}
    (hx : IsCollinearTriple x₁ x₂ x₃) (hz : IsCollinearTriple x₁ z₂ z₃)
    (hLL' : line x₁ x₂ = line x₁ z₂) :
    ∃ P₁ P₂ : Set (X × X),
      IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧
      Prod.fst '' P₁ = line x₁ x₂ ∧ Prod.snd '' P₁ = Prod.fst '' P₂ ∧
      Prod.snd '' P₂ = line x₁ x₂ ∧
      (x₁, x₁) ∈ relComp P₂ P₁ ∧ (x₂, z₂) ∈ relComp P₂ P₁ ∧ (x₃, z₃) ∈ relComp P₂ P₁ := by
  have hx' := isCollinearTriple_iff_mem_line.mp hx
  have hz' := isCollinearTriple_iff_mem_line.mp hz
  set L := line x₁ x₂
  have hL : IsLine L := ⟨x₁, x₂, hx'.1, rfl⟩
  have hex_p : ∃ p : X, p ∉ L := by
    by_contra hall
    push Not at hall
    have hEq : L = Set.univ := Set.eq_univ_of_forall hall
    have h32 : (3 : Cardinal.{u}) ≤ 2 := by
      calc
        (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
        _ = rank L := by rw [hEq]
        _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
    exact absurd h32 (by norm_num)
  rcases hex_p with ⟨y₂, hy₂L⟩
  have hy₂x₁ : y₂ ≠ x₁ := fun h => hy₂L (h ▸ refl_left x₁ x₂)
  set Λ := line x₁ y₂
  have hΛ : IsLine Λ := ⟨x₁, y₂, hy₂x₁.symm, rfl⟩
  have hLΛ : L ≠ Λ := fun h => hy₂L (h ▸ refl_right x₁ y₂)
  obtain ⟨y₃, hy₃Λ, hy₃x₁, hy₃y₂⟩ := IsLong.exists_third_point hPS.isLong_three hy₂x₁.symm
  obtain ⟨P₁, hP₁, hdom₁, hrng₁, hx₁₁, hx₂y₂, hx₃y₃⟩ :=
    exists_linePerspectivity_of_concurrent_triples hPS.isProjective hL hΛ hLΛ
      (refl_left x₁ x₂) (refl_left x₁ y₂)
      (refl_right x₁ x₂) hx'.2.2.2 hx'.1.symm hx'.2.1.symm hx'.2.2.1
      (refl_right x₁ y₂) hy₃Λ hy₂x₁ hy₃x₁ hy₃y₂.symm
  have hz₂L : z₂ ∈ L := hLL' ▸ refl_right x₁ z₂
  have hz₃L : z₃ ∈ L := hLL' ▸ hz'.2.2.2
  obtain ⟨P₂, hP₂, hdom₂, hrng₂, hx₁₁', hy₂z₂, hy₃z₃⟩ :=
    exists_linePerspectivity_of_concurrent_triples hPS.isProjective hΛ hL hLΛ.symm
      (refl_left x₁ y₂) (refl_left x₁ x₂)
      (refl_right x₁ y₂) hy₃Λ hy₂x₁ hy₃x₁ hy₃y₂.symm
      hz₂L hz₃L hz'.1.symm hz'.2.1.symm hz'.2.2.1
  exact ⟨P₁, P₂, hP₁, hP₂, hdom₁, hrng₁.trans hdom₂.symm, hrng₂,
    ⟨x₁, hx₁₁, hx₁₁'⟩, ⟨y₂, hx₂y₂, hy₂z₂⟩, ⟨y₃, hx₃y₃, hy₃z₃⟩⟩

/-- Theorem 23.3.1. For any collinear triples `x₁ x₂ x₃` and `z₁ z₂ z₃` in a projective space `X`,
there exists a line projectivity `P` mapping `xᵢ ↦ zᵢ` for `i = 1, 2, 3`, expressed as the
composition of two or three line perspectivities. -/
theorem exists_lineProjectivity_collinearTriple (hPS : IsProjectiveSpace X)
    {x₁ x₂ x₃ z₁ z₂ z₃ : X}
    (hx : IsCollinearTriple x₁ x₂ x₃) (hz : IsCollinearTriple z₁ z₂ z₃) :
    ∃ P : Set (X × X), IsLineProjectivity P ∧
      Prod.fst '' P = line x₁ x₂ ∧ Prod.snd '' P = line z₁ z₂ ∧
      (x₁, z₁) ∈ P ∧ (x₂, z₂) ∈ P ∧ (x₃, z₃) ∈ P ∧
      ((∃ P₁ P₂ : Set (X × X), IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧
          P = relComp P₂ P₁) ∨
       (∃ P₁ P₂ P₃ : Set (X × X), IsLinePerspectivity P₁ ∧ IsLinePerspectivity P₂ ∧
          IsLinePerspectivity P₃ ∧ P = relComp P₃ (relComp P₂ P₁))) := by
  have hx' := isCollinearTriple_iff_mem_line.mp hx
  have hz' := isCollinearTriple_iff_mem_line.mp hz
  set L := line x₁ x₂
  set L' := line z₁ z₂
  have hL : IsLine L := ⟨x₁, x₂, hx'.1, rfl⟩
  have hL' : IsLine L' := ⟨z₁, z₂, hz'.1, rfl⟩
  by_cases hLL' : L = L'
  · -- Cases 2 & 3: L = L'
    by_cases h1 : x₁ = z₁
    · subst h1
      obtain ⟨P₁, P₂, hP₁, hP₂, hdom₁, hmid, hrng₂, h1, h2, h3⟩ :=
        theorem_23_3_1_case2 hPS hx hz hLL'
      have hP : IsLineProjectivity (relComp P₂ P₁) :=
        hP₂.isLineProjectivity.comp hP₁.isLineProjectivity hmid
      obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
      exact ⟨relComp P₂ P₁, hP, hdom.trans hdom₁, hrng.trans (hrng₂.trans hLL'),
        h1, h2, h3, Or.inl ⟨P₁, P₂, hP₁, hP₂, rfl⟩⟩
    · by_cases h2 : x₂ = z₂
      · subst h2
        have hx_sw : IsCollinearTriple x₂ x₁ x₃ := isCollinearTriple_iff_mem_line.mpr
          ⟨hx'.1.symm, hx'.2.2.1, hx'.2.1, line_comm x₁ x₂ ▸ hx'.2.2.2⟩
        have hz_sw : IsCollinearTriple x₂ z₁ z₃ := isCollinearTriple_iff_mem_line.mpr
          ⟨hz'.1.symm, hz'.2.2.1, hz'.2.1, line_comm z₁ x₂ ▸ hz'.2.2.2⟩
        have hLL'_sw : line x₂ x₁ = line x₂ z₁ := by
          rw [line_comm x₂ x₁, line_comm x₂ z₁]; exact hLL'
        obtain ⟨P₁, P₂, hP₁, hP₂, hdom₁, hmid, hrng₂, hm2, hm1, hm3⟩ :=
          theorem_23_3_1_case2 hPS hx_sw hz_sw hLL'_sw
        have hP : IsLineProjectivity (relComp P₂ P₁) :=
          hP₂.isLineProjectivity.comp hP₁.isLineProjectivity hmid
        obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
        exact ⟨relComp P₂ P₁, hP,
          hdom.trans (hdom₁.trans (line_comm x₂ x₁)),
          hrng.trans (hrng₂.trans ((line_comm x₂ x₁).trans hLL')),
          hm1, hm2, hm3, Or.inl ⟨P₁, P₂, hP₁, hP₂, rfl⟩⟩
      · by_cases h3 : x₃ = z₃
        · subst h3
          have hL_eq : line x₃ x₁ = L := hL.line_eq hx'.2.2.2 (refl_left x₁ x₂) hx'.2.1.symm
          have hL'_eq : line x₃ z₁ = L' := hL'.line_eq hz'.2.2.2 (refl_left z₁ z₂) hz'.2.1.symm
          have hx_sw : IsCollinearTriple x₃ x₁ x₂ := isCollinearTriple_iff_mem_line.mpr
            ⟨hx'.2.1.symm, hx'.2.2.1.symm, hx'.1, hL_eq.symm ▸ refl_right x₁ x₂⟩
          have hz_sw : IsCollinearTriple x₃ z₁ z₂ := isCollinearTriple_iff_mem_line.mpr
            ⟨hz'.2.1.symm, hz'.2.2.1.symm, hz'.1, hL'_eq.symm ▸ refl_right z₁ z₂⟩
          have hLL'_sw : line x₃ x₁ = line x₃ z₁ := hL_eq.trans (hLL'.trans hL'_eq.symm)
          obtain ⟨P₁, P₂, hP₁, hP₂, hdom₁, hmid, hrng₂, hm3, hm1, hm2⟩ :=
            theorem_23_3_1_case2 hPS hx_sw hz_sw hLL'_sw
          have hP : IsLineProjectivity (relComp P₂ P₁) :=
            hP₂.isLineProjectivity.comp hP₁.isLineProjectivity hmid
          obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
          exact ⟨relComp P₂ P₁, hP,
            hdom.trans (hdom₁.trans hL_eq),
            hrng.trans (hrng₂.trans (hL_eq.trans hLL')),
            hm1, hm2, hm3, Or.inl ⟨P₁, P₂, hP₁, hP₂, rfl⟩⟩
        · -- Case 3: L = L' and xᵢ ≠ zᵢ for all i
          have hex_p : ∃ p : X, p ∉ L := by
            by_contra hall
            push Not at hall
            have hEq : L = Set.univ := Set.eq_univ_of_forall hall
            have h32 : (3 : Cardinal.{u}) ≤ 2 := by
              calc
                (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := hPS.three_le_rank
                _ = rank L := by rw [hEq]
                _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
            exact absurd h32 (by norm_num)
          rcases hex_p with ⟨p, hpL⟩
          have hz₁L : z₁ ∈ L := hLL' ▸ refl_left z₁ z₂
          have hz₂L : z₂ ∈ L := hLL' ▸ refl_right z₁ z₂
          have hz₃L : z₃ ∈ L := hLL' ▸ hz'.2.2.2
          have hx₁p : x₁ ≠ p := fun h => hpL (h ▸ refl_left x₁ x₂)
          have hpz₁ : p ≠ z₁ := fun h => hpL (h ▸ hz₁L)
          obtain ⟨o₁, ho₁_line, ho₁x₁, ho₁p⟩ := IsLong.exists_third_point hPS.isLong_three hx₁p
          obtain ⟨o₃, ho₃_line, ho₃p, ho₃z₁⟩ := IsLong.exists_third_point hPS.isLong_three hpz₁
          set Λ := line p z₁
          set Λ' := line x₁ p
          have hΛ : IsLine Λ := ⟨p, z₁, hpz₁, rfl⟩
          have hΛ' : IsLine Λ' := ⟨x₁, p, hx₁p, rfl⟩
          have hΛ_ne : Λ ≠ Λ' := by
            intro hEq
            have hz₁_in : z₁ ∈ line x₁ p := by
              change z₁ ∈ Λ'
              rw [← hEq]
              exact refl_right p z₁
            have hL_eq : line x₁ z₁ = L := hL.line_eq (refl_left x₁ x₂) hz₁L h1
            have hp_in : p ∈ line x₁ z₁ := mem_line_right_of_mem hz₁_in h1
            exact hpL (hL_eq ▸ hp_in)
          have ho₁L : o₁ ∉ L := by
            intro ho₁L
            have hEq : line x₁ o₁ = L := hL.line_eq (refl_left x₁ x₂) ho₁L ho₁x₁.symm
            exact hpL (hEq ▸ mem_line_right_of_mem ho₁_line ho₁x₁.symm)
          have ho₁Λ : o₁ ∉ Λ := by
            intro ho₁Λ
            have hEq : line p o₁ = Λ := hΛ.line_eq (refl_left p z₁) ho₁Λ ho₁p.symm
            have hEq' : line p o₁ = Λ' := hΛ'.line_eq (refl_right x₁ p) ho₁_line ho₁p.symm
            exact hΛ_ne (hEq.symm.trans hEq')
          have ho₃L : o₃ ∉ L := by
            intro ho₃L
            have hEq : line z₁ o₃ = L := hL.line_eq hz₁L ho₃L ho₃z₁.symm
            exact hpL (hEq ▸ mem_line_left_of_mem ho₃_line ho₃z₁.symm)
          have ho₃Λ' : o₃ ∉ Λ' := by
            intro ho₃Λ'
            have hEq : line p o₃ = Λ' := hΛ'.line_eq (refl_right x₁ p) ho₃Λ' ho₃p.symm
            have hEq' : line p o₃ = Λ := hΛ.line_eq (refl_left p z₁) ho₃_line ho₃p.symm
            exact hΛ_ne (hEq'.symm.trans hEq)
          have hP_plane : IsPlane (flatHull (insert p L)) := isPlane_flatHull_insert hL hpL
          have hLΛ_eq : flatHull (L ∪ Λ) = flatHull (insert p L) := by
            apply Set.Subset.antisymm
            · apply flatHull_minimal (isFlat_flatHull _)
              refine Set.union_subset ((Set.subset_insert p L).trans (subset_flatHull _)) ?_
              exact isFlat_flatHull _ p (subset_flatHull _ (Set.mem_insert p L))
                z₁ (subset_flatHull _ (Set.mem_insert_of_mem p hz₁L))
            · apply flatHull_minimal (isFlat_flatHull _)
              intro q hq
              rcases hq with rfl | hqL
              · exact subset_flatHull _ (Or.inr (refl_left q z₁))
              · exact subset_flatHull _ (Or.inl hqL)
          have hΛ'L_eq : flatHull (Λ' ∪ L) = flatHull (insert p L) := by
            apply Set.Subset.antisymm
            · apply flatHull_minimal (isFlat_flatHull _)
              refine Set.union_subset ?_ ((Set.subset_insert p L).trans (subset_flatHull _))
              exact isFlat_flatHull _ x₁ (subset_flatHull _
                (Set.mem_insert_of_mem p (refl_left x₁ x₂)))
                p (subset_flatHull _ (Set.mem_insert p L))
            · apply flatHull_minimal (isFlat_flatHull _)
              intro q hq
              rcases hq with rfl | hqL
              · exact subset_flatHull _ (Or.inl (refl_right x₁ q))
              · exact subset_flatHull _ (Or.inr hqL)
          have ho₁_P : o₁ ∈ flatHull (insert p L) :=
            isFlat_flatHull _ x₁ (subset_flatHull _ (Set.mem_insert_of_mem p (refl_left x₁ x₂)))
              p (subset_flatHull _ (Set.mem_insert p L)) ho₁_line
          have ho₃_P : o₃ ∈ flatHull (insert p L) :=
            isFlat_flatHull _ p (subset_flatHull _ (Set.mem_insert p L))
              z₁ (subset_flatHull _ (Set.mem_insert_of_mem p hz₁L)) ho₃_line
          have hcop₁ : Coplanar L Λ := ⟨hL, hΛ, by rw [← rank_flatHull, hLΛ_eq, hP_plane.2]⟩
          have hcop₃ : Coplanar Λ' L := ⟨hΛ', hL, by rw [← rank_flatHull, hΛ'L_eq, hP_plane.2]⟩
          obtain ⟨hP₁, hdom₁, hrng₁⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
            hcop₁ (hLΛ_eq.symm ▸ ho₁_P) ho₁L ho₁Λ
          obtain ⟨hP₃, hdom₃, hrng₃⟩ := centralProjRel_isLinePerspectivityWith hPS.isProjective
            hcop₃ (hΛ'L_eq.symm ▸ ho₃_P) ho₃Λ' ho₃L
          set P₁ := centralProjRel L Λ o₁
          set P₃ := centralProjRel Λ' L o₃
          have hP₁_inj : IsPartialInj P₁ := hP₁.props.1
          have hP₃_inj : IsPartialInj P₃ := hP₃.props.1
          have hx₁v₁ : (x₁, p) ∈ P₁ :=
            ⟨refl_left x₁ x₂, refl_left p z₁,
              line_comm x₁ o₁ ▸ mem_line_right_of_mem ho₁_line ho₁x₁.symm⟩
          have hw₁z₁ : (p, z₁) ∈ P₃ :=
            ⟨refl_right x₁ p, hz₁L,
              line_comm p o₃ ▸ mem_line_right_of_mem ho₃_line ho₃p.symm⟩
          obtain ⟨⟨a₂, v₂⟩, hx₂v₂, ha₂⟩ :=
            show x₂ ∈ Prod.fst '' P₁ by rw [hdom₁]; exact refl_right x₁ x₂
          dsimp only at ha₂; rw [ha₂] at hx₂v₂
          obtain ⟨⟨a₃, v₃⟩, hx₃v₃, ha₃⟩ :=
            show x₃ ∈ Prod.fst '' P₁ by rw [hdom₁]; exact hx'.2.2.2
          dsimp only at ha₃; rw [ha₃] at hx₃v₃
          obtain ⟨⟨w₂, b₂⟩, hw₂z₂, hb₂⟩ :=
            show z₂ ∈ Prod.snd '' P₃ by rw [hrng₃]; exact hz₂L
          dsimp only at hb₂; rw [hb₂] at hw₂z₂
          obtain ⟨⟨w₃, b₃⟩, hw₃z₃, hb₃⟩ :=
            show z₃ ∈ Prod.snd '' P₃ by rw [hrng₃]; exact hz₃L
          dsimp only at hb₃; rw [hb₃] at hw₃z₃
          have hv₂Λ : v₂ ∈ Λ := hrng₁ ▸ ⟨(x₂, v₂), hx₂v₂, rfl⟩
          have hv₃Λ : v₃ ∈ Λ := hrng₁ ▸ ⟨(x₃, v₃), hx₃v₃, rfl⟩
          have hw₂Λ' : w₂ ∈ Λ' := hdom₃ ▸ ⟨(w₂, z₂), hw₂z₂, rfl⟩
          have hw₃Λ' : w₃ ∈ Λ' := hdom₃ ▸ ⟨(w₃, z₃), hw₃z₃, rfl⟩
          have hv₂p : v₂ ≠ p := fun h => hx'.1 (hP₁_inj.2 x₁ x₂ p hx₁v₁ (h ▸ hx₂v₂))
          have hv₃p : v₃ ≠ p := fun h => hx'.2.1 (hP₁_inj.2 x₁ x₃ p hx₁v₁ (h ▸ hx₃v₃))
          have hv₂₃ : v₂ ≠ v₃ := fun h => hx'.2.2.1 (hP₁_inj.2 x₂ x₃ v₂ hx₂v₂ (h ▸ hx₃v₃))
          have hw₂p : w₂ ≠ p := fun h => hz'.1 (hP₃_inj.1 p z₁ z₂ hw₁z₁ (h ▸ hw₂z₂))
          have hw₃p : w₃ ≠ p := fun h => hz'.2.1 (hP₃_inj.1 p z₁ z₃ hw₁z₁ (h ▸ hw₃z₃))
          have hw₂₃ : w₂ ≠ w₃ := fun h => hz'.2.2.1 (hP₃_inj.1 w₂ z₂ z₃ hw₂z₂ (h ▸ hw₃z₃))
          obtain ⟨P₂, hP₂, hdom₂, hrng₂, hpp, hv₂w₂, hv₃w₃⟩ :=
            exists_linePerspectivity_of_concurrent_triples hPS.isProjective hΛ hΛ' hΛ_ne
              (refl_left p z₁) (refl_right x₁ p)
              hv₂Λ hv₃Λ hv₂p hv₃p hv₂₃
              hw₂Λ' hw₃Λ' hw₂p hw₃p hw₂₃
          have hmid₁₂ : Prod.snd '' P₁ = Prod.fst '' P₂ := hrng₁.trans hdom₂.symm
          have hP₂₁ : IsLineProjectivity (relComp P₂ P₁) :=
            hP₂.isLineProjectivity.comp hP₁.isLinePerspectivity.isLineProjectivity hmid₁₂
          obtain ⟨hdom₂₁, hrng₂₁⟩ := relComp_dom_rng_of_eq hmid₁₂
          have hmid₂₃ : Prod.snd '' relComp P₂ P₁ = Prod.fst '' P₃ :=
            hrng₂₁.trans (hrng₂.trans hdom₃.symm)
          have hP : IsLineProjectivity (relComp P₃ (relComp P₂ P₁)) :=
            hP₃.isLinePerspectivity.isLineProjectivity.comp hP₂₁ hmid₂₃
          obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid₂₃
          refine ⟨relComp P₃ (relComp P₂ P₁), hP,
            hdom.trans (hdom₂₁.trans hdom₁), hrng.trans (hrng₃.trans hLL'),
            ⟨p, ⟨p, hx₁v₁, hpp⟩, hw₁z₁⟩,
            ⟨w₂, ⟨v₂, hx₂v₂, hv₂w₂⟩, hw₂z₂⟩,
            ⟨w₃, ⟨v₃, hx₃v₃, hv₃w₃⟩, hw₃z₃⟩,
            Or.inr ⟨P₁, P₂, P₃, hP₁.isLinePerspectivity, hP₂, hP₃.isLinePerspectivity, rfl⟩⟩
  · -- Case 1: L ≠ L'. At least one index i ∈ {1, 2, 3} has xᵢ ∉ L' and zᵢ ∉ L.
    have h1_or_2_or_3 : (x₁ ∉ L' ∧ z₁ ∉ L) ∨ (x₂ ∉ L' ∧ z₂ ∉ L) ∨ (x₃ ∉ L' ∧ z₃ ∉ L) := by
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨h1, h2, h3⟩
      -- At most one xᵢ ∈ L' and at most one zᵢ ∈ L.
      by_cases hx₁ : x₁ ∈ L'
      · have hx₂ : x₂ ∉ L' := fun h => hLL' (hL.eq_of_mem_two hL' (refl_left x₁ x₂)
          (refl_right x₁ x₂) hx₁ h hx'.1)
        have hx₃ : x₃ ∉ L' := fun h => hLL' (hL.eq_of_mem_two hL' (refl_left x₁ x₂)
          hx'.2.2.2 hx₁ h hx'.2.1)
        exact hLL' (hL'.eq_of_mem_two hL (refl_right z₁ z₂) hz'.2.2.2
          (h2 hx₂) (h3 hx₃) hz'.2.2.1).symm
      · have hz₁ : z₁ ∈ L := h1 hx₁
        have hz₂ : z₂ ∉ L := fun h => hLL' (hL'.eq_of_mem_two hL (refl_left z₁ z₂)
          (refl_right z₁ z₂) hz₁ h hz'.1).symm
        have hz₃ : z₃ ∉ L := fun h => hLL' (hL'.eq_of_mem_two hL (refl_left z₁ z₂)
          hz'.2.2.2 hz₁ h hz'.2.1).symm
        by_cases hx₂ : x₂ ∈ L'
        · have hx₃ : x₃ ∉ L' := fun h => hLL' (hL.eq_of_mem_two hL' (refl_right x₁ x₂)
            hx'.2.2.2 hx₂ h hx'.2.2.1)
          exact hz₃ (h3 hx₃)
        · exact hz₂ (h2 hx₂)
    rcases h1_or_2_or_3 with ⟨hx₁_not, hz₁_not⟩ | ⟨hx₂_not, hz₂_not⟩ | ⟨hx₃_not, hz₃_not⟩
    · obtain ⟨P₁, P₂, hP₁, hP₂, hdom₁, hmid, hrng₂, hm1, hm2, hm3⟩ :=
        theorem_23_3_1_case1 hPS hx hz hLL' hx₁_not hz₁_not
      have hP : IsLineProjectivity (relComp P₂ P₁) :=
        hP₂.isLineProjectivity.comp hP₁.isLineProjectivity hmid
      obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
      exact ⟨relComp P₂ P₁, hP, hdom.trans hdom₁, hrng.trans hrng₂,
        hm1, hm2, hm3, Or.inl ⟨P₁, P₂, hP₁, hP₂, rfl⟩⟩
    · have hx_sw : IsCollinearTriple x₂ x₁ x₃ := isCollinearTriple_iff_mem_line.mpr
        ⟨hx'.1.symm, hx'.2.2.1, hx'.2.1, line_comm x₁ x₂ ▸ hx'.2.2.2⟩
      have hz_sw : IsCollinearTriple z₂ z₁ z₃ := isCollinearTriple_iff_mem_line.mpr
        ⟨hz'.1.symm, hz'.2.2.1, hz'.2.1, line_comm z₁ z₂ ▸ hz'.2.2.2⟩
      have hLL'_sw : line x₂ x₁ ≠ line z₂ z₁ := by
        rw [line_comm x₂ x₁, line_comm z₂ z₁]; exact hLL'
      obtain ⟨P₁, P₂, hP₁, hP₂, hdom₁, hmid, hrng₂, hm2, hm1, hm3⟩ :=
        theorem_23_3_1_case1 hPS hx_sw hz_sw hLL'_sw
          (line_comm z₁ z₂ ▸ hx₂_not) (line_comm x₁ x₂ ▸ hz₂_not)
      have hP : IsLineProjectivity (relComp P₂ P₁) :=
        hP₂.isLineProjectivity.comp hP₁.isLineProjectivity hmid
      obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
      exact ⟨relComp P₂ P₁, hP, hdom.trans (hdom₁.trans (line_comm x₂ x₁)),
        hrng.trans (hrng₂.trans (line_comm z₂ z₁)),
        hm1, hm2, hm3, Or.inl ⟨P₁, P₂, hP₁, hP₂, rfl⟩⟩
    · have hL_eq : line x₃ x₁ = L := hL.line_eq hx'.2.2.2 (refl_left x₁ x₂) hx'.2.1.symm
      have hL'_eq : line z₃ z₁ = L' := hL'.line_eq hz'.2.2.2 (refl_left z₁ z₂) hz'.2.1.symm
      have hx_sw : IsCollinearTriple x₃ x₁ x₂ := isCollinearTriple_iff_mem_line.mpr
        ⟨hx'.2.1.symm, hx'.2.2.1.symm, hx'.1, hL_eq.symm ▸ refl_right x₁ x₂⟩
      have hz_sw : IsCollinearTriple z₃ z₁ z₂ := isCollinearTriple_iff_mem_line.mpr
        ⟨hz'.2.1.symm, hz'.2.2.1.symm, hz'.1, hL'_eq.symm ▸ refl_right z₁ z₂⟩
      have hLL'_sw : line x₃ x₁ ≠ line z₃ z₁ := by
        rw [hL_eq, hL'_eq]; exact hLL'
      obtain ⟨P₁, P₂, hP₁, hP₂, hdom₁, hmid, hrng₂, hm3, hm1, hm2⟩ :=
        theorem_23_3_1_case1 hPS hx_sw hz_sw hLL'_sw
          (hL'_eq.symm ▸ hx₃_not) (hL_eq.symm ▸ hz₃_not)
      have hP : IsLineProjectivity (relComp P₂ P₁) :=
        hP₂.isLineProjectivity.comp hP₁.isLineProjectivity hmid
      obtain ⟨hdom, hrng⟩ := relComp_dom_rng_of_eq hmid
      exact ⟨relComp P₂ P₁, hP, hdom.trans (hdom₁.trans hL_eq),
        hrng.trans (hrng₂.trans hL'_eq),
        hm1, hm2, hm3, Or.inl ⟨P₁, P₂, hP₁, hP₂, rfl⟩⟩

end Liner
