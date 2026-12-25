import LeanGeom.Liner.LineAffinities.Thalesian
import LeanGeom.Liner.Desargues.Affine
import LeanGeom.Liner.Desargues.AffineDesargues

/-!
# Line Shears in Desarguesian Affine Spaces (§15.3)

This file formalizes §15.3 of *Liner Geometry*:
- `isDesarguesian_iff_comp_lineShear` (Theorem 15.3.1): an affine space `X` is Desarguesian iff
  the composition of two line shears between concurrent lines `L₁, L₂, L₃` with `L₁ ≠ L₃` is a
  line shear.
- `exists_lineShear_comp_eq` (Lemma 15.3.2): if `R, R₁` are line shears around `o` with
  `dom[R₁] = dom[R]` and `rng[R₁] ≠ rng[R]`, then `R = R₂ ∘ R₁` for some line shear `R₂` around
  `o`.
- `isLineShear_eq_comp_two_shears` (Lemma 15.3.3): every line shear around `o` is a composition
  of two line shears around `o`.
- `comp_three_lineShears_eq_comp_two` (Lemma 15.3.4): the composition of three line shears around
  `o` is equal to the composition of two line shears around `o`.
- `foldr_lineShears_eq_comp_two` (Corollary 15.3.5): the composition of finitely many line shears
  around `o` is equal to the composition of two line shears around `o`.
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Helper: if `(x, y) ∈ R` with `x ≠ y` and `R` is a parallel projection in direction `d`,
then `dirLine x d = line x y`. -/
private lemma dirLine_eq_line_of_mem_dirProjRel {R : Set (X × X)} {d : Boundary X}
    (hRd : IsParallelProjIn R d) {x y : X} (hxy : (x, y) ∈ R) (hne : x ≠ y) :
    dirLine x d = line x y := by
  have hmem : y ∈ dirLine x d := dirLine_eq_iff.mp (hRd.2 ▸ hxy).2.2
  exact ((dirLine_isLine x d).line_eq (mem_dirLine x d) hmem hne).symm

/-- Helper: if `L₁, L₂` are distinct lines through `o`, there is a third line `L₃` through `o`
distinct from both `L₁` and `L₂` (in fact inside `flatHull (L₁ ∪ L₂)`). -/
private lemma exists_third_line_through (hAffSp : IsAffineSpace X)
    {L₁ L₂ : Set X} (hconc : Concurrent L₁ L₂) {o : X} (ho : o ∈ L₁ ∩ L₂) :
    ∃ L₃ : Set X, IsLine L₃ ∧ o ∈ L₃ ∧ L₃ ≠ L₁ ∧ L₃ ≠ L₂ := by
  obtain ⟨a, ha₁, hao⟩ := hconc.1.exists_ne o
  obtain ⟨b, hb₂, hbo⟩ := hconc.2.1.exists_ne o
  have hab : a ≠ b := by
    intro heq; subst heq
    exact hao (hconc.2.2.unique ⟨ha₁, hb₂⟩ ho)
  obtain ⟨c, hcab, hca, hcb⟩ := hAffSp.isLong_three.exists_third_point hab
  have hco : c ≠ o := by
    intro heq; subst heq
    have ha₂ : a ∈ L₂ := by
      have : line c b = L₂ := hconc.2.1.line_eq ho.2 hb₂ hbo.symm
      rw [← this]
      exact mem_line_left_of_mem' hcab hcb
    exact hao (hconc.2.2.unique ⟨ha₁, ha₂⟩ ho)
  refine ⟨line o c, ⟨o, c, hco.symm, rfl⟩, refl_left o c, ?_, ?_⟩
  · intro heq
    have hc₁ : c ∈ L₁ := heq ▸ refl_right o c
    have hb₁ : b ∈ L₁ := by
      have : line a c = L₁ := hconc.1.line_eq ha₁ hc₁ hca.symm
      rw [← this]
      exact mem_line_right_of_mem hcab hca.symm
    exact hbo (hconc.2.2.unique ⟨hb₁, hb₂⟩ ho)
  · intro heq
    have hc₂ : c ∈ L₂ := heq ▸ refl_right o c
    have ha₂ : a ∈ L₂ := by
      have : line b c = L₂ := hconc.2.1.line_eq hb₂ hc₂ hcb.symm
      rw [← this]
      exact mem_line_left_of_mem hcab hcb.symm
    exact hao (hconc.2.2.unique ⟨ha₁, ha₂⟩ ho)

/-- **Theorem 15.3.1.** An affine space `X` is Desarguesian if and only if for any line shears
`P : L₁ → L₂` and `R : L₂ → L₃` between concurrent lines `L₁, L₂, L₃` with `L₁ ≠ L₃`, the
composition `R ∘ P` is a line shear. -/
theorem isDesarguesian_iff_comp_lineShear (hAffSp : IsAffineSpace X) :
    IsDesarguesian X ↔
      ∀ (P R : Set (X × X)), IsLineShear P → IsLineShear R →
        Prod.snd '' P = Prod.fst '' R → Prod.fst '' P ≠ Prod.snd '' R →
        ((Prod.fst '' P) ∩ (Prod.snd '' P) ∩ (Prod.snd '' R)).Nonempty →
        IsLineShear (relComp R P) := by
  constructor
  · intro hDes P R hP hR hmid hne ⟨o, ⟨ho₁, ho₂⟩, ho₃⟩
    set L₁ := Prod.fst '' P
    set L₂ := Prod.snd '' P
    set L₃ := Prod.snd '' R
    obtain ⟨⟨⟨dP, hPd⟩, hL₁, hL₂⟩, hP_uniq⟩ := hP
    obtain ⟨⟨⟨dR, hRd⟩, _, hL₃⟩, hR_uniq⟩ := hR
    have hL₁L₂ : Concurrent L₁ L₂ := ⟨hL₁, hL₂, hP_uniq⟩
    have hL₂L₃ : Concurrent L₂ L₃ := ⟨hL₂, hL₃, hmid ▸ hR_uniq⟩
    have hL₁L₃ : Concurrent L₁ L₃ :=
      Concurrent.of_inter_nonempty_ne hL₁ hL₃ hne ⟨o, ho₁, ho₃⟩
    have hoP : (o, o) ∈ P := hPd.self_mem_of_mem_inter ho₁ ho₂
    have hoR : (o, o) ∈ R := hRd.self_mem_of_mem_inter (hmid ▸ ho₂) ho₃
    have hP_inj : IsPartialInj P := hPd.isPartialInj_of_isLine hAffSp hL₁ hL₂
    have hR_inj : IsPartialInj R := hRd.isPartialInj_of_isLine hAffSp (hmid ▸ hL₂) hL₃
    -- Pick a₁ ∈ L₁ \ {o}, a₂ = P(a₁), a₃ = R(a₂)
    obtain ⟨a₁, ha₁, ha₁o⟩ := hL₁.exists_ne o
    obtain ⟨⟨a₁', a₂⟩, ha₁₂, rfl⟩ := ha₁
    have ha₂ : a₂ ∈ L₂ := ⟨(a₁', a₂), ha₁₂, rfl⟩
    have ha₂o : a₂ ≠ o := fun h => ha₁o (hP_inj.2 a₁' o o (h ▸ ha₁₂) hoP)
    obtain ⟨⟨a₂', a₃⟩, ha₂₃, ha₂_eq⟩ := (hmid ▸ ha₂ : a₂ ∈ Prod.fst '' R)
    dsimp only at ha₂_eq; subst ha₂_eq
    have ha₃ : a₃ ∈ L₃ := ⟨(a₂', a₃), ha₂₃, rfl⟩
    have ha₃o : a₃ ≠ o := fun h => ha₂o (hR_inj.2 a₂' o o (h ▸ ha₂₃) hoR)
    have ha₁_not_L₃ : a₁' ∉ L₃ := fun h =>
      ha₁o (hL₁L₃.2.2.unique ⟨⟨(a₁', a₂'), ha₁₂, rfl⟩, h⟩ ⟨ho₁, ho₃⟩)
    have ha₃_not_L₁ : a₃ ∉ L₁ := fun h =>
      ha₃o (hL₁L₃.2.2.unique ⟨h, ha₃⟩ ⟨ho₁, ho₃⟩)
    -- Construct the candidate line shear T : L₁ → L₃ with T(a₁') = a₃
    obtain ⟨T, ⟨hT, hT_dom, hT_rng, hoT, haT⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hL₁L₃ ⟨ho₁, ho₃⟩
        ⟨(a₁', a₂'), ha₁₂, rfl⟩ ha₁_not_L₃ ha₃ ha₃_not_L₁
    suffices hEq : relComp R P = T by rw [hEq]; exact hT
    obtain ⟨⟨dT, hTd⟩, _, _⟩ := hT.1
    have ha₁a₂ : a₁' ≠ a₂' := fun h =>
      ha₁o (hL₁L₂.2.2.unique ⟨⟨(a₁', a₂'), ha₁₂, rfl⟩, h ▸ ha₂⟩ ⟨ho₁, ho₂⟩)
    have ha₂a₃ : a₂' ≠ a₃ := fun h =>
      ha₂o (hL₂L₃.2.2.unique ⟨ha₂, h ▸ ha₃⟩ ⟨ho₂, ho₃⟩)
    have ha₁a₃ : a₁' ≠ a₃ := fun h => ha₁_not_L₃ (h ▸ ha₃)
    have hdT_eq : dirLine a₁' dT = line a₁' a₃ :=
      dirLine_eq_line_of_mem_dirProjRel hTd haT ha₁a₃
    -- Show every (x₁, x₃) ∈ relComp R P belongs to T
    have hsub : relComp R P ⊆ T := by
      rintro ⟨x₁, x₃⟩ ⟨x₂, hx₁₂, hx₂₃⟩
      by_cases hx₁o : x₁ = o
      · subst hx₁o
        have hx₂o : x₂ = x₁ := hP_inj.1 x₁ x₂ x₁ hx₁₂ hoP
        subst hx₂o
        have hx₃o : x₃ = x₂ := hR_inj.1 x₂ x₃ x₂ hx₂₃ hoR
        subst hx₃o; exact hoT
      have hx₁ : x₁ ∈ L₁ := ⟨(x₁, x₂), hx₁₂, rfl⟩
      have hx₂ : x₂ ∈ L₂ := ⟨(x₁, x₂), hx₁₂, rfl⟩
      have hx₃ : x₃ ∈ L₃ := ⟨(x₂, x₃), hx₂₃, rfl⟩
      have hx₂o : x₂ ≠ o := fun h => hx₁o (hP_inj.2 x₁ o o (h ▸ hx₁₂) hoP)
      have hx₃o : x₃ ≠ o := fun h => hx₂o (hR_inj.2 x₂ o o (h ▸ hx₂₃) hoR)
      have hx₁x₂ : x₁ ≠ x₂ := fun h =>
        hx₁o (hL₁L₂.2.2.unique ⟨hx₁, h ▸ hx₂⟩ ⟨ho₁, ho₂⟩)
      have hx₂x₃ : x₂ ≠ x₃ := fun h =>
        hx₂o (hL₂L₃.2.2.unique ⟨hx₂, h ▸ hx₃⟩ ⟨ho₂, ho₃⟩)
      have hx₁x₃ : x₁ ≠ x₃ := fun h =>
        hx₁o (hL₁L₃.2.2.unique ⟨hx₁, h ▸ hx₃⟩ ⟨ho₁, ho₃⟩)
      have hpar₁₂ : IsParallel (line a₁' a₂') (line x₁ x₂) := by
        rw [← dirLine_eq_line_of_mem_dirProjRel hPd ha₁₂ ha₁a₂,
          ← dirLine_eq_line_of_mem_dirProjRel hPd hx₁₂ hx₁x₂]
        exact dirLine_isParallel a₁' x₁ dP
      have hpar₂₃ : IsParallel (line a₂' a₃) (line x₂ x₃) := by
        rw [← dirLine_eq_line_of_mem_dirProjRel hRd ha₂₃ ha₂a₃,
          ← dirLine_eq_line_of_mem_dirProjRel hRd hx₂₃ hx₂x₃]
        exact dirLine_isParallel a₂' x₂ dR
      -- Prove line a₁' a₃ ∥ line x₁ x₃
      have hpar₁₃ : IsParallel (line a₁' a₃) (line x₁ x₃) := by
        by_cases hcol_a : a₃ ∈ line a₁' a₂'
        · have h1 : line a₁' a₂' = line a₂' a₃ :=
            (line_eq_of_mem (refl_right a₁' a₂') hcol_a ha₂a₃).symm
          have h2 : line a₁' a₃ = line a₁' a₂' :=
            line_eq_of_mem (refl_left a₁' a₂') hcol_a ha₁a₃
          have hpar_x : IsParallel (line x₁ x₂) (line x₂ x₃) :=
            isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              (isFlat_line x₁ x₂) (isFlat_line a₁' a₂') (isFlat_line x₂ x₃)
              (isParallel_symm hpar₁₂) (h1 ▸ hpar₂₃)
          have hx_eq : line x₁ x₂ = line x₂ x₃ :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line x₁ x₂) (isFlat_line x₂ x₃)
              ⟨x₂, refl_right x₁ x₂, refl_left x₂ x₃⟩).mp hpar_x
          have h3 : line x₁ x₃ = line x₁ x₂ :=
            line_eq_of_mem (refl_left x₁ x₂) (hx_eq ▸ refl_right x₂ x₃) hx₁x₃
          rw [h2, h3]; exact hpar₁₂
        have hcol_x : x₃ ∉ line x₁ x₂ := by
          intro hcx
          have h1 : line x₁ x₂ = line x₂ x₃ :=
            (line_eq_of_mem (refl_right x₁ x₂) hcx hx₂x₃).symm
          have hpar_a : IsParallel (line a₁' a₂') (line a₂' a₃) :=
            isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
              (isFlat_line a₁' a₂') (isFlat_line x₁ x₂) (isFlat_line a₂' a₃)
              hpar₁₂ (h1 ▸ isParallel_symm hpar₂₃)
          have ha_eq : line a₁' a₂' = line a₂' a₃ :=
            (isParallel_iff_eq_of_inter_nonempty (isFlat_line a₁' a₂') (isFlat_line a₂' a₃)
              ⟨a₂', refl_right a₁' a₂', refl_left a₂' a₃⟩).mp hpar_a
          exact hcol_a (ha_eq ▸ refl_right a₂' a₃)
        have hconc3 : AreConcurrent ({L₁, L₂, L₃} : Set (Set X)) := by
          refine ⟨?_, o, ?_, ?_⟩
          · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
            rcases hL with rfl | rfl | rfl <;> assumption
          · intro L hL; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hL
            rcases hL with rfl | rfl | rfl <;> assumption
          · intro y hy
            exact hL₁L₂.2.2.unique ⟨hy L₁ (by simp), hy L₂ (by simp)⟩ ⟨ho₁, ho₂⟩
        have ha₁_mem : a₁' ∈ L₁ \ (L₂ ∪ L₃) :=
          ⟨⟨(a₁', a₂'), ha₁₂, rfl⟩, fun h => h.elim
            (fun h2 => ha₁o (hL₁L₂.2.2.unique ⟨⟨(a₁', a₂'), ha₁₂, rfl⟩, h2⟩ ⟨ho₁, ho₂⟩))
            ha₁_not_L₃⟩
        have hx₁_mem : x₁ ∈ L₁ \ (L₂ ∪ L₃) :=
          ⟨hx₁, fun h => h.elim
            (fun h2 => hx₁o (hL₁L₂.2.2.unique ⟨hx₁, h2⟩ ⟨ho₁, ho₂⟩))
            (fun h3 => hx₁o (hL₁L₃.2.2.unique ⟨hx₁, h3⟩ ⟨ho₁, ho₃⟩))⟩
        have ha₂_mem : a₂' ∈ L₂ \ (L₁ ∪ L₃) :=
          ⟨ha₂, fun h => h.elim
            (fun h1 => ha₂o (hL₁L₂.2.2.unique ⟨h1, ha₂⟩ ⟨ho₁, ho₂⟩))
            (fun h3 => ha₂o (hL₂L₃.2.2.unique ⟨ha₂, h3⟩ ⟨ho₂, ho₃⟩))⟩
        have hx₂_mem : x₂ ∈ L₂ \ (L₁ ∪ L₃) :=
          ⟨hx₂, fun h => h.elim
            (fun h1 => hx₂o (hL₁L₂.2.2.unique ⟨h1, hx₂⟩ ⟨ho₁, ho₂⟩))
            (fun h3 => hx₂o (hL₂L₃.2.2.unique ⟨hx₂, h3⟩ ⟨ho₂, ho₃⟩))⟩
        have ha₃_mem : a₃ ∈ L₃ \ (L₁ ∪ L₂) :=
          ⟨ha₃, fun h => h.elim ha₃_not_L₁
            (fun h2 => ha₃o (hL₂L₃.2.2.unique ⟨h2, ha₃⟩ ⟨ho₂, ho₃⟩))⟩
        have hx₃_mem : x₃ ∈ L₃ \ (L₁ ∪ L₂) :=
          ⟨hx₃, fun h => h.elim
            (fun h1 => hx₃o (hL₁L₃.2.2.unique ⟨h1, hx₃⟩ ⟨ho₁, ho₃⟩))
            (fun h2 => hx₃o (hL₂L₃.2.2.unique ⟨h2, hx₃⟩ ⟨ho₂, ho₃⟩))⟩
        by_cases hcopl : L₃ ⊆ flatHull (L₁ ∪ L₂)
        · have hP₀ : IsPlane (flatHull (L₁ ∪ L₂)) := hL₁L₂.isPlane_flatHull_union
          have hADA := (hasAffineDesargues_iff_parallel_of_isKRanked_three
            hAffSp.isKRanked_three).mp (hasAffineDesargues_of_isDesarguesian hDes)
          have hTa : IsTriangle a₁' a₂' a₃ := by
            have h1 : flatHull ({a₁', a₂', a₃} : Set X) =
                flatHull (insert a₃ (line a₁' a₂')) := by
              rw [← flatHull_pair a₁' a₂', flatHull_insert_flatHull]
              congr 1; ext z; simp [or_comm, or_left_comm]
            have h2 := isPlane_flatHull_insert ⟨a₁', a₂', ha₁a₂, rfl⟩ hcol_a
            unfold IsTriangle
            rw [← rank_flatHull, h1]; exact h2.2
          have hTx : IsTriangle x₁ x₂ x₃ := by
            have h1 : flatHull ({x₁, x₂, x₃} : Set X) =
                flatHull (insert x₃ (line x₁ x₂)) := by
              rw [← flatHull_pair x₁ x₂, flatHull_insert_flatHull]
              congr 1; ext z; simp [or_comm, or_left_comm]
            have h2 := isPlane_flatHull_insert ⟨x₁, x₂, hx₁x₂, rfl⟩ hcol_x
            unfold IsTriangle
            rw [← rank_flatHull, h1]; exact h2.2
          exact hADA (flatHull (L₁ ∪ L₂)) L₁ L₂ L₃ hP₀ hconc3
            (Set.subset_union_left.trans (subset_flatHull _))
            (Set.subset_union_right.trans (subset_flatHull _)) hcopl
            a₁' x₁ a₂' x₂ a₃ x₃ ha₁_mem hx₁_mem ha₂_mem hx₂_mem ha₃_mem hx₃_mem
            hTa hTx hpar₁₂ hpar₂₃
        · have hrk4 : (4 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
            have hP₀ : IsPlane (flatHull (L₁ ∪ L₂)) := hL₁L₂.isPlane_flatHull_union
            have hne_u : flatHull (L₁ ∪ L₂) ≠ Set.univ := fun hu =>
              hcopl (hu.symm ▸ Set.subset_univ L₃)
            have hlt : rank (flatHull (L₁ ∪ L₂)) < rank (Set.univ : Set X) := by
              refine lt_of_le_of_ne (rank_mono (Set.subset_univ _)) ?_
              intro heq
              exact hne_u (hAffSp.isRanked _ _ hP₀.1 isFlat_univ (Set.subset_univ _)
                heq (by rw [hP₀.2]; simp))
            rw [hP₀.2] at hlt
            have := cardinal_add_one_le_of_lt (by simp : (3 : Cardinal.{u}) < Cardinal.aleph0) hlt
            norm_num at this; exact this
          exact desargues_affine hAffSp.isAffine hAffSp.isRegular hrk4
            (Or.inr hconc3) ha₁_mem hx₁_mem ha₂_mem hx₂_mem ha₃_mem hx₃_mem hpar₁₂ hpar₂₃
      -- From line a₁' a₃ ∥ line x₁ x₃, deduce (x₁, x₃) ∈ T
      have hpar_Tx : IsParallel (line x₁ x₃) (dirLine x₁ dT) :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line x₁ x₃) (isFlat_of_isLine (dirLine_isLine a₁' dT))
          (isFlat_of_isLine (dirLine_isLine x₁ dT))
          (hdT_eq.symm ▸ isParallel_symm hpar₁₃) (dirLine_isParallel a₁' x₁ dT)
      have hline_eq : line x₁ x₃ = dirLine x₁ dT :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line x₁ x₃)
          (isFlat_of_isLine (dirLine_isLine x₁ dT))
          ⟨x₁, refl_left x₁ x₃, mem_dirLine x₁ dT⟩).mp hpar_Tx
      have hdir : dirLine x₁ dT = dirLine x₃ dT :=
        dirLine_eq_iff.mpr (hline_eq ▸ refl_right x₁ x₃)
      exact hTd.2.symm ▸ ⟨hT_dom.symm ▸ hx₁, hT_rng.symm ▸ hx₃, hdir⟩
    -- Equality follows since both are partial functions with domain L₁
    ext ⟨x, z⟩
    constructor
    · exact fun h => hsub h
    · intro hxT
      have hxL₁ : x ∈ L₁ := hT_dom ▸ ⟨(x, z), hxT, rfl⟩
      obtain ⟨⟨x₀, y⟩, hxy, rfl⟩ := hxL₁
      have hyL₂ : y ∈ Prod.fst '' R := hmid ▸ ⟨(x₀, y), hxy, rfl⟩
      obtain ⟨⟨y₀, z'⟩, hyz', hyeq⟩ := hyL₂
      dsimp only at hyeq; subst hyeq
      have hxz' : (x₀, z') ∈ relComp R P := ⟨y₀, hxy, hyz'⟩
      have hz_eq : z = z' := hTd.1 x₀ z z' hxT (hsub hxz')
      exact hz_eq ▸ hxz'
  · intro hcomp
    rw [isDesarguesian_iff_hasAffineDesargues_of_isAffine hAffSp.isAffine,
      hasAffineDesargues_iff_parallel_of_isKRanked_three hAffSp.isKRanked_three]
    intro P₀ A B C _ hconc _ _ _ a a' b b' c c' ha ha' hb hb' hc hc' _ _ hab hbc
    obtain ⟨hlines, o, ho_all, ho_uniq⟩ := hconc
    have hA : IsLine A := hlines A (by simp)
    have hB : IsLine B := hlines B (by simp)
    have hC : IsLine C := hlines C (by simp)
    have hoA : o ∈ A := ho_all A (by simp)
    have hoB : o ∈ B := ho_all B (by simp)
    have hoC : o ∈ C := ho_all C (by simp)
    have hAB_ne : A ≠ B := fun h => ha.2 (Or.inl (h ▸ ha.1))
    have hBC_ne : B ≠ C := fun h => hb.2 (Or.inr (h ▸ hb.1))
    have hAC_ne : A ≠ C := fun h => ha.2 (Or.inr (h ▸ ha.1))
    have hAB : Concurrent A B := Concurrent.of_inter_nonempty_ne hA hB hAB_ne ⟨o, hoA, hoB⟩
    have hBC : Concurrent B C := Concurrent.of_inter_nonempty_ne hB hC hBC_ne ⟨o, hoB, hoC⟩
    obtain ⟨P, ⟨hP, hP_dom, hP_rng, _, habP⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hAB ⟨hoA, hoB⟩
        ha.1 (fun h => ha.2 (Or.inl h)) hb.1 (fun h => hb.2 (Or.inl h))
    obtain ⟨R, ⟨hR, hR_dom, hR_rng, _, hbcR⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hBC ⟨hoB, hoC⟩
        hb.1 (fun h => hb.2 (Or.inr h)) hc.1 (fun h => hc.2 (Or.inr h))
    have hRP : IsLineShear (relComp R P) :=
      hcomp P R hP hR (hP_rng.trans hR_dom.symm) (hP_dom.symm ▸ hR_rng.symm ▸ hAC_ne)
        ⟨o, ⟨hP_dom.symm ▸ hoA, hP_rng.symm ▸ hoB⟩, hR_rng.symm ▸ hoC⟩
    -- Show (a', b') ∈ P and (b', c') ∈ R
    obtain ⟨⟨dP, hPd⟩, _, _⟩ := hP.1
    obtain ⟨⟨dR, hRd⟩, _, _⟩ := hR.1
    have hab_ne : a ≠ b := fun h => ha.2 (Or.inl (h ▸ hb.1))
    have hbc_ne : b ≠ c := fun h => hb.2 (Or.inr (h ▸ hc.1))
    have ha'b'_P : (a', b') ∈ P := by
      have hpar : IsParallel (line a' b') (dirLine a' dP) :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line a' b') (isFlat_of_isLine (dirLine_isLine a dP))
          (isFlat_of_isLine (dirLine_isLine a' dP))
          (dirLine_eq_line_of_mem_dirProjRel hPd habP hab_ne ▸ isParallel_symm hab)
          (dirLine_isParallel a a' dP)
      have heq : line a' b' = dirLine a' dP :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b')
          (isFlat_of_isLine (dirLine_isLine a' dP))
          ⟨a', refl_left a' b', mem_dirLine a' dP⟩).mp hpar
      exact hPd.2.symm ▸ ⟨hP_dom.symm ▸ ha'.1, hP_rng.symm ▸ hb'.1,
        dirLine_eq_iff.mpr (heq ▸ refl_right a' b')⟩
    have hb'c'_R : (b', c') ∈ R := by
      have hpar : IsParallel (line b' c') (dirLine b' dR) :=
        isParallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          (isFlat_line b' c') (isFlat_of_isLine (dirLine_isLine b dR))
          (isFlat_of_isLine (dirLine_isLine b' dR))
          (dirLine_eq_line_of_mem_dirProjRel hRd hbcR hbc_ne ▸ isParallel_symm hbc)
          (dirLine_isParallel b b' dR)
      have heq : line b' c' = dirLine b' dR :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line b' c')
          (isFlat_of_isLine (dirLine_isLine b' dR))
          ⟨b', refl_left b' c', mem_dirLine b' dR⟩).mp hpar
      exact hRd.2.symm ▸ ⟨hR_dom.symm ▸ hb'.1, hR_rng.symm ▸ hc'.1,
        dirLine_eq_iff.mpr (heq ▸ refl_right b' c')⟩
    obtain ⟨⟨d, hRPd⟩, _, _⟩ := hRP.1
    have hac_ne : a ≠ c := fun h => ha.2 (Or.inr (h ▸ hc.1))
    have ha'c'_ne : a' ≠ c' := fun h => ha'.2 (Or.inr (h ▸ hc'.1))
    rw [← dirLine_eq_line_of_mem_dirProjRel hRPd ⟨b, habP, hbcR⟩ hac_ne,
      ← dirLine_eq_line_of_mem_dirProjRel hRPd ⟨b', ha'b'_P, hb'c'_R⟩ ha'c'_ne]
    exact dirLine_isParallel a a' d

/-- **Lemma 15.3.2.** Let `R, R₁` be line shears around a point `o` in a Desarguesian affine
space `X`. If `dom[R₁] = dom[R]` and `rng[R₁] ≠ rng[R]`, then there exists a line shear `R₂`
around `o` such that `R = R₂ ∘ R₁`. -/
lemma exists_lineShear_comp_eq (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {R R₁ : Set (X × X)} {o : X} (hR : IsLineShear R) (hR₁ : IsLineShear R₁)
    (hoR : (o, o) ∈ R) (hoR₁ : (o, o) ∈ R₁)
    (hdom : Prod.fst '' R₁ = Prod.fst '' R) (hrng_ne : Prod.snd '' R₁ ≠ Prod.snd '' R) :
    ∃ R₂ : Set (X × X), IsLineShear R₂ ∧ (o, o) ∈ R₂ ∧
      Prod.fst '' R₂ = Prod.snd '' R₁ ∧ Prod.snd '' R₂ = Prod.snd '' R ∧
      R = relComp R₂ R₁ := by
  have ho_dom : o ∈ Prod.fst '' R := ⟨(o, o), hoR, rfl⟩
  have ho_rng : o ∈ Prod.snd '' R := ⟨(o, o), hoR, rfl⟩
  have ho_rng₁ : o ∈ Prod.snd '' R₁ := ⟨(o, o), hoR₁, rfl⟩
  have hconc₂ : Concurrent (Prod.snd '' R₁) (Prod.snd '' R) :=
    Concurrent.of_inter_nonempty_ne hR₁.1.2.2 hR.1.2.2 hrng_ne ⟨o, ho_rng₁, ho_rng⟩
  obtain ⟨x, hx_dom, hxo⟩ := hR.1.2.1.exists_ne o
  obtain ⟨⟨x₀, y⟩, hxyR, rfl⟩ := hx_dom
  obtain ⟨⟨x₁, y₁⟩, hxy₁, hx₁_eq⟩ := (hdom.symm ▸ ⟨(x₀, y), hxyR, rfl⟩ : x₀ ∈ Prod.fst '' R₁)
  dsimp only at hx₁_eq; subst hx₁_eq
  have hy_rng : y ∈ Prod.snd '' R := ⟨(x₁, y), hxyR, rfl⟩
  have hy₁_rng : y₁ ∈ Prod.snd '' R₁ := ⟨(x₁, y₁), hxy₁, rfl⟩
  have hyo : y ≠ o := fun h => hxo ((hR.1.isPartialInj hAffSp).2 x₁ o o (h ▸ hxyR) hoR)
  have hy₁o : y₁ ≠ o := fun h => hxo ((hR₁.1.isPartialInj hAffSp).2 x₁ o o (h ▸ hxy₁) hoR₁)
  have hy₁_not : y₁ ∉ Prod.snd '' R := fun h =>
    hy₁o (hconc₂.2.2.unique ⟨hy₁_rng, h⟩ ⟨ho_rng₁, ho_rng⟩)
  have hy_not : y ∉ Prod.snd '' R₁ := fun h =>
    hyo (hconc₂.2.2.unique ⟨h, hy_rng⟩ ⟨ho_rng₁, ho_rng⟩)
  obtain ⟨R₂, ⟨hR₂, hR₂_dom, hR₂_rng, hoR₂, hyR₂⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc₂ ⟨ho_rng₁, ho_rng⟩
      hy₁_rng hy₁_not hy_rng hy_not
  have hdom_ne_rng : Prod.fst '' R₁ ≠ Prod.snd '' R₂ := by
    rw [hdom, hR₂_rng]
    intro heq
    exact hxo (hR.2.unique ⟨⟨(x₁, y), hxyR, rfl⟩, heq ▸ ⟨(x₁, y), hxyR, rfl⟩⟩ ⟨ho_dom, ho_rng⟩)
  have hcomp_sh : IsLineShear (relComp R₂ R₁) :=
    (isDesarguesian_iff_comp_lineShear hAffSp).mp hDes R₁ R₂ hR₁ hR₂
      hR₂_dom.symm hdom_ne_rng ⟨o, ⟨hdom.symm ▸ ho_dom, ho_rng₁⟩, hR₂_rng.symm ▸ ho_rng⟩
  have hdr := relComp_dom_rng_of_eq hR₂_dom.symm
  have hconcR : Concurrent (Prod.fst '' R) (Prod.snd '' R) := ⟨hR.1.2.1, hR.1.2.2, hR.2⟩
  have hx_not_rng : x₁ ∉ Prod.snd '' R := fun h =>
    hxo (hconcR.2.2.unique ⟨⟨(x₁, y), hxyR, rfl⟩, h⟩ ⟨ho_dom, ho_rng⟩)
  have hy_not_dom : y ∉ Prod.fst '' R := fun h =>
    hyo (hconcR.2.2.unique ⟨h, hy_rng⟩ ⟨ho_dom, ho_rng⟩)
  have huniq := existsUnique_lineShear_of_concurrent hAffSp hconcR ⟨ho_dom, ho_rng⟩
    ⟨(x₁, y), hxyR, rfl⟩ hx_not_rng hy_rng hy_not_dom
  have hEq : R = relComp R₂ R₁ :=
    huniq.unique ⟨hR, rfl, rfl, hoR, hxyR⟩
      ⟨hcomp_sh, hdr.1.trans hdom, hdr.2.trans hR₂_rng, ⟨o, hoR₁, hoR₂⟩, ⟨y₁, hxy₁, hyR₂⟩⟩
  exact ⟨R₂, hR₂, hoR₂, hR₂_dom, hR₂_rng, hEq⟩

/-- **Lemma 15.3.3.** Every line shear around a point `o` of a Desarguesian affine space `X` is
the composition of two line shears around `o`. -/
lemma isLineShear_eq_comp_two_shears (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {R : Set (X × X)} {o : X} (hR : IsLineShear R) (hoR : (o, o) ∈ R) :
    ∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ (o, o) ∈ R₁ ∧ (o, o) ∈ R₂ ∧
      R = relComp R₂ R₁ := by
  have ho_dom : o ∈ Prod.fst '' R := ⟨(o, o), hoR, rfl⟩
  have ho_rng : o ∈ Prod.snd '' R := ⟨(o, o), hoR, rfl⟩
  have hconcR : Concurrent (Prod.fst '' R) (Prod.snd '' R) := ⟨hR.1.2.1, hR.1.2.2, hR.2⟩
  obtain ⟨Λ, hΛ, hoΛ, hΛ_dom, hΛ_rng⟩ := exists_third_line_through hAffSp hconcR ⟨ho_dom, ho_rng⟩
  have hconc₁ : Concurrent (Prod.fst '' R) Λ :=
    Concurrent.of_inter_nonempty_ne hR.1.2.1 hΛ hΛ_dom.symm ⟨o, ho_dom, hoΛ⟩
  obtain ⟨a, ha_dom, hao⟩ := hR.1.2.1.exists_ne o
  obtain ⟨b, hb_Λ, hbo⟩ := hΛ.exists_ne o
  have ha_not : a ∉ Λ := fun h => hao (hconc₁.2.2.unique ⟨ha_dom, h⟩ ⟨ho_dom, hoΛ⟩)
  have hb_not : b ∉ Prod.fst '' R := fun h => hbo (hconc₁.2.2.unique ⟨h, hb_Λ⟩ ⟨ho_dom, hoΛ⟩)
  obtain ⟨R₁, ⟨hR₁, hR₁_dom, hR₁_rng, hoR₁, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc₁ ⟨ho_dom, hoΛ⟩ ha_dom ha_not hb_Λ hb_not
  obtain ⟨R₂, hR₂, hoR₂, _, _, hEq⟩ :=
    exists_lineShear_comp_eq hAffSp hDes hR hR₁ hoR hoR₁ hR₁_dom (hR₁_rng.symm ▸ hΛ_rng)
  exact ⟨R₁, R₂, hR₁, hR₂, hoR₁, hoR₂, hEq⟩

/-- **Lemma 15.3.4.** The composition of three line shears around a point `o` of a Desarguesian
affine space `X` is equal to the composition of two line shears around `o`. -/
lemma comp_three_lineShears_eq_comp_two (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {P₁ P₂ P₃ : Set (X × X)} {o : X}
    (hP₁ : IsLineShear P₁) (hP₂ : IsLineShear P₂) (hP₃ : IsLineShear P₃)
    (ho₁ : (o, o) ∈ P₁) (ho₂ : (o, o) ∈ P₂) (ho₃ : (o, o) ∈ P₃) :
    ∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ (o, o) ∈ R₁ ∧ (o, o) ∈ R₂ ∧
      relComp P₃ (relComp P₂ P₁) = relComp R₂ R₁ := by
  by_cases hmid₁ : Prod.snd '' P₁ = Prod.fst '' P₂
  · by_cases hmid₂ : Prod.snd '' P₂ = Prod.fst '' P₃
    · -- Both adjacent domains and ranges match
      by_cases hne₁₂ : Prod.fst '' P₁ ≠ Prod.snd '' P₂
      · have hR : IsLineShear (relComp P₂ P₁) :=
          (isDesarguesian_iff_comp_lineShear hAffSp).mp hDes P₁ P₂ hP₁ hP₂ hmid₁ hne₁₂
            ⟨o, ⟨⟨(o, o), ho₁, rfl⟩, ⟨(o, o), ho₁, rfl⟩⟩, ⟨(o, o), ho₂, rfl⟩⟩
        exact ⟨relComp P₂ P₁, P₃, hR, hP₃, ⟨o, ho₁, ho₂⟩, ho₃, rfl⟩
      · by_cases hne₂₃ : Prod.fst '' P₂ ≠ Prod.snd '' P₃
        · have hR' : IsLineShear (relComp P₃ P₂) :=
            (isDesarguesian_iff_comp_lineShear hAffSp).mp hDes P₂ P₃ hP₂ hP₃ hmid₂ hne₂₃
              ⟨o, ⟨⟨(o, o), ho₂, rfl⟩, ⟨(o, o), ho₂, rfl⟩⟩, ⟨(o, o), ho₃, rfl⟩⟩
          exact ⟨P₁, relComp P₃ P₂, hP₁, hR', ho₁, ⟨o, ho₂, ho₃⟩, (relComp_assoc P₃ P₂ P₁).symm⟩
        · push Not at hne₁₂ hne₂₃
          -- L = dom[P₁] = rng[P₂] = dom[P₃] and Λ = rng[P₁] = dom[P₂] = rng[P₃]
          obtain ⟨R, R', hR, hR', hoR, hoR', hP₁_eq⟩ :=
            isLineShear_eq_comp_two_shears hAffSp hDes hP₁ ho₁
          have hP₁_dom : Prod.fst '' P₁ = Prod.fst '' R := by
            have hsub : Prod.fst '' P₁ ⊆ Prod.fst '' R := by
              rw [hP₁_eq]; rintro x ⟨⟨x₀, z⟩, ⟨y, hxy, _⟩, rfl⟩; exact ⟨(x₀, y), hxy, rfl⟩
            exact isKRanked_two _ _ (isFlat_of_isLine hP₁.1.2.1) (isFlat_of_isLine hR.1.2.1) hsub
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hP₁.1.2.1).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hR.1.2.1).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hP₁.1.2.1).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hP₁.1.2.1).2.le)
          have hR_mid : Prod.snd '' R = Prod.fst '' R' := by
            have hsub : Prod.snd '' R ⊆ Prod.fst '' R' := by
              rintro y ⟨⟨x, y₀⟩, hxy, rfl⟩
              have hx : x ∈ Prod.fst '' P₁ := hP₁_dom.symm ▸ ⟨(x, y₀), hxy, rfl⟩
              rw [hP₁_eq] at hx
              obtain ⟨⟨x₀, z⟩, ⟨y₁, hxy₁, hy₁z⟩, rfl⟩ := hx
              have : y₁ = y₀ := (hR.1.isPartialInj hAffSp).1 x₀ y₁ y₀ hxy₁ hxy
              exact ⟨(y₀, z), this ▸ hy₁z, rfl⟩
            exact isKRanked_two _ _ (isFlat_of_isLine hR.1.2.2) (isFlat_of_isLine hR'.1.2.1) hsub
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hR.1.2.2).2.trans
                ((isLine_iff_isFlat_and_rank_eq_two _).mp hR'.1.2.1).2.symm)
              (by rw [((isLine_iff_isFlat_and_rank_eq_two _).mp hR.1.2.2).2]; simp)
              (((isLine_iff_isFlat_and_rank_eq_two _).mp hR.1.2.2).2.le)
          have hR'_rng : Prod.snd '' R' = Prod.snd '' P₁ := by
            rw [hP₁_eq]; exact (relComp_dom_rng_of_eq hR_mid).2.symm
          have hR'_dom_ne_P₂_rng : Prod.fst '' R' ≠ Prod.snd '' P₂ := by
            rw [← hne₁₂, hP₁_dom, ← hR_mid]
            intro heq
            obtain ⟨x, hx, hxo⟩ := hR.1.2.1.exists_ne o
            exact hxo (hR.2.unique ⟨hx, heq ▸ hx⟩ ⟨⟨(o, o), hoR, rfl⟩, ⟨(o, o), hoR, rfl⟩⟩)
          have hP₂R' : IsLineShear (relComp P₂ R') :=
            (isDesarguesian_iff_comp_lineShear hAffSp).mp hDes R' P₂ hR' hP₂
              (hR'_rng.trans hmid₁) hR'_dom_ne_P₂_rng
              ⟨o, ⟨⟨(o, o), hoR', rfl⟩, ⟨(o, o), hoR', rfl⟩⟩, ⟨(o, o), ho₂, rfl⟩⟩
          have hP₂R'_hdr := relComp_dom_rng_of_eq (hR'_rng.trans hmid₁)
          have hP₂R'_dom_ne_P₃_rng : Prod.fst '' relComp P₂ R' ≠ Prod.snd '' P₃ := by
            rw [hP₂R'_hdr.1, ← hne₂₃, ← hmid₁, ← hR'_rng]
            intro heq
            obtain ⟨x, hx, hxo⟩ := hR'.1.2.1.exists_ne o
            exact hxo (hR'.2.unique ⟨hx, heq ▸ hx⟩ ⟨⟨(o, o), hoR', rfl⟩, ⟨(o, o), hoR', rfl⟩⟩)
          have hP₃P₂R' : IsLineShear (relComp P₃ (relComp P₂ R')) :=
            (isDesarguesian_iff_comp_lineShear hAffSp).mp hDes (relComp P₂ R') P₃ hP₂R' hP₃
              (hP₂R'_hdr.2.trans hmid₂) hP₂R'_dom_ne_P₃_rng
              ⟨o, ⟨⟨(o, o), ⟨o, hoR', ho₂⟩, rfl⟩, ⟨(o, o), ⟨o, hoR', ho₂⟩, rfl⟩⟩,
                ⟨(o, o), ho₃, rfl⟩⟩
          refine ⟨R, relComp P₃ (relComp P₂ R'), hR, hP₃P₂R', hoR, ⟨o, ⟨o, hoR', ho₂⟩, ho₃⟩, ?_⟩
          rw [hP₁_eq, relComp_assoc, relComp_assoc]
    · -- rng[P₂] ≠ dom[P₃], so relComp P₃ (relComp P₂ P₁) = {(o, o)}
      have hsing : relComp P₃ (relComp P₂ P₁) = {(o, o)} := by
        ext ⟨x, z⟩
        simp only [Set.mem_singleton_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨w, ⟨y, hxy, hyw⟩, hwz⟩
          have hw_eq : w = o := by
            have hw2 : w ∈ Prod.snd '' P₂ := ⟨(y, w), hyw, rfl⟩
            have hw3 : w ∈ Prod.fst '' P₃ := ⟨(w, z), hwz, rfl⟩
            have hconc := Concurrent.of_inter_nonempty_ne hP₂.1.2.2 hP₃.1.2.1 hmid₂
              ⟨o, ⟨(o, o), ho₂, rfl⟩, ⟨(o, o), ho₃, rfl⟩⟩
            exact hconc.2.2.unique ⟨hw2, hw3⟩ ⟨⟨(o, o), ho₂, rfl⟩, ⟨(o, o), ho₃, rfl⟩⟩
          subst hw_eq
          have hy_eq : y = w := (hP₂.1.isPartialInj hAffSp).2 y w w hyw ho₂
          subst hy_eq
          exact ⟨(hP₁.1.isPartialInj hAffSp).2 x y y hxy ho₁,
            (hP₃.1.isPartialInj hAffSp).1 y z y hwz ho₃⟩
        · rintro ⟨rfl, rfl⟩; exact ⟨z, ⟨z, ho₁, ho₂⟩, ho₃⟩
      -- Express {(o, o)} as relComp R₂ R₁ with R₁, R₂ shears around o
      have hconc₁ : Concurrent (Prod.fst '' P₁) (Prod.snd '' P₁) :=
        ⟨hP₁.1.2.1, hP₁.1.2.2, hP₁.2⟩
      obtain ⟨Λ, hΛ, hoΛ, hΛ₁, hΛ₂⟩ :=
        exists_third_line_through hAffSp hconc₁ ⟨⟨(o, o), ho₁, rfl⟩, ⟨(o, o), ho₁, rfl⟩⟩
      have hconc₂ : Concurrent Λ (Prod.fst '' P₁) :=
        Concurrent.of_inter_nonempty_ne hΛ hP₁.1.2.1 hΛ₁ ⟨o, hoΛ, ⟨(o, o), ho₁, rfl⟩⟩
      obtain ⟨a, haΛ, hao⟩ := hΛ.exists_ne o
      obtain ⟨b, hb₁, hbo⟩ := hP₁.1.2.1.exists_ne o
      have ha_not : a ∉ Prod.fst '' P₁ := fun h =>
        hao (hconc₂.2.2.unique ⟨haΛ, h⟩ ⟨hoΛ, ⟨(o, o), ho₁, rfl⟩⟩)
      have hb_not : b ∉ Λ := fun h =>
        hbo (hconc₂.2.2.unique ⟨h, hb₁⟩ ⟨hoΛ, ⟨(o, o), ho₁, rfl⟩⟩)
      obtain ⟨R₂, ⟨hR₂, hR₂_dom, _, hoR₂, _⟩, _⟩ :=
        existsUnique_lineShear_of_concurrent hAffSp hconc₂ ⟨hoΛ, ⟨(o, o), ho₁, rfl⟩⟩
          haΛ ha_not hb₁ hb_not
      refine ⟨P₁, R₂, hP₁, hR₂, ho₁, hoR₂, ?_⟩
      rw [hsing]
      ext ⟨x, z⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨z, ho₁, hoR₂⟩
      · rintro ⟨y, hxy, hyz⟩
        have hy_eq : y = o := by
          have hconc := Concurrent.of_inter_nonempty_ne hP₁.1.2.2 hΛ hΛ₂.symm
            ⟨o, ⟨(o, o), ho₁, rfl⟩, hoΛ⟩
          exact hconc.2.2.unique ⟨⟨(x, y), hxy, rfl⟩, hR₂_dom ▸ ⟨(y, z), hyz, rfl⟩⟩
            ⟨⟨(o, o), ho₁, rfl⟩, hoΛ⟩
        rw [hy_eq] at hxy hyz
        exact ⟨(hP₁.1.isPartialInj hAffSp).2 x o o hxy ho₁,
          (hR₂.1.isPartialInj hAffSp).1 o z o hyz hoR₂⟩
  · -- rng[P₁] ≠ dom[P₂], so relComp P₃ (relComp P₂ P₁) = {(o, o)}
    have hsing : relComp P₃ (relComp P₂ P₁) = {(o, o)} := by
      ext ⟨x, z⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨w, ⟨y, hxy, hyw⟩, hwz⟩
        have hy_eq : y = o := by
          have hconc := Concurrent.of_inter_nonempty_ne hP₁.1.2.2 hP₂.1.2.1 hmid₁
            ⟨o, ⟨(o, o), ho₁, rfl⟩, ⟨(o, o), ho₂, rfl⟩⟩
          exact hconc.2.2.unique ⟨⟨(x, y), hxy, rfl⟩, ⟨(y, w), hyw, rfl⟩⟩
            ⟨⟨(o, o), ho₁, rfl⟩, ⟨(o, o), ho₂, rfl⟩⟩
        subst hy_eq
        have hw_eq : w = y := (hP₂.1.isPartialInj hAffSp).1 y w y hyw ho₂
        subst hw_eq
        exact ⟨(hP₁.1.isPartialInj hAffSp).2 x w w hxy ho₁,
          (hP₃.1.isPartialInj hAffSp).1 w z w hwz ho₃⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨z, ⟨z, ho₁, ho₂⟩, ho₃⟩
    have hconc₁ : Concurrent (Prod.fst '' P₁) (Prod.snd '' P₁) :=
      ⟨hP₁.1.2.1, hP₁.1.2.2, hP₁.2⟩
    obtain ⟨Λ, hΛ, hoΛ, hΛ₁, hΛ₂⟩ :=
      exists_third_line_through hAffSp hconc₁ ⟨⟨(o, o), ho₁, rfl⟩, ⟨(o, o), ho₁, rfl⟩⟩
    have hconc₂ : Concurrent Λ (Prod.fst '' P₁) :=
      Concurrent.of_inter_nonempty_ne hΛ hP₁.1.2.1 hΛ₁ ⟨o, hoΛ, ⟨(o, o), ho₁, rfl⟩⟩
    obtain ⟨a, haΛ, hao⟩ := hΛ.exists_ne o
    obtain ⟨b, hb₁, hbo⟩ := hP₁.1.2.1.exists_ne o
    have ha_not : a ∉ Prod.fst '' P₁ := fun h =>
      hao (hconc₂.2.2.unique ⟨haΛ, h⟩ ⟨hoΛ, ⟨(o, o), ho₁, rfl⟩⟩)
    have hb_not : b ∉ Λ := fun h =>
      hbo (hconc₂.2.2.unique ⟨h, hb₁⟩ ⟨hoΛ, ⟨(o, o), ho₁, rfl⟩⟩)
    obtain ⟨R₂, ⟨hR₂, hR₂_dom, _, hoR₂, _⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc₂ ⟨hoΛ, ⟨(o, o), ho₁, rfl⟩⟩
        haΛ ha_not hb₁ hb_not
    refine ⟨P₁, R₂, hP₁, hR₂, ho₁, hoR₂, ?_⟩
    rw [hsing]
    ext ⟨x, z⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨z, ho₁, hoR₂⟩
    · rintro ⟨y, hxy, hyz⟩
      have hy_eq : y = o := by
        have hconc := Concurrent.of_inter_nonempty_ne hP₁.1.2.2 hΛ hΛ₂.symm
          ⟨o, ⟨(o, o), ho₁, rfl⟩, hoΛ⟩
        exact hconc.2.2.unique ⟨⟨(x, y), hxy, rfl⟩, hR₂_dom ▸ ⟨(y, z), hyz, rfl⟩⟩
          ⟨⟨(o, o), ho₁, rfl⟩, hoΛ⟩
      subst hy_eq
      exact ⟨(hP₁.1.isPartialInj hAffSp).2 x y y hxy ho₁,
        (hR₂.1.isPartialInj hAffSp).1 y z y hyz hoR₂⟩

/-- **Corollary 15.3.5.** The composition of finitely many line shears around a point `o` in a
Desarguesian affine space `X` is equal to the composition of two line shears around `o`. -/
theorem foldr_lineShears_eq_comp_two (hAffSp : IsAffineSpace X) (hDes : IsDesarguesian X)
    {o : X} (l : List (Set (X × X))) (hl_ne : l ≠ [])
    (hl : ∀ R ∈ l, IsLineShear R ∧ (o, o) ∈ R) :
    ∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ (o, o) ∈ R₁ ∧ (o, o) ∈ R₂ ∧
      l.foldr relComp (idRel Set.univ) = relComp R₂ R₁ := by
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons R l' ih =>
    have hR := hl R List.mem_cons_self
    cases l' with
    | nil =>
      simp only [List.foldr_cons, List.foldr_nil, relComp_idRel_univ_right]
      exact isLineShear_eq_comp_two_shears hAffSp hDes hR.1 hR.2
    | cons R' l'' =>
      obtain ⟨S₁, S₂, hS₁, hS₂, hoS₁, hoS₂, hfold⟩ :=
        ih (List.cons_ne_nil R' l'') (fun Q hQ => hl Q (List.mem_cons_of_mem R hQ))
      rw [List.foldr_cons, hfold]
      exact comp_three_lineShears_eq_comp_two hAffSp hDes hS₁ hS₂ hR.1 hoS₁ hoS₂ hR.2

end Liner
