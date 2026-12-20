import LeanGeom.Liner.Desargues

/-!
# Exercises for Desarguesian Liners (Chapter 10)

* **Exercise 10.2.4:** Attaching a point `none` to any non-Desarguesian projective plane `P`
  yields a non-Desarguesian projective liner `Option P` of rank `4`.
-/

namespace Liner

open scoped Cardinal

universe u

/-- Collinearity relation on `Option P` obtained by attaching a point `none` with 2-point lines
`{none, some x}` to a liner `P`. -/
def attachPointL {P : Type u} [Liner P] (x y z : Option P) : Prop :=
  y = x ∨ y = z ∨ ∃ a b c : P, x = some a ∧ y = some b ∧ z = some c ∧ L a b c

/-- The liner obtained by attaching a point `none` to `P` (Exercise 10.2.4). -/
@[instance_reducible]
def attachPointLiner (P : Type u) [Liner P] : Liner (Option P) where
  L := attachPointL
  identity := by
    rintro x y (rfl | rfl | ⟨a, b, c, hx, hy, hz, h⟩)
    · rfl
    · rfl
    · subst hx hy
      have hac : a = c := Option.some.inj hz
      subst hac
      exact congrArg some (Liner.identity h)
  refl x y := ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
  exchange := by
    intro a b x y h1 h2 hxy
    rcases h1 with rfl | rfl | ⟨a₀, x₀, b₀, rfl, rfl, rfl, h1⟩
    · rcases h2 with rfl | rfl | ⟨a₁, y₀, b₁, ha, rfl, hb, h2⟩
      · exact absurd rfl hxy
      · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
      · cases ha; cases hb
        have hay : a₁ ≠ y₀ := fun h => hxy (congrArg some h)
        exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨a₁, b₁, y₀, rfl, rfl, rfl,
          (Liner.exchange (refl_left a₁ b₁) h2 hay).2⟩)⟩
    · rcases h2 with rfl | rfl | ⟨a₁, y₀, b₁, ha, rfl, hb, h2⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact absurd rfl hxy
      · cases ha; cases hb
        have hby : b₁ ≠ y₀ := fun h => hxy (congrArg some h)
        exact ⟨Or.inr (Or.inr ⟨b₁, a₁, y₀, rfl, rfl, rfl,
          (Liner.exchange (refl_right a₁ b₁) h2 hby).1⟩), Or.inl rfl⟩
    · rcases h2 with rfl | rfl | ⟨a₁, y₀, b₁, ha, rfl, hb, h2⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨x₀, b₀, a₀, rfl, rfl, rfl,
          (Liner.exchange h1 (refl_left a₀ b₀) (fun h => hxy (congrArg some h))).2⟩)⟩
      · exact ⟨Or.inr (Or.inr ⟨x₀, a₀, b₀, rfl, rfl, rfl,
          (Liner.exchange h1 (refl_right a₀ b₀) (fun h => hxy (congrArg some h))).1⟩),
          Or.inr (Or.inl rfl)⟩
      · cases ha; cases hb
        have hx₀y₀ : x₀ ≠ y₀ := fun h => hxy (congrArg some h)
        have ⟨e1, e2⟩ := Liner.exchange h1 h2 hx₀y₀
        exact ⟨Or.inr (Or.inr ⟨x₀, a₀, y₀, rfl, rfl, rfl, e1⟩),
               Or.inr (Or.inr ⟨x₀, b₀, y₀, rfl, rfl, rfl, e2⟩)⟩

private lemma attachPoint_line_none {P : Type u} [Liner P] (x : Option P) :
    letI := attachPointLiner P
    line (none : Option P) x = {none, x} := by
  let := attachPointLiner P
  ext y
  simp only [line, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl | ⟨_, _, _, h, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases h
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma attachPoint_line_some {P : Type u} [Liner P] (a b : P) :
    letI := attachPointLiner P
    line (some a) (some b) = some '' line a b := by
  let := attachPointLiner P
  ext y
  simp only [line, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro (rfl | rfl | ⟨a', b', c', ha, rfl, hb, h⟩)
    · exact ⟨a, refl_left a b, rfl⟩
    · exact ⟨b, refl_right a b, rfl⟩
    · cases ha; cases hb; exact ⟨b', h, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact Or.inr (Or.inr ⟨a, c, b, rfl, rfl, rfl, hc⟩)

/-- **Exercise 10.2.4.** Attaching a point `none` to any non-Desarguesian projective plane `P`
produces a non-Desarguesian projective liner of rank `4`. -/
theorem exercise_10_2_4 {P : Type u} [Liner P]
    (hProj : IsProjective P) (hPlane : IsPlaneLiner P) (hNotDes : ¬ IsDesarguesian P) :
    letI := attachPointLiner P
    IsProjective (Option P) ∧ rank (Set.univ : Set (Option P)) = 4 ∧
      ¬ IsDesarguesian (Option P) := by
  let := attachPointLiner P
  have hProjOpt : IsProjective (Option P) := by
    intro o x y p hp v ⟨hv, hvp⟩
    have hvp : v ≠ p := fun h => hvp h
    rcases o with _ | o
    · rw [attachPoint_line_none] at hv
      rcases hv with rfl | rfl
      · exact ⟨none, pair_subset_line none p (by simp), pair_subset_line none x (by simp)⟩
      · have hEq : line v p = line x v := by
          rw [line_comm x v]
          exact line_eq_of_mem (pair_subset_line v x (by simp)) (line_comm x v ▸ hp) hvp
        exact ⟨x, hEq ▸ pair_subset_line x v (by simp), pair_subset_line none x (by simp)⟩
    · rcases x with _ | x
      · rw [attachPoint_line_none] at hp
        rcases hp with rfl | rfl
        · exact ⟨none, pair_subset_line v none (by simp), pair_subset_line (some o) none (by simp)⟩
        · have hEq : line v p = line (some o) p :=
            line_eq_of_mem hv (pair_subset_line (some o) p (by simp)) hvp
          exact ⟨some o, hEq ▸ pair_subset_line (some o) p (by simp),
            pair_subset_line (some o) none (by simp)⟩
      · rcases y with _ | y
        · rw [line_comm, attachPoint_line_none] at hp hv
          rcases hp with rfl | rfl
          · rcases hv with rfl | rfl
            · exact absurd rfl hvp
            · exact ⟨some o, pair_subset_line (some o) none (by simp),
                pair_subset_line (some o) (some x) (by simp)⟩
          · exact ⟨some x, pair_subset_line v (some x) (by simp),
              pair_subset_line (some o) (some x) (by simp)⟩
        · rw [attachPoint_line_some] at hp hv
          rcases hp with ⟨p₀, hp₀, rfl⟩
          rcases hv with ⟨v₀, hv₀, rfl⟩
          obtain ⟨w₀, hw₁, hw₂⟩ := hProj o x y p₀ hp₀ v₀ ⟨hv₀, fun h => hvp (congrArg some h)⟩
          exact ⟨some w₀, by rw [attachPoint_line_some]; exact ⟨w₀, hw₁, rfl⟩,
            by rw [attachPoint_line_some]; exact ⟨w₀, hw₂, rfl⟩⟩
  have hFlatSome : IsFlat (Set.range (some : P → Option P)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ z hz
    rw [attachPoint_line_some] at hz
    rcases hz with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  let e : LinerEquiv P (Set.range (some : P → Option P)) :=
    { toEquiv := Equiv.ofInjective some (Option.some_injective P)
      map_L_iff := by
        intro a b c
        constructor
        · rintro (h | h | ⟨a', b', c', ha, hb, hc, hL⟩)
          · have : b = a := Option.some.inj h; subst this; exact refl_left _ _
          · have : b = c := Option.some.inj h; subst this; exact refl_right _ _
          · have := Option.some.inj ha.symm; subst this
            have := Option.some.inj hb.symm; subst this
            have := Option.some.inj hc.symm; subst this
            exact hL
        · intro h; exact Or.inr (Or.inr ⟨a, b, c, rfl, rfl, rfl, h⟩) }
  have ⟨hRankOpt, hExOpt⟩ := isRanked_and_hasExchange_of_isProjective hProjOpt
  have hrkSome : rank (Set.range (some : P → Option P)) = 3 := by
    have huniv : (Set.univ : Set (Set.range (some : P → Option P))) = e '' Set.univ := by
      ext y; simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]; exact e.surjective y
    have h1 : rank (Set.univ : Set (Set.range (some : P → Option P))) = 3 := by
      rw [huniv, e.rank_image]; exact hPlane
    rw [← h1]
    exact (rank_univ_subliner_of_isFlat hFlatSome (hasKExchange_of_hasExchange hExOpt _)).symm
  have hrk4 : rank (Set.univ : Set (Option P)) = 4 := by
    rw [rank_eq_add_relRank (flatHull_mono (Set.subset_univ _))
      (hasKExchange_of_hasExchange hExOpt _), hrkSome]
    have hrel1 : relRank (Set.range (some : P → Option P)) Set.univ = 1 := by
      apply le_antisymm
      · have hcov : (Set.univ : Set (Option P)) ⊆
            flatHull (Set.range (some : P → Option P) ∪ {none}) := by
          intro x _; cases x with
          | none => exact subset_flatHull _ (Or.inr rfl)
          | some a => exact subset_flatHull _ (Or.inl ⟨a, rfl⟩)
        exact (relRank_le_mk_of_subset hcov).trans (Cardinal.mk_singleton none).le
      · by_contra hlt1; push Not at hlt1
        have h0 : relRank (Set.range (some : P → Option P)) Set.univ = 0 :=
          le_antisymm (by simpa using cardinal_le_nat_of_lt_succ (k := 0) (by simpa using hlt1))
            zero_le
        obtain ⟨C, hcov, hC0⟩ := exists_set_mk_eq_relRank (Set.range (some : P → Option P)) Set.univ
        rw [h0] at hC0
        have hCemp : C = ∅ := Cardinal.mk_eq_zero_iff.mp hC0 |> fun h =>
          Set.eq_empty_iff_forall_notMem.mpr fun u hu => h.elim ⟨u, hu⟩
        rw [hCemp, Set.union_empty, flatHull_eq_self hFlatSome] at hcov
        rcases hcov (Set.mem_univ none) with ⟨_, hc⟩; cases hc
    rw [hrel1]; norm_num
  have hNotDesOpt : ¬ IsDesarguesian (Option P) := by
    intro hDesOpt
    have hDesS : IsDesarguesian ((Set.univ \ ({none} : Set (Option P)) : Set (Option P))) :=
      isDesarguesian_sdiff_of_isProjective hProjOpt hDesOpt (isFlat_singleton none)
    have hss : (Set.univ \ ({none} : Set (Option P)) : Set (Option P)) =
        Set.range (some : P → Option P) := by
      ext x; cases x <;> simp
    rw [hss] at hDesS
    exact hNotDes (e.isDesarguesian_iff.mpr hDesS)
  exact ⟨hProjOpt, hrk4, hNotDesOpt⟩

end Liner
