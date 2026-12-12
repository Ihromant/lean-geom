import Mathlib.Data.Sym.Sym2
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Parallelity.Boolean
import LeanGeom.Liner.Modularity.Modular

open Set Cardinal

/-!
# Exercise 7.4.7: A 6-Point Proclus Plane with a 2-Point Spreading Line

This file constructs the punctured Fano plane on `Fin 6` and proves that it is a
Proclus plane of cardinality `6` containing a spreading line `{0, 1}` of cardinality `2`.
-/

namespace Liner.Exercise747

open scoped Cardinal

/-- The 4 triples (3-point lines) of the punctured Fano plane on `Fin 6`. -/
def isTriple (a b c : Fin 6) : Bool :=
  let s : Fin 6 → Bool := fun x => x == a || x == b || x == c
  (s 0 && s 2 && s 4 && !s 1 && !s 3 && !s 5) ||
  (s 0 && s 3 && s 5 && !s 1 && !s 2 && !s 4) ||
  (s 1 && s 2 && s 5 && !s 0 && !s 3 && !s 4) ||
  (s 1 && s 3 && s 4 && !s 0 && !s 2 && !s 5)

/-- Decidable line relation on `Fin 6`: `y ∈ {x, z}`, or `x, y, z` are the 3 distinct points
of one of the four 3-point lines. -/
def ex747L (x y z : Fin 6) : Bool :=
  y == x || y == z || (x != z && isTriple x y z)

/-- The punctured Fano plane as a `Liner` on `Fin 6`. -/
instance ex747Liner : Liner (Fin 6) where
  L x y z := ex747L x y z = true
  identity := by decide
  refl := by decide
  exchange := by decide

/-- Helper: every line in `Fin 6` is either one of the 3 pairs `{0,1}, {2,3}, {4,5}`
or one of the 4 triples `{0,2,4}, {0,3,5}, {1,2,5}, {1,3,4}`. -/
private lemma line_mem_iff (x y z : Fin 6) : z ∈ line x y ↔ ex747L x z y = true := Iff.rfl

/-- Any line `L` and external point `x ∉ L` span all of `Fin 6`. -/
lemma flatHull_insert_line_eq_univ {L : Set (Fin 6)} (hL : IsLine L) {x : Fin 6} (hx : x ∉ L) :
    flatHull (insert x L) = Set.univ := by
  obtain ⟨a, b, hab, rfl⟩ := hL
  refine Set.eq_univ_iff_forall.mpr fun w => ?_
  -- Check by finite decidability that `w` is reached in at most 2 line steps from `{a, b, x}`.
  have hreach : ∀ a b x w : Fin 6, a ≠ b → ex747L a x b = false →
      ∃ p q : Fin 6,
        (ex747L a p b = true ∨ ex747L a p x = true ∨ ex747L b p x = true) ∧
        (ex747L a q b = true ∨ ex747L a q x = true ∨ ex747L b q x = true) ∧
        ex747L p w q = true := by decide
  have hx' : ex747L a x b = false := Bool.eq_false_iff.mpr hx
  obtain ⟨p, q, hp, hq, hw⟩ := hreach a b x w hab hx'
  have hF : IsFlat (flatHull (insert x (line a b))) := isFlat_flatHull _
  have haF : a ∈ flatHull (insert x (line a b)) :=
    subset_flatHull _ (Set.mem_insert_of_mem x (refl_left a b))
  have hbF : b ∈ flatHull (insert x (line a b)) :=
    subset_flatHull _ (Set.mem_insert_of_mem x (refl_right a b))
  have hxF : x ∈ flatHull (insert x (line a b)) :=
    subset_flatHull _ (Set.mem_insert x _)
  have hpF : p ∈ flatHull (insert x (line a b)) := by
    rcases hp with h | h | h
    · exact hF a haF b hbF h
    · exact hF a haF x hxF h
    · exact hF b hbF x hxF h
  have hqF : q ∈ flatHull (insert x (line a b)) := by
    rcases hq with h | h | h
    · exact hF a haF b hbF h
    · exact hF a haF x hxF h
    · exact hF b hbF x hxF h
  exact hF p hpF q hqF hw

/-- `Set.univ : Set (Fin 6)` is a plane (rank 3). -/
theorem isPlane_univ_ex747 : IsPlane (Set.univ : Set (Fin 6)) := by
  refine ⟨isFlat_univ, le_antisymm ?_ ?_⟩
  · have hL : IsLine (line (0 : Fin 6) 1) := ⟨0, 1, by decide, rfl⟩
    have h2 : (2 : Fin 6) ∉ line (0 : Fin 6) 1 := by
      change ex747L 0 2 1 ≠ true; decide
    have huniv : flatHull ({(0 : Fin 6), 1, 2} : Set (Fin 6)) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun w => ?_
      have hsub : insert (2 : Fin 6) (line (0 : Fin 6) 1) ⊆ flatHull ({0, 1, 2} : Set (Fin 6)) := by
        rintro z (rfl | hz)
        · exact subset_flatHull _ (Or.inr (Or.inr rfl))
        · exact (isFlat_flatHull _) 0 (subset_flatHull _ (Or.inl rfl))
            1 (subset_flatHull _ (Or.inr (Or.inl rfl))) hz
      exact flatHull_minimal (isFlat_flatHull _) hsub
        (flatHull_insert_line_eq_univ hL h2 ▸ Set.mem_univ w)
    rw [← huniv, rank_flatHull]
    exact (rank_le_mk _).trans (mk_triple_le_three (0 : Fin 6) 1 2)
  · by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hSmk⟩ := exists_set_mk_eq_rank (Set.univ : Set (Fin 6))
    rw [← hSmk] at hlt
    by_cases h2 : #S < 2
    · have hsub : S.Subsingleton :=
        Cardinal.mk_le_one_iff_set_subsingleton.mp <| by
          simpa only [Nat.cast_one] using
            cardinal_le_nat_of_lt_succ (k := 1) (by norm_num; exact h2)
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [flatHull_empty] at hS; exact hS (Set.mem_univ (0 : Fin 6))
      · have hSing : S = {x} := Set.ext fun u => ⟨fun hu => hsub hu hx, fun hu => hu ▸ hx⟩
        rw [hSing, flatHull_singleton] at hS
        have h01 : (0 : Fin 6) = 1 :=
          (hS (Set.mem_univ 0)).trans (hS (Set.mem_univ 1)).symm
        exact absurd h01 (by decide)
    · push Not at h2
      obtain ⟨x, y, hxy, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three h2 hlt
      rw [flatHull_pair] at hS
      have hnot_all : ∀ x y : Fin 6, ∃ z : Fin 6, ex747L x z y = false := by decide
      obtain ⟨z, hz⟩ := hnot_all x y
      exact Bool.eq_false_iff.mp hz (hS (Set.mem_univ z))

/-- `Fin 6` is a Proclus liner. -/
theorem isProclus_ex747 : IsProclus (Fin 6) := by
  intro P L _ hL _ x _ M₁ hM₁ M₂ hM₂
  obtain ⟨a, b, hab, rfl⟩ := hL
  obtain ⟨y₁, hy₁M₁, hy₁x⟩ := hM₁.1.exists_ne x
  obtain ⟨y₂, hy₂M₂, hy₂x⟩ := hM₂.1.exists_ne x
  have hM₁_eq : line x y₁ = M₁ := hM₁.1.line_eq hM₁.2.1 hy₁M₁ hy₁x.symm
  have hM₂_eq : line x y₂ = M₂ := hM₂.1.line_eq hM₂.2.1 hy₂M₂ hy₂x.symm
  have huniq : ∀ a b x y₁ y₂ : Fin 6,
      a ≠ b → x ≠ y₁ → x ≠ y₂ →
      (∀ z : Fin 6, ex747L x z y₁ = true → ex747L a z b = false) →
      (∀ z : Fin 6, ex747L x z y₂ = true → ex747L a z b = false) →
      ∀ z : Fin 6, ex747L x z y₁ = ex747L x z y₂ := by decide
  have hdisj₁ : ∀ z : Fin 6, ex747L x z y₁ = true → ex747L a z b = false := fun z hz =>
    Bool.eq_false_iff.mpr (hM₁.2.2 (hM₁_eq ▸ hz)).2
  have hdisj₂ : ∀ z : Fin 6, ex747L x z y₂ = true → ex747L a z b = false := fun z hz =>
    Bool.eq_false_iff.mpr (hM₂.2.2 (hM₂_eq ▸ hz)).2
  rw [← hM₁_eq, ← hM₂_eq]
  ext z
  change ex747L x z y₁ = true ↔ ex747L x z y₂ = true
  rw [huniq a b x y₁ y₂ hab hy₁x.symm hy₂x.symm hdisj₁ hdisj₂ z]

/-- The distinguished 2-point line `L₀ = {0, 1}` in `Fin 6`. -/
def L₀ : Set (Fin 6) := line (0 : Fin 6) 1

lemma isLine_L₀ : IsLine L₀ := ⟨0, 1, by decide, rfl⟩

lemma mk_L₀ : #L₀ = 2 := by
  have hEq : L₀ = {(0 : Fin 6), 1} := by
    ext z; change ex747L 0 z 1 = true ↔ z = 0 ∨ z = 1; revert z; decide
  rw [hEq, Cardinal.mk_insert (by decide), Cardinal.mk_singleton]
  norm_num

/-- Two lines in `Fin 6` are parallel iff they are equal or disjoint. -/
private lemma isParallel_iff_eq_or_disjoint {A B : Set (Fin 6)} (hA : IsLine A) (hB : IsLine B) :
    IsParallel A B ↔ A = B ∨ Disjoint A B := by
  constructor
  · intro hpar
    by_cases hne : (A ∩ B).Nonempty
    · exact Or.inl ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA)
        (isFlat_of_isLine hB) hne).mp hpar)
    · exact Or.inr (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))
  · rintro (rfl | hdisj)
    · exact isParallel_refl A
    · refine ⟨fun x hxA => ?_, fun y hyB => ?_⟩
      · rw [flatHull_insert_line_eq_univ hB (Set.disjoint_left.mp hdisj hxA)]
        exact Set.subset_univ _
      · rw [flatHull_insert_line_eq_univ hA (Set.disjoint_right.mp hdisj hyB)]
        exact Set.subset_univ _

/-- `L₀ = {0, 1}` is a spreading line in `Fin 6`. -/
theorem isSpreadingLine_L₀ : IsSpreadingLine L₀ := by
  set L₁ : Set (Fin 6) := line (2 : Fin 6) 3
  set L₂ : Set (Fin 6) := line (4 : Fin 6) 5
  have hL₁ : IsLine L₁ := ⟨2, 3, by decide, rfl⟩
  have hL₂ : IsLine L₂ := ⟨4, 5, by decide, rfl⟩
  have hdisj01 : Disjoint L₀ L₁ := Set.disjoint_left.mpr fun z => by
    change ex747L 0 z 1 = true → ex747L 2 z 3 ≠ true; revert z; decide
  have hdisj02 : Disjoint L₀ L₂ := Set.disjoint_left.mpr fun z => by
    change ex747L 0 z 1 = true → ex747L 4 z 5 ≠ true; revert z; decide
  have hdisj12 : Disjoint L₁ L₂ := Set.disjoint_left.mpr fun z => by
    change ex747L 2 z 3 = true → ex747L 4 z 5 ≠ true; revert z; decide
  have hpc : ∀ A : Set (Fin 6), A ∈ parallelClass L₀ ↔ A = L₀ ∨ A = L₁ ∨ A = L₂ := by
    intro A
    constructor
    · rintro ⟨hA, hpar⟩
      rcases (isParallel_iff_eq_or_disjoint hA isLine_L₀).mp hpar with rfl | hdisj
      · exact Or.inl rfl
      · obtain ⟨u, v, huv, rfl⟩ := hA
        have hcase : ∀ u v : Fin 6, u ≠ v →
            (∀ z : Fin 6, ex747L u z v = true → ex747L 0 z 1 = false) →
            (∀ z : Fin 6, ex747L u z v = ex747L 2 z 3) ∨
            (∀ z : Fin 6, ex747L u z v = ex747L 4 z 5) := by decide
        have hd : ∀ z : Fin 6, ex747L u z v = true → ex747L 0 z 1 = false := fun z hz =>
          Bool.eq_false_iff.mpr (Set.disjoint_left.mp hdisj hz)
        rcases hcase u v huv hd with h | h
        · exact Or.inr (Or.inl (Set.ext fun z => by
            change ex747L u z v = true ↔ ex747L 2 z 3 = true; rw [h z]))
        · exact Or.inr (Or.inr (Set.ext fun z => by
            change ex747L u z v = true ↔ ex747L 4 z 5 = true; rw [h z]))
    · rintro (rfl | rfl | rfl)
      · exact ⟨isLine_L₀, isParallel_refl L₀⟩
      · exact ⟨hL₁, (isParallel_iff_eq_or_disjoint hL₁ isLine_L₀).mpr (Or.inr hdisj01.symm)⟩
      · exact ⟨hL₂, (isParallel_iff_eq_or_disjoint hL₂ isLine_L₀).mpr (Or.inr hdisj02.symm)⟩
  refine ⟨isLine_L₀, ⟨fun _ h => h.1, fun x => ?_⟩, fun Λ hΛ => ?_⟩
  · have hcov : ∃ A ∈ parallelClass L₀, x ∈ A := by
      match x with
      | 0 => exact ⟨L₀, (hpc L₀).mpr (Or.inl rfl), refl_left (0 : Fin 6) 1⟩
      | 1 => exact ⟨L₀, (hpc L₀).mpr (Or.inl rfl), refl_right (0 : Fin 6) 1⟩
      | 2 => exact ⟨L₁, (hpc L₁).mpr (Or.inr (Or.inl rfl)), refl_left (2 : Fin 6) 3⟩
      | 3 => exact ⟨L₁, (hpc L₁).mpr (Or.inr (Or.inl rfl)), refl_right (2 : Fin 6) 3⟩
      | 4 => exact ⟨L₂, (hpc L₂).mpr (Or.inr (Or.inr rfl)), refl_left (4 : Fin 6) 5⟩
      | 5 => exact ⟨L₂, (hpc L₂).mpr (Or.inr (Or.inr rfl)), refl_right (4 : Fin 6) 5⟩
    obtain ⟨A, hA_pc, hxA⟩ := hcov
    refine ⟨A, ⟨hA_pc, hxA⟩, fun B ⟨hB_pc, hxB⟩ => ?_⟩
    rcases (hpc A).mp hA_pc with rfl | rfl | rfl <;>
    rcases (hpc B).mp hB_pc with rfl | rfl | rfl
    · rfl
    · exact absurd hxA (Set.disjoint_right.mp hdisj01 hxB)
    · exact absurd hxA (Set.disjoint_right.mp hdisj02 hxB)
    · exact absurd hxB (Set.disjoint_right.mp hdisj01 hxA)
    · rfl
    · exact absurd hxA (Set.disjoint_right.mp hdisj12 hxB)
    · exact absurd hxB (Set.disjoint_right.mp hdisj02 hxA)
    · exact absurd hxB (Set.disjoint_right.mp hdisj12 hxA)
    · rfl
  · ext M
    rw [hpc M]
    have hpar_symm : ∀ A B : Set (Fin 6), A ∈ parallelClass L₀ → B ∈ parallelClass L₀ →
        IsParallel A B := by
      intro A B hA hB
      rcases (hpc A).mp hA with rfl | rfl | rfl <;>
      rcases (hpc B).mp hB with rfl | rfl | rfl
      · exact isParallel_refl _
      · exact (isParallel_iff_eq_or_disjoint isLine_L₀ hL₁).mpr (Or.inr hdisj01)
      · exact (isParallel_iff_eq_or_disjoint isLine_L₀ hL₂).mpr (Or.inr hdisj02)
      · exact (isParallel_iff_eq_or_disjoint hL₁ isLine_L₀).mpr (Or.inr hdisj01.symm)
      · exact isParallel_refl _
      · exact (isParallel_iff_eq_or_disjoint hL₁ hL₂).mpr (Or.inr hdisj12)
      · exact (isParallel_iff_eq_or_disjoint hL₂ isLine_L₀).mpr (Or.inr hdisj02.symm)
      · exact (isParallel_iff_eq_or_disjoint hL₂ hL₁).mpr (Or.inr hdisj12.symm)
      · exact isParallel_refl _
    constructor
    · intro hM
      have hM_pc : M ∈ parallelClass L₀ := (hpc M).mpr hM
      exact ⟨hM_pc.1, hpar_symm M Λ hM_pc hΛ⟩
    · rintro ⟨hM, hpar⟩
      rcases (isParallel_iff_eq_or_disjoint hM hΛ.1).mp hpar with rfl | hdisj
      · exact (hpc M).mp hΛ
      · obtain ⟨u, v, huv, rfl⟩ := hM
        rcases (hpc Λ).mp hΛ with rfl | rfl | rfl
        · exact (hpc (line u v)).mp ⟨⟨u, v, huv, rfl⟩,
            (isParallel_iff_eq_or_disjoint ⟨u, v, huv, rfl⟩ isLine_L₀).mpr (Or.inr hdisj)⟩
        · have hcase : ∀ u v : Fin 6, u ≠ v →
              (∀ z : Fin 6, ex747L u z v = true → ex747L 2 z 3 = false) →
              (∀ z : Fin 6, ex747L u z v = ex747L 0 z 1) ∨
              (∀ z : Fin 6, ex747L u z v = ex747L 4 z 5) := by decide
          have hd : ∀ z : Fin 6, ex747L u z v = true → ex747L 2 z 3 = false := fun z hz =>
            Bool.eq_false_iff.mpr (Set.disjoint_left.mp hdisj hz)
          rcases hcase u v huv hd with h | h
          · exact Or.inl (Set.ext fun z => by
              change ex747L u z v = true ↔ ex747L 0 z 1 = true; rw [h z])
          · exact Or.inr (Or.inr (Set.ext fun z => by
              change ex747L u z v = true ↔ ex747L 4 z 5 = true; rw [h z]))
        · have hcase : ∀ u v : Fin 6, u ≠ v →
              (∀ z : Fin 6, ex747L u z v = true → ex747L 4 z 5 = false) →
              (∀ z : Fin 6, ex747L u z v = ex747L 0 z 1) ∨
              (∀ z : Fin 6, ex747L u z v = ex747L 2 z 3) := by decide
          have hd : ∀ z : Fin 6, ex747L u z v = true → ex747L 4 z 5 = false := fun z hz =>
            Bool.eq_false_iff.mpr (Set.disjoint_left.mp hdisj hz)
          rcases hcase u v huv hd with h | h
          · exact Or.inl (Set.ext fun z => by
              change ex747L u z v = true ↔ ex747L 0 z 1 = true; rw [h z])
          · exact Or.inr (Or.inl (Set.ext fun z => by
              change ex747L u z v = true ↔ ex747L 2 z 3 = true; rw [h z]))

/-- **Exercise 7.4.7.** There exists a Proclus plane `X` of cardinality `6` containing
a spreading line `L` of cardinality `2`. -/
theorem exercise_7_4_7 :
    ∃ (X : Type) (_ : Liner X),
      IsProclus X ∧ IsPlane (Set.univ : Set X) ∧ #X = 6 ∧
      ∃ L : Set X, IsSpreadingLine L ∧ #L = 2 :=
  ⟨Fin 6, ex747Liner, isProclus_ex747, isPlane_univ_ex747,
    by simp, L₀, isSpreadingLine_L₀, mk_L₀⟩

end Liner.Exercise747

/-!
# Exercise 7.7.2: Complete Properties of Liners

This file proves that the following liner properties are complete (`IsCompleteProperty`):
- completely regular (`IsCompletelyRegular`)
- regular (`IsRegular`)
- proregular (`IsProregular`)
- weakly regular (`IsWeaklyRegular`)
- weakly modular (`IsWeaklyModular`)
- ranked (`IsRanked`)
- Proclus (`IsProclus`)
- para-Playfair (`IsParaPlayfair`)
- proaffine (`IsProaffine`)
-/

universe u

namespace Liner.Exercise772

/-- Every strongly regular liner is regular. -/
private lemma isRegular_of_isStronglyRegular {Y : Type u} [Liner Y]
    (hSR : IsStronglyRegular Y) : IsRegular Y := by
  intro A hA o hoA b hbA
  refine Set.Subset.antisymm ?_ (lineUnion_line_subset_flatHull_insert hoA)
  rw [hSR A hA ⟨o, hoA⟩ b hbA]
  intro z hz
  obtain ⟨a, haA, _, rfl, hzab⟩ := mem_lineUnion.mp hz
  exact mem_lineUnion.mpr ⟨a, haA, _, refl_right o _, hzab⟩

/-- Every projective liner is para-Playfair (vacuously: no two coplanar lines are disjoint). -/
private lemma isParaPlayfair_of_isProjective {Y : Type u} [Liner Y]
    (hProj : IsProjective Y) : IsParaPlayfair Y := by
  intro P L L' hP hL hL' hLP hL'P hdisj _ _
  obtain ⟨p, hpL, hpL'⟩ := hProj.inter_nonempty_of_subset_plane hP hL hL' hLP hL'P
  exact absurd hpL' (Set.disjoint_left.mp hdisj hpL)

/-- Every projective liner is bi-Bolyai (vacuously: no line concurrent with another is Bolyai). -/
private lemma isBiBolyai_of_isProjective {Y : Type u} [Liner Y]
    (hProj : IsProjective Y) : IsBiBolyai Y := by
  intro L Λ hconc hLB _ _ _ _
  obtain ⟨o, ⟨hoL, hoΛ⟩, _⟩ := hconc.2.2
  obtain ⟨x, hxΛ, hxo⟩ := hconc.2.1.exists_ne o
  have hxL : x ∉ L := fun hx =>
    hconc.ne (hconc.1.eq_of_mem_two hconc.2.1 hoL hx hoΛ hxΛ hxo.symm)
  obtain ⟨M, hM, _, hMsub⟩ := hLB.2 x hxL
  have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hconc.1 hxL
  obtain ⟨p, hpM, hpL⟩ := hProj.inter_nonempty_of_subset_plane hP hM hconc.1
    (fun z hz => (hMsub hz).1) (Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _))
  exact absurd hpL (hMsub hpM).2

private lemma isCompletelyRegular_of_isStronglyRegular {Y : Type u} [Liner Y]
    (hSR : IsStronglyRegular Y) : IsCompletelyRegular Y := by
  have hProj : IsProjective Y := ((projective_tfae (X := Y)).out 5 4).mp hSR
  exact isCompletelyRegular_iff.mpr
    ⟨isRegular_of_isStronglyRegular hSR,
     isParaPlayfair_of_isProjective hProj,
     isBiBolyai_of_isProjective hProj⟩

/-- Every strongly regular liner is completely regular. -/
private lemma isCompleteProperty_of_forall_isCompletelyRegular
    {P : ∀ (X : Type u) [Liner X], Prop}
    (h : ∀ (X : Type u) [Liner X], IsCompletelyRegular X → P X) :
    IsCompleteProperty P := by
  intro X _ hCR
  let := spreadCompletionLiner hCR.1
  exact iff_of_true (h X hCR)
    (h (SpreadCompletion X) (isCompletelyRegular_of_isStronglyRegular hCR.2))

/-- **Exercise 7.7.2 (1).** `IsCompletelyRegular` is a complete property. -/
theorem isCompleteProperty_isCompletelyRegular :
    IsCompleteProperty (fun X _ => IsCompletelyRegular X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR => hCR

/-- **Exercise 7.7.2 (2).** `IsRegular` is a complete property. -/
theorem isCompleteProperty_isRegular :
    IsCompleteProperty (fun X _ => IsRegular X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    isRegular_of_isCompletelyRegular hCR

/-- **Exercise 7.7.2 (3).** `IsProregular` is a complete property. -/
theorem isCompleteProperty_isProregular :
    IsCompleteProperty (fun X _ => IsProregular X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    (isProregular_and_isWeaklyRegular_of_isRegular (isRegular_of_isCompletelyRegular hCR)).1

/-- **Exercise 7.7.2 (4).** `IsWeaklyRegular` is a complete property. -/
theorem isCompleteProperty_isWeaklyRegular :
    IsCompleteProperty (fun X _ => IsWeaklyRegular X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    (isProregular_and_isWeaklyRegular_of_isRegular (isRegular_of_isCompletelyRegular hCR)).2

/-- **Exercise 7.7.2 (5).** `IsWeaklyModular` is a complete property. -/
theorem isCompleteProperty_isWeaklyModular :
    IsCompleteProperty (fun X _ => IsWeaklyModular X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    let h := isProregular_and_isWeaklyRegular_of_isRegular (isRegular_of_isCompletelyRegular hCR)
    fun _ _ hA hB hAB =>
      isModularPair_of_isWeaklyRegular_of_isRanked h.2
        (isRanked_and_hasExchange_of_isProregular h.1).1 hA hB hAB

/-- **Exercise 7.7.2 (6).** `IsRanked` is a complete property. -/
theorem isCompleteProperty_isRanked :
    IsCompleteProperty (fun X _ => IsRanked X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular (isRegular_of_isCompletelyRegular hCR)).1).1

/-- **Exercise 7.7.2 (7).** `IsProclus` is a complete property. -/
theorem isCompleteProperty_isProclus :
    IsCompleteProperty (fun X _ => IsProclus X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)

/-- **Exercise 7.7.2 (8).** `IsParaPlayfair` is a complete property. -/
theorem isCompleteProperty_isParaPlayfair :
    IsCompleteProperty (fun X _ => IsParaPlayfair X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    isParaPlayfair_of_isCompletelyRegular hCR

/-- **Exercise 7.7.2 (9).** `IsProaffine` is a complete property. -/
theorem isCompleteProperty_isProaffine :
    IsCompleteProperty (fun X _ => IsProaffine X) :=
  isCompleteProperty_of_forall_isCompletelyRegular fun _ _ hCR =>
    isProaffine_of_isProclus
      (isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR))

/-- Any liner of rank `≤ 2` is vacuously hyperbolic. -/
private lemma isHyperbolic_of_rank_le_two {Y : Type u} [Liner Y]
    (h2 : rank (Set.univ : Set Y) ≤ 2) : IsHyperbolic Y := by
  intro o x y p ⟨hpxy, hpnot⟩
  exfalso
  have hpox : p ∉ line o x := fun h => hpnot (Or.inl h)
  have hpoy : p ∉ line o y := fun h => hpnot (Or.inr h)
  have hox : o ≠ x := fun h => hpoy (h ▸ hpxy)
  have hP : IsPlane (flatHull (insert p (line o x))) :=
    isPlane_flatHull_insert ⟨o, x, hox, rfl⟩ hpox
  have h3le : (3 : Cardinal.{u}) ≤ 2 :=
    (hP.2 ▸ rank_mono (Set.subset_univ _)).trans h2
  exact absurd h3le (by norm_num)

/-- A proaffine liner with a 3-long line and rank `≥ 3` is not hyperbolic. -/
private lemma not_isHyperbolic_of_isProaffine_of_exists_three_long
    {Y : Type u} [Liner Y] (hPA : IsProaffine Y)
    {a b p o : Y} (hp : p ∈ line a b) (hpa : p ≠ a) (hpb : p ≠ b)
    (ho : o ∉ line a b) : ¬ IsHyperbolic Y := by
  intro hHyp
  have hp_oa : p ∉ line o a := fun h => by
    have heq : line a p = line a b := line_eq_of_mem (refl_left a b) hp hpa.symm
    have ho_ab : o ∈ line a b :=
      ((line_eq_of_mem (refl_right o a) h hpa.symm).symm.trans heq) ▸ refl_left o a
    exact ho ho_ab
  have hp_ob : p ∉ line o b := fun h => by
    have heq : line b p = line a b := line_eq_of_mem (refl_right a b) hp hpb.symm
    have ho_ab : o ∈ line a b :=
      ((line_eq_of_mem (refl_right o b) h hpb.symm).symm.trans heq) ▸ refl_left o b
    exact ho ho_ab
  obtain ⟨u, hu, v, hv, huv, hu_disj, hv_disj⟩ :=
    hHyp o a b p ⟨hp, fun h => h.elim hp_oa hp_ob⟩
  obtain ⟨w, _, hw⟩ := hPA o a b p ⟨hp, hp_oa⟩
  by_cases huw : u = w
  · subst huw
    obtain ⟨z, hz1, hz2⟩ := hw v ⟨hv, huv.symm⟩
    exact not_mem_of_inter_eq_empty hv_disj hz1 hz2
  · obtain ⟨z, hz1, hz2⟩ := hw u ⟨hu, huw⟩
    exact not_mem_of_inter_eq_empty hu_disj hz1 hz2

/-- **Exercise 7.7.2 (10).** `IsHyperbolic` is a complete property. -/
theorem isCompleteProperty_isHyperbolic :
    IsCompleteProperty (fun X _ => IsHyperbolic X) := by
  intro X _ hCR
  let := spreadCompletionLiner hCR.1
  by_cases hle2 : rank (Set.univ : Set X) ≤ 2
  · refine iff_of_true (isHyperbolic_of_rank_le_two hle2) (isHyperbolic_of_rank_le_two ?_)
    by_cases hlt2 : rank (Set.univ : Set X) < 2
    · have : IsEmpty (Boundary X) := ⟨fun a => by
        obtain ⟨L, hL_spr, _⟩ := a.2
        have hL2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL_spr.1).2
        exact not_lt_of_ge (hL2 ▸ rank_mono (Set.subset_univ L)) hlt2⟩
      let e := spreadCompletionEquivSelfOfIsEmpty (X := X) hCR.1
      have himg : e '' (Set.univ : Set X) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y => ⟨e.invFun y, Set.mem_univ _, e.right_inv y⟩
      have heq : rank (Set.univ : Set (SpreadCompletion X)) = rank (Set.univ : Set X) := by
        simpa [himg] using e.rank_image (Set.univ : Set X)
      exact heq ▸ hle2
    · have hrk2 : rank (Set.univ : Set X) = 2 := le_antisymm hle2 (le_of_not_gt hlt2)
      have hlineX : IsLine (Set.univ : Set X) :=
        (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, hrk2⟩
      obtain ⟨a, b, hab, hEq⟩ := hlineX
      have hsub : (Set.univ : Set (SpreadCompletion X)) ⊆
          line (Sum.inl a : SpreadCompletion X) (Sum.inl b) := by
        rintro (z | d) _
        · change z ∈ line a b
          exact hEq ▸ Set.mem_univ z
        · change line a b ∈ d.1
          obtain ⟨L, hL_spr, hd⟩ := d.2
          have hL_eq : L = line a b := by
            have hL_rk : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL_spr.1).2
            rw [← hEq]
            exact hCR.1 L Set.univ (isFlat_of_isLine hL_spr.1)
              isFlat_univ (Set.subset_univ L) (hL_rk.trans hrk2.symm)
              (by rw [hL_rk]; simp) (by rw [hL_rk]; norm_num)
          exact hd ▸ hL_eq ▸ mem_parallelClass_self hL_spr.1
      have hle : rank (Set.univ : Set (SpreadCompletion X)) ≤
          rank (line (Sum.inl a : SpreadCompletion X) (Sum.inl b)) := rank_mono hsub
      exact hle.trans (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
        ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), rfl⟩).2)
  · have hne2 : rank (Set.univ : Set X) ≠ 2 := fun h => hle2 (le_of_eq h)
    by_cases hProj : IsProjective X
    · have : IsEmpty (Boundary X) := isEmpty_boundary_of_isProjective_of_rank_ne_two hProj hne2
      exact (parallelity_invariance (spreadCompletionEquivSelfOfIsEmpty (X := X) hCR.1) 0).2.2.2.2.1
    · have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
      have hPP : IsParaPlayfair X := isParaPlayfair_of_isCompletelyRegular hCR
      have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isParaPlayfair hPP)
      -- Extract a spreading line `S` in `X` (since `¬ IsProjective X`).
      have hS_ex : ∃ S : Set X, IsSpreadingLine S := by
        rw [← isKParallel_zero_iff_isProjective] at hProj
        unfold IsKParallel at hProj
        push Not at hProj
        obtain ⟨P, L, hP, hL, hLP, x, _, hne0⟩ := hProj
        obtain ⟨⟨Λ, hΛ, _, hΛsub⟩⟩ := Cardinal.mk_ne_zero_iff.mp hne0
        have hdisj : L ∩ Λ = ∅ :=
          Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_right.mpr fun z hz => (hΛsub hz).2)
        have hLB : IsBolyaiLine L :=
          (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular
            hPP hReg (hP.2 ▸ rank_mono (Set.subset_univ P)) hL).mpr
            ⟨Λ, hΛ, hdisj, hL, hΛ, hP.2 ▸ rank_mono
            (Set.union_subset hLP (fun z hz => (hΛsub hz).1))⟩
        exact ⟨L, ((spreadingLine_tfae hPA hReg hL).out 2 1).mp hLB⟩
      obtain ⟨S, hS⟩ := hS_ex
      have hS_ne_univ : S ≠ Set.univ := fun h =>
        hle2 (le_of_eq (h ▸ ((isLine_iff_isFlat_and_rank_eq_two S).mp hS.1).2))
      obtain ⟨b, hbS⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hS_ne_univ)
      obtain ⟨a, haS, o, hoS, hao⟩ := hS.1.exists_two_ne
      have hab : a ≠ b := fun h => hbS (h ▸ haS)
      have hnot_pc : line a b ∉ parallelClass S := fun hmem => by
        have heq : line a b = S := (isParallel_iff_eq_of_inter_nonempty
          (isFlat_line a b) (isFlat_of_isLine hS.1) ⟨a, refl_left a b, haS⟩).mp hmem.2
        exact hbS (heq ▸ refl_right a b)
      have h3 := three_le_mk_of_not_mem_parallelClass hCR.1 hS ⟨a, b, hab, rfl⟩ hnot_pc
      obtain ⟨p, hp_ab, hpa, hpb⟩ := exists_third_point_of_three_le_mk h3
      have ho_not_ab : o ∉ line a b := fun ho_ab =>
        hbS ((hS.1.line_eq haS hoS hao) ▸ line_eq_of_mem (refl_left a b) ho_ab hao ▸ refl_right a b)
      have hnotX : ¬ IsHyperbolic X :=
        not_isHyperbolic_of_isProaffine_of_exists_three_long hPA hp_ab hpa hpb ho_not_ab
      have hProj_bar : IsProjective (SpreadCompletion X) :=
        ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hCR.2
      have hnotBar : ¬ IsHyperbolic (SpreadCompletion X) :=
        not_isHyperbolic_of_isProaffine_of_exists_three_long
          (isProaffine_of_isProjective hProj_bar)
          (a := Sum.inl a) (b := Sum.inl b) (p := Sum.inl p) (o := Sum.inl o)
          hp_ab (fun h => hpa (Sum.inl.inj h)) (fun h => hpb (Sum.inl.inj h)) ho_not_ab
      exact iff_of_false hnotX hnotBar
end Liner.Exercise772

namespace Liner.Exercise773

/-!
# Exercise 7.7.3: Non-Complete Properties of Liners

This file shows that the following 9 liner properties are **not** complete (`¬ IsCompleteProperty`):
- strongly regular (`IsStronglyRegular`)
- modular (`IsModular`)
- projective (`IsProjective`)
- affine (`IsAffine`)
- hyperaffine (`IsHyperaffine`)
- injective (`IsInjective`)
- Playfair (`IsPlayfair`)
- Bolyai (`IsBolyai`)
- Boolean (`IsBoolean`)

All 9 are refuted by a single completely regular model: the affine plane `AG(2, 3)` on
`Fin 3 × Fin 3`, whose spread completion is the projective plane `PG(2, 3)`.

We also record a **textbook erratum**: `IsLobachevsky` is in fact **complete** under
Definition 7.7.1, because every completely regular liner (and its spread completion) is
Proclus, so `IsLobachevsky` holds iff `rank ≤ 2`.
-/

open scoped Cardinal

/-! ### The affine plane `AG(2, 3)` on `Fin 3 × Fin 3` -/

/-- Decidable line relation on `Fin 3 × Fin 3`: three distinct points are collinear iff
their coordinatewise sum in `Fin 3 × Fin 3` is `(0, 0)`. -/
def ag23L (x y z : Fin 3 × Fin 3) : Bool :=
  y == x || y == z || (x != z && x.1 + y.1 + z.1 == 0 && x.2 + y.2 + z.2 == 0)

private lemma fin3_add_perm : ∀ u v w : Fin 3, u + v + w = 0 →
    u + w + v = 0 ∧ v + u + w = 0 ∧ v + w + u = 0 ∧ w + u + v = 0 ∧ w + v + u = 0 := by
  decide

private lemma fin3_add_eq_zero_iff : ∀ u v w : Fin 3, u + v + w = 0 ↔ v = -(u + w) := by
  decide

private lemma ag23L_exchange (a b x y : Fin 3 × Fin 3)
    (h1 : ag23L a x b = true) (h2 : ag23L a y b = true) (hxy : x ≠ y) :
    ag23L x a y = true ∧ ag23L x b y = true := by
  simp only [ag23L, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1 h2 ⊢
  rcases h1 with (rfl | rfl) | ⟨⟨hab, hx1⟩, hx2⟩ <;>
  rcases h2 with (rfl | rfl) | ⟨⟨_, hy1⟩, hy2⟩
  · exact absurd rfl hxy
  · exact ⟨Or.inl (Or.inl rfl), Or.inl (Or.inr rfl)⟩
  · exact ⟨Or.inl (Or.inl rfl), Or.inr ⟨⟨hxy, (fin3_add_perm _ _ _ hy1).1⟩,
    (fin3_add_perm _ _ _ hy2).1⟩⟩
  · exact ⟨Or.inl (Or.inr rfl), Or.inl (Or.inl rfl)⟩
  · exact absurd rfl hxy
  · exact ⟨Or.inr ⟨⟨hxy, (fin3_add_perm _ _ _ hy1).2.2.2.1⟩, (fin3_add_perm _ _ _ hy2).2.2.2.1⟩,
    Or.inl (Or.inl rfl)⟩
  · exact ⟨Or.inl (Or.inr rfl), Or.inr ⟨⟨hxy, (fin3_add_perm _ _ _ hx1).2.2.1⟩,
    (fin3_add_perm _ _ _ hx2).2.2.1⟩⟩
  · exact ⟨Or.inr ⟨⟨hxy, (fin3_add_perm _ _ _ hx1).2.1⟩, (fin3_add_perm _ _ _ hx2).2.1⟩,
    Or.inl (Or.inr rfl)⟩
  · exfalso
    apply hxy
    exact Prod.ext
      (((fin3_add_eq_zero_iff _ _ _).mp hx1).trans ((fin3_add_eq_zero_iff _ _ _).mp hy1).symm)
      (((fin3_add_eq_zero_iff _ _ _).mp hx2).trans ((fin3_add_eq_zero_iff _ _ _).mp hy2).symm)

/-- `AG(2, 3)` as a `Liner` on `Fin 3 × Fin 3`. -/
instance ag23Liner : Liner (Fin 3 × Fin 3) where
  L x y z := ag23L x y z = true
  identity := by decide
  refl := by decide
  exchange := ag23L_exchange _ _ _ _

/-- In `AG(2, 3)`, every line has a third point `-(x + y)`. -/
private def thirdPt (x y : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (-(x.1 + y.1), -(x.2 + y.2))

private lemma mem_line_iff_ag23 (x y z : Fin 3 × Fin 3) :
    z ∈ line x y ↔ z = x ∨ z = y ∨ (x ≠ y ∧ z = thirdPt x y) := by
  change ag23L x z y = true ↔ _
  simp only [ag23L, thirdPt, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ((rfl | rfl) | ⟨⟨hxy, h1⟩, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hxy, Prod.ext
        ((fin3_add_eq_zero_iff _ _ _).mp h1)
        ((fin3_add_eq_zero_iff _ _ _).mp h2)⟩)
  · rintro (rfl | rfl | ⟨hxy, rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨⟨hxy, (fin3_add_eq_zero_iff _ _ _).mpr rfl⟩,
        (fin3_add_eq_zero_iff _ _ _).mpr rfl⟩

private lemma thirdPt_ne_left {a b : Fin 3 × Fin 3} (hab : a ≠ b) : thirdPt a b ≠ a := by
  revert a b; decide

private lemma thirdPt_ne_right {a b : Fin 3 × Fin 3} (hab : a ≠ b) : thirdPt a b ≠ b := by
  revert a b; decide

/-- `AG(2, 3)` is 3-long. -/
lemma isLong_three_ag23 : IsLong (Fin 3 × Fin 3) 3 := by
  rintro L ⟨a, b, hab, rfl⟩
  have h1 : thirdPt a b ≠ a := thirdPt_ne_left hab
  have h2 : thirdPt a b ≠ b := thirdPt_ne_right hab
  have hsub : ({a, b, thirdPt a b} : Set (Fin 3 × Fin 3)) ⊆ line a b := by
    rintro z (rfl | rfl | rfl)
    · exact refl_left z b
    · exact refl_right a z
    · exact (mem_line_iff_ag23 a b _).mpr (Or.inr (Or.inr ⟨hab, rfl⟩))
  calc (3 : Cardinal) = #({a, b, thirdPt a b} : Set (Fin 3 × Fin 3)) := by
        rw [Cardinal.mk_insert (by simp [hab, h1.symm]),
          Cardinal.mk_insert (by simp [h2.symm]), Cardinal.mk_singleton]; norm_num
    _ ≤ #(line a b) := Cardinal.mk_le_mk_of_subset hsub

/-- `AG(2, 3)` is injective. -/
theorem isInjective_ag23 : IsInjective (Fin 3 × Fin 3) := by
  intro o x y p ⟨hpxy, hpnot⟩ u ⟨huoy, hunot⟩
  have hpox : p ∉ line o x := fun h => hpnot (Or.inl h)
  have hpoy : p ∉ line o y := fun h => hpnot (Or.inr h)
  have hxy : x ≠ y := fun h => by
    subst h
    rw [line_self, Set.mem_singleton_iff] at hpxy
    exact hpoy (hpxy ▸ refl_right o x)
  have hoy : o ≠ y := fun h => by
    subst h; simp only [line_self, Set.mem_singleton_iff] at huoy
    exact hunot (Or.inl huoy)
  have hpeq : p = thirdPt x y := by
    rcases (mem_line_iff_ag23 x y p).mp hpxy with rfl | rfl | ⟨_, h⟩
    · exact absurd (refl_right o p) hpox
    · exact absurd (refl_right o p) hpoy
    · exact h
  have hueq : u = thirdPt o y := by
    rcases (mem_line_iff_ag23 o y u).mp huoy with rfl | rfl | ⟨_, h⟩
    · exact absurd (Or.inl rfl) hunot
    · exact absurd (Or.inr rfl) hunot
    · exact h
  ext z
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hz_up hz_ox
  have hup : u ≠ p := fun h => hpoy (h ▸ huoy)
  -- `u + p = -(o + y) - (x + y) = -(o + x) + y`, whereas every point on `line o x`
  -- has `z = o`, `x`, or `-(o + x)`.
  have hox : o ≠ x := fun h => by
    subst h; exact hpoy (line_comm o y ▸ hpxy)
  have hcontra : ∀ (o x y : Fin 3 × Fin 3),
      o ≠ x → o ≠ y → x ≠ y →
      thirdPt x y ≠ o → thirdPt x y ≠ x → thirdPt x y ≠ y →
      thirdPt x y ≠ thirdPt o x → thirdPt x y ≠ thirdPt o y →
      ∀ z : Fin 3 × Fin 3,
        ag23L (thirdPt o y) z (thirdPt x y) = true → ag23L o z x = true → False := by
    decide
  exact hcontra o x y hox hoy hxy
    (fun h => hpox (by rw [hpeq, h]; exact refl_left o x))
    (fun h => hpox (by rw [hpeq, h]; exact refl_right o x))
    (fun h => hpoy (by rw [hpeq, h]; exact refl_right o y))
    (fun h => hpox (by rw [hpeq, h]; exact (mem_line_iff_ag23 o x _).mpr (Or.inr
      (Or.inr ⟨hox, rfl⟩))))
    (fun h => hpoy (by rw [hpeq, h]; exact (mem_line_iff_ag23 o y _).mpr (Or.inr
      (Or.inr ⟨hoy, rfl⟩))))
    z (hueq ▸ hpeq ▸ hz_up) hz_ox

/-- `AG(2, 3)` is hyperaffine. -/
theorem isHyperaffine_ag23 : IsHyperaffine (Fin 3 × Fin 3) :=
  isHyperaffine_of_isLong_three_and_isInjective isLong_three_ag23 isInjective_ag23

/-- `AG(2, 3)` is affine. -/
theorem isAffine_ag23 : IsAffine (Fin 3 × Fin 3) := by
  intro o x y p ⟨hpxy, hpox⟩
  by_cases hpoy : p ∈ line o y
  · refine ⟨p, hpoy, fun v hvoy => ⟨fun h => h ▸ line_self_inter_eq_empty hpox, fun hdisj => ?_⟩⟩
    by_contra hne
    have heq : line v p = line o y := line_eq_of_mem hvoy hpoy (Ne.symm hne)
    exact Set.notMem_empty o (hdisj ▸ ⟨heq ▸ refl_left o y, refl_left o x⟩)
  · have hoy : o ≠ y := fun h => by subst h; exact hpox (line_comm x o ▸ hpxy)
    refine ⟨thirdPt o y, (mem_line_iff_ag23 o y _).mpr (Or.inr (Or.inr ⟨hoy, rfl⟩)),
      fun v hvoy => ?_⟩
    have hdisj_u : line (thirdPt o y) p ∩ line o x = ∅ := by
      have hu1 : thirdPt o y ≠ o := thirdPt_ne_left hoy
      have hu2 : thirdPt o y ≠ y := thirdPt_ne_right hoy
      exact isInjective_ag23 o x y p ⟨hpxy, fun h => h.elim hpox hpoy⟩ (thirdPt o y)
        ⟨(mem_line_iff_ag23 o y _).mpr (Or.inr (Or.inr ⟨hoy, rfl⟩)), fun h => h.elim hu1 hu2⟩
    constructor
    · rintro rfl; exact hdisj_u
    · intro hvdisj
      rcases (mem_line_iff_ag23 o y v).mp hvoy with rfl | rfl | ⟨_, rfl⟩
      · exact absurd (Set.notMem_empty v (hvdisj ▸ ⟨refl_left v p, refl_left v x⟩)) id
      · have hpv : p ≠ v := fun h => hpoy (h ▸ refl_right o v)
        have hx_vp : x ∈ line v p := mem_line_left_of_mem hpxy hpv.symm
        exact absurd (Set.notMem_empty x (hvdisj ▸ ⟨hx_vp, refl_right o x⟩)) id
      · rfl

private lemma fin3_span_nine :
    ∀ u v t : Fin 3 × Fin 3,
      u ≠ (0, 0) → v ≠ (0, 0) → v ≠ u → v ≠ (-u.1, -u.2) →
      t = (0, 0) ∨ t = u ∨ t = (-u.1, -u.2) ∨
      t = v ∨ t = (-v.1, -v.2) ∨ t = (-u.1 - v.1, -u.2 - v.2) ∨
      t = (u.1 - v.1, u.2 - v.2) ∨ t = (u.1 + v.1, u.2 + v.2) ∨
      t = (-u.1 + v.1, -u.2 + v.2) := by
  decide

private lemma fin3_sub_eq_iff (a b x w : Fin 3) :
    (w - a = 0 → w = a) ∧
    (w - a = b - a → w = b) ∧
    (w - a = -(b - a) → w = -(a + b)) ∧
    (w - a = x - a → w = x) ∧
    (w - a = -(x - a) → w = -(a + x)) ∧
    (w - a = -(b - a) - (x - a) → w = -(b + x)) ∧
    (w - a = (b - a) - (x - a) → w = -(-(a + b) + x)) ∧
    (w - a = (b - a) + (x - a) → w = -(-(a + b) + -(a + x))) ∧
    (w - a = -(b - a) + (x - a) → w = -(-(a + b) + -(b + x))) := by
  revert a b x w; decide

/-- `AG(2, 3)` is a plane: any line and external point span `Set.univ`. -/
lemma flatHull_insert_line_eq_univ_ag23 {L : Set (Fin 3 × Fin 3)} (hL : IsLine L)
    {x : Fin 3 × Fin 3} (hx : x ∉ L) : flatHull (insert x L) = Set.univ := by
  obtain ⟨a, b, hab, rfl⟩ := hL
  set F := flatHull (insert x (line a b))
  have hF := isFlat_flatHull (insert x (line a b))
  have ha : a ∈ F := subset_flatHull _ (Set.mem_insert_of_mem x (refl_left a b))
  have hb : b ∈ F := subset_flatHull _ (Set.mem_insert_of_mem x (refl_right a b))
  have hxF : x ∈ F := subset_flatHull _ (Set.mem_insert x _)
  have hthird : ∀ p q, p ∈ F → q ∈ F → thirdPt p q ∈ F := by
    intro p q hp hq
    by_cases hpq : p = q
    · subst hpq
      have h : ∀ u : Fin 3, -(u + u) = u := by decide
      rw [show thirdPt p p = p from Prod.ext (h p.1) (h p.2)]
      exact hp
    · exact hF p hp q hq ((mem_line_iff_ag23 p q _).mpr (Or.inr (Or.inr ⟨hpq, rfl⟩)))
  have hc : thirdPt a b ∈ F := hthird a b ha hb
  have hpa : thirdPt a x ∈ F := hthird a x ha hxF
  have hpb : thirdPt b x ∈ F := hthird b x hb hxF
  have hpc : thirdPt (thirdPt a b) x ∈ F := hthird _ x hc hxF
  have hqa : thirdPt (thirdPt a b) (thirdPt a x) ∈ F := hthird _ _ hc hpa
  have hqb : thirdPt (thirdPt a b) (thirdPt b x) ∈ F := hthird _ _ hc hpb
  refine Set.eq_univ_iff_forall.mpr fun w => ?_
  set u : Fin 3 × Fin 3 := (b.1 - a.1, b.2 - a.2)
  set v : Fin 3 × Fin 3 := (x.1 - a.1, x.2 - a.2)
  set t : Fin 3 × Fin 3 := (w.1 - a.1, w.2 - a.2)
  have hu : u ≠ (0, 0) := fun h => hab <| Prod.ext
    ((fin3_sub_eq_iff a.1 b.1 x.1 b.1).1 (congrArg Prod.fst h)).symm
    ((fin3_sub_eq_iff a.2 b.2 x.2 b.2).1 (congrArg Prod.snd h)).symm
  have hv0 : v ≠ (0, 0) := fun h => hx <| by
    rw [Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 x.1).1 (congrArg Prod.fst h))
      ((fin3_sub_eq_iff a.2 b.2 x.2 x.2).1 (congrArg Prod.snd h))]
    exact refl_left a b
  have hvu : v ≠ u := fun h => hx <| by
    rw [Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 x.1).2.1 (congrArg Prod.fst h))
      ((fin3_sub_eq_iff a.2 b.2 x.2 x.2).2.1 (congrArg Prod.snd h))]
    exact refl_right a b
  have hvnu : v ≠ (-u.1, -u.2) := fun h => hx <| by
    rw [show x = thirdPt a b from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 x.1).2.2.1 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 x.2).2.2.1 (congrArg Prod.snd h))]
    exact (mem_line_iff_ag23 a b _).mpr (Or.inr (Or.inr ⟨hab, rfl⟩))
  rcases fin3_span_nine u v t hu hv0 hvu hvnu with
    h | h | h | h | h | h | h | h | h
  · rw [Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).1 (congrArg Prod.fst h))
      ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).1 (congrArg Prod.snd h))]; exact ha
  · rw [Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.1 (congrArg Prod.fst h))
      ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.1 (congrArg Prod.snd h))]; exact hb
  · rw [show w = thirdPt a b from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.1 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.1 (congrArg Prod.snd h))]; exact hc
  · rw [Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.2.1 (congrArg Prod.fst h))
      ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.2.1 (congrArg Prod.snd h))]; exact hxF
  · rw [show w = thirdPt a x from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.2.2.1 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.2.2.1 (congrArg Prod.snd h))]; exact hpa
  · rw [show w = thirdPt b x from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.2.2.2.1 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.2.2.2.1 (congrArg Prod.snd h))]; exact hpb
  · rw [show w = thirdPt (thirdPt a b) x from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.2.2.2.2.1 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.2.2.2.2.1 (congrArg Prod.snd h))]; exact hpc
  · rw [show w = thirdPt (thirdPt a b) (thirdPt a x) from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.2.2.2.2.2.1 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.2.2.2.2.2.1 (congrArg Prod.snd h))]; exact hqa
  · rw [show w = thirdPt (thirdPt a b) (thirdPt b x) from
      Prod.ext ((fin3_sub_eq_iff a.1 b.1 x.1 w.1).2.2.2.2.2.2.2.2 (congrArg Prod.fst h))
        ((fin3_sub_eq_iff a.2 b.2 x.2 w.2).2.2.2.2.2.2.2.2 (congrArg Prod.snd h))]; exact hqb

/-- `AG(2, 3)` is a plane (`IsPlane Set.univ`). -/
theorem isPlane_univ_ag23 : IsPlane (Set.univ : Set (Fin 3 × Fin 3)) := by
  refine ⟨isFlat_univ, le_antisymm ?_ ?_⟩
  · have hL : IsLine (line ((0, 0) : Fin 3 × Fin 3) (1, 0)) := ⟨(0, 0), (1, 0), by decide, rfl⟩
    have hx : ((0, 1) : Fin 3 × Fin 3) ∉ line ((0, 0) : Fin 3 × Fin 3) (1, 0) := by
      change ag23L (0, 0) (0, 1) (1, 0) ≠ true; decide
    have huniv : flatHull ({((0, 0) : Fin 3 × Fin 3), (1, 0), (0, 1)} : Set (Fin 3 × Fin 3)) =
        Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun w => ?_
      have hsub : insert ((0, 1) : Fin 3 × Fin 3) (line ((0, 0) : Fin 3 × Fin 3) (1, 0)) ⊆
          flatHull ({(0, 0), (1, 0), (0, 1)} : Set (Fin 3 × Fin 3)) := by
        rintro z (rfl | hz)
        · exact subset_flatHull _ (Or.inr (Or.inr rfl))
        · exact (isFlat_flatHull _) (0, 0) (subset_flatHull _ (Or.inl rfl))
            (1, 0) (subset_flatHull _ (Or.inr (Or.inl rfl))) hz
      exact flatHull_minimal (isFlat_flatHull _) hsub
        (flatHull_insert_line_eq_univ_ag23 hL hx ▸ Set.mem_univ w)
    rw [← huniv, rank_flatHull]
    exact (rank_le_mk _).trans (mk_triple_le_three _ _ _)
  · by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hSmk⟩ := exists_set_mk_eq_rank (Set.univ : Set (Fin 3 × Fin 3))
    rw [← hSmk] at hlt
    by_cases h2 : #S < 2
    · have hsub : S.Subsingleton :=
        Cardinal.mk_le_one_iff_set_subsingleton.mp <| by
          simpa only [Nat.cast_one] using
            cardinal_le_nat_of_lt_succ (k := 1) (by norm_num; exact h2)
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · rw [flatHull_empty] at hS; exact hS (Set.mem_univ ((0, 0) : Fin 3 × Fin 3))
      · have hSing : S = {x} := Set.ext fun u => ⟨fun hu => hsub hu hx, fun hu => hu ▸ hx⟩
        rw [hSing, flatHull_singleton] at hS
        have h01 : ((0, 0) : Fin 3 × Fin 3) = (1, 0) :=
          (hS (Set.mem_univ (0, 0))).trans (hS (Set.mem_univ (1, 0))).symm
        exact absurd h01 (by decide)
    · push Not at h2
      obtain ⟨x, y, _, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three h2 hlt
      rw [flatHull_pair] at hS
      have hnot_all : ∀ x y : Fin 3 × Fin 3, ∃ z : Fin 3 × Fin 3, ag23L x z y = false := by decide
      obtain ⟨z, hz⟩ := hnot_all x y
      exact Bool.eq_false_iff.mp hz (hS (Set.mem_univ z))

/-- `AG(2, 3)` is Playfair. -/
theorem isPlayfair_ag23 : IsPlayfair (Fin 3 × Fin 3) := by
  have hBolyai : IsBolyai (Fin 3 × Fin 3) :=
    isBolyai_of_isLong_three_and_isHyperaffine isLong_three_ag23 isHyperaffine_ag23
  have hProclus : IsProclus (Fin 3 × Fin 3) := by
    intro P L _ hL _ x _ M₁ hM₁ M₂ hM₂
    obtain ⟨a, b, hab, rfl⟩ := hL
    obtain ⟨y₁, hy₁M₁, hy₁x⟩ := hM₁.1.exists_ne x
    obtain ⟨y₂, hy₂M₂, hy₂x⟩ := hM₂.1.exists_ne x
    have hM₁_eq : line x y₁ = M₁ := hM₁.1.line_eq hM₁.2.1 hy₁M₁ hy₁x.symm
    have hM₂_eq : line x y₂ = M₂ := hM₂.1.line_eq hM₂.2.1 hy₂M₂ hy₂x.symm
    -- Every line through `x` disjoint from `line a b` is `{x, x + (b - a), x - (b - a)}`.
    have hdir : ∀ y : Fin 3 × Fin 3, x ≠ y →
        (∀ z, z ∈ line x y → z ∉ line a b) →
        y = (x.1 + (b.1 - a.1), x.2 + (b.2 - a.2)) ∨
        y = (x.1 - (b.1 - a.1), x.2 - (b.2 - a.2)) := by
      intro y hxy hdisj
      have hchk : ∀ a b x y : Fin 3 × Fin 3, a ≠ b → x ≠ y →
          (∀ z : Fin 3 × Fin 3, ag23L x z y = true → ag23L a z b = false) →
          y = (x.1 + (b.1 - a.1), x.2 + (b.2 - a.2)) ∨
          y = (x.1 - (b.1 - a.1), x.2 - (b.2 - a.2)) := by decide
      exact hchk a b x y hab hxy (fun z hz => Bool.eq_false_iff.mpr (hdisj z hz))
    have hd₁ := hdir y₁ hy₁x.symm (fun z hz => (hM₁.2.2 (hM₁_eq ▸ hz)).2)
    have hd₂ := hdir y₂ hy₂x.symm (fun z hz => (hM₂.2.2 (hM₂_eq ▸ hz)).2)
    rw [← hM₁_eq, ← hM₂_eq]
    have hthird : thirdPt x (x.1 + (b.1 - a.1), x.2 + (b.2 - a.2)) =
        (x.1 - (b.1 - a.1), x.2 - (b.2 - a.2)) := by
      have h1 : ∀ u v w : Fin 3, -(u + (u + (v - w))) = u - (v - w) := by decide
      exact Prod.ext (h1 x.1 b.1 a.1) (h1 x.2 b.2 a.2)
    rcases hd₁ with rfl | rfl <;> rcases hd₂ with rfl | rfl
    · rfl
    · exact (line_eq_of_mem (refl_left x _)
        ((mem_line_iff_ag23 x _ _).mpr (Or.inr (Or.inr ⟨hy₁x.symm, hthird.symm⟩)))
        hy₂x.symm).symm
    · exact line_eq_of_mem (refl_left x _)
        ((mem_line_iff_ag23 x _ _).mpr (Or.inr (Or.inr ⟨hy₂x.symm, hthird.symm⟩)))
        hy₁x.symm
    · rfl
  intro P L hP hL hLP x hx
  obtain ⟨Λ, hΛ⟩ := hBolyai P L hP hL hLP x hx
  exact ⟨Λ, hΛ, fun Λ' hΛ' => hProclus P L hP hL hLP x hx hΛ' hΛ⟩

private lemma fin3_parallel_dir :
    ∀ u' x' d : Fin 3 × Fin 3,
      u' ≠ (0, 0) → d ≠ (0, 0) →
      x' ≠ (0, 0) → x' ≠ u' → x' ≠ (-u'.1, -u'.2) →
      (x'.1 + d.1, x'.2 + d.2) ≠ (0, 0) →
      (x'.1 + d.1, x'.2 + d.2) ≠ u' →
      (x'.1 + d.1, x'.2 + d.2) ≠ (-u'.1, -u'.2) →
      (x'.1 - d.1, x'.2 - d.2) ≠ (0, 0) →
      (x'.1 - d.1, x'.2 - d.2) ≠ u' →
      (x'.1 - d.1, x'.2 - d.2) ≠ (-u'.1, -u'.2) →
      d = u' ∨ d = (-u'.1, -u'.2) := by
  have h : ∀ u1 u2 x1 x2 d1 d2 : Fin 3,
      ((u1, u2) == (0, 0)) || ((d1, d2) == (0, 0)) ||
      ((x1, x2) == (0, 0)) || ((x1, x2) == (u1, u2)) || ((x1, x2) == (-u1, -u2)) ||
      ((x1 + d1, x2 + d2) == (0, 0)) || ((x1 + d1, x2 + d2) == (u1, u2)) ||
      ((x1 + d1, x2 + d2) == (-u1, -u2)) ||
      ((x1 - d1, x2 - d2) == (0, 0)) || ((x1 - d1, x2 - d2) == (u1, u2)) ||
      ((x1 - d1, x2 - d2) == (-u1, -u2)) ||
      ((d1, d2) == (u1, u2)) || ((d1, d2) == (-u1, -u2)) = true := by
    decide
  rintro ⟨u1, u2⟩ ⟨x1, x2⟩ ⟨d1, d2⟩ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have := h u1 u2 x1 x2 d1 d2
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  dsimp only at *
  tauto

/-- `AG(2, 3)` is regular (since it is a 3-regular plane). -/
theorem isRegular_ag23 : IsRegular (Fin 3 × Fin 3) := by
  intro A hA o hoA b hbA
  refine Set.Subset.antisymm ?_ (lineUnion_line_subset_flatHull_insert hoA)
  by_cases hsub : A.Subsingleton
  · have hAeq : A = {o} := Set.ext fun u => ⟨fun hu => hsub hu hoA, fun hu => hu ▸ hoA⟩
    rw [hAeq, flatHull_pair]
    intro z hz
    exact mem_lineUnion.mpr ⟨o, rfl, z, line_comm b o ▸ hz, refl_right o z⟩
  · push Not at hsub
    obtain ⟨u, huA, v, hvA, huv⟩ := hsub
    have hL : IsLine (line u v) := ⟨u, v, huv, rfl⟩
    have hLsub : line u v ⊆ A := hA u huA v hvA
    have hbL : b ∉ line u v := fun h => hbA (hLsub h)
    have hA_eq_L : A = line u v := by
      by_contra hne
      obtain ⟨w, hwA, hwL⟩ := Set.not_subset.mp (fun h => hne (Set.Subset.antisymm h hLsub))
      have huniv : flatHull (insert w (line u v)) = Set.univ :=
        flatHull_insert_line_eq_univ_ag23 hL hwL
      have hsubA : flatHull (insert w (line u v)) ⊆ A :=
        flatHull_minimal hA (Set.insert_subset hwA hLsub)
      exact hbA (hsubA (huniv ▸ Set.mem_univ b))
    rw [hA_eq_L]
    -- Every point of `Set.univ` lies on a line between `line u v` and `line o b` (3-regularity).
    intro z _
    have hoL : o ∈ line u v := hA_eq_L ▸ hoA
    by_cases hzb : z ∈ line o b
    · exact mem_lineUnion.mpr ⟨o, hoL, z, hzb, refl_right o z⟩
    · have hob : o ≠ b := fun h => hbL (h ▸ hoL)
      have hzb_ne : z ≠ b := fun h => hzb (h ▸ refl_right o b)
      by_cases h1 : (line z b ∩ line u v).Nonempty
      · obtain ⟨a, ha1, ha2⟩ := h1
        have hab : a ≠ b := fun h => hbL (h ▸ ha2)
        exact mem_lineUnion.mpr ⟨a, ha2, b, refl_right o b,
          line_comm b a ▸ mem_line_left_of_mem ha1 hab.symm⟩
      · have hdisj1 : line z b ∩ line u v = ∅ := Set.not_nonempty_iff_eq_empty.mp h1
        have hzL : z ∉ line u v := fun hzL =>
          Set.notMem_empty z (hdisj1 ▸ ⟨refl_left z b, hzL⟩)
        set c := thirdPt o b
        have hc_ob : c ∈ line o b := (mem_line_iff_ag23 o b c).mpr (Or.inr (Or.inr ⟨hob, rfl⟩))
        have hco : c ≠ o := thirdPt_ne_left hob
        have hcb : c ≠ b := thirdPt_ne_right hob
        have hzc : z ≠ c := fun h => hzb (h ▸ hc_ob)
        have hdir : ∀ w : Fin 3 × Fin 3, z ≠ w → line z w ∩ line u v = ∅ →
            (w.1 - z.1, w.2 - z.2) = (v.1 - u.1, v.2 - u.2) ∨
            (w.1 - z.1, w.2 - z.2) = (-(v.1 - u.1), -(v.2 - u.2)) := by
          intro w hzw hdisj
          have hmem : ∀ p, p ∈ line z w → p ≠ u ∧ p ≠ v ∧ p ≠ thirdPt u v := fun p hp =>
            ⟨fun h => Set.notMem_empty p (hdisj ▸ ⟨hp, h ▸ refl_left u v⟩),
             fun h => Set.notMem_empty p (hdisj ▸ ⟨hp, h ▸ refl_right u v⟩),
             fun h => Set.notMem_empty p (hdisj ▸ ⟨hp, h ▸ (mem_line_iff_ag23 u v _).mpr
               (Or.inr (Or.inr ⟨huv, rfl⟩))⟩)⟩
          have hz_ne := hmem z (refl_left z w)
          have hw_ne := hmem w (refl_right z w)
          have ht_ne :=
            hmem (thirdPt z w) ((mem_line_iff_ag23 z w _).mpr (Or.inr (Or.inr ⟨hzw, rfl⟩)))
          have hsub : ∀ p q r : Fin 3,
              (p - q = 0 → p = q) ∧
              (p - q = r - q → p = r) ∧
              (p - q = -(r - q) → p = -(q + r)) := by decide
          have hadd : ∀ a b c : Fin 3,
              (a - c) + (b - a) = b - c ∧ (a - c) - (b - a) = -(a + b) - c := by decide
          refine fin3_parallel_dir (v.1 - u.1, v.2 - u.2) (z.1 - u.1, z.2 - u.2)
            (w.1 - z.1, w.2 - z.2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
          · exact fun h => huv <| Prod.ext ((hsub v.1 u.1 v.1).1 (congrArg Prod.fst h)).symm
              ((hsub v.2 u.2 v.2).1 (congrArg Prod.snd h)).symm
          · exact fun h => hzw <| Prod.ext ((hsub w.1 z.1 w.1).1 (congrArg Prod.fst h)).symm
              ((hsub w.2 z.2 w.2).1 (congrArg Prod.snd h)).symm
          · exact fun h => hz_ne.1 <| Prod.ext ((hsub z.1 u.1 v.1).1 (congrArg Prod.fst h))
              ((hsub z.2 u.2 v.2).1 (congrArg Prod.snd h))
          · exact fun h => hz_ne.2.1 <| Prod.ext ((hsub z.1 u.1 v.1).2.1 (congrArg Prod.fst h))
              ((hsub z.2 u.2 v.2).2.1 (congrArg Prod.snd h))
          · exact fun h => hz_ne.2.2 <| Prod.ext ((hsub z.1 u.1 v.1).2.2 (congrArg Prod.fst h))
              ((hsub z.2 u.2 v.2).2.2 (congrArg Prod.snd h))
          · exact fun h => hw_ne.1 <| Prod.ext
              ((hsub w.1 u.1 v.1).1 ((hadd z.1 w.1 u.1).1 ▸ congrArg Prod.fst h))
              ((hsub w.2 u.2 v.2).1 ((hadd z.2 w.2 u.2).1 ▸ congrArg Prod.snd h))
          · exact fun h => hw_ne.2.1 <| Prod.ext
              ((hsub w.1 u.1 v.1).2.1 ((hadd z.1 w.1 u.1).1 ▸ congrArg Prod.fst h))
              ((hsub w.2 u.2 v.2).2.1 ((hadd z.2 w.2 u.2).1 ▸ congrArg Prod.snd h))
          · exact fun h => hw_ne.2.2 <| Prod.ext
              ((hsub w.1 u.1 v.1).2.2 ((hadd z.1 w.1 u.1).1 ▸ congrArg Prod.fst h))
              ((hsub w.2 u.2 v.2).2.2 ((hadd z.2 w.2 u.2).1 ▸ congrArg Prod.snd h))
          · exact fun h => ht_ne.1 <| Prod.ext
              ((hsub _ u.1 v.1).1 ((hadd z.1 w.1 u.1).2 ▸ congrArg Prod.fst h))
              ((hsub _ u.2 v.2).1 ((hadd z.2 w.2 u.2).2 ▸ congrArg Prod.snd h))
          · exact fun h => ht_ne.2.1 <| Prod.ext
              ((hsub _ u.1 v.1).2.1 ((hadd z.1 w.1 u.1).2 ▸ congrArg Prod.fst h))
              ((hsub _ u.2 v.2).2.1 ((hadd z.2 w.2 u.2).2 ▸ congrArg Prod.snd h))
          · exact fun h => ht_ne.2.2 <| Prod.ext
              ((hsub _ u.1 v.1).2.2 ((hadd z.1 w.1 u.1).2 ▸ congrArg Prod.fst h))
              ((hsub _ u.2 v.2).2.2 ((hadd z.2 w.2 u.2).2 ▸ congrArg Prod.snd h))
        have h2 : (line z c ∩ line u v).Nonempty := by
          by_contra h2
          have hdisj2 : line z c ∩ line u v = ∅ := Set.not_nonempty_iff_eq_empty.mp h2
          have hdb := hdir b hzb_ne hdisj1
          have hdc := hdir c hzc hdisj2
          have hcmp : ∀ p q r : Fin 3,
              (p - r = q - r → p = q) ∧ (p - r = -(q - r) → p = -(r + q)) := by decide
          have hb_zc : b ∈ line z c := by
            rcases hdb with hb1 | hb1 <;> rcases hdc with hc1 | hc1
            · exfalso; exact hcb <| Prod.ext
                ((hcmp b.1 c.1 z.1).1 (congrArg Prod.fst (hb1.trans hc1.symm))).symm
                ((hcmp b.2 c.2 z.2).1 (congrArg Prod.snd (hb1.trans hc1.symm))).symm
            · have hneg : ∀ p q : Fin 3, p = -q → -p = q := by decide
              have hbc : b = thirdPt z c := Prod.ext
                ((hcmp b.1 c.1 z.1).2 (by rw [(Prod.mk.inj hb1).1]; exact (hneg _ _
                (Prod.mk.inj hc1).1).symm))
                ((hcmp b.2 c.2 z.2).2 (by rw [(Prod.mk.inj hb1).2]; exact (hneg _ _
                (Prod.mk.inj hc1).2).symm))
              exact (mem_line_iff_ag23 z c b).mpr (Or.inr (Or.inr ⟨hzc, hbc⟩))
            · have hbc : b = thirdPt z c := Prod.ext
                ((hcmp b.1 c.1 z.1).2 (by rw [(Prod.mk.inj hb1).1, (Prod.mk.inj hc1).1]))
                ((hcmp b.2 c.2 z.2).2 (by rw [(Prod.mk.inj hb1).2, (Prod.mk.inj hc1).2]))
              exact (mem_line_iff_ag23 z c b).mpr (Or.inr (Or.inr ⟨hzc, hbc⟩))
            · exfalso; exact hcb <| Prod.ext
                ((hcmp b.1 c.1 z.1).1 (congrArg Prod.fst (hb1.trans hc1.symm))).symm
                ((hcmp b.2 c.2 z.2).1 (congrArg Prod.snd (hb1.trans hc1.symm))).symm
          have hz_cb : z ∈ line c b := mem_line_left_of_mem hb_zc hcb
          exact hzb (isFlat_line o b c hc_ob b (refl_right o b) hz_cb)
        obtain ⟨a, ha1, ha2⟩ := h2
        have hac : a ≠ c := by
          intro h
          subst h
          have hb_oc : b ∈ line o c :=
            mem_line_left_of_mem (line_comm o b ▸ hc_ob) hco.symm
          exact hbL (isFlat_line u v o hoL c ha2 hb_oc)
        exact mem_lineUnion.mpr ⟨a, ha2, c, hc_ob,
          line_comm c a ▸ mem_line_left_of_mem ha1 hac.symm⟩

/-- `AG(2, 3)` is completely regular. -/
theorem isCompletelyRegular_ag23 : IsCompletelyRegular (Fin 3 × Fin 3) :=
  isCompletelyRegular_of_isAffine_of_isRegular isAffine_ag23 isRegular_ag23

/-- `AG(2, 3)` is not projective. -/
theorem not_isProjective_ag23 : ¬ IsProjective (Fin 3 × Fin 3) := by
  intro hProj
  have h0 : IsKParallel (Fin 3 × Fin 3) 0 := isKParallel_zero_iff_isProjective.mpr hProj
  have hL : IsLine (line ((0, 0) : Fin 3 × Fin 3) (1, 0)) := ⟨(0, 0), (1, 0), by decide, rfl⟩
  have hx : ((0, 1) : Fin 3 × Fin 3) ∉ line ((0, 0) : Fin 3 × Fin 3) (1, 0) := by
    change ag23L (0, 0) (0, 1) (1, 0) ≠ true; decide
  obtain ⟨Λ, hΛ, _⟩ := isPlayfair_ag23 Set.univ _ isPlane_univ_ag23 hL (Set.subset_univ _)
    (0, 1) ⟨Set.mem_univ _, hx⟩
  exact Cardinal.mk_ne_zero_iff.mpr ⟨Λ, hΛ⟩
    (h0 Set.univ _ isPlane_univ_ag23 hL (Set.subset_univ _) (0, 1) ⟨Set.mem_univ _, hx⟩)

/-- `AG(2, 3)` is not Boolean. -/
theorem not_isBoolean_ag23 : ¬ IsBoolean (Fin 3 × Fin 3) := by
  intro hB
  have h1 : line ((0, 0) : Fin 3 × Fin 3) (1, 0) ∩ line ((1, 1) : Fin 3 × Fin 3) (0, 1) = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    change ¬ (ag23L (0, 0) z (1, 0) = true ∧ ag23L (1, 1) z (0, 1) = true)
    revert z; decide
  have h2 : line ((1, 0) : Fin 3 × Fin 3) (1, 1) ∩ line ((0, 0) : Fin 3 × Fin 3) (0, 1) = ∅ := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    change ¬ (ag23L (1, 0) z (1, 1) = true ∧ ag23L (0, 0) z (0, 1) = true)
    revert z; decide
  have h3 := hB (0, 0) (1, 0) (1, 1) (0, 1) h1 h2
  have h22 : ((2, 2) : Fin 3 × Fin 3) ∈
      line ((0, 0) : Fin 3 × Fin 3) (1, 1) ∩ line ((1, 0) : Fin 3 × Fin 3) (0, 1) := by
    change ag23L (0, 0) (2, 2) (1, 1) = true ∧ ag23L (1, 0) (2, 2) (0, 1) = true
    decide
  exact Set.notMem_empty _ (h3 ▸ h22)

/-! ### Properties of `SpreadCompletion (Fin 3 × Fin 3)` (`PG(2, 3)`) -/

private lemma spreadCompletion_ag23_isProjective :
    letI := spreadCompletionLiner isCompletelyRegular_ag23.1
    IsProjective (SpreadCompletion (Fin 3 × Fin 3)) := by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  exact ((projective_tfae (X := SpreadCompletion (Fin 3 × Fin 3))).out 5 4).mp
    isCompletelyRegular_ag23.2

private lemma spreadCompletion_ag23_isPlane_univ :
    letI := spreadCompletionLiner isCompletelyRegular_ag23.1
    IsPlane (Set.univ : Set (SpreadCompletion (Fin 3 × Fin 3))) := by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  refine ⟨isFlat_univ, le_antisymm ?_ ?_⟩
  · -- `{(0,0), (1,0), (0,1)}` spans `Set.univ` in `SpreadCompletion (Fin 3 × Fin 3)`
    set a : SpreadCompletion (Fin 3 × Fin 3) := Sum.inl (0, 0)
    set b : SpreadCompletion (Fin 3 × Fin 3) := Sum.inl (1, 0)
    set c : SpreadCompletion (Fin 3 × Fin 3) := Sum.inl (0, 1)
    have huniv : flatHull ({a, b, c} : Set (SpreadCompletion (Fin 3 × Fin 3))) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun w => ?_
      have hX_sub : ∀ z : Fin 3 × Fin 3, Sum.inl z ∈ flatHull ({a, b, c} : Set _) := by
        have hF_X : IsFlat {z : Fin 3 × Fin 3 | Sum.inl z ∈ flatHull ({a, b, c} : Set _)} := by
          intro x hx y hy z hz
          exact isFlat_flatHull _ (Sum.inl x) hx (Sum.inl y) hy hz
        have hL : IsLine (line ((0, 0) : Fin 3 × Fin 3) (1, 0)) := ⟨(0, 0), (1, 0), by decide, rfl⟩
        have hx : ((0, 1) : Fin 3 × Fin 3) ∉ line ((0, 0) : Fin 3 × Fin 3) (1, 0) := by
          change ag23L (0, 0) (0, 1) (1, 0) ≠ true; decide
        have hsub : insert ((0, 1) : Fin 3 × Fin 3) (line ((0, 0) : Fin 3 × Fin 3) (1, 0)) ⊆
            {z : Fin 3 × Fin 3 | Sum.inl z ∈ flatHull ({a, b, c} : Set _)} := by
          rintro z (rfl | hz)
          · exact subset_flatHull _ (Or.inr (Or.inr rfl))
          · exact isFlat_flatHull _ a (subset_flatHull _ (Or.inl rfl))
              b (subset_flatHull _ (Or.inr (Or.inl rfl))) hz
        intro z
        exact flatHull_minimal hF_X hsub (flatHull_insert_line_eq_univ_ag23 hL hx ▸ Set.mem_univ z)
      rcases w with z | d
      · exact hX_sub z
      · obtain ⟨L, hL_spr, hd⟩ := d.2
        obtain ⟨u, v, huv, rfl⟩ := hL_spr.1
        have hd_mem : (Sum.inr d : SpreadCompletion (Fin 3 × Fin 3)) ∈
            line (Sum.inl u : SpreadCompletion (Fin 3 × Fin 3)) (Sum.inl v) := by
          change line u v ∈ d.1
          exact hd ▸ mem_parallelClass_self hL_spr.1
        exact isFlat_flatHull _ (Sum.inl u) (hX_sub u) (Sum.inl v) (hX_sub v) hd_mem
    rw [← huniv, rank_flatHull]
    exact (rank_le_mk _).trans (mk_triple_le_three a b c)
  · -- `{(0,0), (1,0), (0,1)}` is non-collinear in `SpreadCompletion (Fin 3 × Fin 3)`, so rank ≥ 3.
    have hL : IsLine (line (Sum.inl ((0, 0) : Fin 3 × Fin 3) : SpreadCompletion (Fin 3 × Fin 3))
        (Sum.inl (1, 0))) :=
      ⟨Sum.inl (0, 0), Sum.inl (1, 0), Sum.inl_injective.ne (by decide), rfl⟩
    have hx : (Sum.inl ((0, 1) : Fin 3 × Fin 3) : SpreadCompletion (Fin 3 × Fin 3)) ∉
        line (Sum.inl ((0, 0) : Fin 3 × Fin 3) : SpreadCompletion (Fin 3 × Fin 3))
          (Sum.inl (1, 0)) := by
      change ag23L (0, 0) (0, 1) (1, 0) ≠ true; decide
    exact (isPlane_flatHull_insert hL hx).2 ▸ rank_mono (Set.subset_univ _)

private lemma spreadCompletion_ag23_not_isBolyai :
    letI := spreadCompletionLiner isCompletelyRegular_ag23.1
    ¬ IsBolyai (SpreadCompletion (Fin 3 × Fin 3)) := by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  intro hB
  have hProj := spreadCompletion_ag23_isProjective
  have hPl := spreadCompletion_ag23_isPlane_univ
  have hL : IsLine (line (Sum.inl ((0, 0) : Fin 3 × Fin 3) : SpreadCompletion (Fin 3 × Fin 3))
      (Sum.inl (1, 0))) := ⟨_, _, Sum.inl_injective.ne (by decide), rfl⟩
  have hx : (Sum.inl ((0, 1) : Fin 3 × Fin 3) : SpreadCompletion (Fin 3 × Fin 3)) ∉
      line (Sum.inl ((0, 0) : Fin 3 × Fin 3) : SpreadCompletion (Fin 3 × Fin 3))
      (Sum.inl (1, 0)) := by
    change ag23L (0, 0) (0, 1) (1, 0) ≠ true; decide
  obtain ⟨Λ, hΛ, _, hΛsub⟩ := hB Set.univ _ hPl hL (Set.subset_univ _) (Sum.inl (0, 1))
    ⟨Set.mem_univ _, hx⟩
  obtain ⟨p, hpΛ, hpL⟩ := hProj.inter_nonempty_of_subset_plane hPl hΛ hL
    (Set.subset_univ _) (Set.subset_univ _)
  exact (hΛsub hpΛ).2 hpL

private lemma spreadCompletion_ag23_not_isHyperaffine :
    letI := spreadCompletionLiner isCompletelyRegular_ag23.1
    ¬ IsHyperaffine (SpreadCompletion (Fin 3 × Fin 3)) := by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  intro hH
  obtain ⟨_, _, h3⟩ :=
    spreadCompletion_isProjective_and_three_long_of_not_isProjective
      isCompletelyRegular_ag23 not_isProjective_ag23
  exact spreadCompletion_ag23_not_isBolyai
    (isBolyai_of_isLong_three_and_isHyperaffine h3 hH)

private lemma spreadCompletion_ag23_isBoolean :
    letI := spreadCompletionLiner isCompletelyRegular_ag23.1
    IsBoolean (SpreadCompletion (Fin 3 × Fin 3)) := by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  intro a b c d hab_cd hbc_ad
  exfalso
  have hProj := spreadCompletion_ag23_isProjective
  have hPl := spreadCompletion_ag23_isPlane_univ
  by_cases hab : a = b
  · subst hab
    exact Set.notMem_empty a (hbc_ad ▸ ⟨refl_left a c, refl_left a d⟩)
  · by_cases hcd : c = d
    · subst hcd
      exact Set.notMem_empty c (hbc_ad ▸ ⟨refl_right b c, refl_right a c⟩)
    · obtain ⟨p, hp1, hp2⟩ := hProj.inter_nonempty_of_subset_plane hPl
        ⟨a, b, hab, rfl⟩ ⟨c, d, hcd, rfl⟩ (Set.subset_univ _) (Set.subset_univ _)
      exact Set.notMem_empty p (hab_cd ▸ ⟨hp1, hp2⟩)

/-! ### Exercise 7.7.3: Non-completeness of the 9 properties -/

/-- **Exercise 7.7.3 (1).** `IsStronglyRegular` is not a complete property. -/
theorem not_isCompleteProperty_isStronglyRegular :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsStronglyRegular X) := fun h => by
  have hiff := h (Fin 3 × Fin 3) isCompletelyRegular_ag23
  exact not_isProjective_ag23
    (((projective_tfae (X := Fin 3 × Fin 3)).out 5 4).mp (hiff.mpr isCompletelyRegular_ag23.2))

/-- **Exercise 7.7.3 (2).** `IsModular` is not a complete property. -/
theorem not_isCompleteProperty_isModular :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsModular X) := fun h => by
  have hiff := h (Fin 3 × Fin 3) isCompletelyRegular_ag23
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  have hMod_bar : IsModular (SpreadCompletion (Fin 3 × Fin 3)) :=
    ((modular_char_tfae (X := SpreadCompletion (Fin 3 × Fin 3))).out 2 1).mp
      isCompletelyRegular_ag23.2
  exact not_isProjective_ag23
    (((modular_char_tfae (X := Fin 3 × Fin 3)).out 1 3).mp (hiff.mpr hMod_bar))

/-- **Exercise 7.7.3 (3).** `IsProjective` is not a complete property. -/
theorem not_isCompleteProperty_isProjective :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsProjective X) := fun h =>
  not_isProjective_ag23
    ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mpr spreadCompletion_ag23_isProjective)

/-- **Exercise 7.7.3 (4).** `IsAffine` is not a complete property. -/
theorem not_isCompleteProperty_isAffine :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsAffine X) := fun h => by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  exact spreadCompletion_ag23_not_isHyperaffine
    (isHyperaffine_of_isAffine ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mp isAffine_ag23))

/-- **Exercise 7.7.3 (5).** `IsHyperaffine` is not a complete property. -/
theorem not_isCompleteProperty_isHyperaffine :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsHyperaffine X) := fun h =>
  spreadCompletion_ag23_not_isHyperaffine
    ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mp isHyperaffine_ag23)

/-- **Exercise 7.7.3 (6).** `IsInjective` is not a complete property. -/
theorem not_isCompleteProperty_isInjective :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsInjective X) := fun h => by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  have h3 : IsLong (SpreadCompletion (Fin 3 × Fin 3)) 3 :=
    (spreadCompletion_isProjective_and_three_long_of_not_isProjective
      isCompletelyRegular_ag23 not_isProjective_ag23).2.2
  exact spreadCompletion_ag23_not_isHyperaffine
    (isHyperaffine_of_isLong_three_and_isInjective h3
      ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mp isInjective_ag23))

/-- **Exercise 7.7.3 (7).** `IsPlayfair` is not a complete property. -/
theorem not_isCompleteProperty_isPlayfair :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsPlayfair X) := fun h => by
  let := spreadCompletionLiner isCompletelyRegular_ag23.1
  exact spreadCompletion_ag23_not_isBolyai
    (isBolyai_of_isPlayfair ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mp isPlayfair_ag23))

/-- **Exercise 7.7.3 (8).** `IsBolyai` is not a complete property. -/
theorem not_isCompleteProperty_isBolyai :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsBolyai X) := fun h =>
  spreadCompletion_ag23_not_isBolyai
    ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mp (isBolyai_of_isPlayfair isPlayfair_ag23))

/-- **Exercise 7.7.3 (9).** `IsBoolean` is not a complete property. -/
theorem not_isCompleteProperty_isBoolean :
    ¬ IsCompleteProperty (fun (X : Type) _ => IsBoolean X) := fun h =>
  not_isBoolean_ag23
    ((h (Fin 3 × Fin 3) isCompletelyRegular_ag23).mpr spreadCompletion_ag23_isBoolean)

/-! ### Textbook erratum: `IsLobachevsky` IS complete -/

/-- In a Proclus liner, `IsLobachevsky` holds iff `rank Set.univ ≤ 2`. -/
private lemma isLobachevsky_iff_rank_le_two_of_isProclus {Y : Type _} [Liner Y]
    (hP : IsProclus Y) : IsLobachevsky Y ↔ rank (Set.univ : Set Y) ≤ 2 := by
  constructor
  · intro hL
    by_contra hgt
    push Not at hgt
    obtain ⟨P, hPplane⟩ : ∃ P : Set Y, IsPlane P := by
      -- Since `rank Set.univ > 2`, there is a line `L` and a point `x ∉ L`.
      have hne1 : ¬ (Set.univ : Set Y).Subsingleton := fun hsub =>
        not_le_of_gt hgt ((rank_le_mk _).trans
          ((Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub).trans (by norm_num)))
      obtain ⟨a, _, b, _, hab⟩ := Set.not_subsingleton_iff.mp hne1
      have hne_line : line a b ≠ Set.univ := fun heq =>
        not_le_of_gt hgt
          (heq ▸ le_of_eq ((isLine_iff_isFlat_and_rank_eq_two (line a b)).mp ⟨a, b, hab, rfl⟩).2)
      obtain ⟨c, hc⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hne_line)
      exact ⟨flatHull (insert c (line a b)), isPlane_flatHull_insert ⟨a, b, hab, rfl⟩ hc⟩
    obtain ⟨L, hLline, hLP, x, hxP, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hPplane
    obtain ⟨Λ₁, Λ₂, h₁, h₂, hne⟩ := hL P L hPplane hLline hLP x ⟨hxP, hxL⟩
    exact hne (hP P L hPplane hLline hLP x ⟨hxP, hxL⟩ h₁ h₂)
  · intro hle2 P L hPplane _ _ _ _
    exact absurd ((hPplane.2 ▸ rank_mono (Set.subset_univ P)).trans hle2) (by norm_num)

/-- **Erratum to Exercise 7.7.3.** Contrary to the exercise statement, `IsLobachevsky` is
actually a **complete** property: every completely regular liner `X` and its spread completion
are Proclus, so `IsLobachevsky` holds iff `rank ≤ 2`, which is preserved by `SpreadCompletion`. -/
theorem isCompleteProperty_isLobachevsky :
    IsCompleteProperty (fun (X : Type) _ => IsLobachevsky X) := by
  intro X _ hCR
  let := spreadCompletionLiner hCR.1
  have hProclusX : IsProclus X :=
    isProclus_of_isParaPlayfair (isParaPlayfair_of_isCompletelyRegular hCR)
  have hProclusBar : IsProclus (SpreadCompletion X) :=
    isProclus_of_isKHypoparallel_zero (isKHypoparallel_zero_of_isStronglyRegular hCR.2)
  dsimp only
  rw [isLobachevsky_iff_rank_le_two_of_isProclus hProclusX,
      isLobachevsky_iff_rank_le_two_of_isProclus hProclusBar]
  constructor
  · intro hle2
    by_cases hlt2 : rank (Set.univ : Set X) < 2
    · have : IsEmpty (Boundary X) := ⟨fun a => by
        obtain ⟨L, hL_spr, _⟩ := a.2
        have hL2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL_spr.1).2
        exact not_lt_of_ge (hL2 ▸ rank_mono (Set.subset_univ L)) hlt2⟩
      let e := spreadCompletionEquivSelfOfIsEmpty (X := X) hCR.1
      have himg : e '' (Set.univ : Set X) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y => ⟨e.invFun y, Set.mem_univ _, e.right_inv y⟩
      have heq : rank (Set.univ : Set (SpreadCompletion X)) = rank (Set.univ : Set X) := by
        simpa [himg] using e.rank_image (Set.univ : Set X)
      exact heq ▸ hle2
    · have hrk2 : rank (Set.univ : Set X) = 2 := le_antisymm hle2 (le_of_not_gt hlt2)
      obtain ⟨a, b, hab, hEq⟩ := (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, hrk2⟩
      have hsub : (Set.univ : Set (SpreadCompletion X)) ⊆
          line (Sum.inl a : SpreadCompletion X) (Sum.inl b) := by
        rintro (z | d) _
        · change z ∈ line a b; exact hEq ▸ Set.mem_univ z
        · change line a b ∈ d.1
          obtain ⟨L, hL_spr, hd⟩ := d.2
          have hL_rk : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL_spr.1).2
          have hL_eq : L = line a b := by
            rw [← hEq]
            exact hCR.1 L Set.univ (isFlat_of_isLine hL_spr.1) isFlat_univ (Set.subset_univ L)
              (hL_rk.trans hrk2.symm) (by rw [hL_rk]; simp) (by rw [hL_rk]; norm_num)
          exact hd ▸ hL_eq ▸ mem_parallelClass_self hL_spr.1
      exact (rank_mono hsub).trans (le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp
        ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), rfl⟩).2)
  · intro hle2
    by_contra hgt
    push Not at hgt
    have hne1 : ¬ (Set.univ : Set X).Subsingleton := fun hsub =>
      not_le_of_gt hgt ((rank_le_mk _).trans
        ((Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub).trans (by norm_num)))
    obtain ⟨a, _, b, _, hab⟩ := Set.not_subsingleton_iff.mp hne1
    have hne_line : line a b ≠ Set.univ := fun heq =>
      not_le_of_gt hgt
        (heq ▸ le_of_eq ((isLine_iff_isFlat_and_rank_eq_two (line a b)).mp ⟨a, b, hab, rfl⟩).2)
    obtain ⟨c, hc⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hne_line)
    have hL : IsLine (line (Sum.inl a : SpreadCompletion X) (Sum.inl b)) :=
      ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), rfl⟩
    have hc' : (Sum.inl c : SpreadCompletion X) ∉
        line (Sum.inl a : SpreadCompletion X) (Sum.inl b) := hc
    have hP := isPlane_flatHull_insert hL hc'
    exact absurd ((hP.2 ▸ rank_mono (Set.subset_univ _)).trans hle2) (by norm_num)

end Liner.Exercise773
