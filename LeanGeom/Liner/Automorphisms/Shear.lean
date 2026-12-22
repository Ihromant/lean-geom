import LeanGeom.Liner.Automorphisms.Affine
import LeanGeom.Liner.Automorphisms.TranslationLiners

/-!
# Shear Liners (Chapter 12, §12.8)

Formalizes §12.8:
- `IsShearLiner` (Def 12.8.1)
- `IsHypershear.mul_isTranslation_and_comm` (Lem 12.8.3)
- `isTranslationLiner_of_isShearLiner_of_isPlayfair_plane` (Thm 12.8.2)
- `IsShearLiner.exists_equiv_map_pair` (Prop 12.8.6)
-/

universe u

open scoped Cardinal

namespace Liner

variable {X : Type u} [Liner X]

/-- Definition 12.8.1: A liner `X` is a shear liner if for every hyperplane `H ⊆ X` and
distinct points `x, y ∈ X \ H` with `line x y ∩ H = ∅`, there exists an automorphism `A` of `X`
such that `A x = y` and `fixSet A = H`. -/
def IsShearLiner (X : Type u) [Liner X] : Prop :=
  ∀ H : Set X, IsHyperplane H Set.univ → ∀ x y : X, x ∉ H → y ∉ H → x ≠ y →
    line x y ∩ H = ∅ → ∃ A : LinerEquiv X X, A x = y ∧ fixSet A = H

/-- Helper: a Playfair plane is 3-long, affine, regular, 3-ranked, and has rank 3. -/
private theorem playfair_plane_props (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) :
    IsLong X 3 ∧ IsAffine X ∧ IsRegular X ∧ IsKRanked X 3 ∧
      (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hProcl)).1
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := le_of_eq hPlane.symm
  have hcard2 : (2 : Cardinal.{u}) < #X := by
    have hle : rank (Set.univ : Set X) ≤ #X := by
      simpa only [Cardinal.mk_univ] using rank_le_mk (Set.univ : Set X)
    exact lt_of_lt_of_le (by norm_num) (hrk.trans hle)
  have hAffReg3 : IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
    ((playfair_tfae hcard2).out 1 2).mp hPlay
  have hReg : IsRegular X := by
    rw [isRegular_iff_isKRegular_rank_univ, hPlane]
    exact hAffReg3.2.1
  exact ⟨hAffReg3.2.2, hAffReg3.1, hReg, h3rk, hrk⟩

/-- Helper: in a Playfair plane, a subset `H` is a hyperplane iff it is a line. -/
private theorem isHyperplane_iff_isLine_of_isPlaneLiner (h3rk : IsKRanked X 3)
    (hPlane : IsPlaneLiner X) (H : Set X) : IsHyperplane H Set.univ ↔ IsLine H := by
  have hEx : HasKExchange X 3 := (isKRanked_iff_hasKExchange 3).mp h3rk
  constructor
  · intro hH
    have hrel1 : relRank H Set.univ = 1 := relRank_eq_one_of_isHyperplane hH
    have hadd : rank (Set.univ : Set X) = rank H + relRank H Set.univ :=
      rank_eq_add_relRank (flatHull_mono (Set.subset_univ H)) (by rw [hPlane]; exact hEx)
    rw [hPlane, hrel1] at hadd
    have hrk2 : rank H = 2 := by
      refine cardinal_add_right_cancel (c := 1) ?_ (Or.inl (by norm_num))
      rw [← hadd]; norm_num
    exact (isLine_iff_isFlat_and_rank_eq_two H).mpr ⟨hH.1, hrk2⟩
  · intro hL
    have h2 : rank H = 2 := ((isLine_iff_isFlat_and_rank_eq_two H).mp hL).2
    have hadd : rank (Set.univ : Set X) = rank H + relRank H Set.univ :=
      rank_eq_add_relRank (flatHull_mono (Set.subset_univ H)) (by rw [hPlane]; exact hEx)
    rw [hPlane, h2] at hadd
    have hrel1 : relRank H Set.univ = 1 := by
      refine cardinal_add_left_cancel (c := 2) ?_ (Or.inl (by norm_num))
      rw [← hadd]; norm_num
    exact isHyperplane_of_relRank_eq_one isFlat_univ (isFlat_of_isLine hL)
      (Set.subset_univ H) (by rw [hPlane]; exact h3rk) hrel1

/-- Helper: in a Playfair plane, if `A, B` are hypershears with `fixSet A ∩ fixSet B = ∅`,
then `A * B` is a translation whenever `a ∈ fixSet B`, `b ∈ fixSet A`, and
`IsParallel (line a b) (line (A a) (B b))`. -/
private theorem mul_isTranslation_of_isHypershear (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)
    {A B : LinerEquiv X X} (hA : IsHypershear A) (hB : IsHypershear B)
    (hdisj : fixSet A ∩ fixSet B = ∅) {a b : X} (haB : a ∈ fixSet B) (hbA : b ∈ fixSet A)
    (hpar_ab : IsParallel (line a b) (line (A a) (B b))) : IsTranslation (A * B) := by
  obtain ⟨h3, hAff, hReg, h3rk, hrk⟩ := playfair_plane_props hPlay hPlane
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have hAne1 : A ≠ 1 := fun h =>
    not_mem_of_inter_eq_empty hdisj (x := a) (by rw [h]; rfl) haB
  have hBne1 : B ≠ 1 := fun h =>
    not_mem_of_inter_eq_empty hdisj (x := b) hbA (by rw [h]; rfl)
  have hFixA_hyp : IsHyperplane (fixSet A) Set.univ :=
    hA.1.isHyperplane_fixSet_of_isAffine hAff hReg hrk hAne1
  have hFixB_hyp : IsHyperplane (fixSet B) Set.univ :=
    hB.1.isHyperplane_fixSet_of_isAffine hAff hReg hrk hBne1
  have hLA : IsLine (fixSet A) :=
    (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mp hFixA_hyp
  have hLB : IsLine (fixSet B) :=
    (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mp hFixB_hyp
  have hPar_of_disj : ∀ {S T : Set X}, IsLine S → IsLine T → (S = T ∨ S ∩ T = ∅) →
      IsParallel S T := fun hS hT h =>
    (isParallel_lines_iff h3rk hS hT).mpr
      ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane), h⟩
  have hpar_AB : IsParallel (fixSet A) (fixSet B) := hPar_of_disj hLA hLB (Or.inr hdisj)
  have hpar_moveA : ∀ x : X, A x ≠ x → IsParallel (line x (A x)) (fixSet A) := fun x hx => by
    have hsub := hA.2 x hx
    have hLx : IsLine (line x (A x)) := ⟨x, A x, hx.symm, rfl⟩
    refine ⟨hsub, ?_⟩
    have h2 : rank (line x (A x)) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLx).2
    have h2A : rank (fixSet A) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLA).2
    exact (isSubparallel_comm_of_rank_eq h3rk (by norm_num) (isFlat_line x (A x))
      hFixA_hyp.1 (h2.trans h2A.symm) (by rw [h2A]; norm_num)).mp hsub
  have hpar_moveB : ∀ x : X, B x ≠ x → IsParallel (line x (B x)) (fixSet A) := fun x hx => by
    have hsub := hB.2 x hx
    have hLx : IsLine (line x (B x)) := ⟨x, B x, hx.symm, rfl⟩
    have h2 : rank (line x (B x)) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLx).2
    have h2B : rank (fixSet B) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLB).2
    have hparB : IsParallel (line x (B x)) (fixSet B) :=
      ⟨hsub, (isSubparallel_comm_of_rank_eq h3rk (by norm_num) (isFlat_line x (B x))
        hFixB_hyp.1 (h2.trans h2B.symm) (by rw [h2B]; norm_num)).mp hsub⟩
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLx hLB hLA
      hparB (isParallel_symm hpar_AB)
  have ha_notA : a ∉ fixSet A := fun h => not_mem_of_inter_eq_empty hdisj h haB
  have hb_notB : b ∉ fixSet B := fun h => not_mem_of_inter_eq_empty hdisj hbA h
  have hAa_eq_B : line a (A a) = fixSet B := by
    have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨a, A a, Ne.symm ha_notA, rfl⟩ hLA hLB (hpar_moveA a ha_notA) hpar_AB
    exact (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) hFixB_hyp.1
      ⟨a, pair_subset_line _ _ (Or.inl rfl), haB⟩).mp hpar
  have hBb_eq_A : line b (B b) = fixSet A :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) hFixA_hyp.1
      ⟨b, pair_subset_line _ _ (Or.inl rfl), hbA⟩).mp (hpar_moveB b hb_notB)
  have hAa_B : A a ∈ fixSet B := hAa_eq_B ▸ pair_subset_line a (A a) (Or.inr rfl)
  have hBb_A : B b ∈ fixSet A := hBb_eq_A ▸ pair_subset_line b (B b) (Or.inr rfl)
  -- `A * B` is paracentral: every moved line of `A * B` is parallel to `fixSet A`.
  have hAB_move : ∀ x : X, (A * B) x ≠ x → IsParallel (line x ((A * B) x)) (fixSet A) := by
    intro x hx
    by_cases hBx : B x = x
    · have hAx : A x ≠ x := by simpa only [LinerEquiv.mul_apply, hBx] using hx
      simpa only [LinerEquiv.mul_apply, hBx] using hpar_moveA x hAx
    · by_cases hABx : A (B x) = B x
      · simpa only [LinerEquiv.mul_apply, hABx] using hpar_moveB x hBx
      · have hpar1 := hpar_moveB x hBx
        have hpar2 := hpar_moveA (B x) hABx
        have hpar12 := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          ⟨x, B x, Ne.symm hBx, rfl⟩ hLA ⟨B x, A (B x), Ne.symm hABx, rfl⟩
          hpar1 (isParallel_symm hpar2)
        have heq : line x (B x) = line (B x) (A (B x)) :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
            ⟨B x, pair_subset_line _ _ (Or.inr rfl), pair_subset_line _ _ (Or.inl rfl)⟩).mp hpar12
        have hline_eq : line x (A (B x)) = line x (B x) :=
          line_eq_of_mem (pair_subset_line _ _ (Or.inl rfl))
            (heq.symm ▸ pair_subset_line _ _ (Or.inr rfl)) hx.symm
        simpa only [LinerEquiv.mul_apply, hline_eq] using hpar1
  have hAB_para : IsParacentral (A * B) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, (A * B) x, hx.symm, rfl⟩ hLA ⟨y, (A * B) y, hy.symm, rfl⟩
      (hAB_move x hx) (isParallel_symm (hAB_move y hy))
  by_contra hNotTra
  have hAB_hyp : IsHyperfixed (A * B) := by
    rcases (isParacentral_iff_isTranslation_or_isHypershear_or_isHyperscale h3 hAff hReg hrk
      (A * B)).mp hAB_para with hT | hSh | hSc
    · exact absurd hT hNotTra
    · exact hSh.1
    · exact hSc.1
  have hAB_ne1 : A * B ≠ 1 := fun h => hNotTra (h ▸ isTranslation_one)
  have hFixAB_hyp : IsHyperplane (fixSet (A * B)) Set.univ :=
    hAB_hyp.isHyperplane_fixSet_of_isAffine hAff hReg hrk hAB_ne1
  have hLAB : IsLine (fixSet (A * B)) :=
    (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mp hFixAB_hyp
  have hdisj_B_AB : fixSet B ∩ fixSet (A * B) = ∅ := by
    ext o; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hoB hoAB
    have hoB' : B o = o := hoB
    have hoA : A o = o := by change A (B o) = o at hoAB; rwa [hoB'] at hoAB
    exact not_mem_of_inter_eq_empty hdisj hoA hoB
  have hdisj_A_AB : fixSet A ∩ fixSet (A * B) = ∅ := by
    ext o; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hoA hoAB
    have hoB : B o = o := A.injective (hoAB.trans hoA.symm)
    exact not_mem_of_inter_eq_empty hdisj hoA hoB
  have hpar_A_AB : IsParallel (fixSet A) (fixSet (A * B)) :=
    hPar_of_disj hLA hLAB (Or.inr hdisj_A_AB)
  have haBb_ne : a ≠ B b := fun h => not_mem_of_inter_eq_empty hdisj (h ▸ hBb_A) haB
  have hLaBb : IsLine (line a (B b)) := ⟨a, B b, haBb_ne, rfl⟩
  have hinter_B : ∃! p : X, p ∈ line a (B b) ∩ fixSet B := by
    refine ⟨a, ⟨pair_subset_line _ _ (Or.inl rfl), haB⟩, fun p ⟨hp1, hp2⟩ => ?_⟩
    by_contra hpa
    have hline : line a (B b) = fixSet B :=
      (line_eq_of_mem (pair_subset_line _ _ (Or.inl rfl)) hp1 (Ne.symm hpa)).symm.trans
        (hLB.line_eq haB hp2 (Ne.symm hpa))
    exact not_mem_of_inter_eq_empty hdisj hBb_A (hline ▸ pair_subset_line _ _ (Or.inr rfl))
  obtain ⟨o, ⟨ho_aBb, ho_AB⟩, _⟩ := proclus_postulate hProcl ⟨isFlat_univ, hPlane⟩ hLB hLAB hLaBb
    (Set.subset_univ _) (Set.subset_univ _) (Set.subset_univ _)
    (Set.disjoint_iff_inter_eq_empty.mpr hdisj_B_AB) hinter_B
  have ho_notA : o ∉ fixSet A := fun h => not_mem_of_inter_eq_empty hdisj_A_AB h ho_AB
  have hAo_AB : A o ∈ fixSet (A * B) := by
    have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨o, A o, Ne.symm ho_notA, rfl⟩ hLA hLAB (hpar_moveA o ho_notA) hpar_A_AB
    have heq : line o (A o) = fixSet (A * B) :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) hFixAB_hyp.1
        ⟨o, pair_subset_line _ _ (Or.inl rfl), ho_AB⟩).mp hpar
    exact heq ▸ pair_subset_line _ _ (Or.inr rfl)
  have hBAo : B (A o) = o := A.injective hAo_AB
  have hAo_AaBb : A o ∈ line (A a) (B b) := by
    have : A o ∈ A '' line a (B b) := ⟨o, ho_aBb, rfl⟩
    rwa [A.image_line a (B b), hBb_A] at this
  have hAo_ab : A o ∈ line a b := by
    have : B (A o) ∈ B '' line a b := by
      rw [hBAo, B.image_line a b, haB]; exact ho_aBb
    obtain ⟨z, hz, hzeq⟩ := this
    exact B.injective hzeq ▸ hz
  have hline_eq : line a b = line (A a) (B b) :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨A o, hAo_ab, hAo_AaBb⟩).mp hpar_ab
  have hAa_ab : A a ∈ line a b := hline_eq ▸ pair_subset_line _ _ (Or.inl rfl)
  have hab_eq_B : line a b = fixSet B := by
    rw [← line_eq_of_mem (pair_subset_line a b (Or.inl rfl)) hAa_ab (Ne.symm ha_notA)]
    exact hAa_eq_B
  exact not_mem_of_inter_eq_empty hdisj hbA (hab_eq_B ▸ pair_subset_line a b (Or.inr rfl))

/-- Lemma 12.8.3: Let `A, B` be two hypershears of a Playfair plane `X` with
`fixSet A ∩ fixSet B = ∅`. If `a ∈ fixSet B`, `b ∈ fixSet A`, and
`IsParallel (line a b) (line (A a) (B b))`, then `A * B = B * A` and `IsTranslation (A * B)`. -/
theorem IsHypershear.mul_isTranslation_and_comm (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X)
    {A B : LinerEquiv X X} (hA : IsHypershear A) (hB : IsHypershear B)
    (hdisj : fixSet A ∩ fixSet B = ∅) {a b : X} (haB : a ∈ fixSet B) (hbA : b ∈ fixSet A)
    (hpar_ab : IsParallel (line a b) (line (A a) (B b))) :
    A * B = B * A ∧ IsTranslation (A * B) := by
  obtain ⟨_, hAff, hReg, h3rk, hrk⟩ := playfair_plane_props hPlay hPlane
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have hAB : IsTranslation (A * B) :=
    mul_isTranslation_of_isHypershear hPlay hPlane hA hB hdisj haB hbA hpar_ab
  have hBA : IsTranslation (B * A) :=
    mul_isTranslation_of_isHypershear hPlay hPlane hB hA (by rw [Set.inter_comm]; exact hdisj)
      hbA haB (by rw [line_comm b a, line_comm (B b) (A a)]; exact hpar_ab)
  have hAne1 : A ≠ 1 := fun h =>
    not_mem_of_inter_eq_empty hdisj (x := a) (by rw [h]; rfl) haB
  have hBne1 : B ≠ 1 := fun h =>
    not_mem_of_inter_eq_empty hdisj (x := b) hbA (by rw [h]; rfl)
  have hLA : IsLine (fixSet A) := (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mp
    (hA.1.isHyperplane_fixSet_of_isAffine hAff hReg hrk hAne1)
  have hLB : IsLine (fixSet B) := (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mp
    (hB.1.isHyperplane_fixSet_of_isAffine hAff hReg hrk hBne1)
  have hpar_AB : IsParallel (fixSet A) (fixSet B) :=
    (isParallel_lines_iff h3rk hLA hLB).mpr
      ⟨(rank_mono (Set.subset_univ _)).trans (le_of_eq hPlane), Or.inr hdisj⟩
  have ha_notA : a ∉ fixSet A := fun h => not_mem_of_inter_eq_empty hdisj h haB
  have hsubA : IsSubparallel (line a (A a)) (fixSet A) := hA.2 a ha_notA
  have h2a : rank (line a (A a)) = 2 :=
    ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, A a, Ne.symm ha_notA, rfl⟩).2
  have h2A : rank (fixSet A) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLA).2
  have hpar_a : IsParallel (line a (A a)) (fixSet A) :=
    ⟨hsubA, (isSubparallel_comm_of_rank_eq h3rk (by norm_num) (isFlat_line _ _)
      (isFlat_of_isLine hLA) (h2a.trans h2A.symm) (by rw [h2A]; norm_num)).mp hsubA⟩
  have hpar_aB : IsParallel (line a (A a)) (fixSet B) :=
    isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨a, A a, Ne.symm ha_notA, rfl⟩ hLA hLB hpar_a hpar_AB
  have hAa_B : A a ∈ fixSet B :=
    ((isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_of_isLine hLB)
      ⟨a, pair_subset_line _ _ (Or.inl rfl), haB⟩).mp hpar_aB) ▸
      pair_subset_line a (A a) (Or.inr rfl)
  have heq_a : (A * B) a = (B * A) a := by
    change A (B a) = B (A a)
    rw [haB, hAa_B]
  exact ⟨hAB.eq_of_apply_eq hProcl hrk hBA heq_a, hAB⟩

/-- Theorem 12.8.2: Every shear Playfair plane is a translation liner. -/
theorem isTranslationLiner_of_isShearLiner_of_isPlayfair_plane
    (hShear : IsShearLiner X) (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) :
    IsTranslationLiner X := by
  obtain ⟨_, hAff, hReg, h3rk, hrk⟩ := playfair_plane_props hPlay hPlane
  intro a a'
  by_cases haa' : a = a'
  · subst haa'; exact ⟨1, isTranslation_one, rfl⟩
  have hLa : IsLine (line a a') := ⟨a, a', haa', rfl⟩
  have hLa_ne : line a a' ≠ Set.univ := by
    intro h
    have h2 : rank (line a a') = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hLa).2
    rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
  obtain ⟨b, hb_not⟩ : ∃ b : X, b ∉ line a a' := by
    by_contra h; push Not at h; exact hLa_ne (Set.eq_univ_iff_forall.mpr h)
  have hTri : IsTriangle a' a b := by
    have hP : IsPlane (flatHull (insert b (line a a'))) := isPlane_flatHull_insert hLa hb_not
    have heq : flatHull (insert b (line a a')) = flatHull ({a', a, b} : Set X) := by
      rw [← flatHull_pair a a', flatHull_insert_flatHull]
      congr 1; ext x; simp [or_comm, or_left_comm]
    rw [IsTriangle, ← rank_flatHull, ← heq]
    exact hP.2
  obtain ⟨b', hPara, _⟩ := (isPlayfair_iff_unique_parallelogram.mp hPlay).2.2 a' a b hTri
  have hdisj : line a a' ∩ line b b' = ∅ := by
    rw [line_comm a a']; exact hPara.inter_ab_cd
  have hbb' : b ≠ b' := hPara.isTriangle_bcd.ne_bc
  have hLb : IsLine (line b b') := ⟨b, b', hbb', rfl⟩
  have hHypA : IsHyperplane (line b b') Set.univ :=
    (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mpr hLb
  have hHypB : IsHyperplane (line a a') Set.univ :=
    (isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane _).mpr hLa
  have ha_notB : a ∉ line b b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (pair_subset_line a a' (Or.inl rfl)) h
  have ha'_notB : a' ∉ line b b' := fun h =>
    not_mem_of_inter_eq_empty hdisj (pair_subset_line a a' (Or.inr rfl)) h
  have hb'_notA : b' ∉ line a a' := fun h =>
    not_mem_of_inter_eq_empty hdisj h (pair_subset_line b b' (Or.inr rfl))
  obtain ⟨A, hAa, hFixA⟩ := hShear (line b b') hHypA a a' ha_notB ha'_notB haa' hdisj
  obtain ⟨B, hBb, hFixB⟩ := hShear (line a a') hHypB b b' hb_not hb'_notA hbb'
    (by rw [Set.inter_comm]; exact hdisj)
  have hA_sh : IsHypershear A := by
    have hA_hyp : IsHyperfixed A := ⟨line b b', hHypA, hFixA.symm.subset⟩
    rcases (isHyperfixed_iff_isHypershear_or_isHyperscale hAff hReg hrk A).mp hA_hyp with h | h
    · exact h
    · exfalso
      apply h.2 a (by rw [hFixA]; exact ha_notB)
      rw [hAa, hFixA, line_comm a a']; exact hPara.1.1
  have hB_sh : IsHypershear B := by
    have hB_hyp : IsHyperfixed B := ⟨line a a', hHypB, hFixB.symm.subset⟩
    rcases (isHyperfixed_iff_isHypershear_or_isHyperscale hAff hReg hrk B).mp hB_hyp with h | h
    · exact h
    · exfalso
      apply h.2 b (by rw [hFixB]; exact hb_not)
      rw [hBb, hFixB, line_comm a a']; exact hPara.1.2
  have hT : IsTranslation (A * B) :=
    (hA_sh.mul_isTranslation_and_comm hPlay hPlane hB_sh
      (by rw [hFixA, hFixB, Set.inter_comm]; exact hdisj)
      (hFixB ▸ pair_subset_line a a' (Or.inl rfl))
      (hFixA ▸ pair_subset_line b b' (Or.inl rfl))
      (by rw [hAa, hBb]; exact hPara.2.2.1)).2
  refine ⟨A * B, hT, ?_⟩
  change A (B a) = a'
  have hBa : B a = a := by
    have h : a ∈ fixSet B := hFixB.symm ▸ pair_subset_line a a' (Or.inl rfl)
    exact h
  rw [hBa, hAa]

/-- Proposition 12.8.6: In a shear Playfair plane `X`, for any `x ≠ y` and `x' ≠ y'`, there
exists an automorphism `A` of `X` such that `A x = x'` and `A y = y'`. -/
theorem IsShearLiner.exists_equiv_map_pair (hShear : IsShearLiner X) (hPlay : IsPlayfair X)
    (hPlane : IsPlaneLiner X) {x y x' y' : X} (hxy : x ≠ y) (hxy' : x' ≠ y') :
    ∃ A : LinerEquiv X X, A x = x' ∧ A y = y' := by
  obtain ⟨h3, _, _, h3rk, hrk⟩ := playfair_plane_props hPlay hPlane
  have hTr : IsTranslationLiner X :=
    isTranslationLiner_of_isShearLiner_of_isPlayfair_plane hShear hPlay hPlane
  obtain ⟨T, _, hTx⟩ := hTr x x'
  let z : X := T y
  have hx'z : x' ≠ z := fun h => hxy (T.injective (hTx.trans h))
  have hL1_ne : line x' z ≠ Set.univ := by
    intro h
    have h2 : rank (line x' z) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x', z, hx'z, rfl⟩).2
    rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
  have hL2_ne : line x' y' ≠ Set.univ := by
    intro h
    have h2 : rank (line x' y') = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x', y', hxy', rfl⟩).2
    rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
  obtain ⟨z', hz'_not1, hz'_not2⟩ :=
    exists_not_mem_two_proper_flats h3 (isFlat_line x' z) (isFlat_line x' y') hL1_ne hL2_ne
  have hzz' : z ≠ z' := fun h => hz'_not1 (h ▸ pair_subset_line x' z (Or.inr rfl))
  have hz'y' : z' ≠ y' := fun h => hz'_not2 (h ▸ pair_subset_line x' y' (Or.inr rfl))
  have hx'_not_zz' : x' ∉ line z z' := fun h =>
    hz'_not1 (line_comm z x' ▸ mem_line_right_of_mem h hx'z.symm)
  have hx'_not_z'y' : x' ∉ line z' y' := fun h =>
    hz'_not2 (line_comm y' x' ▸ mem_line_left_of_mem h hxy'.symm)
  obtain ⟨L, ⟨hL, hx'L, hparL⟩, _⟩ :=
    existsUnique_parallel_line_of_isPlayfair hPlay ⟨z, z', hzz', rfl⟩ hx'_not_zz'
  obtain ⟨L', ⟨hL', hx'L', hparL'⟩, _⟩ :=
    existsUnique_parallel_line_of_isPlayfair hPlay ⟨z', y', hz'y', rfl⟩ hx'_not_z'y'
  have hdisjL : line z z' ∩ L = ∅ := by
    rw [Set.inter_comm]
    exact ((isParallel_lines_iff h3rk hL ⟨z, z', hzz', rfl⟩).mp hparL).2.resolve_left
      (fun heq => hx'_not_zz' (heq ▸ hx'L))
  have hdisjL' : line z' y' ∩ L' = ∅ := by
    rw [Set.inter_comm]
    exact ((isParallel_lines_iff h3rk hL' ⟨z', y', hz'y', rfl⟩).mp hparL').2.resolve_left
      (fun heq => hx'_not_z'y' (heq ▸ hx'L'))
  have hz_notL : z ∉ L := fun h =>
    not_mem_of_inter_eq_empty hdisjL (pair_subset_line z z' (Or.inl rfl)) h
  have hz'_notL : z' ∉ L := fun h =>
    not_mem_of_inter_eq_empty hdisjL (pair_subset_line z z' (Or.inr rfl)) h
  have hz'_notL' : z' ∉ L' := fun h =>
    not_mem_of_inter_eq_empty hdisjL' (pair_subset_line z' y' (Or.inl rfl)) h
  have hy'_notL' : y' ∉ L' := fun h =>
    not_mem_of_inter_eq_empty hdisjL' (pair_subset_line z' y' (Or.inr rfl)) h
  obtain ⟨S, hSz, hFixS⟩ := hShear L
    ((isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane L).mpr hL) z z' hz_notL hz'_notL hzz'
    hdisjL
  obtain ⟨S', hS'z', hFixS'⟩ := hShear L'
    ((isHyperplane_iff_isLine_of_isPlaneLiner h3rk hPlane L').mpr hL') z' y' hz'_notL' hy'_notL'
    hz'y' hdisjL'
  have hSx' : S x' = x' := by have h : x' ∈ fixSet S := hFixS.symm ▸ hx'L; exact h
  have hS'x' : S' x' = x' := by have h : x' ∈ fixSet S' := hFixS'.symm ▸ hx'L'; exact h
  refine ⟨S' * S * T, ?_, ?_⟩
  · change S' (S (T x)) = x'; rw [hTx, hSx', hS'x']
  · change S' (S (T y)) = y'; rw [hSz, hS'z']

end Liner
