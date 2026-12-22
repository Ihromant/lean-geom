import Mathlib.Algebra.Group.Subgroup.Defs
import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Spread

/-!
# Dilations of Liners (Chapter 12, §12.1)

Formalizes the group structure on `LinerEquiv X X` (automorphisms of a liner `X`) and §12.1:
- `IsDilation` (Def 12.1.1)
- `dilSubgroup`, `dilSubgroup_normal` (Prop 12.1.2)
- `fixSet` and `IsDilation.apply_eq_self_of_not_mem_line` (Lem 12.1.3)
- `IsDilation.fixSet_subsingleton_of_ne_one` (Thm 12.1.4)
- `isPlayfair_of_isCompletelyRegular_of_exists_dilation_ne_one` (Prop 12.1.5, Claim 12.1.6)
- `IsTranslation`, `IsHomothety` (Def 12.1.8)
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-! ### Automorphism group of a liner -/

/-- Extensionality for `LinerEquiv`. -/
@[ext]
theorem LinerEquiv.ext {Y : Type u} [Liner Y] {A B : LinerEquiv X Y}
    (h : ∀ x : X, A x = B x) : A = B := by
  cases A
  cases B
  congr
  exact Equiv.ext h

/-- The group structure on `LinerEquiv X X` under composition `(A * B) x = A (B x)`. -/
instance instGroupLinerEquiv : Group (LinerEquiv X X) where
  one := ⟨Equiv.refl X, fun {_ _ _} => Iff.rfl⟩
  mul A B := ⟨B.toEquiv.trans A.toEquiv, fun {_ _ _} => by
    change L (A (B _)) (A (B _)) (A (B _)) ↔ L _ _ _
    exact A.map_L_iff.trans B.map_L_iff⟩
  inv A := A.symm
  mul_assoc A B C := LinerEquiv.ext fun _ => rfl
  one_mul A := LinerEquiv.ext fun _ => rfl
  mul_one A := LinerEquiv.ext fun _ => rfl
  inv_mul_cancel A := LinerEquiv.ext fun x => A.symm_apply_apply x

@[simp]
theorem LinerEquiv.one_apply (x : X) : (1 : LinerEquiv X X) x = x := rfl

@[simp]
theorem LinerEquiv.mul_apply (A B : LinerEquiv X X) (x : X) : (A * B) x = A (B x) := rfl

@[simp]
theorem LinerEquiv.inv_eq_symm (A : LinerEquiv X X) : A⁻¹ = A.symm := rfl

@[simp]
theorem LinerEquiv.inv_apply (A : LinerEquiv X X) (x : X) :
    (A⁻¹ : LinerEquiv X X) x = A.symm x := rfl

@[simp]
theorem LinerEquiv.one_image (S : Set X) : (1 : LinerEquiv X X) '' S = S :=
  Set.image_id S

theorem LinerEquiv.mul_image (A B : LinerEquiv X X) (S : Set X) :
    (A * B) '' S = A '' (B '' S) :=
  Set.image_comp A B S

theorem LinerEquiv.isFlatFun {Y : Type u} [Liner Y] (A : LinerEquiv X Y) : IsFlatFun A := by
  refine ⟨fun F hF => (A.isFlat_image_iff F).mpr hF, fun F hF => ?_⟩
  have hpre : A ⁻¹' F = A.symm '' F := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx => ⟨A x, hx, A.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ => by rw [← hyx, A.apply_symm_apply]; exact hy⟩
  rw [hpre]
  exact (A.symm.isFlat_image_iff F).mpr hF

theorem LinerEquiv.isParallel_image {Y : Type u} [Liner Y] (A : LinerEquiv X Y)
    {S T : Set X} (hpar : IsParallel S T) : IsParallel (A '' S) (A '' T) :=
  A.isFlatFun.isParallel_image hpar

/-! ### §12.1 Dilations -/

/-- Definition 12.1.1: An automorphism `A` of a liner `X` is a dilation if `A '' L ∥ L`
for every line `L` in `X`. -/
def IsDilation (A : LinerEquiv X X) : Prop :=
  ∀ L : Set X, IsLine L → IsParallel (A '' L) L

theorem isDilation_one : IsDilation (1 : LinerEquiv X X) := fun L _ => by
  rw [LinerEquiv.one_image]
  exact isParallel_refl L

theorem IsDilation.inv {A : LinerEquiv X X} (hA : IsDilation A) : IsDilation A⁻¹ := by
  intro L hL
  have hL' : IsLine (A.symm '' L) := (A.symm.isLine_image_iff L).mpr hL
  have hpar := hA (A.symm '' L) hL'
  rw [A.image_symm_image L] at hpar
  exact isParallel_symm hpar

theorem IsDilation.mul (hPA : IsProaffine X) (hReg : IsRegular X)
    {A B : LinerEquiv X X} (hA : IsDilation A) (hB : IsDilation B) :
    IsDilation (A * B) := by
  intro L hL
  have hBL : IsLine (B '' L) := (B.isLine_image_iff L).mpr hL
  have hABL : IsLine (A '' (B '' L)) := (A.isLine_image_iff (B '' L)).mpr hBL
  rw [LinerEquiv.mul_image]
  exact isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hABL hBL hL
    (hA (B '' L) hBL) (hB L hL)

theorem IsDilation.conj {D : LinerEquiv X X} (hD : IsDilation D) (A : LinerEquiv X X) :
    IsDilation (A * D * A⁻¹) := by
  intro L hL
  have hΛ : IsLine (A.symm '' L) := (A.symm.isLine_image_iff L).mpr hL
  have hpar : IsParallel (D '' (A.symm '' L)) (A.symm '' L) := hD (A.symm '' L) hΛ
  have hA := A.isParallel_image hpar
  rw [A.image_symm_image L] at hA
  simpa only [LinerEquiv.mul_image, LinerEquiv.inv_eq_symm] using hA

/-- Proposition 12.1.2 (part 1): In a proaffine regular liner `X`, the dilations form a
subgroup `dilSubgroup` of `LinerEquiv X X`. -/
def dilSubgroup (hPA : IsProaffine X) (hReg : IsRegular X) : Subgroup (LinerEquiv X X) where
  carrier := {A | IsDilation A}
  one_mem' := isDilation_one
  mul_mem' hA hB := IsDilation.mul hPA hReg hA hB
  inv_mem' hA := hA.inv

/-- Proposition 12.1.2 (part 2): `dilSubgroup` is a normal subgroup of `LinerEquiv X X`. -/
theorem dilSubgroup_normal (hPA : IsProaffine X) (hReg : IsRegular X) :
    (dilSubgroup hPA hReg).Normal where
  conj_mem _ hD A := hD.conj A

/-- The set of fixed points of a self-map `F : X → X`. -/
def fixSet (F : X → X) : Set X := {x : X | F x = x}

omit [Liner X] in
@[simp]
theorem mem_fixSet {F : X → X} {x : X} : x ∈ fixSet F ↔ F x = x := Iff.rfl

/-- Lemma 12.1.3: If a dilation `A` has two distinct fixed points `a, b`, then `A x = x`
for every `x ∉ line a b`. -/
theorem IsDilation.apply_eq_self_of_not_mem_line {A : LinerEquiv X X} (hA : IsDilation A)
    {a b x : X} (hab : a ≠ b) (ha : A a = a) (hb : A b = b) (hx : x ∉ line a b) :
    A x = x := by
  have hax : a ≠ x := fun h => hx (h ▸ (pair_subset_line a b (by simp)))
  have hbx : b ≠ x := fun h => hx (h ▸ (pair_subset_line a b (by simp)))
  have hL : IsLine (line a x) := ⟨a, x, hax, rfl⟩
  have hΛ : IsLine (line b x) := ⟨b, x, hbx, rfl⟩
  have hAL_eq : A '' line a x = line a x := by
    refine (isParallel_iff_eq_of_inter_nonempty
      ((A.isFlat_image_iff _).mpr (isFlat_line a x)) (isFlat_line a x) ?_).mp (hA _ hL)
    exact ⟨a, ⟨a, pair_subset_line a x (by simp), ha⟩, pair_subset_line a x (by simp)⟩
  have hAΛ_eq : A '' line b x = line b x := by
    refine (isParallel_iff_eq_of_inter_nonempty
      ((A.isFlat_image_iff _).mpr (isFlat_line b x)) (isFlat_line b x) ?_).mp (hA _ hΛ)
    exact ⟨b, ⟨b, pair_subset_line b x (by simp), hb⟩, pair_subset_line b x (by simp)⟩
  have hAxL : A x ∈ line a x := hAL_eq ▸ ⟨x, pair_subset_line a x (by simp), rfl⟩
  have hAxΛ : A x ∈ line b x := hAΛ_eq ▸ ⟨x, pair_subset_line b x (by simp), rfl⟩
  by_contra hne
  have hline : line a x = line b x := by
    rw [← line_eq_of_mem (pair_subset_line a x (by simp)) hAxL (Ne.symm hne),
      line_eq_of_mem (pair_subset_line b x (by simp)) hAxΛ (Ne.symm hne)]
  have haΛ : a ∈ line b x := hline ▸ pair_subset_line a x (by simp)
  exact hx (line_comm b a ▸ mem_line_right_of_mem haΛ hab.symm)

/-- Theorem 12.1.4 (contrapositive): A dilation of a liner of rank `≥ 3` with two distinct
fixed points is the identity. -/
theorem IsDilation.eq_one_of_two_fixed (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hA : IsDilation A) {a b : X} (hab : a ≠ b)
    (ha : A a = a) (hb : A b = b) : A = 1 := by
  have hne_univ : line a b ≠ Set.univ := by
    intro h
    have h2 : rank (line a b) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two (line a b)).mp ⟨a, b, hab, rfl⟩).2
    rw [h] at h2
    rw [h2] at hrk
    exact absurd hrk (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : X, c ∉ line a b := by
    by_contra h
    push Not at h
    exact hne_univ (Set.eq_univ_iff_forall.mpr h)
  have hc_fix : A c = c := hA.apply_eq_self_of_not_mem_line hab ha hb hc
  have hac : a ≠ c := fun h => hc (h ▸ pair_subset_line a b (by simp))
  ext x
  by_cases hx : x ∈ line a b
  · by_cases hxa : x = a
    · subst hxa; exact ha
    · have hxac : x ∉ line a c := by
        intro hmem
        have hline : line a c = line a b := by
          rw [← line_eq_of_mem (pair_subset_line a c (by simp)) hmem (Ne.symm hxa),
            line_eq_of_mem (pair_subset_line a b (by simp)) hx (Ne.symm hxa)]
        exact hc (hline ▸ pair_subset_line a c (by simp))
      exact hA.apply_eq_self_of_not_mem_line hac ha hc_fix hxac
  · exact hA.apply_eq_self_of_not_mem_line hab ha hb hx

/-- Theorem 12.1.4: Every non-identity dilation of a liner of rank `≥ 3` has at most one
fixed point. -/
theorem IsDilation.fixSet_subsingleton_of_ne_one
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A : LinerEquiv X X} (hA : IsDilation A) (hne : A ≠ 1) :
    (fixSet A).Subsingleton := by
  intro a ha b hb
  by_contra hab
  exact hne (hA.eq_one_of_two_fixed hrk hab ha hb)

/-- Claim 12.1.6: In a para-Playfair regular liner of rank `≥ 3`, if `D` is a dilation
with `D a ≠ a`, then `line a b` is a Bolyai line for every `b ∉ line a (D a)`. -/
theorem IsDilation.isBolyaiLine_of_not_mem_line_apply
    (hPP : IsParaPlayfair X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {D : LinerEquiv X X} (hD : IsDilation D) {a b : X}
    (ha : D a ≠ a) (hb : b ∉ line a (D a)) : IsBolyaiLine (line a b) := by
  have hab : a ≠ b := fun h => hb (h ▸ pair_subset_line a (D a) (by simp))
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hpar : IsParallel (D '' line a b) (line a b) := hD (line a b) hLab
  have hDL : IsLine (D '' line a b) := (D.isLine_image_iff _).mpr hLab
  have hne : D '' line a b ≠ line a b := by
    intro heq
    have hDa : D a ∈ line a b := heq ▸ ⟨a, pair_subset_line a b (by simp), rfl⟩
    have hline : line a (D a) = line a b := line_eq_of_mem (pair_subset_line a b (by simp))
      hDa (Ne.symm ha)
    exact hb (hline ▸ pair_subset_line a b (by simp))
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  have hpar' := (isParallel_lines_iff h3rk hDL hLab).mp hpar
  have hdisj : line a b ∩ (D '' line a b) = ∅ := by
    rw [Set.inter_comm]
    exact hpar'.2.resolve_left hne
  have hcop : Coplanar (line a b) (D '' line a b) :=
    ⟨hLab, hDL, by rw [Set.union_comm]; exact hpar'.1⟩
  exact (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg hrk hLab).mpr
    ⟨D '' line a b, hDL, hdisj, hcop⟩

/-- Proposition 12.1.5: If a completely regular liner `X` admits a non-identity dilation,
then `X` is Playfair. -/
theorem isPlayfair_of_isCompletelyRegular_of_exists_dilation_ne_one
    (hCR : IsCompletelyRegular X) (hD : ∃ D : LinerEquiv X X, IsDilation D ∧ D ≠ 1) :
    IsPlayfair X := by
  obtain ⟨hReg, hPP, hBB⟩ := isCompletelyRegular_iff.mp hCR
  have hProcl : IsProclus X := isProclus_of_isParaPlayfair hPP
  have h3rk : IsKRanked X 3 := hCR.1
  obtain ⟨D, hDil, hDne⟩ := hD
  refine (playfair_bolyai_tfae.out 3 1).mp (And.intro hProcl fun L hL => ?_)
  by_cases hLu : L = Set.univ
  · refine ⟨hL, fun x hx => ?_⟩
    exact absurd (Set.mem_univ x) (hLu ▸ hx)
  · obtain ⟨p, hp⟩ : ∃ p : X, p ∉ L := by
      by_contra h
      push Not at h
      exact hLu (Set.eq_univ_iff_forall.mpr h)
    have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      have hP : IsPlane (flatHull (insert p L)) := isPlane_flatHull_insert hL hp
      rw [← hP.2]
      exact rank_mono (Set.subset_univ _)
    obtain ⟨u, huL, v, hvL, huv⟩ := hL.exists_two_ne
    have hex_a : ∃ a ∈ L, D a ≠ a := by
      by_cases hu : D u = u
      · refine ⟨v, hvL, fun hv => huv ?_⟩
        exact hDil.fixSet_subsingleton_of_ne_one hrk hDne hu hv
      · exact ⟨u, huL, hu⟩
    obtain ⟨a, haL, hDa⟩ := hex_a
    by_cases hDaL : D a ∈ L
    · have hL_eq : L = line a (D a) := (hL.line_eq haL hDaL (Ne.symm hDa)).symm
      subst hL_eq
      have hB_ab : IsBolyaiLine (line a p) :=
        hDil.isBolyaiLine_of_not_mem_line_apply hPP hReg hrk hDa hp
      have hDL_eq : D '' line a (D a) = line a (D a) := by
        refine (isParallel_iff_eq_of_inter_nonempty
          ((D.isFlat_image_iff _).mpr (isFlat_line a (D a))) (isFlat_line a (D a)) ?_).mp
          (hDil _ hL)
        exact ⟨D a, ⟨a, pair_subset_line a (D a) (by simp), rfl⟩,
          pair_subset_line a (D a) (by simp)⟩
      have hDp_notL : D p ∉ line a (D a) := by
        intro hmem
        have hmem' : D p ∈ D '' line a (D a) := hDL_eq.symm ▸ hmem
        obtain ⟨q, hqL, hqeq⟩ := hmem'
        exact hp (D.injective hqeq ▸ hqL)
      have hB_aDp : IsBolyaiLine (line a (D p)) :=
        hDil.isBolyaiLine_of_not_mem_line_apply hPP hReg hrk hDa hDp_notL
      have hap : a ≠ p := fun h => hp (h ▸ pair_subset_line a (D a) (by simp))
      have haDp : a ≠ D p := fun h => hDp_notL (h ▸ pair_subset_line a (D a) (by simp))
      have hLap : IsLine (line a p) := ⟨a, p, hap, rfl⟩
      have hLaDp : IsLine (line a (D p)) := ⟨a, D p, haDp, rfl⟩
      have hDp_not_ap : D p ∉ line a p := by
        intro hmem
        have hpar := hDil (line a p) hLap
        have hDap_eq : D '' line a p = line a p := by
          refine (isParallel_iff_eq_of_inter_nonempty
            ((D.isFlat_image_iff _).mpr (isFlat_line a p)) (isFlat_line a p) ?_).mp hpar
          exact ⟨D p, ⟨p, pair_subset_line a p (by simp), rfl⟩, hmem⟩
        have hDa_ap : D a ∈ line a p := hDap_eq ▸ ⟨a, pair_subset_line a p (by simp), rfl⟩
        have hline : line a (D a) = line a p :=
          line_eq_of_mem (pair_subset_line a p (by simp)) hDa_ap (Ne.symm hDa)
        exact hp (hline ▸ pair_subset_line a p (by simp))
      have hconc : Concurrent (line a p) (line a (D p)) := by
        refine Concurrent.of_inter_nonempty_ne hLap hLaDp ?_
          ⟨a, pair_subset_line a p (by simp), pair_subset_line a (D p) (by simp)⟩
        intro heq
        exact hDp_not_ap (heq ▸ pair_subset_line a (D p) (by simp))
      have hLsub : line a (D a) ⊆ flatHull (line a p ∪ line a (D p)) := by
        have hpar := hDil (line a p) hLap
        have hDa_sub : D '' line a p ⊆ flatHull (insert (D p) (line a p)) :=
          hpar.1 (D p) ⟨p, pair_subset_line a p (by simp), rfl⟩
        have hDa_mem : D a ∈ flatHull (line a p ∪ line a (D p)) := by
          refine flatHull_mono ?_ (hDa_sub ⟨a, pair_subset_line a p (by simp), rfl⟩)
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx'
          · exact Or.inr (pair_subset_line a (D p) (by simp))
          · exact Or.inl hx'
        have ha_mem : a ∈ flatHull (line a p ∪ line a (D p)) :=
          subset_flatHull _ (Or.inl (pair_subset_line a p (by simp)))
        exact isFlat_flatHull _ a ha_mem (D a) hDa_mem
      exact hBB (line a p) (line a (D p)) hconc hB_ab hB_aDp (line a (D a)) hL hLsub
    · obtain ⟨b, hbL, hba⟩ := hL.exists_ne a
      have hb_not : b ∉ line a (D a) := by
        intro hmem
        have hline : line a b = line a (D a) :=
          line_eq_of_mem (pair_subset_line a (D a) (by simp)) hmem (Ne.symm hba)
        rw [hL.line_eq haL hbL (Ne.symm hba)] at hline
        exact hDaL (hline ▸ pair_subset_line a (D a) (by simp))
      rw [← hL.line_eq haL hbL (Ne.symm hba)]
      exact hDil.isBolyaiLine_of_not_mem_line_apply hPP hReg hrk hDa hb_not

/-- Definition 12.1.8 (1): An automorphism `A` is a translation if it is a dilation that is
either the identity or has no fixed points. -/
def IsTranslation (A : LinerEquiv X X) : Prop :=
  IsDilation A ∧ (A = 1 ∨ fixSet A = ∅)

/-- Definition 12.1.8 (2): An automorphism `A` is a homothety if it is a dilation that is
either the identity or has a unique fixed point. -/
def IsHomothety (A : LinerEquiv X X) : Prop :=
  IsDilation A ∧ (A = 1 ∨ ∃! o : X, A o = o)

theorem isTranslation_one : IsTranslation (1 : LinerEquiv X X) :=
  ⟨isDilation_one, Or.inl rfl⟩

theorem isHomothety_one : IsHomothety (1 : LinerEquiv X X) :=
  ⟨isDilation_one, Or.inl rfl⟩

theorem IsTranslation.isDilation {A : LinerEquiv X X} (hA : IsTranslation A) : IsDilation A :=
  hA.1

theorem IsHomothety.isDilation {A : LinerEquiv X X} (hA : IsHomothety A) : IsDilation A :=
  hA.1

theorem isDilation_iff_isTranslation_or_isHomothety
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) (A : LinerEquiv X X) :
    IsDilation A ↔ IsTranslation A ∨ IsHomothety A := by
  refine ⟨fun hA => ?_, fun h => h.elim IsTranslation.isDilation IsHomothety.isDilation⟩
  by_cases h1 : A = 1
  · exact Or.inl ⟨hA, Or.inl h1⟩
  · by_cases hfix : (fixSet A).Nonempty
    · obtain ⟨o, ho⟩ := hfix
      refine Or.inr ⟨hA, Or.inr ⟨o, ho, fun y hy => ?_⟩⟩
      exact hA.fixSet_subsingleton_of_ne_one hrk h1 hy ho
    · exact Or.inl ⟨hA, Or.inr (Set.not_nonempty_iff_eq_empty.mp hfix)⟩

end Liner
