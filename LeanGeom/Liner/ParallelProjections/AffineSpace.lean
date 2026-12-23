import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Playfair
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Spread

/-!
# Affine Spaces and Direction Projections (Chapter 13, §13.1)

This file formalizes Section 13.1 of the textbook:
- `IsAffineSpace` (Definition 13.1.1) and basic accessors;
- First-order axiomatization of affine spaces (Theorem 13.1.2, Remark 13.1.3);
- Existence of a third parallel line disjoint from two parallel lines (Proposition 13.1.4);
- Direction lines `dirLine x d` ($\overline{x\delta}$) and direction subparallelity
  `IsDirSubparallel d A`;
- The flat relation `dirProjRel A B d` and its properties (Claim 13.1.6, Proposition 13.1.5).
-/

open Cardinal

namespace Liner

section AffineSpace

variable {X : Type u} [Liner X]

/-- **Definition 13.1.1.** An *affine space* is any 3-long affine regular liner of rank `≥ 3`. -/
def IsAffineSpace (X : Type u) [Liner X] : Prop :=
  IsLong X 3 ∧ IsAffine X ∧ IsRegular X ∧ (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)

lemma IsAffineSpace.isLong_three (h : IsAffineSpace X) : IsLong X 3 := h.1
lemma IsAffineSpace.isAffine (h : IsAffineSpace X) : IsAffine X := h.2.1
lemma IsAffineSpace.isRegular (h : IsAffineSpace X) : IsRegular X := h.2.2.1
lemma IsAffineSpace.three_le_rank (h : IsAffineSpace X) :
    (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := h.2.2.2

lemma IsAffineSpace.isProaffine (h : IsAffineSpace X) : IsProaffine X :=
  isProaffine_of_isAffine h.isAffine

lemma IsAffineSpace.isRanked (h : IsAffineSpace X) : IsRanked X :=
  (isRanked_and_hasExchange_of_isProregular
    (isProregular_and_isWeaklyRegular_of_isRegular h.isRegular).1).1

lemma IsAffineSpace.isKRanked_three (h : IsAffineSpace X) : IsKRanked X 3 :=
  h.isRanked.isKRanked 3

lemma IsAffineSpace.isPlayfair (h : IsAffineSpace X) : IsPlayfair X := by
  have hcard : (2 : Cardinal.{u}) < #X := by
    have h1 : (3 : Cardinal.{u}) ≤ #X := by
      calc (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := h.three_le_rank
        _ ≤ #(Set.univ : Set X) := rank_le_mk _
        _ = #X := mk_univ
    have h2 : (2 : Cardinal.{u}) < 3 := by norm_num
    exact lt_of_lt_of_le h2 h1
  have h3reg : IsKRegular X 3 := isRegular_iff_forall_isKRegular.mp h.isRegular 3
  exact ((playfair_tfae hcard).out 2 1).mp (And.intro h.isAffine (And.intro h3reg h.isLong_three))

lemma IsAffineSpace.isSpreadingLine (h : IsAffineSpace X) {L : Set X} (hL : IsLine L) :
    IsSpreadingLine L :=
  (isRegular_and_isPlayfair_iff_isKRanked_three_and_forall_isSpreadingLine.mp
    ⟨h.isRegular, h.isPlayfair⟩).2 L hL

end AffineSpace

section FirstOrder

/-- **Theorem 13.1.2.** First-order axiomatization of affine spaces. -/
theorem exists_affineSpace_iff {Y : Type u} (R : Y → Y → Y → Prop) :
    (∃ inst : Liner Y, inst.L = R ∧ @IsAffineSpace Y inst) ↔
      (∀ x y : Y, R x y x → x = y) ∧
      (∀ x y : Y, R x x y ∧ R x y y) ∧
      (∀ a b x y : Y, R a x b → R a y b → x ≠ y → R x a y ∧ R x b y) ∧
      (∀ o a b u v x y z : Y, R o v u → R a x v → R b y u → R x z y →
        ∃ s t c w : Y, R a s o ∧ R b t o ∧ R s c t ∧ R o w u ∧ R c z w) ∧
      (∀ o x y p : Y, R x p y → ¬ R o p x →
        ∃ u : Y, R o u y ∧ ∀ v : Y, R o v y → (u ≠ v ↔ ∃ a : Y, R v a p ∧ R o a x)) ∧
      (∃ x y u v : Y, x ≠ u ∧ u ≠ y ∧ R x u y ∧ ¬ R x v y) := by
  constructor
  · rintro ⟨inst, rfl, hAffSp⟩
    let : Liner Y := inst
    refine ⟨fun x y h => Liner.identity h, fun x y => Liner.refl x y,
      fun a b x y h1 h2 hne => Liner.exchange h1 h2 hne, ?_, ?_, ?_⟩
    · exact ((isRegular_iff_isKRegular_four_and_AR.2).mp
        ((isRegular_iff_isKRegular_four_and_AR.1).mp hAffSp.isRegular))
    · intro o x y p hxp hnop
      obtain ⟨u, hu, huv⟩ := hAffSp.isAffine o x y p ⟨hxp, hnop⟩
      refine ⟨u, hu, fun v hv => ?_⟩
      have hiff := huv v hv
      constructor
      · intro hne
        have hne_emp : line v p ∩ line o x ≠ ∅ := fun hemp => hne (hiff.mpr hemp)
        obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hne_emp
        exact ⟨a, ha.1, ha.2⟩
      · rintro ⟨a, ha1, ha2⟩ heq
        have hemp := hiff.mp heq
        exact not_mem_of_inter_eq_empty hemp ha1 ha2
    · obtain ⟨L, hL, _, v, _, hvL⟩ :=
        exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
      obtain ⟨x, hxL, y, hyL, hxy⟩ := hL.exists_two_ne
      rw [← hL.line_eq hxL hyL hxy] at hvL
      obtain ⟨u, hu, hux, huy⟩ := hAffSp.isLong_three.exists_third_point hxy
      exact ⟨x, y, u, v, hux.symm, huy, hu, hvL⟩
  · rintro ⟨hIL, hRL, hEL, hAR, hAF, x, y, u, v, hxu, huy, hxuy, hnxvy⟩
    let inst : Liner Y :=
      { L := R
        identity := fun h => hIL _ _ h
        refl := hRL
        exchange := fun h1 h2 hne => hEL _ _ _ _ h1 h2 hne }
    let : Liner Y := inst
    have hReg : IsRegular Y :=
      (isRegular_iff_isKRegular_four_and_AR.1).mpr
        ((isRegular_iff_isKRegular_four_and_AR.2).mpr hAR)
    have hAff : IsAffine Y := by
      intro o a b p ⟨hpa, hpoa⟩
      obtain ⟨w, hw, hwf⟩ := hAF o a b p hpa hpoa
      refine ⟨w, hw, fun q hq => ?_⟩
      constructor
      · rintro rfl
        by_contra hne
        obtain ⟨t, ht1, ht2⟩ := Set.nonempty_iff_ne_empty.mpr hne
        exact ((hwf w hw).mpr ⟨t, ht1, ht2⟩) rfl
      · intro hemp
        by_contra hne
        obtain ⟨t, ht1, ht2⟩ := (hwf q hq).mp hne
        exact not_mem_of_inter_eq_empty hemp ht1 ht2
    have hxy : x ≠ y := by
      rintro rfl
      exact hxu (Liner.identity hxuy)
    have h3long : IsLong Y 3 := by
      obtain ⟨μ, h2⟩ := isKBalanced_two_of_isAffine hAff
      have hμ : (3 : Cardinal.{u}) ≤ μ := by
        rw [← h2.mk_line_pair hxy]
        have hsub : ({x, u, y} : Set Y) ⊆ line x y := by
          intro z hz
          rcases hz with rfl | rfl | rfl
          · exact refl_left z y
          · exact hxuy
          · exact refl_right x z
        calc (3 : Cardinal.{u}) = #({x, u, y} : Set Y) :=
              (mk_triple_eq_three hxu hxy huy).symm
          _ ≤ #(line x y) := mk_le_mk_of_subset hsub
      intro S hS
      rw [h2.mk_line hS]
      exact hμ
    have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set Y) := by
      have hP : IsPlane (flatHull (insert v (line x y))) :=
        isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hnxvy
      calc (3 : Cardinal.{u}) = rank (flatHull (insert v (line x y))) := hP.2.symm
        _ ≤ rank (Set.univ : Set Y) := rank_mono (Set.subset_univ _)
    exact ⟨inst, rfl, h3long, hAff, hReg, hrk3⟩

/-- **Remark 13.1.3.** For a 4-long affine liner of rank `≥ 3`, regularity is automatic
by Theorem 4.1.1. -/
theorem isAffineSpace_of_isLong_four {X : Type u} [Liner X]
    (h4 : IsLong X 4) (hAff : IsAffine X)
    (hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : IsAffineSpace X := by
  have h3 : IsLong X 3 := fun L hL => le_trans (by norm_num) (h4 L hL)
  exact ⟨h3, hAff, (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).2, hrk3⟩

end FirstOrder

section ParallelThirdLine

variable {X : Type u} [Liner X]

/-- **Proposition 13.1.4.** For any parallel lines `L, L'` in an affine space `X`,
there exists a line `L''` in `X` such that `L'' ∥ L` and `L'' ∩ (L ∪ L') = ∅`. -/
theorem exists_parallel_line_disjoint_union (hAffSp : IsAffineSpace X)
    {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hpar : IsParallel L L') :
    ∃ L'' : Set X, IsLine L'' ∧ IsParallel L'' L ∧ L'' ∩ (L ∪ L') = ∅ := by
  classical
  have hx_ex : ∃ x : X, x ∉ L ∪ L' := by
    by_contra hall
    push Not at hall
    let ℱ : Finset (Set X) := {L, L'}
    have hcov : (Set.univ : Set X) ⊆ ⋃ F ∈ ℱ, F := by
      intro x _
      rcases hall x with hxL | hxL'
      · exact Set.mem_biUnion (Finset.mem_insert_self L {L'}) hxL
      · exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_singleton_self L')) hxL'
    have hℱne : ℱ.Nonempty := ⟨L, Finset.mem_insert_self L {L'}⟩
    have hℱflat : ∀ F ∈ ℱ, IsFlat F := by
      intro F hF
      rcases Finset.mem_insert.mp hF with rfl | hF'
      · exact isFlat_of_isLine hL
      · rw [Finset.mem_singleton.mp hF']
        exact isFlat_of_isLine hL'
    have hcard : ℱ.card ≤ 2 := Finset.card_le_two
    have hLong : IsLong X ((ℱ.card + 1 : ℕ) : Cardinal.{u}) := fun S hS =>
      le_trans (Nat.cast_le.mpr (Nat.add_le_add_right hcard 1)) (hAffSp.isLong_three S hS)
    obtain ⟨F, hF, hsub⟩ :=
      exists_subset_of_subset_biUnion_flats isFlat_univ hℱne hℱflat hcov hLong
    have hFuniv : F = Set.univ := Set.eq_univ_of_univ_subset hsub
    have hrkF : rank F = 2 := by
      rcases Finset.mem_insert.mp hF with rfl | hF'
      · exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
      · rw [Finset.mem_singleton.mp hF']
        exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL').2
    rw [hFuniv] at hrkF
    have hle := hAffSp.three_le_rank
    rw [hrkF] at hle
    exact absurd hle (by norm_num)
  obtain ⟨x, hx⟩ := hx_ex
  have hxL : x ∉ L := fun h => hx (Or.inl h)
  have hxL' : x ∉ L' := fun h => hx (Or.inr h)
  obtain ⟨L'', ⟨hL'', hxL'', hparL''⟩, _⟩ :=
    existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hxL
  have hparL''L' : IsParallel L'' L' :=
    isParallel_trans_lines_of_isProaffine_of_isRegular
      hAffSp.isProaffine hAffSp.isRegular hL'' hL hL' hparL'' hpar
  have hdisj1 : L'' ∩ L = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL'') (isFlat_of_isLine hL)
      (Set.nonempty_iff_ne_empty.mpr hne)).mp hparL''
    exact hxL (heq ▸ hxL'')
  have hdisj2 : L'' ∩ L' = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL'') (isFlat_of_isLine hL')
      (Set.nonempty_iff_ne_empty.mpr hne)).mp hparL''L'
    exact hxL' (heq ▸ hxL'')
  refine ⟨L'', hL'', hparL'', ?_⟩
  rw [Set.inter_union_distrib_left, hdisj1, hdisj2, Set.union_empty]

end ParallelThirdLine

section DirectionLines

variable {X : Type u} [Liner X]

/-- For a point `x : X` and a direction `d : Boundary X`, `dirLine x d` ($\overline{x\delta}$)
is the unique line in `d.1` containing `x`. -/
noncomputable def dirLine (x : X) (d : Boundary X) : Set X :=
  Classical.choose (d.existsUnique_line x)

lemma dirLine_mem (x : X) (d : Boundary X) : dirLine x d ∈ d.1 :=
  (Classical.choose_spec (d.existsUnique_line x)).1.1

lemma mem_dirLine (x : X) (d : Boundary X) : x ∈ dirLine x d :=
  (Classical.choose_spec (d.existsUnique_line x)).1.2

lemma dirLine_isLine (x : X) (d : Boundary X) : IsLine (dirLine x d) :=
  d.isSpread.1 _ (dirLine_mem x d)

lemma dirLine_eq_of_mem {x : X} {d : Boundary X} {L : Set X}
    (hLd : L ∈ d.1) (hxL : x ∈ L) : dirLine x d = L :=
  ((Classical.choose_spec (d.existsUnique_line x)).2 L ⟨hLd, hxL⟩).symm

lemma dirLine_eq_iff {x y : X} {d : Boundary X} :
    dirLine x d = dirLine y d ↔ y ∈ dirLine x d := by
  constructor
  · intro h
    rw [h]
    exact mem_dirLine y d
  · intro hy
    exact (dirLine_eq_of_mem (dirLine_mem x d) hy).symm

lemma dirLine_isParallel (x y : X) (d : Boundary X) :
    IsParallel (dirLine x d) (dirLine y d) := by
  have hmem : dirLine x d ∈ parallelClass (dirLine y d) := by
    rw [d.parallelClass_eq (dirLine_mem y d)]
    exact dirLine_mem x d
  exact hmem.2

/-- A direction `d : Boundary X` is *subparallel* to a flat `A ⊆ X` if every line in `d`
is subparallel to `A`. -/
def IsDirSubparallel (d : Boundary X) (A : Set X) : Prop :=
  ∀ L ∈ d.1, IsSubparallel L A

lemma isDirSubparallel_iff_exists_isSubparallel (hPA : IsProaffine X) (hReg : IsRegular X)
    {d : Boundary X} {A : Set X} (hA : IsFlat A) :
    IsDirSubparallel d A ↔ ∃ L ∈ d.1, IsSubparallel L A := by
  constructor
  · intro h
    obtain ⟨x⟩ := d.nonempty_carrier
    exact ⟨dirLine x d, dirLine_mem x d, h _ (dirLine_mem x d)⟩
  · rintro ⟨L, hLd, hLA⟩ M hMd
    have hMparL : IsParallel M L := by
      have hmem : M ∈ parallelClass L := by
        rw [d.parallelClass_eq hLd]
        exact hMd
      exact hmem.2
    exact isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
      (isFlat_of_isLine (d.isSpread.1 M hMd))
      (isFlat_of_isLine (d.isSpread.1 L hLd))
      hA hMparL.1 hLA

lemma isDirSubparallel_iff_exists_subset (hPA : IsProaffine X) (hReg : IsRegular X)
    {d : Boundary X} {A : Set X} (hA : IsFlat A) (hAne : A.Nonempty) :
    IsDirSubparallel d A ↔ ∃ L ∈ d.1, L ⊆ A := by
  rw [isDirSubparallel_iff_exists_isSubparallel hPA hReg hA]
  constructor
  · rintro ⟨L, hLd, hLA⟩
    obtain ⟨a, ha⟩ := hAne
    have hpar : IsParallel (dirLine a d) L := by
      have hmem : dirLine a d ∈ parallelClass L := by
        rw [d.parallelClass_eq hLd]
        exact dirLine_mem a d
      exact hmem.2
    have hsub : IsSubparallel (dirLine a d) A :=
      isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
        (isFlat_of_isLine (dirLine_isLine a d))
        (isFlat_of_isLine (d.isSpread.1 L hLd))
        hA hpar.1 hLA
    have hsubA : dirLine a d ⊆ A :=
      (isSubparallel_iff_subset_of_inter_nonempty hA ⟨a, mem_dirLine a d, ha⟩).mp hsub
    exact ⟨dirLine a d, dirLine_mem a d, hsubA⟩
  · rintro ⟨L, hLd, hLA⟩
    exact ⟨L, hLd, isSubparallel_of_subset hLA⟩

/-- The relation `F := {(x, y) ∈ A × B : dirLine x d = dirLine y d}` from Proposition 13.1.5. -/
def dirProjRel (A B : Set X) (d : Boundary X) : Set (X × X) :=
  {p : X × X | p.1 ∈ A ∧ p.2 ∈ B ∧ dirLine p.1 d = dirLine p.2 d}

lemma relInv_dirProjRel (A B : Set X) (d : Boundary X) :
    relInv (dirProjRel A B d) = dirProjRel B A d := by
  ext ⟨x, y⟩
  simp only [relInv, dirProjRel, Set.mem_ofPred_eq]
  tauto

/-- **Claim 13.1.6.** Auxiliary intersection claim for Proposition 13.1.5. -/
lemma claim_13_1_6 (hAffSp : IsAffineSpace X) {d : Boundary X} {a b x y z : X}
    (hax : dirLine a d = dirLine x d) (hby : dirLine b d = dirLine y d)
    (hz : z ∈ line x y) :
    (dirLine z d ∩ line a b).Nonempty := by
  by_cases heq : dirLine a d = dirLine b d
  · have hxL : x ∈ dirLine a d := by rw [hax]; exact mem_dirLine x d
    have hyL : y ∈ dirLine a d := by rw [heq, hby]; exact mem_dirLine y d
    have hzL : z ∈ dirLine a d := isFlat_of_isLine (dirLine_isLine a d) x hxL y hyL hz
    have hLz : dirLine z d = dirLine a d := dirLine_eq_of_mem (dirLine_mem a d) hzL
    exact ⟨a, hLz ▸ mem_dirLine a d, refl_left a b⟩
  · have hab : a ≠ b := fun h => heq (by rw [h])
    have hLa : IsLine (dirLine a d) := dirLine_isLine a d
    have hLb : IsLine (dirLine b d) := dirLine_isLine b d
    have hLz : IsLine (dirLine z d) := dirLine_isLine z d
    have hpar_ab : IsParallel (dirLine b d) (dirLine a d) := dirLine_isParallel b a d
    have hb_not : b ∉ dirLine a d := fun hb =>
      heq ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLb) (isFlat_of_isLine hLa)
        ⟨b, mem_dirLine b d, hb⟩).mp hpar_ab).symm
    let P : Set X := flatHull (insert b (dirLine a d))
    have hP : IsPlane P := isPlane_flatHull_insert hLa hb_not
    have hLaP : dirLine a d ⊆ P := subset_flatHull _ |>.trans' (Set.subset_insert _ _)
    have hLbP : dirLine b d ⊆ P := hpar_ab.1 b (mem_dirLine b d)
    have hxP : x ∈ P := hLaP (hax ▸ mem_dirLine x d)
    have hyP : y ∈ P := hLbP (hby ▸ mem_dirLine y d)
    have hzP : z ∈ P := hP.1 x hxP y hyP hz
    have hLzP : dirLine z d ⊆ P := by
      have hsub := (dirLine_isParallel z a d).1 z (mem_dirLine z d)
      exact hsub.trans (flatHull_minimal hP.1 (Set.insert_subset hzP hLaP))
    have hLabP : line a b ⊆ P :=
      hP.1 a (hLaP (mem_dirLine a d)) b (hLbP (mem_dirLine b d))
    have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
    have hnotpar : ¬ IsParallel (line a b) (dirLine z d) := by
      intro hpar
      have hpar2 : IsParallel (line a b) (dirLine a d) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular
          hAffSp.isProaffine hAffSp.isRegular hLab hLz hLa hpar (dirLine_isParallel z a d)
      have heq' := (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b) (isFlat_of_isLine hLa)
        ⟨a, refl_left a b, mem_dirLine a d⟩).mp hpar2
      exact hb_not (heq' ▸ refl_right a b)
    have hrk : rank (line a b ∪ dirLine z d) ≤ 3 :=
      (rank_mono (Set.union_subset hLabP hLzP)).trans (le_of_eq hP.2)
    have hne : line a b ∩ dirLine z d ≠ ∅ := by
      intro hemp
      exact hnotpar ((isParallel_lines_iff hAffSp.isKRanked_three hLab hLz).mpr
        ⟨hrk, Or.inr hemp⟩)
    obtain ⟨c, hc1, hc2⟩ := Set.nonempty_iff_ne_empty.mpr hne
    exact ⟨c, hc2, hc1⟩

/-- **Proposition 13.1.5 (0).** The relation `dirProjRel A B d` is flat. -/
theorem dirProjRel_isFlatRel (hAffSp : IsAffineSpace X) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (d : Boundary X) :
    IsFlatRel (dirProjRel A B d) := by
  have hfwd : ∀ (A' B' : Set X), IsFlat A' → IsFlat B' →
      ∀ C : Set X, IsFlat C → IsFlat (relImage (dirProjRel A' B' d) C) := by
    intro A' B' hA' hB' C hC x hx y hy z hz
    obtain ⟨a, haC, haA', hxB', hax⟩ := hx
    obtain ⟨b, hbC, hbA', hyB', hby⟩ := hy
    obtain ⟨c, hcLz, hcab⟩ := claim_13_1_6 hAffSp hax hby hz
    refine ⟨c, hC a haC b hbC hcab, hA' a haA' b hbA' hcab, hB' x hxB' y hyB' hz, ?_⟩
    exact dirLine_eq_of_mem (dirLine_mem z d) hcLz
  refine ⟨fun C hC => hfwd A B hA hB C hC, fun C hC => ?_⟩
  have heq : {x | ∃ y ∈ C, (x, y) ∈ dirProjRel A B d} = relImage (dirProjRel B A d) C := by
    ext x
    simp only [relImage, dirProjRel, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hyC, hxA, hyB, hxy⟩
      exact ⟨y, hyC, hyB, hxA, hxy.symm⟩
    · rintro ⟨y, hyC, hyB, hxA, hyx⟩
      exact ⟨y, hyC, hxA, hyB, hyx.symm⟩
  rw [heq]
  exact hfwd B A hB hA C hC

/-- **Proposition 13.1.5 (1).** If `d` is not subparallel to `B`, then `dirProjRel A B d`
is a partial function. -/
theorem dirProjRel_isPartialFun (hAffSp : IsAffineSpace X) {A B : Set X}
    (hB : IsFlat B) {d : Boundary X} (hnot : ¬ IsDirSubparallel d B) :
    IsPartialFun (dirProjRel A B d) := by
  intro x y z ⟨_, hyB, hxy⟩ ⟨_, hzB, hxz⟩
  by_contra hyz
  have hLeq : line y z = dirLine x d :=
    (dirLine_isLine x d).line_eq (hxy ▸ mem_dirLine y d) (hxz ▸ mem_dirLine z d) hyz
  have hsub : dirLine x d ⊆ B := hLeq ▸ hB y hyB z hzB
  exact hnot ((isDirSubparallel_iff_exists_subset hAffSp.isProaffine hAffSp.isRegular hB
    ⟨y, hyB⟩).mpr ⟨dirLine x d, dirLine_mem x d, hsub⟩)

/-- **Proposition 13.1.5 (2).** If `dirProjRel A B d` is a nonempty partial function,
then `d` is not subparallel to `B`. -/
theorem not_isDirSubparallel_of_dirProjRel_isPartialFun
    {A B : Set X} (hB : IsFlat B) {d : Boundary X}
    (hne : (dirProjRel A B d).Nonempty) (hfun : IsPartialFun (dirProjRel A B d)) :
    ¬ IsDirSubparallel d B := by
  intro hsub
  obtain ⟨⟨x, y⟩, hxA, hyB, hxy⟩ := hne
  have hLyB : dirLine y d ⊆ B :=
    (isSubparallel_iff_subset_of_inter_nonempty hB ⟨y, mem_dirLine y d, hyB⟩).mp
      (hsub _ (dirLine_mem y d))
  obtain ⟨z, hzL, hzy⟩ := (dirLine_isLine y d).exists_ne y
  have hxz : dirLine x d = dirLine z d := hxy.trans (dirLine_eq_iff.mpr hzL)
  exact hzy (hfun x z y ⟨hxA, hLyB hzL, hxz⟩ ⟨hxA, hyB, hxy⟩)

/-- **Proposition 13.1.5 (3).** If `d` is not subparallel to `A`, then `relInv (dirProjRel A B d)`
is a partial function. -/
theorem dirProjRel_inv_isPartialFun (hAffSp : IsAffineSpace X) {A B : Set X}
    (hA : IsFlat A) {d : Boundary X} (hnot : ¬ IsDirSubparallel d A) :
    IsPartialFun (relInv (dirProjRel A B d)) := by
  rw [relInv_dirProjRel]
  exact dirProjRel_isPartialFun hAffSp hA hnot

/-- **Proposition 13.1.5 (4).** If `relInv (dirProjRel A B d)` is a nonempty partial function,
then `d` is not subparallel to `A`. -/
theorem not_isDirSubparallel_of_dirProjRel_inv_isPartialFun
    {A B : Set X} (hA : IsFlat A) {d : Boundary X}
    (hne : (relInv (dirProjRel A B d)).Nonempty)
    (hfun : IsPartialFun (relInv (dirProjRel A B d))) :
    ¬ IsDirSubparallel d A := by
  rw [relInv_dirProjRel] at hne hfun
  exact not_isDirSubparallel_of_dirProjRel_isPartialFun hA hne hfun

/-- **Proposition 13.1.5 (5).** If `A ∩ B = ∅`, then `dirProjRel A B d` is an injective
partial function and its domain and range are disjoint parallel flats in `X`. -/
theorem dirProjRel_disjoint_props (hAffSp : IsAffineSpace X) {A B : Set X}
    (hA : IsFlat A) (hB : IsFlat B) (hdisj : A ∩ B = ∅) (d : Boundary X) :
    IsPartialInj (dirProjRel A B d) ∧
      IsFlat (Prod.fst '' dirProjRel A B d) ∧
      IsFlat (Prod.snd '' dirProjRel A B d) ∧
      (Prod.fst '' dirProjRel A B d) ∩ (Prod.snd '' dirProjRel A B d) = ∅ ∧
      IsParallel (Prod.fst '' dirProjRel A B d) (Prod.snd '' dirProjRel A B d) := by
  have hflat := dirProjRel_isFlatRel hAffSp hA hB d
  have hdom_eq : Prod.fst '' dirProjRel A B d = relPreimage (dirProjRel A B d) Set.univ := by
    ext x; simp [relPreimage]
  have hrng_eq : Prod.snd '' dirProjRel A B d = relImage (dirProjRel A B d) Set.univ := by
    ext y; simp [relImage]
  have hdom_flat : IsFlat (Prod.fst '' dirProjRel A B d) := hdom_eq ▸ hflat.2 Set.univ isFlat_univ
  have hrng_flat : IsFlat (Prod.snd '' dirProjRel A B d) := hrng_eq ▸ hflat.1 Set.univ isFlat_univ
  have hdom_sub : Prod.fst '' dirProjRel A B d ⊆ A := by
    rintro x ⟨⟨x', y'⟩, ⟨hx', _, _⟩, rfl⟩; exact hx'
  have hrng_sub : Prod.snd '' dirProjRel A B d ⊆ B := by
    rintro y ⟨⟨x', y'⟩, ⟨_, hy', _⟩, rfl⟩; exact hy'
  have hdisj_dr : (Prod.fst '' dirProjRel A B d) ∩ (Prod.snd '' dirProjRel A B d) = ∅ :=
    Set.eq_empty_of_subset (Set.inter_subset_inter hdom_sub hrng_sub) hdisj
  by_cases hemp : dirProjRel A B d = ∅
  · refine ⟨⟨fun _ _ _ h => by simp [hemp] at h, fun _ _ _ h => by simp [hemp] at h⟩,
      hdom_flat, hrng_flat, hdisj_dr, ?_⟩
    simp [hemp, isParallel_refl]
  · obtain ⟨⟨a₀, b₀⟩, ha₀A, hb₀B, hab₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hab₀_ne : a₀ ≠ b₀ := fun h => not_mem_of_inter_eq_empty hdisj ha₀A (h ▸ hb₀B)
    have hnotA : ¬ IsDirSubparallel d A := by
      intro hsub
      have hLA : dirLine a₀ d ⊆ A :=
        (isSubparallel_iff_subset_of_inter_nonempty hA ⟨a₀, mem_dirLine a₀ d, ha₀A⟩).mp
          (hsub _ (dirLine_mem a₀ d))
      exact not_mem_of_inter_eq_empty hdisj (hLA (hab₀ ▸ mem_dirLine b₀ d)) hb₀B
    have hnotB : ¬ IsDirSubparallel d B := by
      intro hsub
      have hLB : dirLine b₀ d ⊆ B :=
        (isSubparallel_iff_subset_of_inter_nonempty hB ⟨b₀, mem_dirLine b₀ d, hb₀B⟩).mp
          (hsub _ (dirLine_mem b₀ d))
      exact not_mem_of_inter_eq_empty hdisj ha₀A (hLB (hab₀.symm ▸ mem_dirLine a₀ d))
    have hfun : IsPartialFun (dirProjRel A B d) := dirProjRel_isPartialFun hAffSp hB hnotB
    have hfun_inv : IsPartialFun (relInv (dirProjRel A B d)) :=
      dirProjRel_inv_isPartialFun hAffSp hA hnotA
    have hinj : IsPartialInj (dirProjRel A B d) :=
      ⟨hfun, fun x₁ x₂ y h1 h2 => hfun_inv y x₁ x₂ h1 h2⟩
    have hsubpar : ∀ (A' B' : Set X), IsFlat A' → IsFlat B' → A' ∩ B' = ∅ →
        IsPartialInj (dirProjRel A' B' d) →
        IsSubparallel (Prod.fst '' dirProjRel A' B' d) (Prod.snd '' dirProjRel A' B' d) := by
      intro A' B' hA' hB' hdisj' hinj' a ha x hx
      by_cases hxa : x = a
      · rw [hxa]
        exact subset_flatHull _ (Set.mem_insert a _)
      · obtain ⟨⟨a', b⟩, hab', rfl⟩ := ha
        obtain ⟨⟨x', y⟩, hxy', rfl⟩ := hx
        have hby : b ≠ y := fun h => hxa (hinj'.2 x' a' b (h ▸ hxy') hab')
        have hab_ne : a' ≠ b := fun h => not_mem_of_inter_eq_empty hdisj' hab'.1 (h ▸ hab'.2.1)
        have hxy_ne : x' ≠ y := fun h => not_mem_of_inter_eq_empty hdisj' hxy'.1 (h ▸ hxy'.2.1)
        have hLab : line a' b = dirLine a' d :=
          (dirLine_isLine a' d).line_eq (mem_dirLine a' d) (hab'.2.2 ▸ mem_dirLine b d) hab_ne
        have hLxy : line x' y = dirLine x' d :=
          (dirLine_isLine x' d).line_eq (mem_dirLine x' d) (hxy'.2.2 ▸ mem_dirLine y d) hxy_ne
        have hpar_xy_ab : IsParallel (line x' y) (line a' b) :=
          hLxy ▸ hLab ▸ dirLine_isParallel x' a' d
        have hx_in_P : x' ∈ flatHull ({a', b, y} : Set X) := by
          have h1 : x' ∈ flatHull (insert y (line a' b)) :=
            hpar_xy_ab.1 y (refl_right x' y) (refl_left x' y)
          have h2 : insert y (line a' b) ⊆ flatHull ({a', b, y} : Set X) := by
            intro p hp
            rcases hp with rfl | hp
            · exact subset_flatHull _ (by simp)
            · exact isFlat_flatHull _ a' (subset_flatHull _ (by simp))
                b (subset_flatHull _ (by simp)) hp
          exact flatHull_minimal (isFlat_flatHull _) h2 h1
        have hax_sub : line a' x' ⊆ flatHull ({a', b, y} : Set X) :=
          isFlat_flatHull _ a' (subset_flatHull _ (by simp)) x' hx_in_P
        have hby_sub : line b y ⊆ flatHull ({a', b, y} : Set X) :=
          isFlat_flatHull _ b (subset_flatHull _ (by simp)) y (subset_flatHull _ (by simp))
        have hrk : rank (line a' x' ∪ line b y) ≤ 3 := by
          calc rank (line a' x' ∪ line b y)
              ≤ rank (flatHull ({a', b, y} : Set X)) :=
                rank_mono (Set.union_subset hax_sub hby_sub)
            _ = rank ({a', b, y} : Set X) := rank_flatHull _
            _ ≤ #({a', b, y} : Set X) := rank_le_mk _
            _ ≤ 3 := mk_triple_le_three a' b y
        have hdisj_lines : line a' x' ∩ line b y = ∅ :=
          Set.eq_empty_of_subset
            (Set.inter_subset_inter (hA' a' hab'.1 x' hxy'.1) (hB' b hab'.2.1 y hxy'.2.1))
            hdisj'
        have hpar_ax_by : IsParallel (line a' x') (line b y) :=
          (isParallel_lines_iff hAffSp.isKRanked_three ⟨a', x', Ne.symm hxa, rfl⟩
            ⟨b, y, hby, rfl⟩).mpr ⟨hrk, Or.inr hdisj_lines⟩
        have hx_in : x' ∈ flatHull (insert a' (line b y)) :=
          hpar_ax_by.1 a' (refl_left a' x') (refl_right a' x')
        have hsub_rng : insert a' (line b y) ⊆
            flatHull (insert a' (Prod.snd '' dirProjRel A' B' d)) := by
          intro p hp
          rcases hp with rfl | hp
          · exact subset_flatHull _ (Set.mem_insert _ _)
          · have hb_mem : b ∈ insert a' (Prod.snd '' dirProjRel A' B' d) :=
              Set.mem_insert_of_mem a' (Set.mem_image_of_mem Prod.snd hab')
            have hy_mem : y ∈ insert a' (Prod.snd '' dirProjRel A' B' d) :=
              Set.mem_insert_of_mem a' (Set.mem_image_of_mem Prod.snd hxy')
            exact isFlat_flatHull _ b (subset_flatHull _ hb_mem) y (subset_flatHull _ hy_mem) hp
        exact flatHull_minimal (isFlat_flatHull _) hsub_rng hx_in
    refine ⟨hinj, hdom_flat, hrng_flat, hdisj_dr,
      hsubpar A B hA hB hdisj hinj, ?_⟩
    have hdisj_symm : B ∩ A = ∅ := by rw [Set.inter_comm]; exact hdisj
    have hinj_inv : IsPartialInj (dirProjRel B A d) := by
      rw [← relInv_dirProjRel]
      exact ⟨fun y x₁ x₂ h1 h2 => hinj.2 x₁ x₂ y h1 h2,
        fun y₁ y₂ x h1 h2 => hinj.1 x y₁ y₂ h1 h2⟩
    have h1 := hsubpar B A hB hA hdisj_symm hinj_inv
    have hfst : Prod.fst '' dirProjRel B A d = Prod.snd '' dirProjRel A B d := by
      ext y
      simp only [Set.mem_image, Prod.exists, dirProjRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, ⟨haB, hbA, hab⟩, rfl⟩; exact ⟨b, a, ⟨hbA, haB, hab.symm⟩, rfl⟩
      · rintro ⟨a, b, ⟨haA, hbB, hab⟩, rfl⟩; exact ⟨b, a, ⟨hbB, haA, hab.symm⟩, rfl⟩
    have hsnd : Prod.snd '' dirProjRel B A d = Prod.fst '' dirProjRel A B d := by
      ext x
      simp only [Set.mem_image, Prod.exists, dirProjRel, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, b, ⟨haB, hbA, hab⟩, rfl⟩; exact ⟨b, a, ⟨hbA, haB, hab.symm⟩, rfl⟩
      · rintro ⟨a, b, ⟨haA, hbB, hab⟩, rfl⟩; exact ⟨b, a, ⟨hbB, haA, hab.symm⟩, rfl⟩
    rw [hfst, hsnd] at h1
    exact h1

end DirectionLines

end Liner
