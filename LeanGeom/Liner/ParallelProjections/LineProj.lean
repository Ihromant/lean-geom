import LeanGeom.Liner.ParallelProjections.ParallelProj

/-!
# Line Projections, Shifts, and Shears (Chapter 13, §13.3, Part 1)

This file formalizes the Section 13.3 of the textbook:
- Line projections, line affinities, and the inverse monoid $\mathcal{I}_X^\infty$
  (Definitions 13.3.1, 13.3.3; Exercises 13.3.2, 13.3.4, 13.3.5);
- Dichotomy of line projections into line shifts and line shears
  (Proposition 13.3.6, Definition 13.3.7, Exercise 13.3.8);
- Line translations and the inverse monoid $\mathcal{I}_X^\#$
  (Definition 13.3.9, Exercises 13.3.10, 13.3.11);
- Existence and uniqueness of line projections, shears, shifts, and translations
  (Theorem 13.3.12, Corollaries 13.3.13, 13.3.14, 13.3.15);
- Decomposition of a line shift into two line shears (Proposition 13.3.16);
- Representation of trivial bijections (cardinality ≤ 1) as compositions of two line shifts
  or line shears (Theorem 13.3.17, Corollary 13.3.18);
- 2-transitivity of line affinities (Theorem 13.3.19).
-/

open Cardinal

namespace Liner

section LineProjDefs

variable {X : Type u} [Liner X]

omit [Liner X] in
lemma relInv_fst_image (R : Set (X × X)) : Prod.fst '' relInv R = Prod.snd '' R := by
  ext y
  simp only [Set.mem_image, Prod.exists, relInv, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact ⟨b, a, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩; exact ⟨b, a, h, rfl⟩

omit [Liner X] in
lemma relInv_snd_image (R : Set (X × X)) : Prod.snd '' relInv R = Prod.fst '' R := by
  ext x
  simp only [Set.mem_image, Prod.exists, relInv, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, h, rfl⟩; exact ⟨b, a, h, rfl⟩
  · rintro ⟨a, b, h, rfl⟩; exact ⟨b, a, h, rfl⟩

omit [Liner X] in
lemma relInv_relComp (F G : Set (X × X)) :
    relInv (relComp F G) = relComp (relInv G) (relInv F) := by
  ext ⟨x, y⟩
  simp only [relInv, relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨z, h2, h1⟩

omit [Liner X] in
lemma relInv_idRel (A : Set X) : relInv (idRel A) = idRel A := by
  ext ⟨x, y⟩
  simp only [relInv, idRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hxy⟩; exact ⟨hxy ▸ hy, hxy.symm⟩
  · rintro ⟨hx, hyx⟩; exact ⟨hyx ▸ hx, hyx.symm⟩

lemma IsParallelProjIn.relInv {P : Set (X × X)} {d : Boundary X}
    (hP : IsParallelProjIn P d) (hInj : IsPartialInj P) :
    IsParallelProjIn (relInv P) d := by
  refine ⟨fun y x₁ x₂ h1 h2 => hInj.2 x₁ x₂ y h1 h2, ?_⟩
  rw [relInv_fst_image, relInv_snd_image, ← relInv_dirProjRel, ← hP.2]

lemma IsLineProj.isPartialInj (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineProj P) : IsPartialInj P := by
  obtain ⟨⟨d, hPd⟩, hdom, hrng⟩ := hP
  exact hPd.isPartialInj_of_isLine hAffSp hdom hrng

lemma IsLineProj.relInv (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineProj P) : IsLineProj (relInv P) := by
  have hInj := hP.isPartialInj hAffSp
  obtain ⟨⟨d, hPd⟩, hdom, hrng⟩ := hP
  refine ⟨⟨d, hPd.relInv hInj⟩, ?_, ?_⟩
  · rw [relInv_fst_image]; exact hrng
  · rw [relInv_snd_image]; exact hdom

/-- **Definition 13.3.3 (monoid $\mathcal{I}_X^\infty$).** The smallest submonoid of the
symmetric inverse monoid containing all line projections in `X`. -/
inductive InLineAffMonoid : Set (X × X) → Prop
  | id : InLineAffMonoid (idRel Set.univ)
  | of_lineProj {P : Set (X × X)} (hP : IsLineProj P) : InLineAffMonoid P
  | comp {F G : Set (X × X)} (hF : InLineAffMonoid F) (hG : InLineAffMonoid G) :
      InLineAffMonoid (relComp F G)

/-- **Definition 13.3.3.** A *line affinity* is a line bijection in $\mathcal{I}_X^\infty$. -/
def IsLineAffinity (F : Set (X × X)) : Prop :=
  IsPartialInj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F) ∧ InLineAffMonoid F

/-- **Exercise 13.3.5.** $\mathcal{I}_X^\infty$ is closed under inversion. -/
theorem InLineAffMonoid.relInv (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    (hF : InLineAffMonoid F) : InLineAffMonoid (relInv F) := by
  induction hF with
  | id => rw [relInv_idRel]; exact .id
  | of_lineProj hP => exact .of_lineProj (hP.relInv hAffSp)
  | comp _ _ ih1 ih2 => rw [relInv_relComp]; exact .comp ih2 ih1

/-- **Proposition 13.3.6.** For every line projection `P` in an affine space `X`,
`dom[P]` and `rng[P]` are either concurrent or parallel. -/
theorem IsLineProj.concurrent_or_isParallel (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineProj P) :
    Concurrent (Prod.fst '' P) (Prod.snd '' P) ∨ IsParallel (Prod.fst '' P) (Prod.snd '' P) := by
  obtain ⟨⟨d, hPd⟩, hdom, hrng⟩ := hP
  by_cases hinter : ((Prod.fst '' P) ∩ (Prod.snd '' P)).Nonempty
  · by_cases heq : Prod.fst '' P = Prod.snd '' P
    · exact Or.inr (heq ▸ isParallel_refl _)
    · exact Or.inl (Concurrent.of_inter_nonempty_ne hdom hrng heq hinter)
  · rw [Set.not_nonempty_iff_eq_empty] at hinter
    exact Or.inr
      (hPd.disjoint_flats_props hAffSp (isFlat_of_isLine hdom) (isFlat_of_isLine hrng) hinter).2

/-- **Definition 13.3.7 (1).** A line projection `P` is a *line shift* if `dom[P] ∥ rng[P]`. -/
def IsLineShift (P : Set (X × X)) : Prop :=
  IsLineProj P ∧ IsParallel (Prod.fst '' P) (Prod.snd '' P)

/-- **Definition 13.3.7 (2).** A line projection `P` is a *line shear* if `dom[P] ∩ rng[P]`
is a singleton. -/
def IsLineShear (P : Set (X × X)) : Prop :=
  IsLineProj P ∧ ∃! o : X, o ∈ (Prod.fst '' P) ∩ (Prod.snd '' P)

lemma IsLineShift.isParallelShift {P : Set (X × X)} (hP : IsLineShift P) :
    IsParallelShift P :=
  ⟨hP.1.1, isFlat_of_isLine hP.1.2.1, isFlat_of_isLine hP.1.2.2, hP.2⟩

lemma IsLineShift.relInv (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineShift P) : IsLineShift (relInv P) := by
  refine ⟨hP.1.relInv hAffSp, ?_⟩
  rw [relInv_fst_image, relInv_snd_image]
  exact isParallel_symm hP.2

lemma IsLineShear.relInv (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineShear P) : IsLineShear (relInv P) := by
  refine ⟨hP.1.relInv hAffSp, ?_⟩
  rw [relInv_fst_image, relInv_snd_image, Set.inter_comm]
  exact hP.2

lemma IsLineProj.isLineShift_or_isLineShear (hAffSp : IsAffineSpace X) {P : Set (X × X)}
    (hP : IsLineProj P) : IsLineShift P ∨ IsLineShear P := by
  rcases hP.concurrent_or_isParallel hAffSp with hconc | hpar
  · exact Or.inr ⟨hP, hconc.2.2⟩
  · exact Or.inl ⟨hP, hpar⟩

/-- **Definition 13.3.9 (monoid $\mathcal{I}_X^\#$).** The smallest submonoid of
$\mathcal{I}_X^\infty$ containing all line shifts in `X`. -/
inductive InLineTraMonoid : Set (X × X) → Prop
  | id : InLineTraMonoid (idRel Set.univ)
  | of_lineShift {P : Set (X × X)} (hP : IsLineShift P) : InLineTraMonoid P
  | comp {F G : Set (X × X)} (hF : InLineTraMonoid F) (hG : InLineTraMonoid G) :
      InLineTraMonoid (relComp F G)

/-- **Definition 13.3.9.** A *line translation* is a line bijection in $\mathcal{I}_X^\#$. -/
def IsLineTranslation (F : Set (X × X)) : Prop :=
  IsPartialInj F ∧ IsLine (Prod.fst '' F) ∧ IsLine (Prod.snd '' F) ∧ InLineTraMonoid F

lemma InLineTraMonoid.inLineAffMonoid {F : Set (X × X)} (hF : InLineTraMonoid F) :
    InLineAffMonoid F := by
  induction hF with
  | id => exact .id
  | of_lineShift hP => exact .of_lineProj hP.1
  | comp _ _ ih1 ih2 => exact .comp ih1 ih2

/-- **Exercise 13.3.11.** $\mathcal{I}_X^\#$ is closed under inversion. -/
theorem InLineTraMonoid.relInv (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    (hF : InLineTraMonoid F) : InLineTraMonoid (relInv F) := by
  induction hF with
  | id => rw [relInv_idRel]; exact .id
  | of_lineShift hP => exact .of_lineShift (hP.relInv hAffSp)
  | comp _ _ ih1 ih2 => rw [relInv_relComp]; exact .comp ih2 ih1

end LineProjDefs

section LineProjInvariance

variable {X Y : Type u} [Liner X] [Liner Y]

lemma relConj_idRel (e : LinerEquiv X Y) (A : Set X) :
    relConj e (idRel A) = idRel (e '' A) := by
  ext ⟨y₁, y₂⟩
  simp only [relConj, idRel, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hA, heq⟩
    refine ⟨⟨e.symm y₁, hA, e.apply_symm_apply y₁⟩, ?_⟩
    simpa [e.apply_symm_apply] using congrArg e heq
  · rintro ⟨⟨x, hxA, rfl⟩, rfl⟩
    refine ⟨?_, rfl⟩
    change e.toEquiv.symm (e.toEquiv x) ∈ A
    rwa [e.toEquiv.symm_apply_apply]

lemma relConj_relComp (e : LinerEquiv X Y) (F G : Set (X × X)) :
    relConj e (relComp F G) = relComp (relConj e F) (relConj e G) := by
  ext ⟨y₁, y₂⟩
  simp only [relConj, relComp, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, h1, h2⟩
    refine ⟨e z, ?_, ?_⟩
    · change (e.toEquiv.symm y₁, e.toEquiv.symm (e.toEquiv z)) ∈ G
      rwa [e.toEquiv.symm_apply_apply]
    · change (e.toEquiv.symm (e.toEquiv z), e.toEquiv.symm y₂) ∈ F
      rwa [e.toEquiv.symm_apply_apply]
  · rintro ⟨w, h1, h2⟩
    exact ⟨e.symm w, h1, h2⟩

/-- **Exercise 13.3.2.** Invariance of line projections under liner isomorphisms. -/
theorem LinerEquiv.isLineProj_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : IsLineProj P) : IsLineProj (relConj e P) := by
  refine ⟨e.isParallelProj_relConj hP.1, ?_, ?_⟩
  · rw [relConj_fst_image]; exact (e.isLine_image_iff _).mpr hP.2.1
  · rw [relConj_snd_image]; exact (e.isLine_image_iff _).mpr hP.2.2

/-- **Exercise 13.3.4.** Invariance of $\mathcal{I}_X^\infty$ under liner isomorphisms. -/
theorem LinerEquiv.inLineAffMonoid_relConj (e : LinerEquiv X Y) {F : Set (X × X)}
    (hF : InLineAffMonoid F) : InLineAffMonoid (relConj e F) := by
  induction hF with
  | id =>
    rw [relConj_idRel, Set.image_univ_of_surjective e.surjective]
    exact .id
  | of_lineProj hP => exact .of_lineProj (e.isLineProj_relConj hP)
  | comp _ _ ih1 ih2 => rw [relConj_relComp]; exact .comp ih1 ih2

/-- **Exercise 13.3.8 (1).** Invariance of line shifts under liner isomorphisms. -/
theorem LinerEquiv.isLineShift_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : IsLineShift P) : IsLineShift (relConj e P) := by
  refine ⟨e.isLineProj_relConj hP.1, ?_⟩
  rw [relConj_fst_image, relConj_snd_image]
  exact e.isParallel_image hP.2

/-- **Exercise 13.3.8 (2).** Invariance of line shears under liner isomorphisms. -/
theorem LinerEquiv.isLineShear_relConj (e : LinerEquiv X Y) {P : Set (X × X)}
    (hP : IsLineShear P) : IsLineShear (relConj e P) := by
  refine ⟨e.isLineProj_relConj hP.1, ?_⟩
  obtain ⟨o, ⟨ho1, ho2⟩, huniq⟩ := hP.2
  rw [relConj_fst_image, relConj_snd_image]
  refine ⟨e o, ⟨⟨o, ho1, rfl⟩, ⟨o, ho2, rfl⟩⟩, ?_⟩
  rintro y ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, h12⟩⟩
  have heq : x₁ = x₂ := e.injective h12.symm
  rw [huniq x₁ ⟨hx₁, heq ▸ hx₂⟩]

/-- **Exercise 13.3.10.** Invariance of $\mathcal{I}_X^\#$ under liner isomorphisms. -/
theorem LinerEquiv.inLineTraMonoid_relConj (e : LinerEquiv X Y) {F : Set (X × X)}
    (hF : InLineTraMonoid F) : InLineTraMonoid (relConj e F) := by
  induction hF with
  | id =>
    rw [relConj_idRel, Set.image_univ_of_surjective e.surjective]
    exact .id
  | of_lineShift hP => exact .of_lineShift (e.isLineShift_relConj hP)
  | comp _ _ ih1 ih2 => rw [relConj_relComp]; exact .comp ih1 ih2

end LineProjInvariance

section ExistenceUniqueness

variable {X : Type u} [Liner X]

/-- **Theorem 13.3.12.** For every paraconcurrent lines `L, L'` in an affine space `X`
and every `a ∈ L \ L'`, `a' ∈ L' \ L`, there exists a unique line projection `P : L → L'`
such that `(a, a') ∈ P`. -/
theorem existsUnique_lineProj_of_paraconcurrent (hAffSp : IsAffineSpace X)
    {L L' : Set X} (hL : IsLine L) (hL' : IsLine L')
    (hpara : Concurrent L L' ∨ IsParallel L L')
    {a a' : X} (haL : a ∈ L) (haL' : a ∉ L') (ha'L' : a' ∈ L') (ha'L : a' ∉ L) :
    ∃! P : Set (X × X), IsLineProj P ∧ Prod.fst '' P = L ∧ Prod.snd '' P = L' ∧ (a, a') ∈ P := by
  have haa' : a ≠ a' := fun h => haL' (h ▸ ha'L')
  have hLaa' : IsLine (line a a') := ⟨a, a', haa', rfl⟩
  let d : Boundary X := Boundary.ofSpreading (hAffSp.isSpreadingLine hLaa')
  have hLaa'_mem : line a a' ∈ d.1 := Boundary.mem_ofSpreading (hAffSp.isSpreadingLine hLaa')
  have hnotL : ¬ IsDirSubparallel d L := by
    intro hsub
    have hsubL : line a a' ⊆ L :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL)
        ⟨a, refl_left a a', haL⟩).mp (hsub _ hLaa'_mem)
    exact ha'L (hsubL (refl_right a a'))
  have hnotL' : ¬ IsDirSubparallel d L' := by
    intro hsub
    have hsubL' : line a a' ⊆ L' :=
      (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL')
        ⟨a', refl_right a a', ha'L'⟩).mp (hsub _ hLaa'_mem)
    exact haL' (hsubL' (refl_left a a'))
  have hP0 : IsPlane (flatHull (L ∪ L')) := by
    rcases hpara with hconc | hpar
    · exact hconc.isPlane_flatHull_union
    · have heq : flatHull (L ∪ L') = flatHull (insert a' L) := by
        apply le_antisymm
        · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
          · exact (Set.subset_insert a' L).trans (subset_flatHull _)
          · exact hpar.2 a' ha'L'
        · refine flatHull_minimal (isFlat_flatHull _) (Set.insert_subset ?_ ?_)
          · exact subset_flatHull _ (Or.inr ha'L')
          · exact Set.subset_union_left.trans (subset_flatHull _)
      rw [heq]
      exact isPlane_flatHull_insert hL ha'L
  have hdom_sub_of : ∀ (M M' : Set X) (_ : IsLine M) (hM' : IsLine M')
      (hnotM' : ¬ IsDirSubparallel d M') (hMsub : M ⊆ flatHull (L ∪ L'))
      (hM'sub : M' ⊆ flatHull (L ∪ L')) (hbM : a ∈ M ∨ a' ∈ M) (hbM' : a ∈ M' ∨ a' ∈ M'),
      M ⊆ Prod.fst '' dirProjRel M M' d := by
    intro M M' _ hM' hnotM' hMsub hM'sub _ _ x hxM
    by_cases hxM' : x ∈ M'
    · exact ⟨(x, x), ⟨hxM, hxM', rfl⟩, rfl⟩
    · have hLx : IsLine (dirLine x d) := dirLine_isLine x d
      have hLaa'_sub : line a a' ⊆ flatHull (L ∪ L') :=
        hP0.1 a (subset_flatHull _ (Or.inl haL)) a' (subset_flatHull _ (Or.inr ha'L'))
      have hpar_x : IsParallel (dirLine x d) (line a a') := by
        have hmem : dirLine x d ∈ parallelClass (line a a') := by
          rw [d.parallelClass_eq hLaa'_mem]
          exact dirLine_mem x d
        exact hmem.2
      have hLx_sub : dirLine x d ⊆ flatHull (L ∪ L') :=
        (hpar_x.1 x (mem_dirLine x d)).trans
          (flatHull_minimal hP0.1 (Set.insert_subset (hMsub hxM) hLaa'_sub))
      have hnotpar : ¬ IsParallel (dirLine x d) M' := by
        intro hpar'
        have hsubM' : IsSubparallel (line a a') M' :=
          isSubparallel_trans_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            (isFlat_line a a') (isFlat_of_isLine hLx) (isFlat_of_isLine hM')
            hpar_x.2 hpar'.1
        exact hnotM' ((isDirSubparallel_iff_exists_isSubparallel hAffSp.isProaffine
          hAffSp.isRegular (isFlat_of_isLine hM')).mpr ⟨line a a', hLaa'_mem, hsubM'⟩)
      have hrk : rank (dirLine x d ∪ M') ≤ 3 :=
        (rank_mono (Set.union_subset hLx_sub hM'sub)).trans (le_of_eq hP0.2)
      have hne : dirLine x d ∩ M' ≠ ∅ := by
        intro hemp
        exact hnotpar ((isParallel_lines_iff hAffSp.isKRanked_three hLx hM').mpr ⟨hrk, Or.inr hemp⟩)
      obtain ⟨y, hy1, hy2⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact ⟨(x, y), ⟨hxM, hy2, dirLine_eq_iff.mpr hy1⟩, rfl⟩
  let P := dirProjRel L L' d
  have hdom : Prod.fst '' P = L := by
    apply le_antisymm
    · rintro x ⟨⟨x', y'⟩, ⟨hx', _, _⟩, rfl⟩; exact hx'
    · exact hdom_sub_of L L' hL hL' hnotL'
        (Set.subset_union_left.trans (subset_flatHull _))
        (Set.subset_union_right.trans (subset_flatHull _))
        (Or.inl haL) (Or.inr ha'L')
  have hrng : Prod.snd '' P = L' := by
    apply le_antisymm
    · rintro y ⟨⟨x', y'⟩, ⟨_, hy', _⟩, rfl⟩; exact hy'
    · have hsub := hdom_sub_of L' L hL' hL hnotL
        (Set.subset_union_right.trans (subset_flatHull _))
        (Set.subset_union_left.trans (subset_flatHull _))
        (Or.inr ha'L') (Or.inl haL)
      have heq : Prod.fst '' dirProjRel L' L d = Prod.snd '' P := by
        rw [← relInv_dirProjRel, relInv_fst_image]
      rwa [heq] at hsub
  have haa'_mem : (a, a') ∈ P := by
    refine ⟨haL, ha'L', ?_⟩
    have h1 : dirLine a d = line a a' := dirLine_eq_of_mem hLaa'_mem (refl_left a a')
    have h2 : dirLine a' d = line a a' := dirLine_eq_of_mem hLaa'_mem (refl_right a a')
    exact h1.trans h2.symm
  have hPproj : IsLineProj P := by
    refine ⟨⟨d, (dirProjRel_isParallelProjIn hAffSp (isFlat_of_isLine hL)
      (isFlat_of_isLine hL') hnotL').2⟩, hdom ▸ hL, hrng ▸ hL'⟩
  refine ⟨P, ⟨hPproj, hdom, hrng, haa'_mem⟩, ?_⟩
  rintro F ⟨⟨⟨d', hFd'⟩, _, _⟩, hFdom, hFrng, hFaa'⟩
  have hdir_eq : dirLine a d' = dirLine a' d' := by
    have h' := hFaa'; rw [hFd'.2] at h'; exact h'.2.2
  have hLaa'_d' : line a a' ∈ d'.1 := by
    have heq : line a a' = dirLine a d' :=
      (dirLine_isLine a d').line_eq (mem_dirLine a d') (hdir_eq ▸ mem_dirLine a' d') haa'
    exact heq ▸ dirLine_mem a d'
  have hd_eq : d' = d := Boundary.eq_of_mem_mem hLaa'_d' hLaa'_mem
  rw [hFd'.2, hFdom, hFrng, hd_eq]

/-- **Corollary 13.3.13.** For concurrent lines `L, L'` in an affine space `X` with
`o ∈ L ∩ L'`, `a ∈ L \ L'`, `a' ∈ L' \ L`, there exists a unique line shear `R : L → L'`
fixing `o` and mapping `a` to `a'`. -/
theorem existsUnique_lineShear_of_concurrent (hAffSp : IsAffineSpace X)
    {L L' : Set X} (hconc : Concurrent L L') {o a a' : X}
    (ho : o ∈ L ∩ L') (haL : a ∈ L) (haL' : a ∉ L') (ha'L' : a' ∈ L') (ha'L : a' ∉ L) :
    ∃! R : Set (X × X), IsLineShear R ∧ Prod.fst '' R = L ∧ Prod.snd '' R = L' ∧
      (o, o) ∈ R ∧ (a, a') ∈ R := by
  obtain ⟨R, ⟨hRproj, hRdom, hRrng, hRaa'⟩, huniq⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hconc.1 hconc.2.1 (Or.inl hconc)
      haL haL' ha'L' ha'L
  have hRshear : IsLineShear R := ⟨hRproj, hRdom ▸ hRrng ▸ hconc.2.2⟩
  have hRoo : (o, o) ∈ R := by
    obtain ⟨d, hRd⟩ := hRproj.1
    exact hRd.self_mem_of_mem_inter (hRdom ▸ ho.1) (hRrng ▸ ho.2)
  refine ⟨R, ⟨hRshear, hRdom, hRrng, hRoo, hRaa'⟩, ?_⟩
  rintro F ⟨hFshear, hFdom, hFrng, _, hFaa'⟩
  exact huniq F ⟨hFshear.1, hFdom, hFrng, hFaa'⟩

/-- **Corollary 13.3.14.** For every line `L` in an affine space `X` and every `x ∈ L`,
`x' ∈ X \ L`, there exists a unique line shift `S` with `dom[S] = L` and `(x, x') ∈ S`. -/
theorem existsUnique_lineShift_of_not_mem (hAffSp : IsAffineSpace X)
    {L : Set X} (hL : IsLine L) {x x' : X} (hxL : x ∈ L) (hx'L : x' ∉ L) :
    ∃! S : Set (X × X), IsLineShift S ∧ Prod.fst '' S = L ∧ (x, x') ∈ S := by
  obtain ⟨L', ⟨hL', hx'L', hparL'L⟩, huniqL'⟩ :=
    existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hx'L
  have hdisj : L' ∩ L = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL') (isFlat_of_isLine hL)
      (Set.nonempty_iff_ne_empty.mpr hne)).mp hparL'L
    exact hx'L (heq ▸ hx'L')
  have hxL' : x ∉ L' := fun h => not_mem_of_inter_eq_empty hdisj h hxL
  obtain ⟨S, ⟨hSproj, hSdom, hSrng, hSxx'⟩, huniqS⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hL hL' (Or.inr (isParallel_symm hparL'L))
      hxL hxL' hx'L' hx'L
  have hSshift : IsLineShift S := ⟨hSproj, hSdom ▸ hSrng ▸ isParallel_symm hparL'L⟩
  refine ⟨S, ⟨hSshift, hSdom, hSxx'⟩, ?_⟩
  rintro S' ⟨hS'shift, hS'dom, hS'xx'⟩
  have hS'rng_par : IsParallel (Prod.snd '' S') L :=
    isParallel_symm (hS'dom ▸ hS'shift.2)
  have hS'rng_eq : Prod.snd '' S' = L' :=
    huniqL' (Prod.snd '' S') ⟨hS'shift.1.2.2, ⟨(x, x'), hS'xx', rfl⟩, hS'rng_par⟩
  exact huniqS S' ⟨hS'shift.1, hS'dom, hS'rng_eq, hS'xx'⟩

/-- **Corollary 13.3.15.** For every parallel lines `L, L'` in an affine space `X` and every
`x ∈ L`, `x' ∈ L'`, there exists a line translation `T : L → L'` (composition of two line shifts)
such that `(x, x') ∈ T`. -/
theorem exists_lineTranslation_two_shifts (hAffSp : IsAffineSpace X)
    {L L' : Set X} (hL : IsLine L) (hL' : IsLine L') (hpar : IsParallel L L')
    {x x' : X} (hxL : x ∈ L) (hx'L' : x' ∈ L') :
    ∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧
      IsLineTranslation (relComp S₂ S₁) ∧
      Prod.fst '' (relComp S₂ S₁) = L ∧ Prod.snd '' (relComp S₂ S₁) = L' ∧
      (x, x') ∈ relComp S₂ S₁ := by
  obtain ⟨Λ, hΛ, hparΛL, hdisj⟩ := exists_parallel_line_disjoint_union hAffSp hL hL' hpar
  obtain ⟨y, hyΛ, _, _, _⟩ := hΛ.exists_two_ne
  have hyL : y ∉ L := fun h => not_mem_of_inter_eq_empty hdisj hyΛ (Or.inl h)
  have hyL' : y ∉ L' := fun h => not_mem_of_inter_eq_empty hdisj hyΛ (Or.inr h)
  have hxΛ : x ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisj h (Or.inl hxL)
  have hx'Λ : x' ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisj h (Or.inr hx'L')
  have hparΛL' : IsParallel Λ L' :=
    isParallel_trans_lines_of_isProaffine_of_isRegular
      hAffSp.isProaffine hAffSp.isRegular hΛ hL hL' hparΛL hpar
  obtain ⟨S₁, ⟨hS₁proj, hS₁dom, hS₁rng, hS₁xy⟩, _⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hL hΛ (Or.inr (isParallel_symm hparΛL))
      hxL hxΛ hyΛ hyL
  obtain ⟨S₂, ⟨hS₂proj, hS₂dom, hS₂rng, hS₂yx'⟩, _⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hΛ hL' (Or.inr hparΛL')
      hyΛ hyL' hx'L' hx'Λ
  have hS₁ : IsLineShift S₁ := ⟨hS₁proj, hS₁dom ▸ hS₁rng ▸ isParallel_symm hparΛL⟩
  have hS₂ : IsLineShift S₂ := ⟨hS₂proj, hS₂dom ▸ hS₂rng ▸ hparΛL'⟩
  have hdom : Prod.fst '' relComp S₂ S₁ = L := by
    ext u
    simp only [Set.mem_image, Prod.exists, relComp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, haz, _⟩, rfl⟩
      rw [← hS₁dom]; exact ⟨(a, z), haz, rfl⟩
    · intro huL
      rw [← hS₁dom] at huL
      obtain ⟨⟨u', z⟩, huz, rfl⟩ := huL
      have hz : z ∈ Prod.fst '' S₂ := by rw [hS₂dom, ← hS₁rng]; exact ⟨(u', z), huz, rfl⟩
      obtain ⟨⟨z', v⟩, hzv, rfl⟩ := hz
      exact ⟨u', v, ⟨z', huz, hzv⟩, rfl⟩
  have hrng : Prod.snd '' relComp S₂ S₁ = L' := by
    ext v
    simp only [Set.mem_image, Prod.exists, relComp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, _, hzb⟩, rfl⟩
      rw [← hS₂rng]; exact ⟨(z, b), hzb, rfl⟩
    · intro hvL'
      rw [← hS₂rng] at hvL'
      obtain ⟨⟨z, v'⟩, hzv, rfl⟩ := hvL'
      have hz : z ∈ Prod.snd '' S₁ := by rw [hS₁rng, ← hS₂dom]; exact ⟨(z, v'), hzv, rfl⟩
      obtain ⟨⟨u, z'⟩, huz, rfl⟩ := hz
      exact ⟨u, v', ⟨z', huz, hzv⟩, rfl⟩
  have hInj : IsPartialInj (relComp S₂ S₁) :=
    isPartialInj_relComp (hS₂.1.isPartialInj hAffSp) (hS₁.1.isPartialInj hAffSp)
  have hTra : IsLineTranslation (relComp S₂ S₁) :=
    ⟨hInj, hdom ▸ hL, hrng ▸ hL', .comp (.of_lineShift hS₂) (.of_lineShift hS₁)⟩
  exact ⟨S₁, S₂, hS₁, hS₂, hTra, hdom, hrng, ⟨y, hS₁xy, hS₂yx'⟩⟩

/-- **Proposition 13.3.16.** Let `S` be a line shift in an affine space `X` with
`dom[S] ≠ rng[S]`. For every `(a, a') ∈ S` and `b' ∈ rng[S] \ {a'}`, there exist unique
line shears `R₁ : dom[S] → line a b'` and `R₂ : line a b' → rng[S]` such that
`S = relComp R₂ R₁`. -/
theorem existsUnique_lineShift_eq_comp_shears (hAffSp : IsAffineSpace X)
    {S : Set (X × X)} (hS : IsLineShift S) (hne_dr : Prod.fst '' S ≠ Prod.snd '' S)
    {a a' b' : X} (haa' : (a, a') ∈ S) (hb' : b' ∈ Prod.snd '' S) (hb'ne : b' ≠ a') :
    ∃! p : Set (X × X) × Set (X × X),
      IsLineShear p.1 ∧ IsLineShear p.2 ∧
      Prod.fst '' p.1 = Prod.fst '' S ∧ Prod.snd '' p.1 = line a b' ∧
      Prod.fst '' p.2 = line a b' ∧ Prod.snd '' p.2 = Prod.snd '' S ∧
      S = relComp p.2 p.1 := by
  have hdom : IsLine (Prod.fst '' S) := hS.1.2.1
  have hrng : IsLine (Prod.snd '' S) := hS.1.2.2
  have hInjS : IsPartialInj S := hS.1.isPartialInj hAffSp
  have hdisj : (Prod.fst '' S) ∩ (Prod.snd '' S) = ∅ := by
    by_contra hne
    exact hne_dr ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hdom)
      (isFlat_of_isLine hrng) (Set.nonempty_iff_ne_empty.mpr hne)).mp hS.2)
  have ha_dom : a ∈ Prod.fst '' S := ⟨(a, a'), haa', rfl⟩
  have ha'_rng : a' ∈ Prod.snd '' S := ⟨(a, a'), haa', rfl⟩
  have ha_not_rng : a ∉ Prod.snd '' S := fun h => not_mem_of_inter_eq_empty hdisj ha_dom h
  have hb'_not_dom : b' ∉ Prod.fst '' S := fun h => not_mem_of_inter_eq_empty hdisj h hb'
  have ha'_not_dom : a' ∉ Prod.fst '' S := fun h => not_mem_of_inter_eq_empty hdisj h ha'_rng
  have hab' : a ≠ b' := fun h => ha_not_rng (h ▸ hb')
  have hLab' : IsLine (line a b') := ⟨a, b', hab', rfl⟩
  obtain ⟨⟨b, b''⟩, hbb', rfl⟩ := hb'
  have hb_dom : b ∈ Prod.fst '' S := ⟨(b, b''), hbb', rfl⟩
  have hba : b ≠ a := fun h => hb'ne (hInjS.1 a b'' a' (h ▸ hbb') haa')
  have hb_not_Lab' : b ∉ line a b'' := by
    intro hbL
    have heq : line a b'' = Prod.fst '' S := by
      have h1 : line a b = line a b'' :=
        (line_eq_of_mem (refl_left a b'') hbL (Ne.symm hba))
      rw [← h1]
      exact hdom.line_eq ha_dom hb_dom (Ne.symm hba)
    exact hb'_not_dom (heq ▸ refl_right a b'')
  have ha'_not_Lab' : a' ∉ line a b'' := by
    intro ha'L
    have heq : line a b'' = Prod.snd '' S := by
      have h1 : line a' b'' = line a b'' :=
        line_eq_of_mem ha'L (refl_right a b'') (Ne.symm hb'ne)
      rw [← h1]
      exact hrng.line_eq ha'_rng ⟨(b, b''), hbb', rfl⟩ (Ne.symm hb'ne)
    exact ha_not_rng (heq ▸ refl_left a b'')
  have hconc1 : Concurrent (Prod.fst '' S) (line a b'') :=
    Concurrent.of_inter_nonempty_ne hdom hLab'
      (fun h => hb'_not_dom (h ▸ refl_right a b'')) ⟨a, ha_dom, refl_left a b''⟩
  have hconc2 : Concurrent (line a b'') (Prod.snd '' S) :=
    Concurrent.of_inter_nonempty_ne hLab' hrng
      (fun h => ha_not_rng (h ▸ refl_left a b'')) ⟨b'', refl_right a b'', ⟨(b, b''), hbb', rfl⟩⟩
  obtain ⟨R₁, ⟨hR₁, hR₁dom, hR₁rng, hR₁a, hR₁b⟩, huniq1⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨ha_dom, refl_left a b''⟩
      hb_dom hb_not_Lab' (refl_right a b'') hb'_not_dom
  obtain ⟨R₂, ⟨hR₂, hR₂dom, hR₂rng, hR₂b', hR₂a⟩, huniq2⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_right a b'', ⟨(b, b''), hbb', rfl⟩⟩
      (refl_left a b'') ha_not_rng ha'_rng ha'_not_Lab'
  obtain ⟨dS, hSd⟩ := hS.1.1
  obtain ⟨d1, hR₁d⟩ := hR₁.1.1
  obtain ⟨d2, hR₂d⟩ := hR₂.1.1
  have hbb'_ne : b ≠ b'' := fun h => hb'_not_dom (h ▸ hb_dom)
  have haa'_ne : a ≠ a' := fun h => ha_not_rng (by rw [h]; exact ha'_rng)
  have hd1_eq : d1 = dS := by
    have h1 : dirLine b d1 = dirLine b'' d1 := by have h := hR₁b; rw [hR₁d.2] at h; exact h.2.2
    have h2 : dirLine b dS = dirLine b'' dS := by have h := hbb'; rw [hSd.2] at h; exact h.2.2
    have hm1 : line b b'' ∈ d1.1 :=
      (dirLine_isLine b d1).line_eq (mem_dirLine b d1) (h1 ▸ mem_dirLine b'' d1) hbb'_ne ▸
        dirLine_mem b d1
    have hm2 : line b b'' ∈ dS.1 :=
      (dirLine_isLine b dS).line_eq (mem_dirLine b dS) (h2 ▸ mem_dirLine b'' dS) hbb'_ne ▸
        dirLine_mem b dS
    exact Boundary.eq_of_mem_mem hm1 hm2
  have hd2_eq : d2 = dS := by
    have h1 : dirLine a d2 = dirLine a' d2 := by have h := hR₂a; rw [hR₂d.2] at h; exact h.2.2
    have h2 : dirLine a dS = dirLine a' dS := by have h := haa'; rw [hSd.2] at h; exact h.2.2
    have hm1 : line a a' ∈ d2.1 :=
      (dirLine_isLine a d2).line_eq (mem_dirLine a d2) (h1 ▸ mem_dirLine a' d2) haa'_ne ▸
        dirLine_mem a d2
    have hm2 : line a a' ∈ dS.1 :=
      (dirLine_isLine a dS).line_eq (mem_dirLine a dS) (h2 ▸ mem_dirLine a' dS) haa'_ne ▸
        dirLine_mem a dS
    exact Boundary.eq_of_mem_mem hm1 hm2
  have hSeq : S = relComp R₂ R₁ := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have hx_dom : x ∈ Prod.fst '' R₁ := hR₁dom ▸ ⟨(x, y), hxy, rfl⟩
      obtain ⟨⟨x', z⟩, hxz, rfl⟩ := hx_dom
      have hz_dom2 : z ∈ Prod.fst '' R₂ := hR₂dom ▸ hR₁rng ▸ ⟨(x', z), hxz, rfl⟩
      obtain ⟨⟨z', y'⟩, hzy', rfl⟩ := hz_dom2
      have hdir1 : dirLine x' dS = dirLine z' dS := by
        rw [← hd1_eq]; have h := hxz; rw [hR₁d.2] at h; exact h.2.2
      have hdir2 : dirLine z' dS = dirLine y' dS := by
        rw [← hd2_eq]; have h := hzy'; rw [hR₂d.2] at h; exact h.2.2
      have hx'y' : (x', y') ∈ S := by
        rw [hSd.2]
        exact ⟨⟨(x', y), hxy, rfl⟩, hR₂rng ▸ ⟨(z', y'), hzy', rfl⟩, hdir1.trans hdir2⟩
      have hyy' : y = y' := hInjS.1 x' y y' hxy hx'y'
      exact ⟨z', hxz, hyy' ▸ hzy'⟩
    · rintro ⟨z, hxz, hzy⟩
      have hdir1 : dirLine x dS = dirLine z dS := by
        rw [← hd1_eq]; have h := hxz; rw [hR₁d.2] at h; exact h.2.2
      have hdir2 : dirLine z dS = dirLine y dS := by
        rw [← hd2_eq]; have h := hzy; rw [hR₂d.2] at h; exact h.2.2
      rw [hSd.2]
      exact ⟨hR₁dom ▸ ⟨(x, z), hxz, rfl⟩, hR₂rng ▸ ⟨(z, y), hzy, rfl⟩, hdir1.trans hdir2⟩
  refine ⟨(R₁, R₂), ⟨hR₁, hR₂, hR₁dom, hR₁rng, hR₂dom, hR₂rng, hSeq⟩, ?_⟩
  rintro ⟨R₁', R₂'⟩ ⟨hR₁', hR₂', hR₁'dom, hR₁'rng, hR₂'dom, hR₂'rng, hSeq'⟩
  have hR₁'a : (a, a) ∈ R₁' := by
    obtain ⟨d, hRd⟩ := hR₁'.1.1
    exact hRd.self_mem_of_mem_inter (hR₁'dom ▸ ha_dom) (hR₁'rng ▸ refl_left a b'')
  have hR₂'b' : (b'', b'') ∈ R₂' := by
    obtain ⟨d, hRd⟩ := hR₂'.1.1
    exact hRd.self_mem_of_mem_inter (hR₂'dom ▸ refl_right a b'') (hR₂'rng ▸ ⟨(b, b''), hbb', rfl⟩)
  have hR₂'a : (a, a') ∈ R₂' := by
    have h := haa'
    rw [hSeq'] at h
    obtain ⟨z, haz, hza'⟩ := h
    have hza : z = a := hR₁'.1.1.isPartialFun a z a haz hR₁'a
    exact hza ▸ hza'
  have hR₁'b : (b, b'') ∈ R₁' := by
    have h := hbb'
    rw [hSeq'] at h
    obtain ⟨z, hbz, hzb''⟩ := h
    have hzb : z = b'' := (hR₂'.1.isPartialInj hAffSp).2 z b'' b'' hzb'' hR₂'b'
    exact hzb ▸ hbz
  have h1 : R₁' = R₁ := huniq1 R₁' ⟨hR₁', hR₁'dom, hR₁'rng, hR₁'a, hR₁'b⟩
  have h2 : R₂' = R₂ := huniq2 R₂' ⟨hR₂', hR₂'dom, hR₂'rng, hR₂'b', hR₂'a⟩
  exact Prod.ext h1 h2

end ExistenceUniqueness

section TrivialBijections

variable {X : Type u} [Liner X]

omit [Liner X] in
private lemma relComp_eq_empty_of_disjoint {F G : Set (X × X)}
    (hdisj : (Prod.snd '' G) ∩ (Prod.fst '' F) = ∅) :
    relComp F G = ∅ := by
  ext ⟨x, y⟩
  simp only [relComp, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨z, hxz, hzy⟩
  exact not_mem_of_inter_eq_empty hdisj ⟨(x, z), hxz, rfl⟩ ⟨(z, y), hzy, rfl⟩

omit [Liner X] in
private lemma relComp_eq_singleton_of_inter_singleton {F G : Set (X × X)}
    (hF : IsPartialFun F) (hG : IsPartialInj G)
    {a b c : X} (hinter : (Prod.snd '' G) ∩ (Prod.fst '' F) = {c})
    (hGac : (a, c) ∈ G) (hFcb : (c, b) ∈ F) :
    relComp F G = {(a, b)} := by
  ext ⟨x, y⟩
  simp only [relComp, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hxz, hzy⟩
    have hz : z ∈ (Prod.snd '' G) ∩ (Prod.fst '' F) :=
      ⟨⟨(x, z), hxz, rfl⟩, ⟨(z, y), hzy, rfl⟩⟩
    rw [hinter, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨hG.2 x a z hxz hGac, hF z y b hzy hFcb⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨c, hGac, hFcb⟩

private lemma exists_line_and_not_mem (hAffSp : IsAffineSpace X) :
    ∃ (L : Set X) (b : X), IsLine L ∧ b ∉ L := by
  obtain ⟨L, hL, _, b, _, hbL⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  exact ⟨L, b, hL, hbL⟩

private lemma exists_line_through_and_not_mem (hAffSp : IsAffineSpace X) (a : X) :
    ∃ (L : Set X) (b : X), IsLine L ∧ a ∈ L ∧ b ∉ L := by
  obtain ⟨L, hL, _, z, _, hzL⟩ :=
    exists_line_and_point_not_mem_of_three_le_rank isFlat_univ hAffSp.three_le_rank
  by_cases ha : a ∈ L
  · exact ⟨L, z, hL, ha, hzL⟩
  · obtain ⟨x, hxL, y, hyL, hxy⟩ := hL.exists_two_ne
    have hax : a ≠ x := fun h => ha (h ▸ hxL)
    have hy : y ∉ line a x := by
      intro hy'
      have heq : line a x = L :=
        (line_eq_of_mem (refl_right a x) hy' hxy).symm.trans (hL.line_eq hxL hyL hxy)
      exact ha (heq ▸ refl_left a x)
    exact ⟨line a x, y, ⟨a, x, hax, rfl⟩, refl_left a x, hy⟩

private lemma exists_ne_on_line {L : Set X} (hL : IsLine L) (a : X) :
    ∃ a' ∈ L, a' ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hL.exists_two_ne
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya => hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

/-- **Theorem 13.3.17 (empty case).** -/
theorem empty_eq_comp_lineProj (hAffSp : IsAffineSpace X) :
    (∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = ∅) ∧
    (∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = ∅) ∧
    (∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = ∅) ∧
    (∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = ∅) := by
  obtain ⟨L, b, hL, hbL⟩ := exists_line_and_not_mem hAffSp
  obtain ⟨a, haL, a₁, ha₁L, haa₁⟩ := hL.exists_two_ne
  obtain ⟨S, ⟨hS, hSdom, hSab⟩, _⟩ := existsUnique_lineShift_of_not_mem hAffSp hL haL hbL
  set Λ := Prod.snd '' S
  have hΛ : IsLine Λ := hS.1.2.2
  have hbΛ : b ∈ Λ := ⟨(a, b), hSab, rfl⟩
  have hdisj : L ∩ Λ = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_of_isLine hΛ)
      (Set.nonempty_iff_ne_empty.mpr hne)).mp (hSdom ▸ hS.2)
    exact hbL (heq ▸ hbΛ)
  have haΛ : a ∉ Λ := fun h => not_mem_of_inter_eq_empty hdisj haL h
  have hab : a ≠ b := fun h => hbL (h ▸ haL)
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hconc1 : Concurrent (line a b) L :=
    Concurrent.of_inter_nonempty_ne hLab hL (fun h => hbL (h ▸ refl_right a b))
      ⟨a, refl_left a b, haL⟩
  have ha₁_not_Lab : a₁ ∉ line a b := by
    intro h
    have heq : line a b = L := (line_eq_of_mem (refl_left a b) h haa₁).symm.trans
      (hL.line_eq haL ha₁L haa₁)
    exact hbL (heq ▸ refl_right a b)
  obtain ⟨R₁, ⟨hR₁, _, hR₁rng, _, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_left a b, haL⟩
      (refl_right a b) hbL ha₁L ha₁_not_Lab
  obtain ⟨b', hb'Λ, hb'b⟩ := exists_ne_on_line hΛ b
  have hb'_not_Lab : b' ∉ line a b := by
    intro h
    have heq : line a b = Λ := (line_eq_of_mem (refl_right a b) h (Ne.symm hb'b)).symm.trans
      (hΛ.line_eq hbΛ hb'Λ (Ne.symm hb'b))
    exact haΛ (heq ▸ refl_left a b)
  have hconc2 : Concurrent Λ (line a b) :=
    Concurrent.of_inter_nonempty_ne hΛ hLab (fun h => haΛ (h ▸ refl_left a b))
      ⟨b, hbΛ, refl_right a b⟩
  obtain ⟨R₂, ⟨hR₂, hR₂dom, _, _, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨hbΛ, refl_right a b⟩
      hb'Λ hb'_not_Lab (refl_left a b) haΛ
  refine ⟨⟨S, S, hS, hS, ?_⟩, ⟨R₁, R₂, hR₁, hR₂, ?_⟩,
    ⟨S, relInv R₁, hS, hR₁.relInv hAffSp, ?_⟩, ⟨R₁, relInv S, hR₁, hS.relInv hAffSp, ?_⟩⟩
  · exact relComp_eq_empty_of_disjoint (by rw [hSdom, Set.inter_comm]; exact hdisj)
  · exact relComp_eq_empty_of_disjoint (by rw [hR₁rng, hR₂dom]; exact hdisj)
  · exact relComp_eq_empty_of_disjoint
      (by rw [relInv_fst_image, hR₁rng, Set.inter_comm]; exact hdisj)
  · exact relComp_eq_empty_of_disjoint (by rw [hR₁rng, relInv_fst_image]; exact hdisj)

/-- **Theorem 13.3.17 (singleton case `{(a, a)}`).** -/
theorem singleton_self_eq_comp_lineProj (hAffSp : IsAffineSpace X) (a : X) :
    (∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = {(a, a)}) ∧
    (∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = {(a, a)}) ∧
    (∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = {(a, a)}) ∧
    (∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = {(a, a)}) := by
  obtain ⟨L, b, hL, haL, hbL⟩ := exists_line_through_and_not_mem hAffSp a
  obtain ⟨S₁, ⟨hS₁, hS₁dom, hS₁ab⟩, _⟩ := existsUnique_lineShift_of_not_mem hAffSp hL haL hbL
  set Λ := Prod.snd '' S₁
  have hΛ : IsLine Λ := hS₁.1.2.2
  have hbΛ : b ∈ Λ := ⟨(a, b), hS₁ab, rfl⟩
  have hparLΛ : IsParallel L Λ := hS₁dom ▸ hS₁.2
  have hdisj : L ∩ Λ = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_of_isLine hΛ)
      (Set.nonempty_iff_ne_empty.mpr hne)).mp hparLΛ
    exact hbL (heq ▸ hbΛ)
  have hab : a ≠ b := fun h => hbL (h ▸ haL)
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  -- (1) Two shifts: S₂ ∘ S₁ = {(a, a)}
  obtain ⟨M, hM, _, hMdisj⟩ := exists_parallel_line_disjoint_union hAffSp hL hΛ hparLΛ
  obtain ⟨c₁, hc₁M, c₂, hc₂M, hc₁₂⟩ := hM.exists_two_ne
  have hc_ex : ∃ c ∈ M, c ∉ line a b := by
    by_cases h1 : c₁ ∈ line a b
    · refine ⟨c₂, hc₂M, fun h2 => ?_⟩
      have heq : M = line a b := (hM.line_eq hc₁M hc₂M hc₁₂).symm.trans
        (line_eq_of_mem h1 h2 hc₁₂)
      exact not_mem_of_inter_eq_empty hMdisj (heq ▸ refl_left a b) (Or.inl haL)
    · exact ⟨c₁, hc₁M, h1⟩
  obtain ⟨c, hcM, hc_not_Lab⟩ := hc_ex
  have hcL : c ∉ L := fun h => not_mem_of_inter_eq_empty hMdisj hcM (Or.inl h)
  have hac : a ≠ c := fun h => hcL (h ▸ haL)
  have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
  have hb_not_Lac : b ∉ line a c := by
    intro hb'
    have heq : line a b = line a c := line_eq_of_mem (refl_left a c) hb' hab
    exact hc_not_Lab (heq ▸ refl_right a c)
  obtain ⟨S₂', ⟨hS₂', hS₂'dom, hS₂'ab⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp hLac (refl_left a c) hb_not_Lac
  set S₂ := relInv S₂'
  have hS₂ : IsLineShift S₂ := hS₂'.relInv hAffSp
  have hS₂dom_eq : Prod.fst '' S₂ = Prod.snd '' S₂' := relInv_fst_image S₂'
  have hΛ_inter_S₂ : Λ ∩ (Prod.fst '' S₂) = {b} := by
    have hΛ' : IsLine (Prod.fst '' S₂) := hS₂.1.2.1
    have hb_in : b ∈ Λ ∩ (Prod.fst '' S₂) := ⟨hbΛ, hS₂dom_eq ▸ ⟨(a, b), hS₂'ab, rfl⟩⟩
    have hne : Λ ≠ Prod.fst '' S₂ := by
      intro heq
      have hpar_ac_L : IsParallel (line a c) L :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          hLac hΛ hL (heq ▸ hS₂dom_eq ▸ hS₂'dom ▸ hS₂'.2) (isParallel_symm hparLΛ)
      have heq_ac_L : line a c = L :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLac) (isFlat_of_isLine hL)
          ⟨a, refl_left a c, haL⟩).mp hpar_ac_L
      exact hcL (heq_ac_L ▸ refl_right a c)
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      exact (Concurrent.of_inter_nonempty_ne hΛ hΛ' hne ⟨b, hb_in⟩).2.2.unique hx hb_in
    · rintro rfl; exact hb_in
  have h1 : relComp S₂ S₁ = {(a, a)} :=
    relComp_eq_singleton_of_inter_singleton hS₂.1.1.isPartialFun (hS₁.1.isPartialInj hAffSp)
      hΛ_inter_S₂ hS₁ab hS₂'ab
  -- (2) Two shears: R ∘ R = {(a, a)}
  obtain ⟨a₁, ha₁L, ha₁a⟩ := exists_ne_on_line hL a
  have ha₁_not_Lab : a₁ ∉ line a b := by
    intro h
    have heq : line a b = L := (line_eq_of_mem (refl_left a b) h (Ne.symm ha₁a)).symm.trans
      (hL.line_eq haL ha₁L (Ne.symm ha₁a))
    exact hbL (heq ▸ refl_right a b)
  have hconcR : Concurrent L (line a b) :=
    Concurrent.of_inter_nonempty_ne hL hLab (fun h => hbL (h ▸ refl_right a b))
      ⟨a, haL, refl_left a b⟩
  obtain ⟨R, ⟨hR, hRdom, hRrng, hRaa, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconcR ⟨haL, refl_left a b⟩
      ha₁L ha₁_not_Lab (refl_right a b) hbL
  have hR_inter : (Prod.snd '' R) ∩ (Prod.fst '' R) = {a} := by
    rw [hRrng, hRdom, Set.inter_comm]
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx; exact hconcR.2.2.unique hx ⟨haL, refl_left a b⟩
    · rintro rfl; exact ⟨haL, refl_left x b⟩
  have h2 : relComp R R = {(a, a)} :=
    relComp_eq_singleton_of_inter_singleton hR.1.1.isPartialFun (hR.1.isPartialInj hAffSp)
      hR_inter hRaa hRaa
  -- (3) Shear ∘ Shift: R₃ ∘ S₁ = {(a, a)}
  have ha₁b : a₁ ≠ b := fun h => hbL (h ▸ ha₁L)
  have hLa₁b : IsLine (line a₁ b) := ⟨a₁, b, ha₁b, rfl⟩
  have ha_not_La₁b : a ∉ line a₁ b := by
    intro h
    have heq : line a₁ b = L := (line_eq_of_mem (refl_left a₁ b) h ha₁a).symm.trans
      (hL.line_eq ha₁L haL ha₁a)
    exact hbL (heq ▸ refl_right a₁ b)
  have hconc3 : Concurrent (line a₁ b) L :=
    Concurrent.of_inter_nonempty_ne hLa₁b hL (fun h => hbL (h ▸ refl_right a₁ b))
      ⟨a₁, refl_left a₁ b, ha₁L⟩
  obtain ⟨R₃, ⟨hR₃, hR₃dom, _, _, hR₃ba⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc3 ⟨refl_left a₁ b, ha₁L⟩
      (refl_right a₁ b) hbL haL ha_not_La₁b
  have h3_inter : Λ ∩ (Prod.fst '' R₃) = {b} := by
    rw [hR₃dom]
    have hne : Λ ≠ line a₁ b := fun h =>
      not_mem_of_inter_eq_empty hdisj ha₁L (h ▸ refl_left a₁ b)
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      exact (Concurrent.of_inter_nonempty_ne hΛ hLa₁b hne ⟨b, hbΛ, refl_right a₁ b⟩).2.2.unique
        hx ⟨hbΛ, refl_right a₁ b⟩
    · rintro rfl; exact ⟨hbΛ, refl_right a₁ x⟩
  have h3 : relComp R₃ S₁ = {(a, a)} :=
    relComp_eq_singleton_of_inter_singleton hR₃.1.1.isPartialFun (hS₁.1.isPartialInj hAffSp)
      h3_inter hS₁ab hR₃ba
  -- (4) Shift ∘ Shear: invert (3)
  have h4 : relComp (relInv S₁) (relInv R₃) = {(a, a)} := by
    rw [← relInv_relComp, h3]
    ext ⟨x, y⟩
    simp only [relInv, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  exact ⟨⟨S₁, S₂, hS₁, hS₂, h1⟩, ⟨R, R, hR, hR, h2⟩, ⟨S₁, R₃, hS₁, hR₃, h3⟩,
    ⟨relInv R₃, relInv S₁, hR₃.relInv hAffSp, hS₁.relInv hAffSp, h4⟩⟩

private lemma singleton_ne_eq_shear_comp_shift (hAffSp : IsAffineSpace X)
    {a b : X} (hab : a ≠ b) :
    ∃ S R : Set (X × X), IsLineShift S ∧ IsLineShear R ∧ relComp R S = {(a, b)} := by
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  obtain ⟨c, hc_not_Lab⟩ : ∃ c : X, c ∉ line a b := by
    by_contra h
    push Not at h
    have hrk : rank (Set.univ : Set X) ≤ 2 := by
      rw [← Set.eq_univ_of_forall h, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLab).2]
    exact absurd (hAffSp.three_le_rank.trans hrk) (by norm_num)
  have hbc : b ≠ c := fun h => hc_not_Lab (h ▸ refl_right a b)
  have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have ha_not_Lbc : a ∉ line b c := by
    intro h
    have heq : line b c = line a b := (line_eq_of_mem h (refl_left b c) hab).symm
    exact hc_not_Lab (heq ▸ refl_right b c)
  have hconc2 : Concurrent (line a b) (line b c) :=
    Concurrent.of_inter_nonempty_ne hLab hLbc (fun h => ha_not_Lbc (h ▸ refl_left a b))
      ⟨b, refl_right a b, refl_left b c⟩
  obtain ⟨R, ⟨hR, hRdom, _, hRbb, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_right a b, refl_left b c⟩
      (refl_left a b) ha_not_Lbc (refl_right b c) hc_not_Lab
  obtain ⟨S', ⟨hS', hS'dom, hS'ba⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp hLbc (refl_left b c) ha_not_Lbc
  set S := relInv S'
  have hS : IsLineShift S := hS'.relInv hAffSp
  have hinter : (Prod.snd '' S) ∩ (Prod.fst '' R) = {b} := by
    rw [relInv_snd_image, hS'dom, hRdom, Set.inter_comm]
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx; exact hconc2.2.2.unique hx ⟨refl_right a b, refl_left b c⟩
    · rintro rfl; exact ⟨refl_right a x, refl_left x c⟩
  exact ⟨S, R, hS, hR,
    relComp_eq_singleton_of_inter_singleton hR.1.1.isPartialFun (hS.1.isPartialInj hAffSp)
      hinter hS'ba hRbb⟩

/-- **Theorem 13.3.17 (singleton case `{(a, b)}` with `a ≠ b`).** -/
theorem singleton_ne_eq_comp_lineProj (hAffSp : IsAffineSpace X) {a b : X} (hab : a ≠ b) :
    (∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = {(a, b)}) ∧
    (∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = {(a, b)}) ∧
    (∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = {(a, b)}) ∧
    (∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = {(a, b)}) := by
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  obtain ⟨c, hc_not_Lab⟩ : ∃ c : X, c ∉ line a b := by
    by_contra h
    push Not at h
    have hrk : rank (Set.univ : Set X) ≤ 2 := by
      rw [← Set.eq_univ_of_forall h, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLab).2]
    exact absurd (hAffSp.three_le_rank.trans hrk) (by norm_num)
  have hac : a ≠ c := fun h => hc_not_Lab (h ▸ refl_left a b)
  have hbc : b ≠ c := fun h => hc_not_Lab (h ▸ refl_right a b)
  have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have ha_not_Lbc : a ∉ line b c := by
    intro h
    have heq : line b c = line a b := (line_eq_of_mem h (refl_left b c) hab).symm
    exact hc_not_Lab (heq ▸ refl_right b c)
  have hb_not_Lac : b ∉ line a c := by
    intro h
    have heq : line a c = line a b := (line_eq_of_mem (refl_left a c) h hab).symm
    exact hc_not_Lab (heq ▸ refl_right a c)
  -- (1) Shifts
  obtain ⟨S₁', ⟨hS₁', hS₁'dom, hS₁'ca⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp hLbc (refl_right b c) ha_not_Lbc
  set S₁ := relInv S₁'
  have hS₁ : IsLineShift S₁ := hS₁'.relInv hAffSp
  obtain ⟨S₂', ⟨hS₂', hS₂'dom, hS₂'bc⟩, _⟩ :=
    existsUnique_lineShift_of_not_mem hAffSp hLab (refl_right a b) hc_not_Lab
  set S₂ := relInv S₂'
  have hS₂ : IsLineShift S₂ := hS₂'.relInv hAffSp
  have hS₁rng : Prod.snd '' S₁ = line b c := by rw [relInv_snd_image, hS₁'dom]
  have hS₂dom_eq : Prod.fst '' S₂ = Prod.snd '' S₂' := relInv_fst_image S₂'
  have hdisj_S₂ : line a b ∩ Prod.fst '' S₂ = ∅ := by
    by_contra hne
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLab)
      (isFlat_of_isLine hS₂.1.2.1) (Set.nonempty_iff_ne_empty.mpr hne)).mp
      (hS₂dom_eq ▸ hS₂'dom ▸ hS₂'.2)
    exact hc_not_Lab (heq ▸ hS₂dom_eq ▸ ⟨(b, c), hS₂'bc, rfl⟩)
  have h1_inter : (Prod.snd '' S₁) ∩ (Prod.fst '' S₂) = {c} := by
    rw [hS₁rng]
    have hc_in : c ∈ line b c ∩ Prod.fst '' S₂ :=
      ⟨refl_right b c, hS₂dom_eq ▸ ⟨(b, c), hS₂'bc, rfl⟩⟩
    have hne : line b c ≠ Prod.fst '' S₂ := fun h =>
      not_mem_of_inter_eq_empty hdisj_S₂ (refl_right a b) (h ▸ refl_left b c)
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      exact (Concurrent.of_inter_nonempty_ne hLbc hS₂.1.2.1 hne ⟨c, hc_in⟩).2.2.unique hx hc_in
    · rintro rfl; exact hc_in
  have h1 : relComp S₂ S₁ = {(a, b)} :=
    relComp_eq_singleton_of_inter_singleton hS₂.1.1.isPartialFun (hS₁.1.isPartialInj hAffSp)
      h1_inter hS₁'ca hS₂'bc
  -- (2) Shears
  have hconc1 : Concurrent (line a c) (line b c) :=
    Concurrent.of_inter_nonempty_ne hLac hLbc (fun h => ha_not_Lbc (h ▸ refl_left a c))
      ⟨c, refl_right a c, refl_right b c⟩
  obtain ⟨R₁, ⟨hR₁, _, hR₁rng, _, hR₁ab⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_right a c, refl_right b c⟩
      (refl_left a c) ha_not_Lbc (refl_left b c) hb_not_Lac
  have hconc2 : Concurrent (line a b) (line b c) :=
    Concurrent.of_inter_nonempty_ne hLab hLbc (fun h => ha_not_Lbc (h ▸ refl_left a b))
      ⟨b, refl_right a b, refl_left b c⟩
  obtain ⟨R₂, ⟨hR₂, hR₂dom, _, hR₂bb, _⟩, _⟩ :=
    existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_right a b, refl_left b c⟩
      (refl_left a b) ha_not_Lbc (refl_right b c) hc_not_Lab
  have h2_inter : (Prod.snd '' R₁) ∩ (Prod.fst '' R₂) = {b} := by
    rw [hR₁rng, hR₂dom, Set.inter_comm]
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx; exact hconc2.2.2.unique hx ⟨refl_right a b, refl_left b c⟩
    · rintro rfl; exact ⟨refl_right a x, refl_left x c⟩
  have h2 : relComp R₂ R₁ = {(a, b)} :=
    relComp_eq_singleton_of_inter_singleton hR₂.1.1.isPartialFun (hR₁.1.isPartialInj hAffSp)
      h2_inter hR₁ab hR₂bb
  -- (3) and (4)
  obtain ⟨S₃, R₃, hS₃, hR₃, h3⟩ := singleton_ne_eq_shear_comp_shift hAffSp hab
  obtain ⟨S₄', R₄', hS₄', hR₄', h4'⟩ := singleton_ne_eq_shear_comp_shift hAffSp hab.symm
  have h4 : relComp (relInv S₄') (relInv R₄') = {(a, b)} := by
    rw [← relInv_relComp, h4']
    ext ⟨x, y⟩
    simp only [relInv, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  exact ⟨⟨S₁, S₂, hS₁, hS₂, h1⟩, ⟨R₁, R₂, hR₁, hR₂, h2⟩, ⟨S₃, R₃, hS₃, hR₃, h3⟩,
    ⟨relInv R₄', relInv S₄', hR₄'.relInv hAffSp, hS₄'.relInv hAffSp, h4⟩⟩

/-- **Theorem 13.3.17.** Every bijection `F` between subsets of cardinality `≤ 1` in an
affine space `X` is a composition of two line shifts, two line shears, a shear after a shift,
and a shift after a shear. -/
theorem subsingleton_eq_comp_lineProj (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    (hsub : F.Subsingleton) :
    (∃ S₁ S₂ : Set (X × X), IsLineShift S₁ ∧ IsLineShift S₂ ∧ relComp S₂ S₁ = F) ∧
    (∃ R₁ R₂ : Set (X × X), IsLineShear R₁ ∧ IsLineShear R₂ ∧ relComp R₂ R₁ = F) ∧
    (∃ S₃ R₃ : Set (X × X), IsLineShift S₃ ∧ IsLineShear R₃ ∧ relComp R₃ S₃ = F) ∧
    (∃ R₄ S₄ : Set (X × X), IsLineShear R₄ ∧ IsLineShift S₄ ∧ relComp S₄ R₄ = F) := by
  rcases hsub.eq_empty_or_singleton with rfl | ⟨⟨a, b⟩, rfl⟩
  · exact empty_eq_comp_lineProj hAffSp
  · by_cases hab : a = b
    · subst hab; exact singleton_self_eq_comp_lineProj hAffSp a
    · exact singleton_ne_eq_comp_lineProj hAffSp hab

/-- **Corollary 13.3.18.** For any affine space `X`, $\mathcal{I}_X^\#$ (and hence
$\mathcal{I}_X^\infty$) contains all bijections between subsets of cardinality `≤ 1`. -/
theorem inLineTraMonoid_of_subsingleton (hAffSp : IsAffineSpace X) {F : Set (X × X)}
    (hsub : F.Subsingleton) : InLineTraMonoid F := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hEq⟩ := (subsingleton_eq_comp_lineProj hAffSp hsub).1
  rw [← hEq]
  exact .comp (.of_lineShift hS₂) (.of_lineShift hS₁)

end TrivialBijections

section TwoTransitivity

variable {X : Type u} [Liner X]

private lemma relComp_lineProj_isLineAffinity (hAffSp : IsAffineSpace X)
    {P₁ P₂ : Set (X × X)} (hP₁ : IsLineProj P₁) (hP₂ : IsLineProj P₂)
    (hmid : Prod.snd '' P₁ = Prod.fst '' P₂) :
    IsLineAffinity (relComp P₂ P₁) ∧
      Prod.fst '' relComp P₂ P₁ = Prod.fst '' P₁ ∧
      Prod.snd '' relComp P₂ P₁ = Prod.snd '' P₂ := by
  have hdom : Prod.fst '' relComp P₂ P₁ = Prod.fst '' P₁ := by
    ext x
    simp only [Set.mem_image, Prod.exists, relComp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, haz, _⟩, rfl⟩; exact ⟨a, z, haz, rfl⟩
    · rintro ⟨a, z, haz, rfl⟩
      have hz : z ∈ Prod.fst '' P₂ := hmid ▸ ⟨(a, z), haz, rfl⟩
      obtain ⟨⟨z', y⟩, hzy, rfl⟩ := hz
      exact ⟨a, y, ⟨z', haz, hzy⟩, rfl⟩
  have hrng : Prod.snd '' relComp P₂ P₁ = Prod.snd '' P₂ := by
    ext y
    simp only [Set.mem_image, Prod.exists, relComp, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, ⟨z, _, hzb⟩, rfl⟩; exact ⟨z, b, hzb, rfl⟩
    · rintro ⟨z, b, hzb, rfl⟩
      have hz : z ∈ Prod.snd '' P₁ := hmid.symm ▸ ⟨(z, b), hzb, rfl⟩
      obtain ⟨⟨a, z'⟩, haz, rfl⟩ := hz
      exact ⟨a, b, ⟨z', haz, hzb⟩, rfl⟩
  refine ⟨⟨isPartialInj_relComp (hP₂.isPartialInj hAffSp) (hP₁.isPartialInj hAffSp),
    hdom ▸ hP₁.2.1, hrng ▸ hP₂.2.2,
    .comp (.of_lineProj hP₂) (.of_lineProj hP₁)⟩, hdom, hrng⟩

/-- **Theorem 13.3.19.** For every affine space `X` and points `a ≠ b`, `a' ≠ b'`, there exists
a line affinity `F : line a b → line a' b'` mapping `(a, a') ∈ F` and `(b, b') ∈ F`,
which is the composition of either two line shears or two line shifts. -/
theorem exists_lineAffinity_two_points (hAffSp : IsAffineSpace X)
    {a b a' b' : X} (hab : a ≠ b) (ha'b' : a' ≠ b') :
    ∃ P₁ P₂ : Set (X × X),
      ((IsLineShear P₁ ∧ IsLineShear P₂) ∨ (IsLineShift P₁ ∧ IsLineShift P₂)) ∧
      IsLineAffinity (relComp P₂ P₁) ∧
      Prod.fst '' relComp P₂ P₁ = line a b ∧ Prod.snd '' relComp P₂ P₁ = line a' b' ∧
      (a, a') ∈ relComp P₂ P₁ ∧ (b, b') ∈ relComp P₂ P₁ := by
  have hLab : IsLine (line a b) := ⟨a, b, hab, rfl⟩
  have hLa'b' : IsLine (line a' b') := ⟨a', b', ha'b', rfl⟩
  -- Point c ∉ line a b ∪ line a' b'
  obtain ⟨c, hc_not_Lab, hc_not_La'b'⟩ : ∃ c : X, c ∉ line a b ∧ c ∉ line a' b' := by
    by_contra h
    push Not at h
    have hcov : (Set.univ : Set X) ⊆ line a b ∪ line a' b' := by
      intro x _; by_cases hx : x ∈ line a b
      · exact Or.inl hx
      · exact Or.inr (h x hx)
    have hfin : ¬ (Set.univ : Set X) ⊆ line a b ∪ line a' b' := by
      -- Since rank X ≥ 3, X cannot be covered by 2 lines (3-long).
      -- Use Proposition 1.4.3 (not_subset_union_two_proper_flats or similar).
      intro hsub
      obtain ⟨x, hx⟩ : ∃ x, x ∉ line a b := by
        by_contra h1; push Not at h1
        have hrk : rank (Set.univ : Set X) ≤ 2 := by
          rw [← Set.eq_univ_of_forall h1, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLab).2]
        exact absurd (hAffSp.three_le_rank.trans hrk) (by norm_num)
      obtain ⟨y, hy⟩ : ∃ y, y ∉ line a' b' := by
        by_contra h1; push Not at h1
        have hrk : rank (Set.univ : Set X) ≤ 2 := by
          rw [← Set.eq_univ_of_forall h1, ((isLine_iff_isFlat_and_rank_eq_two _).mp hLa'b').2]
        exact absurd (hAffSp.three_le_rank.trans hrk) (by norm_num)
      have hx' : x ∈ line a' b' := (hsub (Set.mem_univ x)).resolve_left hx
      have hy' : y ∈ line a b := (hsub (Set.mem_univ y)).resolve_right hy
      have hxy : x ≠ y := fun h1 => hx (h1 ▸ hy')
      obtain ⟨z, hz, hzx, hzy⟩ := hAffSp.isLong_three.exists_third_point hxy
      rcases hsub (Set.mem_univ z) with hz1 | hz2
      · have heq : line x y = line a b :=
          (line_eq_of_mem (refl_right x y) hz (Ne.symm hzy)).symm.trans
            (line_eq_of_mem hy' hz1 (Ne.symm hzy))
        exact hx (heq ▸ refl_left x y)
      · have heq : line x y = line a' b' :=
          (line_eq_of_mem (refl_left x y) hz (Ne.symm hzx)).symm.trans
            (line_eq_of_mem hx' hz2 (Ne.symm hzx))
        exact hy (heq ▸ refl_right x y)
    exact hfin hcov
  -- Case 1: a = a'
  by_cases haa' : a = a'
  · subst haa'
    have hac : a ≠ c := fun h => hc_not_Lab (h ▸ refl_left a b)
    have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
    have hb_not_Lac : b ∉ line a c := fun h =>
      hc_not_Lab ((line_eq_of_mem (refl_left a c) h hab).symm ▸ refl_right a c)
    have hb'_not_Lac : b' ∉ line a c := fun h =>
      hc_not_La'b' ((line_eq_of_mem (refl_left a c) h ha'b').symm ▸ refl_right a c)
    have hconc1 : Concurrent (line a b) (line a c) :=
      Concurrent.of_inter_nonempty_ne hLab hLac (fun h => hc_not_Lab (h ▸ refl_right a c))
        ⟨a, refl_left a b, refl_left a c⟩
    have hconc2 : Concurrent (line a c) (line a b') :=
      Concurrent.of_inter_nonempty_ne hLac hLa'b' (fun h => hc_not_La'b' (h ▸ refl_right a c))
        ⟨a, refl_left a c, refl_left a b'⟩
    obtain ⟨R₁, ⟨hR₁, hR₁dom, hR₁rng, hR₁a, hR₁bc⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_left a b, refl_left a c⟩
        (refl_right a b) hb_not_Lac (refl_right a c) hc_not_Lab
    obtain ⟨R₂, ⟨hR₂, hR₂dom, hR₂rng, hR₂a, hR₂cb'⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_left a c, refl_left a b'⟩
        (refl_right a c) hc_not_La'b' (refl_right a b') hb'_not_Lac
    obtain ⟨hAff, hdom, hrng⟩ :=
      relComp_lineProj_isLineAffinity hAffSp hR₁.1 hR₂.1 (hR₁rng.trans hR₂dom.symm)
    exact ⟨R₁, R₂, Or.inl ⟨hR₁, hR₂⟩, hAff, hdom.trans hR₁dom, hrng.trans hR₂rng,
      ⟨a, hR₁a, hR₂a⟩, ⟨c, hR₁bc, hR₂cb'⟩⟩
  -- Case 2: b = b'
  by_cases hbb' : b = b'
  · subst hbb'
    have hbc : b ≠ c := fun h => hc_not_Lab (h ▸ refl_right a b)
    have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
    have ha_not_Lbc : a ∉ line b c := fun h =>
      hc_not_Lab ((line_eq_of_mem h (refl_left b c) hab).symm ▸ refl_right b c)
    have ha'_not_Lbc : a' ∉ line b c := fun h =>
      hc_not_La'b' ((line_eq_of_mem h (refl_left b c) ha'b').symm ▸ refl_right b c)
    have hconc1 : Concurrent (line a b) (line b c) :=
      Concurrent.of_inter_nonempty_ne hLab hLbc (fun h => hc_not_Lab (h ▸ refl_right b c))
        ⟨b, refl_right a b, refl_left b c⟩
    have hconc2 : Concurrent (line b c) (line a' b) :=
      Concurrent.of_inter_nonempty_ne hLbc hLa'b' (fun h => hc_not_La'b' (h ▸ refl_right b c))
        ⟨b, refl_left b c, refl_right a' b⟩
    obtain ⟨R₁, ⟨hR₁, hR₁dom, hR₁rng, hR₁b, hR₁ac⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_right a b, refl_left b c⟩
        (refl_left a b) ha_not_Lbc (refl_right b c) hc_not_Lab
    obtain ⟨R₂, ⟨hR₂, hR₂dom, hR₂rng, hR₂b, hR₂ca'⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_left b c, refl_right a' b⟩
        (refl_right b c) hc_not_La'b' (refl_left a' b) ha'_not_Lbc
    obtain ⟨hAff, hdom, hrng⟩ :=
      relComp_lineProj_isLineAffinity hAffSp hR₁.1 hR₂.1 (hR₁rng.trans hR₂dom.symm)
    exact ⟨R₁, R₂, Or.inl ⟨hR₁, hR₂⟩, hAff, hdom.trans hR₁dom, hrng.trans hR₂rng,
      ⟨c, hR₁ac, hR₂ca'⟩, ⟨b, hR₁b, hR₂b⟩⟩
  -- Case 3: a' ∉ line a b ∧ b ∉ line a' b'
  by_cases h3 : a' ∉ line a b ∧ b ∉ line a' b'
  · obtain ⟨ha'_not, hb_not⟩ := h3
    have hba' : b ≠ a' := fun h => ha'_not (h ▸ refl_right a b)
    have hLba' : IsLine (line b a') := ⟨b, a', hba', rfl⟩
    have ha_not_Lba' : a ∉ line b a' := fun h =>
      ha'_not ((line_eq_of_mem h (refl_left b a') hab).symm ▸ refl_right b a')
    have hb'_not_Lba' : b' ∉ line b a' := fun h =>
      hb_not ((line_eq_of_mem (refl_right b a') h ha'b').symm ▸ refl_left b a')
    have hconc1 : Concurrent (line a b) (line b a') :=
      Concurrent.of_inter_nonempty_ne hLab hLba' (fun h => ha'_not (h ▸ refl_right b a'))
        ⟨b, refl_right a b, refl_left b a'⟩
    have hconc2 : Concurrent (line b a') (line a' b') :=
      Concurrent.of_inter_nonempty_ne hLba' hLa'b' (fun h => hb_not (h ▸ refl_left b a'))
        ⟨a', refl_right b a', refl_left a' b'⟩
    obtain ⟨R₁, ⟨hR₁, hR₁dom, hR₁rng, hR₁b, hR₁aa'⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_right a b, refl_left b a'⟩
        (refl_left a b) ha_not_Lba' (refl_right b a') ha'_not
    obtain ⟨R₂, ⟨hR₂, hR₂dom, hR₂rng, hR₂a', hR₂bb'⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_right b a', refl_left a' b'⟩
        (refl_left b a') hb_not (refl_right a' b') hb'_not_Lba'
    obtain ⟨hAff, hdom, hrng⟩ :=
      relComp_lineProj_isLineAffinity hAffSp hR₁.1 hR₂.1 (hR₁rng.trans hR₂dom.symm)
    exact ⟨R₁, R₂, Or.inl ⟨hR₁, hR₂⟩, hAff, hdom.trans hR₁dom, hrng.trans hR₂rng,
      ⟨a', hR₁aa', hR₂a'⟩, ⟨b, hR₁b, hR₂bb'⟩⟩
  -- Case 4: b' ∉ line a b ∧ a ∉ line a' b'
  by_cases h4 : b' ∉ line a b ∧ a ∉ line a' b'
  · obtain ⟨hb'_not, ha_not⟩ := h4
    have hab' : a ≠ b' := fun h => hb'_not (h ▸ refl_left a b)
    have hLab' : IsLine (line a b') := ⟨a, b', hab', rfl⟩
    have hb_not_Lab' : b ∉ line a b' := fun h =>
      hb'_not ((line_eq_of_mem (refl_left a b') h hab).symm ▸ refl_right a b')
    have ha'_not_Lab' : a' ∉ line a b' := fun h =>
      ha_not ((line_eq_of_mem h (refl_right a b') ha'b').symm ▸ refl_left a b')
    have hconc1 : Concurrent (line a b) (line a b') :=
      Concurrent.of_inter_nonempty_ne hLab hLab' (fun h => hb'_not (h ▸ refl_right a b'))
        ⟨a, refl_left a b, refl_left a b'⟩
    have hconc2 : Concurrent (line a b') (line a' b') :=
      Concurrent.of_inter_nonempty_ne hLab' hLa'b' (fun h => ha_not (h ▸ refl_left a b'))
        ⟨b', refl_right a b', refl_right a' b'⟩
    obtain ⟨R₁, ⟨hR₁, hR₁dom, hR₁rng, hR₁a, hR₁bb'⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc1 ⟨refl_left a b, refl_left a b'⟩
        (refl_right a b) hb_not_Lab' (refl_right a b') hb'_not
    obtain ⟨R₂, ⟨hR₂, hR₂dom, hR₂rng, hR₂b', hR₂aa'⟩, _⟩ :=
      existsUnique_lineShear_of_concurrent hAffSp hconc2 ⟨refl_right a b', refl_right a' b'⟩
        (refl_left a b') ha_not (refl_left a' b') ha'_not_Lab'
    obtain ⟨hAff, hdom, hrng⟩ :=
      relComp_lineProj_isLineAffinity hAffSp hR₁.1 hR₂.1 (hR₁rng.trans hR₂dom.symm)
    exact ⟨R₁, R₂, Or.inl ⟨hR₁, hR₂⟩, hAff, hdom.trans hR₁dom, hrng.trans hR₂rng,
      ⟨a, hR₁a, hR₂aa'⟩, ⟨b', hR₁bb', hR₂b'⟩⟩
  -- Case 5: line a b = line a' b'
  have heq_lines : line a b = line a' b' := by
    by_contra hne
    push Not at h3 h4
    by_cases ha' : a' ∈ line a b
    · have hb' : b' ∉ line a b := fun hb' => hne (line_eq_of_mem ha' hb' ha'b').symm
      have ha : a ∈ line a' b' := h4 hb'
      have hb : b ∉ line a' b' := fun hb => hne (line_eq_of_mem ha hb hab)
      exact haa' ((Concurrent.of_inter_nonempty_ne hLab hLa'b' hne
        ⟨a, refl_left a b, ha⟩).2.2.unique
        ⟨refl_left a b, ha⟩ ⟨ha', refl_left a' b'⟩)
    · have hb : b ∈ line a' b' := h3 ha'
      have ha : a ∉ line a' b' := fun ha => hne (line_eq_of_mem ha hb hab)
      have hb' : b' ∈ line a b := by
        by_contra hb'; exact ha (h4 hb')
      exact hbb' ((Concurrent.of_inter_nonempty_ne hLab hLa'b' hne
        ⟨b, refl_right a b, hb⟩).2.2.unique
        ⟨refl_right a b, hb⟩ ⟨hb', refl_right a' b'⟩)
  have hac : a ≠ c := fun h => hc_not_Lab (h ▸ refl_left a b)
  have ha'c : a' ≠ c := fun h => hc_not_La'b' (h ▸ refl_left a' b')
  have hLac : IsLine (line a c) := ⟨a, c, hac, rfl⟩
  have hLa'c : IsLine (line a' c) := ⟨a', c, ha'c, rfl⟩
  have hb_not_Lac : b ∉ line a c := fun h =>
    hc_not_Lab ((line_eq_of_mem (refl_left a c) h hab).symm ▸ refl_right a c)
  have hb'_not_La'c : b' ∉ line a' c := fun h =>
    hc_not_La'b' ((line_eq_of_mem (refl_left a' c) h ha'b').symm ▸ refl_right a' c)
  obtain ⟨L, ⟨hL, hbL, hparL⟩, _⟩ :=
    existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hLac hb_not_Lac
  obtain ⟨L', ⟨hL', hb'L', hparL'⟩, _⟩ :=
    existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hLa'c hb'_not_La'c
  have hP0 : IsPlane (flatHull (insert c (line a b))) := isPlane_flatHull_insert hLab hc_not_Lab
  have hL_sub : L ⊆ flatHull (insert c (line a b)) :=
    (hparL.1 b hbL).trans (flatHull_minimal hP0.1 (Set.insert_subset
      (subset_flatHull _ (Or.inr (refl_right a b)))
      (hP0.1 a (subset_flatHull _ (Or.inr (refl_left a b))) c (subset_flatHull _ (Or.inl rfl)))))
  have hL'_sub : L' ⊆ flatHull (insert c (line a b)) :=
    (hparL'.1 b' hb'L').trans (flatHull_minimal hP0.1 (Set.insert_subset
      (subset_flatHull _ (Or.inr (heq_lines ▸ refl_right a' b')))
      (hP0.1 a' (subset_flatHull _ (Or.inr (heq_lines ▸ refl_left a' b'))) c
        (subset_flatHull _ (Or.inl rfl)))))
  have hL_not_par_L' : ¬ IsParallel L L' := by
    intro hpar
    have hpar_ac_a'c : IsParallel (line a c) (line a' c) :=
      isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
        hLac hL hLa'c (isParallel_symm hparL)
        (isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
          hL hL' hLa'c hpar hparL')
    have heq_ac : line a c = line a' c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLac) (isFlat_of_isLine hLa'c)
        ⟨c, refl_right a c, refl_right a' c⟩).mp hpar_ac_a'c
    have ha'_in : a' ∈ line a c := heq_ac ▸ refl_left a' c
    have heq_ab_ac : line a b = line a c :=
      (line_eq_of_mem (refl_left a b) (heq_lines ▸ refl_left a' b') haa').symm.trans
        (line_eq_of_mem (refl_left a c) ha'_in haa')
    exact hc_not_Lab (heq_ab_ac ▸ refl_right a c)
  have hLL'_ne : (L ∩ L').Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hrk : rank (L ∪ L') ≤ 3 :=
      (rank_mono (Set.union_subset hL_sub hL'_sub)).trans (le_of_eq hP0.2)
    exact hL_not_par_L' ((isParallel_lines_iff hAffSp.isKRanked_three hL hL').mpr
      ⟨hrk, Or.inr hemp⟩)
  obtain ⟨c', hc'L, hc'L'⟩ := hLL'_ne
  have hcc' : c ≠ c' := by
    rintro rfl
    have heq : L = line a c :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_of_isLine hLac)
        ⟨c, hc'L, refl_right a c⟩).mp hparL
    exact hb_not_Lac (heq ▸ hbL)
  have hLcc' : IsLine (line c c') := ⟨c, c', hcc', rfl⟩
  have hLcc'_sub : line c c' ⊆ flatHull (insert c (line a b)) :=
    hP0.1 c (subset_flatHull _ (Or.inl rfl)) c' (hL_sub hc'L)
  have hpara1 : Concurrent (line a b) (line c c') ∨ IsParallel (line a b) (line c c') := by
    by_cases hinter : (line a b ∩ line c c').Nonempty
    · exact Or.inl (Concurrent.of_inter_nonempty_ne hLab hLcc'
        (fun h => hc_not_Lab (h ▸ refl_left c c')) hinter)
    · rw [Set.not_nonempty_iff_eq_empty] at hinter
      have hrk : rank (line a b ∪ line c c') ≤ 3 :=
        (rank_mono (Set.union_subset
          ((Set.subset_insert c (line a b)).trans (subset_flatHull _)) hLcc'_sub)).trans
          (le_of_eq hP0.2)
      exact Or.inr ((isParallel_lines_iff hAffSp.isKRanked_three hLab hLcc').mpr
        ⟨hrk, Or.inr hinter⟩)
  have ha_not_Lcc' : a ∉ line c c' := by
    intro ha_in
    -- Wait: a COULD be on line c c' if c' ∈ line a c,
    -- which is impossible because c' ∈ L ∥ line a c and L ≠ line a c!
    have hdisj_L : L ∩ line a c = ∅ := by
      by_contra hne
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL) (isFlat_of_isLine hLac)
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hparL
      exact hb_not_Lac (heq ▸ hbL)
    -- Wait: if a ∈ line c c', then line c c' = line a c, so c' ∈ line a c, contradicting hdisj_L!
    have heq : line c c' = line a c := (line_eq_of_mem ha_in (refl_left c c') hac).symm
    exact not_mem_of_inter_eq_empty hdisj_L hc'L (heq ▸ refl_right c c')
  have ha'_not_Lcc' : a' ∉ line c c' := by
    intro ha'_in
    have hdisj_L' : L' ∩ line a' c = ∅ := by
      by_contra hne
      have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL')
        (isFlat_of_isLine hLa'c)
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hparL'
      exact hb'_not_La'c (heq ▸ hb'L')
    have heq : line c c' = line a' c := (line_eq_of_mem ha'_in (refl_left c c') ha'c).symm
    exact not_mem_of_inter_eq_empty hdisj_L' hc'L' (heq ▸ refl_right c c')
  obtain ⟨P₁, ⟨hP₁, hP₁dom, hP₁rng, hP₁ac⟩, _⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hLab hLcc' hpara1
      (refl_left a b) ha_not_Lcc' (refl_left c c') hc_not_Lab
  have hpara2 : Concurrent (line c c') (line a' b') ∨ IsParallel (line c c') (line a' b') := by
    rw [← heq_lines]
    rcases hpara1 with hc1 | hp1
    · exact Or.inl hc1.symm
    · exact Or.inr (isParallel_symm hp1)
  obtain ⟨P₂, ⟨hP₂, hP₂dom, hP₂rng, hP₂ca'⟩, _⟩ :=
    existsUnique_lineProj_of_paraconcurrent hAffSp hLcc' hLa'b' hpara2
      (refl_left c c') hc_not_La'b' (refl_left a' b') ha'_not_Lcc'
  -- Check (b, c') ∈ P₁ and (c', b') ∈ P₂
  have hP₁bc' : (b, c') ∈ P₁ := by
    obtain ⟨d₁, hP₁d⟩ := hP₁.1
    have hLac_d₁ : line a c ∈ d₁.1 := by
      have h := hP₁ac; rw [hP₁d.2] at h
      exact ((dirLine_isLine a d₁).line_eq (mem_dirLine a d₁) (h.2.2 ▸ mem_dirLine c d₁) hac) ▸
        dirLine_mem a d₁
    have hL_d₁ : L ∈ d₁.1 := by
      rw [← d₁.parallelClass_eq hLac_d₁]
      exact ⟨hL, hparL⟩
    rw [hP₁d.2]
    refine ⟨hP₁dom ▸ refl_right a b, hP₁rng ▸ refl_right c c', ?_⟩
    rw [dirLine_eq_of_mem hL_d₁ hbL, dirLine_eq_of_mem hL_d₁ hc'L]
  have hP₂c'b' : (c', b') ∈ P₂ := by
    obtain ⟨d₂, hP₂d⟩ := hP₂.1
    have hLa'c_d₂ : line a' c ∈ d₂.1 := by
      have h := hP₂ca'; rw [hP₂d.2] at h
      exact ((dirLine_isLine c d₂).line_eq (h.2.2 ▸ mem_dirLine a' d₂) (mem_dirLine c d₂) ha'c) ▸
        dirLine_mem c d₂
    have hL'_d₂ : L' ∈ d₂.1 := by
      rw [← d₂.parallelClass_eq hLa'c_d₂]
      exact ⟨hL', hparL'⟩
    rw [hP₂d.2]
    refine ⟨hP₂dom ▸ refl_right c c', hP₂rng ▸ refl_right a' b', ?_⟩
    rw [dirLine_eq_of_mem hL'_d₂ hc'L', dirLine_eq_of_mem hL'_d₂ hb'L']
  obtain ⟨hAff, hdom, hrng⟩ :=
    relComp_lineProj_isLineAffinity hAffSp hP₁ hP₂ (hP₁rng.trans hP₂dom.symm)
  have htype : (IsLineShear P₁ ∧ IsLineShear P₂) ∨ (IsLineShift P₁ ∧ IsLineShift P₂) := by
    rcases hpara1 with hc1 | hp1
    · exact Or.inl ⟨⟨hP₁, hP₁dom ▸ hP₁rng ▸ hc1.2.2⟩,
        ⟨hP₂, hP₂dom ▸ hP₂rng ▸ heq_lines ▸ hc1.symm.2.2⟩⟩
    · exact Or.inr ⟨⟨hP₁, hP₁dom ▸ hP₁rng ▸ hp1⟩,
        ⟨hP₂, hP₂dom ▸ hP₂rng ▸ heq_lines ▸ isParallel_symm hp1⟩⟩
  exact ⟨P₁, P₂, htype, hAff, hdom.trans hP₁dom, hrng.trans hP₂rng,
    ⟨c, hP₁ac, hP₂ca'⟩, ⟨c', hP₁bc', hP₂c'b'⟩⟩

end TwoTransitivity

end Liner
