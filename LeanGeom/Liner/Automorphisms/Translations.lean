import Mathlib.Data.Nat.Prime.Basic
import LeanGeom.Liner.Automorphisms.Dilations

/-!
# Translations of Liners (Chapter 12, §12.2)

Formalizes the core theory of translations from §12.2:
- `orbitLines` ($\overline{A} := \{\overline{x\,y} : xy \in A\}$)
- `IsTranslation.orbitLines_isSpread`, `IsTranslation.orbitLines_map_eq`,
  `IsTranslation.orbitLines_isParallel` (Prop 12.2.1)
- `IsTranslation.orbitLines_pow_eq` (Prop 12.2.2)
- `IsTranslation.apply_eq_of_not_mem_line` (Claim 12.2.5) and
  `IsTranslation.eq_of_apply_eq` (Prop 12.2.4)
- `traSubgroup`, `traSubgroup_normal` (Prop 12.2.6)
- `IsTranslation.comm_of_orbitLines_ne` (Claim 12.2.8),
  `traSubgroup_comm` (Claim 12.2.9),
  `IsTranslation.pow_eq_one_iff_of_orbitLines_ne` (Claim 12.2.10),
  `traSubgroup_elementary` (Claim 12.2.11, Thm 12.2.7)
-/

universe u

namespace Liner

variable {X : Type u} [Liner X]

/-- The family of flats $\overline{A} := \{\overline{x\,A(x)} : x \in X\}$ associated with
an automorphism `A`. -/
def orbitLines (A : LinerEquiv X X) : Set (Set X) :=
  {L : Set X | ∃ x : X, L = line x (A x)}

theorem line_mem_orbitLines (A : LinerEquiv X X) (x : X) :
    line x (A x) ∈ orbitLines A :=
  ⟨x, rfl⟩

theorem IsTranslation.apply_ne_self {T : LinerEquiv X X} (hT : IsTranslation T)
    (hne : T ≠ 1) (x : X) : T x ≠ x := by
  have hfix : fixSet T = ∅ := hT.2.resolve_left hne
  intro hx
  have : x ∈ (∅ : Set X) := hfix ▸ hx
  exact this

/-- Proposition 12.2.1 (part 1): For every non-identity translation `T`, `T '' L = L`
for every `L ∈ orbitLines T`. -/
theorem IsTranslation.orbitLines_map_eq {T : LinerEquiv X X} (hT : IsTranslation T)
    (hne : T ≠ 1) {L : Set X} (hL : L ∈ orbitLines T) : T '' L = L := by
  obtain ⟨x, rfl⟩ := hL
  have hne_x : x ≠ T x := (hT.apply_ne_self hne x).symm
  have hline : IsLine (line x (T x)) := ⟨x, T x, hne_x, rfl⟩
  refine (isParallel_iff_eq_of_inter_nonempty
    ((T.isFlat_image_iff _).mpr (isFlat_line x (T x))) (isFlat_line x (T x)) ?_).mp
    (hT.1 _ hline)
  exact ⟨T x, ⟨x, pair_subset_line x (T x) (by simp), rfl⟩,
    pair_subset_line x (T x) (by simp)⟩

/-- Proposition 12.2.1 (part 2): For every non-identity translation `T`, `orbitLines T`
is a spread of lines in `X`. -/
theorem IsTranslation.orbitLines_isSpread {T : LinerEquiv X X} (hT : IsTranslation T)
    (hne : T ≠ 1) : IsSpread (orbitLines T) := by
  refine ⟨?_, fun x => ⟨line x (T x), ⟨line_mem_orbitLines T x,
    pair_subset_line x (T x) (by simp)⟩, ?_⟩⟩
  · rintro L ⟨x, rfl⟩
    exact ⟨x, T x, (hT.apply_ne_self hne x).symm, rfl⟩
  · rintro L ⟨hLmem, hxL⟩
    have hTL : T '' L = L := hT.orbitLines_map_eq hne hLmem
    have hTxL : T x ∈ L := hTL ▸ ⟨x, hxL, rfl⟩
    obtain ⟨u, rfl⟩ := hLmem
    exact (line_eq_of_mem hxL hTxL (hT.apply_ne_self hne x).symm).symm

/-- Proposition 12.2.1 (part 3): If `X` is 3-ranked and `T` is a non-identity translation,
then any two lines in `orbitLines T` are parallel. -/
theorem IsTranslation.orbitLines_isParallel (h3rk : IsKRanked X 3)
    {T : LinerEquiv X X} (hT : IsTranslation T) (hne : T ≠ 1)
    {L Λ : Set X} (hL : L ∈ orbitLines T) (hΛ : Λ ∈ orbitLines T) :
    IsParallel L Λ := by
  obtain ⟨x, rfl⟩ := hL
  obtain ⟨u, rfl⟩ := hΛ
  by_cases hxu : x ∈ line u (T u)
  · have hsp := hT.orbitLines_isSpread hne
    have heq : line x (T x) = line u (T u) :=
      (hsp.2 x).unique ⟨line_mem_orbitLines T x, pair_subset_line x (T x) (by simp)⟩
        ⟨line_mem_orbitLines T u, hxu⟩
    rw [heq]
    exact isParallel_refl _
  · have hxu_ne : x ≠ u := by
      rintro rfl
      exact hxu (pair_subset_line x (T x) (by simp))
    have hLxu : IsLine (line x u) := ⟨x, u, hxu_ne, rfl⟩
    have hpar : IsParallel (T '' line x u) (line x u) := hT.1 _ hLxu
    have hTxu : T '' line x u = line (T x) (T u) := T.image_line x u
    rw [hTxu] at hpar
    have hsp := hT.orbitLines_isSpread hne
    have hL1 : IsLine (line x (T x)) := hsp.1 _ (line_mem_orbitLines T x)
    have hL2 : IsLine (line u (T u)) := hsp.1 _ (line_mem_orbitLines T u)
    have hdisj : line x (T x) ∩ line u (T u) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz1 hz2
      have heq : line x (T x) = line u (T u) :=
        (hsp.2 z).unique ⟨line_mem_orbitLines T x, hz1⟩ ⟨line_mem_orbitLines T u, hz2⟩
      exact hxu (heq ▸ pair_subset_line x (T x) (by simp))
    have hsub : line x (T x) ∪ line u (T u) ⊆ flatHull ({x, u, T u} : Set X) := by
      have hTu_mem : T u ∈ flatHull ({x, u, T u} : Set X) :=
        subset_flatHull _ (by simp)
      have hTx_mem : T x ∈ flatHull ({x, u, T u} : Set X) := by
        have h1 : line (T x) (T u) ⊆ flatHull (insert (T u) (line x u)) :=
          hpar.1 (T u) (pair_subset_line (T x) (T u) (by simp))
        have h2 : flatHull (insert (T u) (line x u)) ⊆ flatHull ({x, u, T u} : Set X) := by
          refine flatHull_minimal (isFlat_flatHull _) ?_
          intro z hz
          rcases Set.mem_insert_iff.mp hz with rfl | hz'
          · exact hTu_mem
          · exact isFlat_flatHull _ x (subset_flatHull _ (by simp))
              u (subset_flatHull _ (by simp)) hz'
        exact h2 (h1 (pair_subset_line (T x) (T u) (by simp)))
      refine Set.union_subset ?_ ?_
      · exact isFlat_flatHull _ x (subset_flatHull _ (by simp)) (T x) hTx_mem
      · exact isFlat_flatHull _ u (subset_flatHull _ (by simp)) (T u) hTu_mem
    have hrk : rank (line x (T x) ∪ line u (T u)) ≤ 3 :=
      (rank_le_mk_of_subset_flatHull hsub).trans (mk_triple_le_three x u (T u))
    exact (isParallel_lines_iff h3rk hL1 hL2).mpr ⟨hrk, Or.inr hdisj⟩

/-- Helper for Prop 12.2.2: `T^n(x) ∈ line x (T x)` for every `n : ℕ`. -/
theorem IsTranslation.pow_apply_mem_line {T : LinerEquiv X X} (hT : IsTranslation T)
    (hne : T ≠ 1) (n : ℕ) (x : X) : (T ^ n) x ∈ line x (T x) := by
  induction n with
  | zero =>
    change x ∈ line x (T x)
    exact pair_subset_line x (T x) (by simp)
  | succ k ih =>
    have hmap : T '' line x (T x) = line x (T x) :=
      hT.orbitLines_map_eq hne (line_mem_orbitLines T x)
    rw [pow_succ']
    exact hmap ▸ ⟨(T ^ k) x, ih, rfl⟩

/-- Proposition 12.2.2: If `T` is a non-identity translation and `T^n` has no fixed points (in
particular, if `T^n` is a non-identity translation), then `orbitLines (T ^ n) = orbitLines T`. -/
theorem IsTranslation.orbitLines_pow_eq {T : LinerEquiv X X} (hT : IsTranslation T)
    (hne : T ≠ 1) {n : ℕ} (hfix : fixSet (T ^ n) = ∅) :
    orbitLines (T ^ n) = orbitLines T := by
  have hline_eq : ∀ x : X, line x ((T ^ n) x) = line x (T x) := fun x => by
    have hne_x : x ≠ (T ^ n) x := fun h => by
      have : x ∈ (∅ : Set X) := hfix ▸ h.symm
      exact this
    exact line_eq_of_mem (pair_subset_line x (T x) (by simp))
      (hT.pow_apply_mem_line hne n x) hne_x
  ext L
  simp only [orbitLines, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨x, hline_eq x⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, (hline_eq x).symm⟩

/-- Claim 12.2.5: In a Proclus liner, if two translations `A, B` agree at `x`, then they
agree at every `y ∉ line x (A x)`. -/
theorem IsTranslation.apply_eq_of_not_mem_line (hProcl : IsProclus X)
    {A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B)
    {x y : X} (hxy : A x = B x) (hy : y ∉ line x (A x)) : A y = B y := by
  by_cases hAx : A x = x
  · have hA1 : A = 1 := by
      by_contra hne
      exact hA.apply_ne_self hne x hAx
    have hB1 : B = 1 := by
      by_contra hne
      exact hB.apply_ne_self hne x (hxy.symm.trans hAx)
    rw [hA1, hB1]
  · have hAne : A ≠ 1 := fun h => hAx (by rw [h]; rfl)
    have hBne : B ≠ 1 := fun h => hAx (hxy.trans (by rw [h]; rfl))
    have h3rk : IsKRanked X 3 :=
      (isKRanked_and_hasKExchange_of_isKProregular
        (isKProregular_three_of_isProclus hProcl)).1
    have hpar_yA : IsParallel (line y (A y)) (line x (A x)) :=
      hA.orbitLines_isParallel h3rk hAne (line_mem_orbitLines A y) (line_mem_orbitLines A x)
    have hpar_yB : IsParallel (line y (B y)) (line x (A x)) := by
      rw [hxy]
      exact hB.orbitLines_isParallel h3rk hBne (line_mem_orbitLines B y) (line_mem_orbitLines B x)
    have hL_yA : IsLine (line y (A y)) := ⟨y, A y, (hA.apply_ne_self hAne y).symm, rfl⟩
    have hL_yB : IsLine (line y (B y)) := ⟨y, B y, (hB.apply_ne_self hBne y).symm, rfl⟩
    have hL_xA : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hAx, rfl⟩
    have hsub_yA : line y (A y) ⊆ flatHull (insert y (line x (A x))) :=
      hpar_yA.1 y (pair_subset_line y (A y) (by simp))
    have hsub_yB : line y (B y) ⊆ flatHull (insert y (line x (A x))) :=
      hpar_yB.1 y (pair_subset_line y (B y) (by simp))
    have hP : IsPlane (flatHull (insert y (line x (A x)))) := isPlane_flatHull_insert hL_xA hy
    have hdisj_yA : line y (A y) ∩ line x (A x) = ∅ := by
      have h := ((isParallel_lines_iff h3rk hL_yA hL_xA).mp hpar_yA).2
      exact h.resolve_left (fun heq => hy (heq ▸ pair_subset_line y (A y) (by simp)))
    have hdisj_yB : line y (B y) ∩ line x (A x) = ∅ := by
      have h := ((isParallel_lines_iff h3rk hL_yB hL_xA).mp hpar_yB).2
      exact h.resolve_left (fun heq => hy (heq ▸ pair_subset_line y (B y) (by simp)))
    have hline_y : line y (A y) = line y (B y) := by
      refine hProcl _ _ hP hL_xA (fun z hz => subset_flatHull _ (Or.inr hz))
        y ⟨subset_flatHull _ (Or.inl rfl), hy⟩ ?_ ?_
      · exact ⟨hL_yA, pair_subset_line y (A y) (by simp),
          fun z hz => ⟨hsub_yA hz, fun hz' => not_mem_of_inter_eq_empty hdisj_yA hz hz'⟩⟩
      · exact ⟨hL_yB, pair_subset_line y (B y) (by simp),
          fun z hz => ⟨hsub_yB hz, fun hz' => not_mem_of_inter_eq_empty hdisj_yB hz hz'⟩⟩
    have hxy_ne : x ≠ y := fun h => hy (h ▸ pair_subset_line x (A x) (by simp))
    have hL_xy : IsLine (line x y) := ⟨x, y, hxy_ne, rfl⟩
    have hpar_xA : IsParallel (line (A x) (A y)) (line x y) := by
      rw [← A.image_line x y]; exact hA.1 _ hL_xy
    have hpar_xB : IsParallel (line (A x) (B y)) (line x y) := by
      rw [hxy, ← B.image_line x y]; exact hB.1 _ hL_xy
    have hAx_not_xy : A x ∉ line x y := by
      intro hmem
      have hline : line x (A x) = line x y :=
        line_eq_of_mem (pair_subset_line x y (by simp)) hmem (Ne.symm hAx)
      exact hy (hline ▸ pair_subset_line x y (by simp))
    have hP2 : IsPlane (flatHull (insert (A x) (line x y))) :=
      isPlane_flatHull_insert hL_xy hAx_not_xy
    have hL_AxAy : IsLine (line (A x) (A y)) := ⟨A x, A y, fun h => hxy_ne (A.injective h), rfl⟩
    have hL_AxBy : IsLine (line (A x) (B y)) :=
      ⟨A x, B y, fun h => hxy_ne (B.injective (hxy.symm.trans h)), rfl⟩
    have hdisj_AxAy : line (A x) (A y) ∩ line x y = ∅ := by
      have h := ((isParallel_lines_iff h3rk hL_AxAy hL_xy).mp hpar_xA).2
      exact h.resolve_left (fun heq => hAx_not_xy (heq ▸ pair_subset_line (A x) (A y) (by simp)))
    have hdisj_AxBy : line (A x) (B y) ∩ line x y = ∅ := by
      have h := ((isParallel_lines_iff h3rk hL_AxBy hL_xy).mp hpar_xB).2
      exact h.resolve_left (fun heq => hAx_not_xy (heq ▸ pair_subset_line (A x) (B y) (by simp)))
    have hline_Ax : line (A x) (A y) = line (A x) (B y) := by
      refine hProcl _ _ hP2 hL_xy (fun z hz => subset_flatHull _ (Or.inr hz))
        (A x) ⟨subset_flatHull _ (Or.inl rfl), hAx_not_xy⟩ ?_ ?_
      · exact ⟨hL_AxAy, pair_subset_line (A x) (A y) (by simp),
          fun z hz => ⟨hpar_xA.1 (A x) (pair_subset_line (A x) (A y) (by simp)) hz,
            fun hz' => not_mem_of_inter_eq_empty hdisj_AxAy hz hz'⟩⟩
      · exact ⟨hL_AxBy, pair_subset_line (A x) (B y) (by simp),
          fun z hz => ⟨hpar_xB.1 (A x) (pair_subset_line (A x) (B y) (by simp)) hz,
            fun hz' => not_mem_of_inter_eq_empty hdisj_AxBy hz hz'⟩⟩
    by_contra hne_y
    have hline_eq : line y (A y) = line (A x) (A y) := by
      rw [← line_eq_of_mem (pair_subset_line y (A y) (by simp))
        (hline_y ▸ pair_subset_line y (B y) (by simp)) hne_y]
      exact line_eq_of_mem (pair_subset_line (A x) (A y) (by simp))
        (hline_Ax ▸ pair_subset_line (A x) (B y) (by simp)) hne_y
    exact not_mem_of_inter_eq_empty hdisj_yA (x := A x)
      (hline_eq.symm ▸ pair_subset_line (A x) (A y) (Or.inl rfl))
      (pair_subset_line x (A x) (Or.inr rfl))

/-- Proposition 12.2.4: In a Proclus liner of rank `≥ 3`, two translations `A, B` are equal
if and only if `A x = B x` for some `x : X`. -/
theorem IsTranslation.eq_of_apply_eq (hProcl : IsProclus X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B)
    {x : X} (hxy : A x = B x) : A = B := by
  ext y
  by_cases hy : y ∈ line x (A x)
  · by_cases hyx : y = x
    · subst hyx; exact hxy
    · have hAx : A x ≠ x := by
        intro h
        rw [h, line_self] at hy
        exact hyx hy
      have hAne : A ≠ 1 := fun h => hAx (by rw [h]; rfl)
      have hL : IsLine (line x (A x)) := ⟨x, A x, Ne.symm hAx, rfl⟩
      have hne_univ : line x (A x) ≠ Set.univ := by
        intro h
        have h2 : rank (line x (A x)) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
        rw [h] at h2; rw [h2] at hrk; exact absurd hrk (by norm_num)
      obtain ⟨z, hz⟩ : ∃ z : X, z ∉ line x (A x) := by
        by_contra h; push Not at h; exact hne_univ (Set.eq_univ_iff_forall.mpr h)
      have hz_eq : A z = B z := hA.apply_eq_of_not_mem_line hProcl hB hxy hz
      have hy_not_z : y ∉ line z (A z) := by
        intro hmem
        have hsp := hA.orbitLines_isSpread hAne
        have heq : line z (A z) = line x (A x) :=
          (hsp.2 y).unique ⟨line_mem_orbitLines A z, hmem⟩ ⟨line_mem_orbitLines A x, hy⟩
        exact hz (heq ▸ pair_subset_line z (A z) (by simp))
      exact hA.apply_eq_of_not_mem_line hProcl hB hz_eq hy_not_z
  · exact hA.apply_eq_of_not_mem_line hProcl hB hxy hy

/-- Proposition 12.2.6 (part 1): In a proaffine regular liner of rank `≥ 3`, the
translations form a subgroup `traSubgroup` of `LinerEquiv X X`. -/
def traSubgroup (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) : Subgroup (LinerEquiv X X) where
  carrier := {T | IsTranslation T}
  one_mem' := isTranslation_one
  mul_mem' {A B} hA hB := by
    have hDil : IsDilation (A * B) := IsDilation.mul hPA hReg hA.1 hB.1
    refine ⟨hDil, ?_⟩
    by_cases h1 : A * B = 1
    · exact Or.inl h1
    · right
      ext o
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro ho
      have hProcl : IsProclus X := (proclus_tfae.out 2 1).mp
        (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
      have hAinv : IsTranslation A⁻¹ := by
        refine ⟨hA.1.inv, ?_⟩
        by_cases hA1 : A = 1
        · left; rw [hA1, inv_one]
        · right
          ext z
          simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
          intro hz
          have : A z = z := by
            have := congrArg A hz
            simpa only [LinerEquiv.inv_apply, LinerEquiv.apply_symm_apply] using this.symm
          exact hA.apply_ne_self hA1 z this
      have heq : A⁻¹ o = B o := by
        have hBo : A (B o) = o := ho
        calc A⁻¹ o = A⁻¹ (A (B o)) := by rw [hBo]
          _ = B o := A.symm_apply_apply (B o)
      have hAB : A⁻¹ = B := hAinv.eq_of_apply_eq hProcl hrk hB heq
      exact h1 (by rw [← hAB, mul_inv_cancel])
  inv_mem' {A} hA := by
    refine ⟨hA.1.inv, ?_⟩
    by_cases hA1 : A = 1
    · left; rw [hA1, inv_one]
    · right
      ext z
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro hz
      have : A z = z := by
        have := congrArg A hz
        simpa only [LinerEquiv.inv_apply, LinerEquiv.apply_symm_apply] using this.symm
      exact hA.apply_ne_self hA1 z this

/-- Proposition 12.2.6 (part 2): `traSubgroup` is a normal subgroup of `LinerEquiv X X`. -/
theorem traSubgroup_normal (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)) :
    (traSubgroup hPA hReg hrk).Normal where
  conj_mem T hT A := by
    refine ⟨hT.1.conj A, ?_⟩
    by_cases h1 : T = 1
    · left; rw [h1, mul_one, mul_inv_cancel]
    · right
      ext o
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro ho
      have hfix : T (A⁻¹ o) = A⁻¹ o := by
        have h' : A (T (A⁻¹ o)) = o := ho
        calc T (A⁻¹ o) = A⁻¹ (A (T (A⁻¹ o))) := (A.symm_apply_apply _).symm
          _ = A⁻¹ o := by rw [h']
      exact hT.apply_ne_self h1 (A⁻¹ o) hfix

/-- Claim 12.2.8: In a proaffine regular liner of rank `≥ 3`, two non-identity translations
`A, B` with `orbitLines A ≠ orbitLines B` commute. -/
theorem IsTranslation.comm_of_orbitLines_ne (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B)
    (hAne : A ≠ 1) (hBne : B ≠ 1) (hne : orbitLines A ≠ orbitLines B) :
    A * B = B * A := by
  have hProcl : IsProclus X := (proclus_tfae.out 2 1).mp
        (And.intro hPA (isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)))
  have h3rk : IsKRanked X 3 :=
    (isKRanked_and_hasKExchange_of_isKProregular
      (isKProregular_three_of_isProclus hProcl)).1
  have hne_X : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hemp : (Set.univ : Set X) = ∅ := Set.eq_empty_of_isEmpty _
    rw [hemp, rank_empty] at hrk
    exact absurd hrk (by norm_num)
  obtain ⟨o⟩ := hne_X
  have hb_not : B o ∉ line o (A o) := by
    intro hmem
    have hline : line o (B o) = line o (A o) :=
      line_eq_of_mem (pair_subset_line o (A o) (by simp)) hmem (hB.apply_ne_self hBne o).symm
    apply hne
    ext L
    constructor
    · rintro ⟨x, rfl⟩
      have hparA : IsParallel (line x (A x)) (line o (A o)) :=
        hA.orbitLines_isParallel h3rk hAne (line_mem_orbitLines A x) (line_mem_orbitLines A o)
      have hparB : IsParallel (line x (B x)) (line o (B o)) :=
        hB.orbitLines_isParallel h3rk hBne (line_mem_orbitLines B x) (line_mem_orbitLines B o)
      rw [hline] at hparB
      have hLxA : IsLine (line x (A x)) := ⟨x, A x, (hA.apply_ne_self hAne x).symm, rfl⟩
      have hLxB : IsLine (line x (B x)) := ⟨x, B x, (hB.apply_ne_self hBne x).symm, rfl⟩
      have hLoA : IsLine (line o (A o)) := ⟨o, A o, (hA.apply_ne_self hAne o).symm, rfl⟩
      have hparAB : IsParallel (line x (A x)) (line x (B x)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLxA hLoA hLxB
          hparA (isParallel_symm hparB)
      have heq : line x (A x) = line x (B x) :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
          ⟨x, pair_subset_line _ _ (by simp), pair_subset_line _ _ (by simp)⟩).mp hparAB
      exact heq ▸ line_mem_orbitLines B x
    · rintro ⟨x, rfl⟩
      have hparA : IsParallel (line x (A x)) (line o (A o)) :=
        hA.orbitLines_isParallel h3rk hAne (line_mem_orbitLines A x) (line_mem_orbitLines A o)
      have hparB : IsParallel (line x (B x)) (line o (B o)) :=
        hB.orbitLines_isParallel h3rk hBne (line_mem_orbitLines B x) (line_mem_orbitLines B o)
      rw [hline] at hparB
      have hLxA : IsLine (line x (A x)) := ⟨x, A x, (hA.apply_ne_self hAne x).symm, rfl⟩
      have hLxB : IsLine (line x (B x)) := ⟨x, B x, (hB.apply_ne_self hBne x).symm, rfl⟩
      have hLoA : IsLine (line o (A o)) := ⟨o, A o, (hA.apply_ne_self hAne o).symm, rfl⟩
      have hparBA : IsParallel (line x (B x)) (line x (A x)) :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hLxB hLoA hLxA
          hparB (isParallel_symm hparA)
      have heq : line x (B x) = line x (A x) :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
          ⟨x, pair_subset_line _ _ (by simp), pair_subset_line _ _ (by simp)⟩).mp hparBA
      exact heq ▸ line_mem_orbitLines A x
  set a := A o
  set b := B o
  set ba := B a
  set ab := A b
  have hoa : o ≠ a := (hA.apply_ne_self hAne o).symm
  have hob : o ≠ b := (hB.apply_ne_self hBne o).symm
  have hpar_oa_bba : IsParallel (line b ba) (line o a) := by
    rw [← B.image_line o a]; exact hB.1 _ ⟨o, a, hoa, rfl⟩
  have hpar_ob_aab : IsParallel (line a ab) (line o b) := by
    rw [← A.image_line o b]; exact hA.1 _ ⟨o, b, hob, rfl⟩
  have hpar_oa_bab : IsParallel (line b ab) (line o a) :=
    hA.orbitLines_isParallel h3rk hAne (line_mem_orbitLines A b) (line_mem_orbitLines A o)
  have hpar_ob_aba : IsParallel (line a ba) (line o b) :=
    hB.orbitLines_isParallel h3rk hBne (line_mem_orbitLines B a) (line_mem_orbitLines B o)
  have hL_oa : IsLine (line o a) := ⟨o, a, hoa, rfl⟩
  have hL_ob : IsLine (line o b) := ⟨o, b, hob, rfl⟩
  have hL_bba : IsLine (line b ba) := ⟨b, ba, fun h => hoa (B.injective h), rfl⟩
  have hL_bab : IsLine (line b ab) := ⟨b, ab, (hA.apply_ne_self hAne b).symm, rfl⟩
  have hL_aab : IsLine (line a ab) := ⟨a, ab, fun h => hob (A.injective h), rfl⟩
  have hL_aba : IsLine (line a ba) := ⟨a, ba, (hB.apply_ne_self hBne a).symm, rfl⟩
  have heq_b : line b ba = line b ab :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨b, pair_subset_line _ _ (by simp), pair_subset_line _ _ (by simp)⟩).mp
      (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hL_bba hL_oa hL_bab
        hpar_oa_bba (isParallel_symm hpar_oa_bab))
  have heq_a : line a ab = line a ba :=
    (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨a, pair_subset_line _ _ (by simp), pair_subset_line _ _ (by simp)⟩).mp
      (isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg hL_aab hL_ob hL_aba
        hpar_ob_aab (isParallel_symm hpar_ob_aba))
  have hab_eq_ba : ab = ba := by
    by_contra hne_ab
    have hline_eq : line b ab = line a ab := by
      rw [← line_eq_of_mem (pair_subset_line b ab (Or.inr rfl))
        (heq_b ▸ pair_subset_line b ba (Or.inr rfl)) hne_ab]
      exact line_eq_of_mem (pair_subset_line a ab (Or.inr rfl))
        (heq_a.symm ▸ pair_subset_line a ba (Or.inr rfl)) hne_ab
    have ha_bab : a ∈ line b ab := hline_eq ▸ pair_subset_line a ab (by simp)
    have hdisj : line b ab ∩ line o a = ∅ :=
      ((isParallel_lines_iff h3rk hL_bab hL_oa).mp hpar_oa_bab).2.resolve_left
        (fun h => hb_not (h ▸ pair_subset_line b ab (by simp)))
    exact not_mem_of_inter_eq_empty hdisj ha_bab (pair_subset_line o a (by simp))
  have hAB : IsTranslation (A * B) := (traSubgroup hPA hReg hrk).mul_mem hA hB
  have hBA : IsTranslation (B * A) := (traSubgroup hPA hReg hrk).mul_mem hB hA
  exact hAB.eq_of_apply_eq hProcl hrk hBA hab_eq_ba

/-- Claim 12.2.9 (Theorem 12.2.7, part 1): In a proaffine regular liner `X`, if
`rank {T o | T ∈ traSubgroup} ≠ 2` for some `o : X`, then all translations commute. -/
theorem traSubgroup_comm (hPA : IsProaffine X) (hReg : IsRegular X)
    {o : X} (hrk_orb : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2)
    {A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B) :
    A * B = B * A := by
  by_cases hA1 : A = 1
  · rw [hA1, one_mul, mul_one]
  by_cases hB1 : B = 1
  · rw [hB1, one_mul, mul_one]
  set orb := {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x}
  have ho_orb : o ∈ orb := ⟨1, isTranslation_one, rfl⟩
  have hAo_orb : A o ∈ orb := ⟨A, hA, rfl⟩
  have hAo_ne : A o ≠ o := hA.apply_ne_self hA1 o
  have h2_le : (2 : Cardinal.{u}) ≤ rank orb := by
    have hline : rank (line o (A o)) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, A o, hAo_ne.symm, rfl⟩).2
    rw [← hline, ← flatHull_pair, rank_flatHull]
    exact rank_mono (Set.pair_subset ho_orb hAo_orb)
  have h3_le_orb : (3 : Cardinal.{u}) ≤ rank orb :=
    le_trans (by norm_num) (cardinal_add_one_le_of_lt (by norm_num)
      (lt_of_le_of_ne h2_le hrk_orb.symm))
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
    h3_le_orb.trans (rank_mono (Set.subset_univ _))
  by_cases hAB_orb : orbitLines A ≠ orbitLines B
  · exact hA.comm_of_orbitLines_ne hPA hReg hrk hB hA1 hB1 hAB_orb
  · push Not at hAB_orb
    have hne_sub : ¬ orb ⊆ line o (A o) := by
      intro hsub
      have hle : rank orb ≤ 2 := by
        have h2 : rank (line o (A o)) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, A o, hAo_ne.symm, rfl⟩).2
        rw [← h2]; exact rank_mono hsub
      exact absurd (h3_le_orb.trans hle) (by norm_num)
    obtain ⟨c, ⟨T, hT, rfl⟩, hc_not⟩ := Set.not_subset.mp hne_sub
    have hTne : T ≠ 1 := fun h => hc_not (by rw [h]; exact pair_subset_line o (A o) (by simp))
    have hT_ne_A : orbitLines T ≠ orbitLines A := by
      intro heq
      have hmem : line o (T o) ∈ orbitLines A := heq ▸ line_mem_orbitLines T o
      have hsp := hA.orbitLines_isSpread hA1
      have hline_eq : line o (T o) = line o (A o) :=
        (hsp.2 o).unique ⟨hmem, pair_subset_line o (T o) (by simp)⟩
          ⟨line_mem_orbitLines A o, pair_subset_line o (A o) (by simp)⟩
      exact hc_not (hline_eq ▸ pair_subset_line o (T o) (by simp))
    have hAT : IsTranslation (A * T) := (traSubgroup hPA hReg hrk).mul_mem hA hT
    have hAT_ne : A * T ≠ 1 := by
      intro h
      have hTo : T o = A⁻¹ o := by
        have h1 : A (T o) = o := by
          have := congrArg (fun f : LinerEquiv X X => f o) h
          exact this
        calc T o = A.symm (A (T o)) := (A.symm_apply_apply (T o)).symm
          _ = A⁻¹ o := by rw [h1]; rfl
      have hAinv_mem : A⁻¹ o ∈ line o (A o) := by
        have hmap := hA.orbitLines_map_eq hA1 (line_mem_orbitLines A o)
        have h1 : A (A⁻¹ o) ∈ line o (A o) := by
          rw [LinerEquiv.inv_apply, A.apply_symm_apply]
          exact pair_subset_line o (A o) (by simp)
        rw [← hmap] at h1
        obtain ⟨z, hz, hz_eq⟩ := h1
        exact A.injective hz_eq ▸ hz
      exact hc_not (hTo ▸ hAinv_mem)
    have hAT_ne_B : orbitLines (A * T) ≠ orbitLines B := by
      rw [← hAB_orb]
      intro heq
      have hmem : line o ((A * T) o) ∈ orbitLines A := heq ▸ line_mem_orbitLines (A * T) o
      have hsp := hA.orbitLines_isSpread hA1
      have hline_eq : line o (A (T o)) = line o (A o) :=
        (hsp.2 o).unique ⟨hmem, pair_subset_line o (A (T o)) (by simp)⟩
          ⟨line_mem_orbitLines A o, pair_subset_line o (A o) (by simp)⟩
      have hATo : A (T o) ∈ line o (A o) := hline_eq ▸ pair_subset_line o (A (T o)) (by simp)
      have hmap := hA.orbitLines_map_eq hA1 (line_mem_orbitLines A o)
      rw [← hmap] at hATo
      obtain ⟨z, hz, hz_eq⟩ := hATo
      exact hc_not (A.injective hz_eq ▸ hz)
    have hTA : T * A = A * T := (hT.comm_of_orbitLines_ne hPA hReg hrk hA hTne hA1 hT_ne_A)
    have hBAT : B * (A * T) = (A * T) * B :=
      hB.comm_of_orbitLines_ne hPA hReg hrk hAT hB1 hAT_ne (Ne.symm hAT_ne_B)
    have hT_ne_B : orbitLines T ≠ orbitLines B := hAB_orb ▸ hT_ne_A
    have hTB : T * B = B * T := hT.comm_of_orbitLines_ne hPA hReg hrk hB hTne hB1 hT_ne_B
    have h1 : (B * A) * T = (A * B) * T := by
      calc (B * A) * T = B * (A * T) := mul_assoc B A T
        _ = (A * T) * B := hBAT
        _ = A * (T * B) := mul_assoc A T B
        _ = A * (B * T) := by rw [hTB]
        _ = (A * B) * T := (mul_assoc A B T).symm
    exact mul_right_cancel h1.symm

/-- Claim 12.2.10: In a proaffine regular liner of rank `≥ 3`, if `A, B` are non-identity
translations with `orbitLines A ≠ orbitLines B`, then `A ^ n = 1 ↔ B ^ n = 1`. -/
theorem IsTranslation.pow_eq_one_iff_of_orbitLines_ne (hPA : IsProaffine X) (hReg : IsRegular X)
    (hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X))
    {A B : LinerEquiv X X} (hA : IsTranslation A) (hB : IsTranslation B)
    (hAne : A ≠ 1) (hBne : B ≠ 1) (hne : orbitLines A ≠ orbitLines B) (n : ℕ) :
    A ^ n = 1 ↔ B ^ n = 1 := by
  suffices h : ∀ {P Q : LinerEquiv X X}, IsTranslation P → IsTranslation Q →
      P ≠ 1 → Q ≠ 1 → orbitLines P ≠ orbitLines Q → P ^ n = 1 → Q ^ n = 1 by
    exact ⟨h hA hB hAne hBne hne, h hB hA hBne hAne (Ne.symm hne)⟩
  intro P Q hP hQ hPne hQne hPQ hPn
  by_contra hQn
  have hcomm : P * Q = Q * P := hP.comm_of_orbitLines_ne hPA hReg hrk hQ hPne hQne hPQ
  have hcomm_inv : Q * P⁻¹ = P⁻¹ * Q := by
    have := congrArg (fun x => P⁻¹ * x * P⁻¹) hcomm
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel, mul_one] using this
  let hG := traSubgroup hPA hReg hrk
  have hQPinv : IsTranslation (Q * P⁻¹) := hG.mul_mem hQ (hG.inv_mem hP)
  have hQPinv_pow : (Q * P⁻¹) ^ n = Q ^ n := by
    have hc : Commute Q P⁻¹ := hcomm_inv
    rw [hc.mul_pow, inv_pow, hPn, inv_one, mul_one]
  have hQPinv_ne : Q * P⁻¹ ≠ 1 := fun h => hQn (by rw [← hQPinv_pow, h, one_pow])
  have hQn_tr : IsTranslation (Q ^ n) := hG.pow_mem hQ n
  have hfix_Qn : fixSet (Q ^ n) = ∅ := hQn_tr.2.resolve_left hQn
  have horb_eq : orbitLines Q = orbitLines (Q * P⁻¹) := by
    rw [← hQ.orbitLines_pow_eq hQne hfix_Qn, ← hQPinv_pow,
      hQPinv.orbitLines_pow_eq hQPinv_ne (hQPinv_pow ▸ hfix_Qn)]
  have hne_X : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set X), rank_empty] at hrk
    exact absurd hrk (by norm_num)
  obtain ⟨o⟩ := hne_X
  have hsp := hQ.orbitLines_isSpread hQne
  have h1 : line o (Q o) ∈ orbitLines Q := line_mem_orbitLines Q o
  have h2 : line (P o) (Q o) ∈ orbitLines Q := by
    rw [horb_eq]
    have hQPa : (Q * P⁻¹) (P o) = Q o := congrArg Q (P.symm_apply_apply o)
    rw [← hQPa]
    exact line_mem_orbitLines (Q * P⁻¹) (P o)
  have heq_line : line o (Q o) = line (P o) (Q o) :=
    (hsp.2 (Q o)).unique ⟨h1, pair_subset_line o (Q o) (by simp)⟩
      ⟨h2, pair_subset_line (P o) (Q o) (by simp)⟩
  have hPo_mem : P o ∈ line o (Q o) := heq_line ▸ pair_subset_line (P o) (Q o) (by simp)
  have hline_PQ : line o (P o) = line o (Q o) :=
    line_eq_of_mem (pair_subset_line o (Q o) (by simp)) hPo_mem (hP.apply_ne_self hPne o).symm
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  apply hPQ
  ext L
  constructor
  · rintro ⟨x, rfl⟩
    have hparP := hP.orbitLines_isParallel h3rk hPne (line_mem_orbitLines P x)
      (line_mem_orbitLines P o)
    have hparQ := hQ.orbitLines_isParallel h3rk hQne (line_mem_orbitLines Q x)
      (line_mem_orbitLines Q o)
    rw [hline_PQ] at hparP
    have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, P x, (hP.apply_ne_self hPne x).symm, rfl⟩
      ⟨o, Q o, (hQ.apply_ne_self hQne o).symm, rfl⟩
      ⟨x, Q x, (hQ.apply_ne_self hQne x).symm, rfl⟩ hparP (isParallel_symm hparQ)
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨x, pair_subset_line _ _ (by simp), pair_subset_line _ _ (by simp)⟩).mp hpar
    exact heq ▸ line_mem_orbitLines Q x
  · rintro ⟨x, rfl⟩
    have hparP := hP.orbitLines_isParallel h3rk hPne (line_mem_orbitLines P x)
      (line_mem_orbitLines P o)
    have hparQ := hQ.orbitLines_isParallel h3rk hQne (line_mem_orbitLines Q x)
      (line_mem_orbitLines Q o)
    rw [hline_PQ] at hparP
    have hpar := isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
      ⟨x, Q x, (hQ.apply_ne_self hQne x).symm, rfl⟩
      ⟨o, Q o, (hQ.apply_ne_self hQne o).symm, rfl⟩
      ⟨x, P x, (hP.apply_ne_self hPne x).symm, rfl⟩ hparQ (isParallel_symm hparP)
    have heq := (isParallel_iff_eq_of_inter_nonempty (isFlat_line _ _) (isFlat_line _ _)
      ⟨x, pair_subset_line _ _ (by simp), pair_subset_line _ _ (by simp)⟩).mp hpar
    exact heq ▸ line_mem_orbitLines P x

/-- Theorem 12.2.7 (part 2, Claim 12.2.11): Under the assumptions of Baer's theorem, if
`Tra(X)` contains a non-identity element of finite order, then there exists a prime `p`
such that `A ^ p = 1` for every translation `A`. -/
theorem traSubgroup_elementary (hPA : IsProaffine X) (hReg : IsRegular X)
    {o : X} (hrk_orb : rank {x : X | ∃ T : LinerEquiv X X, IsTranslation T ∧ T o = x} ≠ 2)
    (htor : ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ ∃ n : ℕ, 0 < n ∧ T ^ n = 1) :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ A : LinerEquiv X X, IsTranslation A → A ^ p = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ T ^ n = 1 := by
    obtain ⟨T, hT, hTne, n, hn, hTn⟩ := htor
    exact ⟨n, hn, T, hT, hTne, hTn⟩
  set p := Nat.find hex
  have hp_spec : 0 < p ∧ ∃ T : LinerEquiv X X, IsTranslation T ∧ T ≠ 1 ∧ T ^ p = 1 :=
    Nat.find_spec hex
  obtain ⟨hp_pos, T, hT, hTne, hTp⟩ := hp_spec
  have hp_ne1 : p ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hTp
    exact hTne hTp
  have hp_prime : Nat.Prime p := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun d hd hdp => ?_⟩
    by_contra hd1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdp hp_pos
    obtain ⟨k, hk⟩ := hdp
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk; omega
      · exact h
    have hk_lt : k < p := by
      have : 2 ≤ d := by omega
      nlinarith
    by_cases hTd : T ^ d = 1
    · exact Nat.find_min hex hd ⟨hd_pos, T, hT, hTne, hTd⟩
    · have h3_le_orb : (3 : Cardinal.{u}) ≤
          rank {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x} := by
        have hTo_ne : T o ≠ o := hT.apply_ne_self hTne o
        have h2 : (2 : Cardinal.{u}) ≤
            rank {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x} := by
          have hl : rank (line o (T o)) = 2 :=
            ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, T o, hTo_ne.symm, rfl⟩).2
          rw [← hl, ← flatHull_pair, rank_flatHull]
          exact rank_mono (Set.pair_subset ⟨1, isTranslation_one, rfl⟩ ⟨T, hT, rfl⟩)
        exact le_trans (by norm_num)
          (cardinal_add_one_le_of_lt (by norm_num) (lt_of_le_of_ne h2 hrk_orb.symm))
      have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
        h3_le_orb.trans (rank_mono (Set.subset_univ _))
      have hTd_tr : IsTranslation (T ^ d) := (traSubgroup hPA hReg hrk).pow_mem hT d
      have hTd_pow : (T ^ d) ^ k = 1 := by rw [← pow_mul, ← hk, hTp]
      exact Nat.find_min hex hk_lt ⟨hk_pos, T ^ d, hTd_tr, hTd, hTd_pow⟩
  refine ⟨p, hp_prime, fun A hA => ?_⟩
  by_cases hA1 : A = 1
  · rw [hA1, one_pow]
  set orb := {x : X | ∃ S : LinerEquiv X X, IsTranslation S ∧ S o = x}
  have hTo_ne : T o ≠ o := hT.apply_ne_self hTne o
  have h2_le : (2 : Cardinal.{u}) ≤ rank orb := by
    have hl : rank (line o (T o)) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, T o, hTo_ne.symm, rfl⟩).2
    rw [← hl, ← flatHull_pair, rank_flatHull]
    exact rank_mono (Set.pair_subset ⟨1, isTranslation_one, rfl⟩ ⟨T, hT, rfl⟩)
  have h3_le_orb : (3 : Cardinal.{u}) ≤ rank orb :=
    le_trans (by norm_num) (cardinal_add_one_le_of_lt (by norm_num)
      (lt_of_le_of_ne h2_le hrk_orb.symm))
  have hrk : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
    h3_le_orb.trans (rank_mono (Set.subset_univ _))
  by_cases horb : orbitLines T ≠ orbitLines A
  · exact (hT.pow_eq_one_iff_of_orbitLines_ne hPA hReg hrk hA hTne hA1 horb p).mp hTp
  · push Not at horb
    have hne_sub : ¬ orb ⊆ line o (T o) := by
      intro hsub
      have hle : rank orb ≤ 2 := by
        have h2 : rank (line o (T o)) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨o, T o, hTo_ne.symm, rfl⟩).2
        rw [← h2]; exact rank_mono hsub
      exact absurd (h3_le_orb.trans hle) (by norm_num)
    obtain ⟨c, ⟨S, hS, rfl⟩, hc_not⟩ := Set.not_subset.mp hne_sub
    have hSne : S ≠ 1 := fun h => hc_not (by rw [h]; exact pair_subset_line o (T o) (by simp))
    have hTS : orbitLines T ≠ orbitLines S := by
      intro heq
      have hmem : line o (S o) ∈ orbitLines T := heq.symm ▸ line_mem_orbitLines S o
      have hsp := hT.orbitLines_isSpread hTne
      have hline_eq : line o (S o) = line o (T o) :=
        (hsp.2 o).unique ⟨hmem, pair_subset_line o (S o) (by simp)⟩
          ⟨line_mem_orbitLines T o, pair_subset_line o (T o) (by simp)⟩
      exact hc_not (hline_eq ▸ pair_subset_line o (S o) (by simp))
    have hSp : S ^ p = 1 :=
      (hT.pow_eq_one_iff_of_orbitLines_ne hPA hReg hrk hS hTne hSne hTS p).mp hTp
    have hSA : orbitLines S ≠ orbitLines A := horb ▸ Ne.symm hTS
    exact (hS.pow_eq_one_iff_of_orbitLines_ne hPA hReg hrk hA hSne hA1 hSA p).mp hSp

end Liner
