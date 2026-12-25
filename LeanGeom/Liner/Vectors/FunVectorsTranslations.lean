import LeanGeom.Liner.Vectors.ThalesianPairs
import LeanGeom.Liner.Vectors.Vectors

/-!
# Functional Vectors versus Translations (Chapter 14, §14.4)

Formalization of §14.4 of *Liner Geometry*:
- Theorem 14.4.1 (`funVectorSet_eq_translations`, `isFunVector_iff_exists_isTranslation`)
  with Claims 14.4.2, 14.4.3, 14.4.5, 14.4.6 and Lemma 14.4.4.
- Theorem 14.4.8 (`isThalesian_iff_isTranslationLiner`).
- Theorem 14.4.9 (`exists_isTranslation_apply_iff`).
-/

namespace Liner

universe u

variable {X : Type u} [Liner X]

/-- Evaluation of a functional vector `v` at a point `x : X`. -/
noncomputable def funVecApply {v : Set (X × X)} (hv : IsFunVector v) (x : X) : X :=
  Classical.choose (hv.2 x)

/-- Specification of `funVecApply`: `(x, funVecApply hv x) ∈ v`. -/
lemma funVecApply_mem {v : Set (X × X)} (hv : IsFunVector v) (x : X) :
    (x, funVecApply hv x) ∈ v :=
  (Classical.choose_spec (hv.2 x)).1

/-- Uniqueness of `funVecApply`: `(x, y) ∈ v ↔ y = funVecApply hv x`. -/
lemma mem_funVector_iff {v : Set (X × X)} (hv : IsFunVector v) {x y : X} :
    (x, y) ∈ v ↔ y = funVecApply hv x := by
  constructor
  · intro hxy
    exact (Classical.choose_spec (hv.2 x)).2 y hxy
  · intro hy
    rw [hy]
    exact funVecApply_mem hv x

/-- Helper: `vec x (funVecApply hv x) = v` for any functional vector `v` and point `x`. -/
lemma vec_funVecApply (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsFunVector v) (x : X) :
    vec x (funVecApply hv x) = v := by
  obtain ⟨a, b, rfl⟩ := hv.1
  exact (vec_eq_vec_iff hAffSp x (funVecApply hv x) a b).mpr (funVecApply_mem hv x)

/-- Claim 14.4.2: A functional vector `v` induces a bijective function `funVecApply hv : X → X`,
with inverse `funVecApply (hv.relInv hAffSp)`. -/
lemma funVecApply_bijective (hAffSp : IsAffineSpace X) {v : Set (X × X)} (hv : IsFunVector v) :
    Function.Bijective (funVecApply hv) := by
  have hinv : IsFunVector (relInv v) := hv.relInv hAffSp
  refine Function.bijective_iff_has_inverse.mpr ⟨funVecApply hinv, ?_, ?_⟩
  · intro x
    have h1 : (funVecApply hv x, x) ∈ relInv v := funVecApply_mem hv x
    exact ((mem_funVector_iff hinv).mp h1).symm
  · intro y
    have h1 : (funVecApply hinv y, y) ∈ v := funVecApply_mem hinv y
    exact ((mem_funVector_iff hv).mp h1).symm

/-- Claim 14.4.3: Every functional vector `v` maps every line `L` onto a line parallel to `L`. -/
private lemma funVecApply_image_line (hAffSp : IsAffineSpace X) {v : Set (X × X)}
    (hv : IsFunVector v) {L : Set X} (hL : IsLine L) :
    IsLine (funVecApply hv '' L) ∧ IsParallel (funVecApply hv '' L) L := by
  have hinv : IsFunVector (relInv v) := hv.relInv hAffSp
  obtain ⟨o, hoL, _⟩ := hL.exists_two_ne
  set vo := funVecApply hv o
  by_cases hvoL : vo ∈ L
  · have hsub1 : funVecApply hv '' L ⊆ L := by
      rintro y ⟨x, hxL, rfl⟩
      have h1 : vec x (funVecApply hv x) = vec o vo :=
        (vec_funVecApply hAffSp hv x).trans (vec_funVecApply hAffSp hv o).symm
      have hpar : IsParallel (line x (funVecApply hv x)) (line o vo) :=
        vec_eq_imp_isParallel hAffSp h1
      by_cases hovo : o = vo
      · have hx_eq : x = funVecApply hv x :=
          ((vec_eq_vec_iff hAffSp o vo x (funVecApply hv x)).mp h1.symm).eq_of_eq hovo
        rw [← hx_eq]; exact hxL
      · have hline_eq : line o vo = L := hL.line_eq hoL hvoL hovo
        rw [hline_eq] at hpar
        have hsub : line x (funVecApply hv x) ⊆ L :=
          (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL)
            ⟨x, refl_left x (funVecApply hv x), hxL⟩).mp hpar.1
        exact hsub (refl_right x (funVecApply hv x))
    have hsub2 : funVecApply hinv '' L ⊆ L := by
      rintro z ⟨x, hxL, rfl⟩
      have h1 : vec x (funVecApply hinv x) = vec vo o := by
        have hmem : (vo, o) ∈ relInv v := funVecApply_mem hv o
        have hvo_eq : o = funVecApply hinv vo := (mem_funVector_iff hinv).mp hmem
        rw [hvo_eq]
        exact (vec_funVecApply hAffSp hinv x).trans (vec_funVecApply hAffSp hinv vo).symm
      have hpar : IsParallel (line x (funVecApply hinv x)) (line vo o) :=
        vec_eq_imp_isParallel hAffSp h1
      by_cases hovo : o = vo
      · have hx_eq : x = funVecApply hinv x :=
          ((vec_eq_vec_iff hAffSp vo o x (funVecApply hinv x)).mp h1.symm).eq_of_eq hovo.symm
        rw [← hx_eq]; exact hxL
      · have hline_eq : line vo o = L := hL.line_eq hvoL hoL (Ne.symm hovo)
        rw [hline_eq] at hpar
        have hsub : line x (funVecApply hinv x) ⊆ L :=
          (isSubparallel_iff_subset_of_inter_nonempty (isFlat_of_isLine hL)
            ⟨x, refl_left x (funVecApply hinv x), hxL⟩).mp hpar.1
        exact hsub (refl_right x (funVecApply hinv x))
    have heq : funVecApply hv '' L = L := by
      apply Set.Subset.antisymm hsub1
      intro x hxL
      refine ⟨funVecApply hinv x, hsub2 ⟨x, hxL, rfl⟩, ?_⟩
      exact ((mem_funVector_iff hv).mp (funVecApply_mem hinv x)).symm
    rw [heq]
    exact ⟨hL, isParallel_refl L⟩
  · obtain ⟨Λ, ⟨hΛ, hvoΛ, hparΛ⟩, _⟩ :=
      existsUnique_parallel_line_of_isPlayfair hAffSp.isPlayfair hL hvoL
    have hsub1 : funVecApply hv '' L ⊆ Λ := by
      rintro y ⟨x, hxL, rfl⟩
      by_cases hxo : x = o
      · rw [hxo]; exact hvoΛ
      · have h1 : vec o vo = vec x (funVecApply hv x) :=
          (vec_funVecApply hAffSp hv o).trans (vec_funVecApply hAffSp hv x).symm
        have hfun_o : IsFunVector (vec o vo) := by
          rw [vec_funVecApply hAffSp hv o]; exact hv
        have hpar : IsParallel (line o x) (line vo (funVecApply hv x)) :=
          funVector_vec_eq_imp_isParallel_ends hAffSp h1 hfun_o
        have hox_eq : line o x = L := hL.line_eq hoL hxL (Ne.symm hxo)
        rw [hox_eq] at hpar
        have hvo_ne : vo ≠ funVecApply hv x := fun heq =>
          hxo ((funVecApply_bijective hAffSp hv).1 heq.symm)
        have hpar_vΛ : IsParallel (line vo (funVecApply hv x)) Λ :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨vo, funVecApply hv x, hvo_ne, rfl⟩ hL hΛ (isParallel_symm hpar) (isParallel_symm hparΛ)
        have hline_eq : line vo (funVecApply hv x) = Λ :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line vo (funVecApply hv x))
            (isFlat_of_isLine hΛ) ⟨vo, refl_left vo (funVecApply hv x), hvoΛ⟩).mp hpar_vΛ
        rw [← hline_eq]
        exact refl_right vo (funVecApply hv x)
    have hsub2 : funVecApply hinv '' Λ ⊆ L := by
      rintro z ⟨y, hyΛ, rfl⟩
      have ho_eq : funVecApply hinv vo = o :=
        ((mem_funVector_iff hinv).mp (funVecApply_mem hv o)).symm
      by_cases hyvo : y = vo
      · rw [hyvo, ho_eq]; exact hoL
      · have h1 : vec vo o = vec y (funVecApply hinv y) := by
          rw [← ho_eq]
          exact (vec_funVecApply hAffSp hinv vo).trans (vec_funVecApply hAffSp hinv y).symm
        have hfun_vo : IsFunVector (vec vo o) := by
          rw [← ho_eq, vec_funVecApply hAffSp hinv vo]; exact hinv
        have hpar : IsParallel (line vo y) (line o (funVecApply hinv y)) :=
          funVector_vec_eq_imp_isParallel_ends hAffSp h1 hfun_vo
        have hvoy_eq : line vo y = Λ := hΛ.line_eq hvoΛ hyΛ (Ne.symm hyvo)
        rw [hvoy_eq] at hpar
        have ho_ne : o ≠ funVecApply hinv y := fun heq =>
          hyvo ((funVecApply_bijective hAffSp hinv).1 (heq.symm.trans ho_eq.symm))
        have hpar_oL : IsParallel (line o (funVecApply hinv y)) L :=
          isParallel_trans_lines_of_isProaffine_of_isRegular hAffSp.isProaffine hAffSp.isRegular
            ⟨o, funVecApply hinv y, ho_ne, rfl⟩ hΛ hL (isParallel_symm hpar) hparΛ
        have hline_eq : line o (funVecApply hinv y) = L :=
          (isParallel_iff_eq_of_inter_nonempty (isFlat_line o (funVecApply hinv y))
            (isFlat_of_isLine hL) ⟨o, refl_left o (funVecApply hinv y), hoL⟩).mp hpar_oL
        rw [← hline_eq]
        exact refl_right o (funVecApply hinv y)
    have heq : funVecApply hv '' L = Λ := by
      apply Set.Subset.antisymm hsub1
      intro y hyΛ
      refine ⟨funVecApply hinv y, hsub2 ⟨y, hyΛ, rfl⟩, ?_⟩
      exact ((mem_funVector_iff hv).mp (funVecApply_mem hinv y)).symm
    rw [heq]
    exact ⟨hΛ, hparΛ⟩

/-- Every functional vector induces a translation `T : LinerEquiv X X` whose graph is `v`. -/
lemma IsFunVector.exists_isTranslation (hAffSp : IsAffineSpace X) {v : Set (X × X)}
    (hv : IsFunVector v) :
    ∃ T : LinerEquiv X X, IsTranslation T ∧ funGraph T = v := by
  have hbij := funVecApply_bijective hAffSp hv
  have hmap_L : ∀ x y z : X,
      L (funVecApply hv x) (funVecApply hv y) (funVecApply hv z) ↔ L x y z :=
    ((isFlatFun_tfae_of_bijective hbij).out 3 2).mp
      (fun S hS => (funVecApply_image_line hAffSp hv hS).1)
  let T : LinerEquiv X X :=
    { Equiv.ofBijective (funVecApply hv) hbij with
      map_L_iff := fun {_ _ _} => hmap_L _ _ _ }
  have hT_apply : ∀ x : X, T x = funVecApply hv x := fun _ => rfl
  have hT_graph : funGraph T = v := by
    ext ⟨x, y⟩
    exact (mem_funVector_iff hv).symm
  have hDil : IsDilation T := fun S hS => (funVecApply_image_line hAffSp hv hS).2
  have hTr : IsTranslation T := by
    refine ⟨hDil, ?_⟩
    by_cases h1 : T = 1
    · exact Or.inl h1
    · right
      ext x
      simp only [mem_fixSet, Set.mem_empty_iff_false, iff_false]
      intro hfx
      have hvec : v = zeroVec X := by
        rw [← vec_funVecApply hAffSp hv x, ← hT_apply x, hfx, zeroVec_eq_vec hAffSp x]
      apply h1
      ext y
      have hy : (y, T y) ∈ zeroVec X := by rw [← hvec, ← hT_graph]; rfl
      exact hy.symm
  exact ⟨T, hTr, hT_graph⟩

/-- Claim 14.4.5: For a translation `T` and points `x, x'` on distinct orbit lines,
`TraEquiv x (T x) x' (T x')`. -/
private lemma claim_14_4_5 (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}
    (hT : IsTranslation T) (hne : T ≠ 1) {x x' : X}
    (hline_ne : line x (T x) ≠ line x' (T x')) : TraEquiv x (T x) x' (T x') := by
  have hpar_orb : IsParallel (line x (T x)) (line x' (T x')) :=
    hT.orbitLines_isParallel hAffSp.isKRanked_three hne
      (line_mem_orbitLines T x) (line_mem_orbitLines T x')
  have hdisj : line x (T x) ∩ line x' (T x') = ∅ := by
    by_contra hemp
    exact hline_ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_line x (T x))
      (isFlat_line x' (T x')) (Set.nonempty_iff_ne_empty.mpr hemp)).mp hpar_orb)
  have hxx' : x ≠ x' := fun h => hline_ne (by rw [h])
  have hpar_xx' : IsParallel (line x x') (line (T x) (T x')) := by
    have h1 : IsParallel (T '' line x x') (line x x') :=
      hT.isDilation (line x x') ⟨x, x', hxx', rfl⟩
    rw [T.image_line] at h1
    exact isParallel_symm h1
  exact (vec_eq_vec_iff hAffSp x (T x) x' (T x')).mp
    (vec_eq_of_isParallel_of_disjoint hAffSp hpar_xx' hdisj)

/-- Lemma 14.4.4: For any translation `T` and any two points `x, x'`,
`TraEquiv x (T x) x' (T x')`. -/
lemma IsTranslation.traEquiv_apply (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}
    (hT : IsTranslation T) (x x' : X) : TraEquiv x (T x) x' (T x') := by
  by_cases h1 : T = 1
  · subst h1
    exact TraEquiv.diag hAffSp x x'
  · by_cases hline : line x (T x) = line x' (T x')
    · have hL : IsLine (line x (T x)) := ⟨x, T x, (hT.apply_ne_self h1 x).symm, rfl⟩
      have hnot_univ : line x (T x) ≠ Set.univ := by
        intro huniv
        have hrk2 : rank (line x (T x)) = 2 := (isLine_iff_isFlat_and_rank_eq_two _).mp hL |>.2
        rw [huniv] at hrk2
        have h3 := hAffSp.three_le_rank
        rw [hrk2] at h3
        norm_num at h3
      obtain ⟨x'', hx''_not⟩ : ∃ x'' : X, x'' ∉ line x (T x) := by
        by_contra hall
        push Not at hall
        exact hnot_univ (Set.eq_univ_iff_forall.mpr hall)
      have hne1 : line x (T x) ≠ line x'' (T x'') := fun heq =>
        hx''_not (by rw [heq]; exact refl_left x'' (T x''))
      have hne2 : line x' (T x') ≠ line x'' (T x'') := hline ▸ hne1
      exact (claim_14_4_5 hAffSp hT h1 hne1).trans hAffSp
        ((claim_14_4_5 hAffSp hT h1 hne2).symm hAffSp)
    · exact claim_14_4_5 hAffSp hT h1 hline

/-- Claim 14.4.6: For any translation `T` and any point `x : X`, `funGraph T = vec x (T x)`. -/
lemma IsTranslation.funGraph_eq_vec (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}
    (hT : IsTranslation T) (x : X) : funGraph T = vec x (T x) := by
  by_cases h1 : T = 1
  · subst h1
    rw [LinerEquiv.one_apply, ← zeroVec_eq_vec hAffSp x]
    ext ⟨u, v⟩
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · ext ⟨u, v⟩
    constructor
    · intro huv
      have hv : v = T u := huv
      rw [hv]
      exact hT.traEquiv_apply hAffSp u x
    · intro huv
      have hxne : x ≠ T x := (hT.apply_ne_self h1 x).symm
      obtain ⟨S, hS, hxu, hTxv⟩ := (TraEquiv.symm hAffSp huv)
      have hdom : Prod.fst '' S = line x (T x) :=
        (hS.2.1.line_eq ⟨(x, u), hxu, rfl⟩ ⟨(T x, v), hTxv, rfl⟩ hxne).symm
      have hTL : T '' (Prod.fst '' S) = Prod.fst '' S := by
        rw [hdom]
        exact hT.orbitLines_map_eq h1 (line_mem_orbitLines T x)
      have hcomm := hS.comm_translation hAffSp hT hTL
      have hmem : (x, v) ∈ relComp S (funGraph T) := ⟨T x, rfl, hTxv⟩
      rw [← hcomm] at hmem
      obtain ⟨z, hxz, hzv⟩ := hmem
      have hzu : z = u := hS.1.1 x z u hxz hxu
      rw [← hzu]
      exact hzv

/-- Every translation's graph is a functional vector. -/
lemma IsTranslation.funGraph_isFunVector (hAffSp : IsAffineSpace X) {T : LinerEquiv X X}
    (hT : IsTranslation T) : IsFunVector (funGraph T) := by
  obtain ⟨x⟩ := hAffSp.nonempty
  refine ⟨⟨x, T x, hT.funGraph_eq_vec hAffSp x⟩, fun u => ⟨T u, rfl, fun v hv => hv⟩⟩

/-- Theorem 14.4.1: In an affine space `X`, a relation `v` is a functional vector iff it is
the graph of a translation of `X`. -/
theorem isFunVector_iff_exists_isTranslation (hAffSp : IsAffineSpace X) (v : Set (X × X)) :
    IsFunVector v ↔ ∃ T : LinerEquiv X X, IsTranslation T ∧ funGraph T = v :=
  ⟨fun hv => hv.exists_isTranslation hAffSp, fun ⟨_, hT, hG⟩ => hG ▸ hT.funGraph_isFunVector hAffSp⟩

/-- Theorem 14.4.1 (set form): `funVectorSet X =
{funGraph T | T : LinerEquiv X X, IsTranslation T}`. -/
theorem funVectorSet_eq_translations (hAffSp : IsAffineSpace X) :
    funVectorSet X = {v : Set (X × X)
    | ∃ T : LinerEquiv X X, IsTranslation T ∧ funGraph T = v} := by
  ext v
  exact isFunVector_iff_exists_isTranslation hAffSp v

/-! ### Theorems 14.4.8 & 14.4.9 -/

/-- Theorem 14.4.8: A 3-long affine regular liner `X` is Thalesian iff it is a translation
liner. -/
theorem isThalesian_iff_isTranslationLiner (h3 : IsLong X 3) (hAff : IsAffine X)
    (hReg : IsRegular X) : IsThalesian X ↔ IsTranslationLiner X := by
  rcases le_or_gt (rank (Set.univ : Set X)) 2 with hrk2 | hrk2
  · constructor
    · intro _; exact isTranslationLiner_of_rank_le_two hrk2
    · intro _ P _ _ _ hP
      have hle : rank P ≤ 2 := (rank_mono (Set.subset_univ P)).trans hrk2
      rw [hP.2] at hle
      norm_num at hle
  · have hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
      have h := cardinal_add_one_le_of_lt (by norm_num : (2 : Cardinal.{u}) < Cardinal.aleph0) hrk2
      norm_num at h
      exact h
    have hAffSp : IsAffineSpace X := ⟨h3, hAff, hReg, hrk3⟩
    constructor
    · intro hTh x y
      have hfun : IsFunVector (vec x y) :=
        (isFunVector_vec_iff x y).mpr ((isThalesian_iff_forall_isThalesianPair hAffSp).mp hTh x y)
      obtain ⟨T, hT, hG⟩ := hfun.exists_isTranslation hAffSp
      have hmem : (x, y) ∈ funGraph T := by rw [hG]; exact mem_vec_self hAffSp x y
      exact ⟨T, hT, hmem.symm⟩
    · intro hTr
      rw [isThalesian_iff_forall_isThalesianPair hAffSp]
      intro x y
      obtain ⟨T, hT, hTxy⟩ := hTr x y
      have hG : funGraph T = vec x y := by
        rw [← hTxy]
        exact hT.funGraph_eq_vec hAffSp x
      have hfun : IsFunVector (vec x y) := by
        rw [← hG]
        exact hT.funGraph_isFunVector hAffSp
      exact (isFunVector_vec_iff x y).mp hfun

/-- Theorem 14.4.9: For two points `a, a'` of an affine space `X`, there exists a translation
`T` with `T a = a'` iff the parallel-chain condition of Theorem 14.2.7 holds. -/
theorem exists_isTranslation_apply_iff (hAffSp : IsAffineSpace X) (a a' : X) :
    (∃ T : LinerEquiv X X, IsTranslation T ∧ T a = a') ↔
      ∀ b b' c c' : X,
        IsParallel (line a b) (line a' b') → IsParallel (line b c) (line b' c') →
        line a a' ∩ line b b' = ∅ → line b b' ∩ line c c' = ∅ →
        IsParallel (line a c) (line a' c') := by
  rw [← isThalesianPair_iff_parallel_chain hAffSp a a', ← isFunVector_vec_iff a a',
    isFunVector_iff_exists_isTranslation hAffSp]
  constructor
  · rintro ⟨T, hT, hTaa'⟩
    exact ⟨T, hT, hTaa' ▸ hT.funGraph_eq_vec hAffSp a⟩
  · rintro ⟨T, hT, hG⟩
    have hmem : (a, a') ∈ funGraph T := by rw [hG]; exact mem_vec_self hAffSp a a'
    exact ⟨T, hT, hmem.symm⟩

end Liner
