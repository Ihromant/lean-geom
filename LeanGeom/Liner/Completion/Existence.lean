import LeanGeom.Liner.Completion.HorizonRegular
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Nat

/-!
# Existence of Projective Completions (Chapter 8, §8.4, Part 1)
# Projective Completions of Finite Proaffine Regular Liners (Chapter 8, §8.4, Part 2)

- Helper `isProjective_of_rank_univ_le_two`
- Helper `isProjectiveCompletion_range_inl_of_isCompletelyRegular`
- Helper `hasProjectiveCompletion_of_isCompletelyRegular`
- Theorem 8.4.1 (`hasProjectiveCompletion_iff_exists_normalCompletion_affine`)
- Theorem 8.4.6 (`hasProjectiveCompletion_of_finite_proaffine_regular`)
  with Claims 8.4.7–8.4.17
-/

open Cardinal

namespace Liner

section ExistenceHelpers

variable {X : Type u} [Liner X]

/-- Any liner of rank `≤ 2` is projective. -/
lemma isProjective_of_rank_univ_le_two (hrk : rank (Set.univ : Set X) ≤ 2) :
    IsProjective X := by
  intro o x y p _ v hv
  have hvp : v ≠ p := hv.2
  have hL : IsLine (line v p) := ⟨v, p, hvp, rfl⟩
  have h2 : rank (line v p) = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp hL).2
  have hEq : line v p = Set.univ :=
    isKRanked_two (line v p) Set.univ (isFlat_line v p) isFlat_univ (Set.subset_univ _)
      (le_antisymm (rank_mono (Set.subset_univ _)) (hrk.trans_eq h2.symm))
      (by rw [h2]; simp) h2.le
  exact ⟨o, hEq ▸ Set.mem_univ o, pair_subset_line o x (Or.inl rfl)⟩

/-- For a nonempty completely regular liner `X` that is either 3-long or non-projective,
`Set.range Sum.inl` has `SpreadCompletion X` as a projective completion. -/
lemma isProjectiveCompletion_range_inl_of_isCompletelyRegular (hCR : IsCompletelyRegular X)
    (hXne : Nonempty X) (hcond : IsLong X 3 ∨ ¬ IsProjective X) :
    letI := spreadCompletionLiner hCR.1
    IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) := by
  let := spreadCompletionLiner hCR.1
  have ⟨hProjS, h3S⟩ : IsProjective (SpreadCompletion X) ∧ IsLong (SpreadCompletion X) 3 := by
    rcases hcond with h3X | hNotProj
    · obtain ⟨h3rk', hP, h3⟩ := spreadCompletion_isProjective_and_three_long_of_three_long hCR h3X
      exact ⟨hP, h3⟩
    · obtain ⟨h3rk', hP, h3⟩ :=
        spreadCompletion_isProjective_and_three_long_of_not_isProjective hCR hNotProj
      exact ⟨hP, h3⟩
  let SX : Set (SpreadCompletion X) := Set.range Sum.inl
  refine ⟨⟨h3S, ?_⟩, hProjS, ?_⟩
  · have hdiff : (Set.univ : Set (SpreadCompletion X)) \ SX =
        Sum.inr '' (Set.univ : Set (Boundary X)) := by
      ext p; cases p with
      | inl x => simp [SX]
      | inr d => simp [SX]
    rw [hdiff, flatHull_eq_self (isFlat_boundary hCR.1)]
    intro hEq
    obtain ⟨x⟩ := hXne
    have : (Sum.inl x : SpreadCompletion X) ∈ Sum.inr '' (Set.univ : Set (Boundary X)) :=
      hEq ▸ Set.mem_univ _
    rcases this with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  · intro hrk2
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hSXuniv : SX = Set.univ := Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp hemp)
    classical
    let eInl : LinerEquiv X SX :=
      { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
        invFun := fun p => p.2.choose
        left_inv := fun x =>
          Sum.inl_injective (⟨x, rfl⟩ : ∃ a, Sum.inl a = Sum.inl x).choose_spec
        right_inv := fun p => Subtype.ext p.2.choose_spec
        map_L_iff := Iff.rfl }
    have hX2 : rank (Set.univ : Set X) = 2 := by
      have h := eInl.rank_image (Set.univ : Set X)
      rw [Set.image_univ, eInl.surjective.range_eq] at h
      exact h.symm.trans hrk2
    have hLuniv : IsLine (Set.univ : Set X) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, hX2⟩
    have hspread : IsSpreadingLine (Set.univ : Set X) := by
      refine ⟨hLuniv, ⟨fun Λ hΛ => hΛ.1, fun x => ⟨Set.univ, ⟨⟨hLuniv, isParallel_refl _⟩,
        Set.mem_univ x⟩, fun Λ ⟨⟨hΛline, _⟩, _⟩ => by
          have h2 : rank Λ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛline).2
          exact isKRanked_two Λ Set.univ (isFlat_of_isLine hΛline) isFlat_univ
            (Set.subset_univ _) (h2.trans hX2.symm) (by rw [h2]; simp) h2.le⟩⟩,
        fun Λ hΛ => by
          have hEq : Λ = Set.univ := by
            have h2 : rank Λ = 2 := ((isLine_iff_isFlat_and_rank_eq_two Λ).mp hΛ.1).2
            exact isKRanked_two Λ Set.univ (isFlat_of_isLine hΛ.1) isFlat_univ
              (Set.subset_univ _) (h2.trans hX2.symm) (by rw [h2]; simp) h2.le
          rw [hEq]⟩
    have hmem : (Sum.inr (Boundary.ofSpreading hspread) : SpreadCompletion X) ∈ SX :=
      hSXuniv ▸ Set.mem_univ _
    rcases hmem with ⟨x, hx⟩
    exact Sum.inl_ne_inr hx

/-- Every non-projective completely regular liner has a projective completion (its spread
completion). -/
lemma hasProjectiveCompletion_of_isCompletelyRegular (hCR : IsCompletelyRegular X)
    (hNotProj : ¬ IsProjective X) : HasProjectiveCompletion X := by
  have hXne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hNotProj (fun o => isEmptyElim o)
  let := spreadCompletionLiner hCR.1
  let SX : Set (SpreadCompletion X) := Set.range Sum.inl
  classical
  let eInl : LinerEquiv X SX :=
    { toFun := fun x => ⟨Sum.inl x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.choose
      left_inv := fun x =>
        Sum.inl_injective (⟨x, rfl⟩ : ∃ a, Sum.inl a = Sum.inl x).choose_spec
      right_inv := fun p => Subtype.ext p.2.choose_spec
      map_L_iff := Iff.rfl }
  exact ⟨SpreadCompletion X, spreadCompletionLiner hCR.1, SX, ⟨eInl⟩,
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hXne (Or.inr hNotProj)⟩

end ExistenceHelpers

section Theorem8_4_1

variable {X : Type u} [Liner X]

/-- In a projective liner `Y`, every proper flat `F` can be enlarged to a hyperplane `M`
avoiding a given point `o ∉ F`. -/
private lemma exists_hyperplane_superset_not_mem {Y : Type u} [Liner Y]
    (hProj : IsProjective Y) {F : Set Y} (hF : IsFlat F) {o : Y} (ho : o ∉ F) :
    ∃ M : Set Y, F ⊆ M ∧ o ∉ M ∧ IsHyperplane M Set.univ := by
  let 𝒮 : Set (Set Y) := {A : Set Y | IsFlat A ∧ F ⊆ A ∧ o ∉ A}
  have hFmem : F ∈ 𝒮 := ⟨hF, Set.Subset.rfl, ho⟩
  have hchain : ∀ c ⊆ 𝒮, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ 𝒮, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hcne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx y hy
      obtain ⟨A, hAc, hxA⟩ := hx
      obtain ⟨B, hBc, hyB⟩ := hy
      rcases hch.total hAc hBc with hAB | hBA
      · exact ((hcS hBc).1 x (hAB hxA) y hyB).trans (Set.subset_sUnion_of_mem hBc)
      · exact ((hcS hAc).1 x hxA y (hBA hyB)).trans (Set.subset_sUnion_of_mem hAc)
    · obtain ⟨A, hAc⟩ := hcne
      exact (hcS hAc).2.1.trans (Set.subset_sUnion_of_mem hAc)
    · rintro ⟨A, hAc, hoA⟩
      exact (hcS hAc).2.2 hoA
  obtain ⟨M, hFM, hMmax⟩ := zorn_subset_nonempty 𝒮 hchain F hFmem
  have hMflat : IsFlat M := hMmax.1.1
  have hoM : o ∉ M := hMmax.1.2.2
  have hEx : HasExchange Y := (isRanked_and_hasExchange_of_isProjective hProj).2
  have hMspan : flatHull (insert o M) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases hzM : z ∈ M
    · exact subset_flatHull _ (Set.mem_insert_of_mem o hzM)
    · have ho_in : o ∈ flatHull (insert z M) := by
        by_contra honot
        have hmem : flatHull (insert z M) ∈ 𝒮 :=
          ⟨isFlat_flatHull _, hFM.trans ((Set.subset_insert z M).trans (subset_flatHull _)), honot⟩
        have hsub : flatHull (insert z M) ⊆ M :=
          hMmax.2 hmem ((Set.subset_insert z M).trans (subset_flatHull _))
        exact hzM (hsub (subset_flatHull _ (Set.mem_insert z M)))
      exact hEx M hMflat z hzM o ho_in hoM
  refine ⟨M, hFM, hoM, hMflat, isFlat_univ,
    Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ M, fun hEq => hoM (hEq ▸ Set.mem_univ o)⟩,
    fun C hC hMC _ => ?_⟩
  by_cases hoC : o ∈ C
  · right
    exact Set.eq_univ_of_univ_subset (hMspan ▸ flatHull_minimal hC (Set.insert_subset hoC hMC))
  · left
    exact Set.Subset.antisymm (hMmax.2 ⟨hC, hFM.trans hMC, hoC⟩ hMC) hMC

/-- Theorem 8.4.1: A non-projective 3-long 3-ranked liner `X` has a projective completion if and
only if `X` is a normal completion of some 3-long affine regular subliner `A ⊆ X`. -/
theorem hasProjectiveCompletion_iff_exists_normalCompletion_affine
    (hNotProj : ¬ IsProjective X) (h3X : IsLong X 3) (h3rk : IsKRanked X 3) :
    HasProjectiveCompletion X ↔
      ∃ A : Set X, IsLong A 3 ∧ IsAffine A ∧ IsRegular A ∧ IsNormalCompletion A := by
  constructor
  · rintro ⟨Y, _, S, ⟨e⟩, hPC⟩
    have h3S : IsLong S 3 := by
      intro L hL
      have hmk : #(e.symm '' L) = #L := Cardinal.mk_image_eq e.symm.injective
      exact hmk ▸ h3X _ ((e.symm.isLine_image_iff L).mpr hL)
    have hNotProjS : ¬ IsProjective S :=
      fun h => hNotProj ((parallelity_invariance e 0).1.mpr h)
    have h3rkS : IsKRanked S 3 := by
      rw [isKRanked_iff_hasKExchange] at h3rk ⊢
      exact (hasKExchange_iff_of_equiv e 3).mp h3rk
    let H : Set Y := Set.univ \ S
    have hHne : H.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hSuniv : S = Set.univ := Set.eq_univ_of_univ_subset (Set.sdiff_eq_empty.mp hemp)
      let eSY : LinerEquiv S Y :=
        { toFun := Subtype.val
          invFun := fun y => ⟨y, hSuniv ▸ Set.mem_univ y⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_L_iff := Iff.rfl }
      exact hNotProjS ((parallelity_invariance eSY 0).1.mpr hPC.2.1)
    obtain ⟨u, huH⟩ := hHne
    obtain ⟨o, honotH⟩ : ∃ o : Y, o ∉ flatHull H := by
      by_contra h; push Not at h; exact hPC.1.2 (Set.eq_univ_of_forall h)
    have hoS : o ∈ S := by
      by_contra h; exact honotH (subset_flatHull H ⟨Set.mem_univ o, h⟩)
    -- `Y` is 4-long since `line o u ∩ S` is a line in `S` (hence `≥ 3` points) plus `u ∈ H`.
    have hou : o ≠ u := fun h => honotH (h ▸ subset_flatHull H huH)
    have hLouS : IsLine ((Subtype.val : S → Y) ⁻¹' line o u) :=
      isLine_preimage_of_isCompletion hPC.1 ⟨o, u, hou, rfl⟩
        (fun h => honotH (h (pair_subset_line o u (Or.inl rfl))))
    have h4ou : (4 : Cardinal.{u}) ≤ #(line o u) := by
      have hsub : insert u (Subtype.val '' ((Subtype.val : S → Y) ⁻¹' line o u)) ⊆ line o u := by
        rintro p (rfl | ⟨x, hx, rfl⟩)
        · exact pair_subset_line o p (Or.inr rfl)
        · exact hx
      have hunot : u ∉ Subtype.val '' ((Subtype.val : S → Y) ⁻¹' line o u) := by
        rintro ⟨x, _, hEq⟩; exact huH.2 (hEq ▸ x.2)
      have hmk := Cardinal.mk_le_mk_of_subset hsub
      rw [Cardinal.mk_insert hunot, Cardinal.mk_image_eq Subtype.val_injective] at hmk
      exact le_trans (by norm_num : (4 : Cardinal.{u}) ≤ 3 + 1)
        ((add_le_add (h3S _ hLouS) le_rfl).trans hmk)
    obtain ⟨μ, h2bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hPC.1.1 hPC.2.1
    have h4Y : IsLong Y 4 := fun L hL => by
      rw [h2bal.mk_line hL, ← h2bal.mk_line ⟨o, u, hou, rfl⟩]; exact h4ou
    -- Enlarge `flatHull H` to a hyperplane `M` in `Y` avoiding `o`.
    obtain ⟨M, hHM, hoM, hMhyp⟩ := exists_hyperplane_superset_not_mem hPC.2.1
      (isFlat_flatHull H) honotH
    let AY : Set Y := Set.univ \ M
    have hAY_aff_reg : IsAffine AY ∧ IsRegular AY :=
      isAffine_and_isRegular_sdiff_of_isHyperplane hPC.2.1 hMhyp
    have h3AY : IsLong AY 3 := by
      rintro L ⟨a, b, hab, rfl⟩
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have h4L : (4 : Cardinal.{u}) ≤ #(line a.1 b.1) := h4Y _ ⟨a.1, b.1, hab', rfl⟩
      have hsub : (line a.1 b.1 ∩ M).Subsingleton := by
        intro p hp q hq; by_contra hpq
        exact a.2.2 (line_eq_of_mem hp.1 hq.1 hpq ▸
          hMhyp.1 p hp.2 q hq.2 <| pair_subset_line a.1 b.1 (Or.inl rfl))
      have hmk_le : #(line a.1 b.1) ≤ #(line a b : Set AY) + 1 := by
        by_cases hne : (line a.1 b.1 ∩ M).Nonempty
        · obtain ⟨w, hwL, hwM⟩ := hne
          have hcov : line a.1 b.1 ⊆ insert w (Subtype.val '' (line a b : Set AY)) := by
            intro p hp
            by_cases hpM : p ∈ M
            · exact Or.inl (hsub ⟨hp, hpM⟩ ⟨hwL, hwM⟩)
            · exact Or.inr ⟨⟨p, Set.mem_univ p, hpM⟩, hp, rfl⟩
          have hwnot : w ∉ Subtype.val '' (line a b : Set AY) := by
            rintro ⟨z, _, rfl⟩; exact z.2.2 hwM
          calc #(line a.1 b.1) ≤ #(insert w (Subtype.val '' (line a b : Set AY)) : Set Y) :=
                Cardinal.mk_le_mk_of_subset hcov
            _ = #(Subtype.val '' (line a b : Set AY) : Set Y) + 1 := Cardinal.mk_insert hwnot
            _ = #(line a b : Set AY) + 1 := by rw [Cardinal.mk_image_eq Subtype.val_injective]
        · have hcov : line a.1 b.1 ⊆ Subtype.val '' (line a b : Set AY) := fun p hp =>
            ⟨⟨p, Set.mem_univ p, fun hpM => hne ⟨p, hp, hpM⟩⟩, hp, rfl⟩
          calc #(line a.1 b.1) ≤ #(Subtype.val '' (line a b : Set AY)) :=
                Cardinal.mk_le_mk_of_subset hcov
            _ = #(line a b : Set AY) := Cardinal.mk_image_eq Subtype.val_injective
            _ ≤ #(line a b : Set AY) + 1 := le_self_add
      have h4' : (3 : Cardinal.{u}) + 1 ≤ #(line a b : Set AY) + 1 :=
        (by norm_num : (3 : Cardinal.{u}) + 1 ≤ 4).trans (h4L.trans hmk_le)
      by_contra hlt; push Not at hlt
      have hle2 : #(line a b : Set AY) ≤ 2 := cardinal_le_nat_of_lt_succ (by simpa using hlt)
      have hle3 : #(line a b : Set AY) + 1 ≤ 3 :=
        (add_le_add hle2 le_rfl).trans (by norm_num)
      exact absurd (h4'.trans hle3) (by norm_num)
    have hAY_sub_S : AY ⊆ S := fun y hy => by
      by_contra h; exact hy.2 (hHM (subset_flatHull H ⟨Set.mem_univ y, h⟩))
    let AS : Set S := (Subtype.val : S → Y) ⁻¹' AY
    let eA : LinerEquiv AY AS :=
      { toFun := fun p => ⟨⟨p.1, hAY_sub_S p.2⟩, p.2⟩
        invFun := fun p => ⟨p.1.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_L_iff := Iff.rfl }
    have hPC_AY : IsProjectiveCompletion AY := by
      have hdiff : (Set.univ : Set Y) \ AY = M := by ext y; simp [AY]
      refine ⟨⟨hPC.1.1, ?_⟩, hPC.2.1, fun _ => ⟨u, hdiff.symm ▸ hHM (subset_flatHull H huH)⟩⟩
      rw [hdiff, flatHull_eq_self hMhyp.1]
      exact fun hEq => hoM (hEq ▸ Set.mem_univ o)
    have hNorm_AY : IsNormalCompletion AY := isNormalCompletion_of_isLong_three hPC_AY h3AY
    have hAS_diff : (Set.univ : Set S) \ AS = (Subtype.val : S → Y) ⁻¹' M := by
      ext s; simp [AS, AY]
    have hAS_norm : IsNormalCompletion AS := by
      refine ⟨⟨h3S, ?_⟩, fun P hP hPnot => ?_⟩
      · rw [hAS_diff, flatHull_eq_self (isFlat_preimage_of_isFlat hMhyp.1)]
        intro hEq
        exact hoM (show (⟨o, hoS⟩ : S) ∈ (Subtype.val : S → Y) ⁻¹' M from hEq ▸ Set.mem_univ _)
      · rw [hAS_diff, flatHull_eq_self (isFlat_preimage_of_isFlat hMhyp.1)] at hPnot
        obtain ⟨a, haP, haM⟩ := Set.not_subset.mp hPnot
        obtain ⟨L, hL, hLP, p, hpP, hpL⟩ := exists_line_and_point_not_mem_of_isPlane hP
        obtain ⟨b, hbP, hba⟩ : ∃ b ∈ P, b ≠ a := by
          obtain ⟨x, hxL, y, hyL, hxy⟩ := hL.exists_two_ne
          by_cases hxa : x = a
          · exact ⟨y, hLP hyL, hxa ▸ hxy.symm⟩
          · exact ⟨x, hLP hxL, hxa⟩
        obtain ⟨c, hcP, hcab⟩ : ∃ c ∈ P, c ∉ line a b := by
          by_contra h; push Not at h
          have hle2 : rank P ≤ 2 :=
            (rank_mono h).trans ((isLine_iff_isFlat_and_rank_eq_two _).mp
            ⟨a, b, hba.symm, rfl⟩).2.le
          rw [hP.2] at hle2; exact absurd hle2 (by norm_num)
        have hco : c ≠ a := fun h => hcab (h ▸ pair_subset_line a b (Or.inl rfl))
        -- Replace `b` and `c` by points in `P \ M` on `line a b` and `line a c`.
        have hpick : ∀ q ∈ P, q ≠ a → ∃ q' ∈ line a q, q' ≠ a ∧ q'.1 ∉ M := by
          intro q hqP hqa
          have h3q : (2 : Cardinal.{u}) < #(line a q : Set S) :=
            lt_of_lt_of_le (by norm_num) (h3S _ ⟨a, q, hqa.symm, rfl⟩)
          have hsubM : (line a q ∩ (Subtype.val : S → Y) ⁻¹' M).Subsingleton := by
            intro r hr s hs; by_contra hrs
            exact haM (line_eq_of_mem (X := Y) hr.1 hs.1 (fun h => hrs (Subtype.ext h)) ▸
              hMhyp.1 r.1 hr.2 s.1 hs.2 <| pair_subset_line a.1 q.1 (Or.inl rfl))
          by_cases hne : (line a q ∩ (Subtype.val : S → Y) ⁻¹' M).Nonempty
          · obtain ⟨w, hwL, hwM⟩ := hne
            obtain ⟨q', hq'L, hq'a, hq'w⟩ := exists_third_ne_of_two_lt_mk h3q a w
            exact ⟨q', hq'L, hq'a, fun hq'M => hq'w (hsubM ⟨hq'L, hq'M⟩ ⟨hwL, hwM⟩)⟩
          · exact ⟨q, pair_subset_line a q (Or.inr rfl), hqa,
              fun hqM => hne ⟨q, pair_subset_line a q (Or.inr rfl), hqM⟩⟩
        obtain ⟨b', hb'ab, hb'a, hb'M⟩ := hpick b hbP hba
        obtain ⟨c', hc'ac, hc'a, hc'M⟩ := hpick c hcP hco
        have hb'P : b' ∈ P := hP.1 a haP b hbP hb'ab
        have hc'P : c' ∈ P := hP.1 a haP c hcP hc'ac
        have hlab' : line a b' = line a b :=
          line_eq_of_mem (pair_subset_line a b (Or.inl rfl)) hb'ab hb'a.symm
        have hc'not_ab' : c' ∉ line a b' := by
          rw [hlab']; intro h
          have hc_in : c ∈ line a b :=
            isFlat_line a b a (pair_subset_line a b (Or.inl rfl)) c' h
              (mem_line_right_of_mem hc'ac hc'a.symm)
          exact hcab hc_in
        have hPeq : P = flatHull ({a, b', c'} : Set S) :=
          plane_eq_flatHull_triple h3rkS hP haP hb'P hb'a.symm hc'P hc'not_ab'
        let P₀ : Set Y := flatHull (insert c'.1 (line a.1 b'.1))
        have hP₀ : IsPlane P₀ :=
          isPlane_flatHull_insert ⟨a.1, b'.1, fun h => hb'a (Subtype.ext h.symm), rfl⟩ hc'not_ab'
        have hP₀notM : ¬ P₀ ⊆ flatHull ((Set.univ : Set Y) \ AY) := by
          have hdiff : (Set.univ : Set Y) \ AY = M := by ext y; simp [AY]
          rw [hdiff, flatHull_eq_self hMhyp.1]
          exact fun h => haM (h (subset_flatHull _ (Set.mem_insert_of_mem _
            (pair_subset_line a.1 b'.1 (Or.inl rfl)))))
        have hP₀_AY : IsPlane ((Subtype.val : AY → Y) ⁻¹' P₀) := hNorm_AY.2 P₀ hP₀ hP₀notM
        have hPsubP₀ : Subtype.val '' P ⊆ P₀ := by
          rw [hPeq]
          refine (image_flatHull_subset_flatHull_image _).trans
            (flatHull_minimal (isFlat_flatHull _) ?_)
          rintro _ ⟨w, rfl | rfl | rfl, rfl⟩
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inl rfl)))
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ (pair_subset_line _ _ (Or.inr rfl)))
          · exact subset_flatHull _ (Set.mem_insert _ _)
        refine ⟨isFlat_preimage_of_isFlat hP.1, le_antisymm ?_ ?_⟩
        · have hsub : eA.symm '' ((Subtype.val : AS → S) ⁻¹' P) ⊆
          (Subtype.val : AY → Y) ⁻¹' P₀ := by
            rintro _ ⟨w, hwP, rfl⟩
            exact hPsubP₀ ⟨w.1, hwP, rfl⟩
          calc rank ((Subtype.val : AS → S) ⁻¹' P)
              = rank (eA.symm '' ((Subtype.val : AS → S) ⁻¹' P)) := (eA.symm.rank_image _).symm
            _ ≤ rank ((Subtype.val : AY → Y) ⁻¹' P₀) := rank_mono hsub
            _ = 3 := hP₀_AY.2
        · let a' : AS := ⟨a, Set.mem_univ a.1, haM⟩
          let b'' : AS := ⟨b', Set.mem_univ b'.1, hb'M⟩
          let c'' : AS := ⟨c', Set.mem_univ c'.1, hc'M⟩
          have hPl : IsPlane (flatHull (insert c'' (line a' b''))) :=
            isPlane_flatHull_insert ⟨a', b'', fun h => hb'a (congrArg Subtype.val h).symm, rfl⟩
              hc'not_ab'
          have hsub : flatHull (insert c'' (line a' b'')) ⊆ (Subtype.val : AS → S) ⁻¹' P :=
            flatHull_minimal (isFlat_preimage_of_isFlat hP.1)
              (Set.insert_subset hc'P (Set.preimage_mono (hP.1 a haP b' hb'P)))
          exact hPl.2 ▸ rank_mono hsub
    -- Transport `AS : Set S` back to `A : Set X := e ⁻¹' AS`.
    let A : Set X := e ⁻¹' AS
    let eAX : LinerEquiv AY A :=
      { toFun := fun p => ⟨e.symm (eA p).1, by
          change e (e.symm (eA p).1) ∈ AS; rw [e.apply_symm_apply]; exact (eA p).2⟩
        invFun := fun p => eA.symm ⟨e p.1, p.2⟩
        left_inv := fun p => by
          change eA.symm ⟨e (e.symm (eA p).1), _⟩ = p
          have h1 : (⟨e (e.symm (eA p).1), by rw [e.apply_symm_apply]; exact (eA p).2⟩ : AS) =
              eA p := Subtype.ext (e.apply_symm_apply (eA p).1)
          rw [h1]; exact eA.symm_apply_apply p
        right_inv := fun p => Subtype.ext (by
          change e.symm (eA (eA.symm ⟨e p.1, p.2⟩)).1 = p.1
          rw [eA.apply_symm_apply]; exact e.symm_apply_apply p.1)
        map_L_iff := fun {x y z} => by
          change L (e.symm (eA x).1) (e.symm (eA y).1) (e.symm (eA z).1) ↔ L x y z
          rw [e.symm.map_L_iff]
          exact eA.map_L_iff }
    refine ⟨A, ?_, (parallelity_invariance eAX 0).2.2.1.mp hAY_aff_reg.1,
      (regularity_invariance eAX 0).1.mp hAY_aff_reg.2, ⟨h3X, ?_⟩, fun P hP hPnot => ?_⟩
    · intro L hL
      have hmk : #(eAX.symm '' L) = #L := Cardinal.mk_image_eq eAX.symm.injective
      exact hmk ▸ h3AY _ ((eAX.symm.isLine_image_iff L).mpr hL)
    · intro hEq
      have h1 : e '' flatHull (Set.univ \ A) = flatHull (Set.univ \ AS) := by
        rw [image_flatHull]
        congr 1; ext s
        simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, A, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hEq'⟩ => hEq' ▸ hx, fun hs => ⟨e.symm s, by
          rwa [e.apply_symm_apply], e.apply_symm_apply s⟩⟩
      rw [hEq, Set.image_univ, e.surjective.range_eq] at h1
      exact hAS_norm.1.2 h1.symm
    · have hPe : IsPlane (e '' P) := (e.isPlane_image_iff P).mpr hP
      have hPenot : ¬ e '' P ⊆ flatHull (Set.univ \ AS) := by
        intro hsub; apply hPnot
        have h1 : flatHull (Set.univ \ AS) = e '' flatHull (Set.univ \ A) := by
          rw [image_flatHull]; congr 1; ext s
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, true_and, A, Set.mem_preimage]
          exact ⟨fun hs => ⟨e.symm s, by rwa [e.apply_symm_apply], e.apply_symm_apply s⟩,
            fun ⟨x, hx, hEq'⟩ => hEq' ▸ hx⟩
        rw [h1] at hsub
        intro x hxP
        obtain ⟨y, hy, hEq⟩ := hsub ⟨x, hxP, rfl⟩
        exact e.injective hEq ▸ hy
      have hPlS : IsPlane ((Subtype.val : AS → S) ⁻¹' (e '' P)) := hAS_norm.2 (e '' P) hPe hPenot
      let eSA : LinerEquiv A AS :=
        { toFun := fun p => ⟨e p.1, p.2⟩
          invFun := fun p => ⟨e.symm p.1, by
            change e (e.symm p.1) ∈ AS; rw [e.apply_symm_apply]; exact p.2⟩
          left_inv := fun p => Subtype.ext (e.symm_apply_apply p.1)
          right_inv := fun p => Subtype.ext (e.apply_symm_apply p.1)
          map_L_iff := e.map_L_iff }
      have hEqP : eSA '' ((Subtype.val : A → X) ⁻¹' P) = (Subtype.val : AS → S) ⁻¹' (e '' P) := by
        ext s; simp only [Set.mem_image, Set.mem_preimage, eSA]
        constructor
        · rintro ⟨a, haP, rfl⟩; exact ⟨a.1, haP, rfl⟩
        · rintro ⟨x, hxP, hEq⟩
          have hxA : x ∈ A := by change e x ∈ AS; rw [hEq]; exact s.2
          exact ⟨⟨x, hxA⟩, hxP, Subtype.ext hEq⟩
      exact (eSA.isPlane_image_iff _).mp (hEqP ▸ hPlS)
  · rintro ⟨A, h3A, hAffA, hRegA, hNormA⟩
    have hAne : Nonempty A := by
      by_contra hemp
      have hAemp : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hemp ⟨⟨x, hx⟩⟩
      have hdiff : (Set.univ : Set X) \ A = Set.univ := by simp [hAemp]
      exact hNormA.1.2 (by rw [hdiff, flatHull_eq_self isFlat_univ])
    have hCR : IsCompletelyRegular A := isCompletelyRegular_of_isAffine_of_isRegular hAffA hRegA
    let := spreadCompletionLiner hCR.1
    let SA : Set (SpreadCompletion A) := Set.range Sum.inl
    have hPCSA : IsProjectiveCompletion SA :=
      isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR hAne (Or.inl h3A)
    classical
    let eInl : LinerEquiv A SA :=
      { toFun := fun a => ⟨Sum.inl a, ⟨a, rfl⟩⟩
        invFun := fun p => p.2.choose
        left_inv := fun a =>
          Sum.inl_injective (⟨a, rfl⟩ : ∃ b, Sum.inl b = Sum.inl a).choose_spec
        right_inv := fun p => Subtype.ext p.2.choose_spec
        map_L_iff := Iff.rfl }
    obtain ⟨⟨F, ⟨hFinj, hFext⟩, _⟩, hFemb⟩ :=
      existsUnique_inj_linerHom_of_isNormalCompletion hNormA hPCSA h3A eInl
    let S : Set (SpreadCompletion A) := Set.range F.toFun
    let eF : LinerEquiv X S :=
      { toFun := fun x => ⟨F.toFun x, ⟨x, rfl⟩⟩
        invFun := fun p => p.2.choose
        left_inv := fun x => hFinj (⟨x, rfl⟩ : ∃ y, F.toFun y = F.toFun x).choose_spec
        right_inv := fun p => Subtype.ext p.2.choose_spec
        map_L_iff := fun {a b c} => hFemb h3rk F hFinj hFext a b c }
    refine ⟨SpreadCompletion A, spreadCompletionLiner hCR.1, S, ⟨eF⟩,
      ⟨hPCSA.1.1, ?_⟩, hPCSA.2.1, ?_⟩
    · have hSsub : SA ⊆ S := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a.1, hFext a⟩
      have hdiff_sub : (Set.univ : Set (SpreadCompletion A)) \ S ⊆
          (Set.univ : Set (SpreadCompletion A)) \ SA :=
        Set.sdiff_subset_sdiff_right hSsub
      intro hEq
      exact hPCSA.1.2 (Set.eq_univ_of_univ_subset (hEq.symm.subset.trans (flatHull_mono hdiff_sub)))
    · intro hrk2
      have hX2 : rank (Set.univ : Set X) = 2 := by
        have h := eF.rank_image (Set.univ : Set X)
        rw [Set.image_univ, eF.surjective.range_eq] at h
        exact h.symm.trans hrk2
      exact absurd (isProjective_of_rank_univ_le_two hX2.le) hNotProj

end Theorem8_4_1

section FiniteProclus

variable {X : Type u} [Liner X]

/-- Partitioning `X \ {x}` by lines through `x` in a finite liner. -/
private lemma card_univ_eq_one_add_sum_lines [Fintype X] (x : X)
    (Lx : Finset (Set X)) (hLx : ∀ L : Set X, L ∈ Lx ↔ IsLine L ∧ x ∈ L) :
    Fintype.card X = 1 + ∑ L ∈ Lx, (Nat.card L - 1) := by
  classical
  let f : {y : X // y ≠ x} → Lx := fun y =>
    ⟨line x y.1, (hLx _).mpr ⟨⟨x, y.1, y.2.symm, rfl⟩, pair_subset_line x y.1 (Or.inl rfl)⟩⟩
  have hcard_ne : Fintype.card {y : X // y ≠ x} + 1 = Fintype.card X := by
    have h1 : Fintype.card {y : X // y ≠ x} = Fintype.card X - 1 := by
      simpa only [ne_eq, Fintype.card_unique] using
        Fintype.card_subtype_compl (fun y : X => y = x)
    have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  have hsum : Fintype.card {y : X // y ≠ x} =
      ∑ L ∈ Lx.attach, Fintype.card {y : {y : X // y ≠ x} // f y = L} := by
    rw [← Finset.univ_eq_attach, ← Fintype.card_sigma]
    exact Fintype.card_congr
      { toFun := fun y => ⟨f y, y, rfl⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _, h⟩ => by subst h; rfl }
  have hfiber : ∀ L : Lx, Fintype.card {y : {y : X // y ≠ x} // f y = L} = Nat.card L.1 - 1 := by
    intro L
    obtain ⟨hLline, hxL⟩ := (hLx L.1).mp L.2
    have heq : {y : {y : X // y ≠ x} // f y = L} ≃ {y : L.1 // y.1 ≠ x} :=
      { toFun := fun ⟨⟨y, hyx⟩, hfy⟩ =>
          ⟨⟨y, by
            have hEq : line x y = L.1 := congrArg Subtype.val hfy
            exact hEq ▸ pair_subset_line x y (Or.inr rfl)⟩, hyx⟩
        invFun := fun ⟨⟨y, hyL⟩, hyx⟩ =>
          ⟨⟨y, hyx⟩, Subtype.ext (hLline.line_eq hxL hyL hyx.symm)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq]
    have hsub : Fintype.card {y : L.1 // y.1 ≠ x} + 1 = Fintype.card L.1 := by
      have h1 : Fintype.card {y : L.1 // y ≠ ⟨x, hxL⟩} = Fintype.card L.1 - 1 := by
        simpa only [ne_eq, Fintype.card_unique] using
          Fintype.card_subtype_compl (fun y : L.1 => y = ⟨x, hxL⟩)
      have h2 : Fintype.card {y : L.1 // y ≠ ⟨x, hxL⟩} = Fintype.card {y : L.1 // y.1 ≠ x} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun y => Subtype.ext_iff.not)
      have hpos : 0 < Fintype.card L.1 := Fintype.card_pos_iff.mpr ⟨⟨x, hxL⟩⟩
      omega
    rw [Nat.card_eq_fintype_card]
    omega
  rw [Finset.sum_congr rfl (fun L _ => hfiber L), Finset.sum_attach Lx (fun L => Nat.card L - 1)]
    at hsum
  omega

/-- Theorem 8.4.6: Every non-projective finite proaffine regular liner `X` has a projective
completion. -/
theorem hasProjectiveCompletion_of_finite_proaffine_regular [Finite X]
    (hNotProj : ¬ IsProjective X) (hPA : IsProaffine X) (hReg : IsRegular X) :
    HasProjectiveCompletion X := by
  by_cases hrk3 : rank (Set.univ : Set X) ≠ 3
  · exact hasProjectiveCompletion_of_isCompletelyRegular
      (isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk3) hNotProj
  push Not at hrk3
  have hPlane : IsPlaneLiner X := hrk3
  have hProcl : IsProclus X := by
    apply ((proclus_tfae (X := X)).out 1 2).mpr
    exact ⟨hPA, isKProregular_of_isKRegular (isRegular_iff_forall_isKRegular.mp hReg 3)⟩
  by_cases h3X : IsLong X 3
  swap
  · exact (small_proclus_plane_structure hProcl hPlane hNotProj h3X).1
  have h3rk : IsKRanked X 3 :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  -- If `X` is 2-balanced, it is Playfair (hence affine & completely regular).
  by_cases h2bal : IsKBalanced X 2
  · have h3bal : IsKBalanced X 3 := by
      refine ⟨#X, fun P hP hP3 => ?_⟩
      have hPeq : P = Set.univ :=
        h3rk P Set.univ hP isFlat_univ (Set.subset_univ P) (hP3.trans hPlane.symm)
          (by rw [hP3]; simp) hP3.le
      rw [hPeq, Cardinal.mk_univ]
    obtain ⟨κ, hPar⟩ :=
      ((finite_threeLong_parallel_iff_balanced23 h3X hPlane.ge).1).mpr ⟨h2bal, h3bal⟩
    have hhypo1 : IsKHypoparallel X 1 := isProclus_iff_isKHypoparallel_one.mp hProcl
    have hκ_le1 : κ ≤ 1 := by
      obtain ⟨Λ, hΛ, _, x, _, hxΛ⟩ :=
        exists_line_and_point_not_mem_of_isPlane ⟨isFlat_univ, hPlane⟩
      rw [← hPar Set.univ Λ ⟨isFlat_univ, hPlane⟩ hΛ (Set.subset_univ Λ) x ⟨Set.mem_univ x, hxΛ⟩]
      exact hhypo1 Set.univ Λ ⟨isFlat_univ, hPlane⟩ hΛ (Set.subset_univ Λ) x ⟨Set.mem_univ x, hxΛ⟩
    by_cases hκ0 : κ = 0
    · exact absurd (isKParallel_zero_iff_isProjective.mp (hκ0 ▸ hPar)) hNotProj
    · have hκ1 : κ = 1 :=
        le_antisymm hκ_le1 (by
          have hpos : (0 : Cardinal.{u}) < κ := pos_iff_ne_zero.mpr hκ0
          simpa using cardinal_add_one_le_of_lt Cardinal.aleph0_pos hpos)
      have hAff : IsAffine X := isAffine_of_isKParallel_one (hκ1 ▸ hPar)
      exact hasProjectiveCompletion_of_isCompletelyRegular
        (isCompletelyRegular_of_isAffine_of_isRegular hAff hReg) hNotProj
  -- Now `X` is a finite 3-long Proclus plane that is not 2-balanced.
  classical
  have : Fintype X := Fintype.ofFinite X
  let allL : Finset (Set X) := Finset.univ.filter (fun L : Set X => IsLine L)
  have hallL : ∀ L : Set X, L ∈ allL ↔ IsLine L := by
    intro L; simp [allL]
  obtain ⟨L_ex, hL_ex, _, _, _, _⟩ :=
    exists_line_and_point_not_mem_of_isPlane ⟨isFlat_univ, hPlane⟩
  have hallL_ne : allL.Nonempty := ⟨L_ex, (hallL L_ex).mpr hL_ex⟩
  obtain ⟨Λ₀, hΛ₀mem, hΛ₀min⟩ := allL.exists_min_image (fun L => Nat.card L) hallL_ne
  have hΛ₀line : IsLine Λ₀ := (hallL Λ₀).mp hΛ₀mem
  let l : ℕ := Nat.card Λ₀
  have hcard_eq_mk : ∀ S : Set X, (Nat.card S : Cardinal.{u}) = #S := fun S => by
    rw [Nat.card_eq_fintype_card, Cardinal.mk_fintype]
  have hl_le : ∀ L : Set X, IsLine L → l ≤ Nat.card L := fun L hL =>
    hΛ₀min L ((hallL L).mpr hL)
  have hl3 : 3 ≤ l := by
    have h1 : (3 : Cardinal.{u}) ≤ (l : Cardinal.{u}) := by
      rw [hcard_eq_mk]; exact h3X Λ₀ hΛ₀line
    exact_mod_cast h1
  -- Claim 8.4.7: every line has cardinality `l` or `l + 1`.
  have hClaim7 : ∀ L : Set X, IsLine L → Nat.card L = l ∨ Nat.card L = l + 1 := by
    intro L hL
    have hge : l ≤ Nat.card L := hl_le L hL
    have hle : Nat.card L ≤ l + 1 := by
      by_cases hEq : L = Λ₀
      · rw [hEq]; omega
      · by_cases hinter : (L ∩ Λ₀).Nonempty
        · have hne : flatHull (L ∪ Λ₀) ≠ L ∪ Λ₀ :=
            flatHull_union_ne_union_of_isLong_three h3X hL hΛ₀line hEq
          have h1 := (mk_line_of_inter_of_isProaffine_or_isProjective hL hΛ₀line hinter hne).1 hPA
          rw [← hcard_eq_mk L, ← hcard_eq_mk Λ₀] at h1
          exact_mod_cast h1
        · rw [Set.not_nonempty_iff_eq_empty] at hinter
          have hdisj : Disjoint L Λ₀ := Set.disjoint_iff_inter_eq_empty.mpr hinter
          have h1 := mk_eq_of_disjoint_of_rank_union_le_three hProcl hL hΛ₀line hdisj
            (hPlane ▸ rank_mono (Set.subset_univ _))
          rw [← hcard_eq_mk L, ← hcard_eq_mk Λ₀] at h1
          have h2 : Nat.card L = l := by exact_mod_cast h1
          omega
    omega
  let Lx (x : X) : Finset (Set X) := allL.filter (fun L => x ∈ L)
  have hLx_mem : ∀ x L, L ∈ Lx x ↔ IsLine L ∧ x ∈ L := by
    intro x L; simp [Lx, allL]
  have hLx_card_eq : ∀ x : X, ((Lx x).card : Cardinal.{u}) = #(linesInThrough Set.univ x) := by
    intro x
    have hEq : (Lx x : Set (Set X)) = linesInThrough Set.univ x := by
      ext L; simp [Lx, allL, linesInThrough]
    rw [← hEq]
    exact Cardinal.mk_coe_finset.symm
  -- Claim 8.4.8: for every line `L` and `x ∉ L`, `(Lx x).card ∈ {Nat.card L, Nat.card L + 1}`.
  have hClaim8 : ∀ {L : Set X} {x : X}, IsLine L → x ∉ L →
      (Lx x).card = Nat.card L ∨ (Lx x).card = Nat.card L + 1 := by
    intro L x hL hxL
    have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hL (Set.subset_univ L)
      (Set.mem_univ x) hxL
    rw [← hLx_card_eq x, ← hcard_eq_mk L] at hmk
    have hpar_le1 : #(parallelLines Set.univ L x) ≤ 1 :=
      isProclus_iff_isKHypoparallel_one.mp hProcl Set.univ L ⟨isFlat_univ, hPlane⟩ hL
        (Set.subset_univ L) x ⟨Set.mem_univ x, hxL⟩
    have hge : Nat.card L ≤ (Lx x).card := by
      have : (Nat.card L : Cardinal.{u}) ≤ ((Lx x).card : Cardinal.{u}) := by
        rw [hmk]; exact le_add_self
      exact_mod_cast this
    have hle : (Lx x).card ≤ Nat.card L + 1 := by
      have : ((Lx x).card : Cardinal.{u}) ≤ (Nat.card L : Cardinal.{u}) + 1 := by
        rw [hmk, add_comm]; exact add_le_add le_rfl hpar_le1
      exact_mod_cast this
    omega
  -- Claim 8.4.9: every `x : X` has `(Lx x).card ∈ {l, l + 1}`.
  have hClaim9 : ∀ x : X, (Lx x).card = l ∨ (Lx x).card = l + 1 := by
    intro x
    by_cases hex : ∃ L : Set X, IsLine L ∧ x ∉ L ∧ Nat.card L = l
    · obtain ⟨L, hL, hxL, hcard⟩ := hex
      rw [← hcard]; exact hClaim8 hL hxL
    · push Not at hex
      have hall_long : ∀ L : Set X, IsLine L → x ∉ L → Nat.card L = l + 1 := fun L hL hxL =>
        (hClaim7 L hL).resolve_left (hex L hL hxL)
      have hxΛ₀ : x ∈ Λ₀ := by
        by_contra h; exact hex Λ₀ hΛ₀line h rfl
      have hLy_eq : ∀ y : X, y ∉ Λ₀ → (Lx y).card = l := by
        intro y hyΛ₀
        rcases hClaim8 hΛ₀line hyΛ₀ with h | h
        · exact h
        · exfalso
          have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hΛ₀line (Set.subset_univ Λ₀)
            (Set.mem_univ y) hyΛ₀
          rw [← hLx_card_eq y, ← hcard_eq_mk Λ₀, h] at hmk
          have hpar1 : #(parallelLines Set.univ Λ₀ y) = 1 := by
            have h1 : (1 : Cardinal.{u}) + (l : Cardinal.{u}) =
                #(parallelLines Set.univ Λ₀ y) + (l : Cardinal.{u}) := by
              rw [← hmk, Nat.cast_add, Nat.cast_one, add_comm]
            exact (cardinal_add_right_cancel h1 (Or.inl natCast_lt_aleph0)).symm
          obtain ⟨L, hLpar⟩ : (parallelLines Set.univ Λ₀ y).Nonempty :=
            Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (hpar1 ▸ one_ne_zero))
          have hxnotL : x ∉ L := fun hxL => (hLpar.2.2 hxL).2 hxΛ₀
          have hcardL : Nat.card L = l + 1 := hall_long L hLpar.1 hxnotL
          have hdisj : Disjoint L Λ₀ :=
            Set.disjoint_iff_inter_eq_empty.mpr (parallelLines.inter_eq_empty hLpar)
          have hEq := mk_eq_of_disjoint_of_rank_union_le_three hProcl hLpar.1 hΛ₀line hdisj
            (hPlane ▸ rank_mono (Set.subset_univ _))
          rw [← hcard_eq_mk L, ← hcard_eq_mk Λ₀] at hEq
          have hEq' : Nat.card L = l := by exact_mod_cast hEq
          omega
      obtain ⟨y, hyΛ₀⟩ : ∃ y : X, y ∉ Λ₀ := by
        by_contra h; push Not at h
        have : rank (Set.univ : Set X) = 2 := by
          rw [← Set.eq_univ_of_forall h]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hΛ₀line).2
        rw [hPlane] at this; exact absurd this (by norm_num)
      have hxy : x ≠ y := fun h => hyΛ₀ (h ▸ hxΛ₀)
      have hLxy_y : line x y ∈ Lx y :=
        (hLx_mem y _).mpr ⟨⟨x, y, hxy, rfl⟩, pair_subset_line x y (Or.inr rfl)⟩
      have hLxy_x : line x y ∈ Lx x :=
        (hLx_mem x _).mpr ⟨⟨x, y, hxy, rfl⟩, pair_subset_line x y (Or.inl rfl)⟩
      have hcard_y : Fintype.card X = l * (l - 1) + Nat.card (line x y) := by
        have h1 := card_univ_eq_one_add_sum_lines y (Lx y) (hLx_mem y)
        rw [← Finset.add_sum_erase _ _ hLxy_y] at h1
        have hsum_er : ∑ L ∈ (Lx y).erase (line x y), (Nat.card L - 1) = (l - 1) * l := by
          have hconst : ∀ L ∈ (Lx y).erase (line x y), Nat.card L - 1 = l := by
            intro L hL
            have hLne : L ≠ line x y := (Finset.mem_erase.mp hL).1
            have ⟨hLline, hyL⟩ := (hLx_mem y L).mp (Finset.mem_erase.mp hL).2
            have hxnotL : x ∉ L := fun hxL => hLne (hLline.line_eq hxL hyL hxy).symm
            rw [hall_long L hLline hxnotL]; omega
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hLxy_y,
            hLy_eq y hyΛ₀, smul_eq_mul]
        have hpos : 1 ≤ Nat.card (line x y) := by
          have := hl_le (line x y) ⟨x, y, hxy, rfl⟩; omega
        rw [hsum_er] at h1
        have hcomm : (l - 1) * l = l * (l - 1) := mul_comm _ _
        omega
      have hcard_x : Nat.card (line x y) + ((Lx x).card - 1) * (l - 1) ≤ Fintype.card X := by
        have h1 := card_univ_eq_one_add_sum_lines x (Lx x) (hLx_mem x)
        rw [← Finset.add_sum_erase _ _ hLxy_x] at h1
        have hsum_ge : ((Lx x).card - 1) * (l - 1) ≤
            ∑ L ∈ (Lx x).erase (line x y), (Nat.card L - 1) := by
          calc ((Lx x).card - 1) * (l - 1)
              = ∑ _L ∈ (Lx x).erase (line x y), (l - 1) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hLxy_x, smul_eq_mul]
            _ ≤ ∑ L ∈ (Lx x).erase (line x y), (Nat.card L - 1) := by
                refine Finset.sum_le_sum fun L hL => ?_
                have hLline := ((hLx_mem x L).mp (Finset.mem_erase.mp hL).2).1
                have := hl_le L hLline; omega
        have hpos : 1 ≤ Nat.card (line x y) := by
          have := hl_le (line x y) ⟨x, y, hxy, rfl⟩; omega
        omega
      have hle_mul : ((Lx x).card - 1) * (l - 1) ≤ l * (l - 1) := by omega
      have hle_x : (Lx x).card - 1 ≤ l := Nat.le_of_mul_le_mul_right hle_mul (by omega)
      have hge_x : l ≤ (Lx x).card := by
        obtain ⟨L, hL, hxL⟩ : ∃ L : Set X, IsLine L ∧ x ∉ L := by
          obtain ⟨z, hz⟩ : ∃ z : X, z ∉ line x y := by
            by_contra h; push Not at h
            have : rank (Set.univ : Set X) = 2 := by
              rw [← Set.eq_univ_of_forall h]
              exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x, y, hxy, rfl⟩).2
            rw [hPlane] at this; exact absurd this (by norm_num)
          have hyz : y ≠ z := fun h => hz (h ▸ pair_subset_line x y (Or.inr rfl))
          refine ⟨line y z, ⟨y, z, hyz, rfl⟩, fun hx' => hz ?_⟩
          exact (line_comm y x).subset (mem_line_right_of_mem hx' hxy.symm)
        have h1 := hClaim8 hL hxL
        have h2 := hl_le L hL
        omega
      omega
  -- Split into Case I (`∃ x, (Lx x).card = l`) and Case II (`∀ x, (Lx x).card = l + 1`).
  by_cases hCase1 : ∃ x : X, (Lx x).card = l
  · -- Case I: `X` is an affine plane with an attached point `x` at infinity.
    obtain ⟨x, hx_deg⟩ := hCase1
    -- Claim 8.4.10: every line not containing `x` has cardinality `l`.
    have hClaim10 : ∀ L : Set X, IsLine L → x ∉ L → Nat.card L = l := by
      intro L hL hxL
      have h1 := hClaim8 hL hxL
      have h2 := hl_le L hL
      omega
    -- Claim 8.4.11: there exist two distinct lines of length `l + 1` through `x`.
    have hClaim11 : ∃ L₁ L₂ : Set X, IsLine L₁ ∧ IsLine L₂ ∧ x ∈ L₁ ∧ x ∈ L₂ ∧
        L₁ ≠ L₂ ∧ Nat.card L₁ = l + 1 ∧ Nat.card L₂ = l + 1 := by
      obtain ⟨L₁, hL₁, hL₁card⟩ : ∃ L : Set X, IsLine L ∧ Nat.card L = l + 1 := by
        by_contra h; push Not at h
        apply h2bal; refine ⟨(l : Cardinal.{u}),
          isKBalancedWith_two_iff (l : Cardinal.{u}) |>.mpr ?_⟩
        intro L hL
        rw [← hcard_eq_mk L, (hClaim7 L hL).resolve_right (h L hL)]
      have hxL₁ : x ∈ L₁ := by
        by_contra h; have := hClaim10 L₁ hL₁ h; omega
      by_contra hno2
      push Not at hno2
      have hall_other : ∀ L ∈ (Lx x).erase L₁, Nat.card L = l := by
        intro L hL
        have hLne : L ≠ L₁ := (Finset.mem_erase.mp hL).1
        have ⟨hLline, hxL⟩ := (hLx_mem x L).mp (Finset.mem_erase.mp hL).2
        exact (hClaim7 L hLline).resolve_right (fun hcard =>
          hno2 L₁ L hL₁ hLline hxL₁ hxL hLne.symm hL₁card hcard)
      have hL₁mem : L₁ ∈ Lx x := (hLx_mem x L₁).mpr ⟨hL₁, hxL₁⟩
      have hcardX1 : Fintype.card X = 1 + l + (l - 1) * (l - 1) := by
        have h1 := card_univ_eq_one_add_sum_lines x (Lx x) (hLx_mem x)
        rw [← Finset.add_sum_erase _ _ hL₁mem] at h1
        have hsum : ∑ L ∈ (Lx x).erase L₁, (Nat.card L - 1) = (l - 1) * (l - 1) := by
          rw [Finset.sum_congr rfl (fun L hL => by rw [hall_other L hL]),
            Finset.sum_const, Finset.card_erase_of_mem hL₁mem, hx_deg, smul_eq_mul]
        rw [hL₁card, hsum] at h1; omega
      obtain ⟨y, hyL₁⟩ : ∃ y : X, y ∉ L₁ := by
        by_contra h; push Not at h
        have : rank (Set.univ : Set X) = 2 := by
          rw [← Set.eq_univ_of_forall h]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL₁).2
        rw [hPlane] at this; exact absurd this (by norm_num)
      have hy_deg : (Lx y).card = l + 1 := by
        have h1 := hClaim8 hL₁ hyL₁
        have h2 := hClaim9 y
        omega
      have hcardX2 : Fintype.card X = 1 + (l + 1) * (l - 1) := by
        have h1 := card_univ_eq_one_add_sum_lines y (Lx y) (hLx_mem y)
        have hconst : ∀ L ∈ Lx y, Nat.card L - 1 = l - 1 := by
          intro L hL
          have ⟨hLline, hyL⟩ := (hLx_mem y L).mp hL
          by_cases hxL : x ∈ L
          · have hLne : L ≠ L₁ := fun h => hyL₁ (h ▸ hyL)
            rw [hall_other L (Finset.mem_erase.mpr ⟨hLne, (hLx_mem x L).mpr ⟨hLline, hxL⟩⟩)]
          · rw [hClaim10 L hLline hxL]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hy_deg, smul_eq_mul] at h1
        exact h1
      have hsub : l - 1 + 1 = l := by omega
      nlinarith
    -- Claim 8.4.12: every `y ≠ x` has `(Lx y).card = l + 1`.
    have hClaim12 : ∀ y : X, y ≠ x → (Lx y).card = l + 1 := by
      intro y hyx
      obtain ⟨L₁, L₂, hL₁, hL₂, hxL₁, hxL₂, hne, h1, h2⟩ := hClaim11
      by_cases hyL₁ : y ∈ L₁
      · have hyL₂ : y ∉ L₂ := fun h => hne (hL₁.eq_of_mem_two hL₂ hxL₁ hyL₁ hxL₂ h hyx.symm)
        have ha := hClaim8 hL₂ hyL₂; have hb := hClaim9 y; omega
      · have ha := hClaim8 hL₁ hyL₁; have hb := hClaim9 y; omega
    -- Claim 8.4.13: every line through `x` has cardinality `l + 1`.
    have hClaim13 : ∀ L : Set X, IsLine L → x ∈ L → Nat.card L = l + 1 := by
      intro L hL hxL
      by_contra hne
      have hLcard : Nat.card L = l := (hClaim7 L hL).resolve_right hne
      obtain ⟨L₁, _, hL₁, _, hxL₁, _, _, hL₁card, _⟩ := hClaim11
      obtain ⟨y, hyL₁, hyx⟩ := hL₁.exists_ne x
      obtain ⟨z, hzL, hzx⟩ := hL.exists_ne x
      have hcard_z : Fintype.card X = 1 + (l + 1) * (l - 1) := by
        have h1 := card_univ_eq_one_add_sum_lines z (Lx z) (hLx_mem z)
        have hconst : ∀ M ∈ Lx z, Nat.card M - 1 = l - 1 := by
          intro M hM
          have ⟨hMline, hzM⟩ := (hLx_mem z M).mp hM
          by_cases hxM : x ∈ M
          · have hEq : M = L := hMline.eq_of_mem_two hL hxM hzM hxL hzL hzx.symm
            rw [hEq, hLcard]
          · rw [hClaim10 M hMline hxM]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, hClaim12 z hzx, smul_eq_mul] at h1
        exact h1
      have hL₁mem : L₁ ∈ Lx y := (hLx_mem y L₁).mpr ⟨hL₁, hyL₁⟩
      have hcard_y : Fintype.card X = 1 + l + l * (l - 1) := by
        have h1 := card_univ_eq_one_add_sum_lines y (Lx y) (hLx_mem y)
        rw [← Finset.add_sum_erase _ _ hL₁mem] at h1
        have hconst : ∀ M ∈ (Lx y).erase L₁, Nat.card M - 1 = l - 1 := by
          intro M hM
          have hMne : M ≠ L₁ := (Finset.mem_erase.mp hM).1
          have ⟨hMline, hyM⟩ := (hLx_mem y M).mp (Finset.mem_erase.mp hM).2
          have hxnotM : x ∉ M := fun hxM =>
            hMne (hMline.eq_of_mem_two hL₁ hxM hyM hxL₁ hyL₁ hyx.symm)
          rw [hClaim10 M hMline hxnotM]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem hL₁mem,
          hClaim12 y hyx, hL₁card, smul_eq_mul, Nat.add_sub_cancel] at h1
        omega
      have hsub : l - 1 + 1 = l := by omega
      nlinarith
    -- Now `A := Set.univ \ {x}` is a 3-long affine regular plane, and `X` is a normal completion.
    let A : Set X := Set.univ \ {x}
    have hcardA : ∀ S : Set A, (Nat.card S : Cardinal.{u}) = #S := fun S => by
          rw [Nat.card_eq_fintype_card, Cardinal.mk_fintype]
    have hA_line_card : ∀ L : Set A, IsLine L → Nat.card L = l := by
      rintro L ⟨a, b, hab, rfl⟩
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      have hsub : Subtype.val '' (line a b : Set A) = line a.1 b.1 \ {x} := by
        ext p; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.2.2⟩
        · rintro ⟨hp, hpx⟩; exact ⟨⟨p, Set.mem_univ p, hpx⟩, hp, rfl⟩
      have hmk : #(line a b : Set A) = #(line a.1 b.1 \ {x} : Set X) := by
        rw [← hsub, Cardinal.mk_image_eq Subtype.val_injective]
      by_cases hxL : x ∈ line a.1 b.1
      · have h1 := hClaim13 (line a.1 b.1) ⟨a.1, b.1, hab', rfl⟩ hxL
        rw [mk_sdiff_singleton_eq_sub_one hxL, ← hcard_eq_mk (line a.1 b.1), h1, cardSubOne_nat]
          at hmk
        rw [← hcardA] at hmk
        have h2 : Nat.card (line a b : Set A) = l + 1 - 1 := by exact_mod_cast hmk
        omega
      · have h1 := hClaim10 (line a.1 b.1) ⟨a.1, b.1, hab', rfl⟩ hxL
        have hdiff : line a.1 b.1 \ {x} = line a.1 b.1 :=
          Set.sdiff_singleton_eq_self hxL
        rw [hdiff, ← hcard_eq_mk (line a.1 b.1), ← hcardA, h1] at hmk
        exact_mod_cast hmk
    have h3A : IsLong A 3 := by
      intro L hL
      rw [← hcardA L, hA_line_card L hL]
      exact_mod_cast hl3
    have hA_uniq_par : ∀ L : Set A, IsLine L → ∀ y : A, y ∉ L →
        ∃! Λ : Set A, IsLine Λ ∧ y ∈ Λ ∧ Λ ∩ L = ∅ := by
      intro L hL y hyL
      have hLY := ambient_line_of_subliner_line hL
      let LY : Set X := flatHull (Subtype.val '' L : Set X)
      have hyLY : y.1 ∉ LY := fun h => hyL (hLY.2 ▸ h)
      by_cases hxLY : x ∈ LY
      · let Λ : Set A := (Subtype.val : A → X) ⁻¹' line y.1 x
        have hyx : y.1 ≠ x := y.2.2
        have hΛline : IsLine Λ := by
          have hcard := hClaim13 (line y.1 x) ⟨y.1, x, hyx, rfl⟩
            (pair_subset_line y.1 x (Or.inr rfl))
          have h2lt : (2 : Cardinal.{u}) < #(line y.1 x) := by
            rw [← hcard_eq_mk, hcard]; exact_mod_cast (by omega : 2 < l + 1)
          obtain ⟨z, hz, hzy, hzx⟩ := exists_third_ne_of_two_lt_mk h2lt y.1 x
          refine ⟨y, ⟨z, Set.mem_univ z, hzx⟩, fun h => hzy (congrArg Subtype.val h).symm, ?_⟩
          rw [line_subliner_eq_preimage,
            line_eq_of_mem (pair_subset_line y.1 x (Or.inl rfl)) hz hzy.symm]
        have hΛdisj : Λ ∩ L = ∅ := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hwΛ hwL
          have hwx : w.1 ≠ x := w.2.2
          have hEq : line y.1 x = LY :=
            (line_eq_of_mem hwΛ (pair_subset_line y.1 x (Or.inr rfl)) hwx).symm.trans
              (hLY.1.line_eq (hLY.2.symm.subset hwL) hxLY hwx)
          exact hyLY (hEq ▸ pair_subset_line y.1 x (Or.inl rfl))
        refine ⟨Λ, ⟨hΛline, pair_subset_line y.1 x (Or.inl rfl), hΛdisj⟩, ?_⟩
        rintro Λ' ⟨hΛ'line, hyΛ', hΛ'disj⟩
        have hΛ'Y := ambient_line_of_subliner_line hΛ'line
        have hcardΛ' : Nat.card (flatHull (Subtype.val '' Λ' : Set X)) = l + 1 ∨
            Nat.card (flatHull (Subtype.val '' Λ' : Set X)) = l :=
          (hClaim7 _ hΛ'Y.1).symm
        -- If `x ∉ Λ'Y`, then `Λ'Y` meets `LY` at some `w ≠ x`, contradicting `Λ' ∩ L = ∅`
        -- (since `LY` has `l + 1` points and `(Lx y).card = l + 1`).
        have hxΛ'Y : x ∈ flatHull (Subtype.val '' Λ' : Set X) := by
          by_contra hxnot
          -- Every line through `y` in `X` meets `LY` (since `|LY| = l + 1 = |(Lx y)|`).
          have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hLY.1 (Set.subset_univ LY)
            (Set.mem_univ y.1) hyLY
          rw [← hLx_card_eq y.1, hClaim12 y.1 hyx, ← hcard_eq_mk LY,
            hClaim13 LY hLY.1 hxLY] at hmk
          have hpar0 : #(parallelLines Set.univ LY y.1) = 0 := by
            have h1 : (0 : Cardinal.{u}) + ((l + 1 : ℕ) : Cardinal.{u}) =
                #(parallelLines Set.univ LY y.1) + ((l + 1 : ℕ) : Cardinal.{u}) := by
              rw [zero_add]; exact hmk
            exact (cardinal_add_right_cancel h1 (Or.inl natCast_lt_aleph0)).symm
          have hne : (flatHull (Subtype.val '' Λ' : Set X) ∩ LY).Nonempty := by
            by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
            have hmem : flatHull (Subtype.val '' Λ' : Set X) ∈ parallelLines Set.univ LY y.1 :=
              ⟨hΛ'Y.1, subset_flatHull _ ⟨y, hyΛ', rfl⟩, fun z hz =>
                ⟨Set.mem_univ z, fun hzLY => Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzLY⟩⟩⟩
            exact Cardinal.mk_ne_zero_iff.mpr ⟨⟨_, hmem⟩⟩ hpar0
          obtain ⟨w, hwΛ', hwLY⟩ := hne
          have hwx : w ≠ x := fun h => hxnot (h ▸ hwΛ')
          exact Set.eq_empty_iff_forall_notMem.mp hΛ'disj ⟨w, Set.mem_univ w, hwx⟩
            ⟨hΛ'Y.2 ▸ hwΛ', hLY.2 ▸ hwLY⟩
        have hEqY : flatHull (Subtype.val '' Λ' : Set X) = line y.1 x :=
          (hΛ'Y.1.line_eq (subset_flatHull _ ⟨y, hyΛ', rfl⟩) hxΛ'Y hyx).symm
        rw [← hΛ'Y.2, hEqY]
      · -- `x ∉ LY`, so `Nat.card LY = l` and `(Lx y.1).card = l + 1`, giving a unique parallel.
        have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hLY.1 (Set.subset_univ LY)
          (Set.mem_univ y.1) hyLY
        rw [← hLx_card_eq y.1, hClaim12 y.1 y.2.2, ← hcard_eq_mk LY,
          hClaim10 LY hLY.1 hxLY] at hmk
        have hpar1 : #(parallelLines Set.univ LY y.1) = 1 := by
          have h1 : (1 : Cardinal.{u}) + (l : Cardinal.{u}) =
              #(parallelLines Set.univ LY y.1) + (l : Cardinal.{u}) := by
            rw [← hmk, Nat.cast_add, Nat.cast_one, add_comm]
          exact (cardinal_add_right_cancel h1 (Or.inl natCast_lt_aleph0)).symm
        obtain ⟨ΛY, hΛYpar⟩ : (parallelLines Set.univ LY y.1).Nonempty :=
          Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (hpar1 ▸ one_ne_zero))
        let Λ : Set A := (Subtype.val : A → X) ⁻¹' ΛY
        have hΛline : IsLine Λ := by
          have h3Λ : (2 : Cardinal.{u}) < #ΛY := by
            rw [← hcard_eq_mk]; exact_mod_cast
              (by have := hl_le ΛY hΛYpar.1; omega : 2 < Nat.card ΛY)
          obtain ⟨z, hz, hzy, hzx⟩ := exists_third_ne_of_two_lt_mk h3Λ y.1 x
          refine ⟨y, ⟨z, Set.mem_univ z, hzx⟩, fun h => hzy (congrArg Subtype.val h).symm, ?_⟩
          rw [line_subliner_eq_preimage, hΛYpar.1.line_eq hΛYpar.2.1 hz hzy.symm]
        have hΛdisj : Λ ∩ L = ∅ := by
          ext w; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hwΛ hwL
          exact (hΛYpar.2.2 hwΛ).2 (hLY.2.symm.subset hwL)
        refine ⟨Λ, ⟨hΛline, hΛYpar.2.1, hΛdisj⟩, ?_⟩
        rintro Λ' ⟨hΛ'line, hyΛ', hΛ'disj⟩
        have hΛ'Y := ambient_line_of_subliner_line hΛ'line
        have hΛ'par : flatHull (Subtype.val '' Λ' : Set X) ∈ parallelLines Set.univ LY y.1 := by
          refine ⟨hΛ'Y.1, subset_flatHull _ ⟨y, hyΛ', rfl⟩, fun z hz => ⟨Set.mem_univ z, ?_⟩⟩
          intro hzLY
          have hzx : z ≠ x := fun h => hxLY (h ▸ hzLY)
          exact Set.eq_empty_iff_forall_notMem.mp hΛ'disj ⟨z, Set.mem_univ z, hzx⟩
            ⟨hΛ'Y.2 ▸ hz, hLY.2 ▸ hzLY⟩
        have hEqY : flatHull (Subtype.val '' Λ' : Set X) = ΛY :=
          hProcl Set.univ LY ⟨isFlat_univ, hPlane⟩ hLY.1 (Set.subset_univ LY) y.1
            ⟨Set.mem_univ y.1, hyLY⟩ hΛ'par hΛYpar
        rw [← hΛ'Y.2, hEqY]
    have hA_span : ∀ L : Set A, IsLine L → ∀ y : A, y ∉ L → flatHull (insert y L) = Set.univ := by
      intro L hL y hyL
      apply Set.eq_univ_of_forall
      intro z
      by_cases hzL : z ∈ L
      · exact subset_flatHull _ (Set.mem_insert_of_mem y hzL)
      by_cases hzy : z = y
      · exact hzy.symm ▸ subset_flatHull (insert y L) (Set.mem_insert y L)
      obtain ⟨Λ, ⟨hΛline, hyΛ, hΛdisj⟩, hΛuniq⟩ := hA_uniq_par L hL y hyL
      by_cases hzΛ : z ∈ Λ
      · obtain ⟨p, hpL⟩ := hL.exists_ne y
        have h3yp : (2 : Cardinal.{u}) < #(line y p : Set A) := by
          rw [← hcardA, hA_line_card _ ⟨y, p, fun h => hyL (h ▸ hpL.1), rfl⟩]
          exact_mod_cast (by omega : 2 < l)
        obtain ⟨q, hqyp, hqy, hqp⟩ := exists_third_ne_of_two_lt_mk h3yp y p
        have hq_in : q ∈ flatHull (insert y L) :=
          isFlat_flatHull _ y (subset_flatHull _ (Set.mem_insert y L)) p
            (subset_flatHull _ (Set.mem_insert_of_mem y hpL.1)) hqyp
        have hqz : q ≠ z := by
          rintro rfl
          have hEq : line y p = Λ :=
            (line_eq_of_mem (pair_subset_line y p (Or.inl rfl)) hqyp hqy.symm).symm.trans
              (hΛline.line_eq hyΛ hzΛ hqy.symm)
          exact Set.eq_empty_iff_forall_notMem.mp hΛdisj p
            ⟨hEq ▸ pair_subset_line y p (Or.inr rfl), hpL.1⟩
        have hne_qz : (line z q ∩ L).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          obtain ⟨Λ', _, hΛ'uniq⟩ := hA_uniq_par L hL z hzL
          have hEq1 : Λ = Λ' := hΛ'uniq Λ ⟨hΛline, hzΛ, hΛdisj⟩
          have hEq2 : line z q = Λ' := hΛ'uniq (line z q)
            ⟨⟨z, q, hqz.symm, rfl⟩, pair_subset_line z q (Or.inl rfl), hemp⟩
          have hqΛ : q ∈ Λ := (hEq2.trans hEq1.symm) ▸ pair_subset_line z q (Or.inr rfl)
          have hEq3 : line y p = Λ :=
            (line_eq_of_mem (pair_subset_line y p (Or.inl rfl)) hqyp hqy.symm).symm.trans
              (hΛline.line_eq hyΛ hqΛ hqy.symm)
          exact Set.eq_empty_iff_forall_notMem.mp hΛdisj p
            ⟨hEq3 ▸ pair_subset_line y p (Or.inr rfl), hpL.1⟩
        obtain ⟨r, hrqz, hrL⟩ := hne_qz
        have hqr : q ≠ r := fun h => by
          rw [h] at hqyp
          have hEq : line y p = L :=
            (line_eq_of_mem (pair_subset_line y p (Or.inr rfl)) hqyp (h ▸ hqp.symm)).symm.trans
              (hL.line_eq hpL.1 hrL (h ▸ hqp.symm))
          exact hyL (hEq ▸ pair_subset_line y p (Or.inl rfl))
        exact isFlat_flatHull _ q hq_in r (subset_flatHull _ (Set.mem_insert_of_mem y hrL))
          (line_comm r q ▸ mem_line_left_of_mem' hrqz hqr.symm)
      · have hne_yz : (line y z ∩ L).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hEq : line y z = Λ := hΛuniq (line y z)
            ⟨⟨y, z, (Ne.symm hzy), rfl⟩, pair_subset_line y z (Or.inl rfl), hemp⟩
          exact hzΛ (hEq ▸ pair_subset_line y z (Or.inr rfl))
        obtain ⟨r, hryz, hrL⟩ := hne_yz
        have hyr : y ≠ r := fun h => hyL (h ▸ hrL)
        exact isFlat_flatHull _ y (subset_flatHull _ (Set.mem_insert y L)) r
          (subset_flatHull _ (Set.mem_insert_of_mem y hrL)) (mem_line_right_of_mem hryz hyr)
    have hA_card_gt2 : (2 : Cardinal.{u}) < #A := by
      obtain ⟨L, hL, hxL⟩ : ∃ L : Set X, IsLine L ∧ x ∉ L := by
        obtain ⟨L₁, _, hL₁, _, hxL₁, _, _, _, _⟩ := hClaim11
        obtain ⟨y, hyL₁, hyx⟩ := hL₁.exists_ne x
        obtain ⟨z, hzL₁⟩ : ∃ z : X, z ∉ L₁ := by
          by_contra h; push Not at h
          have : rank (Set.univ : Set X) = 2 := by
            rw [← Set.eq_univ_of_forall h]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL₁).2
          rw [hPlane] at this; exact absurd this (by norm_num)
        have hyz : y ≠ z := fun h => hzL₁ (h ▸ hyL₁)
        refine ⟨line y z, ⟨y, z, hyz, rfl⟩, fun hx' => hzL₁ ?_⟩
        exact hL₁.line_eq hxL₁ hyL₁ hyx.symm ▸
          (line_comm y x).subset (mem_line_right_of_mem hx' hyx)
      have hsub : L ⊆ A := fun p hp => ⟨Set.mem_univ p, fun h => hxL (h ▸ hp)⟩
      calc (2 : Cardinal.{u}) < (l : Cardinal.{u}) := by exact_mod_cast (by omega : 2 < l)
        _ = #L := by rw [← hClaim10 L hL hxL, hcard_eq_mk]
        _ ≤ #A := Cardinal.mk_le_mk_of_subset hsub
    have hPlayA : IsPlayfair A := by
      apply ((playfair_tfae hA_card_gt2).out 1 3).mpr
      intro L hL y hyL
      rw [hA_span L hL y hyL]
      obtain ⟨Λ, ⟨hΛline, hyΛ, hΛdisj⟩, hΛuniq⟩ := hA_uniq_par L hL y hyL
      refine ⟨Λ, ⟨hΛline, hyΛ, fun z hz => ⟨Set.mem_univ z, fun hzL =>
        Set.eq_empty_iff_forall_notMem.mp hΛdisj z ⟨hz, hzL⟩⟩⟩, ?_⟩
      rintro Λ' ⟨hΛ'line, hyΛ', hΛ'sub⟩
      exact hΛuniq Λ' ⟨hΛ'line, hyΛ', Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ =>
        (hΛ'sub hz1).2 hz2⟩
    obtain ⟨hAffA, h3regA, _⟩ := ((playfair_tfae hA_card_gt2).out 1 2).mp hPlayA
    have hArk3 : rank (Set.univ : Set A) = 3 := by
      obtain ⟨L₁, _, hL₁, _, hxL₁, _, _, _, _⟩ := hClaim11
      obtain ⟨y, hyL₁, hyx⟩ := hL₁.exists_ne x
      obtain ⟨z, hzL₁⟩ : ∃ z : X, z ∉ L₁ := by
        by_contra h; push Not at h
        have : rank (Set.univ : Set X) = 2 := by
          rw [← Set.eq_univ_of_forall h]; exact ((isLine_iff_isFlat_and_rank_eq_two _).mp hL₁).2
        rw [hPlane] at this; exact absurd this (by norm_num)
      have hzx : z ≠ x := fun h => hzL₁ (h ▸ hxL₁)
      have hyz : y ≠ z := fun h => hzL₁ (h ▸ hyL₁)
      let y' : A := ⟨y, Set.mem_univ y, hyx⟩
      let z' : A := ⟨z, Set.mem_univ z, hzx⟩
      have hLA : IsLine (line y' z') := ⟨y', z', fun h => hyz (congrArg Subtype.val h), rfl⟩
      obtain ⟨w, hwL₁, hwx, hwy⟩ : ∃ w ∈ L₁, w ≠ x ∧ w ≠ y := by
        have h3 : (2 : Cardinal.{u}) < #L₁ := by
          rw [← hcard_eq_mk]; exact_mod_cast (by omega : 2 < Nat.card L₁)
        exact exists_third_ne_of_two_lt_mk h3 x y
      have hw_not : (⟨w, Set.mem_univ w, hwx⟩ : A) ∉ line y' z' := by
        intro hw
        have hEq : line y w = L₁ := hL₁.line_eq hyL₁ hwL₁ hwy.symm
        exact hzL₁ (hEq ▸ mem_line_right_of_mem (X := X) hw hwy.symm)
      rw [← hA_span (line y' z') hLA ⟨w, Set.mem_univ w, hwx⟩ hw_not]
      exact (isPlane_flatHull_insert hLA hw_not).2
    have hRegA : IsRegular A :=
      isRegular_iff_isKRegular_rank_univ.mpr (hArk3 ▸ h3regA)
    have hNormA : IsNormalCompletion A := by
      refine ⟨⟨h3X, ?_⟩, fun P hP _ => ?_⟩
      · have hdiff : (Set.univ : Set X) \ A = {x} := by ext p; simp [A]
        rw [hdiff, flatHull_singleton]
        intro hEq
        obtain ⟨y, hyx⟩ := hL_ex.exists_ne x
        exact hyx.2 (hEq.symm.subset (Set.mem_univ y))
      · have hPeq : P = Set.univ :=
          h3rk P Set.univ hP.1 isFlat_univ (Set.subset_univ P) (hP.2.trans hPlane.symm)
            (by rw [hP.2]; simp) hP.2.le
        rw [hPeq, Set.preimage_univ]
        exact ⟨isFlat_univ, hArk3⟩
    exact (hasProjectiveCompletion_iff_exists_normalCompletion_affine hNotProj h3X h3rk).mpr
      ⟨A, h3A, hAffA, hRegA, hNormA⟩
  · -- Case II: every `x : X` has `(Lx x).card = l + 1`.
    push Not at hCase1
    have hall_deg : ∀ x : X, (Lx x).card = l + 1 := fun x =>
      (hClaim9 x).resolve_left (hCase1 x)
    -- Claim 8.4.14: for every short line `L` and `x ∉ L`,
    -- there is a disjoint short line through `x`.
    have hClaim14 : ∀ {L : Set X} {x : X}, IsLine L → Nat.card L = l → x ∉ L →
        ∃ L' : Set X, IsLine L' ∧ x ∈ L' ∧ Disjoint L' L ∧ Nat.card L' = l := by
      intro L x hL hLcard hxL
      have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hL (Set.subset_univ L)
        (Set.mem_univ x) hxL
      rw [← hLx_card_eq x, hall_deg x, ← hcard_eq_mk L, hLcard] at hmk
      have hpar1 : #(parallelLines Set.univ L x) = 1 := by
        have h1 : (1 : Cardinal.{u}) + (l : Cardinal.{u}) =
            #(parallelLines Set.univ L x) + (l : Cardinal.{u}) := by
          rw [← hmk, Nat.cast_add, Nat.cast_one, add_comm]
        exact (cardinal_add_right_cancel h1 (Or.inl natCast_lt_aleph0)).symm
      obtain ⟨L', hL'par⟩ : (parallelLines Set.univ L x).Nonempty :=
        Set.nonempty_coe_sort.mp (Cardinal.mk_ne_zero_iff.mp (hpar1 ▸ one_ne_zero))
      have hdisj : Disjoint L' L :=
        Set.disjoint_iff_inter_eq_empty.mpr (parallelLines.inter_eq_empty hL'par)
      have hEq := mk_eq_of_disjoint_of_rank_union_le_three hProcl hL'par.1 hL hdisj
        (hPlane ▸ rank_mono (Set.subset_univ _))
      rw [← hcard_eq_mk L', ← hcard_eq_mk L, hLcard] at hEq
      exact ⟨L', hL'par.1, hL'par.2.1, hdisj, by exact_mod_cast hEq⟩
    -- Claim 8.4.15: `Fintype.card X = l * l + l`.
    have hClaim15 : Fintype.card X = l * l + l := by
      obtain ⟨Λ, hΛ, hΛcard⟩ : ∃ Λ : Set X, IsLine Λ ∧ Nat.card Λ = l + 1 := by
        by_contra h; push Not at h
        apply h2bal; refine ⟨(l : Cardinal.{u}),
          isKBalancedWith_two_iff (l : Cardinal.{u}) |>.mpr ?_⟩
        intro L hL
        rw [← hcard_eq_mk L, (hClaim7 L hL).resolve_right (h L hL)]
      let f : X → Set X := fun y =>
        if hy : y ∈ Λ₀ then Λ₀ else (hClaim14 hΛ₀line rfl hy).choose
      have hf_spec : ∀ y : X, IsLine (f y) ∧ y ∈ f y ∧ (f y = Λ₀ ∨ Disjoint (f y) Λ₀) ∧
          Nat.card (f y) = l := by
        intro y
        by_cases hy : y ∈ Λ₀
        · simp only [f, dite_eq_left hy]; exact ⟨hΛ₀line, hy, Or.inl trivial, rfl⟩
        · simp only [f, dite_eq_right hy]
          obtain ⟨h1, h2, h3, h4⟩ := (hClaim14 hΛ₀line rfl hy).choose_spec
          exact ⟨h1, h2, Or.inr h3, h4⟩
      have hf_meet_Λ : ∀ y : X, (f y ∩ Λ).Nonempty := by
        intro y
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hyΛ : y ∉ Λ := fun h => Set.eq_empty_iff_forall_notMem.mp hemp y ⟨(hf_spec y).2.1, h⟩
        have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hΛ (Set.subset_univ Λ)
          (Set.mem_univ y) hyΛ
        rw [← hLx_card_eq y, hall_deg y, ← hcard_eq_mk Λ, hΛcard] at hmk
        have hpar0 : #(parallelLines Set.univ Λ y) = 0 := by
          have h1 : (0 : Cardinal.{u}) + ((l + 1 : ℕ) : Cardinal.{u}) =
              #(parallelLines Set.univ Λ y) + ((l + 1 : ℕ) : Cardinal.{u}) := by
            rw [zero_add]; exact hmk
          exact (cardinal_add_right_cancel h1 (Or.inl natCast_lt_aleph0)).symm
        have hmem : f y ∈ parallelLines Set.univ Λ y :=
          ⟨(hf_spec y).1, (hf_spec y).2.1, fun z hz =>
            ⟨Set.mem_univ z, fun hzΛ => Set.eq_empty_iff_forall_notMem.mp hemp z ⟨hz, hzΛ⟩⟩⟩
        exact Cardinal.mk_ne_zero_iff.mpr ⟨⟨_, hmem⟩⟩ hpar0
      have hf_eq : ∀ {y z : X}, z ∈ f y → f z = f y := by
        intro y z hz
        rcases (hf_spec y).2.2.1 with hEq | hdisj
        · have hzΛ₀ : z ∈ Λ₀ := hEq ▸ hz
          rw [hEq]; simp only [f, dite_eq_left hzΛ₀]
        · have hznot : z ∉ Λ₀ := Set.disjoint_left.mp hdisj hz
          have h1 : f z ∈ parallelLines Set.univ Λ₀ z := by
            refine ⟨(hf_spec z).1, (hf_spec z).2.1, fun w hw => ⟨Set.mem_univ w, ?_⟩⟩
            rcases (hf_spec z).2.2.1 with hEq | hdisj'
            · exact absurd (hEq ▸ (hf_spec z).2.1) hznot
            · exact Set.disjoint_left.mp hdisj' hw
          have h2 : f y ∈ parallelLines Set.univ Λ₀ z :=
            ⟨(hf_spec y).1, hz, fun w hw => ⟨Set.mem_univ w, Set.disjoint_left.mp hdisj hw⟩⟩
          exact hProcl Set.univ Λ₀ ⟨isFlat_univ, hPlane⟩ hΛ₀line (Set.subset_univ Λ₀) z
            ⟨Set.mem_univ z, hznot⟩ h1 h2
      have huniq_Λ : ∀ y : X, ∃! z : Λ, y ∈ f z.1 := by
        intro y
        obtain ⟨z, hzfy, hzΛ⟩ := hf_meet_Λ y
        have hfz : f z = f y := hf_eq hzfy
        refine ⟨⟨z, hzΛ⟩, hfz.symm.subset (hf_spec y).2.1, ?_⟩
        rintro ⟨z', hz'Λ⟩ hyz'
        apply Subtype.ext
        have hEq : f z' = f z := (hf_eq hyz').symm.trans hfz.symm
        by_contra hne
        have hLeq : f z = Λ :=
          (hf_spec z).1.eq_of_mem_two hΛ (hf_spec z).2.1 (hEq ▸ (hf_spec z').2.1) hzΛ hz'Λ
            (Ne.symm hne)
        have h1 := (hf_spec z).2.2.2
        rw [hLeq, hΛcard] at h1; omega
      let e : X ≃ Σ z : Λ, f z.1 :=
        { toFun := fun y => ⟨(huniq_Λ y).choose, ⟨y, (huniq_Λ y).choose_spec.1⟩⟩
          invFun := fun p => p.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨z, ⟨y, hy⟩⟩ => by
            have hz : (huniq_Λ y).choose = z := ((huniq_Λ y).choose_spec.2 z hy).symm
            subst hz; rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hconst : ∀ z : Λ, Fintype.card (f z.1) = l := fun z => by
        rw [← Nat.card_eq_fintype_card]; exact (hf_spec z.1).2.2.2
      rw [Finset.sum_congr rfl (fun z _ => hconst z), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, hΛcard, smul_eq_mul]
      ring
    -- Claim 8.4.16: every `x : X` lies on a unique short line.
    have hClaim16 : ∀ x : X, ∃! L : Set X, IsLine L ∧ x ∈ L ∧ Nat.card L = l := by
      intro x
      have hex : ∃ L : Set X, IsLine L ∧ x ∈ L ∧ Nat.card L = l := by
        by_cases hx : x ∈ Λ₀
        · exact ⟨Λ₀, hΛ₀line, hx, rfl⟩
        · obtain ⟨L', h1, h2, _, h4⟩ := hClaim14 hΛ₀line rfl hx
          exact ⟨L', h1, h2, h4⟩
      obtain ⟨L₁, hL₁, hxL₁, hL₁card⟩ := hex
      refine ⟨L₁, ⟨hL₁, hxL₁, hL₁card⟩, ?_⟩
      rintro L₂ ⟨hL₂, hxL₂, hL₂card⟩
      by_contra hne
      have h1 := card_univ_eq_one_add_sum_lines x (Lx x) (hLx_mem x)
      have hL₁mem : L₁ ∈ Lx x := (hLx_mem x L₁).mpr ⟨hL₁, hxL₁⟩
      have hL₂mem : L₂ ∈ (Lx x).erase L₁ :=
        Finset.mem_erase.mpr ⟨hne, (hLx_mem x L₂).mpr ⟨hL₂, hxL₂⟩⟩
      rw [← Finset.add_sum_erase _ _ hL₁mem, ← Finset.add_sum_erase _ _ hL₂mem] at h1
      have hsum_le : ∑ L ∈ ((Lx x).erase L₁).erase L₂, (Nat.card L - 1) ≤ (l - 1) * l := by
        calc ∑ L ∈ ((Lx x).erase L₁).erase L₂, (Nat.card L - 1)
            ≤ ∑ _L ∈ ((Lx x).erase L₁).erase L₂, l := by
              refine Finset.sum_le_sum fun L hL => ?_
              have hLline := ((hLx_mem x L).mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hL).2).2).1
              have := hClaim7 L hLline; omega
          _ = (l - 1) * l := by
              rw [Finset.sum_const, Finset.card_erase_of_mem hL₂mem,
                Finset.card_erase_of_mem hL₁mem, hall_deg x, smul_eq_mul]
              congr 1
      rw [hClaim15, hL₁card, hL₂card] at h1
      have : l * l + l ≤ 1 + (l - 1) + (l - 1) + (l - 1) * l := by omega
      have hmul : (l - 1) * l + l = l * l := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ l)
        nlinarith
      omega
    -- Claim 8.4.17: distinct lines `L, Λ` are disjoint iff both have length `l`.
    have hClaim17 : ∀ {L Λ : Set X}, IsLine L → IsLine Λ → L ≠ Λ →
        (Disjoint L Λ ↔ Nat.card L = l ∧ Nat.card Λ = l) := by
      intro L Λ hL hΛ hne
      constructor
      · intro hdisj
        have hshort : ∀ {A B : Set X}, IsLine A → IsLine B → Disjoint A B → Nat.card A = l := by
          intro A B hA hB hAB
          by_contra hAnot
          have hAcard : Nat.card A = l + 1 := (hClaim7 A hA).resolve_left hAnot
          obtain ⟨p, hpB, _⟩ := hB.exists_two_ne
          have hpA : p ∉ A := Set.disjoint_right.mp hAB hpB
          have hmk := mk_linesInThrough_plane ⟨isFlat_univ, hPlane⟩ hA (Set.subset_univ A)
            (Set.mem_univ p) hpA
          rw [← hLx_card_eq p, hall_deg p, ← hcard_eq_mk A, hAcard] at hmk
          have hpar0 : #(parallelLines Set.univ A p) = 0 := by
            have h1 : (0 : Cardinal.{u}) + ((l + 1 : ℕ) : Cardinal.{u}) =
                #(parallelLines Set.univ A p) + ((l + 1 : ℕ) : Cardinal.{u}) := by
              rw [zero_add]; exact hmk
            exact (cardinal_add_right_cancel h1 (Or.inl natCast_lt_aleph0)).symm
          have hmem : B ∈ parallelLines Set.univ A p :=
            ⟨hB, hpB, fun z hz => ⟨Set.mem_univ z, Set.disjoint_right.mp hAB hz⟩⟩
          exact Cardinal.mk_ne_zero_iff.mpr ⟨⟨_, hmem⟩⟩ hpar0
        exact ⟨hshort hL hΛ hdisj, hshort hΛ hL hdisj.symm⟩
      · rintro ⟨hLcard, hΛcard⟩
        rw [Set.disjoint_left]
        intro p hpL hpΛ
        obtain ⟨M, _, hMuniq⟩ := hClaim16 p
        exact hne ((hMuniq L ⟨hL, hpL, hLcard⟩).trans (hMuniq Λ ⟨hΛ, hpΛ, hΛcard⟩).symm)
    -- Therefore `X` is para-Playfair and vacuously bi-Bolyai, hence completely regular.
    have hPP : IsParaPlayfair X := by
      intro P L Λ hP hL hΛ _ _ hdisj p hp
      have hPeq : P = Set.univ :=
        h3rk P Set.univ hP.1 isFlat_univ (Set.subset_univ P) (hP.2.trans hPlane.symm)
          (by rw [hP.2]; simp) hP.2.le
      have hne : L ≠ Λ := by
        rintro rfl
        obtain ⟨z, hz, _⟩ := hL.exists_two_ne
        exact Set.disjoint_left.mp hdisj hz hz
      have hLcard : Nat.card L = l := ((hClaim17 hL hΛ hne).mp hdisj).1
      obtain ⟨L', hL', hpL', hdisj', _⟩ := hClaim14 hL hLcard hp.2
      have hmem : L' ∈ parallelLines P L p :=
        ⟨hL', hpL', fun z hz => ⟨hPeq ▸ Set.mem_univ z, Set.disjoint_left.mp hdisj' hz⟩⟩
      exact ⟨L', hmem, fun M hM => hProcl P L hP hL (Set.subset_univ L |> fun _ =>
        hPeq ▸ Set.subset_univ L) p hp hM hmem⟩
    have hBB : IsBiBolyai X := by
      intro L Λ hconc hBL hBΛ
      exfalso
      obtain ⟨L', hL', hdisjL, _⟩ := exists_disjoint_coplanar_of_isBolyaiLine hPlane.ge hBL
      obtain ⟨Λ', hΛ', hdisjΛ, _⟩ := exists_disjoint_coplanar_of_isBolyaiLine hPlane.ge hBΛ
      have hLne : L ≠ L' := by
        rintro rfl; obtain ⟨z, hz, _⟩ := hconc.1.exists_two_ne
        exact Set.eq_empty_iff_forall_notMem.mp hdisjL z ⟨hz, hz⟩
      have hΛne : Λ ≠ Λ' := by
        rintro rfl; obtain ⟨z, hz, _⟩ := hconc.2.1.exists_two_ne
        exact Set.eq_empty_iff_forall_notMem.mp hdisjΛ z ⟨hz, hz⟩
      have hLcard : Nat.card L = l :=
        ((hClaim17 hconc.1 hL' hLne).mp (Set.disjoint_iff_inter_eq_empty.mpr hdisjL)).1
      have hΛcard : Nat.card Λ = l :=
        ((hClaim17 hconc.2.1 hΛ' hΛne).mp (Set.disjoint_iff_inter_eq_empty.mpr hdisjΛ)).1
      obtain ⟨p, ⟨hpL, hpΛ⟩, _⟩ := hconc.2.2
      obtain ⟨M, _, hMuniq⟩ := hClaim16 p
      exact hconc.ne ((hMuniq L ⟨hconc.1, hpL, hLcard⟩).trans
        (hMuniq Λ ⟨hconc.2.1, hpΛ, hΛcard⟩).symm)
    exact hasProjectiveCompletion_of_isCompletelyRegular
      (isCompletelyRegular_iff.mpr ⟨hReg, hPP, hBB⟩) hNotProj

end FiniteProclus

end Liner
