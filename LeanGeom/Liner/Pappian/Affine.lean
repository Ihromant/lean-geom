import LeanGeom.Liner.Pappian.Hessenberg
import LeanGeom.Liner.Spread
import LeanGeom.Liner.Completion
import LeanGeom.Liner.ParallelProjections
import LeanGeom.Liner.Scalars
import LeanGeom.Liner.Desargues.Completion
import LeanGeom.Liner.Isomorphisms.ProjectiveAutomorphisms
import LeanGeom.Liner.Isomorphisms.FiniteClassification

/-!
# Characterizations of Pappian Affine Liners (Chapter 21, §21.3)

This file formalizes Section 21.3 of *Liner Geometry*:
* `isPappian_iff_hasAffinePappus_of_isAffine` (Thm 21.3.1)
* `isPappian_iff_isDesarguesian_and_scalar_comm` (Thm 21.3.2)
* `isPappian_iff_isDesarguesian_of_lineFinite_isAffine` (Thm 21.3.3)
* `pappian_playfair_parallel_axis` (Prop 21.3.4)
* `pappian_affine_parallel_axis` (Cor 21.3.5)
-/

universe u

namespace Liner

open Cardinal

section Helpers

variable {X : Type u} [Liner X]

/-- If `a, b, c ∈ L \ L'` and `a', b', c' ∈ L' \ L` are distinct points on two distinct lines
`L, L'`, then the cross-lines `line a b'` and `line a' b` are distinct. -/
private lemma cross_line_ne {L L' : Set X} (hL : IsLine L) {u v u' v' : X}
    (hu : u ∈ L \ L') (hv : v ∈ L \ L') (huv : u ≠ v)
    (hu' : u' ∈ L' \ L) (_hv' : v' ∈ L' \ L) :
    line u v' ≠ line u' v := by
  intro heq
  have hu_in : u ∈ line u' v := heq ▸ refl_left u v'
  have hLeq : line u' v = L := by
    rw [← hL.line_eq hu.1 hv.1 huv]
    exact (line_eq_of_mem hu_in (refl_right u' v) huv).symm
  exact hu'.2 (hLeq ▸ refl_left u' v)

/-- If `a, b, c ∈ L \ L'` and `a', b', c' ∈ L' \ L` are distinct on distinct lines `L, L'`,
then `line a b' ∩ line a' b` is a subsingleton. -/
private lemma cross_inter_subsingleton {L L' : Set X} (hL : IsLine L) {u v u' v' : X}
    (hu : u ∈ L \ L') (hv : v ∈ L \ L') (huv : u ≠ v)
    (hu' : u' ∈ L' \ L) (hv' : v' ∈ L' \ L) :
    (line u v' ∩ line u' v).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  exact cross_line_ne hL hu hv huv hu' hv'
    ((line_eq_of_mem hx.1 hy.1 hxy).symm.trans (line_eq_of_mem hx.2 hy.2 hxy))

/-- In a Desarguesian Playfair plane `P`, given a line `Λ` in `SpreadCompletion P`, there exists
an automorphism `Φ` of `SpreadCompletion P` mapping `Λ` onto the horizon `∂P`. -/
private lemma exists_aut_spreadCompletion_map_line_to_horizon
    (hPlay : IsPlayfair X) (hPlane : IsPlaneLiner X) (hDes : IsDesarguesian X)
    {x y : X} (hxy : x ≠ y) :
    have hAffSp : IsAffineSpace X := isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane
    have hCR : IsCompletelyRegular X :=
      isCompletelyRegular_of_isAffine_of_isRegular hAffSp.isAffine hAffSp.isRegular
    letI := spreadCompletionLiner hCR.1
    ∃ Φ : LinerEquiv (SpreadCompletion X) (SpreadCompletion X),
      Φ '' line (Sum.inl x : SpreadCompletion X) (Sum.inl y) =
        Set.range (Sum.inr : Boundary X → SpreadCompletion X) := by
  have hAffSp : IsAffineSpace X := isAffineSpace_of_isPlayfair_isPlaneLiner hPlay hPlane
  have hCR : IsCompletelyRegular X :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffSp.isAffine hAffSp.isRegular
  let := spreadCompletionLiner hCR.1
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : X → SpreadCompletion X)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCR ⟨x⟩ (Or.inl hAffSp.isLong_three)
  have hProj : IsProjective (SpreadCompletion X) := hPC.2.1
  have h3 : IsLong (SpreadCompletion X) 3 := hPC.1.1
  have hDesSC : IsDesarguesian (SpreadCompletion X) := isDesarguesian_spreadCompletion hDes hCR
  have hRk : rank (Set.univ : Set (SpreadCompletion X)) = 3 := by
    have hX_equiv : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
      { toFun := fun a => ⟨Sum.inl a, a, rfl⟩
        invFun := fun b => Classical.choose b.2
        left_inv := fun a => by
          dsimp only
          exact Sum.inl_injective (Classical.choose_spec (⟨a, rfl⟩ : ∃ c, Sum.inl c = Sum.inl a))
        right_inv := fun b => Subtype.ext (Classical.choose_spec b.2)
        map_L_iff := fun {_ _ _} => Iff.rfl }
    have h3range : IsLong (Set.range (Sum.inl : X → SpreadCompletion X)) 3 := by
      intro L hL
      have h1 : IsLine (hX_equiv.symm '' L) := (hX_equiv.symm.isLine_image_iff L).mpr hL
      have h2 := hAffSp.isLong_three _ h1
      rwa [Cardinal.mk_image_eq hX_equiv.symm.injective] at h2
    have hrk_eq := rank_eq_of_isProjectiveCompletion hPC h3range
    have hrk_range : rank (Set.univ : Set (Set.range (Sum.inl : X → SpreadCompletion X))) = 3 := by
      have := hX_equiv.rank_image Set.univ
      rw [Set.image_univ, hX_equiv.surjective.range_eq, hPlane] at this
      exact this
    rw [← hrk_eq, hrk_range]
  have hH_eq : Set.univ \ Set.range (Sum.inl : X → SpreadCompletion X) =
      Set.range (Sum.inr : Boundary X → SpreadCompletion X) := by
    ext p
    cases p with
    | inl a => simp
    | inr d => simp
  have hH_hyp : IsHyperplane (Set.range (Sum.inr : Boundary X → SpreadCompletion X)) Set.univ := by
    rw [← hH_eq]
    have hAff_range : IsAffine (Set.range (Sum.inl : X → SpreadCompletion X)) := by
      have hX_equiv : LinerEquiv X (Set.range (Sum.inl : X → SpreadCompletion X)) :=
        { toFun := fun a => ⟨Sum.inl a, a, rfl⟩
          invFun := fun b => Classical.choose b.2
          left_inv := fun a => Sum.inl_injective
            (Classical.choose_spec (⟨a, rfl⟩ : ∃ c, Sum.inl c = Sum.inl a))
          right_inv := fun b => Subtype.ext (Classical.choose_spec b.2)
          map_L_iff := fun {_ _ _} => Iff.rfl }
      exact (parallelity_invariance hX_equiv 0).2.2.1.mp hAffSp.isAffine
    exact ((isAffine_tfae_of_isProjectiveCompletion hPC).out 2 3).mp hAff_range
  have hΛ_line : IsLine (line (Sum.inl x : SpreadCompletion X) (Sum.inl y)) :=
    ⟨Sum.inl x, Sum.inl y, fun h => hxy (Sum.inl_injective h), rfl⟩
  have hΛ_hyp : IsHyperplane (line (Sum.inl x : SpreadCompletion X) (Sum.inl y)) Set.univ := by
    have hRk_inst := (isRanked_and_hasExchange_of_isProjective hProj).1
    have hEx := (isRanked_and_hasExchange_of_isProjective hProj).2
    rw [isHyperplane_iff_relRank_eq_one isFlat_univ (isFlat_line _ _) (Set.subset_univ _)
      (hRk_inst.isKRanked _)]
    have hadd := rank_eq_add_relRank
      (flatHull_mono (Set.subset_univ (line (Sum.inl x : SpreadCompletion X) (Sum.inl y))))
      (hasKExchange_of_hasExchange hEx _)
    have hline_rk : rank (line (Sum.inl x : SpreadCompletion X) (Sum.inl y)) = 2 :=
      ((isLine_iff_isFlat_and_rank_eq_two _).mp hΛ_line).2
    rw [hRk, hline_rk] at hadd
    have hadd' : (2 : Cardinal.{u}) + 1 =
        2 + relRank (line (Sum.inl x : SpreadCompletion X) (Sum.inl y)) Set.univ := by
      rw [← hadd]; norm_num
    exact (cardinal_add_left_cancel hadd' (Or.inl (by norm_num))).symm
  obtain ⟨Φ, _, hΦ⟩ := exists_aut_fix_flat_map_hyperplane h3 hProj (le_of_eq hRk.symm) hDesSC
    hΛ_hyp hH_hyp isFlat_empty (Set.empty_subset _) (Set.empty_subset _)
  exact ⟨Φ, hΦ⟩

end Helpers

section Section21_3

variable {X : Type u} [Liner X]

/-- **Theorem 21.3.1.** An affine liner `X` is Pappian if and only if it satisfies the Affine
Pappus Axiom. -/
theorem isPappian_iff_hasAffinePappus_of_isAffine (hAff : IsAffine X) :
    IsPappian X ↔ HasAffinePappus X := by
  constructor
  · exact hasAffinePappus_of_isPappian
  · intro hAP
    by_cases h4 : IsLong X 4
    · have ⟨hPlay, hReg⟩ := isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff
      have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_hasAffinePappus hAff hAP
      have h3rk : IsKRanked X 3 :=
        (isRanked_and_hasExchange_of_isProregular
          (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
      -- Helper for the core contradiction when o ∉ line t_ab t_bc
      have hcore : ∀ (L L' : Set X), Concurrent L L' →
          ∀ (a b c a' b' c' : X),
            a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
            a ≠ b → a ≠ c → b ≠ c →
            a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
            a' ≠ b' → a' ≠ c' → b' ≠ c' →
            ∀ (t_ab t_bc t_ac : X),
              t_ab ∈ line a b' ∩ line a' b →
              t_bc ∈ line b c' ∩ line b' c →
              t_ac ∈ line a c' ∩ line a' c →
              t_ab ≠ t_bc → t_ac ∉ line t_ab t_bc →
              (∀ o ∈ L ∩ L', o ∉ line t_ab t_bc) → False := by
        intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
          t_ab t_bc t_ac ht_ab ht_bc ht_ac htab_ne htac_not ho_not
        obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
        let P := flatHull (L ∪ L')
        have hP : IsPlane P := hconc.isPlane_flatHull_union
        have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
        have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
        have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
        have ht_abP : t_ab ∈ P := hsubP (hLP ha.1) (hL'P hb'.1) ht_ab.1
        have ht_bcP : t_bc ∈ P := hsubP (hLP hb.1) (hL'P hc'.1) ht_bc.1
        have ht_acP : t_ac ∈ P := hsubP (hLP ha.1) (hL'P hc'.1) ht_ac.1
        -- P is a Desarguesian Playfair plane
        have hP_play : IsPlayfair P := by
          have hP_aff : IsAffine P := by
            intro u v w p hp
            obtain ⟨r, hr, huniq⟩ := hAff u.1 v.1 w.1 p.1 hp
            have hrP : r ∈ P := hP.1 u.1 u.2 w.1 w.2 hr
            refine ⟨⟨r, hrP⟩, hr, fun s hs => ?_⟩
            have h1 := huniq s.1 hs
            constructor
            · intro h; subst h; ext z; simp only [Set.mem_empty_iff_false, iff_false]
              intro hz
              exact not_mem_of_inter_eq_empty (h1.mp rfl) hz.1 hz.2
            · intro hempty
              apply Subtype.ext
              apply h1.mpr
              ext z; simp only [Set.mem_empty_iff_false, iff_false]
              rintro ⟨hz1, hz2⟩
              have hzP : z ∈ P := hP.1 u.1 u.2 v.1 v.2 hz2
              exact not_mem_of_inter_eq_empty hempty (x := ⟨z, hzP⟩) hz1 hz2
          have hP_4 : IsLong P 4 := by
            rintro S ⟨u, v, huv, rfl⟩
            rw [mk_line_subliner_of_isFlat hP.1 u v]
            exact h4 _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
          exact (isPlayfair_and_isRegular_of_isLong_four_isAffine hP_4 hP_aff).1
        have hP_plane : IsPlaneLiner P := by
          have hEx := (isRanked_and_hasExchange_of_isProregular
            (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).2
          rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (hasKExchange_of_hasExchange hEx _)]
          exact hP.2
        have hP_des : IsDesarguesian P := by
          have hP_3 : IsLong P 3 := by
            rintro S ⟨u, v, huv, rfl⟩
            rw [mk_line_subliner_of_isFlat hP.1 u v]
            exact le_trans (by norm_num) (h4 _ ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩)
          exact (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
            (isProclus_of_isPlayfair hPlay)).mp hDes P hP hP_3
        -- None of o, a, b, c, a', b', c' lie on line t_ab t_bc
        have h_not_tab_tbc : ∀ p : X, p ∈ ({o, a, b, c, a', b', c'} : Set X) →
            p ∉ line t_ab t_bc := by
          intro p hp hp_on
          have hnot_on_both : ∀ {u v u' v' : X}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
              u' ∈ L' \ L → v' ∈ L' \ L → u' ≠ v' → ∀ {t : X}, t ∈ line u v' ∩ line u' v →
              u ≠ t ∧ v ≠ t ∧ u' ≠ t ∧ v' ≠ t := by
            intro u v u' v' hu hv huv hu' hv' hu'v' t ht
            refine ⟨?_, ?_, ?_, ?_⟩
            · rintro rfl
              have hLeq : line u' v = L := by
                rw [← hconc.1.line_eq hu.1 hv.1 huv]
                exact (line_eq_of_mem ht.2 (refl_right u' v) huv).symm
              exact hu'.2 (hLeq ▸ refl_left u' v)
            · rintro rfl
              have hLeq : line u v' = L := by
                rw [← hconc.1.line_eq hu.1 hv.1 huv]
                exact (line_eq_of_mem (refl_left u v') ht.1 huv).symm
              exact hv'.2 (hLeq ▸ refl_right u v')
            · rintro rfl
              have hL'eq : line u v' = L' := by
                rw [← hconc.2.1.line_eq hu'.1 hv'.1 hu'v']
                exact (line_eq_of_mem ht.1 (refl_right u v') hu'v').symm
              exact hu.2 (hL'eq ▸ refl_left u v')
            · rintro rfl
              have hL'eq : line u' v = L' := by
                rw [← hconc.2.1.line_eq hu'.1 hv'.1 hu'v']
                exact (line_eq_of_mem (refl_left u' v) ht.2 hu'v').symm
              exact hv.2 (hL'eq ▸ refl_right u' v)
          -- Actually, if p ∈ {a, b, c, a', b', c'} ∩ line t_ab t_bc, wait:
          -- could a ∈ line t_ab t_bc?
          -- Look at the book: "It is easy to see that {a, b, c, a', b', c'} ∩ Λ = ∅"
          --Wait: why can't a ∈ line t_ab t_bc?
          -- If a ∈ line t_ab t_bc, then since t_ab ∈ line a b' and a ≠ t_ab,
          -- line t_ab t_bc = line a b', so t_bc ∈ line a b'.
          -- Wait: could t_bc ∈ line a b'?!
          -- YES if t_bc ∈ line a b' ∩ line b c' ∩ line b' c! Wait:
          -- If t_bc ∈ line a b' and t_bc ∈ line b' c, since line a b' ≠ line b' c (as a ≠ c),
          -- their intersection is {b'}, so t_bc = b', impossible since b' ∉ line b c'!
          have hne_ab := hnot_on_both ha hb hab ha' hb' ha'b' ht_ab
          have hne_bc := hnot_on_both hb hc hbc hb' hc' hb'c' ht_bc
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ho_not p ⟨hoL, hoL'⟩ hp_on
          · -- a ∈ line t_ab t_bc =>
            -- line t_ab t_bc = line a b' => t_bc ∈ line a b' ∩ line b' c = {b'}
            have h1 : line t_ab t_bc = line p b' := by
              rw [← line_eq_of_mem (refl_left p b') ht_ab.1 hne_ab.1]
              exact (line_eq_of_mem hp_on (refl_left t_ab t_bc) hne_ab.1).symm
            have htbc_ab' : t_bc ∈ line p b' := h1 ▸ refl_right t_ab t_bc
            have h2 : line p b' = line b' c := by
              rw [← line_eq_of_mem htbc_ab' (refl_right p b') hne_bc.2.2.1.symm]
              exact line_eq_of_mem ht_bc.2 (refl_left b' c) hne_bc.2.2.1.symm
            exact cross_line_ne hconc.1 ha hc hac hb' hb' (by rw [h2])
          · -- b ∈ line t_ab t_bc =>
            -- line t_ab t_bc = line a' b => t_bc ∈ line a' b ∩ line b c' = {b}
            have h1 : line t_ab t_bc = line a' p := by
              rw [← line_eq_of_mem ht_ab.2 (refl_right a' p) hne_ab.2.1.symm]
              exact (line_eq_of_mem (refl_left t_ab t_bc) hp_on hne_ab.2.1.symm).symm
            have htbc_a'b : t_bc ∈ line a' p := h1 ▸ refl_right t_ab t_bc
            have h2 : line a' p = line p c' := by
              rw [← line_eq_of_mem (refl_right a' p) htbc_a'b hne_bc.1]
              exact line_eq_of_mem (refl_left p c') ht_bc.1 hne_bc.1
            have hc'_in : c' ∈ line a' p := h2 ▸ refl_right p c'
            have hL'eq : line a' p = L' := by
              rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']
              exact (line_eq_of_mem (refl_left a' p) hc'_in ha'c').symm
            exact hb.2 (hL'eq ▸ refl_right a' p)
          · -- c ∈ line t_ab t_bc =>
            -- line t_ab t_bc = line b' c => t_ab ∈ line b' c ∩ line a b' = {b'}
            have h1 : line t_ab t_bc = line b' p := by
              rw [← line_eq_of_mem ht_bc.2 (refl_right b' p) hne_bc.2.1.symm]
              exact (line_eq_of_mem (refl_right t_ab t_bc) hp_on hne_bc.2.1.symm).symm
            have htab_b'c : t_ab ∈ line b' p := h1 ▸ refl_left t_ab t_bc
            have h2 : line a b' = line b' p := by
              rw [← line_eq_of_mem ht_ab.1 (refl_right a b') hne_ab.2.2.2.symm]
              exact line_eq_of_mem htab_b'c (refl_left b' p) hne_ab.2.2.2.symm
            exact cross_line_ne hconc.1 ha hc hac hb' hb' (by rw [h2])
          · -- a' ∈ line t_ab t_bc =>
            -- line t_ab t_bc = line a' b => t_bc ∈ line a' b ∩ line b c' = {b}
            have h1 : line t_ab t_bc = line p b := by
              rw [← line_eq_of_mem (refl_left p b) ht_ab.2 hne_ab.2.2.1]
              exact (line_eq_of_mem hp_on (refl_left t_ab t_bc) hne_ab.2.2.1).symm
            have htbc_a'b : t_bc ∈ line p b := h1 ▸ refl_right t_ab t_bc
            have h2 : line p b = line b c' := by
              rw [← line_eq_of_mem (refl_right p b) htbc_a'b hne_bc.1]
              exact line_eq_of_mem (refl_left b c') ht_bc.1 hne_bc.1
            have hc'_in : c' ∈ line p b := h2 ▸ refl_right b c'
            have hL'eq : line p b = L' := by
              rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']
              exact (line_eq_of_mem (refl_left p b) hc'_in ha'c').symm
            exact hb.2 (hL'eq ▸ refl_right p b)
          · -- b' ∈ line t_ab t_bc =>
            -- line t_ab t_bc = line a b' => t_bc ∈ line a b' ∩ line b' c = {b'}
            have h1 : line t_ab t_bc = line a p := by
              rw [← line_eq_of_mem ht_ab.1 (refl_right a p) hne_ab.2.2.2.symm]
              exact (line_eq_of_mem (refl_left t_ab t_bc) hp_on hne_ab.2.2.2.symm).symm
            have htbc_ab' : t_bc ∈ line a p := h1 ▸ refl_right t_ab t_bc
            have h2 : line a p = line p c := by
              rw [← line_eq_of_mem htbc_ab' (refl_right a p) hne_bc.2.2.1.symm]
              exact line_eq_of_mem ht_bc.2 (refl_left p c) hne_bc.2.2.1.symm
            exact cross_line_ne hconc.1 ha hc hac hb' hb' (by rw [h2])
          · -- c' ∈ line t_ab t_bc =>
            -- line t_ab t_bc = line b c' => t_ab ∈ line b c' ∩ line a' b = {b}
            have h1 : line t_ab t_bc = line b p := by
              rw [← line_eq_of_mem ht_bc.1 (refl_right b p) hne_bc.2.2.2.symm]
              exact (line_eq_of_mem (refl_right t_ab t_bc) hp_on hne_bc.2.2.2.symm).symm
            have htab_bc' : t_ab ∈ line b p := h1 ▸ refl_left t_ab t_bc
            have h2 : line a' b = line b p := by
              rw [← line_eq_of_mem ht_ab.2 (refl_right a' b) hne_ab.2.1.symm]
              exact line_eq_of_mem htab_bc' (refl_left b p) hne_ab.2.1.symm
            have hc'_in : p ∈ line a' b := h2 ▸ refl_right b p
            have hL'eq : line a' b = L' := by
              rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']
              exact (line_eq_of_mem (refl_left a' b) hc'_in ha'c').symm
            exact hb.2 (hL'eq ▸ refl_right a' b)
        -- Use SpreadCompletion P and Cor 18.4.3 to send line t_ab t_bc to the horizon ∂P
        have hAffSpP : IsAffineSpace P := isAffineSpace_of_isPlayfair_isPlaneLiner hP_play hP_plane
        have hCRP : IsCompletelyRegular P :=
          isCompletelyRegular_of_isAffine_of_isRegular hAffSpP.isAffine hAffSpP.isRegular
        let := spreadCompletionLiner hCRP.1
        obtain ⟨Φ, hΦ_hor⟩ := exists_aut_spreadCompletion_map_line_to_horizon hP_play hP_plane
          hP_des (x := ⟨t_ab, ht_abP⟩) (y := ⟨t_bc, ht_bcP⟩)
          (fun h => htab_ne (congrArg Subtype.val h))
        -- Helper: any p ∈ P with p ∉ line t_ab t_bc maps under Φ to Sum.inl (p_Φ)
        have hmap_inl : ∀ p : P, p.1 ∉ line t_ab t_bc → ∃ q : P, Φ (Sum.inl p) = Sum.inl q := by
          intro p hp
          cases hq : Φ (Sum.inl p) with
          | inl q => exact ⟨q, rfl⟩
          | inr d =>
            exfalso
            have hmem : Φ (Sum.inl p) ∈ Set.range (Sum.inr : Boundary P → SpreadCompletion P) :=
              hq ▸ ⟨d, rfl⟩
            rw [← hΦ_hor] at hmem
            obtain ⟨z, hz, hzp⟩ := hmem
            have hz_eq : z = Sum.inl p := Φ.injective hzp
            subst hz_eq
            exact hp hz
        obtain ⟨o_A, ho_A⟩ := hmap_inl ⟨o, hLP hoL⟩ (h_not_tab_tbc o (by simp))
        obtain ⟨a_A, ha_A⟩ := hmap_inl ⟨a, hLP ha.1⟩ (h_not_tab_tbc a (by simp))
        obtain ⟨b_A, hb_A⟩ := hmap_inl ⟨b, hLP hb.1⟩ (h_not_tab_tbc b (by simp))
        obtain ⟨c_A, hc_A⟩ := hmap_inl ⟨c, hLP hc.1⟩ (h_not_tab_tbc c (by simp))
        obtain ⟨a'_A, ha'_A⟩ := hmap_inl ⟨a', hL'P ha'.1⟩ (h_not_tab_tbc a' (by simp))
        obtain ⟨b'_A, hb'_A⟩ := hmap_inl ⟨b', hL'P hb'.1⟩ (h_not_tab_tbc b' (by simp))
        obtain ⟨c'_A, hc'_A⟩ := hmap_inl ⟨c', hL'P hc'.1⟩ (h_not_tab_tbc c' (by simp))
        obtain ⟨tac_A, htac_A⟩ := hmap_inl ⟨t_ac, ht_acP⟩ htac_not
        -- Distinctness of mapped points
        have hinj : ∀ {p₁ p₂ q₁ q₂ : P}, Φ (Sum.inl p₁) = Sum.inl q₁ →
            Φ (Sum.inl p₂) = Sum.inl q₂ → p₁.1 ≠ p₂.1 → q₁.1 ≠ q₂.1 := by
          intro p₁ p₂ q₁ q₂ h1 h2 hne heq
          have hq : q₁ = q₂ := Subtype.ext heq
          subst hq
          have hp : p₁ = p₂ := Sum.inl_injective (Φ.injective (h1.trans h2.symm))
          exact hne (congrArg Subtype.val hp)
        have hcol_map : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : P}, Φ (Sum.inl p₁) = Sum.inl q₁ →
            Φ (Sum.inl p₂) = Sum.inl q₂ → Φ (Sum.inl p₃) = Sum.inl q₃ →
            (p₂.1 ∈ line p₁.1 p₃.1 ↔ q₂.1 ∈ line q₁.1 q₃.1) := by
          intro p₁ p₂ p₃ q₁ q₂ q₃ h1 h2 h3
          have h := Φ.map_L_iff (x := Sum.inl p₁) (y := Sum.inl p₂) (z := Sum.inl p₃)
          rw [h1, h2, h3] at h
          exact h.symm
        -- Disjointness of line a_A b'_A and line a'_A b_A
        have hdisj_ab : line a_A.1 b'_A.1 ∩ line a'_A.1 b_A.1 = ∅ := by
          ext w; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨hw1, hw2⟩
          have hwP : w ∈ P := hP.1 a_A.1 a_A.2 b'_A.1 b'_A.2 hw1
          have hw1' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
              line (Φ (Sum.inl ⟨a, hLP ha.1⟩)) (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) := by
            rw [ha_A, hb'_A]; exact hw1
          have hw2' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
              line (Φ (Sum.inl ⟨a', hL'P ha'.1⟩)) (Φ (Sum.inl ⟨b, hLP hb.1⟩)) := by
            rw [ha'_A, hb_A]; exact hw2
          have htab1 : Φ (Sum.inl ⟨t_ab, ht_abP⟩) ∈
              line (Φ (Sum.inl ⟨a, hLP ha.1⟩)) (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) :=
            Φ.mem_line_iff.mpr ht_ab.1
          have htab2 : Φ (Sum.inl ⟨t_ab, ht_abP⟩) ∈
              line (Φ (Sum.inl ⟨a', hL'P ha'.1⟩)) (Φ (Sum.inl ⟨b, hLP hb.1⟩)) :=
            Φ.mem_line_iff.mpr ht_ab.2
          have hne_w : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ≠ Φ (Sum.inl ⟨t_ab, ht_abP⟩) := by
            intro heq
            have hmem : Φ (Sum.inl ⟨t_ab, ht_abP⟩) ∈
                Set.range (Sum.inr : Boundary P → SpreadCompletion P) := by
              rw [← hΦ_hor]
              exact ⟨Sum.inl ⟨t_ab, ht_abP⟩, refl_left _ _, rfl⟩
            rw [← heq] at hmem
            obtain ⟨d, hd⟩ := hmem
            exact nomatch hd
          have hline_eq : line (Φ (Sum.inl ⟨a, hLP ha.1⟩)) (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) =
              line (Φ (Sum.inl ⟨a', hL'P ha'.1⟩)) (Φ (Sum.inl ⟨b, hLP hb.1⟩)) := by
            rw [← line_eq_of_mem hw1' htab1 hne_w, line_eq_of_mem hw2' htab2 hne_w]
          have hpre : line (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) (Sum.inl ⟨b', hL'P hb'.1⟩) =
              line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨b, hLP hb.1⟩) := by
            apply Set.image_injective.mpr Φ.injective
            rw [Φ.image_line, Φ.image_line, hline_eq]
          have ha_in : (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) ∈
              line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨b, hLP hb.1⟩) :=
            hpre ▸ refl_left _ _
          have ha_in' : a ∈ line a' b := ha_in
          have hLeq : line a' b = L := by
            rw [← hconc.1.line_eq ha.1 hb.1 hab]
            exact (line_eq_of_mem ha_in' (refl_right a' b) hab).symm
          exact ha'.2 (hLeq ▸ refl_left a' b)
        have hdisj_bc : line b_A.1 c'_A.1 ∩ line b'_A.1 c_A.1 = ∅ := by
          ext w; simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨hw1, hw2⟩
          have hwP : w ∈ P := hP.1 b_A.1 b_A.2 c'_A.1 c'_A.2 hw1
          have hw1' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
              line (Φ (Sum.inl ⟨b, hLP hb.1⟩)) (Φ (Sum.inl ⟨c', hL'P hc'.1⟩)) := by
            rw [hb_A, hc'_A]; exact hw1
          have hw2' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
              line (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) (Φ (Sum.inl ⟨c, hLP hc.1⟩)) := by
            rw [hb'_A, hc_A]; exact hw2
          have htbc1 : Φ (Sum.inl ⟨t_bc, ht_bcP⟩) ∈
              line (Φ (Sum.inl ⟨b, hLP hb.1⟩)) (Φ (Sum.inl ⟨c', hL'P hc'.1⟩)) :=
            Φ.mem_line_iff.mpr ht_bc.1
          have htbc2 : Φ (Sum.inl ⟨t_bc, ht_bcP⟩) ∈
              line (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) (Φ (Sum.inl ⟨c, hLP hc.1⟩)) :=
            Φ.mem_line_iff.mpr ht_bc.2
          have hne_w : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ≠ Φ (Sum.inl ⟨t_bc, ht_bcP⟩) := by
            intro heq
            have hmem : Φ (Sum.inl ⟨t_bc, ht_bcP⟩) ∈
                Set.range (Sum.inr : Boundary P → SpreadCompletion P) := by
              rw [← hΦ_hor]
              exact ⟨Sum.inl ⟨t_bc, ht_bcP⟩, refl_right _ _, rfl⟩
            rw [← heq] at hmem
            obtain ⟨d, hd⟩ := hmem
            exact nomatch hd
          have hline_eq : line (Φ (Sum.inl ⟨b, hLP hb.1⟩)) (Φ (Sum.inl ⟨c', hL'P hc'.1⟩)) =
              line (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) (Φ (Sum.inl ⟨c, hLP hc.1⟩)) := by
            rw [← line_eq_of_mem hw1' htbc1 hne_w, line_eq_of_mem hw2' htbc2 hne_w]
          have hpre : line (Sum.inl ⟨b, hLP hb.1⟩ : SpreadCompletion P) (Sum.inl ⟨c', hL'P hc'.1⟩) =
              line (Sum.inl ⟨b', hL'P hb'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := by
            apply Set.image_injective.mpr Φ.injective
            rw [Φ.image_line, Φ.image_line, hline_eq]
          have hb_in' : (Sum.inl ⟨b, hLP hb.1⟩ : SpreadCompletion P) ∈
              line (Sum.inl ⟨b', hL'P hb'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) :=
            hpre ▸ refl_left _ _
          have hb_in : b ∈ line b' c := hb_in'
          have hLeq : line b' c = L := by
            rw [← hconc.1.line_eq hb.1 hc.1 hbc]
            exact (line_eq_of_mem hb_in (refl_right b' c) hbc).symm
          exact hb'.2 (hLeq ▸ refl_left b' c)
        -- Apply Affine Pappus Axiom in X to line a_A b_A and line a'_A b'_A
        have hab_A : a_A.1 ≠ b_A.1 := hinj ha_A hb_A hab
        have hac_A : a_A.1 ≠ c_A.1 := hinj ha_A hc_A hac
        have hbc_A : b_A.1 ≠ c_A.1 := hinj hb_A hc_A hbc
        have ha'b'_A : a'_A.1 ≠ b'_A.1 := hinj ha'_A hb'_A ha'b'
        have ha'c'_A : a'_A.1 ≠ c'_A.1 := hinj ha'_A hc'_A ha'c'
        have hb'c'_A : b'_A.1 ≠ c'_A.1 := hinj hb'_A hc'_A hb'c'
        have hL_eq : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
        have hL'_eq : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
        have hconc_A : Concurrent (line a_A.1 b_A.1) (line a'_A.1 b'_A.1) := by
          refine Concurrent.of_inter_nonempty_ne ⟨a_A.1, b_A.1, hab_A, rfl⟩
            ⟨a'_A.1, b'_A.1, ha'b'_A, rfl⟩ ?_ ⟨o_A.1, ?_, ?_⟩
          · intro heq
            have ha_in : a_A.1 ∈ line a'_A.1 b'_A.1 := heq ▸ refl_left a_A.1 b_A.1
            exact ha.2 (hL'_eq ▸ (hcol_map ha'_A ha_A hb'_A).mpr ha_in)
          · exact (hcol_map ha_A ho_A hb_A).mp (hL_eq ▸ hoL)
          · exact (hcol_map ha'_A ho_A hb'_A).mp (hL'_eq ▸ hoL')
        have hdisj_ac : line a_A.1 c'_A.1 ∩ line a'_A.1 c_A.1 = ∅ :=
          hAP (line a_A.1 b_A.1) (line a'_A.1 b'_A.1) hconc_A
            a_A.1 b_A.1 c_A.1 a'_A.1 b'_A.1 c'_A.1
            ⟨refl_left _ _, fun h => ha.2 (hL'_eq ▸ (hcol_map ha'_A ha_A hb'_A).mpr h)⟩
            ⟨refl_right _ _, fun h => hb.2 (hL'_eq ▸ (hcol_map ha'_A hb_A hb'_A).mpr h)⟩
            ⟨(hcol_map ha_A hc_A hb_A).mp (hL_eq ▸ hc.1),
              fun h => hc.2 (hL'_eq ▸ (hcol_map ha'_A hc_A hb'_A).mpr h)⟩
            hab_A hac_A hbc_A
            ⟨refl_left _ _, fun h => ha'.2 (hL_eq ▸ (hcol_map ha_A ha'_A hb_A).mpr h)⟩
            ⟨refl_right _ _, fun h => hb'.2 (hL_eq ▸ (hcol_map ha_A hb'_A hb_A).mpr h)⟩
            ⟨(hcol_map ha'_A hc'_A hb'_A).mp (hL'_eq ▸ hc'.1),
              fun h => hc'.2 (hL_eq ▸ (hcol_map ha_A hc'_A hb_A).mpr h)⟩
            ha'b'_A ha'c'_A hb'c'_A hdisj_ab hdisj_bc
        -- Contradiction: tac_A ∈ line a_A c'_A ∩ line a'_A c_A
        have htac1 : tac_A.1 ∈ line a_A.1 c'_A.1 := (hcol_map ha_A htac_A hc'_A).mp ht_ac.1
        have htac2 : tac_A.1 ∈ line a'_A.1 c_A.1 := (hcol_map ha'_A htac_A hc_A).mp ht_ac.2
        exact not_mem_of_inter_eq_empty hdisj_ac htac1 htac2
      -- Main proof of IsPappian X
      intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      let Tab := line a b' ∩ line a' b
      let Tac := line a c' ∩ line a' c
      let Tbc := line b c' ∩ line b' c
      let T := Tab ∪ Tac ∪ Tbc
      dsimp only
      by_contra hnot
      push Not at hnot
      -- Check which of Tab, Tac, Tbc are nonempty
      have hsub_ab : Tab.Subsingleton := cross_inter_subsingleton hconc.1 ha hb hab ha' hb'
      have hsub_ac : Tac.Subsingleton := cross_inter_subsingleton hconc.1 ha hc hac ha' hc'
      have hsub_bc : Tbc.Subsingleton := cross_inter_subsingleton hconc.1 hb hc hbc hb' hc'
      -- Helper: if two are empty, the third is empty by hAP
      by_cases h1 : Tab.Nonempty
      · obtain ⟨t_ab, ht_ab⟩ := h1
        have hTab_eq : Tab = {t_ab} := Set.Subsingleton.eq_singleton_of_mem hsub_ab ht_ab
        by_cases h2 : Tac.Nonempty
        · obtain ⟨t_ac, ht_ac⟩ := h2
          have hTac_eq : Tac = {t_ac} := Set.Subsingleton.eq_singleton_of_mem hsub_ac ht_ac
          have hne_12 : t_ab ≠ t_ac := by
            rintro rfl
            have h1' : line a b' = line a c' := by
              have hne : a ≠ t_ab := by
                rintro rfl
                have hLeq : line a' b = L := by
                  rw [← hconc.1.line_eq ha.1 hb.1 hab]
                  exact (line_eq_of_mem ht_ab.2 (refl_right a' b) hab).symm
                exact ha'.2 (hLeq ▸ refl_left a' b)
              rw [← line_eq_of_mem (refl_left a b') ht_ab.1 hne,
                line_eq_of_mem (refl_left a c') ht_ac.1 hne]
            have hL'eq : line a b' = L' := by
              rw [← hconc.2.1.line_eq hb'.1 hc'.1 hb'c']
              exact (line_eq_of_mem (refl_right a b') (h1' ▸ refl_right a c') hb'c').symm
            exact ha.2 (hL'eq ▸ refl_left a b')
          by_cases h3 : Tbc.Nonempty
          · obtain ⟨t_bc, ht_bc⟩ := h3
            have hTbc_eq : Tbc = {t_bc} := Set.Subsingleton.eq_singleton_of_mem hsub_bc ht_bc
            have hne_13 : t_ab ≠ t_bc := by
              rintro rfl
              have hne : b ≠ t_ab := by
                rintro rfl
                have hLeq : line a b' = L := by
                  rw [← hconc.1.line_eq ha.1 hb.1 hab]
                  exact (line_eq_of_mem (refl_left a b') ht_ab.1 hab).symm
                exact hb'.2 (hLeq ▸ refl_right a b')
              have h1' : line a' b = line b c' := by
                rw [← line_eq_of_mem (refl_right a' b) ht_ab.2 hne,
                  line_eq_of_mem (refl_left b c') ht_bc.1 hne]
              have hL'eq : line a' b = L' := by
                rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']
                exact (line_eq_of_mem (refl_left a' b) (h1' ▸ refl_right b c') ha'c').symm
              exact hb.2 (hL'eq ▸ refl_right a' b)
            have hne_23 : t_ac ≠ t_bc := by
              rintro rfl
              have hne : c' ≠ t_ac := by
                rintro rfl
                have hL'eq : line b' c = L' := by
                  rw [← hconc.2.1.line_eq hb'.1 hc'.1 hb'c']
                  exact (line_eq_of_mem (refl_left b' c) ht_bc.2 hb'c').symm
                exact hc.2 (hL'eq ▸ refl_right b' c)
              have h1' : line a c' = line b c' := by
                rw [← line_eq_of_mem (refl_right a c') ht_ac.1 hne,
                  line_eq_of_mem (refl_right b c') ht_bc.1 hne]
              have hLeq : line a c' = L := by
                rw [← hconc.1.line_eq ha.1 hb.1 hab]
                exact (line_eq_of_mem (refl_left a c') (h1' ▸ refl_left b c') hab).symm
              exact hc'.2 (hLeq ▸ refl_right a c')
            have hT_eq : T = {t_ab, t_ac, t_bc} := by
              change Tab ∪ Tac ∪ Tbc = _
              rw [hTab_eq, hTac_eq, hTbc_eq]; ext w
              simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
            have hnot_col : t_ac ∉ line t_ab t_bc := by
              intro hcol
              apply hnot.2
              change rank T = 2
              rw [hT_eq]
              have hsub : ({t_ab, t_ac, t_bc} : Set X) ⊆ line t_ab t_bc := by
                rintro w (rfl | rfl | rfl)
                · exact refl_left w t_bc
                · exact hcol
                · exact refl_right t_ab w
              have hle : rank ({t_ab, t_ac, t_bc} : Set X) ≤ 2 := by
                calc rank ({t_ab, t_ac, t_bc} : Set X) ≤ rank (line t_ab t_bc) := rank_mono hsub
                  _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨t_ab, t_bc, hne_13, rfl⟩).2
              have hge : (2 : Cardinal.{u}) ≤ rank ({t_ab, t_ac, t_bc} : Set X) := by
                have hpair : ({t_ab, t_bc} : Set X) ⊆ {t_ab, t_ac, t_bc} := by
                  rintro w (rfl | rfl) <;> simp
                have hr2 : rank ({t_ab, t_bc} : Set X) = 2 := by
                  rw [← rank_flatHull, flatHull_pair]
                  exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨t_ab, t_bc, hne_13, rfl⟩).2
                rw [← hr2]; exact rank_mono hpair
              exact le_antisymm hle hge
            -- Choose a pair among {t_ab, t_bc, t_ac} whose line does not contain o
            obtain ⟨o, ⟨hoL, hoL'⟩, ho_uniq⟩ := hconc.2.2
            by_cases ho1 : o ∉ line t_ab t_bc
            · exact hcore L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc'
                ha'b' ha'c' hb'c' t_ab t_bc t_ac ht_ab ht_bc ht_ac hne_13 hnot_col
                (fun o' ho' => (ho_uniq o' ho').symm ▸ ho1)
            · push Not at ho1
              have ho2 : o ∉ line t_ab t_ac := by
                intro ho2
                by_cases hot : o = t_ab
                · -- If o = t_ab, then o ∈ line a b', impossible since L ≠ L'
                  have hLeq : line a b' = L := by
                    rw [← hconc.1.line_eq hoL ha.1 (fun h => ha.2 (h ▸ hoL'))]
                    exact (line_eq_of_mem (hot ▸ ht_ab.1) (refl_left a b')
                      (fun h => ha.2 (h ▸ hoL'))).symm
                  exact hb'.2 (hLeq ▸ refl_right a b')
                · have hline : line t_ab t_bc = line t_ab t_ac := by
                    rw [← line_eq_of_mem (refl_left t_ab t_bc) ho1 (Ne.symm hot),
                      line_eq_of_mem (refl_left t_ab t_ac) ho2 (Ne.symm hot)]
                  exact hnot_col (hline ▸ refl_right t_ab t_ac)
              have htbc_not : t_bc ∉ line t_ab t_ac := fun h =>
                hnot_col (mem_line_right_of_mem h hne_13)
              exact hcore L L' hconc b a c b' a' c' hb ha hc hab.symm hbc hac
                hb' ha' hc' ha'b'.symm hb'c' ha'c' t_ab t_ac t_bc
                ⟨line_comm a' b ▸ ht_ab.2, line_comm a b' ▸ ht_ab.1⟩ ht_ac ht_bc hne_12 htbc_not
                (fun o' ho' => (ho_uniq o' ho').symm ▸ ho2)
          · -- Tab = {t_ab}, Tac = {t_ac}, Tbc = ∅ => rank T = 2
            rw [Set.not_nonempty_iff_eq_empty] at h3
            apply hnot.2
            change rank T = 2
            have hT_eq : T = {t_ab, t_ac} := by
              change Tab ∪ Tac ∪ Tbc = _
              rw [hTab_eq, hTac_eq, h3]; ext w
              simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
            rw [hT_eq, ← rank_flatHull, flatHull_pair]
            exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨t_ab, t_ac, hne_12, rfl⟩).2
        · -- Tab = {t_ab}, Tac = ∅
          rw [Set.not_nonempty_iff_eq_empty] at h2
          by_cases h3 : Tbc.Nonempty
          · obtain ⟨t_bc, ht_bc⟩ := h3
            have hTbc_eq : Tbc = {t_bc} := Set.Subsingleton.eq_singleton_of_mem hsub_bc ht_bc
            have hne_13 : t_ab ≠ t_bc := by
              rintro rfl
              have hne : b ≠ t_ab := by
                rintro rfl
                have hLeq : line a b' = L := by
                  rw [← hconc.1.line_eq ha.1 hb.1 hab]
                  exact (line_eq_of_mem (refl_left a b') ht_ab.1 hab).symm
                exact hb'.2 (hLeq ▸ refl_right a b')
              have h1' : line a' b = line b c' := by
                rw [← line_eq_of_mem (refl_right a' b) ht_ab.2 hne,
                  line_eq_of_mem (refl_left b c') ht_bc.1 hne]
              have hL'eq : line a' b = L' := by
                rw [← hconc.2.1.line_eq ha'.1 hc'.1 ha'c']
                exact (line_eq_of_mem (refl_left a' b) (h1' ▸ refl_right b c') ha'c').symm
              exact hb.2 (hL'eq ▸ refl_right a' b)
            apply hnot.2
            change rank T = 2
            have hT_eq : T = {t_ab, t_bc} := by
              change Tab ∪ Tac ∪ Tbc = _
              rw [hTab_eq, h2, hTbc_eq]; ext w
              simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
            rw [hT_eq, ← rank_flatHull, flatHull_pair]
            exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨t_ab, t_bc, hne_13, rfl⟩).2
          · rw [Set.not_nonempty_iff_eq_empty] at h3
            have hTab_empty : Tab = ∅ :=
              hAP L L' hconc a c b a' c' b' ha hc hb hac hab hbc.symm ha' hc' hb'
                ha'c' ha'b' hb'c'.symm h2
                (by rw [Set.inter_comm, line_comm c' b, line_comm c b']; exact h3)
            exact not_mem_of_inter_eq_empty hTab_empty ht_ab.1 ht_ab.2
      · -- Tab = ∅
        rw [Set.not_nonempty_iff_eq_empty] at h1
        by_cases h2 : Tac.Nonempty
        · obtain ⟨t_ac, ht_ac⟩ := h2
          have hTac_eq : Tac = {t_ac} := Set.Subsingleton.eq_singleton_of_mem hsub_ac ht_ac
          by_cases h3 : Tbc.Nonempty
          · obtain ⟨t_bc, ht_bc⟩ := h3
            have hTbc_eq : Tbc = {t_bc} := Set.Subsingleton.eq_singleton_of_mem hsub_bc ht_bc
            have hne_23 : t_ac ≠ t_bc := by
              rintro rfl
              have hne : c' ≠ t_ac := by
                rintro rfl
                have hL'eq : line b' c = L' := by
                  rw [← hconc.2.1.line_eq hb'.1 hc'.1 hb'c']
                  exact (line_eq_of_mem (refl_left b' c) ht_bc.2 hb'c').symm
                exact hc.2 (hL'eq ▸ refl_right b' c)
              have h1' : line a c' = line b c' := by
                rw [← line_eq_of_mem (refl_right a c') ht_ac.1 hne,
                  line_eq_of_mem (refl_right b c') ht_bc.1 hne]
              have hLeq : line a c' = L := by
                rw [← hconc.1.line_eq ha.1 hb.1 hab]
                exact (line_eq_of_mem (refl_left a c') (h1' ▸ refl_left b c') hab).symm
              exact hc'.2 (hLeq ▸ refl_right a c')
            apply hnot.2
            change rank T = 2
            have hT_eq : T = {t_ac, t_bc} := by
              change Tab ∪ Tac ∪ Tbc = _
              rw [h1, hTac_eq, hTbc_eq]; ext w
              simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]; tauto
            rw [hT_eq, ← rank_flatHull, flatHull_pair]
            exact ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨t_ac, t_bc, hne_23, rfl⟩).2
          · rw [Set.not_nonempty_iff_eq_empty] at h3
            have hTac_empty : Tac = ∅ :=
              hAP L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
                h1 h3
            exact not_mem_of_inter_eq_empty hTac_empty ht_ac.1 ht_ac.2
        · rw [Set.not_nonempty_iff_eq_empty] at h2
          by_cases h3 : Tbc.Nonempty
          · obtain ⟨t_bc, ht_bc⟩ := h3
            have hTbc_empty : Tbc = ∅ :=
              hAP L L' hconc b a c b' a' c' hb ha hc hab.symm hbc hac hb' ha' hc'
                ha'b'.symm hb'c' ha'c'
                (by rw [Set.inter_comm, line_comm b' a, line_comm b a']; exact h1) h2
            exact not_mem_of_inter_eq_empty hTbc_empty ht_bc.1 ht_bc.2
          · rw [Set.not_nonempty_iff_eq_empty] at h3
            apply hnot.1
            change rank T = 0
            have hT_eq : T = ∅ := by change Tab ∪ Tac ∪ Tbc = ∅; rw [h1, h2, h3]; simp
            rw [hT_eq, rank_empty]
    · -- ¬ IsLong X 4: vacuously Pappian
      intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc _ _ _ _ _ _
      exfalso
      obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isAffine hAff
      obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
      have hoa : o ≠ a := fun h => ha.2 (h ▸ hoL')
      have hob : o ≠ b := fun h => hb.2 (h ▸ hoL')
      have hoc : o ≠ c := fun h => hc.2 (h ▸ hoL')
      have h4L : (4 : Cardinal.{u}) ≤ #L := by
        have hsub : ({o, a, b, c} : Set X) ⊆ L := by
          rintro w (rfl | rfl | rfl | rfl)
          · exact hoL
          · exact ha.1
          · exact hb.1
          · exact hc.1
        rw [← mk_quad_eq_four hoa hob hoc hab hac hbc]
        exact Cardinal.mk_le_mk_of_subset hsub
      apply h4
      intro S hS
      rw [hbal.mk_line hS, ← hbal.mk_line hconc.1]
      exact h4L

/-- **Theorem 21.3.2.** An affine space `X` is Pappian if and only if `X` is Desarguesian and its
scalar corps `Scalar X` is commutative (a field). -/
theorem isPappian_iff_isDesarguesian_and_scalar_comm (hAffSp : IsAffineSpace X) :
    IsPappian X ↔
      IsDesarguesian X ∧
        ∀ α β : Set (X × X × X), IsScalar α → IsScalar β → portionMul α β = portionMul β α := by
  constructor
  · intro hPap
    have hAP : HasAffinePappus X := hasAffinePappus_of_isPappian hPap
    have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_hasAffinePappus hAffSp.isAffine hAP
    refine ⟨hDes, ?_⟩
    rw [scalarMul_comm_iff hAffSp]
    intro L L' hconc o a b c a' b' c' _ ha hb hc ha' hb' hc' hpar1 hpar2 _ _
    exact (hasAffinePappus_iff_parallel_of_isPlayfair hAffSp.isPlayfair).mp hAP
      L L' hconc.1 hconc.2.1 a b c a' b' c' ha hb hc ha' hb' hc' hpar1.symm hpar2
  · rintro ⟨hDes, hcomm⟩
    rw [isPappian_iff_hasAffinePappus_of_isAffine hAffSp.isAffine,
      hasAffinePappus_iff_parallel_of_isAffine hAffSp.isAffine]
    intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      hpar1 hpar2
    obtain ⟨o, ho, _⟩ := hconc.2.2
    have hDT := (isDesarguesian_iff_forall_isDesarguesianTriple hAffSp).mp hDes
    have hoa : o ≠ a := fun h => ha.2 (h ▸ ho.2)
    have hob : o ≠ b := fun h => hb.2 (h ▸ ho.2)
    have hL_oa : L = line o a := (hconc.1.line_eq ho.1 ha.1 hoa).symm
    have hL_ob : L = line o b := (hconc.1.line_eq ho.1 hb.1 hob).symm
    exact (scalarMul_comm_iff hAffSp).mp hcomm L L' hconc o a b c a' b' c' ho
      ha hb hc ha' hb' hc' hpar1.symm hpar2
      (hDT o b a ⟨hoa, hL_oa ▸ hb.1⟩)
      (hDT o c b ⟨hob, hL_ob ▸ hc.1⟩)

/-- **Theorem 21.3.3.** An affine liner `X` with finite lines (`LineFinite X`) is Pappian if and
only if `X` is Desarguesian. -/
theorem isPappian_iff_isDesarguesian_of_lineFinite_isAffine (hAff : IsAffine X)
    (hLF : LineFinite X) : IsPappian X ↔ IsDesarguesian X := by
  constructor
  · intro hPap
    exact isDesarguesian_of_isAffine_hasAffinePappus hAff (hasAffinePappus_of_isPappian hPap)
  · intro hDes
    by_cases h4 : IsLong X 4
    · by_cases hrk3 : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X)
      · have hAffSp : IsAffineSpace X := isAffineSpace_of_isLong_four h4 hAff hrk3
        rw [isPappian_iff_isDesarguesian_and_scalar_comm hAffSp]
        refine ⟨hDes, ?_⟩
        -- Scalar X is finite because it injects into any line
        obtain ⟨o, e, hoe⟩ := hAffSp.exists_two_ne
        have hfin_line : (line o e).Finite := hLF _ ⟨o, e, hoe, rfl⟩
        have : Finite (line o e) := hfin_line.to_subtype
        have hinj : Function.Injective (fun s : Scalar X =>
            (⟨scalarHomothetyFun s.2 o e,
              (s.2.isPortion.isLineTriple_of_mem (scalarHomothetyFun_mem s.2 hoe)).2⟩ :
              line o e)) := by
          intro s₁ s₂ heq
          apply Subtype.ext
          have hval : scalarHomothetyFun s₁.2 o e = scalarHomothetyFun s₂.2 o e :=
            congrArg Subtype.val heq
          have h1 := scalarHomothetyFun_mem s₁.2 hoe
          have h2 := scalarHomothetyFun_mem s₂.2 hoe
          rw [hval] at h1
          exact (s₁.2.isPortion.portion_eq_of_mem hAffSp h1).symm.trans
            (s₂.2.isPortion.portion_eq_of_mem hAffSp h2)
        have : Finite (Scalar X) := Finite.of_injective _ hinj
        let : DivisionRing (Scalar X) :=
          thalesianScalarDivisionRing hAffSp
            (isThalesian_of_isDesarguesian_isProclus hDes
              (isProclus_of_isPlayfair hAffSp.isPlayfair))
        intro α β hα hβ
        have h := finite_divisionRing_mul_comm (⟨α, hα⟩ : Scalar X) ⟨β, hβ⟩
        exact congrArg Subtype.val h
      · -- rank < 3: no concurrent lines, so vacuously Pappian
        intro L L' hconc
        exfalso
        have hP : IsPlane (flatHull (L ∪ L')) := hconc.isPlane_flatHull_union
        have hle : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) := by
          rw [← hP.2]; exact rank_mono (Set.subset_univ _)
        exact hrk3 hle
    · -- ¬ IsLong X 4: vacuously Pappian
      intro L L' hconc a b c _ _ _ ha hb hc hab hac hbc _ _ _ _ _ _
      exfalso
      obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isAffine hAff
      obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
      have hoa : o ≠ a := fun h => ha.2 (h ▸ hoL')
      have hob : o ≠ b := fun h => hb.2 (h ▸ hoL')
      have hoc : o ≠ c := fun h => hc.2 (h ▸ hoL')
      have h4L : (4 : Cardinal.{u}) ≤ #L := by
        have hsub : ({o, a, b, c} : Set X) ⊆ L := by
          rintro w (rfl | rfl | rfl | rfl)
          · exact hoL
          · exact ha.1
          · exact hb.1
          · exact hc.1
        rw [← mk_quad_eq_four hoa hob hoc hab hac hbc]
        exact Cardinal.mk_le_mk_of_subset hsub
      apply h4
      intro S hS
      rw [hbal.mk_line hS, ← hbal.mk_line hconc.1]
      exact h4L

/-- **Proposition 21.3.4.** Let `L, L'` be two coplanar lines in a Pappian Playfair liner `X`,
and `a, b, c ∈ L \ L'`, `a', b', c' ∈ L' \ L` be distinct points such that
`line a c' ∩ line a' c = ∅` and `line a b' ∩ line a' b = {x}`. Then there exists a unique point
`y ∈ X` such that `line b c' ∩ line b' c = {y}` and
`line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅`. -/
theorem pappian_playfair_parallel_axis (hPlay : IsPlayfair X) (hPap : IsPappian X)
    {L L' : Set X} (hcop : Coplanar L L') {a b c a' b' c' x : X}
    (ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')
    (hac_disj : line a c' ∩ line a' c = ∅)
    (hab_inter : line a b' ∩ line a' b = {x}) :
    ∃! y : X, line b c' ∩ line b' c = {y} ∧
      line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅ := by
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
  have hAP : HasAffinePappus X := hasAffinePappus_of_isPappian hPap
  have hDes : IsDesarguesian X := isDesarguesian_of_isAffine_hasAffinePappus hAff hAP
  have h3rk : IsKRanked X 3 :=
    isKRanked_three_of_isKParallel_finite (isPlayfair_iff_isKParallel_one.mp hPlay) (by simp)
  -- Step 1: Existence and uniqueness of y ∈ line b c' ∩ line b' c with y ≠ x
  have hsub_bc : (line b c' ∩ line b' c).Subsingleton :=
    cross_inter_subsingleton hcop.1 hb hc hbc hb' hc'
  have hbc_nonempty : (line b c' ∩ line b' c).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    by_cases hinter : (L ∩ L').Nonempty
    · have hconc : Concurrent L L' :=
        Concurrent.of_inter_nonempty_ne hcop.1 hcop.2.1 (fun h => ha.2 (h ▸ ha.1)) hinter
      have hdisj := hAP L L' hconc a c b a' c' b' ha hc hb hac hab hbc.symm
        ha' hc' hb' ha'c' ha'b' hb'c'.symm hac_disj
        (by rw [Set.inter_comm, line_comm c' b, line_comm c b']; exact hempty)
      rw [hab_inter] at hdisj
      exact Set.singleton_ne_empty x hdisj
    · rw [Set.not_nonempty_iff_eq_empty] at hinter
      have hdisj := disjoint_of_hasAffinePappus_of_disjoint_lines hPlay hAP hcop.1 hcop.2.1 hinter
        ha.1 hc.1 hb.1 hac hab hbc.symm ha'.1 hc'.1 hb'.1 ha'c' ha'b' hb'c'.symm
        hac_disj (by rw [Set.inter_comm, line_comm c' b, line_comm c b']; exact hempty)
      rw [hab_inter] at hdisj
      exact Set.singleton_ne_empty x hdisj
  obtain ⟨y, hy⟩ := hbc_nonempty
  have hy_eq : line b c' ∩ line b' c = {y} := Set.Subsingleton.eq_singleton_of_mem hsub_bc hy
  have hx : x ∈ line a b' ∩ line a' b := hab_inter ▸ Set.mem_singleton x
  have hxy : x ≠ y := by
    rintro rfl
    have hne : b ≠ x := by
      rintro rfl
      have hLeq : line a b' = L := by
        rw [← hcop.1.line_eq ha.1 hb.1 hab]
        exact (line_eq_of_mem (refl_left a b') hx.1 hab).symm
      exact hb'.2 (hLeq ▸ refl_right a b')
    have h1 : line a' b = line b c' := by
      rw [← line_eq_of_mem (refl_right a' b) hx.2 hne,
        line_eq_of_mem (refl_left b c') hy.1 hne]
    have hL'eq : line a' b = L' := by
      rw [← hcop.2.1.line_eq ha'.1 hc'.1 ha'c']
      exact (line_eq_of_mem (refl_left a' b) (h1 ▸ refl_right b c') ha'c').symm
    exact hb.2 (hL'eq ▸ refl_right a' b)
  -- Step 2: Work in the plane P := flatHull (L ∪ L')
  let P := flatHull (L ∪ L')
  have hP : IsPlane P := by
    have ha'_not : a' ∉ L := ha'.2
    have hP1 : IsPlane (flatHull (insert a' L)) := isPlane_flatHull_insert hcop.1 ha'_not
    have hsub1 : flatHull (insert a' L) ⊆ P :=
      flatHull_mono (Set.insert_subset (Or.inr ha'.1) Set.subset_union_left)
    have hle : rank P ≤ 3 := by rw [rank_flatHull]; exact hcop.2.2
    have hge : 3 ≤ rank P := by rw [← hP1.2]; exact rank_mono hsub1
    exact ⟨isFlat_flatHull _, le_antisymm hle hge⟩
  have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
  have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
  have hxP : x ∈ P := hsubP (hLP ha.1) (hL'P hb'.1) hx.1
  have hyP : y ∈ P := hsubP (hLP hb.1) (hL'P hc'.1) hy.1
  -- P is a Desarguesian Playfair plane
  have hP_play : IsPlayfair P := by
    intro Q M hQ hM hMQ p hp
    have hQP : IsPlane (Subtype.val '' Q) := by
      refine ⟨?_, ?_⟩
      · intro u hu v hv w hw
        obtain ⟨u', hu', rfl⟩ := hu
        obtain ⟨v', hv', rfl⟩ := hv
        have hwP : w ∈ P := hP.1 u'.1 u'.2 v'.1 v'.2 hw
        exact ⟨⟨w, hwP⟩, hQ.1 u' hu' v' hv' hw, rfl⟩
      · have hQsub : Q = Set.univ := by
          have hP_3rk : IsKRanked P 3 := fun A B hA hB hAB hrk hfin hle => by
            apply Set.image_injective.mpr Subtype.val_injective
            have hA' : IsFlat (Subtype.val '' A) := by
              intro u hu v hv w hw
              obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
              exact ⟨⟨w, hP.1 u'.1 u'.2 v'.1 v'.2 hw⟩, hA u' hu' v' hv' hw, rfl⟩
            have hB' : IsFlat (Subtype.val '' B) := by
              intro u hu v hv w hw
              obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
              exact ⟨⟨w, hP.1 u'.1 u'.2 v'.1 v'.2 hw⟩, hB u' hu' v' hv' hw, rfl⟩
            have hrank_eq : ∀ S : Set P, IsFlat S → rank S = rank (Subtype.val '' S) := by
              intro S hS
              have hle1 : rank (Subtype.val '' S) ≤ rank S := by
                obtain ⟨C, hSC, hC⟩ := exists_set_mk_eq_rank S
                rw [← hC, ← Cardinal.mk_image_eq Subtype.val_injective (s := C)]
                apply rank_le_mk_of_subset_flatHull
                rintro _ ⟨z, hz, rfl⟩
                have hfl : IsFlat {w : P | w.1 ∈ flatHull (Subtype.val '' C)} :=
                  fun u hu v hv w hw => isFlat_flatHull _ u.1 hu v.1 hv hw
                exact flatHull_minimal hfl (fun w hw => subset_flatHull _ ⟨w, hw, rfl⟩) (hSC hz)
              have hle2 : rank S ≤ rank (Subtype.val '' S) := by
                have hEx := (isKRanked_iff_hasKExchange 3).mp h3rk
                -- Since S ⊆ P and rank (Subtype.val '' S) ≤ 3, use exists_subset_mk_eq_rank
                have hrkS : rank (Subtype.val '' S) ≤ 3 := by
                  rw [← hP.2]; exact rank_mono (Subtype.coe_image_subset P S)
                obtain ⟨D, hDS, hDmk, hDgen⟩ := exists_subset_mk_eq_rank hEx hrkS
                let D' : Set P := Subtype.val ⁻¹' D
                have hD'img : Subtype.val '' D' = D :=
                  Set.image_preimage_eq_iff.mpr (Set.Subset.trans hDS (Set.image_subset_range _ _))
                have hSD' : S ⊆ flatHull D' := by
                  intro z hz
                  have hzD : z.1 ∈ flatHull D := hDgen ⟨z, hz, rfl⟩
                  have hfl : IsFlat (Subtype.val '' flatHull D') := by
                    intro u hu v hv w hw
                    obtain ⟨u', hu', rfl⟩ := hu; obtain ⟨v', hv', rfl⟩ := hv
                    exact ⟨⟨w, hP.1 u'.1 u'.2 v'.1 v'.2 hw⟩,
                      isFlat_flatHull _ u' hu' v' hv' hw, rfl⟩
                  have hsubD : D ⊆ Subtype.val '' flatHull D' := by
                    rw [← hD'img]; exact Set.image_mono (subset_flatHull D')
                  obtain ⟨w, hw, hwz⟩ := flatHull_minimal hfl hsubD hzD
                  exact Subtype.ext hwz ▸ hw
                calc rank S ≤ #D' := rank_le_mk_of_subset_flatHull hSD'
                  _ = #D := by rw [← hD'img, Cardinal.mk_image_eq Subtype.val_injective]
                  _ = rank (Subtype.val '' S) := hDmk
              exact le_antisymm hle2 hle1
            exact h3rk _ _ hA' hB' (Set.image_mono hAB)
              (by rw [← hrank_eq A hA, ← hrank_eq B hB, hrk])
              (by rw [← hrank_eq A hA]; exact hfin)
              (by rw [← hrank_eq A hA]; exact hle)
          have hrkU : rank (Set.univ : Set P) = 3 := by
            have hEx := (isKRanked_iff_hasKExchange 3).mp h3rk
            rw [rank_univ_subliner_of_isFlat hP.1 (by rw [hP.2]; exact hEx), hP.2]
          exact hP_3rk Q Set.univ hQ.1 isFlat_univ (Set.subset_univ _) (hQ.2.trans hrkU.symm)
            (by rw [hQ.2]; norm_num) (le_of_eq hQ.2)
        rw [hQsub, Set.image_univ, Subtype.range_coe]
        exact hP.2
    have hMP : IsLine (Subtype.val '' M) := by
      obtain ⟨u, v, huv, rfl⟩ := hM
      rw [val_image_line_of_isFlat hP.1 u v]
      exact ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
    have hMQP : Subtype.val '' M ⊆ Subtype.val '' Q := Set.image_mono hMQ
    have hpP : p.1 ∈ Subtype.val '' Q \ Subtype.val '' M := by
      refine ⟨⟨p, hp.1, rfl⟩, ?_⟩
      rintro ⟨q, hqM, hqp⟩
      exact hp.2 (Subtype.val_injective hqp ▸ hqM)
    obtain ⟨Λ, ⟨hΛ_line, hpΛ, hΛsub⟩, hΛuniq⟩ := hPlay _ _ hQP hMP hMQP p.1 hpP
    have hΛP : Λ ⊆ P := Set.Subset.trans (fun w hw => (hΛsub hw).1) (Subtype.coe_image_subset P Q)
    refine ⟨Subtype.val ⁻¹' Λ, ⟨?_, hpΛ, fun w hw => ⟨?_, ?_⟩⟩, ?_⟩
    · obtain ⟨u, v, huv, rfl⟩ := hΛ_line
      have huP : u ∈ P := hΛP (refl_left u v)
      have hvP : v ∈ P := hΛP (refl_right u v)
      exact ⟨⟨u, huP⟩, ⟨v, hvP⟩, fun h => huv (congrArg Subtype.val h), rfl⟩
    · obtain ⟨q, hqQ, hqw⟩ := (hΛsub hw).1
      exact Subtype.val_injective hqw ▸ hqQ
    · intro hwM
      exact (hΛsub hw).2 ⟨w, hwM, rfl⟩
    · rintro Λ' ⟨hΛ'_line, hpΛ', hΛ'sub⟩
      have h1 : Subtype.val '' Λ' = Λ := by
        apply hΛuniq
        refine ⟨?_, ⟨p, hpΛ', rfl⟩, ?_⟩
        · obtain ⟨u, v, huv, rfl⟩ := hΛ'_line
          rw [val_image_line_of_isFlat hP.1 u v]
          exact ⟨u.1, v.1, Subtype.val_injective.ne huv, rfl⟩
        · rintro _ ⟨w, hw, rfl⟩
          exact ⟨⟨w, (hΛ'sub hw).1, rfl⟩, fun ⟨q, hqM, hqw⟩ =>
            (hΛ'sub hw).2 (Subtype.val_injective hqw ▸ hqM)⟩
      rw [← h1, Set.preimage_image_eq _ Subtype.val_injective]
  have hP_plane : IsPlaneLiner P := by
    have hEx := (isKRanked_iff_hasKExchange 3).mp h3rk
    rw [IsPlaneLiner, rank_univ_subliner_of_isFlat hP.1 (by rw [hP.2]; exact hEx), hP.2]
  have hP_des : IsDesarguesian P := by
    have hP_3 : IsLong P 3 := by
      have hAffSpP := isAffineSpace_of_isPlayfair_isPlaneLiner hP_play hP_plane
      exact hAffSpP.isLong_three
    exact (isDesarguesian_iff_forall_threeLong_plane_of_isProclus
      (isProclus_of_isPlayfair hPlay)).mp hDes P hP hP_3
  have hAffSpP : IsAffineSpace P := isAffineSpace_of_isPlayfair_isPlaneLiner hP_play hP_plane
  have hCRP : IsCompletelyRegular P :=
    isCompletelyRegular_of_isAffine_of_isRegular hAffSpP.isAffine hAffSpP.isRegular
  let := spreadCompletionLiner hCRP.1
  obtain ⟨Φ, hΦ_hor⟩ := exists_aut_spreadCompletion_map_line_to_horizon hP_play hP_plane hP_des
    (x := ⟨x, hxP⟩) (y := ⟨y, hyP⟩) (fun h => hxy (congrArg Subtype.val h))
  -- None of a, b, c, a', b', c' lie on line x y
  have hnot_xy : ∀ p : X, p ∈ ({a, b, c, a', b', c'} : Set X) → p ∉ line x y := by
    intro p hp hp_on
    have hne_ab : a ≠ x ∧ b ≠ x ∧ a' ≠ x ∧ b' ≠ x := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        have hLeq : line a' b = L := by
          rw [← hcop.1.line_eq ha.1 hb.1 hab]
          exact (line_eq_of_mem hx.2 (refl_right a' b) hab).symm
        exact ha'.2 (hLeq ▸ refl_left a' b)
      · rintro rfl
        have hLeq : line a b' = L := by
          rw [← hcop.1.line_eq ha.1 hb.1 hab]
          exact (line_eq_of_mem (refl_left a b') hx.1 hab).symm
        exact hb'.2 (hLeq ▸ refl_right a b')
      · rintro rfl
        have hL'eq : line a b' = L' := by
          rw [← hcop.2.1.line_eq ha'.1 hb'.1 ha'b']
          exact (line_eq_of_mem hx.1 (refl_right a b') ha'b').symm
        exact ha.2 (hL'eq ▸ refl_left a b')
      · rintro rfl
        have hL'eq : line a' b = L' := by
          rw [← hcop.2.1.line_eq ha'.1 hb'.1 ha'b']
          exact (line_eq_of_mem (refl_left a' b) hx.2 ha'b').symm
        exact hb.2 (hL'eq ▸ refl_right a' b)
    have hne_bc : b ≠ y ∧ c ≠ y ∧ b' ≠ y ∧ c' ≠ y := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl
        have hLeq : line b' c = L := by
          rw [← hcop.1.line_eq hb.1 hc.1 hbc]
          exact (line_eq_of_mem hy.2 (refl_right b' c) hbc).symm
        exact hb'.2 (hLeq ▸ refl_left b' c)
      · rintro rfl
        have hLeq : line b c' = L := by
          rw [← hcop.1.line_eq hb.1 hc.1 hbc]
          exact (line_eq_of_mem (refl_left b c') hy.1 hbc).symm
        exact hc'.2 (hLeq ▸ refl_right b c')
      · rintro rfl
        have hL'eq : line b c' = L' := by
          rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
          exact (line_eq_of_mem hy.1 (refl_right b c') hb'c').symm
        exact hb.2 (hL'eq ▸ refl_left b c')
      · rintro rfl
        have hL'eq : line b' c = L' := by
          rw [← hcop.2.1.line_eq hb'.1 hc'.1 hb'c']
          exact (line_eq_of_mem (refl_left b' c) hy.2 hb'c').symm
        exact hc.2 (hL'eq ▸ refl_right b' c)
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 : line x y = line p b' := by
        rw [← line_eq_of_mem (refl_left p b') hx.1 hne_ab.1]
        exact (line_eq_of_mem hp_on (refl_left x y) hne_ab.1).symm
      have hy_ab' : y ∈ line p b' := h1 ▸ refl_right x y
      have h2 : line p b' = line b' c := by
        rw [← line_eq_of_mem hy_ab' (refl_right p b') hne_bc.2.2.1.symm]
        exact line_eq_of_mem hy.2 (refl_left b' c) hne_bc.2.2.1.symm
      exact cross_line_ne hcop.1 ha hc hac hb' hb' h2
    · have h1 : line x y = line a' p := by
        rw [← line_eq_of_mem hx.2 (refl_right a' p) hne_ab.2.1.symm]
        exact (line_eq_of_mem (refl_left x y) hp_on hne_ab.2.1.symm).symm
      have hy_a'b : y ∈ line a' p := h1 ▸ refl_right x y
      have h2 : line a' p = line p c' := by
        rw [← line_eq_of_mem (refl_right a' p) hy_a'b hne_bc.1]
        exact line_eq_of_mem (refl_left p c') hy.1 hne_bc.1
      have hL'eq : line a' p = L' := by
        rw [← hcop.2.1.line_eq ha'.1 hc'.1 ha'c']
        exact (line_eq_of_mem (refl_left a' p) (h2 ▸ refl_right p c') ha'c').symm
      exact hb.2 (hL'eq ▸ refl_right a' p)
    · have h1 : line x y = line b' p := by
        rw [← line_eq_of_mem hy.2 (refl_right b' p) hne_bc.2.1.symm]
        exact (line_eq_of_mem (refl_right x y) hp_on hne_bc.2.1.symm).symm
      have hx_b'c : x ∈ line b' p := h1 ▸ refl_left x y
      have h2 : line a b' = line b' p := by
        rw [← line_eq_of_mem hx.1 (refl_right a b') hne_ab.2.2.2.symm]
        exact line_eq_of_mem hx_b'c (refl_left b' p) hne_ab.2.2.2.symm
      exact cross_line_ne hcop.1 ha hc hac hb' hb' h2
    · have h1 : line x y = line p b := by
        rw [← line_eq_of_mem (refl_left p b) hx.2 hne_ab.2.2.1]
        exact (line_eq_of_mem hp_on (refl_left x y) hne_ab.2.2.1).symm
      have hy_a'b : y ∈ line p b := h1 ▸ refl_right x y
      have h2 : line p b = line b c' := by
        rw [← line_eq_of_mem (refl_right p b) hy_a'b hne_bc.1]
        exact line_eq_of_mem (refl_left b c') hy.1 hne_bc.1
      have hL'eq : line p b = L' := by
        rw [← hcop.2.1.line_eq ha'.1 hc'.1 ha'c']
        exact (line_eq_of_mem (refl_left p b) (h2 ▸ refl_right b c') ha'c').symm
      exact hb.2 (hL'eq ▸ refl_right p b)
    · have h1 : line x y = line a p := by
        rw [← line_eq_of_mem hx.1 (refl_right a p) hne_ab.2.2.2.symm]
        exact (line_eq_of_mem (refl_left x y) hp_on hne_ab.2.2.2.symm).symm
      have hy_ab' : y ∈ line a p := h1 ▸ refl_right x y
      have h2 : line a p = line p c := by
        rw [← line_eq_of_mem hy_ab' (refl_right a p) hne_bc.2.2.1.symm]
        exact line_eq_of_mem hy.2 (refl_left p c) hne_bc.2.2.1.symm
      exact cross_line_ne hcop.1 ha hc hac hb' hb' h2
    · have h1 : line x y = line b p := by
        rw [← line_eq_of_mem hy.1 (refl_right b p) hne_bc.2.2.2.symm]
        exact (line_eq_of_mem (refl_right x y) hp_on hne_bc.2.2.2.symm).symm
      have hx_bc' : x ∈ line b p := h1 ▸ refl_left x y
      have h2 : line a' b = line b p := by
        rw [← line_eq_of_mem hx.2 (refl_right a' b) hne_ab.2.1.symm]
        exact line_eq_of_mem hx_bc' (refl_left b p) hne_ab.2.1.symm
      have hL'eq : line a' b = L' := by
        rw [← hcop.2.1.line_eq ha'.1 hc'.1 ha'c']
        exact (line_eq_of_mem (refl_left a' b) (h2 ▸ refl_right b p) ha'c').symm
      exact hb.2 (hL'eq ▸ refl_right a' b)
  -- Map a, b, c, a', b', c' into P via Φ
  have hmap_inl : ∀ p : P, p.1 ∉ line x y → ∃ q : P, Φ (Sum.inl p) = Sum.inl q := by
    intro p hp
    cases hq : Φ (Sum.inl p) with
    | inl q => exact ⟨q, rfl⟩
    | inr d =>
      exfalso
      have hmem : Φ (Sum.inl p) ∈ Set.range (Sum.inr : Boundary P → SpreadCompletion P) :=
        hq ▸ ⟨d, rfl⟩
      rw [← hΦ_hor] at hmem
      obtain ⟨z, hz, hzp⟩ := hmem
      have hz_eq : z = Sum.inl p := Φ.injective hzp
      subst hz_eq
      exact hp hz
  obtain ⟨a_A, ha_A⟩ := hmap_inl ⟨a, hLP ha.1⟩ (hnot_xy a (by simp))
  obtain ⟨b_A, hb_A⟩ := hmap_inl ⟨b, hLP hb.1⟩ (hnot_xy b (by simp))
  obtain ⟨c_A, hc_A⟩ := hmap_inl ⟨c, hLP hc.1⟩ (hnot_xy c (by simp))
  obtain ⟨a'_A, ha'_A⟩ := hmap_inl ⟨a', hL'P ha'.1⟩ (hnot_xy a' (by simp))
  obtain ⟨b'_A, hb'_A⟩ := hmap_inl ⟨b', hL'P hb'.1⟩ (hnot_xy b' (by simp))
  obtain ⟨c'_A, hc'_A⟩ := hmap_inl ⟨c', hL'P hc'.1⟩ (hnot_xy c' (by simp))
  have hinj : ∀ {p₁ p₂ q₁ q₂ : P}, Φ (Sum.inl p₁) = Sum.inl q₁ →
      Φ (Sum.inl p₂) = Sum.inl q₂ → p₁.1 ≠ p₂.1 → q₁.1 ≠ q₂.1 := by
    intro p₁ p₂ q₁ q₂ h1 h2 hne heq
    have hq : q₁ = q₂ := Subtype.ext heq
    subst hq
    exact hne (congrArg Subtype.val (Sum.inl_injective (Φ.injective (h1.trans h2.symm))))
  have hcol_map : ∀ {p₁ p₂ p₃ q₁ q₂ q₃ : P}, Φ (Sum.inl p₁) = Sum.inl q₁ →
      Φ (Sum.inl p₂) = Sum.inl q₂ → Φ (Sum.inl p₃) = Sum.inl q₃ →
      (p₂.1 ∈ line p₁.1 p₃.1 ↔ q₂.1 ∈ line q₁.1 q₃.1) := by
    intro p₁ p₂ p₃ q₁ q₂ q₃ h1 h2 h3
    have h := Φ.map_L_iff (x := Sum.inl p₁) (y := Sum.inl p₂) (z := Sum.inl p₃)
    rw [h1, h2, h3] at h
    exact h.symm
  -- line a_A b'_A and line a'_A b_A are disjoint in X
  have hdisj_ab : line a_A.1 b'_A.1 ∩ line a'_A.1 b_A.1 = ∅ := by
    ext w; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw1, hw2⟩
    have hwP : w ∈ P := hP.1 a_A.1 a_A.2 b'_A.1 b'_A.2 hw1
    have hw1' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
        line (Φ (Sum.inl ⟨a, hLP ha.1⟩)) (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) := by
      rw [ha_A, hb'_A]; exact hw1
    have hw2' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
        line (Φ (Sum.inl ⟨a', hL'P ha'.1⟩)) (Φ (Sum.inl ⟨b, hLP hb.1⟩)) := by
      rw [ha'_A, hb_A]; exact hw2
    have hx1 : Φ (Sum.inl ⟨x, hxP⟩) ∈
        line (Φ (Sum.inl ⟨a, hLP ha.1⟩)) (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) :=
      Φ.mem_line_iff.mpr hx.1
    have hx2 : Φ (Sum.inl ⟨x, hxP⟩) ∈
        line (Φ (Sum.inl ⟨a', hL'P ha'.1⟩)) (Φ (Sum.inl ⟨b, hLP hb.1⟩)) :=
      Φ.mem_line_iff.mpr hx.2
    have hne_w : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ≠ Φ (Sum.inl ⟨x, hxP⟩) := by
      intro heq
      have hmem : Φ (Sum.inl ⟨x, hxP⟩) ∈
          Set.range (Sum.inr : Boundary P → SpreadCompletion P) := by
        rw [← hΦ_hor]; exact ⟨Sum.inl ⟨x, hxP⟩, refl_left _ _, rfl⟩
      rw [← heq] at hmem; obtain ⟨d, hd⟩ := hmem; exact nomatch hd
    have hline_eq : line (Φ (Sum.inl ⟨a, hLP ha.1⟩)) (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) =
        line (Φ (Sum.inl ⟨a', hL'P ha'.1⟩)) (Φ (Sum.inl ⟨b, hLP hb.1⟩)) := by
      rw [← line_eq_of_mem hw1' hx1 hne_w, line_eq_of_mem hw2' hx2 hne_w]
    have hpre : line (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) (Sum.inl ⟨b', hL'P hb'.1⟩) =
        line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨b, hLP hb.1⟩) := by
      apply Set.image_injective.mpr Φ.injective
      rw [Φ.image_line, Φ.image_line, hline_eq]
    have ha_in' : (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) ∈
        line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨b, hLP hb.1⟩) :=
      hpre ▸ refl_left _ _
    have ha_in : a ∈ line a' b := ha_in'
    have hLeq : line a' b = L := by
      rw [← hcop.1.line_eq ha.1 hb.1 hab]
      exact (line_eq_of_mem ha_in (refl_right a' b) hab).symm
    exact ha'.2 (hLeq ▸ refl_left a' b)
  have hdisj_bc : line b_A.1 c'_A.1 ∩ line b'_A.1 c_A.1 = ∅ := by
    ext w; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw1, hw2⟩
    have hwP : w ∈ P := hP.1 b_A.1 b_A.2 c'_A.1 c'_A.2 hw1
    have hw1' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
        line (Φ (Sum.inl ⟨b, hLP hb.1⟩)) (Φ (Sum.inl ⟨c', hL'P hc'.1⟩)) := by
      rw [hb_A, hc'_A]; exact hw1
    have hw2' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
        line (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) (Φ (Sum.inl ⟨c, hLP hc.1⟩)) := by
      rw [hb'_A, hc_A]; exact hw2
    have hy1 : Φ (Sum.inl ⟨y, hyP⟩) ∈
        line (Φ (Sum.inl ⟨b, hLP hb.1⟩)) (Φ (Sum.inl ⟨c', hL'P hc'.1⟩)) :=
      Φ.mem_line_iff.mpr hy.1
    have hy2 : Φ (Sum.inl ⟨y, hyP⟩) ∈
        line (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) (Φ (Sum.inl ⟨c, hLP hc.1⟩)) :=
      Φ.mem_line_iff.mpr hy.2
    have hne_w : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ≠ Φ (Sum.inl ⟨y, hyP⟩) := by
      intro heq
      have hmem : Φ (Sum.inl ⟨y, hyP⟩) ∈
          Set.range (Sum.inr : Boundary P → SpreadCompletion P) := by
        rw [← hΦ_hor]; exact ⟨Sum.inl ⟨y, hyP⟩, refl_right _ _, rfl⟩
      rw [← heq] at hmem; obtain ⟨d, hd⟩ := hmem; exact nomatch hd
    have hline_eq : line (Φ (Sum.inl ⟨b, hLP hb.1⟩)) (Φ (Sum.inl ⟨c', hL'P hc'.1⟩)) =
        line (Φ (Sum.inl ⟨b', hL'P hb'.1⟩)) (Φ (Sum.inl ⟨c, hLP hc.1⟩)) := by
      rw [← line_eq_of_mem hw1' hy1 hne_w, line_eq_of_mem hw2' hy2 hne_w]
    have hpre : line (Sum.inl ⟨b, hLP hb.1⟩ : SpreadCompletion P) (Sum.inl ⟨c', hL'P hc'.1⟩) =
        line (Sum.inl ⟨b', hL'P hb'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := by
      apply Set.image_injective.mpr Φ.injective
      rw [Φ.image_line, Φ.image_line, hline_eq]
    have hb_in' : (Sum.inl ⟨b, hLP hb.1⟩ : SpreadCompletion P) ∈
        line (Sum.inl ⟨b', hL'P hb'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) :=
      hpre ▸ refl_left _ _
    have hb_in : b ∈ line b' c := hb_in'
    have hLeq : line b' c = L := by
      rw [← hcop.1.line_eq hb.1 hc.1 hbc]
      exact (line_eq_of_mem hb_in (refl_right b' c) hbc).symm
    exact hb'.2 (hLeq ▸ refl_left b' c)
  -- Apply Corollary 21.1.9 in X to get line a_A c'_A ∥ line a'_A c_A
  have hL_eq : L = line a b := (hcop.1.line_eq ha.1 hb.1 hab).symm
  have hL'_eq : L' = line a' b' := (hcop.2.1.line_eq ha'.1 hb'.1 ha'b').symm
  have hab_A : a_A.1 ≠ b_A.1 := hinj ha_A hb_A hab
  have ha'b'_A : a'_A.1 ≠ b'_A.1 := hinj ha'_A hb'_A ha'b'
  have hpar_ac_A : IsParallel (line a_A.1 c'_A.1) (line a'_A.1 c_A.1) := by
    apply (hasAffinePappus_iff_parallel_of_isPlayfair hPlay).mp hAP
      (line a_A.1 b_A.1) (line a'_A.1 b'_A.1)
      ⟨a_A.1, b_A.1, hab_A, rfl⟩ ⟨a'_A.1, b'_A.1, ha'b'_A, rfl⟩
      a_A.1 b_A.1 c_A.1 a'_A.1 b'_A.1 c'_A.1
      ⟨refl_left _ _, fun h => ha.2 (hL'_eq ▸ (hcol_map ha'_A ha_A hb'_A).mpr h)⟩
      ⟨refl_right _ _, fun h => hb.2 (hL'_eq ▸ (hcol_map ha'_A hb_A hb'_A).mpr h)⟩
      ⟨(hcol_map ha_A hc_A hb_A).mp (hL_eq ▸ hc.1),
        fun h => hc.2 (hL'_eq ▸ (hcol_map ha'_A hc_A hb'_A).mpr h)⟩
      ⟨refl_left _ _, fun h => ha'.2 (hL_eq ▸ (hcol_map ha_A ha'_A hb_A).mpr h)⟩
      ⟨refl_right _ _, fun h => hb'.2 (hL_eq ▸ (hcol_map ha_A hb'_A hb_A).mpr h)⟩
      ⟨(hcol_map ha'_A hc'_A hb'_A).mp (hL'_eq ▸ hc'.1),
        fun h => hc'.2 (hL_eq ▸ (hcol_map ha_A hc'_A hb_A).mpr h)⟩
    · rw [isParallel_lines_iff h3rk
        ⟨a_A.1, b'_A.1, hinj ha_A hb'_A (fun h : a = b' => ha.2 (h ▸ hb'.1)), rfl⟩
        ⟨a'_A.1, b_A.1, hinj ha'_A hb_A (fun h : a' = b => ha'.2 (h ▸ hb.1)), rfl⟩]
      exact ⟨by rw [← hP.2]; exact rank_mono (Set.union_subset (hsubP a_A.2 b'_A.2)
        (hsubP a'_A.2 b_A.2)), Or.inr hdisj_ab⟩
    · rw [isParallel_lines_iff h3rk
        ⟨b_A.1, c'_A.1, hinj hb_A hc'_A (fun h : b = c' => hb.2 (h ▸ hc'.1)), rfl⟩
        ⟨b'_A.1, c_A.1, hinj hb'_A hc_A (fun h : b' = c => hb'.2 (h ▸ hc.1)), rfl⟩]
      exact ⟨by rw [← hP.2]; exact rank_mono (Set.union_subset (hsubP b_A.2 c'_A.2)
        (hsubP b'_A.2 c_A.2)), Or.inr hdisj_bc⟩
  have hdisj_ac_A : line a_A.1 c'_A.1 ∩ line a'_A.1 c_A.1 = ∅ := by
    have hne : line a_A.1 c'_A.1 ≠ line a'_A.1 c_A.1 :=
      cross_line_ne ⟨a_A.1, b_A.1, hab_A, rfl⟩
        ⟨refl_left _ _, fun h => ha.2 (hL'_eq ▸ (hcol_map ha'_A ha_A hb'_A).mpr h)⟩
        ⟨(hcol_map ha_A hc_A hb_A).mp (hL_eq ▸ hc.1),
          fun h => hc.2 (hL'_eq ▸ (hcol_map ha'_A hc_A hb'_A).mpr h)⟩
        (hinj ha_A hc_A hac)
        ⟨refl_left _ _, fun h => ha'.2 (hL_eq ▸ (hcol_map ha_A ha'_A hb_A).mpr h)⟩
        ⟨(hcol_map ha'_A hc'_A hb'_A).mp (hL'_eq ▸ hc'.1),
          fun h => hc'.2 (hL_eq ▸ (hcol_map ha_A hc'_A hb_A).mpr h)⟩
    exact ((isParallel_lines_iff h3rk
      ⟨a_A.1, c'_A.1, hinj ha_A hc'_A (fun h : a = c' => ha.2 (h ▸ hc'.1)), rfl⟩
      ⟨a'_A.1, c_A.1, hinj ha'_A hc_A
      (fun h : a' = c => ha'.2 (h ▸ hc.1)), rfl⟩).mp hpar_ac_A).2.resolve_left
      hne
  -- In SpreadCompletion P, the intersection of line a c' and line a' c lies on line x y,
  -- which is the unique boundary point of line a c' and line a' c.
  have hPC : IsProjectiveCompletion (Set.range (Sum.inl : P → SpreadCompletion P)) :=
    isProjectiveCompletion_range_inl_of_isCompletelyRegular hCRP ⟨⟨a, hLP ha.1⟩⟩
      (Or.inl hAffSpP.isLong_three)
  have hProjSC : IsProjective (SpreadCompletion P) := hPC.2.1
  have hSC_plane : IsPlane (Set.univ : Set (SpreadCompletion P)) := by
    refine ⟨isFlat_univ, ?_⟩
    have hX_equiv : LinerEquiv P (Set.range (Sum.inl : P → SpreadCompletion P)) :=
      { toFun := fun p => ⟨Sum.inl p, p, rfl⟩
        invFun := fun b => Classical.choose b.2
        left_inv := fun p => Sum.inl_injective
          (Classical.choose_spec (⟨p, rfl⟩ : ∃ q, Sum.inl q = Sum.inl p))
        right_inv := fun b => Subtype.ext (Classical.choose_spec b.2)
        map_L_iff := fun {_ _ _} => Iff.rfl }
    have h3r : IsLong (Set.range (Sum.inl : P → SpreadCompletion P)) 3 := by
      intro S hS
      have h1 := hAffSpP.isLong_three _ ((hX_equiv.symm.isLine_image_iff S).mpr hS)
      rwa [Cardinal.mk_image_eq hX_equiv.symm.injective] at h1
    rw [← rank_eq_of_isProjectiveCompletion hPC h3r]
    have := hX_equiv.rank_image Set.univ
    rw [Set.image_univ, hX_equiv.surjective.range_eq, hP_plane] at this
    exact this
  obtain ⟨d_ac, hd_ac1, hd_ac2⟩ := hProjSC.inter_nonempty_of_subset_plane hSC_plane
    ⟨Sum.inl ⟨a, hLP ha.1⟩, Sum.inl ⟨c', hL'P hc'.1⟩,
      fun h => by
        have heq : a = c' := congrArg Subtype.val (Sum.inl_injective h)
        rw [heq] at ha; exact ha.2 hc'.1, rfl⟩
    ⟨Sum.inl ⟨a', hL'P ha'.1⟩, Sum.inl ⟨c, hLP hc.1⟩,
      fun h => by
        have heq : a' = c := congrArg Subtype.val (Sum.inl_injective h)
        rw [heq] at ha'; exact ha'.2 hc.1, rfl⟩
    (Set.subset_univ _) (Set.subset_univ _)
  -- d_ac must be on the boundary (since line a c' ∩ line a' c = ∅ in X)
  have hd_ac_inr : ∃ d : Boundary P, d_ac = Sum.inr d := by
    cases d_ac with
    | inl p => exfalso; exact not_mem_of_inter_eq_empty hac_disj hd_ac1 hd_ac2
    | inr d => exact ⟨d, rfl⟩
  -- Φ d_ac must be on the boundary (since line a_A c'_A ∩ line a'_A c_A = ∅ in X)
  have hΦd_inr : Φ d_ac ∈ Set.range (Sum.inr : Boundary P → SpreadCompletion P) := by
    cases hq : Φ d_ac with
    | inr d => exact ⟨d, rfl⟩
    | inl q =>
      exfalso
      have h1 : (Sum.inl q : SpreadCompletion P) ∈
          line (Sum.inl a_A) (Sum.inl c'_A) := by
        rw [← hq, ← ha_A, ← hc'_A]; exact Φ.mem_line_iff.mpr hd_ac1
      have h2 : (Sum.inl q : SpreadCompletion P) ∈
          line (Sum.inl a'_A) (Sum.inl c_A) := by
        rw [← hq, ← ha'_A, ← hc_A]; exact Φ.mem_line_iff.mpr hd_ac2
      exact not_mem_of_inter_eq_empty hdisj_ac_A h1 h2
  -- Hence d_ac ∈ line (Sum.inl x) (Sum.inl y)
  have hd_ac_xy : d_ac ∈ line (Sum.inl ⟨x, hxP⟩ : SpreadCompletion P) (Sum.inl ⟨y, hyP⟩) := by
    rw [← hΦ_hor] at hΦd_inr
    obtain ⟨z, hz, hzd⟩ := hΦd_inr
    exact Φ.injective hzd ▸ hz
  -- Therefore line x y ∩ line a c' = ∅ and line x y ∩ line a' c = ∅
  have hxy_disj_ac' : line x y ∩ line a c' = ∅ := by
    ext w; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw1, hw2⟩
    have hwP : w ∈ P := hsubP hxP hyP hw1
    obtain ⟨d, rfl⟩ := hd_ac_inr
    have hne : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ≠ Sum.inr d := Sum.inl_ne_inr
    have hline_eq : line (Sum.inl ⟨x, hxP⟩ : SpreadCompletion P) (Sum.inl ⟨y, hyP⟩) =
        line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨c', hL'P hc'.1⟩) := by
      have hw1' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
          line (Sum.inl ⟨x, hxP⟩) (Sum.inl ⟨y, hyP⟩) := hw1
      have hw2' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
          line (Sum.inl ⟨a, hLP ha.1⟩) (Sum.inl ⟨c', hL'P hc'.1⟩) := hw2
      rw [← line_eq_of_mem hw1' hd_ac_xy hne, line_eq_of_mem hw2' hd_ac1 hne]
    have ha_xy' : (Sum.inl ⟨a, hLP ha.1⟩ : SpreadCompletion P) ∈
        line (Sum.inl ⟨x, hxP⟩) (Sum.inl ⟨y, hyP⟩) :=
      hline_eq.symm ▸ refl_left _ _
    have ha_xy : a ∈ line x y := ha_xy'
    exact hnot_xy a (by simp) ha_xy
  have hxy_disj_a'c : line x y ∩ line a' c = ∅ := by
    ext w; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hw1, hw2⟩
    have hwP : w ∈ P := hsubP hxP hyP hw1
    obtain ⟨d, rfl⟩ := hd_ac_inr
    have hne : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ≠ Sum.inr d := Sum.inl_ne_inr
    have hline_eq : line (Sum.inl ⟨x, hxP⟩ : SpreadCompletion P) (Sum.inl ⟨y, hyP⟩) =
        line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := by
      have hw1' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
          line (Sum.inl ⟨x, hxP⟩) (Sum.inl ⟨y, hyP⟩) := hw1
      have hw2' : (Sum.inl ⟨w, hwP⟩ : SpreadCompletion P) ∈
          line (Sum.inl ⟨a', hL'P ha'.1⟩) (Sum.inl ⟨c, hLP hc.1⟩) := hw2
      rw [← line_eq_of_mem hw1' hd_ac_xy hne, line_eq_of_mem hw2' hd_ac2 hne]
    have hc_xy' : (Sum.inl ⟨c, hLP hc.1⟩ : SpreadCompletion P) ∈
        line (Sum.inl ⟨x, hxP⟩) (Sum.inl ⟨y, hyP⟩) :=
      hline_eq.symm ▸ refl_right _ _
    have hc_xy : c ∈ line x y := hc_xy'
    exact hnot_xy c (by simp) hc_xy
  refine ⟨y, ⟨hy_eq, hxy_disj_ac', hxy_disj_a'c⟩, ?_⟩
  rintro y' ⟨hy'eq, _, _⟩
  exact Set.singleton_eq_singleton_iff.mp (hy'eq.symm.trans hy_eq)

/-- **Corollary 21.3.5.** Let `L, L'` be two concurrent lines in a Pappian affine liner `X`, and
`a, b, c ∈ L \ L'`, `a', b', c' ∈ L' \ L` be distinct points such that
`line a c' ∩ line a' c = ∅` and `line a b' ∩ line a' b = {x}`. Then there exists a unique point
`y ∈ X` such that `line b c' ∩ line b' c = {y}` and
`line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅`. -/
theorem pappian_affine_parallel_axis (hAff : IsAffine X) (hPap : IsPappian X)
    {L L' : Set X} (hconc : Concurrent L L') {a b c a' b' c' x : X}
    (ha : a ∈ L \ L') (hb : b ∈ L \ L') (hc : c ∈ L \ L')
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ∈ L' \ L) (hb' : b' ∈ L' \ L) (hc' : c' ∈ L' \ L)
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')
    (hac_disj : line a c' ∩ line a' c = ∅)
    (hab_inter : line a b' ∩ line a' b = {x}) :
    ∃! y : X, line b c' ∩ line b' c = {y} ∧
      line x y ∩ line a c' = ∅ ∧ line x y ∩ line a' c = ∅ := by
  obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
  have hoa : o ≠ a := fun h => ha.2 (h ▸ hoL')
  have hob : o ≠ b := fun h => hb.2 (h ▸ hoL')
  have hoc : o ≠ c := fun h => hc.2 (h ▸ hoL')
  obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isAffine hAff
  have h4 : IsLong X 4 := by
    have h4L : (4 : Cardinal.{u}) ≤ #L := by
      have hsub : ({o, a, b, c} : Set X) ⊆ L := by
        rintro w (rfl | rfl | rfl | rfl)
        · exact hoL
        · exact ha.1
        · exact hb.1
        · exact hc.1
      rw [← mk_quad_eq_four hoa hob hoc hab hac hbc]
      exact Cardinal.mk_le_mk_of_subset hsub
    intro S hS
    rw [hbal.mk_line hS, ← hbal.mk_line hconc.1]
    exact h4L
  have hPlay : IsPlayfair X := (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).1
  have hcop : Coplanar L L' := ⟨hconc.1, hconc.2.1, by
    rw [← rank_flatHull, hconc.isPlane_flatHull_union.2]⟩
  exact pappian_playfair_parallel_axis hPlay hPap hcop ha hb hc hab hac hbc ha' hb' hc'
    ha'b' ha'c' hb'c' hac_disj hab_inter

end Section21_3

end Liner
