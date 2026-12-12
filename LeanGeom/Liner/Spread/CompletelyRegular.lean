import LeanGeom.Liner.Spread.Completion
import LeanGeom.Liner.Spread.BiBolyai

/-!
# Completely Regular Liners (Chapter 7, §7.6)

This file defines completely regular liners (Definition 7.6.1) and establishes:
- Characterization: `X` is completely regular iff `X` is regular, para-Playfair, and
  bi-Bolyai (Theorem 7.6.2, with Claims 7.6.3–7.6.7).
- A 4-long liner is completely regular iff it is para-Playfair and bi-Bolyai
  (Corollary 7.6.8).
- Every proaffine regular liner of rank `≠ 3` is completely regular (Theorem 7.6.9).
- Every affine regular liner is completely regular (Corollary 7.6.10).
- If `X` is completely regular and not projective, then `SpreadCompletion X` is
  projective and 3-long (Proposition 7.6.11).
- The spread completion of any 3-long completely regular liner is projective and 3-long
  (Corollary 7.6.12).
-/

universe u

namespace Liner

open scoped Cardinal

variable {X : Type u} [Liner X]

/-- **Definition 7.6.1.** A liner `X` is *completely regular* if `X` is 3-ranked and its
spread completion `SpreadCompletion X` is strongly regular. -/
def IsCompletelyRegular (X : Type u) [Liner X] : Prop :=
  ∃ h3rk : IsKRanked X 3,
    @IsStronglyRegular (SpreadCompletion X) (spreadCompletionLiner h3rk)

/-- The canonical extension of a subset `A ⊆ X` to `SpreadCompletion X`:
`A ∪ {d ∈ ∂X | ∃ L ∈ d, L ⊆ A}`. -/
def spreadBar (A : Set X) : Set (SpreadCompletion X) :=
  (Sum.inl '' A) ∪ (Sum.inr '' {d : Boundary X | ∃ L ∈ d.1, L ⊆ A})

/-- The boundary `∂X` is a flat in `SpreadCompletion X`. -/
theorem isFlat_boundary (h3rk : IsKRanked X 3) :
    letI := spreadCompletionLiner h3rk
    IsFlat (Sum.inr '' (Set.univ : Set (Boundary X)) : Set (SpreadCompletion X)) := by
  let := spreadCompletionLiner h3rk
  intro p hp q hq r hr
  obtain ⟨d₁, -, rfl⟩ := hp
  obtain ⟨d₂, -, rfl⟩ := hq
  rcases r with z | d₃
  · exact False.elim hr
  · exact ⟨d₃, Set.mem_univ _, rfl⟩

/-- If `A` is flat in a 3-ranked liner `X`, then `spreadBar A` is flat in `SpreadCompletion X`. -/
theorem isFlat_spreadBar (h3rk : IsKRanked X 3) {A : Set X} (hA : IsFlat A) :
    letI := spreadCompletionLiner h3rk
    IsFlat (spreadBar A) := by
  let := spreadCompletionLiner h3rk
  intro p hp q hq r hr
  rcases hp with ⟨x, hxA, rfl⟩ | ⟨d₁, ⟨L₁, hL₁, hL₁A⟩, rfl⟩
  · rcases hq with ⟨y, hyA, rfl⟩ | ⟨d₂, ⟨L₂, hL₂, hL₂A⟩, rfl⟩
    · rcases r with z | d₃
      · exact Or.inl ⟨z, hA x hxA y hyA hr, rfl⟩
      · refine Or.inr ⟨d₃, ⟨line x y, hr, fun w hw => hA x hxA y hyA hw⟩, rfl⟩
    · rcases r with z | d₃
      · rcases hr with rfl | hxz
        · exact Or.inl ⟨x, hxA, rfl⟩
        · have hpar : IsParallel (line x z) L₂ := ((d₂.parallelClass_eq hL₂).symm ▸ hxz).2
          have hsub : line x z ⊆ A :=
            Set.Subset.trans (hpar.1 x (refl_left x z))
              (flatHull_minimal hA (Set.insert_subset hxA hL₂A))
          exact Or.inl ⟨z, hsub (refl_right x z), rfl⟩
      · have hd : d₃ = d₂ := hr
        exact Or.inr ⟨d₃, hd ▸ ⟨L₂, hL₂, hL₂A⟩, rfl⟩
  · rcases hq with ⟨y, hyA, rfl⟩ | ⟨d₂, ⟨L₂, hL₂, hL₂A⟩, rfl⟩
    · rcases r with z | d₃
      · rcases hr with rfl | hzy
        · exact Or.inl ⟨z, hyA, rfl⟩
        · have hpar : IsParallel (line z y) L₁ := ((d₁.parallelClass_eq hL₁).symm ▸ hzy).2
          have hsub : line z y ⊆ A :=
            Set.Subset.trans (hpar.1 y (refl_right z y))
              (flatHull_minimal hA (Set.insert_subset hyA hL₁A))
          exact Or.inl ⟨z, hsub (refl_left z y), rfl⟩
      · have hd : d₁ = d₃ := hr
        exact Or.inr ⟨d₃, hd ▸ ⟨L₁, hL₁, hL₁A⟩, rfl⟩
    · rcases r with z | d₃
      · exact False.elim hr
      · obtain ⟨x, hxL₁, -, -, -⟩ := (d₁.isSpread.1 L₁ hL₁).exists_two_ne
        obtain ⟨L₂', ⟨hL₂', hxL₂'⟩, _⟩ := d₂.existsUnique_line x
        obtain ⟨L₃', ⟨hL₃', hxL₃'⟩, _⟩ := d₃.existsUnique_line x
        have hpar₂ : IsParallel L₂' L₂ := ((d₂.parallelClass_eq hL₂).symm ▸ hL₂').2
        have hL₂'A : L₂' ⊆ A :=
          Set.Subset.trans (hpar₂.1 x hxL₂')
            (flatHull_minimal hA (Set.insert_subset (hL₁A hxL₁) hL₂A))
        have hL₃'sub : L₃' ⊆ flatHull (L₁ ∪ L₂') :=
          hr L₁ hL₁ L₃' hL₃' L₂' hL₂' ⟨x, ⟨hxL₁, hxL₃'⟩, hxL₂'⟩
        have hL₃'A : L₃' ⊆ A :=
          Set.Subset.trans hL₃'sub (flatHull_minimal hA (Set.union_subset hL₁A hL₂'A))
        exact Or.inr ⟨d₃, ⟨L₃', hL₃', hL₃'A⟩, rfl⟩

/-- For any flat `A` in a 3-ranked liner `X`, the flat hull of `Sum.inl '' A` in
`SpreadCompletion X` equals `spreadBar A`. -/
theorem spreadCompletion_flatHull_inl_image (h3rk : IsKRanked X 3) {A : Set X} (hA : IsFlat A) :
    letI := spreadCompletionLiner h3rk
    flatHull (Sum.inl '' A : Set (SpreadCompletion X)) = spreadBar A := by
  let := spreadCompletionLiner h3rk
  refine Set.Subset.antisymm
    (flatHull_minimal (isFlat_spreadBar h3rk hA) Set.subset_union_left) ?_
  rintro p (⟨x, hxA, rfl⟩ | ⟨d, ⟨L, hLd, hLA⟩, rfl⟩)
  · exact subset_flatHull _ ⟨x, hxA, rfl⟩
  · obtain ⟨u, huL, v, hvL, huv⟩ := (d.isSpread.1 L hLd).exists_two_ne
    have hmem : (Sum.inr d : SpreadCompletion X) ∈ line (Sum.inl u) (Sum.inl v) := by
      change line u v ∈ d.1
      exact ((d.isSpread.1 L hLd).line_eq huL hvL huv).symm ▸ hLd
    exact (isFlat_flatHull _) (Sum.inl u)
      (subset_flatHull _ (Set.mem_image_of_mem Sum.inl (hLA huL)))
      (Sum.inl v)
      (subset_flatHull _ (Set.mem_image_of_mem Sum.inl (hLA hvL))) hmem

/-- **Claim 7.6.3.** Every completely regular liner is regular. -/
theorem isRegular_of_isCompletelyRegular (hCR : IsCompletelyRegular X) : IsRegular X := by
  obtain ⟨h3rk, hSR⟩ := hCR
  let := spreadCompletionLiner h3rk
  have hProj : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hSR
  intro A hA o hoA b hbA
  have hbo : b ≠ o := fun h => hbA (h ▸ hoA)
  refine Set.Subset.antisymm ?_ (lineUnion_line_subset_flatHull_insert hoA)
  intro z hz
  by_cases hzA : z ∈ A
  · exact mem_lineUnion.mpr ⟨z, hzA, o, refl_left o b, refl_left z o⟩
  by_cases hzob : z ∈ line o b
  · exact mem_lineUnion.mpr ⟨o, hoA, z, hzob, refl_right o z⟩
  have hz_bar : (Sum.inl z : SpreadCompletion X) ∈
      flatHull (insert (Sum.inl b) (spreadBar A)) := by
    have hsub : Sum.inl '' insert b A ⊆ insert (Sum.inl b) (spreadBar A) := by
      rintro _ ⟨w, rfl | hwA, rfl⟩
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Or.inl ⟨w, hwA, rfl⟩)
    have hflat_pre : IsFlat (Sum.inl ⁻¹' flatHull (insert (Sum.inl b) (spreadBar A))) :=
      fun u hu v hv w hw => (isFlat_flatHull _) (Sum.inl u) hu (Sum.inl v) hv hw
    exact flatHull_minimal hflat_pre
      (fun w hw => subset_flatHull _ (hsub ⟨w, hw, rfl⟩)) hz
  have hb_not_bar : (Sum.inl b : SpreadCompletion X) ∉ spreadBar A := by
    rintro (⟨w, hwA, h⟩ | ⟨_, _, h⟩)
    · exact hbA (Sum.inl.inj h ▸ hwA)
    · exact Sum.inr_ne_inl h
  have hSR_eq := hSR (spreadBar A) (isFlat_spreadBar h3rk hA)
    ⟨Sum.inl o, Or.inl ⟨o, hoA, rfl⟩⟩ (Sum.inl b) hb_not_bar
  rw [hSR_eq] at hz_bar
  obtain ⟨a, ha_bar, _, rfl, hzab⟩ := mem_lineUnion.mp hz_bar
  rcases ha_bar with ⟨x, hxA, rfl⟩ | ⟨d, ⟨M, hMd, hMA⟩, rfl⟩
  · exact mem_lineUnion.mpr ⟨x, hxA, b, refl_right o b, hzab⟩
  · obtain ⟨L₀, ⟨hL₀d, hoL₀⟩, _⟩ := d.existsUnique_line o
    have hL₀_par : IsParallel L₀ M := ((d.parallelClass_eq hMd).symm ▸ hL₀d).2
    have hL₀A : L₀ ⊆ A :=
      Set.Subset.trans (hL₀_par.1 o hoL₀) (flatHull_minimal hA (Set.insert_subset hoA hMA))
    have hob_not : line o b ∉ parallelClass L₀ := by
      intro hmem
      have hpar : IsParallel (line o b) L₀ := hmem.2
      have hsub : line o b ⊆ A :=
        Set.Subset.trans (hpar.1 o (refl_left o b))
          (flatHull_minimal hA (Set.insert_subset hoA hL₀A))
      exact hbA (hsub (refl_right o b))
    have h3 : (3 : Cardinal.{u}) ≤ #(line o b) :=
      three_le_mk_of_not_mem_parallelClass h3rk (d.isSpreadingLine_of_mem hL₀d)
        ⟨o, b, hbo.symm, rfl⟩ hob_not
    obtain ⟨y, hy_ob, hyo, hyb⟩ := exists_third_point_of_three_le_mk h3
    have hP_plane : IsPlane (flatHull ({Sum.inl o, Sum.inr d, Sum.inl b} :
        Set (SpreadCompletion X))) := by
      have hline_od : IsLine (line (Sum.inl o : SpreadCompletion X) (Sum.inr d)) :=
        ⟨Sum.inl o, Sum.inr d, Sum.inl_ne_inr, rfl⟩
      have hb_not : (Sum.inl b : SpreadCompletion X) ∉ line (Sum.inl o) (Sum.inr d) := by
        rintro (h | h)
        · exact hbo h.symm
        · exact hob_not ((d.parallelClass_eq hL₀d).symm ▸ h)
      have hEq : flatHull ({Sum.inl o, Sum.inr d, Sum.inl b} : Set (SpreadCompletion X)) =
          flatHull (insert (Sum.inl b) (line (Sum.inl o) (Sum.inr d))) := by
        refine Set.Subset.antisymm ?_ ?_
        · refine flatHull_minimal (isFlat_flatHull _) ?_
          rintro p (rfl | rfl | rfl)
          · exact subset_flatHull _ (Set.mem_insert_of_mem _
              (refl_left (Sum.inl o : SpreadCompletion X) (Sum.inr d)))
          · exact subset_flatHull _ (Set.mem_insert_of_mem _
              (refl_right (Sum.inl o : SpreadCompletion X) (Sum.inr d)))
          · exact subset_flatHull _ (Set.mem_insert _ _)
        · refine flatHull_minimal (isFlat_flatHull _) ?_
          rintro p (rfl | hp)
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
          · exact (isFlat_flatHull _) (Sum.inl o) (subset_flatHull _ (Set.mem_insert _ _))
              (Sum.inr d) (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hp
      rw [hEq]
      exact isPlane_flatHull_insert hline_od hb_not
    have hyz_ne : (Sum.inl y : SpreadCompletion X) ≠ Sum.inl z :=
      fun h => hzob (Sum.inl.inj h ▸ hy_ob)
    have hsub_yz : line (Sum.inl y : SpreadCompletion X) (Sum.inl z) ⊆
        flatHull ({Sum.inl o, Sum.inr d, Sum.inl b} : Set (SpreadCompletion X)) :=
      (isFlat_flatHull _) (Sum.inl y)
        ((isFlat_flatHull _) (Sum.inl o) (subset_flatHull _ (Set.mem_insert _ _))
          (Sum.inl b) (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
          (show (Sum.inl y : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inl b) from hy_ob))
        (Sum.inl z)
        ((isFlat_flatHull _) (Sum.inr d)
          (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
          (Sum.inl b) (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
          hzab)
    have hsub_od : line (Sum.inl o : SpreadCompletion X) (Sum.inr d) ⊆
        flatHull ({Sum.inl o, Sum.inr d, Sum.inl b} : Set (SpreadCompletion X)) :=
      (isFlat_flatHull _) (Sum.inl o) (subset_flatHull _ (Set.mem_insert _ _))
        (Sum.inr d) (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    obtain ⟨p, hp_yz, hp_od⟩ := hProj.inter_nonempty_of_subset_plane hP_plane
      ⟨Sum.inl y, Sum.inl z, hyz_ne, rfl⟩ ⟨Sum.inl o, Sum.inr d, Sum.inl_ne_inr, rfl⟩
      hsub_yz hsub_od
    rcases p with x | d'
    · have hxL₀ : x ∈ L₀ := by
        rcases hp_od with rfl | hox
        · exact hoL₀
        · obtain ⟨N, _, hN⟩ := d.existsUnique_line o
          have heq : line o x = L₀ :=
            (hN (line o x) ⟨hox, refl_left o x⟩).trans (hN L₀ ⟨hL₀d, hoL₀⟩).symm
          exact heq ▸ refl_right o x
      have hyx : y ≠ x := by
        rintro rfl
        have h1 : line o y = line o b := line_eq_of_mem (refl_left o b) hy_ob hyo.symm
        have h2 : line o y = L₀ := (d.isSpread.1 L₀ hL₀d).line_eq hoL₀ hxL₀ hyo.symm
        exact hob_not (h1 ▸ h2.symm ▸ (d.parallelClass_eq hL₀d).symm ▸ hL₀d)
      have hzyx : z ∈ line x y := line_comm x y ▸ mem_line_right_of_mem hp_yz hyx
      exact mem_lineUnion.mpr ⟨x, hL₀A hxL₀, y, hy_ob, hzyx⟩
    · exfalso
      have hd'd : d' = d := hp_od
      subst d'
      have h1 : line y z ∈ d.1 := hp_yz
      have h2 : line z b ∈ d.1 := by
        rcases hzab with hzb | hzb
        · exact absurd hzb.symm (fun h => hzob (h ▸ refl_right o b))
        · exact hzb
      obtain ⟨N, _, hN⟩ := d.existsUnique_line z
      have heq : line y z = line z b :=
        (hN (line y z) ⟨h1, refl_right y z⟩).trans (hN (line z b) ⟨h2, refl_left z b⟩).symm
      have hbz : b ∈ line y z := heq ▸ refl_right z b
      have hby_ne : b ≠ y := hyb.symm
      have hzb_line : z ∈ line o b := by
        have h1' : line b y = line y z := line_eq_of_mem hbz (refl_left y z) hby_ne
        have h2' : line b y = line o b := line_eq_of_mem (refl_right o b) hy_ob hby_ne
        rw [← h2', h1']
        exact refl_right y z
      exact hzob hzb_line

/-- **Claim 7.6.4.** Every completely regular liner is para-Playfair. -/
theorem isParaPlayfair_of_isCompletelyRegular (hCR : IsCompletelyRegular X) :
    IsParaPlayfair X := by
  have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
  obtain ⟨h3rk, hSR⟩ := hCR
  let := spreadCompletionLiner h3rk
  have hProj : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hSR
  intro P₀ L Λ hP₀ hL hΛ hLP₀ hΛP₀ hdisj x ⟨hxP₀, hxL⟩
  obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
  obtain ⟨c, hcΛ, d, hdΛ, hcd⟩ := hΛ.exists_two_ne
  have hL_bar : IsLine (line (Sum.inl a : SpreadCompletion X) (Sum.inl b)) :=
    ⟨Sum.inl a, Sum.inl b, fun h => hab (Sum.inl.inj h), rfl⟩
  have hΛ_bar : IsLine (line (Sum.inl c : SpreadCompletion X) (Sum.inl d)) :=
    ⟨Sum.inl c, Sum.inl d, fun h => hcd (Sum.inl.inj h), rfl⟩
  have hP₀_bar : IsPlane (spreadBar P₀) := by
    obtain ⟨u, v, w, huv, hnot, hP₀_eq⟩ := (isPlane_iff_exists_triple h3rk P₀).mp hP₀
    have hEq : flatHull ({Sum.inl u, Sum.inl v, Sum.inl w} : Set (SpreadCompletion X)) =
        spreadBar P₀ := by
      have h1 : flatHull (Sum.inl '' P₀ : Set (SpreadCompletion X)) = spreadBar P₀ :=
        spreadCompletion_flatHull_inl_image h3rk hP₀.1
      rw [← h1]
      refine Set.Subset.antisymm ?_ ?_
      · refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro _ (rfl | rfl | rfl)
        · exact subset_flatHull _ (Set.mem_image_of_mem Sum.inl
            (hP₀_eq ▸ subset_flatHull _ (Set.mem_insert _ _)))
        · exact subset_flatHull _ (Set.mem_image_of_mem Sum.inl
            (hP₀_eq ▸ subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        · exact subset_flatHull _ (Set.mem_image_of_mem Sum.inl
            (hP₀_eq ▸ subset_flatHull _
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
      · refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro _ ⟨z, hzP₀, rfl⟩
        have hflat_pre : IsFlat (Sum.inl ⁻¹' flatHull ({Sum.inl u, Sum.inl v, Sum.inl w} :
            Set (SpreadCompletion X))) := fun p hp q hq r hr =>
          (isFlat_flatHull _) (Sum.inl p) hp (Sum.inl q) hq hr
        exact flatHull_minimal hflat_pre (by
          rintro p (rfl | rfl | rfl)
          · exact subset_flatHull _ (Set.mem_insert _ _)
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
          · exact subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
          (hP₀_eq ▸ hzP₀)
    rw [← hEq]
    have hEq2 : flatHull ({Sum.inl u, Sum.inl v, Sum.inl w} : Set (SpreadCompletion X)) =
        flatHull (insert (Sum.inl w) (line (Sum.inl u) (Sum.inl v))) := by
      refine Set.Subset.antisymm ?_ ?_
      · refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro _ (rfl | rfl | rfl)
        · exact subset_flatHull _ (Set.mem_insert_of_mem _
            (refl_left (Sum.inl u : SpreadCompletion X) (Sum.inl v)))
        · exact subset_flatHull _ (Set.mem_insert_of_mem _
            (refl_right (Sum.inl u : SpreadCompletion X) (Sum.inl v)))
        · exact subset_flatHull _ (Set.mem_insert _ _)
      · refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro _ (rfl | hp)
        · exact subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
        · exact (isFlat_flatHull _) (Sum.inl u) (subset_flatHull _ (Set.mem_insert _ _))
            (Sum.inl v) (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hp
    rw [hEq2]
    exact isPlane_flatHull_insert ⟨Sum.inl u, Sum.inl v, fun h => huv (Sum.inl.inj h), rfl⟩ hnot
  have hL_sub : line (Sum.inl a : SpreadCompletion X) (Sum.inl b) ⊆ spreadBar P₀ :=
    (isFlat_spreadBar h3rk hP₀.1) (Sum.inl a) (Or.inl ⟨a, hLP₀ haL, rfl⟩)
      (Sum.inl b) (Or.inl ⟨b, hLP₀ hbL, rfl⟩)
  have hΛ_sub : line (Sum.inl c : SpreadCompletion X) (Sum.inl d) ⊆ spreadBar P₀ :=
    (isFlat_spreadBar h3rk hP₀.1) (Sum.inl c) (Or.inl ⟨c, hΛP₀ hcΛ, rfl⟩)
      (Sum.inl d) (Or.inl ⟨d, hΛP₀ hdΛ, rfl⟩)
  obtain ⟨p, hpL, hpΛ⟩ :=
      hProj.inter_nonempty_of_subset_plane hP₀_bar hL_bar hΛ_bar hL_sub hΛ_sub
  rcases p with z | dir
  · exfalso
    have hzL : z ∈ L := (hL.line_eq haL hbL hab) ▸ hpL
    have hzΛ : z ∈ Λ := (hΛ.line_eq hcΛ hdΛ hcd) ▸ hpΛ
    exact Set.disjoint_left.mp hdisj hzL hzΛ
  · have hL_in : L ∈ dir.1 := (hL.line_eq haL hbL hab) ▸ hpL
    have hL_sp : IsSpreadingLine L := dir.isSpreadingLine_of_mem hL_in
    obtain ⟨Lx, ⟨hLx_in, hxLx⟩, hLx_uniq⟩ := dir.existsUnique_line x
    have hLx_par : IsParallel Lx L := ((dir.parallelClass_eq hL_in).symm ▸ hLx_in).2
    have hLx_mem : Lx ∈ parallelLines P₀ L x := by
      refine ⟨dir.isSpread.1 Lx hLx_in, hxLx, fun z hz => ⟨?_, fun hzL => ?_⟩⟩
      · exact flatHull_minimal hP₀.1 (Set.insert_subset hxP₀ hLP₀) (hLx_par.1 x hxLx hz)
      · have heq : Lx = L := (isParallel_iff_eq_of_inter_nonempty
          (isFlat_of_isLine (dir.isSpread.1 Lx hLx_in)) (isFlat_of_isLine hL) ⟨z, hz, hzL⟩).mp
          hLx_par
        exact hxL (heq ▸ hxLx)
    refine ⟨Lx, hLx_mem, fun L' hL' => ?_⟩
    have hU : L' ∪ L ⊆ P₀ := Set.union_subset (fun z hz => (hL'.2.2 hz).1) hLP₀
    have hpar : IsParallel L' L :=
      (isParallel_lines_iff h3rk hL'.1 hL).mpr
        ⟨hP₀.2 ▸ rank_mono hU, Or.inr (parallelLines.inter_eq_empty hL')⟩
    exact hLx_uniq L' ⟨(dir.parallelClass_eq hL_in) ▸ ⟨hL'.1, hpar⟩, hL'.2.1⟩

/-- **Claim 7.6.5.** Every completely regular liner is bi-Bolyai. -/
theorem isBiBolyai_of_isCompletelyRegular (hCR : IsCompletelyRegular X) : IsBiBolyai X := by
  have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
  have hPP : IsParaPlayfair X := isParaPlayfair_of_isCompletelyRegular hCR
  have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isParaPlayfair hPP)
  obtain ⟨h3rk, hSR⟩ := hCR
  let := spreadCompletionLiner h3rk
  have hProj : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hSR
  intro A B hAB hAB_B hB_B L hL hL_sub
  have hA_sp : IsSpreadingLine A := ((spreadingLine_tfae hPA hReg hAB.1).out 2 1).mp hAB_B
  have hB_sp : IsSpreadingLine B := ((spreadingLine_tfae hPA hReg hAB.2.1).out 2 1).mp hB_B
  let a : Boundary X := Boundary.ofSpreading hA_sp
  let b : Boundary X := Boundary.ofSpreading hB_sp
  have hab : a ≠ b := by
    intro h
    have hB_in : B ∈ parallelClass A := by
      have : parallelClass B = parallelClass A := congrArg Subtype.val h.symm
      exact this ▸ mem_parallelClass_self hAB.2.1
    obtain ⟨o, ⟨hoA, hoB⟩, _⟩ := hAB.2.2
    exact hAB.ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hAB.2.1)
      (isFlat_of_isLine hAB.1) ⟨o, hoB, hoA⟩).mp hB_in.2).symm
  have hP : IsPlane (flatHull (A ∪ B)) := hAB.isPlane_flatHull_union
  obtain ⟨o, ⟨hoA, hoB⟩, _⟩ := hAB.2.2
  have hP_bar : IsPlane (spreadBar (flatHull (A ∪ B))) := by
    have hEq : spreadBar (flatHull (A ∪ B)) =
        flatHull (insert (Sum.inl o) (line (Sum.inr a : SpreadCompletion X) (Sum.inr b))) := by
      refine Set.Subset.antisymm ?_ ?_
      · rw [← spreadCompletion_flatHull_inl_image h3rk hP.1]
        refine flatHull_minimal (isFlat_flatHull _) ?_
        rintro _ ⟨z, hz, rfl⟩
        have hflat_pre : IsFlat (Sum.inl ⁻¹' flatHull (insert (Sum.inl o)
            (line (Sum.inr a : SpreadCompletion X) (Sum.inr b)))) := fun p hp q hq r hr =>
          (isFlat_flatHull _) (Sum.inl p) hp (Sum.inl q) hq hr
        refine flatHull_minimal hflat_pre ?_ hz
        rintro w (hwA | hwB)
        · have hw_mem : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inr a) := by
            by_cases how : o = w
            · exact Or.inl how
            · exact Or.inr ((hAB.1.line_eq hoA hwA how).symm ▸ Boundary.mem_ofSpreading hA_sp)
          exact (isFlat_flatHull _) (Sum.inl o) (subset_flatHull _ (Set.mem_insert _ _))
            (Sum.inr a) (subset_flatHull _ (Set.mem_insert_of_mem _
              (refl_left (Sum.inr a : SpreadCompletion X) (Sum.inr b)))) hw_mem
        · have hw_mem : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl o) (Sum.inr b) := by
            by_cases how : o = w
            · exact Or.inl how
            · exact Or.inr ((hAB.2.1.line_eq hoB hwB how).symm ▸ Boundary.mem_ofSpreading hB_sp)
          exact (isFlat_flatHull _) (Sum.inl o) (subset_flatHull _ (Set.mem_insert _ _))
            (Sum.inr b) (subset_flatHull _ (Set.mem_insert_of_mem _
              (refl_right (Sum.inr a : SpreadCompletion X) (Sum.inr b)))) hw_mem
      · refine flatHull_minimal (isFlat_spreadBar h3rk hP.1) ?_
        rintro _ (rfl | hp)
        · exact Or.inl ⟨o, subset_flatHull _ (Or.inl hoA), rfl⟩
        · exact (isFlat_spreadBar h3rk hP.1) (Sum.inr a)
            (Or.inr ⟨a, ⟨A, Boundary.mem_ofSpreading hA_sp,
              Set.Subset.trans Set.subset_union_left (subset_flatHull _)⟩, rfl⟩)
            (Sum.inr b)
            (Or.inr ⟨b, ⟨B, Boundary.mem_ofSpreading hB_sp,
              Set.Subset.trans Set.subset_union_right (subset_flatHull _)⟩, rfl⟩) hp
    rw [hEq]
    exact isPlane_flatHull_insert ⟨Sum.inr a, Sum.inr b, fun h => hab (Sum.inr.inj h), rfl⟩
      (fun h => False.elim h)
  obtain ⟨u, huL, v, hvL, huv⟩ := hL.exists_two_ne
  have hL_bar : IsLine (line (Sum.inl u : SpreadCompletion X) (Sum.inl v)) :=
    ⟨Sum.inl u, Sum.inl v, fun h => huv (Sum.inl.inj h), rfl⟩
  have hL_sub_bar : line (Sum.inl u : SpreadCompletion X) (Sum.inl v) ⊆
      spreadBar (flatHull (A ∪ B)) :=
    (isFlat_spreadBar h3rk hP.1) (Sum.inl u) (Or.inl ⟨u, hL_sub huL, rfl⟩)
      (Sum.inl v) (Or.inl ⟨v, hL_sub hvL, rfl⟩)
  have hab_sub_bar : line (Sum.inr a : SpreadCompletion X) (Sum.inr b) ⊆
      spreadBar (flatHull (A ∪ B)) :=
    (isFlat_spreadBar h3rk hP.1) (Sum.inr a)
      (Or.inr ⟨a, ⟨A, Boundary.mem_ofSpreading hA_sp,
        Set.Subset.trans Set.subset_union_left (subset_flatHull _)⟩, rfl⟩)
      (Sum.inr b)
      (Or.inr ⟨b, ⟨B, Boundary.mem_ofSpreading hB_sp,
        Set.Subset.trans Set.subset_union_right (subset_flatHull _)⟩, rfl⟩)
  obtain ⟨p, hp_ab, hp_L⟩ := hProj.inter_nonempty_of_subset_plane hP_bar
    ⟨Sum.inr a, Sum.inr b, fun h => hab (Sum.inr.inj h), rfl⟩ hL_bar hab_sub_bar hL_sub_bar
  rcases p with z | c
  · exact False.elim hp_ab
  · have hL_in_c : L ∈ c.1 := (hL.line_eq huL hvL huv) ▸ hp_L
    exact ((spreadingLine_tfae hPA hReg hL).out 1 2).mp (c.isSpreadingLine_of_mem hL_in_c)

/-- **Theorem 7.6.2.** A liner `X` is completely regular if and only if `X` is regular,
para-Playfair, and bi-Bolyai. -/
theorem isCompletelyRegular_iff :
    IsCompletelyRegular X ↔ IsRegular X ∧ IsParaPlayfair X ∧ IsBiBolyai X := by
  constructor
  · intro hCR
    exact ⟨isRegular_of_isCompletelyRegular hCR,
      isParaPlayfair_of_isCompletelyRegular hCR,
      isBiBolyai_of_isCompletelyRegular hCR⟩
  · rintro ⟨hReg, hPP, hBB⟩
    have hProreg : IsProregular X := (isProregular_and_isWeaklyRegular_of_isRegular hReg).1
    have hRk : IsRanked X := (isRanked_and_hasExchange_of_isProregular hProreg).1
    have h3rk : IsKRanked X 3 := hRk.isKRanked 3
    have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isParaPlayfair hPP)
    have hWM : IsWeaklyModular X := fun _ _ hA hB hAB =>
      isModularPair_of_isWeaklyRegular_of_isRanked
        (isProregular_and_isWeaklyRegular_of_isRegular hReg).2 hRk hA hB hAB
    refine ⟨h3rk, ?_⟩
    let := spreadCompletionLiner h3rk
    refine ((projective_tfae (X := SpreadCompletion X)).out 1 5).mp ?_
    intro P₀ A hP₀ hA hAP₀ x₀ ⟨_, _⟩
    rw [nonpos_iff_eq_zero, Cardinal.mk_eq_zero_iff]
    refine ⟨fun ⟨B, hB_mem⟩ => ?_⟩
    have hB : IsLine B := hB_mem.1
    have hBP₀ : B ⊆ P₀ := fun z hz => (hB_mem.2.2 hz).1
    have hAB_disj : A ∩ B = ∅ := Set.inter_comm B A ▸ parallelLines.inter_eq_empty hB_mem
    obtain ⟨S, hP₀_sub, hS_mk⟩ := exists_set_mk_eq_rank P₀
    rw [hP₀.2] at hS_mk
    obtain ⟨⟨a, haS⟩⟩ : Nonempty S :=
      Cardinal.mk_ne_zero_iff.mp (by rw [hS_mk]; norm_num)
    have hS1 : #(S \ {a} : Set (SpreadCompletion X)) = 2 :=
      mk_sdiff_singleton_eq (n := 2) haS (by norm_num; exact hS_mk)
    obtain ⟨b, c, _, hS1_eq⟩ := exists_pair_eq_of_two_le_mk_lt_three
      (by rw [hS1]) (by rw [hS1]; norm_num)
    have hS_eq : S = ({a, b, c} : Set (SpreadCompletion X)) := by
      ext w
      by_cases hwa : w = a
      · simp [hwa, haS]
      · have hw : w ∈ S \ {a} ↔ w ∈ ({b, c} : Set (SpreadCompletion X)) := by
          rw [hS1_eq]
        simpa [hwa] using hw
    rw [hS_eq] at hP₀_sub
    have hrank_line_le : ∀ p q : SpreadCompletion X, rank (line p q) ≤ 2 := fun p q =>
      (rank_le_mk_of_subset_flatHull (flatHull_pair p q ▸ subset_rfl)).trans (mk_pair_le_two p q)
    -- Claim 7.6.6: if `{a, b, c}` meets `X`, then `P₀ ⊆ spreadBar P` for some plane `P` in `X`.
    have hclaim_6 : (∃ x : X, Sum.inl x ∈ ({a, b, c} : Set (SpreadCompletion X))) →
        ∃ P : Set X, IsPlane P ∧ P₀ ⊆ spreadBar P := by
      rintro ⟨x₁, hx₁⟩
      have hex_perm : ∃ (x : X) (p q : SpreadCompletion X),
          ({a, b, c} : Set (SpreadCompletion X)) = {Sum.inl x, p, q} := by
        rcases hx₁ with rfl | rfl | rfl
        · exact ⟨x₁, b, c, rfl⟩
        · exact ⟨x₁, a, c, by ext w; simp; tauto⟩
        · exact ⟨x₁, a, b, by ext w; simp; tauto⟩
      obtain ⟨x, p, q, hperm⟩ := hex_perm
      have hP₀_sub' : P₀ ⊆ flatHull ({Sum.inl x, p, q} : Set (SpreadCompletion X)) :=
        hperm ▸ hP₀_sub
      rcases p with y | d₁ <;> rcases q with z | d₂
      · -- Case: 3 points in `X`
        have hP : IsPlane (flatHull ({x, y, z} : Set X)) := by
          have hxy : x ≠ y := by
            rintro rfl
            have hsub : ({Sum.inl x, Sum.inl x, Sum.inl z} : Set (SpreadCompletion X)) ⊆
                line (Sum.inl x) (Sum.inl z) := by
              rintro _ (rfl | rfl | rfl)
              · exact refl_left (Sum.inl x : SpreadCompletion X) (Sum.inl z)
              · exact refl_left (Sum.inl x : SpreadCompletion X) (Sum.inl z)
              · exact refl_right (Sum.inl x : SpreadCompletion X) (Sum.inl z)
            have hle : rank P₀ ≤ 2 :=
              (rank_mono (hP₀_sub'.trans (flatHull_minimal (isFlat_line _ _) hsub))).trans
                (hrank_line_le _ _)
            exact absurd (hP₀.2 ▸ hle) (by norm_num)
          have hz_not : z ∉ line x y := by
            intro hz
            have hsub : ({Sum.inl x, Sum.inl y, Sum.inl z} : Set (SpreadCompletion X)) ⊆
                line (Sum.inl x) (Sum.inl y) := by
              rintro _ (rfl | rfl | rfl)
              · exact refl_left (Sum.inl x : SpreadCompletion X) (Sum.inl y)
              · exact refl_right (Sum.inl x : SpreadCompletion X) (Sum.inl y)
              · exact hz
            have hle : rank P₀ ≤ 2 :=
              (rank_mono (hP₀_sub'.trans (flatHull_minimal (isFlat_line _ _) hsub))).trans
                (hrank_line_le _ _)
            exact absurd (hP₀.2 ▸ hle) (by norm_num)
          have hEq : flatHull ({x, y, z} : Set X) = flatHull (insert z (line x y)) := by
            refine Set.Subset.antisymm ?_ ?_
            · refine flatHull_minimal (isFlat_flatHull _) ?_
              rintro _ (rfl | rfl | rfl)
              · exact subset_flatHull _ (Set.mem_insert_of_mem _ (refl_left _ y))
              · exact subset_flatHull _ (Set.mem_insert_of_mem _ (refl_right x _))
              · exact subset_flatHull _ (Set.mem_insert _ _)
            · refine flatHull_minimal (isFlat_flatHull _) ?_
              rintro _ (rfl | hp)
              · exact subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
              · exact (isFlat_flatHull _) x (subset_flatHull _ (Set.mem_insert _ _))
                  y (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) hp
          rw [hEq]
          exact isPlane_flatHull_insert ⟨x, y, hxy, rfl⟩ hz_not
        refine ⟨flatHull ({x, y, z} : Set X), hP,
          hP₀_sub'.trans (flatHull_minimal (isFlat_spreadBar h3rk hP.1) ?_)⟩
        rintro _ (rfl | rfl | rfl)
        · exact Or.inl ⟨x, subset_flatHull _ (Set.mem_insert _ _), rfl⟩
        · exact Or.inl ⟨y, subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), rfl⟩
        · exact Or.inl ⟨z, subset_flatHull _
            (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)), rfl⟩
      · -- Case: `x, y ∈ X`, `d₂ ∈ ∂X`
        obtain ⟨C, ⟨hCd₂, hxC⟩, _⟩ := d₂.existsUnique_line x
        have hyC : y ∉ C := by
          intro hy
          have hsub : ({Sum.inl x, Sum.inl y, Sum.inr d₂} : Set (SpreadCompletion X)) ⊆
              line (Sum.inl x) (Sum.inr d₂) := by
            rintro _ (rfl | rfl | rfl)
            · exact refl_left (Sum.inl x : SpreadCompletion X) (Sum.inr d₂)
            · by_cases hxy : x = y
              · exact Or.inl hxy
              · exact Or.inr (((d₂.isSpread.1 C hCd₂).line_eq hxC hy hxy).symm ▸ hCd₂)
            · exact refl_right (Sum.inl x : SpreadCompletion X) (Sum.inr d₂)
          have hle : rank P₀ ≤ 2 :=
            (rank_mono (hP₀_sub'.trans (flatHull_minimal (isFlat_line _ _) hsub))).trans
              (hrank_line_le _ _)
          exact absurd (hP₀.2 ▸ hle) (by norm_num)
        have hP : IsPlane (flatHull (insert y C)) :=
          isPlane_flatHull_insert (d₂.isSpread.1 C hCd₂) hyC
        refine ⟨flatHull (insert y C), hP,
          hP₀_sub'.trans (flatHull_minimal (isFlat_spreadBar h3rk hP.1) ?_)⟩
        rintro _ (rfl | rfl | rfl)
        · exact Or.inl ⟨x, subset_flatHull _ (Set.mem_insert_of_mem y hxC), rfl⟩
        · exact Or.inl ⟨y, subset_flatHull _ (Set.mem_insert y C), rfl⟩
        · exact Or.inr ⟨d₂, ⟨C, hCd₂,
            Set.Subset.trans (Set.subset_insert y C) (subset_flatHull _)⟩, rfl⟩
      · -- Case: `x, z ∈ X`, `d₁ ∈ ∂X`
        obtain ⟨C, ⟨hCd₁, hxC⟩, _⟩ := d₁.existsUnique_line x
        have hzC : z ∉ C := by
          intro hz
          have hsub : ({Sum.inl x, Sum.inr d₁, Sum.inl z} : Set (SpreadCompletion X)) ⊆
              line (Sum.inl x) (Sum.inr d₁) := by
            rintro _ (rfl | rfl | rfl)
            · exact refl_left (Sum.inl x : SpreadCompletion X) (Sum.inr d₁)
            · exact refl_right (Sum.inl x : SpreadCompletion X) (Sum.inr d₁)
            · by_cases hxz : x = z
              · exact Or.inl hxz
              · exact Or.inr (((d₁.isSpread.1 C hCd₁).line_eq hxC hz hxz).symm ▸ hCd₁)
          have hle : rank P₀ ≤ 2 :=
            (rank_mono (hP₀_sub'.trans (flatHull_minimal (isFlat_line _ _) hsub))).trans
              (hrank_line_le _ _)
          exact absurd (hP₀.2 ▸ hle) (by norm_num)
        have hP : IsPlane (flatHull (insert z C)) :=
          isPlane_flatHull_insert (d₁.isSpread.1 C hCd₁) hzC
        refine ⟨flatHull (insert z C), hP,
          hP₀_sub'.trans (flatHull_minimal (isFlat_spreadBar h3rk hP.1) ?_)⟩
        rintro _ (rfl | rfl | rfl)
        · exact Or.inl ⟨x, subset_flatHull _ (Set.mem_insert_of_mem z hxC), rfl⟩
        · exact Or.inr ⟨d₁, ⟨C, hCd₁,
            Set.Subset.trans (Set.subset_insert z C) (subset_flatHull _)⟩, rfl⟩
        · exact Or.inl ⟨z, subset_flatHull _ (Set.mem_insert z C), rfl⟩
      · -- Case: `x ∈ X`, `d₁, d₂ ∈ ∂X`
        obtain ⟨L₁, ⟨hL₁d₁, hxL₁⟩, _⟩ := d₁.existsUnique_line x
        obtain ⟨L₂, ⟨hL₂d₂, hxL₂⟩, _⟩ := d₂.existsUnique_line x
        have hd₁₂ : d₁ ≠ d₂ := by
          rintro rfl
          have hsub : ({Sum.inl x, Sum.inr d₁, Sum.inr d₁} : Set (SpreadCompletion X)) ⊆
              line (Sum.inl x) (Sum.inr d₁) := by
            rintro _ (rfl | rfl | rfl)
            · exact refl_left (Sum.inl x : SpreadCompletion X) (Sum.inr d₁)
            · exact refl_right (Sum.inl x : SpreadCompletion X) (Sum.inr d₁)
            · exact refl_right (Sum.inl x : SpreadCompletion X) (Sum.inr d₁)
          have hle : rank P₀ ≤ 2 :=
            (rank_mono (hP₀_sub'.trans (flatHull_minimal (isFlat_line _ _) hsub))).trans
              (hrank_line_le _ _)
          exact absurd (hP₀.2 ▸ hle) (by norm_num)
        have hL₁₂ : L₁ ≠ L₂ := fun h => hd₁₂ (Boundary.eq_of_mem_mem hL₁d₁ (h ▸ hL₂d₂))
        have hP : IsPlane (flatHull (L₁ ∪ L₂)) :=
          (Concurrent.of_inter_nonempty_ne (d₁.isSpread.1 L₁ hL₁d₁) (d₂.isSpread.1 L₂ hL₂d₂)
            hL₁₂ ⟨x, hxL₁, hxL₂⟩).isPlane_flatHull_union
        refine ⟨flatHull (L₁ ∪ L₂), hP,
          hP₀_sub'.trans (flatHull_minimal (isFlat_spreadBar h3rk hP.1) ?_)⟩
        rintro _ (rfl | rfl | rfl)
        · exact Or.inl ⟨x, subset_flatHull _ (Or.inl hxL₁), rfl⟩
        · exact Or.inr ⟨d₁, ⟨L₁, hL₁d₁,
            Set.Subset.trans Set.subset_union_left (subset_flatHull _)⟩, rfl⟩
        · exact Or.inr ⟨d₂, ⟨L₂, hL₂d₂,
            Set.Subset.trans Set.subset_union_right (subset_flatHull _)⟩, rfl⟩
    -- Claim 7.6.7: `{a, b, c} ⊆ ∂X`
    have hclaim_7 : ¬ ∃ x : X, Sum.inl x ∈ ({a, b, c} : Set (SpreadCompletion X)) := by
      intro hex
      obtain ⟨P, hP, hP₀_subP⟩ := hclaim_6 hex
      have hA_sub : A ⊆ spreadBar P := hAP₀.trans hP₀_subP
      have hB_sub : B ⊆ spreadBar P := hBP₀.trans hP₀_subP
      by_cases hAX : (Sum.inl ⁻¹' A).Nonempty
      · by_cases hBX : (Sum.inl ⁻¹' B).Nonempty
        · -- Both `A` and `B` meet `X`
          have hAX_line : IsLine (Sum.inl ⁻¹' A) :=
            (spreadCompletion_line_inter_carrier h3rk hA hAX).1
          have hBX_line : IsLine (Sum.inl ⁻¹' B) :=
            (spreadCompletion_line_inter_carrier h3rk hB hBX).1
          have hAX_P : Sum.inl ⁻¹' A ⊆ P := fun z hz => by
            rcases hA_sub hz with ⟨w, hwP, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ hwP
            · exact absurd h Sum.inr_ne_inl
          have hBX_P : Sum.inl ⁻¹' B ⊆ P := fun z hz => by
            rcases hB_sub hz with ⟨w, hwP, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ hwP
            · exact absurd h Sum.inr_ne_inl
          have hdisj_X : (Sum.inl ⁻¹' A) ∩ (Sum.inl ⁻¹' B) = ∅ := by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
              iff_false, not_and]
            intro h1 h2
            exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB_disj) h1 h2
          have hAX_B : IsBolyaiLine (Sum.inl ⁻¹' A) := by
            have h3P : (3 : Cardinal.{u}) ≤ rank (Set.univ : Set X) :=
              hP.2 ▸ rank_mono (Set.subset_univ P)
            exact (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular
              hPP hReg h3P hAX_line).mpr ⟨Sum.inl ⁻¹' B, hBX_line, hdisj_X,
                hAX_line, hBX_line, hP.2 ▸ rank_mono (Set.union_subset hAX_P hBX_P)⟩
          have hAX_sp : IsSpreadingLine (Sum.inl ⁻¹' A) :=
            ((spreadingLine_tfae hPA hReg hAX_line).out 2 1).mp hAX_B
          have hpar : IsParallel (Sum.inl ⁻¹' B) (Sum.inl ⁻¹' A) :=
            (isParallel_lines_iff h3rk hBX_line hAX_line).mpr
              ⟨hP.2 ▸ rank_mono (Set.union_subset hBX_P hAX_P),
                Or.inr (Set.inter_comm _ _ ▸ hdisj_X)⟩
          let dir := Boundary.ofSpreading hAX_sp
          have hdir_A : Sum.inr dir ∈ A := by
            obtain ⟨u, hu, v, hv, huv⟩ := hAX_line.exists_two_ne
            rw [← hA.line_eq hu hv (fun h => huv (Sum.inl.inj h))]
            change line u v ∈ dir.1
            exact (hAX_line.line_eq hu hv huv).symm ▸ Boundary.mem_ofSpreading hAX_sp
          have hdir_B : Sum.inr dir ∈ B := by
            obtain ⟨u, hu, v, hv, huv⟩ := hBX_line.exists_two_ne
            rw [← hB.line_eq hu hv (fun h => huv (Sum.inl.inj h))]
            change line u v ∈ dir.1
            exact (hBX_line.line_eq hu hv huv).symm ▸ ⟨hBX_line, hpar⟩
          exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB_disj) hdir_A hdir_B
        · -- `A` meets `X`, `B ⊆ ∂X`
          have hAX_line : IsLine (Sum.inl ⁻¹' A) :=
            (spreadCompletion_line_inter_carrier h3rk hA hAX).1
          have hAX_P : Sum.inl ⁻¹' A ⊆ P := fun z hz => by
            rcases hA_sub hz with ⟨w, hwP, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ hwP
            · exact absurd h Sum.inr_ne_inl
          obtain ⟨p₁, hp₁B, p₂, hp₂B, hp₁₂⟩ := hB.exists_two_ne
          rcases p₁ with z | u
          · exact hBX ⟨z, hp₁B⟩
          rcases p₂ with z | v
          · exact hBX ⟨z, hp₂B⟩
          have huv : u ≠ v := fun h => hp₁₂ (congrArg Sum.inr h)
          obtain ⟨_, _, _, x, hxP, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
          obtain ⟨U, ⟨hUu, hxU⟩, _⟩ := u.existsUnique_line x
          obtain ⟨V, ⟨hVv, hxV⟩, _⟩ := v.existsUnique_line x
          have hUP : U ⊆ P := by
            rcases hB_sub hp₁B with ⟨_, _, h⟩ | ⟨u', ⟨U', hU', hU'P⟩, h⟩
            · exact absurd h Sum.inl_ne_inr
            · rw [Sum.inr.inj h] at hU'
              have hpar : IsParallel U U' := ((u.parallelClass_eq hU').symm ▸ hUu).2
              exact Set.Subset.trans (hpar.1 x hxU)
                (flatHull_minimal hP.1 (Set.insert_subset hxP hU'P))
          have hVP : V ⊆ P := by
            rcases hB_sub hp₂B with ⟨_, _, h⟩ | ⟨v', ⟨V', hV', hV'P⟩, h⟩
            · exact absurd h Sum.inl_ne_inr
            · rw [Sum.inr.inj h] at hV'
              have hpar : IsParallel V V' := ((v.parallelClass_eq hV').symm ▸ hVv).2
              exact Set.Subset.trans (hpar.1 x hxV)
                (flatHull_minimal hP.1 (Set.insert_subset hxP hV'P))
          have hUV_ne : U ≠ V := fun h => huv (Boundary.eq_of_mem_mem hUu (h ▸ hVv))
          have hconc : Concurrent U V :=
            Concurrent.of_inter_nonempty_ne (u.isSpread.1 U hUu) (v.isSpread.1 V hVv)
              hUV_ne ⟨x, hxU, hxV⟩
          have hP_UV : flatHull (U ∪ V) = P :=
            h3rk _ _ hconc.isPlane_flatHull_union.1 hP.1
              (flatHull_minimal hP.1 (Set.union_subset hUP hVP))
              (hconc.isPlane_flatHull_union.2.trans hP.2.symm)
              (by rw [hconc.isPlane_flatHull_union.2]; simp)
              (le_of_eq hconc.isPlane_flatHull_union.2)
          have hAX_B : IsBolyaiLine (Sum.inl ⁻¹' A) :=
            hBB U V hconc
              (((spreadingLine_tfae hPA hReg (u.isSpread.1 U hUu)).out 1 2).mp
                (u.isSpreadingLine_of_mem hUu))
              (((spreadingLine_tfae hPA hReg (v.isSpread.1 V hVv)).out 1 2).mp
                (v.isSpreadingLine_of_mem hVv))
              (Sum.inl ⁻¹' A) hAX_line (hP_UV ▸ hAX_P)
          have hAX_sp : IsSpreadingLine (Sum.inl ⁻¹' A) :=
            ((spreadingLine_tfae hPA hReg hAX_line).out 2 1).mp hAX_B
          let dir := Boundary.ofSpreading hAX_sp
          have hdir_A : Sum.inr dir ∈ A := by
            obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := hAX_line.exists_two_ne
            rw [← hA.line_eq hx₁ hx₂ (fun h => hx₁₂ (Sum.inl.inj h))]
            change line x₁ x₂ ∈ dir.1
            exact (hAX_line.line_eq hx₁ hx₂ hx₁₂).symm ▸ Boundary.mem_ofSpreading hAX_sp
          have hB_eq :=
            spreadCompletion_line_boundary hPA hReg hB huv hp₁B hp₂B hUu hVv ⟨x, hxU, hxV⟩
          have hdir_B : Sum.inr dir ∈ B := by
            rw [hB_eq]
            exact ⟨dir, ⟨Sum.inl ⁻¹' A, Boundary.mem_ofSpreading hAX_sp, hP_UV.symm ▸ hAX_P⟩, rfl⟩
          exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB_disj) hdir_A hdir_B
      · by_cases hBX : (Sum.inl ⁻¹' B).Nonempty
        · -- Symmetric: `B` meets `X`, `A ⊆ ∂X`
          have hBX_line : IsLine (Sum.inl ⁻¹' B) :=
            (spreadCompletion_line_inter_carrier h3rk hB hBX).1
          have hBX_P : Sum.inl ⁻¹' B ⊆ P := fun z hz => by
            rcases hB_sub hz with ⟨w, hwP, h⟩ | ⟨_, _, h⟩
            · exact Sum.inl.inj h ▸ hwP
            · exact absurd h Sum.inr_ne_inl
          obtain ⟨p₁, hp₁A, p₂, hp₂A, hp₁₂⟩ := hA.exists_two_ne
          rcases p₁ with z | u
          · exact hAX ⟨z, hp₁A⟩
          rcases p₂ with z | v
          · exact hAX ⟨z, hp₂A⟩
          have huv : u ≠ v := fun h => hp₁₂ (congrArg Sum.inr h)
          obtain ⟨_, _, _, x, hxP, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
          obtain ⟨U, ⟨hUu, hxU⟩, _⟩ := u.existsUnique_line x
          obtain ⟨V, ⟨hVv, hxV⟩, _⟩ := v.existsUnique_line x
          have hUP : U ⊆ P := by
            rcases hA_sub hp₁A with ⟨_, _, h⟩ | ⟨u', ⟨U', hU', hU'P⟩, h⟩
            · exact absurd h Sum.inl_ne_inr
            · rw [Sum.inr.inj h] at hU'
              have hpar : IsParallel U U' := ((u.parallelClass_eq hU').symm ▸ hUu).2
              exact Set.Subset.trans (hpar.1 x hxU)
                (flatHull_minimal hP.1 (Set.insert_subset hxP hU'P))
          have hVP : V ⊆ P := by
            rcases hA_sub hp₂A with ⟨_, _, h⟩ | ⟨v', ⟨V', hV', hV'P⟩, h⟩
            · exact absurd h Sum.inl_ne_inr
            · rw [Sum.inr.inj h] at hV'
              have hpar : IsParallel V V' := ((v.parallelClass_eq hV').symm ▸ hVv).2
              exact Set.Subset.trans (hpar.1 x hxV)
                (flatHull_minimal hP.1 (Set.insert_subset hxP hV'P))
          have hUV_ne : U ≠ V := fun h => huv (Boundary.eq_of_mem_mem hUu (h ▸ hVv))
          have hconc : Concurrent U V :=
            Concurrent.of_inter_nonempty_ne (u.isSpread.1 U hUu) (v.isSpread.1 V hVv)
              hUV_ne ⟨x, hxU, hxV⟩
          have hP_UV : flatHull (U ∪ V) = P :=
            h3rk _ _ hconc.isPlane_flatHull_union.1 hP.1
              (flatHull_minimal hP.1 (Set.union_subset hUP hVP))
              (hconc.isPlane_flatHull_union.2.trans hP.2.symm)
              (by rw [hconc.isPlane_flatHull_union.2]; simp)
              (le_of_eq hconc.isPlane_flatHull_union.2)
          have hBX_B : IsBolyaiLine (Sum.inl ⁻¹' B) :=
            hBB U V hconc
              (((spreadingLine_tfae hPA hReg (u.isSpread.1 U hUu)).out 1 2).mp
                (u.isSpreadingLine_of_mem hUu))
              (((spreadingLine_tfae hPA hReg (v.isSpread.1 V hVv)).out 1 2).mp
                (v.isSpreadingLine_of_mem hVv))
              (Sum.inl ⁻¹' B) hBX_line (hP_UV ▸ hBX_P)
          have hBX_sp : IsSpreadingLine (Sum.inl ⁻¹' B) :=
            ((spreadingLine_tfae hPA hReg hBX_line).out 2 1).mp hBX_B
          let dir := Boundary.ofSpreading hBX_sp
          have hdir_B : Sum.inr dir ∈ B := by
            obtain ⟨x₁, hx₁, x₂, hx₂, hx₁₂⟩ := hBX_line.exists_two_ne
            rw [← hB.line_eq hx₁ hx₂ (fun h => hx₁₂ (Sum.inl.inj h))]
            change line x₁ x₂ ∈ dir.1
            exact (hBX_line.line_eq hx₁ hx₂ hx₁₂).symm ▸ Boundary.mem_ofSpreading hBX_sp
          have hA_eq :=
            spreadCompletion_line_boundary hPA hReg hA huv hp₁A hp₂A hUu hVv ⟨x, hxU, hxV⟩
          have hdir_A : Sum.inr dir ∈ A := by
            rw [hA_eq]
            exact ⟨dir, ⟨Sum.inl ⁻¹' B, Boundary.mem_ofSpreading hBX_sp, hP_UV.symm ▸ hBX_P⟩, rfl⟩
          exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB_disj) hdir_A hdir_B
        · -- Both `A, B ⊆ ∂X`
          obtain ⟨p₁, hp₁A, p₂, hp₂A, hp₁₂⟩ := hA.exists_two_ne
          rcases p₁ with z | u
          · exact hAX ⟨z, hp₁A⟩
          rcases p₂ with z | v
          · exact hAX ⟨z, hp₂A⟩
          have huv : u ≠ v := fun h => hp₁₂ (congrArg Sum.inr h)
          obtain ⟨q₁, hq₁B, q₂, hq₂B, hq₁₂⟩ := hB.exists_two_ne
          rcases q₁ with z | u'
          · exact hBX ⟨z, hq₁B⟩
          rcases q₂ with z | v'
          · exact hBX ⟨z, hq₂B⟩
          have hu'v' : u' ≠ v' := fun h => hq₁₂ (congrArg Sum.inr h)
          obtain ⟨_, _, _, x, hxP, _⟩ := exists_line_and_point_not_mem_of_isPlane hP
          obtain ⟨U, ⟨hUu, hxU⟩, _⟩ := u.existsUnique_line x
          obtain ⟨V, ⟨hVv, hxV⟩, _⟩ := v.existsUnique_line x
          obtain ⟨U', ⟨hU'u', hxU'⟩, _⟩ := u'.existsUnique_line x
          obtain ⟨V', ⟨hV'v', hxV'⟩, _⟩ := v'.existsUnique_line x
          have hsubP : ∀ (w : Boundary X) (W : Set X), Sum.inr w ∈ spreadBar P →
              W ∈ w.1 → x ∈ W → W ⊆ P := by
            intro w W hw hWw hxW
            rcases hw with ⟨_, _, h⟩ | ⟨w', ⟨W', hW', hW'P⟩, h⟩
            · exact absurd h Sum.inl_ne_inr
            · rw [Sum.inr.inj h] at hW'
              have hpar : IsParallel W W' := ((w.parallelClass_eq hW').symm ▸ hWw).2
              exact Set.Subset.trans (hpar.1 x hxW)
                (flatHull_minimal hP.1 (Set.insert_subset hxP hW'P))
          have hUP := hsubP u U (hA_sub hp₁A) hUu hxU
          have hVP := hsubP v V (hA_sub hp₂A) hVv hxV
          have hU'P := hsubP u' U' (hB_sub hq₁B) hU'u' hxU'
          have hV'P := hsubP v' V' (hB_sub hq₂B) hV'v' hxV'
          have hP_UV : flatHull (U ∪ V) = P := by
            have hconc := Concurrent.of_inter_nonempty_ne (u.isSpread.1 U hUu) (v.isSpread.1 V hVv)
              (fun h => huv (Boundary.eq_of_mem_mem hUu (h ▸ hVv))) ⟨x, hxU, hxV⟩
            exact h3rk _ _ hconc.isPlane_flatHull_union.1 hP.1
              (flatHull_minimal hP.1 (Set.union_subset hUP hVP))
              (hconc.isPlane_flatHull_union.2.trans hP.2.symm)
              (by rw [hconc.isPlane_flatHull_union.2]; simp)
              (le_of_eq hconc.isPlane_flatHull_union.2)
          have hP_U'V' : flatHull (U' ∪ V') = P := by
            have hconc := Concurrent.of_inter_nonempty_ne (u'.isSpread.1 U' hU'u')
              (v'.isSpread.1 V' hV'v')
              (fun h => hu'v' (Boundary.eq_of_mem_mem hU'u' (h ▸ hV'v'))) ⟨x, hxU', hxV'⟩
            exact h3rk _ _ hconc.isPlane_flatHull_union.1 hP.1
              (flatHull_minimal hP.1 (Set.union_subset hU'P hV'P))
              (hconc.isPlane_flatHull_union.2.trans hP.2.symm)
              (by rw [hconc.isPlane_flatHull_union.2]; simp)
              (le_of_eq hconc.isPlane_flatHull_union.2)
          have hA_eq :=
            spreadCompletion_line_boundary hPA hReg hA huv hp₁A hp₂A hUu hVv ⟨x, hxU, hxV⟩
          have hB_eq := spreadCompletion_line_boundary hPA hReg hB hu'v' hq₁B hq₂B hU'u' hV'v'
            ⟨x, hxU', hxV'⟩
          rw [hP_UV] at hA_eq
          rw [hP_U'V'] at hB_eq
          have hAB_eq : A = B := hA_eq.trans hB_eq.symm
          exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB_disj)
            hp₁A (hAB_eq ▸ hp₁A)
    -- Now `{a, b, c} ⊆ ∂X`
    rcases a with x | da
    · exact hclaim_7 ⟨x, Set.mem_insert _ _⟩
    rcases b with x | db
    · exact hclaim_7 ⟨x, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩
    rcases c with x | dc
    · exact hclaim_7 ⟨x, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)⟩
    obtain ⟨x⟩ := da.nonempty_carrier
    obtain ⟨La, ⟨hLa, hxLa⟩, _⟩ := da.existsUnique_line x
    obtain ⟨Lb, ⟨hLb, hxLb⟩, _⟩ := db.existsUnique_line x
    obtain ⟨Lc, ⟨hLc, hxLc⟩, _⟩ := dc.existsUnique_line x
    set H := flatHull (La ∪ Lb ∪ Lc)
    have hP₀_sub_H : P₀ ⊆ spreadBar H :=
      hP₀_sub.trans (flatHull_minimal (isFlat_spreadBar h3rk (isFlat_flatHull _)) (by
        rintro _ (rfl | rfl | rfl)
        · exact Or.inr ⟨da, ⟨La, hLa,
            Set.Subset.trans (Set.subset_union_left.trans Set.subset_union_left)
              (subset_flatHull _)⟩, rfl⟩
        · exact Or.inr ⟨db, ⟨Lb, hLb,
            Set.Subset.trans (Set.subset_union_right.trans Set.subset_union_left)
              (subset_flatHull _)⟩, rfl⟩
        · exact Or.inr ⟨dc, ⟨Lc, hLc,
            Set.Subset.trans Set.subset_union_right (subset_flatHull _)⟩, rfl⟩))
    have hP₀_bd : P₀ ⊆ Sum.inr '' (Set.univ : Set (Boundary X)) :=
      hP₀_sub.trans (flatHull_minimal (isFlat_boundary h3rk) (by
        rintro _ (rfl | rfl | rfl) <;> exact ⟨_, Set.mem_univ _, rfl⟩))
    obtain ⟨p₁, hp₁A, p₂, hp₂A, hp₁₂⟩ := hA.exists_two_ne
    obtain ⟨q₁, hq₁B, q₂, hq₂B, hq₁₂⟩ := hB.exists_two_ne
    obtain ⟨dp, -, rfl⟩ := hP₀_bd (hAP₀ hp₁A)
    obtain ⟨dq, -, rfl⟩ := hP₀_bd (hAP₀ hp₂A)
    obtain ⟨ds, -, rfl⟩ := hP₀_bd (hBP₀ hq₁B)
    obtain ⟨dt, -, rfl⟩ := hP₀_bd (hBP₀ hq₂B)
    have hdpq : dp ≠ dq := fun h => hp₁₂ (congrArg Sum.inr h)
    have hdst : ds ≠ dt := fun h => hq₁₂ (congrArg Sum.inr h)
    obtain ⟨Lp, ⟨hLp, hxLp⟩, _⟩ := dp.existsUnique_line x
    obtain ⟨Lq, ⟨hLq, hxLq⟩, _⟩ := dq.existsUnique_line x
    obtain ⟨Ls, ⟨hLs, hxLs⟩, _⟩ := ds.existsUnique_line x
    obtain ⟨Lt, ⟨hLt, hxLt⟩, _⟩ := dt.existsUnique_line x
    have hsubH : ∀ (w : Boundary X) (W : Set X), Sum.inr w ∈ spreadBar H →
        W ∈ w.1 → x ∈ W → W ⊆ H := by
      intro w W hw hWw hxW
      rcases hw with ⟨_, _, h⟩ | ⟨w', ⟨W', hW', hW'H⟩, h⟩
      · exact absurd h Sum.inl_ne_inr
      · rw [Sum.inr.inj h] at hW'
        have hpar : IsParallel W W' := ((w.parallelClass_eq hW').symm ▸ hWw).2
        exact Set.Subset.trans (hpar.1 x hxW)
          (flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (Or.inl (Or.inl hxLa))) hW'H))
    have hLpH := hsubH dp Lp (hP₀_sub_H (hAP₀ hp₁A)) hLp hxLp
    have hLqH := hsubH dq Lq (hP₀_sub_H (hAP₀ hp₂A)) hLq hxLq
    have hLsH := hsubH ds Ls (hP₀_sub_H (hBP₀ hq₁B)) hLs hxLs
    have hLtH := hsubH dt Lt (hP₀_sub_H (hBP₀ hq₂B)) hLt hxLt
    have hPpq : IsPlane (flatHull (Lp ∪ Lq)) :=
      (Concurrent.of_inter_nonempty_ne (dp.isSpread.1 Lp hLp) (dq.isSpread.1 Lq hLq)
        (fun h => hdpq (Boundary.eq_of_mem_mem hLp (h ▸ hLq)))
        ⟨x, hxLp, hxLq⟩).isPlane_flatHull_union
    have hPst : IsPlane (flatHull (Ls ∪ Lt)) :=
      (Concurrent.of_inter_nonempty_ne (ds.isSpread.1 Ls hLs) (dt.isSpread.1 Lt hLt)
        (fun h => hdst (Boundary.eq_of_mem_mem hLs (h ▸ hLt)))
        ⟨x, hxLs, hxLt⟩).isPlane_flatHull_union
    have hrk_H : rank H ≤ 4 := by
      obtain ⟨u, hu, hu_ne⟩ := (da.isSpread.1 La hLa).exists_ne x
      obtain ⟨v, hv, hv_ne⟩ := (db.isSpread.1 Lb hLb).exists_ne x
      obtain ⟨w, hw, hw_ne⟩ := (dc.isSpread.1 Lc hLc).exists_ne x
      have hH_sub : H ⊆ flatHull ({x, u, v, w} : Set X) := by
        refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset (Set.union_subset ?_ ?_) ?_)
        · rw [← (da.isSpread.1 La hLa).line_eq hxLa hu hu_ne.symm]
          exact (isFlat_flatHull _) x (subset_flatHull _ (Set.mem_insert _ _))
            u (subset_flatHull _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        · rw [← (db.isSpread.1 Lb hLb).line_eq hxLb hv hv_ne.symm]
          exact (isFlat_flatHull _) x (subset_flatHull _ (Set.mem_insert _ _))
            v (subset_flatHull _ (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
        · rw [← (dc.isSpread.1 Lc hLc).line_eq hxLc hw hw_ne.symm]
          exact (isFlat_flatHull _) x (subset_flatHull _ (Set.mem_insert _ _))
            w (subset_flatHull _ (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
      exact (rank_le_mk_of_subset_flatHull hH_sub).trans (mk_quad_le_four x u v w)
    have hrk_union : rank (flatHull (Lp ∪ Lq) ∪ flatHull (Ls ∪ Lt)) ≤ 4 :=
      (rank_mono (Set.union_subset (flatHull_minimal (isFlat_flatHull _)
      (Set.union_subset hLpH hLqH))
        (flatHull_minimal (isFlat_flatHull _) (Set.union_subset hLsH hLtH)))).trans hrk_H
    have hmod := hWM (flatHull (Lp ∪ Lq)) (flatHull (Ls ∪ Lt)) hPpq.1 hPst.1
      ⟨x, subset_flatHull _ (Or.inl hxLp), subset_flatHull _ (Or.inl hxLs)⟩
    have hrk_inter : (2 : Cardinal.{u}) ≤ rank (flatHull (Lp ∪ Lq) ∩ flatHull (Ls ∪ Lt)) := by
      unfold IsModularPair at hmod
      rw [hPpq.2, hPst.2] at hmod
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hlt.trans (by simp))
      rw [hn] at hlt
      norm_cast at hlt
      have hle : rank (flatHull (Lp ∪ Lq) ∪ flatHull (Ls ∪ Lt)) +
          rank (flatHull (Lp ∪ Lq) ∩ flatHull (Ls ∪ Lt)) ≤ 5 := by
        calc _ ≤ (4 : Cardinal.{u}) + 1 :=
              add_le_add hrk_union (by rw [hn]; norm_cast; omega)
          _ = 5 := by norm_num
      rw [hmod] at hle
      exact absurd hle (by norm_num)
    obtain ⟨y, hy_inter, hyx⟩ : ∃ y ∈ flatHull (Lp ∪ Lq) ∩ flatHull (Ls ∪ Lt), y ≠ x := by
      by_contra hall
      push Not at hall
      have hsub : flatHull (Lp ∪ Lq) ∩ flatHull (Ls ∪ Lt) ⊆ {x} := fun y hy => hall y hy
      have hle : rank (flatHull (Lp ∪ Lq) ∩ flatHull (Ls ∪ Lt)) ≤ 1 :=
        (rank_mono hsub).trans (rank_singleton x ▸ le_rfl)
      exact absurd (hrk_inter.trans hle) (by norm_num)
    set Γ := line x y
    have hΓ_line : IsLine Γ := ⟨x, y, hyx.symm, rfl⟩
    have hΓ_pq : Γ ⊆ flatHull (Lp ∪ Lq) :=
      hPpq.1 x (subset_flatHull _ (Or.inl hxLp)) y hy_inter.1
    have hΓ_st : Γ ⊆ flatHull (Ls ∪ Lt) :=
      hPst.1 x (subset_flatHull _ (Or.inl hxLs)) y hy_inter.2
    have hΓ_B : IsBolyaiLine Γ :=
      hBB Lp Lq (Concurrent.of_inter_nonempty_ne (dp.isSpread.1 Lp hLp) (dq.isSpread.1 Lq hLq)
        (fun h => hdpq (Boundary.eq_of_mem_mem hLp (h ▸ hLq))) ⟨x, hxLp, hxLq⟩)
        (((spreadingLine_tfae hPA hReg (dp.isSpread.1 Lp hLp)).out 1 2).mp
          (dp.isSpreadingLine_of_mem hLp))
        (((spreadingLine_tfae hPA hReg (dq.isSpread.1 Lq hLq)).out 1 2).mp
          (dq.isSpreadingLine_of_mem hLq))
        Γ hΓ_line hΓ_pq
    have hΓ_sp : IsSpreadingLine Γ := ((spreadingLine_tfae hPA hReg hΓ_line).out 2 1).mp hΓ_B
    let dΓ := Boundary.ofSpreading hΓ_sp
    have hA_eq := spreadCompletion_line_boundary hPA hReg hA hdpq hp₁A hp₂A hLp hLq ⟨x, hxLp, hxLq⟩
    have hB_eq := spreadCompletion_line_boundary hPA hReg hB hdst hq₁B hq₂B hLs hLt ⟨x, hxLs, hxLt⟩
    have hdΓ_A : Sum.inr dΓ ∈ A := by
      rw [hA_eq]
      exact ⟨dΓ, ⟨Γ, Boundary.mem_ofSpreading hΓ_sp, hΓ_pq⟩, rfl⟩
    have hdΓ_B : Sum.inr dΓ ∈ B := by
      rw [hB_eq]
      exact ⟨dΓ, ⟨Γ, Boundary.mem_ofSpreading hΓ_sp, hΓ_st⟩, rfl⟩
    exact Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hAB_disj) hdΓ_A hdΓ_B

/-- **Corollary 7.6.8.** A 4-long liner is completely regular if and only if it is
para-Playfair and bi-Bolyai. -/
theorem isCompletelyRegular_iff_of_four_long (h4 : IsLong X 4) :
    IsCompletelyRegular X ↔ IsParaPlayfair X ∧ IsBiBolyai X := by
  rw [isCompletelyRegular_iff]
  exact ⟨fun ⟨_, hPP, hBB⟩ => ⟨hPP, hBB⟩,
    fun ⟨hPP, hBB⟩ => ⟨isRegular_of_isLong_four_isParaPlayfair_isBiBolyai h4 hPP hBB, hPP, hBB⟩⟩

/-- **Theorem 7.6.9.** Every proaffine regular liner `X` of rank `≠ 3` is completely regular. -/
theorem isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three
    (hPA : IsProaffine X) (hReg : IsRegular X) (hrk : rank (Set.univ : Set X) ≠ 3) :
    IsCompletelyRegular X := by
  have hPP : IsParaPlayfair X :=
    isParaPlayfair_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk
  have hRk : IsRanked X :=
    (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1
  have hWM : IsWeaklyModular X := fun _ _ hA hB hAB =>
    isModularPair_of_isWeaklyRegular_of_isRanked
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).2 hRk hA hB hAB
  have hBB : IsBiBolyai X := by
    intro L L' hLL' hLB hL'B Λ hΛ hΛ_sub
    have hP : IsPlane (flatHull (L ∪ L')) := hLL'.isPlane_flatHull_union
    have hx_ex : ∃ x : X, x ∉ flatHull (L ∪ L') := by
      by_contra hall
      push Not at hall
      have heq : flatHull (L ∪ L') = Set.univ := Set.eq_univ_iff_forall.mpr hall
      exact hrk (heq ▸ hP.2)
    obtain ⟨x, hxP⟩ := hx_ex
    have hL_sp : IsSpreadingLine L := ((spreadingLine_tfae hPA hReg hLL'.1).out 2 1).mp hLB
    have hL'_sp : IsSpreadingLine L' := ((spreadingLine_tfae hPA hReg hLL'.2.1).out 2 1).mp hL'B
    obtain ⟨Lx, ⟨⟨hLx_line, hLx_par⟩, hxLx⟩, _⟩ := hL_sp.2.1.2 x
    obtain ⟨Lx', ⟨⟨hLx'_line, hLx'_par⟩, hxLx'⟩, _⟩ := hL'_sp.2.1.2 x
    have hLx_ne : Lx ≠ Lx' := by
      rintro rfl
      have hL_par_L' : IsParallel L L' :=
        isParallel_trans_lines_of_isProaffine_of_isRegular hPA hReg
          hLL'.1 hLx_line hLL'.2.1 (isParallel_symm hLx_par) hLx'_par
      obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hLL'.2.2
      exact hLL'.ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hLL'.1)
        (isFlat_of_isLine hLL'.2.1) ⟨o, hoL, hoL'⟩).mp hL_par_L')
    have hPx : IsPlane (flatHull (Lx ∪ Lx')) :=
      (Concurrent.of_inter_nonempty_ne hLx_line hLx'_line hLx_ne
      ⟨x, hxLx, hxLx'⟩).isPlane_flatHull_union
    have hPΛ : IsPlane (flatHull (insert x Λ)) :=
      isPlane_flatHull_insert hΛ (fun hxΛ => hxP (hΛ_sub hxΛ))
    have hsub_4 : flatHull (Lx ∪ Lx') ∪ flatHull (insert x Λ) ⊆
        flatHull (insert x (flatHull (L ∪ L'))) := by
      refine Set.union_subset ?_ ?_
      · refine flatHull_minimal (isFlat_flatHull _) (Set.union_subset ?_ ?_)
        · exact Set.Subset.trans (hLx_par.1 x hxLx)
            (flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (Set.mem_insert _ _))
              (Set.Subset.trans (Set.Subset.trans Set.subset_union_left (subset_flatHull _))
                (Set.Subset.trans (Set.subset_insert x _) (subset_flatHull _)))))
        · exact Set.Subset.trans (hLx'_par.1 x hxLx')
            (flatHull_minimal (isFlat_flatHull _)
            (Set.insert_subset (subset_flatHull _ (Set.mem_insert _ _))
              (Set.Subset.trans (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
                (Set.Subset.trans (Set.subset_insert x _) (subset_flatHull _)))))
      · refine flatHull_minimal (isFlat_flatHull _)
          (Set.insert_subset (subset_flatHull _ (Set.mem_insert _ _))
            (Set.Subset.trans hΛ_sub (Set.Subset.trans
            (Set.subset_insert x _) (subset_flatHull _))))
    have hrk_u : rank (flatHull (Lx ∪ Lx') ∪ flatHull (insert x Λ)) ≤ 4 := by
      obtain ⟨S, hPS, hSmk⟩ := exists_set_mk_eq_rank (flatHull (L ∪ L'))
      have hsub : flatHull (Lx ∪ Lx') ∪ flatHull (insert x Λ) ⊆ flatHull (insert x S) :=
        hsub_4.trans (flatHull_minimal (isFlat_flatHull _)
          (Set.insert_subset (subset_flatHull _ (Set.mem_insert x S))
            (hPS.trans (flatHull_mono (Set.subset_insert x S)))))
      exact (rank_le_mk_of_subset_flatHull hsub).trans
        ((Cardinal.mk_insert_le (a := x) (s := S)).trans (by rw [hSmk, hP.2]; norm_num))
    have hPx_disj_P : flatHull (Lx ∪ Lx') ∩ flatHull (L ∪ L') = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzPx hzP
      have hsub_L : IsSubparallel Lx (flatHull (L ∪ L')) :=
        isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine hLx_line) (isFlat_of_isLine hLL'.1) hP.1 hLx_par.1
          (isSubparallel_of_subset (Set.Subset.trans Set.subset_union_left (subset_flatHull _)))
      have hsub_L' : IsSubparallel Lx' (flatHull (L ∪ L')) :=
        isSubparallel_trans_of_isProaffine_of_isRegular hPA hReg
          (isFlat_of_isLine hLx'_line) (isFlat_of_isLine hLL'.2.1) hP.1 hLx'_par.1
          (isSubparallel_of_subset (Set.Subset.trans Set.subset_union_right (subset_flatHull _)))
      have hsub_Px : IsSubparallel (flatHull (Lx ∪ Lx')) (flatHull (L ∪ L')) :=
        isSubparallel_union_line hPA hReg (isFlat_of_isLine hLx_line) hP.1 hLx'_line
          hsub_L hsub_L' ⟨x, hxLx, hxLx'⟩
      have hsub : flatHull (Lx ∪ Lx') ⊆ flatHull (L ∪ L') :=
        (isSubparallel_iff_subset_of_inter_nonempty hP.1 ⟨z, hzPx, hzP⟩).mp hsub_Px
      exact hxP (hsub (subset_flatHull _ (Or.inl hxLx)))
    have hne_planes : flatHull (Lx ∪ Lx') ≠ flatHull (insert x Λ) := by
      intro h
      obtain ⟨y, hyΛ, -, -, -⟩ := hΛ.exists_two_ne
      have hyPx : y ∈ flatHull (Lx ∪ Lx') := h ▸ subset_flatHull _ (Set.mem_insert_of_mem x hyΛ)
      exact not_mem_of_inter_eq_empty hPx_disj_P hyPx (hΛ_sub hyΛ)
    have hΛx_line : IsLine (flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ)) := by
      have hflat : IsFlat (flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ)) :=
        fun a ha b hb z hz => ⟨hPx.1 a ha.1 b hb.1 hz, hPΛ.1 a ha.2 b hb.2 hz⟩
      refine (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨hflat, ?_⟩
      have hmod := hWM (flatHull (Lx ∪ Lx')) (flatHull (insert x Λ)) hPx.1 hPΛ.1
        ⟨x, subset_flatHull _ (Or.inl hxLx), subset_flatHull _ (Set.mem_insert x Λ)⟩
      unfold IsModularPair at hmod
      rw [hPx.2, hPΛ.2] at hmod
      have h2le : (2 : Cardinal.{u}) ≤ rank (flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ)) := by
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hlt.trans (by simp))
        rw [hn] at hlt
        norm_cast at hlt
        have hle : rank (flatHull (Lx ∪ Lx') ∪ flatHull (insert x Λ)) +
            rank (flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ)) ≤ 5 := by
          calc _ ≤ (4 : Cardinal.{u}) + 1 :=
                add_le_add hrk_u (by rw [hn]; norm_cast; omega)
            _ = 5 := by norm_num
        rw [hmod] at hle
        exact absurd hle (by norm_num)
      have hlt3 : rank (flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ)) < 3 := by
        refine lt_of_le_of_ne (hPx.2 ▸ rank_mono Set.inter_subset_left) fun heq => hne_planes ?_
        have h3rk : IsKRanked X 3 := hRk.isKRanked 3
        have h1 : flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ) = flatHull (Lx ∪ Lx') :=
          h3rk _ _ hflat hPx.1 Set.inter_subset_left (heq.trans hPx.2.symm)
            (by rw [heq]; simp) (le_of_eq heq)
        have h2 : flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ) = flatHull (insert x Λ) :=
          h3rk _ _ hflat hPΛ.1 Set.inter_subset_right (heq.trans hPΛ.2.symm)
            (by rw [heq]; simp) (le_of_eq heq)
        exact h1.symm.trans h2
      obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hlt3.trans (by simp))
      rw [hn] at h2le hlt3 ⊢
      norm_cast at h2le hlt3 ⊢
      omega
    have hΛx_disj : Λ ∩ (flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ)) = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzΛ hzPx _
      exact not_mem_of_inter_eq_empty hPx_disj_P hzPx (hΛ_sub hzΛ)
    exact (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular hPP hReg
          (hP.2 ▸ rank_mono (Set.subset_univ _)) hΛ).mpr
          ⟨flatHull (Lx ∪ Lx') ∩ flatHull (insert x Λ), hΛx_line, hΛx_disj,
            hΛ, hΛx_line, hPΛ.2 ▸ rank_mono (Set.union_subset
              (Set.Subset.trans (Set.subset_insert x Λ) (subset_flatHull _))
              Set.inter_subset_right)⟩
  exact isCompletelyRegular_iff.mpr ⟨hReg, hPP, hBB⟩

/-- **Corollary 7.6.10.** Every affine regular liner is completely regular. -/
theorem isCompletelyRegular_of_isAffine_of_isRegular (hAff : IsAffine X) (hReg : IsRegular X) :
    IsCompletelyRegular X := by
  have hPA : IsProaffine X := isProaffine_of_isAffine hAff
  by_cases hrk : rank (Set.univ : Set X) = 3
  · by_cases h3 : IsLong X 3
    · have hPlay : IsPlayfair X := by
        by_cases hcard : (2 : Cardinal.{u}) < #X
        · have hiff : IsPlayfair X ↔ IsAffine X ∧ IsKRegular X 3 ∧ IsLong X 3 :=
            (playfair_tfae (X := X) hcard).out 1 2
          exact hiff.mpr ⟨hAff, isRegular_iff_forall_isKRegular.mp hReg 3, h3⟩
        · intro P _ hP
          exfalso
          have h3le : (3 : Cardinal.{u}) ≤ #X := by
            rw [← Cardinal.mk_univ, ← hP.2]
            exact le_trans (rank_le_mk P) (Cardinal.mk_le_mk_of_subset (Set.subset_univ P))
          exact not_lt_of_ge (le_trans h3le (le_of_not_gt hcard)) (by norm_num)
      exact isCompletelyRegular_iff.mpr
        ⟨hReg, isParaPlayfair_of_isPlayfair hPlay, isBiBolyai_of_isPlayfair hPlay⟩
    · have hBal := isKBalanced_two_of_isAffine hAff
      unfold IsLong at h3
      push Not at h3
      obtain ⟨L₀, hL₀, hL₀_lt⟩ := h3
      have hL₀_eq : #L₀ = 2 := by
        obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (hL₀_lt.trans (by simp))
        have h2 := hL₀.two_le_mk
        rw [hn] at hL₀_lt h2 ⊢
        norm_cast at hL₀_lt h2 ⊢
        omega
      obtain ⟨μ, hμ⟩ := hBal
      have hμ2 : μ = 2 := ((isKBalancedWith_two_iff μ).mp hμ L₀ hL₀).symm.trans hL₀_eq
      have hall2 : ∀ L : Set X, IsLine L → #L = 2 := fun L hL =>
        ((isKBalancedWith_two_iff μ).mp hμ L hL).trans hμ2
      have hPP : IsParaPlayfair X := by
        intro P L Λ hP hL hΛ hLP hΛP hdisj x ⟨hxP, hxL⟩
        exfalso
        obtain ⟨a, haL, b, hbL, hab⟩ := hL.exists_two_ne
        obtain ⟨c, hcΛ, d, hdΛ, hcd⟩ := hΛ.exists_two_ne
        have hP_sub : P ⊆ {a, b, c} := by
          have hflat : IsFlat ({a, b, c} : Set X) := by
            intro u hu v hv w hw
            by_cases huv : u = v
            · subst huv
              rw [line_self] at hw
              exact Set.mem_singleton_iff.mp hw ▸ hu
            · have h2 : #(line u v) = 2 := hall2 (line u v) ⟨u, v, huv, rfl⟩
              obtain ⟨x, y, _, hxy⟩ := exists_pair_eq_of_two_le_mk_lt_three
                (by rw [h2]) (by rw [h2]; norm_num)
              have hu' : u ∈ ({x, y} : Set X) := hxy ▸ refl_left u v
              have hv' : v ∈ ({x, y} : Set X) := hxy ▸ refl_right u v
              rw [hxy] at hw
              rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
              · exact absurd rfl huv
              · rcases hw with rfl | rfl <;> assumption
              · rcases hw with rfl | rfl <;> assumption
              · exact absurd rfl huv
          have hP_eq : P = flatHull ({a, b, c} : Set X) := by
            have hcL : c ∉ L := fun h => Set.disjoint_left.mp hdisj h hcΛ
            have h3rk : IsKRanked X 3 :=
              (isRanked_and_hasExchange_of_isProregular
                (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
            have hpl : IsPlane (flatHull (insert c L)) := isPlane_flatHull_insert hL hcL
            have hEq1 : flatHull (insert c L) = flatHull ({a, b, c} : Set X) := by
              have hL_eq : L = {a, b} := by
                have h2 := hall2 L hL
                obtain ⟨x, y, _, hxy⟩ := exists_pair_eq_of_two_le_mk_lt_three
                  (by rw [h2]) (by rw [h2]; norm_num)
                have ha' : a ∈ ({x, y} : Set X) := hxy ▸ haL
                have hb' : b ∈ ({x, y} : Set X) := hxy ▸ hbL
                rw [hxy]
                rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
                · exact absurd rfl hab
                · rfl
                · exact Set.pair_comm _ _
                · exact absurd rfl hab
              rw [hL_eq]
              congr 1; ext w; simp; tauto
            rw [← hEq1]
            exact (h3rk _ _ hpl.1 hP.1 (flatHull_minimal hP.1 (Set.insert_subset (hΛP hcΛ) hLP))
              (hpl.2.trans hP.2.symm) (by rw [hpl.2]; simp) (le_of_eq hpl.2)).symm
          rw [hP_eq, flatHull_eq_self hflat]
        rcases hP_sub (hΛP hdΛ) with rfl | rfl | rfl
        · exact Set.disjoint_left.mp hdisj haL hdΛ
        · exact Set.disjoint_left.mp hdisj hbL hdΛ
        · exact hcd rfl
      have hBB : IsBiBolyai X := by
        intro L L' hLL' hLB
        exfalso
        obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hLL'.2.2
        obtain ⟨y, hyL', hyo⟩ := hLL'.2.1.exists_ne o
        have hyL : y ∉ L := fun h => hLL'.ne
          (hLL'.1.eq_of_mem_two hLL'.2.1 hoL h hoL' hyL' hyo.symm)
        obtain ⟨Λ, hΛ, hyΛ, hΛ_sub⟩ := hLB.2 y hyL
        obtain ⟨a, haL, b, hbL, hab⟩ := hLL'.1.exists_two_ne
        obtain ⟨w, hwΛ, hwy⟩ := hΛ.exists_ne y
        have eq_pair : ∀ {S : Set X} {p q : X}, #S = 2 → p ∈ S → q ∈ S → p ≠ q → S = {p, q} := by
          intro S p q h2 hp hq hpq
          obtain ⟨x, y, _, hxy⟩ := exists_pair_eq_of_two_le_mk_lt_three
            (by rw [h2]) (by rw [h2]; norm_num)
          have hp' : p ∈ ({x, y} : Set X) := hxy ▸ hp
          have hq' : q ∈ ({x, y} : Set X) := hxy ▸ hq
          rw [hxy]
          rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
          · exact absurd rfl hpq
          · rfl
          · exact Set.pair_comm _ _
          · exact absurd rfl hpq
        have hflat : IsFlat ({a, b, y} : Set X) := by
          intro u hu v hv z hz
          by_cases huv : u = v
          · subst huv
            rw [line_self] at hz
            exact Set.mem_singleton_iff.mp hz ▸ hu
          · have heq : line u v = {u, v} :=
              eq_pair (hall2 (line u v) ⟨u, v, huv, rfl⟩) (refl_left u v) (refl_right u v) huv
            rw [heq] at hz
            rcases hz with rfl | rfl <;> assumption
        have hL_eq : L = {a, b} := eq_pair (hall2 L hLL'.1) haL hbL hab
        have hP_eq : flatHull (insert y L) = {a, b, y} := by
          rw [hL_eq, show insert y ({a, b} : Set X) =
            {a, b, y} by ext z; simp [or_comm, or_left_comm]]
          exact flatHull_eq_self hflat
        rcases hP_eq ▸ (hΛ_sub hwΛ).1 with rfl | rfl | rfl
        · exact (hΛ_sub hwΛ).2 haL
        · exact (hΛ_sub hwΛ).2 hbL
        · exact hwy rfl
      exact isCompletelyRegular_iff.mpr ⟨hReg, hPP, hBB⟩
  · exact isCompletelyRegular_of_isProaffine_of_isRegular_of_rank_ne_three hPA hReg hrk

/-- **Proposition 7.6.11.** If `X` is completely regular and not projective, then its
spread completion is projective and 3-long. -/
theorem spreadCompletion_isProjective_and_three_long_of_not_isProjective
    (hCR : IsCompletelyRegular X) (hnotP : ¬ IsProjective X) :
    ∃ h3rk : IsKRanked X 3,
      letI := spreadCompletionLiner h3rk
      IsProjective (SpreadCompletion X) ∧ IsLong (SpreadCompletion X) 3 := by
  have hReg : IsRegular X := isRegular_of_isCompletelyRegular hCR
  have hPP : IsParaPlayfair X := isParaPlayfair_of_isCompletelyRegular hCR
  have hPA : IsProaffine X := isProaffine_of_isProclus (isProclus_of_isParaPlayfair hPP)
  obtain ⟨h3rk, hSR⟩ := hCR
  refine ⟨h3rk, ?_⟩
  let := spreadCompletionLiner h3rk
  have hProj : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hSR
  refine ⟨hProj, ?_⟩
  have hS_ex : ∃ S : Set X, IsSpreadingLine S := by
    rw [← isKParallel_zero_iff_isProjective] at hnotP
    unfold IsKParallel at hnotP
    push Not at hnotP
    obtain ⟨P, L, hP, hL, hLP, x, _, hne0⟩ := hnotP
    obtain ⟨⟨Λ, hΛ, _, hΛsub⟩⟩ := Cardinal.mk_ne_zero_iff.mp hne0
    have hΛP : Λ ⊆ P := fun z hz => (hΛsub hz).1
    have hdisj : L ∩ Λ = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_right.mpr fun z hz => (hΛsub hz).2)
    have hL_B : IsBolyaiLine L :=
      (isBolyaiLine_iff_exists_disjoint_coplanar_of_isRegular
        hPP hReg (hP.2 ▸ rank_mono (Set.subset_univ P)) hL).mpr
        ⟨Λ, hΛ, hdisj, hL, hΛ, hP.2 ▸ rank_mono (Set.union_subset hLP hΛP)⟩
    exact ⟨L, ((spreadingLine_tfae hPA hReg hL).out 2 1).mp hL_B⟩
  obtain ⟨S, hS⟩ := hS_ex
  intro L hL
  by_cases hLX : (Sum.inl ⁻¹' L).Nonempty
  · have hLX_line : IsLine (Sum.inl ⁻¹' L) :=
      (spreadCompletion_line_inter_carrier h3rk hL hLX).1
    by_cases hmem : Sum.inl ⁻¹' L ∈ parallelClass S
    · have hsp : IsSpreadingLine (Sum.inl ⁻¹' L) := by
        have heq := hS.2.2 _ hmem
        refine ⟨hLX_line, heq ▸ hS.2.1, fun M hM => ?_⟩
        rw [← heq] at hM ⊢
        exact hS.2.2 M hM
      let d := Boundary.ofSpreading hsp
      have hd_L : Sum.inr d ∈ L := by
        obtain ⟨u, hu, v, hv, huv⟩ := hLX_line.exists_two_ne
        rw [← hL.line_eq hu hv (fun h => huv (Sum.inl.inj h))]
        change line u v ∈ d.1
        exact (hLX_line.line_eq hu hv huv).symm ▸ Boundary.mem_ofSpreading hsp
      obtain ⟨u, hu, v, hv, huv⟩ := hLX_line.exists_two_ne
      have hsub : ({Sum.inl u, Sum.inl v, Sum.inr d} : Set (SpreadCompletion X)) ⊆ L := by
        rintro _ (rfl | rfl | rfl)
        · exact hu
        · exact hv
        · exact hd_L
      exact le_trans (by
        have h1 : (Sum.inl u : SpreadCompletion X) ≠ Sum.inl v := fun h => huv (Sum.inl.inj h)
        have h2 : (Sum.inl u : SpreadCompletion X) ≠ Sum.inr d := Sum.inl_ne_inr
        have h3 : (Sum.inl v : SpreadCompletion X) ≠ Sum.inr d := Sum.inl_ne_inr
        rw [Cardinal.mk_insert (by simp [h1, h2]), Cardinal.mk_insert (by simp [h3]),
          Cardinal.mk_singleton]
        norm_num) (Cardinal.mk_le_mk_of_subset hsub)
    · have h3 : (3 : Cardinal.{u}) ≤ #(Sum.inl ⁻¹' L) :=
        three_le_mk_of_not_mem_parallelClass h3rk hS hLX_line hmem
      have hle : #(Sum.inl ⁻¹' L) ≤ #L := by
        have hsub : Sum.inl '' (Sum.inl ⁻¹' L) ⊆ L := Set.image_preimage_subset _ _
        calc #(Sum.inl ⁻¹' L) = #(Sum.inl '' (Sum.inl ⁻¹' L)) :=
              (Cardinal.mk_image_eq Sum.inl_injective).symm
          _ ≤ #L := Cardinal.mk_le_mk_of_subset hsub
      exact h3.trans hle
  · -- `L ⊆ ∂X`
    obtain ⟨p₁, hp₁L, p₂, hp₂L, hp₁₂⟩ := hL.exists_two_ne
    rcases p₁ with z | a
    · exact False.elim (hLX ⟨z, hp₁L⟩)
    rcases p₂ with z | b
    · exact False.elim (hLX ⟨z, hp₂L⟩)
    have hab : a ≠ b := fun h => hp₁₂ (congrArg Sum.inr h)
    obtain ⟨x⟩ := a.nonempty_carrier
    obtain ⟨A, ⟨hAa, hxA⟩, _⟩ := a.existsUnique_line x
    obtain ⟨B, ⟨hBb, hxB⟩, _⟩ := b.existsUnique_line x
    have hAB_ne : A ≠ B := fun h => hab (Boundary.eq_of_mem_mem hAa (h ▸ hBb))
    obtain ⟨y, hyA, hyx⟩ := (a.isSpread.1 A hAa).exists_ne x
    obtain ⟨z, hzB, hzx⟩ := (b.isSpread.1 B hBb).exists_ne x
    have hyB : y ∉ B := fun hy => hAB_ne ((a.isSpread.1 A hAa).eq_of_mem_two (b.isSpread.1 B hBb)
      hxA hyA hxB hy hyx.symm)
    have hzA : z ∉ A := fun hz => hAB_ne ((a.isSpread.1 A hAa).eq_of_mem_two (b.isSpread.1 B hBb)
      hxA hz hxB hzB hzx.symm)
    have hyz : y ≠ z := fun h => hyB (h ▸ hzB)
    have hP : IsPlane (flatHull (A ∪ B)) :=
      (Concurrent.of_inter_nonempty_ne (a.isSpread.1 A hAa) (b.isSpread.1 B hBb)
        hAB_ne ⟨x, hxA, hxB⟩).isPlane_flatHull_union
    have hP_bar : IsPlane (spreadBar (flatHull (A ∪ B))) := by
      have hEq : spreadBar (flatHull (A ∪ B)) =
          flatHull (insert (Sum.inl x) (line (Sum.inr a : SpreadCompletion X) (Sum.inr b))) := by
        refine Set.Subset.antisymm ?_ ?_
        · rw [← spreadCompletion_flatHull_inl_image h3rk hP.1]
          refine flatHull_minimal (isFlat_flatHull _) ?_
          rintro _ ⟨w, hw, rfl⟩
          have hflat_pre : IsFlat (Sum.inl ⁻¹' flatHull (insert (Sum.inl x)
              (line (Sum.inr a : SpreadCompletion X) (Sum.inr b)))) := fun p hp q hq r hr =>
            (isFlat_flatHull _) (Sum.inl p) hp (Sum.inl q) hq hr
          refine flatHull_minimal hflat_pre ?_ hw
          rintro w (hwA | hwB)
          · have hw_mem : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inr a) := by
              by_cases hxw : x = w
              · exact Or.inl hxw
              · exact Or.inr (((a.isSpread.1 A hAa).line_eq hxA hwA hxw).symm ▸ hAa)
            exact (isFlat_flatHull _) (Sum.inl x) (subset_flatHull _ (Set.mem_insert _ _))
              (Sum.inr a) (subset_flatHull _ (Set.mem_insert_of_mem _
                (refl_left (Sum.inr a : SpreadCompletion X) (Sum.inr b)))) hw_mem
          · have hw_mem : (Sum.inl w : SpreadCompletion X) ∈ line (Sum.inl x) (Sum.inr b) := by
              by_cases hxw : x = w
              · exact Or.inl hxw
              · exact Or.inr (((b.isSpread.1 B hBb).line_eq hxB hwB hxw).symm ▸ hBb)
            exact (isFlat_flatHull _) (Sum.inl x) (subset_flatHull _ (Set.mem_insert _ _))
              (Sum.inr b) (subset_flatHull _ (Set.mem_insert_of_mem _
                (refl_right (Sum.inr a : SpreadCompletion X) (Sum.inr b)))) hw_mem
        · refine flatHull_minimal (isFlat_spreadBar h3rk hP.1) ?_
          rintro _ (rfl | hp)
          · exact Or.inl ⟨x, subset_flatHull _ (Or.inl hxA), rfl⟩
          · exact (isFlat_spreadBar h3rk hP.1) (Sum.inr a)
              (Or.inr ⟨a, ⟨A, hAa,
                Set.Subset.trans Set.subset_union_left (subset_flatHull _)⟩, rfl⟩)
              (Sum.inr b)
              (Or.inr ⟨b, ⟨B, hBb,
                Set.Subset.trans Set.subset_union_right (subset_flatHull _)⟩, rfl⟩) hp
      rw [hEq]
      exact isPlane_flatHull_insert ⟨Sum.inr a, Sum.inr b, fun h => hab (Sum.inr.inj h), rfl⟩
        (fun h => False.elim h)
    have hyz_sub : line (Sum.inl y : SpreadCompletion X) (Sum.inl z) ⊆
        spreadBar (flatHull (A ∪ B)) :=
      isFlat_spreadBar h3rk hP.1 (Sum.inl y)
        (Or.inl ⟨y, subset_flatHull _ (Or.inl hyA), rfl⟩)
        (Sum.inl z)
        (Or.inl ⟨z, subset_flatHull _ (Or.inr hzB), rfl⟩)
    have hab_sub : line (Sum.inr a : SpreadCompletion X) (Sum.inr b) ⊆
        spreadBar (flatHull (A ∪ B)) :=
      isFlat_spreadBar h3rk hP.1 (Sum.inr a)
        (Or.inr ⟨a, ⟨A, hAa, Set.Subset.trans Set.subset_union_left (subset_flatHull _)⟩, rfl⟩)
        (Sum.inr b)
        (Or.inr ⟨b, ⟨B, hBb, Set.Subset.trans Set.subset_union_right (subset_flatHull _)⟩, rfl⟩)
    obtain ⟨p, hp_ab, hp_yz⟩ := hProj.inter_nonempty_of_subset_plane hP_bar
      ⟨Sum.inr a, Sum.inr b, fun h => hab (Sum.inr.inj h), rfl⟩
      ⟨Sum.inl y, Sum.inl z, fun h => hyz (Sum.inl.inj h), rfl⟩ hab_sub hyz_sub
    rcases p with w | c
    · exact False.elim hp_ab
    · have hca : c ≠ a := by
        rintro rfl
        have hmem : line y z ∈ c.1 := hp_yz
        obtain ⟨M, _, hM⟩ := c.existsUnique_line y
        have heq : line y z = A :=
          (hM (line y z) ⟨hmem, refl_left y z⟩).trans (hM A ⟨hAa, hyA⟩).symm
        exact hzA (heq ▸ refl_right y z)
      have hcb : c ≠ b := by
        rintro rfl
        have hmem : line y z ∈ c.1 := hp_yz
        obtain ⟨M, _, hM⟩ := c.existsUnique_line z
        have heq : line y z = B :=
          (hM (line y z) ⟨hmem, refl_right y z⟩).trans (hM B ⟨hBb, hzB⟩).symm
        exact hyB (heq ▸ refl_left y z)
      have hsub : ({Sum.inr a, Sum.inr b, Sum.inr c} : Set (SpreadCompletion X)) ⊆ L := by
        rw [← hL.line_eq hp₁L hp₂L (fun h => hab (Sum.inr.inj h))]
        rintro _ (rfl | rfl | rfl)
        · exact refl_left (Sum.inr a : SpreadCompletion X) (Sum.inr b)
        · exact refl_right (Sum.inr a : SpreadCompletion X) (Sum.inr b)
        · exact hp_ab
      exact le_trans (by
        have h1 : (Sum.inr a : SpreadCompletion X) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
        have h2 : (Sum.inr a : SpreadCompletion X) ≠ Sum.inr c := fun h => hca.symm (Sum.inr.inj h)
        have h3 : (Sum.inr b : SpreadCompletion X) ≠ Sum.inr c := fun h => hcb.symm (Sum.inr.inj h)
        rw [Cardinal.mk_insert (by simp [h1, h2]), Cardinal.mk_insert (by simp [h3]),
          Cardinal.mk_singleton]
        norm_num) (Cardinal.mk_le_mk_of_subset hsub)

/-- **Corollary 7.6.12.** The spread completion of any 3-long completely regular liner is
projective and 3-long. -/
theorem spreadCompletion_isProjective_and_three_long_of_three_long
    (hCR : IsCompletelyRegular X) (h3 : IsLong X 3) :
    ∃ h3rk : IsKRanked X 3,
      letI := spreadCompletionLiner h3rk
      IsProjective (SpreadCompletion X) ∧ IsLong (SpreadCompletion X) 3 := by
  by_cases hProjX : IsProjective X
  · obtain ⟨h3rk, hSR⟩ := hCR
    refine ⟨h3rk, ?_⟩
    let := spreadCompletionLiner h3rk
    refine ⟨((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hSR, fun L hL => ?_⟩
    by_cases hLX : (Sum.inl ⁻¹' L).Nonempty
    · have hLX_line : IsLine (Sum.inl ⁻¹' L) :=
        (spreadCompletion_line_inter_carrier h3rk hL hLX).1
      have hle : #(Sum.inl ⁻¹' L) ≤ #L := by
        calc #(Sum.inl ⁻¹' L) = #(Sum.inl '' (Sum.inl ⁻¹' L)) :=
              (Cardinal.mk_image_eq Sum.inl_injective).symm
          _ ≤ #L := Cardinal.mk_le_mk_of_subset (Set.image_preimage_subset _ _)
      exact (h3 _ hLX_line).trans hle
    · exfalso
      obtain ⟨p₁, hp₁L, p₂, hp₂L, hp₁₂⟩ := hL.exists_two_ne
      rcases p₁ with z | a
      · exact hLX ⟨z, hp₁L⟩
      rcases p₂ with z | b
      · exact hLX ⟨z, hp₂L⟩
      have hab : a ≠ b := fun h => hp₁₂ (congrArg Sum.inr h)
      obtain ⟨x⟩ := a.nonempty_carrier
      obtain ⟨A, ⟨hAa, hxA⟩, _⟩ := a.existsUnique_line x
      obtain ⟨B, ⟨hBb, hxB⟩, _⟩ := b.existsUnique_line x
      have hAB_ne : A ≠ B := fun h => hab (Boundary.eq_of_mem_mem hAa (h ▸ hBb))
      obtain ⟨y, hyB, hyx⟩ := (b.isSpread.1 B hBb).exists_ne x
      have hyA : y ∉ A := fun hy => hAB_ne ((a.isSpread.1 A hAa).eq_of_mem_two (b.isSpread.1 B hBb)
        hxA hy hxB hyB hyx.symm)
      obtain ⟨Ay, ⟨hAya, hyAy⟩, _⟩ := a.existsUnique_line y
      have hAy_ne : Ay ≠ A := fun h => hyA (h ▸ hyAy)
      have hAy_par : IsParallel Ay A := ((a.parallelClass_eq hAa).symm ▸ hAya).2
      have hP : IsPlane (flatHull (insert y A)) := isPlane_flatHull_insert (a.isSpread.1 A hAa) hyA
      obtain ⟨w, hwAy, hwA⟩ := hProjX.inter_nonempty_of_subset_plane hP
        (a.isSpread.1 Ay hAya) (a.isSpread.1 A hAa)
        (hAy_par.1 y hyAy) (Set.Subset.trans (Set.subset_insert y A) (subset_flatHull _))
      exact hAy_ne ((isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine (a.isSpread.1 Ay hAya))
        (isFlat_of_isLine (a.isSpread.1 A hAa)) ⟨w, hwAy, hwA⟩).mp hAy_par)
  · exact spreadCompletion_isProjective_and_three_long_of_not_isProjective hCR hProjX

/-! ## 7.7. Complete properties of liners -/

/-- Definition 7.7.9: A property `P` of liners is a liner property if it is invariant under
    liner isomorphisms. -/
def IsLinerProperty (P : ∀ (X : Type u) [Liner X], Prop) : Prop :=
  ∀ {X Y : Type u} [Liner X] [Liner Y], LinerEquiv X Y → (P X ↔ P Y)

/-- Definition 7.7.1: A property `P` of liners is complete if a completely regular liner `X`
    has property `P` iff its spread completion `SpreadCompletion X` has property `P`. -/
def IsCompleteProperty (P : ∀ (X : Type u) [Liner X], Prop) : Prop :=
  ∀ (X : Type u) [Liner X] (hCR : IsCompletelyRegular X),
    letI : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1
    P X ↔ P (SpreadCompletion X)

/-- Definition 7.7.4: A liner `X` is completely `P` if `X` is completely regular and
    `SpreadCompletion X` has property `P`. -/
def IsCompletely (P : ∀ (X : Type u) [Liner X], Prop) (X : Type u) [Liner X] : Prop :=
  ∃ hCR : IsCompletelyRegular X,
    letI : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1
    P (SpreadCompletion X)

/-- Definition 7.7.8 (1): A projective liner `X` is everywhere `P` if `X \ H` has property `P`
    for every hyperplane `H` in `X`. -/
def IsEverywhere (P : ∀ (X : Type u) [Liner X], Prop) (X : Type u) [Liner X] : Prop :=
  IsProjective X ∧ ∀ H : Set X, IsHyperplane H (Set.univ : Set X) →
    P ((Set.univ \ H : Set X))

/-- Definition 7.7.8 (2): A projective liner `X` is somewhere `P` if `X \ H` has property `P`
    for some hyperplane `H` in `X`. -/
def IsSomewhere (P : ∀ (X : Type u) [Liner X], Prop) (X : Type u) [Liner X] : Prop :=
  IsProjective X ∧ ∃ H : Set X, IsHyperplane H (Set.univ : Set X) ∧
    P ((Set.univ \ H : Set X))

/-- A projective liner of rank `≠ 2` has empty boundary (no spreading lines). -/
lemma isEmpty_boundary_of_isProjective_of_rank_ne_two
    {X : Type u} [Liner X] (hProj : IsProjective X)
    (hne2 : rank (Set.univ : Set X) ≠ 2) :
    IsEmpty (Boundary X) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨L, hL_spr, hLa⟩ := a.2
  have hL : IsLine L := hL_spr.1
  have hL_rank : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL).2
  have hL_ne_univ : L ≠ Set.univ := fun h => hne2 (h ▸ hL_rank)
  obtain ⟨x, hxL⟩ := not_forall.mp (mt Set.eq_univ_iff_forall.mpr hL_ne_univ)
  obtain ⟨Lx, ⟨hLxa, hxLx⟩, _⟩ := a.existsUnique_line x
  have hLx_par : IsParallel Lx L := by
    rw [hLa] at hLxa; exact hLxa.2
  have hLx : IsLine Lx := a.isSpread.1 Lx hLxa
  have hdisj : Disjoint Lx L := by
    rw [Set.disjoint_left]
    intro z hzLx hzL
    obtain ⟨M, _, hM⟩ := a.existsUnique_line z
    have heq : Lx = L :=
      (hM Lx ⟨hLxa, hzLx⟩).trans (hM L ⟨hLa ▸ ⟨hL, isParallel_refl L⟩, hzL⟩).symm
    exact hxL (heq ▸ hxLx)
  have hP : IsPlane (flatHull (insert x L)) := isPlane_flatHull_insert hL hxL
  have hL_sub : L ⊆ flatHull (insert x L) :=
    Set.Subset.trans (Set.subset_insert x L) (subset_flatHull _)
  have hLx_sub : Lx ⊆ flatHull (insert x L) := hLx_par.1 x hxLx
  obtain ⟨w, hwLx, hwL⟩ := hProj.inter_nonempty_of_subset_plane hP hLx hL hLx_sub hL_sub
  exact Set.disjoint_left.mp hdisj hwLx hwL

/-- When `Boundary X` is empty, `X` is isomorphic to `SpreadCompletion X` via `Sum.inl`. -/
def spreadCompletionEquivSelfOfIsEmpty {X : Type u} [Liner X] [IsEmpty (Boundary X)]
    (h3rk : IsKRanked X 3) :
    letI : Liner (SpreadCompletion X) := spreadCompletionLiner h3rk
    LinerEquiv X (SpreadCompletion X) :=
  letI : Liner (SpreadCompletion X) := spreadCompletionLiner h3rk
  { toFun := Sum.inl
    invFun := Sum.elim id isEmptyElim
    left_inv := fun _ => rfl
    right_inv := fun
      | Sum.inl _ => rfl
      | Sum.inr b => isEmptyElim b
    map_L_iff := Iff.rfl }

/-- Proposition 7.7.5 (for `rank X ≠ 2` and isomorphism-invariant `P`):
    For every liner property `P`, `IsCompletely P` is complete on liners of rank `≠ 2`. -/
theorem isCompletely_iff_spreadCompletion
    {P : ∀ (X : Type u) [Liner X], Prop} (hP : IsLinerProperty P)
    {X : Type u} [Liner X] (hCR : IsCompletelyRegular X)
    (hne2 : rank (Set.univ : Set X) ≠ 2) :
    letI : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1
    IsCompletely P X ↔ IsCompletely P (SpreadCompletion X) := by
  let : Liner (SpreadCompletion X) := spreadCompletionLiner hCR.1
  have hSR_bar : IsStronglyRegular (SpreadCompletion X) := hCR.2
  have hProj_bar : IsProjective (SpreadCompletion X) :=
    ((projective_tfae (X := SpreadCompletion X)).out 5 4).mp hSR_bar
  have hne2_bar : rank (Set.univ : Set (SpreadCompletion X)) ≠ 2 := by
    intro h2
    have hline_bar : IsLine (Set.univ : Set (SpreadCompletion X)) :=
      (isLine_iff_isFlat_and_rank_eq_two _).mpr ⟨isFlat_univ, h2⟩
    have hflat_le2 : rank (Set.univ : Set X) ≤ 2 := by
      rcases hline_bar with ⟨p, q, hpq, hEq⟩
      by_cases hX2 : ∃ a b : X, a ≠ b
      · obtain ⟨a, b, hab⟩ := hX2
        have hsub : (Set.univ : Set X) ⊆ line a b := fun z _ => by
          have hz : (Sum.inl z : SpreadCompletion X) ∈ line (Sum.inl a) (Sum.inl b) := by
            rw [line_eq_of_mem (hEq.symm ▸ Set.mem_univ (Sum.inl a))
              (hEq.symm ▸ Set.mem_univ (Sum.inl b)) (fun h => hab (Sum.inl.inj h)), ← hEq]
            exact Set.mem_univ _
          exact hz
        have hEq_ab : (Set.univ : Set X) = line a b :=
          Set.Subset.antisymm hsub (Set.subset_univ _)
        rw [hEq_ab]
        exact le_of_eq ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨a, b, hab, rfl⟩).2
      · push Not at hX2
        have hle1 : #(Set.univ : Set X) ≤ 1 :=
          Cardinal.le_one_iff_subsingleton.mpr ⟨fun ⟨a, _⟩ ⟨b, _⟩ => Subtype.ext (hX2 a b)⟩
        exact le_trans (le_trans (rank_le_mk _) hle1) (by norm_num)
    have hlt2 : rank (Set.univ : Set X) < 2 := lt_of_le_of_ne hflat_le2 hne2
    have : IsEmpty (Boundary X) := ⟨fun a => by
      obtain ⟨L, hL_spr, _⟩ := a.2
      have hL2 : rank L = 2 := ((isLine_iff_isFlat_and_rank_eq_two L).mp hL_spr.1).2
      exact not_lt_of_ge (hL2 ▸ rank_mono (Set.subset_univ L)) hlt2⟩
    have heq_rk : rank (Set.univ : Set (SpreadCompletion X)) = rank (Set.univ : Set X) := by
      let e := spreadCompletionEquivSelfOfIsEmpty (X := X) hCR.1
      have himg : e '' (Set.univ : Set X) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y => ⟨e.invFun y, Set.mem_univ _, e.right_inv y⟩
      simpa [himg] using e.rank_image (Set.univ : Set X)
    exact hne2 (heq_rk.symm.trans h2)
  have : IsEmpty (Boundary (SpreadCompletion X)) :=
    isEmpty_boundary_of_isProjective_of_rank_ne_two hProj_bar hne2_bar
  have h3rk_bar : IsKRanked (SpreadCompletion X) 3 :=
    ((isRanked_and_hasExchange_of_isProjective hProj_bar).1).isKRanked 3
  let : Liner (SpreadCompletion (SpreadCompletion X)) := spreadCompletionLiner h3rk_bar
  let e : LinerEquiv (SpreadCompletion X) (SpreadCompletion (SpreadCompletion X)) :=
    spreadCompletionEquivSelfOfIsEmpty h3rk_bar
  have hCR_bar : IsCompletelyRegular (SpreadCompletion X) :=
    ⟨h3rk_bar, (regularity_invariance e 0).2.1.mp hSR_bar⟩
  constructor
  · rintro ⟨_, hPX⟩
    exact ⟨hCR_bar, (hP e).mp hPX⟩
  · rintro ⟨_, hPXX⟩
    exact ⟨hCR, (hP e).mpr hPXX⟩
end Liner
