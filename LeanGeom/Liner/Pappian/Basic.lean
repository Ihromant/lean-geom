import LeanGeom.Liner.Foundations
import LeanGeom.Liner.Axioms
import LeanGeom.Liner.Playfair
import LeanGeom.Liner.Parallelity
import LeanGeom.Liner.Desargues.Projective

/-!
# The Pappus Axiom (Chapter 21, §21.1)

This file formalizes Section 21.1 of *Liner Geometry*:
* `IsPappian` (Def 21.1.1) and `HasAffinePappus` (§21.1)
* `isPappian_iff_forall_fourLong_plane_of_isProjective` (Prop 21.1.2)
* `isPappian_sdiff_of_isProjective` (Prop 21.1.3)
* `hasAffinePappus_of_isPappian` (Prop 21.1.4)
* `hasAffinePappus_iff_parallel_of_isAffine` (Prop 21.1.5)
* `disjoint_of_hasAffinePappus_of_disjoint_lines` (Thm 21.1.6, Claims 21.1.7–21.1.8)
* `hasAffinePappus_iff_parallel_of_isPlayfair` (Cor 21.1.9)
-/

universe u

namespace Liner

open Cardinal

section Definitions

variable {X : Type u} [Liner X]

/-- **Definition 21.1.1.** A liner `X` is *Pappian* if for any concurrent lines `L, L'` in `X`
and distinct points `a, b, c ∈ L \ L'` and `a', b', c' ∈ L' \ L`, the set
`T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)`
has rank `0` or `2`. -/
def IsPappian (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), Concurrent L L' →
    ∀ (a b c a' b' c' : X),
      a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
      a ≠ b → a ≠ c → b ≠ c →
      a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
      a' ≠ b' → a' ≠ c' → b' ≠ c' →
      let T := (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)
      rank T = 0 ∨ rank T = 2

/-- **Affine Pappus Axiom (§21.1).** For any concurrent lines `L, L'` in `X` and distinct points
`a, b, c ∈ L \ L'` and `a', b', c' ∈ L' \ L`, if `line a b' ∩ line a' b = ∅` and
`line b c' ∩ line b' c = ∅`, then `line a c' ∩ line a' c = ∅`. -/
def HasAffinePappus (X : Type u) [Liner X] : Prop :=
  ∀ (L L' : Set X), Concurrent L L' →
    ∀ (a b c a' b' c' : X),
      a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
      a ≠ b → a ≠ c → b ≠ c →
      a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
      a' ≠ b' → a' ≠ c' → b' ≠ c' →
      line a b' ∩ line a' b = ∅ →
      line b c' ∩ line b' c = ∅ →
      line a c' ∩ line a' c = ∅

end Definitions

section Helpers

variable {X : Type u} [Liner X]

private lemma rank_eq_zero_or_two_iff_subliner {F : Set X} (A : Set F) :
    (rank A = 0 ∨ rank A = 2) ↔
      (rank (Subtype.val '' A) = 0 ∨ rank (Subtype.val '' A) = 2) := by
  have h0 : rank A = 0 ↔ rank (Subtype.val '' A) = 0 := by
    constructor <;> intro h
    · by_contra hne
      have hneA : (Subtype.val '' A).Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        exact hne (by rw [he, rank_empty])
      obtain ⟨_, ⟨x, hx, rfl⟩⟩ := hneA
      exact rank_ne_zero_of_nonempty ⟨x, hx⟩ h
    · by_contra hne
      have hneA : A.Nonempty := by
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        exact hne (by rw [he, rank_empty])
      obtain ⟨x, hx⟩ := hneA
      exact rank_ne_zero_of_nonempty (⟨x.1, x, hx, rfl⟩ : (Subtype.val '' A).Nonempty) h
  have h2 : rank A = 2 ↔ rank (Subtype.val '' A) = 2 := by
    constructor
    · intro hr
      have hnot1 : ¬ A.Subsingleton := by
        intro hsub
        have hle : rank A ≤ 1 := by
          calc rank A ≤ #A := rank_le_mk A
            _ ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
        rw [hr] at hle
        exact absurd hle (by norm_num)
      rw [Set.not_subsingleton_iff] at hnot1
      obtain ⟨x, hx, y, hy, hxy⟩ := hnot1
      obtain ⟨B, hAB, hB⟩ := exists_set_mk_eq_rank A
      rw [hr] at hB
      have hsub : Subtype.val '' A ⊆ flatHull (Subtype.val '' B) := by
        rintro _ ⟨z, hz, rfl⟩
        have hzB : z ∈ flatHull B := hAB hz
        have hflat : IsFlat {w : F | w.1 ∈ flatHull (Subtype.val '' B)} := by
          intro u hu v hv w hw
          have hw' : w.1 ∈ line u.1 v.1 := hw
          exact isFlat_flatHull _ u.1 hu v.1 hv hw'
        have hBsub : B ⊆ {w : F | w.1 ∈ flatHull (Subtype.val '' B)} :=
          fun w hw => subset_flatHull _ ⟨w, hw, rfl⟩
        exact flatHull_minimal hflat hBsub hzB
      have hle2 : rank (Subtype.val '' A) ≤ 2 := by
        calc rank (Subtype.val '' A) ≤ #(Subtype.val '' B) := rank_le_mk_of_subset_flatHull hsub
          _ = #B := Cardinal.mk_image_eq Subtype.val_injective
          _ = 2 := hB
      have hge2 : (2 : Cardinal.{u}) ≤ rank (Subtype.val '' A) := by
        have hpair : ({x.1, y.1} : Set X) ⊆ Subtype.val '' A := by
          rintro z (rfl | rfl)
          · exact ⟨x, hx, rfl⟩
          · exact ⟨y, hy, rfl⟩
        have hline : rank (line x.1 y.1) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨x.1, y.1, Subtype.val_injective.ne hxy, rfl⟩).2
        have hr2 : rank ({x.1, y.1} : Set X) = 2 := by
          rw [← rank_flatHull, flatHull_pair, hline]
        rw [← hr2]
        exact rank_mono hpair
      exact le_antisymm hle2 hge2
    · intro hr
      have hnot1 : ¬ (Subtype.val '' A).Subsingleton := by
        intro hsub
        have hle : rank (Subtype.val '' A) ≤ 1 := by
          calc rank (Subtype.val '' A) ≤ #(Subtype.val '' A) := rank_le_mk _
            _ ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
        rw [hr] at hle
        exact absurd hle (by norm_num)
      rw [Set.not_subsingleton_iff] at hnot1
      obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hnot1
      obtain ⟨B, hAB, hB⟩ := exists_set_mk_eq_rank (Subtype.val '' A)
      rw [hr] at hB
      obtain ⟨u, v, huv, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
        (le_of_eq hB.symm) (by rw [hB]; norm_num)
      rw [flatHull_pair] at hAB
      have hxuv : x.1 ∈ line u v := hAB ⟨x, hx, rfl⟩
      have hyuv : y.1 ∈ line u v := hAB ⟨y, hy, rfl⟩
      have hline_eq : line u v = line x.1 y.1 := (line_eq_of_mem hxuv hyuv hxy).symm
      rw [hline_eq] at hAB
      have hAsub : A ⊆ line x y := fun z hz => hAB ⟨z, hz, rfl⟩
      have hle2 : rank A ≤ 2 := by
        calc rank A ≤ rank (line x y) := rank_mono hAsub
          _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp
              ⟨x, y, fun h => hxy (congrArg Subtype.val h), rfl⟩).2
      have hge2 : (2 : Cardinal.{u}) ≤ rank A := by
        have hpair : ({x, y} : Set F) ⊆ A := by
          rintro z (rfl | rfl) <;> assumption
        have hline : rank (line x y) = 2 :=
          ((isLine_iff_isFlat_and_rank_eq_two _).mp
            ⟨x, y, fun h => hxy (congrArg Subtype.val h), rfl⟩).2
        have hr2 : rank ({x, y} : Set F) = 2 := by
          rw [← rank_flatHull, flatHull_pair, hline]
        rw [← hr2]
        exact rank_mono hpair
      exact le_antisymm hle2 hge2
  tauto

/-- A flat subliner of a Pappian liner is Pappian. -/
theorem IsPappian.subliner_of_isFlat (hPap : IsPappian X) {F : Set X} (hF : IsFlat F) :
    IsPappian F := by
  intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
  have hL_eq : Subtype.val '' L = line a.1 b.1 := by
    have h1 : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
    rw [h1, val_image_line_of_isFlat hF a b]
  have hL'_eq : Subtype.val '' L' = line a'.1 b'.1 := by
    have h1 : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
    rw [h1, val_image_line_of_isFlat hF a' b']
  have hL_line : IsLine (Subtype.val '' L) := by
    rw [hL_eq]; exact ⟨a.1, b.1, Subtype.val_injective.ne hab, rfl⟩
  have hL'_line : IsLine (Subtype.val '' L') := by
    rw [hL'_eq]; exact ⟨a'.1, b'.1, Subtype.val_injective.ne ha'b', rfl⟩
  have hconc' : Concurrent (Subtype.val '' L) (Subtype.val '' L') := by
    obtain ⟨o, ⟨hoL, hoL'⟩, huniq⟩ := hconc.2.2
    refine ⟨hL_line, hL'_line, o.1, ⟨⟨o, hoL, rfl⟩, ⟨o, hoL', rfl⟩⟩, ?_⟩
    rintro y ⟨⟨u, huL, rfl⟩, ⟨v, hvL', huv⟩⟩
    have huv' : u = v := Subtype.val_injective huv.symm
    subst huv'
    exact congrArg Subtype.val (huniq u ⟨huL, hvL'⟩)
  have hmem_sdiff : ∀ {S T : Set F} {x : F}, x ∈ S \ T →
      x.1 ∈ (Subtype.val '' S) \ (Subtype.val '' T) := by
    intro S T x hx
    refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro ⟨y, hyT, hyx⟩
    exact hx.2 (Subtype.val_injective hyx ▸ hyT)
  have hres := hPap (Subtype.val '' L) (Subtype.val '' L') hconc'
    a.1 b.1 c.1 a'.1 b'.1 c'.1
    (hmem_sdiff ha) (hmem_sdiff hb) (hmem_sdiff hc)
    (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hac) (Subtype.val_injective.ne hbc)
    (hmem_sdiff ha') (hmem_sdiff hb') (hmem_sdiff hc')
    (Subtype.val_injective.ne ha'b') (Subtype.val_injective.ne ha'c')
    (Subtype.val_injective.ne hb'c')
  rw [rank_eq_zero_or_two_iff_subliner]
  have himg : Subtype.val '' ((line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪
      (line b c' ∩ line b' c)) =
      (line a.1 b'.1 ∩ line a'.1 b.1) ∪ (line a.1 c'.1 ∩ line a'.1 c.1) ∪
      (line b.1 c'.1 ∩ line b'.1 c.1) := by
    simp only [Set.image_union, Set.image_inter Subtype.val_injective,
      val_image_line_of_isFlat hF]
  rw [himg]
  exact hres

end Helpers

section Section21_1

variable {X : Type u} [Liner X]

/-- **Proposition 21.1.2.** A projective liner `X` is Pappian if and only if every 4-long plane
in `X` is Pappian. -/
theorem isPappian_iff_forall_fourLong_plane_of_isProjective (hProj : IsProjective X) :
    IsPappian X ↔ ∀ P : Set X, IsPlane P → IsLong P 4 → IsPappian P := by
  constructor
  · intro hPap P hP _
    exact hPap.subliner_of_isFlat hP.1
  · intro hPlanes L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
    have hoa : o ≠ a := fun h => ha.2 (h ▸ hoL')
    have hob : o ≠ b := fun h => hb.2 (h ▸ hoL')
    have hoc : o ≠ c := fun h => hc.2 (h ▸ hoL')
    have hoa' : o ≠ a' := fun h => ha'.2 (h ▸ hoL)
    have hob' : o ≠ b' := fun h => hb'.2 (h ▸ hoL)
    have hoc' : o ≠ c' := fun h => hc'.2 (h ▸ hoL)
    obtain ⟨M, hoM, hM⟩ := exists_maximalLongFlat_mem o 3
    have h4L : (4 : Cardinal.{u}) ≤ #L := by
      have hsub : ({o, a, b, c} : Set X) ⊆ L := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact hoL
        · exact ha.1
        · exact hb.1
        · exact hc.1
      rw [← mk_quad_eq_four hoa hob hoc hab hac hbc]
      exact Cardinal.mk_le_mk_of_subset hsub
    have h4L' : (4 : Cardinal.{u}) ≤ #L' := by
      have hsub : ({o, a', b', c'} : Set X) ⊆ L' := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact hoL'
        · exact ha'.1
        · exact hb'.1
        · exact hc'.1
      rw [← mk_quad_eq_four hoa' hob' hoc' ha'b' ha'c' hb'c']
      exact Cardinal.mk_le_mk_of_subset hsub
    have haM : a ∈ M := by
      by_contra hna
      have hpair : line o a = {o, a} := line_eq_pair_of_isMaximalLongFlat_three hProj hM hoM hna
      have hL_eq : line o a = L := hconc.1.line_eq hoL ha.1 hoa
      rw [hL_eq] at hpair
      have hle2 : #L ≤ 2 := by rw [hpair]; exact mk_pair_le_two o a
      exact absurd (le_trans h4L hle2) (by norm_num)
    have hbM : b ∈ M := by
      have hL_eq : L = line o a := (hconc.1.line_eq hoL ha.1 hoa).symm
      rw [hL_eq] at hb
      exact hM.1.1 o hoM a haM hb.1
    have hLM : L ⊆ M := by
      rw [← hconc.1.line_eq hoL ha.1 hoa]
      exact hM.1.1 o hoM a haM
    have ha'M : a' ∈ M := by
      by_contra hna'
      have hpair : line o a' = {o, a'} :=
        line_eq_pair_of_isMaximalLongFlat_three hProj hM hoM hna'
      have hL'_eq : line o a' = L' := hconc.2.1.line_eq hoL' ha'.1 hoa'
      rw [hL'_eq] at hpair
      have hle2 : #L' ≤ 2 := by rw [hpair]; exact mk_pair_le_two o a'
      exact absurd (le_trans h4L' hle2) (by norm_num)
    have hL'M : L' ⊆ M := by
      rw [← hconc.2.1.line_eq hoL' ha'.1 hoa']
      exact hM.1.1 o hoM a' ha'M
    let P := flatHull (L ∪ L')
    have hP_plane : IsPlane P := hconc.isPlane_flatHull_union
    have hPM : P ⊆ M := flatHull_minimal hM.1.1 (Set.union_subset hLM hL'M)
    have hM_proj : IsProjective M := hProj.subliner hM.1.1
    have hM_3long : IsLong M 3 := by
      rintro S ⟨x, y, hxy, rfl⟩
      rw [mk_line_subliner_of_isFlat hM.1.1 x y]
      exact hM.1.2 x.1 x.2 y.1 y.2 (Subtype.val_injective.ne hxy)
    obtain ⟨μ, hM_bal⟩ := isKBalanced_two_of_isLong_three_and_isProjective hM_3long hM_proj
    have hμ4 : (4 : Cardinal.{u}) ≤ μ := by
      have hL_eq : line (⟨o, hoM⟩ : M) ⟨a, haM⟩ = Subtype.val ⁻¹' L := by
        ext x
        simp only [Set.mem_preimage]
        change x.1 ∈ line o a ↔ x.1 ∈ L
        rw [hconc.1.line_eq hoL ha.1 hoa]
      have hmk : #(line (⟨o, hoM⟩ : M) ⟨a, haM⟩) = #L := by
        rw [mk_line_subliner_of_isFlat hM.1.1, hconc.1.line_eq hoL ha.1 hoa]
      have hμ_eq : #(line (⟨o, hoM⟩ : M) ⟨a, haM⟩) = μ :=
        hM_bal.mk_line_pair (fun h => hoa (congrArg Subtype.val h))
      rw [← hμ_eq, hmk]
      exact h4L
    have hP_4long : IsLong P 4 := by
      rintro S ⟨x, y, hxy, rfl⟩
      rw [mk_line_subliner_of_isFlat hP_plane.1 x y]
      have hxy' : (⟨x.1, hPM x.2⟩ : M) ≠ ⟨y.1, hPM y.2⟩ :=
        fun h => hxy (Subtype.ext (congrArg (fun z : M => z.1) h))
      have hmk := hM_bal.mk_line_pair hxy'
      rw [mk_line_subliner_of_isFlat hM.1.1] at hmk
      rw [hmk]
      exact hμ4
    have hP_pap : IsPappian P := hPlanes P hP_plane hP_4long
    have hLP : L ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
    have hL'P : L' ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
    let LP : Set P := Subtype.val ⁻¹' L
    let L'P : Set P := Subtype.val ⁻¹' L'
    have hLP_line : IsLine LP := by
      refine ⟨⟨a, hLP ha.1⟩, ⟨b, hLP hb.1⟩, fun h => hab (congrArg Subtype.val h), ?_⟩
      ext x
      change x.1 ∈ L ↔ x.1 ∈ line a b
      rw [hconc.1.line_eq ha.1 hb.1 hab]
    have hL'P_line : IsLine L'P := by
      refine ⟨⟨a', hL'P ha'.1⟩, ⟨b', hL'P hb'.1⟩, fun h => ha'b' (congrArg Subtype.val h), ?_⟩
      ext x
      change x.1 ∈ L' ↔ x.1 ∈ line a' b'
      rw [hconc.2.1.line_eq ha'.1 hb'.1 ha'b']
    have hconcP : Concurrent LP L'P := by
      refine ⟨hLP_line, hL'P_line, ⟨o, hLP hoL⟩, ⟨hoL, hoL'⟩, ?_⟩
      rintro ⟨x, hxP⟩ ⟨hxL, hxL'⟩
      exact Subtype.ext (hconc.2.2.choose_spec.2 x ⟨hxL, hxL'⟩ |>.trans
        (hconc.2.2.choose_spec.2 o ⟨hoL, hoL'⟩).symm)
    have hres := hP_pap LP L'P hconcP
      ⟨a, hLP ha.1⟩ ⟨b, hLP hb.1⟩ ⟨c, hLP hc.1⟩
      ⟨a', hL'P ha'.1⟩ ⟨b', hL'P hb'.1⟩ ⟨c', hL'P hc'.1⟩
      ha hb hc
      (fun h => hab (congrArg Subtype.val h))
      (fun h => hac (congrArg Subtype.val h))
      (fun h => hbc (congrArg Subtype.val h))
      ha' hb' hc'
      (fun h => ha'b' (congrArg Subtype.val h))
      (fun h => ha'c' (congrArg Subtype.val h))
      (fun h => hb'c' (congrArg Subtype.val h))
    rw [rank_eq_zero_or_two_iff_subliner] at hres
    have himg : Subtype.val '' ((line (⟨a, hLP ha.1⟩ : P) ⟨b', hL'P hb'.1⟩ ∩
        line ⟨a', hL'P ha'.1⟩ ⟨b, hLP hb.1⟩) ∪
        (line ⟨a, hLP ha.1⟩ ⟨c', hL'P hc'.1⟩ ∩ line ⟨a', hL'P ha'.1⟩ ⟨c, hLP hc.1⟩) ∪
        (line ⟨b, hLP hb.1⟩ ⟨c', hL'P hc'.1⟩ ∩ line ⟨b', hL'P hb'.1⟩ ⟨c, hLP hc.1⟩)) =
        (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c) := by
      simp only [Set.image_union, Set.image_inter Subtype.val_injective,
        val_image_line_of_isFlat hP_plane.1]
    rw [himg] at hres
    exact hres

/-- **Proposition 21.1.3.** If `Y` is a Pappian projective liner, then for every flat `H ⊆ Y`,
the subliner `Y \ H` is Pappian. -/
theorem isPappian_sdiff_of_isProjective {Y : Type u} [Liner Y]
    (hProj : IsProjective Y) (hPap : IsPappian Y) {H : Set Y} (hH : IsFlat H) :
    IsPappian ((Set.univ \ H : Set Y)) := by
  intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
  have habY : a.1 ≠ b.1 := Subtype.val_injective.ne hab
  have hacY : a.1 ≠ c.1 := Subtype.val_injective.ne hac
  have hbcY : b.1 ≠ c.1 := Subtype.val_injective.ne hbc
  have ha'b'Y : a'.1 ≠ b'.1 := Subtype.val_injective.ne ha'b'
  have ha'c'Y : a'.1 ≠ c'.1 := Subtype.val_injective.ne ha'c'
  have hb'c'Y : b'.1 ≠ c'.1 := Subtype.val_injective.ne hb'c'
  let LY : Set Y := line a.1 b.1
  let L'Y : Set Y := line a'.1 b'.1
  have hLY : IsLine LY := ⟨a.1, b.1, habY, rfl⟩
  have hL'Y : IsLine L'Y := ⟨a'.1, b'.1, ha'b'Y, rfl⟩
  have hL_eq : L = line a b := (hconc.1.line_eq ha.1 hb.1 hab).symm
  have hL'_eq : L' = line a' b' := (hconc.2.1.line_eq ha'.1 hb'.1 ha'b').symm
  have hcLY : c.1 ∈ LY := by rw [hL_eq] at hc; exact hc.1
  have hc'L'Y : c'.1 ∈ L'Y := by rw [hL'_eq] at hc'; exact hc'.1
  have ha_not : a.1 ∉ L'Y := by intro h; exact ha.2 (by rw [hL'_eq]; exact h)
  have hb_not : b.1 ∉ L'Y := by intro h; exact hb.2 (by rw [hL'_eq]; exact h)
  have hc_not : c.1 ∉ L'Y := by intro h; exact hc.2 (by rw [hL'_eq]; exact h)
  have ha'_not : a'.1 ∉ LY := by intro h; exact ha'.2 (by rw [hL_eq]; exact h)
  have hb'_not : b'.1 ∉ LY := by intro h; exact hb'.2 (by rw [hL_eq]; exact h)
  have hc'_not : c'.1 ∉ LY := by intro h; exact hc'.2 (by rw [hL_eq]; exact h)
  obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
  have hoLY : o.1 ∈ LY := by rw [hL_eq] at hoL; exact hoL
  have hoL'Y : o.1 ∈ L'Y := by rw [hL'_eq] at hoL'; exact hoL'
  have hconcY : Concurrent LY L'Y :=
    Concurrent.of_inter_nonempty_ne hLY hL'Y (fun h => ha_not (h ▸ refl_left a.1 b.1))
      ⟨o.1, hoLY, hoL'Y⟩
  let P := flatHull (LY ∪ L'Y)
  have hP : IsPlane P := hconcY.isPlane_flatHull_union
  have hLYP : LY ⊆ P := Set.Subset.trans Set.subset_union_left (subset_flatHull _)
  have hL'YP : L'Y ⊆ P := Set.Subset.trans Set.subset_union_right (subset_flatHull _)
  have hline_ne : ∀ {u v : Y} {u' v' : Y}, u ∈ LY \ L'Y → v ∈ LY \ L'Y → u ≠ v →
      u' ∈ L'Y \ LY → v' ∈ L'Y \ LY → line u v' ≠ line u' v := by
    intro u v u' v' hu hv huv hu' hv' heq
    have huL : u ∈ line u' v := heq ▸ refl_left u v'
    have hL_eq' : line u' v = LY := by
      have : line u v = LY := hLY.line_eq hu.1 hv.1 huv
      rw [← this]
      exact (line_eq_of_mem huL (refl_right u' v) huv).symm
    exact hu'.2 (hL_eq' ▸ refl_left u' v)
  have hsubP : ∀ {u u' : Y}, u ∈ LY → u' ∈ L'Y → line u u' ⊆ P :=
    fun hu hu' => hP.1 _ (hLYP hu) _ (hL'YP hu')
  have hne_cross : ∀ {u u' : Y}, u ∈ LY \ L'Y → u' ∈ L'Y \ LY → u ≠ u' :=
    fun hu hu' h => hu.2 (h ▸ hu'.1)
  obtain ⟨x, hx⟩ := projective_inter_unique_of_subset_plane hProj hP
    ⟨a.1, b'.1, hne_cross ⟨refl_left a.1 b.1, ha_not⟩ ⟨refl_right a'.1 b'.1, hb'_not⟩, rfl⟩
    ⟨a'.1, b.1, (hne_cross ⟨refl_right a.1 b.1, hb_not⟩ ⟨refl_left a'.1 b'.1, ha'_not⟩).symm, rfl⟩
    (hsubP (refl_left a.1 b.1) (refl_right a'.1 b'.1))
    (hsubP (refl_right a.1 b.1) (refl_left a'.1 b'.1) |> fun h => by rwa [line_comm] at h)
    (hline_ne ⟨refl_left a.1 b.1, ha_not⟩ ⟨refl_right a.1 b.1, hb_not⟩ habY
      ⟨refl_left a'.1 b'.1, ha'_not⟩ ⟨refl_right a'.1 b'.1, hb'_not⟩)
  obtain ⟨y, hy⟩ := projective_inter_unique_of_subset_plane hProj hP
    ⟨a.1, c'.1, hne_cross ⟨refl_left a.1 b.1, ha_not⟩ ⟨hc'L'Y, hc'_not⟩, rfl⟩
    ⟨a'.1, c.1, (hne_cross ⟨hcLY, hc_not⟩ ⟨refl_left a'.1 b'.1, ha'_not⟩).symm, rfl⟩
    (hsubP (refl_left a.1 b.1) hc'L'Y)
    (hsubP hcLY (refl_left a'.1 b'.1) |> fun h => by rwa [line_comm] at h)
    (hline_ne ⟨refl_left a.1 b.1, ha_not⟩ ⟨hcLY, hc_not⟩ hacY
      ⟨refl_left a'.1 b'.1, ha'_not⟩ ⟨hc'L'Y, hc'_not⟩)
  obtain ⟨z, hz⟩ := projective_inter_unique_of_subset_plane hProj hP
    ⟨b.1, c'.1, hne_cross ⟨refl_right a.1 b.1, hb_not⟩ ⟨hc'L'Y, hc'_not⟩, rfl⟩
    ⟨b'.1, c.1, (hne_cross ⟨hcLY, hc_not⟩ ⟨refl_right a'.1 b'.1, hb'_not⟩).symm, rfl⟩
    (hsubP (refl_right a.1 b.1) hc'L'Y)
    (hsubP hcLY (refl_right a'.1 b'.1) |> fun h => by rwa [line_comm] at h)
    (hline_ne ⟨refl_right a.1 b.1, hb_not⟩ ⟨hcLY, hc_not⟩ hbcY
      ⟨refl_right a'.1 b'.1, hb'_not⟩ ⟨hc'L'Y, hc'_not⟩)
  have hxy : x ≠ y := by
    intro h
    subst h
    have hx1 : x ∈ line a.1 b'.1 := (hx ▸ Set.mem_singleton x).1
    have hx2 : x ∈ line a.1 c'.1 := (hy ▸ Set.mem_singleton x).1
    have hxa : x = a.1 := by
      by_contra hne
      have h1 : line a.1 b'.1 = line a.1 c'.1 := by
        rw [← line_eq_of_mem (refl_left a.1 b'.1) hx1 (Ne.symm hne),
          line_eq_of_mem (refl_left a.1 c'.1) hx2 (Ne.symm hne)]
      have hc'ab' : c'.1 ∈ line a.1 b'.1 := h1 ▸ refl_right a.1 c'.1
      have hL'eq : line a.1 b'.1 = L'Y := by
        rw [← hL'Y.line_eq (refl_right a'.1 b'.1) hc'L'Y hb'c'Y]
        exact (line_eq_of_mem (refl_right a.1 b'.1) hc'ab' hb'c'Y).symm
      exact ha_not (hL'eq ▸ refl_left a.1 b'.1)
    have ha_a'b : a.1 ∈ line a'.1 b.1 := hxa ▸ (hx ▸ Set.mem_singleton x).2
    have hLeq : line a'.1 b.1 = LY := by
      rw [← hLY.line_eq (refl_left a.1 b.1) (refl_right a.1 b.1) habY]
      exact (line_eq_of_mem ha_a'b (refl_right a'.1 b.1) habY).symm
    exact ha'_not (hLeq ▸ refl_left a'.1 b.1)
  have hxz : x ≠ z := by
    intro h
    subst h
    have hx1 : x ∈ line a'.1 b.1 := (hx ▸ Set.mem_singleton x).2
    have hx2 : x ∈ line b.1 c'.1 := (hz ▸ Set.mem_singleton x).1
    have hxb : x = b.1 := by
      by_contra hne
      have h1 : line a'.1 b.1 = line b.1 c'.1 := by
        rw [← line_eq_of_mem (refl_right a'.1 b.1) hx1 (Ne.symm hne),
          line_eq_of_mem (refl_left b.1 c'.1) hx2 (Ne.symm hne)]
      have hc'a'b : c'.1 ∈ line a'.1 b.1 := h1 ▸ refl_right b.1 c'.1
      have hL'eq : line a'.1 b.1 = L'Y := by
        rw [← hL'Y.line_eq (refl_left a'.1 b'.1) hc'L'Y ha'c'Y]
        exact (line_eq_of_mem (refl_left a'.1 b.1) hc'a'b ha'c'Y).symm
      exact hb_not (hL'eq ▸ refl_right a'.1 b.1)
    have hb_ab' : b.1 ∈ line a.1 b'.1 := hxb ▸ (hx ▸ Set.mem_singleton x).1
    have hLeq : line a.1 b'.1 = LY := by
      rw [← hLY.line_eq (refl_left a.1 b.1) (refl_right a.1 b.1) habY]
      exact (line_eq_of_mem (refl_left a.1 b'.1) hb_ab' habY).symm
    exact hb'_not (hLeq ▸ refl_right a.1 b'.1)
  have hyz : y ≠ z := by
    intro h
    subst h
    have hy1 : y ∈ line a.1 c'.1 := (hy ▸ Set.mem_singleton y).1
    have hy2 : y ∈ line b.1 c'.1 := (hz ▸ Set.mem_singleton y).1
    have hyc' : y = c'.1 := by
      by_contra hne
      have h1 : line a.1 c'.1 = line b.1 c'.1 := by
        rw [← line_eq_of_mem (refl_right a.1 c'.1) hy1 (Ne.symm hne),
          line_eq_of_mem (refl_right b.1 c'.1) hy2 (Ne.symm hne)]
      have hbac' : b.1 ∈ line a.1 c'.1 := h1 ▸ refl_left b.1 c'.1
      have hLeq : line a.1 c'.1 = LY := by
        rw [← hLY.line_eq (refl_left a.1 b.1) (refl_right a.1 b.1) habY]
        exact (line_eq_of_mem (refl_left a.1 c'.1) hbac' habY).symm
      exact hc'_not (hLeq ▸ refl_right a.1 c'.1)
    have hc'_b'c : c'.1 ∈ line b'.1 c.1 := hyc' ▸ (hz ▸ Set.mem_singleton y).2
    have hL'eq : line b'.1 c.1 = L'Y := by
      rw [← hL'Y.line_eq (refl_right a'.1 b'.1) hc'L'Y hb'c'Y]
      exact (line_eq_of_mem (refl_left b'.1 c.1) hc'_b'c hb'c'Y).symm
    exact hc_not (hL'eq ▸ refl_right b'.1 c.1)
  have hTY : (line a.1 b'.1 ∩ line a'.1 b.1) ∪ (line a.1 c'.1 ∩ line a'.1 c.1) ∪
      (line b.1 c'.1 ∩ line b'.1 c.1) = {x, y, z} := by
    rw [hx, hy, hz]; ext w; simp only [Set.mem_union, Set.mem_singleton_iff,
      Set.mem_insert_iff]; tauto
  have hPapY := hPap LY L'Y hconcY a.1 b.1 c.1 a'.1 b'.1 c'.1
    ⟨refl_left a.1 b.1, ha_not⟩ ⟨refl_right a.1 b.1, hb_not⟩ ⟨hcLY, hc_not⟩
    habY hacY hbcY
    ⟨refl_left a'.1 b'.1, ha'_not⟩ ⟨refl_right a'.1 b'.1, hb'_not⟩ ⟨hc'L'Y, hc'_not⟩
    ha'b'Y ha'c'Y hb'c'Y
  rw [hTY] at hPapY
  have hrk2 : rank ({x, y, z} : Set Y) = 2 :=
    hPapY.resolve_left (rank_ne_zero_of_nonempty ⟨x, by simp⟩)
  obtain ⟨B, hBsub, hBmk⟩ := exists_set_mk_eq_rank ({x, y, z} : Set Y)
  rw [hrk2] at hBmk
  obtain ⟨u, v, huv, rfl⟩ := exists_pair_eq_of_two_le_mk_lt_three
    (le_of_eq hBmk.symm) (by rw [hBmk]; norm_num)
  rw [flatHull_pair] at hBsub
  have hcol : z ∈ line x y := by
    have h1 : line u v = line x y :=
      (line_eq_of_mem (hBsub (by simp)) (hBsub (by simp)) hxy).symm
    exact h1 ▸ hBsub (by simp)
  -- Helper: if two of x, y, z are in H, all three are in H; else at least two are in X.
  let TX : Set (Set.univ \ H : Set Y) :=
    (line a b' ∩ line a' b) ∪ (line a c' ∩ line a' c) ∪ (line b c' ∩ line b' c)
  have hTX_mem : ∀ w : (Set.univ \ H : Set Y), w ∈ TX ↔ w.1 = x ∨ w.1 = y ∨ w.1 = z := by
    intro w
    change ((w.1 ∈ line a.1 b'.1 ∧ w.1 ∈ line a'.1 b.1) ∨
      (w.1 ∈ line a.1 c'.1 ∧ w.1 ∈ line a'.1 c.1)) ∨
      (w.1 ∈ line b.1 c'.1 ∧ w.1 ∈ line b'.1 c.1) ↔ _
    have h1 : (w.1 ∈ line a.1 b'.1 ∧ w.1 ∈ line a'.1 b.1) ↔ w.1 = x := by
      rw [← Set.mem_inter_iff, hx, Set.mem_singleton_iff]
    have h2 : (w.1 ∈ line a.1 c'.1 ∧ w.1 ∈ line a'.1 c.1) ↔ w.1 = y := by
      rw [← Set.mem_inter_iff, hy, Set.mem_singleton_iff]
    have h3 : (w.1 ∈ line b.1 c'.1 ∧ w.1 ∈ line b'.1 c.1) ↔ w.1 = z := by
      rw [← Set.mem_inter_iff, hz, Set.mem_singleton_iff]
    rw [h1, h2, h3, or_assoc]
  have hrank2_of_two : ∀ (p q : (Set.univ \ H : Set Y)),
      p ∈ TX → q ∈ TX → p ≠ q → rank TX = 2 := by
    intro p q hp hq hpq
    have hline_eq : line p.1 q.1 = line x y := by
      have hp1 : p.1 ∈ line x y := by
        rcases (hTX_mem p).mp hp with h | h | h
        · exact h ▸ refl_left x y
        · exact h ▸ refl_right x y
        · exact h ▸ hcol
      have hq1 : q.1 ∈ line x y := by
        rcases (hTX_mem q).mp hq with h | h | h
        · exact h ▸ refl_left x y
        · exact h ▸ refl_right x y
        · exact h ▸ hcol
      exact line_eq_of_mem hp1 hq1 (Subtype.val_injective.ne hpq)
    have hsub : TX ⊆ line p q := by
      intro w hw
      change w.1 ∈ line p.1 q.1
      rw [hline_eq]
      rcases (hTX_mem w).mp hw with h | h | h
      · exact h ▸ refl_left x y
      · exact h ▸ refl_right x y
      · exact h ▸ hcol
    have hle2 : rank TX ≤ 2 := by
      calc rank TX ≤ rank (line p q) := rank_mono hsub
        _ = 2 := ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq, rfl⟩).2
    have hge2 : (2 : Cardinal.{u}) ≤ rank TX := by
      have hpair : ({p, q} : Set (Set.univ \ H : Set Y)) ⊆ TX := by
        rintro w (rfl | rfl) <;> assumption
      have hline : rank (line p q) = 2 :=
        ((isLine_iff_isFlat_and_rank_eq_two _).mp ⟨p, q, hpq, rfl⟩).2
      have hr2 : rank ({p, q} : Set (Set.univ \ H : Set Y)) = 2 := by
        rw [← rank_flatHull, flatHull_pair, hline]
      rw [← hr2]
      exact rank_mono hpair
    exact le_antisymm hle2 hge2
  by_cases hxH : x ∈ H
  · by_cases hyH : y ∈ H
    · have hzH : z ∈ H := hH x hxH y hyH hcol
      left
      have hempty : TX = ∅ := by
        ext w; simp only [Set.mem_empty_iff_false, iff_false]
        intro hw
        rcases (hTX_mem w).mp hw with h | h | h
        · exact w.2.2 (h ▸ hxH)
        · exact w.2.2 (h ▸ hyH)
        · exact w.2.2 (h ▸ hzH)
      change rank TX = 0
      rw [hempty, rank_empty]
    · by_cases hzH : z ∈ H
      · have hyH' : y ∈ H := by
          have : y ∈ line x z := mem_line_right_of_mem hcol hxz
          exact hH x hxH z hzH this
        exact absurd hyH' hyH
      · right
        exact hrank2_of_two ⟨y, trivial, hyH⟩ ⟨z, trivial, hzH⟩
          ((hTX_mem _).mpr (Or.inr (Or.inl rfl)))
          ((hTX_mem _).mpr (Or.inr (Or.inr rfl)))
          (fun h => hyz (congrArg Subtype.val h))
  · by_cases hyH : y ∈ H
    · by_cases hzH : z ∈ H
      · have hxH' : x ∈ H := by
          have : x ∈ line y z := mem_line_left_of_mem hcol hyz
          exact hH y hyH z hzH this
        exact absurd hxH' hxH
      · right
        exact hrank2_of_two ⟨x, trivial, hxH⟩ ⟨z, trivial, hzH⟩
          ((hTX_mem _).mpr (Or.inl rfl))
          ((hTX_mem _).mpr (Or.inr (Or.inr rfl)))
          (fun h => hxz (congrArg Subtype.val h))
    · right
      exact hrank2_of_two ⟨x, trivial, hxH⟩ ⟨y, trivial, hyH⟩
        ((hTX_mem _).mpr (Or.inl rfl))
        ((hTX_mem _).mpr (Or.inr (Or.inl rfl)))
        (fun h => hxy (congrArg Subtype.val h))

/-- **Proposition 21.1.4.** Every Pappian liner `X` satisfies the Affine Pappus Axiom. -/
theorem hasAffinePappus_of_isPappian (hPap : IsPappian X) : HasAffinePappus X := by
  intro L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
    hab_disj hbc_disj
  have hres := hPap L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
  rw [hab_disj, hbc_disj, Set.empty_union, Set.union_empty] at hres
  have hne_line : line a c' ≠ line a' c := by
    intro heq
    have ha_in : a ∈ line a' c := heq ▸ refl_left a c'
    have hLeq : line a' c = L := by
      rw [← hconc.1.line_eq ha.1 hc.1 hac]
      exact (line_eq_of_mem ha_in (refl_right a' c) hac).symm
    exact ha'.2 (hLeq ▸ refl_left a' c)
  have hsub : (line a c' ∩ line a' c).Subsingleton := by
    intro x hx y hy
    by_contra hxy
    have h1 : line a c' = line x y := (line_eq_of_mem hx.1 hy.1 hxy).symm
    have h2 : line a' c = line x y := (line_eq_of_mem hx.2 hy.2 hxy).symm
    exact hne_line (h1.trans h2.symm)
  have hle1 : rank (line a c' ∩ line a' c) ≤ 1 := by
    calc rank (line a c' ∩ line a' c) ≤ #((line a c' ∩ line a' c : Set X)) := rank_le_mk _
      _ ≤ 1 := Cardinal.mk_le_one_iff_set_subsingleton.mpr hsub
  have hrk0 : rank (line a c' ∩ line a' c) = 0 := by
    rcases hres with h0 | h2
    · exact h0
    · rw [h2] at hle1; exact absurd hle1 (by norm_num)
  by_contra hne
  exact rank_ne_zero_of_nonempty (Set.nonempty_iff_ne_empty.mpr hne) hrk0

/-- **Proposition 21.1.5.** An affine liner `X` satisfies the Affine Pappus Axiom if and only if
for every concurrent lines `L, L' ⊆ X` and distinct points `a, b, c ∈ L \ L'` and
`a', b', c' ∈ L' \ L`, if `line a b' ∥ line a' b` and `line b c' ∥ line b' c`, then
`line a c' ∥ line a' c`. -/
theorem hasAffinePappus_iff_parallel_of_isAffine (hAff : IsAffine X) :
    HasAffinePappus X ↔
      ∀ (L L' : Set X), Concurrent L L' →
        ∀ (a b c a' b' c' : X),
          a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
          a ≠ b → a ≠ c → b ≠ c →
          a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
          a' ≠ b' → a' ≠ c' → b' ≠ c' →
          IsParallel (line a b') (line a' b) →
          IsParallel (line b c') (line b' c) →
          IsParallel (line a c') (line a' c) := by
  have h3rk_of_conc : ∀ (L L' : Set X), Concurrent L L' →
      ∀ (a b c : X), a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
      a ≠ b → a ≠ c → b ≠ c → IsKRanked X 3 := by
    intro L L' hconc a b c ha hb hc hab hac hbc
    obtain ⟨o, ⟨hoL, hoL'⟩, _⟩ := hconc.2.2
    have hoa : o ≠ a := fun h => ha.2 (h ▸ hoL')
    have hob : o ≠ b := fun h => hb.2 (h ▸ hoL')
    have hoc : o ≠ c := fun h => hc.2 (h ▸ hoL')
    obtain ⟨μ, hbal⟩ := isKBalanced_two_of_isAffine hAff
    have h4L : (4 : Cardinal.{u}) ≤ #L := by
      have hsub : ({o, a, b, c} : Set X) ⊆ L := by
        rintro x (rfl | rfl | rfl | rfl)
        · exact hoL
        · exact ha.1
        · exact hb.1
        · exact hc.1
      rw [← mk_quad_eq_four hoa hob hoc hab hac hbc]
      exact Cardinal.mk_le_mk_of_subset hsub
    have h4 : IsLong X 4 := by
      intro S hS
      rw [hbal.mk_line hS, ← hbal.mk_line hconc.1]
      exact h4L
    have hReg : IsRegular X := (isPlayfair_and_isRegular_of_isLong_four_isAffine h4 hAff).2
    exact (isRanked_and_hasExchange_of_isProregular
      (isProregular_and_isWeaklyRegular_of_isRegular hReg).1).1.isKRanked 3
  have hline_ne : ∀ {L L' : Set X}, Concurrent L L' →
      ∀ {u v u' v' : X}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
      u' ∈ L' \ L → v' ∈ L' \ L → line u v' ≠ line u' v := by
    intro L L' hconc u v u' v' hu hv huv hu' _ heq
    have hu_in : u ∈ line u' v := heq ▸ refl_left u v'
    have hLeq : line u' v = L := by
      rw [← hconc.1.line_eq hu.1 hv.1 huv]
      exact (line_eq_of_mem hu_in (refl_right u' v) huv).symm
    exact hu'.2 (hLeq ▸ refl_left u' v)
  have hpar_iff : ∀ {L L' : Set X}, Concurrent L L' → IsKRanked X 3 →
      ∀ {u v u' v' : X}, u ∈ L \ L' → v ∈ L \ L' → u ≠ v →
      u' ∈ L' \ L → v' ∈ L' \ L →
      (IsParallel (line u v') (line u' v) ↔ line u v' ∩ line u' v = ∅) := by
    intro L L' hconc h3rk u v u' v' hu hv huv hu' hv'
    have hL1 : IsLine (line u v') := ⟨u, v', fun h => hu.2 (h ▸ hv'.1), rfl⟩
    have hL2 : IsLine (line u' v) := ⟨u', v, fun h => hu'.2 (h ▸ hv.1), rfl⟩
    have hne : line u v' ≠ line u' v := hline_ne hconc hu hv huv hu' hv'
    have hP : IsPlane (flatHull (L ∪ L')) := hconc.isPlane_flatHull_union
    have hrk : rank (line u v' ∪ line u' v) ≤ 3 := by
      rw [← hP.2]
      refine rank_mono (Set.union_subset ?_ ?_)
      · exact hP.1 _ (subset_flatHull _ (Or.inl hu.1)) _ (subset_flatHull _ (Or.inr hv'.1))
      · exact hP.1 _ (subset_flatHull _ (Or.inr hu'.1)) _ (subset_flatHull _ (Or.inl hv.1))
    rw [isParallel_lines_iff h3rk hL1 hL2]
    simp [hrk, hne]
  constructor
  · intro hAP L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      hpar1 hpar2
    have h3rk := h3rk_of_conc L L' hconc a b c ha hb hc hab hac hbc
    rw [hpar_iff hconc h3rk ha hc hac ha' hc']
    exact hAP L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      ((hpar_iff hconc h3rk ha hb hab ha' hb').mp hpar1)
      ((hpar_iff hconc h3rk hb hc hbc hb' hc').mp hpar2)
  · intro hP L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      hdisj1 hdisj2
    have h3rk := h3rk_of_conc L L' hconc a b c ha hb hc hab hac hbc
    rw [← hpar_iff hconc h3rk ha hc hac ha' hc']
    exact hP L L' hconc a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c'
      ((hpar_iff hconc h3rk ha hb hab ha' hb').mpr hdisj1)
      ((hpar_iff hconc h3rk hb hc hbc hb' hc').mpr hdisj2)

/-- **Theorem 21.1.6.** If a Playfair liner `X` satisfies the Affine Pappus Axiom, then for every
disjoint lines `L, L'` in `X` and distinct points `a, b, c ∈ L` and `a', b', c' ∈ L'` with
`line a b' ∩ line a' b = ∅` and `line b c' ∩ line b' c = ∅`, we have
`line a c' ∩ line a' c = ∅`. -/
theorem disjoint_of_hasAffinePappus_of_disjoint_lines (hPlay : IsPlayfair X)
    (hAP : HasAffinePappus X) {L L' : Set X} (hL : IsLine L) (hL' : IsLine L')
    (hdisj : L ∩ L' = ∅) {a b c a' b' c' : X}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha' : a' ∈ L') (hb' : b' ∈ L') (hc' : c' ∈ L')
    (ha'b' : a' ≠ b') (ha'c' : a' ≠ c') (hb'c' : b' ≠ c')
    (hab_disj : line a b' ∩ line a' b = ∅) (hbc_disj : line b c' ∩ line b' c = ∅) :
    line a c' ∩ line a' c = ∅ := by
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have h3rk : IsKRanked X 3 :=
    isKRanked_three_of_isKParallel_finite (isPlayfair_iff_isKParallel_one.mp hPlay) (by simp)
  have hnotL' : ∀ u ∈ L, u ∉ L' := fun u hu hu' => not_mem_of_inter_eq_empty hdisj hu hu'
  have hnotL : ∀ u' ∈ L', u' ∉ L := fun u' hu' hu => not_mem_of_inter_eq_empty hdisj hu hu'
  have hne_cross : ∀ u ∈ L, ∀ u' ∈ L', u ≠ u' := fun u hu u' hu' h => hnotL' u hu (h ▸ hu')
  have hLac' : IsLine (line a c') := ⟨a, c', hne_cross a ha c' hc', rfl⟩
  have hLa'c : IsLine (line a' c) := ⟨a', c, (hne_cross c hc a' ha').symm, rfl⟩
  have hLab' : IsLine (line a b') := ⟨a, b', hne_cross a ha b' hb', rfl⟩
  have hLa'b : IsLine (line a' b) := ⟨a', b, (hne_cross b hb a' ha').symm, rfl⟩
  have hLbc' : IsLine (line b c') := ⟨b, c', hne_cross b hb c' hc', rfl⟩
  have hLb'c : IsLine (line b' c) := ⟨b', c, (hne_cross c hc b' hb').symm, rfl⟩
  have hne_ac' : line a c' ≠ line a' c := by
    intro heq
    have ha_in : a ∈ line a' c := heq ▸ refl_left a c'
    have h1 : line a' c = L := by
      rw [← hL.line_eq ha hc hac]
      exact (line_eq_of_mem ha_in (refl_right a' c) hac).symm
    exact hnotL a' ha' (h1 ▸ refl_left a' c)
  by_contra hne_inter
  have hconc_ac : Concurrent (line a c') (line a' c) :=
    Concurrent.of_inter_nonempty_ne hLac' hLa'c hne_ac' (Set.nonempty_iff_ne_empty.mpr hne_inter)
  let P := flatHull (line a c' ∪ line a' c)
  have hP : IsPlane P := hconc_ac.isPlane_flatHull_union
  have haP : a ∈ P := subset_flatHull _ (Or.inl (refl_left a c'))
  have hc'P : c' ∈ P := subset_flatHull _ (Or.inl (refl_right a c'))
  have ha'P : a' ∈ P := subset_flatHull _ (Or.inr (refl_left a' c))
  have hcP : c ∈ P := subset_flatHull _ (Or.inr (refl_right a' c))
  have hLP : L ⊆ P := by rw [← hL.line_eq ha hc hac]; exact hP.1 a haP c hcP
  have hL'P : L' ⊆ P := by rw [← hL'.line_eq ha' hc' ha'c']; exact hP.1 a' ha'P c' hc'P
  have hbP : b ∈ P := hLP hb
  have hb'P : b' ∈ P := hL'P hb'
  have hsubP : ∀ {u v : X}, u ∈ P → v ∈ P → line u v ⊆ P := fun hu hv => hP.1 _ hu _ hv
  have hpar_ac_not : ¬ IsParallel (line a c') (line a' c) := by
    intro hpar
    exact hne_ac' ((isParallel_iff_eq_of_inter_nonempty (isFlat_line a c') (isFlat_line a' c)
      (Set.nonempty_iff_ne_empty.mpr hne_inter)).mp hpar)
  -- Unique line ℓ through a' parallel to line a c'
  have ha'_not_ac' : a' ∉ line a c' := by
    intro h
    have h1 : line a c' = L' := by
      rw [← hL'.line_eq ha' hc' ha'c']
      exact (line_eq_of_mem h (refl_right a c') ha'c').symm
    exact hnotL' a ha (h1 ▸ refl_left a c')
  obtain ⟨ℓ, ⟨hℓ_line, ha'ℓ, hℓ_par⟩, hℓ_uniq⟩ :=
    existsUnique_parallel_line_of_isPlayfair hPlay hLac' ha'_not_ac'
  have hℓ_disj_ac' : ℓ ∩ line a c' = ∅ := by
    by_contra hne
    have heq : ℓ = line a c' :=
      (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hℓ_line) (isFlat_line a c')
        (Set.nonempty_iff_ne_empty.mpr hne)).mp hℓ_par
    exact ha'_not_ac' (heq ▸ ha'ℓ)
  have hℓP : ℓ ⊆ P := by
    have h1 : ℓ ⊆ flatHull (insert a' (line a c')) := hℓ_par.1 a' ha'ℓ
    exact Set.Subset.trans h1 (flatHull_minimal hP.1 (Set.insert_subset ha'P (hsubP haP hc'P)))
  -- line a c' and line b' c are concurrent
  have h_ac'_bc' : ∃! u, u ∈ line a c' ∩ line b c' := by
    refine ⟨c', ⟨refl_right a c', refl_right b c'⟩, ?_⟩
    rintro u ⟨hu1, hu2⟩
    by_contra huc'
    have h1 : line a c' = line b c' := by
      rw [← line_eq_of_mem hu1 (refl_right a c') huc',
        line_eq_of_mem hu2 (refl_right b c') huc']
    have hb_in : b ∈ line a c' := h1 ▸ refl_left b c'
    have h2 : line a c' = L := by
      rw [← hL.line_eq ha hb hab]
      exact (line_eq_of_mem (refl_left a c') hb_in hab).symm
    exact hnotL c' hc' (h2 ▸ refl_right a c')
  have h_ac'_b'c : ∃! u, u ∈ line a c' ∩ line b' c :=
    proclus_postulate hProcl hP hLbc' hLb'c hLac' (hsubP hbP hc'P) (hsubP hb'P hcP)
      (hsubP haP hc'P) (Set.disjoint_iff_inter_eq_empty.mpr hbc_disj) h_ac'_bc'
  have h_b'c_ac' : ∃! u, u ∈ line b' c ∩ line a c' := by
    simpa only [Set.inter_comm] using h_ac'_b'c
  -- ℓ and line b' c have a unique common point x
  obtain ⟨x, ⟨hx_b'c, hx_ℓ⟩, hx_uniq⟩ :=
    proclus_postulate hProcl hP hLac' hℓ_line hLb'c (hsubP haP hc'P) hℓP (hsubP hb'P hcP)
      (Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact hℓ_disj_ac')) h_b'c_ac'
  have hxP : x ∈ P := hℓP hx_ℓ
  have hxa' : x ≠ a' := by
    intro h
    subst h
    have h1 : line b' c = L' := by
      rw [← hL'.line_eq ha' hb' ha'b']
      exact (line_eq_of_mem hx_b'c (refl_left b' c) ha'b').symm
    exact hnotL' c hc (h1 ▸ refl_right b' c)
  have hℓ_eq : ℓ = line a' x := (hℓ_line.line_eq ha'ℓ hx_ℓ hxa'.symm).symm
  -- x ∉ L
  have hx_not_L : x ∉ L := by
    intro hxL
    have hxc : x = c := by
      by_contra hne
      have h1 : line b' c = L := by
        rw [← hL.line_eq hxL hc hne]
        exact (line_eq_of_mem hx_b'c (refl_right b' c) hne).symm
      exact hnotL b' hb' (h1 ▸ refl_left b' c)
    have hℓ_ac : ℓ = line a' c := by rw [hℓ_eq, hxc]
    exact hpar_ac_not (hℓ_ac ▸ hℓ_par.symm)
  have hbx_ne : b ≠ x := fun h => hx_not_L (h ▸ hb)
  have hLbx : IsLine (line b x) := ⟨b, x, hbx_ne, rfl⟩
  have hbx_ne_L : line b x ≠ L := fun h => hx_not_L (h ▸ refl_right b x)
  -- line b x and L' are concurrent
  have hbx_conc_L' : Concurrent (line b x) L' := by
    have hne : (line b x ∩ L').Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hL_in : L ∈ parallelLines P L' b := ⟨hL, hb, fun u hu => ⟨hLP hu, hnotL' u hu⟩⟩
      have hbx_in : line b x ∈ parallelLines P L' b :=
        ⟨hLbx, refl_left b x, fun u hu => ⟨hsubP hbP hxP hu, fun hu' =>
          not_mem_of_inter_eq_empty hempty hu hu'⟩⟩
      exact hbx_ne_L (hProcl P L' hP hL' hL'P b ⟨hbP, hnotL' b hb⟩ hbx_in hL_in)
    exact Concurrent.of_inter_nonempty_ne hLbx hL'
      (fun h => hnotL' b hb (h ▸ refl_left b x)) hne
  -- Claim 21.1.7: a', b', c' ∉ line b x
  have ha'_not_bx : a' ∉ line b x := by
    intro ha'_bx
    have hbx_eq : line b x = line a' b := by
      rw [line_comm a' b]
      exact (line_eq_of_mem (refl_left b x) ha'_bx (hne_cross b hb a' ha')).symm
    have hℓ_eq' : line a' b = ℓ := by
      rw [hℓ_eq]
      exact (line_eq_of_mem (hbx_eq ▸ ha'_bx) (hbx_eq ▸ refl_right b x) hxa'.symm).symm
    have h1 : line a c' ∈ parallelLines P ℓ a :=
      ⟨hLac', refl_left a c', fun u hu => ⟨hsubP haP hc'P hu, fun huℓ =>
        not_mem_of_inter_eq_empty hℓ_disj_ac' huℓ hu⟩⟩
    have h2 : line a b' ∈ parallelLines P ℓ a :=
      ⟨hLab', refl_left a b', fun u hu => ⟨hsubP haP hb'P hu, fun huℓ =>
        not_mem_of_inter_eq_empty hab_disj hu (hℓ_eq'.symm ▸ huℓ)⟩⟩
    have ha_not_ℓ : a ∉ ℓ := fun haℓ => not_mem_of_inter_eq_empty hℓ_disj_ac' haℓ (refl_left a c')
    have heq : line a c' = line a b' := hProcl P ℓ hP hℓ_line hℓP a ⟨haP, ha_not_ℓ⟩ h1 h2
    have hb'_ac' : b' ∈ line a c' := heq ▸ refl_right a b'
    have hL'eq : line a c' = L' := by
      rw [← hL'.line_eq hb' hc' hb'c']
      exact (line_eq_of_mem hb'_ac' (refl_right a c') hb'c').symm
    exact hnotL' a ha (hL'eq ▸ refl_left a c')
  have hb'_not_bx : b' ∉ line b x := by
    intro hb'_bx
    have hxb' : x = b' := by
      by_contra hne
      have h1 : line b x = line b' c := by
        rw [← line_eq_of_mem (refl_right b x) hb'_bx hne]
        exact line_eq_of_mem hx_b'c (refl_left b' c) hne
      have hb_b'c : b ∈ line b' c := h1 ▸ refl_left b x
      have h2 : line b' c = L := by
        rw [← hL.line_eq hb hc hbc]
        exact (line_eq_of_mem hb_b'c (refl_right b' c) hbc).symm
      exact hnotL b' hb' (h2 ▸ refl_left b' c)
    have hℓ_L' : ℓ = L' := by
      rw [hℓ_eq, hxb', hL'.line_eq ha' hb' ha'b']
    exact not_mem_of_inter_eq_empty hℓ_disj_ac' (hℓ_L'.symm ▸ hc') (refl_right a c')
  have hc'_not_bx : c' ∉ line b x := by
    intro hc'_bx
    have hbx_bc' : line b x = line b c' :=
      (line_eq_of_mem (refl_left b x) hc'_bx (hne_cross b hb c' hc')).symm
    exact not_mem_of_inter_eq_empty hbc_disj (hbx_bc' ▸ refl_right b x) hx_b'c
  -- Unique common point y ∈ line b x ∩ line a b'
  have h_bx_a'b : ∃! u, u ∈ line b x ∩ line a' b := by
    refine ⟨b, ⟨refl_left b x, refl_right a' b⟩, ?_⟩
    rintro u ⟨hu1, hu2⟩
    by_contra hub
    have h1 : line b x = line a' b := by
      rw [← line_eq_of_mem (refl_left b x) hu1 (Ne.symm hub),
        line_eq_of_mem (refl_right a' b) hu2 (Ne.symm hub)]
    exact ha'_not_bx (h1 ▸ refl_left a' b)
  obtain ⟨y, ⟨hy_bx, hy_ab'⟩, _⟩ :=
    proclus_postulate hProcl hP hLa'b hLab' hLbx (hsubP ha'P hbP) (hsubP haP hb'P)
      (hsubP hbP hxP)
      (Set.disjoint_iff_inter_eq_empty.mpr (by rw [Set.inter_comm]; exact hab_disj)) h_bx_a'b
  -- Claim 21.1.8: y, b, x are distinct and ∉ L'
  have hyb : y ≠ b := by
    intro h
    subst h
    have h1 : line a b' = L := by
      rw [← hL.line_eq ha hb hab]
      exact (line_eq_of_mem (refl_left a b') hy_ab' hab).symm
    exact hnotL b' hb' (h1 ▸ refl_right a b')
  have hyx : y ≠ x := by
    intro h
    subst h
    have hyb' : y = b' := by
      by_contra hne
      have h1 : line a b' = line b' c := by
        rw [← line_eq_of_mem hy_ab' (refl_right a b') hne,
          line_eq_of_mem hx_b'c (refl_left b' c) hne]
      have ha_b'c : a ∈ line b' c := h1 ▸ refl_left a b'
      have h2 : line b' c = L := by
        rw [← hL.line_eq ha hc hac]
        exact (line_eq_of_mem ha_b'c (refl_right b' c) hac).symm
      exact hnotL b' hb' (h2 ▸ refl_left b' c)
    exact hb'_not_bx (hyb' ▸ hy_bx)
  have hy_not_L' : y ∉ L' := by
    intro hyL'
    have hyb' : y = b' := by
      by_contra hne
      have h1 : line a b' = L' := by
        rw [← hL'.line_eq hyL' hb' hne]
        exact (line_eq_of_mem hy_ab' (refl_right a b') hne).symm
      exact hnotL' a ha (h1 ▸ refl_left a b')
    exact hb'_not_bx (hyb' ▸ hy_bx)
  have hx_not_L' : x ∉ L' := by
    intro hxL'
    have hxb' : x = b' := by
      by_contra hne
      have h1 : line b' c = L' := by
        rw [← hL'.line_eq hxL' hb' hne]
        exact (line_eq_of_mem hx_b'c (refl_left b' c) hne).symm
      exact hnotL' c hc (h1 ▸ refl_right b' c)
    exact hb'_not_bx (hxb' ▸ refl_right b x)
  -- Apply Affine Pappus Axiom to concurrent lines (line b x) and L'
  -- with triples (y, b, x) on (line b x) \ L' and (a', b', c') on L' \ (line b x)
  have hline_yb' : line y b' = line a b' :=
    line_eq_of_mem hy_ab' (refl_right a b') (fun h => hy_not_L' (h ▸ hb'))
  have hline_xb' : line b' x = line b' c :=
    line_eq_of_mem (refl_left b' c) hx_b'c (fun h => hx_not_L' (h ▸ hb'))
  have hdisj_yc'_xa' : line y c' ∩ line a' x = ∅ := by
    apply hAP (line b x) L' hbx_conc_L' y b x a' b' c'
      ⟨hy_bx, hy_not_L'⟩ ⟨refl_left b x, hnotL' b hb⟩ ⟨refl_right b x, hx_not_L'⟩
      hyb hyx hbx_ne
      ⟨ha', ha'_not_bx⟩ ⟨hb', hb'_not_bx⟩ ⟨hc', hc'_not_bx⟩
      ha'b' ha'c' hb'c'
    · rw [hline_yb']; exact hab_disj
    · rw [hline_xb']; exact hbc_disj
  -- Both line y c' and line a c' pass through c' in P and are disjoint from ℓ = line a' x
  have hLyc' : IsLine (line y c') := ⟨y, c', fun h => hy_not_L' (h ▸ hc'), rfl⟩
  have hc'_not_ℓ : c' ∉ ℓ := fun hc'ℓ =>
    not_mem_of_inter_eq_empty hℓ_disj_ac' hc'ℓ (refl_right a c')
  have h1 : line y c' ∈ parallelLines P ℓ c' :=
    ⟨hLyc', refl_right y c', fun u hu => ⟨hsubP (hsubP hbP hxP hy_bx) hc'P hu, fun huℓ =>
      not_mem_of_inter_eq_empty hdisj_yc'_xa' hu (hℓ_eq ▸ huℓ)⟩⟩
  have h2 : line a c' ∈ parallelLines P ℓ c' :=
    ⟨hLac', refl_right a c', fun u hu => ⟨hsubP haP hc'P hu, fun huℓ =>
      not_mem_of_inter_eq_empty hℓ_disj_ac' huℓ hu⟩⟩
  have heq_yc' : line y c' = line a c' := hProcl P ℓ hP hℓ_line hℓP c' ⟨hc'P, hc'_not_ℓ⟩ h1 h2
  have hya : y = a := by
    by_contra hne
    have h1' : line a c' = line a b' := by
      rw [← line_eq_of_mem (refl_left a c') (heq_yc' ▸ refl_left y c') (Ne.symm hne),
        line_eq_of_mem (refl_left a b') hy_ab' (Ne.symm hne)]
    have hb'_ac' : b' ∈ line a c' := h1' ▸ refl_right a b'
    have hL'eq : line a c' = L' := by
      rw [← hL'.line_eq hb' hc' hb'c']
      exact (line_eq_of_mem hb'_ac' (refl_right a c') hb'c').symm
    exact hnotL' a ha (hL'eq ▸ refl_left a c')
  have hbx_L : line b x = L := by
    rw [← hL.line_eq hb ha hab.symm, ← hya]
    exact (line_eq_of_mem (refl_left b x) hy_bx hyb.symm).symm
  exact hbx_ne_L hbx_L

/-- **Corollary 21.1.9.** A Playfair liner `X` satisfies the Affine Pappus Axiom if and only if
for any lines `L, L' ⊆ X` and any points `a, b, c ∈ L \ L'` and `a', b', c' ∈ L' \ L`,
if `line a b' ∥ line a' b` and `line b c' ∥ line b' c`, then `line a c' ∥ line a' c`. -/
theorem hasAffinePappus_iff_parallel_of_isPlayfair (hPlay : IsPlayfair X) :
    HasAffinePappus X ↔
      ∀ (L L' : Set X), IsLine L → IsLine L' →
        ∀ (a b c a' b' c' : X),
          a ∈ L \ L' → b ∈ L \ L' → c ∈ L \ L' →
          a' ∈ L' \ L → b' ∈ L' \ L → c' ∈ L' \ L →
          IsParallel (line a b') (line a' b) →
          IsParallel (line b c') (line b' c) →
          IsParallel (line a c') (line a' c) := by
  have hProcl : IsProclus X := isProclus_of_isPlayfair hPlay
  have hAff : IsAffine X := isAffine_of_isKParallel_one (isPlayfair_iff_isKParallel_one.mp hPlay)
  have h3rk : IsKRanked X 3 :=
    isKRanked_three_of_isKParallel_finite (isPlayfair_iff_isKParallel_one.mp hPlay) (by simp)
  constructor
  · intro hAP L L' hL hL' a b c a' b' c' ha hb hc ha' hb' hc' hpar1 hpar2
    -- Helper: if u = v on L and line u v' ∥ line u' v, then u' = v'
    have heq_of_eq : ∀ {u u' v' : X}, u ∈ L \ L' → u' ∈ L' \ L → v' ∈ L' \ L →
        IsParallel (line u v') (line u' u) → u' = v' := by
      intro u u' v' hu hu' hv' hpar
      have hline : line u v' = line u' u :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line u v') (isFlat_line u' u)
          ⟨u, refl_left u v', refl_right u' u⟩).mp hpar
      by_contra hne
      have hL'eq : line u' u = L' := by
        rw [← hL'.line_eq hu'.1 hv'.1 hne]
        exact (line_eq_of_mem (refl_left u' u) (hline ▸ refl_right u v') hne).symm
      exact hu.2 (hL'eq ▸ refl_right u' u)
    have heq_of_eq' : ∀ {u v u' : X}, u ∈ L \ L' → v ∈ L \ L' → u' ∈ L' \ L →
        IsParallel (line u u') (line u' v) → u = v := by
      intro u v u' hu hv hu' hpar
      have hline : line u u' = line u' v :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line u u') (isFlat_line u' v)
          ⟨u', refl_right u u', refl_left u' v⟩).mp hpar
      by_contra hne
      have hLeq : line u' v = L := by
        rw [← hL.line_eq hu.1 hv.1 hne]
        exact (line_eq_of_mem (hline ▸ refl_left u u') (refl_right u' v) hne).symm
      exact hu'.2 (hLeq ▸ refl_left u' v)
    by_cases hab : a = b
    · subst hab
      have h' : a' = b' := heq_of_eq ha ha' hb' hpar1
      subst h'; exact hpar2
    by_cases hbc : b = c
    · subst hbc
      have h' : b' = c' := heq_of_eq hb hb' hc' hpar2
      subst h'; exact hpar1
    by_cases hac : a = c
    · subst hac
      have hpar3 : IsParallel (line a' b) (line b c') := by
        have hP : rank (line a' b ∪ line b c') ≤ 3 := by
          have hP' : IsPlane (flatHull (line a b' ∪ line a' b)) := by
            have hL1 : IsLine (line a b') := ⟨a, b', fun h => ha.2 (h ▸ hb'.1), rfl⟩
            have hL2 : IsLine (line a' b) := ⟨a', b, fun h => ha'.2 (h ▸ hb.1), rfl⟩
            have hne : line a b' ≠ line a' b := by
              intro h
              have : line a' b = L := by
                rw [← hL.line_eq ha.1 hb.1 hab]
                exact (line_eq_of_mem (h ▸ refl_left a b') (refl_right a' b) hab).symm
              exact ha'.2 (this ▸ refl_left a' b)
            have hrk3 : rank (line a b' ∪ line a' b) = 3 := by
              have hle := ((isParallel_lines_iff h3rk hL1 hL2).mp hpar1).1
              have hdisj1 : line a b' ∩ line a' b = ∅ :=
                ((isParallel_lines_iff h3rk hL1 hL2).mp hpar1).2.resolve_left hne
              have ha'_not : a' ∉ line a b' :=
                fun h => not_mem_of_inter_eq_empty hdisj1 h (refl_left a' b)
              have hP1 : IsPlane (flatHull (insert a' (line a b'))) :=
                isPlane_flatHull_insert hL1 ha'_not
              have hge : 3 ≤ rank (line a b' ∪ line a' b) := by
                rw [← hP1.2, rank_flatHull]
                exact rank_mono (Set.insert_subset (Or.inr (refl_left a' b))
                  Set.subset_union_left)
              exact le_antisymm hle hge
            exact ⟨isFlat_flatHull _, by rw [rank_flatHull, hrk3]⟩
          rw [← hP'.2]
          have hLP : L ⊆ flatHull (line a b' ∪ line a' b) := by
            rw [← hL.line_eq ha.1 hb.1 hab]
            exact hP'.1 _ (subset_flatHull _ (Or.inl (refl_left a b'))) _
              (subset_flatHull _ (Or.inr (refl_right a' b)))
          have hL'P : L' ⊆ flatHull (line a b' ∪ line a' b) := by
            have ha'b' : a' ≠ b' := fun h => hab (heq_of_eq' ha hb ha' (h ▸ hpar1))
            rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
            exact hP'.1 _ (subset_flatHull _ (Or.inr (refl_left a' b))) _
              (subset_flatHull _ (Or.inl (refl_right a b')))
          exact rank_mono (Set.union_subset
            (Set.Subset.trans Set.subset_union_right (subset_flatHull _))
            (hP'.1 _ (hLP hb.1) _ (hL'P hc'.1)))
        exact isParallel_trans_lines_of_isProclus hProcl
          ⟨a', b, fun h => ha'.2 (h ▸ hb.1), rfl⟩
          ⟨a, b', fun h => ha.2 (h ▸ hb'.1), rfl⟩
          ⟨b, c', fun h => hb.2 (h ▸ hc'.1), rfl⟩
          hpar1.symm (by rw [line_comm a b']; exact hpar2.symm) hP
      have hline : line a' b = line b c' :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a' b) (isFlat_line b c')
          ⟨b, refl_right a' b, refl_left b c'⟩).mp hpar3
      have ha'c' : a' = c' := by
        by_contra hne
        have hL'eq : line a' b = L' := by
          rw [← hL'.line_eq ha'.1 hc'.1 hne]
          exact (line_eq_of_mem (refl_left a' b) (hline ▸ refl_right b c') hne).symm
        exact hb.2 (hL'eq ▸ refl_right a' b)
      subst ha'c'
      rw [line_comm a' a]
      exact isParallel_refl (line a a')
    by_cases ha'b' : a' = b'
    · subst ha'b'
      exact absurd (heq_of_eq' ha hb ha' hpar1) hab
    by_cases hb'c' : b' = c'
    · subst hb'c'
      exact absurd (heq_of_eq' hb hc hb' hpar2) hbc
    by_cases ha'c' : a' = c'
    · subst ha'c'
      have hL1 : IsLine (line a b') := ⟨a, b', fun h => ha.2 (h ▸ hb'.1), rfl⟩
      have hL2 : IsLine (line a' b) := ⟨a', b, fun h => ha'.2 (h ▸ hb.1), rfl⟩
      have hne : line a b' ≠ line a' b := by
        intro h
        have : line a' b = L := by
          rw [← hL.line_eq ha.1 hb.1 hab]
          exact (line_eq_of_mem (h ▸ refl_left a b') (refl_right a' b) hab).symm
        exact ha'.2 (this ▸ refl_left a' b)
      have hdisj1 : line a b' ∩ line a' b = ∅ :=
        ((isParallel_lines_iff h3rk hL1 hL2).mp hpar1).2.resolve_left hne
      have ha'_not : a' ∉ line a b' :=
        fun h => not_mem_of_inter_eq_empty hdisj1 h (refl_left a' b)
      have hP1 : IsPlane (flatHull (insert a' (line a b'))) := isPlane_flatHull_insert hL1 ha'_not
      have hLP : L ⊆ flatHull (insert a' (line a b')) := by
        rw [← hL.line_eq ha.1 hb.1 hab]
        have hbP : b ∈ flatHull (insert a' (line a b')) :=
          hpar1.2 a' (refl_left a' b) (refl_right a' b)
        exact hP1.1 _ (subset_flatHull _ (Or.inr (refl_left a b'))) _ hbP
      have hL'P : L' ⊆ flatHull (insert a' (line a b')) := by
        rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
        exact hP1.1 _ (subset_flatHull _ (Or.inl rfl)) _
          (subset_flatHull _ (Or.inr (refl_right a b')))
      have hpar3 : IsParallel (line a b') (line b' c) :=
        isParallel_trans_lines_of_isProclus hProcl hL1 hL2
          ⟨b', c, fun h => hb'.2 (h ▸ hc.1), rfl⟩
          hpar1 (by rw [line_comm a' b]; exact hpar2)
          (by
            rw [← hP1.2]
            exact rank_mono (Set.union_subset
              (Set.Subset.trans (Set.subset_insert a' (line a b')) (subset_flatHull _))
              (hP1.1 _ (hL'P hb'.1) _ (hLP hc.1))))
      have hline : line a b' = line b' c :=
        (isParallel_iff_eq_of_inter_nonempty (isFlat_line a b') (isFlat_line b' c)
          ⟨b', refl_right a b', refl_left b' c⟩).mp hpar3
      have hLeq : line a b' = L := by
        rw [← hL.line_eq ha.1 hc.1 hac]
        exact (line_eq_of_mem (refl_left a b') (hline ▸ refl_right b' c) hac).symm
      exact absurd (hLeq ▸ refl_right a b') hb'.2
    -- All 6 points are distinct on L \ L' and L' \ L
    have hL1 : IsLine (line a b') := ⟨a, b', fun h => ha.2 (h ▸ hb'.1), rfl⟩
    have hL2 : IsLine (line a' b) := ⟨a', b, fun h => ha'.2 (h ▸ hb.1), rfl⟩
    have hL3 : IsLine (line b c') := ⟨b, c', fun h => hb.2 (h ▸ hc'.1), rfl⟩
    have hL4 : IsLine (line b' c) := ⟨b', c, fun h => hb'.2 (h ▸ hc.1), rfl⟩
    have hL5 : IsLine (line a c') := ⟨a, c', fun h => ha.2 (h ▸ hc'.1), rfl⟩
    have hL6 : IsLine (line a' c) := ⟨a', c, fun h => ha'.2 (h ▸ hc.1), rfl⟩
    have hne1 : line a b' ≠ line a' b := by
      intro h
      have : line a' b = L := by
        rw [← hL.line_eq ha.1 hb.1 hab]
        exact (line_eq_of_mem (h ▸ refl_left a b') (refl_right a' b) hab).symm
      exact ha'.2 (this ▸ refl_left a' b)
    have hne2 : line b c' ≠ line b' c := by
      intro h
      have : line b' c = L := by
        rw [← hL.line_eq hb.1 hc.1 hbc]
        exact (line_eq_of_mem (h ▸ refl_left b c') (refl_right b' c) hbc).symm
      exact hb'.2 (this ▸ refl_left b' c)
    have hdisj1 : line a b' ∩ line a' b = ∅ :=
      ((isParallel_lines_iff h3rk hL1 hL2).mp hpar1).2.resolve_left hne1
    have hdisj2 : line b c' ∩ line b' c = ∅ :=
      ((isParallel_lines_iff h3rk hL3 hL4).mp hpar2).2.resolve_left hne2
    by_cases hinter : (L ∩ L').Nonempty
    · have hconc : Concurrent L L' :=
        Concurrent.of_inter_nonempty_ne hL hL' (fun h => ha.2 (h ▸ ha.1)) hinter
      exact (hasAffinePappus_iff_parallel_of_isAffine hAff).mp hAP L L' hconc
        a b c a' b' c' ha hb hc hab hac hbc ha' hb' hc' ha'b' ha'c' hb'c' hpar1 hpar2
    · rw [Set.not_nonempty_iff_eq_empty] at hinter
      have hdisj3 : line a c' ∩ line a' c = ∅ :=
        disjoint_of_hasAffinePappus_of_disjoint_lines hPlay hAP hL hL' hinter
          ha.1 hb.1 hc.1 hab hac hbc ha'.1 hb'.1 hc'.1 ha'b' ha'c' hb'c' hdisj1 hdisj2
      have ha'_not : a' ∉ line a b' :=
        fun h => not_mem_of_inter_eq_empty hdisj1 h (refl_left a' b)
      have hP1 : IsPlane (flatHull (insert a' (line a b'))) := isPlane_flatHull_insert hL1 ha'_not
      have hLP : L ⊆ flatHull (insert a' (line a b')) := by
        rw [← hL.line_eq ha.1 hb.1 hab]
        have hbP : b ∈ flatHull (insert a' (line a b')) :=
          hpar1.2 a' (refl_left a' b) (refl_right a' b)
        exact hP1.1 _ (subset_flatHull _ (Or.inr (refl_left a b'))) _ hbP
      have hL'P : L' ⊆ flatHull (insert a' (line a b')) := by
        rw [← hL'.line_eq ha'.1 hb'.1 ha'b']
        exact hP1.1 _ (subset_flatHull _ (Or.inl rfl)) _
          (subset_flatHull _ (Or.inr (refl_right a b')))
      rw [isParallel_lines_iff h3rk hL5 hL6]
      refine ⟨?_, Or.inr hdisj3⟩
      rw [← hP1.2]
      exact rank_mono (Set.union_subset (hP1.1 _ (hLP ha.1) _ (hL'P hc'.1))
        (hP1.1 _ (hL'P ha'.1) _ (hLP hc.1)))
  · intro hP
    rw [hasAffinePappus_iff_parallel_of_isAffine hAff]
    intro L L' hconc a b c a' b' c' ha hb hc _ _ _ ha' hb' hc' _ _ _ hpar1 hpar2
    exact hP L L' hconc.1 hconc.2.1 a b c a' b' c' ha hb hc ha' hb' hc' hpar1 hpar2

end Section21_1

end Liner
