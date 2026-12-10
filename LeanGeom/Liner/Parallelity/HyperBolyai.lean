import LeanGeom.Liner.Parallelity.Parallel
import LeanGeom.Liner.Parallelity.Parallelograms
import LeanGeom.Liner.Axioms.Proclus
import LeanGeom.Liner.Axioms.Balanced

/-!
# Hyper-Bolyai Liners (§6.9)

Formalization of Chapter 6, Section 6.9 (Hyper-Bolyai liners):
- Definition 6.9.1 (`IsHyperBolyai`)
- Proposition 6.9.2 (1), (2), (4) (`isBolyai_of_isHyperBolyai`,
  `isHyperaffine_of_isHyperBolyai`, `isPlayfair_iff_isProclus_and_isHyperBolyai`;
  part (3) is already `isBolyai_of_isLong_three_and_isHyperaffine` in `Axioms.Parallelity`)
- Proposition 6.9.4 (`isHyperaffine_iff_concurrent`)
- Theorem 6.9.5 (`isHyperBolyai_iff_isLong_three_and_isHyperaffine_and_isKRanked_three`)
- Proposition 6.9.6 (`exists_parallelogram_of_isHyperBolyai`)
-/

namespace Liner

open scoped Cardinal

universe u

variable {X : Type u} [Liner X]

/-- **Definition 6.9.1.** A liner `X` is *hyper-Bolyai* if for any plane `P`, concurrent lines
`A, B ⊆ P`, and point `p ∈ P \ B`, there exists a line `Λ` through `p` meeting `A` in a unique
point and parallel to `B`. -/
def IsHyperBolyai (X : Type u) [Liner X] : Prop :=
  ∀ (P A B : Set X), IsPlane P → Concurrent A B → A ⊆ P → B ⊆ P →
    ∀ p ∈ P \ B, ∃ Λ : Set X, IsLine Λ ∧ p ∈ Λ ∧ (∃! a, a ∈ Λ ∩ A) ∧ IsParallel Λ B

/-- **Proposition 6.9.2 (1).** Every hyper-Bolyai liner is Bolyai. -/
theorem isBolyai_of_isHyperBolyai (hHB : IsHyperBolyai X) : IsBolyai X := by
  intro P L hP hL hLP p ⟨hpP, hpL⟩
  obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
  have hop : o ≠ p := fun h => hpL (h ▸ hoL)
  have hA : IsLine (line o p) := ⟨o, p, hop, rfl⟩
  have hAP : line o p ⊆ P := hP.1 o (hLP hoL) p hpP
  have hconc : Concurrent (line o p) L :=
    Concurrent.of_inter_nonempty_ne hA hL
      (fun h => hpL (h ▸ pair_subset_line o p (by simp)))
      ⟨o, pair_subset_line o p (by simp), hoL⟩
  obtain ⟨Λ, hΛ, hpΛ, _, hpar⟩ := hHB P (line o p) L hP hconc hAP hLP p ⟨hpP, hpL⟩
  refine ⟨Λ, hΛ, hpΛ, fun x hxΛ => ⟨?_, ?_⟩⟩
  · exact flatHull_minimal hP.1 (Set.insert_subset hpP hLP) (hpar.1 p hpΛ hxΛ)
  · intro hxL
    have hEq := (isParallel_iff_eq_of_inter_nonempty
      (isFlat_of_isLine hΛ) (isFlat_of_isLine hL) ⟨x, hxΛ, hxL⟩).mp hpar
    exact hpL (hEq ▸ hpΛ)

/-- **Proposition 6.9.2 (2).** Every hyper-Bolyai liner is hyperaffine. -/
theorem isHyperaffine_of_isHyperBolyai (hHB : IsHyperBolyai X) : IsHyperaffine X := by
  intro o x y p hp
  by_cases hpoy : p ∈ line o y
  · exact ⟨p, hpoy, line_self_inter_eq_empty hp.2⟩
  · have hoy : o ≠ y := fun h => by
      subst h
      exact hp.2 (by simpa only [line_comm] using hp.1)
    have hox : o ≠ x := fun h => by
      subst h
      exact hpoy hp.1
    have hy_ox : y ∉ line o x := fun hy =>
      hp.2 (isFlat_line o x x (pair_subset_line o x (by simp)) y hy hp.1)
    have hA : IsLine (line o y) := ⟨o, y, hoy, rfl⟩
    have hB : IsLine (line o x) := ⟨o, x, hox, rfl⟩
    have hconc : Concurrent (line o y) (line o x) :=
      Concurrent.of_inter_nonempty_ne hA hB
        (fun h => hy_ox (h ▸ pair_subset_line o y (by simp)))
        ⟨o, pair_subset_line o y (by simp), pair_subset_line o x (by simp)⟩
    have hP : IsPlane (flatHull (line o y ∪ line o x)) := hconc.isPlane_flatHull_union
    have hAP : line o y ⊆ flatHull (line o y ∪ line o x) :=
      Set.subset_union_left.trans (subset_flatHull _)
    have hBP : line o x ⊆ flatHull (line o y ∪ line o x) :=
      Set.subset_union_right.trans (subset_flatHull _)
    have hpP : p ∈ flatHull (line o y ∪ line o x) :=
      isFlat_flatHull _ x (hBP (pair_subset_line o x (by simp)))
        y (hAP (pair_subset_line o y (by simp))) hp.1
    obtain ⟨L, hL, hpL, ⟨u, ⟨huL, huA⟩, _⟩, hpar⟩ :=
      hHB _ _ _ hP hconc hAP hBP p ⟨hpP, hp.2⟩
    have hLB : L ∩ line o x = ∅ := by
      by_contra hne
      have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
        (isFlat_line o x) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar
      exact hp.2 (hEq ▸ hpL)
    refine ⟨u, huA, Set.eq_empty_of_subset_empty ?_⟩
    rw [← hLB]
    exact Set.inter_subset_inter_left _ (isFlat_of_isLine hL u huL p hpL)

/-- **Proposition 6.9.2 (4).** A liner is Playfair if and only if it is Proclus and
hyper-Bolyai. -/
theorem isPlayfair_iff_isProclus_and_isHyperBolyai :
    IsPlayfair X ↔ IsProclus X ∧ IsHyperBolyai X := by
  constructor
  · intro hPl
    have hPr : IsProclus X := isProclus_of_isPlayfair hPl
    have h3rk : IsKRanked X 3 :=
      (isKRanked_and_hasKExchange_of_isKProregular (isKProregular_three_of_isProclus hPr)).1
    refine ⟨hPr, fun P A B hP hAB hAP hBP p ⟨hpP, hpB⟩ => ?_⟩
    obtain ⟨L, hL, hpL, hLsub⟩ := isBolyai_of_isPlayfair hPl P B hP hAB.2.1 hBP p ⟨hpP, hpB⟩
    have hLP : L ⊆ P := fun z hz => (hLsub hz).1
    have hLB : L ∩ B = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzL, hzB⟩ => (hLsub hzL).2 hzB
    obtain ⟨o, ⟨hoA, hoB⟩, _⟩ := hAB.2.2
    have hLA_ne : (L ∩ A).Nonempty := by
      by_contra hLA
      rw [Set.not_nonempty_iff_eq_empty] at hLA
      have hoPL : o ∈ P \ L :=
        ⟨hBP hoB, fun hoL => Set.notMem_empty o (hLB ▸ ⟨hoL, hoB⟩)⟩
      have hA_mem : A ∈ parallelLines P L o :=
        ⟨hAB.1, hoA, fun z hz => ⟨hAP hz, fun hzL => Set.notMem_empty z (hLA ▸ ⟨hzL, hz⟩)⟩⟩
      have hB_mem : B ∈ parallelLines P L o :=
        ⟨hAB.2.1, hoB, fun z hz => ⟨hBP hz, fun hzL => Set.notMem_empty z (hLB ▸ ⟨hzL, hz⟩)⟩⟩
      exact hAB.ne (hPr P L hP hL hLP o hoPL hA_mem hB_mem)
    obtain ⟨a, haL, haA⟩ := hLA_ne
    have hLA_uniq : ∃! x, x ∈ L ∩ A := by
      refine ⟨a, ⟨haL, haA⟩, fun z ⟨hzL, hzA⟩ => ?_⟩
      by_contra hza
      have hEq : L = A := hL.eq_of_mem_two hAB.1 haL hzL haA hzA (Ne.symm hza)
      exact Set.notMem_empty o (hLB ▸ ⟨hEq ▸ hoA, hoB⟩)
    have hpar : IsParallel L B :=
      (isParallel_lines_iff h3rk hL hAB.2.1).mpr
        ⟨le_trans (rank_mono (Set.union_subset hLP hBP)) hP.2.le, Or.inr hLB⟩
    exact ⟨L, hL, hpL, hLA_uniq, hpar⟩
  · rintro ⟨hPr, hHB⟩
    have hBol : IsBolyai X := isBolyai_of_isHyperBolyai hHB
    intro P L hP hL hLP x hx
    obtain ⟨Λ, hΛ⟩ := hBol P L hP hL hLP x hx
    exact ⟨Λ, hΛ, fun Λ' hΛ' => hPr P L hP hL hLP x hx hΛ' hΛ⟩

/-- **Proposition 6.9.4.** A liner `X` is hyperaffine if and only if for any concurrent lines
`A, B` and point `p ∈ flatHull (A ∪ B) \ (A ∪ B)`, there exists `a ∈ A` with
`line a p ∩ B = ∅`. -/
theorem isHyperaffine_iff_concurrent :
    IsHyperaffine X ↔
      ∀ (A B : Set X), Concurrent A B →
        ∀ p ∈ flatHull (A ∪ B) \ (A ∪ B), ∃ a ∈ A, line a p ∩ B = ∅ := by
  constructor
  · intro hHA A B hAB p ⟨_, hp_not⟩
    obtain ⟨o, ⟨hoA, hoB⟩, ho_uniq⟩ := hAB.2.2
    obtain ⟨y, hyA, hyo⟩ := hAB.1.exists_ne o
    by_cases hdisj : line y p ∩ B = ∅
    · exact ⟨y, hyA, hdisj⟩
    · obtain ⟨b, hby, hbB⟩ := Set.nonempty_iff_ne_empty.mpr hdisj
      have hbo : b ≠ o := by
        rintro rfl
        have hpA : p ∈ A :=
          isFlat_of_isLine hAB.1 y hyA b hoA (mem_line_right_of_mem hby hyo)
        exact hp_not (Or.inl hpA)
      have hB_eq : line o b = B := hAB.2.1.line_eq hoB hbB hbo.symm
      have hA_eq : line o y = A := hAB.1.line_eq hoA hyA hyo.symm
      have hp_by : p ∈ line b y \ line o b := by
        refine ⟨?_, fun h => hp_not (Or.inr (hB_eq ▸ h))⟩
        rw [line_comm]
        exact mem_line_right_of_mem hby (fun h => hyo (ho_uniq y ⟨hyA, h ▸ hbB⟩))
      obtain ⟨a, ha_oy, ha_disj⟩ := hHA o b y p hp_by
      exact ⟨a, hA_eq ▸ ha_oy, hB_eq ▸ ha_disj⟩
  · intro h o x y p ⟨hp_xy, hp_ox⟩
    by_cases hp_oy : p ∈ line o y
    · exact ⟨p, hp_oy, line_self_inter_eq_empty hp_ox⟩
    · have hoy : o ≠ y := fun hEq => by
        subst hEq
        exact hp_ox (by simpa only [line_comm] using hp_xy)
      have hox : o ≠ x := fun hEq => by
        subst hEq
        exact hp_oy hp_xy
      have hy_ox : y ∉ line o x := fun hy =>
        hp_ox (isFlat_line o x x (pair_subset_line o x (by simp)) y hy hp_xy)
      have hA : IsLine (line o y) := ⟨o, y, hoy, rfl⟩
      have hB : IsLine (line o x) := ⟨o, x, hox, rfl⟩
      have hconc : Concurrent (line o y) (line o x) :=
        Concurrent.of_inter_nonempty_ne hA hB
          (fun hEq => hy_ox (hEq ▸ pair_subset_line o y (by simp)))
          ⟨o, pair_subset_line o y (by simp), pair_subset_line o x (by simp)⟩
      have hp_hull : p ∈ flatHull (line o y ∪ line o x) :=
        isFlat_flatHull _ x
          (subset_flatHull _ (Or.inr (pair_subset_line o x (by simp))))
          y (subset_flatHull _ (Or.inl (pair_subset_line o y (by simp)))) hp_xy
      exact h (line o y) (line o x) hconc p
        ⟨hp_hull, by rintro (h1 | h2); exacts [hp_oy h1, hp_ox h2]⟩

/-- **Theorem 6.9.5.** A liner `X` with `2 < #X` is hyper-Bolyai if and only if it is
3-long, hyperaffine, and 3-ranked. -/
theorem isHyperBolyai_iff_isLong_three_and_isHyperaffine_and_isKRanked_three
    (hcard : (2 : Cardinal.{u}) < #X) :
    IsHyperBolyai X ↔ IsLong X 3 ∧ IsHyperaffine X ∧ IsKRanked X 3 := by
  constructor
  · intro hHB
    have hHA : IsHyperaffine X := isHyperaffine_of_isHyperBolyai hHB
    have h3long : IsLong X 3 := by
      intro A hA
      by_cases hAu : A = Set.univ
      · rw [hAu, Cardinal.mk_univ]
        have hle := cardinal_add_one_le_of_lt (by simp) hcard
        simpa only [show (2 : Cardinal.{u}) + 1 = 3 by norm_num] using hle
      · have hne_univ : ∃ b : X, b ∉ A := by
          by_contra hall
          push Not at hall
          exact hAu (Set.eq_univ_of_forall hall)
        obtain ⟨b, hbA⟩ := hne_univ
        obtain ⟨o, hoA, a, haA, hoa⟩ := hA.exists_two_ne
        have hob : o ≠ b := fun h => hbA (h ▸ hoA)
        have hB : IsLine (line o b) := ⟨o, b, hob, rfl⟩
        have hconc : Concurrent A (line o b) :=
          Concurrent.of_inter_nonempty_ne hA hB
            (fun h => hbA (h ▸ pair_subset_line o b (by simp)))
            ⟨o, hoA, pair_subset_line o b (by simp)⟩
        have hP : IsPlane (flatHull (A ∪ line o b)) := hconc.isPlane_flatHull_union
        have haB : a ∉ line o b := fun haB =>
          hoa (hconc.2.2.unique ⟨haA, haB⟩ ⟨hoA, pair_subset_line o b (by simp)⟩).symm
        have hAP : A ⊆ flatHull (A ∪ line o b) :=
          Set.subset_union_left.trans (subset_flatHull _)
        have hBP : line o b ⊆ flatHull (A ∪ line o b) :=
          Set.subset_union_right.trans (subset_flatHull _)
        obtain ⟨L, hL, haL, _, hpar⟩ :=
          hHB _ A (line o b) hP hconc hAP hBP a ⟨hAP haA, haB⟩
        have hLB : L ∩ line o b = ∅ := by
          by_contra hne
          have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hL)
            (isFlat_line o b) (Set.nonempty_iff_ne_empty.mpr hne)).mp hpar
          exact haB (hEq ▸ haL)
        have hnotflat : ¬ IsFlat (insert a (line o b)) := by
          intro hfl
          obtain ⟨q, hqL, hqa⟩ := hL.exists_ne a
          have hqin : q ∈ insert a (line o b) := by
            have hsub := hpar.1 a haL
            rw [flatHull_eq_self hfl] at hsub
            exact hsub hqL
          rcases Set.mem_insert_iff.mp hqin with rfl | hqB
          · exact hqa rfl
          · exact Set.notMem_empty q (hLB ▸ ⟨hqL, hqB⟩)
        have hex : ∃ x ∈ line o b, line x a ≠ {x, a} := by
          by_contra hall
          push Not at hall
          exact hnotflat (isFlat_insert_of_line_eq_pair (isFlat_line o b) hall)
        obtain ⟨x, hxB, hxa_ne⟩ := hex
        obtain ⟨p, hp_xa, hpx, hpa⟩ := exists_third_point_of_line_ne_pair hxa_ne
        have hA_eq : line o a = A := hA.line_eq hoA haA hoa
        by_cases hxo : x = o
        · rw [hxo] at hp_xa hpx
          have hpA : p ∈ A := hA_eq ▸ hp_xa
          have hsub : ({o, a, p} : Set X) ⊆ A := by
            intro z hz
            rcases hz with rfl | rfl | rfl
            exacts [hoA, haA, hpA]
          rw [← mk_triple_eq_three hoa hpx.symm hpa.symm]
          exact Cardinal.mk_le_mk_of_subset hsub
        · have hB_eq : line o x = line o b :=
          hB.line_eq (pair_subset_line o b (by simp)) hxB (Ne.symm hxo)
          have hp_not_ox : p ∉ line o x := by
            intro hpB
            have ha_in : a ∈ line o x :=
              isFlat_line o x x (pair_subset_line o x (by simp)) p hpB
                (mem_line_right_of_mem hp_xa hpx.symm)
            exact haB (hB_eq ▸ ha_in)
          obtain ⟨u, hu_oa, hu_disj⟩ := hHA o x a p ⟨hp_xa, hp_not_ox⟩
          have huo : u ≠ o := by
            rintro rfl
            exact Set.notMem_empty u (hu_disj ▸
              ⟨pair_subset_line u p (by simp), pair_subset_line u x (by simp)⟩)
          have hua : u ≠ a := by
            rintro rfl
            have hx_ap : x ∈ line u p := mem_line_left_of_mem hp_xa hpa.symm
            exact Set.notMem_empty x (hu_disj ▸ ⟨hx_ap, pair_subset_line o x (by simp)⟩)
          have hsub : ({o, a, u} : Set X) ⊆ A := by
            intro z hz
            rcases hz with rfl | rfl | rfl
            exacts [hoA, haA, hA_eq ▸ hu_oa]
          rw [← mk_triple_eq_three hoa huo.symm hua.symm]
          exact Cardinal.mk_le_mk_of_subset hsub
    have h3rk : IsKRanked X 3 := by
      intro A B hA hB hAB hrk hfin hle3
      by_cases hle2 : rank A ≤ 2
      · exact isKRanked_two A B hA hB hAB hrk hfin hle2
      · have hgt2 : (2 : Cardinal.{u}) < rank A := not_le.mp hle2
        have hrkA : rank A = 3 := cardinal_eq_succ_of_lt_of_le (n := 2) hgt2 hle3
        have hPA : IsPlane A := ⟨hA, hrkA⟩
        have hPB : IsPlane B := ⟨hB, hrk.symm.trans hrkA⟩
        by_contra hne
        obtain ⟨p, hpB, hpA⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hAB, hne⟩)
        obtain ⟨L, hL, hLA, x, hxA, hxL⟩ := exists_line_and_point_not_mem_of_isPlane hPA
        obtain ⟨o, hoL, _, _, _⟩ := hL.exists_two_ne
        have hox : o ≠ x := fun h => hxL (h ▸ hoL)
        have hM : IsLine (line o x) := ⟨o, x, hox, rfl⟩
        have hMA : line o x ⊆ A := hA o (hLA hoL) x hxA
        have hconc : Concurrent (line o x) L :=
          Concurrent.of_inter_nonempty_ne hM hL
            (fun h => hxL (h ▸ pair_subset_line o x (by simp)))
            ⟨o, pair_subset_line o x (by simp), hoL⟩
        obtain ⟨Λ, _, hpΛ, ⟨a, ⟨haΛ, haM⟩, _⟩, hpar⟩ :=
          hHB B (line o x) L hPB hconc (hMA.trans hAB) (hLA.trans hAB) p
            ⟨hpB, fun hpL => hpA (hLA hpL)⟩
        have hsub : Λ ⊆ A :=
          (hpar.1 a haΛ).trans (flatHull_minimal hA (Set.insert_subset (hMA haM) hLA))
        exact hpA (hsub hpΛ)
    exact ⟨h3long, hHA, h3rk⟩
  · rintro ⟨h3long, hHA, h3rk⟩
    intro P A B hP hAB hAP hBP p ⟨hpP, hpB⟩
    have hP_eq : flatHull (A ∪ B) = P := by
      have hPlAB : IsPlane (flatHull (A ∪ B)) := hAB.isPlane_flatHull_union
      exact h3rk _ P hPlAB.1 hP.1 (flatHull_minimal hP.1 (Set.union_subset hAP hBP))
        (hPlAB.2.trans hP.2.symm) (by rw [hPlAB.2]; simp) hPlAB.2.le
    obtain ⟨o, ⟨hoA, hoB⟩, ho_uniq⟩ := hAB.2.2
    by_cases hpA : p ∈ A
    · obtain ⟨x, hxB, hxo⟩ := hAB.2.1.exists_ne o
      have hpo : p ≠ o := fun h => hpB (h ▸ hoB)
      have hpx : p ≠ x := fun h => hpB (h ▸ hxB)
      obtain ⟨y, hy_px, hyp, hyx⟩ := h3long.exists_third_point hpx
      have hB_eq : line o x = B := hAB.2.1.line_eq hoB hxB hxo.symm
      have hp_xy : p ∈ line x y \ line o x :=
        ⟨mem_line_left_of_mem hy_px hyx.symm, hB_eq ▸ hpB⟩
      obtain ⟨a, ha_oy, ha_disj⟩ := hHA o x y p hp_xy
      have haB_disj : line a p ∩ B = ∅ := hB_eq ▸ ha_disj
      have ha_not_A : a ∉ A := by
        intro haA
        have hao : a ≠ o := by
          rintro rfl
          exact Set.notMem_empty a (haB_disj ▸ ⟨pair_subset_line a p (by simp), hoB⟩)
        have hyA : y ∈ A :=
          isFlat_of_isLine hAB.1 o hoA a haA (mem_line_right_of_mem ha_oy hao.symm)
        have hxA : x ∈ A :=
          isFlat_of_isLine hAB.1 p hpA y hyA (mem_line_right_of_mem hy_px hyp.symm)
        exact hxo (ho_uniq x ⟨hxA, hxB⟩)
      have hap : a ≠ p := fun h => ha_not_A (h ▸ hpA)
      have hΛ : IsLine (line a p) := ⟨a, p, hap, rfl⟩
      have hΛA : ∃! z, z ∈ line a p ∩ A := by
        refine ⟨p, ⟨pair_subset_line a p (by simp), hpA⟩, fun z ⟨hzΛ, hzA⟩ => ?_⟩
        by_contra hzp
        have ha_in : a ∈ A :=
          isFlat_of_isLine hAB.1 p hpA z hzA (mem_line_left_of_mem hzΛ (Ne.symm hzp))
        exact ha_not_A ha_in
      have hyP : y ∈ P := hP.1 p hpP x (hBP hxB) hy_px
      have haP : a ∈ P := hP.1 o (hBP hoB) y hyP ha_oy
      have hΛP : line a p ⊆ P := hP.1 a haP p hpP
      have hpar : IsParallel (line a p) B :=
        (isParallel_lines_iff h3rk hΛ hAB.2.1).mpr
          ⟨le_trans (rank_mono (Set.union_subset hΛP hBP)) hP.2.le, Or.inr haB_disj⟩
      exact ⟨line a p, hΛ, pair_subset_line a p (by simp), hΛA, hpar⟩
    · have hp_in : p ∈ flatHull (A ∪ B) \ (A ∪ B) :=
        ⟨hP_eq ▸ hpP, by rintro (h | h); exacts [hpA h, hpB h]⟩
      obtain ⟨a, haA, hdisj⟩ := (isHyperaffine_iff_concurrent.mp hHA) A B hAB p hp_in
      have hap : a ≠ p := fun h => hpA (h ▸ haA)
      have hL : IsLine (line a p) := ⟨a, p, hap, rfl⟩
      have hLA : ∃! z, z ∈ line a p ∩ A := by
        refine ⟨a, ⟨pair_subset_line a p (by simp), haA⟩, fun z ⟨hzL, hzA⟩ => ?_⟩
        by_contra hza
        have hp_in_A : p ∈ A :=
          isFlat_of_isLine hAB.1 a haA z hzA (mem_line_right_of_mem hzL (Ne.symm hza))
        exact hpA hp_in_A
      have hLP : line a p ⊆ P := hP.1 a (hAP haA) p hpP
      have hpar : IsParallel (line a p) B :=
        (isParallel_lines_iff h3rk hL hAB.2.1).mpr
          ⟨le_trans (rank_mono (Set.union_subset hLP hBP)) hP.2.le, Or.inr hdisj⟩
      exact ⟨line a p, hL, pair_subset_line a p (by simp), hLA, hpar⟩

/-- **Proposition 6.9.6.** For every triangle `abc` in a hyper-Bolyai liner `X`, there exists a
point `d ∈ X` such that `abcd` is a parallelogram. -/
theorem exists_parallelogram_of_isHyperBolyai
    (hHB : IsHyperBolyai X) {a b c : X} (ht : IsTriangle a b c) :
    ∃ d : X, IsParallelogram a b c d := by
  set P := flatHull ({a, b, c} : Set X)
  have hP : IsPlane P := ⟨isFlat_flatHull _, by rw [rank_flatHull]; exact ht⟩
  have hba : b ≠ a := ht.ne_ab.symm
  have hbc : b ≠ c := ht.ne_bc
  have hLba : IsLine (line b a) := ⟨b, a, hba, rfl⟩
  have hLbc : IsLine (line b c) := ⟨b, c, hbc, rfl⟩
  have hbaP : line b a ⊆ P :=
    isFlat_flatHull _ b (subset_flatHull _ (by simp)) a (subset_flatHull _ (by simp))
  have hbcP : line b c ⊆ P :=
    isFlat_flatHull _ b (subset_flatHull _ (by simp)) c (subset_flatHull _ (by simp))
  have hconc1 : Concurrent (line b a) (line b c) :=
    Concurrent.of_inter_nonempty_ne hLba hLbc
      (fun h => ht.not_mem_line_bc (h ▸ pair_subset_line b a (by simp)))
      ⟨b, pair_subset_line b a (by simp), pair_subset_line b c (by simp)⟩
  obtain ⟨A, hA, haA, _, hA_par⟩ :=
    hHB P (line b a) (line b c) hP hconc1 hbaP hbcP a
      ⟨subset_flatHull _ (by simp), ht.not_mem_line_bc⟩
  have hAP : A ⊆ P :=
    (hA_par.1 a haA).trans
      (flatHull_minimal hP.1 (Set.insert_subset (subset_flatHull _ (by simp)) hbcP))
  have hconc2 : Concurrent A (line b a) :=
    Concurrent.of_inter_nonempty_ne hA hLba
      (fun h => by
        have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA)
          (isFlat_line b c) ⟨b, h ▸ pair_subset_line b a (by simp),
            pair_subset_line b c (by simp)⟩).mp hA_par
        exact ht.not_mem_line_bc (hEq ▸ haA))
      ⟨a, haA, pair_subset_line b a (by simp)⟩
  have hc_not_ba : c ∉ line b a := by
    rw [line_comm]; exact ht.not_mem_line_ab
  obtain ⟨C, hC, hcC, ⟨d, ⟨hdC, hdA⟩, _⟩, hC_par⟩ :=
    hHB P A (line b a) hP hconc2 hAP hbaP c ⟨subset_flatHull _ (by simp), hc_not_ba⟩
  have had : a ≠ d := by
    rintro rfl
    have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hC)
      (isFlat_line b a) ⟨a, hdC, pair_subset_line b a (by simp)⟩).mp hC_par
    exact hc_not_ba (hEq ▸ hcC)
  have hcd : c ≠ d := by
    rintro rfl
    have hEq := (isParallel_iff_eq_of_inter_nonempty (isFlat_of_isLine hA)
      (isFlat_line b c) ⟨c, hdA, pair_subset_line b c (by simp)⟩).mp hA_par
    exact ht.not_mem_line_bc (hEq ▸ haA)
  have hA_eq : line a d = A := hA.line_eq haA hdA had
  have hC_eq : line c d = C := hC.line_eq hcC hdC hcd
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · rw [line_comm a b, hC_eq]; exact isParallel_symm hC_par
  · intro h
    exact hc_not_ba (by rw [line_comm, h]; exact pair_subset_line c d (by simp))
  · rw [hA_eq]; exact isParallel_symm hA_par
  · intro h
    exact ht.not_mem_line_bc (h ▸ pair_subset_line a d (by simp))

end Liner
